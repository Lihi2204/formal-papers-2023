module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fabian Parzer, Clemens Kirisits, and Otmar Scherzer, "Uncertainty Quantification for Scale-Space
Blob Detection", arXiv:2307.15489 (arXiv:2307.15489v1, 2023-07-28 preprint),
https://arxiv.org/abs/2307.15489. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Analysis.Calculus.Taylor

/-!
# Discrete Scale-Space Operators, TV-ULoG Problem, and Blob Extraction

Discrete scale-space operators, bound-constrained TV-ULoG optimization formulation, connected
plateau extraction, and 2D spatial/scale visualizations for uncertainty-aware blob detection.

## Main declarations

- **Exponential scale discretization**: `Papers.«arxiv-2307.15489».expScaleGrid`,
  `Papers.«arxiv-2307.15489».expScaleBase`, `Papers.«arxiv-2307.15489».expScaleGrid_zero`,
  `Papers.«arxiv-2307.15489».expScaleGrid_succ`,
  `Papers.«arxiv-2307.15489».expScaleGrid_last_eq_tMax`,
  `Papers.«arxiv-2307.15489».expScaleGrid_pos`,
  `Papers.«arxiv-2307.15489».strictMono_expScaleGrid`,
  `Papers.«arxiv-2307.15489».one_lt_expScaleBase`.
- **Canonical Euclidean carriers and discrete tubes**: `Papers.«arxiv-2307.15489».DiscreteGrid`,
  `Papers.«arxiv-2307.15489».ImageSpace`, `Papers.«arxiv-2307.15489».GradFieldSpace`,
  `Papers.«arxiv-2307.15489».discreteTube`, `Papers.«arxiv-2307.15489».nonempty_discreteTube_iff`,
  `Papers.«arxiv-2307.15489».convex_discreteTube`,
  `Papers.«arxiv-2307.15489».isClosed_discreteTube`,
  `Papers.«arxiv-2307.15489».isCompact_discreteTube`.
- **Mirror Neumann reflection and discrete scale-space operators**:
  `Papers.«arxiv-2307.15489».mirrorLeft`, `Papers.«arxiv-2307.15489».mirrorRight`,
  `Papers.«arxiv-2307.15489».clampSucc`, `Papers.«arxiv-2307.15489».standardLaplacianWeights`,
  `Papers.«arxiv-2307.15489».preprintLaplacianWeights`,
  `Papers.«arxiv-2307.15489».discreteNormLaplacian`, `Papers.«arxiv-2307.15489».sampleGrid`,
  `Papers.«arxiv-2307.15489».discreteNormLaplacian_stencil_taylor_bound`,
  `Papers.«arxiv-2307.15489».discreteNormLaplacian_sampleGrid_taylor_consistency`,
  `Papers.«arxiv-2307.15489».erratum_preprintLaplacianWeights_inconsistent`,
  `Papers.«arxiv-2307.15489».discreteScaleGrad`, `Papers.«arxiv-2307.15489».tvUlogOp`,
  `Papers.«arxiv-2307.15489».tvUlogOp_const_eq_zero`,
  `Papers.«arxiv-2307.15489».tvUlogOp_ne_zero_three`.
- **Discrete scale-normalized TV and TV-ULoG optimization**:
  `Papers.«arxiv-2307.15489».discreteNormTV`, `Papers.«arxiv-2307.15489».tvUlogObj`,
  `Papers.«arxiv-2307.15489».IsTVULoGMinimizer`,
  `Papers.«arxiv-2307.15489».continuous_tvUlogObj`,
  `Papers.«arxiv-2307.15489».convexOn_tvUlogObj`,
  `Papers.«arxiv-2307.15489».exists_isTVULoGMinimizer`.
- **Blob extraction and projections**: `Papers.«arxiv-2307.15489».gridAdj`,
  `Papers.«arxiv-2307.15489».gridGraph`, `Papers.«arxiv-2307.15489».IsDiscreteLocalMin`,
  `Papers.«arxiv-2307.15489».isDiscreteLocalMin_of_plateau`,
  `Papers.«arxiv-2307.15489».thresholdSublevel`, `Papers.«arxiv-2307.15489».extractedBlobRegion`,
  `Papers.«arxiv-2307.15489».mem_extractedBlobRegion_self`,
  `Papers.«arxiv-2307.15489».extractedBlobRegion_subset_thresholdSublevel`,
  `Papers.«arxiv-2307.15489».extractedBlobRegion_antitone_threshold`,
  `Papers.«arxiv-2307.15489».extractedBlobRegion_eq_plateau`,
  `Papers.«arxiv-2307.15489».extractedBlobRegion_eq_singleton_of_strict_sep`,
  `Papers.«arxiv-2307.15489».projCenter`, `Papers.«arxiv-2307.15489».discreteBall`,
  `Papers.«arxiv-2307.15489».projScale`, `Papers.«arxiv-2307.15489».projCenter_subset_projScale`,
  `Papers.«arxiv-2307.15489».projCenter_mono`, `Papers.«arxiv-2307.15489».projScale_mono`,
  `Papers.«arxiv-2307.15489».projCenter_union`, `Papers.«arxiv-2307.15489».projScale_union`,
  `Papers.«arxiv-2307.15489».discreteBall_mono_radius`.

## Source correspondence

Anchored to `ParKirSch23_preprint.tex` (`arXiv:2307.15489v1`):

- Notation (`\label{eq:discrete_tube}`): `discreteTube`, `nonempty_discreteTube_iff`,
  `convex_discreteTube`, `isClosed_discreteTube`, `isCompact_discreteTube`.
- Exponential scales (`\label{eq:exponential_scales}`, `\label{eq:discrete_scales}`):
  `expScaleGrid`, `expScaleBase`, `expScaleGrid_zero`, `expScaleGrid_succ`,
  `expScaleGrid_last_eq_tMax`, `expScaleGrid_pos`, `strictMono_expScaleGrid`,
  `one_lt_expScaleBase`.
- Discrete operators (`\label{eq:mirror_boundary}`,
  `\label{eq:scale_normalized_laplacian_discrete}`, `\label{eq:discrete_forward_difference}`,
  `\label{eq:ddiff}`): `mirrorLeft`, `mirrorRight`, `clampSucc`, `standardLaplacianWeights`,
  `preprintLaplacianWeights`, `discreteNormLaplacian`,
  `discreteNormLaplacian_sampleGrid_taylor_consistency`,
  `erratum_preprintLaplacianWeights_inconsistent`, `discreteScaleGrad`, `tvUlogOp`,
  `tvUlogOp_const_eq_zero`, `tvUlogOp_ne_zero_three`.
- Discrete objective and optimization (`\label{eq:discrete_tv}`, `\label{eq:tv_ulog_discrete}`):
  `discreteNormTV`, `tvUlogObj`, `IsTVULoGMinimizer`, `continuous_tvUlogObj`,
  `convexOn_tvUlogObj`, `exists_isTVULoGMinimizer`.
- Blob extraction and visualization (`\label{subsec:extraction}`, `\label{subsec:visualization}`,
  `\label{eq:projection1}`, `\label{eq:projection2}`): `gridAdj`, `gridGraph`,
  `IsDiscreteLocalMin`, `isDiscreteLocalMin_of_plateau`, `thresholdSublevel`,
  `extractedBlobRegion`, `extractedBlobRegion_eq_plateau`,
  `extractedBlobRegion_eq_singleton_of_strict_sep`, `projCenter`, `discreteBall`, `projScale`,
  and their monotonicity/inclusion properties.
-/

@[expose] public section

namespace Papers.arxiv_2307_15489

open Filter Set Laplacian
open scoped Topology

/-! ### 1. Exponential Scale Discretization -/

section ExponentialScales

/-- Exponential scale grid point `b ^ k * tMin` (0-based index `k`, matching 1-based
`t_{k+1} = b ^ k * t₁`). -/
def expScaleGrid (tMin b : ℝ) (k : ℕ) : ℝ :=
  b ^ k * tMin

/-- Definitional unfolding of `Papers.«arxiv-2307.15489».expScaleGrid`. -/
theorem expScaleGrid_def (tMin b : ℝ) (k : ℕ) :
    expScaleGrid tMin b k = b ^ k * tMin := rfl

/-- Scale ratio base `((tMax / tMin) ^ ((K - 1 : ℕ) : ℝ)⁻¹)` for `K` exponential scales spanning
`[tMin, tMax]`. -/
noncomputable def expScaleBase (tMin tMax : ℝ) (K : ℕ) : ℝ :=
  (tMax / tMin) ^ ((K - 1 : ℕ) : ℝ)⁻¹

/-- Definitional unfolding of `Papers.«arxiv-2307.15489».expScaleBase`. -/
theorem expScaleBase_def (tMin tMax : ℝ) (K : ℕ) :
    expScaleBase tMin tMax K = (tMax / tMin) ^ ((K - 1 : ℕ) : ℝ)⁻¹ := rfl

/-- At index `0`, `expScaleGrid tMin b 0 = tMin`. -/
@[simp, grind =]
theorem expScaleGrid_zero (tMin b : ℝ) : expScaleGrid tMin b 0 = tMin := by
  simp [expScaleGrid]

/-- Recurrence `expScaleGrid tMin b (k + 1) = b * expScaleGrid tMin b k`. -/
@[simp, grind =]
theorem expScaleGrid_succ (tMin b : ℝ) (k : ℕ) :
    expScaleGrid tMin b (k + 1) = b * expScaleGrid tMin b k := by
  simp [expScaleGrid, pow_succ', mul_assoc]

/-- Endpoint attainment: for `2 ≤ K`, `0 < tMin`, and `0 ≤ tMax`, the last scale grid point
`expScaleGrid tMin (expScaleBase tMin tMax K) (K - 1)` equals `tMax`. -/
theorem expScaleGrid_last_eq_tMax {tMin tMax : ℝ} {K : ℕ}
    (hK : 2 ≤ K) (htMin : 0 < tMin) (htMax : 0 ≤ tMax) :
    expScaleGrid tMin (expScaleBase tMin tMax K) (K - 1) = tMax := by
  rw [expScaleGrid_def, expScaleBase_def]
  have hKm1_pos : (0 : ℝ) < (K - 1 : ℕ) := by
    exact_mod_cast (by omega : 0 < K - 1)
  have hdiv_nonneg : 0 ≤ tMax / tMin := div_nonneg htMax htMin.le
  rw [← Real.rpow_natCast ((tMax / tMin) ^ ((K - 1 : ℕ) : ℝ)⁻¹) (K - 1),
    ← Real.rpow_mul hdiv_nonneg, inv_mul_cancel₀ hKm1_pos.ne', Real.rpow_one,
    div_mul_cancel₀ _ htMin.ne']

/-- Positivity of `expScaleGrid tMin b k` when `0 < tMin` and `0 < b`. -/
theorem expScaleGrid_pos {tMin b : ℝ} (htMin : 0 < tMin) (hb : 0 < b) (k : ℕ) :
    0 < expScaleGrid tMin b k := by
  rw [expScaleGrid_def]
  positivity

/-- Strict monotonicity of `expScaleGrid tMin b` when `0 < tMin` and `1 < b`. -/
theorem strictMono_expScaleGrid {tMin b : ℝ} (htMin : 0 < tMin) (hb : 1 < b) :
    StrictMono (expScaleGrid tMin b) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  rw [expScaleGrid_succ]
  have hpos : 0 < expScaleGrid tMin b k := expScaleGrid_pos htMin (zero_lt_one.trans hb) k
  nlinarith

/-- For `2 ≤ K` and `0 < tMin < tMax`, the exponential scale base satisfies `1 < expScaleBase`. -/
theorem one_lt_expScaleBase {tMin tMax : ℝ} {K : ℕ}
    (hK : 2 ≤ K) (htMin : 0 < tMin) (ht : tMin < tMax) :
    1 < expScaleBase tMin tMax K := by
  rw [expScaleBase_def]
  have hdiv : 1 < tMax / tMin := (one_lt_div htMin).mpr ht
  have hexp : (0 : ℝ) < ((K - 1 : ℕ) : ℝ)⁻¹ :=
    inv_pos.mpr (by exact_mod_cast (by omega : 0 < K - 1))
  exact Real.one_lt_rpow hdiv hexp

end ExponentialScales

/-! ### 2. Canonical Finite-Dimensional Euclidean Carriers & Discrete Tubes -/

section EuclideanCarriersAndTubes

/-- Three-dimensional discrete scale-space grid `Fin N₁ × Fin N₂ × Fin K`. -/
abbrev DiscreteGrid (N₁ N₂ K : ℕ) := Fin N₁ × Fin N₂ × Fin K

/-- Discrete scale-space image carrier `EuclideanSpace ℝ (DiscreteGrid N₁ N₂ K)`. -/
abbrev ImageSpace (N₁ N₂ K : ℕ) := EuclideanSpace ℝ (DiscreteGrid N₁ N₂ K)

/-- Discrete scale-space gradient field carrier assigning an `ℝ³` vector to each grid site under
the global `L²` norm. -/
abbrev GradFieldSpace (N₁ N₂ K : ℕ) :=
  PiLp 2 (fun _ : DiscreteGrid N₁ N₂ K ↦ EuclideanSpace ℝ (Fin 3))

/-- Coordinatewise box tube `{u | ∀ p, uLow p ≤ u p ∧ u p ≤ uUpp p}` in `EuclideanSpace ℝ ι`. -/
def discreteTube {ι : Type*} (uLow uUpp : ι → ℝ) : Set (EuclideanSpace ℝ ι) :=
  {u | ∀ p, uLow p ≤ u p ∧ u p ≤ uUpp p}

/-- Definitional unfolding of `Papers.«arxiv-2307.15489».discreteTube`. -/
theorem discreteTube_def {ι : Type*} (uLow uUpp : ι → ℝ) :
    discreteTube uLow uUpp = {u | ∀ p, uLow p ≤ u p ∧ u p ≤ uUpp p} := rfl

@[simp, grind =]
theorem mem_discreteTube_iff {ι : Type*} {uLow uUpp : ι → ℝ} {u : EuclideanSpace ℝ ι} :
    u ∈ discreteTube uLow uUpp ↔ ∀ p, uLow p ≤ u p ∧ u p ≤ uUpp p := Iff.rfl

/-- `discreteTube uLow uUpp` is nonempty if and only if `uLow p ≤ uUpp p` for every `p`. -/
theorem nonempty_discreteTube_iff {ι : Type*} {uLow uUpp : ι → ℝ} :
    (discreteTube uLow uUpp).Nonempty ↔ ∀ p, uLow p ≤ uUpp p := by
  constructor
  · rintro ⟨u, hu⟩ p
    exact (hu p).1.trans (hu p).2
  · intro h
    exact ⟨WithLp.toLp 2 uLow, fun p ↦ ⟨le_rfl, h p⟩⟩

/-- Every `discreteTube uLow uUpp` is convex in `EuclideanSpace ℝ ι`. -/
theorem convex_discreteTube {ι : Type*} (uLow uUpp : ι → ℝ) :
    Convex ℝ (discreteTube uLow uUpp) := by
  intro u hu v hv a b ha hb hab p
  rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
  constructor
  · calc uLow p = a * uLow p + b * uLow p := by rw [← add_mul, hab, one_mul]
      _ ≤ a * u p + b * v p :=
        add_le_add (mul_le_mul_of_nonneg_left (hu p).1 ha) (mul_le_mul_of_nonneg_left (hv p).1 hb)
  · calc a * u p + b * v p ≤ a * uUpp p + b * uUpp p :=
        add_le_add (mul_le_mul_of_nonneg_left (hu p).2 ha) (mul_le_mul_of_nonneg_left (hv p).2 hb)
      _ = uUpp p := by rw [← add_mul, hab, one_mul]

/-- Every `discreteTube uLow uUpp` is closed in `EuclideanSpace ℝ ι`. -/
theorem isClosed_discreteTube {ι : Type*} (uLow uUpp : ι → ℝ) :
    IsClosed (discreteTube uLow uUpp) := by
  rw [show discreteTube uLow uUpp =
      ⋂ p : ι, (fun u : EuclideanSpace ℝ ι ↦ u p) ⁻¹' Icc (uLow p) (uUpp p) from by
    ext u; simp [mem_discreteTube_iff, mem_Icc]]
  exact isClosed_iInter fun p ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ p)

/-- Every `discreteTube uLow uUpp` is compact in `EuclideanSpace ℝ ι`. -/
theorem isCompact_discreteTube {ι : Type*} (uLow uUpp : ι → ℝ) :
    IsCompact (discreteTube uLow uUpp) := by
  let S : Set (ι → ℝ) := Set.univ.pi fun p ↦ Icc (uLow p) (uUpp p)
  have heq : discreteTube uLow uUpp = (PiLp.homeomorph 2 (fun _ : ι ↦ ℝ)).symm '' S := by
    ext u
    simp only [mem_discreteTube_iff, mem_image, Set.mem_pi, S]
    exact ⟨fun hu ↦ ⟨WithLp.ofLp u, fun p _ ↦ hu p, rfl⟩,
      fun ⟨f, hf, h⟩ p ↦ h ▸ hf p (mem_univ p)⟩
  rw [heq]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
    (PiLp.homeomorph 2 (fun _ : ι ↦ ℝ)).symm.continuous

end EuclideanCarriersAndTubes

/-! ### 3. Mirror Neumann Reflection & Discrete Scale-Space Operators -/

section DiscreteOperators

/-- Left mirror Neumann index reflection in `Fin N`, mapping `0 ↦ 1` when `1 < N` and `i ↦ i - 1`
for `0 < i`, and clamping to `0` when `N = 1`. -/
def mirrorLeft {N : ℕ} (i : Fin N) : Fin N :=
  if i.1 = 0 then if h : 1 < N then ⟨1, h⟩ else i else ⟨i.1 - 1, by omega⟩

/-- Definitional unfolding of `Papers.«arxiv-2307.15489».mirrorLeft`. -/
theorem mirrorLeft_def {N : ℕ} (i : Fin N) :
    mirrorLeft i = if i.1 = 0 then if h : 1 < N then ⟨1, h⟩ else i else ⟨i.1 - 1, by omega⟩ :=
  rfl

/-- Right mirror Neumann index reflection in `Fin N`, mapping `i ↦ i + 1` when `i + 1 < N`,
`N - 1 ↦ N - 2` when `1 < N`, and clamping to `0` when `N = 1`. -/
def mirrorRight {N : ℕ} (i : Fin N) : Fin N :=
  if h : i.1 + 1 < N then ⟨i.1 + 1, h⟩ else if h0 : 0 < i.1 then ⟨i.1 - 1, by omega⟩ else i

/-- Definitional unfolding of `Papers.«arxiv-2307.15489».mirrorRight`. -/
theorem mirrorRight_def {N : ℕ} (i : Fin N) :
    mirrorRight i =
      if h : i.1 + 1 < N then ⟨i.1 + 1, h⟩ else if h0 : 0 < i.1 then ⟨i.1 - 1, by omega⟩ else i :=
  rfl

/-- Clamped successor index in `Fin N` for forward differences with homogeneous Neumann boundary
(`u_{N+1} = u_N`). -/
def clampSucc {N : ℕ} (i : Fin N) : Fin N :=
  if h : i.1 + 1 < N then ⟨i.1 + 1, h⟩ else i

/-- Definitional unfolding of `Papers.«arxiv-2307.15489».clampSucc`. -/
theorem clampSucc_def {N : ℕ} (i : Fin N) :
    clampSucc i = if h : i.1 + 1 < N then ⟨i.1 + 1, h⟩ else i := rfl

private lemma mirrorLeft_val_of_pos {N : ℕ} {i : Fin N} (hi : 0 < i.1) :
    (mirrorLeft i : ℕ) = i.1 - 1 := by
  simp [mirrorLeft_def, Nat.ne_of_gt hi]

private lemma mirrorRight_val_of_lt {N : ℕ} {i : Fin N} (hi : i.1 + 1 < N) :
    (mirrorRight i : ℕ) = i.1 + 1 := by
  simp [mirrorRight_def, hi]

/-- Standard second-difference spatial weights `((h₁ ^ 2)⁻¹, (h₂ ^ 2)⁻¹)`. -/
noncomputable def standardLaplacianWeights (h₁ h₂ : ℝ) : ℝ × ℝ :=
  ((h₁ ^ 2)⁻¹, (h₂ ^ 2)⁻¹)

/-- Definitional unfolding of `Papers.«arxiv-2307.15489».standardLaplacianWeights`. -/
theorem standardLaplacianWeights_def (h₁ h₂ : ℝ) :
    standardLaplacianWeights h₁ h₂ = ((h₁ ^ 2)⁻¹, (h₂ ^ 2)⁻¹) := rfl

@[simp, grind =]
theorem standardLaplacianWeights_fst (h₁ h₂ : ℝ) :
    (standardLaplacianWeights h₁ h₂).1 = (h₁ ^ 2)⁻¹ := rfl

@[simp, grind =]
theorem standardLaplacianWeights_snd (h₁ h₂ : ℝ) :
    (standardLaplacianWeights h₁ h₂).2 = (h₂ ^ 2)⁻¹ := rfl

/-- First-power spatial weights `(h₁⁻¹, h₂⁻¹)` matching the printed formula in the preprint. -/
noncomputable def preprintLaplacianWeights (h₁ h₂ : ℝ) : ℝ × ℝ :=
  (h₁⁻¹, h₂⁻¹)

/-- Definitional unfolding of `Papers.«arxiv-2307.15489».preprintLaplacianWeights`. -/
theorem preprintLaplacianWeights_def (h₁ h₂ : ℝ) :
    preprintLaplacianWeights h₁ h₂ = (h₁⁻¹, h₂⁻¹) := rfl

@[simp, grind =]
theorem preprintLaplacianWeights_fst (h₁ h₂ : ℝ) :
    (preprintLaplacianWeights h₁ h₂).1 = h₁⁻¹ := rfl

@[simp, grind =]
theorem preprintLaplacianWeights_snd (h₁ h₂ : ℝ) :
    (preprintLaplacianWeights h₁ h₂).2 = h₂⁻¹ := rfl

/-- Discrete scale-normalized Laplacian on `ImageSpace N₁ N₂ K` with mirror Neumann boundary
conditions, scale weights `t`, and spatial difference weights `w₁, w₂`. -/
noncomputable def discreteNormLaplacian (N₁ N₂ K : ℕ) (t : Fin K → ℝ) (w₁ w₂ : ℝ) :
    ImageSpace N₁ N₂ K →L[ℝ] ImageSpace N₁ N₂ K where
  toFun u := WithLp.toLp 2 fun p : DiscreteGrid N₁ N₂ K ↦
    t p.2.2 * (w₁ * (u (mirrorRight p.1, p.2.1, p.2.2) - 2 * u p +
        u (mirrorLeft p.1, p.2.1, p.2.2)) +
      w₂ * (u (p.1, mirrorRight p.2.1, p.2.2) - 2 * u p + u (p.1, mirrorLeft p.2.1, p.2.2)))
  map_add' u v := by
    ext p
    simp only [PiLp.add_apply]
    ring
  map_smul' c u := by
    ext p
    simp only [RingHom.id_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  cont := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p ↦ ?_)
    fun_prop

/-- Coordinate evaluation of `Papers.«arxiv-2307.15489».discreteNormLaplacian`. -/
@[simp, grind =]
theorem discreteNormLaplacian_apply (N₁ N₂ K : ℕ) (t : Fin K → ℝ) (w₁ w₂ : ℝ)
    (u : ImageSpace N₁ N₂ K) (p : DiscreteGrid N₁ N₂ K) :
    discreteNormLaplacian N₁ N₂ K t w₁ w₂ u p =
      t p.2.2 * (w₁ * (u (mirrorRight p.1, p.2.1, p.2.2) - 2 * u p +
          u (mirrorLeft p.1, p.2.1, p.2.2)) +
        w₂ * (u (p.1, mirrorRight p.2.1, p.2.2) - 2 * u p + u (p.1, mirrorLeft p.2.1, p.2.2))) :=
  rfl

/-- `discreteNormLaplacian` annihilates constant discrete images. -/
theorem discreteNormLaplacian_const_eq_zero (N₁ N₂ K : ℕ) (t : Fin K → ℝ) (w₁ w₂ c : ℝ) :
    discreteNormLaplacian N₁ N₂ K t w₁ w₂ (WithLp.toLp 2 (Function.const _ c)) = 0 := by
  ext p
  simp only [discreteNormLaplacian_apply, Function.const_apply, PiLp.zero_apply]
  ring

/-- Uniform grid sampling of a function `f : EuclideanSpace ℝ (Fin 2) → ℝ` anchored at `x₀` with
spatial grid spacings `h₁, h₂`. -/
noncomputable def sampleGrid {N₁ N₂ K : ℕ} (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (h₁ h₂ : ℝ) : ImageSpace N₁ N₂ K :=
  WithLp.toLp 2 fun p ↦ f !₂[x₀ 0 + (p.1 : ℝ) * h₁, x₀ 1 + (p.2.1 : ℝ) * h₂]

/-- Coordinate evaluation of `Papers.«arxiv-2307.15489».sampleGrid`. -/
@[simp, grind =]
theorem sampleGrid_apply {N₁ N₂ K : ℕ} (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (h₁ h₂ : ℝ) (p : DiscreteGrid N₁ N₂ K) :
    sampleGrid (N₁ := N₁) (N₂ := N₂) (K := K) f x₀ h₁ h₂ p =
      f !₂[x₀ 0 + (p.1 : ℝ) * h₁, x₀ 1 + (p.2.1 : ℝ) * h₂] := rfl

private lemma contDiff_lineSlice {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ 4 f)
    (x v : EuclideanSpace ℝ (Fin 2)) : ContDiff ℝ 4 (fun s : ℝ ↦ f (x + s • v)) :=
  hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const))

private lemma iteratedDeriv_lineSlice {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ 4 f)
    (x v : EuclideanSpace ℝ (Fin 2)) {n : ℕ} (hn : n ≤ 4) (s₀ : ℝ) :
    iteratedDeriv n (fun s : ℝ ↦ f (x + s • v)) s₀ =
      iteratedFDeriv ℝ n f (x + s₀ • v) (fun _ ↦ v) := by
  have hshift : (fun s : ℝ ↦ f (x + s • v)) =
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ f (x + y)) ∘
        ((ContinuousLinearMap.id ℝ ℝ).smulRight v) := by ext s; simp
  rw [iteratedDeriv_eq_iteratedFDeriv, hshift]
  have hf_add : ContDiff ℝ (n : ℕ) (fun y : EuclideanSpace ℝ (Fin 2) ↦ f (x + y)) :=
    (hf.of_le (by exact_mod_cast hn)).comp (contDiff_const.add contDiff_id)
  rw [ContinuousLinearMap.iteratedFDeriv_comp_right _ hf_add s₀ (i := n) le_rfl]
  simp [iteratedFDeriv_comp_add_left]

private lemma second_diff_taylor_bound {φ : ℝ → ℝ} (hφ : ContDiff ℝ 4 φ) {h M : ℝ}
    (hh : h ≠ 0) (hM : ∀ s ∈ Icc (-|h|) |h|, |iteratedDeriv 4 φ s| ≤ M) :
    |(φ h - 2 * φ 0 + φ (-h)) * (h ^ 2)⁻¹ - iteratedDeriv 2 φ 0| ≤ M / 12 * h ^ 2 := by
  have hid : ∀ {y : ℝ} (hy : (0 : ℝ) ≠ y) (k : ℕ) (hk : k ≤ 4),
      iteratedDerivWithin k φ (uIcc 0 y) 0 = iteratedDeriv k φ 0 := by
    intro y hy k hk
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDeriv_eq_iteratedFDeriv,
      iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_uIcc hy)
        ((hφ.of_le (by exact_mod_cast hk)).contDiffAt) left_mem_uIcc]
  have htay_eval : ∀ {y : ℝ} (hy : (0 : ℝ) ≠ y),
      taylorWithinEval φ 3 (uIcc 0 y) 0 y =
        φ 0 + y * iteratedDeriv 1 φ 0 + (2 : ℝ)⁻¹ * y ^ 2 * iteratedDeriv 2 φ 0 +
          (6 : ℝ)⁻¹ * y ^ 3 * iteratedDeriv 3 φ 0 := by
    intro y hy
    rw [taylor_within_apply]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      sub_zero, smul_eq_mul, Nat.factorial, hid hy 0 (by omega), hid hy 1 (by omega),
      hid hy 2 (by omega), hid hy 3 (by omega), iteratedDeriv_zero]
    norm_num
  obtain ⟨ξ₁, hξ₁_mem, hξ₁_eq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 3)
    hh.symm hφ.contDiffOn
  obtain ⟨ξ₂, hξ₂_mem, hξ₂_eq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 3)
    (neg_ne_zero.mpr hh).symm hφ.contDiffOn
  rw [htay_eval hh.symm] at hξ₁_eq
  rw [htay_eval (neg_ne_zero.mpr hh).symm] at hξ₂_eq
  have hmem_abs : ∀ {y ξ : ℝ}, ξ ∈ uIoo 0 y → ξ ∈ Icc (-|y|) |y| := fun {y ξ} hξ ↦
    ⟨(le_min (neg_nonpos.mpr (abs_nonneg y)) (neg_abs_le y)).trans hξ.1.le,
      hξ.2.le.trans (max_le (abs_nonneg y) (le_abs_self y))⟩
  have hcomb : (φ h - 2 * φ 0 + φ (-h)) * (h ^ 2)⁻¹ - iteratedDeriv 2 φ 0 =
      (iteratedDeriv 4 φ ξ₁ + iteratedDeriv 4 φ ξ₂) / 24 * h ^ 2 := by
    have h4 : ((3 + 1).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
    have hsum : φ h - 2 * φ 0 + φ (-h) - h ^ 2 * iteratedDeriv 2 φ 0 =
        (iteratedDeriv 4 φ ξ₁ + iteratedDeriv 4 φ ξ₂) * h ^ 4 / 24 := by
      rw [h4] at hξ₁_eq hξ₂_eq; linarith
    field_simp [hh]; linarith
  rw [hcomb, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 24), abs_of_nonneg (sq_nonneg h)]
  have htri : |iteratedDeriv 4 φ ξ₁ + iteratedDeriv 4 φ ξ₂| ≤ M + M :=
    (abs_add_le _ _).trans (add_le_add (hM ξ₁ (hmem_abs hξ₁_mem))
      (hM ξ₂ (by simpa [abs_neg] using hmem_abs hξ₂_mem)))
  have hsq : 0 ≤ h ^ 2 := sq_nonneg h
  nlinarith

/-- Sharp second-order stencil Taylor error bound for `discreteNormLaplacian` with
`standardLaplacianWeights` at any grid site `(i, j, k)` when `f : EuclideanSpace ℝ (Fin 2) → ℝ`
is `C⁴` and `u` agrees with `f` on the five-point stencil around `x`. -/
theorem discreteNormLaplacian_stencil_taylor_bound {N₁ N₂ K : ℕ} (t : Fin K → ℝ)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ 4 f)
    {x : EuclideanSpace ℝ (Fin 2)} {h₁ h₂ M : ℝ} (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0)
    (hM₁ : ∀ s ∈ Icc (-|h₁|) |h₁|, ‖iteratedFDeriv ℝ 4 f (x + s • EuclideanSpace.single 0 1)‖ ≤ M)
    (hM₂ : ∀ s ∈ Icc (-|h₂|) |h₂|, ‖iteratedFDeriv ℝ 4 f (x + s • EuclideanSpace.single 1 1)‖ ≤ M)
    (i : Fin N₁) (j : Fin N₂) (k : Fin K) {u : ImageSpace N₁ N₂ K}
    (hu₀ : u (i, j, k) = f x)
    (huR₁ : u (mirrorRight i, j, k) = f (x + h₁ • EuclideanSpace.single 0 1))
    (huL₁ : u (mirrorLeft i, j, k) = f (x - h₁ • EuclideanSpace.single 0 1))
    (huR₂ : u (i, mirrorRight j, k) = f (x + h₂ • EuclideanSpace.single 1 1))
    (huL₂ : u (i, mirrorLeft j, k) = f (x - h₂ • EuclideanSpace.single 1 1)) :
    |discreteNormLaplacian N₁ N₂ K t (standardLaplacianWeights h₁ h₂).1
        (standardLaplacianWeights h₁ h₂).2 u (i, j, k) -
      t k * Δ f x| ≤ |t k| * (M / 12) * (h₁ ^ 2 + h₂ ^ 2) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let φ₁ : ℝ → ℝ := fun s ↦ f (x + s • e₀)
  let φ₂ : ℝ → ℝ := fun s ↦ f (x + s • e₁)
  have hMφ : ∀ (e : EuclideanSpace ℝ (Fin 2)) (he : ‖e‖ = 1) {h : ℝ}
      (hM : ∀ s ∈ Icc (-|h|) |h|, ‖iteratedFDeriv ℝ 4 f (x + s • e)‖ ≤ M),
      ∀ s ∈ Icc (-|h|) |h|, |iteratedDeriv 4 (fun s ↦ f (x + s • e)) s| ≤ M := by
    intro e he h hM s hs
    rw [iteratedDeriv_lineSlice hf x e le_rfl s]
    have hle := ContinuousMultilinearMap.le_opNorm
      (iteratedFDeriv ℝ 4 f (x + s • e)) (fun _ : Fin 4 ↦ e)
    simp only [Real.norm_eq_abs, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      he, one_pow, mul_one] at hle
    exact hle.trans (hM s hs)
  have hb₁ := second_diff_taylor_bound (contDiff_lineSlice hf x e₀) hh₁
    (hMφ e₀ (by simp [e₀]) hM₁)
  have hb₂ := second_diff_taylor_bound (contDiff_lineSlice hf x e₁) hh₂
    (hMφ e₁ (by simp [e₁]) hM₂)
  have hlap : Δ f x = iteratedDeriv 2 φ₁ 0 + iteratedDeriv 2 φ₂ 0 := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
      (EuclideanSpace.basisFun (Fin 2) ℝ)]
    have h2 : ∀ e : EuclideanSpace ℝ (Fin 2),
        iteratedDeriv 2 (fun s : ℝ ↦ f (x + s • e)) 0 = iteratedFDeriv ℝ 2 f x ![e, e] := by
      intro e
      rw [iteratedDeriv_lineSlice hf x e (by omega) 0, zero_smul, add_zero]
      congr 1; ext a; fin_cases a <;> rfl
    simp only [Fin.sum_univ_two, EuclideanSpace.basisFun_apply]
    exact (congrArg₂ (· + ·) (h2 e₀) (h2 e₁)).symm
  have hφ₁_val : φ₁ h₁ = u (mirrorRight i, j, k) ∧ φ₁ 0 = u (i, j, k) ∧
      φ₁ (-h₁) = u (mirrorLeft i, j, k) :=
    ⟨by simp [φ₁, e₀, huR₁], by simp [φ₁, hu₀], by simp [φ₁, e₀, huL₁, sub_eq_add_neg, neg_smul]⟩
  have hφ₂_val : φ₂ h₂ = u (i, mirrorRight j, k) ∧ φ₂ 0 = u (i, j, k) ∧
      φ₂ (-h₂) = u (i, mirrorLeft j, k) :=
    ⟨by simp [φ₂, e₁, huR₂], by simp [φ₂, hu₀], by simp [φ₂, e₁, huL₂, sub_eq_add_neg, neg_smul]⟩
  simp only [discreteNormLaplacian_apply, standardLaplacianWeights_fst,
    standardLaplacianWeights_snd]
  have hdiff : t k * ((h₁ ^ 2)⁻¹ * (u (mirrorRight i, j, k) - 2 * u (i, j, k) +
      u (mirrorLeft i, j, k)) + (h₂ ^ 2)⁻¹ * (u (i, mirrorRight j, k) - 2 * u (i, j, k) +
      u (i, mirrorLeft j, k))) - t k * Δ f x =
      t k * (((φ₁ h₁ - 2 * φ₁ 0 + φ₁ (-h₁)) * (h₁ ^ 2)⁻¹ - iteratedDeriv 2 φ₁ 0) +
        ((φ₂ h₂ - 2 * φ₂ 0 + φ₂ (-h₂)) * (h₂ ^ 2)⁻¹ - iteratedDeriv 2 φ₂ 0)) := by
    rw [hlap, hφ₁_val.1, hφ₁_val.2.1, hφ₁_val.2.2, hφ₂_val.1, hφ₂_val.2.1, hφ₂_val.2.2]
    ring
  rw [hdiff, abs_mul]
  have hsum_le : |((φ₁ h₁ - 2 * φ₁ 0 + φ₁ (-h₁)) * (h₁ ^ 2)⁻¹ - iteratedDeriv 2 φ₁ 0) +
      ((φ₂ h₂ - 2 * φ₂ 0 + φ₂ (-h₂)) * (h₂ ^ 2)⁻¹ - iteratedDeriv 2 φ₂ 0)| ≤
      M / 12 * (h₁ ^ 2 + h₂ ^ 2) :=
    (abs_add_le _ _).trans ((add_le_add hb₁ hb₂).trans_eq (by ring))
  exact (mul_le_mul_of_nonneg_left hsum_le (abs_nonneg _)).trans_eq (by ring)

private lemma grid_stencil_mem_closedBall {N₁ N₂ : ℕ} (x₀ : EuclideanSpace ℝ (Fin 2))
    (i : Fin N₁) (j : Fin N₂) {h₁ h₂ s r : ℝ} (hr₁ : |h₁| ≤ r) (hr₂ : |h₂| ≤ r)
    (hs : |s| ≤ r) (a : Fin 2) :
    !₂[x₀ 0 + (i : ℝ) * h₁, x₀ 1 + (j : ℝ) * h₂] + s • EuclideanSpace.single a (1 : ℝ) ∈
      Metric.closedBall x₀ (((N₁ : ℝ) + N₂ + 2) * r) := by
  rw [Metric.mem_closedBall, dist_eq_norm]
  have hdecomp : !₂[x₀ 0 + (i : ℝ) * h₁, x₀ 1 + (j : ℝ) * h₂] +
      s • EuclideanSpace.single a (1 : ℝ) - x₀ =
      ((i.1 : ℝ) * h₁) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        ((j.1 : ℝ) * h₂) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) +
        s • EuclideanSpace.single a (1 : ℝ) := by
    ext b; fin_cases b <;> simp <;> ring
  have hunit : ∀ (c : Fin 2) (t : ℝ), ‖t • EuclideanSpace.single c (1 : ℝ)‖ = |t| := fun c t ↦ by
    rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]
  have hle_coord : ∀ (k N : ℕ) (hk : k ≤ N) {h : ℝ} (hh : |h| ≤ r),
      |(k : ℝ) * h| ≤ (N : ℝ) * r := fun k N hk h hh ↦ by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
    exact mul_le_mul (Nat.cast_le.mpr hk) hh (abs_nonneg h) (Nat.cast_nonneg N)
  have hr_nonneg : 0 ≤ r := (abs_nonneg s).trans hs
  rw [hdecomp]
  calc ‖((i.1 : ℝ) * h₁) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          ((j.1 : ℝ) * h₂) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) +
          s • EuclideanSpace.single a (1 : ℝ)‖
      ≤ ‖((i.1 : ℝ) * h₁) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          ((j.1 : ℝ) * h₂) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ +
          ‖s • EuclideanSpace.single a (1 : ℝ)‖ := norm_add_le _ _
    _ ≤ ‖((i.1 : ℝ) * h₁) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ +
          ‖((j.1 : ℝ) * h₂) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ +
          ‖s • EuclideanSpace.single a (1 : ℝ)‖ := add_le_add (norm_add_le _ _) le_rfl
    _ = |(i.1 : ℝ) * h₁| + |(j.1 : ℝ) * h₂| + |s| := by simp only [hunit]
    _ ≤ N₁ * r + N₂ * r + r :=
        add_le_add (add_le_add (hle_coord i.1 N₁ i.2.le hr₁) (hle_coord j.1 N₂ j.2.le hr₂)) hs
    _ ≤ ((N₁ : ℝ) + N₂ + 2) * r := by rw [add_mul, add_mul]; linarith

/-- Second-order Taylor consistency of `discreteNormLaplacian` with `standardLaplacianWeights`
on `ContDiff ℝ 4` functions at interior grid points `(i, j, k)`: for any step-size bound `r > 0`,
there exists a uniform constant `C ≥ 0` such that the discretization error is bounded by
`|t k| * C * (h₁ ^ 2 + h₂ ^ 2)` for all nonzero `|h₁|, |h₂| ≤ r`. -/
theorem discreteNormLaplacian_sampleGrid_taylor_consistency {N₁ N₂ K : ℕ} (t : Fin K → ℝ)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ 4 f) (x₀ : EuclideanSpace ℝ (Fin 2))
    {i : Fin N₁} {j : Fin N₂} (k : Fin K)
    (hi₀ : 0 < i.1) (hi₁ : i.1 + 1 < N₁) (hj₀ : 0 < j.1) (hj₁ : j.1 + 1 < N₂)
    {r : ℝ} (hr : 0 < r) :
    ∃ C ≥ 0, ∀ h₁ h₂ : ℝ, h₁ ≠ 0 → h₂ ≠ 0 → |h₁| ≤ r → |h₂| ≤ r →
      let x : EuclideanSpace ℝ (Fin 2) := !₂[x₀ 0 + (i : ℝ) * h₁, x₀ 1 + (j : ℝ) * h₂]
      |discreteNormLaplacian N₁ N₂ K t (standardLaplacianWeights h₁ h₂).1
          (standardLaplacianWeights h₁ h₂).2 (sampleGrid f x₀ h₁ h₂) (i, j, k) -
        t k * Δ f x| ≤ |t k| * C * (h₁ ^ 2 + h₂ ^ 2) := by
  let R : ℝ := ((N₁ : ℝ) + N₂ + 2) * r
  have hR_nonneg : 0 ≤ R := mul_nonneg (by positivity) hr.le
  obtain ⟨M, hM⟩ := (isCompact_closedBall x₀ R).exists_bound_of_continuousOn
    (hf.continuous_iteratedFDeriv le_rfl).continuousOn
  have hM_nonneg : 0 ≤ M := (norm_nonneg _).trans (hM x₀ (Metric.mem_closedBall_self hR_nonneg))
  refine ⟨M / 12, div_nonneg hM_nonneg (by norm_num), fun h₁ h₂ hh₁ hh₂ hr₁ hr₂ ↦ ?_⟩
  dsimp only
  let x : EuclideanSpace ℝ (Fin 2) := !₂[x₀ 0 + (i : ℝ) * h₁, x₀ 1 + (j : ℝ) * h₂]
  have hM₁ : ∀ s ∈ Icc (-|h₁|) |h₁|,
      ‖iteratedFDeriv ℝ 4 f (x + s • EuclideanSpace.single 0 1)‖ ≤ M := fun s hs ↦
    hM _ (grid_stencil_mem_closedBall x₀ i j hr₁ hr₂
      (abs_le.mpr ⟨by linarith [hs.1, hr₁], by linarith [hs.2, hr₁]⟩) 0)
  have hM₂ : ∀ s ∈ Icc (-|h₂|) |h₂|,
      ‖iteratedFDeriv ℝ 4 f (x + s • EuclideanSpace.single 1 1)‖ ≤ M := fun s hs ↦
    hM _ (grid_stencil_mem_closedBall x₀ i j hr₁ hr₂
      (abs_le.mpr ⟨by linarith [hs.1, hr₂], by linarith [hs.2, hr₂]⟩) 1)
  have hR₁ : sampleGrid (N₁ := N₁) (N₂ := N₂) (K := K) f x₀ h₁ h₂ (mirrorRight i, j, k) =
      f (x + h₁ • EuclideanSpace.single 0 1) :=
    congrArg f (by ext a; fin_cases a <;> simp [x, mirrorRight_val_of_lt hi₁]; ring)
  have hL₁ : sampleGrid (N₁ := N₁) (N₂ := N₂) (K := K) f x₀ h₁ h₂ (mirrorLeft i, j, k) =
      f (x - h₁ • EuclideanSpace.single 0 1) :=
    congrArg f (by ext a; fin_cases a <;> simp [x, mirrorLeft_val_of_pos hi₀,
      Nat.cast_sub (Nat.succ_le_of_lt hi₀)]; ring)
  have hR₂ : sampleGrid (N₁ := N₁) (N₂ := N₂) (K := K) f x₀ h₁ h₂ (i, mirrorRight j, k) =
      f (x + h₂ • EuclideanSpace.single 1 1) :=
    congrArg f (by ext a; fin_cases a <;> simp [x, mirrorRight_val_of_lt hj₁]; ring)
  have hL₂ : sampleGrid (N₁ := N₁) (N₂ := N₂) (K := K) f x₀ h₁ h₂ (i, mirrorLeft j, k) =
      f (x - h₂ • EuclideanSpace.single 1 1) :=
    congrArg f (by ext a; fin_cases a <;> simp [x, mirrorLeft_val_of_pos hj₀,
      Nat.cast_sub (Nat.succ_le_of_lt hj₀)]; ring)
  exact discreteNormLaplacian_stencil_taylor_bound t hf hh₁ hh₂ hM₁ hM₂ i j k rfl hR₁ hL₁ hR₂ hL₂

/-- Disproof showing that `preprintLaplacianWeights` (`h₁⁻¹, h₂⁻¹` instead of
`(h₁ ^ 2)⁻¹, (h₂ ^ 2)⁻¹`) fails consistency on `f(x) = ‖x‖ ^ 2` (`Δ f ≡ 4`): at interior grid
point `(1, 1, 0)` with `t ≡ 1`, `preprintLaplacianWeights` yields `2 * h₁ + 2 * h₂` (evaluating to
`8 ≠ 4` at `h₁ = h₂ = 2`, and tending to `0 ≠ 4` as `h → 0`). -/
theorem erratum_preprintLaplacianWeights_inconsistent :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ‖y‖ ^ 2
    ContDiff ℝ 4 f ∧
      (∀ x, Δ f x = 4) ∧
      (∀ {h₁ h₂ : ℝ}, h₁ ≠ 0 → h₂ ≠ 0 →
        discreteNormLaplacian 3 3 1 (fun _ ↦ 1) (preprintLaplacianWeights h₁ h₂).1
            (preprintLaplacianWeights h₁ h₂).2 (sampleGrid f 0 h₁ h₂) (1, 1, 0) =
          2 * h₁ + 2 * h₂) ∧
      discreteNormLaplacian 3 3 1 (fun _ ↦ 1) (preprintLaplacianWeights 2 2).1
          (preprintLaplacianWeights 2 2).2 (sampleGrid f 0 2 2) (1, 1, 0) ≠
        1 * Δ f !₂[2, 2] ∧
      Tendsto (fun h ↦ discreteNormLaplacian 3 3 1 (fun _ ↦ 1) (preprintLaplacianWeights h h).1
          (preprintLaplacianWeights h h).2 (sampleGrid f 0 h h) (1, 1, 0))
        (𝓝[≠] 0) (𝓝 0) := by
  intro f
  have hf : ContDiff ℝ 4 f := by
    have heq : f = fun y : EuclideanSpace ℝ (Fin 2) ↦
        (EuclideanSpace.proj 0 y) ^ 2 + (EuclideanSpace.proj 1 y) ^ 2 := by
      ext y; simp [f, EuclideanSpace.norm_sq_eq]
    rw [heq]
    exact (((EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff).pow 2).add
      (((EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff).pow 2)
  have hlap : ∀ x, Δ f x = 4 := fun x ↦ by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
      (EuclideanSpace.basisFun (Fin 2) ℝ)]
    have hdir : ∀ a : Fin 2,
        iteratedFDeriv ℝ 2 f x ![EuclideanSpace.basisFun (Fin 2) ℝ a,
          EuclideanSpace.basisFun (Fin 2) ℝ a] = 2 := fun a ↦ by
      let e := EuclideanSpace.basisFun (Fin 2) ℝ a
      have he : ‖e‖ = 1 := by simp [e]
      have hid := iteratedDeriv_lineSlice hf x e (n := 2) (by omega) 0
      rw [zero_smul, add_zero] at hid
      have hfun : (fun s : ℝ ↦ f (x + s • e)) =
          fun s ↦ ‖x‖ ^ 2 + (2 * @inner ℝ _ _ x e) * s + s ^ 2 := by
        ext s
        have hsq := norm_add_sq_real x (s • e)
        simp only [f, hsq, real_inner_smul_right, norm_smul, Real.norm_eq_abs, sq_abs, he, mul_one]
        ring
      have hderiv1 : deriv (fun s : ℝ ↦ f (x + s • e)) =
          fun s ↦ 2 * @inner ℝ _ _ x e + 2 * s := by
        ext s
        have hd : HasDerivAt (fun τ : ℝ ↦ ‖x‖ ^ 2 + (2 * @inner ℝ _ _ x e) * τ + τ ^ 2)
            (2 * @inner ℝ _ _ x e + 2 * s) s := by
          have hadd := ((hasDerivAt_const s (‖x‖ ^ 2)).add ((hasDerivAt_id s).const_mul
            (2 * @inner ℝ _ _ x e))).add ((hasDerivAt_id s).mul (hasDerivAt_id s))
          refine (hadd.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ ?_)
          · simp; ring
          · simp [sq]
        rw [hfun]; exact hd.deriv
      have hderiv2 : iteratedDeriv 2 (fun s : ℝ ↦ f (x + s • e)) 0 = 2 := by
        rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv1]
        have hd2 : HasDerivAt (fun s : ℝ ↦ 2 * @inner ℝ _ _ x e + 2 * s) 2 0 := by
          have hadd := (hasDerivAt_const (0 : ℝ) (2 * @inner ℝ _ _ x e)).add
            ((hasDerivAt_id 0).const_mul 2)
          refine (hadd.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ ?_)
          · simp
          · simp
        exact hd2.deriv
      change iteratedFDeriv ℝ 2 f x ![e, e] = 2
      have hfun_eq : (fun _ : Fin 2 ↦ e) = ![e, e] := by ext i; fin_cases i <;> rfl
      rw [← hfun_eq]
      linarith [hid, hderiv2]
    simp only [Fin.sum_univ_two, EuclideanSpace.basisFun_apply] at hdir ⊢
    simp only [hdir]
    norm_num
  have hval : ∀ {h₁ h₂ : ℝ}, h₁ ≠ 0 → h₂ ≠ 0 →
      discreteNormLaplacian 3 3 1 (fun _ ↦ 1) (preprintLaplacianWeights h₁ h₂).1
          (preprintLaplacianWeights h₁ h₂).2 (sampleGrid f 0 h₁ h₂) (1, 1, 0) =
        2 * h₁ + 2 * h₂ := fun {h₁ h₂} hh₁ hh₂ ↦ by
    simp only [discreteNormLaplacian_apply, preprintLaplacianWeights_fst,
      preprintLaplacianWeights_snd, sampleGrid_apply, mirrorRight_def, mirrorLeft_def]
    have hnorm : ∀ a b : ℝ,
        f !₂[(0 : EuclideanSpace ℝ (Fin 2)) 0 + a, (0 : EuclideanSpace ℝ (Fin 2)) 1 + b] =
          a ^ 2 + b ^ 2 := fun a b ↦ by
      simp [f, EuclideanSpace.norm_sq_eq]
    simp only [Fin.val_one, Nat.cast_one, Nat.cast_zero, one_add_one_eq_two,
      Nat.reduceLT, ↓reduceDIte, one_ne_zero, ↓reduceIte, Nat.add_one_sub_one, one_mul, zero_mul,
      hnorm]
    field_simp [hh₁, hh₂]
    ring
  refine ⟨hf, hlap, hval, ?_, ?_⟩
  · rw [hval (by norm_num) (by norm_num), hlap !₂[2, 2]]
    norm_num
  · have hcongr : (fun h ↦ discreteNormLaplacian 3 3 1 (fun _ ↦ 1)
          (preprintLaplacianWeights h h).1 (preprintLaplacianWeights h h).2
          (sampleGrid f 0 h h) (1, 1, 0)) =ᶠ[𝓝[≠] (0 : ℝ)] fun h ↦ 4 * h := by
      filter_upwards [self_mem_nhdsWithin] with h hh
      rw [hval hh hh]
      ring
    refine Tendsto.congr' hcongr.symm ?_
    have ht : Tendsto (fun h : ℝ ↦ (4 : ℝ) * h) (𝓝 (0 : ℝ)) (𝓝 ((4 : ℝ) * 0)) :=
      (continuous_const.mul continuous_id).continuousAt.tendsto
    rw [mul_zero] at ht
    exact ht.mono_left nhdsWithin_le_nhds

/-- Discrete scale-normalized gradient operator on `ImageSpace N₁ N₂ K` with forward differences
and homogeneous Neumann boundary clamping (`clampSucc`). -/
noncomputable def discreteScaleGrad (N₁ N₂ K : ℕ) (t : Fin K → ℝ) (b h₁ h₂ : ℝ) :
    ImageSpace N₁ N₂ K →L[ℝ] GradFieldSpace N₁ N₂ K where
  toFun u := WithLp.toLp 2 fun p : DiscreteGrid N₁ N₂ K ↦
    !₂[√(t p.2.2) * (u (clampSucc p.1, p.2.1, p.2.2) - u p) / h₁,
      √(t p.2.2) * (u (p.1, clampSucc p.2.1, p.2.2) - u p) / h₂,
      (u (p.1, p.2.1, clampSucc p.2.2) - u p) / (b - 1)]
  map_add' u v := by
    ext p c
    fin_cases c <;> simp <;> ring
  map_smul' c u := by
    ext p a
    fin_cases a <;> simp <;> ring
  cont := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p ↦ ?_)
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun c ↦ ?_)
    fin_cases c <;> dsimp <;> fun_prop

/-- Coordinate vector evaluation of `Papers.«arxiv-2307.15489».discreteScaleGrad`. -/
@[simp, grind =]
theorem discreteScaleGrad_apply (N₁ N₂ K : ℕ) (t : Fin K → ℝ) (b h₁ h₂ : ℝ)
    (u : ImageSpace N₁ N₂ K) (p : DiscreteGrid N₁ N₂ K) :
    discreteScaleGrad N₁ N₂ K t b h₁ h₂ u p =
      !₂[√(t p.2.2) * (u (clampSucc p.1, p.2.1, p.2.2) - u p) / h₁,
        √(t p.2.2) * (u (p.1, clampSucc p.2.1, p.2.2) - u p) / h₂,
        (u (p.1, p.2.1, clampSucc p.2.2) - u p) / (b - 1)] := rfl

/-- Scale-derivative identity on an exponential grid: at non-terminal scale `k + 1 < K`,
`t_k * (u_{i,j,k+1} - u_{i,j,k}) / (t_{k+1} - t_k) = (u_{i,j,k+1} - u_{i,j,k}) / (b - 1)`. -/
theorem discreteScaleGrad_expScaleGrid_two {N₁ N₂ K : ℕ} {tMin b : ℝ}
    (htMin : 0 < tMin) (hb : 1 < b) (u : ImageSpace N₁ N₂ K)
    (i : Fin N₁) (j : Fin N₂) {k : Fin K} (hk : k.1 + 1 < K) :
    expScaleGrid tMin b k.1 * (u (i, j, clampSucc k) - u (i, j, k)) /
        (expScaleGrid tMin b (clampSucc k).1 - expScaleGrid tMin b k.1) =
      (u (i, j, clampSucc k) - u (i, j, k)) / (b - 1) := by
  have hclamp : (clampSucc k : ℕ) = k.1 + 1 := by simp [clampSucc_def, hk]
  have ht_pos : 0 < expScaleGrid tMin b k.1 := expScaleGrid_pos htMin (zero_lt_one.trans hb) k.1
  have hb_sub : b - 1 ≠ 0 := sub_ne_zero.mpr hb.ne'
  rw [hclamp, expScaleGrid_succ]
  have hden : b * expScaleGrid tMin b k.1 - expScaleGrid tMin b k.1 =
      (b - 1) * expScaleGrid tMin b k.1 := by ring
  rw [hden]
  field_simp [ht_pos.ne', hb_sub]

/-- Combined third-order discrete TV-ULoG operator `discreteScaleGrad ∘ discreteNormLaplacian`. -/
noncomputable def tvUlogOp (N₁ N₂ K : ℕ) (t : Fin K → ℝ) (w₁ w₂ b h₁ h₂ : ℝ) :
    ImageSpace N₁ N₂ K →L[ℝ] GradFieldSpace N₁ N₂ K :=
  (discreteScaleGrad N₁ N₂ K t b h₁ h₂).comp (discreteNormLaplacian N₁ N₂ K t w₁ w₂)

/-- Definitional unfolding of `Papers.«arxiv-2307.15489».tvUlogOp`. -/
theorem tvUlogOp_def (N₁ N₂ K : ℕ) (t : Fin K → ℝ) (w₁ w₂ b h₁ h₂ : ℝ) :
    tvUlogOp N₁ N₂ K t w₁ w₂ b h₁ h₂ =
      (discreteScaleGrad N₁ N₂ K t b h₁ h₂).comp (discreteNormLaplacian N₁ N₂ K t w₁ w₂) := rfl

/-- Evaluation of `Papers.«arxiv-2307.15489».tvUlogOp`. -/
@[simp, grind =]
theorem tvUlogOp_apply (N₁ N₂ K : ℕ) (t : Fin K → ℝ) (w₁ w₂ b h₁ h₂ : ℝ)
    (u : ImageSpace N₁ N₂ K) :
    tvUlogOp N₁ N₂ K t w₁ w₂ b h₁ h₂ u =
      discreteScaleGrad N₁ N₂ K t b h₁ h₂ (discreteNormLaplacian N₁ N₂ K t w₁ w₂ u) := rfl

/-- `tvUlogOp` annihilates constant scale-space arrays `c • toLp 2 1`. -/
theorem tvUlogOp_const_eq_zero (N₁ N₂ K : ℕ) (t : Fin K → ℝ) (w₁ w₂ b h₁ h₂ c : ℝ) :
    tvUlogOp N₁ N₂ K t w₁ w₂ b h₁ h₂ (c • WithLp.toLp 2 (1 : DiscreteGrid N₁ N₂ K → ℝ)) = 0 := by
  have hconst : c • WithLp.toLp 2 (1 : DiscreteGrid N₁ N₂ K → ℝ) =
      WithLp.toLp 2 (Function.const _ c) := by ext p; simp
  rw [tvUlogOp_apply, hconst, discreteNormLaplacian_const_eq_zero, map_zero]

/-- Nontriviality witness: on a `3 × 1 × 1` grid with unit parameters, `tvUlogOp` is nonzero. -/
theorem tvUlogOp_ne_zero_three :
    tvUlogOp 3 1 1 (fun _ ↦ 1) 1 1 2 1 1 ≠ 0 := by
  intro hzero
  let u : ImageSpace 3 1 1 := WithLp.toLp 2 fun p ↦ if p.1 = 0 then (1 : ℝ) else 0
  have heval : (tvUlogOp 3 1 1 (fun _ ↦ 1) 1 1 2 1 1 u) (0, 0, 0) 0 = 0 := by
    rw [hzero]
    simp
  have hcomp : (tvUlogOp 3 1 1 (fun _ ↦ 1) 1 1 2 1 1 u) (0, 0, 0) 0 = 3 := by
    simp only [tvUlogOp_apply, discreteScaleGrad_apply, discreteNormLaplacian_apply,
      mirrorRight_def, mirrorLeft_def, clampSucc_def]
    norm_num [u]
  linarith

end DiscreteOperators

/-! ### 4. Discrete Scale-Normalized TV & TV-ULoG Optimization Problem -/

section DiscreteTVOptimization

/-- Isotropic discrete scale-normalized total variation `∑ p, ‖v p‖`. -/
noncomputable def discreteNormTV {ι : Type*} [Fintype ι]
    (v : PiLp 2 (fun _ : ι ↦ EuclideanSpace ℝ (Fin 3))) : ℝ :=
  ∑ p, ‖v p‖

/-- Definitional unfolding of `Papers.«arxiv-2307.15489».discreteNormTV`. -/
theorem discreteNormTV_def {ι : Type*} [Fintype ι]
    (v : PiLp 2 (fun _ : ι ↦ EuclideanSpace ℝ (Fin 3))) :
    discreteNormTV v = ∑ p, ‖v p‖ := rfl

/-- Discrete TV-ULoG objective `∑ p, ‖(A u) p‖` for a bounded linear operator `A`. -/
noncomputable def tvUlogObj {κ : Type*} [Fintype κ] {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (A : H →L[ℝ] PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3))) (u : H) : ℝ :=
  ∑ p, ‖(A u) p‖

/-- Definitional unfolding of `Papers.«arxiv-2307.15489».tvUlogObj`. -/
theorem tvUlogObj_def {κ : Type*} [Fintype κ] {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (A : H →L[ℝ] PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3))) (u : H) :
    tvUlogObj A u = ∑ p, ‖(A u) p‖ := rfl

/-- Identification `tvUlogObj A u = discreteNormTV (A u)`. -/
theorem tvUlogObj_eq_discreteNormTV {κ : Type*} [Fintype κ] {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (A : H →L[ℝ] PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3))) (u : H) :
    tvUlogObj A u = discreteNormTV (A u) := rfl

/-- Continuity of `tvUlogObj A` on `H`. -/
theorem continuous_tvUlogObj {κ : Type*} [Fintype κ] {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (A : H →L[ℝ] PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3))) :
    Continuous (tvUlogObj A) := by
  rw [show tvUlogObj A = fun u ↦ ∑ p, ‖(A u) p‖ from funext (tvUlogObj_def A)]
  fun_prop

/-- Global convexity of `tvUlogObj A` on `H`. -/
theorem convexOn_tvUlogObj {κ : Type*} [Fintype κ] {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (A : H →L[ℝ] PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3))) :
    ConvexOn ℝ Set.univ (tvUlogObj A) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb _ ↦ ?_⟩
  simp only [tvUlogObj_def, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  calc ‖(A (a • u + b • v)) p‖
      = ‖a • (A u) p + b • (A v) p‖ := by
        simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply]
    _ ≤ ‖a • (A u) p‖ + ‖b • (A v) p‖ := norm_add_le _ _
    _ = a * ‖(A u) p‖ + b * ‖(A v) p‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]

/-- Optimality predicate for a tube-constrained discrete TV-ULoG minimizer. -/
def IsTVULoGMinimizer {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : EuclideanSpace ℝ ι →L[ℝ] PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3)))
    (uLow uUpp : ι → ℝ) (uBar : EuclideanSpace ℝ ι) : Prop :=
  uBar ∈ discreteTube uLow uUpp ∧ ∀ u ∈ discreteTube uLow uUpp, tvUlogObj A uBar ≤ tvUlogObj A u

/-- Definitional unfolding of `Papers.«arxiv-2307.15489».IsTVULoGMinimizer`. -/
theorem isTVULoGMinimizer_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : EuclideanSpace ℝ ι →L[ℝ] PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3)))
    (uLow uUpp : ι → ℝ) (uBar : EuclideanSpace ℝ ι) :
    IsTVULoGMinimizer A uLow uUpp uBar =
      (uBar ∈ discreteTube uLow uUpp ∧
        ∀ u ∈ discreteTube uLow uUpp, tvUlogObj A uBar ≤ tvUlogObj A u) := rfl

@[simp, grind =]
theorem isTVULoGMinimizer_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : EuclideanSpace ℝ ι →L[ℝ] PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3)))
    (uLow uUpp : ι → ℝ) (uBar : EuclideanSpace ℝ ι) :
    IsTVULoGMinimizer A uLow uUpp uBar ↔
      uBar ∈ discreteTube uLow uUpp ∧
        ∀ u ∈ discreteTube uLow uUpp, tvUlogObj A uBar ≤ tvUlogObj A u := Iff.rfl

/-- Existence of a minimizer for the discrete TV-ULoG optimization problem whenever `uLow ≤ uUpp`
coordinatewise. -/
theorem exists_isTVULoGMinimizer {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : EuclideanSpace ℝ ι →L[ℝ] PiLp 2 (fun _ : κ ↦ EuclideanSpace ℝ (Fin 3)))
    {uLow uUpp : ι → ℝ} (h : ∀ p, uLow p ≤ uUpp p) :
    ∃ uBar, IsTVULoGMinimizer A uLow uUpp uBar := by
  obtain ⟨uBar, huBar, hmin⟩ := (isCompact_discreteTube uLow uUpp).exists_isMinOn
    (nonempty_discreteTube_iff.mpr h) (continuous_tvUlogObj A).continuousOn
  exact ⟨uBar, huBar, fun u hu ↦ hmin hu⟩

end DiscreteTVOptimization

/-! ### 5. Blob Region Extraction & Visualization -/

section BlobExtractionAndVisualization

/-- Six-neighbor ($\ell_1$ distance `1`) adjacency on the 3D scale-space grid `DiscreteGrid`. -/
def gridAdj {N₁ N₂ K : ℕ} (p q : DiscreteGrid N₁ N₂ K) : Prop :=
  ((p.1 : ℤ) - q.1).natAbs + ((p.2.1 : ℤ) - q.2.1).natAbs +
    ((p.2.2 : ℤ) - q.2.2).natAbs = 1

/-- Definitional unfolding of `Papers.«arxiv-2307.15489».gridAdj`. -/
theorem gridAdj_def {N₁ N₂ K : ℕ} (p q : DiscreteGrid N₁ N₂ K) :
    gridAdj p q = (((p.1 : ℤ) - q.1).natAbs + ((p.2.1 : ℤ) - q.2.1).natAbs +
      ((p.2.2 : ℤ) - q.2.2).natAbs = 1) := rfl

/-- Symmetry of `Papers.«arxiv-2307.15489».gridAdj`. -/
theorem gridAdj_comm {N₁ N₂ K : ℕ} {p q : DiscreteGrid N₁ N₂ K} :
    gridAdj p q ↔ gridAdj q p := by simp only [gridAdj_def]; omega

/-- Irreflexivity of `Papers.«arxiv-2307.15489».gridAdj`. -/
theorem gridAdj_irrefl {N₁ N₂ K : ℕ} (p : DiscreteGrid N₁ N₂ K) : ¬ gridAdj p p := by
  simp only [gridAdj_def]; omega

/-- The 6-neighbor grid graph on `DiscreteGrid N₁ N₂ K`. -/
def gridGraph (N₁ N₂ K : ℕ) : SimpleGraph (DiscreteGrid N₁ N₂ K) where
  Adj := gridAdj
  symm := ⟨fun _ _ h ↦ gridAdj_comm.mp h⟩
  loopless := ⟨gridAdj_irrefl⟩

/-- Definitional unfolding of `Papers.«arxiv-2307.15489».gridGraph`. -/
theorem gridGraph_def (N₁ N₂ K : ℕ) :
    gridGraph N₁ N₂ K =
      { Adj := gridAdj
        symm := ⟨fun _ _ h ↦ gridAdj_comm.mp h⟩
        loopless := ⟨gridAdj_irrefl⟩ } := rfl

@[simp, grind =]
theorem gridGraph_adj {N₁ N₂ K : ℕ} {p q : DiscreteGrid N₁ N₂ K} :
    (gridGraph N₁ N₂ K).Adj p q ↔ gridAdj p q := Iff.rfl

/-- Local minimizer predicate for a discrete scalar array `a : DiscreteGrid N₁ N₂ K → ℝ` on the
6-neighbor grid graph. -/
def IsDiscreteLocalMin {N₁ N₂ K : ℕ} (a : DiscreteGrid N₁ N₂ K → ℝ)
    (m : DiscreteGrid N₁ N₂ K) : Prop :=
  ∀ q, gridAdj m q → a m ≤ a q

/-- Definitional unfolding of `Papers.«arxiv-2307.15489».IsDiscreteLocalMin`. -/
theorem isDiscreteLocalMin_def {N₁ N₂ K : ℕ} (a : DiscreteGrid N₁ N₂ K → ℝ)
    (m : DiscreteGrid N₁ N₂ K) :
    IsDiscreteLocalMin a m = ∀ q, gridAdj m q → a m ≤ a q := rfl

@[simp, grind =]
theorem isDiscreteLocalMin_iff {N₁ N₂ K : ℕ} {a : DiscreteGrid N₁ N₂ K → ℝ}
    {m : DiscreteGrid N₁ N₂ K} :
    IsDiscreteLocalMin a m ↔ ∀ q, gridAdj m q → a m ≤ a q := Iff.rfl

/-- Relative threshold sublevel set `{p | a p ≤ r * a m}` associated with a reference point `m`
and relative threshold `r`. -/
def thresholdSublevel {N₁ N₂ K : ℕ} (a : DiscreteGrid N₁ N₂ K → ℝ)
    (m : DiscreteGrid N₁ N₂ K) (r : ℝ) : Set (DiscreteGrid N₁ N₂ K) :=
  {p | a p ≤ r * a m}

/-- Definitional unfolding of `Papers.«arxiv-2307.15489».thresholdSublevel`. -/
theorem thresholdSublevel_def {N₁ N₂ K : ℕ} (a : DiscreteGrid N₁ N₂ K → ℝ)
    (m : DiscreteGrid N₁ N₂ K) (r : ℝ) :
    thresholdSublevel a m r = {p | a p ≤ r * a m} := rfl

@[simp, grind =]
theorem mem_thresholdSublevel_iff {N₁ N₂ K : ℕ} {a : DiscreteGrid N₁ N₂ K → ℝ}
    {m p : DiscreteGrid N₁ N₂ K} {r : ℝ} :
    p ∈ thresholdSublevel a m r ↔ a p ≤ r * a m := Iff.rfl

private lemma mem_thresholdSublevel_self_of_nonpos {N₁ N₂ K : ℕ} {a : DiscreteGrid N₁ N₂ K → ℝ}
    {m : DiscreteGrid N₁ N₂ K} {r : ℝ} (ha : a m ≤ 0) (hr : r ≤ 1) :
    m ∈ thresholdSublevel a m r := by rw [mem_thresholdSublevel_iff]; nlinarith

private lemma thresholdSublevel_antitone {N₁ N₂ K : ℕ} (a : DiscreteGrid N₁ N₂ K → ℝ)
    {m : DiscreteGrid N₁ N₂ K} {r₁ r₂ : ℝ} (ha : a m ≤ 0) (hr : r₁ ≤ r₂) :
    thresholdSublevel a m r₂ ⊆ thresholdSublevel a m r₁ := fun _ hp ↦ by
  rw [mem_thresholdSublevel_iff] at hp ⊢; nlinarith

/-- Connected blob region extracted around `m` at relative threshold `r`, defined as the
connected component of `m` in `(gridGraph N₁ N₂ K).induce (thresholdSublevel a m r)` when
`m ∈ thresholdSublevel a m r`, and `∅` otherwise. -/
noncomputable def extractedBlobRegion {N₁ N₂ K : ℕ} (a : DiscreteGrid N₁ N₂ K → ℝ)
    (m : DiscreteGrid N₁ N₂ K) (r : ℝ) : Set (DiscreteGrid N₁ N₂ K) := by
  classical
  exact if hm : m ∈ thresholdSublevel a m r then
    Subtype.val ''
      (((gridGraph N₁ N₂ K).induce (thresholdSublevel a m r)).connectedComponentMk ⟨m, hm⟩).supp
  else ∅

/-- Membership characterization for `Papers.«arxiv-2307.15489».extractedBlobRegion`. -/
theorem mem_extractedBlobRegion_iff {N₁ N₂ K : ℕ} {a : DiscreteGrid N₁ N₂ K → ℝ}
    {m p : DiscreteGrid N₁ N₂ K} {r : ℝ} :
    p ∈ extractedBlobRegion a m r ↔
      ∃ (hm : m ∈ thresholdSublevel a m r) (hp : p ∈ thresholdSublevel a m r),
        ((gridGraph N₁ N₂ K).induce (thresholdSublevel a m r)).Reachable ⟨m, hm⟩ ⟨p, hp⟩ := by
  classical
  rw [extractedBlobRegion]
  split_ifs with hm
  · constructor
    · rintro ⟨⟨q, hq⟩, hsupp, rfl⟩
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
        at hsupp
      exact ⟨hm, hq, hsupp.symm⟩
    · rintro ⟨_, hp, hreach⟩
      exact ⟨⟨p, hp⟩, by
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
        exact hreach.symm, rfl⟩
  · exact ⟨fun hp ↦ False.elim hp, fun ⟨hm', _⟩ ↦ (hm hm').elim⟩

/-- When `a m < 0` and `r ≤ 1`, the seed point `m` belongs to `extractedBlobRegion a m r`. -/
theorem mem_extractedBlobRegion_self {N₁ N₂ K : ℕ} {a : DiscreteGrid N₁ N₂ K → ℝ}
    {m : DiscreteGrid N₁ N₂ K} {r : ℝ} (ha : a m < 0) (hr : r ≤ 1) :
    m ∈ extractedBlobRegion a m r := by
  have hm : m ∈ thresholdSublevel a m r := mem_thresholdSublevel_self_of_nonpos ha.le hr
  exact mem_extractedBlobRegion_iff.mpr ⟨hm, hm, SimpleGraph.Reachable.refl _⟩

/-- Every extracted blob region is contained in its threshold sublevel set. -/
theorem extractedBlobRegion_subset_thresholdSublevel {N₁ N₂ K : ℕ}
    (a : DiscreteGrid N₁ N₂ K → ℝ) (m : DiscreteGrid N₁ N₂ K) (r : ℝ) :
    extractedBlobRegion a m r ⊆ thresholdSublevel a m r :=
  fun _ hp ↦ (mem_extractedBlobRegion_iff.mp hp).2.1

/-- Monotonicity in threshold: when `a m ≤ 0` and `r₁ ≤ r₂`, a tighter threshold (`r₂` closer to
`1`) produces a smaller extracted blob region. -/
theorem extractedBlobRegion_antitone_threshold {N₁ N₂ K : ℕ}
    (a : DiscreteGrid N₁ N₂ K → ℝ) {m : DiscreteGrid N₁ N₂ K} {r₁ r₂ : ℝ}
    (ha : a m ≤ 0) (hr : r₁ ≤ r₂) :
    extractedBlobRegion a m r₂ ⊆ extractedBlobRegion a m r₁ := by
  intro p hp
  obtain ⟨hm₂, hp₂, hreach⟩ := mem_extractedBlobRegion_iff.mp hp
  have hsub : thresholdSublevel a m r₂ ⊆ thresholdSublevel a m r₁ :=
    thresholdSublevel_antitone a ha hr
  exact mem_extractedBlobRegion_iff.mpr ⟨hsub hm₂, hsub hp₂,
    hreach.map ((gridGraph N₁ N₂ K).induceHomOfLE hsub).toHom⟩

/-- Maximality: any connected subset of `thresholdSublevel a m r` containing `m` is contained in
`extractedBlobRegion a m r`. -/
theorem subset_extractedBlobRegion_of_connected {N₁ N₂ K : ℕ}
    (a : DiscreteGrid N₁ N₂ K → ℝ) {m : DiscreteGrid N₁ N₂ K} {r : ℝ}
    {S : Set (DiscreteGrid N₁ N₂ K)} (hS : S ⊆ thresholdSublevel a m r)
    (hm : m ∈ S) (hconn : ((gridGraph N₁ N₂ K).induce S).Connected) :
    S ⊆ extractedBlobRegion a m r := by
  intro p hp
  have hreach := hconn.preconnected ⟨m, hm⟩ ⟨p, hp⟩
  exact mem_extractedBlobRegion_iff.mpr ⟨hS hm, hS hp,
    hreach.map ((gridGraph N₁ N₂ K).induceHomOfLE hS).toHom⟩

/-- Direct spatial projection `Π₁` of a 3D scale-space set onto the 2D pixel grid. -/
def projCenter {N₁ N₂ K : ℕ} (M : Set (DiscreteGrid N₁ N₂ K)) : Set (Fin N₁ × Fin N₂) :=
  {q | ∃ k, (q.1, q.2, k) ∈ M}

/-- Definitional unfolding of `Papers.«arxiv-2307.15489».projCenter`. -/
theorem projCenter_def {N₁ N₂ K : ℕ} (M : Set (DiscreteGrid N₁ N₂ K)) :
    projCenter M = {q | ∃ k, (q.1, q.2, k) ∈ M} := rfl

@[simp, grind =]
theorem mem_projCenter_iff {N₁ N₂ K : ℕ} {M : Set (DiscreteGrid N₁ N₂ K)}
    {q : Fin N₁ × Fin N₂} :
    q ∈ projCenter M ↔ ∃ k, (q.1, q.2, k) ∈ M := Iff.rfl

/-- Anisotropic discrete Euclidean ball `B_r(i, j)` in `Fin N₁ × Fin N₂` with grid spacings
`h₁, h₂`. -/
noncomputable def discreteBall {N₁ N₂ : ℕ} (h₁ h₂ r : ℝ) (i : Fin N₁) (j : Fin N₂) :
    Set (Fin N₁ × Fin N₂) :=
  {q | √(h₁ ^ 2 * ((q.1 : ℝ) - i) ^ 2 + h₂ ^ 2 * ((q.2 : ℝ) - j) ^ 2) ≤ r}

/-- Definitional unfolding of `Papers.«arxiv-2307.15489».discreteBall`. -/
theorem discreteBall_def {N₁ N₂ : ℕ} (h₁ h₂ r : ℝ) (i : Fin N₁) (j : Fin N₂) :
    discreteBall h₁ h₂ r i j =
      {q | √(h₁ ^ 2 * ((q.1 : ℝ) - i) ^ 2 + h₂ ^ 2 * ((q.2 : ℝ) - j) ^ 2) ≤ r} := rfl

@[simp, grind =]
theorem mem_discreteBall_iff {N₁ N₂ : ℕ} {h₁ h₂ r : ℝ} {i : Fin N₁} {j : Fin N₂}
    {q : Fin N₁ × Fin N₂} :
    q ∈ discreteBall h₁ h₂ r i j ↔
      √(h₁ ^ 2 * ((q.1 : ℝ) - i) ^ 2 + h₂ ^ 2 * ((q.2 : ℝ) - j) ^ 2) ≤ r := Iff.rfl

/-- Radius monotonicity of `Papers.«arxiv-2307.15489».discreteBall`. -/
theorem discreteBall_mono_radius {N₁ N₂ : ℕ} (h₁ h₂ : ℝ) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂)
    (i : Fin N₁) (j : Fin N₂) :
    discreteBall h₁ h₂ r₁ i j ⊆ discreteBall h₁ h₂ r₂ i j :=
  fun _ hq ↦ hq.trans hr

/-- Scale-ball projection `Π₂` assigning to each `(i, j, k) ∈ M` the discrete disk of radius
`√(2 * t k)`. -/
noncomputable def projScale {N₁ N₂ K : ℕ} (t : Fin K → ℝ) (h₁ h₂ : ℝ)
    (M : Set (DiscreteGrid N₁ N₂ K)) : Set (Fin N₁ × Fin N₂) :=
  ⋃ p ∈ M, discreteBall h₁ h₂ √(2 * t p.2.2) p.1 p.2.1

/-- Definitional unfolding of `Papers.«arxiv-2307.15489».projScale`. -/
theorem projScale_def {N₁ N₂ K : ℕ} (t : Fin K → ℝ) (h₁ h₂ : ℝ)
    (M : Set (DiscreteGrid N₁ N₂ K)) :
    projScale t h₁ h₂ M = ⋃ p ∈ M, discreteBall h₁ h₂ √(2 * t p.2.2) p.1 p.2.1 := rfl

@[simp, grind =]
theorem mem_projScale_iff {N₁ N₂ K : ℕ} {t : Fin K → ℝ} {h₁ h₂ : ℝ}
    {M : Set (DiscreteGrid N₁ N₂ K)} {q : Fin N₁ × Fin N₂} :
    q ∈ projScale t h₁ h₂ M ↔ ∃ p ∈ M, q ∈ discreteBall h₁ h₂ √(2 * t p.2.2) p.1 p.2.1 := by
  simp [projScale_def]

/-- When all scale levels satisfy `0 ≤ t k`, the center projection `projCenter M` is contained in
the scale projection `projScale t h₁ h₂ M`. -/
theorem projCenter_subset_projScale {N₁ N₂ K : ℕ} {t : Fin K → ℝ} (ht : ∀ k, 0 ≤ t k)
    (h₁ h₂ : ℝ) (M : Set (DiscreteGrid N₁ N₂ K)) :
    projCenter M ⊆ projScale t h₁ h₂ M := by
  rintro ⟨i, j⟩ ⟨k, hk⟩
  refine mem_projScale_iff.mpr ⟨(i, j, k), hk, ?_⟩
  rw [mem_discreteBall_iff]
  have hzero : h₁ ^ 2 * ((i : ℝ) - i) ^ 2 + h₂ ^ 2 * ((j : ℝ) - j) ^ 2 = 0 := by ring
  rw [hzero]
  exact Real.sqrt_le_sqrt (mul_nonneg zero_le_two (ht k))

/-- Monotonicity of `Papers.«arxiv-2307.15489».projCenter`. -/
theorem projCenter_mono {N₁ N₂ K : ℕ} {M₁ M₂ : Set (DiscreteGrid N₁ N₂ K)} (hM : M₁ ⊆ M₂) :
    projCenter M₁ ⊆ projCenter M₂ :=
  fun _ ⟨k, hk⟩ ↦ ⟨k, hM hk⟩

/-- Monotonicity of `Papers.«arxiv-2307.15489».projScale`. -/
theorem projScale_mono {N₁ N₂ K : ℕ} (t : Fin K → ℝ) (h₁ h₂ : ℝ)
    {M₁ M₂ : Set (DiscreteGrid N₁ N₂ K)} (hM : M₁ ⊆ M₂) :
    projScale t h₁ h₂ M₁ ⊆ projScale t h₁ h₂ M₂ :=
  fun _ hq ↦ let ⟨p, hp, hball⟩ := mem_projScale_iff.mp hq
    mem_projScale_iff.mpr ⟨p, hM hp, hball⟩

/-- Union distributivity of `Papers.«arxiv-2307.15489».projCenter`. -/
theorem projCenter_union {N₁ N₂ K : ℕ} (M₁ M₂ : Set (DiscreteGrid N₁ N₂ K)) :
    projCenter (M₁ ∪ M₂) = projCenter M₁ ∪ projCenter M₂ := by
  ext ⟨i, j⟩
  simp only [mem_projCenter_iff, mem_union]
  aesop

/-- Union distributivity of `Papers.«arxiv-2307.15489».projScale`. -/
theorem projScale_union {N₁ N₂ K : ℕ} (t : Fin K → ℝ) (h₁ h₂ : ℝ)
    (M₁ M₂ : Set (DiscreteGrid N₁ N₂ K)) :
    projScale t h₁ h₂ (M₁ ∪ M₂) = projScale t h₁ h₂ M₁ ∪ projScale t h₁ h₂ M₂ := by
  ext q
  simp only [mem_projScale_iff, mem_union]
  aesop

/-- Every point of a constant-value plateau `P` whose exterior 6-neighbors have values at least `c`
is a discrete local minimizer of `a`. -/
theorem isDiscreteLocalMin_of_plateau {N₁ N₂ K : ℕ} {a : DiscreteGrid N₁ N₂ K → ℝ}
    {P : Set (DiscreteGrid N₁ N₂ K)} {c : ℝ}
    (hconst : ∀ p ∈ P, a p = c)
    (hext : ∀ p ∈ P, ∀ q ∉ P, gridAdj p q → c ≤ a q) :
    ∀ p ∈ P, IsDiscreteLocalMin a p := by
  intro p hp q hpq
  rw [hconst p hp]
  by_cases hq : q ∈ P
  · exact (hconst q hq).ge
  · exact hext p hp q hq hpq

/-- Exact plateau recovery: if `P` is a connected plateau on `gridGraph N₁ N₂ K` containing `m` on
which `a` takes a constant negative value `a m < 0`, and every exterior 6-neighbor `q ∉ P` of `P`
satisfies `r * a m < a q` for a relative threshold `r ≤ 1`, then `extractedBlobRegion a m r = P`. -/
theorem extractedBlobRegion_eq_plateau {N₁ N₂ K : ℕ} {a : DiscreteGrid N₁ N₂ K → ℝ}
    {m : DiscreteGrid N₁ N₂ K} {r : ℝ} {P : Set (DiscreteGrid N₁ N₂ K)}
    (hm : m ∈ P) (hconn : ((gridGraph N₁ N₂ K).induce P).Connected)
    (hconst : ∀ p ∈ P, a p = a m) (ha : a m < 0) (hr : r ≤ 1)
    (hsep : ∀ p ∈ P, ∀ q ∉ P, gridAdj p q → r * a m < a q) :
    extractedBlobRegion a m r = P := by
  have hP_sub : P ⊆ thresholdSublevel a m r := fun p hp ↦ by
    rw [mem_thresholdSublevel_iff, hconst p hp]
    nlinarith
  refine Set.Subset.antisymm ?_ (subset_extractedBlobRegion_of_connected a hP_sub hm hconn)
  intro p hp
  obtain ⟨hm_sub, hp_sub, ⟨w⟩⟩ := mem_extractedBlobRegion_iff.mp hp
  have hwalk : ∀ {u v : thresholdSublevel a m r},
      ((gridGraph N₁ N₂ K).induce (thresholdSublevel a m r)).Walk u v → u.1 ∈ P → v.1 ∈ P := by
    intro u v w'
    induction w' with
    | nil => exact id
    | @cons u x v hadj _ ih =>
      intro hu
      refine ih ?_
      by_contra hx_not
      have hlt : r * a m < a x.1 := hsep u.1 hu x.1 hx_not hadj
      have hle : a x.1 ≤ r * a m := mem_thresholdSublevel_iff.mp x.2
      linarith
  exact hwalk w hm

/-- Isolated strict-local-minimum extraction: when `a m < 0`, `r ≤ 1`, and every 6-neighbor `q` of
`m` satisfies `r * a m < a q`, `extractedBlobRegion a m r` equals the singleton `{m}`. -/
theorem extractedBlobRegion_eq_singleton_of_strict_sep {N₁ N₂ K : ℕ}
    {a : DiscreteGrid N₁ N₂ K → ℝ} {m : DiscreteGrid N₁ N₂ K} {r : ℝ}
    (ha : a m < 0) (hr : r ≤ 1) (hsep : ∀ q, gridAdj m q → r * a m < a q) :
    extractedBlobRegion a m r = {m} := by
  have hconn : ((gridGraph N₁ N₂ K).induce ({m} : Set (DiscreteGrid N₁ N₂ K))).Connected :=
    { preconnected := fun u v ↦ by
        have huv : u = v := Subtype.ext (u.2.trans v.2.symm)
        exact huv ▸ SimpleGraph.Reachable.refl u
      nonempty := ⟨⟨m, rfl⟩⟩ }
  exact extractedBlobRegion_eq_plateau (Set.mem_singleton m) hconn
    (fun _ hp ↦ congrArg a hp) ha hr (fun _ hp q _ hpq ↦ hsep q (hp ▸ hpq))

end BlobExtractionAndVisualization

end Papers.arxiv_2307_15489
