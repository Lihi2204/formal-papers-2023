module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fabian Parzer, Clemens Kirisits, and Otmar Scherzer, "Uncertainty Quantification for Scale-Space
Blob Detection", arXiv:2307.15489 (arXiv:2307.15489v1, 2023-07-28 preprint),
https://arxiv.org/abs/2307.15489. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.Conic.SecondOrderCone
public import Papers.arxiv_2307_15489.PrimalSmoothing
public import Papers.arxiv_2307_15489.BayesianTubes

/-!
# Interior-Point SOCP Reformulation and End-to-End TV-ULoG Pipeline

Formalization of the standard-form second-order cone program (SOCP), 3D-to-1D grid flattening,
interior-point SOCP reformulation (Section `\label{sssec:socp}`, `\label{pro:socp}`), and the
end-to-end discrete MCMC-tube TV-ULoG blob-extraction pipeline (`\label{fig:flowchart}`) from
Parzer, Kirisits, and Scherzer, *Uncertainty Quantification for Scale-Space Blob Detection*
(`arXiv:2307.15489v1`).

## Main declarations

- **Standard SOCP & Lorentz cone membership**: `Papers.«arxiv-2307.15489».StandardSOCP`,
  `Papers.«arxiv-2307.15489».IsSOCPFeasible`, `Papers.«arxiv-2307.15489».socpObj`,
  `Papers.«arxiv-2307.15489».IsSOCPMinimizer`,
  `Papers.«arxiv-2307.15489».isSOCPFeasible_iff_mem_secondOrderCone`,
  `Papers.«arxiv-2307.15489».convex_isSOCPFeasible`,
  `Papers.«arxiv-2307.15489».isClosed_isSOCPFeasible`.
- **Flattening & vectorized TV-ULoG**: `Papers.«arxiv-2307.15489».gridFlattenIndex`,
  `Papers.«arxiv-2307.15489».gridFlattenEquiv`, `Papers.«arxiv-2307.15489».flatOpRow`,
  `Papers.«arxiv-2307.15489».flatOpRow_gridFlattenIndex`,
  `Papers.«arxiv-2307.15489».vectorizedTvUlogObj`,
  `Papers.«arxiv-2307.15489».vectorizedTvUlogObj_gridFlattenEquiv`,
  `Papers.«arxiv-2307.15489».isTVULoGMinimizer_iff_vectorized`.
- **SOCP equivalence (`\label{pro:socp}`)**: `Papers.«arxiv-2307.15489».socpFirstHalf`,
  `Papers.«arxiv-2307.15489».socpSecondHalf`, `Papers.«arxiv-2307.15489».socpConcat`,
  `Papers.«arxiv-2307.15489».tvUlogSOCP`, `Papers.«arxiv-2307.15489».socpObj_tvUlogSOCP`,
  `Papers.«arxiv-2307.15489».isSOCPFeasible_tvUlogSOCP_iff`,
  `Papers.«arxiv-2307.15489».isSOCPMinimizer_tvUlogSOCP_of_isTVULoGMinimizer`,
  `Papers.«arxiv-2307.15489».isTVULoGMinimizer_of_isSOCPMinimizer_tvUlogSOCP`,
  `Papers.«arxiv-2307.15489».exists_isSOCPMinimizer_tvUlogSOCP`,
  `Papers.«arxiv-2307.15489».tvUlogOp_socp_and_smoothed_primal_exist`.
- **End-to-end MCMC TV-ULoG SOCP pipeline (`\label{fig:flowchart}`)**:
  `Papers.«arxiv-2307.15489».mem_discreteTube_iff_ofLp_mem_boxTube`,
  `Papers.«arxiv-2307.15489».mcmc_tvUlog_socp_pipeline`.

## Source correspondence

Anchored to `ParKirSch23_preprint.tex` (`arXiv:2307.15489v1`):

- Standard SOCP (`\label{sssec:socp}`, `\eqref{eq:socp_standard_form}`): `StandardSOCP`,
  `IsSOCPFeasible`, `socpObj`, `IsSOCPMinimizer`, `isSOCPFeasible_iff_mem_secondOrderCone`.
- Flattening (`\eqref{eq:flat_bounds}`, `\eqref{eq:flat_operator}`,
  `\eqref{eq:vectorized_tv_ulog}`): `gridFlattenIndex`, `gridFlattenEquiv`, `flatOpRow`,
  `vectorizedTvUlogObj`, `isTVULoGMinimizer_iff_vectorized`.
- SOCP reformulation (`\label{pro:socp}`, `\eqref{eq:transform_to_socp}`, `\eqref{eq:bound_trick}`,
  `\eqref{eq:bound_trick2}`): `tvUlogSOCP`, `isSOCPFeasible_tvUlogSOCP_iff`,
  `isSOCPMinimizer_tvUlogSOCP_of_isTVULoGMinimizer`,
  `isTVULoGMinimizer_of_isSOCPMinimizer_tvUlogSOCP`, `exists_isSOCPMinimizer_tvUlogSOCP`.
- End-to-end workflow (`\label{fig:flowchart}`, `\label{alg:credible_tubes}`,
  `\label{subsec:extraction}`, `\label{subsec:visualization}`):
  `mem_discreteTube_iff_ofLp_mem_boxTube`, `mcmc_tvUlog_socp_pipeline`.
-/

@[expose] public section

namespace Papers.arxiv_2307_15489

open Set
open scoped InnerProduct InnerProductSpace Topology

/-! ### 1. Standard Second-Order Cone Program -/

section StandardSOCP

/-- Standard-form second-order cone program on `ℝ^n` with `m` Lorentz cone constraints of
dimensions `ni i` and `p` linear equality constraints. -/
structure StandardSOCP (n m p : ℕ) where
  /-- Linear objective vector `ξ ∈ ℝ^n`. -/
  xi : EuclideanSpace ℝ (Fin n)
  /-- Dimensions `n_i` of the second-order cone constraints for `i : Fin m`. -/
  ni : Fin m → ℕ
  /-- Linear operators `B_i : ℝ^n →L[ℝ] ℝ^{n_i}` in the cone constraints. -/
  B : (i : Fin m) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (ni i))
  /-- Translation vectors `c_i ∈ ℝ^{n_i}` in the cone constraints. -/
  c : (i : Fin m) → EuclideanSpace ℝ (Fin (ni i))
  /-- Linear cone-bound vectors `d_i ∈ ℝ^n`. -/
  d : Fin m → EuclideanSpace ℝ (Fin n)
  /-- Affine cone-bound offsets `η_i ∈ ℝ`. -/
  eta : Fin m → ℝ
  /-- Equality-constraint linear operator `H : ℝ^n →L[ℝ] ℝ^p`. -/
  H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin p)
  /-- Equality-constraint right-hand side `h ∈ ℝ^p`. -/
  h : EuclideanSpace ℝ (Fin p)

section

variable {n m p : ℕ} (P : StandardSOCP n m p)

/-- Feasibility predicate for `Papers.«arxiv-2307.15489».StandardSOCP`. -/
def IsSOCPFeasible (v : EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ i : Fin m, ‖P.B i v + P.c i‖ ≤ ⟪P.d i, v⟫_ℝ + P.eta i) ∧ P.H v = P.h

/-- Definitional unfolding of `Papers.«arxiv-2307.15489».IsSOCPFeasible`. -/
theorem isSOCPFeasible_def (v : EuclideanSpace ℝ (Fin n)) :
    IsSOCPFeasible P v =
      ((∀ i : Fin m, ‖P.B i v + P.c i‖ ≤ ⟪P.d i, v⟫_ℝ + P.eta i) ∧ P.H v = P.h) := rfl

/-- Equivalence characterizing `Papers.«arxiv-2307.15489».IsSOCPFeasible`. -/
@[simp, grind =]
theorem isSOCPFeasible_iff {v : EuclideanSpace ℝ (Fin n)} :
    IsSOCPFeasible P v ↔
      (∀ i : Fin m, ‖P.B i v + P.c i‖ ≤ ⟪P.d i, v⟫_ℝ + P.eta i) ∧ P.H v = P.h := Iff.rfl

/-- Linear objective `⟪P.xi, v⟫_ℝ` of a standard SOCP `P`. -/
noncomputable def socpObj (v : EuclideanSpace ℝ (Fin n)) : ℝ := ⟪P.xi, v⟫_ℝ

/-- Definitional unfolding of `Papers.«arxiv-2307.15489».socpObj`. -/
theorem socpObj_def (v : EuclideanSpace ℝ (Fin n)) : socpObj P v = ⟪P.xi, v⟫_ℝ := rfl

/-- Evaluation of `Papers.«arxiv-2307.15489».socpObj` at `v`. -/
@[simp, grind =]
theorem socpObj_apply (v : EuclideanSpace ℝ (Fin n)) : socpObj P v = ⟪P.xi, v⟫_ℝ := rfl

/-- Optimality predicate for a minimizer of `Papers.«arxiv-2307.15489».StandardSOCP`. -/
def IsSOCPMinimizer (vBar : EuclideanSpace ℝ (Fin n)) : Prop :=
  IsSOCPFeasible P vBar ∧ ∀ v, IsSOCPFeasible P v → socpObj P vBar ≤ socpObj P v

/-- Definitional unfolding of `Papers.«arxiv-2307.15489».IsSOCPMinimizer`. -/
theorem isSOCPMinimizer_def (vBar : EuclideanSpace ℝ (Fin n)) :
    IsSOCPMinimizer P vBar =
      (IsSOCPFeasible P vBar ∧ ∀ v, IsSOCPFeasible P v → socpObj P vBar ≤ socpObj P v) := rfl

/-- Equivalence characterizing `Papers.«arxiv-2307.15489».IsSOCPMinimizer`. -/
@[simp, grind =]
theorem isSOCPMinimizer_iff {vBar : EuclideanSpace ℝ (Fin n)} :
    IsSOCPMinimizer P vBar ↔
      IsSOCPFeasible P vBar ∧ ∀ v, IsSOCPFeasible P v → socpObj P vBar ≤ socpObj P v := Iff.rfl

/-- Cone-membership bridge: SOCP feasibility is equivalent to `ProperCone.secondOrderCone`
membership for every block together with `P.H v = P.h`. -/
theorem isSOCPFeasible_iff_mem_secondOrderCone (v : EuclideanSpace ℝ (Fin n)) :
    IsSOCPFeasible P v ↔
      (∀ i : Fin m, WithLp.toLp 2 (⟪P.d i, v⟫_ℝ + P.eta i, P.B i v + P.c i) ∈
        ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin (P.ni i)))) ∧ P.H v = P.h := by
  simp only [isSOCPFeasible_iff, ProperCone.mem_secondOrderCone_iff, WithLp.toLp_fst,
    WithLp.toLp_snd]

/-- The feasible set `{v | IsSOCPFeasible P v}` of any `StandardSOCP` is convex. -/
theorem convex_isSOCPFeasible : Convex ℝ {v | IsSOCPFeasible P v} := by
  intro u hu v hv a b ha hb hab
  rw [Set.mem_ofPred_eq, isSOCPFeasible_iff] at hu hv ⊢
  refine ⟨fun i ↦ ?_, by simp only [map_add, map_smul, hu.2, hv.2, ← add_smul, hab, one_smul]⟩
  have hlin : P.B i (a • u + b • v) + P.c i =
      a • (P.B i u + P.c i) + b • (P.B i v + P.c i) := by
    simp only [map_add, map_smul, smul_add]
    calc a • P.B i u + b • P.B i v + P.c i
        = a • P.B i u + b • P.B i v + (a • P.c i + b • P.c i) := by
          rw [← add_smul, hab, one_smul]
      _ = (a • P.B i u + a • P.c i) + (b • P.B i v + b • P.c i) := by abel
  have hlin_r : ⟪P.d i, a • u + b • v⟫_ℝ + P.eta i =
      a * (⟪P.d i, u⟫_ℝ + P.eta i) + b * (⟪P.d i, v⟫_ℝ + P.eta i) := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    linear_combination -(P.eta i) * hab
  rw [hlin, hlin_r]
  calc ‖a • (P.B i u + P.c i) + b • (P.B i v + P.c i)‖
      ≤ ‖a • (P.B i u + P.c i)‖ + ‖b • (P.B i v + P.c i)‖ := norm_add_le _ _
    _ = a * ‖P.B i u + P.c i‖ + b * ‖P.B i v + P.c i‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * (⟪P.d i, u⟫_ℝ + P.eta i) + b * (⟪P.d i, v⟫_ℝ + P.eta i) :=
        add_le_add (mul_le_mul_of_nonneg_left (hu.1 i) ha)
          (mul_le_mul_of_nonneg_left (hv.1 i) hb)

/-- The feasible set `{v | IsSOCPFeasible P v}` of any `StandardSOCP` is closed. -/
theorem isClosed_isSOCPFeasible : IsClosed {v | IsSOCPFeasible P v} := by
  have heq : {v | IsSOCPFeasible P v} =
      (⋂ i : Fin m, {v | ‖P.B i v + P.c i‖ ≤ ⟪P.d i, v⟫_ℝ + P.eta i}) ∩
        (P.H ⁻¹' {P.h}) := by ext v; simp [isSOCPFeasible_iff]
  rw [heq]
  exact IsClosed.inter (isClosed_iInter fun i ↦ isClosed_le (by fun_prop) (by fun_prop))
    (isClosed_singleton.preimage P.H.continuous)

end

end StandardSOCP

/-! ### 2. Grid Flattening & Vectorized TV-ULoG Problem -/

section GridFlattening

/-- Explicit 0-based bijection `σ(i, j, k) = i * (N₂ * K) + j * K + k` flattening
`DiscreteGrid N₁ N₂ K` to `Fin (N₁ * N₂ * K)`. -/
def gridFlattenIndex (N₁ N₂ K : ℕ) : DiscreteGrid N₁ N₂ K ≃ Fin (N₁ * N₂ * K) where
  toFun p := ⟨p.1.1 * (N₂ * K) + p.2.1.1 * K + p.2.2.1, by
    have hjk : p.2.1.1 * K + p.2.2.1 < N₂ * K := by
      calc p.2.1.1 * K + p.2.2.1 < p.2.1.1 * K + K := Nat.add_lt_add_left p.2.2.isLt _
        _ = (p.2.1.1 + 1) * K := by ring
        _ ≤ N₂ * K := Nat.mul_le_mul_right K p.2.1.isLt
    calc p.1.1 * (N₂ * K) + p.2.1.1 * K + p.2.2.1
        = p.1.1 * (N₂ * K) + (p.2.1.1 * K + p.2.2.1) := Nat.add_assoc _ _ _
      _ < p.1.1 * (N₂ * K) + N₂ * K := Nat.add_lt_add_left hjk _
      _ = (p.1.1 + 1) * (N₂ * K) := by ring
      _ ≤ N₁ * (N₂ * K) := Nat.mul_le_mul_right (N₂ * K) p.1.isLt
      _ = N₁ * N₂ * K := (Nat.mul_assoc N₁ N₂ K).symm⟩
  invFun ℓ :=
    have hK : 0 < K := Nat.pos_of_ne_zero fun h ↦ by have := ℓ.isLt; simp [h] at this
    have hN₂ : 0 < N₂ := Nat.pos_of_ne_zero fun h ↦ by have := ℓ.isLt; simp [h] at this
    have hN₂K : 0 < N₂ * K := Nat.mul_pos hN₂ hK
    have hi : ℓ.1 / (N₂ * K) < N₁ :=
      Nat.div_lt_of_lt_mul (by linarith [ℓ.isLt, show N₂ * K * N₁ = N₁ * N₂ * K by ring])
    have hj : (ℓ.1 % (N₂ * K)) / K < N₂ :=
      Nat.div_lt_of_lt_mul (by linarith [Nat.mod_lt ℓ.1 hN₂K, show K * N₂ = N₂ * K by ring])
    (⟨ℓ.1 / (N₂ * K), hi⟩, ⟨(ℓ.1 % (N₂ * K)) / K, hj⟩, ⟨(ℓ.1 % (N₂ * K)) % K, Nat.mod_lt _ hK⟩)
  left_inv p := by
    rcases p with ⟨i, j, k⟩
    have hK : 0 < K := Nat.pos_of_ne_zero fun h ↦ Nat.not_lt_zero k.1 (h ▸ k.isLt)
    have hN₂ : 0 < N₂ := Nat.pos_of_ne_zero fun h ↦ Nat.not_lt_zero j.1 (h ▸ j.isLt)
    have hN₂K : 0 < N₂ * K := Nat.mul_pos hN₂ hK
    have hjk : j.1 * K + k.1 < N₂ * K := by
      calc j.1 * K + k.1 < j.1 * K + K := Nat.add_lt_add_left k.isLt _
        _ = (j.1 + 1) * K := by ring
        _ ≤ N₂ * K := Nat.mul_le_mul_right K j.isLt
    have hm : i.1 * (N₂ * K) + j.1 * K + k.1 = (j.1 * K + k.1) + (N₂ * K) * i.1 := by ring
    have hmod : (i.1 * (N₂ * K) + j.1 * K + k.1) % (N₂ * K) = j.1 * K + k.1 := by
      rw [hm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hjk]
    have hm2 : j.1 * K + k.1 = k.1 + K * j.1 := by ring
    refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) <;> dsimp only
    · rw [hm, Nat.add_mul_div_left _ _ hN₂K, Nat.div_eq_of_lt hjk, zero_add]
    · rw [hmod, hm2, Nat.add_mul_div_left _ _ hK, Nat.div_eq_of_lt k.isLt, zero_add]
    · rw [hmod, hm2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt k.isLt]
  right_inv ℓ := by
    apply Fin.ext; dsimp only; rw [Nat.add_assoc, Nat.div_add_mod', Nat.div_add_mod']

/-- Underlying natural-number formula for `Papers.«arxiv-2307.15489».gridFlattenIndex`. -/
@[simp, grind =]
theorem gridFlattenIndex_val {N₁ N₂ K : ℕ} (i : Fin N₁) (j : Fin N₂) (k : Fin K) :
    (gridFlattenIndex N₁ N₂ K (i, j, k) : ℕ) = i.1 * (N₂ * K) + j.1 * K + k.1 := rfl

/-- First coordinate of `(gridFlattenIndex N₁ N₂ K).symm`. -/
@[simp, grind =]
theorem gridFlattenIndex_symm_fst {N₁ N₂ K : ℕ} (ℓ : Fin (N₁ * N₂ * K)) :
    (((gridFlattenIndex N₁ N₂ K).symm ℓ).1 : ℕ) = ℓ.1 / (N₂ * K) := rfl

/-- Second coordinate of `(gridFlattenIndex N₁ N₂ K).symm`. -/
@[simp, grind =]
theorem gridFlattenIndex_symm_snd_fst {N₁ N₂ K : ℕ} (ℓ : Fin (N₁ * N₂ * K)) :
    (((gridFlattenIndex N₁ N₂ K).symm ℓ).2.1 : ℕ) = (ℓ.1 % (N₂ * K)) / K := rfl

/-- Scale coordinate of `(gridFlattenIndex N₁ N₂ K).symm`. -/
@[simp, grind =]
theorem gridFlattenIndex_symm_snd_snd {N₁ N₂ K : ℕ} (ℓ : Fin (N₁ * N₂ * K)) :
    (((gridFlattenIndex N₁ N₂ K).symm ℓ).2.2 : ℕ) = (ℓ.1 % (N₂ * K)) % K := rfl

/-- Linear isometric equivalence flattening `ImageSpace N₁ N₂ K` to
`EuclideanSpace ℝ (Fin (N₁ * N₂ * K))`. -/
noncomputable def gridFlattenEquiv (N₁ N₂ K : ℕ) :
    ImageSpace N₁ N₂ K ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (N₁ * N₂ * K)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (gridFlattenIndex N₁ N₂ K)

/-- Coordinate evaluation of `Papers.«arxiv-2307.15489».gridFlattenEquiv`. -/
@[simp, grind =]
theorem gridFlattenEquiv_apply {N₁ N₂ K : ℕ} (u : ImageSpace N₁ N₂ K)
    (ℓ : Fin (N₁ * N₂ * K)) :
    gridFlattenEquiv N₁ N₂ K u ℓ = u ((gridFlattenIndex N₁ N₂ K).symm ℓ) := rfl

/-- Inverse coordinate evaluation of `Papers.«arxiv-2307.15489».gridFlattenEquiv`. -/
@[simp, grind =]
theorem gridFlattenEquiv_symm_apply {N₁ N₂ K : ℕ}
    (z : EuclideanSpace ℝ (Fin (N₁ * N₂ * K))) (p : DiscreteGrid N₁ N₂ K) :
    (gridFlattenEquiv N₁ N₂ K).symm z p = z (gridFlattenIndex N₁ N₂ K p) := by
  rw [gridFlattenEquiv, LinearIsometryEquiv.piLpCongrLeft_symm,
    LinearIsometryEquiv.piLpCongrLeft_apply]
  rfl

section

variable {N₁ N₂ K : ℕ} (A : ImageSpace N₁ N₂ K →L[ℝ] GradFieldSpace N₁ N₂ K)

/-- Flattened linear operator block `Ã_ℓ : ℝ^N →L[ℝ] ℝ³` extracting the 3-vector at grid index
`σ⁻¹(ℓ)` from `A (flatten⁻¹ z)`. -/
noncomputable def flatOpRow (ℓ : Fin (N₁ * N₂ * K)) :
    EuclideanSpace ℝ (Fin (N₁ * N₂ * K)) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (PiLp.proj 2 (fun _ : DiscreteGrid N₁ N₂ K ↦ EuclideanSpace ℝ (Fin 3))
    ((gridFlattenIndex N₁ N₂ K).symm ℓ)).comp
    (A.comp (gridFlattenEquiv N₁ N₂ K).symm.toContinuousLinearEquiv.toContinuousLinearMap)

/-- Evaluating `flatOpRow A (σ p)` on `flatten u` recovers `(A u) p`. -/
@[simp, grind =]
theorem flatOpRow_gridFlattenIndex (u : ImageSpace N₁ N₂ K) (p : DiscreteGrid N₁ N₂ K) :
    flatOpRow A (gridFlattenIndex N₁ N₂ K p) (gridFlattenEquiv N₁ N₂ K u) = (A u) p := by
  simp only [flatOpRow, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.symm_apply_apply,
    Equiv.symm_apply_apply]
  rfl

/-- Vectorized TV-ULoG objective `∑ ℓ, ‖Ã_ℓ z‖` on `ℝ^N`. -/
noncomputable def vectorizedTvUlogObj (z : EuclideanSpace ℝ (Fin (N₁ * N₂ * K))) : ℝ :=
  ∑ ℓ : Fin (N₁ * N₂ * K), ‖flatOpRow A ℓ z‖

/-- Definitional unfolding of `Papers.«arxiv-2307.15489».vectorizedTvUlogObj`. -/
theorem vectorizedTvUlogObj_def (z : EuclideanSpace ℝ (Fin (N₁ * N₂ * K))) :
    vectorizedTvUlogObj A z = ∑ ℓ : Fin (N₁ * N₂ * K), ‖flatOpRow A ℓ z‖ := rfl

/-- Agreement between `vectorizedTvUlogObj` under `gridFlattenEquiv` and `tvUlogObj`. -/
@[simp, grind =]
theorem vectorizedTvUlogObj_gridFlattenEquiv (u : ImageSpace N₁ N₂ K) :
    vectorizedTvUlogObj A (gridFlattenEquiv N₁ N₂ K u) = tvUlogObj A u := by
  rw [vectorizedTvUlogObj_def, tvUlogObj_def, ← (gridFlattenIndex N₁ N₂ K).sum_comp]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [flatOpRow_gridFlattenIndex]

end

/-- Tube membership equivalence under 3D-to-1D grid flattening. -/
theorem mem_discreteTube_gridFlattenEquiv_iff {N₁ N₂ K : ℕ}
    {uLow uUpp : DiscreteGrid N₁ N₂ K → ℝ} {u : ImageSpace N₁ N₂ K} :
    u ∈ discreteTube uLow uUpp ↔
      gridFlattenEquiv N₁ N₂ K u ∈
        discreteTube (uLow ∘ (gridFlattenIndex N₁ N₂ K).symm)
          (uUpp ∘ (gridFlattenIndex N₁ N₂ K).symm) := by
  simp only [mem_discreteTube_iff, Function.comp_apply, gridFlattenEquiv_apply]
  exact ⟨fun h ℓ ↦ h ((gridFlattenIndex N₁ N₂ K).symm ℓ),
    fun h p ↦ by simpa only [Equiv.symm_apply_apply] using h (gridFlattenIndex N₁ N₂ K p)⟩

/-- Equivalence between `IsTVULoGMinimizer` and the vectorized TV-ULoG problem. -/
theorem isTVULoGMinimizer_iff_vectorized {N₁ N₂ K : ℕ}
    (A : ImageSpace N₁ N₂ K →L[ℝ] GradFieldSpace N₁ N₂ K)
    (uLow uUpp : DiscreteGrid N₁ N₂ K → ℝ) (uBar : ImageSpace N₁ N₂ K) :
    IsTVULoGMinimizer A uLow uUpp uBar ↔
      gridFlattenEquiv N₁ N₂ K uBar ∈
          discreteTube (uLow ∘ (gridFlattenIndex N₁ N₂ K).symm)
            (uUpp ∘ (gridFlattenIndex N₁ N₂ K).symm) ∧
        ∀ z ∈ discreteTube (uLow ∘ (gridFlattenIndex N₁ N₂ K).symm)
            (uUpp ∘ (gridFlattenIndex N₁ N₂ K).symm),
          vectorizedTvUlogObj A (gridFlattenEquiv N₁ N₂ K uBar) ≤ vectorizedTvUlogObj A z := by
  rw [isTVULoGMinimizer_iff, mem_discreteTube_gridFlattenEquiv_iff]
  refine and_congr_right fun _ ↦ ⟨fun h z hz ↦ ?_, fun h u hu ↦ ?_⟩
  · have hmin := h ((gridFlattenEquiv N₁ N₂ K).symm z)
      (by rwa [mem_discreteTube_gridFlattenEquiv_iff, LinearIsometryEquiv.apply_symm_apply])
    rwa [← vectorizedTvUlogObj_gridFlattenEquiv A uBar,
      ← vectorizedTvUlogObj_gridFlattenEquiv A ((gridFlattenEquiv N₁ N₂ K).symm z),
      LinearIsometryEquiv.apply_symm_apply] at hmin
  · rw [← vectorizedTvUlogObj_gridFlattenEquiv A uBar, ← vectorizedTvUlogObj_gridFlattenEquiv A u]
    exact h (gridFlattenEquiv N₁ N₂ K u) (mem_discreteTube_gridFlattenEquiv_iff.mp hu)

end GridFlattening

/-! ### 3. Interior-Point SOCP Reformulation (`\label{pro:socp}`) -/

section SOCPReformulation

/-- Projection onto the first `N` coordinates of `EuclideanSpace ℝ (Fin (2 * N))`. -/
noncomputable def socpFirstHalf {N : ℕ} :
    EuclideanSpace ℝ (Fin (2 * N)) →L[ℝ] EuclideanSpace ℝ (Fin N) where
  toFun v := WithLp.toLp 2 fun ℓ : Fin N ↦ v (Fin.cast (two_mul N).symm (Fin.castAdd N ℓ))
  map_add' _ _ := by ext ℓ; simp
  map_smul' _ _ := by ext ℓ; simp
  cont := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ PiLp.continuous_apply 2 _ _)

/-- Projection onto the last `N` coordinates of `EuclideanSpace ℝ (Fin (2 * N))`. -/
noncomputable def socpSecondHalf {N : ℕ} :
    EuclideanSpace ℝ (Fin (2 * N)) →L[ℝ] EuclideanSpace ℝ (Fin N) where
  toFun v := WithLp.toLp 2 fun ℓ : Fin N ↦ v (Fin.cast (two_mul N).symm (Fin.natAdd N ℓ))
  map_add' _ _ := by ext ℓ; simp
  map_smul' _ _ := by ext ℓ; simp
  cont := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ PiLp.continuous_apply 2 _ _)

/-- Concatenation `[z, q]` of two vectors `z, q ∈ ℝ^N` into `ℝ^{2N}`. -/
noncomputable def socpConcat {N : ℕ} (z q : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin (2 * N)) :=
  WithLp.toLp 2 fun k : Fin (2 * N) ↦
    if h : k.1 < N then z ⟨k.1, h⟩ else q ⟨k.1 - N, by omega⟩

/-- Coordinate evaluation of `Papers.«arxiv-2307.15489».socpFirstHalf`. -/
@[simp, grind =]
theorem socpFirstHalf_apply {N : ℕ} (v : EuclideanSpace ℝ (Fin (2 * N))) (ℓ : Fin N) :
    socpFirstHalf v ℓ = v (Fin.cast (two_mul N).symm (Fin.castAdd N ℓ)) := rfl

/-- Coordinate evaluation of `Papers.«arxiv-2307.15489».socpSecondHalf`. -/
@[simp, grind =]
theorem socpSecondHalf_apply {N : ℕ} (v : EuclideanSpace ℝ (Fin (2 * N))) (ℓ : Fin N) :
    socpSecondHalf v ℓ = v (Fin.cast (two_mul N).symm (Fin.natAdd N ℓ)) := rfl

/-- Extracting the first half of `socpConcat z q` yields `z`. -/
@[simp, grind =]
theorem socpFirstHalf_socpConcat {N : ℕ} (z q : EuclideanSpace ℝ (Fin N)) :
    socpFirstHalf (socpConcat z q) = z := by
  ext ℓ; simp [socpFirstHalf_apply, socpConcat, ℓ.isLt]

/-- Extracting the second half of `socpConcat z q` yields `q`. -/
@[simp, grind =]
theorem socpSecondHalf_socpConcat {N : ℕ} (z q : EuclideanSpace ℝ (Fin N)) :
    socpSecondHalf (socpConcat z q) = q := by
  ext ℓ; simp [socpSecondHalf_apply, socpConcat]

/-- Re-concatenating the two halves of `v ∈ ℝ^{2N}` recovers `v`. -/
@[simp]
theorem socpConcat_socpFirstHalf_socpSecondHalf {N : ℕ}
    (v : EuclideanSpace ℝ (Fin (2 * N))) :
    socpConcat (socpFirstHalf v) (socpSecondHalf v) = v := by
  ext k; simp only [socpConcat, PiLp.toLp_apply]
  split_ifs with h
  · rw [socpFirstHalf_apply]; exact congrArg v (Fin.ext rfl)
  · rw [socpSecondHalf_apply]; exact congrArg v (Fin.ext (by dsimp; omega))

section

variable {N₁ N₂ K : ℕ} (A : ImageSpace N₁ N₂ K →L[ℝ] GradFieldSpace N₁ N₂ K)
  (uLow uUpp : DiscreteGrid N₁ N₂ K → ℝ)

/-- Standard-form SOCP reformulation of the discrete TV-ULoG problem with `n = 2N`, `m = 3N`,
`p = 1` (`N = N₁ * N₂ * K`), block operators `B_{2N+ℓ} = [Ã_ℓ, 0_{3×N}]`, and cone-bound vectors
`d_{2N+ℓ} = e_{N+ℓ}`. -/
noncomputable def tvUlogSOCP :
    StandardSOCP (2 * (N₁ * N₂ * K)) (3 * (N₁ * N₂ * K)) 1 where
  xi := WithLp.toLp 2 fun k : Fin (2 * (N₁ * N₂ * K)) ↦
    if k.1 < N₁ * N₂ * K then (0 : ℝ) else 1
  ni i := if i.1 < 2 * (N₁ * N₂ * K) then 1 else 3
  B i :=
    if h : i.1 < 2 * (N₁ * N₂ * K) then 0
    else
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
        (finCongr (ite_eq_right_iff.mpr fun h' ↦ absurd h' h).symm)).toContinuousLinearEquiv
        |>.toContinuousLinearMap.comp
          ((flatOpRow A ⟨i.1 - 2 * (N₁ * N₂ * K), by omega⟩).comp socpFirstHalf)
  c _ := 0
  d i :=
    let N := N₁ * N₂ * K
    if h₁ : i.1 < N then EuclideanSpace.single ⟨i.1, by omega⟩ 1
    else if h₂ : i.1 < 2 * N then -EuclideanSpace.single ⟨i.1 - N, by omega⟩ 1
    else EuclideanSpace.single ⟨N + (i.1 - 2 * N), by omega⟩ 1
  eta i :=
    let N := N₁ * N₂ * K
    let σ := gridFlattenIndex N₁ N₂ K
    if h₁ : i.1 < N then -uLow (σ.symm ⟨i.1, h₁⟩)
    else if h₂ : i.1 < 2 * N then uUpp (σ.symm ⟨i.1 - N, by omega⟩)
    else 0
  H := 0
  h := 0

/-- Objective value of `tvUlogSOCP`:
`socpObj (tvUlogSOCP A uLow uUpp) v = ∑ ℓ, socpSecondHalf v ℓ`. -/
theorem socpObj_tvUlogSOCP (v : EuclideanSpace ℝ (Fin (2 * (N₁ * N₂ * K)))) :
    socpObj (tvUlogSOCP A uLow uUpp) v = ∑ ℓ : Fin (N₁ * N₂ * K), socpSecondHalf v ℓ := by
  let N := N₁ * N₂ * K
  rw [socpObj_apply, PiLp.inner_apply, ← (finCongr (two_mul N).symm).sum_comp, Fin.sum_univ_add]
  simp only [finCongr_apply]
  have hzero : ∑ ℓ : Fin N,
      ⟪(tvUlogSOCP A uLow uUpp).xi (Fin.cast (two_mul N).symm (Fin.castAdd N ℓ)),
        v (Fin.cast (two_mul N).symm (Fin.castAdd N ℓ))⟫_ℝ = 0 :=
    Finset.sum_eq_zero fun ℓ _ ↦ by simp [tvUlogSOCP, N, ℓ.isLt]
  have hone : ∑ ℓ : Fin N,
      ⟪(tvUlogSOCP A uLow uUpp).xi (Fin.cast (two_mul N).symm (Fin.natAdd N ℓ)),
        v (Fin.cast (two_mul N).symm (Fin.natAdd N ℓ))⟫_ℝ =
      ∑ ℓ : Fin N, socpSecondHalf v ℓ :=
    Finset.sum_congr rfl fun ℓ _ ↦ by simp [tvUlogSOCP, N, socpSecondHalf_apply]
  rw [hzero, zero_add, hone]

private lemma tvUlogSOCP_block_norms_and_bounds
    (v : EuclideanSpace ℝ (Fin (2 * (N₁ * N₂ * K)))) (ℓ : Fin (N₁ * N₂ * K)) :
    let P := tvUlogSOCP A uLow uUpp
    let i₁ : Fin (3 * (N₁ * N₂ * K)) := ⟨ℓ.1, by omega⟩
    let i₂ : Fin (3 * (N₁ * N₂ * K)) := ⟨N₁ * N₂ * K + ℓ.1, by omega⟩
    let i₃ : Fin (3 * (N₁ * N₂ * K)) := ⟨2 * (N₁ * N₂ * K) + ℓ.1, by omega⟩
    (‖P.B i₁ v + P.c i₁‖ ≤ ⟪P.d i₁, v⟫_ℝ + P.eta i₁ ↔
        uLow ((gridFlattenIndex N₁ N₂ K).symm ℓ) ≤ socpFirstHalf v ℓ) ∧
      (‖P.B i₂ v + P.c i₂‖ ≤ ⟪P.d i₂, v⟫_ℝ + P.eta i₂ ↔
        socpFirstHalf v ℓ ≤ uUpp ((gridFlattenIndex N₁ N₂ K).symm ℓ)) ∧
      (‖P.B i₃ v + P.c i₃‖ ≤ ⟪P.d i₃, v⟫_ℝ + P.eta i₃ ↔
        ‖flatOpRow A ℓ (socpFirstHalf v)‖ ≤ socpSecondHalf v ℓ) := by
  intro P i₁ i₂ i₃
  have hℓ : ℓ.1 < N₁ * N₂ * K := ℓ.isLt
  have h1a : i₁.1 < N₁ * N₂ * K := hℓ
  have h1b : i₁.1 < 2 * (N₁ * N₂ * K) := by dsimp [i₁]; omega
  have h2a : ¬ i₂.1 < N₁ * N₂ * K := by dsimp [i₂]; omega
  have h2b : i₂.1 < 2 * (N₁ * N₂ * K) := by dsimp [i₂]; omega
  have h3a : ¬ i₃.1 < N₁ * N₂ * K := by dsimp [i₃]; omega
  have h3b : ¬ i₃.1 < 2 * (N₁ * N₂ * K) := by dsimp [i₃]; omega
  refine ⟨?_, ?_, ?_⟩
  · have hB0 : P.B i₁ = 0 := by
      dsimp only [P, tvUlogSOCP]; exact dite_eq_left_of_eq_true (eq_true h1b)
    have hB : ‖P.B i₁ v + P.c i₁‖ = 0 := by
      rw [hB0, show P.c i₁ = 0 from rfl, zero_apply, add_zero, norm_zero]
    have hd : ⟪P.d i₁, v⟫_ℝ = socpFirstHalf v ℓ := by
      dsimp only [P, tvUlogSOCP]; rw [dite_eq_left_of_eq_true (eq_true h1a)]
      rw [EuclideanSpace.inner_single_left, socpFirstHalf_apply]
      simp only [map_one, one_mul]; exact congrArg v (Fin.ext rfl)
    have heta : P.eta i₁ = -uLow ((gridFlattenIndex N₁ N₂ K).symm ℓ) := by
      dsimp only [P, tvUlogSOCP]; exact dite_eq_left_of_eq_true (eq_true h1a)
    rw [hB, hd, heta]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · have hB0 : P.B i₂ = 0 := by
      dsimp only [P, tvUlogSOCP]; exact dite_eq_left_of_eq_true (eq_true h2b)
    have hB : ‖P.B i₂ v + P.c i₂‖ = 0 := by
      rw [hB0, show P.c i₂ = 0 from rfl, zero_apply, add_zero, norm_zero]
    have hd : ⟪P.d i₂, v⟫_ℝ = -socpFirstHalf v ℓ := by
      dsimp only [P, tvUlogSOCP]
      rw [dite_eq_right_of_eq_false (eq_false h2a), dite_eq_left_of_eq_true (eq_true h2b),
        inner_neg_left, EuclideanSpace.inner_single_left, socpFirstHalf_apply]
      simp only [map_one, one_mul, neg_inj]; exact congrArg v (Fin.ext (by dsimp [i₂]; omega))
    have heta : P.eta i₂ = uUpp ((gridFlattenIndex N₁ N₂ K).symm ℓ) := by
      dsimp only [P, tvUlogSOCP]
      rw [dite_eq_right_of_eq_false (eq_false h2a), dite_eq_left_of_eq_true (eq_true h2b)]
      congr 2; exact Fin.ext (by dsimp [i₂]; omega)
    rw [hB, hd, heta]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · have hB3_eq : P.B i₃ v =
        (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
          (finCongr (ite_eq_right_iff.mpr fun h' ↦ absurd h' h3b).symm))
          (flatOpRow A ℓ (socpFirstHalf v)) := by
      dsimp only [P, tvUlogSOCP]; rw [dite_eq_right_of_eq_false (eq_false h3b)]
      change (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ _)
        (flatOpRow A ⟨i₃.1 - 2 * (N₁ * N₂ * K), _⟩ (socpFirstHalf v)) = _
      congr 3; exact Fin.ext (by dsimp [i₃]; omega)
    have hB : ‖P.B i₃ v + P.c i₃‖ = ‖flatOpRow A ℓ (socpFirstHalf v)‖ := by
      rw [show P.c i₃ = 0 from rfl, add_zero, hB3_eq]
      exact (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
        (finCongr (ite_eq_right_iff.mpr fun h' ↦ absurd h' h3b).symm)).norm_map _
    have hd : ⟪P.d i₃, v⟫_ℝ = socpSecondHalf v ℓ := by
      dsimp only [P, tvUlogSOCP]
      rw [dite_eq_right_of_eq_false (eq_false h3a), dite_eq_right_of_eq_false (eq_false h3b),
        EuclideanSpace.inner_single_left, socpSecondHalf_apply]
      simp only [map_one, one_mul]; exact congrArg v (Fin.ext (by dsimp [i₃]; omega))
    have heta : P.eta i₃ = 0 := by
      dsimp only [P, tvUlogSOCP]
      rw [dite_eq_right_of_eq_false (eq_false h3a), dite_eq_right_of_eq_false (eq_false h3b)]
    rw [hB, hd, heta, add_zero]

/-- Coordinatewise box-and-epigraph feasibility characterization for
`Papers.«arxiv-2307.15489».tvUlogSOCP`. -/
theorem isSOCPFeasible_tvUlogSOCP_iff (v : EuclideanSpace ℝ (Fin (2 * (N₁ * N₂ * K)))) :
    IsSOCPFeasible (tvUlogSOCP A uLow uUpp) v ↔
      ∀ ℓ : Fin (N₁ * N₂ * K),
        uLow ((gridFlattenIndex N₁ N₂ K).symm ℓ) ≤
            v (Fin.cast (two_mul (N₁ * N₂ * K)).symm (Fin.castAdd (N₁ * N₂ * K) ℓ)) ∧
          v (Fin.cast (two_mul (N₁ * N₂ * K)).symm (Fin.castAdd (N₁ * N₂ * K) ℓ)) ≤
            uUpp ((gridFlattenIndex N₁ N₂ K).symm ℓ) ∧
          ‖flatOpRow A ℓ (socpFirstHalf v)‖ ≤
            v (Fin.cast (two_mul (N₁ * N₂ * K)).symm (Fin.natAdd (N₁ * N₂ * K) ℓ)) := by
  let N := N₁ * N₂ * K
  rw [isSOCPFeasible_iff, show (tvUlogSOCP A uLow uUpp).H v = (tvUlogSOCP A uLow uUpp).h by
    simp [tvUlogSOCP]]
  simp only [and_true, ← socpFirstHalf_apply, ← socpSecondHalf_apply]
  refine ⟨fun h ℓ ↦ ?_, fun h i ↦ ?_⟩
  · have hblk := tvUlogSOCP_block_norms_and_bounds A uLow uUpp v ℓ
    exact ⟨hblk.1.mp (h ⟨ℓ.1, by omega⟩), hblk.2.1.mp (h ⟨N + ℓ.1, by omega⟩),
      hblk.2.2.mp (h ⟨2 * N + ℓ.1, by omega⟩)⟩
  · by_cases h₁ : i.1 < N
    · exact (tvUlogSOCP_block_norms_and_bounds A uLow uUpp v ⟨i.1, h₁⟩).1.mpr (h ⟨i.1, h₁⟩).1
    · by_cases h₂ : i.1 < 2 * N
      · let ℓ : Fin N := ⟨i.1 - N, by omega⟩
        rw [show i = ⟨N + ℓ.1, by omega⟩ from Fin.ext (by dsimp [ℓ]; omega)]
        exact (tvUlogSOCP_block_norms_and_bounds A uLow uUpp v ℓ).2.1.mpr (h ℓ).2.1
      · let ℓ : Fin N := ⟨i.1 - 2 * N, by omega⟩
        rw [show i = ⟨2 * N + ℓ.1, by omega⟩ from Fin.ext (by dsimp [ℓ]; omega)]
        exact (tvUlogSOCP_block_norms_and_bounds A uLow uUpp v ℓ).2.2.mpr (h ℓ).2.2

end

private lemma tvUlogSOCP_lift_feasible_and_obj {N₁ N₂ K : ℕ}
    (A : ImageSpace N₁ N₂ K →L[ℝ] GradFieldSpace N₁ N₂ K)
    {uLow uUpp : DiscreteGrid N₁ N₂ K → ℝ} {u : ImageSpace N₁ N₂ K}
    (hu : u ∈ discreteTube uLow uUpp) :
    let z := gridFlattenEquiv N₁ N₂ K u
    let q : EuclideanSpace ℝ (Fin (N₁ * N₂ * K)) := WithLp.toLp 2 fun ℓ ↦ ‖flatOpRow A ℓ z‖
    IsSOCPFeasible (tvUlogSOCP A uLow uUpp) (socpConcat z q) ∧
      socpObj (tvUlogSOCP A uLow uUpp) (socpConcat z q) = tvUlogObj A u := by
  dsimp only
  let z := gridFlattenEquiv N₁ N₂ K u
  let q : EuclideanSpace ℝ (Fin (N₁ * N₂ * K)) := WithLp.toLp 2 fun ℓ ↦ ‖flatOpRow A ℓ z‖
  refine ⟨?_, ?_⟩
  · rw [isSOCPFeasible_tvUlogSOCP_iff]
    intro ℓ
    have hz := (mem_discreteTube_gridFlattenEquiv_iff.mp hu) ℓ
    simp only [Function.comp_apply] at hz; dsimp only [q]
    simp only [← socpFirstHalf_apply, ← socpSecondHalf_apply, socpFirstHalf_socpConcat,
      socpSecondHalf_socpConcat, PiLp.toLp_apply]
    exact ⟨hz.1, hz.2, le_rfl⟩
  · rw [socpObj_tvUlogSOCP]
    simp only [socpSecondHalf_socpConcat, PiLp.toLp_apply]
    exact vectorizedTvUlogObj_gridFlattenEquiv A u

/-- Forward SOCP equivalence: every TV-ULoG minimizer `uBar` lifts via
`vBar = [flatten uBar, (‖Ã_ℓ (flatten uBar)‖)_ℓ]` to a minimizer of `tvUlogSOCP A uLow uUpp` with
identical objective value. -/
theorem isSOCPMinimizer_tvUlogSOCP_of_isTVULoGMinimizer {N₁ N₂ K : ℕ}
    (A : ImageSpace N₁ N₂ K →L[ℝ] GradFieldSpace N₁ N₂ K)
    {uLow uUpp : DiscreteGrid N₁ N₂ K → ℝ} {uBar : ImageSpace N₁ N₂ K}
    (huBar : IsTVULoGMinimizer A uLow uUpp uBar) :
    let zBar := gridFlattenEquiv N₁ N₂ K uBar
    let qBar : EuclideanSpace ℝ (Fin (N₁ * N₂ * K)) :=
      WithLp.toLp 2 fun ℓ ↦ ‖flatOpRow A ℓ zBar‖
    let vBar := socpConcat zBar qBar
    IsSOCPMinimizer (tvUlogSOCP A uLow uUpp) vBar ∧
      socpObj (tvUlogSOCP A uLow uUpp) vBar = tvUlogObj A uBar := by
  dsimp only
  obtain ⟨hfeas, hobj⟩ := tvUlogSOCP_lift_feasible_and_obj A huBar.1
  refine ⟨⟨hfeas, fun v hv ↦ ?_⟩, hobj⟩
  rw [isSOCPFeasible_tvUlogSOCP_iff] at hv
  let z := socpFirstHalf v
  let u := (gridFlattenEquiv N₁ N₂ K).symm z
  have hu_mem : u ∈ discreteTube uLow uUpp := by
    rw [mem_discreteTube_gridFlattenEquiv_iff, LinearIsometryEquiv.apply_symm_apply]
    exact fun ℓ ↦ by simpa only [← socpFirstHalf_apply] using ⟨(hv ℓ).1, (hv ℓ).2.1⟩
  have hobj_u : tvUlogObj A u = vectorizedTvUlogObj A z := by
    rw [← vectorizedTvUlogObj_gridFlattenEquiv A u, LinearIsometryEquiv.apply_symm_apply]
  have hsum : vectorizedTvUlogObj A z ≤ socpObj (tvUlogSOCP A uLow uUpp) v := by
    rw [vectorizedTvUlogObj_def, socpObj_tvUlogSOCP]
    exact Finset.sum_le_sum fun ℓ _ ↦ by simpa only [← socpSecondHalf_apply] using (hv ℓ).2.2
  linarith [huBar.2 u hu_mem]

/-- Backward SOCP equivalence: if `vBar` minimizes `tvUlogSOCP A uLow uUpp`, then `uBar` given by
`uBar (i, j, k) = vBar (castAdd N (σ(i, j, k)))` is a minimizer of the discrete TV-ULoG problem,
every epigraph slack variable is tight, and the objective values agree. -/
theorem isTVULoGMinimizer_of_isSOCPMinimizer_tvUlogSOCP {N₁ N₂ K : ℕ}
    (A : ImageSpace N₁ N₂ K →L[ℝ] GradFieldSpace N₁ N₂ K)
    {uLow uUpp : DiscreteGrid N₁ N₂ K → ℝ}
    {vBar : EuclideanSpace ℝ (Fin (2 * (N₁ * N₂ * K)))}
    (hvBar : IsSOCPMinimizer (tvUlogSOCP A uLow uUpp) vBar) :
    let uBar : ImageSpace N₁ N₂ K := (gridFlattenEquiv N₁ N₂ K).symm (socpFirstHalf vBar)
    IsTVULoGMinimizer A uLow uUpp uBar ∧
      (∀ p, uBar p =
        vBar (Fin.cast (two_mul (N₁ * N₂ * K)).symm
          (Fin.castAdd (N₁ * N₂ * K) (gridFlattenIndex N₁ N₂ K p)))) ∧
      (∀ ℓ, vBar (Fin.cast (two_mul (N₁ * N₂ * K)).symm (Fin.natAdd (N₁ * N₂ * K) ℓ)) =
        ‖flatOpRow A ℓ (gridFlattenEquiv N₁ N₂ K uBar)‖) ∧
      socpObj (tvUlogSOCP A uLow uUpp) vBar = tvUlogObj A uBar := by
  dsimp only
  let zBar := socpFirstHalf vBar
  let uBar := (gridFlattenEquiv N₁ N₂ K).symm zBar
  have hfeas := (isSOCPFeasible_tvUlogSOCP_iff A uLow uUpp vBar).mp hvBar.1
  have huBar_mem : uBar ∈ discreteTube uLow uUpp := by
    rw [mem_discreteTube_gridFlattenEquiv_iff, LinearIsometryEquiv.apply_symm_apply]
    exact fun ℓ ↦ by simpa only [← socpFirstHalf_apply] using ⟨(hfeas ℓ).1, (hfeas ℓ).2.1⟩
  obtain ⟨hvStar_feas, hvStar_obj⟩ := tvUlogSOCP_lift_feasible_and_obj A huBar_mem
  have hvBar_le := hvBar.2 _ hvStar_feas
  rw [socpObj_tvUlogSOCP, hvStar_obj, ← vectorizedTvUlogObj_gridFlattenEquiv A uBar,
    vectorizedTvUlogObj_def] at hvBar_le
  have hle_slack : ∀ ℓ ∈ (Finset.univ : Finset (Fin (N₁ * N₂ * K))),
      ‖flatOpRow A ℓ (gridFlattenEquiv N₁ N₂ K uBar)‖ ≤ socpSecondHalf vBar ℓ := fun ℓ _ ↦ by
    rw [LinearIsometryEquiv.apply_symm_apply]
    simpa only [← socpSecondHalf_apply] using (hfeas ℓ).2.2
  have hsum_eq : ∑ ℓ : Fin (N₁ * N₂ * K), ‖flatOpRow A ℓ (gridFlattenEquiv N₁ N₂ K uBar)‖ =
      ∑ ℓ : Fin (N₁ * N₂ * K), socpSecondHalf vBar ℓ :=
    le_antisymm (Finset.sum_le_sum hle_slack) hvBar_le
  have htight : ∀ ℓ : Fin (N₁ * N₂ * K),
      socpSecondHalf vBar ℓ = ‖flatOpRow A ℓ (gridFlattenEquiv N₁ N₂ K uBar)‖ := fun ℓ ↦
    ((Finset.sum_eq_sum_iff_of_le hle_slack).mp hsum_eq ℓ (Finset.mem_univ ℓ)).symm
  have hobj : socpObj (tvUlogSOCP A uLow uUpp) vBar = tvUlogObj A uBar := by
    rw [socpObj_tvUlogSOCP, ← vectorizedTvUlogObj_gridFlattenEquiv A uBar, vectorizedTvUlogObj_def]
    exact Finset.sum_congr rfl fun ℓ _ ↦ htight ℓ
  refine ⟨⟨huBar_mem, fun u hu ↦ ?_⟩,
    fun p ↦ by rw [gridFlattenEquiv_symm_apply, socpFirstHalf_apply],
    fun ℓ ↦ by simpa only [← socpSecondHalf_apply] using htight ℓ, hobj⟩
  obtain ⟨hv_feas, hv_obj⟩ := tvUlogSOCP_lift_feasible_and_obj A hu
  linarith [hvBar.2 _ hv_feas]

/-- Existence of an SOCP minimizer for `tvUlogSOCP A uLow uUpp` whenever `uLow ≤ uUpp`
pointwise. -/
theorem exists_isSOCPMinimizer_tvUlogSOCP {N₁ N₂ K : ℕ}
    (A : ImageSpace N₁ N₂ K →L[ℝ] GradFieldSpace N₁ N₂ K)
    {uLow uUpp : DiscreteGrid N₁ N₂ K → ℝ} (h : ∀ p, uLow p ≤ uUpp p) :
    ∃ vBar, IsSOCPMinimizer (tvUlogSOCP A uLow uUpp) vBar := by
  obtain ⟨uBar, huBar⟩ := exists_isTVULoGMinimizer A h
  exact ⟨_, (isSOCPMinimizer_tvUlogSOCP_of_isTVULoGMinimizer A huBar).1⟩

/-- Concrete non-vacuity instantiation on `Papers.«arxiv-2307.15489».tvUlogOp` over a
`3 × 1 × 1` grid: both the SOCP reformulation and the `μ`-smoothed primal problem admit
minimizers with smoothed TV-ULoG suboptimality `(3 * μ) / 2`. -/
theorem tvUlogOp_socp_and_smoothed_primal_exist {μ : ℝ} (hμ : 0 < μ)
    {uLow uUpp : DiscreteGrid 3 1 1 → ℝ} (h : ∀ p, uLow p ≤ uUpp p) :
    let A := tvUlogOp 3 1 1 (fun _ ↦ 1) 1 1 2 1 1
    (∃ vBar, IsSOCPMinimizer (tvUlogSOCP A uLow uUpp) vBar) ∧
      (∃ uSm, IsSmoothedPrimalMinimizer A μ uLow uUpp uSm ∧
        ∀ uStar, IsTVULoGMinimizer A uLow uUpp uStar →
          tvUlogObj A uSm ≤ tvUlogObj A uStar + (μ / 2) * 3) := by
  intro A
  refine ⟨exists_isSOCPMinimizer_tvUlogSOCP A h, ?_⟩
  obtain ⟨uSm, huSm⟩ := exists_isSmoothedPrimalMinimizer A hμ h
  refine ⟨uSm, huSm, fun uStar huStar ↦ ?_⟩
  have hcard : (Fintype.card (DiscreteGrid 3 1 1) : ℝ) = 3 := by norm_num
  simpa only [hcard] using tvUlogObj_le_min_add_of_isSmoothedPrimalMin A hμ huSm huStar.1

end SOCPReformulation

/-! ### 4. End-to-End MCMC Tube, SOCP Optimization, and Blob Visualization Pipeline -/

section EndToEndPipeline

/-- Membership bridge between `discreteTube` in `EuclideanSpace ℝ ι` and `boxTube` in `ι → ℝ`. -/
theorem mem_discreteTube_iff_ofLp_mem_boxTube {ι : Type*} {uLow uUpp : ι → ℝ}
    {u : EuclideanSpace ℝ ι} :
    u ∈ discreteTube uLow uUpp ↔ WithLp.ofLp u ∈ boxTube uLow uUpp :=
  Iff.rfl

/-- End-to-end discrete uncertainty-aware blob-detection pipeline: from `S` ordered MCMC scale-space
samples `u`, bisection search constructs an empirical `(1 - α)`-credible box tube `[uLow, uUpp]`
whose Euclidean `discreteTube` is nonempty, the SOCP reformulation `tvUlogSOCP` admits an optimal
solution `vBar` whose first half unflattens to a TV-ULoG minimizer `uBar`, and for every seed `m`
and relative threshold `r` the center projection of the extracted blob plateau of the discrete
scale-normalized Laplacian is contained in its scale-disk projection. -/
theorem mcmc_tvUlog_socp_pipeline {N₁ N₂ K S : ℕ} (hS : 0 < S) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (u : Fin S → (DiscreteGrid N₁ N₂ K → ℝ)) {steps : ℕ}
    (hpow : Nat.ceil ((1 - α) * S) - 1 < 2 ^ steps) {t : Fin K → ℝ} (ht : ∀ k, 0 ≤ t k)
    (w₁ w₂ b h₁ h₂ : ℝ) :
    let sAlpha := Nat.ceil ((1 - α) * S)
    let kIdx := mcmcBisectionSearch u sAlpha 1 sAlpha steps
    let uLow := mcmcTubeLower u kIdx
    let uUpp := mcmcTubeUpper u kIdx
    let A := tvUlogOp N₁ N₂ K t w₁ w₂ b h₁ h₂
    1 - α ≤ empiricalProb u (boxTube uLow uUpp) ∧
      (discreteTube uLow uUpp).Nonempty ∧
      ∃ vBar, IsSOCPMinimizer (tvUlogSOCP A uLow uUpp) vBar ∧
        let uBar := (gridFlattenEquiv N₁ N₂ K).symm (socpFirstHalf vBar)
        IsTVULoGMinimizer A uLow uUpp uBar ∧
        ∀ (m : DiscreteGrid N₁ N₂ K) (r : ℝ),
          projCenter (extractedBlobRegion (discreteNormLaplacian N₁ N₂ K t w₁ w₂ uBar) m r) ⊆
            projScale t h₁ h₂
              (extractedBlobRegion (discreteNormLaplacian N₁ N₂ K t w₁ w₂ uBar) m r) := by
  dsimp only
  set sAlpha := Nat.ceil ((1 - α) * S)
  set kIdx := mcmcBisectionSearch u sAlpha 1 sAlpha steps
  set uLow := mcmcTubeLower u kIdx
  set uUpp := mcmcTubeUpper u kIdx
  set A := tvUlogOp N₁ N₂ K t w₁ w₂ b h₁ h₂
  have hcred : 1 - α ≤ empiricalProb u (boxTube uLow uUpp) := by
    rw [← mcmcSpanTube_def]
    exact (one_sub_le_empiricalProb_mcmcBisectionSearch hS hα0 hα1 u hpow).2.1
  have hle : ∀ p, uLow p ≤ uUpp p := mcmcTubeLower_le_mcmcTubeUpper u kIdx
  obtain ⟨vBar, hvBar⟩ := exists_isSOCPMinimizer_tvUlogSOCP A hle
  exact ⟨hcred, nonempty_discreteTube_iff.mpr hle, vBar, hvBar,
    (isTVULoGMinimizer_of_isSOCPMinimizer_tvUlogSOCP A hvBar).1,
    fun m r ↦ projCenter_subset_projScale ht h₁ h₂ _⟩

end EndToEndPipeline

end Papers.arxiv_2307_15489
