module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Porumbel, "Semidefinite Programming
   by Projective Cutting Planes", arXiv:2311.09365 (v1), https://arxiv.org/abs/2311.09365.
   Original paper copyright (c) 2023 Daniel Porumbel, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.CuttingPlane
public import Papers.arxiv_2311_09365.Defs

/-!
# Outer Cutting-Plane Bounds, Dual Certificates, and Projective Ray Separation

This module formalizes outer LP upper bounds, rank-one dual SDP certificates `sumOfOuter γ d`,
weak SDP duality, projective cutting-plane interior updates, integer-relaxation stopping,
first-hit ray separation and optimality theorems, two-constraint ray splitting, dynamic
re-optimization, finite-cut-pool iteration bounds, initial box bounds, and cut-coefficient
normalization from Daniel Porumbel, *Semidefinite Programming by Projective Cutting Planes*
(`arXiv:2311.09365v1`, Sections 2, 4, 5, and Appendix Remarks 1, 4), strictly inside
`namespace Papers.arxiv_2311_09365`.

## Main declarations

* `Papers.arxiv_2311_09365.dotProduct_le_of_mem_sdpFeasibleSet_of_sdpLpOuterSet`,
  `Papers.arxiv_2311_09365.dotProduct_sdpLpOuterSet_anti`,
  `Papers.arxiv_2311_09365.IsDualSdpFeasible.dotProduct_le_frobInner`,
  `Papers.arxiv_2311_09365.isDualSdpFeasible_sumOfOuter`,
  `Papers.arxiv_2311_09365.frobInner_sumOfOuter_eq_sum_sdpCutRhs`,
  `Papers.arxiv_2311_09365.dotProduct_le_frobInner_sumOfOuter_of_mem_sdpLpOuterSet`: outer bounds
  and rank-one LP-dual SDP certificates.
* `Papers.arxiv_2311_09365.pcpSlack_ray_sub`,
  `Papers.arxiv_2311_09365.sdpFeasibleSet_mem_of_Icc_mul_step`,
  `Papers.arxiv_2311_09365.posDef_pcpSlack_of_Ico_mul_step`,
  `Papers.arxiv_2311_09365.int_opt_eq_floor_of_floor_ub_eq_floor_lb`,
  `Papers.arxiv_2311_09365.firstHit_ray_separation_and_feasibility`,
  `Papers.arxiv_2311_09365.sdpOptimal_of_one_le_step`,
  `Papers.arxiv_2311_09365.polytopeRayStepSet_inter`,
  `Papers.arxiv_2311_09365.isGreatest_polytopeRayStepSet_inter`,
  `Papers.arxiv_2311_09365.sdpLpOuterSet_union`,
  `Papers.arxiv_2311_09365.sdpFeasibleSet_union`: interior steps, ray separation, optimality,
  and dynamic re-optimization.
* `Papers.arxiv_2311_09365.sdpLpOuterSet_finset_optimal_or_exists_violated_cut`,
  `Papers.arxiv_2311_09365.finset_cut_seq_card_bound`,
  `Papers.arxiv_2311_09365.boxLinearCuts`,
  `Papers.arxiv_2311_09365.isBounded_sdpLpOuterSet_boxLinearCuts`,
  `Papers.arxiv_2311_09365.sdpCutVec_sup_norm_normalize`,
  `Papers.arxiv_2311_09365.pcpBoxFirstHit_fin_two_witness`: finite-pool bounds, box bounds, cut
  normalization, and `Fin 2` witness.

## Source correspondence

* Sections 2, 4, 5: `dotProduct_le_of_mem_sdpFeasibleSet_of_sdpLpOuterSet`,
  `sub_nonneg_of_mem_sdpFeasibleSet_of_sdpLpOuterSet`, `dotProduct_sdpLpOuterSet_anti`,
  `IsDualSdpFeasible.frobInner_sub_dotProduct_eq`, `IsDualSdpFeasible.dotProduct_le_frobInner`,
  `IsDualSdpFeasible.dotProduct_eq_frobInner_iff`, `frobInner_sumOfOuter_right`,
  `isDualSdpFeasible_sumOfOuter`, `frobInner_sumOfOuter_eq_sum_sdpCutRhs`,
  `dotProduct_le_frobInner_sumOfOuter_of_mem_sdpLpOuterSet`,
  `frobInner_sumOfOuter_eq_of_lp_strong_duality`, `pcpSlack_ray_sub`,
  `sdpFeasibleSet_mem_of_Icc_mul_step`, `polytopeRayStepSet_mem_of_Icc_mul`,
  `posDef_pcpSlack_of_Ico_mul_step`, `int_opt_eq_floor_of_floor_ub_eq_floor_lb`,
  `int_opt_eq_floor_of_sdpFeasibleSet_and_sdpLpOuterSet`, `sdpFeasibleSet_mem_of_mem_Icc_step`,
  `firstHit_ray_separation_and_feasibility`, `firstHit_not_mem_sdpLpOuterSet_insert_of_lt_one`,
  `sdpOptimal_of_one_mem_polytopeRayStepSet`, `sdpOptimal_of_one_le_step`,
  `polytopeRayStepSet_inter`, `isGreatest_polytopeRayStepSet_inter`,
  `isLinearCutFeasible_union_iff`, `sdpLpOuterSet_union`, `sdpFeasibleSet_union`.
* Remarks 1 & 4:
  `sdpLpOuterSet_finset_optimal_or_exists_violated_cut`, `finset_cut_seq_card_bound`,
  `sdpLpOuterSet_cut_seq_iteration_bound`, `boxLinearCuts`,
  `isLinearCutFeasible_boxLinearCuts_iff`, `isBounded_sdpLpOuterSet_boxLinearCuts`,
  `sdpCutVec_inv_smul_dotProduct_le_iff`, `sdpCutVec_sup_norm_normalize`,
  `sdpCutVec_sup_norm_normalize_of_gt_threshold`, `pcpBoxFirstHit_fin_two_witness`.

## Formalization Notes

None in the results formalized in this module.
-/

@[expose] public section

namespace Papers.arxiv_2311_09365

open Matrix

/-! ### Outer upper bounds, dual multiplier SDP certificates, and weak SDP duality -/

section OuterBoundsAndDualCertificates

/-- Any `y_in ∈ sdpFeasibleSet A C L` lower-bounds `b ⬝ᵥ y_opt` for any outer maximizer `y_opt`. -/
theorem dotProduct_le_of_mem_sdpFeasibleSet_of_sdpLpOuterSet {k n : Type*} [Fintype k]
    [Fintype n] {A : k → Matrix n n ℝ} {C : Matrix n n ℝ} {L : Set ((k → ℝ) × ℝ)}
    {Dset : Set (n → ℝ)} {b y_in y_opt : k → ℝ} (hy_in : y_in ∈ sdpFeasibleSet A C L)
    (hopt : ∀ y ∈ sdpLpOuterSet A C L Dset, b ⬝ᵥ y ≤ b ⬝ᵥ y_opt) : b ⬝ᵥ y_in ≤ b ⬝ᵥ y_opt :=
  hopt y_in (sdpFeasibleSet_subset_sdpLpOuterSet A C L Dset hy_in)

/-- Nonnegativity of the optimality gap `0 ≤ b ⬝ᵥ y_opt - b ⬝ᵥ y_in`. -/
theorem sub_nonneg_of_mem_sdpFeasibleSet_of_sdpLpOuterSet {k n : Type*} [Fintype k] [Fintype n]
    {A : k → Matrix n n ℝ} {C : Matrix n n ℝ} {L : Set ((k → ℝ) × ℝ)} {Dset : Set (n → ℝ)}
    {b y_in y_opt : k → ℝ} (hy_in : y_in ∈ sdpFeasibleSet A C L)
    (hopt : ∀ y ∈ sdpLpOuterSet A C L Dset, b ⬝ᵥ y ≤ b ⬝ᵥ y_opt) : 0 ≤ b ⬝ᵥ y_opt - b ⬝ᵥ y_in :=
  sub_nonneg.mpr (dotProduct_le_of_mem_sdpFeasibleSet_of_sdpLpOuterSet hy_in hopt)

/-- Monotone non-increasing upper bounds across outer cutting-plane iterations when `D₁ ⊆ D₂`. -/
theorem dotProduct_sdpLpOuterSet_anti {k n : Type*} [Fintype k] [Fintype n]
    {A : k → Matrix n n ℝ} {C : Matrix n n ℝ} {L : Set ((k → ℝ) × ℝ)} {D₁ D₂ : Set (n → ℝ)}
    (hD : D₁ ⊆ D₂) {b y₁ y₂ : k → ℝ} (hy₂ : y₂ ∈ sdpLpOuterSet A C L D₂)
    (hopt₁ : ∀ y ∈ sdpLpOuterSet A C L D₁, b ⬝ᵥ y ≤ b ⬝ᵥ y₁) : b ⬝ᵥ y₂ ≤ b ⬝ᵥ y₁ :=
  hopt₁ y₂ (sdpLpOuterSet_anti A C L hD hy₂)

/-- Primal-dual Frobenius gap identity `frobInner C Z - b ⬝ᵥ y = frobInner (pcpSlack A C y) Z`. -/
theorem IsDualSdpFeasible.frobInner_sub_dotProduct_eq {k n : Type*} [Fintype k] [Fintype n]
    {A : k → Matrix n n ℝ} {b : k → ℝ} {Z : Matrix n n ℝ} (hZ : IsDualSdpFeasible A b Z)
    (C : Matrix n n ℝ) (y : k → ℝ) : frobInner C Z - b ⬝ᵥ y = frobInner (pcpSlack A C y) Z := by
  rw [frobInner_pcpSlack_left, dotProduct]
  exact congrArg (frobInner C Z - ·) (Finset.sum_congr rfl fun i _ ↦ by rw [hZ.2 i, mul_comm])

/-- Weak SDP duality: `(pcpSlack A C y).PosSemidef` and `IsDualSdpFeasible A b Z` imply
`b ⬝ᵥ y ≤ frobInner C Z`. -/
theorem IsDualSdpFeasible.dotProduct_le_frobInner {k n : Type*} [Fintype k] [Fintype n]
    {A : k → Matrix n n ℝ} {b : k → ℝ} {C Z : Matrix n n ℝ} {y : k → ℝ}
    (hZ : IsDualSdpFeasible A b Z) (hy : (pcpSlack A C y).PosSemidef) : b ⬝ᵥ y ≤ frobInner C Z := by
  have hnn : 0 ≤ frobInner (pcpSlack A C y) Z := by
    rw [frobInner_def]; exact hy.trace_mul_nonneg hZ.1.transpose
  linarith [hZ.frobInner_sub_dotProduct_eq C y]

/-- Complementary slackness: `b ⬝ᵥ y = frobInner C Z` holds iff `pcpSlack A C y * Z = 0`. -/
theorem IsDualSdpFeasible.dotProduct_eq_frobInner_iff {k n : Type*} [Fintype k] [Fintype n]
    {A : k → Matrix n n ℝ} {b : k → ℝ} {C Z : Matrix n n ℝ} {y : k → ℝ}
    (hZ : IsDualSdpFeasible A b Z) (hy : (pcpSlack A C y).PosSemidef) :
    b ⬝ᵥ y = frobInner C Z ↔ pcpSlack A C y * Z = 0 := by
  have htr : frobInner (pcpSlack A C y) Z = (pcpSlack A C y * Z).trace := by
    rw [frobInner_def, (Matrix.isHermitian_iff_isSymm.mp hZ.1.isHermitian).eq]
  rw [← hy.trace_mul_eq_zero_iff hZ.1, ← htr, ← hZ.frobInner_sub_dotProduct_eq C y,
    sub_eq_zero, eq_comm]

/-- Frobenius inner product of `M` with `sumOfOuter γ d` expands into rank-one pairings. -/
theorem frobInner_sumOfOuter_right {n ι : Type*} [Fintype n] [Fintype ι]
    (M : Matrix n n ℝ) (γ : ι → ℝ) (d : ι → n → ℝ) :
    frobInner M (sumOfOuter γ d) = ∑ j : ι, γ j * frobInner M (vecMulVec (d j) (d j)) := by
  rw [frobInner_def, (isSymm_sumOfOuter γ d).eq, trace_mul_sumOfOuter]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [frobInner_vecMulVec_self]

/-- Nonnegative LP dual multipliers `γ` matching `b` give a dual-feasible `sumOfOuter γ d`. -/
theorem isDualSdpFeasible_sumOfOuter {k n ι : Type*} [Fintype n] [Fintype ι]
    {A : k → Matrix n n ℝ} {b : k → ℝ} {γ : ι → ℝ} {d : ι → n → ℝ} (hγ : ∀ j : ι, 0 ≤ γ j)
    (hb : ∀ i : k, ∑ j : ι, γ j * sdpCutVec A (d j) i = b i) :
    IsDualSdpFeasible A b (sumOfOuter γ d) := by
  rw [isDualSdpFeasible_iff]
  refine ⟨posSemidef_sumOfOuter hγ d, fun i ↦ ?_⟩
  rw [frobInner_sumOfOuter_right]; simpa only [sdpCutVec_apply] using hb i

/-- Dual SDP objective of `sumOfOuter γ d` equals `∑ j, γ j * sdpCutRhs C (d j)`. -/
theorem frobInner_sumOfOuter_eq_sum_sdpCutRhs {n ι : Type*} [Fintype n] [Fintype ι]
    (C : Matrix n n ℝ) (γ : ι → ℝ) (d : ι → n → ℝ) :
    frobInner C (sumOfOuter γ d) = ∑ j : ι, γ j * sdpCutRhs C (d j) := by
  rw [frobInner_sumOfOuter_right]; exact Finset.sum_congr rfl fun j _ ↦ by rw [sdpCutRhs_def]

/-- Active rank-one LP dual multipliers `(γ, d)` with `d j ∈ Dset` upper-bound `b ⬝ᵥ y` by
`frobInner C (sumOfOuter γ d)` across `sdpLpOuterSet A C L Dset`. -/
theorem dotProduct_le_frobInner_sumOfOuter_of_mem_sdpLpOuterSet {k n ι : Type*}
    [Fintype k] [Fintype n] [Fintype ι] {A : k → Matrix n n ℝ} {b : k → ℝ} {C : Matrix n n ℝ}
    {L : Set ((k → ℝ) × ℝ)} {Dset : Set (n → ℝ)} {γ : ι → ℝ} {d : ι → n → ℝ}
    (hγ : ∀ j : ι, 0 ≤ γ j) (hb : ∀ i : k, ∑ j : ι, γ j * sdpCutVec A (d j) i = b i)
    (hd : ∀ j : ι, d j ∈ Dset) {y : k → ℝ} (hy : y ∈ sdpLpOuterSet A C L Dset) :
    b ⬝ᵥ y ≤ frobInner C (sumOfOuter γ d) := by
  rw [mem_sdpLpOuterSet_iff, isSdpLpCutFeasible_iff] at hy
  have hcut : ∀ j : ι, sdpCutVec A (d j) ⬝ᵥ y ≤ sdpCutRhs C (d j) := fun j ↦
    (sdpCutVec_dotProduct_le_sdpCutRhs_iff A C (d j) y).mpr (hy.2 (d j) (hd j))
  have hby : b ⬝ᵥ y = ∑ j : ι, γ j * (sdpCutVec A (d j) ⬝ᵥ y) := by
    calc
      b ⬝ᵥ y = ∑ i : k, (∑ j : ι, γ j * sdpCutVec A (d j) i) * y i := by simp only [dotProduct, hb]
      _ = ∑ i : k, ∑ j : ι, γ j * (sdpCutVec A (d j) i * y i) :=
        Finset.sum_congr rfl fun _ _ ↦ by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
      _ = ∑ j : ι, γ j * (sdpCutVec A (d j) ⬝ᵥ y) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ by simp [dotProduct, Finset.mul_sum]
  rw [hby, frobInner_sumOfOuter_eq_sum_sdpCutRhs]
  exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hcut j) (hγ j)

/-- Under LP strong duality `b ⬝ᵥ y_opt = ∑ j, γ j * sdpCutRhs C (d j)`, `sumOfOuter γ d` is dual
SDP feasible with dual objective `b ⬝ᵥ y_opt`. -/
theorem frobInner_sumOfOuter_eq_of_lp_strong_duality {k n ι : Type*} [Fintype k] [Fintype n]
    [Fintype ι] {A : k → Matrix n n ℝ} {b : k → ℝ} {C : Matrix n n ℝ} {γ : ι → ℝ}
    {d : ι → n → ℝ} {y_opt : k → ℝ} (hγ : ∀ j : ι, 0 ≤ γ j)
    (hb : ∀ i : k, ∑ j : ι, γ j * sdpCutVec A (d j) i = b i)
    (hstrong : b ⬝ᵥ y_opt = ∑ j : ι, γ j * sdpCutRhs C (d j)) :
    IsDualSdpFeasible A b (sumOfOuter γ d) ∧ frobInner C (sumOfOuter γ d) = b ⬝ᵥ y_opt :=
  ⟨isDualSdpFeasible_sumOfOuter hγ hb,
    (frobInner_sumOfOuter_eq_sum_sdpCutRhs C γ d).trans hstrong.symm⟩

end OuterBoundsAndDualCertificates

/-! ### Projective ray steps, integer stopping, first-hit separation, and re-optimization -/

section ProjectiveStepsAndSeparation

private lemma mem_of_convex_ray_le {k : Type*} {P : Set (k → ℝ)} (hP : Convex ℝ P)
    {y d : k → ℝ} {t tMax : ℝ} (hy : y ∈ P) (htMax : y + tMax • d ∈ P)
    (ht0 : 0 ≤ t) (hle : t ≤ tMax) : y + t • d ∈ P := by
  rcases eq_or_lt_of_le (ht0.trans hle) with hzero | hpos
  · simpa [le_antisymm (hle.trans_eq hzero.symm) ht0] using hy
  · have hlin : (1 - t / tMax) • y + (t / tMax) • (y + tMax • d) = y + t • d := by
      rw [smul_add, sub_smul, one_smul, smul_smul, div_mul_cancel₀ t hpos.ne']; abel
    rw [← hlin]
    exact hP hy htMax (sub_nonneg.mpr ((div_le_one hpos).mpr hle)) (div_nonneg ht0 hpos.le)
      (sub_add_cancel 1 (t / tMax))

/-- Slack ray identity along the outer-minus-inner direction `d = y_out - y_in`. -/
theorem pcpSlack_ray_sub {k n : Type*} [Fintype k] (A : k → Matrix n n ℝ) (C : Matrix n n ℝ)
    (y_in y_out : k → ℝ) (t : ℝ) :
    pcpSlack A C (y_in + t • (y_out - y_in)) =
      pcpSlack A C y_in + t • (-pcpLinearMap A (y_out - y_in)) :=
  pcpSlack_ray A C y_in (y_out - y_in) t

/-- Interior update: for `α ∈ Set.Icc 0 1`, `y_in + (α * tStar) • d ∈ sdpFeasibleSet A C L`. -/
theorem sdpFeasibleSet_mem_of_Icc_mul_step {k n : Type*} [Fintype k]
    {A : k → Matrix n n ℝ} {C : Matrix n n ℝ} {L : Set ((k → ℝ) × ℝ)} {y_in d : k → ℝ}
    {tStar α : ℝ} (hy_in : y_in ∈ sdpFeasibleSet A C L)
    (hpierce : y_in + tStar • d ∈ sdpFeasibleSet A C L) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    y_in + (α * tStar) • d ∈ sdpFeasibleSet A C L := by
  have hlin : (1 - α) • y_in + α • (y_in + tStar • d) = y_in + (α * tStar) • d := by
    rw [smul_add, sub_smul, one_smul, smul_smul]; abel
  rw [← hlin]
  exact convex_sdpFeasibleSet A C L hy_in hpierce (sub_nonneg.mpr hα.2) hα.1 (sub_add_cancel 1 α)

/-- Scaling a feasible ray step `tStar` by `α ∈ Set.Icc 0 1` stays in `polytopeRayStepSet`. -/
theorem polytopeRayStepSet_mem_of_Icc_mul {k n : Type*} [Fintype k]
    {A : k → Matrix n n ℝ} {C : Matrix n n ℝ} {L : Set ((k → ℝ) × ℝ)} {y_in d : k → ℝ}
    {tStar α : ℝ} (hy_in : y_in ∈ sdpFeasibleSet A C L)
    (htStar : tStar ∈ polytopeRayStepSet (sdpFeasibleSet A C L) y_in d)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    α * tStar ∈ polytopeRayStepSet (sdpFeasibleSet A C L) y_in d := by
  rw [mem_polytopeRayStepSet_iff] at htStar ⊢
  exact ⟨mul_nonneg hα.1 htStar.1, sdpFeasibleSet_mem_of_Icc_mul_step hy_in htStar.2 hα⟩

/-- Strict interiority preservation along `[0, 1)` toward a positive semidefinite pierce point. -/
theorem posDef_pcpSlack_of_Ico_mul_step {k n : Type*} [Fintype k]
    {A : k → Matrix n n ℝ} {C : Matrix n n ℝ} {y_in d : k → ℝ} {tStar α : ℝ}
    (hX : (pcpSlack A C y_in).PosDef) (hpierce : (pcpSlack A C (y_in + tStar • d)).PosSemidef)
    (hα : α ∈ Set.Ico (0 : ℝ) 1) : (pcpSlack A C (y_in + (α * tStar) • d)).PosDef := by
  have hlin : y_in + (α * tStar) • d = (1 - α) • y_in + α • (y_in + tStar • d) := by
    rw [smul_add, sub_smul, one_smul, smul_smul]; abel
  rw [hlin, pcpSlack_affine_combo A C y_in (y_in + tStar • d) (sub_add_cancel 1 α)]
  exact (hX.smul (sub_pos.mpr hα.2)).add_posSemidef (hpierce.smul hα.1)

/-- Integer-relaxation floor stopping criterion when `⌊ub⌋ = ⌊lb⌋` and `optVal = (z : ℝ)`. -/
theorem int_opt_eq_floor_of_floor_ub_eq_floor_lb {lb ub optVal : ℝ} {z : ℤ}
    (hlb : lb ≤ optVal) (hub : optVal ≤ ub) (hz : optVal = (z : ℝ)) (hfloor : ⌊ub⌋ = ⌊lb⌋) :
    z = ⌊lb⌋ ∧ optVal = (⌊lb⌋ : ℝ) := by
  have heq : z = ⌊lb⌋ := le_antisymm ((Int.le_floor.mpr (hz ▸ hub)).trans_eq hfloor)
    (Int.cast_le.mp ((Int.floor_le lb).trans (hz ▸ hlb)))
  exact ⟨heq, hz.trans (congrArg Int.cast heq)⟩

/-- Combinatorial SDP relaxation stopping criterion when `⌊b ⬝ᵥ y_opt⌋ = ⌊b ⬝ᵥ y_in⌋`. -/
theorem int_opt_eq_floor_of_sdpFeasibleSet_and_sdpLpOuterSet {k n : Type*} [Fintype k]
    [Fintype n] {A : k → Matrix n n ℝ} {C : Matrix n n ℝ} {L : Set ((k → ℝ) × ℝ)}
    {Dset : Set (n → ℝ)} {b y_in y_opt y_star : k → ℝ} {z : ℤ}
    (hy_star : y_star ∈ sdpFeasibleSet A C L) (hlb : b ⬝ᵥ y_in ≤ b ⬝ᵥ y_star)
    (hopt : ∀ y ∈ sdpLpOuterSet A C L Dset, b ⬝ᵥ y ≤ b ⬝ᵥ y_opt)
    (hz : b ⬝ᵥ y_star = (z : ℝ)) (hfloor : ⌊b ⬝ᵥ y_opt⌋ = ⌊b ⬝ᵥ y_in⌋) :
    z = ⌊b ⬝ᵥ y_in⌋ ∧ b ⬝ᵥ y_star = (⌊b ⬝ᵥ y_in⌋ : ℝ) :=
  int_opt_eq_floor_of_floor_ub_eq_floor_lb hlb
    (dotProduct_le_of_mem_sdpFeasibleSet_of_sdpLpOuterSet hy_star hopt) hz hfloor

/-- Every `y_in + t • d` with `t ∈ Set.Icc 0 tStar` belongs to `sdpFeasibleSet A C L`. -/
theorem sdpFeasibleSet_mem_of_mem_Icc_step {k n : Type*} [Fintype k]
    {A : k → Matrix n n ℝ} {C : Matrix n n ℝ} {L : Set ((k → ℝ) × ℝ)} {y_in d : k → ℝ}
    {tStar t : ℝ} (hy_in : y_in ∈ sdpFeasibleSet A C L)
    (hpierce : y_in + tStar • d ∈ sdpFeasibleSet A C L) (ht : t ∈ Set.Icc (0 : ℝ) tStar) :
    y_in + t • d ∈ sdpFeasibleSet A C L :=
  mem_of_convex_ray_le (convex_sdpFeasibleSet A C L) hy_in hpierce ht.1 ht.2

/-- Simultaneous ray separation, segment feasibility, and step maximality from a first-hit cut. -/
theorem firstHit_ray_separation_and_feasibility {k n : Type*} [Fintype k] [Fintype n]
    {A : k → Matrix n n ℝ} {C : Matrix n n ℝ} {L : Set ((k → ℝ) × ℝ)} (Dset : Set (n → ℝ))
    {y_in d : k → ℝ} {tStar : ℝ} {v : n → ℝ} (hy_in : y_in ∈ sdpFeasibleSet A C L)
    (ht0 : 0 ≤ tStar) (hpierce : y_in + tStar • d ∈ sdpFeasibleSet A C L)
    (hv : IsFirstHitVec (pcpSlack A C y_in) (-pcpLinearMap A d) tStar v) :
    IsGreatest (polytopeRayStepSet (sdpFeasibleSet A C L) y_in d) tStar ∧
      sdpCutVec A v ⬝ᵥ (y_in + tStar • d) = sdpCutRhs C v ∧
      (∀ t > tStar, sdpCutRhs C v < sdpCutVec A v ⬝ᵥ (y_in + t • d) ∧
        y_in + t • d ∉ sdpLpOuterSet A C L (insert v Dset)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) tStar, y_in + t • d ∈ sdpFeasibleSet A C L) := by
  have hpierce_psd : (pcpSlack A C y_in + tStar • (-pcpLinearMap A d)).PosSemidef := by
    rw [← pcpSlack_ray]; exact (isSdpProgramFeasible_iff.mp (mem_sdpFeasibleSet_iff.mp hpierce)).1
  have hmax_sdp := hv.isMaxSdpStep hpierce_psd
  have hgreatest : IsGreatest (polytopeRayStepSet (sdpFeasibleSet A C L) y_in d) tStar := by
    refine ⟨mem_polytopeRayStepSet_iff.mpr ⟨ht0, hpierce⟩, fun t ht ↦ ?_⟩
    rw [mem_polytopeRayStepSet_sdpFeasibleSet_iff, mem_sdpRaySet_iff] at ht
    exact hmax_sdp.le_of_posSemidef ht.2.1
  have heq_pierce : sdpCutVec A v ⬝ᵥ (y_in + tStar • d) = sdpCutRhs C v := by
    rw [sdpCutVec_dotProduct_eq_sdpCutRhs_iff, pcpSlack_ray]; exact (isFirstHitVec_iff.mp hv).1
  have hsep : ∀ t > tStar, sdpCutRhs C v < sdpCutVec A v ⬝ᵥ (y_in + t • d) ∧
      y_in + t • d ∉ sdpLpOuterSet A C L (insert v Dset) := by
    intro t ht
    have hlt := hv.frobInner_gt_lt_zero ht
    have hcut_lt : sdpCutRhs C v < sdpCutVec A v ⬝ᵥ (y_in + t • d) := by
      rw [← pcpSlack_ray, pcpSlack_def, frobInner_sub_left, ← sdpCutRhs_def,
        ← sdpCutVec_dotProduct_eq] at hlt
      linarith
    refine ⟨hcut_lt, fun hmem ↦ ?_⟩
    rw [mem_sdpLpOuterSet_iff, isSdpLpCutFeasible_insert_iff,
      ← sdpCutVec_dotProduct_le_sdpCutRhs_iff] at hmem
    exact not_lt_of_ge hmem.1 hcut_lt
  exact ⟨hgreatest, heq_pierce, hsep,
    fun t ht ↦ sdpFeasibleSet_mem_of_mem_Icc_step hy_in hpierce ht⟩

/-- If projecting `y_in` toward `y_out` gives `tStar < 1`, adjoining `v` cuts off `y_out`. -/
theorem firstHit_not_mem_sdpLpOuterSet_insert_of_lt_one {k n : Type*} [Fintype k] [Fintype n]
    {A : k → Matrix n n ℝ} {C : Matrix n n ℝ} (L : Set ((k → ℝ) × ℝ)) (Dset : Set (n → ℝ))
    {y_in y_out : k → ℝ} {tStar : ℝ} {v : n → ℝ}
    (hv : IsFirstHitVec (pcpSlack A C y_in) (-pcpLinearMap A (y_out - y_in)) tStar v)
    (ht1 : tStar < 1) : y_out ∉ sdpLpOuterSet A C L (insert v Dset) := by
  intro hmem
  have hlt := hv.frobInner_gt_lt_zero ht1
  have hslack : pcpSlack A C y_in + (1 : ℝ) • (-pcpLinearMap A (y_out - y_in)) =
      pcpSlack A C y_out := by rw [← pcpSlack_ray A C y_in (y_out - y_in) 1]; simp
  rw [hslack] at hlt
  rw [mem_sdpLpOuterSet_iff, isSdpLpCutFeasible_insert_iff] at hmem
  exact not_le_of_gt hlt hmem.1

/-- Optimality certification when `1 ∈ polytopeRayStepSet` toward an outer maximizer `y_out`. -/
theorem sdpOptimal_of_one_mem_polytopeRayStepSet {k n : Type*} [Fintype k] [Fintype n]
    {A : k → Matrix n n ℝ} {C : Matrix n n ℝ} {L : Set ((k → ℝ) × ℝ)} {Dset : Set (n → ℝ)}
    {b y_in y_out : k → ℝ} (hopt : ∀ y ∈ sdpLpOuterSet A C L Dset, b ⬝ᵥ y ≤ b ⬝ᵥ y_out)
    (hone : (1 : ℝ) ∈ polytopeRayStepSet (sdpFeasibleSet A C L) y_in (y_out - y_in)) :
    y_out ∈ sdpFeasibleSet A C L ∧ ∀ y ∈ sdpFeasibleSet A C L, b ⬝ᵥ y ≤ b ⬝ᵥ y_out := by
  rw [mem_polytopeRayStepSet_iff] at hone
  exact ⟨by simpa using hone.2,
    fun y hy ↦ dotProduct_le_of_mem_sdpFeasibleSet_of_sdpLpOuterSet hy hopt⟩

/-- Optimality certification when `1 ≤ tStar` at a feasible pierce point toward `y_out`. -/
theorem sdpOptimal_of_one_le_step {k n : Type*} [Fintype k] [Fintype n]
    {A : k → Matrix n n ℝ} {C : Matrix n n ℝ} {L : Set ((k → ℝ) × ℝ)} {Dset : Set (n → ℝ)}
    {b y_in y_out : k → ℝ} {tStar : ℝ} (hy_in : y_in ∈ sdpFeasibleSet A C L)
    (hpierce : y_in + tStar • (y_out - y_in) ∈ sdpFeasibleSet A C L) (ht1 : 1 ≤ tStar)
    (hopt : ∀ y ∈ sdpLpOuterSet A C L Dset, b ⬝ᵥ y ≤ b ⬝ᵥ y_out) :
    y_out ∈ sdpFeasibleSet A C L ∧ ∀ y ∈ sdpFeasibleSet A C L, b ⬝ᵥ y ≤ b ⬝ᵥ y_out :=
  sdpOptimal_of_one_mem_polytopeRayStepSet (y_in := y_in) hopt
    (mem_polytopeRayStepSet_iff.mpr
      ⟨zero_le_one, sdpFeasibleSet_mem_of_mem_Icc_step hy_in hpierce ⟨zero_le_one, ht1⟩⟩)

/-- Forward ray step lengths for `P₁ ∩ P₂` equal the intersection of the individual step sets. -/
@[simp, grind =] theorem polytopeRayStepSet_inter {k : Type*} (P₁ P₂ : Set (k → ℝ)) (y d : k → ℝ) :
    polytopeRayStepSet (P₁ ∩ P₂) y d = polytopeRayStepSet P₁ y d ∩ polytopeRayStepSet P₂ y d := by
  ext t; simp only [Set.mem_inter_iff, mem_polytopeRayStepSet_iff]; tauto

/-- Two-constraint projection splitting: `min t₁ t₂` maximizes forward steps in `P₁ ∩ P₂`. -/
theorem isGreatest_polytopeRayStepSet_inter {k : Type*} {P₁ P₂ : Set (k → ℝ)} {y d : k → ℝ}
    {t₁ t₂ : ℝ} (h₁ : IsGreatest (polytopeRayStepSet P₁ y d) t₁)
    (h₂ : IsGreatest (polytopeRayStepSet P₂ y d) t₂)
    (hconv₁ : Convex ℝ P₁) (hconv₂ : Convex ℝ P₂) (hy : y ∈ P₁ ∩ P₂) :
    IsGreatest (polytopeRayStepSet (P₁ ∩ P₂) y d) (min t₁ t₂) := by
  have ht₁ := mem_polytopeRayStepSet_iff.mp h₁.1
  have ht₂ := mem_polytopeRayStepSet_iff.mp h₂.1
  have hmin0 : 0 ≤ min t₁ t₂ := le_min ht₁.1 ht₂.1
  refine ⟨mem_polytopeRayStepSet_iff.mpr ⟨hmin0, ?_, ?_⟩, fun t ht ↦ ?_⟩
  · exact mem_of_convex_ray_le hconv₁ hy.1 ht₁.2 hmin0 (min_le_left t₁ t₂)
  · exact mem_of_convex_ray_le hconv₂ hy.2 ht₂.2 hmin0 (min_le_right t₁ t₂)
  · rw [polytopeRayStepSet_inter] at ht; exact le_min (h₁.2 ht.1) (h₂.2 ht.2)

/-- Linear-cut feasibility over `L₁ ∪ L₂` splits into feasibility on `L₁` and `L₂`. -/
@[grind =] theorem isLinearCutFeasible_union_iff {k : Type*} [Fintype k]
    {L₁ L₂ : Set ((k → ℝ) × ℝ)} {y : k → ℝ} :
    IsLinearCutFeasible (L₁ ∪ L₂) y ↔ IsLinearCutFeasible L₁ y ∧ IsLinearCutFeasible L₂ y := by
  simp only [isLinearCutFeasible_iff, Set.mem_union]
  exact ⟨fun h ↦ ⟨fun p hp ↦ h p (.inl hp), fun p hp ↦ h p (.inr hp)⟩,
    fun ⟨h₁, h₂⟩ p hp ↦ hp.elim (h₁ p) (h₂ p)⟩

/-- Dynamic re-optimization intersection identity for outer approximations. -/
theorem sdpLpOuterSet_union {k n : Type*} [Fintype k] [Fintype n]
    (A : k → Matrix n n ℝ) (C : Matrix n n ℝ) (L₁ L₂ : Set ((k → ℝ) × ℝ))
    (D₁ D₂ : Set (n → ℝ)) :
    sdpLpOuterSet A C (L₁ ∪ L₂) (D₁ ∪ D₂) =
      sdpLpOuterSet A C L₁ D₁ ∩ sdpLpOuterSet A C L₂ D₂ := by
  ext y
  simp only [mem_sdpLpOuterSet_iff, isSdpLpCutFeasible_iff, isLinearCutFeasible_union_iff,
    Set.mem_inter_iff, Set.mem_union]
  exact ⟨fun ⟨⟨hL₁, hL₂⟩, hD⟩ ↦
      ⟨⟨hL₁, fun d hd ↦ hD d (.inl hd)⟩, ⟨hL₂, fun d hd ↦ hD d (.inr hd)⟩⟩,
    fun ⟨⟨hL₁, hD₁⟩, ⟨hL₂, hD₂⟩⟩ ↦ ⟨⟨hL₁, hL₂⟩, fun d hd ↦ hd.elim (hD₁ d) (hD₂ d)⟩⟩

/-- Dynamic re-optimization identity for `sdpFeasibleSet` upon adjoining `L₂`. -/
theorem sdpFeasibleSet_union {k n : Type*} [Fintype k]
    (A : k → Matrix n n ℝ) (C : Matrix n n ℝ) (L₁ L₂ : Set ((k → ℝ) × ℝ)) :
    sdpFeasibleSet A C (L₁ ∪ L₂) = sdpFeasibleSet A C L₁ ∩ {y | IsLinearCutFeasible L₂ y} := by
  ext y
  simp only [mem_sdpFeasibleSet_iff, isSdpProgramFeasible_iff, isLinearCutFeasible_union_iff,
    Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc]

end ProjectiveStepsAndSeparation

/-! ### Finite cut-pool convergence, initial box bounds, and cut normalization -/

section FinitePoolBoxAndNormalization

/-- Finite-pool dichotomy: either `y_out` is optimal over `↑U` or violates a new cut in `U`. -/
theorem sdpLpOuterSet_finset_optimal_or_exists_violated_cut {k n : Type*} [Fintype k]
    [Fintype n] {A : k → Matrix n n ℝ} {C : Matrix n n ℝ} {L : Set ((k → ℝ) × ℝ)}
    {U D_curr : Finset (n → ℝ)} (hDU : D_curr ⊆ U) {b y_out : k → ℝ}
    (hy_out : y_out ∈ sdpLpOuterSet A C L ↑D_curr)
    (hopt : ∀ y ∈ sdpLpOuterSet A C L ↑D_curr, b ⬝ᵥ y ≤ b ⬝ᵥ y_out) :
    (y_out ∈ sdpLpOuterSet A C L ↑U ∧ ∀ y ∈ sdpLpOuterSet A C L ↑U, b ⬝ᵥ y ≤ b ⬝ᵥ y_out) ∨
      ∃ d ∈ U, d ∉ D_curr ∧ frobInner (pcpSlack A C y_out) (vecMulVec d d) < 0 := by
  by_cases hmemU : y_out ∈ sdpLpOuterSet A C L ↑U
  · exact .inl ⟨hmemU, fun y hy ↦ dotProduct_sdpLpOuterSet_anti (Finset.coe_subset.mpr hDU) hy hopt⟩
  · right
    rw [mem_sdpLpOuterSet_iff, isSdpLpCutFeasible_iff] at hy_out hmemU
    push Not at hmemU
    obtain ⟨d, hdU, hlt⟩ := hmemU hy_out.1
    exact ⟨d, Finset.mem_coe.mp hdU, fun hdC ↦ not_le_of_gt hlt (hy_out.2 d hdC), hlt⟩

/-- Finite-cut-universe iteration bound when each step `m < T` adds a new cut from `U`. -/
theorem finset_cut_seq_card_bound {n : Type*} {U : Finset (n → ℝ)} {DSeq : ℕ → Finset (n → ℝ)}
    {T : ℕ} (h0 : DSeq 0 ⊆ U)
    (hstep : ∀ m < T, DSeq m ⊆ DSeq (m + 1) ∧ DSeq (m + 1) ⊆ U ∧
      ∃ v ∈ U, v ∉ DSeq m ∧ v ∈ DSeq (m + 1)) :
    (DSeq 0).card + T ≤ U.card ∧ T ≤ U.card - (DSeq 0).card ∧ T ≤ U.card := by
  classical
  have hmain : ∀ t ≤ T, (DSeq 0).card + t ≤ (DSeq t).card ∧ DSeq t ⊆ U := by
    intro t ht
    induction t with
    | zero => exact ⟨by simp, h0⟩
    | succ m ih =>
      obtain ⟨hcard_m, _⟩ := ih (Nat.le_of_succ_le ht)
      obtain ⟨hsub_m, hU_succ, v, _, hv_not, hv_mem⟩ := hstep m ht
      have hcard_ins : (DSeq m).card + 1 ≤ (DSeq (m + 1)).card := by
        rw [← Finset.card_insert_of_notMem hv_not]
        exact Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hv_mem, hsub_m⟩)
      exact ⟨by omega, hU_succ⟩
  obtain ⟨hcardT, hsubT⟩ := hmain T le_rfl
  have hleU : (DSeq 0).card + T ≤ U.card := hcardT.trans (Finset.card_le_card hsubT)
  exact ⟨hleU, by omega, by omega⟩

/-- Concrete outer-relaxation trajectory bound when each step `m < T` adjoins a violated cut. -/
theorem sdpLpOuterSet_cut_seq_iteration_bound {k n : Type*} [Fintype k] [Fintype n]
    {A : k → Matrix n n ℝ} {C : Matrix n n ℝ} {L : Set ((k → ℝ) × ℝ)}
    {U : Finset (n → ℝ)} {DSeq : ℕ → Finset (n → ℝ)} {ySeq : ℕ → k → ℝ} {vSeq : ℕ → n → ℝ}
    {T : ℕ} (h0 : DSeq 0 ⊆ U) (hy : ∀ m < T, ySeq m ∈ sdpLpOuterSet A C L ↑(DSeq m))
    (hvU : ∀ m < T, vSeq m ∈ U)
    (hsep : ∀ m < T, frobInner (pcpSlack A C (ySeq m)) (vecMulVec (vSeq m) (vSeq m)) < 0)
    (hupd : ∀ m < T, DSeq m ⊆ DSeq (m + 1) ∧ DSeq (m + 1) ⊆ U ∧ vSeq m ∈ DSeq (m + 1)) :
    (DSeq 0).card + T ≤ U.card ∧ T ≤ U.card - (DSeq 0).card ∧ T ≤ U.card := by
  refine finset_cut_seq_card_bound h0 fun m hm ↦ ?_
  obtain ⟨hsub, hU, hv_in⟩ := hupd m hm
  exact ⟨hsub, hU, vSeq m, hvU m hm, fun hmem ↦ not_le_of_gt (hsep m hm)
    ((isSdpLpCutFeasible_iff.mp (mem_sdpLpOuterSet_iff.mp (hy m hm))).2 (vSeq m) hmem), hv_in⟩

/-- Symmetric box linear constraints confining each coordinate `y i` to `[-B, B]`. -/
def boxLinearCuts (k : Type*) [DecidableEq k] (B : ℝ) : Set ((k → ℝ) × ℝ) :=
  (Set.range fun i : k ↦ (Pi.single i (1 : ℝ), B)) ∪
    (Set.range fun i : k ↦ (-Pi.single i (1 : ℝ), B))

theorem boxLinearCuts_def (k : Type*) [DecidableEq k] (B : ℝ) :
    boxLinearCuts k B = (Set.range fun i : k ↦ (Pi.single i (1 : ℝ), B)) ∪
      (Set.range fun i : k ↦ (-Pi.single i (1 : ℝ), B)) := rfl

theorem mem_boxLinearCuts_iff {k : Type*} [DecidableEq k] {B : ℝ} {p : (k → ℝ) × ℝ} :
    p ∈ boxLinearCuts k B ↔
      (∃ i : k, (Pi.single i (1 : ℝ), B) = p) ∨ (∃ i : k, (-Pi.single i (1 : ℝ), B) = p) :=
  Iff.rfl

/-- Feasibility for `boxLinearCuts k B` is equivalent to `∀ i : k, y i ∈ Set.Icc (-B) B`. -/
@[grind =] theorem isLinearCutFeasible_boxLinearCuts_iff {k : Type*} [Fintype k]
    [DecidableEq k] {B : ℝ} {y : k → ℝ} :
    IsLinearCutFeasible (boxLinearCuts k B) y ↔ ∀ i : k, y i ∈ Set.Icc (-B) B := by
  simp only [isLinearCutFeasible_iff, mem_boxLinearCuts_iff, Set.mem_Icc]
  refine ⟨fun h i ↦ ?_, ?_⟩
  · have hpos := h (Pi.single i 1, B) (.inl ⟨i, rfl⟩)
    have hneg := h (-Pi.single i 1, B) (.inr ⟨i, rfl⟩)
    simp only [single_dotProduct, one_mul, neg_dotProduct] at hpos hneg
    exact ⟨by linarith, hpos⟩
  · rintro h _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · simpa only [single_dotProduct, one_mul] using (h i).2
    · simp only [neg_dotProduct, single_dotProduct, one_mul]; linarith [(h i).1]

/-- Any outer relaxation `sdpLpOuterSet A C (boxLinearCuts k B) Dset` is bounded in `k → ℝ`. -/
theorem isBounded_sdpLpOuterSet_boxLinearCuts {k n : Type*} [Fintype k] [DecidableEq k]
    [Fintype n] (A : k → Matrix n n ℝ) (C : Matrix n n ℝ) (B : ℝ) (Dset : Set (n → ℝ)) :
    Bornology.IsBounded (sdpLpOuterSet A C (boxLinearCuts k B) Dset) := by
  refine Metric.isBounded_closedBall (x := (0 : k → ℝ)) (r := |B|) |>.subset fun y hy ↦ ?_
  rw [mem_sdpLpOuterSet_iff, isSdpLpCutFeasible_iff, isLinearCutFeasible_boxLinearCuts_iff] at hy
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg (abs_nonneg B)).mpr fun i ↦ (abs_le.mpr ?_)
  exact ⟨(neg_le_neg (le_abs_self B)).trans (hy.1 i).1, (hy.1 i).2.trans (le_abs_self B)⟩

/-- Dividing a rank-one cutting plane by any `s > 0` preserves the cut half-space. -/
theorem sdpCutVec_inv_smul_dotProduct_le_iff {k n : Type*} [Fintype k] [Fintype n]
    (A : k → Matrix n n ℝ) (C : Matrix n n ℝ) (v : n → ℝ) (y : k → ℝ) {s : ℝ} (hs : 0 < s) :
    (s⁻¹ • sdpCutVec A v) ⬝ᵥ y ≤ s⁻¹ * sdpCutRhs C v ↔ sdpCutVec A v ⬝ᵥ y ≤ sdpCutRhs C v := by
  rw [smul_dotProduct, smul_eq_mul, mul_le_mul_iff_right₀ (inv_pos.mpr hs)]

/-- Normalizing `sdpCutVec A v` and `sdpCutRhs C v` by the positive infinity norm preserves the
cut half-space and normalizes the coefficient infinity norm to `1`. -/
theorem sdpCutVec_sup_norm_normalize {k n : Type*} [Fintype k] [Nonempty k] [Fintype n]
    (A : k → Matrix n n ℝ) (C : Matrix n n ℝ) (v : n → ℝ)
    (hs : 0 < Finset.univ.sup' Finset.univ_nonempty fun i : k ↦ |sdpCutVec A v i|) :
    let s : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i : k ↦ |sdpCutVec A v i|
    (∀ y : k → ℝ, (s⁻¹ • sdpCutVec A v) ⬝ᵥ y ≤ s⁻¹ * sdpCutRhs C v ↔
      sdpCutVec A v ⬝ᵥ y ≤ sdpCutRhs C v) ∧
      (∀ i : k, |(s⁻¹ • sdpCutVec A v) i| ≤ 1) ∧
      ∃ iMax : k, |(s⁻¹ • sdpCutVec A v) iMax| = 1 := by
  intro s; have hs_pos : 0 < s := hs
  refine ⟨fun y ↦ sdpCutVec_inv_smul_dotProduct_le_iff A C v y hs_pos, fun i ↦ ?_, ?_⟩
  · have hle := Finset.le_sup' (fun j : k ↦ |sdpCutVec A v j|) (Finset.mem_univ i)
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hs_pos)]
    exact (mul_le_mul_of_nonneg_left hle (inv_pos.mpr hs_pos).le).trans_eq
      (inv_mul_cancel₀ hs_pos.ne')
  · obtain ⟨iMax, _, hiMax⟩ :=
      Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j : k ↦ |sdpCutVec A v j|)
    exact ⟨iMax, by rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hs_pos),
      ← hiMax, inv_mul_cancel₀ hs_pos.ne']⟩

/-- Threshold specialization of cut normalization above `100000`. -/
theorem sdpCutVec_sup_norm_normalize_of_gt_threshold {k n : Type*} [Fintype k] [Nonempty k]
    [Fintype n] (A : k → Matrix n n ℝ) (C : Matrix n n ℝ) (v : n → ℝ)
    (hthr : (100000 : ℝ) < Finset.univ.sup' Finset.univ_nonempty fun i : k ↦ |sdpCutVec A v i|) :
    let s : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i : k ↦ |sdpCutVec A v i|
    (∀ y : k → ℝ, (s⁻¹ • sdpCutVec A v) ⬝ᵥ y ≤ s⁻¹ * sdpCutRhs C v ↔
      sdpCutVec A v ⬝ᵥ y ≤ sdpCutRhs C v) ∧
      (∀ i : k, |(s⁻¹ • sdpCutVec A v) i| ≤ 1) ∧
      ∃ iMax : k, |(s⁻¹ • sdpCutVec A v) iMax| = 1 :=
  sdpCutVec_sup_norm_normalize A C v (lt_trans (by norm_num) hthr)

end FinitePoolBoxAndNormalization

/-! ### Non-degenerate `Fin 2` projective cutting-plane execution witness -/

section FinTwoWitness

/-- Concrete `2 × 2` projective cutting-plane execution witness certifying box initialization,
first-hit ray separation, strict interior update, and zero-gap primal-dual optimality. -/
theorem pcpBoxFirstHit_fin_two_witness :
    let A : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun r s : Fin 2 ↦ if r = s then (2 : ℝ) else 1
    let b : Fin 1 → ℝ := fun _ ↦ 1; let L : Set ((Fin 1 → ℝ) × ℝ) := boxLinearCuts (Fin 1) 10
    let y_in : Fin 1 → ℝ := 0; let y_out : Fin 1 → ℝ := fun _ ↦ 10; let v : Fin 2 → ℝ := ![1, -1]
    let y_pierce : Fin 1 → ℝ := y_in + (1 / 10 : ℝ) • (y_out - y_in)
    let y_next : Fin 1 → ℝ := y_in + ((3 / 10 : ℝ) * (1 / 10 : ℝ)) • (y_out - y_in)
    let Z : Matrix (Fin 2) (Fin 2) ℝ := sumOfOuter (fun _ : Fin 1 ↦ (1 / 2 : ℝ)) (fun _ ↦ v)
    y_in ∈ sdpFeasibleSet A C L ∧ (pcpSlack A C y_in).PosDef ∧
      y_out ∈ sdpLpOuterSet A C L ∅ ∧ (∀ y ∈ sdpLpOuterSet A C L ∅, b ⬝ᵥ y ≤ b ⬝ᵥ y_out) ∧
      y_pierce ∈ sdpFeasibleSet A C L ∧
      IsFirstHitVec (pcpSlack A C y_in) (-pcpLinearMap A (y_out - y_in)) (1 / 10) v ∧
      y_out ∉ sdpLpOuterSet A C L {v} ∧ y_next ∈ sdpFeasibleSet A C L ∧
      (pcpSlack A C y_next).PosDef ∧ IsDualSdpFeasible A b Z ∧
      frobInner C Z = b ⬝ᵥ y_pierce ∧ (∀ y ∈ sdpFeasibleSet A C L, b ⬝ᵥ y ≤ b ⬝ᵥ y_pierce) := by
  intro A C b L y_in y_out v y_pierce y_next Z
  have hC_decomp : C = (1 : Matrix (Fin 2) (Fin 2) ℝ) + vecMulVec ![1, 1] ![1, 1] := by
    ext r s; fin_cases r <;> fin_cases s <;> norm_num [C, Matrix.one_apply, Matrix.vecMulVec_apply]
  have hC_pd : C.PosDef := hC_decomp ▸ PosDef.one.add_posSemidef (posSemidef_vecMulVec_self ![1, 1])
  have hy_in_pd : (pcpSlack A C y_in).PosDef := by simpa only [y_in, pcpSlack_zero] using hC_pd
  have hy_in_L : IsLinearCutFeasible L y_in := by
    rw [isLinearCutFeasible_boxLinearCuts_iff]; intro i; fin_cases i; norm_num [y_in]
  have hy_in_feas : y_in ∈ sdpFeasibleSet A C L :=
    mem_sdpFeasibleSet_iff.mpr (isSdpProgramFeasible_iff.mpr ⟨hy_in_pd.posSemidef, hy_in_L⟩)
  have hy_out_mem : y_out ∈ sdpLpOuterSet A C L ∅ := by
    rw [mem_sdpLpOuterSet_iff, isSdpLpCutFeasible_empty_right_iff,
      isLinearCutFeasible_boxLinearCuts_iff]; intro i; fin_cases i; norm_num [y_out]
  have hy_out_opt : ∀ y ∈ sdpLpOuterSet A C L ∅, b ⬝ᵥ y ≤ b ⬝ᵥ y_out := fun y hy ↦ by
    rw [mem_sdpLpOuterSet_iff, isSdpLpCutFeasible_empty_right_iff,
      isLinearCutFeasible_boxLinearCuts_iff] at hy; simpa [dotProduct, b, y_out] using (hy 0).2
  have hpierce_slack : pcpSlack A C y_pierce = vecMulVec ![1, 1] ![1, 1] := by
    ext r s; fin_cases r <;> fin_cases s <;>
      norm_num [y_pierce, y_in, y_out, A, C, pcpSlack_apply, Matrix.one_apply, vecMulVec_apply]
  have hpierce_feas : y_pierce ∈ sdpFeasibleSet A C L := by
    rw [mem_sdpFeasibleSet_iff, isSdpProgramFeasible_iff, hpierce_slack,
      isLinearCutFeasible_boxLinearCuts_iff]
    exact ⟨posSemidef_vecMulVec_self ![1, 1],
      fun i ↦ by fin_cases i; norm_num [y_pierce, y_in, y_out]⟩
  have hfh : IsFirstHitVec (pcpSlack A C y_in) (-pcpLinearMap A (y_out - y_in)) (1 / 10) v := by
    rw [isFirstHitVec_iff, ← pcpSlack_ray A C y_in (y_out - y_in) (1 / 10)]
    change frobInner (pcpSlack A C y_pierce) (vecMulVec v v) = 0 ∧
      frobInner (-pcpLinearMap A (y_out - y_in)) (vecMulVec v v) < 0
    rw [hpierce_slack, frobInner_vecMulVec_self, frobInner_vecMulVec_self]
    exact ⟨by norm_num [v, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.vecMulVec_apply],
      by norm_num [v, y_in, y_out, A, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
        pcpLinearMap_apply, Matrix.one_apply]⟩
  have hy_out_sep : y_out ∉ sdpLpOuterSet A C L {v} := by
    simpa using firstHit_not_mem_sdpLpOuterSet_insert_of_lt_one L ∅ hfh (by norm_num)
  have hy_next_feas : y_next ∈ sdpFeasibleSet A C L :=
    sdpFeasibleSet_mem_of_Icc_mul_step hy_in_feas hpierce_feas ⟨by norm_num, by norm_num⟩
  have hy_next_pd : (pcpSlack A C y_next).PosDef :=
    posDef_pcpSlack_of_Ico_mul_step hy_in_pd (hpierce_slack ▸ posSemidef_vecMulVec_self ![1, 1])
      ⟨by norm_num, by norm_num⟩
  have hbZ : ∀ i : Fin 1, ∑ _ : Fin 1, (1 / 2 : ℝ) * sdpCutVec A v i = b i := fun i ↦ by
    fin_cases i; rw [Fin.sum_univ_one, sdpCutVec_apply, frobInner_vecMulVec_self]
    norm_num [A, b, v, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  have hZ_feas : IsDualSdpFeasible A b Z := isDualSdpFeasible_sumOfOuter (fun _ ↦ by norm_num) hbZ
  have hZ_obj : frobInner C Z = b ⬝ᵥ y_pierce := by
    rw [frobInner_sumOfOuter_eq_sum_sdpCutRhs, Fin.sum_univ_one, sdpCutRhs_def,
      frobInner_vecMulVec_self]
    norm_num [C, b, v, y_pierce, y_in, y_out, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  exact ⟨hy_in_feas, hy_in_pd, hy_out_mem, hy_out_opt, hpierce_feas, hfh, hy_out_sep,
    hy_next_feas, hy_next_pd, hZ_feas, hZ_obj, fun y hy ↦ (hZ_feas.dotProduct_le_frobInner
      (isSdpProgramFeasible_iff.mp (mem_sdpFeasibleSet_iff.mp hy)).1).trans_eq hZ_obj⟩

end FinTwoWitness

end Papers.arxiv_2311_09365
