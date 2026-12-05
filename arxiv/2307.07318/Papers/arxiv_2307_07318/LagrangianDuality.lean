module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Huang, Ziyang Meng, Jian Sun, Wei Ren,
   "A Unified Distributed Method for Constrained Networked Optimization via Saddle-Point
   Dynamics", arXiv:2307.07318, https://arxiv.org/abs/2307.07318. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_07318.Defs

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Saddle-Point Lagrangian Duality and Constraint Qualifications for Networked Optimization

Augmented Lagrangian $L_1$ for constrained optimal consensus (`\eqref{2}`, `\eqref{2a}`),
modified Lagrangian $L_2$ for distributed resource allocation (`\eqref{3}`, `\eqref{4}`),
saddle-point primal optimality theorems, Slater interior saddle-point existence theorems, and
tangent-disk sharpness counterexamples (`arXiv:2307.07318`, Section II.A).

## Main declarations

- **Optimal consensus and $L_1$ (`Papers.arxiv_2307_07318`)**: `IsOptimalConsensusSol`,
  `isOptimalConsensusSol_def`, `isOptimalConsensusSol_iff`, `IsOptimalConsensusSol.consensus_eq`,
  `consensusAugLag`, `consensusAugLag_def`, `consensusAugLag_const`,
  `convexOn_consensusAugLag_fst`, `concaveOn_consensusAugLag_snd`,
  `hasFDerivAt_consensusAugLag_fst`, `gradient_consensusAugLag_fst`,
  `hasFDerivAt_consensusAugLag_snd`, `gradient_consensusAugLag_snd`,
  `consensusAugLag_of_kronIdMap_eq_zero`,
  `isOptimalConsensusSol_of_isSaddlePointOn_consensusAugLag`,
  `exists_isSaddlePointOn_consensusAugLag_of_slater`.
- **Resource allocation and $L_2$ (`Papers.arxiv_2307_07318`)**: `IsResourceAllocSol`,
  `isResourceAllocSol_def`, `isResourceAllocSol_iff`,
  `zero_mem_interior_resourceConstraint_of_slater`,
  `resourceModLag`, `resourceModLag_def`, `concaveOn_resourceModLag_snd`,
  `hasFDerivAt_resourceModLag_snd`, `gradient_resourceModLag_snd`, `convexOn_resourceModLag_fst`,
  `hasFDerivAt_resourceModLag_fst`, `gradient_resourceModLag_fst`,
  `isResourceAllocSol_of_isSaddlePointOn_resourceModLag`,
  `exists_isSaddlePointOn_resourceModLag_of_slater`.


## Source correspondence

Anchored to `arXiv:2307.07318`, Section II.A (`Saddle_point_TAC_7r.tex`, lines 295–330) and
Section IV (lines 464–473, 525–535): `\eqref{2}`, `\eqref{2a}` (`IsOptimalConsensusSol`,
`consensusAugLag`); `\eqref{3}`, `\eqref{4}` (`IsResourceAllocSol`, `resourceModLag`).

## Formalization Notes

In `arXiv:2307.07318`, Section II.A (lines 309–330) and Section IV invoke Assumption 1 without a
Slater-type interior qualification when passing from primal solvability of `(2)` and `(3)` to
saddle-point existence for $L_1$ and $L_2$. Without such a qualification, tangent closed disks in
$\mathbb{R}^2$ admit the unique optimal primal solution $0$ while neither $L_1$ nor $L_2$ admits a
saddle point (`erratum2_consensus_no_saddle_without_slater`,
`erratum2_resource_no_saddle_without_slater`); saddle points exist under Slater interior
qualifications (`exists_isSaddlePointOn_consensusAugLag_of_slater`,
`exists_isSaddlePointOn_resourceModLag_of_slater`).
-/

@[expose] public section
noncomputable section

open Filter Set Topology Optimization
open scoped InnerProductSpace Gradient Matrix

namespace Papers.arxiv_2307_07318

section SlaterHelpers
private lemma exists_open_nhds_lift_of_zero_mem_interior {X Y : Type*} [AddCommGroup X]
    [Module ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    {C : Set X} (hC : Convex ℝ C) {J : X → ℝ} (hJ : ConvexOn ℝ C J) (L : X →ₗ[ℝ] Y) (b : Y)
    {xStar : X} (hxStar : xStar ∈ C) (hLxStar : L xStar = b)
    (h0 : (0 : Y) ∈ interior ((fun x ↦ L x - b) '' C)) :
    ∃ (W : Set Y) (B : ℝ), IsOpen W ∧ (0 : Y) ∈ W ∧ ∀ u ∈ W, ∃ x ∈ C, J x ≤ B ∧ L x - b = u := by
  let bY : OrthonormalBasis (Fin (Module.finrank ℝ Y)) ℝ Y := stdOrthonormalBasis ℝ Y
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  have hδ : 0 < ε / 2 := half_pos hε
  have hmem_pm : ∀ (s : ℝ), |s| = ε / 2 → ∀ k, s • bY k ∈ (fun x ↦ L x - b) '' C := fun s hs k ↦
    hball (by rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, hs,
      bY.orthonormal.1 k, mul_one]; exact half_lt_self hε)
  choose xPos hxPos_mem hxPos_eq using fun k ↦ hmem_pm (ε / 2) (abs_of_pos hδ) k
  choose xNeg hxNeg_mem hxNeg_eq using fun k ↦ hmem_pm (-(ε / 2)) (by rw [abs_neg, abs_of_pos hδ]) k
  set B : ℝ := max (|J xStar|) (∑ k, (|J (xPos k)| + |J (xNeg k)|))
  refine ⟨{u : Y | ∑ k, |⟪bY k, u⟫_ℝ| < ε / 2}, B, isOpen_lt (by fun_prop) continuous_const,
    by simp [hδ], fun u hu ↦ ?_⟩
  let αP := fun k ↦ max (⟪bY k, u⟫_ℝ / (ε / 2)) 0
  let αN := fun k ↦ max (-⟪bY k, u⟫_ℝ / (ε / 2)) 0
  have hα_id : ∀ k, αP k + αN k = |⟪bY k, u⟫_ℝ| / (ε / 2) ∧
      (αP k - αN k) * (ε / 2) = ⟪bY k, u⟫_ℝ := fun k ↦ by
    rcases le_total 0 ⟪bY k, u⟫_ℝ with hnn | hnp
    · have h1 : 0 ≤ ⟪bY k, u⟫_ℝ / (ε / 2) := div_nonneg hnn hδ.le
      have h2 : -⟪bY k, u⟫_ℝ / (ε / 2) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
      simp [αP, αN, max_eq_left h1, max_eq_right h2, abs_of_nonneg hnn, div_mul_cancel₀ _ hδ.ne']
    · have h1 : ⟪bY k, u⟫_ℝ / (ε / 2) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hnp hδ.le
      have h2 : 0 ≤ -⟪bY k, u⟫_ℝ / (ε / 2) := div_nonneg (by linarith) hδ.le
      simp [αP, αN, max_eq_right h1, max_eq_left h2, abs_of_nonpos hnp, div_mul_cancel₀ _ hδ.ne']
  let sTot : ℝ := (∑ k, αP k) + (∑ k, αN k)
  have hsTot_lt : sTot < 1 := by
    have heq : sTot = (∑ k, |⟪bY k, u⟫_ℝ|) / (ε / 2) := by
      dsimp only [sTot]; rw [Finset.sum_div, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ (hα_id k).1
    rwa [heq, div_lt_one hδ]
  let wts : Option (Fin (Module.finrank ℝ Y) ⊕ Fin (Module.finrank ℝ Y)) → ℝ
    | none => 1 - sTot | some (Sum.inl k) => αP k | some (Sum.inr k) => αN k
  let pts : Option (Fin (Module.finrank ℝ Y) ⊕ Fin (Module.finrank ℝ Y)) → X
    | none => xStar | some (Sum.inl k) => xPos k | some (Sum.inr k) => xNeg k
  have hwts_nn : ∀ idx ∈ Finset.univ, 0 ≤ wts idx := by
    rintro (_ | (k | k)) _ <;> simp [wts, αP, αN, hsTot_lt.le]
  have hwts_sum : ∑ idx, wts idx = 1 := by
    simp only [Fintype.sum_option, Fintype.sum_sum_type, wts, sTot]; ring
  have hpts_mem : ∀ idx ∈ Finset.univ, pts idx ∈ C := by
    rintro (_ | (k | k)) _; exacts [hxStar, hxPos_mem k, hxNeg_mem k]
  have hpts_B : ∀ idx, J (pts idx) ≤ B := by
    rintro (_ | (k | k))
    · exact (le_abs_self _).trans (le_max_left _ _)
    · exact (le_abs_self _).trans (((le_add_of_nonneg_right (abs_nonneg _)).trans
        (Finset.single_le_sum (f := fun j ↦ |J (xPos j)| + |J (xNeg j)|)
          (fun _ _ ↦ by positivity) (Finset.mem_univ k))).trans (le_max_right _ _))
    · exact (le_abs_self _).trans (((le_add_of_nonneg_left (abs_nonneg _)).trans
        (Finset.single_le_sum (f := fun j ↦ |J (xPos j)| + |J (xNeg j)|)
          (fun _ _ ↦ by positivity) (Finset.mem_univ k))).trans (le_max_right _ _))
  refine ⟨∑ idx, wts idx • pts idx, hC.sum_mem hwts_nn hwts_sum hpts_mem,
    (hJ.map_sum_le hwts_nn hwts_sum hpts_mem).trans
      ((Finset.sum_le_sum fun idx hidx ↦ mul_le_mul_of_nonneg_left (hpts_B idx)
        (hwts_nn idx hidx)).trans_eq (by rw [← Finset.sum_mul, hwts_sum, one_mul])), ?_⟩
  calc L (∑ idx, wts idx • pts idx) - b
      = ∑ idx, wts idx • (L (pts idx) - b) := by
        rw [map_sum]; simp [map_smul, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hwts_sum]
    _ = ∑ k, ((αP k - αN k) * (ε / 2)) • bY k := by
        simp only [Fintype.sum_option, Fintype.sum_sum_type, wts, pts, hLxStar, sub_self, smul_zero,
          zero_add, hxPos_eq, hxNeg_eq, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [smul_smul, smul_smul, ← add_smul]; congr 1; ring
    _ = ∑ k, ⟪bY k, u⟫_ℝ • bY k := Finset.sum_congr rfl fun k _ ↦ by rw [(hα_id k).2]
    _ = u := bY.sum_repr' u
private lemma exists_dual_multiplier_of_zero_mem_interior {X Y : Type*} [AddCommGroup X]
    [Module ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    {C : Set X} (hC : Convex ℝ C) {J : X → ℝ} (hJ : ConvexOn ℝ C J) (L : X →ₗ[ℝ] Y) (b : Y)
    {xStar : X} (hxStar : xStar ∈ C) (hLxStar : L xStar = b)
    (hopt : ∀ x ∈ C, L x = b → J xStar ≤ J x) (h0 : (0 : Y) ∈ interior ((fun x ↦ L x - b) '' C)) :
    ∃ yStar : Y, ∀ x ∈ C, J xStar ≤ J x + ⟪yStar, L x - b⟫_ℝ := by
  obtain ⟨W, B, hW_open, h0_W, hW_lift⟩ :=
    exists_open_nhds_lift_of_zero_mem_interior hC hJ L b hxStar hLxStar h0
  set A : Set (ℝ × Y) := {p | ∃ x ∈ C, J x - J xStar < p.1 ∧ L x - b = p.2}
  have hA_conv : Convex ℝ A := by
    intro p₁ ⟨x₁, hx₁, hr₁, hu₁⟩ p₂ ⟨x₂, hx₂, hr₂, hu₂⟩ a₁ a₂ ha₁ ha₂ ha12
    refine ⟨a₁ • x₁ + a₂ • x₂, hC hx₁ hx₂ ha₁ ha₂ ha12, ?_, ?_⟩
    · have hJ_le := hJ.2 hx₁ hx₂ ha₁ ha₂ ha12; simp only [smul_eq_mul] at hJ_le
      have hlt : a₁ * (J x₁ - J xStar) + a₂ * (J x₂ - J xStar) < a₁ * p₁.1 + a₂ * p₂.1 := by
        rcases eq_or_lt_of_le ha₁ with rfl | _
        · simp only [zero_add] at ha12; subst ha12; simp [hr₂]
        · nlinarith
      dsimp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      linarith [show a₁ * J xStar + a₂ * J xStar = J xStar by linear_combination J xStar * ha12]
    · change L (a₁ • x₁ + a₂ • x₂) - b = a₁ • p₁.2 + a₂ • p₂.2
      rw [map_add, map_smul, map_smul, ← hu₁, ← hu₂, smul_sub, smul_sub]
      nth_rw 1 [← one_smul ℝ b, ← ha12, add_smul]; abel
  have h0_notMem : ((0 : ℝ), (0 : Y)) ∉ interior A := fun hmem ↦ by
    obtain ⟨x, hx, hlt, hLx⟩ := interior_subset hmem; linarith [hopt x hx (sub_eq_zero.mp hLx)]
  have hO_sub : Set.Ioi (B - J xStar) ×ˢ W ⊆ A := fun ⟨_, u⟩ ⟨hr, hu⟩ ↦ by
    obtain ⟨x, hxC, hxB, hxL⟩ := hW_lift u hu
    exact ⟨x, hxC, (sub_le_sub_right hxB _).trans_lt hr, hxL⟩
  have hA_int : (interior A).Nonempty := ⟨(B - J xStar + 1, 0), mem_interior.mpr
    ⟨_, hO_sub, isOpen_Ioi.prod hW_open, ⟨by dsimp [Set.Ioi]; linarith, h0_W⟩⟩⟩
  obtain ⟨φ, hφ_ne, hφ_le⟩ :=
    geometric_hahn_banach_of_nonempty_interior_point hA_conv h0_notMem hA_int
  let ψ : StrongDual ℝ (ℝ × Y) := -φ
  have hψ_nn : ∀ p ∈ A, 0 ≤ ψ p := fun p hp ↦ by
    have h0' : φ p ≤ φ 0 := hφ_le p hp; rw [map_zero] at h0'; simpa [ψ] using h0'
  set α : ℝ := ψ (1, 0)
  set w : Y := (InnerProductSpace.toDual ℝ Y).symm (ψ.comp (ContinuousLinearMap.inr ℝ ℝ Y))
  have hψ_eval : ∀ (r : ℝ) (u : Y), ψ (r, u) = α * r + ⟪w, u⟫_ℝ := fun r u ↦ by
    have hsplit : (r, u) = r • ((1 : ℝ), (0 : Y)) + (0, u) := by ext <;> simp
    have hw_apply : ψ (0, u) = ⟪w, u⟫_ℝ := by
      change (ψ.comp (ContinuousLinearMap.inr ℝ ℝ Y)) u = ⟪w, u⟫_ℝ
      rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ) (E := Y)]; simp [w]
    rw [hsplit, map_add, map_smul, smul_eq_mul, mul_comm r α, hw_apply]
  have hα_nn : 0 ≤ α := by
    simpa [hψ_eval] using hψ_nn (1, 0) ⟨xStar, hxStar, by simp, by simp [hLxStar]⟩
  have hα_pos : 0 < α := lt_of_le_of_ne hα_nn fun hα0 ↦ hφ_ne <| by
    have hα_zero : α = 0 := hα0.symm
    have hw_zero : w = 0 := by
      by_contra hw_ne
      obtain ⟨rW, hrW_pos, hrW_sub⟩ := Metric.isOpen_iff.mp hW_open 0 h0_W
      set t : ℝ := rW / (2 * ‖w‖)
      have ht_pos : 0 < t := div_pos hrW_pos (mul_pos zero_lt_two (norm_pos_iff.mpr hw_ne))
      have hu_mem : -(t • w) ∈ W := hrW_sub <| by
        rw [Metric.mem_ball, dist_zero_right, norm_neg, norm_smul, Real.norm_eq_abs,
          abs_of_pos ht_pos]
        have hhalf : t * ‖w‖ = rW / 2 := by dsimp [t]; field_simp [norm_ne_zero_iff.mpr hw_ne]
        linarith
      have hge := hψ_nn _ (show (B - J xStar + 1, -(t • w)) ∈ A from
        hO_sub ⟨by dsimp [Set.Ioi]; linarith, hu_mem⟩)
      rw [hψ_eval, hα_zero, zero_mul, zero_add, inner_neg_right, inner_smul_right,
        real_inner_self_eq_norm_sq] at hge
      linarith [mul_pos ht_pos (sq_pos_of_pos (norm_pos_iff.mpr hw_ne))]
    exact ContinuousLinearMap.ext fun ⟨r, u⟩ ↦ by
      have hψ0 : ψ (r, u) = 0 := by simp [hψ_eval, hα_zero, hw_zero]
      simpa [ψ] using hψ0
  refine ⟨α⁻¹ • w, fun x hx ↦ ?_⟩
  by_contra hlt; push Not at hlt; set gap : ℝ := J xStar - (J x + ⟪α⁻¹ • w, L x - b⟫_ℝ)
  have hge := hψ_nn _ (show (J x - J xStar + gap / 2, L x - b) ∈ A from ⟨x, hx, by linarith, rfl⟩)
  rw [hψ_eval] at hge
  have hmul : α * (J x - J xStar + gap / 2) + ⟪w, L x - b⟫_ℝ = -(α * gap / 2) := by
    simp only [gap, real_inner_smul_left]; field_simp [hα_pos.ne']; ring
  linarith [mul_pos hα_pos (sub_pos.mpr hlt)]
end SlaterHelpers

section ConsensusLagExplicit
variable {N m : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
/-- Primal optimality predicate for distributed constrained optimal consensus. -/
def IsOptimalConsensusSol (Ω : ∀ _ : Fin N, Set (EuclideanSpace ℝ (Fin m)))
    (f : ∀ _ : Fin N, EuclideanSpace ℝ (Fin m) → ℝ) (xStar : ConsensusSpace N m) : Prop :=
  xStar ∈ piSetLp _ Ω ∧ Matrix.kronIdMap (G.lapMatrix ℝ) xStar = 0 ∧
    ∀ x ∈ piSetLp _ Ω, Matrix.kronIdMap (G.lapMatrix ℝ) x = 0 →
      consensusObj f xStar ≤ consensusObj f x
theorem isOptimalConsensusSol_def (Ω : ∀ _ : Fin N, Set (EuclideanSpace ℝ (Fin m)))
    (f : ∀ _ : Fin N, EuclideanSpace ℝ (Fin m) → ℝ) (xStar : ConsensusSpace N m) :
    IsOptimalConsensusSol G Ω f xStar ↔ xStar ∈ piSetLp _ Ω ∧
      Matrix.kronIdMap (G.lapMatrix ℝ) xStar = 0 ∧ ∀ x ∈ piSetLp _ Ω,
        Matrix.kronIdMap (G.lapMatrix ℝ) x = 0 → consensusObj f xStar ≤ consensusObj f x := Iff.rfl
/-- Augmented Lagrangian $L_1(x, v)$ for constrained optimal consensus. -/
def consensusAugLag (f : ∀ _ : Fin N, EuclideanSpace ℝ (Fin m) → ℝ)
    (x v : ConsensusSpace N m) : ℝ :=
  consensusObj f x + ⟪v, Matrix.kronIdMap (G.lapMatrix ℝ) x⟫_ℝ +
    (1 / 2 : ℝ) * ⟪x, Matrix.kronIdMap (G.lapMatrix ℝ) x⟫_ℝ
theorem consensusAugLag_def (f : ∀ _ : Fin N, EuclideanSpace ℝ (Fin m) → ℝ)
    (x v : ConsensusSpace N m) :
    consensusAugLag G f x v = consensusObj f x + ⟪v, Matrix.kronIdMap (G.lapMatrix ℝ) x⟫_ℝ +
      (1 / 2 : ℝ) * ⟪x, Matrix.kronIdMap (G.lapMatrix ℝ) x⟫_ℝ := rfl
theorem consensusAugLag_const (f : ∀ _ : Fin N, EuclideanSpace ℝ (Fin m) → ℝ)
    (c : EuclideanSpace ℝ (Fin m)) (v : ConsensusSpace N m) :
    consensusAugLag G f (WithLp.toLp 2 (fun _ : Fin N ↦ c)) v = ∑ i : Fin N, f i c := by
  rw [consensusAugLag_def]; simp
/-- Primal convexity of `x ↦ consensusAugLag G f x v` on `piSetLp _ Ω`. -/
theorem convexOn_consensusAugLag_fst {Ω : ∀ _ : Fin N, Set (EuclideanSpace ℝ (Fin m))}
    {f : ∀ _ : Fin N, EuclideanSpace ℝ (Fin m) → ℝ}
    (hΩ : ∀ i, Convex ℝ (Ω i)) (hf : ∀ i, ConvexOn ℝ (Ω i) (f i)) (v : ConsensusSpace N m) :
    ConvexOn ℝ (piSetLp _ Ω) (fun x ↦ consensusAugLag G f x v) :=
  ((convexOn_consensusObj hΩ hf).add
    (((innerSL ℝ v).toLinearMap.comp (Matrix.kronIdMap (G.lapMatrix ℝ))).convexOn
      (convex_piSetLp hΩ))).add
    (convexOn_half_inner_symm_nonneg (convex_piSetLp hΩ)
      (kronIdMap_lapMatrix_selfAdjoint G) (inner_kronIdMap_lapMatrix_nonneg G))
/-- Dual concavity of `v ↦ consensusAugLag G f x v` on `Set.univ`. -/
theorem concaveOn_consensusAugLag_snd (f : ∀ _ : Fin N, EuclideanSpace ℝ (Fin m) → ℝ)
    (x : ConsensusSpace N m) : ConcaveOn ℝ Set.univ (fun v ↦ consensusAugLag G f x v) := by
  have hlin : ConcaveOn ℝ Set.univ (fun v ↦ ⟪v, Matrix.kronIdMap (G.lapMatrix ℝ) x⟫_ℝ) := by
    have heq : (fun v ↦ ⟪v, Matrix.kronIdMap (G.lapMatrix ℝ) x⟫_ℝ) =
        (innerSL ℝ (Matrix.kronIdMap (G.lapMatrix ℝ) x)).toLinearMap := by
      ext v; simp [real_inner_comm]
    rw [heq]; exact LinearMap.concaveOn _ convex_univ
  exact ((concaveOn_const (consensusObj f x) convex_univ).add hlin).add
    (concaveOn_const _ convex_univ)
/-- Primal partial Fréchet derivative of `consensusAugLag G f` at `x`. -/
theorem hasFDerivAt_consensusAugLag_fst {f : ∀ _ : Fin N, EuclideanSpace ℝ (Fin m) → ℝ}
    {x : ConsensusSpace N m} (hf : ∀ i, DifferentiableAt ℝ (f i) (x i)) (v : ConsensusSpace N m) :
    HasFDerivAt (fun x' ↦ consensusAugLag G f x' v)
      (innerSL ℝ (WithLp.toLp 2 (fun i ↦ gradient (f i) (x i)) +
        Matrix.kronIdMap (G.lapMatrix ℝ) (x + v))) x :=
  (((hasFDerivAt_consensusObj hf).add (hasFDerivAt_bilinear_kronIdMap_lapMatrix_fst G x v)).add
    (hasFDerivAt_inner_kronIdMap_lapMatrix G x)).congr_fderiv
      (by ext dx; simp only [add_apply, innerSL_apply_apply, map_add]; ring)
/-- Primal partial gradient `∇_x L_1(x, v) = ∇ f(x) + (L ⊗ I_m)(x + v)`. -/
theorem gradient_consensusAugLag_fst {f : ∀ _ : Fin N, EuclideanSpace ℝ (Fin m) → ℝ}
    {x : ConsensusSpace N m} (hf : ∀ i, DifferentiableAt ℝ (f i) (x i)) (v : ConsensusSpace N m) :
    gradient (fun x' ↦ consensusAugLag G f x' v) x =
      WithLp.toLp 2 (fun i ↦ gradient (f i) (x i)) +
        Matrix.kronIdMap (G.lapMatrix ℝ) (x + v) :=
  (Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mpr
    (hasFDerivAt_consensusAugLag_fst G hf v)).gradient
/-- Dual partial Fréchet derivative of `consensusAugLag G f` at `v`. -/
theorem hasFDerivAt_consensusAugLag_snd (f : ∀ _ : Fin N, EuclideanSpace ℝ (Fin m) → ℝ)
    (x v : ConsensusSpace N m) :
    HasFDerivAt (fun v' ↦ consensusAugLag G f x v')
      (innerSL ℝ (Matrix.kronIdMap (G.lapMatrix ℝ) x)) v :=
  (((hasFDerivAt_const (consensusObj f x) v).add
    (hasFDerivAt_bilinear_kronIdMap_lapMatrix_snd G x v)).add
    (hasFDerivAt_const ((1 / 2 : ℝ) * ⟪x, Matrix.kronIdMap (G.lapMatrix ℝ) x⟫_ℝ) v)).congr_fderiv
      (by rw [zero_add, add_zero])
/-- Dual partial gradient `∇_v L_1(x, v) = (L ⊗ I_m) x`. -/
@[simp] theorem gradient_consensusAugLag_snd (f : ∀ _ : Fin N, EuclideanSpace ℝ (Fin m) → ℝ)
    (x v : ConsensusSpace N m) :
    gradient (fun v' ↦ consensusAugLag G f x v') v = Matrix.kronIdMap (G.lapMatrix ℝ) x :=
  (Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mpr
    (hasFDerivAt_consensusAugLag_snd G f x v)).gradient
end ConsensusLagExplicit
section ConsensusLagFeas
variable {N m : ℕ} {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]
  {f : ∀ _ : Fin N, EuclideanSpace ℝ (Fin m) → ℝ}
@[simp, grind =] theorem consensusAugLag_of_kronIdMap_eq_zero {x : ConsensusSpace N m}
    (hx : Matrix.kronIdMap (G.lapMatrix ℝ) x = 0) (v : ConsensusSpace N m) :
    consensusAugLag G f x v = consensusObj f x := by simp [consensusAugLag_def, hx]
end ConsensusLagFeas
private lemma exists_range_multiplier_of_slater {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {C : Set H} (hC : Convex ℝ C) {J : H → ℝ}
    (hJ : ConvexOn ℝ C J) (T : H →ₗ[ℝ] H) {xStar : H} (hxStar : xStar ∈ C) (hTxStar : T xStar = 0)
    (hopt : ∀ x ∈ C, T x = 0 → J xStar ≤ J x) (hslater : ∃ xBar ∈ interior C, T xBar = 0) :
    ∃ vStar : H, ∀ x ∈ C, J xStar ≤ J x + ⟪vStar, T x⟫_ℝ := by
  let L : H →ₗ[ℝ] LinearMap.range T := T.rangeRestrict
  let L_clm := L.toContinuousLinearMap; obtain ⟨xBar, hxBar_int, hxBar_ker⟩ := hslater
  have hopen : IsOpen (L_clm '' interior C) :=
    (L_clm.isOpenMap T.surjective_rangeRestrict) _ isOpen_interior
  have hsub : L_clm '' interior C ⊆ (fun x ↦ L x - 0) '' C := by
    rintro _ ⟨x, hx, rfl⟩; exact ⟨x, interior_subset hx, by simp [L_clm]⟩
  have h0_int : (0 : LinearMap.range T) ∈ interior ((fun x ↦ L x - 0) '' C) :=
    mem_interior.mpr ⟨_, hsub, hopen, ⟨xBar, hxBar_int, Subtype.ext hxBar_ker⟩⟩
  obtain ⟨wStar, hwStar⟩ := exists_dual_multiplier_of_zero_mem_interior hC hJ L 0 hxStar
    (Subtype.ext hTxStar) (fun x hx hLx ↦ hopt x hx (congrArg Subtype.val hLx)) h0_int
  refine ⟨(wStar : H), fun x hx ↦ ?_⟩
  have hlag := hwStar x hx; simp only [sub_zero] at hlag; exact hlag
section ConsensusLagImplicit
variable {N m : ℕ} {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]
  {Ω : ∀ _ : Fin N, Set (EuclideanSpace ℝ (Fin m))}
  {f : ∀ _ : Fin N, EuclideanSpace ℝ (Fin m) → ℝ}
@[simp, grind =] theorem isOptimalConsensusSol_iff {xStar : ConsensusSpace N m} :
    IsOptimalConsensusSol G Ω f xStar ↔ xStar ∈ piSetLp _ Ω ∧
      Matrix.kronIdMap (G.lapMatrix ℝ) xStar = 0 ∧ ∀ x ∈ piSetLp _ Ω,
        Matrix.kronIdMap (G.lapMatrix ℝ) x = 0 → consensusObj f xStar ≤ consensusObj f x := Iff.rfl
/-- On a connected graph `G`, any optimal consensus solution satisfies `xStar i = xStar j`. -/
theorem IsOptimalConsensusSol.consensus_eq {xStar : ConsensusSpace N m}
    (hsol : IsOptimalConsensusSol G Ω f xStar) (hG : G.Connected) (i j : Fin N) :
    xStar i = xStar j := (kronIdMap_lapMatrix_eq_zero_iff hG).mp hsol.2.1 i j
/-- Saddle-to-primal optimality for $L_1$: any saddle point `(xStar, vStar)` of
`consensusAugLag G f` on `piSetLp _ Ω × Set.univ` with `xStar ∈ piSetLp _ Ω` solves the optimal
consensus problem and satisfies `consensusAugLag G f xStar v = consensusObj f xStar` for all `v`. -/
theorem isOptimalConsensusSol_of_isSaddlePointOn_consensusAugLag {xStar vStar : ConsensusSpace N m}
    (hxStar : xStar ∈ piSetLp _ Ω)
    (hsaddle : IsSaddlePointOn (piSetLp _ Ω) Set.univ (consensusAugLag G f) xStar vStar) :
    IsOptimalConsensusSol G Ω f xStar ∧
      consensusAugLag G f xStar vStar = consensusObj f xStar ∧
      ∀ v, consensusAugLag G f xStar v = consensusObj f xStar := by
  set u := Matrix.kronIdMap (G.lapMatrix ℝ) xStar
  have hu_zero : u = 0 := by
    have hle := hsaddle xStar hxStar (vStar + u) (Set.mem_univ _)
    simp only [consensusAugLag_def] at hle; rw [inner_add_left] at hle
    exact inner_self_eq_zero.mp (le_antisymm (by linarith) real_inner_self_nonneg)
  have hval := consensusAugLag_of_kronIdMap_eq_zero (f := f) hu_zero
  refine ⟨⟨hxStar, hu_zero, fun x hx hx0 ↦ ?_⟩, hval vStar, hval⟩
  have hle := hsaddle x hx vStar (Set.mem_univ _)
  rwa [hval vStar, consensusAugLag_of_kronIdMap_eq_zero hx0] at hle
/-- Slater interior consensus qualification implies saddle-point existence for $L_1$. -/
theorem exists_isSaddlePointOn_consensusAugLag_of_slater (hΩ : ∀ i, Convex ℝ (Ω i))
    (hf : ∀ i, ConvexOn ℝ (Ω i) (f i)) {xStar : ConsensusSpace N m}
    (hopt : IsOptimalConsensusSol G Ω f xStar)
    (hslater : ∃ xBar ∈ interior (piSetLp _ Ω), Matrix.kronIdMap (G.lapMatrix ℝ) xBar = 0) :
    ∃ vStar, IsSaddlePointOn (piSetLp _ Ω) Set.univ (consensusAugLag G f) xStar vStar := by
  obtain ⟨vStar, hvStar⟩ := exists_range_multiplier_of_slater (convex_piSetLp hΩ)
    (convexOn_consensusObj hΩ hf) (Matrix.kronIdMap (G.lapMatrix ℝ)) hopt.1 hopt.2.1 hopt.2.2
    hslater
  refine ⟨vStar, fun x hx _ _ ↦ ?_⟩
  rw [consensusAugLag_of_kronIdMap_eq_zero hopt.2.1, consensusAugLag_def]
  linarith [hvStar x hx, inner_kronIdMap_lapMatrix_nonneg G x]
end ConsensusLagImplicit

section ResourceSol
variable {N m : ℕ} {q : Fin N → ℕ}
/-- Primal optimality predicate for distributed resource allocation. -/
def IsResourceAllocSol (Ω : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (q i))))
    (h : ∀ i : Fin N, EuclideanSpace ℝ (Fin (q i)) → ℝ)
    (W : ∀ i : Fin N, Matrix (Fin m) (Fin (q i)) ℝ) (d : ConsensusSpace N m)
    (yStar : ResourceSpace q) : Prop :=
  yStar ∈ piSetLp _ Ω ∧ (∑ i : Fin N, Matrix.toEuclideanLin (W i) (yStar i) = ∑ i : Fin N, d i) ∧
    ∀ y ∈ piSetLp _ Ω, (∑ i : Fin N, Matrix.toEuclideanLin (W i) (y i) = ∑ i : Fin N, d i) →
      resourceObj h yStar ≤ resourceObj h y
theorem isResourceAllocSol_def (Ω : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (q i))))
    (h : ∀ i : Fin N, EuclideanSpace ℝ (Fin (q i)) → ℝ)
    (W : ∀ i : Fin N, Matrix (Fin m) (Fin (q i)) ℝ) (d : ConsensusSpace N m)
    (yStar : ResourceSpace q) :
    IsResourceAllocSol Ω h W d yStar ↔ yStar ∈ piSetLp _ Ω ∧
      (∑ i : Fin N, Matrix.toEuclideanLin (W i) (yStar i) = ∑ i : Fin N, d i) ∧
      ∀ y ∈ piSetLp _ Ω, (∑ i : Fin N, Matrix.toEuclideanLin (W i) (y i) = ∑ i : Fin N, d i) →
        resourceObj h yStar ≤ resourceObj h y := Iff.rfl
@[simp, grind =] theorem isResourceAllocSol_iff
    {Ω : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (q i)))}
    {h : ∀ i : Fin N, EuclideanSpace ℝ (Fin (q i)) → ℝ}
    {W : ∀ i : Fin N, Matrix (Fin m) (Fin (q i)) ℝ} {d : ConsensusSpace N m}
    {yStar : ResourceSpace q} :
    IsResourceAllocSol Ω h W d yStar ↔ yStar ∈ piSetLp _ Ω ∧
      (∑ i : Fin N, Matrix.toEuclideanLin (W i) (yStar i) = ∑ i : Fin N, d i) ∧
      ∀ y ∈ piSetLp _ Ω, (∑ i : Fin N, Matrix.toEuclideanLin (W i) (y i) = ∑ i : Fin N, d i) →
        resourceObj h yStar ≤ resourceObj h y := Iff.rfl
/-- Interior feasible witness plus surjectivity of `y ↦ ∑ i, W_i y_i` implies
`0 ∈ interior ((fun y ↦ ∑ i, (W_i y_i - d_i)) '' piSetLp _ Ω)`. -/
theorem zero_mem_interior_resourceConstraint_of_slater
    {Ω : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (q i)))}
    {W : ∀ i : Fin N, Matrix (Fin m) (Fin (q i)) ℝ} {d : ConsensusSpace N m}
    (hslater : ∃ yBar ∈ interior (piSetLp _ Ω),
      ∑ i : Fin N, Matrix.toEuclideanLin (W i) (yBar i) = ∑ i : Fin N, d i)
    (hsurj : Function.Surjective
      (fun y : ResourceSpace q ↦ ∑ i : Fin N, Matrix.toEuclideanLin (W i) (y i))) :
    (0 : EuclideanSpace ℝ (Fin m)) ∈ interior
      ((fun y : ResourceSpace q ↦
        ∑ i : Fin N, (Matrix.toEuclideanLin (W i) (y i) - d i)) '' piSetLp _ Ω) := by
  let L_clm := (∑ i : Fin N, (Matrix.toEuclideanLin (W i)).comp
    (PiLp.projₗ 2 _ i)).toContinuousLinearMap
  have hL_apply : ∀ y : ResourceSpace q, L_clm y = ∑ i : Fin N, Matrix.toEuclideanLin (W i) (y i) :=
    fun y ↦ by simp [L_clm]
  have hL_surj : Function.Surjective L_clm := fun v ↦ by
    obtain ⟨y, hy⟩ := hsurj v; exact ⟨y, (hL_apply y).trans hy⟩
  set b := ∑ i : Fin N, d i; obtain ⟨yBar, hyBar_int, hyBar_eq⟩ := hslater
  let shift := Homeomorph.subRight b
  have himg : (fun y ↦ L_clm y - b) '' interior (piSetLp _ Ω) =
      shift '' (L_clm '' interior (piSetLp _ Ω)) := (Set.image_image shift L_clm _).symm
  have hopen : IsOpen ((fun y ↦ L_clm y - b) '' interior (piSetLp _ Ω)) := by
    rw [himg]; exact shift.isOpenMap _ ((L_clm.isOpenMap hL_surj) _ isOpen_interior)
  have hsub : (fun y ↦ L_clm y - b) '' interior (piSetLp _ Ω) ⊆
      (fun y ↦ ∑ i : Fin N, (Matrix.toEuclideanLin (W i) (y i) - d i)) '' piSetLp _ Ω := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y, interior_subset hy, by dsimp only; rw [Finset.sum_sub_distrib, ← hL_apply]⟩
  exact mem_interior.mpr ⟨_, hsub, hopen,
    ⟨yBar, hyBar_int, by dsimp only; rw [hL_apply, hyBar_eq, sub_self]⟩⟩
end ResourceSol
section ResourceLagExplicitHWD
variable {N m : ℕ} {q : Fin N → ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
  (h : ∀ i : Fin N, EuclideanSpace ℝ (Fin (q i)) → ℝ)
  (W : ∀ i : Fin N, Matrix (Fin m) (Fin (q i)) ℝ) (d : ConsensusSpace N m)
/-- Modified Lagrangian $L_2(y, z, \lambda)$ for distributed resource allocation. -/
def resourceModLag (yz : WithLp 2 (ResourceSpace q × ConsensusSpace N m))
    (lam : ConsensusSpace N m) : ℝ :=
  resourceObj h yz.fst +
    ⟪lam, blockDiagVec W yz.fst - d - Matrix.kronIdMap (G.lapMatrix ℝ) yz.snd⟫_ℝ -
    (1 / 2 : ℝ) * ⟪lam, Matrix.kronIdMap (G.lapMatrix ℝ) lam⟫_ℝ
theorem resourceModLag_def (yz : WithLp 2 (ResourceSpace q × ConsensusSpace N m))
    (lam : ConsensusSpace N m) :
    resourceModLag G h W d yz lam = resourceObj h yz.fst +
      ⟪lam, blockDiagVec W yz.fst - d - Matrix.kronIdMap (G.lapMatrix ℝ) yz.snd⟫_ℝ -
      (1 / 2 : ℝ) * ⟪lam, Matrix.kronIdMap (G.lapMatrix ℝ) lam⟫_ℝ := rfl
/-- Dual concavity of `lam ↦ resourceModLag G h W d yz lam` on `Set.univ`. -/
theorem concaveOn_resourceModLag_snd (yz : WithLp 2 (ResourceSpace q × ConsensusSpace N m)) :
    ConcaveOn ℝ Set.univ (fun lam ↦ resourceModLag G h W d yz lam) := by
  set r : ConsensusSpace N m := blockDiagVec W yz.fst - d - Matrix.kronIdMap (G.lapMatrix ℝ) yz.snd
  have hlin : ConcaveOn ℝ (Set.univ : Set (ConsensusSpace N m)) (fun lam ↦ ⟪lam, r⟫_ℝ) := by
    have heq : (fun lam ↦ ⟪lam, r⟫_ℝ) = (innerSL ℝ r).toLinearMap := by
      ext lam; simp [real_inner_comm]
    rw [heq]; exact LinearMap.concaveOn _ convex_univ
  have hquad := (convexOn_half_inner_symm_nonneg
    (convex_univ : Convex ℝ (Set.univ : Set (ConsensusSpace N m)))
    (kronIdMap_lapMatrix_selfAdjoint (m := m) G)
    (inner_kronIdMap_lapMatrix_nonneg (m := m) G)).neg
  have heq : (fun lam ↦ resourceModLag G h W d yz lam) =
      fun lam ↦ (resourceObj h yz.fst + ⟪lam, r⟫_ℝ) +
        -((1 / 2 : ℝ) * ⟪lam, Matrix.kronIdMap (G.lapMatrix ℝ) lam⟫_ℝ) := by
    ext lam; simp [resourceModLag_def, r, sub_eq_add_neg]
  rw [heq]; exact ((concaveOn_const (resourceObj h yz.fst) convex_univ).add hlin).add hquad
/-- Dual partial Fréchet derivative of `resourceModLag G h W d` at `lam`. -/
theorem hasFDerivAt_resourceModLag_snd (yz : WithLp 2 (ResourceSpace q × ConsensusSpace N m))
    (lam : ConsensusSpace N m) :
    HasFDerivAt (fun lam' ↦ resourceModLag G h W d yz lam')
      (innerSL ℝ (blockDiagVec W yz.fst - d -
        Matrix.kronIdMap (G.lapMatrix ℝ) (yz.snd + lam))) lam := by
  set r := blockDiagVec W yz.fst - d - Matrix.kronIdMap (G.lapMatrix ℝ) yz.snd
  have hlin : HasFDerivAt (fun lam' ↦ ⟪lam', r⟫_ℝ) (innerSL ℝ r) lam := by
    have heq : (fun lam' ↦ ⟪lam', r⟫_ℝ) = innerSL ℝ r := by ext lam'; simp [real_inner_comm]
    rw [heq]; exact (innerSL ℝ r).hasFDerivAt
  exact (((hasFDerivAt_const (resourceObj h yz.fst) lam).add hlin).sub
    (hasFDerivAt_inner_kronIdMap_lapMatrix G lam)).congr_fderiv (by
      ext dlam; simp only [r, sub_apply, add_apply, zero_apply, innerSL_apply_apply, map_add,
        inner_sub_left, inner_add_left]; ring)
/-- Dual partial gradient `∇_λ L_2 = W y - d - (L ⊗ I_m)(z + λ)`. -/
@[simp] theorem gradient_resourceModLag_snd (yz : WithLp 2 (ResourceSpace q × ConsensusSpace N m))
    (lam : ConsensusSpace N m) :
    gradient (fun lam' ↦ resourceModLag G h W d yz lam') lam =
      blockDiagVec W yz.fst - d - Matrix.kronIdMap (G.lapMatrix ℝ) (yz.snd + lam) :=
  (Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mpr
    (hasFDerivAt_resourceModLag_snd G h W d yz lam)).gradient
end ResourceLagExplicitHWD
section ResourceLagExplicitG
variable {N m : ℕ} {q : Fin N → ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
/-- Primal convexity of `yz ↦ resourceModLag G h W d yz lam` on
`prodSetLp (piSetLp _ Ω) Set.univ`. -/
theorem convexOn_resourceModLag_fst {Ω : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (q i)))}
    {h : ∀ i : Fin N, EuclideanSpace ℝ (Fin (q i)) → ℝ}
    (hΩ : ∀ i, Convex ℝ (Ω i)) (hh : ∀ i, ConvexOn ℝ (Ω i) (h i))
    (W : ∀ i : Fin N, Matrix (Fin m) (Fin (q i)) ℝ) (d lam : ConsensusSpace N m) :
    ConvexOn ℝ (prodSetLp (piSetLp _ Ω) Set.univ) (fun yz ↦ resourceModLag G h W d yz lam) := by
  have hS : Convex ℝ (prodSetLp (piSetLp _ Ω) (Set.univ : Set (ConsensusSpace N m))) :=
    convex_prodSetLp (convex_piSetLp hΩ) convex_univ
  have hobj : ConvexOn ℝ (prodSetLp (piSetLp _ Ω) (Set.univ : Set (ConsensusSpace N m)))
      (fun yz : WithLp 2 (ResourceSpace q × ConsensusSpace N m) ↦ resourceObj h yz.fst) :=
    ⟨hS, fun _ hu _ hv _ _ ha hb hab ↦ (convexOn_resourceObj hΩ hh).2 hu.1 hv.1 ha hb hab⟩
  let linCLM : WithLp 2 (ResourceSpace q × ConsensusSpace N m) →L[ℝ] ℝ :=
    (innerSL ℝ lam).comp ((blockDiagCLM W).comp (WithLp.fstL 2 ℝ _ _) -
      (Matrix.kronIdCLM (G.lapMatrix ℝ)).comp (WithLp.sndL 2 ℝ _ _))
  set c_const : ℝ := -⟪lam, d⟫_ℝ - (1 / 2 : ℝ) * ⟪lam, Matrix.kronIdMap (G.lapMatrix ℝ) lam⟫_ℝ
  have heq : (fun yz ↦ resourceModLag G h W d yz lam) =
      fun yz ↦ (resourceObj h yz.fst + linCLM.toLinearMap yz) + c_const := by
    ext yz; simp only [resourceModLag_def, linCLM, c_const, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.comp_apply, sub_apply, WithLp.fstL_apply, WithLp.sndL_apply,
      Matrix.kronIdCLM_apply, innerSL_apply_apply]
    rw [blockDiagCLM_apply,
      show blockDiagVec W yz.fst - d - Matrix.kronIdMap (G.lapMatrix ℝ) yz.snd =
      (blockDiagVec W yz.fst - Matrix.kronIdMap (G.lapMatrix ℝ) yz.snd) - d by abel,
      inner_sub_right]; ring
  rw [heq]; exact (hobj.add (linCLM.toLinearMap.convexOn hS)).add (convexOn_const c_const hS)
/-- Primal partial Fréchet derivative of `resourceModLag G h W d` at `yz`. -/
theorem hasFDerivAt_resourceModLag_fst {h : ∀ i : Fin N, EuclideanSpace ℝ (Fin (q i)) → ℝ}
    (W : ∀ i : Fin N, Matrix (Fin m) (Fin (q i)) ℝ) (d : ConsensusSpace N m)
    {yz : WithLp 2 (ResourceSpace q × ConsensusSpace N m)}
    (hh : ∀ i, DifferentiableAt ℝ (h i) (yz.fst i)) (lam : ConsensusSpace N m) :
    HasFDerivAt (fun yz' ↦ resourceModLag G h W d yz' lam)
      (innerSL ℝ (WithLp.toLp 2
        (WithLp.toLp 2 (fun i ↦ gradient (h i) (yz.fst i)) + blockDiagTransposeVec W lam,
          -Matrix.kronIdMap (G.lapMatrix ℝ) lam))) yz := by
  have hfst := (hasFDerivAt_resourceObj hh).comp yz
    (WithLp.fstL 2 ℝ (ResourceSpace q) (ConsensusSpace N m)).hasFDerivAt
  let L_w := (innerSL ℝ lam).comp
    ((blockDiagCLM W).comp (WithLp.fstL 2 ℝ (ResourceSpace q) (ConsensusSpace N m)))
  have hw : HasFDerivAt (fun yz' ↦ ⟪lam, blockDiagVec W yz'.fst⟫_ℝ) L_w yz := L_w.hasFDerivAt
  have hz := (hasFDerivAt_bilinear_kronIdMap_lapMatrix_fst G yz.snd lam).comp yz
    (WithLp.sndL 2 ℝ (ResourceSpace q) (ConsensusSpace N m)).hasFDerivAt
  have hfun : (fun yz' ↦ resourceModLag G h W d yz' lam) =
      fun yz' ↦ (resourceObj h yz'.fst + ((⟪lam, blockDiagVec W yz'.fst⟫_ℝ - ⟪lam, d⟫_ℝ) -
        ⟪lam, Matrix.kronIdMap (G.lapMatrix ℝ) yz'.snd⟫_ℝ)) -
      (1 / 2 : ℝ) * ⟪lam, Matrix.kronIdMap (G.lapMatrix ℝ) lam⟫_ℝ := by
    ext yz'; simp [resourceModLag_def, inner_sub_right]
  rw [hfun]
  refine (((hfst.add ((hw.sub (hasFDerivAt_const ⟪lam, d⟫_ℝ yz)).sub hz)).sub
    (hasFDerivAt_const ((1 / 2 : ℝ) * ⟪lam, Matrix.kronIdMap (G.lapMatrix ℝ) lam⟫_ℝ) yz))
      : HasFDerivAt (fun yz' : WithLp 2 (ResourceSpace q × ConsensusSpace N m) ↦ _) _ yz
      ).congr_fderiv ?_
  ext dyz; rw [innerSL_apply_apply, WithLp.prod_inner_apply]
  change _ = ⟪WithLp.toLp 2 (fun i ↦ gradient (h i) (yz.fst i)) + blockDiagTransposeVec W lam,
      dyz.fst⟫_ℝ + ⟪-Matrix.kronIdMap (G.lapMatrix ℝ) lam, dyz.snd⟫_ℝ
  have hadj := inner_blockDiagVec_right W lam dyz.fst
  simp only [L_w, sub_apply, add_apply, ContinuousLinearMap.comp_apply, zero_apply,
    WithLp.fstL_apply, WithLp.sndL_apply, blockDiagCLM_apply, innerSL_apply_apply, hadj,
    inner_add_left,
    inner_neg_left]; ring
/-- Primal partial gradient `∇_{y,z} L_2 = (∇ h(y) + Wᵀ λ, -(L ⊗ I_m) λ)`. -/
theorem gradient_resourceModLag_fst {h : ∀ i : Fin N, EuclideanSpace ℝ (Fin (q i)) → ℝ}
    (W : ∀ i : Fin N, Matrix (Fin m) (Fin (q i)) ℝ) (d : ConsensusSpace N m)
    {yz : WithLp 2 (ResourceSpace q × ConsensusSpace N m)}
    (hh : ∀ i, DifferentiableAt ℝ (h i) (yz.fst i)) (lam : ConsensusSpace N m) :
    gradient (fun yz' ↦ resourceModLag G h W d yz' lam) yz =
      WithLp.toLp 2
        (WithLp.toLp 2 (fun i ↦ gradient (h i) (yz.fst i)) + blockDiagTransposeVec W lam,
          -Matrix.kronIdMap (G.lapMatrix ℝ) lam) :=
  (Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mpr
    (hasFDerivAt_resourceModLag_fst G W d hh lam)).gradient
end ResourceLagExplicitG
section ResourceLagImplicit
variable {N m : ℕ} {q : Fin N → ℕ} {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]
  {Ω : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (q i)))}
  {h : ∀ i : Fin N, EuclideanSpace ℝ (Fin (q i)) → ℝ}
  {W : ∀ i : Fin N, Matrix (Fin m) (Fin (q i)) ℝ} {d : ConsensusSpace N m}
/-- Saddle-to-primal optimality for $L_2$ on a connected graph `G`: any saddle point
`(yzStar, lamStar)` of `resourceModLag G h W d` on `prodSetLp (piSetLp _ Ω) Set.univ × Set.univ`
with `yzStar ∈ prodSetLp (piSetLp _ Ω) Set.univ` satisfies dual consensus, auxiliary balance
`W y* - d = (L ⊗ I_m) z*`, primal resource-allocation optimality, and zero saddle duality gap. -/
theorem isResourceAllocSol_of_isSaddlePointOn_resourceModLag (hG : G.Connected)
    {yzStar : WithLp 2 (ResourceSpace q × ConsensusSpace N m)} {lamStar : ConsensusSpace N m}
    (hyzStar : yzStar ∈ prodSetLp (piSetLp _ Ω) Set.univ)
    (hsaddle : IsSaddlePointOn (prodSetLp (piSetLp _ Ω) Set.univ) Set.univ
      (resourceModLag G h W d) yzStar lamStar) :
    (∀ i j, lamStar i = lamStar j) ∧
      blockDiagVec W yzStar.fst - d = Matrix.kronIdMap (G.lapMatrix ℝ) yzStar.snd ∧
      IsResourceAllocSol Ω h W d yzStar.fst ∧
      resourceModLag G h W d yzStar lamStar = resourceObj h yzStar.fst := by
  have hlam_inner_zero : ⟪lamStar, Matrix.kronIdMap (G.lapMatrix ℝ) lamStar⟫_ℝ = 0 := by
    let yzPert := WithLp.toLp 2 (yzStar.fst, yzStar.snd + lamStar)
    have hle := hsaddle yzPert ⟨hyzStar.1, Set.mem_univ _⟩ lamStar (Set.mem_univ _)
    have hf : yzPert.fst = yzStar.fst := rfl; have hs : yzPert.snd = yzStar.snd + lamStar := rfl
    rw [resourceModLag_def, resourceModLag_def, hf, hs, map_add, sub_add_eq_sub_sub] at hle
    simp only [inner_sub_right] at hle
    exact le_antisymm (by linarith) (inner_kronIdMap_lapMatrix_nonneg G lamStar)
  have hlam_cons := (inner_kronIdMap_lapMatrix_eq_zero_iff hG).mp hlam_inner_zero
  have hlam_ker := (kronIdMap_lapMatrix_eq_zero_iff hG).mpr hlam_cons
  set r := blockDiagVec W yzStar.fst - d - Matrix.kronIdMap (G.lapMatrix ℝ) yzStar.snd
  have hr_zero : r = 0 := by
    by_contra hr_ne; set c := ⟪r, Matrix.kronIdMap (G.lapMatrix ℝ) r⟫_ℝ
    have hc_nn : 0 ≤ c := inner_kronIdMap_lapMatrix_nonneg G r
    have hr_pos : 0 < ‖r‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hr_ne)
    set t : ℝ := ‖r‖ ^ 2 / (c + 1); have ht_pos : 0 < t := div_pos hr_pos (by linarith)
    have hle := hsaddle yzStar hyzStar (lamStar + t • r) (Set.mem_univ _)
    have hlr : ⟪lamStar, Matrix.kronIdMap (G.lapMatrix ℝ) r⟫_ℝ = 0 := by
      rw [← kronIdMap_lapMatrix_selfAdjoint, hlam_ker, inner_zero_left]
    have hquad_t : ⟪lamStar + t • r, Matrix.kronIdMap (G.lapMatrix ℝ) (lamStar + t • r)⟫_ℝ =
        t ^ 2 * c := by
      simp only [map_add, map_smul, hlam_ker, zero_add, inner_add_left, inner_smul_left,
        inner_smul_right, RCLike.conj_to_real, hlr]; ring
    rw [resourceModLag_def, resourceModLag_def] at hle
    change resourceObj h yzStar.fst + ⟪lamStar + t • r, r⟫_ℝ -
        (1 / 2 : ℝ) * ⟪lamStar + t • r, Matrix.kronIdMap (G.lapMatrix ℝ) (lamStar + t • r)⟫_ℝ ≤
      resourceObj h yzStar.fst + ⟪lamStar, r⟫_ℝ -
        (1 / 2 : ℝ) * ⟪lamStar, Matrix.kronIdMap (G.lapMatrix ℝ) lamStar⟫_ℝ at hle
    rw [hquad_t, hlam_ker, inner_zero_right, mul_zero, sub_zero, inner_add_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq] at hle
    nlinarith [div_mul_cancel₀ (‖r‖ ^ 2) (show c + 1 ≠ 0 by linarith)]
  have hbal : blockDiagVec W yzStar.fst - d = Matrix.kronIdMap (G.lapMatrix ℝ) yzStar.snd :=
    sub_eq_zero.mp hr_zero
  have hval : resourceModLag G h W d yzStar lamStar = resourceObj h yzStar.fst := by
    simp [resourceModLag_def, hbal, hlam_ker]
  have hsum_feas : ∑ i : Fin N, Matrix.toEuclideanLin (W i) (yzStar.fst i) = ∑ i : Fin N, d i := by
    have hsum0 : ∑ i : Fin N, (blockDiagVec W yzStar.fst - d) i = 0 := by
      rw [hbal, sum_kronIdMap_lapMatrix_eq_zero]
    simpa [Finset.sum_sub_distrib, sub_eq_zero] using hsum0
  refine ⟨hlam_cons, hbal, ⟨hyzStar.1, hsum_feas, fun y hy hy_eq ↦ ?_⟩, hval⟩
  let yz0 := WithLp.toLp 2 (y, (0 : ConsensusSpace N m))
  have hle := hsaddle yz0 ⟨hy, Set.mem_univ _⟩ 0 (Set.mem_univ _); obtain ⟨i₀⟩ := hG.nonempty
  have hinner_y : ⟪lamStar, blockDiagVec W y - d⟫_ℝ = 0 := by
    calc ⟪lamStar, blockDiagVec W y - d⟫_ℝ
        = ∑ i : Fin N, ⟪lamStar i₀, Matrix.toEuclideanLin (W i) (y i) - d i⟫_ℝ := by
          rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hlam_cons i i₀]; rfl
      _ = ⟪lamStar i₀, ∑ i : Fin N, (Matrix.toEuclideanLin (W i) (y i) - d i)⟫_ℝ :=
          (inner_sum Finset.univ _ (lamStar i₀)).symm
      _ = 0 := by rw [Finset.sum_sub_distrib, hy_eq, sub_self, inner_zero_right]
  have hf0 : yz0.fst = y := rfl; have hs0 : yz0.snd = 0 := rfl
  rw [resourceModLag_def, resourceModLag_def, hf0, hs0, map_zero, sub_zero, inner_zero_left,
    inner_zero_right, mul_zero, add_zero, sub_zero, hlam_ker, inner_zero_right, mul_zero,
    sub_zero, hinner_y, add_zero] at hle; exact hle
/-- Slater interior qualification on a connected graph `G` implies saddle-point existence for
`resourceModLag G h W d`. -/
theorem exists_isSaddlePointOn_resourceModLag_of_slater (hG : G.Connected)
    (hΩ : ∀ i, Convex ℝ (Ω i)) (hh : ∀ i, ConvexOn ℝ (Ω i) (h i)) {yStar : ResourceSpace q}
    (hopt : IsResourceAllocSol Ω h W d yStar) (hslater : (0 : EuclideanSpace ℝ (Fin m)) ∈ interior
      ((fun y : ResourceSpace q ↦
        ∑ i : Fin N, (Matrix.toEuclideanLin (W i) (y i) - d i)) '' piSetLp _ Ω)) :
    ∃ zStar lamStar, IsSaddlePointOn (prodSetLp (piSetLp _ Ω) Set.univ) Set.univ
      (resourceModLag G h W d) (WithLp.toLp 2 (yStar, zStar)) lamStar := by
  let L_lin : ResourceSpace q →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    ∑ i : Fin N, (Matrix.toEuclideanLin (W i)).comp (PiLp.projₗ 2 _ i)
  have hL_apply : ∀ y, L_lin y = ∑ i : Fin N, Matrix.toEuclideanLin (W i) (y i) := fun y ↦ by
    simp [L_lin]
  set b := ∑ i : Fin N, d i
  rw [show (fun y : ResourceSpace q ↦ ∑ i, (Matrix.toEuclideanLin (W i) (y i) - d i)) =
    fun y ↦ L_lin y - b from funext fun y ↦ by rw [Finset.sum_sub_distrib, hL_apply]] at hslater
  obtain ⟨μStar, hμStar⟩ := exists_dual_multiplier_of_zero_mem_interior
    (convex_piSetLp hΩ) (convexOn_resourceObj hΩ hh) L_lin b hopt.1
    ((hL_apply yStar).trans hopt.2.1)
    (fun y hy hLy ↦ hopt.2.2 y hy ((hL_apply y).symm.trans hLy)) hslater
  obtain ⟨zStar, hzStar⟩ := (exists_kronIdMap_lapMatrix_eq_iff_sum_eq_zero hG
    (blockDiagVec W yStar - d)).mpr (by simp [Finset.sum_sub_distrib, hopt.2.1])
  set lamStar : ConsensusSpace N m := WithLp.toLp 2 (fun _ : Fin N ↦ μStar)
  refine ⟨zStar, lamStar, fun yz hyz lam _ ↦ ?_⟩
  have hlhs : resourceModLag G h W d (WithLp.toLp 2 (yStar, zStar)) lam ≤ resourceObj h yStar := by
    have hf : (WithLp.toLp 2 (yStar, zStar)).fst = yStar := rfl
    have hs : (WithLp.toLp 2 (yStar, zStar)).snd = zStar := rfl
    rw [resourceModLag_def, hf, hs, ← hzStar, sub_self, inner_zero_right, add_zero]
    linarith [inner_kronIdMap_lapMatrix_nonneg G lam]
  have hrhs : resourceObj h yStar ≤ resourceModLag G h W d yz lamStar := by
    have hlam_ker := kronIdMap_lapMatrix_const G μStar
    have hz_orth : ⟪lamStar, Matrix.kronIdMap (G.lapMatrix ℝ) yz.snd⟫_ℝ = 0 := by
      rw [← kronIdMap_lapMatrix_selfAdjoint, hlam_ker, inner_zero_left]
    have hinner_eq : ⟪lamStar, blockDiagVec W yz.fst - d⟫_ℝ = ⟪μStar, L_lin yz.fst - b⟫_ℝ := by
      calc ⟪lamStar, blockDiagVec W yz.fst - d⟫_ℝ
          = ∑ i : Fin N, ⟪μStar, Matrix.toEuclideanLin (W i) (yz.fst i) - d i⟫_ℝ := by
            simp [lamStar, PiLp.inner_apply]
        _ = ⟪μStar, ∑ i : Fin N, (Matrix.toEuclideanLin (W i) (yz.fst i) - d i)⟫_ℝ :=
            (inner_sum Finset.univ _ μStar).symm
        _ = ⟪μStar, L_lin yz.fst - b⟫_ℝ := by rw [Finset.sum_sub_distrib, hL_apply]
    rw [resourceModLag_def, inner_sub_right, hz_orth, sub_zero, hlam_ker, inner_zero_right,
      mul_zero, sub_zero, hinner_eq]; exact hμStar yz.fst hyz.1
  exact hlhs.trans hrhs
end ResourceLagImplicit

end Papers.arxiv_2307_07318
