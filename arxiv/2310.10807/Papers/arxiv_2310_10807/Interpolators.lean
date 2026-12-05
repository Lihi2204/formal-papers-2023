module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antônio H. Ribeiro, Dave Zachariah, Francis
   Bach, Thomas B. Schön, "Regularization properties of adversarially-trained linear
   regression", arXiv:2310.10807 (v1), https://arxiv.org/abs/2310.10807. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2310_10807.Defs
public import Papers.arxiv_2310_10807.GeneralLoss

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Projection
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Minimum-Norm Interpolators, Thresholds, Robustness Gap, and Linear Maps

Linear-map extensions (`thm:dual-minnormsol-linmap`), dual equivalence (`thm:dual-equivalence`),
exact adversarial-radius threshold (`thm:dual-minnormsol`, repaired for non-unique dual
solutions, `y ≠ 0`, and `0 < δ`), robustness gap ratios (`thm:robustness-gap-ratio`,
`thm:robustness-gap-ratio-l2-linf`), bounds on `δbar` and interpolator norms
(`sec:bounds_on_bardelta`), and concrete `Fin 2` / `Fin 3` witnesses, under standard Lean axioms.

Main results: `linMapDualConstraint_iff_exists`, `linMapDualConstraint_l2_iff`,
`exists_minNormLinMapInterpolator_and_dualSol`, `exists_min_lInfCoord_linMapDualSol`,
`isMinOn_advRiskLinMap_of_dualSol_mul_le`, `isMinOn_advRiskLinMap_minNormInterpolator_iff`,
`isMinOn_advRiskLinMap_l2_minNormInterpolator_iff`, `exists_mulVec_eq_of_rank_eq`,
`weak_duality_minNorm`, `exists_minNormInterpolator_and_dualSol`, `dual_minNorm_sInf_eq_sSup`,
`isMinNormInterpolator_and_dualSol_iff_mem_dualSubgrad`, `exists_min_lInfCoord_dualSol`,
`isMinOn_advRisk_of_dualSol_mul_le`, `isMinOn_advRisk_minNormInterpolator_iff`,
`isMinOn_advRisk_minNormInterpolator_iff_mem_Ioc`,
`isMinOn_advRisk_minNormInterpolator_iff_of_rank_eq`, `isMinOn_advRisk_of_delta_zero`,
`isMinOn_advRisk_of_y_zero`, `popAdvRisk_bounds`, `robustness_gap_ratio`,
`robustness_gap_ratio_of_minNorm`, `exists_minNormInterpolator_robustness_gap_ratio`,
`robustness_gap_ratio_l2_linf`, `dualSol_inv_lInf_bounds`,
`dualSol_inv_lInf_bounds_lInfCoord`, `minSingularValue_transpose_eq_singularValue`,
`dualSol_inv_lInf_singularValue_bounds_linf`, `dualSol_inv_lInf_singularValue_bounds_l2`,
`deltaBar_mul_minNorm_le`, `minNorm_le_true_plus_noise`, `interpolators_finTwo_finThree_witness`,
`interpolators_linMap_finTwo_finThree_witness`, `robustness_gap_ratio_l2_linf_witness`.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_10807

open Matrix MeasureTheory Set

/-! ### Private helper lemmas and shared linear-map cores -/

private lemma continuous_of_isDefinite {ι : Type*} [Finite ι]
    {ν : Seminorm ℝ (ι → ℝ)} (hν : ν.IsDefinite) : Continuous ν := by
  let _ := Fintype.ofFinite ι
  obtain ⟨_, C, _, hC, hle⟩ := Seminorm.exists_pos_le_le (Seminorm.isDefinite_lInfCoord ι) hν
  refine (LipschitzWith.of_dist_le_mul (K := C.toNNReal) fun x y ↦ ?_).continuous
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal C hC.le]
  exact (by simpa [Real.norm_eq_abs] using Seminorm.norm_sub_map_le_sub ν x y :
    |ν x - ν y| ≤ ν (x - y)).trans ((hle (x - y)).2.trans_eq (by rw [Seminorm.lInfCoord_apply]))

private lemma continuous_mulVec {m p : Type*} [Fintype p] (A : Matrix m p ℝ) :
    Continuous (fun v : p → ℝ ↦ A *ᵥ v) := A.mulVecLin.continuous_of_finiteDimensional

private lemma continuous_dotProduct_const {ι : Type*} [Fintype ι] (y : ι → ℝ) :
    Continuous (fun v : ι → ℝ ↦ v ⬝ᵥ y) :=
  (dotProductBilin ℝ ℝ).flip y |>.continuous_of_finiteDimensional

private lemma linearMap_eq_dotProduct {ι : Type*} [Fintype ι] (f : (ι → ℝ) →ₗ[ℝ] ℝ) :
    ∃ h : ι → ℝ, ∀ v : ι → ℝ, f v = h ⬝ᵥ v := by
  classical
  refine ⟨fun i ↦ f (Pi.single i 1), fun v ↦ ?_⟩
  nth_rw 1 [pi_eq_sum_univ' v]; simp [map_sum, map_smul, dotProduct, mul_comm]

private lemma dotProduct_mulVec_comm {m p : Type*} [Fintype m] [Fintype p]
    (A : Matrix m p ℝ) (u : m → ℝ) (v : p → ℝ) : u ⬝ᵥ (A *ᵥ v) = (Aᵀ *ᵥ u) ⬝ᵥ v := by
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

private lemma dot_le_coordDual {ι : Type*} [Fintype ι] {ν : Seminorm ℝ (ι → ℝ)}
    (hν : ν.IsDefinite) {u : ι → ℝ} (hu : ν u ≤ 1) (v : ι → ℝ) :
    u ⬝ᵥ v ≤ Seminorm.coordDual ν hν v :=
  (Seminorm.dotProduct_le_mul_coordDual ν hν u v).trans
    (mul_le_of_le_one_left (apply_nonneg _ _) hu)

private lemma ne_zero_of_max_dot {m p : Type*} [Fintype m] {X : Matrix m p ℝ} {y : m → ℝ}
    (hy : y ≠ 0) {ν : Seminorm ℝ (p → ℝ)} {α : m → ℝ}
    (hmax : ∀ γ : m → ℝ, ν (Xᵀ *ᵥ γ) ≤ 1 → γ ⬝ᵥ y ≤ α ⬝ᵥ y) : α ≠ 0 := by
  classical
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hy
  let γ₀ : m → ℝ := Pi.single j (y j); let M : ℝ := ν (Xᵀ *ᵥ γ₀) + 1
  have hM : 0 < M := add_pos_of_nonneg_of_pos (apply_nonneg ν _) zero_lt_one
  rintro rfl; have hle := hmax (M⁻¹ • γ₀) (by
    rw [Matrix.mulVec_smul, map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hM.le)]
    exact (inv_mul_le_iff₀ hM).mpr (by linarith))
  rw [zero_dotProduct, smul_dotProduct, smul_eq_mul, single_dotProduct] at hle
  linarith [mul_pos (inv_pos.mpr hM) (mul_self_pos.mpr hj)]

private lemma factor_through_mulVec {m p : Type*} [Fintype m] [Fintype p]
    (X : Matrix m p ℝ) (f : (p → ℝ) →ₗ[ℝ] ℝ) (hker : ∀ z : p → ℝ, X *ᵥ z = 0 → f z = 0) :
    ∃ α : m → ℝ, ∀ v : p → ℝ, f v = α ⬝ᵥ (X *ᵥ v) := by
  classical
  let R := LinearMap.range X.mulVecLin; obtain ⟨Q, hRQ⟩ := Submodule.exists_isCompl R
  let lQ := (LinearMap.ker X.mulVecLin).liftQ f hker
  obtain ⟨α, hα⟩ := linearMap_eq_dotProduct
    (lQ.comp (X.mulVecLin.quotKerEquivRange.symm.toLinearMap.comp (R.projectionOnto Q hRQ)))
  refine ⟨α, fun v ↦ ?_⟩; rw [← hα (X *ᵥ v)]
  have hp : R.projectionOnto Q hRQ (X.mulVecLin v) = ⟨X.mulVecLin v, ⟨v, rfl⟩⟩ :=
    Subtype.ext (Submodule.projection_apply_of_mem_left hRQ ⟨v, rfl⟩)
  change f v = lQ (X.mulVecLin.quotKerEquivRange.symm _)
  erw [hp, LinearMap.quotKerEquivRange_symm_apply_image]; rfl

private lemma l2Coord_eq_norm_toLp {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    Seminorm.l2Coord ι v = ‖WithLp.toLp 2 v‖ := by
  rw [Seminorm.l2Coord_apply, EuclideanSpace.norm_eq]; simp [Real.norm_eq_abs, sq_abs]

private lemma norm_toEuclideanLin_toLp {m p : Type*} [Fintype m] [Fintype p] [DecidableEq p]
    (X : Matrix m p ℝ) (v : p → ℝ) :
    ‖X.toEuclideanLin (WithLp.toLp 2 v)‖ = Seminorm.l2Coord m (X *ᵥ v) := by
  rw [l2Coord_eq_norm_toLp]; congr 1

private lemma advRisk_interpolator_eq {m p : Type*} [Fintype m] [Fintype p] [Nonempty m]
    (X : Matrix m p ℝ) {y : m → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (ν : Seminorm ℝ (p → ℝ))
    (hν : ν.IsDefinite) {β : p → ℝ} (hX : X *ᵥ β = y) :
    advRisk X y δ ν β = (δ * Seminorm.coordDual ν hν β) ^ 2 := by
  rw [advtraining_closeform X y hδ ν hν β]
  simp [fun i ↦ show y i - X i ⬝ᵥ β = 0 from sub_eq_zero.mpr (congrFun hX i).symm,
    (Nat.cast_pos.mpr (Fintype.card_pos (α := m))).ne']

private lemma advRiskLinMap_interpolator_eq {m p d : Type*} [Fintype m] [Fintype p] [Fintype d]
    [Nonempty m] (S : Matrix p d ℝ) (X : Matrix m d ℝ) {y : m → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (ν : Seminorm ℝ (d → ℝ)) (hν : ν.IsDefinite) {β : p → ℝ} (hX : X *ᵥ (Sᵀ *ᵥ β) = y) :
    advRiskLinMap S X y δ ν β = (δ * Seminorm.coordDual ν hν (Sᵀ *ᵥ β)) ^ 2 :=
  (advRiskLinMap_eq_advRisk S X y δ ν β).trans (advRisk_interpolator_eq X hδ ν hν hX)

private lemma directional_dualSubgrad_lower_bound {m p : Type*} [Fintype m] [Fintype p]
    [Nonempty m] {X : Matrix m p ℝ} {ν : Seminorm ℝ (p → ℝ)} (hν : ν.IsDefinite)
    {δ : ℝ} (hδ : 0 < δ) {θhat : p → ℝ} (hθ_pos : 0 < Seminorm.coordDual ν hν θhat)
    (h : p → ℝ) (hstep : ∀ t : ℝ, 0 < t → (δ * Seminorm.coordDual ν hν θhat) ^ 2 ≤
      (Fintype.card m : ℝ)⁻¹ * ∑ i : m,
        (t * |(X *ᵥ h) i| + δ * Seminorm.coordDual ν hν (θhat + t • h)) ^ 2) :
    ∃ u ∈ Seminorm.dualSubgrad ν hν θhat,
      0 ≤ (Fintype.card m : ℝ)⁻¹ * ∑ i : m, |(X *ᵥ h) i| + δ * (u ⬝ᵥ h) := by
  let r := Seminorm.coordDual ν hν θhat; let n : ℝ := Fintype.card m
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos; let tseq : ℕ → ℝ := fun k ↦ (k + 1)⁻¹
  choose useq hu_norm hu_eq using fun k : ℕ ↦
    Seminorm.exists_dotProduct_eq_coordDual hν (θhat + tseq k • h)
  obtain ⟨u, hu_mem, φ, hφ_mono, hφ_tend⟩ :=
    (Seminorm.isCompact_closedBall_of_isDefinite hν 1).tendsto_subseq hu_norm
  have ht_tend : Filter.Tendsto (tseq ∘ φ) Filter.atTop (nhds 0) := (tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).comp hφ_mono.tendsto_atTop
  have huh_tend := (continuous_dotProduct_const h).continuousAt.tendsto.comp hφ_tend
  have hu_sub : u ∈ Seminorm.dualSubgrad ν hν θhat :=
    (Seminorm.mem_dualSubgrad_iff ν hν θhat u).mpr ⟨hu_mem, tendsto_nhds_unique
      (by simpa using ((continuous_dotProduct_const θhat).continuousAt.tendsto.comp
        hφ_tend).add (ht_tend.mul huh_tend))
      (((continuous_of_isDefinite (Seminorm.isDefinite_coordDual hν)).continuousAt.tendsto.comp
        (by simpa using tendsto_const_nhds.add (ht_tend.smul_const h))).congr
        fun k ↦ (hu_eq (φ k)).symm.trans (by
          rw [dotProduct_comm, dotProduct_add, dotProduct_smul, smul_eq_mul]))⟩
  let c : m → ℝ := fun i ↦ |(X *ᵥ h) i|; let yk : ℕ → ℝ := fun k ↦ useq (φ k) ⬝ᵥ h
  let B : ℝ := n⁻¹ * ∑ i : m, (c i + δ * Seminorm.coordDual ν hν h) ^ 2
  refine ⟨u, hu_sub, le_of_tendsto_of_tendsto tendsto_const_nhds (by simpa using
    ((tendsto_const_nhds.add (huh_tend.const_mul δ)).add
      (ht_tend.mul_const (B / (2 * δ * r))))) (Filter.Eventually.of_forall fun k ↦ ?_)⟩
  let t := tseq (φ k); have htk : 0 < t := inv_pos.mpr (by positivity)
  have hδy : |δ * yk k| ≤ δ * Seminorm.coordDual ν hν h := by
    rw [abs_mul, abs_of_nonneg hδ.le, show yk k = h ⬝ᵥ useq (φ k) from dotProduct_comm _ _]
    exact mul_le_mul_of_nonneg_left (Seminorm.le_coordDual_of_le_one hν (hu_norm (φ k)) h) hδ.le
  have hcd : Seminorm.coordDual ν hν (θhat + t • h) ≤ r + t * yk k := by
    rw [← hu_eq (φ k), dotProduct_comm _ (useq (φ k)), dotProduct_add, dotProduct_smul,
      smul_eq_mul]; linarith [dot_le_coordDual hν (hu_norm (φ k)) θhat]
  have hpt (i : m) : (t * c i + δ * Seminorm.coordDual ν hν (θhat + t • h)) ^ 2 ≤
      ((δ * r) ^ 2 + 2 * δ * r * t * (δ * yk k)) + (2 * δ * r * t) * c i +
        t ^ 2 * (c i + δ * Seminorm.coordDual ν hν h) ^ 2 := by
    nlinarith [pow_le_pow_left₀ (by positivity) (by nlinarith [hcd] :
        t * c i + δ * Seminorm.coordDual ν hν (θhat + t • h) ≤ δ * r + t * (c i + δ * yk k)) 2,
      (by nlinarith [abs_le.mp hδy, abs_nonneg ((X *ᵥ h) i)] :
        (c i + δ * yk k) ^ 2 ≤ (c i + δ * Seminorm.coordDual ν hν h) ^ 2), sq_nonneg t]
  have hsum_le : (δ * r) ^ 2 ≤ (δ * r) ^ 2 +
      (2 * δ * r * t) * (n⁻¹ * ∑ i : m, c i + δ * yk k + t * (B / (2 * δ * r))) :=
    (hstep t htk).trans <| (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hpt i)
      (inv_nonneg.mpr hn_pos.le)).trans_eq (by
        simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ← Finset.mul_sum]; dsimp only [t, B, n, r]
        field_simp [hn_pos.ne', hδ.ne', hθ_pos.ne']; ring)
  by_contra! hlt; nlinarith [mul_neg_of_pos_of_neg (by positivity : 0 < 2 * δ * r * t) hlt]

private lemma separation_dualSubgrad_core {m p d : Type*} [Fintype m] [Fintype p] [Fintype d]
    (S : Matrix p d ℝ) (X : Matrix m d ℝ) {ν : Seminorm ℝ (d → ℝ)}
    (hν : ν.IsDefinite) {δ : ℝ} (θhat : d → ℝ)
    (hdir : ∀ h₀ : p → ℝ, ∃ u ∈ Seminorm.dualSubgrad ν hν θhat,
      0 ≤ (Fintype.card m : ℝ)⁻¹ * ∑ i : m, |(X *ᵥ (Sᵀ *ᵥ h₀)) i| + δ * (u ⬝ᵥ (Sᵀ *ᵥ h₀))) :
    ∃ (ρ : m → ℝ) (u : d → ℝ), Seminorm.lInfCoord m ρ ≤ 1 ∧ u ∈ Seminorm.dualSubgrad ν hν θhat ∧
      S *ᵥ ((Fintype.card m : ℝ)⁻¹ • (Xᵀ *ᵥ ρ) + δ • u) = 0 := by
  let n : ℝ := Fintype.card m; let L : ((m → ℝ) × (d → ℝ)) →ₗ[ℝ] (p → ℝ) := S.mulVecLin.comp
    ((n⁻¹ • Xᵀ.mulVecLin).comp (LinearMap.fst ℝ (m → ℝ) (d → ℝ)) +
      (δ • LinearMap.id).comp (LinearMap.snd ℝ (m → ℝ) (d → ℝ)))
  by_contra h0_not
  obtain ⟨f, c, hf0, hCf⟩ := geometric_hahn_banach_point_closed
    (((by simpa using (Seminorm.lInfCoord m).convexOn.convex_le 1 : Convex ℝ
      {ρ | Seminorm.lInfCoord m ρ ≤ 1}).prod (Seminorm.convex_dualSubgrad ν hν θhat)).linear_image
      L)
    (((Seminorm.isCompact_closedBall_of_isDefinite (Seminorm.isDefinite_lInfCoord m) 1).prod
      (by rw [Seminorm.dualSubgrad_def]; exact (Seminorm.isCompact_closedBall_of_isDefinite hν
        1).inter_right (isClosed_eq (continuous_dotProduct_const θhat) continuous_const))).image
      L.continuous_of_finiteDimensional).isClosed
    fun ⟨⟨ρ, u⟩, ⟨hρ, hu⟩, hz⟩ ↦ h0_not ⟨ρ, u, hρ, hu, hz⟩
  obtain ⟨h₀, hh₀_eq⟩ := linearMap_eq_dotProduct f.toLinearMap
  obtain ⟨u, hu_mem, hu_ineq⟩ := hdir (-h₀)
  let ρ : m → ℝ := fun i ↦ if 0 ≤ (X *ᵥ (Sᵀ *ᵥ h₀)) i then -1 else 1
  have hdot1 : (Xᵀ *ᵥ ρ) ⬝ᵥ (Sᵀ *ᵥ h₀) = -(∑ i : m, |(X *ᵥ (Sᵀ *ᵥ h₀)) i|) := by
    rw [← dotProduct_mulVec_comm X ρ (Sᵀ *ᵥ h₀), dotProduct, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp only [ρ]
    split_ifs with hi <;> [rw [abs_of_nonneg hi]; rw [abs_of_neg (lt_of_not_ge hi)]] <;> ring
  have hw_le : f (L (ρ, u)) ≤ 0 := by
    change f.toLinearMap (S *ᵥ (n⁻¹ • (Xᵀ *ᵥ ρ) + δ • u)) ≤ 0
    rw [hh₀_eq, dotProduct_mulVec_comm S h₀, dotProduct_comm (Sᵀ *ᵥ h₀), add_dotProduct,
      smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, hdot1]
    linarith [show δ * (u ⬝ᵥ (Sᵀ *ᵥ h₀)) ≤ n⁻¹ * ∑ i : m, |(X *ᵥ (Sᵀ *ᵥ h₀)) i| by
      simpa [Matrix.mulVec_neg, dotProduct_neg, mul_neg] using hu_ineq]
  linarith [show (0 : ℝ) < c by simpa using hf0, hCf (L (ρ, u)) ⟨(ρ, u),
    ⟨(Seminorm.lInfCoord_le_iff zero_le_one).mpr fun i ↦ by simp only [ρ]; split_ifs <;> norm_num,
      hu_mem⟩, rfl⟩]

/-! ### Section 1: Linear maps (`sec:linear-maps-extra`, `thm:dual-minnormsol-linmap`) -/

section LinearMaps

/-- Characterization of the repaired linear-map dual constraint in `IsMinNormLinMapDualSol`. -/
theorem linMapDualConstraint_iff_exists {m p d : Type*} [Fintype m] [Fintype p] [Fintype d]
    (S : Matrix p d ℝ) (X : Matrix m d ℝ) (ν : Seminorm ℝ (d → ℝ)) (hν : ν.IsDefinite)
    (α : m → ℝ) :
    (∀ β : p → ℝ, |(Xᵀ *ᵥ α) ⬝ᵥ (Sᵀ *ᵥ β)| ≤ Seminorm.coordDual ν hν (Sᵀ *ᵥ β)) ↔
      ∃ v : d → ℝ, ν v ≤ 1 ∧ S *ᵥ v = S *ᵥ (Xᵀ *ᵥ α) := by
  refine ⟨fun hbd ↦ ?_, fun ⟨v, hv, hv_eq⟩ β ↦ ?_⟩
  · by_contra hnot
    obtain ⟨f, u, hf_x, hf_K'⟩ := geometric_hahn_banach_point_closed
      ((by simpa using ν.convexOn.convex_le 1 : Convex ℝ {v | ν v ≤ 1}).linear_image S.mulVecLin)
      ((Seminorm.isCompact_closedBall_of_isDefinite hν 1).image (continuous_mulVec S)).isClosed
      fun ⟨v, hvB, hv⟩ ↦ hnot ⟨v, hvB, hv⟩
    obtain ⟨β, hβ_eq⟩ := linearMap_eq_dotProduct f.toLinearMap
    obtain ⟨v₀, hv₀_mem, hv₀_eq⟩ := Seminorm.exists_dotProduct_eq_coordDual hν (Sᵀ *ᵥ β)
    have hf_val (z : d → ℝ) : f (S *ᵥ z) = (Sᵀ *ᵥ β) ⬝ᵥ z :=
      (hβ_eq (S *ᵥ z)).trans (dotProduct_mulVec_comm S β z)
    have hK : u < -(Seminorm.coordDual ν hν (Sᵀ *ᵥ β)) := by
      simpa [hf_val, dotProduct_neg, hv₀_eq] using
        hf_K' (S *ᵥ (-v₀)) ⟨-v₀, by simpa using hv₀_mem, rfl⟩
    linarith [hf_val _ ▸ hf_x, (neg_le_abs _).trans (dotProduct_comm _ (Sᵀ *ᵥ β) ▸ hbd β), hK]
  · rw [dotProduct_comm _ (Sᵀ *ᵥ β), ← dotProduct_mulVec_comm S β (Xᵀ *ᵥ α), ← hv_eq,
      dotProduct_mulVec_comm S β v, dotProduct_comm]
    exact (Seminorm.abs_dotProduct_le_mul_coordDual ν hν v _).trans
      (mul_le_of_le_one_left (apply_nonneg _ _) hv)

private lemma proj_transpose_eq {p d : Type*} [Fintype p] [Fintype d] [DecidableEq p]
    (S : Matrix p d ℝ) : (Sᵀ * (S * Sᵀ)⁻¹ * S)ᵀ = Sᵀ * (S * Sᵀ)⁻¹ * S := by
  simp only [transpose_mul, transpose_transpose, Matrix.transpose_nonsing_inv, Matrix.mul_assoc]

/-- For `ν = l2Coord d` and `(S * Sᵀ).det ≠ 0`, the dual constraint reduces to
`l2Coord d (P *ᵥ (Xᵀ *ᵥ α)) ≤ 1` (`main.tex:752`). -/
theorem linMapDualConstraint_l2_iff {m p d : Type*} [Fintype m] [Fintype p] [Fintype d]
    [DecidableEq p] (S : Matrix p d ℝ) (X : Matrix m d ℝ) (hSS : (S * Sᵀ).det ≠ 0) (α : m → ℝ) :
    let P : Matrix d d ℝ := Sᵀ * (S * Sᵀ)⁻¹ * S
    (∀ β : p → ℝ, |(Xᵀ *ᵥ α) ⬝ᵥ (Sᵀ *ᵥ β)| ≤
      Seminorm.coordDual (Seminorm.l2Coord d) (Seminorm.isDefinite_l2Coord d) (Sᵀ *ᵥ β)) ↔
      Seminorm.l2Coord d (P *ᵥ (Xᵀ *ᵥ α)) ≤ 1 := by
  intro P; have hSP : S * P = S := by
    simp only [P, ← Matrix.mul_assoc]; rw [Matrix.mul_nonsing_inv _ (Ne.isUnit hSS), Matrix.one_mul]
  rw [linMapDualConstraint_iff_exists S X (Seminorm.l2Coord d) (Seminorm.isDefinite_l2Coord d) α]
  refine ⟨fun ⟨v, hv, hv_eq⟩ ↦ ?_,
    fun hP ↦ ⟨P *ᵥ (Xᵀ *ᵥ α), hP, by rw [Matrix.mulVec_mulVec, hSP]⟩⟩
  have h2 : v ⬝ᵥ (P *ᵥ v) = (P *ᵥ v) ⬝ᵥ (P *ᵥ v) := by
    rw [dotProduct_comm, dotProduct_mulVec_comm P, proj_transpose_eq S, Matrix.mulVec_mulVec,
      show P * P = Sᵀ * (S * Sᵀ)⁻¹ * (S * P) by simp only [P, Matrix.mul_assoc], hSP]
  have hnn : 0 ≤ (v - P *ᵥ v) ⬝ᵥ (v - P *ᵥ v) := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm (P *ᵥ v) v, h2] at hnn
  rw [show P *ᵥ (Xᵀ *ᵥ α) = P *ᵥ v by
    dsimp only [P]; rw [← Matrix.mulVec_mulVec, ← hv_eq, Matrix.mulVec_mulVec]]
  exact ((sq_le_sq₀ (apply_nonneg _ _) (apply_nonneg _ _)).mp <| by
    rw [Seminorm.l2Coord_sq, Seminorm.l2Coord_sq]
    simpa only [dotProduct, sq] using (by linarith : (P *ᵥ v) ⬝ᵥ (P *ᵥ v) ≤ v ⬝ᵥ v)).trans hv

private lemma linMapDual_ne_zero {m p d : Type*} [Fintype m] [Fintype p] [Fintype d]
    {S : Matrix p d ℝ} {X : Matrix m d ℝ} {y : m → ℝ} {ν : Seminorm ℝ (d → ℝ)}
    (hν : ν.IsDefinite) (hy : y ≠ 0) {α : m → ℝ}
    (hα : IsMinNormLinMapDualSol S X y ν hν α) : α ≠ 0 :=
  ne_zero_of_max_dot hy fun γ hγ ↦ ((isMinNormLinMapDualSol_iff).mp hα).2 γ <|
    (linMapDualConstraint_iff_exists S X ν hν γ).mpr ⟨Xᵀ *ᵥ γ, hγ, rfl⟩

/-- Strong duality for linear-map minimum-norm interpolators (`thm:dual-minnormsol-linmap`). -/
theorem exists_minNormLinMapInterpolator_and_dualSol {m p d : Type*} [Fintype m] [Fintype p]
    [Fintype d] (S : Matrix p d ℝ) (X : Matrix m d ℝ) (y : m → ℝ) (ν : Seminorm ℝ (d → ℝ))
    (hν : ν.IsDefinite) (hfeas : ∃ β₀ : p → ℝ, X *ᵥ (Sᵀ *ᵥ β₀) = y) :
    ∃ (βhat : p → ℝ) (αhat : m → ℝ), IsMinNormLinMapInterpolator S X y ν hν βhat ∧
      IsMinNormLinMapDualSol S X y ν hν αhat ∧
      Seminorm.coordDual ν hν (Sᵀ *ᵥ βhat) = αhat ⬝ᵥ y := by
  obtain ⟨β₀, hβ₀⟩ := hfeas; let W := LinearMap.range Sᵀ.mulVecLin
  let r₀ := Seminorm.coordDual ν hν (Sᵀ *ᵥ β₀)
  have hdual_cont := continuous_of_isDefinite (Seminorm.isDefinite_coordDual hν)
  obtain ⟨θhat, hθhat_mem, hθhat_min⟩ := ((Seminorm.isCompact_closedBall_of_isDefinite
      (Seminorm.isDefinite_coordDual hν) r₀).inter_left ((Submodule.isClosed_of_finiteDimensional
    W).inter (isClosed_eq (continuous_mulVec X) continuous_const))).exists_isMinOn
    ⟨Sᵀ *ᵥ β₀, ⟨⟨β₀, rfl⟩, hβ₀⟩, (le_rfl : Seminorm.coordDual ν hν _ ≤ r₀)⟩
    hdual_cont.continuousOn
  obtain ⟨βhat, hSβhat⟩ := hθhat_mem.1.1; rw [Matrix.mulVecLin_apply] at hSβhat
  have hXβ : X *ᵥ (Sᵀ *ᵥ βhat) = y := hSβhat.symm ▸ hθhat_mem.1.2
  have hβ_interp : IsMinNormLinMapInterpolator S X y ν hν βhat :=
    (isMinNormLinMapInterpolator_iff).mpr ⟨hXβ, fun w hw ↦ by
      rw [hSβhat]; exact (le_total (Seminorm.coordDual ν hν (Sᵀ *ᵥ w)) r₀).elim
        (fun hwr ↦ hθhat_min ⟨⟨⟨w, rfl⟩, hw⟩, hwr⟩) (fun hge ↦ hθhat_mem.2.trans hge)⟩
  by_cases hθ0 : θhat = 0
  · have hy0 : y = 0 := by simpa [hθ0] using hθhat_mem.1.2.symm
    exact ⟨βhat, 0, hβ_interp, (isMinNormLinMapDualSol_iff).mpr ⟨fun _ ↦ by simp [apply_nonneg],
      fun _ _ ↦ by simp [hy0]⟩, by simp [hSβhat, hθ0, hy0]⟩
  let r := Seminorm.coordDual ν hν θhat
  have hr_pos : 0 < r := (Seminorm.isDefinite_coordDual hν).pos_of_ne_zero hθ0
  obtain ⟨f, u, hfU, hSf⟩ := geometric_hahn_banach_open
    (by simpa using (Seminorm.coordDual ν hν).convexOn.convex_lt r :
      Convex ℝ {v | Seminorm.coordDual ν hν v < r}) (isOpen_lt hdual_cont continuous_const)
    (W.convex.inter ((convex_singleton y).linear_preimage X.mulVecLin))
    (Set.disjoint_left.mpr fun v hvU ⟨⟨w, hw⟩, hXv⟩ ↦ not_lt_of_ge (by
      rw [Matrix.mulVecLin_apply] at hw; simpa [hSβhat, hw] using
        ((isMinNormLinMapInterpolator_iff).mp hβ_interp).2 w (hw.symm ▸ hXv)) hvU)
  have hu_pos : 0 < u := by simpa using hfU 0 (by simpa using hr_pos)
  let f₀ : (p → ℝ) →ₗ[ℝ] ℝ := f.toLinearMap.comp Sᵀ.mulVecLin
  obtain ⟨α, hα_eq⟩ := factor_through_mulVec (X * Sᵀ) f₀ fun z hz ↦ by
    by_contra hfz; let t : ℝ := (u - f θhat - 1) / f₀ z
    linarith [hSf (θhat + t • (Sᵀ *ᵥ z)) ⟨W.add_mem hθhat_mem.1.1 (W.smul_mem t ⟨z, rfl⟩), by
      change X *ᵥ (θhat + t • (Sᵀ *ᵥ z)) = y
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, hθhat_mem.1.2, Matrix.mulVec_mulVec, hz,
        smul_zero, add_zero]⟩, show f (θhat + t • (Sᵀ *ᵥ z)) = u - 1 by
      rw [map_add, map_smul, smul_eq_mul]; change f θhat + t * f₀ z = _
      dsimp only [t]; field_simp [hfz]; ring]
  have hf_on_W (β : p → ℝ) : f (Sᵀ *ᵥ β) = (Xᵀ *ᵥ α) ⬝ᵥ (Sᵀ *ᵥ β) :=
    (hα_eq β).trans (by rw [← Matrix.mulVec_mulVec, dotProduct_mulVec_comm X α])
  let αhat : m → ℝ := (r / u) • α
  have hα_feas (β : p → ℝ) :
      |(Xᵀ *ᵥ αhat) ⬝ᵥ (Sᵀ *ᵥ β)| ≤ Seminorm.coordDual ν hν (Sᵀ *ᵥ β) := by
    have hbd (w : p → ℝ) :
        r * ((Xᵀ *ᵥ α) ⬝ᵥ (Sᵀ *ᵥ w)) ≤ u * Seminorm.coordDual ν hν (Sᵀ *ᵥ w) := by
      by_contra! hgt; let val := (Xᵀ *ᵥ α) ⬝ᵥ (Sᵀ *ᵥ w)
      have hval : 0 < val := (mul_pos_iff_of_pos_left hr_pos).mp
        ((mul_nonneg hu_pos.le (apply_nonneg _ _)).trans_lt hgt)
      have hflt := hfU ((u / val) • (Sᵀ *ᵥ w)) <| by
        change Seminorm.coordDual ν hν ((u / val) • (Sᵀ *ᵥ w)) < r
        rw [map_smul_eq_mul, Real.norm_of_nonneg (div_pos hu_pos hval).le, div_mul_eq_mul_div,
          div_lt_iff₀ hval]; linarith
      rw [map_smul, smul_eq_mul, hf_on_W w, div_mul_cancel₀ _ hval.ne'] at hflt; exact hflt.false
    rw [Matrix.mulVec_smul, smul_dotProduct, smul_eq_mul, abs_mul,
      abs_of_nonneg (div_nonneg hr_pos.le hu_pos.le), div_mul_eq_mul_div, div_le_iff₀ hu_pos,
      ← abs_of_nonneg hr_pos.le, ← abs_mul]
    exact abs_le.mpr ⟨neg_le.mp (by
      simpa [Matrix.mulVec_neg, dotProduct_neg, map_neg_eq_map, mul_neg, mul_comm u] using
        hbd (-β)), (hbd β).trans_eq (mul_comm _ _)⟩
  have hgap : r = αhat ⬝ᵥ y := le_antisymm (by
    rw [smul_dotProduct, smul_eq_mul]; nlinarith [div_mul_cancel₀ r hu_pos.ne',
      mul_le_mul_of_nonneg_left (show u ≤ α ⬝ᵥ y by
        simpa [← hSβhat, hf_on_W, ← dotProduct_mulVec_comm X α, hXβ] using hSf θhat hθhat_mem.1)
        (div_nonneg hr_pos.le hu_pos.le)]) <| by
    rw [← hXβ, dotProduct_mulVec_comm X αhat]
    exact (le_abs_self _).trans (by simpa [hSβhat] using hα_feas βhat)
  refine ⟨βhat, αhat, hβ_interp, (isMinNormLinMapDualSol_iff).mpr ⟨hα_feas, fun γ hγ ↦ ?_⟩,
    hSβhat ▸ hgap⟩
  rw [← hgap, ← hXβ, dotProduct_mulVec_comm X γ, hSβhat]
  exact (le_abs_self _).trans (by simpa [hSβhat] using hγ βhat)

private lemma linMap_kkt_dot_eq {m p d : Type*} [Fintype m] [Fintype p] [Fintype d]
    {S : Matrix p d ℝ} {X : Matrix m d ℝ} {y : m → ℝ} {ν : Seminorm ℝ (d → ℝ)}
    {hν : ν.IsDefinite} {βhat : p → ℝ} {αhat : m → ℝ}
    (hβ : IsMinNormLinMapInterpolator S X y ν hν βhat)
    (hα : IsMinNormLinMapDualSol S X y ν hν αhat) :
    αhat ⬝ᵥ y = Seminorm.coordDual ν hν (Sᵀ *ᵥ βhat) ∧
      (Xᵀ *ᵥ αhat) ⬝ᵥ (Sᵀ *ᵥ βhat) = Seminorm.coordDual ν hν (Sᵀ *ᵥ βhat) := by
  obtain ⟨hX, hβ_min⟩ := (isMinNormLinMapInterpolator_iff).mp hβ
  obtain ⟨β₀, α₀, hβ₀, hα₀, hgap₀⟩ :=
    exists_minNormLinMapInterpolator_and_dualSol S X y ν hν ⟨βhat, hX⟩
  have h1 : αhat ⬝ᵥ y = Seminorm.coordDual ν hν (Sᵀ *ᵥ βhat) :=
    (le_antisymm (((isMinNormLinMapDualSol_iff).mp hα₀).2 αhat ((isMinNormLinMapDualSol_iff).mp
      hα).1) (((isMinNormLinMapDualSol_iff).mp hα).2 α₀ ((isMinNormLinMapDualSol_iff).mp
      hα₀).1)).trans <| hgap₀.symm.trans (le_antisymm (((isMinNormLinMapInterpolator_iff).mp
      hβ₀).2 βhat hX) (hβ_min β₀ ((isMinNormLinMapInterpolator_iff).mp hβ₀).1))
  exact ⟨h1, by rw [← dotProduct_mulVec_comm X αhat, hX, h1]⟩

/-- Existence of an `ℓ^∞`-minimal dual solution `αmin` for the linear-map problem. -/
theorem exists_min_lInfCoord_linMapDualSol {m p d : Type*} [Fintype m] [Fintype p] [Fintype d]
    (S : Matrix p d ℝ) (X : Matrix m d ℝ) (y : m → ℝ) (ν : Seminorm ℝ (d → ℝ))
    (hν : ν.IsDefinite) (hfeas : ∃ β₀ : p → ℝ, X *ᵥ (Sᵀ *ᵥ β₀) = y) (hy : y ≠ 0) :
    ∃ αmin : m → ℝ, IsMinNormLinMapDualSol S X y ν hν αmin ∧ 0 < Seminorm.lInfCoord m αmin ∧
      ∀ α : m → ℝ, IsMinNormLinMapDualSol S X y ν hν α →
        Seminorm.lInfCoord m αmin ≤ Seminorm.lInfCoord m α := by
  obtain ⟨_, α₀, _, hα₀, _⟩ := exists_minNormLinMapInterpolator_and_dualSol S X y ν hν hfeas
  have hD_closed : IsClosed {α : m → ℝ | IsMinNormLinMapDualSol S X y ν hν α} := by
    simp_rw [isMinNormLinMapDualSol_iff, Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_iInter fun β ↦ isClosed_le ((continuous_dotProduct_const (Sᵀ *ᵥ β)).comp
      (continuous_mulVec Xᵀ)).abs continuous_const).inter (isClosed_iInter fun γ ↦ isClosed_iInter
        fun _ ↦ isClosed_le continuous_const (continuous_dotProduct_const y))
  obtain ⟨αmin, hαmin_mem, hαmin_min⟩ := ((Seminorm.isCompact_closedBall_of_isDefinite
      (Seminorm.isDefinite_lInfCoord m) _).inter_left hD_closed).exists_isMinOn
    ⟨α₀, hα₀, (le_rfl : Seminorm.lInfCoord m α₀ ≤ Seminorm.lInfCoord m α₀)⟩
    (continuous_of_isDefinite (Seminorm.isDefinite_lInfCoord m)).continuousOn
  exact ⟨αmin, hαmin_mem.1, (Seminorm.isDefinite_lInfCoord m).pos_of_ne_zero
    (linMapDual_ne_zero hν hy hαmin_mem.1), fun α hα ↦ (le_total (Seminorm.lInfCoord m α) _).elim
      (fun hle ↦ hαmin_min ⟨hα, hle⟩) (fun hge ↦ hαmin_mem.2.trans hge)⟩

/-- Sufficient condition for `advRiskLinMap S X y δ ν` minimization. -/
theorem isMinOn_advRiskLinMap_of_dualSol_mul_le {m p d : Type*} [Fintype m] [Fintype p] [Fintype d]
    {S : Matrix p d ℝ} {X : Matrix m d ℝ} {y : m → ℝ} {ν : Seminorm ℝ (d → ℝ)} {hν : ν.IsDefinite}
    {βhat : p → ℝ} {αhat : m → ℝ} (hβ : IsMinNormLinMapInterpolator S X y ν hν βhat)
    (hα : IsMinNormLinMapDualSol S X y ν hν αhat) {δ : ℝ} (hδ : 0 ≤ δ)
    (hle : (Fintype.card m : ℝ) * Seminorm.lInfCoord m αhat * δ ≤ 1) :
    IsMinOn (advRiskLinMap S X y δ ν) Set.univ βhat := by
  by_cases hm : IsEmpty m
  · intro β _; simp [advRiskLinMap_apply]
  have : Nonempty m := not_isEmpty_iff.mp hm
  let n : ℝ := Fintype.card m; have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨hX, _⟩ := (isMinNormLinMapInterpolator_iff).mp hβ
  intro β _; change advRiskLinMap S X y δ ν βhat ≤ advRiskLinMap S X y δ ν β
  rw [advRiskLinMap_interpolator_eq S X hδ ν hν hX,
    advtraining_closeform_proj_linmap S X y hδ ν hν β]
  let a : m → ℝ := fun i ↦ |y i - X i ⬝ᵥ (Sᵀ *ᵥ β)| + δ * Seminorm.coordDual ν hν (Sᵀ *ᵥ β)
  have hres_ge : -(n * δ * ((Xᵀ *ᵥ αhat) ⬝ᵥ (Sᵀ *ᵥ (β - βhat)))) ≤
      ∑ i : m, |y i - X i ⬝ᵥ (Sᵀ *ᵥ β)| := by
    rw [← dotProduct_mulVec_comm X αhat, Matrix.mulVec_sub, Matrix.mulVec_sub, hX, ← neg_sub y,
      dotProduct_neg, mul_neg, neg_neg]
    have hdot : αhat ⬝ᵥ (y - X *ᵥ (Sᵀ *ᵥ β)) ≤
        Seminorm.lInfCoord m αhat * ∑ i : m, |y i - X i ⬝ᵥ (Sᵀ *ᵥ β)| :=
      ((le_abs_self _).trans (Seminorm.abs_dotProduct_le_lInfCoord_mul_l1Coord αhat _)).trans_eq
        (congrArg (Seminorm.lInfCoord m αhat * ·) (Seminorm.l1Coord_apply m _))
    dsimp only [n]
    nlinarith [(Finset.sum_nonneg fun _ _ ↦ abs_nonneg _ :
      0 ≤ ∑ i : m, |y i - X i ⬝ᵥ (Sᵀ *ᵥ β)|), mul_nonneg (Nat.cast_nonneg (Fintype.card m)) hδ]
  have hsum_ge : n * (δ * Seminorm.coordDual ν hν (Sᵀ *ᵥ βhat)) ≤ ∑ i : m, a i := by
    simp only [a, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hsub : Seminorm.coordDual ν hν (Sᵀ *ᵥ βhat) + (Xᵀ *ᵥ αhat) ⬝ᵥ (Sᵀ *ᵥ (β - βhat)) ≤
        Seminorm.coordDual ν hν (Sᵀ *ᵥ β) := by
      rw [Matrix.mulVec_sub, dotProduct_sub, (linMap_kkt_dot_eq hβ hα).2]
      linarith [(le_abs_self _).trans (((isMinNormLinMapDualSol_iff).mp hα).1 β)]
    linarith [mul_le_mul_of_nonneg_left hsub (mul_nonneg hn_pos.le hδ)]
  have hsq := (pow_le_pow_left₀ (by positivity) hsum_ge 2).trans
    (by simpa [n] using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := a))
  exact (le_inv_mul_iff₀ hn_pos).mpr <| le_of_mul_le_mul_left (hsq.trans_eq' (by ring)) hn_pos

/-- **Main linear-map threshold equivalence (`thm:dual-minnormsol-linmap`, repaired)**. -/
theorem isMinOn_advRiskLinMap_minNormInterpolator_iff {m p d : Type*} [Fintype m] [Fintype p]
    [Fintype d] [Nonempty m] {S : Matrix p d ℝ} {X : Matrix m d ℝ} {y : m → ℝ} (hy : y ≠ 0)
    {ν : Seminorm ℝ (d → ℝ)} (hν : ν.IsDefinite)
    {βhat : p → ℝ} (hβ : IsMinNormLinMapInterpolator S X y ν hν βhat)
    {αmin : m → ℝ} (hα : IsMinNormLinMapDualSol S X y ν hν αmin)
    (hmin : ∀ α : m → ℝ, IsMinNormLinMapDualSol S X y ν hν α →
      Seminorm.lInfCoord m αmin ≤ Seminorm.lInfCoord m α) {δ : ℝ} (hδ : 0 < δ) :
    IsMinOn (advRiskLinMap S X y δ ν) Set.univ βhat ↔
      δ ≤ ((Fintype.card m : ℝ) * Seminorm.lInfCoord m αmin)⁻¹ := by
  let n : ℝ := Fintype.card m; have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hnd_pos : 0 < n * Seminorm.lInfCoord m αmin := mul_pos hn_pos
    ((Seminorm.isDefinite_lInfCoord m).pos_of_ne_zero (linMapDual_ne_zero hν hy hα))
  refine ⟨fun hmin_risk ↦ ?_, fun hle_inv ↦ isMinOn_advRiskLinMap_of_dualSol_mul_le hβ hα hδ.le <|
    (mul_le_mul_of_nonneg_left hle_inv hnd_pos.le).trans_eq (mul_inv_cancel₀ hnd_pos.ne')⟩
  obtain ⟨hX, _⟩ := (isMinNormLinMapInterpolator_iff).mp hβ; let θhat : d → ℝ := Sᵀ *ᵥ βhat
  have hθ_pos : 0 < Seminorm.coordDual ν hν θhat := (Seminorm.isDefinite_coordDual
    hν).pos_of_ne_zero fun h0 ↦ hy (by simpa [θhat, h0] using hX.symm)
  have hdir (h₀ : p → ℝ) : ∃ u ∈ Seminorm.dualSubgrad ν hν θhat,
      0 ≤ n⁻¹ * ∑ i : m, |(X *ᵥ (Sᵀ *ᵥ h₀)) i| + δ * (u ⬝ᵥ (Sᵀ *ᵥ h₀)) := by
    refine directional_dualSubgrad_lower_bound hν hδ hθ_pos (Sᵀ *ᵥ h₀) fun t ht ↦ ?_
    have hrisk : advRiskLinMap S X y δ ν βhat ≤ _ := hmin_risk (Set.mem_univ (βhat + t • h₀))
    have hstep_eq (i : m) :
        |y i - X i ⬝ᵥ (Sᵀ *ᵥ (βhat + t • h₀))| = t * |(X *ᵥ (Sᵀ *ᵥ h₀)) i| := by
      have hb : X i ⬝ᵥ θhat = y i := congrFun hX i
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul, hb,
        sub_add_cancel_left, abs_neg, abs_mul, abs_of_pos ht]; rfl
    rw [advRiskLinMap_interpolator_eq S X hδ.le ν hν hX,
      advtraining_closeform_proj_linmap S X y hδ.le ν hν] at hrisk
    simp_rw [hstep_eq] at hrisk; rwa [Matrix.mulVec_add, Matrix.mulVec_smul] at hrisk
  obtain ⟨ρ, u, hρ_mem, hu_mem, hzero⟩ := separation_dualSubgrad_core S X hν θhat hdir
  let α : m → ℝ := -(n * δ)⁻¹ • ρ
  have hSα : S *ᵥ (Xᵀ *ᵥ α) = S *ᵥ u := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul] at hzero
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul, neg_smul, mul_inv, mul_comm n⁻¹ δ⁻¹, mul_smul,
      eq_neg_of_add_eq_zero_left hzero, smul_neg, neg_neg, smul_smul, inv_mul_cancel₀ hδ.ne',
      one_smul]
  obtain ⟨hu_norm, hu_dot⟩ := (Seminorm.mem_dualSubgrad_iff ν hν θhat u).mp hu_mem
  have hα_dual : IsMinNormLinMapDualSol S X y ν hν α := (isMinNormLinMapDualSol_iff).mpr
    ⟨(linMapDualConstraint_iff_exists S X ν hν α).mpr ⟨u, hu_norm, hSα.symm⟩, fun γ hγ ↦ by
      nth_rw 1 [← hX]; rw [dotProduct_mulVec_comm X γ, ← hX, dotProduct_mulVec_comm X α,
        dotProduct_comm (Xᵀ *ᵥ α), ← dotProduct_mulVec_comm S βhat (Xᵀ *ᵥ α),
        dotProduct_comm βhat, hSα, ← dotProduct_comm βhat, dotProduct_mulVec_comm S βhat u,
        dotProduct_comm _ u, hu_dot]
      exact (le_abs_self _).trans (hγ βhat)⟩
  have hα_bd : Seminorm.lInfCoord m αmin ≤ (n * δ)⁻¹ := (hmin α hα_dual).trans <| by
    rw [map_smul_eq_mul, norm_neg, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) hρ_mem
  exact (le_inv_comm₀ hδ hnd_pos).mpr
    ((mul_le_mul_of_nonneg_left hα_bd hn_pos.le).trans_eq (by field_simp [hn_pos.ne', hδ.ne']))

/-- `ℓ²` full-row-rank `S` corollary of `thm:dual-minnormsol-linmap` (`main.tex:750-753`). -/
theorem isMinOn_advRiskLinMap_l2_minNormInterpolator_iff {m p d : Type*} [Fintype m] [Fintype p]
    [Fintype d] [DecidableEq p] [Nonempty m] {S : Matrix p d ℝ} {X : Matrix m d ℝ}
    {y : m → ℝ} (hy : y ≠ 0) (hSS : (S * Sᵀ).det ≠ 0) {βhat : p → ℝ}
    (hβ : IsMinNormLinMapInterpolator S X y (Seminorm.l2Coord d)
      (Seminorm.isDefinite_l2Coord d) βhat)
    {αmin : m → ℝ}
    (hα : IsMinNormDualSol (X * (Sᵀ * (S * Sᵀ)⁻¹ * S)) y (Seminorm.l2Coord d) αmin)
    (hmin : ∀ α : m → ℝ,
      IsMinNormDualSol (X * (Sᵀ * (S * Sᵀ)⁻¹ * S)) y (Seminorm.l2Coord d) α →
      Seminorm.lInfCoord m αmin ≤ Seminorm.lInfCoord m α) {δ : ℝ} (hδ : 0 < δ) :
    IsMinOn (advRiskLinMap S X y δ (Seminorm.l2Coord d)) Set.univ βhat ↔
      δ ≤ ((Fintype.card m : ℝ) * Seminorm.lInfCoord m αmin)⁻¹ := by
  let P : Matrix d d ℝ := Sᵀ * (S * Sᵀ)⁻¹ * S
  have hdual_iff (α : m → ℝ) :
      IsMinNormLinMapDualSol S X y (Seminorm.l2Coord d) (Seminorm.isDefinite_l2Coord d) α ↔
        IsMinNormDualSol (X * P) y (Seminorm.l2Coord d) α := by
    simp_rw [isMinNormLinMapDualSol_iff, isMinNormDualSol_iff, linMapDualConstraint_l2_iff S X hSS,
      show ∀ γ : m → ℝ, (X * P)ᵀ *ᵥ γ = P *ᵥ (Xᵀ *ᵥ γ) from fun γ ↦ by
        rw [transpose_mul, proj_transpose_eq S, ← Matrix.mulVec_mulVec]]; rfl
  exact isMinOn_advRiskLinMap_minNormInterpolator_iff hy (Seminorm.isDefinite_l2Coord d) hβ
    ((hdual_iff αmin).mpr hα) (fun α hα' ↦ hmin α ((hdual_iff α).mp hα')) hδ

end LinearMaps

private lemma isMinNormLinMapInterpolator_one_iff {m p : Type*} [Fintype p] [DecidableEq p]
    {X : Matrix m p ℝ} {y : m → ℝ} {ν : Seminorm ℝ (p → ℝ)} {hν : ν.IsDefinite} {β : p → ℝ} :
    IsMinNormLinMapInterpolator (1 : Matrix p p ℝ) X y ν hν β ↔
      IsMinNormInterpolator X y ν hν β := by
  simp [isMinNormLinMapInterpolator_iff, isMinNormInterpolator_iff]

private lemma isMinNormLinMapDualSol_one_iff {m p : Type*} [Fintype m] [Fintype p] [DecidableEq p]
    {X : Matrix m p ℝ} {y : m → ℝ} {ν : Seminorm ℝ (p → ℝ)} (hν : ν.IsDefinite) {α : m → ℝ} :
    IsMinNormLinMapDualSol (1 : Matrix p p ℝ) X y ν hν α ↔ IsMinNormDualSol X y ν α := by
  have hbd (γ : m → ℝ) : (∀ β : p → ℝ, |(Xᵀ *ᵥ γ) ⬝ᵥ β| ≤ Seminorm.coordDual ν hν β) ↔
      ν (Xᵀ *ᵥ γ) ≤ 1 := by simpa only [one_mul, Seminorm.coordDual_coordDual] using
    (Seminorm.coordDual_le_iff_forall (Seminorm.isDefinite_coordDual hν) zero_le_one
      (v := Xᵀ *ᵥ γ)).symm
  simp [isMinNormLinMapDualSol_iff, isMinNormDualSol_iff, hbd]

private lemma advRiskLinMap_one_eq {m p : Type*} [Fintype m] [Fintype p] [DecidableEq p]
    (X : Matrix m p ℝ) (y : m → ℝ) (δ : ℝ) (ν : Seminorm ℝ (p → ℝ)) :
    advRiskLinMap (1 : Matrix p p ℝ) X y δ ν = advRisk X y δ ν := by
  ext β; rw [advRiskLinMap_eq_advRisk, Matrix.transpose_one, Matrix.one_mulVec]

/-! ### Section 2: Dual equivalence (`thm:dual-equivalence`, `main.tex:617-629`) -/

section DualEquivalence

/-- Under full row rank `X.rank = Fintype.card m`, `X *ᵥ β = y` is always feasible. -/
theorem exists_mulVec_eq_of_rank_eq {m p : Type*} [Fintype m] [Fintype p]
    (X : Matrix m p ℝ) (hfull : X.rank = Fintype.card m) (y : m → ℝ) :
    ∃ β : p → ℝ, X *ᵥ β = y := Matrix.mulVec_surjective_iff_rank_eq_card.mpr hfull y

/-- Weak duality between `X *ᵥ β = y` and `ν (Xᵀ *ᵥ α) ≤ 1`. -/
theorem weak_duality_minNorm {m p : Type*} [Fintype m] [Fintype p]
    {X : Matrix m p ℝ} {y : m → ℝ} {ν : Seminorm ℝ (p → ℝ)} (hν : ν.IsDefinite)
    {β : p → ℝ} {α : m → ℝ} (hβ : X *ᵥ β = y) (hα : ν (Xᵀ *ᵥ α) ≤ 1) :
    α ⬝ᵥ y ≤ Seminorm.coordDual ν hν β :=
  hβ ▸ dotProduct_mulVec_comm X α β ▸ dot_le_coordDual hν hα β

/-- **Strong duality (`thm:dual-equivalence`)**: existence of primal-dual optimal interpolators
with zero duality gap `coordDual ν hν βhat = αhat ⬝ᵥ y`. -/
theorem exists_minNormInterpolator_and_dualSol {m p : Type*} [Fintype m] [Fintype p]
    {X : Matrix m p ℝ} {y : m → ℝ} {ν : Seminorm ℝ (p → ℝ)} (hν : ν.IsDefinite)
    (hfeas : ∃ β₀ : p → ℝ, X *ᵥ β₀ = y) :
    ∃ (βhat : p → ℝ) (αhat : m → ℝ), IsMinNormInterpolator X y ν hν βhat ∧
      IsMinNormDualSol X y ν αhat ∧ Seminorm.coordDual ν hν βhat = αhat ⬝ᵥ y := by
  classical
  obtain ⟨βhat, αhat, hβ, hα, hgap⟩ := exists_minNormLinMapInterpolator_and_dualSol
    (1 : Matrix p p ℝ) X y ν hν (by simpa using hfeas)
  exact ⟨βhat, αhat, isMinNormLinMapInterpolator_one_iff.mp hβ,
    (isMinNormLinMapDualSol_one_iff hν).mp hα, by simpa using hgap⟩

/-- Minimax identity (`eq:dual_minnorm`). -/
theorem dual_minNorm_sInf_eq_sSup {m p : Type*} [Fintype m] [Fintype p]
    {X : Matrix m p ℝ} {y : m → ℝ} {ν : Seminorm ℝ (p → ℝ)} (hν : ν.IsDefinite)
    (hfeas : ∃ β₀ : p → ℝ, X *ᵥ β₀ = y) :
    sInf (Seminorm.coordDual ν hν '' {β : p → ℝ | X *ᵥ β = y}) =
      sSup ((fun α : m → ℝ ↦ α ⬝ᵥ y) '' {α | ν (Xᵀ *ᵥ α) ≤ 1}) := by
  obtain ⟨βhat, αhat, hβ, hα, hgap⟩ := exists_minNormInterpolator_and_dualSol hν hfeas
  have hL : IsLeast (Seminorm.coordDual ν hν '' {β : p → ℝ | X *ᵥ β = y})
      (Seminorm.coordDual ν hν βhat) := ⟨⟨βhat, ((isMinNormInterpolator_iff).mp hβ).1, rfl⟩,
        fun _ ⟨w, hw, e⟩ ↦ e ▸ ((isMinNormInterpolator_iff).mp hβ).2 w hw⟩
  have hG : IsGreatest ((fun α : m → ℝ ↦ α ⬝ᵥ y) '' {α | ν (Xᵀ *ᵥ α) ≤ 1}) (αhat ⬝ᵥ y) :=
    ⟨⟨αhat, ((isMinNormDualSol_iff).mp hα).1, rfl⟩,
      fun _ ⟨γ, hγ, e⟩ ↦ e ▸ ((isMinNormDualSol_iff).mp hα).2 γ hγ⟩
  exact hL.csInf_eq.trans (hgap.trans hG.csSup_eq.symm)

/-- KKT optimality (`thm:dual-equivalence`). -/
theorem isMinNormInterpolator_and_dualSol_iff_mem_dualSubgrad {m p : Type*} [Fintype m] [Fintype p]
    {X : Matrix m p ℝ} {y : m → ℝ} {ν : Seminorm ℝ (p → ℝ)} (hν : ν.IsDefinite)
    (βhat : p → ℝ) (αhat : m → ℝ) :
    IsMinNormInterpolator X y ν hν βhat ∧ IsMinNormDualSol X y ν αhat ↔
      X *ᵥ βhat = y ∧ Xᵀ *ᵥ αhat ∈ Seminorm.dualSubgrad ν hν βhat := by
  classical
  refine ⟨fun ⟨hβ, hα⟩ ↦ ⟨((isMinNormInterpolator_iff).mp hβ).1,
      (Seminorm.mem_dualSubgrad_iff ν hν βhat _).mpr ⟨((isMinNormDualSol_iff).mp hα).1,
        by simpa using (linMap_kkt_dot_eq (isMinNormLinMapInterpolator_one_iff.mpr hβ)
          ((isMinNormLinMapDualSol_one_iff hν).mpr hα)).2⟩⟩, fun ⟨hX, hsub⟩ ↦ ?_⟩
  obtain ⟨hfeas, hdot⟩ := (Seminorm.mem_dualSubgrad_iff ν hν βhat (Xᵀ *ᵥ αhat)).mp hsub
  have hgap : αhat ⬝ᵥ y = Seminorm.coordDual ν hν βhat :=
    hX ▸ dotProduct_mulVec_comm X αhat βhat ▸ hdot
  exact ⟨(isMinNormInterpolator_iff).mpr ⟨hX, fun w hw ↦ hgap ▸ weak_duality_minNorm hν hw hfeas⟩,
    (isMinNormDualSol_iff).mpr ⟨hfeas, fun γ hγ ↦
      (weak_duality_minNorm hν hX hγ).trans_eq hgap.symm⟩⟩

end DualEquivalence

/-! ### Section 3: Adversarial radius threshold (`thm:dual-minnormsol`, `main.tex:222-255`) -/

section MinNormThreshold

/-- Existence of an `ℓ^∞`-minimal dual solution `αmin` with `0 < lInfCoord m αmin` when `y ≠ 0`.
-/
theorem exists_min_lInfCoord_dualSol {m p : Type*} [Fintype m] [Fintype p]
    {X : Matrix m p ℝ} {y : m → ℝ} {ν : Seminorm ℝ (p → ℝ)}
    (hfeas : ∃ β₀ : p → ℝ, X *ᵥ β₀ = y) (hy : y ≠ 0) (hν : ν.IsDefinite) :
    ∃ αmin : m → ℝ, IsMinNormDualSol X y ν αmin ∧ 0 < Seminorm.lInfCoord m αmin ∧
      ∀ α : m → ℝ, IsMinNormDualSol X y ν α →
        Seminorm.lInfCoord m αmin ≤ Seminorm.lInfCoord m α := by
  classical
  obtain ⟨αmin, hαmin, hpos, hmin⟩ := exists_min_lInfCoord_linMapDualSol
    (1 : Matrix p p ℝ) X y ν hν (by simpa using hfeas) hy
  exact ⟨αmin, (isMinNormLinMapDualSol_one_iff hν).mp hαmin, hpos,
    fun α hα ↦ hmin α ((isMinNormLinMapDualSol_one_iff hν).mpr hα)⟩

/-- **Sufficient condition (`thm:dual-minnormsol`, `←`)**. -/
theorem isMinOn_advRisk_of_dualSol_mul_le {m p : Type*} [Fintype m] [Fintype p]
    {X : Matrix m p ℝ} {y : m → ℝ} {ν : Seminorm ℝ (p → ℝ)} {hν : ν.IsDefinite}
    {βhat : p → ℝ} {αhat : m → ℝ} (hβ : IsMinNormInterpolator X y ν hν βhat)
    (hα : IsMinNormDualSol X y ν αhat) {δ : ℝ} (hδ : 0 ≤ δ)
    (hle : (Fintype.card m : ℝ) * Seminorm.lInfCoord m αhat * δ ≤ 1) :
    IsMinOn (advRisk X y δ ν) Set.univ βhat := by
  classical
  rw [← advRiskLinMap_one_eq X y δ ν]
  exact isMinOn_advRiskLinMap_of_dualSol_mul_le
    (isMinNormLinMapInterpolator_one_iff.mpr hβ) ((isMinNormLinMapDualSol_one_iff hν).mpr hα) hδ hle

/-- **Main equivalence (`thm:dual-minnormsol`, repaired for non-unique `αhat`, `y ≠ 0`, `0 < δ`)**.
-/
theorem isMinOn_advRisk_minNormInterpolator_iff {m p : Type*} [Fintype m] [Fintype p] [Nonempty m]
    {X : Matrix m p ℝ} {y : m → ℝ} (hy : y ≠ 0) {ν : Seminorm ℝ (p → ℝ)} (hν : ν.IsDefinite)
    {βhat : p → ℝ} (hβ : IsMinNormInterpolator X y ν hν βhat)
    {αmin : m → ℝ} (hα : IsMinNormDualSol X y ν αmin)
    (hmin : ∀ α : m → ℝ, IsMinNormDualSol X y ν α →
      Seminorm.lInfCoord m αmin ≤ Seminorm.lInfCoord m α) {δ : ℝ} (hδ : 0 < δ) :
    IsMinOn (advRisk X y δ ν) Set.univ βhat ↔
      δ ≤ ((Fintype.card m : ℝ) * Seminorm.lInfCoord m αmin)⁻¹ := by
  classical
  rw [← advRiskLinMap_one_eq X y δ ν]
  exact isMinOn_advRiskLinMap_minNormInterpolator_iff hy hν
    (isMinNormLinMapInterpolator_one_iff.mpr hβ) ((isMinNormLinMapDualSol_one_iff hν).mpr hα)
    (fun α hα' ↦ hmin α ((isMinNormLinMapDualSol_one_iff hν).mp hα')) hδ

/-- `Set.Ioc` interval form of `isMinOn_advRisk_minNormInterpolator_iff`. -/
theorem isMinOn_advRisk_minNormInterpolator_iff_mem_Ioc {m p : Type*} [Fintype m] [Fintype p]
    [Nonempty m] {X : Matrix m p ℝ} {y : m → ℝ} (hy : y ≠ 0) {ν : Seminorm ℝ (p → ℝ)}
    (hν : ν.IsDefinite) {βhat : p → ℝ} (hβ : IsMinNormInterpolator X y ν hν βhat)
    {αmin : m → ℝ} (hα : IsMinNormDualSol X y ν αmin)
    (hmin : ∀ α : m → ℝ, IsMinNormDualSol X y ν α →
      Seminorm.lInfCoord m αmin ≤ Seminorm.lInfCoord m α) {δ : ℝ} (hδ : 0 < δ) :
    IsMinOn (advRisk X y δ ν) Set.univ βhat ↔
      δ ∈ Set.Ioc 0 ((Fintype.card m : ℝ) * Seminorm.lInfCoord m αmin)⁻¹ :=
  (isMinOn_advRisk_minNormInterpolator_iff hy hν hβ hα hmin hδ).trans
    ⟨fun h ↦ ⟨hδ, h⟩, fun h ↦ h.2⟩

/-- Full-row-rank existence and threshold characterization (`thm:dual-minnormsol`). -/
theorem isMinOn_advRisk_minNormInterpolator_iff_of_rank_eq {m p : Type*} [Fintype m] [Fintype p]
    [Nonempty m] {X : Matrix m p ℝ} (hfull : X.rank = Fintype.card m) {y : m → ℝ} (hy : y ≠ 0)
    {ν : Seminorm ℝ (p → ℝ)} (hν : ν.IsDefinite) :
    ∃ (βhat : p → ℝ) (αmin : m → ℝ),
      IsMinNormInterpolator X y ν hν βhat ∧ IsMinNormDualSol X y ν αmin ∧
      (∀ α : m → ℝ, IsMinNormDualSol X y ν α →
        Seminorm.lInfCoord m αmin ≤ Seminorm.lInfCoord m α) ∧
      ∀ {δ : ℝ}, 0 < δ → (IsMinOn (advRisk X y δ ν) Set.univ βhat ↔
        δ ∈ Set.Ioc 0 ((Fintype.card m : ℝ) * Seminorm.lInfCoord m αmin)⁻¹) := by
  have hfeas := exists_mulVec_eq_of_rank_eq X hfull y
  obtain ⟨βhat, _, hβ, _, _⟩ := exists_minNormInterpolator_and_dualSol hν hfeas
  obtain ⟨αmin, hα, _, hmin⟩ := exists_min_lInfCoord_dualSol hfeas hy hν
  exact ⟨βhat, αmin, hβ, hα, hmin,
    fun {δ} hδ ↦ isMinOn_advRisk_minNormInterpolator_iff_mem_Ioc hy hν hβ hα hmin hδ⟩

/-- Edge case `δ = 0`: every interpolator `X *ᵥ β = y` minimizes `advRisk X y 0 ν`. -/
theorem isMinOn_advRisk_of_delta_zero {m p : Type*} [Fintype m] [Fintype p]
    {X : Matrix m p ℝ} {y : m → ℝ} (ν : Seminorm ℝ (p → ℝ)) (hν : ν.IsDefinite)
    {β : p → ℝ} (hβ : X *ᵥ β = y) : IsMinOn (advRisk X y 0 ν) Set.univ β := fun w _ ↦
  (advRisk_nonneg X y le_rfl ν hν w).trans_eq' <| by
    rw [advtraining_closeform X y le_rfl ν hν β]
    simp [fun i ↦ show y i - X i ⬝ᵥ β = 0 from sub_eq_zero.mpr (congrFun hβ i).symm]

/-- Edge case `y = 0`: the zero vector `0` minimizes `advRisk X 0 δ ν` for every `δ ≥ 0`. -/
theorem isMinOn_advRisk_of_y_zero {m p : Type*} [Fintype m] [Fintype p]
    (X : Matrix m p ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (ν : Seminorm ℝ (p → ℝ)) (hν : ν.IsDefinite) :
    IsMinOn (advRisk X 0 δ ν) Set.univ (0 : p → ℝ) := fun w _ ↦
  le_trans (by rw [advtraining_closeform X 0 hδ ν hν 0]; simp) (advRisk_nonneg X 0 hδ ν hν w)

end MinNormThreshold

/-! ### Section 4: Robustness gap ratio (`thm:robustness-gap-ratio`, `main.tex:270-277`) -/

private lemma dualSol_lInf_pos {m p : Type*} [Fintype m]
    {X : Matrix m p ℝ} {y : m → ℝ} (hy : y ≠ 0) {ν : Seminorm ℝ (p → ℝ)}
    {αhat : m → ℝ} (hα : IsMinNormDualSol X y ν αhat) : 0 < Seminorm.lInfCoord m αhat :=
  (Seminorm.isDefinite_lInfCoord m).pos_of_ne_zero
    (ne_zero_of_max_dot hy ((isMinNormDualSol_iff).mp hα).2)

section RobustnessGap

/-- **Population adversarial risk sandwich (`eq:ineq_robustness_gap`, `main.tex:643-649`)**. -/
theorem popAdvRisk_bounds {p : Type*} [Fintype p]
    (μ : Measure ((p → ℝ) × ℝ)) [IsProbabilityMeasure μ]
    (ν : Seminorm ℝ (p → ℝ)) (hν : ν.IsDefinite) {δ : ℝ} (hδ : 0 ≤ δ) (β : p → ℝ)
    (hInt : Integrable (fun xy : (p → ℝ) × ℝ ↦ (xy.2 - xy.1 ⬝ᵥ β) ^ 2) μ) :
    popRisk μ β + (δ * Seminorm.coordDual ν hν β) ^ 2 ≤ popAdvRisk μ δ ν β ∧
      popAdvRisk μ δ ν β ≤ (Real.sqrt (popRisk μ β) + δ * Seminorm.coordDual ν hν β) ^ 2 ∧
      Real.sqrt (popAdvRisk μ δ ν β) - Real.sqrt (popRisk μ β) ≤ δ * Seminorm.coordDual ν hν β ∧
      δ * Seminorm.coordDual ν hν β ≤ Real.sqrt (popAdvRisk μ δ ν β - popRisk μ β) := by
  let r : (p → ℝ) × ℝ → ℝ := fun xy ↦ xy.2 - xy.1 ⬝ᵥ β; let c := δ * Seminorm.coordDual ν hν β
  have hc_nn : 0 ≤ c := mul_nonneg hδ (apply_nonneg _ _)
  have hpop_nn : 0 ≤ popRisk μ β := popRisk_apply μ β ▸ integral_nonneg fun _ ↦ sq_nonneg _
  have habs_int : Integrable (fun xy ↦ |r xy|) μ := ((integrable_const (1 : ℝ)).add hInt).mono'
    ((Real.continuous_sqrt.comp_aestronglyMeasurable hInt.aestronglyMeasurable).congr
      (Filter.Eventually.of_forall fun xy ↦ Real.sqrt_sq_eq_abs (r xy)))
    (Filter.Eventually.of_forall fun xy ↦ by
      rw [Real.norm_of_nonneg (abs_nonneg _), Pi.add_apply]
      nlinarith [sq_nonneg (|r xy| - 1), sq_abs (r xy)])
  let a : ℝ := ∫ xy, |r xy| ∂μ; have ha_nn : 0 ≤ a := integral_nonneg fun _ ↦ abs_nonneg _
  have hint_lin (b c₀ : ℝ) :
      ∫ xy, (r xy ^ 2 + b * |r xy| + c₀) ∂μ = popRisk μ β + b * a + c₀ := by
    have hr : Integrable (fun xy ↦ r xy ^ 2) μ := hInt
    have h1 : ∫ xy, (r xy ^ 2 + b * |r xy| + c₀) ∂μ =
        (∫ xy, (r xy ^ 2 + b * |r xy|) ∂μ) + ∫ _xy : (p → ℝ) × ℝ, c₀ ∂μ :=
      integral_add (hr.add (habs_int.const_mul b)) (integrable_const c₀)
    rw [h1, integral_add hr (habs_int.const_mul b), integral_const_mul, integral_const,
      smul_eq_mul, MeasureTheory.probReal_univ, one_mul, popRisk_apply]
  have ha_le : a ≤ Real.sqrt (popRisk μ β) := Real.le_sqrt_of_sq_le <| by
    linarith [(hint_lin (-(2 * a)) (a ^ 2)).symm.trans_ge (integral_nonneg fun xy ↦
      (sq_nonneg (|r xy| - a)).trans_eq (by rw [← sq_abs (r xy)]; ring))]
  have hpopAdv : popAdvRisk μ δ ν β = popRisk μ β + 2 * c * a + c ^ 2 := by
    rw [popAdvRisk_eq_integral μ hδ ν hν β]; simp_rw [add_sq, sq_abs]
    convert hint_lin (2 * c) (c ^ 2) using 2; ext xy; ring
  have h2 : popAdvRisk μ δ ν β ≤ (Real.sqrt (popRisk μ β) + c) ^ 2 := by
    rw [hpopAdv, add_sq, Real.sq_sqrt hpop_nn]; nlinarith
  exact ⟨by rw [hpopAdv]; nlinarith, h2, sub_le_iff_le_add'.mpr ((Real.sqrt_le_sqrt h2).trans_eq
    (Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) hc_nn))),
    Real.le_sqrt_of_sq_le (by rw [hpopAdv]; nlinarith)⟩

/-- **Robustness gap ratio (`thm:robustness-gap-ratio`)**. -/
theorem robustness_gap_ratio {m p : Type*} [Fintype m] [Fintype p] [Nonempty m]
    (μ : Measure ((p → ℝ) × ℝ)) [IsProbabilityMeasure μ]
    (X : Matrix m p ℝ) (y : m → ℝ) (ν : Seminorm ℝ (p → ℝ)) (hν : ν.IsDefinite)
    {βhat : p → ℝ} (hX : X *ᵥ βhat = y)
    (hInt : Integrable (fun xy : (p → ℝ) × ℝ ↦ (xy.2 - xy.1 ⬝ᵥ βhat) ^ 2) μ)
    {δtest δbar : ℝ} (hδtest : 0 ≤ δtest) (hδbar : 0 < δbar) :
    Real.sqrt (popAdvRisk μ δtest ν βhat) - Real.sqrt (popRisk μ βhat) ≤
      (δtest / δbar) * Real.sqrt (advRisk X y δbar ν βhat) := by
  rw [advRisk_interpolator_eq X hδbar.le ν hν hX, Real.sqrt_sq (mul_nonneg hδbar.le
    (apply_nonneg _ _)), show (δtest / δbar) * (δbar * Seminorm.coordDual ν hν βhat) =
    δtest * Seminorm.coordDual ν hν βhat by field_simp [hδbar.ne']]
  exact (popAdvRisk_bounds μ ν hν hδtest βhat hInt).2.2.1

/-- Specialized `thm:robustness-gap-ratio` at `δbar = (Fintype.card m * lInfCoord m αhat)⁻¹`. -/
theorem robustness_gap_ratio_of_minNorm {m p : Type*} [Fintype m] [Fintype p] [Nonempty m]
    (μ : Measure ((p → ℝ) × ℝ)) [IsProbabilityMeasure μ]
    {X : Matrix m p ℝ} {y : m → ℝ} (hy : y ≠ 0)
    (ν : Seminorm ℝ (p → ℝ)) (hν : ν.IsDefinite)
    {βhat : p → ℝ} (hβ : IsMinNormInterpolator X y ν hν βhat)
    {αhat : m → ℝ} (hα : IsMinNormDualSol X y ν αhat)
    (hInt : Integrable (fun xy : (p → ℝ) × ℝ ↦ (xy.2 - xy.1 ⬝ᵥ βhat) ^ 2) μ)
    {δtest : ℝ} (hδtest : 0 ≤ δtest) :
    let δbar : ℝ := ((Fintype.card m : ℝ) * Seminorm.lInfCoord m αhat)⁻¹
    Real.sqrt (popAdvRisk μ δtest ν βhat) - Real.sqrt (popRisk μ βhat) ≤
      (δtest / δbar) * Real.sqrt (advRisk X y δbar ν βhat) :=
  robustness_gap_ratio μ X y ν hν ((isMinNormInterpolator_iff).mp hβ).1 hInt hδtest
    (inv_pos.mpr (mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (dualSol_lInf_pos hy hα)))

/-- Full-row-rank existence version of `robustness_gap_ratio_of_minNorm`
(`thm:robustness-gap-ratio`). -/
theorem exists_minNormInterpolator_robustness_gap_ratio {m p : Type*} [Fintype m] [Fintype p]
    [Nonempty m] (μ : Measure ((p → ℝ) × ℝ)) [IsProbabilityMeasure μ]
    {X : Matrix m p ℝ} (hfull : X.rank = Fintype.card m) {y : m → ℝ} (hy : y ≠ 0)
    (ν : Seminorm ℝ (p → ℝ)) (hν : ν.IsDefinite)
    (hInt : ∀ β : p → ℝ, Integrable (fun xy : (p → ℝ) × ℝ ↦ (xy.2 - xy.1 ⬝ᵥ β) ^ 2) μ)
    {δtest : ℝ} (hδtest : 0 ≤ δtest) :
    ∃ (βhat : p → ℝ) (αhat : m → ℝ),
      IsMinNormInterpolator X y ν hν βhat ∧ IsMinNormDualSol X y ν αhat ∧
      let δbar : ℝ := ((Fintype.card m : ℝ) * Seminorm.lInfCoord m αhat)⁻¹
      Real.sqrt (popAdvRisk μ δtest ν βhat) - Real.sqrt (popRisk μ βhat) ≤
        (δtest / δbar) * Real.sqrt (advRisk X y δbar ν βhat) := by
  obtain ⟨βhat, αhat, hβ, hα, _⟩ :=
    exists_minNormInterpolator_and_dualSol hν (exists_mulVec_eq_of_rank_eq X hfull y)
  exact ⟨βhat, αhat, hβ, hα, robustness_gap_ratio_of_minNorm μ hy ν hν hβ hα (hInt βhat) hδtest⟩

/-- **Mismatched-norm robustness gap ratio (`thm:robustness-gap-ratio-l2-linf`)**. -/
theorem robustness_gap_ratio_l2_linf {m p : Type*} [Fintype m] [Fintype p] [Nonempty m]
    (μ : Measure ((p → ℝ) × ℝ)) [IsProbabilityMeasure μ]
    (X : Matrix m p ℝ) (y : m → ℝ) {βhat : p → ℝ} (hX : X *ᵥ βhat = y)
    (hInt : Integrable (fun xy : (p → ℝ) × ℝ ↦ (xy.2 - xy.1 ⬝ᵥ βhat) ^ 2) μ)
    {δtest δbar : ℝ} (hδtest : 0 ≤ δtest) (hδbar : 0 < δbar) :
    Real.sqrt (popAdvRisk μ δtest (Seminorm.lInfCoord p) βhat) - Real.sqrt (popRisk μ βhat) ≤
      Real.sqrt (Fintype.card p) * (δtest / δbar) *
        Real.sqrt (advRisk X y δbar (Seminorm.l2Coord p) βhat) := by
  have hbd := (popAdvRisk_bounds μ (Seminorm.lInfCoord p) (Seminorm.isDefinite_lInfCoord p)
    hδtest βhat hInt).2.2.1
  rw [Seminorm.coordDual_lInfCoord p] at hbd
  rw [advRisk_interpolator_eq X hδbar.le (Seminorm.l2Coord p) (Seminorm.isDefinite_l2Coord p) hX,
    Seminorm.coordDual_l2Coord p, Real.sqrt_sq (mul_nonneg hδbar.le (apply_nonneg _ _)),
    show Real.sqrt (Fintype.card p) * (δtest / δbar) * (δbar * Seminorm.l2Coord p βhat) =
      δtest * (Real.sqrt (Fintype.card p) * Seminorm.l2Coord p βhat) by field_simp [hδbar.ne']]
  exact hbd.trans (mul_le_mul_of_nonneg_left (Seminorm.l1Coord_le_sqrt_card_mul_l2Coord _) hδtest)

end RobustnessGap

/-! ### Section 5: Bounds on `δbar` and interpolator norms (`sec:bounds_on_bardelta`) -/

section BoundsOnDeltaBar

private lemma coordDual_le_lInf_mul_l1 {m p : Type*} [Fintype m] [Fintype p]
    {X : Matrix m p ℝ} {y : m → ℝ} {ν : Seminorm ℝ (p → ℝ)} (hν : ν.IsDefinite)
    {βhat : p → ℝ} {αhat : m → ℝ} (hβ : IsMinNormInterpolator X y ν hν βhat)
    (hα : IsMinNormDualSol X y ν αhat) :
    Seminorm.coordDual ν hν βhat ≤
      Seminorm.lInfCoord m αhat * Seminorm.l1Coord m (X *ᵥ βhat) := by
  rw [← ((Seminorm.mem_dualSubgrad_iff ν hν βhat _).mp
    ((isMinNormInterpolator_and_dualSol_iff_mem_dualSubgrad hν βhat αhat).mp ⟨hβ, hα⟩).2).2,
    ← dotProduct_mulVec_comm]
  exact (le_abs_self _).trans (Seminorm.abs_dotProduct_le_lInfCoord_mul_l1Coord _ _)

private lemma inv_lInf_le_sqrt_card_mul_spectralNorm {m p : Type*} [Fintype m] [Fintype p]
    [DecidableEq p] {X : Matrix m p ℝ} (hfull : X.rank = Fintype.card m) {y : m → ℝ} (hy : y ≠ 0)
    (ν : Seminorm ℝ (p → ℝ)) (hν : ν.IsDefinite)
    (hl2_le : ∀ v : p → ℝ, Seminorm.l2Coord p v ≤ Seminorm.coordDual ν hν v)
    {αhat : m → ℝ} (hα : IsMinNormDualSol X y ν αhat) :
    (Seminorm.lInfCoord m αhat)⁻¹ ≤ Real.sqrt (Fintype.card m) * Matrix.spectralNorm X ∧
      (Seminorm.lInfCoord m αhat)⁻¹ ≤ Real.sqrt (Fintype.card p) * Matrix.spectralNorm X := by
  have hα_pos := dualSol_lInf_pos hy hα
  obtain ⟨βhat, _, hβ, _, _⟩ :=
    exists_minNormInterpolator_and_dualSol hν (exists_mulVec_eq_of_rank_eq X hfull y)
  have hβ_pos : 0 < Seminorm.coordDual ν hν βhat := (Seminorm.isDefinite_coordDual
    hν).pos_of_ne_zero fun h0 ↦ hy (by simpa [h0] using ((isMinNormInterpolator_iff).mp hβ).1.symm)
  have hmul := Matrix.norm_toEuclideanLin_le_spectralNorm X (WithLp.toLp 2 βhat)
  rw [norm_toEuclideanLin_toLp, ← l2Coord_eq_norm_toLp] at hmul
  have h2 : Seminorm.l1Coord m (X *ᵥ βhat) ≤
      Real.sqrt (Fintype.card m) * Matrix.spectralNorm X * Seminorm.coordDual ν hν βhat :=
    (Seminorm.l1Coord_le_sqrt_card_mul_l2Coord _).trans <| (mul_le_mul_of_nonneg_left (hmul.trans
      (mul_le_mul_of_nonneg_left (hl2_le βhat) (Matrix.spectralNorm_nonneg _)))
      (Real.sqrt_nonneg _)).trans_eq (by ring)
  have hup_m : (Seminorm.lInfCoord m αhat)⁻¹ ≤
      Real.sqrt (Fintype.card m) * Matrix.spectralNorm X := (inv_le_iff_one_le_mul₀' hα_pos).mpr <|
    le_of_mul_le_mul_right (by nlinarith [coordDual_le_lInf_mul_l1 hν hβ hα, hα_pos.le, h2]) hβ_pos
  exact ⟨hup_m, hup_m.trans <| mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt
    (Nat.cast_le.mpr (hfull ▸ Matrix.rank_le_card_width X))) (Matrix.spectralNorm_nonneg X)⟩

/-- General Rayleigh-type sandwich for `(lInfCoord m αhat)⁻¹` (`main.tex:688`). -/
theorem dualSol_inv_lInf_bounds {m p : Type*} [Fintype m] [Fintype p]
    {X : Matrix m p ℝ} {y : m → ℝ} (hy : y ≠ 0) {ν : Seminorm ℝ (p → ℝ)} (hν : ν.IsDefinite)
    {βhat : p → ℝ} (hβ : IsMinNormInterpolator X y ν hν βhat)
    {αhat : m → ℝ} (hα : IsMinNormDualSol X y ν αhat) :
    sInf ((fun u : m → ℝ ↦ ν (Xᵀ *ᵥ u) / Seminorm.lInfCoord m u) '' {u | u ≠ 0}) ≤
        (Seminorm.lInfCoord m αhat)⁻¹ ∧
      (Seminorm.lInfCoord m αhat)⁻¹ ≤
        sSup ((fun v : p → ℝ ↦
          Seminorm.l1Coord m (X *ᵥ v) / Seminorm.coordDual ν hν v) '' {v | v ≠ 0}) := by
  have hα_pos := dualSol_lInf_pos hy hα
  have hβ_ne : βhat ≠ 0 :=
    fun h0 ↦ hy (by simpa [h0] using ((isMinNormInterpolator_iff).mp hβ).1.symm)
  have hlow : BddBelow
      ((fun u : m → ℝ ↦ ν (Xᵀ *ᵥ u) / Seminorm.lInfCoord m u) '' {u | u ≠ 0}) :=
    ⟨0, fun _ ⟨_, _, e⟩ ↦ e ▸ div_nonneg (apply_nonneg _ _) (apply_nonneg _ _)⟩
  have hup : BddAbove ((fun v : p → ℝ ↦
      Seminorm.l1Coord m (X *ᵥ v) / Seminorm.coordDual ν hν v) '' {v | v ≠ 0}) :=
    ⟨∑ i : m, ν (X i), fun _ ⟨v, hv, e⟩ ↦ e ▸ (div_le_iff₀ ((Seminorm.isDefinite_coordDual
      hν).pos_of_ne_zero hv)).mpr (by
        rw [Seminorm.l1Coord_apply, Finset.sum_mul]
        exact Finset.sum_le_sum fun i _ ↦ Seminorm.abs_dotProduct_le_mul_coordDual ν hν (X i) v)⟩
  refine ⟨(csInf_le hlow ⟨αhat, fun h0 ↦ by simp [h0] at hα_pos, rfl⟩).trans <|
      (div_le_div_of_nonneg_right ((isMinNormDualSol_iff).mp hα).1 hα_pos.le).trans_eq (one_div _),
    (le_csSup hup ⟨βhat, hβ_ne, rfl⟩).trans' <| by
      rw [← one_div, div_le_div_iff₀ hα_pos ((Seminorm.isDefinite_coordDual hν).pos_of_ne_zero
        hβ_ne)]; linarith [coordDual_le_lInf_mul_l1 hν hβ hα]⟩

/-- `ℓ^∞`-attack specialization of `dualSol_inv_lInf_bounds` (`main.tex:692`). -/
theorem dualSol_inv_lInf_bounds_lInfCoord {m p : Type*} [Fintype m] [Fintype p]
    {X : Matrix m p ℝ} {y : m → ℝ} (hy : y ≠ 0)
    {βhat : p → ℝ} (hβ : IsMinNormInterpolator X y (Seminorm.lInfCoord p)
      (Seminorm.isDefinite_lInfCoord p) βhat)
    {αhat : m → ℝ} (hα : IsMinNormDualSol X y (Seminorm.lInfCoord p) αhat) :
    sInf ((fun u : m → ℝ ↦
        Seminorm.lInfCoord p (Xᵀ *ᵥ u) / Seminorm.lInfCoord m u) '' {u | u ≠ 0}) ≤
        (Seminorm.lInfCoord m αhat)⁻¹ ∧
      (Seminorm.lInfCoord m αhat)⁻¹ ≤
        sSup ((fun v : p → ℝ ↦
          Seminorm.l1Coord m (X *ᵥ v) / Seminorm.l1Coord p v) '' {v | v ≠ 0}) := by
  simpa only [Seminorm.coordDual_lInfCoord] using
    dualSol_inv_lInf_bounds hy (Seminorm.isDefinite_lInfCoord p) hβ hα

/-- Relation between `Xᵀ.minSingularValue` and `X.singularValue (Fintype.card m - 1)`. -/
theorem minSingularValue_transpose_eq_singularValue {m p : Type*} [Fintype m] [Fintype p]
    [DecidableEq m] [DecidableEq p] (X : Matrix m p ℝ) :
    Xᵀ.minSingularValue = X.singularValue (Fintype.card m - 1) := by
  rw [Matrix.minSingularValue_def, ← Matrix.singularValue_def, Matrix.singularValue_transpose]

private lemma minSingularValue_mul_lInf_le {m p : Type*} [Fintype m] [Fintype p]
    [DecidableEq m] (X : Matrix m p ℝ) (α : m → ℝ) :
    Xᵀ.minSingularValue * Seminorm.lInfCoord m α ≤ Seminorm.l2Coord p (Xᵀ *ᵥ α) := by
  classical
  have hcoer := Matrix.minSingularValue_mul_norm_le Xᵀ (WithLp.toLp 2 α)
  rw [norm_toEuclideanLin_toLp, ← l2Coord_eq_norm_toLp] at hcoer
  exact (mul_le_mul_of_nonneg_left (Seminorm.lInfCoord_le_l2Coord α)
    (Matrix.minSingularValue_nonneg Xᵀ)).trans hcoer

/-- **Singular-value bounds on `n * δbar = (lInfCoord m αhat)⁻¹` for `ℓ^∞`-attacks**
(`main.tex:699`). -/
theorem dualSol_inv_lInf_singularValue_bounds_linf {m p : Type*} [Fintype m] [Fintype p]
    [DecidableEq m] [DecidableEq p] [Nonempty p]
    {X : Matrix m p ℝ} (hfull : X.rank = Fintype.card m) {y : m → ℝ} (hy : y ≠ 0)
    {αhat : m → ℝ} (hα : IsMinNormDualSol X y (Seminorm.lInfCoord p) αhat) :
    (Real.sqrt (Fintype.card p))⁻¹ * Xᵀ.minSingularValue ≤ (Seminorm.lInfCoord m αhat)⁻¹ ∧
      (Seminorm.lInfCoord m αhat)⁻¹ ≤ Real.sqrt (Fintype.card m) * Matrix.spectralNorm X ∧
      (Seminorm.lInfCoord m αhat)⁻¹ ≤ Real.sqrt (Fintype.card p) * Matrix.spectralNorm X := by
  refine ⟨?_, inv_lInf_le_sqrt_card_mul_spectralNorm hfull hy (Seminorm.lInfCoord p)
    (Seminorm.isDefinite_lInfCoord p)
    (fun v ↦ by rw [Seminorm.coordDual_lInfCoord]; exact Seminorm.l2Coord_le_l1Coord v) hα⟩
  rw [inv_mul_le_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)), ← div_eq_mul_inv,
    le_div_iff₀ (dualSol_lInf_pos hy hα)]
  exact (minSingularValue_mul_lInf_le X αhat).trans <|
    (Seminorm.l2Coord_le_sqrt_card_mul_lInfCoord _).trans
      (mul_le_of_le_one_right (Real.sqrt_nonneg _) ((isMinNormDualSol_iff).mp hα).1)

/-- **Singular-value bounds on `n * δbar = (lInfCoord m αhat)⁻¹` for `ℓ²`-attacks**
(`main.tex:700`). -/
theorem dualSol_inv_lInf_singularValue_bounds_l2 {m p : Type*} [Fintype m] [Fintype p]
    [DecidableEq m] [DecidableEq p]
    {X : Matrix m p ℝ} (hfull : X.rank = Fintype.card m) {y : m → ℝ} (hy : y ≠ 0)
    {αhat : m → ℝ} (hα : IsMinNormDualSol X y (Seminorm.l2Coord p) αhat) :
    Xᵀ.minSingularValue ≤ (Seminorm.lInfCoord m αhat)⁻¹ ∧
      (Seminorm.lInfCoord m αhat)⁻¹ ≤ Real.sqrt (Fintype.card m) * Matrix.spectralNorm X ∧
      (Seminorm.lInfCoord m αhat)⁻¹ ≤ Real.sqrt (Fintype.card p) * Matrix.spectralNorm X :=
  ⟨((le_div_iff₀ (dualSol_lInf_pos hy hα)).mpr
      ((minSingularValue_mul_lInf_le X αhat).trans ((isMinNormDualSol_iff).mp hα).1)).trans_eq
      (one_div _),
    inv_lInf_le_sqrt_card_mul_spectralNorm hfull hy (Seminorm.l2Coord p)
      (Seminorm.isDefinite_l2Coord p) (fun v ↦ by rw [Seminorm.coordDual_l2Coord]) hα⟩

/-- Bound `δbar * coordDual ν hν βhat ≤ (Fintype.card m)⁻¹ * l1Coord m y` (`main.tex:705`). -/
theorem deltaBar_mul_minNorm_le {m p : Type*} [Fintype m] [Fintype p] [Nonempty m]
    {X : Matrix m p ℝ} {y : m → ℝ} (hy : y ≠ 0) {ν : Seminorm ℝ (p → ℝ)} (hν : ν.IsDefinite)
    {βhat : p → ℝ} (hβ : IsMinNormInterpolator X y ν hν βhat)
    {αhat : m → ℝ} (hα : IsMinNormDualSol X y ν αhat) :
    ((Fintype.card m : ℝ) * Seminorm.lInfCoord m αhat)⁻¹ * Seminorm.coordDual ν hν βhat ≤
      (Fintype.card m : ℝ)⁻¹ * Seminorm.l1Coord m y := by
  have hα_pos := dualSol_lInf_pos hy hα
  exact (mul_le_mul_of_nonneg_left (((isMinNormInterpolator_iff).mp hβ).1 ▸
    coordDual_le_lInf_mul_l1 hν hβ hα) (inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _)
      hα_pos.le))).trans_eq (by field_simp [hα_pos.ne'])

/-- Decomposition bound `coordDual ν hν βhat ≤ coordDual ν hν βstar + n⁻¹ * (‖e‖₁ / δbar)`
(`main.tex:719`). -/
theorem minNorm_le_true_plus_noise {m p : Type*} [Fintype m] [Fintype p] [Nonempty m]
    {X : Matrix m p ℝ} {y : m → ℝ} (hy : y ≠ 0) {ν : Seminorm ℝ (p → ℝ)} (hν : ν.IsDefinite)
    {βhat : p → ℝ} (hβ : IsMinNormInterpolator X y ν hν βhat)
    {αhat : m → ℝ} (hα : IsMinNormDualSol X y ν αhat)
    (βstar : p → ℝ) (e : m → ℝ) (hy_eq : y = X *ᵥ βstar + e) :
    let δbar : ℝ := ((Fintype.card m : ℝ) * Seminorm.lInfCoord m αhat)⁻¹
    Seminorm.coordDual ν hν βhat ≤
      Seminorm.coordDual ν hν βstar + (Fintype.card m : ℝ)⁻¹ * (Seminorm.l1Coord m e / δbar) := by
  classical
  intro δbar; have hn_pos : (0 : ℝ) < Fintype.card m := Nat.cast_pos.mpr Fintype.card_pos
  have hα_pos := dualSol_lInf_pos hy hα
  rw [(by simpa using (linMap_kkt_dot_eq (isMinNormLinMapInterpolator_one_iff.mpr hβ)
    ((isMinNormLinMapDualSol_one_iff hν).mpr hα)).1.symm :
      Seminorm.coordDual ν hν βhat = αhat ⬝ᵥ y), hy_eq, dotProduct_add,
    dotProduct_mulVec_comm X αhat βstar]
  exact add_le_add (dot_le_coordDual hν ((isMinNormDualSol_iff).mp hα).1 βstar)
    (((le_abs_self _).trans (Seminorm.abs_dotProduct_le_lInfCoord_mul_l1Coord αhat e)).trans_eq
      (by dsimp only [δbar]; field_simp [hn_pos.ne', hα_pos.ne']))

end BoundsOnDeltaBar

/-! ### Section 6: Concrete `Fin 2` / `Fin 3` non-vacuity witnesses -/

section Witnesses

/-- Concrete `Fin 2 × Fin 3` witness establishing joint satisfiability of full row rank, `y ≠ 0`,
primal-dual minimum-norm optimality, threshold `iff`, singular-value bounds, and robustness gap.
-/
theorem interpolators_finTwo_finThree_witness :
    let X : Matrix (Fin 2) (Fin 3) ℝ := !![1, 0, 0; 0, 2, 0]
    let y : Fin 2 → ℝ := ![3, 4]
    let βhat : Fin 3 → ℝ := ![3, 2, 0]
    let αmin : Fin 2 → ℝ := ![1, 1 / 2]
    let ν := Seminorm.lInfCoord (Fin 3)
    let μ : Measure ((Fin 3 → ℝ) × ℝ) := Measure.dirac (![1, 1, 1], 6)
    X.rank = Fintype.card (Fin 2) ∧ y ≠ 0 ∧
      IsMinNormInterpolator X y ν (Seminorm.isDefinite_lInfCoord (Fin 3)) βhat ∧
      IsMinNormDualSol X y ν αmin ∧
      (∀ α : Fin 2 → ℝ, IsMinNormDualSol X y ν α →
        Seminorm.lInfCoord (Fin 2) αmin ≤ Seminorm.lInfCoord (Fin 2) α) ∧
      ((Fintype.card (Fin 2) : ℝ) * Seminorm.lInfCoord (Fin 2) αmin)⁻¹ = 1 / 2 ∧
      IsMinOn (advRisk X y (1 / 2) ν) Set.univ βhat ∧ ¬ IsMinOn (advRisk X y 1 ν) Set.univ βhat ∧
      (Real.sqrt (Fintype.card (Fin 3)))⁻¹ * Xᵀ.minSingularValue ≤
        (Seminorm.lInfCoord (Fin 2) αmin)⁻¹ ∧
      (Seminorm.lInfCoord (Fin 2) αmin)⁻¹ ≤
        Real.sqrt (Fintype.card (Fin 2)) * Matrix.spectralNorm X ∧
      Real.sqrt (popAdvRisk μ (1 / 4) ν βhat) - Real.sqrt (popRisk μ βhat) =
        ((1 / 4 : ℝ) / (1 / 2)) * Real.sqrt (advRisk X y (1 / 2) ν βhat) := by
  intro X y βhat αmin ν μ; have hν := Seminorm.isDefinite_lInfCoord (Fin 3)
  have hfull : X.rank = Fintype.card (Fin 2) := Matrix.mulVec_surjective_iff_rank_eq_card.mp
    fun v ↦ ⟨![v 0, v 1 / 2, 0], by
      ext i; fin_cases i <;> simp [X, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring⟩
  have hy_ne : y ≠ 0 := fun h ↦ by have := congrFun h 0; simp [y] at this
  have hpair := (isMinNormInterpolator_and_dualSol_iff_mem_dualSubgrad (X := X) (y := y)
    hν βhat αmin).mpr ⟨by ext i; fin_cases i <;>
      simp [X, βhat, y, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; norm_num, by
      rw [Seminorm.mem_dualSubgrad_iff, Seminorm.coordDual_lInfCoord, Seminorm.l1Coord_apply,
        Seminorm.lInfCoord_eq_sup', show Xᵀ *ᵥ αmin = ![1, 1, 0] by ext i; fin_cases i <;>
          simp [X, αmin, Matrix.mulVec, dotProduct, Fin.sum_univ_two]]
      exact ⟨by simp [Fin.univ_succ], by simp [dotProduct, Fin.sum_univ_three, βhat]⟩⟩
  have hα_lInf : Seminorm.lInfCoord (Fin 2) αmin = 1 := by
    rw [Seminorm.lInfCoord_eq_sup']; simp [αmin, Fin.univ_succ]; norm_num
  have hmin (α : Fin 2 → ℝ) (hα : IsMinNormDualSol X y ν α) :
      Seminorm.lInfCoord (Fin 2) αmin ≤ Seminorm.lInfCoord (Fin 2) α := by
    obtain ⟨hα_feas, hα_max⟩ := (isMinNormDualSol_iff).mp hα
    have hdot_eq : α 0 * 3 + α 1 * 4 = 5 := by
      have h0 := le_antisymm (((isMinNormDualSol_iff).mp hpair.2).2 α hα_feas)
        (hα_max αmin ((isMinNormDualSol_iff).mp hpair.2).1)
      simp [y, αmin, dotProduct, Fin.sum_univ_two] at h0; linarith
    rw [hα_lInf]
    exact (by linarith [(abs_le.mp (by simpa [X, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
      (Seminorm.abs_apply_le_lInfCoord (Xᵀ *ᵥ α) 1).trans hα_feas : |2 * α 1| ≤ 1)).2] :
        1 ≤ α 0).trans ((le_abs_self _).trans (Seminorm.abs_apply_le_lInfCoord α 0))
  have hδbar : ((Fintype.card (Fin 2) : ℝ) * Seminorm.lInfCoord (Fin 2) αmin)⁻¹ = 1 / 2 := by
    rw [Fintype.card_fin, hα_lInf]; norm_num
  obtain ⟨hsv_low, hsv_up, _⟩ := dualSol_inv_lInf_singularValue_bounds_linf hfull hy_ne hpair.2
  have hiff {δ : ℝ} (hδ : 0 < δ) :=
    isMinOn_advRisk_minNormInterpolator_iff hy_ne hν hpair.1 hpair.2 hmin hδ
  refine ⟨hfull, hy_ne, hpair.1, hpair.2, hmin, hδbar, (hiff (by norm_num)).mpr (by rw [hδbar]),
    fun h ↦ by rw [hiff zero_lt_one, hδbar] at h; norm_num at h, hsv_low, hsv_up, ?_⟩
  rw [popAdvRisk_eq_integral μ (by norm_num) ν hν βhat, integral_dirac, popRisk_apply,
    integral_dirac, advRisk_interpolator_eq X (by norm_num) ν hν
      ((isMinNormInterpolator_iff).mp hpair.1).1, Seminorm.coordDual_lInfCoord,
    Seminorm.l1Coord_apply, Fin.sum_univ_three, Real.sqrt_sq (by positivity),
    Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity)]
  simp [βhat, dotProduct, Fin.sum_univ_three]; norm_num

/-- Concrete `Fin 2 × Fin 3` linear-map witness for `S = !![1, 0, 0; 0, 1, 0]` (`(S * Sᵀ).det = 1`),
exhibiting `IsMinNormLinMapInterpolator`, `IsMinNormDualSol`, and `ℓ²` threshold. -/
theorem interpolators_linMap_finTwo_finThree_witness :
    let S : Matrix (Fin 2) (Fin 3) ℝ := !![1, 0, 0; 0, 1, 0]
    let X : Matrix (Fin 1) (Fin 3) ℝ := !![1, 0, 1]
    let y : Fin 1 → ℝ := ![2]
    let βhat : Fin 2 → ℝ := ![2, 0]
    let αmin : Fin 1 → ℝ := ![1]
    let P : Matrix (Fin 3) (Fin 3) ℝ := Sᵀ * (S * Sᵀ)⁻¹ * S
    (S * Sᵀ).det ≠ 0 ∧ P = !![1, 0, 0; 0, 1, 0; 0, 0, 0] ∧
      IsMinNormLinMapInterpolator S X y (Seminorm.l2Coord (Fin 3))
        (Seminorm.isDefinite_l2Coord (Fin 3)) βhat ∧
      IsMinNormDualSol (X * P) y (Seminorm.l2Coord (Fin 3)) αmin ∧
      IsMinOn (advRiskLinMap S X y 1 (Seminorm.l2Coord (Fin 3))) Set.univ βhat ∧
      ¬ IsMinOn (advRiskLinMap S X y 2 (Seminorm.l2Coord (Fin 3))) Set.univ βhat := by
  intro S X y βhat αmin P
  have hSS : S * Sᵀ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply, Fin.sum_univ_three]
  have hdet : (S * Sᵀ).det ≠ 0 := by simp [hSS]
  have hP : P = !![1, 0, 0; 0, 1, 0; 0, 0, 0] := by
    dsimp only [P]; rw [hSS, inv_one, Matrix.mul_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply, Fin.sum_univ_two]
  have hSβ : Sᵀ *ᵥ βhat = ![2, 0, 0] := by
    ext i; fin_cases i <;> simp [S, βhat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hβ_interp : IsMinNormLinMapInterpolator S X y (Seminorm.l2Coord (Fin 3))
      (Seminorm.isDefinite_l2Coord (Fin 3)) βhat := (isMinNormLinMapInterpolator_iff).mpr
    ⟨by rw [hSβ]; ext i; fin_cases i; simp [X, y, Matrix.mulVec, dotProduct, Fin.sum_univ_three],
      fun w hw ↦ by
        have hw0 : w 0 = 2 := by simpa [X, S, y, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Fin.sum_univ_three] using congrFun hw 0
        rw [Seminorm.coordDual_l2Coord, Seminorm.l2Coord_apply, Seminorm.l2Coord_apply, hSβ,
          show Sᵀ *ᵥ w = ![2, w 1, 0] by ext i; fin_cases i <;> simp [S, hw0, Matrix.mulVec,
            dotProduct, Fin.sum_univ_two]]
        exact Real.sqrt_le_sqrt (by simp [Fin.sum_univ_three, sq_nonneg])⟩
  have hXP : X * P = !![1, 0, 0] := by
    rw [hP]; ext i j; fin_cases i; fin_cases j <;> simp [X, Matrix.mul_apply, Fin.sum_univ_three]
  have hα_dual : IsMinNormDualSol (X * P) y (Seminorm.l2Coord (Fin 3)) αmin :=
    (isMinNormDualSol_iff).mpr ⟨by
      rw [hXP, Seminorm.l2Coord_apply]; simp [αmin, Matrix.mulVec, dotProduct, Fin.sum_univ_three],
      fun γ hγ ↦ by
        have hγ0 : |γ 0| ≤ 1 := by simpa [hXP, Seminorm.l2Coord_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three] using hγ
        simp [y, αmin, dotProduct]; linarith [(abs_le.mp hγ0).2]⟩
  have hα_min (α : Fin 1 → ℝ) (hα : IsMinNormDualSol (X * P) y (Seminorm.l2Coord (Fin 3)) α) :
      Seminorm.lInfCoord (Fin 1) αmin ≤ Seminorm.lInfCoord (Fin 1) α := by
    have ha := le_antisymm (((isMinNormDualSol_iff).mp hα).2 αmin ((isMinNormDualSol_iff).mp
      hα_dual).1) (((isMinNormDualSol_iff).mp hα_dual).2 α ((isMinNormDualSol_iff).mp hα).1)
    simp [αmin, y, dotProduct] at ha
    rw [Seminorm.lInfCoord_eq_sup', Seminorm.lInfCoord_eq_sup']; simp [αmin, ha]
  have hδbar : ((Fintype.card (Fin 1) : ℝ) * Seminorm.lInfCoord (Fin 1) αmin)⁻¹ = 1 := by
    rw [Fintype.card_fin, Seminorm.lInfCoord_eq_sup']; simp [αmin]
  have hiff {δ : ℝ} (hδ : 0 < δ) := isMinOn_advRiskLinMap_l2_minNormInterpolator_iff
    (fun h ↦ by have := congrFun h 0; simp [y] at this) hdet hβ_interp hα_dual hα_min hδ
  exact ⟨hdet, hP, hβ_interp, hα_dual, (hiff zero_lt_one).mpr (le_of_eq hδbar.symm),
    fun h ↦ by rw [hiff (by norm_num : (0 : ℝ) < 2), hδbar] at h; norm_num at h⟩

/-- Concrete `Fin 2 × Fin 3` witness instantiating `robustness_gap_ratio_l2_linf`
(`thm:robustness-gap-ratio-l2-linf`). -/
theorem robustness_gap_ratio_l2_linf_witness :
    let X : Matrix (Fin 2) (Fin 3) ℝ := !![1, 0, 0; 0, 2, 0]
    let y : Fin 2 → ℝ := ![3, 4]
    let βhat : Fin 3 → ℝ := ![3, 2, 0]
    let μ : Measure ((Fin 3 → ℝ) × ℝ) := Measure.dirac (![1, 1, 1], 6)
    X *ᵥ βhat = y ∧ popRisk μ βhat = 1 ∧
      Real.sqrt (popAdvRisk μ (1 / 4) (Seminorm.lInfCoord (Fin 3)) βhat) -
        Real.sqrt (popRisk μ βhat) ≤
        Real.sqrt (Fintype.card (Fin 3)) * ((1 / 4 : ℝ) / (1 / 2)) *
          Real.sqrt (advRisk X y (1 / 2) (Seminorm.l2Coord (Fin 3)) βhat) := by
  intro X y βhat μ
  have hX : X *ᵥ βhat = y := by
    ext i; fin_cases i <;>
      simp [X, βhat, y, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; norm_num
  have hpop : popRisk μ βhat = 1 := by
    rw [popRisk_apply, integral_dirac]
    simp [βhat, dotProduct, Fin.sum_univ_three]; norm_num
  have hInt : Integrable (fun xy : (Fin 3 → ℝ) × ℝ ↦ (xy.2 - xy.1 ⬝ᵥ βhat) ^ 2) μ :=
    (integrable_const ((6 - ![1, 1, 1] ⬝ᵥ βhat) ^ 2 : ℝ)).congr
      (by simp [μ, Filter.EventuallyEq])
  exact ⟨hX, hpop,
    robustness_gap_ratio_l2_linf μ X y hX hInt (by norm_num) (by norm_num)⟩

end Witnesses

end Papers.arxiv_2310_10807

end
