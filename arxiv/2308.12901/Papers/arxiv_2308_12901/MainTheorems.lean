module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Albouy and Antonio Carlos Fernandes,
   "A limit of nonplanar 5-body central configurations is nonplanar", arXiv:2308.12901 (v2),
   https://arxiv.org/abs/2308.12901 (DOI: https://doi.org/10.1007/s00205-023-01949-7). Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_12901.VariationalHessian

import Papers.arxiv_2308_12901.DziobekConfigurations
import Papers.arxiv_2308_12901.FivePointElimination
import Papers.arxiv_2308_12901.PlanarFiveHessian
import Papers.arxiv_2308_12901.TaylorParametrization

/-!
# Main Theorems: Dimension Persistence and Vertical Nondegeneracy for 5-Body Central Configurations

Main results of Albouy–Fernandes (*A limit of nonplanar 5-body central configurations is
nonplanar*, arXiv:2308.12901): rank-two nondegeneracy of the shifted Wintner–Conley matrix for
planar 5-body central configurations, unconditional strict negativity of the vertical amended
Hessian on non-affine displacements, persistence of affine configuration dimension under limits
for $N = 5$ (both via rank semicontinuity and via constructive Puiseux curve selection), centered
square and rank-two algebraic sharpness witnesses, and the $N \le 5$ base cases of the canonical
dimension-persistence and flat-Dziobek conjectures from
`PaperLib.Dynamics.NBody.DimensionPersistence`.

## Main declarations

- Planar 5-body rank & degeneracy: `Dynamics.rank_shiftedWintnerConley_eq_two_of_planar_five`,
  `Dynamics.rank_shiftedWintnerConley_add_configDim_eq_four_of_planar_five`,
  `Dynamics.not_exists_nontrivial_leftKer_of_planar_five`,
  `Dynamics.not_exists_nontrivial_vertical_degeneracy_of_planar_five`.
- Unconditional vertical amended Hessian:
  `Dynamics.amendedHessian_vertical_nondegenerate_of_planar_five`,
  `Dynamics.amendedHessian_vertical_neg_of_planar_five`,
  `Dynamics.amendedHessian_vertical_neg_iff_of_planar_five`,
  `Dynamics.amendedHessian_vertical_neg_of_critical_planar_five`,
  `Dynamics.amendedHessian_vertical_neg_iff_of_critical_planar_five`.
- Five-body dimension persistence: `Dynamics.configDim_eq_of_tendsto_centralConfig_fin_five`,
  `Dynamics.configDim_eq_of_tendsto_seq_fin_five`,
  `Dynamics.configDim_eq_of_tendsto_centralConfig_fin_five_constructive`.
- Witnesses & algebraic sharpness: `Dynamics.exists_centered_square_strict_neg_vertical_hessian`,
  `Dynamics.exists_tendsto_centralConfig_fin_five_witness`,
  `Dynamics.exists_rank_two_albouy_ineq_not_posSemidef`.
- Five-body conjecture base cases: `Dynamics.dimensionPersistenceConjectureFor_of_le_five`,
  `Dynamics.noFlatDziobekConjectureFor_five`.

## Source correspondence

From `AlbouyFernandes_5bodies_v2.tex`:
- Theorem 1.1: `Dynamics.configDim_eq_of_tendsto_centralConfig_fin_five`,
  `Dynamics.configDim_eq_of_tendsto_seq_fin_five`,
  `Dynamics.configDim_eq_of_tendsto_centralConfig_fin_five_constructive`.
- Theorem 1.2: `Dynamics.amendedHessian_vertical_nondegenerate_of_planar_five`,
  `Dynamics.amendedHessian_vertical_neg_of_planar_five`,
  `Dynamics.amendedHessian_vertical_neg_iff_of_planar_five`,
  `Dynamics.amendedHessian_vertical_neg_of_critical_planar_five`,
  `Dynamics.amendedHessian_vertical_neg_iff_of_critical_planar_five`.
- Section 6 ($n \le 4$, collinear, simplex): imported from
  `PaperLib.Dynamics.NBody.DimensionPersistence`.
- Section 1 & Section 4.3 open problems:
  `Dynamics.dimensionPersistenceConjectureFor_of_le_five`,
  `Dynamics.noFlatDziobekConjectureFor_five` (over `Dynamics.DimensionPersistenceConjectureFor` and
  `Dynamics.NoFlatDziobekConjectureFor` from `PaperLib.Dynamics.NBody.DimensionPersistence`).
- Centered square witness & Section 5 algebraic sharpness:
  `Dynamics.exists_centered_square_strict_neg_vertical_hessian`,
  `Dynamics.exists_tendsto_centralConfig_fin_five_witness`,
  `Dynamics.exists_rank_two_albouy_ineq_not_posSemidef`.
-/

public section

namespace Papers.«arxiv_2308_12901»

open _root_.Dynamics

namespace Dynamics

open scoped InnerProductSpace Matrix

private lemma matrix_eq_zero_of_rank_eq_zero {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hr : A.rank = 0) : A = 0 := by
  rw [Matrix.rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at hr
  ext i j
  simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single] using
    congr_fun (LinearMap.congr_fun hr (Pi.single j 1)) i

section PlanarFiveNondegeneracy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For any positive-mass $5$-body central configuration of exact affine dimension $2$, the shifted
Wintner–Conley matrix has rank $2$. -/
theorem rank_shiftedWintnerConley_eq_two_of_planar_five
    {m : Fin 5 → ℝ} (hm : ∀ k, 0 < m k)
    {q : Fin 5 → E} {lam : ℝ} (hq : IsCentralConfigWith m q lam)
    (hdim : configDim q = 2) :
    (shiftedWintnerConley m q lam).rank = 2 := by
  have hle : (shiftedWintnerConley m q lam).rank + configDim q ≤ 4 :=
    rank_shiftedWintnerConley_add_configDim_le hm (by omega) hq
  have hrank_le : (shiftedWintnerConley m q lam).rank ≤ 2 := by omega
  have hne0 : (shiftedWintnerConley m q lam).rank ≠ 0 := by
    intro hrank0
    have heq := (shiftedWintnerConley_eq_zero_iff_equilateral hm hq).mp
      (matrix_eq_zero_of_rank_eq_zero hrank0)
    have hdim4 := configDim_eq_of_equilateral hq.isCollisionFree heq
    omega
  have hne1 : (shiftedWintnerConley m q lam).rank ≠ 1 := by
    intro hrank1
    obtain ⟨Δ, hΔ_ne, hΔ_sum, hΔ_q, hDzi⟩ :=
      dziobek_of_planar_five_rank_one hm hq hdim.le hrank1
    let V := vectorSpan ℝ (Set.range q)
    have hfin_V : Module.Finite ℝ V := Module.Finite.iff_fg.mpr <| by
      change (vectorSpan ℝ (Set.range q)).FG
      rw [vectorSpan_range_eq_span_range_vsub_right ℝ q 0]
      exact Submodule.fg_span (Set.finite_range _)
    have hfin2 : Module.finrank ℝ V = 2 := by rw [← configDim_def]; exact hdim
    let b : OrthonormalBasis (Fin 2) ℝ V := (stdOrthonormalBasis ℝ V).reindex (finCongr hfin2)
    let p : Fin 5 → EuclideanSpace ℝ (Fin 2) := fun i ↦
      b.repr ⟨q i - q 0, vsub_mem_vectorSpan ℝ (Set.mem_range_self i) (Set.mem_range_self 0)⟩
    have hnorm : ∀ i j : Fin 5, ‖p i - p j‖ = ‖q i - q j‖ := fun i j ↦ by
      dsimp only [p]; rw [← map_sub, b.repr.norm_map]
      change ‖(q i - q 0) - (q j - q 0)‖ = ‖q i - q j‖; rw [sub_sub_sub_cancel_right]
    have hp_pair : Pairwise (fun i j ↦ p i ≠ p j) := fun i j hij heq ↦ by
      have h0 : ‖p i - p j‖ = 0 := by rw [heq, sub_self, norm_zero]
      rw [hnorm i j, norm_eq_zero, sub_eq_zero] at h0; exact hq.isCollisionFree.ne hij h0
    have hp_mom : ∑ i : Fin 5, Δ i • p i = 0 := by
      have hsum_V : (∑ i : Fin 5, Δ i • (⟨q i - q 0, vsub_mem_vectorSpan ℝ
          (Set.mem_range_self i) (Set.mem_range_self 0)⟩ : V)) = 0 := by
        apply Subtype.ext; rw [Submodule.coe_sum, ZeroMemClass.coe_zero]
        simp only [Submodule.coe_smul_of_tower, smul_sub, Finset.sum_sub_distrib,
          ← Finset.sum_smul, hΔ_sum, zero_smul, sub_zero, hΔ_q]
      rw [show (∑ i : Fin 5, Δ i • p i) = b.repr (∑ i : Fin 5, Δ i • (⟨q i - q 0,
          vsub_mem_vectorSpan ℝ (Set.mem_range_self i) (Set.mem_range_self 0)⟩ : V)) by
          rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ (map_smul b.repr (Δ i) _).symm,
        hsum_V, map_zero]
    let δ : Fin 5 → ℝ := fun i ↦ Δ i / m i
    have hδ_ne : ∀ i, δ i ≠ 0 := fun i ↦ div_ne_zero (hΔ_ne i) (hm i).ne'
    have hsign : ∀ i, 0 < Δ i / δ i := fun i ↦ by
      dsimp only [δ]; rw [div_div_cancel₀ (hΔ_ne i)]; exact hm i
    exact impossible_planar_five_dziobek_signs hp_pair hδ_ne hsign hΔ_sum hp_mom
      (fun i j hij ↦ by rw [hnorm i j]; exact hDzi i j hij)
  omega

/-- For any positive-mass $5$-body central configuration with `configDim q ≤ 2`, the rank of the
shifted Wintner–Conley matrix and the affine configuration dimension sum to $4$. -/
theorem rank_shiftedWintnerConley_add_configDim_eq_four_of_planar_five
    {m : Fin 5 → ℝ} (hm : ∀ k, 0 < m k)
    {q : Fin 5 → E} {lam : ℝ} (hq : IsCentralConfigWith m q lam)
    (hdim : configDim q ≤ 2) :
    (shiftedWintnerConley m q lam).rank + configDim q = 4 := by
  rcases Nat.le_or_eq_of_le_succ hdim with hle1 | h2
  · exact rank_shiftedWintnerConley_of_collinear hm (by decide) hq hle1
  · have hrank := rank_shiftedWintnerConley_eq_two_of_planar_five hm hq h2
    omega

/-- No planar (`configDim q ≤ 2`) positive-mass $5$-body central configuration admits a non-affine
vector in the left kernel of its shifted Wintner–Conley matrix. -/
theorem not_exists_nontrivial_leftKer_of_planar_five
    {m : Fin 5 → ℝ} (hm : ∀ k, 0 < m k)
    {q : Fin 5 → E} {lam : ℝ} (hq : IsCentralConfigWith m q lam)
    (hdim : configDim q ≤ 2) :
    ¬ ∃ ζ : Fin 5 → ℝ, ζ ᵥ* shiftedWintnerConley m q lam = 0 ∧
      ¬ ∃ (c : ℝ) (φ : E →ₗ[ℝ] ℝ), ζ = fun i ↦ c + φ (q i) := by
  rw [exists_nontrivial_leftKer_iff hm (by decide) hq]
  have h := rank_shiftedWintnerConley_add_configDim_eq_four_of_planar_five hm hq hdim
  omega

/-- No planar (`configDim q ≤ 2`) positive-mass $5$-body central configuration admits a nontrivial
vertical degeneracy of its amended Hessian. -/
theorem not_exists_nontrivial_vertical_degeneracy_of_planar_five
    {m : Fin 5 → ℝ} (hm : ∀ k, 0 < m k)
    {q : Fin 5 → E} {lam : ℝ} (hq : IsCentralConfigWith m q lam)
    (hdim : configDim q ≤ 2) :
    ¬ ∃ u : Fin 5 → E, IsNontrivialVerticalDegeneracy m lam q u := by
  rintro ⟨u, hu⟩
  have hu_ne : ∃ i₀ : Fin 5, u i₀ ≠ 0 := by
    by_contra h0; push Not at h0
    exact (isNontrivialVerticalDegeneracy_iff.mp hu).2.2 ⟨0, 0, funext fun i ↦ by simp [h0 i]⟩
  obtain ⟨i₀, hi₀⟩ := hu_ne
  have hw : ∃ w : E, w ≠ 0 ∧ IsVerticalDir q w :=
    ⟨u i₀, hi₀, (isVerticalVec_iff.mp (isNontrivialVerticalDegeneracy_iff.mp hu).1) i₀⟩
  have hle := (exists_nontrivial_vertical_degeneracy_iff hm (by decide) hq hw).mp ⟨u, hu⟩
  have heq := rank_shiftedWintnerConley_add_configDim_eq_four_of_planar_five hm hq hdim
  omega

end PlanarFiveNondegeneracy

section PlanarThreeDimHessian

private lemma amendedPotential_totalMass_eq {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    {m : Fin N → ℝ} (hM : totalMass m ≠ 0) (q : Fin N → E) :
    amendedPotential m (totalMass m) q =
      ∑ a ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
        m a.1 * m a.2 * (1 / ‖q a.1 - q a.2‖ + ‖q a.1 - q a.2‖ ^ 2 / 2) := by
  rw [amendedPotential_def, newtonianPotential_def, momentOfInertia_def]
  have hmul : totalMass m / 2 * ((totalMass m)⁻¹ *
      ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
        m p.1 * m p.2 * ‖q p.1 - q p.2‖ ^ 2) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
        m p.1 * m p.2 * (‖q p.1 - q p.2‖ ^ 2 / 2) := by
    rw [← mul_assoc, div_mul_eq_mul_div, mul_inv_cancel₀ hM, one_div, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  rw [hmul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ ↦ by ring

private lemma isVerticalDir_e2 {N : ℕ} {q : Fin N → EuclideanSpace ℝ (Fin 3)}
    (hq2 : ∀ i, q i 2 = 0) :
    IsVerticalDir q (EuclideanSpace.single 2 (1 : ℝ)) := by
  rw [isVerticalDir_iff]
  intro i j
  simp [EuclideanSpace.inner_single_right, hq2 i, hq2 j]

private lemma configDim_le_two_of_z_eq_zero {N : ℕ} {q : Fin N → EuclideanSpace ℝ (Fin 3)}
    (hq2 : ∀ i, q i 2 = 0) : configDim q ≤ 2 := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  let S := Submodule.span ℝ (Set.range ![e₀, e₁])
  have hmem : ∀ i : Fin N, q i ∈ S := fun i ↦ by
    have hdecomp : q i = q i 0 • e₀ + q i 1 • e₁ := by
      ext k
      fin_cases k <;> simp [e₀, e₁, hq2 i]
    rw [hdecomp]
    exact S.add_mem (S.smul_mem _ (Submodule.subset_span ⟨0, rfl⟩))
      (S.smul_mem _ (Submodule.subset_span ⟨1, rfl⟩))
  have hle : vectorSpan ℝ (Set.range q) ≤ S := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    dsimp only; rw [vsub_eq_sub]; exact S.sub_mem (hmem i) (hmem j)
  rw [configDim_def]
  exact (Submodule.finrank_mono hle).trans
    ((finrank_span_le_card (Set.range ![e₀, e₁])).trans
      (by simpa using Fintype.card_range_le ![e₀, e₁]))

private lemma exists_affine_iff_xy_one {N : ℕ} {q : Fin N → EuclideanSpace ℝ (Fin 3)}
    (hq2 : ∀ i, q i 2 = 0) (ζ : Fin N → ℝ) :
    (∃ (c : ℝ) (φ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ),
        ζ = fun i ↦ c + φ (q i)) ↔
      ∃ a b c : ℝ, ζ = fun i ↦ a * q i 0 + b * q i 1 + c := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  constructor
  · rintro ⟨c, φ, rfl⟩
    refine ⟨φ e₀, φ e₁, c, funext fun i ↦ ?_⟩
    have hdecomp : q i = q i 0 • e₀ + q i 1 • e₁ := by
      ext k; fin_cases k <;> simp [e₀, e₁, hq2 i]
    have hφ : φ (q i) = q i 0 * φ e₀ + q i 1 * φ e₁ := by
      conv_lhs => rw [hdecomp]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rw [hφ]; ring
  · rintro ⟨a, b, c, rfl⟩
    let φ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ :=
      a • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).toLinearMap +
        b • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).toLinearMap
    refine ⟨c, φ, funext fun i ↦ ?_⟩
    have hφ : φ (q i) = a * q i 0 + b * q i 1 := by
      simp only [φ, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        ContinuousLinearMap.coe_coe]; rfl
    rw [hφ]; ring

private lemma inHessianKer_e2_iff {N : ℕ} {m : Fin N → ℝ} (hm : ∀ i, 0 < m i)
    {q : Fin N → EuclideanSpace ℝ (Fin 3)} (hq2 : ∀ i, q i 2 = 0)
    (lam : ℝ) (ζ : Fin N → ℝ) :
    InHessianKer m lam q (fun i ↦ ζ i • EuclideanSpace.single 2 1) ↔
      ζ ᵥ* shiftedWintnerConley m q lam = 0 := by
  let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  have he2_dir : IsVerticalDir q e₂ := isVerticalDir_e2 hq2
  have hu_vert : IsVerticalVec q (fun i ↦ ζ i • e₂) := isVerticalVec_smul_dir he2_dir ζ
  rw [inHessianKer_iff_vecMul_shiftedWintnerConley_of_vertical hm hu_vert]
  constructor
  · intro h
    have h2 := h e₂ he2_dir
    have hfun : (fun k ↦ ⟪ζ k • e₂, e₂⟫_ℝ) = ζ := by
      ext k; simp [e₂, EuclideanSpace.inner_single_right]
    rwa [hfun] at h2
  · intro h w _
    have hscale : (fun k ↦ ⟪ζ k • e₂, w⟫_ℝ) = ⟪e₂, w⟫_ℝ • ζ := by
      ext k; simp [real_inner_smul_left, mul_comm]
    rw [hscale, Matrix.smul_vecMul, h, smul_zero]

private lemma shiftedWintnerConley_mul_diag_mulVec {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] (m : Fin N → ℝ) (q : Fin N → E) (lam : ℝ)
    (ζ : Fin N → ℝ) (i : Fin N) :
    ((shiftedWintnerConley m q lam * Matrix.diagonal m) *ᵥ ζ) i =
      m i * (ζ ᵥ* shiftedWintnerConley m q lam) i := by
  have hsym := (isSymm_shiftedWintnerConley_mul_diagonal m q lam).eq
  rw [Matrix.mulVec, dotProduct, Matrix.vecMul_apply, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hij : shiftedWintnerConley m q lam i j * m j = shiftedWintnerConley m q lam j i * m i := by
    simpa [Matrix.mul_diagonal] using congr_fun (congr_fun hsym j) i
  simp only [Matrix.mul_diagonal, Matrix.col_apply]
  linear_combination ζ j * hij

private lemma dotProduct_mulVec_shiftedWintnerConley_mul_diag {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] (m : Fin N → ℝ) (q : Fin N → E) (lam : ℝ) (ζ : Fin N → ℝ) :
    dotProduct ζ ((shiftedWintnerConley m q lam * Matrix.diagonal m) *ᵥ ζ) =
      ∑ j : Fin N, m j * (ζ ᵥ* shiftedWintnerConley m q lam) j * ζ j := by
  rw [dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [shiftedWintnerConley_mul_diag_mulVec]; ring

private lemma mulVec_eq_zero_of_posSemidef_dotProduct_eq_zero {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} (hpsd : A.PosSemidef) {x : Fin N → ℝ}
    (hx : dotProduct x (A *ᵥ x) = 0) : A *ᵥ x = 0 := by
  have hsym : A.IsSymm := hpsd.isHermitian
  have hzero : ∀ y : Fin N → ℝ, dotProduct y (A *ᵥ x) = 0 := by
    intro y; by_contra hb
    set b : ℝ := dotProduct y (A *ᵥ x); set a : ℝ := dotProduct y (A *ᵥ y)
    have ha_nn : 0 ≤ a := by simpa [star_trivial] using hpsd.dotProduct_mulVec_nonneg y
    have hquad : ∀ t : ℝ, 0 ≤ 2 * t * b + t ^ 2 * a := fun t ↦ by
      have hnn := hpsd.dotProduct_mulVec_nonneg (x + t • y)
      simp only [star_trivial] at hnn
      have hxy : dotProduct x (A *ᵥ y) = b := by
        calc dotProduct x (A *ᵥ y) = dotProduct (x ᵥ* A) y := Matrix.dotProduct_mulVec x A y
          _ = dotProduct (Aᵀ *ᵥ x) y := by rw [Matrix.mulVec_transpose]
          _ = dotProduct (A *ᵥ x) y := by rw [hsym.eq]
          _ = dotProduct y (A *ᵥ x) := dotProduct_comm _ _
      have hexp : dotProduct (x + t • y) (A *ᵥ (x + t • y)) =
          dotProduct x (A *ᵥ x) + 2 * t * b + t ^ 2 * a := by
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
          smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul, hxy]
        simp only [smul_eq_mul, a, b]; ring
      rw [hexp, hx, zero_add] at hnn; exact hnn
    rcases eq_or_lt_of_le ha_nn with ha0 | ha_pos
    · have h1 := hquad (-b); rw [← ha0, mul_zero, add_zero] at h1
      nlinarith [sq_pos_of_ne_zero hb]
    · have h1 := hquad (-b / a)
      have hval : 2 * (-b / a) * b + (-b / a) ^ 2 * a = -(b ^ 2 / a) := by
        field_simp [ha_pos.ne']; ring
      rw [hval] at h1; linarith [div_pos (sq_pos_of_ne_zero hb) ha_pos]
  have hsq : dotProduct (A *ᵥ x) (A *ᵥ x) = 0 := hzero (A *ᵥ x)
  rw [dotProduct] at hsq
  ext i
  exact mul_self_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg ((A *ᵥ x) j)).mp hsq i
      (Finset.mem_univ i))

/-- A planar ($z = 0$) positive-mass $5$-body critical point of the normalized amended potential
in `EuclideanSpace ℝ (Fin 3)` is a central configuration with $\lambda = M$, has vertical
Hessian kernel consisting solely of affine combinations of $x, y, 1$, satisfies
$\mathrm{tr}\, Z > 0$, and admits a vertical eigenvector with strictly negative eigenvalue. -/
theorem amendedHessian_vertical_nondegenerate_of_planar_five
    {m : Fin 5 → ℝ} (hm : ∀ i, 0 < m i)
    {q : Fin 5 → EuclideanSpace ℝ (Fin 3)} (hcf : IsCollisionFree q) (hq2 : ∀ i, q i 2 = 0)
    (hcrit : ∀ u : Fin 5 → EuclideanSpace ℝ (Fin 3),
      HasDerivAt (fun t : ℝ ↦
        ∑ a ∈ Finset.univ.filter (fun p : Fin 5 × Fin 5 ↦ p.1 < p.2),
          m a.1 * m a.2 *
            (1 / ‖(q + t • u) a.1 - (q + t • u) a.2‖ +
              ‖(q + t • u) a.1 - (q + t • u) a.2‖ ^ 2 / 2))
        0 (0 : ℝ)) :
    IsCentralConfigWith m q (totalMass m) ∧
      (∀ ζ : Fin 5 → ℝ,
        InHessianKer m (totalMass m) q (fun i ↦ ζ i • EuclideanSpace.single 2 1) ↔
          ∃ a b c : ℝ, ζ = fun i ↦ a * q i 0 + b * q i 1 + c) ∧
      0 < (shiftedWintnerConley m q (totalMass m)).trace ∧
      ∃ (u : Fin 5 → EuclideanSpace ℝ (Fin 3)) (ν : ℝ),
        ν < 0 ∧ u ≠ 0 ∧ IsVerticalVec q u ∧
        amendedHessian m (totalMass m) q u u < 0 ∧
        ∀ w : Fin 5 → EuclideanSpace ℝ (Fin 3),
          amendedHessian m (totalMass m) q u w = ν * ∑ i, ⟪u i, w i⟫_ℝ := by
  have hM : totalMass m ≠ 0 := totalMass_ne_zero (by decide) hm
  have hcc : IsCentralConfigWith m q (totalMass m) := by
    rw [isCentralConfigWith_iff_critical_amendedPotential (by decide) hm hcf]
    intro u
    exact (hcrit u).congr_of_eventuallyEq
      (.of_forall fun t ↦ amendedPotential_totalMass_eq hM (q + t • u))
  have hdim : configDim q ≤ 2 := configDim_le_two_of_z_eq_zero hq2
  have hker_iff : ∀ ζ : Fin 5 → ℝ,
      InHessianKer m (totalMass m) q (fun i ↦ ζ i • EuclideanSpace.single 2 1) ↔
        ∃ a b c : ℝ, ζ = fun i ↦ a * q i 0 + b * q i 1 + c := by
    intro ζ
    rw [inHessianKer_e2_iff hm hq2, ← exists_affine_iff_xy_one hq2]
    constructor
    · intro hker; by_contra hnot
      exact not_exists_nontrivial_leftKer_of_planar_five hm hcc hdim ⟨ζ, hker, hnot⟩
    · rintro ⟨c, φ, rfl⟩
      have hsplit : (fun i : Fin 5 ↦ c + φ (q i)) =
          c • (fun _ : Fin 5 ↦ (1 : ℝ)) + (fun i ↦ φ (q i)) := by ext i; simp
      rw [hsplit, Matrix.add_vecMul, Matrix.smul_vecMul, ones_vecMul_shiftedWintnerConley hM,
        smul_zero, zero_add]
      exact ((isCentralConfigWith_iff_vecMul_shiftedWintnerConley hM).mp hcc).2 φ
  have htr : 0 < (shiftedWintnerConley m q (totalMass m)).trace :=
    trace_shiftedWintnerConley_pos_of_nonregular hm hcc fun heq ↦ by
      have hdim4 := configDim_eq_of_equilateral hcf heq
      omega
  let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  have he2_ne : e₂ ≠ 0 := fun h ↦ by
    have h1 : e₂ 2 = 1 := by simp [e₂]
    rw [h] at h1; norm_num at h1
  obtain ⟨u, ν, hν, hu_ne, hu_vert, hu_eig⟩ :=
    (exists_neg_vertical_hessian_of_planar (by decide) hm hcc hdim he2_ne
      (isVerticalDir_e2 hq2)).2.1
  have huu_neg : amendedHessian m (totalMass m) q u u < 0 := by
    rw [hu_eig u]
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hu_ne
    have hsum_pos : 0 < ∑ i : Fin 5, ⟪u i, u i⟫_ℝ :=
      lt_of_lt_of_le (real_inner_self_pos.mpr hk)
        (Finset.single_le_sum (fun i _ ↦ real_inner_self_nonneg) (Finset.mem_univ k))
    exact mul_neg_of_neg_of_pos hν hsum_pos
  exact ⟨hcc, hker_iff, htr, u, ν, hν, hu_ne, hu_vert, huu_neg, hu_eig⟩

/-- Unconditional strict negativity of the vertical amended Hessian for any planar ($z = 0$)
positive-mass $5$-body central configuration in `EuclideanSpace ℝ (Fin 3)` on every non-affine
vertical displacement $\zeta \, e_2$. -/
theorem amendedHessian_vertical_neg_of_planar_five
    {m : Fin 5 → ℝ} (hm : ∀ i, 0 < m i)
    {q : Fin 5 → EuclideanSpace ℝ (Fin 3)} {lam : ℝ}
    (hq : IsCentralConfigWith m q lam) (hq2 : ∀ i, q i 2 = 0)
    {ζ : Fin 5 → ℝ} (hnot : ¬ ∃ a b c : ℝ, ζ = fun i ↦ a * q i 0 + b * q i 1 + c) :
    amendedHessian m lam q (fun i ↦ ζ i • EuclideanSpace.single 2 1)
      (fun i ↦ ζ i • EuclideanSpace.single 2 1) < 0 := by
  have hM : totalMass m ≠ 0 := totalMass_ne_zero (by decide) hm
  have hpsd : (shiftedWintnerConley m q lam * Matrix.diagonal m).PosSemidef :=
    posSemidef_shiftedWintnerConley_mul_diagonal_of_planar_five hm hq
      (configDim_le_two_of_z_eq_zero hq2)
  let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  have he2_norm : ‖e₂‖ = 1 := by simp [e₂]
  rw [amendedHessian_vertical_eq_neg_shiftedWintnerConley hM lam (isVerticalDir_e2 hq2) ζ ζ,
    he2_norm, one_pow, one_mul, ← dotProduct_mulVec_shiftedWintnerConley_mul_diag]
  have hnn : 0 ≤ dotProduct ζ ((shiftedWintnerConley m q lam * Matrix.diagonal m) *ᵥ ζ) := by
    simpa [star_trivial] using hpsd.dotProduct_mulVec_nonneg ζ
  have hne : dotProduct ζ ((shiftedWintnerConley m q lam * Matrix.diagonal m) *ᵥ ζ) ≠ 0 := by
    intro h0
    have hmul0 := mulVec_eq_zero_of_posSemidef_dotProduct_eq_zero hpsd h0
    have hker : ζ ᵥ* shiftedWintnerConley m q lam = 0 := by
      ext i; have hi := congr_fun hmul0 i
      rw [shiftedWintnerConley_mul_diag_mulVec, Pi.zero_apply] at hi
      exact (mul_eq_zero.mp hi).resolve_left (hm i).ne'
    exact not_exists_nontrivial_leftKer_of_planar_five hm hq (configDim_le_two_of_z_eq_zero hq2)
      ⟨ζ, hker, fun h ↦ hnot ((exists_affine_iff_xy_one hq2 ζ).mp h)⟩
  linarith [lt_of_le_of_ne hnn hne.symm]

/-- Unconditional sharp equivalence for vertical amended Hessian negativity of a planar ($z = 0$)
positive-mass $5$-body central configuration: the quadratic form at $\zeta \, e_2$ is strictly
negative if and only if $\zeta$ is not an affine combination of $x$, $y$, and $1$. -/
theorem amendedHessian_vertical_neg_iff_of_planar_five
    {m : Fin 5 → ℝ} (hm : ∀ i, 0 < m i)
    {q : Fin 5 → EuclideanSpace ℝ (Fin 3)} {lam : ℝ}
    (hq : IsCentralConfigWith m q lam) (hq2 : ∀ i, q i 2 = 0)
    (ζ : Fin 5 → ℝ) :
    amendedHessian m lam q (fun i ↦ ζ i • EuclideanSpace.single 2 1)
      (fun i ↦ ζ i • EuclideanSpace.single 2 1) < 0 ↔
      ¬ ∃ a b c : ℝ, ζ = fun i ↦ a * q i 0 + b * q i 1 + c := by
  constructor
  · intro hneg haff
    obtain ⟨c', φ, rfl⟩ := (exists_affine_iff_xy_one hq2 ζ).mpr haff
    have hM : totalMass m ≠ 0 := totalMass_ne_zero (by decide) hm
    have hker : (fun i ↦ c' + φ (q i)) ᵥ* shiftedWintnerConley m q lam = 0 := by
      have hsplit : (fun i : Fin 5 ↦ c' + φ (q i)) =
          c' • (fun _ : Fin 5 ↦ (1 : ℝ)) + (fun i ↦ φ (q i)) := by ext i; simp
      rw [hsplit, Matrix.add_vecMul, Matrix.smul_vecMul, ones_vecMul_shiftedWintnerConley hM,
        smul_zero, zero_add]
      exact ((isCentralConfigWith_iff_vecMul_shiftedWintnerConley hM).mp hq).2 φ
    rw [amendedHessian_vertical_eq_neg_shiftedWintnerConley hM lam (isVerticalDir_e2 hq2),
      hker] at hneg
    simp at hneg
  · exact amendedHessian_vertical_neg_of_planar_five hm hq hq2

/-- Unconditional critical-point vertical amended Hessian negativity for any planar ($z = 0$)
positive-mass $5$-body critical point of the normalized amended potential with $\lambda = M$ on
every non-affine vertical displacement $\zeta \, e_2$. -/
theorem amendedHessian_vertical_neg_of_critical_planar_five
    {m : Fin 5 → ℝ} (hm : ∀ i, 0 < m i)
    {q : Fin 5 → EuclideanSpace ℝ (Fin 3)} (hcf : IsCollisionFree q) (hq2 : ∀ i, q i 2 = 0)
    (hcrit : ∀ u : Fin 5 → EuclideanSpace ℝ (Fin 3),
      HasDerivAt (fun t : ℝ ↦
        ∑ a ∈ Finset.univ.filter (fun p : Fin 5 × Fin 5 ↦ p.1 < p.2),
          m a.1 * m a.2 *
            (1 / ‖(q + t • u) a.1 - (q + t • u) a.2‖ +
              ‖(q + t • u) a.1 - (q + t • u) a.2‖ ^ 2 / 2))
        0 (0 : ℝ))
    {ζ : Fin 5 → ℝ} (hnot : ¬ ∃ a b c : ℝ, ζ = fun i ↦ a * q i 0 + b * q i 1 + c) :
    amendedHessian m (totalMass m) q (fun i ↦ ζ i • EuclideanSpace.single 2 1)
      (fun i ↦ ζ i • EuclideanSpace.single 2 1) < 0 :=
  amendedHessian_vertical_neg_of_planar_five hm
    (amendedHessian_vertical_nondegenerate_of_planar_five hm hcf hq2 hcrit).1 hq2 hnot

/-- Unconditional sharp equivalence for critical-point vertical amended Hessian negativity of any
planar ($z = 0$) positive-mass $5$-body critical point of the normalized amended potential with
$\lambda = M$. -/
theorem amendedHessian_vertical_neg_iff_of_critical_planar_five
    {m : Fin 5 → ℝ} (hm : ∀ i, 0 < m i)
    {q : Fin 5 → EuclideanSpace ℝ (Fin 3)} (hcf : IsCollisionFree q) (hq2 : ∀ i, q i 2 = 0)
    (hcrit : ∀ u : Fin 5 → EuclideanSpace ℝ (Fin 3),
      HasDerivAt (fun t : ℝ ↦
        ∑ a ∈ Finset.univ.filter (fun p : Fin 5 × Fin 5 ↦ p.1 < p.2),
          m a.1 * m a.2 *
            (1 / ‖(q + t • u) a.1 - (q + t • u) a.2‖ +
              ‖(q + t • u) a.1 - (q + t • u) a.2‖ ^ 2 / 2))
        0 (0 : ℝ))
    (ζ : Fin 5 → ℝ) :
    amendedHessian m (totalMass m) q (fun i ↦ ζ i • EuclideanSpace.single 2 1)
      (fun i ↦ ζ i • EuclideanSpace.single 2 1) < 0 ↔
      ¬ ∃ a b c : ℝ, ζ = fun i ↦ a * q i 0 + b * q i 1 + c :=
  amendedHessian_vertical_neg_iff_of_planar_five hm
    (amendedHessian_vertical_nondegenerate_of_planar_five hm hcf hq2 hcrit).1 hq2 ζ

end PlanarThreeDimHessian

section DimensionPersistence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Dimension persistence for $5$-body central configurations: a limit of $d$-dimensional
positive-mass $5$-body central configurations in a real inner-product space has affine
dimension $d$. -/
theorem configDim_eq_of_tendsto_centralConfig_fin_five
    {ι : Type*} {l : Filter ι} [Filter.NeBot l]
    {m : ι → Fin 5 → ℝ} {mLim : Fin 5 → ℝ}
    {q : ι → Fin 5 → E} {qLim : Fin 5 → E} {d : ℕ}
    (hm : Filter.Tendsto m l (nhds mLim))
    (hq : Filter.Tendsto q l (nhds qLim))
    (hm_pos : ∀ᶠ κ in l, ∀ k, 0 < m κ k)
    (hmLim_pos : ∀ k, 0 < mLim k)
    (hcc : ∀ᶠ κ in l, IsCentralConfig (m κ) (q κ))
    (hccLim : IsCentralConfig mLim qLim)
    (hdim : ∀ᶠ κ in l, configDim (q κ) = d) :
    configDim qLim = d := by
  have hle : configDim qLim ≤ d := configDim_le_of_tendsto hq (hdim.mono fun _ h ↦ h.le)
  obtain ⟨κ₀, hκ₀⟩ := hdim.exists
  have hd_le4 : d ≤ 4 := hκ₀ ▸ configDim_le_card_sub_one (q κ₀)
  by_contra hne
  have hlt : configDim qLim < d := lt_of_le_of_ne hle hne
  by_cases hplanar : configDim qLim ≤ 2
  · have hdim_gt : ∀ᶠ κ in l, configDim qLim < configDim (q κ) :=
      hdim.mono fun _ h ↦ by omega
    obtain ⟨lamLim, hccLim', ζ, hζ_ker, hζ_not⟩ :=
      exists_nontrivial_leftKer_of_tendsto_higher_dim (by decide) hm hq hm_pos hmLim_pos hcc
        hccLim rfl hdim_gt
    exact not_exists_nontrivial_leftKer_of_planar_five hmLim_pos hccLim' hplanar
      ⟨ζ, hζ_ker, hζ_not⟩
  · have hd4 : d = 4 := by omega
    have hdim4 := configDim_eq_of_tendsto_simplex hm_pos hcc hq hccLim
      (by simpa [hd4] using hdim)
    omega

/-- Sequential specialization of `Dynamics.configDim_eq_of_tendsto_centralConfig_fin_five`. -/
theorem configDim_eq_of_tendsto_seq_fin_five
    {m : ℕ → Fin 5 → ℝ} {mLim : Fin 5 → ℝ}
    {q : ℕ → Fin 5 → E} {qLim : Fin 5 → E} {d : ℕ}
    (hm : Filter.Tendsto m Filter.atTop (nhds mLim))
    (hq : Filter.Tendsto q Filter.atTop (nhds qLim))
    (hm_pos : ∀ n k, 0 < m n k)
    (hmLim_pos : ∀ k, 0 < mLim k)
    (hcc : ∀ n, IsCentralConfig (m n) (q n))
    (hccLim : IsCentralConfig mLim qLim)
    (hdim : ∀ n, configDim (q n) = d) :
    configDim qLim = d :=
  configDim_eq_of_tendsto_centralConfig_fin_five hm hq (.of_forall hm_pos) hmLim_pos
    (.of_forall hcc) hccLim (.of_forall hdim)

/-- Constructive Puiseux curve-selection proof of $5$-body dimension persistence in finite
dimensions: given a convergent sequence of $d$-dimensional central configurations with
$\lambda_n \to \lambda_\infty$ and a collision-free limit $q_\infty$, the limit has affine
dimension $d$. -/
theorem configDim_eq_of_tendsto_centralConfig_fin_five_constructive
    [FiniteDimensional ℝ E]
    {m : ℕ → Fin 5 → ℝ} {mLim : Fin 5 → ℝ}
    {q : ℕ → Fin 5 → E} {qLim : Fin 5 → E} {lam : ℕ → ℝ} {lamLim : ℝ} {d : ℕ}
    (hm : Filter.Tendsto m Filter.atTop (nhds mLim))
    (hq : Filter.Tendsto q Filter.atTop (nhds qLim))
    (hlam : Filter.Tendsto lam Filter.atTop (nhds lamLim))
    (hm_pos : ∀ κ k, 0 < m κ k)
    (hmLim_pos : ∀ k, 0 < mLim k)
    (hcc : ∀ κ, IsCentralConfigWith (m κ) (q κ) (lam κ))
    (hcolLim : IsCollisionFree qLim)
    (hdim : ∀ κ, configDim (q κ) = d) :
    configDim qLim = d := by
  have hle : configDim qLim ≤ d :=
    configDim_le_of_tendsto hq (.of_forall fun κ ↦ (hdim κ).le)
  have hd_le4 : d ≤ 4 := hdim 0 ▸ configDim_le_card_sub_one (q 0)
  by_contra hne
  have hlt : configDim qLim < d := lt_of_le_of_ne hle hne
  have hdim_lt : ∀ κ, configDim qLim < configDim (q κ) := fun κ ↦ by rw [hdim κ]; exact hlt
  obtain ⟨hccLim, ζ, _, _, _, hζ_ker, hζ_not, _⟩ :=
    exists_nontrivial_vertical_degeneracy_constructive (by decide) hm_pos hmLim_pos hm hlam hq hcc
      hcolLim hdim_lt
  by_cases hplanar : configDim qLim ≤ 2
  · exact not_exists_nontrivial_leftKer_of_planar_five hmLim_pos hccLim hplanar
      ⟨ζ, hζ_ker, hζ_not⟩
  · have hd4 : d = 4 := by omega
    have hdim4 := configDim_eq_of_tendsto_simplex (.of_forall hm_pos)
      (.of_forall fun κ ↦ (hcc κ).isCentralConfig) hq hccLim.isCentralConfig
      (.of_forall fun κ ↦ by rw [hdim κ, hd4])
    omega

end DimensionPersistence

section CenteredSquareWitnesses

private lemma centeredSquare_basic :
    let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
    let q₀ : Fin 5 → EuclideanSpace ℝ (Fin 3) := ![e₀, e₁, -e₀, -e₁, 0]
    let m : Fin 5 → ℝ := fun _ ↦ 1
    let lam₀ : ℝ := 1 / Real.sqrt 2 + 5 / 4
    IsCentralConfigWith m q₀ lam₀ ∧ (∀ i, q₀ i 2 = 0) ∧ configDim q₀ = 2 ∧
      (shiftedWintnerConley m q₀ lam₀ * Matrix.diagonal m).PosSemidef := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  let q₀ : Fin 5 → EuclideanSpace ℝ (Fin 3) := ![e₀, e₁, -e₀, -e₁, 0]
  let m : Fin 5 → ℝ := fun _ ↦ 1
  let lam₀ : ℝ := 1 / Real.sqrt 2 + 5 / 4
  have hq2 : ∀ i : Fin 5, q₀ i 2 = 0 := fun i ↦ by fin_cases i <;> simp [q₀, e₀, e₁]
  have he0_sq : ⟪e₀, e₀⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq]; simp [e₀]
  have he1_sq : ⟪e₁, e₁⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq]; simp [e₁]
  have h01 : ⟪e₀, e₁⟫_ℝ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_right]
  have h10 : ⟪e₁, e₀⟫_ℝ = 0 := by rw [real_inner_comm, h01]
  have hnorm : ∀ i j : Fin 5, ‖q₀ i - q₀ j‖ =
      if i = j then 0 else if i = 4 ∨ j = 4 then 1
      else if (i.val + j.val) % 2 = 0 then 2 else Real.sqrt 2 := by
    intro i j; fin_cases i <;> fin_cases j <;> dsimp [q₀]
    all_goals first
      | (simp; done)
      | (rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq]
         simp only [sub_zero, zero_sub, sub_neg_eq_add, inner_sub_left, inner_sub_right,
           inner_add_left, inner_add_right, inner_neg_left, inner_neg_right,
           he0_sq, he1_sq, h01, h10]; norm_num)
    all_goals rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have hcf : IsCollisionFree q₀ := isCollisionFree_iff.mpr fun i j hij heq ↦ by
    have h0 : ‖q₀ i - q₀ j‖ = 0 := by rw [heq, sub_self, norm_zero]
    rw [hnorm i j, ite_eq_right_iff.mpr fun h ↦ absurd h hij] at h0
    have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
    split_ifs at h0 <;> linarith
  have hM : totalMass m = 5 := by rw [totalMass_def, Fin.sum_univ_five]; norm_num [m]
  have hbary : barycenter m q₀ = 0 := by
    rw [barycenter_def, hM, Fin.sum_univ_five]
    simp only [m, one_smul, q₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [show e₀ + e₁ + -e₀ + -e₁ + 0 = 0 by abel, smul_zero]
  have hinv_sq2 : 1 / Real.sqrt 2 = Real.sqrt 2 / 2 := by
    field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']; rw [Real.sq_sqrt zero_le_two]
  have hinv_sq2_3 : 1 / (Real.sqrt 2) ^ 3 = Real.sqrt 2 / 4 := by
    rw [pow_succ, Real.sq_sqrt zero_le_two, mul_comm]
    field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']; rw [Real.sq_sqrt zero_le_two]; norm_num
  have hcc : IsCentralConfigWith m q₀ lam₀ := by
    refine isCentralConfigWith_iff.mpr ⟨hcf, fun k ↦ ?_⟩
    rw [hbary, sub_zero, newtonianGrad_apply_eq_sum_univ, Fin.sum_univ_five]
    fin_cases k
    all_goals
      simp only [Fin.isValue, m, hnorm, ↓reduceIte, Fin.reduceEq, or_true, Fin.val_zero,
        Fin.val_one, Fin.val_two, zero_add, add_zero, lam₀]
      norm_num
      simp only [q₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        show (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 by rw [← one_div, hinv_sq2],
        show (Real.sqrt 2 ^ 3)⁻¹ = Real.sqrt 2 / 4 by rw [← one_div, hinv_sq2_3]]
      module
  have hdim : configDim q₀ = 2 := by
    apply le_antisymm (configDim_le_two_of_z_eq_zero hq2)
    let V := vectorSpan ℝ (Set.range q₀)
    have h0_mem : e₀ ∈ V := by
      simpa [V, q₀] using vsub_mem_vectorSpan ℝ (Set.mem_range_self (f := q₀) (0 : Fin 5))
        (Set.mem_range_self (f := q₀) (4 : Fin 5))
    have h1_mem : e₁ ∈ V := by
      simpa [V, q₀] using vsub_mem_vectorSpan ℝ (Set.mem_range_self (f := q₀) (1 : Fin 5))
        (Set.mem_range_self (f := q₀) (4 : Fin 5))
    have hind : LinearIndependent ℝ (![e₀, e₁] : Fin 2 → EuclideanSpace ℝ (Fin 3)) := by
      rw [Fintype.linearIndependent_iff]; intro c hc i
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hc
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hc
      simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at h0 h1
      have : e₀ 0 = 1 ∧ e₁ 0 = 0 ∧ e₀ 1 = 0 ∧ e₁ 1 = 1 := by simp [e₀, e₁]
      fin_cases i <;> simp_all
    have hle : Submodule.span ℝ (Set.range ![e₀, e₁]) ≤ V := by
      rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i <;> assumption
    have hfin_V : Module.Finite ℝ V := Module.Finite.iff_fg.mpr <| by
      change (vectorSpan ℝ (Set.range q₀)).FG
      rw [vectorSpan_range_eq_span_range_vsub_right ℝ q₀ 0]
      exact Submodule.fg_span (Set.finite_range _)
    rw [configDim_def, ← show Module.finrank ℝ
        (Submodule.span ℝ (Set.range ![e₀, e₁])) = 2 by
      rw [finrank_span_eq_card hind, Fintype.card_fin]]
    exact Submodule.finrank_mono hle
  have hpsd : (shiftedWintnerConley m q₀ lam₀ * Matrix.diagonal m).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨isSymm_shiftedWintnerConley_mul_diagonal m q₀ lam₀, fun ζ ↦ ?_⟩
    simp only [star_trivial]
    rw [dotProduct_mulVec_shiftedWintnerConley_mul_diag,
      dotProduct_vecMul_shiftedWintnerConley_mul (by rw [hM]; norm_num)]
    have hexact : 2⁻¹ * ∑ i : Fin 5, ∑ j : Fin 5, m i * m j *
        (1 / ‖q₀ i - q₀ j‖ ^ 3 - lam₀ / totalMass m) * (ζ i - ζ j) * (ζ i - ζ j) =
        (2 * Real.sqrt 2 - 1) * ((ζ 0 - ζ 1 + ζ 2 - ζ 3) / 4) ^ 2 +
          (75 - 10 * Real.sqrt 2) * ((ζ 0 + ζ 1 + ζ 2 + ζ 3 - 4 * ζ 4) / 20) ^ 2 := by
      rw [hM, Fin.sum_univ_five]
      simp only [Fin.sum_univ_five, Fin.isValue, m, hnorm, ↓reduceIte, Fin.reduceEq, or_self,
        or_true, true_or, Fin.val_zero, Fin.val_one, Fin.val_two, zero_pow (by decide : 3 ≠ 0),
        div_zero, sub_self, mul_zero, add_zero, zero_add, lam₀, hinv_sq2]
      norm_num
      simp only [show (Real.sqrt 2 ^ 3)⁻¹ = Real.sqrt 2 / 4 by rw [← one_div, hinv_sq2_3]]
      ring
    rw [hexact]
    have hsq2_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    have hc1 : 0 ≤ 2 * Real.sqrt 2 - 1 := by nlinarith [Real.sq_sqrt zero_le_two]
    have hc2 : 0 ≤ 75 - 10 * Real.sqrt 2 := by nlinarith [Real.sq_sqrt zero_le_two]
    positivity
  exact ⟨hcc, hq2, hdim, hpsd⟩

/-- Centered-square witness in `EuclideanSpace ℝ (Fin 3)` for vertical nondegeneracy: equal unit
masses with a planar centered square rescaled to $\lambda = M = 5$ satisfy the critical-point
equation, $Z \, \mathrm{diag}(m) \succeq 0$, and strict negativity of the vertical amended
Hessian on every non-affine displacement $\zeta \, e_2$. -/
theorem exists_centered_square_strict_neg_vertical_hessian :
    ∃ (m : Fin 5 → ℝ) (q : Fin 5 → EuclideanSpace ℝ (Fin 3)),
      (∀ i, 0 < m i) ∧ IsCollisionFree q ∧ (∀ i, q i 2 = 0) ∧ configDim q = 2 ∧
      IsCentralConfigWith m q (totalMass m) ∧
      (∀ u : Fin 5 → EuclideanSpace ℝ (Fin 3),
        HasDerivAt (fun t : ℝ ↦
          ∑ a ∈ Finset.univ.filter (fun p : Fin 5 × Fin 5 ↦ p.1 < p.2),
            m a.1 * m a.2 *
              (1 / ‖(q + t • u) a.1 - (q + t • u) a.2‖ +
                ‖(q + t • u) a.1 - (q + t • u) a.2‖ ^ 2 / 2))
          0 (0 : ℝ)) ∧
      (shiftedWintnerConley m q (totalMass m) * Matrix.diagonal m).PosSemidef ∧
      ∀ ζ : Fin 5 → ℝ, (¬ ∃ a b c : ℝ, ζ = fun i ↦ a * q i 0 + b * q i 1 + c) →
        amendedHessian m (totalMass m) q (fun i ↦ ζ i • EuclideanSpace.single 2 1)
          (fun i ↦ ζ i • EuclideanSpace.single 2 1) < 0 := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  let q₀ : Fin 5 → EuclideanSpace ℝ (Fin 3) := ![e₀, e₁, -e₀, -e₁, 0]
  let m : Fin 5 → ℝ := fun _ ↦ 1
  let lam₀ : ℝ := 1 / Real.sqrt 2 + 5 / 4
  obtain ⟨hcc₀, hq₀2, hdim₀, _⟩ := centeredSquare_basic
  have hm : ∀ i : Fin 5, 0 < m i := fun _ ↦ zero_lt_one
  have hM : totalMass m = 5 := by rw [totalMass_def, Fin.sum_univ_five]; norm_num [m]
  have hlam₀_pos : 0 < lam₀ := by positivity
  let r : ℝ := (lam₀ / 5) ^ ((1 : ℝ) / 3)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (div_pos hlam₀_pos (by norm_num)) _
  have hr3 : r ^ 3 * 5 = lam₀ := by
    have hcube : r ^ 3 = lam₀ / 5 := by
      dsimp only [r]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hlam₀_pos (by norm_num)).le]
      norm_num
    rw [hcube]; field_simp
  let q : Fin 5 → EuclideanSpace ℝ (Fin 3) := r • q₀
  have hcc : IsCentralConfigWith m q (totalMass m) := by
    rw [isCentralConfigWith_smul_iff hr_pos, hM, hr3]; exact hcc₀
  have hq2 : ∀ i : Fin 5, q i 2 = 0 := fun i ↦ by
    have h0 : q₀ i 2 = 0 := hq₀2 i; simp [q, h0]
  have hdim : configDim q = 2 := by rw [configDim_smul_ne_zero hr_pos.ne']; exact hdim₀
  have hcrit : ∀ u : Fin 5 → EuclideanSpace ℝ (Fin 3),
      HasDerivAt (fun t : ℝ ↦
        ∑ a ∈ Finset.univ.filter (fun p : Fin 5 × Fin 5 ↦ p.1 < p.2),
          m a.1 * m a.2 *
            (1 / ‖(q + t • u) a.1 - (q + t • u) a.2‖ +
              ‖(q + t • u) a.1 - (q + t • u) a.2‖ ^ 2 / 2))
        0 (0 : ℝ) := fun u ↦ by
    have hd := ((isCentralConfigWith_iff_critical_amendedPotential (by decide) hm
      hcc.isCollisionFree).mp hcc) u
    exact hd.congr_of_eventuallyEq (.of_forall fun t ↦
      (amendedPotential_totalMass_eq (by rw [hM]; norm_num) (q + t • u)).symm)
  have hpsd : (shiftedWintnerConley m q (totalMass m) * Matrix.diagonal m).PosSemidef :=
    posSemidef_shiftedWintnerConley_mul_diagonal_of_planar_five hm hcc hdim.le
  exact ⟨m, q, hm, hcc.isCollisionFree, hq2, hdim, hcc, hcrit, hpsd,
    fun ζ hnot ↦ amendedHessian_vertical_neg_of_planar_five hm hcc hq2 hnot⟩

/-- Non-vacuity witness for `Dynamics.configDim_eq_of_tendsto_seq_fin_five` via the centered
square configuration in `EuclideanSpace ℝ (Fin 3)`. -/
theorem exists_tendsto_centralConfig_fin_five_witness :
    ∃ (m : ℕ → Fin 5 → ℝ) (mLim : Fin 5 → ℝ)
      (q : ℕ → Fin 5 → EuclideanSpace ℝ (Fin 3))
      (qLim : Fin 5 → EuclideanSpace ℝ (Fin 3)),
      Filter.Tendsto m Filter.atTop (nhds mLim) ∧
      Filter.Tendsto q Filter.atTop (nhds qLim) ∧
      (∀ n k, 0 < m n k) ∧ (∀ k, 0 < mLim k) ∧
      (∀ n, IsCentralConfig (m n) (q n)) ∧ IsCentralConfig mLim qLim ∧
      (∀ n, configDim (q n) = 2) ∧ configDim qLim = 2 := by
  obtain ⟨m₀, q₀, hm₀, _, _, hdim₀, hcc₀, _, _, _⟩ :=
    exists_centered_square_strict_neg_vertical_hessian
  refine ⟨fun _ ↦ m₀, m₀, fun _ ↦ q₀, q₀, tendsto_const_nhds, tendsto_const_nhds,
    fun _ ↦ hm₀, hm₀, fun _ ↦ hcc₀.isCentralConfig, hcc₀.isCentralConfig,
    fun _ ↦ hdim₀, configDim_eq_of_tendsto_seq_fin_five tendsto_const_nhds tendsto_const_nhds
      (fun _ ↦ hm₀) hm₀ (fun _ ↦ hcc₀.isCentralConfig) hcc₀.isCentralConfig
      (fun _ ↦ hdim₀)⟩

end CenteredSquareWitnesses

section RankTwoSharpness

/-- Algebraic sharpness counterexample: there exist linearly independent vectors `1, x, y` in
`Fin 5 → ℝ` and a symmetric rank-`2` matrix `Z = 40 u uᵀ - v vᵀ` with `1, x, y` in its left
kernel, strictly positive trace, and strictly positive Albouy–Moeckel pair quantities
`Z i i + Z j j - Z i j - Z j i > 0` for all `i ≠ j`, which nevertheless fails to be positive
semidefinite. Thus planar `5`-body vertical nondegeneracy cannot be proved solely from
linear-algebraic left-kernel and pair-positivity constraints on `Z`. -/
theorem exists_rank_two_albouy_ineq_not_posSemidef :
    ∃ (x y : Fin 5 → ℝ) (Z : Matrix (Fin 5) (Fin 5) ℝ),
      LinearIndependent ℝ ![fun _ : Fin 5 ↦ (1 : ℝ), x, y] ∧
      Z.IsSymm ∧ (fun _ : Fin 5 ↦ (1 : ℝ)) ᵥ* Z = 0 ∧ x ᵥ* Z = 0 ∧ y ᵥ* Z = 0 ∧
      Z.rank = 2 ∧ 0 < Z.trace ∧
      (∀ i j : Fin 5, i ≠ j → 0 < Z i i + Z j j - Z i j - Z j i) ∧
      ¬ Z.PosSemidef := by
  let x : Fin 5 → ℝ := ![-5, 3, 5, 1, -4]
  let y : Fin 5 → ℝ := ![-5, 4, 5, -2, -2]
  let u : Fin 5 → ℝ := ![-2, -1, 0, 1, 2]
  let v : Fin 5 → ℝ := ![-1, 3, -3, 1, 0]
  let Z : Matrix (Fin 5) (Fin 5) ℝ := (40 : ℝ) • Matrix.vecMulVec u u - Matrix.vecMulVec v v
  have hind3 : LinearIndependent ℝ ![fun _ : Fin 5 ↦ (1 : ℝ), x, y] := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have h0 := congr_fun hc 0; have h1 := congr_fun hc 1; have h2 := congr_fun hc 2
    simp only [Fin.sum_univ_three, Fin.isValue, Pi.zero_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, x, y] at h0 h1 h2
    change c 0 * 1 + c 1 * (-5) + c 2 * (-5) = 0 at h0
    change c 0 * 1 + c 1 * 3 + c 2 * 4 = 0 at h1
    change c 0 * 1 + c 1 * 5 + c 2 * 5 = 0 at h2
    have hc0 : c 0 = 0 := by linarith
    have hc1 : c 1 = 0 := by linarith
    have hc2 : c 2 = 0 := by linarith
    fin_cases i <;> assumption
  have hsym : Z.IsSymm := by ext i j; simp [Z, Matrix.vecMulVec_apply, mul_comm]
  have hvecMul : ∀ w : Fin 5 → ℝ,
      w ᵥ* Z = (40 * dotProduct w u) • u - (dotProduct w v) • v := by
    intro w; ext j
    simp only [Z, Matrix.vecMul_apply, dotProduct, Matrix.col_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, Pi.sub_apply, Pi.smul_apply,
      Fin.sum_univ_five]
    ring
  have hmulVec : ∀ w : Fin 5 → ℝ,
      Z *ᵥ w = (40 * dotProduct u w) • u - (dotProduct v w) • v := by
    intro w; ext i
    simp only [Z, Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, smul_eq_mul, Pi.sub_apply, Pi.smul_apply, Fin.sum_univ_five]
    ring
  have h1Z : (fun _ : Fin 5 ↦ (1 : ℝ)) ᵥ* Z = 0 := by
    rw [hvecMul]; simp [dotProduct, Fin.sum_univ_five, u, v]
  have hxZ : x ᵥ* Z = 0 := by
    rw [hvecMul]; simp [dotProduct, Fin.sum_univ_five, x, u, v]; norm_num
  have hyZ : y ᵥ* Z = 0 := by
    rw [hvecMul]; simp [dotProduct, Fin.sum_univ_five, y, u, v]; norm_num
  have hZu : Z *ᵥ u = (400 : ℝ) • u := by
    rw [hmulVec]
    have huu : dotProduct u u = 10 := by simp [dotProduct, Fin.sum_univ_five, u]; norm_num
    have hvu : dotProduct v u = 0 := by simp [dotProduct, Fin.sum_univ_five, u, v]; norm_num
    rw [huu, hvu, zero_smul, sub_zero]; norm_num
  have hZv : Z *ᵥ v = (-20 : ℝ) • v := by
    rw [hmulVec]
    have huv : dotProduct u v = 0 := by simp [dotProduct, Fin.sum_univ_five, u, v]; norm_num
    have hvv : dotProduct v v = 20 := by simp [dotProduct, Fin.sum_univ_five, v]; norm_num
    rw [huv, hvv, mul_zero, zero_smul, zero_sub, neg_smul]
  have hrank : Z.rank = 2 := by
    have hind2 : LinearIndependent ℝ ![u, v] := by
      rw [Fintype.linearIndependent_iff]; intro c hc i
      have h0 := congr_fun hc 0; have h1 := congr_fun hc 1
      simp only [Fin.sum_univ_two, Fin.isValue, Pi.zero_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, u, v] at h0 h1
      change c 0 * (-2) + c 1 * (-1) = 0 at h0
      change c 0 * (-1) + c 1 * 3 = 0 at h1
      have hc0 : c 0 = 0 := by linarith
      have hc1 : c 1 = 0 := by linarith
      fin_cases i <;> assumption
    have hrange : LinearMap.range Z.mulVecLin = Submodule.span ℝ (Set.range ![u, v]) := by
      apply le_antisymm
      · rintro _ ⟨w, rfl⟩; change Z *ᵥ w ∈ _
        rw [hmulVec, sub_eq_add_neg, ← neg_smul]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
      · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i
        · exact ⟨(1 / 400 : ℝ) • u, by
            change Z *ᵥ ((1 / 400 : ℝ) • u) = u
            rw [Matrix.mulVec_smul, hZu, smul_smul]; norm_num⟩
        · exact ⟨(-1 / 20 : ℝ) • v, by
            change Z *ᵥ ((-1 / 20 : ℝ) • v) = v
            rw [Matrix.mulVec_smul, hZv, smul_smul]; norm_num⟩
    rw [Matrix.rank, hrange, finrank_span_eq_card hind2, Fintype.card_fin]
  have htr : 0 < Z.trace := by
    rw [Matrix.trace]; simp [Z, Matrix.diag, Fin.sum_univ_five, u, v]; norm_num
  have hineq : ∀ i j : Fin 5, i ≠ j → 0 < Z i i + Z j j - Z i j - Z j i := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> (try exact absurd rfl hij) <;> (simp [Z, u, v]; norm_num)
  have hnot_psd : ¬ Z.PosSemidef := fun hpsd ↦ by
    have hnn := hpsd.dotProduct_mulVec_nonneg v
    simp only [star_trivial, hZv, dotProduct_smul, smul_eq_mul] at hnn
    have hvv : dotProduct v v = 20 := by simp [dotProduct, Fin.sum_univ_five, v]; norm_num
    rw [hvv] at hnn; norm_num at hnn
  exact ⟨x, y, Z, hind3, hsym, h1Z, hxZ, hyZ, hrank, htr, hineq, hnot_psd⟩

end RankTwoSharpness

section OpenConjectures

/-- Unconditional base cases of `Dynamics.DimensionPersistenceConjectureFor` for $N \le 5$. -/
theorem dimensionPersistenceConjectureFor_of_le_five {N : ℕ} (hN : N ≤ 5) :
    DimensionPersistenceConjectureFor N := by
  intro p d m mLim q qLim hm hq hm_pos hmLim_pos hcc hccLim hdim
  rcases Nat.le_or_eq_of_le_succ hN with hle4 | rfl
  · exact configDim_eq_of_tendsto_centralConfig_of_card_le_four hle4 hm hq
      (.of_forall hm_pos) hmLim_pos (.of_forall hcc) hccLim (.of_forall hdim)
  · exact configDim_eq_of_tendsto_seq_fin_five hm hq hm_pos hmLim_pos hcc hccLim hdim

/-- Unconditional base case $N = 5$ of `Dynamics.NoFlatDziobekConjectureFor`. -/
theorem noFlatDziobekConjectureFor_five : NoFlatDziobekConjectureFor 5 := by
  intro p m q lam hm hq hdim
  have h := rank_shiftedWintnerConley_add_configDim_eq_four_of_planar_five hm hq hdim
  omega

end OpenConjectures

end Dynamics

end Papers.«arxiv_2308_12901»
