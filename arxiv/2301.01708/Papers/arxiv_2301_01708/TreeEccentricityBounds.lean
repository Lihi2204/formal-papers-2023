module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iswar Mahato, M. Rajesh Kannan, "Extremal
   problems for the eccentricity matrices of complements of trees", arXiv:2301.01708 (v1),
   https://arxiv.org/abs/2301.01708. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01708.TreeEccentricitySecondEigenvalue

import PaperLib.Combinatorics.SimpleGraph.TreeSplitting

/-!
# Minimum $\mathcal{E}$-Energy of Trees (Theorem 2.8)

This module formalizes Theorem 2.8 (Section 2, `24-12-22.tex`, lines 237–241) of Iswar Mahato and
M. Rajesh Kannan, *Extremal problems for the eccentricity matrices of complements of trees*
(`arXiv:2301.01708v1`), under standard Lean axioms (and publicly re-exports Theorem 2.7 from
`TreeEccentricitySecondEigenvalue`):

- Orthonormal variational trace bound `two_mul_dotProduct_add_le_eccEnergy` and its partition
  specialization `two_mul_sqrt_add_sqrt_le_eccEnergy_of_partition`: for disjoint sets `P₁, P₂`
  excluding endpoints `v₀ ≠ vd`, `2√(∑ z ∈ P₁, (eccMatrix T v₀ z)^2) + 2√(∑ z ∈ P₂,
  (eccMatrix T vd z)^2) ≤ eccEnergy T`.
- Strict diameter-`≥ 4` lower bound `eccEnergy_gt_treeT3_zero_of_four_le_diam`, explicit small-order
  bounds `eccEnergy_pathGraph_five_gt` and `eccEnergy_six_gt_of_four_le_diam`, and star-graph
  strict lower bound `eccEnergy_canonicalStarGraph_gt_treeT3_zero` for `n ≥ 5`.
- Global sharp bound `eccEnergy_ge_treeT3_zero` and equality characterization
  `eccEnergy_eq_treeT3_zero_iff` for every finite tree on `n ≥ 5` vertices.

## Main declarations

- `two_mul_dotProduct_add_le_eccEnergy`
- `two_mul_sqrt_add_sqrt_le_eccEnergy_of_partition`
- `eccEnergy_gt_treeT3_zero_of_four_le_diam`
- `eccEnergy_pathGraph_five_gt`, `eccEnergy_six_gt_of_four_le_diam`
- `eccEnergy_canonicalStarGraph_gt_treeT3_zero`
- `eccEnergy_ge_treeT3_zero_of_three_le_diam`, `eccEnergy_eq_treeT3_zero_iff_of_three_le_diam`
- `eccEnergy_ge_treeT3_zero`, `eccEnergy_eq_treeT3_zero_iff`
- Active non-vacuity and sharpness witnesses: `treeT3_zero_one_eccEnergy_witness`,
  `pathGraph_five_eccEnergy_witness`, `not_eccEnergy_ge_canonicalStarGraph_three`.

## Source correspondence

- Section 2, Theorem 2.8 (`24-12-22.tex`, lines 237–241): `eccEnergy_ge_treeT3_zero`,
  `eccEnergy_eq_treeT3_zero_iff`.

## Formalization notes

None in the scope of this module.
-/

public section

open SimpleGraph
open scoped Finset Matrix

namespace Papers.arxiv_2301_01708

/-! ### 1. Orthonormal Variational Energy Bound and Minimum $\mathcal{E}$-Energy (Theorem 2.8) -/

section MinEccEnergy

/-- **Four-vector orthonormal variational bound for $\mathcal{E}$-energy**: for any finite graph `G`
and pairwise orthogonal unit vectors `x 0, x 1, x 2, x 3 : EuclideanSpace ℝ V`,
`∑ k : Fin 4, |⟪x k, (eccMatrix G).toEuclideanLin (x k)⟫_ℝ| ≤ eccEnergy G`; and in particular,
for pairwise orthogonal unit vectors `u₁, w₁, u₂, w₂ : V → ℝ`,
`2 * (u₁ ⬝ᵥ (eccMatrix G *ᵥ w₁)) + 2 * (u₂ ⬝ᵥ (eccMatrix G *ᵥ w₂)) ≤ eccEnergy G`. -/
theorem two_mul_dotProduct_add_le_eccEnergy {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (u₁ w₁ u₂ w₂ : V → ℝ)
    (hu₁ : u₁ ⬝ᵥ u₁ = 1) (hw₁ : w₁ ⬝ᵥ w₁ = 1)
    (hu₂ : u₂ ⬝ᵥ u₂ = 1) (hw₂ : w₂ ⬝ᵥ w₂ = 1)
    (huw₁ : u₁ ⬝ᵥ w₁ = 0) (hu₁₂ : u₁ ⬝ᵥ u₂ = 0) (huw₁₂ : u₁ ⬝ᵥ w₂ = 0)
    (hw₁₂ : w₁ ⬝ᵥ u₂ = 0) (hw₁w₂ : w₁ ⬝ᵥ w₂ = 0) (huw₂ : u₂ ⬝ᵥ w₂ = 0) :
    2 * (u₁ ⬝ᵥ (eccMatrix G *ᵥ w₁)) + 2 * (u₂ ⬝ᵥ (eccMatrix G *ᵥ w₂)) ≤ eccEnergy G := by
  let A : Matrix V V ℝ := eccMatrix G
  let hA : A.IsHermitian := isHermitian_eccMatrix G
  let s2 : ℝ := Real.sqrt 2
  have hs2_sq : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  let w : Fin 4 → V → ℝ := ![u₁ + w₁, u₁ - w₁, u₂ + w₂, u₂ - w₂]
  let v : Fin 4 → V → ℝ := fun k ↦ s2⁻¹ • w k
  let x : Fin 4 → EuclideanSpace ℝ V := fun k ↦ WithLp.toLp 2 (v k)
  have hv_inner : ∀ j k : Fin 4, inner ℝ (x j) (x k) = if j = k then 1 else 0 := by
    intro j k
    change (s2⁻¹ • w k) ⬝ᵥ (s2⁻¹ • w j) = if j = k then 1 else 0
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq, inv_pow,
      hs2_sq]
    have hcomm_uw1 : w₁ ⬝ᵥ u₁ = 0 := dotProduct_comm w₁ u₁ ▸ huw₁
    have hcomm_u12 : u₂ ⬝ᵥ u₁ = 0 := dotProduct_comm u₂ u₁ ▸ hu₁₂
    have hcomm_uw12 : w₂ ⬝ᵥ u₁ = 0 := dotProduct_comm w₂ u₁ ▸ huw₁₂
    have hcomm_w12 : u₂ ⬝ᵥ w₁ = 0 := dotProduct_comm u₂ w₁ ▸ hw₁₂
    have hcomm_w1w2 : w₂ ⬝ᵥ w₁ = 0 := dotProduct_comm w₂ w₁ ▸ hw₁w₂
    have hcomm_uw2 : w₂ ⬝ᵥ u₂ = 0 := dotProduct_comm w₂ u₂ ▸ huw₂
    fin_cases j <;> fin_cases k <;>
    · dsimp [w]
      simp only [add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub]
      linarith [hu₁, hw₁, hu₂, hw₂, huw₁, hcomm_uw1, hu₁₂, hcomm_u12, huw₁₂, hcomm_uw12,
        hw₁₂, hcomm_w12, hw₁w₂, hcomm_w1w2, huw₂, hcomm_uw2]
  have hx_ortho : Orthonormal ℝ x := orthonormal_iff_ite.mpr hv_inner
  let b := hA.eigenvectorBasis
  have hx_sum : ∀ k : Fin 4,
      |inner ℝ (x k) (WithLp.toLp 2 (A *ᵥ v k))| ≤
        ∑ i : V, |hA.eigenvalues i| * ‖inner ℝ (b i) (x k)‖ ^ 2 := by
    intro k
    have hrepr : x k = ∑ i : V, inner ℝ (b i) (x k) • b i := (b.sum_repr' (x k)).symm
    have hAx : WithLp.toLp 2 (A *ᵥ v k) =
        ∑ i : V, (hA.eigenvalues i * inner ℝ (b i) (x k)) • b i := by
      have hlin : (A.toEuclideanLin (x k)) = WithLp.toLp 2 (A *ᵥ v k) := rfl
      conv_lhs => rw [← hlin, hrepr]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul]
      have hbi : A.toEuclideanLin (b i) = hA.eigenvalues i • b i := by
        ext r
        exact congrFun (hA.mulVec_eigenvectorBasis i) r
      rw [hbi, smul_smul, mul_comm]
    have hinner_eq :
        inner ℝ (x k) (WithLp.toLp 2 (A *ᵥ v k)) =
          ∑ i : V, hA.eigenvalues i * ‖inner ℝ (b i) (x k)‖ ^ 2 := by
      rw [hAx, inner_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_smul_right, real_inner_comm (x k) (b i), Real.norm_eq_abs, sq_abs]
      ring
    rw [hinner_eq]
    calc |∑ i : V, hA.eigenvalues i * ‖inner ℝ (b i) (x k)‖ ^ 2|
        ≤ ∑ i : V, |hA.eigenvalues i * ‖inner ℝ (b i) (x k)‖ ^ 2| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : V, |hA.eigenvalues i| * ‖inner ℝ (b i) (x k)‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (sq_nonneg ‖inner ℝ (b i) (x k)‖)]
  have htrace_bound : ∑ k : Fin 4, |inner ℝ (x k) (WithLp.toLp 2 (A *ᵥ v k))| ≤ eccEnergy G := by
    calc ∑ k : Fin 4, |inner ℝ (x k) (WithLp.toLp 2 (A *ᵥ v k))|
        ≤ ∑ k : Fin 4, ∑ i : V, |hA.eigenvalues i| * ‖inner ℝ (b i) (x k)‖ ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ hx_sum k
      _ = ∑ i : V, |hA.eigenvalues i| * ∑ k : Fin 4, ‖inner ℝ (x k) (b i)‖ ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.mul_sum]
          refine congrArg (|hA.eigenvalues i| * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
          rw [real_inner_comm]
      _ ≤ ∑ i : V, |hA.eigenvalues i| * 1 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hbessel := hx_ortho.sum_inner_products_le (b i) (s := Finset.univ)
          have hnorm_bi : ‖b i‖ = 1 := b.orthonormal.norm_eq_one i
          simpa [hnorm_bi] using hbessel
      _ = eccEnergy G := by
          simp only [mul_one, eccEnergy_def, eccEigenvalues_def]
          rw [← Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)).symm]
          intro i; rfl
  have hpair : ∀ u z : V → ℝ,
      inner ℝ (WithLp.toLp 2 (s2⁻¹ • (u + z))) (WithLp.toLp 2 (A *ᵥ (s2⁻¹ • (u + z)))) -
        inner ℝ (WithLp.toLp 2 (s2⁻¹ • (u - z))) (WithLp.toLp 2 (A *ᵥ (s2⁻¹ • (u - z)))) =
      2 * (u ⬝ᵥ (A *ᵥ z)) := by
    intro u z
    change (A *ᵥ (s2⁻¹ • (u + z))) ⬝ᵥ (s2⁻¹ • (u + z)) -
      (A *ᵥ (s2⁻¹ • (u - z))) ⬝ᵥ (s2⁻¹ • (u - z)) = 2 * (u ⬝ᵥ (A *ᵥ z))
    simp only [Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_sub,
      smul_dotProduct, dotProduct_smul, add_dotProduct, dotProduct_add,
      sub_dotProduct, dotProduct_sub, smul_eq_mul]
    have hsym : (A *ᵥ u) ⬝ᵥ z = u ⬝ᵥ (A *ᵥ z) := by
      simp only [dotProduct, Matrix.mulVec]
      calc ∑ i, (∑ j, A i j * u j) * z i = ∑ i, ∑ j, A i j * u j * z i := by
            simp_rw [Finset.sum_mul]
        _ = ∑ j, ∑ i, u j * (A j i * z i) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hA.isSymm.apply j i]; ring
        _ = ∑ j, u j * ∑ i, A j i * z i := by simp_rw [← Finset.mul_sum]
    have hcomm : (A *ᵥ z) ⬝ᵥ u = u ⬝ᵥ (A *ᵥ z) := dotProduct_comm _ _
    have hs2_inv : s2⁻¹ * s2⁻¹ = 2⁻¹ := by rw [← mul_inv, ← sq, hs2_sq]
    linear_combination (2 * ((A *ᵥ u) ⬝ᵥ z + (A *ᵥ z) ⬝ᵥ u)) * hs2_inv + hsym + hcomm
  have hd01 :
      inner ℝ (x 0) (WithLp.toLp 2 (A *ᵥ v 0)) -
          inner ℝ (x 1) (WithLp.toLp 2 (A *ᵥ v 1)) =
        2 * (u₁ ⬝ᵥ (A *ᵥ w₁)) := hpair u₁ w₁
  have hd23 :
      inner ℝ (x 2) (WithLp.toLp 2 (A *ᵥ v 2)) -
          inner ℝ (x 3) (WithLp.toLp 2 (A *ᵥ v 3)) =
        2 * (u₂ ⬝ᵥ (A *ᵥ w₂)) := hpair u₂ w₂
  rw [Fin.sum_univ_four] at htrace_bound
  linarith [le_abs_self (inner ℝ (x 0) (WithLp.toLp 2 (A *ᵥ v 0))),
    neg_le_abs (inner ℝ (x 1) (WithLp.toLp 2 (A *ᵥ v 1))),
    le_abs_self (inner ℝ (x 2) (WithLp.toLp 2 (A *ᵥ v 2))),
    neg_le_abs (inner ℝ (x 3) (WithLp.toLp 2 (A *ᵥ v 3)))]

/-- **Partition variational bound for $\mathcal{E}$-energy**: given distinct endpoints `v₀ ≠ vd`
and disjoint subsets `P₁, P₂` excluding `v₀` and `vd` with positive row-entry square sums,
`2 * √(∑ z ∈ P₁, (eccMatrix T v₀ z)^2) + 2 * √(∑ z ∈ P₂, (eccMatrix T vd z)^2) ≤ eccEnergy T`. -/
theorem two_mul_sqrt_add_sqrt_le_eccEnergy_of_partition {V : Type*} [Fintype V]
    [DecidableEq V] {T : SimpleGraph V} (v₀ vd : V) (hne : v₀ ≠ vd)
    (P₁ P₂ : Finset V) (hdisj : Disjoint P₁ P₂) (hv₀₁ : v₀ ∉ P₁) (hv₀₂ : v₀ ∉ P₂)
    (hvd₁ : vd ∉ P₁) (hvd₂ : vd ∉ P₂)
    (hS₁ : 0 < ∑ z ∈ P₁, (eccMatrix T v₀ z) ^ 2)
    (hS₂ : 0 < ∑ z ∈ P₂, (eccMatrix T vd z) ^ 2) :
    2 * Real.sqrt (∑ z ∈ P₁, (eccMatrix T v₀ z) ^ 2) +
        2 * Real.sqrt (∑ z ∈ P₂, (eccMatrix T vd z) ^ 2) ≤
      eccEnergy T := by
  let S₁ : ℝ := ∑ z ∈ P₁, (eccMatrix T v₀ z) ^ 2
  let S₂ : ℝ := ∑ z ∈ P₂, (eccMatrix T vd z) ^ 2
  let u₁ : V → ℝ := Pi.single v₀ 1
  let u₂ : V → ℝ := Pi.single vd 1
  let w₁ : V → ℝ := fun z ↦ if z ∈ P₁ then eccMatrix T v₀ z / Real.sqrt S₁ else 0
  let w₂ : V → ℝ := fun z ↦ if z ∈ P₂ then eccMatrix T vd z / Real.sqrt S₂ else 0
  have hr1_pos : 0 < Real.sqrt S₁ := Real.sqrt_pos.mpr hS₁
  have hr2_pos : 0 < Real.sqrt S₂ := Real.sqrt_pos.mpr hS₂
  have hr1_sq : Real.sqrt S₁ ^ 2 = S₁ := Real.sq_sqrt hS₁.le
  have hr2_sq : Real.sqrt S₂ ^ 2 = S₂ := Real.sq_sqrt hS₂.le
  have hu₁ : u₁ ⬝ᵥ u₁ = 1 := by simp [u₁]
  have hu₂ : u₂ ⬝ᵥ u₂ = 1 := by simp [u₂]
  have hw₁ : w₁ ⬝ᵥ w₁ = 1 := by
    calc w₁ ⬝ᵥ w₁ = ∑ z ∈ P₁, (eccMatrix T v₀ z / Real.sqrt S₁) ^ 2 := by
          simp [w₁, dotProduct, sq, Finset.sum_ite_mem]
      _ = S₁ / Real.sqrt S₁ ^ 2 := by
          simp only [div_pow, ← Finset.sum_div]; rfl
      _ = 1 := by rw [hr1_sq, div_self hS₁.ne']
  have hw₂ : w₂ ⬝ᵥ w₂ = 1 := by
    calc w₂ ⬝ᵥ w₂ = ∑ z ∈ P₂, (eccMatrix T vd z / Real.sqrt S₂) ^ 2 := by
          simp [w₂, dotProduct, sq, Finset.sum_ite_mem]
      _ = S₂ / Real.sqrt S₂ ^ 2 := by
          simp only [div_pow, ← Finset.sum_div]; rfl
      _ = 1 := by rw [hr2_sq, div_self hS₂.ne']
  have huw₁ : u₁ ⬝ᵥ w₁ = 0 := by simp [u₁, w₁, hv₀₁]
  have hu₁₂ : u₁ ⬝ᵥ u₂ = 0 := by simp [u₁, u₂, hne]
  have huw₁₂ : u₁ ⬝ᵥ w₂ = 0 := by simp [u₁, w₂, hv₀₂]
  have hw₁₂ : w₁ ⬝ᵥ u₂ = 0 := by simp [w₁, u₂, hvd₁]
  have huw₂ : u₂ ⬝ᵥ w₂ = 0 := by simp [u₂, w₂, hvd₂]
  have hw₁w₂ : w₁ ⬝ᵥ w₂ = 0 := by
    rw [dotProduct]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    by_cases hz₁ : z ∈ P₁
    · have hz₂ : z ∉ P₂ := Finset.disjoint_left.mp hdisj hz₁
      simp [w₁, w₂, hz₁, hz₂]
    · simp [w₁, hz₁]
  have hbound := two_mul_dotProduct_add_le_eccEnergy T u₁ w₁ u₂ w₂
    hu₁ hw₁ hu₂ hw₂ huw₁ hu₁₂ huw₁₂ hw₁₂ hw₁w₂ huw₂
  have hval₁ : u₁ ⬝ᵥ (eccMatrix T *ᵥ w₁) = Real.sqrt S₁ := by
    calc u₁ ⬝ᵥ (eccMatrix T *ᵥ w₁) = (eccMatrix T *ᵥ w₁) v₀ := by simp [u₁]
      _ = ∑ z ∈ P₁, eccMatrix T v₀ z * (eccMatrix T v₀ z / Real.sqrt S₁) := by
          simp [Matrix.mulVec, dotProduct, w₁, Finset.sum_ite_mem]
      _ = S₁ / Real.sqrt S₁ := by
          simp only [← mul_div_assoc, ← sq, ← Finset.sum_div]; rfl
      _ = Real.sqrt S₁ := by
          rw [div_eq_iff hr1_pos.ne', ← sq, hr1_sq]
  have hval₂ : u₂ ⬝ᵥ (eccMatrix T *ᵥ w₂) = Real.sqrt S₂ := by
    calc u₂ ⬝ᵥ (eccMatrix T *ᵥ w₂) = (eccMatrix T *ᵥ w₂) vd := by simp [u₂]
      _ = ∑ z ∈ P₂, eccMatrix T vd z * (eccMatrix T vd z / Real.sqrt S₂) := by
          simp [Matrix.mulVec, dotProduct, w₂, Finset.sum_ite_mem]
      _ = S₂ / Real.sqrt S₂ := by
          simp only [← mul_div_assoc, ← sq, ← Finset.sum_div]; rfl
      _ = Real.sqrt S₂ := by
          rw [div_eq_iff hr2_pos.ne', ← sq, hr2_sq]
  rw [hval₁, hval₂] at hbound
  exact hbound

private lemma eccEnergy_treeT3_zero_sq_le_linear {n : ℕ} (hn : 4 ≤ n) :
    13 * (n : ℝ) - 35 + 8 * Real.sqrt ((n : ℝ) - 3) ≤ 15 * (n : ℝ) - 33 := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hsq : (2 * ((n : ℝ) - 3) + 8) ^ 2 - 64 * ((n : ℝ) - 3) =
      4 * ((n : ℝ) - 7) ^ 2 := by ring
  have hle : 8 * Real.sqrt ((n : ℝ) - 3) ≤ 2 * ((n : ℝ) - 3) + 8 := by
    have h1 : (8 * Real.sqrt ((n : ℝ) - 3)) ^ 2 ≤ (2 * ((n : ℝ) - 3) + 8) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      nlinarith [sq_nonneg ((n : ℝ) - 7)]
    nlinarith [Real.sqrt_nonneg ((n : ℝ) - 3)]
  linarith

private lemma branch_dist_on_diamPath {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {v₀ vd : V} (hdiam : T.dist v₀ vd = T.diam) (z : V) :
    ∃ m ≤ T.diam,
      T.dist z v₀ = T.dist z ((hT.uniquePath v₀ vd).getVert m) + m ∧
      T.dist z vd = T.dist z ((hT.uniquePath v₀ vd).getVert m) + (T.diam - m) := by
  let p := hT.uniquePath v₀ vd
  have hp_len : p.length = T.diam := (hT.uniquePath_length_eq_dist v₀ vd).trans hdiam
  have hp_dist : p.length = T.dist v₀ vd := hT.uniquePath_length_eq_dist v₀ vd
  let H := hT.pathSubgraph v₀ vd
  have hH : H.IsSubtree := hT.isSubtree_pathSubgraph v₀ vd
  let w := hT.nearestSubtreeVertex hH z
  have hw_supp : w.1 ∈ p.support := hT.mem_verts_pathSubgraph_iff.mp w.2
  obtain ⟨m, hm_eq, hm_le⟩ := Walk.mem_support_iff_exists_getVert.mp hw_supp
  rw [hp_len] at hm_le
  refine ⟨m, hm_le, ?_, ?_⟩
  · have hv0_H : v₀ ∈ H.verts := hT.left_mem_verts_pathSubgraph v₀ vd
    have hsp := hT.nearestSubtreeVertex_spec hH z ⟨v₀, hv0_H⟩
    have hwm : T.dist w.1 v₀ = m := by
      calc T.dist w.1 v₀ = T.dist (p.getVert m) (p.getVert 0) := by rw [hm_eq, Walk.getVert_zero]
        _ = m := by
          rw [dist_getVert_eq_natAbs_sub hp_dist (by rw [hp_len]; exact hm_le) (Nat.zero_le _)]
          omega
    dsimp at hsp
    rw [hwm, ← hm_eq] at hsp
    exact hsp
  · have hvd_H : vd ∈ H.verts := hT.right_mem_verts_pathSubgraph v₀ vd
    have hsp := hT.nearestSubtreeVertex_spec hH z ⟨vd, hvd_H⟩
    have hwm : T.dist w.1 vd = T.diam - m := by
      calc T.dist w.1 vd = T.dist (p.getVert m) (p.getVert p.length) := by
            rw [hm_eq, Walk.getVert_length]
        _ = T.diam - m := by
          rw [dist_getVert_eq_natAbs_sub hp_dist (by rw [hp_len]; exact hm_le) le_rfl, hp_len]
          omega
    dsimp at hsp
    rw [hwm, ← hm_eq] at hsp
    exact hsp

private lemma diam_eq_four_eccEnergy_sq_bound {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (hd : T.diam = 4) :
    ∃ (k m : ℕ) (R : ℝ),
      k + m + 5 = Fintype.card V ∧
      0 ≤ R ∧
      2 * R ≤ eccEnergy T ∧
      (13 + 9 * ((m / 2 : ℕ) : ℝ)) + (9 + 9 * ((m - m / 2 : ℕ) : ℝ)) + 16 * (k : ℝ) +
          2 * Real.sqrt
            ((13 + 9 * ((m / 2 : ℕ) : ℝ)) * (9 + 9 * ((m - m / 2 : ℕ) : ℝ)) + 144 * (k : ℝ)) ≤
        R ^ 2 := by
  have : Nonempty V := hT.connected.nonempty
  obtain ⟨v₀, vd, hdiam⟩ := T.exists_dist_eq_diam
  let p := hT.uniquePath v₀ vd
  have hp_len : p.length = 4 := (hT.uniquePath_length_eq_dist v₀ vd).trans (hdiam.trans hd)
  have hp_dist : p.length = T.dist v₀ vd := hT.uniquePath_length_eq_dist v₀ vd
  let v1 := p.getVert 1
  let v2 := p.getVert 2
  let v3 := p.getVert 3
  have hv0_eq : p.getVert 0 = v₀ := by simp [p]
  have hvd_eq : p.getVert 4 = vd := by rw [← hp_len, Walk.getVert_length]
  have hdist_p : ∀ i j : ℕ, i ≤ 4 → j ≤ 4 →
      T.dist (p.getVert i) (p.getVert j) = ((i : ℤ) - (j : ℤ)).natAbs := fun i j hi hj ↦
    dist_getVert_eq_natAbs_sub hp_dist (by rw [hp_len]; exact hi) (by rw [hp_len]; exact hj)
  have hv_ne :
      v₀ ≠ vd ∧ v₀ ≠ v1 ∧ v₀ ≠ v2 ∧ v₀ ≠ v3 ∧ vd ≠ v1 ∧ vd ≠ v2 ∧ vd ≠ v3 ∧
        v1 ≠ v2 ∧ v1 ≠ v3 ∧ v2 ≠ v3 := by
    have hnd : ∀ {a b : V}, 0 < T.dist a b → a ≠ b := fun h hEq ↦ by
      subst hEq; simp at h
    refine ⟨hnd (by rw [hdiam, hd]; omega),
      hnd (by rw [← hv0_eq, hdist_p 0 1 (by decide) (by decide)]; decide),
      hnd (by rw [← hv0_eq, hdist_p 0 2 (by decide) (by decide)]; decide),
      hnd (by rw [← hv0_eq, hdist_p 0 3 (by decide) (by decide)]; decide),
      hnd (by rw [← hvd_eq, hdist_p 4 1 (by decide) (by decide)]; decide),
      hnd (by rw [← hvd_eq, hdist_p 4 2 (by decide) (by decide)]; decide),
      hnd (by rw [← hvd_eq, hdist_p 4 3 (by decide) (by decide)]; decide),
      hnd (by rw [hdist_p 1 2 (by decide) (by decide)]; decide),
      hnd (by rw [hdist_p 1 3 (by decide) (by decide)]; decide),
      hnd (by rw [hdist_p 2 3 (by decide) (by decide)]; decide)⟩
  let Q₁ : Finset V := Finset.univ.filter fun z ↦
    z ≠ v₀ ∧ z ≠ vd ∧ z ≠ v1 ∧ z ≠ v2 ∧ z ≠ v3 ∧ T.dist z vd < T.dist z v₀
  let Q₂ : Finset V := Finset.univ.filter fun z ↦
    z ≠ v₀ ∧ z ≠ vd ∧ z ≠ v1 ∧ z ≠ v2 ∧ z ≠ v3 ∧ T.dist z v₀ < T.dist z vd
  let M : Finset V := Finset.univ.filter fun z ↦
    z ≠ v₀ ∧ z ≠ vd ∧ z ≠ v1 ∧ z ≠ v2 ∧ z ≠ v3 ∧ T.dist z v₀ = T.dist z vd
  have hed : T.ediam ≠ ⊤ := T.connected_iff_ediam_ne_top.mp hT.connected
  have hz_branch : ∀ z : V, z ≠ v₀ → z ≠ vd → z ≠ v1 → z ≠ v2 → z ≠ v3 →
      (z ∈ Q₁ ∧ T.dist z v₀ = 4 ∧ T.dist z vd < 4) ∨
      (z ∈ Q₂ ∧ T.dist z vd = 4 ∧ T.dist z v₀ < 4) ∨
      (z ∈ M ∧ 3 ≤ T.dist z v₀ ∧ T.dist z v₀ = T.dist z vd) := by
    intro z hz0 hzd hz1 hz2 hz3
    obtain ⟨m, hm_le, hm0, hmd⟩ := branch_dist_on_diamPath hT hdiam z
    have hz0_le : T.dist z v₀ ≤ 4 := hd ▸ dist_le_diam hed
    have hzd_le : T.dist z vd ≤ 4 := hd ▸ dist_le_diam hed
    rw [hd] at hm_le hmd
    have hm_cases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
    rcases hm_cases with rfl | rfl | rfl | rfl | rfl
    · exfalso
      rw [Walk.getVert_zero] at hmd
      have hz_eq0 : T.dist z v₀ = 0 := by omega
      exact hz0 (hT.connected.dist_eq_zero_iff.mp hz_eq0)
    · have hdist1 : 1 ≤ T.dist z v1 := hT.connected.pos_dist_of_ne hz1
      have hv1_dist : T.dist z v1 = 1 := by
        change T.dist z vd = T.dist z v1 + (4 - 1) at hmd; omega
      have hzd_eq : T.dist z vd = 4 := by
        change T.dist z vd = T.dist z v1 + (4 - 1) at hmd; omega
      have hz0_eq : T.dist z v₀ = 2 := by
        change T.dist z v₀ = T.dist z v1 + 1 at hm0; omega
      refine Or.inr (Or.inl ⟨?_, hzd_eq, by omega⟩)
      simp only [Q₂, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hz0, hzd, hz1, hz2, hz3, by omega⟩
    · have hdist2 : 1 ≤ T.dist z v2 := hT.connected.pos_dist_of_ne hz2
      have hcomm : T.dist z v₀ = T.dist z vd := by
        change T.dist z v₀ = T.dist z v2 + 2 at hm0
        change T.dist z vd = T.dist z v2 + (4 - 2) at hmd
        omega
      refine Or.inr (Or.inr ⟨?_, by change T.dist z v₀ = T.dist z v2 + 2 at hm0; omega, hcomm⟩)
      simp only [M, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hz0, hzd, hz1, hz2, hz3, hcomm⟩
    · have hdist3 : 1 ≤ T.dist z v3 := hT.connected.pos_dist_of_ne hz3
      have hv3_dist : T.dist z v3 = 1 := by
        change T.dist z v₀ = T.dist z v3 + 3 at hm0; omega
      have hz0_eq : T.dist z v₀ = 4 := by
        change T.dist z v₀ = T.dist z v3 + 3 at hm0; omega
      have hzd_eq : T.dist z vd = 2 := by
        change T.dist z vd = T.dist z v3 + (4 - 3) at hmd; omega
      refine Or.inl ⟨?_, hz0_eq, by omega⟩
      simp only [Q₁, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hz0, hzd, hz1, hz2, hz3, by omega⟩
    · exfalso
      change T.dist z v₀ = T.dist z (p.getVert 4) + 4 at hm0
      rw [hvd_eq] at hm0
      have hz_eqd : T.dist z vd = 0 := by omega
      exact hzd (hT.connected.dist_eq_zero_iff.mp hz_eqd)
  let Mlist := M.toList
  have hMlen : Mlist.length = M.card := Finset.length_toList M
  let idxM : ℕ := M.card / 2
  let M₁ : Finset V := (Mlist.take idxM).toFinset
  let M₂ : Finset V := (Mlist.drop idxM).toFinset
  have hM_nd : Mlist.Nodup := Finset.nodup_toList M
  have hM_disj : Disjoint M₁ M₂ := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rw [List.mem_toFinset] at hz1 hz2
    have hsplit : Mlist = Mlist.take idxM ++ Mlist.drop idxM :=
      (List.take_append_drop idxM Mlist).symm
    rw [hsplit, List.nodup_append] at hM_nd
    exact hM_nd.2.2 z hz1 z hz2 rfl
  have hM_union : M₁ ∪ M₂ = M := by
    ext z
    simp only [M₁, M₂, Finset.mem_union, List.mem_toFinset, ← List.mem_append,
      List.take_append_drop, Mlist, Finset.mem_toList]
  have hM₁_card : M₁.card = M.card / 2 := by
    rw [List.toFinset_card_of_nodup ((List.take_append_drop idxM Mlist ▸ hM_nd).of_append_left),
      List.length_take, hMlen]
    exact Nat.min_eq_left (Nat.div_le_self _ _)
  have hM₂_card : M₂.card = M.card - M.card / 2 := by
    rw [List.toFinset_card_of_nodup ((List.take_append_drop idxM Mlist ▸ hM_nd).of_append_right),
      List.length_drop, hMlen]
  have hM_sub : M₁ ⊆ M ∧ M₂ ⊆ M := ⟨fun z hz ↦ hM_union ▸ Finset.mem_union_left M₂ hz,
    fun z hz ↦ hM_union ▸ Finset.mem_union_right M₁ hz⟩
  let P₁ : Finset V := insert v2 (insert v3 (Q₁ ∪ M₁))
  let P₂ : Finset V := insert v1 (Q₂ ∪ M₂)
  have hv_mem_not :
      v₀ ∉ P₁ ∧ v₀ ∉ P₂ ∧ vd ∉ P₁ ∧ vd ∉ P₂ := by
    have hv₀M : v₀ ∉ M := by simp [M]
    have hvdM : vd ∉ M := by simp [M]
    have hv₀Q₁ : v₀ ∉ Q₁ := by simp [Q₁]
    have hv₀Q₂ : v₀ ∉ Q₂ := by simp [Q₂]
    have hvdQ₁ : vd ∉ Q₁ := by simp [Q₁]
    have hvdQ₂ : vd ∉ Q₂ := by simp [Q₂]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [P₁, Finset.mem_insert, Finset.mem_union]
      rintro (h | h | h | h)
      · exact hv_ne.2.2.1 h
      · exact hv_ne.2.2.2.1 h
      · exact hv₀Q₁ h
      · exact hv₀M (hM_sub.1 h)
    · simp only [P₂, Finset.mem_insert, Finset.mem_union]
      rintro (h | h | h)
      · exact hv_ne.2.1 h
      · exact hv₀Q₂ h
      · exact hv₀M (hM_sub.2 h)
    · simp only [P₁, Finset.mem_insert, Finset.mem_union]
      rintro (h | h | h | h)
      · exact hv_ne.2.2.2.2.2.1 h
      · exact hv_ne.2.2.2.2.2.2.1 h
      · exact hvdQ₁ h
      · exact hvdM (hM_sub.1 h)
    · simp only [P₂, Finset.mem_insert, Finset.mem_union]
      rintro (h | h | h)
      · exact hv_ne.2.2.2.2.1 h
      · exact hvdQ₂ h
      · exact hvdM (hM_sub.2 h)
  have hP_disj : Disjoint P₁ P₂ := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    simp only [P₁, Finset.mem_insert, Finset.mem_union] at hz1
    simp only [P₂, Finset.mem_insert, Finset.mem_union] at hz2
    rcases hz1 with rfl | rfl | hz1 | hz1
    · rcases hz2 with h | h | h
      · exact hv_ne.2.2.2.2.2.2.2.1 h.symm
      · exact (Finset.mem_filter.mp h).2.2.2.2.1 rfl
      · exact (Finset.mem_filter.mp (hM_sub.2 h)).2.2.2.2.1 rfl
    · rcases hz2 with h | h | h
      · exact hv_ne.2.2.2.2.2.2.2.2.1 h.symm
      · exact (Finset.mem_filter.mp h).2.2.2.2.2.1 rfl
      · exact (Finset.mem_filter.mp (hM_sub.2 h)).2.2.2.2.2.1 rfl
    · have hz1' := Finset.mem_filter.mp hz1
      rcases hz2 with rfl | hz2 | hz2
      · exact hz1'.2.2.2.1 rfl
      · have hz2' := Finset.mem_filter.mp hz2; omega
      · have hz2' := Finset.mem_filter.mp (hM_sub.2 hz2); omega
    · have hz1' := Finset.mem_filter.mp (hM_sub.1 hz1)
      rcases hz2 with rfl | hz2 | hz2
      · exact hz1'.2.2.2.1 rfl
      · have hz2' := Finset.mem_filter.mp hz2; omega
      · exact Finset.disjoint_left.mp hM_disj hz1 hz2
  have hd_pos : 1 ≤ T.diam := by omega
  have h_sum1 :
      13 + 16 * (Q₁.card : ℝ) + 9 * (M₁.card : ℝ) ≤ ∑ z ∈ P₁, (eccMatrix T v₀ z) ^ 2 := by
    have hv2_notin : v2 ∉ insert v3 (Q₁ ∪ M₁) := by
      simp only [Finset.mem_insert, Finset.mem_union]
      rintro (h | h | h)
      · exact hv_ne.2.2.2.2.2.2.2.2.2 h
      · exact (Finset.mem_filter.mp h).2.2.2.2.1 rfl
      · exact (Finset.mem_filter.mp (hM_sub.1 h)).2.2.2.2.1 rfl
    have hv3_notin : v3 ∉ Q₁ ∪ M₁ := by
      simp only [Finset.mem_union]
      rintro (h | h)
      · exact (Finset.mem_filter.mp h).2.2.2.2.2.1 rfl
      · exact (Finset.mem_filter.mp (hM_sub.1 h)).2.2.2.2.2.1 rfl
    have hQM_disj : Disjoint Q₁ M₁ := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      have h1 := (Finset.mem_filter.mp hz1).2.2.2.2.2.2
      have h2 := (Finset.mem_filter.mp (hM_sub.1 hz2)).2.2.2.2.2.2
      omega
    rw [show P₁ = insert v2 (insert v3 (Q₁ ∪ M₁)) from rfl, Finset.sum_insert hv2_notin,
      Finset.sum_insert hv3_notin, Finset.sum_union hQM_disj]
    have hd20 : T.dist v2 v₀ = 2 := by rw [← hv0_eq, hdist_p 2 0 (by decide) (by decide)]; rfl
    have hd24 : T.dist v2 vd = 2 := by rw [← hvd_eq, hdist_p 2 4 (by decide) (by decide)]; rfl
    have hv2_eq : (eccMatrix T v₀ v2) ^ 2 = 4 := by
      rw [eccMatrix_diam_endpoint_left hT hdiam hd_pos (z := v2) (by omega), hd20]
      norm_num
    have hd30 : T.dist v3 v₀ = 3 := by rw [← hv0_eq, hdist_p 3 0 (by decide) (by decide)]; rfl
    have hd34 : T.dist v3 vd = 1 := by rw [← hvd_eq, hdist_p 3 4 (by decide) (by decide)]; rfl
    have hv3_eq : (eccMatrix T v₀ v3) ^ 2 = 9 := by
      rw [eccMatrix_diam_endpoint_left hT hdiam hd_pos (z := v3) (by omega), hd30]
      norm_num
    have hQ₁_ge : 16 * (Q₁.card : ℝ) ≤ ∑ z ∈ Q₁, (eccMatrix T v₀ z) ^ 2 := by
      calc 16 * (Q₁.card : ℝ) = ∑ _z ∈ Q₁, (16 : ℝ) := by simp [mul_comm]
        _ ≤ ∑ z ∈ Q₁, (eccMatrix T v₀ z) ^ 2 := by
          refine Finset.sum_le_sum fun z hz ↦ ?_
          have hz' := Finset.mem_filter.mp hz
          rcases hz_branch z hz'.2.1 hz'.2.2.1 hz'.2.2.2.1 hz'.2.2.2.2.1 hz'.2.2.2.2.2.1 with
            ⟨_, hz0, _⟩ | ⟨hzQ₂, _, _⟩ | ⟨hzM, _, _⟩
          · rw [eccMatrix_diam_endpoint_left hT hdiam hd_pos (z := z) hz'.2.2.2.2.2.2.le, hz0]
            norm_num
          · have := (Finset.mem_filter.mp hzQ₂).2.2.2.2.2.2; omega
          · have := (Finset.mem_filter.mp hzM).2.2.2.2.2.2; omega
    have hM₁_ge : 9 * (M₁.card : ℝ) ≤ ∑ z ∈ M₁, (eccMatrix T v₀ z) ^ 2 := by
      calc 9 * (M₁.card : ℝ) = ∑ _z ∈ M₁, (9 : ℝ) := by simp [mul_comm]
        _ ≤ ∑ z ∈ M₁, (eccMatrix T v₀ z) ^ 2 := by
          refine Finset.sum_le_sum fun z hz ↦ ?_
          have hzM := hM_sub.1 hz
          have hz' := Finset.mem_filter.mp hzM
          rcases hz_branch z hz'.2.1 hz'.2.2.1 hz'.2.2.2.1 hz'.2.2.2.2.1 hz'.2.2.2.2.2.1 with
            ⟨hzQ₁, _, _⟩ | ⟨hzQ₂, _, _⟩ | ⟨_, h3, hcomm⟩
          · have := (Finset.mem_filter.mp hzQ₁).2.2.2.2.2.2; omega
          · have := (Finset.mem_filter.mp hzQ₂).2.2.2.2.2.2; omega
          · rw [eccMatrix_diam_endpoint_left hT hdiam hd_pos (z := z) hcomm.ge]
            have h3' : (3 : ℝ) ≤ T.dist z v₀ := by exact_mod_cast h3
            nlinarith
    linarith
  have h_sum2 :
      9 + 16 * (Q₂.card : ℝ) + 9 * (M₂.card : ℝ) ≤ ∑ z ∈ P₂, (eccMatrix T vd z) ^ 2 := by
    have hv1_notin : v1 ∉ Q₂ ∪ M₂ := by
      simp only [Finset.mem_union]
      rintro (h | h)
      · exact (Finset.mem_filter.mp h).2.2.2.1 rfl
      · exact (Finset.mem_filter.mp (hM_sub.2 h)).2.2.2.1 rfl
    have hQM_disj : Disjoint Q₂ M₂ := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      have h1 := (Finset.mem_filter.mp hz1).2.2.2.2.2.2
      have h2 := (Finset.mem_filter.mp (hM_sub.2 hz2)).2.2.2.2.2.2
      omega
    rw [show P₂ = insert v1 (Q₂ ∪ M₂) from rfl, Finset.sum_insert hv1_notin,
      Finset.sum_union hQM_disj]
    have hd10 : T.dist v1 v₀ = 1 := by rw [← hv0_eq, hdist_p 1 0 (by decide) (by decide)]; rfl
    have hd14 : T.dist v1 vd = 3 := by rw [← hvd_eq, hdist_p 1 4 (by decide) (by decide)]; rfl
    have hv1_eq : (eccMatrix T vd v1) ^ 2 = 9 := by
      rw [eccMatrix_diam_endpoint_right hT hdiam hd_pos (z := v1) (by omega), hd14]
      norm_num
    have hQ₂_ge : 16 * (Q₂.card : ℝ) ≤ ∑ z ∈ Q₂, (eccMatrix T vd z) ^ 2 := by
      calc 16 * (Q₂.card : ℝ) = ∑ _z ∈ Q₂, (16 : ℝ) := by simp [mul_comm]
        _ ≤ ∑ z ∈ Q₂, (eccMatrix T vd z) ^ 2 := by
          refine Finset.sum_le_sum fun z hz ↦ ?_
          have hz' := Finset.mem_filter.mp hz
          rcases hz_branch z hz'.2.1 hz'.2.2.1 hz'.2.2.2.1 hz'.2.2.2.2.1 hz'.2.2.2.2.2.1 with
            ⟨hzQ₁, _, _⟩ | ⟨_, hzd, _⟩ | ⟨hzM, _, _⟩
          · have := (Finset.mem_filter.mp hzQ₁).2.2.2.2.2.2; omega
          · rw [eccMatrix_diam_endpoint_right hT hdiam hd_pos (z := z) hz'.2.2.2.2.2.2.le, hzd]
            norm_num
          · have := (Finset.mem_filter.mp hzM).2.2.2.2.2.2; omega
    have hM₂_ge : 9 * (M₂.card : ℝ) ≤ ∑ z ∈ M₂, (eccMatrix T vd z) ^ 2 := by
      calc 9 * (M₂.card : ℝ) = ∑ _z ∈ M₂, (9 : ℝ) := by simp [mul_comm]
        _ ≤ ∑ z ∈ M₂, (eccMatrix T vd z) ^ 2 := by
          refine Finset.sum_le_sum fun z hz ↦ ?_
          have hzM := hM_sub.2 hz
          have hz' := Finset.mem_filter.mp hzM
          rcases hz_branch z hz'.2.1 hz'.2.2.1 hz'.2.2.2.1 hz'.2.2.2.2.1 hz'.2.2.2.2.2.1 with
            ⟨hzQ₁, _, _⟩ | ⟨hzQ₂, _, _⟩ | ⟨_, h3, hcomm⟩
          · have := (Finset.mem_filter.mp hzQ₁).2.2.2.2.2.2; omega
          · have := (Finset.mem_filter.mp hzQ₂).2.2.2.2.2.2; omega
          · rw [eccMatrix_diam_endpoint_right hT hdiam hd_pos (z := z) hcomm.le, ← hcomm]
            have h3' : (3 : ℝ) ≤ T.dist z v₀ := by exact_mod_cast h3
            nlinarith
    linarith
  have hS₁_pos : 0 < ∑ z ∈ P₁, (eccMatrix T v₀ z) ^ 2 := by
    linarith [Nat.cast_nonneg (α := ℝ) Q₁.card, Nat.cast_nonneg (α := ℝ) M₁.card]
  have hS₂_pos : 0 < ∑ z ∈ P₂, (eccMatrix T vd z) ^ 2 := by
    linarith [Nat.cast_nonneg (α := ℝ) Q₂.card, Nat.cast_nonneg (α := ℝ) M₂.card]
  have hvar := two_mul_sqrt_add_sqrt_le_eccEnergy_of_partition v₀ vd hv_ne.1
    P₁ P₂ hP_disj hv_mem_not.1 hv_mem_not.2.1 hv_mem_not.2.2.1 hv_mem_not.2.2.2 hS₁_pos hS₂_pos
  have hpart_card : Q₁.card + Q₂.card + M.card + 5 = Fintype.card V := by
    let spine5 : Finset V := {v₀, vd, v1, v2, v3}
    have hsp_card : spine5.card = 5 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
        simp [hv_ne.1, hv_ne.2.1, hv_ne.2.2.1, hv_ne.2.2.2.1, hv_ne.2.2.2.2.1,
          hv_ne.2.2.2.2.2.1, hv_ne.2.2.2.2.2.2.1, hv_ne.2.2.2.2.2.2.2.1,
          hv_ne.2.2.2.2.2.2.2.2.1, hv_ne.2.2.2.2.2.2.2.2.2]
    have hdisj_QM : Disjoint (Q₁ ∪ Q₂) M := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      have hm := (Finset.mem_filter.mp hz2).2.2.2.2.2.2
      rcases Finset.mem_union.mp hz1 with h1 | h2
      · have := (Finset.mem_filter.mp h1).2.2.2.2.2.2; omega
      · have := (Finset.mem_filter.mp h2).2.2.2.2.2.2; omega
    have hdisj_Q12 : Disjoint Q₁ Q₂ := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      have h1 := (Finset.mem_filter.mp hz1).2.2.2.2.2.2
      have h2 := (Finset.mem_filter.mp hz2).2.2.2.2.2.2
      omega
    have hdisj_sp : Disjoint (Q₁ ∪ Q₂ ∪ M) spine5 := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      simp only [spine5, Finset.mem_insert, Finset.mem_singleton] at hz2
      rcases Finset.mem_union.mp hz1 with h | h
      · rcases Finset.mem_union.mp h with h1 | h2
        · have hz' := (Finset.mem_filter.mp h1).2
          rcases hz2 with rfl | rfl | rfl | rfl | rfl <;> tauto
        · have hz' := (Finset.mem_filter.mp h2).2
          rcases hz2 with rfl | rfl | rfl | rfl | rfl <;> tauto
      · have hz' := (Finset.mem_filter.mp h).2
        rcases hz2 with rfl | rfl | rfl | rfl | rfl <;> tauto
    have huniv : Q₁ ∪ Q₂ ∪ M ∪ spine5 = Finset.univ := by
      ext z
      simp only [Finset.mem_univ, iff_true, Finset.mem_union, spine5, Finset.mem_insert,
        Finset.mem_singleton]
      by_cases hsp : z = v₀ ∨ z = vd ∨ z = v1 ∨ z = v2 ∨ z = v3
      · exact Or.inr hsp
      · push Not at hsp
        rcases hz_branch z hsp.1 hsp.2.1 hsp.2.2.1 hsp.2.2.2.1 hsp.2.2.2.2 with
          ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · exact Or.inl (Or.inl (Or.inl h))
        · exact Or.inl (Or.inl (Or.inr h))
        · exact Or.inl (Or.inr h)
    have hc := congrArg Finset.card huniv
    rw [Finset.card_union_of_disjoint hdisj_sp, Finset.card_union_of_disjoint hdisj_QM,
      Finset.card_union_of_disjoint hdisj_Q12, hsp_card, Finset.card_univ] at hc
    exact hc
  let k : ℕ := Q₁.card + Q₂.card
  let m : ℕ := M.card
  let A : ℝ := 13 + 9 * ((m / 2 : ℕ) : ℝ)
  let B : ℝ := 9 + 9 * ((m - m / 2 : ℕ) : ℝ)
  let R : ℝ :=
    Real.sqrt (∑ z ∈ P₁, (eccMatrix T v₀ z) ^ 2) +
      Real.sqrt (∑ z ∈ P₂, (eccMatrix T vd z) ^ 2)
  have hM₁_r : (M₁.card : ℝ) = ((m / 2 : ℕ) : ℝ) := by rw [hM₁_card]
  have hM₂_r : (M₂.card : ℝ) = ((m - m / 2 : ℕ) : ℝ) := by rw [hM₂_card]
  refine ⟨k, m, R, hpart_card, by positivity, by dsimp only [R]; linarith, ?_⟩
  change A + B + 16 * (k : ℝ) + 2 * Real.sqrt (A * B + 144 * (k : ℝ)) ≤ R ^ 2
  have hAB_le :
      A * B + 144 * (k : ℝ) ≤
        (∑ z ∈ P₁, (eccMatrix T v₀ z) ^ 2) * (∑ z ∈ P₂, (eccMatrix T vd z) ^ 2) := by
    have hA_ge : 9 ≤ A := by
      dsimp only [A]; linarith [Nat.cast_nonneg (α := ℝ) (m / 2)]
    have hB_ge : 9 ≤ B := by
      dsimp only [B]; linarith [Nat.cast_nonneg (α := ℝ) (m - m / 2)]
    have h1 : A + 16 * (Q₁.card : ℝ) ≤ ∑ z ∈ P₁, (eccMatrix T v₀ z) ^ 2 := by
      dsimp only [A]; linarith
    have h2 : B + 16 * (Q₂.card : ℝ) ≤ ∑ z ∈ P₂, (eccMatrix T vd z) ^ 2 := by
      dsimp only [B]; linarith
    have hprod : (A + 16 * (Q₁.card : ℝ)) * (B + 16 * (Q₂.card : ℝ)) ≤
        (∑ z ∈ P₁, (eccMatrix T v₀ z) ^ 2) * (∑ z ∈ P₂, (eccMatrix T vd z) ^ 2) :=
      mul_le_mul h1 h2 (by positivity) (by linarith)
    have hcross : A * B + 144 * (k : ℝ) ≤
        (A + 16 * (Q₁.card : ℝ)) * (B + 16 * (Q₂.card : ℝ)) := by
      have hk_cast : (k : ℝ) = (Q₁.card : ℝ) + (Q₂.card : ℝ) := by push_cast [k]; rfl
      rw [hk_cast]
      nlinarith [Nat.cast_nonneg (α := ℝ) Q₁.card, Nat.cast_nonneg (α := ℝ) Q₂.card]
    exact hcross.trans hprod
  have hsum_AB :
      A + B + 16 * (k : ℝ) ≤
        ∑ z ∈ P₁, (eccMatrix T v₀ z) ^ 2 + ∑ z ∈ P₂, (eccMatrix T vd z) ^ 2 := by
    have hk_cast : (k : ℝ) = (Q₁.card : ℝ) + (Q₂.card : ℝ) := by push_cast [k]; rfl
    dsimp only [A, B]; rw [hk_cast]; linarith
  have hsqrt_le :
      Real.sqrt (A * B + 144 * (k : ℝ)) ≤
        Real.sqrt (∑ z ∈ P₁, (eccMatrix T v₀ z) ^ 2) *
          Real.sqrt (∑ z ∈ P₂, (eccMatrix T vd z) ^ 2) := by
    rw [← Real.sqrt_mul hS₁_pos.le]
    exact Real.sqrt_le_sqrt hAB_le
  dsimp only [R]
  rw [add_sq, Real.sq_sqrt hS₁_pos.le, Real.sq_sqrt hS₂_pos.le]
  linarith

private lemma eccEnergy_gt_treeT3_zero_of_diam_eq_four {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (hd : T.diam = 4) :
    eccEnergy (treeT3 0 (Fintype.card V - 4)) < eccEnergy T := by
  obtain ⟨k, m, R, hpart_card, hR_nn, hR_le, hS_lb⟩ := diam_eq_four_eccEnergy_sq_bound hT hd
  have hV : 5 ≤ Fintype.card V := by omega
  rw [eccEnergy_treeT3_zero (by omega)]
  let A : ℝ := 13 + 9 * ((m / 2 : ℕ) : ℝ)
  let B : ℝ := 9 + 9 * ((m - m / 2 : ℕ) : ℝ)
  change A + B + 16 * (k : ℝ) + 2 * Real.sqrt (A * B + 144 * (k : ℝ)) ≤ R ^ 2 at hS_lb
  have hlin_lt :
      15 * (Fintype.card V : ℝ) - 33 <
        A + B + 16 * (k : ℝ) + 2 * Real.sqrt (A * B + 144 * (k : ℝ)) := by
    have hm_sum : ((m / 2 : ℕ) : ℝ) + ((m - m / 2 : ℕ) : ℝ) = (m : ℝ) := by
      exact_mod_cast (show m / 2 + (m - m / 2) = m by omega)
    have h4AB : (9 * (m : ℝ) + 22) ^ 2 - 25 ≤ 4 * A * B := by
      have hid : 4 * A * B = (A + B) ^ 2 - (A - B) ^ 2 := by ring
      have hAB_sum : A + B = 9 * (m : ℝ) + 22 := by dsimp only [A, B]; linarith
      have hAB_diff_sq : (A - B) ^ 2 ≤ 25 := by
        have hdiff_eq : A - B = 4 + 9 * (((m / 2 : ℕ) : ℝ) - ((m - m / 2 : ℕ) : ℝ)) := by
          dsimp only [A, B]; ring
        have h_int :
            ((m / 2 : ℕ) : ℤ) - ((m - m / 2 : ℕ) : ℤ) = 0 ∨
              ((m / 2 : ℕ) : ℤ) - ((m - m / 2 : ℕ) : ℤ) = -1 := by
          omega
        rcases h_int with h0 | h1
        · have h0r : ((m / 2 : ℕ) : ℝ) - ((m - m / 2 : ℕ) : ℝ) = 0 := by exact_mod_cast h0
          rw [hdiff_eq, h0r]; norm_num
        · have h1r : ((m / 2 : ℕ) : ℝ) - ((m - m / 2 : ℕ) : ℝ) = -1 := by exact_mod_cast h1
          rw [hdiff_eq, h1r]; norm_num
      rw [hid, hAB_sum]; linarith
    have hn_eq : (Fintype.card V : ℝ) = (m : ℝ) + (k : ℝ) + 5 := by
      exact_mod_cast (show Fintype.card V = m + k + 5 by omega)
    have hsum_eq : A + B + 16 * (k : ℝ) = 9 * (m : ℝ) + 16 * (k : ℝ) + 22 := by
      dsimp only [A, B]; linarith
    rw [hn_eq, hsum_eq]
    suffices h : 6 * (m : ℝ) - (k : ℝ) + 20 < 2 * Real.sqrt (A * B + 144 * (k : ℝ)) by linarith
    have hA_ge : 9 ≤ A := by
      dsimp only [A]; linarith [Nat.cast_nonneg (α := ℝ) (m / 2)]
    have hB_ge : 9 ≤ B := by
      dsimp only [B]; linarith [Nat.cast_nonneg (α := ℝ) (m - m / 2)]
    rcases le_or_gt (6 * (m : ℝ) - (k : ℝ) + 20) 0 with hnonpos | hpos
    · have hpos_r : 0 < 2 * Real.sqrt (A * B + 144 * (k : ℝ)) := by
        refine mul_pos zero_lt_two (Real.sqrt_pos.mpr ?_)
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      exact hnonpos.trans_lt hpos_r
    · have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hdiff_pos :
          (6 * (m : ℝ) - (k : ℝ) + 20) ^ 2 < 4 * A * B + 576 * (k : ℝ) := by
        have hpoly :
            (9 * (m : ℝ) + 22) ^ 2 - 25 + 576 * (k : ℝ) - (6 * (m : ℝ) - (k : ℝ) + 20) ^ 2 =
              (k : ℝ) * (6 * (m : ℝ) + 20 - (k : ℝ)) +
                (45 * (m : ℝ) ^ 2 + 6 * (m : ℝ) * (k : ℝ) + 156 * (m : ℝ) +
                  596 * (k : ℝ) + 59) := by
          ring
        have hk_lt : 0 < 6 * (m : ℝ) + 20 - (k : ℝ) := by linarith
        nlinarith
      have hsq_lt :
          (6 * (m : ℝ) - (k : ℝ) + 20) ^ 2 < (2 * Real.sqrt (A * B + 144 * (k : ℝ))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by nlinarith [Nat.cast_nonneg (α := ℝ) k])]
        linarith
      nlinarith [Real.sqrt_nonneg (A * B + 144 * (k : ℝ))]
  have hlt_sq :
      13 * (Fintype.card V : ℝ) - 35 + 8 * Real.sqrt ((Fintype.card V : ℝ) - 3) < R ^ 2 :=
    (eccEnergy_treeT3_zero_sq_le_linear (by omega)).trans_lt (hlin_lt.trans_le hS_lb)
  have hlt_sqrt :
      Real.sqrt (13 * (Fintype.card V : ℝ) - 35 + 8 * Real.sqrt ((Fintype.card V : ℝ) - 3)) <
        R := by
    rw [← Real.sqrt_sq hR_nn]
    have hV5 : (5 : ℝ) ≤ Fintype.card V := by exact_mod_cast hV
    exact Real.sqrt_lt_sqrt (by linarith [Real.sqrt_nonneg ((Fintype.card V : ℝ) - 3)]) hlt_sq
  linarith

private lemma eccEnergy_gt_treeT3_zero_of_five_le_diam {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (hd : 5 ≤ T.diam) :
    (20 : ℝ) ≤ eccEnergy T ∧ eccEnergy (treeT3 0 (Fintype.card V - 4)) < eccEnergy T := by
  have : Nonempty V := hT.connected.nonempty
  obtain ⟨v₀, vd, hdiam⟩ := T.exists_dist_eq_diam
  let p := hT.uniquePath v₀ vd
  let d : ℕ := T.diam
  have hp_len : p.length = d := (hT.uniquePath_length_eq_dist v₀ vd).trans hdiam
  have hp_dist : p.length = T.dist v₀ vd := hT.uniquePath_length_eq_dist v₀ vd
  let v1 := p.getVert 1
  let v2 := p.getVert 2
  let vd2 := p.getVert (d - 2)
  let vd1 := p.getVert (d - 1)
  have hv0_eq : p.getVert 0 = v₀ := by simp [p]
  have hvd_eq : p.getVert d = vd := by rw [← hp_len, Walk.getVert_length]
  have hv0_d : ∀ x : V, T.dist x v₀ = T.dist x (p.getVert 0) :=
    fun x ↦ congrArg (T.dist x) hv0_eq.symm
  have hvd_d : ∀ x : V, T.dist x vd = T.dist x (p.getVert d) :=
    fun x ↦ congrArg (T.dist x) hvd_eq.symm
  have hdist_p : ∀ i j : ℕ, i ≤ d → j ≤ d →
      T.dist (p.getVert i) (p.getVert j) = ((i : ℤ) - (j : ℤ)).natAbs := fun i j hi hj ↦
    dist_getVert_eq_natAbs_sub hp_dist (by rw [hp_len]; exact hi) (by rw [hp_len]; exact hj)
  have hnd : ∀ {a b : V}, 0 < T.dist a b → a ≠ b := fun h hEq ↦ by subst hEq; simp at h
  have hv0d : v₀ ≠ vd := hnd (by rw [hdiam]; omega)
  have hv01 : v₀ ≠ v1 := hnd (by rw [← hv0_eq, hdist_p 0 1 (by omega) (by omega)]; omega)
  have hv02 : v₀ ≠ v2 := hnd (by rw [← hv0_eq, hdist_p 0 2 (by omega) (by omega)]; omega)
  have hv0d2 : v₀ ≠ vd2 := hnd (by rw [← hv0_eq, hdist_p 0 (d - 2) (by omega) (by omega)]; omega)
  have hv0d1 : v₀ ≠ vd1 := hnd (by rw [← hv0_eq, hdist_p 0 (d - 1) (by omega) (by omega)]; omega)
  have hvd1' : vd ≠ v1 := hnd (by rw [← hvd_eq, hdist_p d 1 (by omega) (by omega)]; omega)
  have hvd2' : vd ≠ v2 := hnd (by rw [← hvd_eq, hdist_p d 2 (by omega) (by omega)]; omega)
  have hvdd2 : vd ≠ vd2 := hnd (by rw [← hvd_eq, hdist_p d (d - 2) (by omega) (by omega)]; omega)
  have hvdd1 : vd ≠ vd1 := hnd (by rw [← hvd_eq, hdist_p d (d - 1) (by omega) (by omega)]; omega)
  have hv12 : v1 ≠ v2 := hnd (by rw [hdist_p 1 2 (by omega) (by omega)]; omega)
  have hv1d2 : v1 ≠ vd2 := hnd (by rw [hdist_p 1 (d - 2) (by omega) (by omega)]; omega)
  have hv1d1 : v1 ≠ vd1 := hnd (by rw [hdist_p 1 (d - 1) (by omega) (by omega)]; omega)
  have hv2d2 : v2 ≠ vd2 := hnd (by rw [hdist_p 2 (d - 2) (by omega) (by omega)]; omega)
  have hv2d1 : v2 ≠ vd1 := hnd (by rw [hdist_p 2 (d - 1) (by omega) (by omega)]; omega)
  have hvd21 : vd2 ≠ vd1 := hnd (by rw [hdist_p (d - 2) (d - 1) (by omega) (by omega)]; omega)
  let spine6 : Finset V := {v₀, vd, v1, v2, vd2, vd1}
  have hsp6_card : spine6.card = 6 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton] <;>
      simp [hv0d, hv01, hv02, hv0d2, hv0d1, hvd1', hvd2', hvdd2, hvdd1,
        hv12, hv1d2, hv1d1, hv2d2, hv2d1, hvd21]
  have hV : 6 ≤ Fintype.card V := hsp6_card ▸ spine6.card_le_univ
  rw [eccEnergy_treeT3_zero (by omega)]
  let P₁ : Finset V := Finset.univ.filter fun z ↦ z ≠ v₀ ∧ z ≠ vd ∧ T.dist z vd ≤ T.dist z v₀
  let P₂ : Finset V := Finset.univ.filter fun z ↦ z ≠ v₀ ∧ z ≠ vd ∧ T.dist z v₀ < T.dist z vd
  have hP_disj : Disjoint P₁ P₂ := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    have h1 := (Finset.mem_filter.mp hz1).2.2.2
    have h2 := (Finset.mem_filter.mp hz2).2.2.2
    omega
  have hP_union : P₁ ∪ P₂ = Finset.univ \ {v₀, vd} := by
    ext z
    simp only [P₁, P₂, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
      Finset.mem_insert, Finset.mem_singleton, true_and]
    constructor
    · rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) (rfl | rfl) <;> tauto
    · intro hz
      have h1 : z ≠ v₀ := fun h ↦ hz (Or.inl h)
      have h2 : z ≠ vd := fun h ↦ hz (Or.inr h)
      rcases le_or_gt (T.dist z vd) (T.dist z v₀) with hle | hlt
      · exact Or.inl ⟨h1, h2, hle⟩
      · exact Or.inr ⟨h1, h2, hlt⟩
  have hvd2_P1 : vd2 ∈ P₁ := by
    simp only [P₁, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hv0d2.symm, hvdd2.symm, ?_⟩
    rw [hv0_d, hvd_d, hdist_p (d - 2) d (by omega) (by omega),
      hdist_p (d - 2) 0 (by omega) (by omega)]
    omega
  have hvd1_P1 : vd1 ∈ P₁ := by
    simp only [P₁, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hv0d1.symm, hvdd1.symm, ?_⟩
    rw [hv0_d, hvd_d, hdist_p (d - 1) d (by omega) (by omega),
      hdist_p (d - 1) 0 (by omega) (by omega)]
    omega
  have hv1_P2 : v1 ∈ P₂ := by
    simp only [P₂, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hv01.symm, hvd1'.symm, ?_⟩
    rw [hv0_d, hvd_d, hdist_p 1 0 (by omega) (by omega),
      hdist_p 1 d (by omega) (by omega)]
    omega
  have hv2_P2 : v2 ∈ P₂ := by
    simp only [P₂, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hv02.symm, hvd2'.symm, ?_⟩
    rw [hv0_d, hvd_d, hdist_p 2 0 (by omega) (by omega),
      hdist_p 2 d (by omega) (by omega)]
    omega
  have hd_pos : 1 ≤ T.diam := by omega
  have hP1_vd2 : 9 ≤ (eccMatrix T v₀ vd2) ^ 2 := by
    have hle : T.dist vd2 vd ≤ T.dist vd2 v₀ := (Finset.mem_filter.mp hvd2_P1).2.2.2
    have h3n : 3 ≤ T.dist vd2 v₀ := by
      rw [hv0_d, hdist_p (d - 2) 0 (by omega) (by omega)]; omega
    rw [eccMatrix_diam_endpoint_left hT hdiam hd_pos hle]
    have h3 : (3 : ℝ) ≤ (T.dist vd2 v₀ : ℝ) := by exact_mod_cast h3n
    nlinarith
  have hP1_vd1 : 16 ≤ (eccMatrix T v₀ vd1) ^ 2 := by
    have hle : T.dist vd1 vd ≤ T.dist vd1 v₀ := (Finset.mem_filter.mp hvd1_P1).2.2.2
    have h4n : 4 ≤ T.dist vd1 v₀ := by
      rw [hv0_d, hdist_p (d - 1) 0 (by omega) (by omega)]; omega
    rw [eccMatrix_diam_endpoint_left hT hdiam hd_pos hle]
    have h4 : (4 : ℝ) ≤ (T.dist vd1 v₀ : ℝ) := by exact_mod_cast h4n
    nlinarith
  have hP2_v1 : 16 ≤ (eccMatrix T vd v1) ^ 2 := by
    have hlt : T.dist v1 v₀ < T.dist v1 vd := (Finset.mem_filter.mp hv1_P2).2.2.2
    have h4n : 4 ≤ T.dist v1 vd := by
      rw [hvd_d, hdist_p 1 d (by omega) (by omega)]; omega
    rw [eccMatrix_diam_endpoint_right hT hdiam hd_pos hlt.le]
    have h4 : (4 : ℝ) ≤ (T.dist v1 vd : ℝ) := by exact_mod_cast h4n
    nlinarith
  have hP2_v2 : 9 ≤ (eccMatrix T vd v2) ^ 2 := by
    have hlt : T.dist v2 v₀ < T.dist v2 vd := (Finset.mem_filter.mp hv2_P2).2.2.2
    have h3n : 3 ≤ T.dist v2 vd := by
      rw [hvd_d, hdist_p 2 d (by omega) (by omega)]; omega
    rw [eccMatrix_diam_endpoint_right hT hdiam hd_pos hlt.le]
    have h3 : (3 : ℝ) ≤ (T.dist v2 vd : ℝ) := by exact_mod_cast h3n
    nlinarith
  have hS1_ge25 : 25 ≤ ∑ z ∈ P₁, (eccMatrix T v₀ z) ^ 2 := by
    have hsub : {vd2, vd1} ⊆ P₁ := by
      intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hvd2_P1
      · rw [Finset.mem_singleton.mp hz']; exact hvd1_P1
    have hsum_sub : ∑ z ∈ ({vd2, vd1} : Finset V), (eccMatrix T v₀ z) ^ 2 ≤
        ∑ z ∈ P₁, (eccMatrix T v₀ z) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
    rw [Finset.sum_pair hvd21] at hsum_sub
    linarith
  have hS2_ge25 : 25 ≤ ∑ z ∈ P₂, (eccMatrix T vd z) ^ 2 := by
    have hsub : {v1, v2} ⊆ P₂ := by
      intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hv1_P2
      · rw [Finset.mem_singleton.mp hz']; exact hv2_P2
    have hsum_sub : ∑ z ∈ ({v1, v2} : Finset V), (eccMatrix T vd z) ^ 2 ≤
        ∑ z ∈ P₂, (eccMatrix T vd z) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
    rw [Finset.sum_pair hv12] at hsum_sub
    linarith
  have hsqrt25 : Real.sqrt 25 = 5 := by
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h5_1 : 5 ≤ Real.sqrt (∑ z ∈ P₁, (eccMatrix T v₀ z) ^ 2) := by
    rw [← hsqrt25]; exact Real.sqrt_le_sqrt hS1_ge25
  have h5_2 : 5 ≤ Real.sqrt (∑ z ∈ P₂, (eccMatrix T vd z) ^ 2) := by
    rw [← hsqrt25]; exact Real.sqrt_le_sqrt hS2_ge25
  have hvar := two_mul_sqrt_add_sqrt_le_eccEnergy_of_partition v₀ vd hv0d P₁ P₂ hP_disj
    (by simp [P₁]) (by simp [P₂]) (by simp [P₁]) (by simp [P₂])
    (by linarith) (by linarith)
  refine ⟨by linarith, ?_⟩
  rcases eq_or_lt_of_le hV with hV6 | hV7
  · have hrhs_lt :
        Real.sqrt (13 * (Fintype.card V : ℝ) - 35 +
          8 * Real.sqrt ((Fintype.card V : ℝ) - 3)) < 10 := by
      have hlin := eccEnergy_treeT3_zero_sq_le_linear (by omega : 4 ≤ Fintype.card V)
      have h15 : 15 * (Fintype.card V : ℝ) - 33 = 57 := by rw [← hV6]; norm_num
      have hlt100 :
          13 * (Fintype.card V : ℝ) - 35 +
            8 * Real.sqrt ((Fintype.card V : ℝ) - 3) < 10 ^ 2 := by
        linarith
      exact (Real.sqrt_lt' (by norm_num)).mpr hlt100
    linarith
  · let f : V → ℝ := fun z ↦ if z ∈ P₁ then (eccMatrix T v₀ z) ^ 2 else (eccMatrix T vd z) ^ 2
    have hsum_f :
        ∑ z ∈ P₁, (eccMatrix T v₀ z) ^ 2 + ∑ z ∈ P₂, (eccMatrix T vd z) ^ 2 =
          ∑ z ∈ Finset.univ \ {v₀, vd}, f z := by
      rw [← hP_union, Finset.sum_union hP_disj]
      congr 1
      · refine Finset.sum_congr rfl fun z hz ↦ by simp [f, hz]
      · refine Finset.sum_congr rfl fun z hz ↦ ?_
        have hnot : z ∉ P₁ := fun h ↦ Finset.disjoint_left.mp hP_disj h hz
        simp [f, hnot]
    have hf_eq : ∀ z ∈ Finset.univ \ {v₀, vd},
        f z = ((max (T.dist z v₀) (T.dist z vd) : ℕ) : ℝ) ^ 2 := by
      intro z hz
      have hmem : z ∈ P₁ ∪ P₂ := hP_union ▸ hz
      rcases Finset.mem_union.mp hmem with h1 | h2
      · have hle : T.dist z vd ≤ T.dist z v₀ := (Finset.mem_filter.mp h1).2.2.2
        simp only [f, h1, ↓reduceIte, eccMatrix_diam_endpoint_left hT hdiam hd_pos hle,
          max_eq_left hle]
      · have hnot : z ∉ P₁ := fun h ↦ Finset.disjoint_left.mp hP_disj h h2
        have hlt : T.dist z v₀ < T.dist z vd := (Finset.mem_filter.mp h2).2.2.2
        simp only [f, hnot, ↓reduceIte, eccMatrix_diam_endpoint_right hT hdiam hd_pos hlt.le,
          max_eq_right hlt.le]
    let R : Finset V := Finset.univ \ spine6
    have hR_sub : R ⊆ Finset.univ \ {v₀, vd} :=
      Finset.sdiff_subset_sdiff Finset.Subset.rfl fun z hz ↦ by
        simp only [spine6, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        rcases hz with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
    have h4_sub : ({v1, v2, vd2, vd1} : Finset V) ⊆ Finset.univ \ {v₀, vd} := by
      intro z hz
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        true_and] at hz ⊢
      rcases hz with hz | hz | hz | hz <;> rintro (h | h)
      · exact hv01 (hz ▸ h).symm
      · exact hvd1' (hz ▸ h).symm
      · exact hv02 (hz ▸ h).symm
      · exact hvd2' (hz ▸ h).symm
      · exact hv0d2 (hz ▸ h).symm
      · exact hvdd2 (hz ▸ h).symm
      · exact hv0d1 (hz ▸ h).symm
      · exact hvdd1 (hz ▸ h).symm
    have h4_disj : Disjoint R ({v1, v2, vd2, vd1} : Finset V) :=
      Finset.sdiff_disjoint.mono_right
        ((Finset.subset_insert vd _).trans (Finset.subset_insert v₀ _))
    have h4_card : ({v1, v2, vd2, vd1} : Finset V).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton] <;>
        simp [hv12, hv1d2, hv1d1, hv2d2, hv2d1, hvd21]
    have hR_card : R.card = Fintype.card V - 6 := by
      have hu : R ∪ spine6 = Finset.univ :=
        Finset.sdiff_union_of_subset (Finset.subset_univ spine6)
      have hd_sp : Disjoint R spine6 := Finset.sdiff_disjoint
      have hc := congrArg Finset.card hu
      rw [Finset.card_union_of_disjoint hd_sp, hsp6_card, Finset.card_univ] at hc
      omega
    have h4_sum : 50 ≤ ∑ z ∈ ({v1, v2, vd2, vd1} : Finset V), f z := by
      rw [Finset.sum_insert (by simp [hv12, hv1d2, hv1d1]),
        Finset.sum_insert (by simp [hv2d2, hv2d1]), Finset.sum_pair hvd21]
      have hfv1 : f v1 = (eccMatrix T vd v1) ^ 2 := by
        have hnot : v1 ∉ P₁ := fun h ↦ Finset.disjoint_left.mp hP_disj h hv1_P2
        simp [f, hnot]
      have hfv2 : f v2 = (eccMatrix T vd v2) ^ 2 := by
        have hnot : v2 ∉ P₁ := fun h ↦ Finset.disjoint_left.mp hP_disj h hv2_P2
        simp [f, hnot]
      have hfvd2 : f vd2 = (eccMatrix T v₀ vd2) ^ 2 := by simp [f, hvd2_P1]
      have hfvd1 : f vd1 = (eccMatrix T v₀ vd1) ^ 2 := by simp [f, hvd1_P1]
      rw [hfv1, hfv2, hfvd2, hfvd1]
      linarith
    have hR_9 : ∀ z ∈ R, (9 : ℝ) ≤ f z := by
      intro z hz
      rw [hf_eq z (hR_sub hz)]
      have htri := hT.connected.dist_triangle (u := v₀) (v := z) (w := vd)
      have hcomm : T.dist v₀ z = T.dist z v₀ := SimpleGraph.dist_comm
      rw [hdiam] at htri
      have h3 : 3 ≤ max (T.dist z v₀) (T.dist z vd) := by omega
      have h3' : (3 : ℝ) ≤ ((max (T.dist z v₀) (T.dist z vd) : ℕ) : ℝ) := by exact_mod_cast h3
      nlinarith
    let c3 : V := p.getVert 3
    have hR_16 : ∀ z ∈ R.erase c3, (16 : ℝ) ≤ f z := by
      intro z hz
      have hzc3 : z ≠ c3 := (Finset.mem_erase.mp hz).1
      have hzR : z ∈ R := (Finset.mem_erase.mp hz).2
      rw [hf_eq z (hR_sub hzR)]
      have hnot_sp : z ≠ v₀ ∧ z ≠ vd ∧ z ≠ v1 ∧ z ≠ v2 ∧ z ≠ vd2 ∧ z ≠ vd1 := by
        simpa [R, spine6, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
          Finset.mem_singleton] using hzR
      obtain ⟨m, hm_le, hm0, hmd⟩ := branch_dist_on_diamPath hT hdiam z
      have hm_ne0 : m ≠ 0 := by
        rintro rfl
        have : T.dist z v₀ = 0 := by
          have : T.dist z vd ≤ d := dist_le_diam (T.connected_iff_ediam_ne_top.mp hT.connected)
          simp at hm0 hmd; omega
        exact hnot_sp.1 (hT.connected.dist_eq_zero_iff.mp this)
      have hm_ned : m ≠ d := by
        rintro rfl
        have : T.dist z vd = 0 := by
          have : T.dist z v₀ ≤ d := dist_le_diam (T.connected_iff_ediam_ne_top.mp hT.connected)
          rw [← hp_len, Walk.getVert_length] at hm0 hmd; omega
        exact hnot_sp.2.1 (hT.connected.dist_eq_zero_iff.mp this)
      have h4max : 4 ≤ max (T.dist z v₀) (T.dist z vd) := by
        rcases eq_or_ne m 1 with rfl | hm1
        · omega
        · rcases eq_or_ne m (d - 1) with rfl | hmd1
          · omega
          · rcases eq_or_ne m 2 with rfl | hm2
            · have hpos : 1 ≤ T.dist z v2 := hT.connected.pos_dist_of_ne hnot_sp.2.2.2.1
              change T.dist z vd = T.dist z v2 + (d - 2) at hmd
              omega
            · rcases eq_or_ne m (d - 2) with rfl | hmd2
              · have hpos : 1 ≤ T.dist z vd2 := hT.connected.pos_dist_of_ne hnot_sp.2.2.2.2.1
                change T.dist z v₀ = T.dist z vd2 + (d - 2) at hm0
                omega
              · have hm_range : 3 ≤ m ∧ m ≤ d - 3 := by omega
                by_cases hm3 : m = 3 ∧ d = 6
                · rcases hm3 with ⟨rfl, hd6⟩
                  have hpos : 1 ≤ T.dist z c3 := hT.connected.pos_dist_of_ne hzc3
                  change T.dist z v₀ = T.dist z c3 + 3 at hm0
                  omega
                · have hd_cases : d = 5 ∨ (d = 6 ∧ m ≠ 3) ∨ 7 ≤ d := by omega
                  rcases hd_cases with hd5 | ⟨hd6, hmne3⟩ | hd7
                  · omega
                  · omega
                  · omega
      have h4' : (4 : ℝ) ≤ ((max (T.dist z v₀) (T.dist z vd) : ℕ) : ℝ) := by exact_mod_cast h4max
      nlinarith
    have hR_sum : 16 * (Fintype.card V : ℝ) - 103 ≤ ∑ z ∈ R, f z := by
      by_cases hc3 : c3 ∈ R
      · have hsplit := Finset.add_sum_erase R f hc3
        have h_erase : 16 * ((R.card - 1 : ℕ) : ℝ) ≤ ∑ z ∈ R.erase c3, f z := by
          calc 16 * ((R.card - 1 : ℕ) : ℝ) = ∑ _z ∈ R.erase c3, (16 : ℝ) := by
                rw [Finset.sum_const, Finset.card_erase_of_mem hc3, nsmul_eq_mul, mul_comm]
            _ ≤ ∑ z ∈ R.erase c3, f z := Finset.sum_le_sum hR_16
        have hfc3 : 9 ≤ f c3 := hR_9 c3 hc3
        have hR1 : ((R.card - 1 : ℕ) : ℝ) = (Fintype.card V : ℝ) - 7 := by
          have : R.card - 1 = Fintype.card V - 7 := by omega
          rw [this, Nat.cast_sub (by omega : 7 ≤ Fintype.card V)]
          norm_num
        rw [hR1] at h_erase
        linarith
      · have h_eq : R.erase c3 = R := Finset.erase_eq_of_notMem hc3
        have h_ge : 16 * (R.card : ℝ) ≤ ∑ z ∈ R, f z := by
          calc 16 * (R.card : ℝ) = ∑ _z ∈ R, (16 : ℝ) := by simp [mul_comm]
            _ ≤ ∑ z ∈ R, f z := by
              rw [← h_eq]; exact Finset.sum_le_sum hR_16
        have hR0 : (R.card : ℝ) = (Fintype.card V : ℝ) - 6 := by
          rw [hR_card, Nat.cast_sub (by omega : 6 ≤ Fintype.card V)]; norm_num
        rw [hR0] at h_ge
        linarith
    have htot_ge :
        16 * (Fintype.card V : ℝ) - 53 ≤
          ∑ z ∈ P₁, (eccMatrix T v₀ z) ^ 2 + ∑ z ∈ P₂, (eccMatrix T vd z) ^ 2 := by
      rw [hsum_f]
      have hsub_u : R ∪ ({v1, v2, vd2, vd1} : Finset V) ⊆ Finset.univ \ {v₀, vd} :=
        Finset.union_subset hR_sub h4_sub
      have hle_u := Finset.sum_le_sum_of_subset_of_nonneg (f := f) hsub_u fun z hz _ ↦ by
        rw [hf_eq z hz]; positivity
      rw [Finset.sum_union h4_disj] at hle_u
      linarith
    have hsq_ge :
        16 * (Fintype.card V : ℝ) - 3 ≤
          (Real.sqrt (∑ z ∈ P₁, (eccMatrix T v₀ z) ^ 2) +
            Real.sqrt (∑ z ∈ P₂, (eccMatrix T vd z) ^ 2)) ^ 2 := by
      have hprod_ge : 25 ≤ Real.sqrt (∑ z ∈ P₁, (eccMatrix T v₀ z) ^ 2) *
          Real.sqrt (∑ z ∈ P₂, (eccMatrix T vd z) ^ 2) := by
        nlinarith
      rw [add_sq, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
      linarith
    have hlin := eccEnergy_treeT3_zero_sq_le_linear (by omega : 4 ≤ Fintype.card V)
    have hlt_sq :
        13 * (Fintype.card V : ℝ) - 35 + 8 * Real.sqrt ((Fintype.card V : ℝ) - 3) <
          (Real.sqrt (∑ z ∈ P₁, (eccMatrix T v₀ z) ^ 2) +
            Real.sqrt (∑ z ∈ P₂, (eccMatrix T vd z) ^ 2)) ^ 2 := by
      have hlt_lin : 15 * (Fintype.card V : ℝ) - 33 < 16 * (Fintype.card V : ℝ) - 3 := by
        have : (7 : ℝ) ≤ Fintype.card V := by exact_mod_cast hV7
        linarith
      exact hlin.trans_lt (hlt_lin.trans_le hsq_ge)
    have hlt_sqrt :
        Real.sqrt (13 * (Fintype.card V : ℝ) - 35 + 8 * Real.sqrt ((Fintype.card V : ℝ) - 3)) <
          Real.sqrt (∑ z ∈ P₁, (eccMatrix T v₀ z) ^ 2) +
            Real.sqrt (∑ z ∈ P₂, (eccMatrix T vd z) ^ 2) :=
      (Real.sqrt_lt' (by positivity)).mpr hlt_sq
    linarith

/-- Strict bound `eccEnergy (treeT3 0 (Fintype.card V - 4)) < eccEnergy T` for every finite
tree `T` with `4 ≤ T.diam`. -/
theorem eccEnergy_gt_treeT3_zero_of_four_le_diam {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (hd : 4 ≤ T.diam) :
    eccEnergy (treeT3 0 (Fintype.card V - 4)) < eccEnergy T := by
  rcases (show T.diam = 4 ∨ 5 ≤ T.diam by omega) with hd4 | hd5
  · exact eccEnergy_gt_treeT3_zero_of_diam_eq_four hT hd4
  · exact (eccEnergy_gt_treeT3_zero_of_five_le_diam hT hd5).2

/-- Explicit small-order lower bound `(15 : ℝ) < eccEnergy (pathGraph 5)` obtained from
`two_mul_dotProduct_add_le_eccEnergy` on symmetric and antisymmetric rational unit vectors. -/
theorem eccEnergy_pathGraph_five_gt : (15 : ℝ) < eccEnergy (pathGraph 5) := by
  have htree : (pathGraph 5).IsTree := isTree_pathGraph_add_one 4
  have hconn : (pathGraph 5).Connected := htree.connected
  have hd04 : (pathGraph 5).dist (0 : Fin 5) (4 : Fin 5) = (pathGraph 5).diam := by
    rw [dist_pathGraph, diam_pathGraph]; decide
  have hecc : ∀ x : Fin 5, (pathGraph 5).eccent x = ((max x.1 (4 - x.1) : ℕ) : ℕ∞) := fun x ↦ by
    rw [isTree_eccent_eq_max_dist_endpoints htree hd04 x, dist_pathGraph, dist_pathGraph]
    congr 2; have := x.2; omega
  have hE : eccMatrix (pathGraph 5) =
      Matrix.of ![![(0 : ℝ), 0, 2, 3, 4], ![0, 0, 0, 0, 3], ![2, 0, 0, 0, 2],
        ![3, 0, 0, 0, 0], ![4, 3, 2, 0, 0]] := by
    ext i j
    have hed : (pathGraph 5).edist i j = (((i.1 : ℤ) - (j.1 : ℤ)).natAbs : ℕ∞) := by
      rw [← (hconn i j).coe_dist_eq_edist, dist_pathGraph]
    have hmin :
        min ((max i.1 (4 - i.1) : ℕ) : ℕ∞) ((max j.1 (4 - j.1) : ℕ) : ℕ∞) =
          ((min (max i.1 (4 - i.1)) (max j.1 (4 - j.1)) : ℕ) : ℕ∞) := by
      rcases le_total (max i.1 (4 - i.1)) (max j.1 (4 - j.1)) with h | h
      · rw [min_eq_left h, min_eq_left (Nat.cast_le.mpr h)]
      · rw [min_eq_right h, min_eq_right (Nat.cast_le.mpr h)]
    simp only [eccMatrix_apply_of_connected hconn, hed, hecc i, hecc j, hmin, Nat.cast_inj,
      dist_pathGraph, Matrix.of_apply]
    fin_cases i <;> fin_cases j <;> norm_num
  let u₁ : Fin 5 → ℝ := ![7 / 10, -1 / 10, 0, -1 / 10, 7 / 10]
  let w₁ : Fin 5 → ℝ := ![3 / 50, 21 / 50, 40 / 50, 21 / 50, 3 / 50]
  let u₂ : Fin 5 → ℝ := ![1 / 10, 7 / 10, 0, -7 / 10, -1 / 10]
  let w₂ : Fin 5 → ℝ := ![-7 / 10, 1 / 10, 0, -1 / 10, 7 / 10]
  have hvar := two_mul_dotProduct_add_le_eccEnergy (pathGraph 5) u₁ w₁ u₂ w₂
    (by simp [dotProduct, Fin.sum_univ_five, u₁]; norm_num)
    (by simp [dotProduct, Fin.sum_univ_five, w₁]; norm_num)
    (by simp [dotProduct, Fin.sum_univ_five, u₂]; norm_num)
    (by simp [dotProduct, Fin.sum_univ_five, w₂]; norm_num)
    (by simp [dotProduct, Fin.sum_univ_five, u₁, w₁]; norm_num)
    (by simp [dotProduct, Fin.sum_univ_five, u₁, u₂]; norm_num)
    (by simp [dotProduct, Fin.sum_univ_five, u₁, w₂]; norm_num)
    (by simp [dotProduct, Fin.sum_univ_five, w₁, u₂]; norm_num)
    (by simp [dotProduct, Fin.sum_univ_five, w₁, w₂]; norm_num)
    (by simp [dotProduct, Fin.sum_univ_five, u₂, w₂]; norm_num)
  have hval :
      2 * (u₁ ⬝ᵥ (eccMatrix (pathGraph 5) *ᵥ w₁)) +
        2 * (u₂ ⬝ᵥ (eccMatrix (pathGraph 5) *ᵥ w₂)) = 1936 / 125 := by
    rw [hE]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_five, u₁, w₁, u₂, w₂]
    norm_num
  linarith

/-- Explicit order-`6` lower bound `(31 : ℝ) / 2 < eccEnergy T` for every tree `T` on `6` vertices
with `4 ≤ T.diam`. -/
theorem eccEnergy_six_gt_of_four_le_diam {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (hV : Fintype.card V = 6) (hd : 4 ≤ T.diam) :
    (31 : ℝ) / 2 < eccEnergy T := by
  rcases (show T.diam = 4 ∨ 5 ≤ T.diam by omega) with hd4 | hd5
  · obtain ⟨k, m, R, hpart, hR_nn, hR_le, hS_lb⟩ := diam_eq_four_eccEnergy_sq_bound hT hd4
    have hkm : (k = 1 ∧ m = 0) ∨ (k = 0 ∧ m = 1) := by omega
    rcases hkm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · norm_num at hS_lb
      have hs : (15 : ℝ) < Real.sqrt 261 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
      have hR_gt : (31 : ℝ) / 4 < R := by nlinarith
      linarith
    · norm_num at hS_lb
      have hs : (15 : ℝ) < Real.sqrt 234 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
      have hR_gt : (31 : ℝ) / 4 < R := by nlinarith
      linarith
  · linarith [(eccEnergy_gt_treeT3_zero_of_five_le_diam hT hd5).1]

/-- For every `5 ≤ n`, the star graph `canonicalStarGraph (n - 1)` has strictly greater
$\mathcal{E}$-energy than `treeT3 0 (n - 4)`. -/
theorem eccEnergy_canonicalStarGraph_gt_treeT3_zero {n : ℕ} (hn : 5 ≤ n) :
    eccEnergy (treeT3 0 (n - 4)) < eccEnergy (canonicalStarGraph (n - 1)) := by
  rw [eccEnergy_treeT3_zero (by omega), eccEnergy_canonicalStarGraph_sub_one (by omega)]
  have hn' : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hlin := eccEnergy_treeT3_zero_sq_le_linear (by omega : 4 ≤ n)
  have hsqrt_gt : (n : ℝ) - 3 / 2 < Real.sqrt ((n : ℝ) ^ 2 - 3 * (n : ℝ) + 3) := by
    refine (Real.lt_sqrt (by linarith)).mpr ?_
    nlinarith
  have hstar_gt : 2 * (n : ℝ) - 7 / 2 <
      ((n : ℝ) - 2) + Real.sqrt ((n : ℝ) ^ 2 - 3 * (n : ℝ) + 3) := by linarith
  have hsq_gt : 15 * (n : ℝ) - 33 < (2 * (n : ℝ) - 7 / 2) ^ 2 := by
    have hid : (2 * (n : ℝ) - 7 / 2) ^ 2 - (15 * (n : ℝ) - 33) =
        (4 * (n : ℝ) - 9) * ((n : ℝ) - 5) + 1 / 4 := by ring
    nlinarith
  have hlt_sq :
      13 * (n : ℝ) - 35 + 8 * Real.sqrt ((n : ℝ) - 3) <
        ((n : ℝ) - 2 + Real.sqrt ((n : ℝ) ^ 2 - 3 * (n : ℝ) + 3)) ^ 2 := by
    have h1 : (2 * (n : ℝ) - 7 / 2) ^ 2 <
        ((n : ℝ) - 2 + Real.sqrt ((n : ℝ) ^ 2 - 3 * (n : ℝ) + 3)) ^ 2 := by
      nlinarith
    linarith
  have hlt_sqrt :
      Real.sqrt (13 * (n : ℝ) - 35 + 8 * Real.sqrt ((n : ℝ) - 3)) <
        (n : ℝ) - 2 + Real.sqrt ((n : ℝ) ^ 2 - 3 * (n : ℝ) + 3) :=
    (Real.sqrt_lt' (by linarith)).mpr hlt_sq
  linarith

private lemma eccEnergy_treeT3_strictMono {n a₁ b₁ a₂ b₂ : ℕ}
    (hab₁ : a₁ + b₁ = n - 4) (hab₂ : a₂ + b₂ = n - 4)
    (hle₂ : a₂ ≤ b₂) (hlt : a₁ < a₂) :
    eccEnergy (treeT3 a₁ b₁) < eccEnergy (treeT3 a₂ b₂) := by
  rw [eccEnergy_treeT3, eccEnergy_treeT3]
  have hp_lt : (a₁ + 1 : ℝ) * (b₁ + 1 : ℝ) < (a₂ + 1 : ℝ) * (b₂ + 1 : ℝ) := by
    have hnat : (a₁ + 1) * (b₁ + 1) < (a₂ + 1) * (b₂ + 1) := by
      have hsum : a₁ + b₁ = a₂ + b₂ := hab₁.trans hab₂.symm
      nlinarith
    exact_mod_cast hnat
  have hsum_eq : (a₁ + b₁ + 2 : ℝ) = (a₂ + b₂ + 2 : ℝ) :=
    by exact_mod_cast congrArg (· + 2) (hab₁.trans hab₂.symm)
  have hsqrt_lt :
      Real.sqrt ((a₁ + 1 : ℝ) * (b₁ + 1 : ℝ)) < Real.sqrt ((a₂ + 1 : ℝ) * (b₂ + 1 : ℝ)) :=
    Real.sqrt_lt_sqrt (by positivity) hp_lt
  refine mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (by positivity) ?_) zero_lt_two
  rw [hsum_eq]
  linarith

/-- Diameter-$\ge 3$ lower bound for $E_{\mathcal{E}}(T)$ (`4 ≤ Fintype.card V`):
`eccEnergy (treeT3 0 (Fintype.card V - 4)) ≤ eccEnergy T`. -/
theorem eccEnergy_ge_treeT3_zero_of_three_le_diam {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (hV : 4 ≤ Fintype.card V) (hd : 3 ≤ T.diam) :
    eccEnergy (treeT3 0 (Fintype.card V - 4)) ≤ eccEnergy T := by
  rcases (show T.diam = 3 ∨ 4 ≤ T.diam by omega) with hd3 | hd4
  · obtain ⟨a, b, hle_ab, hab, ⟨φ⟩⟩ := (diam_eq_three_iff_exists_iso_treeT3 hT).mp hd3
    rw [eccEnergy_iso φ]
    rcases eq_or_ne a 0 with rfl | ha_ne
    · have hb : b = Fintype.card V - 4 := by omega
      subst hb; exact le_rfl
    · exact (eccEnergy_treeT3_strictMono (n := Fintype.card V)
        (a₁ := 0) (b₁ := Fintype.card V - 4) (by omega) (by omega) hle_ab (by omega)).le
  · exact (eccEnergy_gt_treeT3_zero_of_four_le_diam hT hd4).le

/-- Diameter-$\ge 3$ equality characterization for `eccEnergy_ge_treeT3_zero_of_three_le_diam`. -/
theorem eccEnergy_eq_treeT3_zero_iff_of_three_le_diam {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (hV : 4 ≤ Fintype.card V) (hd : 3 ≤ T.diam) :
    eccEnergy T = eccEnergy (treeT3 0 (Fintype.card V - 4)) ↔
      Nonempty (T ≃g treeT3 0 (Fintype.card V - 4)) := by
  refine ⟨fun heq ↦ ?_, fun ⟨φ⟩ ↦ eccEnergy_iso φ⟩
  rcases (show T.diam = 3 ∨ 4 ≤ T.diam by omega) with hd3 | hd4
  · obtain ⟨a, b, hle_ab, hab, ⟨φ⟩⟩ := (diam_eq_three_iff_exists_iso_treeT3 hT).mp hd3
    rw [eccEnergy_iso φ] at heq
    rcases eq_or_ne a 0 with rfl | ha_ne
    · have hb : b = Fintype.card V - 4 := by omega
      subst hb; exact ⟨φ⟩
    · exfalso
      have hlt := eccEnergy_treeT3_strictMono (n := Fintype.card V)
        (a₁ := 0) (b₁ := Fintype.card V - 4) (by omega) (by omega) hle_ab (by omega)
      linarith
  · exfalso
    exact (eccEnergy_gt_treeT3_zero_of_four_le_diam hT hd4).ne' heq

/-- **Minimum $\mathcal{E}$-energy of finite trees**: for every finite tree `T` on
`n = Fintype.card V ≥ 5` vertices,
`2 * √(13n - 35 + 8√(n - 3)) ≤ eccEnergy T`. -/
theorem eccEnergy_ge_treeT3_zero {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (hV : 5 ≤ Fintype.card V) :
    2 * Real.sqrt (13 * (Fintype.card V : ℝ) - 35 + 8 * Real.sqrt ((Fintype.card V : ℝ) - 3)) ≤
      eccEnergy T := by
  rw [← eccEnergy_treeT3_zero (by omega)]
  by_cases hstar : Nonempty (T ≃g canonicalStarGraph (Fintype.card V - 1))
  · obtain ⟨φ⟩ := hstar
    rw [eccEnergy_iso φ]
    exact (eccEnergy_canonicalStarGraph_gt_treeT3_zero hV).le
  · have hd3 : 3 ≤ T.diam :=
      (compl_connected_iff_three_le_diam hT (by omega)).mp
        ((compl_connected_iff_not_iso_starGraph hT (by omega)).mpr hstar)
    exact eccEnergy_ge_treeT3_zero_of_three_le_diam hT (by omega) hd3

/-- **Equality characterization for `eccEnergy_ge_treeT3_zero`**:
for every finite tree `T` on `n = Fintype.card V ≥ 5` vertices, equality holds in
`eccEnergy_ge_treeT3_zero` if and only if `Nonempty (T ≃g treeT3 0 (Fintype.card V - 4))`. -/
theorem eccEnergy_eq_treeT3_zero_iff {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (hV : 5 ≤ Fintype.card V) :
    eccEnergy T =
        2 * Real.sqrt
          (13 * (Fintype.card V : ℝ) - 35 + 8 * Real.sqrt ((Fintype.card V : ℝ) - 3)) ↔
      Nonempty (T ≃g treeT3 0 (Fintype.card V - 4)) := by
  rw [← eccEnergy_treeT3_zero (by omega)]
  refine ⟨fun heq ↦ ?_, fun ⟨φ⟩ ↦ eccEnergy_iso φ⟩
  by_cases hstar : Nonempty (T ≃g canonicalStarGraph (Fintype.card V - 1))
  · obtain ⟨φ⟩ := hstar
    rw [eccEnergy_iso φ] at heq
    exfalso
    exact (eccEnergy_canonicalStarGraph_gt_treeT3_zero hV).ne' heq
  · have hd3 : 3 ≤ T.diam :=
      (compl_connected_iff_three_le_diam hT (by omega)).mp
        ((compl_connected_iff_not_iso_starGraph hT (by omega)).mpr hstar)
    exact (eccEnergy_eq_treeT3_zero_iff_of_three_le_diam hT (by omega) hd3).mp heq

end MinEccEnergy

/-! ### 2. Non-Vacuity and Sharpness Witnesses for Minimum Tree $\mathcal{E}$-Energy -/

section EccEnergyWitnesses

/-- Active equality witness at `n = 5` (`treeT3 0 1`) for `eccEnergy_ge_treeT3_zero`. -/
theorem treeT3_zero_one_eccEnergy_witness :
    (treeT3 0 1).IsTree ∧
      Fintype.card (EndStarVertex 3 0 1) = 5 ∧
      eccEnergy (treeT3 0 1) = 2 * Real.sqrt (30 + 8 * Real.sqrt 2) := by
  refine ⟨isTree_endStarTree 3 0 1, by rw [card_endStarVertex], ?_⟩
  exact (eccEnergy_treeT3_zero (n := 5) (by decide)).trans (by norm_num)

/-- Active strict-inequality witness at `n = 5` (`pathGraph 5`, `diam = 4`) for
`eccEnergy_ge_treeT3_zero`. -/
theorem pathGraph_five_eccEnergy_witness :
    (pathGraph 5).IsTree ∧
      2 * Real.sqrt (30 + 8 * Real.sqrt 2) < eccEnergy (pathGraph 5) := by
  have htree := isTree_pathGraph_add_one 4
  refine ⟨htree, ?_⟩
  have hlt := eccEnergy_gt_treeT3_zero_of_four_le_diam htree (by rw [diam_pathGraph])
  rw [Fintype.card_fin] at hlt
  have heq : eccEnergy (treeT3 0 1) = 2 * Real.sqrt (30 + 8 * Real.sqrt 2) :=
    (eccEnergy_treeT3_zero (n := 5) (by decide)).trans (by norm_num)
  linarith

/-- Sharpness witness for `5 ≤ n` in `eccEnergy_ge_treeT3_zero`: at `n = 4`, the star graph
`canonicalStarGraph 3` satisfies `eccEnergy (canonicalStarGraph 3) = 4 + 2√7 < 10 =
eccEnergy (treeT3 0 0)`. -/
theorem not_eccEnergy_ge_canonicalStarGraph_three :
    (canonicalStarGraph 3).IsTree ∧
      eccEnergy (canonicalStarGraph 3) = 4 + 2 * Real.sqrt 7 ∧
      eccEnergy (canonicalStarGraph 3) < eccEnergy (treeT3 0 0) := by
  have htree : (canonicalStarGraph 3).IsTree := by
    rw [canonicalStarGraph_def]; exact isTree_starGraph none
  refine ⟨htree, ?_, ?_⟩
  · rw [eccEnergy_canonicalStarGraph (k := 3) (by decide)]
    norm_num
  · rw [eccEnergy_canonicalStarGraph (k := 3) (by decide),
      eccEnergy_treeT3_zero (n := 4) (by decide)]
    have hsqrt7 : Real.sqrt 7 < 3 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have h25 : Real.sqrt 25 = 5 := by
      rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h10 :
        2 * Real.sqrt (13 * ((4 : ℕ) : ℝ) - 35 + 8 * Real.sqrt (((4 : ℕ) : ℝ) - 3)) = 10 := by
      rw [show 13 * ((4 : ℕ) : ℝ) - 35 + 8 * Real.sqrt (((4 : ℕ) : ℝ) - 3) = 25 by norm_num, h25]
      norm_num
    rw [h10]
    norm_num
    linarith

end EccEnergyWitnesses

end Papers.arxiv_2301_01708
