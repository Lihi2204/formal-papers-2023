module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyu Zhang, "On the convergence of
   certain indefinite theta series", arXiv:2302.14761, https://arxiv.org/abs/2302.14761v1, DOI:
   https://doi.org/10.4064/aa230418-10-3. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_14761.Defs

import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Converse Incidence Necessity from Negative-Cone Winding Constancy

Coordinate-free proof of Proposition 2.5: for any pairwise non-parallel cyclic tuple
`C : ZMod N → V` of nonzero vectors in an inner product space of signature `(n, 2)` satisfying
`IncidenceOne`, `IncidenceTwo`, and `NoThreeConsecutiveNull`, constancy of `windingSum B C` on
`negCone B ∩ regSet B C` (and hence on `negCone B`) implies `IncidenceThree B C`, for *On the
convergence of certain indefinite theta series* by Xiaoyu Zhang (`arXiv:2302.14761v1`,
`main.tex`, Proposition 2.5, lines 581–672).

## Main declarations

- `incidenceThree_of_windingSum_const_on_negCone_inter_regSet`: necessity of `IncidenceThree B C`
  from constancy of `windingSum B C` on `negCone B ∩ regSet B C`.
- `incidenceThree_of_windingSum_const_on_negCone`: necessity of `IncidenceThree B C` from constancy
  of `windingSum B C` on `negCone B` (repaired Proposition 2.5).

## Source correspondence

- `main.tex` §2: Proposition 2.5 and its proof (lines 582–672:
  `incidenceThree_of_windingSum_const_on_negCone_inter_regSet`,
  `incidenceThree_of_windingSum_const_on_negCone`).

## Formalization Notes

- **Explicit `PairwiseNonParallel` and `NoThreeConsecutiveNull` hypotheses in Proposition 2.5
  (lines 583, 586–601, 671)**: Line 671 of the proof invokes `NoThreeConsecutiveNull` (omitted in
  line 583), and lines 586–601 perturb `\mathcal{C}` to pairwise non-parallel `\mathcal{C}'`
  preserving `\mathbf{w}(v; \mathcal{C}) = \mathbf{w}(v; \mathcal{C}')` only at a single regular
  basepoint `v` rather than globally on `V_{<0}`. Counterexamples when either condition is omitted
  appear in `Papers/arxiv_2302_14761/Converse.lean`.
-/

public section

namespace Papers.arxiv_2302_14761

open LinearMap (BilinForm)

/-! ### 1. Pure real-algebraic Cauchy–Schwarz saturation and subspace density helpers -/

section Helpers

private theorem eq_of_cs_and_le {p b₁ b₂ A C D : ℝ} (hp : 0 < p) (hbb : b₁ * b₂ < 0)
    (hC0 : 0 ≤ C) (hA : A ≤ p * b₁ ^ 2) (hC : C ≤ p * b₂ ^ 2) (hCS : D ^ 2 ≤ A * C)
    (hle : D ≤ p * (b₁ * b₂)) :
    A = p * b₁ ^ 2 ∧ C = p * b₂ ^ 2 ∧ D = p * (b₁ * b₂) := by
  have hb₁_ne : b₁ ≠ 0 := left_ne_zero_of_mul hbb.ne
  have hb₂_ne : b₂ ≠ 0 := right_ne_zero_of_mul hbb.ne
  have hpbb_neg : p * (b₁ * b₂) < 0 := mul_neg_of_pos_of_neg hp hbb
  have hsq_ge : (p * (b₁ * b₂)) ^ 2 ≤ D ^ 2 := by nlinarith
  have hprod_le : A * C ≤ (p * b₁ ^ 2) * (p * b₂ ^ 2) :=
    mul_le_mul hA hC hC0 (mul_nonneg hp.le (sq_nonneg b₁))
  have hprod_id : (p * b₁ ^ 2) * (p * b₂ ^ 2) = (p * (b₁ * b₂)) ^ 2 := by ring
  have heq_cs : A * C = (p * b₁ ^ 2) * (p * b₂ ^ 2) := by linarith
  have hA_eq : A = p * b₁ ^ 2 := by
    by_contra hne_A
    have hlt_A : A < p * b₁ ^ 2 := lt_of_le_of_ne hA hne_A
    have hpb₂_pos : 0 < p * b₂ ^ 2 := mul_pos hp (sq_pos_of_ne_zero hb₂_ne)
    have : A * C < (p * b₁ ^ 2) * (p * b₂ ^ 2) := by
      rcases hC0.eq_or_lt with hC_zero | hC_pos
      · rw [← hC_zero, mul_zero]; exact mul_pos (mul_pos hp (sq_pos_of_ne_zero hb₁_ne)) hpb₂_pos
      · exact (mul_lt_mul_of_pos_right hlt_A hC_pos).trans_le
          (mul_le_mul_of_nonneg_left hC (mul_nonneg hp.le (sq_nonneg b₁)))
    linarith
  have hC_eq : C = p * b₂ ^ 2 := by
    have hpb₁_ne : p * b₁ ^ 2 ≠ 0 := (mul_pos hp (sq_pos_of_ne_zero hb₁_ne)).ne'
    rw [hA_eq] at heq_cs
    exact mul_left_cancel₀ hpb₁_ne heq_cs
  have hD_eq : D = p * (b₁ * b₂) := by
    have hsq_eq : D ^ 2 = (p * (b₁ * b₂)) ^ 2 := by linarith
    nlinarith
  exact ⟨hA_eq, hC_eq, hD_eq⟩

private theorem two_le_of_incidenceTwo_noThreeConsecutiveNull {V : Type*} [AddCommGroup V]
    [Module ℝ V] {B : BilinForm ℝ V} {N : ℕ} [NeZero N] {C : ZMod N → V}
    (hI1 : IncidenceOne B C) (hI2 : IncidenceTwo B C) (hno3 : NoThreeConsecutiveNull B C) :
    2 ≤ N := by
  have hN0 : N ≠ 0 := NeZero.ne N
  by_contra! hlt
  have hN1 : N = 1 := by omega
  subst hN1
  have h01 : (0 : ZMod 1) + 1 = 0 := Subsingleton.elim _ _
  have h0m : (0 : ZMod 1) - 1 = 0 := Subsingleton.elim _ _
  rcases (incidenceOne_iff.mp hI1 0).lt_or_eq with hneg | hzero
  · have hpos : 0 < B (C 0) (C 0) * B (C ((0 : ZMod 1) + 1)) (C ((0 : ZMod 1) + 1)) := by
      rw [h01]; exact mul_pos_of_neg_of_neg hneg hneg
    have hgram := ((incidenceTwo_def B C).mp hI2 0).1 hpos
    rw [h01] at hgram
    nlinarith [sq (B (C 0) (C 0))]
  · refine (noThreeConsecutiveNull_def B C).mp hno3 0 ?_
    rw [h0m, h01]
    exact ⟨hzero, hzero, hzero⟩

private theorem dense_apply_ne_zero_subspace {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {ℓ : W →ₗ[ℝ] ℝ} {u : W} (hℓu : ℓ u ≠ 0) : Dense {x : W | ℓ x ≠ 0} := by
  rw [Metric.dense_iff]
  intro x r hr
  by_cases hx : ℓ x ≠ 0
  · exact ⟨x, Metric.mem_ball_self hr, hx⟩
  · push Not at hx
    let t : ℝ := r / (2 * (‖u‖ + 1))
    have hden : 0 < 2 * (‖u‖ + 1) := by positivity
    have ht : 0 < t := div_pos hr hden
    refine ⟨x + t • u, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg ht.le]
      calc t * ‖u‖ = r * ‖u‖ / (2 * (‖u‖ + 1)) := div_mul_eq_mul_div r _ _
        _ < r := (div_lt_iff₀ hden).mpr (by nlinarith [norm_nonneg u])
    · simp only [Set.mem_ofPred_eq, map_add, map_smul, smul_eq_mul, hx, zero_add]
      exact mul_ne_zero ht.ne' hℓu

private theorem exists_isotropic_dual_in_orth_converse {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : BilinForm ℝ V} (hBs : B.IsSymm) (hB : B.Nondegenerate) {u v : V} (hu0 : u ≠ 0)
    (huu : B u u = 0) (hvv : B v v < 0) (hvu : B v u = 0) :
    ∃ z : V, B u z = 1 ∧ B v z = 0 ∧ B z z = 0 := by
  have hex : ∃ y₀ : V, B u y₀ ≠ 0 := by
    by_contra! hall
    exact hu0 (hB.1 u hall)
  obtain ⟨y₀, hy₀⟩ := hex
  let y₁ := (B u y₀)⁻¹ • y₀
  have huy₁ : B u y₁ = 1 := by simp [y₁, map_smul, smul_eq_mul, inv_mul_cancel₀ hy₀]
  have huv : B u v = 0 := (hBs.eq u v).trans hvu
  have hv_ne : B v v ≠ 0 := hvv.ne
  let y₂ := y₁ - (B v y₁ / B v v) • v
  have huy₂ : B u y₂ = 1 := by simp [y₂, map_sub, map_smul, smul_eq_mul, huy₁, huv]
  have hvy₂ : B v y₂ = 0 := by simp [y₂, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hv_ne]
  let z := y₂ - (B y₂ y₂ / 2) • u
  refine ⟨z, ?_, ?_, ?_⟩
  · simp [z, map_sub, map_smul, smul_eq_mul, huy₂, huu]
  · simp [z, map_sub, map_smul, smul_eq_mul, hvy₂, hvu]
  · simp only [z, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hBs.eq y₂ u, huy₂, huu]
    ring

private theorem nonneg_and_cs_of_ortho_neg_pair {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {B : BilinForm ℝ V} (hBs : B.IsSymm)
    (hsigNeg : sigNeg B.toQuadraticMap = 2) {u₁ u₂ w₁ w₂ : V}
    (hu₁ : B u₁ u₁ < 0) (hu₂ : B u₂ u₂ < 0) (hu₁₂ : B u₁ u₂ = 0)
    (hw₁₁ : B w₁ u₁ = 0) (hw₁₂ : B w₁ u₂ = 0)
    (hw₂₁ : B w₂ u₁ = 0) (hw₂₂ : B w₂ u₂ = 0) :
    0 ≤ B w₁ w₁ ∧ 0 ≤ B w₂ w₂ ∧ B w₁ w₂ ^ 2 ≤ B w₁ w₁ * B w₂ w₂ := by
  have hnn (w : V) (ha : B w u₁ = 0) (hb : B w u₂ = 0) : 0 ≤ B w w := by
    by_contra! hww
    let f : Fin 3 → V := ![u₁, u₂, w]
    have hortho : B.iIsOrtho f := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact hu₁₂
      · exact (hBs.eq u₁ w).trans ha
      · exact (hBs.eq u₂ u₁).trans hu₁₂
      · exact (hij rfl).elim
      · exact (hBs.eq u₂ w).trans hb
      · exact ha
      · exact hb
      · exact (hij rfl).elim
    have hneg (i : Fin 3) : B (f i) (f i) < 0 := by fin_cases i; exacts [hu₁, hu₂, hww]
    have hcard := B.card_le_sigNeg_toQuadraticMap_of_iIsOrtho hortho hneg
    rw [Fintype.card_fin, hsigNeg] at hcard
    omega
  have hw₁_nn := hnn w₁ hw₁₁ hw₁₂
  have hw₂_nn := hnn w₂ hw₂₁ hw₂₂
  refine ⟨hw₁_nn, hw₂_nn, ?_⟩
  have hq (t : ℝ) : 0 ≤ B w₁ w₁ + 2 * B w₁ w₂ * t + B w₂ w₂ * t ^ 2 := by
    have ho₁ : B (w₁ + t • w₂) u₁ = 0 := by
      simp [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hw₁₁, hw₂₁]
    have ho₂ : B (w₁ + t • w₂) u₂ = 0 := by
      simp [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hw₁₂, hw₂₂]
    have h := hnn (w₁ + t • w₂) ho₁ ho₂
    have hexp : B (w₁ + t • w₂) (w₁ + t • w₂) =
        B w₁ w₁ + 2 * B w₁ w₂ * t + B w₂ w₂ * t ^ 2 := by
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        hBs.eq w₂ w₁]; ring
    linarith
  rcases hw₂_nn.eq_or_lt with hb0 | hb_pos
  · rw [← hb0, mul_zero]
    by_contra! hc_pos
    have hc_ne : B w₁ w₂ ≠ 0 := fun h ↦ by simp [h] at hc_pos
    have h2c : 2 * B w₁ w₂ ≠ 0 := mul_ne_zero two_ne_zero hc_ne
    have ht := hq (-(B w₁ w₁ + 1) / (2 * B w₁ w₂))
    rw [← hb0] at ht
    have hsimp : B w₁ w₁ + 2 * B w₁ w₂ * (-(B w₁ w₁ + 1) / (2 * B w₁ w₂)) +
        0 * (-(B w₁ w₁ + 1) / (2 * B w₁ w₂)) ^ 2 = -1 := by field_simp [h2c]; ring
    linarith
  · have hb_ne : B w₂ w₂ ≠ 0 := hb_pos.ne'
    have hmul : 0 ≤ B w₂ w₂ * (B w₁ w₁ + 2 * B w₁ w₂ * (-B w₁ w₂ / B w₂ w₂) +
        B w₂ w₂ * (-B w₁ w₂ / B w₂ w₂) ^ 2) := mul_nonneg hw₂_nn (hq (-B w₁ w₂ / B w₂ w₂))
    have hid : B w₂ w₂ * (B w₁ w₁ + 2 * B w₁ w₂ * (-B w₁ w₂ / B w₂ w₂) +
        B w₂ w₂ * (-B w₁ w₂ / B w₂ w₂) ^ 2) = B w₁ w₁ * B w₂ w₂ - B w₁ w₂ ^ 2 := by
      field_simp [hb_ne]; ring
    linarith

private theorem le_neg_mul_sq_of_gram {u v a b w : ℝ} (hu : u < 0)
    (h : 0 ≤ u * (a ^ 2 * u + b ^ 2 * v + w) - (a * u) ^ 2) : w ≤ (-v) * b ^ 2 := by
  nlinarith

private theorem lt_zero_of_lt_in_gram {u v a₁ a₂ b₁ b₂ w : ℝ} (hu : u < 0)
    (h : (-v) * (b₁ * b₂) < w) :
    u * (a₁ * a₂ * u + b₁ * b₂ * v + w) - (a₁ * u) * (a₂ * u) < 0 := by
  nlinarith

end Helpers

/-! ### 2. Negative-vector and null-vector branches of `(I.3)` -/

section Branches

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

private theorem incidenceThree_neg_of_prev_mul_next_neg {B : BilinForm ℝ V} (hBs : B.IsSymm)
    (hB : B.Nondegenerate) (hsigNeg : sigNeg B.toQuadraticMap = 2) {N : ℕ}
    {C : ZMod N → V} (hI1 : IncidenceOne B C) (hI2 : IncidenceTwo B C)
    (hpnp : PairwiseNonParallel C) {j : ZMod N} {v : V} (hv : v ∈ negCone B)
    (hvj : B v (C j) = 0) (hmul : B v (C (j - 1)) * B v (C (j + 1)) < 0)
    (hj_neg : B (C j) (C j) < 0) :
    B (C j) (C j) * B (C (j - 1)) (C (j + 1)) - B (C j) (C (j - 1)) * B (C j) (C (j + 1)) < 0 := by
  have hvv : B v v < 0 := mem_negCone_iff.mp hv
  have hv_ne : B v v ≠ 0 := hvv.ne
  have hj_neq : j - 1 ≠ j + 1 := fun heq ↦ by
    rw [heq] at hmul
    exact lt_irrefl (0 : ℝ) ((mul_self_nonneg _).trans_lt hmul)
  let u₁ := C j
  let x₁ := C (j - 1)
  let x₂ := C (j + 1)
  have hu₁_ne : B u₁ u₁ ≠ 0 := hj_neg.ne
  have hu₁v : B u₁ v = 0 := (hBs.eq u₁ v).trans hvj
  let a₁ := B u₁ x₁ / B u₁ u₁
  let b₁ := B v x₁ / B v v
  let w₁ := x₁ - a₁ • u₁ - b₁ • v
  let a₂ := B u₁ x₂ / B u₁ u₁
  let b₂ := B v x₂ / B v v
  let w₂ := x₂ - a₂ • u₁ - b₂ • v
  have hb₁ : B v x₁ = b₁ * B v v := (div_mul_cancel₀ _ hv_ne).symm
  have hb₂ : B v x₂ = b₂ * B v v := (div_mul_cancel₀ _ hv_ne).symm
  have hbb : b₁ * b₂ < 0 := by
    have hprod : B v v ^ 2 * (b₁ * b₂) < 0 := by
      calc B v v ^ 2 * (b₁ * b₂) = (b₁ * B v v) * (b₂ * B v v) := by ring
        _ = B v x₁ * B v x₂ := by rw [← hb₁, ← hb₂]
        _ < 0 := hmul
    exact neg_of_mul_neg_right hprod (sq_pos_of_ne_zero hv_ne).le
  have hb₂_ne : b₂ ≠ 0 := right_ne_zero_of_mul hbb.ne
  have hw₁u₁ : B w₁ u₁ = 0 := by
    simp [w₁, a₁, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hBs.eq x₁ u₁, hBs.eq v u₁, hu₁v, div_mul_cancel₀ _ hu₁_ne]
  have hw₁v : B w₁ v = 0 := by
    simp [w₁, b₁, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hBs.eq x₁ v, hu₁v, div_mul_cancel₀ _ hv_ne]
  have hw₂u₁ : B w₂ u₁ = 0 := by
    simp [w₂, a₂, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hBs.eq x₂ u₁, hBs.eq v u₁, hu₁v, div_mul_cancel₀ _ hu₁_ne]
  have hw₂v : B w₂ v = 0 := by
    simp [w₂, b₂, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hBs.eq x₂ v, hu₁v, div_mul_cancel₀ _ hv_ne]
  have hx₁_eq : x₁ = a₁ • u₁ + b₁ • v + w₁ := by simp [w₁, sub_sub]
  have hx₂_eq : x₂ = a₂ • u₁ + b₂ • v + w₂ := by simp [w₂, sub_sub]
  have ha₁ : B u₁ x₁ = a₁ * B u₁ u₁ := (div_mul_cancel₀ _ hu₁_ne).symm
  have ha₂ : B u₁ x₂ = a₂ * B u₁ u₁ := (div_mul_cancel₀ _ hu₁_ne).symm
  have hB₁₁ : B x₁ x₁ = a₁ ^ 2 * B u₁ u₁ + b₁ ^ 2 * B v v + B w₁ w₁ := by
    conv_lhs => rw [hx₁_eq]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hu₁v, hBs.eq v u₁, hw₁u₁, hBs.eq u₁ w₁, hw₁v, hBs.eq v w₁]; ring
  have hB₂₂ : B x₂ x₂ = a₂ ^ 2 * B u₁ u₁ + b₂ ^ 2 * B v v + B w₂ w₂ := by
    conv_lhs => rw [hx₂_eq]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hu₁v, hBs.eq v u₁, hw₂u₁, hBs.eq u₁ w₂, hw₂v, hBs.eq v w₂]; ring
  have hB₁₂ : B x₁ x₂ = a₁ * a₂ * B u₁ u₁ + b₁ * b₂ * B v v + B w₁ w₂ := by
    conv_lhs => rw [hx₁_eq, hx₂_eq]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hu₁v, hBs.eq v u₁, hw₁u₁, hBs.eq u₁ w₂, hw₂u₁, hw₁v, hBs.eq v w₂, hw₂v]; ring
  have hg₁ := sub_sq_prev_nonneg_of_incidenceTwo hBs hI1 hI2 j
  change 0 ≤ B u₁ u₁ * B x₁ x₁ - B u₁ x₁ ^ 2 at hg₁
  rw [hB₁₁, ha₁] at hg₁
  have hw₁_le : B w₁ w₁ ≤ (-B v v) * b₁ ^ 2 := le_neg_mul_sq_of_gram hj_neg hg₁
  have hg₂ := sub_sq_nonneg_of_incidenceTwo hI1 hI2 j
  change 0 ≤ B u₁ u₁ * B x₂ x₂ - B u₁ x₂ ^ 2 at hg₂
  rw [hB₂₂, ha₂] at hg₂
  have hw₂_le : B w₂ w₂ ≤ (-B v v) * b₂ ^ 2 := le_neg_mul_sq_of_gram hj_neg hg₂
  obtain ⟨_, hw₂_nn, hCS⟩ :=
    nonneg_and_cs_of_ortho_neg_pair hBs hsigNeg hj_neg hvv hu₁v hw₁u₁ hw₁v hw₂u₁ hw₂v
  change B u₁ u₁ * B x₁ x₂ - B u₁ x₁ * B u₁ x₂ < 0
  rw [hB₁₂, ha₁, ha₂]
  suffices hstrict : (-B v v) * (b₁ * b₂) < B w₁ w₂ from lt_zero_of_lt_in_gram hj_neg hstrict
  by_contra! hle
  obtain ⟨hw₁_eq, hw₂_eq, hw₁₂_eq⟩ :=
    eq_of_cs_and_le (neg_pos.mpr hvv) hbb hw₂_nn hw₁_le hw₂_le hCS hle
  have hx₁_zero : B x₁ x₁ = 0 := by
    rcases (incidenceOne_iff.mp hI1 (j - 1)).lt_or_eq with hx₁_neg | hx₁0
    · have hpos := sub_sq_prev_pos_of_neg_of_neg hBs hI2 hj_neg hx₁_neg
      change 0 < B u₁ u₁ * B x₁ x₁ - B u₁ x₁ ^ 2 at hpos
      rw [hB₁₁, ha₁, hw₁_eq] at hpos
      have hzero_rhs :
          B u₁ u₁ * (a₁ ^ 2 * B u₁ u₁ + b₁ ^ 2 * B v v + -B v v * b₁ ^ 2) -
            (a₁ * B u₁ u₁) ^ 2 = 0 := by ring
      linarith
    · exact hx₁0
  have hx₂_zero : B x₂ x₂ = 0 := by
    rcases (incidenceOne_iff.mp hI1 (j + 1)).lt_or_eq with hx₂_neg | hx₂0
    · have hpos := sub_sq_pos_of_neg_of_neg hI2 hj_neg hx₂_neg
      change 0 < B u₁ u₁ * B x₂ x₂ - B u₁ x₂ ^ 2 at hpos
      rw [hB₂₂, ha₂, hw₂_eq] at hpos
      have hzero_rhs :
          B u₁ u₁ * (a₂ ^ 2 * B u₁ u₁ + b₂ ^ 2 * B v v + -B v v * b₂ ^ 2) -
            (a₂ * B u₁ u₁) ^ 2 = 0 := by ring
      linarith
    · exact hx₂0
  have ha₁_zero : a₁ = 0 := by
    have hux₁ : B u₁ x₁ = 0 := by
      have h := bilin_next_eq_zero_of_self_eq_zero hI2 hx₁_zero
      rw [sub_add_cancel] at h
      exact (hBs.eq u₁ x₁).trans h
    dsimp only [a₁]; rw [hux₁, zero_div]
  have ha₂_zero : a₂ = 0 := by
    have hux₂ : B u₁ x₂ = 0 := by
      have h := (bilin_prev_eq_zero_of_self_eq_zero hBs hI2 hx₂_zero).1
      rwa [add_sub_cancel_right] at h
    dsimp only [a₂]; rw [hux₂, zero_div]
  let z := b₂ • w₁ - b₁ • w₂
  have hzu₁ : B z u₁ = 0 := by simp [z, map_sub, map_smul, hw₁u₁, hw₂u₁]
  have hzv : B z v = 0 := by simp [z, map_sub, map_smul, hw₁v, hw₂v]
  have hzz : B z z = 0 := by
    have hexp : B z z = b₂ ^ 2 * B w₁ w₁ - 2 * b₁ * b₂ * B w₁ w₂ + b₁ ^ 2 * B w₂ w₂ := by
      simp only [z, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        hBs.eq w₂ w₁]; ring
    rw [hexp, hw₁_eq, hw₁₂_eq, hw₂_eq]; ring
  have hz_zero : z = 0 := hB.1 z fun y ↦ by
    let y' := y - (B u₁ y / B u₁ u₁) • u₁ - (B v y / B v v) • v
    have hy'u₁ : B y' u₁ = 0 := by
      simp [y', map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        hBs.eq y u₁, hBs.eq v u₁, hu₁v, div_mul_cancel₀ _ hu₁_ne]
    have hy'v : B y' v = 0 := by
      simp [y', map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        hBs.eq y v, hu₁v, div_mul_cancel₀ _ hv_ne]
    obtain ⟨-, -, hcs_zy⟩ :=
      nonneg_and_cs_of_ortho_neg_pair hBs hsigNeg hj_neg hvv hu₁v hzu₁ hzv hy'u₁ hy'v
    rw [hzz, zero_mul] at hcs_zy
    have hzy' : B z y' = 0 := sq_eq_zero_iff.mp (le_antisymm hcs_zy (sq_nonneg _))
    have hzy_eq : B z y = B z y' := by simp [y', map_sub, map_smul, smul_eq_mul, hzu₁, hzv]
    exact hzy_eq.trans hzy'
  have hw₁_smul : w₁ = (b₁ / b₂) • w₂ := by
    have hbw : b₂ • w₁ = b₁ • w₂ := sub_eq_zero.mp hz_zero
    calc w₁ = b₂⁻¹ • (b₂ • w₁) := by rw [inv_smul_smul₀ hb₂_ne]
      _ = b₂⁻¹ • (b₁ • w₂) := by rw [hbw]
      _ = (b₁ / b₂) • w₂ := by rw [smul_smul, div_eq_inv_mul]
  have hx_par : x₁ = (b₁ / b₂) • x₂ := by
    rw [hx₁_eq, hx₂_eq, ha₁_zero, ha₂_zero, zero_smul, zero_add, zero_add, hw₁_smul, smul_add,
      smul_smul, div_mul_cancel₀ _ hb₂_ne]
  exact ((pairwiseNonParallel_def C).mp hpnp) (j - 1) (j + 1) hj_neq ⟨b₁ / b₂, hx_par⟩

private theorem incidenceThree_zero_of_prev_mul_next_neg {B : BilinForm ℝ V} (hBs : B.IsSymm)
    (hB : B.Nondegenerate) (hsigNeg : sigNeg B.toQuadraticMap = 2) {N : ℕ}
    {C : ZMod N → V} (hC : ∀ i : ZMod N, C i ≠ 0) (hI1 : IncidenceOne B C)
    (hI2 : IncidenceTwo B C) (hno3 : NoThreeConsecutiveNull B C) {j : ZMod N} {v : V}
    (hv : v ∈ negCone B) (hvj : B v (C j) = 0) (hmul : B v (C (j - 1)) * B v (C (j + 1)) < 0)
    (hj_zero : B (C j) (C j) = 0) : 0 < B (C (j - 1)) (C (j + 1)) := by
  have hvv : B v v < 0 := mem_negCone_iff.mp hv
  have hv_ne : B v v ≠ 0 := hvv.ne
  let u := C j
  let x₁ := C (j - 1)
  let x₂ := C (j + 1)
  have huu : B u u = 0 := hj_zero
  have hvu : B v u = 0 := hvj
  have huv : B u v = 0 := (hBs.eq u v).trans hvu
  obtain ⟨z, huz, hvz, hzz⟩ :=
    exists_isotropic_dual_in_orth_converse (u := u) hBs hB (hC j) huu hvv hvu
  have hux₁ : B u x₁ = 0 := (bilin_prev_eq_zero_of_self_eq_zero hBs hI2 hj_zero).2
  have hux₂ : B u x₂ = 0 := bilin_next_eq_zero_of_self_eq_zero hI2 hj_zero
  let a₁ := B z x₁
  let b₁ := B v x₁ / B v v
  let w₁ := x₁ - a₁ • u - b₁ • v
  let a₂ := B z x₂
  let b₂ := B v x₂ / B v v
  let w₂ := x₂ - a₂ • u - b₂ • v
  have hb₁ : B v x₁ = b₁ * B v v := (div_mul_cancel₀ _ hv_ne).symm
  have hb₂ : B v x₂ = b₂ * B v v := (div_mul_cancel₀ _ hv_ne).symm
  have hbb : b₁ * b₂ < 0 := by
    have hprod : B v v ^ 2 * (b₁ * b₂) < 0 := by
      calc B v v ^ 2 * (b₁ * b₂) = (b₁ * B v v) * (b₂ * B v v) := by ring
        _ = B v x₁ * B v x₂ := by rw [← hb₁, ← hb₂]
        _ < 0 := hmul
    exact neg_of_mul_neg_right hprod (sq_pos_of_ne_zero hv_ne).le
  have hw₁u : B w₁ u = 0 := by
    simp [w₁, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hBs.eq x₁ u, hux₁, huu, hvu]
  have hw₁z : B w₁ z = 0 := by
    simp [w₁, a₁, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hBs.eq x₁ z, huz, hvz]
  have hw₁v : B w₁ v = 0 := by
    simp [w₁, b₁, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hBs.eq x₁ v, huv, div_mul_cancel₀ _ hv_ne]
  have hw₂u : B w₂ u = 0 := by
    simp [w₂, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hBs.eq x₂ u, hux₂, huu, hvu]
  have hw₂z : B w₂ z = 0 := by
    simp [w₂, a₂, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hBs.eq x₂ z, huz, hvz]
  have hw₂v : B w₂ v = 0 := by
    simp [w₂, b₂, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hBs.eq x₂ v, huv, div_mul_cancel₀ _ hv_ne]
  let u₁ := u - z
  have hu₁_neg : B u₁ u₁ < 0 := by
    have hval : B u₁ u₁ = -2 := by
      simp only [u₁, map_sub, LinearMap.sub_apply, hBs.eq z u, huu, huz, hzz]; ring
    linarith
  have hu₁v : B u₁ v = 0 := by simp [u₁, map_sub, LinearMap.sub_apply, huv, hBs.eq z v, hvz]
  have hw₁u₁ : B w₁ u₁ = 0 := by simp [u₁, map_sub, hw₁u, hw₁z]
  have hw₂u₁ : B w₂ u₁ = 0 := by simp [u₁, map_sub, hw₂u, hw₂z]
  have hx₁_eq : x₁ = a₁ • u + b₁ • v + w₁ := by simp [w₁, sub_sub]
  have hx₂_eq : x₂ = a₂ • u + b₂ • v + w₂ := by simp [w₂, sub_sub]
  have hB₁₁ : B x₁ x₁ = b₁ ^ 2 * B v v + B w₁ w₁ := by
    conv_lhs => rw [hx₁_eq]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      huu, huv, hvu, hw₁u, hBs.eq u w₁, hw₁v, hBs.eq v w₁]; ring
  have hB₂₂ : B x₂ x₂ = b₂ ^ 2 * B v v + B w₂ w₂ := by
    conv_lhs => rw [hx₂_eq]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      huu, huv, hvu, hw₂u, hBs.eq u w₂, hw₂v, hBs.eq v w₂]; ring
  have hB₁₂ : B x₁ x₂ = b₁ * b₂ * B v v + B w₁ w₂ := by
    conv_lhs => rw [hx₁_eq, hx₂_eq]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      huu, huv, hvu, hw₁u, hBs.eq u w₂, hw₂u, hw₁v, hBs.eq v w₂, hw₂v]; ring
  have hw₁_le : B w₁ w₁ ≤ (-B v v) * b₁ ^ 2 := by
    have h1 : B x₁ x₁ ≤ 0 := incidenceOne_iff.mp hI1 (j - 1)
    have hsum_eq : b₁ ^ 2 * B v v + (-B v v * b₁ ^ 2) = 0 := by ring
    linarith [hB₁₁]
  have hw₂_le : B w₂ w₂ ≤ (-B v v) * b₂ ^ 2 := by
    have h2 : B x₂ x₂ ≤ 0 := incidenceOne_iff.mp hI1 (j + 1)
    have hsum_eq : b₂ ^ 2 * B v v + (-B v v * b₂ ^ 2) = 0 := by ring
    linarith [hB₂₂]
  obtain ⟨_, hw₂_nn, hCS⟩ :=
    nonneg_and_cs_of_ortho_neg_pair hBs hsigNeg hu₁_neg hvv hu₁v hw₁u₁ hw₁v hw₂u₁ hw₂v
  change 0 < B x₁ x₂
  rw [hB₁₂]
  suffices hstrict : (-B v v) * (b₁ * b₂) < B w₁ w₂ by
    have hsum_eq : b₁ * b₂ * B v v + (-B v v * (b₁ * b₂)) = 0 := by ring
    linarith
  by_contra! hle
  obtain ⟨hw₁_eq, hw₂_eq, -⟩ :=
    eq_of_cs_and_le (neg_pos.mpr hvv) hbb hw₂_nn hw₁_le hw₂_le hCS hle
  have hx₁_zero : B x₁ x₁ = 0 := by
    rw [hB₁₁, hw₁_eq]; ring
  have hx₂_zero : B x₂ x₂ = 0 := by
    rw [hB₂₂, hw₂_eq]; ring
  exact (noThreeConsecutiveNull_def B C).mp hno3 j ⟨hx₁_zero, hj_zero, hx₂_zero⟩

end Branches

/-! ### 3. Coordinate perturbation across `C_j^\perp` and coordinate-free Proposition 2.5 -/

section PropositionConverse

private theorem incidenceThree_of_const_coord {n N : ℕ} [NeZero N]
    {B : BilinForm ℝ (Fin n ⊕ Fin 2 → ℝ)} (hBs : B.IsSymm) (hB : B.Nondegenerate)
    (hsigNeg : sigNeg B.toQuadraticMap = 2)
    (hdiag : ∀ x y : Fin n ⊕ Fin 2 → ℝ,
      B x y = (∑ i : Fin n, x (Sum.inl i) * y (Sum.inl i)) -
        ∑ k : Fin 2, x (Sum.inr k) * y (Sum.inr k))
    {C : ZMod N → (Fin n ⊕ Fin 2 → ℝ)} (hC : ∀ i : ZMod N, C i ≠ 0)
    (hI1 : IncidenceOne B C) (hI2 : IncidenceTwo B C) (hno3 : NoThreeConsecutiveNull B C)
    (hpnp : PairwiseNonParallel C)
    (hconst : ∀ v w : Fin n ⊕ Fin 2 → ℝ,
      v ∈ negCone B ∩ regSet B C → w ∈ negCone B ∩ regSet B C →
        windingSum B C v = windingSum B C w) :
    IncidenceThree B C := by
  classical
  let W := Fin n ⊕ Fin 2 → ℝ
  have hN2 : 2 ≤ N := two_le_of_incidenceTwo_noThreeConsecutiveNull hI1 hI2 hno3
  have hone_ne : (1 : ZMod N) ≠ 0 := by
    intro h10
    have hdvd : N ∣ 1 := (ZMod.natCast_eq_zero_iff 1 N).mp (by simpa using h10)
    have hle : N ≤ 1 := Nat.le_of_dvd zero_lt_one hdvd
    omega
  rw [incidenceThree_def]
  intro j
  let K : Submodule ℝ W := LinearMap.ker (B.flip (C j))
  let a : ℝ := C j (Sum.inr 0)
  let b : ℝ := C j (Sum.inr 1)
  let v₀_vec : W := Sum.elim 0 (if a = 0 ∧ b = 0 then ![1, 0] else ![-b, a])
  have hv₀_ker : v₀_vec ∈ K := by
    change B v₀_vec (C j) = 0
    rw [hdiag]
    have h0 : (∑ i : Fin n, v₀_vec (Sum.inl i) * C j (Sum.inl i)) = 0 := by simp [v₀_vec]
    rw [h0, zero_sub, Fin.sum_univ_two]
    dsimp only [v₀_vec]
    split_ifs with hab
    · simp [a, b, hab.1, hab.2]
    · simp only [Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      dsimp only [a, b]; ring
  have hv₀_neg : v₀_vec ∈ negCone B := by
    rw [mem_negCone_iff, hdiag]
    have h0 : (∑ i : Fin n, v₀_vec (Sum.inl i) * v₀_vec (Sum.inl i)) = 0 := by simp [v₀_vec]
    rw [h0, zero_sub, Fin.sum_univ_two]
    dsimp only [v₀_vec]
    split_ifs with hab
    · simp
    · simp only [Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hne_ab : a ≠ 0 ∨ b ≠ 0 := by tauto
      rcases hne_ab with ha | hb
      · nlinarith [sq_pos_of_ne_zero ha, sq_nonneg b]
      · nlinarith [sq_nonneg a, sq_pos_of_ne_zero hb]
  have hex_ker (i : ZMod N) (hij : i ≠ j) : ∃ u : K, B u.1 (C i) ≠ 0 := by
    by_contra! hall
    have hy₀_ex : ∃ y₀ : W, B y₀ (C j) ≠ 0 := by
      by_contra! h0; exact hC j (hB.2 (C j) h0)
    obtain ⟨y₀, hy₀⟩ := hy₀_ex
    let c : ℝ := B y₀ (C i) / B y₀ (C j)
    have hpar : C i = c • C j := sub_eq_zero.mp (hB.2 (C i - c • C j) fun x ↦ by
      let x' : W := x - (B x (C j) / B y₀ (C j)) • y₀
      have hx'_ker : x' ∈ K := by
        change B x' (C j) = 0
        simp [x', map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
          div_mul_cancel₀ _ hy₀]
      have hx'i : B x' (C i) = 0 := hall ⟨x', hx'_ker⟩
      simp only [x', map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
        smul_eq_mul] at hx'i ⊢
      have hci : (B x (C j) / B y₀ (C j)) * B y₀ (C i) = c * B x (C j) := by
        dsimp only [c]; field_simp [hy₀]
      linarith)
    exact ((pairwiseNonParallel_def C).mp hpnp) i j hij ⟨c, hpar⟩
  have h_fin (s : Finset {i : ZMod N // i ≠ j}) :
      IsOpen (⋂ i ∈ s, {x : K | B x.1 (C i.1) ≠ 0}) ∧
        Dense (⋂ i ∈ s, {x : K | B x.1 (C i.1) ≠ 0}) := by
    induction s using Finset.induction_on with
    | empty => simp [isOpen_univ, dense_univ]
    | insert i s _ ih =>
      obtain ⟨u_i, hu_i⟩ := hex_ker i.1 i.2
      let ℓ : K →ₗ[ℝ] ℝ := (B.flip (C i.1)).comp K.subtype
      have hopen_i : IsOpen {x : K | B x.1 (C i.1) ≠ 0} :=
        isOpen_compl_singleton.preimage ℓ.continuous_of_finiteDimensional
      have hdense_i : Dense {x : K | B x.1 (C i.1) ≠ 0} :=
        dense_apply_ne_zero_subspace (ℓ := ℓ) (u := u_i) hu_i
      have hins : (⋂ k ∈ insert i s, {x : K | B x.1 (C k.1) ≠ 0}) =
          {x : K | B x.1 (C i.1) ≠ 0} ∩ ⋂ k ∈ s, {x : K | B x.1 (C k.1) ≠ 0} := by
        ext x; simp
      rw [hins]
      exact ⟨hopen_i.inter ih.1, hdense_i.inter_of_isOpen_left ih.2 hopen_i⟩
  have hopen_negK : IsOpen {x : K | x.1 ∈ negCone B} :=
    (isOpen_negCone B).preimage continuous_subtype_val
  have hne_negK : ({x : K | x.1 ∈ negCone B}).Nonempty := ⟨⟨v₀_vec, hv₀_ker⟩, hv₀_neg⟩
  obtain ⟨vK, hvK_neg, hvK_reg⟩ :=
    (h_fin Finset.univ).2.inter_open_nonempty _ hopen_negK hne_negK
  let v : W := vK.1
  have hv_neg : v ∈ negCone B := hvK_neg
  have hvj : B v (C j) = 0 := vK.2
  have hvi (i : ZMod N) (hij : i ≠ j) : B v (C i) ≠ 0 :=
    Set.mem_iInter₂.mp hvK_reg ⟨i, hij⟩ (Finset.mem_univ _)
  have hy₀_ex : ∃ y₀ : W, B y₀ (C j) ≠ 0 := by
    by_contra! h0; exact hC j (hB.2 (C j) h0)
  obtain ⟨y₀, hy₀⟩ := hy₀_ex
  let u : W := (B y₀ (C j))⁻¹ • y₀
  have huj : B u (C j) = 1 := by
    simp [u, map_smul, LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hy₀]
  let U_sign : {i : ZMod N // i ≠ j} → Set W := fun i ↦
    if 0 < B v (C i.1) then {x : W | 0 < B x (C i.1)} else {x : W | B x (C i.1) < 0}
  have hU_open (i : {i : ZMod N // i ≠ j}) : IsOpen (U_sign i) := by
    have hcont : Continuous fun x : W ↦ (B.flip (C i.1)) x :=
      (B.flip (C i.1)).continuous_of_finiteDimensional
    dsimp only [U_sign]; split_ifs
    exacts [isOpen_Ioi.preimage hcont, isOpen_Iio.preimage hcont]
  have hvU (i : {i : ZMod N // i ≠ j}) : v ∈ U_sign i := by
    dsimp only [U_sign]; split_ifs with hp
    exacts [hp, lt_of_le_of_ne (not_lt.mp hp) (hvi i.1 i.2)]
  let Ω : Set W := negCone B ∩ ⋂ i : {i : ZMod N // i ≠ j}, U_sign i
  have hΩ_open : IsOpen Ω := (isOpen_negCone B).inter (isOpen_iInter_of_finite hU_open)
  have hvΩ : v ∈ Ω := ⟨hv_neg, Set.mem_iInter.mpr hvU⟩
  have hcont_line : Continuous fun t : ℝ ↦ v + t • u := by fun_prop
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp (hΩ_open.preimage hcont_line) 0
    (by simpa using hvΩ)
  let ε : ℝ := δ / 2
  have hε_pos : 0 < ε := half_pos hδ_pos
  have hε_lt : ε < δ := half_lt_self hδ_pos
  have hε_mem : v + ε • u ∈ Ω := hδ_ball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε_pos]; exact hε_lt)
  have hmε_mem : v + (-ε) • u ∈ Ω := hδ_ball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos hε_pos]; exact hε_lt)
  let w₁ : W := v + ε • u
  let w₂ : W := v + (-ε) • u
  have hw₁j : B w₁ (C j) = ε := by
    simp [w₁, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hvj, huj]
  have hw₂j : B w₂ (C j) = -ε := by
    simp [w₂, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hvj, huj]
  have hw_sign (x : W) (hxΩ : x ∈ Ω) (i : ZMod N) (hij : i ≠ j) :
      B x (C i) ≠ 0 ∧ Real.sign (B x (C i)) = Real.sign (B v (C i)) := by
    have hxi : x ∈ U_sign ⟨i, hij⟩ := Set.mem_iInter.mp hxΩ.2 ⟨i, hij⟩
    dsimp only [U_sign] at hxi
    split_ifs at hxi with hp
    · exact ⟨hxi.ne', by rw [Real.sign_of_pos hxi, Real.sign_of_pos hp]⟩
    · have hvn : B v (C i) < 0 := lt_of_le_of_ne (not_lt.mp hp) (hvi i hij)
      exact ⟨hxi.ne, by rw [Real.sign_of_neg hxi, Real.sign_of_neg hvn]⟩
  have hw₁_reg : w₁ ∈ negCone B ∩ regSet B C :=
    ⟨hε_mem.1, mem_regSet_iff.mpr fun i ↦ by
      by_cases hij : i = j
      · subst hij; rw [hw₁j]; exact hε_pos.ne'
      · exact (hw_sign w₁ hε_mem i hij).1⟩
  have hw₂_reg : w₂ ∈ negCone B ∩ regSet B C :=
    ⟨hmε_mem.1, mem_regSet_iff.mpr fun i ↦ by
      by_cases hij : i = j
      · subst hij; rw [hw₂j]; exact (neg_lt_zero.mpr hε_pos).ne
      · exact (hw_sign w₂ hmε_mem i hij).1⟩
  have hw_eq : windingSum B C w₁ - windingSum B C w₂ = 0 :=
    sub_eq_zero.mpr (hconst w₁ w₂ hw₁_reg hw₂_reg)
  have hj1_ne : j + 1 ≠ j := fun h ↦ hone_ne (by linear_combination h)
  have hjm_ne : j - 1 ≠ j := fun h ↦ hone_ne (by linear_combination -h)
  let s : ZMod N → ℝ := fun i ↦ Real.sign (B v (C i))
  have hdiff_term (k : ZMod N) :
      Real.sign (B w₁ (C k)) * Real.sign (B w₁ (C (k + 1))) -
        Real.sign (B w₂ (C k)) * Real.sign (B w₂ (C (k + 1))) =
      (if k = j then 2 * s (j + 1) else 0) + (if k = j - 1 then 2 * s (j - 1) else 0) := by
    by_cases hkj : k = j
    · subst hkj
      rw [ite_eq_left rfl, ite_eq_right hjm_ne.symm, add_zero, hw₁j, hw₂j,
        Real.sign_of_pos hε_pos, Real.sign_of_neg (neg_lt_zero.mpr hε_pos),
        (hw_sign w₁ hε_mem (k + 1) hj1_ne).2, (hw_sign w₂ hmε_mem (k + 1) hj1_ne).2]
      dsimp only [s]; ring
    · rw [ite_eq_right hkj, zero_add]
      by_cases hkjm : k = j - 1
      · rw [ite_eq_left hkjm]
        have hk1 : k + 1 = j := by rw [hkjm, sub_add_cancel]
        rw [hk1, hw₁j, hw₂j, Real.sign_of_pos hε_pos, Real.sign_of_neg (neg_lt_zero.mpr hε_pos),
          (hw_sign w₁ hε_mem k hkj).2, (hw_sign w₂ hmε_mem k hkj).2, hkjm]
        dsimp only [s]; ring
      · rw [ite_eq_right hkjm]
        have hk1_ne : k + 1 ≠ j := fun h ↦ hkjm (eq_sub_of_add_eq h)
        rw [(hw_sign w₁ hε_mem k hkj).2, (hw_sign w₂ hmε_mem k hkj).2,
          (hw_sign w₁ hε_mem (k + 1) hk1_ne).2, (hw_sign w₂ hmε_mem (k + 1) hk1_ne).2, sub_self]
  have hsum_diff : windingSum B C w₁ - windingSum B C w₂ = 2 * s (j + 1) + 2 * s (j - 1) := by
    rw [windingSum_def, windingSum_def, ← Finset.sum_sub_distrib]
    calc (∑ k : ZMod N, (Real.sign (B w₁ (C k)) * Real.sign (B w₁ (C (k + 1))) -
            Real.sign (B w₂ (C k)) * Real.sign (B w₂ (C (k + 1)))))
        = ∑ k : ZMod N,
            ((if k = j then 2 * s (j + 1) else 0) + (if k = j - 1 then 2 * s (j - 1) else 0)) :=
          Finset.sum_congr rfl fun k _ ↦ hdiff_term k
      _ = 2 * s (j + 1) + 2 * s (j - 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
          simp
  have hs_sum : s (j - 1) + s (j + 1) = 0 := by linarith [hw_eq, hsum_diff]
  have hmul_neg : B v (C (j - 1)) * B v (C (j + 1)) < 0 := by
    have hm_ne := hvi (j - 1) hjm_ne
    have hp_ne := hvi (j + 1) hj1_ne
    rcases lt_or_gt_of_ne hm_ne with hm_lt | hm_gt <;>
      rcases lt_or_gt_of_ne hp_ne with hp_lt | hp_gt
    · dsimp only [s] at hs_sum
      rw [Real.sign_of_neg hm_lt, Real.sign_of_neg hp_lt] at hs_sum; norm_num at hs_sum
    · exact mul_neg_of_neg_of_pos hm_lt hp_gt
    · exact mul_neg_of_pos_of_neg hm_gt hp_lt
    · dsimp only [s] at hs_sum
      rw [Real.sign_of_pos hm_gt, Real.sign_of_pos hp_gt] at hs_sum; norm_num at hs_sum
  exact ⟨incidenceThree_neg_of_prev_mul_next_neg hBs hB hsigNeg hI1 hI2 hpnp hv_neg hvj hmul_neg,
    incidenceThree_zero_of_prev_mul_next_neg hBs hB hsigNeg hC hI1 hI2 hno3 hv_neg hvj hmul_neg⟩

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- For a symmetric non-degenerate real bilinear form `B` on a finite-dimensional real vector space
with `sigNeg B.toQuadraticMap = 2` and a pairwise non-parallel cyclic tuple `C : ZMod N → V` of
nonzero vectors satisfying `IncidenceOne`, `IncidenceTwo`, and `NoThreeConsecutiveNull`, if
`windingSum B C` is constant on `negCone B ∩ regSet B C`, then `C` satisfies `IncidenceThree B C`.
-/
theorem incidenceThree_of_windingSum_const_on_negCone_inter_regSet {B : BilinForm ℝ V}
    (hBs : B.IsSymm) (hB : B.Nondegenerate) (hsigNeg : sigNeg B.toQuadraticMap = 2)
    {N : ℕ} [NeZero N] {C : ZMod N → V} (hC : ∀ i : ZMod N, C i ≠ 0)
    (hI1 : IncidenceOne B C) (hI2 : IncidenceTwo B C) (hno3 : NoThreeConsecutiveNull B C)
    (hpnp : PairwiseNonParallel C)
    (hconst : ∀ v w : V, v ∈ negCone B ∩ regSet B C → w ∈ negCone B ∩ regSet B C →
      windingSum B C v = windingSum B C w) :
    IncidenceThree B C := by
  obtain ⟨e, he⟩ := exists_linearEquiv_realSignatureForm hBs hB rfl hsigNeg
  let W := Fin (sigPos B.toQuadraticMap) ⊕ Fin 2 → ℝ
  let B' : BilinForm ℝ W := B.compl₁₂ e.symm.toLinearMap e.symm.toLinearMap
  let C' : ZMod N → W := fun i ↦ e (C i)
  have hB'_apply (x y : V) : B' (e x) (e y) = B x y := by simp [B', LinearMap.compl₁₂_apply]
  have hB'_symm (p q : W) : B' p q = B (e.symm p) (e.symm q) := rfl
  have hB's : B'.IsSymm := ⟨fun p q ↦ hBs.eq (e.symm p) (e.symm q)⟩
  have hB' : B'.Nondegenerate := by
    refine ⟨fun p hp ↦ ?_, fun q hq ↦ ?_⟩
    · exact e.symm.map_eq_zero_iff.mp (hB.1 (e.symm p) fun y ↦ by
        simpa [B', LinearMap.compl₁₂_apply] using hp (e y))
    · exact e.symm.map_eq_zero_iff.mp (hB.2 (e.symm q) fun x ↦ by
        simpa [B', LinearMap.compl₁₂_apply] using hq (e x))
  have hsigNeg' : sigNeg B'.toQuadraticMap = 2 := by
    have heqv : B'.toQuadraticMap.Equivalent B.toQuadraticMap :=
      ⟨{ toLinearEquiv := e.symm, map_app' := fun _ ↦ rfl }⟩
    exact heqv.sigNeg_eq.trans hsigNeg
  have hdiag' (p q : W) :
      B' p q = (∑ i, p (Sum.inl i) * q (Sum.inl i)) - ∑ k, p (Sum.inr k) * q (Sum.inr k) := by
    rw [hB'_symm, he]
    simp only [LinearEquiv.apply_symm_apply]
  have hC' (i : ZMod N) : C' i ≠ 0 := fun h ↦ hC i (e.map_eq_zero_iff.mp h)
  have hI1' : IncidenceOne B' C' :=
    incidenceOne_iff.mpr fun j ↦ (hB'_apply (C j) (C j)).trans_le (incidenceOne_iff.mp hI1 j)
  have hI2' : IncidenceTwo B' C' := by
    rw [incidenceTwo_def]; intro j
    simpa only [C', hB'_apply] using (incidenceTwo_def B C).mp hI2 j
  have hno3' : NoThreeConsecutiveNull B' C' := by
    rw [noThreeConsecutiveNull_def]; intro j
    simpa only [C', hB'_apply] using (noThreeConsecutiveNull_def B C).mp hno3 j
  have hpnp' : PairwiseNonParallel C' := by
    rw [pairwiseNonParallel_def]; intro i j hij ⟨c, hc⟩
    exact ((pairwiseNonParallel_def C).mp hpnp) i j hij
      ⟨c, e.injective (by simpa only [C', map_smul] using hc)⟩
  have hB'_C (p : W) (j : ZMod N) : B' p (C' j) = B (e.symm p) (C j) := by
    simp [B', C', LinearMap.compl₁₂_apply]
  have hconst' (p q : W) (hp : p ∈ negCone B' ∩ regSet B' C')
      (hq : q ∈ negCone B' ∩ regSet B' C') : windingSum B' C' p = windingSum B' C' q := by
    have hp_neg : B (e.symm p) (e.symm p) < 0 := hB'_symm p p ▸ mem_negCone_iff.mp hp.1
    have hq_neg : B (e.symm q) (e.symm q) < 0 := hB'_symm q q ▸ mem_negCone_iff.mp hq.1
    have hpV : e.symm p ∈ negCone B ∩ regSet B C :=
      ⟨mem_negCone_iff.mpr hp_neg,
        mem_regSet_iff.mpr fun j ↦ hB'_C p j ▸ mem_regSet_iff.mp hp.2 j⟩
    have hqV : e.symm q ∈ negCone B ∩ regSet B C :=
      ⟨mem_negCone_iff.mpr hq_neg,
        mem_regSet_iff.mpr fun j ↦ hB'_C q j ▸ mem_regSet_iff.mp hq.2 j⟩
    have heq := hconst (e.symm p) (e.symm q) hpV hqV
    simpa only [windingSum_def, hB'_C] using heq
  have hI3' :=
    incidenceThree_of_const_coord hB's hB' hsigNeg' hdiag' hC' hI1' hI2' hno3' hpnp' hconst'
  rw [incidenceThree_def]
  intro j
  simpa only [C', hB'_apply] using (incidenceThree_def B' C').mp hI3' j

/-- For a symmetric non-degenerate real bilinear form `B` on a finite-dimensional real vector space
with `sigNeg B.toQuadraticMap = 2` and a pairwise non-parallel cyclic tuple `C : ZMod N → V` of
nonzero vectors satisfying `IncidenceOne`, `IncidenceTwo`, and `NoThreeConsecutiveNull`, if
`windingSum B C` is constant on `negCone B`, then `IncidenceThree B C` holds. -/
theorem incidenceThree_of_windingSum_const_on_negCone {B : BilinForm ℝ V}
    (hBs : B.IsSymm) (hB : B.Nondegenerate) (hsigNeg : sigNeg B.toQuadraticMap = 2)
    {N : ℕ} [NeZero N] {C : ZMod N → V} (hC : ∀ i : ZMod N, C i ≠ 0)
    (hI1 : IncidenceOne B C) (hI2 : IncidenceTwo B C) (hno3 : NoThreeConsecutiveNull B C)
    (hpnp : PairwiseNonParallel C)
    (hconst : ∀ v w : V, v ∈ negCone B → w ∈ negCone B → windingSum B C v = windingSum B C w) :
    IncidenceThree B C :=
  incidenceThree_of_windingSum_const_on_negCone_inter_regSet hBs hB hsigNeg hC hI1 hI2 hno3 hpnp
    fun v w hv hw ↦ hconst v w hv.1 hw.1

end PropositionConverse

end Papers.arxiv_2302_14761
