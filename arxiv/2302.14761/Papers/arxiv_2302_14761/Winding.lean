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

public import Mathlib.Topology.Connected.PathConnected
public import Papers.arxiv_2302_14761.Defs

import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Winding-Sum Constancy on the Negative Cone

Coordinate-free separation across isotropic and negative hyperplanes, local constancy of the
winding sum on the entire negative cone, path-connectedness of the negative cone in signature
`(n, 2)`, and global constancy of `\mathbf{w}(-; \mathcal{C})` on `V_{<0}` (hence identical
vanishing of the indefinite theta kernel and summand on `V_{<0}`) for *On the convergence of
certain indefinite theta series* by Xiaoyu Zhang (`arXiv:2302.14761v1`,
`main.tex`, §1–§2, lines 140–406).

## Main declarations

- Sign helpers: `sign_mul_sign_eq_neg_one_of_mul_neg`, `sign_add_sign_of_mul_neg`.
- Neighbor separation across `v^\perp` on `negCone`: `bilin_prev_mul_next_lt_zero_of_mem_negCone`,
  `sign_prev_mul_sign_next_eq_neg_one`, `sign_prev_mul_sign_next_lt_zero_of_mem_negCone`,
  `sign_prev_add_sign_next_eq_zero_of_mem_negCone`, `windingSum_eq_of_sign_eq_of_ne_zero`.
- Local and pathwise constancy on `negCone`: `isLocallyConstant_windingSum_restrict_negCone`,
  `windingSum_comp_eq_of_continuous_negCone`, `windingSum_comp_eq_of_continuousOn_negCone`.
- Path-connectedness and global constancy on `negCone`: `isPathConnected_negCone`,
  `isConnected_negCone`, `windingSum_eq_of_mem_negCone`, `indefThetaKernel_eq_zero_of_mem_negCone`,
  `indefThetaTerm_eq_zero_of_mem_negCone`.

## Source correspondence

- `main.tex` §1: first assertion of `\label{main theorem}`(1)
  (line 199: `windingSum_eq_of_mem_negCone`, `indefThetaKernel_eq_zero_of_mem_negCone`,
  `indefThetaTerm_eq_zero_of_mem_negCone`).
- `main.tex` §2: `\label{v_1v_3<0}` (lines 311–363:
  `bilin_prev_mul_next_lt_zero_of_mem_negCone`, `sign_prev_mul_sign_next_eq_neg_one`,
  `sign_prev_mul_sign_next_lt_zero_of_mem_negCone`,
  `sign_prev_add_sign_next_eq_zero_of_mem_negCone`), `\label{w(gamma(t);C) is constant on t}`
  (lines 382–393: `isLocallyConstant_windingSum_restrict_negCone`,
  `windingSum_comp_eq_of_continuous_negCone`, `windingSum_comp_eq_of_continuousOn_negCone`),
  `\label{w(v;C) is constant on negative vectors}` (lines 397–405: `isPathConnected_negCone`,
  `windingSum_eq_of_mem_negCone`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_14761

open LinearMap (BilinForm)

/-! ### 1. Real sign identities for opposite-sign pairs -/

/-- If two real numbers have strictly negative product, the product of their `Real.sign` values is
`-1`. -/
theorem sign_mul_sign_eq_neg_one_of_mul_neg {a b : ℝ} (hab : a * b < 0) :
    Real.sign a * Real.sign b = -1 := by
  rcases mul_neg_iff.mp hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [Real.sign_of_pos ha, Real.sign_of_neg hb]; ring
  · rw [Real.sign_of_neg ha, Real.sign_of_pos hb]; ring

/-- If two real numbers have strictly negative product, their `Real.sign` values sum to `0`. -/
theorem sign_add_sign_of_mul_neg {a b : ℝ} (hab : a * b < 0) :
    Real.sign a + Real.sign b = 0 := by
  rcases mul_neg_iff.mp hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [Real.sign_of_pos ha, Real.sign_of_neg hb]; ring
  · rw [Real.sign_of_neg ha, Real.sign_of_pos hb]; ring

/-! ### 2. Orthogonal-complement positivity and neighbor separation on `negCone` -/

section Separation

private theorem mul_neg_of_sq_le_and_lt {p b₁ b₂ A C D : ℝ} (hp : 0 < p) (hC0 : 0 ≤ C)
    (hA : A ≤ p * b₁ ^ 2) (hC : C ≤ p * b₂ ^ 2) (hCS : D ^ 2 ≤ A * C)
    (hlt : p * (b₁ * b₂) < D) : b₁ * b₂ < 0 := by
  by_contra! hge
  have h1 : 0 ≤ p * (b₁ * b₂) := mul_nonneg hp.le hge
  have hD : 0 < D := h1.trans_lt hlt
  have h2 : (p * (b₁ * b₂)) ^ 2 < D ^ 2 := by nlinarith
  have h3 : A * C ≤ (p * b₁ ^ 2) * (p * b₂ ^ 2) :=
    mul_le_mul hA hC hC0 (mul_nonneg hp.le (sq_nonneg b₁))
  have h4 : (p * b₁ ^ 2) * (p * b₂ ^ 2) = (p * (b₁ * b₂)) ^ 2 := by ring
  linarith

private theorem sq_le_mul_of_forall_quad_nonneg {a b c : ℝ} (hb : 0 ≤ b)
    (hq : ∀ t : ℝ, 0 ≤ a + 2 * c * t + b * t ^ 2) : c ^ 2 ≤ a * b := by
  rcases hb.eq_or_lt with rfl | hb_pos
  · have hc0 : c = 0 := by
      by_contra hc
      have h := hq (-(a + 1) / (2 * c))
      have h2c : 2 * c ≠ 0 := mul_ne_zero two_ne_zero hc
      have hsimp : a + 2 * c * (-(a + 1) / (2 * c)) + 0 * (-(a + 1) / (2 * c)) ^ 2 = -1 := by
        field_simp [h2c]; ring
      linarith
    simp [hc0]
  · have h := hq (-c / b)
    have hb_ne : b ≠ 0 := hb_pos.ne'
    have hmul : 0 ≤ b * (a + 2 * c * (-c / b) + b * (-c / b) ^ 2) := mul_nonneg hb h
    have hid : b * (a + 2 * c * (-c / b) + b * (-c / b) ^ 2) = a * b - c ^ 2 := by
      field_simp [hb_ne]; ring
    linarith

private theorem exists_isotropic_dual_in_orth {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : BilinForm ℝ V} (hBs : B.IsSymm) (hB : B.Nondegenerate) {u v : V} (hu0 : u ≠ 0)
    (huu : B u u = 0) (hvv : B v v < 0) (hvu : B v u = 0) :
    ∃ z : V, B u z = 1 ∧ B v z = 0 ∧ B z z = 0 := by
  have hex : ∃ y₀ : V, B u y₀ ≠ 0 := by
    by_contra! hall
    exact hu0 (hB.1 u hall)
  obtain ⟨y₀, hy₀⟩ := hex
  let y₁ := (B u y₀)⁻¹ • y₀
  have huy₁ : B u y₁ = 1 := by
    simp [y₁, map_smul, smul_eq_mul, inv_mul_cancel₀ hy₀]
  have huv : B u v = 0 := (hBs.eq u v).trans hvu
  have hv_ne : B v v ≠ 0 := hvv.ne
  let y₂ := y₁ - (B v y₁ / B v v) • v
  have huy₂ : B u y₂ = 1 := by
    simp [y₂, map_sub, map_smul, smul_eq_mul, huy₁, huv]
  have hvy₂ : B v y₂ = 0 := by
    simp [y₂, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hv_ne]
  let z := y₂ - (B y₂ y₂ / 2) • u
  refine ⟨z, ?_, ?_, ?_⟩
  · simp [z, map_sub, map_smul, smul_eq_mul, huy₂, huu]
  · simp [z, map_sub, map_smul, smul_eq_mul, hvy₂, hvu]
  · simp only [z, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hBs.eq y₂ u, huy₂, huu]
    ring

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

private theorem nonneg_of_ortho_neg_pair {B : BilinForm ℝ V} (hBs : B.IsSymm)
    (hsigNeg : sigNeg B.toQuadraticMap = 2) {u₁ u₂ w : V}
    (hu₁ : B u₁ u₁ < 0) (hu₂ : B u₂ u₂ < 0) (hu₁₂ : B u₁ u₂ = 0)
    (hw₁ : B w u₁ = 0) (hw₂ : B w u₂ = 0) : 0 ≤ B w w := by
  by_contra! hww
  let f : Fin 3 → V := ![u₁, u₂, w]
  have hortho : B.iIsOrtho f := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hu₁₂
    · exact (hBs.eq u₁ w).trans hw₁
    · exact (hBs.eq u₂ u₁).trans hu₁₂
    · exact (hij rfl).elim
    · exact (hBs.eq u₂ w).trans hw₂
    · exact hw₁
    · exact hw₂
    · exact (hij rfl).elim
  have hneg (i : Fin 3) : B (f i) (f i) < 0 := by
    fin_cases i
    exacts [hu₁, hu₂, hww]
  have hcard := B.card_le_sigNeg_toQuadraticMap_of_iIsOrtho hortho hneg
  rw [Fintype.card_fin, hsigNeg] at hcard
  omega

private theorem sq_bilin_le_of_ortho_neg_pair {B : BilinForm ℝ V} (hBs : B.IsSymm)
    (hsigNeg : sigNeg B.toQuadraticMap = 2) {u₁ u₂ w₁ w₂ : V}
    (hu₁ : B u₁ u₁ < 0) (hu₂ : B u₂ u₂ < 0) (hu₁₂ : B u₁ u₂ = 0)
    (hw₁₁ : B w₁ u₁ = 0) (hw₁₂ : B w₁ u₂ = 0)
    (hw₂₁ : B w₂ u₁ = 0) (hw₂₂ : B w₂ u₂ = 0) :
    B w₁ w₂ ^ 2 ≤ B w₁ w₁ * B w₂ w₂ := by
  have hb : 0 ≤ B w₂ w₂ := nonneg_of_ortho_neg_pair hBs hsigNeg hu₁ hu₂ hu₁₂ hw₂₁ hw₂₂
  refine sq_le_mul_of_forall_quad_nonneg hb fun t ↦ ?_
  have ho₁ : B (w₁ + t • w₂) u₁ = 0 := by
    simp [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hw₁₁, hw₂₁]
  have ho₂ : B (w₁ + t • w₂) u₂ = 0 := by
    simp [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hw₁₂, hw₂₂]
  have hnn := nonneg_of_ortho_neg_pair hBs hsigNeg hu₁ hu₂ hu₁₂ ho₁ ho₂
  have hexp : B (w₁ + t • w₂) (w₁ + t • w₂) =
      B w₁ w₁ + 2 * B w₁ w₂ * t + B w₂ w₂ * t ^ 2 := by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hBs.eq w₂ w₁]
    ring
  linarith

private theorem bilin_prev_mul_next_lt_zero_of_self_neg {B : BilinForm ℝ V} (hBs : B.IsSymm)
    (hsigNeg : sigNeg B.toQuadraticMap = 2) {N : ℕ} {C : ZMod N → V}
    (hI1 : IncidenceOne B C) (hI2 : IncidenceTwo B C) (hI3 : IncidenceThree B C)
    {j : ZMod N} {v : V} (hv : v ∈ negCone B) (hvj : B v (C j) = 0)
    (hj_neg : B (C j) (C j) < 0) : B v (C (j - 1)) * B v (C (j + 1)) < 0 := by
  let u₁ := C j
  let x₁ := C (j - 1)
  let x₂ := C (j + 1)
  have hvv : B v v < 0 := mem_negCone_iff.mp hv
  have hu₁v : B u₁ v = 0 := (hBs.eq u₁ v).trans hvj
  let a₁ := B u₁ x₁ / B u₁ u₁
  let b₁ := B v x₁ / B v v
  let w₁ := x₁ - a₁ • u₁ - b₁ • v
  let a₂ := B u₁ x₂ / B u₁ u₁
  let b₂ := B v x₂ / B v v
  let w₂ := x₂ - a₂ • u₁ - b₂ • v
  have hu₁_ne : B u₁ u₁ ≠ 0 := hj_neg.ne
  have hv_ne : B v v ≠ 0 := hvv.ne
  have hw₁u₁ : B w₁ u₁ = 0 := by
    simp only [w₁, a₁, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hBs.eq x₁ u₁, hBs.eq v u₁, hu₁v, mul_zero, div_mul_cancel₀ _ hu₁_ne, sub_self]
  have hw₁v : B w₁ v = 0 := by
    simp only [w₁, b₁, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hBs.eq x₁ v, hu₁v, mul_zero, sub_zero, div_mul_cancel₀ _ hv_ne, sub_self]
  have hw₂u₁ : B w₂ u₁ = 0 := by
    simp only [w₂, a₂, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hBs.eq x₂ u₁, hBs.eq v u₁, hu₁v, mul_zero, div_mul_cancel₀ _ hu₁_ne, sub_self]
  have hw₂v : B w₂ v = 0 := by
    simp only [w₂, b₂, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hBs.eq x₂ v, hu₁v, mul_zero, sub_zero, div_mul_cancel₀ _ hv_ne, sub_self]
  have hx₁_eq : x₁ = a₁ • u₁ + b₁ • v + w₁ := by simp [w₁, sub_sub]
  have hx₂_eq : x₂ = a₂ • u₁ + b₂ • v + w₂ := by simp [w₂, sub_sub]
  have ha₁ : B u₁ x₁ = a₁ * B u₁ u₁ := (div_mul_cancel₀ _ hu₁_ne).symm
  have ha₂ : B u₁ x₂ = a₂ * B u₁ u₁ := (div_mul_cancel₀ _ hu₁_ne).symm
  have hb₁ : B v x₁ = b₁ * B v v := (div_mul_cancel₀ _ hv_ne).symm
  have hb₂ : B v x₂ = b₂ * B v v := (div_mul_cancel₀ _ hv_ne).symm
  have hB₁₁ : B x₁ x₁ = a₁ ^ 2 * B u₁ u₁ + b₁ ^ 2 * B v v + B w₁ w₁ := by
    conv_lhs => rw [hx₁_eq]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hu₁v, hBs.eq v u₁, hw₁u₁, hBs.eq u₁ w₁, hw₁v, hBs.eq v w₁]
    ring
  have hB₂₂ : B x₂ x₂ = a₂ ^ 2 * B u₁ u₁ + b₂ ^ 2 * B v v + B w₂ w₂ := by
    conv_lhs => rw [hx₂_eq]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hu₁v, hBs.eq v u₁, hw₂u₁, hBs.eq u₁ w₂, hw₂v, hBs.eq v w₂]
    ring
  have hB₁₂ : B x₁ x₂ = a₁ * a₂ * B u₁ u₁ + b₁ * b₂ * B v v + B w₁ w₂ := by
    conv_lhs => rw [hx₁_eq, hx₂_eq]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hu₁v, hBs.eq v u₁, hw₁u₁, hBs.eq u₁ w₂, hw₂u₁, hw₁v, hBs.eq v w₂, hw₂v]
    ring
  have hg₁ := sub_sq_prev_nonneg_of_incidenceTwo hBs hI1 hI2 j
  change 0 ≤ B u₁ u₁ * B x₁ x₁ - B u₁ x₁ ^ 2 at hg₁
  rw [hB₁₁, ha₁] at hg₁
  have hg₁' : B u₁ u₁ * (b₁ ^ 2 * B v v + B w₁ w₁) ≥ 0 := by linarith
  have hA : B w₁ w₁ ≤ (-B v v) * b₁ ^ 2 := by nlinarith
  have hg₂ := sub_sq_nonneg_of_incidenceTwo hI1 hI2 j
  change 0 ≤ B u₁ u₁ * B x₂ x₂ - B u₁ x₂ ^ 2 at hg₂
  rw [hB₂₂, ha₂] at hg₂
  have hg₂' : B u₁ u₁ * (b₂ ^ 2 * B v v + B w₂ w₂) ≥ 0 := by linarith
  have hC_le : B w₂ w₂ ≤ (-B v v) * b₂ ^ 2 := by nlinarith
  have hi3 := incidenceThree_of_neg hI3 hj_neg
  change B u₁ u₁ * B x₁ x₂ - B u₁ x₁ * B u₁ x₂ < 0 at hi3
  rw [hB₁₂, ha₁, ha₂] at hi3
  have hi3' : B u₁ u₁ * (b₁ * b₂ * B v v + B w₁ w₂) < 0 := by linarith
  have hlt : (-B v v) * (b₁ * b₂) < B w₁ w₂ := by nlinarith
  have hw₂_nn : 0 ≤ B w₂ w₂ :=
    nonneg_of_ortho_neg_pair hBs hsigNeg hj_neg hvv hu₁v hw₂u₁ hw₂v
  have hCS : B w₁ w₂ ^ 2 ≤ B w₁ w₁ * B w₂ w₂ :=
    sq_bilin_le_of_ortho_neg_pair hBs hsigNeg hj_neg hvv hu₁v hw₁u₁ hw₁v hw₂u₁ hw₂v
  have hbb : b₁ * b₂ < 0 :=
    mul_neg_of_sq_le_and_lt (neg_pos.mpr hvv) hw₂_nn hA hC_le hCS hlt
  change B v x₁ * B v x₂ < 0
  rw [hb₁, hb₂]
  have hid : (b₁ * B v v) * (b₂ * B v v) = B v v ^ 2 * (b₁ * b₂) := by ring
  rw [hid]
  exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hv_ne) hbb

private theorem bilin_prev_mul_next_lt_zero_of_self_zero {B : BilinForm ℝ V} (hBs : B.IsSymm)
    (hB : B.Nondegenerate) (hsigNeg : sigNeg B.toQuadraticMap = 2) {N : ℕ} {C : ZMod N → V}
    (hC : ∀ i : ZMod N, C i ≠ 0) (hI1 : IncidenceOne B C) (hI2 : IncidenceTwo B C)
    (hI3 : IncidenceThree B C) {j : ZMod N} {v : V} (hv : v ∈ negCone B) (hvj : B v (C j) = 0)
    (hj_zero : B (C j) (C j) = 0) : B v (C (j - 1)) * B v (C (j + 1)) < 0 := by
  let u := C j
  let x₁ := C (j - 1)
  let x₂ := C (j + 1)
  have huu : B u u = 0 := hj_zero
  have hvu : B v u = 0 := hvj
  have hvv : B v v < 0 := mem_negCone_iff.mp hv
  have hv_ne : B v v ≠ 0 := hvv.ne
  have huv : B u v = 0 := (hBs.eq u v).trans hvu
  obtain ⟨z, huz, hvz, hzz⟩ := exists_isotropic_dual_in_orth (u := u) hBs hB (hC j) huu hvv hvu
  have hux₁ : B u x₁ = 0 := (bilin_prev_eq_zero_of_self_eq_zero hBs hI2 hj_zero).2
  have hux₂ : B u x₂ = 0 := bilin_next_eq_zero_of_self_eq_zero hI2 hj_zero
  let a₁ := B z x₁
  let b₁ := B v x₁ / B v v
  let w₁ := x₁ - a₁ • u - b₁ • v
  let a₂ := B z x₂
  let b₂ := B v x₂ / B v v
  let w₂ := x₂ - a₂ • u - b₂ • v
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
  have hb₁ : B v x₁ = b₁ * B v v := (div_mul_cancel₀ _ hv_ne).symm
  have hb₂ : B v x₂ = b₂ * B v v := (div_mul_cancel₀ _ hv_ne).symm
  have hB₁₁ : B x₁ x₁ = b₁ ^ 2 * B v v + B w₁ w₁ := by
    conv_lhs => rw [hx₁_eq]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      huu, huv, hvu, hw₁u, hBs.eq u w₁, hw₁v, hBs.eq v w₁]
    ring
  have hB₂₂ : B x₂ x₂ = b₂ ^ 2 * B v v + B w₂ w₂ := by
    conv_lhs => rw [hx₂_eq]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      huu, huv, hvu, hw₂u, hBs.eq u w₂, hw₂v, hBs.eq v w₂]
    ring
  have hB₁₂ : B x₁ x₂ = b₁ * b₂ * B v v + B w₁ w₂ := by
    conv_lhs => rw [hx₁_eq, hx₂_eq]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      huu, huv, hvu, hw₁u, hBs.eq u w₂, hw₂u, hw₁v, hBs.eq v w₂, hw₂v]
    ring
  have hA : B w₁ w₁ ≤ (-B v v) * b₁ ^ 2 := by
    have h1 : B x₁ x₁ ≤ 0 := incidenceOne_iff.mp hI1 (j - 1)
    linarith [hB₁₁]
  have hC_le : B w₂ w₂ ≤ (-B v v) * b₂ ^ 2 := by
    have h2 : B x₂ x₂ ≤ 0 := incidenceOne_iff.mp hI1 (j + 1)
    linarith [hB₂₂]
  have hlt : (-B v v) * (b₁ * b₂) < B w₁ w₂ := by
    have hi3 : 0 < B x₁ x₂ := incidenceThree_of_zero hI3 hj_zero
    linarith [hB₁₂]
  have hw₂_nn : 0 ≤ B w₂ w₂ :=
    nonneg_of_ortho_neg_pair hBs hsigNeg hu₁_neg hvv hu₁v hw₂u₁ hw₂v
  have hCS : B w₁ w₂ ^ 2 ≤ B w₁ w₁ * B w₂ w₂ :=
    sq_bilin_le_of_ortho_neg_pair hBs hsigNeg hu₁_neg hvv hu₁v hw₁u₁ hw₁v hw₂u₁ hw₂v
  have hbb : b₁ * b₂ < 0 :=
    mul_neg_of_sq_le_and_lt (neg_pos.mpr hvv) hw₂_nn hA hC_le hCS hlt
  change B v x₁ * B v x₂ < 0
  rw [hb₁, hb₂]
  have hid : (b₁ * B v v) * (b₂ * B v v) = B v v ^ 2 * (b₁ * b₂) := by ring
  rw [hid]
  exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hv_ne) hbb

/-- For a symmetric non-degenerate real bilinear form `B` with `sigNeg B.toQuadraticMap = 2`
and a cyclic tuple `C : ZMod N → V` of nonzero vectors satisfying `IncidenceOne`, `IncidenceTwo`,
and `IncidenceThree`, if `v ∈ negCone B` is orthogonal to `C j`, then `B v (C (j - 1))` and
`B v (C (j + 1))` have strictly negative product. -/
theorem bilin_prev_mul_next_lt_zero_of_mem_negCone {B : BilinForm ℝ V} (hBs : B.IsSymm)
    (hB : B.Nondegenerate) (hsigNeg : sigNeg B.toQuadraticMap = 2)
    {N : ℕ} {C : ZMod N → V} (hC : ∀ i : ZMod N, C i ≠ 0)
    (hI1 : IncidenceOne B C) (hI2 : IncidenceTwo B C) (hI3 : IncidenceThree B C)
    {j : ZMod N} {v : V} (hv : v ∈ negCone B) (hvj : B v (C j) = 0) :
    B v (C (j - 1)) * B v (C (j + 1)) < 0 := by
  rcases (incidenceOne_iff.mp hI1 j).lt_or_eq with hj_neg | hj_zero
  · exact bilin_prev_mul_next_lt_zero_of_self_neg hBs hsigNeg hI1 hI2 hI3 hv hvj hj_neg
  · exact bilin_prev_mul_next_lt_zero_of_self_zero hBs hB hsigNeg hC hI1 hI2 hI3 hv hvj hj_zero

/-- Under the hypotheses of `bilin_prev_mul_next_lt_zero_of_mem_negCone`, the signs of
`B v (C (j - 1))` and `B v (C (j + 1))` multiply to `-1`. -/
theorem sign_prev_mul_sign_next_eq_neg_one {B : BilinForm ℝ V} (hBs : B.IsSymm)
    (hB : B.Nondegenerate) (hsigNeg : sigNeg B.toQuadraticMap = 2)
    {N : ℕ} {C : ZMod N → V} (hC : ∀ i : ZMod N, C i ≠ 0)
    (hI1 : IncidenceOne B C) (hI2 : IncidenceTwo B C) (hI3 : IncidenceThree B C)
    {j : ZMod N} {v : V} (hv : v ∈ negCone B) (hvj : B v (C j) = 0) :
    Real.sign (B v (C (j - 1))) * Real.sign (B v (C (j + 1))) = -1 :=
  sign_mul_sign_eq_neg_one_of_mul_neg
    (bilin_prev_mul_next_lt_zero_of_mem_negCone hBs hB hsigNeg hC hI1 hI2 hI3 hv hvj)

/-- For a symmetric non-degenerate real bilinear form `B` with `sigNeg B.toQuadraticMap = 2`
and a cyclic tuple `C : ZMod N → V` of nonzero vectors satisfying `IncidenceOne`, `IncidenceTwo`,
and `IncidenceThree`, if `v ∈ negCone B` satisfies `B v (C j) = 0`, then
`Real.sign (B v (C (j - 1))) * Real.sign (B v (C (j + 1))) < 0`. -/
theorem sign_prev_mul_sign_next_lt_zero_of_mem_negCone {B : BilinForm ℝ V} (hBs : B.IsSymm)
    (hB : B.Nondegenerate) (hsigNeg : sigNeg B.toQuadraticMap = 2)
    {N : ℕ} {C : ZMod N → V} (hC : ∀ i : ZMod N, C i ≠ 0)
    (hI1 : IncidenceOne B C) (hI2 : IncidenceTwo B C) (hI3 : IncidenceThree B C)
    {j : ZMod N} {v : V} (hv : v ∈ negCone B) (hvj : B v (C j) = 0) :
    Real.sign (B v (C (j - 1))) * Real.sign (B v (C (j + 1))) < 0 := by
  rw [sign_prev_mul_sign_next_eq_neg_one hBs hB hsigNeg hC hI1 hI2 hI3 hv hvj]
  norm_num

/-- For a symmetric non-degenerate real bilinear form `B` with `sigNeg B.toQuadraticMap = 2`
and a cyclic tuple `C : ZMod N → V` of nonzero vectors satisfying `IncidenceOne`, `IncidenceTwo`,
and `IncidenceThree`, if `v ∈ negCone B` satisfies `B v (C j) = 0`, then
`Real.sign (B v (C (j - 1))) + Real.sign (B v (C (j + 1))) = 0`. -/
theorem sign_prev_add_sign_next_eq_zero_of_mem_negCone {B : BilinForm ℝ V} (hBs : B.IsSymm)
    (hB : B.Nondegenerate) (hsigNeg : sigNeg B.toQuadraticMap = 2)
    {N : ℕ} {C : ZMod N → V} (hC : ∀ i : ZMod N, C i ≠ 0)
    (hI1 : IncidenceOne B C) (hI2 : IncidenceTwo B C) (hI3 : IncidenceThree B C)
    {j : ZMod N} {v : V} (hv : v ∈ negCone B) (hvj : B v (C j) = 0) :
    Real.sign (B v (C (j - 1))) + Real.sign (B v (C (j + 1))) = 0 :=
  sign_add_sign_of_mul_neg
    (bilin_prev_mul_next_lt_zero_of_mem_negCone hBs hB hsigNeg hC hI1 hI2 hI3 hv hvj)

/-- If `v₀ ∈ negCone B` and `v : V` preserves the sign of `B v₀ (C j)` at every index `j` where
`B v₀ (C j) ≠ 0`, then `windingSum B C v = windingSum B C v₀`. -/
theorem windingSum_eq_of_sign_eq_of_ne_zero {B : BilinForm ℝ V} (hBs : B.IsSymm)
    (hB : B.Nondegenerate) (hsigNeg : sigNeg B.toQuadraticMap = 2)
    {N : ℕ} [NeZero N] {C : ZMod N → V} (hC : ∀ i : ZMod N, C i ≠ 0)
    (hI1 : IncidenceOne B C) (hI2 : IncidenceTwo B C) (hI3 : IncidenceThree B C)
    {v₀ v : V} (hv₀ : v₀ ∈ negCone B)
    (hsign : ∀ j : ZMod N, B v₀ (C j) ≠ 0 → Real.sign (B v (C j)) = Real.sign (B v₀ (C j))) :
    windingSum B C v = windingSum B C v₀ := by
  let f : ZMod N → ℝ := fun j ↦ Real.sign (B v (C j))
  let f₀ : ZMod N → ℝ := fun j ↦ Real.sign (B v₀ (C j))
  let δ : ZMod N → ℝ := fun j ↦ f j - f₀ j
  have hδ (j : ZMod N) (hj : B v₀ (C j) ≠ 0) : δ j = 0 := sub_eq_zero.mpr (hsign j hj)
  have hδ_mul (j : ZMod N) : δ j * δ (j + 1) = 0 := by
    by_cases hj : B v₀ (C j) = 0
    · have hlt := bilin_prev_mul_next_lt_zero_of_mem_negCone hBs hB hsigNeg hC hI1 hI2 hI3 hv₀ hj
      have hj1 : B v₀ (C (j + 1)) ≠ 0 := right_ne_zero_of_mul hlt.ne
      rw [hδ (j + 1) hj1, mul_zero]
    · rw [hδ j hj, zero_mul]
  have hδ_cross (j : ZMod N) : δ j * (f₀ (j - 1) + f₀ (j + 1)) = 0 := by
    by_cases hj : B v₀ (C j) = 0
    · rw [sign_prev_add_sign_next_eq_zero_of_mem_negCone hBs hB hsigNeg hC hI1 hI2 hI3 hv₀ hj,
        mul_zero]
    · rw [hδ j hj, zero_mul]
  have hshift : (∑ j : ZMod N, f₀ j * δ (j + 1)) = ∑ j : ZMod N, f₀ (j - 1) * δ j := by
    have h := Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) fun k ↦ f₀ (k - 1) * δ k
    change (∑ j : ZMod N, f₀ ((j + 1) - 1) * δ (j + 1)) = _ at h
    simpa only [add_sub_cancel_right] using h
  have hexp : (∑ j : ZMod N, f j * f (j + 1)) =
      (∑ j : ZMod N, f₀ j * f₀ (j + 1)) +
        ((∑ j : ZMod N, δ j * f₀ (j + 1)) + ∑ j : ZMod N, f₀ j * δ (j + 1)) +
        ∑ j : ZMod N, δ j * δ (j + 1) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [δ]; ring
  have hcross_sum : (∑ j : ZMod N, δ j * f₀ (j + 1)) + (∑ j : ZMod N, f₀ (j - 1) * δ j) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    calc δ j * f₀ (j + 1) + f₀ (j - 1) * δ j
        = δ j * (f₀ (j - 1) + f₀ (j + 1)) := by ring
      _ = 0 := hδ_cross j
  rw [windingSum_def, windingSum_def]
  change (∑ j : ZMod N, f j * f (j + 1)) = ∑ j : ZMod N, f₀ j * f₀ (j + 1)
  rw [hexp, hshift, hcross_sum, Finset.sum_eq_zero fun j _ ↦ hδ_mul j, add_zero, add_zero]

end Separation

/-! ### 3. Local constancy, pathwise constancy, and path-connectedness on normed spaces -/

section Topological

private theorem joinedIn_puncturedPlane_e0 {z : Fin 2 → ℝ} (hz : 0 < z 0 ^ 2 + z 1 ^ 2) :
    JoinedIn {w : Fin 2 → ℝ | 0 < w 0 ^ 2 + w 1 ^ 2} z ![1, 0] := by
  let S : Set (Fin 2 → ℝ) := {w | 0 < w 0 ^ 2 + w 1 ^ 2}
  rcases le_or_gt 0 (z 1) with hz1 | hz1
  · have h1 : JoinedIn S z ![0, 1] := by
      refine JoinedIn.ofLine (f := fun t ↦ (1 - t) • z + t • ![0, 1]) (by fun_prop)
        (by simp) (by simp) ?_
      rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
      simp only [S, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, add_zero,
        mul_one]
      rcases ht0.eq_or_lt with rfl | ht_pos
      · simpa using hz
      · have hnn : 0 ≤ (1 - t) * z 1 := mul_nonneg (sub_nonneg.mpr ht1) hz1
        have hpos : 0 < (1 - t) * z 1 + t := by linarith
        nlinarith [sq_nonneg ((1 - t) * z 0), sq_pos_of_pos hpos]
    have h2 : JoinedIn S ![0, 1] ![1, 0] := by
      refine JoinedIn.ofLine (f := fun t ↦ (1 - t) • ![0, 1] + t • ![1, 0]) (by fun_prop)
        (by simp) (by simp) ?_
      rintro _ ⟨t, -, rfl⟩
      simp only [S, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, zero_add,
        mul_one, add_zero]
      nlinarith [sq_nonneg (t - 1 / 2)]
    exact h1.trans h2
  · have h1 : JoinedIn S z ![0, -1] := by
      refine JoinedIn.ofLine (f := fun t ↦ (1 - t) • z + t • ![0, -1]) (by fun_prop)
        (by simp) (by simp) ?_
      rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
      simp only [S, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, add_zero]
      have hnp : (1 - t) * z 1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht1) hz1.le
      have hneg : (1 - t) * z 1 + t * (-1) < 0 := by
        rcases ht0.eq_or_lt with rfl | ht_pos
        · simpa using hz1
        · linarith
      nlinarith [sq_nonneg ((1 - t) * z 0), sq_pos_of_neg hneg]
    have h2 : JoinedIn S ![0, -1] ![1, 0] := by
      refine JoinedIn.ofLine (f := fun t ↦ (1 - t) • ![0, -1] + t • ![1, 0]) (by fun_prop)
        (by simp) (by simp) ?_
      rintro _ ⟨t, -, rfl⟩
      simp only [S, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, zero_add,
        mul_one, add_zero]
      nlinarith [sq_nonneg (t - 1 / 2)]
    exact h1.trans h2

private theorem isPathConnected_coordNegCone (n : ℕ) :
    IsPathConnected {p : Fin n ⊕ Fin 2 → ℝ |
      (∑ i : Fin n, p (Sum.inl i) ^ 2) - (∑ j : Fin 2, p (Sum.inr j) ^ 2) < 0} := by
  let S : Set (Fin n ⊕ Fin 2 → ℝ) :=
    {p | (∑ i : Fin n, p (Sum.inl i) ^ 2) - (∑ j : Fin 2, p (Sum.inr j) ^ 2) < 0}
  let p₀ : Fin n ⊕ Fin 2 → ℝ := Sum.elim 0 ![1, 0]
  have hp₀ : p₀ ∈ S := by
    simp [S, p₀, Fin.sum_univ_two]
  refine ⟨p₀, hp₀, fun p hp ↦ ?_⟩
  let y : Fin n → ℝ := p ∘ Sum.inl
  let z : Fin 2 → ℝ := p ∘ Sum.inr
  have hp_eq : Sum.elim y z = p := by
    ext k; cases k <;> rfl
  have hyz : (∑ i : Fin n, y i ^ 2) < z 0 ^ 2 + z 1 ^ 2 := by
    simpa only [y, z, Function.comp_apply, Set.mem_ofPred_eq, Fin.sum_univ_two, sub_lt_zero]
      using hp
  have hz_pos : 0 < z 0 ^ 2 + z 1 ^ 2 :=
    (Finset.sum_nonneg fun i _ ↦ sq_nonneg (y i)).trans_lt hyz
  have hjoin_y : JoinedIn S p (Sum.elim 0 z) := by
    refine JoinedIn.ofLine (f := fun t ↦ Sum.elim ((1 - t) • y) z) ?_
      (by simp [hp_eq]) (by simp) ?_
    · refine (continuous_pi fun k ↦ ?_).continuousOn
      cases k <;> simp only [Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul] <;> fun_prop
    · rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
      have ht_sq : (1 - t) ^ 2 ≤ 1 := by nlinarith
      have hsum_y : (∑ i : Fin n, ((1 - t) * y i) ^ 2) = (1 - t) ^ 2 * ∑ i : Fin n, y i ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hle : (1 - t) ^ 2 * (∑ i : Fin n, y i ^ 2) ≤ ∑ i : Fin n, y i ^ 2 :=
        mul_le_of_le_one_left (Finset.sum_nonneg fun i _ ↦ sq_nonneg (y i)) ht_sq
      simp only [S, Set.mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul,
        Fin.sum_univ_two]
      linarith [hyz]
  have hjoin_z : JoinedIn S (Sum.elim 0 z) p₀ := by
    let ι : (Fin 2 → ℝ) → (Fin n ⊕ Fin 2 → ℝ) := Sum.elim 0
    have hι : Continuous ι := by
      refine continuous_pi fun k ↦ ?_
      cases k <;> simp only [ι, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply] <;> fun_prop
    refine ((joinedIn_puncturedPlane_e0 hz_pos).map hι.continuousOn).mono ?_
    rintro _ ⟨w, hw, rfl⟩
    simp only [Set.mem_ofPred_eq] at hw
    have h0 : (∑ _ : Fin n, (0 : ℝ) ^ 2) = 0 := by simp
    simp only [S, ι, Set.mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, h0,
      Fin.sum_univ_two, zero_sub, Left.neg_neg_iff]
    exact hw
  exact (hjoin_y.trans hjoin_z).symm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- On a finite-dimensional real normed space, for a symmetric non-degenerate bilinear form `B`
with `sigNeg B.toQuadraticMap = 2` and a cyclic tuple `C : ZMod N → V` of nonzero vectors
satisfying `IncidenceOne`, `IncidenceTwo`, and `IncidenceThree`, the restriction of
`windingSum B C` to `negCone B` is locally constant. -/
theorem isLocallyConstant_windingSum_restrict_negCone {B : BilinForm ℝ V} (hBs : B.IsSymm)
    (hB : B.Nondegenerate) (hsigNeg : sigNeg B.toQuadraticMap = 2)
    {N : ℕ} [NeZero N] {C : ZMod N → V} (hC : ∀ i : ZMod N, C i ≠ 0)
    (hI1 : IncidenceOne B C) (hI2 : IncidenceTwo B C) (hI3 : IncidenceThree B C) :
    IsLocallyConstant (Set.domRestrict (negCone B) (windingSum B C)) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  let U : ZMod N → Set (negCone B) := fun j ↦
    if 0 < B x.1 (C j) then {y | 0 < B y.1 (C j)}
    else if B x.1 (C j) < 0 then {y | B y.1 (C j) < 0}
    else Set.univ
  have hU_open (j : ZMod N) : IsOpen (U j) := by
    have hcont : Continuous fun y : negCone B ↦ (B.flip (C j)) y.1 :=
      (B.flip (C j)).continuous_of_finiteDimensional.comp continuous_subtype_val
    dsimp only [U]; split_ifs
    exacts [isOpen_Ioi.preimage hcont, isOpen_Iio.preimage hcont, isOpen_univ]
  have hxU (j : ZMod N) : x ∈ U j := by
    dsimp only [U]; split_ifs with hp hn
    exacts [hp, hn, trivial]
  refine Filter.eventually_of_mem
    ((isOpen_iInter_of_finite hU_open).mem_nhds (Set.mem_iInter.mpr hxU)) fun y hy ↦ ?_
  have hy_mem : ∀ j : ZMod N, y ∈ U j := Set.mem_iInter.mp hy
  simp only [Set.domRestrict_apply]
  refine windingSum_eq_of_sign_eq_of_ne_zero hBs hB hsigNeg hC hI1 hI2 hI3 x.2 fun j hj ↦ ?_
  have hyj := hy_mem j
  dsimp only [U] at hyj
  split_ifs at hyj with hp hn
  · rw [Real.sign_of_pos hyj, Real.sign_of_pos hp]
  · rw [Real.sign_of_neg hyj, Real.sign_of_neg hn]
  · exact (hj (le_antisymm (not_lt.mp hp) (not_lt.mp hn))).elim

/-- Along any continuous map `γ : X → V` from a preconnected topological space `X` into
`negCone B`, `windingSum B C (γ t)` is constant when `B` is symmetric, non-degenerate with
`sigNeg B.toQuadraticMap = 2`, and `C` consists of nonzero vectors satisfying
`IncidenceOne`, `IncidenceTwo`, and `IncidenceThree`. -/
theorem windingSum_comp_eq_of_continuous_negCone {X : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] {B : BilinForm ℝ V} (hBs : B.IsSymm) (hB : B.Nondegenerate)
    (hsigNeg : sigNeg B.toQuadraticMap = 2) {N : ℕ} [NeZero N] {C : ZMod N → V}
    (hC : ∀ i : ZMod N, C i ≠ 0) (hI1 : IncidenceOne B C) (hI2 : IncidenceTwo B C)
    (hI3 : IncidenceThree B C) {γ : X → V} (hγ : Continuous γ)
    (hγ_neg : ∀ t : X, γ t ∈ negCone B) (s t : X) :
    windingSum B C (γ s) = windingSum B C (γ t) := by
  let f : X → negCone B := fun u ↦ ⟨γ u, hγ_neg u⟩
  have hf : Continuous f := hγ.subtype_mk hγ_neg
  exact ((isLocallyConstant_windingSum_restrict_negCone hBs hB hsigNeg hC hI1 hI2
    hI3).comp_continuous hf).apply_eq_of_preconnectedSpace s t

/-- Along any continuous path `γ : ℝ → V` on `[0, 1]` taking values in `negCone B`,
`windingSum B C (γ t)` is constant on `[0, 1]` (requiring no finiteness condition on
`{t ∈ [0, 1] | γ t ∉ regSet B C}`). -/
theorem windingSum_comp_eq_of_continuousOn_negCone {B : BilinForm ℝ V} (hBs : B.IsSymm)
    (hB : B.Nondegenerate) (hsigNeg : sigNeg B.toQuadraticMap = 2)
    {N : ℕ} [NeZero N] {C : ZMod N → V} (hC : ∀ i : ZMod N, C i ≠ 0)
    (hI1 : IncidenceOne B C) (hI2 : IncidenceTwo B C) (hI3 : IncidenceThree B C)
    {γ : ℝ → V} (hγ : ContinuousOn γ (Set.Icc 0 1))
    (hγ_neg : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ negCone B)
    {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    windingSum B C (γ s) = windingSum B C (γ t) := by
  have : PreconnectedSpace (Set.Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
  exact windingSum_comp_eq_of_continuous_negCone hBs hB hsigNeg hC hI1 hI2 hI3
    (continuousOn_iff_continuous_domRestrict.mp hγ) (fun u ↦ hγ_neg u.1 u.2) ⟨s, hs⟩ ⟨t, ht⟩

/-- On a finite-dimensional real normed space, the negative cone `negCone B` of any symmetric
non-degenerate bilinear form `B` with `sigNeg B.toQuadraticMap = 2` is path-connected. -/
theorem isPathConnected_negCone {B : BilinForm ℝ V} (hBs : B.IsSymm) (hB : B.Nondegenerate)
    (hsigNeg : sigNeg B.toQuadraticMap = 2) : IsPathConnected (negCone B) := by
  obtain ⟨e, he⟩ := exists_linearEquiv_realSignatureForm hBs hB rfl hsigNeg
  let S : Set (Fin (sigPos B.toQuadraticMap) ⊕ Fin 2 → ℝ) :=
    {p | (∑ i, p (Sum.inl i) ^ 2) - (∑ j, p (Sum.inr j) ^ 2) < 0}
  have hset : negCone B = e.symm '' S := by
    ext x
    constructor
    · intro hx
      refine ⟨e x, ?_, e.symm_apply_apply x⟩
      have hxx := he x x
      simp only [S, Set.mem_ofPred_eq, sq]
      linarith [mem_negCone_iff.mp hx]
    · rintro ⟨p, hp, rfl⟩
      rw [mem_negCone_iff, he]
      simp only [S, Set.mem_ofPred_eq, LinearEquiv.apply_symm_apply, sq] at hp ⊢
      exact hp
  rw [hset]
  exact (isPathConnected_coordNegCone _).image e.symm.toLinearMap.continuous_of_finiteDimensional

/-- On a finite-dimensional real normed space, the negative cone `negCone B` of any symmetric
non-degenerate bilinear form `B` with `sigNeg B.toQuadraticMap = 2` is connected. -/
theorem isConnected_negCone {B : BilinForm ℝ V} (hBs : B.IsSymm) (hB : B.Nondegenerate)
    (hsigNeg : sigNeg B.toQuadraticMap = 2) : IsConnected (negCone B) :=
  (isPathConnected_negCone hBs hB hsigNeg).isConnected

private theorem windingSum_eq_of_mem_negCone_normed {B : BilinForm ℝ V} (hBs : B.IsSymm)
    (hB : B.Nondegenerate) (hsigNeg : sigNeg B.toQuadraticMap = 2)
    {N : ℕ} [NeZero N] {C : ZMod N → V} (hC : ∀ i : ZMod N, C i ≠ 0)
    (hI1 : IncidenceOne B C) (hI2 : IncidenceTwo B C) (hI3 : IncidenceThree B C)
    {v w : V} (hv : v ∈ negCone B) (hw : w ∈ negCone B) :
    windingSum B C v = windingSum B C w := by
  have : PreconnectedSpace (negCone B) :=
    Subtype.preconnectedSpace (isConnected_negCone hBs hB hsigNeg).isPreconnected
  exact (isLocallyConstant_windingSum_restrict_negCone hBs hB hsigNeg hC hI1 hI2
    hI3).apply_eq_of_preconnectedSpace ⟨v, hv⟩ ⟨w, hw⟩

end Topological

/-! ### 4. Global constancy of `windingSum` and vanishing of `indefThetaKernel` on `negCone` -/

section GlobalConstancy

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- For a symmetric non-degenerate real bilinear form `B` on a finite-dimensional real vector space
with `sigNeg B.toQuadraticMap = 2` and a cyclic tuple `C : ZMod N → V` of nonzero vectors
satisfying `IncidenceOne`, `IncidenceTwo`, and `IncidenceThree`, the winding sum `windingSum B C`
takes the same value at any two negative vectors `v, w ∈ negCone B`. -/
theorem windingSum_eq_of_mem_negCone {B : BilinForm ℝ V} (hBs : B.IsSymm)
    (hB : B.Nondegenerate) (hsigNeg : sigNeg B.toQuadraticMap = 2)
    {N : ℕ} [NeZero N] {C : ZMod N → V} (hC : ∀ i : ZMod N, C i ≠ 0)
    (hI1 : IncidenceOne B C) (hI2 : IncidenceTwo B C) (hI3 : IncidenceThree B C)
    {v w : V} (hv : v ∈ negCone B) (hw : w ∈ negCone B) :
    windingSum B C v = windingSum B C w := by
  obtain ⟨e, _⟩ := exists_linearEquiv_realSignatureForm hBs hB rfl hsigNeg
  let W := Fin (sigPos B.toQuadraticMap) ⊕ Fin 2 → ℝ
  let B' : BilinForm ℝ W := B.compl₁₂ e.symm.toLinearMap e.symm.toLinearMap
  let C' : ZMod N → W := fun i ↦ e (C i)
  have hB'_apply (x y : V) : B' (e x) (e y) = B x y := by
    simp [B', LinearMap.compl₁₂_apply]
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
  have hC' (i : ZMod N) : C' i ≠ 0 := fun h ↦ hC i (e.map_eq_zero_iff.mp h)
  have hI1' : IncidenceOne B' C' :=
    incidenceOne_iff.mpr fun j ↦ (hB'_apply (C j) (C j)).trans_le (incidenceOne_iff.mp hI1 j)
  have hI2' : IncidenceTwo B' C' := by
    rw [incidenceTwo_def]
    intro j
    simpa only [C', hB'_apply] using (incidenceTwo_def B C).mp hI2 j
  have hI3' : IncidenceThree B' C' := by
    rw [incidenceThree_def]
    intro j
    simpa only [C', hB'_apply] using (incidenceThree_def B C).mp hI3 j
  have hv' : e v ∈ negCone B' :=
    mem_negCone_iff.mpr ((hB'_apply v v).trans_lt (mem_negCone_iff.mp hv))
  have hw' : e w ∈ negCone B' :=
    mem_negCone_iff.mpr ((hB'_apply w w).trans_lt (mem_negCone_iff.mp hw))
  have hwind (x : V) : windingSum B' C' (e x) = windingSum B C x := by
    simp only [windingSum_def, C', hB'_apply]
  rw [← hwind v, ← hwind w]
  exact windingSum_eq_of_mem_negCone_normed hB's hB' hsigNeg' hC' hI1' hI2' hI3' hv' hw'

/-- Under the hypotheses of `windingSum_eq_of_mem_negCone`, the indefinite theta kernel
`indefThetaKernel B C v x` vanishes identically for `v, x ∈ negCone B`. -/
theorem indefThetaKernel_eq_zero_of_mem_negCone {B : BilinForm ℝ V} (hBs : B.IsSymm)
    (hB : B.Nondegenerate) (hsigNeg : sigNeg B.toQuadraticMap = 2)
    {N : ℕ} [NeZero N] {C : ZMod N → V} (hC : ∀ i : ZMod N, C i ≠ 0)
    (hI1 : IncidenceOne B C) (hI2 : IncidenceTwo B C) (hI3 : IncidenceThree B C)
    {v x : V} (hv : v ∈ negCone B) (hx : x ∈ negCone B) :
    indefThetaKernel B C v x = 0 := by
  rw [indefThetaKernel_def,
    windingSum_eq_of_mem_negCone hBs hB hsigNeg hC hI1 hI2 hI3 hx hv, sub_self]

/-- Under the hypotheses of `windingSum_eq_of_mem_negCone`, every single summand
`indefThetaTerm B C v x τ` vanishes when both `v` and `x` lie in `negCone B`. -/
theorem indefThetaTerm_eq_zero_of_mem_negCone {B : BilinForm ℝ V} (hBs : B.IsSymm)
    (hB : B.Nondegenerate) (hsigNeg : sigNeg B.toQuadraticMap = 2)
    {N : ℕ} [NeZero N] {C : ZMod N → V} (hC : ∀ i : ZMod N, C i ≠ 0)
    (hI1 : IncidenceOne B C) (hI2 : IncidenceTwo B C) (hI3 : IncidenceThree B C)
    {v x : V} (hv : v ∈ negCone B) (hx : x ∈ negCone B) (τ : UpperHalfPlane) :
    indefThetaTerm B C v x τ = 0 :=
  indefThetaTerm_eq_zero_of_kernel_eq_zero
    (indefThetaKernel_eq_zero_of_mem_negCone hBs hB hsigNeg hC hI1 hI2 hI3 hv hx) τ

end GlobalConstancy

end Papers.arxiv_2302_14761
