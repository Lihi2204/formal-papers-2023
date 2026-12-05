module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shafiu Jibrin, James W. Swift,
   "On Second-Order Cone Functions", arXiv:2308.01360, https://arxiv.org/abs/2308.01360.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2308_01360.Defs

/-!
# Uniqueness of Quadratic-Form Parameterizations of Second-Order Cone Functions

Ray asymptotics, slant-asymptote formulas, complete parameter-uniqueness theorems for the
quadratic-form representation `socfQuad c d δ M xStar`, characterization of unique
parameterization via positive definiteness of `M`, and the two-dimensional rank-deficient
non-uniqueness example from Shafiu Jibrin and James W. Swift, *On Second-Order Cone Functions*
(`arXiv:2308.01360`).

## Main declarations

- **Kernel invariance and ray asymptotics**:
  `socfQuad_eq_of_toEuclideanLin_eq`, `socfQuad_ray_of_inner_eq_zero`,
  `socfQuad_ray_diff_of_inner_eq_zero`, `socfQuad_ray_sum_of_inner_eq_zero`,
  `isBigO_socfQuad_ray_sub_slant`, `tendsto_socfQuad_ray_sub_slant`, `isBigO_socfQuad_ray_diff`,
  `tendsto_socfQuad_ray_diff_sub`, `not_isBigO_socfQuad_ray_diff_unrooted`,
  `isBigO_socfQuad_ray_sum`, `tendsto_socfQuad_ray_sum_add`, `tendsto_socfQuad_ray_diff_div`,
  `tendsto_socfQuad_ray_sum_div`.
- **Uniqueness of quadratic-form parameters**:
  `uniqueParams_zero_of_eq`, `socfQuad_zero_eq_iff`, `uniqueParams_ne_zero_of_eq`,
  `uniqueParams_of_eq`, `socfQuad_eq_socfQuad_iff`, `uniqueParams_iff_posDef`.
- **Two-dimensional non-uniqueness benchmark**:
  `ex11Mat`, `ex11Mat_def`, `ex11Mat_toEuclideanLin_apply`, `posSemidef_ex11Mat`,
  `ex11_not_posDef`, `ker_ex11Mat_toEuclideanLin`, `ex11_socfQuad_apply`, `ex11_socfQuad_eq`,
  `ex11_nonunique_witness`.

## Source correspondence

Coverage of `socf.tex` (`arXiv:2308.01360`):
- Ray slant asymptotes in the proof of Theorem 10 (Eqs. `\label{slant}`, `\label{fvtDif}`,
  `\label{fvtSum}`, lines 632–678): `socfQuad_ray_of_inner_eq_zero`,
  `socfQuad_ray_diff_of_inner_eq_zero`, `socfQuad_ray_sum_of_inner_eq_zero`,
  `isBigO_socfQuad_ray_sub_slant`, `tendsto_socfQuad_ray_sub_slant`, `isBigO_socfQuad_ray_diff`,
  `tendsto_socfQuad_ray_diff_sub`, `isBigO_socfQuad_ray_sum`, `tendsto_socfQuad_ray_sum_add`,
  `tendsto_socfQuad_ray_diff_div`, `tendsto_socfQuad_ray_sum_div`.
- Theorem 10 (`\label{uniqueParams}`, lines 604–699): `socfQuad_eq_of_toEuclideanLin_eq`,
  `uniqueParams_zero_of_eq`, `socfQuad_zero_eq_iff`, `uniqueParams_ne_zero_of_eq`,
  `uniqueParams_of_eq`, `socfQuad_eq_socfQuad_iff`, `uniqueParams_iff_posDef`.
- Example 11 (lines 763–777): `ex11Mat`, `posSemidef_ex11Mat`, `ex11_not_posDef`,
  `ker_ex11Mat_toEuclideanLin`, `ex11_socfQuad_apply`, `ex11_socfQuad_eq`,
  `ex11_nonunique_witness`.
-/

@[expose] public section

open scoped Asymptotics InnerProductSpace Matrix Topology

namespace Papers.arxiv_2308_01360

/-! ### Positive-semidefinite quadratic forms and kernel invariance -/

section QuadraticHelpers

private lemma inner_toEuclideanLin_eq_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (u v : EuclideanSpace ℝ ι) :
    ⟪u, M.toEuclideanLin v⟫_ℝ = star u.ofLp ⬝ᵥ (M *ᵥ v.ofLp) := by
  simp [PiLp.inner_apply, Matrix.toLpLin_apply, dotProduct, mul_comm]

private lemma inner_toEuclideanLin_comm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (u v : EuclideanSpace ℝ ι) :
    ⟪u, M.toEuclideanLin v⟫_ℝ = ⟪v, M.toEuclideanLin u⟫_ℝ := by
  have hadj : (M.toEuclideanLin).adjoint = M.toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hM.eq]
  calc ⟪u, M.toEuclideanLin v⟫_ℝ
      = ⟪(M.toEuclideanLin).adjoint u, v⟫_ℝ := (LinearMap.adjoint_inner_left _ _ _).symm
    _ = ⟪M.toEuclideanLin u, v⟫_ℝ := by rw [hadj]
    _ = ⟪v, M.toEuclideanLin u⟫_ℝ := real_inner_comm _ _

private lemma inner_toEuclideanLin_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (v : EuclideanSpace ℝ ι) :
    0 ≤ ⟪v, M.toEuclideanLin v⟫_ℝ := by
  rw [inner_toEuclideanLin_eq_dotProduct]
  exact hM.dotProduct_mulVec_nonneg v.ofLp

private lemma inner_toEuclideanLin_eq_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (v : EuclideanSpace ℝ ι) :
    ⟪v, M.toEuclideanLin v⟫_ℝ = 0 ↔ M.toEuclideanLin v = 0 := by
  rw [inner_toEuclideanLin_eq_dotProduct, hM.dotProduct_mulVec_zero_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ congrArg WithLp.ofLp h⟩
  ext i
  exact congrFun h i

private lemma eq_of_forall_inner_toEuclideanLin_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M M' : Matrix ι ι ℝ} (hM : M.IsHermitian) (hM' : M'.IsHermitian)
    (h : ∀ v, ⟪v, M'.toEuclideanLin v⟫_ℝ = ⟪v, M.toEuclideanLin v⟫_ℝ) :
    M' = M := by
  have hpolar : ∀ (N : Matrix ι ι ℝ), N.IsHermitian → ∀ u v : EuclideanSpace ℝ ι,
      ⟪u + v, N.toEuclideanLin (u + v)⟫_ℝ - ⟪u - v, N.toEuclideanLin (u - v)⟫_ℝ =
        4 * ⟪u, N.toEuclideanLin v⟫_ℝ := by
    intro N hN u v
    simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      inner_toEuclideanLin_comm hN v u]
    ring
  have hbilin : ∀ u v : EuclideanSpace ℝ ι,
      ⟪u, M'.toEuclideanLin v⟫_ℝ = ⟪u, M.toEuclideanLin v⟫_ℝ := by
    intro u v
    have h4 : 4 * ⟪u, M'.toEuclideanLin v⟫_ℝ = 4 * ⟪u, M.toEuclideanLin v⟫_ℝ := by
      rw [← hpolar M' hM' u v, ← hpolar M hM u v, h (u + v), h (u - v)]
    linarith
  have hlin : M'.toEuclideanLin = M.toEuclideanLin := by
    ext v : 1
    refine sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp ?_)
    rw [inner_sub_right, hbilin _ v, sub_self]
  exact Matrix.toEuclideanLin.injective hlin

private lemma posDef_iff_posSemidef_and_injective_toEuclideanLin {ι : Type*} [Fintype ι]
    [DecidableEq ι] {M : Matrix ι ι ℝ} :
    M.PosDef ↔ M.PosSemidef ∧ Function.Injective M.toEuclideanLin := by
  rw [Matrix.posDef_iff_posSemidef_and_mulVec_injective]
  refine and_congr_right' ⟨fun h u v huv ↦ ?_, fun h u v huv ↦ ?_⟩
  · ext i
    exact congrFun (h (congrArg WithLp.ofLp huv)) i
  · have hlp : M.toEuclideanLin (WithLp.toLp 2 u) = M.toEuclideanLin (WithLp.toLp 2 v) := by
      simp only [Matrix.toLpLin_apply, huv]
    exact congrArg WithLp.ofLp (h hlp)

private lemma inner_sub_toEuclideanLin_eq_of_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) {xStar xStar' : EuclideanSpace ℝ ι}
    (h : M.toEuclideanLin xStar' = M.toEuclideanLin xStar) (x : EuclideanSpace ℝ ι) :
    ⟪x - xStar', M.toEuclideanLin (x - xStar')⟫_ℝ =
      ⟪x - xStar, M.toEuclideanLin (x - xStar)⟫_ℝ := by
  have hMx : M.toEuclideanLin (x - xStar') = M.toEuclideanLin (x - xStar) := by
    rw [map_sub, map_sub, h]
  have hdiff : x - xStar' = (x - xStar) - (xStar' - xStar) := by abel
  have horth : ⟪xStar' - xStar, M.toEuclideanLin (x - xStar)⟫_ℝ = 0 := by
    rw [inner_toEuclideanLin_comm hM, map_sub, h, sub_self, inner_zero_right]
  rw [hMx, hdiff, inner_sub_left, horth, sub_zero]

private lemma inner_ray_sub_toEuclideanLin {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (v xStar : EuclideanSpace ℝ ι) (t : ℝ) :
    ⟪t • v - xStar, M.toEuclideanLin (t • v - xStar)⟫_ℝ =
      ⟪v, M.toEuclideanLin v⟫_ℝ * t ^ 2 - 2 * ⟪v, M.toEuclideanLin xStar⟫_ℝ * t +
        ⟪xStar, M.toEuclideanLin xStar⟫_ℝ := by
  simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, inner_toEuclideanLin_comm hM xStar v]
  ring

/-- Shifting `xStar` to `xStar'` with `M.toEuclideanLin xStar' = M.toEuclideanLin xStar` for a
symmetric matrix `M` leaves `socfQuad c d δ M xStar` unchanged. -/
theorem socfQuad_eq_of_toEuclideanLin_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : EuclideanSpace ℝ ι) (d δ : ℝ) {M : Matrix ι ι ℝ} (hM : M.IsHermitian)
    {xStar xStar' : EuclideanSpace ℝ ι} (h : M.toEuclideanLin xStar' = M.toEuclideanLin xStar) :
    socfQuad c d δ M xStar = socfQuad c d δ M xStar' := by
  ext x
  simp only [socfQuad_apply, inner_sub_toEuclideanLin_eq_of_eq hM h x]

end QuadraticHelpers

/-! ### Ray asymptotics and slant asymptotes of `socfQuad` -/

section RayAsymptotics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Along any ray `t • v` in the quadratic null cone `⟪v, M.toEuclideanLin v⟫_ℝ = 0` of a
positive-semidefinite matrix `M`, `socfQuad c d δ M xStar (t • v)` is the exact affine function
`⟪c, v⟫_ℝ * t + d - √(δ ^ 2 + ⟪xStar, M.toEuclideanLin xStar⟫_ℝ)`. -/
theorem socfQuad_ray_of_inner_eq_zero (c : EuclideanSpace ℝ ι) (d δ : ℝ)
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (xStar : EuclideanSpace ℝ ι)
    {v : EuclideanSpace ℝ ι} (hv : ⟪v, M.toEuclideanLin v⟫_ℝ = 0) (t : ℝ) :
    socfQuad c d δ M xStar (t • v) =
      ⟪c, v⟫_ℝ * t + d - √(δ ^ 2 + ⟪xStar, M.toEuclideanLin xStar⟫_ℝ) := by
  have hMv : M.toEuclideanLin v = 0 := (inner_toEuclideanLin_eq_zero_iff hM v).mp hv
  have hcross : ⟪v, M.toEuclideanLin xStar⟫_ℝ = 0 := by
    rw [inner_toEuclideanLin_comm hM.isHermitian, hMv, inner_zero_right]
  rw [socfQuad_apply, real_inner_smul_right, inner_ray_sub_toEuclideanLin hM.isHermitian v xStar t,
    hv, hcross]
  ring_nf

/-- When `⟪v, M.toEuclideanLin v⟫_ℝ = 0` for positive-semidefinite `M`, the antisymmetric ray
combination `(f (t • v) - f ((-t) • v)) / 2` equals `⟪c, v⟫_ℝ * t` for every `t : ℝ`. -/
theorem socfQuad_ray_diff_of_inner_eq_zero (c : EuclideanSpace ℝ ι) (d δ : ℝ)
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (xStar : EuclideanSpace ℝ ι)
    {v : EuclideanSpace ℝ ι} (hv : ⟪v, M.toEuclideanLin v⟫_ℝ = 0) (t : ℝ) :
    (socfQuad c d δ M xStar (t • v) - socfQuad c d δ M xStar ((-t) • v)) / 2 =
      ⟪c, v⟫_ℝ * t := by
  rw [socfQuad_ray_of_inner_eq_zero c d δ hM xStar hv t,
    socfQuad_ray_of_inner_eq_zero c d δ hM xStar hv (-t)]
  ring

/-- When `⟪v, M.toEuclideanLin v⟫_ℝ = 0` for positive-semidefinite `M`, the symmetric ray
combination `(f (t • v) + f ((-t) • v)) / 2` is constantly
`d - √(δ ^ 2 + ⟪xStar, M.toEuclideanLin xStar⟫_ℝ)` for every `t : ℝ`. -/
theorem socfQuad_ray_sum_of_inner_eq_zero (c : EuclideanSpace ℝ ι) (d δ : ℝ)
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (xStar : EuclideanSpace ℝ ι)
    {v : EuclideanSpace ℝ ι} (hv : ⟪v, M.toEuclideanLin v⟫_ℝ = 0) (t : ℝ) :
    (socfQuad c d δ M xStar (t • v) + socfQuad c d δ M xStar ((-t) • v)) / 2 =
      d - √(δ ^ 2 + ⟪xStar, M.toEuclideanLin xStar⟫_ℝ) := by
  rw [socfQuad_ray_of_inner_eq_zero c d δ hM xStar hv t,
    socfQuad_ray_of_inner_eq_zero c d δ hM xStar hv (-t)]
  ring

/-- Slant-asymptote expansion of `socfQuad c d δ M xStar (t • v)` as `t → +∞` when `M` is positive
semidefinite and `⟪v, M.toEuclideanLin v⟫_ℝ ≠ 0`, with `O(1 / t)` remainder. -/
theorem isBigO_socfQuad_ray_sub_slant (c : EuclideanSpace ℝ ι) (d δ : ℝ)
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (xStar : EuclideanSpace ℝ ι)
    {v : EuclideanSpace ℝ ι} (hv : ⟪v, M.toEuclideanLin v⟫_ℝ ≠ 0) :
    (fun t : ℝ ↦ socfQuad c d δ M xStar (t • v) -
        ((⟪c, v⟫_ℝ - √⟪v, M.toEuclideanLin v⟫_ℝ) * t + d +
          ⟪v, M.toEuclideanLin xStar⟫_ℝ / √⟪v, M.toEuclideanLin v⟫_ℝ))
      =O[Filter.atTop] (fun t : ℝ ↦ 1 / t) := by
  set q : ℝ := ⟪v, M.toEuclideanLin v⟫_ℝ
  set s : ℝ := √q
  set a : ℝ := ⟪v, M.toEuclideanLin xStar⟫_ℝ
  set r : ℝ := δ ^ 2 + ⟪xStar, M.toEuclideanLin xStar⟫_ℝ
  have hq_pos : 0 < q := lt_of_le_of_ne (inner_toEuclideanLin_nonneg hM v) hv.symm
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hq_pos
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hs_sq : s ^ 2 = q := Real.sq_sqrt hq_pos.le
  refine Asymptotics.IsBigO.of_bound (2 * |a ^ 2 / q - r| / s) ?_
  filter_upwards [Filter.eventually_ge_atTop (max 1 (2 * |a| / q))] with t ht
  have ht1 : 1 ≤ t := le_trans (le_max_left _ _) ht
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have hta : 2 * |a| / q ≤ t := le_trans (le_max_right _ _) ht
  set Q : ℝ := δ ^ 2 + ⟪t • v - xStar, M.toEuclideanLin (t • v - xStar)⟫_ℝ
  set L : ℝ := s * t - a / s
  have hQ_nonneg : 0 ≤ Q := add_nonneg (sq_nonneg δ) (inner_toEuclideanLin_nonneg hM _)
  have hQ_eq : Q = q * t ^ 2 - 2 * a * t + r := by
    dsimp only [Q, q, a, r]
    rw [inner_ray_sub_toEuclideanLin hM.isHermitian v xStar t]
    ring
  have hrem : socfQuad c d δ M xStar (t • v) - ((⟪c, v⟫_ℝ - s) * t + d + a / s) = L - √Q := by
    simp only [socfQuad_apply, real_inner_smul_right, Q, L]
    ring
  have hL_lower : (s / 2) * t ≤ L := by
    have hmul : 2 * |a| ≤ t * q := (div_le_iff₀ hq_pos).mp hta
    have hmul' : 2 * (|a| / s) ≤ s * t := by
      have h1 : s * (2 * (|a| / s)) = 2 * |a| := by field_simp
      have h2 : s * (s * t) = t * q := by rw [← hs_sq]; ring
      nlinarith
    have ha_le : a / s ≤ |a| / s := div_le_div_of_nonneg_right (le_abs_self a) hs_pos.le
    dsimp only [L]
    linarith
  have hden_lower : (s / 2) * t ≤ L + √Q :=
    le_trans hL_lower (le_add_of_nonneg_right (Real.sqrt_nonneg Q))
  have hst_pos : 0 < (s / 2) * t := mul_pos (half_pos hs_pos) ht_pos
  have hden_pos : 0 < L + √Q := lt_of_lt_of_le hst_pos hden_lower
  have hdiff_sq : (L - √Q) * (L + √Q) = a ^ 2 / q - r := by
    have hsqQ : √Q ^ 2 = Q := Real.sq_sqrt hQ_nonneg
    have hL2 : L ^ 2 = q * t ^ 2 - 2 * a * t + a ^ 2 / q := by
      dsimp only [L]
      rw [← hs_sq]
      field_simp
      ring
    calc (L - √Q) * (L + √Q)
        = L ^ 2 - √Q ^ 2 := by ring
      _ = (q * t ^ 2 - 2 * a * t + a ^ 2 / q) - (q * t ^ 2 - 2 * a * t + r) := by
          rw [hL2, hsqQ, hQ_eq]
      _ = a ^ 2 / q - r := by ring
  have hquot : L - √Q = (a ^ 2 / q - r) / (L + √Q) :=
    (eq_div_iff hden_pos.ne').mpr hdiff_sq
  rw [hrem, hquot, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos hden_pos,
    abs_of_pos (one_div_pos.mpr ht_pos)]
  calc |a ^ 2 / q - r| / (L + √Q)
      ≤ |a ^ 2 / q - r| / ((s / 2) * t) :=
        div_le_div_of_nonneg_left (abs_nonneg _) hst_pos hden_lower
    _ = (2 * |a ^ 2 / q - r| / s) * (1 / t) := by field_simp

private lemma tendsto_zero_of_isBigO_one_div {g : ℝ → ℝ}
    (hg : g =O[Filter.atTop] (fun t : ℝ ↦ 1 / t)) :
    Filter.Tendsto g Filter.atTop (𝓝 0) :=
  hg.trans_tendsto (tendsto_const_nhds.div_atTop Filter.tendsto_id)

/-- As `t → +∞`, `socfQuad c d δ M xStar (t • v)` approaches its slant asymptote
`(⟪c, v⟫_ℝ - √⟪v, M.toEuclideanLin v⟫_ℝ) * t + (d + ⟪v, M.toEuclideanLin xStar⟫_ℝ / √⟪v, M v⟫_ℝ)`
whenever `M` is positive semidefinite and `⟪v, M.toEuclideanLin v⟫_ℝ ≠ 0`. -/
theorem tendsto_socfQuad_ray_sub_slant (c : EuclideanSpace ℝ ι) (d δ : ℝ)
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (xStar : EuclideanSpace ℝ ι)
    {v : EuclideanSpace ℝ ι} (hv : ⟪v, M.toEuclideanLin v⟫_ℝ ≠ 0) :
    Filter.Tendsto
      (fun t : ℝ ↦ socfQuad c d δ M xStar (t • v) -
        ((⟪c, v⟫_ℝ - √⟪v, M.toEuclideanLin v⟫_ℝ) * t +
          (d + ⟪v, M.toEuclideanLin xStar⟫_ℝ / √⟪v, M.toEuclideanLin v⟫_ℝ)))
      Filter.atTop (𝓝 0) := by
  have heq : (fun t : ℝ ↦ socfQuad c d δ M xStar (t • v) -
        ((⟪c, v⟫_ℝ - √⟪v, M.toEuclideanLin v⟫_ℝ) * t +
          (d + ⟪v, M.toEuclideanLin xStar⟫_ℝ / √⟪v, M.toEuclideanLin v⟫_ℝ))) =
      (fun t : ℝ ↦ socfQuad c d δ M xStar (t • v) -
        ((⟪c, v⟫_ℝ - √⟪v, M.toEuclideanLin v⟫_ℝ) * t + d +
          ⟪v, M.toEuclideanLin xStar⟫_ℝ / √⟪v, M.toEuclideanLin v⟫_ℝ)) := by
    ext t; ring
  rw [heq]
  exact tendsto_zero_of_isBigO_one_div (isBigO_socfQuad_ray_sub_slant c d δ hM xStar hv)

private lemma isBigO_socfQuad_neg_ray_sub_slant (c : EuclideanSpace ℝ ι) (d δ : ℝ)
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (xStar : EuclideanSpace ℝ ι)
    {v : EuclideanSpace ℝ ι} (hv : ⟪v, M.toEuclideanLin v⟫_ℝ ≠ 0) :
    (fun t : ℝ ↦ socfQuad c d δ M xStar ((-t) • v) -
        ((-⟪c, v⟫_ℝ - √⟪v, M.toEuclideanLin v⟫_ℝ) * t + d -
          ⟪v, M.toEuclideanLin xStar⟫_ℝ / √⟪v, M.toEuclideanLin v⟫_ℝ))
      =O[Filter.atTop] (fun t : ℝ ↦ 1 / t) := by
  have hnv : ⟪-v, M.toEuclideanLin (-v)⟫_ℝ = ⟪v, M.toEuclideanLin v⟫_ℝ := by
    rw [map_neg, inner_neg_left, inner_neg_right, neg_neg]
  have hv' : ⟪-v, M.toEuclideanLin (-v)⟫_ℝ ≠ 0 := hnv ▸ hv
  have hbig := isBigO_socfQuad_ray_sub_slant c d δ hM xStar hv'
  refine hbig.congr' (Filter.Eventually.of_forall fun t ↦ ?_) Filter.EventuallyEq.rfl
  dsimp only
  have hsmul : t • (-v) = (-t) • v := by rw [smul_neg, neg_smul]
  rw [hsmul, hnv, inner_neg_right, inner_neg_left]
  ring

/-- Asymptotic expansion of `(f (t • v) - f ((-t) • v)) / 2` as `t → +∞` with `O(1 / t)` remainder
when `M` is positive semidefinite and `⟪v, M.toEuclideanLin v⟫_ℝ ≠ 0`, with constant term
`⟪v, M.toEuclideanLin xStar⟫_ℝ / √⟪v, M.toEuclideanLin v⟫_ℝ`. -/
theorem isBigO_socfQuad_ray_diff (c : EuclideanSpace ℝ ι) (d δ : ℝ)
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (xStar : EuclideanSpace ℝ ι)
    {v : EuclideanSpace ℝ ι} (hv : ⟪v, M.toEuclideanLin v⟫_ℝ ≠ 0) :
    (fun t : ℝ ↦ (socfQuad c d δ M xStar (t • v) - socfQuad c d δ M xStar ((-t) • v)) / 2 -
        (⟪c, v⟫_ℝ * t + ⟪v, M.toEuclideanLin xStar⟫_ℝ / √⟪v, M.toEuclideanLin v⟫_ℝ))
      =O[Filter.atTop] (fun t : ℝ ↦ 1 / t) := by
  have hpos := isBigO_socfQuad_ray_sub_slant c d δ hM xStar hv
  have hneg := isBigO_socfQuad_neg_ray_sub_slant c d δ hM xStar hv
  refine ((hpos.sub hneg).const_mul_left (1 / 2 : ℝ)).congr'
    (Filter.Eventually.of_forall fun t ↦ ?_) Filter.EventuallyEq.rfl
  ring

/-- Limit of `(f (t • v) - f ((-t) • v)) / 2 - ⟪c, v⟫_ℝ * t` as `t → +∞` when `M` is positive
semidefinite and `⟪v, M.toEuclideanLin v⟫_ℝ ≠ 0`. -/
theorem tendsto_socfQuad_ray_diff_sub (c : EuclideanSpace ℝ ι) (d δ : ℝ)
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (xStar : EuclideanSpace ℝ ι)
    {v : EuclideanSpace ℝ ι} (hv : ⟪v, M.toEuclideanLin v⟫_ℝ ≠ 0) :
    Filter.Tendsto
      (fun t : ℝ ↦ (socfQuad c d δ M xStar (t • v) - socfQuad c d δ M xStar ((-t) • v)) / 2 -
        ⟪c, v⟫_ℝ * t)
      Filter.atTop (𝓝 (⟪v, M.toEuclideanLin xStar⟫_ℝ / √⟪v, M.toEuclideanLin v⟫_ℝ)) := by
  have h0 := tendsto_zero_of_isBigO_one_div (isBigO_socfQuad_ray_diff c d δ hM xStar hv)
  have hadd := h0.add_const (⟪v, M.toEuclideanLin xStar⟫_ℝ / √⟪v, M.toEuclideanLin v⟫_ℝ)
  rw [zero_add] at hadd
  refine hadd.congr fun t ↦ ?_
  ring

/-- Counterexample showing that replacing `/ √⟪v, M.toEuclideanLin v⟫_ℝ` by
`/ ⟪v, M.toEuclideanLin v⟫_ℝ` in the constant term of `(f (t • v) - f ((-t) • v)) / 2` fails to
produce an `O(1 / t)` remainder on a strictly concave one-dimensional `socfQuad` (`M = [[4]]`,
`δ = 1`, `xStar = [1]`, `v = [1]`). -/
theorem not_isBigO_socfQuad_ray_diff_unrooted :
    let M : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![4]]
    let xStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let v : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    M.PosDef ∧ StrictConcaveOn ℝ Set.univ (socfQuad 0 0 1 M xStar) ∧
      ⟪v, M.toEuclideanLin v⟫_ℝ ≠ 0 ∧
      ¬ ((fun t : ℝ ↦
          (socfQuad 0 0 1 M xStar (t • v) - socfQuad 0 0 1 M xStar ((-t) • v)) / 2 -
            (⟪(0 : EuclideanSpace ℝ (Fin 1)), v⟫_ℝ * t +
              ⟪v, M.toEuclideanLin xStar⟫_ℝ / ⟪v, M.toEuclideanLin v⟫_ℝ))
        =O[Filter.atTop] (fun t : ℝ ↦ 1 / t)) := by
  intro M xStar v
  have hMv : ⟪v, M.toEuclideanLin v⟫_ℝ = 4 := by
    simp [M, v, PiLp.inner_apply, Matrix.toLpLin_apply]
  have hPD : M.PosDef := by
    have hdiag : M = Matrix.diagonal ![4] := by
      ext i j; fin_cases i; fin_cases j; rfl
    rw [hdiag, Matrix.posDef_diagonal_iff]
    intro i; fin_cases i; norm_num
  have hSC : StrictConcaveOn ℝ Set.univ (socfQuad 0 0 1 M xStar) :=
    (strictConcaveOn_socfQuad_iff_pos 0 0 zero_le_one hPD.posSemidef xStar).mpr ⟨hPD, zero_lt_one⟩
  have hv_ne : ⟪v, M.toEuclideanLin v⟫_ℝ ≠ 0 := by rw [hMv]; norm_num
  refine ⟨hPD, hSC, hv_ne, fun hbig ↦ ?_⟩
  have hlim0 := tendsto_zero_of_isBigO_one_div hbig
  have hlim2 := tendsto_socfQuad_ray_diff_sub 0 0 1 hPD.posSemidef xStar hv_ne
  have hval : ⟪v, M.toEuclideanLin xStar⟫_ℝ / √⟪v, M.toEuclideanLin v⟫_ℝ = 2 := by
    rw [hMv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  rw [hval] at hlim2
  have hlim1 : Filter.Tendsto
      (fun t : ℝ ↦
        (socfQuad 0 0 1 M xStar (t • v) - socfQuad 0 0 1 M xStar ((-t) • v)) / 2 -
          (⟪(0 : EuclideanSpace ℝ (Fin 1)), v⟫_ℝ * t +
            ⟪v, M.toEuclideanLin xStar⟫_ℝ / ⟪v, M.toEuclideanLin v⟫_ℝ))
      Filter.atTop (𝓝 1) := by
    have hsub := hlim2.sub_const (1 : ℝ)
    rw [show (2 : ℝ) - 1 = 1 by norm_num] at hsub
    refine hsub.congr fun t ↦ ?_
    rw [hMv, inner_zero_left]
    ring
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique hlim1 hlim0
  norm_num at h10

/-- Asymptotic expansion of `(f (t • v) + f ((-t) • v)) / 2` as `t → +∞` with `O(1 / t)` remainder
when `M` is positive semidefinite and `⟪v, M.toEuclideanLin v⟫_ℝ ≠ 0`. -/
theorem isBigO_socfQuad_ray_sum (c : EuclideanSpace ℝ ι) (d δ : ℝ)
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (xStar : EuclideanSpace ℝ ι)
    {v : EuclideanSpace ℝ ι} (hv : ⟪v, M.toEuclideanLin v⟫_ℝ ≠ 0) :
    (fun t : ℝ ↦ (socfQuad c d δ M xStar (t • v) + socfQuad c d δ M xStar ((-t) • v)) / 2 -
        (d - √⟪v, M.toEuclideanLin v⟫_ℝ * t))
      =O[Filter.atTop] (fun t : ℝ ↦ 1 / t) := by
  have hpos := isBigO_socfQuad_ray_sub_slant c d δ hM xStar hv
  have hneg := isBigO_socfQuad_neg_ray_sub_slant c d δ hM xStar hv
  refine ((hpos.add hneg).const_mul_left (1 / 2 : ℝ)).congr'
    (Filter.Eventually.of_forall fun t ↦ ?_) Filter.EventuallyEq.rfl
  ring

/-- As `t → +∞`, `(f (t • v) + f ((-t) • v)) / 2 + √⟪v, M.toEuclideanLin v⟫_ℝ * t` converges to
`d` whenever `M` is positive semidefinite and `⟪v, M.toEuclideanLin v⟫_ℝ ≠ 0`. -/
theorem tendsto_socfQuad_ray_sum_add (c : EuclideanSpace ℝ ι) (d δ : ℝ)
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (xStar : EuclideanSpace ℝ ι)
    {v : EuclideanSpace ℝ ι} (hv : ⟪v, M.toEuclideanLin v⟫_ℝ ≠ 0) :
    Filter.Tendsto
      (fun t : ℝ ↦ (socfQuad c d δ M xStar (t • v) + socfQuad c d δ M xStar ((-t) • v)) / 2 +
        √⟪v, M.toEuclideanLin v⟫_ℝ * t)
      Filter.atTop (𝓝 d) := by
  have h0 := tendsto_zero_of_isBigO_one_div (isBigO_socfQuad_ray_sum c d δ hM xStar hv)
  have hadd := h0.add_const d
  rw [zero_add] at hadd
  refine hadd.congr fun t ↦ ?_
  ring

/-- For any positive-semidefinite matrix `M` and any vector `v`, the asymptotic slope
`(f (t • v) - f ((-t) • v)) / (2 * t)` converges to `⟪c, v⟫_ℝ` as `t → +∞`. -/
theorem tendsto_socfQuad_ray_diff_div (c : EuclideanSpace ℝ ι) (d δ : ℝ)
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (xStar v : EuclideanSpace ℝ ι) :
    Filter.Tendsto
      (fun t : ℝ ↦
        (socfQuad c d δ M xStar (t • v) - socfQuad c d δ M xStar ((-t) • v)) / (2 * t))
      Filter.atTop (𝓝 ⟪c, v⟫_ℝ) := by
  by_cases hv : ⟪v, M.toEuclideanLin v⟫_ℝ = 0
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
    have ht_ne : t ≠ 0 := ht.ne'
    have hdiff := socfQuad_ray_diff_of_inner_eq_zero c d δ hM xStar hv t
    calc ⟪c, v⟫_ℝ
        = (⟪c, v⟫_ℝ * t) / t := by field_simp
      _ = ((socfQuad c d δ M xStar (t • v) - socfQuad c d δ M xStar ((-t) • v)) / 2) / t := by
          rw [hdiff]
      _ = (socfQuad c d δ M xStar (t • v) - socfQuad c d δ M xStar ((-t) • v)) / (2 * t) := by
          ring
  · have hrem := tendsto_socfQuad_ray_diff_sub c d δ hM xStar hv
    have hdiv : Filter.Tendsto
        (fun t : ℝ ↦ ((socfQuad c d δ M xStar (t • v) -
          socfQuad c d δ M xStar ((-t) • v)) / 2 - ⟪c, v⟫_ℝ * t) / t)
        Filter.atTop (𝓝 0) := hrem.div_atTop Filter.tendsto_id
    have hadd := hdiv.add_const ⟪c, v⟫_ℝ
    rw [zero_add] at hadd
    refine hadd.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
    have ht_ne : t ≠ 0 := ht.ne'
    field_simp
    ring

/-- For any positive-semidefinite matrix `M` and any vector `v`, the asymptotic slope
`(f (t • v) + f ((-t) • v)) / (2 * t)` converges to `-√⟪v, M.toEuclideanLin v⟫_ℝ` as `t → +∞`. -/
theorem tendsto_socfQuad_ray_sum_div (c : EuclideanSpace ℝ ι) (d δ : ℝ)
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (xStar v : EuclideanSpace ℝ ι) :
    Filter.Tendsto
      (fun t : ℝ ↦
        (socfQuad c d δ M xStar (t • v) + socfQuad c d δ M xStar ((-t) • v)) / (2 * t))
      Filter.atTop (𝓝 (-√⟪v, M.toEuclideanLin v⟫_ℝ)) := by
  by_cases hv : ⟪v, M.toEuclideanLin v⟫_ℝ = 0
  · rw [hv, Real.sqrt_zero, neg_zero]
    have hconst : Filter.Tendsto
        (fun t : ℝ ↦ (d - √(δ ^ 2 + ⟪xStar, M.toEuclideanLin xStar⟫_ℝ)) / t)
        Filter.atTop (𝓝 0) := tendsto_const_nhds.div_atTop Filter.tendsto_id
    refine hconst.congr fun t ↦ ?_
    have hsum := socfQuad_ray_sum_of_inner_eq_zero c d δ hM xStar hv t
    calc (d - √(δ ^ 2 + ⟪xStar, M.toEuclideanLin xStar⟫_ℝ)) / t
        = ((socfQuad c d δ M xStar (t • v) + socfQuad c d δ M xStar ((-t) • v)) / 2) / t := by
          rw [hsum]
      _ = (socfQuad c d δ M xStar (t • v) + socfQuad c d δ M xStar ((-t) • v)) / (2 * t) := by
          ring
  · have hrem := tendsto_socfQuad_ray_sum_add c d δ hM xStar hv
    have hdiv : Filter.Tendsto
        (fun t : ℝ ↦ ((socfQuad c d δ M xStar (t • v) +
          socfQuad c d δ M xStar ((-t) • v)) / 2 + √⟪v, M.toEuclideanLin v⟫_ℝ * t) / t)
        Filter.atTop (𝓝 0) := hrem.div_atTop Filter.tendsto_id
    have hsub := hdiv.sub_const (√⟪v, M.toEuclideanLin v⟫_ℝ)
    rw [zero_sub] at hsub
    refine hsub.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
    have ht_ne : t ≠ 0 := ht.ne'
    field_simp
    ring

end RayAsymptotics

/-! ### Uniqueness of parameters in `socfQuad` -/

section ParameterUniqueness

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma eq_linear_and_matrix_of_socfQuad_eq
    {c c' : EuclideanSpace ℝ ι} {d d' δ δ' : ℝ} {M M' : Matrix ι ι ℝ}
    {xStar xStar' : EuclideanSpace ℝ ι} (hM : M.PosSemidef) (hM' : M'.PosSemidef)
    (heq : socfQuad c d δ M xStar = socfQuad c' d' δ' M' xStar') :
    c' = c ∧ M' = M := by
  have hc : c' = c := by
    have hinner : ∀ v : EuclideanSpace ℝ ι, ⟪c', v⟫_ℝ = ⟪c, v⟫_ℝ := by
      intro v
      have h1 := tendsto_socfQuad_ray_diff_div c d δ hM xStar v
      have h2 := tendsto_socfQuad_ray_diff_div c' d' δ' hM' xStar' v
      simp only [heq] at h1
      exact tendsto_nhds_unique h2 h1
    refine sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp ?_)
    rw [inner_sub_left, hinner (c' - c), sub_self]
  have hM_eq : M' = M := by
    refine eq_of_forall_inner_toEuclideanLin_eq hM.isHermitian hM'.isHermitian fun v ↦ ?_
    have h1 := tendsto_socfQuad_ray_sum_div c d δ hM xStar v
    have h2 := tendsto_socfQuad_ray_sum_div c' d' δ' hM' xStar' v
    simp only [heq] at h1
    have hneg := tendsto_nhds_unique h2 h1
    have hsqrt : √⟪v, M'.toEuclideanLin v⟫_ℝ = √⟪v, M.toEuclideanLin v⟫_ℝ := neg_inj.mp hneg
    have hsq := congrArg (· ^ 2) hsqrt
    rwa [Real.sq_sqrt (inner_toEuclideanLin_nonneg hM' v),
      Real.sq_sqrt (inner_toEuclideanLin_nonneg hM v)] at hsq
  exact ⟨hc, hM_eq⟩

/-- When `M = 0`, equality `socfQuad c d δ M xStar = socfQuad c' d' δ' M' xStar'` with
positive-semidefinite `M'` and `0 ≤ δ`, `0 ≤ δ'` forces `c' = c`, `M' = 0`, and
`d' - δ' = d - δ`. -/
theorem uniqueParams_zero_of_eq
    {c c' : EuclideanSpace ℝ ι} {d d' δ δ' : ℝ} {M M' : Matrix ι ι ℝ}
    {xStar xStar' : EuclideanSpace ℝ ι} (hM' : M'.PosSemidef)
    (hδ : 0 ≤ δ) (hδ' : 0 ≤ δ') (hM0 : M = 0)
    (heq : socfQuad c d δ M xStar = socfQuad c' d' δ' M' xStar') :
    c' = c ∧ M' = 0 ∧ d' - δ' = d - δ := by
  subst hM0
  obtain ⟨hc, hM'0⟩ := eq_linear_and_matrix_of_socfQuad_eq Matrix.PosSemidef.zero hM' heq
  subst c'
  subst M'
  refine ⟨rfl, rfl, ?_⟩
  have h0 := congrFun heq 0
  simp only [socfQuad_apply, inner_zero_right, zero_add, map_zero, LinearMap.zero_apply, add_zero,
    Real.sqrt_sq_eq_abs, abs_of_nonneg hδ, abs_of_nonneg hδ'] at h0
  exact h0.symm

/-- Necessary and sufficient conditions for `socfQuad c d δ 0 xStar = socfQuad c' d' δ' M' xStar'`
under `M'.PosSemidef`, `0 ≤ δ`, and `0 ≤ δ'`, confirming that `xStar'` is completely unconstrained
when `M = 0`. -/
theorem socfQuad_zero_eq_iff
    {c c' : EuclideanSpace ℝ ι} {d d' δ δ' : ℝ} {M' : Matrix ι ι ℝ}
    {xStar xStar' : EuclideanSpace ℝ ι} (hM' : M'.PosSemidef)
    (hδ : 0 ≤ δ) (hδ' : 0 ≤ δ') :
    socfQuad c d δ 0 xStar = socfQuad c' d' δ' M' xStar' ↔
      c' = c ∧ M' = 0 ∧ d' - δ' = d - δ := by
  refine ⟨uniqueParams_zero_of_eq hM' hδ hδ' rfl, ?_⟩
  rintro ⟨hc, hM'0, hdd⟩
  subst c'
  subst M'
  ext x
  simp only [socfQuad_apply, map_zero, LinearMap.zero_apply, inner_zero_right, add_zero,
    Real.sqrt_sq_eq_abs, abs_of_nonneg hδ, abs_of_nonneg hδ']
  linarith

/-- When `M ≠ 0` is positive semidefinite, equality
`socfQuad c d δ M xStar = socfQuad c' d' δ' M' xStar'` with positive-semidefinite `M'` and
`0 ≤ δ`, `0 ≤ δ'` forces `c' = c`, `d' = d`, `δ' = δ`, `M' = M`, and
`M.toEuclideanLin xStar' = M.toEuclideanLin xStar`. -/
theorem uniqueParams_ne_zero_of_eq
    {c c' : EuclideanSpace ℝ ι} {d d' δ δ' : ℝ} {M M' : Matrix ι ι ℝ}
    {xStar xStar' : EuclideanSpace ℝ ι} (hM : M.PosSemidef) (hM' : M'.PosSemidef)
    (hδ : 0 ≤ δ) (hδ' : 0 ≤ δ') (hMne : M ≠ 0)
    (heq : socfQuad c d δ M xStar = socfQuad c' d' δ' M' xStar') :
    c' = c ∧ d' = d ∧ δ' = δ ∧ M' = M ∧ M.toEuclideanLin xStar' = M.toEuclideanLin xStar := by
  obtain ⟨hc, hMeq⟩ := eq_linear_and_matrix_of_socfQuad_eq hM hM' heq
  subst c'
  subst M'
  have hv_ex : ∃ v : EuclideanSpace ℝ ι, ⟪v, M.toEuclideanLin v⟫_ℝ ≠ 0 := by
    by_contra! hall
    refine hMne (eq_of_forall_inner_toEuclideanLin_eq Matrix.isHermitian_zero hM.isHermitian
      fun v ↦ ?_)
    rw [hall v, map_zero, LinearMap.zero_apply, inner_zero_right]
  obtain ⟨v, hv⟩ := hv_ex
  have hd : d' = d := by
    have h1 := tendsto_socfQuad_ray_sum_add c d δ hM xStar hv
    have h2 := tendsto_socfQuad_ray_sum_add c d' δ' hM xStar' hv
    simp only [heq] at h1
    exact tendsto_nhds_unique h2 h1
  subst d'
  have hquad : ∀ x : EuclideanSpace ℝ ι,
      δ ^ 2 + ⟪x - xStar, M.toEuclideanLin (x - xStar)⟫_ℝ =
        δ' ^ 2 + ⟪x - xStar', M.toEuclideanLin (x - xStar')⟫_ℝ := by
    intro x
    have hx := congrFun heq x
    simp only [socfQuad_apply] at hx
    have hsqrt : √(δ ^ 2 + ⟪x - xStar, M.toEuclideanLin (x - xStar)⟫_ℝ) =
        √(δ' ^ 2 + ⟪x - xStar', M.toEuclideanLin (x - xStar')⟫_ℝ) := by linarith
    have hsq := congrArg (· ^ 2) hsqrt
    rwa [Real.sq_sqrt (add_nonneg (sq_nonneg δ) (inner_toEuclideanLin_nonneg hM _)),
      Real.sq_sqrt (add_nonneg (sq_nonneg δ') (inner_toEuclideanLin_nonneg hM _))] at hsq
  have hMxStar : M.toEuclideanLin xStar' = M.toEuclideanLin xStar := by
    have h0 := hquad 0
    simp only [zero_sub, map_neg, inner_neg_left, inner_neg_right, neg_neg] at h0
    have hlin : ∀ x : EuclideanSpace ℝ ι,
        ⟪x, M.toEuclideanLin xStar'⟫_ℝ = ⟪x, M.toEuclideanLin xStar⟫_ℝ := by
      intro x
      have hx := hquad x
      have hexp1 := inner_ray_sub_toEuclideanLin hM.isHermitian x xStar 1
      have hexp2 := inner_ray_sub_toEuclideanLin hM.isHermitian x xStar' 1
      simp only [one_smul, one_pow, mul_one] at hexp1 hexp2
      linarith
    refine sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp ?_)
    rw [inner_sub_right, hlin _, sub_self]
  have hδ_eq : δ' = δ := by
    have hxStar := hquad xStar
    rw [sub_self, map_zero, inner_zero_right, add_zero,
      inner_sub_toEuclideanLin_eq_of_eq hM.isHermitian hMxStar xStar, sub_self, map_zero,
      inner_zero_right, add_zero] at hxStar
    exact (sq_eq_sq₀ hδ' hδ).mp hxStar.symm
  exact ⟨rfl, rfl, hδ_eq, rfl, hMxStar⟩

/-- Full parameter-determination theorem for `socfQuad`: if two positive-semidefinite quadratic
parameterizations with nonnegative `δ, δ'` define the same function, then `c' = c` and `M' = M`;
moreover `d' - δ' = d - δ` if `M = 0`, whereas `d' = d`, `δ' = δ`, and
`M.toEuclideanLin xStar' = M.toEuclideanLin xStar` if `M ≠ 0`. -/
theorem uniqueParams_of_eq
    {c c' : EuclideanSpace ℝ ι} {d d' δ δ' : ℝ} {M M' : Matrix ι ι ℝ}
    {xStar xStar' : EuclideanSpace ℝ ι} (hM : M.PosSemidef) (hM' : M'.PosSemidef)
    (hδ : 0 ≤ δ) (hδ' : 0 ≤ δ')
    (heq : socfQuad c d δ M xStar = socfQuad c' d' δ' M' xStar') :
    (M = 0 → c' = c ∧ M' = 0 ∧ d' - δ' = d - δ) ∧
      (M ≠ 0 →
        c' = c ∧ d' = d ∧ δ' = δ ∧ M' = M ∧ M.toEuclideanLin xStar' = M.toEuclideanLin xStar) :=
  ⟨fun hM0 ↦ uniqueParams_zero_of_eq hM' hδ hδ' hM0 heq,
    fun hMne ↦ uniqueParams_ne_zero_of_eq hM hM' hδ hδ' hMne heq⟩

/-- Complete equivalence characterizing equality of two positive-semidefinite `socfQuad`
parameterizations with nonnegative `δ` and `δ'`. -/
theorem socfQuad_eq_socfQuad_iff
    {c c' : EuclideanSpace ℝ ι} {d d' δ δ' : ℝ} {M M' : Matrix ι ι ℝ}
    {xStar xStar' : EuclideanSpace ℝ ι} (hM : M.PosSemidef) (hM' : M'.PosSemidef)
    (hδ : 0 ≤ δ) (hδ' : 0 ≤ δ') :
    socfQuad c d δ M xStar = socfQuad c' d' δ' M' xStar' ↔
      c' = c ∧ M' = M ∧
        ((M = 0 ∧ d' - δ' = d - δ) ∨
          (M ≠ 0 ∧ d' = d ∧ δ' = δ ∧ M.toEuclideanLin xStar' = M.toEuclideanLin xStar)) := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · by_cases hM0 : M = 0
    · obtain ⟨hc, hM'0, hdd⟩ := uniqueParams_zero_of_eq hM' hδ hδ' hM0 heq
      exact ⟨hc, hM'0.trans hM0.symm, Or.inl ⟨hM0, hdd⟩⟩
    · obtain ⟨hc, hd, hδeq, hMeq, hMx⟩ := uniqueParams_ne_zero_of_eq hM hM' hδ hδ' hM0 heq
      exact ⟨hc, hMeq, Or.inr ⟨hM0, hd, hδeq, hMx⟩⟩
  · rintro ⟨hc, hMeq, ⟨hM0, hdd⟩ | ⟨_, hd, hδeq, hMx⟩⟩
    · subst c'; subst M'; subst M
      exact (socfQuad_zero_eq_iff hM hδ hδ').mpr ⟨rfl, rfl, hdd⟩
    · subst c'; subst M'; subst d'; subst δ'
      exact socfQuad_eq_of_toEuclideanLin_eq c d δ hM.isHermitian hMx

/-- On a nonempty finite index type `ι`, a positive-semidefinite parameterization
`socfQuad c d δ M xStar` with `0 ≤ δ` uniquely determines all five parameters `(c, d, δ, M, xStar)`
among positive-semidefinite matrices `M'` and nonnegative scalars `δ'` if and only if `M` is
positive definite. -/
theorem uniqueParams_iff_posDef [Nonempty ι]
    {c : EuclideanSpace ℝ ι} {d δ : ℝ} {M : Matrix ι ι ℝ} {xStar : EuclideanSpace ℝ ι}
    (hM : M.PosSemidef) (hδ : 0 ≤ δ) :
    (∀ (c' : EuclideanSpace ℝ ι) (d' δ' : ℝ) (M' : Matrix ι ι ℝ) (xStar' : EuclideanSpace ℝ ι),
        M'.PosSemidef → 0 ≤ δ' →
          socfQuad c d δ M xStar = socfQuad c' d' δ' M' xStar' →
          c' = c ∧ d' = d ∧ δ' = δ ∧ M' = M ∧ xStar' = xStar) ↔
      M.PosDef := by
  rw [posDef_iff_posSemidef_and_injective_toEuclideanLin]
  refine ⟨fun huniq ↦ ⟨hM, ?_⟩, fun ⟨_, hinj⟩ c' d' δ' M' xStar' hM' hδ' heq ↦ ?_⟩
  · intro u w huw
    by_contra! hne
    set v : EuclideanSpace ℝ ι := u - w
    have hv_ne : v ≠ 0 := sub_ne_zero.mpr hne
    have hMv : M.toEuclideanLin (xStar + v) = M.toEuclideanLin xStar := by
      rw [map_add, show M.toEuclideanLin v = 0 by rw [map_sub, huw, sub_self], add_zero]
    have hfeq := socfQuad_eq_of_toEuclideanLin_eq c d δ hM.isHermitian hMv
    have hx := (huniq c d δ M (xStar + v) hM hδ hfeq).2.2.2.2
    exact hv_ne (add_left_cancel (hx.trans (add_zero xStar).symm))
  · have hMne : M ≠ 0 := by
      rintro rfl
      let i₀ : ι := Classical.arbitrary ι
      have h0 : (0 : Matrix ι ι ℝ).toEuclideanLin (EuclideanSpace.single i₀ 1) =
          (0 : Matrix ι ι ℝ).toEuclideanLin 0 := by simp
      have hsingle := hinj h0
      simpa using congrArg (fun z : EuclideanSpace ℝ ι ↦ z i₀) hsingle
    obtain ⟨hc, hd, hδeq, hMeq, hMx⟩ := uniqueParams_ne_zero_of_eq hM hM' hδ hδ' hMne heq
    exact ⟨hc, hd, hδeq, hMeq, hinj hMx⟩

end ParameterUniqueness

/-! ### Rank-deficient two-dimensional non-uniqueness benchmark -/

section Example11

/-- Rank-one positive-semidefinite matrix `M = [[1, 0], [0, 0]]` on `ℝ²` illustrating
non-uniqueness of `xStar` along `ker M`. -/
def ex11Mat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]

/-- Definitional unfolding of `ex11Mat`. -/
theorem ex11Mat_def : ex11Mat = Matrix.of ![![1, 0], ![0, 0]] := rfl

/-- Action of `ex11Mat` on `EuclideanSpace ℝ (Fin 2)` projects onto the first coordinate. -/
theorem ex11Mat_toEuclideanLin_apply (x : EuclideanSpace ℝ (Fin 2)) :
    ex11Mat.toEuclideanLin x = WithLp.toLp 2 ![x 0, 0] := by
  ext i
  fin_cases i <;> simp [ex11Mat, Matrix.toLpLin_apply, dotProduct]

/-- `ex11Mat` is positive semidefinite. -/
theorem posSemidef_ex11Mat : ex11Mat.PosSemidef := by
  have hsymm : ex11Mat.IsHermitian := by
    refine Matrix.IsHermitian.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [ex11Mat]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsymm fun x ↦ ?_
  simp only [ex11Mat, star_trivial, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  nlinarith [sq_nonneg (x 0)]

/-- `ex11Mat` is not positive definite. -/
theorem ex11_not_posDef : ¬ ex11Mat.PosDef := by
  rw [posDef_iff_posSemidef_and_injective_toEuclideanLin]
  rintro ⟨_, hinj⟩
  have hker : ex11Mat.toEuclideanLin (WithLp.toLp 2 ![0, 1]) =
      ex11Mat.toEuclideanLin (WithLp.toLp 2 ![0, 0]) := by
    rw [ex11Mat_toEuclideanLin_apply, ex11Mat_toEuclideanLin_apply]
    simp
  have heq := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) (hinj hker)
  norm_num at heq

/-- The null space of `ex11Mat` on `EuclideanSpace ℝ (Fin 2)` is spanned by `(0, 1)`. -/
theorem ker_ex11Mat_toEuclideanLin :
    LinearMap.ker ex11Mat.toEuclideanLin = Submodule.span ℝ {WithLp.toLp 2 ![0, 1]} := by
  ext x
  rw [LinearMap.mem_ker, Submodule.mem_span_singleton, ex11Mat_toEuclideanLin_apply]
  refine ⟨fun hx ↦ ⟨x 1, ?_⟩, ?_⟩
  · have hx0 : x 0 = 0 := by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hx
    ext i
    fin_cases i <;> simp [hx0]
  · rintro ⟨a, rfl⟩
    ext i
    fin_cases i <;> simp

/-- Pointwise evaluation `socfQuad 0 0 2 ex11Mat (1, 0) (x₁, x₂) = -√(4 + (x₁ - 1) ^ 2)`. -/
@[grind =]
theorem ex11_socfQuad_apply (x : EuclideanSpace ℝ (Fin 2)) :
    socfQuad 0 0 2 ex11Mat (WithLp.toLp 2 ![1, 0]) x = -√(4 + (x 0 - 1) ^ 2) := by
  rw [socfQuad_apply, inner_zero_left, zero_add, zero_sub, neg_inj, ex11Mat_toEuclideanLin_apply]
  congr 1
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, PiLp.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Every center `(1, a)` with `a : ℝ` yields the exact same second-order cone function as
`(1, 0)` for `ex11Mat`. -/
theorem ex11_socfQuad_eq (a : ℝ) :
    socfQuad 0 0 2 ex11Mat (WithLp.toLp 2 ![1, 0]) =
      socfQuad 0 0 2 ex11Mat (WithLp.toLp 2 ![1, a]) := by
  refine socfQuad_eq_of_toEuclideanLin_eq 0 0 2 posSemidef_ex11Mat.isHermitian ?_
  rw [ex11Mat_toEuclideanLin_apply, ex11Mat_toEuclideanLin_apply]
  simp

/-- Explicit distinct center `xStar' ≠ (1, 0)` realizing the same second-order cone function as
`socfQuad 0 0 2 ex11Mat (1, 0)`. -/
theorem ex11_nonunique_witness :
    ∃ xStar' : EuclideanSpace ℝ (Fin 2),
      xStar' ≠ WithLp.toLp 2 ![1, 0] ∧
        socfQuad 0 0 2 ex11Mat (WithLp.toLp 2 ![1, 0]) = socfQuad 0 0 2 ex11Mat xStar' := by
  refine ⟨WithLp.toLp 2 ![1, 1], fun h ↦ ?_, ex11_socfQuad_eq 1⟩
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
  norm_num at h1

end Example11

end Papers.arxiv_2308_01360
