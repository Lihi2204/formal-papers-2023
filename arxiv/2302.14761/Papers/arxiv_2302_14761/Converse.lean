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

public import Papers.arxiv_2302_14761.Convergence

import Papers.arxiv_2302_14761.Boundary
import Papers.arxiv_2302_14761.NullCounterexamples
import Papers.arxiv_2302_14761.Winding
import Papers.arxiv_2302_14761.WindingConverse

/-!
# Theta-Series Convergence Converse and Sharpness Counterexamples

Necessity of `(I.3)` from termwise convergence of the `(n, 2)` indefinite theta series
(`\label{main theorem}`(2)), necessity of `(c_1, c_2) < 0` for Zwegers' `(n, 1)` indefinite theta
series (Remark 2.6), and explicit counterexamples showing that both `PairwiseNonParallel` and
`NoThreeConsecutiveNull` are necessary hypotheses for *On the convergence of certain indefinite
theta series* by Xiaoyu Zhang (`arXiv:2302.14761v1`, `main.tex`,
lines 203–205, 581–687).

## Main declarations

- Lattice cone divergence & `(n, 2)` convergence converse (`\label{main theorem}`(2)):
  `indefThetaKernel_eq_zero_on_negCone_inter_regSet_of_summable`,
  `incidenceThree_of_summable_indefThetaTerm`,
  `incidenceThree_of_summable_norm_indefThetaTerm`,
  `summable_norm_indefThetaTerm_iff_incidenceThree`.
- Odd-`N` (`N = 3`) non-vanishing winding and unshifted theta divergence:
  `windingSum_ne_zero_of_odd_of_mem_regSet`,
  `windingSum_ne_zero_of_odd_of_mem_negCone`,
  `not_summable_unshifted_theta_of_odd`.
- Zwegers `(n, 1)` convergence converse (Remark 2.6):
  `bilin_lt_zero_of_summable_zwegersThetaTerm`,
  `bilin_lt_zero_of_summable_norm_zwegersThetaTerm`,
  `summable_norm_zwegersThetaTerm_iff_bilin_lt_zero`.
- Sharpness counterexamples omitting `PairwiseNonParallel` or `NoThreeConsecutiveNull`:
  `lorentzParallelTuple`, `exists_strict_neg_injective_not_incidenceThree_of_summable`,
  `hyperbolicThreeNullTuple`, `exists_pairwiseNonParallel_three_null_not_incidenceThree`.

## Source correspondence

- `main.tex` §1: `\label{main theorem}`(2) (lines 203–205:
  `incidenceThree_of_summable_norm_indefThetaTerm`, `incidenceThree_of_summable_indefThetaTerm`,
  `summable_norm_indefThetaTerm_iff_incidenceThree`), odd-`N` / `N = 3` non-vanishing winding and
  divergence without the `- \mathbf{w}(v; \mathcal{C})` subtraction (line 224:
  `windingSum_ne_zero_of_odd_of_mem_regSet`, `windingSum_ne_zero_of_odd_of_mem_negCone`,
  `not_summable_unshifted_theta_of_odd`).
- `main.tex` §2: proof of `\label{main theorem}`(2) (lines 679–681:
  `indefThetaKernel_eq_zero_on_negCone_inter_regSet_of_summable`,
  `incidenceThree_of_summable_norm_indefThetaTerm`), Remark 2.6 (lines 685–687:
  `bilin_lt_zero_of_summable_zwegersThetaTerm`, `summable_norm_zwegersThetaTerm_iff_bilin_lt_zero`).

## Formalization Notes

- **Omission of `PairwiseNonParallel` in Proposition 2.5 and `\label{main theorem}`(2) (lines 204,
  583, 586–601)**: `exists_strict_neg_injective_not_incidenceThree_of_summable` exhibits 4 pairwise
  distinct strictly negative vectors in `(2\mathbb{Z})^3` (signature `(1, 2)`) satisfying `(I.1)`,
  `(I.2)`, and `NoThreeConsecutiveNull` with identically zero `\mathbf{w}` and summable
  `\theta_\mu(\tau)` that violate `(I.3)`.
- **Omission of `NoThreeConsecutiveNull` in Proposition 2.5 statement (line 583 vs. proof line
  671)**: `exists_pairwiseNonParallel_three_null_not_incidenceThree` exhibits 3 pairwise
  non-parallel isotropic vectors in `\mathbb{Z}^4` (signature `(2, 2)`) satisfying `(I.1)` and
  `(I.2)` with constant `\mathbf{w} = -1` on `V_{<0}` that violate `(I.3)`.
-/

public section

namespace Papers.arxiv_2302_14761

open LinearMap (BilinForm)

/-! ### 1. Lattice cone divergence, `\label{main theorem}`(2), and Remark 2.6 -/

section OddWindingAlgebraic

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- For any odd polygon length `N` (such as `N = 3`) and any regular vector `v ∈ regSet B C`, the
winding sum `windingSum B C v` is non-zero. -/
theorem windingSum_ne_zero_of_odd_of_mem_regSet {B : BilinForm ℝ V} {N : ℕ} [NeZero N]
    (hodd : Odd N) {C : ZMod N → V} {v : V} (hv : v ∈ regSet B C) :
    windingSum B C v ≠ 0 := by
  intro h0
  obtain ⟨k, hk⟩ := hodd
  obtain ⟨m, hm⟩ := even_crossingCount_of_mem_regSet hv
  have hkR : (N : ℝ) = 2 * (k : ℝ) + 1 := by rw [hk]; push_cast; ring
  have hw := windingSum_eq_sub_two_mul_crossingCount hv
  rw [h0, hkR, hm] at hw
  push_cast at hw
  have hint : ((2 * (k : ℤ) + 1 : ℤ) : ℝ) = ((4 * (m : ℤ) : ℤ) : ℝ) := by
    push_cast; linarith
  have heq_int : 2 * (k : ℤ) + 1 = 4 * (m : ℤ) := Int.cast_injective hint
  omega

end OddWindingAlgebraic

section LatticeConvergenceConverse

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

private theorem exists_coset_norm_sub_lt (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    (μ : V) : ∃ R > 0, ∀ y : V, ∃ l : L, ‖(μ + (l : V)) - y‖ < R := by
  let b := (Module.finBasis ℤ L).ofZLatticeBasis ℝ L
  have hspan : Submodule.span ℤ (Set.range b) = L := (Module.finBasis ℤ L).ofZLatticeBasis_span ℝ L
  let R : ℝ := (∑ i, ‖b i‖) + 1
  have hR : 0 < R := by
    have : 0 ≤ ∑ i, ‖b i‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  refine ⟨R, hR, fun y ↦ ?_⟩
  let z := ZSpan.floor b (y - μ)
  have hz_mem : (z : V) ∈ L := hspan.le z.2
  refine ⟨⟨(z : V), hz_mem⟩, ?_⟩
  have heq : (μ + (z : V)) - y = -ZSpan.fract b (y - μ) := by
    rw [ZSpan.fract_apply]; abel
  rw [heq, norm_neg]
  linarith [ZSpan.norm_fract_le b (y - μ)]

private theorem not_summable_of_open_cone_in_negCone {B : BilinForm ℝ V} {Φ : V → ℝ} {U : Set V}
    (hU_open : IsOpen U) (hU_sub : U ⊆ negCone B)
    (hU_homog : ∀ {t : ℝ}, 0 < t → ∀ {x : V}, x ∈ U → t • x ∈ U)
    (hU_ne : U.Nonempty) {δ : ℝ} (hδ : 0 < δ) (hΦ_ge : ∀ x ∈ U, δ ≤ |Φ x|)
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (μ : V) (τ : UpperHalfPlane) :
    ¬ Summable fun l : L ↦
      (Φ (μ + (l : V)) : ℂ) * Complex.exp (Real.pi * Complex.I *
        (B (μ + (l : V)) (μ + (l : V)) : ℂ) * (τ : ℂ)) := by
  intro hf
  obtain ⟨w, hwU⟩ := hU_ne
  have hw_ne : w ≠ 0 := ne_zero_of_mem_negCone (hU_sub hwU)
  have hnw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hU_open w hwU
  obtain ⟨R, hR_pos, happrox⟩ := exists_coset_norm_sub_lt L μ
  let A : ℝ := max (R / r + 1) ((2 * R + 1) / ‖w‖ + 1)
  have hA_gt_Rr : R / r < A := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hA_gt_norm : (2 * R + 1) / ‖w‖ < A := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hA_pos : 0 < A := (div_pos hR_pos hr_pos).trans hA_gt_Rr
  have hRr_lt : R < A * r := (div_lt_iff₀ hr_pos).mp hA_gt_Rr
  have hAw_gt : 2 * R + 1 < A * ‖w‖ := (div_lt_iff₀ hnw_pos).mp hA_gt_norm
  let t : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) * A
  have ht_pos (k : ℕ) : 0 < t k := mul_pos (by positivity) hA_pos
  choose g hg_dist using fun k : ℕ ↦ happrox (t k • w)
  have hg_mem (k : ℕ) : μ + (g k : V) ∈ U := by
    have htk : 1 ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hAt : A ≤ t k := le_mul_of_one_le_left hA_pos.le htk
    have hR_lt : R < t k * r := hRr_lt.trans_le (mul_le_mul_of_nonneg_right hAt hr_pos.le)
    have hinv_ball : (t k)⁻¹ • (μ + (g k : V)) ∈ Metric.ball w r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hid : (t k)⁻¹ • (μ + (g k : V)) - w = (t k)⁻¹ • ((μ + (g k : V)) - t k • w) := by
        rw [smul_sub, inv_smul_smul₀ (ht_pos k).ne']
      rw [hid, norm_smul, Real.norm_of_nonneg (inv_pos.mpr (ht_pos k)).le, inv_mul_eq_div,
        div_lt_iff₀ (ht_pos k), mul_comm r (t k)]
      exact (hg_dist k).trans hR_lt
    have hsmul := hU_homog (ht_pos k) (hball hinv_ball)
    rwa [smul_inv_smul₀ (ht_pos k).ne'] at hsmul
  have hstrict : StrictMono fun k : ℕ ↦ ‖μ + (g k : V)‖ :=
    strictMono_nat_of_lt_succ fun k ↦ by
      have hup : ‖μ + (g k : V)‖ < t k * ‖w‖ + R := by
        have h1 := norm_le_norm_add_norm_sub' (μ + (g k : V)) (t k • w)
        rw [norm_smul, Real.norm_of_nonneg (ht_pos k).le] at h1
        linarith [hg_dist k]
      have hlow : t (k + 1) * ‖w‖ - R < ‖μ + (g (k + 1) : V)‖ := by
        have h2 := norm_le_norm_add_norm_sub' (t (k + 1) • w) (μ + (g (k + 1) : V))
        rw [norm_smul, Real.norm_of_nonneg (ht_pos (k + 1)).le, norm_sub_rev] at h2
        linarith [hg_dist (k + 1)]
      have hstep : t (k + 1) * ‖w‖ = t k * ‖w‖ + A * ‖w‖ := by
        dsimp only [t]; push_cast; ring
      linarith
  have hg_inj : Function.Injective g := fun k₁ k₂ h ↦
    hstrict.injective (by simp [h])
  have htend := (hf.comp_injective hg_inj).norm.tendsto_atTop_zero
  have hge (k : ℕ) : δ ≤ ‖(Φ (μ + (g k : V)) : ℂ) * Complex.exp (Real.pi * Complex.I *
      (B (μ + (g k : V)) (μ + (g k : V)) : ℂ) * (τ : ℂ))‖ := by
    have hneg : B (μ + (g k : V)) (μ + (g k : V)) < 0 := mem_negCone_iff.mp (hU_sub (hg_mem k))
    have hre : 0 ≤ ((Real.pi : ℂ) * Complex.I *
        (B (μ + (g k : V)) (μ + (g k : V)) : ℂ) * (τ : ℂ)).re := by
      have hval : ((Real.pi : ℂ) * Complex.I *
          (B (μ + (g k : V)) (μ + (g k : V)) : ℂ) * (τ : ℂ)).re =
          -Real.pi * τ.im * B (μ + (g k : V)) (μ + (g k : V)) := by
        simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, UpperHalfPlane.coe_im]; ring
      rw [hval]
      have hpi_im : 0 < Real.pi * τ.im := mul_pos Real.pi_pos τ.im_pos
      nlinarith
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    calc δ = δ * 1 := (mul_one δ).symm
      _ ≤ |Φ (μ + (g k : V))| * Real.exp _ :=
        mul_le_mul (hΦ_ge _ (hg_mem k)) (Real.one_le_exp hre) zero_le_one (abs_nonneg _)
  obtain ⟨k, hk⟩ := ((tendsto_order.mp htend).2 δ hδ).exists
  dsimp only [Function.comp_apply] at hk
  linarith [hge k]

/-- If the `(n, 2)` indefinite theta series `indefThetaTerm B C v (μ + l) τ` is summable over a full
`ℤ`-lattice `L` at some `τ : UpperHalfPlane`, then `indefThetaKernel B C v` vanishes identically on
`negCone B ∩ regSet B C`. -/
theorem indefThetaKernel_eq_zero_on_negCone_inter_regSet_of_summable {B : BilinForm ℝ V} {N : ℕ}
    [NeZero N] {C : ZMod N → V} {v : V} {L : Submodule ℤ V} [DiscreteTopology L] [IsZLattice ℝ L]
    {μ : V} {τ : UpperHalfPlane}
    (hsum : Summable fun l : L ↦ indefThetaTerm B C v (μ + (l : V)) τ)
    {x : V} (hx : x ∈ negCone B ∩ regSet B C) :
    indefThetaKernel B C v x = 0 := by
  by_contra hx_ne
  let U_reg : ZMod N → Set V := fun j ↦
    if 0 < B x (C j) then {y : V | 0 < B y (C j)} else {y : V | B y (C j) < 0}
  have hU_open_j (j : ZMod N) : IsOpen (U_reg j) := by
    have hcont : Continuous fun y : V ↦ (B.flip (C j)) y :=
      (B.flip (C j)).continuous_of_finiteDimensional
    dsimp only [U_reg]; split_ifs
    exacts [isOpen_Ioi.preimage hcont, isOpen_Iio.preimage hcont]
  have hxU_j (j : ZMod N) : x ∈ U_reg j := by
    dsimp only [U_reg]; split_ifs with hp
    exacts [hp, lt_of_le_of_ne (not_lt.mp hp) (mem_regSet_iff.mp hx.2 j)]
  let U : Set V := negCone B ∩ ⋂ j : ZMod N, U_reg j
  have hU_open : IsOpen U := (isOpen_negCone B).inter (isOpen_iInter_of_finite hU_open_j)
  have hxU : x ∈ U := ⟨hx.1, Set.mem_iInter.mpr hxU_j⟩
  have hU_homog : ∀ {t : ℝ}, 0 < t → ∀ {y : V}, y ∈ U → t • y ∈ U := fun {t} ht {y} hy ↦
    ⟨smul_mem_negCone ht.ne' hy.1, Set.mem_iInter.mpr fun j ↦ by
      have hyj := Set.mem_iInter.mp hy.2 j
      dsimp only [U_reg] at hyj ⊢
      split_ifs at hyj ⊢
      · change 0 < B (t • y) (C j)
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul]; exact mul_pos ht hyj
      · change B (t • y) (C j) < 0
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul]; exact mul_neg_of_pos_of_neg ht hyj⟩
  have hker_eq (y : V) (hy : y ∈ U) : indefThetaKernel B C v y = indefThetaKernel B C v x := by
    rw [indefThetaKernel_def, indefThetaKernel_def]
    congr 1
    rw [windingSum_def, windingSum_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsign (k : ZMod N) : Real.sign (B y (C k)) = Real.sign (B x (C k)) := by
      have hyk := Set.mem_iInter.mp hy.2 k
      dsimp only [U_reg] at hyk
      split_ifs at hyk with hp
      · rw [Real.sign_of_pos hyk, Real.sign_of_pos hp]
      · rw [Real.sign_of_neg hyk,
          Real.sign_of_neg (lt_of_le_of_ne (not_lt.mp hp) (mem_regSet_iff.mp hx.2 k))]
    rw [hsign j, hsign (j + 1)]
  exact not_summable_of_open_cone_in_negCone hU_open Set.inter_subset_left hU_homog ⟨x, hxU⟩
    (abs_pos.mpr hx_ne) (fun y hy ↦ (congrArg abs (hker_eq y hy)).ge) L μ τ
    (hsum.congr fun l ↦ indefThetaTerm_def B C v (μ + (l : V)) τ)

/-- For a symmetric non-degenerate bilinear form `B` with `sigNeg B.toQuadraticMap = 2`, a pairwise
non-parallel cyclic tuple `C : ZMod N → V` of nonzero vectors satisfying `IncidenceOne`,
`IncidenceTwo`, and `NoThreeConsecutiveNull`, and a full `ℤ`-lattice `L` in `V`, if
`indefThetaTerm B C v (μ + l) τ` is summable over `l : L` for some `v, μ : V` and
`τ : UpperHalfPlane`, then `C` satisfies `IncidenceThree B C`. -/
theorem incidenceThree_of_summable_indefThetaTerm {B : BilinForm ℝ V} (hBs : B.IsSymm)
    (hB : B.Nondegenerate) (hsigNeg : sigNeg B.toQuadraticMap = 2) {N : ℕ} [NeZero N]
    {C : ZMod N → V} (hC : ∀ i : ZMod N, C i ≠ 0) (hI1 : IncidenceOne B C)
    (hI2 : IncidenceTwo B C) (hno3 : NoThreeConsecutiveNull B C) (hpnp : PairwiseNonParallel C)
    {v : V} {L : Submodule ℤ V} [DiscreteTopology L] [IsZLattice ℝ L] {μ : V} {τ : UpperHalfPlane}
    (hsum : Summable fun l : L ↦ indefThetaTerm B C v (μ + (l : V)) τ) :
    IncidenceThree B C := by
  refine incidenceThree_of_windingSum_const_on_negCone_inter_regSet hBs hB hsigNeg hC hI1 hI2 hno3
    hpnp fun x y hx hy ↦ ?_
  have hx0 := indefThetaKernel_eq_zero_on_negCone_inter_regSet_of_summable hsum hx
  have hy0 := indefThetaKernel_eq_zero_on_negCone_inter_regSet_of_summable hsum hy
  rw [indefThetaKernel_def] at hx0 hy0
  linarith

/-- Under the hypotheses of `incidenceThree_of_summable_indefThetaTerm` with `v ∈ negCone B`, if
the norms `‖indefThetaTerm B C v (μ + l) τ‖` are summable over `l : L`, then `IncidenceThree B C`
holds and `indefThetaKernel B C v` vanishes identically on `negCone B`. -/
theorem incidenceThree_of_summable_norm_indefThetaTerm {B : BilinForm ℝ V} (hBs : B.IsSymm)
    (hB : B.Nondegenerate) (hsigNeg : sigNeg B.toQuadraticMap = 2) {N : ℕ} [NeZero N]
    {C : ZMod N → V} (hC : ∀ i : ZMod N, C i ≠ 0) (hI1 : IncidenceOne B C)
    (hI2 : IncidenceTwo B C) (hno3 : NoThreeConsecutiveNull B C) (hpnp : PairwiseNonParallel C)
    {v : V} (hv : v ∈ negCone B) {L : Submodule ℤ V} [DiscreteTopology L] [IsZLattice ℝ L]
    {μ : V} {τ : UpperHalfPlane}
    (hsum : Summable fun l : L ↦ ‖indefThetaTerm B C v (μ + (l : V)) τ‖) :
    IncidenceThree B C ∧ ∀ x ∈ negCone B, indefThetaKernel B C v x = 0 := by
  have hI3 := incidenceThree_of_summable_indefThetaTerm hBs hB hsigNeg hC hI1 hI2 hno3 hpnp
    hsum.of_norm
  exact ⟨hI3, fun x hx ↦ indefThetaKernel_eq_zero_of_mem_negCone hBs hB hsigNeg hC hI1 hI2 hI3 hv
    hx⟩

/-- Complete equivalence in the Funke–Kudla strict-negativity regime with pairwise non-parallel
vectors: for `∀ j, B (C j) (C j) < 0`, `IncidenceTwo B C`, `PairwiseNonParallel C`, `v ∈ negCone B`,
a full `ℤ`-lattice `L`, `μ : V`, and `τ : UpperHalfPlane`, norm-summability of
`indefThetaTerm B C v (μ + l) τ` over `l : L` is equivalent to `IncidenceThree B C`. -/
theorem summable_norm_indefThetaTerm_iff_incidenceThree {B : BilinForm ℝ V} (hBs : B.IsSymm)
    (hB : B.Nondegenerate) (hsigNeg : sigNeg B.toQuadraticMap = 2) {N : ℕ} [NeZero N]
    {C : ZMod N → V} (hC_neg : ∀ j : ZMod N, B (C j) (C j) < 0) (hI2 : IncidenceTwo B C)
    (hpnp : PairwiseNonParallel C) {v : V} (hv : v ∈ negCone B)
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (μ : V) (τ : UpperHalfPlane) :
    (Summable fun l : L ↦ ‖indefThetaTerm B C v (μ + (l : V)) τ‖) ↔ IncidenceThree B C := by
  have hC : ∀ j : ZMod N, C j ≠ 0 :=
    fun j ↦ ne_zero_of_mem_negCone (mem_negCone_iff.mpr (hC_neg j))
  have hI1 : IncidenceOne B C := incidenceOne_iff.mpr fun j ↦ (hC_neg j).le
  have hno3 : NoThreeConsecutiveNull B C :=
    (noThreeConsecutiveNull_def B C).mpr fun j ⟨_, h0, _⟩ ↦ (hC_neg j).ne h0
  exact ⟨fun hsum ↦ (incidenceThree_of_summable_norm_indefThetaTerm hBs hB hsigNeg hC hI1 hI2 hno3
      hpnp hv hsum).1,
    fun hI3 ↦ summable_norm_indefThetaTerm hBs hB hsigNeg hC_neg hI2 hI3 hv L μ τ⟩

/-- For any odd polygon length `N` (such as `N = 3`), symmetric non-degenerate `B` with
`sigNeg B.toQuadraticMap = 2`, and nonzero vectors `C : ZMod N → V` satisfying
`IncidenceOne`–`IncidenceThree`, `windingSum B C v` is non-zero at every `v ∈ negCone B`. -/
theorem windingSum_ne_zero_of_odd_of_mem_negCone {B : BilinForm ℝ V} (hBs : B.IsSymm)
    (hB : B.Nondegenerate) (hsigNeg : sigNeg B.toQuadraticMap = 2) {N : ℕ} [NeZero N]
    (hodd : Odd N) {C : ZMod N → V} (hC : ∀ i : ZMod N, C i ≠ 0)
    (hI1 : IncidenceOne B C) (hI2 : IncidenceTwo B C) (hI3 : IncidenceThree B C)
    {v : V} (hv : v ∈ negCone B) :
    windingSum B C v ≠ 0 := by
  obtain ⟨w, hw_neg, hw_reg⟩ :=
    (dense_regSet hB hC).inter_open_nonempty (negCone B) (isOpen_negCone B) ⟨v, hv⟩
  rw [windingSum_eq_of_mem_negCone hBs hB hsigNeg hC hI1 hI2 hI3 hv hw_neg]
  exact windingSum_ne_zero_of_odd_of_mem_regSet hodd hw_reg

/-- For any odd polygon length `N` (such as `N = 3`), non-degenerate `B` with non-empty negative
cone `negCone B`, and nonzero vectors `C : ZMod N → V`, omitting the negative-cone subtraction
`- windingSum B C v` causes the unshifted theta series
`∑_{l ∈ L} windingSum B C (μ + l) e^{π i B(μ + l, μ + l) τ}` to diverge over every full `ℤ`-lattice
`L` at every `τ : UpperHalfPlane`. -/
theorem not_summable_unshifted_theta_of_odd {B : BilinForm ℝ V} (hB : B.Nondegenerate) {N : ℕ}
    [NeZero N] (hodd : Odd N) {C : ZMod N → V} (hC : ∀ i : ZMod N, C i ≠ 0)
    (hneg_ne : (negCone B).Nonempty) (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    (μ : V) (τ : UpperHalfPlane) :
    ¬ Summable fun l : L ↦
      (windingSum B C (μ + (l : V)) : ℂ) * Complex.exp (Real.pi * Complex.I *
        (B (μ + (l : V)) (μ + (l : V)) : ℂ) * (τ : ℂ)) := by
  obtain ⟨x, hx_neg, hx_reg⟩ :=
    (dense_regSet hB hC).inter_open_nonempty (negCone B) (isOpen_negCone B) hneg_ne
  have hx_ne : windingSum B C x ≠ 0 := windingSum_ne_zero_of_odd_of_mem_regSet hodd hx_reg
  let U_reg : ZMod N → Set V := fun j ↦
    if 0 < B x (C j) then {y : V | 0 < B y (C j)} else {y : V | B y (C j) < 0}
  have hU_open_j (j : ZMod N) : IsOpen (U_reg j) := by
    have hcont : Continuous fun y : V ↦ (B.flip (C j)) y :=
      (B.flip (C j)).continuous_of_finiteDimensional
    dsimp only [U_reg]; split_ifs
    exacts [isOpen_Ioi.preimage hcont, isOpen_Iio.preimage hcont]
  have hxU_j (j : ZMod N) : x ∈ U_reg j := by
    dsimp only [U_reg]; split_ifs with hp
    exacts [hp, lt_of_le_of_ne (not_lt.mp hp) (mem_regSet_iff.mp hx_reg j)]
  let U : Set V := negCone B ∩ ⋂ j : ZMod N, U_reg j
  have hU_open : IsOpen U := (isOpen_negCone B).inter (isOpen_iInter_of_finite hU_open_j)
  have hxU : x ∈ U := ⟨hx_neg, Set.mem_iInter.mpr hxU_j⟩
  have hU_homog : ∀ {t : ℝ}, 0 < t → ∀ {y : V}, y ∈ U → t • y ∈ U := fun {t} ht {y} hy ↦
    ⟨smul_mem_negCone ht.ne' hy.1, Set.mem_iInter.mpr fun j ↦ by
      have hyj := Set.mem_iInter.mp hy.2 j
      dsimp only [U_reg] at hyj ⊢
      split_ifs at hyj ⊢
      · change 0 < B (t • y) (C j)
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul]; exact mul_pos ht hyj
      · change B (t • y) (C j) < 0
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul]; exact mul_neg_of_pos_of_neg ht hyj⟩
  have hw_eq (y : V) (hy : y ∈ U) : windingSum B C y = windingSum B C x := by
    rw [windingSum_def, windingSum_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsign (k : ZMod N) : Real.sign (B y (C k)) = Real.sign (B x (C k)) := by
      have hyk := Set.mem_iInter.mp hy.2 k
      dsimp only [U_reg] at hyk
      split_ifs at hyk with hp
      · rw [Real.sign_of_pos hyk, Real.sign_of_pos hp]
      · rw [Real.sign_of_neg hyk,
          Real.sign_of_neg (lt_of_le_of_ne (not_lt.mp hp) (mem_regSet_iff.mp hx_reg k))]
    rw [hsign j, hsign (j + 1)]
  exact not_summable_of_open_cone_in_negCone hU_open Set.inter_subset_left hU_homog ⟨x, hxU⟩
    (abs_pos.mpr hx_ne) (fun y hy ↦ (congrArg abs (hw_eq y hy)).ge) L μ τ

/-- For a symmetric non-degenerate bilinear form `B` with `sigNeg B.toQuadraticMap = 1`, two
strictly negative vectors `c₁, c₂ : V`, and a full `ℤ`-lattice `L` in `V`, if Zwegers' `(n, 1)`
summands `zwegersThetaTerm B c₁ c₂ (μ + l) τ` are summable over `l : L` for some `μ : V` and
`τ : UpperHalfPlane`, then `B c₁ c₂ < 0`. -/
theorem bilin_lt_zero_of_summable_zwegersThetaTerm {B : BilinForm ℝ V} (hBs : B.IsSymm)
    (hB : B.Nondegenerate) (hsigNeg : sigNeg B.toQuadraticMap = 1) {c₁ c₂ : V}
    (hc₁ : B c₁ c₁ < 0) (hc₂ : B c₂ c₂ < 0) {L : Submodule ℤ V} [DiscreteTopology L]
    [IsZLattice ℝ L] {μ : V} {τ : UpperHalfPlane}
    (hsum : Summable fun l : L ↦ zwegersThetaTerm B c₁ c₂ (μ + (l : V)) τ) :
    B c₁ c₂ < 0 := by
  by_contra! hge
  have hc₁₂_ne : B c₁ c₂ ≠ 0 := fun h0 ↦ by
    let f : Fin 2 → V := ![c₁, c₂]
    have hortho : B.iIsOrtho f := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact h0
      · exact (hBs.eq c₂ c₁).trans h0
      · exact (hij rfl).elim
    have hneg (i : Fin 2) : B (f i) (f i) < 0 := by fin_cases i; exacts [hc₁, hc₂]
    have hcard := B.card_le_sigNeg_toQuadraticMap_of_iIsOrtho hortho hneg
    rw [Fintype.card_fin, hsigNeg] at hcard
    omega
  have hc₁₂_pos : 0 < B c₁ c₂ := lt_of_le_of_ne hge hc₁₂_ne.symm
  have hmc₂_neg : B (-c₂) (-c₂) < 0 := by simp [hc₂]
  have hc₁_mc₂ : B c₁ (-c₂) < 0 := by simp [hc₁₂_pos]
  have hker_two (x : V) (hx : x ∈ negCone B) : (2 : ℝ) ≤ |zwegersKernel B c₁ c₂ x| := by
    have hx_ne : x ≠ 0 := ne_zero_of_mem_negCone hx
    have hx_le : B x x ≤ 0 := (mem_negCone_iff.mp hx).le
    have hpos := bilin_mul_bilin_pos_of_nonpos_of_sigNeg_eq_one hBs hB hsigNeg hc₁ hmc₂_neg hc₁_mc₂
      hx_ne hx_le
    simp only [map_neg, mul_neg, Left.neg_pos_iff] at hpos
    rw [zwegersKernel_def]
    rcases mul_neg_iff.mp hpos with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [Real.sign_of_pos h1, Real.sign_of_neg h2]; norm_num
    · rw [Real.sign_of_neg h1, Real.sign_of_pos h2]; norm_num
  exact not_summable_of_open_cone_in_negCone (isOpen_negCone B) Set.Subset.rfl
    (fun {t} ht {_} hx ↦ smul_mem_negCone ht.ne' hx) ⟨c₁, mem_negCone_iff.mpr hc₁⟩ zero_lt_two
    hker_two L μ τ (hsum.congr fun l ↦ zwegersThetaTerm_def B c₁ c₂ (μ + (l : V)) τ)

/-- Norm-summability of Zwegers' `(n, 1)` series `zwegersThetaTerm B c₁ c₂ (μ + l) τ` over a full
`ℤ`-lattice `L` for strictly negative `c₁, c₂ : V` implies `B c₁ c₂ < 0`. -/
theorem bilin_lt_zero_of_summable_norm_zwegersThetaTerm {B : BilinForm ℝ V} (hBs : B.IsSymm)
    (hB : B.Nondegenerate) (hsigNeg : sigNeg B.toQuadraticMap = 1) {c₁ c₂ : V}
    (hc₁ : B c₁ c₁ < 0) (hc₂ : B c₂ c₂ < 0) {L : Submodule ℤ V} [DiscreteTopology L]
    [IsZLattice ℝ L] {μ : V} {τ : UpperHalfPlane}
    (hsum : Summable fun l : L ↦ ‖zwegersThetaTerm B c₁ c₂ (μ + (l : V)) τ‖) :
    B c₁ c₂ < 0 :=
  bilin_lt_zero_of_summable_zwegersThetaTerm hBs hB hsigNeg hc₁ hc₂ hsum.of_norm

/-- Complete Zwegers `(n, 1)` convergence criterion over a full `ℤ`-lattice `L`: for strictly
negative `c₁, c₂ : V`, norm-summability of `zwegersThetaTerm B c₁ c₂ (μ + l) τ` is equivalent to
`B c₁ c₂ < 0`. -/
theorem summable_norm_zwegersThetaTerm_iff_bilin_lt_zero {B : BilinForm ℝ V} (hBs : B.IsSymm)
    (hB : B.Nondegenerate) (hsigNeg : sigNeg B.toQuadraticMap = 1) {c₁ c₂ : V}
    (hc₁ : B c₁ c₁ < 0) (hc₂ : B c₂ c₂ < 0) (L : Submodule ℤ V) [DiscreteTopology L]
    [IsZLattice ℝ L] (μ : V) (τ : UpperHalfPlane) :
    (Summable fun l : L ↦ ‖zwegersThetaTerm B c₁ c₂ (μ + (l : V)) τ‖) ↔ B c₁ c₂ < 0 :=
  ⟨bilin_lt_zero_of_summable_norm_zwegersThetaTerm hBs hB hsigNeg hc₁ hc₂,
    fun hc₁₂ ↦ summable_norm_zwegersThetaTerm hBs hB hsigNeg hc₁ hc₂ hc₁₂ L μ τ⟩

end LatticeConvergenceConverse

/-! ### 2. Counterexamples omitting `PairwiseNonParallel` or `NoThreeConsecutiveNull` -/

section ConverseCounterexamples

private theorem forall_zmod_four_converse {P : ZMod 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2)
    (h3 : P 3) (j : ZMod 4) : P j := by
  fin_cases j; exacts [h0, h1, h2, h3]

private theorem univ_zmod_four_converse : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by
  decide

private theorem sum_zmod_four_converse (f : ZMod 4 → ℝ) :
    (∑ j : ZMod 4, f j) = f 0 + f 1 + f 2 + f 3 := by
  rw [univ_zmod_four_converse, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]; ring

private theorem forall_zmod_three_converse {P : ZMod 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2)
    (j : ZMod 3) : P j := by
  fin_cases j; exacts [h0, h1, h2]

private theorem univ_zmod_three_converse : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by
  decide

private theorem sum_zmod_three_converse (f : ZMod 3 → ℝ) :
    (∑ j : ZMod 3, f j) = f 0 + f 1 + f 2 := by
  rw [univ_zmod_three_converse, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]; ring

/-- Injective cyclic 4-tuple of strictly negative vectors in `lorentzOneTwoEvenLattice` containing
parallel opposite-side pairs (`![0, 2, 0]`, `![0, 0, 2]`, `![0, 4, 0]`, `![0, 0, -2]`). -/
def lorentzParallelTuple (j : ZMod 4) : Fin 3 → ℝ :=
  if j = 0 then ![0, 2, 0] else if j = 1 then ![0, 0, 2]
  else if j = 2 then ![0, 4, 0] else ![0, 0, -2]

theorem lorentzParallelTuple_def (j : ZMod 4) :
    lorentzParallelTuple j = if j = 0 then ![0, 2, 0] else if j = 1 then ![0, 0, 2]
      else if j = 2 then ![0, 4, 0] else ![0, 0, -2] := by rfl

@[simp] theorem lorentzParallelTuple_zero : lorentzParallelTuple 0 = ![0, 2, 0] := by rfl
@[simp] theorem lorentzParallelTuple_one : lorentzParallelTuple 1 = ![0, 0, 2] := by
  rw [lorentzParallelTuple_def, ite_eq_right (by decide), ite_eq_left rfl]
@[simp] theorem lorentzParallelTuple_two : lorentzParallelTuple 2 = ![0, 4, 0] := by
  rw [lorentzParallelTuple_def, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
@[simp] theorem lorentzParallelTuple_three : lorentzParallelTuple 3 = ![0, 0, -2] := by
  rw [lorentzParallelTuple_def, ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide)]

private theorem real_sign_mul_pos_four (r : ℝ) : Real.sign (4 * r) = Real.sign r := by
  obtain hr | rfl | hr := lt_trichotomy r 0
  · rw [Real.sign_of_neg (by linarith), Real.sign_of_neg hr]
  · simp
  · rw [Real.sign_of_pos (by linarith), Real.sign_of_pos hr]

private theorem real_sign_mul_pos_two (r : ℝ) : Real.sign (2 * r) = Real.sign r := by
  obtain hr | rfl | hr := lt_trichotomy r 0
  · rw [Real.sign_of_neg (by linarith), Real.sign_of_neg hr]
  · simp
  · rw [Real.sign_of_pos (by linarith), Real.sign_of_pos hr]

/-- Without `PairwiseNonParallel`, necessity of `IncidenceThree` fails even for 4 pairwise distinct
strictly negative lattice vectors in signature `(1, 2)`: `lorentzParallelTuple` lies in
`lorentzOneTwoEvenLattice`, satisfies `IncidenceOne`, `IncidenceTwo`, and `NoThreeConsecutiveNull`,
has `windingSum = 0` everywhere (so `‖indefThetaTerm‖` is summable for all `τ`), yet violates
`IncidenceThree`. -/
theorem exists_strict_neg_injective_not_incidenceThree_of_summable :
    ∃ (B : BilinForm ℝ (Fin 3 → ℝ)) (L : Submodule ℤ (Fin 3 → ℝ))
      (_ : DiscreteTopology L) (_ : IsZLattice ℝ L)
      (C : ZMod 4 → Fin 3 → ℝ) (v μ : Fin 3 → ℝ),
      B.IsSymm ∧ B.Nondegenerate ∧
      sigPos B.toQuadraticMap = 1 ∧ sigNeg B.toQuadraticMap = 2 ∧
      L ≤ B.dualSubmodule L ∧ (∀ y ∈ L, ∃ m : ℤ, B y y = 2 * m) ∧
      μ ∈ B.dualSubmodule L ∧
      Function.Injective C ∧ (∀ j : ZMod 4, C j ∈ L) ∧ (∀ j : ZMod 4, B (C j) (C j) < 0) ∧
      NoThreeConsecutiveNull B C ∧ IncidenceOne B C ∧ IncidenceTwo B C ∧
      v ∈ negCone B ∧ (∀ x : Fin 3 → ℝ, windingSum B C x = 0) ∧
      (∀ τ : UpperHalfPlane,
        Summable fun l : L ↦ ‖indefThetaTerm B C v (μ + (l : Fin 3 → ℝ)) τ‖) ∧
      ¬ IncidenceThree B C := by
  have hinj : Function.Injective lorentzParallelTuple := by
    intro i j hij
    by_contra hne_ij
    revert i j
    refine forall_zmod_four_converse ?_ ?_ ?_ ?_ <;> refine forall_zmod_four_converse ?_ ?_ ?_ ?_
    all_goals intro hij hne_ij; try exact hne_ij rfl
    all_goals
      have h1 := congrFun hij 1; have h2 := congrFun hij 2
      simp only [lorentzParallelTuple_zero, lorentzParallelTuple_one, lorentzParallelTuple_two,
        lorentzParallelTuple_three, Matrix.cons_val] at h1 h2
      linarith
  have hmem : ∀ j : ZMod 4, lorentzParallelTuple j ∈ lorentzOneTwoEvenLattice := by
    refine forall_zmod_four_converse ?_ ?_ ?_ ?_
    · rw [mem_lorentzOneTwoEvenLattice_iff]; intro i; fin_cases i
      exacts [⟨0, by simp⟩, ⟨1, by simp⟩, ⟨0, by simp⟩]
    · rw [mem_lorentzOneTwoEvenLattice_iff]; intro i; fin_cases i
      exacts [⟨0, by simp⟩, ⟨0, by simp⟩, ⟨1, by simp⟩]
    · rw [mem_lorentzOneTwoEvenLattice_iff]; intro i; fin_cases i
      exacts [⟨0, by simp⟩, ⟨2, by simp; norm_num⟩, ⟨0, by simp⟩]
    · rw [mem_lorentzOneTwoEvenLattice_iff]; intro i; fin_cases i
      exacts [⟨0, by simp⟩, ⟨0, by simp⟩, ⟨-1, by simp⟩]
  have hneg : ∀ j : ZMod 4,
      lorentzOneTwoForm (lorentzParallelTuple j) (lorentzParallelTuple j) < 0 := by
    refine forall_zmod_four_converse ?_ ?_ ?_ ?_ <;> norm_num
  have hno3 : NoThreeConsecutiveNull lorentzOneTwoForm lorentzParallelTuple :=
    (noThreeConsecutiveNull_def _ _).mpr fun j ⟨_, h0, _⟩ ↦ (hneg j).ne h0
  have hI1 : IncidenceOne lorentzOneTwoForm lorentzParallelTuple :=
    incidenceOne_iff.mpr fun j ↦ (hneg j).le
  have h01 : (0 : ZMod 4) + 1 = 1 := rfl
  have h12 : (1 : ZMod 4) + 1 = 2 := rfl
  have h23 : (2 : ZMod 4) + 1 = 3 := rfl
  have h30 : (3 : ZMod 4) + 1 = 0 := rfl
  have hI2 : IncidenceTwo lorentzOneTwoForm lorentzParallelTuple := by
    rw [incidenceTwo_def]; refine forall_zmod_four_converse ?_ ?_ ?_ ?_
    · rw [h01]; norm_num
    · rw [h12]; norm_num
    · rw [h23]; norm_num
    · rw [h30]; norm_num
  have hwind (x : Fin 3 → ℝ) : windingSum lorentzOneTwoForm lorentzParallelTuple x = 0 := by
    rw [windingSum_def, sum_zmod_four_converse, h01, h12, h23, h30]
    have hb0 : lorentzOneTwoForm x (lorentzParallelTuple 0) = -(2 * x 1) := by simp; ring
    have hb1 : lorentzOneTwoForm x (lorentzParallelTuple 1) = -(2 * x 2) := by simp; ring
    have hb2 : lorentzOneTwoForm x (lorentzParallelTuple 2) = -(4 * x 1) := by simp; ring
    have hb3 : lorentzOneTwoForm x (lorentzParallelTuple 3) = 2 * x 2 := by simp; ring
    rw [hb0, hb1, hb2, hb3, Real.sign_neg, Real.sign_neg, Real.sign_neg, real_sign_mul_pos_two,
      real_sign_mul_pos_two, real_sign_mul_pos_four]
    ring
  have hv : lorentzStrictNegBaseVec ∈ negCone lorentzOneTwoForm :=
    lorentzStrictNegTriangle_properties.2.2.2.2.2.2.2.1
  have hsum (τ : UpperHalfPlane) :
      Summable fun l : lorentzOneTwoEvenLattice ↦
        ‖indefThetaTerm lorentzOneTwoForm lorentzParallelTuple lorentzStrictNegBaseVec
          (0 + (l : Fin 3 → ℝ)) τ‖ := by
    have hzero (l : lorentzOneTwoEvenLattice) :
        ‖indefThetaTerm lorentzOneTwoForm lorentzParallelTuple lorentzStrictNegBaseVec
          (0 + (l : Fin 3 → ℝ)) τ‖ = 0 := by
      have hk0 : indefThetaKernel lorentzOneTwoForm lorentzParallelTuple lorentzStrictNegBaseVec
          (0 + (l : Fin 3 → ℝ)) = 0 := by
        rw [indefThetaKernel_def, hwind, hwind, sub_self]
      rw [indefThetaTerm_eq_zero_of_kernel_eq_zero hk0, norm_zero]
    exact summable_zero.congr fun l ↦ (hzero l).symm
  have hnotI3 : ¬ IncidenceThree lorentzOneTwoForm lorentzParallelTuple := by
    rw [incidenceThree_def]; intro hall
    have h1m : (1 : ZMod 4) - 1 = 0 := rfl
    have h1 := (hall 1).1 (hneg 1)
    rw [h1m, h12] at h1
    norm_num at h1
  exact ⟨lorentzOneTwoForm, lorentzOneTwoEvenLattice, inferInstance, inferInstance,
    lorentzParallelTuple, lorentzStrictNegBaseVec, 0, isSymm_lorentzOneTwoForm,
    nondegenerate_lorentzOneTwoForm, sigPos_lorentzOneTwoForm, sigNeg_lorentzOneTwoForm,
    lorentzOneTwoEvenLattice_le_dualSubmodule, fun y hy ↦ exists_even_lorentzOneTwoEvenLattice hy,
    zero_mem_dualSubmodule_lorentzOneTwoEvenLattice, hinj, hmem, hneg, hno3, hI1, hI2, hv, hwind,
    hsum, hnotI3⟩

/-- Pairwise non-parallel cyclic 3-tuple of isotropic vectors `![1, 0, 0, 0]`, `![0, 1, 0, 0]`,
`![-1, -1, 0, 0]` in `hyperbolicPairLattice`. -/
def hyperbolicThreeNullTuple (j : ZMod 3) : Fin 4 → ℝ :=
  if j = 0 then ![1, 0, 0, 0] else if j = 1 then ![0, 1, 0, 0] else ![-1, -1, 0, 0]

theorem hyperbolicThreeNullTuple_def (j : ZMod 3) :
    hyperbolicThreeNullTuple j =
      if j = 0 then ![1, 0, 0, 0] else if j = 1 then ![0, 1, 0, 0] else ![-1, -1, 0, 0] := by rfl

@[simp] theorem hyperbolicThreeNullTuple_zero : hyperbolicThreeNullTuple 0 = ![1, 0, 0, 0] := by rfl
@[simp] theorem hyperbolicThreeNullTuple_one : hyperbolicThreeNullTuple 1 = ![0, 1, 0, 0] := by
  rw [hyperbolicThreeNullTuple_def, ite_eq_right (by decide), ite_eq_left rfl]
@[simp] theorem hyperbolicThreeNullTuple_two : hyperbolicThreeNullTuple 2 = ![-1, -1, 0, 0] := by
  rw [hyperbolicThreeNullTuple_def, ite_eq_right (by decide), ite_eq_right (by decide)]

private theorem sign_triangle_eq_neg_one {a b : ℝ} (hab : ¬ (a = 0 ∧ b = 0)) :
    Real.sign a * Real.sign b + Real.sign b * Real.sign (-(a + b)) +
      Real.sign (-(a + b)) * Real.sign a = -1 := by
  obtain ha | rfl | ha := lt_trichotomy a 0 <;> obtain hb | rfl | hb := lt_trichotomy b 0
  · rw [Real.sign_of_neg ha, Real.sign_of_neg hb, Real.sign_of_pos (by linarith : 0 < -(a + b))]
    norm_num
  · rw [Real.sign_of_neg ha, Real.sign_zero, Real.sign_of_pos (by linarith : 0 < -(a + 0))]
    norm_num
  · obtain hs | hs | hs := lt_trichotomy (-(a + b)) 0
    · rw [Real.sign_of_neg ha, Real.sign_of_pos hb, Real.sign_of_neg hs]; norm_num
    · rw [hs, Real.sign_of_neg ha, Real.sign_of_pos hb, Real.sign_zero]; norm_num
    · rw [Real.sign_of_neg ha, Real.sign_of_pos hb, Real.sign_of_pos hs]; norm_num
  · rw [Real.sign_zero, Real.sign_of_neg hb, Real.sign_of_pos (by linarith : 0 < -(0 + b))]
    norm_num
  · exact (hab ⟨rfl, rfl⟩).elim
  · rw [Real.sign_zero, Real.sign_of_pos hb, Real.sign_of_neg (by linarith : -(0 + b) < 0)]
    norm_num
  · obtain hs | hs | hs := lt_trichotomy (-(a + b)) 0
    · rw [Real.sign_of_pos ha, Real.sign_of_neg hb, Real.sign_of_neg hs]; norm_num
    · rw [hs, Real.sign_of_pos ha, Real.sign_of_neg hb, Real.sign_zero]; norm_num
    · rw [Real.sign_of_pos ha, Real.sign_of_neg hb, Real.sign_of_pos hs]; norm_num
  · rw [Real.sign_of_pos ha, Real.sign_zero, Real.sign_of_neg (by linarith : -(a + 0) < 0)]
    norm_num
  · rw [Real.sign_of_pos ha, Real.sign_of_pos hb, Real.sign_of_neg (by linarith : -(a + b) < 0)]
    norm_num

/-- Without `NoThreeConsecutiveNull`, constancy of `windingSum` on `negCone B` does not imply
`IncidenceThree` even when `PairwiseNonParallel` holds: in signature `(2, 2)` on `Fin 4 → ℝ`,
`hyperbolicThreeNullTuple` consists of 3 pairwise non-parallel nonzero vectors in
`hyperbolicPairLattice` satisfying `IncidenceOne` and `IncidenceTwo` with `windingSum = -1`
identically constant on `negCone hyperbolicPairForm`, yet violating `IncidenceThree`. -/
theorem exists_pairwiseNonParallel_three_null_not_incidenceThree :
    ∃ (B : BilinForm ℝ (Fin 4 → ℝ)) (C : ZMod 3 → Fin 4 → ℝ),
      B.IsSymm ∧ B.Nondegenerate ∧
      sigPos B.toQuadraticMap = 2 ∧ sigNeg B.toQuadraticMap = 2 ∧
      (∀ j : ZMod 3, C j ≠ 0) ∧ PairwiseNonParallel C ∧
      IncidenceOne B C ∧ IncidenceTwo B C ∧
      (∀ v ∈ negCone B, windingSum B C v = -1) ∧
      ¬ IncidenceThree B C := by
  have hne : ∀ j : ZMod 3, hyperbolicThreeNullTuple j ≠ 0 := by
    refine forall_zmod_three_converse ?_ ?_ ?_
    · intro h; have h0 := congrFun h 0; norm_num at h0
    · intro h; have h1 := congrFun h 1; norm_num at h1
    · intro h; have h0 := congrFun h 0; norm_num at h0
  have hpnp : PairwiseNonParallel hyperbolicThreeNullTuple := by
    rw [pairwiseNonParallel_def]
    refine forall_zmod_three_converse ?_ ?_ ?_ <;> refine forall_zmod_three_converse ?_ ?_ ?_
    all_goals intro hij; try exact (hij rfl).elim
    all_goals
      rintro ⟨c, hc⟩
      have h0 := congrFun hc 0; have h1 := congrFun hc 1
      simp only [hyperbolicThreeNullTuple_zero, hyperbolicThreeNullTuple_one,
        hyperbolicThreeNullTuple_two, Pi.smul_apply, smul_eq_mul, Matrix.cons_val] at h0 h1
      linarith
  have hzero_pair (i j : ZMod 3) :
      hyperbolicPairForm (hyperbolicThreeNullTuple i) (hyperbolicThreeNullTuple j) = 0 := by
    revert i j
    refine forall_zmod_three_converse ?_ ?_ ?_ <;> refine forall_zmod_three_converse ?_ ?_ ?_ <;>
      simp
  have hI1 : IncidenceOne hyperbolicPairForm hyperbolicThreeNullTuple :=
    incidenceOne_iff.mpr fun j ↦ (hzero_pair j j).le
  have hI2 : IncidenceTwo hyperbolicPairForm hyperbolicThreeNullTuple := by
    rw [incidenceTwo_def]; intro j
    rw [hzero_pair j j, hzero_pair j (j + 1)]
    norm_num
  have hwind (v : Fin 4 → ℝ) (hv : v ∈ negCone hyperbolicPairForm) :
      windingSum hyperbolicPairForm hyperbolicThreeNullTuple v = -1 := by
    have hvv : hyperbolicPairForm v v < 0 := mem_negCone_iff.mp hv
    have hab : ¬ (v 2 = 0 ∧ v 3 = 0) := by
      rintro ⟨h2, h3⟩
      simp [hyperbolicPairForm_apply, h2, h3] at hvv
    rw [windingSum_def, sum_zmod_three_converse]
    have h01 : (0 : ZMod 3) + 1 = 1 := rfl
    have h12 : (1 : ZMod 3) + 1 = 2 := rfl
    have h20 : (2 : ZMod 3) + 1 = 0 := rfl
    rw [h01, h12, h20]
    have hb0 : hyperbolicPairForm v (hyperbolicThreeNullTuple 0) = v 2 := by simp
    have hb1 : hyperbolicPairForm v (hyperbolicThreeNullTuple 1) = v 3 := by simp
    have hb2 : hyperbolicPairForm v (hyperbolicThreeNullTuple 2) = -(v 2 + v 3) := by simp; ring
    rw [hb0, hb1, hb2]
    exact sign_triangle_eq_neg_one hab
  have hnotI3 : ¬ IncidenceThree hyperbolicPairForm hyperbolicThreeNullTuple := by
    rw [incidenceThree_def]; intro hall
    have h0 := (hall 0).2 (hzero_pair 0 0)
    rw [hzero_pair] at h0
    exact lt_irrefl 0 h0
  exact ⟨hyperbolicPairForm, hyperbolicThreeNullTuple, isSymm_hyperbolicPairForm,
    nondegenerate_hyperbolicPairForm, sigPos_hyperbolicPairForm, sigNeg_hyperbolicPairForm, hne,
    hpnp, hI1, hI2, hwind, hnotI3⟩

end ConverseCounterexamples

end Papers.arxiv_2302_14761
