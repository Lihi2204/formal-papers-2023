module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Vasin, "A T(L) theorem for the
   Calder\'{o}n--Zygmund operators in BMO($\mathbb{R}^d$)", arXiv:2308.10887,
   https://arxiv.org/abs/2308.10887. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_10887.CalderonCommutatorLemma41

/-!
# Calderón Commutator LMO Estimate and Theorem 1.2

This module completes §4.1 (`main.tex` lines 630–722) and establishes Theorem 1.2:

1. Combining localized $L^2$ oscillation control (`exists_l2_osc_dilate_two_le_div_cubeLogDist`)
   for $I'_1$ and dyadic logarithmic weight summability `\label{100}`
   (`exists_tsum_inv_two_pow_mul_cubeLogDist_le`) for $I'_2$, we prove
   `exists_cubeOsc_localCZBoundedSubAvg_le_div_cubeLogDist`:
   $\|T_Q(g - g_{2Q})\|_Q \le C \|g\|_{\mathrm{LMO}} / L(Q)$ uniformly in $g$ and $Q$.
2. Applying `cubeOsc_localCZBounded_calderonCommutator1D_const_one_eq` (Lemma 4.1) to $T =
   \mathcal{H}$ and $g = A' \in \mathrm{LMO}(\mathbb{R})$, we deduce
   $\mathcal{C}_A 1 \in \mathrm{LMO}(\mathbb{R})$ (`memLMO_calderonCommutator1D_const_one` and
   `memLMO_calderonCommutatorRaw1D_const_one`).
3. Via the $T(L)$ theorem (`tlTheorem_i_iff_ii` and `exists_cubeBMONorm_tildeCZOp_le_of_memLMO`),
   we prove Theorem 1.2 (`theorem_1_2_calderonCommutator1D`,
   `theorem_1_2_calderonCommutator1D_normedBMO`, `calderonCommutator1D_normedBMO_clm`, and their
   raw-kernel counterparts).

All results are proved in Lean with standard axioms.

## Main declarations

* `exists_setLAverage_localCZBoundedSubAvg_le_div_cubeLogDist`: $L^1$ average bound for
  $T_Q(g - g_{2Q})$ by $\|g\|_{\mathrm{LMO}} / L(Q)$.
* `exists_cubeOsc_localCZBoundedSubAvg_le_div_cubeLogDist`: $I'_1 + I'_2$ oscillation estimate.
* `memLMO_calderonCommutator1D_const_one`, `memLMO_calderonCommutatorRaw1D_const_one`:
  $\mathcal{C}_A 1 \in \mathrm{LMO}(\mathbb{R})$ when $A' \in \mathrm{LMO}(\mathbb{R})$.
* `theorem_1_2_calderonCommutator1D`, `theorem_1_2_calderonCommutator1D_normedBMO`,
  `calderonCommutator1D_normedBMO_clm`: Theorem 1.2 in $\pi^{-1}$-normalized
  form.
* `theorem_1_2_calderonCommutatorRaw1D`, `theorem_1_2_calderonCommutatorRaw1D_normedBMO`,
  `calderonCommutatorRaw1D_normedBMO_clm`: raw-kernel form of Theorem 1.2.

## Source correspondence

* `main.tex`: §1.4 (lines 220–222) and §4.1
  (lines 630–722, $I'_1 + I'_2$ estimate and proof of Theorem 1.2).
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2308_10887

local notation "RSpace" d:arg => EuclideanSpace ℝ (Fin d)
local notation "L2Space" d:arg => Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))

/-! ### 1. Dyadic Annulus Tail Estimate and $I'_1 + I'_2$ Oscillation Bound -/

private lemma abs_sub_center_le_annulusKernelBoundConst' {d : ℕ}
    {K : RSpace d → RSpace d → ℝ} {C₀ C : ℝ≥0} {δ : ℝ} (hK : IsVasinCZKernel K C₀ C δ)
    (Q : Cube d) {x y : RSpace d} (hx : x ∈ Q.toSet)
    {k : ℕ} (hy_not : y ∉ (Q.dilate (2 ^ (k + 1)) (by positivity)).toSet) :
    |K x y - K Q.c y| ≤ annulusKernelBoundConst d C₀ C δ * ((2 : ℝ) ^ (-δ)) ^ k *
      (volume.real (Q.dilate (2 ^ (k + 2)) (by positivity)).toSet)⁻¹ := by
  set Rk := Q.dilate (2 ^ (k + 1)) (by positivity)
  set Rk1 := Q.dilate (2 ^ (k + 2)) (by positivity)
  have hδ0 : 0 < δ := hK.delta_pos
  have hvol : volume.real Rk1.toSet = 2 ^ ((k + 2) * d) * Q.ℓ ^ d := by
    simp only [Rk1, Cube.volumeReal_toSet, Cube.dilate_ℓ, mul_pow, ← pow_mul]
  have hℓ : 0 < Q.ℓ := Q.ℓ_pos
  have hvol_pos : 0 < volume.real Rk1.toSet := by rw [hvol]; positivity
  have hdist_xy : (2 : ℝ) ^ k * (Q.ℓ / 2) ≤ dist x y := by
    have h1 := Cube.sub_one_mul_half_ℓ_le_dist_of_notMem_dilate (one_le_pow₀ one_le_two) hx hy_not
    have hpow : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 1) - 1 := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ one_le_two; rw [pow_succ']; linarith
    exact (mul_le_mul_of_nonneg_right hpow Q.half_ℓ_nonneg).trans (by simpa [Rk] using h1)
  have hdist_xy_pos : 0 < dist x y :=
    lt_of_lt_of_le (by have := Q.half_ℓ_pos; positivity) hdist_xy
  have hdist_cy : (2 : ℝ) ^ (k + 1) * (Q.ℓ / 2) ≤ dist Q.c y := by
    simpa [Rk] using Cube.mul_half_ℓ_le_dist_center_of_notMem_dilate hy_not
  have hdist_cy_pos : 0 < dist Q.c y :=
    lt_of_lt_of_le (by have := Q.half_ℓ_pos; positivity) hdist_cy
  have hpow_split : (2 : ℝ) ^ ((k + 2) * d) = (2 : ℝ) ^ (k * d) * (4 : ℝ) ^ d := by
    calc (2 : ℝ) ^ ((k + 2) * d) = ((2 : ℝ) ^ (k + 2)) ^ d := by rw [pow_mul]
      _ = ((2 : ℝ) ^ k * 4) ^ d := by norm_num [pow_add]
      _ = (2 : ℝ) ^ (k * d) * (4 : ℝ) ^ d := by rw [mul_pow, pow_mul]
  have hbase_geom : ((2 : ℝ) ^ k * (Q.ℓ / 2)) ^ (-(d : ℝ)) =
      (2 : ℝ) ^ d * (4 : ℝ) ^ d * (volume.real Rk1.toSet)⁻¹ := by
    have hq2 : 0 < Q.ℓ / 2 := Q.half_ℓ_pos
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, mul_pow, ← pow_mul, div_pow,
      hvol, hpow_split]; field_simp
  set k₀ : ℕ := ⌈2 * Real.sqrt d⌉₊
  by_cases hk : k₀ ≤ k
  · have h2dist : 2 * dist x Q.c ≤ dist x y := by
      have hxc := Cube.dist_center_le_of_mem hx
      have hk₀ : 2 * Real.sqrt d ≤ (k₀ : ℝ) := Nat.le_ceil _
      have hk_cast : (k₀ : ℝ) ≤ k := Nat.cast_le.2 hk
      have hpow : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self.le
      calc 2 * dist x Q.c ≤ (2 * Real.sqrt d) * (Q.ℓ / 2) := by linarith
        _ ≤ (2 : ℝ) ^ k * (Q.ℓ / 2) :=
            mul_le_mul_of_nonneg_right (hk₀.trans (hk_cast.trans hpow)) Q.half_ℓ_nonneg
        _ ≤ dist x y := hdist_xy
    have hxc_rpow : dist x Q.c ^ δ ≤ (Real.sqrt d) ^ δ * (Q.ℓ / 2) ^ δ := by
      rw [← Real.mul_rpow (Real.sqrt_nonneg d) Q.half_ℓ_nonneg]
      exact Real.rpow_le_rpow dist_nonneg (Cube.dist_center_le_of_mem hx) hδ0.le
    have hxy_rpow : dist x y ^ (-((d : ℝ) + δ)) ≤
        ((2 : ℝ) ^ k * (Q.ℓ / 2)) ^ (-((d : ℝ) + δ)) :=
      Real.rpow_le_rpow_of_nonpos (by have := Q.half_ℓ_pos; positivity) hdist_xy
        (by linarith [hK.delta_pos, (Nat.cast_nonneg d : (0 : ℝ) ≤ d)])
    have hgeom : (Real.sqrt d) ^ δ * (Q.ℓ / 2) ^ δ *
        ((2 : ℝ) ^ k * (Q.ℓ / 2)) ^ (-((d : ℝ) + δ)) =
        Real.sqrt d ^ δ * (2 : ℝ) ^ d * (4 : ℝ) ^ d *
          ((2 : ℝ) ^ (-δ)) ^ k * (volume.real Rk1.toSet)⁻¹ := by
      have hq2 : 0 < Q.ℓ / 2 := Q.half_ℓ_pos
      rw [show -((d : ℝ) + δ) = -δ + -(d : ℝ) by ring, Real.rpow_add (by positivity),
        Real.mul_rpow (by positivity) hq2.le, hbase_geom, ← Real.rpow_natCast (2 : ℝ) k,
        ← Real.rpow_mul two_pos.le, mul_comm (k : ℝ) (-δ), Real.rpow_mul two_pos.le,
        Real.rpow_natCast]
      have hcancel : (Q.ℓ / 2) ^ δ * ((Q.ℓ / 2) ^ (-δ) * (2 : ℝ) ^ d) = (2 : ℝ) ^ d := by
        rw [← mul_assoc, ← Real.rpow_add hq2, add_neg_cancel, Real.rpow_zero, one_mul]
      calc Real.sqrt d ^ δ * (Q.ℓ / 2) ^ δ * (((2 : ℝ) ^ (-δ)) ^ k * (Q.ℓ / 2) ^ (-δ) *
              ((2 : ℝ) ^ d * (4 : ℝ) ^ d * (volume.real Rk1.toSet)⁻¹))
          = Real.sqrt d ^ δ * ((2 : ℝ) ^ (-δ)) ^ k *
              ((Q.ℓ / 2) ^ δ * ((Q.ℓ / 2) ^ (-δ) * (2 : ℝ) ^ d)) *
              (4 : ℝ) ^ d * (volume.real Rk1.toSet)⁻¹ := by ring
        _ = _ := by rw [hcancel]; ring
    refine (hK.abs_sub_le h2dist).trans ?_
    calc (C : ℝ) * (dist x Q.c ^ δ * dist x y ^ (-((d : ℝ) + δ)))
        ≤ (C : ℝ) * ((Real.sqrt d) ^ δ * (Q.ℓ / 2) ^ δ *
            ((2 : ℝ) ^ k * (Q.ℓ / 2)) ^ (-((d : ℝ) + δ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hxc_rpow hxy_rpow (Real.rpow_nonneg dist_nonneg _)
              (mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg d) _)
                (Real.rpow_nonneg Q.half_ℓ_nonneg _))) C.coe_nonneg
      _ = ((C : ℝ) * Real.sqrt d ^ δ * (2 : ℝ) ^ d * (4 : ℝ) ^ d) *
            ((2 : ℝ) ^ (-δ)) ^ k * (volume.real Rk1.toSet)⁻¹ := by rw [hgeom]; ring
      _ ≤ annulusKernelBoundConst d C₀ C δ * ((2 : ℝ) ^ (-δ)) ^ k *
            (volume.real Rk1.toSet)⁻¹ := by
          gcongr; exact (Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.2 (le_max_left _ _))
  · push Not at hk; have hq2 : 0 < Q.ℓ / 2 := Q.half_ℓ_pos
    have h1 : |K x y| ≤ C₀ * ((2 : ℝ) ^ k * (Q.ℓ / 2)) ^ (-(d : ℝ)) :=
      (hK.abs_le (dist_pos.1 hdist_xy_pos)).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by positivity) hdist_xy (neg_nonpos.2 (Nat.cast_nonneg d)))
        C₀.coe_nonneg)
    have h2 : |K Q.c y| ≤ C₀ * ((2 : ℝ) ^ k * (Q.ℓ / 2)) ^ (-(d : ℝ)) :=
      (hK.abs_le (dist_pos.1 hdist_cy_pos)).trans (mul_le_mul_of_nonneg_left
        ((Real.rpow_le_rpow_of_nonpos (by positivity) hdist_cy
            (neg_nonpos.2 (Nat.cast_nonneg d))).trans
          (Real.rpow_le_rpow_of_nonpos (by positivity)
            (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (Nat.le_succ k)) hq2.le)
            (neg_nonpos.2 (Nat.cast_nonneg d)))) C₀.coe_nonneg)
    have hk_pow : (1 : ℝ) ≤ ((2 : ℝ) ^ δ) ^ k₀ * ((2 : ℝ) ^ (-δ)) ^ k := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ δ) k₀, ← Real.rpow_mul two_pos.le,
        ← Real.rpow_natCast ((2 : ℝ) ^ (-δ)) k, ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos]
      refine Real.one_le_rpow one_le_two ?_
      have : (k : ℝ) ≤ k₀ := Nat.cast_le.2 hk.le; nlinarith
    calc |K x y - K Q.c y| ≤ |K x y| + |K Q.c y| := abs_sub _ _
      _ ≤ C₀ * ((2 : ℝ) ^ k * (Q.ℓ / 2)) ^ (-(d : ℝ)) +
            C₀ * ((2 : ℝ) ^ k * (Q.ℓ / 2)) ^ (-(d : ℝ)) := add_le_add h1 h2
      _ ≤ ((C₀ : ℝ) * (2 ^ d + 1) * (2 : ℝ) ^ d * (4 : ℝ) ^ d) * 1 *
            (volume.real Rk1.toSet)⁻¹ := by
          rw [mul_one, hbase_geom]
          have : 0 ≤ (C₀ : ℝ) * (2 : ℝ) ^ d * (4 : ℝ) ^ d * (volume.real Rk1.toSet)⁻¹ := by
            positivity
          have : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ one_le_two; nlinarith
      _ ≤ ((C₀ : ℝ) * (2 ^ d + 1) * (2 : ℝ) ^ d * (4 : ℝ) ^ d) *
            (((2 : ℝ) ^ δ) ^ k₀ * ((2 : ℝ) ^ (-δ)) ^ k) * (volume.real Rk1.toSet)⁻¹ := by gcongr
      _ = ((C₀ : ℝ) * (2 ^ d + 1) * (2 : ℝ) ^ d * (4 : ℝ) ^ d * ((2 : ℝ) ^ δ) ^ k₀) *
            ((2 : ℝ) ^ (-δ)) ^ k * (volume.real Rk1.toSet)⁻¹ := by ring
      _ ≤ annulusKernelBoundConst d C₀ C δ * ((2 : ℝ) ^ (-δ)) ^ k *
            (volume.real Rk1.toSet)⁻¹ := by
          gcongr; exact (Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.2 (le_max_right _ _))

private lemma compl_dilate_two_subset_iUnion_annulus' {d : ℕ} (Q : Cube d) :
    (Q.dilate 2 two_pos).toSetᶜ ⊆
      ⋃ k : ℕ, ((Q.dilate (2 ^ (k + 2)) (by positivity)).toSet \
        (Q.dilate (2 ^ (k + 1)) (by positivity)).toSet) := by
  classical
  intro y hy
  have hex : ∃ m : ℕ, y ∈ (Q.dilate (2 ^ m) (by positivity)).toSet :=
    mem_iUnion.1 (eq_univ_iff_forall.1 Q.iUnion_dilate_two_pow_toSet y)
  let m := Nat.find hex
  have hm_mem : y ∈ (Q.dilate (2 ^ m) (by positivity)).toSet := Nat.find_spec hex
  have hm_ne0 : m ≠ 0 := fun h0 ↦ hy <| Q.toSet_subset_dilate_of_one_le two_pos one_le_two <| by
    have : Q.dilate ((2 : ℝ) ^ 0) (by positivity) = Q := by simp
    rwa [h0, this] at hm_mem
  have hm_ne1 : m ≠ 1 := fun h1 ↦ hy <| by
    have : Q.dilate ((2 : ℝ) ^ 1) (by positivity) = Q.dilate 2 two_pos := by ext <;> simp
    rwa [h1, this] at hm_mem
  refine mem_iUnion.2 ⟨m - 2, ?_, Nat.find_min hex (by omega : m - 2 + 1 < m)⟩
  rwa [show m - 2 + 2 = m by omega]

private lemma enorm_sub_center_le_annulus_volume' {d : ℕ}
    {K : RSpace d → RSpace d → ℝ} {C₀ C : ℝ≥0} {δ : ℝ} (hK : IsVasinCZKernel K C₀ C δ)
    (Q : Cube d) {x y : RSpace d} (hx : x ∈ Q.toSet)
    {k : ℕ} (hy_not : y ∉ (Q.dilate (2 ^ (k + 1)) (by positivity)).toSet) :
    ‖K x y - K Q.c y‖ₑ ≤
      ENNReal.ofReal (annulusKernelBoundConst d C₀ C δ * ((2 : ℝ) ^ (-δ)) ^ k) *
        (volume (Q.dilate (2 ^ (k + 2)) (by positivity)).toSet)⁻¹ := by
  set Rk1 := Q.dilate (2 ^ (k + 2)) (by positivity)
  rw [← ofReal_norm, Real.norm_eq_abs]
  refine (ENNReal.ofReal_le_ofReal
    (abs_sub_center_le_annulusKernelBoundConst' hK Q hx hy_not)).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos, measureReal_def,
    ENNReal.ofReal_toReal Rk1.volume_toSet_ne_top]
  rw [measureReal_def]; exact ENNReal.toReal_pos Rk1.volume_toSet_ne_zero Rk1.volume_toSet_ne_top

private lemma exists_setLIntegral_enorm_sub_center_mul_sub_cubeAvg_le_div_cubeLogDist {d : ℕ}
    {K : RSpace d → RSpace d → ℝ} {C₀ C : ℝ≥0} {δ : ℝ} (hK : IsVasinCZKernel K C₀ C δ) :
    ∃ M : ℝ≥0, 0 < M ∧ ∀ {g : RSpace d → ℝ}, LocallyIntegrable g volume →
      ∀ (Q : Cube d) {x : RSpace d}, x ∈ Q.toSet →
        ∫⁻ y in (Q.dilate 2 two_pos).toSetᶜ,
          ‖K x y - K Q.c y‖ₑ * ‖g y - cubeAvg g (Q.dilate 2 two_pos)‖ₑ ∂volume ≤
          M * lmoSeminorm g / ENNReal.ofReal (cubeLogDist Q) := by
  set B := annulusKernelBoundConst d C₀ C δ; set r : ℝ := (2 : ℝ) ^ (-δ)
  have hr_nonneg : 0 ≤ r := Real.rpow_nonneg zero_le_two _
  have hr_lt1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.2 hK.delta_pos)
  obtain ⟨C100, hC100_pos, h100⟩ := exists_tsum_inv_two_pow_mul_cubeLogDist_le (d := d) hK.delta_pos
  let K2 : ℝ := (B : ℝ) * (1 - r)⁻¹ * (2 : ℝ) ^ δ * ((2 + 2 * 2 ^ d : ℝ≥0) : ℝ) * C100
  refine ⟨K2.toNNReal + 1, add_pos_of_nonneg_of_pos zero_le zero_lt_one,
    fun {g} hg Q {x} hx ↦ ?_⟩
  have hQ_pos : 0 < cubeLogDist Q := cubeLogDist_pos Q
  rcases eq_or_ne (lmoSeminorm g) ∞ with htop | hfin
  · have hpos : (0 : ℝ≥0∞) < ((K2.toNNReal + 1 : ℝ≥0) : ℝ≥0∞) :=
      ENNReal.coe_pos.2 (add_pos_of_nonneg_of_pos zero_le zero_lt_one)
    rw [htop, ENNReal.mul_top hpos.ne', ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top]
    exact le_top
  have hg_lmo : MemLMO g := ⟨hg, hfin.lt_top⟩
  have hg_bmo : MemCubeBMO g := hg_lmo.memCubeBMO
  set Q₂ := Q.dilate 2 two_pos
  let W : ℕ → ℝ≥0∞ := fun s ↦
    lmoSeminorm g / ENNReal.ofReal (cubeLogDist (Q.dilate (2 ^ (s + 2)) (by positivity)))
  let c2 : ℝ≥0 := 2 + 2 * 2 ^ d
  let term : ℕ → ℕ → ℝ≥0∞ := fun k s ↦
    if s ≤ k then ENNReal.ofReal ((B : ℝ) * r ^ k) * (c2 * W s) else 0
  have hstep : ∀ k : ℕ,
      ∫⁻ y in ((Q.dilate (2 ^ (k + 2)) (by positivity)).toSet \
          (Q.dilate (2 ^ (k + 1)) (by positivity)).toSet),
        ‖K x y - K Q.c y‖ₑ * ‖g y - cubeAvg g Q₂‖ₑ ∂volume ≤ ∑' s : ℕ, term k s := fun k ↦ by
    set Rk := Q.dilate (2 ^ (k + 1)) (by positivity)
    set Rk1 := Q.dilate (2 ^ (k + 2)) (by positivity)
    have hRk1_eq : Rk1 = Q₂.dilate (2 ^ (k + 1)) (by positivity) := by
      ext <;> simp [Rk1, Q₂, Cube.dilate_c, Cube.dilate_ℓ]; ring
    have havg_Rk1 : ⨍⁻ y in Rk1.toSet, ‖g y - cubeAvg g Q₂‖ₑ ∂volume ≤
        ∑ s ∈ Finset.range (k + 1), (c2 : ℝ≥0∞) * W s := by
      have hosc := cubeOsc_le_lmoSeminorm_div_cubeLogDist g Rk1
      have htel := enorm_cubeAvg_dilate_two_sub_dilate_two_pow_le_lmo hg Q (k + 1)
      rw [eNorm_sub_rev] at htel
      calc ⨍⁻ y in Rk1.toSet, ‖g y - cubeAvg g Q₂‖ₑ ∂volume
          ≤ ⨍⁻ y in Rk1.toSet, (‖g y - cubeAvg g Rk1‖ₑ + ‖cubeAvg g Rk1 - cubeAvg g Q₂‖ₑ)
              ∂volume := setLAverage_mono_ae Rk1.toSet (.of_forall fun y ↦ by
                simpa using eNorm_add_le (g y - cubeAvg g Rk1) (cubeAvg g Rk1 - cubeAvg g Q₂))
        _ = (⨍⁻ y in Rk1.toSet, ‖g y - cubeAvg g Rk1‖ₑ ∂volume) +
              ‖cubeAvg g Rk1 - cubeAvg g Q₂‖ₑ := by
            rw [setLAverage_eq, lintegral_add_right _ measurable_const, setLIntegral_const,
              ENNReal.add_div, ENNReal.mul_div_cancel_right Rk1.volume_toSet_ne_zero
                Rk1.volume_toSet_ne_top, ← setLAverage_eq]
        _ ≤ 2 * W k + ∑ s ∈ Finset.range (k + 1), ((2 * 2 ^ d : ℝ≥0) : ℝ≥0∞) * W s := by
            refine add_le_add ?_ (by simpa [W, Rk1, hRk1_eq] using htel)
            exact (setLAverage_sub_cubeAvg_le_two_mul_cubeOsc (hg_bmo.integrableOn_cube Rk1)).trans
              (mul_le_mul_right (by simpa [W, Rk1] using hosc) _)
        _ ≤ ∑ s ∈ Finset.range (k + 1), (c2 : ℝ≥0∞) * W s := by
            rw [Finset.sum_range_succ, Finset.sum_range_succ]
            have hlt : ∑ s ∈ Finset.range k, ((2 * 2 ^ d : ℝ≥0) : ℝ≥0∞) * W s ≤
                ∑ s ∈ Finset.range k, (c2 : ℝ≥0∞) * W s :=
              Finset.sum_le_sum fun s _ ↦ by gcongr; exact le_add_self
            calc 2 * W k + (∑ s ∈ Finset.range k, ((2 * 2 ^ d : ℝ≥0) : ℝ≥0∞) * W s +
                    ((2 * 2 ^ d : ℝ≥0) : ℝ≥0∞) * W k)
                = ∑ s ∈ Finset.range k, ((2 * 2 ^ d : ℝ≥0) : ℝ≥0∞) * W s +
                    (2 + (2 * 2 ^ d : ℝ≥0) : ℝ≥0∞) * W k := by ring
              _ ≤ ∑ s ∈ Finset.range k, (c2 : ℝ≥0∞) * W s + (c2 : ℝ≥0∞) * W k := by
                  refine add_le_add hlt ?_
                  gcongr; simp only [c2, ENNReal.coe_add]; rfl
    have htsum_eq : (∑' s : ℕ, term k s) =
        ENNReal.ofReal ((B : ℝ) * r ^ k) * ∑ s ∈ Finset.range (k + 1), (c2 : ℝ≥0∞) * W s := by
      rw [tsum_eq_sum (s := Finset.range (k + 1)) fun s hs ↦
        ite_eq_right_iff.2 fun hle ↦ False.elim (hs (Finset.mem_range.2 (Nat.lt_succ_of_le hle)))]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hsl : s ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hs)
      simp [hsl]
    rw [htsum_eq]
    calc ∫⁻ y in Rk1.toSet \ Rk.toSet, ‖K x y - K Q.c y‖ₑ * ‖g y - cubeAvg g Q₂‖ₑ ∂volume
        ≤ ∫⁻ y in Rk1.toSet, (ENNReal.ofReal ((B : ℝ) * r ^ k) * (volume Rk1.toSet)⁻¹) *
            ‖g y - cubeAvg g Q₂‖ₑ ∂volume :=
          (setLIntegral_mono' (Rk1.measurableSet_toSet.diff Rk.measurableSet_toSet) fun _ hy ↦
            mul_le_mul_left (enorm_sub_center_le_annulus_volume' hK Q hx hy.2) _).trans
            (lintegral_mono_set sdiff_subset)
      _ = ENNReal.ofReal ((B : ℝ) * r ^ k) * ⨍⁻ y in Rk1.toSet, ‖g y - cubeAvg g Q₂‖ₑ ∂volume := by
          rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
            (ENNReal.inv_ne_top.2 Rk1.volume_toSet_ne_zero)), mul_assoc, setLAverage_eq,
            div_eq_mul_inv, mul_comm (volume Rk1.toSet)⁻¹]
      _ ≤ ENNReal.ofReal ((B : ℝ) * r ^ k) * ∑ s ∈ Finset.range (k + 1), (c2 : ℝ≥0∞) * W s := by
          gcongr
  have hgeom_sum : ∑' m : ℕ, ENNReal.ofReal (r ^ m) = ENNReal.ofReal ((1 - r)⁻¹) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ pow_nonneg hr_nonneg m)
      (summable_geometric_of_lt_one hr_nonneg hr_lt1), tsum_geometric_of_lt_one hr_nonneg hr_lt1]
  have hinner : ∀ s : ℕ, ∑' k : ℕ, term k s =
      ENNReal.ofReal ((B : ℝ) * (1 - r)⁻¹ * (2 : ℝ) ^ δ * c2) * lmoSeminorm g *
        ENNReal.ofReal (((2 : ℝ) ^ ((s + 1 : ℝ) * δ) *
          cubeLogDist (Q.dilate (2 ^ (s + 2)) (by positivity)))⁻¹) := fun s ↦ by
    have hshift : (∑' k : ℕ, term k s) = ∑' m : ℕ, term (s + m) s := by
      have heq1 : (∑' k : ℕ, term k s) = ∑' k : ({k : ℕ | s ≤ k} : Set ℕ), term k.1 s :=
        (tsum_subtype_eq_of_support_subset (s := {k : ℕ | s ≤ k}) fun k hk ↦ by
          by_contra hnot
          exact hk (by dsimp only [term]; exact ite_eq_right_iff.2 fun h ↦ absurd h hnot)).symm
      let e : ℕ ≃ ({k : ℕ | s ≤ k} : Set ℕ) :=
        ⟨fun m ↦ ⟨s + m, Nat.le_add_right s m⟩, fun ⟨k, _⟩ ↦ k - s,
          fun m ↦ by dsimp only; omega, fun ⟨k, hk⟩ ↦ Subtype.ext (Nat.add_sub_of_le hk)⟩
      exact heq1.trans (e.tsum_eq (fun k : ({k : ℕ | s ≤ k} : Set ℕ) ↦ term k.1 s)).symm
    rw [hshift]
    have hterm_sm : ∀ m : ℕ, term (s + m) s =
        ENNReal.ofReal (r ^ m) * (ENNReal.ofReal ((B : ℝ) * r ^ s) * (c2 * W s)) := fun m ↦ by
      simp only [term, Nat.le_add_right, ↓reduceIte, pow_add]
      rw [show (B : ℝ) * (r ^ s * r ^ m) = r ^ m * ((B : ℝ) * r ^ s) by ring,
        ENNReal.ofReal_mul (pow_nonneg hr_nonneg m), mul_assoc]
    simp_rw [hterm_sm, ENNReal.tsum_mul_right, hgeom_sum]
    have hpow_r : r ^ s = (2 : ℝ) ^ δ * ((2 : ℝ) ^ ((s + 1 : ℝ) * δ))⁻¹ := by
      simp only [r, ← Real.rpow_natCast ((2 : ℝ) ^ (-δ)) s, ← Real.rpow_mul zero_le_two]
      rw [← Real.rpow_neg two_pos.le, ← Real.rpow_add two_pos]; congr 1; ring
    have hL_pos : 0 < cubeLogDist (Q.dilate (2 ^ (s + 2)) (by positivity)) := cubeLogDist_pos _
    have hinv_eq : (ENNReal.ofReal (cubeLogDist (Q.dilate (2 ^ (s + 2)) (by positivity))))⁻¹ =
        ENNReal.ofReal ((cubeLogDist (Q.dilate (2 ^ (s + 2)) (by positivity)))⁻¹) :=
      (ENNReal.ofReal_inv_of_pos hL_pos).symm
    dsimp only [W]
    rw [hpow_r, div_eq_mul_inv (lmoSeminorm g), hinv_eq]
    have hc1 : (0 : ℝ) ≤ (1 - r)⁻¹ := inv_nonneg.2 (sub_nonneg.2 hr_lt1.le)
    have hc4 : (0 : ℝ) ≤ ((2 : ℝ) ^ ((s + 1 : ℝ) * δ))⁻¹ := by positivity
    have hc6 : (c2 : ℝ≥0∞) = ENNReal.ofReal (c2 : ℝ) := (ENNReal.ofReal_coe_nnreal).symm
    rw [hc6]
    calc ENNReal.ofReal (1 - r)⁻¹ *
          (ENNReal.ofReal ((B : ℝ) * ((2 : ℝ) ^ δ * ((2 : ℝ) ^ ((s + 1 : ℝ) * δ))⁻¹)) *
            (ENNReal.ofReal (c2 : ℝ) * (lmoSeminorm g *
              ENNReal.ofReal ((cubeLogDist (Q.dilate (2 ^ (s + 2)) (by positivity)))⁻¹))))
        = (ENNReal.ofReal (1 - r)⁻¹ *
            ENNReal.ofReal ((B : ℝ) * ((2 : ℝ) ^ δ * ((2 : ℝ) ^ ((s + 1 : ℝ) * δ))⁻¹)) *
            ENNReal.ofReal (c2 : ℝ)) * lmoSeminorm g *
            ENNReal.ofReal ((cubeLogDist (Q.dilate (2 ^ (s + 2)) (by positivity)))⁻¹) := by ring
      _ = ENNReal.ofReal ((B : ℝ) * (1 - r)⁻¹ * (2 : ℝ) ^ δ * (c2 : ℝ) *
            ((2 : ℝ) ^ ((s + 1 : ℝ) * δ))⁻¹) * lmoSeminorm g *
            ENNReal.ofReal ((cubeLogDist (Q.dilate (2 ^ (s + 2)) (by positivity)))⁻¹) := by
          rw [← ENNReal.ofReal_mul hc1, ← ENNReal.ofReal_mul (by positivity)]
          congr 3; ring
      _ = ENNReal.ofReal ((B : ℝ) * (1 - r)⁻¹ * (2 : ℝ) ^ δ * (c2 : ℝ)) *
            ENNReal.ofReal (((2 : ℝ) ^ ((s + 1 : ℝ) * δ))⁻¹) * lmoSeminorm g *
            ENNReal.ofReal ((cubeLogDist (Q.dilate (2 ^ (s + 2)) (by positivity)))⁻¹) := by
          rw [ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal ((B : ℝ) * (1 - r)⁻¹ * (2 : ℝ) ^ δ * (c2 : ℝ)) * lmoSeminorm g *
            (ENNReal.ofReal (((2 : ℝ) ^ ((s + 1 : ℝ) * δ))⁻¹) *
              ENNReal.ofReal ((cubeLogDist (Q.dilate (2 ^ (s + 2)) (by positivity)))⁻¹)) := by
          ring
      _ = _ := by
          rw [← ENNReal.ofReal_mul hc4, ← mul_inv]
  have hsumm_w : Summable fun s : ℕ ↦ ((2 : ℝ) ^ ((s + 1 : ℝ) * δ) *
      cubeLogDist (Q.dilate (2 ^ (s + 2)) (by positivity)))⁻¹ := by
    refine Summable.of_nonneg_of_le
      (fun s ↦ inv_nonneg.2 (mul_nonneg (Real.rpow_nonneg zero_le_two _)
        (cubeLogDist_pos _).le)) (fun s ↦ ?_)
      ((summable_geometric_of_lt_one hr_nonneg hr_lt1).mul_left r)
    have h1L : 1 ≤ cubeLogDist (Q.dilate (2 ^ (s + 2)) (by positivity)) := one_le_cubeLogDist _
    have hle : (2 : ℝ) ^ ((s + 1 : ℝ) * δ) ≤ (2 : ℝ) ^ ((s + 1 : ℝ) * δ) *
        cubeLogDist (Q.dilate (2 ^ (s + 2)) (by positivity)) :=
      le_mul_of_one_le_right (by positivity) h1L
    calc ((2 : ℝ) ^ ((s + 1 : ℝ) * δ) *
          cubeLogDist (Q.dilate (2 ^ (s + 2)) (by positivity)))⁻¹
        ≤ ((2 : ℝ) ^ ((s + 1 : ℝ) * δ))⁻¹ := inv_anti₀ (by positivity) hle
      _ = r * r ^ s := by
          rw [← Real.rpow_neg two_pos.le]
          simp only [r, ← Real.rpow_natCast ((2 : ℝ) ^ (-δ)) s, ← Real.rpow_mul zero_le_two,
            ← Real.rpow_add two_pos]; congr 1; ring
  calc ∫⁻ y in Q₂.toSetᶜ, ‖K x y - K Q.c y‖ₑ * ‖g y - cubeAvg g Q₂‖ₑ ∂volume
      ≤ ∑' k : ℕ, ∫⁻ y in ((Q.dilate (2 ^ (k + 2)) (by positivity)).toSet \
          (Q.dilate (2 ^ (k + 1)) (by positivity)).toSet),
          ‖K x y - K Q.c y‖ₑ * ‖g y - cubeAvg g Q₂‖ₑ ∂volume :=
        (lintegral_mono_set (compl_dilate_two_subset_iUnion_annulus' Q)).trans
          (lintegral_iUnion_le _ _)
    _ ≤ ∑' k : ℕ, ∑' s : ℕ, term k s := tsum_le_tsum hstep
    _ = ∑' s : ℕ, ∑' k : ℕ, term k s := tsum_comm
    _ = ENNReal.ofReal ((B : ℝ) * (1 - r)⁻¹ * (2 : ℝ) ^ δ * c2) * lmoSeminorm g *
          ENNReal.ofReal (∑' s : ℕ, ((2 : ℝ) ^ ((s + 1 : ℝ) * δ) *
            cubeLogDist (Q.dilate (2 ^ (s + 2)) (by positivity)))⁻¹) := by
        simp_rw [hinner]
        rw [ENNReal.tsum_mul_left,
          ENNReal.ofReal_tsum_of_nonneg
            (fun s ↦ inv_nonneg.2 (mul_nonneg (Real.rpow_nonneg zero_le_two _)
              (cubeLogDist_pos _).le)) hsumm_w]
    _ ≤ ENNReal.ofReal ((B : ℝ) * (1 - r)⁻¹ * (2 : ℝ) ^ δ * c2) * lmoSeminorm g *
          ENNReal.ofReal (C100 / cubeLogDist Q) := by
        gcongr; exact h100 Q
    _ = ENNReal.ofReal K2 * lmoSeminorm g / ENNReal.ofReal (cubeLogDist Q) := by
        rw [ENNReal.ofReal_div_of_pos hQ_pos, mul_div_assoc', mul_right_comm _ (lmoSeminorm g),
          ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ((K2.toNNReal + 1 : ℝ≥0) : ℝ≥0∞) * lmoSeminorm g / ENNReal.ofReal (cubeLogDist Q) := by
        gcongr
        rw [← ENNReal.ofReal_coe_nnreal]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : K2 ≤ (K2.toNNReal : ℝ) := Real.le_coe_toNNReal K2
        push_cast; linarith

/-- **Cube $L^1$ average bound for $T_Q(g - g_{2Q})$ in terms of $\|g\|_{\mathrm{LMO}} / L(Q)$
(`main.tex` §4.1, lines 630–674)**: combines the localized $L^2$ oscillation estimate for $I'_1$
and dyadic summation weight `\label{100}` for $I'_2$. -/
theorem exists_setLAverage_localCZBoundedSubAvg_le_div_cubeLogDist {d : ℕ}
    {T : L2Space d →L[ℝ] L2Space d} {K : RSpace d → RSpace d → ℝ} (hT : IsVasinCZOperator T K) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ {g : RSpace d → ℝ}, LocallyIntegrable g volume → ∀ Q : Cube d,
      ⨍⁻ x in Q.toSet, ‖localCZBoundedSubAvg T K Q g x‖ₑ ∂volume ≤
        C * lmoSeminorm g / ENNReal.ofReal (cubeLogDist Q) := by
  rcases hT with ⟨⟨C₀, C₁, δ, hK⟩, _⟩
  obtain ⟨M_lmo, _, hlmo_tail⟩ :=
    exists_setLIntegral_enorm_sub_center_mul_sub_cubeAvg_le_div_cubeLogDist hK
  obtain ⟨C_L2, _, hL2⟩ := exists_l2_osc_dilate_two_le_div_cubeLogDist (d := d)
  let C_op : ℝ≥0 := ‖T‖₊ * C_L2 * ((2 : ℝ) ^ ((d : ℝ) / 2)).toNNReal + M_lmo
  refine ⟨C_op + 1, add_pos_of_nonneg_of_pos zero_le zero_lt_one, fun {g} hg Q ↦ ?_⟩
  rcases eq_or_ne (lmoSeminorm g) ∞ with htop | hfin
  · have hpos : (0 : ℝ≥0∞) < ((C_op + 1 : ℝ≥0) : ℝ≥0∞) :=
      ENNReal.coe_pos.2 (add_pos_of_nonneg_of_pos zero_le zero_lt_one)
    rw [htop, ENNReal.mul_top hpos.ne', ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top]
    exact le_top
  have hg_bmo : MemCubeBMO g := MemLMO.memCubeBMO ⟨hg, hfin.lt_top⟩
  set Q₂ := Q.dilate 2 two_pos
  let h : RSpace d → ℝ := fun y ↦ g y - cubeAvg g Q₂
  have hh2 : MemLp h 2 (volume.restrict Q₂.toSet) :=
    (hg_bmo.sub (memCubeBMO_const _)).memLp_two_restrict Q₂
  have havg_tail : ⨍⁻ x in Q.toSet, ‖localCZTail K Q h x‖ₑ ∂volume ≤
      M_lmo * lmoSeminorm g / ENNReal.ofReal (cubeLogDist Q) := by
    rw [setLAverage_eq, ENNReal.div_le_iff Q.volume_toSet_ne_zero Q.volume_toSet_ne_top]
    have hpt : ∀ x ∈ Q.toSet, ‖localCZTail K Q h x‖ₑ ≤
        M_lmo * lmoSeminorm g / ENNReal.ofReal (cubeLogDist Q) := fun x hx ↦
      ((eNorm_integral_le_lintegral_eNorm _).trans_eq
        (lintegral_congr fun y ↦ eNorm_mul _ _)).trans (hlmo_tail hg Q hx)
    exact (setLIntegral_mono' Q.measurableSet_toSet hpt).trans_eq (setLIntegral_const _ _)
  have hnorm_h : eLpNorm h 2 (volume.restrict Q₂.toSet) =
      (volume Q₂.toSet) ^ ((1 : ℝ) / 2) *
        (⨍⁻ y in Q₂.toSet, ‖h y‖ₑ ^ (2 : ℝ) ∂volume) ^ ((1 : ℝ) / 2) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hh2.aestronglyMeasurable, ENNReal.toReal_ofNat, setLAverage_eq,
      ENNReal.div_rpow_of_nonneg _ _ (by positivity)]
    exact (ENNReal.mul_div_cancel
      (ENNReal.rpow_pos (pos_iff_ne_zero.2 Q₂.volume_toSet_ne_zero)
        Q₂.volume_toSet_ne_top).ne'
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) Q₂.volume_toSet_ne_top).ne).symm
  have hl2_osc : eLpNorm h 2 (volume.restrict Q₂.toSet) ≤
      (ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) / 2)) * (volume Q.toSet) ^ ((1 : ℝ) / 2)) *
        (C_L2 * lmoSeminorm g / ENNReal.ofReal (cubeLogDist Q)) := by
    rw [hnorm_h, enorm_volume_dilate_two_rpow_half Q]
    gcongr; exact hL2 hg Q
  calc ⨍⁻ x in Q.toSet, ‖localCZBoundedSubAvg T K Q g x‖ₑ ∂volume
      ≤ (volume Q.toSet) ^ (-(1 : ℝ) / 2) *
          (‖T‖ₑ * ((ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) / 2)) *
            (volume Q.toSet) ^ ((1 : ℝ) / 2)) *
            (C_L2 * lmoSeminorm g / ENNReal.ofReal (cubeLogDist Q)))) +
          M_lmo * lmoSeminorm g / ENNReal.ofReal (cubeLogDist Q) :=
        (setLAverage_localCZBounded_le T K Q hh2).trans (by gcongr)
    _ = ((‖T‖₊ * C_L2 * ((2 : ℝ) ^ ((d : ℝ) / 2)).toNNReal : ℝ≥0) : ℝ≥0∞) *
          (lmoSeminorm g / ENNReal.ofReal (cubeLogDist Q)) +
          (M_lmo : ℝ≥0∞) * (lmoSeminorm g / ENNReal.ofReal (cubeLogDist Q)) := by
        rw [mul_div_assoc' (M_lmo : ℝ≥0∞) _ _]
        congr 1
        calc (volume Q.toSet) ^ (-(1 : ℝ) / 2) *
              (‖T‖ₑ * ((ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) / 2)) *
                (volume Q.toSet) ^ ((1 : ℝ) / 2)) *
                (C_L2 * lmoSeminorm g / ENNReal.ofReal (cubeLogDist Q))))
            = ‖T‖ₑ * C_L2 * ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) / 2)) *
                ((volume Q.toSet) ^ (-(1 : ℝ) / 2) * (volume Q.toSet) ^ ((1 : ℝ) / 2)) *
                (lmoSeminorm g / ENNReal.ofReal (cubeLogDist Q)) := by
                simp only [div_eq_mul_inv]; ring
          _ = _ := by
              rw [← ENNReal.rpow_add _ _ Q.volume_toSet_ne_zero Q.volume_toSet_ne_top,
                show -(1 : ℝ) / 2 + (1 : ℝ) / 2 = 0 by ring, ENNReal.rpow_zero, mul_one,
                eNorm_eq_nnNorm, ofReal_two_rpow_half_eq_nnreal, ENNReal.coe_mul, ENNReal.coe_mul]
    _ ≤ ((C_op + 1 : ℝ≥0) : ℝ≥0∞) * lmoSeminorm g / ENNReal.ofReal (cubeLogDist Q) := by
        rw [← add_mul, ← ENNReal.coe_add, ← mul_div_assoc']
        change (C_op : ℝ≥0∞) * (lmoSeminorm g / ENNReal.ofReal (cubeLogDist Q)) ≤ _
        gcongr; exact le_self_add

/-- **$I'_1 + I'_2$ oscillation estimate (`main.tex` §4.1, lines 630–682)**: there exists
`C : ℝ≥0` (`0 < C`) independent of `g` and `Q` such that
`cubeOsc (localCZBoundedSubAvg T K Q g) Q ≤ C * lmoSeminorm g / ENNReal.ofReal (cubeLogDist Q)`. -/
theorem exists_cubeOsc_localCZBoundedSubAvg_le_div_cubeLogDist {d : ℕ}
    {T : L2Space d →L[ℝ] L2Space d} {K : RSpace d → RSpace d → ℝ} (hT : IsVasinCZOperator T K) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ {g : RSpace d → ℝ}, LocallyIntegrable g volume → ∀ Q : Cube d,
      cubeOsc (localCZBoundedSubAvg T K Q g) Q ≤
        C * lmoSeminorm g / ENNReal.ofReal (cubeLogDist Q) := by
  obtain ⟨C, hC, havg⟩ := exists_setLAverage_localCZBoundedSubAvg_le_div_cubeLogDist hT
  exact ⟨C, hC, fun {g} hg Q ↦ (cubeOsc_le _ Q 0).trans (by simpa only [sub_zero] using havg hg Q)⟩

/-! ### 2. $\mathcal{C}_A 1 \in \mathrm{LMO}(\mathbb{R})$ and Theorem 1.2 -/

/-- If $A$ is $L$-Lipschitz and $A' \in \mathrm{LMO}(\mathbb{R})$, then
$\mathcal{C}_A 1 \in \mathrm{LMO}(\mathbb{R})$ (`main.tex` §4.1, lines 675–684). -/
theorem memLMO_calderonCommutator1D_const_one (A : ℝ → ℝ) {L : ℝ≥0} (hA : LipschitzWith L A)
    (hA' : MemLMO (fun x : RSpace 1 ↦ deriv A (x 0))) :
    MemLMO (tildeCZOp (calderonCommutator1D A hA) (calderonCommutatorKernel1D A) (fun _ ↦ 1)) := by
  rw [memLMO_tildeCZOp_one_iff (isVasinCZOperator_calderonCommutator1D A hA)]
  obtain ⟨C, _, hosc⟩ :=
    exists_cubeOsc_localCZBoundedSubAvg_le_div_cubeLogDist isVasinCZOperator_hilbert1D
  have hle : ∀ Q : Cube 1,
      ENNReal.ofReal (cubeLogDist Q) *
        cubeOsc (localCZBounded (calderonCommutator1D A hA) (calderonCommutatorKernel1D A) Q
          (fun _ ↦ 1)) Q ≤ C * lmoSeminorm (fun y : RSpace 1 ↦ deriv A (y 0)) := fun Q ↦ by
    rw [cubeOsc_localCZBounded_calderonCommutator1D_const_one_eq A hA Q]
    have hL_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (cubeLogDist Q) :=
      ENNReal.ofReal_pos.2 (cubeLogDist_pos Q)
    calc ENNReal.ofReal (cubeLogDist Q) *
          cubeOsc (localCZBoundedSubAvg hilbert1D hilbertKernel1D Q
            (fun y : RSpace 1 ↦ deriv A (y 0))) Q
        ≤ ENNReal.ofReal (cubeLogDist Q) *
            (C * lmoSeminorm (fun y : RSpace 1 ↦ deriv A (y 0)) /
              ENNReal.ofReal (cubeLogDist Q)) := by gcongr; exact hosc hA'.locallyIntegrable Q
      _ = C * lmoSeminorm (fun y : RSpace 1 ↦ deriv A (y 0)) :=
          ENNReal.mul_div_cancel hL_pos.ne' ENNReal.ofReal_ne_top
  exact (iSup_le hle).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hA'.lmoSeminorm_lt_top)

/-- Raw-kernel counterpart of `memLMO_calderonCommutator1D_const_one`. -/
theorem memLMO_calderonCommutatorRaw1D_const_one (A : ℝ → ℝ) {L : ℝ≥0} (hA : LipschitzWith L A)
    (hA' : MemLMO (fun x : RSpace 1 ↦ deriv A (x 0))) :
    MemLMO (tildeCZOp (calderonCommutatorRaw1D A hA) (calderonCommutatorRawKernel1D A)
      (fun _ ↦ 1)) := by
  have hk : calderonCommutatorRawKernel1D A =
      fun x y ↦ Real.pi * calderonCommutatorKernel1D A x y := by
    ext x y; exact calderonCommutatorRawKernel1D_eq_pi_mul A x y
  rw [calderonCommutatorRaw1D_eq_pi_smul A hA, hk,
    memLMO_tildeCZOp_one_smul_iff (isVasinCZOperator_calderonCommutator1D A hA) Real.pi_ne_zero]
  exact memLMO_calderonCommutator1D_const_one A hA hA'

/-- **Theorem 1.2 (`\label{t_com}`, `main.tex` lines 220–222 and 575–723)**:
if $A \in \mathrm{Lip}_1(\mathbb{R})$ satisfies $A' \in \mathrm{LMO}(\mathbb{R})$, then the
$\pi^{-1}$-normalized first Calderón commutator $\mathcal{C}_A$ is bounded from normed
$\mathrm{BMO}(\mathbb{R})$ to homogeneous $\mathrm{BMO}(\mathbb{R})$. -/
theorem theorem_1_2_calderonCommutator1D (A : ℝ → ℝ) {L : ℝ≥0} (hA : LipschitzWith L A)
    (hA' : MemLMO (fun x : RSpace 1 ↦ deriv A (x 0))) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ {f : RSpace 1 → ℝ}, MemCubeBMO f →
      opBMOSeminorm (calderonCommutator1D A hA) (calderonCommutatorKernel1D A) f ≤
        C * cubeBMONorm f :=
  (tlTheorem_i_iff_ii (isVasinCZOperator_calderonCommutator1D A hA)).2
    (memLMO_calderonCommutator1D_const_one A hA hA')

/-- **Theorem 1.2 (`\label{t_com}`, normed $\mathrm{BMO}(\mathbb{R})$ boundedness)**:
if $A \in \mathrm{Lip}_1(\mathbb{R})$ satisfies $A' \in \mathrm{LMO}(\mathbb{R})$, then the global
extension $\widetilde{\mathcal{C}}_A$ maps normed $\mathrm{BMO}(\mathbb{R})$ boundedly into
itself (`corollary_2_2_tfae` / `exists_cubeBMONorm_tildeCZOp_le_of_memLMO`). -/
theorem theorem_1_2_calderonCommutator1D_normedBMO (A : ℝ → ℝ) {L : ℝ≥0} (hA : LipschitzWith L A)
    (hA' : MemLMO (fun x : RSpace 1 ↦ deriv A (x 0))) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ {f : RSpace 1 → ℝ}, MemCubeBMO f →
      MemCubeBMO (tildeCZOp (calderonCommutator1D A hA) (calderonCommutatorKernel1D A) f) ∧
        cubeBMONorm (tildeCZOp (calderonCommutator1D A hA) (calderonCommutatorKernel1D A) f) ≤
          C * cubeBMONorm f :=
  exists_cubeBMONorm_tildeCZOp_le_of_memLMO
    (isVasinCZOperator_calderonCommutator1D A hA)
    (memLMO_calderonCommutator1D_const_one A hA hA')

/-- Bounded linear operator realization of Theorem 1.2 on the Banach space `NormedBMO 1`
(via Corollary 2.2 and `tildeCZOpCLM`). -/
noncomputable def calderonCommutator1D_normedBMO_clm (A : ℝ → ℝ) {L : ℝ≥0}
    (hA : LipschitzWith L A) (hA' : MemLMO (fun x : RSpace 1 ↦ deriv A (x 0))) :
    NormedBMO 1 →L[ℝ] NormedBMO 1 :=
  tildeCZOpCLM (isVasinCZOperator_calderonCommutator1D A hA)
    (memLMO_calderonCommutator1D_const_one A hA hA')

/-- **Theorem 1.2 (`\label{t_com}`, raw kernel normalization)**:
boundedness from normed $\mathrm{BMO}(\mathbb{R})$ to homogeneous $\mathrm{BMO}(\mathbb{R})$
for the unnormalized commutator `calderonCommutatorRaw1D`. -/
theorem theorem_1_2_calderonCommutatorRaw1D (A : ℝ → ℝ) {L : ℝ≥0} (hA : LipschitzWith L A)
    (hA' : MemLMO (fun x : RSpace 1 ↦ deriv A (x 0))) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ {f : RSpace 1 → ℝ}, MemCubeBMO f →
      opBMOSeminorm (calderonCommutatorRaw1D A hA) (calderonCommutatorRawKernel1D A) f ≤
        C * cubeBMONorm f :=
  (tlTheorem_i_iff_ii (isVasinCZOperator_calderonCommutatorRaw1D A hA)).2
    (memLMO_calderonCommutatorRaw1D_const_one A hA hA')

/-- **Theorem 1.2 (`\label{t_com}`, raw kernel normed $\mathrm{BMO}$ boundedness)**:
boundedness of $\widetilde{\mathcal{C}}_A^{\mathrm{raw}}$ on normed $\mathrm{BMO}(\mathbb{R})$. -/
theorem theorem_1_2_calderonCommutatorRaw1D_normedBMO (A : ℝ → ℝ) {L : ℝ≥0}
    (hA : LipschitzWith L A) (hA' : MemLMO (fun x : RSpace 1 ↦ deriv A (x 0))) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ {f : RSpace 1 → ℝ}, MemCubeBMO f →
      MemCubeBMO
          (tildeCZOp (calderonCommutatorRaw1D A hA) (calderonCommutatorRawKernel1D A) f) ∧
        cubeBMONorm
            (tildeCZOp (calderonCommutatorRaw1D A hA) (calderonCommutatorRawKernel1D A) f) ≤
          C * cubeBMONorm f :=
  exists_cubeBMONorm_tildeCZOp_le_of_memLMO
    (isVasinCZOperator_calderonCommutatorRaw1D A hA)
    (memLMO_calderonCommutatorRaw1D_const_one A hA hA')

/-- Bounded linear operator realization of raw-kernel Theorem 1.2 on `NormedBMO 1`. -/
noncomputable def calderonCommutatorRaw1D_normedBMO_clm (A : ℝ → ℝ) {L : ℝ≥0}
    (hA : LipschitzWith L A) (hA' : MemLMO (fun x : RSpace 1 ↦ deriv A (x 0))) :
    NormedBMO 1 →L[ℝ] NormedBMO 1 :=
  tildeCZOpCLM (isVasinCZOperator_calderonCommutatorRaw1D A hA)
    (memLMO_calderonCommutatorRaw1D_const_one A hA hA')

/-- Variant of Theorem 1.2 accepting any measurable representative `A' : ℝ → ℝ` agreeing with
`HasDerivAt A (A' y) y` almost everywhere. -/
theorem theorem_1_2_calderonCommutator1D_of_ae_hasDerivAt (A A' : ℝ → ℝ) {L : ℝ≥0}
    (hA : LipschitzWith L A) (hderiv : ∀ᵐ y : ℝ, HasDerivAt A (A' y) y)
    (hA' : MemLMO (fun x : RSpace 1 ↦ A' (x 0))) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ {f : RSpace 1 → ℝ}, MemCubeBMO f →
      opBMOSeminorm (calderonCommutator1D A hA) (calderonCommutatorKernel1D A) f ≤
        C * cubeBMONorm f := by
  have hae : (fun x : RSpace 1 ↦ A' (x 0)) =ᵐ[volume] fun x : RSpace 1 ↦ deriv A (x 0) :=
    (measurePreserving_e1D.quasiMeasurePreserving.ae hderiv).mono fun x hx ↦ hx.deriv.symm
  exact theorem_1_2_calderonCommutator1D A hA (hA'.congr_ae hae)

end Papers.arxiv_2308_10887

end
