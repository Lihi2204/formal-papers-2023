module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geoffrey B. Campbell, "Visible Point Vector
   Partition Identities for Hyperpyramid Lattices", arXiv:2309.16094,
   https://arxiv.org/abs/2309.16094. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_16094.ConeVPV
public import Papers.arxiv_2309_16094.HessenbergExp
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Data.Nat.Totient
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Algebra.InfiniteSum.Field
import Mathlib.Topology.NhdsWithin
import Mathlib.Topology.Order.IntermediateValue

/-!
# Positive-Hyperquadrant Analytic VPV Engine and 2D Extended Triangle Identities

This module provides the principal-branch complex log/power utilities, the general `nD`
Visible Point Vector (VPV) cone product engine (`summable_cone_pow_cpow`,
`hasProd_coneVPV_eq_exp_tsum`, `hasProd_posLePyramid_eq_exp`), and the Section 3 (`2D` extended
triangle) VPV identities, Euler totient limits, and small-parameter specializations from
Geoffrey B. Campbell's *"Visible Point Vector Partition Identities for Hyperpyramid Lattices"*
(`arXiv:2309.16094`), in Lean with standard Lean axioms.

## Main declarations

* **Principal-branch utilities and general `nD` engine**:
  `one_sub_mem_slitPlane_of_norm_lt_one`, `summable_cone_pow_cpow`,
  `hasProd_coneVPV_eq_exp_tsum`, `hasProd_posLePyramid_eq_exp`.
* **Section 3 (`2D` extended triangle VPV identities)**:
  `hasProd_posLe2D_of_norm_mul_lt_one`, `tprod_posLe2D_of_norm_mul_lt_one`,
  `tprod_posLe2D_eq_exp`, `hasProd_posLe2D_inv_pow_inv`, `tprod_posLe2D_inv_pow_inv`,
  `hasProd_posLe2D_one_sub_pow_inv`, `tprod_posLe2D_one_sub_pow_inv`,
  `hasProd_posLe2D_one_add_pow_inv`, `tprod_posLe2D_one_add_pow_inv`,
  `tprod_posLe2D_one_sub_half`, `tprod_posLe2D_one_add_half`,
  `tprod_posStrict2D_one_sub_two`, `tprod_posStrict2D_one_add_two`,
  `tendsto_posLe2D_one_sub_at_one`, `tendsto_posLe2D_one_add_at_one`,
  `hasProd_one_sub_pow_totient_div`, `tprod_one_sub_pow_totient_div`,
  `hasProd_one_add_pow_totient_div`, `tprod_one_add_pow_totient_div`,
  `tprod_one_sub_pow_totient_div_eq_tsum_campbellExp`,
  `tprod_one_add_pow_totient_div_eq_tsum_campbellExp`,
  `hasProd_posLe2D_inv_pow_fst_inv`, `tprod_posLe2D_inv_pow_fst_inv`,
  `hasProd_posLe2D_one_sub_pow_fst_inv`, `tprod_posLe2D_one_sub_pow_fst_inv`,
  `tprod_posLe2D_one_add_pow_fst_inv`, `tprod_posLe2D_one_sub_half_z`,
  `tprod_posLe2D_one_add_half_z`.

## Source correspondence

* Section 3 (Theorem 3.1, `\eqref{21.01}`–`\eqref{21.09}` & specializations):
  `tprod_posLe2D_eq_exp` through `tprod_posLe2D_one_add_half_z`.

## Formalization Notes

* Section 3 (`\eqref{21.06}`): the source prints `(1 + z^k)^{\varphi(k) z^k / k}` with a stray
  `z^k` in the exponent; the true identity matching the `y → 1` limit of `\eqref{21.04}` and
  `exp (z / (1 - z^2))` has exponent `\varphi(k) / k` (`tprod_one_add_pow_totient_div`).
* Section 3 (`z = 1/2` specialization of `\eqref{21.08}`): the source prints `(1 - y/2)^2 =
  1 - y/4 + y^2/4`, whereas `(1 - y/2)^2 = 1 - y + y^2/4` (`tprod_posLe2D_one_sub_half_z`).
-/

@[expose] public section

namespace Papers.arxiv_2309_16094

open Finset Filter
open scoped BigOperators Nat Topology

/-! ### 1. Principal-branch log/power utilities and general nD VPV product engine -/

section Helpers

/-- Positivity of `Re(1 - w)` when `‖w‖ < 1`. -/
theorem one_sub_re_pos_of_norm_lt_one {w : ℂ} (hw : ‖w‖ < 1) : 0 < (1 - w).re := by
  have hre : w.re ≤ ‖w‖ := Complex.re_le_norm w
  simp only [Complex.sub_re, Complex.one_re]
  linarith

/-- Non-vanishing of `1 - w` when `‖w‖ < 1`. -/
theorem one_sub_ne_zero_of_norm_lt_one {w : ℂ} (hw : ‖w‖ < 1) : (1 - w) ≠ 0 := by
  intro h0
  have hre := one_sub_re_pos_of_norm_lt_one hw
  rw [h0, Complex.zero_re] at hre
  exact lt_irrefl 0 hre

/-- Membership of `1 - w` in `Complex.slitPlane` when `‖w‖ < 1`. -/
theorem one_sub_mem_slitPlane_of_norm_lt_one {w : ℂ} (hw : ‖w‖ < 1) :
    1 - w ∈ Complex.slitPlane :=
  Or.inl (one_sub_re_pos_of_norm_lt_one hw)

/-- Exponential-logarithm identity `exp (log (1 - w) * s) = (1 - w) ^ s` for `‖w‖ < 1`. -/
theorem cexp_log_one_sub_mul {w : ℂ} (hw : ‖w‖ < 1) (s : ℂ) :
    Complex.exp (Complex.log (1 - w) * s) = (1 - w) ^ s :=
  (Complex.cpow_def_of_ne_zero (one_sub_ne_zero_of_norm_lt_one hw) s).symm

/-- Exponential-logarithm identity `exp (-log (1 - w) * s) = ((1 - w)⁻¹) ^ s` for `‖w‖ < 1`. -/
theorem cexp_neg_log_one_sub_mul {w : ℂ} (hw : ‖w‖ < 1) (s : ℂ) :
    Complex.exp (-Complex.log (1 - w) * s) = ((1 - w)⁻¹) ^ s := by
  have hslit := one_sub_mem_slitPlane_of_norm_lt_one hw
  have hne : (1 - w)⁻¹ ≠ 0 := inv_ne_zero (one_sub_ne_zero_of_norm_lt_one hw)
  rw [Complex.cpow_def_of_ne_zero hne, Complex.log_inv _ (Complex.slitPlane_arg_ne_pi hslit)]

/-- `ℕ+`-indexed Taylor series `∑_{h ≥ 1} w^h / h = -log (1 - w)` for `‖w‖ < 1`. -/
theorem hasSum_pnat_pow_div {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun h : ℕ+ ↦ w ^ (h : ℕ) / (h : ℂ)) (-Complex.log (1 - w)) := by
  have hs := Complex.hasSum_taylorSeries_neg_log hw
  have hs' : HasSum (fun n : ℕ ↦ w ^ (n + 1) / ((n + 1 : ℕ) : ℂ)) (-Complex.log (1 - w)) := by
    rw [hasSum_nat_add_iff 1 (f := fun n : ℕ ↦ w ^ n / (n : ℂ)) (g := -Complex.log (1 - w))]
    simpa using hs
  let e : ℕ ≃ ℕ+ := ⟨fun n ↦ ⟨n + 1, Nat.succ_pos n⟩, fun h ↦ h.1 - 1,
    fun _ ↦ rfl, fun h ↦ PNat.eq (Nat.sub_add_cancel h.2)⟩
  have hs'' : HasSum ((fun h : ℕ+ ↦ w ^ (h : ℕ) / (h : ℂ)) ∘ e) (-Complex.log (1 - w)) :=
    hs'.congr_fun fun n ↦ by change w ^ (n + 1) / ((n + 1 : ℕ) : ℂ) = _; rfl
  exact e.hasSum_iff.mp hs''

private lemma log_div_of_re_pos {u v : ℂ} (hu : 0 < u.re) (hv : 0 < v.re) :
    Complex.log (u / v) = Complex.log u - Complex.log v := by
  have hu0 : u ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hu; exact lt_irrefl 0 hu
  have hv0 : v ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hv; exact lt_irrefl 0 hv
  have hu_arg : |u.arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hu)
  have hv_arg : |v.arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hv)
  have hv_pi : v.arg ≠ Real.pi := Complex.slitPlane_arg_ne_pi (Or.inl hv)
  have hinv_arg : v⁻¹.arg = -v.arg := by
    simpa [Complex.log_im] using congrArg Complex.im (Complex.log_inv v hv_pi)
  have hsum : u.arg + v⁻¹.arg ∈ Set.Ioc (-Real.pi) Real.pi := by
    rw [hinv_arg]
    rcases abs_lt.mp hu_arg with ⟨hu1, hu2⟩
    rcases abs_lt.mp hv_arg with ⟨hv1, hv2⟩
    exact ⟨by linarith, by linarith⟩
  rw [div_eq_mul_inv, Complex.log_mul hu0 (inv_ne_zero hv0) hsum,
    Complex.log_inv v hv_pi, sub_eq_add_neg]

/-- Principal-branch complex power of a quotient when both numerator and denominator lie in the
open right half-plane. -/
theorem cpow_div_of_re_pos {u v : ℂ} (hu : 0 < u.re) (hv : 0 < v.re) (s : ℂ) :
    (u / v) ^ s = Complex.exp ((Complex.log u - Complex.log v) * s) := by
  have hu0 : u ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hu; exact lt_irrefl 0 hu
  have hv0 : v ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hv; exact lt_irrefl 0 hv
  rw [Complex.cpow_def_of_ne_zero (div_ne_zero hu0 hv0), log_div_of_re_pos hu hv]

private lemma log_one_add_eq_log_one_sub_sq_sub {u : ℂ} (hu : ‖u‖ < 1) :
    Complex.log (1 + u) = Complex.log (1 - u ^ 2) - Complex.log (1 - u) := by
  have hu1 : ‖-u‖ < 1 := by simpa using hu
  have hre_add : 0 < (1 + u).re := by
    simpa [sub_neg_eq_add] using one_sub_re_pos_of_norm_lt_one hu1
  have hre_sub : 0 < (1 - u).re := one_sub_re_pos_of_norm_lt_one hu
  have hadd0 : (1 + u) ≠ 0 := fun h ↦ by
    rw [h, Complex.zero_re] at hre_add; exact lt_irrefl 0 hre_add
  have hsub0 : (1 - u) ≠ 0 := one_sub_ne_zero_of_norm_lt_one hu
  have ha1 : |(1 - u).arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre_sub)
  have ha2 : |(1 + u).arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre_add)
  have hsum : (1 - u).arg + (1 + u).arg ∈ Set.Ioc (-Real.pi) Real.pi := by
    rcases abs_lt.mp ha1 with ⟨h1, h2⟩
    rcases abs_lt.mp ha2 with ⟨h3, h4⟩
    exact ⟨by linarith, by linarith⟩
  have hmul : 1 - u ^ 2 = (1 - u) * (1 + u) := by ring
  rw [hmul, Complex.log_mul hsub0 hadd0 hsum]
  ring

private lemma one_add_cpow_eq_one_sub_sq_div {u : ℂ} (hu : ‖u‖ < 1) (s : ℂ) :
    (1 + u) ^ s = (1 - u ^ 2) ^ s / (1 - u) ^ s := by
  have hu1 : ‖-u‖ < 1 := by simpa using hu
  have hre_add : 0 < (1 + u).re := by
    simpa [sub_neg_eq_add] using one_sub_re_pos_of_norm_lt_one hu1
  have hadd0 : (1 + u) ≠ 0 := fun h ↦ by
    rw [h, Complex.zero_re] at hre_add; exact lt_irrefl 0 hre_add
  have hu2 : ‖u ^ 2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg u) hu (by decide)
  rw [Complex.cpow_def_of_ne_zero hadd0, log_one_add_eq_log_one_sub_sq_sub hu, sub_mul,
    Complex.exp_sub, cexp_log_one_sub_mul hu2, cexp_log_one_sub_mul hu]

private lemma arg_one_sub_abs_le {u : ℂ} (hu : ‖u‖ < 1) :
    |(1 - u).arg| ≤ ‖u‖ / (1 - ‖u‖) := by
  have hre : 0 < (1 - u).re := one_sub_re_pos_of_norm_lt_one hu
  have hre_lb : 1 - ‖u‖ ≤ (1 - u).re := by
    simp only [Complex.sub_re, Complex.one_re]
    linarith [Complex.re_le_norm u]
  have hlt : |(1 - u).arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
  have harg : (1 - u).arg = Real.arctan ((1 - u).im / (1 - u).re) := by
    rw [← Complex.tan_arg]
    exact (Real.arctan_tan (abs_lt.mp hlt).1 (abs_lt.mp hlt).2).symm
  rw [harg]
  refine (Real.abs_arctan_le_abs).trans ?_
  rw [abs_div, abs_of_pos hre]
  have him : |(1 - u).im| ≤ ‖u‖ := by
    simpa [Complex.sub_im, Complex.one_im, abs_neg] using Complex.abs_im_le_norm u
  exact div_le_div₀ (norm_nonneg u) him (sub_pos.mpr hu) hre_lb

/-- Argument bound `|(log (1 - u)).im| < π / 8` on the disk `‖u‖ ≤ 1 / 4`. -/
theorem abs_im_log_one_sub_lt_pi_div_eight {u : ℂ} (hu : ‖u‖ ≤ 1 / 4) :
    |(Complex.log (1 - u)).im| < Real.pi / 8 := by
  have hu1 : ‖u‖ < 1 := lt_of_le_of_lt hu (by norm_num)
  have hle : ‖u‖ / (1 - ‖u‖) ≤ 1 / 3 := by
    rw [div_le_iff₀ (sub_pos.mpr hu1)]; linarith
  have hpi : (1 : ℝ) / 3 < Real.pi / 8 := by linarith [Real.pi_gt_three]
  simpa only [Complex.log_im] using lt_of_le_of_lt ((arg_one_sub_abs_le hu1).trans hle) hpi

/-- Product norm bound `‖u * v‖ < 1` when `‖u‖ < 1` and `‖v‖ < 1`. -/
theorem norm_mul_lt_one {u v : ℂ} (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) : ‖u * v‖ < 1 := by
  rw [norm_mul]
  calc
    ‖u‖ * ‖v‖ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hu.le (norm_nonneg _)
    _ < 1 := by simpa using hv

end Helpers

section GenericPyramid

/-- Layer sum factorization over `snocEmbedding` boxes. -/
theorem sum_piFinset_snoc_eq {n : ℕ} (s : Finset ℕ) (k : ℕ)
    (u : Fin n → ℕ → ℂ) (v : ℕ → ℂ) :
    (∑ a ∈ (Fintype.piFinset fun _ : Fin n ↦ s).map (snocEmbedding (n := n) k),
        (∏ i : Fin n, u i (a i.castSucc)) * v (a (Fin.last n))) =
      (∏ i : Fin n, ∑ j ∈ s, u i j) * v k := by
  rw [Finset.sum_map]
  have h1 : (∑ f ∈ Fintype.piFinset fun _ : Fin n ↦ s,
        (∏ i : Fin n, u i (snocEmbedding (n := n) k f i.castSucc)) *
          v (snocEmbedding (n := n) k f (Fin.last n))) =
      (∑ f ∈ Fintype.piFinset fun _ : Fin n ↦ s, ∏ i : Fin n, u i (f i)) * v k := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    simp [snocEmbedding_apply, Fin.snoc_castSucc, Fin.snoc_last]
  rw [h1, Finset.prod_univ_sum]

private def coneLayerEquiv {n : ℕ} {C : Set (Fin (n + 1) → ℕ)}
    {layer : ℕ → Finset (Fin (n + 1) → ℕ)}
    (hmem : ∀ k a, a ∈ layer k ↔ a ∈ C ∧ a (Fin.last n) = k)
    (hlast : ∀ a ∈ C, 1 ≤ a (Fin.last n)) :
    {a // a ∈ C} ≃ Σ k : ℕ+, {a // a ∈ layer (k : ℕ)} where
  toFun a := ⟨⟨a.1 (Fin.last n), hlast a.1 a.2⟩, ⟨a.1, (hmem _ _).mpr ⟨a.2, rfl⟩⟩⟩
  invFun p := ⟨p.2.1, ((hmem _ _).mp p.2.2).1⟩
  left_inv _ := Subtype.ext rfl
  right_inv p := by
    obtain ⟨k, ⟨a, ha⟩⟩ := p
    have hk : (⟨a (Fin.last n), hlast a ((hmem _ _).mp ha).1⟩ : ℕ+) = k :=
      PNat.coe_injective ((hmem _ _).mp ha).2
    refine Sigma.ext hk ?_
    rw [Subtype.heq_iff_coe_eq]
    intro x
    simp [hk]

private lemma summable_nat_pow_mul_geom_shift (D : ℕ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Summable fun k : ℕ+ ↦ ((k : ℝ)) ^ D * ρ ^ (k : ℕ) := by
  have hs := summable_norm_pow_mul_geometric_of_norm_lt_one D (r := ρ)
    (by rw [Real.norm_of_nonneg hρ0]; exact hρ1)
  refine (hs.comp_injective PNat.coe_injective).congr fun k ↦ ?_
  dsimp only [Function.comp_apply]
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg hρ0 _))]

private lemma summable_layer_bounded {n : ℕ} {C : Set (Fin (n + 1) → ℕ)}
    {layer : ℕ → Finset (Fin (n + 1) → ℕ)}
    (hmem : ∀ k a, a ∈ layer k ↔ a ∈ C ∧ a (Fin.last n) = k)
    (hlast : ∀ a ∈ C, 1 ≤ a (Fin.last n))
    (hcard : ∀ k : ℕ, 1 ≤ k → #(layer k) ≤ k ^ n)
    {F : (Fin (n + 1) → ℕ) → ℂ} {D : ℕ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hbound : ∀ a ∈ C, ‖F a‖ ≤ (a (Fin.last n) : ℝ) ^ D * ρ ^ a (Fin.last n)) :
    Summable (fun a : {a // a ∈ C} ↦ F a.1) := by
  let e := coneLayerEquiv hmem hlast
  refine e.symm.summable_iff.mp ?_
  refine Summable.of_norm ?_
  rw [summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)]
  refine ⟨fun _ ↦ Summable.of_finite, ?_⟩
  refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    (summable_nat_pow_mul_geom_shift (n + D) hρ0 hρ1)
  rw [tsum_fintype]
  have hsum_eq : (∑ b : ↥(layer (k : ℕ)), ‖((fun a : {a // a ∈ C} ↦ F a.1) ∘ e.symm) ⟨k, b⟩‖) =
      ∑ a ∈ layer (k : ℕ), ‖F a‖ :=
    Finset.sum_coe_sort (layer (k : ℕ)) (fun a ↦ ‖F a‖)
  rw [hsum_eq]
  have hle : ∑ a ∈ layer (k : ℕ), ‖F a‖ ≤
      ∑ _a ∈ layer (k : ℕ), ((k : ℝ) ^ D * ρ ^ (k : ℕ)) :=
    Finset.sum_le_sum fun a ha ↦ by
      have ha_mem := (hmem (k : ℕ) a).mp ha
      simpa [ha_mem.2] using hbound a ha_mem.1
  refine hle.trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hck : (#(layer (k : ℕ)) : ℝ) ≤ (k : ℝ) ^ n := by exact_mod_cast hcard (k : ℕ) k.2
  calc
    (#(layer (k : ℕ)) : ℝ) * ((k : ℝ) ^ D * ρ ^ (k : ℕ))
        ≤ (k : ℝ) ^ n * ((k : ℝ) ^ D * ρ ^ (k : ℕ)) :=
          mul_le_mul_of_nonneg_right hck (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
            (pow_nonneg hρ0 _))
    _ = (k : ℝ) ^ (n + D) * ρ ^ (k : ℕ) := by rw [pow_add, mul_assoc]

/-- Decomposition of a summable cone sum into `ℕ+`-indexed finite layer sums. -/
theorem tsum_cone_eq_tsum_layer {n : ℕ} {C : Set (Fin (n + 1) → ℕ)}
    {layer : ℕ → Finset (Fin (n + 1) → ℕ)}
    (hmem : ∀ k a, a ∈ layer k ↔ a ∈ C ∧ a (Fin.last n) = k)
    (hlast : ∀ a ∈ C, 1 ≤ a (Fin.last n))
    {F : (Fin (n + 1) → ℕ) → ℂ} (hF : Summable (fun a : {a // a ∈ C} ↦ F a.1)) :
    (∑' a : {a // a ∈ C}, F a.1) = ∑' k : ℕ+, ∑ a ∈ layer (k : ℕ), F a := by
  let e := coneLayerEquiv hmem hlast
  have hF' : Summable (fun p : Σ k : ℕ+, {a // a ∈ layer (k : ℕ)} ↦ F p.2.1) :=
    e.symm.summable_iff.mpr hF
  have hrew : (∑' p : Σ k : ℕ+, {a // a ∈ layer (k : ℕ)}, F (e.symm p).1) =
      ∑' p : Σ k : ℕ+, {a // a ∈ layer (k : ℕ)}, F p.2.1 := rfl
  rw [← e.symm.tsum_eq, hrew, hF'.tsum_sigma' (fun _ ↦ Summable.of_finite)]
  refine tsum_congr fun k ↦ ?_
  rw [tsum_fintype, Finset.sum_coe_sort (layer (k : ℕ))]

private lemma norm_cone_pow_cpow_le {n : ℕ} {C : Set (Fin (n + 1) → ℕ)}
    (hle_last : ∀ a ∈ C, ∀ i : Fin n, a i.castSucc ≤ a (Fin.last n))
    (hlast : ∀ a ∈ C, 1 ≤ a (Fin.last n))
    (x b : Fin (n + 1) → ℂ) (a : Fin (n + 1) → ℕ) (ha : a ∈ C) :
    ‖(∏ i : Fin (n + 1), (if a i = 0 then (1 : ℂ) else (a i : ℂ) ^ (-b i))) *
        ∏ i : Fin (n + 1), x i ^ a i‖ ≤
      (a (Fin.last n) : ℝ) ^ (∑ i : Fin (n + 1), Nat.ceil (max 0 (-b i).re)) *
        ((∏ i : Fin n, max (1 : ℝ) ‖x i.castSucc‖) * ‖x (Fin.last n)‖) ^ a (Fin.last n) := by
  have hnorm_cpow : ‖∏ i : Fin (n + 1), if a i = 0 then (1 : ℂ) else (a i : ℂ) ^ (-b i)‖ ≤
      (a (Fin.last n) : ℝ) ^ (∑ i : Fin (n + 1), Nat.ceil (max 0 (-b i).re)) := by
    rw [norm_prod]
    have hprod_le : (∏ i : Fin (n + 1),
        ‖if a i = 0 then (1 : ℂ) else (a i : ℂ) ^ (-b i)‖) ≤
        ∏ i : Fin (n + 1), (a (Fin.last n) : ℝ) ^ Nat.ceil (max 0 (-b i).re) := by
      refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
      have halast : (1 : ℝ) ≤ (a (Fin.last n) : ℝ) := by exact_mod_cast hlast a ha
      split_ifs with hai0
      · simp only [norm_one]; exact one_le_pow₀ halast
      · have hai_pos : 0 < a i := Nat.pos_of_ne_zero hai0
        have hai1 : (1 : ℝ) ≤ (a i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hai_pos
        have haile : (a i : ℝ) ≤ (a (Fin.last n) : ℝ) := by
          cases i using Fin.lastCases with
          | last => exact le_rfl
          | cast j => exact_mod_cast hle_last a ha j
        rw [show (a i : ℂ) = (((a i : ℝ)) : ℂ) by simp,
          Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hai_pos)]
        have hexp : (-b i).re ≤ (Nat.ceil (max 0 (-b i).re) : ℝ) :=
          (le_max_right 0 _).trans (Nat.le_ceil _)
        calc
          (a i : ℝ) ^ (-b i).re
              ≤ (a i : ℝ) ^ (Nat.ceil (max 0 (-b i).re) : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hai1 hexp
          _ = (a i : ℝ) ^ Nat.ceil (max 0 (-b i).re) := Real.rpow_natCast _ _
          _ ≤ (a (Fin.last n) : ℝ) ^ Nat.ceil (max 0 (-b i).re) :=
                pow_le_pow_left₀ (Nat.cast_nonneg _) haile _
    exact hprod_le.trans (by rw [Finset.prod_pow_eq_pow_sum])
  have hnorm_pow : ‖∏ i : Fin (n + 1), x i ^ a i‖ ≤
      ((∏ i : Fin n, max (1 : ℝ) ‖x i.castSucc‖) * ‖x (Fin.last n)‖) ^ a (Fin.last n) := by
    rw [norm_prod, Fin.prod_univ_castSucc]
    have hinit : (∏ i : Fin n, ‖x i.castSucc ^ a i.castSucc‖) ≤
        (∏ i : Fin n, max (1 : ℝ) ‖x i.castSucc‖) ^ a (Fin.last n) := by
      rw [← Finset.prod_pow]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
      rw [norm_pow]
      exact (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _).trans
        (pow_le_pow_right₀ (le_max_left _ _) (hle_last a ha i))
    have hlast_norm : ‖x (Fin.last n) ^ a (Fin.last n)‖ = ‖x (Fin.last n)‖ ^ a (Fin.last n) :=
      norm_pow _ _
    rw [hlast_norm]
    exact (mul_le_mul_of_nonneg_right hinit (pow_nonneg (norm_nonneg _) _)).trans_eq
      (mul_pow (∏ i : Fin n, max (1 : ℝ) ‖x i.castSucc‖) ‖x (Fin.last n)‖ (a (Fin.last n))).symm
  rw [norm_mul]
  exact mul_le_mul hnorm_cpow hnorm_pow (norm_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)

/-- Summability of weighted monomial terms `∏ i, x i ^ a i * (∏ i, (if a i = 0 then 1 else
(a i : ℂ) ^ (-b i)))` on any cone `C ⊆ (Fin (n + 1) → ℕ)` lying in `{a | 1 ≤ a_n}` with
`a_i ≤ a_n`, under the sharp growth condition `(∏ i : Fin n, max 1 ‖x i.castSucc‖) * ‖x_n‖ < 1`.
-/
theorem summable_cone_pow_cpow {n : ℕ} {C : Set (Fin (n + 1) → ℕ)}
    {layer : ℕ → Finset (Fin (n + 1) → ℕ)}
    (hmem : ∀ k a, a ∈ layer k ↔ a ∈ C ∧ a (Fin.last n) = k)
    (hle_last : ∀ a ∈ C, ∀ i : Fin n, a i.castSucc ≤ a (Fin.last n))
    (hlast : ∀ a ∈ C, 1 ≤ a (Fin.last n))
    (hcard : ∀ k : ℕ, 1 ≤ k → #(layer k) ≤ k ^ n)
    (x b : Fin (n + 1) → ℂ)
    (hρ : (∏ i : Fin n, max (1 : ℝ) ‖x i.castSucc‖) * ‖x (Fin.last n)‖ < 1) :
    Summable (fun a : {a // a ∈ C} ↦
      (∏ i : Fin (n + 1), (if a.1 i = 0 then 1 else (a.1 i : ℂ) ^ (-b i))) *
        ∏ i : Fin (n + 1), x i ^ a.1 i) :=
  summable_layer_bounded hmem hlast hcard
    (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ le_trans zero_le_one (le_max_left _ _))
      (norm_nonneg _))
    hρ (fun a ha ↦ norm_cone_pow_cpow_le hle_last hlast x b a ha)

/-- **General `nD` VPV infinite-product theorem** on any positively scale-invariant cone
`C ⊆ (Fin (n + 1) → ℕ)` avoiding `0`: when `w` is homogeneous of degree `-1` along VPV rays,
`‖∏ i, x i ^ v i‖ < 1` on `C`, and the cone sum `∑ a ∈ C, w a * ∏ i, x i ^ a i` is summable,
the product over VPVs in `C` equals `exp (∑' a : C, w a * ∏ i, x i ^ a i)`. -/
theorem hasProd_coneVPV_eq_exp_tsum {n : ℕ} {C : Set (Fin (n + 1) → ℕ)}
    (hC : IsNatPosScaleInvariant C) (h0 : (0 : Fin (n + 1) → ℕ) ∉ C)
    {x : Fin (n + 1) → ℂ} {w : (Fin (n + 1) → ℕ) → ℂ}
    (hmon_lt : ∀ v : Fin (n + 1) → ℕ, v ∈ C → ‖∏ i, x i ^ v i‖ < 1)
    (hw_hom : ∀ (v : Fin (n + 1) → ℕ), v ∈ C → IsNatVPV v → ∀ h : ℕ+,
      w (fun i ↦ (h : ℕ) * v i) = (h : ℂ)⁻¹ * w v)
    (hsumm : Summable fun a : {a // a ∈ C} ↦ w a.1 * ∏ i, x i ^ a.1 i) :
    HasProd (fun v : {v : Fin (n + 1) → ℕ // v ∈ C ∧ IsNatVPV v} ↦
        ((1 - ∏ i, x i ^ v.1 i)⁻¹) ^ (w v.1))
      (Complex.exp (∑' a : {a // a ∈ C}, w a.1 * ∏ i, x i ^ a.1 i)) := by
  let eC : {a : Fin (n + 1) → ℕ // a ∈ C ∧ a ≠ 0} ≃ {a : Fin (n + 1) → ℕ // a ∈ C} :=
    ⟨fun a ↦ ⟨a.1, a.2.1⟩, fun a ↦ ⟨a.1, a.2, fun ha0 ↦ h0 (ha0 ▸ a.2)⟩,
      fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩
  let eH : {h : ℕ // 1 ≤ h} ≃ ℕ+ := ⟨fun h ↦ ⟨h.1, h.2⟩, fun h ↦ ⟨h.1, h.2⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩
  let e : {a : Fin (n + 1) → ℕ // a ∈ C} ≃
      {v : Fin (n + 1) → ℕ // v ∈ C ∧ IsNatVPV v} × ℕ+ :=
    eC.symm.trans ((natConeFactorEquiv hC).trans (Equiv.prodCongr (Equiv.refl _) eH))
  have he_symm : ∀ p : {v : Fin (n + 1) → ℕ // v ∈ C ∧ IsNatVPV v} × ℕ+,
      (e.symm p).1 = fun i ↦ (p.2 : ℕ) * p.1.1 i := fun p ↦ rfl
  have hsumm'' : Summable (fun p : {v : Fin (n + 1) → ℕ // v ∈ C ∧ IsNatVPV v} × ℕ+ ↦
      w p.1.1 * ((∏ i, x i ^ p.1.1 i) ^ (p.2 : ℕ) / (p.2 : ℂ))) := by
    refine (e.symm.summable_iff.mpr hsumm).congr fun p ↦ ?_
    dsimp only [Function.comp_apply]
    rw [he_symm p, hw_hom p.1.1 p.1.2.1 p.1.2.2 p.2]
    have hpow : (∏ i, x i ^ ((p.2 : ℕ) * p.1.1 i)) = (∏ i, x i ^ p.1.1 i) ^ (p.2 : ℕ) := by
      simp_rw [mul_comm (p.2 : ℕ) _, pow_mul, ← Finset.prod_pow]
    rw [hpow]
    ring
  have hsum_eq : (∑' a : {a // a ∈ C}, w a.1 * ∏ i, x i ^ a.1 i) =
      ∑' v : {v // v ∈ C ∧ IsNatVPV v}, w v.1 * (-Complex.log (1 - ∏ i, x i ^ v.1 i)) := by
    rw [← e.symm.tsum_eq]
    have hrew : (∑' p : {v : Fin (n + 1) → ℕ // v ∈ C ∧ IsNatVPV v} × ℕ+,
        w (e.symm p).1 * ∏ i, x i ^ (e.symm p).1 i) =
        ∑' p : {v : Fin (n + 1) → ℕ // v ∈ C ∧ IsNatVPV v} × ℕ+,
          w p.1.1 * ((∏ i, x i ^ p.1.1 i) ^ (p.2 : ℕ) / (p.2 : ℂ)) := by
      refine tsum_congr fun p ↦ ?_
      rw [he_symm p, hw_hom p.1.1 p.1.2.1 p.1.2.2 p.2]
      have hpow : (∏ i, x i ^ ((p.2 : ℕ) * p.1.1 i)) = (∏ i, x i ^ p.1.1 i) ^ (p.2 : ℕ) := by
        simp_rw [mul_comm (p.2 : ℕ) _, pow_mul, ← Finset.prod_pow]
      rw [hpow]
      ring
    rw [hrew, hsumm''.tsum_prod' (fun v ↦ hsumm''.prod_factor v)]
    refine tsum_congr fun v ↦ ?_
    dsimp only
    rw [tsum_mul_left, (hasSum_pnat_pow_div (hmon_lt v.1 v.2.1)).tsum_eq]
  have hsumm_v : Summable fun v : {v // v ∈ C ∧ IsNatVPV v} ↦
      w v.1 * (-Complex.log (1 - ∏ i, x i ^ v.1 i)) := by
    refine hsumm''.prod.congr fun v ↦ ?_
    dsimp only
    rw [tsum_mul_left, (hasSum_pnat_pow_div (hmon_lt v.1 v.2.1)).tsum_eq]
  rw [hsum_eq]
  refine hsumm_v.hasSum.cexp.congr_fun fun v ↦ ?_
  dsimp only [Function.comp_apply]
  rw [mul_comm, cexp_neg_log_one_sub_mul (hmon_lt v.1 v.2.1)]

/-- Sharp polydisk monomial norm bound `‖∏ i, x i ^ a i‖ < 1` on pyramid cones. -/
theorem norm_prod_le_of_rho {n : ℕ} (x : Fin (n + 1) → ℂ)
    (hρ : (∏ i : Fin n, max (1 : ℝ) ‖x i.castSucc‖) * ‖x (Fin.last n)‖ < 1)
    {a : Fin (n + 1) → ℕ} (hle : ∀ i : Fin n, a i.castSucc ≤ a (Fin.last n))
    (hlast : 1 ≤ a (Fin.last n)) :
    ‖∏ i : Fin (n + 1), x i ^ a i‖ < 1 := by
  let ρ : ℝ := (∏ i : Fin n, max (1 : ℝ) ‖x i.castSucc‖) * ‖x (Fin.last n)‖
  have hρ0 : 0 ≤ ρ := mul_nonneg
    (Finset.prod_nonneg fun _ _ ↦ le_trans zero_le_one (le_max_left _ _)) (norm_nonneg _)
  have hle_ρ : ‖∏ i : Fin (n + 1), x i ^ a i‖ ≤ ρ ^ a (Fin.last n) := by
    rw [norm_prod, Fin.prod_univ_castSucc]
    have hinit : (∏ i : Fin n, ‖x i.castSucc ^ a i.castSucc‖) ≤
        (∏ i : Fin n, max (1 : ℝ) ‖x i.castSucc‖) ^ a (Fin.last n) := by
      rw [← Finset.prod_pow]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
      rw [norm_pow]
      calc
        ‖x i.castSucc‖ ^ a i.castSucc
            ≤ (max (1 : ℝ) ‖x i.castSucc‖) ^ a i.castSucc :=
              pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _
        _ ≤ (max (1 : ℝ) ‖x i.castSucc‖) ^ a (Fin.last n) :=
              pow_le_pow_right₀ (le_max_left _ _) (hle i)
    rw [norm_pow]
    calc
      (∏ i : Fin n, ‖x i.castSucc ^ a i.castSucc‖) * ‖x (Fin.last n)‖ ^ a (Fin.last n)
          ≤ (∏ i : Fin n, max (1 : ℝ) ‖x i.castSucc‖) ^ a (Fin.last n) *
              ‖x (Fin.last n)‖ ^ a (Fin.last n) :=
            mul_le_mul_of_nonneg_right hinit (pow_nonneg (norm_nonneg _) _)
      _ = ρ ^ a (Fin.last n) := by rw [← mul_pow]
  exact lt_of_le_of_lt hle_ρ (pow_lt_one₀ hρ0 hρ (Nat.ne_of_gt hlast))

/-- Degree `-1` homogeneity of `(∏ i, (v i : ℂ) ^ b i)⁻¹` along positive scalar multiples when
`∑ i, b i = 1`. -/
theorem cpow_weight_hom {n : ℕ} (b : Fin (n + 1) → ℂ) (hb : ∑ i, b i = 1)
    (h : ℕ+) (v : Fin (n + 1) → ℕ) :
    (∏ i : Fin (n + 1), (((h : ℕ) * v i : ℕ) : ℂ) ^ b i)⁻¹ =
      (h : ℂ)⁻¹ * (∏ i : Fin (n + 1), (v i : ℂ) ^ b i)⁻¹ := by
  have hh0 : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr h.ne_zero
  have hmul : (∏ i : Fin (n + 1), (((h : ℕ) * v i : ℕ) : ℂ) ^ b i) =
      (h : ℂ) * ∏ i : Fin (n + 1), (v i : ℂ) ^ b i := by
    have hsplit : (∏ i : Fin (n + 1), (((h : ℕ) * v i : ℕ) : ℂ) ^ b i) =
        ∏ i : Fin (n + 1), ((h : ℂ) ^ b i * (v i : ℂ) ^ b i) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Nat.cast_mul, show ((h : ℕ) : ℂ) = (((h : ℕ) : ℝ) : ℂ) by simp,
        show ((v i : ℕ) : ℂ) = (((v i : ℕ) : ℝ) : ℂ) by simp,
        Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _) (b i)]
    have hpow_sum : ∀ s : Finset (Fin (n + 1)),
        (∏ i ∈ s, (h : ℂ) ^ b i) = (h : ℂ) ^ (∑ i ∈ s, b i) := fun s ↦ by
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, Complex.cpow_add _ _ hh0, ih]
    rw [hsplit, Finset.prod_mul_distrib, hpow_sum Finset.univ, hb, Complex.cpow_one]
  rw [hmul, mul_inv]

private lemma summable_posLePyramid_cpow {n : ℕ} {x b : Fin (n + 1) → ℂ}
    (hρ : (∏ i : Fin n, max (1 : ℝ) ‖x i.castSucc‖) * ‖x (Fin.last n)‖ < 1) :
    Summable fun v : {v : Fin (n + 1) → ℕ // v ∈ PosLePyramid n} ↦
      (∏ i, (v.1 i : ℂ) ^ b i)⁻¹ * ∏ i, x i ^ v.1 i := by
  have hs0 := summable_cone_pow_cpow (C := PosLePyramid n) (layer := posLeLayer n)
    (fun k v ↦ mem_posLeLayer) (fun v hv i ↦ hv.2 i) (fun v hv ↦ hv.1 (Fin.last n))
    (fun k hk ↦ by rw [card_posLeLayer n hk]) x b hρ
  refine hs0.congr fun v ↦ ?_
  have hprod_if : (∏ i : Fin (n + 1), if v.1 i = 0 then (1 : ℂ) else (v.1 i : ℂ) ^ (-b i)) =
      (∏ i : Fin (n + 1), (v.1 i : ℂ) ^ b i)⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [ite_eq_right (fun h0 ↦ absurd (v.2.1 i) (by omega)), Complex.cpow_neg]
  rw [hprod_if]

private lemma tsum_posLePyramid_eq_layer {n : ℕ} {x b : Fin (n + 1) → ℂ}
    (hsumm : Summable fun v : {v : Fin (n + 1) → ℕ // v ∈ PosLePyramid n} ↦
      (∏ i, (v.1 i : ℂ) ^ b i)⁻¹ * ∏ i, x i ^ v.1 i) :
    (∑' v : {v : Fin (n + 1) → ℕ // v ∈ PosLePyramid n},
      (∏ i, (v.1 i : ℂ) ^ b i)⁻¹ * ∏ i, x i ^ v.1 i) =
    ∑' k : ℕ+,
      (∏ i : Fin n, ∑ j ∈ Finset.Icc 1 (k : ℕ), x i.castSucc ^ j / (j : ℂ) ^ b i.castSucc) *
        x (Fin.last n) ^ (k : ℕ) / (k : ℂ) ^ b (Fin.last n) := by
  refine (tsum_cone_eq_tsum_layer (C := PosLePyramid n) (layer := posLeLayer n)
    (F := fun v ↦ (∏ i, (v i : ℂ) ^ b i)⁻¹ * ∏ i, x i ^ v i)
    (fun _ _ ↦ mem_posLeLayer) (fun _ hv ↦ hv.1 (Fin.last n)) hsumm).trans ?_
  refine tsum_congr fun k ↦ ?_
  have hterm : ∀ v : Fin (n + 1) → ℕ,
      (∏ i, (v i : ℂ) ^ b i)⁻¹ * ∏ i, x i ^ v i =
      (∏ i : Fin n, x i.castSucc ^ v i.castSucc / (v i.castSucc : ℂ) ^ b i.castSucc) *
        (x (Fin.last n) ^ v (Fin.last n) / (v (Fin.last n) : ℂ) ^ b (Fin.last n)) := fun v ↦ by
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, Finset.prod_div_distrib, mul_inv,
      mul_mul_mul_comm]
    simp only [div_eq_mul_inv]
    congr 1 <;> exact mul_comm _ _
  simp_rw [hterm]
  have hlayer_eq : posLeLayer n (k : ℕ) =
      (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc 1 (k : ℕ)).map (snocEmbedding (k : ℕ)) := by
    ext a
    simp only [mem_posLeLayer, mem_posLePyramid_iff, Finset.mem_map, Fintype.mem_piFinset,
      Finset.mem_Icc, snocEmbedding_apply]
    refine ⟨fun ⟨⟨h1, hle⟩, hl⟩ ↦ ⟨Fin.init a, fun i ↦ ⟨h1 i.castSucc, hl ▸ hle i⟩,
      by rw [← hl, Fin.snoc_init_self]⟩, fun ⟨f, hf, ha⟩ ↦ ?_⟩
    subst ha
    refine ⟨⟨fun i ↦ ?_, fun i ↦ by simpa using (hf i).2⟩, by simp⟩
    cases i using Fin.lastCases with
    | last => rw [Fin.snoc_last]; exact k.2
    | cast j => simpa using (hf j).1
  rw [hlayer_eq,
    sum_piFinset_snoc_eq (Finset.Icc 1 (k : ℕ)) (k : ℕ)
      (fun i j ↦ x i.castSucc ^ j / (j : ℂ) ^ b i.castSucc)
      (fun m ↦ x (Fin.last n) ^ m / (m : ℂ) ^ b (Fin.last n)),
    mul_div_assoc']

/-- General `nD` non-strict hyperpyramid (`1 ≤ a_i ≤ a_n`) VPV product theorem under the sharp
growth condition `(∏ i < n, max 1 ‖x i.castSucc‖) * ‖x_n‖ < 1`. -/
theorem hasProd_posLePyramid_eq_exp {n : ℕ} {x b : Fin (n + 1) → ℂ}
    (hρ : (∏ i : Fin n, max (1 : ℝ) ‖x i.castSucc‖) * ‖x (Fin.last n)‖ < 1)
    (hb : ∑ i, b i = 1) :
    HasProd (fun v : {v : Fin (n + 1) → ℕ // v ∈ PosLePyramid n ∧ IsNatVPV v} ↦
        ((1 - ∏ i, x i ^ v.1 i)⁻¹) ^ (∏ i, (v.1 i : ℂ) ^ b i)⁻¹)
      (Complex.exp (∑' k : ℕ+,
        (∏ i : Fin n, ∑ j ∈ Finset.Icc 1 (k : ℕ), x i.castSucc ^ j / (j : ℂ) ^ b i.castSucc) *
          x (Fin.last n) ^ (k : ℕ) / (k : ℂ) ^ b (Fin.last n))) := by
  have hsumm := summable_posLePyramid_cpow (x := x) (b := b) hρ
  have hprod := hasProd_coneVPV_eq_exp_tsum (C := PosLePyramid n)
    (w := fun v ↦ (∏ i, (v i : ℂ) ^ b i)⁻¹) (x := x)
    (isNatPosScaleInvariant_posLePyramid n)
    (fun h0 ↦ PosLePyramid.ne_zero h0 rfl)
    (fun v hv ↦ norm_prod_le_of_rho x hρ hv.2 (hv.1 (Fin.last n)))
    (fun _ _ _ h ↦ cpow_weight_hom b hb h _) hsumm
  have htsum_eq := tsum_posLePyramid_eq_layer hsumm
  exact (congrArg (fun S : ℂ ↦
      HasProd (fun v : {v : Fin (n + 1) → ℕ // v ∈ PosLePyramid n ∧ IsNatVPV v} ↦
          ((1 - ∏ i, x i ^ v.1 i)⁻¹) ^ (∏ i, (v.1 i : ℂ) ^ b i)⁻¹)
        (Complex.exp S)) htsum_eq).mp hprod

end GenericPyramid

/-! ### 2. Section 3: 2D Extended Triangle VPV Identities (`1 ≤ j ≤ k`) -/

section Section3_2D

private lemma norm_max_mul_lt_one_2D {y z : ℂ} (hz : ‖z‖ < 1) (hyz : ‖y * z‖ < 1) :
    (∏ i : Fin 1, max (1 : ℝ) ‖(![y, z] : Fin 2 → ℂ) i.castSucc‖) * ‖z‖ < 1 := by
  rw [Fin.prod_univ_one]
  dsimp only [Fin.castSucc_zero, Matrix.cons_val_zero]
  rcases le_total ‖y‖ 1 with hy1 | hy1
  · rw [max_eq_left hy1, one_mul]; exact hz
  · rw [max_eq_right hy1, ← norm_mul]; exact hyz

private lemma norm_pow_mul_pow_lt_one_2D {y z : ℂ} (hz : ‖z‖ < 1) (hyz : ‖y * z‖ < 1)
    {j k : ℕ} (hk : 1 ≤ k) (hjk : j ≤ k) : ‖y ^ j * z ^ k‖ < 1 := by
  let ρ : ℝ := max (1 : ℝ) ‖y‖ * ‖z‖
  have hρ0 : 0 ≤ ρ := mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (norm_nonneg _)
  have hρ1 : ρ < 1 := by
    rcases le_total ‖y‖ 1 with hy1 | hy1
    · dsimp only [ρ]; rw [max_eq_left hy1, one_mul]; exact hz
    · dsimp only [ρ]; rw [max_eq_right hy1, ← norm_mul]; exact hyz
  have hle : ‖y ^ j * z ^ k‖ ≤ ρ ^ k := by
    rw [norm_mul, norm_pow, norm_pow]
    calc ‖y‖ ^ j * ‖z‖ ^ k
        ≤ (max (1 : ℝ) ‖y‖) ^ j * ‖z‖ ^ k := mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _) (pow_nonneg (norm_nonneg _) _)
      _ ≤ (max (1 : ℝ) ‖y‖) ^ k * ‖z‖ ^ k := mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (le_max_left _ _) hjk) (pow_nonneg (norm_nonneg _) _)
      _ = ρ ^ k := by rw [← mul_pow]
  exact lt_of_le_of_lt hle (pow_lt_one₀ hρ0 hρ1 (Nat.ne_of_gt hk))

/-- Exponential VPV product (`HasProd` form) over the `2D` triangle lattice `1 ≤ j ≤ k`,
`gcd(j, k) = 1` for `‖z‖ < 1`, `‖y * z‖ < 1`, and `a + b = 1`. -/
theorem hasProd_posLe2D_of_norm_mul_lt_one {y z a b : ℂ} (hz : ‖z‖ < 1) (hyz : ‖y * z‖ < 1)
    (hab : a + b = 1) :
    HasProd (fun p : {p : ℕ × ℕ // 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ Nat.Coprime p.1 p.2} ↦
        ((1 - y ^ p.1.1 * z ^ p.1.2)⁻¹) ^ ((p.1.1 : ℂ) ^ a * (p.1.2 : ℂ) ^ b)⁻¹)
      (Complex.exp (∑' n : ℕ+,
        (∑ m ∈ Finset.Icc 1 (n : ℕ), y ^ m / (m : ℂ) ^ a) * z ^ (n : ℕ) / (n : ℂ) ^ b)) := by
  have hprod := hasProd_posLePyramid_eq_exp (n := 1) (x := ![y, z]) (b := ![a, b])
    (norm_max_mul_lt_one_2D hz hyz) (by simpa [Fin.sum_univ_two] using hab)
  have heq_sum :
      (∑' k : ℕ+,
        (∏ i : Fin 1, ∑ j ∈ Finset.Icc 1 (k : ℕ),
          (![y, z] : Fin 2 → ℂ) i.castSucc ^ j / (j : ℂ) ^ (![a, b] : Fin 2 → ℂ) i.castSucc) *
          (![y, z] : Fin 2 → ℂ) (Fin.last 1) ^ (k : ℕ) /
            (k : ℂ) ^ (![a, b] : Fin 2 → ℂ) (Fin.last 1)) =
      ∑' n : ℕ+,
        (∑ m ∈ Finset.Icc 1 (n : ℕ), y ^ m / (m : ℂ) ^ a) * z ^ (n : ℕ) / (n : ℂ) ^ b :=
    tsum_congr fun k ↦ by simp
  rw [heq_sum, ← posLe2DVPVEquiv.symm.hasProd_iff] at hprod
  refine hprod.congr_fun fun p ↦ ?_
  have h0 : (posLe2DVPVEquiv.symm p).1 0 = p.1.1 := rfl
  have h1 : (posLe2DVPVEquiv.symm p).1 1 = p.1.2 := rfl
  dsimp only [Function.comp_apply]
  rw [Fin.prod_univ_two, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h0, h1]

/-- Exponential VPV product (`tprod` form) over the `2D` triangle lattice `1 ≤ j ≤ k`,
`gcd(j, k) = 1` under `‖z‖ < 1` and `‖y * z‖ < 1`. -/
theorem tprod_posLe2D_of_norm_mul_lt_one {y z a b : ℂ} (hz : ‖z‖ < 1) (hyz : ‖y * z‖ < 1)
    (hab : a + b = 1) :
    (∏' p : {p : ℕ × ℕ // 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ Nat.Coprime p.1 p.2},
        ((1 - y ^ p.1.1 * z ^ p.1.2)⁻¹) ^ ((p.1.1 : ℂ) ^ a * (p.1.2 : ℂ) ^ b)⁻¹) =
      Complex.exp (∑' n : ℕ+,
        (∑ m ∈ Finset.Icc 1 (n : ℕ), y ^ m / (m : ℂ) ^ a) * z ^ (n : ℕ) / (n : ℂ) ^ b) :=
  (hasProd_posLe2D_of_norm_mul_lt_one hz hyz hab).tprod_eq

/-- Exponential VPV product over `1 ≤ j ≤ k`, `gcd(j, k) = 1` on the open unit bidisk
`‖y‖ < 1`, `‖z‖ < 1` with `a + b = 1`. -/
theorem tprod_posLe2D_eq_exp {y z a b : ℂ} (hy : ‖y‖ < 1) (hz : ‖z‖ < 1) (hab : a + b = 1) :
    (∏' p : {p : ℕ × ℕ // 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ Nat.Coprime p.1 p.2},
        ((1 - y ^ p.1.1 * z ^ p.1.2)⁻¹) ^ ((p.1.1 : ℂ) ^ a * (p.1.2 : ℂ) ^ b)⁻¹) =
      Complex.exp (∑' n : ℕ+,
        (∑ m ∈ Finset.Icc 1 (n : ℕ), y ^ m / (m : ℂ) ^ a) * z ^ (n : ℕ) / (n : ℂ) ^ b) :=
  tprod_posLe2D_of_norm_mul_lt_one hz (norm_mul_lt_one hy hz) hab

/-- Finite geometric sum `∑ m ∈ Icc 1 n, y ^ m = y / (1 - y) * (1 - y ^ n)` for `y ≠ 1`. -/
theorem sum_Icc_one_geom (y : ℂ) (hy : y ≠ 1) (n : ℕ) :
    ∑ m ∈ Finset.Icc 1 n, y ^ m = y / (1 - y) * (1 - y ^ n) := by
  have hy' : 1 - y ≠ 0 := sub_ne_zero.mpr hy.symm
  have hmul : (∑ m ∈ Finset.Icc 1 n, y ^ m) * (1 - y) = y * (1 - y ^ n) := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le k)), add_mul, ih]
      ring
  calc
    ∑ m ∈ Finset.Icc 1 n, y ^ m
        = (∑ m ∈ Finset.Icc 1 n, y ^ m) * (1 - y) / (1 - y) := (mul_div_cancel_right₀ _ hy').symm
    _ = y / (1 - y) * (1 - y ^ n) := by rw [hmul]; ring

private lemma tsum_posLe2D_a0_b1 {y z : ℂ} (hz : ‖z‖ < 1) (hyz : ‖y * z‖ < 1) (hy : y ≠ 1) :
    (∑' n : ℕ+, (∑ m ∈ Finset.Icc 1 (n : ℕ), y ^ m / (m : ℂ) ^ (0 : ℂ)) *
        z ^ (n : ℕ) / (n : ℂ) ^ (1 : ℂ)) =
      (Complex.log (1 - y * z) - Complex.log (1 - z)) * (y / (1 - y)) := by
  have h1 := hasSum_pnat_pow_div hz
  have h2 := hasSum_pnat_pow_div hyz
  have hsub := (h1.sub h2).mul_left (y / (1 - y))
  have heq : (fun n : ℕ+ ↦ (∑ m ∈ Finset.Icc 1 (n : ℕ), y ^ m / (m : ℂ) ^ (0 : ℂ)) *
        z ^ (n : ℕ) / (n : ℂ) ^ (1 : ℂ)) =
      (fun n : ℕ+ ↦ y / (1 - y) * (z ^ (n : ℕ) / (n : ℂ) - (y * z) ^ (n : ℕ) / (n : ℂ))) := by
    ext1 n
    simp only [Complex.cpow_zero, div_one, Complex.cpow_one, sum_Icc_one_geom y hy, mul_pow]
    ring
  rw [heq]
  simpa only [sub_neg_eq_add, neg_add_eq_sub, mul_comm (y / (1 - y))] using hsub.tsum_eq

/-- Closed form (`HasProd`) for `(1 - y^j z^k)^{-1/k}` over `1 ≤ j ≤ k`, `gcd(j, k) = 1` when
`‖z‖ < 1`, `‖y * z‖ < 1`, and `y ≠ 1`. -/
theorem hasProd_posLe2D_inv_pow_inv {y z : ℂ} (hz : ‖z‖ < 1) (hyz : ‖y * z‖ < 1) (hy : y ≠ 1) :
    HasProd (fun p : {p : ℕ × ℕ // 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ Nat.Coprime p.1 p.2} ↦
        ((1 - y ^ p.1.1 * z ^ p.1.2)⁻¹) ^ (p.1.2 : ℂ)⁻¹)
      (((1 - y * z) / (1 - z)) ^ (y / (1 - y))) := by
  have h := hasProd_posLe2D_of_norm_mul_lt_one (a := 0) (b := 1) hz hyz (zero_add 1)
  have hcongr : (fun p : {p : ℕ × ℕ // 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ Nat.Coprime p.1 p.2} ↦
      ((1 - y ^ p.1.1 * z ^ p.1.2)⁻¹) ^ (p.1.2 : ℂ)⁻¹) =
      fun p ↦ ((1 - y ^ p.1.1 * z ^ p.1.2)⁻¹) ^
        ((p.1.1 : ℂ) ^ (0 : ℂ) * (p.1.2 : ℂ) ^ (1 : ℂ))⁻¹ := by
    ext1 p; simp
  rw [hcongr]
  rw [tsum_posLe2D_a0_b1 hz hyz hy,
    ← cpow_div_of_re_pos (one_sub_re_pos_of_norm_lt_one hyz)
      (one_sub_re_pos_of_norm_lt_one hz)] at h
  exact h

/-- Closed form (`tprod`) for `(1 - y^j z^k)^{-1/k}` over `1 ≤ j ≤ k`, `gcd(j, k) = 1`. -/
theorem tprod_posLe2D_inv_pow_inv {y z : ℂ} (hz : ‖z‖ < 1) (hyz : ‖y * z‖ < 1) (hy : y ≠ 1) :
    (∏' p : {p : ℕ × ℕ // 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ Nat.Coprime p.1 p.2},
        ((1 - y ^ p.1.1 * z ^ p.1.2)⁻¹) ^ (p.1.2 : ℂ)⁻¹) =
      ((1 - y * z) / (1 - z)) ^ (y / (1 - y)) :=
  (hasProd_posLe2D_inv_pow_inv hz hyz hy).tprod_eq

/-- Reciprocal closed form (`HasProd`) for `(1 - y^j z^k)^{1/k}` over `1 ≤ j ≤ k`,
`gcd(j, k) = 1`. -/
theorem hasProd_posLe2D_one_sub_pow_inv {y z : ℂ} (hz : ‖z‖ < 1) (hyz : ‖y * z‖ < 1)
    (hy : y ≠ 1) :
    HasProd (fun p : {p : ℕ × ℕ // 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ Nat.Coprime p.1 p.2} ↦
        (1 - y ^ p.1.1 * z ^ p.1.2) ^ (p.1.2 : ℂ)⁻¹)
      (((1 - z) / (1 - y * z)) ^ (y / (1 - y))) := by
  have h := (hasProd_posLe2D_inv_pow_inv hz hyz hy).inv₀ (by
    rw [Complex.cpow_def_of_ne_zero (div_ne_zero (one_sub_ne_zero_of_norm_lt_one hyz)
      (one_sub_ne_zero_of_norm_lt_one hz))]
    exact Complex.exp_ne_zero _)
  refine (h.congr_fun fun p ↦ ?_).trans_eq ?_
  · have hm := norm_pow_mul_pow_lt_one_2D hz hyz (le_trans p.2.1 p.2.2.1) p.2.2.1
    rw [Complex.inv_cpow _ _ (Complex.slitPlane_arg_ne_pi <|
      one_sub_mem_slitPlane_of_norm_lt_one hm), inv_inv]
  · rw [cpow_div_of_re_pos (one_sub_re_pos_of_norm_lt_one hyz) (one_sub_re_pos_of_norm_lt_one hz),
      cpow_div_of_re_pos (one_sub_re_pos_of_norm_lt_one hz) (one_sub_re_pos_of_norm_lt_one hyz),
      ← Complex.exp_neg, show -((Complex.log (1 - y * z) - Complex.log (1 - z)) *
        (y / (1 - y))) = (Complex.log (1 - z) - Complex.log (1 - y * z)) * (y / (1 - y)) by ring]

/-- Reciprocal closed form (`tprod`) for `(1 - y^j z^k)^{1/k}` over `1 ≤ j ≤ k`,
`gcd(j, k) = 1`. -/
theorem tprod_posLe2D_one_sub_pow_inv {y z : ℂ} (hz : ‖z‖ < 1) (hyz : ‖y * z‖ < 1)
    (hy : y ≠ 1) :
    (∏' p : {p : ℕ × ℕ // 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ Nat.Coprime p.1 p.2},
        (1 - y ^ p.1.1 * z ^ p.1.2) ^ (p.1.2 : ℂ)⁻¹) =
      ((1 - z) / (1 - y * z)) ^ (y / (1 - y)) :=
  (hasProd_posLe2D_one_sub_pow_inv hz hyz hy).tprod_eq

/-- Sign-flipped closed form (`HasProd`) for `(1 + y^j z^k)^{1/k}` over `1 ≤ j ≤ k`,
`gcd(j, k) = 1` when `y ≠ ±1`, `‖z‖ < 1`, `‖y * z‖ < 1`. -/
theorem hasProd_posLe2D_one_add_pow_inv {y z : ℂ} (hz : ‖z‖ < 1) (hyz : ‖y * z‖ < 1)
    (hy1 : y ≠ 1) (hy_neg : y ≠ -1) :
    HasProd (fun p : {p : ℕ × ℕ // 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ Nat.Coprime p.1 p.2} ↦
        (1 + y ^ p.1.1 * z ^ p.1.2) ^ (p.1.2 : ℂ)⁻¹)
      (((1 - y * z) / (1 - z)) ^ (y / (1 - y)) *
        ((1 - z ^ 2) / (1 - y ^ 2 * z ^ 2)) ^ (y ^ 2 / (1 - y ^ 2))) := by
  have hz2 : ‖z ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz (by decide)
  have hyz2 : ‖y ^ 2 * z ^ 2‖ < 1 := by
    rw [← mul_pow, norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hyz (by decide)
  have hy2 : y ^ 2 ≠ 1 := fun hsq ↦ (sq_eq_one_iff.mp hsq).elim hy1 hy_neg
  have h1 := hasProd_posLe2D_inv_pow_inv hz hyz hy1
  have h2 := hasProd_posLe2D_one_sub_pow_inv hz2 hyz2 hy2
  refine (h1.mul h2).congr_fun fun p ↦ ?_
  have hm := norm_pow_mul_pow_lt_one_2D hz hyz (le_trans p.2.1 p.2.2.1) p.2.2.1
  rw [one_add_cpow_eq_one_sub_sq_div hm,
    Complex.inv_cpow _ _ (Complex.slitPlane_arg_ne_pi (one_sub_mem_slitPlane_of_norm_lt_one hm))]
  have hsq : (y ^ 2) ^ p.1.1 * (z ^ 2) ^ p.1.2 = (y ^ p.1.1 * z ^ p.1.2) ^ 2 := by ring
  rw [hsq, div_eq_mul_inv, mul_comm]

/-- Sign-flipped closed form (`tprod`) for `(1 + y^j z^k)^{1/k}` over `1 ≤ j ≤ k`,
`gcd(j, k) = 1`. -/
theorem tprod_posLe2D_one_add_pow_inv {y z : ℂ} (hz : ‖z‖ < 1) (hyz : ‖y * z‖ < 1)
    (hy1 : y ≠ 1) (hy_neg : y ≠ -1) :
    (∏' p : {p : ℕ × ℕ // 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ Nat.Coprime p.1 p.2},
        (1 + y ^ p.1.1 * z ^ p.1.2) ^ (p.1.2 : ℂ)⁻¹) =
      ((1 - y * z) / (1 - z)) ^ (y / (1 - y)) *
        ((1 - z ^ 2) / (1 - y ^ 2 * z ^ 2)) ^ (y ^ 2 / (1 - y ^ 2)) :=
  (hasProd_posLe2D_one_add_pow_inv hz hyz hy1 hy_neg).tprod_eq

/-- Specialization `y = 1/2` of the negative-sign `2D` triangle product: closed form
`(2 - 2 * z) / (2 - z)` and geometric series `1 - ∑' n, (z / 2) ^ (n + 1)` for `‖z‖ < 1`. -/
theorem tprod_posLe2D_one_sub_half {z : ℂ} (hz : ‖z‖ < 1) :
    (∏' p : {p : ℕ × ℕ // 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ Nat.Coprime p.1 p.2},
        (1 - z ^ p.1.2 / 2 ^ p.1.1) ^ (p.1.2 : ℂ)⁻¹) =
      (2 - 2 * z) / (2 - z) ∧
    (2 - 2 * z) / (2 - z) = 1 - ∑' n : ℕ, (z / 2) ^ (n + 1) := by
  have hyz : ‖(1 / 2 : ℂ) * z‖ < 1 := by
    rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]; linarith
  have hz2 : (2 - z) ≠ 0 := fun h0 ↦ by
    have h2 : z = 2 := (sub_eq_zero.mp h0).symm
    rw [h2, show ‖(2 : ℂ)‖ = 2 by norm_num] at hz; linarith
  have ht := tprod_posLe2D_one_sub_pow_inv hz hyz (by norm_num : (1 / 2 : ℂ) ≠ 1)
  have hcongr : (fun p : {p : ℕ × ℕ // 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ Nat.Coprime p.1 p.2} ↦
      (1 - z ^ p.1.2 / 2 ^ p.1.1) ^ (p.1.2 : ℂ)⁻¹) =
      fun p ↦ (1 - (1 / 2 : ℂ) ^ p.1.1 * z ^ p.1.2) ^ (p.1.2 : ℂ)⁻¹ := by
    ext1 p; simp [div_eq_mul_inv, mul_comm]
  have hexp : ((1 / 2 : ℂ) / (1 - 1 / 2)) = 1 := by norm_num
  have hval : (1 - z) / (1 - 1 / 2 * z) = (2 - 2 * z) / (2 - z) := by
    field_simp [hz2]
  refine ⟨by rw [hcongr, ht, hexp, Complex.cpow_one, hval], ?_⟩
  have hgeom : (∑' n : ℕ, (z / 2) ^ (n + 1)) = (z / 2) * (1 - z / 2)⁻¹ := by
    have hyz' : ‖z / 2‖ < 1 := by simpa [div_eq_mul_inv, mul_comm] using hyz
    have hs := (hasSum_geometric_of_norm_lt_one hyz').mul_left (z / 2)
    have hs' : HasSum (fun n : ℕ ↦ (z / 2) ^ (n + 1)) (z / 2 * (1 - z / 2)⁻¹) :=
      hs.congr_fun fun n ↦ pow_succ' (z / 2) n
    exact hs'.tsum_eq
  have hz2' : (1 - z / 2) ≠ 0 := fun h0 ↦ hz2 (by linear_combination 2 * h0)
  rw [hgeom]; field_simp [hz2, hz2']; ring

/-- Specialization `y = 1/2` of the positive-sign `2D` triangle product for `‖z‖ < 1`. -/
theorem tprod_posLe2D_one_add_half {z : ℂ} (hz : ‖z‖ < 1) :
    (∏' p : {p : ℕ × ℕ // 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ Nat.Coprime p.1 p.2},
        (1 + z ^ p.1.2 / 2 ^ p.1.1) ^ (p.1.2 : ℂ)⁻¹) =
      ((1 - z / 2) / (1 - z)) * ((1 - z ^ 2) / (1 - z ^ 2 / 4)) ^ (3⁻¹ : ℂ) := by
  have hyz : ‖(1 / 2 : ℂ) * z‖ < 1 := by
    rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]; linarith
  have ht := tprod_posLe2D_one_add_pow_inv hz hyz (by norm_num) (by norm_num)
  have hcongr : (fun p : {p : ℕ × ℕ // 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ Nat.Coprime p.1 p.2} ↦
      (1 + z ^ p.1.2 / 2 ^ p.1.1) ^ (p.1.2 : ℂ)⁻¹) =
      fun p ↦ (1 + (1 / 2 : ℂ) ^ p.1.1 * z ^ p.1.2) ^ (p.1.2 : ℂ)⁻¹ := by
    ext1 p; simp [div_eq_mul_inv, mul_comm]
  have he1 : ((1 / 2 : ℂ) / (1 - 1 / 2)) = 1 := by norm_num
  have he2 : ((1 / 2 : ℂ) ^ 2 / (1 - (1 / 2) ^ 2)) = 3⁻¹ := by norm_num
  rw [hcongr, ht, he1, he2, Complex.cpow_one]
  ring_nf

private lemma hasProd_strict2D_of_le2D
    (f : {p : ℕ × ℕ // 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ Nat.Coprime p.1 p.2} → ℂ) {A : ℂ}
    (hp : HasProd f A)
    (hf11 : f ⟨(1, 1), le_rfl, le_rfl, Nat.coprime_one_left 1⟩ ≠ 0) :
    HasProd (fun p : {p : ℕ × ℕ // 1 ≤ p.1 ∧ p.1 < p.2 ∧ Nat.Coprime p.1 p.2} ↦
        f ⟨p.1, p.2.1, p.2.2.1.le, p.2.2.2⟩)
      (A / f ⟨(1, 1), le_rfl, le_rfl, Nat.coprime_one_left 1⟩) := by
  classical
  let p₀ : {p : ℕ × ℕ // 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ Nat.Coprime p.1 p.2} :=
    ⟨(1, 1), le_rfl, le_rfl, Nat.coprime_one_left 1⟩
  have hg : HasProd (fun p ↦ if p = p₀ then (f p₀)⁻¹ else 1) (f p₀)⁻¹ :=
    hasProd_ite_eq p₀ (f p₀)⁻¹
  have hmul : HasProd (fun p ↦ (if p = p₀ then (f p₀)⁻¹ else 1) * f p) ((f p₀)⁻¹ * A) :=
    hg.mul hp
  have hcongr : HasProd (fun p ↦ if p = p₀ then 1 else f p) (A / f p₀) := by
    rw [div_eq_inv_mul]
    refine hmul.congr_fun fun p ↦ ?_
    split_ifs with h
    · subst h; exact (inv_mul_cancel₀ hf11).symm
    · exact (one_mul _).symm
  let emb : {p : ℕ × ℕ // 1 ≤ p.1 ∧ p.1 < p.2 ∧ Nat.Coprime p.1 p.2} →
      {p : ℕ × ℕ // 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ Nat.Coprime p.1 p.2} :=
    fun p ↦ ⟨p.1, p.2.1, p.2.2.1.le, p.2.2.2⟩
  have hemb : Function.Injective emb := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  have hres := (hemb.hasProd_iff (f := fun p ↦ if p = p₀ then 1 else f p) fun q hq ↦ ?_).mpr hcongr
  · refine hres.congr_fun fun p ↦ ?_
    dsimp only [Function.comp_apply, emb]
    have hne : (⟨p.1, p.2.1, p.2.2.1.le, p.2.2.2⟩ :
        {p : ℕ × ℕ // 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ Nat.Coprime p.1 p.2}) ≠ p₀ := fun h ↦
      absurd p.2.2.1 (by
        have h1 : p.1.1 = 1 := congrArg (fun x ↦ x.1.1) h
        have h2 : p.1.2 = 1 := congrArg (fun x ↦ x.1.2) h
        omega)
    exact (ite_eq_right (fun h ↦ absurd h hne)).symm
  · have hnotlt : ¬q.1.1 < q.1.2 := fun hlt ↦
      hq ⟨⟨q.1, q.2.1, hlt, q.2.2.2⟩, Subtype.ext rfl⟩
    have heq : q.1.1 = q.1.2 := le_antisymm q.2.2.1 (Nat.not_lt.mp hnotlt)
    have hcop := q.2.2.2
    rw [heq, Nat.coprime_self] at hcop
    have hqp₀ : q = p₀ := Subtype.ext (Prod.ext (heq.trans hcop) hcop)
    simp only [hqp₀, ↓reduceIte]

/-- Specialization `y = 2` (isolating `(1, 1)`): for `‖z‖ < 1/2`, the strict `1 ≤ j < k`
coprime product equals `1 - z^2 / (1 - z)^2` and `1 - ∑' n, (n + 1) * z ^ (n + 2)`. -/
theorem tprod_posStrict2D_one_sub_two {z : ℂ} (hz : ‖z‖ < 1 / 2) :
    (∏' p : {p : ℕ × ℕ // 1 ≤ p.1 ∧ p.1 < p.2 ∧ Nat.Coprime p.1 p.2},
        (1 - 2 ^ p.1.1 * z ^ p.1.2) ^ (p.1.2 : ℂ)⁻¹) =
      1 - z ^ 2 / (1 - z) ^ 2 ∧
    1 - z ^ 2 / (1 - z) ^ 2 = 1 - ∑' n : ℕ, (n + 1 : ℂ) * z ^ (n + 2) := by
  have hz1 : ‖z‖ < 1 := lt_trans hz (by norm_num)
  have hyz : ‖(2 : ℂ) * z‖ < 1 := by
    rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]; linarith
  have h12z : 1 - 2 * z ≠ 0 := one_sub_ne_zero_of_norm_lt_one hyz
  have h1z : 1 - z ≠ 0 := one_sub_ne_zero_of_norm_lt_one hz1
  have hp := hasProd_posLe2D_one_sub_pow_inv hz1 hyz (by norm_num : (2 : ℂ) ≠ 1)
  have hf11 : (1 - (2 : ℂ) ^ 1 * z ^ 1) ^ ((1 : ℕ) : ℂ)⁻¹ ≠ 0 := by
    simpa only [pow_one, Nat.cast_one, inv_one, Complex.cpow_one] using h12z
  have hs := hasProd_strict2D_of_le2D
    (fun p ↦ (1 - (2 : ℂ) ^ p.1.1 * z ^ p.1.2) ^ (p.1.2 : ℂ)⁻¹) hp hf11
  have hrhs : ((1 - z) / (1 - 2 * z)) ^ ((2 : ℂ) / (1 - 2)) /
      (1 - (2 : ℂ) ^ 1 * z ^ 1) ^ ((1 : ℕ) : ℂ)⁻¹ = 1 - z ^ 2 / (1 - z) ^ 2 := by
    have hpow : ((1 - z) / (1 - 2 * z)) ^ ((2 : ℂ) / (1 - 2)) = (1 - 2 * z) ^ 2 / (1 - z) ^ 2 := by
      rw [show (2 : ℂ) / (1 - 2) = ((-2 : ℤ) : ℂ) by norm_num, Complex.cpow_intCast, zpow_neg,
        zpow_two, div_mul_div_comm, ← sq, ← sq, inv_div]
    rw [hpow]
    simp only [pow_one, Nat.cast_one, inv_one, Complex.cpow_one]
    field_simp [h12z, h1z]; ring
  refine ⟨(hs.tprod_eq).trans hrhs, ?_⟩
  have hs0 := (hasSum_coe_mul_geometric_of_norm_lt_one hz1).mul_left z
  have hs1 : HasSum (fun m : ℕ ↦ (m + 1 : ℂ) * z ^ (m + 2)) (z ^ 2 / (1 - z) ^ 2) := by
    have h1 := (hasSum_nat_add_iff' 1 (f := fun n : ℕ ↦ z * ((n : ℂ) * z ^ n))).mpr hs0
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, mul_zero, sub_zero] at h1
    have hval : z * (z / (1 - z) ^ 2) = z ^ 2 / (1 - z) ^ 2 := by ring
    rw [hval] at h1
    refine h1.congr_fun fun m ↦ ?_
    rw [Nat.cast_add_one, show m + 1 + 1 = m + 2 from rfl, pow_add, pow_add]
    ring
  rw [hs1.tsum_eq]

/-- Specialization `y = 2` (strict `1 ≤ j < k` product) of the positive-sign `2D` product for
`‖z‖ < 1/2`. -/
theorem tprod_posStrict2D_one_add_two {z : ℂ} (hz : ‖z‖ < 1 / 2) :
    (∏' p : {p : ℕ × ℕ // 1 ≤ p.1 ∧ p.1 < p.2 ∧ Nat.Coprime p.1 p.2},
        (1 + 2 ^ p.1.1 * z ^ p.1.2) ^ (p.1.2 : ℂ)⁻¹) =
      ((1 - 2 * z) / (1 - z)) ^ (-2 : ℂ) *
        ((1 - z ^ 2) / (1 - 4 * z ^ 2)) ^ (-4 / 3 : ℂ) / (1 + 2 * z) := by
  have hz1 : ‖z‖ < 1 := lt_trans hz (by norm_num)
  have hyz : ‖(2 : ℂ) * z‖ < 1 := by
    rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]; linarith
  have h1p2z : 1 + 2 * z ≠ 0 := by
    simpa [sub_neg_eq_add] using
      one_sub_ne_zero_of_norm_lt_one (by simpa using hyz : ‖-(2 * z)‖ < 1)
  have hp := hasProd_posLe2D_one_add_pow_inv hz1 hyz (by norm_num : (2 : ℂ) ≠ 1)
    (by norm_num : (2 : ℂ) ≠ -1)
  have hf11 : (1 + (2 : ℂ) ^ 1 * z ^ 1) ^ ((1 : ℕ) : ℂ)⁻¹ ≠ 0 := by
    simpa only [pow_one, Nat.cast_one, inv_one, Complex.cpow_one] using h1p2z
  have hs := hasProd_strict2D_of_le2D
    (fun p ↦ (1 + (2 : ℂ) ^ p.1.1 * z ^ p.1.2) ^ (p.1.2 : ℂ)⁻¹) hp hf11
  refine (hs.tprod_eq).trans ?_
  have hval : (1 + (2 : ℂ) ^ 1 * z ^ 1) ^ ((1 : ℕ) : ℂ)⁻¹ = 1 + 2 * z := by
    simp only [pow_one, Nat.cast_one, inv_one, Complex.cpow_one]
  rw [hval]
  norm_num

/-- Limit `y → 1` of the negative-sign `2D` triangle closed form for `‖z‖ < 1`:
`((1 - z) / (1 - y * z)) ^ (y / (1 - y)) → exp (z / (z - 1))`. -/
theorem tendsto_posLe2D_one_sub_at_one {z : ℂ} (hz : ‖z‖ < 1) :
    Tendsto (fun y : ℂ ↦ ((1 - z) / (1 - y * z)) ^ (y / (1 - y)))
      (𝓝[≠] 1) (𝓝 (Complex.exp (z / (z - 1)))) := by
  have hz1 : 1 - z ∈ Complex.slitPlane := one_sub_mem_slitPlane_of_norm_lt_one hz
  have hderiv : HasDerivAt (fun y : ℂ ↦ Complex.log (1 - y * z)) (-z / (1 - z)) 1 := by
    have hlin : HasDerivAt (fun y : ℂ ↦ (1 : ℂ) - y * z) (-z) (1 : ℂ) := by
      simpa using ((hasDerivAt_id (1 : ℂ)).mul_const z).const_sub (1 : ℂ)
    have hlog : HasDerivAt Complex.log (1 - (1 : ℂ) * z)⁻¹ (1 - (1 : ℂ) * z) :=
      Complex.hasDerivAt_log (by simpa using hz1)
    have hcomp := HasDerivAt.comp (1 : ℂ) hlog hlin
    have hval : (1 - (1 : ℂ) * z)⁻¹ * -z = -z / (1 - z) := by
      rw [one_mul, div_eq_mul_inv, mul_comm]
    rwa [hval] at hcomp
  have hslope : Tendsto (fun y : ℂ ↦ (Complex.log (1 - y * z) - Complex.log (1 - z)) / (y - 1))
      (𝓝[≠] 1) (𝓝 (z / (z - 1))) := by
    have h1 : (-z / (1 - z)) = z / (z - 1) := by
      have hnz : z - 1 ≠ 0 := sub_ne_zero.mpr (fun h ↦ by subst h; simp at hz)
      have hnz' : 1 - z ≠ 0 := one_sub_ne_zero_of_norm_lt_one hz
      field_simp [hnz, hnz']; ring
    rw [← h1]
    have ht := hasDerivAt_iff_tendsto_slope.mp hderiv
    refine ht.congr' (Eventually.of_forall fun y ↦ ?_)
    simp [slope_def_field]
  have hexp_lim : Tendsto (fun y : ℂ ↦
        Complex.exp (y * ((Complex.log (1 - y * z) - Complex.log (1 - z)) / (y - 1))))
      (𝓝[≠] 1) (𝓝 (Complex.exp (z / (z - 1)))) := by
    have hid : Tendsto (fun y : ℂ ↦ y) (𝓝[≠] 1) (𝓝 1) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have hc := (Complex.continuous_exp.tendsto _).comp (hid.mul hslope)
    simpa only [Function.comp_def, one_mul] using hc
  refine hexp_lim.congr' ?_
  have hev : ∀ᶠ y : ℂ in 𝓝[≠] 1, ‖y * z‖ < 1 ∧ y ≠ 1 := by
    have hcont : ContinuousAt (fun y : ℂ ↦ ‖y * z‖) 1 :=
      (continuous_id.mul continuous_const).norm.continuousAt
    have hlt : ∀ᶠ y : ℂ in 𝓝 1, ‖y * z‖ < 1 := hcont.eventually (gt_mem_nhds (by simpa using hz))
    exact (hlt.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  filter_upwards [hev] with y ⟨hyz, hy1⟩
  rw [cpow_div_of_re_pos (one_sub_re_pos_of_norm_lt_one hz) (one_sub_re_pos_of_norm_lt_one hyz)]
  congr 1
  have hy1' : 1 - y ≠ 0 := sub_ne_zero.mpr hy1.symm
  have hy1'' : y - 1 ≠ 0 := sub_ne_zero.mpr hy1
  field_simp [hy1', hy1'']; ring

/-- Limit `y → 1` of the positive-sign `2D` triangle closed form for `‖z‖ < 1`:
`((1 - y * z)/(1 - z))^{y/(1 - y)} * ((1 - z^2)/(1 - y^2 z^2))^{y^2/(1 - y^2)} → exp(z/(1 - z^2))`.
-/
theorem tendsto_posLe2D_one_add_at_one {z : ℂ} (hz : ‖z‖ < 1) :
    Tendsto (fun y : ℂ ↦
        ((1 - y * z) / (1 - z)) ^ (y / (1 - y)) *
          ((1 - z ^ 2) / (1 - y ^ 2 * z ^ 2)) ^ (y ^ 2 / (1 - y ^ 2)))
      (𝓝[≠] 1) (𝓝 (Complex.exp (z / (1 - z ^ 2)))) := by
  have hz2 : ‖z ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz (by decide)
  have hlim1 : Tendsto (fun y : ℂ ↦ ((1 - y * z) / (1 - z)) ^ (y / (1 - y)))
      (𝓝[≠] 1) (𝓝 (Complex.exp (z / (1 - z)))) := by
    have hinv := (tendsto_posLe2D_one_sub_at_one hz).inv₀ (Complex.exp_ne_zero _)
    have heq : (Complex.exp (z / (z - 1)))⁻¹ = Complex.exp (z / (1 - z)) := by
      rw [← Complex.exp_neg]; congr 1
      have hnz : 1 - z ≠ 0 := one_sub_ne_zero_of_norm_lt_one hz
      have hnz' : z - 1 ≠ 0 := sub_ne_zero.mpr (fun h ↦ by subst h; simp at hz)
      field_simp [hnz, hnz']; ring
    rw [heq] at hinv
    refine hinv.congr' ?_
    have hev : ∀ᶠ y : ℂ in 𝓝[≠] 1, ‖y * z‖ < 1 :=
      ((continuous_id.mul continuous_const).norm.continuousAt.eventually
        (gt_mem_nhds (by simpa using hz))).filter_mono nhdsWithin_le_nhds
    filter_upwards [hev] with y hyz
    rw [cpow_div_of_re_pos (one_sub_re_pos_of_norm_lt_one hz) (one_sub_re_pos_of_norm_lt_one hyz),
      cpow_div_of_re_pos (one_sub_re_pos_of_norm_lt_one hyz) (one_sub_re_pos_of_norm_lt_one hz),
      ← Complex.exp_neg]
    congr 1; ring
  have hsq : Tendsto (fun y : ℂ ↦ y ^ 2) (𝓝[≠] 1) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun y : ℂ ↦ y ^ 2) 1 := (continuous_pow 2).continuousAt
      exact (hc.tendsto.mono_left nhdsWithin_le_nhds).trans (by simp)
    · have hne : ∀ᶠ y : ℂ in 𝓝 (1 : ℂ), y ≠ -1 :=
        continuous_id.continuousAt.eventually_ne (by norm_num : (1 : ℂ) ≠ -1)
      filter_upwards [hne.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy_neg hy1 h
      exact (sq_eq_one_iff.mp h).elim hy1 hy_neg
  have hexp_eq : Complex.exp (z / (1 - z)) * Complex.exp (z ^ 2 / (z ^ 2 - 1)) =
      Complex.exp (z / (1 - z ^ 2)) := by
    rw [← Complex.exp_add]; congr 1
    have h1z : 1 - z ≠ 0 := one_sub_ne_zero_of_norm_lt_one hz
    have h1z2 : 1 - z ^ 2 ≠ 0 := one_sub_ne_zero_of_norm_lt_one hz2
    have h1pz : 1 + z ≠ 0 := fun h ↦ h1z2 (by linear_combination (1 - z) * h)
    have hz1p : z + 1 ≠ 0 := by rw [add_comm]; exact h1pz
    have hz1 : z - 1 ≠ 0 := fun h ↦ h1z (by linear_combination -h)
    have hz2_1 : z ^ 2 - 1 ≠ 0 := fun h ↦ h1z2 (by linear_combination -h)
    have hfac : z ^ 2 - 1 = (z - 1) * (z + 1) := by ring
    rw [hfac]; field_simp [h1z, h1z2, h1pz, hz1p, hz1, hz2_1]; ring
  simpa only [Function.comp_apply, hexp_eq] using
    hlim1.mul ((tendsto_posLe2D_one_sub_at_one hz2).comp hsq)

private lemma totient_double_summable {z : ℂ} (hz : ‖z‖ < 1) :
    Summable fun km : ℕ × ℕ ↦
      ((Nat.totient (km.1 + 1) : ℂ) / (km.1 + 1 : ℂ)) *
        (-(z ^ ((km.1 + 1) * (km.2 + 1)) / (km.2 + 1 : ℂ))) := by
  have hgeo : Summable fun km : ℕ × ℕ ↦ ‖z‖ * (‖z‖ ^ km.1 * ‖z‖ ^ km.2) := by
    have hs := summable_geometric_of_lt_one (norm_nonneg z) hz
    exact (hs.mul_of_nonneg hs (fun n ↦ pow_nonneg (norm_nonneg _) n)
      (fun n ↦ pow_nonneg (norm_nonneg _) n)).mul_left ‖z‖
  refine Summable.of_norm_bounded hgeo fun km ↦ ?_
  have htot : (Nat.totient (km.1 + 1) : ℝ) ≤ (km.1 + 1 : ℝ) := by
    exact_mod_cast Nat.totient_le (km.1 + 1)
  have hkm_le : km.1 + km.2 + 1 ≤ (km.1 + 1) * (km.2 + 1) := by nlinarith
  have hpow : ‖z‖ ^ ((km.1 + 1) * (km.2 + 1)) ≤ ‖z‖ * (‖z‖ ^ km.1 * ‖z‖ ^ km.2) :=
    (pow_le_pow_of_le_one (norm_nonneg z) hz.le hkm_le).trans_eq (by rw [pow_succ', pow_add])
  have h1 : ‖(Nat.totient (km.1 + 1) : ℂ) / (km.1 + 1 : ℂ)‖ ≤ 1 := by
    rw [norm_div, Complex.norm_natCast, ← Nat.cast_add_one, Complex.norm_natCast, Nat.cast_succ]
    exact div_le_one_of_le₀ htot (by positivity)
  have h2 : ‖-(z ^ ((km.1 + 1) * (km.2 + 1)) / (km.2 + 1 : ℂ))‖ ≤
      ‖z‖ ^ ((km.1 + 1) * (km.2 + 1)) := by
    rw [norm_neg, norm_div, norm_pow, ← Nat.cast_add_one, Complex.norm_natCast, Nat.cast_succ]
    exact div_le_self (pow_nonneg (norm_nonneg _) _) (by linarith [Nat.cast_nonneg (α := ℝ) km.2])
  rw [norm_mul]
  exact (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one).trans (by simpa only [one_mul] using hpow)

/-- Euler totient infinite product `∏_{k ≥ 1} (1 - z^k)^{φ(k)/k} = exp (z / (z - 1))` for
`‖z‖ < 1`. -/
theorem hasProd_one_sub_pow_totient_div {z : ℂ} (hz : ‖z‖ < 1) :
    HasProd (fun k : ℕ+ ↦ (1 - z ^ (k : ℕ)) ^ ((Nat.totient k : ℂ) / (k : ℂ)))
      (Complex.exp (z / (z - 1))) := by
  let f : ℕ × ℕ → ℂ := fun km ↦
    ((Nat.totient (km.1 + 1) : ℂ) / (km.1 + 1 : ℂ)) *
      (-(z ^ ((km.1 + 1) * (km.2 + 1)) / (km.2 + 1 : ℂ)))
  have hfs := totient_double_summable hz
  have hrow_k : ∀ k : ℕ, (∑' m : ℕ, f (k, m)) =
      ((Nat.totient (k + 1) : ℂ) / (k + 1 : ℂ)) * Complex.log (1 - z ^ (k + 1)) := fun k ↦ by
    have hzk : ‖z ^ (k + 1)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz (Nat.succ_ne_zero k)
    have hmul := (Complex.hasSum_taylorSeries_neg_log' hzk).neg.mul_left
      ((Nat.totient (k + 1) : ℂ) / (k + 1 : ℂ))
    rw [neg_neg] at hmul
    refine (hmul.congr_fun fun m ↦ ?_).tsum_eq
    simp only [f, pow_mul]
  have hfib : (∑' km : ℕ × ℕ, f km) = ∑' n : ℕ+, -(z ^ (n : ℕ)) := by
    let gfn : ℕ × ℕ → ℕ+ :=
      fun km ↦ ⟨(km.1 + 1) * (km.2 + 1), Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)⟩
    have hfw : (∑' c : ℕ+, ∑' b : ↥(gfn ⁻¹' {c}), f b.1) = ∑' km : ℕ × ℕ, f km :=
      (hfs.hasSum.tsum_fiberwise gfn).tsum_eq
    rw [← hfw]
    refine tsum_congr fun (n : ℕ+) ↦ ?_
    let s : Finset (ℕ × ℕ) := (Nat.divisors (n : ℕ)).image fun d ↦ (d - 1, (n : ℕ) / d - 1)
    have hs_set : (gfn ⁻¹' {n} : Set (ℕ × ℕ)) = (s : Set (ℕ × ℕ)) := by
      ext ⟨k₁, k₂⟩
      rw [Set.mem_preimage, Set.mem_singleton_iff, SetLike.mem_coe, Finset.mem_image]
      constructor
      · intro hkm
        have hmul : (k₁ + 1) * (k₂ + 1) = (n : ℕ) := congrArg PNat.val hkm
        refine ⟨k₁ + 1, Nat.mem_divisors.mpr ⟨⟨k₂ + 1, hmul.symm⟩, n.ne_zero⟩, ?_⟩
        have hdiv : (n : ℕ) / (k₁ + 1) = k₂ + 1 := by
          rw [← hmul, Nat.mul_div_cancel_left _ (Nat.succ_pos _)]
        exact Prod.ext (by simp) (by dsimp only; rw [hdiv, Nat.add_sub_cancel])
      · rintro ⟨d, hd, hkm⟩
        have hdp := Nat.pos_of_mem_divisors hd
        have hdd := Nat.dvd_of_mem_divisors hd
        have hqp : 0 < (n : ℕ) / d := Nat.div_pos (Nat.le_of_dvd n.pos hdd) hdp
        obtain ⟨hk1, hk2⟩ := Prod.ext_iff.mp hkm
        dsimp only at hk1 hk2
        apply PNat.eq
        change (k₁ + 1) * (k₂ + 1) = (n : ℕ)
        rw [← hk1, ← hk2, Nat.sub_add_cancel hdp, Nat.sub_add_cancel hqp, Nat.mul_div_cancel' hdd]
    have htsub := tsum_congr_set_coe f hs_set
    rw [htsub, Finset.tsum_subtype' s f]
    rw [Finset.sum_image (fun d₁ hd₁ d₂ hd₂ heq ↦ by
      have hp1 := Nat.pos_of_mem_divisors hd₁
      have hp2 := Nat.pos_of_mem_divisors hd₂
      have h1 : d₁ - 1 = d₂ - 1 := congrArg Prod.fst heq
      omega)]
    have hfib_sum : (∑ d ∈ Nat.divisors (n : ℕ), f (d - 1, (n : ℕ) / d - 1)) =
        -(z ^ (n : ℕ) / (n : ℂ)) * ∑ d ∈ Nat.divisors (n : ℕ), (Nat.totient d : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hdp := Nat.pos_of_mem_divisors hd
      have hdd := Nat.dvd_of_mem_divisors hd
      have hqp : 0 < (n : ℕ) / d := Nat.div_pos (Nat.le_of_dvd n.pos hdd) hdp
      have hmn : d * ((n : ℕ) / d) = (n : ℕ) := Nat.mul_div_cancel' hdd
      dsimp only [f]
      rw [← Nat.cast_add_one (d - 1), ← Nat.cast_add_one ((n : ℕ) / d - 1),
        Nat.sub_add_cancel hdp, Nat.sub_add_cancel hqp, hmn]
      have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hdp.ne'
      have hq0 : (((n : ℕ) / d : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hqp.ne'
      have hnc : (d : ℂ) * (((n : ℕ) / d : ℕ) : ℂ) = (n : ℂ) := by exact_mod_cast hmn
      have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.ne_zero
      have hdiv_eq : ((((n : ℕ) / d : ℕ) : ℂ))⁻¹ = (d : ℂ) / (n : ℂ) := by
        rw [eq_div_iff hn0, ← hnc, mul_comm (d : ℂ), ← mul_assoc, inv_mul_cancel₀ hq0, one_mul]
      calc
        (Nat.totient d : ℂ) / (d : ℂ) * -(z ^ (n : ℕ) / (((n : ℕ) / d : ℕ) : ℂ))
            = -(z ^ (n : ℕ) * ((((n : ℕ) / d : ℕ) : ℂ))⁻¹ / (d : ℂ)) * (Nat.totient d : ℂ) := by
                ring
        _ = -(z ^ (n : ℕ) * ((d : ℂ) / (n : ℂ)) / (d : ℂ)) * (Nat.totient d : ℂ) := by
              rw [hdiv_eq]
        _ = -(z ^ (n : ℕ) / (n : ℂ)) * (Nat.totient d : ℂ) := by
              congr 1; rw [mul_div_assoc', div_div, mul_comm (n : ℂ) (d : ℂ), ← div_div,
                mul_div_cancel_right₀ _ hd0]
    rw [hfib_sum, ← Nat.cast_sum, Nat.sum_totient]
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.ne_zero
    field_simp [hn0]
  have hz_sum : HasSum (fun n : ℕ+ ↦ -(z ^ (n : ℕ))) (z / (z - 1)) := by
    have hs1 : HasSum (fun n : ℕ ↦ z ^ (n + 1)) (z * (1 - z)⁻¹) := by
      simpa [pow_succ'] using (hasSum_geometric_of_norm_lt_one hz).mul_left z
    let e : ℕ ≃ ℕ+ := ⟨fun n ↦ ⟨n + 1, Nat.succ_pos n⟩, fun h ↦ h.1 - 1,
      fun _ ↦ rfl, fun h ↦ PNat.eq (Nat.sub_add_cancel h.2)⟩
    have hs1' : HasSum ((fun n : ℕ+ ↦ z ^ (n : ℕ)) ∘ e) (z * (1 - z)⁻¹) :=
      hs1.congr_fun fun n ↦ by dsimp [e]; rfl
    have hs2 := (e.hasSum_iff.mp hs1').neg
    have hval : -(z * (1 - z)⁻¹) = z / (z - 1) := by
      have h1z : 1 - z ≠ 0 := one_sub_ne_zero_of_norm_lt_one hz
      have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr (fun h ↦ by subst h; simp at hz)
      field_simp [h1z, hz1]; ring
    rwa [hval] at hs2
  have hs_k : Summable fun k : ℕ ↦
      ((Nat.totient (k + 1) : ℂ) / (k + 1 : ℂ)) * Complex.log (1 - z ^ (k + 1)) :=
    hfs.prod.congr hrow_k
  have hsum_k : HasSum (fun k : ℕ ↦
      ((Nat.totient (k + 1) : ℂ) / (k + 1 : ℂ)) * Complex.log (1 - z ^ (k + 1)))
      (z / (z - 1)) := by
    have hsum_f : (∑' k : ℕ, ∑' m : ℕ, f (k, m)) = z / (z - 1) := by
      rw [← hz_sum.tsum_eq, ← hfib, hfs.tsum_prod' (fun k ↦ hfs.prod_factor k)]
    have hsum_f' : (∑' k : ℕ, ((Nat.totient (k + 1) : ℂ) / (k + 1 : ℂ)) *
        Complex.log (1 - z ^ (k + 1))) = z / (z - 1) :=
      (tsum_congr hrow_k).symm.trans hsum_f
    exact hsum_f' ▸ hs_k.hasSum
  have hprod_k : HasProd (fun k : ℕ ↦
      (1 - z ^ (k + 1)) ^ ((Nat.totient (k + 1) : ℂ) / (k + 1 : ℂ)))
      (Complex.exp (z / (z - 1))) := by
    refine hsum_k.cexp.congr_fun fun k ↦ ?_
    have hzk : ‖z ^ (k + 1)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz (Nat.succ_ne_zero k)
    dsimp only [Function.comp_apply]
    rw [mul_comm, cexp_log_one_sub_mul hzk]
  let e : ℕ ≃ ℕ+ := ⟨fun n ↦ ⟨n + 1, Nat.succ_pos n⟩, fun h ↦ h.1 - 1,
    fun _ ↦ rfl, fun h ↦ PNat.eq (Nat.sub_add_cancel h.2)⟩
  have hprod_k' : HasProd ((fun k : ℕ+ ↦ (1 - z ^ (k : ℕ)) ^ ((Nat.totient k : ℂ) / (k : ℂ))) ∘ e)
      (Complex.exp (z / (z - 1))) :=
    hprod_k.congr_fun fun k ↦ by
      dsimp only [Function.comp_apply, e]
      change (1 - z ^ (k + 1)) ^ ((Nat.totient (k + 1) : ℂ) / ((k + 1 : ℕ) : ℂ)) = _
      push_cast; rfl
  exact e.hasProd_iff.mp hprod_k'

/-- Euler totient infinite product (`tprod` form):
`∏_{k ≥ 1} (1 - z^k)^{φ(k)/k} = exp (z / (z - 1))`. -/
theorem tprod_one_sub_pow_totient_div {z : ℂ} (hz : ‖z‖ < 1) :
    (∏' k : ℕ+, (1 - z ^ (k : ℕ)) ^ ((Nat.totient k : ℂ) / (k : ℂ))) =
      Complex.exp (z / (z - 1)) :=
  (hasProd_one_sub_pow_totient_div hz).tprod_eq

/-- Positive-sign Euler totient infinite product (`HasProd` form):
`∏_{k ≥ 1} (1 + z^k)^{φ(k)/k} = exp (z / (1 - z^2))` for `‖z‖ < 1`. -/
theorem hasProd_one_add_pow_totient_div {z : ℂ} (hz : ‖z‖ < 1) :
    HasProd (fun k : ℕ+ ↦ (1 + z ^ (k : ℕ)) ^ ((Nat.totient k : ℂ) / (k : ℂ)))
      (Complex.exp (z / (1 - z ^ 2))) := by
  have hz2 : ‖z ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz (by decide)
  have hdiv := (hasProd_one_sub_pow_totient_div hz2).div₀ (hasProd_one_sub_pow_totient_div hz)
    (Complex.exp_ne_zero _)
  have hexp_eq : Complex.exp (z ^ 2 / (z ^ 2 - 1)) / Complex.exp (z / (z - 1)) =
      Complex.exp (z / (1 - z ^ 2)) := by
    rw [← Complex.exp_sub]
    refine congrArg Complex.exp ?_
    have h1z2 : 1 - z ^ 2 ≠ 0 := one_sub_ne_zero_of_norm_lt_one hz2
    have h1pz : 1 + z ≠ 0 := fun h ↦ h1z2 (by linear_combination (1 - z) * h)
    have hz1p : z + 1 ≠ 0 := by rw [add_comm]; exact h1pz
    have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr (fun h ↦ by subst h; simp at hz)
    have hz2_1 : z ^ 2 - 1 ≠ 0 := fun h ↦ h1z2 (by linear_combination -h)
    have hfac : z ^ 2 - 1 = (z - 1) * (z + 1) := by ring
    rw [hfac]; field_simp [hz1, h1pz, hz1p, h1z2, hz2_1]; ring
  rw [← hexp_eq]
  refine hdiv.congr_fun fun k ↦ ?_
  have hzk : ‖z ^ (k : ℕ)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz k.ne_zero
  rw [one_add_cpow_eq_one_sub_sq_div hzk, ← pow_mul, mul_comm (k : ℕ) 2, pow_mul]

/-- Positive-sign Euler totient infinite product (`tprod` form):
`∏_{k ≥ 1} (1 + z^k)^{φ(k)/k} = exp (z / (1 - z^2))` for `‖z‖ < 1`. -/
theorem tprod_one_add_pow_totient_div {z : ℂ} (hz : ‖z‖ < 1) :
    (∏' k : ℕ+, (1 + z ^ (k : ℕ)) ^ ((Nat.totient k : ℂ) / (k : ℂ))) =
      Complex.exp (z / (1 - z ^ 2)) :=
  (hasProd_one_add_pow_totient_div hz).tprod_eq

/-- Hessenberg-determinant Taylor expansion of `∏_{k ≥ 1} (1 - z^k)^{φ(k)/k}` on `‖z‖ < 1`. -/
theorem tprod_one_sub_pow_totient_div_eq_tsum_campbellExp {z : ℂ} (hz : ‖z‖ < 1) :
    (∏' k : ℕ+, (1 - z ^ (k : ℕ)) ^ ((Nat.totient k : ℂ) / (k : ℂ))) =
      ∑' n : ℕ, (campbellExpMatrix (fun k ↦ -(k : ℂ)) n).det / (n ! : ℂ) * z ^ n := by
  rw [tprod_one_sub_pow_totient_div hz]
  have hts := tsum_campbellExp_of_poly_bound (g := fun k ↦ -(k : ℂ)) (C := 1) (d := 1)
    (fun k ↦ by
      rw [norm_neg, ← Nat.cast_add_one, Complex.norm_natCast]
      simp [Nat.cast_add_one]) hz
  rw [hts]; congr 1
  have h1 : HasSum (fun n : ℕ ↦ z ^ (n + 1)) (z * (1 - z)⁻¹) := by
    simpa [pow_succ'] using (hasSum_geometric_of_norm_lt_one hz).mul_left z
  have h2 := h1.neg
  have heq : (fun n : ℕ ↦ -(z ^ (n + 1))) =
      fun k : ℕ ↦ (-(k + 1 : ℂ)) * z ^ (k + 1) / (k + 1 : ℂ) := by
    ext1 k
    have hk : (k + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    field_simp [hk]
  have hval : -(z * (1 - z)⁻¹) = z / (z - 1) := by
    have h1z : 1 - z ≠ 0 := one_sub_ne_zero_of_norm_lt_one hz
    have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr (fun h ↦ by subst h; simp at hz)
    field_simp [h1z, hz1]; ring
  rw [heq, hval] at h2
  exact h2.tsum_eq.symm.trans (tsum_congr fun k ↦ by simp [Nat.cast_add_one])

/-- Hessenberg-determinant Taylor expansion of `∏_{k ≥ 1} (1 + z^k)^{φ(k)/k}` on `‖z‖ < 1`. -/
theorem tprod_one_add_pow_totient_div_eq_tsum_campbellExp {z : ℂ} (hz : ‖z‖ < 1) :
    (∏' k : ℕ+, (1 + z ^ (k : ℕ)) ^ ((Nat.totient k : ℂ) / (k : ℂ))) =
      ∑' n : ℕ, (campbellExpMatrix (fun k ↦ if Odd k then (k : ℂ) else 0) n).det /
        (n ! : ℂ) * z ^ n := by
  rw [tprod_one_add_pow_totient_div hz]
  have hts := tsum_campbellExp_of_poly_bound
    (g := fun k ↦ if Odd k then (k : ℂ) else 0) (C := 1) (d := 1)
    (fun k ↦ by
      split_ifs
      · rw [← Nat.cast_add_one, Complex.norm_natCast]; simp [Nat.cast_add_one]
      · simp only [norm_zero, pow_one, one_mul]; positivity) hz
  rw [hts]; congr 1
  have hz2 : ‖z ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz (by decide)
  have h1 : HasSum (fun n : ℕ ↦ z ^ (2 * n + 1)) (z / (1 - z ^ 2)) := by
    have hs := (hasSum_geometric_of_norm_lt_one hz2).mul_left z
    rw [show z * (1 - z ^ 2)⁻¹ = z / (1 - z ^ 2) from div_eq_mul_inv _ _] at hs
    refine hs.congr_fun fun n ↦ by rw [pow_succ', pow_mul]
  let f : ℕ → ℂ := fun k ↦ (if Odd (k + 1) then (k + 1 : ℂ) else 0) * z ^ (k + 1) / (k + 1 : ℂ)
  have hemb : Function.Injective (fun n : ℕ ↦ 2 * n) := fun _ _ h ↦ by
    dsimp only at h; omega
  have h2 : HasSum f (z / (1 - z ^ 2)) := by
    refine (hemb.hasSum_iff fun k hk ↦ ?_).mp ?_
    · have heven : ¬Odd (k + 1) := by
        rw [Nat.not_odd_iff_even]
        simp only [Set.mem_range, not_exists] at hk
        rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, rfl⟩
        · exact False.elim (hk m (by rw [hm, two_mul]))
        · exact ⟨m + 1, by ring⟩
      simp [f, heven]
    · refine h1.congr_fun fun n ↦ ?_
      have hk0 : (2 * n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (2 * n)
      dsimp only [Function.comp_apply, f]
      split_ifs with hodd
      · push_cast; field_simp [hk0]
      · exact False.elim (hodd ⟨n, rfl⟩)
  exact h2.tsum_eq.symm.trans (tsum_congr fun k ↦ by simp [f, Nat.cast_add_one])

private lemma tsum_posLe2D_a1_b0 {y z : ℂ} (hz : ‖z‖ < 1) (hyz : ‖y * z‖ < 1) :
    (∑' n : ℕ+, (∑ m ∈ Finset.Icc 1 (n : ℕ), y ^ m / (m : ℂ) ^ (1 : ℂ)) *
        z ^ (n : ℕ) / (n : ℂ) ^ (0 : ℂ)) =
      (1 - z)⁻¹ * (-Complex.log (1 - y * z)) := by
  let f : ℕ × ℕ → ℂ := fun mp ↦ y ^ (mp.1 + 1) / (mp.1 + 1 : ℂ) * z ^ (mp.1 + 1 + mp.2)
  let ρ : ℝ := max ‖z‖ ‖y * z‖
  have hρ0 : 0 ≤ ρ := le_trans (norm_nonneg z) (le_max_left _ _)
  have hρ1 : ρ < 1 := max_lt hz hyz
  have hfs : Summable f := by
    have hnorm : Summable fun mp : ℕ × ℕ ↦ ρ ^ (mp.1 + 1) * ‖z‖ ^ mp.2 := by
      have hs1 := (summable_geometric_of_lt_one hρ0 hρ1).mul_left ρ
      have hs2 := summable_geometric_of_lt_one (norm_nonneg z) hz
      refine (hs1.mul_of_nonneg hs2 (fun _ ↦ mul_nonneg hρ0 (pow_nonneg hρ0 _))
        (fun _ ↦ pow_nonneg (norm_nonneg _) _)).congr fun mp ↦ ?_
      rw [pow_succ']
    refine Summable.of_norm_bounded hnorm fun mp ↦ ?_
    have hyz_pow : ‖y‖ ^ (mp.1 + 1) * ‖z‖ ^ (mp.1 + 1) ≤ ρ ^ (mp.1 + 1) := by
      rw [← mul_pow, ← norm_mul]; exact pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _
    have hdiv : ‖y‖ ^ (mp.1 + 1) / ((mp.1 : ℝ) + 1) ≤ ‖y‖ ^ (mp.1 + 1) :=
      div_le_self (pow_nonneg (norm_nonneg _) _) (by linarith [Nat.cast_nonneg (α := ℝ) mp.1])
    calc
      ‖f mp‖ = ‖y‖ ^ (mp.1 + 1) / ((mp.1 : ℝ) + 1) * (‖z‖ ^ (mp.1 + 1) * ‖z‖ ^ mp.2) := by
        simp only [f, norm_div, norm_mul, norm_pow, pow_add]
        rw [← Nat.cast_add_one, Complex.norm_natCast, Nat.cast_add_one]
      _ ≤ ‖y‖ ^ (mp.1 + 1) * ‖z‖ ^ (mp.1 + 1) * ‖z‖ ^ mp.2 := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hdiv (by positivity)
      _ ≤ ρ ^ (mp.1 + 1) * ‖z‖ ^ mp.2 :=
        mul_le_mul_of_nonneg_right hyz_pow (pow_nonneg (norm_nonneg _) _)
  have h1 : (∑' mp : ℕ × ℕ, f mp) = (1 - z)⁻¹ * (-Complex.log (1 - y * z)) := by
    rw [hfs.tsum_prod' (fun m ↦ hfs.prod_factor m)]
    have hinner : ∀ m : ℕ, (∑' p : ℕ, f (m, p)) =
        (1 - z)⁻¹ * ((y * z) ^ (m + 1) / (m + 1 : ℂ)) := fun m ↦ by
      have hs := (hasSum_geometric_of_norm_lt_one hz).mul_left
        (y ^ (m + 1) / (m + 1 : ℂ) * z ^ (m + 1))
      have heq : (∑' p : ℕ, f (m, p)) = y ^ (m + 1) / (m + 1 : ℂ) * z ^ (m + 1) * (1 - z)⁻¹ := by
        rw [← hs.tsum_eq]
        exact tsum_congr fun p ↦ by simp only [f, pow_add]; ring
      rw [heq, mul_pow]; ring
    simp_rw [hinner, tsum_mul_left, (Complex.hasSum_taylorSeries_neg_log' hyz).tsum_eq]
  have h2 : (∑' mp : ℕ × ℕ, f mp) =
      ∑' n : ℕ+, (∑ m ∈ Finset.Icc 1 (n : ℕ), y ^ m / (m : ℂ) ^ (1 : ℂ)) *
        z ^ (n : ℕ) / (n : ℂ) ^ (0 : ℂ) := by
    let gfn : ℕ × ℕ → ℕ+ := fun mp ↦ ⟨mp.1 + 1 + mp.2, by omega⟩
    have hfw : (∑' c : ℕ+, ∑' b : ↥(gfn ⁻¹' {c}), f b.1) = ∑' mp : ℕ × ℕ, f mp :=
      (hfs.hasSum.tsum_fiberwise gfn).tsum_eq
    rw [← hfw]
    refine tsum_congr fun (n : ℕ+) ↦ ?_
    let s : Finset (ℕ × ℕ) := (Finset.range (n : ℕ)).image fun m ↦ (m, (n : ℕ) - 1 - m)
    have hs_set : (gfn ⁻¹' {n} : Set (ℕ × ℕ)) = (s : Set (ℕ × ℕ)) := by
      ext ⟨m₁, m₂⟩
      rw [Set.mem_preimage, Set.mem_singleton_iff, SetLike.mem_coe, Finset.mem_image]
      constructor
      · intro hmp
        have hsum : m₁ + 1 + m₂ = (n : ℕ) := congrArg PNat.val hmp
        exact ⟨m₁, Finset.mem_range.mpr (by omega), Prod.ext rfl (by omega)⟩
      · rintro ⟨m, hm, hmp⟩
        have hm' : m < (n : ℕ) := Finset.mem_range.mp hm
        have hm1 : m = m₁ := congrArg Prod.fst hmp
        have hm2 : (n : ℕ) - 1 - m = m₂ := congrArg Prod.snd hmp
        apply PNat.eq
        change m₁ + 1 + m₂ = (n : ℕ)
        omega
    rw [tsum_congr_set_coe f hs_set, Finset.tsum_subtype' s f]
    rw [Finset.sum_image (fun a _ b _ h ↦ congrArg Prod.fst h)]
    have hleft : (∑ m ∈ Finset.range (n : ℕ), f (m, (n : ℕ) - 1 - m)) =
        (∑ m ∈ Finset.range (n : ℕ), y ^ (m + 1) / (m + 1 : ℂ)) * z ^ (n : ℕ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmn : m < (n : ℕ) := Finset.mem_range.mp hm
      simp [f, show m + 1 + ((n : ℕ) - 1 - m) = (n : ℕ) by omega]
    rw [hleft]
    simp only [Complex.cpow_zero, div_one, Complex.cpow_one]
    congr 1; symm
    have hshift := Finset.sum_Ico_eq_sum_range (fun m ↦ y ^ m / (m : ℂ)) 1 ((n : ℕ) + 1)
    rw [← Finset.Ico_succ_right_eq_Icc, Order.succ_eq_add_one]
    simpa [Nat.add_sub_cancel, add_comm 1] using hshift
  exact h2.symm.trans h1

/-- Closed form (`HasProd`) for `(1 - y^j z^k)^{-1/j}` over `1 ≤ j ≤ k`, `gcd(j, k) = 1` when
`‖z‖ < 1`, `‖y * z‖ < 1`. -/
theorem hasProd_posLe2D_inv_pow_fst_inv {y z : ℂ} (hz : ‖z‖ < 1) (hyz : ‖y * z‖ < 1) :
    HasProd (fun p : {p : ℕ × ℕ // 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ Nat.Coprime p.1 p.2} ↦
        ((1 - y ^ p.1.1 * z ^ p.1.2)⁻¹) ^ (p.1.1 : ℂ)⁻¹)
      (((1 - y * z)⁻¹) ^ (1 - z)⁻¹) := by
  have h := hasProd_posLe2D_of_norm_mul_lt_one (a := 1) (b := 0) hz hyz (add_zero 1)
  have hcongr : (fun p : {p : ℕ × ℕ // 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ Nat.Coprime p.1 p.2} ↦
      ((1 - y ^ p.1.1 * z ^ p.1.2)⁻¹) ^ (p.1.1 : ℂ)⁻¹) =
      fun p ↦ ((1 - y ^ p.1.1 * z ^ p.1.2)⁻¹) ^
        ((p.1.1 : ℂ) ^ (1 : ℂ) * (p.1.2 : ℂ) ^ (0 : ℂ))⁻¹ := by
    ext1 p; simp
  rw [hcongr]
  rwa [tsum_posLe2D_a1_b0 hz hyz, mul_comm (1 - z)⁻¹, cexp_neg_log_one_sub_mul hyz] at h

/-- Closed form (`tprod`) for `(1 - y^j z^k)^{-1/j}` over `1 ≤ j ≤ k`, `gcd(j, k) = 1`. -/
theorem tprod_posLe2D_inv_pow_fst_inv {y z : ℂ} (hz : ‖z‖ < 1) (hyz : ‖y * z‖ < 1) :
    (∏' p : {p : ℕ × ℕ // 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ Nat.Coprime p.1 p.2},
        ((1 - y ^ p.1.1 * z ^ p.1.2)⁻¹) ^ (p.1.1 : ℂ)⁻¹) =
      ((1 - y * z)⁻¹) ^ (1 - z)⁻¹ :=
  (hasProd_posLe2D_inv_pow_fst_inv hz hyz).tprod_eq

/-- Reciprocal closed form (`HasProd`) for `(1 - y^j z^k)^{1/j}` over `1 ≤ j ≤ k`,
`gcd(j, k) = 1`. -/
theorem hasProd_posLe2D_one_sub_pow_fst_inv {y z : ℂ} (hz : ‖z‖ < 1) (hyz : ‖y * z‖ < 1) :
    HasProd (fun p : {p : ℕ × ℕ // 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ Nat.Coprime p.1 p.2} ↦
        (1 - y ^ p.1.1 * z ^ p.1.2) ^ (p.1.1 : ℂ)⁻¹)
      ((1 - y * z) ^ (1 - z)⁻¹) := by
  have h := (hasProd_posLe2D_inv_pow_fst_inv hz hyz).inv₀ (by
    rw [Complex.cpow_def_of_ne_zero (inv_ne_zero (one_sub_ne_zero_of_norm_lt_one hyz))]
    exact Complex.exp_ne_zero _)
  refine (h.congr_fun fun p ↦ ?_).trans_eq ?_
  · have hm := norm_pow_mul_pow_lt_one_2D hz hyz (le_trans p.2.1 p.2.2.1) p.2.2.1
    have harg := Complex.slitPlane_arg_ne_pi (one_sub_mem_slitPlane_of_norm_lt_one hm)
    rw [Complex.inv_cpow _ _ harg, inv_inv]
  · have harg := Complex.slitPlane_arg_ne_pi (one_sub_mem_slitPlane_of_norm_lt_one hyz)
    rw [Complex.inv_cpow _ _ harg, inv_inv]

/-- Reciprocal closed form (`tprod`) for `(1 - y^j z^k)^{1/j}` over `1 ≤ j ≤ k`,
`gcd(j, k) = 1`. -/
theorem tprod_posLe2D_one_sub_pow_fst_inv {y z : ℂ} (hz : ‖z‖ < 1) (hyz : ‖y * z‖ < 1) :
    (∏' p : {p : ℕ × ℕ // 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ Nat.Coprime p.1 p.2},
        (1 - y ^ p.1.1 * z ^ p.1.2) ^ (p.1.1 : ℂ)⁻¹) =
      (1 - y * z) ^ (1 - z)⁻¹ :=
  (hasProd_posLe2D_one_sub_pow_fst_inv hz hyz).tprod_eq

/-- Sign-flipped closed form for `(1 + y^j z^k)^{1/j}` over `1 ≤ j ≤ k`, `gcd(j, k) = 1` when
`‖z‖ < 1`, `‖y * z‖ < 1`. -/
theorem tprod_posLe2D_one_add_pow_fst_inv {y z : ℂ} (hz : ‖z‖ < 1) (hyz : ‖y * z‖ < 1) :
    (∏' p : {p : ℕ × ℕ // 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ Nat.Coprime p.1 p.2},
        (1 + y ^ p.1.1 * z ^ p.1.2) ^ (p.1.1 : ℂ)⁻¹) =
      (1 - y ^ 2 * z ^ 2) ^ (1 - z ^ 2)⁻¹ / (1 - y * z) ^ (1 - z)⁻¹ := by
  have hz2 : ‖z ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz (by decide)
  have hyz2 : ‖y ^ 2 * z ^ 2‖ < 1 := by
    rw [← mul_pow, norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hyz (by decide)
  have hprod := (hasProd_posLe2D_one_sub_pow_fst_inv hz2 hyz2).mul
    (hasProd_posLe2D_inv_pow_fst_inv hz hyz)
  refine (hprod.congr_fun fun p ↦ ?_).tprod_eq.trans ?_
  · have hm := norm_pow_mul_pow_lt_one_2D hz hyz (le_trans p.2.1 p.2.2.1) p.2.2.1
    rw [one_add_cpow_eq_one_sub_sq_div hm,
      Complex.inv_cpow _ _ (Complex.slitPlane_arg_ne_pi (one_sub_mem_slitPlane_of_norm_lt_one hm))]
    have hsq : (y ^ 2) ^ p.1.1 * (z ^ 2) ^ p.1.2 = (y ^ p.1.1 * z ^ p.1.2) ^ 2 := by ring
    rw [hsq, div_eq_mul_inv]
  · have harg := Complex.slitPlane_arg_ne_pi (one_sub_mem_slitPlane_of_norm_lt_one hyz)
    rw [Complex.inv_cpow _ _ harg, div_eq_mul_inv]

/-- Specialization `z = 1/2` of the `(j, k)`-product `(1 - y^j / 2^k)^{1/j}` for `‖y‖ < 2`:
`(1 - y / 2) ^ 2 = 1 - y + y ^ 2 / 4`. -/
theorem tprod_posLe2D_one_sub_half_z {y : ℂ} (hy : ‖y‖ < 2) :
    (∏' p : {p : ℕ × ℕ // 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ Nat.Coprime p.1 p.2},
        (1 - y ^ p.1.1 / 2 ^ p.1.2) ^ (p.1.1 : ℂ)⁻¹) = (1 - y / 2) ^ 2 ∧
    (1 - y / 2) ^ 2 = 1 - y + y ^ 2 / 4 := by
  have hz : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hyz : ‖y * (1 / 2 : ℂ)‖ < 1 := by
    rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]; linarith
  have ht := tprod_posLe2D_one_sub_pow_fst_inv hz hyz
  have hcongr : (fun p : {p : ℕ × ℕ // 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ Nat.Coprime p.1 p.2} ↦
      (1 - y ^ p.1.1 / 2 ^ p.1.2) ^ (p.1.1 : ℂ)⁻¹) =
      fun p ↦ (1 - y ^ p.1.1 * (1 / 2 : ℂ) ^ p.1.2) ^ (p.1.1 : ℂ)⁻¹ := by
    ext1 p; simp [div_eq_mul_inv]
  have hexp : ((1 - (1 / 2 : ℂ))⁻¹) = ((2 : ℕ) : ℂ) := by norm_num
  rw [hcongr, ht, hexp, Complex.cpow_natCast, show y * (1 / 2 : ℂ) = y / 2 by ring]
  exact ⟨rfl, by ring⟩

/-- Specialization `z = 1/2` of the positive-sign `(j, k)`-product `(1 + y^j / 2^k)^{1/j}` for
`‖y‖ < 2`. -/
theorem tprod_posLe2D_one_add_half_z {y : ℂ} (hy : ‖y‖ < 2) :
    (∏' p : {p : ℕ × ℕ // 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ Nat.Coprime p.1 p.2},
        (1 + y ^ p.1.1 / 2 ^ p.1.2) ^ (p.1.1 : ℂ)⁻¹) =
      (1 - y ^ 2 / 4) ^ (4 / 3 : ℂ) / (1 - y / 2) ^ 2 ∧
    (1 - y ^ 2 / 4) ^ (4 / 3 : ℂ) / (1 - y / 2) ^ 2 =
      (4 - y ^ 2) ^ (4 / 3 : ℂ) / ((4 : ℂ) ^ (1 / 3 : ℂ) * (2 - y) ^ 2) := by
  have hz : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hyz : ‖y * (1 / 2 : ℂ)‖ < 1 := by
    rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]; linarith
  have ht := tprod_posLe2D_one_add_pow_fst_inv hz hyz
  have hcongr : (fun p : {p : ℕ × ℕ // 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ Nat.Coprime p.1 p.2} ↦
      (1 + y ^ p.1.1 / 2 ^ p.1.2) ^ (p.1.1 : ℂ)⁻¹) =
      fun p ↦ (1 + y ^ p.1.1 * (1 / 2 : ℂ) ^ p.1.2) ^ (p.1.1 : ℂ)⁻¹ := by
    ext1 p; simp [div_eq_mul_inv]
  have he1 : (1 - (1 / 2 : ℂ) ^ 2)⁻¹ = (4 / 3 : ℂ) := by norm_num
  have he2 : (1 - (1 / 2 : ℂ))⁻¹ = ((2 : ℕ) : ℂ) := by norm_num
  rw [hcongr, ht, he1, he2, Complex.cpow_natCast, show y ^ 2 * (1 / 2 : ℂ) ^ 2 = y ^ 2 / 4 by ring,
    show y * (1 / 2 : ℂ) = y / 2 by ring]
  refine ⟨rfl, ?_⟩
  have hy2 : ‖y ^ 2 / 4‖ < 1 := by
    rw [norm_div, norm_pow, show ‖(4 : ℂ)‖ = 4 by norm_num]; nlinarith [norm_nonneg y]
  have hre_num : 0 < (4 - y ^ 2).re := by
    have h := one_sub_re_pos_of_norm_lt_one hy2
    have h4 : (4 - y ^ 2).re = 4 * (1 - y ^ 2 / 4).re := by
      simp [Complex.sub_re, Complex.div_ofNat]
      ring
    linarith
  have hnum_div : (1 - y ^ 2 / 4) ^ (4 / 3 : ℂ) =
      (4 - y ^ 2) ^ (4 / 3 : ℂ) / (4 : ℂ) ^ (4 / 3 : ℂ) := by
    rw [show 1 - y ^ 2 / 4 = (4 - y ^ 2) / 4 by ring,
      cpow_div_of_re_pos hre_num (by norm_num : (0 : ℝ) < (4 : ℂ).re), sub_mul, Complex.exp_sub,
      ← Complex.cpow_def_of_ne_zero (fun h0 ↦ by
        rw [h0, Complex.zero_re] at hre_num; exact lt_irrefl 0 hre_num),
      ← Complex.cpow_def_of_ne_zero (by norm_num : (4 : ℂ) ≠ 0)]
  have h4pow : (4 : ℂ) ^ (4 / 3 : ℂ) = (4 : ℂ) * (4 : ℂ) ^ (1 / 3 : ℂ) := by
    rw [show (4 / 3 : ℂ) = 1 + 1 / 3 by norm_num, Complex.cpow_add _ _ (by norm_num),
      Complex.cpow_one]
  rw [hnum_div, h4pow, div_div,
    show (4 : ℂ) * (4 : ℂ) ^ (1 / 3 : ℂ) * (1 - y / 2) ^ 2 =
      (4 : ℂ) ^ (1 / 3 : ℂ) * (4 * (1 - y / 2) ^ 2) by ring,
    show (4 : ℂ) * (1 - y / 2) ^ 2 = (2 - y) ^ 2 by ring]

end Section3_2D


end Papers.arxiv_2309_16094
