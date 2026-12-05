/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Murmann, Marcel Schmidt, "Harris'
   criterion and Hardy inequalites on graphs", arXiv:2303.07092,
   https://arxiv.org/abs/2303.07092v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_07092.SphericallySymmetricTrees

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Asymptotic Comparability and Radial Analytic Helpers on Trees

Shared definitions and analytic/sphere-sum lemmas supporting Examples 6.4 and 6.5
(`lines 1174–1249`) of *Harris' criterion and Hardy inequalities on graphs* (`arXiv:2303.07092`):
asymptotic comparability `IsAsympFrom`, power-series tail comparisons, radial `sphereSum`
summability bridges, and tail-sequence `treeAlpha` properties.

## Main declarations

* **Asymptotic comparability**: `IsAsympFrom`, `isAsympFrom_def`, `isAsympFrom_iff`,
  `IsAsympFrom.symm`.
* **Power-series and radial helpers**: `natCast_le_succ_le_two_mul`, `tsum_shift_rpow_bounds`,
  `not_summable_succ_rpow_of_neg_one_le`, `summable_succ_rpow_iff`,
  `tendsto_natCast_rpow_atTop`, `sphereSum_nonneg`, `sphereSum_zero_eq`,
  `summable_mul_iff_summable_sphereSum_mul`, `sphereSum_abs_rpow_div_delta_eq`,
  `treeAlphaTail_props`, `memEllP_div_of_summable_sphereSum_ratio`,
  `nonneg_rpow_laplacian_of_one_le_mul`, `isSphericallySymmetric_dist_ite`,
  `sphereSum_rpow_indicator_sphere_one`.

## Source correspondence

* Subsection 6.3 (`line 1174`): `f(n) ≍ g(n)` for `n ≥ K`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2303_07092

/-! ### Asymptotic comparability from a threshold -/

section AsympFrom

/-- Two sequences `f, g : ℕ → ℝ` are comparable from `K : ℕ` (`f(n) ≍ g(n)` for `n ≥ K`) if
there exist positive constants `c, C > 0` with `c * f n ≤ g n ≤ C * f n` for all `n ≥ K`. -/
def IsAsympFrom (K : ℕ) (f g : ℕ → ℝ) : Prop :=
  ∃ c > 0, ∃ C > 0, ∀ n ≥ K, c * f n ≤ g n ∧ g n ≤ C * f n

/-- Unfolding identity for `IsAsympFrom`. -/
lemma isAsympFrom_def (K : ℕ) (f g : ℕ → ℝ) :
    IsAsympFrom K f g ↔ ∃ c > 0, ∃ C > 0, ∀ n ≥ K, c * f n ≤ g n ∧ g n ≤ C * f n :=
  Iff.rfl

/-- Simplification equivalence for `IsAsympFrom`. -/
@[simp]
lemma isAsympFrom_iff (K : ℕ) (f g : ℕ → ℝ) :
    IsAsympFrom K f g ↔ ∃ c > 0, ∃ C > 0, ∀ n ≥ K, c * f n ≤ g n ∧ g n ≤ C * f n :=
  Iff.rfl

/-- Symmetry of asymptotic comparability: if `f(n) ≍ g(n)` for `n ≥ K`, then `g(n) ≍ f(n)` for
`n ≥ K`. -/
theorem IsAsympFrom.symm {K : ℕ} {f g : ℕ → ℝ} (h : IsAsympFrom K f g) : IsAsympFrom K g f := by
  obtain ⟨c, hc, C, hC, hfg⟩ := h
  refine ⟨C⁻¹, inv_pos.mpr hC, c⁻¹, inv_pos.mpr hc, fun n hn ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hfg n hn
  exact ⟨(inv_mul_le_iff₀ hC).mpr h2, (le_inv_mul_iff₀ hc).mpr h1⟩

end AsympFrom

/-! ### Analytic comparison and series helpers -/

section AnalyticHelpers

lemma natCast_le_succ_le_two_mul {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ≤ (n + 1 : ℝ) ∧ (n + 1 : ℝ) ≤ 2 * (n : ℝ) := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨by linarith, by linarith⟩

private lemma rpow_succ_sub_bounds {s x : ℝ} (hs : 1 < s) (hx : 0 < x) :
    (s - 1) * (x + 1) ^ (-s) ≤ x ^ (1 - s) - (x + 1) ^ (1 - s) ∧
      x ^ (1 - s) - (x + 1) ^ (1 - s) ≤ (s - 1) * x ^ (-s) := by
  let f : ℝ → ℝ := fun t ↦ t ^ (1 - s)
  let f' : ℝ → ℝ := fun t ↦ (1 - s) * t ^ (-s)
  have hcont : ContinuousOn f (Icc x (x + 1)) := fun t ht ↦
    (Real.continuousAt_rpow_const t (1 - s)
      (Or.inl (lt_of_lt_of_le hx ht.1).ne')).continuousWithinAt
  have hderiv : ∀ t ∈ Ioo x (x + 1), HasDerivAt f (f' t) t := by
    intro t ht
    have h := Real.hasDerivAt_rpow_const (x := t) (p := 1 - s) (Or.inl (lt_trans hx ht.1).ne')
    simpa [f, f', show (1 - s) - 1 = -s by ring] using h
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' (by linarith : x < x + 1) hcont hderiv
  have hc_pos : 0 < c := lt_trans hx hc.1
  have hsub_eq : x ^ (1 - s) - (x + 1) ^ (1 - s) = (s - 1) * c ^ (-s) := by
    change f' c = (f (x + 1) - f x) / (x + 1 - x) at hslope
    simp only [f, f', show x + 1 - x = (1 : ℝ) by ring, div_one] at hslope
    linarith
  have hlo : (x + 1) ^ (-s) ≤ c ^ (-s) :=
    Real.rpow_le_rpow_of_nonpos hc_pos hc.2.le (by linarith)
  have hhi : c ^ (-s) ≤ x ^ (-s) :=
    Real.rpow_le_rpow_of_nonpos hx hc.1.le (by linarith)
  rw [hsub_eq]
  exact ⟨mul_le_mul_of_nonneg_left hlo (by linarith), mul_le_mul_of_nonneg_left hhi (by linarith)⟩

lemma tsum_shift_rpow_bounds {s : ℝ} (hs : 1 < s) (n : ℕ) :
    (s - 1)⁻¹ * (n + 1 : ℝ) ^ (1 - s) ≤ ∑' j : ℕ, (n + j + 1 : ℝ) ^ (-s) ∧
      (1 ≤ n → ∑' j : ℕ, (n + j + 1 : ℝ) ^ (-s) ≤ (s - 1)⁻¹ * (n : ℝ) ^ (1 - s)) := by
  have hs1 : 0 < s - 1 := by linarith
  have hsum_base : Summable (fun m : ℕ ↦ (m : ℝ) ^ (-s)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hsum_shift : Summable (fun j : ℕ ↦ (n + j + 1 : ℝ) ^ (-s)) := by
    have h1 := (summable_nat_add_iff (n + 1)).mpr hsum_base
    refine h1.congr fun j ↦ ?_
    congr 1; push_cast; ring
  have hpart_le : 1 ≤ n → ∀ N : ℕ,
      (∑ j ∈ Finset.range N, (n + j + 1 : ℝ) ^ (-s)) ≤
        (s - 1)⁻¹ * ((n : ℝ) ^ (1 - s) - (n + N : ℝ) ^ (1 - s)) := by
    intro hn N
    have htele : ∀ M : ℕ, (s - 1) * ∑ j ∈ Finset.range M, (n + j + 1 : ℝ) ^ (-s) ≤
        (n : ℝ) ^ (1 - s) - (n + M : ℝ) ^ (1 - s) := by
      intro M
      induction M with
      | zero => simp
      | succ M ih =>
        rw [Finset.sum_range_succ, mul_add]
        have hx : (0 : ℝ) < (n + M : ℝ) := by
          have : (1 : ℝ) ≤ n := by exact_mod_cast hn
          linarith [show (0 : ℝ) ≤ M by exact_mod_cast Nat.zero_le M]
        have hstep := (rpow_succ_sub_bounds hs hx).1
        have hcast1 : ((n + M : ℝ) + 1) = (n + M + 1 : ℝ) := by ring
        have hcast2 : (n + ((M + 1 : ℕ) : ℝ)) = (n + M : ℝ) + 1 := by push_cast; ring
        rw [hcast1] at hstep
        rw [hcast2]
        linarith
    have hle := htele N
    rwa [← le_inv_mul_iff₀ hs1] at hle
  have hpart_ge : ∀ N : ℕ,
      (s - 1)⁻¹ * ((n + 1 : ℝ) ^ (1 - s) - (n + N + 1 : ℝ) ^ (1 - s)) ≤
        ∑ j ∈ Finset.range N, (n + j + 1 : ℝ) ^ (-s) := by
    intro N
    have htele : (n + 1 : ℝ) ^ (1 - s) - (n + N + 1 : ℝ) ^ (1 - s) ≤
        (s - 1) * ∑ j ∈ Finset.range N, (n + j + 1 : ℝ) ^ (-s) := by
      induction N with
      | zero => simp
      | succ M ih =>
        rw [Finset.sum_range_succ, mul_add]
        have hx : (0 : ℝ) < (n + M + 1 : ℝ) := by positivity
        have hstep := (rpow_succ_sub_bounds hs hx).2
        have hcast1 : ((n + M + 1 : ℝ) + 1) = (n + (M + 1 : ℕ) + 1 : ℝ) := by push_cast; ring
        have hcast2 : (n + M + 1 : ℝ) = (n + (M : ℕ) + 1 : ℝ) := by ring
        rw [hcast1, hcast2] at hstep
        linarith
    rwa [inv_mul_le_iff₀ hs1]
  have htend_tail : Tendsto (fun N : ℕ ↦ (n + N + 1 : ℝ) ^ (1 - s)) atTop (𝓝 0) := by
    have hnat : Tendsto (fun N : ℕ ↦ (n + N + 1 : ℝ)) atTop atTop := by
      refine tendsto_atTop_atTop.mpr fun B ↦ ⟨Nat.ceil (max B 0), fun N hN ↦ ?_⟩
      have hB : B ≤ Nat.ceil (max B 0) := (le_max_left B 0).trans (Nat.le_ceil _)
      have hN' : (Nat.ceil (max B 0) : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    exact (tendsto_rpow_neg_atTop hs1).comp hnat |>.congr fun N ↦ by
      simp [show -(s - 1) = 1 - s by ring]
  refine ⟨?_, fun hn ↦ ?_⟩
  · have hlim_lhs : Tendsto (fun N : ℕ ↦ (s - 1)⁻¹ * ((n + 1 : ℝ) ^ (1 - s) -
        (n + N + 1 : ℝ) ^ (1 - s))) atTop (𝓝 ((s - 1)⁻¹ * (n + 1 : ℝ) ^ (1 - s))) := by
      simpa using (tendsto_const_nhds.sub htend_tail).const_mul (s - 1)⁻¹
    exact le_of_tendsto_of_tendsto' hlim_lhs hsum_shift.hasSum.tendsto_sum_nat hpart_ge
  · refine hsum_shift.tsum_le_of_sum_range_le fun N ↦ ?_
    refine (hpart_le hn N).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hs1.le)
    linarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (n + N : ℝ)) (1 - s)]

lemma not_summable_succ_rpow_of_neg_one_le {r : ℝ} (hr : -1 ≤ r) :
    ¬ Summable (fun n : ℕ ↦ (n + 1 : ℝ) ^ r) := by
  intro hsum
  have hshift : Summable (fun n : ℕ ↦ (n : ℝ) ^ r) := by
    rw [← summable_nat_add_iff 1]
    refine hsum.congr fun n ↦ ?_
    congr 1; push_cast; ring
  have hlt := Real.summable_nat_rpow.mp hshift
  linarith

lemma summable_succ_rpow_iff {r : ℝ} :
    Summable (fun n : ℕ ↦ (n + 1 : ℝ) ^ r) ↔ r < -1 := by
  constructor
  · intro h
    by_contra hge
    exact not_summable_succ_rpow_of_neg_one_le (not_lt.mp hge) h
  · intro hr
    have hshift := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr hr)
    refine hshift.congr fun n ↦ ?_
    congr 1; push_cast; ring

lemma tendsto_natCast_rpow_atTop {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ γ) atTop atTop :=
  (tendsto_rpow_atTop hγ).comp tendsto_natCast_atTop_atTop

lemma nonneg_rpow_laplacian_of_one_le_mul {p m0 m1 k0 k1 : ℝ} (hp0 : 0 < p) (hm0 : 0 < m0)
    (hm1 : 0 ≤ m1) (hk0 : 0 ≤ k0) (hk1 : 0 ≤ k1)
    (h1 : 1 ≤ k0 * ((m1 / m0) * ((k0 + 1) / (k1 + 1))) ^ ((p - 1) / p)) :
    0 ≤ k0 * m1 ^ ((p - 1) / p) / (m0 * (k1 + 1) ^ ((p - 1) / p)) -
      1 / ((k0 + 1) ^ ((p - 1) / p) * m0 ^ (1 / p)) := by
  have hm_split : m0 = m0 ^ ((p - 1) / p) * m0 ^ (1 / p) := by
    rw [← Real.rpow_add hm0,
      show (p - 1) / p + 1 / p = 1 by field_simp [hp0.ne']; ring, Real.rpow_one]
  have hT2_pos : 0 < 1 / ((k0 + 1) ^ ((p - 1) / p) * m0 ^ (1 / p)) :=
    one_div_pos.mpr
      (mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos hm0 _))
  have hfac : (1 / ((k0 + 1) ^ ((p - 1) / p) * m0 ^ (1 / p))) *
        (k0 * ((m1 / m0) * ((k0 + 1) / (k1 + 1))) ^ ((p - 1) / p)) =
      k0 * m1 ^ ((p - 1) / p) / (m0 * (k1 + 1) ^ ((p - 1) / p)) := by
    rw [Real.mul_rpow (div_nonneg hm1 hm0.le) (by positivity),
      Real.div_rpow hm1 hm0.le,
      Real.div_rpow (by positivity) (by positivity)]
    have hne1 : (m0 ^ ((p - 1) / p)) ≠ 0 := (Real.rpow_pos_of_pos hm0 _).ne'
    have hne2 : (m0 ^ (1 / p)) ≠ 0 := (Real.rpow_pos_of_pos hm0 _).ne'
    have hne3 : ((k0 + 1) ^ ((p - 1) / p)) ≠ 0 := by positivity
    have hne4 : ((k1 + 1) ^ ((p - 1) / p)) ≠ 0 := by positivity
    conv_rhs => rw [hm_split]
    field_simp [hne1, hne2, hne3, hne4]
  have hmul := mul_le_mul_of_nonneg_left h1 hT2_pos.le
  rw [mul_one, hfac] at hmul
  linarith

end AnalyticHelpers

/-! ### Sphere sums, radial tail sequences, and concrete radial helpers -/

section RadialHelpers

variable {X : Type*}

lemma sphereSum_nonneg (G : WeightedGraph X) (o : X) {g : X → ℝ}
    (hg : ∀ x, 0 ≤ g x) (n : ℕ) : 0 ≤ sphereSum G o g n := by
  rw [sphereSum_def]
  exact tsum_nonneg fun x ↦ hg x.1

lemma sphereSum_zero_eq (G : WeightedGraph X) (hconn : G.IsConnected) (o : X)
    (g : X → ℝ) : sphereSum G o g 0 = g o := by
  rw [sphereSum_def]
  let e : {x : X // G.toSimpleGraph.dist o x = 0} ≃ Unit :=
    { toFun := fun _ ↦ ()
      invFun := fun _ ↦ ⟨o, SimpleGraph.dist_self⟩
      left_inv := fun x ↦
        Subtype.ext (hconn.dist_eq_zero_iff.mp (SimpleGraph.dist_comm.trans x.2)).symm
      right_inv := fun _ ↦ rfl }
  calc (∑' x : {x : X // G.toSimpleGraph.dist o x = 0}, g x.1)
      = ∑' _ : {x : X // G.toSimpleGraph.dist o x = 0}, g o :=
          tsum_congr fun x ↦
            congrArg g (hconn.dist_eq_zero_iff.mp (SimpleGraph.dist_comm.trans x.2))
    _ = ∑' _ : Unit, g o := e.tsum_eq (fun _ ↦ g o)
    _ = g o := by simp

lemma summable_mul_iff_summable_sphereSum_mul (G : WeightedGraph X)
    (hconn : G.IsConnected) (hlf : G.IsLocallyFinite) (o : X) {g w : X → ℝ}
    (hw_symm : IsSphericallySymmetric G o w) (hw : ∀ x, 0 ≤ w x) (hg : ∀ x, 0 ≤ g x) :
    (Summable fun x ↦ g x * w x) ↔
      Summable fun n : ℕ ↦ sphereSum G o g n * sphericalRep G o w n := by
  let e := Equiv.sigmaFiberEquiv (fun x : X ↦ G.toSimpleGraph.dist o x)
  have hfin : ∀ n : ℕ, Summable fun x : {x : X // G.toSimpleGraph.dist o x = n} ↦ g x.1 * w x.1 :=
    fun n ↦
      have _ : Finite {x : X // G.toSimpleGraph.dist o x = n} :=
        (finite_sphere_of_isLocallyFinite G hconn hlf o n).to_subtype
      Summable.of_finite
  have hfiber : (fun n : ℕ ↦ ∑' x : {x : X // G.toSimpleGraph.dist o x = n}, g x.1 * w x.1) =
      fun n ↦ sphereSum G o g n * sphericalRep G o w n := funext fun n ↦ by
    by_cases hne : ∃ x₀ : X, G.toSimpleGraph.dist o x₀ = n
    · have hw_eq : ∀ x : {x : X // G.toSimpleGraph.dist o x = n},
          w x.1 = sphericalRep G o w n := fun x ↦
        (sphericalRep_eq_of_isSphericallySymmetric G hw_symm x.2).symm
      simp_rw [hw_eq, tsum_mul_right, sphereSum_def]
    · have _ : IsEmpty {x : X // G.toSimpleGraph.dist o x = n} := ⟨fun x ↦ hne ⟨x.1, x.2⟩⟩
      simp [sphereSum_def]
  let F : (Σ n : ℕ, {x : X // G.toSimpleGraph.dist o x = n}) → ℝ := fun p ↦ g p.2.1 * w p.2.1
  rw [← e.summable_iff]
  change Summable F ↔ _
  rw [summable_sigma_of_nonneg (f := F) fun p ↦ mul_nonneg (hg p.2.1) (hw p.2.1), hfiber]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hfin, h⟩⟩

lemma sphereSum_abs_rpow_div_delta_eq {G : WeightedGraph X} {o : X}
    (hconn : G.IsConnected) (hlf : G.IsLocallyFinite) {m : X → ℝ} (hm : ∀ x, 0 < m x)
    (hm_symm : IsSphericallySymmetric G o m) {p : ℝ} (f δ_rad : X → ℝ)
    (hδ_symm : IsSphericallySymmetric G o δ_rad) (hδ_pos : ∀ x, 0 < δ_rad x)
    (hsum : Summable fun x ↦ |f x / δ_rad x| ^ p * m x) :
    Summable (fun n : ℕ ↦ sphereSum G o (fun x ↦ |f x| ^ p) n *
        (sphericalRep G o m n / sphericalRep G o δ_rad n ^ p)) ∧
      ∑' x, |f x / δ_rad x| ^ p * m x =
        ∑' n : ℕ, sphereSum G o (fun x ↦ |f x| ^ p) n *
          (sphericalRep G o m n / sphericalRep G o δ_rad n ^ p) := by
  let w : X → ℝ := fun x ↦ m x / δ_rad x ^ p
  have hw_symm : IsSphericallySymmetric G o w := fun x y hxy ↦ by
    dsimp only [w]
    rw [hm_symm x y hxy, hδ_symm x y hxy]
  have hw_nn : ∀ x, 0 ≤ w x := fun x ↦ div_nonneg (hm x).le (Real.rpow_nonneg (hδ_pos x).le p)
  have hfun_eq : (fun x ↦ |f x / δ_rad x| ^ p * m x) = fun x ↦ |f x| ^ p * w x := by
    ext x
    rw [abs_div, abs_of_pos (hδ_pos x), Real.div_rpow (abs_nonneg _) (hδ_pos x).le]
    dsimp only [w]; ring
  rw [hfun_eq] at hsum ⊢
  have hsum_n := (summable_mul_iff_summable_sphereSum_mul G hconn hlf o hw_symm hw_nn
    (fun x ↦ Real.rpow_nonneg (abs_nonneg (f x)) p)).mp hsum
  have htsum := tsum_mul_eq_tsum_sphereSum G hconn hlf o (g := fun x ↦ |f x| ^ p) hw_symm hw_nn
    (fun x ↦ Real.rpow_nonneg (abs_nonneg (f x)) p)
  have hw_rep : ∀ n : ℕ, (∃ x : X, G.toSimpleGraph.dist o x = n) →
      sphericalRep G o w n = sphericalRep G o m n / sphericalRep G o δ_rad n ^ p := by
    rintro n ⟨x, hx⟩
    rw [sphericalRep_eq_of_isSphericallySymmetric G hw_symm hx,
      sphericalRep_eq_of_isSphericallySymmetric G hm_symm hx,
      sphericalRep_eq_of_isSphericallySymmetric G hδ_symm hx]
  have hrep_eq : (fun n : ℕ ↦ sphereSum G o (fun x ↦ |f x| ^ p) n * sphericalRep G o w n) =
      fun n : ℕ ↦ sphereSum G o (fun x ↦ |f x| ^ p) n *
        (sphericalRep G o m n / sphericalRep G o δ_rad n ^ p) := by
    ext n
    by_cases hne : ∃ x : X, G.toSimpleGraph.dist o x = n
    · rw [hw_rep n hne]
    · have _ : IsEmpty {x : X // G.toSimpleGraph.dist o x = n} := ⟨fun x ↦ hne ⟨x.1, x.2⟩⟩
      simp [sphereSum_def]
  rw [hrep_eq] at hsum_n htsum
  exact ⟨hsum_n, htsum⟩

lemma treeAlphaTail_props {G : WeightedGraph X} {o : X} {k : ℕ → ℕ}
    (hG : IsSphericallySymmetricTree G o k) {m : X → ℝ} (hm : ∀ x, 0 < m x)
    (hm_symm : IsSphericallySymmetric G o m) {p : ℝ}
    (hsum : Summable (treeAlpha k (sphericalRep G o m) p)) :
    let δ_rad : X → ℝ := fun x ↦
      ∑' j : ℕ, treeAlpha k (sphericalRep G o m) p (G.toSimpleGraph.dist o x + j)
    IsSphericallySymmetric G o δ_rad ∧ (∀ x, 0 < δ_rad x) ∧
      ∀ n : ℕ, sphericalRep G o δ_rad n =
        ∑' j : ℕ, treeAlpha k (sphericalRep G o m) p (n + j) := by
  intro δ_rad
  have hm_pos : ∀ n, 0 < sphericalRep G o m n :=
    sphericalRep_pos_of_isSphericallySymmetricTree hG hm hm_symm
  have hm_nn : ∀ n, 0 ≤ sphericalRep G o m n := fun n ↦ (hm_pos n).le
  have hδ_symm : IsSphericallySymmetric G o δ_rad := fun x y hxy ↦ by
    dsimp only [δ_rad]; rw [hxy]
  have hδ_pos : ∀ x, 0 < δ_rad x := fun x ↦ by
    have hsn : Summable fun j ↦
        treeAlpha k (sphericalRep G o m) p (G.toSimpleGraph.dist o x + j) := by
      simpa [Nat.add_comm] using (summable_nat_add_iff (G.toSimpleGraph.dist o x)).mpr hsum
    dsimp only [δ_rad]
    rw [hsn.tsum_eq_zero_add, Nat.add_zero]
    exact add_pos_of_pos_of_nonneg (treeAlpha_pos k hm_pos p _)
      (tsum_nonneg fun j ↦ treeAlpha_nonneg k hm_nn p _)
  have hδ_rep : ∀ n : ℕ, sphericalRep G o δ_rad n =
      ∑' j : ℕ, treeAlpha k (sphericalRep G o m) p (n + j) := fun n ↦ by
    obtain ⟨x, hx⟩ := exists_dist_eq_of_isSphericallySymmetricTree hG n
    rw [sphericalRep_eq_of_isSphericallySymmetric G hδ_symm hx]
    dsimp only [δ_rad]; rw [hx]
  exact ⟨hδ_symm, hδ_pos, hδ_rep⟩

lemma memEllP_div_of_summable_sphereSum_ratio {G : WeightedGraph X} {o : X} {k : ℕ → ℕ}
    (hG : IsSphericallySymmetricTree G o k) {m : X → ℝ} (hm : ∀ x, 0 < m x)
    (hm_symm : IsSphericallySymmetric G o m) {p : ℝ} {f δ_rad : X → ℝ}
    (hδ_symm : IsSphericallySymmetric G o δ_rad) (hδ_pos : ∀ x, 0 < δ_rad x)
    (hsum : Summable (fun n : ℕ ↦ sphereSum G o (fun x ↦ |f x| ^ p) n *
      (sphericalRep G o m n / sphericalRep G o δ_rad n ^ p))) :
    MemEllP m p (fun x ↦ f x / δ_rad x) := by
  let w : X → ℝ := fun x ↦ m x / δ_rad x ^ p
  have hw_symm : IsSphericallySymmetric G o w := fun x y hxy ↦ by
    dsimp only [w]; rw [hm_symm x y hxy, hδ_symm x y hxy]
  have hw_nn : ∀ x, 0 ≤ w x := fun x ↦ div_nonneg (hm x).le (Real.rpow_nonneg (hδ_pos x).le p)
  have hrep_eq : (fun n : ℕ ↦ sphereSum G o (fun x ↦ |f x| ^ p) n * sphericalRep G o w n) =
      fun n : ℕ ↦ sphereSum G o (fun x ↦ |f x| ^ p) n *
        (sphericalRep G o m n / sphericalRep G o δ_rad n ^ p) := by
    ext n
    obtain ⟨x, hx⟩ := exists_dist_eq_of_isSphericallySymmetricTree hG n
    rw [sphericalRep_eq_of_isSphericallySymmetric G hw_symm hx,
      sphericalRep_eq_of_isSphericallySymmetric G hm_symm hx,
      sphericalRep_eq_of_isSphericallySymmetric G hδ_symm hx]
  have hsum_w : Summable fun x ↦ |f x| ^ p * w x :=
    (summable_mul_iff_summable_sphereSum_mul G hG.isTree.connected hG.isLocallyFinite o
      hw_symm hw_nn (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)).mpr (hrep_eq ▸ hsum)
  refine (memEllP_iff_summable hm p _).mpr (hsum_w.congr fun x ↦ ?_)
  rw [abs_div, abs_of_pos (hδ_pos x), Real.div_rpow (abs_nonneg _) (hδ_pos x).le]
  dsimp only [w]; ring

lemma isSphericallySymmetric_dist_ite [DecidableEq X] {G : WeightedGraph X} {o : X} {k : ℕ → ℕ}
    (hG : IsSphericallySymmetricTree G o k) (c₀ : ℝ) (g : ℕ → ℝ) :
    let m : X → ℝ := fun x ↦ if x = o then c₀ else g (G.toSimpleGraph.dist o x)
    IsSphericallySymmetric G o m ∧
      ∀ n : ℕ, sphericalRep G o m n = if n = 0 then c₀ else g n := by
  intro m
  have hm_symm : IsSphericallySymmetric G o m := fun x y hxy ↦ by
    dsimp only [m]
    have hx_iff : x = o ↔ y = o := by
      rw [eq_comm (a := x), ← hG.isTree.connected.dist_eq_zero_iff (u := o) (v := x),
        hxy, hG.isTree.connected.dist_eq_zero_iff, eq_comm]
    split_ifs with hx hy hy
    · rfl
    · exact absurd (hx_iff.mp hx) hy
    · exact absurd (hx_iff.mpr hy) hx
    · rw [hxy]
  have hm_rep : ∀ n : ℕ, sphericalRep G o m n = if n = 0 then c₀ else g n := fun n ↦ by
    obtain ⟨x, hx⟩ := exists_dist_eq_of_isSphericallySymmetricTree hG n
    rw [sphericalRep_eq_of_isSphericallySymmetric G hm_symm hx]
    dsimp only [m]
    cases n with
    | zero =>
      have hxo : x = o := (hG.isTree.connected.dist_eq_zero_iff.mp hx).symm
      simp [hxo]
    | succ d =>
      have hne : x ≠ o := fun h ↦ by rw [h, SimpleGraph.dist_self] at hx; omega
      simp [hne, hx]
  exact ⟨hm_symm, hm_rep⟩

lemma sphereSum_rpow_indicator_sphere_one {G : WeightedGraph X} {o : X} {k : ℕ → ℕ}
    (hG : IsSphericallySymmetricTree G o k) (hk0 : k 0 = 1) (m : X → ℝ) {p : ℝ} (hp : 1 ≤ p) :
    let f : X → ℝ := fun x ↦ if G.toSimpleGraph.dist o x = 1 then 1 else 0
    InH01p G m p f ∧
      sphereSum G o (fun x ↦ |f x| ^ p) 1 = 1 ∧
      ∀ n : ℕ, n ≠ 1 → sphereSum G o (fun x ↦ |f x| ^ p) n = 0 := by
  intro f
  have hf_supp : Function.support f ⊆ {x | G.toSimpleGraph.dist o x = 1} := fun x hx ↦ by
    by_contra hne
    have hd : G.toSimpleGraph.dist o x ≠ 1 := hne
    rw [Function.mem_support] at hx
    dsimp only [f] at hx
    rw [ite_eq_right hd] at hx
    exact hx rfl
  have hf_fin : Set.Finite (Function.support f) :=
    (finite_sphere_of_isLocallyFinite G hG.isTree.connected hG.isLocallyFinite o 1).subset hf_supp
  have hf_in : InH01p G m p f := inH01p_of_finite_support G m hp hf_fin
  have hS1 : sphereSum G o (fun x ↦ |f x| ^ p) 1 = 1 := by
    have hfin1 := finite_sphere_of_isLocallyFinite G hG.isTree.connected hG.isLocallyFinite o 1
    rw [sphereSum_eq_finset_sum G o (fun x ↦ |f x| ^ p) 1 hfin1]
    have hcard := card_sphere_of_isSphericallySymmetricTree hG 1
    simp only [Finset.prod_range_one, hk0] at hcard
    have hcongr : ∀ x ∈ hfin1.toFinset, |f x| ^ p = 1 := fun x hx ↦ by
      have hd := hfin1.mem_toFinset.mp hx
      simp only [f, Set.mem_ofPred_eq] at hd ⊢
      simp [hd, Real.one_rpow]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hcard, one_smul]
  have hS_ne : ∀ n : ℕ, n ≠ 1 → sphereSum G o (fun x ↦ |f x| ^ p) n = 0 := fun n hn ↦ by
    rw [sphereSum_def]
    refine (tsum_congr fun x ↦ ?_).trans tsum_zero
    have hne : G.toSimpleGraph.dist o x.1 ≠ 1 := fun h ↦ hn (x.2.symm.trans h)
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    simp [f, hne, hp0]
  exact ⟨hf_in, hS1, hS_ne⟩

end RadialHelpers

end Papers.arxiv_2303_07092
