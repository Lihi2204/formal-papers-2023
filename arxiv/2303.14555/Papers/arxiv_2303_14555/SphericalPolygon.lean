module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albert Chern, Sadashige Ishida, "Area
   formula for spherical polygons via prequantization", arXiv:2303.14555,
   https://arxiv.org/abs/2303.14555, DOI: https://doi.org/10.1137/23m1565255. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Papers.arxiv_2303_14555.HopfPrequantum
public import Papers.arxiv_2303_14555.LiftedGreen
public import Papers.arxiv_2303_14555.SegmentIntegral

import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import TauCeti.Analysis.Complex.Circle
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.Instances.Sphere

/-!
# Oriented Spherical Polygons, Spanning Disks, and the Hopf Area Formula

This file formalizes oriented spherical polygons `Γ = (p_0, ..., p_{n-1})` on `S²`, their
smoothly reparametrized piecewise geodesic boundary loops `C_Γ : ℝ → S²`, the existence of smooth
spanning disks `S_Γ : D² → S²` via radial-dihedral lifting and moment-curve avoidance, the
well-definedness of the signed area `Area(Γ) ∈ ℝ / (4π ℤ)` modulo `4π`, and the Hopf fibration
loop area formulas of Albert Chern and Sadashige Ishida, *Area formula for spherical polygons
via prequantization* (`arXiv:2303.14555`). All proofs rely exclusively on standard Lean axioms.

## Main declarations

- **Smooth collar step and periodic smooth chain**:
  `smoothStep`, `smoothStep_def`, `contDiff_smoothStep`, `smoothStep_of_le`, `smoothStep_of_ge`,
  `smoothStep_nonneg`, `smoothStep_le_one`, `smoothStep_zero`, `smoothStep_one`,
  `periodicSmoothChain`, `periodicSmoothChain_def`, `contMDiff_periodicSmoothChain`,
  `periodic_periodicSmoothChain`, `periodicSmoothChain_grid`, `periodicSmoothChain_on_sector`,
  `pathIntegral_periodicSmoothChain_sector`, `pathIntegral_periodicSmoothChain_two_pi`.
- **Oriented spherical polygons and boundary loops**:
  `SphericalPolygon`, `polygonEdgeSeg`, `polygonEdgeSeg_def`, `contMDiff_polygonEdgeSeg`,
  `polygonEdgeSeg_of_le`, `polygonEdgeSeg_of_ge`, `SphericalPolygon.polygonLoop`,
  `SphericalPolygon.polygonLoop_def`, `SphericalPolygon.contMDiff_polygonLoop`,
  `SphericalPolygon.periodic_polygonLoop`, `SphericalPolygon.polygonLoop_grid`,
  `SphericalPolygon.polygonLoop_on_sector`.
- **Smooth radial-dihedral lifting and existence of spanning disks**:
  `contMDiff_dihedralSphere`, `exists_contMDiff_hopfLift_unitDisk`,
  `SphericalPolygon.IsSpanningSurface`, `SphericalPolygon.isSpanningSurface_iff`,
  `SphericalPolygon.exists_point_notMem_polygonLoop`,
  `SphericalPolygon.exists_isSpanningSurface`.
- **Signed area modulo `4π` and Hopf loop area formulas**:
  `SphericalPolygon.integralTopForm_spanningSurface_eq_mod_four_pi`,
  `SphericalPolygon.signedArea`, `SphericalPolygon.signedArea_eq`,
  `SphericalPolygon.signedArea_eq_pathIntegral_hopfOneForm`,
  `SphericalPolygon.signedArea_eq_sum_pathIntegral_hopfOneForm`.

## Source correspondence

- Oriented spherical polygons and signed area (`\label{eq:AreaDefinition}`, `main.tex:299–320`):
  `SphericalPolygon`, `SphericalPolygon.polygonLoop`, `SphericalPolygon.IsSpanningSurface`,
  `SphericalPolygon.exists_isSpanningSurface`,
  `SphericalPolygon.integralTopForm_spanningSurface_eq_mod_four_pi`,
  `SphericalPolygon.signedArea`, `SphericalPolygon.signedArea_eq`.
- Prequantum loop area formula (`\label{eq:area_via_prequantum_bundle}`, `main.tex:380–385`):
  `SphericalPolygon.signedArea_eq_pathIntegral_hopfOneForm`.
- Hopf loop area formula over polygon edges (`\label{cor:HopfArea}`,
  `main.tex:462–475`): `SphericalPolygon.signedArea_eq_sum_pathIntegral_hopfOneForm`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_14555

open Metric Quaternion Set TauCeti TopologicalSpace MeasureTheory
open scoped ContDiff InnerProductSpace Manifold Matrix Topology

attribute [local instance] finrank_real_complex_fact'
  Quaternion.fact_finrank_real_eq_three_add_one

private local instance instFactFinrankEuclideanThree :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  TauCeti.finrank_euclideanSpace_fin_succ_fact 2

local notation "S²" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "S³" => Metric.sphere (0 : ℍ[ℝ]) 1

/-! ### 1. Smooth collar step and periodic smooth chain gluing -/

section SmoothStep

/-- Smooth step function equal to `0` on `(-∞, 1/4]` and `1` on `[3/4, ∞)`, used to glue
smooth segments into periodic smooth loops with constant collars at grid nodes. -/
def smoothStep (u : ℝ) : ℝ :=
  Real.smoothTransition (2 * u - 1 / 2)

/-- Unfolding identity for `smoothStep`. -/
theorem smoothStep_def (u : ℝ) :
    smoothStep u = Real.smoothTransition (2 * u - 1 / 2) := (rfl)

/-- `smoothStep` is `C^k` for every smoothness `k ≤ ∞`. -/
theorem contDiff_smoothStep {k : ℕ∞ω} (hk : k ≤ ∞ := by simp) : ContDiff ℝ k smoothStep :=
  ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).of_le hk).comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)

/-- `smoothStep u = 0` whenever `u ≤ 1 / 4`. -/
theorem smoothStep_of_le {u : ℝ} (hu : u ≤ 1 / 4) : smoothStep u = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- `smoothStep u = 1` whenever `3 / 4 ≤ u`. -/
theorem smoothStep_of_ge {u : ℝ} (hu : 3 / 4 ≤ u) : smoothStep u = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- `smoothStep` takes non-negative values everywhere. -/
theorem smoothStep_nonneg (u : ℝ) : 0 ≤ smoothStep u :=
  Real.smoothTransition.nonneg _

/-- `smoothStep` is bounded above by `1` everywhere. -/
theorem smoothStep_le_one (u : ℝ) : smoothStep u ≤ 1 :=
  Real.smoothTransition.le_one _

@[simp] theorem smoothStep_zero : smoothStep 0 = 0 :=
  smoothStep_of_le (by norm_num)

@[simp] theorem smoothStep_one : smoothStep 1 = 1 :=
  smoothStep_of_ge (by norm_num)

end SmoothStep

section PeriodicChain

private lemma finRotate_pow_nat_apply_zero (n : ℕ) [NeZero n] (k : ℕ) :
    ((finRotate n ^ k) (0 : Fin n) : Fin n).val = k % n := by
  rcases n with _ | m
  · exact absurd rfl (NeZero.ne 0)
  · induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, coe_finRotate]
      by_cases hlast : (finRotate (m + 1) ^ k) (0 : Fin (m + 1)) = Fin.last m
      · have hk : k % (m + 1) = m := by simpa [hlast] using ih.symm
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hlast h, ← Nat.mod_add_mod, hk, Nat.mod_self]
      · have hk_ne : k % (m + 1) ≠ m := fun h ↦ hlast (Fin.ext (ih.trans h))
        have hk_lt : k % (m + 1) < m :=
          lt_of_le_of_ne (Nat.lt_succ_iff.mp (Nat.mod_lt k (Nat.succ_pos m))) hk_ne
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlast, ih, ← Nat.mod_add_mod,
          Nat.mod_eq_of_lt (Nat.succ_lt_succ hk_lt)]

private lemma finRotate_pow_val_apply_zero (n : ℕ) [NeZero n] (i : Fin n) :
    (finRotate n ^ (i : ℕ)) (0 : Fin n) = i :=
  Fin.ext ((finRotate_pow_nat_apply_zero n i).trans (Nat.mod_eq_of_lt i.isLt))

private lemma finRotate_pow_self (n : ℕ) [NeZero n] : finRotate n ^ n = 1 := by
  ext x
  have hx : x = (finRotate n ^ (x : ℕ)) (0 : Fin n) := (finRotate_pow_val_apply_zero n x).symm
  rw [hx, ← Equiv.Perm.mul_apply, ← pow_add, Equiv.Perm.one_apply]
  exact (finRotate_pow_nat_apply_zero n (n + (x : ℕ))).trans
    ((Nat.add_mod_left n (x : ℕ)).trans (finRotate_pow_nat_apply_zero n (x : ℕ)).symm)

private lemma finRotate_zpow_add_one_apply_zero (n : ℕ) [NeZero n] (m : ℤ) :
    (finRotate n ^ (m + 1)) (0 : Fin n) = finRotate n ((finRotate n ^ m) (0 : Fin n)) := by
  rw [add_comm m 1, zpow_one_add, Equiv.Perm.mul_apply]

private lemma finRotate_zpow_add_nat_apply_zero (n : ℕ) [NeZero n] (m : ℤ) :
    (finRotate n ^ (m + (n : ℤ))) (0 : Fin n) = (finRotate n ^ m) (0 : Fin n) := by
  rw [zpow_add, zpow_natCast, finRotate_pow_self, mul_one]

section BasicChain

variable {M : Type*}

/-- Glues `n` smooth curves `seg : Fin n → ℝ → M` with constant collars on `(-∞, 1/4]` and
`[3/4, ∞)` into a `2π`-periodic smooth loop `ℝ → M` traversing `seg i` on sector
`[2π i / n, 2π (i + 1) / n]`. -/
def periodicSmoothChain {n : ℕ} [NeZero n] (seg : Fin n → ℝ → M) (θ : ℝ) : M :=
  let s : ℝ := (n : ℝ) * θ / (2 * Real.pi)
  let m : ℤ := ⌊s⌋
  seg ((finRotate n ^ m) (0 : Fin n)) (s - (m : ℝ))

/-- Unfolding identity for `periodicSmoothChain`. -/
theorem periodicSmoothChain_def {n : ℕ} [NeZero n] (seg : Fin n → ℝ → M) (θ : ℝ) :
    periodicSmoothChain seg θ =
      seg ((finRotate n ^ ⌊(n : ℝ) * θ / (2 * Real.pi)⌋) (0 : Fin n))
        ((n : ℝ) * θ / (2 * Real.pi) - ⌊(n : ℝ) * θ / (2 * Real.pi)⌋) := (rfl)

/-- `periodicSmoothChain seg` is `2π`-periodic for any family of segments `seg`. -/
theorem periodic_periodicSmoothChain {n : ℕ} [NeZero n] (seg : Fin n → ℝ → M) :
    Function.Periodic (periodicSmoothChain seg) (2 * Real.pi) := by
  intro θ
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hpi : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
  have hs : (n : ℝ) * (θ + 2 * Real.pi) / (2 * Real.pi) =
      (n : ℝ) * θ / (2 * Real.pi) + ((n : ℤ) : ℝ) := by
    push_cast; field_simp
  dsimp only [periodicSmoothChain]
  rw [hs, Int.floor_add_intCast, finRotate_zpow_add_nat_apply_zero, Int.cast_add]
  congr 1; ring

/-- At grid node `θ = 2π i / n`, `periodicSmoothChain seg` evaluates to `v i`. -/
theorem periodicSmoothChain_grid {n : ℕ} [NeZero n] {v : Fin n → M} {seg : Fin n → ℝ → M}
    (hv0 : ∀ i u, u ≤ 1 / 4 → seg i u = v i) (i : Fin n) :
    periodicSmoothChain seg (2 * Real.pi * (i : ℝ) / (n : ℝ)) = v i := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hpi : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
  have hs : (n : ℝ) * (2 * Real.pi * (i : ℝ) / (n : ℝ)) / (2 * Real.pi) = ((i : ℤ) : ℝ) := by
    push_cast; field_simp
  dsimp only [periodicSmoothChain]
  rw [hs, Int.floor_intCast, zpow_natCast, finRotate_pow_val_apply_zero, sub_self]
  exact hv0 i 0 (by norm_num)

/-- On the `i`-th angular sector `[2π i / n, 2π (i + 1) / n]`, `periodicSmoothChain seg θ`
agrees with `seg i (n θ / (2π) - i)`. -/
theorem periodicSmoothChain_on_sector {n : ℕ} [NeZero n] {v : Fin n → M} {seg : Fin n → ℝ → M}
    (hv0 : ∀ i u, u ≤ 1 / 4 → seg i u = v i)
    (hv1 : ∀ i u, 3 / 4 ≤ u → seg i u = v (finRotate n i))
    (i : Fin n) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (2 * Real.pi * (i : ℝ) / (n : ℝ))
      (2 * Real.pi * ((i : ℝ) + 1) / (n : ℝ))) :
    periodicSmoothChain seg θ = seg i ((n : ℝ) * θ / (2 * Real.pi) - (i : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hs_lo : ((i : ℤ) : ℝ) ≤ (n : ℝ) * θ / (2 * Real.pi) := by
    rw [Int.cast_natCast, le_div_iff₀ hpi_pos]
    have h1 := (div_le_iff₀ hn_pos).mp hθ.1
    nlinarith
  have hs_hi : (n : ℝ) * θ / (2 * Real.pi) ≤ ((i : ℤ) : ℝ) + 1 := by
    rw [Int.cast_natCast, div_le_iff₀ hpi_pos]
    have h2 := (le_div_iff₀ hn_pos).mp hθ.2
    nlinarith
  by_cases htop : (n : ℝ) * θ / (2 * Real.pi) = ((i : ℤ) : ℝ) + 1
  · dsimp only [periodicSmoothChain]
    have htop' : (n : ℝ) * θ / (2 * Real.pi) = ((i + 1 : ℤ) : ℝ) := by
      push_cast at htop ⊢; linarith
    rw [htop', Int.floor_intCast, finRotate_zpow_add_one_apply_zero, zpow_natCast,
      finRotate_pow_val_apply_zero, sub_self, hv0 _ 0 (by norm_num)]
    have hdiff : ((i + 1 : ℤ) : ℝ) - (i : ℝ) = 1 := by push_cast; ring
    rw [hdiff, hv1 i 1 (by norm_num)]
  · have hlt : (n : ℝ) * θ / (2 * Real.pi) < ((i : ℤ) : ℝ) + 1 := lt_of_le_of_ne hs_hi htop
    dsimp only [periodicSmoothChain]
    rw [Int.floor_eq_iff.mpr ⟨hs_lo, hlt⟩, zpow_natCast, finRotate_pow_val_apply_zero,
      Int.cast_natCast]

end BasicChain

section ManifoldChain

variable {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M]

/-- When each segment `seg i` is `C^∞` and has constant collars `seg i u = v i` for `u ≤ 1 / 4`
and `seg i u = v (finRotate n i)` for `3 / 4 ≤ u`, `periodicSmoothChain seg` is `C^∞`. -/
theorem contMDiff_periodicSmoothChain {n : ℕ} [NeZero n] {v : Fin n → M}
    {seg : Fin n → ℝ → M} (hseg : ∀ i, ContMDiff 𝓘(ℝ, ℝ) IM ∞ (seg i))
    (hv0 : ∀ i u, u ≤ 1 / 4 → seg i u = v i)
    (hv1 : ∀ i u, 3 / 4 ≤ u → seg i u = v (finRotate n i)) :
    ContMDiff 𝓘(ℝ, ℝ) IM ∞ (periodicSmoothChain seg) := by
  intro θ₀
  let s : ℝ → ℝ := fun θ ↦ (n : ℝ) * θ / (2 * Real.pi)
  have hs_diff : ContDiff ℝ ∞ s := (contDiff_const.mul contDiff_id).div_const _
  set m : ℤ := ⌊s θ₀⌋
  by_cases h_int : s θ₀ = (m : ℝ)
  · let U : Set ℝ := {θ | (m : ℝ) - 1 / 4 < s θ ∧ s θ < (m : ℝ) + 1 / 4}
    have hU_open : IsOpen U :=
      (isOpen_lt continuous_const hs_diff.continuous).inter
        (isOpen_lt hs_diff.continuous continuous_const)
    have hconst : EqOn (periodicSmoothChain seg) (fun _ ↦ v ((finRotate n ^ m) (0 : Fin n))) U := by
      intro θ hθ
      dsimp only [periodicSmoothChain]
      change seg ((finRotate n ^ ⌊s θ⌋) (0 : Fin n)) (s θ - ⌊s θ⌋) = _
      by_cases hm_le : (m : ℝ) ≤ s θ
      · have hfl : ⌊s θ⌋ = m := Int.floor_eq_iff.mpr ⟨hm_le, by linarith [hθ.2]⟩
        rw [hfl]
        exact hv0 _ _ (by linarith [hθ.2])
      · have hm_lt : s θ < (m : ℝ) := lt_of_not_ge hm_le
        have hfl : ⌊s θ⌋ = m - 1 :=
          Int.floor_eq_iff.mpr ⟨by push_cast; linarith [hθ.1], by push_cast; linarith⟩
        rw [hfl, hv1 _ _ (by push_cast; linarith [hθ.1]), ← finRotate_zpow_add_one_apply_zero,
          sub_add_cancel]
    exact (contMDiffAt_const (c := v ((finRotate n ^ m) (0 : Fin n)))).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hU_open.mem_nhds ⟨by linarith, by linarith⟩) hconst)
  · have hm_lt : (m : ℝ) < s θ₀ := lt_of_le_of_ne (Int.floor_le (s θ₀)) (Ne.symm h_int)
    have hm_gt : s θ₀ < (m : ℝ) + 1 := Int.lt_floor_add_one (s θ₀)
    let U : Set ℝ := {θ | (m : ℝ) < s θ ∧ s θ < (m : ℝ) + 1}
    have hU_open : IsOpen U :=
      (isOpen_lt continuous_const hs_diff.continuous).inter
        (isOpen_lt hs_diff.continuous continuous_const)
    have heq : EqOn (periodicSmoothChain seg)
        (fun θ ↦ seg ((finRotate n ^ m) (0 : Fin n)) (s θ - (m : ℝ))) U := by
      intro θ hθ
      dsimp only [periodicSmoothChain]
      change seg ((finRotate n ^ ⌊s θ⌋) (0 : Fin n)) (s θ - ⌊s θ⌋) = _
      have hfl : ⌊s θ⌋ = m := Int.floor_eq_iff.mpr ⟨hθ.1.le, hθ.2⟩
      rw [hfl]
    have hloc : ContMDiff 𝓘(ℝ, ℝ) IM ∞
        (fun θ ↦ seg ((finRotate n ^ m) (0 : Fin n)) (s θ - (m : ℝ))) :=
      (hseg _).comp (hs_diff.sub contDiff_const).contMDiff
    exact (hloc θ₀).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hU_open.mem_nhds ⟨hm_lt, hm_gt⟩) heq)

private lemma pathIntegral_eq_sum_sectors [IsManifold IM 1 M] {n : ℕ} [NeZero n]
    {φ : RoughForm IM M ℝ 1} (hφ : IsSmoothForm IM 0 φ)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) IM 1 γ) :
    TauCeti.pathIntegral φ γ 0 (2 * Real.pi) =
      ∑ i : Fin n, TauCeti.pathIntegral φ γ
        (2 * Real.pi * (i : ℝ) / (n : ℝ)) (2 * Real.pi * ((i : ℝ) + 1) / (n : ℝ)) := by
  let pt : ℕ → ℝ := fun k ↦ 2 * Real.pi * (k : ℝ) / (n : ℝ)
  have hint (a b : ℕ) : IntervalIntegrable
      (fun t ↦ φ (γ t) fun _ ↦ Manifold.curveVelocity IM γ t) volume (pt a) (pt b) :=
    hφ.intervalIntegrable_apply_curveVelocity hγ (pt a) (pt b)
  have hsum : ∀ m : ℕ,
      ∑ k ∈ Finset.range m, TauCeti.pathIntegral φ γ (pt k) (pt (k + 1)) =
        TauCeti.pathIntegral φ γ (pt 0) (pt m) := by
    intro m
    induction m with
    | zero => simp [TauCeti.pathIntegral_same]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      exact TauCeti.pathIntegral_add_adjacent (hint 0 m) (hint m (m + 1))
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hp0 : pt 0 = 0 := by simp [pt]
  have hpn : pt n = 2 * Real.pi := by dsimp [pt]; field_simp
  conv_lhs => rw [← hp0, ← hpn, ← hsum n, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp [pt]; push_cast; rfl

/-- On sector `[2π i / n, 2π (i + 1) / n]`, the path integral of a smooth `1`-form `φ` along
`periodicSmoothChain seg` equals `TauCeti.pathIntegral φ.1 (seg i) 0 1`. -/
theorem pathIntegral_periodicSmoothChain_sector [IsManifold IM 1 M] {n : ℕ} [NeZero n]
    {v : Fin n → M} {seg : Fin n → ℝ → M} (hseg : ∀ i, ContMDiff 𝓘(ℝ, ℝ) IM ∞ (seg i))
    (hv0 : ∀ i u, u ≤ 1 / 4 → seg i u = v i)
    (hv1 : ∀ i u, 3 / 4 ≤ u → seg i u = v (finRotate n i))
    (φ : SmoothForm IM M ℝ 1) (i : Fin n) :
    TauCeti.pathIntegral φ.1 (periodicSmoothChain seg)
        (2 * Real.pi * (i : ℝ) / (n : ℝ)) (2 * Real.pi * ((i : ℝ) + 1) / (n : ℝ)) =
      TauCeti.pathIntegral φ.1 (seg i) 0 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  let a : ℝ := 2 * Real.pi * (i : ℝ) / (n : ℝ)
  let b : ℝ := 2 * Real.pi * ((i : ℝ) + 1) / (n : ℝ)
  have hab : a ≤ b := div_le_div_of_nonneg_right (by nlinarith) hn_pos.le
  let c : ℝ := (n : ℝ) / (2 * Real.pi)
  let d : ℝ := -(i : ℝ)
  have hcongr : EqOn (periodicSmoothChain seg) (fun θ ↦ seg i (c * θ + d)) (Set.uIoo a b) := by
    rw [Set.uIoo_of_le hab]
    intro θ hθ
    rw [periodicSmoothChain_on_sector hv0 hv1 i (Set.Ioo_subset_Icc_self hθ)]
    congr 1; dsimp [c, d]; ring
  rw [TauCeti.pathIntegral_congr_of_eqOn_uIoo hcongr,
    TauCeti.pathIntegral_comp_mul_add (φ.isSmoothForm.of_le zero_le)
      ((hseg i).of_le (by simp)) c d a b]
  have hca : c * a + d = 0 := by dsimp [a, c, d]; field_simp; ring
  have hcb : c * b + d = 1 := by dsimp [b, c, d]; field_simp; ring
  rw [hca, hcb]

/-- Over `[0, 2π]`, the path integral of a smooth `1`-form `φ` along `periodicSmoothChain seg`
equals the sum of the segment integrals `∑ i : Fin n, TauCeti.pathIntegral φ.1 (seg i) 0 1`. -/
theorem pathIntegral_periodicSmoothChain_two_pi [IsManifold IM 1 M] {n : ℕ} [NeZero n]
    {v : Fin n → M} {seg : Fin n → ℝ → M} (hseg : ∀ i, ContMDiff 𝓘(ℝ, ℝ) IM ∞ (seg i))
    (hv0 : ∀ i u, u ≤ 1 / 4 → seg i u = v i)
    (hv1 : ∀ i u, 3 / 4 ≤ u → seg i u = v (finRotate n i))
    (φ : SmoothForm IM M ℝ 1) :
    TauCeti.pathIntegral φ.1 (periodicSmoothChain seg) 0 (2 * Real.pi) =
      ∑ i : Fin n, TauCeti.pathIntegral φ.1 (seg i) 0 1 := by
  have hchain1 : ContMDiff 𝓘(ℝ, ℝ) IM 1 (periodicSmoothChain seg) :=
    (contMDiff_periodicSmoothChain hseg hv0 hv1).of_le (by simp)
  rw [pathIntegral_eq_sum_sectors (n := n) (φ.isSmoothForm.of_le zero_le) hchain1]
  exact Finset.sum_congr rfl fun i _ ↦
    pathIntegral_periodicSmoothChain_sector hseg hv0 hv1 φ i

end ManifoldChain
end PeriodicChain

/-! ### 2. Oriented spherical polygon and smoothly glued geodesic boundary loop -/

section SphericalPolygonDef

/-- An **oriented spherical polygon** `Γ = (p_0, ..., p_{n-1})` on `S²` with consecutive vertices
`vertex i` and `vertex (finRotate n i)` non-antipodal so that each edge has a unique shortest
great-circle geodesic arc. -/
@[ext]
structure SphericalPolygon (n : ℕ) where
  /-- Cyclic sequence of vertices on the unit sphere `S²`. -/
  vertex : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  /-- Consecutive vertices are non-antipodal (`p_{i+1} ≠ -p_i`). -/
  ne_neg_next : ∀ i : Fin n, vertex i ≠ -vertex (finRotate n i)

/-- Reparametrized great-circle geodesic segment along the `i`-th edge of `Γ`, constant near
`u ≤ 1 / 4` and `u ≥ 3 / 4`. -/
def polygonEdgeSeg {n : ℕ} (Γ : SphericalPolygon n) (i : Fin n) (u : ℝ) : S² :=
  greatCircleArc (Γ.vertex i) (Γ.vertex (finRotate n i)) (smoothStep u)

/-- Unfolding identity for `polygonEdgeSeg`. -/
theorem polygonEdgeSeg_def {n : ℕ} (Γ : SphericalPolygon n) (i : Fin n) (u : ℝ) :
    polygonEdgeSeg Γ i u =
      greatCircleArc (Γ.vertex i) (Γ.vertex (finRotate n i)) (smoothStep u) := (rfl)

/-- Each edge segment `polygonEdgeSeg Γ i` is `C^k` for every smoothness `k ≤ ∞`. -/
theorem contMDiff_polygonEdgeSeg {n : ℕ} (Γ : SphericalPolygon n) (i : Fin n) {k : ℕ∞ω}
    (hk : k ≤ ∞ := by simp) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) k (polygonEdgeSeg Γ i) :=
  (contMDiff_greatCircleArc _ _).comp (contDiff_smoothStep hk).contMDiff

/-- `polygonEdgeSeg Γ i u` equals `Γ.vertex i` on the left collar `u ≤ 1 / 4`. -/
theorem polygonEdgeSeg_of_le {n : ℕ} (Γ : SphericalPolygon n) (i : Fin n) {u : ℝ}
    (hu : u ≤ 1 / 4) : polygonEdgeSeg Γ i u = Γ.vertex i := by
  rw [polygonEdgeSeg_def, smoothStep_of_le hu, greatCircleArc_zero]

/-- `polygonEdgeSeg Γ i u` equals `Γ.vertex (finRotate n i)` on the right collar `3 / 4 ≤ u`. -/
theorem polygonEdgeSeg_of_ge {n : ℕ} (Γ : SphericalPolygon n) (i : Fin n) {u : ℝ}
    (hu : 3 / 4 ≤ u) : polygonEdgeSeg Γ i u = Γ.vertex (finRotate n i) := by
  rw [polygonEdgeSeg_def, smoothStep_of_ge hu, greatCircleArc_one (Γ.ne_neg_next i)]

@[simp] theorem polygonEdgeSeg_zero {n : ℕ} (Γ : SphericalPolygon n) (i : Fin n) :
    polygonEdgeSeg Γ i 0 = Γ.vertex i :=
  polygonEdgeSeg_of_le Γ i (by norm_num)

@[simp] theorem polygonEdgeSeg_one {n : ℕ} (Γ : SphericalPolygon n) (i : Fin n) :
    polygonEdgeSeg Γ i 1 = Γ.vertex (finRotate n i) :=
  polygonEdgeSeg_of_ge Γ i (by norm_num)

/-- Smooth `2π`-periodic boundary loop `C_Γ : ℝ → S²` concatenating all great-circle edges of
`Γ` with smooth constant-collar transitions at the vertices. -/
def SphericalPolygon.polygonLoop {n : ℕ} [NeZero n] (Γ : SphericalPolygon n) : ℝ → S² :=
  periodicSmoothChain (polygonEdgeSeg Γ)

/-- Unfolding identity for `SphericalPolygon.polygonLoop`. -/
theorem SphericalPolygon.polygonLoop_def {n : ℕ} [NeZero n] (Γ : SphericalPolygon n) :
    Γ.polygonLoop = periodicSmoothChain (polygonEdgeSeg Γ) := (rfl)

/-- The polygon boundary loop `Γ.polygonLoop : ℝ → S²` is `C^∞`. -/
theorem SphericalPolygon.contMDiff_polygonLoop {n : ℕ} [NeZero n] (Γ : SphericalPolygon n) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ Γ.polygonLoop :=
  contMDiff_periodicSmoothChain (fun i ↦ contMDiff_polygonEdgeSeg Γ i)
    (fun i _ hu ↦ polygonEdgeSeg_of_le Γ i hu)
    (fun i _ hu ↦ polygonEdgeSeg_of_ge Γ i hu)

/-- The polygon boundary loop `Γ.polygonLoop` is `2π`-periodic. -/
theorem SphericalPolygon.periodic_polygonLoop {n : ℕ} [NeZero n] (Γ : SphericalPolygon n) :
    Function.Periodic Γ.polygonLoop (2 * Real.pi) :=
  periodic_periodicSmoothChain (polygonEdgeSeg Γ)

@[simp] theorem SphericalPolygon.polygonLoop_grid {n : ℕ} [NeZero n] (Γ : SphericalPolygon n)
    (i : Fin n) : Γ.polygonLoop (2 * Real.pi * (i : ℝ) / (n : ℝ)) = Γ.vertex i :=
  periodicSmoothChain_grid (fun j _ hu ↦ polygonEdgeSeg_of_le Γ j hu) i

/-- On sector `[2π i / n, 2π (i + 1) / n]`, `Γ.polygonLoop θ` agrees with `polygonEdgeSeg Γ i`. -/
theorem SphericalPolygon.polygonLoop_on_sector {n : ℕ} [NeZero n] (Γ : SphericalPolygon n)
    (i : Fin n) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (2 * Real.pi * (i : ℝ) / (n : ℝ))
      (2 * Real.pi * ((i : ℝ) + 1) / (n : ℝ))) :
    Γ.polygonLoop θ = polygonEdgeSeg Γ i ((n : ℝ) * θ / (2 * Real.pi) - (i : ℝ)) :=
  periodicSmoothChain_on_sector (fun j _ hu ↦ polygonEdgeSeg_of_le Γ j hu)
    (fun j _ hu ↦ polygonEdgeSeg_of_ge Γ j hu) i hθ

end SphericalPolygonDef

/-! ### 3. Smooth radial-dihedral disk lift into `S³` -/

section RadialDihedralLift

private lemma cross_comp_norm_le (u v : EuclideanSpace ℝ (Fin 3)) (a b : Fin 3) :
    |WithLp.ofLp u a * WithLp.ofLp v b - WithLp.ofLp u b * WithLp.ofLp v a| ≤
      2 * ‖u‖ * ‖v‖ := by
  have hu : ∀ i : Fin 3, |WithLp.ofLp u i| ≤ ‖u‖ := fun i ↦ by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u i
  have hv : ∀ i : Fin 3, |WithLp.ofLp v i| ≤ ‖v‖ := fun i ↦ by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i
  calc |WithLp.ofLp u a * WithLp.ofLp v b - WithLp.ofLp u b * WithLp.ofLp v a|
      ≤ |WithLp.ofLp u a * WithLp.ofLp v b| + |WithLp.ofLp u b * WithLp.ofLp v a| := abs_sub _ _
    _ = |WithLp.ofLp u a| * |WithLp.ofLp v b| + |WithLp.ofLp u b| * |WithLp.ofLp v a| := by
        rw [abs_mul, abs_mul]
    _ ≤ ‖u‖ * ‖v‖ + ‖u‖ * ‖v‖ := add_le_add
        (mul_le_mul (hu a) (hv b) (abs_nonneg _) (norm_nonneg _))
        (mul_le_mul (hu b) (hv a) (abs_nonneg _) (norm_nonneg _))
    _ = 2 * ‖u‖ * ‖v‖ := by ring

private lemma norm_cross_le (u v : EuclideanSpace ℝ (Fin 3)) :
    ‖WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v)‖ ≤ 4 * ‖u‖ * ‖v‖ := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  set c := WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v)
  have h0sq : |WithLp.ofLp c 0| ^ 2 ≤ (2 * ‖u‖ * ‖v‖) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) (cross_comp_norm_le u v 1 2) 2
  have h1sq : |WithLp.ofLp c 1| ^ 2 ≤ (2 * ‖u‖ * ‖v‖) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) (cross_comp_norm_le u v 2 0) 2
  have h2sq : |WithLp.ofLp c 2| ^ 2 ≤ (2 * ‖u‖ * ‖v‖) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) (cross_comp_norm_le u v 0 1) 2
  have hsum3 : |WithLp.ofLp c 0| ^ 2 + |WithLp.ofLp c 1| ^ 2 + |WithLp.ofLp c 2| ^ 2 ≤
      3 * (2 * ‖u‖ * ‖v‖) ^ 2 := by linarith
  have hsq : ‖WithLp.ofLp c 0‖ ^ 2 + ‖WithLp.ofLp c 1‖ ^ 2 + ‖WithLp.ofLp c 2‖ ^ 2 ≤
      (4 * ‖u‖ * ‖v‖) ^ 2 := by
    simp only [Real.norm_eq_abs]
    have hnonneg : 0 ≤ (2 * ‖u‖ * ‖v‖) ^ 2 := sq_nonneg _
    linarith [show (4 * ‖u‖ * ‖v‖) ^ 2 = 4 * (2 * ‖u‖ * ‖v‖) ^ 2 by ring]
  calc Real.sqrt (‖WithLp.ofLp c 0‖ ^ 2 + ‖WithLp.ofLp c 1‖ ^ 2 + ‖WithLp.ofLp c 2‖ ^ 2)
      ≤ Real.sqrt ((4 * ‖u‖ * ‖v‖) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = 4 * ‖u‖ * ‖v‖ := Real.sqrt_sq (by positivity)

private def crossVecBilin :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun u :=
    { toFun := fun v ↦ WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v)
      map_add' := fun v w ↦ by rw [WithLp.ofLp_add, map_add, WithLp.toLp_add]
      map_smul' := fun r v ↦ by rw [WithLp.ofLp_smul, map_smul, WithLp.toLp_smul]; rfl }
  map_add' u w := by
    ext v : 1; apply WithLp.ofLp_injective
    rw [LinearMap.add_apply, WithLp.ofLp_add]
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
    rw [WithLp.ofLp_add, map_add, LinearMap.add_apply]
  map_smul' r u := by
    ext v : 1; apply WithLp.ofLp_injective
    rw [LinearMap.smul_apply, WithLp.ofLp_smul]
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, RingHom.id_apply]
    rw [WithLp.ofLp_smul, map_smul, LinearMap.smul_apply]

private def crossVecCLM :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.mkContinuous₂ crossVecBilin 4 norm_cross_le

/-- Smoothness of `x ↦ dihedralSphere (f₁ x) (f₂ x) (h x)` for two `C^k` maps into `S²` that
are pointwise non-antipodal. -/
theorem contMDiff_dihedralSphere
    {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
    {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M]
    {k : ℕ∞ω} [IsManifold IM k M] {f₁ f₂ : M → S²}
    (hf₁ : ContMDiff IM (𝓡 2) k f₁) (hf₂ : ContMDiff IM (𝓡 2) k f₂)
    (h : ∀ x, f₁ x ≠ -f₂ x) :
    ContMDiff IM (𝓡 3) k (fun x ↦ dihedralSphere (f₁ x) (f₂ x) (h x)) := by
  let v₁ : M → EuclideanSpace ℝ (Fin 3) := fun x ↦ (f₁ x).1
  let v₂ : M → EuclideanSpace ℝ (Fin 3) := fun x ↦ (f₂ x).1
  have hv₁ : ContMDiff IM 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) k v₁ :=
    (contMDiff_coe_sphere (n := 2)).comp hf₁
  have hv₂ : ContMDiff IM 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) k v₂ :=
    (contMDiff_coe_sphere (n := 2)).comp hf₂
  let ip : M → ℝ := fun x ↦ ⟪v₁ x, v₂ x⟫_ℝ
  have hip : ContMDiff IM 𝓘(ℝ, ℝ) k ip :=
    (innerSL ℝ).isBoundedBilinearMap.contDiff.contMDiff.comp (hv₁.prodMk_space hv₂)
  have ha_pos : ∀ x, (1 + ip x) / 2 ≠ 0 := fun x ↦ by
    have := one_add_inner_pos_of_ne_neg (h x); linarith
  have hb_ne : ∀ x, 2 + 2 * ip x ≠ 0 := fun x ↦ by
    have := one_add_inner_pos_of_ne_neg (h x); linarith
  have hb_pos : ∀ x, (2 + 2 * ip x)⁻¹ ≠ 0 := fun x ↦ inv_ne_zero (hb_ne x)
  have ha_arg : ContMDiff IM 𝓘(ℝ, ℝ) k (fun x ↦ (1 + ip x) / 2) :=
    (((contDiff_const (c := (1 : ℝ))).add contDiff_id).div_const (2 : ℝ)).contMDiff.comp hip
  have ha : ContMDiff IM 𝓘(ℝ, ℝ) k (fun x ↦ Real.sqrt ((1 + ip x) / 2)) := fun x ↦
    ContDiffAt.comp_contMDiffAt (f := fun y ↦ (1 + ip y) / 2)
      (Real.contDiffAt_sqrt (ha_pos x)) (ha_arg x)
  have hb_arg : ContMDiff IM 𝓘(ℝ, ℝ) k (fun x ↦ 2 + 2 * ip x) :=
    ((contDiff_const (c := (2 : ℝ))).add
      ((contDiff_const (c := (2 : ℝ))).mul contDiff_id)).contMDiff.comp hip
  have hb_inv : ContMDiff IM 𝓘(ℝ, ℝ) k (fun x ↦ (2 + 2 * ip x)⁻¹) := fun x ↦
    ContDiffAt.comp_contMDiffAt (f := fun y ↦ 2 + 2 * ip y)
      (contDiffAt_inv ℝ (hb_ne x)) (hb_arg x)
  have hb : ContMDiff IM 𝓘(ℝ, ℝ) k (fun x ↦ (2 + 2 * ip x)⁻¹.sqrt) := fun x ↦
    ContDiffAt.comp_contMDiffAt (f := fun y ↦ (2 + 2 * ip y)⁻¹)
      (Real.contDiffAt_sqrt (hb_pos x)) (hb_inv x)
  have hcross : ContMDiff IM 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) k (fun x ↦ crossVecCLM (v₁ x) (v₂ x)) :=
    crossVecCLM.isBoundedBilinearMap.contDiff.contMDiff.comp (hv₁.prodMk_space hv₂)
  have him : ContMDiff IM 𝓘(ℝ, ℍ[ℝ]) k
      (fun x ↦ vecToImQuat.toContinuousLinearMap (crossVecCLM (v₁ x) (v₂ x))) :=
    vecToImQuat.toContinuousLinearMap.contDiff.contMDiff.comp hcross
  have hsmulQ : ContDiff ℝ k (fun p : ℝ × ℍ[ℝ] ↦ p.1 • p.2) := contDiff_fst.smul contDiff_snd
  have hreal : ContMDiff IM 𝓘(ℝ, ℍ[ℝ]) k
      (fun x ↦ ((Real.sqrt ((1 + ip x) / 2) : ℝ) : ℍ[ℝ])) := by
    have hsm : (fun x ↦ ((Real.sqrt ((1 + ip x) / 2) : ℝ) : ℍ[ℝ])) =
        fun x ↦ Real.sqrt ((1 + ip x) / 2) • (1 : ℍ[ℝ]) := by
      funext x
      generalize Real.sqrt ((1 + ip x) / 2) = r
      ext <;> simp
    rw [hsm]; exact hsmulQ.contMDiff.comp (ha.prodMk_space contMDiff_const)
  have him_scaled : ContMDiff IM 𝓘(ℝ, ℍ[ℝ]) k
      (fun x ↦ (2 + 2 * ip x)⁻¹.sqrt •
        vecToImQuat.toContinuousLinearMap (crossVecCLM (v₁ x) (v₂ x))) :=
    hsmulQ.contMDiff.comp (hb.prodMk_space him)
  let F : M → ℍ[ℝ] := fun x ↦
    ((Real.sqrt ((1 + ip x) / 2) : ℝ) : ℍ[ℝ]) +
      (2 + 2 * ip x)⁻¹.sqrt • vecToImQuat.toContinuousLinearMap (crossVecCLM (v₁ x) (v₂ x))
  have hF_eq : ∀ x, F x = (dihedralSphere (f₁ x) (f₂ x) (h x)).1 := fun x ↦ by
    rw [coe_dihedralSphere]; rfl
  have hmem (x : M) : F x ∈ S³ := by
    rw [hF_eq x]; exact (dihedralSphere (f₁ x) (f₂ x) (h x)).2
  have hcod : (fun x ↦ dihedralSphere (f₁ x) (f₂ x) (h x)) = Set.codRestrict F S³ hmem :=
    funext fun x ↦ Subtype.ext (hF_eq x).symm
  rw [hcod]
  exact ContMDiff.codRestrict_sphere (n := 3) (hreal.add him_scaled) hmem

private def scaleDisk (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (z : Metric.closedBall (0 : ℂ) 1) :
    Metric.closedBall (0 : ℂ) 1 :=
  ⟨r • z.1, by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr0]
    exact le_trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp z.2) hr0)
      (by simpa using hr1)⟩

private lemma contMDiff_scaleDisk (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {k : ℕ∞ω} :
    ContMDiff (𝓡∂ 2) (𝓡∂ 2) k (scaleDisk r hr0 hr1) := by
  rw [contMDiff_iff_comp_subtypeVal_closedBall (n := 2)]
  exact ((contDiff_const (c := r)).smul contDiff_id).contMDiff.comp
    (contMDiff_subtypeVal_closedBall (n := 2))

private lemma ne_neg_of_dist_lt_one {p p' : S²} (h : dist p p' < 1) : p ≠ -p' := by
  intro heq
  have hd : dist p p' = 2 := by
    rw [Subtype.dist_eq, dist_eq_norm, heq, coe_neg_sphere,
      show -p'.1 - p'.1 = (-2 : ℝ) • p'.1 by module,
      norm_smul, norm_neg, Real.norm_of_nonneg zero_le_two,
      mem_sphere_zero_iff_norm.mp p'.2, mul_one]
  linarith

/-- Every `C²` map `S : D² → S²` on the closed complex unit disk admits a global `C²` lift
`Stilde : D² → S³` along the Hopf fibration `hopfMap`. -/
theorem exists_contMDiff_hopfLift_unitDisk
    {S : Metric.closedBall (0 : ℂ) 1 → S²} (hS : ContMDiff (𝓡∂ 2) (𝓡 2) 2 S) :
    ∃ Stilde : Metric.closedBall (0 : ℂ) 1 → S³,
      ContMDiff (𝓡∂ 2) (𝓡 3) 2 Stilde ∧ ∀ z, hopfMap (Stilde z) = S z := by
  have _ : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hS.continuous) 1
      zero_lt_one
  let N : ℕ := ⌊1 / δ⌋₊ + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hN_inv : (N : ℝ)⁻¹ < δ := by
    have h1 : 1 / δ < (N : ℝ) := by
      dsimp only [N]; push_cast; exact Nat.lt_floor_add_one (1 / δ)
    rw [div_lt_iff₀ hδ_pos] at h1
    rw [inv_lt_comm₀ hN_real hδ_pos]
    exact (inv_lt_iff_one_lt_mul₀ hδ_pos).mpr (by linarith)
  have hstep_ne : ∀ (m : ℕ) (hm : m < N) (z : Metric.closedBall (0 : ℂ) 1),
      S (scaleDisk ((m : ℝ) / (N : ℝ)) (by positivity)
          ((div_le_one hN_real).mpr (Nat.cast_le.mpr hm.le)) z) ≠
        -S (scaleDisk (((m + 1 : ℕ) : ℝ) / (N : ℝ)) (by positivity)
          ((div_le_one hN_real).mpr (Nat.cast_le.mpr hm)) z) := by
    intro m hm z
    apply ne_neg_of_dist_lt_one
    apply hδ
    rw [Subtype.dist_eq, dist_eq_norm]
    dsimp only [scaleDisk]
    rw [Complex.real_smul, Complex.real_smul, ← sub_mul, norm_mul, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
    push_cast
    have hdiff : |(m : ℝ) / (N : ℝ) - ((m : ℝ) + 1) / (N : ℝ)| = (N : ℝ)⁻¹ := by
      rw [show (m : ℝ) / (N : ℝ) - ((m : ℝ) + 1) / (N : ℝ) = -((N : ℝ)⁻¹) by ring,
        abs_neg, abs_of_pos (inv_pos.mpr hN_real)]
    rw [hdiff]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (inv_nonneg.mpr hN_real.le)
      (mem_closedBall_zero_iff.mp z.2)) hN_inv
  have h_ind : ∀ (k : ℕ) (hk : k ≤ N),
      ∃ L : Metric.closedBall (0 : ℂ) 1 → S³,
        ContMDiff (𝓡∂ 2) (𝓡 3) 2 L ∧
          ∀ z, hopfMap (L z) =
            S (scaleDisk ((k : ℝ) / (N : ℝ)) (by positivity)
              ((div_le_one hN_real).mpr (Nat.cast_le.mpr hk)) z) := by
    intro k
    induction k with
    | zero =>
      intro hk
      refine ⟨fun _ ↦ choiceOfLift (S ⟨0, mem_closedBall_self zero_le_one⟩),
        contMDiff_const, fun z ↦ ?_⟩
      rw [hopfMap_choiceOfLift]
      congr 1; apply Subtype.ext; simp [scaleDisk]
    | succ k ih =>
      intro hk
      obtain ⟨L₀, hL₀_diff, hL₀_lift⟩ := ih (Nat.le_of_succ_le hk)
      let p₀ : Metric.closedBall (0 : ℂ) 1 → S² := fun z ↦
        S (scaleDisk ((k : ℝ) / (N : ℝ)) (by positivity)
          ((div_le_one hN_real).mpr (Nat.cast_le.mpr (Nat.le_of_succ_le hk))) z)
      let p₁ : Metric.closedBall (0 : ℂ) 1 → S² := fun z ↦
        S (scaleDisk (((k + 1 : ℕ) : ℝ) / (N : ℝ)) (by positivity)
          ((div_le_one hN_real).mpr (Nat.cast_le.mpr hk)) z)
      have hp₀ : ContMDiff (𝓡∂ 2) (𝓡 2) 2 p₀ := hS.comp (contMDiff_scaleDisk _ _ _)
      have hp₁ : ContMDiff (𝓡∂ 2) (𝓡 2) 2 p₁ := hS.comp (contMDiff_scaleDisk _ _ _)
      refine ⟨fun z ↦ dihedralSphere (p₀ z) (p₁ z) (hstep_ne k hk z) * L₀ z, ?_, ?_⟩
      · exact (contMDiff_mul_sphereQuat.of_le le_top).comp
          ((contMDiff_dihedralSphere hp₀ hp₁ (hstep_ne k hk)).prodMk hL₀_diff)
      · intro z
        exact hopfMap_dihedralSphere_mul (hstep_ne k hk z) (hL₀_lift z)
  obtain ⟨Stilde, hStilde_diff, hStilde_lift⟩ := h_ind N le_rfl
  refine ⟨Stilde, hStilde_diff, fun z ↦ ?_⟩
  rw [hStilde_lift z]
  congr 1; apply Subtype.ext
  dsimp only [scaleDisk]
  rw [div_self hN_real.ne', one_smul]

end RadialDihedralLift

/-! ### 4. Existence of smooth spanning disks via moment-curve avoidance -/

section SpanningSurface

/-- A `C²` map `S : Metric.closedBall (0 : ℂ) 1 → S²` is a **spanning surface** (enclosed region)
for an oriented spherical polygon `Γ` if its boundary agrees with `Γ.polygonLoop`. -/
def SphericalPolygon.IsSpanningSurface {n : ℕ} [NeZero n] (Γ : SphericalPolygon n)
    (S : Metric.closedBall (0 : ℂ) 1 → S²) : Prop :=
  ContMDiff (𝓡∂ 2) (𝓡 2) 2 S ∧ ∀ θ : ℝ, S (unitDiskBoundaryLoop θ) = Γ.polygonLoop θ

@[grind =]
theorem SphericalPolygon.isSpanningSurface_iff {n : ℕ} [NeZero n] (Γ : SphericalPolygon n)
    (S : Metric.closedBall (0 : ℂ) 1 → S²) :
    Γ.IsSpanningSurface S ↔
      ContMDiff (𝓡∂ 2) (𝓡 2) 2 S ∧ ∀ θ : ℝ, S (unitDiskBoundaryLoop θ) = Γ.polygonLoop θ :=
  Iff.rfl

private lemma greatCircleArc_mem_span {p p' : S²} (h : p ≠ -p') (t : ℝ) :
    (greatCircleArc p p' t).1 ∈
      Submodule.span ℝ ({p.1, p'.1} : Set (EuclideanSpace ℝ (Fin 3))) := by
  by_cases hpp : p = p'
  · subst hpp
    rw [greatCircleArc_self]
    exact Submodule.subset_span (Set.mem_insert p.1 _)
  · rw [coe_greatCircleArc_eq_slerp hpp h t]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert p.1 _)))
      (Submodule.smul_mem _ _
        (Submodule.sub_mem _
          (Submodule.subset_span (Set.mem_insert_of_mem p.1 (Set.mem_singleton p'.1)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert p.1 _)))))

/-- Every spherical polygon boundary loop `Γ.polygonLoop` misses at least one point of `S²`,
yielding an antipodal pole `q₀ ∈ S²` such that `Γ.polygonLoop θ ≠ -q₀` for all `θ : ℝ`. -/
theorem SphericalPolygon.exists_point_notMem_polygonLoop {n : ℕ} [NeZero n]
    (Γ : SphericalPolygon n) :
    ∃ q₀ : S², ∀ θ : ℝ, Γ.polygonLoop θ ≠ -q₀ := by
  have hex_normal : ∀ i : Fin n, ∃ w : EuclideanSpace ℝ (Fin 3), w ≠ 0 ∧
      ∀ t : ℝ, ⟪w, (greatCircleArc (Γ.vertex i) (Γ.vertex (finRotate n i)) t).1⟫_ℝ = 0 := by
    intro i
    have h3 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
    let W : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
      Submodule.span ℝ ({(Γ.vertex i).1, (Γ.vertex (finRotate n i)).1} :
        Set (EuclideanSpace ℝ (Fin 3)))
    have hfin_lt : Module.finrank ℝ W < Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
      have hle : Module.finrank ℝ W ≤ 2 := by
        have h1 := finrank_span_le_card (R := ℝ)
          ({(Γ.vertex i).1, (Γ.vertex (finRotate n i)).1} : Set (EuclideanSpace ℝ (Fin 3)))
        have h2 : ({(Γ.vertex i).1, (Γ.vertex (finRotate n i)).1} :
            Set (EuclideanSpace ℝ (Fin 3))).toFinset.card ≤ 2 := by
          rw [Set.toFinset_insert, Set.toFinset_singleton]
          have hc := Finset.card_insert_le (Γ.vertex i).1 {(Γ.vertex (finRotate n i)).1}
          simpa using hc
        exact h1.trans h2
      omega
    have hW_ne_top : W ≠ ⊤ := fun htop ↦ by
      rw [htop, finrank_top] at hfin_lt; exact lt_irrefl _ hfin_lt
    have horth_ne_bot : Wᗮ ≠ ⊥ := by
      intro hbot
      have hsum := Submodule.finrank_add_finrank_orthogonal W
      rw [hbot, finrank_bot, add_zero, h3] at hsum
      omega
    obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne_bot
    refine ⟨w, hw0, fun t ↦ ?_⟩
    exact Submodule.inner_left_of_mem_orthogonal
      (greatCircleArc_mem_span (Γ.ne_neg_next i) t) hwW
  choose w hw0 hworth using hex_normal
  let v : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ WithLp.toLp 2 ![1, s, s ^ 2]
  let P : Fin n → Polynomial ℝ := fun i ↦
    Polynomial.C (WithLp.ofLp (w i) 0) +
      Polynomial.C (WithLp.ofLp (w i) 1) * Polynomial.X +
      Polynomial.C (WithLp.ofLp (w i) 2) * Polynomial.X ^ 2
  have hP_eval (i : Fin n) (s : ℝ) : Polynomial.eval s (P i) = ⟪w i, v s⟫_ℝ := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [P, v]; ring
  have hP_ne (i : Fin n) : P i ≠ 0 := by
    intro h0
    apply hw0 i
    ext j
    fin_cases j
    · simpa [P] using congrArg (fun q : Polynomial ℝ ↦ q.coeff 0) h0
    · simpa [P] using congrArg (fun q : Polynomial ℝ ↦ q.coeff 1) h0
    · simpa [P] using congrArg (fun q : Polynomial ℝ ↦ q.coeff 2) h0
  let bad : Finset ℝ := Finset.univ.biUnion fun i : Fin n ↦ (P i).roots.toFinset
  obtain ⟨s₀, hs₀⟩ := Infinite.exists_notMem_finset bad
  have hv_ne : v s₀ ≠ 0 := fun h0 ↦ by
    have := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ WithLp.ofLp u 0) h0
    simp [v] at this
  have hnorm_pos : 0 < ‖v s₀‖ := norm_pos_iff.mpr hv_ne
  let u₀ : S² := ⟨‖v s₀‖⁻¹ • v s₀, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
      inv_mul_cancel₀ hnorm_pos.ne']⟩
  refine ⟨-u₀, fun θ hθ ↦ ?_⟩
  rw [neg_neg] at hθ
  let i : Fin n := (finRotate n ^ ⌊(n : ℝ) * θ / (2 * Real.pi)⌋) (0 : Fin n)
  have hinner0 : ⟪w i, (Γ.polygonLoop θ).1⟫_ℝ = 0 := hworth i _
  rw [hθ] at hinner0
  have hinner_u₀ : ⟪w i, u₀.1⟫_ℝ = ‖v s₀‖⁻¹ * ⟪w i, v s₀⟫_ℝ := inner_smul_right _ _ _
  rw [hinner_u₀, mul_eq_zero, inv_eq_zero] at hinner0
  rcases hinner0 with h0 | hroot
  · exact hnorm_pos.ne' h0
  · rw [← hP_eval] at hroot
    exact hs₀ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hP_ne i)).mpr hroot)⟩)

private def circleFactor {M : Type*} (f : ℝ → M) (u : Circle) : M :=
  f (Complex.arg (u : ℂ))

private lemma circleFactor_exp {M : Type*} {f : ℝ → M}
    (hf : Function.Periodic f (2 * Real.pi)) (θ : ℝ) :
    circleFactor f (Circle.exp θ) = f θ := by
  dsimp only [circleFactor]
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.mp (Circle.exp_arg (Circle.exp θ))
  rw [hk]
  exact hf.int_mul k θ

private lemma arg_eq_arctan_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    Complex.arg z = Real.arctan (z.im / z.re) := by
  set θ : ℝ := Real.arctan (z.im / z.re)
  have hθ_mem : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := Real.arctan_mem_Ioo _
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo hθ_mem
  have htan : Real.tan θ = z.im / z.re := Real.tan_arctan _
  have hsin : Real.sin θ = (z.im / z.re) * Real.cos θ := by
    rw [← htan, Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ hcos_pos.ne']
  have hz_eq : z = ((z.re / Real.cos θ : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero]
      exact (div_mul_cancel₀ _ hcos_pos.ne').symm
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, add_zero, hsin]
      field_simp [hcos_pos.ne']
  rw [hz_eq, Complex.arg_real_mul _ (div_pos hz hcos_pos), Complex.arg_exp_mul_I]
  exact (toIocMod_eq_self Real.two_pi_pos).mpr
    ⟨by linarith [hθ_mem.1, Real.pi_pos], by linarith [hθ_mem.2, Real.pi_pos]⟩

private lemma contMDiff_circleFactor {EM HM M : Type*} [NormedAddCommGroup EM]
    [NormedSpace ℝ EM] [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
    [TopologicalSpace M] [ChartedSpace HM M] {f : ℝ → M}
    (hf_per : Function.Periodic f (2 * Real.pi))
    (hf_diff : ContMDiff 𝓘(ℝ, ℝ) IM ∞ f) :
    ContMDiff (𝓡 1) IM ∞ (circleFactor f) := by
  intro u₀
  let rel : Circle → ℂ := fun u ↦ ((u₀⁻¹ * u : Circle) : ℂ)
  have hmul : ContMDiff (𝓡 1) (𝓡 1) ∞ (fun u : Circle ↦ u₀⁻¹ * u) :=
    (contMDiff_const (c := u₀⁻¹)).mul contMDiff_id
  have hrel_diff : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ rel :=
    (contMDiff_coe_sphere (E := ℂ) (n := 1)).comp hmul
  have hre_diff : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun u ↦ (rel u).re) :=
    Complex.reCLM.contDiff.contMDiff.comp hrel_diff
  have him_diff : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun u ↦ (rel u).im) :=
    Complex.imCLM.contDiff.contMDiff.comp hrel_diff
  let U : Set Circle := {u : Circle | 0 < (rel u).re}
  have hU_open : IsOpen U := isOpen_lt continuous_const hre_diff.continuous
  have hu₀_U : u₀ ∈ U := by
    change 0 < (((u₀⁻¹ * u₀ : Circle) : ℂ)).re
    rw [inv_mul_cancel, Circle.coe_one, Complex.one_re]; exact zero_lt_one
  let θ₀ : ℝ := Complex.arg (u₀ : ℂ)
  have hquo_on : ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun u ↦ (rel u).im / (rel u).re) U := fun u hu ↦
    have hu' : (rel u).re ≠ 0 := ne_of_gt (show 0 < (rel u).re from hu)
    (contDiffAt_fst.div contDiffAt_snd hu').comp_contMDiffWithinAt
      ((him_diff.prodMk_space hre_diff).contMDiffOn u hu)
  let g : Circle → ℝ := fun u ↦ θ₀ + Real.arctan ((rel u).im / (rel u).re)
  have hg_on : ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ g U :=
    contMDiffOn_const.add (Real.contDiff_arctan.contMDiff.comp_contMDiffOn hquo_on)
  have heq : EqOn (circleFactor f) (f ∘ g) U := by
    intro u hu
    have hexp_u : Circle.exp (g u) = u := by
      dsimp [g]
      rw [Circle.exp_add, ← arg_eq_arctan_of_re_pos hu]
      change Circle.exp (Complex.arg (u₀ : ℂ)) *
        Circle.exp (Complex.arg ((u₀⁻¹ * u : Circle) : ℂ)) = u
      rw [Circle.exp_arg (u₀⁻¹ * u), Circle.exp_arg u₀, mul_inv_cancel_left]
    calc circleFactor f u = circleFactor f (Circle.exp (g u)) := by rw [hexp_u]
      _ = f (g u) := circleFactor_exp hf_per (g u)
  exact ((hf_diff.comp_contMDiffOn hg_on).contMDiffAt
    (hU_open.mem_nhds hu₀_U)).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (hU_open.mem_nhds hu₀_U) heq)

private def unitCircleProj (z : ℂ) : Circle :=
  if hz : z ≠ 0 then
    ⟨NormedSpace.normalize z,
      mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize_eq_one_iff.mpr hz)⟩
  else 1

private lemma unitCircleProj_of_ne {z : ℂ} (h : z ≠ 0) :
    unitCircleProj z =
      ⟨NormedSpace.normalize z,
        mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize_eq_one_iff.mpr h)⟩ :=
  dite_eq_left_of_eq_true (eq_true h)

private lemma coe_unitCircleProj_of_ne {z : ℂ} (hz : z ≠ 0) :
    (unitCircleProj z : ℂ) = NormedSpace.normalize z :=
  congrArg Subtype.val (unitCircleProj_of_ne hz)

private lemma contMDiffOn_unitCircleProj :
    ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 1) ∞ unitCircleProj {z : ℂ | 1 / 4 < ‖z‖ ^ 2} := by
  let O : Opens ℂ := ⟨{0}ᶜ, isOpen_compl_singleton⟩
  let gO : ℂ → O := fun z ↦ if hz : z ≠ 0 then ⟨z, hz⟩ else ⟨1, one_ne_zero⟩
  have hgO_coe : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (Subtype.val ∘ gO) {z : ℂ | 1 / 4 < ‖z‖ ^ 2} :=
    contMDiffOn_id.congr fun z hz ↦ by
      have hne : z ≠ 0 := fun h0 ↦ by simp [h0] at hz; linarith
      change (gO z : ℂ) = z
      dsimp only [gO]
      split_ifs
      rfl
  have hgO : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ gO {z : ℂ | 1 / 4 < ‖z‖ ^ 2} :=
    (TauCeti.ContMDiffOn.subtypeVal_comp_iff O gO _).mp hgO_coe
  refine ((TauCeti.contMDiff_normalize_sphere (E := ℂ) (n := 1) (m := ∞)).comp_contMDiffOn
    hgO).congr fun z hz ↦ ?_
  have hne : z ≠ 0 := fun h0 ↦ by simp [h0] at hz; linarith
  apply Subtype.ext
  change (unitCircleProj z : ℂ) = NormedSpace.normalize (gO z : ℂ)
  rw [coe_unitCircleProj_of_ne hne]
  congr 1
  dsimp only [gO]
  split_ifs
  rfl

private def radialCutoff (r : ℝ) : ℝ :=
  Real.smoothTransition (4 * r - 2)

private lemma contDiff_radialCutoff : ContDiff ℝ ∞ radialCutoff :=
  (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)

private def spanningDiskAux (q₀ : S²) (cLoop : Circle → S²) (z : ℂ) :
    EuclideanSpace ℝ (Fin 3) :=
  if 1 / 2 < ‖z‖ ^ 2 then
    (1 - radialCutoff (‖z‖ ^ 2)) • q₀.1 +
      radialCutoff (‖z‖ ^ 2) • (cLoop (unitCircleProj z)).1
  else
    q₀.1

private lemma contDiff_spanningDiskAux (q₀ : S²) {cLoop : Circle → S²}
    (hcLoop : ContMDiff (𝓡 1) (𝓡 2) ∞ cLoop) :
    ContDiff ℝ ∞ (spanningDiskAux q₀ cLoop) := by
  rw [← contMDiff_iff_contDiff]
  intro z₀
  by_cases hz₀ : ‖z₀‖ ^ 2 < 1 / 2
  · let U₁ : Set ℂ := {z : ℂ | ‖z‖ ^ 2 < 1 / 2}
    have hU₁ : IsOpen U₁ := isOpen_lt (continuous_norm.pow 2) continuous_const
    have heq₁ : EqOn (spanningDiskAux q₀ cLoop) (fun _ ↦ q₀.1) U₁ := fun z hz ↦ by
      have hlt : ‖z‖ ^ 2 < 1 / 2 := hz
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hlt.le)
    exact contMDiffAt_const.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hU₁.mem_nhds hz₀) heq₁)
  · have hz₀' : 1 / 4 < ‖z₀‖ ^ 2 := by linarith
    let U₂ : Set ℂ := {z : ℂ | 1 / 4 < ‖z‖ ^ 2}
    have hU₂ : IsOpen U₂ := isOpen_lt continuous_const (continuous_norm.pow 2)
    let G₂ : ℂ → EuclideanSpace ℝ (Fin 3) := fun z ↦
      (1 - radialCutoff (‖z‖ ^ 2)) • q₀.1 +
        radialCutoff (‖z‖ ^ 2) • (cLoop (unitCircleProj z)).1
    have heq₂ : EqOn (spanningDiskAux q₀ cLoop) G₂ U₂ := by
      intro z _; dsimp only [spanningDiskAux, G₂]
      split_ifs with hlt
      · rfl
      · have h0 : radialCutoff (‖z‖ ^ 2) = 0 :=
          Real.smoothTransition.zero_of_nonpos (by linarith [not_lt.mp hlt])
        rw [h0]; simp
    have hnormSq_on : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (fun z : ℂ ↦ ‖z‖ ^ 2) U₂ := by
      have hne : ∀ z ∈ U₂, z ≠ 0 := fun z hz h0 ↦ by simp [U₂, h0] at hz; linarith
      exact ((contDiffOn_id.norm ℝ hne).pow 2).contMDiffOn
    have hρ_on : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (fun z : ℂ ↦ radialCutoff (‖z‖ ^ 2)) U₂ :=
      contDiff_radialCutoff.contMDiff.comp_contMDiffOn hnormSq_on
    have hC_on : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
        (fun z : ℂ ↦ (cLoop (unitCircleProj z)).1) U₂ :=
      (contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).comp_contMDiffOn
        (hcLoop.comp_contMDiffOn contMDiffOn_unitCircleProj)
    have hG₂_on : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ G₂ U₂ :=
      ((contMDiffOn_const.sub hρ_on).smul contMDiffOn_const).add (hρ_on.smul hC_on)
    exact (hG₂_on.contMDiffAt (hU₂.mem_nhds hz₀')).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hU₂.mem_nhds hz₀') heq₂)

private lemma spanningDiskAux_ne_zero {q₀ : S²} {cLoop : Circle → S²}
    (hq₀ : ∀ u : Circle, cLoop u ≠ -q₀) (z : ℂ) :
    spanningDiskAux q₀ cLoop z ≠ 0 := by
  dsimp only [spanningDiskAux]
  split_ifs with hlt
  · intro h0
    set t : ℝ := radialCutoff (‖z‖ ^ 2)
    set p : S² := cLoop (unitCircleProj z)
    have ht0 : 0 ≤ t := Real.smoothTransition.nonneg _
    have ht1 : t ≤ 1 := Real.smoothTransition.le_one _
    have hnorm_eq : ‖(1 - t) • q₀.1‖ = ‖t • p.1‖ := by
      rw [← neg_neg (t • p.1), norm_neg, eq_neg_of_add_eq_zero_left h0]
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht1),
      Real.norm_of_nonneg ht0, mem_sphere_zero_iff_norm.mp q₀.2,
      mem_sphere_zero_iff_norm.mp p.2, mul_one, mul_one] at hnorm_eq
    have ht_half : t = 1 / 2 := by linarith
    rw [ht_half, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← smul_add, smul_eq_zero] at h0
    rcases h0 with hhalf | hsum
    · norm_num at hhalf
    · have hqp : q₀ = -p := Subtype.ext (add_eq_zero_iff_eq_neg.mp hsum)
      apply hq₀ (unitCircleProj z)
      rw [hqp, neg_neg]
  · exact ne_zero_of_mem_unit_sphere q₀

private def spanningDisk (q₀ : S²) (cLoop : Circle → S²)
    (hq₀ : ∀ u : Circle, cLoop u ≠ -q₀) (z : Metric.closedBall (0 : ℂ) 1) : S² :=
  ⟨‖spanningDiskAux q₀ cLoop z.1‖⁻¹ • spanningDiskAux q₀ cLoop z.1, by
    rw [mem_sphere_zero_iff_norm, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (spanningDiskAux_ne_zero hq₀ z.1))]⟩

private lemma contMDiff_spanningDisk (q₀ : S²) {cLoop : Circle → S²}
    (hcLoop : ContMDiff (𝓡 1) (𝓡 2) ∞ cLoop) (hq₀ : ∀ u : Circle, cLoop u ≠ -q₀) :
    ContMDiff (𝓡∂ 2) (𝓡 2) 2 (spanningDisk q₀ cLoop hq₀) := by
  have hG_diff : ContDiff ℝ ∞ (spanningDiskAux q₀ cLoop) :=
    contDiff_spanningDiskAux q₀ hcLoop
  have hG_ne : ∀ z : ℂ, spanningDiskAux q₀ cLoop z ≠ 0 := spanningDiskAux_ne_zero hq₀
  have hS_amb : ContDiff ℝ ∞ (fun z : ℂ ↦
      ‖spanningDiskAux q₀ cLoop z‖⁻¹ • spanningDiskAux q₀ cLoop z) :=
    ((hG_diff.norm ℝ hG_ne).inv fun z ↦ norm_ne_zero_iff.mpr (hG_ne z)).smul hG_diff
  have hmem (z : Metric.closedBall (0 : ℂ) 1) :
      ‖spanningDiskAux q₀ cLoop z.1‖⁻¹ • spanningDiskAux q₀ cLoop z.1 ∈ S² :=
    (spanningDisk q₀ cLoop hq₀ z).2
  have hcod : spanningDisk q₀ cLoop hq₀ =
      Set.codRestrict (fun z : Metric.closedBall (0 : ℂ) 1 ↦
        ‖spanningDiskAux q₀ cLoop z.1‖⁻¹ • spanningDiskAux q₀ cLoop z.1) S² hmem :=
    funext fun _ ↦ rfl
  rw [hcod]
  exact (ContMDiff.codRestrict_sphere (n := 2)
    (hS_amb.contMDiff.comp (contMDiff_subtypeVal_closedBall (n := 2))) hmem).of_le
    (by simp : (2 : ℕ∞ω) ≤ ∞)

/-- Every oriented spherical polygon `Γ` admits a `C²` spanning disk `S : D² → S²`. -/
theorem SphericalPolygon.exists_isSpanningSurface {n : ℕ} [NeZero n] (Γ : SphericalPolygon n) :
    ∃ S : Metric.closedBall (0 : ℂ) 1 → S², Γ.IsSpanningSurface S := by
  obtain ⟨q₀, hq₀⟩ := Γ.exists_point_notMem_polygonLoop
  let cLoop : Circle → S² := circleFactor Γ.polygonLoop
  have hcLoop : ContMDiff (𝓡 1) (𝓡 2) ∞ cLoop :=
    contMDiff_circleFactor Γ.periodic_polygonLoop Γ.contMDiff_polygonLoop
  have hq₀' : ∀ u : Circle, cLoop u ≠ -q₀ := fun u ↦ hq₀ (Complex.arg (u : ℂ))
  refine ⟨spanningDisk q₀ cLoop hq₀', contMDiff_spanningDisk q₀ hcLoop hq₀', fun θ ↦ ?_⟩
  apply Subtype.ext
  have hnorm1 : ‖(unitDiskBoundaryLoop θ : ℂ)‖ = 1 := by
    rw [coe_unitDiskBoundaryLoop]; exact Circle.norm_coe _
  have hunit_eq : unitCircleProj (unitDiskBoundaryLoop θ : ℂ) = Circle.exp θ := by
    have hne : (unitDiskBoundaryLoop θ : ℂ) ≠ 0 := by
      rw [coe_unitDiskBoundaryLoop]; exact Circle.coe_ne_zero _
    apply Subtype.ext
    rw [coe_unitCircleProj_of_ne hne, NormedSpace.normalize, hnorm1, inv_one, one_smul,
      coe_unitDiskBoundaryLoop]
  have hρ_one : radialCutoff 1 = 1 :=
    Real.smoothTransition.one_of_one_le (by norm_num)
  have hG_bdry : spanningDiskAux q₀ cLoop (unitDiskBoundaryLoop θ : ℂ) = (Γ.polygonLoop θ).1 := by
    dsimp only [spanningDiskAux]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (by rw [hnorm1]; norm_num) h,
      hnorm1, one_pow, hρ_one, sub_self, zero_smul, one_smul, zero_add, hunit_eq]
    dsimp only [cLoop]
    rw [circleFactor_exp Γ.periodic_polygonLoop θ]
  change ‖spanningDiskAux q₀ cLoop (unitDiskBoundaryLoop θ : ℂ)‖⁻¹ •
    spanningDiskAux q₀ cLoop (unitDiskBoundaryLoop θ : ℂ) = _
  rw [hG_bdry, mem_sphere_zero_iff_norm.mp (Γ.polygonLoop θ).2, inv_one, one_smul]

end SpanningSurface

/-! ### 5. Signed area modulo `4π` and Hopf loop area formulas -/

section SignedAreaAndHopf

private lemma coe_addCircle_four_pi_eq_of_sub_eq_int_mul {x y : ℝ} {k : ℤ}
    (h : x - y = k * (4 * Real.pi)) :
    (x : AddCircle (4 * Real.pi)) = (y : AddCircle (4 * Real.pi)) := by
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
  refine ⟨-k, ?_⟩
  simp only [zsmul_eq_mul, Int.cast_neg, neg_add_eq_sub]
  linarith

/-- Any two `C²` spanning disks `S₁, S₂ : D² → S²` of the same oriented spherical polygon `Γ`
have equal signed area modulo `4π`. -/
theorem SphericalPolygon.integralTopForm_spanningSurface_eq_mod_four_pi {n : ℕ} [NeZero n]
    (Γ : SphericalPolygon n) {S₁ S₂ : Metric.closedBall (0 : ℂ) 1 → S²}
    (hS₁ : Γ.IsSpanningSurface S₁) (hS₂ : Γ.IsSpanningSurface S₂) :
    (TauCeti.integralTopForm unitDiskOrientation
        (TauCeti.mpullback (𝓡∂ 2) (𝓡 2) S₁ TauCeti.sphereAreaForm.1) :
      AddCircle (4 * Real.pi)) =
      (TauCeti.integralTopForm unitDiskOrientation
        (TauCeti.mpullback (𝓡∂ 2) (𝓡 2) S₂ TauCeti.sphereAreaForm.1) :
      AddCircle (4 * Real.pi)) := by
  obtain ⟨Stilde₁, hStilde₁, hlift₁⟩ := exists_contMDiff_hopfLift_unitDisk hS₁.1
  obtain ⟨Stilde₂, hStilde₂, hlift₂⟩ := exists_contMDiff_hopfLift_unitDisk hS₂.1
  let γ₁ : ℝ → S³ := Stilde₁ ∘ unitDiskBoundaryLoop
  let γ₂ : ℝ → S³ := Stilde₂ ∘ unitDiskBoundaryLoop
  have hγ₁ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) 2 γ₁ := hStilde₁.comp contMDiff_unitDiskBoundaryLoop
  have hγ₂ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) 2 γ₂ := hStilde₂.comp contMDiff_unitDiskBoundaryLoop
  have hπ (θ : ℝ) : hopfMap (γ₁ θ) = hopfMap (γ₂ θ) := by
    dsimp [γ₁, γ₂]
    rw [hlift₁, hlift₂, hS₁.2 θ, hS₂.2 θ]
  let u : ℝ → Circle := fun θ ↦ fiberRatio (γ₁ θ) (γ₂ θ) (hπ θ)
  have hu : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) 1 u :=
    (contMDiff_fiberRatio_comp hγ₁ hγ₂ hπ).of_le one_le_two
  have hu_per : u (2 * Real.pi) = u 0 := by
    apply Subtype.ext
    rw [coe_fiberRatio, coe_fiberRatio]
    have h1 : γ₁ (2 * Real.pi) = γ₁ 0 := by dsimp [γ₁]; rw [unitDiskBoundaryLoop_two_pi]
    have h2 : γ₂ (2 * Real.pi) = γ₂ 0 := by dsimp [γ₂]; rw [unitDiskBoundaryLoop_two_pi]
    simp only [h1, h2]
  have hγ₂_eq : γ₂ = fun θ ↦ hopfCircleAction.smul (u θ) (γ₁ θ) :=
    funext fun θ ↦ (hopfCircleAction_smul_fiberRatio (hπ θ)).symm
  have hg₁ := isPrequantumBundle_hopf.lifted_greens_theorem hStilde₁ hlift₁
  have hg₂ := isPrequantumBundle_hopf.lifted_greens_theorem hStilde₂ hlift₂
  have hgauge := pathIntegral_hopfOneForm_smul hu (hγ₁.of_le one_le_two) 0 (2 * Real.pi)
  rw [← hγ₂_eq] at hgauge
  obtain ⟨k, hk⟩ := exists_int_pathIntegral_circleAngularForm_of_eq hu hu_per
  apply coe_addCircle_four_pi_eq_of_sub_eq_int_mul (k := -k)
  rw [hg₁, hg₂]
  have hdiff : TauCeti.pathIntegral hopfOneForm.1 γ₂ 0 (2 * Real.pi) -
      TauCeti.pathIntegral hopfOneForm.1 γ₁ 0 (2 * Real.pi) = k * (4 * Real.pi) := by
    rw [hgauge, hk]; ring
  change TauCeti.pathIntegral hopfOneForm.1 γ₁ 0 (2 * Real.pi) -
    TauCeti.pathIntegral hopfOneForm.1 γ₂ 0 (2 * Real.pi) = ((-k : ℤ) : ℝ) * (4 * Real.pi)
  push_cast; linarith

/-- The **signed area** `Area(Γ) ∈ ℝ / (4π ℤ)` (`AddCircle (4 * Real.pi)`) of an oriented
spherical polygon `Γ`, defined as the total signed area `∬_{S_Γ} σ mod 4π` of any smooth
spanning disk `S_Γ : D² → S²`. -/
def SphericalPolygon.signedArea {n : ℕ} [NeZero n] (Γ : SphericalPolygon n) :
    AddCircle (4 * Real.pi) :=
  (TauCeti.integralTopForm unitDiskOrientation
    (TauCeti.mpullback (𝓡∂ 2) (𝓡 2) (Γ.exists_isSpanningSurface).choose
      TauCeti.sphereAreaForm.1) : AddCircle (4 * Real.pi))

/-- For any `C²` spanning disk `S : D² → S²` of `Γ`,
`Γ.signedArea = (∬_{D²} S^* σ : AddCircle (4 * Real.pi))`. -/
theorem SphericalPolygon.signedArea_eq {n : ℕ} [NeZero n] (Γ : SphericalPolygon n)
    {S : Metric.closedBall (0 : ℂ) 1 → S²} (hS : Γ.IsSpanningSurface S) :
    Γ.signedArea =
      (TauCeti.integralTopForm unitDiskOrientation
        (TauCeti.mpullback (𝓡∂ 2) (𝓡 2) S TauCeti.sphereAreaForm.1) :
      AddCircle (4 * Real.pi)) :=
  Γ.integralTopForm_spanningSurface_eq_mod_four_pi (Γ.exists_isSpanningSurface).choose_spec hS

/-- **Hopf loop area formula**: for any closed `C¹`
lift `Ctilde : ℝ → S³` (`Ctilde (2π) = Ctilde 0`, `hopfMap (Ctilde θ) = Γ.polygonLoop θ`),
`Area(Γ) = ∮_{Ctilde} α mod 4π`. -/
theorem SphericalPolygon.signedArea_eq_pathIntegral_hopfOneForm {n : ℕ} [NeZero n]
    (Γ : SphericalPolygon n) {Ctilde : ℝ → S³} (hC : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) 1 Ctilde)
    (hC_closed : Ctilde (2 * Real.pi) = Ctilde 0)
    (hC_lift : ∀ θ : ℝ, hopfMap (Ctilde θ) = Γ.polygonLoop θ) :
    Γ.signedArea =
      ((TauCeti.pathIntegral hopfOneForm.1 Ctilde 0 (2 * Real.pi) : ℝ) :
        AddCircle (4 * Real.pi)) := by
  let S := (Γ.exists_isSpanningSurface).choose
  have hS : Γ.IsSpanningSurface S := (Γ.exists_isSpanningSurface).choose_spec
  obtain ⟨Stilde, hStilde, hlift⟩ := exists_contMDiff_hopfLift_unitDisk hS.1
  let γ₀ : ℝ → S³ := Stilde ∘ unitDiskBoundaryLoop
  have hγ₀ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) 1 γ₀ :=
    (hStilde.comp contMDiff_unitDiskBoundaryLoop).of_le one_le_two
  have hπ (θ : ℝ) : hopfMap (γ₀ θ) = hopfMap (Ctilde θ) := by
    dsimp [γ₀]; rw [hlift, hS.2 θ, hC_lift θ]
  let u : ℝ → Circle := fun θ ↦ fiberRatio (γ₀ θ) (Ctilde θ) (hπ θ)
  have hu : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) 1 u := contMDiff_fiberRatio_comp hγ₀ hC hπ
  have hu_per : u (2 * Real.pi) = u 0 := by
    apply Subtype.ext
    rw [coe_fiberRatio, coe_fiberRatio]
    have hγ₀_per : γ₀ (2 * Real.pi) = γ₀ 0 := by dsimp [γ₀]; rw [unitDiskBoundaryLoop_two_pi]
    simp only [hγ₀_per, hC_closed]
  have hC_eq : Ctilde = fun θ ↦ hopfCircleAction.smul (u θ) (γ₀ θ) :=
    funext fun θ ↦ (hopfCircleAction_smul_fiberRatio (hπ θ)).symm
  have hgauge := pathIntegral_hopfOneForm_smul hu hγ₀ 0 (2 * Real.pi)
  rw [← hC_eq] at hgauge
  obtain ⟨k, hk⟩ := exists_int_pathIntegral_circleAngularForm_of_eq hu hu_per
  rw [Γ.signedArea_eq hS, isPrequantumBundle_hopf.lifted_greens_theorem hStilde hlift]
  apply coe_addCircle_four_pi_eq_of_sub_eq_int_mul (k := -k)
  have hdiff : TauCeti.pathIntegral hopfOneForm.1 Ctilde 0 (2 * Real.pi) -
      TauCeti.pathIntegral hopfOneForm.1 γ₀ 0 (2 * Real.pi) = k * (4 * Real.pi) := by
    rw [hgauge, hk]; ring
  change TauCeti.pathIntegral hopfOneForm.1 γ₀ 0 (2 * Real.pi) -
    TauCeti.pathIntegral hopfOneForm.1 Ctilde 0 (2 * Real.pi) = ((-k : ℤ) : ℝ) * (4 * Real.pi)
  push_cast; linarith

/-- **Hopf edge-sum area formula**: for any closed `C¹` lift
`Ctilde : ℝ → S³` of `Γ.polygonLoop`, `Area(Γ)` equals the sum of the `hopfOneForm` integrals
over the `n` edge parameter intervals `[2π i / n, 2π (i + 1) / n]` modulo `4π`. -/
theorem SphericalPolygon.signedArea_eq_sum_pathIntegral_hopfOneForm {n : ℕ} [NeZero n]
    (Γ : SphericalPolygon n) {Ctilde : ℝ → S³} (hC : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) 1 Ctilde)
    (hC_closed : Ctilde (2 * Real.pi) = Ctilde 0)
    (hC_lift : ∀ θ : ℝ, hopfMap (Ctilde θ) = Γ.polygonLoop θ) :
    Γ.signedArea =
      ((∑ i : Fin n, TauCeti.pathIntegral hopfOneForm.1 Ctilde
          (2 * Real.pi * (i : ℝ) / (n : ℝ)) (2 * Real.pi * ((i : ℝ) + 1) / (n : ℝ)) : ℝ) :
        AddCircle (4 * Real.pi)) := by
  rw [Γ.signedArea_eq_pathIntegral_hopfOneForm hC hC_closed hC_lift]
  exact congrArg (fun r : ℝ ↦ (r : AddCircle (4 * Real.pi)))
    (pathIntegral_eq_sum_sectors (n := n) (hopfOneForm.isSmoothForm.of_le zero_le) hC)

end SignedAreaAndHopf

end Papers.arxiv_2303_14555
