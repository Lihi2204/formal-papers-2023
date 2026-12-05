module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingzhe Xu, Cheng Lu, Zhibin Deng, Ya-Feng
   Liu, "New semidefinite relaxations for a class of complex quadratic programming problems",
   arXiv:2305.09934, https://arxiv.org/abs/2305.09934, DOI:
   https://doi.org/10.1007/s10898-023-01290-z. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Continuous and General Phase Angle Hulls in Complex Quadratic Programming

This module formalizes periodic phase membership, uniform discrete phase constellations
$\mathcal{A}^M$ and their Hermitian product closure, circular phase-constrained sets
$\mathcal{G}_{ij}(R_{ij})$, the exact convex hull of $\mathcal{G}_{ij}(R_{ij})$ over continuous
phase intervals $[\underline{\theta}_{ij}, \bar{\theta}_{ij}]$, and zero-containment monotonicity
and wide-interval criteria.

## Main declarations

- **Periodic phase membership**: `argMem`, `argMem_def`, `argMem_iff`, `phaseMem`, `phaseMem_def`,
  `phaseMem_zero`, `phaseMem_of_ne_zero`, `argMem_iff_exists_polar_of_ne_zero`,
  `phaseMem_iff_exists_polar`.
- **Uniform discrete phases**: `uniformPhaseSet`, `uniformAngle`, `uniformPhaseSet_def`,
  `uniformAngle_def`, `uniformPhaseSet_eq_range`, `uniformPhaseSet_nonempty`,
  `strictMono_uniformAngle`, `uniformAngle_nonneg`, `uniformAngle_lt_two_pi`,
  `argMem_mul_star_uniformPhaseSet`, `phaseMem_mul_star_uniformPhaseSet`.
- **Circular phase sets & polar helpers**: `gSet`, `gSet_def`, `gSet_zero`, `mem_gSet_of_pos`,
  `gSet_eq_polar`, `gSet_smul_eq`, `convexHull_gSet_subset_closedBall`, `real_mul_exp_re`,
  `real_mul_exp_im`, `rotateLinEquiv`, `rotateLinEquiv_re`, `rotateLinEquiv_norm`,
  `rotateLinEquiv_polar`, `mem_segment_vertical`.
- **Continuous interval hull**: `intervalCosMid`, `intervalCosMid_def`, `intervalSinMid`,
  `intervalSinMid_def`, `intervalCosHalfWidth`, `intervalCosHalfWidth_def`, `gHullIntervalDesc`,
  `gHullIntervalDesc_def`, `mem_gHullIntervalDesc_iff`, `convexHull_gSet_Icc`,
  `gHullIntervalDesc_nondegenerate_witness`.
- **Zero-containment monotonicity & criteria**: `convexHull_gSet_mono_of_lt`,
  `convexHull_gSet_mono`, `biUnion_Icc_convexHull_gSet_eq`, `forall_zero_mem_convexHull_gSet_iff`,
  `intervalCosHalfWidth_nonpos_of_pi_le`, `zero_mem_convexHull_gSet_wide_Icc`.

## Source correspondence

- `CSDR.tex` (`arXiv:2305.09934v1`):
  - Section 1 (lines 151–154) and Section 3.2 (line 603): $\mathcal{A}^M$, periodic
    $\arg(z) \in \mathcal{A}$, and phase-difference closure on $\mathcal{A}^M$.
  - Section 2 (lines 226–238, 256–264): $\mathcal{G}_{ij}(R_{ij})$, Proposition 1, and Figure 1
    (`\label{fig1}`, left panel).
  - Section 4 (lines 652–696): Theorem 8, Remark 1, and Case 2
    zero-in-hull criteria.
-/

public section

namespace Papers.arxiv_2305_09934

open Complex Real Set
open scoped Pointwise

section PhaseMembership

/-- Periodic argument membership: `z.arg + 2 * k * π ∈ A` for some integer `k`. -/
def argMem (z : ℂ) (A : Set ℝ) : Prop :=
  ∃ k : ℤ, z.arg + 2 * (k : ℝ) * Real.pi ∈ A

/-- Definitional characterization of `argMem`. -/
theorem argMem_def (z : ℂ) (A : Set ℝ) :
    argMem z A ↔ ∃ k : ℤ, z.arg + 2 * (k : ℝ) * Real.pi ∈ A :=
  Iff.rfl

/-- Simp and grind characterization of `argMem`. -/
@[simp, grind =]
theorem argMem_iff (z : ℂ) (A : Set ℝ) :
    argMem z A ↔ ∃ k : ℤ, z.arg + 2 * (k : ℝ) * Real.pi ∈ A :=
  Iff.rfl

/-- Guarded polar phase membership allowing `z = 0` or periodic argument membership in `A`. -/
def phaseMem (z : ℂ) (A : Set ℝ) : Prop :=
  z = 0 ∨ argMem z A

/-- Definitional characterization of `phaseMem`. -/
theorem phaseMem_def (z : ℂ) (A : Set ℝ) :
    phaseMem z A ↔ z = 0 ∨ argMem z A := Iff.rfl

/-- Zero satisfies guarded polar phase membership in any angle set `A`. -/
@[simp, grind .]
theorem phaseMem_zero (A : Set ℝ) : phaseMem 0 A := Or.inl rfl

/-- For nonzero `z`, guarded polar phase membership reduces to `argMem z A`. -/
@[simp]
theorem phaseMem_of_ne_zero {z : ℂ} {A : Set ℝ} (hz : z ≠ 0) :
    phaseMem z A ↔ argMem z A :=
  ⟨fun h ↦ h.resolve_left hz, Or.inr⟩

/-- For a nonzero complex number `z`, periodic argument membership in `A` is equivalent to
admitting a polar representation `z = ‖z‖ * exp (θ * I)` with `θ ∈ A`. -/
theorem argMem_iff_exists_polar_of_ne_zero {z : ℂ} {A : Set ℝ} (hz : z ≠ 0) :
    argMem z A ↔ ∃ θ ∈ A, z = (‖z‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨z.arg + 2 * (k : ℝ) * Real.pi, hk, ?_⟩
    have hexp :
        Complex.exp (((z.arg + 2 * (k : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I) =
          Complex.exp ((z.arg : ℂ) * Complex.I) := by
      push_cast
      rw [add_mul, Complex.exp_add]
      have hre :
          (2 : ℂ) * (k : ℂ) * (Real.pi : ℂ) * Complex.I =
            (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by ring
      rw [hre, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hexp, Complex.norm_mul_exp_arg_mul_I]
  · rintro ⟨θ, hθA, hz_eq⟩
    have hnorm : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    have hmul :
        (‖z‖ : ℂ) * Complex.exp ((z.arg : ℂ) * Complex.I) =
          (‖z‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
      rw [Complex.norm_mul_exp_arg_mul_I, ← hz_eq]
    have hexp :
        Complex.exp ((θ : ℂ) * Complex.I) = Complex.exp ((z.arg : ℂ) * Complex.I) :=
      (mul_left_cancel₀ hnorm hmul).symm
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
    have hdiff : ((θ : ℂ) - ((z.arg + 2 * (k : ℝ) * Real.pi : ℝ) : ℂ)) * Complex.I = 0 := by
      push_cast
      linear_combination hk
    have hsub : (θ : ℂ) = ((z.arg + 2 * (k : ℝ) * Real.pi : ℝ) : ℂ) :=
      sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right Complex.I_ne_zero)
    exact ⟨k, (Complex.ofReal_injective hsub) ▸ hθA⟩

/-- For a nonempty angle set `A`, guarded polar phase membership is equivalent to admitting a
polar representation `z = ‖z‖ * exp (θ * I)` with `θ ∈ A`. -/
theorem phaseMem_iff_exists_polar {z : ℂ} {A : Set ℝ} (hA : A.Nonempty) :
    phaseMem z A ↔ ∃ θ ∈ A, z = (‖z‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
  by_cases hz : z = 0
  · subst hz
    obtain ⟨θ, hθ⟩ := hA
    refine ⟨fun _ ↦ ⟨θ, hθ, by simp⟩, fun _ ↦ phaseMem_zero A⟩
  · rw [phaseMem_of_ne_zero hz, argMem_iff_exists_polar_of_ne_zero hz]

end PhaseMembership

section UniformPhases

/-- Uniformly discretized phase-angle set `{0, (1/M) * 2π, ..., ((M-1)/M) * 2π}`. -/
noncomputable def uniformPhaseSet (M : ℕ) : Set ℝ :=
  {θ : ℝ | ∃ k < M, θ = (k : ℝ) / (M : ℝ) * (2 * Real.pi)}

/-- The `t`-th angle in the uniform `M`-point discretization of `[0, 2π)`. -/
noncomputable def uniformAngle (M : ℕ) (t : Fin M) : ℝ :=
  (t.val : ℝ) / (M : ℝ) * (2 * Real.pi)

/-- Definitional characterization of `uniformPhaseSet`. -/
theorem uniformPhaseSet_def (M : ℕ) :
    uniformPhaseSet M = {θ : ℝ | ∃ k < M, θ = (k : ℝ) / (M : ℝ) * (2 * Real.pi)} := by
  rfl

/-- Definitional characterization of `uniformAngle`. -/
theorem uniformAngle_def (M : ℕ) (t : Fin M) :
    uniformAngle M t = (t.val : ℝ) / (M : ℝ) * (2 * Real.pi) := by rfl

/-- The uniform phase set equals the range of `uniformAngle M`. -/
theorem uniformPhaseSet_eq_range (M : ℕ) :
    uniformPhaseSet M = Set.range (uniformAngle M) :=
  Set.ext fun _ ↦ ⟨fun ⟨k, hk, h⟩ ↦ ⟨⟨k, hk⟩, h.symm⟩, fun ⟨t, h⟩ ↦ ⟨t.val, t.isLt, h.symm⟩⟩

/-- For `0 < M`, the uniform phase set is nonempty. -/
theorem uniformPhaseSet_nonempty {M : ℕ} (hM : 0 < M) :
    (uniformPhaseSet M).Nonempty :=
  ⟨0, ⟨0, hM, by simp⟩⟩

/-- The indexing `uniformAngle M : Fin M → ℝ` is strictly monotone. -/
theorem strictMono_uniformAngle (M : ℕ) : StrictMono (uniformAngle M) := by
  intro a b hab
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Fin.pos a)
  have hval : (a.val : ℝ) < (b.val : ℝ) := Nat.cast_lt.mpr hab
  unfold uniformAngle
  gcongr

/-- Each angle `uniformAngle M t` is nonnegative. -/
theorem uniformAngle_nonneg (M : ℕ) (t : Fin M) : 0 ≤ uniformAngle M t := by
  unfold uniformAngle
  positivity

/-- For `0 < M`, each angle `uniformAngle M t` is strictly less than `2 * π`. -/
theorem uniformAngle_lt_two_pi {M : ℕ} (hM : 0 < M) (t : Fin M) :
    uniformAngle M t < 2 * Real.pi := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hdiv : (t.val : ℝ) / (M : ℝ) < 1 := (div_lt_one hM_pos).mpr (Nat.cast_lt.mpr t.isLt)
  unfold uniformAngle
  nlinarith [Real.pi_pos]

/-- For `0 < M`, nonzero complex numbers with periodic arguments in `uniformPhaseSet M` are
closed under Hermitian product `z₁ * star z₂`. -/
theorem argMem_mul_star_uniformPhaseSet {M : ℕ} (hM : 0 < M) {z₁ z₂ : ℂ}
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0)
    (h₁ : argMem z₁ (uniformPhaseSet M)) (h₂ : argMem z₂ (uniformPhaseSet M)) :
    argMem (z₁ * star z₂) (uniformPhaseSet M) := by
  obtain ⟨θ₁, ⟨k₁, hk₁, hθ₁_eq⟩, hz₁_eq⟩ :=
    (argMem_iff_exists_polar_of_ne_zero hz₁).mp h₁
  obtain ⟨θ₂, ⟨k₂, hk₂, hθ₂_eq⟩, hz₂_eq⟩ :=
    (argMem_iff_exists_polar_of_ne_zero hz₂).mp h₂
  have hprod_ne : z₁ * star z₂ ≠ 0 := mul_ne_zero hz₁ (star_ne_zero.mpr hz₂)
  rw [argMem_iff_exists_polar_of_ne_zero hprod_ne]
  have hM_pos : (0 : ℤ) < (M : ℤ) := Int.natCast_pos.mpr hM
  let d : ℤ := (k₁ : ℤ) - (k₂ : ℤ)
  let q : ℤ := d / (M : ℤ)
  let r : ℤ := d % (M : ℤ)
  have hr_nonneg : 0 ≤ r := Int.emod_nonneg d hM_pos.ne'
  have hr_lt : r < (M : ℤ) := Int.emod_lt_of_pos d hM_pos
  let θ : ℝ := (r.toNat : ℝ) / (M : ℝ) * (2 * Real.pi)
  refine ⟨θ, ⟨r.toNat, by omega, rfl⟩, ?_⟩
  have hr_cast : (r.toNat : ℝ) = (d : ℝ) - (q : ℝ) * (M : ℝ) := by
    have hdiv : (M : ℤ) * q + r = d := Int.mul_ediv_add_emod d (M : ℤ)
    have hr_nat : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr_nonneg
    have hcast : ((r.toNat : ℤ) : ℝ) = ((d - (M : ℤ) * q : ℤ) : ℝ) := by
      congr 1
      omega
    push_cast at hcast
    linarith
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have htheta : θ = (θ₁ - θ₂) - (q : ℝ) * (2 * Real.pi) := by
    dsimp [θ]
    rw [hθ₁_eq, hθ₂_eq, hr_cast]
    have hd_cast : (d : ℝ) = (k₁ : ℝ) - (k₂ : ℝ) := by simp [d]
    rw [hd_cast]
    field_simp
  have hexp_eq :
      Complex.exp ((θ : ℂ) * Complex.I) =
        Complex.exp ((θ₁ : ℂ) * Complex.I) * star (Complex.exp ((θ₂ : ℂ) * Complex.I)) := by
    have hstar :
        star (Complex.exp ((θ₂ : ℂ) * Complex.I)) =
          Complex.exp (-((θ₂ : ℂ) * Complex.I)) := by
      change starRingEnd ℂ _ = _
      rw [← Complex.exp_conj]
      simp [Complex.conj_ofReal]
    rw [hstar, ← Complex.exp_add, htheta]
    push_cast
    rw [sub_mul, sub_mul, ← sub_eq_add_neg, Complex.exp_sub]
    have hre :
        (q : ℂ) * (2 * (Real.pi : ℂ)) * Complex.I =
          (q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by ring
    rw [hre, Complex.exp_int_mul_two_pi_mul_I, div_one]
  calc
    z₁ * star z₂
        = ((‖z₁‖ : ℂ) * Complex.exp ((θ₁ : ℂ) * Complex.I)) *
            star ((‖z₂‖ : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I)) := by
          conv_lhs => rw [hz₁_eq, hz₂_eq]
    _ = ((‖z₁‖ : ℂ) * (‖z₂‖ : ℂ)) *
          (Complex.exp ((θ₁ : ℂ) * Complex.I) * star (Complex.exp ((θ₂ : ℂ) * Complex.I))) := by
          rw [star_mul, Complex.star_def, Complex.conj_ofReal]
          ring
    _ = (‖z₁ * star z₂‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
          rw [← hexp_eq, ← Complex.ofReal_mul, ← norm_star z₂, ← norm_mul]

/-- For `0 < M`, guarded polar membership in `uniformPhaseSet M` is closed under Hermitian
product `z₁ * star z₂`. -/
theorem phaseMem_mul_star_uniformPhaseSet {M : ℕ} (hM : 0 < M) {z₁ z₂ : ℂ}
    (h₁ : phaseMem z₁ (uniformPhaseSet M)) (h₂ : phaseMem z₂ (uniformPhaseSet M)) :
    phaseMem (z₁ * star z₂) (uniformPhaseSet M) := by
  by_cases hz₁ : z₁ = 0
  · simp [hz₁]
  by_cases hz₂ : z₂ = 0
  · simp [hz₂]
  rw [phaseMem_of_ne_zero hz₁] at h₁
  rw [phaseMem_of_ne_zero hz₂] at h₂
  exact Or.inr (argMem_mul_star_uniformPhaseSet hM hz₁ hz₂ h₁ h₂)

end UniformPhases

section GSet

/-- The circular phase-constrained set `G(A, r) = {z | ‖z‖ = r ∧ argMem z A}` for `r ≠ 0`, and
`{0}` for `r = 0`. -/
noncomputable def gSet (A : Set ℝ) (r : ℝ) : Set ℂ :=
  if r = 0 then {0} else {z : ℂ | ‖z‖ = r ∧ argMem z A}

/-- Definitional characterization of `gSet`. -/
theorem gSet_def (A : Set ℝ) (r : ℝ) :
    gSet A r = if r = 0 then {0} else {z : ℂ | ‖z‖ = r ∧ argMem z A} := by rfl

/-- At radius `0`, `gSet A 0` reduces to `{0}`. -/
@[simp, grind =]
theorem gSet_zero (A : Set ℝ) : gSet A 0 = {0} := by
  simp [gSet]

/-- Membership characterization of `gSet A r` for positive `r`. -/
theorem mem_gSet_of_pos {A : Set ℝ} {r : ℝ} (hr : 0 < r) {z : ℂ} :
    z ∈ gSet A r ↔ ‖z‖ = r ∧ argMem z A := by
  simp [gSet, hr.ne']

/-- For nonempty `A` and `0 ≤ r`, `gSet A r` equals the polar image `{r * exp(θ * I) | θ ∈ A}`. -/
theorem gSet_eq_polar {A : Set ℝ} (hA : A.Nonempty) {r : ℝ} (hr : 0 ≤ r) :
    gSet A r = {z : ℂ | ∃ θ ∈ A, z = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)} := by
  rcases hr.eq_or_lt with rfl | hrpos
  · ext z
    simp only [gSet_zero, mem_singleton_iff, mem_ofPred_eq, Complex.ofReal_zero, zero_mul]
    constructor
    · rintro rfl
      obtain ⟨θ, hθ⟩ := hA
      exact ⟨θ, hθ, rfl⟩
    · rintro ⟨_, _, rfl⟩
      rfl
  · ext z
    rw [mem_gSet_of_pos hrpos]
    constructor
    · rintro ⟨hnorm, harg⟩
      have hz : z ≠ 0 := norm_pos_iff.mp (hnorm ▸ hrpos)
      obtain ⟨θ, hθ, hz_eq⟩ := (argMem_iff_exists_polar_of_ne_zero hz).mp harg
      exact ⟨θ, hθ, by simpa [hnorm] using hz_eq⟩
    · rintro ⟨θ, hθ, rfl⟩
      have hnorm : ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = r := by
        rw [norm_mul, Complex.norm_of_nonneg hr, Complex.norm_exp_ofReal_mul_I, mul_one]
      have hz : (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 :=
        norm_pos_iff.mp (hnorm.symm ▸ hrpos)
      have harg : argMem ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) A :=
        (argMem_iff_exists_polar_of_ne_zero hz).mpr ⟨θ, hθ, by rw [hnorm]⟩
      exact ⟨hnorm, harg⟩

/-- Radial scaling equivariance `(s / r) • gSet A r = gSet A s` for positive radii `r, s`. -/
theorem gSet_smul_eq {A : Set ℝ} {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    (s / r) • gSet A r = gSet A s := by
  have scale_mem : ∀ {a b : ℝ}, 0 < a → 0 < b → ∀ {z : ℂ},
      z ∈ gSet A a → (b / a) • z ∈ gSet A b := by
    intro a b ha hb z hz
    rw [mem_gSet_of_pos ha] at hz
    rw [mem_gSet_of_pos hb]
    have hnorm : ‖(b / a) • z‖ = b := by
      rw [norm_smul, Real.norm_of_nonneg (div_pos hb ha).le, hz.1]
      field_simp [ha.ne']
    obtain ⟨θ, hθ, hz_eq⟩ :=
      (argMem_iff_exists_polar_of_ne_zero (norm_pos_iff.mp (hz.1.symm ▸ ha))).mp hz.2
    have hne : (b / a) • z ≠ 0 := norm_pos_iff.mp (hnorm.symm ▸ hb)
    have harg : argMem ((b / a) • z) A := by
      rw [argMem_iff_exists_polar_of_ne_zero hne]
      refine ⟨θ, hθ, ?_⟩
      rw [hnorm, Complex.real_smul, hz_eq, hz.1]
      have hfac : ((b / a : ℝ) : ℂ) * (a : ℂ) = (b : ℂ) := by
        push_cast
        field_simp [ha.ne']
      rw [← mul_assoc, hfac]
    exact ⟨hnorm, harg⟩
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact scale_mem hr hs hw
  · intro hz
    refine ⟨(r / s) • z, scale_mem hs hr hz, ?_⟩
    dsimp only
    rw [smul_smul]
    have hmul : (s / r) * (r / s) = 1 := by field_simp [hr.ne', hs.ne']
    rw [hmul, one_smul]

/-- For `0 ≤ r`, the real convex hull of `gSet A r` lies inside the closed disk of radius `r`. -/
theorem convexHull_gSet_subset_closedBall {A : Set ℝ} {r : ℝ} (hr : 0 ≤ r) :
    convexHull ℝ (gSet A r) ⊆ Metric.closedBall 0 r := by
  refine convexHull_min ?_ (convex_closedBall (0 : ℂ) r)
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right]
  rcases hr.eq_or_lt with rfl | hrpos
  · rw [gSet_zero, mem_singleton_iff] at hz
    simp [hz]
  · rw [mem_gSet_of_pos hrpos] at hz
    exact hz.1.le

/-- Real part of the polar product `(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)`. -/
theorem real_mul_exp_re (r θ : ℝ) :
    ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).re = r * Real.cos θ := by
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
    zero_mul, sub_zero]

/-- Imaginary part of the polar product `(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)`. -/
theorem real_mul_exp_im (r θ : ℝ) :
    ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).im = r * Real.sin θ := by
  rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_im,
    zero_mul, add_zero]

/-- Planar rotation by angle `α` as an `ℝ`-linear equivalence on `ℂ`. -/
noncomputable def rotateLinEquiv (α : ℝ) : ℂ ≃ₗ[ℝ] ℂ where
  toFun z := Complex.exp ((α : ℂ) * Complex.I) * z
  invFun z := Complex.exp ((-α : ℂ) * Complex.I) * z
  map_add' x y := mul_add _ _ _
  map_smul' c z := by
    simp only [RingHom.id_apply, Complex.real_smul]
    ring
  left_inv z := by
    dsimp only
    rw [← mul_assoc, ← Complex.exp_add]
    have h0 : ((-α : ℂ) * Complex.I + (α : ℂ) * Complex.I) = 0 := by ring
    rw [h0, Complex.exp_zero, one_mul]
  right_inv z := by
    dsimp only
    rw [← mul_assoc, ← Complex.exp_add]
    have h0 : ((α : ℂ) * Complex.I + (-α : ℂ) * Complex.I) = 0 := by ring
    rw [h0, Complex.exp_zero, one_mul]

/-- Real part of `rotateLinEquiv (-μ) z`. -/
theorem rotateLinEquiv_re (μ : ℝ) (z : ℂ) :
    (rotateLinEquiv (-μ) z).re = Real.cos μ * z.re + Real.sin μ * z.im := by
  change (Complex.exp (((-μ : ℝ) : ℂ) * Complex.I) * z).re = _
  rw [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    Real.cos_neg, Real.sin_neg]
  ring

/-- Norm preservation under `rotateLinEquiv α`. -/
theorem rotateLinEquiv_norm (α : ℝ) (z : ℂ) :
    ‖rotateLinEquiv α z‖ = ‖z‖ := by
  change ‖Complex.exp ((α : ℂ) * Complex.I) * z‖ = ‖z‖
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I α, one_mul]

/-- Action of `rotateLinEquiv α` on `(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)`. -/
theorem rotateLinEquiv_polar (α r θ : ℝ) :
    rotateLinEquiv α ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
      (r : ℂ) * Complex.exp (((θ + α : ℝ) : ℂ) * Complex.I) := by
  change Complex.exp ((α : ℂ) * Complex.I) * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = _
  rw [← mul_assoc, mul_comm (Complex.exp ((α : ℂ) * Complex.I)) (r : ℂ), mul_assoc,
    ← Complex.exp_add]
  push_cast
  ring_nf

/-- Membership of a vertical chord point `w` in the segment connecting `x - h * I` and
`x + h * I`. -/
theorem mem_segment_vertical {x h : ℝ} (hh : 0 ≤ h) {w : ℂ}
    (hw_re : w.re = x) (hw_im : |w.im| ≤ h) :
    w ∈ segment ℝ ((x : ℂ) - (h : ℂ) * Complex.I) ((x : ℂ) + (h : ℂ) * Complex.I) := by
  rcases hh.eq_or_lt with rfl | hhpos
  · have him0 : w.im = 0 := abs_nonpos_iff.mp hw_im
    have hw_eq : w = (x : ℂ) - ((0 : ℝ) : ℂ) * Complex.I :=
      Complex.ext (by simp [hw_re]) (by simp [him0])
    rw [hw_eq]
    exact left_mem_segment ℝ _ _
  · let a : ℝ := (h + w.im) / (2 * h)
    let b : ℝ := (h - w.im) / (2 * h)
    have him := abs_le.mp hw_im
    have ha0 : 0 ≤ a := div_nonneg (by linarith) (by linarith)
    have hb0 : 0 ≤ b := div_nonneg (by linarith) (by linarith)
    have hab : a + b = 1 := by
      simp only [a, b]
      field_simp [hhpos.ne']
      ring
    refine ⟨b, a, hb0, ha0, by linarith, ?_⟩
    apply Complex.ext
    · simp only [Complex.real_smul, Complex.add_re, Complex.mul_re, Complex.sub_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, sub_zero, add_zero, mul_one, hw_re]
      dsimp [a, b]
      field_simp [hhpos.ne']
      ring
    · simp only [Complex.real_smul, Complex.add_im, Complex.mul_im, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, add_zero, mul_one]
      have hdiff : (a - b) * h = w.im := by
        simp only [a, b]
        field_simp [hhpos.ne']
        ring
      linarith

end GSet

section ContinuousInterval

/-- Cosine of the midpoint angle `(θ₁ + θ₂) / 2`. -/
noncomputable def intervalCosMid (θ₁ θ₂ : ℝ) : ℝ :=
  Real.cos ((θ₁ + θ₂) / 2)

/-- Definitional characterization of `intervalCosMid`. -/
theorem intervalCosMid_def (θ₁ θ₂ : ℝ) :
    intervalCosMid θ₁ θ₂ = Real.cos ((θ₁ + θ₂) / 2) := by rfl

/-- Sine of the midpoint angle `(θ₁ + θ₂) / 2`. -/
noncomputable def intervalSinMid (θ₁ θ₂ : ℝ) : ℝ :=
  Real.sin ((θ₁ + θ₂) / 2)

/-- Definitional characterization of `intervalSinMid`. -/
theorem intervalSinMid_def (θ₁ θ₂ : ℝ) :
    intervalSinMid θ₁ θ₂ = Real.sin ((θ₁ + θ₂) / 2) := by rfl

/-- Cosine of the half-width `(θ₂ - θ₁) / 2`. -/
noncomputable def intervalCosHalfWidth (θ₁ θ₂ : ℝ) : ℝ :=
  Real.cos ((θ₂ - θ₁) / 2)

/-- Definitional characterization of `intervalCosHalfWidth`. -/
theorem intervalCosHalfWidth_def (θ₁ θ₂ : ℝ) :
    intervalCosHalfWidth θ₁ θ₂ = Real.cos ((θ₂ - θ₁) / 2) := by rfl

/-- Linear-plus-norm description of the convex hull of `gSet (Set.Icc θ₁ θ₂) r`. -/
noncomputable def gHullIntervalDesc (θ₁ θ₂ r : ℝ) : Set ℂ :=
  {z : ℂ |
    intervalCosHalfWidth θ₁ θ₂ * r ≤
      intervalCosMid θ₁ θ₂ * z.re + intervalSinMid θ₁ θ₂ * z.im ∧ ‖z‖ ≤ r}

/-- Definitional characterization of `gHullIntervalDesc`. -/
theorem gHullIntervalDesc_def (θ₁ θ₂ r : ℝ) :
    gHullIntervalDesc θ₁ θ₂ r =
      {z : ℂ |
        intervalCosHalfWidth θ₁ θ₂ * r ≤
          intervalCosMid θ₁ θ₂ * z.re + intervalSinMid θ₁ θ₂ * z.im ∧ ‖z‖ ≤ r} := by
  rfl

/-- Simp and grind membership characterization of `gHullIntervalDesc`. -/
@[simp, grind =]
theorem mem_gHullIntervalDesc_iff (θ₁ θ₂ r : ℝ) (z : ℂ) :
    z ∈ gHullIntervalDesc θ₁ θ₂ r ↔
      intervalCosHalfWidth θ₁ θ₂ * r ≤
        intervalCosMid θ₁ θ₂ * z.re + intervalSinMid θ₁ θ₂ * z.im ∧ ‖z‖ ≤ r :=
  Iff.rfl

private theorem convexHull_gSet_symmetric_Icc {δ r : ℝ}
    (hδ0 : 0 ≤ δ) (hδπ : δ < Real.pi) (hr : 0 ≤ r) :
    convexHull ℝ (gSet (Set.Icc (-δ) δ) r) =
      {w : ℂ | Real.cos δ * r ≤ w.re ∧ ‖w‖ ≤ r} := by
  have hne : (Set.Icc (-δ) δ).Nonempty := ⟨0, by linarith, hδ0⟩
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ ?_
    · rw [gSet_eq_polar hne hr]
      rintro w ⟨θ, hθ, rfl⟩
      have hnorm : ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = r := by
        rw [norm_mul, Complex.norm_of_nonneg hr, Complex.norm_exp_ofReal_mul_I, mul_one]
      refine ⟨?_, hnorm.le⟩
      rw [real_mul_exp_re]
      have hcos : Real.cos δ ≤ Real.cos θ := by
        rw [← Real.cos_abs θ]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) hδπ.le (abs_le.mpr hθ)
      nlinarith
    · have hhalf : Convex ℝ {w : ℂ | Real.cos δ * r ≤ w.re} :=
        convex_halfSpace_ge Complex.reLm.isLinear (Real.cos δ * r)
      have hball : Convex ℝ {w : ℂ | ‖w‖ ≤ r} := by
        simpa [Metric.closedBall, dist_zero_right] using convex_closedBall (0 : ℂ) r
      exact hhalf.inter hball
  · intro w ⟨hre, hnorm⟩
    rcases hr.eq_or_lt with rfl | hrpos
    · have hw0 : w = 0 := norm_le_zero_iff.mp hnorm
      subst hw0
      exact subset_convexHull ℝ _ (by simp [gSet_zero])
    · let u : ℝ := w.re / r
      have hu_ge : -1 ≤ u :=
        (le_div_iff₀ hrpos).mpr (by linarith [(abs_le.mp (Complex.abs_re_le_norm w)).1])
      have hu_le : u ≤ 1 :=
        (div_le_iff₀ hrpos).mpr (by linarith [(abs_le.mp (Complex.abs_re_le_norm w)).2])
      let α : ℝ := Real.arccos u
      have hαδ : α ≤ δ := by
        calc
          α = Real.arccos u := rfl
          _ ≤ Real.arccos (Real.cos δ) := Real.arccos_le_arccos ((le_div_iff₀ hrpos).mpr hre)
          _ = δ := Real.arccos_cos hδ0 hδπ.le
      let h : ℝ := √(r ^ 2 - w.re ^ 2)
      have h_nonneg : 0 ≤ h := Real.sqrt_nonneg _
      have h_sq_nonneg : 0 ≤ r ^ 2 - w.re ^ 2 := by
        nlinarith [Complex.abs_re_le_norm w, abs_le.mp (Complex.abs_re_le_norm w)]
      have hw_sq : w.re ^ 2 + w.im ^ 2 ≤ r ^ 2 := by
        have hw_norm_sq : ‖w‖ ^ 2 ≤ r ^ 2 := by nlinarith [norm_nonneg w]
        have hsq := Complex.sq_norm w
        rw [Complex.normSq_apply, ← sq, ← sq] at hsq
        linarith
      have h_abs_im : |w.im| ≤ h := by
        rw [← Real.sqrt_sq h_nonneg, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by rw [Real.sq_sqrt h_sq_nonneg]; linarith)
      have hsin_α : r * Real.sin α = h := by
        rw [Real.sin_arccos]
        have hu_sq : 1 - u ^ 2 = (r ^ 2 - w.re ^ 2) / r ^ 2 := by
          simp only [u]
          field_simp
        rw [hu_sq, Real.sqrt_div h_sq_nonneg, Real.sqrt_sq hrpos.le]
        change r * (h / r) = h
        field_simp
      have hcos_α : r * Real.cos α = w.re := by
        rw [Real.cos_arccos hu_ge hu_le]
        simp only [u]
        field_simp
      let z₁ : ℂ := (r : ℂ) * Complex.exp ((α : ℂ) * Complex.I)
      let z₂ : ℂ := (r : ℂ) * Complex.exp ((-α : ℂ) * Complex.I)
      have hz₁_mem : z₁ ∈ convexHull ℝ (gSet (Set.Icc (-δ) δ) r) := by
        apply subset_convexHull ℝ
        rw [gSet_eq_polar hne hr]
        exact ⟨α, ⟨by linarith [Real.arccos_nonneg u], hαδ⟩, rfl⟩
      have hz₂_mem : z₂ ∈ convexHull ℝ (gSet (Set.Icc (-δ) δ) r) := by
        apply subset_convexHull ℝ
        rw [gSet_eq_polar hne hr]
        exact ⟨-α, ⟨by linarith, by linarith [Real.arccos_nonneg u]⟩, by simp [z₂]⟩
      have hz₁_eq : z₁ = (w.re : ℂ) + (h : ℂ) * Complex.I := by
        apply Complex.ext
        · rw [real_mul_exp_re, hcos_α]; simp
        · rw [real_mul_exp_im, hsin_α]; simp
      have hz₂_eq : z₂ = (w.re : ℂ) - (h : ℂ) * Complex.I := by
        apply Complex.ext
        · have h1 := real_mul_exp_re r (-α); rw [Real.cos_neg, hcos_α] at h1; simpa [z₂] using h1
        · have h1 := real_mul_exp_im r (-α)
          rw [Real.sin_neg, mul_neg, hsin_α] at h1; simpa [z₂] using h1
      have hseg := mem_segment_vertical h_nonneg rfl h_abs_im
      rw [← hz₁_eq, ← hz₂_eq] at hseg
      exact (convex_convexHull ℝ _).segment_subset hz₂_mem hz₁_mem hseg

/-- Exact characterization of the real convex hull of `gSet (Set.Icc θ₁ θ₂) r` for any phase
interval `[θ₁, θ₂]` of length `< 2 * π` and radius `0 ≤ r`. -/
theorem convexHull_gSet_Icc {θ₁ θ₂ r : ℝ} (hθ : θ₁ ≤ θ₂) (hw : θ₂ - θ₁ < 2 * Real.pi)
    (hr : 0 ≤ r) :
    convexHull ℝ (gSet (Set.Icc θ₁ θ₂) r) = gHullIntervalDesc θ₁ θ₂ r := by
  let μ : ℝ := (θ₁ + θ₂) / 2
  let δ : ℝ := (θ₂ - θ₁) / 2
  have hδ0 : 0 ≤ δ := by dsimp [δ]; linarith
  have hδπ : δ < Real.pi := by dsimp [δ]; linarith
  let R : ℂ ≃ₗ[ℝ] ℂ := rotateLinEquiv (-μ)
  have himage_g : R '' gSet (Set.Icc θ₁ θ₂) r = gSet (Set.Icc (-δ) δ) r := by
    have hne1 : (Set.Icc θ₁ θ₂).Nonempty := ⟨θ₁, le_rfl, hθ⟩
    have hne2 : (Set.Icc (-δ) δ).Nonempty := ⟨0, by linarith, hδ0⟩
    rw [gSet_eq_polar hne1 hr, gSet_eq_polar hne2 hr]
    ext w
    constructor
    · rintro ⟨z, ⟨θ, hθmem, rfl⟩, rfl⟩
      refine ⟨θ - μ, ⟨by dsimp [μ, δ]; linarith [hθmem.1],
          by dsimp [μ, δ]; linarith [hθmem.2]⟩, ?_⟩
      simpa [R, sub_eq_add_neg] using rotateLinEquiv_polar (-μ) r θ
    · rintro ⟨α, hαmem, rfl⟩
      have hα1 : -δ ≤ α := hαmem.1
      have hα2 : α ≤ δ := hαmem.2
      dsimp [δ] at hα1 hα2
      refine ⟨(r : ℂ) * Complex.exp (((μ + α : ℝ) : ℂ) * Complex.I),
        ⟨μ + α, ⟨by dsimp [μ]; linarith, by dsimp [μ]; linarith⟩, rfl⟩, ?_⟩
      simpa [R] using rotateLinEquiv_polar (-μ) r (μ + α)
  have himage_desc :
      R '' gHullIntervalDesc θ₁ θ₂ r = {w : ℂ | Real.cos δ * r ≤ w.re ∧ ‖w‖ ≤ r} := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨by rw [rotateLinEquiv_re]; exact hz.1, by rw [rotateLinEquiv_norm]; exact hz.2⟩
    · intro hw_mem
      refine ⟨R.symm w, ?_, R.apply_symm_apply w⟩
      have hre :
          intervalCosMid θ₁ θ₂ * (R.symm w).re + intervalSinMid θ₁ θ₂ * (R.symm w).im = w.re := by
        have hrw := rotateLinEquiv_re μ (R.symm w)
        change (R (R.symm w)).re = _ at hrw
        rw [R.apply_symm_apply] at hrw
        exact hrw.symm
      have hnorm : ‖R.symm w‖ = ‖w‖ := by
        simpa using (rotateLinEquiv_norm (-μ) (R.symm w)).symm.trans
          (congrArg norm (R.apply_symm_apply w))
      exact ⟨hre ▸ hw_mem.1, hnorm ▸ hw_mem.2⟩
  have heq_img :
      R '' convexHull ℝ (gSet (Set.Icc θ₁ θ₂) r) = R '' gHullIntervalDesc θ₁ θ₂ r := by
    have himg := LinearMap.image_convexHull R.toLinearMap (gSet (Set.Icc θ₁ θ₂) r)
    simp only [LinearEquiv.coe_coe] at himg
    rw [himg, himage_g, himage_desc]
    exact convexHull_gSet_symmetric_Icc hδ0 hδπ hr
  ext z
  rw [← R.injective.mem_set_image, heq_img, R.injective.mem_set_image]

/-- Non-degenerate joint-hypothesis witness on `[0, π / 2]` at `r = 1` illustrating Figure 1
(`\label{fig1}`, left panel): `1` and `Complex.I` belong to `gSet (Set.Icc 0 (Real.pi / 2)) 1`,
their midpoint `1 / 2 + (1 / 2) * Complex.I` lies in
`convexHull ℝ (gSet (Set.Icc 0 (Real.pi / 2)) 1)`, and `0` does not lie in
`convexHull ℝ (gSet (Set.Icc 0 (Real.pi / 2)) 1)`. -/
theorem gHullIntervalDesc_nondegenerate_witness :
    (1 : ℂ) ∈ gSet (Set.Icc (0 : ℝ) (Real.pi / 2)) 1 ∧
      Complex.I ∈ gSet (Set.Icc (0 : ℝ) (Real.pi / 2)) 1 ∧
      (1 / 2 : ℂ) + (1 / 2 : ℂ) * Complex.I ∈
        convexHull ℝ (gSet (Set.Icc (0 : ℝ) (Real.pi / 2)) 1) ∧
      (0 : ℂ) ∉ convexHull ℝ (gSet (Set.Icc (0 : ℝ) (Real.pi / 2)) 1) := by
  have hpi2 : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  have hne : (Set.Icc (0 : ℝ) (Real.pi / 2)).Nonempty := ⟨0, le_rfl, hpi2⟩
  have h1 : (1 : ℂ) ∈ gSet (Set.Icc (0 : ℝ) (Real.pi / 2)) 1 := by
    rw [gSet_eq_polar hne zero_le_one]
    exact ⟨0, ⟨le_rfl, hpi2⟩, by simp⟩
  have hI : Complex.I ∈ gSet (Set.Icc (0 : ℝ) (Real.pi / 2)) 1 := by
    rw [gSet_eq_polar hne zero_le_one]
    refine ⟨Real.pi / 2, ⟨hpi2, le_rfl⟩, ?_⟩
    apply Complex.ext
    · rw [real_mul_exp_re, Real.cos_pi_div_two, mul_zero, Complex.I_re]
    · rw [real_mul_exp_im, Real.sin_pi_div_two, mul_one, Complex.I_im]
  have hmid :
      (1 / 2 : ℂ) + (1 / 2 : ℂ) * Complex.I ∈
        convexHull ℝ (gSet (Set.Icc (0 : ℝ) (Real.pi / 2)) 1) := by
    have hseg :=
      (convex_convexHull ℝ (gSet (Set.Icc (0 : ℝ) (Real.pi / 2)) 1)).segment_subset
        (subset_convexHull ℝ _ h1) (subset_convexHull ℝ _ hI)
        ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
    simpa [Complex.real_smul] using hseg
  have h0 : (0 : ℂ) ∉ convexHull ℝ (gSet (Set.Icc (0 : ℝ) (Real.pi / 2)) 1) := by
    rw [convexHull_gSet_Icc hpi2 (by linarith [Real.pi_pos]) zero_le_one,
      mem_gHullIntervalDesc_iff]
    rintro ⟨hle, _⟩
    simp only [Complex.zero_re, Complex.zero_im, mul_zero, add_zero, mul_one] at hle
    have hcos : 0 < intervalCosHalfWidth 0 (Real.pi / 2) := by
      rw [intervalCosHalfWidth_def]
      have harg : (Real.pi / 2 - 0) / 2 = Real.pi / 4 := by ring
      rw [harg]
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    linarith
  exact ⟨h1, hI, hmid, h0⟩

end ContinuousInterval

section ZeroInHull

/-- Under zero containment `0 ∈ convexHull ℝ (gSet A r)` for all `r ≥ 0`, the convex hulls are
monotone under strict increase `r < r'`. -/
theorem convexHull_gSet_mono_of_lt {A : Set ℝ}
    (h0 : ∀ r : ℝ, 0 ≤ r → (0 : ℂ) ∈ convexHull ℝ (gSet A r))
    {r r' : ℝ} (hr : 0 ≤ r) (hrr' : r < r') :
    convexHull ℝ (gSet A r) ⊆ convexHull ℝ (gSet A r') := by
  have hr' : 0 ≤ r' := hr.trans hrr'.le
  rcases hr.eq_or_lt with rfl | hrpos
  · rw [gSet_zero, convexHull_singleton, Set.singleton_subset_iff]
    exact h0 r' hr'
  · refine convexHull_min ?_ (convex_convexHull ℝ _)
    intro z hz
    have hr'_pos : 0 < r' := hrpos.trans hrr'
    have hw_hull : (r' / r) • z ∈ convexHull ℝ (gSet A r') := by
      apply subset_convexHull ℝ
      rw [← gSet_smul_eq hrpos hr'_pos]
      exact Set.smul_mem_smul_set hz
    let a : ℝ := r / r'
    let b : ℝ := 1 - r / r'
    have ha0 : 0 ≤ a := div_nonneg hrpos.le hr'_pos.le
    have hb0 : 0 ≤ b := sub_nonneg.mpr ((div_le_one hr'_pos).mpr hrr'.le)
    have hz_seg : z = a • ((r' / r) • z) + b • (0 : ℂ) := by
      rw [smul_zero, add_zero, smul_smul]
      have hmul : a * (r' / r) = 1 := by
        dsimp [a]
        field_simp [hrpos.ne', hr'_pos.ne']
      rw [hmul, one_smul]
    rw [hz_seg]
    exact (convex_convexHull ℝ _).segment_subset hw_hull (h0 r' hr')
      ⟨a, b, ha0, hb0, add_sub_cancel _ _, rfl⟩

/-- Under zero containment `0 ∈ convexHull ℝ (gSet A r)` for all `r ≥ 0`, the convex hulls are
monotone in `r`. -/
theorem convexHull_gSet_mono {A : Set ℝ}
    (h0 : ∀ r : ℝ, 0 ≤ r → (0 : ℂ) ∈ convexHull ℝ (gSet A r))
    {r r' : ℝ} (hr : 0 ≤ r) (hrr' : r ≤ r') :
    convexHull ℝ (gSet A r) ⊆ convexHull ℝ (gSet A r') := by
  rcases hrr'.eq_or_lt with rfl | hlt
  · exact Set.Subset.rfl
  · exact convexHull_gSet_mono_of_lt h0 hr hlt

/-- Under zero containment, the union of `convexHull ℝ (gSet A r)` over `[r₁, r₂]` collapses to
the top slice `convexHull ℝ (gSet A r₂)`. -/
theorem biUnion_Icc_convexHull_gSet_eq {A : Set ℝ}
    (h0 : ∀ r : ℝ, 0 ≤ r → (0 : ℂ) ∈ convexHull ℝ (gSet A r))
    {r₁ r₂ : ℝ} (hlow : 0 ≤ r₁) (hle : r₁ ≤ r₂) :
    (⋃ r ∈ Set.Icc r₁ r₂, convexHull ℝ (gSet A r)) = convexHull ℝ (gSet A r₂) := by
  apply Set.Subset.antisymm
  · refine Set.iUnion₂_subset fun r hr ↦ ?_
    exact convexHull_gSet_mono h0 (hlow.trans hr.1) hr.2
  · exact Set.subset_biUnion_of_mem (u := fun r ↦ convexHull ℝ (gSet A r)) ⟨hle, le_rfl⟩

/-- Zero containment in `convexHull ℝ (gSet A r)` holds for all `0 ≤ r` if and only if it holds
at some positive radius `0 < r₀`. -/
theorem forall_zero_mem_convexHull_gSet_iff {A : Set ℝ} :
    (∀ r : ℝ, 0 ≤ r → (0 : ℂ) ∈ convexHull ℝ (gSet A r)) ↔
      ∃ r₀ : ℝ, 0 < r₀ ∧ (0 : ℂ) ∈ convexHull ℝ (gSet A r₀) := by
  constructor
  · intro h
    exact ⟨1, zero_lt_one, h 1 zero_le_one⟩
  · rintro ⟨r₀, hr₀_pos, hr₀_mem⟩ r hr
    rcases hr.eq_or_lt with rfl | hrpos
    · rw [gSet_zero, convexHull_singleton]
      rfl
    · have hzero : (0 : ℂ) ∈ (r / r₀) • convexHull ℝ (gSet A r₀) :=
        ⟨0, hr₀_mem, smul_zero _⟩
      rwa [← convexHull_smul, gSet_smul_eq hr₀_pos hrpos] at hzero

/-- If `π ≤ θ₂ - θ₁ < 2 * π`, then `intervalCosHalfWidth θ₁ θ₂ ≤ 0`. -/
theorem intervalCosHalfWidth_nonpos_of_pi_le {θ₁ θ₂ : ℝ}
    (hpi : Real.pi ≤ θ₂ - θ₁) (hw : θ₂ - θ₁ < 2 * Real.pi) :
    intervalCosHalfWidth θ₁ θ₂ ≤ 0 := by
  unfold intervalCosHalfWidth
  exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [Real.pi_pos])

/-- For an interval `[θ₁, θ₂]` satisfying `π ≤ θ₂ - θ₁ < 2 * π` and any `0 ≤ r`, zero lies in
the convex hull of `gSet (Set.Icc θ₁ θ₂) r`. -/
theorem zero_mem_convexHull_gSet_wide_Icc {θ₁ θ₂ : ℝ}
    (hpi : Real.pi ≤ θ₂ - θ₁) (hw : θ₂ - θ₁ < 2 * Real.pi) {r : ℝ} (hr : 0 ≤ r) :
    (0 : ℂ) ∈ convexHull ℝ (gSet (Set.Icc θ₁ θ₂) r) := by
  have hθ : θ₁ ≤ θ₂ := by linarith [Real.pi_pos]
  rw [convexHull_gSet_Icc hθ hw hr]
  refine ⟨?_, by simpa using hr⟩
  simp only [Complex.zero_re, Complex.zero_im, mul_zero, add_zero]
  exact mul_nonpos_of_nonpos_of_nonneg (intervalCosHalfWidth_nonpos_of_pi_le hpi hw) hr

end ZeroInHull

end Papers.arxiv_2305_09934
