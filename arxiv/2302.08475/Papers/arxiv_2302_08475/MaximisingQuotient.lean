module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Frei, Azin Shahiri, "The tilted
   CHSH games: an operator algebraic classification", arXiv:2302.08475 (v1),
   https://arxiv.org/abs/2302.08475. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import TauCeti.Analysis.CStarAlgebra.Quotient
public import TauCeti.Analysis.CStarAlgebra.State.Space
public import TauCeti.Analysis.StarAlgebra.GNS.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.PositiveLinearFunctional
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Topology.PartitionOfUnity

/-!
# Maximising Quotient for Optimal States on `C₀(X, A)`

This module formalizes Proposition `THEOREM:MAXIMISING-QUOTIENT` (`Quantum-state.tex`, lines 52–77)
and the corresponding introductory proposition (`Introduction.tex`, lines 153–178) of Frei and
Shahiri (`arXiv:2302.08475v1`) under standard Lean axioms.

## Main results

* `norm_state_apply_sq_le`, `state_apply_mul_eq_zero_of_apply_star_mul_self_eq_zero`, and
  `state_apply_star_mul_self_eq_norm_sq`: Cauchy–Schwarz inequalities and null-space consequences
  for states on possibly non-unital C⋆-algebras.
* `maximisingSet`, `isClosed_maximisingSet`, `isCompact_maximisingSet_of_ne_zero`, and
  `nonempty_maximisingSet_of_ne_zero`: topological properties of the norm-maximising locus
  `{x : X | ‖b x‖ = ‖b‖}` for `b : C₀(X, A)` on a locally compact Hausdorff space `X`.
* `vanishingIdeal` and `isClosed_vanishingIdeal`: the closed two-sided ideal of functions in
  `C₀(X, A)` vanishing on a subset `S ⊆ X`.
* `restrictToMaximisingSet_surjective` and `maximisingQuotientStarAlgEquiv`: surjectivity of
  restriction `C₀(X, A) →⋆ₙₐ[ℂ] C(maximisingSet b, A)` and the induced `⋆`-algebra isomorphism
  `C₀(X, A) ⧸ vanishingIdeal (maximisingSet b) ≃⋆ₐ[ℂ] C(maximisingSet b, A)` witnessing exactness
  of the short exact sequence `0 → C₀(rest, A) → C₀(X, A) → C(best, A) → 0`.
* `state_vanishes_on_nonMaximising_of_norm_eq`, `state_factors_through_maximisingQuotient`,
  `state_factors_through_maximisingRestriction`, and
  `state_factors_through_maximisingQuotient_compact`: any state `φ` on `C₀(X, A)` (or `C(X, A)`
  when `X` is compact) attaining `‖φ b‖ = ‖b‖` vanishes on `vanishingIdeal (maximisingSet b)` and
  factors uniquely through a state on the quotient C⋆-algebra
  `C₀(X, A) ⧸ vanishingIdeal (maximisingSet b)` and uniquely through a state on the restriction
  algebra `C(maximisingSet b, A)`.
-/

public section

namespace Papers.arxiv_2302_08475

open Filter Set Topology
open scoped CStarAlgebra ComplexOrder ZeroAtInfty

section CauchySchwarz

variable {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- Bundle a state `φ ∈ TauCeti.stateSpace B` as a `TauCeti.StarPositiveFunctional B`. -/
private noncomputable def stateToStarPositiveFunctional {φ : WeakDual ℂ B}
    (hφ : φ ∈ TauCeti.stateSpace B) : TauCeti.StarPositiveFunctional B :=
  TauCeti.StarPositiveFunctional.ofPositiveLinearMap
    (.mk₀ (WeakDual.toStrongDual φ : B →ₗ[ℂ] ℂ) fun _ => TauCeti.map_nonneg_of_mem_stateSpace hφ)

/-- Bundle a state `φ ∈ TauCeti.stateSpace B` as a `PositiveContinuousLinearMap`. -/
private noncomputable def stateToPositiveCLM {φ : WeakDual ℂ B}
    (hφ : φ ∈ TauCeti.stateSpace B) : B →P[ℂ] ℂ where
  toContinuousLinearMap := WeakDual.toStrongDual φ
  monotone' := WeakDual.monotone_toStrongDual_of_map_nonneg fun _ =>
    TauCeti.map_nonneg_of_mem_stateSpace hφ

/-- Cauchy–Schwarz inequality for a state on a (possibly non-unital) C⋆-algebra:
`‖φ b‖ ^ 2 ≤ Complex.re (φ (star b * b))`. -/
theorem norm_state_apply_sq_le {φ : WeakDual ℂ B} (hφ : φ ∈ TauCeti.stateSpace B) (b : B) :
    ‖φ b‖ ^ 2 ≤ (φ (star b * b)).re := by
  let ω := stateToPositiveCLM hφ
  have hcs := ω.norm_map_sq_le_opNorm_mul b
  have hnorm : ‖(ω : B →L[ℂ] ℂ)‖ = 1 := TauCeti.norm_toStrongDual_of_mem_stateSpace hφ
  have hnonneg : 0 ≤ φ (star b * b) :=
    TauCeti.map_nonneg_of_mem_stateSpace hφ (star_mul_self_nonneg b)
  have hre : ‖ω (star b * b)‖ = (φ (star b * b)).re := by
    change ‖φ (star b * b)‖ = (φ (star b * b)).re
    rw [Complex.norm_def, Complex.normSq_apply, ← hnonneg.2, Complex.zero_im, zero_mul,
      add_zero, Real.sqrt_mul_self hnonneg.1]
  have h1 : ‖φ b‖ ^ 2 ≤ ‖(ω : B →L[ℂ] ℂ)‖ * ‖ω (star b * b)‖ := hcs
  rw [hnorm, one_mul, hre] at h1
  exact h1

/-- Null-space consequence of Cauchy–Schwarz: if `φ (star a * a) = 0` for a state `φ`, then
`φ (x * a) = 0` for every `x : B`. -/
theorem state_apply_mul_eq_zero_of_apply_star_mul_self_eq_zero {φ : WeakDual ℂ B}
    (hφ : φ ∈ TauCeti.stateSpace B) {a : B} (ha : φ (star a * a) = 0) (x : B) :
    φ (x * a) = 0 := by
  let ψ := stateToStarPositiveFunctional hφ
  have hψ_apply : ∀ y : B, ψ y = φ y := fun y =>
    TauCeti.StarPositiveFunctional.ofPositiveLinearMap_apply _ y
  have h0 : ψ (star a * a) = 0 := (hψ_apply _).trans ha
  have hres := (ψ.apply_star_mul_self_eq_zero_iff a).mp h0 (star x)
  rw [star_star, hψ_apply] at hres
  exact hres

/-- Symmetric null-space consequence of Cauchy–Schwarz: if `φ (star a * a) = 0` for a state `φ`,
then `φ (star a * x) = 0` for every `x : B`. -/
theorem state_apply_star_mul_eq_zero_of_apply_star_mul_self_eq_zero {φ : WeakDual ℂ B}
    (hφ : φ ∈ TauCeti.stateSpace B) {a : B} (ha : φ (star a * a) = 0) (x : B) :
    φ (star a * x) = 0 := by
  let ψ := stateToStarPositiveFunctional hφ
  have hψ_apply : ∀ y : B, ψ y = φ y := fun y =>
    TauCeti.StarPositiveFunctional.ofPositiveLinearMap_apply _ y
  have hconj := ψ.star_apply_star_mul a x
  have hleft : ψ (star x * a) = 0 :=
    (hψ_apply _).trans (state_apply_mul_eq_zero_of_apply_star_mul_self_eq_zero hφ ha (star x))
  rw [hleft, star_eq_zero, hψ_apply] at hconj
  exact hconj

/-- If a state `φ` attains `‖φ b‖ = ‖b‖`, then `φ (star b * b) = ‖b‖ ^ 2`. -/
theorem state_apply_star_mul_self_eq_norm_sq {φ : WeakDual ℂ B}
    (hφ : φ ∈ TauCeti.stateSpace B) (b : B) (hb : ‖φ b‖ = ‖b‖) :
    φ (star b * b) = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
  have hnonneg : 0 ≤ φ (star b * b) :=
    TauCeti.map_nonneg_of_mem_stateSpace hφ (star_mul_self_nonneg b)
  have hcs : ‖b‖ ^ 2 ≤ (φ (star b * b)).re := hb ▸ norm_state_apply_sq_le hφ b
  have hupper : (φ (star b * b)).re ≤ ‖b‖ ^ 2 := by
    calc
      (φ (star b * b)).re ≤ ‖φ (star b * b)‖ := Complex.re_le_norm _
      _ ≤ ‖star b * b‖ := TauCeti.norm_apply_le_of_mem_stateSpace hφ (star b * b)
      _ = ‖b‖ ^ 2 := by rw [CStarRing.norm_star_mul_self, sq]
  exact Complex.ext (le_antisymm hupper hcs) hnonneg.2.symm

end CauchySchwarz

section MaximisingSetAndIdeal

variable {X A : Type*} [TopologicalSpace X] [NonUnitalCStarAlgebra A]

private lemma norm_le_of_pointwise {f : C₀(X, A)} {c : ℝ} (hc : 0 ≤ c) (h : ∀ x : X, ‖f x‖ ≤ c) :
    ‖f‖ ≤ c := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm, BoundedContinuousFunction.norm_le hc]
  exact h

/-- The norm-maximising locus `{x : X | ‖b x‖ = ‖b‖}` of `b : C₀(X, A)`. -/
def maximisingSet (b : C₀(X, A)) : Set X :=
  {x : X | ‖b x‖ = ‖b‖}

/-- The complement `(maximisingSet b)ᶜ` where `‖b x‖ < ‖b‖`. -/
def nonMaximisingSet (b : C₀(X, A)) : Set X :=
  (maximisingSet b)ᶜ

@[simp]
theorem mem_maximisingSet_iff {b : C₀(X, A)} {x : X} :
    x ∈ maximisingSet b ↔ ‖b x‖ = ‖b‖ :=
  Iff.rfl

@[simp]
theorem mem_nonMaximisingSet_iff {b : C₀(X, A)} {x : X} :
    x ∈ nonMaximisingSet b ↔ ‖b x‖ ≠ ‖b‖ :=
  Iff.rfl

/-- The norm-maximising locus `maximisingSet b` is closed. -/
theorem isClosed_maximisingSet (b : C₀(X, A)) : IsClosed (maximisingSet b) :=
  isClosed_eq (continuous_norm.comp (map_continuous b)) continuous_const

/-- The non-maximising locus `nonMaximisingSet b` is open. -/
theorem isOpen_nonMaximisingSet (b : C₀(X, A)) : IsOpen (nonMaximisingSet b) :=
  (isClosed_maximisingSet b).isOpen_compl

/-- For `b ≠ 0` in `C₀(X, A)`, `maximisingSet b` is compact. -/
theorem isCompact_maximisingSet_of_ne_zero (b : C₀(X, A)) (hb : b ≠ 0) :
    IsCompact (maximisingSet b) := by
  have hpos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  obtain ⟨K, hK_comp, hK_sub⟩ := mem_cocompact.mp
    (tendsto_def.mp (zero_at_infty b) _ (Metric.closedBall_mem_nhds 0 (half_pos hpos)))
  refine hK_comp.of_isClosed_subset (isClosed_maximisingSet b) fun x hx => ?_
  by_contra hxK
  have hle : ‖b x‖ ≤ ‖b‖ / 2 := by simpa [dist_zero_right] using hK_sub hxK
  rw [mem_maximisingSet_iff] at hx
  linarith

/-- Every nonzero element `b : C₀(X, A)` attains its operator norm at some point of `X`. -/
theorem nonempty_maximisingSet_of_ne_zero (b : C₀(X, A)) (hb : b ≠ 0) :
    (maximisingSet b).Nonempty := by
  have hpos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  obtain ⟨K, hK_comp, hK_sub⟩ := mem_cocompact.mp
    (tendsto_def.mp (zero_at_infty b) _ (Metric.closedBall_mem_nhds 0 (half_pos hpos)))
  have hK_ne : K.Nonempty := by
    by_contra hK_empty
    rw [Set.not_nonempty_iff_eq_empty] at hK_empty
    have hle : ‖b‖ ≤ ‖b‖ / 2 := norm_le_of_pointwise (by positivity) fun x => by
      have hx : x ∈ Kᶜ := by simp [hK_empty]
      simpa [dist_zero_right] using hK_sub hx
    linarith
  obtain ⟨x₀, hx₀K, hx₀_max⟩ :=
    hK_comp.exists_isMaxOn hK_ne (continuous_norm.comp (map_continuous b)).continuousOn
  have hnorm_le_max : ‖b‖ ≤ max ‖b x₀‖ (‖b‖ / 2) :=
    norm_le_of_pointwise (le_max_of_le_right (by positivity)) fun y => by
      by_cases hyK : y ∈ K
      · exact le_max_of_le_left (hx₀_max hyK)
      · exact le_max_of_le_right (by simpa [dist_zero_right] using hK_sub hyK)
  have hhalf_le : ‖b‖ / 2 ≤ ‖b x₀‖ := by
    rcases le_max_iff.mp hnorm_le_max with h1 | h2
    · linarith [BoundedContinuousFunction.norm_coe_le_norm b.toBCF x₀]
    · linarith
  refine ⟨x₀, le_antisymm (BoundedContinuousFunction.norm_coe_le_norm b.toBCF x₀) ?_⟩
  refine norm_le_of_pointwise (norm_nonneg _) fun x => ?_
  by_cases hxK : x ∈ K
  · exact hx₀_max hxK
  · exact (by simpa [dist_zero_right] using hK_sub hxK : ‖b x‖ ≤ ‖b‖ / 2).trans hhalf_le

/-- For nonempty `X`, the operator norm on `C₀(X, A)` equals `⨆ x : X, ‖b x‖`. -/
theorem norm_eq_sSup_range [Nonempty X] (b : C₀(X, A)) :
    ‖b‖ = sSup (Set.range fun x : X => ‖b x‖) := by
  have hbdd : BddAbove (Set.range fun x : X => ‖b x‖) :=
    ⟨‖b‖, by rintro _ ⟨x, rfl⟩; exact BoundedContinuousFunction.norm_coe_le_norm b.toBCF x⟩
  apply le_antisymm
  · refine norm_le_of_pointwise (Real.sSup_nonneg (by rintro _ ⟨x, rfl⟩; exact norm_nonneg _)) ?_
    exact fun x => le_csSup hbdd ⟨x, rfl⟩
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨x, rfl⟩
    exact BoundedContinuousFunction.norm_coe_le_norm b.toBCF x

/-- `star b * b` has the same norm-maximising locus as `b`. -/
theorem maximisingSet_star_mul_self (b : C₀(X, A)) :
    maximisingSet (star b * b) = maximisingSet b := by
  ext x
  simp only [mem_maximisingSet_iff, mul_apply, ZeroAtInftyContinuousMap.star_apply,
    CStarRing.norm_star_mul_self]
  exact mul_self_inj (norm_nonneg _) (norm_nonneg _)

/-- The two-sided ideal of functions in `C₀(X, A)` vanishing identically on `S : Set X`. -/
def vanishingIdeal (S : Set X) : TwoSidedIdeal C₀(X, A) :=
  TwoSidedIdeal.mk' {f : C₀(X, A) | ∀ x ∈ S, f x = 0}
    (fun _ _ => rfl)
    (fun hf hg x hx => by simp [hf x hx, hg x hx])
    (fun hf x hx => by simp [hf x hx])
    (fun hf x hx => by simp [hf x hx])
    (fun hf x hx => by simp [hf x hx])

@[simp]
theorem mem_vanishingIdeal {S : Set X} {f : C₀(X, A)} :
    f ∈ vanishingIdeal (A := A) S ↔ ∀ x ∈ S, f x = 0 :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ f

/-- The vanishing ideal `vanishingIdeal S` is closed in `C₀(X, A)`. -/
instance isClosed_vanishingIdeal (S : Set X) :
    IsClosed (vanishingIdeal (A := A) S : Set C₀(X, A)) := by
  have hset : (vanishingIdeal (A := A) S : Set C₀(X, A)) =
      ⋂ x ∈ S, {f : C₀(X, A) | f x = 0} := by
    ext f
    simp
  rw [hset]
  refine isClosed_biInter fun x _ => isClosed_eq ?_ continuous_const
  refine LipschitzWith.continuous (K := 1) fun f g => ?_
  rw [ENNReal.coe_one, one_mul, edist_dist, edist_dist]
  exact ENNReal.ofReal_le_ofReal
    (BoundedContinuousFunction.dist_coe_le_dist (f := f.toBCF) (g := g.toBCF) x)

end MaximisingSetAndIdeal

section VanishingProof

variable {X A : Type*} [TopologicalSpace X] [CStarAlgebra A]
  [PartialOrder A] [StarOrderedRing A]
  [PartialOrder C₀(X, A)] [StarOrderedRing C₀(X, A)]

/-- Pointwise norm `x ↦ ‖h x‖` as an element of `C₀(X, ℝ)`. -/
private noncomputable def normZeroAtInfty (h : C₀(X, A)) : C₀(X, ℝ) where
  toFun x := ‖h x‖
  continuous_toFun := continuous_norm.comp (map_continuous h)
  zero_at_infty' := tendsto_zero_iff_norm_tendsto_zero.mpr <| by
    simpa using tendsto_zero_iff_norm_tendsto_zero.mp (zero_at_infty h)

/-- Truncated rescaling `x ↦ min 1 (r x / c)` in `C₀(X, ℝ)` for `c > 0`. -/
private noncomputable def cutoffZeroAtInfty (r : C₀(X, ℝ)) (c : ℝ) : C₀(X, ℝ) where
  toFun x := min 1 (r x / c)
  continuous_toFun := continuous_const.min ((map_continuous r).div_const c)
  zero_at_infty' := by
    have hn : Tendsto (fun x => r x / c) (cocompact X) (𝓝 0) := by
      simpa using (zero_at_infty r).div_const c
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).min hn

private lemma cutoffZeroAtInfty_nonneg {r : C₀(X, ℝ)} (hr : ∀ x, 0 ≤ r x) {c : ℝ} (hc : 0 < c)
    (x : X) : 0 ≤ cutoffZeroAtInfty r c x :=
  le_min zero_le_one (div_nonneg (hr x) hc.le)

private lemma cutoffZeroAtInfty_le_one (r : C₀(X, ℝ)) (c : ℝ) (x : X) :
    cutoffZeroAtInfty r c x ≤ 1 :=
  min_le_left _ _

private lemma cutoffZeroAtInfty_eq_one {r : C₀(X, ℝ)} {c : ℝ} (hc : 0 < c) {x : X}
    (hx : c ≤ r x) : cutoffZeroAtInfty r c x = 1 :=
  min_eq_left ((one_le_div hc).mpr hx)

/-- Embed `r : C₀(X, ℝ)` into `C₀(X, A)` as `x ↦ (r x : ℂ) • (1 : A)`. -/
private noncomputable def scalarMulOne (r : C₀(X, ℝ)) : C₀(X, A) where
  toFun x := ((r x : ℝ) : ℂ) • (1 : A)
  continuous_toFun :=
    (Complex.continuous_ofReal.comp (map_continuous r)).smul continuous_const
  zero_at_infty' := by
    have h1 : Tendsto (fun _ : X => (1 : A)) (cocompact X) (𝓝 (1 : A)) := tendsto_const_nhds
    simpa using ((Complex.continuous_ofReal.tendsto 0).comp (zero_at_infty r)).smul h1

omit [PartialOrder A] [StarOrderedRing A] [PartialOrder C₀(X, A)] [StarOrderedRing C₀(X, A)] in
private lemma scalarMulOne_add (r₁ r₂ : C₀(X, ℝ)) :
    (scalarMulOne (r₁ + r₂) : C₀(X, A)) = scalarMulOne r₁ + scalarMulOne r₂ := by
  ext x; simp [scalarMulOne, add_smul]

omit [PartialOrder A] [StarOrderedRing A] [PartialOrder C₀(X, A)] [StarOrderedRing C₀(X, A)] in
private lemma scalarMulOne_sub (r₁ r₂ : C₀(X, ℝ)) :
    (scalarMulOne (r₁ - r₂) : C₀(X, A)) = scalarMulOne r₁ - scalarMulOne r₂ := by
  ext x; simp [scalarMulOne, sub_smul]

omit [PartialOrder A] [StarOrderedRing A] [PartialOrder C₀(X, A)] [StarOrderedRing C₀(X, A)] in
private lemma scalarMulOne_smul (c : ℝ) (r : C₀(X, ℝ)) :
    (scalarMulOne (c • r) : C₀(X, A)) = c • scalarMulOne r := by
  ext x; simp [scalarMulOne, mul_smul]

omit [PartialOrder A] [StarOrderedRing A] [PartialOrder C₀(X, A)] [StarOrderedRing C₀(X, A)] in
private lemma scalarMulOne_mul (r₁ r₂ : C₀(X, ℝ)) :
    (scalarMulOne (r₁ * r₂) : C₀(X, A)) = scalarMulOne r₁ * scalarMulOne r₂ := by
  ext x
  simp only [mul_apply, scalarMulOne, ZeroAtInftyContinuousMap.coe_mk,
    mul_smul_comm, mul_one, smul_smul, Complex.ofReal_mul, mul_comm]

omit [PartialOrder A] [StarOrderedRing A] [PartialOrder C₀(X, A)] [StarOrderedRing C₀(X, A)] in
private lemma star_scalarMulOne (r : C₀(X, ℝ)) :
    star (scalarMulOne r : C₀(X, A)) = scalarMulOne r := by
  ext x; simp [scalarMulOne, star_smul]

omit [PartialOrder A] [StarOrderedRing A] [PartialOrder C₀(X, A)] [StarOrderedRing C₀(X, A)] in
private lemma norm_scalarMulOne_le (r : C₀(X, ℝ)) :
    ‖(scalarMulOne r : C₀(X, A))‖ ≤ ‖r‖ := by
  refine norm_le_of_pointwise (norm_nonneg _) fun x => ?_
  have h1 : ‖(1 : A)‖ ≤ 1 := by
    by_cases hA : Nontrivial A
    · simp [norm_one]
    · rw [not_nontrivial_iff_subsingleton] at hA
      simp [Subsingleton.elim (1 : A) 0]
  calc
    ‖((r x : ℝ) : ℂ) • (1 : A)‖ = |r x| * ‖(1 : A)‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ‖r‖ * 1 := mul_le_mul
      (by simpa [Real.norm_eq_abs] using BoundedContinuousFunction.norm_coe_le_norm r.toBCF x)
      h1 (norm_nonneg _) (norm_nonneg _)
    _ = ‖r‖ := mul_one _

omit [PartialOrder A] [StarOrderedRing A] in
private lemma scalarMulOne_mono {r₁ r₂ : C₀(X, ℝ)} (h : ∀ x : X, r₁ x ≤ r₂ x) :
    (scalarMulOne r₁ : C₀(X, A)) ≤ scalarMulOne r₂ := by
  let c : C₀(X, A) :=
    { toFun := fun x => ((Real.sqrt (r₂ x - r₁ x) : ℝ) : ℂ) • (1 : A)
      continuous_toFun :=
        (Complex.continuous_ofReal.comp
          (Real.continuous_sqrt.comp ((map_continuous r₂).sub (map_continuous r₁)))).smul
          continuous_const
      zero_at_infty' := by
        have htend : Tendsto (fun x => r₂ x - r₁ x) (cocompact X) (𝓝 0) := by
          simpa using (zero_at_infty r₂).sub (zero_at_infty r₁)
        have hsqrt : Tendsto (fun x => Real.sqrt (r₂ x - r₁ x)) (cocompact X) (𝓝 0) := by
          simpa only [Real.sqrt_zero, Function.comp_def] using
            (Real.continuous_sqrt.tendsto 0).comp htend
        have h1 : Tendsto (fun _ : X => (1 : A)) (cocompact X) (𝓝 (1 : A)) := tendsto_const_nhds
        simpa using ((Complex.continuous_ofReal.tendsto 0).comp hsqrt).smul h1 }
  have hsq : scalarMulOne r₂ - scalarMulOne r₁ = star c * c := by
    ext x
    simp only [sub_apply, scalarMulOne, ZeroAtInftyContinuousMap.coe_mk, mul_apply,
      ZeroAtInftyContinuousMap.star_apply, c, star_smul, Complex.star_def, Complex.conj_ofReal,
      star_one, smul_mul_smul_comm, mul_one, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (sub_nonneg.mpr (h x)), Complex.ofReal_sub, sub_smul]
  rw [← sub_nonneg, hsq]
  exact star_mul_self_nonneg c

/-- Pointwise square root of `‖h x‖ • 1 - h x` in `C₀(X, A)` for `0 ≤ h`. -/
private noncomputable def excessSqrt (h : C₀(X, A)) (hh : ∀ x : X, 0 ≤ h x) : C₀(X, A) where
  toFun x := CFC.sqrt (((‖h x‖ : ℝ) : ℂ) • (1 : A) - h x)
  continuous_toFun := by
    refine CFC.continuousOn_sqrt.comp_continuous ?_ fun x => ?_
    · exact ((Complex.continuous_ofReal.comp
        (continuous_norm.comp (map_continuous h))).smul continuous_const).sub
        (map_continuous h)
    · rw [Set.mem_ofPred_eq, sub_nonneg, ← Algebra.algebraMap_eq_smul_one]
      exact (hh x).isSelfAdjoint.le_algebraMap_norm_self
  zero_at_infty' := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hd_tend : Tendsto (fun x => ((‖h x‖ : ℝ) : ℂ) • (1 : A) - h x)
        (cocompact X) (𝓝 0) := by
      have hn : Tendsto (fun x => ‖h x‖) (cocompact X) (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mp (zero_at_infty h)
      have h1 : Tendsto (fun _ : X => (1 : A)) (cocompact X) (𝓝 (1 : A)) := tendsto_const_nhds
      simpa using (((Complex.continuous_ofReal.tendsto 0).comp hn).smul h1).sub
        (zero_at_infty h)
    have hnorm_tend : Tendsto (fun x => Real.sqrt ‖((‖h x‖ : ℝ) : ℂ) • (1 : A) - h x‖)
        (cocompact X) (𝓝 0) := by
      simpa only [Real.sqrt_zero, Function.comp_def] using
        (Real.continuous_sqrt.tendsto 0).comp (tendsto_zero_iff_norm_tendsto_zero.mp hd_tend)
    refine hnorm_tend.congr fun x => ?_
    have hnonneg : 0 ≤ ((‖h x‖ : ℝ) : ℂ) • (1 : A) - h x := by
      rw [sub_nonneg, ← Algebra.algebraMap_eq_smul_one]
      exact (hh x).isSelfAdjoint.le_algebraMap_norm_self
    exact (CFC.norm_sqrt _ hnonneg).symm

omit [PartialOrder C₀(X, A)] [StarOrderedRing C₀(X, A)] in
private lemma scalarMulOne_norm_sub_eq_star_mul_self (h : C₀(X, A)) (hh : ∀ x : X, 0 ≤ h x) :
    scalarMulOne (normZeroAtInfty h) - h =
      star (excessSqrt h hh) * excessSqrt h hh := by
  ext x
  have hnonneg : 0 ≤ ((‖h x‖ : ℝ) : ℂ) • (1 : A) - h x := by
    rw [sub_nonneg, ← Algebra.algebraMap_eq_smul_one]
    exact (hh x).isSelfAdjoint.le_algebraMap_norm_self
  simp only [sub_apply, scalarMulOne, normZeroAtInfty, ZeroAtInftyContinuousMap.coe_mk,
    mul_apply, ZeroAtInftyContinuousMap.star_apply, excessSqrt]
  rw [(CFC.sqrt_nonneg (((‖h x‖ : ℝ) : ℂ) • (1 : A) - h x)).star_eq,
    CFC.sqrt_mul_sqrt_self _ hnonneg]

/-- Multiply `f : C₀(X, A)` pointwise by a bounded continuous real-valued function `r : X → ℝ`. -/
private noncomputable def bddMulZeroAtInfty (r : X → ℝ) (hr_cont : Continuous r)
    (hr_bdd : ∃ C ≥ 0, ∀ x : X, |r x| ≤ C) (f : C₀(X, A)) : C₀(X, A) where
  toFun x := ((r x : ℝ) : ℂ) • f x
  continuous_toFun :=
    (Complex.continuous_ofReal.comp hr_cont).smul (map_continuous f)
  zero_at_infty' := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    obtain ⟨C, _, hC⟩ := hr_bdd
    have hf_tend : Tendsto (fun x => C * ‖f x‖) (cocompact X) (𝓝 0) := by
      simpa using (tendsto_zero_iff_norm_tendsto_zero.mp (zero_at_infty f)).const_mul C
    refine squeeze_zero (fun _ => norm_nonneg _) (fun x => ?_) hf_tend
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

/-- For `χ : C₀(X, ℝ)` with `0 ≤ χ x` and `h = star b * b`, we have
`0 ≤ scalarMulOne χ * h ≤ scalarMulOne (χ * normZeroAtInfty h)` in `C₀(X, A)`. -/
private lemma mul_star_mul_self_le_scalarMulOne (b : C₀(X, A)) (χ : C₀(X, ℝ))
    (hχ0 : ∀ x : X, 0 ≤ χ x) :
    (0 : C₀(X, A)) ≤ scalarMulOne χ * (star b * b) ∧
      scalarMulOne χ * (star b * b) ≤
        scalarMulOne (χ * normZeroAtInfty (star b * b)) := by
  let h := star b * b
  have hh : ∀ x : X, 0 ≤ h x := fun x => star_mul_self_nonneg (b x)
  let sqrtχ : C₀(X, ℝ) :=
    { toFun := fun x => Real.sqrt (χ x)
      continuous_toFun := Real.continuous_sqrt.comp (map_continuous χ)
      zero_at_infty' := by
        simpa only [Real.sqrt_zero, Function.comp_def] using
          (Real.continuous_sqrt.tendsto 0).comp (zero_at_infty χ) }
  have hsqχ : (scalarMulOne sqrtχ : C₀(X, A)) * scalarMulOne sqrtχ = scalarMulOne χ := by
    rw [← scalarMulOne_mul]
    congr 1
    ext x
    exact Real.mul_self_sqrt (hχ0 x)
  have hcomm : ∀ y : C₀(X, A),
      (scalarMulOne sqrtχ : C₀(X, A)) * y = y * scalarMulOne sqrtχ := by
    intro y
    ext x
    simp [scalarMulOne]
  have hcomm_sq : ∀ y : C₀(X, A),
      scalarMulOne χ * (star y * y) =
        star (scalarMulOne sqrtχ * y) * (scalarMulOne sqrtχ * y) := by
    intro y
    calc
      scalarMulOne χ * (star y * y) =
          (scalarMulOne sqrtχ * scalarMulOne sqrtχ) * (star y * y) := by rw [hsqχ]
      _ = (scalarMulOne sqrtχ * star y) * (scalarMulOne sqrtχ * y) := by
        ext x
        simp only [mul_apply, scalarMulOne, ZeroAtInftyContinuousMap.coe_mk,
          ZeroAtInftyContinuousMap.star_apply, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
          smul_smul]
      _ = star (scalarMulOne sqrtχ * y) * (scalarMulOne sqrtχ * y) := by
        rw [star_mul (scalarMulOne sqrtχ) y, star_scalarMulOne, hcomm (star y)]
  constructor
  · rw [hcomm_sq b]
    exact star_mul_self_nonneg _
  · let s := excessSqrt h hh
    have hdiff : scalarMulOne (χ * normZeroAtInfty h) - scalarMulOne χ * h =
        scalarMulOne χ * (star s * s) := by
      rw [← scalarMulOne_norm_sub_eq_star_mul_self h hh, scalarMulOne_mul, mul_sub]
    rw [← sub_nonneg, hdiff, hcomm_sq s]
    exact star_mul_self_nonneg _

/-- **Proposition `THEOREM:MAXIMISING-QUOTIENT` (vanishing on the non-maximising ideal).**
If `φ ∈ TauCeti.stateSpace C₀(X, A)` maximises `b : C₀(X, A)` in the sense `‖φ b‖ = ‖b‖`, then
`φ f = 0` for every `f ∈ vanishingIdeal (maximisingSet b)`. -/
theorem state_vanishes_on_nonMaximising_of_norm_eq {φ : WeakDual ℂ C₀(X, A)}
    (hφ : φ ∈ TauCeti.stateSpace C₀(X, A)) (b : C₀(X, A)) (hb : ‖φ b‖ = ‖b‖)
    {f : C₀(X, A)} (hf : f ∈ vanishingIdeal (maximisingSet b)) :
    φ f = 0 := by
  by_cases hb0 : b = 0
  · subst hb0
    have huniv : maximisingSet (0 : C₀(X, A)) = Set.univ := by ext x; simp
    rw [huniv, mem_vanishingIdeal] at hf
    have hf0 : f = 0 := ZeroAtInftyContinuousMap.ext fun x => hf x trivial
    simp [hf0]
  have hpos_b : 0 < ‖b‖ := norm_pos_iff.mpr hb0
  let h : C₀(X, A) := star b * b
  have hnorm_h : ‖h‖ = ‖b‖ ^ 2 := by
    dsimp only [h]
    rw [CStarRing.norm_star_mul_self, sq]
  have hpos_h : 0 < ‖h‖ := by rw [hnorm_h]; positivity
  have hφh : φ h = ((‖h‖ : ℝ) : ℂ) := by
    rw [hnorm_h]
    exact state_apply_star_mul_self_eq_norm_sq hφ b hb
  let g : C₀(X, ℝ) := normZeroAtInfty h
  refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε => ?_)
  rw [zero_add]
  let Kε : Set X := {x : X | ε ≤ ‖f x‖}
  by_cases hKε_ne : Kε.Nonempty
  · obtain ⟨K₀, hK₀_comp, hK₀_sub⟩ := mem_cocompact.mp
      (tendsto_def.mp (zero_at_infty f) _ (Metric.closedBall_mem_nhds (0 : A) (half_pos hε)))
    have hKε_comp : IsCompact Kε :=
      hK₀_comp.of_isClosed_subset
        (isClosed_le continuous_const (continuous_norm.comp (map_continuous f)))
        fun x hx => by
          by_contra hxK₀
          have hle : ‖f x‖ ≤ ε / 2 := by simpa [dist_zero_right] using hK₀_sub hxK₀
          have hx_ge : ε ≤ ‖f x‖ := hx
          linarith
    obtain ⟨x₀, hx₀Kε, hx₀_min⟩ := hKε_comp.exists_isMinOn hKε_ne
      (continuous_const.sub (map_continuous g)).continuousOn
    have hx₀_not_max : x₀ ∉ maximisingSet h := by
      rw [maximisingSet_star_mul_self]
      intro hx₀_max
      have hx₀_ge : ε ≤ ‖f x₀‖ := hx₀Kε
      rw [mem_vanishingIdeal.mp hf x₀ hx₀_max, norm_zero] at hx₀_ge
      linarith
    set δ : ℝ := ‖h‖ - g x₀
    have hδ_pos : 0 < δ := sub_pos.mpr
      (lt_of_le_of_ne (BoundedContinuousFunction.norm_coe_le_norm h.toBCF x₀) hx₀_not_max)
    let χ : C₀(X, ℝ) := cutoffZeroAtInfty (normZeroAtInfty f) ε
    have hχ0 : ∀ x : X, 0 ≤ χ x := cutoffZeroAtInfty_nonneg (fun x => norm_nonneg (f x)) hε
    have hχ1 : ∀ x : X, χ x ≤ 1 := cutoffZeroAtInfty_le_one _ ε
    let χ_norm : C₀(X, ℝ) := ‖h‖ • χ
    let χ_g : C₀(X, ℝ) := χ * g
    let rem_g : C₀(X, ℝ) := g - χ_g
    have hsq1_cont : Continuous fun x => Real.sqrt (1 - χ x) :=
      Real.continuous_sqrt.comp (continuous_const.sub (map_continuous χ))
    have hsq1_bdd : ∃ C ≥ 0, ∀ x : X, |Real.sqrt (1 - χ x)| ≤ C := by
      refine ⟨1, zero_le_one, fun x => ?_⟩
      rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_one]
      linarith [hχ0 x]
    have hrem_h_le : h - scalarMulOne χ * h ≤ scalarMulOne rem_g := by
      let s := excessSqrt h (fun x => star_mul_self_nonneg (b x))
      let ws := bddMulZeroAtInfty (fun x => Real.sqrt (1 - χ x)) hsq1_cont hsq1_bdd s
      have hdiff : (scalarMulOne rem_g : C₀(X, A)) - (h - scalarMulOne χ * h) = star ws * ws := by
        ext x
        have hnonneg : 0 ≤ ((‖h x‖ : ℝ) : ℂ) • (1 : A) - h x := by
          rw [sub_nonneg, ← Algebra.algebraMap_eq_smul_one]
          exact (star_mul_self_nonneg (b x)).isSelfAdjoint.le_algebraMap_norm_self
        have hsq_c : (((Real.sqrt (1 - χ x) : ℝ) : ℂ) * ((Real.sqrt (1 - χ x) : ℝ) : ℂ)) =
            1 - ((χ x : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (sub_nonneg.mpr (hχ1 x)),
            Complex.ofReal_sub, Complex.ofReal_one]
        have hrhs : (star ws * ws) x =
            (1 - ((χ x : ℝ) : ℂ)) • (((‖h x‖ : ℝ) : ℂ) • (1 : A) - h x) := by
          simp only [mul_apply, ZeroAtInftyContinuousMap.star_apply, ws, bddMulZeroAtInfty, s,
            excessSqrt, ZeroAtInftyContinuousMap.coe_mk, star_smul, Complex.star_def,
            Complex.conj_ofReal, smul_mul_assoc, mul_smul_comm, smul_smul, hsq_c,
            (CFC.sqrt_nonneg (((‖h x‖ : ℝ) : ℂ) • (1 : A) - h x)).star_eq,
            CFC.sqrt_mul_sqrt_self _ hnonneg]
        let d : C₀(X, A) := scalarMulOne rem_g - (h - scalarMulOne χ * h)
        have hlhs : d x =
            (((‖h x‖ : ℝ) : ℂ) - ((χ x : ℝ) : ℂ) * ((‖h x‖ : ℝ) : ℂ)) • (1 : A) -
              (h x - ((χ x : ℝ) : ℂ) • h x) := by
          simp only [d, sub_apply, mul_apply, scalarMulOne, rem_g, χ_g, g, normZeroAtInfty,
            ZeroAtInftyContinuousMap.coe_mk, Complex.ofReal_sub, Complex.ofReal_mul,
            smul_mul_assoc, one_mul]
        change d x = (star ws * ws) x
        rw [hlhs, hrhs, sub_smul, smul_sub, sub_smul, sub_smul, one_smul, one_smul, mul_smul]
      exact sub_nonneg.mp (hdiff ▸ star_mul_self_nonneg ws)
    obtain ⟨hχh0, hχh_le⟩ := mul_star_mul_self_le_scalarMulOne b χ hχ0
    have hχg_le_norm : (scalarMulOne χ_g : C₀(X, A)) ≤ scalarMulOne χ_norm := by
      refine scalarMulOne_mono fun x => ?_
      have hg_le : g x ≤ ‖h‖ := BoundedContinuousFunction.norm_coe_le_norm h.toBCF x
      simpa [χ_g, χ_norm, mul_comm] using mul_le_mul_of_nonneg_left hg_le (hχ0 x)
    have hsum_norm : ‖(scalarMulOne χ_norm : C₀(X, A)) + scalarMulOne rem_g‖ ≤ ‖h‖ := by
      rw [← scalarMulOne_add]
      refine norm_le_of_pointwise (A := A) (norm_nonneg _) fun x => ?_
      have h1 : ‖(1 : A)‖ ≤ 1 := by
        by_cases hA : Nontrivial A
        · simp [norm_one]
        · rw [not_nontrivial_iff_subsingleton] at hA
          simp [Subsingleton.elim (1 : A) 0]
      have hrew : (χ_norm + rem_g) x = χ x * ‖h‖ + (1 - χ x) * g x := by
        simp only [add_apply, sub_apply, mul_apply, smul_apply, smul_eq_mul, χ_norm, rem_g, χ_g]
        ring
      have hpos_val : 0 ≤ χ x * ‖h‖ + (1 - χ x) * g x :=
        add_nonneg (mul_nonneg (hχ0 x) (norm_nonneg _))
          (mul_nonneg (sub_nonneg.mpr (hχ1 x)) (norm_nonneg (h x)))
      have hle_val : χ x * ‖h‖ + (1 - χ x) * g x ≤ ‖h‖ := by
        have hg_le : g x ≤ ‖h‖ := BoundedContinuousFunction.norm_coe_le_norm h.toBCF x
        have := mul_le_mul_of_nonneg_left hg_le (sub_nonneg.mpr (hχ1 x))
        linarith
      calc
        ‖(scalarMulOne (χ_norm + rem_g) : C₀(X, A)) x‖
          = |(χ_norm + rem_g) x| * ‖(1 : A)‖ := by
            simp only [scalarMulOne, ZeroAtInftyContinuousMap.coe_mk, norm_smul,
              Complex.norm_real, Real.norm_eq_abs]
        _ ≤ ‖h‖ * 1 := mul_le_mul
          (by rw [hrew, abs_of_nonneg hpos_val]; exact hle_val) h1 (norm_nonneg _) (norm_nonneg _)
        _ = ‖h‖ := mul_one _
    have hmono := WeakDual.monotone_toStrongDual_of_map_nonneg
      fun _ => TauCeti.map_nonneg_of_mem_stateSpace hφ
    have hre_sum : (φ (scalarMulOne χ_norm) + φ (scalarMulOne rem_g)).re = ‖h‖ := by
      apply le_antisymm
      · refine (Complex.re_le_norm _).trans ?_
        rw [← map_add]
        exact (TauCeti.norm_apply_le_of_mem_stateSpace hφ _).trans hsum_norm
      · have hsplit : h = scalarMulOne χ * h + (h - scalarMulOne χ * h) := by abel
        have hle1 : ((‖h‖ : ℝ) : ℂ) ≤ φ (scalarMulOne χ_norm) + φ (scalarMulOne rem_g) := by
          calc
            ((‖h‖ : ℝ) : ℂ) = φ h := hφh.symm
            _ = φ (scalarMulOne χ * h) + φ (h - scalarMulOne χ * h) := by
              conv_lhs => rw [hsplit, map_add]
            _ ≤ φ (scalarMulOne χ_g) + φ (scalarMulOne rem_g) :=
              add_le_add (hmono hχh_le) (hmono hrem_h_le)
            _ ≤ φ (scalarMulOne χ_norm) + φ (scalarMulOne rem_g) :=
              add_le_add_left (hmono hχg_le_norm) _
        exact (Complex.le_def.mp hle1).1
    have hχ_eq : φ (scalarMulOne χ_norm) = φ (scalarMulOne χ_g) := by
      have hle_a : (φ (scalarMulOne χ * h)).re ≤ (φ (scalarMulOne χ_g)).re :=
        (Complex.le_def.mp (hmono hχh_le)).1
      have hle_b : (φ (scalarMulOne χ_g)).re ≤ (φ (scalarMulOne χ_norm)).re :=
        (Complex.le_def.mp (hmono hχg_le_norm)).1
      have hle_c : (φ (h - scalarMulOne χ * h)).re ≤ (φ (scalarMulOne rem_g)).re :=
        (Complex.le_def.mp (hmono hrem_h_le)).1
      have hsum_eq : (φ (scalarMulOne χ * h)).re + (φ (h - scalarMulOne χ * h)).re = ‖h‖ := by
        have hsplit : h = scalarMulOne χ * h + (h - scalarMulOne χ * h) := by abel
        have := congrArg Complex.re (congrArg φ hsplit)
        rw [hφh, map_add] at this
        simpa using this.symm
      rw [Complex.add_re] at hre_sum
      have hnn1 := TauCeti.map_nonneg_of_mem_stateSpace hφ ((hχh0.trans hχh_le).trans hχg_le_norm)
      have hnn2 := TauCeti.map_nonneg_of_mem_stateSpace hφ (hχh0.trans hχh_le)
      exact Complex.ext (by linarith) (hnn1.2.symm.trans hnn2.2)
    let u : C₀(X, ℝ) := χ_norm - χ_g
    have hu_nonneg : ∀ x : X, 0 ≤ u x := fun x => by
      have hg_le : g x ≤ ‖h‖ := BoundedContinuousFunction.norm_coe_le_norm h.toBCF x
      simpa [u, χ_norm, χ_g, mul_comm] using
        sub_nonneg.mpr (mul_le_mul_of_nonneg_left hg_le (hχ0 x))
    have hφu : φ (scalarMulOne u) = 0 := by
      rw [scalarMulOne_sub, map_sub, hχ_eq, sub_self]
    let η : C₀(X, ℝ) := cutoffZeroAtInfty u δ
    have hη0 : ∀ x : X, 0 ≤ η x := cutoffZeroAtInfty_nonneg hu_nonneg hδ_pos
    have hη1 : ∀ x : X, η x ≤ 1 := cutoffZeroAtInfty_le_one u δ
    have hφη : φ (scalarMulOne η) = 0 := by
      have hη_nonneg : (0 : C₀(X, A)) ≤ scalarMulOne η := by
        have h0 : (0 : C₀(X, A)) = scalarMulOne 0 := by ext x; simp [scalarMulOne]
        rw [h0]; exact scalarMulOne_mono hη0
      have hnonneg := TauCeti.map_nonneg_of_mem_stateSpace hφ hη_nonneg
      have hle_u : (scalarMulOne η : C₀(X, A)) ≤ δ⁻¹ • scalarMulOne u := by
        rw [← scalarMulOne_smul]
        exact scalarMulOne_mono fun x =>
          (min_le_right 1 (u x / δ)).trans_eq (div_eq_inv_mul _ _)
      have hle : φ (scalarMulOne η) ≤ φ (δ⁻¹ • scalarMulOne u) := hmono hle_u
      have hsmul : φ (δ⁻¹ • scalarMulOne u) = δ⁻¹ • φ (scalarMulOne u) :=
        (WeakDual.toStrongDual φ).map_smul_of_tower δ⁻¹ (scalarMulOne u)
      rw [hsmul, hφu, smul_zero] at hle
      exact le_antisymm hle hnonneg
    have hφη_sq : φ (star (scalarMulOne η) * scalarMulOne η) = 0 := by
      have hsq_le : star (scalarMulOne η : C₀(X, A)) * scalarMulOne η ≤ scalarMulOne η := by
        rw [star_scalarMulOne, ← scalarMulOne_mul]
        exact scalarMulOne_mono fun x => by
          simpa using mul_le_of_le_one_left (hη0 x) (hη1 x)
      have hnonneg :=
        TauCeti.map_nonneg_of_mem_stateSpace hφ (star_mul_self_nonneg (scalarMulOne η))
      have hle : φ (star (scalarMulOne η) * scalarMulOne η) ≤ φ (scalarMulOne η) := hmono hsq_le
      rw [hφη] at hle
      exact le_antisymm hle hnonneg
    have hφηf : φ (scalarMulOne η * f) = 0 := by
      rw [← star_scalarMulOne η]
      exact state_apply_star_mul_eq_zero_of_apply_star_mul_self_eq_zero hφ hφη_sq f
    have hrem_norm : ‖f - scalarMulOne η * f‖ ≤ ε := by
      refine norm_le_of_pointwise hε.le fun x => ?_
      let r : C₀(X, A) := f - scalarMulOne η * f
      have hval : r x = (1 - η x) • f x := by
        simp [r, scalarMulOne, sub_smul]
      change ‖r x‖ ≤ ε
      rw [hval]
      by_cases hxKε : x ∈ Kε
      · have hu_ge : δ ≤ u x := by
          have hmin : δ ≤ ‖h‖ - g x := hx₀_min hxKε
          have hχx : χ x = 1 :=
            cutoffZeroAtInfty_eq_one hε (show ε ≤ normZeroAtInfty f x from hxKε)
          have hux : u x = ‖h‖ - g x := by
            simp [u, χ_norm, χ_g, hχx]
          linarith
        rw [cutoffZeroAtInfty_eq_one hδ_pos hu_ge]
        simpa using hε.le
      · have habs : |1 - η x| ≤ 1 := abs_le.mpr ⟨by linarith [hη1 x], by linarith [hη0 x]⟩
        calc
          ‖(1 - η x) • f x‖ = |1 - η x| * ‖f x‖ := by rw [norm_smul, Real.norm_eq_abs]
          _ ≤ 1 * ε := mul_le_mul habs (not_le.mp hxKε).le (norm_nonneg _) zero_le_one
          _ = ε := one_mul ε
    calc
      ‖φ f‖ = ‖φ (f - scalarMulOne η * f)‖ := by rw [map_sub, hφηf, sub_zero]
      _ ≤ ‖f - scalarMulOne η * f‖ := TauCeti.norm_apply_le_of_mem_stateSpace hφ _
      _ ≤ ε := hrem_norm
  · rw [Set.not_nonempty_iff_eq_empty] at hKε_ne
    have hf_le : ‖f‖ ≤ ε := norm_le_of_pointwise hε.le fun x => by
      have hx : x ∉ Kε := by simp [hKε_ne]
      exact (not_le.mp hx).le
    exact (TauCeti.norm_apply_le_of_mem_stateSpace hφ f).trans hf_le

end VanishingProof

section QuotientAndRestriction

/-- A state `φ ∈ TauCeti.stateSpace B` vanishing on a closed two-sided ideal `I` factors uniquely
through a state on the quotient C⋆-algebra `B ⧸ I`. -/
theorem existsUnique_state_lift_of_vanish {B : Type*} [NonUnitalCStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] (I : TwoSidedIdeal B) [IsClosed (I : Set B)]
    [PartialOrder (B ⧸ I)] [StarOrderedRing (B ⧸ I)]
    {φ : WeakDual ℂ B} (hφ : φ ∈ TauCeti.stateSpace B) (hI : ∀ a ∈ I, φ a = 0) :
    ∃! ψ ∈ TauCeti.stateSpace (B ⧸ I),
      TauCeti.pullbackFunctional B (TwoSidedIdeal.Quotient.mkStarAlgHom I) ψ = φ := by
  let φ_add : B →+ ℂ := (WeakDual.toStrongDual φ : B →ₗ[ℂ] ℂ).toAddMonoidHom
  have hI_ker : AddSubgroup.ofClass I ≤ φ_add.ker := fun a ha => hI a ha
  let ψ_lin : (B ⧸ I) →ₗ[ℂ] ℂ :=
    { toFun := QuotientAddGroup.lift (AddSubgroup.ofClass I) φ_add hI_ker
      map_add' := map_add _
      map_smul' := fun c x => by
        obtain ⟨a, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective I x
        have hmk : TwoSidedIdeal.Quotient.mk I a = QuotientAddGroup.mk a :=
          (TwoSidedIdeal.Quotient.quotientAddGroupMk_eq_mk I a).symm
        have hmk_c : TwoSidedIdeal.Quotient.mk I (c • a) = QuotientAddGroup.mk (c • a) :=
          (TwoSidedIdeal.Quotient.quotientAddGroupMk_eq_mk I (c • a)).symm
        rw [RingHom.id_apply, ← TwoSidedIdeal.Quotient.mkStarAlgHom_apply,
          ← map_smul (TwoSidedIdeal.Quotient.mkStarAlgHom I) c a]
        simp only [TwoSidedIdeal.Quotient.mkStarAlgHom_apply, hmk_c, hmk,
          QuotientAddGroup.lift_mk' (AddSubgroup.ofClass I) hI_ker]
        exact map_smul φ c a }
  have hbound : ∀ x : B ⧸ I, ‖ψ_lin x‖ ≤ 1 * ‖x‖ := by
    intro x
    rw [one_mul]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨a, rfl, ha⟩ := TwoSidedIdeal.Quotient.exists_norm_mk_lt x hε
    have hval : ψ_lin (TwoSidedIdeal.Quotient.mk I a) = φ a := by
      rw [← TwoSidedIdeal.Quotient.quotientAddGroupMk_eq_mk]
      exact QuotientAddGroup.lift_mk' (AddSubgroup.ofClass I) hI_ker a
    rw [hval]
    exact (TauCeti.norm_apply_le_of_mem_stateSpace hφ a).trans ha.le
  let ψ_clm : (B ⧸ I) →L[ℂ] ℂ := LinearMap.mkContinuous ψ_lin 1 hbound
  let ψ : WeakDual ℂ (B ⧸ I) := StrongDual.toWeakDual ψ_clm
  have hpull_apply : ∀ a : B, ψ (TwoSidedIdeal.Quotient.mkStarAlgHom I a) = φ a := by
    intro a
    rw [TwoSidedIdeal.Quotient.mkStarAlgHom_apply, StrongDual.toWeakDual_apply,
      ← TwoSidedIdeal.Quotient.quotientAddGroupMk_eq_mk]
    exact QuotientAddGroup.lift_mk' (AddSubgroup.ofClass I) hI_ker a
  have hpull : TauCeti.pullbackFunctional B (TwoSidedIdeal.Quotient.mkStarAlgHom I) ψ = φ :=
    DFunLike.ext _ _ fun a => (TauCeti.pullbackFunctional_apply _ _ a).trans (hpull_apply a)
  have hψ_state : ψ ∈ TauCeti.stateSpace (B ⧸ I) := by
    refine TauCeti.mem_stateSpace_iff.2 ⟨fun x hx => ?_, ?_⟩
    · obtain ⟨y, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx
      obtain ⟨a, rfl⟩ := TwoSidedIdeal.Quotient.mkStarAlgHom_surjective I y
      have heq : ψ (star (TwoSidedIdeal.Quotient.mkStarAlgHom I a) *
          TwoSidedIdeal.Quotient.mkStarAlgHom I a) = φ (star a * a) := by
        rw [← map_star, ← map_mul]
        exact hpull_apply (star a * a)
      exact heq.symm ▸ TauCeti.map_nonneg_of_mem_stateSpace hφ (star_mul_self_nonneg a)
    · let ψ_toCLM : (B ⧸ I) →L[ℂ] ℂ := WeakDual.toStrongDual ψ
      let φ_toCLM : B →L[ℂ] ℂ := WeakDual.toStrongDual φ
      apply le_antisymm
      · exact ψ_toCLM.opNorm_le_bound zero_le_one fun x => hbound x
      · rw [← (TauCeti.norm_toStrongDual_of_mem_stateSpace hφ : ‖φ_toCLM‖ = 1)]
        refine φ_toCLM.opNorm_le_bound (norm_nonneg _) fun a => ?_
        have hval : φ_toCLM a = ψ_toCLM (TwoSidedIdeal.Quotient.mk I a) := by
          rw [← TwoSidedIdeal.Quotient.mkStarAlgHom_apply]
          exact (hpull_apply a).symm
        rw [hval]
        exact (ψ_toCLM.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (TwoSidedIdeal.Quotient.norm_mk_le I a) (norm_nonneg _))
  refine ⟨ψ, ⟨hψ_state, hpull⟩, ?_⟩
  rintro ψ' ⟨_, hpull'⟩
  refine DFunLike.ext _ _ fun x => ?_
  obtain ⟨a, rfl⟩ := TwoSidedIdeal.Quotient.mkStarAlgHom_surjective I x
  have h1 : ψ' (TwoSidedIdeal.Quotient.mkStarAlgHom I a) = φ a :=
    (TauCeti.pullbackFunctional_apply _ _ a).symm.trans (DFunLike.congr_fun hpull' a)
  exact h1.trans (hpull_apply a).symm

variable {X A : Type*} [TopologicalSpace X] [CStarAlgebra A]

/-- **Proposition `THEOREM:MAXIMISING-QUOTIENT` (quotient factorization on `C₀(X, A)`).**
For any element `b : C₀(X, A)` and any state `φ ∈ TauCeti.stateSpace C₀(X, A)` satisfying
`‖φ b‖ = ‖b‖`, `φ` factors uniquely through a state `ψ` on the quotient C⋆-algebra
`C₀(X, A) ⧸ vanishingIdeal (maximisingSet b)`. -/
theorem state_factors_through_maximisingQuotient
    [PartialOrder A] [StarOrderedRing A]
    [PartialOrder C₀(X, A)] [StarOrderedRing C₀(X, A)]
    (b : C₀(X, A))
    [PartialOrder (C₀(X, A) ⧸ vanishingIdeal (A := A) (maximisingSet b))]
    [StarOrderedRing (C₀(X, A) ⧸ vanishingIdeal (A := A) (maximisingSet b))]
    {φ : WeakDual ℂ C₀(X, A)} (hφ : φ ∈ TauCeti.stateSpace C₀(X, A)) (hb : ‖φ b‖ = ‖b‖) :
    ∃! ψ ∈ TauCeti.stateSpace (C₀(X, A) ⧸ vanishingIdeal (A := A) (maximisingSet b)),
      TauCeti.pullbackFunctional C₀(X, A)
        (TwoSidedIdeal.Quotient.mkStarAlgHom (vanishingIdeal (A := A) (maximisingSet b))) ψ =
        φ :=
  existsUnique_state_lift_of_vanish (vanishingIdeal (A := A) (maximisingSet b)) hφ
    fun _ hf => state_vanishes_on_nonMaximising_of_norm_eq hφ b hb hf

/-- Restriction `⋆`-homomorphism `C₀(X, A) →⋆ₙₐ[ℂ] C(maximisingSet b, A)` onto the compact
maximising locus. -/
@[expose] noncomputable def restrictToMaximisingSet (b : C₀(X, A)) :
    C₀(X, A) →⋆ₙₐ[ℂ] C(maximisingSet b, A) where
  toFun f := f.toContinuousMap.comp ⟨Subtype.val, continuous_subtype_val⟩
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

@[simp]
theorem restrictToMaximisingSet_apply (b : C₀(X, A))
    (f : C₀(X, A)) (x : maximisingSet b) :
    restrictToMaximisingSet b f x = f x.1 :=
  rfl

/-- The kernel of `restrictToMaximisingSet b` is `vanishingIdeal (maximisingSet b)`. -/
@[simp]
theorem ker_restrictToMaximisingSet (b : C₀(X, A)) :
    TwoSidedIdeal.ker (restrictToMaximisingSet b) = vanishingIdeal (A := A) (maximisingSet b) := by
  ext f
  rw [TwoSidedIdeal.mem_ker (f := restrictToMaximisingSet b), mem_vanishingIdeal,
    ContinuousMap.ext_iff]
  simp

/-- Every continuous function on a compact subset `K` of a locally compact Hausdorff space `X`
can be uniformly approximated by restrictions of elements of `C₀(X, A)`. -/
private lemma exists_approx_restrict_of_isCompact [LocallyCompactSpace X] [T2Space X]
    {K : Set X} (hK : IsCompact K) [CompactSpace K] (g : C(K, A)) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : C₀(X, A),
      ‖f.toContinuousMap.comp ⟨Subtype.val, continuous_subtype_val⟩ - g‖ < ε := by
  have hopen_ball : ∀ x : K,
      ∃ U : Set X, IsOpen U ∧ Subtype.val ⁻¹' U = g ⁻¹' Metric.ball (g x) ε := fun x =>
    isOpen_induced_iff.mp (Metric.isOpen_ball.preimage (map_continuous g))
  choose U hU_open hU_eq using hopen_ball
  have hK_cov : K ⊆ ⋃ x : K, U x := by
    intro y hy
    refine Set.mem_iUnion.mpr ⟨⟨y, hy⟩, ?_⟩
    have hmem : (⟨y, hy⟩ : K) ∈ Subtype.val ⁻¹' U ⟨y, hy⟩ := by
      rw [hU_eq]
      simpa using hε
    exact hmem
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hU_open hK_cov
  let n : ℕ := t.card
  let pts : Fin n → K := fun i => (t.equivFin.symm i).1
  let s : Fin n → Set X := fun i => U (pts i)
  have hs : ∀ i : Fin n, IsOpen (s i) := fun i => hU_open (pts i)
  have hst : K ⊆ ⋃ i : Fin n, s i := by
    intro y hy
    obtain ⟨x, hx_mem, hy_U⟩ := Set.mem_iUnion₂.mp (ht hy)
    refine Set.mem_iUnion.mpr ⟨t.equivFin ⟨x, hx_mem⟩, ?_⟩
    simpa [s, pts] using hy_U
  obtain ⟨φ, hsupp, hsum, hIcc, hcp⟩ :=
    exists_continuous_sum_one_of_isOpen_isCompact hs hK hst
  let term : Fin n → C₀(X, A) := fun i =>
    { toFun := fun x => ((φ i x : ℝ) : ℂ) • g (pts i)
      continuous_toFun :=
        (Complex.continuous_ofReal.comp (map_continuous (φ i))).smul continuous_const
      zero_at_infty' := by
        refine Filter.tendsto_def.mpr fun W hW =>
          Filter.mem_cocompact.mpr ⟨tsupport (φ i), hcp i, fun x hx => ?_⟩
        have hzero : φ i x = 0 := by
          by_contra hne
          exact hx (subset_tsupport (φ i) hne)
        simp only [Set.mem_preimage, hzero, Complex.ofReal_zero, zero_smul]
        exact mem_of_mem_nhds hW }
  let f : C₀(X, A) := ∑ i : Fin n, term i
  let rf : C(K, A) := f.toContinuousMap.comp ⟨Subtype.val, continuous_subtype_val⟩
  refine ⟨f, ?_⟩
  rw [ContinuousMap.norm_lt_iff _ hε]
  intro y
  have hsum_y : ∑ i : Fin n, φ i y.1 = 1 := by
    have h := hsum y.2
    simpa [ContinuousMap.coe_sum, Finset.sum_apply] using h
  have hsum_eval : ∀ x : X, f x = ∑ i : Fin n, term i x := by
    intro x
    dsimp only [f]
    induction (Finset.univ : Finset (Fin n)) using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      simp only [Finset.sum_cons, add_apply, ih]
  have heval : (rf - g) y = ∑ i : Fin n, ((φ i y.1 : ℝ) : ℂ) • (g (pts i) - g y) := by
    have hg_eq : g y = ∑ i : Fin n, ((φ i y.1 : ℝ) : ℂ) • g y := by
      rw [← Finset.sum_smul, ← Complex.ofReal_sum, hsum_y, Complex.ofReal_one, one_smul]
    have hcomp : rf y = f y.1 := rfl
    rw [ContinuousMap.sub_apply, hcomp, hsum_eval y.1]
    conv_lhs => rw [hg_eq]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [term, ZeroAtInftyContinuousMap.coe_mk, smul_sub]
  rw [heval]
  have hnorm_sum :
      ‖∑ i : Fin n, ((φ i y.1 : ℝ) : ℂ) • (g (pts i) - g y)‖ ≤
        ∑ i : Fin n, φ i y.1 * ‖g (pts i) - g y‖ := by
    refine (norm_sum_le _ _).trans_eq ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hIcc i y.1).1]
  have hle_each : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      φ i y.1 * ‖g (pts i) - g y‖ ≤ φ i y.1 * ε := by
    intro i _
    by_cases hφ0 : φ i y.1 = 0
    · simp [hφ0]
    · have hy_s : y.1 ∈ s i := hsupp i (subset_tsupport (φ i) hφ0)
      have hy_ball : y ∈ g ⁻¹' Metric.ball (g (pts i)) ε := by
        rw [← hU_eq (pts i)]
        exact hy_s
      have hdist : ‖g (pts i) - g y‖ < ε := by
        simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hy_ball
      exact mul_le_mul_of_nonneg_left hdist.le (hIcc i y.1).1
  have hex_lt : ∃ i ∈ (Finset.univ : Finset (Fin n)),
      φ i y.1 * ‖g (pts i) - g y‖ < φ i y.1 * ε := by
    have hne : ∃ i : Fin n, φ i y.1 ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 : ∑ i : Fin n, φ i y.1 = 0 := Finset.sum_eq_zero fun i _ => hall i
      linarith
    obtain ⟨i, hi⟩ := hne
    have hpos : 0 < φ i y.1 := lt_of_le_of_ne (hIcc i y.1).1 (Ne.symm hi)
    have hy_s : y.1 ∈ s i := hsupp i (subset_tsupport (φ i) hi)
    have hy_ball : y ∈ g ⁻¹' Metric.ball (g (pts i)) ε := by
      rw [← hU_eq (pts i)]
      exact hy_s
    have hdist : ‖g (pts i) - g y‖ < ε := by
      simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hy_ball
    exact ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_left hdist hpos⟩
  have hlt : ∑ i : Fin n, φ i y.1 * ‖g (pts i) - g y‖ < ∑ i : Fin n, φ i y.1 * ε :=
    Finset.sum_lt_sum hle_each hex_lt
  have hrhs : ∑ i : Fin n, φ i y.1 * ε = ε := by
    rw [← Finset.sum_mul, hsum_y, one_mul]
  exact hnorm_sum.trans_lt (hrhs ▸ hlt)

/-- **Proposition `THEOREM:MAXIMISING-QUOTIENT` (exactness / surjectivity of restriction).**
On a locally compact Hausdorff space `X`, for any nonzero `b : C₀(X, A)`, the restriction
`⋆`-homomorphism `C₀(X, A) →⋆ₙₐ[ℂ] C(maximisingSet b, A)` is surjective. Together with
`ker_restrictToMaximisingSet`, this witnesses exactness of
`0 → C₀(nonMaximisingSet b, A) → C₀(X, A) → C(maximisingSet b, A) → 0`. -/
theorem restrictToMaximisingSet_surjective [LocallyCompactSpace X] [T2Space X]
    (b : C₀(X, A)) (hb_ne : b ≠ 0) [CompactSpace (maximisingSet b)] :
    Function.Surjective (restrictToMaximisingSet b) := by
  refine (restrictToMaximisingSet b).surjective_of_denseRange ?_
  rw [Metric.denseRange_iff]
  intro g ε hε
  obtain ⟨f, hf⟩ :=
    exists_approx_restrict_of_isCompact (isCompact_maximisingSet_of_ne_zero b hb_ne) g hε
  refine ⟨f, ?_⟩
  rw [dist_eq_norm, norm_sub_rev]
  exact hf

/-- The induced `⋆`-algebra isomorphism
`C₀(X, A) ⧸ vanishingIdeal (maximisingSet b) ≃⋆ₐ[ℂ] C(maximisingSet b, A)`. -/
noncomputable def maximisingQuotientStarAlgEquiv [LocallyCompactSpace X] [T2Space X]
    (b : C₀(X, A)) (hb_ne : b ≠ 0) [CompactSpace (maximisingSet b)] :
    (C₀(X, A) ⧸ vanishingIdeal (A := A) (maximisingSet b)) ≃⋆ₐ[ℂ] C(maximisingSet b, A) :=
  (TwoSidedIdeal.Quotient.quotStarAlgEquivOfEq (ker_restrictToMaximisingSet b).symm).trans
    (NonUnitalStarAlgHom.quotientKerEquivOfSurjective (restrictToMaximisingSet_surjective b hb_ne))

@[simp]
theorem maximisingQuotientStarAlgEquiv_mk [LocallyCompactSpace X] [T2Space X]
    (b : C₀(X, A)) (hb_ne : b ≠ 0) [CompactSpace (maximisingSet b)] (f : C₀(X, A)) :
    maximisingQuotientStarAlgEquiv b hb_ne
        (TwoSidedIdeal.Quotient.mk (vanishingIdeal (A := A) (maximisingSet b)) f) =
      restrictToMaximisingSet b f := by
  simp only [maximisingQuotientStarAlgEquiv, StarAlgEquiv.trans_apply,
    TwoSidedIdeal.Quotient.quotStarAlgEquivOfEq_mk,
    NonUnitalStarAlgHom.quotientKerEquivOfSurjective_mk]

@[simp]
theorem maximisingQuotientStarAlgEquiv_symm_restrict [LocallyCompactSpace X] [T2Space X]
    (b : C₀(X, A)) (hb_ne : b ≠ 0) [CompactSpace (maximisingSet b)] (f : C₀(X, A)) :
    (maximisingQuotientStarAlgEquiv b hb_ne).symm (restrictToMaximisingSet b f) =
      TwoSidedIdeal.Quotient.mk (vanishingIdeal (A := A) (maximisingSet b)) f := by
  rw [← maximisingQuotientStarAlgEquiv_mk b hb_ne f, StarAlgEquiv.symm_apply_apply]

private lemma pullback_starAlgEquiv_mem_stateSpace {B₁ B₂ : Type*}
    [NonUnitalCStarAlgebra B₁] [PartialOrder B₁] [StarOrderedRing B₁]
    [NonUnitalCStarAlgebra B₂] [PartialOrder B₂] [StarOrderedRing B₂]
    (e : B₁ ≃⋆ₐ[ℂ] B₂) {ψ : WeakDual ℂ B₂} (hψ : ψ ∈ TauCeti.stateSpace B₂) :
    TauCeti.pullbackFunctional B₁ e.toNonUnitalStarAlgHom ψ ∈ TauCeti.stateSpace B₁ :=
  TauCeti.mapsTo_pullbackFunctional_stateSpace_of_surjective
    e.toNonUnitalStarAlgHom e.surjective hψ

/-- **Proposition `THEOREM:MAXIMISING-QUOTIENT` (unique restriction factorization).**
On a locally compact Hausdorff space `X`, for any nonzero `b : C₀(X, A)` and any state
`φ ∈ TauCeti.stateSpace C₀(X, A)` satisfying `‖φ b‖ = ‖b‖`, `φ` factors uniquely through a state
`Ψ ∈ TauCeti.stateSpace C(maximisingSet b, A)` along `restrictToMaximisingSet b`. -/
theorem state_factors_through_maximisingRestriction [LocallyCompactSpace X] [T2Space X]
    [PartialOrder A] [StarOrderedRing A]
    [PartialOrder C₀(X, A)] [StarOrderedRing C₀(X, A)]
    (b : C₀(X, A)) (hb_ne : b ≠ 0)
    [CompactSpace (maximisingSet b)]
    [PartialOrder C(maximisingSet b, A)] [StarOrderedRing C(maximisingSet b, A)]
    {φ : WeakDual ℂ C₀(X, A)} (hφ : φ ∈ TauCeti.stateSpace C₀(X, A)) (hb : ‖φ b‖ = ‖b‖) :
    ∃! Ψ ∈ TauCeti.stateSpace C(maximisingSet b, A),
      TauCeti.pullbackFunctional C₀(X, A) (restrictToMaximisingSet b) Ψ = φ := by
  let I := vanishingIdeal (A := A) (maximisingSet b)
  let _ : PartialOrder (C₀(X, A) ⧸ I) := CStarAlgebra.spectralOrder _
  have _ : StarOrderedRing (C₀(X, A) ⧸ I) := CStarAlgebra.spectralOrderedRing _
  obtain ⟨ψ, ⟨hψ_state, hψ_pull⟩, _⟩ := state_factors_through_maximisingQuotient b hφ hb
  let e := maximisingQuotientStarAlgEquiv b hb_ne
  let Ψ : WeakDual ℂ C(maximisingSet b, A) :=
    TauCeti.pullbackFunctional C(maximisingSet b, A) e.symm.toNonUnitalStarAlgHom ψ
  have hΨ_state : Ψ ∈ TauCeti.stateSpace C(maximisingSet b, A) :=
    pullback_starAlgEquiv_mem_stateSpace e.symm hψ_state
  have hΨ_pull : TauCeti.pullbackFunctional C₀(X, A) (restrictToMaximisingSet b) Ψ = φ := by
    refine DFunLike.ext _ _ fun f => ?_
    rw [TauCeti.pullbackFunctional_apply]
    have h1 : Ψ (restrictToMaximisingSet b f) =
        ψ (e.symm.toNonUnitalStarAlgHom (restrictToMaximisingSet b f)) :=
      @TauCeti.pullbackFunctional_apply _ _ _ _ _ _ _ _ _ _ _ _
        e.symm.toNonUnitalStarAlgHom ψ (restrictToMaximisingSet b f)
    have h2 : e.symm.toNonUnitalStarAlgHom (restrictToMaximisingSet b f) =
        e.symm (restrictToMaximisingSet b f) := rfl
    rw [h1, h2, maximisingQuotientStarAlgEquiv_symm_restrict b hb_ne f,
      ← TwoSidedIdeal.Quotient.mkStarAlgHom_apply]
    exact (TauCeti.pullbackFunctional_apply _ _ f).symm.trans (DFunLike.congr_fun hψ_pull f)
  refine ⟨Ψ, ⟨hΨ_state, hΨ_pull⟩, ?_⟩
  rintro Ψ' ⟨_, hΨ'_pull⟩
  refine DFunLike.ext _ _ fun g => ?_
  obtain ⟨f, rfl⟩ := restrictToMaximisingSet_surjective b hb_ne g
  have h1 : Ψ' (restrictToMaximisingSet b f) = φ f :=
    (TauCeti.pullbackFunctional_apply _ _ f).symm.trans (DFunLike.congr_fun hΨ'_pull f)
  have h2 : Ψ (restrictToMaximisingSet b f) = φ f :=
    (TauCeti.pullbackFunctional_apply _ _ f).symm.trans (DFunLike.congr_fun hΨ_pull f)
  exact h1.trans h2.symm

end QuotientAndRestriction

section CompactDomain

variable {X A : Type*} [TopologicalSpace X] [CStarAlgebra A]

/-- The norm-maximising locus `{x : X | ‖b x‖ = ‖b‖}` for `b : C(X, A)` on compact `X`. -/
def compactMaximisingSet [CompactSpace X] (b : C(X, A)) : Set X :=
  {x : X | ‖b x‖ = ‖b‖}

/-- The two-sided ideal of functions in `C(X, A)` vanishing on `S : Set X`. -/
def compactVanishingIdeal (S : Set X) : TwoSidedIdeal C(X, A) :=
  TwoSidedIdeal.mk' {f : C(X, A) | ∀ x ∈ S, f x = 0}
    (fun _ _ => rfl)
    (fun hf hg x hx => by simp [hf x hx, hg x hx])
    (fun hf x hx => by simp [hf x hx])
    (fun hf x hx => by simp [hf x hx])
    (fun hf x hx => by simp [hf x hx])

@[simp]
theorem mem_compactVanishingIdeal {S : Set X} {f : C(X, A)} :
    f ∈ compactVanishingIdeal (A := A) S ↔ ∀ x ∈ S, f x = 0 :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ f

/-- The vanishing ideal `compactVanishingIdeal S` is closed in `C(X, A)`. -/
instance isClosed_compactVanishingIdeal (S : Set X) :
    IsClosed (compactVanishingIdeal (A := A) S : Set C(X, A)) := by
  have hset : (compactVanishingIdeal (A := A) S : Set C(X, A)) =
      ⋂ x ∈ S, {f : C(X, A) | f x = 0} := by
    ext f; simp
  rw [hset]
  exact isClosed_biInter fun x _ => isClosed_eq (continuous_eval_const x) continuous_const

/-- Canonical `⋆`-isomorphism `C(X, A) ≃⋆ₐ[ℂ] C₀(X, A)` when `X` is compact. -/
private noncomputable def continuousMapStarAlgEquivZeroAtInfty [CompactSpace X] :
    C(X, A) ≃⋆ₐ[ℂ] C₀(X, A) where
  toEquiv := ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

private lemma norm_liftZeroAtInfty [CompactSpace X] (f : C(X, A)) :
    ‖ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty f‖ = ‖f‖ := by
  apply le_antisymm
  · exact norm_le_of_pointwise (norm_nonneg _) fun x => ContinuousMap.norm_coe_le_norm f x
  · rw [ContinuousMap.norm_le f (norm_nonneg _)]
    intro x
    exact BoundedContinuousFunction.norm_coe_le_norm
      (ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty f).toBCF x

/-- **Compact-domain Proposition `THEOREM:MAXIMISING-QUOTIENT` (vanishing on non-maximising).**
For compact `X`, any state `φ ∈ TauCeti.stateSpace C(X, A)` attaining `‖φ b‖ = ‖b‖` vanishes on
`compactVanishingIdeal (compactMaximisingSet b)`. -/
theorem state_vanishes_on_nonMaximising_compact [CompactSpace X]
    [PartialOrder A] [StarOrderedRing A]
    [PartialOrder C(X, A)] [StarOrderedRing C(X, A)]
    {φ : WeakDual ℂ C(X, A)}
    (hφ : φ ∈ TauCeti.stateSpace C(X, A)) (b : C(X, A)) (hb : ‖φ b‖ = ‖b‖)
    {f : C(X, A)} (hf : f ∈ compactVanishingIdeal (A := A) (compactMaximisingSet b)) :
    φ f = 0 := by
  let _ : PartialOrder C₀(X, A) := CStarAlgebra.spectralOrder _
  have _ : StarOrderedRing C₀(X, A) := CStarAlgebra.spectralOrderedRing _
  let e := continuousMapStarAlgEquivZeroAtInfty (X := X) (A := A)
  let φ₀ : WeakDual ℂ C₀(X, A) := TauCeti.pullbackFunctional C₀(X, A) e.symm φ
  have hφ₀ : φ₀ ∈ TauCeti.stateSpace C₀(X, A) :=
    TauCeti.mapsTo_pullbackFunctional_stateSpace_of_surjective e.symm e.symm.surjective hφ
  have hb₀ : ‖φ₀ (e b)‖ = ‖e b‖ := by
    have heval : φ₀ (e b) = φ b := by
      rw [TauCeti.pullbackFunctional_apply, e.symm_apply_apply]
    rw [heval, hb]
    exact (norm_liftZeroAtInfty b).symm
  have hset : maximisingSet (e b) = compactMaximisingSet b := by
    ext x
    simp only [mem_maximisingSet_iff, compactMaximisingSet, Set.mem_ofPred_eq]
    rfl
  have hf₀ : e f ∈ vanishingIdeal (A := A) (maximisingSet (e b)) := by
    rw [hset, mem_vanishingIdeal]
    exact mem_compactVanishingIdeal.mp hf
  have hres := state_vanishes_on_nonMaximising_of_norm_eq hφ₀ (e b) hb₀ hf₀
  rw [TauCeti.pullbackFunctional_apply, e.symm_apply_apply] at hres
  exact hres

/-- **Compact-domain Proposition `THEOREM:MAXIMISING-QUOTIENT` (quotient factorization).**
For compact `X`, any state `φ ∈ TauCeti.stateSpace C(X, A)` attaining `‖φ b‖ = ‖b‖` factors
uniquely through a state on `C(X, A) ⧸ compactVanishingIdeal (compactMaximisingSet b)`. -/
theorem state_factors_through_maximisingQuotient_compact [CompactSpace X]
    [PartialOrder A] [StarOrderedRing A]
    [PartialOrder C(X, A)] [StarOrderedRing C(X, A)]
    (b : C(X, A))
    [PartialOrder (C(X, A) ⧸ compactVanishingIdeal (A := A) (compactMaximisingSet b))]
    [StarOrderedRing (C(X, A) ⧸ compactVanishingIdeal (A := A) (compactMaximisingSet b))]
    {φ : WeakDual ℂ C(X, A)} (hφ : φ ∈ TauCeti.stateSpace C(X, A)) (hb : ‖φ b‖ = ‖b‖) :
    ∃! ψ ∈
        TauCeti.stateSpace (C(X, A) ⧸ compactVanishingIdeal (A := A) (compactMaximisingSet b)),
      TauCeti.pullbackFunctional C(X, A)
        (TwoSidedIdeal.Quotient.mkStarAlgHom
          (compactVanishingIdeal (A := A) (compactMaximisingSet b))) ψ = φ :=
  existsUnique_state_lift_of_vanish (compactVanishingIdeal (A := A) (compactMaximisingSet b)) hφ
    fun _ hf => state_vanishes_on_nonMaximising_compact hφ b hb hf

end CompactDomain

end Papers.arxiv_2302_08475
