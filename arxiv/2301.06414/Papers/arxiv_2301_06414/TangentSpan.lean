module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Conrad Crowley, Marco Vitturi,
   "A conditional bound on sphere tangencies in all dimensions", arXiv:2301.06414,
   https://arxiv.org/abs/2301.06414v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_06414.SphereLifting
public import Papers.arxiv_2301_06414.SphereNullstellensatz

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Lifted Variety Injectivity, Tangency-to-Incidence, and Vertical Tangent Span

Formalizes injectivity of the lifted sphere map $\sigma \mapsto \beta[\sigma]$, the
tangency-to-incidence correspondence and pseudoline intersection property in $\mathbb{R}^{2n-1}$,
and the vertical tangent-space span lemma from Sections 2 and 3.2 of Conrad Crowley and Marco
Vitturi, *A conditional bound on sphere tangencies in all dimensions* (`arXiv:2301.06414`).

## Main declarations

* **Injectivity of lifted varieties**: `beta_injective`, `betaLift_injective`.
* **Tangency-to-incidence correspondence and pseudoline property**:
  `joinXY_mem_betaLift_inter_of_areTangentAt`, `areTangentAt_of_mem_betaLift_inter`,
  `subsingleton_inter_betaLift`, `subsingleton_inter_beta`, `liftedFinset`, `liftedFinset_def`,
  `mem_liftedFinset_iff`, `liftedFinset_mono`, `card_liftedFinset`, `liftedIncidencePairs`,
  `liftedIncidencePairs_def`, `mem_liftedIncidencePairs_iff`, `liftedIncidencePairs_mono`,
  `card_tangentPairs_eq_card_liftedIncidencePairs`, `eq_of_areTangentAt_of_noThreeMutuallyTangent`,
  `tangencyPoint`, `tangencyPoint_def`, `tangencyPoint_spec`, `tangencyPoint_eq_of_areTangentAt`,
  `injOn_tangencyPoint_of_noThreeMutuallyTangent`, `tangencyPoint_mem_left`,
  `tangencyPoint_mem_right`.
* **Tangent-space span and vertical partial-derivative vanishing**:
  `tangentSpaceBeta`, `tangentSpaceBeta_def`, `tangentSpaceBeta_eq_ker`,
  `vertical_mem_sup_tangentSpaceBeta`, `eval_pderiv_yIdx_eq_zero_of_beta_subset_zeroLocus`.
-/

public section

namespace Papers.arxiv_2301_06414

open EuclideanGeometry EuclideanGeometry.Sphere MvPolynomial
open scoped ContDiff Manifold RealInnerProductSpace

/-! ### Injectivity of lifted sphere varieties -/

section LiftedInjectivity

variable {n : ℕ}

private lemma totalDegree_X_sub_C_le {σ : Type*} (k : σ) (c : ℝ) :
    (X k - C c : MvPolynomial σ ℝ).totalDegree ≤ 1 :=
  (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_X]) (by rw [totalDegree_C]; omega))

/-- In dimension `2 ≤ n`, distinct spheres of positive radius have distinct lifted varieties. -/
theorem beta_injective (hn : 2 ≤ n) {σ₁ σ₂ : Sphere (EuclideanSpace ℝ (Fin n))}
    (h₁ : 0 < σ₁.radius) (h₂ : 0 < σ₂.radius)
    (heq : beta (by omega) σ₁ = beta (by omega) σ₂) :
    σ₁ = σ₂ := by
  have hn1 : 1 ≤ n := by omega
  let lin : MvPolynomial (Fin n) ℝ := X ⟨n - 1, by omega⟩ - C (σ₁.center ⟨n - 1, by omega⟩)
  have hvan : ∀ x ∈ σ₁, eval (fun i ↦ x i) (spherePoly σ₂ * lin) = 0 := fun x hx ↦ by
    rw [map_mul]
    by_cases hlast : x ⟨n - 1, by omega⟩ = σ₁.center ⟨n - 1, by omega⟩
    · have hlin : eval (fun i ↦ x i) lin = 0 := by simp [lin, hlast]
      rw [hlin, mul_zero]
    · let y : Fin (n - 1) → ℝ := fun j ↦
        (x ⟨j.1, by omega⟩ - σ₁.center ⟨j.1, by omega⟩) /
          (x ⟨n - 1, by omega⟩ - σ₁.center ⟨n - 1, by omega⟩)
      let z : Fin (2 * n - 1) → ℝ := joinXY hn1 (fun i ↦ x i) y
      have hz₁ : z ∈ betaLift hn1 σ₁ := by
        rw [mem_betaLift_iff hn1 h₁]
        refine ⟨by simpa [z] using hx, ?_, fun j ↦ by simp [z, y]⟩
        simpa [z] using hlast
      have hz₂ : z ∈ betaLift hn1 σ₂ :=
        betaLift_eq_beta hn1 h₂ ▸ (heq ▸ betaLift_subset_beta hn1 σ₁ hz₁)
      have hx₂ : x ∈ σ₂ := by
        have h := (mem_betaLift_iff hn1 h₂ z).mp hz₂ |>.1
        simpa [z] using h
      have hs : eval (fun i ↦ x i) (spherePoly σ₂) = 0 :=
        (mem_sphere_iff_eval_spherePoly_eq_zero h₂.le).mp hx₂
      rw [hs, zero_mul]
  have hdvd : spherePoly σ₁ ∣ spherePoly σ₂ * lin := spherePoly_dvd_of_subset_zeroLocus hn h₁ hvan
  have hirr₁ : Irreducible (spherePoly σ₁) := irreducible_spherePoly hn h₁
  rcases (UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr₁).dvd_or_dvd hdvd with
    ⟨q, hq⟩ | ⟨q, hq⟩
  · have hirr₂ : Irreducible (spherePoly σ₂) := irreducible_spherePoly hn h₂
    have hq_unit : IsUnit q := (hirr₂.isUnit_or_isUnit hq).resolve_left hirr₁.not_isUnit
    by_contra hne
    exact spherePoly_not_associated_of_ne hn1 h₁ h₂ hne ⟨hq_unit.unit, hq.symm⟩
  · have hlin_nz : lin ≠ 0 := fun h0 ↦ by
      have hev := congrArg (eval fun _ ↦ σ₁.center ⟨n - 1, by omega⟩ + 1) h0
      simp [lin] at hev
    have hq_nz : q ≠ 0 := right_ne_zero_of_mul (hq ▸ hlin_nz)
    have hdeg := totalDegree_mul_of_isDomain (spherePoly_ne_zero hn1 σ₁) hq_nz
    rw [← hq, totalDegree_spherePoly hn1 σ₁] at hdeg
    have hdeg_lin : lin.totalDegree ≤ 1 := totalDegree_X_sub_C_le _ _
    omega

/-- In dimension `2 ≤ n`, distinct spheres of positive radius have distinct `betaLift` sets. -/
theorem betaLift_injective (hn : 2 ≤ n) {σ₁ σ₂ : Sphere (EuclideanSpace ℝ (Fin n))}
    (h₁ : 0 < σ₁.radius) (h₂ : 0 < σ₂.radius)
    (heq : betaLift (by omega) σ₁ = betaLift (by omega) σ₂) :
    σ₁ = σ₂ := by
  have hn1 : 1 ≤ n := by omega
  rw [betaLift_eq_beta hn1 h₁, betaLift_eq_beta hn1 h₂] at heq
  exact beta_injective hn h₁ h₂ heq

end LiftedInjectivity

/-! ### Tangency-to-incidence correspondence and pseudoline property -/

section TangencyToIncidence

variable {n : ℕ}

/-- Forward lifting of a tangency point avoiding both equators into `betaLift hn σ₁ ∩ betaLift
hn σ₂`. -/
theorem joinXY_mem_betaLift_inter_of_areTangentAt (hn : 1 ≤ n)
    {σ₁ σ₂ : Sphere (EuclideanSpace ℝ (Fin n))} (h₁ : 0 < σ₁.radius) (h₂ : 0 < σ₂.radius)
    {x : EuclideanSpace ℝ (Fin n)} (htan : AreTangentAt σ₁ σ₂ x)
    (hx₁ : x ⟨n - 1, by omega⟩ ≠ σ₁.center ⟨n - 1, by omega⟩)
    (hx₂ : x ⟨n - 1, by omega⟩ ≠ σ₂.center ⟨n - 1, by omega⟩) :
    joinXY hn (fun i ↦ x i) (fun j ↦ (x ⟨j.1, by omega⟩ - σ₁.center ⟨j.1, by omega⟩) /
        (x ⟨n - 1, by omega⟩ - σ₁.center ⟨n - 1, by omega⟩)) ∈
      betaLift hn σ₁ ∩ betaLift hn σ₂ := by
  rcases (areTangentAt_iff.mp htan) with ⟨hm₁, hm₂, lam, hlam, hdiff⟩
  refine ⟨(mem_betaLift_iff hn h₁ _).mpr ⟨by simpa using hm₁, by simpa using hx₁, ?_⟩,
    (mem_betaLift_iff hn h₂ _).mpr ⟨by simpa using hm₂, by simpa using hx₂, fun j ↦ ?_⟩⟩
  · intro j; simp
  · have hcomp (i : Fin n) : x i - σ₂.center i = lam * (x i - σ₁.center i) := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hdiff
    simp only [splitY_joinXY, splitX_joinXY]
    rw [hcomp ⟨j.1, by omega⟩, hcomp ⟨n - 1, by omega⟩, mul_div_mul_left _ _ hlam]

/-- Backward projection: every point of `betaLift hn σ₁ ∩ betaLift hn σ₂` projects to a tangency
point of `σ₁` and `σ₂`. -/
theorem areTangentAt_of_mem_betaLift_inter (hn : 1 ≤ n)
    {σ₁ σ₂ : Sphere (EuclideanSpace ℝ (Fin n))} (h₁ : 0 < σ₁.radius) (h₂ : 0 < σ₂.radius)
    {z : Fin (2 * n - 1) → ℝ} (hz : z ∈ betaLift hn σ₁ ∩ betaLift hn σ₂) :
    AreTangentAt σ₁ σ₂ (WithLp.toLp 2 (splitX hn z)) := by
  rcases (mem_betaLift_iff hn h₁ z).mp hz.1 with ⟨hm₁, hne₁, hy₁⟩
  rcases (mem_betaLift_iff hn h₂ z).mp hz.2 with ⟨hm₂, hne₂, hy₂⟩
  simp only [splitX_apply] at hy₁ hy₂
  let d₁ : ℝ := z (xIdx hn ⟨n - 1, by omega⟩) - σ₁.center ⟨n - 1, by omega⟩
  let d₂ : ℝ := z (xIdx hn ⟨n - 1, by omega⟩) - σ₂.center ⟨n - 1, by omega⟩
  have hd₁ : d₁ ≠ 0 := sub_ne_zero.mpr hne₁
  have hd₂ : d₂ ≠ 0 := sub_ne_zero.mpr hne₂
  refine areTangentAt_iff.mpr ⟨hm₁, hm₂, d₂ / d₁, div_ne_zero hd₂ hd₁, ?_⟩
  ext i
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, splitX_apply]
  by_cases hi : i.1 < n - 1
  · let j : Fin (n - 1) := ⟨i.1, hi⟩
    have hij : (⟨j.1, by omega⟩ : Fin n) = i := Fin.ext rfl
    have heq₁ : z (xIdx hn i) - σ₁.center i = d₁ * splitY hn z j := by
      rw [← hij, hy₁ j, mul_div_cancel₀ _ hd₁]
    have heq₂ : z (xIdx hn i) - σ₂.center i = d₂ * splitY hn z j := by
      rw [← hij, hy₂ j, mul_div_cancel₀ _ hd₂]
    rw [heq₁, heq₂, ← mul_assoc, div_mul_cancel₀ _ hd₁]
  · have hieq : i = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hieq]; change d₂ = (d₂ / d₁) * d₁; rw [div_mul_cancel₀ _ hd₁]

/-- **Pseudoline property**: the lifts `betaLift hn σ₁` and `betaLift hn σ₂` of two distinct
positive-radius spheres intersect in at most one point. -/
theorem subsingleton_inter_betaLift (hn : 1 ≤ n)
    {σ₁ σ₂ : Sphere (EuclideanSpace ℝ (Fin n))} (hne : σ₁ ≠ σ₂)
    (h₁ : 0 < σ₁.radius) (h₂ : 0 < σ₂.radius) :
    (betaLift hn σ₁ ∩ betaLift hn σ₂).Subsingleton := by
  intro z₁ hz₁ z₂ hz₂
  have ht₁ := areTangentAt_of_mem_betaLift_inter hn h₁ h₂ hz₁
  have ht₂ := areTangentAt_of_mem_betaLift_inter hn h₁ h₂ hz₂
  have hxeq : WithLp.toLp 2 (splitX hn z₂) = WithLp.toLp 2 (splitX hn z₁) :=
    ht₁.eq_of_mem_inter hne h₁ h₂ (areTangentAt_iff.mp ht₂).1 (areTangentAt_iff.mp ht₂).2.1
  have hsx : splitX hn z₁ = splitX hn z₂ := by
    ext i; exact (congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hxeq).symm
  have hsy : splitY hn z₁ = splitY hn z₂ := by
    ext j
    rw [(mem_betaLift_iff hn h₁ z₁).mp hz₁.1 |>.2.2 j,
      (mem_betaLift_iff hn h₁ z₂).mp hz₂.1 |>.2.2 j, hsx]
  exact ext_splitXY hn hsx hsy

/-- For two distinct spheres of positive radius, `beta hn σ₁ ∩ beta hn σ₂` has at most one
point. -/
theorem subsingleton_inter_beta (hn : 1 ≤ n)
    {σ₁ σ₂ : Sphere (EuclideanSpace ℝ (Fin n))} (hne : σ₁ ≠ σ₂)
    (h₁ : 0 < σ₁.radius) (h₂ : 0 < σ₂.radius) :
    (beta hn σ₁ ∩ beta hn σ₂).Subsingleton := by
  rw [← betaLift_eq_beta hn h₁, ← betaLift_eq_beta hn h₂]
  exact subsingleton_inter_betaLift hn hne h₁ h₂

/-- The finite collection `β*[𝒞]` of lifted spheres in `ℝ^{2n-1}`. -/
noncomputable def liftedFinset (hn : 1 ≤ n)
    (𝒞 : Finset (Sphere (EuclideanSpace ℝ (Fin n)))) : Finset (Set (Fin (2 * n - 1) → ℝ)) := by
  classical exact 𝒞.image (betaLift hn)

/-- Definitional membership characterization of `Papers.arxiv_2301_06414.liftedFinset`. -/
theorem liftedFinset_def (hn : 1 ≤ n) (𝒞 : Finset (Sphere (EuclideanSpace ℝ (Fin n)))) :
    ∀ B, B ∈ liftedFinset hn 𝒞 ↔ ∃ σ ∈ 𝒞, betaLift hn σ = B := by
  classical intro B; simp [liftedFinset]

@[simp, grind =]
theorem mem_liftedFinset_iff (hn : 1 ≤ n) {𝒞 : Finset (Sphere (EuclideanSpace ℝ (Fin n)))}
    {B : Set (Fin (2 * n - 1) → ℝ)} :
    B ∈ liftedFinset hn 𝒞 ↔ ∃ σ ∈ 𝒞, betaLift hn σ = B :=
  liftedFinset_def hn 𝒞 B

/-- Monotonicity of `liftedFinset` under subcollections. -/
theorem liftedFinset_mono (hn : 1 ≤ n) {𝒟 𝒞 : Finset (Sphere (EuclideanSpace ℝ (Fin n)))}
    (hsub : 𝒟 ⊆ 𝒞) : liftedFinset hn 𝒟 ⊆ liftedFinset hn 𝒞 := by
  intro B hB
  obtain ⟨σ, hσ, rfl⟩ := (mem_liftedFinset_iff hn).mp hB
  exact (mem_liftedFinset_iff hn).mpr ⟨σ, hsub hσ, rfl⟩

/-- Cardinality of `liftedFinset hn 𝒞` matches `𝒞.card` for positive-radius spheres in `ℝⁿ`
(`2 ≤ n`). -/
theorem card_liftedFinset (hn : 2 ≤ n) {𝒞 : Finset (Sphere (EuclideanSpace ℝ (Fin n)))}
    (hpos : ∀ σ ∈ 𝒞, 0 < σ.radius) : (liftedFinset (by omega) 𝒞).card = 𝒞.card := by
  classical
  have hn1 : 1 ≤ n := by omega
  refine Finset.card_bij (fun σ _ ↦ betaLift hn1 σ) ?_ ?_ ?_ |>.symm
  · exact fun σ hσ ↦ mem_liftedFinset_iff hn1 |>.mpr ⟨σ, hσ, rfl⟩
  · intro σ₁ hσ₁ σ₂ hσ₂ heq
    exact betaLift_injective hn (hpos σ₁ hσ₁) (hpos σ₂ hσ₂) heq
  · intro B hB; obtain ⟨σ, hσ, rfl⟩ := (mem_liftedFinset_iff hn1).mp hB; exact ⟨σ, hσ, rfl⟩

/-- The finset `I(𝒞)` of ordered pairs `(β₁, β₂)` of distinct incident lifted varieties in
`liftedFinset hn 𝒞`. -/
noncomputable def liftedIncidencePairs (hn : 1 ≤ n)
    (𝒞 : Finset (Sphere (EuclideanSpace ℝ (Fin n)))) :
    Finset (Set (Fin (2 * n - 1) → ℝ) × Set (Fin (2 * n - 1) → ℝ)) := by
  classical
  exact (liftedFinset hn 𝒞 ×ˢ liftedFinset hn 𝒞).filter
    (fun p ↦ p.1 ≠ p.2 ∧ (p.1 ∩ p.2).Nonempty)

/-- Definitional membership characterization of
`Papers.arxiv_2301_06414.liftedIncidencePairs`. -/
theorem liftedIncidencePairs_def (hn : 1 ≤ n)
    (𝒞 : Finset (Sphere (EuclideanSpace ℝ (Fin n)))) :
    ∀ p, p ∈ liftedIncidencePairs hn 𝒞 ↔
      p.1 ∈ liftedFinset hn 𝒞 ∧ p.2 ∈ liftedFinset hn 𝒞 ∧ p.1 ≠ p.2 ∧
        (p.1 ∩ p.2).Nonempty := by
  classical intro p; rw [liftedIncidencePairs, Finset.mem_filter, Finset.mem_product]; tauto

@[simp, grind =]
theorem mem_liftedIncidencePairs_iff (hn : 1 ≤ n)
    {𝒞 : Finset (Sphere (EuclideanSpace ℝ (Fin n)))}
    {p : Set (Fin (2 * n - 1) → ℝ) × Set (Fin (2 * n - 1) → ℝ)} :
    p ∈ liftedIncidencePairs hn 𝒞 ↔
      p.1 ∈ liftedFinset hn 𝒞 ∧ p.2 ∈ liftedFinset hn 𝒞 ∧ p.1 ≠ p.2 ∧
        (p.1 ∩ p.2).Nonempty :=
  liftedIncidencePairs_def hn 𝒞 p

/-- Monotonicity of `liftedIncidencePairs` under subcollections. -/
theorem liftedIncidencePairs_mono (hn : 1 ≤ n)
    {𝒟 𝒞 : Finset (Sphere (EuclideanSpace ℝ (Fin n)))} (hsub : 𝒟 ⊆ 𝒞) :
    liftedIncidencePairs hn 𝒟 ⊆ liftedIncidencePairs hn 𝒞 := by
  intro p hp
  rw [mem_liftedIncidencePairs_iff hn] at hp ⊢
  exact ⟨liftedFinset_mono hn hsub hp.1, liftedFinset_mono hn hsub hp.2.1, hp.2.2⟩

/-- **Tangency-to-incidence correspondence**: in dimension `2 ≤ n`, for any finite collection `𝒞`
of positive-radius spheres whose tangency points avoid the equators `X_n = x_n^σ`, the number of
ordered tangent pairs in `𝒞` equals the number of incident pairs in `liftedFinset hn 𝒞`. -/
theorem card_tangentPairs_eq_card_liftedIncidencePairs (hn : 2 ≤ n)
    {𝒞 : Finset (Sphere (EuclideanSpace ℝ (Fin n)))} (hpos : ∀ σ ∈ 𝒞, 0 < σ.radius)
    (heq : ∀ σ₁ ∈ 𝒞, ∀ σ₂ ∈ 𝒞, σ₁ ≠ σ₂ → ∀ x, AreTangentAt σ₁ σ₂ x →
      x ⟨n - 1, by omega⟩ ≠ σ₁.center ⟨n - 1, by omega⟩ ∧
        x ⟨n - 1, by omega⟩ ≠ σ₂.center ⟨n - 1, by omega⟩) :
    (tangentPairs 𝒞).card = (liftedIncidencePairs (by omega) 𝒞).card := by
  have hn1 : 1 ≤ n := by omega
  refine Finset.card_bij (fun p _ ↦ (betaLift hn1 p.1, betaLift hn1 p.2)) ?_ ?_ ?_
  · intro ⟨σ₁, σ₂⟩ hp
    rw [mem_tangentPairs_iff] at hp
    rcases hp with ⟨hσ₁, hσ₂, htan⟩
    rcases (areTangent_iff.mp htan) with ⟨hne, x, hx⟩
    have h₁ := hpos σ₁ hσ₁; have h₂ := hpos σ₂ hσ₂
    obtain ⟨hx₁, hx₂⟩ := heq σ₁ hσ₁ σ₂ hσ₂ hne x hx
    have hinter : (betaLift hn1 σ₁ ∩ betaLift hn1 σ₂).Nonempty :=
      ⟨_, joinXY_mem_betaLift_inter_of_areTangentAt hn1 h₁ h₂ hx hx₁ hx₂⟩
    have hne_lift : betaLift hn1 σ₁ ≠ betaLift hn1 σ₂ := fun he ↦ by
      rw [betaLift_eq_beta hn1 h₁, betaLift_eq_beta hn1 h₂] at he
      exact hne (beta_injective hn h₁ h₂ he)
    exact (mem_liftedIncidencePairs_iff hn1).mpr ⟨(mem_liftedFinset_iff hn1).mpr ⟨σ₁, hσ₁, rfl⟩,
      (mem_liftedFinset_iff hn1).mpr ⟨σ₂, hσ₂, rfl⟩, hne_lift, hinter⟩
  · intro ⟨σ₁, σ₂⟩ hp₁ ⟨τ₁, τ₂⟩ hp₂ h
    rw [mem_tangentPairs_iff] at hp₁ hp₂
    simp only [Prod.mk.injEq] at h
    have h₁ := betaLift_eq_beta hn1 (hpos σ₁ hp₁.1) ▸
      betaLift_eq_beta hn1 (hpos τ₁ hp₂.1) ▸ h.1
    have h₂ := betaLift_eq_beta hn1 (hpos σ₂ hp₁.2.1) ▸
      betaLift_eq_beta hn1 (hpos τ₂ hp₂.2.1) ▸ h.2
    exact Prod.ext (beta_injective hn (hpos σ₁ hp₁.1) (hpos τ₁ hp₂.1) h₁)
      (beta_injective hn (hpos σ₂ hp₁.2.1) (hpos τ₂ hp₂.2.1) h₂)
  · intro ⟨B₁, B₂⟩ hB
    rw [mem_liftedIncidencePairs_iff hn1] at hB
    rcases hB with ⟨hB₁, hB₂, hBne, ⟨z, hz⟩⟩
    obtain ⟨σ₁, hσ₁, rfl⟩ := (mem_liftedFinset_iff hn1).mp hB₁
    obtain ⟨σ₂, hσ₂, rfl⟩ := (mem_liftedFinset_iff hn1).mp hB₂
    have hne : σ₁ ≠ σ₂ := fun heq ↦ hBne (heq ▸ rfl)
    have htan : AreTangentAt σ₁ σ₂ (WithLp.toLp 2 (splitX hn1 z)) :=
      areTangentAt_of_mem_betaLift_inter hn1 (hpos σ₁ hσ₁) (hpos σ₂ hσ₂) hz
    exact ⟨(σ₁, σ₂), mem_tangentPairs_iff.mpr ⟨hσ₁, hσ₂, areTangent_iff.mpr ⟨hne, _, htan⟩⟩, rfl⟩

/-- Under `NoThreeMutuallyTangent 𝒞` and positive radii, no two distinct spheres `σ₁, σ₂ ∈ 𝒞`
other than `σ` can be tangent to `σ` at the same point `x`. -/
theorem eq_of_areTangentAt_of_noThreeMutuallyTangent
    {𝒞 : Finset (Sphere (EuclideanSpace ℝ (Fin n)))}
    (hnd : NoThreeMutuallyTangent 𝒞) (hpos : ∀ τ ∈ 𝒞, 0 < τ.radius)
    {σ σ₁ σ₂ : Sphere (EuclideanSpace ℝ (Fin n))} (hσ : σ ∈ 𝒞) (h₁ : σ₁ ∈ 𝒞) (h₂ : σ₂ ∈ 𝒞)
    (hne₁ : σ₁ ≠ σ) (hne₂ : σ₂ ≠ σ) {x : EuclideanSpace ℝ (Fin n)}
    (ht₁ : AreTangentAt σ σ₁ x) (ht₂ : AreTangentAt σ σ₂ x) : σ₁ = σ₂ := by
  by_contra h₁₂
  exact (noThreeMutuallyTangent_iff.mp hnd) σ hσ σ₁ h₁ σ₂ h₂ x hne₁.symm hne₂.symm h₁₂
    ⟨ht₁, ht₂, ht₁.trans (hpos σ hσ) (hpos σ₁ h₁) (hpos σ₂ h₂) ht₂⟩

/-- Canonical tangency point of two spheres `σ₁, σ₂` when `AreTangent σ₁ σ₂` holds. -/
noncomputable def tangencyPoint (σ₁ σ₂ : Sphere (EuclideanSpace ℝ (Fin n))) :
    EuclideanSpace ℝ (Fin n) := by
  classical
  exact if h : AreTangent σ₁ σ₂ then Classical.choose (areTangent_iff.mp h).2 else 0

/-- Definitional formula for `Papers.arxiv_2301_06414.tangencyPoint`. -/
theorem tangencyPoint_def (σ₁ σ₂ : Sphere (EuclideanSpace ℝ (Fin n))) :
    tangencyPoint σ₁ σ₂ =
      @dite _ (AreTangent σ₁ σ₂) (Classical.propDecidable _)
        (fun h ↦ Classical.choose (areTangent_iff.mp h).2) (fun _ ↦ 0) := by
  unfold tangencyPoint; rfl

/-- If `AreTangent σ₁ σ₂`, then `σ₁` and `σ₂` are tangent at `tangencyPoint σ₁ σ₂`. -/
theorem tangencyPoint_spec {σ₁ σ₂ : Sphere (EuclideanSpace ℝ (Fin n))} (h : AreTangent σ₁ σ₂) :
    AreTangentAt σ₁ σ₂ (tangencyPoint σ₁ σ₂) := by
  classical
  simp only [tangencyPoint_def, h, ↓reduceDIte]
  exact Classical.choose_spec (areTangent_iff.mp h).2

/-- Uniqueness characterization of `tangencyPoint` for positive-radius spheres. -/
theorem tangencyPoint_eq_of_areTangentAt {σ₁ σ₂ : Sphere (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} (hne : σ₁ ≠ σ₂) (h₁ : 0 < σ₁.radius) (h₂ : 0 < σ₂.radius)
    (hx : AreTangentAt σ₁ σ₂ x) : tangencyPoint σ₁ σ₂ = x := by
  have htan : AreTangent σ₁ σ₂ := areTangent_iff.mpr ⟨hne, x, hx⟩
  have hs := areTangentAt_iff.mp (tangencyPoint_spec htan)
  exact hx.eq_of_mem_inter hne h₁ h₂ hs.1 hs.2.1

/-- For a fixed sphere `σ ∈ 𝒞` in a collection with `NoThreeMutuallyTangent 𝒞` and positive
radii, `tangencyPoint σ` is injective on `{σ' ∈ 𝒞 | σ' ≠ σ ∧ AreTangent σ σ'}`. -/
theorem injOn_tangencyPoint_of_noThreeMutuallyTangent
    {𝒞 : Finset (Sphere (EuclideanSpace ℝ (Fin n)))} (hnd : NoThreeMutuallyTangent 𝒞)
    (hpos : ∀ τ ∈ 𝒞, 0 < τ.radius) {σ : Sphere (EuclideanSpace ℝ (Fin n))} (hσ : σ ∈ 𝒞) :
    Set.InjOn (tangencyPoint σ)
      {σ' ∈ (𝒞 : Set (Sphere (EuclideanSpace ℝ (Fin n)))) | σ' ≠ σ ∧ AreTangent σ σ'} := by
  rintro σ₁ ⟨hσ₁, hne₁, ht₁⟩ σ₂ ⟨hσ₂, hne₂, ht₂⟩ heq
  have hs₁ := tangencyPoint_spec ht₁
  have hs₂ : AreTangentAt σ σ₂ (tangencyPoint σ σ₁) := heq ▸ tangencyPoint_spec ht₂
  exact eq_of_areTangentAt_of_noThreeMutuallyTangent hnd hpos hσ hσ₁ hσ₂ hne₁ hne₂ hs₁ hs₂

/-- If `AreTangent σ₁ σ₂`, then `tangencyPoint σ₁ σ₂ ∈ σ₁`. -/
theorem tangencyPoint_mem_left {σ₁ σ₂ : Sphere (EuclideanSpace ℝ (Fin n))}
    (h : AreTangent σ₁ σ₂) : tangencyPoint σ₁ σ₂ ∈ σ₁ :=
  (areTangentAt_iff.mp (tangencyPoint_spec h)).1

/-- If `AreTangent σ₁ σ₂`, then `tangencyPoint σ₁ σ₂ ∈ σ₂`. -/
theorem tangencyPoint_mem_right {σ₁ σ₂ : Sphere (EuclideanSpace ℝ (Fin n))}
    (h : AreTangent σ₁ σ₂) : tangencyPoint σ₁ σ₂ ∈ σ₂ :=
  (areTangentAt_iff.mp (tangencyPoint_spec h)).2.1

end TangencyToIncidence

/-! ### Tangent-space span and vertical partial-derivative vanishing -/

section TangentSpanAndPDeriv

variable {n : ℕ}

private def coordEquiv (hn : 1 ≤ n) : Fin n ⊕ Fin (n - 1) ≃ Fin (2 * n - 1) where
  toFun := Sum.elim (xIdx hn) (yIdx hn)
  invFun k := if h : k.1 < n then Sum.inl ⟨k.1, h⟩ else Sum.inr ⟨k.1 - n, by omega⟩
  left_inv s := by
    rcases s with i | j
    · simp [i.isLt]
    · have hlt : ¬ n + j.1 < n := by omega
      simp [hlt]
  right_inv k := by
    dsimp; split_ifs with h
    · ext; simp
    · ext; simp; omega

private def finLastSplitEquiv (hn : 1 ≤ n) : Fin (n - 1) ⊕ Unit ≃ Fin n where
  toFun := Sum.elim (fun j ↦ ⟨j.1, by omega⟩) (fun _ ↦ ⟨n - 1, by omega⟩)
  invFun i := if h : i.1 < n - 1 then Sum.inl ⟨i.1, h⟩ else Sum.inr ()
  left_inv s := by
    rcases s with j | ⟨⟩
    · simp [j.isLt]
    · simp
  right_inv i := by
    dsimp; split_ifs with h
    · ext; simp
    · ext; simp; omega

private lemma sum_fin_split_last {M : Type*} [AddCommMonoid M] (hn : 1 ≤ n) (f : Fin n → M) :
    ∑ i : Fin n, f i = (∑ j : Fin (n - 1), f ⟨j.1, by omega⟩) + f ⟨n - 1, by omega⟩ := by
  have hunit : (∑ a : Unit, f (finLastSplitEquiv hn (Sum.inr a))) = f ⟨n - 1, by omega⟩ :=
    Fintype.sum_unique _
  rw [← Equiv.sum_comp (finLastSplitEquiv hn) f, Fintype.sum_sum_type, hunit]; rfl

private lemma sum_coord_split {M : Type*} [AddCommMonoid M] (hn : 1 ≤ n)
    (f : Fin (2 * n - 1) → M) :
    ∑ k : Fin (2 * n - 1), f k =
      (∑ i : Fin n, f (xIdx hn i)) + ∑ j : Fin (n - 1), f (yIdx hn j) := by
  rw [← Equiv.sum_comp (coordEquiv hn) f, Fintype.sum_sum_type]; rfl

private lemma jacobiMatrixAt_liftPolyFamily_mulVec_zero (hn : 1 ≤ n)
    (σ : Sphere (EuclideanSpace ℝ (Fin n))) (z v : Fin (2 * n - 1) → ℝ) :
    Matrix.mulVec (TauCeti.jacobiMatrixAt (liftPolyFamily hn σ) z) v ⟨0, hn⟩ =
      -2 * ∑ i : Fin n, (splitX hn z i - σ.center i) * splitX hn v i := by
  rw [TauCeti.jacobiMatrixAt_mulVec_apply_eq_snd_aeval, liftPolyFamily_zero, liftSpherePoly_def,
    aeval_rename, spherePoly_def, map_sub, aeval_C, map_sum]
  simp only [Function.comp_def, TrivSqZeroExt.snd_sub, TrivSqZeroExt.algebraMap_eq_inl,
    TrivSqZeroExt.snd_inl, zero_sub, TrivSqZeroExt.snd_sum]
  have hsum : ∑ i : Fin n, (aeval (fun i ↦ TrivSqZeroExt.inl (z (xIdx hn i)) +
        TrivSqZeroExt.inr (v (xIdx hn i))) ((X i - C (σ.center i)) ^ 2)).snd =
      ∑ i : Fin n, 2 * (splitX hn z i - σ.center i) * splitX hn v i :=
    Finset.sum_congr rfl fun i _ ↦ by
      simp [sq, splitX_apply, TrivSqZeroExt.algebraMap_eq_inl]; ring
  rw [hsum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma jacobiMatrixAt_liftPolyFamily_mulVec_succ (hn : 1 ≤ n)
    (σ : Sphere (EuclideanSpace ℝ (Fin n))) (j : Fin (n - 1)) (z v : Fin (2 * n - 1) → ℝ) :
    Matrix.mulVec (TauCeti.jacobiMatrixAt (liftPolyFamily hn σ) z) v ⟨j.1 + 1, by omega⟩ =
      splitY hn z j * splitX hn v ⟨n - 1, by omega⟩ +
        (splitX hn z ⟨n - 1, by omega⟩ - σ.center ⟨n - 1, by omega⟩) * splitY hn v j -
        splitX hn v ⟨j.1, by omega⟩ := by
  rw [TauCeti.jacobiMatrixAt_mulVec_apply_eq_snd_aeval, liftPolyFamily_succ, liftTangentPoly_def]
  simp only [map_sub, map_mul, aeval_X, aeval_C, TrivSqZeroExt.algebraMap_eq_inl,
    TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_add,
    TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
    TrivSqZeroExt.snd_inr, add_zero, sub_zero, zero_add, smul_eq_mul, op_smul_eq_mul,
    splitX_apply, splitY_apply]
  ring

/-- The tangent space $T_z \beta[\sigma] \subset \mathbb{R}^{2n-1}$ at a point `z` of `beta hn σ`,
defined as the range of the differential of the inclusion `Subtype.val : beta hn σ → ℝ^{2n-1}`. -/
noncomputable def tangentSpaceBeta (hn : 1 ≤ n)
    (σ : Sphere (EuclideanSpace ℝ (Fin n))) (hpos : 0 < σ.radius) (z : beta hn σ) :
    Submodule ℝ (Fin (2 * n - 1) → ℝ) :=
  let _ := betaChartedSpace hn hpos
  (mfderiv 𝓘(ℝ, Fin (Fintype.card (Fin (2 * n - 1)) - Fintype.card (Fin n)) → ℝ)
    𝓘(ℝ, Fin (2 * n - 1) → ℝ) (Subtype.val : beta hn σ → Fin (2 * n - 1) → ℝ) z).range

/-- Definitional formula for `Papers.arxiv_2301_06414.tangentSpaceBeta`. -/
theorem tangentSpaceBeta_def (hn : 1 ≤ n) (σ : Sphere (EuclideanSpace ℝ (Fin n)))
    (hpos : 0 < σ.radius) (z : beta hn σ) :
    tangentSpaceBeta hn σ hpos z =
      let _ := betaChartedSpace hn hpos
      (mfderiv 𝓘(ℝ, Fin (Fintype.card (Fin (2 * n - 1)) - Fintype.card (Fin n)) → ℝ)
        𝓘(ℝ, Fin (2 * n - 1) → ℝ) (Subtype.val : beta hn σ → Fin (2 * n - 1) → ℝ) z).range := by
  unfold tangentSpaceBeta; rfl

/-- The tangent space `tangentSpaceBeta hn σ hpos z` equals the kernel of the Jacobian matrix of
`liftPolyFamily hn σ` at `z`. -/
theorem tangentSpaceBeta_eq_ker (hn : 1 ≤ n) (σ : Sphere (EuclideanSpace ℝ (Fin n)))
    (hpos : 0 < σ.radius) (z : beta hn σ) :
    tangentSpaceBeta hn σ hpos z =
      LinearMap.ker (TauCeti.jacobiMatrixAt (liftPolyFamily hn σ) z.1).mulVecLin := by
  rw [tangentSpaceBeta_def]
  exact TauCeti.range_mfderiv_coe_affineZeroLocus
    (surjective_jacobiMatrixAt_liftPolyFamily hn hpos) z

private noncomputable def tangentLiftVec (hn : 1 ≤ n) (d : ℝ)
    (y u : Fin (n - 1) → ℝ) : Fin (2 * n - 1) → ℝ :=
  joinXY hn
    (fun i ↦ if hi : i.1 < n - 1 then u ⟨i.1, hi⟩ else -(∑ l : Fin (n - 1), y l * u l))
    (fun j ↦ (u j + (∑ l : Fin (n - 1), y l * u l) * y j) / d)

private lemma tangentLiftVec_mem_ker (hn : 1 ≤ n)
    {σ : Sphere (EuclideanSpace ℝ (Fin n))} (hpos : 0 < σ.radius) {z : Fin (2 * n - 1) → ℝ}
    (hz : z ∈ beta hn σ) (u : Fin (n - 1) → ℝ) :
    tangentLiftVec hn (splitX hn z ⟨n - 1, by omega⟩ - σ.center ⟨n - 1, by omega⟩)
      (splitY hn z) u ∈
        LinearMap.ker (TauCeti.jacobiMatrixAt (liftPolyFamily hn σ) z).mulVecLin := by
  have hzl : z ∈ betaLift hn σ := betaLift_eq_beta hn hpos ▸ hz
  let d : ℝ := splitX hn z ⟨n - 1, by omega⟩ - σ.center ⟨n - 1, by omega⟩
  have hd : d ≠ 0 := sub_ne_zero.mpr <| by
    simpa [d] using (mem_betaLift_iff hn hpos z).mp hzl |>.2.1
  have htan := (mem_beta_iff hn σ z).mp hz |>.2
  rw [LinearMap.mem_ker]; ext k
  simp only [Matrix.mulVecLin_apply, Pi.zero_apply]
  by_cases hk : k.1 = 0
  · have hkeq : k = ⟨0, hn⟩ := Fin.ext hk
    rw [hkeq, jacobiMatrixAt_liftPolyFamily_mulVec_zero, tangentLiftVec, splitX_joinXY,
      sum_fin_split_last hn]
    have hcongr : ∑ j : Fin (n - 1), (splitX hn z ⟨j.1, by omega⟩ - σ.center ⟨j.1, by omega⟩) *
          (if hi : (⟨j.1, by omega⟩ : Fin n).1 < n - 1 then u ⟨j.1, hi⟩
            else -(∑ l : Fin (n - 1), splitY hn z l * u l)) =
        ∑ j : Fin (n - 1), d * (splitY hn z j * u j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj := htan j
      rw [eval_liftTangentPoly_eq, sub_eq_zero] at hj
      simp only [d, splitX_apply, j.isLt, ↓reduceDIte]
      rw [← hj]; ring
    rw [hcongr]
    simp only [lt_self_iff_false, ↓reduceDIte, ← Finset.mul_sum]
    change -2 * (d * ∑ j : Fin (n - 1), splitY hn z j * u j +
      d * -(∑ l : Fin (n - 1), splitY hn z l * u l)) = 0
    ring
  · let j : Fin (n - 1) := ⟨k.1 - 1, by omega⟩
    have hkeq : k = ⟨j.1 + 1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
    rw [hkeq, jacobiMatrixAt_liftPolyFamily_mulVec_succ]
    simp only [tangentLiftVec, splitX_joinXY, splitY_joinXY, j.isLt, ↓reduceDIte,
      lt_self_iff_false]
    change splitY hn z j * -(∑ l : Fin (n - 1), splitY hn z l * u l) +
      d * ((u j + (∑ l : Fin (n - 1), splitY hn z l * u l) * splitY hn z j) / d) - u j = 0
    field_simp [hd]; ring

/-- **Vertical tangent-space span**: whenever `σ₁ ≠ σ₂` are positive-radius spheres in `ℝⁿ`
(`1 ≤ n`) whose lifted varieties intersect at `z`, every vertical vector `(0, w)` lies in the sum
`T_z β[σ₁] ⊔ T_z β[σ₂]`. -/
theorem vertical_mem_sup_tangentSpaceBeta (hn : 1 ≤ n)
    {σ₁ σ₂ : Sphere (EuclideanSpace ℝ (Fin n))} (hne : σ₁ ≠ σ₂)
    (h₁ : 0 < σ₁.radius) (h₂ : 0 < σ₂.radius) {z : Fin (2 * n - 1) → ℝ}
    (hz : z ∈ beta hn σ₁ ∩ beta hn σ₂) (w : Fin (n - 1) → ℝ) :
    joinXY hn 0 w ∈
      tangentSpaceBeta hn σ₁ h₁ ⟨z, hz.1⟩ ⊔ tangentSpaceBeta hn σ₂ h₂ ⟨z, hz.2⟩ := by
  have hz₁ : z ∈ betaLift hn σ₁ := betaLift_eq_beta hn h₁ ▸ hz.1
  have hz₂ : z ∈ betaLift hn σ₂ := betaLift_eq_beta hn h₂ ▸ hz.2
  have htan := areTangentAt_of_mem_betaLift_inter hn h₁ h₂ ⟨hz₁, hz₂⟩
  rcases (areTangentAt_iff.mp htan) with ⟨hx₁, hx₂, lam, _, hdiff⟩
  have hlam1 : lam ≠ 1 := (AreTangentAt.lam_ne_one hne h₁ h₂ hx₁ hx₂ hdiff).2
  let d₁ : ℝ := splitX hn z ⟨n - 1, by omega⟩ - σ₁.center ⟨n - 1, by omega⟩
  let d₂ : ℝ := splitX hn z ⟨n - 1, by omega⟩ - σ₂.center ⟨n - 1, by omega⟩
  have hd₁ : d₁ ≠ 0 := sub_ne_zero.mpr <| by
    simpa [d₁] using (mem_betaLift_iff hn h₁ z).mp hz₁ |>.2.1
  have hd₂ : d₂ ≠ 0 := sub_ne_zero.mpr <| by
    simpa [d₂] using (mem_betaLift_iff hn h₂ z).mp hz₂ |>.2.1
  have hd₂_eq : d₂ = lam * d₁ := by
    simpa [d₁, d₂] using congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨n - 1, by omega⟩) hdiff
  let c : ℝ := d₁⁻¹ - d₂⁻¹
  have hc : c ≠ 0 := by
    rw [show c = d₁⁻¹ * (1 - lam⁻¹) by simp only [c, hd₂_eq, mul_inv]; ring]
    exact mul_ne_zero (inv_ne_zero hd₁) (sub_ne_zero.mpr (fun h ↦ hlam1 (inv_eq_one.mp h.symm)))
  let y : Fin (n - 1) → ℝ := splitY hn z
  let s : ℝ := ∑ l : Fin (n - 1), y l ^ 2
  have hs_pos : 0 < 1 + s := add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun l _ ↦ sq_nonneg (y l))
  let alpha : ℝ := (∑ l : Fin (n - 1), y l * w l) / (1 + s)
  let u : Fin (n - 1) → ℝ := fun j ↦ c⁻¹ * (w j - alpha * y j)
  have hu_dot : ∑ l : Fin (n - 1), y l * u l = c⁻¹ * alpha := by
    have h1 : ∑ l : Fin (n - 1), y l * u l =
        c⁻¹ * ((∑ l : Fin (n - 1), y l * w l) - alpha * s) := by
      simp only [u, s, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun l _ ↦ ?_ <;> ring
    rw [h1]; dsimp [alpha]; field_simp [hs_pos.ne']; ring
  let v₁ := tangentLiftVec hn d₁ y u
  let v₂ := tangentLiftVec hn d₂ y u
  have hv₁ : v₁ ∈ tangentSpaceBeta hn σ₁ h₁ ⟨z, hz.1⟩ := by
    rw [tangentSpaceBeta_eq_ker]; exact tangentLiftVec_mem_ker hn h₁ hz.1 u
  have hv₂ : v₂ ∈ tangentSpaceBeta hn σ₂ h₂ ⟨z, hz.2⟩ := by
    rw [tangentSpaceBeta_eq_ker]; exact tangentLiftVec_mem_ker hn h₂ hz.2 u
  have hsub_eq : v₁ - v₂ = joinXY hn 0 w := by
    dsimp [v₁, v₂, tangentLiftVec]
    rw [← joinXY_sub, sub_self]
    refine congrArg (joinXY hn 0) (funext fun j ↦ ?_)
    simp only [Pi.sub_apply, hu_dot]
    have hc' : (u j + c⁻¹ * alpha * y j) / d₁ - (u j + c⁻¹ * alpha * y j) / d₂ =
        c * (u j + c⁻¹ * alpha * y j) := by dsimp [c]; ring
    rw [hc']; dsimp [u]; field_simp [hc]; ring
  rw [← hsub_eq]
  exact sub_mem (Submodule.mem_sup_left hv₁) (Submodule.mem_sup_right hv₂)

private lemma tangentSpaceBeta_le_ker_eval (hn : 1 ≤ n)
    {σ : Sphere (EuclideanSpace ℝ (Fin n))} (hpos : 0 < σ.radius)
    {P : MvPolynomial (Fin (2 * n - 1)) ℝ} (hsub : beta hn σ ⊆ {u | eval u P = 0})
    (z : beta hn σ) :
    tangentSpaceBeta hn σ hpos z ≤
      (mfderiv 𝓘(ℝ, Fin (2 * n - 1) → ℝ) 𝓘(ℝ, ℝ) (fun u ↦ eval u P) z.1).ker := by
  let _ := betaChartedSpace hn hpos
  rw [tangentSpaceBeta_def]
  exact TauCeti.range_mfderiv_le_ker_mfderiv_of_eventually_eq
    (Filter.Eventually.of_forall fun q : beta hn σ ↦ hsub q.2)

/-- If a polynomial `P` vanishes on the lifted varieties `beta hn σ₁` and `beta hn σ₂` of two
distinct positive-radius spheres (`1 ≤ n`), then every vertical partial derivative `∂_{Y_j} P`
vanishes at every intersection point `z ∈ beta hn σ₁ ∩ beta hn σ₂`. -/
theorem eval_pderiv_yIdx_eq_zero_of_beta_subset_zeroLocus (hn : 1 ≤ n)
    {σ₁ σ₂ : Sphere (EuclideanSpace ℝ (Fin n))} (hne : σ₁ ≠ σ₂)
    (h₁ : 0 < σ₁.radius) (h₂ : 0 < σ₂.radius) {P : MvPolynomial (Fin (2 * n - 1)) ℝ}
    (hsub₁ : beta hn σ₁ ⊆ {u | eval u P = 0}) (hsub₂ : beta hn σ₂ ⊆ {u | eval u P = 0})
    {z : Fin (2 * n - 1) → ℝ} (hz : z ∈ beta hn σ₁ ∩ beta hn σ₂) :
    ∀ j : Fin (n - 1), eval z (pderiv (yIdx hn j) P) = 0 := by
  classical
  have hle : tangentSpaceBeta hn σ₁ h₁ ⟨z, hz.1⟩ ⊔ tangentSpaceBeta hn σ₂ h₂ ⟨z, hz.2⟩ ≤
      (mfderiv 𝓘(ℝ, Fin (2 * n - 1) → ℝ) 𝓘(ℝ, ℝ) (fun u ↦ eval u P) z).ker :=
    sup_le (tangentSpaceBeta_le_ker_eval hn h₁ hsub₁ ⟨z, hz.1⟩)
      (tangentSpaceBeta_le_ker_eval hn h₂ hsub₂ ⟨z, hz.2⟩)
  intro j
  have hmem : (mfderiv 𝓘(ℝ, Fin (2 * n - 1) → ℝ) 𝓘(ℝ, ℝ) (fun u ↦ eval u P) z)
      (joinXY hn 0 (Pi.single j (1 : ℝ))) = 0 :=
    hle (vertical_mem_sup_tangentSpaceBeta hn hne h₁ h₂ hz (Pi.single j 1))
  rw [(P.hasFDerivAt_eval z).hasMFDerivAt.mfderiv] at hmem
  change (∑ l : Fin (2 * n - 1),
      eval z (pderiv l P) • (ContinuousLinearMap.proj l : (Fin (2 * n - 1) → ℝ) →L[ℝ] ℝ))
      (joinXY hn 0 (Pi.single j (1 : ℝ))) = 0 at hmem
  have hmem_sum : ∑ l : Fin (2 * n - 1),
      eval z (pderiv l P) * joinXY hn 0 (Pi.single j (1 : ℝ)) l = 0 := by
    simpa using hmem
  rw [sum_coord_split hn] at hmem_sum
  have hx0 : ∑ i : Fin n, eval z (pderiv (xIdx hn i) P) *
      joinXY hn 0 (Pi.single j (1 : ℝ)) (xIdx hn i) = 0 := by simp
  have hy0 : ∑ l : Fin (n - 1), eval z (pderiv (yIdx hn l) P) *
      joinXY hn 0 (Pi.single j (1 : ℝ)) (yIdx hn l) = eval z (pderiv (yIdx hn j) P) := by
    simp [Pi.single_apply]
  rw [hx0, hy0, zero_add] at hmem_sum
  exact hmem_sum

end TangentSpanAndPDeriv

end Papers.arxiv_2301_06414
