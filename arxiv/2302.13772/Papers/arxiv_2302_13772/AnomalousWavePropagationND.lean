module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heiko Gimperlein, Michael Oberguggenberger,
   "Solutions to semilinear wave equations of very low regularity", arXiv:2302.13772,
   https://arxiv.org/abs/2302.13772, DOI: https://doi.org/10.1016/j.jde.2024.06.019. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13772.AnomalousWaveND

import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.Distribution.LinearEquiv
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.InnerProductSpace.LinearIsometry
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Coordinates

/-!
# Higher-Dimensional Lorentz Boosts, Rotations, and Noncharacteristic Propagation

This module formalizes the higher-dimensional Lorentz boost, spatial rotation, and
noncharacteristic ray propagation constructions in Section 7 (*Extensions to semilinear wave
equations in higher dimensions*, lines 664–686) of Heiko Gimperlein and
Michael Oberguggenberger, *"Solutions to semilinear wave equations of very low regularity"*
(`arXiv:2302.13772`):

* `spatialRotationSpacetimeND`, `waveOpND_pullback_spatialRotationSpacetimeND`: spatial
  orthogonal transformations `(x, t) ↦ (R x, t)` on `SpaceTimeND n` commute with the
  `(n + 1)`-dimensional wave operator `□ = ∂_t^2 - Δ`.
* `lorentzBoostND`, `waveOpND_pullback_lorentzBoostND`: planar hyperbolic Lorentz boosts `L_n(θ)`
  (`Section 7`, line 674) preserve `□` (`□ (L_n(θ)^* U) = L_n(θ)^* (□ U)`).
* `lorentzExchangeBoostND`, `waveOpND_pullback_lorentzExchangeBoostND`: space-time exchanging
  Lorentz transformations `E_n(θ)` (`Section 7`, line 684) satisfy
  `□ (E_n(θ)^* U) = -E_n(θ)^* (□ U) - 2 ∑_{j ≠ 0} ∂_{x_j}^2 (E_n(θ)^* U)`.
* `anomalousWaveND_anyRay`: for any `n ≥ 3`, `s < n / 2`, and velocity vector `v : SpaceND n` with
  `‖v‖ ≠ 1` (`‖v‖ < 1` subluminal or `1 < ‖v‖` superluminal), constructs `λ < 0`, `p ≥ 2` with
  `n < (n - 2) p`, a spacetime linear automorphism `e`, and the rescaled profile `u_A = A r^λ`
  (`A = (-\lambda(\lambda + n - 2))^{1/(p - 1)} > 0`) such that both `U = e^* (r^λ ⊗ 1)` and
  `U_A = e^* (u_A ⊗ 1)` belong to `H^s_loc(ℝ^{n+1})` and have singular support along the
  noncharacteristic ray `{(x, t) : x = t v, t ∈ ℝ}`. Along subluminal rays `‖v‖ < 1`, `U_A`
  solves Eq. `\eqref{eq:NLW}` (`□ U_A = + e^*(u_A^p ⊗ 1)`); along superluminal rays `‖v‖ > 1`,
  `U_A` satisfies the modified ultrahyperbolic PDE
  `□ U_A = - e^*(u_A^p ⊗ 1) - 2 ∑_{w ∈ transverse} ∂_w^2 U_A` with transverse Laplacian
  `-2 ∑ ∂_w^2 U_A`, NOT Eq. `\eqref{eq:NLW}` (which is refuted by
  `counterexample_lorentzExchangeND_printed_pde` and
  `counterexample_lorentzExchangeND_printed_pde_finite_c`).

## Source correspondence

`main.tex` (Section 7, lines 664–686):
* Subluminal Lorentz boost `v(x_1, \dots, x_n, t) = u_0((x_1 + c t)/\sqrt{1 - c^2}, x_2, \ldots,`
  `x_n)` (`|c| < 1`, lines 672–680): `lorentzBoostND`, `waveOpND_pullback_lorentzBoostND`.
* Superluminal Lorentz transformation and spatial rotations (`|c| > 1`, lines 682–686):
  `lorentzExchangeBoostND`, `waveOpND_pullback_lorentzExchangeBoostND`,
  `spatialRotationSpacetimeND`, `waveOpND_pullback_spatialRotationSpacetimeND`,
  `anomalousWaveND_anyRay`.

## Formalization notes

* `Section 7`, lines 678 and 686: `main.tex` writes `\partial_t^2 v - \partial_x^2 v = -f(v)`
  for `|c| < 1` and `\partial_t^2 w - \partial_x^2 w = +f(w)` for `|c| > 1`. While
  Eq. `\eqref{eq:NLW}` permits either sign `\pm u^p` in the `|c| < 1` case
  (`counterexample_lorentzBoostND_printed_sign`), for `|c| > 1` (`‖v‖ > 1`) in `n ≥ 3` dimensions
  exchanging `(x_1, t)` while fixing `(x_2, \dots, x_n)` introduces the transverse Laplacian term
  `-2 \sum_{j = 2}^n \partial_{x_j}^2 w`, so `w` satisfies the modified ultrahyperbolic PDE
  (`waveOpND_pullback_lorentzExchangeBoostND`, `anomalousWaveND_anyRay`) rather than
  Eq. `\eqref{eq:NLW}` (`□ w = κ w^p`), as refuted by
  `counterexample_lorentzExchangeND_printed_pde` and
  `counterexample_lorentzExchangeND_printed_pde_finite_c`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2302_13772

open Complex Filter FourierTransform LineDeriv MeasureTheory Metric Set TopologicalSpace Topology
open scoped BesselPotentialSpace ContDiff Distributions ENNReal FourierTransform NNReal
  RealInnerProductSpace SchwartzMap

section AnomalousWavePropagationND

private lemma distr_sum_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) (T : ι → 𝓓'((⊤ : Opens E), ℂ))
    (φ : 𝓓((⊤ : Opens E), ℝ)) :
    (∑ i ∈ s, T i) φ = ∑ i ∈ s, T i φ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma euclideanSpace_single_apply {n : ℕ} (i : Fin n) (a : ℝ) (j : Fin n) :
    (EuclideanSpace.single i a).ofLp j = if j = i then a else 0 := by
  simp [EuclideanSpace.single]

private lemma globalPullback_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E ≃L[ℝ] E) (c : ℂ) (U : 𝓓'((⊤ : Opens E), ℂ)) :
    globalPullback e (c • U) = c • globalPullback e U := by
  ext φ
  simp only [globalPullback_def, Distribution.compCLMOfContinuousLinearEquiv_apply,
    smul_apply, smul_eq_mul, Complex.real_smul]
  ring

/-- Orthogonal spatial rotation `(x, t) ↦ (R x, t)` on `SpaceTimeND n`. -/
def spatialRotationSpacetimeND (n : ℕ) (R : SpaceND n ≃ₗᵢ[ℝ] SpaceND n) :
    SpaceTimeND n ≃L[ℝ] SpaceTimeND n :=
  let e : SpaceTimeND n ≃ₗ[ℝ] SpaceTimeND n :=
    { toFun := fun p ↦ WithLp.toLp 2 (R p.ofLp.1, p.ofLp.2)
      invFun := fun p ↦ WithLp.toLp 2 (R.symm p.ofLp.1, p.ofLp.2)
      left_inv := fun _ ↦ WithLp.ofLp_injective (p := 2) (Prod.ext (R.symm_apply_apply _) rfl)
      right_inv := fun _ ↦ WithLp.ofLp_injective (p := 2) (Prod.ext (R.apply_symm_apply _) rfl)
      map_add' := fun _ _ ↦ WithLp.ofLp_injective (p := 2) (Prod.ext (map_add _ _ _) rfl)
      map_smul' := fun _ _ ↦ WithLp.ofLp_injective (p := 2) (Prod.ext (map_smul _ _ _) rfl) }
  e.toContinuousLinearEquiv

@[simp]
theorem spatialRotationSpacetimeND_apply (n : ℕ) (R : SpaceND n ≃ₗᵢ[ℝ] SpaceND n)
    (p : SpaceTimeND n) :
    spatialRotationSpacetimeND n R p = WithLp.toLp 2 (R p.ofLp.1, p.ofLp.2) :=
  rfl

/-- Pullback of `waveOpND` commutes with any spatial orthogonal transformation
`(x, t) ↦ (R x, t)`. -/
theorem waveOpND_pullback_spatialRotationSpacetimeND (n : ℕ) (R : SpaceND n ≃ₗᵢ[ℝ] SpaceND n)
    (U : 𝓓'((⊤ : Opens (SpaceTimeND n)), ℂ)) :
    waveOpND n (globalPullback (spatialRotationSpacetimeND n R) U) =
      globalPullback (spatialRotationSpacetimeND n R) (waveOpND n U) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hb_apply : ∀ i : Fin n, (b i : SpaceND n) = EuclideanSpace.single i (1 : ℝ) := fun i ↦ by
    ext j; simp [b, EuclideanSpace.basisFun_apply]
  have hrot_sum : (∑ i : Fin n, ∂_{spaceUnitND n i} (∂_{spaceUnitND n i}
      (globalPullback (spatialRotationSpacetimeND n R) U))) =
      globalPullback (spatialRotationSpacetimeND n R)
        (∑ k : Fin n, ∂_{spaceUnitND n k} (∂_{spaceUnitND n k} U)) := by
    rw [globalPullback_def, globalPullback_def]
    simp only [lineDerivOp_compCLMOfContinuousLinearEquiv]
    rw [← map_sum]
    congr 1
    have hvec : ∀ i : Fin n,
        (spatialRotationSpacetimeND n R) (spaceUnitND n i) =
          ∑ k : Fin n, (inner ℝ (b k : SpaceND n) (R (b i))) • spaceUnitND n k := fun i ↦ by
      apply WithLp.ofLp_injective (p := 2)
      refine Prod.ext (WithLp.ofLp_injective (p := 2) (funext fun j ↦ ?_)) ?_
      · simp only [spatialRotationSpacetimeND_apply, spaceUnitND_def, WithLp.ofLp_sum,
          WithLp.ofLp_smul, Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul]
        rw [← hb_apply i]
        conv_lhs => rw [← b.sum_repr (R (b i))]
        simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
          b.repr_apply_apply, EuclideanSpace.inner_single_left, hb_apply, conj_trivial,
          smul_eq_mul]
      · simp [spatialRotationSpacetimeND_apply, spaceUnitND_def, WithLp.ofLp_sum, WithLp.ofLp_smul,
          Prod.snd_sum]
    have hterm : ∀ i : Fin n,
        ∂_{(spatialRotationSpacetimeND n R) (spaceUnitND n i)}
          (∂_{(spatialRotationSpacetimeND n R) (spaceUnitND n i)} U) =
        ∑ k : Fin n, ∑ l : Fin n,
          ((inner ℝ (b k : SpaceND n) (R (b i)) *
              inner ℝ (b l : SpaceND n) (R (b i)) : ℝ) : ℂ) •
            ∂_{spaceUnitND n k} (∂_{spaceUnitND n l} U) := fun i ↦ by
      rw [hvec i]
      ext φ
      simp only [lineDerivOp_left_sum, lineDerivOp_left_smul, LineDeriv.lineDerivOp_sum,
        LineDeriv.lineDerivOp_smul, distr_sum_apply, smul_apply, Complex.real_smul, smul_eq_mul,
        Finset.mul_sum, Complex.ofReal_mul, mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]
    have horth : ∀ l : Fin n,
        (∑ i : Fin n, inner ℝ (b k : SpaceND n) (R (b i)) *
          inner ℝ (b l : SpaceND n) (R (b i))) =
          if k = l then 1 else 0 := fun l ↦ by
      have h1 : ∀ i : Fin n,
          inner ℝ (b k : SpaceND n) (R (b i)) * inner ℝ (b l : SpaceND n) (R (b i)) =
            inner ℝ (R.symm (b k)) (b i : SpaceND n) *
              inner ℝ (b i : SpaceND n) (R.symm (b l)) := fun i ↦ by
        rw [real_inner_comm _ (b k), R.inner_map_eq_flip, real_inner_comm _ (b l),
          R.inner_map_eq_flip, real_inner_comm (b i) (R.symm (b k))]
      simp_rw [h1]
      rw [b.sum_inner_mul_inner, R.symm.inner_map_map, b.inner_eq_ite]
    have horth' : ∀ l : Fin n,
        (∑ i : Fin n, inner ℝ (b k : SpaceND n) (R (b i)) *
          inner ℝ (b l : SpaceND n) (R (b i))) = if l = k then 1 else 0 := fun l ↦ by
      by_cases hkl : l = k
      · subst hkl; rw [horth l]
      · have hne : ¬ k = l := Ne.symm hkl
        simp [hkl, horth l, hne]
    ext φ
    simp only [distr_sum_apply, smul_apply, smul_eq_mul, ← Finset.sum_mul,
      ← Complex.ofReal_sum, horth']
    simp [apply_ite]
  have htime : (spatialRotationSpacetimeND n R) (timeUnitND n) = timeUnitND n := by
    apply WithLp.ofLp_injective (p := 2)
    simp [spatialRotationSpacetimeND_apply, timeUnitND_def]
  rw [waveOpND_apply, waveOpND_apply, hrot_sum, globalPullback_def, globalPullback_def]
  simp only [lineDerivOp_compCLMOfContinuousLinearEquiv, map_sub, htime]

/-- Planar hyperbolic linear automorphism of `SpaceTimeND n` acting on `(x₀, t)` by
`(x₀, t) ↦ (a x₀ + b t, b x₀ + a t)` and fixing `(x₁, …, x_{n-1})`. -/
def planeHyperbolicAutND (n : ℕ) (hn : 1 ≤ n) (a b a' b' : ℝ)
    (h1 : a * a' + b * b' = 1) (h2 : a * b' + b * a' = 0) :
    SpaceTimeND n ≃L[ℝ] SpaceTimeND n :=
  let i₀ : Fin n := ⟨0, hn⟩
  let step (c d : ℝ) (q : SpaceTimeND n) : SpaceTimeND n := WithLp.toLp 2
    (q.ofLp.1 + ((q.ofLp.1 i₀ * (c - 1) + q.ofLp.2 * d) •
      EuclideanSpace.single i₀ (1 : ℝ)), q.ofLp.1 i₀ * d + q.ofLp.2 * c)
  have hinv : ∀ (c d c' d' : ℝ), c * c' + d * d' = 1 → c * d' + d * c' = 0 →
      ∀ p : SpaceTimeND n, step c' d' (step c d p) = p := fun c d c' d' hc1 hc2 p ↦ by
    dsimp only [step]
    apply WithLp.ofLp_injective (p := 2)
    refine Prod.ext (WithLp.ofLp_injective (p := 2) (funext fun j ↦ ?_)) ?_
    · simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
        euclideanSpace_single_apply, smul_eq_mul]
      by_cases hj : j = i₀
      · subst hj; simp only [ite_true, mul_one]
        linear_combination p.ofLp.1 i₀ * hc1 + p.ofLp.2 * hc2
      · simp [hj]
    · simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
        euclideanSpace_single_apply, ite_true, mul_one, smul_eq_mul]
      linear_combination p.ofLp.2 * hc1 + p.ofLp.1 i₀ * hc2
  let e : SpaceTimeND n ≃ₗ[ℝ] SpaceTimeND n :=
    { toFun := step a b
      invFun := step a' b'
      left_inv := hinv a b a' b' h1 h2
      right_inv := hinv a' b' a b (by linear_combination h1) (by linear_combination h2)
      map_add' := fun p q ↦ by
        apply WithLp.ofLp_injective (p := 2)
        refine Prod.ext (WithLp.ofLp_injective (p := 2) (funext fun j ↦ ?_))
          (by dsimp only [step]; simp; ring)
        simp only [step, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
          euclideanSpace_single_apply, smul_eq_mul]
        by_cases hj : j = i₀
        · simp [hj]; ring
        · simp [hj]
      map_smul' := fun r p ↦ by
        apply WithLp.ofLp_injective (p := 2)
        refine Prod.ext (WithLp.ofLp_injective (p := 2) (funext fun j ↦ ?_))
          (by dsimp only [step]; simp; ring)
        simp only [step, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
          euclideanSpace_single_apply, smul_eq_mul, RingHom.id_apply]
        by_cases hj : j = i₀
        · simp [hj]; ring
        · simp [hj] }
  e.toContinuousLinearEquiv

private theorem planeHyperbolicAutND_apply {n : ℕ} (hn : 1 ≤ n) (a b a' b' : ℝ)
    (h1 : a * a' + b * b' = 1) (h2 : a * b' + b * a' = 0) (p : SpaceTimeND n) :
    planeHyperbolicAutND n hn a b a' b' h1 h2 p =
      WithLp.toLp 2
        (p.ofLp.1 + ((p.ofLp.1 ⟨0, hn⟩ * (a - 1) + p.ofLp.2 * b) •
          EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)),
         p.ofLp.1 ⟨0, hn⟩ * b + p.ofLp.2 * a) := rfl

private theorem planeHyperbolicAutND_basis {n : ℕ} (hn : 1 ≤ n) (a b a' b' : ℝ)
    (h1 : a * a' + b * b' = 1) (h2 : a * b' + b * a' = 0) :
    let e := planeHyperbolicAutND n hn a b a' b' h1 h2
    e (timeUnitND n) = b • spaceUnitND n ⟨0, hn⟩ + a • timeUnitND n ∧
    e (spaceUnitND n ⟨0, hn⟩) = a • spaceUnitND n ⟨0, hn⟩ + b • timeUnitND n ∧
    ∀ j ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), e (spaceUnitND n j) = spaceUnitND n j := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · apply WithLp.ofLp_injective (p := 2)
    rw [planeHyperbolicAutND_apply]
    refine Prod.ext (WithLp.ofLp_injective (p := 2) (funext fun j ↦ ?_)) ?_
    · simp only [timeUnitND_def, spaceUnitND_def, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
        Pi.smul_apply, euclideanSpace_single_apply, smul_eq_mul]
      by_cases hj : j = ⟨0, hn⟩ <;> simp [hj]
    · simp [timeUnitND_def, spaceUnitND_def]
  · apply WithLp.ofLp_injective (p := 2)
    rw [planeHyperbolicAutND_apply]
    refine Prod.ext (WithLp.ofLp_injective (p := 2) (funext fun j ↦ ?_)) ?_
    · simp only [timeUnitND_def, spaceUnitND_def, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
        Pi.smul_apply, euclideanSpace_single_apply, ite_true, smul_eq_mul]
      by_cases hj : j = ⟨0, hn⟩ <;> simp [hj]
    · simp [timeUnitND_def, spaceUnitND_def]
  · intro j hj
    have hne : j ≠ ⟨0, hn⟩ := (Finset.mem_erase.mp hj).1
    apply WithLp.ofLp_injective (p := 2)
    rw [planeHyperbolicAutND_apply]
    refine Prod.ext (WithLp.ofLp_injective (p := 2) (funext fun k ↦ ?_)) ?_
    · simp only [spaceUnitND_def, euclideanSpace_single_apply, hne.symm, ite_false, zero_mul,
        zero_smul, add_zero]
    · simp [spaceUnitND_def, hne.symm]

/-- Hyperbolic Lorentz boost `L_n(θ)` in the `(x₀, t)` plane (`Section 7`, line 674),
preserving `x₀^2 - t^2` and fixing all transverse coordinates `x_j` (`j ≠ 0`). -/
def lorentzBoostND (n : ℕ) (hn : 1 ≤ n) (θ : ℝ) : SpaceTimeND n ≃L[ℝ] SpaceTimeND n :=
  planeHyperbolicAutND n hn (Real.cosh θ) (Real.sinh θ) (Real.cosh (-θ)) (Real.sinh (-θ))
    (by rw [Real.cosh_neg, Real.sinh_neg]; linear_combination Real.cosh_sq_sub_sinh_sq θ)
    (by rw [Real.cosh_neg, Real.sinh_neg]; ring)

/-- Space-time exchanging Lorentz transformation `E_n(θ)` in the `(x₀, t)` plane (`Section 7`,
line 684), swapping `x₀` and `t` while fixing all transverse coordinates `x_j` (`j ≠ 0`). -/
def lorentzExchangeBoostND (n : ℕ) (hn : 1 ≤ n) (θ : ℝ) : SpaceTimeND n ≃L[ℝ] SpaceTimeND n :=
  planeHyperbolicAutND n hn (Real.sinh θ) (Real.cosh θ) (Real.sinh (-θ)) (Real.cosh (-θ))
    (by rw [Real.cosh_neg, Real.sinh_neg]; linear_combination Real.cosh_sq_sub_sinh_sq θ)
    (by rw [Real.cosh_neg, Real.sinh_neg]; ring)

private theorem iterated_lineDerivOp_two_linear_comb_nd {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (U : 𝓓'((⊤ : Opens E), ℂ)) (v₁ v₂ : E) (a b : ℝ) :
    ∂_{a • v₁ + b • v₂} (∂_{a • v₁ + b • v₂} U) =
      (a ^ 2) • ∂_{v₁} (∂_{v₁} U) +
        (a * b) • (∂_{v₁} (∂_{v₂} U) + ∂_{v₂} (∂_{v₁} U)) +
        (b ^ 2) • ∂_{v₂} (∂_{v₂} U) := by
  ext φ
  simp only [add_apply, smul_apply, Complex.real_smul, Distribution.lineDerivOp_apply_apply,
    lineDerivOp_left_add, lineDerivOp_left_smul, map_neg]
  push_cast; ring

/-- **Pullback of `waveOpND` under `lorentzBoostND`** (`Section 7`, line 678):
`□ (L_n(θ)^* U) = L_n(θ)^* (□ U)`. -/
theorem waveOpND_pullback_lorentzBoostND (n : ℕ) (hn : 1 ≤ n) (θ : ℝ)
    (U : 𝓓'((⊤ : Opens (SpaceTimeND n)), ℂ)) :
    waveOpND n (globalPullback (lorentzBoostND n hn θ) U) =
      globalPullback (lorentzBoostND n hn θ) (waveOpND n U) := by
  let i₀ : Fin n := ⟨0, hn⟩
  obtain ⟨hLt, hLx0, hLx_perp⟩ :
      (lorentzBoostND n hn θ) (timeUnitND n) =
        Real.sinh θ • spaceUnitND n i₀ + Real.cosh θ • timeUnitND n ∧
      (lorentzBoostND n hn θ) (spaceUnitND n i₀) =
        Real.cosh θ • spaceUnitND n i₀ + Real.sinh θ • timeUnitND n ∧
      ∀ j ∈ Finset.univ.erase i₀, (lorentzBoostND n hn θ) (spaceUnitND n j) = spaceUnitND n j :=
    planeHyperbolicAutND_basis hn (Real.cosh θ) (Real.sinh θ)
      (Real.cosh (-θ)) (Real.sinh (-θ)) _ _
  rw [waveOpND_apply, waveOpND_apply, globalPullback_def, globalPullback_def]
  simp only [lineDerivOp_compCLMOfContinuousLinearEquiv]
  rw [← map_sum, ← map_sub]
  congr 1
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
  have hperp_sum : (∑ j ∈ Finset.univ.erase i₀,
      ∂_{(lorentzBoostND n hn θ) (spaceUnitND n j)}
        (∂_{(lorentzBoostND n hn θ) (spaceUnitND n j)} U)) =
      ∑ j ∈ Finset.univ.erase i₀, ∂_{spaceUnitND n j} (∂_{spaceUnitND n j} U) :=
    Finset.sum_congr rfl fun j hj ↦ by rw [hLx_perp j hj]
  rw [hperp_sum, hLt, hLx0,
    iterated_lineDerivOp_two_linear_comb_nd U (spaceUnitND n i₀) (timeUnitND n) _ _,
    iterated_lineDerivOp_two_linear_comb_nd U (spaceUnitND n i₀) (timeUnitND n) _ _]
  have hch : ((Real.cosh θ ^ 2 - Real.sinh θ ^ 2 : ℝ) : ℂ) = 1 := by
    exact_mod_cast Real.cosh_sq_sub_sinh_sq θ
  push_cast at hch
  ext φ
  simp only [sub_apply, add_apply, smul_apply, Complex.real_smul]
  push_cast
  linear_combination
    (-((∂_{spaceUnitND n i₀} (∂_{spaceUnitND n i₀} U)) φ) +
      (∂_{timeUnitND n} (∂_{timeUnitND n} U)) φ) * hch

/-- **Pullback of `waveOpND` under `lorentzExchangeBoostND`** (`Section 7`, line 684):
`□ (E_n(θ)^* U) = - E_n(θ)^* (□ U) - 2 ∑_{j ≠ 0} ∂_{x_j}^2 (E_n(θ)^* U)`. -/
theorem waveOpND_pullback_lorentzExchangeBoostND (n : ℕ) (hn : 1 ≤ n) (θ : ℝ)
    (U : 𝓓'((⊤ : Opens (SpaceTimeND n)), ℂ)) :
    waveOpND n (globalPullback (lorentzExchangeBoostND n hn θ) U) =
      -globalPullback (lorentzExchangeBoostND n hn θ) (waveOpND n U) -
        (2 : ℂ) • ∑ j ∈ Finset.univ.erase ⟨0, hn⟩,
          ∂_{spaceUnitND n j} (∂_{spaceUnitND n j}
            (globalPullback (lorentzExchangeBoostND n hn θ) U)) := by
  let i₀ : Fin n := ⟨0, hn⟩
  obtain ⟨hLt, hLx0, hLx_perp⟩ :
      (lorentzExchangeBoostND n hn θ) (timeUnitND n) =
        Real.cosh θ • spaceUnitND n i₀ + Real.sinh θ • timeUnitND n ∧
      (lorentzExchangeBoostND n hn θ) (spaceUnitND n i₀) =
        Real.sinh θ • spaceUnitND n i₀ + Real.cosh θ • timeUnitND n ∧
      ∀ j ∈ Finset.univ.erase i₀,
        (lorentzExchangeBoostND n hn θ) (spaceUnitND n j) = spaceUnitND n j :=
    planeHyperbolicAutND_basis hn (Real.sinh θ) (Real.cosh θ)
      (Real.sinh (-θ)) (Real.cosh (-θ)) _ _
  have hlap_pull : (∑ i : Fin n, ∂_{spaceUnitND n i} (∂_{spaceUnitND n i}
      (globalPullback (lorentzExchangeBoostND n hn θ) U))) =
      globalPullback (lorentzExchangeBoostND n hn θ)
        (∂_{(lorentzExchangeBoostND n hn θ) (spaceUnitND n i₀)}
          (∂_{(lorentzExchangeBoostND n hn θ) (spaceUnitND n i₀)} U) +
         ∑ j ∈ Finset.univ.erase i₀, ∂_{spaceUnitND n j} (∂_{spaceUnitND n j} U)) := by
    rw [globalPullback_def, globalPullback_def]
    simp only [lineDerivOp_compCLMOfContinuousLinearEquiv]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), ← map_sum, ← map_add]
    congr 2
    exact Finset.sum_congr rfl fun j hj ↦ by rw [hLx_perp j hj]
  have hperp_pull : (∑ j ∈ Finset.univ.erase ⟨0, hn⟩, ∂_{spaceUnitND n j} (∂_{spaceUnitND n j}
      (globalPullback (lorentzExchangeBoostND n hn θ) U))) =
      globalPullback (lorentzExchangeBoostND n hn θ)
        (∑ j ∈ Finset.univ.erase i₀, ∂_{spaceUnitND n j} (∂_{spaceUnitND n j} U)) := by
    rw [globalPullback_def, globalPullback_def]
    simp only [lineDerivOp_compCLMOfContinuousLinearEquiv]
    rw [← map_sum]
    congr 1
    exact Finset.sum_congr rfl fun j hj ↦ by rw [hLx_perp j hj]
  have hlap_orig : (∑ i : Fin n, ∂_{spaceUnitND n i} (∂_{spaceUnitND n i} U)) =
      ∂_{spaceUnitND n i₀} (∂_{spaceUnitND n i₀} U) +
        ∑ j ∈ Finset.univ.erase i₀, ∂_{spaceUnitND n j} (∂_{spaceUnitND n j} U) :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)).symm
  rw [waveOpND_apply, waveOpND_apply, hlap_pull, hperp_pull, hlap_orig,
    globalPullback_def, globalPullback_def]
  simp only [lineDerivOp_compCLMOfContinuousLinearEquiv, hLt, hLx0,
    iterated_lineDerivOp_two_linear_comb_nd U (spaceUnitND n i₀) (timeUnitND n) _ _]
  have hch : ((Real.cosh θ ^ 2 - Real.sinh θ ^ 2 : ℝ) : ℂ) = 1 := by
    exact_mod_cast Real.cosh_sq_sub_sinh_sq θ
  push_cast at hch
  ext φ
  simp only [sub_apply, add_apply, neg_apply, smul_apply, Complex.real_smul,
    Distribution.compCLMOfContinuousLinearEquiv_apply, smul_eq_mul]
  push_cast
  linear_combination
    ((( |(lorentzExchangeBoostND n hn θ).toLinearMap.det| : ℝ)⁻¹ : ℂ)) *
      (((∂_{spaceUnitND n i₀} (∂_{spaceUnitND n i₀} U))
          ((lorentzExchangeBoostND n hn θ).transportTestFunction (mapsTo_univ _ _) φ)) -
        ((∂_{timeUnitND n} (∂_{timeUnitND n} U))
          ((lorentzExchangeBoostND n hn θ).transportTestFunction (mapsTo_univ _ _) φ))) * hch

/-- Existence of a linear isometry automorphism `R : SpaceND n ≃ₗᵢ[ℝ] SpaceND n` rotating any
spatial vector `v : SpaceND n` onto `‖v‖ • e₀`. -/
private theorem exists_linearIsometryEquiv_map_eq_norm_smul_single {n : ℕ} (hn : 1 ≤ n)
    (v : SpaceND n) :
    ∃ R : SpaceND n ≃ₗᵢ[ℝ] SpaceND n,
      R v = ‖v‖ • EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ) := by
  let i₀ : Fin n := ⟨0, hn⟩
  by_cases hv : v = 0
  · subst hv; exact ⟨LinearIsometryEquiv.refl ℝ (SpaceND n), by simp⟩
  · have hfin : Module.finrank ℝ (SpaceND n) = n := finrank_euclideanSpace_fin
    let j₀ : Fin (Module.finrank ℝ (SpaceND n)) := ⟨0, by rw [hfin]; omega⟩
    obtain ⟨f, hf⟩ := TauCeti.exists_linearIsometryEquiv_inner_eq_norm_mul_eval v j₀
    let c : EuclideanSpace ℝ (Fin (Module.finrank ℝ (SpaceND n))) ≃ₗᵢ[ℝ] SpaceND n :=
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr hfin)
    let R : SpaceND n ≃ₗᵢ[ℝ] SpaceND n := f.trans c
    have hinner : ∀ x : SpaceND n, inner ℝ v x = ‖v‖ * (R x).ofLp i₀ := fun x ↦ by
      have h0 : (c (f x)).ofLp i₀ = (f x).ofLp j₀ := rfl
      change inner ℝ v x = ‖v‖ * (c (f x)).ofLp i₀
      rw [h0]; exact hf x
    have hv_norm : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hR0 : (R v).ofLp i₀ = ‖v‖ := by
      have h1 := hinner v; rw [real_inner_self_eq_norm_sq] at h1; nlinarith
    have hR_norm : ‖R v‖ ^ 2 = ‖v‖ ^ 2 := by rw [R.norm_map]
    rw [EuclideanSpace.norm_sq_eq] at hR_norm
    simp only [Real.norm_eq_abs, sq_abs] at hR_norm
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), hR0] at hR_norm
    have hsum0 : ∑ k ∈ Finset.univ.erase i₀, ((R v).ofLp k) ^ 2 = 0 := by linarith
    have hk0 : ∀ k ∈ Finset.univ.erase i₀, ((R v).ofLp k) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg _).mp hsum0
    refine ⟨R, ?_⟩
    ext k
    by_cases hk : k = i₀
    · subst hk; simp [hR0, i₀]
    · have hsq0 := hk0 k (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
      simp [sq_eq_zero_iff.mp hsq0, hk, i₀]

/-- Existence of a rapidity `θ : ℝ` with prescribed `sinh θ = u` and `cosh θ = √(u^2 + 1)`. -/
private theorem exists_rapidity_eq_nd (u : ℝ) :
    ∃ θ : ℝ, Real.sinh θ = u ∧ Real.cosh θ = Real.sqrt (u ^ 2 + 1) := by
  let r : ℝ := Real.sqrt (u ^ 2 + 1)
  have hr2 : r ^ 2 = u ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hr_gt : |u| < r := by
    have hsq : |u| ^ 2 < r ^ 2 := by rw [sq_abs, hr2]; linarith
    nlinarith [abs_nonneg u, Real.sqrt_nonneg (u ^ 2 + 1)]
  have hpos : 0 < u + r := by have : -|u| ≤ u := neg_abs_le u; linarith
  have hinv : (u + r)⁻¹ = r - u :=
    inv_eq_of_mul_eq_one_right (by calc (u + r) * (r - u) = r ^ 2 - u ^ 2 := by ring
      _ = 1 := by rw [hr2]; ring)
  refine ⟨Real.log (u + r), ?_, ?_⟩
  · rw [Real.sinh_eq, Real.exp_log hpos, Real.exp_neg, Real.exp_log hpos, hinv]; ring
  · rw [Real.cosh_eq, Real.exp_log hpos, Real.exp_neg, Real.exp_log hpos, hinv]; ring

private theorem globalPullback_trans {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : E ≃L[ℝ] E) (U : 𝓓'((⊤ : Opens E), ℂ)) :
    globalPullback (f.trans g) U = globalPullback f (globalPullback g U) := by
  ext φ
  rw [globalPullback_def, globalPullback_def, globalPullback_def]
  simp only [Distribution.compCLMOfContinuousLinearEquiv_apply]
  have hdet : |(f.trans g).toLinearMap.det|⁻¹ = |f.toLinearMap.det|⁻¹ * |g.toLinearMap.det|⁻¹ := by
    have h1 : (f.trans g).toLinearMap = g.toLinearMap.comp f.toLinearMap := rfl
    rw [h1, LinearMap.det_comp, abs_mul, mul_inv, mul_comm]
  let tr (h : E ≃L[ℝ] E) (ψ : 𝓓((⊤ : Opens E), ℝ)) : 𝓓((⊤ : Opens E), ℝ) :=
    h.transportTestFunction (mapsTo_univ _ _) ψ
  change (|(f.trans g).toLinearMap.det|⁻¹ : ℝ) • U (tr (f.trans g) φ) =
    (|f.toLinearMap.det|⁻¹ : ℝ) • ((|g.toLinearMap.det|⁻¹ : ℝ) • U (tr g (tr f φ)))
  have htr : tr (f.trans g) φ = tr g (tr f φ) := by
    refine TestFunction.ext fun p ↦ ?_
    dsimp only [tr]
    rw [ContinuousLinearEquiv.transportTestFunction_apply,
      ContinuousLinearEquiv.transportTestFunction_apply,
      ContinuousLinearEquiv.transportTestFunction_apply]
    exact congrArg φ rfl
  rw [hdet, htr]
  simp only [Complex.real_smul]
  push_cast; ring

private lemma planeHyperbolicAutND_fst_eq_zero_iff {n : ℕ} (hn : 1 ≤ n) (a b a' b' : ℝ)
    (h1 : a * a' + b * b' = 1) (h2 : a * b' + b * a' = 0) (p : SpaceTimeND n) :
    (planeHyperbolicAutND n hn a b a' b' h1 h2 p).ofLp.1 = 0 ↔
      (p.ofLp.1.ofLp ⟨0, hn⟩ * a + p.ofLp.2 * b = 0 ∧
        ∀ j : Fin n, j ≠ ⟨0, hn⟩ → p.ofLp.1.ofLp j = 0) := by
  have hcoord : ∀ j : Fin n, (planeHyperbolicAutND n hn a b a' b' h1 h2 p).ofLp.1.ofLp j =
      if j = ⟨0, hn⟩ then p.ofLp.1.ofLp ⟨0, hn⟩ * a + p.ofLp.2 * b
      else p.ofLp.1.ofLp j := fun j ↦ by
    rw [planeHyperbolicAutND_apply]
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
      euclideanSpace_single_apply, smul_eq_mul]
    split_ifs with hji
    · subst hji; ring
    · ring
  rw [WithLp.ext_iff, funext_iff]
  simp only [WithLp.ofLp_zero, Pi.zero_apply, hcoord]
  constructor
  · intro h; exact ⟨by simpa using h ⟨0, hn⟩, fun j hj ↦ by simpa [hj] using h j⟩
  · rintro ⟨h0, hperp⟩ j
    split_ifs with hj
    · exact h0
    · exact hperp j hj

private lemma lorentzBoostND_fst_eq_zero_iff {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) (p : SpaceTimeND n) :
    (lorentzBoostND n hn θ p).ofLp.1 = 0 ↔
      (p.ofLp.1.ofLp ⟨0, hn⟩ * Real.cosh θ + p.ofLp.2 * Real.sinh θ = 0 ∧
        ∀ j : Fin n, j ≠ ⟨0, hn⟩ → p.ofLp.1.ofLp j = 0) :=
  planeHyperbolicAutND_fst_eq_zero_iff hn _ _ _ _ _ _ p

private lemma lorentzExchangeBoostND_fst_eq_zero_iff {n : ℕ} (hn : 1 ≤ n) (θ : ℝ)
    (p : SpaceTimeND n) :
    (lorentzExchangeBoostND n hn θ p).ofLp.1 = 0 ↔
      (p.ofLp.1.ofLp ⟨0, hn⟩ * Real.sinh θ + p.ofLp.2 * Real.cosh θ = 0 ∧
        ∀ j : Fin n, j ≠ ⟨0, hn⟩ → p.ofLp.1.ofLp j = 0) :=
  planeHyperbolicAutND_fst_eq_zero_iff hn _ _ _ _ _ _ p

private def rotatedSpaceUnitEmb (n : ℕ) (R : SpaceND n ≃ₗᵢ[ℝ] SpaceND n) :
    Fin n ↪ SpaceTimeND n where
  toFun j := (spatialRotationSpacetimeND n R).symm (spaceUnitND n j)
  inj' j₁ j₂ h := by
    have h1 : spaceUnitND n j₁ = spaceUnitND n j₂ :=
      (spatialRotationSpacetimeND n R).symm.injective h
    have h2 := congrFun (congrArg WithLp.ofLp (congrArg Prod.fst (congrArg WithLp.ofLp h1))) j₁
    simp only [spaceUnitND_def, euclideanSpace_single_apply, ite_true] at h2
    by_contra hne; simp [hne] at h2

@[simp]
private lemma rotatedSpaceUnitEmb_apply (n : ℕ) (R : SpaceND n ≃ₗᵢ[ℝ] SpaceND n) (j : Fin n) :
    rotatedSpaceUnitEmb n R j = (spatialRotationSpacetimeND n R).symm (spaceUnitND n j) := rfl

private lemma globalPullback_ne_zero_of_zero_mem_singularSupport_nd {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (e : E ≃L[ℝ] E) {T : 𝓓'((⊤ : Opens E), ℂ)}
    (h0 : (0 : E) ∈ T.singularSupport) :
    globalPullback e T ≠ 0 := by
  intro hzero
  have hmem : (0 : E) ∈ (globalPullback e T).singularSupport := by
    rw [singularSupport_globalPullback, Set.mem_preimage, map_zero]
    exact h0
  rw [hzero, Distribution.singularSupport_zero] at hmem
  exact hmem

private lemma eq_zero_of_eq_neg_nd {M : Type*} [AddCommGroup M] [Module ℂ M] {x : M}
    (hx : x = -x) : x = 0 := by
  have h2 : (2 : ℂ) • x = 0 := by
    rw [two_smul]
    nth_rw 2 [hx]
    exact add_neg_cancel x
  rw [← inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0) x, h2, smul_zero]

private lemma globalPullback_injective_nd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E ≃L[ℝ] E) : Function.Injective (globalPullback e) := by
  intro T₁ T₂ h
  have h' := congrArg (globalPullback e.symm) h
  simp only [globalPullback_def,
    Distribution.compCLMOfContinuousLinearEquiv_symm_apply_apply] at h'
  exact h'

private lemma exists_nonneg_cutoff_integral_pos_nd {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (x₀ : E) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ ψ : 𝓓((⊤ : Opens E), ℝ),
      (∀ x : E, 0 ≤ ψ x) ∧
      (0 < ∫ x : E, ψ x) ∧
      tsupport (ψ : E → ℝ) ⊆ Metric.ball x₀ ρ := by
  obtain ⟨ψ_fun, hψ_cd, hψ_range, hψ_eq1, hψ_supp, hψ_sub⟩ :=
    (isCompact_closedBall x₀ (ρ / 2)).exists_contDiff_cutoff
      (Metric.isOpen_ball (x := x₀) (ε := ρ)) (Metric.closedBall_subset_ball (by linarith))
  let ψ : 𝓓((⊤ : Opens E), ℝ) := ⟨ψ_fun, hψ_cd, hψ_supp, fun _ _ ↦ trivial⟩
  have hψ_nn : ∀ x : E, 0 ≤ ψ x := fun x ↦ (hψ_range (Set.mem_range_self x)).1
  have hψ_int_pos : 0 < ∫ x : E, ψ x := by
    refine (integral_pos_iff_support_of_nonneg hψ_nn
      (ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport)).mpr ?_
    have hsub : Metric.ball x₀ (ρ / 2) ⊆ Function.support (ψ : E → ℝ) := fun x hx ↦ by
      have h1 : ψ x = 1 := Set.mem_singleton_iff.mp
        (Set.mem_preimage.mp (interior_subset (hψ_eq1 (Metric.ball_subset_closedBall hx))))
      simp [h1]
    exact lt_of_lt_of_le (Metric.measure_ball_pos volume x₀ (by positivity)) (measure_mono hsub)
  exact ⟨ψ, hψ_nn, hψ_int_pos, hψ_sub⟩

private lemma stationaryLiftND_pair_prodTestFunction {n : ℕ} (η : 𝓓((⊤ : Opens ℝ), ℝ))
    (hη : (∫ t : ℝ, η t) = 1) (ψ : 𝓓((⊤ : Opens (SpaceND n)), ℝ))
    (u₀ : 𝓢'(SpaceND n, ℂ)) :
    let e₀ := WithLp.prodContinuousLinearEquiv 2 ℝ (SpaceND n) ℝ
    let χ_prod : 𝓓((⊤ : Opens (SpaceND n × ℝ)), ℝ) :=
      TestFunction.prodSMulCLM η (subset_univ _) ψ
    let φ : 𝓓((⊤ : Opens (SpaceTimeND n)), ℝ) :=
      e₀.symm.transportTestFunction (mapsTo_univ _ _) χ_prod
    stationaryLiftND n u₀ φ =
      (TemperedDistribution.toDistribution (⊤ : Opens (SpaceND n)) u₀) ψ := by
  intro e₀ χ_prod φ
  have htr : e₀.transportTestFunction (mapsTo_univ _ _) φ = χ_prod := by
    ext z; simp [φ, χ_prod]
  have h1 : (∫ t : ℝ, η t • (1 : ℂ)) = 1 := by
    rw [show (fun t : ℝ ↦ η t • (1 : ℂ)) = fun t : ℝ ↦ ((η t : ℝ) : ℂ) by
      ext t; simp [Complex.real_smul], integral_complex_ofReal, hη, Complex.ofReal_one]
  change (Distribution.transportCLM (Ω' := (⊤ : Opens (SpaceTimeND n)))
    (V := (⊤ : Opens (SpaceND n × ℝ))) e₀ (mapsTo_univ _ _)
    (Distribution.tensorProduct
      (TemperedDistribution.toDistribution (⊤ : Opens (SpaceND n)) u₀) constOneDistr1D
      (by simp))) φ = (TemperedDistribution.toDistribution (⊤ : Opens (SpaceND n)) u₀) ψ
  rw [Distribution.transportCLM_apply, htr, Distribution.tensorProduct_prodSMulCLM,
    constOneDistr1D_def, Distribution.ofFun_apply (locallyIntegrableOn_const (1 : ℂ)), h1,
    mul_one]

private lemma integrable_of_continuousOn_tsupport {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (χ : 𝓓((⊤ : Opens E), ℝ)) {g : E → F}
    (hg : ContinuousOn g (tsupport (χ : E → ℝ))) :
    Integrable (fun x : E ↦ χ x • g x) volume := by
  have hcont : ContinuousOn (fun x : E ↦ χ x • g x) (tsupport (χ : E → ℝ)) :=
    χ.continuous.continuousOn.smul hg
  refine ((hcont.integrableOn_compact χ.hasCompactSupport).integrable_indicator
    χ.hasCompactSupport.measurableSet).congr (.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ tsupport (χ : E → ℝ)
  · simp [Set.indicator_of_mem hx]
  · simp [Set.indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx]

private lemma integral_lineDeriv_smul_of_contDiffOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (χ : 𝓓((⊤ : Opens E), ℝ)) {U : Set E} (hU : IsOpen U) (hχ : tsupport (χ : E → ℝ) ⊆ U)
    {h : E → ℂ} (hh : ContDiffOn ℝ ∞ h U) (v : E) :
    (∫ x : E, (∂_{v} χ) x • h x) = - ∫ x : E, χ x • fderiv ℝ h x v := by
  let h' : E → ℂ := fun x ↦ fderiv ℝ h x v
  have hh' : ContDiffOn ℝ ∞ h' U := (hh.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
  have h1 : Integrable (fun x : E ↦ fderiv ℝ (χ : E → ℝ) x v • h x) volume :=
    (integrable_of_continuousOn_tsupport (∂_{v} χ)
      (hh.continuousOn.mono ((TestFunction.tsupport_lineDerivOp_subset χ v).trans hχ))).congr
      (.of_forall fun x ↦ by simp only [TestFunction.lineDerivOp_apply_eq_fderiv])
  have h2 : Integrable (fun x : E ↦ χ x • fderiv ℝ h x v) volume :=
    integrable_of_continuousOn_tsupport χ (hh'.continuousOn.mono hχ)
  have h3 : Integrable (fun x : E ↦ χ x • h x) volume :=
    integrable_of_continuousOn_tsupport χ (hh.continuousOn.mono hχ)
  have hibp := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := volume) h1 h2 h3
    (fun x _ ↦ χ.contDiff.differentiable (by simp) x)
    (fun x hx ↦ (hh.contDiffAt (hU.mem_nhds (hχ hx))).differentiableAt (by simp))
  have h4 : (∫ x : E, (∂_{v} χ) x • h x) = ∫ x : E, fderiv ℝ (χ : E → ℝ) x v • h x :=
    integral_congr_ae (.of_forall fun x ↦ by simp only [TestFunction.lineDerivOp_apply_eq_fderiv])
  rw [hibp, neg_neg, h4]

private lemma integral_lineDeriv_lineDeriv_smul_of_contDiffOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (ψ : 𝓓((⊤ : Opens E), ℝ)) {U : Set E} (hU : IsOpen U) (hψ : tsupport (ψ : E → ℝ) ⊆ U)
    {h : E → ℂ} (hh : ContDiffOn ℝ ∞ h U) (v : E) :
    (∫ x : E, (∂_{v} (∂_{v} ψ)) x • h x) =
      ∫ x : E, ψ x • fderiv ℝ (fun y ↦ fderiv ℝ h y v) x v := by
  let h₁ : E → ℂ := fun y ↦ fderiv ℝ h y v
  have hh₁ : ContDiffOn ℝ ∞ h₁ U := (hh.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
  rw [integral_lineDeriv_smul_of_contDiffOn (∂_{v} ψ) hU
    ((TestFunction.tsupport_lineDerivOp_subset ψ v).trans hψ) hh v]
  rw [integral_lineDeriv_smul_of_contDiffOn ψ hU hψ hh₁ v, neg_neg]

private lemma second_fderiv_radPowFun_coord {n : ℕ} (lam : ℝ) (j : Fin n)
    {x : SpaceND n} (hx : x ≠ 0) :
    fderiv ℝ (fun y : SpaceND n ↦
      fderiv ℝ (radPowFun n (lam : ℂ)) y (EuclideanSpace.single j (1 : ℝ))) x
      (EuclideanSpace.single j (1 : ℝ)) =
      (((lam * (‖x‖ ^ (lam - 2) + (lam - 2) * ‖x‖ ^ (lam - 4) * (x j) ^ 2) : ℝ)) : ℂ) := by
  have h1_val : ∀ y : SpaceND n, y ≠ 0 →
      fderiv ℝ (radPowFun n (lam : ℂ)) y (EuclideanSpace.single j (1 : ℝ)) =
        (((lam * ‖y‖ ^ (lam - 2) * y j : ℝ)) : ℂ) := fun y hy ↦ by
    have heq1 : (radPowFun n (lam : ℂ)) =ᶠ[nhds y]
        fun z : SpaceND n ↦ (((‖z‖ ^ 2 : ℝ) ^ (lam / 2) : ℝ) : ℂ) := by
      filter_upwards [isOpen_ne.mem_nhds hy] with z hz
      rw [radPowFun_of_ne_zero (lam : ℂ) hz, ← Complex.ofReal_cpow (norm_nonneg z),
        ← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul (norm_nonneg z), Nat.cast_ofNat,
        mul_div_cancel₀ lam two_ne_zero]
    have hy2 : (‖y‖ ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hy)
    have hA : HasFDerivAt (fun z : SpaceND n ↦ ‖z‖ ^ 2) (2 • innerSL ℝ y) y := by
      simpa using TauCeti.hasFDerivAt_norm_sq_sub (0 : SpaceND n) y
    have hpow1 : HasFDerivAt (fun z : SpaceND n ↦ (‖z‖ ^ 2 : ℝ) ^ (lam / 2))
        ((lam * ‖y‖ ^ (lam - 2)) • innerSL ℝ y) y := by
      have h := hA.rpow_const (p := lam / 2) (Or.inl hy2)
      convert h using 1
      ext v
      have hrpow : (‖y‖ ^ 2 : ℝ) ^ (lam / 2 - 1) = ‖y‖ ^ (lam - 2) := by
        rw [← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_mul (norm_nonneg y), Nat.cast_ofNat]
        congr 1; ring
      simp only [smul_apply, smul_eq_mul, hrpow]
      ring
    have hfd1 : HasFDerivAt (radPowFun n (lam : ℂ))
        (Complex.ofRealCLM.comp ((lam * ‖y‖ ^ (lam - 2)) • innerSL ℝ y)) y :=
      (Complex.ofRealCLM.hasFDerivAt.comp y hpow1).congr_of_eventuallyEq heq1
    rw [hfd1.fderiv]
    simp [EuclideanSpace.inner_single_right, mul_assoc]
  have heq2 : (fun y : SpaceND n ↦
      fderiv ℝ (radPowFun n (lam : ℂ)) y (EuclideanSpace.single j (1 : ℝ))) =ᶠ[nhds x]
      fun y : SpaceND n ↦ (((lam * ‖y‖ ^ (lam - 2) * y j : ℝ)) : ℂ) :=
    Filter.eventuallyEq_of_mem (isOpen_ne.mem_nhds hx) h1_val
  rw [heq2.fderiv_eq]
  have hnorm_eq : (fun z : SpaceND n ↦ (‖z‖ ^ 2 : ℝ) ^ ((lam - 2) / 2)) =
      fun z : SpaceND n ↦ ‖z‖ ^ (lam - 2) := by
    ext z
    rw [← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul (norm_nonneg z), Nat.cast_ofNat,
      mul_div_cancel₀ (lam - 2) two_ne_zero]
  have hx2 : (‖x‖ ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  have hA : HasFDerivAt (fun z : SpaceND n ↦ ‖z‖ ^ 2) (2 • innerSL ℝ x) x := by
    simpa using TauCeti.hasFDerivAt_norm_sq_sub (0 : SpaceND n) x
  have hpow2 : HasFDerivAt (fun z : SpaceND n ↦ ‖z‖ ^ (lam - 2))
      (((lam - 2) * ‖x‖ ^ (lam - 4)) • innerSL ℝ x) x := by
    rw [← hnorm_eq]
    have h := hA.rpow_const (p := (lam - 2) / 2) (Or.inl hx2)
    convert h using 1
    ext v
    have hrpow : (‖x‖ ^ 2 : ℝ) ^ ((lam - 2) / 2 - 1) = ‖x‖ ^ (lam - 4) := by
      rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul (norm_nonneg x), Nat.cast_ofNat]
      congr 1; ring
    simp only [smul_apply, smul_eq_mul, hrpow]
    ring
  have hxi : HasFDerivAt (fun z : SpaceND n ↦ z j)
      (PiLp.proj 2 (fun _ : Fin n ↦ ℝ) j : SpaceND n →L[ℝ] ℝ) x :=
    (PiLp.proj 2 (fun _ : Fin n ↦ ℝ) j).hasFDerivAt
  have hprod : HasFDerivAt (fun y : SpaceND n ↦ lam * ‖y‖ ^ (lam - 2) * y j)
      (lam • (‖x‖ ^ (lam - 2) • (PiLp.proj 2 (fun _ : Fin n ↦ ℝ) j : SpaceND n →L[ℝ] ℝ) +
        x j • (((lam - 2) * ‖x‖ ^ (lam - 4)) • innerSL ℝ x))) x := by
    have h := (hpow2.mul hxi).const_mul lam
    convert h using 1
    ext y; simp [mul_assoc]
  have hfd2 : HasFDerivAt
      (fun y : SpaceND n ↦ (((lam * ‖y‖ ^ (lam - 2) * y j : ℝ)) : ℂ))
      (Complex.ofRealCLM.comp
        (lam • (‖x‖ ^ (lam - 2) • (PiLp.proj 2 (fun _ : Fin n ↦ ℝ) j : SpaceND n →L[ℝ] ℝ) +
          x j • (((lam - 2) * ‖x‖ ^ (lam - 4)) • innerSL ℝ x)))) x :=
    (Complex.ofRealCLM.hasFDerivAt.comp x hprod).congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)
  rw [hfd2.fderiv]
  simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smul_apply, add_apply,
    PiLp.proj_apply, euclideanSpace_single_apply, ite_true, innerSL_apply_apply,
    EuclideanSpace.inner_single_right, conj_trivial, mul_one, smul_eq_mul]
  congr 1; ring

/-- **Counterexample to the printed subluminal Lorentz boost sign (`Section 7`, line 678)**:
At `n = 3`, `p = 4`, `λ = 2 / (1 - 4) = -2/3`, and rapidity `θ = 0`, for
`U = stationaryLiftND 3 (radPowTempered 3 λ)` and
`F = -λ(λ + 1) stationaryLiftND 3 (radPowTempered 3 (4 λ))`, we have `F ≠ 0` and
`□ (L_3(0)^* U) ≠ - L_3(0)^* F`. -/
theorem counterexample_lorentzBoostND_printed_sign :
    let lam : ℝ := 2 / (1 - (4 : ℝ))
    let U : 𝓓'((⊤ : Opens (SpaceTimeND 3)), ℂ) := stationaryLiftND 3 (radPowTempered 3 lam)
    let F : 𝓓'((⊤ : Opens (SpaceTimeND 3)), ℂ) :=
      (-(lam * (lam + (3 : ℝ) - 2) : ℝ) : ℂ) •
        stationaryLiftND 3 (radPowTempered 3 ((4 : ℝ) * lam))
    F ≠ 0 ∧
    waveOpND 3 (globalPullback (lorentzBoostND 3 (by omega) 0) U) ≠
      -globalPullback (lorentzBoostND 3 (by omega) 0) F := by
  intro lam U F
  have hlam_eq : lam = -2 / 3 := by dsimp [lam]; norm_num
  have hc_ne : (-(lam * (lam + (3 : ℝ) - 2) : ℝ) : ℂ) ≠ 0 := by rw [hlam_eq]; norm_num
  have h0_mem : (0 : SpaceTimeND 3) ∈ F.singularSupport := by
    dsimp only [F]
    rw [singularSupport_smul_of_ne_zero hc_ne,
      singularSupport_stationaryLiftND_radPow (n := 3) (by omega)
        (by rw [hlam_eq]; norm_num) (by rw [hlam_eq]; norm_num)]
    simp
  have hF_ne : F ≠ 0 := by
    intro hF0
    have hmem := h0_mem
    rw [hF0, Distribution.singularSupport_zero] at hmem
    exact hmem
  have hwaveU : waveOpND 3 U = F :=
    stationaryLiftND_radPow_solves_NLWnD (n := 3) (p := 4) (by omega) (by omega) (by norm_num)
  refine ⟨hF_ne, fun heq ↦ ?_⟩
  rw [waveOpND_pullback_lorentzBoostND, hwaveU] at heq
  exact globalPullback_ne_zero_of_zero_mem_singularSupport_nd (lorentzBoostND 3 (by omega) 0)
    h0_mem (eq_zero_of_eq_neg_nd heq)

/-- **Counterexample to the printed superluminal Lorentz exchange PDE (`Section 7`,
lines 682–686)**: at `n = 3`, `p = 4`, `λ = 2 / (1 - 4) = -2/3`, and any rapidity `θ : ℝ`,
`w = E_3(θ)^* (r^λ ⊗ 1)` and `wp = E_3(θ)^* (r^{4 λ} ⊗ 1)` satisfy
`□ w ≠ κ wp` for every constant `κ : ℂ` because of the transverse Laplacian term
`-2 (∂_{x_1}^2 w + ∂_{x_2}^2 w)`. -/
theorem counterexample_lorentzExchangeND_printed_pde (θ : ℝ) :
    let lam : ℝ := 2 / (1 - (4 : ℝ))
    let e : SpaceTimeND 3 ≃L[ℝ] SpaceTimeND 3 := lorentzExchangeBoostND 3 (by omega) θ
    let w : 𝓓'((⊤ : Opens (SpaceTimeND 3)), ℂ) :=
      globalPullback e (stationaryLiftND 3 (radPowTempered 3 lam))
    let wp : 𝓓'((⊤ : Opens (SpaceTimeND 3)), ℂ) :=
      globalPullback e (stationaryLiftND 3 (radPowTempered 3 ((4 : ℝ) * lam)))
    ∀ κ : ℂ, waveOpND 3 w ≠ κ • wp := by
  intro lam e w wp κ heq
  have hlam_eq : lam = -2 / 3 := by dsimp [lam]; norm_num
  let U : 𝓓'((⊤ : Opens (SpaceTimeND 3)), ℂ) := stationaryLiftND 3 (radPowTempered 3 lam)
  let Up : 𝓓'((⊤ : Opens (SpaceTimeND 3)), ℂ) :=
    stationaryLiftND 3 (radPowTempered 3 ((4 : ℝ) * lam))
  have hwaveU : waveOpND 3 U = ((2 / 9 : ℝ) : ℂ) • Up := by
    have h := stationaryLiftND_radPow_solves_NLWnD (n := 3) (p := 4)
      (by omega) (by omega) (by norm_num)
    dsimp only at h
    have hc : (-(lam * (lam + (3 : ℝ) - 2) : ℝ) : ℂ) = ((2 / 9 : ℝ) : ℂ) := by
      rw [hlam_eq]; norm_num
    change waveOpND 3 U = (-(lam * (lam + (3 : ℝ) - 2) : ℝ) : ℂ) • Up at h
    rwa [hc] at h
  have hLx_perp : ∀ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin 3),
      e (spaceUnitND 3 j) = spaceUnitND 3 j :=
    (planeHyperbolicAutND_basis (n := 3) (by omega) (Real.sinh θ) (Real.cosh θ)
      (Real.sinh (-θ)) (Real.cosh (-θ)) _ _).2.2
  have hterm : ∀ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin 3),
      ∂_{spaceUnitND 3 j} (∂_{spaceUnitND 3 j} w) =
        globalPullback e (stationaryLiftND 3
          (∂_{EuclideanSpace.single j (1 : ℝ)}
            (∂_{EuclideanSpace.single j (1 : ℝ)} (radPowTempered 3 lam)))) := by
    intro j hj
    dsimp only [w]
    rw [globalPullback_def, lineDerivOp_compCLMOfContinuousLinearEquiv,
      lineDerivOp_compCLMOfContinuousLinearEquiv, hLx_perp j hj,
      lineDerivOp_space_stationaryLiftND, lineDerivOp_space_stationaryLiftND]
  let e₁ : SpaceND 3 := EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
  let e₂ : SpaceND 3 := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  have herase : Finset.univ.erase (⟨0, by omega⟩ : Fin 3) = {1, 2} := by decide
  have hsum_e : (∑ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin 3),
      ∂_{spaceUnitND 3 j} (∂_{spaceUnitND 3 j} w)) =
      globalPullback e (stationaryLiftND 3 (∂_{e₁} (∂_{e₁} (radPowTempered 3 lam))) +
        stationaryLiftND 3 (∂_{e₂} (∂_{e₂} (radPowTempered 3 lam)))) := by
    rw [Finset.sum_congr rfl hterm, herase, Finset.sum_pair (by decide), ← map_add]
  have hwave_w : waveOpND 3 w =
      globalPullback e (-(((2 / 9 : ℝ) : ℂ) • Up) -
        (2 : ℂ) • (stationaryLiftND 3 (∂_{e₁} (∂_{e₁} (radPowTempered 3 lam))) +
          stationaryLiftND 3 (∂_{e₂} (∂_{e₂} (radPowTempered 3 lam))))) := by
    change waveOpND 3 (globalPullback e U) = _
    rw [waveOpND_pullback_lorentzExchangeBoostND, hwaveU]
    change -globalPullback e (((2 / 9 : ℝ) : ℂ) • Up) -
      (2 : ℂ) • ∑ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin 3),
        ∂_{spaceUnitND 3 j} (∂_{spaceUnitND 3 j} w) = _
    rw [hsum_e, ← map_neg, ← globalPullback_smul, ← map_sub]
  have hlift_eq : -(((2 / 9 : ℝ) : ℂ) • Up) -
      (2 : ℂ) • (stationaryLiftND 3 (∂_{e₁} (∂_{e₁} (radPowTempered 3 lam))) +
        stationaryLiftND 3 (∂_{e₂} (∂_{e₂} (radPowTempered 3 lam)))) = κ • Up := by
    apply globalPullback_injective_nd e
    rw [← hwave_w, heq, ← globalPullback_smul]
  obtain ⟨η, _, hη_int_pos, _⟩ :=
    exists_nonneg_cutoff_integral_pos_nd (0 : ℝ) 1 zero_lt_one
  let c_norm : ℝ := (∫ t : ℝ, η t)⁻¹
  let η₁ : 𝓓((⊤ : Opens ℝ), ℝ) := c_norm • η
  have hη₁_int : (∫ t : ℝ, η₁ t) = 1 := by
    change (∫ t : ℝ, c_norm * η t) = 1
    rw [integral_const_mul]; exact inv_mul_cancel₀ hη_int_pos.ne'
  let T₀ : 𝓓'((⊤ : Opens (SpaceND 3)), ℂ) :=
    TemperedDistribution.toDistribution (⊤ : Opens (SpaceND 3)) (radPowTempered 3 lam)
  let S₀ : 𝓓'((⊤ : Opens (SpaceND 3)), ℂ) :=
    TemperedDistribution.toDistribution (⊤ : Opens (SpaceND 3)) (radPowTempered 3 ((4 : ℝ) * lam))
  have hpair_3d : ∀ ψ : 𝓓((⊤ : Opens (SpaceND 3)), ℝ),
      (-(2 / 9 : ℝ) : ℂ) * S₀ ψ -
        (2 : ℂ) * ((∂_{e₁} (∂_{e₁} T₀)) ψ + (∂_{e₂} (∂_{e₂} T₀)) ψ) = κ * S₀ ψ := by
    intro ψ
    let e₀ := WithLp.prodContinuousLinearEquiv 2 ℝ (SpaceND 3) ℝ
    let χ_prod : 𝓓((⊤ : Opens (SpaceND 3 × ℝ)), ℝ) :=
      TestFunction.prodSMulCLM η₁ (subset_univ _) ψ
    let φ : 𝓓((⊤ : Opens (SpaceTimeND 3)), ℝ) :=
      e₀.symm.transportTestFunction (mapsTo_univ _ _) χ_prod
    have hφ := congrFun (congrArg DFunLike.coe hlift_eq) φ
    simp only [sub_apply, neg_apply, add_apply, smul_apply, smul_eq_mul] at hφ
    rw [stationaryLiftND_pair_prodTestFunction η₁ hη₁_int ψ,
      stationaryLiftND_pair_prodTestFunction η₁ hη₁_int ψ,
      stationaryLiftND_pair_prodTestFunction η₁ hη₁_int ψ] at hφ
    simp only [TemperedDistribution.toDistribution_lineDerivOp] at hφ
    change (-(2 / 9 : ℝ) : ℂ) * S₀ ψ -
      (2 : ℂ) * ((∂_{e₁} (∂_{e₁} T₀)) ψ + (∂_{e₂} (∂_{e₂} T₀)) ψ) = κ * S₀ ψ
    linear_combination hφ
  let G : SpaceND 3 → ℝ := fun x ↦
    -(2 / 9 : ℝ) * ‖x‖ ^ ((4 : ℝ) * lam) -
      2 * (lam * (‖x‖ ^ (lam - 2) + (lam - 2) * ‖x‖ ^ (lam - 4) * (x 1) ^ 2) +
           lam * (‖x‖ ^ (lam - 2) + (lam - 2) * ‖x‖ ^ (lam - 4) * (x 2) ^ 2))
  have hreal_eq : ∀ ψ : 𝓓((⊤ : Opens (SpaceND 3)), ℝ),
      tsupport (ψ : SpaceND 3 → ℝ) ⊆ {x : SpaceND 3 | x ≠ 0} →
      (∫ x : SpaceND 3, ψ x * G x) =
        κ.re * ∫ x : SpaceND 3, ψ x * ‖x‖ ^ ((4 : ℝ) * lam) := by
    intro ψ hψ_supp
    have hS₀ : S₀ ψ = ((∫ x : SpaceND 3, ψ x * ‖x‖ ^ ((4 : ℝ) * lam) : ℝ) : ℂ) := by
      dsimp only [S₀]
      rw [radPowTempered_eq_integral_of_tsupport_subset_ne_zero (by omega)
        (by rw [hlam_eq]; norm_num), ← integral_complex_ofReal]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      by_cases hx : x ∈ tsupport (ψ : SpaceND 3 → ℝ)
      · have hx0 : x ≠ 0 := hψ_supp hx
        rw [radPowFun_of_ne_zero (((4 : ℝ) * lam : ℝ) : ℂ) hx0,
          ← Complex.ofReal_cpow (norm_nonneg x), Complex.real_smul, ← Complex.ofReal_mul]
      · simp [image_eq_zero_of_notMem_tsupport hx]
    have hT₀_dir : ∀ (j : Fin 3),
        (∂_{EuclideanSpace.single j (1 : ℝ)} (∂_{EuclideanSpace.single j (1 : ℝ)} T₀)) ψ =
          ((∫ x : SpaceND 3, ψ x *
            (lam * (‖x‖ ^ (lam - 2) + (lam - 2) * ‖x‖ ^ (lam - 4) * (x j) ^ 2)) : ℝ) : ℂ) := by
      intro j
      let v : SpaceND 3 := EuclideanSpace.single j (1 : ℝ)
      have hderiv_distr : (∂_{v} (∂_{v} T₀)) ψ = T₀ (∂_{v} (∂_{v} ψ)) := by
        simp [Distribution.lineDerivOp_apply_apply, map_neg]
      rw [hderiv_distr]
      dsimp only [T₀]
      rw [radPowTempered_eq_integral_of_tsupport_subset_ne_zero (by omega)
        (by rw [hlam_eq]; norm_num),
        integral_lineDeriv_lineDeriv_smul_of_contDiffOn ψ isOpen_ne hψ_supp
          (contDiffOn_radPowFun_ne_zero 3 lam) v,
        ← integral_complex_ofReal]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      by_cases hx : x ∈ tsupport (ψ : SpaceND 3 → ℝ)
      · dsimp only [v]
        rw [second_fderiv_radPowFun_coord lam j (hψ_supp hx),
          Complex.real_smul, ← Complex.ofReal_mul]
      · simp [image_eq_zero_of_notMem_tsupport hx]
    have h1 := hT₀_dir 1
    have h2 := hT₀_dir 2
    have hint_rpow : ∀ α : ℝ, Integrable (fun x : SpaceND 3 ↦ ψ x * ‖x‖ ^ α) volume := fun α ↦ by
      have hcont : ContinuousOn (fun x : SpaceND 3 ↦ ‖x‖ ^ α) {x : SpaceND 3 | x ≠ 0} :=
        fun x hx ↦ (continuous_norm.continuousAt.rpow_const
          (Or.inl (norm_ne_zero_iff.mpr hx))).continuousWithinAt
      exact integrable_of_continuousOn_tsupport ψ (hcont.mono hψ_supp)
    have hint_coord : ∀ j : Fin 3,
        Integrable (fun x : SpaceND 3 ↦
          ψ x * (lam * (‖x‖ ^ (lam - 2) + (lam - 2) * ‖x‖ ^ (lam - 4) * (x j) ^ 2))) volume :=
      fun j ↦ by
        have hcont : ContinuousOn (fun x : SpaceND 3 ↦
            lam * (‖x‖ ^ (lam - 2) + (lam - 2) * ‖x‖ ^ (lam - 4) * (x j) ^ 2))
            {x : SpaceND 3 | x ≠ 0} := fun x hx ↦ by
          have hn2 : ContinuousAt (fun y : SpaceND 3 ↦ ‖y‖ ^ (lam - 2)) x :=
            continuous_norm.continuousAt.rpow_const (Or.inl (norm_ne_zero_iff.mpr hx))
          have hn4 : ContinuousAt (fun y : SpaceND 3 ↦ ‖y‖ ^ (lam - 4)) x :=
            continuous_norm.continuousAt.rpow_const (Or.inl (norm_ne_zero_iff.mpr hx))
          have hxj : ContinuousAt (fun y : SpaceND 3 ↦ y j) x :=
            (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) j).continuousAt
          exact (continuousAt_const.mul (hn2.add ((continuousAt_const.mul hn4).mul (hxj.pow 2))))
            |>.continuousWithinAt
        exact integrable_of_continuousOn_tsupport ψ (hcont.mono hψ_supp)
    have hp := hpair_3d ψ
    change (-(2 / 9 : ℝ) : ℂ) * S₀ ψ -
      (2 : ℂ) * ((∂_{EuclideanSpace.single (1 : Fin 3) (1 : ℝ)}
        (∂_{EuclideanSpace.single (1 : Fin 3) (1 : ℝ)} T₀)) ψ +
        (∂_{EuclideanSpace.single (2 : Fin 3) (1 : ℝ)}
          (∂_{EuclideanSpace.single (2 : Fin 3) (1 : ℝ)} T₀)) ψ) = κ * S₀ ψ at hp
    rw [hS₀, h1, h2] at hp
    have hcomb : (∫ x : SpaceND 3, ψ x * G x) =
        -(2 / 9 : ℝ) * (∫ x : SpaceND 3, ψ x * ‖x‖ ^ ((4 : ℝ) * lam)) -
          2 * ((∫ x : SpaceND 3, ψ x * (lam * (‖x‖ ^ (lam - 2) +
              (lam - 2) * ‖x‖ ^ (lam - 4) * (x 1) ^ 2))) +
            (∫ x : SpaceND 3, ψ x * (lam * (‖x‖ ^ (lam - 2) +
              (lam - 2) * ‖x‖ ^ (lam - 4) * (x 2) ^ 2)))) := by
      have h1_int := (hint_rpow ((4 : ℝ) * lam)).const_mul (-(2 / 9 : ℝ))
      have h2_int : Integrable (fun x : SpaceND 3 ↦
          2 * (ψ x * (lam * (‖x‖ ^ (lam - 2) +
              (lam - 2) * ‖x‖ ^ (lam - 4) * (x 1) ^ 2))) +
          2 * (ψ x * (lam * (‖x‖ ^ (lam - 2) +
              (lam - 2) * ‖x‖ ^ (lam - 4) * (x 2) ^ 2)))) volume :=
        ((hint_coord 1).const_mul 2).add ((hint_coord 2).const_mul 2)
      have hG_eq : (fun x : SpaceND 3 ↦ ψ x * G x) = fun x : SpaceND 3 ↦
          -(2 / 9 : ℝ) * (ψ x * ‖x‖ ^ ((4 : ℝ) * lam)) -
            (2 * (ψ x * (lam * (‖x‖ ^ (lam - 2) +
                (lam - 2) * ‖x‖ ^ (lam - 4) * (x 1) ^ 2))) +
             2 * (ψ x * (lam * (‖x‖ ^ (lam - 2) +
                (lam - 2) * ‖x‖ ^ (lam - 4) * (x 2) ^ 2)))) := by
        ext x; dsimp only [G]; ring
      rw [hG_eq, integral_sub h1_int h2_int,
        integral_add ((hint_coord 1).const_mul 2) ((hint_coord 2).const_mul 2),
        integral_const_mul, integral_const_mul, integral_const_mul]
      ring
    have hre := congrArg Complex.re hp
    simp only [Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
      Complex.re_ofNat, Complex.im_ofNat, mul_zero, sub_zero, neg_zero, add_zero] at hre
    exact hcomb.trans hre
  have hG_cont : ∀ x₀ : SpaceND 3, x₀ ≠ 0 → ContinuousAt G x₀ := fun x₀ hx₀ ↦ by
    have hn4l : ContinuousAt (fun y : SpaceND 3 ↦ ‖y‖ ^ ((4 : ℝ) * lam)) x₀ :=
      continuous_norm.continuousAt.rpow_const (Or.inl (norm_ne_zero_iff.mpr hx₀))
    have hn2 : ContinuousAt (fun y : SpaceND 3 ↦ ‖y‖ ^ (lam - 2)) x₀ :=
      continuous_norm.continuousAt.rpow_const (Or.inl (norm_ne_zero_iff.mpr hx₀))
    have hn4 : ContinuousAt (fun y : SpaceND 3 ↦ ‖y‖ ^ (lam - 4)) x₀ :=
      continuous_norm.continuousAt.rpow_const (Or.inl (norm_ne_zero_iff.mpr hx₀))
    have hx1 : ContinuousAt (fun y : SpaceND 3 ↦ y 1) x₀ :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1).continuousAt
    have hx2 : ContinuousAt (fun y : SpaceND 3 ↦ y 2) x₀ :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).continuousAt
    exact (continuousAt_const.mul hn4l).sub (continuousAt_const.mul
      ((continuousAt_const.mul (hn2.add ((continuousAt_const.mul hn4).mul (hx1.pow 2)))).add
        (continuousAt_const.mul (hn2.add ((continuousAt_const.mul hn4).mul (hx2.pow 2))))))
  have hball_pos : ∀ (x₀ : SpaceND 3) (ρ : ℝ) (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1 / 2)
      (hx₀_norm : ‖x₀‖ = 1),
      ∃ ψ : 𝓓((⊤ : Opens (SpaceND 3)), ℝ),
        (∀ x : SpaceND 3, 0 ≤ ψ x) ∧
        (0 < ∫ x : SpaceND 3, ψ x) ∧
        tsupport (ψ : SpaceND 3 → ℝ) ⊆ Metric.ball x₀ ρ ∧
        tsupport (ψ : SpaceND 3 → ℝ) ⊆ {x : SpaceND 3 | x ≠ 0} ∧
        (0 < ∫ x : SpaceND 3, ψ x * ‖x‖ ^ ((4 : ℝ) * lam)) := by
    intro x₀ ρ hρ_pos hρ_le hx₀_norm
    obtain ⟨ψ, hψ_nn, hψ_int_pos, hψ_sub⟩ :=
      exists_nonneg_cutoff_integral_pos_nd x₀ ρ hρ_pos
    have hne0 : tsupport (ψ : SpaceND 3 → ℝ) ⊆ {x : SpaceND 3 | x ≠ 0} := fun x hx ↦ by
      have hb : ‖x - x₀‖ < ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hψ_sub hx
      have hlow : 1 / 2 ≤ ‖x‖ := by
        have := norm_sub_norm_le x₀ x; rw [norm_sub_rev] at this; linarith
      have hpos : (0 : ℝ) < ‖x‖ := by linarith
      exact norm_ne_zero_iff.mp hpos.ne'
    have hup : ∀ x ∈ tsupport (ψ : SpaceND 3 → ℝ),
        (3 / 2 : ℝ) ^ ((4 : ℝ) * lam) ≤ ‖x‖ ^ ((4 : ℝ) * lam) := fun x hx ↦ by
      have hb : ‖x - x₀‖ < ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hψ_sub hx
      have hx_up : ‖x‖ ≤ 3 / 2 := by
        have := norm_add_le x₀ (x - x₀); simpa [sub_add_cancel] using this.trans (by linarith)
      exact Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr (hne0 hx)) hx_up
        (by rw [hlam_eq]; norm_num)
    let c₀ : ℝ := (3 / 2 : ℝ) ^ ((4 : ℝ) * lam)
    have hint_f : Integrable (fun x : SpaceND 3 ↦ ψ x * ‖x‖ ^ ((4 : ℝ) * lam)) volume := by
      have hcont : ContinuousOn (fun x : SpaceND 3 ↦ ‖x‖ ^ ((4 : ℝ) * lam))
          {x : SpaceND 3 | x ≠ 0} := fun x hx ↦
        (continuous_norm.continuousAt.rpow_const
          (Or.inl (norm_ne_zero_iff.mpr hx))).continuousWithinAt
      exact integrable_of_continuousOn_tsupport ψ (hcont.mono hne0)
    have hle : c₀ * ∫ x : SpaceND 3, ψ x ≤ ∫ x : SpaceND 3, ψ x * ‖x‖ ^ ((4 : ℝ) * lam) := by
      rw [← integral_const_mul]
      refine integral_mono (ψ.continuous.integrable_of_hasCompactSupport
        ψ.hasCompactSupport |>.const_mul c₀) hint_f fun x ↦ ?_
      by_cases hx : x ∈ tsupport (ψ : SpaceND 3 → ℝ)
      · rw [mul_comm c₀]; exact mul_le_mul_of_nonneg_left (hup x hx) (hψ_nn x)
      · simp [image_eq_zero_of_notMem_tsupport hx]
    have hc₀_pos : 0 < c₀ := Real.rpow_pos_of_pos (by norm_num) _
    exact ⟨ψ, hψ_nn, hψ_int_pos, hψ_sub, hne0, by nlinarith⟩
  have hint_G : ∀ (ψ : 𝓓((⊤ : Opens (SpaceND 3)), ℝ)),
      tsupport (ψ : SpaceND 3 → ℝ) ⊆ {x : SpaceND 3 | x ≠ 0} →
      Integrable (fun x : SpaceND 3 ↦ ψ x * G x) volume := fun ψ hne0 ↦
    integrable_of_continuousOn_tsupport ψ fun x hx ↦ (hG_cont x (hne0 hx)).continuousWithinAt
  -- Point A: `x_A = (1, 0, 0)`, `G x_A = 22 / 9 > 0`
  let x_A : SpaceND 3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have hxA_norm : ‖x_A‖ = 1 := by rw [PiLp.norm_single, norm_one]
  have hxA_pos : (0 : ℝ) < ‖x_A‖ := by linarith
  have hxA_ne : x_A ≠ 0 := norm_ne_zero_iff.mp hxA_pos.ne'
  have hxA_val : G x_A = 22 / 9 := by
    have h1 : x_A 1 = 0 := by simp [x_A]
    have h2 : x_A 2 = 0 := by simp [x_A]
    dsimp only [G]
    rw [hxA_norm, h1, h2, hlam_eq]
    norm_num
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp (hG_cont x_A hxA_ne) 1 zero_lt_one
  obtain ⟨ψ₁, hψ₁_nn, hψ₁_int_pos, hψ₁_sub, hψ₁_ne0, hψ₁_den_pos⟩ :=
    hball_pos x_A (min δ₁ (1 / 2)) (lt_min hδ₁_pos (by norm_num)) (min_le_right _ _) hxA_norm
  have hψ₁_num_pos : 0 < ∫ x : SpaceND 3, ψ₁ x * G x := by
    have hle : (1 : ℝ) * ∫ x : SpaceND 3, ψ₁ x ≤ ∫ x : SpaceND 3, ψ₁ x * G x := by
      rw [← integral_const_mul]
      refine integral_mono (ψ₁.continuous.integrable_of_hasCompactSupport
        ψ₁.hasCompactSupport |>.const_mul 1) (hint_G ψ₁ hψ₁_ne0) fun x ↦ ?_
      by_cases hx : x ∈ tsupport (ψ₁ : SpaceND 3 → ℝ)
      · have hdist : dist x x_A < δ₁ :=
          lt_of_lt_of_le (Metric.mem_ball.mp (hψ₁_sub hx)) (min_le_left _ _)
        have hGx : 1 ≤ G x := by
          have habs : |G x - G x_A| < 1 := by simpa [Real.dist_eq] using hδ₁ hdist
          linarith [abs_lt.mp habs]
        rw [one_mul]
        exact le_mul_of_one_le_right (hψ₁_nn x) hGx
      · simp [image_eq_zero_of_notMem_tsupport hx]
    linarith
  have hκ_pos : 0 < κ.re := by
    have heqA := hreal_eq ψ₁ hψ₁_ne0
    by_contra hle
    push Not at hle
    have hmul : κ.re * ∫ x : SpaceND 3, ψ₁ x * ‖x‖ ^ ((4 : ℝ) * lam) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle hψ₁_den_pos.le
    linarith
  -- Point B: `x_B = (0, 1, 0)`, `G x_B = -10 / 9 < 0`
  let x_B : SpaceND 3 := EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
  have hxB_norm : ‖x_B‖ = 1 := by rw [PiLp.norm_single, norm_one]
  have hxB_pos : (0 : ℝ) < ‖x_B‖ := by linarith
  have hxB_ne : x_B ≠ 0 := norm_ne_zero_iff.mp hxB_pos.ne'
  have hxB_val : G x_B = -10 / 9 := by
    have h1 : x_B 1 = 1 := by simp [x_B]
    have h2 : x_B 2 = 0 := by simp [x_B]
    dsimp only [G]
    rw [hxB_norm, h1, h2, hlam_eq]
    norm_num
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ :=
    Metric.continuousAt_iff.mp (hG_cont x_B hxB_ne) (1 / 2) (by norm_num)
  obtain ⟨ψ₂, hψ₂_nn, hψ₂_int_pos, hψ₂_sub, hψ₂_ne0, hψ₂_den_pos⟩ :=
    hball_pos x_B (min δ₂ (1 / 2)) (lt_min hδ₂_pos (by norm_num)) (min_le_right _ _) hxB_norm
  have hψ₂_num_neg : ∫ x : SpaceND 3, ψ₂ x * G x < 0 := by
    have hle : ∫ x : SpaceND 3, ψ₂ x * G x ≤ (-1 / 2 : ℝ) * ∫ x : SpaceND 3, ψ₂ x := by
      rw [← integral_const_mul]
      refine integral_mono (hint_G ψ₂ hψ₂_ne0) (ψ₂.continuous.integrable_of_hasCompactSupport
        ψ₂.hasCompactSupport |>.const_mul (-1 / 2)) fun x ↦ ?_
      by_cases hx : x ∈ tsupport (ψ₂ : SpaceND 3 → ℝ)
      · have hdist : dist x x_B < δ₂ :=
          lt_of_lt_of_le (Metric.mem_ball.mp (hψ₂_sub hx)) (min_le_left _ _)
        have hGx : G x ≤ -1 / 2 := by
          have habs : |G x - G x_B| < 1 / 2 := by simpa [Real.dist_eq] using hδ₂ hdist
          linarith [abs_lt.mp habs]
        rw [mul_comm (-1 / 2 : ℝ)]
        exact mul_le_mul_of_nonneg_left hGx (hψ₂_nn x)
      · simp [image_eq_zero_of_notMem_tsupport hx]
    linarith
  have hκ_neg : κ.re < 0 := by
    have heqB := hreal_eq ψ₂ hψ₂_ne0
    by_contra hge
    push Not at hge
    have hmul : 0 ≤ κ.re * ∫ x : SpaceND 3, ψ₂ x * ‖x‖ ^ ((4 : ℝ) * lam) :=
      mul_nonneg hge hψ₂_den_pos.le
    linarith
  linarith

/-- **Standing-hypothesis non-vacuity and finite-speed (`c = 2`) refutation of the printed
superluminal Lorentz exchange PDE (`Section 7`, lines 682–686)**:
at `n = 3 ≥ 3`, `p = 4 ≥ 2`, `λ = 2 / (1 - 4) = -2/3 < 0`, and finite superluminal speed `c = 2`
(`|c| > 1`), there exists rapidity `θ : ℝ` with `sinh θ = 1 / √3` and `cosh θ = 2 / √3`
realizing `w(x, t) = u_0((x_0 + 2 t) / √(2^2 - 1), x_1, x_2)` via `E_3(θ)^* (r^λ ⊗ 1)`, such that
all standing hypotheses of `Section 7` (lines 682–686) hold (`n < (n - 2) p`,
`r^λ ∈ L^1_loc(ℝ^3)`, `r^λ ∈ L^4_loc(ℝ^3)`, stationary PDE `□ (r^λ ⊗ 1) = (2/9) r^{4λ} ⊗ 1`,
`|2| > 1`, `w ≠ 0`, and `sing supp w = {(x, t) : x_0 + 2 t = 0 ∧ x_1 = 0 ∧ x_2 = 0}`), while
`□ w ≠ κ w^4` for every constant `κ : ℂ`. -/
theorem counterexample_lorentzExchangeND_printed_pde_finite_c :
    let lam : ℝ := 2 / (1 - (4 : ℝ))
    ∃ θ : ℝ,
      let e : SpaceTimeND 3 ≃L[ℝ] SpaceTimeND 3 := lorentzExchangeBoostND 3 (by omega) θ
      let w : 𝓓'((⊤ : Opens (SpaceTimeND 3)), ℂ) :=
        globalPullback e (stationaryLiftND 3 (radPowTempered 3 lam))
      let wp : 𝓓'((⊤ : Opens (SpaceTimeND 3)), ℂ) :=
        globalPullback e (stationaryLiftND 3 (radPowTempered 3 ((4 : ℝ) * lam)))
      (3 : ℕ) ≥ 3 ∧ (4 : ℕ) ≥ 2 ∧
      (3 : ℝ) < ((3 : ℝ) - 2) * (4 : ℝ) ∧
      lam < 0 ∧
      LocallyIntegrable (radPowFun 3 (lam : ℂ)) volume ∧
      LocallyIntegrable (fun x : SpaceND 3 ↦ ‖radPowFun 3 (lam : ℂ) x‖ ^ 4) volume ∧
      waveOpND 3 (stationaryLiftND 3 (radPowTempered 3 lam)) =
        (-(lam * (lam + (3 : ℝ) - 2) : ℝ) : ℂ) •
          stationaryLiftND 3 (radPowTempered 3 ((4 : ℝ) * lam)) ∧
      |(2 : ℝ)| > 1 ∧
      Real.sinh θ = 1 / Real.sqrt 3 ∧
      Real.cosh θ = 2 / Real.sqrt 3 ∧
      w ≠ 0 ∧
      w.singularSupport =
        {q : SpaceTimeND 3 |
          q.ofLp.1.ofLp 0 + 2 * q.ofLp.2 = 0 ∧
          q.ofLp.1.ofLp 1 = 0 ∧
          q.ofLp.1.ofLp 2 = 0} ∧
      ∀ κ : ℂ, waveOpND 3 w ≠ κ • wp := by
  intro lam
  obtain ⟨θ, hsinh, hcosh_raw⟩ := exists_rapidity_eq_nd (1 / Real.sqrt 3)
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hcosh : Real.cosh θ = 2 / Real.sqrt 3 := by
    rw [hcosh_raw]
    have h1 : (1 / Real.sqrt 3) ^ 2 + 1 = (2 / Real.sqrt 3) ^ 2 := by
      field_simp [hsqrt3_pos.ne']
      linarith
    rw [h1, Real.sqrt_sq (by positivity)]
  obtain ⟨_, _, hloc_u, hloc_up, _⟩ :=
    radPowFun_memLpLoc_and_pow_eq (n := 3) (p := 4) (by omega) (by omega) (by norm_num)
  have hwave := stationaryLiftND_radPow_solves_NLWnD (n := 3) (p := 4)
    (by omega) (by omega) (by norm_num)
  let e : SpaceTimeND 3 ≃L[ℝ] SpaceTimeND 3 := lorentzExchangeBoostND 3 (by omega) θ
  let w : 𝓓'((⊤ : Opens (SpaceTimeND 3)), ℂ) :=
    globalPullback e (stationaryLiftND 3 (radPowTempered 3 lam))
  have h0_mem : (0 : SpaceTimeND 3) ∈
      (stationaryLiftND 3 (radPowTempered 3 lam)).singularSupport := by
    rw [singularSupport_stationaryLiftND_radPow (n := 3) (by omega)
      (by dsimp [lam]; norm_num) (by dsimp [lam]; norm_num)]
    simp
  have hw_ne : w ≠ 0 := globalPullback_ne_zero_of_zero_mem_singularSupport_nd e h0_mem
  have hss_w : w.singularSupport =
      {q : SpaceTimeND 3 |
        q.ofLp.1.ofLp 0 + 2 * q.ofLp.2 = 0 ∧
        q.ofLp.1.ofLp 1 = 0 ∧
        q.ofLp.1.ofLp 2 = 0} := by
    dsimp only [w, e]
    rw [singularSupport_globalPullback,
      singularSupport_stationaryLiftND_radPow (n := 3) (by omega)
        (by dsimp [lam]; norm_num) (by dsimp [lam]; norm_num)]
    ext q
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, lorentzExchangeBoostND_fst_eq_zero_iff,
      hsinh, hcosh]
    have h0_iff :
        q.ofLp.1.ofLp ⟨0, by omega⟩ * (1 / Real.sqrt 3) + q.ofLp.2 * (2 / Real.sqrt 3) = 0 ↔
          q.ofLp.1.ofLp 0 + 2 * q.ofLp.2 = 0 := by
      have hmul :
          Real.sqrt 3 * (q.ofLp.1.ofLp ⟨0, by omega⟩ * (1 / Real.sqrt 3) +
            q.ofLp.2 * (2 / Real.sqrt 3)) = q.ofLp.1.ofLp 0 + 2 * q.ofLp.2 := by
        field_simp [hsqrt3_pos.ne']
        rfl
      constructor
      · intro h; rw [← hmul, h, mul_zero]
      · intro h
        have h' : Real.sqrt 3 * (q.ofLp.1.ofLp ⟨0, by omega⟩ * (1 / Real.sqrt 3) +
            q.ofLp.2 * (2 / Real.sqrt 3)) = 0 := by rw [hmul, h]
        exact (mul_eq_zero.mp h').resolve_left hsqrt3_pos.ne'
    have hperp_iff :
        (∀ j : Fin 3, j ≠ ⟨0, by omega⟩ → q.ofLp.1.ofLp j = 0) ↔
          (q.ofLp.1.ofLp 1 = 0 ∧ q.ofLp.1.ofLp 2 = 0) := by
      constructor
      · intro h; exact ⟨h 1 (by decide), h 2 (by decide)⟩
      · rintro ⟨h1, h2⟩ j hj
        fin_cases j
        · exact absurd rfl hj
        · exact h1
        · exact h2
    exact and_congr h0_iff hperp_iff
  refine ⟨θ, le_rfl, by omega, by norm_num, by dsimp [lam]; norm_num,
    hloc_u, hloc_up, hwave, by norm_num, hsinh, hcosh, hw_ne, hss_w,
    counterexample_lorentzExchangeND_printed_pde θ⟩

/-- **Anomalous propagation along arbitrary noncharacteristic rays in `n ≥ 3` dimensions**
(`Section 7`, lines 664–686): for any `n ≥ 3`, any Sobolev exponent `s < n / 2`, and any
velocity vector `v : SpaceND n` with `‖v‖ ≠ 1` (`‖v‖ < 1` subluminal or `1 < ‖v‖` superluminal),
there exist `λ < 0`, an integer `p ≥ 2` with `n < (n - 2) p`, and a spacetime linear automorphism
`e : SpaceTimeND n ≃L[ℝ] SpaceTimeND n` such that `U = e^* (r^λ ⊗ 1)` and the rescaled
normalized profile `u_A = A r^λ` (`A = (-\lambda(\lambda + n - 2))^{1/(p - 1)} > 0`,
`U_A = e^* (u_A ⊗ 1)`) satisfy:
* `r^λ, u_A ∈ H^s_loc(ℝ^n)` with `r^λ ∈ L^p_loc(ℝ^n)`, `(r^λ)^p ∈ L^1_loc(ℝ^n)`, and
  `U, U_A ∈ H^s_loc(ℝ^{n+1})`,
* `\mathrm{sing\,supp}(U) = \mathrm{sing\,supp}(U_A) = \{(x, t) : x = t v, t \in \mathbb{R}\}`, and
* `U` and `U_A` satisfy the transformed (and normalized) semilinear wave equations
  (`\Box U_A = + e^*(u_A^p ⊗ 1)` when `‖v‖ < 1`, and
  `\Box U_A = - e^*(u_A^p ⊗ 1) - 2 \sum_{j=2}^n \partial_{\tilde e_j}^2 U_A` when `1 < ‖v‖`,
  where `\tilde e_2, \dots, \tilde e_n` form an orthonormal basis of `v^\perp`). -/
theorem anomalousWaveND_anyRay {n : ℕ} (hn : 3 ≤ n) {s : ℝ} (hs : s < (n : ℝ) / 2)
    (v : SpaceND n) (hv : ‖v‖ ≠ 1) :
    ∃ (lam : ℝ) (p : ℕ) (e : SpaceTimeND n ≃L[ℝ] SpaceTimeND n)
      (transverse : Finset (SpaceTimeND n)),
      lam < 0 ∧ 2 ≤ p ∧ (n : ℝ) < ((n : ℝ) - 2) * (p : ℝ) ∧
      MemDistributionSobolevLoc s
        (TemperedDistribution.toDistribution (⊤ : Opens (SpaceND n)) (radPowTempered n lam)) ∧
      MemDistributionSobolevLoc s (stationaryLiftND n (radPowTempered n lam)) ∧
      MemDistributionSobolevLoc s
        (globalPullback e (stationaryLiftND n (radPowTempered n lam))) ∧
      LocallyIntegrable (radPowFun n (lam : ℂ)) volume ∧
      LocallyIntegrable (fun x : SpaceND n ↦ ‖radPowFun n (lam : ℂ) x‖ ^ p) volume ∧
      Distribution.singularSupport
        (globalPullback e (stationaryLiftND n (radPowTempered n lam))) =
        {q : SpaceTimeND n | q.ofLp.1 = q.ofLp.2 • v} ∧
      ((‖v‖ < 1 ∧
        waveOpND n (globalPullback e (stationaryLiftND n (radPowTempered n lam))) =
          (-(lam * (lam + (n : ℝ) - 2) : ℝ) : ℂ) •
            globalPullback e (stationaryLiftND n (radPowTempered n ((p : ℝ) * lam)))) ∨
       (1 < ‖v‖ ∧
        waveOpND n (globalPullback e (stationaryLiftND n (radPowTempered n lam))) =
          ((lam * (lam + (n : ℝ) - 2) : ℝ) : ℂ) •
            globalPullback e (stationaryLiftND n (radPowTempered n ((p : ℝ) * lam))) -
            (2 : ℂ) • ∑ w ∈ transverse,
              ∂_{w} (∂_{w}
                (globalPullback e (stationaryLiftND n (radPowTempered n lam)))) ∧
        transverse.card = n - 1 ∧
        (∀ w ∈ transverse, w.ofLp.2 = 0 ∧ ‖w.ofLp.1‖ = 1 ∧ inner ℝ w.ofLp.1 v = 0) ∧
        (∀ w₁ ∈ transverse, ∀ w₂ ∈ transverse, w₁ ≠ w₂ → inner ℝ w₁.ofLp.1 w₂.ofLp.1 = 0))) ∧
      let A : ℝ := (-(lam * (lam + (n : ℝ) - 2))) ^ ((1 : ℝ) / ((p : ℝ) - 1))
      let u_A : 𝓢'(SpaceND n, ℂ) := (A : ℂ) • radPowTempered n lam
      let U_A : 𝓓'((⊤ : Opens (SpaceTimeND n)), ℂ) :=
        globalPullback e (stationaryLiftND n u_A)
      0 < A ∧
      MemDistributionSobolevLoc s
        (TemperedDistribution.toDistribution (⊤ : Opens (SpaceND n)) u_A) ∧
      MemDistributionSobolevLoc s (stationaryLiftND n u_A) ∧
      MemDistributionSobolevLoc s U_A ∧
      Distribution.singularSupport
        (TemperedDistribution.toDistribution (⊤ : Opens (SpaceND n)) u_A) = {0} ∧
      U_A.singularSupport = {q : SpaceTimeND n | q.ofLp.1 = q.ofLp.2 • v} ∧
      ((‖v‖ < 1 ∧
        waveOpND n U_A =
          (1 : ℂ) • globalPullback e
            (stationaryLiftND n (((A ^ p : ℝ) : ℂ) • radPowTempered n ((p : ℝ) * lam)))) ∨
       (1 < ‖v‖ ∧
        waveOpND n U_A =
          (-1 : ℂ) • globalPullback e
            (stationaryLiftND n (((A ^ p : ℝ) : ℂ) • radPowTempered n ((p : ℝ) * lam))) -
            (2 : ℂ) • ∑ w ∈ transverse, ∂_{w} (∂_{w} U_A))) := by
  obtain ⟨lam, p, hlam, hp, hLp, hsob, hsoblift, hloc_u, hloc_up, _, _, hwave, hss,
    hA_pos, hsob_uA, hsoblift_uA, hss0_uA, _, hwave_uA⟩ := prop_NLWnD_repaired hn hs
  obtain ⟨R, hRv⟩ := exists_linearIsometryEquiv_map_eq_norm_smul_single (by omega : 1 ≤ n) v
  let i₀ : Fin n := ⟨0, by omega⟩
  let c : ℝ := ‖v‖
  have hc_nn : 0 ≤ c := norm_nonneg v
  have hAc_ne : (((-(lam * (lam + (n : ℝ) - 2))) ^ ((1 : ℝ) / ((p : ℝ) - 1)) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hA_pos.ne'
  have hray_iff : ∀ q : SpaceTimeND n,
      ((R q.ofLp.1).ofLp i₀ = q.ofLp.2 * c ∧ ∀ j : Fin n, j ≠ i₀ → (R q.ofLp.1).ofLp j = 0) ↔
        q.ofLp.1 = q.ofLp.2 • v := by
    intro q
    rw [← R.injective.eq_iff, map_smul, hRv, WithLp.ext_iff, funext_iff]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, euclideanSpace_single_apply, smul_eq_mul, i₀]
    constructor
    · rintro ⟨h0, hperp⟩ j
      split_ifs with hj
      · subst hj; simpa using h0
      · simpa using hperp j hj
    · intro h
      exact ⟨by simpa using h ⟨0, by omega⟩, fun j hj ↦ by simpa [hj] using h j⟩
  have hclear : ∀ (d x₀ t : ℝ), d ≠ 0 →
      (x₀ * (1 / d) + t * (-c / d) = 0 ↔ x₀ = t * c) := fun d x₀ t hd ↦ by
    constructor
    · intro h0
      have h1 : d * (x₀ * (1 / d) + t * (-c / d)) = 0 := by rw [h0]; ring
      have h2 : d * (x₀ * (1 / d) + t * (-c / d)) = x₀ - t * c := by field_simp [hd]; ring
      linarith
    · intro h0; rw [h0]; field_simp [hd]; ring
  rcases lt_or_gt_of_ne hv with hlt | hgt
  · have hc2 : 0 < 1 - c ^ 2 := by nlinarith
    let d : ℝ := Real.sqrt (1 - c ^ 2)
    have hd_pos : 0 < d := Real.sqrt_pos.mpr hc2
    have hd2 : d ^ 2 = 1 - c ^ 2 := Real.sq_sqrt hc2.le
    obtain ⟨θ, hsinh, hcosh⟩ := exists_rapidity_eq_nd (-c / d)
    have hcosh_eq : Real.cosh θ = 1 / d := by
      rw [hcosh]
      have h1 : (-c / d) ^ 2 + 1 = (1 / d) ^ 2 := by field_simp [hd_pos.ne']; linarith
      rw [h1, Real.sqrt_sq (by positivity)]
    let e : SpaceTimeND n ≃L[ℝ] SpaceTimeND n :=
      (spatialRotationSpacetimeND n R).trans (lorentzBoostND n (by omega) θ)
    have hss_unscaled :
        Distribution.singularSupport
          (globalPullback e (stationaryLiftND n (radPowTempered n lam))) =
          {q : SpaceTimeND n | q.ofLp.1 = q.ofLp.2 • v} := by
      rw [singularSupport_globalPullback, hss]
      ext q
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, e, ContinuousLinearEquiv.trans_apply,
        lorentzBoostND_fst_eq_zero_iff, spatialRotationSpacetimeND_apply, hcosh_eq, hsinh,
        hclear d _ _ hd_pos.ne']
      exact hray_iff q
    refine ⟨lam, p, e, ∅, hlam, hp, hLp, hsob, hsoblift,
      memDistributionSobolevLoc_globalPullback e hsoblift, hloc_u, hloc_up, hss_unscaled,
      Or.inl ⟨hlt, ?_⟩, ?_⟩
    · dsimp only [e]
      rw [globalPullback_trans, globalPullback_trans, waveOpND_pullback_spatialRotationSpacetimeND,
        waveOpND_pullback_lorentzBoostND, hwave]
      ext φ
      simp only [smul_apply, globalPullback_def, Distribution.compCLMOfContinuousLinearEquiv_apply,
        Complex.real_smul, smul_eq_mul]
      push_cast; ring
    · intro A u_A U_A
      have hUA_eq : U_A = (A : ℂ) •
          globalPullback e (stationaryLiftND n (radPowTempered n lam)) := by
        dsimp only [U_A, u_A]; rw [stationaryLiftND_smul, globalPullback_smul]
      refine ⟨hA_pos, hsob_uA, hsoblift_uA, memDistributionSobolevLoc_globalPullback e hsoblift_uA,
        hss0_uA, ?_, Or.inl ⟨hlt, ?_⟩⟩
      · rw [hUA_eq, singularSupport_smul_of_ne_zero hAc_ne, hss_unscaled]
      · dsimp only [U_A, e]
        rw [globalPullback_trans, globalPullback_trans,
          waveOpND_pullback_spatialRotationSpacetimeND, waveOpND_pullback_lorentzBoostND, hwave_uA]
        ext φ
        simp only [smul_apply, globalPullback_def,
          Distribution.compCLMOfContinuousLinearEquiv_apply, Complex.real_smul, smul_eq_mul]
        push_cast; ring
  · have hc2 : 0 < c ^ 2 - 1 := by nlinarith
    let d : ℝ := Real.sqrt (c ^ 2 - 1)
    have hd_pos : 0 < d := Real.sqrt_pos.mpr hc2
    have hd2 : d ^ 2 = c ^ 2 - 1 := Real.sq_sqrt hc2.le
    obtain ⟨θ, hsinh, hcosh⟩ := exists_rapidity_eq_nd (-1 / d)
    have hcosh_eq : Real.cosh θ = c / d := by
      rw [hcosh]
      have h1 : (-1 / d) ^ 2 + 1 = (c / d) ^ 2 := by field_simp [hd_pos.ne']; linarith
      rw [h1, Real.sqrt_sq (by positivity)]
    let e : SpaceTimeND n ≃L[ℝ] SpaceTimeND n :=
      (spatialRotationSpacetimeND n R).trans (lorentzExchangeBoostND n (by omega) θ)
    let transverse : Finset (SpaceTimeND n) :=
      (Finset.univ.erase i₀).map (rotatedSpaceUnitEmb n R)
    have hss_unscaled :
        Distribution.singularSupport
          (globalPullback e (stationaryLiftND n (radPowTempered n lam))) =
          {q : SpaceTimeND n | q.ofLp.1 = q.ofLp.2 • v} := by
      rw [singularSupport_globalPullback, hss]
      ext q
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, e, ContinuousLinearEquiv.trans_apply,
        lorentzExchangeBoostND_fst_eq_zero_iff, spatialRotationSpacetimeND_apply,
        hcosh_eq, hsinh, ← hray_iff q]
      refine and_congr_left' ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
      · have h1 : d * ((R q.ofLp.1).ofLp i₀ * (-1 / d) + q.ofLp.2 * (c / d)) = 0 := by
          rw [h0]; ring
        have h2 : d * ((R q.ofLp.1).ofLp i₀ * (-1 / d) + q.ofLp.2 * (c / d)) =
            -((R q.ofLp.1).ofLp i₀ - q.ofLp.2 * c) := by field_simp [hd_pos.ne']; ring
        linarith
      · rw [h0]; field_simp [hd_pos.ne']; ring
    have hsum_rot : ∀ W : 𝓓'((⊤ : Opens (SpaceTimeND n)), ℂ),
        (∑ w ∈ transverse, ∂_{w} (∂_{w} (globalPullback e W))) =
          globalPullback (spatialRotationSpacetimeND n R)
            (∑ j ∈ Finset.univ.erase i₀, ∂_{spaceUnitND n j} (∂_{spaceUnitND n j}
              (globalPullback (lorentzExchangeBoostND n (by omega) θ) W))) := by
      intro W
      dsimp only [transverse, e]
      rw [Finset.sum_map, globalPullback_trans, globalPullback_def, globalPullback_def]
      simp only [lineDerivOp_compCLMOfContinuousLinearEquiv, rotatedSpaceUnitEmb_apply,
        ContinuousLinearEquiv.apply_symm_apply]
      rw [← map_sum]
    have htrans_card : transverse.card = n - 1 := by
      dsimp only [transverse]
      rw [Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]
    have htrans_unit : ∀ w ∈ transverse,
        w.ofLp.2 = 0 ∧ ‖w.ofLp.1‖ = 1 ∧ inner ℝ w.ofLp.1 v = 0 := by
      intro w hw
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hw
      have hj_ne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
      have hw1 : (rotatedSpaceUnitEmb n R j).ofLp.1 =
          R.symm (EuclideanSpace.single j (1 : ℝ)) := rfl
      have hw2 : (rotatedSpaceUnitEmb n R j).ofLp.2 = 0 := rfl
      refine ⟨hw2, ?_, ?_⟩
      · rw [hw1, R.symm.norm_map, PiLp.norm_single, norm_one]
      · rw [hw1, ← R.inner_map_map, R.apply_symm_apply, hRv, inner_smul_right,
          EuclideanSpace.inner_single_left, euclideanSpace_single_apply,
          ite_eq_right_iff.mpr fun h ↦ absurd h hj_ne, mul_zero, mul_zero]
    have htrans_orth : ∀ w₁ ∈ transverse, ∀ w₂ ∈ transverse,
        w₁ ≠ w₂ → inner ℝ w₁.ofLp.1 w₂.ofLp.1 = 0 := by
      intro w₁ hw₁ w₂ hw₂ hne
      obtain ⟨j₁, _, rfl⟩ := Finset.mem_map.mp hw₁
      obtain ⟨j₂, _, rfl⟩ := Finset.mem_map.mp hw₂
      have hj_ne : j₁ ≠ j₂ := fun h ↦ hne (congrArg (rotatedSpaceUnitEmb n R) h)
      change inner ℝ (R.symm (EuclideanSpace.single j₁ (1 : ℝ)))
        (R.symm (EuclideanSpace.single j₂ (1 : ℝ))) = 0
      rw [R.symm.inner_map_map, EuclideanSpace.inner_single_left,
        euclideanSpace_single_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hj_ne, mul_zero]
    refine ⟨lam, p, e, transverse, hlam, hp, hLp, hsob, hsoblift,
      memDistributionSobolevLoc_globalPullback e hsoblift, hloc_u, hloc_up, hss_unscaled,
      Or.inr ⟨hgt, ?_, htrans_card, htrans_unit, htrans_orth⟩, ?_⟩
    · rw [hsum_rot]
      dsimp only [e]
      rw [globalPullback_trans, waveOpND_pullback_spatialRotationSpacetimeND,
        waveOpND_pullback_lorentzExchangeBoostND, hwave, globalPullback_trans]
      ext φ
      simp only [sub_apply, neg_apply, smul_apply, globalPullback_def,
        Distribution.compCLMOfContinuousLinearEquiv_apply, Complex.real_smul, smul_eq_mul]
      push_cast; ring
    · intro A u_A U_A
      have hUA_eq : U_A = (A : ℂ) •
          globalPullback e (stationaryLiftND n (radPowTempered n lam)) := by
        dsimp only [U_A, u_A]; rw [stationaryLiftND_smul, globalPullback_smul]
      refine ⟨hA_pos, hsob_uA, hsoblift_uA, memDistributionSobolevLoc_globalPullback e hsoblift_uA,
        hss0_uA, ?_, Or.inr ⟨hgt, ?_⟩⟩
      · rw [hUA_eq, singularSupport_smul_of_ne_zero hAc_ne, hss_unscaled]
      · dsimp only [U_A]
        rw [hsum_rot]
        dsimp only [e]
        rw [globalPullback_trans, waveOpND_pullback_spatialRotationSpacetimeND,
          waveOpND_pullback_lorentzExchangeBoostND, hwave_uA, globalPullback_trans]
        ext φ
        simp only [sub_apply, neg_apply, smul_apply, globalPullback_def,
          Distribution.compCLMOfContinuousLinearEquiv_apply, Complex.real_smul, smul_eq_mul]
        push_cast; ring

end AnomalousWavePropagationND

end Papers.arxiv_2302_13772
