module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Doyon, Friedrich Hübner, Takato
   Yoshimura, "Generalised $T\bar{T}$-deformations of classical free particles",
   arXiv:2312.14855 (v1), https://arxiv.org/abs/2312.14855. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_14855.SystemDefs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Geometry.Symplectic.Hamiltonian.Standard

/-!
# Finite-Range Liouville Integrability, Conserved Currents, and Factorised Scattering

This module formalizes the conservation, locality, and tracer-integrability results of Section 3
together with the cluster-separation, Liouville-integrability, and elastic factorised scattering
proofs of Sections 4.2–4.3 (completing the dynamical summary theorem of Section 2.1) for
Doyon–Hübner–Yoshimura (`arXiv:2312.14855v1`), under standard Lean axioms.

## Main declarations

- `hasDerivAt_integral_Ici_schwartz`, `integral_Ici_derivCLM_schwartz`,
  `particleCurrent_isConservedCurrent`, `poissonBracket_particleDensity_Current_eq_zero_of_sep`
- `functionallyIndependent_powerSum`, `isFiniteRangeLiouvilleIntegrable_of_tracer`,
  `particleCurrent_pow_eq_of_poissonBracket_eq_zero`, `continuumCurrent_conservation`
- `asymptoticTheta_permPhase`, `asymptoticY_permPhase`, `isRelabellingInvariant_hamiltonian`,
  `asymptoticTheta_one_apply`, `asymptoticTheta_subPhase_of_bipartition`,
  `fderiv_asymptoticTheta_cross_eq_zero`, `asymptoticTheta_clusterPartition`
- `betheCharge`, `betheQuasiPotential`, `hasFiniteRangePotentialAt_betheQuasiPotential`,
  `hasFiniteRangeInteractionAt_betheCharge`, `impactXPlus`, `impactXMinus`,
  `betheAsymptoticScattering`, `isFiniteRangeTracerDynamics_hamiltonian`,
  `hasElasticFactorisedScattering_hamiltonian`, `isFiniteRangeLiouvilleIntegrable_hamiltonian`,
  `dynamics_summary`, `poissonBracket_betheDensity_Current_eq_zero_of_sep`,
  `poissonBracket_continuumDensity_Current_eq_zero_of_sep`

## Source correspondence

- `main.tex`: Section 2.1 (`Theorem \ref{thsummary}`, lines
  280–342), Section 3.1.1 (`\eqref{integratedq}`, `\eqref{cont}`, `\eqref{defqgeneral}`,
  `\eqref{defjgeneral}`, `Lemma \ref{lemlocality}`, lines 565–616), Section 3.2.1
  (`\eqref{Qtheta}`–`\eqref{qtheta}`, lines 662–710), Section 4.2 (`Lemma \ref{lemtheta}`,
  `Corollary 4.3`, Proof of `Theorem \ref{thsummary}b`, lines 965–1018), Section 4.3 (`\eqref{xpm}`,
  Proof of `Theorem \ref{thsummary}c`, lines 1019–1045).

## Formalization notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2312_14855

open ContinuousLinearMap Filter MeasureTheory Set
open scoped BigOperators ContDiff Gradient InnerProductSpace Topology

/-! ### 1. Schwartz Tail Identities, Continuity Equation, and Current Locality -/

private abbrev basisX {N : ℕ} (i : Fin N) : V N × V N := (EuclideanSpace.single i 1, 0)
private abbrev basisP {N : ℕ} (i : Fin N) : V N × V N := (0, EuclideanSpace.single i 1)
private abbrev projCoord {N : ℕ} (i : Fin N) : V N →L[ℝ] ℝ := EuclideanSpace.proj i

private lemma abs_apply_le_norm {N : ℕ} (v : V N) (i : Fin N) : |v i| ≤ ‖v‖ := by
  simpa [EuclideanSpace.inner_single_right, PiLp.norm_single] using
    abs_real_inner_le_norm v (EuclideanSpace.single i (1 : ℝ))

private lemma integral_Ici_eq_sub_intervalIntegral (f : SchwartzMap ℝ ℝ) (x₀ : ℝ) :
    (∫ x in Ici x₀, (f x : ℝ)) = (∫ x in Ici (0 : ℝ), (f x : ℝ)) - ∫ x in (0 : ℝ)..x₀, f x := by
  have hf : Integrable (f : ℝ → ℝ) := f.integrable
  rw [MeasureTheory.integral_Ici_eq_integral_Ioi, MeasureTheory.integral_Ici_eq_integral_Ioi]
  rcases le_total 0 x₀ with hx₀ | hx₀
  · rw [intervalIntegral.integral_of_le hx₀, eq_sub_iff_add_eq', ← MeasureTheory.setIntegral_union
      (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hf.integrableOn hf.integrableOn,
      Ioc_union_Ioi_eq_Ioi hx₀]
  · rw [intervalIntegral.integral_of_ge hx₀, sub_neg_eq_add, add_comm,
      ← MeasureTheory.setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        hf.integrableOn hf.integrableOn, Ioc_union_Ioi_eq_Ioi hx₀]

/-- Derivative of the upper tail integral $x_0 \mapsto \int_{x_0}^\infty f(x)\,\mathrm{d}x$ of a
real Schwartz function $f \in \mathcal{S}(\mathbb{R}, \mathbb{R})$. -/
theorem hasDerivAt_integral_Ici_schwartz (f : SchwartzMap ℝ ℝ) (x₀ : ℝ) :
    HasDerivAt (fun u ↦ ∫ x in Ici u, (f x : ℝ)) (-f x₀) x₀ := by
  rw [funext (integral_Ici_eq_sub_intervalIntegral f)]
  simpa using ((hasDerivAt_const x₀ (∫ x in Ici (0 : ℝ), (f x : ℝ))).fun_sub
    (f.continuous.integral_hasStrictDerivAt 0 x₀).hasDerivAt)

private lemma atTop_le_cocompact_real : (atTop : Filter ℝ) ≤ cocompact ℝ := by
  rw [Filter.hasBasis_cocompact.ge_iff]; intro K hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
  refine eventually_atTop.2 ⟨R + 1, fun x hx hxK ↦ ?_⟩
  linarith [le_abs_self x, (by simpa [Real.closedBall_eq_Icc, abs_le] using hR hxK : |x| ≤ R)]

/-- Fundamental theorem of calculus on $[x_0, \infty)$ for the derivative of a real Schwartz
function: $\int_{x_0}^\infty f'(x)\,\mathrm{d}x = -f(x_0)$. -/
theorem integral_Ici_derivCLM_schwartz (f : SchwartzMap ℝ ℝ) (x₀ : ℝ) :
    (∫ x in Ici x₀, (SchwartzMap.derivCLM ℝ ℝ f) x) = -f x₀ := by
  rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
  simpa using MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun x _ ↦ by simpa [SchwartzMap.derivCLM_apply] using f.hasDerivAt x)
    (SchwartzMap.derivCLM ℝ ℝ f).integrable.integrableOn
    (f.tendsto_cocompact.mono_left atTop_le_cocompact_real)

private lemma contDiff_two_integral_Ici_schwartz (f : SchwartzMap ℝ ℝ) :
    ContDiff ℝ 2 (fun u ↦ ∫ x in Ici u, (f x : ℝ)) := by
  have hd := hasDerivAt_integral_Ici_schwartz f
  change ContDiff ℝ ((1 + 1 : ℕ) : WithTop ℕ∞) (fun u ↦ ∫ x in Ici u, (f x : ℝ))
  rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
  refine ⟨fun u ↦ (hd u).differentiableAt, fun h ↦ by simp at h, ?_⟩
  rw [show deriv (fun u ↦ ∫ x in Ici u, (f x : ℝ)) = fun u ↦ -f u from funext fun u ↦ (hd u).deriv]
  exact (f.smooth 1).neg

private lemma hasFDerivAt_coprod_of_differentiableAt {N : ℕ} {F : V N × V N → ℝ} {z : V N × V N}
    (hF : DifferentiableAt ℝ F z) : HasFDerivAt F
      ((innerSL ℝ (WithLp.toLp 2 fun k ↦ fderiv ℝ F z (basisX k))).coprod
        (innerSL ℝ (WithLp.toLp 2 fun k ↦ fderiv ℝ F z (basisP k)))) z := by
  refine hF.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun ⟨v₁, v₂⟩ ↦ ?_)
  have hv : (v₁, v₂) = (∑ k : Fin N, v₁ k • basisX k) + ∑ k : Fin N, v₂ k • basisP k := by
    apply Prod.ext <;> ext j <;> simp [basisX, basisP, Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
  conv_lhs => rw [hv]
  simp only [map_add, map_sum, map_smul, smul_eq_mul, coprod_apply, innerSL_apply_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial]

private lemma poissonBracket_eq_sum_fderiv {N : ℕ} {F G : V N × V N → ℝ} {z : V N × V N}
    (hF : DifferentiableAt ℝ F z) (hG : DifferentiableAt ℝ G z) :
    (TauCeti.stdSymplecticForm (V := V N)).poissonBracket F G z = ∑ k : Fin N,
      (fderiv ℝ F z (basisX k) * fderiv ℝ G z (basisP k) -
        fderiv ℝ F z (basisP k) * fderiv ℝ G z (basisX k)) := by
  rw [TauCeti.stdSymplecticForm_poissonBracket (hasFDerivAt_coprod_of_differentiableAt hF)
    (hasFDerivAt_coprod_of_differentiableAt hG)]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma poissonBracket_coord_fst_eq_fderiv {N : ℕ} (i : Fin N) (H : V N × V N → ℝ)
    (z : V N × V N) : (TauCeti.stdSymplecticForm (V := V N)).poissonBracket (fun w ↦ w.1 i) H z =
      fderiv ℝ H z (basisP i) := by
  have hF : HasFDerivAt (fun w : V N × V N ↦ w.1 i)
      ((innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).coprod (innerSL ℝ (0 : V N))) z :=
    ((projCoord i).comp (fst ℝ (V N) (V N))).hasFDerivAt.congr_fderiv
      (ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by simp [projCoord, EuclideanSpace.inner_single_left])
  rw [TauCeti.SymplecticForm.poissonBracket_eq_neg_fderiv,
    TauCeti.stdSymplecticForm_hamiltonianVectorField hF,
    show ((0 : V N), -EuclideanSpace.single i (1 : ℝ)) = -basisP i by ext <;> simp [basisP],
    map_neg, neg_neg]

private lemma poissonBracket_comp_left {N : ℕ} {φ : ℝ → ℝ} {F : V N × V N → ℝ}
    (G : V N × V N → ℝ) {z : V N × V N} (hφ : DifferentiableAt ℝ φ (F z))
    (hF : DifferentiableAt ℝ F z) :
    (TauCeti.stdSymplecticForm (V := V N)).poissonBracket (fun w ↦ φ (F w)) G z =
      deriv φ (F z) * (TauCeti.stdSymplecticForm (V := V N)).poissonBracket F G z := by
  simp only [TauCeti.SymplecticForm.poissonBracket_eq_fderiv]; change fderiv ℝ (φ ∘ F) z _ = _
  rw [(hφ.hasDerivAt.comp_hasFDerivAt z hF.hasFDerivAt).fderiv, smul_apply, smul_eq_mul]

private lemma poissonBracket_comp_right {N : ℕ} (F : V N × V N → ℝ) {ψ : ℝ → ℝ}
    {G : V N × V N → ℝ} {z : V N × V N} (hψ : DifferentiableAt ℝ ψ (G z))
    (hG : DifferentiableAt ℝ G z) :
    (TauCeti.stdSymplecticForm (V := V N)).poissonBracket F (fun w ↦ ψ (G w)) z =
      deriv ψ (G z) * (TauCeti.stdSymplecticForm (V := V N)).poissonBracket F G z := by
  rw [← TauCeti.SymplecticForm.neg_poissonBracket, poissonBracket_comp_left F hψ hG, ← mul_neg,
    TauCeti.SymplecticForm.neg_poissonBracket]

/-- Total charge recovery when pairing `particleDensity` against a test function equal to $1$ at
all particle positions. -/
theorem particleDensity_eq_sum_of_eq_one {N : ℕ} (A : Fin N → V N × V N → ℝ) (z : V N × V N)
    {f : SchwartzMap ℝ ℝ} (hf : ∀ i : Fin N, f (z.1 i) = 1) :
    particleDensity A z f = ∑ i : Fin N, A i z := by simp [particleDensity_apply, hf]

/-- Smoothness transfer from particle weights $A_i \in C^k(\mathbb{R}^{2N})$ to the smeared density
$z \mapsto \langle q, f \rangle(z)$. -/
theorem contDiff_particleDensity {N : ℕ} {k : ℕ∞} {A : Fin N → V N × V N → ℝ}
    (hA : ∀ i, ContDiff ℝ k (A i)) (f : SchwartzMap ℝ ℝ) :
    ContDiff ℝ k (fun z ↦ particleDensity A z f) := by
  rw [funext fun z ↦ particleDensity_apply A z f]
  exact ContDiff.sum fun i _ ↦ (hA i).mul <|
    (f.smooth k).comp ((projCoord i).contDiff.comp contDiff_fst)

/-- Smoothness transfer from $C^2$ Hamiltonian and particle weights to $C^1$ smeared currents
$z \mapsto \langle j, f \rangle(z)$. -/
theorem contDiff_particleCurrent {N : ℕ} {H : V N × V N → ℝ} (hH : ContDiff ℝ 2 H)
    {A : Fin N → V N × V N → ℝ} (hA : ∀ i, ContDiff ℝ 2 (A i)) (f : SchwartzMap ℝ ℝ) :
    ContDiff ℝ 1 (fun z ↦ particleCurrent H A z f) := by
  have hH_fd : ∀ v, ContDiff ℝ 1 (fun z ↦ fderiv ℝ H z v) := fun v ↦
    (hH.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hpb : ∀ i, ContDiff ℝ 1
      (fun z ↦ (TauCeti.stdSymplecticForm (V := V N)).poissonBracket (A i) H z) := fun i ↦ by
    rw [funext fun z ↦ poissonBracket_eq_sum_fderiv ((hA i).differentiable (by norm_num) z)
      (hH.differentiable (by norm_num) z)]
    exact ContDiff.sum fun k _ ↦
      ((((hA i).fderiv_right (by norm_num)).clm_apply contDiff_const).mul (hH_fd _)).sub
        ((((hA i).fderiv_right (by norm_num)).clm_apply contDiff_const).mul (hH_fd _))
  have hf_tail : ContDiff ℝ 1 (fun u ↦ ∫ x in Ici u, (f x : ℝ)) :=
    (contDiff_two_integral_Ici_schwartz f).of_le (by norm_num)
  rw [funext fun z ↦ (particleCurrent_apply H A z f).trans <|
    Finset.sum_congr rfl fun i _ ↦ by rw [poissonBracket_coord_fst_eq_fderiv]]
  exact ContDiff.sum fun i _ ↦
    (((hH_fd (basisP i)).mul ((hA i).of_le (by norm_num))).mul
      ((f.smooth 1).comp ((projCoord i).contDiff.comp contDiff_fst))).sub
      ((hpb i).mul (hf_tail.comp ((projCoord i).contDiff.comp contDiff_fst)))

/-- Distributional continuity equation $\{q, H\} + \partial_x j = 0$ for any Hamiltonian $H$ and
differentiable particle charge weights $A_i$. -/
theorem particleCurrent_isConservedCurrent {N : ℕ} (H : V N × V N → ℝ)
    {A : Fin N → V N × V N → ℝ} (hA : ∀ i, Differentiable ℝ (A i)) :
    IsConservedCurrent H (particleDensity A) (particleCurrent H A) := by
  rw [isConservedCurrent_iff]; intro f z
  have hterm : ∀ i : Fin N, HasFDerivAt (fun w : V N × V N ↦ A i w * f (w.1 i))
      (f (z.1 i) • fderiv ℝ (A i) z + (A i z * (SchwartzMap.derivCLM ℝ ℝ f) (z.1 i)) •
        ((projCoord i).comp (fst ℝ (V N) (V N)))) z := fun i ↦ by
    have hd : HasDerivAt (f : ℝ → ℝ) ((SchwartzMap.derivCLM ℝ ℝ f) (z.1 i)) (z.1 i) := by
      simpa [SchwartzMap.derivCLM_apply] using f.hasDerivAt (z.1 i)
    refine ((hA i z).hasFDerivAt.mul
      (hd.comp_hasFDerivAt z ((projCoord i).comp (fst ℝ (V N) (V N))).hasFDerivAt)).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ ?_)
    simp only [add_apply, smul_apply, comp_apply, coe_fst', projCoord, EuclideanSpace.coe_proj,
      Function.comp_apply, smul_eq_mul]; ring
  have hsum : HasFDerivAt (fun w ↦ particleDensity A w f) (∑ i : Fin N,
      (f (z.1 i) • fderiv ℝ (A i) z + (A i z * (SchwartzMap.derivCLM ℝ ℝ f) (z.1 i)) •
        ((projCoord i).comp (fst ℝ (V N) (V N))))) z := by
    rw [funext fun w ↦ particleDensity_apply A w f]; exact HasFDerivAt.fun_sum fun i _ ↦ hterm i
  rw [TauCeti.SymplecticForm.poissonBracket_eq_fderiv, hsum.fderiv,
    particleCurrent_apply, sum_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun i _ ↦ ?_; rw [integral_Ici_derivCLM_schwartz]
  have hx : ((projCoord i).comp (fst ℝ (V N) (V N)))
      ((TauCeti.stdSymplecticForm (V := V N)).hamiltonianVectorField H z) =
      (TauCeti.stdSymplecticForm (V := V N)).poissonBracket (fun w ↦ w.1 i) H z := by
    rw [TauCeti.SymplecticForm.poissonBracket_eq_fderiv]
    exact (((projCoord i).comp (fst ℝ (V N) (V N))).hasFDerivAt.fderiv).symm ▸ rfl
  simp only [add_apply, smul_apply, smul_eq_mul, hx,
    ← TauCeti.SymplecticForm.poissonBracket_eq_fderiv]; ring

private lemma fderiv_apply_eq_zero_of_const_along {N : ℕ} {Φ : V N × V N → ℝ} {z v : V N × V N}
    (hΦ : DifferentiableAt ℝ Φ z) {δ : ℝ} (hδ : 0 < δ)
    (hconst : ∀ s : ℝ, |s| < δ → Φ (z + s • v) = Φ z) : fderiv ℝ Φ z v = 0 := by
  have hline : HasDerivAt (fun s : ℝ ↦ z + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  have hΦ0 : HasFDerivAt Φ (fderiv ℝ Φ z) (z + (0 : ℝ) • v) := by simpa using hΦ.hasFDerivAt
  have hev : (fun s : ℝ ↦ Φ (z + s • v)) =ᶠ[𝓝 0] fun _ ↦ Φ z := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with s hs
    exact hconst s (by simpa [Real.dist_eq] using hs)
  exact (hΦ0.comp_hasDerivAt 0 hline).unique
    ((hasDerivAt_const (0 : ℝ) (Φ z)).congr_of_eventuallyEq hev)

private lemma norm_basis_smul_fst_le {N : ℕ} {m : Fin N} {v : V N × V N}
    (hv : v = basisX m ∨ v = basisP m) (s : ℝ) : ‖(s • v).1‖ ≤ |s| := by
  rcases hv with rfl | rfl
  · change ‖s • EuclideanSpace.single m (1 : ℝ)‖ ≤ |s|
    rw [norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]
  · simp [basisP]

private lemma norm_shift_fst_le {N : ℕ} {m : Fin N} {v : V N × V N}
    (hv : v = basisX m ∨ v = basisP m) (z : V N × V N) (s : ℝ) : ‖(z + s • v).1 - z.1‖ ≤ |s| := by
  rw [Prod.fst_add, add_sub_cancel_left]; exact norm_basis_smul_fst_le hv s

private lemma subPhase_add_basis_eq {N : ℕ} {I : Finset (Fin N)} {m : Fin N} (hm : m ∉ I)
    {v : V N × V N} (hv : v = basisX m ∨ v = basisP m) (z : V N × V N) (s : ℝ) :
    subPhase I (z + s • v) = subPhase I z := by
  have hne : ∀ r : Fin I.card, I.orderEmbOfFin rfl r ≠ m := fun r h ↦
    hm (h ▸ I.orderEmbOfFin_mem rfl r)
  rcases hv with rfl | rfl <;> apply Prod.ext <;> ext r <;>
    simp [subPhase_fst, subPhase_snd, subVec_apply, basisX, basisP, hne r]

private lemma fderiv_shift_eq_of_diff_const {N : ℕ} {Φ : V N × V N → ℝ} (hΦ : Differentiable ℝ Φ)
    {z shift vk : V N × V N} {δ : ℝ} (hδ : 0 < δ)
    (hconst : ∀ t : ℝ, |t| < δ →
      Φ (z + t • vk + shift) - Φ (z + t • vk) = Φ (z + shift) - Φ z) :
    fderiv ℝ Φ (z + shift) vk = fderiv ℝ Φ z vk := by
  have hshift : HasFDerivAt (fun u ↦ Φ (u + shift)) (fderiv ℝ Φ (z + shift)) z :=
    ((hΦ (z + shift)).hasFDerivAt.comp z ((hasFDerivAt_id z).add_const shift)).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ rfl)
  have hdiff_fd := hshift.fun_sub (hΦ z).hasFDerivAt
  have hzero := fderiv_apply_eq_zero_of_const_along hdiff_fd.differentiableAt hδ hconst
  rwa [hdiff_fd.fderiv, sub_apply, sub_eq_zero] at hzero

private lemma effectiveRange_pos_of_pos {N : ℕ} {ε : ℝ} (hε : 0 < ε) (x : V N) (m : Fin N) :
    0 < effectiveRange ε x := by
  have hJ : clusterOf ε x m ∈ clusterPartition ε x := mem_clusterPartition_iff.2 ⟨m, rfl⟩
  have hcard : (1 : ℝ) ≤ ((clusterOf ε x m).card : ℝ) := by
    exact_mod_cast Finset.one_le_card.2 ⟨m, self_mem_clusterOf ε x m⟩
  exact (mul_pos hε one_pos).trans_le
    ((mul_le_mul_of_nonneg_left hcard hε.le).trans (le_effectiveRange_of_mem hJ))

private lemma fderiv_cluster_indep_of_notMem {N : ℕ} {ε : ℝ} {H : V N × V N → ℝ}
    (hH : Differentiable ℝ H) {B : Fin N → V N × V N → ℝ} (hB : ∀ i, Differentiable ℝ (B i))
    {z : V N × V N} {r : ℝ} (hr : 0 < r) {Hloc : ∀ I : Finset (Fin N), V I.card × V I.card → ℝ}
    {Bloc : ∀ I : Finset (Fin N), Fin N → V I.card × V I.card → ℝ}
    (hH_loc : ∀ w, w.1 ∈ Metric.ball z.1 r →
      H w = ∑ I ∈ clusterPartition ε z.1, Hloc I (subPhase I w))
    (hB_loc : ∀ w, w.1 ∈ Metric.ball z.1 r →
      ∀ I ∈ clusterPartition ε z.1, ∀ i ∈ I, B i w = Bloc I i (subPhase I w))
    {I : Finset (Fin N)} (hI : I ∈ clusterPartition ε z.1) {i : Fin N} (hi : i ∈ I)
    {m : Fin N} (hm : m ∉ I) {v_m : V N × V N} (hvm : v_m = basisX m ∨ v_m = basisP m)
    {s : ℝ} (hs : |s| < r) :
    (TauCeti.stdSymplecticForm (V := V N)).poissonBracket (fun u ↦ u.1 i) H (z + s • v_m) =
        (TauCeti.stdSymplecticForm (V := V N)).poissonBracket (fun u ↦ u.1 i) H z ∧
      (TauCeti.stdSymplecticForm (V := V N)).poissonBracket (B i) H (z + s • v_m) =
        (TauCeti.stdSymplecticForm (V := V N)).poissonBracket (B i) H z := by
  set w := z + s • v_m
  have hw_norm : ‖w.1 - z.1‖ ≤ |s| := norm_shift_fst_le hvm z s
  have hw_ball : w.1 ∈ Metric.ball z.1 r := Metric.mem_ball.2 <| by
    rw [dist_eq_norm]; exact hw_norm.trans_lt hs
  have hz_ball : z.1 ∈ Metric.ball z.1 r := Metric.mem_ball_self hr
  have hδ : 0 < r - |s| := sub_pos.2 hs
  have htwo_balls : ∀ {k : Fin N} {vk : V N × V N} (hvk : vk = basisX k ∨ vk = basisP k)
      {t : ℝ} (ht : |t| < r - |s|),
      (z + t • vk + s • v_m).1 ∈ Metric.ball z.1 r ∧ (z + t • vk).1 ∈ Metric.ball z.1 r := by
    intro k vk hvk t ht; have htk := norm_basis_smul_fst_le hvk t
    refine ⟨Metric.mem_ball.2 ?_, Metric.mem_ball.2 ?_⟩
    · have heq : (z + t • vk + s • v_m).1 - z.1 = (w.1 - z.1) + (t • vk).1 := by
        simp [w, Prod.fst_add]; abel
      rw [dist_eq_norm, heq]; exact (norm_add_le _ _).trans_lt (by linarith)
    · rw [dist_eq_norm]
      exact (norm_shift_fst_le hvk z t).trans_lt (ht.trans_le (sub_le_self r (abs_nonneg s)))
  have hH_dir : ∀ {k : Fin N} (hk : k ∈ I) {vk : V N × V N}
      (hvk : vk = basisX k ∨ vk = basisP k), fderiv ℝ H w vk = fderiv ℝ H z vk :=
    fun {k} hk {vk} hvk ↦ fderiv_shift_eq_of_diff_const hH hδ fun t ht ↦ by
      obtain ⟨hw_t, hz_t⟩ := htwo_balls hvk ht
      rw [hH_loc _ hw_t, hH_loc _ hz_t, hH_loc _ hw_ball, hH_loc _ hz_ball,
        ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun K hK ↦ ?_
      by_cases hKI : K = I
      · subst hKI; rw [subPhase_add_basis_eq hm hvm (z + t • vk) s,
          subPhase_add_basis_eq hm hvm z s, sub_self, sub_self]
      · have hkK : k ∉ K := fun hk' ↦
          Finset.disjoint_left.1 (pairwise_disjoint_clusterPartition ε z.1 hK hI hKI) hk' hk
        rw [show z + t • vk + s • v_m = w + t • vk by dsimp [w]; abel,
          subPhase_add_basis_eq hkK hvk w t, subPhase_add_basis_eq hkK hvk z t]
  have hB_out : ∀ {u : V N × V N} (hu : ‖u.1 - z.1‖ < r) {k : Fin N} (hk : k ∉ I)
      {vk : V N × V N} (hvk : vk = basisX k ∨ vk = basisP k), fderiv ℝ (B i) u vk = 0 :=
    fun {u} hu {k} hk {vk} hvk ↦
      fderiv_apply_eq_zero_of_const_along (hB i u) (sub_pos.2 hu) fun t ht ↦ by
        have htk := norm_basis_smul_fst_le hvk t
        have hu_t : (u + t • vk).1 ∈ Metric.ball z.1 r := by
          rw [Metric.mem_ball, dist_eq_norm,
            show (u + t • vk).1 - z.1 = (u.1 - z.1) + (t • vk).1 by simp [Prod.fst_add]; abel]
          exact (norm_add_le _ _).trans_lt (by linarith)
        rw [hB_loc _ hu_t I hI i hi, hB_loc _ (by rwa [Metric.mem_ball, dist_eq_norm]) I hI i hi,
          subPhase_add_basis_eq hk hvk u t]
  have hB_in : ∀ {k : Fin N} {vk : V N × V N} (hvk : vk = basisX k ∨ vk = basisP k),
      fderiv ℝ (B i) w vk = fderiv ℝ (B i) z vk :=
    fun {k} {vk} hvk ↦ fderiv_shift_eq_of_diff_const (hB i) hδ fun t ht ↦ by
      obtain ⟨hw_t, hz_t⟩ := htwo_balls hvk ht
      rw [hB_loc _ hw_t I hI i hi, hB_loc _ hz_t I hI i hi, hB_loc _ hw_ball I hI i hi,
        hB_loc _ hz_ball I hI i hi, subPhase_add_basis_eq hm hvm (z + t • vk) s,
        subPhase_add_basis_eq hm hvm z s, sub_self, sub_self]
  refine ⟨by rw [poissonBracket_coord_fst_eq_fderiv, poissonBracket_coord_fst_eq_fderiv,
    hH_dir hi (Or.inr rfl)], ?_⟩
  rw [poissonBracket_eq_sum_fderiv (hB i w) (hH w), poissonBracket_eq_sum_fderiv (hB i z) (hH z)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : k ∈ I
  · rw [hB_in (Or.inl rfl), hB_in (Or.inr rfl), hH_dir hk (Or.inl rfl), hH_dir hk (Or.inr rfl)]
  · rw [hB_out (hw_norm.trans_lt hs) hk (Or.inl rfl), hB_out (hw_norm.trans_lt hs) hk (Or.inr rfl),
      hB_out (by simpa using hr) hk (Or.inl rfl), hB_out (by simpa using hr) hk (Or.inr rfl)]; ring

private lemma fderiv_particleDensity_coord_eq_zero {N : ℕ} {ε : ℝ} (hε : 0 < ε)
    {A : Fin N → V N × V N → ℝ} (hA : ∀ i, Differentiable ℝ (A i)) {z : V N × V N}
    {U : Set (V N)} (hU : U ∈ 𝓝 z.1) {Aloc : ∀ I : Finset (Fin N), Fin N → V I.card × V I.card → ℝ}
    (hA_loc : ∀ w, w.1 ∈ U → ∀ I ∈ clusterPartition ε z.1, ∀ i ∈ I,
      A i w = Aloc I i (subPhase I w)) {f : SchwartzMap ℝ ℝ} {m : Fin N}
    (hsep : ∀ y ∈ tsupport f, 2 * effectiveRange ε z.1 < |z.1 m - y|) :
    fderiv ℝ (fun w ↦ particleDensity A w f) z (basisX m) = 0 ∧
      fderiv ℝ (fun w ↦ particleDensity A w f) z (basisP m) = 0 := by
  classical
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU; let J := clusterOf ε z.1 m
  have hJ : J ∈ clusterPartition ε z.1 := mem_clusterPartition_iff.2 ⟨m, rfl⟩
  have hmJ : m ∈ J := self_mem_clusterOf ε z.1 m
  have hℓ_pos := effectiveRange_pos_of_pos hε z.1 m
  have hδ : 0 < min r (effectiveRange ε z.1) := lt_min hr hℓ_pos
  have hdiff : DifferentiableAt ℝ (fun w ↦ particleDensity A w f) z := by
    rw [funext fun w ↦ particleDensity_apply A w f]
    exact DifferentiableAt.fun_sum fun i _ ↦ (hA i z).mul <|
      ((f.smooth 1).differentiable one_ne_zero (z.1 i)).comp z
        (((projCoord i).comp (fst ℝ (V N) (V N))).differentiableAt)
  have hconst : ∀ {v_m : V N × V N}, (v_m = basisX m ∨ v_m = basisP m) →
      ∀ s : ℝ, |s| < min r (effectiveRange ε z.1) →
        particleDensity A (z + s • v_m) f = particleDensity A z f := by
    intro v_m hvm s hs; set w := z + s • v_m
    have hwU : w.1 ∈ U := hball <| Metric.mem_ball.2 <| by
      rw [dist_eq_norm]; exact (norm_shift_fst_le hvm z s).trans_lt (hs.trans_le (min_le_left _ _))
    have hzU : z.1 ∈ U := hball (Metric.mem_ball_self hr)
    rw [particleDensity_apply, particleDensity_apply, ← biUnion_clusterPartition ε z.1,
      Finset.sum_biUnion (pairwise_disjoint_clusterPartition ε z.1),
      Finset.sum_biUnion (pairwise_disjoint_clusterPartition ε z.1)]
    refine Finset.sum_congr rfl fun I hI ↦ ?_
    by_cases hIJ : I = J
    · subst hIJ
      refine (Finset.sum_eq_zero fun i hi ↦ ?_).trans (Finset.sum_eq_zero fun i hi ↦ ?_).symm
      · have hdist_z := abs_sub_le_effectiveRange_of_mem_clusterPartition hε.le hJ hi hmJ
        have hdist_wi : |w.1 i - z.1 i| ≤ |s| :=
          (abs_apply_le_norm (w.1 - z.1) i).trans (norm_shift_fst_le hvm z s)
        have hnot : w.1 i ∉ tsupport (f : ℝ → ℝ) := fun hy ↦ by
          have := hsep (w.1 i) hy; rw [abs_sub_comm] at this
          linarith [abs_sub_le (w.1 i) (z.1 i) (z.1 m), hs.trans_le (min_le_right _ _)]
        rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero]
      · have hdist_z := abs_sub_le_effectiveRange_of_mem_clusterPartition hε.le hJ hi hmJ
        have hnot : z.1 i ∉ tsupport (f : ℝ → ℝ) := fun hy ↦ by
          have := hsep (z.1 i) hy; rw [abs_sub_comm] at this; linarith
        rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero]
    · have hmI : m ∉ I := fun hm' ↦
        Finset.disjoint_left.1 (pairwise_disjoint_clusterPartition ε z.1 hI hJ hIJ) hm' hmJ
      refine Finset.sum_congr rfl fun i hi ↦ ?_; have him : i ≠ m := fun h ↦ hmI (h ▸ hi)
      have hwi : w.1 i = z.1 i := by rcases hvm with rfl | rfl <;> simp [w, basisX, basisP, him]
      rw [hA_loc w hwU I hI i hi, hA_loc z hzU I hI i hi, subPhase_add_basis_eq hmI hvm z s, hwi]
  exact ⟨fderiv_apply_eq_zero_of_const_along hdiff hδ (hconst (Or.inl rfl)),
    fderiv_apply_eq_zero_of_const_along hdiff hδ (hconst (Or.inr rfl))⟩

private lemma fderiv_particleCurrent_coord_eq_zero {N : ℕ} {ε : ℝ} (hε : 0 < ε)
    {H : V N × V N → ℝ} (hH : ContDiff ℝ 2 H) {B : Fin N → V N × V N → ℝ}
    (hB : ∀ i, ContDiff ℝ 2 (B i)) {z : V N × V N} {U : Set (V N)} (hU : U ∈ 𝓝 z.1)
    {Hloc : ∀ I : Finset (Fin N), V I.card × V I.card → ℝ}
    {Bloc : ∀ I : Finset (Fin N), Fin N → V I.card × V I.card → ℝ}
    (hH_loc : ∀ w, w.1 ∈ U → H w = ∑ I ∈ clusterPartition ε z.1, Hloc I (subPhase I w))
    (hB_loc : ∀ w, w.1 ∈ U → ∀ I ∈ clusterPartition ε z.1, ∀ i ∈ I,
      B i w = Bloc I i (subPhase I w))
    (hB_cons : ∀ w, w.1 ∈ U → ∀ I ∈ clusterPartition ε z.1,
      ∑ i ∈ I, (TauCeti.stdSymplecticForm (V := V N)).poissonBracket (B i) H w = 0)
    {g : SchwartzMap ℝ ℝ} {m : Fin N}
    (hsep : ∀ y' ∈ tsupport g, 2 * effectiveRange ε z.1 < |z.1 m - y'|) :
    fderiv ℝ (fun w ↦ particleCurrent H B w g) z (basisX m) = 0 ∧
      fderiv ℝ (fun w ↦ particleCurrent H B w g) z (basisP m) = 0 := by
  classical
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU; let J := clusterOf ε z.1 m
  have hJ : J ∈ clusterPartition ε z.1 := mem_clusterPartition_iff.2 ⟨m, rfl⟩
  have hmJ : m ∈ J := self_mem_clusterOf ε z.1 m
  have hℓ_pos := effectiveRange_pos_of_pos hε z.1 m
  have hδ : 0 < min r (effectiveRange ε z.1) := lt_min hr hℓ_pos
  have hdiff : DifferentiableAt ℝ (fun w ↦ particleCurrent H B w g) z :=
    ((contDiff_particleCurrent hH hB g).differentiable one_ne_zero) z
  have htail_eq : ∀ {u : ℝ}, |u - z.1 m| < 2 * effectiveRange ε z.1 →
      (∫ x in Ici u, (g x : ℝ)) = ∫ x in Ici (z.1 m), (g x : ℝ) := fun {u} hu ↦ by
    rw [integral_Ici_eq_sub_intervalIntegral g u, integral_Ici_eq_sub_intervalIntegral g (z.1 m)]
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (g.continuous.intervalIntegrable (μ := volume) 0 (z.1 m))
      (g.continuous.intervalIntegrable (μ := volume) (z.1 m) u)
    have hzero : (∫ x in (z.1 m)..u, (g x : ℝ)) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun x hx ↦ ?_,
        intervalIntegral.integral_zero]
      have hx_dist : |x - z.1 m| ≤ |u - z.1 m| := by
        rcases le_total (z.1 m) u with hle | hle
        · rw [uIcc_of_le hle] at hx
          rw [abs_of_nonneg (sub_nonneg.2 hx.1), abs_of_nonneg (sub_nonneg.2 hle)]; linarith [hx.2]
        · rw [uIcc_of_ge hle] at hx
          rw [abs_of_nonpos (sub_nonpos.2 hx.2), abs_of_nonpos (sub_nonpos.2 hle)]; linarith [hx.1]
      exact image_eq_zero_of_notMem_tsupport fun hy ↦ by
        have := hsep x hy; rw [abs_sub_comm] at this; linarith
    linarith
  have hJ_vanish : ∀ {u : V N × V N}, u.1 ∈ U →
      (∀ i ∈ J, |u.1 i - z.1 m| < 2 * effectiveRange ε z.1) →
      ∑ i ∈ J, (((TauCeti.stdSymplecticForm (V := V N)).poissonBracket (fun q ↦ q.1 i) H u) *
          B i u * g (u.1 i) -
        ((TauCeti.stdSymplecticForm (V := V N)).poissonBracket (B i) H u) *
          ∫ x in Ici (u.1 i), g x) = 0 := fun {u} huU hdist ↦ by
    have hterm : ∀ i ∈ J,
        (((TauCeti.stdSymplecticForm (V := V N)).poissonBracket (fun q ↦ q.1 i) H u) *
            B i u * g (u.1 i) -
          ((TauCeti.stdSymplecticForm (V := V N)).poissonBracket (B i) H u) *
            ∫ x in Ici (u.1 i), g x) =
        -(((TauCeti.stdSymplecticForm (V := V N)).poissonBracket (B i) H u) *
          ∫ x in Ici (z.1 m), g x) := fun i hi ↦ by
      have hnot : u.1 i ∉ tsupport (g : ℝ → ℝ) := fun hy ↦ by
        have := hsep (u.1 i) hy; rw [abs_sub_comm] at this; linarith [hdist i hi]
      rw [image_eq_zero_of_notMem_tsupport hnot, htail_eq (hdist i hi)]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib, ← Finset.sum_mul,
      hB_cons u huU J hJ, zero_mul, neg_zero]
  have hconst : ∀ {v_m : V N × V N}, (v_m = basisX m ∨ v_m = basisP m) →
      ∀ s : ℝ, |s| < min r (effectiveRange ε z.1) →
        particleCurrent H B (z + s • v_m) g = particleCurrent H B z g := by
    intro v_m hvm s hs; set w := z + s • v_m; have hs_r : |s| < r := hs.trans_le (min_le_left _ _)
    have hwU : w.1 ∈ U := hball (by
      rw [Metric.mem_ball, dist_eq_norm]; exact (norm_shift_fst_le hvm z s).trans_lt hs_r)
    have hzU : z.1 ∈ U := hball (Metric.mem_ball_self hr)
    rw [particleCurrent_apply, particleCurrent_apply, ← biUnion_clusterPartition ε z.1,
      Finset.sum_biUnion (pairwise_disjoint_clusterPartition ε z.1),
      Finset.sum_biUnion (pairwise_disjoint_clusterPartition ε z.1)]
    refine Finset.sum_congr rfl fun I hI ↦ ?_
    by_cases hIJ : I = J
    · subst hIJ; dsimp only [id_eq]
      rw [hJ_vanish hwU fun i hi ↦ ?_, hJ_vanish hzU fun i hi ↦ ?_]
      · linarith [abs_sub_le_effectiveRange_of_mem_clusterPartition hε.le hJ hi hmJ]
      · have hdist_z := abs_sub_le_effectiveRange_of_mem_clusterPartition hε.le hJ hi hmJ
        have hdist_wi : |w.1 i - z.1 i| ≤ |s| :=
          (abs_apply_le_norm (w.1 - z.1) i).trans (norm_shift_fst_le hvm z s)
        linarith [abs_sub_le (w.1 i) (z.1 i) (z.1 m), hs.trans_le (min_le_right _ _)]
    · have hmI : m ∉ I := fun hm' ↦
        Finset.disjoint_left.1 (pairwise_disjoint_clusterPartition ε z.1 hI hJ hIJ) hm' hmJ
      refine Finset.sum_congr rfl fun i hi ↦ ?_; have him : i ≠ m := fun h ↦ hmI (h ▸ hi)
      have hind := fderiv_cluster_indep_of_notMem (hH.differentiable (by norm_num))
        (fun j ↦ (hB j).differentiable (by norm_num)) hr
        (fun u hu ↦ hH_loc u (hball hu)) (fun u hu ↦ hB_loc u (hball hu)) hI hi hmI hvm hs_r
      have hwi : w.1 i = z.1 i := by rcases hvm with rfl | rfl <;> simp [w, basisX, basisP, him]
      rw [hind.1, hind.2, hB_loc w hwU I hI i hi, hB_loc z hzU I hI i hi,
        subPhase_add_basis_eq hmI hvm z s, hwi]
  exact ⟨fderiv_apply_eq_zero_of_const_along hdiff hδ (hconst (Or.inl rfl)),
    fderiv_apply_eq_zero_of_const_along hdiff hδ (hconst (Or.inr rfl))⟩

/-- Finite-range locality of conserved densities and currents: when $H \in C^2(\mathbb{R}^{2N})$
and particle weights $A_i, B_i \in C^2(\mathbb{R}^{2N})$ cluster-decompose at interaction range
$\varepsilon > 0$ on a spatial neighborhood of $\mathbf{x}$ with conserved cluster charges, the
smeared densities and currents Poisson-commute whenever their test-function supports are separated
by strictly more than $4\ell_\varepsilon(\mathbf{x})$. -/
theorem poissonBracket_particleDensity_Current_eq_zero_of_sep {N : ℕ} {ε : ℝ} (hε : 0 < ε)
    {H : V N × V N → ℝ} (hH : ContDiff ℝ 2 H)
    {A B : Fin N → V N × V N → ℝ} (hA : ∀ i, ContDiff ℝ 2 (A i)) (hB : ∀ i, ContDiff ℝ 2 (B i))
    {z : V N × V N} {U : Set (V N)} (hU : U ∈ 𝓝 z.1)
    {Hloc : ∀ I : Finset (Fin N), V I.card × V I.card → ℝ}
    {Aloc Bloc : ∀ I : Finset (Fin N), Fin N → V I.card × V I.card → ℝ}
    (hH_loc : ∀ w, w.1 ∈ U → H w = ∑ I ∈ clusterPartition ε z.1, Hloc I (subPhase I w))
    (hA_loc : ∀ w, w.1 ∈ U → ∀ I ∈ clusterPartition ε z.1, ∀ i ∈ I,
      A i w = Aloc I i (subPhase I w))
    (hB_loc : ∀ w, w.1 ∈ U → ∀ I ∈ clusterPartition ε z.1, ∀ i ∈ I,
      B i w = Bloc I i (subPhase I w))
    (hA_cons : ∀ w, w.1 ∈ U → ∀ I ∈ clusterPartition ε z.1,
      ∑ i ∈ I, (TauCeti.stdSymplecticForm (V := V N)).poissonBracket (A i) H w = 0)
    (hB_cons : ∀ w, w.1 ∈ U → ∀ I ∈ clusterPartition ε z.1,
      ∑ i ∈ I, (TauCeti.stdSymplecticForm (V := V N)).poissonBracket (B i) H w = 0)
    {f g : SchwartzMap ℝ ℝ}
    (hsep : ∀ y ∈ tsupport f, ∀ y' ∈ tsupport g, 4 * effectiveRange ε z.1 < |y - y'|) :
    (TauCeti.stdSymplecticForm (V := V N)).poissonBracket
        (fun w ↦ particleDensity A w f) (fun w ↦ particleDensity B w g) z = 0 ∧
      (TauCeti.stdSymplecticForm (V := V N)).poissonBracket
        (fun w ↦ particleDensity A w f) (fun w ↦ particleCurrent H B w g) z = 0 ∧
      (TauCeti.stdSymplecticForm (V := V N)).poissonBracket
        (fun w ↦ particleCurrent H A w f) (fun w ↦ particleCurrent H B w g) z = 0 := by
  have hsplit : ∀ m : Fin N,
      (∀ y ∈ tsupport f, 2 * effectiveRange ε z.1 < |z.1 m - y|) ∨
        (∀ y' ∈ tsupport g, 2 * effectiveRange ε z.1 < |z.1 m - y'|) := fun m ↦ by
    by_contra hnot; push Not at hnot; obtain ⟨⟨y, hy, hle1⟩, ⟨y', hy', hle2⟩⟩ := hnot
    have htri : |y - y'| ≤ |z.1 m - y| + |z.1 m - y'| := by
      rw [abs_sub_comm (z.1 m) y]; exact abs_sub_le y (z.1 m) y'
    linarith [hsep y hy y' hy']
  have hpb {Φ Ψ : V N × V N → ℝ} (hΦ : DifferentiableAt ℝ Φ z) (hΨ : DifferentiableAt ℝ Ψ z)
      (h1 : ∀ m, (∀ y ∈ tsupport f, 2 * effectiveRange ε z.1 < |z.1 m - y|) →
        fderiv ℝ Φ z (basisX m) = 0 ∧ fderiv ℝ Φ z (basisP m) = 0)
      (h2 : ∀ m, (∀ y' ∈ tsupport g, 2 * effectiveRange ε z.1 < |z.1 m - y'|) →
        fderiv ℝ Ψ z (basisX m) = 0 ∧ fderiv ℝ Ψ z (basisP m) = 0) :
      (TauCeti.stdSymplecticForm (V := V N)).poissonBracket Φ Ψ z = 0 := by
    rw [poissonBracket_eq_sum_fderiv hΦ hΨ]; refine Finset.sum_eq_zero fun m _ ↦ ?_
    rcases hsplit m with hmf | hmg
    · obtain ⟨hx, hp⟩ := h1 m hmf; rw [hx, hp]; ring
    · obtain ⟨hx, hp⟩ := h2 m hmg; rw [hx, hp]; ring
  have hqA := fun m ↦ fderiv_particleDensity_coord_eq_zero hε
    (fun i ↦ (hA i).differentiable (by norm_num)) hU hA_loc (f := f) (m := m)
  have hqB := fun m ↦ fderiv_particleDensity_coord_eq_zero hε
    (fun i ↦ (hB i).differentiable (by norm_num)) hU hB_loc (f := g) (m := m)
  have hjA := fun m ↦ fderiv_particleCurrent_coord_eq_zero hε hH hA hU
    hH_loc hA_loc hA_cons (g := f) (m := m)
  have hjB := fun m ↦ fderiv_particleCurrent_coord_eq_zero hε hH hB hU
    hH_loc hB_loc hB_cons (g := g) (m := m)
  exact ⟨hpb ((contDiff_particleDensity hA f).differentiable (by norm_num) z)
    ((contDiff_particleDensity hB g).differentiable (by norm_num) z) hqA hqB,
    hpb ((contDiff_particleDensity hA f).differentiable (by norm_num) z)
    ((contDiff_particleCurrent hH hB g).differentiable one_ne_zero z) hqA hjB,
    hpb ((contDiff_particleCurrent hH hA f).differentiable one_ne_zero z)
    ((contDiff_particleCurrent hH hB g).differentiable one_ne_zero z) hjA hjB⟩

/-! ### 2. Vandermonde Functional Independence and Finite-Range Tracer Reduction -/

private lemma sum_orderEmbOfFin {N : ℕ} (I : Finset (Fin N)) (f : Fin N → ℝ) :
    ∑ r : Fin I.card, f (I.orderEmbOfFin rfl r) = ∑ i ∈ I, f i := by
  rw [← Finset.sum_coe_sort I]
  exact Equiv.sum_comp (I.orderIsoOfFin rfl).toEquiv (fun x : I ↦ f x.1)

private lemma poissonBracket_powerSum_eq_zero {N : ℕ} {θAsymp : V N × V N → V N}
    (hθ : ContDiff ℝ 1 θAsymp) (hcomm : ∀ (i j : Fin N) (z : V N × V N),
      (TauCeti.stdSymplecticForm (V := V N)).poissonBracket
        (fun w ↦ θAsymp w i) (fun w ↦ θAsymp w j) z = 0) (a b : ℕ) (z : V N × V N) :
    (TauCeti.stdSymplecticForm (V := V N)).poissonBracket
      (fun w ↦ ∑ i : Fin N, (θAsymp w i) ^ a) (fun w ↦ ∑ j : Fin N, (θAsymp w j) ^ b) z = 0 := by
  have hd : ∀ (c : ℕ) (i : Fin N), Differentiable ℝ (fun w : V N × V N ↦ (θAsymp w i) ^ c) :=
    fun c i ↦ (((projCoord i).contDiff.comp hθ).pow c).differentiable one_ne_zero
  have hθd : ∀ k : Fin N, DifferentiableAt ℝ (fun w ↦ θAsymp w k) z := fun k ↦
    (((projCoord k).contDiff.comp hθ).differentiable one_ne_zero) z
  rw [(TauCeti.stdSymplecticForm (V := V N)).poissonBracket_fun_sum_left _ fun i _ ↦ hd a i z]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [(TauCeti.stdSymplecticForm (V := V N)).poissonBracket_fun_sum_right _ fun j _ ↦ hd b j z]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [poissonBracket_comp_left (φ := fun u ↦ u ^ a) _ (differentiableAt_id.pow a) (hθd i),
    poissonBracket_comp_right _ (ψ := fun u ↦ u ^ b) (differentiableAt_id.pow b) (hθd j),
    hcomm i j z, mul_zero, mul_zero]

private lemma linearIndependent_fderiv_comp_powerSum {N : ℕ} {θAsymp : V N × V N → V N}
    {z : V N × V N} (hθ : DifferentiableAt ℝ θAsymp z)
    (hsurj : Function.Surjective (fderiv ℝ θAsymp z))
    (hinj : Function.Injective (fun j : Fin N ↦ θAsymp z j)) :
    LinearIndependent ℝ
      (fun r : Fin N ↦ fderiv ℝ (fun w ↦ ∑ i : Fin N, (θAsymp w i) ^ (r.1 + 1)) z) := by
  let Psum : Fin N → V N → ℝ := fun r θ ↦ ∑ i : Fin N, (θ i) ^ (r.1 + 1)
  have hP_fd : ∀ r : Fin N, HasFDerivAt (Psum r)
      (∑ i : Fin N, (((r.1 + 1 : ℕ) : ℝ) * (θAsymp z i) ^ r.1) • projCoord i) (θAsymp z) :=
    fun r ↦ HasFDerivAt.fun_sum fun i _ ↦
      ((projCoord i).hasFDerivAt.pow (r.1 + 1)).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ by simp)
  rw [Fintype.linearIndependent_iff]; intro g hg
  have hP_comb : ∑ r : Fin N, g r • fderiv ℝ (Psum r) (θAsymp z) = 0 := by
    ext v; obtain ⟨u, rfl⟩ := hsurj v
    have hu := congrArg (fun L : V N × V N →L[ℝ] ℝ ↦ L u) hg
    simp only [sum_apply, smul_apply, zero_apply] at hu ⊢
    rw [← hu]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    change _ = g r • fderiv ℝ (Psum r ∘ θAsymp) z u
    rw [((hP_fd r).differentiableAt.hasFDerivAt.comp z hθ.hasFDerivAt).fderiv, comp_apply]
  have hrow : ∀ j : Fin N,
      ∑ r : Fin N, (g r * ((r.1 + 1 : ℕ) : ℝ)) * (θAsymp z j) ^ (r : ℕ) = 0 := fun j ↦ by
    have heval := congrArg (fun L : V N →L[ℝ] ℝ ↦ L (EuclideanSpace.single j 1)) hP_comb
    simp only [sum_apply, smul_apply, zero_apply, smul_eq_mul] at heval
    rw [← heval]; refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [(hP_fd r).fderiv]
    simp only [sum_apply, smul_apply, projCoord, EuclideanSpace.coe_proj, PiLp.single_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hv0 := Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero hinj hrow
  exact fun r ↦ (mul_eq_zero.1 (congrFun hv0 r)).resolve_right
    (Nat.cast_ne_zero.2 (Nat.succ_ne_zero r.1))

/-- Functional independence of the free momentum power sums
$Q_r^{(0)}(\mathbf{x}, \mathbf{p}) = \sum_{i=1}^N p_i^{r+1}$ ($r < N$) on $V_N \times V_N$. -/
theorem functionallyIndependent_powerSum (N : ℕ) : FunctionallyIndependent
    (fun (r : Fin N) (z : V N × V N) ↦ ∑ i : Fin N, (z.2 i) ^ (r.1 + 1)) := by
  rw [functionallyIndependent_def]
  refine (dense_distinctMomentumSet N).mono fun z hz ↦
    linearIndependent_fderiv_comp_powerSum (θAsymp := Prod.snd) differentiableAt_snd
      (fun v ↦ ⟨(0, v), by rw [hasFDerivAt_snd.fderiv]; rfl⟩)
      (fun i j hij ↦ by_contra fun hne ↦ (mem_distinctMomentumSet_iff z).1 hz i j hne hij)

/-- Surjectivity of $D\boldsymbol{\theta}(z)$ whenever $\boldsymbol{\theta}$ admits canonically
conjugate coordinates $\mathbf{y}$ satisfying $\{y_i, \theta_j\}(z) = \delta_{ij}$. -/
theorem surjective_fderiv_of_poissonBracket_eq_kronecker {N : ℕ}
    {y θ : V N × V N → V N} {z : V N × V N} (hθ : DifferentiableAt ℝ θ z)
    (hpb : ∀ i j : Fin N,
      (TauCeti.stdSymplecticForm (V := V N)).poissonBracket (fun w ↦ y w i) (fun w ↦ θ w j) z =
        if i = j then 1 else 0) : Function.Surjective (fderiv ℝ θ z) := fun v ↦ by
  refine ⟨∑ i : Fin N, (-v i) •
    (TauCeti.stdSymplecticForm (V := V N)).hamiltonianVectorField (fun w ↦ y w i) z, ?_⟩
  ext j
  have hproj : HasFDerivAt (fun w ↦ θ w j) ((projCoord j).comp (fderiv ℝ θ z)) z :=
    (projCoord j).hasFDerivAt.comp z hθ.hasFDerivAt
  have hval : ∀ i : Fin N, (fderiv ℝ θ z
      ((TauCeti.stdSymplecticForm (V := V N)).hamiltonianVectorField (fun w ↦ y w i) z)) j =
      if i = j then -1 else 0 := fun i ↦ by
    have hp := hpb i j
    rw [TauCeti.SymplecticForm.poissonBracket_eq_neg_fderiv, hproj.fderiv] at hp
    simp only [comp_apply, projCoord, EuclideanSpace.coe_proj] at hp; split_ifs at hp ⊢ <;> linarith
  simp [map_sum, map_smul, hval]

/-- General reduction from finite-range tracer dynamics with Poisson-commuting asymptotic momenta
and quadratic Hamiltonian $H_N = \frac{1}{2} \sum_i \theta_i^2$ to finite-range Liouville
integrability with polynomial dispersions $E_a(p) = p^a$. -/
theorem isFiniteRangeLiouvilleIntegrable_of_tracer {ε : ℝ} {H : ∀ N : ℕ, V N × V N → ℝ}
    {φ : ℝ × ℝ → ℝ} {θAsymp : ∀ N : ℕ, V N × V N → V N} {θLoc : ∀ n : ℕ, Fin n → V n × V n → ℝ}
    (htracer : IsFiniteRangeTracerDynamics ε H φ θAsymp)
    (hθLoc_cd : ∀ n (r : Fin n), ContDiff ℝ 1 (θLoc n r))
    (hθLoc_eq : ∀ (N : ℕ) (z : V N × V N) (I : Finset (Fin N)),
      I ∈ clusterPartition ε z.1 → ∀ r : Fin I.card,
        θAsymp N z (I.orderEmbOfFin rfl r) = θLoc I.card r (subPhase I z))
    (hθLoc_perm : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)) (r : Fin n) (z : V n × V n),
      θLoc n r (permPhase σ z) = θLoc n (σ r) z)
    (hθLoc_one : ∀ z : V 1 × V 1, θLoc 1 0 z = z.2 0)
    (hθ_surj : ∀ (N : ℕ) (z : V N × V N), Function.Surjective (fderiv ℝ (θAsymp N) z))
    (hθ_comm : ∀ (N : ℕ) (i j : Fin N) (z : V N × V N),
      (TauCeti.stdSymplecticForm (V := V N)).poissonBracket
        (fun w ↦ θAsymp N w i) (fun w ↦ θAsymp N w j) z = 0)
    (hH_eq : ∀ (N : ℕ) (z : V N × V N), H N z = (1 / 2 : ℝ) * ∑ i : Fin N, (θAsymp N z i) ^ 2) :
    IsFiniteRangeLiouvilleIntegrable H := by
  obtain ⟨hε, _, hHθ, hscat, _⟩ := isFiniteRangeTracerDynamics_iff.1 htracer
  let E : ℕ → ℝ → ℝ := fun a p ↦ p ^ a
  let Vloc : ℕ → ∀ n : ℕ, V n × V n → ℝ := fun a n z ↦
    ∑ r : Fin n, ((θLoc n r z) ^ a - (z.2 r) ^ a)
  have hQ_cluster : ∀ (a N : ℕ) (z : V N × V N),
      (∑ i : Fin N, E a (z.2 i)) + ∑ I ∈ clusterPartition ε z.1, Vloc a I.card (subPhase I z) =
        ∑ i : Fin N, (θAsymp N z i) ^ a := fun a N z ↦ by
    classical
    have hsumI : ∀ I ∈ clusterPartition ε z.1,
        Vloc a I.card (subPhase I z) = ∑ i ∈ id I, ((θAsymp N z i) ^ a - (z.2 i) ^ a) :=
      fun I hI ↦ by
        simp only [Vloc, id_eq, ← sum_orderEmbOfFin I fun i ↦ (θAsymp N z i) ^ a - (z.2 i) ^ a]
        exact Finset.sum_congr rfl fun r _ ↦ by rw [hθLoc_eq N z I hI r, subPhase_snd, subVec_apply]
    rw [Finset.sum_congr rfl hsumI, ← Finset.sum_biUnion (pairwise_disjoint_clusterPartition ε z.1),
      biUnion_clusterPartition, Finset.sum_sub_distrib]; dsimp [E]; ring
  have hpow_pb (N a b : ℕ) (z : V N × V N) :=
    poissonBracket_powerSum_eq_zero (hHθ N).2.2 (hθ_comm N) a b z
  have hliouv : ∀ N : ℕ, 1 ≤ N → IsLiouvilleIntegrable (H N) := fun N hN ↦ by
    rw [isLiouvilleIntegrable_iff]; rcases eq_or_lt_of_le hN with rfl | hN2
    · have hθ1 : ∀ z : V 1 × V 1, θAsymp 1 z 0 = z.2 0 := fun z ↦ by
        let I1 : Finset (Fin 1) := Finset.univ
        have huniv : I1 ∈ clusterPartition ε z.1 := mem_clusterPartition_iff.2 ⟨0,
          Finset.eq_univ_of_forall fun j ↦ Subsingleton.elim j 0 ▸ self_mem_clusterOf ε z.1 0⟩
        have h := hθLoc_eq 1 z I1 huniv ⟨0, by decide⟩
        have hsub : subPhase I1 z = (z : V I1.card × V I1.card) := by
          apply Prod.ext <;> ext r <;> simp only [subPhase_fst, subPhase_snd, subVec_apply] <;>
            exact congrArg _ (Subsingleton.elim _ _)
        rw [Subsingleton.elim (I1.orderEmbOfFin rfl ⟨0, by decide⟩) 0, hsub] at h
        exact h.trans (hθLoc_one z)
      let Q1 : Fin 1 → V 1 × V 1 → ℝ := fun _ z ↦ (z.2 0) ^ 2
      have hQ1_ind : FunctionallyIndependent Q1 := functionallyIndependent_iff.2 <| by
        have hdense : Dense {z : V 1 × V 1 | z.2 0 ≠ 0} := Metric.dense_iff.2 fun z r hr ↦ by
          by_cases hz0 : z.2 0 ≠ 0
          · exact ⟨z, Metric.mem_ball_self hr, hz0⟩
          · push Not at hz0; refine ⟨z + (r / 2) • basisP 0, ?_, ?_⟩
            · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
                Real.norm_of_nonneg (by positivity),
                show ‖basisP (0 : Fin 1)‖ = 1 by simp [basisP, Prod.norm_def, PiLp.norm_single]]
              linarith
            · have hval : (z + (r / 2) • basisP 0).2 0 = r / 2 := by simp [basisP, hz0]
              change (z + (r / 2) • basisP 0).2 0 ≠ 0; rw [hval]; positivity
        refine hdense.mono fun z hz0 ↦ Fintype.linearIndependent_iff.2 fun g hg r0 ↦ ?_
        have hz0' : z.2 0 ≠ 0 := hz0; rcases Subsingleton.elim r0 0 with rfl
        have hfd : HasFDerivAt (Q1 0) ((2 * z.2 0) • ((projCoord 0).comp (snd ℝ (V 1) (V 1)))) z :=
          by simpa [Q1, pow_two, two_mul] using
            (((projCoord (0 : Fin 1)).comp (snd ℝ (V 1) (V 1))).hasFDerivAt.pow 2)
        have heval := congrArg (fun L : V 1 × V 1 →L[ℝ] ℝ ↦ L (basisP 0)) hg
        rw [Fin.sum_univ_one, smul_apply, zero_apply, hfd.fderiv] at heval
        simp only [smul_apply, comp_apply, coe_snd', projCoord, EuclideanSpace.coe_proj, basisP,
          PiLp.single_apply, ↓reduceIte, smul_eq_mul, mul_one] at heval
        exact (mul_eq_zero.1 heval).resolve_right (mul_ne_zero two_ne_zero hz0')
      refine ⟨Q1, fun _ ↦ 1 / 2,
        fun _ ↦ (((projCoord 0).contDiff.comp contDiff_snd).pow 2).differentiable one_ne_zero,
        fun a ↦ not_const_of_functionallyIndependent hQ1_ind a, hQ1_ind,
        fun a b z ↦ by rw [Subsingleton.elim a b, TauCeti.SymplecticForm.poissonBracket_self],
        ⟨0, by norm_num⟩, fun z ↦ by rw [hH_eq 1 z, Fin.sum_univ_one, Fin.sum_univ_one, hθ1 z]⟩
    · obtain ⟨W, _, hWθ⟩ := hscat N
      let QN : Fin N → V N × V N → ℝ := fun r z ↦ ∑ i : Fin N, (θAsymp N z i) ^ (r.1 + 1)
      have hQN_ind : FunctionallyIndependent QN := functionallyIndependent_iff.2 <|
        W.dense_S'.mono fun z hz ↦ linearIndependent_fderiv_comp_powerSum
          (((hHθ N).2.2.differentiable one_ne_zero) z) (hθ_surj N z)
          (fun i j hij ↦ by_contra fun hne ↦ (hWθ ▸ W.distinct_θ z hz i j hne) hij)
      let r1 : Fin N := ⟨1, hN2⟩
      refine ⟨QN, fun r ↦ if r = r1 then 1 / 2 else 0,
        fun r ↦ (ContDiff.sum fun i _ ↦
          (((projCoord i).contDiff.comp (hHθ N).2.2).pow (r.1 + 1))).differentiable one_ne_zero,
        fun r ↦ not_const_of_functionallyIndependent hQN_ind r, hQN_ind,
        fun a b z ↦ hpow_pb N (a.1 + 1) (b.1 + 1) z, ⟨r1, by simp⟩, fun z ↦ ?_⟩
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact hH_eq N z
  refine isFiniteRangeLiouvilleIntegrable_iff.2 ⟨fun N ↦ ⟨(hHθ N).1, (hHθ N).2.1⟩, hliouv, ε, E,
    Vloc, hε, fun a _ ↦ contDiff_id.pow a, fun N _ ↦ functionallyIndependent_powerSum N,
    fun a _ n ↦ ⟨ContDiff.sum fun r _ ↦
      ((hθLoc_cd n r).pow a).sub (((projCoord r).contDiff.comp contDiff_snd).pow a),
      isRelabellingInvariant_iff.2 fun σ z ↦ by
        simp only [Vloc, hθLoc_perm n σ _ z, permPhase_snd, permV_apply]
        exact Equiv.sum_comp σ fun r ↦ (θLoc n r z) ^ a - (z.2 r) ^ a⟩,
    fun a _ z ↦ by simp [Vloc, hθLoc_one z],
    fun N a _ ↦ by
      dsimp only; rw [funext (hQ_cluster a N)]
      exact ContDiff.sum fun i _ ↦ (((projCoord i).contDiff.comp (hHθ N).2.2).pow a),
    fun N a b _ _ z ↦ by
      dsimp only; rw [funext (hQ_cluster a N), funext (hQ_cluster b N)]; exact hpow_pb N a b z,
    fun N a _ z ↦ by
      dsimp only; rw [funext (hQ_cluster a N), funext (hH_eq N),
        TauCeti.SymplecticForm.poissonBracket_const_mul_right, hpow_pb N a 2 z, mul_zero]⟩

/-- Reduction of `particleCurrent` for conserved asymptotic-momentum powers $A_i = \theta_i^a$:
when $\{\theta_i, H\} = 0$, the Heaviside step-function tail term vanishes identically. -/
theorem particleCurrent_pow_eq_of_poissonBracket_eq_zero {N : ℕ} (H : V N × V N → ℝ)
    {θAsymp : V N × V N → V N} {z : V N × V N} (hθ : DifferentiableAt ℝ θAsymp z)
    (hcomm : ∀ i : Fin N,
      (TauCeti.stdSymplecticForm (V := V N)).poissonBracket (fun w ↦ θAsymp w i) H z = 0)
    (a : ℕ) (f : SchwartzMap ℝ ℝ) :
    particleCurrent H (fun i w ↦ (θAsymp w i) ^ a) z f = ∑ i : Fin N,
      ((TauCeti.stdSymplecticForm (V := V N)).poissonBracket (fun w ↦ w.1 i) H z) *
        (θAsymp z i) ^ a * f (z.1 i) := by
  rw [particleCurrent_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hθi : DifferentiableAt ℝ (fun w ↦ θAsymp w i) z := (projCoord i).differentiableAt.comp z hθ
  rw [poissonBracket_comp_left (φ := fun u ↦ u ^ a) H (differentiableAt_id.pow a) hθi,
    hcomm i, mul_zero, zero_mul, sub_zero]

/-- Recovery of power-sum densities and currents as $\theta^a$-moments of `continuumDensity` and
`continuumCurrent`. -/
theorem continuum_moment_eq_particle {N : ℕ} (H : V N × V N → ℝ)
    {θAsymp : V N × V N → V N} {z : V N × V N} (hθ : DifferentiableAt ℝ θAsymp z)
    (hcomm : ∀ i : Fin N,
      (TauCeti.stdSymplecticForm (V := V N)).poissonBracket (fun w ↦ θAsymp w i) H z = 0)
    (a : ℕ) (f : SchwartzMap ℝ ℝ) :
    continuumDensity θAsymp z (fun q ↦ f q.1 * q.2 ^ a) =
        particleDensity (fun i w ↦ (θAsymp w i) ^ a) z f ∧
      continuumCurrent H θAsymp z (fun q ↦ f q.1 * q.2 ^ a) =
        particleCurrent H (fun i w ↦ (θAsymp w i) ^ a) z f :=
  ⟨by rw [continuumDensity_apply, particleDensity_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _,
   by rw [continuumCurrent_apply, particleCurrent_pow_eq_of_poissonBracket_eq_zero H hθ hcomm a f]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring⟩

/-- Distributional conservation law $\{\langle q_\theta, g \rangle, H\} - \langle j_\theta,
\partial_x g \rangle = 0$ for the continuum asymptotic-momentum density and current paired against
any $g \in C^1(\mathbb{R}^2)$. -/
theorem continuumCurrent_conservation {N : ℕ} (H : V N × V N → ℝ)
    {θAsymp : V N × V N → V N} {z : V N × V N} (hθ : DifferentiableAt ℝ θAsymp z)
    (hcomm : ∀ i : Fin N,
      (TauCeti.stdSymplecticForm (V := V N)).poissonBracket (fun w ↦ θAsymp w i) H z = 0)
    {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 1 g) :
    (TauCeti.stdSymplecticForm (V := V N)).poissonBracket
        (fun w ↦ continuumDensity θAsymp w g) H z -
      continuumCurrent H θAsymp z (fun q ↦ deriv (fun x ↦ g (x, q.2)) q.1) = 0 := by
  have hg_diff : Differentiable ℝ g := hg.differentiable one_ne_zero
  have hg_fd : ∀ x θ : ℝ, HasFDerivAt g (deriv (fun u ↦ g (u, θ)) x • fst ℝ ℝ ℝ +
      deriv (fun v ↦ g (x, v)) θ • snd ℝ ℝ ℝ) (x, θ) := fun x θ ↦ by
    refine (hg_diff (x, θ)).hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_)
    have hxd := ((hg_diff (x, θ)).hasFDerivAt.comp x (hasFDerivAt_prodMk_left x θ)).hasDerivAt.deriv
    have hθd :=
      ((hg_diff (x, θ)).hasFDerivAt.comp θ (hasFDerivAt_prodMk_right x θ)).hasDerivAt.deriv
    simp only [Function.comp_def, ContinuousLinearMap.comp_apply, inl_apply, inr_apply] at hxd hθd
    rw [show (u, v) = u • ((1 : ℝ), (0 : ℝ)) + v • ((0 : ℝ), (1 : ℝ)) by ext <;> simp,
      map_add, map_smul, map_smul, hxd, hθd]; simp [smul_eq_mul, mul_comm]
  have hsum : HasFDerivAt (fun w ↦ continuumDensity θAsymp w g) (∑ i : Fin N,
      (deriv (fun x ↦ g (x, θAsymp z i)) (z.1 i) • ((projCoord i).comp (fst ℝ (V N) (V N))) +
        deriv (fun v ↦ g (z.1 i, v)) (θAsymp z i) •
          ((projCoord i).comp (fderiv ℝ θAsymp z)))) z := by
    rw [funext fun w ↦ continuumDensity_apply θAsymp w g]
    exact HasFDerivAt.fun_sum fun i _ ↦ ((hg_fd (z.1 i) (θAsymp z i)).comp z
      ((((projCoord i).comp (fst ℝ (V N) (V N))).hasFDerivAt).prodMk
        ((projCoord i).hasFDerivAt.comp z hθ.hasFDerivAt))).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ by simp)
  rw [TauCeti.SymplecticForm.poissonBracket_eq_fderiv, hsum.fderiv,
    continuumCurrent_apply, sum_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hx : ((projCoord i).comp (fst ℝ (V N) (V N)))
      ((TauCeti.stdSymplecticForm (V := V N)).hamiltonianVectorField H z) =
      (TauCeti.stdSymplecticForm (V := V N)).poissonBracket (fun w ↦ w.1 i) H z := by
    rw [TauCeti.SymplecticForm.poissonBracket_eq_fderiv]
    exact (((projCoord i).comp (fst ℝ (V N) (V N))).hasFDerivAt.fderiv).symm ▸ rfl
  have hθi : ((projCoord i).comp (fderiv ℝ θAsymp z))
      ((TauCeti.stdSymplecticForm (V := V N)).hamiltonianVectorField H z) = 0 := by
    have hc := hcomm i; rw [TauCeti.SymplecticForm.poissonBracket_eq_fderiv] at hc
    change fderiv ℝ (projCoord i ∘ θAsymp) z _ = 0 at hc
    rwa [((projCoord i).hasFDerivAt.comp z hθ.hasFDerivAt).fderiv] at hc
  simp only [add_apply, smul_apply, smul_eq_mul, hx, hθi, mul_zero, add_zero]; ring

/-! ### 3. Cluster Decoupling and Finite-Range Quasipotentials for Semiclassical Bethe Systems -/

/-- Relabelling equivariance of the asymptotic momentum map $\boldsymbol{\theta}$. -/
@[simp] theorem asymptoticTheta_permPhase {N : ℕ} (P : BethePotential) (σ : Equiv.Perm (Fin N))
    (z : V N × V N) : asymptoticTheta P (permPhase σ z) = permV σ (asymptoticTheta P z) := by
  simp [permPhase_def]

/-- Relabelling equivariance of the asymptotic impact-parameter coordinate $\mathbf{y}$. -/
@[simp] theorem asymptoticY_permPhase {N : ℕ} (P : BethePotential) (σ : Equiv.Perm (Fin N))
    (z : V N × V N) : asymptoticY P (permPhase σ z) = permV σ (asymptoticY P z) := by
  simp [permPhase_def]

/-- Particle-relabelling invariance of the semiclassical Bethe Hamiltonian $H_\psi$. -/
theorem isRelabellingInvariant_hamiltonian {N : ℕ} (P : BethePotential) :
    IsRelabellingInvariant (hamiltonian (N := N) P) :=
  isRelabellingInvariant_iff.2 fun _ _ ↦ by simp [permPhase_def]

/-- Single-particle identity $\theta_0(x_0, p_0) = p_0$ for $N = 1$. -/
@[simp] theorem asymptoticTheta_one_apply (P : BethePotential) (z : V 1 × V 1) :
    asymptoticTheta P z 0 = z.2 0 := by
  have h := congrArg (fun v : V 1 ↦ v 0) (cbaP_asymptoticTheta P z)
  have hempty : Finset.univ.erase (0 : Fin 1) = ∅ := Finset.eq_empty_of_forall_notMem fun j hj ↦
    (Finset.ne_of_mem_erase hj) (Subsingleton.elim j 0)
  rwa [cbaP_apply, hempty, Finset.sum_empty, add_zero] at h

private lemma orderEmbOfFin_orderIsoOfFin_symm {N : ℕ} (I : Finset (Fin N)) {k : Fin N}
    (hk : k ∈ I) : I.orderEmbOfFin rfl ((I.orderIsoOfFin rfl).symm ⟨k, hk⟩) = k :=
  (Finset.coe_orderIsoOfFin_apply I rfl _).symm.trans
    (congrArg Subtype.val ((I.orderIsoOfFin rfl).apply_symm_apply ⟨k, hk⟩))

private lemma cbaP_coord_of_subPhase {N : ℕ} (P : BethePotential) {I : Finset (Fin N)}
    {z : V N × V N} {θ : V N}
    (hθI : ∀ r : Fin I.card, θ (I.orderEmbOfFin rfl r) = asymptoticTheta P (subPhase I z) r)
    {k : Fin N} (hk : k ∈ I) (hsep_out : ∀ m : Fin N, m ∉ I → P.ε ≤ |z.1 k - z.1 m|) :
    cbaP P z.1 θ k = z.2 k := by
  classical
  let eI := I.orderIsoOfFin rfl; let r : Fin I.card := eI.symm ⟨k, hk⟩
  have hkr : I.orderEmbOfFin rfl r = k := orderEmbOfFin_orderIsoOfFin_symm I hk
  have hsum_red : ∑ m ∈ Finset.univ.erase k, partialX P (z.1 k - z.1 m) (θ k - θ m) =
      ∑ m ∈ I.erase k, partialX P (z.1 k - z.1 m) (θ k - θ m) :=
    (Finset.sum_subset (Finset.erase_subset_erase k (Finset.subset_univ I)) fun m hm hnot ↦
      partialX_eq_zero_of_abs_ge P _ (hsep_out m fun hmI ↦
        hnot (Finset.mem_erase.2 ⟨Finset.ne_of_mem_erase hm, hmI⟩))).symm
  have hsum_bij : ∑ r' ∈ Finset.univ.erase r,
        partialX P ((subPhase I z).1 r - (subPhase I z).1 r')
          (asymptoticTheta P (subPhase I z) r - asymptoticTheta P (subPhase I z) r') =
      ∑ m ∈ I.erase k, partialX P (z.1 k - z.1 m) (θ k - θ m) :=
    Finset.sum_nbij (fun r' ↦ I.orderEmbOfFin rfl r')
      (fun r' hr' ↦ Finset.mem_erase.2 ⟨fun heq ↦ (Finset.ne_of_mem_erase hr')
        ((I.orderEmbOfFin rfl).injective (heq.trans hkr.symm)), I.orderEmbOfFin_mem rfl r'⟩)
      (fun _ _ _ _ h ↦ (I.orderEmbOfFin rfl).injective h)
      (fun m hm ↦ ⟨eI.symm ⟨m, Finset.mem_of_mem_erase hm⟩,
        Finset.mem_erase.2 ⟨fun hr' ↦ (Finset.ne_of_mem_erase hm) <|
          (orderEmbOfFin_orderIsoOfFin_symm I (Finset.mem_of_mem_erase hm)).symm.trans
            ((congrArg (I.orderEmbOfFin rfl) hr').trans hkr), Finset.mem_univ _⟩,
        orderEmbOfFin_orderIsoOfFin_symm I (Finset.mem_of_mem_erase hm)⟩)
      fun r' _ ↦ by simp only [subPhase_fst, subVec_apply, hkr, ← hθI r, ← hθI r']
  have hcbaI := congrArg (fun v : V I.card ↦ v r) (cbaP_asymptoticTheta P (subPhase I z))
  rw [cbaP_apply, hsum_bij, ← hθI r, subPhase_snd, subVec_apply, hkr] at hcbaI
  rwa [cbaP_apply, hsum_red]

/-- Bipartition decoupling of $\boldsymbol{\theta}(\mathbf{x}, \mathbf{p})$ when
$|x_i - x_j| \ge \varepsilon$ for all $i \in I$, $j \in J$. -/
theorem asymptoticTheta_subPhase_of_bipartition {N : ℕ} (P : BethePotential)
    {I J : Finset (Fin N)} (hdisj : Disjoint I J) (hunion : I ∪ J = Finset.univ)
    {z : V N × V N} (hsep : ∀ i ∈ I, ∀ j ∈ J, P.ε ≤ |z.1 i - z.1 j|) :
    (∀ r : Fin I.card,
        asymptoticTheta P z (I.orderEmbOfFin rfl r) = asymptoticTheta P (subPhase I z) r) ∧
      ∀ s : Fin J.card,
        asymptoticTheta P z (J.orderEmbOfFin rfl s) = asymptoticTheta P (subPhase J z) s := by
  classical
  let eI := I.orderIsoOfFin rfl; let eJ := J.orderIsoOfFin rfl
  have hmJ : ∀ {k : Fin N}, k ∉ I → k ∈ J := fun {k} hk ↦
    (Finset.mem_union.1 (hunion ▸ Finset.mem_univ k)).resolve_left hk
  let θ : V N := WithLp.toLp 2 fun k ↦
    if hk : k ∈ I then asymptoticTheta P (subPhase I z) (eI.symm ⟨k, hk⟩)
    else asymptoticTheta P (subPhase J z) (eJ.symm ⟨k, hmJ hk⟩)
  have hθI (r : Fin I.card) : θ (I.orderEmbOfFin rfl r) = asymptoticTheta P (subPhase I z) r := by
    have hk := I.orderEmbOfFin_mem rfl r
    have heq : (⟨I.orderEmbOfFin rfl r, hk⟩ : I) = eI r :=
      Subtype.ext (Finset.coe_orderIsoOfFin_apply I rfl r).symm
    change (if hk' : I.orderEmbOfFin rfl r ∈ I then
      asymptoticTheta P (subPhase I z) (eI.symm ⟨I.orderEmbOfFin rfl r, hk'⟩) else _) = _
    rw [dite_eq_left hk, heq, OrderIso.symm_apply_apply]
  have hθJ (s : Fin J.card) : θ (J.orderEmbOfFin rfl s) = asymptoticTheta P (subPhase J z) s := by
    have hkI : J.orderEmbOfFin rfl s ∉ I := fun h ↦
      Finset.disjoint_left.1 hdisj h (J.orderEmbOfFin_mem rfl s)
    have heq : (⟨J.orderEmbOfFin rfl s, hmJ hkI⟩ : J) = eJ s :=
      Subtype.ext (Finset.coe_orderIsoOfFin_apply J rfl s).symm
    change (if hk' : J.orderEmbOfFin rfl s ∈ I then _ else
      asymptoticTheta P (subPhase J z) (eJ.symm ⟨J.orderEmbOfFin rfl s, hmJ hk'⟩)) = _
    rw [dite_eq_right hkI, heq, OrderIso.symm_apply_apply]
  have hcbaP : cbaP P z.1 θ = z.2 := by
    ext k; by_cases hk : k ∈ I
    · exact cbaP_coord_of_subPhase P hθI hk fun m hmI ↦ hsep k hk m (hmJ hmI)
    · exact cbaP_coord_of_subPhase P hθJ (hmJ hk) fun m hmJ' ↦
        abs_sub_comm (z.1 m) (z.1 k) ▸ hsep m
          ((Finset.mem_union.1 (hunion ▸ Finset.mem_univ m)).resolve_right hmJ') k (hmJ hk)
  have hθ_eq : asymptoticTheta P z = θ := by
    rw [asymptoticTheta_apply, ← hcbaP, thetaOfXPDiffeo_cbaP]
  exact ⟨fun r ↦ hθ_eq ▸ hθI r, fun s ↦ hθ_eq ▸ hθJ s⟩

/-- Single-particle isolation: if $|x_i - x_j| \ge \varepsilon$ for all $i \neq j$, then
$\theta_j(\mathbf{x}, \mathbf{p}) = p_j$. -/
theorem asymptoticTheta_singleton_of_sep {N : ℕ} (P : BethePotential) {z : V N × V N}
    {j : Fin N} (hsep : ∀ i : Fin N, i ≠ j → P.ε ≤ |z.1 i - z.1 j|) :
    asymptoticTheta P z j = z.2 j := by
  classical
  let J : Finset (Fin N) := {j}
  have h := (asymptoticTheta_subPhase_of_bipartition P (I := J) (J := Jᶜ) disjoint_compl_right
    (Finset.union_compl J) fun m hm i hi ↦ (Finset.mem_singleton.1 hm).symm ▸
      abs_sub_comm (z.1 i) (z.1 j) ▸ hsep i (by simpa [J] using hi)).1 ⟨0, by simp [J]⟩
  have hemb : J.orderEmbOfFin rfl ⟨0, by simp [J]⟩ = j :=
    Finset.mem_singleton.1 (J.orderEmbOfFin_mem rfl ⟨0, by simp [J]⟩)
  have hcard : J.card = 1 := Finset.card_singleton j
  have hcba := congrArg (fun v : V J.card ↦ v ⟨0, by simp [J]⟩)
    (cbaP_asymptoticTheta P (subPhase J z))
  have hempty : Finset.univ.erase (⟨0, by simp [J]⟩ : Fin J.card) = ∅ :=
    Finset.eq_empty_of_forall_notMem fun s hs ↦ (Finset.ne_of_mem_erase hs) (Fin.ext (by omega))
  rw [cbaP_apply, hempty, Finset.sum_empty, add_zero, subPhase_snd, subVec_apply, hemb] at hcba
  exact (hemb ▸ h).trans hcba

/-- Vanishing of cross-cluster partial derivatives $\partial_{x_i} \theta_j = \partial_{p_i}
\theta_j = 0$ when $|x_i - x_j| > \varepsilon$ across $I \sqcup J$. -/
theorem fderiv_asymptoticTheta_cross_eq_zero {N : ℕ} (P : BethePotential)
    {I J : Finset (Fin N)} (hdisj : Disjoint I J) (hunion : I ∪ J = Finset.univ)
    {z : V N × V N} (hsep : ∀ i ∈ I, ∀ j ∈ J, P.ε < |z.1 i - z.1 j|)
    {i j : Fin N} (hi : i ∈ I) (hj : j ∈ J) :
    fderiv ℝ (fun w ↦ asymptoticTheta P w j) z (EuclideanSpace.single i 1, 0) = 0 ∧
      fderiv ℝ (fun w ↦ asymptoticTheta P w j) z (0, EuclideanSpace.single i 1) = 0 := by
  classical
  let U : Set (V N) := ⋂ a ∈ I, ⋂ b ∈ J, {x : V N | P.ε < |x a - x b|}
  have hU_open : IsOpen U := isOpen_biInter_finset fun a _ ↦ isOpen_biInter_finset fun b _ ↦
    isOpen_lt continuous_const (((projCoord a).continuous.sub (projCoord b).continuous).abs)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU_open z.1
    (by simp only [U, mem_iInter, mem_ofPred_eq]; exact hsep)
  let s0 : Fin J.card := (J.orderIsoOfFin rfl).symm ⟨j, hj⟩
  have hjs : J.orderEmbOfFin rfl s0 = j := orderEmbOfFin_orderIsoOfFin_symm J hj
  have hiJ : i ∉ J := fun h ↦ Finset.disjoint_left.1 hdisj hi h
  have hdiff : DifferentiableAt ℝ (fun w ↦ asymptoticTheta P w j) z :=
    (((projCoord j).contDiff.comp (contDiff_asymptoticTheta P)).differentiable one_ne_zero) z
  have hconst {v : V N × V N} (hv : v = basisX i ∨ v = basisP i) (t : ℝ) (ht : |t| < r) :
      asymptoticTheta P (z + t • v) j = asymptoticTheta P z j := by
    have hwU : (z + t • v).1 ∈ U := hball (by
      rw [Metric.mem_ball, dist_eq_norm]; exact (norm_shift_fst_le hv z t).trans_lt ht)
    have hsep_w (a) (ha : a ∈ I) (b) (hb : b ∈ J) : P.ε ≤ |(z + t • v).1 a - (z + t • v).1 b| := by
      simp only [U, mem_iInter, mem_ofPred_eq] at hwU; exact (hwU a ha b hb).le
    rw [← hjs, (asymptoticTheta_subPhase_of_bipartition P hdisj hunion hsep_w).2 s0,
      (asymptoticTheta_subPhase_of_bipartition P hdisj hunion
        (fun a ha b hb ↦ (hsep a ha b hb).le)).2 s0, subPhase_add_basis_eq hiJ hv z t]
  exact ⟨fderiv_apply_eq_zero_of_const_along hdiff hr (hconst (Or.inl rfl)),
    fderiv_apply_eq_zero_of_const_along hdiff hr (hconst (Or.inr rfl))⟩

/-- Cluster restriction of $\boldsymbol{\theta}$ on every connected cluster
$I \in P_\varepsilon(\mathbf{x})$. -/
theorem asymptoticTheta_clusterPartition {N : ℕ} (P : BethePotential) (z : V N × V N)
    {I : Finset (Fin N)} (hI : I ∈ clusterPartition P.ε z.1) (r : Fin I.card) :
    asymptoticTheta P z (I.orderEmbOfFin rfl r) = asymptoticTheta P (subPhase I z) r := by
  classical
  refine (asymptoticTheta_subPhase_of_bipartition P (J := Iᶜ) disjoint_compl_right
    (Finset.union_compl I) fun i hi j hj ↦ ?_).1 r
  exact (lt_abs_sub_of_mem_clusterPartition_ne hI (mem_clusterPartition_iff.2 ⟨j, rfl⟩)
    (fun heq ↦ (Finset.mem_compl.1 hj) (heq.symm ▸ self_mem_clusterOf P.ε z.1 j)) hi
    (self_mem_clusterOf P.ε z.1 j)).le

/-- The $a$-th semiclassical Bethe conserved charge $Q_a = \sum_{i=1}^N \theta_i^a$. -/
def betheCharge (P : BethePotential) (a N : ℕ) (z : V N × V N) : ℝ :=
  ∑ i : Fin N, (asymptoticTheta P z i) ^ a

lemma betheCharge_def (P : BethePotential) (a N : ℕ) :
    betheCharge P a N = fun z ↦ ∑ i : Fin N, (asymptoticTheta P z i) ^ a := by rfl
@[simp] lemma betheCharge_apply (P : BethePotential) (a N : ℕ) (z : V N × V N) :
    betheCharge P a N z = ∑ i : Fin N, (asymptoticTheta P z i) ^ a := by rfl

/-- The $a$-th semiclassical Bethe quasipotential $V_a = \sum_{i=1}^N (\theta_i^a - p_i^a)$. -/
def betheQuasiPotential (P : BethePotential) (a N : ℕ) (z : V N × V N) : ℝ :=
  ∑ i : Fin N, ((asymptoticTheta P z i) ^ a - (z.2 i) ^ a)

lemma betheQuasiPotential_def (P : BethePotential) (a N : ℕ) :
    betheQuasiPotential P a N =
      fun z ↦ ∑ i : Fin N, ((asymptoticTheta P z i) ^ a - (z.2 i) ^ a) := by rfl
@[simp] lemma betheQuasiPotential_apply (P : BethePotential) (a N : ℕ) (z : V N × V N) :
    betheQuasiPotential P a N z =
      ∑ i : Fin N, ((asymptoticTheta P z i) ^ a - (z.2 i) ^ a) := by rfl

theorem contDiff_betheCharge (P : BethePotential) (a N : ℕ) : ContDiff ℝ 1 (betheCharge P a N) :=
  ContDiff.sum fun i _ ↦ (((projCoord i).contDiff.comp (contDiff_asymptoticTheta P)).pow a)

theorem contDiff_betheQuasiPotential (P : BethePotential) (a N : ℕ) :
    ContDiff ℝ 1 (betheQuasiPotential P a N) :=
  ContDiff.sum fun i _ ↦ (((projCoord i).contDiff.comp (contDiff_asymptoticTheta P)).pow a).sub
    (((projCoord i).contDiff.comp contDiff_snd).pow a)

theorem isRelabellingInvariant_betheQuasiPotential (P : BethePotential) (a N : ℕ) :
    IsRelabellingInvariant (betheQuasiPotential P a N) :=
  isRelabellingInvariant_iff.2 fun σ z ↦ by
    simp only [betheQuasiPotential_apply, asymptoticTheta_permPhase, permPhase_snd, permV_apply]
    exact Equiv.sum_comp σ fun i ↦ (asymptoticTheta P z i) ^ a - (z.2 i) ^ a

theorem betheQuasiPotential_one_eq_zero (P : BethePotential) (a : ℕ) (z : V 1 × V 1) :
    betheQuasiPotential P a 1 z = 0 := by simp [betheQuasiPotential_apply]

theorem betheCharge_eq_add_betheQuasiPotential (P : BethePotential) (a N : ℕ) (z : V N × V N) :
    betheCharge P a N z = (∑ i : Fin N, (z.2 i) ^ a) + betheQuasiPotential P a N z := by
  simp only [betheCharge_apply, betheQuasiPotential_apply, Finset.sum_sub_distrib]; ring

/-- Mutual involution $\{Q_a, Q_b\} = 0$ of all semiclassical Bethe conserved charges. -/
theorem poissonBracket_betheCharge_betheCharge (P : BethePotential) (a b N : ℕ) (z : V N × V N) :
    (TauCeti.stdSymplecticForm (V := V N)).poissonBracket
      (betheCharge P a N) (betheCharge P b N) z = 0 :=
  poissonBracket_powerSum_eq_zero (contDiff_asymptoticTheta P)
    (poissonBracket_asymptoticTheta_asymptoticTheta P) a b z

/-- Conservation $\{Q_a, H_\psi\} = 0$ of every semiclassical Bethe charge under $H_\psi$. -/
theorem poissonBracket_betheCharge_hamiltonian (P : BethePotential) (a N : ℕ) (z : V N × V N) :
    (TauCeti.stdSymplecticForm (V := V N)).poissonBracket
      (betheCharge P a N) (hamiltonian P) z = 0 := by
  rw [hamiltonian_def, show (fun z : V N × V N ↦ (1 / 2 : ℝ) * ∑ i : Fin N,
    (asymptoticTheta P z i) ^ 2) = fun z ↦ (1 / 2 : ℝ) * betheCharge P 2 N z from rfl,
    TauCeti.SymplecticForm.poissonBracket_const_mul_right,
    poissonBracket_betheCharge_betheCharge, mul_zero]

/-- Uniform $N$-independent cluster decomposition of `betheQuasiPotential`. -/
theorem betheQuasiPotential_eq_sum_clusterPartition (P : BethePotential) (a N : ℕ)
    (z : V N × V N) : betheQuasiPotential P a N z =
      ∑ I ∈ clusterPartition P.ε z.1, betheQuasiPotential P a I.card (subPhase I z) := by
  classical
  have hI : ∀ I ∈ clusterPartition P.ε z.1, betheQuasiPotential P a I.card (subPhase I z) =
      ∑ i ∈ id I, ((asymptoticTheta P z i) ^ a - (z.2 i) ^ a) := fun I hI ↦ by
    simp only [betheQuasiPotential_apply, id_eq,
      ← sum_orderEmbOfFin I fun i ↦ (asymptoticTheta P z i) ^ a - (z.2 i) ^ a]
    exact Finset.sum_congr rfl fun r _ ↦ by
      rw [asymptoticTheta_clusterPartition P z hI r, subPhase_snd, subVec_apply]
  rw [Finset.sum_congr rfl hI, ← Finset.sum_biUnion (pairwise_disjoint_clusterPartition P.ε z.1),
    biUnion_clusterPartition, betheQuasiPotential_apply]

/-- Every quasipotential $V_a$ satisfies finite-range clustering at range $\varepsilon$. -/
theorem hasFiniteRangePotentialAt_betheQuasiPotential (P : BethePotential) (a N : ℕ) :
    HasFiniteRangePotentialAt P.ε (betheQuasiPotential P a N) :=
  hasFiniteRangePotentialAt_iff.2 ⟨P.ε_pos, betheQuasiPotential P a,
    contDiff_betheQuasiPotential P a, betheQuasiPotential_one_eq_zero P a,
    betheQuasiPotential_eq_sum_clusterPartition P a N⟩

/-- Every conserved charge $Q_a$ has finite-range interaction at range $\varepsilon$. -/
theorem hasFiniteRangeInteractionAt_betheCharge (P : BethePotential) (a N : ℕ) :
    HasFiniteRangeInteractionAt P.ε (fun p ↦ p ^ a) (betheCharge P a N) :=
  hasFiniteRangeInteractionAt_iff.2 ⟨contDiff_id.pow a, contDiff_betheCharge P a N,
    betheQuasiPotential P a N, contDiff_betheQuasiPotential P a N,
    hasFiniteRangePotentialAt_betheQuasiPotential P a N,
    betheCharge_eq_add_betheQuasiPotential P a N⟩

/-! ### 4. Impact Parameters, Factorised Scattering, Summary Theorem, and Bethe Current Locality -/

/-- Outgoing ($t \to +\infty$) impact-parameter coordinate $x_i^+(\mathbf{x}, \mathbf{p})$. -/
def impactXPlus (P : BethePotential) {N : ℕ} (z : V N × V N) : V N :=
  let y := asymptoticY P z; let θ := asymptoticTheta P z
  WithLp.toLp 2 fun i ↦ y i - ∑ j ∈ Finset.univ.erase i,
    if 0 < θ i - θ j then partialThetaPos P (θ i - θ j)
    else if θ i - θ j < 0 then partialThetaNeg P (θ i - θ j) else partialTheta P 0 (θ i - θ j)

lemma impactXPlus_def (P : BethePotential) {N : ℕ} (z : V N × V N) :
    impactXPlus P z = WithLp.toLp 2 fun i ↦ asymptoticY P z i - ∑ j ∈ Finset.univ.erase i,
      if 0 < asymptoticTheta P z i - asymptoticTheta P z j then
        partialThetaPos P (asymptoticTheta P z i - asymptoticTheta P z j)
      else if asymptoticTheta P z i - asymptoticTheta P z j < 0 then
        partialThetaNeg P (asymptoticTheta P z i - asymptoticTheta P z j)
      else partialTheta P 0 (asymptoticTheta P z i - asymptoticTheta P z j) := by rfl
@[simp] lemma impactXPlus_apply (P : BethePotential) {N : ℕ} (z : V N × V N) (i : Fin N) :
    impactXPlus P z i = asymptoticY P z i - ∑ j ∈ Finset.univ.erase i,
      if 0 < asymptoticTheta P z i - asymptoticTheta P z j then
        partialThetaPos P (asymptoticTheta P z i - asymptoticTheta P z j)
      else if asymptoticTheta P z i - asymptoticTheta P z j < 0 then
        partialThetaNeg P (asymptoticTheta P z i - asymptoticTheta P z j)
      else partialTheta P 0 (asymptoticTheta P z i - asymptoticTheta P z j) := by rfl

/-- Incoming ($t \to -\infty$) impact-parameter coordinate $x_i^-(\mathbf{x}, \mathbf{p})$. -/
def impactXMinus (P : BethePotential) {N : ℕ} (z : V N × V N) : V N :=
  let y := asymptoticY P z; let θ := asymptoticTheta P z
  WithLp.toLp 2 fun i ↦ y i - ∑ j ∈ Finset.univ.erase i,
    if 0 < θ i - θ j then partialThetaNeg P (θ i - θ j)
    else if θ i - θ j < 0 then partialThetaPos P (θ i - θ j) else partialTheta P 0 (θ i - θ j)

lemma impactXMinus_def (P : BethePotential) {N : ℕ} (z : V N × V N) :
    impactXMinus P z = WithLp.toLp 2 fun i ↦ asymptoticY P z i - ∑ j ∈ Finset.univ.erase i,
      if 0 < asymptoticTheta P z i - asymptoticTheta P z j then
        partialThetaNeg P (asymptoticTheta P z i - asymptoticTheta P z j)
      else if asymptoticTheta P z i - asymptoticTheta P z j < 0 then
        partialThetaPos P (asymptoticTheta P z i - asymptoticTheta P z j)
      else partialTheta P 0 (asymptoticTheta P z i - asymptoticTheta P z j) := by rfl
@[simp] lemma impactXMinus_apply (P : BethePotential) {N : ℕ} (z : V N × V N) (i : Fin N) :
    impactXMinus P z i = asymptoticY P z i - ∑ j ∈ Finset.univ.erase i,
      if 0 < asymptoticTheta P z i - asymptoticTheta P z j then
        partialThetaNeg P (asymptoticTheta P z i - asymptoticTheta P z j)
      else if asymptoticTheta P z i - asymptoticTheta P z j < 0 then
        partialThetaPos P (asymptoticTheta P z i - asymptoticTheta P z j)
      else partialTheta P 0 (asymptoticTheta P z i - asymptoticTheta P z j) := by rfl

/-- Two-body factorisation of the total impact-parameter shift $x_i^+ - x_i^-$. -/
theorem impactXPlus_sub_impactXMinus (P : BethePotential) {N : ℕ} (z : V N × V N) (i : Fin N) :
    impactXPlus P z i - impactXMinus P z i = ∑ j ∈ Finset.univ.erase i,
      Real.sign (asymptoticTheta P z j - asymptoticTheta P z i) *
        scatteringShift P (asymptoticTheta P z i - asymptoticTheta P z j) := by
  rw [impactXPlus_apply, impactXMinus_apply, sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  set d := asymptoticTheta P z i - asymptoticTheta P z j
  rw [show asymptoticTheta P z j - asymptoticTheta P z i = -d by dsimp [d]; ring]
  rcases lt_trichotomy 0 d with hpos | h0 | hneg
  · rw [ite_eq_left hpos, ite_eq_left hpos, Real.sign_of_neg (neg_lt_zero.2 hpos),
      scatteringShift_def]; ring
  · rw [← h0]; simp
  · have hn : ¬ 0 < d := not_lt.2 hneg.le
    rw [ite_eq_right hn, ite_eq_left hneg, ite_eq_right hn, ite_eq_left hneg,
      Real.sign_of_pos (neg_pos.2 hneg), scatteringShift_def]; ring

private lemma partialThetaSign_of_neg (P : BethePotential) {d t : ℝ} (hd : d ≠ 0) (ht : t < 0) :
    partialThetaSign P (d * t) d = if 0 < d then partialThetaNeg P d
      else if d < 0 then partialThetaPos P d else partialTheta P 0 d := by
  rcases lt_or_gt_of_ne hd with h | h
  · simp [partialThetaSign_def, mul_pos_of_neg_of_neg h ht, not_lt.2 h.le, h]
  · simp [partialThetaSign_def, not_lt.2 (mul_nonpos_of_nonneg_of_nonpos h.le ht.le), h]

private lemma partialThetaSign_of_pos (P : BethePotential) {d t : ℝ} (hd : d ≠ 0) (ht : 0 < t) :
    partialThetaSign P (d * t) d = if 0 < d then partialThetaPos P d
      else if d < 0 then partialThetaNeg P d else partialTheta P 0 d := by
  rcases lt_or_gt_of_ne hd with h | h
  · simp [partialThetaSign_def, not_lt.2 (mul_nonpos_of_nonpos_of_nonneg h.le ht.le),
      not_lt.2 h.le, h]
  · simp [partialThetaSign_def, mul_pos h ht, h]

/-- Explicit asymptotic scattering structure for the $N$-particle semiclassical Bethe Hamiltonian
$H_\psi$ on $\mathcal{S}' = \omega(\mathbb{R}^{2N}_{\neq})$, with $\sigma^+ = \mathbf{1}$. -/
def betheAsymptoticScattering (P : BethePotential) (N : ℕ) :
    AsymptoticScattering N (hamiltonian P) (fun q ↦ scatteringShift P (q.1 - q.2)) where
  S' := (scatteringMap P N) '' (distinctMomentumSet N)
  dense_S' := (scatteringMap P N).surjective.denseRange.dense_image
    (scatteringMap P N).continuous (dense_distinctMomentumSet N)
  traj z t := trajectory P ((scatteringMap P N).symm z) t
  xMinus := impactXMinus P; xPlus := impactXPlus P; θAsymp := asymptoticTheta P; σPlus _ := 1
  traj_evol := by
    rintro _ ⟨u, hu, rfl⟩; rw [(scatteringMap P N).symm_apply_apply]
    exact ⟨trajectory_zero P u,
      fun t ↦ ⟨freeFlow t u, by simpa [freeFlow_apply] using hu, (trajectory_def P u t).symm⟩,
      hasDerivAt_trajectory_hamiltonianVectorField P u⟩
  distinct_θ := by
    rintro _ ⟨u, hu, rfl⟩ i j hij; simpa using (mem_distinctMomentumSet_iff u).1 hu i j hij
  asymp_neg := by
    rintro _ ⟨u, hu, rfl⟩ i
    rw [(scatteringMap P N).symm_apply_apply, asymptoticTheta_scatteringMap]
    refine ⟨tendsto_const_nhds.congr' ?_, tendsto_const_nhds.congr' ?_⟩
    · filter_upwards [eventually_le_atBot (-separationTime P u)] with t ht
      rw [trajectory_snd_eq_of_separationTime P hu (by
        rw [abs_of_neg (lt_of_le_of_lt ht (neg_lt_zero.2 (separationTime_pos P u)))]; linarith)]
    · filter_upwards [eventually_le_atBot (-separationTime P u)] with t ht
      have ht_neg : t < 0 := lt_of_le_of_lt ht (neg_lt_zero.2 (separationTime_pos P u))
      rw [trajectory_fst_eq_of_separationTime P hu (by rw [abs_of_neg ht_neg]; linarith) i,
        impactXMinus_apply, asymptoticY_scatteringMap, asymptoticTheta_scatteringMap,
        Finset.sum_congr rfl fun j hj ↦ partialThetaSign_of_neg P (sub_ne_zero.2
          ((mem_distinctMomentumSet_iff u).1 hu i j (Finset.ne_of_mem_erase hj).symm)) ht_neg]
      ring
  asymp_pos := by
    rintro _ ⟨u, hu, rfl⟩ i; simp only [Equiv.Perm.coe_one, id_eq,
      (scatteringMap P N).symm_apply_apply, asymptoticTheta_scatteringMap]
    refine ⟨tendsto_const_nhds.congr' ?_, tendsto_const_nhds.congr' ?_⟩
    · filter_upwards [eventually_ge_atTop (separationTime P u)] with t ht
      rw [trajectory_snd_eq_of_separationTime P hu (ht.trans (le_abs_self t))]
    · filter_upwards [eventually_ge_atTop (separationTime P u)] with t ht
      have ht_pos : 0 < t := lt_of_lt_of_le (separationTime_pos P u) ht
      rw [trajectory_fst_eq_of_separationTime P hu (ht.trans (le_abs_self t)) i, impactXPlus_apply,
        asymptoticY_scatteringMap, asymptoticTheta_scatteringMap, Finset.sum_congr rfl fun j hj ↦
          partialThetaSign_of_pos P (sub_ne_zero.2 ((mem_distinctMomentumSet_iff u).1 hu i j
            (Finset.ne_of_mem_erase hj).symm)) ht_pos]; ring
  factorised z _ i := impactXPlus_sub_impactXMinus P z i
  bijOn_in := by
    let shiftVec : V N → V N := fun θ ↦ WithLp.toLp 2 fun i ↦ ∑ j ∈ Finset.univ.erase i,
      if 0 < θ i - θ j then partialThetaNeg P (θ i - θ j)
      else if θ i - θ j < 0 then partialThetaPos P (θ i - θ j) else partialTheta P 0 (θ i - θ j)
    let shear : V N × V N → V N × V N := fun u ↦ (u.1 - shiftVec u.2, u.2)
    have hcomp : (fun z ↦ (impactXMinus P z, asymptoticTheta P z)) =
        shear ∘ (scatteringMap P N).symm := by
      ext z <;> simp [shear, shiftVec, impactXMinus_apply, asymptoticY_def, asymptoticTheta_def]
    rw [hcomp]
    refine (BijOn.mk (fun u hu ↦ by simpa [shear] using hu) (fun u₁ _ u₂ _ h ↦ ?_)
      (fun w hw ↦ ⟨(w.1 + shiftVec w.2, w.2), by simpa using hw, by simp [shear]⟩)).comp
      ⟨by rintro _ ⟨u, hu, rfl⟩; simpa using hu, (scatteringMap P N).symm.injective.injOn,
       fun u hu ↦ ⟨scatteringMap P N u, ⟨u, hu, rfl⟩, (scatteringMap P N).symm_apply_apply u⟩⟩
    have h2 : u₁.2 = u₂.2 := by simpa [shear] using congrArg Prod.snd h
    have h1 : u₁.1 - shiftVec u₁.2 = u₂.1 - shiftVec u₂.2 := by
      simpa [shear] using congrArg Prod.fst h
    rw [h2, sub_left_inj] at h1; exact Prod.ext h1 h2

/-- Every semiclassical Bethe Hamiltonian sequence $(H_\psi)_N$ defines a finite-range tracer
dynamics at interaction range $\varepsilon$ with shift $\varphi(\theta - \theta')$. -/
theorem isFiniteRangeTracerDynamics_hamiltonian (P : BethePotential) :
    IsFiniteRangeTracerDynamics P.ε (fun N ↦ hamiltonian (N := N) P)
      (fun q ↦ scatteringShift P (q.1 - q.2)) (fun N ↦ asymptoticTheta (N := N) P) :=
  isFiniteRangeTracerDynamics_iff.2 ⟨P.ε_pos,
    (contDiff_scatteringShift P).comp (contDiff_fst.sub contDiff_snd),
    fun _ ↦ ⟨contDiff_hamiltonian P, isRelabellingInvariant_hamiltonian P,
      contDiff_asymptoticTheta P⟩,
    fun N ↦ ⟨betheAsymptoticScattering P N, fun _ _ ↦ rfl, rfl⟩, fun _ r z ↦ asymptoticTheta P z r,
    fun _ r ↦ (projCoord r).contDiff.comp (contDiff_asymptoticTheta P),
    fun _ z _ hI r ↦ asymptoticTheta_clusterPartition P z hI r⟩

/-- Every semiclassical Bethe Hamiltonian sequence $(H_\psi)_N$ defines a tracer dynamics. -/
theorem isTracerDynamics_hamiltonian (P : BethePotential) :
    IsTracerDynamics (fun N ↦ hamiltonian (N := N) P) (fun q ↦ scatteringShift P (q.1 - q.2)) :=
  isTracerDynamics_iff.2 ⟨(contDiff_scatteringShift P).comp (contDiff_fst.sub contDiff_snd),
    fun _ ↦ ⟨contDiff_hamiltonian P, isRelabellingInvariant_hamiltonian P⟩,
    fun N ↦ ⟨betheAsymptoticScattering P N, fun _ _ ↦ rfl⟩⟩

/-- Every semiclassical Bethe Hamiltonian sequence $(H_\psi)_N$ has elastic factorised scattering.
-/
theorem hasElasticFactorisedScattering_hamiltonian (P : BethePotential) :
    HasElasticFactorisedScattering (fun N ↦ hamiltonian (N := N) P)
      (fun q ↦ scatteringShift P (q.1 - q.2)) :=
  hasElasticFactorisedScattering_iff.2
    ⟨(contDiff_scatteringShift P).comp (contDiff_fst.sub contDiff_snd),
     fun _ ↦ ⟨contDiff_hamiltonian P, isRelabellingInvariant_hamiltonian P⟩,
     fun N ↦ ⟨betheAsymptoticScattering P N⟩⟩

/-- Every semiclassical Bethe Hamiltonian sequence $(H_\psi)_N$ is Liouville integrable with
finite-range interaction. -/
theorem isFiniteRangeLiouvilleIntegrable_hamiltonian (P : BethePotential) :
    IsFiniteRangeLiouvilleIntegrable (fun N ↦ hamiltonian (N := N) P) :=
  isFiniteRangeLiouvilleIntegrable_of_tracer (θLoc := fun _ r z ↦ asymptoticTheta P z r)
    (isFiniteRangeTracerDynamics_hamiltonian P)
    (fun _ r ↦ (projCoord r).contDiff.comp (contDiff_asymptoticTheta P))
    (fun _ z _ hI r ↦ asymptoticTheta_clusterPartition P z hI r) (fun _ _ _ _ ↦ by simp)
    (asymptoticTheta_one_apply P)
    (fun _ z ↦ surjective_fderiv_of_poissonBracket_eq_kronecker (y := asymptoticY P)
      (((contDiff_asymptoticTheta P).differentiable one_ne_zero) z)
      (fun i j ↦ poissonBracket_asymptoticY_asymptoticTheta P i j z))
    (fun _ i j z ↦ poissonBracket_asymptoticTheta_asymptoticTheta P i j z)
    (fun _ z ↦ hamiltonian_apply P z)

/-- Complete dynamical summary theorem for semiclassical Bethe systems: global $C^1$ scattering
diffeomorphisms and asymptotically linear trajectories, Hamiltonian generation, finite-range
Liouville integrability, isolated-cluster $\boldsymbol{\theta}$ decoupling, and elastic factorised
finite-range tracer scattering. -/
theorem dynamics_summary (P : BethePotential) :
    (∀ N : ℕ, IsContDiffDiffeomorph ℝ 1 (scatteringMap P N : V N × V N → V N × V N) ∧
      (∀ θ : V N, IsContDiffDiffeomorph ℝ 1 (xOfYThetaDiffeo P θ : V N → V N)) ∧
      (∀ θ : V N, ContDiff ℝ 1 (fun x : V N ↦ cbaP P x θ)) ∧
      ∀ u ∈ distinctMomentumSet N, ∃ T > 0, ∀ t : ℝ, T ≤ |t| →
        (trajectory P u t).2 = u.2 ∧ HasDerivAt (trajectory P u) (u.2, 0) t) ∧
    (∀ (N : ℕ) (u : V N × V N) (t : ℝ), HasDerivAt (trajectory P u)
      ((TauCeti.stdSymplecticForm (V := V N)).hamiltonianVectorField
        (hamiltonian P) (trajectory P u t)) t) ∧
    IsFiniteRangeLiouvilleIntegrable (fun N ↦ hamiltonian (N := N) P) ∧
    (∀ (N : ℕ) (z : V N × V N) (J : Finset (Fin N)),
      (∀ i : Fin N, i ∉ J → ∀ j ∈ J, P.ε < |z.1 i - z.1 j|) → ∀ s : Fin J.card,
        asymptoticTheta P z (J.orderEmbOfFin rfl s) = asymptoticTheta P (subPhase J z) s) ∧
    HasElasticFactorisedScattering (fun N ↦ hamiltonian (N := N) P)
      (fun q ↦ scatteringShift P (q.1 - q.2)) ∧
    IsFiniteRangeTracerDynamics P.ε (fun N ↦ hamiltonian (N := N) P)
      (fun q ↦ scatteringShift P (q.1 - q.2)) (fun N ↦ asymptoticTheta (N := N) P) := by
  refine ⟨fun N ↦ ?_, fun _ u t ↦ hasDerivAt_trajectory_hamiltonianVectorField P u t,
    isFiniteRangeLiouvilleIntegrable_hamiltonian P, fun N z J hsep s ↦ ?_,
    hasElasticFactorisedScattering_hamiltonian P, isFiniteRangeTracerDynamics_hamiltonian P⟩
  · obtain ⟨hω, hx, _, _, hasymp⟩ := trajectories_full P N
    exact ⟨hω, hx, fun θ ↦ (contDiff_cbaP P).comp (contDiff_id.prodMk contDiff_const),
      fun u hu ↦ let ⟨T, hT, hlin⟩ := hasymp u hu
        ⟨T, hT, fun t ht ↦ ⟨(hlin t ht).1, (hlin t ht).2.1⟩⟩⟩
  · classical
    exact (asymptoticTheta_subPhase_of_bipartition P (I := J) (J := Jᶜ) disjoint_compl_right
      (Finset.union_compl J) fun j hj i hi ↦
        abs_sub_comm (z.1 i) (z.1 j) ▸ (hsep i (Finset.mem_compl.1 hi) j hj).le).1 s

private def fderivProdLeftEquiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : E →L[ℝ] F) (B : F ≃L[ℝ] F) :
    (E × F) ≃L[ℝ] (E × F) where
  toFun w := (w.1, A w.1 + B w.2); invFun w := (w.1, B.symm (w.2 - A w.1))
  left_inv w := by ext <;> simp
  right_inv w := by ext <;> simp
  map_add' _ _ := by refine Prod.ext rfl ?_; simp; abel
  map_smul' _ _ := by refine Prod.ext rfl ?_; simp [smul_add]
  continuous_toFun := continuous_fst.prodMk
    ((A.continuous.comp continuous_fst).add (B.continuous.comp continuous_snd))
  continuous_invFun := continuous_fst.prodMk
    (B.symm.continuous.comp (continuous_snd.sub (A.continuous.comp continuous_fst)))

/-- Twice continuous differentiability of $\boldsymbol{\theta}(\mathbf{x}, \mathbf{p})$ when
$\psi \in C^3(\mathbb{R}^2)$. -/
theorem contDiff_two_asymptoticTheta_of_contDiff_three {N : ℕ} {P : BethePotential}
    (hψ : ContDiff ℝ 3 P.ψ) : ContDiff ℝ 2 (asymptoticTheta (N := N) P) := by
  have hpX : ContDiff ℝ 2 (fun z : ℝ × ℝ ↦ partialX P z.1 z.2) := by
    have heq : (fun z : ℝ × ℝ ↦ partialX P z.1 z.2) = fun z ↦ fderiv ℝ P.ψ z (1, 0) := by
      ext z; simpa using
        congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ ↦ L (1, 0)) (hasFDerivAt_ψ P z.1 z.2).fderiv.symm
    rw [heq]; exact (hψ.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hcbaP2 : ContDiff ℝ 2 (fun z : V N × V N ↦ cbaP P z.1 z.2) := by
    refine (EuclideanSpace.equiv (Fin N) ℝ).symm.contDiff.comp (contDiff_pi.2 fun i ↦ ?_)
    rw [funext fun x : V N × V N ↦ cbaP_apply P x.1 x.2 i]
    exact ((projCoord i).contDiff.comp contDiff_snd).add (ContDiff.sum fun j _ ↦ hpX.comp
      ((((projCoord i).contDiff.comp contDiff_fst).sub
        ((projCoord j).contDiff.comp contDiff_fst)).prodMk
      (((projCoord i).contDiff.comp contDiff_snd).sub ((projCoord j).contDiff.comp contDiff_snd))))
  let e : (V N × V N) ≃ₜ (V N × V N) :=
    { toFun := fun z ↦ (z.1, cbaP P z.1 z.2), invFun := fun z ↦ (z.1, asymptoticTheta P z)
      left_inv := fun z ↦ Prod.ext rfl (by simp [asymptoticTheta_apply])
      right_inv := fun z ↦ Prod.ext rfl (cbaP_asymptoticTheta P z)
      continuous_toFun := (contDiff_fst.prodMk hcbaP2).continuous
      continuous_invFun := continuous_fst.prodMk (contDiff_asymptoticTheta P).continuous }
  refine contDiff_snd.comp (e.contDiff_symm_of_isInvertible_fderiv
    (contDiff_fst.prodMk hcbaP2) fun z ↦ ?_)
  have hdiff : DifferentiableAt ℝ (fun p : V N × V N ↦ cbaP P p.1 p.2) z :=
    (hcbaP2.differentiable (by norm_num)) z
  refine ⟨fderivProdLeftEquiv (fderiv ℝ (fun x' ↦ cbaP P x' z.2) z.1) (gaudinEquiv P z.1 z.2), ?_⟩
  change _ = fderiv ℝ (fun p : V N × V N ↦ (p.1, cbaP P p.1 p.2)) z
  rw [(hasFDerivAt_fst.prodMk hdiff.hasFDerivAt).fderiv]
  refine ContinuousLinearMap.ext fun ⟨v₁, v₂⟩ ↦ Prod.ext rfl ?_
  simp [fderivProdLeftEquiv,
    TauCeti.fderiv_apply_eq_fderiv_slice_left_add_fderiv_slice_right hdiff, fderiv_cbaP_right]

/-- Twice continuous differentiability of $H_\psi$ when $\psi \in C^3(\mathbb{R}^2)$. -/
theorem contDiff_two_hamiltonian_of_contDiff_three {N : ℕ} {P : BethePotential}
    (hψ : ContDiff ℝ 3 P.ψ) : ContDiff ℝ 2 (hamiltonian (N := N) P) := by
  rw [hamiltonian_def]; exact contDiff_const.mul (ContDiff.sum fun i _ ↦
    (((projCoord i).contDiff.comp (contDiff_two_asymptoticTheta_of_contDiff_three hψ)).pow 2))

private lemma poissonBracket_thetaCompDensity_Current_eq_zero_of_sep {N : ℕ} {P : BethePotential}
    (hψ : ContDiff ℝ 3 P.ψ) {α γ : ℝ → ℝ} (hα : ContDiff ℝ 2 α) (hγ : ContDiff ℝ 2 γ)
    (z : V N × V N) {f g : SchwartzMap ℝ ℝ}
    (hsep : ∀ y ∈ tsupport f, ∀ y' ∈ tsupport g, 4 * effectiveRange P.ε z.1 < |y - y'|) :
    let A : Fin N → V N × V N → ℝ := fun i w ↦ α (asymptoticTheta P w i)
    let B : Fin N → V N × V N → ℝ := fun i w ↦ γ (asymptoticTheta P w i)
    (TauCeti.stdSymplecticForm (V := V N)).poissonBracket
        (fun w ↦ particleDensity A w f) (fun w ↦ particleDensity B w g) z = 0 ∧
      (TauCeti.stdSymplecticForm (V := V N)).poissonBracket
        (fun w ↦ particleDensity A w f) (fun w ↦ particleCurrent (hamiltonian P) B w g) z = 0 ∧
      (TauCeti.stdSymplecticForm (V := V N)).poissonBracket
        (fun w ↦ particleCurrent (hamiltonian P) A w f)
        (fun w ↦ particleCurrent (hamiltonian P) B w g) z = 0 := by
  classical
  dsimp only
  have hθ2 := contDiff_two_asymptoticTheta_of_contDiff_three (N := N) hψ
  let U : Set (V N) := ⋂ I ∈ clusterPartition P.ε z.1, ⋂ J ∈ (clusterPartition P.ε z.1).erase I,
    ⋂ i ∈ I, ⋂ j ∈ J, {x : V N | P.ε < |x i - x j|}
  have hU_open : IsOpen U := isOpen_biInter_finset fun I _ ↦ isOpen_biInter_finset fun J _ ↦
    isOpen_biInter_finset fun i _ ↦ isOpen_biInter_finset fun j _ ↦
      isOpen_lt continuous_const (((projCoord i).continuous.sub (projCoord j).continuous).abs)
  have hzU : z.1 ∈ U := by
    simp only [U, mem_iInter, mem_ofPred_eq]; intro I hI J hJ i hi j hj
    exact lt_abs_sub_of_mem_clusterPartition_ne hI (Finset.mem_of_mem_erase hJ)
      (Finset.ne_of_mem_erase hJ).symm hi hj
  have hθ_on_U : ∀ {w : V N × V N}, w.1 ∈ U → ∀ I ∈ clusterPartition P.ε z.1, ∀ r : Fin I.card,
      asymptoticTheta P w (I.orderEmbOfFin rfl r) = asymptoticTheta P (subPhase I w) r :=
    fun hw I hI r ↦ (asymptoticTheta_subPhase_of_bipartition P (J := Iᶜ) disjoint_compl_right
      (Finset.union_compl I) fun i hi j hj ↦ by
        obtain ⟨J, hJ, hjJ⟩ := Finset.mem_biUnion.1
          ((biUnion_clusterPartition P.ε z.1).symm ▸ Finset.mem_univ j)
        simp only [U, mem_iInter, mem_ofPred_eq] at hw
        exact (hw I hI J (Finset.mem_erase.2 ⟨fun heq ↦ (Finset.mem_compl.1 hj) (heq ▸ hjJ), hJ⟩)
          i hi j hjJ).le).1 r
  let Wloc (φ : ℝ → ℝ) (I : Finset (Fin N)) (i : Fin N) (u : V I.card × V I.card) : ℝ :=
    if hi : i ∈ I then φ (asymptoticTheta P u ((I.orderIsoOfFin rfl).symm ⟨i, hi⟩)) else 0
  have hWloc : ∀ (φ : ℝ → ℝ) (w : V N × V N), w.1 ∈ U → ∀ I ∈ clusterPartition P.ε z.1, ∀ i ∈ I,
      φ (asymptoticTheta P w i) = Wloc φ I i (subPhase I w) := fun φ w hw I hI i hi ↦ by
    rw [show Wloc φ I i (subPhase I w) =
      φ (asymptoticTheta P (subPhase I w) ((I.orderIsoOfFin rfl).symm ⟨i, hi⟩)) from
        dite_eq_left hi]
    exact congrArg φ <|
      (congrArg (fun k ↦ asymptoticTheta P w k) (orderEmbOfFin_orderIsoOfFin_symm I hi).symm).trans
        (hθ_on_U hw I hI _)
  have hcons : ∀ {φ : ℝ → ℝ}, ContDiff ℝ 2 φ → ∀ (w : V N × V N) (I : Finset (Fin N)),
      ∑ i ∈ I, (TauCeti.stdSymplecticForm (V := V N)).poissonBracket
        (fun u ↦ φ (asymptoticTheta P u i)) (hamiltonian P) w = 0 := fun hφ w I ↦
    Finset.sum_eq_zero fun i _ ↦ by
      have hθi : DifferentiableAt ℝ (fun u ↦ asymptoticTheta P u i) w :=
        (((projCoord i).contDiff.comp (contDiff_asymptoticTheta P)).differentiable one_ne_zero) w
      rw [poissonBracket_comp_left _ ((hφ.differentiable (by norm_num)) _) hθi,
        poissonBracket_asymptoticTheta_hamiltonian, mul_zero]
  refine poissonBracket_particleDensity_Current_eq_zero_of_sep P.ε_pos
    (contDiff_two_hamiltonian_of_contDiff_three (N := N) hψ)
    (fun i ↦ hα.comp ((projCoord i).contDiff.comp hθ2))
    (fun i ↦ hγ.comp ((projCoord i).contDiff.comp hθ2)) (hU_open.mem_nhds hzU)
    (Hloc := fun _ u ↦ hamiltonian P u) (Aloc := Wloc α) (Bloc := Wloc γ)
    (fun w hw ↦ ?_) (hWloc α) (hWloc γ) (fun w _ I _ ↦ hcons hα w I)
    (fun w _ I _ ↦ hcons hγ w I) hsep
  rw [hamiltonian_apply, ← biUnion_clusterPartition P.ε z.1,
    Finset.sum_biUnion (pairwise_disjoint_clusterPartition P.ε z.1), Finset.mul_sum]
  refine Finset.sum_congr rfl fun I hI ↦ ?_
  rw [hamiltonian_apply]; congr 1; dsimp only [id_eq]
  rw [← sum_orderEmbOfFin I fun i ↦ (asymptoticTheta P w i) ^ 2]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [hθ_on_U hw I hI r]

/-- Current and density locality instantiated on the semiclassical Bethe Hamiltonian $H_\psi$
when $\psi \in C^3(\mathbb{R}^2)$ for Schwartz test-function supports separated by strictly more
than $4\ell_\varepsilon(\mathbf{x})$. -/
theorem poissonBracket_betheDensity_Current_eq_zero_of_sep {N : ℕ} {P : BethePotential}
    (hψ : ContDiff ℝ 3 P.ψ) (a b : ℕ) (z : V N × V N) {f g : SchwartzMap ℝ ℝ}
    (hsep : ∀ y ∈ tsupport f, ∀ y' ∈ tsupport g, 4 * effectiveRange P.ε z.1 < |y - y'|) :
    let A : Fin N → V N × V N → ℝ := fun i w ↦ (asymptoticTheta P w i) ^ a
    let B : Fin N → V N × V N → ℝ := fun i w ↦ (asymptoticTheta P w i) ^ b
    (TauCeti.stdSymplecticForm (V := V N)).poissonBracket
        (fun w ↦ particleDensity A w f) (fun w ↦ particleDensity B w g) z = 0 ∧
      (TauCeti.stdSymplecticForm (V := V N)).poissonBracket
        (fun w ↦ particleDensity A w f) (fun w ↦ particleCurrent (hamiltonian P) B w g) z = 0 ∧
      (TauCeti.stdSymplecticForm (V := V N)).poissonBracket
        (fun w ↦ particleCurrent (hamiltonian P) A w f)
        (fun w ↦ particleCurrent (hamiltonian P) B w g) z = 0 :=
  poissonBracket_thetaCompDensity_Current_eq_zero_of_sep hψ
    (contDiff_id.pow a) (contDiff_id.pow b) z hsep

/-- Continuum current and density locality instantiated on the semiclassical Bethe Hamiltonian
$H_\psi$ when $\psi \in C^3(\mathbb{R}^2)$ and $\alpha, \gamma \in C^2(\mathbb{R})$ for Schwartz
test-function supports separated by strictly more than $4\ell_\varepsilon(\mathbf{x})$. -/
theorem poissonBracket_continuumDensity_Current_eq_zero_of_sep {N : ℕ} {P : BethePotential}
    (hψ : ContDiff ℝ 3 P.ψ) {α γ : ℝ → ℝ} (hα : ContDiff ℝ 2 α) (hγ : ContDiff ℝ 2 γ)
    (z : V N × V N) {f g : SchwartzMap ℝ ℝ}
    (hsep : ∀ y ∈ tsupport f, ∀ y' ∈ tsupport g, 4 * effectiveRange P.ε z.1 < |y - y'|) :
    (TauCeti.stdSymplecticForm (V := V N)).poissonBracket
        (fun w ↦ continuumDensity (asymptoticTheta P) w (fun q ↦ f q.1 * α q.2))
        (fun w ↦ continuumDensity (asymptoticTheta P) w (fun q ↦ g q.1 * γ q.2)) z = 0 ∧
      (TauCeti.stdSymplecticForm (V := V N)).poissonBracket
        (fun w ↦ continuumDensity (asymptoticTheta P) w (fun q ↦ f q.1 * α q.2))
        (fun w ↦ continuumCurrent (hamiltonian P) (asymptoticTheta P) w
          (fun q ↦ g q.1 * γ q.2)) z = 0 ∧
      (TauCeti.stdSymplecticForm (V := V N)).poissonBracket
        (fun w ↦ continuumCurrent (hamiltonian P) (asymptoticTheta P) w
          (fun q ↦ f q.1 * α q.2))
        (fun w ↦ continuumCurrent (hamiltonian P) (asymptoticTheta P) w
          (fun q ↦ g q.1 * γ q.2)) z = 0 := by
  have hq_eq : ∀ (φ : ℝ → ℝ) (h : SchwartzMap ℝ ℝ),
      (fun w : V N × V N ↦ continuumDensity (asymptoticTheta P) w (fun q ↦ h q.1 * φ q.2)) =
        fun w ↦ particleDensity (fun i u ↦ φ (asymptoticTheta P u i)) w h :=
    fun φ h ↦ funext fun w ↦ by
      simp only [continuumDensity_apply, particleDensity_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hj_eq : ∀ {φ : ℝ → ℝ}, ContDiff ℝ 2 φ → ∀ h : SchwartzMap ℝ ℝ,
      (fun w : V N × V N ↦ continuumCurrent (hamiltonian P) (asymptoticTheta P) w
        (fun q ↦ h q.1 * φ q.2)) =
        fun w ↦ particleCurrent (hamiltonian P) (fun i u ↦ φ (asymptoticTheta P u i)) w h :=
    fun hφ h ↦ funext fun w ↦ by
      rw [continuumCurrent_apply, particleCurrent_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hθi : DifferentiableAt ℝ (fun u ↦ asymptoticTheta P u i) w :=
        (((projCoord i).contDiff.comp (contDiff_asymptoticTheta P)).differentiable
          one_ne_zero) w
      rw [poissonBracket_comp_left _ ((hφ.differentiable (by norm_num)) _) hθi,
        poissonBracket_asymptoticTheta_hamiltonian, mul_zero, zero_mul, sub_zero]; ring
  rw [hq_eq α f, hq_eq γ g, hj_eq hα f, hj_eq hγ g]
  exact poissonBracket_thetaCompDensity_Current_eq_zero_of_sep hψ hα hγ z hsep

end Papers.arxiv_2312_14855

