/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Béhani, "Linear dynamics of an
   operator associated to the Collatz map", arXiv:2303.03203, https://arxiv.org/abs/2303.03203v1,
   DOI: https://doi.org/10.1090/proc/16627. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.LinearDynamics.FrequentHypercyclicity
public import PaperLib.Dynamics.LinearDynamics.GaussianErgodicity.Selection
public import Papers.arxiv_2303_03203.SpectralDensity

import PaperLib.Dynamics.LinearDynamics.Chaos.Hypercyclicity
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Hypercyclicity, Godefroy--Shapiro Property, Perfectly Spanning Eigenvectors, and Devaney Chaos

Establishes the hypercyclicity of the Collatz operator $\mathcal{T}$ on $\mathcal{X}_\omega$ and
on the classical Bergman quotient space $\mathcal{X}$, proves the Godefroy--Shapiro spectral
density criterion for $\mathcal{T}$, proves the density of unimodular Neklyudov eigenvectors over
any dense subset of `Circle` (Claim ) together with the perfectly spanning
unimodular eigenvector property, and deduces Devaney chaos of $\mathcal{T}$.

## Main declarations

All declarations lie in `namespace Papers.arxiv_2303_03203`:

* `theorem_hypercyclicity`, `theorem_hypercyclicity_bergman`: hypercyclicity of `collatzOp` and
  `bergmanCollatzOp`.
* `theorem_godefroyShapiro_collatzOp`, `theorem_godefroyShapiro_bergman`: Godefroy--Shapiro
  eigenvector density and hypercyclicity for `collatzOp` and `bergmanCollatzOp`.
* `neklyudovMem_of_summable_inv`, `claim_dense_span_neklyudovVec_circle`: membership of unimodular
  Neklyudov eigenvectors and density of their span over any dense subset `D ⊆ Circle`.
* `hasPerfectlySpanningUnimodularEigenvectors_collatzOp`,
  `summable_inv_bergmanWeight_mul_two_pow`, `hasPerfectlySpanningUnimodularEigenvectors_bergman`:
  perfectly spanning unimodular eigenvectors for `collatzOp` and `bergmanCollatzOp`.
* `dense_rootsOfUnity_circle`, `tendsto_atTop_of_summable_inv`, `theorem_chaos`,
  `theorem_chaos_bergman`: density of rational-angle roots of unity on `Circle` and Devaney chaos
  of `collatzOp` and `bergmanCollatzOp`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2303.03203`):
* Introduction Theorem  (lines 252--268) and Section 3 Theorem
   (lines 1654--1723): `theorem_hypercyclicity`,
  `theorem_hypercyclicity_bergman`.
* Section 3 unnamed Godefroy--Shapiro theorem (lines 1751--1776):
  `theorem_godefroyShapiro_collatzOp`, `theorem_godefroyShapiro_bergman`.
* Section 3 Claim  (lines 1919--2067) and perfectly spanning unimodular
  eigenvectors step (lines 1903--1918, 2068--2069): `neklyudovMem_of_summable_inv`,
  `claim_dense_span_neklyudovVec_circle`, `hasPerfectlySpanningUnimodularEigenvectors_collatzOp`,
  `hasPerfectlySpanningUnimodularEigenvectors_bergman`.
* Section 3 Theorem  (lines 2106--2143): `dense_rootsOfUnity_circle`,
  `theorem_chaos`, `theorem_chaos_bergman`.

## Formalization notes

In the proof of Theorem  (lines 2131--2142), the source writes `Per(\mathcal{T}) =
\mathrm{span}[h_m(\mu, \cdot); m \ge 0, \mu \in \{e^{\alpha i \pi}; \alpha \in \mathbb{Q}\}]`
rather than the inclusion `\supseteq`; this periodic-span discrepancy is documented in
`Papers/arxiv_2303_03203/README.md` (`## Formalization Notes`) and witnessed by
`exists_fixedPt_bergmanCollatzOp_notMem_span_neklyudovVec` in `GaussianErgodicity.lean`.
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped ENNReal Real ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2303_03203

/-! ### Section 1: Hypercyclicity and the Godefroy--Shapiro Criterion -/

section HypercyclicityAndGodefroyShapiro

private lemma clm_pow_apply_of_eigen {X : Type*} [AddCommMonoid X] [Module ℂ X]
    [TopologicalSpace X] {T : X →L[ℂ] X} {μ : ℂ} {x : X}
    (hx : T x = μ • x) (n : ℕ) : (T ^ n) x = μ ^ n • x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih, map_smul,
      hx, smul_smul, pow_succ]

/-- If $\omega$ is bounded below by a positive constant and
$\omega(k \cdot 2^n) \to +\infty$ as $n \to +\infty$ for every $k \ge 3$, then
`collatzOp ω hω hbdd` is hypercyclic on `WeightedBergmanQuotient ω hω`. -/
theorem theorem_hypercyclicity {ω : ℕ → ℝ} (hω : ∀ n, 0 < ω n)
    (hbdd : IsCollatzBoundedWeight ω) (hlow : ∃ c > 0, ∀ n, c ≤ ω n)
    (hinf : ∀ k ≥ 3, Tendsto (fun n : ℕ ↦ ω (k * 2 ^ n)) atTop atTop) :
    Dynamics.IsHypercyclic (collatzOp ω hω hbdd) := by
  classical
  let T := collatzOp ω hω hbdd
  let X₀ : Set (WeightedBergmanQuotient ω hω) := (Submodule.span ℂ
    {v : WeightedBergmanQuotient ω hω |
      ∃ (m : ℕ) (μ : ℂ) (hμ : ‖μ‖ < 1),
        v = neklyudovVec ω hω m μ (neklyudovMem_of_bddBelow hω hlow m hμ)} :
    Set (WeightedBergmanQuotient ω hω))
  have hX₀ : Dense X₀ := theorem_densityeigenvectors hω hlow
  have hT0 : ∀ x ∈ X₀, Tendsto (fun n : ℕ ↦ (T ^ n) x) atTop (𝓝 0) := fun x hx ↦ by
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨m, μ, hμ, rfl⟩ := hy
      have heig : T (neklyudovVec ω hω m μ (neklyudovMem_of_bddBelow hω hlow m hμ)) =
          μ • neklyudovVec ω hω m μ (neklyudovMem_of_bddBelow hω hlow m hμ) :=
        collatzOp_neklyudovVec hω hbdd m μ _
      simpa only [zero_smul] using
        ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hμ).smul
          (tendsto_const_nhds (x := neklyudovVec ω hω m μ _))).congr
          fun n ↦ (clm_pow_apply_of_eigen heig n).symm
    | zero => exact tendsto_const_nhds.congr fun n ↦ (map_zero (T ^ n)).symm
    | add y z _ _ hy hz =>
      simpa only [add_zero] using (hy.add hz).congr fun n ↦ (map_add (T ^ n) y z).symm
    | smul c y _ hy =>
      simpa only [smul_zero] using
        ((tendsto_const_nhds (x := c)).smul hy).congr fun n ↦ (map_smul (T ^ n) c y).symm
  let Y₀ : Set (WeightedBergmanQuotient ω hω) :=
    (Submodule.span ℂ (Set.range fun k : {k : ℕ // 3 ≤ k} ↦ quotMonomial ω hω k.1) :
      Set (WeightedBergmanQuotient ω hω))
  have hY₀ : Dense Y₀ := dense_span_quotMonomial ω hω
  have hex : ∀ y ∈ Y₀,
      ∃ u : ℕ → WeightedBergmanQuotient ω hω,
        Tendsto u atTop (𝓝 0) ∧ ∀ n : ℕ, (T ^ n) (u n) = y := fun y hy ↦ by
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨⟨k, hk⟩, rfl⟩ := hz
      refine ⟨fun n : ℕ ↦ quotMonomial ω hω (k * 2 ^ n), ?_, fun n ↦ ?_⟩
      · have hk3 : ∀ n : ℕ, 3 ≤ k * 2 ^ n := fun n ↦ by
          have hpow : 1 ≤ 2 ^ n := Nat.one_le_two_pow
          nlinarith
        have hsq : Tendsto (fun n : ℕ ↦ ‖quotMonomial ω hω (k * 2 ^ n)‖ ^ 2) atTop (𝓝 0) := by
          refine (tendsto_inv_atTop_zero.comp (hinf k hk)).congr fun n ↦ ?_
          exact (norm_quotMonomial_sq ω hω (hk3 n)).symm
        have hnorm : Tendsto (fun n : ℕ ↦ ‖quotMonomial ω hω (k * 2 ^ n)‖) atTop (𝓝 0) := by
          simpa only [Real.sqrt_zero] using ((Real.continuous_sqrt.tendsto 0).comp hsq).congr
            fun n ↦ Real.sqrt_sq (norm_nonneg _)
        exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
      · have hk3 : 3 ≤ k * 2 ^ n := by have hpow : 1 ≤ 2 ^ n := Nat.one_le_two_pow; nlinarith
        rw [show T = collatzOp ω hω hbdd from rfl,
          collatzOp_pow_quotMonomial hω hbdd n hk3, collatz_iterate_mul_two_pow, ite_eq_left hk]
    | zero => exact ⟨fun _ ↦ 0, tendsto_const_nhds, fun n ↦ map_zero (T ^ n)⟩
    | add y₁ y₂ _ _ hy₁ hy₂ =>
      obtain ⟨u₁, hu₁, hT₁⟩ := hy₁
      obtain ⟨u₂, hu₂, hT₂⟩ := hy₂
      exact ⟨fun n ↦ u₁ n + u₂ n, by simpa only [add_zero] using hu₁.add hu₂,
        fun n ↦ by rw [map_add, hT₁ n, hT₂ n]⟩
    | smul c z _ hz =>
      obtain ⟨u, hu, hT⟩ := hz
      exact ⟨fun n ↦ c • u n, by simpa only [smul_zero] using (tendsto_const_nhds (x := c)).smul hu,
        fun n ↦ by rw [map_smul, hT n]⟩
  let S : ℕ → WeightedBergmanQuotient ω hω → WeightedBergmanQuotient ω hω :=
    fun n y ↦ if hy : y ∈ Y₀ then Classical.choose (hex y hy) n else 0
  exact Dynamics.isHypercyclic_of_dense_tendsto_zero (n := id) (S := S) hX₀ hY₀ hT0
    (fun y hy ↦ (Classical.choose_spec (hex y hy)).1.congr fun n ↦ by
      dsimp only [S]; rw [dite_eq_left hy])
    (fun y hy ↦ tendsto_const_nhds.congr fun n ↦ by
      dsimp only [S]; rw [dite_eq_left hy]; exact ((Classical.choose_spec (hex y hy)).2 n).symm)

/-- The Collatz operator `bergmanCollatzOp` is hypercyclic on the classical Bergman quotient
space. -/
theorem theorem_hypercyclicity_bergman : Dynamics.IsHypercyclic bergmanCollatzOp := by
  rw [bergmanCollatzOp_def]
  refine theorem_hypercyclicity bergmanWeight_pos isCollatzBoundedWeight_bergmanWeight
    ⟨1 / Real.pi, by positivity, bergmanWeight_ge⟩ fun k hk ↦ ?_
  have hlin : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / Real.pi) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_div_const Real.pi_pos
  refine tendsto_atTop_mono (fun n : ℕ ↦ ?_) hlin
  rw [bergmanWeight_def]
  refine div_le_div_of_nonneg_right ?_ Real.pi_pos.le
  have hn_le : n ≤ k * 2 ^ n :=
    Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_left _ (by omega))
  exact_mod_cast Nat.add_le_add_right hn_le 1

/-- If $\omega$ is bounded below by a positive constant and there exists $\rho > 1$ such that
$n \mapsto \rho^n / \omega(k \cdot 2^n)$ is bounded above for every $k \ge 3$, then
`collatzOp ω hω hbdd` satisfies the Godefroy--Shapiro Criterion and is hypercyclic. -/
theorem theorem_godefroyShapiro_collatzOp {ω : ℕ → ℝ} (hω : ∀ n, 0 < ω n)
    (hbdd : IsCollatzBoundedWeight ω) (hlow : ∃ c > 0, ∀ n, c ≤ ω n)
    (hρ : ∃ ρ > 1, ∀ k ≥ 3, BddAbove (Set.range fun n : ℕ ↦ ρ ^ n / ω (k * 2 ^ n))) :
    Dense (Submodule.span ℂ
      {x : WeightedBergmanQuotient ω hω |
        ∃ μ : ℂ, ‖μ‖ < 1 ∧ collatzOp ω hω hbdd x = μ • x} :
      Set (WeightedBergmanQuotient ω hω)) ∧
    Dense (Submodule.span ℂ
      {x : WeightedBergmanQuotient ω hω |
        ∃ μ : ℂ, 1 < ‖μ‖ ∧ collatzOp ω hω hbdd x = μ • x} :
      Set (WeightedBergmanQuotient ω hω)) ∧
    Dynamics.IsHypercyclic (collatzOp ω hω hbdd) := by
  have hlt : Dense (Submodule.span ℂ
      {x : WeightedBergmanQuotient ω hω |
        ∃ μ : ℂ, ‖μ‖ < 1 ∧ collatzOp ω hω hbdd x = μ • x} :
      Set (WeightedBergmanQuotient ω hω)) := by
    refine (theorem_densityeigenvectors hω hlow).mono (Submodule.span_mono ?_)
    rintro _ ⟨m, μ, hμ, rfl⟩
    exact ⟨μ, hμ, collatzOp_neklyudovVec hω hbdd m μ _⟩
  rcases hρ with ⟨ρ, hρ_gt, hρ_bdd⟩
  have hgt : Dense (Submodule.span ℂ
      {x : WeightedBergmanQuotient ω hω |
        ∃ μ : ℂ, 1 < ‖μ‖ ∧ collatzOp ω hω hbdd x = μ • x} :
      Set (WeightedBergmanQuotient ω hω)) := by
    refine (dense_span_neklyudovVec_annulus hω hlow hρ_gt hρ_bdd).mono (Submodule.span_mono ?_)
    rintro _ ⟨m, μ, hμ1, hμ2, rfl⟩
    exact ⟨μ, hμ1, collatzOp_neklyudovVec hω hbdd m μ _⟩
  exact ⟨hlt, hgt, Dynamics.isHypercyclic_of_dense_span_eigenspaces hlt hgt⟩

/-- The eigenvectors of `bergmanCollatzOp` with eigenvalues of modulus `< 1` and `> 1` each span
a dense subspace of the classical Bergman quotient space, so `bergmanCollatzOp` is hypercyclic. -/
theorem theorem_godefroyShapiro_bergman :
    Dense (Submodule.span ℂ
      {x : WeightedBergmanQuotient bergmanWeight bergmanWeight_pos |
        ∃ μ : ℂ, ‖μ‖ < 1 ∧ bergmanCollatzOp x = μ • x} :
      Set (WeightedBergmanQuotient bergmanWeight bergmanWeight_pos)) ∧
    Dense (Submodule.span ℂ
      {x : WeightedBergmanQuotient bergmanWeight bergmanWeight_pos |
        ∃ μ : ℂ, 1 < ‖μ‖ ∧ bergmanCollatzOp x = μ • x} :
      Set (WeightedBergmanQuotient bergmanWeight bergmanWeight_pos)) ∧
    Dynamics.IsHypercyclic bergmanCollatzOp := by
  rw [bergmanCollatzOp_def]
  refine theorem_godefroyShapiro_collatzOp bergmanWeight_pos isCollatzBoundedWeight_bergmanWeight
    ⟨1 / Real.pi, by positivity, bergmanWeight_ge⟩ ⟨2, by norm_num, fun k hk ↦ ⟨Real.pi / k, ?_⟩⟩
  rintro _ ⟨n, rfl⟩
  dsimp only
  rw [bergmanWeight_def, div_div_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  nlinarith [Real.pi_pos]

end HypercyclicityAndGodefroyShapiro

/-! ### Section 2: Unimodular Eigenvectors and Perfectly Spanning Property -/

section UnimodularAndPerfectlySpanning

/-- If $\sum_{n=0}^\infty \omega(k \cdot 2^n)^{-1} < \infty$ for every $k \ge 3$, then the
Neklyudov series for $h_m(\mu, \cdot)$ converge for every $m \in \mathbb{N}$ and $\|\mu\| \le 1$. -/
theorem neklyudovMem_of_summable_inv {ω : ℕ → ℝ} (hω : ∀ n, 0 < ω n)
    (hsum : ∀ k ≥ 3, Summable fun n : ℕ ↦ (ω (k * 2 ^ n))⁻¹)
    (m : ℕ) {μ : ℂ} (hμ : ‖μ‖ ≤ 1) :
    Summable (fun n ↦ ‖μ‖ ^ (2 * n) / ω ((2 * m + 1) * 2 ^ n)) ∧
      Summable (fun n ↦ ‖μ‖ ^ (2 * n) / ω ((6 * m + 4) * 2 ^ n)) := by
  have haux : ∀ k ≥ 3, Summable fun n : ℕ ↦ ‖μ‖ ^ (2 * n) / ω (k * 2 ^ n) := fun k hk ↦
    (hsum k hk).of_nonneg_of_le
      (fun n ↦ div_nonneg (pow_nonneg (norm_nonneg _) _) (hω _).le) fun n ↦ by
        rw [div_eq_mul_inv]
        exact mul_le_of_le_one_left (inv_nonneg.mpr (hω _).le)
          (pow_le_one₀ (norm_nonneg _) hμ)
  by_cases hm0 : m = 0
  · subst hm0
    refine ⟨(summable_nat_add_iff 2).mp ?_, by simpa using haux 4 (by norm_num)⟩
    refine (hsum 4 (by norm_num)).of_nonneg_of_le
      (fun n ↦ div_nonneg (pow_nonneg (norm_nonneg _) _) (hω _).le) fun n ↦ ?_
    rw [show (2 * 0 + 1) * 2 ^ (n + 2) = 4 * 2 ^ n by ring, div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr (hω _).le) (pow_le_one₀ (norm_nonneg _) hμ)
  · exact ⟨haux (2 * m + 1) (by omega), haux (6 * m + 4) (by omega)⟩

private lemma summable_norm_quotCoeff_div_mul_two_pow {ω : ℕ → ℝ} (hω : ∀ n, 0 < ω n)
    (f : WeightedBergmanQuotient ω hω) {k : ℕ} (hk : 1 ≤ k)
    (hsum : Summable fun n : ℕ ↦ (ω (k * 2 ^ n))⁻¹) :
    Summable fun n : ℕ ↦ ‖quotCoeff ω hω f (k * 2 ^ n) / (ω (k * 2 ^ n) : ℂ)‖ := by
  have hf : Summable fun n : ℕ ↦ ‖quotCoeff ω hω f (k * 2 ^ n)‖ ^ 2 / ω (k * 2 ^ n) :=
    (quot_summable_norm_sq_div ω hω f).comp_injective (strictMono_mul_two_pow hk).injective
  refine ((hf.add hsum).div_const 2).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [norm_div, Complex.norm_of_nonneg (hω _).le]
  have hωpos : 0 < ω (k * 2 ^ n) := hω _
  set A := ‖quotCoeff ω hω f (k * 2 ^ n)‖ / Real.sqrt (ω (k * 2 ^ n))
  set B := (Real.sqrt (ω (k * 2 ^ n)))⁻¹
  have hA2 : A ^ 2 = ‖quotCoeff ω hω f (k * 2 ^ n)‖ ^ 2 / ω (k * 2 ^ n) := by
    rw [div_pow, Real.sq_sqrt hωpos.le]
  have hB2 : B ^ 2 = (ω (k * 2 ^ n))⁻¹ := by
    rw [inv_pow, Real.sq_sqrt hωpos.le]
  have hAB : A * B = ‖quotCoeff ω hω f (k * 2 ^ n)‖ / ω (k * 2 ^ n) := by
    dsimp only [A, B]
    rw [div_eq_mul_inv, mul_assoc, ← mul_inv, Real.mul_self_sqrt hωpos.le, ← div_eq_mul_inv]
  nlinarith [sq_nonneg (A - B)]

private lemma coeff_eq_zero_of_tsum_circle_dense {a : ℕ → ℂ}
    (ha : Summable fun n : ℕ ↦ ‖a n‖) {D : Set Circle} (hD : Dense D)
    (hvan : ∀ μ ∈ D, ∑' n : ℕ, a n * (star (μ : ℂ)) ^ n = 0) :
    ∀ n : ℕ, a n = 0 := by
  let φ : ℂ → ℂ := fun z ↦ ∑' n : ℕ, a n * z ^ n
  have hbound : ∀ n : ℕ, ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖a n * z ^ n‖ ≤ ‖a n‖ :=
    fun n z hz ↦ by
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_right (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp hz))
  have hcont : ContinuousOn φ (Metric.closedBall (0 : ℂ) 1) :=
    continuousOn_tsum (fun n ↦ (continuous_const.mul (continuous_pow n)).continuousOn) ha hbound
  have hdiff : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1) :=
    Complex.differentiableOn_tsum_of_summable_norm ha
      (fun n ↦ ((differentiable_const (a n)).mul (differentiable_pow n)).differentiableOn)
      isOpen_ball fun n z hz ↦ hbound n z (ball_subset_closedBall hz)
  have hdiffCl : DiffContOnCl ℂ φ (Metric.ball (0 : ℂ) 1) :=
    ⟨hdiff, hcont.mono (closure_ball (0 : ℂ) one_ne_zero).subset⟩
  let g : Circle → ℂ := fun μ ↦ star (μ : ℂ)
  let E : Set ℂ := g '' D
  have hE_sub : E ⊆ Metric.closedBall (0 : ℂ) 1 := by
    rintro _ ⟨μ, _, rfl⟩
    rw [mem_closedBall_zero_iff, norm_star, μ.norm_coe]
  have hE_van : ∀ w ∈ E, φ w = 0 := by
    rintro _ ⟨μ, hμ, rfl⟩
    exact hvan μ hμ
  have hfront : ∀ z ∈ frontier (Metric.ball (0 : ℂ) 1), ‖φ z‖ ≤ 0 := fun z hz ↦ by
    have hz_sph : z ∈ Metric.sphere (0 : ℂ) 1 := frontier_ball_subset_sphere hz
    let u : Circle := ⟨z, hz_sph⟩
    have hu_inv : u⁻¹ ∈ closure D := hD u⁻¹
    have hgu : g u⁻¹ = z := by
      simp only [g, Circle.coe_inv_eq_conj, ← Complex.star_def, star_star]; rfl
    have hg_cont : Continuous g := continuous_star.comp continuous_subtype_val
    have hz_cl : z ∈ closure E :=
      hgu ▸ image_closure_subset_closure_image hg_cont ⟨u⁻¹, hu_inv, rfl⟩
    have hne : (𝓝[E] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz_cl
    have ht1 : Tendsto φ (𝓝[E] z) (𝓝 (φ z)) :=
      (hcont z (sphere_subset_closedBall hz_sph)).mono_left (nhdsWithin_mono z hE_sub)
    have ht2 : Tendsto φ (𝓝[E] z) (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun w hw ↦ (hE_van w hw).symm)
    rw [tendsto_nhds_unique ht1 ht2, norm_zero]
  have hball : ∀ z ∈ Metric.ball (0 : ℂ) 1, φ z = 0 := fun z hz ↦ by
    have hle := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdiffCl hfront
      (subset_closure hz)
    exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ a
  have hrad : (1 : ℝ≥0∞) ≤ p.radius :=
    p.le_radius_of_summable (r := 1) (by simpa [p] using ha)
  have hfps : HasFPowerSeriesOnBall φ p 0 1 := by
    refine ((p.hasFPowerSeriesOnBall (lt_of_lt_of_le zero_lt_one hrad)).mono zero_lt_one hrad
      ).congr fun z _ ↦ ?_
    change p.sum z = φ z
    exact tsum_congr fun n ↦ by simp [p, mul_comm]
  have hzero_at : HasFPowerSeriesAt φ (0 : FormalMultilinearSeries ℂ ℂ ℂ) 0 :=
    (by simpa using hasFPowerSeriesAt_const (𝕜 := ℂ) (c := (0 : ℂ)) (e := (0 : ℂ)) :
      HasFPowerSeriesAt (fun _ : ℂ ↦ (0 : ℂ)) 0 0).congr
      (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
        fun z hz ↦ (hball z hz).symm)
  have hp0 : p = 0 := hfps.hasFPowerSeriesAt.eq_formalMultilinearSeries hzero_at
  intro n
  simpa [p] using congrArg (fun q : FormalMultilinearSeries ℂ ℂ ℂ ↦ q n (fun _ ↦ 1)) hp0

/-- If $\omega$ is bounded below by a positive constant and
$\sum_{n=0}^\infty \omega(k \cdot 2^n)^{-1} < \infty$ for every $k \ge 3$, then for every dense
subset $D \subseteq \mathrm{Circle}$, the linear span of the unimodular Neklyudov eigenvectors
$\{h_m(\mu, \cdot) \mid m \in \mathbb{N},\ \mu \in D\}$ is dense in
`WeightedBergmanQuotient ω hω`. -/
theorem claim_dense_span_neklyudovVec_circle {ω : ℕ → ℝ} (hω : ∀ n, 0 < ω n)
    (hlow : ∃ c > 0, ∀ n, c ≤ ω n)
    (hsum : ∀ k ≥ 3, Summable fun n : ℕ ↦ (ω (k * 2 ^ n))⁻¹)
    {D : Set Circle} (hD : Dense D) :
    Dense (Submodule.span ℂ
      {v : WeightedBergmanQuotient ω hω |
        ∃ (m : ℕ) (μ : Circle), μ ∈ D ∧
          v = neklyudovVec ω hω m (μ : ℂ) (neklyudovMem_of_summable_inv hω hsum m (by simp))} :
      Set (WeightedBergmanQuotient ω hω)) := by
  let S : Submodule ℂ (WeightedBergmanQuotient ω hω) := Submodule.span ℂ
    {v : WeightedBergmanQuotient ω hω |
      ∃ (m : ℕ) (μ : Circle), μ ∈ D ∧
        v = neklyudovVec ω hω m (μ : ℂ) (neklyudovMem_of_summable_inv hω hsum m (by simp))}
  have htop : S.topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro f hf
    have horth : ∀ (m : ℕ) (μ : Circle), μ ∈ D →
        inner ℂ (neklyudovVec ω hω m (μ : ℂ)
          (neklyudovMem_of_summable_inv hω hsum m (by simp))) f = 0 :=
      fun m μ hμ ↦ S.inner_right_of_mem_orthogonal (Submodule.subset_span ⟨m, μ, hμ, rfl⟩) hf
    have hpow2 : ∀ n : ℕ, quotCoeff ω hω f (2 ^ (n + 2)) = 0 := by
      have ha0 := coeff_eq_zero_of_tsum_circle_dense
        ((summable_norm_quotCoeff_div_mul_two_pow hω f (k := 4) (by norm_num)
          (hsum 4 (by norm_num))).congr fun n ↦ by rw [show 4 * 2 ^ n = 2 ^ (n + 2) by ring])
        hD fun μ hμ ↦ by
          have h := horth 0 μ hμ
          rw [quot_inner_neklyudovVec, ite_eq_left rfl] at h
          exact h
      intro n
      exact (div_eq_zero_iff.mp (ha0 n)).resolve_right (by exact_mod_cast (hω _).ne')
    have hrel : ∀ m ≥ 1, ∀ n : ℕ,
        quotCoeff ω hω f ((6 * m + 4) * 2 ^ n) / (ω ((6 * m + 4) * 2 ^ n) : ℂ) =
          quotCoeff ω hω f ((2 * m + 1) * 2 ^ n) / (ω ((2 * m + 1) * 2 ^ n) : ℂ) := by
      intro m hm
      have h6 := summable_norm_quotCoeff_div_mul_two_pow hω f (k := 6 * m + 4) (by omega)
        (hsum (6 * m + 4) (by omega))
      have h2 := summable_norm_quotCoeff_div_mul_two_pow hω f (k := 2 * m + 1) (by omega)
        (hsum (2 * m + 1) (by omega))
      have ham := coeff_eq_zero_of_tsum_circle_dense
        ((h6.add h2).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ norm_sub_le _ _)
        hD fun μ hμ ↦ by
          have h := horth m μ hμ
          rw [quot_inner_neklyudovVec, ite_eq_right (by omega)] at h
          exact h
      intro n
      exact sub_eq_zero.mp (ham n)
    exact quot_ext_coeff ω hω fun k hk ↦ by
      rw [quotCoeff_zero]
      exact claim_coeff_eq_zero hω hlow f hrel hpow2 k hk
  rw [dense_iff_closure_eq]
  exact congrArg (fun M : Submodule ℂ (WeightedBergmanQuotient ω hω) ↦
    (M : Set (WeightedBergmanQuotient ω hω))) htop

/-- If $\omega$ is bounded below by a positive constant and
$\sum_{n=0}^\infty \omega(k \cdot 2^n)^{-1} < \infty$ for every $k \ge 3$, then
`collatzOp ω hω hbdd` has a perfectly spanning set of unimodular eigenvectors. -/
theorem hasPerfectlySpanningUnimodularEigenvectors_collatzOp {ω : ℕ → ℝ} (hω : ∀ n, 0 < ω n)
    (hbdd : IsCollatzBoundedWeight ω) (hlow : ∃ c > 0, ∀ n, c ≤ ω n)
    (hsum : ∀ k ≥ 3, Summable fun n : ℕ ↦ (ω (k * 2 ^ n))⁻¹) :
    Dynamics.HasPerfectlySpanningUnimodularEigenvectors (collatzOp ω hω hbdd) := by
  refine Dynamics.hasPerfectlySpanningUnimodularEigenvectors_of_forall_dense fun D hD ↦ ?_
  refine (claim_dense_span_neklyudovVec_circle hω hlow hsum hD).mono (Submodule.span_mono ?_)
  rintro _ ⟨m, μ, hμ, rfl⟩
  exact ⟨μ, hμ, collatzOp_neklyudovVec hω hbdd m (μ : ℂ) _⟩

/-- For the classical Bergman weight $\omega_0$, $\sum_{n=0}^\infty \omega_0(k \cdot 2^n)^{-1}$
converges for every $k \ge 3$. -/
theorem summable_inv_bergmanWeight_mul_two_pow :
    ∀ k ≥ 3, Summable fun n : ℕ ↦ (bergmanWeight (k * 2 ^ n))⁻¹ := fun k hk ↦ by
  refine ((summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    ).mul_left Real.pi).of_nonneg_of_le (fun n ↦ inv_nonneg.mpr (bergmanWeight_pos _).le) fun n ↦ ?_
  rw [bergmanWeight_def, inv_div]
  have hden : (2 : ℝ) ^ n ≤ ((k * 2 ^ n : ℕ) : ℝ) + 1 := by
    push_cast
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) n]
  calc Real.pi / (((k * 2 ^ n : ℕ) : ℝ) + 1)
      ≤ Real.pi / (2 : ℝ) ^ n := div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hden
    _ = Real.pi * (1 / 2 : ℝ) ^ n := by rw [one_div, inv_pow, div_eq_mul_inv]

/-- The Collatz operator `bergmanCollatzOp` has a perfectly spanning set of unimodular
eigenvectors. -/
theorem hasPerfectlySpanningUnimodularEigenvectors_bergman :
    Dynamics.HasPerfectlySpanningUnimodularEigenvectors bergmanCollatzOp := by
  rw [bergmanCollatzOp_def]
  exact hasPerfectlySpanningUnimodularEigenvectors_collatzOp
    bergmanWeight_pos isCollatzBoundedWeight_bergmanWeight
    ⟨1 / Real.pi, by positivity, bergmanWeight_ge⟩ summable_inv_bergmanWeight_mul_two_pow

end UnimodularAndPerfectlySpanning

/-! ### Section 3: Devaney Chaos of $\mathcal{T}$ -/

section DevaneyChaos

/-- The rational-angle roots of unity $\{e^{q i \pi} \mid q \in \mathbb{Q}\}$ form a dense
subset of `Circle`. -/
theorem dense_rootsOfUnity_circle :
    Dense ({μ : Circle | ∃ q : ℚ, (μ : ℂ) = Complex.exp ((q : ℂ) * Complex.I * Real.pi)} :
      Set Circle) := by
  let f : ℝ → Circle := fun t ↦ Circle.exp (Real.pi * t)
  have hf_cont : Continuous f := Circle.exp.continuous.comp (continuous_const.mul continuous_id)
  have hf_surj : Function.Surjective f := fun μ ↦ by
    refine ⟨Complex.arg (μ : ℂ) / Real.pi, Circle.ext ?_⟩
    change (Circle.exp (Real.pi * (Complex.arg (μ : ℂ) / Real.pi)) : ℂ) = (μ : ℂ)
    rw [mul_div_cancel₀ _ Real.pi_ne_zero, Circle.coe_exp]
    simpa [μ.norm_coe] using Complex.norm_mul_exp_arg_mul_I (μ : ℂ)
  refine (hf_surj.denseRange.dense_image hf_cont Rat.denseRange_cast).mono ?_
  rintro _ ⟨t, ⟨q, rfl⟩, rfl⟩
  refine ⟨q, ?_⟩
  change (Circle.exp (Real.pi * (q : ℝ)) : ℂ) = _
  rw [Circle.coe_exp]
  push_cast
  ring_nf

/-- If $\omega > 0$ and $\sum_{n=0}^\infty \omega(k \cdot 2^n)^{-1}$ converges, then
$\omega(k \cdot 2^n) \to +\infty$ as $n \to +\infty$. -/
theorem tendsto_atTop_of_summable_inv {ω : ℕ → ℝ} (hω : ∀ n, 0 < ω n) {k : ℕ}
    (hsum : Summable fun n : ℕ ↦ (ω (k * 2 ^ n))⁻¹) :
    Tendsto (fun n : ℕ ↦ ω (k * 2 ^ n)) atTop atTop := by
  have h0 : Tendsto (fun n : ℕ ↦ (ω (k * 2 ^ n))⁻¹) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsum.tendsto_atTop_zero
      (Eventually.of_forall fun n ↦ inv_pos.mpr (hω (k * 2 ^ n)))
  exact (tendsto_inv_nhdsGT_zero.comp h0).congr fun n ↦ inv_inv (ω (k * 2 ^ n))

/-- If $\omega$ is bounded below by a positive constant and
$\sum_{n=0}^\infty \omega(k \cdot 2^n)^{-1} < \infty$ for every $k \ge 3$, then
`collatzOp ω hω hbdd` is Devaney chaotic on `WeightedBergmanQuotient ω hω`. -/
theorem theorem_chaos {ω : ℕ → ℝ} (hω : ∀ n, 0 < ω n) (hbdd : IsCollatzBoundedWeight ω)
    (hlow : ∃ c > 0, ∀ n, c ≤ ω n)
    (hsum : ∀ k ≥ 3, Summable fun n : ℕ ↦ (ω (k * 2 ^ n))⁻¹) :
    Dynamics.IsDevaneyChaotic (⇑(collatzOp ω hω hbdd)) := by
  have hhyp : Dynamics.IsHypercyclic (collatzOp ω hω hbdd) :=
    theorem_hypercyclicity hω hbdd hlow fun k hk ↦ tendsto_atTop_of_summable_inv hω (hsum k hk)
  refine Dynamics.isDevaneyChaotic_of_isHypercyclic_of_dense_span_rootOfUnity_eigenvectors hhyp ?_
  refine (claim_dense_span_neklyudovVec_circle hω hlow hsum dense_rootsOfUnity_circle).mono
    (Submodule.span_mono ?_)
  rintro _ ⟨m, μ, ⟨q, hq⟩, rfl⟩
  refine ⟨(μ : ℂ), 2 * q.den, by have := q.pos; omega, ?_,
    collatzOp_neklyudovVec hω hbdd m (μ : ℂ) _⟩
  rw [hq, ← Complex.exp_nat_mul]
  have hrat : (q : ℂ) = (q.num : ℂ) / (q.den : ℂ) := Rat.cast_def q
  have hden : (q.den : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
  have hexp : ((2 * q.den : ℕ) : ℂ) * ((q : ℂ) * Complex.I * Real.pi) =
      (q.num : ℤ) * (2 * Real.pi * Complex.I) := by
    rw [hrat]
    push_cast
    field_simp [hden]
  rw [hexp]
  exact Complex.exp_int_mul_two_pi_mul_I q.num

/-- The Collatz operator `bergmanCollatzOp` is Devaney chaotic on the classical Bergman quotient
space. -/
theorem theorem_chaos_bergman : Dynamics.IsDevaneyChaotic (⇑bergmanCollatzOp) := by
  rw [bergmanCollatzOp_def]
  exact theorem_chaos bergmanWeight_pos isCollatzBoundedWeight_bergmanWeight
    ⟨1 / Real.pi, by positivity, bergmanWeight_ge⟩ summable_inv_bergmanWeight_mul_two_pow

end DevaneyChaos

end Papers.arxiv_2303_03203
