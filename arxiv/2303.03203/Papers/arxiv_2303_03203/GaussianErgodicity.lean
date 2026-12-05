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

public import PaperLib.Dynamics.LinearDynamics.GaussianErgodicity.Ergodicity
public import Papers.arxiv_2303_03203.HypercyclicityChaos

/-!
# Gaussian Ergodicity, Frequent Hypercyclicity, Main Theorems, and Erratum Witness

Combines the perfectly spanning unimodular eigenvector property of the Collatz operator
$\mathcal{T}$ with the Bayart--Grivaux Gaussian ergodicity theorem to prove that $\mathcal{T}$ is
ergodic with respect to a full-support complex Gaussian invariant Borel probability measure on
$\mathcal{X}_\omega$ and on $\mathcal{X}$, deduces frequent hypercyclicity (with a full-measure set
of frequently hypercyclic vectors), assembles Introduction Theorems  and
, transports the classical Bergman dynamics onto the canonical quotient
`Complex.DiskBergmanSpace 2 ⧸ diskLowDegreeSubspace`, and provides a compiling counterexample on
$\mathcal{X}$ showing that $\mathrm{Per}(\mathcal{T})$ strictly contains the algebraic span of the
Neklyudov eigenvectors.

## Main declarations

All declarations lie in `namespace Papers.arxiv_2303_03203`:

* `theorem_ergodicity`, `theorem_ergodicity_bergman`,
  `theorem_ergodicity_ae_frequentlyHypercyclic`,
  `theorem_ergodicity_ae_frequentlyHypercyclic_bergman`: full-support complex Gaussian invariant
  ergodic Borel probability measure for `collatzOp` and `bergmanCollatzOp`, with full-measure
  frequently hypercyclic vectors.
* `theorem_frequenthypercyclicity`, `theorem_frequenthypercyclicity_bergman`: frequent
  hypercyclicity of `collatzOp` and `bergmanCollatzOp`.
* `theorem_intro1`, `theorem_intro1_bergman`, `theorem_intro2`, `theorem_intro2_bergman`:
  Introduction main theorems for `collatzOp` and `bergmanCollatzOp`.
* `diskBergmanCollatzOp`, `diskBergmanCollatzOp_def`, `theorem_diskBergmanCollatzOp_dynamics`:
  conjugate Collatz operator on `Complex.DiskBergmanSpace 2 ⧸ diskLowDegreeSubspace` together with
  hypercyclicity, Devaney chaos, frequent hypercyclicity, and full-support invariant ergodicity.
* `exists_fixedPt_bergmanCollatzOp_notMem_span_neklyudovVec`: fixed point of `bergmanCollatzOp`
  lying outside the algebraic span of all Neklyudov eigenvectors.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2303.03203`):
* Introduction Theorem  (lines 252--268): `theorem_intro1`,
  `theorem_intro1_bergman`.
* Introduction Theorem  (lines 273--286): `theorem_intro2`,
  `theorem_intro2_bergman`.
* Section 3 Theorem  (lines 1886--2069): `theorem_ergodicity`,
  `theorem_ergodicity_bergman`, `theorem_ergodicity_ae_frequentlyHypercyclic`.
* Section 3 Theorem  (lines 2083--2098):
  `theorem_frequenthypercyclicity`, `theorem_frequenthypercyclicity_bergman`.
* Section 1 & Section 3 canonical Bergman quotient realization: `diskBergmanCollatzOp`,
  `theorem_diskBergmanCollatzOp_dynamics`.
* Section 3 proof of Theorem  (lines 2131--2142):
  `exists_fixedPt_bergmanCollatzOp_notMem_span_neklyudovVec`.

## Formalization notes

In the proof of Theorem  (lines 2131--2142), the source writes `Per(\mathcal{T}) =
\mathrm{span}[h_m(\mu, \cdot); m \ge 0, \mu \in \{e^{\alpha i \pi}; \alpha \in \mathbb{Q}\}]`.
Because `Per(\mathcal{T})` contains infinite $\ell^2$-convergent series of Neklyudov fixed points
such as $\sum_{r=0}^\infty 2^{-r} h_{3r+1}(1, \cdot)$, the equality does not hold; the sharp
inclusion `\mathrm{span}[h_m(\mu, \cdot); ...] \subseteq Per(\mathcal{T})` suffices for density
and is proved in `theorem_chaos`, while
`exists_fixedPt_bergmanCollatzOp_notMem_span_neklyudovVec` exhibits an explicit counterexample on
$\mathcal{X}$. See `Papers/arxiv_2303_03203/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Real ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2303_03203

/-! ### Section 1: Gaussian Ergodicity and Frequent Hypercyclicity -/

section ErgodicityAndFrequentHypercyclicity

/-- If $\omega$ is bounded below by a positive constant and
$\sum_{n=0}^\infty \omega(k \cdot 2^n)^{-1} < \infty$ for every $k \ge 3$, then
`collatzOp ω hω hbdd` is ergodic with respect to a full-support complex Gaussian invariant Borel
probability measure on `WeightedBergmanQuotient ω hω`. -/
theorem theorem_ergodicity {ω : ℕ → ℝ} (hω : ∀ n, 0 < ω n) (hbdd : IsCollatzBoundedWeight ω)
    (hlow : ∃ c > 0, ∀ n, c ≤ ω n)
    (hsum : ∀ k ≥ 3, Summable fun n : ℕ ↦ (ω (k * 2 ^ n))⁻¹)
    [MeasurableSpace (WeightedBergmanQuotient ω hω)]
    [BorelSpace (WeightedBergmanQuotient ω hω)] :
    ∃ m : Measure (WeightedBergmanQuotient ω hω),
      Dynamics.IsComplexGaussianMeasure m ∧ m.IsOpenPosMeasure ∧
        MeasurePreserving (collatzOp ω hω hbdd) m m ∧
        Ergodic (collatzOp ω hω hbdd) m :=
  Dynamics.exists_complexGaussian_ergodic_of_perfectlySpanning
    (hasPerfectlySpanningUnimodularEigenvectors_collatzOp hω hbdd hlow hsum)

/-- The Collatz operator `bergmanCollatzOp` is ergodic with respect to a full-support complex
Gaussian invariant Borel probability measure on the classical Bergman quotient space equipped with
its Borel $\sigma$-algebra. -/
theorem theorem_ergodicity_bergman :
    let _ : MeasurableSpace (WeightedBergmanQuotient bergmanWeight bergmanWeight_pos) := borel _
    have : BorelSpace (WeightedBergmanQuotient bergmanWeight bergmanWeight_pos) := ⟨rfl⟩
    ∃ m : Measure (WeightedBergmanQuotient bergmanWeight bergmanWeight_pos),
      Dynamics.IsComplexGaussianMeasure m ∧ m.IsOpenPosMeasure ∧
        MeasurePreserving bergmanCollatzOp m m ∧ Ergodic bergmanCollatzOp m := by
  let _ : MeasurableSpace (WeightedBergmanQuotient bergmanWeight bergmanWeight_pos) := borel _
  have : BorelSpace (WeightedBergmanQuotient bergmanWeight bergmanWeight_pos) := ⟨rfl⟩
  exact Dynamics.exists_complexGaussian_ergodic_of_perfectlySpanning
    hasPerfectlySpanningUnimodularEigenvectors_bergman

/-- Under the hypotheses of `theorem_ergodicity`, the full-support complex Gaussian invariant
ergodic Borel probability measure assigns full measure to the frequently hypercyclic vectors of
`collatzOp ω hω hbdd`. -/
theorem theorem_ergodicity_ae_frequentlyHypercyclic {ω : ℕ → ℝ} (hω : ∀ n, 0 < ω n)
    (hbdd : IsCollatzBoundedWeight ω) (hlow : ∃ c > 0, ∀ n, c ≤ ω n)
    (hsum : ∀ k ≥ 3, Summable fun n : ℕ ↦ (ω (k * 2 ^ n))⁻¹)
    [MeasurableSpace (WeightedBergmanQuotient ω hω)]
    [BorelSpace (WeightedBergmanQuotient ω hω)] :
    ∃ m : Measure (WeightedBergmanQuotient ω hω),
      Dynamics.IsComplexGaussianMeasure m ∧ m.IsOpenPosMeasure ∧
        MeasurePreserving (collatzOp ω hω hbdd) m m ∧
        Ergodic (collatzOp ω hω hbdd) m ∧
        ∀ᵐ x ∂m, Dynamics.IsFrequentlyHypercyclicVector (collatzOp ω hω hbdd) x :=
  Dynamics.exists_complexGaussian_ae_isFrequentlyHypercyclicVector_of_perfectlySpanning
    (hasPerfectlySpanningUnimodularEigenvectors_collatzOp hω hbdd hlow hsum)

/-- Specialization of `theorem_ergodicity_ae_frequentlyHypercyclic` to `bergmanCollatzOp` on
the classical Bergman quotient space equipped with its Borel $\sigma$-algebra. -/
theorem theorem_ergodicity_ae_frequentlyHypercyclic_bergman :
    let _ : MeasurableSpace (WeightedBergmanQuotient bergmanWeight bergmanWeight_pos) := borel _
    have : BorelSpace (WeightedBergmanQuotient bergmanWeight bergmanWeight_pos) := ⟨rfl⟩
    ∃ m : Measure (WeightedBergmanQuotient bergmanWeight bergmanWeight_pos),
      Dynamics.IsComplexGaussianMeasure m ∧ m.IsOpenPosMeasure ∧
        MeasurePreserving bergmanCollatzOp m m ∧ Ergodic bergmanCollatzOp m ∧
        ∀ᵐ x ∂m, Dynamics.IsFrequentlyHypercyclicVector bergmanCollatzOp x := by
  let _ : MeasurableSpace (WeightedBergmanQuotient bergmanWeight bergmanWeight_pos) := borel _
  have : BorelSpace (WeightedBergmanQuotient bergmanWeight bergmanWeight_pos) := ⟨rfl⟩
  exact Dynamics.exists_complexGaussian_ae_isFrequentlyHypercyclicVector_of_perfectlySpanning
    hasPerfectlySpanningUnimodularEigenvectors_bergman

/-- If $\omega$ is bounded below by a positive constant and
$\sum_{n=0}^\infty \omega(k \cdot 2^n)^{-1} < \infty$ for every $k \ge 3$, then
`collatzOp ω hω hbdd` is frequently hypercyclic on `WeightedBergmanQuotient ω hω`. -/
theorem theorem_frequenthypercyclicity {ω : ℕ → ℝ} (hω : ∀ n, 0 < ω n)
    (hbdd : IsCollatzBoundedWeight ω) (hlow : ∃ c > 0, ∀ n, c ≤ ω n)
    (hsum : ∀ k ≥ 3, Summable fun n : ℕ ↦ (ω (k * 2 ^ n))⁻¹) :
    Dynamics.IsFrequentlyHypercyclic (collatzOp ω hω hbdd) := by
  let _ : MeasurableSpace (WeightedBergmanQuotient ω hω) := borel _
  have : BorelSpace (WeightedBergmanQuotient ω hω) := ⟨rfl⟩
  exact Dynamics.isFrequentlyHypercyclic_of_perfectlySpanning
    (hasPerfectlySpanningUnimodularEigenvectors_collatzOp hω hbdd hlow hsum)

/-- The Collatz operator `bergmanCollatzOp` is frequently hypercyclic on the classical Bergman
quotient space. -/
theorem theorem_frequenthypercyclicity_bergman :
    Dynamics.IsFrequentlyHypercyclic bergmanCollatzOp := by
  rw [bergmanCollatzOp_def]
  exact theorem_frequenthypercyclicity bergmanWeight_pos isCollatzBoundedWeight_bergmanWeight
    ⟨1 / Real.pi, by positivity, bergmanWeight_ge⟩ summable_inv_bergmanWeight_mul_two_pow

end ErgodicityAndFrequentHypercyclicity

/-! ### Section 2: Main Introduction Theorems -/

section IntroductionTheorems

/-- Introduction first main theorem: if $\omega$ is bounded below by a positive constant and
$\omega(k \cdot 2^n) \to +\infty$ as $n \to +\infty$ for every $k \ge 3$, then `collatzOp ω hω hbdd`
is hypercyclic on `WeightedBergmanQuotient ω hω`. -/
theorem theorem_intro1 {ω : ℕ → ℝ} (hω : ∀ n, 0 < ω n) (hbdd : IsCollatzBoundedWeight ω)
    (hlow : ∃ c > 0, ∀ n, c ≤ ω n)
    (hinf : ∀ k ≥ 3, Tendsto (fun n : ℕ ↦ ω (k * 2 ^ n)) atTop atTop) :
    Dynamics.IsHypercyclic (collatzOp ω hω hbdd) :=
  theorem_hypercyclicity hω hbdd hlow hinf

/-- Specialization of the first main theorem to the classical Bergman quotient space. -/
theorem theorem_intro1_bergman : Dynamics.IsHypercyclic bergmanCollatzOp :=
  theorem_hypercyclicity_bergman

/-- Introduction second main theorem: if $\omega$ is bounded below by a positive constant and
$\sum_{n=0}^\infty \omega(k \cdot 2^n)^{-1} < \infty$ for every $k \ge 3$, then
`collatzOp ω hω hbdd` is Devaney chaotic, frequently hypercyclic, and ergodic with respect to a
full-support complex Gaussian invariant Borel probability measure on `WeightedBergmanQuotient ω hω`.
-/
theorem theorem_intro2 {ω : ℕ → ℝ} (hω : ∀ n, 0 < ω n) (hbdd : IsCollatzBoundedWeight ω)
    (hlow : ∃ c > 0, ∀ n, c ≤ ω n)
    (hsum : ∀ k ≥ 3, Summable fun n : ℕ ↦ (ω (k * 2 ^ n))⁻¹)
    [MeasurableSpace (WeightedBergmanQuotient ω hω)]
    [BorelSpace (WeightedBergmanQuotient ω hω)] :
    Dynamics.IsDevaneyChaotic (⇑(collatzOp ω hω hbdd)) ∧
      Dynamics.IsFrequentlyHypercyclic (collatzOp ω hω hbdd) ∧
      ∃ m : Measure (WeightedBergmanQuotient ω hω),
        Dynamics.IsComplexGaussianMeasure m ∧ m.IsOpenPosMeasure ∧
          MeasurePreserving (collatzOp ω hω hbdd) m m ∧
          Ergodic (collatzOp ω hω hbdd) m :=
  ⟨theorem_chaos hω hbdd hlow hsum,
    theorem_frequenthypercyclicity hω hbdd hlow hsum,
    theorem_ergodicity hω hbdd hlow hsum⟩

/-- Specialization of the second main theorem to the classical Bergman quotient space equipped with
its Borel $\sigma$-algebra. -/
theorem theorem_intro2_bergman :
    let _ : MeasurableSpace (WeightedBergmanQuotient bergmanWeight bergmanWeight_pos) := borel _
    have : BorelSpace (WeightedBergmanQuotient bergmanWeight bergmanWeight_pos) := ⟨rfl⟩
    Dynamics.IsDevaneyChaotic (⇑bergmanCollatzOp) ∧
      Dynamics.IsFrequentlyHypercyclic bergmanCollatzOp ∧
      ∃ m : Measure (WeightedBergmanQuotient bergmanWeight bergmanWeight_pos),
        Dynamics.IsComplexGaussianMeasure m ∧ m.IsOpenPosMeasure ∧
          MeasurePreserving bergmanCollatzOp m m ∧ Ergodic bergmanCollatzOp m :=
  ⟨theorem_chaos_bergman, theorem_frequenthypercyclicity_bergman, theorem_ergodicity_bergman⟩

end IntroductionTheorems

/-! ### Section 3: Canonical Disk Bergman Quotient Transport -/

section DiskBergmanQuotientDynamics

/-- The Collatz operator transported onto the canonical Bergman quotient space
`Complex.DiskBergmanSpace 2 ⧸ diskLowDegreeSubspace` via `bergmanQuotEquivDiskBergmanQuot`. -/
def diskBergmanCollatzOp :
    (Complex.DiskBergmanSpace 2 ⧸ diskLowDegreeSubspace) →L[ℂ]
      (Complex.DiskBergmanSpace 2 ⧸ diskLowDegreeSubspace) :=
  bergmanQuotEquivDiskBergmanQuot.toContinuousLinearMap.comp
    (bergmanCollatzOp.comp bergmanQuotEquivDiskBergmanQuot.symm.toContinuousLinearMap)

/-- Definitional expansion of `diskBergmanCollatzOp`. -/
theorem diskBergmanCollatzOp_def :
    diskBergmanCollatzOp =
      bergmanQuotEquivDiskBergmanQuot.toContinuousLinearMap.comp
        (bergmanCollatzOp.comp bergmanQuotEquivDiskBergmanQuot.symm.toContinuousLinearMap) := by
  rfl

/-- Conjugacy identity `bergmanQuotEquivDiskBergmanQuot (bergmanCollatzOp x) =
diskBergmanCollatzOp (bergmanQuotEquivDiskBergmanQuot x)`. -/
theorem bergmanQuotEquivDiskBergmanQuot_bergmanCollatzOp
    (x : WeightedBergmanQuotient bergmanWeight bergmanWeight_pos) :
    bergmanQuotEquivDiskBergmanQuot (bergmanCollatzOp x) =
      diskBergmanCollatzOp (bergmanQuotEquivDiskBergmanQuot x) := by
  rw [diskBergmanCollatzOp_def]
  simp

/-- On the canonical quotient `Complex.DiskBergmanSpace 2 ⧸ diskLowDegreeSubspace` equipped with
its Borel $\sigma$-algebra, the Collatz operator `diskBergmanCollatzOp` is hypercyclic, Devaney
chaotic, frequently hypercyclic, and ergodic with respect to a full-support invariant Borel
probability measure (the pushforward of the complex Gaussian invariant ergodic measure on
`WeightedBergmanQuotient bergmanWeight`). -/
theorem theorem_diskBergmanCollatzOp_dynamics :
    let _ : MeasurableSpace (Complex.DiskBergmanSpace 2 ⧸ diskLowDegreeSubspace) := borel _
    have : BorelSpace (Complex.DiskBergmanSpace 2 ⧸ diskLowDegreeSubspace) := ⟨rfl⟩
    Dynamics.IsHypercyclic diskBergmanCollatzOp ∧
      Dynamics.IsDevaneyChaotic (⇑diskBergmanCollatzOp) ∧
      Dynamics.IsFrequentlyHypercyclic diskBergmanCollatzOp ∧
      ∃ m : Measure (Complex.DiskBergmanSpace 2 ⧸ diskLowDegreeSubspace),
        IsProbabilityMeasure m ∧ m.IsOpenPosMeasure ∧
          MeasurePreserving diskBergmanCollatzOp m m ∧
          Ergodic diskBergmanCollatzOp m := by
  let _ : MeasurableSpace (Complex.DiskBergmanSpace 2 ⧸ diskLowDegreeSubspace) := borel _
  have : BorelSpace (Complex.DiskBergmanSpace 2 ⧸ diskLowDegreeSubspace) := ⟨rfl⟩
  have hconj : ∀ x, bergmanQuotEquivDiskBergmanQuot (bergmanCollatzOp x) =
      diskBergmanCollatzOp (bergmanQuotEquivDiskBergmanQuot x) :=
    bergmanQuotEquivDiskBergmanQuot_bergmanCollatzOp
  refine ⟨theorem_hypercyclicity_bergman.of_continuousLinearEquiv
      bergmanQuotEquivDiskBergmanQuot hconj,
    theorem_chaos_bergman.of_continuousLinearEquiv bergmanQuotEquivDiskBergmanQuot hconj,
    theorem_frequenthypercyclicity_bergman.of_continuousLinearEquiv
      bergmanQuotEquivDiskBergmanQuot hconj, ?_⟩
  let _ : MeasurableSpace (WeightedBergmanQuotient bergmanWeight bergmanWeight_pos) := borel _
  have : BorelSpace (WeightedBergmanQuotient bergmanWeight bergmanWeight_pos) := ⟨rfl⟩
  obtain ⟨m, hm_gauss, hm_open, hm_mp, hm_erg⟩ := theorem_ergodicity_bergman
  have : IsProbabilityMeasure m := hm_gauss.1
  have : m.IsOpenPosMeasure := hm_open
  exact ⟨m.map bergmanQuotEquivDiskBergmanQuot,
    (Measure.isProbabilityMeasure_map_iff
      bergmanQuotEquivDiskBergmanQuot.continuous.measurable.aemeasurable).mpr hm_gauss.1,
    Dynamics.isOpenPosMeasure_map_continuousLinearEquiv bergmanQuotEquivDiskBergmanQuot,
    Dynamics.measurePreserving_map_continuousLinearEquiv
      bergmanQuotEquivDiskBergmanQuot hm_mp hconj,
    Dynamics.ergodic_map_continuousLinearEquiv bergmanQuotEquivDiskBergmanQuot hm_erg hconj⟩

end DiskBergmanQuotientDynamics

/-! ### Section 4: Counterexample for the Periodic-Point Span Equality in the Chaos Proof -/

section PeriodicPointsCounterexample

private lemma neklyudovCoeff_six_mul_add_three (m : ℕ) (μ : ℂ) (r : ℕ) :
    neklyudovCoeff m μ (6 * r + 3) = if m = 3 * r + 1 then -1 else 0 := by
  have hodd : ¬ Even (6 * r + 3) := by
    rw [Nat.not_even_iff_odd]; exact ⟨3 * r + 1, by omega⟩
  by_cases hm0 : m = 0
  · subst hm0
    have hne : ∀ n : ℕ, 6 * r + 3 ≠ 2 ^ (n + 2) := fun n heq ↦ by
      have hev : Even (2 ^ (n + 2)) := by
        rw [pow_succ]; exact ⟨2 ^ (n + 1), by ring⟩
      exact hodd (heq ▸ hev)
    rw [neklyudovCoeff_zero_eq_zero μ hne, ite_eq_right (by omega)]
  · have hm1 : 1 ≤ m := by omega
    have hne1 : ∀ n : ℕ, 6 * r + 3 ≠ (6 * m + 4) * 2 ^ n := fun n heq ↦ by
      have hev : Even ((6 * m + 4) * 2 ^ n) :=
        Even.mul_right ⟨3 * m + 2, by omega⟩ (2 ^ n)
      exact hodd (heq ▸ hev)
    by_cases hmr : m = 3 * r + 1
    · subst hmr
      rw [ite_eq_left rfl, show 6 * r + 3 = (2 * (3 * r + 1) + 1) * 2 ^ 0 by ring,
        neklyudovCoeff_pos_right hm1 μ 0, pow_zero]
    · rw [ite_eq_right hmr]
      refine neklyudovCoeff_pos_eq_zero hm1 μ hne1 fun n heq ↦ ?_
      cases n with
      | zero => simp at heq; omega
      | succ k =>
        have hev : Even ((2 * m + 1) * 2 ^ (k + 1)) :=
          ⟨(2 * m + 1) * 2 ^ k, by rw [pow_succ]; ring⟩
        exact hodd (heq ▸ hev)

private lemma norm_neklyudovVec_bergman_one_le (m : ℕ) :
    ‖neklyudovVec bergmanWeight bergmanWeight_pos m (1 : ℂ)
      (neklyudovMem_of_summable_inv bergmanWeight_pos summable_inv_bergmanWeight_mul_two_pow
        m (by rw [norm_one]))‖ ≤ 2 * Real.sqrt Real.pi := by
  classical
  set hmem := neklyudovMem_of_summable_inv bergmanWeight_pos
    summable_inv_bergmanWeight_mul_two_pow m (by rw [norm_one])
  set v := neklyudovVec bergmanWeight bergmanWeight_pos m (1 : ℂ) hmem
  have hsq : ‖v‖ ^ 2 ≤ (2 * Real.sqrt Real.pi) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt Real.pi_pos.le, show (2 : ℝ) ^ 2 * Real.pi = 4 * Real.pi by ring]
    rw [quot_norm_sq_eq_tsum bergmanWeight bergmanWeight_pos v]
    have hgeom : Summable (fun n : ℕ ↦ Real.pi * (1 / 2 : ℝ) ^ n) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left Real.pi
    have hgeom_sum : ∑' n : ℕ, Real.pi * (1 / 2 : ℝ) ^ n = 2 * Real.pi := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
    have hterm_le : ∀ k ≥ 1, ∀ n : ℕ,
        (bergmanWeight (k * 2 ^ n))⁻¹ ≤ Real.pi * (1 / 2 : ℝ) ^ n := fun k hk n ↦ by
      rw [bergmanWeight_def, inv_div]
      have hden : (2 : ℝ) ^ n ≤ ((k * 2 ^ n : ℕ) : ℝ) + 1 := by
        push_cast
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) n]
      calc Real.pi / (((k * 2 ^ n : ℕ) : ℝ) + 1)
          ≤ Real.pi / (2 : ℝ) ^ n := div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hden
        _ = Real.pi * (1 / 2 : ℝ) ^ n := by rw [one_div, inv_pow, div_eq_mul_inv]
    have htsum_le : ∀ k ≥ 1,
        ∑' n : ℕ, ‖(1 : ℂ)‖ ^ (2 * n) / bergmanWeight (k * 2 ^ n) ≤ 2 * Real.pi := fun k hk ↦ by
      rw [← hgeom_sum]
      refine Summable.tsum_le_tsum (fun n ↦ ?_) ?_ hgeom
      · rw [norm_one, one_pow, one_div]; exact hterm_le k hk n
      · exact hgeom.of_nonneg_of_le
          (fun n ↦ div_nonneg (pow_nonneg (norm_nonneg _) _) (bergmanWeight_pos _).le)
          fun n ↦ by rw [norm_one, one_pow, one_div]; exact hterm_le k hk n
    by_cases hm0 : m = 0
    · subst hm0
      have hinj : Function.Injective (fun n : ℕ ↦ 2 ^ (n + 2)) := fun a b hab ↦ by
        have := Nat.pow_right_injective (by norm_num : 2 ≤ 2) hab; omega
      have hsupp : Function.support (fun k : ℕ ↦
          ‖quotCoeff bergmanWeight bergmanWeight_pos v k‖ ^ 2 / bergmanWeight k) ⊆
          Set.range (fun n : ℕ ↦ 2 ^ (n + 2)) := fun k hk ↦ by
        by_contra hnot
        refine hk ?_
        dsimp only [v]
        rw [quotCoeff_neklyudovVec, neklyudovCoeff_zero_eq_zero 1 (fun n heq ↦ hnot ⟨n, heq.symm⟩)]
        simp
      rw [← hinj.tsum_eq hsupp]
      have heq : (fun n : ℕ ↦
          ‖quotCoeff bergmanWeight bergmanWeight_pos v (2 ^ (n + 2))‖ ^ 2 /
            bergmanWeight (2 ^ (n + 2))) =
          fun n : ℕ ↦ ‖(1 : ℂ)‖ ^ (2 * n) / bergmanWeight (4 * 2 ^ n) := by
        funext n
        dsimp only [v]
        rw [quotCoeff_neklyudovVec, neklyudovCoeff_zero_pow, show 2 ^ (n + 2) = 4 * 2 ^ n by ring]
        simp
      rw [heq]; linarith [htsum_le 4 (by norm_num), Real.pi_pos]
    · have hm1 : 1 ≤ m := by omega
      have h1 := htsum_le (6 * m + 4) (by omega)
      have h2 := htsum_le (2 * m + 1) (by omega)
      let g : ℕ → ℝ := fun k ↦
        ‖quotCoeff bergmanWeight bergmanWeight_pos v k‖ ^ 2 / bergmanWeight k
      have hg_nonneg : ∀ k, 0 ≤ g k := fun k ↦ div_nonneg (sq_nonneg _) (bergmanWeight_pos k).le
      have hg_sum : Summable g := quot_summable_norm_sq_div bergmanWeight bergmanWeight_pos v
      let φ₁ : ℕ → ℕ := fun n ↦ (6 * m + 4) * 2 ^ n
      let φ₂ : ℕ → ℕ := fun n ↦ (2 * m + 1) * 2 ^ n
      have hinj₁ : Function.Injective φ₁ := (strictMono_mul_two_pow (by omega)).injective
      have hinj₂ : Function.Injective φ₂ := (strictMono_mul_two_pow (by omega)).injective
      let g₁ : ℕ → ℝ := fun k ↦ if k ∈ Set.range φ₁ then g k else 0
      let g₂ : ℕ → ℝ := fun k ↦ if k ∈ Set.range φ₂ then g k else 0
      have hg_eq : ∀ k, g k = g₁ k + g₂ k := fun k ↦ by
        dsimp only [g₁, g₂]
        by_cases h1k : k ∈ Set.range φ₁
        · rcases h1k with ⟨n, rfl⟩
          have h2k : φ₁ n ∉ Set.range φ₂ := by
            rintro ⟨r, hr⟩; exact neklyudov_exponents_disjoint hm1 n r hr.symm
          rw [ite_eq_left ⟨n, rfl⟩, ite_eq_right h2k, add_zero]
        · by_cases h2k : k ∈ Set.range φ₂
          · rw [ite_eq_right h1k, ite_eq_left h2k, zero_add]
          · rw [ite_eq_right h1k, ite_eq_right h2k, add_zero]
            dsimp only [g, v]
            rw [quotCoeff_neklyudovVec,
              neklyudovCoeff_pos_eq_zero hm1 1 (fun n heq ↦ h1k ⟨n, heq.symm⟩)
                (fun n heq ↦ h2k ⟨n, heq.symm⟩)]
            simp
      have hsg₁ : Summable g₁ := hg_sum.of_nonneg_of_le
        (fun k ↦ by dsimp only [g₁]; split_ifs <;> [exact hg_nonneg k; exact le_rfl])
        (fun k ↦ by dsimp only [g₁]; split_ifs <;> [exact le_rfl; exact hg_nonneg k])
      have hsg₂ : Summable g₂ := hg_sum.of_nonneg_of_le
        (fun k ↦ by dsimp only [g₂]; split_ifs <;> [exact hg_nonneg k; exact le_rfl])
        (fun k ↦ by dsimp only [g₂]; split_ifs <;> [exact le_rfl; exact hg_nonneg k])
      have hts₁ : ∑' k, g₁ k = ∑' n, ‖(1 : ℂ)‖ ^ (2 * n) / bergmanWeight (φ₁ n) := by
        rw [← hinj₁.tsum_eq (fun k hk ↦ by by_contra hnot; exact hk (ite_eq_right hnot))]
        exact tsum_congr fun n ↦ by
          dsimp only [g₁, g, v, φ₁]
          rw [ite_eq_left ⟨n, rfl⟩, quotCoeff_neklyudovVec, neklyudovCoeff_pos_left hm1]
          simp
      have hts₂ : ∑' k, g₂ k = ∑' n, ‖(1 : ℂ)‖ ^ (2 * n) / bergmanWeight (φ₂ n) := by
        rw [← hinj₂.tsum_eq (fun k hk ↦ by by_contra hnot; exact hk (ite_eq_right hnot))]
        exact tsum_congr fun n ↦ by
          dsimp only [g₂, g, v, φ₂]
          rw [ite_eq_left ⟨n, rfl⟩, quotCoeff_neklyudovVec, neklyudovCoeff_pos_right hm1]
          simp
      have hsplit : ∑' k, g k = (∑' k, g₁ k) + (∑' k, g₂ k) := by
        rw [← hsg₁.tsum_add hsg₂]; exact tsum_congr hg_eq
      change ∑' k, g k ≤ 4 * Real.pi
      rw [hsplit, hts₁, hts₂]; linarith
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Explicit counterexample on the classical Bergman quotient space $\mathcal{X}$ to the equality
$\mathrm{Per}(\mathcal{T}) = \mathrm{span}[h_m(\mu, \cdot); m \ge 0, \mu \in \{e^{\alpha i \pi};
\alpha \in \mathbb{Q}\}]$ written in the proof of the chaos theorem: the convergent series
$f = \sum_{r=0}^\infty 2^{-r} h_{3r+1}(1, \cdot) \in \mathcal{X}$ satisfies
$\mathcal{T} f = f$ (hence $f \in \mathrm{Per}(\mathcal{T})$), yet $f$ does not belong to the
algebraic linear span of all Neklyudov eigenvectors $\{h_m(\mu, \cdot)\}$. -/
theorem exists_fixedPt_bergmanCollatzOp_notMem_span_neklyudovVec :
    ∃ f : WeightedBergmanQuotient bergmanWeight bergmanWeight_pos,
      bergmanCollatzOp f = f ∧ f ∈ Function.periodicPts (⇑bergmanCollatzOp) ∧
      f ∉ Submodule.span ℂ
        {v : WeightedBergmanQuotient bergmanWeight bergmanWeight_pos |
          ∃ (m : ℕ) (μ : ℂ)
            (hμ : Summable (fun n ↦ ‖μ‖ ^ (2 * n) / bergmanWeight ((2 * m + 1) * 2 ^ n)) ∧
              Summable (fun n ↦ ‖μ‖ ^ (2 * n) / bergmanWeight ((6 * m + 4) * 2 ^ n))),
            v = neklyudovVec bergmanWeight bergmanWeight_pos m μ hμ} := by
  let u : ℕ → WeightedBergmanQuotient bergmanWeight bergmanWeight_pos := fun r ↦
    ((2 : ℂ)⁻¹ ^ r) • neklyudovVec bergmanWeight bergmanWeight_pos (3 * r + 1) (1 : ℂ)
      (neklyudovMem_of_summable_inv bergmanWeight_pos summable_inv_bergmanWeight_mul_two_pow
        (3 * r + 1) (by rw [norm_one]))
  have hu_norm : ∀ r : ℕ, ‖u r‖ ≤ (2 * Real.sqrt Real.pi) * (1 / 2 : ℝ) ^ r := fun r ↦ by
    dsimp only [u]
    rw [norm_smul, norm_pow, norm_inv, Complex.norm_ofNat, ← one_div, mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_neklyudovVec_bergman_one_le (3 * r + 1)) (by positivity)
  have hu_sum : Summable u :=
    Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left
        (2 * Real.sqrt Real.pi)) hu_norm
  let f : WeightedBergmanQuotient bergmanWeight bergmanWeight_pos := ∑' r : ℕ, u r
  have hfix : bergmanCollatzOp f = f := by
    have hmap := bergmanCollatzOp.map_tsum hu_sum
    refine hmap.trans (tsum_congr fun r ↦ ?_)
    dsimp only [u]
    rw [map_smul, bergmanCollatzOp_def,
      collatzOp_neklyudovVec bergmanWeight_pos isCollatzBoundedWeight_bergmanWeight, one_smul]
  have hper : f ∈ Function.periodicPts (⇑bergmanCollatzOp) :=
    Function.mem_periodicPts.mpr ⟨1, Nat.one_pos, by
      rw [Function.IsPeriodicPt, Function.iterate_one]; exact hfix⟩
  have hcoeff_f : ∀ r : ℕ, quotCoeff bergmanWeight bergmanWeight_pos f (6 * r + 3) =
      -((2 : ℂ)⁻¹ ^ r) := fun r ↦ by
    rw [← quotCoeffCLM_apply, (quotCoeffCLM bergmanWeight bergmanWeight_pos (6 * r + 3)).map_tsum
      hu_sum, tsum_eq_single r]
    · dsimp only [u]
      rw [quotCoeffCLM_apply, quotCoeff_smul, quotCoeff_neklyudovVec,
        neklyudovCoeff_six_mul_add_three, ite_eq_left rfl]; ring
    · intro s hsr
      dsimp only [u]
      rw [quotCoeffCLM_apply, quotCoeff_smul, quotCoeff_neklyudovVec,
        neklyudovCoeff_six_mul_add_three, ite_eq_right (by omega), mul_zero]
  refine ⟨f, hfix, hper, fun hf_span ↦ ?_⟩
  have hvan : ∀ g ∈ Submodule.span ℂ
      {v : WeightedBergmanQuotient bergmanWeight bergmanWeight_pos |
        ∃ (m : ℕ) (μ : ℂ)
          (hμ : Summable (fun n ↦ ‖μ‖ ^ (2 * n) / bergmanWeight ((2 * m + 1) * 2 ^ n)) ∧
            Summable (fun n ↦ ‖μ‖ ^ (2 * n) / bergmanWeight ((6 * m + 4) * 2 ^ n))),
          v = neklyudovVec bergmanWeight bergmanWeight_pos m μ hμ},
      ∃ R : ℕ, ∀ r ≥ R, quotCoeff bergmanWeight bergmanWeight_pos g (6 * r + 3) = 0 := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem v hv =>
      rcases hv with ⟨m, μ, hμ, rfl⟩
      refine ⟨m + 1, fun r hr ↦ ?_⟩
      rw [quotCoeff_neklyudovVec, neklyudovCoeff_six_mul_add_three, ite_eq_right (by omega)]
    | zero => exact ⟨0, fun _ _ ↦ quotCoeff_zero _ _ _⟩
    | add x y _ _ hx hy =>
      rcases hx with ⟨R₁, hR₁⟩; rcases hy with ⟨R₂, hR₂⟩
      refine ⟨max R₁ R₂, fun r hr ↦ ?_⟩
      rw [quotCoeff_add, hR₁ r (le_trans (le_max_left _ _) hr),
        hR₂ r (le_trans (le_max_right _ _) hr), add_zero]
    | smul c x _ hx =>
      rcases hx with ⟨R, hR⟩
      exact ⟨R, fun r hr ↦ by rw [quotCoeff_smul, hR r hr, mul_zero]⟩
  obtain ⟨R, hR⟩ := hvan f hf_span
  have hzero := hR R le_rfl
  rw [hcoeff_f R, neg_eq_zero] at hzero
  exact pow_ne_zero R (inv_ne_zero (by norm_num : (2 : ℂ) ≠ 0)) hzero

end PeriodicPointsCounterexample

end Papers.arxiv_2303_03203
