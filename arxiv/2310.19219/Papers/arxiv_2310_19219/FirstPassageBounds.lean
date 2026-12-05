module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faezeh Khodabandehlou, Christian Maes,
   Karel Netočný, "On the Poisson equation for nonreversible Markov jump processes",
   arXiv:2310.19219 (v1), https://arxiv.org/abs/2310.19219, DOI:
   https://doi.org/10.1063/5.0184909. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19219.QuasipotentialAndFirstPassage

import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# First-Passage Accumulation Identities, Pairwise Quasipotential Bounds, and Perturbation Bounds

This module formalizes uniform oscillation and pairwise difference bounds for solutions of the
discrete Poisson equation on finite irreducible Markov jump processes in terms of mean
first-passage times and localized generator perturbations:

## Main declarations

1. **Centered maximum norm and expected centered first-passage accumulation**: `centeredSupNorm`,
   `centeredFirstPassageAccum`, `centeredFirstPassageAccum_eq_stoppedAccumulation`.
2. **Pairwise first-passage accumulation identity and symmetrized bound**:
   `centeredFirstPassageAccum_eq_stoppedAccumulation_sub`,
   `quasipotential_centered_eq_stoppedAccumulation_sub_add`,
   `tendsto_excess_intervalIntegral_stoppedAccumulation_add`,
   `IsPoissonSolution.sub_eq_centeredFirstPassageAccum`,
   `quasipotential_sub_eq_centeredFirstPassageAccum`,
   `quasipotential_centered_sub_eq_centeredFirstPassageAccum`,
   `abs_centeredFirstPassageAccum_le`, `centeredFirstPassageAccum_swap`,
   `IsPoissonSolution.abs_sub_le_centeredSupNorm_mul_min`,
   `abs_quasipotential_sub_le_centeredSupNorm_mul_min`,
   `abs_quasipotential_centered_sub_le_centeredSupNorm_mul_min`.
3. **Centered sign-change states and path oscillation bounds**:
   `exists_nonpos_and_nonneg_of_isCentered`, `le_sum_abs_sub_along_chain_of_nonpos`,
   `neg_sum_abs_sub_le_along_chain_of_nonneg`,
   `abs_le_centeredSupNorm_mul_sum_min_along_chains`.
4. **Localized potential-perturbation bounds and optimality**:
   `isCentered_perturbation_of_decomp`, `isPoissonSolution_add_potential`,
   `exists_const_add_potential_eq_neg_sum_domain`,
   `IsPoissonSolution.abs_sub_le_abs_potential_add_sum_domain`,
   `abs_quasipotential_sub_le_abs_potential_add_sum_domain`,
   `abs_sub_eq_abs_potential_of_eq_applyGenerator`,
   `firstPassageBounds_witness_biasedCycleRatesFin3`.

All results are proved under standard Lean axioms.

## Source correspondence

`version1.tex` (`arXiv:2310.19219v1`):
- Section V.A (`lines 708–758`, `\eqref{vv}`, Theorem V.1 `\label{th3}`, `\eqref{eap}`,
  `\eqref{bb}`, `\eqref{quasipotential-accumulation}`): `centeredSupNorm`,
  `centeredFirstPassageAccum`, `centeredFirstPassageAccum_eq_stoppedAccumulation_sub`,
  `quasipotential_centered_eq_stoppedAccumulation_sub_add`,
  `tendsto_excess_intervalIntegral_stoppedAccumulation_add`,
  `IsPoissonSolution.sub_eq_centeredFirstPassageAccum`,
  `quasipotential_sub_eq_centeredFirstPassageAccum`, `abs_centeredFirstPassageAccum_le`,
  `centeredFirstPassageAccum_swap`, `IsPoissonSolution.abs_sub_le_centeredSupNorm_mul_min`,
  `abs_quasipotential_sub_le_centeredSupNorm_mul_min`.
- Section V.A (`lines 760–768`, path oscillation bounds from sign-change states):
  `exists_nonpos_and_nonneg_of_isCentered`, `le_sum_abs_sub_along_chain_of_nonpos`,
  `neg_sum_abs_sub_le_along_chain_of_nonneg`,
  `abs_le_centeredSupNorm_mul_sum_min_along_chains`.
- Section V.A (`lines 773–796`, Theorem V.2 `\label{th4}`, `\eqref{bf}`, `\eqref{gra}`, and
  `line 785` optimality remark): `isCentered_perturbation_of_decomp`,
  `isPoissonSolution_add_potential`, `exists_const_add_potential_eq_neg_sum_domain`,
  `IsPoissonSolution.abs_sub_le_abs_potential_add_sum_domain`,
  `abs_quasipotential_sub_le_abs_potential_add_sum_domain`,
  `abs_sub_eq_abs_potential_of_eq_applyGenerator`.
-/

public section

open Filter MeasureTheory
open scoped Matrix Topology

namespace Papers.arxiv_2310_19219

/-! ### 1. Centered maximum norm and expected centered first-passage accumulation -/

section CenteredNormAndAccumulation

variable {K : Type*}

/-- Centered uniform maximum norm `max_{z ∈ K} |f(z) - stationaryMean k f|` of an observable `f`
with respect to the stationary distribution of jump rates `k`. -/
noncomputable def centeredSupNorm [Fintype K] [Nonempty K] (k : K → K → ℝ) (f : K → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun z ↦ |f z - stationaryMean k f|)

/-- Definitional expansion of `centeredSupNorm`. -/
theorem centeredSupNorm_def [Fintype K] [Nonempty K] (k : K → K → ℝ) (f : K → ℝ) :
    centeredSupNorm k f =
      Finset.univ.sup' Finset.univ_nonempty (fun z ↦ |f z - stationaryMean k f|) := by rfl

/-- Upper-bound characterization of `centeredSupNorm`. -/
@[simp, grind =] theorem centeredSupNorm_le_iff [Fintype K] [Nonempty K]
    {k : K → K → ℝ} {f : K → ℝ} {b : ℝ} :
    centeredSupNorm k f ≤ b ↔ ∀ z : K, |f z - stationaryMean k f| ≤ b := by
  rw [centeredSupNorm_def, Finset.sup'_le_iff]
  exact ⟨fun h z ↦ h z (Finset.mem_univ z), fun h z _ ↦ h z⟩

/-- Identification of `centeredSupNorm k f` with `supNorm (fun z ↦ f z - stationaryMean k f)`. -/
theorem centeredSupNorm_eq_supNorm_sub_stationaryMean [Fintype K] [Nonempty K]
    (k : K → K → ℝ) (f : K → ℝ) :
    centeredSupNorm k f = supNorm (fun z ↦ f z - stationaryMean k f) := by
  rw [centeredSupNorm_def, supNorm_def]

/-- Pointwise centered deviation bound `|f z - stationaryMean k f| ≤ centeredSupNorm k f`. -/
theorem abs_sub_stationaryMean_le_centeredSupNorm [Fintype K] [Nonempty K]
    (k : K → K → ℝ) (f : K → ℝ) (z : K) :
    |f z - stationaryMean k f| ≤ centeredSupNorm k f := by
  rw [centeredSupNorm_def]
  exact Finset.le_sup' (fun w ↦ |f w - stationaryMean k f|) (Finset.mem_univ z)

/-- Nonnegativity of `centeredSupNorm k f`. -/
theorem centeredSupNorm_nonneg [Fintype K] [Nonempty K] (k : K → K → ℝ) (f : K → ℝ) :
    0 ≤ centeredSupNorm k f := by
  obtain ⟨z⟩ := ‹Nonempty K›
  exact (abs_nonneg _).trans (abs_sub_stationaryMean_le_centeredSupNorm k f z)

/-- For a centered observable `f`, `centeredSupNorm k f` coincides with `supNorm f`. -/
theorem centeredSupNorm_eq_supNorm_of_isCentered [Fintype K] [Nonempty K]
    {k : K → K → ℝ} {f : K → ℝ} (hf : IsCentered k f) :
    centeredSupNorm k f = supNorm f := by
  rw [centeredSupNorm_def, supNorm_def, hf.stationaryMean_eq_zero]
  simp

/-- Adding an additive constant leaves `centeredSupNorm` invariant under irreducible jump rates. -/
theorem centeredSupNorm_add_const [Fintype K] [Nonempty K] {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) (f : K → ℝ) (c : ℝ) :
    centeredSupNorm k (fun z ↦ f z + c) = centeredSupNorm k f := by
  have hmean : stationaryMean k (fun z ↦ f z + c) = stationaryMean k f + c := by
    change stationaryMean k (f + fun _ ↦ c) = stationaryMean k f + c
    rw [stationaryMean_add, stationaryMean_const hk]
  simp only [centeredSupNorm_def, hmean]
  congr 1; ext z; congr 1; ring

/-- Subtracting an additive constant leaves `centeredSupNorm` invariant under irreducible jump
rates. -/
theorem centeredSupNorm_sub_const [Fintype K] [Nonempty K] {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) (f : K → ℝ) (c : ℝ) :
    centeredSupNorm k (fun z ↦ f z - c) = centeredSupNorm k f := by
  simpa [sub_eq_add_neg] using centeredSupNorm_add_const hk f (-c)

/-- `centeredSupNorm` vanishes on the zero observable. -/
@[simp] theorem centeredSupNorm_zero [Fintype K] [Nonempty K] (k : K → K → ℝ) :
    centeredSupNorm k 0 = 0 := by
  rw [centeredSupNorm_eq_supNorm_of_isCentered (isCentered_zero k), supNorm_zero]

/-- Negation invariance of `centeredSupNorm`. -/
@[simp] theorem centeredSupNorm_neg [Fintype K] [Nonempty K] (k : K → K → ℝ) (f : K → ℝ) :
    centeredSupNorm k (-f) = centeredSupNorm k f := by
  simp only [centeredSupNorm_def, stationaryMean_neg, Pi.neg_apply]
  congr 1; ext z
  rw [show -f z - -stationaryMean k f = -(f z - stationaryMean k f) by ring, abs_neg]

/-- Centering `f` by subtracting `stationaryMean k f` preserves `centeredSupNorm` under irreducible
jump rates. -/
theorem centeredSupNorm_sub_stationaryMean [Fintype K] [Nonempty K] {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) (f : K → ℝ) :
    centeredSupNorm k (fun z ↦ f z - stationaryMean k f) = centeredSupNorm k f :=
  centeredSupNorm_sub_const hk f (stationaryMean k f)

/-- Expected centered first-passage accumulation
`∫ ω, (∫ t in 0..escapeTimeReal k ({y}ᶜ) ω, (f (jumpProcess k t ω) - stationaryMean k f))`
under the path law starting at `x` until hitting `y`. -/
noncomputable def centeredFirstPassageAccum [Fintype K] [Nonempty K]
    (k : K → K → ℝ) (f : K → ℝ) (x y : K) : ℝ :=
  ∫ ω, (∫ t in (0 : ℝ)..(escapeTimeReal k ({y}ᶜ) ω),
    (f (jumpProcess k t ω) - stationaryMean k f)) ∂(jumpProcessLaw k x)

/-- Unapplied definitional expansion of `centeredFirstPassageAccum`. -/
theorem centeredFirstPassageAccum_def [Fintype K] [Nonempty K] (k : K → K → ℝ) (f : K → ℝ) :
    centeredFirstPassageAccum k f =
      fun x y : K ↦ ∫ ω, (∫ t in (0 : ℝ)..(escapeTimeReal k ({y}ᶜ) ω),
        (f (jumpProcess k t ω) - stationaryMean k f)) ∂(jumpProcessLaw k x) := by rfl

/-- Pointwise evaluation formula for `centeredFirstPassageAccum`. -/
@[simp, grind =] theorem centeredFirstPassageAccum_apply [Fintype K] [Nonempty K]
    (k : K → K → ℝ) (f : K → ℝ) (x y : K) :
    centeredFirstPassageAccum k f x y =
      ∫ ω, (∫ t in (0 : ℝ)..(escapeTimeReal k ({y}ᶜ) ω),
        (f (jumpProcess k t ω) - stationaryMean k f)) ∂(jumpProcessLaw k x) := by rfl

/-- Identification of `centeredFirstPassageAccum k f x y` with `stoppedAccumulation` on `{y}ᶜ` for
the centered observable `z ↦ f z - stationaryMean k f`. -/
theorem centeredFirstPassageAccum_eq_stoppedAccumulation [Fintype K] [Nonempty K]
    (k : K → K → ℝ) (f : K → ℝ) (x y : K) :
    centeredFirstPassageAccum k f x y =
      stoppedAccumulation k ({y}ᶜ) (fun z ↦ f z - stationaryMean k f) x := by
  rw [centeredFirstPassageAccum_apply, stoppedAccumulation_apply]
  simp only [pathAccumulation_apply]

/-- Diagonal vanishing `centeredFirstPassageAccum k f y y = 0`. -/
theorem centeredFirstPassageAccum_self [Fintype K] [Nonempty K]
    (k : K → K → ℝ) (f : K → ℝ) (y : K) :
    centeredFirstPassageAccum k f y y = 0 := by
  rw [centeredFirstPassageAccum_eq_stoppedAccumulation]
  exact stoppedAccumulation_of_notMem k _ (by simp)

/-- Adding an additive constant leaves `centeredFirstPassageAccum` invariant under irreducible jump
rates. -/
theorem centeredFirstPassageAccum_add_const [Fintype K] [Nonempty K] {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) (f : K → ℝ) (c : ℝ) (x y : K) :
    centeredFirstPassageAccum k (fun z ↦ f z + c) x y =
      centeredFirstPassageAccum k f x y := by
  have hmean : stationaryMean k (fun z ↦ f z + c) = stationaryMean k f + c := by
    change stationaryMean k (f + fun _ ↦ c) = stationaryMean k f + c
    rw [stationaryMean_add, stationaryMean_const hk]
  have hfun : (fun z ↦ (f z + c) - stationaryMean k (fun w ↦ f w + c)) =
      fun z ↦ f z - stationaryMean k f := by
    ext z; rw [hmean]; ring
  rw [centeredFirstPassageAccum_eq_stoppedAccumulation,
    centeredFirstPassageAccum_eq_stoppedAccumulation, hfun]

/-- Centering `f` by subtracting `stationaryMean k f` leaves `centeredFirstPassageAccum` invariant
under irreducible jump rates. -/
theorem centeredFirstPassageAccum_sub_stationaryMean [Fintype K] [Nonempty K] {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) (f : K → ℝ) (x y : K) :
    centeredFirstPassageAccum k (fun z ↦ f z - stationaryMean k f) x y =
      centeredFirstPassageAccum k f x y := by
  simpa [sub_eq_add_neg] using centeredFirstPassageAccum_add_const hk f (-stationaryMean k f) x y

end CenteredNormAndAccumulation

/-! ### 2. First-passage accumulation identity and symmetrized pairwise bound -/

section FirstPassageDifferenceAndBounds

variable {K : Type*} [Fintype K] [Nonempty K]

/-- Decomposition of `centeredFirstPassageAccum k f x y` into the uncentered first-passage
accumulation minus `stationaryMean k f * meanFirstPassageTime k x y`. -/
theorem centeredFirstPassageAccum_eq_stoppedAccumulation_sub {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) (f : K → ℝ) (x y : K) :
    centeredFirstPassageAccum k f x y =
      stoppedAccumulation k ({y}ᶜ) f x - stationaryMean k f * meanFirstPassageTime k x y := by
  have hfun : (fun z ↦ f z - stationaryMean k f) = f - stationaryMean k f • fun _ ↦ (1 : ℝ) := by
    ext z; simp
  rw [centeredFirstPassageAccum_eq_stoppedAccumulation, hfun,
    stoppedAccumulation_sub hk ⟨y, by simp⟩, stoppedAccumulation_smul,
    meanFirstPassageTime_eq_stoppedAccumulation_one]

/-- When `f` is centered, `centeredFirstPassageAccum k f x y` equals the stopped accumulation
`stoppedAccumulation k ({y}ᶜ) f x`. -/
theorem centeredFirstPassageAccum_eq_stoppedAccumulation_of_isCentered
    {k : K → K → ℝ} {f : K → ℝ} (hf : IsCentered k f) (x y : K) :
    centeredFirstPassageAccum k f x y = stoppedAccumulation k ({y}ᶜ) f x := by
  rw [centeredFirstPassageAccum_eq_stoppedAccumulation, hf.stationaryMean_eq_zero]
  simp

/-- Pairwise potential-difference identity in terms of `centeredFirstPassageAccum`: for any solution
`V` of `IsPoissonSolution k f V` under irreducible jump rates,
`V x - V y = centeredFirstPassageAccum k f x y`. -/
theorem IsPoissonSolution.sub_eq_centeredFirstPassageAccum {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) {f V : K → ℝ} (hV : IsPoissonSolution k f V) (x y : K) :
    V x - V y = centeredFirstPassageAccum k f x y := by
  have hf : IsCentered k f := hV.isCentered hk
  have hstop : (fun u ↦ V u - V y) = stoppedAccumulation k ({y}ᶜ) f :=
    eq_stoppedAccumulation_of_poisson hk ⟨y, by simp⟩
      (fun u _ ↦ by rw [applyGenerator_sub_const]; exact isPoissonSolution_iff.mp hV u)
      (fun u hu ↦ by
        have huy : u = y := by simpa using hu
        rw [huy, sub_self])
  rw [centeredFirstPassageAccum_eq_stoppedAccumulation_of_isCentered hf]
  exact congr_fun hstop x

/-- Pairwise potential-difference identity in terms of `stoppedAccumulation` on `{y}ᶜ` for any
Poisson solution `V`. -/
theorem IsPoissonSolution.sub_eq_stoppedAccumulation {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) {f V : K → ℝ} (hV : IsPoissonSolution k f V) (x y : K) :
    V x - V y = stoppedAccumulation k ({y}ᶜ) f x := by
  rw [hV.sub_eq_centeredFirstPassageAccum hk x y,
    centeredFirstPassageAccum_eq_stoppedAccumulation_of_isCentered (hV.isCentered hk)]

/-- Pairwise difference of `quasipotential k f` equals `stoppedAccumulation k ({y}ᶜ) f x` for
centered `f`. -/
theorem quasipotential_sub_eq_stoppedAccumulation {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) {f : K → ℝ} (hf : IsCentered k f) (x y : K) :
    quasipotential k f x - quasipotential k f y = stoppedAccumulation k ({y}ᶜ) f x :=
  (isPoissonSolution_quasipotential hk hf).sub_eq_stoppedAccumulation hk x y

/-- Pairwise difference of `quasipotential k f` equals `centeredFirstPassageAccum k f x y` for
centered `f`. -/
theorem quasipotential_sub_eq_centeredFirstPassageAccum {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) {f : K → ℝ} (hf : IsCentered k f) (x y : K) :
    quasipotential k f x - quasipotential k f y = centeredFirstPassageAccum k f x y :=
  (isPoissonSolution_quasipotential hk hf).sub_eq_centeredFirstPassageAccum hk x y

/-- Pairwise difference identity for any Poisson solution `V` associated with the centered source
`z ↦ f z - stationaryMean k f` of an arbitrary observable `f`. -/
theorem IsPoissonSolution.centered_sub_eq_centeredFirstPassageAccum {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) {f V : K → ℝ}
    (hV : IsPoissonSolution k (fun z ↦ f z - stationaryMean k f) V) (x y : K) :
    V x - V y = centeredFirstPassageAccum k f x y := by
  rw [hV.sub_eq_centeredFirstPassageAccum hk x y,
    centeredFirstPassageAccum_sub_stationaryMean hk f x y]

/-- Pairwise difference of `quasipotential k (fun z ↦ f z - stationaryMean k f)` equals
`centeredFirstPassageAccum k f x y` for any observable `f`. -/
theorem quasipotential_centered_sub_eq_centeredFirstPassageAccum {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) (f : K → ℝ) (x y : K) :
    quasipotential k (fun z ↦ f z - stationaryMean k f) x -
        quasipotential k (fun z ↦ f z - stationaryMean k f) y =
      centeredFirstPassageAccum k f x y :=
  (isPoissonSolution_quasipotential hk
    (isCentered_sub_stationaryMean hk f)).centered_sub_eq_centeredFirstPassageAccum hk x y

/-- Relaxation decomposition splitting `quasipotential k (fun z ↦ f z - stationaryMean k f) x` at
an arbitrary target state `y` into stopped accumulation, mean first-passage drift, and the
quasipotential value at `y`. -/
theorem quasipotential_centered_eq_stoppedAccumulation_sub_add {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) (f : K → ℝ) (x y : K) :
    quasipotential k (fun z ↦ f z - stationaryMean k f) x =
      stoppedAccumulation k ({y}ᶜ) f x - stationaryMean k f * meanFirstPassageTime k x y +
        quasipotential k (fun z ↦ f z - stationaryMean k f) y := by
  have hdiff := quasipotential_centered_sub_eq_centeredFirstPassageAccum hk f x y
  rw [centeredFirstPassageAccum_eq_stoppedAccumulation_sub hk f x y] at hdiff
  linarith

/-- Finite-horizon asymptotic convergence of the excess time-integral expectation to the centered
quasipotential as `t → ∞`, decomposing at any reference state `y`. -/
theorem tendsto_excess_intervalIntegral_stoppedAccumulation_add {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) (f : K → ℝ) (x y : K) :
    Tendsto
      (fun t : ℝ ↦ (∫ s in (0 : ℝ)..t, ∫ ω, f (jumpProcess k s ω) ∂(jumpProcessLaw k x)) -
        stationaryMean k f * t)
      atTop
      (nhds (stoppedAccumulation k ({y}ᶜ) f x - stationaryMean k f * meanFirstPassageTime k x y +
        quasipotential k (fun z ↦ f z - stationaryMean k f) y)) := by
  rw [← quasipotential_centered_eq_stoppedAccumulation_sub_add hk f x y]
  let fBar : K → ℝ := fun z ↦ f z - stationaryMean k f
  have hint := integrableOn_generatorSemigroup_mulVec hk (isCentered_sub_stationaryMean hk f) x
  have htend := intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hint tendsto_id
  rw [← quasipotential_apply k fBar x] at htend
  refine htend.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  dsimp only [id]
  have hcongr : ∫ s in (0 : ℝ)..t, (generatorSemigroup k s *ᵥ fBar) x =
      ∫ s in (0 : ℝ)..t,
        ((∫ ω, f (jumpProcess k s ω) ∂(jumpProcessLaw k x)) - stationaryMean k f) := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
    rw [Set.uIoc_of_le ht] at hs
    change (generatorSemigroup k s *ᵥ (f - fun _ ↦ stationaryMean k f)) x = _
    rw [Matrix.mulVec_sub, Pi.sub_apply, generatorSemigroup_mulVec_const,
      integral_jumpProcess_eq_generatorSemigroup hk (le_of_lt hs.1) f x]
  change ∫ s in (0 : ℝ)..t, (generatorSemigroup k s *ᵥ fBar) x = _
  rw [hcongr]
  have hf_cont : Continuous (fun s : ℝ ↦ (generatorSemigroup k s *ᵥ f) x) :=
    continuous_generatorSemigroup_mulVec_apply k f x
  have hf_eq : ∫ s in (0 : ℝ)..t, (∫ ω, f (jumpProcess k s ω) ∂(jumpProcessLaw k x)) =
      ∫ s in (0 : ℝ)..t, (generatorSemigroup k s *ᵥ f) x :=
    intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ by
      rw [Set.uIoc_of_le ht] at hs
      exact integral_jumpProcess_eq_generatorSemigroup hk (le_of_lt hs.1) f x)
  have hsub : ∫ s in (0 : ℝ)..t,
        ((∫ ω, f (jumpProcess k s ω) ∂(jumpProcessLaw k x)) - stationaryMean k f) =
      ∫ s in (0 : ℝ)..t, ((generatorSemigroup k s *ᵥ f) x - stationaryMean k f) :=
    intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ by
      rw [Set.uIoc_of_le ht] at hs
      rw [integral_jumpProcess_eq_generatorSemigroup hk (le_of_lt hs.1) f x])
  rw [hsub, intervalIntegral.integral_sub (hf_cont.intervalIntegrable 0 t)
    intervalIntegrable_const, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm t,
    hf_eq]

/-- Single-direction bound `|centeredFirstPassageAccum k f x y| ≤ centeredSupNorm k f *
meanFirstPassageTime k x y` under irreducible jump rates. -/
theorem abs_centeredFirstPassageAccum_le {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k)
    (f : K → ℝ) (x y : K) :
    |centeredFirstPassageAccum k f x y| ≤
      centeredSupNorm k f * meanFirstPassageTime k x y := by
  rw [centeredFirstPassageAccum_eq_stoppedAccumulation,
    meanFirstPassageTime_eq_stoppedAccumulation_one]
  exact abs_stoppedAccumulation_le hk ⟨y, by simp⟩
    (fun z _ ↦ abs_sub_stationaryMean_le_centeredSupNorm k f z) x

/-- Antisymmetry `centeredFirstPassageAccum k f x y = -centeredFirstPassageAccum k f y x` under
irreducible jump rates. -/
theorem centeredFirstPassageAccum_swap {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k)
    (f : K → ℝ) (x y : K) :
    centeredFirstPassageAccum k f x y = -centeredFirstPassageAccum k f y x := by
  rw [← quasipotential_centered_sub_eq_centeredFirstPassageAccum hk f x y,
    ← quasipotential_centered_sub_eq_centeredFirstPassageAccum hk f y x]
  ring

/-- Symmetry of `|centeredFirstPassageAccum k f x y|` under swapping `x` and `y`. -/
theorem abs_centeredFirstPassageAccum_swap {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k)
    (f : K → ℝ) (x y : K) :
    |centeredFirstPassageAccum k f x y| = |centeredFirstPassageAccum k f y x| := by
  rw [centeredFirstPassageAccum_swap hk f x y, abs_neg]

/-- Symmetrized bound on `|centeredFirstPassageAccum k f x y|` by the minimum of the forward and
backward mean first-passage times. -/
theorem abs_centeredFirstPassageAccum_le_mul_min {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k)
    (f : K → ℝ) (x y : K) :
    |centeredFirstPassageAccum k f x y| ≤
      centeredSupNorm k f *
        min (meanFirstPassageTime k x y) (meanFirstPassageTime k y x) := by
  rw [mul_min_of_nonneg _ _ (centeredSupNorm_nonneg k f)]
  refine le_min (abs_centeredFirstPassageAccum_le hk f x y) ?_
  rw [abs_centeredFirstPassageAccum_swap hk f x y]
  exact abs_centeredFirstPassageAccum_le hk f y x

/-- Symmetrized pairwise potential-difference bound for any global Poisson solution `V`:
`|V x - V y| ≤ centeredSupNorm k f * min (meanFirstPassageTime k x y) (meanFirstPassageTime k y x)`.
-/
theorem IsPoissonSolution.abs_sub_le_centeredSupNorm_mul_min {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) {f V : K → ℝ} (hV : IsPoissonSolution k f V) (x y : K) :
    |V x - V y| ≤
      centeredSupNorm k f *
        min (meanFirstPassageTime k x y) (meanFirstPassageTime k y x) := by
  rw [hV.sub_eq_centeredFirstPassageAccum hk x y]
  exact abs_centeredFirstPassageAccum_le_mul_min hk f x y

/-- Symmetrized pairwise potential-difference bound in terms of `supNorm f` for any global Poisson
solution `V`. -/
theorem IsPoissonSolution.abs_sub_le_supNorm_mul_min {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) {f V : K → ℝ} (hV : IsPoissonSolution k f V) (x y : K) :
    |V x - V y| ≤
      supNorm f * min (meanFirstPassageTime k x y) (meanFirstPassageTime k y x) := by
  rw [← centeredSupNorm_eq_supNorm_of_isCentered (hV.isCentered hk)]
  exact hV.abs_sub_le_centeredSupNorm_mul_min hk x y

/-- Symmetrized pairwise bound on `quasipotential k f` for a centered source `f`. -/
theorem abs_quasipotential_sub_le_centeredSupNorm_mul_min {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) {f : K → ℝ} (hf : IsCentered k f) (x y : K) :
    |quasipotential k f x - quasipotential k f y| ≤
      centeredSupNorm k f *
        min (meanFirstPassageTime k x y) (meanFirstPassageTime k y x) :=
  (isPoissonSolution_quasipotential hk hf).abs_sub_le_centeredSupNorm_mul_min hk x y

/-- Symmetrized pairwise bound on `quasipotential k f` in terms of `supNorm f` for centered `f`. -/
theorem abs_quasipotential_sub_le_supNorm_mul_min {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) {f : K → ℝ} (hf : IsCentered k f) (x y : K) :
    |quasipotential k f x - quasipotential k f y| ≤
      supNorm f * min (meanFirstPassageTime k x y) (meanFirstPassageTime k y x) :=
  (isPoissonSolution_quasipotential hk hf).abs_sub_le_supNorm_mul_min hk x y

/-- Symmetrized pairwise bound on `quasipotential k (fun z ↦ f z - stationaryMean k f)` for an
arbitrary uncentered observable `f`. -/
theorem abs_quasipotential_centered_sub_le_centeredSupNorm_mul_min {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) (f : K → ℝ) (x y : K) :
    |quasipotential k (fun z ↦ f z - stationaryMean k f) x -
        quasipotential k (fun z ↦ f z - stationaryMean k f) y| ≤
      centeredSupNorm k f *
        min (meanFirstPassageTime k x y) (meanFirstPassageTime k y x) := by
  rw [quasipotential_centered_sub_eq_centeredFirstPassageAccum hk f x y]
  exact abs_centeredFirstPassageAccum_le_mul_min hk f x y

end FirstPassageDifferenceAndBounds

/-! ### 3. Centered sign-change states and path oscillation bounds -/

section PathOscillationBounds

variable {K : Type*}

/-- Every observable `V` centered with respect to the stationary distribution of an irreducible
jump process attains nonpositive and nonnegative values on `K`. -/
theorem exists_nonpos_and_nonneg_of_isCentered [Fintype K] [Nonempty K] {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) {V : K → ℝ} (hV : IsCentered k V) :
    (∃ x₀ : K, V x₀ ≤ 0) ∧ (∃ x₁ : K, 0 ≤ V x₁) := by
  refine ⟨?_, ?_⟩
  · by_contra! hpos
    have hsum_pos : 0 < ∑ x ∈ Finset.univ, V x * stationaryDist k x :=
      Finset.sum_pos (fun x _ ↦ mul_pos (hpos x) (stationaryDist_pos hk x)) Finset.univ_nonempty
    linarith [hV.stationaryMean_eq_zero, stationaryMean_apply k V]
  · by_contra! hneg
    have hsum_neg : ∑ x ∈ Finset.univ, V x * stationaryDist k x < 0 :=
      Finset.sum_neg (fun x _ ↦ mul_neg_of_neg_of_pos (hneg x) (stationaryDist_pos hk x))
        Finset.univ_nonempty
    linarith [hV.stationaryMean_eq_zero, stationaryMean_apply k V]

private lemma abs_sub_le_sum_along_chain (V : K → ℝ) :
    ∀ {m : ℕ} (γ : Fin (m + 1) → K),
      |V (γ (Fin.last m)) - V (γ 0)| ≤ ∑ i : Fin m, |V (γ i.castSucc) - V (γ i.succ)|
  | 0, γ => by simp
  | m + 1, γ => by
      rw [Fin.sum_univ_castSucc]
      have ih := abs_sub_le_sum_along_chain V (fun j : Fin (m + 1) ↦ γ j.castSucc)
      have hsplit : V (γ (Fin.last (m + 1))) - V (γ 0) =
          (V (γ (Fin.last m).castSucc) - V (γ 0)) +
            (V (γ (Fin.last m).succ) - V (γ (Fin.last m).castSucc)) := by
        simp [Fin.succ_last]
      calc |V (γ (Fin.last (m + 1))) - V (γ 0)|
          ≤ |V (γ (Fin.last m).castSucc) - V (γ 0)| +
              |V (γ (Fin.last m).succ) - V (γ (Fin.last m).castSucc)| := by
              rw [hsplit]; exact abs_add_le _ _
        _ ≤ (∑ i : Fin m, |V (γ i.castSucc.castSucc) - V (γ i.succ.castSucc)|) +
              |V (γ (Fin.last m).castSucc) - V (γ (Fin.last m).succ)| := by
              rw [abs_sub_comm (V (γ (Fin.last m).succ))]
              exact add_le_add_left ih _
        _ = (∑ i : Fin m, |V (γ i.castSucc.castSucc) - V (γ i.castSucc.succ)|) +
              |V (γ (Fin.last m).castSucc) - V (γ (Fin.last m).succ)| := by
              simp_rw [Fin.succ_castSucc]

/-- Upper chain-telescoping inequality from a state `x₀` with `V x₀ ≤ 0` along any state sequence
`γ : Fin (m + 1) → K` connecting `x₀` to `x`. -/
theorem le_sum_abs_sub_along_chain_of_nonpos {V : K → ℝ} {x₀ x : K} (hx₀ : V x₀ ≤ 0)
    {m : ℕ} (γ : Fin (m + 1) → K) (h0 : γ 0 = x₀) (hm : γ (Fin.last m) = x) :
    V x ≤ V x - V x₀ ∧ V x - V x₀ ≤ ∑ i : Fin m, |V (γ i.castSucc) - V (γ i.succ)| := by
  refine ⟨by linarith, ?_⟩
  calc V x - V x₀
      ≤ |V x - V x₀| := le_abs_self _
    _ = |V (γ (Fin.last m)) - V (γ 0)| := by rw [h0, hm]
    _ ≤ ∑ i : Fin m, |V (γ i.castSucc) - V (γ i.succ)| := abs_sub_le_sum_along_chain V γ

/-- Lower chain-telescoping inequality from a state `x₁` with `0 ≤ V x₁` along any state sequence
`γ : Fin (m + 1) → K` connecting `x₁` to `x`. -/
theorem neg_sum_abs_sub_le_along_chain_of_nonneg {V : K → ℝ} {x₁ x : K} (hx₁ : 0 ≤ V x₁)
    {m : ℕ} (γ : Fin (m + 1) → K) (h0 : γ 0 = x₁) (hm : γ (Fin.last m) = x) :
    -∑ i : Fin m, |V (γ i.castSucc) - V (γ i.succ)| ≤ V x - V x₁ ∧ V x - V x₁ ≤ V x := by
  refine ⟨?_, by linarith⟩
  have habs : |V x - V x₁| ≤ ∑ i : Fin m, |V (γ i.castSucc) - V (γ i.succ)| := by
    rw [← h0, ← hm]; exact abs_sub_le_sum_along_chain V γ
  linarith [neg_le_of_abs_le habs]

/-- Upper bound on a Poisson solution `V x` along a chain from a nonpositive state `x₀` in terms of
pairwise symmetrized mean first-passage times. -/
theorem le_centeredSupNorm_mul_sum_min_along_chain_of_nonpos [Fintype K] [Nonempty K]
    {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k) {f V : K → ℝ}
    (hV : IsPoissonSolution k f V) {x₀ x : K} (hx₀ : V x₀ ≤ 0)
    {m : ℕ} (γ : Fin (m + 1) → K) (h0 : γ 0 = x₀) (hm : γ (Fin.last m) = x) :
    V x ≤ centeredSupNorm k f *
      ∑ i : Fin m, min (meanFirstPassageTime k (γ i.castSucc) (γ i.succ))
        (meanFirstPassageTime k (γ i.succ) (γ i.castSucc)) := by
  have hchain := le_sum_abs_sub_along_chain_of_nonpos hx₀ γ h0 hm
  calc V x
      ≤ ∑ i : Fin m, |V (γ i.castSucc) - V (γ i.succ)| := hchain.1.trans hchain.2
    _ ≤ ∑ i : Fin m, centeredSupNorm k f *
          min (meanFirstPassageTime k (γ i.castSucc) (γ i.succ))
            (meanFirstPassageTime k (γ i.succ) (γ i.castSucc)) :=
        Finset.sum_le_sum fun i _ ↦ hV.abs_sub_le_centeredSupNorm_mul_min hk _ _
    _ = centeredSupNorm k f *
          ∑ i : Fin m, min (meanFirstPassageTime k (γ i.castSucc) (γ i.succ))
            (meanFirstPassageTime k (γ i.succ) (γ i.castSucc)) := by
        rw [Finset.mul_sum]

/-- Lower bound on a Poisson solution `V x` along a chain from a nonnegative state `x₁` in terms of
pairwise symmetrized mean first-passage times. -/
theorem neg_centeredSupNorm_mul_sum_min_le_along_chain_of_nonneg [Fintype K] [Nonempty K]
    {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k) {f V : K → ℝ}
    (hV : IsPoissonSolution k f V) {x₁ x : K} (hx₁ : 0 ≤ V x₁)
    {m : ℕ} (γ : Fin (m + 1) → K) (h0 : γ 0 = x₁) (hm : γ (Fin.last m) = x) :
    -(centeredSupNorm k f *
      ∑ i : Fin m, min (meanFirstPassageTime k (γ i.castSucc) (γ i.succ))
        (meanFirstPassageTime k (γ i.succ) (γ i.castSucc))) ≤ V x := by
  have hchain := neg_sum_abs_sub_le_along_chain_of_nonneg hx₁ γ h0 hm
  have hsum : ∑ i : Fin m, |V (γ i.castSucc) - V (γ i.succ)| ≤
      centeredSupNorm k f *
        ∑ i : Fin m, min (meanFirstPassageTime k (γ i.castSucc) (γ i.succ))
          (meanFirstPassageTime k (γ i.succ) (γ i.castSucc)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ hV.abs_sub_le_centeredSupNorm_mul_min hk _ _
  linarith [hchain.1, hchain.2]

/-- Pointwise absolute-value bound on a Poisson solution `|V x|` via arbitrary state chains from a
nonpositive state `x₀` and a nonnegative state `x₁` to `x`. -/
theorem abs_le_centeredSupNorm_mul_sum_min_along_chains [Fintype K] [Nonempty K]
    {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k) {f V : K → ℝ}
    (hV : IsPoissonSolution k f V) {x x₀ x₁ : K} (hx₀ : V x₀ ≤ 0) (hx₁ : 0 ≤ V x₁)
    {m₀ m₁ : ℕ} (γ₀ : Fin (m₀ + 1) → K) (γ₁ : Fin (m₁ + 1) → K)
    (hγ₀_start : γ₀ 0 = x₀) (hγ₀_end : γ₀ (Fin.last m₀) = x)
    (hγ₁_start : γ₁ 0 = x₁) (hγ₁_end : γ₁ (Fin.last m₁) = x) :
    |V x| ≤ centeredSupNorm k f *
      max (∑ i : Fin m₀, min (meanFirstPassageTime k (γ₀ i.castSucc) (γ₀ i.succ))
            (meanFirstPassageTime k (γ₀ i.succ) (γ₀ i.castSucc)))
          (∑ i : Fin m₁, min (meanFirstPassageTime k (γ₁ i.castSucc) (γ₁ i.succ))
            (meanFirstPassageTime k (γ₁ i.succ) (γ₁ i.castSucc))) := by
  have hnorm : 0 ≤ centeredSupNorm k f := centeredSupNorm_nonneg k f
  have hup := le_centeredSupNorm_mul_sum_min_along_chain_of_nonpos hk hV hx₀ γ₀ hγ₀_start hγ₀_end
  have hlow :=
    neg_centeredSupNorm_mul_sum_min_le_along_chain_of_nonneg hk hV hx₁ γ₁ hγ₁_start hγ₁_end
  refine abs_le.mpr ⟨?_, ?_⟩
  · exact (neg_le_neg (mul_le_mul_of_nonneg_left (le_max_right _ _) hnorm)).trans hlow
  · exact hup.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hnorm)

/-- Existence of sign-change states `x₀, x₁` for the centered quasipotential `quasipotential k f`
such that `|quasipotential k f x|` is bounded along any chains connecting `x₀` and `x₁` to `x`. -/
theorem exists_sign_change_quasipotential_abs_le_along_chains [Fintype K] [Nonempty K]
    {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k) {f : K → ℝ} (hf : IsCentered k f) :
    ∃ x₀ x₁ : K, quasipotential k f x₀ ≤ 0 ∧ 0 ≤ quasipotential k f x₁ ∧
      ∀ (x : K) {m₀ m₁ : ℕ} (γ₀ : Fin (m₀ + 1) → K) (γ₁ : Fin (m₁ + 1) → K),
        γ₀ 0 = x₀ → γ₀ (Fin.last m₀) = x → γ₁ 0 = x₁ → γ₁ (Fin.last m₁) = x →
          |quasipotential k f x| ≤ centeredSupNorm k f *
            max (∑ i : Fin m₀, min (meanFirstPassageTime k (γ₀ i.castSucc) (γ₀ i.succ))
                  (meanFirstPassageTime k (γ₀ i.succ) (γ₀ i.castSucc)))
                (∑ i : Fin m₁, min (meanFirstPassageTime k (γ₁ i.castSucc) (γ₁ i.succ))
                  (meanFirstPassageTime k (γ₁ i.succ) (γ₁ i.castSucc))) := by
  obtain ⟨⟨x₀, hx₀⟩, ⟨x₁, hx₁⟩⟩ :=
    exists_nonpos_and_nonneg_of_isCentered hk (isCentered_quasipotential hk hf)
  exact ⟨x₀, x₁, hx₀, hx₁, fun x _ _ γ₀ γ₁ h0₀ he₀ h0₁ he₁ ↦
    abs_le_centeredSupNorm_mul_sum_min_along_chains hk (isPoissonSolution_quasipotential hk hf)
      hx₀ hx₁ γ₀ γ₁ h0₀ he₀ h0₁ he₁⟩

end PathOscillationBounds

/-! ### 4. Localized potential-perturbation representation, bounds, and optimality -/

section PotentialPerturbationBounds

variable {K : Type*} [Fintype K]

/-- If `IsPoissonSolution k f V` holds and `f x = applyGenerator k E x + h_E x` across `K`, then
the residual source `h_E` is centered with respect to `stationaryDist k`. -/
theorem isCentered_perturbation_of_decomp [Nonempty K] {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) {f V E h_E : K → ℝ}
    (hV : IsPoissonSolution k f V) (hdecomp : ∀ x : K, f x = applyGenerator k E x + h_E x) :
    IsCentered k h_E := by
  have heq : h_E = f - applyGenerator k E := by
    ext x; simp only [Pi.sub_apply]; linarith [hdecomp x]
  rw [heq]
  exact (hV.isCentered hk).sub (isCentered_applyGenerator hk E)

/-- Shifted Poisson equation `IsPoissonSolution k h_E (V + E)` when `IsPoissonSolution k f V` and
`f x = applyGenerator k E x + h_E x`. -/
theorem isPoissonSolution_add_potential {k : K → K → ℝ} {f V E h_E : K → ℝ}
    (hV : IsPoissonSolution k f V) (hdecomp : ∀ x : K, f x = applyGenerator k E x + h_E x) :
    IsPoissonSolution k h_E (V + E) := by
  rw [isPoissonSolution_iff]
  intro x
  rw [applyGenerator_add, Pi.add_apply]
  linarith [isPoissonSolution_iff.mp hV x, hdecomp x]

/-- Shifted Green-function representation over a support domain `D`: if `IsPoissonSolution k f V`,
`f x = applyGenerator k E x + h_E x`, and `h_E` vanishes outside `D`, then `V + E` equals
`-(∑ z ∈ D, stationaryDist k z * h_E z * meanFirstPassageTime k x z) + c` for a constant `c`. -/
theorem exists_const_add_potential_eq_neg_sum_domain [Nonempty K] {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) {D : Set K} [DecidablePred (· ∈ D)]
    {f V E h_E : K → ℝ} (hV : IsPoissonSolution k f V)
    (hdecomp : ∀ x : K, f x = applyGenerator k E x + h_E x)
    (hsupp : ∀ x : K, x ∉ D → h_E x = 0) :
    ∃ c : ℝ, ∀ x : K,
      V x + E x =
        -(∑ z ∈ Finset.univ.filter (· ∈ D),
            stationaryDist k z * h_E z * meanFirstPassageTime k x z) + c := by
  obtain ⟨c, hc⟩ := exists_const_poisson_eq_neg_sum_meanFirstPassageTime hk
    (isPoissonSolution_add_potential hV hdecomp)
  refine ⟨c, fun x ↦ ?_⟩
  have hsum : ∑ z : K, stationaryDist k z * h_E z * meanFirstPassageTime k x z =
      ∑ z ∈ Finset.univ.filter (· ∈ D),
        stationaryDist k z * h_E z * meanFirstPassageTime k x z := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ D)]
    have hout : ∑ z ∈ Finset.univ.filter (fun z ↦ ¬ z ∈ D),
        stationaryDist k z * h_E z * meanFirstPassageTime k x z = 0 :=
      Finset.sum_eq_zero fun z hz ↦ by
        rw [hsupp z (Finset.mem_filter.mp hz).2]; ring
    rw [hout, add_zero]
  have hcx := hc x
  simp only [Pi.add_apply] at hcx
  rw [hcx, hsum]

/-- Pairwise difference formula for `V x - V y` under the decomposition
`f x = applyGenerator k E x + h_E x` with `h_E` supported on `D`. -/
theorem IsPoissonSolution.sub_eq_neg_potential_add_sum_domain [Nonempty K] {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) {D : Set K} [DecidablePred (· ∈ D)]
    {f V E h_E : K → ℝ} (hV : IsPoissonSolution k f V)
    (hdecomp : ∀ x : K, f x = applyGenerator k E x + h_E x)
    (hsupp : ∀ x : K, x ∉ D → h_E x = 0) (x y : K) :
    V x - V y = -(E x - E y) +
      ∑ z ∈ Finset.univ.filter (· ∈ D),
        stationaryDist k z * h_E z *
          (meanFirstPassageTime k y z - meanFirstPassageTime k x z) := by
  obtain ⟨c, hc⟩ := exists_const_add_potential_eq_neg_sum_domain hk hV hdecomp hsupp
  have hdiff : (V x + E x) - (V y + E y) =
      ∑ z ∈ Finset.univ.filter (· ∈ D),
        stationaryDist k z * h_E z *
          (meanFirstPassageTime k y z - meanFirstPassageTime k x z) := by
    rw [hc x, hc y]
    have hring : (-(∑ z ∈ Finset.univ.filter (· ∈ D),
            stationaryDist k z * h_E z * meanFirstPassageTime k x z) + c) -
          (-(∑ z ∈ Finset.univ.filter (· ∈ D),
            stationaryDist k z * h_E z * meanFirstPassageTime k y z) + c) =
        (∑ z ∈ Finset.univ.filter (· ∈ D),
            stationaryDist k z * h_E z * meanFirstPassageTime k y z) -
          ∑ z ∈ Finset.univ.filter (· ∈ D),
            stationaryDist k z * h_E z * meanFirstPassageTime k x z := by ring
    rw [hring, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun z _ ↦ by ring
  linarith

/-- Localized potential-perturbation bound for any Poisson solution `V`: when
`f x = applyGenerator k E x + h_E x` and `h_E = 0` outside `D`,
`|V x - V y| ≤ |E x - E y| + supNorm h_E * ∑ z ∈ D, stationaryDist k z *
|meanFirstPassageTime k x z - meanFirstPassageTime k y z|`. -/
theorem IsPoissonSolution.abs_sub_le_abs_potential_add_sum_domain [Nonempty K] {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) {D : Set K} [DecidablePred (· ∈ D)]
    {f V E h_E : K → ℝ} (hV : IsPoissonSolution k f V)
    (hdecomp : ∀ x : K, f x = applyGenerator k E x + h_E x)
    (hsupp : ∀ x : K, x ∉ D → h_E x = 0) (x y : K) :
    |V x - V y| ≤ |E x - E y| +
      supNorm h_E * ∑ z ∈ Finset.univ.filter (· ∈ D),
        stationaryDist k z * |meanFirstPassageTime k x z - meanFirstPassageTime k y z| := by
  rw [hV.sub_eq_neg_potential_add_sum_domain hk hdecomp hsupp x y]
  calc |-(E x - E y) + ∑ z ∈ Finset.univ.filter (· ∈ D),
          stationaryDist k z * h_E z * (meanFirstPassageTime k y z - meanFirstPassageTime k x z)|
      ≤ |-(E x - E y)| + |∑ z ∈ Finset.univ.filter (· ∈ D),
          stationaryDist k z * h_E z *
            (meanFirstPassageTime k y z - meanFirstPassageTime k x z)| := abs_add_le _ _
    _ ≤ |E x - E y| + ∑ z ∈ Finset.univ.filter (· ∈ D),
          |stationaryDist k z * h_E z *
            (meanFirstPassageTime k y z - meanFirstPassageTime k x z)| := by
        rw [abs_neg]
        exact add_le_add_right (Finset.abs_sum_le_sum_abs _ _) _
    _ ≤ |E x - E y| + ∑ z ∈ Finset.univ.filter (· ∈ D),
          supNorm h_E *
            (stationaryDist k z * |meanFirstPassageTime k x z - meanFirstPassageTime k y z|) := by
        refine add_le_add_right (Finset.sum_le_sum fun z _ ↦ ?_) _
        rw [abs_mul, abs_mul, abs_of_nonneg (stationaryDist_nonneg hk z),
          abs_sub_comm (meanFirstPassageTime k y z), mul_left_comm (supNorm h_E), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (abs_le_supNorm h_E z) (stationaryDist_nonneg hk z))
          (abs_nonneg _)
    _ = |E x - E y| + supNorm h_E * ∑ z ∈ Finset.univ.filter (· ∈ D),
          stationaryDist k z * |meanFirstPassageTime k x z - meanFirstPassageTime k y z| := by
        rw [Finset.mul_sum]

/-- Localized potential-perturbation bound expressed with `centeredSupNorm k h_E` (equal to
`supNorm h_E` since `h_E` is automatically centered). -/
theorem IsPoissonSolution.abs_sub_le_abs_potential_add_centeredSupNorm_sum_domain [Nonempty K]
    {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k) {D : Set K} [DecidablePred (· ∈ D)]
    {f V E h_E : K → ℝ} (hV : IsPoissonSolution k f V)
    (hdecomp : ∀ x : K, f x = applyGenerator k E x + h_E x)
    (hsupp : ∀ x : K, x ∉ D → h_E x = 0) (x y : K) :
    |V x - V y| ≤ |E x - E y| +
      centeredSupNorm k h_E * ∑ z ∈ Finset.univ.filter (· ∈ D),
        stationaryDist k z * |meanFirstPassageTime k x z - meanFirstPassageTime k y z| := by
  rw [centeredSupNorm_eq_supNorm_of_isCentered
    (isCentered_perturbation_of_decomp hk hV hdecomp)]
  exact hV.abs_sub_le_abs_potential_add_sum_domain hk hdecomp hsupp x y

/-- Localized potential-perturbation bound specialized to `quasipotential k f` in terms of
`supNorm h_E`. -/
theorem abs_quasipotential_sub_le_abs_potential_add_sum_domain [Nonempty K] {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) {D : Set K} [DecidablePred (· ∈ D)]
    {f E h_E : K → ℝ} (hf : IsCentered k f)
    (hdecomp : ∀ x : K, f x = applyGenerator k E x + h_E x)
    (hsupp : ∀ x : K, x ∉ D → h_E x = 0) (x y : K) :
    |quasipotential k f x - quasipotential k f y| ≤ |E x - E y| +
      supNorm h_E * ∑ z ∈ Finset.univ.filter (· ∈ D),
        stationaryDist k z * |meanFirstPassageTime k x z - meanFirstPassageTime k y z| :=
  (isPoissonSolution_quasipotential hk hf).abs_sub_le_abs_potential_add_sum_domain
    hk hdecomp hsupp x y

/-- Localized potential-perturbation bound specialized to `quasipotential k f` in terms of
`centeredSupNorm k h_E`. -/
theorem abs_quasipotential_sub_le_abs_potential_add_centeredSupNorm_sum_domain [Nonempty K]
    {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k) {D : Set K} [DecidablePred (· ∈ D)]
    {f E h_E : K → ℝ} (hf : IsCentered k f)
    (hdecomp : ∀ x : K, f x = applyGenerator k E x + h_E x)
    (hsupp : ∀ x : K, x ∉ D → h_E x = 0) (x y : K) :
    |quasipotential k f x - quasipotential k f y| ≤ |E x - E y| +
      centeredSupNorm k h_E * ∑ z ∈ Finset.univ.filter (· ∈ D),
        stationaryDist k z * |meanFirstPassageTime k x z - meanFirstPassageTime k y z| :=
  (isPoissonSolution_quasipotential hk hf).abs_sub_le_abs_potential_add_centeredSupNorm_sum_domain
    hk hdecomp hsupp x y

/-- Exact potential case `f = applyGenerator k E`: `V + E` is constant across `K`. -/
theorem exists_const_add_potential_eq_of_eq_applyGenerator {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) {f V E : K → ℝ} (hV : IsPoissonSolution k f V)
    (hfE : ∀ x : K, f x = applyGenerator k E x) :
    ∃ c : ℝ, ∀ x : K, V x + E x = c := by
  have hzero : IsPoissonSolution k 0 (V + E) :=
    isPoissonSolution_add_potential hV (fun x ↦ by rw [Pi.zero_apply, add_zero]; exact hfE x)
  have hconst : IsPoissonSolution k 0 0 :=
    isPoissonSolution_iff.mpr fun x ↦ by rw [applyGenerator_zero]; simp
  obtain ⟨c, hc⟩ := hzero.sub_eq_const hk hconst
  exact ⟨c, fun x ↦ by simpa using hc x⟩

/-- Optimality of the potential-perturbation bound when `f = applyGenerator k E`: the bound holds
with equality `|V x - V y| = |E x - E y|`. -/
theorem abs_sub_eq_abs_potential_of_eq_applyGenerator {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) {f V E : K → ℝ} (hV : IsPoissonSolution k f V)
    (hfE : ∀ x : K, f x = applyGenerator k E x) (x y : K) :
    |V x - V y| = |E x - E y| := by
  obtain ⟨c, hc⟩ := exists_const_add_potential_eq_of_eq_applyGenerator hk hV hfE
  have hdiff : V x - V y = -(E x - E y) := by linarith [hc x, hc y]
  rw [hdiff, abs_neg]

/-- Exact pairwise oscillation equality for `quasipotential k (applyGenerator k E)`. -/
theorem abs_quasipotential_applyGenerator_sub_eq {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) (E : K → ℝ) (x y : K) :
    |quasipotential k (applyGenerator k E) x - quasipotential k (applyGenerator k E) y| =
      |E x - E y| := by
  have : Nonempty K := ⟨x⟩
  exact abs_sub_eq_abs_potential_of_eq_applyGenerator hk
    (isPoissonSolution_quasipotential hk (isCentered_applyGenerator hk E)) (fun _ ↦ rfl) x y

end PotentialPerturbationBounds

/-! ### 5. Intended-domain joint satisfiability witness on the non-reversible 3-state cycle -/

section Witness

private lemma meanFirstPassageTime_biasedCycleRatesFin3_to_one :
    (fun x : Fin 3 ↦ meanFirstPassageTime biasedCycleRatesFin3 x 1) = ![4 / 7, 0, 5 / 7] := by
  symm
  rw [← eq_meanFirstPassageTime_iff isIrreducibleJumpRates_biasedCycleRatesFin3 1
    ![4 / 7, 0, 5 / 7]]
  refine ⟨by norm_num, fun x hx ↦ ?_⟩
  fin_cases x
  · rw [applyGenerator_apply, Fin.sum_univ_three]
    simp [biasedCycleRatesFin3_apply]
    norm_num
  · exact absurd rfl hx
  · rw [applyGenerator_apply, Fin.sum_univ_three]
    simp [biasedCycleRatesFin3_apply]
    norm_num

private lemma meanFirstPassageTime_biasedCycleRatesFin3_to_zero :
    (fun x : Fin 3 ↦ meanFirstPassageTime biasedCycleRatesFin3 x 0) = ![0, 5 / 7, 4 / 7] := by
  symm
  rw [← eq_meanFirstPassageTime_iff isIrreducibleJumpRates_biasedCycleRatesFin3 0
    ![0, 5 / 7, 4 / 7]]
  refine ⟨by norm_num, fun x hx ↦ ?_⟩
  fin_cases x
  · exact absurd rfl hx
  · rw [applyGenerator_apply, Fin.sum_univ_three]
    simp [biasedCycleRatesFin3_apply]
    norm_num
  · rw [applyGenerator_apply, Fin.sum_univ_three]
    simp [biasedCycleRatesFin3_apply]
    norm_num

/-- Concrete intended-domain witness on the non-reversible 3-state biased cycle
`biasedCycleRatesFin3` with non-constant observable `f = ![-3, 2, 1]`, potential `E = ![1, 0, 0]`,
proper perturbation domain `D = {1, 2}`, and non-constant perturbation `h_E = ![0, 1, -1]`,
jointly verifying strict asymmetry of forward/backward mean first-passage times and the symmetrized
first-passage and localized potential-perturbation bounds. -/
theorem firstPassageBounds_witness_biasedCycleRatesFin3 :
    let k := biasedCycleRatesFin3
    let f : Fin 3 → ℝ := ![-3, 2, 1]
    let E : Fin 3 → ℝ := ![1, 0, 0]
    let h_E : Fin 3 → ℝ := ![0, 1, -1]
    let D : Set (Fin 3) := {1, 2}
    IsIrreducibleJumpRates k ∧
      ¬ ProbabilityTheory.IsReversibleMeasure (backwardGenerator k) (stationaryDist k) ∧
      IsCentered k f ∧
      (∀ x : Fin 3, f x = applyGenerator k E x + h_E x) ∧
      (∀ x : Fin 3, x ∉ D → h_E x = 0) ∧
      meanFirstPassageTime k 0 1 = 4 / 7 ∧
      meanFirstPassageTime k 1 0 = 5 / 7 ∧
      meanFirstPassageTime k 0 1 < meanFirstPassageTime k 1 0 ∧
      quasipotential k f 0 - quasipotential k f 1 = centeredFirstPassageAccum k f 0 1 ∧
      |quasipotential k f 0 - quasipotential k f 1| ≤
        centeredSupNorm k f * min (meanFirstPassageTime k 0 1) (meanFirstPassageTime k 1 0) ∧
      |quasipotential k f 0 - quasipotential k f 1| ≤ |E 0 - E 1| +
        supNorm h_E * ∑ z ∈ Finset.univ.filter (· ∈ D),
          stationaryDist k z * |meanFirstPassageTime k 0 z - meanFirstPassageTime k 1 z| := by
  dsimp only
  have hk := isIrreducibleJumpRates_biasedCycleRatesFin3
  have hf : IsCentered biasedCycleRatesFin3 ![-3, 2, 1] := by
    rw [isCentered_iff, stationaryMean_apply, stationaryDist_biasedCycleRatesFin3,
      Fin.sum_univ_three]
    norm_num
  have hdecomp : ∀ x : Fin 3,
      (![-3, 2, 1] : Fin 3 → ℝ) x =
        applyGenerator biasedCycleRatesFin3 ![1, 0, 0] x + (![0, 1, -1] : Fin 3 → ℝ) x := by
    intro x
    fin_cases x <;>
      · rw [applyGenerator_apply, Fin.sum_univ_three]
        simp [biasedCycleRatesFin3_apply]
        norm_num
  have hsupp : ∀ x : Fin 3, x ∉ ({1, 2} : Set (Fin 3)) → (![0, 1, -1] : Fin 3 → ℝ) x = 0 := by
    intro x hx
    fin_cases x
    · norm_num
    · exact absurd (by simp) hx
    · exact absurd (by simp) hx
  have hτ01 : meanFirstPassageTime biasedCycleRatesFin3 0 1 = 4 / 7 := by
    have h := congr_fun meanFirstPassageTime_biasedCycleRatesFin3_to_one 0
    simpa using h
  have hτ10 : meanFirstPassageTime biasedCycleRatesFin3 1 0 = 5 / 7 := by
    have h := congr_fun meanFirstPassageTime_biasedCycleRatesFin3_to_zero 1
    simpa using h
  exact ⟨hk, not_isReversibleMeasure_biasedCycleRatesFin3, hf, hdecomp, hsupp, hτ01, hτ10,
    by linarith, quasipotential_sub_eq_centeredFirstPassageAccum hk hf 0 1,
    abs_quasipotential_sub_le_centeredSupNorm_mul_min hk hf 0 1,
    abs_quasipotential_sub_le_abs_potential_add_sum_domain hk hf hdecomp hsupp 0 1⟩

end Witness

end Papers.arxiv_2310_19219
