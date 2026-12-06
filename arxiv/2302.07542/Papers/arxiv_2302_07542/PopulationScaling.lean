module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ingemar Kaj, Carina F. Mugal, Rebekka
   Müller, "A Wright-Fisher graph model and the impact of directional selection on genetic
   variation", arXiv:2302.07542, https://arxiv.org/abs/2302.07542. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_07542.Stationary
public import Papers.arxiv_2302_07542.SelectionSkew

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Large-Population Scaling and Stationary Distribution Approximation

This module formalizes the large-population ($x = 1/N$, $\lambda_{uv}/x = N\lambda_{uv}$)
asymptotics of Section 3.1 of Kaj, Mugal, and Müller (`arXiv:2302.07542`), building on the
scaled fixation factor $\omega_\gamma$, scaled detailed balance $\eta$, and selection skew
integral $K_\gamma$ from `SelectionSkew`, together with the finite-$x$ stationary distribution
from `Stationary`. All theorems are proved under standard Lean axioms.

## Main declarations

In `namespace Papers.arxiv_2302_07542`:
* `scaledEmbeddedGeneratorMatrix`, `isMarkovGenerator_scaledEmbeddedGeneratorMatrix`,
  `IsScaledBoundaryDetailedBalance.isReversibleMeasure_scaledEmbeddedGeneratorMatrix`,
  `IsScaledBoundaryDetailedBalance.isReversibleMeasure_exp_scaledEmbeddedGeneratorMatrix`,
  `IsScaledBoundaryDetailedBalance.isStationaryMeasure_exp_scaledEmbeddedGeneratorMatrix`:
  canonical CTMC Markov generator matrix $\mathcal{H} = (h_{uv})$ and reversible/stationary
  continuous-time semigroup $\exp(t \mathcal{H})$ for the scaled boundary chain.
* `scaledMutationRate`, `approxNorm`, `approxBoundaryProb`, `scaledInteriorKernel`,
  `approxInteriorDensity`, `approxNorm_neutral`: rescaled mutation speed $N \lambda_{uv}$ and the
  approximating stationary distribution $\mu_N$ and normalization constant $\Omega_N$.
* `tendsto_nat_mul_wfGreen_interior`, `nat_mul_integral_wfGreen_zero_sub_isBigO`,
  `nat_mul_integral_wfGreen_sub_isBigO`: pointwise interior Green asymptotic and integrated
  occupation-time expansions $N \int_0^1 G_\gamma(1/N, y)\,dy = 2(1 + \ln N + K_\gamma) +
  O(\ln N / N)$ (sharpened to $O(1/N)$ when $\gamma = 0$).
* `boundaryDetailedBalance_sub_scaled_isBigO`, `stationaryNorm_scaled_sub_approxNorm_isBigO`,
  `stationaryNorm_scaled_sub_approxNorm_neutral_isBigO`, `prop_one_boundary_approx`,
  `prop_one_interior_approx`: full Proposition 1 (`prop:statapprox`) and Remark 3
  (`rm:neutral_evolution`), proving $\eta^{1/N} = \eta + O(1/N)$,
  $\Omega'_N = \Omega_N + O(\ln N / N)$ ($O(1/N)$ under neutrality), and
  $\mu(z) = \mu_N(z) + O(1/N)$ on both boundary vertices and interior edge points.

## Source correspondence

Corresponds to `manuscript.tex` (`arXiv:2302.07542`, Section 3.1):
* Section 3.1 (lines 431, 450–459): `scaledMutationRate`, `scaledEmbeddedGeneratorMatrix`,
  `isMarkovGenerator_scaledEmbeddedGeneratorMatrix`, and the reversible/stationary CTMC semigroup
  theorems for `IsScaledBoundaryDetailedBalance`.
* Section 3.1 (Proposition 1, lines 467–569):
  `approxNorm`, `approxBoundaryProb`, `scaledInteriorKernel`, `approxInteriorDensity`,
  `tendsto_nat_mul_wfGreen_interior`, `nat_mul_integral_wfGreen_sub_isBigO`,
  `boundaryDetailedBalance_sub_scaled_isBigO`, `stationaryNorm_scaled_sub_approxNorm_isBigO`,
  `prop_one_boundary_approx`, `prop_one_interior_approx`.
* Section 3.1 (Remark 3, lines 511–529): `approxNorm_neutral`,
  `nat_mul_integral_wfGreen_zero_sub_isBigO`,
  `stationaryNorm_scaled_sub_approxNorm_neutral_isBigO`.

## Formalization Notes

None in the statements proved in this module.
-/

public section

open MeasureTheory Set Filter Topology Asymptotics
open scoped BigOperators

namespace Papers.arxiv_2302_07542

section PrivateImportedEqs

private lemma scaledEmbeddedRate_eq {V : Type*} [DecidableEq V]
    (lam gamma : V → V → ℝ) (u v : V) :
    scaledEmbeddedRate lam gamma u v =
      if u = v then 0 else lam u v * scaledFixationFactor (gamma u v) := rfl

private lemma scaledEmbeddedGenerator_eq {V : Type*} [Fintype V] [DecidableEq V]
    (lam gamma : V → V → ℝ) (u v : V) :
    scaledEmbeddedGenerator lam gamma u v =
      if u = v then -(∑ w ∈ Finset.univ.erase u, scaledEmbeddedRate lam gamma u w)
      else scaledEmbeddedRate lam gamma u v := rfl

private lemma selectionSkewIntegral_eq (gamma : ℝ) :
    selectionSkewIntegral gamma = scaledFixationFactor gamma *
      ∫ y in (0 : ℝ)..1, (-Real.log y) *
        (Real.exp (-2 * gamma * y) - Real.exp (-2 * gamma * (1 - y))) := rfl

private lemma jumpWeight_eq {V : Type*} [DecidableEq V]
    (lam : V → V → ℝ) (eta : V → ℝ) (u v : V) :
    jumpWeight lam eta u v = if u = v then 0 else eta u * lam u v := rfl

private lemma greenDensity_eq {V : Type*} [DecidableEq V]
    (lam gamma : V → V → ℝ) (eta : V → ℝ) (x : ℝ) (u v : V) (y : ℝ) :
    greenDensity lam gamma eta x u v y = jumpWeight lam eta u v * wfGreen (gamma u v) x y := rfl

private lemma stationaryNorm_eq {V : Type*} [Fintype V] [DecidableEq V]
    (lam gamma : V → V → ℝ) (eta : V → ℝ) (x : ℝ) :
    stationaryNorm lam gamma eta x = 1 + ∑ u : V, ∑ v ∈ Finset.univ.erase u,
      ∫ y in (0 : ℝ)..1, greenDensity lam gamma eta x u v y := rfl

private lemma stationaryBoundaryProb_eq {V : Type*} [Fintype V] [DecidableEq V]
    (lam gamma : V → V → ℝ) (eta : V → ℝ) (x : ℝ) (u : V) :
    stationaryBoundaryProb lam gamma eta x u = eta u / stationaryNorm lam gamma eta x := rfl

private lemma stationaryInteriorDensity_eq {V : Type*} [Fintype V] [DecidableEq V]
    (lam gamma : V → V → ℝ) (eta : V → ℝ) (x : ℝ) (u v : V) (y : ℝ) :
    stationaryInteriorDensity lam gamma eta x u v y =
      greenDensity lam gamma eta x u v y / stationaryNorm lam gamma eta x := rfl

end PrivateImportedEqs

section ScaledGeneratorSemigroup

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Matrix representation of the scaled embedded continuous-time Markov chain generator
$\mathcal{H} = (h_{uv})$ on $\mathcal{V}$. -/
@[expose] noncomputable def scaledEmbeddedGeneratorMatrix (lam gamma : V → V → ℝ) : Matrix V V ℝ :=
  Matrix.of (scaledEmbeddedGenerator lam gamma)

@[simp]
lemma scaledEmbeddedGeneratorMatrix_apply (lam gamma : V → V → ℝ) (u v : V) :
    scaledEmbeddedGeneratorMatrix lam gamma u v = scaledEmbeddedGenerator lam gamma u v := rfl

/-- For nonnegative mutation rates, the scaled embedded generator matrix $\mathcal{H}$ is a
conservative finite-state Markov generator. -/
theorem isMarkovGenerator_scaledEmbeddedGeneratorMatrix {lam gamma : V → V → ℝ}
    (hlam : ∀ u v, 0 ≤ lam u v) :
    (scaledEmbeddedGeneratorMatrix lam gamma).IsMarkovGenerator := by
  rw [Matrix.isMarkovGenerator_iff]
  refine ⟨Matrix.isMetzler_iff.mpr fun u v huv ↦ ?_, fun u ↦ ?_⟩
  · rw [scaledEmbeddedGeneratorMatrix_apply, scaledEmbeddedGenerator_eq,
      ite_eq_right_iff.mpr fun h ↦ (huv h).elim, scaledEmbeddedRate_eq,
      ite_eq_right_iff.mpr fun h ↦ (huv h).elim]
    exact mul_nonneg (hlam u v) (scaledFixationFactor_pos (gamma u v)).le
  · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u),
      scaledEmbeddedGeneratorMatrix_apply, scaledEmbeddedGenerator_eq,
      ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    have hsum : ∑ v ∈ Finset.univ.erase u, scaledEmbeddedGeneratorMatrix lam gamma u v =
        ∑ v ∈ Finset.univ.erase u, scaledEmbeddedRate lam gamma u v :=
      Finset.sum_congr rfl fun v hv ↦ by
        rw [scaledEmbeddedGeneratorMatrix_apply, scaledEmbeddedGenerator_eq,
          ite_eq_right_iff.mpr fun h ↦ ((Finset.ne_of_mem_erase hv).symm h).elim]
    rw [hsum, neg_add_cancel]

/-- Every scaled detailed-balance distribution $\eta$ is reversible for the scaled embedded
Markov generator matrix $\mathcal{H}$. -/
theorem IsScaledBoundaryDetailedBalance.isReversibleMeasure_scaledEmbeddedGeneratorMatrix
    {lam gamma : V → V → ℝ} {eta : V → ℝ}
    (h : IsScaledBoundaryDetailedBalance lam gamma eta) :
    ProbabilityTheory.IsReversibleMeasure (scaledEmbeddedGeneratorMatrix lam gamma) eta := by
  rw [ProbabilityTheory.isReversibleMeasure_iff]; intro u v
  by_cases huv : u = v
  · subst huv; rfl
  · rw [scaledEmbeddedGeneratorMatrix_apply, scaledEmbeddedGeneratorMatrix_apply,
      scaledEmbeddedGenerator_eq, scaledEmbeddedGenerator_eq,
      ite_eq_right_iff.mpr fun h' ↦ (huv h').elim,
      ite_eq_right_iff.mpr fun h' ↦ (huv h'.symm).elim,
      scaledEmbeddedRate_eq, scaledEmbeddedRate_eq,
      ite_eq_right_iff.mpr fun h' ↦ (huv h').elim,
      ite_eq_right_iff.mpr fun h' ↦ (huv h'.symm).elim]
    simpa [mul_assoc] using (h.2.2 u v huv).symm

/-- Every scaled detailed-balance distribution $\eta$ is reversible for the continuous-time
Markov semigroup $\exp(t \mathcal{H})$ at every time $t \in \mathbb{R}$. -/
theorem IsScaledBoundaryDetailedBalance.isReversibleMeasure_exp_scaledEmbeddedGeneratorMatrix
    {lam gamma : V → V → ℝ} {eta : V → ℝ}
    (h : IsScaledBoundaryDetailedBalance lam gamma eta) (t : ℝ) :
    ProbabilityTheory.IsReversibleMeasure
      (NormedSpace.exp (t • scaledEmbeddedGeneratorMatrix lam gamma)) eta :=
  Matrix.isReversibleMeasure_exp_smul h.isReversibleMeasure_scaledEmbeddedGeneratorMatrix t

/-- Every scaled detailed-balance distribution $\eta$ is stationary for the continuous-time
Markov semigroup $\exp(t \mathcal{H})$ at every time $t \in \mathbb{R}$. -/
theorem IsScaledBoundaryDetailedBalance.isStationaryMeasure_exp_scaledEmbeddedGeneratorMatrix
    {lam gamma : V → V → ℝ} (hlam : ∀ u v, 0 ≤ lam u v)
    {eta : V → ℝ} (h : IsScaledBoundaryDetailedBalance lam gamma eta) (t : ℝ) :
    ProbabilityTheory.IsStationaryMeasure
      (NormedSpace.exp (t • scaledEmbeddedGeneratorMatrix lam gamma)) eta :=
  (isMarkovGenerator_scaledEmbeddedGeneratorMatrix hlam).isStationaryMeasure_of_isReversibleMeasure
    h.isReversibleMeasure_scaledEmbeddedGeneratorMatrix t

end ScaledGeneratorSemigroup

section StationaryApproximation

/-- Rescaled mutation speed $\lambda_{uv} / x = N \lambda_{uv}$ at initial frequency $x = 1 / N$
(Section 3, line 431). -/
@[expose] def scaledMutationRate {V : Type*} (lam : V → V → ℝ) (N : ℝ) (u v : V) : ℝ :=
  N * lam u v

@[simp]
lemma scaledMutationRate_apply {V : Type*} (lam : V → V → ℝ) (N : ℝ) (u v : V) :
    scaledMutationRate lam N u v = N * lam u v := rfl

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Large-$N$ approximate normalization constant
$\Omega_N = 1 + 2 \sum_{u, v \in \mathcal{V}} \eta_u \lambda_{uv} (1 + \ln N + K_{\gamma_{uv}})$
(`eq:OmegaN`). -/
@[expose] noncomputable def approxNorm (lam gamma : V → V → ℝ) (eta : V → ℝ) (N : ℝ) : ℝ :=
  1 + 2 * ∑ u : V, ∑ v ∈ Finset.univ.erase u,
    eta u * lam u v * (1 + Real.log N + selectionSkewIntegral (gamma u v))

lemma approxNorm_def (lam gamma : V → V → ℝ) (eta : V → ℝ) (N : ℝ) :
    approxNorm lam gamma eta N =
      1 + 2 * ∑ u : V, ∑ v ∈ Finset.univ.erase u,
        eta u * lam u v * (1 + Real.log N + selectionSkewIntegral (gamma u v)) := rfl

/-- Approximate stationary boundary probability $\mu_N(u, u, 0) = \eta_u / \Omega_N$
(`prop:statapprox`, line 474). -/
@[expose] noncomputable def approxBoundaryProb (eta : V → ℝ) (OmegaN : ℝ) (u : V) : ℝ :=
  eta u / OmegaN

omit [Fintype V] [DecidableEq V] in
lemma approxBoundaryProb_def (eta : V → ℝ) (OmegaN : ℝ) (u : V) :
    approxBoundaryProb eta OmegaN u = eta u / OmegaN := rfl

/-- Scaled interior Green kernel $\frac{\omega_\gamma (1 - e^{-2\gamma(1-y)})}{2\gamma y(1-y)}$
for $\gamma \ne 0$, extended continuously at $\gamma = 0$ by $1 / y$
(`prop:statapprox`, line 482 and `rm:neutral_evolution`, line 519). -/
@[expose] noncomputable def scaledInteriorKernel (gamma y : ℝ) : ℝ :=
  if gamma = 0 then 1 / y
  else (scaledFixationFactor gamma * (1 - Real.exp (-2 * gamma * (1 - y)))) /
    (2 * gamma * y * (1 - y))

lemma scaledInteriorKernel_def (gamma y : ℝ) :
    scaledInteriorKernel gamma y =
      if gamma = 0 then 1 / y
      else (scaledFixationFactor gamma * (1 - Real.exp (-2 * gamma * (1 - y)))) /
        (2 * gamma * y * (1 - y)) := rfl

/-- Approximate stationary polymorphic density $\mu_N(u, v, y)$ for $u \ne v$ and $y \in (0, 1)$
(`prop:statapprox`, lines 480–486). -/
@[expose] noncomputable def approxInteriorDensity (lam gamma : V → V → ℝ) (eta : V → ℝ)
    (OmegaN N : ℝ) (u v : V) (y : ℝ) : ℝ :=
  if u = v then 0
  else (2 * eta u * lam u v / OmegaN) *
    (if 1 / N < y ∧ y < 1 then scaledInteriorKernel (gamma u v) y
      else if 0 < y ∧ y < 1 / N then N - scaledFixationFactor (gamma u v)
      else 0)

omit [Fintype V] in
lemma approxInteriorDensity_def (lam gamma : V → V → ℝ) (eta : V → ℝ)
    (OmegaN N : ℝ) (u v : V) (y : ℝ) :
    approxInteriorDensity lam gamma eta OmegaN N u v y =
      if u = v then 0
      else (2 * eta u * lam u v / OmegaN) *
        (if 1 / N < y ∧ y < 1 then scaledInteriorKernel (gamma u v) y
          else if 0 < y ∧ y < 1 / N then N - scaledFixationFactor (gamma u v)
          else 0) := rfl

/-- Under neutral evolution ($\gamma_{uv} = 0$ for all $u \ne v$), $\Omega_N$ simplifies to
$1 + 2(1 + \ln N) \sum_{u \in \mathcal{V}} \eta_u \lambda_u$ (`rm:neutral_evolution`, line 527). -/
theorem approxNorm_neutral (lam gamma : V → V → ℝ) (eta : V → ℝ) (N : ℝ)
    (hneut : ∀ u v, u ≠ v → gamma u v = 0) :
    approxNorm lam gamma eta N =
      1 + 2 * (1 + Real.log N) * ∑ u : V, eta u * totalMutationRate lam u := by
  rw [approxNorm_def]; simp_rw [totalMutationRate_def]; congr 1
  have hsum : (∑ u : V, ∑ v ∈ Finset.univ.erase u,
        eta u * lam u v * (1 + Real.log N + selectionSkewIntegral (gamma u v))) =
      (1 + Real.log N) * ∑ u : V, eta u * ∑ v ∈ Finset.univ.erase u, lam u v := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [hneut u v (Finset.ne_of_mem_erase hv).symm, selectionSkewIntegral_zero, add_zero]; ring
  rw [hsum]; ring

omit [Fintype V] in
/-- Under neutral evolution ($\gamma_{uv} = 0$ for all $u \ne v$), the approximate interior density
simplifies to $\frac{2\eta_u \lambda_{uv}}{\Omega_N}\{y^{-1} 1_{1/N < y < 1} +
(N - 1) 1_{0 < y < 1/N}\}$ (`rm:neutral_evolution`, line 519). -/
theorem approxInteriorDensity_neutral (lam gamma : V → V → ℝ) (eta : V → ℝ)
    (OmegaN N : ℝ) (u v : V) (y : ℝ) (hneut : ∀ a b, a ≠ b → gamma a b = 0) :
    approxInteriorDensity lam gamma eta OmegaN N u v y =
      if u = v then 0
      else (2 * eta u * lam u v / OmegaN) *
        (if 1 / N < y ∧ y < 1 then 1 / y
          else if 0 < y ∧ y < 1 / N then N - 1
          else 0) := by
  rw [approxInteriorDensity_def]
  by_cases huv : u = v
  · simp [huv]
  · simp [huv, hneut u v huv, scaledInteriorKernel_def, scaledFixationFactor_zero]

end StationaryApproximation

section GreenIntegralAsymptotics

private lemma abs_exp_sub_one_add_le {x : ℝ} (hx : x ≤ 1 / 2) :
    |Real.exp x - (1 + x)| ≤ 2 * x ^ 2 := by
  rw [abs_of_nonneg (by linarith [Real.add_one_le_exp x])]
  have h1mx : 0 < 1 - x := by linarith
  have hmul : (1 - x) * Real.exp x ≤ 1 := by
    calc (1 - x) * Real.exp x ≤ Real.exp (-x) * Real.exp x :=
          mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-x)]) (Real.exp_pos x).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have hexp_le : Real.exp x ≤ 1 / (1 - x) := (le_div_iff₀' h1mx).mpr hmul
  have hdiff : 1 / (1 - x) - (1 + x) = x ^ 2 / (1 - x) := by field_simp [h1mx.ne']; ring
  have hdiv : x ^ 2 / (1 - x) ≤ 2 * x ^ 2 := by rw [div_le_iff₀ h1mx]; nlinarith [sq_nonneg x]
  linarith

private lemma isBigO_finset_sum {ι α : Type*} {l : Filter α} {s : Finset ι}
    {f : ι → α → ℝ} {g : α → ℝ} (h : ∀ i ∈ s, f i =O[l] g) :
    (fun a ↦ ∑ i ∈ s, f i a) =O[l] g :=
  (Asymptotics.IsBigO.sum h).congr'
    (Filter.Eventually.of_forall fun _ ↦ by simp only [Finset.sum_apply]) EventuallyEq.rfl

private lemma isBigO_one_div_one :
    (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
  tendsto_one_div_atTop_nhds_zero_nat.isBigO_one ℝ

private lemma isBigO_one_div_sq_one_div :
    (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ) ^ 2) =O[atTop] (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) := by
  have h := isBigO_one_div_one.mul (Asymptotics.isBigO_refl (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) atTop)
  exact h.congr' (Filter.Eventually.of_forall fun _ ↦ by ring)
    (Filter.Eventually.of_forall fun _ ↦ one_mul _)

private lemma isBigO_one_div_log_div :
    (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) =O[atTop] (fun N : ℕ ↦ Real.log (N : ℝ) / (N : ℝ)) := by
  rw [Asymptotics.isBigO_iff]; refine ⟨1, ?_⟩
  have hlog : ∀ᶠ N : ℕ in atTop, (1 : ℝ) ≤ Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)
  filter_upwards [hlog, eventually_ge_atTop 1] with N hlogN hN
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_of_nonneg (by positivity),
    abs_of_nonneg (div_nonneg (by linarith) hNpos.le)]
  exact div_le_div_of_nonneg_right hlogN hNpos.le

private lemma isBigO_const_add_log (c d : ℝ) :
    (fun N : ℕ ↦ c + d * Real.log (N : ℝ)) =O[atTop] (fun N : ℕ ↦ Real.log (N : ℝ)) := by
  have hlog : (fun _ : ℕ ↦ c) =O[atTop] (fun N : ℕ ↦ Real.log (N : ℝ)) := by
    rw [Asymptotics.isBigO_iff]; refine ⟨|c|, ?_⟩
    filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 1)] with N (h : (1 : ℝ) ≤ Real.log (N : ℝ))
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans h)]
    exact le_mul_of_one_le_right (abs_nonneg c) h
  exact hlog.add ((Asymptotics.isBigO_refl (fun N : ℕ ↦ Real.log (N : ℝ)) atTop).const_mul_left d)

private lemma nat_mul_wfFixationProb_sub_isBigO (gamma : ℝ) :
    (fun N : ℕ ↦ (N : ℝ) * wfFixationProb gamma (1 / (N : ℝ)) - scaledFixationFactor gamma)
      =O[atTop] (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) := by
  have hmul := (Asymptotics.isBigO_refl (fun N : ℕ ↦ (N : ℝ)) atTop).mul
    (wfFixationProb_sub_scaledFixationFactor_div_isBigO gamma)
  refine hmul.congr' ?_ ?_ <;>
    filter_upwards [eventually_ge_atTop 1] with N hN <;>
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega) <;>
    field_simp [hNpos.ne']

private lemma scaledFixationFactor_mul_wfGreen_rightFactor (gamma : ℝ) {y : ℝ}
    (hy0 : 0 < y) (hy1 : y < 1) :
    scaledFixationFactor gamma *
      (2 * (wfScale gamma 1 - wfScale gamma y) * (Real.exp (2 * gamma * y) / (y * (1 - y)))) =
      2 * scaledInteriorKernel gamma y := by
  have h1y : 1 - y ≠ 0 := (sub_pos.mpr hy1).ne'
  by_cases hg : gamma = 0
  · subst hg
    simp only [scaledInteriorKernel, wfScale_zero_param, mul_zero, zero_mul, Real.exp_zero,
      scaledFixationFactor_zero, ↓reduceIte, one_mul]
    field_simp [hy0.ne', h1y]
  · simp only [scaledInteriorKernel, hg, ↓reduceIte]
    rw [wfScale_of_ne_zero hg, wfScale_of_ne_zero hg, mul_one]
    have hexp1 : Real.exp (-2 * gamma) * Real.exp (2 * gamma * y) =
        Real.exp (-2 * gamma * (1 - y)) := by rw [← Real.exp_add]; congr 1; ring
    have hexp2 : Real.exp (-2 * gamma * y) * Real.exp (2 * gamma * y) = 1 := by
      rw [← Real.exp_add]; simp
    have hnum : ((1 - Real.exp (-2 * gamma)) - (1 - Real.exp (-2 * gamma * y))) *
        Real.exp (2 * gamma * y) = 1 - Real.exp (-2 * gamma * (1 - y)) := by
      linear_combination hexp2 - hexp1
    field_simp [mul_ne_zero two_ne_zero hg, hy0.ne', h1y]
    rw [show -(2 * gamma) = -2 * gamma by ring, show -(2 * gamma * y) = -2 * gamma * y by ring,
      show -(2 * gamma * (1 - y)) = -2 * gamma * (1 - y) by ring]
    linear_combination scaledFixationFactor gamma * hnum

private lemma nat_mul_wfGreen_interior_sub_isBigO (gamma : ℝ) {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    (fun N : ℕ ↦ (N : ℝ) * wfGreen gamma (1 / (N : ℝ)) y - 2 * scaledInteriorKernel gamma y)
      =O[atTop] (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) := by
  set C : ℝ :=
    2 * (wfScale gamma 1 - wfScale gamma y) * (Real.exp (2 * gamma * y) / (y * (1 - y)))
  refine ((nat_mul_wfFixationProb_sub_isBigO gamma).const_mul_left C).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop ⌈y⁻¹⌉₊] with N hN
  have hy_inv_lt : y⁻¹ < (N : ℝ) := lt_of_le_of_lt (Nat.le_ceil y⁻¹) (Nat.cast_lt.mpr hN)
  have h1N_le : 1 / (N : ℝ) ≤ y := by
    rw [one_div]; exact ((inv_lt_comm₀ hy0 (lt_trans (inv_pos.mpr hy0) hy_inv_lt)).mp hy_inv_lt).le
  rw [wfGreen_eq_of_le h1N_le, wfSpeed_def,
    ← scaledFixationFactor_mul_wfGreen_rightFactor gamma hy0 hy1]
  dsimp only [C]; ring

/-- Large-$N$ interior Green-function asymptotic $N G_\gamma(1/N, y) \to
2 \frac{\omega_\gamma (1 - e^{-2\gamma(1-y)})}{2\gamma y(1-y)}$ for every fixed $y \in (0, 1)$
(`prop:statapprox`, line 541). -/
theorem tendsto_nat_mul_wfGreen_interior (gamma : ℝ) {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) * wfGreen gamma (1 / (N : ℝ)) y)
      atTop (𝓝 (2 * scaledInteriorKernel gamma y)) := by
  have hzero := (nat_mul_wfGreen_interior_sub_isBigO gamma hy0 hy1).trans_tendsto
    tendsto_one_div_atTop_nhds_zero_nat
  simpa using hzero.add_const (2 * scaledInteriorKernel gamma y)

private lemma integral_wfGreen_zero {x : ℝ} (hx : x ∈ Ioo 0 1) :
    (∫ y in (0 : ℝ)..1, wfGreen 0 x y) =
      2 * (1 - x) * (-Real.log (1 - x)) + 2 * x * (-Real.log x) := by
  have hint := intervalIntegrable_wfGreen 0 hx
  have hintL : IntervalIntegrable (wfGreen 0 x) volume 0 x := hint.mono_set (by
    rw [uIcc_of_le zero_le_one, uIcc_of_le hx.1.le]; exact Icc_subset_Icc_right hx.2.le)
  have hintR : IntervalIntegrable (wfGreen 0 x) volume x 1 := hint.mono_set (by
    rw [uIcc_of_le zero_le_one, uIcc_of_le hx.2.le]; exact Icc_subset_Icc_left hx.1.le)
  rw [← intervalIntegral.integral_add_adjacent_intervals hintL hintR]
  have hL : (∫ y in (0 : ℝ)..x, wfGreen 0 x y) = 2 * (1 - x) * (-Real.log (1 - x)) := by
    have hcongr : ∀ᵐ y ∂volume, y ∈ uIoc 0 x → wfGreen 0 x y = 2 * (1 - x) * (1 - y)⁻¹ := by
      filter_upwards [ae_iff.mpr (by simp : volume {y : ℝ | ¬y ≠ x} = 0)] with y hyx hy
      rw [uIoc_of_le hx.1.le] at hy
      have hy_lt : y < x := lt_of_le_of_ne hy.2 hyx
      have h1y : 1 - y ≠ 0 := (sub_pos.mpr (hy_lt.trans hx.2)).ne'
      rw [wfGreen_eq_of_gt hy_lt, wfFixationProb_zero_param, wfScale_zero_param,
        wfScale_zero_arg, sub_zero, wfSpeed_def, mul_zero, zero_mul, Real.exp_zero]
      field_simp [hy.1.ne', h1y]
    rw [intervalIntegral.integral_congr_ae hcongr, intervalIntegral.integral_const_mul]; congr 1
    have hderiv : ∀ y ∈ uIcc (0 : ℝ) x, HasDerivAt (fun t : ℝ ↦ -Real.log (1 - t)) (1 - y)⁻¹ y := by
      intro y hy; rw [uIcc_of_le hx.1.le] at hy
      have h1y : 1 - y ≠ 0 := (sub_pos.mpr (hy.2.trans_lt hx.2)).ne'
      have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) y := by
        simpa using (hasDerivAt_const y (1 : ℝ)).fun_sub (hasDerivAt_id y)
      convert (h1.log h1y).neg using 1; field_simp [h1y]
    have hcont : ContinuousOn (fun y : ℝ ↦ (1 - y)⁻¹) (uIcc 0 x) := by
      rw [uIcc_of_le hx.1.le]
      exact (continuousOn_const.sub continuousOn_id).inv₀ fun y hy ↦
        (sub_pos.mpr (hy.2.trans_lt hx.2)).ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]; simp
  have hR : (∫ y in x..1, wfGreen 0 x y) = 2 * x * (-Real.log x) := by
    have hcongr : ∀ᵐ y ∂volume, y ∈ uIoc x 1 → wfGreen 0 x y = 2 * x * y⁻¹ := by
      filter_upwards [ae_iff.mpr (by simp : volume {y : ℝ | ¬y ≠ 1} = 0)] with y hy1 hy
      rw [uIoc_of_le hx.2.le] at hy
      have h1y : 1 - y ≠ 0 := (sub_pos.mpr (lt_of_le_of_ne hy.2 hy1)).ne'
      rw [wfGreen_eq_of_le hy.1.le, wfFixationProb_zero_param, wfScale_zero_param,
        wfScale_zero_param, wfSpeed_def, mul_zero, zero_mul, Real.exp_zero]
      field_simp [(hx.1.trans hy.1).ne', h1y]
    rw [intervalIntegral.integral_congr_ae hcongr, intervalIntegral.integral_const_mul,
      integral_inv_of_pos hx.1 zero_lt_one]
    simp [Real.log_inv]
  rw [hL, hR]

/-- Sharp neutral occupation-time asymptotic
$N \int_0^1 G_0(1/N, y)\,dy = 2(1 + \ln N) + O(1/N)$ (`rm:neutral_evolution`, line 525). -/
theorem nat_mul_integral_wfGreen_zero_sub_isBigO :
    (fun N : ℕ ↦ (N : ℝ) * (∫ y in (0 : ℝ)..1, wfGreen 0 (1 / (N : ℝ)) y) -
      2 * (1 + Real.log (N : ℝ))) =O[atTop] (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) := by
  rw [Asymptotics.isBigO_iff]; refine ⟨2, ?_⟩
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  set t : ℝ := 1 / (N : ℝ)
  have ht_pos : 0 < t := one_div_pos.mpr hNpos
  have ht_le : t ≤ 1 / 2 := one_div_le_one_div_of_le zero_lt_two hN2
  have h1mt : 0 < 1 - t := by linarith
  have hlog_ge : t ≤ -Real.log (1 - t) := by linarith [Real.log_le_sub_one_of_pos h1mt]
  have hlog_le : -Real.log (1 - t) - t ≤ 2 * t ^ 2 := by
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1mt); rw [Real.log_inv] at h1
    have hdiff : (1 - t)⁻¹ - 1 - t = t ^ 2 / (1 - t) := by field_simp [h1mt.ne']; ring
    have hdiv : t ^ 2 / (1 - t) ≤ 2 * t ^ 2 := by rw [div_le_iff₀ h1mt]; nlinarith [sq_nonneg t]
    linarith
  have heq : (N : ℝ) * (∫ y in (0 : ℝ)..1, wfGreen 0 t y) - 2 * (1 + Real.log (N : ℝ)) =
      2 * ((N : ℝ) - 1) * (-Real.log (1 - t) - t) - 2 * t := by
    rw [integral_wfGreen_zero ⟨ht_pos, by linarith⟩,
      show -Real.log t = Real.log (N : ℝ) by simp [t]]
    dsimp only [t]; field_simp [hNpos.ne']; ring
  have hprod_le : 2 * ((N : ℝ) - 1) * (-Real.log (1 - t) - t) ≤ 4 * t := by
    have h1 : 2 * ((N : ℝ) - 1) * (-Real.log (1 - t) - t) ≤ 2 * (N : ℝ) * (2 * t ^ 2) :=
      (mul_le_mul_of_nonneg_right (by linarith) (by linarith)).trans
        (mul_le_mul_of_nonneg_left hlog_le (by positivity))
    have h2 : 2 * (N : ℝ) * (2 * t ^ 2) = 4 * t := by dsimp only [t]; field_simp [hNpos.ne']; ring
    linarith
  have hprod_nn : 0 ≤ 2 * ((N : ℝ) - 1) * (-Real.log (1 - t) - t) :=
    mul_nonneg (by linarith) (by linarith)
  rw [heq, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht_pos, abs_le]
  constructor <;> linarith

private lemma tendsto_id_mul_log_nhdsGT_zero :
    Tendsto (fun t : ℝ ↦ t * Real.log t) (𝓝[>] 0) (𝓝 0) := by
  simpa using tendsto_nhdsWithin_of_tendsto_nhds (Real.continuous_mul_log.tendsto 0)

private lemma continuous_div_id_ext {g g' : ℝ → ℝ} (hg0 : g 0 = 0)
    (hderiv : ∀ t, HasDerivAt g (g' t) t) :
    Continuous (fun t : ℝ ↦ if t = 0 then g' 0 else g t / t) := by
  rw [continuous_iff_continuousAt]; intro t
  by_cases ht : t = 0
  · subst ht
    have hslope : Tendsto (fun s : ℝ ↦ g s / s) (𝓝[≠] 0) (𝓝 (g' 0)) :=
      (hasDerivAt_iff_tendsto_slope.mp (hderiv 0)).congr fun s ↦ by simp [slope_def_field, hg0]
    rw [Metric.tendsto_nhdsWithin_nhds] at hslope
    rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
    obtain ⟨δ, hδ, hball⟩ := hslope ε hε
    filter_upwards [Metric.ball_mem_nhds 0 hδ] with s hs
    by_cases hs0 : s = 0
    · subst hs0; simp [hε]
    · simp only [hs0, ↓reduceIte]; exact hball (mem_compl_singleton_iff.mpr hs0) hs
  · have heq : ∀ᶠ s in 𝓝 t, (if s = 0 then g' 0 else g s / s) = g s / s := by
      filter_upwards [eventually_ne_nhds ht] with s hs; simp [hs]
    rw [ContinuousAt, tendsto_congr' heq]; simp only [ht, ↓reduceIte]
    exact (hderiv t).continuousAt.div continuousAt_id ht

private lemma integral_div_id_eq_integral_neg_log_mul_deriv {g g' : ℝ → ℝ} (hg0 : g 0 = 0)
    (hderiv : ∀ t, HasDerivAt g (g' t) t) (hg'_cont : Continuous g') :
    (∫ t in (0 : ℝ)..1, (if t = 0 then g' 0 else g t / t)) =
      ∫ t in (0 : ℝ)..1, (-Real.log t) * g' t := by
  set h : ℝ → ℝ := fun t ↦ if t = 0 then g' 0 else g t / t
  have hh_cont : Continuous h := continuous_div_id_ext hg0 hderiv
  have hint_rhs_ii : IntervalIntegrable (fun t : ℝ ↦ (-Real.log t) * g' t) volume 0 1 := by
    have hlog : IntervalIntegrable (fun t : ℝ ↦ -Real.log t) volume 0 1 :=
      intervalIntegral.intervalIntegrable_log'.neg
    simpa only [mul_comm] using hlog.continuousOn_mul hg'_cont.continuousOn
  have hint_rhs : IntegrableOn (fun t : ℝ ↦ (-Real.log t) * g' t) (uIcc (0 : ℝ) 1) volume := by
    rw [uIcc_of_le zero_le_one, integrableOn_Icc_iff_integrableOn_Ioc]; exact hint_rhs_ii.1
  have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[uIcc (0 : ℝ) 1] 0 := by
    refine nhdsWithin_le_iff.mpr ?_; change ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ uIcc (0 : ℝ) 1
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Iio_mem_nhds zero_lt_one] with t ht ht0
    rw [uIcc_of_le zero_le_one]; exact ⟨ht0.out.le, ht.out.le⟩
  have hlim_h : Tendsto (fun ε : ℝ ↦ ∫ t in ε..1, h t) (𝓝[>] 0) (𝓝 (∫ t in (0 : ℝ)..1, h t)) :=
    ((intervalIntegral.continuousOn_primitive_interval_left hh_cont.integrableOn_uIcc)
      0 left_mem_uIcc).tendsto.mono_left hle
  have hlim_rhs : Tendsto (fun ε : ℝ ↦ ∫ t in ε..1, (-Real.log t) * g' t) (𝓝[>] 0)
      (𝓝 (∫ t in (0 : ℝ)..1, (-Real.log t) * g' t)) :=
    ((intervalIntegral.continuousOn_primitive_interval_left hint_rhs)
      0 left_mem_uIcc).tendsto.mono_left hle
  have hlim_bdry : Tendsto (fun ε : ℝ ↦ -Real.log ε * g ε) (𝓝[>] 0) (𝓝 0) := by
    have hprod : Tendsto (fun ε : ℝ ↦ -(ε * Real.log ε) * h ε) (𝓝[>] 0) (𝓝 (-(0 : ℝ) * h 0)) :=
      tendsto_id_mul_log_nhdsGT_zero.neg.mul
        (tendsto_nhdsWithin_of_tendsto_nhds (hh_cont.tendsto 0))
    rw [neg_zero, zero_mul] at hprod
    refine hprod.congr' ?_; filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε0 : ε ≠ 0 := hε.out.ne'
    simp only [h, hε0, ↓reduceIte]; field_simp [hε0]
  have heq_ev : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (∫ t in ε..1, h t) - (∫ t in ε..1, (-Real.log t) * g' t) = -Real.log ε * g ε := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Iio_mem_nhds zero_lt_one] with ε hε1 hε0
    have hε_pos : 0 < ε := hε0.out
    have hFderiv : ∀ t ∈ uIcc ε 1,
        HasDerivAt (fun s : ℝ ↦ Real.log s * g s) (h t - (-Real.log t) * g' t) t := by
      intro t ht; rw [uIcc_of_le hε1.out.le] at ht
      have ht_pos : 0 < t := hε_pos.trans_le ht.1
      convert (Real.hasDerivAt_log ht_pos.ne').mul (hderiv t) using 1
      simp only [h, ht_pos.ne', ↓reduceIte]; field_simp [ht_pos.ne']; ring
    have hh_ii : IntervalIntegrable h volume ε 1 := hh_cont.intervalIntegrable ε 1
    have hr_ii : IntervalIntegrable (fun t : ℝ ↦ (-Real.log t) * g' t) volume ε 1 :=
      hint_rhs_ii.mono_set (by
        rw [uIcc_of_le zero_le_one, uIcc_of_le hε1.out.le]; exact Icc_subset_Icc_left hε_pos.le)
    rw [← intervalIntegral.integral_sub hh_ii hr_ii,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hFderiv (hh_ii.sub hr_ii)]
    simp [Real.log_one]
  linarith [tendsto_nhds_unique ((hlim_h.sub hlim_rhs).congr' heq_ev) hlim_bdry]

private lemma nat_mul_wfGreen_left_integral_sub_two_isBigO {gamma : ℝ} (hg : gamma ≠ 0) :
    (fun N : ℕ ↦ (N : ℝ) * (∫ y in (0 : ℝ)..(1 / (N : ℝ)), wfGreen gamma (1 / (N : ℝ)) y) - 2)
      =O[atTop] (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) := by
  let L : ℝ → ℝ := fun y ↦ (Real.exp (2 * gamma * y) - 1) / (gamma * y * (1 - y))
  have hL_int : (fun N : ℕ ↦ (N : ℝ) * (∫ y in (0 : ℝ)..(1 / (N : ℝ)), L y) - 2)
      =O[atTop] (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) := by
    rw [Asymptotics.isBigO_iff]; refine ⟨8 + 8 * |gamma|, ?_⟩
    filter_upwards [eventually_ge_atTop (max 2 (⌈4 * |gamma|⌉₊ + 1))] with N hN
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_trans (le_max_left _ _) hN)
    have hNpos : (0 : ℝ) < N := by linarith
    have h4g : 4 * |gamma| ≤ (N : ℝ) := (Nat.le_ceil _).trans (by
      have h1 : ⌈4 * |gamma|⌉₊ + 1 ≤ N := le_trans (le_max_right _ _) hN
      exact_mod_cast (by omega : ⌈4 * |gamma|⌉₊ ≤ N))
    set x : ℝ := 1 / (N : ℝ)
    have hx_pos : 0 < x := one_div_pos.mpr hNpos
    have hx_le : x ≤ 1 / 2 := one_div_le_one_div_of_le zero_lt_two hN2
    have hbound : ∀ y ∈ uIoc (0 : ℝ) x, ‖L y - 2‖ ≤ (8 + 8 * |gamma|) * x := by
      intro y hy; rw [uIoc_of_le hx_pos.le] at hy
      have hy_pos : 0 < y := hy.1
      have h1my_pos : 0 < 1 - y := by linarith [hy.2, hx_le]
      set u : ℝ := 2 * gamma * y
      have hu_abs : |u| ≤ 1 / 2 := by
        have h1 : 2 * |gamma| * y ≤ 2 * |gamma| * x :=
          mul_le_mul_of_nonneg_left hy.2 (by positivity)
        have h2 : 2 * |gamma| * x ≤ 1 / 2 := by
          dsimp only [x]; rw [mul_one_div, div_le_iff₀ hNpos]; linarith
        simpa [u, abs_mul, abs_two, abs_of_pos hy_pos] using h1.trans h2
      have hexp_est : |(Real.exp (2 * gamma * y) - 1) / (gamma * y) - 2| ≤ 8 * |gamma| * y := by
        have hrew : (Real.exp (2 * gamma * y) - 1) / (gamma * y) - 2 =
            (Real.exp u - (1 + u)) / (gamma * y) := by
          dsimp only [u]; field_simp [hg, hy_pos.ne']; ring
        rw [hrew, abs_div, abs_mul, abs_of_pos hy_pos]
        have hga_pos : 0 < |gamma| * y := mul_pos (abs_pos.mpr hg) hy_pos
        calc |Real.exp u - (1 + u)| / (|gamma| * y)
            ≤ (2 * u ^ 2) / (|gamma| * y) :=
              div_le_div_of_nonneg_right
                (abs_exp_sub_one_add_le ((le_abs_self u).trans hu_abs)) hga_pos.le
          _ = 8 * |gamma| * y := by
              have husq : u ^ 2 = 4 * |gamma| ^ 2 * y ^ 2 := by
                dsimp only [u]; rw [mul_pow, mul_pow, sq_abs]; ring
              rw [husq]; field_simp [(abs_pos.mpr hg).ne', hy_pos.ne']; ring
      have hq_abs : |(Real.exp (2 * gamma * y) - 1) / (gamma * y)| ≤ 4 := by
        have h1 : 8 * |gamma| * y ≤ 2 := by
          have h1a : 8 * |gamma| * y ≤ 8 * |gamma| * x :=
            mul_le_mul_of_nonneg_left hy.2 (by positivity)
          have h1b : 8 * |gamma| * x ≤ 2 := by
            dsimp only [x]; rw [mul_one_div, div_le_iff₀ hNpos]; linarith
          linarith
        have htri := abs_sub_abs_le_abs_sub ((Real.exp (2 * gamma * y) - 1) / (gamma * y)) 2
        rw [abs_two] at htri; linarith
      have hinv_est : |(1 - y)⁻¹ - 1| ≤ 2 * y := by
        rw [show (1 - y)⁻¹ - 1 = y / (1 - y) by field_simp [h1my_pos.ne']; ring,
          abs_of_nonneg (div_nonneg hy_pos.le h1my_pos.le), div_le_iff₀ h1my_pos]
        nlinarith [hy.2, hx_le]
      have hL_diff : L y - 2 = ((Real.exp (2 * gamma * y) - 1) / (gamma * y)) * ((1 - y)⁻¹ - 1) +
          ((Real.exp (2 * gamma * y) - 1) / (gamma * y) - 2) := by
        dsimp only [L]; field_simp [hg, hy_pos.ne', h1my_pos.ne']; ring
      rw [Real.norm_eq_abs, hL_diff]
      calc |((Real.exp (2 * gamma * y) - 1) / (gamma * y)) * ((1 - y)⁻¹ - 1) +
            ((Real.exp (2 * gamma * y) - 1) / (gamma * y) - 2)|
          ≤ |(Real.exp (2 * gamma * y) - 1) / (gamma * y)| * |(1 - y)⁻¹ - 1| +
              |(Real.exp (2 * gamma * y) - 1) / (gamma * y) - 2| := by
            rw [← abs_mul]; exact abs_add_le _ _
        _ ≤ 4 * (2 * y) + 8 * |gamma| * y :=
            add_le_add (mul_le_mul hq_abs hinv_est (abs_nonneg _) (by norm_num)) hexp_est
        _ ≤ (8 + 8 * |gamma|) * x := by
            rw [show 4 * (2 * y) + 8 * |gamma| * y = (8 + 8 * |gamma|) * y by ring]
            exact mul_le_mul_of_nonneg_left hy.2 (by positivity)
    have hL_ii : IntervalIntegrable L volume 0 x := by
      have hg_cont : Continuous (fun y : ℝ ↦ if y = 0 then 2 else
          (Real.exp (2 * gamma * y) - 1) / (gamma * y)) := by
        have hd : ∀ t, HasDerivAt (fun s : ℝ ↦ (Real.exp (2 * gamma * s) - 1) / gamma)
            (2 * Real.exp (2 * gamma * t)) t := fun t ↦ by
          have h1 : HasDerivAt (fun s : ℝ ↦ 2 * gamma * s) (2 * gamma) t := by
            simpa using (hasDerivAt_id t).const_mul (2 * gamma)
          convert ((h1.exp.sub_const 1).div_const gamma) using 1; field_simp [hg]
        refine (continuous_div_id_ext (by simp) hd).congr fun t ↦ ?_
        by_cases ht : t = 0
        · simp [ht]
        · simp only [ht, ↓reduceIte]; field_simp [hg, ht]
      have hdiv_cont : ContinuousOn
          (fun y : ℝ ↦ (if y = 0 then 2 else (Real.exp (2 * gamma * y) - 1) / (gamma * y)) /
            (1 - y)) (uIcc 0 x) := by
        rw [uIcc_of_le hx_pos.le]
        exact hg_cont.continuousOn.div (continuousOn_const.sub continuousOn_id) fun y hy ↦ by
          linarith [hy.2, hx_le]
      refine hdiv_cont.intervalIntegrable.congr_ae ?_
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
      refine Filter.Eventually.of_forall fun y hy ↦ ?_
      rw [uIoc_of_le hx_pos.le] at hy
      have h1my : 1 - y ≠ 0 := by linarith [hy.2, hx_le]
      simp only [L, hy.1.ne', ↓reduceIte]; field_simp [hg, hy.1.ne', h1my]
    have hsub :
        (N : ℝ) * (∫ y in (0 : ℝ)..x, L y) - 2 = (N : ℝ) * ∫ y in (0 : ℝ)..x, (L y - 2) := by
      rw [intervalIntegral.integral_sub hL_ii intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      dsimp only [x]; field_simp [hNpos.ne']
    rw [hsub, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos hNpos, abs_of_pos hx_pos]
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hx_pos] at hint_le
    calc (N : ℝ) * |∫ y in (0 : ℝ)..x, (L y - 2)|
        ≤ (N : ℝ) * ((8 + 8 * |gamma|) * x * x) := mul_le_mul_of_nonneg_left hint_le hNpos.le
      _ = (8 + 8 * |gamma|) * x := by dsimp only [x]; field_simp [hNpos.ne']
  have hq_bigO : (fun N : ℕ ↦ wfFixationProb gamma (1 / (N : ℝ)))
      =O[atTop] (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) := by
    have h1 := (wfFixationProb_sub_scaledFixationFactor_div_isBigO gamma).trans
      isBigO_one_div_sq_one_div
    have h2 : (fun N : ℕ ↦ scaledFixationFactor gamma / (N : ℝ))
        =O[atTop] (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) :=
      ((Asymptotics.isBigO_refl (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) atTop).const_mul_left
        (scaledFixationFactor gamma)).congr'
        (Filter.Eventually.of_forall fun _ ↦ by ring) EventuallyEq.rfl
    simpa using h1.add h2
  have hL_O1 : (fun N : ℕ ↦ (N : ℝ) * (∫ y in (0 : ℝ)..(1 / (N : ℝ)), L y))
      =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
    simpa using (hL_int.trans isBigO_one_div_one).add
      (Asymptotics.isBigO_const_const (2 : ℝ) one_ne_zero atTop)
  have hcomb : (fun N : ℕ ↦
      (1 - wfFixationProb gamma (1 / (N : ℝ))) *
        ((N : ℝ) * (∫ y in (0 : ℝ)..(1 / (N : ℝ)), L y)) - 2)
      =O[atTop] (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) :=
    (hL_int.add (((hq_bigO.mul hL_O1).neg_left).congr' EventuallyEq.rfl
      (Filter.Eventually.of_forall fun _ ↦ mul_one _))).congr'
      (Filter.Eventually.of_forall fun _ ↦ by ring) EventuallyEq.rfl
  refine hcomb.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  set x : ℝ := 1 / (N : ℝ)
  have hx_pos : 0 < x := one_div_pos.mpr (by linarith)
  have hx_lt1 : x < 1 := lt_of_le_of_lt (one_div_le_one_div_of_le zero_lt_two hN2) (by norm_num)
  have hcongr : ∀ᵐ y ∂volume, y ∈ uIoc 0 x →
      wfGreen gamma x y = (1 - wfFixationProb gamma x) * L y := by
    filter_upwards [ae_iff.mpr (by simp : volume {y : ℝ | ¬y ≠ x} = 0)] with y hyx hy
    rw [uIoc_of_le hx_pos.le] at hy
    have hy_lt : y < x := lt_of_le_of_ne hy.2 hyx
    have h1my : 1 - y ≠ 0 := (sub_pos.mpr (hy_lt.trans hx_lt1)).ne'
    rw [wfGreen_eq_of_gt hy_lt, wfScale_of_ne_zero hg, wfScale_zero_arg, sub_zero, wfSpeed_def]
    dsimp only [L]
    have hexp : Real.exp (-2 * gamma * y) * Real.exp (2 * gamma * y) = 1 := by
      rw [← Real.exp_add]; simp
    have hnum : (1 - Real.exp (-2 * gamma * y)) * Real.exp (2 * gamma * y) =
        Real.exp (2 * gamma * y) - 1 := by linear_combination -hexp
    field_simp [hg, hy.1.ne', h1my]
    rw [show -(2 * gamma * y) = -2 * gamma * y by ring]
    linear_combination (1 - wfFixationProb gamma x) * hnum
  rw [intervalIntegral.integral_congr_ae hcongr, intervalIntegral.integral_const_mul]; ring

/-- General large-$N$ Green occupation-time asymptotic
$N \int_0^1 G_\gamma(1/N, y)\,dy = 2(1 + \ln N + K_\gamma) + O(\ln N / N)$
(`prop:statapprox`, line 561). -/
theorem nat_mul_integral_wfGreen_sub_isBigO (gamma : ℝ) :
    (fun N : ℕ ↦ (N : ℝ) * (∫ y in (0 : ℝ)..1, wfGreen gamma (1 / (N : ℝ)) y) -
      2 * (1 + Real.log (N : ℝ) + selectionSkewIntegral gamma))
      =O[atTop] (fun N : ℕ ↦ Real.log (N : ℝ) / (N : ℝ)) := by
  by_cases hg : gamma = 0
  · subst hg
    simpa [selectionSkewIntegral_zero] using
      nat_mul_integral_wfGreen_zero_sub_isBigO.trans isBigO_one_div_log_div
  · let g₁ : ℝ → ℝ := fun t ↦ (1 - Real.exp (-2 * gamma * t)) / gamma
    let g₁' : ℝ → ℝ := fun t ↦ 2 * Real.exp (-2 * gamma * t)
    let h₁ : ℝ → ℝ := fun t ↦ if t = 0 then g₁' 0 else g₁ t / t
    let g₂ : ℝ → ℝ := fun y ↦ (Real.exp (-2 * gamma * (1 - y)) - Real.exp (-2 * gamma)) / gamma
    let g₂' : ℝ → ℝ := fun y ↦ 2 * Real.exp (-2 * gamma * (1 - y))
    let h₂ : ℝ → ℝ := fun y ↦ if y = 0 then g₂' 0 else g₂ y / y
    have hg₁_deriv : ∀ t, HasDerivAt g₁ (g₁' t) t := fun t ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ -2 * gamma * s) (-2 * gamma) t := by
        simpa using (hasDerivAt_id t).const_mul (-2 * gamma)
      convert (((hasDerivAt_const t (1 : ℝ)).sub hlin.exp).div_const gamma) using 1
      dsimp only [g₁']; field_simp [hg]; ring
    have hg₂_deriv : ∀ y, HasDerivAt g₂ (g₂' y) y := fun y ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) y := by
        simpa using (hasDerivAt_const y (1 : ℝ)).fun_sub (hasDerivAt_id y)
      have hlin : HasDerivAt (fun s : ℝ ↦ -2 * gamma * (1 - s)) (2 * gamma) y := by
        convert h1.const_mul (-2 * gamma) using 1; ring
      convert ((hlin.exp.sub_const (Real.exp (-2 * gamma))).div_const gamma) using 1
      dsimp only [g₂']; field_simp [hg]
    have hh₁_cont : Continuous h₁ := continuous_div_id_ext (by simp [g₁]) hg₁_deriv
    have hh₂_cont : Continuous h₂ := continuous_div_id_ext (by simp [g₂]) hg₂_deriv
    have hg₁'_cont : Continuous g₁' :=
      continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    have hg₂'_cont : Continuous g₂' := continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id)))
    have hK_eq : (∫ t in (0 : ℝ)..1, h₁ t) - (∫ y in (0 : ℝ)..1, h₂ y) =
        2 * (selectionSkewIntegral gamma / scaledFixationFactor gamma) := by
      rw [integral_div_id_eq_integral_neg_log_mul_deriv (by simp [g₁]) hg₁_deriv hg₁'_cont,
        integral_div_id_eq_integral_neg_log_mul_deriv (by simp [g₂]) hg₂_deriv hg₂'_cont]
      have hlog : IntervalIntegrable (fun y : ℝ ↦ -Real.log y) volume 0 1 :=
        intervalIntegral.intervalIntegrable_log'.neg
      have hi1 : IntervalIntegrable (fun y : ℝ ↦ (-Real.log y) * g₁' y) volume 0 1 := by
        simpa only [mul_comm] using hlog.continuousOn_mul hg₁'_cont.continuousOn
      have hi2 : IntervalIntegrable (fun y : ℝ ↦ (-Real.log y) * g₂' y) volume 0 1 := by
        simpa only [mul_comm] using hlog.continuousOn_mul hg₂'_cont.continuousOn
      rw [← intervalIntegral.integral_sub hi1 hi2, selectionSkewIntegral_eq,
        mul_div_cancel_left₀ _ (scaledFixationFactor_ne_zero gamma),
        ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun y _ ↦ by dsimp only [g₁', g₂']; ring
    obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hh₁_cont.continuousOn (s := Icc (0 : ℝ) 1))
    obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hh₂_cont.continuousOn (s := Icc (0 : ℝ) 1))
    set R : ℕ → ℝ := fun N ↦
      -(∫ t in (1 - 1 / (N : ℝ))..1, h₁ t) + ∫ y in (0 : ℝ)..(1 / (N : ℝ)), h₂ y
    have hR_bigO : R =O[atTop] (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) := by
      rw [Asymptotics.isBigO_iff]; refine ⟨max M₁ 0 + max M₂ 0, ?_⟩
      filter_upwards [eventually_ge_atTop 2] with N hN
      have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      set x : ℝ := 1 / (N : ℝ)
      have hx_pos : 0 < x := one_div_pos.mpr (by linarith)
      have hx_le : x ≤ 1 / 2 := one_div_le_one_div_of_le zero_lt_two hN2
      have h1 : ‖∫ t in (1 - x)..1, h₁ t‖ ≤ max M₁ 0 * x := by
        have hb := intervalIntegral.norm_integral_le_of_norm_le_const (C := max M₁ 0)
          (f := h₁) (a := 1 - x) (b := 1) fun t ht ↦ by
            rw [uIoc_of_le (by linarith)] at ht
            exact (hM₁ t ⟨by linarith [ht.1, hx_le], ht.2⟩).trans (le_max_left _ _)
        rwa [show (1 : ℝ) - (1 - x) = x by ring, abs_of_pos hx_pos] at hb
      have h2 : ‖∫ y in (0 : ℝ)..x, h₂ y‖ ≤ max M₂ 0 * x := by
        have hb := intervalIntegral.norm_integral_le_of_norm_le_const (C := max M₂ 0)
          (f := h₂) (a := 0) (b := x) fun y hy ↦ by
            rw [uIoc_of_le hx_pos.le] at hy
            exact (hM₂ y ⟨hy.1.le, by linarith [hy.2, hx_le]⟩).trans (le_max_left _ _)
        rwa [sub_zero, abs_of_pos hx_pos] at hb
      rw [show ‖(1 : ℝ) / (N : ℝ)‖ = x by rw [Real.norm_eq_abs, abs_of_pos hx_pos]]
      calc ‖R N‖ ≤ ‖-(∫ t in (1 - x)..1, h₁ t)‖ + ‖∫ y in (0 : ℝ)..x, h₂ y‖ := norm_add_le _ _
        _ = ‖∫ t in (1 - x)..1, h₁ t‖ + ‖∫ y in (0 : ℝ)..x, h₂ y‖ := by rw [norm_neg]
        _ ≤ (max M₁ 0 + max M₂ 0) * x := by linarith
    set I_R : ℕ → ℝ := fun N ↦
      (2 / scaledFixationFactor gamma) * (Real.log (N : ℝ) + selectionSkewIntegral gamma) + R N
    have hIR_eq : ∀ᶠ N : ℕ in atTop,
        (∫ y in (1 / (N : ℝ))..1, wfGreen gamma (1 / (N : ℝ)) y) =
          wfFixationProb gamma (1 / (N : ℝ)) * I_R N := by
      filter_upwards [eventually_ge_atTop 2] with N hN
      have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      set x : ℝ := 1 / (N : ℝ)
      have hx_pos : 0 < x := one_div_pos.mpr (by linarith)
      have hx_lt1 : x < 1 := lt_of_le_of_lt (one_div_le_one_div_of_le zero_lt_two hN2) (by norm_num)
      have hcongr : ∀ᵐ y ∂volume, y ∈ uIoc x 1 →
          wfGreen gamma x y = wfFixationProb gamma x *
            (h₁ (1 - y) + (((1 - Real.exp (-2 * gamma)) / gamma) * y⁻¹ - h₂ y)) := by
        filter_upwards [ae_iff.mpr (by simp : volume {y : ℝ | ¬y ≠ 1} = 0)] with y hy1 hy
        rw [uIoc_of_le hx_lt1.le] at hy
        have hy_pos : 0 < y := hx_pos.trans hy.1
        have h1my : 1 - y ≠ 0 := (sub_pos.mpr (lt_of_le_of_ne hy.2 hy1)).ne'
        rw [wfGreen_eq_of_le hy.1.le, wfScale_of_ne_zero hg, wfScale_of_ne_zero hg, mul_one,
          wfSpeed_def]
        simp only [h₁, h₂, g₁, g₂, h1my, hy_pos.ne', ↓reduceIte]
        have hexp1 : Real.exp (-2 * gamma) * Real.exp (2 * gamma * y) =
            Real.exp (-2 * gamma * (1 - y)) := by rw [← Real.exp_add]; congr 1; ring
        have hexp2 : Real.exp (-2 * gamma * y) * Real.exp (2 * gamma * y) = 1 := by
          rw [← Real.exp_add]; simp
        have hnum : ((1 - Real.exp (-2 * gamma)) - (1 - Real.exp (-2 * gamma * y))) *
            Real.exp (2 * gamma * y) = 1 - Real.exp (-2 * gamma * (1 - y)) := by
          linear_combination hexp2 - hexp1
        field_simp [hg, hy_pos.ne', h1my]
        rw [show -(2 * gamma) = -2 * gamma by ring, show -(2 * gamma * y) = -2 * gamma * y by ring,
          show -(2 * gamma * (1 - y)) = -2 * gamma * (1 - y) by ring]
        linear_combination wfFixationProb gamma x * hnum
      rw [intervalIntegral.integral_congr_ae hcongr, intervalIntegral.integral_const_mul]; congr 1
      have hi1 : IntervalIntegrable (fun y : ℝ ↦ h₁ (1 - y)) volume x 1 :=
        (hh₁_cont.comp (continuous_const.sub continuous_id)).intervalIntegrable x 1
      have hi2 : IntervalIntegrable
          (fun y : ℝ ↦ ((1 - Real.exp (-2 * gamma)) / gamma) * y⁻¹) volume x 1 :=
        (ContinuousOn.inv₀ continuousOn_id fun y hy ↦ by
          rw [uIcc_of_le hx_lt1.le] at hy
          dsimp; linarith [hy.1, hx_pos]).intervalIntegrable.const_mul _
      have hi3 : IntervalIntegrable h₂ volume x 1 := hh₂_cont.intervalIntegrable x 1
      rw [intervalIntegral.integral_add hi1 (hi2.sub hi3), intervalIntegral.integral_sub hi2 hi3]
      have heval1 : (∫ y in x..1, h₁ (1 - y)) =
          (∫ t in (0 : ℝ)..1, h₁ t) - ∫ t in (1 - x)..1, h₁ t := by
        have hcomp := intervalIntegral.integral_comp_sub_left h₁ (1 : ℝ) (a := x) (b := 1)
        rw [sub_self] at hcomp
        rw [hcomp, ← intervalIntegral.integral_add_adjacent_intervals
          (hh₁_cont.intervalIntegrable 0 (1 - x)) (hh₁_cont.intervalIntegrable (1 - x) 1)]; ring
      have heval2 : (∫ y in x..1, ((1 - Real.exp (-2 * gamma)) / gamma) * y⁻¹) =
          (2 / scaledFixationFactor gamma) * Real.log (N : ℝ) := by
        rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hx_pos zero_lt_one,
          scaledFixationFactor_of_ne_zero hg, show Real.log (1 / x) = Real.log (N : ℝ) by simp [x]]
        have hden : 1 - Real.exp (-2 * gamma) ≠ 0 := fun h0 ↦ hg (by
          linarith [Real.exp_injective (by linarith [Real.exp_zero] :
            Real.exp (-2 * gamma) = Real.exp 0)])
        field_simp [hg, hden]
      have heval3 : (∫ y in x..1, h₂ y) = (∫ y in (0 : ℝ)..1, h₂ y) - ∫ y in (0 : ℝ)..x, h₂ y := by
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hh₂_cont.intervalIntegrable 0 x) (hh₂_cont.intervalIntegrable x 1)]; ring
      rw [heval1, heval2, heval3]; dsimp only [I_R, R]; linear_combination hK_eq
    have hIR_Olog : I_R =O[atTop] (fun N : ℕ ↦ Real.log (N : ℝ)) := by
      have hR_Olog : R =O[atTop] (fun N : ℕ ↦ Real.log (N : ℝ)) := by
        refine (hR_bigO.trans isBigO_one_div_one).trans ?_
        rw [Asymptotics.isBigO_iff]; refine ⟨1, ?_⟩
        filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
          (eventually_ge_atTop 1)] with N (hlogN : (1 : ℝ) ≤ Real.log (N : ℝ))
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, one_mul,
          abs_of_nonneg (zero_le_one.trans hlogN)]
        exact hlogN
      exact ((isBigO_const_add_log ((2 / scaledFixationFactor gamma) * selectionSkewIntegral gamma)
        (2 / scaledFixationFactor gamma)).add hR_Olog).congr'
        (Filter.Eventually.of_forall fun _ ↦ by dsimp only [I_R]; ring) EventuallyEq.rfl
    have hright_bigO : (fun N : ℕ ↦
        (N : ℝ) * (∫ y in (1 / (N : ℝ))..1, wfGreen gamma (1 / (N : ℝ)) y) -
          2 * (Real.log (N : ℝ) + selectionSkewIntegral gamma))
        =O[atTop] (fun N : ℕ ↦ Real.log (N : ℝ) / (N : ℝ)) := by
      have ht1 := (hR_bigO.const_mul_left (scaledFixationFactor gamma)).trans isBigO_one_div_log_div
      have ht2 : (fun N : ℕ ↦
          ((N : ℝ) * wfFixationProb gamma (1 / (N : ℝ)) - scaledFixationFactor gamma) * I_R N)
          =O[atTop] (fun N : ℕ ↦ Real.log (N : ℝ) / (N : ℝ)) :=
        ((nat_mul_wfFixationProb_sub_isBigO gamma).mul hIR_Olog).congr' EventuallyEq.rfl
          (Filter.Eventually.of_forall fun _ ↦ by ring)
      refine (ht1.add ht2).congr' ?_ EventuallyEq.rfl
      filter_upwards [hIR_eq] with N hN
      rw [hN]; dsimp only [I_R]; field_simp [scaledFixationFactor_ne_zero gamma]; ring
    have hleft_bigO :=
      (nat_mul_wfGreen_left_integral_sub_two_isBigO hg).trans isBigO_one_div_log_div
    refine (hleft_bigO.add hright_bigO).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    set x : ℝ := 1 / (N : ℝ)
    have hx : x ∈ Ioo (0 : ℝ) 1 := ⟨one_div_pos.mpr (by linarith),
      lt_of_le_of_lt (one_div_le_one_div_of_le zero_lt_two hN2) (by norm_num)⟩
    have hint := intervalIntegrable_wfGreen gamma hx
    have hintL : IntervalIntegrable (wfGreen gamma x) volume 0 x := hint.mono_set (by
      rw [uIcc_of_le zero_le_one, uIcc_of_le hx.1.le]; exact Icc_subset_Icc_right hx.2.le)
    have hintR : IntervalIntegrable (wfGreen gamma x) volume x 1 := hint.mono_set (by
      rw [uIcc_of_le zero_le_one, uIcc_of_le hx.2.le]; exact Icc_subset_Icc_left hx.1.le)
    rw [← intervalIntegral.integral_add_adjacent_intervals hintL hintR]; ring

end GreenIntegralAsymptotics

section PropositionOneAsymptotics

variable {V : Type*} [Fintype V] [DecidableEq V]

private def walkSelectionSum {G : SimpleGraph V} (gamma : V → V → ℝ) :
    ∀ {a b : V}, G.Walk a b → ℝ
  | _, _, .nil => 0
  | a, _, .cons (v := b) _ q => gamma a b + walkSelectionSum gamma q

private lemma boundaryDetailedBalance_walk_ratio {lam gamma : V → V → ℝ}
    (hmut : IsIrreducibleReversibleMutation lam) (hanti : IsAntisymmetricSelection gamma)
    {x : ℝ} (hx : x ∈ Ioo 0 1) {etaX eta : V → ℝ}
    (hdbX : IsBoundaryDetailedBalance lam gamma x etaX)
    (hdb : IsScaledBoundaryDetailedBalance lam gamma eta)
    {a b : V} (p : (mutationSimpleGraph lam hmut.reversible).Walk a b) :
    etaX b / etaX a = (eta b / eta a) * Real.exp (-2 * walkSelectionSum gamma p * x) := by
  induction p with
  | @nil u =>
    simp [walkSelectionSum, div_self (hdbX.pos_of_irreducible hmut hx u).ne',
      div_self (hdb.pos_of_irreducible hmut u).ne']
  | @cons a b d hadj q ih =>
    have hab : a ≠ b := hadj.1
    have hlam_ba : 0 < lam b a := (hmut.reversible a b hab).mp hadj.2
    have haX_pos : 0 < etaX a := hdbX.pos_of_irreducible hmut hx a
    have hbX_pos : 0 < etaX b := hdbX.pos_of_irreducible hmut hx b
    have ha_pos : 0 < eta a := hdb.pos_of_irreducible hmut a
    have hb_pos : 0 < eta b := hdb.pos_of_irreducible hmut b
    have hq_ratio : wfFixationProb (gamma a b) x / wfFixationProb (gamma b a) x =
        Real.exp (2 * gamma a b * (1 - x)) := by rw [hanti b a]; exact wfFixationProb_div_neg hx.1
    have hstepX : etaX b / etaX a = (lam a b / lam b a) * Real.exp (2 * gamma a b * (1 - x)) := by
      have hbalX := hdbX.balance_raw hab
      rw [← hq_ratio]
      field_simp [haX_pos.ne', hlam_ba.ne', (wfFixationProb_pos hx.1).ne']; linarith
    have hstep : eta b / eta a = (lam a b / lam b a) * Real.exp (2 * gamma a b) := by
      have hrev := hdb.reverse_mul_eq hanti hab
      field_simp [ha_pos.ne', hlam_ba.ne']; linarith
    have hstep_ratio : etaX b / etaX a = (eta b / eta a) * Real.exp (-2 * gamma a b * x) := by
      rw [hstepX, hstep, mul_assoc (lam a b / lam b a), ← Real.exp_add]; congr 2; ring
    have hcomb : etaX d / etaX a = (etaX d / etaX b) * (etaX b / etaX a) := by
      field_simp [haX_pos.ne', hbX_pos.ne']
    rw [hcomb, ih, hstep_ratio, walkSelectionSum]
    have heta_comb : (eta d / eta b) * (eta b / eta a) = eta d / eta a := by
      field_simp [ha_pos.ne', hb_pos.ne']
    calc (eta d / eta b) * Real.exp (-2 * walkSelectionSum gamma q * x) *
          ((eta b / eta a) * Real.exp (-2 * gamma a b * x))
        = ((eta d / eta b) * (eta b / eta a)) *
            (Real.exp (-2 * walkSelectionSum gamma q * x) * Real.exp (-2 * gamma a b * x)) := by
          ring
      _ = (eta d / eta a) * Real.exp (-2 * (gamma a b + walkSelectionSum gamma q) * x) := by
          rw [heta_comb, ← Real.exp_add]; congr 2; ring

private lemma isBigO_exp_const_div_sub_one (c : ℝ) :
    (fun N : ℕ ↦ Real.exp (c / (N : ℝ)) - 1) =O[atTop] (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) := by
  rw [Asymptotics.isBigO_iff]; refine ⟨2 * |c|, ?_⟩
  filter_upwards [eventually_ge_atTop (⌈2 * |c|⌉₊ + 1)] with N hN
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have h2c : 2 * |c| ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈2 * |c|⌉₊ ≤ N))
  set t : ℝ := c / (N : ℝ)
  have ht_eq : |t| = |c| / (N : ℝ) := by rw [abs_div, abs_of_pos hNpos]
  have ht_abs : |t| ≤ 1 / 2 := by rw [ht_eq, div_le_iff₀ hNpos]; linarith
  have h1 := abs_exp_sub_one_add_le ((le_abs_self t).trans ht_abs)
  have htri : |Real.exp t - 1| ≤ |Real.exp t - (1 + t)| + |t| := by
    simpa [sub_add_eq_sub_sub, sub_add_cancel] using abs_add_le (Real.exp t - (1 + t)) t
  have hsq : 2 * t ^ 2 ≤ |t| := by rw [← sq_abs]; nlinarith [abs_nonneg t]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hNpos)]
  calc |Real.exp t - 1| ≤ 2 * |t| := by linarith
    _ = 2 * |c| * (1 / (N : ℝ)) := by rw [ht_eq]; ring

/-- Convergence rate $\eta_u^{1/N} = \eta_u + O(1/N)$ of the finite-$N$ boundary detailed-balance
distribution to the scaled detailed-balance distribution $\eta$ (`prop:statapprox`). -/
theorem boundaryDetailedBalance_sub_scaled_isBigO [Nonempty V] {lam gamma : V → V → ℝ}
    (hmut : IsIrreducibleReversibleMutation lam) (hanti : IsAntisymmetricSelection gamma)
    {etaN : ℕ → V → ℝ}
    (hdbN : ∀ᶠ N : ℕ in atTop, IsBoundaryDetailedBalance lam gamma (1 / (N : ℝ)) (etaN N))
    {eta : V → ℝ} (hdb : IsScaledBoundaryDetailedBalance lam gamma eta) (u : V) :
    (fun N : ℕ ↦ etaN N u - eta u) =O[atTop] (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) := by
  obtain ⟨u₀⟩ := ‹Nonempty V›
  let walkTo : ∀ v : V, (mutationSimpleGraph lam hmut.reversible).Walk u₀ v :=
    fun v ↦ Classical.choice (hmut.connected_mutationSimpleGraph u₀ v)
  let c : V → ℝ := fun v ↦ walkSelectionSum gamma (walkTo v)
  let Z : ℕ → ℝ := fun N ↦ ∑ w : V, eta w * Real.exp (-2 * c w / (N : ℝ))
  have hformula : ∀ᶠ N : ℕ in atTop, etaN N u = eta u * Real.exp (-2 * c u / (N : ℝ)) / Z N := by
    filter_upwards [hdbN, eventually_ge_atTop 2] with N hN hN2
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hx : (1 / (N : ℝ)) ∈ Ioo (0 : ℝ) 1 := ⟨one_div_pos.mpr hNpos,
      lt_of_le_of_lt (one_div_le_one_div_of_le zero_lt_two (by exact_mod_cast hN2)) (by norm_num)⟩
    have hu₀N_pos : 0 < etaN N u₀ := hN.pos_of_irreducible hmut hx u₀
    have hu₀_pos : 0 < eta u₀ := hdb.pos_of_irreducible hmut u₀
    have hrel : ∀ v : V, etaN N v =
        (etaN N u₀ / eta u₀) * (eta v * Real.exp (-2 * c v / (N : ℝ))) := fun v ↦ by
      have hr := boundaryDetailedBalance_walk_ratio hmut hanti hx hN hdb (walkTo v)
      rw [show -2 * c v * (1 / (N : ℝ)) = -2 * c v / (N : ℝ) by ring] at hr
      field_simp [hu₀N_pos.ne', hu₀_pos.ne'] at hr ⊢; linarith
    have hZ_eq : (etaN N u₀ / eta u₀) * Z N = 1 := by
      dsimp only [Z]; rw [Finset.mul_sum]
      calc ∑ w : V, (etaN N u₀ / eta u₀) * (eta w * Real.exp (-2 * c w / (N : ℝ)))
          = ∑ w : V, etaN N w := Finset.sum_congr rfl fun w _ ↦ (hrel w).symm
        _ = 1 := hN.sum_one
    have hZ_ne : Z N ≠ 0 := by intro h0; rw [h0, mul_zero] at hZ_eq; norm_num at hZ_eq
    rw [hrel u, eq_div_iff hZ_ne]
    linear_combination (eta u * Real.exp (-2 * c u / (N : ℝ))) * hZ_eq
  have hZ_sub : (fun N : ℕ ↦ Z N - 1) =O[atTop] (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) := by
    refine (isBigO_finset_sum (s := Finset.univ) fun w _ ↦
      (isBigO_exp_const_div_sub_one (-2 * c w)).const_mul_left (eta w)).congr'
        (Filter.Eventually.of_forall fun N ↦ ?_) EventuallyEq.rfl
    dsimp only [Z]; simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hdb.2.1]
  have hZ_lim : Tendsto Z atTop (𝓝 1) := by
    simpa using (hZ_sub.trans_tendsto tendsto_one_div_atTop_nhds_zero_nat).add_const 1
  have hZ_inv_O1 : (fun N : ℕ ↦ (Z N)⁻¹) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
    (hZ_lim.inv₀ one_ne_zero).isBigO_one ℝ
  have hnum := ((isBigO_exp_const_div_sub_one (-2 * c u)).const_mul_left (eta u)).sub
    (hZ_sub.const_mul_left (eta u))
  refine ((hnum.mul hZ_inv_O1).congr' EventuallyEq.rfl
    (Filter.Eventually.of_forall fun _ ↦ mul_one _)).congr' ?_ EventuallyEq.rfl
  filter_upwards [hformula, hZ_lim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))]
    with N hform hZN
  have hZ_ne : Z N ≠ 0 := (lt_trans (by norm_num) hZN).ne'
  rw [hform]; field_simp [hZ_ne]; ring

private lemma stationaryNorm_scaled_sub_approxNorm_eq (lam gamma : V → V → ℝ) (etaN eta : V → ℝ)
    (N : ℝ) :
    stationaryNorm (scaledMutationRate lam N) gamma etaN (1 / N) - approxNorm lam gamma eta N =
      ∑ u : V, ∑ v ∈ Finset.univ.erase u, lam u v *
        (etaN u * (N * ∫ y in (0 : ℝ)..1, wfGreen (gamma u v) (1 / N) y) -
          eta u * (2 * (1 + Real.log N + selectionSkewIntegral (gamma u v)))) := by
  rw [stationaryNorm_eq, approxNorm_def, Finset.mul_sum, add_sub_add_left_eq_sub,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  have huv : u ≠ v := (Finset.ne_of_mem_erase hv).symm
  rw [intervalIntegral.integral_congr (fun y _ ↦ by
    rw [greenDensity_eq, jumpWeight_eq, ite_eq_right_iff.mpr fun h ↦ (huv h).elim,
      scaledMutationRate_apply]),
    intervalIntegral.integral_const_mul]; ring

/-- Normalization constant asymptotic $\Omega'_N = \Omega_N + O(\ln N / N)$
(`prop:statapprox`, line 488). -/
theorem stationaryNorm_scaled_sub_approxNorm_isBigO [Nonempty V] {lam gamma : V → V → ℝ}
    (hmut : IsIrreducibleReversibleMutation lam) (hanti : IsAntisymmetricSelection gamma)
    {etaN : ℕ → V → ℝ}
    (hdbN : ∀ᶠ N : ℕ in atTop, IsBoundaryDetailedBalance lam gamma (1 / (N : ℝ)) (etaN N))
    {eta : V → ℝ} (hdb : IsScaledBoundaryDetailedBalance lam gamma eta) :
    (fun N : ℕ ↦ stationaryNorm (scaledMutationRate lam N) gamma (etaN N) (1 / (N : ℝ)) -
      approxNorm lam gamma eta N) =O[atTop] (fun N : ℕ ↦ Real.log (N : ℝ) / (N : ℝ)) := by
  have hsum : (fun N : ℕ ↦ ∑ u : V, ∑ v ∈ Finset.univ.erase u, lam u v *
        (etaN N u * ((N : ℝ) * ∫ y in (0 : ℝ)..1, wfGreen (gamma u v) (1 / (N : ℝ)) y) -
          eta u * (2 * (1 + Real.log (N : ℝ) + selectionSkewIntegral (gamma u v)))))
      =O[atTop] (fun N : ℕ ↦ Real.log (N : ℝ) / (N : ℝ)) := by
    refine isBigO_finset_sum fun u _ ↦ isBigO_finset_sum fun v _ ↦
      Asymptotics.IsBigO.const_mul_left ?_ (lam u v)
    have heta_O1 : (fun N : ℕ ↦ etaN N u) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
      rw [Asymptotics.isBigO_iff]; refine ⟨1, ?_⟩
      filter_upwards [hdbN] with N hN
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hN.nonneg u), abs_one, mul_one,
        ← hN.sum_one]
      exact Finset.single_le_sum (fun w _ ↦ hN.nonneg w) (Finset.mem_univ u)
    have hA_Olog : (fun N : ℕ ↦ 2 * (1 + Real.log (N : ℝ) + selectionSkewIntegral (gamma u v)))
        =O[atTop] (fun N : ℕ ↦ Real.log (N : ℝ)) :=
      (isBigO_const_add_log (2 * (1 + selectionSkewIntegral (gamma u v))) 2).congr'
        (Filter.Eventually.of_forall fun _ ↦ by ring) EventuallyEq.rfl
    have ht1 : (fun N : ℕ ↦ (etaN N u - eta u) *
        (2 * (1 + Real.log (N : ℝ) + selectionSkewIntegral (gamma u v))))
        =O[atTop] (fun N : ℕ ↦ Real.log (N : ℝ) / (N : ℝ)) :=
      ((boundaryDetailedBalance_sub_scaled_isBigO hmut hanti hdbN hdb u).mul
        hA_Olog).congr' EventuallyEq.rfl (Filter.Eventually.of_forall fun _ ↦ by ring)
    have ht2 := (heta_O1.mul (nat_mul_integral_wfGreen_sub_isBigO (gamma u v))).congr'
      EventuallyEq.rfl (Filter.Eventually.of_forall fun _ ↦ one_mul _)
    exact (ht1.add ht2).congr' (Filter.Eventually.of_forall fun _ ↦ by ring) EventuallyEq.rfl
  exact hsum.congr' (Filter.Eventually.of_forall fun N ↦
    (stationaryNorm_scaled_sub_approxNorm_eq lam gamma (etaN N) eta N).symm) EventuallyEq.rfl

/-- Sharp neutral normalization constant asymptotic $\Omega'_N = \Omega_N + O(1/N)$
(`rm:neutral_evolution`, line 525). -/
theorem stationaryNorm_scaled_sub_approxNorm_neutral_isBigO [Nonempty V] {lam gamma : V → V → ℝ}
    (hmut : IsIrreducibleReversibleMutation lam) (hneut : ∀ u v, u ≠ v → gamma u v = 0)
    {etaN : ℕ → V → ℝ}
    (hdbN : ∀ᶠ N : ℕ in atTop, IsBoundaryDetailedBalance lam gamma (1 / (N : ℝ)) (etaN N))
    {eta : V → ℝ} (hdb : IsScaledBoundaryDetailedBalance lam gamma eta) :
    (fun N : ℕ ↦ stationaryNorm (scaledMutationRate lam N) gamma (etaN N) (1 / (N : ℝ)) -
      approxNorm lam gamma eta N) =O[atTop] (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) := by
  have heta_eq : ∀ᶠ N : ℕ in atTop, etaN N = eta := by
    filter_upwards [hdbN, eventually_ge_atTop 1] with N hN hN1
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hdb_scaled : IsScaledBoundaryDetailedBalance lam gamma (etaN N) := by
      rw [IsScaledBoundaryDetailedBalance.neutral_iff hneut]
      refine ⟨hN.nonneg, hN.sum_one, fun u v huv ↦ ?_⟩
      have hbal := hN.balance_raw huv
      rw [hneut u v huv, hneut v u huv.symm, wfFixationProb_zero_param] at hbal
      exact (mul_right_cancel₀ (one_div_ne_zero hNpos.ne') hbal).symm
    exact hdb_scaled.unique_of_irreducible hmut hdb
  have hsum : (fun N : ℕ ↦ ∑ u : V, ∑ v ∈ Finset.univ.erase u,
        (lam u v * eta u) * ((N : ℝ) * (∫ y in (0 : ℝ)..1, wfGreen 0 (1 / (N : ℝ)) y) -
          2 * (1 + Real.log (N : ℝ))))
      =O[atTop] (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) :=
    isBigO_finset_sum fun u _ ↦ isBigO_finset_sum fun v _ ↦
      nat_mul_integral_wfGreen_zero_sub_isBigO.const_mul_left (lam u v * eta u)
  refine hsum.congr' ?_ EventuallyEq.rfl
  filter_upwards [heta_eq] with N hEq
  rw [stationaryNorm_scaled_sub_approxNorm_eq, hEq]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v hv ↦ ?_
  rw [hneut u v (Finset.ne_of_mem_erase hv).symm, selectionSkewIntegral_zero, add_zero]; ring

private lemma approxNorm_and_stationaryNorm_lower_bounds [Nonempty V] {lam gamma : V → V → ℝ}
    (hmut : IsIrreducibleReversibleMutation lam) (hanti : IsAntisymmetricSelection gamma)
    {etaN : ℕ → V → ℝ}
    (hdbN : ∀ᶠ N : ℕ in atTop, IsBoundaryDetailedBalance lam gamma (1 / (N : ℝ)) (etaN N))
    {eta : V → ℝ} (hdb : IsScaledBoundaryDetailedBalance lam gamma eta) :
    ∃ c : ℝ, 0 < c ∧
      (∀ᶠ N : ℕ in atTop, 1 ≤ Real.log (N : ℝ) ∧
        c * Real.log (N : ℝ) ≤ approxNorm lam gamma eta N ∧
        c * Real.log (N : ℝ) ≤
          stationaryNorm (scaledMutationRate lam N) gamma (etaN N) (1 / (N : ℝ))) := by
  set c₀ : ℝ := 2 * ∑ u : V, ∑ v ∈ Finset.univ.erase u, eta u * lam u v
  have hc₀_pos : 0 < c₀ := by
    obtain ⟨u₀⟩ := ‹Nonempty V›
    obtain ⟨v₀, huv₀, hlam₀⟩ := hmut.exists_neighbor u₀
    have hinner : 0 < ∑ v ∈ Finset.univ.erase u₀, eta u₀ * lam u₀ v :=
      Finset.sum_pos' (fun v _ ↦ mul_nonneg (hdb.1 u₀) (hmut.nonneg u₀ v))
        ⟨v₀, Finset.mem_erase.mpr ⟨huv₀.symm, Finset.mem_univ v₀⟩,
          mul_pos (hdb.pos_of_irreducible hmut u₀) hlam₀⟩
    exact mul_pos zero_lt_two (Finset.sum_pos' (fun u _ ↦ Finset.sum_nonneg fun v _ ↦
      mul_nonneg (hdb.1 u) (hmut.nonneg u v)) ⟨u₀, Finset.mem_univ u₀, hinner⟩)
  set c₁ : ℝ := 1 + 2 * ∑ u : V, ∑ v ∈ Finset.univ.erase u,
      eta u * lam u v * (1 + selectionSkewIntegral (gamma u v))
  have hdecomp : ∀ N : ℝ, approxNorm lam gamma eta N = c₀ * Real.log N + c₁ := fun N ↦ by
    rw [approxNorm_def]; dsimp only [c₀, c₁]
    have hsplit : (∑ u : V, ∑ v ∈ Finset.univ.erase u,
          eta u * lam u v * (1 + Real.log N + selectionSkewIntegral (gamma u v))) =
        (∑ u : V, ∑ v ∈ Finset.univ.erase u, eta u * lam u v) * Real.log N +
          ∑ u : V, ∑ v ∈ Finset.univ.erase u,
            eta u * lam u v * (1 + selectionSkewIntegral (gamma u v)) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsplit]; ring
  have hlog_top : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hdiff_o : Tendsto (fun N : ℕ ↦
      (stationaryNorm (scaledMutationRate lam N) gamma (etaN N) (1 / (N : ℝ)) -
        approxNorm lam gamma eta N) / Real.log (N : ℝ)) atTop (𝓝 0) := by
    have hdiv : (fun N : ℕ ↦
        (stationaryNorm (scaledMutationRate lam N) gamma (etaN N) (1 / (N : ℝ)) -
          approxNorm lam gamma eta N) / Real.log (N : ℝ))
        =O[atTop] (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) := by
      have h := (stationaryNorm_scaled_sub_approxNorm_isBigO hmut hanti hdbN hdb).mul
        (Asymptotics.isBigO_refl (fun N : ℕ ↦ (Real.log (N : ℝ))⁻¹) atTop)
      refine h.congr' (Filter.Eventually.of_forall fun _ ↦ by ring) ?_
      filter_upwards [hlog_top.eventually (eventually_ge_atTop (1 : ℝ))] with N hlogN
      field_simp [(by linarith : Real.log (N : ℝ) ≠ 0)]
    exact hdiv.trans_tendsto tendsto_one_div_atTop_nhds_zero_nat
  refine ⟨c₀ / 4, by linarith, ?_⟩
  filter_upwards [hlog_top.eventually (eventually_ge_atTop (max 1 (2 * |c₁| / c₀))),
    hdiff_o.eventually (Metric.ball_mem_nhds 0 (by linarith : (0 : ℝ) < c₀ / 4))]
    with N hlogN hdiffN
  have hlog1 : 1 ≤ Real.log (N : ℝ) := (le_max_left _ _).trans hlogN
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
  have hc1_le : |c₁| ≤ (c₀ / 2) * Real.log (N : ℝ) := by
    have h1 : 2 * |c₁| / c₀ ≤ Real.log (N : ℝ) := (le_max_right _ _).trans hlogN
    rw [div_le_iff₀ hc₀_pos] at h1; linarith
  have happrox_ge : (c₀ / 2) * Real.log (N : ℝ) ≤ approxNorm lam gamma eta N := by
    rw [hdecomp]; linarith [neg_abs_le c₁]
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hlog_pos, div_lt_iff₀ hlog_pos] at hdiffN
  exact ⟨hlog1, by nlinarith, by linarith [(abs_lt.mp hdiffN).1]⟩

private lemma inv_stationaryNorm_scaled_isBigO_one [Nonempty V] {lam gamma : V → V → ℝ}
    (hmut : IsIrreducibleReversibleMutation lam) (hanti : IsAntisymmetricSelection gamma)
    {etaN : ℕ → V → ℝ}
    (hdbN : ∀ᶠ N : ℕ in atTop, IsBoundaryDetailedBalance lam gamma (1 / (N : ℝ)) (etaN N))
    {eta : V → ℝ} (hdb : IsScaledBoundaryDetailedBalance lam gamma eta) :
    (fun N : ℕ ↦ (stationaryNorm (scaledMutationRate lam N) gamma (etaN N) (1 / (N : ℝ)))⁻¹)
      =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  obtain ⟨c, hc_pos, hev⟩ := approxNorm_and_stationaryNorm_lower_bounds hmut hanti hdbN hdb
  rw [Asymptotics.isBigO_iff]; refine ⟨c⁻¹, ?_⟩
  filter_upwards [hev] with N ⟨_, _, hΩ'⟩
  have hc_le : c ≤ stationaryNorm (scaledMutationRate lam N) gamma (etaN N) (1 / (N : ℝ)) := by
    nlinarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (lt_of_lt_of_le hc_pos hc_le)),
    abs_one, mul_one]
  exact inv_anti₀ hc_pos hc_le

private lemma inv_stationaryNorm_scaled_sub_inv_approxNorm_isBigO [Nonempty V]
    {lam gamma : V → V → ℝ}
    (hmut : IsIrreducibleReversibleMutation lam) (hanti : IsAntisymmetricSelection gamma)
    {etaN : ℕ → V → ℝ}
    (hdbN : ∀ᶠ N : ℕ in atTop, IsBoundaryDetailedBalance lam gamma (1 / (N : ℝ)) (etaN N))
    {eta : V → ℝ} (hdb : IsScaledBoundaryDetailedBalance lam gamma eta) :
    (fun N : ℕ ↦ (stationaryNorm (scaledMutationRate lam N) gamma (etaN N) (1 / (N : ℝ)))⁻¹ -
      (approxNorm lam gamma eta N)⁻¹) =O[atTop] (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) := by
  obtain ⟨c, hc_pos, hev⟩ := approxNorm_and_stationaryNorm_lower_bounds hmut hanti hdbN hdb
  have hprod_inv : (fun N : ℕ ↦
      (stationaryNorm (scaledMutationRate lam N) gamma (etaN N) (1 / (N : ℝ)) *
        approxNorm lam gamma eta N)⁻¹)
      =O[atTop] (fun N : ℕ ↦ (Real.log (N : ℝ))⁻¹) := by
    rw [Asymptotics.isBigO_iff]; refine ⟨c⁻¹ ^ 2, ?_⟩
    filter_upwards [hev] with N ⟨hlog1, hΩ, hΩ'⟩
    have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
    have hcl_pos : 0 < c * Real.log (N : ℝ) := mul_pos hc_pos hlog_pos
    have hΩ_pos : 0 < approxNorm lam gamma eta N := lt_of_lt_of_le hcl_pos hΩ
    have hΩ'_pos : 0 < stationaryNorm (scaledMutationRate lam N) gamma (etaN N) (1 / (N : ℝ)) :=
      lt_of_lt_of_le hcl_pos hΩ'
    have hprod_ge : c ^ 2 * Real.log (N : ℝ) ≤
        stationaryNorm (scaledMutationRate lam N) gamma (etaN N) (1 / (N : ℝ)) *
          approxNorm lam gamma eta N := by
      have hsq : (c * Real.log (N : ℝ)) ^ 2 ≤
          stationaryNorm (scaledMutationRate lam N) gamma (etaN N) (1 / (N : ℝ)) *
            approxNorm lam gamma eta N := by
        rw [sq]; exact mul_le_mul hΩ' hΩ hcl_pos.le hΩ'_pos.le
      nlinarith [sq_nonneg c]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (mul_pos hΩ'_pos hΩ_pos)),
      abs_of_pos (inv_pos.mpr hlog_pos)]
    calc (stationaryNorm (scaledMutationRate lam N) gamma (etaN N) (1 / (N : ℝ)) *
            approxNorm lam gamma eta N)⁻¹
        ≤ (c ^ 2 * Real.log (N : ℝ))⁻¹ :=
          inv_anti₀ (mul_pos (sq_pos_of_pos hc_pos) hlog_pos) hprod_ge
      _ = c⁻¹ ^ 2 * (Real.log (N : ℝ))⁻¹ := by rw [mul_inv, inv_pow]
  refine ((stationaryNorm_scaled_sub_approxNorm_isBigO hmut hanti hdbN hdb).neg_left.mul
    hprod_inv).congr' ?_ ?_
  · filter_upwards [hev] with N ⟨hlog1, hΩ, hΩ'⟩
    set Ω' := stationaryNorm (scaledMutationRate lam N) gamma (etaN N) (1 / (N : ℝ))
    set Ω := approxNorm lam gamma eta N
    have hcl_pos : 0 < c * Real.log (N : ℝ) := mul_pos hc_pos (by linarith)
    field_simp [(lt_of_lt_of_le hcl_pos hΩ).ne', (lt_of_lt_of_le hcl_pos hΩ').ne']; ring
  · filter_upwards [hev] with N ⟨hlog1, _, _⟩
    field_simp [(by linarith : Real.log (N : ℝ) ≠ 0)]

/-- **Proposition 1 (`prop:statapprox`), Boundary Approximation**: for every vertex
$u \in \mathcal{V}$, the exact stationary boundary probability at $x = 1/N$ with rescaled
mutation rates $N \lambda_{uv}$ satisfies $\mu(u, u, 0) = \mu_N(u, u, 0) + O(1/N)$. -/
theorem prop_one_boundary_approx [Nonempty V] {lam gamma : V → V → ℝ}
    (hmut : IsIrreducibleReversibleMutation lam) (hanti : IsAntisymmetricSelection gamma)
    {etaN : ℕ → V → ℝ}
    (hdbN : ∀ᶠ N : ℕ in atTop, IsBoundaryDetailedBalance lam gamma (1 / (N : ℝ)) (etaN N))
    {eta : V → ℝ} (hdb : IsScaledBoundaryDetailedBalance lam gamma eta) (u : V) :
    (fun N : ℕ ↦ stationaryBoundaryProb (scaledMutationRate lam N) gamma (etaN N) (1 / (N : ℝ)) u -
      approxBoundaryProb eta (approxNorm lam gamma eta N) u)
      =O[atTop] (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) := by
  have ht1 := ((boundaryDetailedBalance_sub_scaled_isBigO hmut hanti hdbN hdb u).mul
    (inv_stationaryNorm_scaled_isBigO_one hmut hanti hdbN hdb)).congr'
    EventuallyEq.rfl (Filter.Eventually.of_forall fun _ ↦ mul_one _)
  have ht2 := (inv_stationaryNorm_scaled_sub_inv_approxNorm_isBigO hmut hanti hdbN
    hdb).const_mul_left (eta u)
  refine (ht1.add ht2).congr' (Filter.Eventually.of_forall fun N ↦ ?_) EventuallyEq.rfl
  dsimp only; rw [stationaryBoundaryProb_eq, approxBoundaryProb, div_eq_mul_inv, div_eq_mul_inv]
  ring

/-- **Proposition 1 (`prop:statapprox`), Interior Density Approximation**: for every directed
edge $u \ne v$ and fixed mutant frequency $y \in (0, 1)$, the exact stationary polymorphic
density at $x = 1/N$ with rescaled mutation rates $N \lambda_{uv}$ satisfies
$\mu(u, v, y) = \mu_N(u, v, y) + O(1/N)$. -/
theorem prop_one_interior_approx [Nonempty V] {lam gamma : V → V → ℝ}
    (hmut : IsIrreducibleReversibleMutation lam) (hanti : IsAntisymmetricSelection gamma)
    {etaN : ℕ → V → ℝ}
    (hdbN : ∀ᶠ N : ℕ in atTop, IsBoundaryDetailedBalance lam gamma (1 / (N : ℝ)) (etaN N))
    {eta : V → ℝ} (hdb : IsScaledBoundaryDetailedBalance lam gamma eta)
    {u v : V} (huv : u ≠ v) {y : ℝ} (hy : y ∈ Ioo 0 1) :
    (fun N : ℕ ↦ stationaryInteriorDensity (scaledMutationRate lam N) gamma (etaN N) (1 / (N : ℝ))
      u v y - approxInteriorDensity lam gamma eta (approxNorm lam gamma eta N) N u v y)
      =O[atTop] (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) := by
  set G : ℕ → ℝ := fun N ↦ (N : ℝ) * wfGreen (gamma u v) (1 / (N : ℝ)) y
  set K : ℝ := 2 * scaledInteriorKernel (gamma u v) y
  set invΩ' : ℕ → ℝ := fun N ↦
    (stationaryNorm (scaledMutationRate lam N) gamma (etaN N) (1 / (N : ℝ)))⁻¹
  set invΩ : ℕ → ℝ := fun N ↦ (approxNorm lam gamma eta N)⁻¹
  have hG_diff : (fun N : ℕ ↦ G N - K) =O[atTop] (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) :=
    nat_mul_wfGreen_interior_sub_isBigO (gamma u v) hy.1 hy.2
  have hG_O1 : G =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
    simpa using (hG_diff.trans isBigO_one_div_one).add
      (Asymptotics.isBigO_const_const K one_ne_zero atTop)
  have hinvΩ'_O1 : invΩ' =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
    inv_stationaryNorm_scaled_isBigO_one hmut hanti hdbN hdb
  have ht1 := ((boundaryDetailedBalance_sub_scaled_isBigO hmut hanti hdbN hdb u).mul
    ((hG_O1.mul hinvΩ'_O1).congr' EventuallyEq.rfl
      (Filter.Eventually.of_forall fun _ ↦ mul_one _))).congr'
    EventuallyEq.rfl (Filter.Eventually.of_forall fun _ ↦ mul_one _)
  have ht2 := ((hG_diff.mul hinvΩ'_O1).congr' EventuallyEq.rfl
    (Filter.Eventually.of_forall fun _ ↦ mul_one _)).const_mul_left (eta u)
  have ht3 := (inv_stationaryNorm_scaled_sub_inv_approxNorm_isBigO hmut hanti hdbN
    hdb).const_mul_left (eta u * K)
  refine (((ht1.add ht2).add ht3).const_mul_left (lam u v)).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop ⌈y⁻¹⌉₊] with N hN
  have hy_inv_lt : y⁻¹ < (N : ℝ) := lt_of_le_of_lt (Nat.le_ceil y⁻¹) (Nat.cast_lt.mpr hN)
  have h1N_lt : 1 / (N : ℝ) < y := by
    rw [one_div]; exact (inv_lt_comm₀ hy.1 (lt_trans (inv_pos.mpr hy.1) hy_inv_lt)).mp hy_inv_lt
  rw [stationaryInteriorDensity_eq, greenDensity_eq, jumpWeight_eq,
    ite_eq_right_iff.mpr fun h ↦ (huv h).elim, scaledMutationRate_apply,
    approxInteriorDensity_def, ite_eq_right_iff.mpr fun h ↦ (huv h).elim,
    ite_eq_left_iff.mpr fun h ↦ (h ⟨h1N_lt, hy.2⟩).elim]
  dsimp only [G, K, invΩ', invΩ]; simp only [div_eq_mul_inv]; ring

end PropositionOneAsymptotics

end Papers.arxiv_2302_07542
