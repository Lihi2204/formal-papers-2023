module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meera Pai, Nikhil Karamchandani,
   Jayakrishnan Nair, "Fixed confidence community mode estimation", arXiv:2309.12687v1,
   https://arxiv.org/abs/2309.12687. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Probability.Process.HittingTime
public import Papers.arxiv_2309_12687.Model
public import TauCeti.Probability.Distributions.Dirichlet.Basic

import Mathlib.Analysis.MeanInequalities
import TauCeti.Probability.Distributions.Dirichlet.MixedMoments

/-!
# No Identity Mode Estimation (NI-ME) Algorithm and Soundness

This module formalizes Sections 3.1–3.2 of Pai–Karamchandani–Nair (`arXiv:2309.12687v1`), defining
the multinomial beta function (`multinomialBeta`), the uniform Dirichlet prior
(`dirichletUniformPrior`), the multinomial sample likelihood (`nimeLikelihood`), the constrained
maximum likelihood (`nimeMaxAltLikelihood`), the generalized likelihood ratio statistics
`nimeZab` and `nimeZ`, the sequential stopping rule (`nimeStop`, `nimeEst`, `nimeAlg`), and the
`δ`-PC soundness theorem (`thm_correctness_identityless`).

## Main declarations

- `multinomialBeta`, `multinomialBeta_nat_add_one`, `multinomialBeta_ones`.
- `dirichletUniformPrior`, `instIsProbabilityMeasure_dirichletUniformPrior`.
- `nimeLikelihood`, `identitylessMeasure_prefix_singleton`,
  `expected_nimeLikelihood_dirichletUniform`.
- `nimeMaxAltLikelihood`, `nimeZab`, `nimeZFormula`, `nimeZ`.
- `simple_Zabt_iless`, `lemma_Z`.
- `nimeBeta`, `nimeStop`, `nimeEst`, `nimeAlg`, `thm_correctness_identityless`.

## Source correspondence

From `revised_identityless.tex` and
`revised_appendix_identityless.tex` (`arXiv:2309.12687v1`):

- `\label{eq:Zt_iless}`: `nimeZFormula`, `nimeZ`.
- `\label{eq:stopping_identityless}`, `\label{alg:identityless}`, `\label{stopping_time}`:
  `nimeBeta`, `nimeStop`, `nimeEst`, `nimeAlg`.
- `\label{eq:Zab_identityless}`: `nimeMaxAltLikelihood`, `nimeZab`.
- `\label{simple_Zabt_iless}`: `simple_Zabt_iless`.
- `\label{Lemma:Z}`: `lemma_Z`.
- `\label{thm:correctness_identityless}`: `thm_correctness_identityless`.
-/

@[expose] public section

namespace Papers.arxiv_2309_12687

open Convexity MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Nat

/-! ### Multinomial beta function and uniform Dirichlet prior -/

/-- Multinomial beta function `B(ψ) = (∏ i, Γ(ψ i)) / Γ(∑ i, ψ i)`. -/
noncomputable def multinomialBeta {K : ℕ} (ψ : Fin K → ℝ) : ℝ :=
  (∏ i : Fin K, Real.Gamma (ψ i)) / Real.Gamma (∑ i : Fin K, ψ i)

theorem multinomialBeta_def {K : ℕ} (ψ : Fin K → ℝ) :
    multinomialBeta ψ = (∏ i : Fin K, Real.Gamma (ψ i)) / Real.Gamma (∑ i : Fin K, ψ i) := rfl

theorem multinomialBeta_pos {K : ℕ} [NeZero K] {ψ : Fin K → ℝ} (hψ : ∀ i, 0 < ψ i) :
    0 < multinomialBeta ψ :=
  div_pos (Finset.prod_pos fun i _ ↦ Real.Gamma_pos_of_pos (hψ i))
    (Real.Gamma_pos_of_pos (Finset.sum_pos (fun i _ ↦ hψ i) Finset.univ_nonempty))

/-- Factorial representation of `multinomialBeta` at integer shifts `ψ i = n i + 1` for `K ≥ 1`. -/
theorem multinomialBeta_nat_add_one {K : ℕ} [NeZero K] (n : Fin K → ℕ) :
    multinomialBeta (fun i ↦ (n i : ℝ) + 1) =
      (∏ i : Fin K, ((n i)! : ℝ)) / (((∑ i : Fin K, n i + K - 1)! : ℕ) : ℝ) := by
  have hK : 0 < K := NeZero.pos K
  have hsum : (∑ i : Fin K, ((n i : ℝ) + 1)) = ((∑ i : Fin K, n i + K - 1 : ℕ) : ℝ) + 1 := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, Nat.cast_sub (by omega : 1 ≤ ∑ i : Fin K, n i + K), Nat.cast_add, Nat.cast_sum,
      Nat.cast_one]; ring
  rw [multinomialBeta_def, Finset.prod_congr rfl fun i _ ↦ Real.Gamma_nat_eq_factorial (n i), hsum,
    Real.Gamma_nat_eq_factorial]

/-- Value of `multinomialBeta (fun _ ↦ 1) = 1 / (K - 1)!` for `K ≥ 1`. -/
theorem multinomialBeta_ones {K : ℕ} [NeZero K] :
    multinomialBeta (fun _ : Fin K ↦ 1) = 1 / (((K - 1)! : ℕ) : ℝ) := by
  simpa using multinomialBeta_nat_add_one (fun _ : Fin K ↦ 0)

/-- Uniform Dirichlet prior `Dir(1, ..., 1)` over the simplex in `EuclideanSpace ℝ (Fin K)`. -/
noncomputable def dirichletUniformPrior (K : ℕ) : Measure (EuclideanSpace ℝ (Fin K)) :=
  TauCeti.Probability.dirichletMeasure (fun _ ↦ 1)

theorem dirichletUniformPrior_def (K : ℕ) :
    dirichletUniformPrior K = TauCeti.Probability.dirichletMeasure (fun _ ↦ 1) := rfl

noncomputable instance instIsProbabilityMeasure_dirichletUniformPrior {K : ℕ} [NeZero K] :
    IsProbabilityMeasure (dirichletUniformPrior K) :=
  dirichletUniformPrior_def K ▸ TauCeti.Probability.isProbabilityMeasure_dirichletMeasure
    (fun _ ↦ zero_lt_one)

/-! ### Multinomial likelihood, prefix laws, and Dirichlet expectation -/

/-- Multinomial sample likelihood `ℒ_p(x^t) = ∏ i, p i ^ N_i(t)`. -/
noncomputable def nimeLikelihood {K : ℕ} (p : Fin K → ℝ) (t : ℕ) (ω : ℕ → Fin K) : ℝ :=
  ∏ i : Fin K, p i ^ countAt i t ω

theorem nimeLikelihood_def {K : ℕ} (p : Fin K → ℝ) (t : ℕ) (ω : ℕ → Fin K) :
    nimeLikelihood p t ω = ∏ i : Fin K, p i ^ countAt i t ω := rfl

@[simp] theorem nimeLikelihood_zero {K : ℕ} (p : Fin K → ℝ) (ω : ℕ → Fin K) :
    nimeLikelihood p 0 ω = 1 := by simp [nimeLikelihood_def]

theorem nimeLikelihood_pos {K : ℕ} {p : Fin K → ℝ} (hp : ∀ i, 0 < p i) (t : ℕ)
    (ω : ℕ → Fin K) : 0 < nimeLikelihood p t ω := Finset.prod_pos fun i _ ↦ pow_pos (hp i) _

theorem nimeLikelihood_le_one {K : ℕ} {p : Fin K → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (t : ℕ) (ω : ℕ → Fin K) : nimeLikelihood p t ω ≤ 1 :=
  Finset.prod_le_one₀ (fun i _ ↦ pow_nonneg (hp0 i) _) (fun i _ ↦ pow_le_one₀ (hp0 i) (hp1 i))

private def prefixProj {K : ℕ} (t : ℕ) (ω : ℕ → Fin K) : Fin t → Fin K := fun s ↦ ω s.1

private def extendPrefix {K : ℕ} [NeZero K] (t : ℕ) (x : Fin t → Fin K) : ℕ → Fin K :=
  fun s ↦ if hs : s < t then x ⟨s, hs⟩ else 0

private lemma prefixProj_extendPrefix {K : ℕ} [NeZero K] (t : ℕ) (x : Fin t → Fin K) :
    prefixProj t (extendPrefix t x) = x := by ext s; simp [prefixProj, extendPrefix, s.2]

private lemma countAt_eq_card_of_prefix {K : ℕ} (i : Fin K) {t : ℕ} {ω : ℕ → Fin K}
    {x : Fin t → Fin K} (hx : prefixProj t ω = x) :
    countAt i t ω = (Finset.univ.filter fun s : Fin t ↦ x s = i).card := by
  rw [countAt_def]
  exact Finset.card_bij (fun s hs ↦ ⟨s, Finset.mem_range.mp (Finset.mem_filter.mp hs).1⟩)
    (fun s hs ↦ by simpa [← hx, prefixProj] using (Finset.mem_filter.mp hs).2)
    (fun _ _ _ _ h ↦ by simpa using h) (fun s hs ↦ ⟨s.1, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr s.2, by simpa [← hx, prefixProj] using (Finset.mem_filter.mp hs).2⟩,
      rfl⟩)

private noncomputable abbrev iidCategoricalMeasure {K : ℕ} (p : StdSimplex NNReal (Fin K)) :
    Measure (ℕ → Fin K) :=
  Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p)

private lemma iidCategorical_prefix_singleton {K : ℕ} (p : StdSimplex NNReal (Fin K))
    {t : ℕ} (x : Fin t → Fin K) :
    iidCategoricalMeasure p {ω | prefixProj t ω = x} = ENNReal.ofReal
      (∏ i : Fin K, (p.weights i : ℝ) ^ (Finset.univ.filter fun s : Fin t ↦ x s = i).card) := by
  classical
  have hpi : {ω : ℕ → Fin K | prefixProj t ω = x} = Set.pi (Finset.range t : Set ℕ)
      (fun k ↦ if hk : k < t then {x ⟨k, hk⟩} else Set.univ) := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_range]
    exact ⟨fun h k hk ↦ by simpa [hk, prefixProj] using congrFun h ⟨k, hk⟩,
      fun h ↦ funext fun s ↦ by simpa [s.2, prefixProj] using h s.1 s.2⟩
  rw [iidCategoricalMeasure, hpi, Measure.infinitePi_pi _ fun _ _ ↦ by
    split_ifs <;> exact MeasurableSet.of_discrete]
  have hprod : (∏ k ∈ Finset.range t, (TauCeti.Probability.categoricalMeasure p)
        (if hk : k < t then {x ⟨k, hk⟩} else Set.univ)) =
      ∏ s : Fin t, (p.weights (x s) : ℝ≥0∞) :=
    Finset.prod_bij (fun k hk ↦ ⟨k, Finset.mem_range.mp hk⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ by simpa using h) (fun s _ ↦ ⟨s.1, Finset.mem_range.mpr s.2, rfl⟩)
      fun k hk ↦ by simp [Finset.mem_range.mp hk]
  rw [hprod, ← Finset.prod_fiberwise Finset.univ x fun s ↦ (p.weights (x s) : ℝ≥0∞),
    ENNReal.ofReal_prod_of_nonneg fun i _ ↦ pow_nonneg (NNReal.coe_nonneg _) _]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [Finset.prod_congr rfl fun s hs ↦ by rw [(Finset.mem_filter.mp hs).2], Finset.prod_const,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow (NNReal.coe_nonneg _)]

private lemma identitylessMeasure_prefix_ofReal {K : ℕ} [NeZero K] (d : CommunityPartition K)
    {t : ℕ} (x : Fin t → Fin K) :
    identitylessMeasure d {ω | prefixProj t ω = x} =
      ENNReal.ofReal (nimeLikelihood d.prob t (extendPrefix t x)) := by
  rw [identitylessMeasure_def, ← iidCategoricalMeasure, iidCategorical_prefix_singleton,
    nimeLikelihood_def]
  congr 1; exact Finset.prod_congr rfl fun i _ ↦ by
    rw [countAt_eq_card_of_prefix i (prefixProj_extendPrefix t x), d.popSimplex_weights]

/-- Prefix cylinder probability under `identitylessMeasure d`. -/
theorem identitylessMeasure_prefix_singleton {K : ℕ} [NeZero K] (d : CommunityPartition K)
    {t : ℕ} (x : Fin t → Fin K) :
    (identitylessMeasure d).real {ω | (fun s : Fin t ↦ ω s.1) = x} =
      ∏ i : Fin K, d.prob i ^ ((Finset.univ.filter fun s : Fin t ↦ x s = i).card) := by
  rw [measureReal_def]
  change (identitylessMeasure d {ω | prefixProj t ω = x}).toReal = _
  rw [identitylessMeasure_prefix_ofReal, nimeLikelihood_def,
    ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ ↦ pow_nonneg (d.prob_pos i).le _)]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [countAt_eq_card_of_prefix i (prefixProj_extendPrefix t x)]

private lemma gamma_dirichlet_ratio_eq_multinomialBeta {K : ℕ} [NeZero K] (n : Fin K → ℕ) :
    Real.Gamma (∑ _ : Fin K, (1 : ℝ)) / Real.Gamma ((∑ _ : Fin K, (1 : ℝ)) + ∑ i, (n i : ℝ)) *
        ∏ i, Real.Gamma (1 + (n i : ℝ)) / Real.Gamma 1 =
      multinomialBeta (fun i ↦ (n i : ℝ) + 1) / multinomialBeta (fun _ : Fin K ↦ 1) := by
  have hΓK : Real.Gamma (∑ _ : Fin K, (1 : ℝ)) ≠ 0 :=
    (Real.Gamma_pos_of_pos (Finset.sum_pos (fun _ _ ↦ zero_lt_one) Finset.univ_nonempty)).ne'
  rw [← Finset.sum_add_distrib]; simp_rw [Real.Gamma_one, div_one, add_comm (1 : ℝ)]
  rw [multinomialBeta_def, multinomialBeta_def, Finset.prod_eq_one fun _ _ ↦ Real.Gamma_one]
  field_simp [hΓK]

private lemma lintegral_nimeLikelihood_dirichletUniform {K : ℕ} [NeZero K] (t : ℕ)
    (ω : ℕ → Fin K) :
    ∫⁻ p, ENNReal.ofReal (nimeLikelihood p t ω) ∂dirichletUniformPrior K =
      ENNReal.ofReal (multinomialBeta (fun i ↦ (countAt i t ω : ℝ) + 1) /
        multinomialBeta (fun _ : Fin K ↦ 1)) := by
  rw [dirichletUniformPrior_def, show (fun p : EuclideanSpace ℝ (Fin K) ↦
        ENNReal.ofReal (nimeLikelihood p t ω)) = fun p : EuclideanSpace ℝ (Fin K) ↦
      ENNReal.ofReal (∏ i : Fin K, p i ^ (countAt i t ω : ℝ)) by
        ext p; simp_rw [nimeLikelihood_def, Real.rpow_natCast],
    TauCeti.Probability.lintegral_prod_rpow_dirichletMeasure (fun _ ↦ zero_lt_one)
      fun i ↦ add_pos_of_pos_of_nonneg zero_lt_one (Nat.cast_nonneg _),
    Finset.sum_add_distrib, gamma_dirichlet_ratio_eq_multinomialBeta]

/-- Expected multinomial likelihood under the uniform Dirichlet prior `Dir(1, ..., 1)`. -/
theorem expected_nimeLikelihood_dirichletUniform {K : ℕ} [NeZero K] (t : ℕ) (ω : ℕ → Fin K) :
    ∫ p, nimeLikelihood p t ω ∂dirichletUniformPrior K =
      multinomialBeta (fun i ↦ (countAt i t ω : ℝ) + 1) /
        multinomialBeta (fun _ : Fin K ↦ 1) := by
  change ∫ p : EuclideanSpace ℝ (Fin K), (∏ i : Fin K, p i ^ countAt i t ω)
      ∂dirichletUniformPrior K = _
  rw [dirichletUniformPrior_def,
    TauCeti.Probability.integral_prod_pow_dirichletMeasure (fun _ ↦ zero_lt_one),
    gamma_dirichlet_ratio_eq_multinomialBeta]

private lemma expected_nimeLikelihood_pos {K : ℕ} [NeZero K] (t : ℕ) (ω : ℕ → Fin K) :
    0 < ∫ p, nimeLikelihood p t ω ∂dirichletUniformPrior K := by
  rw [expected_nimeLikelihood_dirichletUniform t ω]
  exact div_pos (multinomialBeta_pos fun i ↦ add_pos_of_nonneg_of_pos (Nat.cast_nonneg _)
    zero_lt_one) (multinomialBeta_pos fun _ ↦ zero_lt_one)

/-! ### Constrained MLE, GLR statistics `Z_{a,b}(t)` and `Z(t)`, and algebraic characterizations -/

/-- Constrained maximum likelihood `sup_{p ∈ Δ_K : p a ≤ p b} ℒ_p(x^t)`. -/
noncomputable def nimeMaxAltLikelihood {K : ℕ} (a b : Fin K) (t : ℕ) (ω : ℕ → Fin K) : ℝ :=
  sSup {v : ℝ | ∃ p : StdSimplex ℝ (Fin K),
    p.weights a ≤ p.weights b ∧ v = nimeLikelihood p.weights t ω}

theorem nimeMaxAltLikelihood_def {K : ℕ} (a b : Fin K) (t : ℕ) (ω : ℕ → Fin K) :
    nimeMaxAltLikelihood a b t ω = sSup {v : ℝ | ∃ p : StdSimplex ℝ (Fin K),
      p.weights a ≤ p.weights b ∧ v = nimeLikelihood p.weights t ω} := rfl

private lemma nimeMaxAltLikelihood_bddAbove {K : ℕ} (a b : Fin K) (t : ℕ) (ω : ℕ → Fin K) :
    BddAbove {v : ℝ | ∃ p : StdSimplex ℝ (Fin K),
      p.weights a ≤ p.weights b ∧ v = nimeLikelihood p.weights t ω} :=
  ⟨1, fun _ ⟨p, _, hv⟩ ↦ hv ▸ nimeLikelihood_le_one p.weights_nonneg p.weights_apply_le_one t ω⟩

private lemma nimeMaxAltLikelihood_nonempty {K : ℕ} [NeZero K] (a b : Fin K) (t : ℕ)
    (ω : ℕ → Fin K) :
    {v : ℝ | ∃ p : StdSimplex ℝ (Fin K),
      p.weights a ≤ p.weights b ∧ v = nimeLikelihood p.weights t ω}.Nonempty :=
  let p := StdSimplex.barycenter (K := ℝ) (M := Fin K)
  ⟨nimeLikelihood p.weights t ω, p, by simp [p, StdSimplex.weights_barycenter_apply], rfl⟩

theorem nimeMaxAltLikelihood_pos {K : ℕ} [NeZero K] (a b : Fin K) (t : ℕ) (ω : ℕ → Fin K) :
    0 < nimeMaxAltLikelihood a b t ω := by
  let p := StdSimplex.barycenter (K := ℝ) (M := Fin K)
  refine (nimeLikelihood_pos (fun i ↦ ?_) t ω).trans_le (le_csSup
    (nimeMaxAltLikelihood_bddAbove a b t ω) ⟨p, by simp [p, StdSimplex.weights_barycenter_apply],
      rfl⟩)
  rw [StdSimplex.weights_barycenter_apply, Fintype.card_fin]
  exact inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos K))

theorem nimeLikelihood_le_nimeMaxAltLikelihood {K : ℕ} (a b : Fin K) (t : ℕ) (ω : ℕ → Fin K)
    {p : StdSimplex ℝ (Fin K)} (hp : p.weights a ≤ p.weights b) :
    nimeLikelihood p.weights t ω ≤ nimeMaxAltLikelihood a b t ω :=
  le_csSup (nimeMaxAltLikelihood_bddAbove a b t ω) ⟨p, hp, rfl⟩

/-- Pairwise GLR statistic `Z_{a,b}(t)` as the log ratio of Dirichlet average likelihood to
constrained alternative maximum likelihood. -/
noncomputable def nimeZab {K : ℕ} (a b : Fin K) (t : ℕ) (ω : ℕ → Fin K) : ℝ :=
  Real.log ((∫ p, nimeLikelihood p t ω ∂dirichletUniformPrior K) / nimeMaxAltLikelihood a b t ω)

theorem nimeZab_def {K : ℕ} (a b : Fin K) (t : ℕ) (ω : ℕ → Fin K) :
    nimeZab a b t ω = Real.log ((∫ p, nimeLikelihood p t ω ∂dirichletUniformPrior K) /
      nimeMaxAltLikelihood a b t ω) := rfl

/-- Closed-form expression for `Z_{a,b}(t)` when `p̂_a(t) ≥ p̂_b(t)`. -/
noncomputable def nimeZFormula {K : ℕ} (a b : Fin K) (t : ℕ) (ω : ℕ → Fin K) : ℝ :=
  Real.log (multinomialBeta (fun i ↦ (countAt i t ω : ℝ) + 1) /
      multinomialBeta (fun _ : Fin K ↦ 1)) -
    ∑ i ∈ Finset.univ \ {a, b}, (countAt i t ω : ℝ) * Real.log (empFreq i t ω) -
    ((countAt a t ω : ℝ) + (countAt b t ω : ℝ)) * Real.log ((empFreq a t ω + empFreq b t ω) / 2)

theorem nimeZFormula_def {K : ℕ} (a b : Fin K) (t : ℕ) (ω : ℕ → Fin K) :
    nimeZFormula a b t ω = Real.log (multinomialBeta (fun i ↦ (countAt i t ω : ℝ) + 1) /
        multinomialBeta (fun _ : Fin K ↦ 1)) -
      ∑ i ∈ Finset.univ \ {a, b}, (countAt i t ω : ℝ) * Real.log (empFreq i t ω) -
      ((countAt a t ω : ℝ) + (countAt b t ω : ℝ)) *
        Real.log ((empFreq a t ω + empFreq b t ω) / 2) := rfl

/-- NI-ME stopping statistic `Z(t)` evaluated at `(empMode t ω, empRunnerUp hK t ω)`. -/
noncomputable def nimeZ {K : ℕ} [NeZero K] (hK : 2 ≤ K) (t : ℕ) (ω : ℕ → Fin K) : ℝ :=
  nimeZFormula (empMode t ω) (empRunnerUp hK t ω) t ω

theorem nimeZ_def {K : ℕ} [NeZero K] (hK : 2 ≤ K) (t : ℕ) (ω : ℕ → Fin K) :
    nimeZ hK t ω = nimeZFormula (empMode t ω) (empRunnerUp hK t ω) t ω := rfl

private lemma sum_eq_add_add_sdiff {K : ℕ} {a b : Fin K} (hab : a ≠ b) (f : Fin K → ℝ) :
    ∑ i : Fin K, f i = f a + f b + ∑ i ∈ Finset.univ \ {a, b}, f i := by
  classical
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ a), ← Finset.add_sum_erase
    (Finset.univ.erase a) f (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
    show (Finset.univ.erase a).erase b = Finset.univ \ {a, b} by ext i; simp [and_comm]]; ring

private lemma prod_eq_mul_mul_sdiff {K : ℕ} {a b : Fin K} (hab : a ≠ b) (f : Fin K → ℝ) :
    ∏ i : Fin K, f i = f a * f b * ∏ i ∈ Finset.univ \ {a, b}, f i := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ a), ← Finset.mul_prod_erase
    (Finset.univ.erase a) f (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
    show (Finset.univ.erase a).erase b = Finset.univ \ {a, b} by ext i; simp [and_comm]]; ring

private lemma prod_pow_le_of_weighted_amgm {K : ℕ} {N : Fin K → ℕ} {t : ℕ} (ht : 1 ≤ t)
    (hsumN : ∑ i : Fin K, N i = t) {r m : Fin K → ℝ} (hr : ∀ i, 0 ≤ r i)
    (hm : ∀ i, N i ≠ 0 → 0 < m i) (hm0 : ∀ i, 0 ≤ m i)
    (hbound : ∑ i : Fin K, ((N i : ℝ) / (t : ℝ)) * (r i / m i) ≤ 1) :
    (∏ i : Fin K, r i ^ N i) ≤ ∏ i : Fin K, m i ^ N i := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hz_nn : ∀ i : Fin K, 0 ≤ r i / m i := fun i ↦ div_nonneg (hr i) (hm0 i)
  have hpow : (∏ i : Fin K, (r i / m i) ^ ((N i : ℝ) / (t : ℝ))) ^ t ≤ 1 ^ t :=
    pow_le_pow_left₀ (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hz_nn i) _)
      ((Real.geom_mean_le_arith_mean_weighted Finset.univ (fun i ↦ (N i : ℝ) / (t : ℝ))
        (fun i ↦ r i / m i) (fun i _ ↦ div_nonneg (Nat.cast_nonneg _) ht_pos.le)
        (by rw [← Finset.sum_div, ← Nat.cast_sum, hsumN, div_self ht_pos.ne'])
        (fun i _ ↦ hz_nn i)).trans hbound) t
  rw [one_pow, ← Finset.prod_pow] at hpow
  have hden_pos : 0 < ∏ i : Fin K, m i ^ N i := Finset.prod_pos fun i _ ↦ by
    by_cases hNi : N i = 0 <;> [simp [hNi]; exact pow_pos (hm i hNi) _]
  rw [← div_le_one hden_pos]; refine le_trans (le_of_eq ?_) hpow
  rw [← Finset.prod_div_distrib]; refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases hNi : N i = 0
  · simp [hNi]
  · rw [← Real.rpow_natCast _ t, ← Real.rpow_mul (hz_nn i), div_mul_cancel₀ _ ht_pos.ne',
      Real.rpow_natCast, div_pow]

private noncomputable def empSimplex {K : ℕ} {t : ℕ} (ht : 1 ≤ t) (ω : ℕ → Fin K) :
    StdSimplex ℝ (Fin K) where
  weights := Finsupp.equivFunOnFinite.symm (fun i ↦ empFreq i t ω)
  nonneg _ := empFreq_nonneg _ t ω
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.coe_equivFunOnFinite_symm, empFreq_def, ← Finset.sum_div,
      ← Nat.cast_sum, sum_countAt]
    exact div_self (Nat.cast_ne_zero.mpr (by omega))

private noncomputable def pooledEmpSimplex {K : ℕ} {a b : Fin K} (hab : a ≠ b) {t : ℕ}
    (ht : 1 ≤ t) (ω : ℕ → Fin K) : StdSimplex ℝ (Fin K) where
  weights := Finsupp.equivFunOnFinite.symm fun i ↦
    if i = a ∨ i = b then (empFreq a t ω + empFreq b t ω) / 2 else empFreq i t ω
  nonneg i := by
    dsimp only [Finsupp.coe_equivFunOnFinite_symm]; split_ifs
    · exact div_nonneg (add_nonneg (empFreq_nonneg a t ω) (empFreq_nonneg b t ω)) zero_le_two
    · exact empFreq_nonneg i t ω
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.coe_equivFunOnFinite_symm, sum_eq_add_add_sdiff hab, true_or, or_true,
      ↓reduceIte]
    have hrest : ∑ i ∈ Finset.univ \ {a, b},
        (if i = a ∨ i = b then (empFreq a t ω + empFreq b t ω) / 2 else empFreq i t ω) =
        ∑ i ∈ Finset.univ \ {a, b}, empFreq i t ω :=
      Finset.sum_congr rfl fun i hi ↦ ite_eq_right (by simpa using (Finset.mem_sdiff.mp hi).2)
    rw [hrest, show (empFreq a t ω + empFreq b t ω) / 2 + (empFreq a t ω + empFreq b t ω) / 2 +
        ∑ i ∈ Finset.univ \ {a, b}, empFreq i t ω = ∑ i : Fin K, empFreq i t ω by
      rw [sum_eq_add_add_sdiff hab]; ring]
    simp only [empFreq_def, ← Finset.sum_div, ← Nat.cast_sum, sum_countAt]
    exact div_self (Nat.cast_ne_zero.mpr (by omega))

private lemma pooledEmpSimplex_pos {K : ℕ} {a b : Fin K} (hab : a ≠ b) {t : ℕ} (ht : 1 ≤ t)
    (ω : ℕ → Fin K) {i : Fin K} (hNi : countAt i t ω ≠ 0) :
    0 < (pooledEmpSimplex hab ht ω).weights i := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  dsimp only [pooledEmpSimplex, Finsupp.coe_equivFunOnFinite_symm]; split_ifs with hi
  · rw [empFreq_def, empFreq_def, ← add_div]
    have hsum_pos : (0 : ℝ) < (countAt a t ω : ℝ) + (countAt b t ω : ℝ) := by
      exact_mod_cast (by rcases hi with rfl | rfl <;> omega : 0 < countAt a t ω + countAt b t ω)
    positivity
  · rw [empFreq_def]; exact div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hNi)) ht_pos

private lemma nimeLikelihood_le_empSimplex {K : ℕ} {t : ℕ} (ht : 1 ≤ t) (ω : ℕ → Fin K)
    (p : StdSimplex ℝ (Fin K)) :
    nimeLikelihood p.weights t ω ≤ nimeLikelihood (empSimplex ht ω).weights t ω := by
  refine prod_pow_le_of_weighted_amgm ht (sum_countAt t ω) p.weights_nonneg
    (fun i hNi ↦ div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hNi)) (Nat.cast_pos.mpr ht))
    (fun i ↦ empFreq_nonneg i t ω) (p.total_of_fintype ▸ Finset.sum_le_sum fun i _ ↦ ?_)
  by_cases hNi : countAt i t ω = 0
  · simp [hNi, p.weights_nonneg i]
  · have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hNi0 : (countAt i t ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNi
    change ((countAt i t ω : ℝ) / (t : ℝ)) * (p.weights i / empFreq i t ω) ≤ p.weights i
    rw [empFreq_def]; field_simp [hNi0, ht0]; rfl

private lemma nimeLikelihood_le_pooledEmpSimplex {K : ℕ} {a b : Fin K} (hab : a ≠ b) {t : ℕ}
    (ht : 1 ≤ t) (ω : ℕ → Fin K) (hfreq : empFreq b t ω ≤ empFreq a t ω)
    {p : StdSimplex ℝ (Fin K)} (hp : p.weights a ≤ p.weights b) :
    nimeLikelihood p.weights t ω ≤ nimeLikelihood (pooledEmpSimplex hab ht ω).weights t ω := by
  have hNb_le_Na : countAt b t ω ≤ countAt a t ω := by
    simp only [empFreq_def] at hfreq
    exact Nat.cast_le.mp ((div_le_div_iff_of_pos_right (Nat.cast_pos.mpr ht)).mp hfreq)
  let r : Fin K → ℝ := fun i ↦
    if i = a ∨ i = b then (p.weights a + p.weights b) / 2 else p.weights i
  have hr_nn : ∀ i, 0 ≤ r i := fun i ↦ by
    dsimp only [r]; split_ifs
    · exact div_nonneg (add_nonneg (p.weights_nonneg a) (p.weights_nonneg b)) zero_le_two
    · exact p.weights_nonneg i
  have h1 : nimeLikelihood p.weights t ω ≤ ∏ i : Fin K, r i ^ countAt i t ω := by
    rw [nimeLikelihood_def, prod_eq_mul_mul_sdiff hab, prod_eq_mul_mul_sdiff hab]
    have hrest : (∏ i ∈ Finset.univ \ {a, b}, p.weights i ^ countAt i t ω) =
        ∏ i ∈ Finset.univ \ {a, b}, r i ^ countAt i t ω := Finset.prod_congr rfl fun i hi ↦ by
      simp [r, show ¬(i = a ∨ i = b) by simpa using (Finset.mem_sdiff.mp hi).2]
    rw [hrest]
    refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hr_nn i) _)
    rw [show r a = (p.weights a + p.weights b) / 2 by simp [r],
      show r b = (p.weights a + p.weights b) / 2 by simp [r], ← pow_add]
    have hxy : p.weights a * p.weights b ≤ ((p.weights a + p.weights b) / 2) ^ 2 := by
      nlinarith [sq_nonneg (p.weights a - p.weights b)]
    calc p.weights a ^ countAt a t ω * p.weights b ^ countAt b t ω
        = (p.weights a * p.weights b) ^ countAt b t ω *
            p.weights a ^ (countAt a t ω - countAt b t ω) := by
          nth_rw 1 [(Nat.add_sub_cancel' hNb_le_Na).symm]; rw [pow_add, mul_pow]; ring
      _ ≤ (((p.weights a + p.weights b) / 2) ^ 2) ^ countAt b t ω *
            ((p.weights a + p.weights b) / 2) ^ (countAt a t ω - countAt b t ω) :=
          mul_le_mul (pow_le_pow_left₀ (mul_nonneg (p.weights_nonneg a) (p.weights_nonneg b)) hxy _)
            (pow_le_pow_left₀ (p.weights_nonneg a) (by linarith) _)
            (pow_nonneg (p.weights_nonneg a) _) (pow_nonneg (by positivity) _)
      _ = ((p.weights a + p.weights b) / 2) ^ (countAt a t ω + countAt b t ω) := by
          rw [← pow_mul, ← pow_add]; congr 1; omega
  refine h1.trans (prod_pow_le_of_weighted_amgm ht (sum_countAt t ω) hr_nn
    (fun i hNi ↦ pooledEmpSimplex_pos hab ht ω hNi) (pooledEmpSimplex hab ht ω).weights_nonneg ?_)
  let f : Fin K → ℝ := fun i ↦
    ((countAt i t ω : ℝ) / (t : ℝ)) * (r i / (pooledEmpSimplex hab ht ω).weights i)
  change ∑ i : Fin K, f i ≤ 1
  rw [sum_eq_add_add_sdiff hab, ← p.total_of_fintype, sum_eq_add_add_sdiff hab]
  have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine add_le_add ?_ (Finset.sum_le_sum fun i hi ↦ ?_)
  · by_cases h0 : countAt a t ω + countAt b t ω = 0
    · simp only [f, show countAt a t ω = 0 by omega, show countAt b t ω = 0 by omega,
        Nat.cast_zero, zero_div, zero_mul, add_zero]
      exact add_nonneg (p.weights_nonneg a) (p.weights_nonneg b)
    · have hpos : (countAt a t ω : ℝ) + (countAt b t ω : ℝ) ≠ 0 := by exact_mod_cast h0
      dsimp only [f, r, pooledEmpSimplex, Finsupp.coe_equivFunOnFinite_symm]
      simp only [true_or, or_true, ↓reduceIte, empFreq_def]; apply le_of_eq; field_simp [ht0, hpos]
  · have hni : ¬(i = a ∨ i = b) := by simpa using (Finset.mem_sdiff.mp hi).2
    by_cases hNi : countAt i t ω = 0
    · simp [f, hNi, p.weights_nonneg i]
    · have hNi0 : (countAt i t ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNi
      dsimp only [f, r, pooledEmpSimplex, Finsupp.coe_equivFunOnFinite_symm]
      simp only [hni, ↓reduceIte, empFreq_def]; apply le_of_eq; field_simp [hNi0, ht0]

private lemma log_nimeLikelihood_of_pos {K : ℕ} {m : Fin K → ℝ} {t : ℕ} {ω : ℕ → Fin K}
    (hm : ∀ i, countAt i t ω ≠ 0 → 0 < m i) :
    0 < nimeLikelihood m t ω ∧
      Real.log (nimeLikelihood m t ω) = ∑ i : Fin K, (countAt i t ω : ℝ) * Real.log (m i) := by
  have hpos : ∀ i : Fin K, 0 < m i ^ countAt i t ω := fun i ↦ by
    by_cases h : countAt i t ω = 0 <;> [simp [h]; exact pow_pos (hm i h) _]
  refine ⟨Finset.prod_pos fun i _ ↦ hpos i, ?_⟩
  rw [nimeLikelihood_def, Real.log_prod fun i _ ↦ (hpos i).ne']; simp_rw [Real.log_pow]

private lemma nimeMaxAltLikelihood_eq_pooled {K : ℕ} [NeZero K] {a b : Fin K} (hab : a ≠ b)
    {t : ℕ} (ht : 1 ≤ t) (ω : ℕ → Fin K) (hfreq : empFreq b t ω ≤ empFreq a t ω) :
    nimeMaxAltLikelihood a b t ω = nimeLikelihood (pooledEmpSimplex hab ht ω).weights t ω :=
  le_antisymm (csSup_le (nimeMaxAltLikelihood_nonempty a b t ω)
      (fun _ ⟨p, hp, hv⟩ ↦ hv ▸ nimeLikelihood_le_pooledEmpSimplex hab ht ω hfreq hp))
    (nimeLikelihood_le_nimeMaxAltLikelihood a b t ω (by simp [pooledEmpSimplex]))

private lemma nimeMaxAltLikelihood_eq_emp {K : ℕ} [NeZero K] {a b : Fin K}
    {t : ℕ} (ht : 1 ≤ t) (ω : ℕ → Fin K) (hfreq : empFreq b t ω ≤ empFreq a t ω) :
    nimeMaxAltLikelihood b a t ω = nimeLikelihood (empSimplex ht ω).weights t ω :=
  le_antisymm (csSup_le (nimeMaxAltLikelihood_nonempty b a t ω)
      (fun _ ⟨p, _, hv⟩ ↦ hv ▸ nimeLikelihood_le_empSimplex ht ω p))
    (nimeLikelihood_le_nimeMaxAltLikelihood b a t ω hfreq)

/-- Closed-form characterizations and comparison of `Z_{a,b}(t)` and `Z_{b,a}(t)` when
`p̂_a(t) ≥ p̂_b(t)`. -/
theorem simple_Zabt_iless {K : ℕ} [NeZero K] {a b : Fin K} (hab : a ≠ b) {t : ℕ} (ht : 1 ≤ t)
    (ω : ℕ → Fin K) (hfreq : empFreq b t ω ≤ empFreq a t ω) :
    nimeZab a b t ω = nimeZFormula a b t ω ∧
    nimeZab b a t ω = Real.log (multinomialBeta (fun i ↦ (countAt i t ω : ℝ) + 1) /
        multinomialBeta (fun _ : Fin K ↦ 1)) -
      ∑ i : Fin K, (countAt i t ω : ℝ) * Real.log (empFreq i t ω) ∧
    nimeZab b a t ω ≤ nimeZab a b t ω := by
  have hE_eq := expected_nimeLikelihood_dirichletUniform t ω
  have hE_pos := expected_nimeLikelihood_pos t ω
  obtain ⟨hq_pos, hq_log⟩ := log_nimeLikelihood_of_pos fun _ ↦ pooledEmpSimplex_pos hab ht ω
  obtain ⟨hp_pos, hp_log⟩ := log_nimeLikelihood_of_pos (m := (empSimplex ht ω).weights)
    fun _ hNi ↦ div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hNi)) (Nat.cast_pos.mpr ht)
  refine ⟨?_, ?_, ?_⟩
  · rw [nimeZab_def, nimeMaxAltLikelihood_eq_pooled hab ht ω hfreq,
      Real.log_div hE_pos.ne' hq_pos.ne', hE_eq, hq_log, sum_eq_add_add_sdiff hab]
    have hrest : ∑ i ∈ Finset.univ \ {a, b},
        (countAt i t ω : ℝ) * Real.log ((pooledEmpSimplex hab ht ω).weights i) =
        ∑ i ∈ Finset.univ \ {a, b}, (countAt i t ω : ℝ) * Real.log (empFreq i t ω) :=
      Finset.sum_congr rfl fun i hi ↦ by
        simp [pooledEmpSimplex, show ¬(i = a ∨ i = b) by simpa using (Finset.mem_sdiff.mp hi).2]
    rw [hrest, nimeZFormula_def]
    simp only [pooledEmpSimplex, Finsupp.coe_equivFunOnFinite_symm, true_or, or_true, ↓reduceIte]
    ring
  · rw [nimeZab_def, nimeMaxAltLikelihood_eq_emp ht ω hfreq, Real.log_div hE_pos.ne' hp_pos.ne',
      hE_eq, hp_log]; rfl
  · rw [nimeZab_def, nimeZab_def]
    refine Real.log_le_log (div_pos hE_pos (nimeMaxAltLikelihood_pos b a t ω))
      (div_le_div_of_nonneg_left hE_pos.le (nimeMaxAltLikelihood_pos a b t ω) ?_)
    rw [nimeMaxAltLikelihood_eq_pooled hab ht ω hfreq, nimeMaxAltLikelihood_eq_emp ht ω hfreq]
    exact nimeLikelihood_le_empSimplex ht ω (pooledEmpSimplex hab ht ω)

private lemma nimeMaxAltLikelihood_swap_le {K : ℕ} [NeZero K] {a b b' : Fin K}
    (hb : b ≠ a) (hb' : b' ≠ a) {t : ℕ} (ω : ℕ → Fin K) (hle : countAt b' t ω ≤ countAt b t ω) :
    nimeMaxAltLikelihood a b' t ω ≤ nimeMaxAltLikelihood a b t ω := by
  by_cases hbb' : b = b'
  · subst hbb'; exact le_rfl
  refine csSup_le (nimeMaxAltLikelihood_nonempty a b' t ω) fun _ ⟨p, hp, hv⟩ ↦ hv ▸ ?_
  by_cases hpb : p.weights b' ≤ p.weights b
  · exact nimeLikelihood_le_nimeMaxAltLikelihood a b t ω (hp.trans hpb)
  · have hpb' : p.weights b ≤ p.weights b' := le_of_not_ge hpb
    let sw := Equiv.swap b b'
    let q : StdSimplex ℝ (Fin K) :=
      { weights := Finsupp.equivFunOnFinite.symm (fun i ↦ p.weights (sw i))
        nonneg i := p.weights_nonneg (sw i)
        total := by
          rw [Finsupp.sum_fintype _ _ (by simp)]
          simp only [Finsupp.coe_equivFunOnFinite_symm]
          rw [Equiv.sum_comp sw (fun i ↦ p.weights i)]; exact p.total_of_fintype }
    have hqa : q.weights a = p.weights a := by
      simp [q, sw, Equiv.swap_apply_of_ne_of_ne hb.symm hb'.symm]
    have hqb : q.weights b = p.weights b' := by simp [q, sw]
    have hqb' : q.weights b' = p.weights b := by simp [q, sw]
    refine le_trans ?_ (nimeLikelihood_le_nimeMaxAltLikelihood a b t ω (by rwa [hqa, hqb]))
    rw [nimeLikelihood_def, nimeLikelihood_def, prod_eq_mul_mul_sdiff hbb',
      prod_eq_mul_mul_sdiff hbb']
    have hrest : (∏ i ∈ Finset.univ \ {b, b'}, p.weights i ^ countAt i t ω) =
        ∏ i ∈ Finset.univ \ {b, b'}, q.weights i ^ countAt i t ω := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hni : i ≠ b ∧ i ≠ b' := by simpa using (Finset.mem_sdiff.mp hi).2
      simp [q, sw, Equiv.swap_apply_of_ne_of_ne hni.1 hni.2]
    rw [hrest, hqb, hqb']
    refine mul_le_mul_of_nonneg_right ?_
      (Finset.prod_nonneg fun i _ ↦ pow_nonneg (q.weights_nonneg i) _)
    have hmul : ∀ x y : ℝ, x ^ countAt b t ω * y ^ countAt b' t ω =
        (x * y) ^ countAt b' t ω * x ^ (countAt b t ω - countAt b' t ω) := fun x y ↦ by
      nth_rw 1 [(Nat.add_sub_cancel' hle).symm]; rw [pow_add, mul_pow]; ring
    rw [hmul, hmul, mul_comm (p.weights b') (p.weights b)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (p.weights_nonneg b) hpb' _)
      (pow_nonneg (mul_nonneg (p.weights_nonneg b) (p.weights_nonneg b')) _)

/-- At any time `t ≥ 1`, `Z(t) ≤ Z_{â_t, b}(t)` for every community `b ≠ â_t`. -/
theorem nimeZ_le_nimeZab_of_ne {K : ℕ} [NeZero K] (hK : 2 ≤ K) {t : ℕ} (ht : 1 ≤ t)
    (ω : ℕ → Fin K) {b : Fin K} (hb : b ≠ empMode t ω) :
    nimeZ hK t ω ≤ nimeZab (empMode t ω) b t ω := by
  have hfreq := empFreq_le_empMode t ω (empRunnerUp hK t ω)
  rw [nimeZ_def, ← (simple_Zabt_iless (empRunnerUp_ne hK t ω).symm ht ω hfreq).1,
    nimeZab_def, nimeZab_def]
  have hE_pos := expected_nimeLikelihood_pos t ω
  exact Real.log_le_log (div_pos hE_pos (nimeMaxAltLikelihood_pos _ _ t ω))
    (div_le_div_of_nonneg_left hE_pos.le (nimeMaxAltLikelihood_pos _ _ t ω)
      (nimeMaxAltLikelihood_swap_le (empRunnerUp_ne hK t ω) hb ω (empRunnerUp_spec hK t ω hb)))

/-- Minimax GLR characterization `Z(t) = max_a min_{b ≠ a} Z_{a,b}(t) = Z_{â_t, b̂_t}(t)`. -/
theorem lemma_Z {K : ℕ} [NeZero K] (hK : 2 ≤ K) {t : ℕ} (ht : 1 ≤ t) (ω : ℕ → Fin K) :
    nimeZ hK t ω = (⨆ a : Fin K, ⨅ b : {b : Fin K // b ≠ a}, nimeZab a b.1 t ω) ∧
    nimeZ hK t ω = nimeZab (empMode t ω) (empRunnerUp hK t ω) t ω := by
  have hne : empRunnerUp hK t ω ≠ empMode t ω := empRunnerUp_ne hK t ω
  have hsimp := simple_Zabt_iless hne.symm ht ω (empFreq_le_empMode t ω (empRunnerUp hK t ω))
  have hZ_eq : nimeZ hK t ω = nimeZab (empMode t ω) (empRunnerUp hK t ω) t ω := by
    rw [nimeZ_def, hsimp.1]
  have hinf_aHat : (⨅ b : {b : Fin K // b ≠ empMode t ω}, nimeZab (empMode t ω) b.1 t ω) =
      nimeZab (empMode t ω) (empRunnerUp hK t ω) t ω := by
    have : Nonempty {b : Fin K // b ≠ empMode t ω} := ⟨⟨empRunnerUp hK t ω, hne⟩⟩
    exact le_antisymm (ciInf_le ⟨nimeZ hK t ω, Set.forall_mem_range.mpr
        fun b : {b : Fin K // b ≠ empMode t ω} ↦ nimeZ_le_nimeZab_of_ne hK ht ω b.2⟩
        ⟨empRunnerUp hK t ω, hne⟩)
      (le_ciInf fun b ↦ by rw [← hZ_eq]; exact nimeZ_le_nimeZab_of_ne hK ht ω b.2)
  have huncon : ∀ a b : Fin K, a ≠ b →
      nimeZab (empRunnerUp hK t ω) (empMode t ω) t ω ≤ nimeZab a b t ω := fun a b hab ↦ by
    rcases le_total (empFreq b t ω) (empFreq a t ω) with hba | hab_f
    · have hs := simple_Zabt_iless hab ht ω hba; rw [hsimp.2.1, ← hs.2.1]; exact hs.2.2
    · have hs := simple_Zabt_iless hab.symm ht ω hab_f; rw [hsimp.2.1, hs.2.1]
  have hle_Z : ∀ a : Fin K, (⨅ b : {b : Fin K // b ≠ a}, nimeZab a b.1 t ω) ≤ nimeZ hK t ω := by
    intro a; by_cases ha : a = empMode t ω
    · rw [ha, hinf_aHat, hZ_eq]
    · have h1 := ciInf_le ⟨nimeZab (empRunnerUp hK t ω) (empMode t ω) t ω,
        Set.forall_mem_range.mpr fun b : {b : Fin K // b ≠ a} ↦ huncon a b.1 (Ne.symm b.2)⟩
        ⟨empMode t ω, Ne.symm ha⟩
      rw [(simple_Zabt_iless (Ne.symm ha) ht ω (empFreq_le_empMode t ω a)).2.1, ← hsimp.2.1] at h1
      exact h1.trans (hZ_eq ▸ hsimp.2.2)
  refine ⟨(le_antisymm (ciSup_le hle_Z) ?_).symm, hZ_eq⟩
  rw [hZ_eq, ← hinf_aHat]
  exact le_ciSup ⟨nimeZ hK t ω, Set.forall_mem_range.mpr hle_Z⟩ (empMode t ω)

/-! ### NI-ME stopping rule, estimator, algorithm, and δ-PC soundness -/

/-- Stopping threshold `β(t, δ) = log((K - 1) / δ)` (constant in `t` for NI-ME). -/
noncomputable def nimeBeta (K : ℕ) (δ : ℝ) : ℝ := Real.log (((K : ℝ) - 1) / δ)

theorem nimeBeta_def (K : ℕ) (δ : ℝ) : nimeBeta K δ = Real.log (((K : ℝ) - 1) / δ) := rfl

theorem exp_nimeBeta {K : ℕ} (hK : 2 ≤ K) {δ : ℝ} (hδ : 0 < δ) :
    Real.exp (nimeBeta K δ) = ((K : ℝ) - 1) / δ := by
  rw [nimeBeta_def, Real.exp_log (div_pos (sub_pos.mpr (by exact_mod_cast (by omega : 1 < K))) hδ)]

private lemma countAt_fun_eq_of_prefix_eq {K : ℕ} {t : ℕ} {ω ω' : ℕ → Fin K}
    (h : ∀ s < t, ω s = ω' s) : (fun i ↦ countAt i t ω) = (fun i ↦ countAt i t ω') := by
  ext i; simp only [countAt_def]; congr 1; ext s
  simp only [Finset.mem_filter, Finset.mem_range, and_congr_right_iff]
  exact fun hs ↦ by rw [h s hs]

private lemma empMode_eq_of_prefix_eq {K : ℕ} [NeZero K] {t : ℕ} {ω ω' : ℕ → Fin K}
    (h : ∀ s < t, ω s = ω' s) : empMode t ω = empMode t ω' := by
  change finMaxOn (fun i ↦ countAt i t ω) Finset.univ Finset.univ_nonempty =
    finMaxOn (fun i ↦ countAt i t ω') Finset.univ Finset.univ_nonempty
  rw [countAt_fun_eq_of_prefix_eq h]

private lemma nimeZ_eq_of_prefix_eq {K : ℕ} [NeZero K] (hK : 2 ≤ K) {t : ℕ} {ω ω' : ℕ → Fin K}
    (h : ∀ s < t, ω s = ω' s) : nimeZ hK t ω = nimeZ hK t ω' := by
  have hc := countAt_fun_eq_of_prefix_eq h
  have hf : ∀ i, empFreq i t ω = empFreq i t ω' := fun i ↦ by simp only [empFreq_def, congrFun hc i]
  have hm := empMode_eq_of_prefix_eq h
  have hr : empRunnerUp hK t ω = empRunnerUp hK t ω' := by
    change finMaxOn (fun i ↦ countAt i t ω) (Finset.univ.erase (empMode t ω)) _ =
      finMaxOn (fun i ↦ countAt i t ω') (Finset.univ.erase (empMode t ω')) _
    simp_rw [hc, hm]
  simp only [nimeZ_def, nimeZFormula_def, hm, hr, congrFun hc, hf]

private lemma measurable_prefixProj {K : ℕ} (t : ℕ) :
    Measurable[sampleFiltration K t] (prefixProj t) := by
  rw [@measurable_pi_iff _ _ _ (sampleFiltration K t), sampleFiltration_def]
  exact fun s ↦ ProbabilityTheory.measurable_prefixFiltration_of_lt _ _ s.2

private lemma measurable_of_prefix_eq {K : ℕ} [NeZero K] {β : Type*} [MeasurableSpace β]
    {t : ℕ} {g : (ℕ → Fin K) → β} (hg : ∀ ω ω', (∀ s < t, ω s = ω' s) → g ω = g ω') :
    Measurable[sampleFiltration K t] g := by
  rw [show g = (fun x : Fin t → Fin K ↦ g (extendPrefix t x)) ∘ prefixProj t from funext fun ω ↦
    hg ω (extendPrefix t (prefixProj t ω)) fun s hs ↦ by simp [extendPrefix, hs, prefixProj]]
  exact (measurable_of_countable _).comp (measurable_prefixProj t)

/-- NI-ME stopping time `τ_δ = inf {t ≥ 1 : Z(t) > β(t, δ)}`. -/
noncomputable def nimeStop {K : ℕ} [NeZero K] (hK : 2 ≤ K) (δ : ℝ) : (ℕ → Fin K) → WithTop ℕ :=
  MeasureTheory.hittingAfter (fun t ω ↦ nimeZ hK t ω) (Set.Ioi (nimeBeta K δ)) 1

theorem nimeStop_def {K : ℕ} [NeZero K] (hK : 2 ≤ K) (δ : ℝ) : nimeStop hK δ =
    MeasureTheory.hittingAfter (fun t ω ↦ nimeZ hK t ω) (Set.Ioi (nimeBeta K δ)) 1 := rfl

theorem one_le_nimeStop {K : ℕ} [NeZero K] (hK : 2 ≤ K) (δ : ℝ) (ω : ℕ → Fin K) :
    (1 : WithTop ℕ) ≤ nimeStop hK δ ω := MeasureTheory.le_hittingAfter ω

private lemma nimeStop_untopA_eq {K : ℕ} [NeZero K] {hK : 2 ≤ K} {δ : ℝ} {t : ℕ}
    {ω : ℕ → Fin K} (ht : nimeStop hK δ ω = t) : (nimeStop hK δ ω).untopA = t := by
  have hne : nimeStop hK δ ω ≠ ⊤ := by simp [ht]
  rw [WithTop.untopA_eq_untop hne, WithTop.untop_eq_iff]; exact ht

theorem nimeZ_gt_nimeBeta_of_nimeStop_eq {K : ℕ} [NeZero K] (hK : 2 ≤ K) {δ : ℝ} {t : ℕ}
    {ω : ℕ → Fin K} (ht : nimeStop hK δ ω = t) : nimeBeta K δ < nimeZ hK t ω := by
  have hmem := MeasureTheory.hittingAfter_mem_set_of_ne_top (u := fun t ω ↦ nimeZ hK t ω)
    (s := Set.Ioi (nimeBeta K δ)) (n := 1) (by simp [ht] : nimeStop hK δ ω ≠ ⊤)
  change nimeBeta K δ < nimeZ hK (nimeStop hK δ ω).untopA ω at hmem
  rwa [nimeStop_untopA_eq ht] at hmem

/-- `nimeStop hK δ` is a stopping time with respect to `sampleFiltration K`. -/
theorem isStoppingTime_nimeStop {K : ℕ} [NeZero K] (hK : 2 ≤ K) (δ : ℝ) :
    IsStoppingTime (sampleFiltration K) (nimeStop hK δ) :=
  MeasureTheory.Adapted.isStoppingTime_hittingAfter
    (fun _ ↦ measurable_of_prefix_eq fun _ _ h ↦ nimeZ_eq_of_prefix_eq hK h) measurableSet_Ioi

/-- NI-ME stopped estimator `â_{τ_δ} = empMode (nimeStop hK δ ω).untopA ω`. -/
noncomputable def nimeEst {K : ℕ} [NeZero K] (hK : 2 ≤ K) (δ : ℝ) (ω : ℕ → Fin K) : Fin K :=
  MeasureTheory.stoppedValue empMode (nimeStop hK δ) ω

theorem nimeEst_def {K : ℕ} [NeZero K] (hK : 2 ≤ K) (δ : ℝ) (ω : ℕ → Fin K) :
    nimeEst hK δ ω = MeasureTheory.stoppedValue empMode (nimeStop hK δ) ω := rfl

theorem nimeEst_eq_empMode_of_nimeStop_eq {K : ℕ} [NeZero K] (hK : 2 ≤ K) {δ : ℝ} {t : ℕ}
    {ω : ℕ → Fin K} (ht : nimeStop hK δ ω = t) : nimeEst hK δ ω = empMode t ω := by
  rw [nimeEst_def, MeasureTheory.stoppedValue, nimeStop_untopA_eq ht]

/-- `nimeEst hK δ` is measurable with respect to the stopped σ-algebra of `nimeStop hK δ`. -/
theorem measurable_nimeEst {K : ℕ} [NeZero K] (hK : 2 ≤ K) (δ : ℝ) :
    Measurable[(isStoppingTime_nimeStop hK δ).measurableSpace] (nimeEst hK δ) := by
  have hτ := isStoppingTime_nimeStop hK δ
  have hmode : ∀ t : ℕ, Measurable[sampleFiltration K t] (empMode t) :=
    fun t ↦ measurable_of_prefix_eq fun _ _ h ↦ empMode_eq_of_prefix_eq h
  intro s _; rw [hτ.measurableSet]
  have hle : ∀ i : ℕ, MeasurableSet[sampleFiltration K i]
      (nimeEst hK δ ⁻¹' s ∩ {ω | nimeStop hK δ ω ≤ i}) := fun i ↦ by
    rw [show nimeEst hK δ ⁻¹' s ∩ {ω | nimeStop hK δ ω ≤ i} =
        ⋃ t ≤ i, empMode t ⁻¹' s ∩ {ω | nimeStop hK δ ω = t} by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iUnion,
        exists_prop]
      refine ⟨fun ⟨hs, hle⟩ ↦ ?_, fun ⟨t, hti, hs, ht⟩ ↦
        ⟨by rwa [nimeEst_eq_empMode_of_nimeStop_eq hK ht], ht ▸ Nat.cast_le.mpr hti⟩⟩
      lift nimeStop hK δ ω to ℕ using ne_top_of_le_ne_top (ENat.natCast_ne_top i) hle with t ht
      exact ⟨t, by simpa using hle,
        by rwa [← nimeEst_eq_empMode_of_nimeStop_eq hK ht.symm], by simp⟩]
    exact MeasurableSet.iUnion fun t ↦ MeasurableSet.iUnion fun hti ↦
      (sampleFiltration K).mono hti _
        (((hmode t) MeasurableSet.of_discrete).inter (hτ.measurableSet_eq t))
  refine ⟨?_, hle⟩
  let n0 : ℕ := (⊤ : WithTop ℕ).untopA
  rw [show nimeEst hK δ ⁻¹' s = (⋃ i : ℕ, nimeEst hK δ ⁻¹' s ∩ {ω | nimeStop hK δ ω ≤ i}) ∪
      (empMode n0 ⁻¹' s ∩ {ω | nimeStop hK δ ω = ⊤}) by
    ext ω; simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_ofPred_eq, nimeEst_def, MeasureTheory.stoppedValue]
    refine ⟨fun hs ↦ ?_, ?_⟩
    · by_cases htop : nimeStop hK δ ω = ⊤
      · exact Or.inr ⟨by simpa [htop, n0] using hs, htop⟩
      · lift nimeStop hK δ ω to ℕ using htop with t ht; exact Or.inl ⟨t, hs, by simp⟩
    · rintro (⟨i, hs, _⟩ | ⟨hs, ht⟩)
      · exact hs
      · simpa [ht, n0] using hs]
  exact (MeasurableSet.iUnion fun i ↦ le_iSup (sampleFiltration K) i _ (hle i)).union
    ((le_iSup (sampleFiltration K) n0 _ ((hmode n0) MeasurableSet.of_discrete)).inter
      hτ.measurableSet_eq_top')

/-- Complete NI-ME sequential mode-estimation algorithm packaged as an `IdentitylessAlg K`. -/
noncomputable def nimeAlg {K : ℕ} [NeZero K] (hK : 2 ≤ K) (δ : ℝ) : IdentitylessAlg K where
  stop := nimeStop hK δ
  isStoppingTime := isStoppingTime_nimeStop hK δ
  est := nimeEst hK δ
  est_measurable := measurable_nimeEst hK δ

@[simp] theorem nimeAlg_stop {K : ℕ} [NeZero K] (hK : 2 ≤ K) (δ : ℝ) :
    (nimeAlg hK δ).stop = nimeStop hK δ := rfl

@[simp] theorem nimeAlg_est {K : ℕ} [NeZero K] (hK : 2 ≤ K) (δ : ℝ) :
    (nimeAlg hK δ).est = nimeEst hK δ := rfl

private lemma measure_of_prefix_decomp {K : ℕ} [NeZero K] (μ : Measure (ℕ → Fin K)) {t : ℕ}
    {A : Set (ℕ → Fin K)} (hA : MeasurableSet[sampleFiltration K t] A)
    [DecidablePred fun x : Fin t → Fin K ↦ extendPrefix t x ∈ A] :
    μ A = ∑ x ∈ Finset.univ.filter (fun x : Fin t → Fin K ↦ extendPrefix t x ∈ A),
      μ {ω | prefixProj t ω = x} := by
  have hle : sampleFiltration K t ≤ MeasurableSpace.comap (prefixProj t) inferInstance := by
    rw [sampleFiltration_apply]; refine iSup₂_le fun k hk ↦ ?_
    rw [show (fun ω : ℕ → Fin K ↦ ω k) = (fun x : Fin t → Fin K ↦ x ⟨k, hk⟩) ∘ prefixProj t from
      rfl, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_of_countable _).comap_le
  have hdecomp : A = ⋃ x ∈ Finset.univ.filter (fun x : Fin t → Fin K ↦ extendPrefix t x ∈ A),
      {ω | prefixProj t ω = x} := by
    obtain ⟨S, -, rfl⟩ := hle A hA; ext ω; simp [prefixProj_extendPrefix]
  conv_lhs => rw [hdecomp]
  exact measure_biUnion_finset
    (fun _ _ _ _ hxy ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hxy (h1.symm.trans h2)) fun x _ ↦
    ((measurable_prefixProj t).mono ((sampleFiltration K).le t) le_rfl) (MeasurableSet.singleton x)

private lemma ae_nimeLikelihood_eq_iidCategorical {K : ℕ} [NeZero K] :
    ∀ᵐ (p : EuclideanSpace ℝ (Fin K)) ∂dirichletUniformPrior K,
      ∀ (t : ℕ) (x : Fin t → Fin K), ∃ q : StdSimplex NNReal (Fin K),
        (∀ i, p i = (q.weights i : ℝ)) ∧
        ENNReal.ofReal (nimeLikelihood p t (extendPrefix t x)) =
          iidCategoricalMeasure q {ω | prefixProj t ω = x} := by
  rw [dirichletUniformPrior_def]
  filter_upwards [TauCeti.Probability.ae_mem_stdSimplex_dirichletMeasure (a := fun _ : Fin K ↦ 1)]
    with p ⟨s, hs⟩
  have hsp : ∀ i : Fin K, p i = s.weights i := fun i ↦ (congrFun hs i).symm
  let q : StdSimplex NNReal (Fin K) :=
    { weights := Finsupp.equivFunOnFinite.symm fun i ↦ ⟨s.weights i, s.weights_nonneg i⟩
      nonneg _ := bot_le
      total := by
        rw [Finsupp.sum_fintype _ _ (by simp)]
        apply NNReal.eq; simp only [NNReal.coe_sum, NNReal.coe_one]; exact s.total_of_fintype }
  intro t x; refine ⟨q, hsp, ?_⟩
  rw [iidCategorical_prefix_singleton q x, nimeLikelihood_def]; congr 1
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [countAt_eq_card_of_prefix i (prefixProj_extendPrefix t x), hsp i]; rfl

private lemma nime_prefix_error_bound {K : ℕ} [NeZero K] (hK : 2 ≤ K) {δ : ℝ} (hδ : 0 < δ)
    (d : CommunityPartition K) {b : Fin K} (hbd : b ≠ d.mode) {t : ℕ} (x : Fin t → Fin K)
    (ht_stop : nimeStop hK δ (extendPrefix t x) = t)
    (hm_est : nimeEst hK δ (extendPrefix t x) = b) :
    identitylessMeasure d {ω | prefixProj t ω = x} ≤
      ENNReal.ofReal (δ / ((K : ℝ) - 1)) *
        ∫⁻ p, ENNReal.ofReal (nimeLikelihood p t (extendPrefix t x)) ∂dirichletUniformPrior K := by
  have hKm1_pos : (0 : ℝ) < (K : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < K))
  have h1t : 1 ≤ t := by
    exact_mod_cast (by rw [← ht_stop]; exact one_le_nimeStop hK δ _ : (1 : WithTop ℕ) ≤ t)
  have hm_eq : empMode t (extendPrefix t x) = b := by
    rwa [← nimeEst_eq_empMode_of_nimeStop_eq hK ht_stop]
  have hZab_gt : nimeBeta K δ < nimeZab b d.mode t (extendPrefix t x) :=
    (nimeZ_gt_nimeBeta_of_nimeStop_eq hK ht_stop).trans_le
      (by simpa [hm_eq] using nimeZ_le_nimeZab_of_ne hK h1t (extendPrefix t x) (hm_eq ▸ hbd.symm))
  have hm_pos := nimeMaxAltLikelihood_pos b d.mode t (extendPrefix t x)
  have hexp_lt : ((K : ℝ) - 1) / δ <
      (∫ p, nimeLikelihood p t (extendPrefix t x) ∂dirichletUniformPrior K) /
        nimeMaxAltLikelihood b d.mode t (extendPrefix t x) := by
    rw [nimeZab_def] at hZab_gt
    rw [← exp_nimeBeta hK hδ,
      ← Real.exp_log (div_pos (expected_nimeLikelihood_pos t (extendPrefix t x)) hm_pos)]
    exact Real.exp_lt_exp.mpr hZab_gt
  let hd_simp : StdSimplex ℝ (Fin K) :=
    { weights := Finsupp.equivFunOnFinite.symm d.prob
      nonneg i := (d.prob_pos i).le
      total := by rw [Finsupp.sum_fintype _ _ (by simp)]; exact d.sum_prob }
  have h2 : nimeMaxAltLikelihood b d.mode t (extendPrefix t x) < (δ / ((K : ℝ) - 1)) *
      ∫ p, nimeLikelihood p t (extendPrefix t x) ∂dirichletUniformPrior K := by
    have h1 := mul_lt_mul_of_pos_left ((lt_div_iff₀ hm_pos).mp hexp_lt) (div_pos hδ hKm1_pos)
    rwa [← mul_assoc, div_mul_div_comm, mul_comm δ _, div_self (mul_ne_zero hKm1_pos.ne' hδ.ne'),
      one_mul] at h1
  have hle_wt : hd_simp.weights b ≤ hd_simp.weights d.mode := (d.prob_lt_prob_mode hbd).le
  rw [identitylessMeasure_prefix_ofReal]
  refine (ENNReal.ofReal_le_ofReal
    ((nimeLikelihood_le_nimeMaxAltLikelihood b d.mode t _ hle_wt).trans h2.le)).trans_eq ?_
  rw [ENNReal.ofReal_mul (div_nonneg hδ.le hKm1_pos.le), expected_nimeLikelihood_dirichletUniform,
    ← lintegral_nimeLikelihood_dirichletUniform t (extendPrefix t x)]

/-- **Soundness of NI-ME (`δ`-PC guarantee)**: for `2 ≤ K` and `0 < δ` (in particular
`δ ∈ (0, 1)`), the NI-ME algorithm stops with error probability at most `δ` on every
`CommunityPartition K`. -/
theorem thm_correctness_identityless {K : ℕ} [NeZero K] (hK : 2 ≤ K) {δ : ℝ} (hδ : 0 < δ) :
    IsDeltaPCIdentityless K (nimeAlg hK δ) δ := by
  classical
  intro d; rw [nimeAlg_stop, nimeAlg_est]
  let Ebt : Fin K → ℕ → Set (ℕ → Fin K) :=
    fun b t ↦ {ω | nimeStop hK δ ω = t ∧ nimeEst hK δ ω = b}
  have hE_eq : {ω | nimeStop hK δ ω ≠ ⊤ ∧ nimeEst hK δ ω ≠ d.mode} =
      ⋃ b ∈ Finset.univ.erase d.mode, ⋃ t : ℕ, Ebt b t := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_erase, Finset.mem_univ,
      and_true, Ebt]
    refine ⟨fun ⟨hne, hm⟩ ↦ ?_, fun ⟨b, hb, t, ht, hm⟩ ↦ ⟨ht ▸ ENat.natCast_ne_top t, hm.symm ▸ hb⟩⟩
    lift nimeStop hK δ ω to ℕ using hne with t ht; exact ⟨nimeEst hK δ ω, hm, t, rfl, rfl⟩
  have hEbt_meas : ∀ b t, MeasurableSet[sampleFiltration K t] (Ebt b t) := fun b t ↦ by
    rw [show Ebt b t = {ω | nimeStop hK δ ω = t} ∩ {ω | empMode t ω = b} by
      ext ω; simp only [Ebt, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun ⟨ht, he⟩ ↦ ⟨ht, by rwa [← nimeEst_eq_empMode_of_nimeStop_eq hK ht]⟩,
        fun ⟨ht, he⟩ ↦ ⟨ht, by rwa [nimeEst_eq_empMode_of_nimeStop_eq hK ht]⟩⟩]
    exact ((isStoppingTime_nimeStop hK δ).measurableSet_eq t).inter
      ((measurable_of_prefix_eq fun _ _ h ↦ empMode_eq_of_prefix_eq h) (MeasurableSet.singleton b))
  have hEbt_disj : ∀ b, Pairwise (fun t₁ t₂ ↦ Disjoint (Ebt b t₁) (Ebt b t₂)) :=
    fun _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (Nat.cast_inj.mp (h1.1.symm.trans h2.1))
  have hKm1_pos : (0 : ℝ) < (K : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < K))
  have hbranch : ∀ b ∈ Finset.univ.erase d.mode,
      identitylessMeasure d (⋃ t : ℕ, Ebt b t) ≤ ENNReal.ofReal (δ / ((K : ℝ) - 1)) := by
    intro b hb
    have hbd : b ≠ d.mode := (Finset.mem_erase.mp hb).1
    let Cbt (t : ℕ) : Finset (Fin t → Fin K) :=
      Finset.univ.filter fun x ↦ extendPrefix t x ∈ Ebt b t
    have hmeas_lik : ∀ (t : ℕ) (x : Fin t → Fin K),
        Measurable fun p : EuclideanSpace ℝ (Fin K) ↦
          ENNReal.ofReal (nimeLikelihood p t (extendPrefix t x)) := fun t x ↦
      ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun i _ ↦
        ((PiLp.continuous_apply 2 (fun _ : Fin K ↦ ℝ) i).measurable).pow_const _)
    have hae : ∀ᵐ (p : EuclideanSpace ℝ (Fin K)) ∂dirichletUniformPrior K,
        (∑' t : ℕ, ∑ x ∈ Cbt t, ENNReal.ofReal (nimeLikelihood p t (extendPrefix t x))) ≤ 1 := by
      filter_upwards [ae_nimeLikelihood_eq_iidCategorical] with p hp
      obtain ⟨q0, hq0p, _⟩ := hp 0 (fun s ↦ Fin.elim0 s)
      have hsum_q : ∀ t : ℕ,
          (∑ x ∈ Cbt t, ENNReal.ofReal (nimeLikelihood p t (extendPrefix t x))) =
            iidCategoricalMeasure q0 (Ebt b t) := fun t ↦ by
        rw [measure_of_prefix_decomp (iidCategoricalMeasure q0) (hEbt_meas b t)]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        obtain ⟨q, hqp, hqx⟩ := hp t x
        rw [hqx, iidCategorical_prefix_singleton q x, iidCategorical_prefix_singleton q0 x]
        congr 1; exact Finset.prod_congr rfl fun i _ ↦ by rw [← hqp i, hq0p i]
      simp_rw [hsum_q]
      rw [← measure_iUnion (hEbt_disj b) fun t ↦ (sampleFiltration K).le t _ (hEbt_meas b t)]
      exact prob_le_one
    calc identitylessMeasure d (⋃ t : ℕ, Ebt b t)
        = ∑' t : ℕ, ∑ x ∈ Cbt t, identitylessMeasure d {ω | prefixProj t ω = x} := by
          rw [measure_iUnion (hEbt_disj b) fun t ↦ (sampleFiltration K).le t _ (hEbt_meas b t)]
          exact tsum_congr fun t ↦ measure_of_prefix_decomp (identitylessMeasure d) (hEbt_meas b t)
      _ ≤ ∑' t : ℕ, ENNReal.ofReal (δ / ((K : ℝ) - 1)) *
            ∫⁻ p, ∑ x ∈ Cbt t, ENNReal.ofReal (nimeLikelihood p t (extendPrefix t x))
              ∂dirichletUniformPrior K := tsum_le_tsum fun t ↦ by
            rw [lintegral_finsetSum _ fun x _ ↦ hmeas_lik t x, Finset.mul_sum]
            exact Finset.sum_le_sum fun x hx ↦
              let hm := (Finset.mem_filter.mp hx).2
              nime_prefix_error_bound hK hδ d hbd x hm.1 hm.2
      _ = ENNReal.ofReal (δ / ((K : ℝ) - 1)) *
            ∫⁻ p, ∑' t : ℕ, ∑ x ∈ Cbt t, ENNReal.ofReal (nimeLikelihood p t (extendPrefix t x))
              ∂dirichletUniformPrior K := by
          rw [ENNReal.tsum_mul_left,
            lintegral_tsum fun t ↦ (Finset.measurable_sum _ fun x _ ↦ hmeas_lik t x).aemeasurable]
      _ ≤ ENNReal.ofReal (δ / ((K : ℝ) - 1)) := mul_le_of_le_one_right'
            ((lintegral_mono_ae hae).trans_eq (lintegral_one.trans measure_univ))
  have htotal : identitylessMeasure d {ω | nimeStop hK δ ω ≠ ⊤ ∧ nimeEst hK δ ω ≠ d.mode} ≤
      ENNReal.ofReal δ := by
    rw [hE_eq]
    calc identitylessMeasure d (⋃ b ∈ Finset.univ.erase d.mode, ⋃ t : ℕ, Ebt b t)
        ≤ ∑ b ∈ Finset.univ.erase d.mode, identitylessMeasure d (⋃ t : ℕ, Ebt b t) :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ _b ∈ Finset.univ.erase d.mode, ENNReal.ofReal (δ / ((K : ℝ) - 1)) :=
          Finset.sum_le_sum hbranch
      _ = ENNReal.ofReal δ := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin,
            nsmul_eq_mul, ← ENNReal.ofReal_natCast (K - 1),
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_sub (by omega : 1 ≤ K),
            Nat.cast_one, mul_div_cancel₀ δ hKm1_pos.ne']
  rw [measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top htotal).trans_eq (ENNReal.toReal_ofReal hδ.le)

end Papers.arxiv_2309_12687
