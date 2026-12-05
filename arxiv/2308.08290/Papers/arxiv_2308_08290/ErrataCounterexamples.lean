module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinglun Li, Li Shen, Guanghao Li, Quanjun
   Yin, Dacheng Tao, "DFedADMM: Dual Constraints Controlled Model Inconsistency for
   Decentralized Federated Learning", arXiv:2308.08290 (v1), https://arxiv.org/abs/2308.08290.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_08290.ConvergenceAnalysis
public import TauCeti.Probability.Independence.InfinitePi
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration

/-!
# Explicit Errata Counterexamples for DFedADMM and DFedADMM-SAM

This module formalizes four verified counterexamples documenting the source discrepancies in
*DFedADMM: Dual Constraints Controlled Model Inconsistency for Decentralized Federated Learning*
(`arXiv:2308.08290v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2308_08290.uniformBoolMeasure`:
  fair Bernoulli(1/2) probability measure on `Bool`.
- `Papers.arxiv_2308_08290.erratum1_decay_factor_counterexample`:
  refutation of Lemma 10's decay-factor bound at $K = 1, \eta_l = 2\lambda$ ($\gamma = 2$).
- `Papers.arxiv_2308_08290.erratum1_gamma_zero_counterexample`:
  degeneracy $\gamma = 0$ at $K = 2, \eta_l = 2\lambda$.
- `Papers.arxiv_2308_08290.erratum1_stochastic_divergence_counterexample`:
  i.i.d. Rademacher counterexample on `((ℕ × Fin 2 × ℕ) → Bool)` refuting Lemmas 4, 5, and 10
  when $\eta_l = 2\lambda$.
- `Papers.arxiv_2308_08290.erratum2_normSam_paper_theorem1_counterexample`,
  `Papers.arxiv_2308_08290.erratum2_unnormSam_paper_theorem1_counterexample`:
  counterexamples on a $1$-smooth $2$-client objective with attained global minimum showing that
  the literal Theorem 1 SAM term $6 \rho^2 \lambda L^2 (\sigma_l^2 + B^2) / \kappa$ is false for
  both normalized and unnormalized DFedADMM-SAM.
- `Papers.arxiv_2308_08290.erratum3_lemma6_inductive_step_counterexample`:
  arithmetic failure of Lemma 6's inductive coefficient inequality (`tex/7-proof.tex:159-162`).
- `Papers.arxiv_2308_08290.erratum4_same_minibatch_bias_counterexample`:
  conditional bias of `gradSample` when reusing the same minibatch across the ascent and descent
  evaluations in Algorithm 1 (`tex/3-methodology.tex:119-121, 143`).

## Source correspondence

- Erratum 1 (`tex/4-convergence_analysis.tex:65`, `tex/7-proof.tex:421`):
  `erratum1_decay_factor_counterexample`, `erratum1_gamma_zero_counterexample`,
  `erratum1_stochastic_divergence_counterexample`
- Erratum 2 (`tex/4-convergence_analysis.tex:73`, `tex/7-proof.tex:375, 436`):
  `erratum2_normSam_paper_theorem1_counterexample`,
  `erratum2_unnormSam_paper_theorem1_counterexample`
- Erratum 3 (`tex/7-proof.tex:159-172`): `erratum3_lemma6_inductive_step_counterexample`
- Erratum 4 (`tex/3-methodology.tex:119-121, 143`): `erratum4_same_minibatch_bias_counterexample`
-/

public section

open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2308_08290

open MeasureTheory

/-! ### Shared Fair Bernoulli(1/2) Measure on `Bool` -/

/-- Fair Bernoulli(1/2) probability measure on `Bool`. -/
noncomputable def uniformBoolMeasure : MeasureTheory.Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num⟩

theorem uniformBoolMeasure_def :
    uniformBoolMeasure = ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num⟩ := by
  rfl

private theorem isProbabilityMeasure_uniformBoolMeasure :
    MeasureTheory.IsProbabilityMeasure uniformBoolMeasure := by
  rw [uniformBoolMeasure_def]
  infer_instance

private theorem integral_uniformBoolMeasure (φ : Bool → ℝ) :
    ∫ b, φ b ∂uniformBoolMeasure = (1 / 2 : ℝ) * φ true + (1 / 2 : ℝ) * φ false := by
  rw [uniformBoolMeasure_def, ProbabilityTheory.integral_bernoulliMeasure]
  norm_num [smul_eq_mul]

/-! ### Erratum 1: Step-Size Bound $\eta_l \le 2\lambda$ vs $\eta_l \le \lambda$ -/

/-- Counterexample to Lemma 10's decay-factor bound under $\eta_l \le 2\lambda$ at $K = 1$,
$L = 1$, $\lambda = 1/200$, $\eta_l = 1/100$. -/
theorem erratum1_decay_factor_counterexample :
    let K : ℕ := 1
    let L : ℝ := 1
    let lam : ℝ := 1 / 200
    let η_l : ℝ := 1 / 100
    0 < η_l ∧ 0 < lam ∧ η_l ≤ 2 * lam ∧
      96 * (K : ℝ) * L * η_l ≤ 1 ∧ lam / η_l ≤ (K : ℝ) ∧ 0 < kappaConst L η_l K ∧
      1 ≤ totalWeight η_l lam K ∧ (totalWeight η_l lam K)⁻¹ ≤ 1 ∧
      1 / 2 < (totalWeight η_l lam K - 1) ^ 2 *
        (1 + ((totalWeight η_l lam K - 1) / totalWeight η_l lam K) ^ 2) := by
  dsimp only
  rw [kappaConst_def, totalWeight_def]
  norm_num

/-- Degeneracy $\gamma = 0$ under Theorem 1's step conditions with $\eta_l \le 2\lambda$ at
$K = 2$, $L = 1$, $\lambda = 1/400$, $\eta_l = 1/200$. -/
theorem erratum1_gamma_zero_counterexample :
    let K : ℕ := 2
    let L : ℝ := 1
    let lam : ℝ := 1 / 400
    let η_l : ℝ := 1 / 200
    0 < η_l ∧ 0 < lam ∧ η_l ≤ 2 * lam ∧
      96 * (K : ℝ) * L * η_l ≤ 1 ∧ lam / η_l ≤ (K : ℝ) ∧ 0 < kappaConst L η_l K ∧
      totalWeight η_l lam K = 0 := by
  dsimp only
  rw [kappaConst_def, totalWeight_def]
  norm_num

private noncomputable def radVar (ω : (ℕ × Fin 2 × ℕ) → Bool) (p : ℕ × Fin 2 × ℕ) : ℝ :=
  if ω p then 1 else -1

private theorem radVar_sq (ω : (ℕ × Fin 2 × ℕ) → Bool) (p : ℕ × Fin 2 × ℕ) :
    radVar ω p ^ 2 = 1 := by
  dsimp only [radVar]
  cases ω p <;> norm_num

private theorem measurable_radVar (p : ℕ × Fin 2 × ℕ) :
    Measurable (fun ω : (ℕ × Fin 2 × ℕ) → Bool ↦ radVar ω p) := by
  have h1 : Measurable (fun b : Bool ↦ if b then (1 : ℝ) else -1) := Measurable.of_discrete
  exact h1.comp (measurable_pi_apply p)

private theorem memLp_radVar (p : ℕ × Fin 2 × ℕ) :
    MeasureTheory.MemLp (fun ω : (ℕ × Fin 2 × ℕ) → Bool ↦ radVar ω p) 2
      (MeasureTheory.Measure.infinitePi (fun _ ↦ uniformBoolMeasure)) := by
  have : MeasureTheory.IsProbabilityMeasure uniformBoolMeasure :=
    isProbabilityMeasure_uniformBoolMeasure
  refine MeasureTheory.MemLp.of_bound (measurable_radVar p).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only [radVar]
  cases ω p <;> norm_num

private theorem integral_radVar (p : ℕ × Fin 2 × ℕ) :
    ∫ ω, radVar ω p ∂(MeasureTheory.Measure.infinitePi (fun _ ↦ uniformBoolMeasure)) = 0 := by
  have : MeasureTheory.IsProbabilityMeasure uniformBoolMeasure :=
    isProbabilityMeasure_uniformBoolMeasure
  let μ := MeasureTheory.Measure.infinitePi (fun _ : ℕ × Fin 2 × ℕ ↦ uniformBoolMeasure)
  let φ : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hφ_ae : AEStronglyMeasurable φ uniformBoolMeasure :=
    (Measurable.of_discrete : Measurable φ).aestronglyMeasurable
  have hmap : μ.map (fun ω ↦ ω p) = uniformBoolMeasure :=
    MeasureTheory.Measure.infinitePi_map_eval (fun _ ↦ uniformBoolMeasure) p
  have hint := MeasureTheory.integral_map (measurable_pi_apply p).aemeasurable
    (by rw [hmap]; exact hφ_ae)
  rw [hmap, integral_uniformBoolMeasure] at hint
  have hL : (∫ ω, φ (ω p) ∂μ) = ∫ ω, radVar ω p ∂μ := rfl
  rw [← hL, ← hint]
  dsimp only [φ]
  norm_num

private theorem integral_radVar_mul_of_ne {p q : ℕ × Fin 2 × ℕ} (hpq : p ≠ q) :
    ∫ ω, radVar ω p * radVar ω q
      ∂(MeasureTheory.Measure.infinitePi (fun _ ↦ uniformBoolMeasure)) = 0 := by
  have : MeasureTheory.IsProbabilityMeasure uniformBoolMeasure :=
    isProbabilityMeasure_uniformBoolMeasure
  let μ := MeasureTheory.Measure.infinitePi (fun _ : ℕ × Fin 2 × ℕ ↦ uniformBoolMeasure)
  have hi : ProbabilityTheory.iIndepFun
      (fun (r : ℕ × Fin 2 × ℕ) (ω : (ℕ × Fin 2 × ℕ) → Bool) ↦ ω r) μ :=
    TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ ↦ uniformBoolMeasure)
  have hind0 : ProbabilityTheory.IndepFun
      (fun ω : (ℕ × Fin 2 × ℕ) → Bool ↦ ω p) (fun ω ↦ ω q) μ :=
    hi.indepFun hpq
  let φ : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hφ_m : Measurable φ := Measurable.of_discrete
  have hind : ProbabilityTheory.IndepFun (fun ω ↦ radVar ω p) (fun ω ↦ radVar ω q) μ :=
    hind0.comp hφ_m hφ_m
  rw [hind.integral_fun_mul_eq_mul_integral
    (measurable_radVar p).aestronglyMeasurable (measurable_radVar q).aestronglyMeasurable,
    integral_radVar p, integral_radVar q, mul_zero]

private theorem dualVar_rademacher_eq
    (W : Matrix (Fin 2) (Fin 2) ℝ) (x₀ : Fin 2 → ℝ) (g : ℕ → Fin 2 → ℕ → ℝ)
    (t : ℕ) (i : Fin 2) :
    dualVar W (1 / 100) (1 / 200) 1 x₀ g t i =
      2 * ∑ s ∈ Finset.range (t + 1), (-1 : ℝ) ^ (t - s) * g s i 0 := by
  have htw : totalWeight (1 / 100 : ℝ) (1 / 200) 1 = 2 := by
    rw [totalWeight_def]; norm_num
  have hlw : localWeight (1 / 100 : ℝ) (1 / 200) 1 0 = 2 := by
    rw [localWeight_def]; norm_num
  induction t with
  | zero =>
    rw [dualVar_def, localIterModel_def,
      dualUpdate_localPrimalIter_eq (1 / 100) (1 / 200) (by norm_num),
      prevDualVar_zero, Pi.zero_apply, smul_zero, zero_add,
      Finset.range_one, Finset.sum_singleton, hlw]
    simp [smul_eq_mul]
  | succ t ih =>
    rw [dualVar_def, localIterModel_def,
      dualUpdate_localPrimalIter_eq (1 / 100) (1 / 200) (by norm_num),
      prevDualVar_succ, ih, htw, Finset.range_one, Finset.sum_singleton, hlw]
    simp only [smul_eq_mul, Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul]
    have hneg :
        ∑ s ∈ Finset.range (t + 1), (-1 : ℝ) ^ (t + 1 - s) * g s i 0 =
          -(∑ s ∈ Finset.range (t + 1), (-1 : ℝ) ^ (t - s) * g s i 0) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hst : s ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      rw [show t + 1 - s = (t - s) + 1 by omega, pow_succ]
      ring
    have hsum1 : ∑ s ∈ Finset.range t, (-1 : ℝ) ^ (t + 1 - s) * g s i 0 +
          (-1 : ℝ) ^ (t + 1 - t) * g t i 0 =
        ∑ s ∈ Finset.range (t + 1), (-1 : ℝ) ^ (t + 1 - s) * g s i 0 :=
      (Finset.sum_range_succ (fun s ↦ (-1 : ℝ) ^ (t + 1 - s) * g s i 0) t).symm
    have hsum2 : ∑ s ∈ Finset.range t, (-1 : ℝ) ^ (t - s) * g s i 0 + g t i 0 =
        ∑ s ∈ Finset.range (t + 1), (-1 : ℝ) ^ (t - s) * g s i 0 := by
      simpa using (Finset.sum_range_succ (fun s ↦ (-1 : ℝ) ^ (t - s) * g s i 0) t).symm
    rw [hsum1, hneg, hsum2]
    ring

private theorem integral_sum_radVar_sq {ι : Type*}
    (s : Finset ι) (e : ι → ℕ × Fin 2 × ℕ) (he : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → e a ≠ e b)
    (c : ι → ℝ) (hc : ∀ a ∈ s, c a ^ 2 = 1) :
    ∫ ω, (∑ a ∈ s, c a * radVar ω (e a)) ^ 2
      ∂(MeasureTheory.Measure.infinitePi (fun _ ↦ uniformBoolMeasure)) = (s.card : ℝ) := by
  classical
  have : MeasureTheory.IsProbabilityMeasure uniformBoolMeasure :=
    isProbabilityMeasure_uniformBoolMeasure
  let μ := MeasureTheory.Measure.infinitePi (fun _ : ℕ × Fin 2 × ℕ ↦ uniformBoolMeasure)
  have hprod : ∀ a b, MeasureTheory.Integrable
      (fun ω ↦ (c a * c b) * (radVar ω (e a) * radVar ω (e b))) μ := fun a b ↦
    ((memLp_radVar (e a)).integrable_mul (memLp_radVar (e b))).const_mul _
  have hexp : (fun ω ↦ (∑ a ∈ s, c a * radVar ω (e a)) ^ 2) =
      fun ω ↦ ∑ a ∈ s, ∑ b ∈ s, (c a * c b) * (radVar ω (e a) * radVar ω (e b)) := by
    ext ω
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hexp, MeasureTheory.integral_finsetSum _ fun a _ ↦
    MeasureTheory.integrable_finsetSum _ fun b _ ↦ hprod a b]
  have hrow : ∀ a ∈ s, ∫ ω, ∑ b ∈ s, (c a * c b) * (radVar ω (e a) * radVar ω (e b)) ∂μ = 1 :=
    fun a ha ↦ by
    rw [MeasureTheory.integral_finsetSum _ fun b _ ↦ hprod a b]
    have hdiag : ∀ b ∈ s, ∫ ω, (c a * c b) * (radVar ω (e a) * radVar ω (e b)) ∂μ =
        if b = a then 1 else 0 := fun b hb ↦ by
      rw [MeasureTheory.integral_const_mul]
      split_ifs with hba
      · subst hba
        have hsq1 : (fun ω ↦ radVar ω (e b) * radVar ω (e b)) = fun _ ↦ (1 : ℝ) := by
          ext ω; rw [← sq, radVar_sq]
        rw [hsq1, MeasureTheory.integral_const, MeasureTheory.probReal_univ, smul_eq_mul, mul_one,
          ← sq, hc b hb, mul_one]
      · have hne : e a ≠ e b := he a ha b hb (Ne.symm hba)
        rw [integral_radVar_mul_of_ne hne, mul_zero]
    rw [Finset.sum_congr rfl hdiag]
    simp [ha]
  rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul, mul_one]

private theorem measurableSpace_comap_domRestrict_le (S : Set (ℕ × Fin 2 × ℕ)) :
    MeasurableSpace.comap (fun ω : (ℕ × Fin 2 × ℕ) → Bool ↦ S.domRestrict ω) inferInstance ≤
      MeasurableSpace.pi :=
  Measurable.comap_le (Measurable.of_eval fun p ↦ measurable_pi_apply p.1)

private theorem erratum1_condExp_radVar (t k : ℕ) (i : Fin 2) :
    let μ := MeasureTheory.Measure.infinitePi (fun _ : ℕ × Fin 2 × ℕ ↦ uniformBoolMeasure)
    let mS : MeasurableSpace ((ℕ × Fin 2 × ℕ) → Bool) := MeasurableSpace.comap
      (fun ω ↦ Set.domRestrict {p : ℕ × Fin 2 × ℕ | p.1 < t ∨ (p.1 = t ∧ p.2.2 < k)} ω)
      inferInstance
    μ[fun ω ↦ radVar ω (t, i, k) | mS] =ᵐ[μ] fun _ ↦ 0 := by
  have : MeasureTheory.IsProbabilityMeasure uniformBoolMeasure :=
    isProbabilityMeasure_uniformBoolMeasure
  dsimp only
  let μ := MeasureTheory.Measure.infinitePi (fun _ : ℕ × Fin 2 × ℕ ↦ uniformBoolMeasure)
  let S := {p : ℕ × Fin 2 × ℕ | p.1 < t ∨ (p.1 = t ∧ p.2.2 < k)}
  let T : Set (ℕ × Fin 2 × ℕ) := {(t, i, k)}
  have hdisj : Disjoint S T := by
    rw [Set.disjoint_singleton_right]
    rintro (h1 | ⟨_, h2⟩)
    · exact Nat.lt_irrefl t h1
    · exact Nat.lt_irrefl k h2
  have hind_fun := TauCeti.Probability.indepFun_domRestrict_infinitePi
    (fun _ : ℕ × Fin 2 × ℕ ↦ uniformBoolMeasure) hdisj
  let mS : MeasurableSpace ((ℕ × Fin 2 × ℕ) → Bool) :=
    MeasurableSpace.comap (fun ω ↦ S.domRestrict ω) inferInstance
  let mT : MeasurableSpace ((ℕ × Fin 2 × ℕ) → Bool) :=
    MeasurableSpace.comap (fun ω ↦ T.domRestrict ω) inferInstance
  have hmS_le : mS ≤ MeasurableSpace.pi := measurableSpace_comap_domRestrict_le S
  have hmT_le : mT ≤ MeasurableSpace.pi := measurableSpace_comap_domRestrict_le T
  let φ : (T → Bool) → ℝ := fun f ↦ if f ⟨(t, i, k), rfl⟩ then 1 else -1
  have hφ : Measurable φ :=
    (Measurable.of_discrete : Measurable fun b : Bool ↦ if b then (1 : ℝ) else -1).comp
      (measurable_pi_apply _)
  have hg_sm : StronglyMeasurable[mT] (fun ω ↦ radVar ω (t, i, k)) :=
    (hφ.comp (comap_measurable _)).stronglyMeasurable
  have hind : ProbabilityTheory.Indep mT mS μ := hind_fun.symm
  have hce := MeasureTheory.condExp_indep_eq hmT_le hmS_le hg_sm hind
  filter_upwards [hce] with ω hω
  rw [hω, integral_radVar (t, i, k)]

/-- Stochastic counterexample to Lemmas 4, 5, and 10 under $\eta_l \le 2\lambda$ using i.i.d.
Rademacher gradients on `((ℕ × Fin 2 × ℕ) → Bool)` with $m = 2$, $K = 1$, $L = 1$,
$\lambda = 1/200$, $\eta_l = 1/100$, $f \equiv 0$ ($B = 0$), and $\sigma_l = 1$. -/
theorem erratum1_stochastic_divergence_counterexample :
    let Ω := (ℕ × Fin 2 × ℕ) → Bool
    let μ : MeasureTheory.Measure Ω :=
      MeasureTheory.Measure.infinitePi (fun _ ↦ uniformBoolMeasure)
    let m : ℕ := 2
    let G := SimpleGraph.completeGraph (Fin m)
    let W := Matrix.completeConsensus (Fin m)
    let K : ℕ := 1
    let L : ℝ := 1
    let lam : ℝ := 1 / 200
    let η_l : ℝ := 1 / 100
    let f : Fin m → ℝ → ℝ := fun _ _ ↦ 0
    let gradF : Fin m → ℝ → ℝ := fun _ _ ↦ 0
    let x₀ : Ω → Fin m → ℝ := fun _ _ ↦ 0
    let g : Ω → ℕ → Fin m → ℕ → ℝ := fun ω t i k ↦ if ω (t, i, k) then 1 else -1
    let xEval : Ω → ℕ → Fin m → ℕ → ℝ :=
      fun ω t i k ↦ localIterModel W η_l lam K (x₀ ω) (g ω) t i k
    let ℱ : ℕ → ℕ → MeasurableSpace Ω := fun t k ↦
      MeasurableSpace.comap
        (fun ω ↦ Set.domRestrict {p : ℕ × Fin 2 × ℕ | p.1 < t ∨ (p.1 = t ∧ p.2.2 < k)} ω)
        inferInstance
    let ℱ_eval : ℕ → ℕ → MeasurableSpace Ω := ℱ
    IsGossipMatrix G W ∧
    IsGlobalLowerBound f 0 ∧
    IsLSmooth L f gradF ∧
    IsBoundedHeterogeneity 0 gradF ∧
    IsBoundedGrad 0 gradF ∧
    (∀ ω (i j : Fin m), x₀ ω i = x₀ ω j) ∧
    IsAdaptedStochasticGrad μ ℱ ℱ_eval K gradF x₀ xEval g 1 ∧
    96 * (K : ℝ) * L * η_l ≤ 1 ∧ lam / η_l ≤ (K : ℝ) ∧ η_l ≤ 2 * lam ∧
    0 < kappaConst L η_l K ∧
    (∀ t : ℕ, ∀ i : Fin 2,
      ∫ ω, ‖dualVar W η_l lam K (x₀ ω) (g ω) t i‖ ^ 2 ∂μ = 4 * ((t : ℝ) + 1) ∧
      (1 : ℝ) ^ 2 + (0 : ℝ) ^ 2 < ∫ ω, ‖dualVar W η_l lam K (x₀ ω) (g ω) t i‖ ^ 2 ∂μ) ∧
    (∀ t : ℕ,
      ∫ ω, ‖clientMean (dualVar W η_l lam K (x₀ ω) (g ω) t)‖ ^ 2 ∂μ = 2 * ((t : ℝ) + 1) ∧
      (1 : ℝ) ^ 2 + (0 : ℝ) ^ 2 < ∫ ω, ‖clientMean (dualVar W η_l lam K (x₀ ω) (g ω) t)‖ ^ 2 ∂μ) ∧
    (∫ ω, ‖auxSeqW W η_l lam K (x₀ ω) (g ω) 6 -
        avgModel W η_l lam K (x₀ ω) (g ω) 6‖ ^ 2 ∂μ = 3 * lam ^ 2 ∧
      2 * lam ^ 2 * (totalWeight η_l lam K - 1) ^ 2 *
        (1 + (totalWeight η_l lam K - 1) ^ 2 / totalWeight η_l lam K ^ 2) *
        ((1 : ℝ) ^ 2 + (0 : ℝ) ^ 2) <
      ∫ ω, ‖auxSeqW W η_l lam K (x₀ ω) (g ω) 6 -
        avgModel W η_l lam K (x₀ ω) (g ω) 6‖ ^ 2 ∂μ) := by
  have : MeasureTheory.IsProbabilityMeasure uniformBoolMeasure :=
    isProbabilityMeasure_uniformBoolMeasure
  dsimp only
  set μ : MeasureTheory.Measure ((ℕ × Fin 2 × ℕ) → Bool) :=
    MeasureTheory.Measure.infinitePi (fun _ ↦ uniformBoolMeasure)
  let g : ((ℕ × Fin 2 × ℕ) → Bool) → ℕ → Fin 2 → ℕ → ℝ := fun ω t i k ↦ radVar ω (t, i, k)
  let ℱ : ℕ → ℕ → MeasurableSpace ((ℕ × Fin 2 × ℕ) → Bool) := fun t k ↦
    MeasurableSpace.comap
      (fun ω ↦ Set.domRestrict {p : ℕ × Fin 2 × ℕ | p.1 < t ∨ (p.1 = t ∧ p.2.2 < k)} ω)
      inferInstance
  have hW : IsGossipMatrix (SimpleGraph.completeGraph (Fin 2)) (Matrix.completeConsensus (Fin 2)) :=
    isGossipMatrix_completeGraph 2
  have hLower : IsGlobalLowerBound (fun (_ : Fin 2) (_ : ℝ) ↦ (0 : ℝ)) 0 := by
    rw [isGlobalLowerBound_iff]; intro _; simp
  have hL : IsLSmooth (1 : ℝ) (fun (_ : Fin 2) (_ : ℝ) ↦ (0 : ℝ)) (fun _ _ ↦ 0) := by
    rw [isLSmooth_iff_hasFDerivAt_lipschitz]
    refine ⟨by norm_num, fun _ x ↦ ?_, fun _ x y ↦ by simp⟩
    simpa using hasFDerivAt_const (0 : ℝ) x
  have hHet : IsBoundedHeterogeneity (0 : ℝ) (fun (_ : Fin 2) (_ : ℝ) ↦ (0 : ℝ)) := by
    rw [isBoundedHeterogeneity_iff]
    refine ⟨le_rfl, fun _ _ ↦ ?_, fun _ ↦ ?_⟩ <;> simp
  have hGrad : IsBoundedGrad (0 : ℝ) (fun (_ : Fin 2) (_ : ℝ) ↦ (0 : ℝ)) := by
    rw [isBoundedGrad_iff]; exact ⟨le_rfl, fun _ _ ↦ by simp⟩
  have hℱ_le : ∀ t k, ℱ t k ≤ (inferInstance : MeasurableSpace ((ℕ × Fin 2 × ℕ) → Bool)) := by
    intro t k
    refine Measurable.comap_le (Measurable.of_eval fun p ↦ measurable_pi_apply p.1)
  have hℱ_mono : ∀ {S T : Set (ℕ × Fin 2 × ℕ)}, S ⊆ T →
      MeasurableSpace.comap (fun ω : (ℕ × Fin 2 × ℕ) → Bool ↦ S.domRestrict ω) inferInstance ≤
        MeasurableSpace.comap (fun ω ↦ T.domRestrict ω) inferInstance := by
    intro S T hST
    refine Measurable.comap_le ?_
    let proj : (T → Bool) → (S → Bool) := fun f p ↦ f ⟨p.1, hST p.2⟩
    have hp : Measurable proj :=
      Measurable.of_eval fun p ↦ measurable_pi_apply (⟨p.1, hST p.2⟩ : T)
    exact hp.comp (comap_measurable _)
  have hStoch : IsAdaptedStochasticGrad μ ℱ ℱ 1 (fun _ _ ↦ (0 : ℝ)) (fun _ _ ↦ (0 : ℝ))
      (fun ω t i k ↦ localIterModel (Matrix.completeConsensus (Fin 2)) (1 / 100) (1 / 200) 1
        (fun _ : Fin 2 ↦ (0 : ℝ)) (g ω) t i k) g 1 := by
    rw [isAdaptedStochasticGrad_iff]
    refine ⟨by norm_num, fun _ _ ↦ le_rfl, fun t k ↦ hℱ_mono ?_, fun t ↦ hℱ_mono ?_,
      hℱ_le, fun _ ↦ stronglyMeasurable_const, fun _ ↦ MeasureTheory.memLp_const 0,
      fun t i k ↦ ?_, fun t i k ↦ memLp_radVar (t, i, k), fun t i k ↦ ?_, fun t i k ↦ ?_⟩
    · intro p hp
      rcases hp with hp | ⟨h1, h2⟩
      · exact Or.inl hp
      · exact Or.inr ⟨h1, Nat.lt_succ_of_lt h2⟩
    · intro p hp
      rcases hp with hp | ⟨h1, _⟩
      · exact Or.inl (Nat.lt_succ_of_lt hp)
      · exact Or.inl (by rw [h1]; exact Nat.lt_succ_self t)
    · let S := {p : ℕ × Fin 2 × ℕ | p.1 < t ∨ (p.1 = t ∧ p.2.2 < k + 1)}
      have hmem : (t, i, k) ∈ S := Or.inr ⟨rfl, Nat.lt_succ_self k⟩
      let φ : (S → Bool) → ℝ := fun f ↦ if f ⟨(t, i, k), hmem⟩ then 1 else -1
      have hφ : Measurable φ :=
        (Measurable.of_discrete : Measurable fun b : Bool ↦ if b then (1 : ℝ) else -1).comp
          (measurable_pi_apply _)
      have hcomp : (fun ω ↦ g ω t i k) = fun ω ↦ φ (S.domRestrict ω) := rfl
      rw [hcomp]
      exact (hφ.comp (comap_measurable _)).stronglyMeasurable
    · exact erratum1_condExp_radVar t k i
    · have hsq : (fun ω ↦ ‖g ω t i k - 0‖ ^ 2) = fun _ ↦ (1 : ℝ) := by
        ext ω; simp only [sub_zero, Real.norm_eq_abs, sq_abs]; exact radVar_sq ω (t, i, k)
      rw [hsq, MeasureTheory.integral_const, MeasureTheory.probReal_univ]
      norm_num
  have hdual_int : ∀ t : ℕ, ∀ i : Fin 2,
      ∫ ω, ‖dualVar (Matrix.completeConsensus (Fin 2)) (1 / 100) (1 / 200) 1 (fun _ ↦ 0)
          (g ω) t i‖ ^ 2 ∂μ = 4 * ((t : ℝ) + 1) := by
    intro t i
    have hpt : (fun ω ↦
        ‖dualVar (Matrix.completeConsensus (Fin 2)) (1 / 100) (1 / 200) 1 (fun _ ↦ 0)
          (g ω) t i‖ ^ 2) =
        fun ω ↦ 4 * (∑ s ∈ Finset.range (t + 1), (-1 : ℝ) ^ (t - s) * radVar ω (s, i, 0)) ^ 2 :=
      by
      ext ω
      rw [Real.norm_eq_abs, sq_abs, dualVar_rademacher_eq]
      ring
    rw [hpt, MeasureTheory.integral_const_mul,
      integral_sum_radVar_sq (Finset.range (t + 1)) (fun s ↦ (s, i, 0))
        (fun a _ b _ hab h ↦ hab (congr_arg Prod.fst h))
        (fun s ↦ (-1 : ℝ) ^ (t - s)) (fun s _ ↦ by rw [← pow_mul, mul_comm, pow_mul]; norm_num),
      Finset.card_range, Nat.cast_add, Nat.cast_one]
  have hmean_int : ∀ t : ℕ,
      ∫ ω, ‖clientMean (dualVar (Matrix.completeConsensus (Fin 2)) (1 / 100) (1 / 200) 1
          (fun _ ↦ 0) (g ω) t)‖ ^ 2 ∂μ = 2 * ((t : ℝ) + 1) := by
    intro t
    have hpt : (fun ω ↦ ‖clientMean
        (dualVar (Matrix.completeConsensus (Fin 2)) (1 / 100) (1 / 200) 1 (fun _ ↦ 0)
          (g ω) t)‖ ^ 2) =
        fun ω ↦ (∑ p ∈ (Finset.range (t + 1) ×ˢ (Finset.univ : Finset (Fin 2))),
          (-1 : ℝ) ^ (t - p.1) * radVar ω (p.1, p.2, 0)) ^ 2 := by
      ext ω
      rw [Real.norm_eq_abs, sq_abs, clientMean_def]
      have hsum : ((2 : ℕ) : ℝ)⁻¹ • ∑ i : Fin 2,
            dualVar (Matrix.completeConsensus (Fin 2)) (1 / 100) (1 / 200) 1 (fun _ ↦ 0)
              (g ω) t i =
          ∑ p ∈ (Finset.range (t + 1) ×ˢ (Finset.univ : Finset (Fin 2))),
            (-1 : ℝ) ^ (t - p.1) * radVar ω (p.1, p.2, 0) := by
        simp_rw [dualVar_rademacher_eq]
        rw [smul_eq_mul, ← Finset.mul_sum, ← mul_assoc,
          show ((2 : ℕ) : ℝ)⁻¹ * 2 = 1 by norm_num, one_mul, Finset.sum_product_right]
      rw [hsum]
    rw [hpt, integral_sum_radVar_sq
      (Finset.range (t + 1) ×ˢ (Finset.univ : Finset (Fin 2)))
      (fun p ↦ (p.1, p.2, 0))
      (fun a _ b _ hab h ↦ by
        simp only [Prod.mk.injEq] at h
        exact hab (Prod.ext h.1 h.2.1))
      (fun p ↦ (-1 : ℝ) ^ (t - p.1))
      (fun p _ ↦ by rw [← pow_mul, mul_comm, pow_mul]; norm_num),
      Finset.card_product, Finset.card_range, Finset.card_univ, Fintype.card_fin,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    ring
  have haux6 :
      ∫ ω, ‖auxSeqW (Matrix.completeConsensus (Fin 2)) (1 / 100) (1 / 200) 1 (fun _ ↦ 0)
            (g ω) 6 -
          avgModel (Matrix.completeConsensus (Fin 2)) (1 / 100) (1 / 200) 1 (fun _ ↦ 0)
            (g ω) 6‖ ^ 2 ∂μ =
        3 * (1 / 200 : ℝ) ^ 2 := by
    have htw : totalWeight (1 / 100 : ℝ) (1 / 200) 1 = 2 := by
      rw [totalWeight_def]; norm_num
    have hpt : (fun ω ↦ ‖auxSeqW (Matrix.completeConsensus (Fin 2)) (1 / 100) (1 / 200) 1
          (fun _ ↦ 0) (g ω) 6 -
          avgModel (Matrix.completeConsensus (Fin 2)) (1 / 100) (1 / 200) 1 (fun _ ↦ 0)
            (g ω) 6‖ ^ 2) =
        fun ω ↦ ((1 / 200 : ℝ) / 2) ^ 2 *
          ‖clientMean
            (dualVar (Matrix.completeConsensus (Fin 2)) (1 / 100) (1 / 200) 1 (fun _ ↦ 0)
              (g ω) 5)‖ ^ 2 :=
      by
      ext ω
      rw [auxSeqW_def, prevDualVar_succ, htw]
      simp only [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring_nf
    rw [hpt, MeasureTheory.integral_const_mul, hmean_int 5]
    norm_num
  have hdual_int' : ∀ t : ℕ, ∀ i : Fin 2,
      ∫ ω, ‖dualVar (Matrix.completeConsensus (Fin 2)) (1 / 100) (1 / 200) 1 (fun _ ↦ 0)
          (fun t i k ↦ if ω (t, i, k) = true then (1 : ℝ) else -1) t i‖ ^ 2 ∂μ =
        4 * ((t : ℝ) + 1) := hdual_int
  have hmean_int' : ∀ t : ℕ,
      ∫ ω, ‖clientMean (dualVar (Matrix.completeConsensus (Fin 2)) (1 / 100) (1 / 200) 1
          (fun _ ↦ 0) (fun t i k ↦ if ω (t, i, k) = true then (1 : ℝ) else -1) t)‖ ^ 2 ∂μ =
        2 * ((t : ℝ) + 1) := hmean_int
  have haux6' :
      ∫ ω, ‖auxSeqW (Matrix.completeConsensus (Fin 2)) (1 / 100) (1 / 200) 1 (fun _ ↦ 0)
          (fun t i k ↦ if ω (t, i, k) = true then (1 : ℝ) else -1) 6 -
          avgModel (Matrix.completeConsensus (Fin 2)) (1 / 100) (1 / 200) 1 (fun _ ↦ 0)
            (fun t i k ↦ if ω (t, i, k) = true then (1 : ℝ) else -1) 6‖ ^ 2 ∂μ =
        3 * (1 / 200 : ℝ) ^ 2 := haux6
  refine ⟨hW, hLower, hL, hHet, hGrad, fun _ _ _ ↦ rfl, hStoch,
    by norm_num, by norm_num, by norm_num, by rw [kappaConst_def]; norm_num, ?_, ?_, ?_⟩
  · intro t i
    refine ⟨hdual_int' t i, ?_⟩
    rw [hdual_int' t i]
    have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    linarith
  · intro t
    refine ⟨hmean_int' t, ?_⟩
    rw [hmean_int' t]
    have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    linarith
  · refine ⟨haux6', ?_⟩
    rw [haux6', totalWeight_def]
    norm_num

/-! ### Erratum 2: Spurious $\lambda(\sigma_l^2 + B^2)$ in Literal Theorem 1 SAM Term -/

/-- Smooth non-convex 1D objective $f_i(x) = \sin x + 1$ on $m = 2$ clients with attained global
minimum $f^* = 0$ at $x^* = -\pi / 2$ for Erratum 2. -/
noncomputable def erratum2Obj : Fin 2 → ℝ → ℝ :=
  fun _ x ↦ Real.sin x + 1

theorem erratum2Obj_def (i : Fin 2) (x : ℝ) :
    erratum2Obj i x = Real.sin x + 1 := by rfl

@[simp] theorem erratum2Obj_apply (i : Fin 2) (x : ℝ) :
    erratum2Obj i x = Real.sin x + 1 := by rfl

/-- Exact gradient $\nabla f_i(x) = \cos x$ of `erratum2Obj`. -/
noncomputable def erratum2Grad : Fin 2 → ℝ → ℝ :=
  fun _ x ↦ Real.cos x

theorem erratum2Grad_def (i : Fin 2) (x : ℝ) :
    erratum2Grad i x = Real.cos x := by rfl

@[simp] theorem erratum2Grad_apply (i : Fin 2) (x : ℝ) :
    erratum2Grad i x = Real.cos x := by rfl

private theorem erratum2_isLSmooth : IsLSmooth 1 erratum2Obj erratum2Grad := by
  rw [isLSmooth_iff_hasFDerivAt_lipschitz]
  refine ⟨by norm_num, fun i x ↦ ?_, fun _ x y ↦ ?_⟩
  · have hd : HasDerivAt (erratum2Obj i) (erratum2Grad i x) x := by
      unfold erratum2Obj erratum2Grad
      exact (Real.hasDerivAt_sin x).add_const 1
    have hclm : ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (erratum2Grad i x) =
        innerSL ℝ (erratum2Grad i x) := by
      ext; simp
    rw [← hclm]
    exact hd.hasFDerivAt
  · have hdiff : ∀ z ∈ (Set.univ : Set ℝ), DifferentiableAt ℝ (erratum2Grad 0) z := fun z _ ↦
      (Real.hasDerivAt_cos z).differentiableAt
    have hbound : ∀ z ∈ (Set.univ : Set ℝ), ‖deriv (erratum2Grad 0) z‖ ≤ 1 := fun z _ ↦ by
      have hd : deriv (erratum2Grad 0) z = -Real.sin z := (Real.hasDerivAt_cos z).deriv
      rw [hd, Real.norm_eq_abs, abs_neg]
      exact Real.abs_sin_le_one z
    simpa only [erratum2Grad_def, norm_sub_rev, one_mul] using
      Convex.norm_image_sub_le_of_norm_deriv_le hdiff hbound convex_univ (Set.mem_univ y)
        (Set.mem_univ x)

private theorem erratum2_isGlobalLowerBound : IsGlobalLowerBound erratum2Obj 0 := by
  rw [isGlobalLowerBound_iff]
  intro x
  simp only [globalObj_def, erratum2Obj_def, Fin.sum_univ_two]
  linarith [Real.neg_one_le_sin x]

private theorem erratum2_min_attained : ∃ xStar : ℝ, globalObj erratum2Obj xStar = 0 := by
  refine ⟨-(Real.pi / 2), ?_⟩
  simp only [globalObj_def, erratum2Obj_def, Fin.sum_univ_two, Real.sin_neg, Real.sin_pi_div_two]
  norm_num

private theorem erratum2_isBoundedHeterogeneity : IsBoundedHeterogeneity 0 erratum2Grad := by
  rw [isBoundedHeterogeneity_iff]
  have hgg : ∀ x, globalGrad erratum2Grad x = Real.cos x := fun x ↦ by
    simp only [globalGrad_def, erratum2Grad_def, Fin.sum_univ_two, smul_eq_mul]
    ring
  refine ⟨le_rfl, fun i x ↦ ?_, fun x ↦ ?_⟩
  · simp only [hgg x, erratum2Grad_def, sub_self, norm_zero]
    norm_num
  · simp only [hgg x, erratum2Grad_def, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Finset.sum_const_zero, mul_zero, le_rfl]

private theorem erratum2_isBoundedGrad : IsBoundedGrad 1 erratum2Grad := by
  rw [isBoundedGrad_iff]
  refine ⟨by norm_num, fun _ x ↦ ?_⟩
  rw [erratum2Grad_def, Real.norm_eq_abs]
  exact Real.abs_cos_le_one x

private theorem erratum2_traj_zero (η_l lam : ℝ) (s : ℕ) :
    clientModel (Matrix.completeConsensus (Fin 2)) η_l lam 1 (fun _ : Fin 2 ↦ (0 : ℝ))
      (fun _ _ _ ↦ (0 : ℝ)) s = 0 ∧
    prevDualVar (Matrix.completeConsensus (Fin 2)) η_l lam 1 (fun _ : Fin 2 ↦ (0 : ℝ))
      (fun _ _ _ ↦ (0 : ℝ)) s = 0 := by
  induction s with
  | zero =>
    simp only [clientModel_zero, prevDualVar_zero]
    exact ⟨rfl, trivial⟩
  | succ s ih =>
    have hx1 : ∀ i : Fin 2,
        localIterModel (Matrix.completeConsensus (Fin 2)) η_l lam 1 (fun _ : Fin 2 ↦ (0 : ℝ))
          (fun _ _ _ ↦ (0 : ℝ)) s i 1 = 0 := fun i ↦ by
      rw [localIterModel_succ, localIterModel_zero, localPrimalStep_def, ih.1, ih.2]
      simp
    constructor
    · ext i
      rw [clientModel_succ, gossipUpdate_completeConsensus, clientMean_def]
      simp only [Fin.sum_univ_two, preCommVar_def, preCommModel_def, hx1, ih.2,
        Pi.zero_apply, smul_zero, sub_zero]
      norm_num
    · ext i
      rw [prevDualVar_succ, dualVar_def, dualUpdate_def]
      simp only [hx1, ih.1, ih.2, Pi.zero_apply, sub_zero, smul_zero]

private theorem erratum2_auxSeqW_zero_all (η_l lam : ℝ) (t : ℕ) :
    auxSeqW (Matrix.completeConsensus (Fin 2)) η_l lam 1 (fun _ : Fin 2 ↦ (0 : ℝ))
      (fun _ _ _ ↦ (0 : ℝ)) t = 0 := by
  rw [auxSeqW_def, avgModel_def, (erratum2_traj_zero η_l lam t).1,
    (erratum2_traj_zero η_l lam t).2, clientMean_zero]
  simp

private theorem erratum2_localIterModel_zero_all (η_l lam : ℝ) (t : ℕ) (i : Fin 2) (k : ℕ) :
    localIterModel (Matrix.completeConsensus (Fin 2)) η_l lam 1 (fun _ : Fin 2 ↦ (0 : ℝ))
      (fun _ _ _ ↦ (0 : ℝ)) t i k = 0 := by
  induction k with
  | zero => rw [localIterModel_zero, (erratum2_traj_zero η_l lam t).1, Pi.zero_apply]
  | succ k ih =>
    rw [localIterModel_succ, localPrimalStep_def, ih, (erratum2_traj_zero η_l lam t).1,
      (erratum2_traj_zero η_l lam t).2]
    simp

private theorem erratum2_grad_zero : ∀ i : Fin 2, erratum2Grad i 0 = 1 := fun _ ↦ by
  rw [erratum2Grad_def, Real.cos_zero]

private theorem erratum2_grad_pi_div_two : ∀ i : Fin 2, erratum2Grad i (Real.pi / 2) = 0 :=
  fun _ ↦ by rw [erratum2Grad_def, Real.cos_pi_div_two]

private theorem erratum2_globalObj_zero : globalObj erratum2Obj 0 = 1 := by
  simp only [globalObj_def, erratum2Obj_def, Fin.sum_univ_two, Real.sin_zero]
  norm_num

private theorem erratum2_lhs_eq (η_l lam : ℝ) :
    ((10 ^ 6 : ℕ) : ℝ)⁻¹ * ∑ t ∈ Finset.range (10 ^ 6),
      ∫ _ω : Unit, ‖globalGrad erratum2Grad
        (auxSeqW (Matrix.completeConsensus (Fin 2)) η_l lam 1
          (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ _ _ ↦ (0 : ℝ)) t)‖ ^ 2
        ∂(MeasureTheory.Measure.dirac ()) = 1 := by
  have hgg : ‖globalGrad erratum2Grad (0 : ℝ)‖ ^ 2 = 1 := by
    simp only [globalGrad_def, erratum2Grad_def, Fin.sum_univ_two, Real.cos_zero, smul_eq_mul]
    norm_num
  simp_rw [erratum2_auxSeqW_zero_all η_l lam, MeasureTheory.integral_dirac, hgg]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  norm_num

private theorem erratum2_isSamStochasticGrad_of_eval (η_l lam : ℝ)
    (xEval : Unit → ℕ → Fin 2 → ℕ → ℝ)
    (heval : ∀ t (i : Fin 2) k, xEval () t i k = Real.pi / 2) :
    IsSamStochasticGrad (MeasureTheory.Measure.dirac ()) (fun _ _ ↦ ⊥) (fun _ _ ↦ ⊥)
      (Matrix.completeConsensus (Fin 2)) η_l lam 1 erratum2Grad (fun _ _ ↦ (0 : ℝ)) xEval
      (fun _ _ _ _ ↦ (1 : ℝ)) (fun _ _ _ _ ↦ (0 : ℝ)) 0 := by
  rw [isSamStochasticGrad_iff, isAdaptedStochasticGrad_iff]
  refine ⟨⟨le_rfl, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ _ ↦ bot_le,
    fun _ ↦ stronglyMeasurable_const, fun _ ↦ MeasureTheory.memLp_const 0,
    fun _ _ _ ↦ stronglyMeasurable_const, fun _ _ _ ↦ MeasureTheory.memLp_const 0,
    fun t i k ↦ ?_, fun t i k ↦ ?_⟩,
    fun _ _ _ ↦ stronglyMeasurable_const, fun _ _ _ ↦ MeasureTheory.memLp_const _,
    fun t i k ↦ ?_, fun t i k ↦ ?_⟩
  · have h1 : (fun _ : Unit ↦ (0 : ℝ)) = fun ω ↦ erratum2Grad i (xEval ω t i k) := by
      funext ω; cases ω; rw [heval t i k, erratum2_grad_pi_div_two]
    rw [← h1]
    exact Filter.EventuallyEq.of_eq (MeasureTheory.condExp_const bot_le (0 : ℝ))
  · rw [MeasureTheory.integral_dirac, heval t i k, erratum2_grad_pi_div_two]
    norm_num
  · have h1 : (fun _ : Unit ↦
        erratum2Grad i (localIterModel (Matrix.completeConsensus (Fin 2)) η_l lam 1
          (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ _ _ ↦ (0 : ℝ)) t i k)) = fun _ ↦ (1 : ℝ) := by
      funext _; rw [erratum2_localIterModel_zero_all, erratum2_grad_zero]
    rw [h1]
    exact Filter.EventuallyEq.of_eq (MeasureTheory.condExp_const bot_le (1 : ℝ))
  · rw [MeasureTheory.integral_dirac, erratum2_localIterModel_zero_all, erratum2_grad_zero]
    norm_num

private theorem erratum2_rhs_lt_one :
    (1 - 0) / (10 ^ (-4 : ℤ) * kappaConst 1 (10 ^ (-4 : ℤ)) 1 * ((10 ^ 6 : ℕ) : ℝ)) +
      96 * 1 ^ 2 * (10 ^ (-4 : ℤ)) ^ 2 * ((1 : ℕ) : ℝ) ^ 2 *
          (3 * 0 ^ 2 + 2 * 0 ^ 2 + 1 ^ 2) /
        kappaConst 1 (10 ^ (-4 : ℤ)) 1 +
      3 * (10 ^ (-4 : ℤ)) ^ 2 * 1 ^ 2 *
          (1 + 384 * 1 ^ 2 * (10 ^ (-4 : ℤ)) ^ 2 * ((1 : ℕ) : ℝ) ^ 2) *
          (0 ^ 2 + 1 ^ 2) /
        kappaConst 1 (10 ^ (-4 : ℤ)) 1 +
      1 * 10 ^ (-4 : ℤ) * (0 ^ 2 + 1 ^ 2) / (2 * kappaConst 1 (10 ^ (-4 : ℤ)) 1) +
      96 * (10 ^ (-4 : ℤ)) ^ 2 * ((1 : ℕ) : ℝ) ^ 2 * 1 ^ 2 *
          (1 + 192 * 1 ^ 2 * (10 ^ (-4 : ℤ)) ^ 2 * ((1 : ℕ) : ℝ) ^ 2) *
          (3 * 0 ^ 2 + 2 * 0 ^ 2 + 4 * 1 ^ 2) /
        (kappaConst 1 (10 ^ (-4 : ℤ)) 1 * (1 - 0) ^ 2) +
      6 * (10 ^ (-4 : ℤ)) ^ 2 * 1 ^ 2 *
          (1 + 192 * 1 ^ 2 * (10 ^ (-4 : ℤ)) ^ 2 * ((1 : ℕ) : ℝ) ^ 2) *
          (0 ^ 2 + 1 ^ 2) /
        (kappaConst 1 (10 ^ (-4 : ℤ)) 1 * (1 - 0) ^ 2) +
      6 * (Real.pi / 2) ^ 2 * 10 ^ (-4 : ℤ) * 1 ^ 2 * (0 ^ 2 + 1 ^ 2) /
        kappaConst 1 (10 ^ (-4 : ℤ)) 1 < 1 := by
  rw [kappaConst_def]
  have hκ_pos : 0 < (1 / 2 - 1152 * 1 ^ 2 * (10 ^ (-4 : ℤ)) ^ 2 * ((1 : ℕ) : ℝ) ^ 2) := by
    norm_num
  have hpi : (Real.pi / 2) ^ 2 < 4 := by
    have h0 : 0 ≤ Real.pi / 2 := by positivity
    have h2 : Real.pi / 2 < 2 := by linarith [Real.pi_lt_four]
    nlinarith
  have h7 :
      6 * (Real.pi / 2) ^ 2 * 10 ^ (-4 : ℤ) * 1 ^ 2 * (0 ^ 2 + 1 ^ 2) /
          (1 / 2 - 1152 * 1 ^ 2 * (10 ^ (-4 : ℤ)) ^ 2 * ((1 : ℕ) : ℝ) ^ 2) <
        6 * 4 * 10 ^ (-4 : ℤ) * 1 ^ 2 * (0 ^ 2 + 1 ^ 2) /
          (1 / 2 - 1152 * 1 ^ 2 * (10 ^ (-4 : ℤ)) ^ 2 * ((1 : ℕ) : ℝ) ^ 2) := by
    gcongr
  have hrat :
      (1 - 0) /
          (10 ^ (-4 : ℤ) * (1 / 2 - 1152 * 1 ^ 2 * (10 ^ (-4 : ℤ)) ^ 2 * ((1 : ℕ) : ℝ) ^ 2) *
            ((10 ^ 6 : ℕ) : ℝ)) +
        96 * 1 ^ 2 * (10 ^ (-4 : ℤ)) ^ 2 * ((1 : ℕ) : ℝ) ^ 2 *
            (3 * 0 ^ 2 + 2 * 0 ^ 2 + 1 ^ 2) /
          (1 / 2 - 1152 * 1 ^ 2 * (10 ^ (-4 : ℤ)) ^ 2 * ((1 : ℕ) : ℝ) ^ 2) +
        3 * (10 ^ (-4 : ℤ)) ^ 2 * 1 ^ 2 *
            (1 + 384 * 1 ^ 2 * (10 ^ (-4 : ℤ)) ^ 2 * ((1 : ℕ) : ℝ) ^ 2) *
            (0 ^ 2 + 1 ^ 2) /
          (1 / 2 - 1152 * 1 ^ 2 * (10 ^ (-4 : ℤ)) ^ 2 * ((1 : ℕ) : ℝ) ^ 2) +
        1 * 10 ^ (-4 : ℤ) * (0 ^ 2 + 1 ^ 2) /
          (2 * (1 / 2 - 1152 * 1 ^ 2 * (10 ^ (-4 : ℤ)) ^ 2 * ((1 : ℕ) : ℝ) ^ 2)) +
        96 * (10 ^ (-4 : ℤ)) ^ 2 * ((1 : ℕ) : ℝ) ^ 2 * 1 ^ 2 *
            (1 + 192 * 1 ^ 2 * (10 ^ (-4 : ℤ)) ^ 2 * ((1 : ℕ) : ℝ) ^ 2) *
            (3 * 0 ^ 2 + 2 * 0 ^ 2 + 4 * 1 ^ 2) /
          ((1 / 2 - 1152 * 1 ^ 2 * (10 ^ (-4 : ℤ)) ^ 2 * ((1 : ℕ) : ℝ) ^ 2) * (1 - 0) ^ 2) +
        6 * (10 ^ (-4 : ℤ)) ^ 2 * 1 ^ 2 *
            (1 + 192 * 1 ^ 2 * (10 ^ (-4 : ℤ)) ^ 2 * ((1 : ℕ) : ℝ) ^ 2) *
            (0 ^ 2 + 1 ^ 2) /
          ((1 / 2 - 1152 * 1 ^ 2 * (10 ^ (-4 : ℤ)) ^ 2 * ((1 : ℕ) : ℝ) ^ 2) * (1 - 0) ^ 2) +
        6 * 4 * 10 ^ (-4 : ℤ) * 1 ^ 2 * (0 ^ 2 + 1 ^ 2) /
          (1 / 2 - 1152 * 1 ^ 2 * (10 ^ (-4 : ℤ)) ^ 2 * ((1 : ℕ) : ℝ) ^ 2) < 1 := by
    norm_num
  linarith

/-- Counterexample to the literal paper Theorem 1 bound for normalized DFedADMM-SAM
(`samEvalModel`) on a $2$-client objective with attained global minimum, due to the spurious
$\lambda(\sigma_l^2 + B^2)$ scaling on the SAM term. -/
theorem erratum2_normSam_paper_theorem1_counterexample :
    let Ω := Unit
    let μ : MeasureTheory.Measure Ω := MeasureTheory.Measure.dirac ()
    let ℱ : ℕ → ℕ → MeasurableSpace Ω := fun _ _ ↦ ⊥
    let ℱ_pert : ℕ → ℕ → MeasurableSpace Ω := fun _ _ ↦ ⊥
    let m : ℕ := 2
    let G := SimpleGraph.completeGraph (Fin m)
    let W := Matrix.completeConsensus (Fin m)
    let K : ℕ := 1
    let T : ℕ := 10 ^ 6
    let L : ℝ := 1
    let σ_g : ℝ := 0
    let σ_l : ℝ := 0
    let B : ℝ := 1
    let ρ : ℝ := Real.pi / 2
    let lam : ℝ := 10 ^ (-4 : ℤ)
    let η_l : ℝ := 10 ^ (-4 : ℤ)
    let x₀ : Ω → Fin m → ℝ := fun _ _ ↦ 0
    let g₁ : Ω → ℕ → Fin m → ℕ → ℝ := fun _ _ _ _ ↦ 1
    let g : Ω → ℕ → Fin m → ℕ → ℝ := fun _ _ _ _ ↦ 0
    let hW : IsGossipMatrix G W := isGossipMatrix_completeGraph 2
    2 ≤ m ∧
    (∃ xStar : ℝ, globalObj erratum2Obj xStar = 0) ∧
    IsGlobalLowerBound erratum2Obj 0 ∧
    IsLSmooth L erratum2Obj erratum2Grad ∧
    IsBoundedHeterogeneity σ_g erratum2Grad ∧
    IsBoundedGrad B erratum2Grad ∧
    (∀ ω (i j : Fin m), x₀ ω i = x₀ ω j) ∧
    IsSamStochasticGrad μ ℱ ℱ_pert W η_l lam K erratum2Grad x₀
      (fun ω t i k ↦ samEvalModel W η_l lam ρ K (x₀ ω) (g₁ ω) (g ω) t i k) g₁ g σ_l ∧
    0 < η_l ∧ 0 < lam ∧ η_l ≤ lam ∧ 1 ≤ K ∧ 1 ≤ T ∧
    96 * (K : ℝ) * L * η_l ≤ 1 ∧ lam / η_l ≤ (K : ℝ) ∧ 0 < kappaConst L η_l K ∧
    (∀ t : ℕ, auxSeqW W η_l lam K (x₀ ()) (g ()) t = 0) ∧
    ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ ω, ‖globalGrad erratum2Grad (auxSeqW W η_l lam K (x₀ ω) (g ω) t)‖ ^ 2 ∂μ = 1) ∧
    (∫ ω, globalObj erratum2Obj (auxSeqW W η_l lam K (x₀ ω) (g ω) 0) ∂μ - 0) /
          (lam * kappaConst L η_l K * (T : ℝ)) +
        96 * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2 * (3 * σ_g ^ 2 + 2 * σ_l ^ 2 + B ^ 2) /
          kappaConst L η_l K +
        3 * lam ^ 2 * L ^ 2 * (1 + 384 * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2) * (σ_l ^ 2 + B ^ 2) /
          kappaConst L η_l K +
        L * lam * (σ_l ^ 2 + B ^ 2) / (2 * kappaConst L η_l K) +
        96 * η_l ^ 2 * (K : ℝ) ^ 2 * L ^ 2 * (1 + 192 * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2) *
          (3 * σ_g ^ 2 + 2 * σ_l ^ 2 + 4 * B ^ 2) /
          (kappaConst L η_l K * (1 - spectralRadiusPsi hW) ^ 2) +
        6 * lam ^ 2 * L ^ 2 * (1 + 192 * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2) * (σ_l ^ 2 + B ^ 2) /
          (kappaConst L η_l K * (1 - spectralRadiusPsi hW) ^ 2) +
        6 * ρ ^ 2 * lam * L ^ 2 * (σ_l ^ 2 + B ^ 2) / kappaConst L η_l K < 1 := by
  dsimp only
  have hW :
      IsGossipMatrix (SimpleGraph.completeGraph (Fin 2)) (Matrix.completeConsensus (Fin 2)) :=
    isGossipMatrix_completeGraph 2
  have hψ : spectralRadiusPsi hW = 0 := spectralRadiusPsi_completeGraph 2
  have hSam := erratum2_isSamStochasticGrad_of_eval (10 ^ (-4 : ℤ)) (10 ^ (-4 : ℤ))
    (fun _ t i k ↦ samEvalModel (Matrix.completeConsensus (Fin 2))
      (10 ^ (-4 : ℤ)) (10 ^ (-4 : ℤ)) (Real.pi / 2) 1
      (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ _ _ ↦ (1 : ℝ)) (fun _ _ _ ↦ (0 : ℝ)) t i k)
    (fun t i k ↦ by
      rw [samEvalModel_def, erratum2_localIterModel_zero_all, samPerturb_def]
      simp)
  refine ⟨le_rfl, erratum2_min_attained, erratum2_isGlobalLowerBound, erratum2_isLSmooth,
    erratum2_isBoundedHeterogeneity, erratum2_isBoundedGrad, fun _ _ _ ↦ rfl, hSam, by norm_num,
    by norm_num, le_rfl, le_rfl, by norm_num, by norm_num, by norm_num,
    by rw [kappaConst_def]; norm_num, erratum2_auxSeqW_zero_all _ _, erratum2_lhs_eq _ _, ?_⟩
  simp_rw [erratum2_auxSeqW_zero_all, hψ, erratum2_globalObj_zero, MeasureTheory.integral_dirac]
  exact erratum2_rhs_lt_one

/-- Counterexample to the literal paper Theorem 1 bound for unnormalized DFedADMM-SAM
(`samEvalModelUnnorm`) on a $2$-client objective with attained global minimum, due to the spurious
$\lambda(\sigma_l^2 + B^2)$ scaling on the SAM term. -/
theorem erratum2_unnormSam_paper_theorem1_counterexample :
    let Ω := Unit
    let μ : MeasureTheory.Measure Ω := MeasureTheory.Measure.dirac ()
    let ℱ : ℕ → ℕ → MeasurableSpace Ω := fun _ _ ↦ ⊥
    let ℱ_pert : ℕ → ℕ → MeasurableSpace Ω := fun _ _ ↦ ⊥
    let m : ℕ := 2
    let G := SimpleGraph.completeGraph (Fin m)
    let W := Matrix.completeConsensus (Fin m)
    let K : ℕ := 1
    let T : ℕ := 10 ^ 6
    let L : ℝ := 1
    let σ_g : ℝ := 0
    let σ_l : ℝ := 0
    let B : ℝ := 1
    let ρ : ℝ := Real.pi / 2
    let lam : ℝ := 10 ^ (-4 : ℤ)
    let η_l : ℝ := 10 ^ (-4 : ℤ)
    let x₀ : Ω → Fin m → ℝ := fun _ _ ↦ 0
    let g₁ : Ω → ℕ → Fin m → ℕ → ℝ := fun _ _ _ _ ↦ 1
    let g : Ω → ℕ → Fin m → ℕ → ℝ := fun _ _ _ _ ↦ 0
    let hW : IsGossipMatrix G W := isGossipMatrix_completeGraph 2
    2 ≤ m ∧
    (∃ xStar : ℝ, globalObj erratum2Obj xStar = 0) ∧
    IsGlobalLowerBound erratum2Obj 0 ∧
    IsLSmooth L erratum2Obj erratum2Grad ∧
    IsBoundedHeterogeneity σ_g erratum2Grad ∧
    IsBoundedGrad B erratum2Grad ∧
    (∀ ω (i j : Fin m), x₀ ω i = x₀ ω j) ∧
    IsSamStochasticGrad μ ℱ ℱ_pert W η_l lam K erratum2Grad x₀
      (fun ω t i k ↦ samEvalModelUnnorm W η_l lam ρ K (x₀ ω) (g₁ ω) (g ω) t i k) g₁ g σ_l ∧
    0 < η_l ∧ 0 < lam ∧ η_l ≤ lam ∧ 1 ≤ K ∧ 1 ≤ T ∧
    96 * (K : ℝ) * L * η_l ≤ 1 ∧ lam / η_l ≤ (K : ℝ) ∧ 0 < kappaConst L η_l K ∧
    (∀ t : ℕ, auxSeqW W η_l lam K (x₀ ()) (g ()) t = 0) ∧
    ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ ω, ‖globalGrad erratum2Grad (auxSeqW W η_l lam K (x₀ ω) (g ω) t)‖ ^ 2 ∂μ = 1) ∧
    (∫ ω, globalObj erratum2Obj (auxSeqW W η_l lam K (x₀ ω) (g ω) 0) ∂μ - 0) /
          (lam * kappaConst L η_l K * (T : ℝ)) +
        96 * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2 * (3 * σ_g ^ 2 + 2 * σ_l ^ 2 + B ^ 2) /
          kappaConst L η_l K +
        3 * lam ^ 2 * L ^ 2 * (1 + 384 * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2) * (σ_l ^ 2 + B ^ 2) /
          kappaConst L η_l K +
        L * lam * (σ_l ^ 2 + B ^ 2) / (2 * kappaConst L η_l K) +
        96 * η_l ^ 2 * (K : ℝ) ^ 2 * L ^ 2 * (1 + 192 * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2) *
          (3 * σ_g ^ 2 + 2 * σ_l ^ 2 + 4 * B ^ 2) /
          (kappaConst L η_l K * (1 - spectralRadiusPsi hW) ^ 2) +
        6 * lam ^ 2 * L ^ 2 * (1 + 192 * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2) * (σ_l ^ 2 + B ^ 2) /
          (kappaConst L η_l K * (1 - spectralRadiusPsi hW) ^ 2) +
        6 * ρ ^ 2 * lam * L ^ 2 * (σ_l ^ 2 + B ^ 2) / kappaConst L η_l K < 1 := by
  dsimp only
  have hW :
      IsGossipMatrix (SimpleGraph.completeGraph (Fin 2)) (Matrix.completeConsensus (Fin 2)) :=
    isGossipMatrix_completeGraph 2
  have hψ : spectralRadiusPsi hW = 0 := spectralRadiusPsi_completeGraph 2
  have hSam := erratum2_isSamStochasticGrad_of_eval (10 ^ (-4 : ℤ)) (10 ^ (-4 : ℤ))
    (fun _ t i k ↦ samEvalModelUnnorm (Matrix.completeConsensus (Fin 2))
      (10 ^ (-4 : ℤ)) (10 ^ (-4 : ℤ)) (Real.pi / 2) 1
      (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ _ _ ↦ (1 : ℝ)) (fun _ _ _ ↦ (0 : ℝ)) t i k)
    (fun t i k ↦ by
      rw [samEvalModelUnnorm_def, erratum2_localIterModel_zero_all, samPerturbUnnorm_def]
      simp)
  refine ⟨le_rfl, erratum2_min_attained, erratum2_isGlobalLowerBound, erratum2_isLSmooth,
    erratum2_isBoundedHeterogeneity, erratum2_isBoundedGrad, fun _ _ _ ↦ rfl, hSam, by norm_num,
    by norm_num, le_rfl, le_rfl, by norm_num, by norm_num, by norm_num,
    by rw [kappaConst_def]; norm_num, erratum2_auxSeqW_zero_all _ _, erratum2_lhs_eq _ _, ?_⟩
  simp_rw [erratum2_auxSeqW_zero_all, hψ, erratum2_globalObj_zero, MeasureTheory.integral_dirac]
  exact erratum2_rhs_lt_one

/-! ### Erratum 3: Lemma 6 Inductive Step Inequality -/

/-- Counterexample to Lemma 6's inductive coefficient inequality (`tex/7-proof.tex:159-162`) at
$K = 3, L = 1, \lambda = 1/100, \eta_l = 1/300$. -/
theorem erratum3_lemma6_inductive_step_counterexample :
    let K : ℕ := 3
    let L : ℝ := 1
    let lam : ℝ := 1 / 100
    let η_l : ℝ := 1 / 300
    0 < η_l ∧ η_l ≤ lam ∧ η_l < 1 / (6 * L * (K : ℝ)) ∧
      96 * (K : ℝ) * L * η_l ≤ 1 ∧ lam / η_l ≤ (K : ℝ) ∧
      1 + 1 / ((K : ℝ) - 1) <
        (1 + (2 * (K : ℝ) - 1)) * (1 - η_l / lam) ^ 2 +
          (1 + 1 / (2 * (K : ℝ) - 1)) * 6 * η_l ^ 2 * L ^ 2 := by
  dsimp only
  norm_num

/-! ### Erratum 4: Algorithm 1 Same-Minibatch SAM Reuse Bias -/

private theorem erratum4_denom_pos (x : ℝ) : 0 < 1 + (x - 1) ^ 2 := by positivity

private theorem erratum4_hasDerivAt (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (1 + (y - 1) ^ 2)⁻¹) (-2 * (x - 1) / (1 + (x - 1) ^ 2) ^ 2) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ y - 1) 1 x := (hasDerivAt_id x).sub_const 1
  have hsq : HasDerivAt (fun y : ℝ ↦ (y - 1) ^ 2) (2 * (x - 1)) x := by
    convert h1.fun_pow 2 using 1
    ring
  have hd : HasDerivAt (fun y : ℝ ↦ 1 + (y - 1) ^ 2) (2 * (x - 1)) x := hsq.const_add 1
  convert HasDerivAt.inv hd (erratum4_denom_pos x).ne' using 1
  ring

/-- Sample loss $F(x; b)$ on `Bool` for Erratum 4. -/
noncomputable def erratum4SampleObj (x : ℝ) (b : Bool) : ℝ :=
  if b then (1 + (x - 1) ^ 2)⁻¹ else -(1 + (x - 1) ^ 2)⁻¹

theorem erratum4SampleObj_def (x : ℝ) (b : Bool) :
    erratum4SampleObj x b = if b then (1 + (x - 1) ^ 2)⁻¹ else -(1 + (x - 1) ^ 2)⁻¹ := by rfl

/-- Exact sample gradient $\nabla F(x; b)$ of `erratum4SampleObj` on `Bool`. -/
noncomputable def erratum4SampleGrad (x : ℝ) (b : Bool) : ℝ :=
  if b then -2 * (x - 1) / (1 + (x - 1) ^ 2) ^ 2 else 2 * (x - 1) / (1 + (x - 1) ^ 2) ^ 2

theorem erratum4SampleGrad_def (x : ℝ) (b : Bool) :
    erratum4SampleGrad x b =
      if b then -2 * (x - 1) / (1 + (x - 1) ^ 2) ^ 2 else 2 * (x - 1) / (1 + (x - 1) ^ 2) ^ 2 := by
  rfl

/-- Reusing the same minibatch $\varepsilon_{i,k}^t$ across the SAM ascent and descent evaluations
in Algorithm 1 (`tex/3-methodology.tex:119-121, 143`) yields a strictly biased stochastic
gradient at $x_0 = 0, \rho = 1$. -/
theorem erratum4_same_minibatch_bias_counterexample :
    let μ := uniformBoolMeasure
    let f : ℝ → ℝ := fun x ↦ ∫ b, erratum4SampleObj x b ∂μ
    let gradF : ℝ → ℝ := fun _ ↦ 0
    let xPert : Bool → ℝ := fun b ↦ samPerturb 1 0 (erratum4SampleGrad 0 b)
    (∀ b : Bool, ∀ x : ℝ, HasDerivAt (fun y ↦ erratum4SampleObj y b) (erratum4SampleGrad x b) x) ∧
    (∀ x : ℝ, f x = 0) ∧
    (∀ x : ℝ, ∫ b, erratum4SampleGrad x b ∂μ = gradF x) ∧
    (∫ b, erratum4SampleGrad (xPert b) b ∂μ = -(2 / 25 : ℝ)) ∧
    (∫ b, erratum4SampleGrad (xPert b) b ∂μ ≠ ∫ b, gradF (xPert b) ∂μ) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro b x
    cases b <;> simp only [erratum4SampleObj_def, erratum4SampleGrad_def, ↓reduceIte,
      Bool.false_eq_true]
    · convert (erratum4_hasDerivAt x).neg using 1; ring
    · exact erratum4_hasDerivAt x
  · intro x
    rw [integral_uniformBoolMeasure]
    simp only [erratum4SampleObj_def, ↓reduceIte, Bool.false_eq_true]
    ring
  · intro x
    rw [integral_uniformBoolMeasure]
    simp only [erratum4SampleGrad_def, ↓reduceIte, Bool.false_eq_true]
    ring
  · rw [integral_uniformBoolMeasure]
    simp only [samPerturb_def, erratum4SampleGrad_def, ↓reduceIte, Bool.false_eq_true]
    norm_num
  · rw [integral_uniformBoolMeasure]
    simp only [samPerturb_def, erratum4SampleGrad_def, ↓reduceIte, Bool.false_eq_true]
    have : MeasureTheory.IsProbabilityMeasure uniformBoolMeasure :=
      isProbabilityMeasure_uniformBoolMeasure
    rw [MeasureTheory.integral_zero]
    norm_num

end Papers.arxiv_2308_08290
