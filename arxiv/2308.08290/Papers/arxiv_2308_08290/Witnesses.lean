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

public import Papers.arxiv_2308_08290.AsymptoticRates
public import TauCeti.Probability.Independence.InfinitePi
public import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Probability.ConditionalExpectation

/-!
# Intended-Domain Non-Vacuity Witnesses

This module constructs an explicit non-degenerate decentralized federated stochastic non-convex
optimization instance on $E = \mathbb{R}$ with $m = 4$ clients communicating over the sparse
$4$-cycle gossip matrix `ring4GossipMatrix` ($\psi = 1 / 2 \in (0, 1)$,
`SimpleGraph.cycleGraph 4 ≠ ⊤`), smooth heterogeneous local objectives
$f_i(x) = c_i \sin x$ ($c = (2, 1, 2, 1)$, $L = 2 > 0$, $\sigma_g = 1/2 > 0$, $B = 2 > 0$,
$f^* = -3/2$, initial suboptimality $\Delta_0 = 3/2 > 0$), and independent Bernoulli($1/2$)
Rademacher stochastic gradient noise ($\sigma_l = 1 > 0$) realized via `Measure.infinitePi`.

It jointly instantiates all hypotheses of the main convergence theorems for oracle-driven
normalized DFedADMM-SAM (`dfedAdmmOracle_convergence`, `dfedAdmmSam_convergence`), unnormalized
DFedADMM-SAM (`dfedAdmmSamUnnorm_convergence`), and DFedADMM (`dfedAdmm_convergence`), as well as
the non-asymptotic Corollary 1 and asymptotic $\mathcal{O}(\cdot)$ / $\mathcal{O}(\epsilon^{-2})$
Remark 1 complexity theorems.

## Main declarations

- `Papers.arxiv_2308_08290.witnessObj`, `Papers.arxiv_2308_08290.witnessGrad`,
  `Papers.arxiv_2308_08290.witnessMeasure`, `Papers.arxiv_2308_08290.witnessGradSample`:
  concrete non-degenerate $4$-client sparse-ring problem and Rademacher stochastic oracle.
- `Papers.arxiv_2308_08290.witness_theorem1_joint_nonvacuous`:
  joint non-vacuity witness for `dfedAdmmOracle_convergence`, `dfedAdmmSam_convergence`,
  `dfedAdmmSamUnnorm_convergence`, and `dfedAdmm_convergence` on the same sparse-ring instance.
- `Papers.arxiv_2308_08290.witness_corollary1_and_remark1_joint_nonvacuous`:
  joint non-vacuity witness for Corollary 1 non-asymptotic bounds, Remark 1 dominant
  $\mathcal{O}(1/\sqrt{T})$ rates, and $\mathcal{O}(\epsilon^{-2})$ complexity bounds.
-/

public section

open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2308_08290

open MeasureTheory ProbabilityTheory

/-! ### Sparse 4-Client Heterogeneous Non-Convex Objectives -/

/-- Client scale coefficients $(2, 1, 2, 1)$ on the $4$-client ring. -/
def witnessCoeff (i : Fin 4) : ℝ := if i.val % 2 = 0 then 2 else 1

/-- Local objectives $f_i(x) = c_i \sin x$ on $E = \mathbb{R}$. -/
noncomputable def witnessObj (i : Fin 4) (x : ℝ) : ℝ := witnessCoeff i * Real.sin x

/-- Local gradients $\nabla f_i(x) = c_i \cos x$ on $E = \mathbb{R}$. -/
noncomputable def witnessGrad (i : Fin 4) (x : ℝ) : ℝ := witnessCoeff i * Real.cos x

private lemma abs_witnessCoeff_le (i : Fin 4) : |witnessCoeff i| ≤ 2 := by
  fin_cases i <;> norm_num [witnessCoeff]

/-- Global objective $f(x) = \frac{3}{2} \sin x$. -/
theorem witness_globalObj_eq (x : ℝ) : globalObj witnessObj x = (3 / 2 : ℝ) * Real.sin x := by
  simp only [globalObj_def, Fin.sum_univ_four, witnessObj, witnessCoeff]
  norm_num; ring

/-- Global gradient $\nabla f(x) = \frac{3}{2} \cos x$. -/
theorem witness_globalGrad_eq (x : ℝ) : globalGrad witnessGrad x = (3 / 2 : ℝ) * Real.cos x := by
  simp only [globalGrad_def, Fin.sum_univ_four, witnessGrad, witnessCoeff, smul_eq_mul]
  norm_num; ring

/-- Uniform lower bound $f(x) \ge -\frac{3}{2}$. -/
theorem witness_globalLowerBound : IsGlobalLowerBound witnessObj (-(3 / 2 : ℝ)) := by
  rw [isGlobalLowerBound_iff]
  intro x
  rw [witness_globalObj_eq]
  linarith [Real.neg_one_le_sin x]

/-- $2$-smoothness of `witnessObj` with gradient `witnessGrad`. -/
theorem witness_isLSmooth : IsLSmooth 2 witnessObj witnessGrad := by
  refine (isLSmooth_iff_hasFDerivAt_lipschitz 2 witnessObj witnessGrad).mpr
    ⟨by norm_num, ?_, ?_⟩
  · intro i x
    have hd : HasDerivAt (witnessObj i) (witnessGrad i x) x := by
      unfold witnessObj witnessGrad
      exact (Real.hasDerivAt_sin x).const_mul (witnessCoeff i)
    have hclm : ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (witnessGrad i x) =
        innerSL ℝ (witnessGrad i x) := by
      ext; simp
    rw [← hclm]
    exact hd.hasFDerivAt
  · intro i x y
    have hdiff : ∀ z ∈ (Set.univ : Set ℝ), DifferentiableAt ℝ (witnessGrad i) z := fun z _ ↦
      ((Real.hasDerivAt_cos z).const_mul (witnessCoeff i)).differentiableAt
    have hbound : ∀ z ∈ (Set.univ : Set ℝ), ‖deriv (witnessGrad i) z‖ ≤ 2 := fun z _ ↦ by
      have hd : deriv (witnessGrad i) z = witnessCoeff i * (-Real.sin z) :=
        ((Real.hasDerivAt_cos z).const_mul (witnessCoeff i)).deriv
      rw [hd, Real.norm_eq_abs, abs_mul, abs_neg]
      exact (mul_le_mul (abs_witnessCoeff_le i) (Real.abs_sin_le_one z)
        (abs_nonneg _) (by norm_num)).trans (by norm_num)
    simpa only [norm_sub_rev] using
      Convex.norm_image_sub_le_of_norm_deriv_le hdiff hbound convex_univ (Set.mem_univ y)
        (Set.mem_univ x)

/-- Bounded heterogeneity with $\sigma_g = \frac{1}{2} > 0$. -/
theorem witness_isBoundedHeterogeneity : IsBoundedHeterogeneity (1 / 2 : ℝ) witnessGrad := by
  rw [isBoundedHeterogeneity_iff]
  refine ⟨by norm_num, ?_, ?_⟩
  · intro i x
    have hdiff : witnessGrad i x - globalGrad witnessGrad x =
        (witnessCoeff i - 3 / 2) * Real.cos x := by
      rw [witness_globalGrad_eq, witnessGrad]; ring
    have hc : (witnessCoeff i - 3 / 2) ^ 2 = 1 / 4 := by
      fin_cases i <;> norm_num [witnessCoeff]
    rw [hdiff, Real.norm_eq_abs, sq_abs, mul_pow, hc]
    have hcos : Real.cos x ^ 2 ≤ 1 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (Real.abs_cos_le_one x) 2
    nlinarith
  · intro x
    have hm : ∀ i : Fin 4, ‖witnessGrad i x - globalGrad witnessGrad x‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      intro i
      have hdiff : witnessGrad i x - globalGrad witnessGrad x =
          (witnessCoeff i - 3 / 2) * Real.cos x := by
        rw [witness_globalGrad_eq, witnessGrad]; ring
      have hc : (witnessCoeff i - 3 / 2) ^ 2 = 1 / 4 := by
        fin_cases i <;> norm_num [witnessCoeff]
      rw [hdiff, Real.norm_eq_abs, sq_abs, mul_pow, hc]
      have hcos : Real.cos x ^ 2 ≤ 1 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (Real.abs_cos_le_one x) 2
      nlinarith
    calc
      (4 : ℝ)⁻¹ * ∑ i : Fin 4, ‖witnessGrad i x - globalGrad witnessGrad x‖ ^ 2
        ≤ (4 : ℝ)⁻¹ * ∑ _i : Fin 4, (1 / 2 : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hm i) (by norm_num)
      _ = (1 / 2 : ℝ) ^ 2 := by simp

/-- Bounded gradients with $B = 2 > 0$. -/
theorem witness_isBoundedGrad : IsBoundedGrad 2 witnessGrad := by
  rw [isBoundedGrad_iff]
  refine ⟨by norm_num, fun i x ↦ ?_⟩
  rw [witnessGrad, Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul (abs_witnessCoeff_le i) (Real.abs_cos_le_one x)
    (abs_nonneg _) (by norm_num)).trans (by norm_num)

/-! ### Independent Bernoulli(1/2) Rademacher Minibatch Space and Filtration -/

/-- Index space `(round, client, localStep, isDescent)` for independent ascent and descent
minibatch Rademacher random variables. -/
abbrev WitnessIdx : Type := ℕ × Fin 4 × ℕ × Bool

/-- Sample space of independent Rademacher bits. -/
abbrev WitnessSampleSpace : Type := WitnessIdx → Bool

/-- Infinite product probability measure on `WitnessSampleSpace` with fair Bernoulli($1/2$)
coordinates. -/
noncomputable def witnessMeasure : Measure WitnessSampleSpace :=
  Measure.infinitePi
    (fun _ : WitnessIdx ↦ ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num⟩)

/-- `witnessMeasure` is a probability measure as an infinite product of Bernoulli($1/2$)
measures. -/
instance instIsProbabilityMeasureWitnessMeasure : IsProbabilityMeasure witnessMeasure := by
  unfold witnessMeasure; infer_instance

/-- Symmetric $\pm 1$ Rademacher noise variable. -/
def witnessRademacher (b : Bool) : ℝ := if b then 1 else -1

@[simp] lemma witnessRademacher_sq (b : Bool) : witnessRademacher b ^ 2 = 1 := by
  cases b <;> norm_num [witnessRademacher]

private lemma integral_witnessRademacher_bool :
    ∫ b : Bool, witnessRademacher b
      ∂(ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num⟩) = 0 := by
  rw [ProbabilityTheory.integral_bernoulliMeasure]
  norm_num [witnessRademacher, smul_eq_mul]

private lemma integral_witnessRademacher_eval (q : WitnessIdx) :
    ∫ ω : WitnessSampleSpace, witnessRademacher (ω q) ∂witnessMeasure = 0 := by
  have hmap : Measure.map (fun ω : WitnessSampleSpace ↦ ω q) witnessMeasure =
      ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num⟩ :=
    Measure.infinitePi_map_eval
      (fun _ : WitnessIdx ↦ ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num⟩) q
  have hint : ∫ y : Bool, witnessRademacher y ∂(Measure.map (fun ω ↦ ω q) witnessMeasure) =
      ∫ ω : WitnessSampleSpace, witnessRademacher (ω q) ∂witnessMeasure :=
    integral_map (measurable_pi_apply q).aemeasurable
      ((Measurable.of_discrete : Measurable witnessRademacher).aestronglyMeasurable)
  rw [hmap, integral_witnessRademacher_bool] at hint
  exact hint.symm

/-- Stochastic gradient oracle $g_i(x; b) = \nabla f_i(x) + \varepsilon_b$ with unit variance
($\sigma_l = 1$). -/
noncomputable def witnessGradSample (i : Fin 4) (x : ℝ) (b : Bool) : ℝ :=
  witnessGrad i x + witnessRademacher b

/-- Deterministic zero consensus initialization $x_0 \equiv 0$. -/
def witnessX0 (_ : WitnessSampleSpace) (_ : Fin 4) : ℝ := 0

/-- Ascent minibatch bit $\varepsilon_{i,k}^{t,1} = \omega(t, i, k, \mathrm{false})$. -/
def witnessAscentBit (ω : WitnessSampleSpace) (t : ℕ) (i : Fin 4) (k : ℕ) : Bool :=
  ω (t, i, k, false)

/-- Descent minibatch bit $\varepsilon_{i,k}^{t,2} = \omega(t, i, k, \mathrm{true})$. -/
def witnessDescentBit (ω : WitnessSampleSpace) (t : ℕ) (i : Fin 4) (k : ℕ) : Bool :=
  ω (t, i, k, true)

/-- Coordinate subset visible prior to local step $k$ of round $t$. -/
def witnessPreSet (t k : ℕ) : Set WitnessIdx :=
  { q | q.1 < t ∨ (q.1 = t ∧ q.2.2.1 < k) }

/-- Coordinate subset visible after ascent step $(t, k)$ and prior to descent sampling. -/
def witnessEvalSet (t k : ℕ) : Set WitnessIdx :=
  witnessPreSet t k ∪ { q | q.1 = t ∧ q.2.2.1 = k ∧ q.2.2.2 = false }

/-- Sub-$\sigma$-algebra prior to local step $k$ of round $t$. -/
@[instance_reducible]
def witnessPreSigma (t k : ℕ) : MeasurableSpace WitnessSampleSpace :=
  MeasurableSpace.comap (fun ω : WitnessSampleSpace ↦ (witnessPreSet t k).domRestrict ω)
    MeasurableSpace.pi

/-- Sub-$\sigma$-algebra prior to descent gradient sampling at step $(t, k)$. -/
@[instance_reducible]
def witnessEvalSigma (t k : ℕ) : MeasurableSpace WitnessSampleSpace :=
  MeasurableSpace.comap (fun ω : WitnessSampleSpace ↦ (witnessEvalSet t k).domRestrict ω)
    MeasurableSpace.pi

private lemma witnessPreSet_subset_evalSet (t k : ℕ) :
    witnessPreSet t k ⊆ witnessEvalSet t k :=
  Set.subset_union_left

private lemma witnessEvalSet_subset_preSet_succ (t k : ℕ) :
    witnessEvalSet t k ⊆ witnessPreSet t (k + 1) := by
  rintro q (hq | ⟨ht, hk, _⟩)
  · rcases hq with h1 | ⟨h1, h2⟩
    · exact Or.inl h1
    · exact Or.inr ⟨h1, Nat.lt_succ_of_lt h2⟩
  · exact Or.inr ⟨ht, by omega⟩

private lemma witnessPreSet_subset_next_round (t K : ℕ) :
    witnessPreSet t K ⊆ witnessPreSet (t + 1) 0 := by
  rintro q (h1 | ⟨h1, _⟩)
  · exact Or.inl (Nat.lt_succ_of_lt h1)
  · exact Or.inl (by omega)

private lemma witnessPreSet_mono_k (t : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    witnessPreSet t k₁ ⊆ witnessPreSet t k₂ := by
  rintro q (h1 | ⟨h1, h2⟩)
  · exact Or.inl h1
  · exact Or.inr ⟨h1, lt_of_lt_of_le h2 hk⟩

private lemma not_mem_witnessPreSet_ascent (t : ℕ) (i : Fin 4) (k : ℕ) :
    (t, i, k, false) ∉ witnessPreSet t k := by
  rintro (h | ⟨_, h⟩) <;> dsimp only at h <;> omega

private lemma not_mem_witnessEvalSet_descent (t : ℕ) (i : Fin 4) (k : ℕ) :
    (t, i, k, true) ∉ witnessEvalSet t k := by
  rintro ((h | ⟨_, h⟩) | ⟨_, _, h⟩)
  · dsimp only at h; omega
  · dsimp only at h; omega
  · cases h

private lemma comap_domRestrict_le_of_subset {S T : Set WitnessIdx} (hST : S ⊆ T) :
    MeasurableSpace.comap (fun ω : WitnessSampleSpace ↦ S.domRestrict ω) MeasurableSpace.pi ≤
      MeasurableSpace.comap (fun ω : WitnessSampleSpace ↦ T.domRestrict ω) MeasurableSpace.pi := by
  let proj : (T → Bool) → (S → Bool) := fun f s ↦ f ⟨s.1, hST s.2⟩
  have hcomp : (fun ω : WitnessSampleSpace ↦ S.domRestrict ω) =
      proj ∘ (fun ω : WitnessSampleSpace ↦ T.domRestrict ω) := rfl
  have hproj : Measurable proj := measurable_pi_iff.mpr fun s ↦ measurable_pi_apply _
  rw [hcomp, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hproj.comap_le

private lemma comap_domRestrict_le_ambient (S : Set WitnessIdx) :
    MeasurableSpace.comap (fun ω : WitnessSampleSpace ↦ S.domRestrict ω) MeasurableSpace.pi ≤
      (MeasurableSpace.pi : MeasurableSpace WitnessSampleSpace) := by
  have hm : Measurable (fun ω : WitnessSampleSpace ↦ S.domRestrict ω) :=
    measurable_pi_iff.mpr fun s ↦ measurable_pi_apply s.1
  exact hm.comap_le

private lemma measurable_coord_domRestrict {S : Set WitnessIdx} {q : WitnessIdx} (hq : q ∈ S) :
    Measurable[MeasurableSpace.comap (fun ω : WitnessSampleSpace ↦ S.domRestrict ω)
      MeasurableSpace.pi] (fun ω : WitnessSampleSpace ↦ ω q) := by
  let proj : (S → Bool) → Bool := fun f ↦ f ⟨q, hq⟩
  have hcomp : (fun ω : WitnessSampleSpace ↦ ω q) =
      proj ∘ (fun ω : WitnessSampleSpace ↦ S.domRestrict ω) := rfl
  have hproj : Measurable proj := measurable_pi_apply _
  rw [hcomp]
  exact hproj.comp (measurable_iff_comap_le.mpr le_rfl)

private lemma condExp_rademacher_indep {S : Set WitnessIdx} {q : WitnessIdx} (hq : q ∉ S) :
    witnessMeasure[fun ω : WitnessSampleSpace ↦ witnessRademacher (ω q) |
        MeasurableSpace.comap (fun ω : WitnessSampleSpace ↦ S.domRestrict ω)
          MeasurableSpace.pi] =ᵐ[witnessMeasure] fun _ ↦ 0 := by
  let phi : (({q} : Set WitnessIdx) → Bool) → ℝ :=
    fun r ↦ witnessRademacher (r ⟨q, Set.mem_singleton q⟩)
  have hle₁ : MeasurableSpace.comap (fun ω : WitnessSampleSpace ↦
      phi (({q} : Set WitnessIdx).domRestrict ω)) inferInstance ≤
      (MeasurableSpace.pi : MeasurableSpace WitnessSampleSpace) :=
    ((Measurable.of_discrete : Measurable witnessRademacher).comp (measurable_pi_apply q)).comap_le
  have hle₂ : MeasurableSpace.comap (fun ω : WitnessSampleSpace ↦ S.domRestrict ω)
      MeasurableSpace.pi ≤ (MeasurableSpace.pi : MeasurableSpace WitnessSampleSpace) :=
    comap_domRestrict_le_ambient S
  have hdisj : Disjoint ({q} : Set WitnessIdx) S := by
    rw [Set.disjoint_singleton_left]; exact hq
  have hindepFun : IndepFun (fun ω : WitnessSampleSpace ↦ ({q} : Set WitnessIdx).domRestrict ω)
      (fun ω : WitnessSampleSpace ↦ S.domRestrict ω) witnessMeasure :=
    TauCeti.Probability.indepFun_domRestrict_infinitePi
      (fun _ : WitnessIdx ↦ ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num⟩)
      hdisj
  have hindepComp : IndepFun
      (fun ω : WitnessSampleSpace ↦ phi (({q} : Set WitnessIdx).domRestrict ω))
      (fun ω : WitnessSampleSpace ↦ S.domRestrict ω) witnessMeasure :=
    hindepFun.comp (Measurable.of_discrete : Measurable phi) measurable_id
  have hmeas : Measurable[MeasurableSpace.comap (fun ω : WitnessSampleSpace ↦
      phi (({q} : Set WitnessIdx).domRestrict ω)) inferInstance]
      (fun ω : WitnessSampleSpace ↦ witnessRademacher (ω q)) :=
    measurable_iff_comap_le.mpr le_rfl
  have hsm : StronglyMeasurable[MeasurableSpace.comap (fun ω : WitnessSampleSpace ↦
      phi (({q} : Set WitnessIdx).domRestrict ω)) inferInstance]
      (fun ω : WitnessSampleSpace ↦ witnessRademacher (ω q)) :=
    hmeas.stronglyMeasurable
  have hce := @MeasureTheory.condExp_indep_eq WitnessSampleSpace ℝ _ _ _
    (MeasurableSpace.comap (fun ω : WitnessSampleSpace ↦
      phi (({q} : Set WitnessIdx).domRestrict ω)) inferInstance)
    (MeasurableSpace.comap (fun ω : WitnessSampleSpace ↦ S.domRestrict ω) MeasurableSpace.pi)
    MeasurableSpace.pi witnessMeasure (fun ω ↦ witnessRademacher (ω q))
    hle₁ hle₂ inferInstance hsm hindepComp
  filter_upwards [hce] with ω hω
  rw [hω, integral_witnessRademacher_eval q]

private lemma measurable_samPerturb (ρ : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ samPerturb ρ p.1 p.2) := by
  simp_rw [samPerturb_def, smul_eq_mul]
  exact measurable_fst.add ((measurable_const.div measurable_snd.norm).mul measurable_snd)

private lemma measurable_samPerturbUnnorm (ρ : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ samPerturbUnnorm ρ p.1 p.2) := by
  simp_rw [samPerturbUnnorm_def, smul_eq_mul]
  exact measurable_fst.add (measurable_const.mul measurable_snd)

private lemma continuous_witnessGrad (i : Fin 4) : Continuous (witnessGrad i) := by
  unfold witnessGrad; fun_prop

private lemma measurable_witness_oracle_all (pert : ℝ → ℝ → ℝ → ℝ)
    (hpert_meas : ∀ r : ℝ, Measurable (fun p : ℝ × ℝ ↦ pert r p.1 p.2))
    (η_l lam ρ : ℝ) (K : ℕ) (t : ℕ) :
    (∀ i : Fin 4, Measurable[witnessPreSigma t 0] (fun ω ↦
      (dfedAdmmOraclePair pert witnessGradSample ring4GossipMatrix η_l lam ρ K
        (witnessX0 ω) (witnessAscentBit ω) (witnessDescentBit ω) t).1 i)) ∧
    (∀ i : Fin 4, Measurable[witnessPreSigma t 0] (fun ω ↦
      (dfedAdmmOraclePair pert witnessGradSample ring4GossipMatrix η_l lam ρ K
        (witnessX0 ω) (witnessAscentBit ω) (witnessDescentBit ω) t).2 i)) := by
  have hlocal : ∀ (s : ℕ)
      (hx : ∀ i : Fin 4, Measurable[witnessPreSigma s 0] (fun ω ↦
        (dfedAdmmOraclePair pert witnessGradSample ring4GossipMatrix η_l lam ρ K
          (witnessX0 ω) (witnessAscentBit ω) (witnessDescentBit ω) s).1 i))
      (hg : ∀ i : Fin 4, Measurable[witnessPreSigma s 0] (fun ω ↦
        (dfedAdmmOraclePair pert witnessGradSample ring4GossipMatrix η_l lam ρ K
          (witnessX0 ω) (witnessAscentBit ω) (witnessDescentBit ω) s).2 i))
      (k : ℕ) (i : Fin 4),
      Measurable[witnessPreSigma s k] (fun ω ↦
        localOracleIter pert (witnessGradSample i) η_l lam ρ
          ((dfedAdmmOraclePair pert witnessGradSample ring4GossipMatrix η_l lam ρ K
            (witnessX0 ω) (witnessAscentBit ω) (witnessDescentBit ω) s).1 i)
          ((dfedAdmmOraclePair pert witnessGradSample ring4GossipMatrix η_l lam ρ K
            (witnessX0 ω) (witnessAscentBit ω) (witnessDescentBit ω) s).2 i)
          (witnessAscentBit ω s i) (witnessDescentBit ω s i) k) := by
    intro s hx hg k i
    let xInit : WitnessSampleSpace → ℝ := fun ω ↦
      (dfedAdmmOraclePair pert witnessGradSample ring4GossipMatrix η_l lam ρ K
        (witnessX0 ω) (witnessAscentBit ω) (witnessDescentBit ω) s).1 i
    let gHat : WitnessSampleSpace → ℝ := fun ω ↦
      (dfedAdmmOraclePair pert witnessGradSample ring4GossipMatrix η_l lam ρ K
        (witnessX0 ω) (witnessAscentBit ω) (witnessDescentBit ω) s).2 i
    induction k with
    | zero => simpa using hx i
    | succ k ih =>
      have hk_le : witnessPreSigma s k ≤ witnessPreSigma s (k + 1) :=
        comap_domRestrict_le_of_subset (witnessPreSet_mono_k s (Nat.le_succ k))
      have h0_le : witnessPreSigma s 0 ≤ witnessPreSigma s (k + 1) :=
        comap_domRestrict_le_of_subset (witnessPreSet_mono_k s (Nat.zero_le (k + 1)))
      have hx' : Measurable[witnessPreSigma s (k + 1)] xInit := (hx i).mono h0_le le_rfl
      have hg' : Measurable[witnessPreSigma s (k + 1)] gHat := (hg i).mono h0_le le_rfl
      have ih' : Measurable[witnessPreSigma s (k + 1)] _ := ih.mono hk_le le_rfl
      have hbit1 : Measurable[witnessPreSigma s (k + 1)]
          (fun ω ↦ witnessAscentBit ω s i k) :=
        measurable_coord_domRestrict (Or.inr ⟨rfl, Nat.lt_succ_self k⟩)
      have hbit2 : Measurable[witnessPreSigma s (k + 1)]
          (fun ω ↦ witnessDescentBit ω s i k) :=
        measurable_coord_domRestrict (Or.inr ⟨rfl, Nat.lt_succ_self k⟩)
      let xk : WitnessSampleSpace → ℝ := fun ω ↦
        localOracleIter pert (witnessGradSample i) η_l lam ρ (xInit ω) (gHat ω)
          (witnessAscentBit ω s i) (witnessDescentBit ω s i) k
      have hg1 : Measurable[witnessPreSigma s (k + 1)]
          (fun ω ↦ witnessGradSample i (xk ω) (witnessAscentBit ω s i k)) := by
        simp_rw [witnessGradSample]
        exact ((continuous_witnessGrad i).measurable.comp ih').add
          ((Measurable.of_discrete : Measurable witnessRademacher).comp hbit1)
      have hpert_eval : Measurable[witnessPreSigma s (k + 1)]
          (fun ω ↦ pert ρ (xk ω) (witnessGradSample i (xk ω) (witnessAscentBit ω s i k))) :=
        (hpert_meas ρ).comp (ih'.prodMk hg1)
      have hg2 : Measurable[witnessPreSigma s (k + 1)] (fun ω ↦ witnessGradSample i
          (pert ρ (xk ω) (witnessGradSample i (xk ω) (witnessAscentBit ω s i k)))
          (witnessDescentBit ω s i k)) := by
        simp_rw [witnessGradSample]
        exact ((continuous_witnessGrad i).measurable.comp hpert_eval).add
          ((Measurable.of_discrete : Measurable witnessRademacher).comp hbit2)
      simp_rw [localOracleIter_succ, localPrimalStep_def, smul_eq_mul]
      exact ih'.sub (measurable_const.mul ((hg2.sub hg').add (measurable_const.mul (ih'.sub hx'))))
  induction t with
  | zero =>
    refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
    · simp only [dfedAdmmOraclePair_zero, witnessX0]; exact measurable_const
    · simp only [dfedAdmmOraclePair_zero]; exact measurable_const
  | succ t ih =>
    have hK_mono : witnessPreSigma t K ≤ witnessPreSigma (t + 1) 0 :=
      comap_domRestrict_le_of_subset (witnessPreSet_subset_next_round t K)
    have h0_mono : witnessPreSigma t 0 ≤ witnessPreSigma (t + 1) 0 :=
      (comap_domRestrict_le_of_subset (witnessPreSet_mono_k t (Nat.zero_le K))).trans hK_mono
    have hxK : ∀ i : Fin 4, Measurable[witnessPreSigma (t + 1) 0] (fun ω ↦
        localOracleIter pert (witnessGradSample i) η_l lam ρ
          ((dfedAdmmOraclePair pert witnessGradSample ring4GossipMatrix η_l lam ρ K
            (witnessX0 ω) (witnessAscentBit ω) (witnessDescentBit ω) t).1 i)
          ((dfedAdmmOraclePair pert witnessGradSample ring4GossipMatrix η_l lam ρ K
            (witnessX0 ω) (witnessAscentBit ω) (witnessDescentBit ω) t).2 i)
          (witnessAscentBit ω t i) (witnessDescentBit ω t i) K) :=
      fun i ↦ (hlocal t ih.1 ih.2 K i).mono hK_mono le_rfl
    have hx' : ∀ i : Fin 4, Measurable[witnessPreSigma (t + 1) 0] _ :=
      fun i ↦ (ih.1 i).mono h0_mono le_rfl
    have hg' : ∀ i : Fin 4, Measurable[witnessPreSigma (t + 1) 0] _ :=
      fun i ↦ (ih.2 i).mono h0_mono le_rfl
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · simp_rw [dfedAdmmOraclePair_succ, gossipUpdate_def, preCommModel_def, smul_eq_mul]
      refine Finset.measurable_sum Finset.univ fun l _ ↦
        measurable_const.mul ((hxK l).sub (measurable_const.mul (hg' l)))
    · simp_rw [dfedAdmmOraclePair_succ, dualUpdate_def, smul_eq_mul]
      exact (hg' i).sub (measurable_const.mul ((hxK i).sub (hx' i)))

private lemma witness_isSam_of_meas (pert : ℝ → ℝ → ℝ → ℝ)
    (hpert_meas : ∀ r : ℝ, Measurable (fun p : ℝ × ℝ ↦ pert r p.1 p.2))
    (η_l lam ρ : ℝ) (K : ℕ) :
    let g₁ := fun ω ↦ dfedAdmmOracleAscentGrad pert witnessGradSample ring4GossipMatrix
      η_l lam ρ K (witnessX0 ω) (witnessAscentBit ω) (witnessDescentBit ω)
    let g := fun ω ↦ dfedAdmmOracleDescentGrad pert witnessGradSample ring4GossipMatrix
      η_l lam ρ K (witnessX0 ω) (witnessAscentBit ω) (witnessDescentBit ω)
    let xEval := fun ω t i k ↦
      pert ρ (localIterModel ring4GossipMatrix η_l lam K (witnessX0 ω) (g ω) t i k) (g₁ ω t i k)
    IsSamStochasticGrad witnessMeasure witnessPreSigma witnessEvalSigma
      ring4GossipMatrix η_l lam K witnessGrad witnessX0 xEval g₁ g 1 := by
  intro g₁ g xEval
  have hpair_meas : ∀ t, (∀ i, Measurable[witnessPreSigma t 0] (fun ω ↦
      (dfedAdmmOraclePair pert witnessGradSample ring4GossipMatrix η_l lam ρ K
        (witnessX0 ω) (witnessAscentBit ω) (witnessDescentBit ω) t).1 i)) ∧
      (∀ i, Measurable[witnessPreSigma t 0] (fun ω ↦
        (dfedAdmmOraclePair pert witnessGradSample ring4GossipMatrix η_l lam ρ K
          (witnessX0 ω) (witnessAscentBit ω) (witnessDescentBit ω) t).2 i)) :=
    fun t ↦ measurable_witness_oracle_all pert hpert_meas η_l lam ρ K t
  have hiter_eq : ∀ ω t i k,
      localIterModel ring4GossipMatrix η_l lam K (witnessX0 ω) (g ω) t i k =
        localOracleIter pert (witnessGradSample i) η_l lam ρ
          ((dfedAdmmOraclePair pert witnessGradSample ring4GossipMatrix η_l lam ρ K
            (witnessX0 ω) (witnessAscentBit ω) (witnessDescentBit ω) t).1 i)
          ((dfedAdmmOraclePair pert witnessGradSample ring4GossipMatrix η_l lam ρ K
            (witnessX0 ω) (witnessAscentBit ω) (witnessDescentBit ω) t).2 i)
          (witnessAscentBit ω t i) (witnessDescentBit ω t i) k := by
    intro ω t i k
    have hgd : g ω t i = localOracleDescentGrad pert (witnessGradSample i) η_l lam ρ
        ((dfedAdmmOraclePair pert witnessGradSample ring4GossipMatrix η_l lam ρ K
          (witnessX0 ω) (witnessAscentBit ω) (witnessDescentBit ω) t).1 i)
        ((dfedAdmmOraclePair pert witnessGradSample ring4GossipMatrix η_l lam ρ K
          (witnessX0 ω) (witnessAscentBit ω) (witnessDescentBit ω) t).2 i)
        (witnessAscentBit ω t i) (witnessDescentBit ω t i) := by
      funext m
      dsimp only [g]
      rw [dfedAdmmOracleDescentGrad_def, localOracleDescentGrad_def]
    simp only [localIterModel_def, clientModel_def, prevDualVar_def]
    rw [← dfedAdmmOraclePair_eq_dfedAdmmPair, hgd, localOracleIter_eq_localPrimalIter]
  have hx_meas : ∀ t i k, Measurable[witnessPreSigma t k] (fun ω ↦
      localIterModel ring4GossipMatrix η_l lam K (witnessX0 ω) (g ω) t i k) := by
    intro t i k
    simp_rw [hiter_eq]
    let xInit : WitnessSampleSpace → ℝ := fun ω ↦
      (dfedAdmmOraclePair pert witnessGradSample ring4GossipMatrix η_l lam ρ K
        (witnessX0 ω) (witnessAscentBit ω) (witnessDescentBit ω) t).1 i
    let gHat : WitnessSampleSpace → ℝ := fun ω ↦
      (dfedAdmmOraclePair pert witnessGradSample ring4GossipMatrix η_l lam ρ K
        (witnessX0 ω) (witnessAscentBit ω) (witnessDescentBit ω) t).2 i
    induction k with
    | zero => simpa using (hpair_meas t).1 i
    | succ k ih =>
      have hk_le := comap_domRestrict_le_of_subset (witnessPreSet_mono_k t (Nat.le_succ k))
      have h0_le := comap_domRestrict_le_of_subset (witnessPreSet_mono_k t (Nat.zero_le (k + 1)))
      have hx' : Measurable[witnessPreSigma t (k + 1)] xInit :=
        ((hpair_meas t).1 i).mono h0_le le_rfl
      have hg' : Measurable[witnessPreSigma t (k + 1)] gHat :=
        ((hpair_meas t).2 i).mono h0_le le_rfl
      have ih' := ih.mono hk_le le_rfl
      have hbit1 : Measurable[witnessPreSigma t (k + 1)]
          (fun ω ↦ witnessAscentBit ω t i k) :=
        measurable_coord_domRestrict (Or.inr ⟨rfl, Nat.lt_succ_self k⟩)
      have hbit2 : Measurable[witnessPreSigma t (k + 1)]
          (fun ω ↦ witnessDescentBit ω t i k) :=
        measurable_coord_domRestrict (Or.inr ⟨rfl, Nat.lt_succ_self k⟩)
      let xk : WitnessSampleSpace → ℝ := fun ω ↦
        localOracleIter pert (witnessGradSample i) η_l lam ρ (xInit ω) (gHat ω)
          (witnessAscentBit ω t i) (witnessDescentBit ω t i) k
      have hg1 : Measurable[witnessPreSigma t (k + 1)]
          (fun ω ↦ witnessGradSample i (xk ω) (witnessAscentBit ω t i k)) := by
        simp_rw [witnessGradSample]
        exact ((continuous_witnessGrad i).measurable.comp ih').add
          ((Measurable.of_discrete : Measurable witnessRademacher).comp hbit1)
      have hpert_ev : Measurable[witnessPreSigma t (k + 1)]
          (fun ω ↦ pert ρ (xk ω) (witnessGradSample i (xk ω) (witnessAscentBit ω t i k))) :=
        (hpert_meas ρ).comp (ih'.prodMk hg1)
      have hg2 : Measurable[witnessPreSigma t (k + 1)] (fun ω ↦ witnessGradSample i
          (pert ρ (xk ω) (witnessGradSample i (xk ω) (witnessAscentBit ω t i k)))
          (witnessDescentBit ω t i k)) := by
        simp_rw [witnessGradSample]
        exact ((continuous_witnessGrad i).measurable.comp hpert_ev).add
          ((Measurable.of_discrete : Measurable witnessRademacher).comp hbit2)
      simp_rw [localOracleIter_succ, localPrimalStep_def, smul_eq_mul]
      exact ih'.sub (measurable_const.mul ((hg2.sub hg').add (measurable_const.mul (ih'.sub hx'))))
  have hg1_eq : ∀ ω t i k, g₁ ω t i k =
      witnessGrad i (localIterModel ring4GossipMatrix η_l lam K (witnessX0 ω) (g ω) t i k) +
        witnessRademacher (witnessAscentBit ω t i k) := by
    intro ω t i k
    simp only [g₁, dfedAdmmOracleAscentGrad_def, localOracleAscentGrad_def, hiter_eq,
      witnessGradSample]
  have hg1_meas : ∀ t i k, Measurable[witnessEvalSigma t k] (fun ω ↦ g₁ ω t i k) := by
    intro t i k
    simp_rw [hg1_eq]
    have hpre_le := comap_domRestrict_le_of_subset (witnessPreSet_subset_evalSet t k)
    have hbit1 : Measurable[witnessEvalSigma t k] (fun ω ↦ witnessAscentBit ω t i k) :=
      measurable_coord_domRestrict (Or.inr ⟨rfl, rfl, rfl⟩)
    exact ((continuous_witnessGrad i).measurable.comp ((hx_meas t i k).mono hpre_le le_rfl)).add
      ((Measurable.of_discrete : Measurable witnessRademacher).comp hbit1)
  have hxEval_meas : ∀ t i k, Measurable[witnessEvalSigma t k] (fun ω ↦ xEval ω t i k) := by
    intro t i k
    have hpre_le := comap_domRestrict_le_of_subset (witnessPreSet_subset_evalSet t k)
    exact (hpert_meas ρ).comp (((hx_meas t i k).mono hpre_le le_rfl).prodMk (hg1_meas t i k))
  have hg_eq : ∀ ω t i k, g ω t i k =
      witnessGrad i (xEval ω t i k) + witnessRademacher (witnessDescentBit ω t i k) := by
    intro ω t i k
    simp only [g, dfedAdmmOracleDescentGrad_def, localOracleDescentGrad_def, xEval, g₁,
      dfedAdmmOracleAscentGrad_def, localOracleAscentGrad_def, hiter_eq, witnessGradSample]
  have hg_meas : ∀ t i k, Measurable[witnessPreSigma t (k + 1)] (fun ω ↦ g ω t i k) := by
    intro t i k
    simp_rw [hg_eq]
    have heval_le := comap_domRestrict_le_of_subset (witnessEvalSet_subset_preSet_succ t k)
    have hbit2 : Measurable[witnessPreSigma t (k + 1)] (fun ω ↦ witnessDescentBit ω t i k) :=
      measurable_coord_domRestrict (Or.inr ⟨rfl, Nat.lt_succ_self k⟩)
    exact ((continuous_witnessGrad i).measurable.comp
        ((hxEval_meas t i k).mono heval_le le_rfl)).add
      ((Measurable.of_discrete : Measurable witnessRademacher).comp hbit2)
  have hle_ambient_eval : ∀ t k, witnessEvalSigma t k ≤
      (MeasurableSpace.pi : MeasurableSpace WitnessSampleSpace) :=
    fun t k ↦ comap_domRestrict_le_ambient _
  have hle_ambient_pre : ∀ t k, witnessPreSigma t k ≤
      (MeasurableSpace.pi : MeasurableSpace WitnessSampleSpace) :=
    fun t k ↦ comap_domRestrict_le_ambient _
  have hg1_lp : ∀ t i k, MemLp (fun ω ↦ g₁ ω t i k) 2 witnessMeasure := fun t i k ↦ by
    refine MemLp.of_bound
      ((hg1_meas t i k).mono (hle_ambient_eval t k) le_rfl).aestronglyMeasurable 3
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [hg1_eq]
    have h1 := witness_isBoundedGrad.norm_gradF_le i
      (localIterModel ring4GossipMatrix η_l lam K (witnessX0 ω) (g ω) t i k)
    have h2 : ‖witnessRademacher (witnessAscentBit ω t i k)‖ ≤ 1 := by
      cases witnessAscentBit ω t i k <;> norm_num [witnessRademacher]
    exact (norm_add_le _ _).trans (by linarith)
  have hg_lp : ∀ t i k, MemLp (fun ω ↦ g ω t i k) 2 witnessMeasure := fun t i k ↦ by
    refine MemLp.of_bound
      ((hg_meas t i k).mono (hle_ambient_pre t (k + 1)) le_rfl).aestronglyMeasurable 3
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [hg_eq]
    have h1 := witness_isBoundedGrad.norm_gradF_le i (xEval ω t i k)
    have h2 : ‖witnessRademacher (witnessDescentBit ω t i k)‖ ≤ 1 := by
      cases witnessDescentBit ω t i k <;> norm_num [witnessRademacher]
    exact (norm_add_le _ _).trans (by linarith)
  have hxEval_grad_lp : ∀ t i k,
      MemLp (fun ω ↦ witnessGrad i (xEval ω t i k)) 2 witnessMeasure := fun t i k ↦
    MemLp.of_bound
      (((continuous_witnessGrad i).measurable.comp
        ((hxEval_meas t i k).mono (hle_ambient_eval t k) le_rfl)).aestronglyMeasurable) 2
      (Filter.Eventually.of_forall fun ω ↦ witness_isBoundedGrad.norm_gradF_le i _)
  have hxGrad_lp : ∀ t i k,
      MemLp (fun ω ↦ witnessGrad i
        (localIterModel ring4GossipMatrix η_l lam K (witnessX0 ω) (g ω) t i k)) 2 witnessMeasure :=
    fun t i k ↦
    MemLp.of_bound
      (((continuous_witnessGrad i).measurable.comp
        ((hx_meas t i k).mono (hle_ambient_pre t k) le_rfl)).aestronglyMeasurable) 2
      (Filter.Eventually.of_forall fun ω ↦ witness_isBoundedGrad.norm_gradF_le i _)
  have hrad_lp : ∀ q : WitnessIdx,
      MemLp (fun ω : WitnessSampleSpace ↦ witnessRademacher (ω q)) 2 witnessMeasure := fun q ↦
    MemLp.of_bound
      (((Measurable.of_discrete : Measurable witnessRademacher).comp
        (measurable_pi_apply q)).aestronglyMeasurable) 1
      (Filter.Eventually.of_forall fun ω ↦ by
        cases ω q <;> norm_num [witnessRademacher])
  rw [isSamStochasticGrad_iff, isAdaptedStochasticGrad_iff]
  refine ⟨⟨by norm_num,
    fun t k ↦ comap_domRestrict_le_of_subset (witnessPreSet_subset_evalSet t k),
    fun t k ↦ comap_domRestrict_le_of_subset (witnessEvalSet_subset_preSet_succ t k),
    fun t ↦ comap_domRestrict_le_of_subset (witnessPreSet_subset_next_round t K),
    hle_ambient_eval,
    fun _ ↦ by simp only [witnessX0]; exact stronglyMeasurable_const,
    fun _ ↦ by simp only [witnessX0]; exact memLp_const 0,
    fun t i k ↦ (hg_meas t i k).stronglyMeasurable,
    hg_lp, ?_, ?_⟩,
    fun t i k ↦ (hg1_meas t i k).stronglyMeasurable,
    hg1_lp, ?_, ?_⟩
  · intro t i k
    have hfun : (fun ω ↦ g ω t i k) =
        (fun ω ↦ witnessGrad i (xEval ω t i k)) +
          (fun ω ↦ witnessRademacher (witnessDescentBit ω t i k)) := funext fun ω ↦ hg_eq ω t i k
    rw [hfun]
    have hadd := condExp_add
      ((hxEval_grad_lp t i k).integrable one_le_two)
      ((hrad_lp (t, i, k, true)).integrable one_le_two) (witnessEvalSigma t k)
    have hsm : witnessMeasure[fun ω ↦ witnessGrad i (xEval ω t i k) | witnessEvalSigma t k] =
        fun ω ↦ witnessGrad i (xEval ω t i k) :=
      condExp_of_stronglyMeasurable (hle_ambient_eval t k)
        ((continuous_witnessGrad i).measurable.comp (hxEval_meas t i k)).stronglyMeasurable
        ((hxEval_grad_lp t i k).integrable one_le_two)
    have hindep := condExp_rademacher_indep (not_mem_witnessEvalSet_descent t i k)
    filter_upwards [hadd, hindep] with ω ha hi
    change witnessMeasure[(fun ω ↦ witnessGrad i (xEval ω t i k)) +
      fun ω ↦ witnessRademacher (witnessDescentBit ω t i k) | witnessEvalSigma t k] ω =
      (witnessMeasure[fun ω ↦ witnessGrad i (xEval ω t i k) | witnessEvalSigma t k] +
        witnessMeasure[fun ω ↦ witnessRademacher (witnessDescentBit ω t i k) |
          witnessEvalSigma t k]) ω at ha
    change witnessMeasure[fun ω ↦ witnessRademacher (witnessDescentBit ω t i k) |
      witnessEvalSigma t k] ω = 0 at hi
    rw [ha, Pi.add_apply, hsm, hi, add_zero]
  · intro t i k
    have hsq : ∀ ω, ‖g ω t i k - witnessGrad i (xEval ω t i k)‖ ^ 2 = (1 : ℝ) := fun ω ↦ by
      rw [hg_eq ω t i k, add_sub_cancel_left, Real.norm_eq_abs, sq_abs, witnessRademacher_sq]
    simp_rw [hsq]
    simp
  · intro t i k
    have hfun : (fun ω ↦ g₁ ω t i k) =
        (fun ω ↦ witnessGrad i
          (localIterModel ring4GossipMatrix η_l lam K (witnessX0 ω) (g ω) t i k)) +
          (fun ω ↦ witnessRademacher (witnessAscentBit ω t i k)) := funext fun ω ↦ hg1_eq ω t i k
    rw [hfun]
    have hadd := condExp_add
      ((hxGrad_lp t i k).integrable one_le_two)
      ((hrad_lp (t, i, k, false)).integrable one_le_two) (witnessPreSigma t k)
    have hsm : witnessMeasure[fun ω ↦ witnessGrad i
          (localIterModel ring4GossipMatrix η_l lam K (witnessX0 ω) (g ω) t i k) |
          witnessPreSigma t k] =
        fun ω ↦ witnessGrad i
          (localIterModel ring4GossipMatrix η_l lam K (witnessX0 ω) (g ω) t i k) :=
      condExp_of_stronglyMeasurable (hle_ambient_pre t k)
        ((continuous_witnessGrad i).measurable.comp (hx_meas t i k)).stronglyMeasurable
        ((hxGrad_lp t i k).integrable one_le_two)
    have hindep := condExp_rademacher_indep (not_mem_witnessPreSet_ascent t i k)
    filter_upwards [hadd, hindep] with ω ha hi
    change _ = witnessGrad i (localIterModel ring4GossipMatrix η_l lam K (witnessX0 ω) (g ω) t i k)
    change witnessMeasure[(fun ω ↦ witnessGrad i
        (localIterModel ring4GossipMatrix η_l lam K (witnessX0 ω) (g ω) t i k)) +
      fun ω ↦ witnessRademacher (witnessAscentBit ω t i k) | witnessPreSigma t k] ω =
      (witnessMeasure[fun ω ↦ witnessGrad i
          (localIterModel ring4GossipMatrix η_l lam K (witnessX0 ω) (g ω) t i k) |
          witnessPreSigma t k] +
        witnessMeasure[fun ω ↦ witnessRademacher (witnessAscentBit ω t i k) |
          witnessPreSigma t k]) ω at ha
    change witnessMeasure[fun ω ↦ witnessRademacher (witnessAscentBit ω t i k) |
      witnessPreSigma t k] ω = 0 at hi
    rw [ha, Pi.add_apply, hsm, hi, add_zero]
  · intro t i k
    have hsq : ∀ ω, ‖g₁ ω t i k - witnessGrad i
        (localIterModel ring4GossipMatrix η_l lam K (witnessX0 ω) (g ω) t i k)‖ ^ 2 = (1 : ℝ) :=
      fun ω ↦ by
      rw [hg1_eq ω t i k, add_sub_cancel_left, Real.norm_eq_abs, sq_abs, witnessRademacher_sq]
    simp_rw [hsq]
    simp

/-- `IsAdaptedStochasticGrad` witness for normalized oracle-driven DFedADMM-SAM ($\sigma_l = 1$). -/
theorem witness_isAdaptedStochasticGrad_sam (η_l lam ρ : ℝ) (K : ℕ) :
    IsAdaptedStochasticGrad witnessMeasure witnessPreSigma witnessEvalSigma K witnessGrad
      witnessX0
      (fun ω t i k ↦ samEvalModel ring4GossipMatrix η_l lam ρ K (witnessX0 ω)
        (dfedAdmmOracleAscentGrad samPerturb witnessGradSample ring4GossipMatrix η_l lam ρ K
          (witnessX0 ω) (witnessAscentBit ω) (witnessDescentBit ω))
        (dfedAdmmOracleDescentGrad samPerturb witnessGradSample ring4GossipMatrix η_l lam ρ K
          (witnessX0 ω) (witnessAscentBit ω) (witnessDescentBit ω))
        t i k)
      (fun ω ↦ dfedAdmmOracleDescentGrad samPerturb witnessGradSample ring4GossipMatrix
        η_l lam ρ K (witnessX0 ω) (witnessAscentBit ω) (witnessDescentBit ω))
      1 := by
  simpa only [samEvalModel_def] using
    (witness_isSam_of_meas samPerturb measurable_samPerturb η_l lam ρ K).descent

/-- `IsSamStochasticGrad` witness for unnormalized DFedADMM-SAM ($\sigma_l = 1$). -/
theorem witness_isSamStochasticGrad_unnorm (η_l lam ρ : ℝ) (K : ℕ) :
    IsSamStochasticGrad witnessMeasure witnessPreSigma witnessEvalSigma ring4GossipMatrix
      η_l lam K witnessGrad witnessX0
      (fun ω t i k ↦ samEvalModelUnnorm ring4GossipMatrix η_l lam ρ K (witnessX0 ω)
        (dfedAdmmOracleAscentGrad samPerturbUnnorm witnessGradSample ring4GossipMatrix η_l lam ρ K
          (witnessX0 ω) (witnessAscentBit ω) (witnessDescentBit ω))
        (dfedAdmmOracleDescentGrad samPerturbUnnorm witnessGradSample ring4GossipMatrix η_l lam ρ K
          (witnessX0 ω) (witnessAscentBit ω) (witnessDescentBit ω))
        t i k)
      (fun ω ↦ dfedAdmmOracleAscentGrad samPerturbUnnorm witnessGradSample ring4GossipMatrix
        η_l lam ρ K (witnessX0 ω) (witnessAscentBit ω) (witnessDescentBit ω))
      (fun ω ↦ dfedAdmmOracleDescentGrad samPerturbUnnorm witnessGradSample ring4GossipMatrix
        η_l lam ρ K (witnessX0 ω) (witnessAscentBit ω) (witnessDescentBit ω))
      1 := by
  simpa only [samEvalModelUnnorm_def] using
    witness_isSam_of_meas samPerturbUnnorm measurable_samPerturbUnnorm η_l lam ρ K

/-- `IsAdaptedStochasticGrad` witness for DFedADMM ($\rho = 0$, $\sigma_l = 1$). -/
theorem witness_isAdaptedStochasticGrad_dfedAdmm (η_l lam : ℝ) (K : ℕ) :
    IsAdaptedStochasticGrad witnessMeasure witnessPreSigma witnessEvalSigma K witnessGrad
      witnessX0
      (fun ω t i k ↦ localIterModel ring4GossipMatrix η_l lam K (witnessX0 ω)
        (dfedAdmmOracleDescentGrad samPerturb witnessGradSample ring4GossipMatrix η_l lam 0 K
          (witnessX0 ω) (witnessAscentBit ω) (witnessDescentBit ω))
        t i k)
      (fun ω ↦ dfedAdmmOracleDescentGrad samPerturb witnessGradSample ring4GossipMatrix
        η_l lam 0 K (witnessX0 ω) (witnessAscentBit ω) (witnessDescentBit ω))
      1 := by
  simpa only [samEvalModel_zero_rho] using
    witness_isAdaptedStochasticGrad_sam η_l lam 0 K

/-! ### Joint Intended-Domain Non-Vacuity Theorems -/

/-- Joint intended-domain non-vacuity witness for Theorem 1 across
oracle-driven DFedADMM-SAM (`dfedAdmmOracle_convergence`), normalized DFedADMM-SAM
(`dfedAdmmSam_convergence`), unnormalized DFedADMM-SAM (`dfedAdmmSamUnnorm_convergence`), and
DFedADMM (`dfedAdmm_convergence`) on the sparse $4$-client ring (`SimpleGraph.cycleGraph 4 ≠ ⊤`,
$\psi = 1/2$, $L = 2$, $\sigma_g = 1/2$, $\sigma_l = 1$, $B = 2$, $\Delta_0 = 3/2 > 0$,
$K = 2$, $T = 10$, $\eta_l = 1/500$, $\lambda = 1/400$, $\rho = 1/10$). -/
theorem witness_theorem1_joint_nonvacuous :
    let W := ring4GossipMatrix
    let hW := isGossipMatrix_cycleGraph4
    let η_l : ℝ := 1 / 500
    let lam : ℝ := 1 / 400
    let ρ : ℝ := 1 / 10
    let K : ℕ := 2
    let T : ℕ := 10
    let L : ℝ := 2
    let σ_l : ℝ := 1
    let σ_g : ℝ := 1 / 2
    let B : ℝ := 2
    let fStar : ℝ := -(3 / 2 : ℝ)
    let g_sam := fun ω ↦ dfedAdmmOracleDescentGrad samPerturb witnessGradSample W η_l lam ρ K
      (witnessX0 ω) (witnessAscentBit ω) (witnessDescentBit ω)
    let g_unnorm := fun ω ↦ dfedAdmmOracleDescentGrad samPerturbUnnorm witnessGradSample W
      η_l lam ρ K (witnessX0 ω) (witnessAscentBit ω) (witnessDescentBit ω)
    let g_admm := fun ω ↦ dfedAdmmOracleDescentGrad samPerturb witnessGradSample W η_l lam 0 K
      (witnessX0 ω) (witnessAscentBit ω) (witnessDescentBit ω)
    let w₀ := fun ω ↦ clientMean (dfedAdmmOraclePair samPerturb witnessGradSample W η_l lam ρ K
      (witnessX0 ω) (witnessAscentBit ω) (witnessDescentBit ω) 0).1
    (SimpleGraph.cycleGraph 4 ≠ ⊤ ∧ spectralRadiusPsi hW = 1 / 2 ∧
      IsGlobalLowerBound witnessObj fStar ∧ IsLSmooth L witnessObj witnessGrad ∧
      IsBoundedHeterogeneity σ_g witnessGrad ∧ IsBoundedGrad B witnessGrad ∧
      globalGrad witnessGrad 0 = (3 / 2 : ℝ) ∧
      ∫ ω, globalObj witnessObj (clientMean (witnessX0 ω)) ∂witnessMeasure - fStar = 3 / 2) ∧
    ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ ω, ‖globalGrad witnessGrad (auxSeqW W η_l lam K (witnessX0 ω) (g_sam ω) t)‖ ^ 2
          ∂witnessMeasure ≤
      (∫ ω, globalObj witnessObj (w₀ ω) ∂witnessMeasure - fStar) /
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
        6 * ρ ^ 2 * L ^ 2 / kappaConst L η_l K) ∧
    ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ ω, ‖globalGrad witnessGrad (auxSeqW W η_l lam K (witnessX0 ω) (g_unnorm ω) t)‖ ^ 2
          ∂witnessMeasure ≤
      (∫ ω, globalObj witnessObj
          (auxSeqW W η_l lam K (witnessX0 ω) (g_unnorm ω) 0) ∂witnessMeasure -
          fStar) / (lam * kappaConst L η_l K * (T : ℝ)) +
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
        6 * ρ ^ 2 * L ^ 2 * (σ_l ^ 2 + B ^ 2) / kappaConst L η_l K) ∧
    ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ ω, ‖globalGrad witnessGrad (auxSeqW W η_l lam K (witnessX0 ω) (g_admm ω) t)‖ ^ 2
          ∂witnessMeasure ≤
      (∫ ω, globalObj witnessObj (auxSeqW W η_l lam K (witnessX0 ω) (g_admm ω) 0) ∂witnessMeasure -
          fStar) / (lam * kappaConst L η_l K * (T : ℝ)) +
        96 * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2 * (3 * σ_g ^ 2 + 2 * σ_l ^ 2 + B ^ 2) /
          kappaConst L η_l K +
        3 * lam ^ 2 * L ^ 2 * (1 + 384 * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2) * (σ_l ^ 2 + B ^ 2) /
          kappaConst L η_l K +
        L * lam * (σ_l ^ 2 + B ^ 2) / (2 * kappaConst L η_l K) +
        96 * η_l ^ 2 * (K : ℝ) ^ 2 * L ^ 2 * (1 + 192 * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2) *
          (3 * σ_g ^ 2 + 2 * σ_l ^ 2 + 4 * B ^ 2) /
          (kappaConst L η_l K * (1 - spectralRadiusPsi hW) ^ 2) +
        6 * lam ^ 2 * L ^ 2 * (1 + 192 * L ^ 2 * η_l ^ 2 * (K : ℝ) ^ 2) * (σ_l ^ 2 + B ^ 2) /
          (kappaConst L η_l K * (1 - spectralRadiusPsi hW) ^ 2)) := by
  have hx₀ : ∀ ω (i j : Fin 4), witnessX0 ω i = witnessX0 ω j := fun _ _ _ ↦ rfl
  have hstep : 96 * (2 : ℕ) * (2 : ℝ) * (1 / 500 : ℝ) ≤ 1 := by norm_num
  have hK_ratio : (1 / 400 : ℝ) / (1 / 500 : ℝ) ≤ (2 : ℕ) := by norm_num
  have hnondeg : SimpleGraph.cycleGraph 4 ≠ ⊤ ∧
      spectralRadiusPsi isGossipMatrix_cycleGraph4 = 1 / 2 ∧
      IsGlobalLowerBound witnessObj (-(3 / 2 : ℝ)) ∧ IsLSmooth 2 witnessObj witnessGrad ∧
      IsBoundedHeterogeneity (1 / 2 : ℝ) witnessGrad ∧ IsBoundedGrad 2 witnessGrad ∧
      globalGrad witnessGrad 0 = (3 / 2 : ℝ) ∧
      ∫ ω, globalObj witnessObj (clientMean (witnessX0 ω)) ∂witnessMeasure - (-(3 / 2 : ℝ)) =
        3 / 2 := by
    refine ⟨cycleGraph4_ne_top, spectralRadiusPsi_cycleGraph4, witness_globalLowerBound,
      witness_isLSmooth, witness_isBoundedHeterogeneity, witness_isBoundedGrad, ?_, ?_⟩
    · rw [witness_globalGrad_eq, Real.cos_zero, mul_one]
    · have hcm : ∀ ω, clientMean (witnessX0 ω) = 0 := fun ω ↦ by
        simp [clientMean_def, witnessX0]
      simp_rw [hcm, witness_globalObj_eq, Real.sin_zero, mul_zero, integral_zero]
      norm_num
  have hOracle := dfedAdmmOracle_convergence isGossipMatrix_cycleGraph4 witnessGradSample
    (η_l := 1 / 500) (lam := 1 / 400) (ρ := 1 / 10) (K := 2) (T := 10) hx₀
    witnessAscentBit witnessDescentBit (1 / 2 : ℝ) witness_globalLowerBound witness_isLSmooth
    (witness_isAdaptedStochasticGrad_sam (1 / 500) (1 / 400) (1 / 10) 2)
    witness_isBoundedGrad (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega)
    hstep hK_ratio
  have hUnnorm := dfedAdmmSamUnnorm_convergence isGossipMatrix_cycleGraph4
    (η_l := 1 / 500) (lam := 1 / 400) (ρ := 1 / 10) (K := 2) (T := 10) hx₀ (1 / 2 : ℝ)
    witness_globalLowerBound witness_isLSmooth
    (witness_isSamStochasticGrad_unnorm (1 / 500) (1 / 400) (1 / 10) 2)
    witness_isBoundedGrad (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega)
    hstep hK_ratio
  have hAdmm := dfedAdmm_convergence isGossipMatrix_cycleGraph4
    (η_l := 1 / 500) (lam := 1 / 400) (K := 2) (T := 10) hx₀ (1 / 2 : ℝ)
    witness_globalLowerBound witness_isLSmooth
    (witness_isAdaptedStochasticGrad_dfedAdmm (1 / 500) (1 / 400) 2)
    witness_isBoundedGrad (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega)
    hstep hK_ratio
  exact ⟨hnondeg, hOracle, hUnnorm, hAdmm⟩

/-- Joint intended-domain non-vacuity witness for Corollary 1
non-asymptotic bounds and Remark 1 asymptotic $\mathcal{O}(1/\sqrt{T})$ and
$\mathcal{O}(\epsilon^{-2})$ complexity theorems on the sparse $4$-client ring
($L = 2, \sigma_l = 1, \sigma_g = 1/2, B = 2, K = 2, c_1 = c_2 = 1/96, c_3 = 1/10$). -/
theorem witness_corollary1_and_remark1_joint_nonvacuous :
    let W := ring4GossipMatrix
    let hW := isGossipMatrix_cycleGraph4
    let K : ℕ := 2
    let L : ℝ := 2
    let σ_l : ℝ := 1
    let σ_g : ℝ := 1 / 2
    let B : ℝ := 2
    let fStar : ℝ := -(3 / 2 : ℝ)
    let c₁ : ℝ := 1 / 96
    let c₂ : ℝ := 1 / 96
    let c₃ : ℝ := 1 / 10
    let g_sam := fun T ω ↦ dfedAdmmOracleDescentGrad samPerturb witnessGradSample W
      (coroEta L c₁ K T) (coroLambda L c₂ K T) (coroRho c₃ T) K (witnessX0 ω)
      (witnessAscentBit ω) (witnessDescentBit ω)
    let g_unnorm := fun T ω ↦ dfedAdmmOracleDescentGrad samPerturbUnnorm witnessGradSample W
      (coroEta L c₁ K T) (coroLambda L c₂ K T) (coroRho c₃ T) K (witnessX0 ω)
      (witnessAscentBit ω) (witnessDescentBit ω)
    let g_admm := fun T ω ↦ dfedAdmmOracleDescentGrad samPerturb witnessGradSample W
      (coroEta L c₁ K T) (coroLambda L c₂ K T) 0 K (witnessX0 ω)
      (witnessAscentBit ω) (witnessDescentBit ω)
    IsBoundedHeterogeneity σ_g witnessGrad ∧
    (∀ T : ℕ, 1 ≤ T →
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
          ∫ ω, ‖globalGrad witnessGrad
            (auxSeqW W (coroEta L c₁ K T) (coroLambda L c₂ K T) K (witnessX0 ω) (g_sam T ω) t)‖ ^ 2
            ∂witnessMeasure ≤
        coroBaseBound L σ_l σ_g B c₁ c₂
            (∫ ω, globalObj witnessObj (clientMean (witnessX0 ω)) ∂witnessMeasure - fStar)
            (1 - spectralRadiusPsi hW) K T +
          16 * L ^ 2 * c₃ ^ 2 / (T : ℝ)) ∧
    ((fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ ω, ‖globalGrad witnessGrad
          (auxSeqW W (coroEta L c₁ K T) (coroLambda L c₂ K T) K (witnessX0 ω) (g_sam T ω) t)‖ ^ 2
          ∂witnessMeasure)
      =O[Filter.atTop] fun T : ℕ ↦ (Real.sqrt T)⁻¹) ∧
    ((fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ ω, ‖globalGrad witnessGrad
          (auxSeqW W (coroEta L c₁ K T) (coroLambda L c₂ K T) K (witnessX0 ω)
            (g_unnorm T ω) t)‖ ^ 2 ∂witnessMeasure)
      =O[Filter.atTop] fun T : ℕ ↦ (Real.sqrt T)⁻¹) ∧
    ((fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ ω, ‖globalGrad witnessGrad
          (auxSeqW W (coroEta L c₁ K T) (coroLambda L c₂ K T) K (witnessX0 ω) (g_admm T ω) t)‖ ^ 2
          ∂witnessMeasure)
      =O[Filter.atTop] fun T : ℕ ↦ (Real.sqrt T)⁻¹) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ ε ∈ Set.Ioc (0 : ℝ) 1, ∀ T : ℕ, C / ε ^ 2 ≤ (T : ℝ) →
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ ω, ‖globalGrad witnessGrad
          (auxSeqW W (coroEta L c₁ K T) (coroLambda L c₂ K T) K (witnessX0 ω) (g_sam T ω) t)‖ ^ 2
          ∂witnessMeasure ≤ ε) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ ε ∈ Set.Ioc (0 : ℝ) 1, ∀ T : ℕ, C / ε ^ 2 ≤ (T : ℝ) →
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ ω, ‖globalGrad witnessGrad
          (auxSeqW W (coroEta L c₁ K T) (coroLambda L c₂ K T) K (witnessX0 ω)
            (g_unnorm T ω) t)‖ ^ 2 ∂witnessMeasure ≤ ε) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ ε ∈ Set.Ioc (0 : ℝ) 1, ∀ T : ℕ, C / ε ^ 2 ≤ (T : ℝ) →
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ ω, ‖globalGrad witnessGrad
          (auxSeqW W (coroEta L c₁ K T) (coroLambda L c₂ K T) K (witnessX0 ω) (g_admm T ω) t)‖ ^ 2
          ∂witnessMeasure ≤ ε) := by
  have hx₀ : ∀ ω (i j : Fin 4), witnessX0 ω i = witnessX0 ω j := fun _ _ _ ↦ rfl
  have hs2 : (1 : ℝ) ≤ Real.sqrt (2 : ℕ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hc₁₂ : (1 / 96 : ℝ) ≤ (1 / 96 : ℝ) * Real.sqrt (2 : ℕ) :=
    le_mul_of_one_le_right (by norm_num) hs2
  have hc₂₁ : (1 / 96 : ℝ) ≤ (1 / 96 : ℝ) * Real.sqrt (2 : ℕ) := hc₁₂
  have hρ : (fun T : ℕ ↦ coroRho (1 / 10 : ℝ) T) =O[Filter.atTop]
      fun T : ℕ ↦ (Real.sqrt T)⁻¹ := by
    refine Asymptotics.IsBigO.of_bound (1 / 10 : ℝ) ?_
    filter_upwards with T
    rw [coroRho_def, div_eq_mul_inv, norm_mul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10)]
  have hSamEv : ∀ᶠ T : ℕ in Filter.atTop,
      IsAdaptedStochasticGrad witnessMeasure witnessPreSigma witnessEvalSigma 2 witnessGrad
        witnessX0
        (fun ω t i k ↦ samEvalModel ring4GossipMatrix (coroEta 2 (1 / 96) 2 T)
          (coroLambda 2 (1 / 96) 2 T) (coroRho (1 / 10) T) 2 (witnessX0 ω)
          (dfedAdmmOracleAscentGrad samPerturb witnessGradSample ring4GossipMatrix
            (coroEta 2 (1 / 96) 2 T) (coroLambda 2 (1 / 96) 2 T) (coroRho (1 / 10) T) 2
            (witnessX0 ω) (witnessAscentBit ω) (witnessDescentBit ω))
          (dfedAdmmOracleDescentGrad samPerturb witnessGradSample ring4GossipMatrix
            (coroEta 2 (1 / 96) 2 T) (coroLambda 2 (1 / 96) 2 T) (coroRho (1 / 10) T) 2
            (witnessX0 ω) (witnessAscentBit ω) (witnessDescentBit ω))
          t i k)
        (fun ω ↦ dfedAdmmOracleDescentGrad samPerturb witnessGradSample ring4GossipMatrix
          (coroEta 2 (1 / 96) 2 T) (coroLambda 2 (1 / 96) 2 T) (coroRho (1 / 10) T) 2
          (witnessX0 ω) (witnessAscentBit ω) (witnessDescentBit ω))
        1 :=
    Filter.Eventually.of_forall fun T ↦
      witness_isAdaptedStochasticGrad_sam (coroEta 2 (1 / 96) 2 T)
        (coroLambda 2 (1 / 96) 2 T) (coroRho (1 / 10) T) 2
  have hUnnormEv : ∀ᶠ T : ℕ in Filter.atTop,
      IsSamStochasticGrad witnessMeasure witnessPreSigma witnessEvalSigma ring4GossipMatrix
        (coroEta 2 (1 / 96) 2 T) (coroLambda 2 (1 / 96) 2 T) 2 witnessGrad witnessX0
        (fun ω t i k ↦ samEvalModelUnnorm ring4GossipMatrix (coroEta 2 (1 / 96) 2 T)
          (coroLambda 2 (1 / 96) 2 T) (coroRho (1 / 10) T) 2 (witnessX0 ω)
          (dfedAdmmOracleAscentGrad samPerturbUnnorm witnessGradSample ring4GossipMatrix
            (coroEta 2 (1 / 96) 2 T) (coroLambda 2 (1 / 96) 2 T) (coroRho (1 / 10) T) 2
            (witnessX0 ω) (witnessAscentBit ω) (witnessDescentBit ω))
          (dfedAdmmOracleDescentGrad samPerturbUnnorm witnessGradSample ring4GossipMatrix
            (coroEta 2 (1 / 96) 2 T) (coroLambda 2 (1 / 96) 2 T) (coroRho (1 / 10) T) 2
            (witnessX0 ω) (witnessAscentBit ω) (witnessDescentBit ω))
          t i k)
        (fun ω ↦ dfedAdmmOracleAscentGrad samPerturbUnnorm witnessGradSample ring4GossipMatrix
          (coroEta 2 (1 / 96) 2 T) (coroLambda 2 (1 / 96) 2 T) (coroRho (1 / 10) T) 2
          (witnessX0 ω) (witnessAscentBit ω) (witnessDescentBit ω))
        (fun ω ↦ dfedAdmmOracleDescentGrad samPerturbUnnorm witnessGradSample ring4GossipMatrix
          (coroEta 2 (1 / 96) 2 T) (coroLambda 2 (1 / 96) 2 T) (coroRho (1 / 10) T) 2
          (witnessX0 ω) (witnessAscentBit ω) (witnessDescentBit ω))
        1 :=
    Filter.Eventually.of_forall fun T ↦
      witness_isSamStochasticGrad_unnorm (coroEta 2 (1 / 96) 2 T)
        (coroLambda 2 (1 / 96) 2 T) (coroRho (1 / 10) T) 2
  have hAdmmEv : ∀ᶠ T : ℕ in Filter.atTop,
      IsAdaptedStochasticGrad witnessMeasure witnessPreSigma witnessEvalSigma 2 witnessGrad
        witnessX0
        (fun ω t i k ↦ localIterModel ring4GossipMatrix (coroEta 2 (1 / 96) 2 T)
          (coroLambda 2 (1 / 96) 2 T) 2 (witnessX0 ω)
          (dfedAdmmOracleDescentGrad samPerturb witnessGradSample ring4GossipMatrix
            (coroEta 2 (1 / 96) 2 T) (coroLambda 2 (1 / 96) 2 T) 0 2
            (witnessX0 ω) (witnessAscentBit ω) (witnessDescentBit ω))
          t i k)
        (fun ω ↦ dfedAdmmOracleDescentGrad samPerturb witnessGradSample ring4GossipMatrix
          (coroEta 2 (1 / 96) 2 T) (coroLambda 2 (1 / 96) 2 T) 0 2
          (witnessX0 ω) (witnessAscentBit ω) (witnessDescentBit ω))
        1 :=
    Filter.Eventually.of_forall fun T ↦
      witness_isAdaptedStochasticGrad_dfedAdmm (coroEta 2 (1 / 96) 2 T)
        (coroLambda 2 (1 / 96) 2 T) 2
  refine ⟨witness_isBoundedHeterogeneity, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro T hT
    exact coro_dfedAdmmSam_nonasymptotic isGossipMatrix_cycleGraph4 hx₀ (1 / 2 : ℝ)
      witness_globalLowerBound witness_isLSmooth (by norm_num) (by omega) hT (by norm_num)
      (by norm_num) (by norm_num) hc₁₂ hc₂₁
      (witness_isAdaptedStochasticGrad_sam (coroEta 2 (1 / 96) 2 T) (coroLambda 2 (1 / 96) 2 T)
        (coroRho (1 / 10) T) 2)
      witness_isBoundedGrad
  · exact coro_dfedAdmmSam_isBigO_one_div_sqrt isGossipMatrix_cycleGraph4 hx₀ (1 / 2 : ℝ)
      _ witness_globalLowerBound witness_isLSmooth (by norm_num) (by omega) (by norm_num)
      (by norm_num) (by norm_num) hc₁₂ hc₂₁ hρ hSamEv witness_isBoundedGrad
  · exact coro_dfedAdmmSamUnnorm_isBigO_one_div_sqrt isGossipMatrix_cycleGraph4 hx₀
      (1 / 2 : ℝ) _ witness_globalLowerBound witness_isLSmooth (by norm_num) (by omega)
      (by norm_num) (by norm_num) (by norm_num) hc₁₂ hc₂₁ hρ hUnnormEv witness_isBoundedGrad
  · exact coro_dfedAdmm_isBigO_one_div_sqrt isGossipMatrix_cycleGraph4 hx₀ (1 / 2 : ℝ)
      witness_globalLowerBound witness_isLSmooth (by norm_num) (by omega) (by norm_num)
      (by norm_num) (by norm_num) hc₁₂ hc₂₁ hAdmmEv witness_isBoundedGrad
  · exact coro_dfedAdmmSam_comm_rounds_le_eps isGossipMatrix_cycleGraph4 hx₀ (1 / 2 : ℝ)
      _ witness_globalLowerBound witness_isLSmooth (by norm_num) (by omega) (by norm_num)
      (by norm_num) (by norm_num) hc₁₂ hc₂₁ hρ hSamEv witness_isBoundedGrad
  · exact coro_dfedAdmmSamUnnorm_comm_rounds_le_eps isGossipMatrix_cycleGraph4 hx₀
      (1 / 2 : ℝ) _ witness_globalLowerBound witness_isLSmooth (by norm_num) (by omega)
      (by norm_num) (by norm_num) (by norm_num) hc₁₂ hc₂₁ hρ hUnnormEv witness_isBoundedGrad
  · exact coro_dfedAdmm_comm_rounds_le_eps isGossipMatrix_cycleGraph4 hx₀ (1 / 2 : ℝ)
      witness_globalLowerBound witness_isLSmooth (by norm_num) (by omega) (by norm_num)
      (by norm_num) (by norm_num) hc₁₂ hc₂₁ hAdmmEv witness_isBoundedGrad

end Papers.arxiv_2308_08290
