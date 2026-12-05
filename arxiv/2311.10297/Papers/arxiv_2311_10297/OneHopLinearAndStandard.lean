module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahito Hayashi, "Secure network coding
   with adaptive and active attack", arXiv:2311.10297 (v1), https://arxiv.org/abs/2311.10297v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.ZMod.LocalRing

/-!
# One-Hop Relay Network Codes: Scalar-Linear, Standard Non-Linear, and Vector-Linear Codes

Formalization (in Lean with standard axioms) of Sections 5, 6 (standard non-linear code and
uniqueness at $d = 2$), 7, 8, and 9 of Masahito Hayashi, *"Secure network coding with adaptive and
active attack"*, arXiv:2311.10297v1.

## Main declarations

- **Base-2 mutual information and secrecy predicates**: `mutualInfoRVBase2`, `IsPerfectlySecretRV`,
  `IsImperfectlySecretRV`, `IsInsecureRV`, `HasNoDeterministicRecovery`,
  `isImperfectlySecretRV_iff_hasNoDeterministicRecovery`.
- **One-hop scalar-linear code with intermediate randomness**: `scalarLinearWithRandY1`,
  `scalarLinearWithRandY2`, `scalarLinearWithRandY3`, `scalarLinearWithRandY4`,
  `scalarLinearWithRandDecode`, `scalarLinearWithRandDecode_correct`,
  `isPerfectlySecretRV_scalarLinearWithRand_passive`,
  `isPerfectlySecretRV_scalarLinearWithRand_activeAdaptive`.
- **One-hop scalar-linear codes without intermediate randomness**: `OneHopScalarLinearCode`,
  `OneHopScalarLinearCode.exists_passive_linear_recovery_of_isLocalRing`,
  `OneHopScalarLinearCode.isInsecureRV_zmod_prime_pow`,
  `OneHopScalarLinearCode.isInsecureRV_zmod_prime`,
  `exists_passive_recovery_of_multiRand_linearRelay_zmod_prime_pow`, `zmodSixIdempotentCode`,
  `zmodSixIdempotentCode_isCorrect`, `hasNoDeterministicRecovery_zmodSixIdempotentCode`,
  `isImperfectlySecretRV_zmodSixIdempotentCode`,
  `isImperfectlySecretRV_zmodSixIdempotentCode_activeAdaptive`,
  `not_forall_isInsecureRV_oneHopScalarLinearCode_zmod`.
- **Standard non-linear code, exact leakage at $d = 2$, and binary uniqueness**:
  `standardNonlinearY1`, `standardNonlinearY2`, `standardNonlinearRelay3`,
  `standardNonlinearRelay4`, `standardNonlinearY3`, `standardNonlinearY4`,
  `standardNonlinearDecode`, `standardNonlinearDecodeMod2`,
  `hasNoDeterministicRecovery_standardNonlinear`, `isImperfectlySecretRV_standardNonlinear`,
  `mutualInfoRVBase2_standardNonlinear_Y1_Y3`, `mutualInfoRVBase2_standardNonlinear_Y1_Y4`,
  `mutualInfoRVBase2_standardNonlinear_Y2_Y3`, `mutualInfoRVBase2_standardNonlinear_Y2_Y4`,
  `exists_equiv_standardNonlinear_of_C1_C2`, `exists_nonvacuous_C1_C2_zmod2`.
- **Active and adaptive attacks on the standard non-linear code and $d = 2$ impossibility**:
  `standardNonlinear_activeAttack1_recover`, `standardNonlinear_activeAttack2_recover`,
  `standardNonlinear_adaptiveAttack1_recover`, `standardNonlinear_adaptiveAttack2_recover`,
  `exists_activeAttack_recovery_of_C1_C2`, `exists_adaptiveAttack_recovery_of_C1_C2`.
- **One-hop vector-linear code**: `vectorLinearY1`, `vectorLinearY2`, `vectorLinearY1'`,
  `vectorLinearY2'`, `vectorLinearY3`, `vectorLinearY4`, `vectorLinearDecode`, `vectorLinearRate`,
  `vectorLinearDecode_correct`, `shannonEntropyRVReal_vectorLinearM_div_two_log_two`,
  `isPerfectlySecretRV_vectorLinear_singleShotPassive`,
  `isPerfectlySecretRV_vectorLinear_twoShotPassive`,
  `isPerfectlySecretRV_vectorLinear_activeAdaptive`.

## Source correspondence

In `Hayashi2.tex`:
- Section 5 (`\Label{S3}`, `\Label{Eq3B}`, `\Label{Eq2F}`), lines 349–402:
  `mutualInfoRVBase2`, `IsPerfectlySecretRV`, `IsImperfectlySecretRV`, `IsInsecureRV`,
  `HasNoDeterministicRecovery`, `isImperfectlySecretRV_iff_hasNoDeterministicRecovery`,
  `scalarLinearWithRandY1`, `scalarLinearWithRandY2`, `scalarLinearWithRandY3`,
  `scalarLinearWithRandY4`, `scalarLinearWithRandDecode`, `scalarLinearWithRandDecode_correct`,
  `isPerfectlySecretRV_scalarLinearWithRand_passive`,
  `isPerfectlySecretRV_scalarLinearWithRand_activeAdaptive`, `OneHopScalarLinearCode`,
  `OneHopScalarLinearCode.exists_passive_linear_recovery_of_isLocalRing`,
  `OneHopScalarLinearCode.isInsecureRV_zmod_prime_pow`,
  `OneHopScalarLinearCode.isInsecureRV_zmod_prime`,
  `exists_passive_recovery_of_multiRand_linearRelay_zmod_prime_pow`, `zmodSixIdempotentCode`,
  `isImperfectlySecretRV_zmodSixIdempotentCode`.
- Section 6 (`\Label{S4}`, `\Label{Eq2}`, `\Label{E9}`, Lemma 2 `\Label{T6}`), lines 404–506:
  `standardNonlinearY1`, `standardNonlinearY2`, `standardNonlinearRelay3`,
  `standardNonlinearRelay4`, `standardNonlinearY3`, `standardNonlinearY4`,
  `standardNonlinearDecode`, `standardNonlinearDecodeMod2`, `standardNonlinearDecode_correct`,
  `isImperfectlySecretRV_standardNonlinear`, `mutualInfoRVBase2_standardNonlinear_Y1_Y3`,
  `mutualInfoRVBase2_standardNonlinear_Y1_Y4`, `mutualInfoRVBase2_standardNonlinear_Y2_Y3`,
  `mutualInfoRVBase2_standardNonlinear_Y2_Y4`, `exists_equiv_standardNonlinear_of_C1_C2`,
  `exists_nonvacuous_C1_C2_zmod2`.
- Sections 7–8 (`\Label{S6}`, `\Label{S5}`), lines 603–671:
  `standardNonlinear_activeAttack1_recover`, `standardNonlinear_activeAttack2_recover`,
  `standardNonlinear_adaptiveAttack1_recover`, `standardNonlinear_adaptiveAttack2_recover`,
  `exists_activeAttack_recovery_of_C1_C2`, `exists_adaptiveAttack_recovery_of_C1_C2`.
- Section 9 (`\Label{S7}`, `\Label{Eq3C}`, `\Label{Eq3D}`, `\Label{Eq2G}`, Table 1), lines 699–766:
  `vectorLinearY1`, `vectorLinearY2`, `vectorLinearY1'`, `vectorLinearY2'`, `vectorLinearY3`,
  `vectorLinearY4`, `vectorLinearDecode`, `vectorLinearRate`, `vectorLinearDecode_correct`,
  `shannonEntropyRVReal_vectorLinearM_div_two_log_two`,
  `isPerfectlySecretRV_vectorLinear_singleShotPassive`,
  `isPerfectlySecretRV_vectorLinear_twoShotPassive`,
  `isPerfectlySecretRV_vectorLinear_activeAdaptive`.

## Formalization Notes

See `Papers/arxiv_2311_10297/README.md`. In Section 5 (`\Label{S3}`, lines 395–401) and Table 1
(`\Label{non-linear}`, lines 746–750), the paper states over a general quotient ring $\mathbb{Z}_d$
that without intermediate randomness no scalar-linear code is imperfectly secret for passive
attacks, citing `[HC21b, Theorem 1]` (proved for prime $d = p$). This holds over any local
commutative ring (in particular $\mathbb{Z}_{p^k}$ and $\mathbb{Z}_p$ for prime $p$, and even with
multi-variable source randomness and arbitrary nonlinear decoders over $\mathbb{Z}_{p^k}$; see
`OneHopScalarLinearCode.isInsecureRV_zmod_prime_pow` and
`exists_passive_recovery_of_multiRand_linearRelay_zmod_prime_pow`). Over a composite modulus $d$
with at least two distinct prime factors (such as $d = 6$,
$\mathbb{Z}_6 \cong \mathbb{Z}_2 \times \mathbb{Z}_3$), orthogonal idempotents
$3, 4 \in \mathbb{Z}_6$ with $3 + 4 = 1$ yield a scalar-linear relay ($Y_3 = 3(Y_2 - Y_1) = 3M$,
$Y_4 = 4(Y_2 - Y_1) = 4M$, $M = Y_3 + Y_4$) that is imperfectly secret against all passive,
adaptive, and active attacks (`zmodSixIdempotentCode`,
`isImperfectlySecretRV_zmodSixIdempotentCode`,
`isImperfectlySecretRV_zmodSixIdempotentCode_activeAdaptive`,
`not_forall_isInsecureRV_oneHopScalarLinearCode_zmod`).
-/

@[expose] public section
noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set InformationTheory

namespace Papers.arxiv_2311_10297

/-! ### Section 1: Base-2 Mutual Information and Secrecy Predicates -/

section SecrecyDefinitions
variable {Ω X Y ι α : Type*} [MeasurableSpace Ω]

/-- Base-2 mutual information $I(U; V) = (H_{\mathbb{R}}(U) - H_{\mathbb{R}}(U \mid V)) / \log 2$
of discrete random variables $U : \Omega \to X$ and $V : \Omega \to Y$ under a measure $P$. -/
def mutualInfoRVBase2 [Fintype X] [Fintype Y] [MeasurableSpace X] [MeasurableSpace Y]
    (U : Ω → X) (V : Ω → Y) (P : Measure Ω) : ℝ :=
  (shannonEntropyRVReal U P - condEntropyRVReal U V P) / Real.log 2
/-- Definitional unfolding of `mutualInfoRVBase2`. -/
lemma mutualInfoRVBase2_def [Fintype X] [Fintype Y] [MeasurableSpace X] [MeasurableSpace Y]
    (U : Ω → X) (V : Ω → Y) (P : Measure Ω) :
    mutualInfoRVBase2 U V P =
      (shannonEntropyRVReal U P - condEntropyRVReal U V P) / Real.log 2 := rfl
/-- Base-2 mutual information equals natural-nat mutual information divided by $\log 2$. -/
theorem mutualInfoRVBase2_eq_toReal_mutualInfoRV_div_log_two [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    mutualInfoRVBase2 U V P = (mutualInfoRV U V P).toReal / Real.log 2 := by
  rw [mutualInfoRVBase2_def, toReal_mutualInfoRV_eq_sub_condEntropyRVReal hU hV]
/-- Base-2 mutual information of finite random variables under a probability measure is
nonnegative. -/
theorem mutualInfoRVBase2_nonneg [Fintype X] [Fintype Y] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {U : Ω → X} {V : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    0 ≤ mutualInfoRVBase2 U V P := by
  rw [mutualInfoRVBase2_eq_toReal_mutualInfoRV_div_log_two hU hV]
  exact div_nonneg ENNReal.toReal_nonneg (Real.log_pos one_lt_two).le
/-- Base-2 mutual information vanishes iff $H_{\mathbb{R}}(U \mid V) = H_{\mathbb{R}}(U)$. -/
theorem mutualInfoRVBase2_eq_zero_iff [Fintype X] [Fintype Y] [MeasurableSpace X]
    [MeasurableSpace Y] (U : Ω → X) (V : Ω → Y) (P : Measure Ω) :
    mutualInfoRVBase2 U V P = 0 ↔ condEntropyRVReal U V P = shannonEntropyRVReal U P := by
  rw [mutualInfoRVBase2_def, div_eq_zero_iff, or_iff_left (Real.log_pos one_lt_two).ne',
    sub_eq_zero, eq_comm]
/-- A message random variable $M : \Omega \to \mathbb{Z}_d$ is perfectly secret against a family of
attacker observations $Z_E : \iota \to \Omega \to \alpha$ under $P$ if $I(M; Z_E(i)) = 0$ for all
$i : \iota$. -/
def IsPerfectlySecretRV {d : ℕ} [NeZero d] [Fintype α] [MeasurableSpace α]
    (M : Ω → ZMod d) (Z_E : ι → Ω → α) (P : Measure Ω) : Prop :=
  ∀ i : ι, mutualInfoRVBase2 M (Z_E i) P = 0
/-- Definitional unfolding of `IsPerfectlySecretRV`. -/
@[simp, grind =]
lemma isPerfectlySecretRV_iff {d : ℕ} [NeZero d] [Fintype α] [MeasurableSpace α]
    (M : Ω → ZMod d) (Z_E : ι → Ω → α) (P : Measure Ω) :
    IsPerfectlySecretRV M Z_E P ↔ ∀ i : ι, mutualInfoRVBase2 M (Z_E i) P = 0 := Iff.rfl
/-- A message random variable $M : \Omega \to \mathbb{Z}_d$ is imperfectly secret (weakly secret)
against $Z_E : \iota \to \Omega \to \alpha$ under $P$ if $I(M; Z_E(i)) < \log_2 d$ for all $i$. -/
def IsImperfectlySecretRV (d : ℕ) [NeZero d] [Fintype α] [MeasurableSpace α]
    (M : Ω → ZMod d) (Z_E : ι → Ω → α) (P : Measure Ω) : Prop :=
  ∀ i : ι, mutualInfoRVBase2 M (Z_E i) P < Real.log (d : ℝ) / Real.log 2
/-- Definitional unfolding of `IsImperfectlySecretRV`. -/
@[simp, grind =]
lemma isImperfectlySecretRV_iff (d : ℕ) [NeZero d] [Fintype α] [MeasurableSpace α]
    (M : Ω → ZMod d) (Z_E : ι → Ω → α) (P : Measure Ω) :
    IsImperfectlySecretRV d M Z_E P ↔
      ∀ i : ι, mutualInfoRVBase2 M (Z_E i) P < Real.log (d : ℝ) / Real.log 2 := Iff.rfl
/-- A message random variable $M : \Omega \to \mathbb{Z}_d$ is insecure against $Z_E$ under $P$ if
it is not imperfectly secret. -/
def IsInsecureRV (d : ℕ) [NeZero d] [Fintype α] [MeasurableSpace α]
    (M : Ω → ZMod d) (Z_E : ι → Ω → α) (P : Measure Ω) : Prop :=
  ¬ IsImperfectlySecretRV d M Z_E P
/-- Definitional unfolding of `IsInsecureRV`. -/
@[simp, grind =]
lemma isInsecureRV_iff (d : ℕ) [NeZero d] [Fintype α] [MeasurableSpace α]
    (M : Ω → ZMod d) (Z_E : ι → Ω → α) (P : Measure Ω) :
    IsInsecureRV d M Z_E P ↔ ¬ IsImperfectlySecretRV d M Z_E P := Iff.rfl
/-- A family of attacker observations $Z_E : \iota \to \Omega \to \alpha$ admits no deterministic
recovery of $M : \Omega \to \mathbb{Z}_d$ on the positive-probability support of $P$ if for every
$i : \iota$, no map $\tilde{\psi} : \alpha \to \mathbb{Z}_d$ satisfies
$\tilde{\psi}(Z_E(i)(\omega)) = M(\omega)$ for all $\omega$ with $P(\{\omega\}) \ne 0$. -/
def HasNoDeterministicRecovery {d : ℕ} (M : Ω → ZMod d) (Z_E : ι → Ω → α) (P : Measure Ω) : Prop :=
  ∀ i : ι, ¬ ∃ ψ : α → ZMod d, ∀ ω : Ω, P {ω} ≠ 0 → ψ (Z_E i ω) = M ω
/-- Definitional unfolding of `HasNoDeterministicRecovery`. -/
@[simp, grind =]
lemma hasNoDeterministicRecovery_iff {d : ℕ} (M : Ω → ZMod d) (Z_E : ι → Ω → α) (P : Measure Ω) :
    HasNoDeterministicRecovery M Z_E P ↔
      ∀ i : ι, ¬ ∃ ψ : α → ZMod d, ∀ ω : Ω, P {ω} ≠ 0 → ψ (Z_E i ω) = M ω := Iff.rfl
/-- For $d \ge 2$, perfect secrecy implies imperfect secrecy. -/
theorem IsPerfectlySecretRV.isImperfectlySecretRV {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    [Fintype α] [MeasurableSpace α] {M : Ω → ZMod d} {Z_E : ι → Ω → α} {P : Measure Ω}
    (h : IsPerfectlySecretRV M Z_E P) : IsImperfectlySecretRV d M Z_E P := fun i ↦ by
  rw [h i]
  exact div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < d))) (Real.log_pos one_lt_two)
private lemma measure_eq_sum_singleton_fintype [Fintype Ω] [MeasurableSingletonClass Ω]
    (P : Measure Ω) (s : Set Ω) : P s = ∑ ω : Ω, s.indicator (fun a ↦ P {a}) ω := by
  classical
  conv_lhs => rw [show s = ((Finset.univ.filter (· ∈ s) : Finset Ω) : Set Ω) by ext x; simp]
  rw [← sum_measure_singleton, Finset.sum_filter]
  exact Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ s <;> simp [hx]
/-- On a finite discrete probability space, conditional Shannon entropy $H_{\mathbb{R}}(U \mid V)$
vanishes iff $U$ is a deterministic function of $V$ on the positive-probability support of $P$. -/
theorem condEntropyRVReal_eq_zero_iff_exists_det_recovery [Finite Ω] [MeasurableSingletonClass Ω]
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X] [Nonempty X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {U : Ω → X} {V : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P] :
    condEntropyRVReal U V P = 0 ↔ ∃ ψ : Y → X, ∀ ω : Ω, P {ω} ≠ 0 → ψ (V ω) = U ω := by
  let _ : Fintype Ω := Fintype.ofFinite Ω
  rw [condEntropyRVReal_eq_zero_iff Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable]
  refine ⟨fun h ↦ ?_, fun ⟨ψ, hψ⟩ y _ ↦ ⟨ψ y, ?_⟩⟩
  · classical
    refine ⟨fun y ↦ if hy : P.map V {y} ≠ 0 then (h y hy).choose else Classical.arbitrary X,
      fun ω hω ↦ ?_⟩
    set y := V ω
    have hy_map : P.map V {y} = P (V ⁻¹' {y}) :=
      Measure.map_apply Measurable.of_discrete (measurableSet_singleton y)
    have hy : P.map V {y} ≠ 0 := by
      rw [hy_map]; exact fun h0 ↦ hω (measure_mono_null (Set.singleton_subset_iff.2 rfl) h0)
    dsimp only; rw [dite_eq_left hy]; set x := (h y hy).choose
    have hx : P.map (fun ω' ↦ (U ω', V ω')) {(x, y)} = P.map V {y} := (h y hy).choose_spec
    rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton (x, y)), hy_map] at hx
    set s₁ : Set Ω := (fun ω' ↦ (U ω', V ω')) ⁻¹' {(x, y)}; set s₂ : Set Ω := V ⁻¹' {y}
    have hsub : s₁ ⊆ s₂ := fun ω' h' ↦ (Prod.mk.inj h').2
    have hdiff : P (s₂ \ s₁) = 0 := by
      rw [measure_sdiff hsub MeasurableSet.of_discrete.nullMeasurableSet (measure_ne_top P s₁),
        hx, tsub_self]
    by_contra hne
    have hmem : {ω} ⊆ s₂ \ s₁ :=
      Set.singleton_subset_iff.2 ⟨rfl, fun h' ↦ hne (Prod.mk.inj h').1.symm⟩
    exact hω (measure_mono_null hmem hdiff)
  · classical
    set s₁ : Set Ω := (fun ω ↦ (U ω, V ω)) ⁻¹' {(ψ y, y)}; set s₂ : Set Ω := V ⁻¹' {y}
    rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton (ψ y, y)),
      Measure.map_apply Measurable.of_discrete (measurableSet_singleton y),
      measure_eq_sum_singleton_fintype P s₁, measure_eq_sum_singleton_fintype P s₂]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_; by_cases hω : P {ω} = 0
    · rw [Set.indicator_apply, Set.indicator_apply, hω, ite_self, ite_self]
    · by_cases h2 : ω ∈ s₂
      · have h1 : ω ∈ s₁ := Prod.ext ((hψ ω hω).symm.trans (congrArg ψ h2)) h2
        rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
      · rw [Set.indicator_of_notMem (fun h ↦ h2 (Prod.mk.inj h).2), Set.indicator_of_notMem h2]
/-- When $M : \Omega \to \mathbb{Z}_d$ is uniformly distributed on $\mathbb{Z}_d$, its Shannon
entropy is $\log d$. -/
theorem shannonEntropyRVReal_eq_log_of_map_uniformFintype {d : ℕ} [NeZero d]
    {M : Ω → ZMod d} {P : Measure Ω} (hM : P.map M = (PMF.uniformFintype (ZMod d)).toMeasure) :
    shannonEntropyRVReal M P = Real.log (d : ℝ) := by
  rw [shannonEntropyRVReal_def, hM]
  have h1 : shannonEntropyReal (PMF.uniformFintype (ZMod d)).toMeasure =
      Real.log (Fintype.card (ZMod d)) := by
    rw [shannonEntropyReal_eq_log_card_iff]; intro x
    rw [PMF.toMeasure_apply_singleton _ x (measurableSet_singleton x), PMF.uniformFintype_apply]
  simpa [ZMod.card d] using h1
/-- Equivalence of imperfect secrecy and absence of a deterministic recovery function when the
message $M : \Omega \to \mathbb{Z}_d$ is uniformly distributed on $\mathbb{Z}_d$. -/
theorem isImperfectlySecretRV_iff_hasNoDeterministicRecovery [Finite Ω]
    [MeasurableSingletonClass Ω] [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {d : ℕ} [NeZero d] {M : Ω → ZMod d} {Z_E : ι → Ω → α} {P : Measure Ω}
    [IsProbabilityMeasure P] (hM : P.map M = (PMF.uniformFintype (ZMod d)).toMeasure) :
    IsImperfectlySecretRV d M Z_E P ↔ HasNoDeterministicRecovery M Z_E P := by
  refine forall_congr' fun i ↦ ?_
  rw [mutualInfoRVBase2_def, shannonEntropyRVReal_eq_log_of_map_uniformFintype hM,
    div_lt_div_iff_of_pos_right (Real.log_pos one_lt_two), sub_lt_self_iff,
    ← condEntropyRVReal_eq_zero_iff_exists_det_recovery (U := M) (V := Z_E i) (P := P)]
  exact ⟨fun h h0 ↦ h.ne' h0, fun h ↦ lt_of_le_of_ne (condEntropyRVReal_nonneg M (Z_E i) P)
    (Ne.symm h)⟩
/-- Collision criterion for `HasNoDeterministicRecovery`: if for every attack index $i$, there exist
positive-probability points $\omega_1, \omega_2 \in \Omega$ with $M(\omega_1) \ne M(\omega_2)$ and
$Z_E(i)(\omega_1) = Z_E(i)(\omega_2)$, then no deterministic function of $Z_E(i)$ recovers $M$. -/
theorem hasNoDeterministicRecovery_of_collision {d : ℕ} {M : Ω → ZMod d} {Z_E : ι → Ω → α}
    {P : Measure Ω} (hcol : ∀ i : ι, ∃ ω₁ ω₂ : Ω,
      P {ω₁} ≠ 0 ∧ P {ω₂} ≠ 0 ∧ M ω₁ ≠ M ω₂ ∧ Z_E i ω₁ = Z_E i ω₂) :
    HasNoDeterministicRecovery M Z_E P := fun i ⟨ψ, hψ⟩ ↦ by
  obtain ⟨ω₁, ω₂, h1, h2, hne, hZ⟩ := hcol i
  exact hne ((hψ ω₁ h1).symm.trans ((congrArg ψ hZ).trans (hψ ω₂ h2)))
/-- Under `PMF.uniformFintype Ω`, every singleton $\{\omega\}$ has nonzero probability. -/
lemma uniformFintype_toMeasure_singleton_ne_zero [Fintype Ω] [Nonempty Ω]
    [MeasurableSingletonClass Ω] (ω : Ω) :
    (PMF.uniformFintype Ω).toMeasure {ω} ≠ 0 := by
  rw [PMF.toMeasure_apply_singleton _ ω (measurableSet_singleton ω), PMF.uniformFintype_apply]
  exact ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top (Fintype.card Ω))
private lemma uniformFintype_prod_toMeasure [Fintype X] [Nonempty X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Fintype Y] [Nonempty Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] :
    (PMF.uniformFintype (X × Y)).toMeasure =
      (PMF.uniformFintype X).toMeasure.prod (PMF.uniformFintype Y).toMeasure := by
  ext s _; rw [measure_eq_sum_singleton_fintype _ s, measure_eq_sum_singleton_fintype _ s]
  refine Finset.sum_congr rfl fun ⟨x, y⟩ _ ↦ ?_; by_cases hxy : (x, y) ∈ s
  · rw [Set.indicator_of_mem hxy, Set.indicator_of_mem hxy,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.uniformFintype_apply,
      ← Set.singleton_prod_singleton, Measure.prod_prod,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.uniformFintype_apply,
      PMF.uniformFintype_apply, Fintype.card_prod, Nat.cast_mul, ENNReal.mul_inv
        (Or.inl (Nat.cast_ne_zero.2 Fintype.card_ne_zero)) (Or.inl (ENNReal.natCast_ne_top _))]
  · rw [Set.indicator_of_notMem hxy, Set.indicator_of_notMem hxy]
/-- Under `PMF.uniformFintype (X × Y)`, `Prod.fst` pushes forward to `PMF.uniformFintype X`. -/
lemma map_fst_uniformFintype_toMeasure [Fintype X] [Nonempty X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Fintype Y] [Nonempty Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] :
    ((PMF.uniformFintype (X × Y)).toMeasure.map Prod.fst) = (PMF.uniformFintype X).toMeasure := by
  rw [uniformFintype_prod_toMeasure, ← Measure.fst, Measure.fst_prod]
private lemma map_equiv_uniformFintype_toMeasure [Fintype Ω] [Nonempty Ω]
    [MeasurableSingletonClass Ω] [Fintype X] [Nonempty X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (e : Ω ≃ X) :
    (PMF.uniformFintype Ω).toMeasure.map e = (PMF.uniformFintype X).toMeasure := by
  ext s _; rw [measure_eq_sum_singleton_fintype _ s, measure_eq_sum_singleton_fintype _ s]
  refine Finset.sum_congr rfl fun x _ ↦ ?_; by_cases hx : x ∈ s
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx,
      Measure.map_apply Measurable.of_discrete (measurableSet_singleton x),
      show e ⁻¹' ({x} : Set X) = {e.symm x} by ext ω; simp [e.eq_symm_apply],
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.uniformFintype_apply, PMF.uniformFintype_apply, Fintype.card_congr e]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
private lemma mutualInfoRVBase2_eq_zero_of_equiv_joint {W : Type*} [Fintype Ω] [Nonempty Ω]
    [MeasurableSingletonClass Ω] [Fintype X] [Nonempty X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Fintype Y] [Nonempty Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] [Finite W] [Nonempty W] {U : Ω → X} {V : Ω → Y}
    (e : Ω ≃ (X × Y) × W) (hUV : ∀ ω : Ω, (U ω, V ω) = (e ω).1) :
    mutualInfoRVBase2 U V (PMF.uniformFintype Ω).toMeasure = 0 := by
  let _ : Fintype W := Fintype.ofFinite W; let _ : MeasurableSpace W := ⊤
  have _ : MeasurableSingletonClass W := ⟨fun _ ↦ trivial⟩
  set P := (PMF.uniformFintype Ω).toMeasure
  set μX := (PMF.uniformFintype X).toMeasure; set μY := (PMF.uniformFintype Y).toMeasure
  have hUV_map : P.map (fun ω ↦ (U ω, V ω)) = μX.prod μY := by
    rw [show (fun ω ↦ (U ω, V ω)) = Prod.fst ∘ e from funext hUV,
      ← Measure.map_map measurable_fst Measurable.of_discrete, map_equiv_uniformFintype_toMeasure e,
      map_fst_uniformFintype_toMeasure, uniformFintype_prod_toMeasure]
  have hU_map : P.map U = μX := by
    rw [show U = Prod.fst ∘ (fun ω ↦ (U ω, V ω)) from rfl,
      ← Measure.map_map measurable_fst Measurable.of_discrete, hUV_map, ← Measure.fst,
      Measure.fst_prod]
  rw [mutualInfoRVBase2_eq_zero_iff, condEntropyRVReal_def, shannonEntropyRVReal_def, hUV_map,
    hU_map]; exact condEntropyReal_prod μX μY
private lemma mutualInfoRVBase2_eq_zero_of_equiv [Fintype Ω] [Nonempty Ω]
    [MeasurableSingletonClass Ω] [Fintype X] [Nonempty X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Fintype Y] [Nonempty Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {U : Ω → X} {V : Ω → Y}
    (e : Ω ≃ X × Y) (hUV : ∀ ω : Ω, (U ω, V ω) = e ω) :
    mutualInfoRVBase2 U V (PMF.uniformFintype Ω).toMeasure = 0 :=
  mutualInfoRVBase2_eq_zero_of_equiv_joint (e.trans (Equiv.prodPUnit.{0} (X × Y)).symm) hUV

end SecrecyDefinitions

/-! ### Section 2: One-Hop Relay Scalar-Linear Code with Intermediate Randomness -/

section ScalarLinearWithRandomness
variable {d : ℕ}

/-- Sample space $(M, L, L') \in \mathbb{Z}_d^3$ for the one-hop scalar-linear code with
intermediate randomness. -/
abbrev ScalarLinearRandSpace (d : ℕ) : Type := ZMod d × ZMod d × ZMod d
/-- Uniform probability measure on $\mathbb{Z}_d^3$ for $(M, L, L')$. -/
def scalarLinearWithRandMeasure (d : ℕ) [NeZero d] : Measure (ScalarLinearRandSpace d) :=
  (PMF.uniformFintype (ScalarLinearRandSpace d)).toMeasure
instance instIsProbabilityMeasureScalarLinearWithRand [NeZero d] :
    IsProbabilityMeasure (scalarLinearWithRandMeasure d) := by
  unfold scalarLinearWithRandMeasure; infer_instance
/-- Message random variable $M(\omega) = \omega_1$ on `ScalarLinearRandSpace d`. -/
def scalarLinearWithRandM (ω : ScalarLinearRandSpace d) : ZMod d := ω.1
/-- First outgoing source edge $Y_1(\omega) = L = \omega_{2,1}$. -/
def scalarLinearWithRandY1 (ω : ScalarLinearRandSpace d) : ZMod d := ω.2.1
/-- Second outgoing source edge $Y_2(\omega) = M + L = \omega_1 + \omega_{2,1}$. -/
def scalarLinearWithRandY2 (ω : ScalarLinearRandSpace d) : ZMod d := ω.1 + ω.2.1
/-- First outgoing intermediate-node edge $Y_3(\omega) = L' = \omega_{2,2}$. -/
def scalarLinearWithRandY3 (ω : ScalarLinearRandSpace d) : ZMod d := ω.2.2
/-- Second outgoing intermediate-node edge $Y_4(\omega) = Y_2 - Y_1 + L'$. -/
def scalarLinearWithRandY4 (ω : ScalarLinearRandSpace d) : ZMod d :=
  scalarLinearWithRandY2 ω - scalarLinearWithRandY1 ω + ω.2.2
/-- Linear decoder $\psi(y_3, y_4) = y_4 - y_3$ at the destination node. -/
def scalarLinearWithRandDecode (y3 y4 : ZMod d) : ZMod d := y4 - y3
/-- Algebraic simplification $Y_4(\omega) = M + L'$. -/
@[simp, grind =]
theorem scalarLinearWithRandY4_eq (ω : ScalarLinearRandSpace d) :
    scalarLinearWithRandY4 ω = ω.1 + ω.2.2 := by
  unfold scalarLinearWithRandY4 scalarLinearWithRandY2 scalarLinearWithRandY1; ring
/-- Decoding correctness $\psi(Y_3(\omega), Y_4(\omega)) = M(\omega)$ for all
$(M, L, L') \in \mathbb{Z}_d^3$. -/
theorem scalarLinearWithRandDecode_correct (ω : ScalarLinearRandSpace d) :
    scalarLinearWithRandDecode (scalarLinearWithRandY3 ω) (scalarLinearWithRandY4 ω) =
      scalarLinearWithRandM ω := by
  unfold scalarLinearWithRandDecode scalarLinearWithRandY3 scalarLinearWithRandM
  rw [scalarLinearWithRandY4_eq]; ring
/-- Base-2 transmission rate $\log_2 d$ of the one-hop scalar-linear code with intermediate
randomness. -/
def scalarLinearWithRandRate (d : ℕ) : ℝ := Real.log (d : ℝ) / Real.log 2
/-- Definitional unfolding of `scalarLinearWithRandRate`. -/
lemma scalarLinearWithRandRate_def (d : ℕ) :
    scalarLinearWithRandRate d = Real.log (d : ℝ) / Real.log 2 := rfl
/-- Under the uniform distribution on $(M, L, L') \in \mathbb{Z}_d^3$, the base-2 message entropy
equals `scalarLinearWithRandRate d` ($\log_2 d$ bits per channel use). -/
theorem shannonEntropyRVReal_scalarLinearWithRandM_div_log_two (d : ℕ) [NeZero d] :
    InformationTheory.shannonEntropyRVReal (scalarLinearWithRandM (d := d))
      (scalarLinearWithRandMeasure d) / Real.log 2 = scalarLinearWithRandRate d := by
  rw [show scalarLinearWithRandM (d := d) = Prod.fst from rfl, scalarLinearWithRandMeasure,
    shannonEntropyRVReal_eq_log_of_map_uniformFintype map_fst_uniformFintype_toMeasure,
    scalarLinearWithRandRate_def]

variable [NeZero d]

/-- Family of the four passive wiretap observation pairs $(Y_1, Y_3)$, $(Y_1, Y_4)$, $(Y_2, Y_3)$,
$(Y_2, Y_4)$ indexed by `Fin 2 × Fin 2`. -/
def scalarLinearWithRandPassiveObs (idx : Fin 2 × Fin 2) (ω : ScalarLinearRandSpace d) :
    ZMod d × ZMod d :=
  (if idx.1 = 0 then scalarLinearWithRandY1 ω else scalarLinearWithRandY2 ω,
   if idx.2 = 0 then scalarLinearWithRandY3 ω else scalarLinearWithRandY4 ω)
/-- Active and adaptive attack parameterized by first-layer edge choice `firstEdge : Bool`
(`false` for $e(1)$, `true` for $e(2)$), replacement rule `modify`, and adaptive second-layer edge
choice `secondEdge` (`false` for $e(3)$, `true` for $e(4)$). -/
structure ScalarLinearActiveAdaptiveAttack (d : ℕ) where
  /-- First-layer edge choice (`false` for $e(1)$, `true` for $e(2)$). -/
  firstEdge : Bool
  /-- Active modification map replacing the observed symbol $Y_i$ by $\mu(Y_i)$. -/
  modify : ZMod d → ZMod d
  /-- Adaptive selection of the second-layer edge (`false` for $e(3)$, `true` for $e(4)$). -/
  secondEdge : ZMod d → Bool
/-- Eve's joint observation $(Z_1, Z_2) \in \mathbb{Z}_d \times \mathbb{Z}_d$ under an active and
adaptive attack `atk : ScalarLinearActiveAdaptiveAttack d`. -/
def scalarLinearWithRandActiveAdaptiveObs (atk : ScalarLinearActiveAdaptiveAttack d)
    (ω : ScalarLinearRandSpace d) : ZMod d × ZMod d :=
  if atk.firstEdge = false then
    let y1 := scalarLinearWithRandY1 ω
    (y1, if atk.secondEdge y1 = false then ω.2.2
         else scalarLinearWithRandY2 ω - atk.modify y1 + ω.2.2)
  else
    let y2 := scalarLinearWithRandY2 ω
    (y2, if atk.secondEdge y2 = false then ω.2.2
         else atk.modify y2 - scalarLinearWithRandY1 ω + ω.2.2)
private def scalarLinearWithRandActiveAdaptiveEquiv (atk : ScalarLinearActiveAdaptiveAttack d) :
    ScalarLinearRandSpace d ≃ ZMod d × (ZMod d × ZMod d) :=
  if h1 : atk.firstEdge = false then
    { toFun := fun ω ↦ (ω.1, scalarLinearWithRandActiveAdaptiveObs atk ω)
      invFun := fun ⟨m, y1, z2⟩ ↦
        (m, y1, if atk.secondEdge y1 = false then z2 else z2 - (m + y1 - atk.modify y1))
      left_inv := fun ⟨m, l, l'⟩ ↦ by
        dsimp [scalarLinearWithRandActiveAdaptiveObs, scalarLinearWithRandY1,
          scalarLinearWithRandY2]
        rw [ite_eq_left h1]; split_ifs <;> ext <;> ring
      right_inv := fun ⟨m, y1, z2⟩ ↦ by
        dsimp [scalarLinearWithRandActiveAdaptiveObs, scalarLinearWithRandY1,
          scalarLinearWithRandY2]
        rw [ite_eq_left h1]; split_ifs <;> ext <;> ring }
  else
    { toFun := fun ω ↦ (ω.1, scalarLinearWithRandActiveAdaptiveObs atk ω)
      invFun := fun ⟨m, y2, z2⟩ ↦ (m, y2 - m,
        if atk.secondEdge y2 = false then z2 else z2 - (atk.modify y2 - (y2 - m)))
      left_inv := fun ⟨m, l, l'⟩ ↦ by
        dsimp [scalarLinearWithRandActiveAdaptiveObs, scalarLinearWithRandY1,
          scalarLinearWithRandY2]
        rw [ite_eq_right h1]; split_ifs <;> ext <;> ring
      right_inv := fun ⟨m, y2, z2⟩ ↦ by
        dsimp [scalarLinearWithRandActiveAdaptiveObs, scalarLinearWithRandY1,
          scalarLinearWithRandY2]
        rw [ite_eq_right h1]; simp only [add_sub_cancel]; split_ifs <;> ext <;> ring }
/-- Every active and adaptive attack on the one-hop scalar-linear code with intermediate randomness
has zero mutual information with the message $M$. -/
theorem isPerfectlySecretRV_scalarLinearWithRand_activeAdaptive :
    IsPerfectlySecretRV (d := d) scalarLinearWithRandM
      scalarLinearWithRandActiveAdaptiveObs (scalarLinearWithRandMeasure d) := fun atk ↦
  mutualInfoRVBase2_eq_zero_of_equiv (scalarLinearWithRandActiveAdaptiveEquiv atk) fun ω ↦ by
    unfold scalarLinearWithRandActiveAdaptiveEquiv; split_ifs <;> rfl
/-- The one-hop scalar-linear code with intermediate randomness is perfectly secret against all four
passive wiretap observation pairs $(Y_1, Y_3)$, $(Y_1, Y_4)$, $(Y_2, Y_3)$, $(Y_2, Y_4)$. -/
theorem isPerfectlySecretRV_scalarLinearWithRand_passive :
    IsPerfectlySecretRV (d := d) scalarLinearWithRandM
      scalarLinearWithRandPassiveObs (scalarLinearWithRandMeasure d) := fun idx ↦ by
  let atk : ScalarLinearActiveAdaptiveAttack d :=
    { firstEdge := decide (idx.1 ≠ 0), modify := id, secondEdge := fun _ ↦ decide (idx.2 ≠ 0) }
  have hobs : scalarLinearWithRandPassiveObs idx = scalarLinearWithRandActiveAdaptiveObs atk :=
    funext fun ω ↦ by
      unfold scalarLinearWithRandPassiveObs scalarLinearWithRandActiveAdaptiveObs
        scalarLinearWithRandY3 scalarLinearWithRandY4
      dsimp [atk]; by_cases h1 : idx.1 = 0 <;> by_cases h2 : idx.2 = 0 <;> simp [h1, h2]
  rw [hobs]; exact isPerfectlySecretRV_scalarLinearWithRand_activeAdaptive atk

end ScalarLinearWithRandomness

/-! ### Section 3: Scalar-Linear Codes Without Intermediate Randomness & Composite Counterexample -/

section ScalarLinearWithoutRandomness

/-- A general one-hop scalar-linear network code without intermediate randomness over a commutative
ring $R$: encoder $Y_1 = s_1 m + t_1 l$, $Y_2 = s_2 m + t_2 l$; relay $Y_3 = a y_1 + b y_2$,
$Y_4 = c y_1 + e y_2$; decoder $\psi(y_3, y_4) = u y_3 + v y_4$. -/
structure OneHopScalarLinearCode (R : Type*) [CommRing R] where
  /-- Message and randomness coefficients on edges $e(1), e(2)$, relay coefficients on $e(3), e(4)$,
  and decoder coefficients. -/
  (s₁ t₁ s₂ t₂ a b c e u v : R)

namespace OneHopScalarLinearCode
variable {R : Type*} [CommRing R] (C : OneHopScalarLinearCode R)

/-- First source edge $Y_1(m, l) = s_1 m + t_1 l$. -/
def enc1 (m l : R) : R := C.s₁ * m + C.t₁ * l
/-- Second source edge $Y_2(m, l) = s_2 m + t_2 l$. -/
def enc2 (m l : R) : R := C.s₂ * m + C.t₂ * l
/-- First relay output $Y_3(y_1, y_2) = a y_1 + b y_2$. -/
def relay3 (y₁ y₂ : R) : R := C.a * y₁ + C.b * y₂
/-- Second relay output $Y_4(y_1, y_2) = c y_1 + e y_2$. -/
def relay4 (y₁ y₂ : R) : R := C.c * y₁ + C.e * y₂
/-- Composed signal $Y_3(m, l)$ on edge $e(3)$. -/
def obs3 (m l : R) : R := C.relay3 (C.enc1 m l) (C.enc2 m l)
/-- Composed signal $Y_4(m, l)$ on edge $e(4)$. -/
def obs4 (m l : R) : R := C.relay4 (C.enc1 m l) (C.enc2 m l)
/-- Destination linear decoder $\psi(y_3, y_4) = u y_3 + v y_4$. -/
def decode (y₃ y₄ : R) : R := C.u * y₃ + C.v * y₄
/-- Decoding correctness: $\psi(Y_3(m, l), Y_4(m, l)) = m$ for all $m, l \in R$. -/
def IsCorrect : Prop := ∀ m l : R, C.decode (C.obs3 m l) (C.obs4 m l) = m
/-- Passive wiretap observation pair indexed by `idx : Fin 2 × Fin 2` for $(Y_1, Y_3)$,
$(Y_1, Y_4)$, $(Y_2, Y_3)$, $(Y_2, Y_4)$. -/
def passiveObs (idx : Fin 2 × Fin 2) (ω : R × R) : R × R :=
  (if idx.1 = 0 then C.enc1 ω.1 ω.2 else C.enc2 ω.1 ω.2,
   if idx.2 = 0 then C.obs3 ω.1 ω.2 else C.obs4 ω.1 ω.2)
/-- Over any local commutative ring $R$, in any correct one-hop scalar-linear code without
intermediate randomness, at least one of the four relay coefficients $a, b, c, e$ is a unit. -/
theorem exists_relay_coeff_isUnit_of_isLocalRing [IsLocalRing R] (hcorr : C.IsCorrect) :
    IsUnit C.a ∨ IsUnit C.b ∨ IsUnit C.c ∨ IsUnit C.e := by
  by_contra hnot; push Not at hnot; rcases hnot with ⟨ha, hb, hc, he⟩
  let mI := IsLocalRing.maximalIdeal R
  have h3 : C.obs3 1 0 ∈ mI := mI.add_mem (mI.mul_mem_right _ ha) (mI.mul_mem_right _ hb)
  have h4 : C.obs4 1 0 ∈ mI := mI.add_mem (mI.mul_mem_right _ hc) (mI.mul_mem_right _ he)
  have hdec : C.decode (C.obs3 1 0) (C.obs4 1 0) ∈ mI :=
    mI.add_mem (mI.mul_mem_left _ h3) (mI.mul_mem_left _ h4)
  rw [hcorr 1 0] at hdec
  exact (Ideal.ne_top_iff_one mI).1 (Ideal.IsMaximal.ne_top inferInstance) hdec
private lemma linear_unit_elim_left (u v x w y z a b : R) (hx : IsUnit x) :
    v * (z - y * ↑hx.unit⁻¹ * w) * b + (u + v * y * ↑hx.unit⁻¹) * (x * a + w * b) =
      u * (x * a + w * b) + v * (y * a + z * b) := by
  rw [show v * (z - y * ↑hx.unit⁻¹ * w) * b + (u + v * y * ↑hx.unit⁻¹) * (x * a + w * b) =
      u * (x * a + w * b) + v * (y * ((↑hx.unit⁻¹ * x) * a) + z * b) by ring,
    hx.val_inv_mul, one_mul]
private lemma linear_unit_elim_right (u v w x y z a b : R) (hx : IsUnit x) :
    v * (y - z * ↑hx.unit⁻¹ * w) * a + (u + v * z * ↑hx.unit⁻¹) * (w * a + x * b) =
      u * (w * a + x * b) + v * (y * a + z * b) := by
  rw [show v * (y - z * ↑hx.unit⁻¹ * w) * a + (u + v * z * ↑hx.unit⁻¹) * (w * a + x * b) =
      u * (w * a + x * b) + v * (y * a + z * ((↑hx.unit⁻¹ * x) * b)) by ring,
    hx.val_inv_mul, one_mul]

/-- Over any local commutative ring $R$, any correct one-hop scalar-linear code without intermediate
randomness admits an $R$-linear recovery map $\tilde{\psi}(z_1, z_2) = \alpha z_1 + \beta z_2$ on at
least one of the four passive wiretap pairs $(Y_1, Y_3)$, $(Y_1, Y_4)$, $(Y_2, Y_3)$, $(Y_2, Y_4)$
recovering $m$ for all $(m, l) \in R^2$. -/
theorem exists_passive_linear_recovery_of_isLocalRing [IsLocalRing R] (hcorr : C.IsCorrect) :
    ∃ (idx : Fin 2 × Fin 2) (α β : R),
      ∀ m l : R, α * (C.passiveObs idx (m, l)).1 + β * (C.passiveObs idx (m, l)).2 = m := by
  rcases C.exists_relay_coeff_isUnit_of_isLocalRing hcorr with ha | hb | hc | he
  · exact ⟨(1, 0), C.v * (C.e - C.c * ↑ha.unit⁻¹ * C.b), C.u + C.v * C.c * ↑ha.unit⁻¹, fun m l ↦
      (linear_unit_elim_left C.u C.v C.a C.b C.c C.e (C.enc1 m l) (C.enc2 m l) ha).trans
        (hcorr m l)⟩
  · exact ⟨(0, 0), C.v * (C.c - C.e * ↑hb.unit⁻¹ * C.a), C.u + C.v * C.e * ↑hb.unit⁻¹, fun m l ↦
      (linear_unit_elim_right C.u C.v C.a C.b C.c C.e (C.enc1 m l) (C.enc2 m l) hb).trans
        (hcorr m l)⟩
  · refine ⟨(1, 1), C.u * (C.b - C.a * ↑hc.unit⁻¹ * C.e), C.v + C.u * C.a * ↑hc.unit⁻¹,
      fun m l ↦ ?_⟩
    simpa [passiveObs, decode, obs3, obs4, relay3, relay4, add_comm] using
      (linear_unit_elim_left C.v C.u C.c C.e C.a C.b (C.enc1 m l) (C.enc2 m l) hc).trans
        (by simpa [decode, obs3, obs4, relay3, relay4, add_comm] using hcorr m l)
  · refine ⟨(0, 1), C.u * (C.a - C.b * ↑he.unit⁻¹ * C.c), C.v + C.u * C.b * ↑he.unit⁻¹,
      fun m l ↦ ?_⟩
    simpa [passiveObs, decode, obs3, obs4, relay3, relay4, add_comm] using
      (linear_unit_elim_right C.v C.u C.c C.e C.a C.b (C.enc1 m l) (C.enc2 m l) he).trans
        (by simpa [decode, obs3, obs4, relay3, relay4, add_comm] using hcorr m l)
/-- Over $\mathbb{Z}_{p^k}$ for any prime $p$ and $k \ge 1$, every correct one-hop scalar-linear
code without intermediate randomness is insecure against passive attacks under uniform $(M, L)$. -/
theorem isInsecureRV_zmod_prime_pow {p k : ℕ} [Fact p.Prime] [NeZero k]
    (C : OneHopScalarLinearCode (ZMod (p ^ k))) (hcorr : C.IsCorrect) :
    IsInsecureRV (p ^ k) Prod.fst C.passiveObs
      (PMF.uniformFintype (ZMod (p ^ k) × ZMod (p ^ k))).toMeasure := by
  rw [isInsecureRV_iff, isImperfectlySecretRV_iff_hasNoDeterministicRecovery
    map_fst_uniformFintype_toMeasure, hasNoDeterministicRecovery_iff]; push Not
  obtain ⟨idx, α, β, hrec⟩ := C.exists_passive_linear_recovery_of_isLocalRing hcorr
  exact ⟨idx, fun z ↦ α * z.1 + β * z.2, fun ⟨m, l⟩ _ ↦ hrec m l⟩
/-- Over $\mathbb{Z}_p$ for any prime $p$, every correct one-hop scalar-linear code without
intermediate randomness is insecure against passive attacks under uniform $(M, L)$. -/
theorem isInsecureRV_zmod_prime {p : ℕ} [Fact p.Prime]
    (C : OneHopScalarLinearCode (ZMod p)) (hcorr : C.IsCorrect) :
    IsInsecureRV p Prod.fst C.passiveObs
      (PMF.uniformFintype (ZMod p × ZMod p)).toMeasure := by
  rw [isInsecureRV_iff, isImperfectlySecretRV_iff_hasNoDeterministicRecovery
    map_fst_uniformFintype_toMeasure, hasNoDeterministicRecovery_iff]; push Not
  obtain ⟨idx, α, β, hrec⟩ := C.exists_passive_linear_recovery_of_isLocalRing hcorr
  exact ⟨idx, fun z ↦ α * z.1 + β * z.2, fun ⟨m, l⟩ _ ↦ hrec m l⟩

end OneHopScalarLinearCode

/-- Over any field $K$ and any nonempty source randomness type $\Lambda$, every correct one-hop
code with arbitrary (possibly nonlinear) encoder and decoder and a $K$-linear intermediate relay
without intermediate randomness admits a deterministic passive recovery map on one of the four
edge pairs $(Y_1, Y_3)$, $(Y_2, Y_3)$, $(Y_1, Y_4)$, $(Y_2, Y_4)$. -/
theorem exists_passive_recovery_of_linearRelay_field {K Λ : Type*} [Field K] [Nonempty Λ]
    (enc : K × Λ → K × K) (a b c e : K) (dec : K × K → K)
    (hcorr : ∀ m l, dec (a * (enc (m, l)).1 + b * (enc (m, l)).2,
      c * (enc (m, l)).1 + e * (enc (m, l)).2) = m) :
    (∃ ψ : K × K → K, ∀ m l, ψ ((enc (m, l)).1, a * (enc (m, l)).1 + b * (enc (m, l)).2) = m) ∨
    (∃ ψ : K × K → K, ∀ m l, ψ ((enc (m, l)).2, a * (enc (m, l)).1 + b * (enc (m, l)).2) = m) ∨
    (∃ ψ : K × K → K, ∀ m l, ψ ((enc (m, l)).1, c * (enc (m, l)).1 + e * (enc (m, l)).2) = m) ∨
    (∃ ψ : K × K → K, ∀ m l, ψ ((enc (m, l)).2, c * (enc (m, l)).1 + e * (enc (m, l)).2) = m) := by
  by_cases ha : a ≠ 0
  · refine Or.inr <| Or.inl ⟨fun ⟨y₂, y₃⟩ ↦ dec (y₃, c * (a⁻¹ * (y₃ - b * y₂)) + e * y₂),
      fun m l ↦ by dsimp; rw [add_sub_cancel_right, inv_mul_cancel_left₀ ha]; exact hcorr m l⟩
  by_cases hb : b ≠ 0
  · refine Or.inl ⟨fun ⟨y₁, y₃⟩ ↦ dec (y₃, c * y₁ + e * (b⁻¹ * (y₃ - a * y₁))),
      fun m l ↦ by dsimp; rw [add_sub_cancel_left, inv_mul_cancel_left₀ hb]; exact hcorr m l⟩
  by_cases hc : c ≠ 0
  · refine Or.inr <| Or.inr <| Or.inr ⟨fun ⟨y₂, y₄⟩ ↦ dec (a * (c⁻¹ * (y₄ - e * y₂)) + b * y₂, y₄),
      fun m l ↦ by dsimp; rw [add_sub_cancel_right, inv_mul_cancel_left₀ hc]; exact hcorr m l⟩
  by_cases he : e ≠ 0
  · refine Or.inr <| Or.inr <| Or.inl ⟨fun ⟨y₁, y₄⟩ ↦ dec (a * y₁ + b * (e⁻¹ * (y₄ - c * y₁)), y₄),
      fun m l ↦ by dsimp; rw [add_sub_cancel_left, inv_mul_cancel_left₀ he]; exact hcorr m l⟩
  push Not at ha hb hc he; obtain ⟨l₀⟩ := ‹Nonempty Λ›
  have h0 := hcorr 0 l₀; have h1 := hcorr 1 l₀
  simp only [ha, hb, hc, he, zero_mul, add_zero] at h0 h1
  exact False.elim (zero_ne_one (h0.symm.trans h1))

/-- Over $\mathbb{Z}_{p^k}$ ($p$ prime, $k \ge 1$) with arbitrary multi-variable source randomness
$l \in \mathbb{Z}_{p^k}^r$, affine-linear source encoders $Y_1, Y_2$, scalar-linear relay
$Y_3 = a Y_1 + b Y_2$, $Y_4 = c Y_1 + e Y_2$, and an arbitrary (possibly nonlinear) decoder
$\mathrm{dec}(Y_3, Y_4) = m$, at least one relay coefficient $a, b, c, e$ is a unit and Eve has a
deterministic passive recovery function $\psi$ on one of $(Y_1, Y_3)$, $(Y_2, Y_3)$, $(Y_1, Y_4)$,
$(Y_2, Y_4)$. -/
theorem exists_passive_recovery_of_multiRand_linearRelay_zmod_prime_pow
    {p k r : ℕ} [Fact p.Prime] [NeZero k]
    (s₁ s₂ : ZMod (p ^ k)) (t₁ t₂ : Fin r → ZMod (p ^ k)) (c₁ c₂ a b c e : ZMod (p ^ k))
    (dec : ZMod (p ^ k) × ZMod (p ^ k) → ZMod (p ^ k))
    (hcorr : ∀ (m : ZMod (p ^ k)) (l : Fin r → ZMod (p ^ k)),
      dec (a * (s₁ * m + ∑ i, t₁ i * l i + c₁) + b * (s₂ * m + ∑ i, t₂ i * l i + c₂),
           c * (s₁ * m + ∑ i, t₁ i * l i + c₁) + e * (s₂ * m + ∑ i, t₂ i * l i + c₂)) = m) :
    (IsUnit a ∨ IsUnit b ∨ IsUnit c ∨ IsUnit e) ∧
    ((∃ ψ : ZMod (p ^ k) × ZMod (p ^ k) → ZMod (p ^ k),
        ∀ (m : ZMod (p ^ k)) (l : Fin r → ZMod (p ^ k)),
          ψ (s₁ * m + ∑ i, t₁ i * l i + c₁,
             a * (s₁ * m + ∑ i, t₁ i * l i + c₁) + b * (s₂ * m + ∑ i, t₂ i * l i + c₂)) = m) ∨
     (∃ ψ : ZMod (p ^ k) × ZMod (p ^ k) → ZMod (p ^ k),
        ∀ (m : ZMod (p ^ k)) (l : Fin r → ZMod (p ^ k)),
          ψ (s₂ * m + ∑ i, t₂ i * l i + c₂,
             a * (s₁ * m + ∑ i, t₁ i * l i + c₁) + b * (s₂ * m + ∑ i, t₂ i * l i + c₂)) = m) ∨
     (∃ ψ : ZMod (p ^ k) × ZMod (p ^ k) → ZMod (p ^ k),
        ∀ (m : ZMod (p ^ k)) (l : Fin r → ZMod (p ^ k)),
          ψ (s₁ * m + ∑ i, t₁ i * l i + c₁,
             c * (s₁ * m + ∑ i, t₁ i * l i + c₁) + e * (s₂ * m + ∑ i, t₂ i * l i + c₂)) = m) ∨
     (∃ ψ : ZMod (p ^ k) × ZMod (p ^ k) → ZMod (p ^ k),
        ∀ (m : ZMod (p ^ k)) (l : Fin r → ZMod (p ^ k)),
          ψ (s₂ * m + ∑ i, t₂ i * l i + c₂,
             c * (s₁ * m + ∑ i, t₁ i * l i + c₁) + e * (s₂ * m + ∑ i, t₂ i * l i + c₂)) = m)) := by
  have hun : IsUnit a ∨ IsUnit b ∨ IsUnit c ∨ IsUnit e := by
    by_contra hnot; push Not at hnot; rcases hnot with ⟨ha, hb, hc, he⟩
    have hp : p.Prime := Fact.out
    have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
    have hkill : ∀ x : ZMod (p ^ k), ¬ IsUnit x →
        x * ((p ^ (k - 1) : ℕ) : ZMod (p ^ k)) = 0 := fun x hx ↦ by
      rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime] at hx
      have hdvd : p ∣ x.val := by
        by_contra hndvd; exact hx ((hp.coprime_iff_not_dvd.2 hndvd).symm.pow_right k)
      obtain ⟨q, hq⟩ := hdvd
      rw [← ZMod.natCast_zmod_val x, hq, ← Nat.cast_mul,
        show p * q * p ^ (k - 1) = q * (p ^ (k - 1) * p) by ring,
        Nat.pow_pred_mul hk, ZMod.natCast_eq_zero_iff]
      exact dvd_mul_left _ _
    set m₀ : ZMod (p ^ k) := ((p ^ (k - 1) : ℕ) : ZMod (p ^ k))
    have hm0 : m₀ ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (pow_pos hp.pos _)
        (Nat.pow_lt_pow_right hp.one_lt (Nat.sub_lt hk one_pos))
    have hlin : ∀ x y u₁ v₁ u₂ v₂ : ZMod (p ^ k), ¬ IsUnit x → ¬ IsUnit y →
        x * (u₁ * m₀ + v₁) + y * (u₂ * m₀ + v₂) = x * (u₁ * 0 + v₁) + y * (u₂ * 0 + v₂) :=
      fun x y u₁ v₁ u₂ v₂ hx hy ↦ by
        calc _ = x * v₁ + u₁ * (x * m₀) + (y * v₂ + u₂ * (y * m₀)) := by ring
          _ = _ := by rw [hkill x hx, hkill y hy]; ring
    have h0 := hcorr 0 0; have h1 := hcorr m₀ 0
    have hY3 := hlin a b s₁ (∑ i, t₁ i * (0 : Fin r → ZMod (p ^ k)) i + c₁) s₂
      (∑ i, t₂ i * (0 : Fin r → ZMod (p ^ k)) i + c₂) ha hb
    have hY4 := hlin c e s₁ (∑ i, t₁ i * (0 : Fin r → ZMod (p ^ k)) i + c₁) s₂
      (∑ i, t₂ i * (0 : Fin r → ZMod (p ^ k)) i + c₂) hc he
    rw [← add_assoc (s₁ * m₀), ← add_assoc (s₂ * m₀), ← add_assoc (s₁ * 0),
      ← add_assoc (s₂ * 0)] at hY3 hY4
    rw [hY3, hY4, h0] at h1; exact hm0 h1.symm
  refine ⟨hun, ?_⟩
  rcases hun with ha | hb | hc | he
  · refine Or.inr <| Or.inl ⟨fun ⟨z₂, z₃⟩ ↦ dec (z₃, c * (↑ha.unit⁻¹ * (z₃ - b * z₂)) + e * z₂),
      fun m l ↦ ?_⟩
    dsimp only; rw [add_sub_cancel_right, ← mul_assoc _ a, ha.val_inv_mul, one_mul]
    exact hcorr m l
  · refine Or.inl ⟨fun ⟨z₁, z₃⟩ ↦ dec (z₃, c * z₁ + e * (↑hb.unit⁻¹ * (z₃ - a * z₁))),
      fun m l ↦ ?_⟩
    dsimp only; rw [add_sub_cancel_left, ← mul_assoc _ b, hb.val_inv_mul, one_mul]; exact hcorr m l
  · refine Or.inr <| Or.inr <| Or.inr
      ⟨fun ⟨z₂, z₄⟩ ↦ dec (a * (↑hc.unit⁻¹ * (z₄ - e * z₂)) + b * z₂, z₄), fun m l ↦ ?_⟩
    dsimp only; rw [add_sub_cancel_right, ← mul_assoc _ c, hc.val_inv_mul, one_mul]
    exact hcorr m l
  · refine Or.inr <| Or.inr <| Or.inl
      ⟨fun ⟨z₁, z₄⟩ ↦ dec (a * z₁ + b * (↑he.unit⁻¹ * (z₄ - c * z₁)), z₄), fun m l ↦ ?_⟩
    dsimp only; rw [add_sub_cancel_left, ← mul_assoc _ e, he.val_inv_mul, one_mul]; exact hcorr m l
/-- Concrete one-hop scalar-linear code over $R$ without intermediate randomness
($Y_1 = L$, $Y_2 = M + L$, $Y_3 = Y_1$, $Y_4 = Y_2$, $\psi(Y_3, Y_4) = Y_4 - Y_3$). -/
def canonicalForwardingLinearCode (R : Type*) [CommRing R] : OneHopScalarLinearCode R :=
  ⟨0, 1, 1, 1, 1, 0, 0, 1, -1, 1⟩
/-- `canonicalForwardingLinearCode R` satisfies `IsCorrect` over any commutative ring $R$. -/
theorem canonicalForwardingLinearCode_isCorrect (R : Type*) [CommRing R] :
    (canonicalForwardingLinearCode R).IsCorrect := fun m l ↦ by
  unfold OneHopScalarLinearCode.decode OneHopScalarLinearCode.obs3 OneHopScalarLinearCode.obs4
    OneHopScalarLinearCode.relay3 OneHopScalarLinearCode.relay4 OneHopScalarLinearCode.enc1
    OneHopScalarLinearCode.enc2 canonicalForwardingLinearCode; ring
/-- Counterexample scalar-linear one-hop code over $\mathbb{Z}_6$ without intermediate randomness
using the orthogonal non-unit idempotents $3, 4 \in \mathbb{Z}_6$ ($3 + 4 = 7 \equiv 1 \pmod 6$):
$Y_1 = L$, $Y_2 = M + L$, $Y_3 = 3(Y_2 - Y_1) = 3M$, $Y_4 = 4(Y_2 - Y_1) = 4M$, and
$\psi(Y_3, Y_4) = Y_3 + Y_4 = M$. -/
def zmodSixIdempotentCode : OneHopScalarLinearCode (ZMod 6) := ⟨0, 1, 1, 1, -3, 3, -4, 4, 1, 1⟩
/-- `zmodSixIdempotentCode` decodes every message $m \in \mathbb{Z}_6$ correctly for all
$l \in \mathbb{Z}_6$. -/
theorem zmodSixIdempotentCode_isCorrect : zmodSixIdempotentCode.IsCorrect := by
  unfold OneHopScalarLinearCode.IsCorrect; decide
/-- None of the four passive wiretap observation pairs $(Y_1, Y_3)$, $(Y_1, Y_4)$, $(Y_2, Y_3)$,
$(Y_2, Y_4)$ of `zmodSixIdempotentCode` admits a deterministic recovery function for $M$. -/
theorem hasNoDeterministicRecovery_zmodSixIdempotentCode :
    HasNoDeterministicRecovery Prod.fst zmodSixIdempotentCode.passiveObs
      (PMF.uniformFintype (ZMod 6 × ZMod 6)).toMeasure := by
  have hu := uniformFintype_toMeasure_singleton_ne_zero (Ω := ZMod 6 × ZMod 6)
  refine hasNoDeterministicRecovery_of_collision fun idx ↦ ?_; fin_cases idx
  · exact ⟨(0, 0), (2, 0), hu _, hu _, by decide, by decide⟩
  · exact ⟨(0, 0), (3, 0), hu _, hu _, by decide, by decide⟩
  · exact ⟨(0, 0), (2, 4), hu _, hu _, by decide, by decide⟩
  · exact ⟨(0, 0), (3, 3), hu _, hu _, by decide, by decide⟩
/-- `zmodSixIdempotentCode` is a scalar-linear one-hop code over $\mathbb{Z}_6$ without intermediate
randomness that is imperfectly secret against all passive wiretap attacks. -/
theorem isImperfectlySecretRV_zmodSixIdempotentCode :
    IsImperfectlySecretRV 6 Prod.fst zmodSixIdempotentCode.passiveObs
      (PMF.uniformFintype (ZMod 6 × ZMod 6)).toMeasure :=
  (isImperfectlySecretRV_iff_hasNoDeterministicRecovery map_fst_uniformFintype_toMeasure).2
    hasNoDeterministicRecovery_zmodSixIdempotentCode
/-- Eve's joint observation under an active and adaptive attack on `zmodSixIdempotentCode`. -/
def zmodSixIdempotentActiveAdaptiveObs (atk : ScalarLinearActiveAdaptiveAttack 6)
    (ω : ZMod 6 × ZMod 6) : ZMod 6 × ZMod 6 :=
  let y1 := zmodSixIdempotentCode.enc1 ω.1 ω.2; let y2 := zmodSixIdempotentCode.enc2 ω.1 ω.2
  if atk.firstEdge = false then
    (y1, if atk.secondEdge y1 = false then zmodSixIdempotentCode.relay3 (atk.modify y1) y2
         else zmodSixIdempotentCode.relay4 (atk.modify y1) y2)
  else
    (y2, if atk.secondEdge y2 = false then zmodSixIdempotentCode.relay3 y1 (atk.modify y2)
         else zmodSixIdempotentCode.relay4 y1 (atk.modify y2))
private def zmodSixCollisionPoint (b1 b2 : Bool) : ZMod 6 × ZMod 6 :=
  if b1 = false then (if b2 = false then (2, 0) else (3, 0))
  else (if b2 = false then (2, 4) else (3, 3))
/-- `zmodSixIdempotentCode` remains imperfectly secret even against arbitrary active and adaptive
attacks. -/
theorem isImperfectlySecretRV_zmodSixIdempotentCode_activeAdaptive :
    IsImperfectlySecretRV 6 Prod.fst zmodSixIdempotentActiveAdaptiveObs
      (PMF.uniformFintype (ZMod 6 × ZMod 6)).toMeasure := by
  rw [isImperfectlySecretRV_iff_hasNoDeterministicRecovery map_fst_uniformFintype_toMeasure]
  refine hasNoDeterministicRecovery_of_collision fun atk ↦ ?_
  generalize hb1 : atk.firstEdge = b1; generalize hb2 : atk.secondEdge 0 = b2
  generalize hu : atk.modify 0 = u
  have hobs : ∀ ω : ZMod 6 × ZMod 6,
      (if b1 = false then zmodSixIdempotentCode.enc1 ω.1 ω.2
       else zmodSixIdempotentCode.enc2 ω.1 ω.2) = 0 →
      zmodSixIdempotentActiveAdaptiveObs atk ω =
        if b1 = false then
          (0, if b2 = false then zmodSixIdempotentCode.relay3 u (zmodSixIdempotentCode.enc2 ω.1 ω.2)
              else zmodSixIdempotentCode.relay4 u (zmodSixIdempotentCode.enc2 ω.1 ω.2))
        else
          (0, if b2 = false then zmodSixIdempotentCode.relay3 (zmodSixIdempotentCode.enc1 ω.1 ω.2) u
              else zmodSixIdempotentCode.relay4 (zmodSixIdempotentCode.enc1 ω.1 ω.2) u) := by
    intro ω h0; unfold zmodSixIdempotentActiveAdaptiveObs; simp only [hb1]
    cases b1 <;> simp only [Bool.true_eq_false, ↓reduceIte] at h0 ⊢ <;> rw [h0, hu, hb2]
  have h0_1 : (if b1 = false then zmodSixIdempotentCode.enc1 0 0
      else zmodSixIdempotentCode.enc2 0 0) = 0 := by clear hobs hb1 hb2 hu; revert b1; decide
  have h0_2 : (if b1 = false then
      zmodSixIdempotentCode.enc1 (zmodSixCollisionPoint b1 b2).1 (zmodSixCollisionPoint b1 b2).2
      else zmodSixIdempotentCode.enc2
        (zmodSixCollisionPoint b1 b2).1 (zmodSixCollisionPoint b1 b2).2) = 0 := by
    clear hobs hb1 hb2 hu h0_1; revert b1 b2; decide
  refine ⟨(0, 0), zmodSixCollisionPoint b1 b2, uniformFintype_toMeasure_singleton_ne_zero _,
    uniformFintype_toMeasure_singleton_ne_zero _,
    by clear hobs hb1 hb2 hu h0_1 h0_2; revert b1 b2; decide, ?_⟩
  rw [hobs (0, 0) h0_1, hobs (zmodSixCollisionPoint b1 b2) h0_2]
  clear hobs hb1 hb2 hu h0_1 h0_2; revert b1 b2 u; decide
/-- Explicit negation of the general-$\mathbb{Z}_d$ passive insecurity claim for one-hop
scalar-linear codes without intermediate randomness, witnessed at $d = 6$ by
`zmodSixIdempotentCode`. -/
theorem not_forall_isInsecureRV_oneHopScalarLinearCode_zmod :
    ¬ ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ C : OneHopScalarLinearCode (ZMod d), C.IsCorrect →
      IsInsecureRV d Prod.fst C.passiveObs (PMF.uniformFintype (ZMod d × ZMod d)).toMeasure := by
  intro h
  exact (h 6 (by decide) zmodSixIdempotentCode zmodSixIdempotentCode_isCorrect)
    isImperfectlySecretRV_zmodSixIdempotentCode

end ScalarLinearWithoutRandomness

/-! ### Section 4: Standard Non-Linear Code, Exact Mutual Information, and Binary Uniqueness -/

section StandardNonlinearCode
variable {d : ℕ}

/-- First source edge $Y_1(m, l) = l$ of the standard non-linear code over $\mathbb{Z}_d$. -/
def standardNonlinearY1 (_m l : ZMod d) : ZMod d := l
/-- Second source edge $Y_2(m, l) = m + l$ of the standard non-linear code over $\mathbb{Z}_d$. -/
def standardNonlinearY2 (m l : ZMod d) : ZMod d := m + l
/-- First intermediate-node relay operation $\varphi_3(y_1, y_2) = y_1 (y_2 - y_1)$ of the standard
non-linear code. -/
def standardNonlinearRelay3 (y1 y2 : ZMod d) : ZMod d := y1 * (y2 - y1)
/-- Second intermediate-node relay operation $\varphi_4(y_1, y_2) = (y_1 + 1)(y_2 - y_1)$ of the
standard non-linear code. -/
def standardNonlinearRelay4 (y1 y2 : ZMod d) : ZMod d := (y1 + 1) * (y2 - y1)
/-- Signal $Y_3(m, l) = Y_1(Y_2 - Y_1)$ on edge $e(3)$ in the standard non-linear code. -/
def standardNonlinearY3 (m l : ZMod d) : ZMod d :=
  standardNonlinearRelay3 (standardNonlinearY1 m l) (standardNonlinearY2 m l)
/-- Signal $Y_4(m, l) = (Y_1 + 1)(Y_2 - Y_1)$ on edge $e(4)$ in the standard non-linear code. -/
def standardNonlinearY4 (m l : ZMod d) : ZMod d :=
  standardNonlinearRelay4 (standardNonlinearY1 m l) (standardNonlinearY2 m l)
/-- Destination decoder $\psi(y_3, y_4) = y_4 - y_3$ for the standard non-linear code over
$\mathbb{Z}_d$. -/
def standardNonlinearDecode (y3 y4 : ZMod d) : ZMod d := y4 - y3
/-- Destination binary decoder $\psi(y_3, y_4) = y_3 + y_4$ for the standard non-linear code over
$\mathbb{Z}_2$. -/
def standardNonlinearDecodeMod2 (y3 y4 : ZMod 2) : ZMod 2 := y3 + y4
/-- In the standard non-linear code, $Y_3(m, l) = l m$. -/
@[simp, grind =]
theorem standardNonlinearY3_eq (m l : ZMod d) : standardNonlinearY3 m l = l * m := by
  unfold standardNonlinearY3 standardNonlinearRelay3 standardNonlinearY1 standardNonlinearY2; ring
/-- In the standard non-linear code, $Y_4(m, l) = l m + m$. -/
@[simp, grind =]
theorem standardNonlinearY4_eq (m l : ZMod d) : standardNonlinearY4 m l = l * m + m := by
  unfold standardNonlinearY4 standardNonlinearRelay4 standardNonlinearY1 standardNonlinearY2; ring
/-- Decoding correctness $Y_4(m, l) - Y_3(m, l) = m$ of the standard non-linear code over
$\mathbb{Z}_d$. -/
theorem standardNonlinearDecode_correct (m l : ZMod d) :
    standardNonlinearDecode (standardNonlinearY3 m l) (standardNonlinearY4 m l) = m := by
  unfold standardNonlinearDecode; rw [standardNonlinearY3_eq, standardNonlinearY4_eq]; ring
/-- Binary decoding correctness $Y_3(m, l) + Y_4(m, l) = m$ of the standard non-linear code over
$\mathbb{Z}_2$. -/
theorem standardNonlinearDecodeMod2_correct (m l : ZMod 2) :
    standardNonlinearDecodeMod2 (standardNonlinearY3 m l) (standardNonlinearY4 m l) = m := by
  revert m l; decide
/-- Quadratic relation $Y_3(m, y_2 - m) = y_2 m - m^2$ when conditioning on $Y_2 = y_2$. -/
theorem standardNonlinearY3_quadratic (y2 m : ZMod d) :
    standardNonlinearY3 m (y2 - m) = y2 * m - m ^ 2 := by rw [standardNonlinearY3_eq]; ring
/-- Quadratic relation $Y_4(m, y_2 - m) = y_2 m + m - m^2$ when conditioning on $Y_2 = y_2$. -/
theorem standardNonlinearY4_quadratic (y2 m : ZMod d) :
    standardNonlinearY4 m (y2 - m) = y2 * m + m - m ^ 2 := by rw [standardNonlinearY4_eq]; ring
/-- At $Y_2 = 0$, the quadratic relation for $Y_3$ gives the same value $-1$ at $m = 1, -1$. -/
theorem standardNonlinearY3_collision_at_Y2_zero :
    standardNonlinearY3 (1 : ZMod d) (0 - 1) = standardNonlinearY3 (-1 : ZMod d) (0 - -1) := by
  rw [standardNonlinearY3_eq, standardNonlinearY3_eq]; ring
/-- At $Y_2 = -1$, the quadratic relation for $Y_4$ gives the same value $-1$ at $m = 1, -1$. -/
theorem standardNonlinearY4_collision_at_Y2_neg_one :
    standardNonlinearY4 (1 : ZMod d) (-1 - 1) = standardNonlinearY4 (-1 : ZMod d) (-1 - -1) := by
  rw [standardNonlinearY4_eq, standardNonlinearY4_eq]; ring
/-- Family of the four passive wiretap observation pairs $(Y_1, Y_3)$, $(Y_1, Y_4)$, $(Y_2, Y_3)$,
$(Y_2, Y_4)$ of the standard non-linear code over $\mathbb{Z}_d$. -/
def standardNonlinearPassiveObs (idx : Fin 2 × Fin 2) (ω : ZMod d × ZMod d) : ZMod d × ZMod d :=
  (if idx.1 = 0 then standardNonlinearY1 ω.1 ω.2 else standardNonlinearY2 ω.1 ω.2,
   if idx.2 = 0 then standardNonlinearY3 ω.1 ω.2 else standardNonlinearY4 ω.1 ω.2)
/-- For every modulus $d \ge 2$, the standard non-linear code over $\mathbb{Z}_d$ admits no
deterministic message recovery on any of the four passive wiretap observation pairs. -/
theorem hasNoDeterministicRecovery_standardNonlinear [NeZero d] (hd : 2 ≤ d) :
    HasNoDeterministicRecovery Prod.fst (standardNonlinearPassiveObs (d := d))
      (PMF.uniformFintype (ZMod d × ZMod d)).toMeasure := by
  have _ : Fact (1 < d) := ⟨by omega⟩
  have h01 : (0 : ZMod d) ≠ 1 := zero_ne_one
  have hu := uniformFintype_toMeasure_singleton_ne_zero (Ω := ZMod d × ZMod d)
  refine hasNoDeterministicRecovery_of_collision fun idx ↦ ?_; fin_cases idx
  · exact ⟨(0, 0), (1, 0), hu _, hu _, h01, by
      unfold standardNonlinearPassiveObs standardNonlinearY1; simp [standardNonlinearY3_eq]⟩
  · exact ⟨(0, -1), (1, -1), hu _, hu _, h01, by
      unfold standardNonlinearPassiveObs standardNonlinearY1
      simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, Fin.mk_one, one_ne_zero,
        standardNonlinearY4_eq, Prod.mk.injEq, true_and]; ring⟩
  · exact ⟨(0, 1), (1, 0), hu _, hu _, h01, by
      unfold standardNonlinearPassiveObs standardNonlinearY2
      simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, Fin.zero_eta,
        standardNonlinearY3_eq, Prod.mk.injEq]; constructor <;> ring⟩
  · exact ⟨(0, 0), (1, -1), hu _, hu _, h01, by
      unfold standardNonlinearPassiveObs standardNonlinearY2
      simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, standardNonlinearY4_eq,
        Prod.mk.injEq]; constructor <;> ring⟩
/-- For every modulus $d \ge 2$, the standard non-linear code over $\mathbb{Z}_d$ is imperfectly
secret against all four passive wiretap observation pairs under uniform $(M, L)$. -/
theorem isImperfectlySecretRV_standardNonlinear [NeZero d] (hd : 2 ≤ d) :
    IsImperfectlySecretRV d Prod.fst (standardNonlinearPassiveObs (d := d))
      (PMF.uniformFintype (ZMod d × ZMod d)).toMeasure :=
  (isImperfectlySecretRV_iff_hasNoDeterministicRecovery map_fst_uniformFintype_toMeasure).2
    (hasNoDeterministicRecovery_standardNonlinear hd)
private lemma map_uniformFintype_real_singleton {Ω α : Type*} [Fintype Ω] [Nonempty Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [MeasurableSpace α]
    [MeasurableSingletonClass α] [DecidableEq α] (f : Ω → α) (a : α) :
    ((PMF.uniformFintype Ω).toMeasure.map f).real {a} =
      ((Finset.univ.filter (fun ω : Ω ↦ f ω = a)).card : ℝ) * (Fintype.card Ω : ℝ)⁻¹ := by
  classical
  rw [Measure.real, Measure.map_apply Measurable.of_discrete (measurableSet_singleton a),
    measure_eq_sum_singleton_fintype, show (∑ ω : Ω, (f ⁻¹' {a}).indicator
      (fun x ↦ (PMF.uniformFintype Ω).toMeasure {x}) ω) =
      ((Finset.univ.filter (fun ω : Ω ↦ f ω = a)).card : ℝ≥0∞) * (Fintype.card Ω : ℝ≥0∞)⁻¹ by
      have hind : ∀ ω : Ω, (f ⁻¹' {a}).indicator
          (fun x ↦ (PMF.uniformFintype Ω).toMeasure {x}) ω =
          if f ω = a then (Fintype.card Ω : ℝ≥0∞)⁻¹ else 0 := fun ω ↦ by
        rw [Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff,
          PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.uniformFintype_apply]
        split_ifs <;> rfl
      simp_rw [hind, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul],
    ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_natCast]
private lemma zmod2_sum_univ {α : Type*} [AddCommMonoid α] (f : ZMod 2 → α) :
    ∑ x : ZMod 2, f x = f 0 + f 1 := Fin.sum_univ_two f
private abbrev zmod2Term (a b : ℕ) : ℝ :=
  ((a : ℕ) : ℝ) * ((4 : ℕ) : ℝ)⁻¹ *
    Real.log ((((b : ℕ) : ℝ) * ((4 : ℕ) : ℝ)⁻¹) / (((a : ℕ) : ℝ) * ((4 : ℕ) : ℝ)⁻¹))
private lemma zmod2_four_point_entropy_sum :
    (zmod2Term 1 2 + zmod2Term 1 2 + (zmod2Term 0 0 + zmod2Term 0 0)) +
    (zmod2Term 1 1 + zmod2Term 0 1 + (zmod2Term 0 1 + zmod2Term 1 1)) =
      (1 / 2 : ℝ) * Real.log 2 := by
  dsimp [zmod2Term]; push_cast
  rw [show (2 * (4 : ℝ)⁻¹) / (1 * (4 : ℝ)⁻¹) = 2 by norm_num,
    show (1 * (4 : ℝ)⁻¹) / (1 * (4 : ℝ)⁻¹) = 1 by norm_num, Real.log_one]; ring
private lemma mutualInfoRVBase2_standardNonlinear_pair (V : ZMod 2 × ZMod 2 → ZMod 2 × ZMod 2)
    (hV : (∑ x : ZMod 2 × ZMod 2, ∑ x_1 : ZMod 2,
        ((Finset.univ.filter (fun ω : ZMod 2 × ZMod 2 ↦ ω.1 = x_1 ∧ V ω = x)).card : ℝ) *
          (4 : ℝ)⁻¹ * Real.log ((((Finset.univ.filter (fun ω : ZMod 2 × ZMod 2 ↦
            V ω = x)).card : ℝ) * (4 : ℝ)⁻¹) /
            (((Finset.univ.filter (fun ω : ZMod 2 × ZMod 2 ↦ ω.1 = x_1 ∧ V ω = x)).card : ℝ) *
              (4 : ℝ)⁻¹))) = (1 / 2 : ℝ) * Real.log 2) :
    mutualInfoRVBase2 Prod.fst V (PMF.uniformFintype (ZMod 2 × ZMod 2)).toMeasure = 1 / 2 := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hcond : condEntropyRVReal Prod.fst V
      (PMF.uniformFintype (ZMod 2 × ZMod 2)).toMeasure = (1 / 2 : ℝ) * Real.log 2 := by
    rw [condEntropyRVReal_def, condEntropyReal_def, Measure.snd_map_prodMk₀
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]
    simp_rw [Fintype.sum_prod_type, zmod2_sum_univ, map_uniformFintype_real_singleton]
    simpa [Fintype.sum_prod_type, zmod2_sum_univ] using hV
  rw [mutualInfoRVBase2_def, shannonEntropyRVReal_eq_log_of_map_uniformFintype
    map_fst_uniformFintype_toMeasure, Nat.cast_ofNat, hcond]; field_simp; ring
/-- For $d = 2$ under the uniform distribution on $(M, L) \in \mathbb{Z}_2 \times \mathbb{Z}_2$, the
base-2 mutual information $I(M; Y_1, Y_3)$ of the standard non-linear code equals $1/2$. -/
theorem mutualInfoRVBase2_standardNonlinear_Y1_Y3 :
    mutualInfoRVBase2 Prod.fst
      (fun ω : ZMod 2 × ZMod 2 ↦ (standardNonlinearY1 ω.1 ω.2, standardNonlinearY3 ω.1 ω.2))
      (PMF.uniformFintype (ZMod 2 × ZMod 2)).toMeasure = 1 / 2 :=
  mutualInfoRVBase2_standardNonlinear_pair _
    (by simp_rw [Fintype.sum_prod_type, zmod2_sum_univ]; exact zmod2_four_point_entropy_sum)
/-- For $d = 2$ under the uniform distribution on $(M, L) \in \mathbb{Z}_2 \times \mathbb{Z}_2$, the
base-2 mutual information $I(M; Y_1, Y_4)$ of the standard non-linear code equals $1/2$. -/
theorem mutualInfoRVBase2_standardNonlinear_Y1_Y4 :
    mutualInfoRVBase2 Prod.fst
      (fun ω : ZMod 2 × ZMod 2 ↦ (standardNonlinearY1 ω.1 ω.2, standardNonlinearY4 ω.1 ω.2))
      (PMF.uniformFintype (ZMod 2 × ZMod 2)).toMeasure = 1 / 2 :=
  mutualInfoRVBase2_standardNonlinear_pair _ (by
    simp_rw [Fintype.sum_prod_type, zmod2_sum_univ]
    exact (add_comm _ _).trans zmod2_four_point_entropy_sum)
/-- For $d = 2$ under the uniform distribution on $(M, L) \in \mathbb{Z}_2 \times \mathbb{Z}_2$, the
base-2 mutual information $I(M; Y_2, Y_3)$ of the standard non-linear code equals $1/2$. -/
theorem mutualInfoRVBase2_standardNonlinear_Y2_Y3 :
    mutualInfoRVBase2 Prod.fst
      (fun ω : ZMod 2 × ZMod 2 ↦ (standardNonlinearY2 ω.1 ω.2, standardNonlinearY3 ω.1 ω.2))
      (PMF.uniformFintype (ZMod 2 × ZMod 2)).toMeasure = 1 / 2 :=
  mutualInfoRVBase2_standardNonlinear_pair _ (by
    simp_rw [Fintype.sum_prod_type, zmod2_sum_univ]
    exact (add_comm _ _).trans zmod2_four_point_entropy_sum)
/-- For $d = 2$ under the uniform distribution on $(M, L) \in \mathbb{Z}_2 \times \mathbb{Z}_2$, the
base-2 mutual information $I(M; Y_2, Y_4)$ of the standard non-linear code equals $1/2$. -/
theorem mutualInfoRVBase2_standardNonlinear_Y2_Y4 :
    mutualInfoRVBase2 Prod.fst
      (fun ω : ZMod 2 × ZMod 2 ↦ (standardNonlinearY2 ω.1 ω.2, standardNonlinearY4 ω.1 ω.2))
      (PMF.uniformFintype (ZMod 2 × ZMod 2)).toMeasure = 1 / 2 :=
  mutualInfoRVBase2_standardNonlinear_pair _
    (by simp_rw [Fintype.sum_prod_type, zmod2_sum_univ]; exact zmod2_four_point_entropy_sum)
private lemma exists_pair_collision_of_no_det_recovery {Ω α β : Type*} [MeasurableSpace Ω]
    {M : Ω → β} [Nonempty β] {Z : Ω → α} {P : Measure Ω}
    (hno : ¬ ∃ ψ : α → β, ∀ ω : Ω, P {ω} ≠ 0 → ψ (Z ω) = M ω) :
    ∃ ω₁ ω₂ : Ω, P {ω₁} ≠ 0 ∧ P {ω₂} ≠ 0 ∧ Z ω₁ = Z ω₂ ∧ M ω₁ ≠ M ω₂ := by
  classical
  by_contra h; push Not at h
  refine hno ⟨fun a ↦ if ha : ∃ ω : Ω, P {ω} ≠ 0 ∧ Z ω = a then M ha.choose
    else Classical.arbitrary β, fun ω hω ↦ ?_⟩
  have ha : ∃ ω' : Ω, P {ω'} ≠ 0 ∧ Z ω' = Z ω := ⟨ω, hω, rfl⟩
  dsimp only; rw [dite_eq_left ha]; exact h ha.choose ω ha.choose_spec.1 hω ha.choose_spec.2
private lemma zmod2_ne_iff_eq_add_one (u v : ZMod 2) : u ≠ v ↔ v = u + 1 := by revert u v; decide
private lemma zmod2_add_self (u : ZMod 2) : u + u = 0 := by revert u; decide
private lemma zmod2_ne_cases {u v : ZMod 2} (h : u ≠ v) :
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) := by revert u v h; decide
private lemma zmod2_eq_or_eq_of_ne {u v : ZMod 2} (h : u ≠ v) (x : ZMod 2) :
    u = x ∨ v = x := by revert u v x h; decide
private lemma zmod2_bijective_add_const (c : ZMod 2) :
    Function.Bijective (fun x : ZMod 2 ↦ x + c) :=
  ⟨fun x y h ↦ by simpa using congrArg (· + c) h,
   fun y ↦ ⟨y + c, by dsimp; rw [add_assoc, zmod2_add_self, add_zero]⟩⟩
private lemma zmod2_fst_eq_and_ne {p q : ZMod 2 × ZMod 2} (h1 : p.1 = q.1) (hne : p ≠ q) :
    (p = (p.1, 0) ∧ q = (p.1, 1)) ∨ (p = (p.1, 1) ∧ q = (p.1, 0)) := by
  rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩; revert p1 p2 q1 q2; decide
private lemma zmod2_snd_eq_and_ne {p q : ZMod 2 × ZMod 2} (h2 : p.2 = q.2) (hne : p ≠ q) :
    (p = (0, p.2) ∧ q = (1, p.2)) ∨ (p = (1, p.2) ∧ q = (0, p.2)) := by
  rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩; revert p1 p2 q1 q2; decide
private lemma zmod2_table_eval2 (m00 m01 m10 m11 : ZMod 2)
    (h1 : m00 ≠ m01) (h2 : m10 ≠ m11) (h3 : m00 ≠ m10) (h4 : m01 ≠ m11) (b₁ b₂ : Bool) :
    (if b₂ then (1 : ZMod 2) else 0) =
      ((if !b₁ then (if b₂ then m00 else m01) else (if b₂ then m10 else m11)) + m01) +
        (if b₁ then 1 else 0) := by revert m00 m01 m10 m11 b₁ b₂ h1 h2 h3 h4; decide
private lemma zmod2_table_eval3 (x00 x11 z00 z10 : ZMod 2)
    (hx : x11 ≠ x00) (hz : z00 ≠ z10) (b₁ b₂ : Bool) :
    ((if !b₁ then x00 else (if b₂ then x00 else x11)) + x00) =
      (if b₁ then (1 : ZMod 2) else 0) * ((if b₂ then 1 else 0) - (if b₁ then 1 else 0)) ∧
    ((if !b₁ then (if b₂ then z00 else z10) else z10) + z10) =
      ((if b₁ then (1 : ZMod 2) else 0) + 1) * ((if b₂ then 1 else 0) - (if b₁ then 1 else 0)) := by
  revert x00 x11 z00 z10 b₁ b₂ hx hz; decide
private lemma zmod2_standardNonlinear_table_classification
    (φ : ZMod 2 × ZMod 2 → ZMod 2 × ZMod 2) (ψ : ZMod 2 × ZMod 2 → ZMod 2)
    (a₁ b₁ a₂ b₂ : ZMod 2)
    (h13 : (φ (a₁, 0)).1 = (φ (a₁, 1)).1 ∧ ψ (φ (a₁, 0)) ≠ ψ (φ (a₁, 1)))
    (h14 : (φ (b₁, 0)).2 = (φ (b₁, 1)).2 ∧ ψ (φ (b₁, 0)) ≠ ψ (φ (b₁, 1)))
    (h23 : (φ (0, a₂)).1 = (φ (1, a₂)).1 ∧ ψ (φ (0, a₂)) ≠ ψ (φ (1, a₂)))
    (h24 : (φ (0, b₂)).2 = (φ (1, b₂)).2 ∧ ψ (φ (0, b₂)) ≠ ψ (φ (1, b₂))) :
    ∀ y₁ y₂ : ZMod 2,
      (y₂ + b₂) = (ψ (φ (y₁, y₂)) + ψ (φ (a₁, b₂))) + (y₁ + a₁) ∧
      ((φ (y₁, y₂)).1 + (φ (a₁, 0)).1) = (y₁ + a₁) * ((y₂ + b₂) - (y₁ + a₁)) ∧
      ((φ (y₁, y₂)).2 + (φ (b₁, 0)).2) = ((y₁ + a₁) + 1) * ((y₂ + b₂) - (y₁ + a₁)) := by
  have hab1 : a₁ ≠ b₁ := fun h ↦ by subst h; exact h13.2 (congrArg ψ (Prod.ext h13.1 h14.1))
  have hab2 : a₂ ≠ b₂ := fun h ↦ by subst h; exact h23.2 (congrArg ψ (Prod.ext h23.1 h24.1))
  have hrow_a1 : ∀ y : ZMod 2, (φ (a₁, y)).1 = (φ (a₁, 0)).1 :=
    fun y ↦ by fin_cases y <;> [rfl; exact h13.1.symm]
  have hrow_b1 : ∀ y : ZMod 2, (φ (b₁, y)).2 = (φ (b₁, 0)).2 :=
    fun y ↦ by fin_cases y <;> [rfl; exact h14.1.symm]
  have hcol_a2 : (φ (b₁, a₂)).1 = (φ (a₁, 0)).1 :=
    (by rcases zmod2_ne_cases hab1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      [exact h23.1.symm; exact h23.1] : (φ (b₁, a₂)).1 = (φ (a₁, a₂)).1).trans (hrow_a1 a₂)
  have hcol_b2 : (φ (a₁, b₂)).2 = (φ (b₁, 0)).2 :=
    (by rcases zmod2_ne_cases hab1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      [exact h24.1; exact h24.1.symm] : (φ (a₁, b₂)).2 = (φ (b₁, b₂)).2).trans (hrow_b1 b₂)
  have hm_a1 : ψ (φ (a₁, b₂)) ≠ ψ (φ (a₁, a₂)) := by
    rcases zmod2_ne_cases hab2.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact h13.2; exact h13.2.symm]
  have hm_b1 : ψ (φ (b₁, b₂)) ≠ ψ (φ (b₁, a₂)) := by
    rcases zmod2_ne_cases hab2.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact h14.2; exact h14.2.symm]
  have hm_b2 : ψ (φ (a₁, b₂)) ≠ ψ (φ (b₁, b₂)) := by
    rcases zmod2_ne_cases hab1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact h24.2; exact h24.2.symm]
  have hm_a2 : ψ (φ (a₁, a₂)) ≠ ψ (φ (b₁, a₂)) := by
    rcases zmod2_ne_cases hab1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact h23.2; exact h23.2.symm]
  have hphi1_bb : (φ (b₁, b₂)).1 ≠ (φ (a₁, 0)).1 := fun h ↦
    hm_b2 (congrArg ψ (Prod.ext ((hrow_a1 b₂).trans h.symm) (hcol_b2.trans (hrow_b1 b₂).symm)))
  have hphi2_aa : (φ (a₁, a₂)).2 ≠ (φ (b₁, 0)).2 := fun h ↦
    hm_a1 (congrArg ψ (Prod.ext ((hrow_a1 b₂).trans (hrow_a1 a₂).symm) (hcol_b2.trans h.symm)))
  have hadd1 : ∀ u v : ZMod 2, u ≠ v → u + v = 1 := by decide
  let evalM := zmod2_table_eval2 (ψ (φ (a₁, a₂))) (ψ (φ (a₁, b₂))) (ψ (φ (b₁, a₂)))
    (ψ (φ (b₁, b₂))) hm_a1.symm hm_b1.symm hm_a2 hm_b2
  let evalP := zmod2_table_eval3 (φ (a₁, 0)).1 (φ (b₁, b₂)).1 (φ (a₁, a₂)).2 (φ (b₁, 0)).2
    hphi1_bb hphi2_aa
  intro y₁ y₂; rcases zmod2_eq_or_eq_of_ne hab1 y₁ with rfl | rfl <;>
    rcases zmod2_eq_or_eq_of_ne hab2.symm y₂ with rfl | rfl
  · have hm := evalM false false; have hp := evalP false false
    simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, add_zero, zmod2_add_self,
      hrow_a1, hcol_b2] at hm hp ⊢; exact ⟨hm, hp⟩
  · have hm := evalM false true; have hp := evalP false true
    simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, add_zero, zmod2_add_self,
      hrow_a1] at hm hp ⊢; rw [hadd1 a₂ b₂ hab2]; exact ⟨hm, hp⟩
  · have hm := evalM true false; have hp := evalP true false
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, zmod2_add_self, hrow_b1] at hm hp ⊢
    rw [hadd1 b₁ a₁ hab1.symm]; exact ⟨hm, hp⟩
  · have hm := evalM true true; have hp := evalP true true
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hcol_a2, hrow_b1] at hm hp ⊢
    rw [hadd1 a₂ b₂ hab2, hadd1 b₁ a₁ hab1.symm]; exact ⟨hm, hp⟩
private lemma zmod2_col_of_no_rec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M Y₁ Y₂ : Ω → ZMod 2} {φ : ZMod 2 × ZMod 2 → ZMod 2 × ZMod 2} {ψ : ZMod 2 × ZMod 2 → ZMod 2}
    (hC1 : ∀ ω : Ω, P {ω} ≠ 0 → ψ (φ (Y₁ ω, Y₂ ω)) = M ω) (b : Bool) (g : ZMod 2 × ZMod 2 → ZMod 2)
    (hno : ¬ ∃ ψAlt : ZMod 2 × ZMod 2 → ZMod 2, ∀ ω : Ω, P {ω} ≠ 0 →
      ψAlt (if b then Y₁ ω else Y₂ ω, g (φ (Y₁ ω, Y₂ ω))) = M ω) :
    ∃ a : ZMod 2, g (φ (if b then a else 0, if b then 0 else a)) =
        g (φ (if b then a else 1, if b then 1 else a)) ∧
      ψ (φ (if b then a else 0, if b then 0 else a)) ≠
        ψ (φ (if b then a else 1, if b then 1 else a)) := by
  obtain ⟨ω, ω', hω, hω', hZ, hM⟩ := exists_pair_collision_of_no_det_recovery hno
  rw [← hC1 ω hω, ← hC1 ω' hω'] at hM
  have hne : (Y₁ ω, Y₂ ω) ≠ (Y₁ ω', Y₂ ω') := fun h ↦ hM (congrArg (ψ ∘ φ) h)
  cases b <;> simp only [↓reduceIte, Bool.false_eq_true] at hZ ⊢
  · refine ⟨Y₂ ω, ?_⟩
    rcases zmod2_snd_eq_and_ne (Prod.mk.inj hZ).1 hne with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · rw [← hp, ← hq]; exact ⟨(Prod.mk.inj hZ).2, hM⟩
    · rw [← hq, ← hp]; exact ⟨(Prod.mk.inj hZ).2.symm, hM.symm⟩
  · refine ⟨Y₁ ω, ?_⟩
    rcases zmod2_fst_eq_and_ne (Prod.mk.inj hZ).1 hne with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · rw [← hp, ← hq]; exact ⟨(Prod.mk.inj hZ).2, hM⟩
    · rw [← hq, ← hp]; exact ⟨(Prod.mk.inj hZ).2.symm, hM.symm⟩
/-- **Uniqueness of the standard non-linear code at $d = 2$**: if a binary one-hop code
$(M, Y_1, Y_2, \varphi, \psi)$ without intermediate randomness satisfies decoding correctness (C1)
and admits no deterministic recovery function $\tilde{\psi} : \mathbb{Z}_2^2 \to \mathbb{Z}_2$ on
any of the four passive wiretap observation pairs $(Y_1, Y_3)$, $(Y_1, Y_4)$, $(Y_2, Y_3)$,
$(Y_2, Y_4)$ (C2), then there exist single-input bijections
$f_1, f_2, f_3, f_4, f_5 : \mathbb{Z}_2 \to \mathbb{Z}_2$ and a scramble random variable
$L(\omega) = f_1(Y_1(\omega))$ such that $\bar{Y}_i = f_i(Y_i)$ and $\bar{M} = f_5(M)$ satisfy the
standard non-linear code equations on the positive-probability support of $P$ (and in fact on all of
$\mathbb{Z}_2 \times \mathbb{Z}_2$). -/
theorem exists_equiv_standardNonlinear_of_C1_C2 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M Y₁ Y₂ : Ω → ZMod 2}
    {φ : ZMod 2 × ZMod 2 → ZMod 2 × ZMod 2} {ψ : ZMod 2 × ZMod 2 → ZMod 2}
    (hC1 : ∀ ω : Ω, P {ω} ≠ 0 → ψ ((φ (Y₁ ω, Y₂ ω)).1, (φ (Y₁ ω, Y₂ ω)).2) = M ω)
    (hC2_13 : ¬ ∃ ψAlt : ZMod 2 × ZMod 2 → ZMod 2,
      ∀ ω : Ω, P {ω} ≠ 0 → ψAlt (Y₁ ω, (φ (Y₁ ω, Y₂ ω)).1) = M ω)
    (hC2_14 : ¬ ∃ ψAlt : ZMod 2 × ZMod 2 → ZMod 2,
      ∀ ω : Ω, P {ω} ≠ 0 → ψAlt (Y₁ ω, (φ (Y₁ ω, Y₂ ω)).2) = M ω)
    (hC2_23 : ¬ ∃ ψAlt : ZMod 2 × ZMod 2 → ZMod 2,
      ∀ ω : Ω, P {ω} ≠ 0 → ψAlt (Y₂ ω, (φ (Y₁ ω, Y₂ ω)).1) = M ω)
    (hC2_24 : ¬ ∃ ψAlt : ZMod 2 × ZMod 2 → ZMod 2,
      ∀ ω : Ω, P {ω} ≠ 0 → ψAlt (Y₂ ω, (φ (Y₁ ω, Y₂ ω)).2) = M ω) :
    ∃ (f₁ f₂ f₃ f₄ f₅ : ZMod 2 → ZMod 2) (L : Ω → ZMod 2),
      Function.Bijective f₁ ∧ Function.Bijective f₂ ∧ Function.Bijective f₃ ∧
      Function.Bijective f₄ ∧ Function.Bijective f₅ ∧
      (∀ y₁ y₂ : ZMod 2,
        f₂ y₂ = f₅ (ψ (φ (y₁, y₂))) + f₁ y₁ ∧
        f₃ (φ (y₁, y₂)).1 = f₁ y₁ * (f₂ y₂ - f₁ y₁) ∧
        f₄ (φ (y₁, y₂)).2 = (f₁ y₁ + 1) * (f₂ y₂ - f₁ y₁)) ∧
      (∀ ω : Ω, P {ω} ≠ 0 →
        f₁ (Y₁ ω) = L ω ∧ f₂ (Y₂ ω) = f₅ (M ω) + L ω ∧
        f₃ (φ (Y₁ ω, Y₂ ω)).1 = f₁ (Y₁ ω) * (f₂ (Y₂ ω) - f₁ (Y₁ ω)) ∧
        f₄ (φ (Y₁ ω, Y₂ ω)).2 = (f₁ (Y₁ ω) + 1) * (f₂ (Y₂ ω) - f₁ (Y₁ ω))) := by
  have hC1' : ∀ ω : Ω, P {ω} ≠ 0 → ψ (φ (Y₁ ω, Y₂ ω)) = M ω := fun ω hω ↦ by
    simpa only [Prod.mk.eta] using hC1 ω hω
  obtain ⟨a₁, h13⟩ := zmod2_col_of_no_rec hC1' true Prod.fst hC2_13
  obtain ⟨b₁, h14⟩ := zmod2_col_of_no_rec hC1' true Prod.snd hC2_14
  obtain ⟨a₂, h23⟩ := zmod2_col_of_no_rec hC1' false Prod.fst hC2_23
  obtain ⟨b₂, h24⟩ := zmod2_col_of_no_rec hC1' false Prod.snd hC2_24
  have htab := zmod2_standardNonlinear_table_classification φ ψ a₁ b₁ a₂ b₂ h13 h14 h23 h24
  refine ⟨fun x ↦ x + a₁, fun x ↦ x + b₂, fun x ↦ x + (φ (a₁, 0)).1,
    fun x ↦ x + (φ (b₁, 0)).2, fun x ↦ x + ψ (φ (a₁, b₂)), fun ω ↦ Y₁ ω + a₁,
    zmod2_bijective_add_const _, zmod2_bijective_add_const _, zmod2_bijective_add_const _,
    zmod2_bijective_add_const _, zmod2_bijective_add_const _, htab, fun ω hω ↦ ?_⟩
  obtain ⟨hA, hB, hC⟩ := htab (Y₁ ω) (Y₂ ω); rw [hC1' ω hω] at hA; exact ⟨rfl, hA, hB, hC⟩
/-- Non-vacuity witness for `exists_equiv_standardNonlinear_of_C1_C2`: at $d = 2$ under the uniform
distribution on $(M, L) \in \mathbb{Z}_2 \times \mathbb{Z}_2$, the standard non-linear code
satisfies correctness (C1) and passive imperfect secrecy (C2) on all four passive edge pairs. -/
theorem exists_nonvacuous_C1_C2_zmod2 :
    let P := (PMF.uniformFintype (ZMod 2 × ZMod 2)).toMeasure
    let M : ZMod 2 × ZMod 2 → ZMod 2 := Prod.fst
    let Y₁ : ZMod 2 × ZMod 2 → ZMod 2 := fun ω ↦ standardNonlinearY1 ω.1 ω.2
    let Y₂ : ZMod 2 × ZMod 2 → ZMod 2 := fun ω ↦ standardNonlinearY2 ω.1 ω.2
    let φ : ZMod 2 × ZMod 2 → ZMod 2 × ZMod 2 :=
      fun ⟨y₁, y₂⟩ ↦ (standardNonlinearRelay3 y₁ y₂, standardNonlinearRelay4 y₁ y₂)
    let ψ : ZMod 2 × ZMod 2 → ZMod 2 := fun ⟨y₃, y₄⟩ ↦ standardNonlinearDecode y₃ y₄
    (∀ ω : ZMod 2 × ZMod 2, P {ω} ≠ 0 → ψ ((φ (Y₁ ω, Y₂ ω)).1, (φ (Y₁ ω, Y₂ ω)).2) = M ω) ∧
    (¬ ∃ ψAlt : ZMod 2 × ZMod 2 → ZMod 2,
      ∀ ω : ZMod 2 × ZMod 2, P {ω} ≠ 0 → ψAlt (Y₁ ω, (φ (Y₁ ω, Y₂ ω)).1) = M ω) ∧
    (¬ ∃ ψAlt : ZMod 2 × ZMod 2 → ZMod 2,
      ∀ ω : ZMod 2 × ZMod 2, P {ω} ≠ 0 → ψAlt (Y₁ ω, (φ (Y₁ ω, Y₂ ω)).2) = M ω) ∧
    (¬ ∃ ψAlt : ZMod 2 × ZMod 2 → ZMod 2,
      ∀ ω : ZMod 2 × ZMod 2, P {ω} ≠ 0 → ψAlt (Y₂ ω, (φ (Y₁ ω, Y₂ ω)).1) = M ω) ∧
    (¬ ∃ ψAlt : ZMod 2 × ZMod 2 → ZMod 2,
      ∀ ω : ZMod 2 × ZMod 2, P {ω} ≠ 0 → ψAlt (Y₂ ω, (φ (Y₁ ω, Y₂ ω)).2) = M ω) := by
  have hs : ∀ i : Fin 2 × Fin 2, ¬ ∃ ψAlt : ZMod 2 × ZMod 2 → ZMod 2,
      ∀ ω : ZMod 2 × ZMod 2, (PMF.uniformFintype (ZMod 2 × ZMod 2)).toMeasure {ω} ≠ 0 →
        ψAlt (if i.1 = 0 then standardNonlinearY1 ω.1 ω.2 else standardNonlinearY2 ω.1 ω.2,
          if i.2 = 0 then standardNonlinearRelay3 (standardNonlinearY1 ω.1 ω.2)
            (standardNonlinearY2 ω.1 ω.2) else standardNonlinearRelay4
            (standardNonlinearY1 ω.1 ω.2) (standardNonlinearY2 ω.1 ω.2)) = ω.1 :=
    fun i ↦ (hasNoDeterministicRecovery_iff _ _ _).1
      (hasNoDeterministicRecovery_standardNonlinear (d := 2) (le_refl 2)) i
  exact ⟨fun ω _ ↦ standardNonlinearDecode_correct ω.1 ω.2,
    hs (0, 0), hs (0, 1), hs (1, 0), hs (1, 1)⟩
end StandardNonlinearCode
/-! ### Section 5: Active and Adaptive Attacks on the Standard Non-Linear Code -/
section ActiveAndAdaptiveAttacks
variable {d : ℕ}
/-- **Active Attack (i)** on $(e(1), e(3))$ in the standard non-linear code over $\mathbb{Z}_d$:
replacing $Y_1$ by $1$ yields $Y_3' + 1 - Y_1 = M$. -/
@[simp, grind =]
theorem standardNonlinear_activeAttack1_recover (m l : ZMod d) :
    standardNonlinearRelay3 1 (standardNonlinearY2 m l) + 1 - standardNonlinearY1 m l = m := by
  unfold standardNonlinearRelay3 standardNonlinearY2 standardNonlinearY1; ring
/-- **Active Attack (ii)** on $(e(1), e(4))$ in the standard non-linear code over $\mathbb{Z}_d$:
replacing $Y_1$ by $0$ yields $Y_4' - Y_1 = M$. -/
@[simp, grind =]
theorem standardNonlinear_activeAttack2_recover (m l : ZMod d) :
    standardNonlinearRelay4 0 (standardNonlinearY2 m l) - standardNonlinearY1 m l = m := by
  unfold standardNonlinearRelay4 standardNonlinearY2 standardNonlinearY1; ring
/-- **Adaptive Attack (i)** on $e(1)$ followed by $e(3)$ (when $Y_1 = 1$) or $e(4)$ (when $Y_1 = 0$)
in the standard non-linear code. -/
def standardNonlinearAdaptiveAttack1 (m l : ZMod d) : ZMod d :=
  if standardNonlinearY1 m l = 1 then standardNonlinearY3 m l + 1 - standardNonlinearY1 m l
  else standardNonlinearY4 m l
/-- Adaptive Attack (i) recovers every message $m \in \mathbb{Z}_2$ without error for all
$l \in \mathbb{Z}_2$. -/
@[simp, grind =]
theorem standardNonlinear_adaptiveAttack1_recover (m l : ZMod 2) :
    standardNonlinearAdaptiveAttack1 m l = m := by revert m l; decide
/-- Branch formulas of Adaptive Attack (i) on the standard non-linear code over $\mathbb{Z}_d$:
when $Y_1 = 1$, $Y_3 = Y_2 - 1 = M$ and $Y_3 + 1 = Y_2$; when $Y_1 = 0$, $Y_4 = Y_2 = M$. -/
theorem standardNonlinear_adaptiveAttack1_branches (m : ZMod d) :
    standardNonlinearY3 m 1 = m ∧ standardNonlinearY3 m 1 + 1 = standardNonlinearY2 m 1 ∧
      standardNonlinearY4 m 0 = standardNonlinearY2 m 0 ∧ standardNonlinearY2 m 0 = m := by
  unfold standardNonlinearY2; rw [standardNonlinearY3_eq, standardNonlinearY4_eq]
  exact ⟨by ring, by ring, by ring, by ring⟩
/-- **Adaptive Attack (ii)** on $e(2)$ followed by $e(4)$ (when $Y_2 = 1$) or $e(3)$ (when
$Y_2 = 0$) for $d = 2$: Eve recovers $M$ as $Y_4$ when $Y_2 = 1$ and as $Y_3$ when $Y_2 = 0$. -/
def standardNonlinearAdaptiveAttack2Mod2 (m l : ZMod 2) : ZMod 2 :=
  if standardNonlinearY2 m l = 1 then standardNonlinearY4 m l else standardNonlinearY3 m l
/-- Adaptive Attack (ii) recovers every message $m \in \mathbb{Z}_2$ without error for all
$l \in \mathbb{Z}_2$. -/
@[simp, grind =]
theorem standardNonlinear_adaptiveAttack2_recover (m l : ZMod 2) :
    standardNonlinearAdaptiveAttack2Mod2 m l = m := by revert m l; decide
/-- Branch identities of Adaptive Attack (ii) at $d = 2$: when $Y_2 = 1$, $Y_4 = Y_1 + 1 = M$, and
when $Y_2 = 0$, $Y_3 = Y_1 = M$. -/
theorem standardNonlinear_adaptiveAttack2_branches (m l : ZMod 2) :
    (standardNonlinearY2 m l = 1 →
      standardNonlinearY4 m l = standardNonlinearY1 m l + 1 ∧ standardNonlinearY1 m l + 1 = m) ∧
    (standardNonlinearY2 m l = 0 →
      standardNonlinearY3 m l = standardNonlinearY1 m l ∧ standardNonlinearY1 m l = m) := by
  revert m l; decide
/-- **Binary impossibility under active attacks**: for $d = 2$, any one-hop code
$(M, Y_1, Y_2, \varphi, \psi)$ without intermediate randomness satisfying correctness (C1) and
passive imperfect secrecy (C2) is broken by an active attack on $(e(1), e(3))$ replacing $Y_1$ by a
constant $c_1 \in \mathbb{Z}_2$. -/
theorem exists_activeAttack_recovery_of_C1_C2 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M Y₁ Y₂ : Ω → ZMod 2}
    {φ : ZMod 2 × ZMod 2 → ZMod 2 × ZMod 2} {ψ : ZMod 2 × ZMod 2 → ZMod 2}
    (hC1 : ∀ ω : Ω, P {ω} ≠ 0 → ψ ((φ (Y₁ ω, Y₂ ω)).1, (φ (Y₁ ω, Y₂ ω)).2) = M ω)
    (hC2_13 : ¬ ∃ ψAlt : ZMod 2 × ZMod 2 → ZMod 2,
      ∀ ω : Ω, P {ω} ≠ 0 → ψAlt (Y₁ ω, (φ (Y₁ ω, Y₂ ω)).1) = M ω)
    (hC2_14 : ¬ ∃ ψAlt : ZMod 2 × ZMod 2 → ZMod 2,
      ∀ ω : Ω, P {ω} ≠ 0 → ψAlt (Y₁ ω, (φ (Y₁ ω, Y₂ ω)).2) = M ω)
    (hC2_23 : ¬ ∃ ψAlt : ZMod 2 × ZMod 2 → ZMod 2,
      ∀ ω : Ω, P {ω} ≠ 0 → ψAlt (Y₂ ω, (φ (Y₁ ω, Y₂ ω)).1) = M ω)
    (hC2_24 : ¬ ∃ ψAlt : ZMod 2 × ZMod 2 → ZMod 2,
      ∀ ω : Ω, P {ω} ≠ 0 → ψAlt (Y₂ ω, (φ (Y₁ ω, Y₂ ω)).2) = M ω) :
    ∃ (c₁ : ZMod 2) (ψ_act : ZMod 2 × ZMod 2 → ZMod 2),
      ∀ ω : Ω, P {ω} ≠ 0 → ψ_act (Y₁ ω, (φ (c₁, Y₂ ω)).1) = M ω := by
  obtain ⟨f₁, f₂, f₃, _, f₅, _, hf₁, _, _, _, hf₅, htab, hω_eq⟩ :=
    exists_equiv_standardNonlinear_of_C1_C2 hC1 hC2_13 hC2_14 hC2_23 hC2_24
  let e₁ := Equiv.ofBijective f₁ hf₁; let e₅ := Equiv.ofBijective f₅ hf₅
  let c₁ : ZMod 2 := e₁.symm 1; have hc₁ : f₁ c₁ = 1 := e₁.apply_symm_apply 1
  refine ⟨c₁, fun ⟨y₁, y₃'⟩ ↦ e₅.symm (f₃ y₃' + 1 - f₁ y₁), fun ω hω ↦ ?_⟩
  have h3' : f₃ (φ (c₁, Y₂ ω)).1 = f₂ (Y₂ ω) - 1 := by
    have h := (htab c₁ (Y₂ ω)).2.1; rw [hc₁, one_mul] at h; exact h
  have hM : f₃ (φ (c₁, Y₂ ω)).1 + 1 - f₁ (Y₁ ω) = f₅ (M ω) := by
    rw [h3', (hω_eq ω hω).1, (hω_eq ω hω).2.1]; ring
  exact (congrArg e₅.symm hM).trans (e₅.symm_apply_apply (M ω))
/-- **Binary impossibility under adaptive passive attacks**: for $d = 2$, any one-hop code
$(M, Y_1, Y_2, \varphi, \psi)$ without intermediate randomness satisfying correctness (C1) and
passive imperfect secrecy (C2) is broken by an adaptive passive attack observing $Y_1(\omega)$ on
$e(1)$ and adaptively selecting $e(3)$ or $e(4)$. -/
theorem exists_adaptiveAttack_recovery_of_C1_C2 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M Y₁ Y₂ : Ω → ZMod 2}
    {φ : ZMod 2 × ZMod 2 → ZMod 2 × ZMod 2} {ψ : ZMod 2 × ZMod 2 → ZMod 2}
    (hC1 : ∀ ω : Ω, P {ω} ≠ 0 → ψ ((φ (Y₁ ω, Y₂ ω)).1, (φ (Y₁ ω, Y₂ ω)).2) = M ω)
    (hC2_13 : ¬ ∃ ψAlt : ZMod 2 × ZMod 2 → ZMod 2,
      ∀ ω : Ω, P {ω} ≠ 0 → ψAlt (Y₁ ω, (φ (Y₁ ω, Y₂ ω)).1) = M ω)
    (hC2_14 : ¬ ∃ ψAlt : ZMod 2 × ZMod 2 → ZMod 2,
      ∀ ω : Ω, P {ω} ≠ 0 → ψAlt (Y₁ ω, (φ (Y₁ ω, Y₂ ω)).2) = M ω)
    (hC2_23 : ¬ ∃ ψAlt : ZMod 2 × ZMod 2 → ZMod 2,
      ∀ ω : Ω, P {ω} ≠ 0 → ψAlt (Y₂ ω, (φ (Y₁ ω, Y₂ ω)).1) = M ω)
    (hC2_24 : ¬ ∃ ψAlt : ZMod 2 × ZMod 2 → ZMod 2,
      ∀ ω : Ω, P {ω} ≠ 0 → ψAlt (Y₂ ω, (φ (Y₁ ω, Y₂ ω)).2) = M ω) :
    ∃ (sel : ZMod 2 → Bool) (ψ_adp : ZMod 2 × ZMod 2 → ZMod 2),
      ∀ ω : Ω, P {ω} ≠ 0 →
        ψ_adp (Y₁ ω,
          if sel (Y₁ ω) = false then (φ (Y₁ ω, Y₂ ω)).1 else (φ (Y₁ ω, Y₂ ω)).2) = M ω := by
  obtain ⟨f₁, _, f₃, f₄, f₅, _, _, _, _, _, hf₅, _, hω_eq⟩ :=
    exists_equiv_standardNonlinear_of_C1_C2 hC1 hC2_13 hC2_14 hC2_23 hC2_24
  let e₅ := Equiv.ofBijective f₅ hf₅; let sel : ZMod 2 → Bool := fun y₁ ↦ decide (f₁ y₁ = 0)
  refine ⟨sel, fun ⟨y₁, z₂⟩ ↦ e₅.symm (if f₁ y₁ = 0 then f₄ z₂ else f₃ z₂), fun ω hω ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hω_eq ω hω; by_cases h0 : f₁ (Y₁ ω) = 0
  · simp only [sel, h0, decide_true, Bool.true_eq_false, ↓reduceIte]
    rw [h4, h2, ← h1, h0, show ((0 : ZMod 2) + 1) * (f₅ (M ω) + 0 - 0) = f₅ (M ω) by ring]
    exact e₅.symm_apply_apply (M ω)
  · have h1_val : f₁ (Y₁ ω) = 1 := (zmod2_ne_iff_eq_add_one 0 (f₁ (Y₁ ω))).1 (Ne.symm h0)
    simp only [sel, h0, decide_false, ↓reduceIte]
    rw [h3, h2, ← h1, h1_val, show (1 : ZMod 2) * (f₅ (M ω) + 1 - 1) = f₅ (M ω) by ring]
    exact e₅.symm_apply_apply (M ω)
/-- **Unconditional binary impossibility under active attacks**: for $d = 2$, any one-hop code
without intermediate randomness satisfying correctness (C1) alone admits an active (possibly
passive) attack on one of the four edge pairs recovering $M$ on the support of $P$. -/
theorem exists_activeAttack_recovery_of_C1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M Y₁ Y₂ : Ω → ZMod 2} {φ : ZMod 2 × ZMod 2 → ZMod 2 × ZMod 2} {ψ : ZMod 2 × ZMod 2 → ZMod 2}
    (hC1 : ∀ ω : Ω, P {ω} ≠ 0 → ψ ((φ (Y₁ ω, Y₂ ω)).1, (φ (Y₁ ω, Y₂ ω)).2) = M ω) :
    ∃ (e₁ e₂ : Bool) (modify : ZMod 2 → ZMod 2) (ψ_act : ZMod 2 × ZMod 2 → ZMod 2),
      ∀ ω : Ω, P {ω} ≠ 0 →
        let z₁ := if e₁ = false then Y₁ ω else Y₂ ω
        let phiIn := if e₁ = false then (modify (Y₁ ω), Y₂ ω) else (Y₁ ω, modify (Y₂ ω))
        ψ_act (z₁, if e₂ = false then (φ phiIn).1 else (φ phiIn).2) = M ω := by
  by_cases h13 : ∃ f : _ → _, ∀ ω, P {ω} ≠ 0 → f (Y₁ ω, (φ (Y₁ ω, Y₂ ω)).1) = M ω
  · exact let ⟨f, hf⟩ := h13; ⟨false, false, id, f, fun ω hω ↦ by simpa using hf ω hω⟩
  by_cases h14 : ∃ f : _ → _, ∀ ω, P {ω} ≠ 0 → f (Y₁ ω, (φ (Y₁ ω, Y₂ ω)).2) = M ω
  · exact let ⟨f, hf⟩ := h14; ⟨false, true, id, f, fun ω hω ↦ by simpa using hf ω hω⟩
  by_cases h23 : ∃ f : _ → _, ∀ ω, P {ω} ≠ 0 → f (Y₂ ω, (φ (Y₁ ω, Y₂ ω)).1) = M ω
  · exact let ⟨f, hf⟩ := h23; ⟨true, false, id, f, fun ω hω ↦ by simpa using hf ω hω⟩
  by_cases h24 : ∃ f : _ → _, ∀ ω, P {ω} ≠ 0 → f (Y₂ ω, (φ (Y₁ ω, Y₂ ω)).2) = M ω
  · exact let ⟨f, hf⟩ := h24; ⟨true, true, id, f, fun ω hω ↦ by simpa using hf ω hω⟩
  obtain ⟨c₁, ψ_act, hact⟩ := exists_activeAttack_recovery_of_C1_C2 hC1 h13 h14 h23 h24
  exact ⟨false, false, fun _ ↦ c₁, ψ_act, fun ω hω ↦ by simpa using hact ω hω⟩
/-- **Unconditional binary impossibility under adaptive passive attacks**: for $d = 2$, any one-hop
code without intermediate randomness satisfying correctness (C1) alone admits an adaptive passive
attack selecting $e(1)$ or $e(2)$ then $e(3)$ or $e(4)$ that recovers $M$ on the support of $P$. -/
theorem exists_adaptiveAttack_recovery_of_C1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M Y₁ Y₂ : Ω → ZMod 2} {φ : ZMod 2 × ZMod 2 → ZMod 2 × ZMod 2} {ψ : ZMod 2 × ZMod 2 → ZMod 2}
    (hC1 : ∀ ω : Ω, P {ω} ≠ 0 → ψ ((φ (Y₁ ω, Y₂ ω)).1, (φ (Y₁ ω, Y₂ ω)).2) = M ω) :
    ∃ (e₁ : Bool) (sel : ZMod 2 → Bool) (ψ_adp : ZMod 2 × ZMod 2 → ZMod 2),
      ∀ ω : Ω, P {ω} ≠ 0 →
        let z₁ := if e₁ = false then Y₁ ω else Y₂ ω
        ψ_adp (z₁, if sel z₁ = false then (φ (Y₁ ω, Y₂ ω)).1 else (φ (Y₁ ω, Y₂ ω)).2) = M ω := by
  by_cases h13 : ∃ f : _ → _, ∀ ω, P {ω} ≠ 0 → f (Y₁ ω, (φ (Y₁ ω, Y₂ ω)).1) = M ω
  · exact let ⟨f, hf⟩ := h13; ⟨false, fun _ ↦ false, f, fun ω hω ↦ by simpa using hf ω hω⟩
  by_cases h14 : ∃ f : _ → _, ∀ ω, P {ω} ≠ 0 → f (Y₁ ω, (φ (Y₁ ω, Y₂ ω)).2) = M ω
  · exact let ⟨f, hf⟩ := h14; ⟨false, fun _ ↦ true, f, fun ω hω ↦ by simpa using hf ω hω⟩
  by_cases h23 : ∃ f : _ → _, ∀ ω, P {ω} ≠ 0 → f (Y₂ ω, (φ (Y₁ ω, Y₂ ω)).1) = M ω
  · exact let ⟨f, hf⟩ := h23; ⟨true, fun _ ↦ false, f, fun ω hω ↦ by simpa using hf ω hω⟩
  by_cases h24 : ∃ f : _ → _, ∀ ω, P {ω} ≠ 0 → f (Y₂ ω, (φ (Y₁ ω, Y₂ ω)).2) = M ω
  · exact let ⟨f, hf⟩ := h24; ⟨true, fun _ ↦ true, f, fun ω hω ↦ by simpa using hf ω hω⟩
  obtain ⟨sel, ψ_adp, hadp⟩ := exists_adaptiveAttack_recovery_of_C1_C2 hC1 h13 h14 h23 h24
  exact ⟨false, sel, ψ_adp, fun ω hω ↦ by simpa using hadp ω hω⟩
end ActiveAndAdaptiveAttacks
/-! ### Section 6: Vector-Linear Code Over One-Hop Relay Network -/
section VectorLinearCode
variable {d : ℕ}
/-- Sample space $(M, L_1, L_2, L_3) \in \mathbb{Z}_d^4$ for the two-transmission vector-linear
one-hop network code. -/
abbrev VectorLinearSpace (d : ℕ) : Type := ZMod d × ZMod d × ZMod d × ZMod d
/-- Uniform probability measure on $\mathbb{Z}_d^4$ for $(M, L_1, L_2, L_3)$. -/
def vectorLinearMeasure (d : ℕ) [NeZero d] : Measure (VectorLinearSpace d) :=
  (PMF.uniformFintype (VectorLinearSpace d)).toMeasure
instance instIsProbabilityMeasureVectorLinear [NeZero d] :
    IsProbabilityMeasure (vectorLinearMeasure d) := by
  unfold vectorLinearMeasure; infer_instance
/-- Message random variable $M(\omega) = \omega_1$ on `VectorLinearSpace d`. -/
def vectorLinearM (ω : VectorLinearSpace d) : ZMod d := ω.1
/-- First transmission on edge $e(1)$: $Y_1(\omega) = L_1 = \omega_{2,1}$. -/
def vectorLinearY1 (ω : VectorLinearSpace d) : ZMod d := ω.2.1
/-- First transmission on edge $e(2)$: $Y_2(\omega) = M + L_1 = \omega_1 + \omega_{2,1}$. -/
def vectorLinearY2 (ω : VectorLinearSpace d) : ZMod d := ω.1 + ω.2.1
/-- Second transmission on edge $e(1)$: $Y_1'(\omega) = L_2 = \omega_{2,2,1}$. -/
def vectorLinearY1' (ω : VectorLinearSpace d) : ZMod d := ω.2.2.1
/-- Second transmission on edge $e(2)$: $Y_2'(\omega) = L_3 + L_2 = \omega_{2,2,2} +
\omega_{2,2,1}$. -/
def vectorLinearY2' (ω : VectorLinearSpace d) : ZMod d := ω.2.2.2 + ω.2.2.1
/-- Intermediate-node transmission on edge $e(3)$: $Y_3(\omega) = Y_2'(\omega) - Y_1'(\omega)$. -/
def vectorLinearY3 (ω : VectorLinearSpace d) : ZMod d := vectorLinearY2' ω - vectorLinearY1' ω
/-- Intermediate-node transmission on edge $e(4)$:
$Y_4(\omega) = Y_2(\omega) - Y_1(\omega) + Y_2'(\omega) - Y_1'(\omega)$. -/
def vectorLinearY4 (ω : VectorLinearSpace d) : ZMod d :=
  vectorLinearY2 ω - vectorLinearY1 ω + vectorLinearY2' ω - vectorLinearY1' ω
/-- Destination linear decoder $\psi(y_3, y_4) = y_4 - y_3$ for the one-hop vector-linear code. -/
def vectorLinearDecode (y3 y4 : ZMod d) : ZMod d := y4 - y3
/-- Base-2 per-use transmission rate $\frac{1}{2} \log_2 d$ of the two-transmission one-hop
vector-linear code. -/
def vectorLinearRate (d : ℕ) : ℝ := (1 / 2 : ℝ) * (Real.log (d : ℝ) / Real.log 2)
/-- Definitional unfolding of `vectorLinearRate`. -/
lemma vectorLinearRate_def (d : ℕ) :
    vectorLinearRate d = (1 / 2 : ℝ) * (Real.log (d : ℝ) / Real.log 2) := rfl
/-- Under the uniform distribution on $(M, L_1, L_2, L_3) \in \mathbb{Z}_d^4$, the base-2 per-use
message entropy equals `vectorLinearRate d` ($\frac{1}{2} \log_2 d$ bits per channel use). -/
theorem shannonEntropyRVReal_vectorLinearM_div_two_log_two (d : ℕ) [NeZero d] :
    InformationTheory.shannonEntropyRVReal (vectorLinearM (d := d)) (vectorLinearMeasure d) /
      (2 * Real.log 2) = vectorLinearRate d := by
  rw [show vectorLinearM (d := d) = Prod.fst from rfl, vectorLinearMeasure,
    shannonEntropyRVReal_eq_log_of_map_uniformFintype map_fst_uniformFintype_toMeasure,
    vectorLinearRate_def]; ring
/-- Algebraic simplification $Y_3(\omega) = L_3 = \omega_{2,2,2}$. -/
@[simp, grind =]
theorem vectorLinearY3_eq (ω : VectorLinearSpace d) : vectorLinearY3 ω = ω.2.2.2 := by
  unfold vectorLinearY3 vectorLinearY2' vectorLinearY1'; ring
/-- Algebraic simplification $Y_4(\omega) = M + L_3 = \omega_1 + \omega_{2,2,2}$. -/
@[simp, grind =]
theorem vectorLinearY4_eq (ω : VectorLinearSpace d) : vectorLinearY4 ω = ω.1 + ω.2.2.2 := by
  unfold vectorLinearY4 vectorLinearY2 vectorLinearY1 vectorLinearY2' vectorLinearY1'; ring
/-- Decoding correctness $\psi(Y_3(\omega), Y_4(\omega)) = M(\omega)$ for all
$(M, L_1, L_2, L_3) \in \mathbb{Z}_d^4$. -/
theorem vectorLinearDecode_correct (ω : VectorLinearSpace d) :
    vectorLinearDecode (vectorLinearY3 ω) (vectorLinearY4 ω) = vectorLinearM ω := by
  unfold vectorLinearDecode vectorLinearM; rw [vectorLinearY3_eq, vectorLinearY4_eq]; ring
/-- Single-shot passive wiretap observation pairs $(Y_1, Y_3)$, $(Y_1, Y_4)$, $(Y_2, Y_3)$,
$(Y_2, Y_4)$ of the one-hop vector-linear code. -/
def vectorLinearSingleShotPassiveObs (idx : Fin 2 × Fin 2) (ω : VectorLinearSpace d) :
    ZMod d × ZMod d :=
  (if idx.1 = 0 then vectorLinearY1 ω else vectorLinearY2 ω,
   if idx.2 = 0 then vectorLinearY3 ω else vectorLinearY4 ω)
/-- Full two-transmission passive wiretap observations $((Y_i, Y_i'), Y_j)$ across both uses. -/
def vectorLinearTwoShotPassiveObs (idx : Fin 2 × Fin 2) (ω : VectorLinearSpace d) :
    (ZMod d × ZMod d) × ZMod d :=
  (if idx.1 = 0 then (vectorLinearY1 ω, vectorLinearY1' ω) else (vectorLinearY2 ω,
    vectorLinearY2' ω),
   if idx.2 = 0 then vectorLinearY3 ω else vectorLinearY4 ω)
/-- Active and adaptive attack on the two-transmission one-hop vector-linear code. -/
structure VectorLinearActiveAdaptiveAttack (d : ℕ) where
  /-- First-layer edge choice (`false` for $e(1)$, `true` for $e(2)$). -/
  firstEdge : Bool
  /-- Active modification map replacing $(Y_i, Y_i')$ on the attacked first-layer edge. -/
  modify : ZMod d × ZMod d → ZMod d × ZMod d
  /-- Adaptive selection of the second-layer edge (`false` for $e(3)$, `true` for $e(4)$). -/
  secondEdge : ZMod d × ZMod d → Bool
/-- Eve's joint observation $((Z_1, Z_1'), Z_2)$ under
`atk : VectorLinearActiveAdaptiveAttack d`. -/
def vectorLinearActiveAdaptiveObs (atk : VectorLinearActiveAdaptiveAttack d)
    (ω : VectorLinearSpace d) : (ZMod d × ZMod d) × ZMod d :=
  if atk.firstEdge = false then
    let y1 := (vectorLinearY1 ω, vectorLinearY1' ω); let y1Mod := atk.modify y1
    (y1, if atk.secondEdge y1 = false then vectorLinearY2' ω - y1Mod.2
         else vectorLinearY2 ω - y1Mod.1 + vectorLinearY2' ω - y1Mod.2)
  else
    let y2 := (vectorLinearY2 ω, vectorLinearY2' ω); let y2Mod := atk.modify y2
    (y2, if atk.secondEdge y2 = false then y2Mod.2 - vectorLinearY1' ω
         else y2Mod.1 - vectorLinearY1 ω + y2Mod.2 - vectorLinearY1' ω)
private def vectorLinearActiveAdaptiveEquiv (atk : VectorLinearActiveAdaptiveAttack d) :
    VectorLinearSpace d ≃ ZMod d × ((ZMod d × ZMod d) × ZMod d) :=
  if h1 : atk.firstEdge = false then
    { toFun := fun ω ↦ (ω.1, vectorLinearActiveAdaptiveObs atk ω)
      invFun := fun ⟨m, ⟨l1, l2⟩, z2⟩ ↦ let y1Mod := atk.modify (l1, l2)
        (m, l1, l2, if atk.secondEdge (l1, l2) = false then z2 + y1Mod.2 - l2
                    else z2 - (m + l1 - y1Mod.1) + y1Mod.2 - l2)
      left_inv := fun ⟨m, l1, l2, l3⟩ ↦ by
        dsimp [vectorLinearActiveAdaptiveObs, vectorLinearY1, vectorLinearY1', vectorLinearY2,
          vectorLinearY2']; rw [ite_eq_left h1]; split_ifs <;> ext <;> ring
      right_inv := fun ⟨m, ⟨l1, l2⟩, z2⟩ ↦ by
        dsimp [vectorLinearActiveAdaptiveObs, vectorLinearY1, vectorLinearY1', vectorLinearY2,
          vectorLinearY2']; rw [ite_eq_left h1]; split_ifs <;> ext <;> ring }
  else
    { toFun := fun ω ↦ (ω.1, vectorLinearActiveAdaptiveObs atk ω)
      invFun := fun ⟨m, ⟨y2, y2'⟩, z2⟩ ↦
        let y2Mod := atk.modify (y2, y2'); let l1 := y2 - m
        let l2 := if atk.secondEdge (y2, y2') = false then y2Mod.2 - z2
                  else y2Mod.1 - l1 + y2Mod.2 - z2
        (m, l1, l2, y2' - l2)
      left_inv := fun ⟨m, l1, l2, l3⟩ ↦ by
        dsimp [vectorLinearActiveAdaptiveObs, vectorLinearY1, vectorLinearY1', vectorLinearY2,
          vectorLinearY2']; rw [ite_eq_right h1]; split_ifs <;> ext <;> ring
      right_inv := fun ⟨m, ⟨y2, y2'⟩, z2⟩ ↦ by
        dsimp [vectorLinearActiveAdaptiveObs, vectorLinearY1, vectorLinearY1', vectorLinearY2,
          vectorLinearY2']
        rw [ite_eq_right h1]; simp only [add_sub_cancel,
          sub_add_cancel]; split_ifs <;> ext <;> ring }
variable [NeZero d]
/-- Every active and adaptive attack on the two-transmission one-hop vector-linear code has zero
mutual information with the message $M$. -/
theorem isPerfectlySecretRV_vectorLinear_activeAdaptive :
    IsPerfectlySecretRV (d := d) vectorLinearM
      vectorLinearActiveAdaptiveObs (vectorLinearMeasure d) := fun atk ↦
  mutualInfoRVBase2_eq_zero_of_equiv (vectorLinearActiveAdaptiveEquiv atk) fun ω ↦ by
    unfold vectorLinearActiveAdaptiveEquiv; split_ifs <;> rfl
/-- The two-transmission one-hop vector-linear code is perfectly secret against all four
two-transmission passive wiretap observations $((Y_i, Y_i'), Y_j)$. -/
theorem isPerfectlySecretRV_vectorLinear_twoShotPassive :
    IsPerfectlySecretRV (d := d) vectorLinearM
      vectorLinearTwoShotPassiveObs (vectorLinearMeasure d) := fun idx ↦ by
  let atk : VectorLinearActiveAdaptiveAttack d :=
    { firstEdge := decide (idx.1 ≠ 0), modify := id, secondEdge := fun _ ↦ decide (idx.2 ≠ 0) }
  have hobs : vectorLinearTwoShotPassiveObs idx = vectorLinearActiveAdaptiveObs atk :=
    funext fun ω ↦ by
      unfold vectorLinearTwoShotPassiveObs vectorLinearActiveAdaptiveObs vectorLinearY3
        vectorLinearY4
      dsimp [atk]; by_cases h1 : idx.1 = 0 <;> by_cases h2 : idx.2 = 0 <;> simp [h1, h2]
  rw [hobs]; exact isPerfectlySecretRV_vectorLinear_activeAdaptive atk
/-- The one-hop vector-linear code is perfectly secret against all four single-shot passive wiretap
observation pairs $(Y_1, Y_3)$, $(Y_1, Y_4)$, $(Y_2, Y_3)$, $(Y_2, Y_4)$. -/
theorem isPerfectlySecretRV_vectorLinear_singleShotPassive :
    IsPerfectlySecretRV (d := d) vectorLinearM
      vectorLinearSingleShotPassiveObs (vectorLinearMeasure d) := fun idx ↦
  mutualInfoRVBase2_eq_zero_of_equiv_joint
    { toFun := fun ω ↦ ((ω.1, vectorLinearSingleShotPassiveObs idx ω), ω.2.2.1)
      invFun := fun ⟨⟨m, y, z⟩, l2⟩ ↦
        (m, if idx.1 = 0 then y else y - m, l2, if idx.2 = 0 then z else z - m)
      left_inv := fun ⟨m, l1, l2, l3⟩ ↦ by
        dsimp [vectorLinearSingleShotPassiveObs, vectorLinearY1, vectorLinearY2, vectorLinearY3,
          vectorLinearY4, vectorLinearY2', vectorLinearY1']
        by_cases h1 : idx.1 = 0 <;> by_cases h2 : idx.2 = 0 <;>
          simp only [h1, h2, ↓reduceIte] <;> ext <;> ring
      right_inv := fun ⟨⟨m, y, z⟩, l2⟩ ↦ by
        dsimp [vectorLinearSingleShotPassiveObs, vectorLinearY1, vectorLinearY2, vectorLinearY3,
          vectorLinearY4, vectorLinearY2', vectorLinearY1']
        by_cases h1 : idx.1 = 0 <;> by_cases h2 : idx.2 = 0 <;>
          simp only [h1, h2, ↓reduceIte] <;> ext <;> ring }
    (fun _ ↦ rfl)
end VectorLinearCode
end Papers.arxiv_2311_10297
end
