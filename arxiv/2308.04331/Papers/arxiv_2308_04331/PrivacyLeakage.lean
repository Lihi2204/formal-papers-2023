module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anindya Bijoy Das, Aditya Ramamoorthy,
   David J. Love, Christopher G. Brinton, "Preserving Sparsity and Privacy in
   Straggler-Resilient Distributed Matrix Computations", arXiv:2308.04331 (v1),
   https://arxiv.org/abs/2308.04331. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.Field.ZMod
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Information-Theoretic Privacy Leakage and Sparsity–Privacy Trade-Off

Formalization under standard Lean axioms of the information-theoretic privacy analysis for
straggler-resilient distributed matrix computations in Section IV-B of Das, Ramamoorthy, Love,
and Brinton (`arXiv:2308.04331v1`).

## Main declarations

- `condEntropyRVReal_comp_add_right_of_indepFun`: invariance of conditional Shannon entropy
  $H(f(X) + Y \mid X) = H(Y)$ under independent additive group masking.
- `condEntropyRVReal_maskedMatrix`, `mutualInfo_maskedMatrix_eq_sub`: exact conditional entropy and
  mutual information identity
  $I(\tilde{\mathbf{A}}_i + b \mathbf{S}; \mathbf{A}) =
  H(\tilde{\mathbf{A}}_i + b \mathbf{S}) - H(\mathbf{S})$ for nonzero scalar $b$.
- `probReal_maskedMatrix_eq_of_uniform`, `shannonEntropyRVReal_eq_mul_log_of_uniform`,
  `mutualInfo_maskedMatrix_eq_zero_of_uniform`: uniformity of the masked submatrix, exact
  $(t \cdot c) \log |\mathbb{F}|$ entropy evaluation, and vanishing mutual information
  $I(\tilde{\mathbf{A}}_i + b \mathbf{S}; \mathbf{A}) = 0$ for a uniform random mask.
- `approxJointSparsity`, `approxLeakage`, `approxJointSparsity_sub_eq`,
  `approxLeakage_antitone`, `approxLeakage_strictAnti`, `approxLeakage_at_zero`,
  `approxLeakage_at_one`: approximate joint sparsity $\omega_A \eta + \mu_S - \omega_A \eta \mu_S$,
  approximate information leakage $\omega_A \eta (1 - \mu_S) \frac{rt}{k_A} \log q$, and strict
  monotonicity in the mask density $\mu_S$.
- `prob_or_ne_zero_of_indep`, `probReal_union_ne_zero_of_indepFun`,
  `shannonEntropyRVReal_matrix_pi`, `shannonEntropyRVReal_matrix_iid`,
  `shannonEntropyRVReal_submatrix_iid`: entrywise union probability identity for independent
  events and tensorization of Shannon entropy across independent matrix entries.
- `exists_maskedMatrix_perfect_privacy`: non-vacuity witness on $2 \times 2$ matrices over
  $\mathbb{F}_2$.

## Source correspondence

In `Submission.tex` (`\label{sec:private}`, lines 438–450):
- Unnumbered display before `\eqref{eq:sec}`: `condEntropyRVReal_comp_add_right_of_indepFun`,
  `condEntropyRVReal_maskedMatrix`, `mutualInfo_maskedMatrix_eq_sub`.
- Perfect privacy condition $\mathcal{I}(\bar{\mathbf{A}}_i; \mathbf{A}) = 0$:
  `probReal_maskedMatrix_eq_of_uniform`, `shannonEntropyRVReal_eq_mul_log_of_uniform`,
  `mutualInfo_maskedMatrix_eq_zero_of_uniform`.
- Equation `\eqref{eq:sec}` and surrounding discussion: `approxJointSparsity`, `approxLeakage`,
  `approxJointSparsity_sub_eq`, `approxLeakage_antitone`, `approxLeakage_strictAnti`,
  `approxLeakage_at_zero`, `approxLeakage_at_one`, `prob_or_ne_zero_of_indep`,
  `shannonEntropyRVReal_matrix_pi`, `shannonEntropyRVReal_matrix_iid`,
  `shannonEntropyRVReal_submatrix_iid`.

-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2308_04331

section Helpers

private lemma measurableSingletonClass_matrix (t c : ℕ) (F : Type*)
    [MeasurableSpace F] [MeasurableSingletonClass F] :
    MeasurableSingletonClass (Matrix (Fin t) (Fin c) F) :=
  ⟨fun M ↦ by
    have hpre : ((Matrix.ofMeasurableEquiv (Fin t) (Fin c) F).symm ⁻¹'
        ({Matrix.of.symm M} : Set (Fin t → Fin c → F))) = {M} := by
      ext A
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun h ↦ (Matrix.ofMeasurableEquiv (Fin t) (Fin c) F).symm.injective h,
        fun h ↦ h ▸ rfl⟩
    rw [← hpre]
    exact (measurableSet_singleton _).preimage
      (Matrix.ofMeasurableEquiv (Fin t) (Fin c) F).symm.measurable⟩

private lemma shannonEntropyReal_pi_fin :
    ∀ (n : ℕ) {β : Fin n → Type*} [∀ k, Fintype (β k)]
      [∀ k, MeasurableSpace (β k)] [∀ k, MeasurableSingletonClass (β k)]
      (ν : ∀ k : Fin n, Measure (β k)) [∀ k, IsProbabilityMeasure (ν k)],
      shannonEntropyReal (Measure.pi ν) = ∑ k : Fin n, shannonEntropyReal (ν k)
  | 0, β, _, _, _, ν, _ => by
    have huniq : Unique (∀ k : Fin 0, β k) := inferInstance
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    have hdir : Measure.pi ν = Measure.dirac default := by
      ext s _
      rcases s.eq_empty_or_nonempty with rfl | hne
      · simp
      · rw [Subsingleton.eq_univ_of_nonempty hne, measure_univ, measure_univ]
    rw [hdir, shannonEntropyReal_dirac]
  | n + 1, β, _, _, _, ν, hν => by
    let e := MeasurableEquiv.piFinSuccAbove β 0
    let ν' : ∀ j : Fin n, Measure (β (Fin.succAbove 0 j)) := fun j ↦ ν (Fin.succAbove 0 j)
    have hν' : ∀ j : Fin n, IsProbabilityMeasure (ν' j) := fun j ↦ hν (Fin.succAbove 0 j)
    have hmap : (Measure.pi ν).map e = (ν 0).prod (Measure.pi ν') :=
      (measurePreserving_piFinSuccAbove ν 0).map_eq
    rw [← shannonEntropyReal_map_equiv e (Measure.pi ν), hmap,
      shannonEntropyReal_eq_snd_add_condEntropyReal, Measure.snd_prod, condEntropyReal_prod,
      shannonEntropyReal_pi_fin n ν', Fin.sum_univ_succAbove _ 0, add_comm]

private lemma shannonEntropyReal_pi {ι : Type*} [Fintype ι] [DecidableEq ι] {β : ι → Type*}
    [∀ i, Fintype (β i)] [∀ i, MeasurableSpace (β i)] [∀ i, MeasurableSingletonClass (β i)]
    (ν : ∀ i : ι, Measure (β i)) [∀ i, IsProbabilityMeasure (ν i)] :
    shannonEntropyReal (Measure.pi ν) = ∑ i : ι, shannonEntropyReal (ν i) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let φ : (∀ k : Fin (Fintype.card ι), β (e k)) ≃ᵐ ∀ i : ι, β i :=
    MeasurableEquiv.piCongrLeft β e
  have hν : (Measure.pi fun k ↦ ν (e k)).map φ = Measure.pi ν :=
    Measure.pi_map_piCongrLeft e ν
  rw [← hν, shannonEntropyReal_map_equiv φ, shannonEntropyReal_pi_fin,
    e.sum_comp fun i ↦ shannonEntropyReal (ν i)]

end Helpers

section AdditiveMasking

/-- Adding a deterministic function of `X` to an independent group-valued random variable `Y`
preserves the conditional Shannon entropy given `X`: `H(f(X) + Y | X) = H(Y)`. -/
theorem condEntropyRVReal_comp_add_right_of_indepFun
    {Ω α G : Type*} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [AddCommGroup G] [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {X : Ω → α} {Y : Ω → G} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hXY : IndepFun X Y μ) (f : α → G) :
    condEntropyRVReal (fun ω ↦ f (X ω) + Y ω) X μ = shannonEntropyRVReal Y μ := by
  let e : G × α ≃ᵐ G × α :=
    { toFun := fun p ↦ (p.1 + f p.2, p.2)
      invFun := fun q ↦ (q.1 - f q.2, q.2)
      left_inv := fun ⟨y, x⟩ ↦ by simp
      right_inv := fun ⟨z, x⟩ ↦ by simp
      measurable_toFun := Measurable.of_discrete
      measurable_invFun := Measurable.of_discrete }
  have hX : AEMeasurable X μ := Measurable.of_discrete.aemeasurable
  have hY : AEMeasurable Y μ := Measurable.of_discrete.aemeasurable
  have hZ : AEMeasurable (fun ω ↦ f (X ω) + Y ω) μ := Measurable.of_discrete.aemeasurable
  have hcomp : (fun ω ↦ (f (X ω) + Y ω, X ω)) = e ∘ fun ω ↦ (Y ω, X ω) := by
    funext ω
    simp [e, add_comm]
  have hj1 := shannonEntropyRVReal_prod_eq_right hZ hX
  have hj2 : shannonEntropyRVReal (fun ω ↦ (f (X ω) + Y ω, X ω)) μ =
      shannonEntropyRVReal (fun ω ↦ (Y ω, X ω)) μ := by
    rw [hcomp]
    exact shannonEntropyRVReal_comp_equiv e (hY.prodMk hX)
  have hj3 := (shannonEntropyRVReal_prod_eq_add_iff hY hX).2 hXY.symm
  linarith

/-- Conditional Shannon entropy of a matrix masked by a nonzero scalar multiple of an independent
random matrix `S` given the source `A` equals `H(S)`. -/
theorem condEntropyRVReal_maskedMatrix
    {Ω α F : Type*} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Field F] [Fintype F] [MeasurableSpace F] [MeasurableSingletonClass F]
    {t c : ℕ} {A : Ω → α} {S : Ω → Matrix (Fin t) (Fin c) F} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hAS : IndepFun A S μ)
    (enc : α → Matrix (Fin t) (Fin c) F) {b : F} (hb : b ≠ 0) :
    condEntropyRVReal (fun ω ↦ enc (A ω) + b • S ω) A μ = shannonEntropyRVReal S μ := by
  have : MeasurableSingletonClass (Matrix (Fin t) (Fin c) F) :=
    measurableSingletonClass_matrix t c F
  have hAbS : IndepFun A (fun ω ↦ b • S ω) μ :=
    hAS.comp measurable_id Measurable.of_discrete
  rw [condEntropyRVReal_comp_add_right_of_indepFun hAbS enc]
  let e : Matrix (Fin t) (Fin c) F ≃ᵐ Matrix (Fin t) (Fin c) F :=
    { toFun := fun M ↦ b • M
      invFun := fun M ↦ b⁻¹ • M
      left_inv := fun M ↦ by simp [smul_smul, hb]
      right_inv := fun M ↦ by simp [smul_smul, hb]
      measurable_toFun := Measurable.of_discrete
      measurable_invFun := Measurable.of_discrete }
  change shannonEntropyRVReal (e ∘ S) μ = shannonEntropyRVReal S μ
  exact shannonEntropyRVReal_comp_equiv e Measurable.of_discrete.aemeasurable

/-- Mutual information between a masked matrix `enc (A ω) + b • S ω` and `A` equals
`H(enc (A ω) + b • S ω) - H(S)` when `S` is independent of `A` and `b ≠ 0`. -/
theorem mutualInfo_maskedMatrix_eq_sub
    {Ω α F : Type*} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Field F] [Fintype F] [MeasurableSpace F] [MeasurableSingletonClass F]
    {t c : ℕ} {A : Ω → α} {S : Ω → Matrix (Fin t) (Fin c) F} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hAS : IndepFun A S μ)
    (enc : α → Matrix (Fin t) (Fin c) F) {b : F} (hb : b ≠ 0) :
    (mutualInfoRV (fun ω ↦ enc (A ω) + b • S ω) A μ).toReal =
      shannonEntropyRVReal (fun ω ↦ enc (A ω) + b • S ω) μ - shannonEntropyRVReal S μ := by
  have : Fintype α := Fintype.ofFinite α
  have : MeasurableSingletonClass (Matrix (Fin t) (Fin c) F) :=
    measurableSingletonClass_matrix t c F
  rw [toReal_mutualInfoRV_eq_sub_condEntropyRVReal
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable,
    condEntropyRVReal_maskedMatrix hAS enc hb]

/-- If `S` is uniformly distributed on `Matrix (Fin t) (Fin c) F` and independent of `A`, then for
any encoding `enc` and nonzero scalar `b`, `enc (A ω) + b • S ω` is also uniformly distributed. -/
theorem probReal_maskedMatrix_eq_of_uniform
    {Ω α F : Type*} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Field F] [Fintype F] [MeasurableSpace F] [MeasurableSingletonClass F]
    {t c : ℕ} {A : Ω → α} {S : Ω → Matrix (Fin t) (Fin c) F} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hAS : IndepFun A S μ)
    (enc : α → Matrix (Fin t) (Fin c) F) {b : F} (hb : b ≠ 0)
    (hunif : ∀ M : Matrix (Fin t) (Fin c) F,
      μ.real (S ⁻¹' {M}) = (Fintype.card (Matrix (Fin t) (Fin c) F) : ℝ)⁻¹)
    (M : Matrix (Fin t) (Fin c) F) :
    μ.real ((fun ω ↦ enc (A ω) + b • S ω) ⁻¹' {M}) =
      (Fintype.card (Matrix (Fin t) (Fin c) F) : ℝ)⁻¹ := by
  have : Fintype α := Fintype.ofFinite α
  have : MeasurableSingletonClass (Matrix (Fin t) (Fin c) F) :=
    measurableSingletonClass_matrix t c F
  let T : α → Matrix (Fin t) (Fin c) F := fun a ↦ b⁻¹ • (M - enc a)
  have hpre : (fun ω ↦ enc (A ω) + b • S ω) ⁻¹' {M} =
      ⋃ a ∈ (Finset.univ : Finset α), (A ⁻¹' {a} ∩ S ⁻¹' {T a}) := by
    ext ω
    simp only [mem_preimage, mem_singleton_iff, Finset.mem_univ, mem_iUnion, mem_inter_iff,
      exists_prop, true_and]
    constructor
    · intro h
      refine ⟨A ω, rfl, ?_⟩
      have hsub : b • S ω = M - enc (A ω) := eq_sub_iff_add_eq'.2 h
      dsimp only [T]
      rw [← hsub, smul_smul, inv_mul_cancel₀ hb, one_smul]
    · rintro ⟨a, rfl, hS⟩
      have hmul : b • S ω = M - enc (A ω) := by
        rw [hS]
        dsimp only [T]
        rw [smul_smul, mul_inv_cancel₀ hb, one_smul]
      exact eq_sub_iff_add_eq'.1 hmul
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset α)
      (fun a ↦ A ⁻¹' {a} ∩ S ⁻¹' {T a}) := by
    intro a₁ _ a₂ _ hne
    rw [Function.onFun, disjoint_left]
    intro ω h₁ h₂
    exact hne (h₁.1.symm.trans h₂.1)
  have hsumA : ∑ a : α, μ.real (A ⁻¹' {a}) = 1 := by
    have hdisjA : Set.PairwiseDisjoint (Finset.univ : Finset α) (fun a ↦ A ⁻¹' {a}) := by
      intro a₁ _ a₂ _ hne
      rw [Function.onFun, disjoint_left]
      intro ω h₁ h₂
      exact hne (h₁.symm.trans h₂)
    have hunivA : (⋃ a ∈ (Finset.univ : Finset α), A ⁻¹' {a}) = Set.univ := by
      ext ω
      simp
    rw [← measureReal_biUnion_finset hdisjA (fun _ _ ↦ MeasurableSet.of_discrete), hunivA,
      probReal_univ]
  rw [hpre, measureReal_biUnion_finset hdisj (fun _ _ ↦ MeasurableSet.of_discrete)]
  have hinter : ∀ a : α, μ.real (A ⁻¹' {a} ∩ S ⁻¹' {T a}) =
      μ.real (A ⁻¹' {a}) * (Fintype.card (Matrix (Fin t) (Fin c) F) : ℝ)⁻¹ := fun a ↦ by
    rw [Measure.real,
      hAS.measure_inter_preimage_eq_mul {a} {T a} MeasurableSet.of_discrete
        MeasurableSet.of_discrete,
      ENNReal.toReal_mul, ← Measure.real, ← Measure.real, hunif (T a)]
  simp_rw [hinter, ← Finset.sum_mul, hsumA, one_mul]

/-- Any random matrix uniformly distributed on `Matrix (Fin t) (Fin c) F` has real-valued Shannon
entropy `(t * c : ℝ) * Real.log (Fintype.card F)`. -/
theorem shannonEntropyRVReal_eq_mul_log_of_uniform
    {Ω F : Type*} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [Field F] [Fintype F] [MeasurableSpace F] [MeasurableSingletonClass F]
    {t c : ℕ} {Z : Ω → Matrix (Fin t) (Fin c) F} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (hunif : ∀ M : Matrix (Fin t) (Fin c) F,
      μ.real (Z ⁻¹' {M}) = (Fintype.card (Matrix (Fin t) (Fin c) F) : ℝ)⁻¹) :
    shannonEntropyRVReal Z μ = (t * c : ℝ) * Real.log (Fintype.card F) := by
  have : MeasurableSingletonClass (Matrix (Fin t) (Fin c) F) :=
    measurableSingletonClass_matrix t c F
  have hne : Nonempty (Matrix (Fin t) (Fin c) F) := ⟨0⟩
  have hcard_pos : 0 < Fintype.card (Matrix (Fin t) (Fin c) F) := Fintype.card_pos
  have hmap_unif : ∀ M : Matrix (Fin t) (Fin c) F,
      (μ.map Z) {M} = (Fintype.card (Matrix (Fin t) (Fin c) F) : ℝ≥0∞)⁻¹ := fun M ↦ by
    rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton M),
      ← ENNReal.ofReal_toReal (measure_ne_top μ _), ← Measure.real, hunif M,
      ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 hcard_pos), ENNReal.ofReal_natCast]
  rw [shannonEntropyRVReal_def, (shannonEntropyReal_eq_log_card_iff (μ.map Z)).2 hmap_unif]
  have hcard : Fintype.card (Matrix (Fin t) (Fin c) F) = Fintype.card F ^ (t * c) := by
    rw [Fintype.card_congr Matrix.of.symm, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, ← pow_mul, mul_comm]
  rw [hcard, Nat.cast_pow, Real.log_pow, Nat.cast_mul]

/-- **Perfect privacy for a uniform random mask**: if `S` is uniformly distributed on
`Matrix (Fin t) (Fin c) F` and independent of `A`, and `b ≠ 0`, then
`mutualInfoRV (fun ω ↦ enc (A ω) + b • S ω) A μ = 0`. -/
theorem mutualInfo_maskedMatrix_eq_zero_of_uniform
    {Ω α F : Type*} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Field F] [Fintype F] [MeasurableSpace F] [MeasurableSingletonClass F]
    {t c : ℕ} {A : Ω → α} {S : Ω → Matrix (Fin t) (Fin c) F} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hAS : IndepFun A S μ)
    (enc : α → Matrix (Fin t) (Fin c) F) {b : F} (hb : b ≠ 0)
    (hunif : ∀ M : Matrix (Fin t) (Fin c) F,
      μ.real (S ⁻¹' {M}) = (Fintype.card (Matrix (Fin t) (Fin c) F) : ℝ)⁻¹) :
    mutualInfoRV (fun ω ↦ enc (A ω) + b • S ω) A μ = 0 := by
  have : MeasurableSingletonClass (Matrix (Fin t) (Fin c) F) :=
    measurableSingletonClass_matrix t c F
  have hZ_unif := probReal_maskedMatrix_eq_of_uniform hAS enc hb hunif
  have htoReal : (mutualInfoRV (fun ω ↦ enc (A ω) + b • S ω) A μ).toReal = 0 := by
    rw [mutualInfo_maskedMatrix_eq_sub hAS enc hb,
      shannonEntropyRVReal_eq_mul_log_of_uniform hZ_unif,
      shannonEntropyRVReal_eq_mul_log_of_uniform hunif, sub_self]
  exact ((ENNReal.toReal_eq_zero_iff _).1 htoReal).resolve_right
    (mutualInfoRV_ne_top_of_fintype _ A μ)

end AdditiveMasking

section SparsityPrivacyTradeoff

/-- Approximate entrywise nonzero probability $\omega_A \eta + \mu_S - \omega_A \eta \mu_S$ of the
masked submatrix $\tilde{\mathbf{A}}_i + \mathbf{r}_i \mathbf{S}$. -/
def approxJointSparsity (ω_A : ℕ) (η μ_S : ℝ) : ℝ :=
  ω_A * η + μ_S - ω_A * η * μ_S

/-- Definitional unfolding of `approxJointSparsity`. -/
lemma approxJointSparsity_def (ω_A : ℕ) (η μ_S : ℝ) :
    approxJointSparsity ω_A η μ_S = ω_A * η + μ_S - ω_A * η * μ_S := rfl

/-- At zero mask density $\mu_S = 0$, `approxJointSparsity` reduces to $\omega_A \eta$. -/
@[simp, grind =]
theorem approxJointSparsity_at_zero (ω_A : ℕ) (η : ℝ) :
    approxJointSparsity ω_A η 0 = ω_A * η := by
  simp [approxJointSparsity_def]

/-- At full mask density $\mu_S = 1$, `approxJointSparsity` equals $1$. -/
@[simp, grind =]
theorem approxJointSparsity_at_one (ω_A : ℕ) (η : ℝ) :
    approxJointSparsity ω_A η 1 = 1 := by
  simp [approxJointSparsity_def]

/-- Approximate mutual information leakage
$\omega_A \eta (1 - \mu_S) \frac{rt}{k_A} \log q$ for mask density $\mu_S$. -/
def approxLeakage (ω_A : ℕ) (η μ_S : ℝ) (r t k_A q : ℕ) : ℝ :=
  ω_A * η * (1 - μ_S) * ((r * t : ℝ) / k_A * Real.log q)

/-- Definitional unfolding of `approxLeakage`. -/
lemma approxLeakage_def (ω_A : ℕ) (η μ_S : ℝ) (r t k_A q : ℕ) :
    approxLeakage ω_A η μ_S r t k_A q =
      ω_A * η * (1 - μ_S) * ((r * t : ℝ) / k_A * Real.log q) := rfl

/-- At zero mask density $\mu_S = 0$, `approxLeakage` equals the unmasked entropy scale
$\omega_A \eta \frac{rt}{k_A} \log q$. -/
@[simp, grind =]
theorem approxLeakage_at_zero (ω_A : ℕ) (η : ℝ) (r t k_A q : ℕ) :
    approxLeakage ω_A η 0 r t k_A q = ω_A * η * ((r * t : ℝ) / k_A * Real.log q) := by
  simp [approxLeakage_def]

/-- At full mask density $\mu_S = 1$, `approxLeakage` vanishes. -/
@[simp, grind =]
theorem approxLeakage_at_one (ω_A : ℕ) (η : ℝ) (r t k_A q : ℕ) :
    approxLeakage ω_A η 1 r t k_A q = 0 := by
  simp [approxLeakage_def]

/-- Algebraic identity equating the entropy difference
$(\omega_A \eta + \mu_S - \omega_A \eta \mu_S) \frac{rt}{k_A} \log q -
\mu_S \frac{rt}{k_A} \log q$ to `approxLeakage`. -/
theorem approxJointSparsity_sub_eq (ω_A : ℕ) (η μ_S : ℝ) (r t k_A q : ℕ) :
    approxJointSparsity ω_A η μ_S * ((r * t : ℝ) / k_A * Real.log q) -
        μ_S * ((r * t : ℝ) / k_A * Real.log q) =
      approxLeakage ω_A η μ_S r t k_A q := by
  rw [approxJointSparsity_def, approxLeakage_def]
  ring

/-- Approximate information leakage is antitone in the mask density $\mu_S$ for nonnegative
parameters $\eta \ge 0$, $k_A \ge 1$, and $q \ge 1$. -/
theorem approxLeakage_antitone (ω_A : ℕ) {η : ℝ} (hη : 0 ≤ η) (r t : ℕ)
    {k_A : ℕ} (hk : 1 ≤ k_A) {q : ℕ} (hq : 1 ≤ q) :
    Antitone (fun μ_S : ℝ ↦ approxLeakage ω_A η μ_S r t k_A q) := by
  intro μ₁ μ₂ hμ
  simp only [approxLeakage_def]
  have hlog : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (Nat.one_le_cast.2 hq)
  have hk_nn : (0 : ℝ) ≤ k_A := Nat.cast_nonneg k_A
  have hsub : 0 ≤ μ₂ - μ₁ := sub_nonneg.2 hμ
  have hdiff : 0 ≤ (ω_A : ℝ) * η * (μ₂ - μ₁) * (((r * t : ℝ) / k_A) * Real.log q) := by
    positivity
  linarith

/-- Approximate information leakage is strictly antitone in the mask density $\mu_S$ whenever
$\omega_A \ge 1$, $\eta > 0$, $r, t, k_A \ge 1$, and $q \ge 2$. -/
theorem approxLeakage_strictAnti {ω_A : ℕ} (hω : 1 ≤ ω_A) {η : ℝ} (hη : 0 < η)
    {r t : ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t) {k_A : ℕ} (hk : 1 ≤ k_A) {q : ℕ} (hq : 2 ≤ q) :
    StrictAnti (fun μ_S : ℝ ↦ approxLeakage ω_A η μ_S r t k_A q) := by
  intro μ₁ μ₂ hμ
  simp only [approxLeakage_def]
  have hω_pos : (0 : ℝ) < ω_A := Nat.cast_pos.2 (by omega)
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.2 (by omega)
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.2 (by omega)
  have hk_pos : (0 : ℝ) < k_A := Nat.cast_pos.2 (by omega)
  have hlog_pos : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  have hsub_pos : 0 < μ₂ - μ₁ := sub_pos.2 hμ
  have hdiff : 0 < (ω_A : ℝ) * η * (μ₂ - μ₁) * (((r * t : ℝ) / k_A) * Real.log q) := by
    positivity
  linarith

end SparsityPrivacyTradeoff

section EntrywiseUnionAndTensorization

/-- Union probability identity for two independent events:
$\mathbb{P}(E_1 \cup E_2) = \mathbb{P}(E_1) + \mathbb{P}(E_2) - \mathbb{P}(E_1)\mathbb{P}(E_2)$. -/
theorem prob_or_ne_zero_of_indep {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {E₁ E₂ : Set Ω} (hE : IndepSet E₁ E₂ μ) :
    μ.real (E₁ ∪ E₂) = μ.real E₁ + μ.real E₂ - μ.real E₁ * μ.real E₂ := by
  have hunion := measureReal_union_add_inter (μ := μ) (s := E₁) (t := E₂)
    (ht := MeasurableSet.of_discrete)
  have hinter : μ.real (E₁ ∩ E₂) = μ.real E₁ * μ.real E₂ := by
    rw [Measure.real, hE.measure_inter_eq_mul, ENNReal.toReal_mul, ← Measure.real, ← Measure.real]
  linarith

/-- Union probability identity for the nonzero-support events of two independent random
variables. -/
theorem probReal_union_ne_zero_of_indepFun
    {Ω α β : Type*} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [MeasurableSpace α] [MeasurableSingletonClass α] [Zero α]
    [MeasurableSpace β] [MeasurableSingletonClass β] [Zero β]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X₁ : Ω → α} {X₂ : Ω → β}
    (hX : IndepFun X₁ X₂ μ) :
    μ.real ({ω | X₁ ω ≠ 0} ∪ {ω | X₂ ω ≠ 0}) =
      μ.real {ω | X₁ ω ≠ 0} + μ.real {ω | X₂ ω ≠ 0} -
        μ.real {ω | X₁ ω ≠ 0} * μ.real {ω | X₂ ω ≠ 0} := by
  have hunion := measureReal_union_add_inter (μ := μ)
    (s := {ω | X₁ ω ≠ 0}) (t := {ω | X₂ ω ≠ 0}) (ht := MeasurableSet.of_discrete)
  have hinter : μ.real ({ω | X₁ ω ≠ 0} ∩ {ω | X₂ ω ≠ 0}) =
      μ.real {ω | X₁ ω ≠ 0} * μ.real {ω | X₂ ω ≠ 0} := by
    rw [Measure.real,
      show ({ω | X₁ ω ≠ 0} ∩ {ω | X₂ ω ≠ 0}) =
          X₁ ⁻¹' ({0}ᶜ : Set α) ∩ X₂ ⁻¹' ({0}ᶜ : Set β) from rfl,
      hX.measure_inter_preimage_eq_mul ({0}ᶜ) ({0}ᶜ)
        (measurableSet_singleton (0 : α)).compl (measurableSet_singleton (0 : β)).compl,
      ENNReal.toReal_mul, ← Measure.real, ← Measure.real]
    rfl
  linarith

/-- **Matrix-entry entropy tensorization**: if the entries of a random matrix
`M : Ω → Matrix (Fin t) (Fin c) F` are mutually independent under `μ`, then its Shannon entropy
equals the sum of the entrywise Shannon entropies. -/
theorem shannonEntropyRVReal_matrix_pi
    {Ω F : Type*} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [Fintype F] [MeasurableSpace F] [MeasurableSingletonClass F]
    {t c : ℕ} {M : Ω → Matrix (Fin t) (Fin c) F} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (hM : iIndepFun (fun (p : Fin t × Fin c) (ω : Ω) ↦ M ω p.1 p.2) μ) :
    shannonEntropyRVReal M μ =
      ∑ u : Fin t, ∑ v : Fin c, shannonEntropyRVReal (fun ω ↦ M ω u v) μ := by
  have : MeasurableSingletonClass (Matrix (Fin t) (Fin c) F) :=
    measurableSingletonClass_matrix t c F
  let e : Matrix (Fin t) (Fin c) F ≃ᵐ (Fin t × Fin c → F) :=
    { toFun := fun A p ↦ A p.1 p.2
      invFun := fun f ↦ Matrix.of (fun u v ↦ f (u, v))
      left_inv := fun A ↦ by ext u v; rfl
      right_inv := fun f ↦ by ext ⟨u, v⟩; rfl
      measurable_toFun := Measurable.of_discrete
      measurable_invFun := Measurable.of_discrete }
  have hcomp : (e ∘ M) = fun ω (p : Fin t × Fin c) ↦ M ω p.1 p.2 := rfl
  have hpi : μ.map (fun ω (p : Fin t × Fin c) ↦ M ω p.1 p.2) =
      Measure.pi (fun p : Fin t × Fin c ↦ μ.map (fun ω ↦ M ω p.1 p.2)) :=
    (iIndepFun_iff_map_fun_eq_pi_map fun _ ↦ Measurable.of_discrete.aemeasurable).1 hM
  rw [← shannonEntropyRVReal_comp_equiv e Measurable.of_discrete.aemeasurable, hcomp,
    shannonEntropyRVReal_def, hpi, shannonEntropyReal_pi, Fintype.sum_prod_type]
  rfl

/-- For a `t × c` random matrix with mutually independent entries of common Shannon entropy `h₀`,
the total Shannon entropy is `(t * c : ℝ) * h₀`. -/
theorem shannonEntropyRVReal_matrix_iid
    {Ω F : Type*} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [Fintype F] [MeasurableSpace F] [MeasurableSingletonClass F]
    {t c : ℕ} {M : Ω → Matrix (Fin t) (Fin c) F} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (hM : iIndepFun (fun (p : Fin t × Fin c) (ω : Ω) ↦ M ω p.1 p.2) μ)
    {h₀ : ℝ} (hiid : ∀ u v, shannonEntropyRVReal (fun ω ↦ M ω u v) μ = h₀) :
    shannonEntropyRVReal M μ = (t * c : ℝ) * h₀ := by
  rw [shannonEntropyRVReal_matrix_pi hM]
  simp_rw [hiid, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Submatrix specialization with `c = r / k_A` (`k_A ∣ r`, `k_A ≠ 0`): a `t × (r / k_A)` random
matrix with i.i.d. entries of entropy `h₀` has total Shannon entropy `((r * t : ℝ) / k_A) * h₀`. -/
theorem shannonEntropyRVReal_submatrix_iid
    {Ω F : Type*} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [Fintype F] [MeasurableSpace F] [MeasurableSingletonClass F]
    {r t k_A : ℕ} (hk : k_A ≠ 0) (hdvd : k_A ∣ r)
    {M : Ω → Matrix (Fin t) (Fin (r / k_A)) F} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (hM : iIndepFun (fun (p : Fin t × Fin (r / k_A)) (ω : Ω) ↦ M ω p.1 p.2) μ)
    {h₀ : ℝ} (hiid : ∀ u v, shannonEntropyRVReal (fun ω ↦ M ω u v) μ = h₀) :
    shannonEntropyRVReal M μ = ((r * t : ℝ) / k_A) * h₀ := by
  rw [shannonEntropyRVReal_matrix_iid hM hiid,
    Nat.cast_div hdvd (Nat.cast_ne_zero.2 hk)]
  ring

end EntrywiseUnionAndTensorization

section Witnesses

private theorem exists_maskedMatrix_perfect_privacy_of_field
    (F : Type) [Field F] [Fintype F] [MeasurableSpace F] [MeasurableSingletonClass F] :
    ∃ (Ω : Type) (_ : Finite Ω) (_ : MeasurableSpace Ω) (_ : MeasurableSingletonClass Ω)
      (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (A S : Ω → Matrix (Fin 2) (Fin 2) F),
      IndepFun A S μ ∧
      0 < shannonEntropyRVReal S μ ∧
      mutualInfoRV (fun ω ↦ A ω + (1 : F) • S ω) A μ = 0 := by
  have : MeasurableSingletonClass (Matrix (Fin 2) (Fin 2) F) :=
    measurableSingletonClass_matrix 2 2 F
  let G := Matrix (Fin 2) (Fin 2) F
  let pG : Measure G := (PMF.uniformFintype G).toMeasure
  let μ : Measure (G × G) := pG.prod pG
  have hAS : IndepFun (Prod.fst : G × G → G) Prod.snd μ :=
    (indepFun_iff_map_prod_eq_prod_map_map
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable).2 (by
        rw [show μ.map (fun z : G × G ↦ (z.1, z.2)) = μ from Measure.map_id,
          ← Measure.fst, ← Measure.snd, Measure.fst_prod, Measure.snd_prod])
  have hunif : ∀ M : G, μ.real (Prod.snd ⁻¹' {M}) = (Fintype.card G : ℝ)⁻¹ := fun M ↦ by
    rw [Measure.real, ← Measure.snd_apply (measurableSet_singleton M), Measure.snd_prod,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton M), PMF.uniformFintype_apply,
      ENNReal.toReal_inv, ENNReal.toReal_natCast]
  refine ⟨G × G, inferInstance, inferInstance, inferInstance, μ, inferInstance,
    Prod.fst, Prod.snd, hAS, ?_,
    mutualInfo_maskedMatrix_eq_zero_of_uniform hAS id one_ne_zero hunif⟩
  rw [shannonEntropyRVReal_eq_mul_log_of_uniform hunif]
  have hcard : 1 < Fintype.card F := Fintype.one_lt_card_iff.2 ⟨0, 1, zero_ne_one⟩
  have hlog : 0 < Real.log (Fintype.card F) := Real.log_pos (Nat.one_lt_cast.2 hcard)
  positivity

/-- Non-vacuity witness on `2 × 2` matrices over `ZMod 2`: independent uniform random masking
yields positive mask entropy `4 * Real.log 2` and zero mutual information leakage. -/
theorem exists_maskedMatrix_perfect_privacy :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : MeasurableSpace F)
      (_ : MeasurableSingletonClass F)
      (Ω : Type) (_ : Finite Ω) (_ : MeasurableSpace Ω) (_ : MeasurableSingletonClass Ω)
      (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (A S : Ω → Matrix (Fin 2) (Fin 2) F),
      IndepFun A S μ ∧
      0 < shannonEntropyRVReal S μ ∧
      mutualInfoRV (fun ω ↦ A ω + (1 : F) • S ω) A μ = 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨Ω, h1, h2, h3, μ, h4, A, S, h5, h6, h7⟩ :=
    @exists_maskedMatrix_perfect_privacy_of_field (ZMod 2)
      (ZMod.instField 2) inferInstance ⊤ ⟨fun _ ↦ trivial⟩
  exact ⟨ZMod 2, ZMod.instField 2, inferInstance, ⊤, ⟨fun _ ↦ trivial⟩,
    Ω, h1, h2, h3, μ, h4, A, S, h5, h6, h7⟩

end Witnesses

end Papers.arxiv_2308_04331

end
