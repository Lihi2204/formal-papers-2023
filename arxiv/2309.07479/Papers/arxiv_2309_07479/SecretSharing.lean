module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Younjin Kim, Jihye Kwon, Hyang-Sook Lee,
   "On Ideal Secret-Sharing Schemes for $k$-homogeneous access structures", arXiv:2309.07479,
   https://arxiv.org/abs/2309.07479. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2309_07479/README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional
public import Papers.arxiv_2309_07479.AccessStructures
public import Papers.arxiv_2309_07479.ReducedAccessStructures

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Finite.Basic

/-!
# Secret Sharing Schemes, Vector Space Idealness, and Reduction Monotonicity

Formalizes Section 2.1 and Sections 3.2–3.3 of Younjin Kim, Jihye Kwon, and Hyang-Sook Lee,
*On Ideal Secret-Sharing Schemes for $k$-homogeneous access structures* (`arXiv:2309.07479v1`):

- **Section 2.1**: Information-theoretic `SecretSharingScheme` on `SecretSharing.AccessStructure`,
  information rate `infoRate` ($\rho$), optimal information rate `optimalInfoRate` ($\rho^*$), and
  ideal access structures `IsIdeal`.
- **Section 3.2**: **Theorem 3.2** (`IsVectorSpaceAccessStructure.isIdeal`): every vector space
  access structure admits an ideal linear secret sharing scheme over the dual space $E^*$,
  together with Shamir's Vandermonde realization of $(k, n)$-threshold access structures
  (`threshold_isVectorSpaceAccessStructure`, `threshold_isIdeal`).
- **Section 3.3**: Monotonicity of optimal information rate and idealness under participant
  reduction (`optimalInfoRate_le_reducedAccessStructure`, `IsIdeal.reducedAccessStructure`).

The Independent Sequence Method (Section 2.2, Theorem 2.4) is formalized in
`IndependentSequenceLemmas.lean`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Finset MeasureTheory ProbabilityTheory InformationTheory
open SecretSharing (AccessStructure)

namespace Papers.arxiv_2309_07479

section SchemeDefinitions

variable {P : Type*} [DecidableEq P]

/-- An information-theoretic secret sharing scheme realizing an access structure `Γ` on `P`,
with a uniformly distributed nontrivial secret and discrete finite share alphabets. -/
structure SecretSharingScheme (Γ : AccessStructure P) where
  /-- Sample space of the scheme's randomness. -/
  Ω : Type
  /-- Finiteness of the sample space `Ω`. -/
  [instFintypeΩ : Fintype Ω]
  /-- Measurable space structure on `Ω`. -/
  [instMeasurableΩ : MeasurableSpace Ω]
  [instSingletonΩ : MeasurableSingletonClass Ω]
  /-- Probability distribution on `Ω`. -/
  prob : Measure Ω
  [instProb : IsProbabilityMeasure prob]
  /-- Alphabet of secret values. -/
  Secret : Type
  /-- Finiteness of the secret alphabet `Secret`. -/
  [instFintypeSecret : Fintype Secret]
  [instNonemptySecret : Nonempty Secret]
  /-- Measurable space structure on `Secret`. -/
  [instMeasurableSecret : MeasurableSpace Secret]
  [instSingletonSecret : MeasurableSingletonClass Secret]
  /-- At least two distinct secret values exist. -/
  two_le_card_secret : 2 ≤ Fintype.card Secret
  /-- Random variable giving the secret. -/
  secretRV : Ω → Secret
  /-- The secret is uniformly distributed on `Secret`. -/
  uniform_secret : prob.map secretRV = (PMF.uniformFintype Secret).toMeasure
  /-- Alphabet of shares distributed to participant `p`. -/
  Share : P → Type
  /-- Finiteness of each participant's share alphabet `Share p`. -/
  [instFintypeShare : ∀ p, Fintype (Share p)]
  [instNonemptyShare : ∀ p, Nonempty (Share p)]
  /-- Measurable space structure on each participant's share alphabet `Share p`. -/
  [instMeasurableShare : ∀ p, MeasurableSpace (Share p)]
  [instSingletonShare : ∀ p, MeasurableSingletonClass (Share p)]
  /-- Random variable giving the share of participant `p`. -/
  shareRV : ∀ p : P, Ω → Share p
  /-- Correctness: any authorized subset reconstructs the secret with zero uncertainty. -/
  correct : ∀ A ∈ Γ,
    condEntropyRVReal secretRV (fun ω (p : A) ↦ shareRV p.1 ω) prob = 0
  /-- Perfect privacy: any unauthorized subset learns nothing about the secret. -/
  secret_indep : ∀ B ∉ Γ,
    condEntropyRVReal secretRV (fun ω (p : B) ↦ shareRV p.1 ω) prob =
      shannonEntropyRVReal secretRV prob

attribute [scoped instance] SecretSharingScheme.instFintypeΩ SecretSharingScheme.instMeasurableΩ
  SecretSharingScheme.instSingletonΩ SecretSharingScheme.instProb
  SecretSharingScheme.instFintypeSecret SecretSharingScheme.instNonemptySecret
  SecretSharingScheme.instMeasurableSecret SecretSharingScheme.instSingletonSecret
  SecretSharingScheme.instFintypeShare SecretSharingScheme.instNonemptyShare
  SecretSharingScheme.instMeasurableShare SecretSharingScheme.instSingletonShare

namespace SecretSharingScheme

variable {Γ : AccessStructure P} (scheme : SecretSharingScheme Γ)

/-- Joint share random variable for a subset of participants `U : Finset P`. -/
@[expose] def subsetShares (U : Finset P) (ω : scheme.Ω) (p : U) : scheme.Share p.1 :=
  scheme.shareRV p.1 ω

/-- Evaluation of `scheme.subsetShares U` at `(ω, p)`. -/
@[simp]
lemma subsetShares_apply (U : Finset P) (ω : scheme.Ω) (p : U) :
    scheme.subsetShares U ω p = scheme.shareRV p.1 ω := rfl

/-- Correctness of `scheme` restated in terms of `scheme.subsetShares`. -/
lemma correct_subsetShares {U : Finset P} (hU : U ∈ Γ) :
    condEntropyRVReal scheme.secretRV (scheme.subsetShares U) scheme.prob = 0 :=
  scheme.correct U hU

/-- Perfect privacy of `scheme` restated in terms of `scheme.subsetShares`. -/
lemma secret_indep_subsetShares {U : Finset P} (hU : U ∉ Γ) :
    condEntropyRVReal scheme.secretRV (scheme.subsetShares U) scheme.prob =
      shannonEntropyRVReal scheme.secretRV scheme.prob :=
  scheme.secret_indep U hU

/-- The Shannon entropy of the secret in `scheme` equals `log |Secret|`. -/
theorem shannonEntropyRVReal_secretRV :
    shannonEntropyRVReal scheme.secretRV scheme.prob = Real.log (Fintype.card scheme.Secret) := by
  rw [shannonEntropyRVReal_def, scheme.uniform_secret, shannonEntropyReal_toMeasure,
    pmfShannonEntropyReal_def]
  simp only [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hpos : (0 : ℝ) < Fintype.card scheme.Secret := Nat.cast_pos.mpr Fintype.card_pos
  rw [Real.negMulLog, Real.log_inv]
  field_simp [hpos.ne']

/-- The secret entropy `log |Secret|` is strictly positive. -/
theorem log_card_secret_pos : 0 < Real.log (Fintype.card scheme.Secret) :=
  Real.log_pos (by exact_mod_cast scheme.two_le_card_secret)

/-- Every participant `p` belonging to a minimal authorized subset `M` must receive a share
alphabet at least as large as the secret alphabet: `log |Secret| ≤ log |Share p|`. -/
theorem log_card_secret_le_log_card_share [Fintype P] {M : Finset P}
    (hM : M ∈ Γ.minimalAuthorized) {p : P} (hpM : p ∈ M) :
    Real.log (Fintype.card scheme.Secret) ≤ Real.log (Fintype.card (scheme.Share p)) := by
  have hM_min := (Γ.mem_minimalAuthorized M).mp hM
  have hM_qual : M ∈ Γ := hM_min.1
  have hErase_unqual : M.erase p ∉ Γ := hM_min.2 (M.erase p) (erase_ssubset hpM)
  have hS_eq : shannonEntropyRVReal scheme.secretRV scheme.prob =
      Real.log (Fintype.card scheme.Secret) :=
    scheme.shannonEntropyRVReal_secretRV
  have h1 : shannonEntropyRVReal scheme.secretRV scheme.prob ≤
      condEntropyRVReal (fun ω ↦ (scheme.secretRV ω, scheme.shareRV p ω))
        (scheme.subsetShares (M.erase p)) scheme.prob := by
    let sw0 : scheme.Share p × scheme.Secret ≃ᵐ scheme.Secret × scheme.Share p :=
      MeasurableEquiv.prodComm
    have hcomm0 : condEntropyRVReal (fun ω ↦ (scheme.secretRV ω, scheme.shareRV p ω))
        (scheme.subsetShares (M.erase p)) scheme.prob =
        condEntropyRVReal (fun ω ↦ (scheme.shareRV p ω, scheme.secretRV ω))
          (scheme.subsetShares (M.erase p)) scheme.prob := by
      have hcomp0 : (fun ω ↦ (scheme.secretRV ω, scheme.shareRV p ω)) =
          sw0 ∘ (fun ω ↦ (scheme.shareRV p ω, scheme.secretRV ω)) := rfl
      rw [hcomp0]
      exact condEntropyRVReal_comp_equiv_left sw0 AEMeasurable.of_discrete AEMeasurable.of_discrete
    rw [hcomm0, ← scheme.secret_indep (M.erase p) hErase_unqual]
    change condEntropyRVReal scheme.secretRV (scheme.subsetShares (M.erase p)) scheme.prob ≤ _
    rw [condEntropyRVReal_prod_left (U := scheme.shareRV p) (V := scheme.secretRV)
      AEMeasurable.of_discrete AEMeasurable.of_discrete AEMeasurable.of_discrete]
    linarith [condEntropyRVReal_nonneg (scheme.shareRV p)
      (fun ω ↦ (scheme.secretRV ω, scheme.subsetShares (M.erase p) ω)) scheme.prob]
  have h2 : condEntropyRVReal (fun ω ↦ (scheme.secretRV ω, scheme.shareRV p ω))
      (scheme.subsetShares (M.erase p)) scheme.prob =
      condEntropyRVReal (scheme.shareRV p) (scheme.subsetShares (M.erase p)) scheme.prob +
        condEntropyRVReal scheme.secretRV
          (fun ω ↦ (scheme.shareRV p ω, scheme.subsetShares (M.erase p) ω)) scheme.prob :=
    condEntropyRVReal_prod_left AEMeasurable.of_discrete AEMeasurable.of_discrete
      AEMeasurable.of_discrete
  have h3 : condEntropyRVReal scheme.secretRV
      (fun ω ↦ (scheme.shareRV p ω, scheme.subsetShares (M.erase p) ω)) scheme.prob ≤
      condEntropyRVReal scheme.secretRV (scheme.subsetShares M) scheme.prob := by
    let proj : scheme.Share p × (∀ q : M.erase p, scheme.Share q.1) →
        ∀ q : M, scheme.Share q.1 :=
      fun ⟨sp, sE⟩ q ↦ if hqp : q.1 = p then hqp ▸ sp
        else sE ⟨q.1, mem_erase.mpr ⟨hqp, q.2⟩⟩
    have hcomp : scheme.subsetShares M =
        proj ∘ (fun ω ↦ (scheme.shareRV p ω, scheme.subsetShares (M.erase p) ω)) := by
      ext ω ⟨q, hqM⟩
      simp only [subsetShares, Function.comp_apply, proj]
      by_cases hqp : q = p
      · subst hqp; simp
      · simp [hqp]
    rw [hcomp]
    exact condEntropyRVReal_le_comp_right AEMeasurable.of_discrete AEMeasurable.of_discrete
      Measurable.of_discrete
  have h4 : condEntropyRVReal (scheme.shareRV p) (scheme.subsetShares (M.erase p)) scheme.prob ≤
      shannonEntropyRVReal (scheme.shareRV p) scheme.prob :=
    condEntropyRVReal_le_shannonEntropyRVReal AEMeasurable.of_discrete AEMeasurable.of_discrete
  have h5 : shannonEntropyRVReal (scheme.shareRV p) scheme.prob ≤
      Real.log (Fintype.card (scheme.Share p)) :=
    shannonEntropyReal_le_log_card _
  have hcorr : condEntropyRVReal scheme.secretRV (scheme.subsetShares M) scheme.prob = 0 :=
    scheme.correct M hM_qual
  linarith [hcorr, condEntropyRVReal_nonneg scheme.secretRV
      (fun ω ↦ (scheme.shareRV p ω, scheme.subsetShares (M.erase p) ω)) scheme.prob]

section Rate

variable [Fintype P]

/-- Information rate $\rho(\Sigma) = \frac{\log |S|}{\max_{p \in P} \log |K(p)|}$ of a secret
sharing scheme (Definition 2.1). Returns `0` if `P` is empty. -/
@[expose] def infoRate (scheme : SecretSharingScheme Γ) : ℝ :=
  let _ : Decidable (Nonempty P) := Classical.dec (Nonempty P)
  if hP : Nonempty P then
    let _ := hP
    Real.log (Fintype.card scheme.Secret) /
      Finset.sup' Finset.univ Finset.univ_nonempty
        (fun p : P ↦ Real.log (Fintype.card (scheme.Share p)))
  else 0

/-- For a nonempty participant set, `scheme.infoRate` equals the secret entropy divided by the
maximum log share alphabet cardinality. -/
lemma infoRate_eq_entropy_div [Nonempty P] :
    scheme.infoRate = shannonEntropyRVReal scheme.secretRV scheme.prob /
      Finset.sup' Finset.univ Finset.univ_nonempty
        (fun p : P ↦ Real.log (Fintype.card (scheme.Share p))) := by
  classical
  simp only [infoRate, dite_eq_left ‹Nonempty P›, shannonEntropyRVReal_secretRV]

/-- For an access structure on a nonempty participant set in which every participant is essential,
`0 < scheme.infoRate` and `scheme.infoRate ≤ 1`. -/
theorem infoRate_pos_and_le_one (scheme : SecretSharingScheme Γ) [Nonempty P]
    (hConn : ∀ p : P, Γ.IsEssential p) :
    0 < scheme.infoRate ∧ scheme.infoRate ≤ 1 := by
  classical
  simp only [infoRate, dite_eq_left ‹Nonempty P›]
  obtain ⟨p₀⟩ := ‹Nonempty P›
  obtain ⟨M₀, hM₀, hp₀M₀⟩ := (isEssential_iff_exists_minimalAuthorized Γ p₀).mp (hConn p₀)
  have hle0 : Real.log (Fintype.card scheme.Secret) ≤
      Finset.sup' Finset.univ Finset.univ_nonempty
        (fun p : P ↦ Real.log (Fintype.card (scheme.Share p))) :=
    (scheme.log_card_secret_le_log_card_share hM₀ hp₀M₀).trans
      (Finset.le_sup' (fun p : P ↦ Real.log (Fintype.card (scheme.Share p)))
        (Finset.mem_univ p₀))
  have hpos_num : 0 < Real.log (Fintype.card scheme.Secret) := scheme.log_card_secret_pos
  have hpos_den : 0 < Finset.sup' Finset.univ Finset.univ_nonempty
      (fun p : P ↦ Real.log (Fintype.card (scheme.Share p))) := lt_of_lt_of_le hpos_num hle0
  exact ⟨div_pos hpos_num hpos_den, (div_le_one hpos_den).mpr hle0⟩

end Rate

end SecretSharingScheme

/-- Data processing on the first variable of conditional Shannon entropy. -/
lemma condEntropyRVReal_le_comp_left {Ω X Y Z : Type*} [MeasurableSpace Ω]
    [Fintype X] [Fintype Y] [Fintype Z]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {U : Ω → X} {V : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    {h : X → Z} (hh : Measurable h) :
    condEntropyRVReal (h ∘ U) V P ≤ condEntropyRVReal U V P := by
  have hhU : AEMeasurable (h ∘ U) P := hh.comp_aemeasurable hU
  have h1 := condEntropyRVReal_prod_left (U := h ∘ U) (V := U) (W := V) (P := P) hhU hU hV
  have h2 := condEntropyRVReal_prod_left (U := U) (V := h ∘ U) (W := V) (P := P) hU hhU hV
  have h0 : condEntropyRVReal (h ∘ U) (fun ω ↦ (U ω, V ω)) P = 0 := by
    have hcomp : h ∘ U = (h ∘ Prod.fst) ∘ (fun ω ↦ (U ω, V ω)) := rfl
    rw [hcomp]
    exact condEntropyRVReal_comp_self (hh.comp measurable_fst) (hU.prodMk hV)
  let sw : X × Z ≃ᵐ Z × X := MeasurableEquiv.prodComm
  have hcomm : condEntropyRVReal (fun ω ↦ ((h ∘ U) ω, U ω)) V P =
      condEntropyRVReal (fun ω ↦ (U ω, (h ∘ U) ω)) V P := by
    have hcomp_sw : (fun ω ↦ ((h ∘ U) ω, U ω)) = sw ∘ (fun ω ↦ (U ω, (h ∘ U) ω)) := rfl
    rw [hcomp_sw]
    exact condEntropyRVReal_comp_equiv_left sw (hU.prodMk hhU) hV
  have hnn := condEntropyRVReal_nonneg U (fun ω ↦ ((h ∘ U) ω, V ω)) P
  linarith

section RateDefs

variable [Fintype P]

/-- Joint entropy of shares on any subset `A` is bounded above by
`|A| * max_{p ∈ P} log |Share p|`. -/
lemma shannonEntropyRVReal_subsetShares_le {Γ : AccessStructure P}
    (scheme : SecretSharingScheme Γ) [Nonempty P] (A : Finset P) :
    shannonEntropyRVReal (scheme.subsetShares A) scheme.prob ≤
      (A.card : ℝ) * Finset.sup' Finset.univ Finset.univ_nonempty
        (fun p : P ↦ Real.log (Fintype.card (scheme.Share p))) := by
  classical
  have hsub : ∀ U : Finset P,
      shannonEntropyRVReal (scheme.subsetShares U) scheme.prob ≤
        ∑ p ∈ U, shannonEntropyRVReal (scheme.shareRV p) scheme.prob := by
    intro U
    induction U using Finset.induction_on with
    | empty =>
      have hconst : scheme.subsetShares ∅ =
          fun _ : scheme.Ω ↦ (default : ∀ q : (∅ : Finset P), scheme.Share q.1) :=
        funext fun _ ↦ Subsingleton.elim _ _
      rw [hconst, shannonEntropyRVReal_const, Finset.sum_empty]
    | @insert a S ha ih =>
      rw [Finset.sum_insert ha]
      let e : (∀ q : (insert a S : Finset P), scheme.Share q.1) ≃ᵐ
          scheme.Share a × (∀ q : S, scheme.Share q.1) :=
        { toEquiv :=
            { toFun := fun f ↦
                (f ⟨a, mem_insert_self a S⟩, fun q ↦ f ⟨q.1, mem_insert_of_mem q.2⟩)
              invFun := fun ⟨sa, sS⟩ q ↦
                if hqa : q.1 = a then cast (congrArg scheme.Share hqa.symm) sa
                else sS ⟨q.1, (mem_insert.mp q.2).resolve_left hqa⟩
              left_inv := fun f ↦ by
                ext ⟨x, hx⟩
                by_cases hxa : x = a
                · subst hxa; simp
                · simp [hxa]
              right_inv := fun ⟨sa, sS⟩ ↦ by
                ext1
                · simp
                · ext ⟨x, hx⟩
                  have hxa : x ≠ a := fun hEq ↦ ha (hEq ▸ hx)
                  simp [hxa] }
          measurable_toFun := Measurable.of_discrete
          measurable_invFun := Measurable.of_discrete }
      have heq : shannonEntropyRVReal (scheme.subsetShares (insert a S)) scheme.prob =
          shannonEntropyRVReal (fun ω ↦ (scheme.shareRV a ω, scheme.subsetShares S ω))
            scheme.prob := by
        have hcomp : (fun ω ↦ (scheme.shareRV a ω, scheme.subsetShares S ω)) =
            e ∘ scheme.subsetShares (insert a S) := rfl
        rw [hcomp]
        exact (shannonEntropyRVReal_comp_equiv e AEMeasurable.of_discrete).symm
      rw [heq, shannonEntropyRVReal_prod_eq_right AEMeasurable.of_discrete AEMeasurable.of_discrete]
      linarith [condEntropyRVReal_le_shannonEntropyRVReal (U := scheme.shareRV a)
        (V := scheme.subsetShares S) (P := scheme.prob)
        AEMeasurable.of_discrete AEMeasurable.of_discrete]
  calc
    shannonEntropyRVReal (scheme.subsetShares A) scheme.prob
      ≤ ∑ p ∈ A, shannonEntropyRVReal (scheme.shareRV p) scheme.prob := hsub A
    _ ≤ ∑ _p ∈ A, Finset.sup' Finset.univ Finset.univ_nonempty
          (fun p : P ↦ Real.log (Fintype.card (scheme.Share p))) := by
        refine Finset.sum_le_sum fun p _ ↦ ?_
        exact (shannonEntropyReal_le_log_card _).trans
          (Finset.le_sup' (fun q : P ↦ Real.log (Fintype.card (scheme.Share q)))
            (Finset.mem_univ p))
    _ = (A.card : ℝ) * Finset.sup' Finset.univ Finset.univ_nonempty
          (fun p : P ↦ Real.log (Fintype.card (scheme.Share p))) := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- Optimal information rate $\rho^*(\Gamma) = \sup_{\Sigma} \rho(\Sigma)$ of an access
structure `Γ` (Definition 2.2). -/
@[expose] def optimalInfoRate (Γ : AccessStructure P) : ℝ :=
  sSup { r : ℝ | ∃ scheme : SecretSharingScheme Γ, scheme.infoRate = r }

/-- Definitional unfolding of `optimalInfoRate`. -/
lemma optimalInfoRate_def (Γ : AccessStructure P) :
    optimalInfoRate Γ =
      sSup { r : ℝ | ∃ scheme : SecretSharingScheme Γ, scheme.infoRate = r } := rfl

/-- An access structure `Γ` is ideal if it is realized by a secret sharing scheme with
information rate equal to `1` (Section 2.1). -/
@[expose] def IsIdeal (Γ : AccessStructure P) : Prop :=
  ∃ scheme : SecretSharingScheme Γ, scheme.infoRate = 1

/-- Definitional unfolding of `IsIdeal`. -/
lemma isIdeal_def (Γ : AccessStructure P) :
    IsIdeal Γ = ∃ scheme : SecretSharingScheme Γ, scheme.infoRate = 1 := rfl

/-- Characterization of `IsIdeal`. -/
@[simp, grind =]
lemma isIdeal_iff {Γ : AccessStructure P} :
    IsIdeal Γ ↔ ∃ scheme : SecretSharingScheme Γ, scheme.infoRate = 1 := Iff.rfl

/-- If every secret sharing scheme realizing `Γ` has information rate at most `c` (`0 ≤ c`), then
`optimalInfoRate Γ ≤ c`. -/
theorem optimalInfoRate_le {Γ : AccessStructure P} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ scheme : SecretSharingScheme Γ, scheme.infoRate ≤ c) :
    optimalInfoRate Γ ≤ c := by
  rw [optimalInfoRate_def]
  by_cases hne : ({ r : ℝ | ∃ scheme : SecretSharingScheme Γ, scheme.infoRate = r }).Nonempty
  · exact csSup_le hne fun _ ⟨scheme, hr⟩ ↦ hr ▸ h scheme
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact hc

/-- If every participant is essential in `Γ` on a nonempty set `P`, then `optimalInfoRate Γ ≤ 1`. -/
theorem optimalInfoRate_le_one [Nonempty P] {Γ : AccessStructure P}
    (hConn : ∀ p : P, Γ.IsEssential p) :
    optimalInfoRate Γ ≤ 1 := by
  rw [optimalInfoRate_def]
  by_cases hne : ({ r : ℝ | ∃ scheme : SecretSharingScheme Γ, scheme.infoRate = r }).Nonempty
  · exact csSup_le hne fun r ⟨scheme, hr⟩ ↦ hr ▸ (scheme.infoRate_pos_and_le_one hConn).2
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact zero_le_one

/-- Every ideal access structure on a nonempty participant set in which every participant is
essential has optimal information rate `1`. -/
theorem IsIdeal.optimalInfoRate_eq_one [Nonempty P] {Γ : AccessStructure P}
    (hConn : ∀ p : P, Γ.IsEssential p) (hId : IsIdeal Γ) :
    optimalInfoRate Γ = 1 := by
  apply le_antisymm (optimalInfoRate_le_one hConn)
  obtain ⟨scheme, hscheme⟩ := hId
  exact le_csSup ⟨1, fun r ⟨scheme', hr'⟩ ↦ hr' ▸ (scheme'.infoRate_pos_and_le_one hConn).2⟩
    ⟨scheme, hscheme⟩

end RateDefs

end SchemeDefinitions

/-! ### Vector Space Idealness, Shamir Realization, and Reduced Monotonicity (Section 3.2–3.3) -/

section VectorSpaceAndReduced

variable {P : Type*} [Fintype P] [DecidableEq P]

/-- A surjective linear map over a finite field pushes forward the uniform distribution on the
domain to the uniform distribution on the codomain. -/
private lemma map_uniformFintype_linearMap_surjective
    {K U V : Type*} [Field K]
    [AddCommGroup U] [Module K U] [Fintype U]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    [AddCommGroup V] [Module K V] [Fintype V]
    [MeasurableSpace V]
    (L : U →ₗ[K] V) (hSurj : Function.Surjective L) :
    (PMF.uniformFintype U).toMeasure.map L = (PMF.uniformFintype V).toMeasure := by
  classical
  have : Nonempty U := ⟨0⟩
  have : Nonempty V := ⟨0⟩
  let sec : V → U := fun v ↦ (hSurj v).choose
  have hsec : ∀ v : V, L (sec v) = v := fun v ↦ (hSurj v).choose_spec
  let kerFin : Finset U := Finset.univ.filter fun w : U ↦ L w = 0
  have hcard_mul : kerFin.card * Fintype.card V = Fintype.card U := by
    rw [← Finset.card_univ, ← Finset.card_product]
    refine Finset.card_bij (fun p _ ↦ p.1 + sec p.2) ?_ ?_ ?_
    · intro p _; exact Finset.mem_univ _
    · intro ⟨w₁, v₁⟩ hp₁ ⟨w₂, v₂⟩ hp₂ hEq
      have hw₁ : L w₁ = 0 := (Finset.mem_filter.mp (Finset.mem_product.mp hp₁).1).2
      have hw₂ : L w₂ = 0 := (Finset.mem_filter.mp (Finset.mem_product.mp hp₂).1).2
      have hv : v₁ = v₂ := by
        have hL := congrArg L hEq
        simpa [map_add, hw₁, hw₂, hsec] using hL
      subst hv
      ext1
      · exact add_right_cancel hEq
      · rfl
    · intro u _
      refine ⟨(u - sec (L u), L u), Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hsec]⟩, Finset.mem_univ _⟩, ?_⟩
      exact sub_add_cancel u (sec (L u))
  ext S hS
  rw [Measure.map_apply Measurable.of_discrete hS,
    (PMF.uniformFintype U).toMeasure_apply (Measurable.of_discrete hS),
    (PMF.uniformFintype V).toMeasure_apply hS, tsum_fintype, tsum_fintype]
  have hfiber : ∀ v : V, (Finset.univ.filter fun u : U ↦ L u = v).card = kerFin.card := by
    intro v
    refine (Finset.card_bij (s := kerFin) (t := Finset.univ.filter fun u : U ↦ L u = v)
      (fun w _ ↦ w + sec v) ?_ ?_ ?_).symm
    · intro w hw
      have hw0 : L w = 0 := (Finset.mem_filter.mp hw).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hw0, hsec]⟩
    · intro _ _ _ _ hEq; exact add_right_cancel hEq
    · intro u hu
      have huV : L u = v := (Finset.mem_filter.mp hu).2
      refine ⟨u - sec v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [huV, hsec]⟩,
        sub_add_cancel u (sec v)⟩
  have hU_ne : (Fintype.card U : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hV_ne : (Fintype.card V : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hU_top : (Fintype.card U : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  have hV_top : (Fintype.card V : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  have hcast : (kerFin.card : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞) = (Fintype.card U : ℝ≥0∞) := by
    exact_mod_cast hcard_mul
  have hstep : (kerFin.card : ℝ≥0∞) * (Fintype.card U : ℝ≥0∞)⁻¹ =
      (Fintype.card V : ℝ≥0∞)⁻¹ := by
    calc
      (kerFin.card : ℝ≥0∞) * (Fintype.card U : ℝ≥0∞)⁻¹
        = ((kerFin.card : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)) *
            (Fintype.card V : ℝ≥0∞)⁻¹ * (Fintype.card U : ℝ≥0∞)⁻¹ := by
          rw [mul_assoc (kerFin.card : ℝ≥0∞), ENNReal.mul_inv_cancel hV_ne hV_top, mul_one]
      _ = (Fintype.card U : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)⁻¹ * (Fintype.card U : ℝ≥0∞)⁻¹ := by
          rw [hcast]
      _ = (Fintype.card V : ℝ≥0∞)⁻¹ := by
          rw [mul_right_comm, ENNReal.mul_inv_cancel hU_ne hU_top, one_mul]
  have hlhs : (∑ u : U, (L ⁻¹' S).indicator (fun _ ↦ (Fintype.card U : ℝ≥0∞)⁻¹) u) =
      ∑ v : V, ∑ u ∈ Finset.univ.filter (fun u : U ↦ L u = v),
        (L ⁻¹' S).indicator (fun _ ↦ (Fintype.card U : ℝ≥0∞)⁻¹) u := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := L) (t := Finset.univ)
      (fun u _ ↦ Finset.mem_univ (L u))]
  have hpmfU : (⇑(PMF.uniformFintype U) : U → ℝ≥0∞) = fun _ ↦ (Fintype.card U : ℝ≥0∞)⁻¹ :=
    funext fun u ↦ PMF.uniformFintype_apply u
  have hpmfV : (⇑(PMF.uniformFintype V) : V → ℝ≥0∞) = fun _ ↦ (Fintype.card V : ℝ≥0∞)⁻¹ :=
    funext fun v ↦ PMF.uniformFintype_apply v
  rw [hpmfU, hpmfV, hlhs]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hv : v ∈ S
  · rw [Set.indicator_of_mem hv]
    have hsum : (∑ u ∈ Finset.univ.filter (fun u : U ↦ L u = v),
        (L ⁻¹' S).indicator (fun _ ↦ (Fintype.card U : ℝ≥0∞)⁻¹) u) =
        ∑ _u ∈ Finset.univ.filter (fun u : U ↦ L u = v), (Fintype.card U : ℝ≥0∞)⁻¹ := by
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have huv : L u = v := (Finset.mem_filter.mp hu).2
      exact Set.indicator_of_mem (by simpa [huv] using hv) _
    rw [hsum, Finset.sum_const, hfiber v, nsmul_eq_mul, hstep]
  · rw [Set.indicator_of_notMem hv]
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    have huv : L u = v := (Finset.mem_filter.mp hu).2
    exact Set.indicator_of_notMem (by simpa [huv] using hv) _

/-- **Theorem 3.2**: Every vector space access structure is ideal.
Given $f : P \cup \{D\} \to E \setminus \{0\}$ over a finite field $K$, sampling a random
linear functional $\varphi \in E^*$ with secret $\varphi(f(D))$ and shares $\varphi(f(p))$
realizes $\Gamma$ with information rate $1$. -/
theorem IsVectorSpaceAccessStructure.isIdeal [Nonempty P] {Γ : AccessStructure P}
    (hVS : IsVectorSpaceAccessStructure Γ) :
    IsIdeal Γ := by
  classical
  obtain ⟨K, hField, hFinK, E, hGrpE, hModE, f, hf_ne, hspan⟩ := hVS
  let : Field K := hField
  let : Fintype K := hFinK
  let : AddCommGroup E := hGrpE
  let : Module K E := hModE
  let E₀ : Submodule K E := Submodule.span K (Set.range f)
  have : FiniteDimensional K E₀ := FiniteDimensional.span_of_finite K (Set.finite_range f)
  have : Finite E₀ := Finite.of_equiv _ (Module.Free.chooseBasis K E₀).repr.toEquiv.symm
  let : Fintype E₀ := Fintype.ofFinite E₀
  let f₀ : Option P → E₀ := fun x ↦ ⟨f x, Submodule.subset_span ⟨x, rfl⟩⟩
  have hf₀_ne : ∀ x : Option P, f₀ x ≠ 0 := fun x h0 ↦ hf_ne x (congrArg Subtype.val h0)
  have hspan₀ : ∀ A : Finset P,
      A ∈ Γ ↔ f₀ none ∈ Submodule.span K (f₀ '' (some '' (A : Set P))) := by
    intro A
    rw [hspan A]
    have hmap : Submodule.map E₀.subtype (Submodule.span K (f₀ '' (some '' (A : Set P)))) =
        Submodule.span K (f '' (some '' (A : Set P))) := by
      rw [Submodule.map_span]; congr 1; ext v; simp [f₀]
    constructor
    · intro hv
      rw [← hmap, Submodule.mem_map] at hv
      obtain ⟨w, hw, hwv⟩ := hv
      rwa [← (Subtype.ext hwv : w = f₀ none)]
    · intro hv
      have hsub : f none ∈
          Submodule.map E₀.subtype (Submodule.span K (f₀ '' (some '' (A : Set P)))) :=
        Submodule.mem_map.mpr ⟨f₀ none, hv, rfl⟩
      rwa [hmap] at hsub
  let Dual := Module.Dual K E₀
  have : Finite Dual := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  let : Fintype Dual := Fintype.ofFinite Dual
  let : MeasurableSpace Dual := ⊤
  have : MeasurableSingletonClass Dual := ⟨fun _ ↦ trivial⟩
  let : MeasurableSpace K := ⊤
  have : MeasurableSingletonClass K := ⟨fun _ ↦ trivial⟩
  have : Nonempty Dual := ⟨0⟩
  have : Nonempty K := ⟨0⟩
  let ev₀ : Dual →ₗ[K] K :=
    { toFun := fun φ ↦ φ (f₀ none)
      map_add' := fun φ ψ ↦ LinearMap.add_apply φ ψ (f₀ none)
      map_smul' := fun c φ ↦ LinearMap.smul_apply c φ (f₀ none) }
  have hev₀_surj : Function.Surjective ev₀ := by
    have hex : ∃ φ : Dual, φ (f₀ none) ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hf₀_ne none ((Module.forall_dual_apply_eq_zero_iff K (f₀ none)).mp hall)
    obtain ⟨φ₁, hφ₁⟩ := hex
    intro c
    refine ⟨(c * (φ₁ (f₀ none))⁻¹) • φ₁, ?_⟩
    rw [ev₀.map_smul, smul_eq_mul]
    change (c * (φ₁ (f₀ none))⁻¹) * φ₁ (f₀ none) = c
    rw [mul_assoc, inv_mul_cancel₀ hφ₁, mul_one]
  let scheme : SecretSharingScheme Γ :=
    { Ω := Dual
      prob := (PMF.uniformFintype Dual).toMeasure
      Secret := K
      two_le_card_secret := Fintype.one_lt_card
      secretRV := ev₀
      uniform_secret := map_uniformFintype_linearMap_surjective ev₀ hev₀_surj
      Share := fun _ ↦ K
      shareRV := fun p φ ↦ φ (f₀ (some p))
      correct := by
        intro A hA
        have hmem := (hspan₀ A).mp hA
        rw [Finsupp.mem_span_image_iff_linearCombination] at hmem
        obtain ⟨l, hl_supp, hl_eq⟩ := hmem
        let recon : (∀ p : A, K) → K := fun shares ↦ ∑ p : A, l (some p.1) * shares p
        have hcomp : (ev₀ : Dual → K) = recon ∘ (fun φ (p : A) ↦ φ (f₀ (some p.1))) := by
          ext φ
          simp only [ev₀, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply, recon]
          rw [← hl_eq, Finsupp.linearCombination_apply, Finsupp.sum]
          have hsub_supp : l.support ⊆ (A.image some : Finset (Option P)) := by
            intro x hx
            have hx' := hl_supp hx
            simp only [Set.mem_image, Finset.mem_coe, Finset.mem_image] at hx' ⊢
            exact hx'
          rw [Finset.sum_subset hsub_supp (fun x _ hx_not ↦ by
            simp [Finsupp.notMem_support_iff.mp hx_not])]
          rw [Finset.sum_image (fun a _ b _ h ↦ Option.some.inj h), ← Finset.sum_coe_sort]
          simp only [map_sum, map_smul, smul_eq_mul]
        rw [hcomp]
        exact condEntropyRVReal_comp_self (g := recon) Measurable.of_discrete
          AEMeasurable.of_discrete
      secret_indep := by
        intro B hB
        have hnotMem : f₀ none ∉ Submodule.span K (f₀ '' (some '' (B : Set P))) :=
          fun hm ↦ hB ((hspan₀ B).mpr hm)
        let W : Subspace K E₀ := Submodule.span K (f₀ '' (some '' (B : Set P)))
        have hex : ∃ φ₀ : Dual, φ₀ ∈ W.dualAnnihilator ∧ φ₀ (f₀ none) ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hnotMem ((W.forall_mem_dualAnnihilator_apply_eq_zero_iff (f₀ none)).mp hall)
        obtain ⟨φ₁, hφ₁W, hφ₁_ne⟩ := hex
        let φ₀ : Dual := (φ₁ (f₀ none))⁻¹ • φ₁
        have hφ₀_one : φ₀ (f₀ none) = 1 := by
          dsimp only [φ₀]; rw [LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hφ₁_ne]
        have hφ₀_zero : ∀ p ∈ B, φ₀ (f₀ (some p)) = 0 := by
          intro p hpB
          dsimp only [φ₀]
          have hmemW : f₀ (some p) ∈ W :=
            Submodule.subset_span ⟨some p, ⟨p, Finset.mem_coe.mpr hpB, rfl⟩, rfl⟩
          rw [LinearMap.smul_apply, smul_eq_mul,
            ((Submodule.mem_dualAnnihilator φ₁).mp hφ₁W) _ hmemW, mul_zero]
        let jointL : Dual →ₗ[K] K × (∀ _ : B, K) :=
          { toFun := fun φ ↦ (ev₀ φ, fun p ↦ φ (f₀ (some p.1)))
            map_add' := fun φ ψ ↦ by
              ext
              · exact LinearMap.add_apply φ ψ (f₀ none)
              · exact LinearMap.add_apply φ ψ (f₀ (some _))
            map_smul' := fun c φ ↦ by
              ext
              · exact LinearMap.smul_apply c φ (f₀ none)
              · exact LinearMap.smul_apply c φ (f₀ (some _)) }
        let shareL : Dual →ₗ[K] (∀ _ : B, K) :=
          { toFun := fun φ p ↦ φ (f₀ (some p.1))
            map_add' := fun φ ψ ↦ funext fun p ↦ LinearMap.add_apply φ ψ (f₀ (some p.1))
            map_smul' := fun c φ ↦ funext fun p ↦ LinearMap.smul_apply c φ (f₀ (some p.1)) }
        have hjoint_eq : ∀ (s : K) (y : ∀ _ : B, K),
            (PMF.uniformFintype Dual).toMeasure.map jointL {(s, y)} =
              ((PMF.uniformFintype Dual).toMeasure.map ev₀ {s}) *
                ((PMF.uniformFintype Dual).toMeasure.map shareL {y}) := by
          intro s y
          rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),
            Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),
            Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),
            (PMF.uniformFintype Dual).toMeasure_apply
              (Measurable.of_discrete (measurableSet_singleton _)),
            (PMF.uniformFintype Dual).toMeasure_apply
              (Measurable.of_discrete (measurableSet_singleton _)),
            (PMF.uniformFintype Dual).toMeasure_apply
              (Measurable.of_discrete (measurableSet_singleton _))]
          have hcard_share : (Finset.univ.filter fun φ : Dual ↦ shareL φ = y).card =
              Fintype.card K *
                (Finset.univ.filter fun φ : Dual ↦ jointL φ = (s, y)).card := by
            rw [← Finset.card_univ (α := K), ← Finset.card_product]
            refine Finset.card_bij
              (fun φ _ ↦ (ev₀ φ - s, φ - (ev₀ φ - s) • φ₀)) ?_ ?_ ?_
            · intro φ hφ
              have hsh : shareL φ = y := (Finset.mem_filter.mp hφ).2
              rw [Finset.mem_product, Finset.mem_filter]
              refine ⟨Finset.mem_univ _, Finset.mem_univ _, Prod.ext ?_ ?_⟩
              · have hev₀_one : ev₀ φ₀ = 1 := hφ₀_one
                change ev₀ φ - (ev₀ φ - s) * ev₀ φ₀ = s
                rw [hev₀_one, mul_one, sub_sub_cancel]
              · ext p
                have hp : φ (f₀ (some ↑p)) = y p := congrFun hsh p
                change φ (f₀ (some ↑p)) - (ev₀ φ - s) * φ₀ (f₀ (some ↑p)) = y p
                rw [hφ₀_zero p.1 p.2, mul_zero, sub_zero]
                exact hp
            · intro φ₁ _ φ₂ _ hEq
              have hd : ev₀ φ₁ - s = ev₀ φ₂ - s := congrArg Prod.fst hEq
              have hψ : φ₁ - (ev₀ φ₁ - s) • φ₀ = φ₂ - (ev₀ φ₂ - s) • φ₀ :=
                congrArg Prod.snd hEq
              rw [hd] at hψ
              exact sub_left_inj.mp hψ
            · intro b hmem
              rcases b with ⟨d, ψ⟩
              rw [Finset.mem_product, Finset.mem_filter] at hmem
              have hj : jointL ψ = (s, y) := hmem.2.2
              have hev : ev₀ ψ = s := congrArg Prod.fst hj
              refine ⟨ψ + d • φ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
              · ext p
                have hp : ψ (f₀ (some ↑p)) = y p := congrFun (congrArg Prod.snd hj) p
                change ψ (f₀ (some ↑p)) + d * φ₀ (f₀ (some ↑p)) = y p
                rw [hφ₀_zero p.1 p.2, mul_zero, add_zero]
                exact hp
              · have hd_eq : ev₀ (ψ + d • φ₀) - s = d := by
                  have hev₀_one : ev₀ φ₀ = 1 := hφ₀_one
                  change ev₀ ψ + d * ev₀ φ₀ - s = d
                  rw [hev, hev₀_one, mul_one, add_sub_cancel_left]
                exact Prod.ext hd_eq (by rw [hd_eq, add_sub_cancel_right])
          have hcard_ev : (Finset.univ.filter fun φ : Dual ↦ ev₀ φ = s).card * Fintype.card K =
              Fintype.card Dual := by
            have hev_map := map_uniformFintype_linearMap_surjective ev₀ hev₀_surj
            have h1 := congrArg (fun μ : Measure K ↦ μ {s}) hev_map
            rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton s),
              (PMF.uniformFintype Dual).toMeasure_apply
                (Measurable.of_discrete (measurableSet_singleton s)),
              (PMF.uniformFintype K).toMeasure_apply (measurableSet_singleton s),
              tsum_fintype, tsum_fintype] at h1
            simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff,
              ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
              PMF.uniformFintype_apply] at h1
            have hcard_s : (Finset.univ.filter fun a : K ↦ a = s).card = 1 :=
              Finset.card_eq_one.mpr ⟨s, by ext a; simp⟩
            rw [hcard_s, Nat.cast_one, one_mul] at h1
            have hD_ne : (Fintype.card Dual : ℝ≥0∞) ≠ 0 :=
              Nat.cast_ne_zero.mpr Fintype.card_ne_zero
            have hD_top : (Fintype.card Dual : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
            have hV_ne : (Fintype.card K : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
            have hV_top : (Fintype.card K : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
            have hmul : ((Finset.univ.filter fun φ : Dual ↦ ev₀ φ = s).card : ℝ≥0∞) *
                (Fintype.card K : ℝ≥0∞) = (Fintype.card Dual : ℝ≥0∞) := by
              calc
                ((Finset.univ.filter fun φ : Dual ↦ ev₀ φ = s).card : ℝ≥0∞) *
                    (Fintype.card K : ℝ≥0∞)
                  = ((Finset.univ.filter fun φ : Dual ↦ ev₀ φ = s).card : ℝ≥0∞) *
                      ((Fintype.card Dual : ℝ≥0∞)⁻¹ * (Fintype.card Dual : ℝ≥0∞)) *
                      (Fintype.card K : ℝ≥0∞) := by
                    rw [ENNReal.inv_mul_cancel hD_ne hD_top, mul_one]
                _ = (((Finset.univ.filter fun φ : Dual ↦ ev₀ φ = s).card : ℝ≥0∞) *
                      (Fintype.card Dual : ℝ≥0∞)⁻¹) * (Fintype.card Dual : ℝ≥0∞) *
                      (Fintype.card K : ℝ≥0∞) := by ring
                _ = (Fintype.card K : ℝ≥0∞)⁻¹ * (Fintype.card Dual : ℝ≥0∞) *
                      (Fintype.card K : ℝ≥0∞) := by rw [h1]
                _ = (Fintype.card Dual : ℝ≥0∞) := by
                    rw [mul_right_comm, ENNReal.inv_mul_cancel hV_ne hV_top, one_mul]
            exact_mod_cast hmul
          rw [tsum_fintype, tsum_fintype, tsum_fintype]
          simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff,
            ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard_share,
            PMF.uniformFintype_apply]
          push_cast
          have hD_ne : (Fintype.card Dual : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
          have hD_top : (Fintype.card Dual : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
          have hcast_ev : ((Finset.univ.filter fun φ : Dual ↦ ev₀ φ = s).card : ℝ≥0∞) *
              (Fintype.card K : ℝ≥0∞) = (Fintype.card Dual : ℝ≥0∞) := by exact_mod_cast hcard_ev
          calc
            ((Finset.univ.filter fun φ : Dual ↦ jointL φ = (s, y)).card : ℝ≥0∞) *
                (Fintype.card Dual : ℝ≥0∞)⁻¹
              = (Fintype.card Dual : ℝ≥0∞) * (Fintype.card Dual : ℝ≥0∞)⁻¹ *
                  (((Finset.univ.filter fun φ : Dual ↦ jointL φ = (s, y)).card : ℝ≥0∞) *
                    (Fintype.card Dual : ℝ≥0∞)⁻¹) := by
                rw [ENNReal.mul_inv_cancel hD_ne hD_top, one_mul]
            _ = (((Finset.univ.filter fun φ : Dual ↦ ev₀ φ = s).card : ℝ≥0∞) *
                  (Fintype.card K : ℝ≥0∞)) * (Fintype.card Dual : ℝ≥0∞)⁻¹ *
                  (((Finset.univ.filter fun φ : Dual ↦ jointL φ = (s, y)).card : ℝ≥0∞) *
                    (Fintype.card Dual : ℝ≥0∞)⁻¹) := by rw [hcast_ev]
            _ = (((Finset.univ.filter fun φ : Dual ↦ ev₀ φ = s).card : ℝ≥0∞) *
                  (Fintype.card Dual : ℝ≥0∞)⁻¹) *
                  (((Fintype.card K : ℝ≥0∞) *
                    ((Finset.univ.filter fun φ : Dual ↦ jointL φ = (s, y)).card : ℝ≥0∞)) *
                    (Fintype.card Dual : ℝ≥0∞)⁻¹) := by ring
        rw [condEntropyRVReal_eq_shannonEntropyRVReal_iff AEMeasurable.of_discrete
          AEMeasurable.of_discrete,
          ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map AEMeasurable.of_discrete
            AEMeasurable.of_discrete]
        refine Measure.ext_of_singleton fun p : K × (∀ _ : B, K) ↦ ?_
        rcases p with ⟨s, y⟩
        change (Measure.map jointL (PMF.uniformFintype Dual).toMeasure) {(s, y)} =
          ((Measure.map ev₀ (PMF.uniformFintype Dual).toMeasure).prod
            (Measure.map shareL (PMF.uniformFintype Dual).toMeasure)) {(s, y)}
        conv_rhs => rw [← Set.singleton_prod_singleton]
        rw [Measure.prod_prod]
        exact hjoint_eq s y }
  refine ⟨scheme, ?_⟩
  simp only [SecretSharingScheme.infoRate, dite_eq_left ‹Nonempty P›, scheme]
  have hsup : Finset.sup' Finset.univ Finset.univ_nonempty
      (fun _ : P ↦ Real.log (Fintype.card K)) = Real.log (Fintype.card K) := by
    apply le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl)
    obtain ⟨p₀⟩ := ‹Nonempty P›
    exact Finset.le_sup' (fun _ : P ↦ Real.log (Fintype.card K)) (Finset.mem_univ p₀)
  rw [hsup]
  have hpos : 0 < Real.log (Fintype.card K) :=
    Real.log_pos (by exact_mod_cast (Fintype.one_lt_card (α := K)))
  exact div_self hpos.ne'

end VectorSpaceAndReduced

section ThresholdVectorSpace

/-- **Shamir's realization (Section 3.2)**: Every $(k, n)$-threshold access structure with
$1 \le k \le |P|$ is a vector space access structure (via Vandermonde evaluation over a prime
field $\mathbb{F}_q$ with $q > |P|$). -/
theorem threshold_isVectorSpaceAccessStructure {k : ℕ} (hk : 1 ≤ k)
    (P : Type*) [Fintype P] (hkn : k ≤ Fintype.card P) :
    IsVectorSpaceAccessStructure (AccessStructure.threshold P k) := by
  classical
  let hex_prime := Nat.exists_infinite_primes (Fintype.card P + 1)
  let q : ℕ := hex_prime.choose
  have hq_gt : Fintype.card P + 1 ≤ q := hex_prime.choose_spec.1
  have hq_prime : Nat.Prime q := hex_prime.choose_spec.2
  have : Fact (Nat.Prime q) := ⟨hq_prime⟩
  have hP_lt_q : Fintype.card P < q := by omega
  let α : P → ZMod q := fun p ↦ ((Fintype.equivFin P p).val + 1 : ℕ)
  have hα_inj : Function.Injective α := by
    intro p₁ p₂ hEq
    have h1 : (((Fintype.equivFin P p₁).val + 1 : ℕ) : ZMod q).val =
        (((Fintype.equivFin P p₂).val + 1 : ℕ) : ZMod q).val := congrArg ZMod.val hEq
    rw [ZMod.val_natCast_of_lt (by have := (Fintype.equivFin P p₁).isLt; omega),
      ZMod.val_natCast_of_lt (by have := (Fintype.equivFin P p₂).isLt; omega)] at h1
    exact (Fintype.equivFin P).injective (Fin.ext (by omega))
  have hα_ne_zero : ∀ p : P, α p ≠ 0 := by
    intro p h0
    have h1 : (((Fintype.equivFin P p).val + 1 : ℕ) : ZMod q).val = (0 : ZMod q).val :=
      congrArg ZMod.val h0
    rw [ZMod.val_natCast_of_lt (by have := (Fintype.equivFin P p).isLt; omega),
      ZMod.val_zero] at h1
    omega
  let f : Option P → (Fin k → ZMod q)
    | none => fun j ↦ if j.val = 0 then 1 else 0
    | some p => fun j ↦ (α p) ^ j.val
  refine ⟨ZMod q, inferInstance, inferInstance, Fin k → ZMod q, inferInstance, inferInstance,
    f, ?_, ?_⟩
  · rintro (_ | p) h0
    · have := congrFun h0 ⟨0, by omega⟩; simp [f] at this
    · have := congrFun h0 ⟨0, by omega⟩; simp [f] at this
  · intro A
    rw [AccessStructure.mem_threshold]
    constructor
    · intro hkA
      obtain ⟨U, hUA, hUcard⟩ := Finset.exists_subset_card_eq hkA
      let eU : Fin k ≃ U := (Fintype.equivFinOfCardEq (by simpa using hUcard)).symm
      let v : Fin k → ZMod q := fun i ↦ α (eU i).1
      have hv_inj : Function.Injective v := fun i₁ i₂ h ↦
        eU.injective (Subtype.ext (hα_inj h))
      let M : Matrix (Fin k) (Fin k) (ZMod q) := Matrix.vandermonde v
      have hdet : M.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hv_inj
      let e₀ : Fin k → ZMod q := f none
      let c : Fin k → ZMod q := M⁻¹.transpose.mulVec e₀
      have hMc : M.transpose.mulVec c = e₀ := by
        have hinv : M⁻¹ * M = (1 : Matrix (Fin k) (Fin k) (ZMod q)) :=
          Matrix.nonsing_inv_mul M hdet.isUnit
        simp only [c, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hinv, Matrix.transpose_one,
          Matrix.one_mulVec]
      have hcomb : f none = ∑ i : Fin k, c i • f (some (eU i).1) := by
        ext j
        have hj := congrFun hMc j
        dsimp only [e₀] at hj
        rw [← hj]
        simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, M, Matrix.vandermonde_apply, f, v]
        exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      rw [hcomb]
      refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact ⟨some (eU i).1, ⟨(eU i).1, Finset.mem_coe.mpr (hUA (eU i).2), rfl⟩, rfl⟩
    · intro hmem
      by_contra hlt
      push Not at hlt
      obtain ⟨B, hAB, hBcard⟩ := Finset.exists_superset_card_eq
        (by omega : A.card ≤ k - 1) (by omega : k - 1 ≤ Fintype.card P)
      let eB : Fin (k - 1) ≃ B := (Fintype.equivFinOfCardEq (by simpa using hBcard)).symm
      let w : Fin k → ZMod q := fun r ↦
        if hr : r.val = 0 then 0 else α (eB ⟨r.val - 1, by omega⟩).1
      have hw_inj : Function.Injective w := by
        intro r₁ r₂ h
        by_cases hr₁ : r₁.val = 0 <;> by_cases hr₂ : r₂.val = 0
        · exact Fin.ext (by omega)
        · dsimp only [w] at h
          rw [dite_eq_left hr₁, dite_eq_right hr₂] at h
          exact absurd h.symm (hα_ne_zero _)
        · dsimp only [w] at h
          rw [dite_eq_right hr₁, dite_eq_left hr₂] at h
          exact absurd h (hα_ne_zero _)
        · dsimp only [w] at h
          rw [dite_eq_right hr₁, dite_eq_right hr₂] at h
          have hfin := congrArg Fin.val (eB.injective (Subtype.ext (hα_inj h)))
          exact Fin.ext (by simp at hfin; omega)
      let W : Matrix (Fin k) (Fin k) (ZMod q) := Matrix.vandermonde w
      have hW_det : W.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hw_inj
      have hW_linInd : LinearIndependent (ZMod q) W :=
        Matrix.linearIndependent_rows_of_det_ne_zero hW_det
      have hW0 : W ⟨0, by omega⟩ = f none := by
        ext j
        simp only [W, Matrix.vandermonde_apply, w, ↓reduceDIte, f]
        rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
        · rw [ite_eq_left hj0, hj0, pow_zero]
        · rw [ite_eq_right hjpos.ne', zero_pow hjpos.ne']
      have hWi : ∀ i : Fin (k - 1), W ⟨i.val + 1, by omega⟩ = f (some (eB i).1) := by
        intro i; ext j; simp [W, Matrix.vandermonde_apply, w, f]
      have hmemB : f none ∈ Submodule.span (ZMod q) (f '' (some '' (B : Set P))) :=
        Submodule.span_mono (Set.image_mono (Set.image_mono (Finset.coe_subset.mpr hAB))) hmem
      have hsub_span : Submodule.span (ZMod q) (f '' (some '' (B : Set P))) ≤
          Submodule.span (ZMod q) (Set.range fun i : Fin (k - 1) ↦ W ⟨i.val + 1, by omega⟩) := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨_, ⟨p, hpB, rfl⟩, rfl⟩
        refine Submodule.subset_span ⟨eB.symm ⟨p, Finset.mem_coe.mp hpB⟩, ?_⟩
        dsimp only
        rw [hWi, Equiv.apply_symm_apply]
      have hW0_in : W ⟨0, by omega⟩ ∈
          Submodule.span (ZMod q) (Set.range fun i : Fin (k - 1) ↦ W ⟨i.val + 1, by omega⟩) := by
        rw [hW0]; exact hsub_span hmemB
      have hnot_in := hW_linInd.notMem_span_image (x := ⟨0, by omega⟩)
        (s := Finset.univ.image fun i : Fin (k - 1) ↦ (⟨i.val + 1, by omega⟩ : Fin k))
        (by simp)
      have himg : (W '' ↑(Finset.univ.image fun i : Fin (k - 1) ↦
          (⟨i.val + 1, by omega⟩ : Fin k))) =
          Set.range (fun i : Fin (k - 1) ↦ W ⟨i.val + 1, by omega⟩) := by
        ext y
        simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
        exact ⟨fun ⟨_, ⟨i, hi⟩, hy⟩ ↦ ⟨i, by subst hi; exact hy⟩,
          fun ⟨i, hy⟩ ↦ ⟨_, ⟨i, rfl⟩, hy⟩⟩
      rw [himg] at hnot_in
      exact hnot_in hW0_in

/-- Every $(k, n)$-threshold access structure with $1 \le k \le |P|$ is ideal. -/
theorem threshold_isIdeal {k : ℕ} (hk : 1 ≤ k)
    (P : Type*) [Fintype P] [DecidableEq P] (hkn : k ≤ Fintype.card P) :
    IsIdeal (AccessStructure.threshold P k) := by
  have : Nonempty P := Fintype.card_pos_iff.mp (by omega)
  exact IsVectorSpaceAccessStructure.isIdeal
    (threshold_isVectorSpaceAccessStructure hk P hkn)

end ThresholdVectorSpace

section ReducedMonotonicity

variable {P : Type*} [Fintype P] [DecidableEq P]

private def pullBackReducedScheme {Γ : AccessStructure P}
    [DecidableEq (Quotient (participantSetoid Γ))]
    (scheme : SecretSharingScheme Γ) :
    SecretSharingScheme (reducedAccessStructure Γ) :=
  let choosePre (Q : Finset (Quotient (participantSetoid Γ)))
      (p : Q.image Quotient.out) : Q :=
    ⟨(Finset.mem_image.mp p.2).choose, (Finset.mem_image.mp p.2).choose_spec.1⟩
  have hchoosePre : ∀ (Q : Finset (Quotient (participantSetoid Γ)))
      (p : Q.image Quotient.out), (choosePre Q p).1.out = p.1 :=
    fun Q p ↦ (Finset.mem_image.mp p.2).choose_spec.2
  { Ω := scheme.Ω
    prob := scheme.prob
    Secret := scheme.Secret
    two_le_card_secret := scheme.two_le_card_secret
    secretRV := scheme.secretRV
    uniform_secret := scheme.uniform_secret
    Share := fun q ↦ scheme.Share q.out
    shareRV := fun q ↦ scheme.shareRV q.out
    correct := by
      intro Q hQ
      have hS_img : (Q.image Quotient.out).image (Quotient.mk (participantSetoid Γ)) = Q := by
        ext q
        simp only [Finset.mem_image]
        exact ⟨fun ⟨_, ⟨r, hrQ, rfl⟩, hr⟩ ↦ by simpa [← hr, Quotient.out_eq] using hrQ,
          fun hqQ ↦ ⟨q.out, ⟨q, hqQ, rfl⟩, Quotient.out_eq q⟩⟩
      have hS_qual : Q.image Quotient.out ∈ Γ := by
        rw [← image_mk_mem_reducedAccessStructure_iff Γ, hS_img]
        exact hQ
      apply le_antisymm _ (condEntropyRVReal_nonneg _ _ _)
      rw [← scheme.correct (Q.image Quotient.out) hS_qual]
      let proj : (∀ q : Q, scheme.Share q.1.out) →
          ∀ p : Q.image Quotient.out, scheme.Share p.1 :=
        fun s p ↦ hchoosePre Q p ▸ s (choosePre Q p)
      have hrv_eq : ∀ {x y : P} (h : x = y) (ω : scheme.Ω),
          scheme.shareRV y ω = h ▸ scheme.shareRV x ω := by
        rintro x _ rfl _; rfl
      have hcomp : (fun ω (p : Q.image Quotient.out) ↦ scheme.shareRV p.1 ω) =
          proj ∘ (fun ω (q : Q) ↦ scheme.shareRV q.1.out ω) := by
        ext ω p; exact hrv_eq (hchoosePre Q p) ω
      rw [hcomp]
      exact condEntropyRVReal_le_comp_right (h := proj) AEMeasurable.of_discrete
        AEMeasurable.of_discrete Measurable.of_discrete
    secret_indep := by
      intro Q hQ
      have hS_img : (Q.image Quotient.out).image (Quotient.mk (participantSetoid Γ)) = Q := by
        ext q
        simp only [Finset.mem_image]
        exact ⟨fun ⟨_, ⟨r, hrQ, rfl⟩, hr⟩ ↦ by simpa [← hr, Quotient.out_eq] using hrQ,
          fun hqQ ↦ ⟨q.out, ⟨q, hqQ, rfl⟩, Quotient.out_eq q⟩⟩
      have hS_unqual : Q.image Quotient.out ∉ Γ := fun hq ↦
        hQ (by rwa [← image_mk_mem_reducedAccessStructure_iff Γ, hS_img] at hq)
      apply le_antisymm (condEntropyRVReal_le_shannonEntropyRVReal
        AEMeasurable.of_discrete AEMeasurable.of_discrete)
      rw [← scheme.secret_indep (Q.image Quotient.out) hS_unqual]
      let proj : (∀ p : Q.image Quotient.out, scheme.Share p.1) →
          ∀ q : Q, scheme.Share q.1.out :=
        fun s q ↦ s ⟨q.1.out, Finset.mem_image_of_mem _ q.2⟩
      have hcomp : (fun ω (q : Q) ↦ scheme.shareRV q.1.out ω) =
          proj ∘ (fun ω (p : Q.image Quotient.out) ↦ scheme.shareRV p.1 ω) := rfl
      rw [hcomp]
      exact condEntropyRVReal_le_comp_right (h := proj) AEMeasurable.of_discrete
        AEMeasurable.of_discrete Measurable.of_discrete }

private lemma infoRate_le_pullBackReducedScheme [Nonempty P] {Γ : AccessStructure P}
    (hConn : ∀ p : P, Γ.IsEssential p)
    [Fintype (Quotient (participantSetoid Γ))] [DecidableEq (Quotient (participantSetoid Γ))]
    (scheme : SecretSharingScheme Γ) :
    scheme.infoRate ≤ (pullBackReducedScheme scheme).infoRate := by
  classical
  have : Nonempty (Quotient (participantSetoid Γ)) :=
    Nonempty.map (Quotient.mk (participantSetoid Γ)) ‹Nonempty P›
  simp only [SecretSharingScheme.infoRate, dite_eq_left ‹Nonempty P›,
    dite_eq_left ‹Nonempty (Quotient (participantSetoid Γ))›, pullBackReducedScheme]
  have hsup_le : Finset.sup' Finset.univ Finset.univ_nonempty
        (fun q : Quotient (participantSetoid Γ) ↦ Real.log (Fintype.card (scheme.Share q.out))) ≤
      Finset.sup' Finset.univ Finset.univ_nonempty
        (fun p : P ↦ Real.log (Fintype.card (scheme.Share p))) :=
    Finset.sup'_le _ _ fun q _ ↦
      Finset.le_sup' (fun p : P ↦ Real.log (Fintype.card (scheme.Share p)))
        (Finset.mem_univ q.out)
  obtain ⟨q₀⟩ := ‹Nonempty (Quotient (participantSetoid Γ))›
  obtain ⟨M₀, hM₀, hq₀M₀⟩ := (isEssential_iff_exists_minimalAuthorized Γ q₀.out).mp (hConn q₀.out)
  have hden_pos : 0 < Finset.sup' Finset.univ Finset.univ_nonempty
      (fun q : Quotient (participantSetoid Γ) ↦ Real.log (Fintype.card (scheme.Share q.out))) :=
    lt_of_lt_of_le scheme.log_card_secret_pos
      ((scheme.log_card_secret_le_log_card_share hM₀ hq₀M₀).trans
        (Finset.le_sup' (fun q : Quotient (participantSetoid Γ) ↦
          Real.log (Fintype.card (scheme.Share q.out))) (Finset.mem_univ q₀)))
  exact div_le_div_of_nonneg_left scheme.log_card_secret_pos.le hden_pos hsup_le

/-- **Section 3.3**: The optimal information rate of the reduced access structure $\Gamma_\sim$
is at least that of $\Gamma$: $\rho^*(\Gamma) \le \rho^*(\Gamma_\sim)$. -/
theorem optimalInfoRate_le_reducedAccessStructure [Nonempty P] {Γ : AccessStructure P}
    (hConn : ∀ p : P, Γ.IsEssential p)
    [Fintype (Quotient (participantSetoid Γ))] [DecidableEq (Quotient (participantSetoid Γ))] :
    optimalInfoRate Γ ≤ optimalInfoRate (reducedAccessStructure Γ) := by
  have : Nonempty (Quotient (participantSetoid Γ)) :=
    Nonempty.map (Quotient.mk (participantSetoid Γ)) ‹Nonempty P›
  have hConn_red := forall_isEssential_reducedAccessStructure hConn
  have hbdd_red : BddAbove { r : ℝ |
      ∃ scheme : SecretSharingScheme (reducedAccessStructure Γ), scheme.infoRate = r } :=
    ⟨1, fun r ⟨scheme, hr⟩ ↦ hr ▸ (SecretSharingScheme.infoRate_pos_and_le_one scheme hConn_red).2⟩
  rw [optimalInfoRate_def, optimalInfoRate_def]
  by_cases hne : ({ r : ℝ | ∃ scheme : SecretSharingScheme Γ, scheme.infoRate = r }).Nonempty
  · refine csSup_le hne fun r ⟨scheme, hr⟩ ↦ ?_
    rw [← hr]
    exact (infoRate_le_pullBackReducedScheme hConn scheme).trans
      (le_csSup hbdd_red ⟨pullBackReducedScheme scheme, rfl⟩)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    by_cases hne' : ({ r : ℝ |
        ∃ scheme : SecretSharingScheme (reducedAccessStructure Γ), scheme.infoRate = r }).Nonempty
    · obtain ⟨r', scheme', rfl⟩ := hne'
      exact (SecretSharingScheme.infoRate_pos_and_le_one scheme' hConn_red).1.le.trans
        (le_csSup hbdd_red ⟨scheme', rfl⟩)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne', Real.sSup_empty]

/-- If `Γ` is ideal with every participant essential, then `reducedAccessStructure Γ` is also ideal
(Section 3.3). -/
theorem IsIdeal.reducedAccessStructure [Nonempty P] {Γ : AccessStructure P}
    (hConn : ∀ p : P, Γ.IsEssential p) (hId : IsIdeal Γ)
    [Fintype (Quotient (participantSetoid Γ))] [DecidableEq (Quotient (participantSetoid Γ))] :
    IsIdeal (reducedAccessStructure Γ) := by
  have : Nonempty (Quotient (participantSetoid Γ)) :=
    Nonempty.map (Quotient.mk (participantSetoid Γ)) ‹Nonempty P›
  have hConn_red := forall_isEssential_reducedAccessStructure hConn
  obtain ⟨scheme, hscheme⟩ := hId
  refine ⟨pullBackReducedScheme scheme,
    le_antisymm (SecretSharingScheme.infoRate_pos_and_le_one _ hConn_red).2 ?_⟩
  rw [← hscheme]
  exact infoRate_le_pullBackReducedScheme hConn scheme

end ReducedMonotonicity

end Papers.arxiv_2309_07479
