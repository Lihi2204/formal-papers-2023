module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wilfred Salmon, Sergii Strelchuk, Tom Gur,
   "Provable Advantage in Quantum PAC Learning", arXiv:2309.10887,
   https://arxiv.org/abs/2309.10887. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_10887.Defs
public import Cslib.MachineLearning.PACLearning.VCDimension
public import CslibFrontier.MachineLearning.PACLearning.EpsilonNet
public import CslibFrontier.Probability.Product
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Event
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conditioned Finite Distributions and Rejection-Sampling ε-Nets

Auxiliary probability and VC-theory lemmas supporting the unconditional ideal equivalence-query
learner `BoostEQ` (`IdealEquivalenceLearner.lean`):

- `condPMF`: conditioning a finite `PMF` on a non-null event `E`, with iterated conditioning
  (`condPMF_condPMF`) and classifier distance (`condPMF_classifierDist`).
- `pi_not_epsNet_le`: finite-PMF specialization of the `CslibFrontier` VC ε-net theorem.
- `pi_firstHits_bad_le`: exact finite-partition rejection-sampling conditioning lemma showing that
  the first `m` hits of `M` i.i.d. draws from `μ` inside `E` are stochastically dominated in bad
  probability by `m` i.i.d. draws from `condPMF μ E hE`.
- `pi_card_hitIndices_lt_le`: Hoeffding lower tail for hit counts when `μ(E) ≥ 1/2`.
-/

public section

namespace Papers.arxiv_2309_10887

open scoped ENNReal
open Finset Cslib.Probability.PMF Cslib.MachineLearning.PACLearning

section RejectionSampling

variable {X : Type*} [Fintype X]

/-- Condition a finite PMF `μ` on a non-null event `E`. -/
noncomputable def condPMF (μ : PMF X) (E : Set X) (hE : μ.toOuterMeasure E ≠ 0) : PMF X := by
  classical
  exact PMF.ofFintype
    (fun x => if x ∈ E then μ x / μ.toOuterMeasure E else 0)
    (by
      simp_rw [div_eq_mul_inv]
      have hite : ∀ x : X,
          (if x ∈ E then μ x * (μ.toOuterMeasure E)⁻¹ else 0) =
            (if x ∈ E then μ x else 0) * (μ.toOuterMeasure E)⁻¹ := by
        intro x; by_cases hx : x ∈ E <;> simp [hx]
      simp_rw [hite, ← sum_mul]
      have hnum : (∑ x : X, if x ∈ E then μ x else 0) = μ.toOuterMeasure E := by
        rw [PMF.toOuterMeasure_apply_fintype]
        refine sum_congr rfl fun x _ => by by_cases hx : x ∈ E <;> simp [hx]
      rw [hnum, ← div_eq_mul_inv, ENNReal.div_self hE (toOuterMeasure_ne_top μ E)])

theorem condPMF_apply (μ : PMF X) (E : Set X) (hE : μ.toOuterMeasure E ≠ 0) (x : X)
    [Decidable (x ∈ E)] :
    condPMF μ E hE x = if x ∈ E then μ x / μ.toOuterMeasure E else 0 := by
  unfold condPMF
  rw [PMF.ofFintype_apply]
  by_cases hx : x ∈ E <;> simp [hx]

theorem condPMF_toOuterMeasure_toReal (μ : PMF X) (E A : Set X)
    (hE : μ.toOuterMeasure E ≠ 0) :
    ((condPMF μ E hE).toOuterMeasure A).toReal =
      (μ.toOuterMeasure (E ∩ A)).toReal / (μ.toOuterMeasure E).toReal := by
  classical
  rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal, sum_div]
  refine sum_congr rfl fun x _ => ?_
  by_cases hEA : x ∈ E ∧ x ∈ A
  · simp [hEA.1, hEA.2, condPMF_apply, ENNReal.toReal_div]
  · by_cases hA : x ∈ A
    · have hEnot : x ∉ E := fun h => hEA ⟨h, hA⟩
      simp [hA, hEnot, condPMF_apply]
    · simp [hA, Set.mem_inter_iff]

theorem condPMF_classifierDist (μ : PMF X) (E : Set X) (hE : μ.toOuterMeasure E ≠ 0)
    (h c : X → Bool) :
    classifierDist (condPMF μ E hE) h c =
      (μ.toOuterMeasure (E ∩ {x | h x ≠ c x})).toReal / (μ.toOuterMeasure E).toReal := by
  rw [← ENNReal.toReal_ofReal (classifierDist_nonneg _ h c), classifierDist_eq_toOuterMeasure,
    condPMF_toOuterMeasure_toReal]

theorem condPMF_condPMF (μ : PMF X) (E₁ E₂ : Set X)
    (h₁ : μ.toOuterMeasure E₁ ≠ 0)
    (h₂ : (condPMF μ E₁ h₁).toOuterMeasure E₂ ≠ 0)
    (h₁₂ : μ.toOuterMeasure (E₁ ∩ E₂) ≠ 0) :
    condPMF (condPMF μ E₁ h₁) E₂ h₂ = condPMF μ (E₁ ∩ E₂) h₁₂ := by
  classical
  apply PMF.ext
  intro x
  rw [condPMF_apply, condPMF_apply, condPMF_apply]
  by_cases hx1 : x ∈ E₁
  · by_cases hx2 : x ∈ E₂
    · have hx12 : x ∈ E₁ ∩ E₂ := ⟨hx1, hx2⟩
      simp only [hx1, hx2, hx12, ↓reduceIte]
      have hden : (condPMF μ E₁ h₁).toOuterMeasure E₂ =
          μ.toOuterMeasure (E₁ ∩ E₂) / μ.toOuterMeasure E₁ := by
        rw [← ENNReal.toReal_eq_toReal_iff' (toOuterMeasure_ne_top _ _)
          (ENNReal.div_ne_top (toOuterMeasure_ne_top _ _) h₁),
          condPMF_toOuterMeasure_toReal, ENNReal.toReal_div]
      rw [hden, ← ENNReal.toReal_eq_toReal_iff'
        (ENNReal.div_ne_top (ENNReal.div_ne_top (PMF.apply_ne_top _ _) h₁)
          (by rw [← hden]; exact h₂))
        (ENNReal.div_ne_top (PMF.apply_ne_top _ _) h₁₂)]
      simp only [ENNReal.toReal_div]
      exact div_div_div_cancel_right₀
        (ENNReal.toReal_ne_zero.mpr ⟨h₁, toOuterMeasure_ne_top _ _⟩) _ _
    · have hx12 : x ∉ E₁ ∩ E₂ := fun h => hx2 h.2
      simp [hx2, hx12]
  · have hx12 : x ∉ E₁ ∩ E₂ := fun h => hx1 h.1
    by_cases hx2 : x ∈ E₂ <;> simp [hx1, hx2, hx12]

/-- Misclassification indicators `{x ↦ decide (h x ≠ c x) | h ∈ C}` relative to target `c`. -/
def errorClass (C : ConceptClass X Bool) (c : X → Bool) : ConceptClass X Bool :=
  (fun h x => decide (h x ≠ c x)) '' C

omit [Fintype X] in
theorem card_le_of_setShatters_errorClass {C : ConceptClass X Bool} {c : X → Bool}
    {d : ℕ} (hC : ∀ W : Finset X, SetShatters C ↑W → W.card ≤ d)
    (W : Finset X) (hW : SetShatters (errorClass C c) ↑W) :
    W.card ≤ d := by
  classical
  refine hC W ?_
  intro U hU
  set V : Set X := {x | x ∈ (W : Set X) ∧ decide (x ∈ U) ≠ c x}
  have hVW : V ⊆ (W : Set X) := fun x hx => hx.1
  obtain ⟨g, ⟨h, hhC, rfl⟩, hVeq⟩ := hW V hVW
  refine ⟨h, hhC, ?_⟩
  ext x
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hhx, hxW⟩
    by_contra hxU
    have hmem : x ∈ (fun y => decide (h y ≠ c y)) ⁻¹' {true} ∩ (W : Set X) ↔ x ∈ V := by
      rw [hVeq]
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq,
      V, Set.mem_ofPred_eq, hxW, hxU, decide_false, and_true, true_and] at hmem
    cases hcx : c x <;> simp_all
  · intro hxU
    have hxW : x ∈ (W : Set X) := hU hxU
    refine ⟨?_, hxW⟩
    have hmem : x ∈ (fun y => decide (h y ≠ c y)) ⁻¹' {true} ∩ (W : Set X) ↔ x ∈ V := by
      rw [hVeq]
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq,
      V, Set.mem_ofPred_eq, hxW, hxU, decide_true, and_true, true_and] at hmem
    cases hcx : c x <;> cases hhx : h x <;> simp_all

/-- Finite-PMF ε-net bound: with `m ≥ vcSampleSize d η δ` i.i.d. draws from `ν`, the probability
that some `f ∈ C` with `classifierDist ν f c ≥ η` agrees with `c` on all `m` samples is `≤ δ`. -/
theorem pi_not_epsNet_le (ν : PMF X) {C : ConceptClass X Bool} {c : X → Bool}
    {d m : ℕ} (hC : ∀ W : Finset X, SetShatters C ↑W → W.card ≤ d)
    {η δ : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hm : vcSampleSize d η δ ≤ (m : ℝ)) :
    ((pi fun _ : Fin m => ν).toOuterMeasure
      {S : Fin m → X | ∃ f ∈ C, η ≤ classifierDist ν f c ∧ ∀ i, f (S i) = c (S i)}).toReal ≤
      δ := by
  classical
  let _ : MeasurableSpace X := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ => trivial⟩
  set Bad : Set (Fin m → X) :=
    {S | ∃ f ∈ C, η ≤ classifierDist ν f c ∧ ∀ i, f (S i) = c (S i)}
  have hsub : Bad ⊆ {S | ¬ IsEpsNet ν.toMeasure (errorClass C c) η S} := by
    intro S ⟨f, hfC, hfdist, hfagree⟩
    change ¬ IsEpsNet ν.toMeasure (errorClass C c) η S
    rw [not_isEpsNet_iff]
    refine ⟨fun x => decide (f x ≠ c x), ⟨f, hfC, rfl⟩, ?_, fun i => by simp [hfagree i]⟩
    have hset : {x : X | decide (f x ≠ c x) = true} = {x : X | f x ≠ c x} := by
      ext x; simp
    rw [hset, PMF.toMeasure_apply_eq_toOuterMeasure ν _, ← classifierDist_eq_toOuterMeasure]
    exact ENNReal.ofReal_le_ofReal hfdist
  have hmeas_le : (pi fun _ : Fin m => ν).toOuterMeasure Bad ≤ ENNReal.ofReal δ := by
    calc (pi fun _ : Fin m => ν).toOuterMeasure Bad
        = (pi fun _ : Fin m => ν).toMeasure Bad :=
          (PMF.toMeasure_apply_eq_toOuterMeasure _ Bad).symm
      _ = MeasureTheory.Measure.pi (fun _ : Fin m => ν.toMeasure) Bad := by rw [toMeasure_pi]
      _ ≤ MeasureTheory.Measure.pi (fun _ : Fin m => ν.toMeasure)
            {S | ¬ IsEpsNet ν.toMeasure (errorClass C c) η S} :=
          MeasureTheory.measure_mono hsub
      _ ≤ ENNReal.ofReal δ :=
          measure_pi_not_isEpsNet_le_of_vcSampleSize_le ν.toMeasure
            (card_le_of_setShatters_errorClass hC) hη0 hη1 hδ0 hδ1 hm
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_le
  rwa [ENNReal.toReal_ofReal hδ0.le] at hreal

omit [Fintype X] in
/-- Indices in `Fin M` where a tuple `s : Fin M → X` hits an event `E`. -/
def hitIndices (E : Set X) [DecidablePred (· ∈ E)] {M : ℕ} (s : Fin M → X) : Finset (Fin M) :=
  univ.filter fun i => s i ∈ E

omit [Fintype X] in
theorem hitIndices_eq (E : Set X) [DecidablePred (· ∈ E)] {M : ℕ} (s : Fin M → X) :
    hitIndices E s = univ.filter fun i => s i ∈ E := by rfl

omit [Fintype X] in
/-- First `m` hits of `s : Fin M → X` inside `E`, ordered by index. -/
def firstHits (E : Set X) [DecidablePred (· ∈ E)] {M m : ℕ}
    (s : Fin M → X) (hm : m ≤ (hitIndices E s).card) : Fin m → X :=
  fun j => s ((hitIndices E s).orderEmbOfFin rfl ⟨j.1, j.2.trans_le hm⟩)

omit [Fintype X] in
theorem firstHits_apply (E : Set X) [DecidablePred (· ∈ E)] {M m : ℕ}
    (s : Fin M → X) (hm : m ≤ (hitIndices E s).card) (j : Fin m) :
    firstHits E s hm j = s ((hitIndices E s).orderEmbOfFin rfl ⟨j.1, j.2.trans_le hm⟩) := by rfl

omit [Fintype X] in
theorem orderEmbOfFin_congr {α : Type*} [LinearOrder α] {s₁ s₂ : Finset α}
    (h : s₁ = s₂) {m : ℕ} (h₁ : m ≤ s₁.card) (h₂ : m ≤ s₂.card) (j : Fin m) :
    s₁.orderEmbOfFin rfl ⟨j.1, j.2.trans_le h₁⟩ =
      s₂.orderEmbOfFin rfl ⟨j.1, j.2.trans_le h₂⟩ := by
  subst h; rfl

/-- Finite-partition rejection-sampling conditioning: given `M` i.i.d. draws from `μ`, the
probability that at least `m` land in `E` and the first `m` hits satisfy `Bad` is at most the
probability that `m` i.i.d. draws from `condPMF μ E hE` satisfy `Bad`. -/
theorem pi_firstHits_bad_le (μ : PMF X) (E : Set X) [DecidablePred (· ∈ E)]
    (hE : μ.toOuterMeasure E ≠ 0) {M m : ℕ} (Bad : (Fin m → X) → Prop) :
    ((pi fun _ : Fin M => μ).toOuterMeasure
      {s : Fin M → X | ∃ hm : m ≤ (hitIndices E s).card, Bad (firstHits E s hm)}).toReal ≤
      ((pi fun _ : Fin m => condPMF μ E hE).toOuterMeasure {t | Bad t}).toReal := by
  classical
  set pE : ℝ := (μ.toOuterMeasure E).toReal
  have hpE_pos : 0 < pE := ENNReal.toReal_pos hE (toOuterMeasure_ne_top μ E)
  set BadM : Set (Fin M → X) :=
    {s | ∃ hm : m ≤ (hitIndices E s).card, Bad (firstHits E s hm)}
  have hpart : ((pi fun _ : Fin M => μ).toOuterMeasure BadM).toReal =
      ∑ I ∈ (univ : Finset (Finset (Fin M))).filter (fun I => m ≤ I.card),
        ((pi fun _ : Fin M => μ).toOuterMeasure
          {s | hitIndices E s = I ∧ s ∈ BadM}).toReal := by
    rw [toOuterMeasure_apply_toReal]
    simp_rw [toOuterMeasure_apply_toReal]
    rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    by_cases hs : s ∈ BadM
    · have hm : m ≤ (hitIndices E s).card := hs.1
      rw [sum_eq_single (hitIndices E s)]
      · simp [hs]
      · intro I _ hne; simp [hne.symm]
      · intro hnot; exfalso; exact hnot (mem_filter.mpr ⟨mem_univ _, hm⟩)
    · simp only [hs, ↓reduceIte]
      exact (sum_eq_zero fun I _ => by simp [hs]).symm
  have hslice : ∀ I : Finset (Fin M), ∀ hI : m ≤ I.card,
      ((pi fun _ : Fin M => μ).toOuterMeasure {s | hitIndices E s = I ∧ s ∈ BadM}).toReal =
        ((pi fun _ : Fin m => condPMF μ E hE).toOuterMeasure {t | Bad t}).toReal *
          ((pi fun _ : Fin M => μ).toOuterMeasure {s | hitIndices E s = I}).toReal := by
    intro I hI
    let kI : Fin m ↪ Fin M :=
      ⟨fun j => I.orderEmbOfFin rfl ⟨j.1, j.2.trans_le hI⟩, fun j₁ j₂ h => by
        have h' := (I.orderEmbOfFin rfl).injective h
        exact Fin.ext (by simpa using congrArg Fin.val h')⟩
    let A : Finset (Fin M) := univ.map kI
    have hkI_mem : ∀ j : Fin m, kI j ∈ I := fun j =>
      orderEmbOfFin_mem I rfl ⟨j.1, j.2.trans_le hI⟩
    let idxEquiv : Fin M ≃ Fin m ⊕ {i : Fin M // i ∉ A} :=
      { toFun := fun i =>
          if hi : i ∈ A then Sum.inl (mem_map.mp hi).choose else Sum.inr ⟨i, hi⟩
        invFun := fun s =>
          match s with
          | Sum.inl j => kI j
          | Sum.inr i => i.1
        left_inv := fun i => by
          by_cases hi : i ∈ A
          · simp only [hi, ↓reduceDIte]
            exact (mem_map.mp hi).choose_spec.2
          · simp [hi]
        right_inv := fun s => by
          cases s with
          | inl j =>
              have hmem : kI j ∈ A := mem_map.mpr ⟨j, mem_univ j, rfl⟩
              simp only [hmem, ↓reduceDIte]
              congr 1
              exact kI.injective (mem_map.mp hmem).choose_spec.2
          | inr i => simp [i.2] }
    have hidx_inl : ∀ j : Fin m, idxEquiv (kI j) = Sum.inl j := fun j =>
      idxEquiv.right_inv (Sum.inl j)
    have hidx_inr : ∀ r : {i : Fin M // i ∉ A}, idxEquiv r.1 = Sum.inr r := fun r =>
      idxEquiv.right_inv (Sum.inr r)
    have hidx_symm_inl : ∀ (i : Fin M) (j : Fin m), idxEquiv i = Sum.inl j → i = kI j := by
      intro i j h
      have h' := congrArg idxEquiv.symm h
      rw [idxEquiv.symm_apply_apply] at h'
      exact h'
    have hidx_symm_inr : ∀ (i : Fin M) (r : {i : Fin M // i ∉ A}),
        idxEquiv i = Sum.inr r → i = r.1 := by
      intro i r h
      have h' := congrArg idxEquiv.symm h
      rw [idxEquiv.symm_apply_apply] at h'
      exact h'
    let funEquiv : (Fin M → X) ≃ (Fin m → X) × ({i : Fin M // i ∉ A} → X) :=
      { toFun := fun s => (fun j => s (kI j), fun i => s i.1)
        invFun := fun p i =>
          match idxEquiv i with
          | Sum.inl j => p.1 j
          | Sum.inr r => p.2 r
        left_inv := fun s => by
          funext i
          cases h : idxEquiv i with
          | inl j =>
              have hi := hidx_symm_inl i j h
              simp only [hi, hidx_inl]
          | inr r =>
              have hi := hidx_symm_inr i r h
              simp only [hi, hidx_inr]
        right_inv := fun p => by
          ext j
          · simp only [hidx_inl]
          · simp only [hidx_inr] }
    have hfun_inl : ∀ (t : Fin m → X) (u : {i : Fin M // i ∉ A} → X) (j : Fin m),
        funEquiv.symm (t, u) (kI j) = t j := fun t u j => by
      change (match idxEquiv (kI j) with | Sum.inl j => t j | Sum.inr r => u r) = t j
      rw [hidx_inl]
    have hfun_inr : ∀ (t : Fin m → X) (u : {i : Fin M // i ∉ A} → X) (r : {i : Fin M // i ∉ A}),
        funEquiv.symm (t, u) r.1 = u r := fun t u r => by
      change (match idxEquiv r.1 with | Sum.inl j => t j | Sum.inr r => u r) = u r
      rw [hidx_inr]
    have hprod_split : ∀ (t : Fin m → X) (u : {i : Fin M // i ∉ A} → X),
        (pi (fun _ : Fin M => μ) (funEquiv.symm (t, u))).toReal =
          (∏ j : Fin m, (μ (t j)).toReal) * (∏ r : {i : Fin M // i ∉ A}, (μ (u r)).toReal) := by
      intro t u
      rw [pi_apply, ENNReal.toReal_prod, ← Equiv.prod_comp idxEquiv.symm, Fintype.prod_sum_type]
      congr 1
      · refine prod_congr rfl fun j _ => by
          change (μ (funEquiv.symm (t, u) (kI j))).toReal = _
          rw [hfun_inl]
      · refine prod_congr rfl fun r _ => by
          change (μ (funEquiv.symm (t, u) r.1)).toReal = _
          rw [hfun_inr]
    have hhit_iff : ∀ (t : Fin m → X) (u : {i : Fin M // i ∉ A} → X),
        hitIndices E (funEquiv.symm (t, u)) = I ↔
          (∀ j : Fin m, t j ∈ E) ∧ (∀ r : {i : Fin M // i ∉ A}, u r ∈ E ↔ r.1 ∈ I) := by
      intro t u
      constructor
      · intro heq
        refine ⟨fun j => ?_, fun r => ?_⟩
        · have hm : kI j ∈ hitIndices E (funEquiv.symm (t, u)) := by rw [heq]; exact hkI_mem j
          rw [hitIndices, mem_filter] at hm
          simpa only [hfun_inl] using hm.2
        · have hm : r.1 ∈ hitIndices E (funEquiv.symm (t, u)) ↔ r.1 ∈ I := by rw [heq]
          rw [hitIndices, mem_filter] at hm
          simpa only [mem_univ, true_and, hfun_inr] using hm
      · rintro ⟨ht, hu⟩
        ext i
        rw [hitIndices, mem_filter]
        simp only [mem_univ, true_and]
        cases h : idxEquiv i with
        | inl j =>
            rw [hidx_symm_inl i j h, hfun_inl]
            exact iff_of_true (ht j) (hkI_mem j)
        | inr r =>
            rw [hidx_symm_inr i r h, hfun_inr]
            exact hu r
    have hfirst : ∀ (t : Fin m → X) (u : {i : Fin M // i ∉ A} → X)
        (heq : hitIndices E (funEquiv.symm (t, u)) = I),
        firstHits E (funEquiv.symm (t, u)) (by rw [heq]; exact hI) = t := by
      intro t u heq
      funext j
      unfold firstHits
      rw [orderEmbOfFin_congr heq (by rw [heq]; exact hI) hI j]
      exact hfun_inl t u j
    have hmu_eq_cond : ∀ (t : Fin m → X),
        (if ∀ j, t j ∈ E then ∏ j : Fin m, (μ (t j)).toReal else 0) =
          pE ^ m * (pi (fun _ : Fin m => condPMF μ E hE) t).toReal := by
      intro t
      by_cases ht : ∀ j, t j ∈ E
      · rw [ite_eq_left ht, pi_apply, ENNReal.toReal_prod]
        have hfac : ∀ j : Fin m,
            pE * (condPMF μ E hE (t j)).toReal = (μ (t j)).toReal := by
          intro j
          rw [condPMF_apply, ite_eq_left (ht j), ENNReal.toReal_div]
          exact mul_div_cancel₀ _ hpE_pos.ne'
        have hpow : pE ^ m = ∏ _j : Fin m, pE := by simp
        rw [hpow, ← prod_mul_distrib]
        exact (prod_congr rfl fun j _ => hfac j).symm
      · rw [ite_eq_right ht]
        push Not at ht
        obtain ⟨j0, hj0⟩ := ht
        have hzero : (pi (fun _ : Fin m => condPMF μ E hE) t).toReal = 0 := by
          rw [pi_apply, ENNReal.toReal_prod]
          refine prod_eq_zero (mem_univ j0) ?_
          rw [condPMF_apply, ite_eq_right hj0, ENNReal.toReal_zero]
        rw [hzero, mul_zero]
    set U_I : ℝ := ∑ u : {i : Fin M // i ∉ A} → X,
      if ∀ r, u r ∈ E ↔ r.1 ∈ I then ∏ r : {i : Fin M // i ∉ A}, (μ (u r)).toReal else 0
    have hlhs : ((pi fun _ : Fin M => μ).toOuterMeasure
        {s | hitIndices E s = I ∧ s ∈ BadM}).toReal =
        ((pi fun _ : Fin m => condPMF μ E hE).toOuterMeasure {t | Bad t}).toReal *
          (pE ^ m * U_I) := by
      rw [toOuterMeasure_apply_toReal, ← Equiv.sum_comp funEquiv.symm, Fintype.sum_prod_type]
      have hterm : ∀ t : Fin m → X,
          (∑ u : {i : Fin M // i ∉ A} → X,
            if funEquiv.symm (t, u) ∈ {s | hitIndices E s = I ∧ s ∈ BadM} then
              (pi (fun _ : Fin M => μ) (funEquiv.symm (t, u))).toReal else 0) =
          (if Bad t then (pi (fun _ : Fin m => condPMF μ E hE) t).toReal else 0) *
            (pE ^ m * U_I) := by
        intro t
        have hrewrite : ∀ u : {i : Fin M // i ∉ A} → X,
            (if funEquiv.symm (t, u) ∈ {s | hitIndices E s = I ∧ s ∈ BadM} then
              (pi (fun _ : Fin M => μ) (funEquiv.symm (t, u))).toReal else 0) =
            ((if Bad t then (if ∀ j, t j ∈ E then ∏ j, (μ (t j)).toReal else 0) else 0) *
              (if ∀ r, u r ∈ E ↔ r.1 ∈ I then ∏ r, (μ (u r)).toReal else 0)) := by
          intro u
          by_cases heq : hitIndices E (funEquiv.symm (t, u)) = I
          · obtain ⟨ht, hu⟩ := (hhit_iff t u).mp heq
            have hbad_iff : funEquiv.symm (t, u) ∈ BadM ↔ Bad t := by
              constructor
              · rintro ⟨hm, hb⟩; rwa [hfirst t u heq] at hb
              · intro hb; refine ⟨by rw [heq]; exact hI, ?_⟩; rwa [hfirst t u heq]
            by_cases hb : Bad t
            · have hmem : funEquiv.symm (t, u) ∈ {s | hitIndices E s = I ∧ s ∈ BadM} :=
                ⟨heq, hbad_iff.mpr hb⟩
              rw [ite_eq_left hmem, ite_eq_left hb, ite_eq_left ht, ite_eq_left hu, hprod_split]
            · have hmem : funEquiv.symm (t, u) ∉ {s | hitIndices E s = I ∧ s ∈ BadM} :=
                fun h => hb (hbad_iff.mp h.2)
              rw [ite_eq_right hmem, ite_eq_right hb, zero_mul]
          · have hmem : funEquiv.symm (t, u) ∉ {s | hitIndices E s = I ∧ s ∈ BadM} :=
              fun h => heq h.1
            rw [ite_eq_right hmem]
            have hnot : ¬ ((∀ j, t j ∈ E) ∧ (∀ r, u r ∈ E ↔ r.1 ∈ I)) :=
              mt (hhit_iff t u).mpr heq
            by_cases ht : ∀ j, t j ∈ E
            · have hnu : ¬ ∀ r, u r ∈ E ↔ r.1 ∈ I := fun hu => hnot ⟨ht, hu⟩
              rw [ite_eq_right hnu, mul_zero]
            · rw [ite_eq_right ht]
              by_cases hb : Bad t <;> simp [hb]
        rw [sum_congr rfl fun u _ => hrewrite u, ← mul_sum, hmu_eq_cond]
        change (if Bad t then pE ^ m * _ else 0) * U_I = _
        by_cases hb : Bad t
        · rw [ite_eq_left hb, ite_eq_left hb]; ring
        · rw [ite_eq_right hb, ite_eq_right hb]; ring
      trans (∑ t : Fin m → X,
          (if Bad t then (pi (fun _ : Fin m => condPMF μ E hE) t).toReal else 0) * (pE ^ m * U_I))
      · refine sum_congr rfl fun t _ => (sum_congr rfl fun u _ => by congr 1).trans (hterm t)
      · rw [← sum_mul, toOuterMeasure_apply_toReal]
        congr 1
    have hrhs : ((pi fun _ : Fin M => μ).toOuterMeasure {s | hitIndices E s = I}).toReal =
        pE ^ m * U_I := by
      rw [toOuterMeasure_apply_toReal, ← Equiv.sum_comp funEquiv.symm, Fintype.sum_prod_type]
      have hterm : ∀ t : Fin m → X,
          (∑ u : {i : Fin M // i ∉ A} → X,
            if funEquiv.symm (t, u) ∈ {s | hitIndices E s = I} then
              (pi (fun _ : Fin M => μ) (funEquiv.symm (t, u))).toReal else 0) =
          (pi (fun _ : Fin m => condPMF μ E hE) t).toReal * (pE ^ m * U_I) := by
        intro t
        have hrewrite : ∀ u : {i : Fin M // i ∉ A} → X,
            (if funEquiv.symm (t, u) ∈ {s | hitIndices E s = I} then
              (pi (fun _ : Fin M => μ) (funEquiv.symm (t, u))).toReal else 0) =
            (if ∀ j, t j ∈ E then ∏ j, (μ (t j)).toReal else 0) *
              (if ∀ r, u r ∈ E ↔ r.1 ∈ I then ∏ r, (μ (u r)).toReal else 0) := by
          intro u
          by_cases heq : hitIndices E (funEquiv.symm (t, u)) = I
          · obtain ⟨ht, hu⟩ := (hhit_iff t u).mp heq
            have hmem : funEquiv.symm (t, u) ∈ {s | hitIndices E s = I} := heq
            rw [ite_eq_left hmem, ite_eq_left ht, ite_eq_left hu, hprod_split]
          · have hmem : funEquiv.symm (t, u) ∉ {s | hitIndices E s = I} := heq
            rw [ite_eq_right hmem]
            have hnot : ¬ ((∀ j, t j ∈ E) ∧ (∀ r, u r ∈ E ↔ r.1 ∈ I)) :=
              mt (hhit_iff t u).mpr heq
            by_cases ht : ∀ j, t j ∈ E
            · have hnu : ¬ ∀ r, u r ∈ E ↔ r.1 ∈ I := fun hu => hnot ⟨ht, hu⟩
              rw [ite_eq_right hnu, mul_zero]
            · rw [ite_eq_right ht, zero_mul]
        rw [sum_congr rfl fun u _ => hrewrite u, ← mul_sum, hmu_eq_cond]
        change (pE ^ m * _) * U_I = _
        ring
      trans (∑ t : Fin m → X,
          (pi (fun _ : Fin m => condPMF μ E hE) t).toReal * (pE ^ m * U_I))
      · refine sum_congr rfl fun t _ => (sum_congr rfl fun u _ => by congr 1).trans (hterm t)
      · rw [← sum_mul]
        have hsum1 : ∑ t : Fin m → X, (pi (fun _ : Fin m => condPMF μ E hE) t).toReal = 1 := by
          have h1 : ∑ t : Fin m → X, pi (fun _ : Fin m => condPMF μ E hE) t = 1 := by
            simpa only [tsum_fintype] using (pi fun _ : Fin m => condPMF μ E hE).tsum_coe
          rw [← ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _), h1, ENNReal.toReal_one]
        rw [hsum1, one_mul]
    rw [hlhs, hrhs]
  rw [hpart]
  have hsum_eq : ∑ I ∈ (univ : Finset (Finset (Fin M))).filter (fun I => m ≤ I.card),
      ((pi fun _ : Fin M => μ).toOuterMeasure {s | hitIndices E s = I ∧ s ∈ BadM}).toReal =
      ((pi fun _ : Fin m => condPMF μ E hE).toOuterMeasure {t | Bad t}).toReal *
        ∑ I ∈ (univ : Finset (Finset (Fin M))).filter (fun I => m ≤ I.card),
          ((pi fun _ : Fin M => μ).toOuterMeasure {s | hitIndices E s = I}).toReal := by
    rw [mul_sum]
    refine sum_congr rfl fun I hI => hslice I (mem_filter.mp hI).2
  rw [hsum_eq]
  have hprob_le : ∑ I ∈ (univ : Finset (Finset (Fin M))).filter (fun I => m ≤ I.card),
      ((pi fun _ : Fin M => μ).toOuterMeasure {s | hitIndices E s = I}).toReal ≤ 1 := by
    simp_rw [toOuterMeasure_apply_toReal]
    rw [sum_comm]
    calc _ ≤ ∑ s : Fin M → X, (pi (fun _ : Fin M => μ) s).toReal := by
          refine sum_le_sum fun s _ => ?_
          by_cases hm : m ≤ (hitIndices E s).card
          · rw [sum_eq_single (hitIndices E s)]
            · simp
            · intro I _ hne; simp [hne.symm]
            · intro hnot; exfalso; exact hnot (mem_filter.mpr ⟨mem_univ _, hm⟩)
          · rw [sum_eq_zero]
            · exact ENNReal.toReal_nonneg
            · intro I hI
              have hne : hitIndices E s ≠ I := fun h => hm (h ▸ (mem_filter.mp hI).2)
              simp [hne]
      _ = 1 := by
          have h1 : ∑ s : Fin M → X, pi (fun _ : Fin M => μ) s = 1 := by
            simpa only [tsum_fintype] using (pi fun _ : Fin M => μ).tsum_coe
          rw [← ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _), h1, ENNReal.toReal_one]
  calc ((pi fun _ : Fin m => condPMF μ E hE).toOuterMeasure {t | Bad t}).toReal * _
      ≤ ((pi fun _ : Fin m => condPMF μ E hE).toOuterMeasure {t | Bad t}).toReal * 1 :=
        mul_le_mul_of_nonneg_left hprob_le ENNReal.toReal_nonneg
    _ = _ := mul_one _

omit [Fintype X] in
/-- Hoeffding lower tail for hit counts: if `μ(E) ≥ 1/2` and `M ≥ max 1 (4 * m + ⌈8 log (1/δ)⌉₊)`,
then `P[|hitIndices E s| < m] ≤ δ`. -/
theorem pi_card_hitIndices_lt_le [Finite X] (μ : PMF X) (E : Set X) [DecidablePred (· ∈ E)]
    {m M : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hE : (1 / 2 : ℝ) ≤ (μ.toOuterMeasure E).toReal)
    (hMpos : 0 < M) (hM : 4 * (m : ℝ) + 8 * Real.log (1 / δ) ≤ (M : ℝ)) :
    ((pi fun _ : Fin M => μ).toOuterMeasure {s : Fin M → X | (hitIndices E s).card < m}).toReal ≤
      δ := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  by_cases hδ_eq : δ = 1
  · subst hδ_eq
    exact (ENNReal.toReal_mono ENNReal.one_ne_top
      (toOuterMeasure_le_one (pi fun _ : Fin M => μ) _)).trans (by simp)
  have hδ_lt : δ < 1 := lt_of_le_of_ne hδ1 hδ_eq
  have hMposR : (0 : ℝ) < M := Nat.cast_pos.mpr hMpos
  have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos (by rw [one_lt_div hδ0]; exact hδ_lt)
  let score : Fin M → X → ℝ := fun _ x => if x ∈ E then 1 else 0
  have hmean : ∑ i : Fin M, ∑ x : X, (μ x).toReal * score i x =
      (M : ℝ) * (μ.toOuterMeasure E).toReal := by
    have hinner : ∀ i : Fin M,
        ∑ x : X, (μ x).toReal * score i x = (μ.toOuterMeasure E).toReal := by
      intro i
      rw [toOuterMeasure_apply_toReal]
      refine sum_congr rfl fun x _ => by by_cases hx : x ∈ E <;> simp [score, hx]
    rw [sum_congr rfl fun i _ => hinner i]
    simp
  have hdev : 0 ≤ (M : ℝ) * (μ.toOuterMeasure E).toReal - m := by nlinarith
  have hsub : {s : Fin M → X | (hitIndices E s).card < m} ⊆
      {s | ∑ i : Fin M, score i (s i) ≤
        (∑ i : Fin M, ∑ x : X, (μ x).toReal * score i x) -
          ((M : ℝ) * (μ.toOuterMeasure E).toReal - m)} := by
    intro s hs
    simp only [Set.mem_ofPred_eq, hmean, sub_sub_cancel] at hs ⊢
    have hsum_eq : ∑ i : Fin M, score i (s i) = ((hitIndices E s).card : ℝ) := by
      simp only [score, hitIndices, card_filter, Nat.cast_sum]
      refine sum_congr rfl fun i _ => by by_cases hi : s i ∈ E <;> simp [hi]
    rw [hsum_eq]
    exact_mod_cast le_of_lt hs
  have hmono : ((pi fun _ : Fin M => μ).toOuterMeasure
      {s : Fin M → X | (hitIndices E s).card < m}).toReal ≤
      ((pi fun _ : Fin M => μ).toOuterMeasure
        {s | ∑ i : Fin M, score i (s i) ≤
          (∑ i : Fin M, ∑ x : X, (μ x).toReal * score i x) -
            ((M : ℝ) * (μ.toOuterMeasure E).toReal - m)}).toReal :=
    ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) (MeasureTheory.measure_mono hsub)
  have hhoeff := pi_sum_le_mean_sub (fun _ : Fin M => μ) score
    (bound := 1) (ε := (M : ℝ) * (μ.toOuterMeasure E).toReal - m) zero_le_one
    (fun _ x _ => by by_cases hx : x ∈ E <;> simp [score, hx]) hdev
  have hexp : Real.exp (-2 * ((M : ℝ) * (μ.toOuterMeasure E).toReal - m) ^ 2 /
      (Fintype.card (Fin M) * 1 ^ 2)) ≤ δ := by
    rw [Fintype.card_fin, one_pow, mul_one]
    have hquarter : (M : ℝ) / 4 ≤ (M : ℝ) * (μ.toOuterMeasure E).toReal - m := by nlinarith
    have hsq : (M : ℝ) ^ 2 / 16 ≤ ((M : ℝ) * (μ.toOuterMeasure E).toReal - m) ^ 2 := by
      have h1 : 0 ≤ (M : ℝ) / 4 := by positivity
      nlinarith
    have hbound : Real.log (1 / δ) ≤
        2 * ((M : ℝ) * (μ.toOuterMeasure E).toReal - m) ^ 2 / M := by
      rw [le_div_iff₀ hMposR]
      nlinarith
    have hneg : -2 * ((M : ℝ) * (μ.toOuterMeasure E).toReal - m) ^ 2 / M ≤ Real.log δ := by
      rw [Real.log_div one_ne_zero hδ0.ne', Real.log_one, zero_sub] at hbound
      have hdiv : -2 * ((M : ℝ) * (μ.toOuterMeasure E).toReal - m) ^ 2 / M =
          -(2 * ((M : ℝ) * (μ.toOuterMeasure E).toReal - m) ^ 2 / M) := by ring
      linarith
    calc Real.exp (-2 * ((M : ℝ) * (μ.toOuterMeasure E).toReal - m) ^ 2 / M)
        ≤ Real.exp (Real.log δ) := Real.exp_le_exp.mpr hneg
      _ = δ := Real.exp_log hδ0
  exact hmono.trans (hhoeff.trans hexp)

end RejectionSampling

end Papers.arxiv_2309_10887
