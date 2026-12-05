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
public import PaperLib.InformationTheory.Entropy.Shannon
public import Papers.arxiv_2309_07479.AccessStructures
public import Papers.arxiv_2309_07479.SecretSharing
public import Papers.arxiv_2309_07479.EntropySubmodularity

/-!
# Independent Sequences and the Padró–Sáez Information-Rate Bound

Formalizes Section 2.2 of Younjin Kim, Jihye Kwon, and Hyang-Sook Lee,
*On Ideal Secret-Sharing Schemes for $k$-homogeneous access structures* (`arXiv:2309.07479v1`):

* `bdsv_step` & `condEntropy_subsetShares_ge_secret`: Single-step Shannon entropy conditioning
  inequalities of Blundo–De Santis–De Simone–Vaccaro (1997) and Padró–Sáez (2000).
* `IsIndependentSequence` & `IndependentSequence`: Definition 2.3 (`main.tex:226-236`),
  $\emptyset \neq B_1 \subset B_2 \subset \cdots \subset B_m \subset \mathcal{P}$ with
  $B_m \notin \Gamma$ and witness sets $X_1, \dots, X_m \subseteq A$ satisfying
  $B_i \cup X_i \in \Gamma$ and $B_{i-1} \cup X_i \notin \Gamma$ ($B_0 = \emptyset$).
* `independentSequence_bound`: Theorem 2.4 (`main.tex:238-246`), proving
  $\rho^*(\Gamma) \le \frac{|A|}{m + 1}$ when $A \in \Gamma$ and
  $\rho^*(\Gamma) \le \frac{|A|}{m}$ when $A \notin \Gamma$ unconditionally via Shannon
  submodularity of the potential $\Phi(B) = H(S, Y_{B \cup A}) - H(Y_B)$.
* `prefixFinset`: Prefix-finset helpers for injective participant tuples.
-/

public section

open Finset MeasureTheory ProbabilityTheory InformationTheory
open SecretSharing (AccessStructure)

namespace Papers.arxiv_2309_07479

section EntropyConditioning

variable {P : Type*} [DecidableEq P]

/-- Single-step entropy conditioning relations in Blundo–De Santis–De Simone–Vaccaro (1997):
if $B \subseteq B'$, $B' \notin \Gamma$, $X \subseteq A$, $B \cup X \notin \Gamma$, and
$B' \cup X \in \Gamma$, then:
1. $H(Y_X \mid Y_{B'}) \le H(S) + H(Y_X \mid Y_B)$, and
2. $H(Y_A \mid Y_{B'}) = H(S) + H(Y_A \mid S, Y_{B'})$. -/
theorem bdsv_step {Γ : AccessStructure P} (scheme : SecretSharingScheme Γ)
    {B B' X A : Finset P} (hBB' : B ⊆ B') (hB'_notMem : B' ∉ Γ)
    (hXA : X ⊆ A) (hBX_notMem : B ∪ X ∉ Γ) (hB'X_mem : B' ∪ X ∈ Γ) :
    condEntropyRVReal (scheme.subsetShares X) (scheme.subsetShares B') scheme.prob ≤
      shannonEntropyRVReal scheme.secretRV scheme.prob +
        condEntropyRVReal (scheme.subsetShares X) (scheme.subsetShares B) scheme.prob ∧
    condEntropyRVReal (scheme.subsetShares A) (scheme.subsetShares B') scheme.prob =
      shannonEntropyRVReal scheme.secretRV scheme.prob +
        condEntropyRVReal (scheme.subsetShares A)
          (fun ω ↦ (scheme.secretRV ω, scheme.subsetShares B' ω)) scheme.prob := by
  have hB_notMem : B ∉ Γ := fun hB ↦ hB'_notMem (Γ.mono hBB' hB)
  have hS_B : condEntropyRVReal scheme.secretRV (scheme.subsetShares B) scheme.prob =
      shannonEntropyRVReal scheme.secretRV scheme.prob :=
    scheme.secret_indep B hB_notMem
  have hS_B' : condEntropyRVReal scheme.secretRV (scheme.subsetShares B') scheme.prob =
      shannonEntropyRVReal scheme.secretRV scheme.prob :=
    scheme.secret_indep B' hB'_notMem
  have hS_BX : condEntropyRVReal scheme.secretRV
      (fun ω ↦ (scheme.subsetShares X ω, scheme.subsetShares B ω)) scheme.prob =
      shannonEntropyRVReal scheme.secretRV scheme.prob := by
    apply le_antisymm (condEntropyRVReal_le_shannonEntropyRVReal (U := scheme.secretRV)
      (V := fun ω ↦ (scheme.subsetShares X ω, scheme.subsetShares B ω)) (P := scheme.prob)
      AEMeasurable.of_discrete AEMeasurable.of_discrete)
    rw [← scheme.secret_indep (B ∪ X) hBX_notMem]
    let invBX : (∀ q : (B ∪ X : Finset P), scheme.Share q.1) →
        (∀ q : X, scheme.Share q.1) × (∀ q : B, scheme.Share q.1) :=
      fun f ↦ (fun q ↦ f ⟨q.1, mem_union_right B q.2⟩, fun q ↦ f ⟨q.1, mem_union_left X q.2⟩)
    have hcomp : (fun ω ↦ (scheme.subsetShares X ω, scheme.subsetShares B ω)) =
        invBX ∘ (fun ω (p : (B ∪ X : Finset P)) ↦ scheme.shareRV p.1 ω) := rfl
    rw [hcomp]
    exact condEntropyRVReal_le_comp_right (U := scheme.secretRV)
      (V := fun ω (p : (B ∪ X : Finset P)) ↦ scheme.shareRV p.1 ω)
      (P := scheme.prob) (h := invBX) AEMeasurable.of_discrete
      AEMeasurable.of_discrete Measurable.of_discrete
  have hS_B'X : condEntropyRVReal scheme.secretRV
      (fun ω ↦ (scheme.subsetShares X ω, scheme.subsetShares B' ω)) scheme.prob = 0 := by
    apply le_antisymm _ (condEntropyRVReal_nonneg _ _ _)
    rw [← scheme.correct (B' ∪ X) hB'X_mem]
    let projAll : (∀ q : X, scheme.Share q.1) × (∀ q : B', scheme.Share q.1) →
        ∀ q : (B' ∪ X : Finset P), scheme.Share q.1 :=
      fun ⟨sX, sB'⟩ q ↦
        if hqX : q.1 ∈ X then sX ⟨q.1, hqX⟩
        else sB' ⟨q.1, (mem_union.mp q.2).resolve_right hqX⟩
    have hcomp : (fun ω (p : (B' ∪ X : Finset P)) ↦ scheme.shareRV p.1 ω) =
        projAll ∘ (fun ω ↦ (scheme.subsetShares X ω, scheme.subsetShares B' ω)) := by
      ext ω ⟨q, hq⟩
      by_cases hqX : q ∈ X <;> simp [projAll, hqX]
    rw [hcomp]
    exact condEntropyRVReal_le_comp_right (h := projAll) AEMeasurable.of_discrete
      AEMeasurable.of_discrete Measurable.of_discrete
  refine ⟨?_, ?_⟩
  · have hcr1 := condEntropyRVReal_prod_left (U := scheme.secretRV)
      (V := scheme.subsetShares X) (W := scheme.subsetShares B) (P := scheme.prob)
      AEMeasurable.of_discrete AEMeasurable.of_discrete AEMeasurable.of_discrete
    have hcr2 := condEntropyRVReal_prod_left (U := scheme.subsetShares X)
      (V := scheme.secretRV) (W := scheme.subsetShares B) (P := scheme.prob)
      AEMeasurable.of_discrete AEMeasurable.of_discrete AEMeasurable.of_discrete
    have hcr3 := condEntropyRVReal_prod_left (U := scheme.secretRV)
      (V := scheme.subsetShares X) (W := scheme.subsetShares B') (P := scheme.prob)
      AEMeasurable.of_discrete AEMeasurable.of_discrete AEMeasurable.of_discrete
    have hcr4 := condEntropyRVReal_prod_left (U := scheme.subsetShares X)
      (V := scheme.secretRV) (W := scheme.subsetShares B') (P := scheme.prob)
      AEMeasurable.of_discrete AEMeasurable.of_discrete AEMeasurable.of_discrete
    let sw : (∀ q : X, scheme.Share q.1) × scheme.Secret ≃ᵐ
        scheme.Secret × (∀ q : X, scheme.Share q.1) := MeasurableEquiv.prodComm
    have hswB : condEntropyRVReal (fun ω ↦ (scheme.secretRV ω, scheme.subsetShares X ω))
        (scheme.subsetShares B) scheme.prob =
        condEntropyRVReal (fun ω ↦ (scheme.subsetShares X ω, scheme.secretRV ω))
          (scheme.subsetShares B) scheme.prob := by
      have hc : (fun ω ↦ (scheme.secretRV ω, scheme.subsetShares X ω)) =
          sw ∘ (fun ω ↦ (scheme.subsetShares X ω, scheme.secretRV ω)) := rfl
      rw [hc]
      exact condEntropyRVReal_comp_equiv_left sw AEMeasurable.of_discrete AEMeasurable.of_discrete
    have hswB' : condEntropyRVReal (fun ω ↦ (scheme.secretRV ω, scheme.subsetShares X ω))
        (scheme.subsetShares B') scheme.prob =
        condEntropyRVReal (fun ω ↦ (scheme.subsetShares X ω, scheme.secretRV ω))
          (scheme.subsetShares B') scheme.prob := by
      have hc : (fun ω ↦ (scheme.secretRV ω, scheme.subsetShares X ω)) =
          sw ∘ (fun ω ↦ (scheme.subsetShares X ω, scheme.secretRV ω)) := rfl
      rw [hc]
      exact condEntropyRVReal_comp_equiv_left sw AEMeasurable.of_discrete AEMeasurable.of_discrete
    have hmono : condEntropyRVReal (scheme.subsetShares X)
        (fun ω ↦ (scheme.secretRV ω, scheme.subsetShares B' ω)) scheme.prob ≤
        condEntropyRVReal (scheme.subsetShares X)
          (fun ω ↦ (scheme.secretRV ω, scheme.subsetShares B ω)) scheme.prob := by
      let projSB : scheme.Secret × (∀ q : B', scheme.Share q.1) →
          scheme.Secret × (∀ q : B, scheme.Share q.1) :=
        fun ⟨s, sB'⟩ ↦ ⟨s, fun q ↦ sB' ⟨q.1, hBB' q.2⟩⟩
      have hc : (fun ω ↦ (scheme.secretRV ω, scheme.subsetShares B ω)) =
          projSB ∘ (fun ω ↦ (scheme.secretRV ω, scheme.subsetShares B' ω)) := rfl
      rw [hc]
      exact condEntropyRVReal_le_comp_right (h := projSB) AEMeasurable.of_discrete
        AEMeasurable.of_discrete Measurable.of_discrete
    rw [hS_BX] at hcr1
    rw [hS_B] at hcr2
    rw [hS_B'X] at hcr3
    rw [hS_B'] at hcr4
    linarith [hcr1, hcr2, hcr3, hcr4, hswB, hswB', hmono]
  · have hcrA1 := condEntropyRVReal_prod_left (U := scheme.secretRV)
      (V := scheme.subsetShares A) (W := scheme.subsetShares B') (P := scheme.prob)
      AEMeasurable.of_discrete AEMeasurable.of_discrete AEMeasurable.of_discrete
    have hcrA2 := condEntropyRVReal_prod_left (U := scheme.subsetShares A)
      (V := scheme.secretRV) (W := scheme.subsetShares B') (P := scheme.prob)
      AEMeasurable.of_discrete AEMeasurable.of_discrete AEMeasurable.of_discrete
    let swA : (∀ q : A, scheme.Share q.1) × scheme.Secret ≃ᵐ
        scheme.Secret × (∀ q : A, scheme.Share q.1) := MeasurableEquiv.prodComm
    have hswA : condEntropyRVReal (fun ω ↦ (scheme.secretRV ω, scheme.subsetShares A ω))
        (scheme.subsetShares B') scheme.prob =
        condEntropyRVReal (fun ω ↦ (scheme.subsetShares A ω, scheme.secretRV ω))
          (scheme.subsetShares B') scheme.prob := by
      have hc : (fun ω ↦ (scheme.secretRV ω, scheme.subsetShares A ω)) =
          swA ∘ (fun ω ↦ (scheme.subsetShares A ω, scheme.secretRV ω)) := rfl
      rw [hc]
      exact condEntropyRVReal_comp_equiv_left swA AEMeasurable.of_discrete AEMeasurable.of_discrete
    have hS_B'A : condEntropyRVReal scheme.secretRV
        (fun ω ↦ (scheme.subsetShares A ω, scheme.subsetShares B' ω)) scheme.prob = 0 := by
      apply le_antisymm _ (condEntropyRVReal_nonneg _ _ _)
      rw [← scheme.correct (B' ∪ A) (Γ.mono (union_subset_union_right (s := B') hXA) hB'X_mem)]
      let projA : (∀ q : A, scheme.Share q.1) × (∀ q : B', scheme.Share q.1) →
          ∀ q : (B' ∪ A : Finset P), scheme.Share q.1 :=
        fun ⟨sA, sB'⟩ q ↦
          if hqA : q.1 ∈ A then sA ⟨q.1, hqA⟩
          else sB' ⟨q.1, (mem_union.mp q.2).resolve_right hqA⟩
      have hcomp : (fun ω (p : (B' ∪ A : Finset P)) ↦ scheme.shareRV p.1 ω) =
          projA ∘ (fun ω ↦ (scheme.subsetShares A ω, scheme.subsetShares B' ω)) := by
        ext ω ⟨q, hq⟩
        by_cases hqA : q ∈ A <;> simp [projA, hqA]
      rw [hcomp]
      exact condEntropyRVReal_le_comp_right (h := projA) AEMeasurable.of_discrete
        AEMeasurable.of_discrete Measurable.of_discrete
    linarith [hcrA1, hcrA2, hswA, hS_B', hS_B'A]

/-- Whenever $B' \notin \Gamma$, $X \subseteq A$, and $B' \cup X \in \Gamma$, any secret sharing
scheme realizing $\Gamma$ satisfies $H(S) \le H(Y_A \mid Y_{B'}) \le H(Y_A)$. -/
theorem condEntropy_subsetShares_ge_secret {Γ : AccessStructure P} (scheme : SecretSharingScheme Γ)
    {B' X A : Finset P} (hB'_notMem : B' ∉ Γ) (hXA : X ⊆ A) (hB'X_mem : B' ∪ X ∈ Γ) :
    shannonEntropyRVReal scheme.secretRV scheme.prob ≤
      condEntropyRVReal (scheme.subsetShares A) (scheme.subsetShares B') scheme.prob ∧
    condEntropyRVReal (scheme.subsetShares A) (scheme.subsetShares B') scheme.prob ≤
      shannonEntropyRVReal (scheme.subsetShares A) scheme.prob := by
  have hS_B' : condEntropyRVReal scheme.secretRV (scheme.subsetShares B') scheme.prob =
      shannonEntropyRVReal scheme.secretRV scheme.prob :=
    scheme.secret_indep B' hB'_notMem
  have hcrA1 := condEntropyRVReal_prod_left (U := scheme.secretRV)
    (V := scheme.subsetShares A) (W := scheme.subsetShares B') (P := scheme.prob)
    AEMeasurable.of_discrete AEMeasurable.of_discrete AEMeasurable.of_discrete
  have hcrA2 := condEntropyRVReal_prod_left (U := scheme.subsetShares A)
    (V := scheme.secretRV) (W := scheme.subsetShares B') (P := scheme.prob)
    AEMeasurable.of_discrete AEMeasurable.of_discrete AEMeasurable.of_discrete
  let swA : (∀ q : A, scheme.Share q.1) × scheme.Secret ≃ᵐ
      scheme.Secret × (∀ q : A, scheme.Share q.1) := MeasurableEquiv.prodComm
  have hswA : condEntropyRVReal (fun ω ↦ (scheme.secretRV ω, scheme.subsetShares A ω))
      (scheme.subsetShares B') scheme.prob =
      condEntropyRVReal (fun ω ↦ (scheme.subsetShares A ω, scheme.secretRV ω))
        (scheme.subsetShares B') scheme.prob := by
    have hc : (fun ω ↦ (scheme.secretRV ω, scheme.subsetShares A ω)) =
        swA ∘ (fun ω ↦ (scheme.subsetShares A ω, scheme.secretRV ω)) := rfl
    rw [hc]
    exact condEntropyRVReal_comp_equiv_left swA AEMeasurable.of_discrete AEMeasurable.of_discrete
  have hS_B'A : condEntropyRVReal scheme.secretRV
      (fun ω ↦ (scheme.subsetShares A ω, scheme.subsetShares B' ω)) scheme.prob = 0 := by
    apply le_antisymm _ (condEntropyRVReal_nonneg _ _ _)
    rw [← scheme.correct (B' ∪ A) (Γ.mono (union_subset_union_right (s := B') hXA) hB'X_mem)]
    let projA : (∀ q : A, scheme.Share q.1) × (∀ q : B', scheme.Share q.1) →
        ∀ q : (B' ∪ A : Finset P), scheme.Share q.1 :=
      fun ⟨sA, sB'⟩ q ↦
        if hqA : q.1 ∈ A then sA ⟨q.1, hqA⟩
        else sB' ⟨q.1, (mem_union.mp q.2).resolve_right hqA⟩
    have hcomp : (fun ω (p : (B' ∪ A : Finset P)) ↦ scheme.shareRV p.1 ω) =
        projA ∘ (fun ω ↦ (scheme.subsetShares A ω, scheme.subsetShares B' ω)) := by
      ext ω ⟨q, hq⟩
      by_cases hqA : q ∈ A <;> simp [projA, hqA]
    rw [hcomp]
    exact condEntropyRVReal_le_comp_right (h := projA) AEMeasurable.of_discrete
      AEMeasurable.of_discrete Measurable.of_discrete
  have hnn := condEntropyRVReal_nonneg (scheme.subsetShares A)
    (fun ω ↦ (scheme.secretRV ω, scheme.subsetShares B' ω)) scheme.prob
  exact ⟨by linarith [hcrA1, hcrA2, hswA, hS_B', hS_B'A, hnn],
    condEntropyRVReal_le_shannonEntropyRVReal AEMeasurable.of_discrete AEMeasurable.of_discrete⟩

end EntropyConditioning

section PrefixHelpers

variable {P : Type*} [DecidableEq P]

/-- Prefix finset `{b 0, ..., b i}` of an injective tuple `b : Fin k → P`. -/
@[expose] def prefixFinset {k : ℕ} (b : Fin k → P) (i : Fin k) : Finset P :=
  (Finset.univ.filter fun j : Fin k ↦ j ≤ i).image b

/-- Membership characterization of `prefixFinset b i`. -/
lemma mem_prefixFinset_iff {k : ℕ} {b : Fin k → P} {i : Fin k} {x : P} :
    x ∈ prefixFinset b i ↔ ∃ j : Fin k, j ≤ i ∧ b j = x := by
  simp [prefixFinset]

/-- Element inclusion in `prefixFinset b i` from index ordering `j ≤ i`. -/
lemma mem_prefixFinset_of_le {k : ℕ} {b : Fin k → P} {i j : Fin k} (hij : j ≤ i) :
    b j ∈ prefixFinset b i :=
  mem_prefixFinset_iff.mpr ⟨j, hij, rfl⟩

/-- `prefixFinset b` is strictly monotone under subset inclusion when `b` is injective. -/
lemma prefixFinset_strictMono {k : ℕ} {b : Fin k → P} (hb : Function.Injective b)
    {i j : Fin k} (hij : i < j) :
    prefixFinset b i ⊂ prefixFinset b j := by
  rw [ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨r, hr, rfl⟩ := mem_prefixFinset_iff.mp hx
    exact mem_prefixFinset_of_le (le_trans hr (le_of_lt hij))
  · intro heq
    have hmem : b j ∈ prefixFinset b i := heq ▸ mem_prefixFinset_of_le le_rfl
    obtain ⟨r, hr, hbr⟩ := mem_prefixFinset_iff.mp hmem
    have hrj : r = j := hb hbr
    subst hrj
    exact not_lt_of_ge hr hij

/-- The full prefix `prefixFinset b ⟨k - 1, _⟩` equals `Finset.univ.image b`. -/
lemma prefixFinset_last {k : ℕ} (hk : 1 ≤ k) (b : Fin k → P) :
    prefixFinset b ⟨k - 1, by omega⟩ = Finset.univ.image b := by
  ext x
  simp only [mem_prefixFinset_iff, mem_image, mem_univ, true_and]
  refine ⟨fun ⟨j, _, hbx⟩ ↦ ⟨j, hbx⟩,
    fun ⟨j, hbx⟩ ↦ ⟨j, Fin.le_def.mpr (by have := j.isLt; dsimp only; omega), hbx⟩⟩

/-- Cardinality of `prefixFinset b i` when `b` is injective. -/
lemma card_prefixFinset {k : ℕ} {b : Fin k → P} (hb : Function.Injective b) (i : Fin k) :
    (prefixFinset b i).card = i.val + 1 := by
  rw [prefixFinset, card_image_of_injective _ hb]
  have heq : (Finset.univ.filter fun j : Fin k ↦ j ≤ i) = Finset.Iic i := by
    ext j; simp
  rw [heq, Fin.card_Iic]

end PrefixHelpers

section SeqPotential

variable {P : Type*} [DecidableEq P]

private noncomputable def seqPotential {Γ : AccessStructure P} (scheme : SecretSharingScheme Γ)
    (A C : Finset P) : ℝ :=
  shannonEntropyRVReal (fun ω ↦ (scheme.secretRV ω, scheme.subsetShares (C ∪ A) ω))
    scheme.prob -
    shannonEntropyRVReal (scheme.subsetShares C) scheme.prob

private lemma seqPotential_step {Γ : AccessStructure P} (scheme : SecretSharingScheme Γ)
    {B B' X A : Finset P} (hBB' : B ⊆ B') (hXA : X ⊆ A)
    (hBX : B ∪ X ∉ Γ) (hB'X : B' ∪ X ∈ Γ) :
    shannonEntropyRVReal scheme.secretRV scheme.prob + seqPotential scheme A B' ≤
      seqPotential scheme A B := by
  have hunion : (B' ∪ X) ∪ (B ∪ A) = B' ∪ A := by
    ext p
    simp only [mem_union]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.elim Or.inl (fun hpX ↦ Or.inr (hXA hpX)))
        (fun h2 ↦ h2.elim (fun hpB ↦ Or.inl (hBB' hpB)) Or.inr),
      fun h ↦ h.elim (fun hpB' ↦ Or.inl (Or.inl hpB')) (fun hpA ↦ Or.inr (Or.inr hpA))⟩
  have hinter : B ∪ X ⊆ (B' ∪ X) ∩ (B ∪ A) :=
    subset_inter (union_subset (hBB'.trans subset_union_left) subset_union_right)
      (union_subset subset_union_left (hXA.trans subset_union_right))
  have hsub1 := shannonEntropy_secret_subsetShares_submod scheme (B' ∪ X) (B ∪ A)
  rw [hunion] at hsub1
  have hmono1 := shannonEntropy_secret_subsetShares_mono scheme hinter
  rw [shannonEntropy_secret_subsetShares_of_notMem scheme hBX] at hmono1
  rw [shannonEntropy_secret_subsetShares_of_mem scheme hB'X] at hsub1
  have hunion2 : B' ∪ (B ∪ X) = B' ∪ X := by
    ext p
    simp only [mem_union]
    exact ⟨fun h ↦ h.elim Or.inl (fun h2 ↦ h2.elim (fun hpB ↦ Or.inl (hBB' hpB)) Or.inr),
      fun h ↦ h.elim Or.inl (fun hpX ↦ Or.inr (Or.inr hpX))⟩
  have hinter2 : B ⊆ B' ∩ (B ∪ X) := subset_inter hBB' subset_union_left
  have hsub2 := shannonEntropy_subsetShares_submod scheme B' (B ∪ X)
  rw [hunion2] at hsub2
  have hmono2 := shannonEntropy_subsetShares_mono scheme hinter2
  dsimp only [seqPotential]
  linarith

end SeqPotential

section IndependentSequenceMethod

variable {P : Type*} [Fintype P] [DecidableEq P]

/-- Definition 2.3 (Independent Sequence, `main.tex:226-236`): a chain of nonempty subsets
$\emptyset \neq B_1 \subset B_2 \subset \cdots \subset B_m \subset \mathcal{P}$ with
$B_m \notin \Gamma$ is *independent* if there exist subsets $X_1, \dots, X_m \subseteq \mathcal{P}$
such that $B_i \cup X_i \in \Gamma$ and $B_{i-1} \cup X_i \notin \Gamma$ for all $1 \le i \le m$
(with $B_0 = \emptyset$). -/
@[expose] def IsIndependentSequence (Γ : AccessStructure P) {m : ℕ} (hm : 0 < m)
    (B : Fin m → Finset P) : Prop :=
  (B ⟨0, hm⟩).Nonempty ∧
  StrictMono B ∧
  B ⟨m - 1, by omega⟩ ⊂ Finset.univ ∧
  B ⟨m - 1, by omega⟩ ∉ Γ ∧
  ∃ X : Fin m → Finset P,
    (∀ i : Fin m, B i ∪ X i ∈ Γ) ∧
    (∀ i : Fin m,
      if i.val = 0 then X i ∉ Γ else B ⟨i.val - 1, by omega⟩ ∪ X i ∉ Γ)

/-- Definitional unfolding of `IsIndependentSequence`. -/
lemma isIndependentSequence_def (Γ : AccessStructure P) {m : ℕ} (hm : 0 < m)
    (B : Fin m → Finset P) :
    IsIndependentSequence Γ hm B =
      ((B ⟨0, hm⟩).Nonempty ∧ StrictMono B ∧ B ⟨m - 1, by omega⟩ ⊂ Finset.univ ∧
        B ⟨m - 1, by omega⟩ ∉ Γ ∧
        ∃ X : Fin m → Finset P,
          (∀ i : Fin m, B i ∪ X i ∈ Γ) ∧
          (∀ i : Fin m,
            if i.val = 0 then X i ∉ Γ else B ⟨i.val - 1, by omega⟩ ∪ X i ∉ Γ)) := rfl

/-- An independent sequence $B_1, \dots, B_m$ together with witness sets $X_1, \dots, X_m$
contained in a target set $A \subseteq \mathcal{P}$ (Definition 2.3 & Theorem 2.4). -/
structure IndependentSequence (Γ : AccessStructure P) (m : ℕ) where
  /-- Length `m ≥ 1` of the sequence. -/
  m_pos : 0 < m
  /-- Strictly increasing chain of nonempty subsets `B_1 ⊂ ... ⊂ B_m ⊂ P`. -/
  B : Fin m → Finset P
  /-- Witness subsets `X_1, ..., X_m ⊆ A`. -/
  X : Fin m → Finset P
  /-- Target superset `A ⊇ ⋃ X_i`. -/
  A : Finset P
  /-- `B_1` is nonempty. -/
  B_zero_nonempty : (B ⟨0, m_pos⟩).Nonempty
  /-- `B` is strictly increasing under subset inclusion. -/
  B_strictMono : StrictMono B
  /-- `B_m` is a proper subset of `P`. -/
  B_last_ssubset : B ⟨m - 1, by omega⟩ ⊂ Finset.univ
  /-- `B_m` is unauthorized in `Γ`. -/
  B_last_notMem : B ⟨m - 1, by omega⟩ ∉ Γ
  /-- Each witness subset `X_i` is contained in `A`. -/
  X_subset : ∀ i : Fin m, X i ⊆ A
  /-- `B_i ∪ X_i ∈ Γ` for every index `i`. -/
  curr_union_mem : ∀ i : Fin m, B i ∪ X i ∈ Γ
  /-- `B_{i-1} ∪ X_i ∉ Γ` for every index `i` (with `B_0 = ∅`). -/
  prev_union_notMem : ∀ i : Fin m,
    if i.val = 0 then X i ∉ Γ else B ⟨i.val - 1, by omega⟩ ∪ X i ∉ Γ

/-- Every `IndependentSequence Γ m` satisfies `IsIndependentSequence`. -/
lemma IndependentSequence.isIndependentSequence {Γ : AccessStructure P} {m : ℕ}
    (seq : IndependentSequence Γ m) :
    IsIndependentSequence Γ seq.m_pos seq.B :=
  ⟨seq.B_zero_nonempty, seq.B_strictMono, seq.B_last_ssubset, seq.B_last_notMem,
    seq.X, seq.curr_union_mem, seq.prev_union_notMem⟩

/-- **Theorem 2.4 (`Independent Sequence Method`, Padró–Sáez 2000)**:
Let `seq : IndependentSequence Γ m` be an independent sequence $\emptyset \neq B_1 \subset \cdots
\subset B_m \subset \mathcal{P}$ witnessed by $X_1, \dots, X_m \subseteq A$. Then:
(i) if $A \in \Gamma$, then $\rho^*(\Gamma) \le \frac{|A|}{m + 1}$;
(ii) if $A \notin \Gamma$, then $\rho^*(\Gamma) \le \frac{|A|}{m}$. -/
theorem independentSequence_bound {Γ : AccessStructure P} {m : ℕ}
    (seq : IndependentSequence Γ m) :
    (seq.A ∈ Γ → optimalInfoRate Γ ≤ (seq.A.card : ℝ) / ((m : ℝ) + 1)) ∧
    (seq.A ∉ Γ → optimalInfoRate Γ ≤ (seq.A.card : ℝ) / (m : ℝ)) := by
  have hm_pos : 0 < m := seq.m_pos
  obtain ⟨p_b, _⟩ := seq.B_zero_nonempty
  have : Nonempty P := ⟨p_b⟩
  have hX0 : seq.X ⟨0, hm_pos⟩ ∉ Γ := by
    have h0 := seq.prev_union_notMem ⟨0, hm_pos⟩
    dsimp only at h0
    rw [ite_eq_left rfl] at h0
    exact h0
  obtain ⟨M₀, _, hM₀_min⟩ := Γ.exists_isMinimalAuthorized_subset (seq.curr_union_mem ⟨0, hm_pos⟩)
  have hM₀_ne : M₀.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h0 ↦
    hX0 (Γ.mono (empty_subset _) (h0 ▸ hM₀_min.1))
  obtain ⟨p₀, hp₀M₀⟩ := hM₀_ne
  have hM₀_mem : M₀ ∈ Γ.minimalAuthorized := (Γ.mem_minimalAuthorized M₀).mpr hM₀_min
  have hscheme_bound : ∀ scheme : SecretSharingScheme Γ,
      ((m : ℝ) + 1) * shannonEntropyRVReal scheme.secretRV scheme.prob ≤
        shannonEntropyRVReal (fun ω ↦ (scheme.secretRV ω, scheme.subsetShares seq.A ω))
          scheme.prob := by
    intro scheme
    let Bext : ℕ → Finset P := fun j ↦
      if hj : j = 0 then ∅
      else if hj_le : j ≤ m then seq.B ⟨j - 1, by omega⟩
      else Finset.univ
    have htele : ∀ j : ℕ, j ≤ m →
        (j : ℝ) * shannonEntropyRVReal scheme.secretRV scheme.prob +
            seqPotential scheme seq.A (Bext j) ≤
          seqPotential scheme seq.A (Bext 0) := by
      intro j hj
      induction j with
      | zero => simp
      | succ j ih =>
        have ih' := ih (by omega)
        let idx : Fin m := ⟨j, by omega⟩
        have hstep : shannonEntropyRVReal scheme.secretRV scheme.prob +
            seqPotential scheme seq.A (Bext (j + 1)) ≤ seqPotential scheme seq.A (Bext j) := by
          have hBext_succ : Bext (j + 1) = seq.B idx := by
            dsimp only [Bext]
            rw [dite_eq_right (by omega : j + 1 ≠ 0), dite_eq_left (by omega : j + 1 ≤ m)]
            rfl
          rw [hBext_succ]
          by_cases hj0 : j = 0
          · subst hj0
            have hBext0 : Bext 0 = ∅ := by dsimp only [Bext]; simp
            rw [hBext0]
            have hidx0 : idx = ⟨0, hm_pos⟩ := rfl
            rw [hidx0]
            exact seqPotential_step scheme (empty_subset _) (seq.X_subset ⟨0, hm_pos⟩)
              (by simpa [empty_union] using hX0) (seq.curr_union_mem ⟨0, hm_pos⟩)
          · have hBext_j : Bext j = seq.B ⟨j - 1, by omega⟩ := by
              dsimp only [Bext]
              rw [dite_eq_right hj0, dite_eq_left (by omega : j ≤ m)]
            rw [hBext_j]
            have hsub : seq.B ⟨j - 1, by omega⟩ ⊆ seq.B idx :=
              (seq.B_strictMono (Fin.mk_lt_mk.mpr (by omega))).le
            have hnot : seq.B ⟨j - 1, by omega⟩ ∪ seq.X idx ∉ Γ := by
              have hp := seq.prev_union_notMem idx
              dsimp only [idx] at hp
              rw [ite_eq_right hj0] at hp
              exact hp
            exact seqPotential_step scheme hsub (seq.X_subset idx) hnot (seq.curr_union_mem idx)
        push_cast
        linarith
    have htele_m := htele m le_rfl
    have hBext_m : Bext m = seq.B ⟨m - 1, by omega⟩ := by
      dsimp only [Bext]
      rw [dite_eq_right (by omega : m ≠ 0), dite_eq_left le_rfl]
    have hBext_0 : Bext 0 = ∅ := by dsimp only [Bext]; simp
    rw [hBext_m, hBext_0] at htele_m
    have hlast : shannonEntropyRVReal scheme.secretRV scheme.prob ≤
        seqPotential scheme seq.A (seq.B ⟨m - 1, by omega⟩) := by
      have hmono := shannonEntropy_secret_subsetShares_mono scheme
        (subset_union_left : seq.B ⟨m - 1, by omega⟩ ⊆ seq.B ⟨m - 1, by omega⟩ ∪ seq.A)
      rw [shannonEntropy_secret_subsetShares_of_notMem scheme seq.B_last_notMem] at hmono
      dsimp only [seqPotential]
      linarith
    have hpot0 : seqPotential scheme seq.A ∅ =
        shannonEntropyRVReal (fun ω ↦ (scheme.secretRV ω, scheme.subsetShares seq.A ω))
          scheme.prob := by
      dsimp only [seqPotential]
      rw [empty_union, shannonEntropy_subsetShares_empty scheme, sub_zero]
    linarith
  have hden_pos : ∀ scheme : SecretSharingScheme Γ,
      0 < Finset.sup' Finset.univ Finset.univ_nonempty
        (fun p : P ↦ Real.log (Fintype.card (scheme.Share p))) := fun scheme ↦
    lt_of_lt_of_le scheme.log_card_secret_pos
      ((scheme.log_card_secret_le_log_card_share hM₀_mem hp₀M₀).trans
        (Finset.le_sup' (fun p : P ↦ Real.log (Fintype.card (scheme.Share p))) (mem_univ p₀)))
  refine ⟨fun hA ↦ ?_, fun hA ↦ ?_⟩
  · refine optimalInfoRate_le (by positivity) fun scheme ↦ ?_
    have h1 := hscheme_bound scheme
    rw [shannonEntropy_secret_subsetShares_of_mem scheme hA] at h1
    have h2 := shannonEntropyRVReal_subsetShares_le scheme seq.A
    rw [scheme.infoRate_eq_entropy_div,
      div_le_div_iff₀ (hden_pos scheme) (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
    linarith
  · refine optimalInfoRate_le (by positivity) fun scheme ↦ ?_
    have h1 := hscheme_bound scheme
    rw [shannonEntropy_secret_subsetShares_of_notMem scheme hA] at h1
    have h2 := shannonEntropyRVReal_subsetShares_le scheme seq.A
    rw [scheme.infoRate_eq_entropy_div,
      div_le_div_iff₀ (hden_pos scheme) (Nat.cast_pos.mpr hm_pos)]
    linarith

end IndependentSequenceMethod

end Papers.arxiv_2309_07479
