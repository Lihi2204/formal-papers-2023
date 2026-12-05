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

/-!
# Shannon Entropy Submodularity and Small-Support Obstruction Bounds

Discrete Shannon entropy monotonicity, submodularity, and 5- and 6-participant secret-sharing
information-rate obstructions ($\rho^*(\Gamma) \le 2/3$) used to prove Lemma 4.3 and the $k = 3$
threshold characterization (`threshold_of_k_eq_three`) of `arXiv:2309.07479v1` unconditionally under
standard Lean axioms.
-/

public section

open Finset

namespace Papers.arxiv_2309_07479

open InformationTheory MeasureTheory ProbabilityTheory
open SecretSharing (AccessStructure)

section SubsetShareEntropy

variable {P : Type*} [DecidableEq P]

private lemma shannonEntropyRVReal_eq_of_factor {Ω α β : Type*}
    [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [Fintype α] [Fintype β] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → α} {g : Ω → β}
    (h₁ : β → α) (h₂ : α → β) (hf : f = h₁ ∘ g) (hg : g = h₂ ∘ f) :
    shannonEntropyRVReal f P = shannonEntropyRVReal g P := by
  refine le_antisymm ?_ ?_
  · rw [hf]
    exact shannonEntropyRVReal_comp_le AEMeasurable.of_discrete Measurable.of_discrete
  · rw [hg]
    exact shannonEntropyRVReal_comp_le AEMeasurable.of_discrete Measurable.of_discrete

/-- The Shannon entropy of the empty coalition's shares is `0`. -/
lemma shannonEntropy_subsetShares_empty {Γ : AccessStructure P}
    (scheme : SecretSharingScheme Γ) :
    shannonEntropyRVReal (scheme.subsetShares ∅) scheme.prob = 0 := by
  have hconst : scheme.subsetShares ∅ =
      fun _ : scheme.Ω ↦ (default : ∀ q : (∅ : Finset P), scheme.Share q.1) :=
    funext fun _ ↦ Subsingleton.elim _ _
  rw [hconst, shannonEntropyRVReal_const]

/-- Subset monotonicity of coalition share entropy: `A ⊆ B` implies `H(Y_A) ≤ H(Y_B)`. -/
lemma shannonEntropy_subsetShares_mono {Γ : AccessStructure P}
    (scheme : SecretSharingScheme Γ) {A B : Finset P} (hAB : A ⊆ B) :
    shannonEntropyRVReal (scheme.subsetShares A) scheme.prob ≤
      shannonEntropyRVReal (scheme.subsetShares B) scheme.prob := by
  let proj : (∀ q : B, scheme.Share q.1) → ∀ q : A, scheme.Share q.1 :=
    fun s q ↦ s ⟨q.1, hAB q.2⟩
  have hcomp : scheme.subsetShares A = proj ∘ scheme.subsetShares B := rfl
  rw [hcomp]
  exact shannonEntropyRVReal_comp_le AEMeasurable.of_discrete Measurable.of_discrete

/-- Monotonicity of joint `(S, Y_A)` entropy: `A ⊆ B` implies `H(S, Y_A) ≤ H(S, Y_B)`. -/
lemma shannonEntropy_secret_subsetShares_mono {Γ : AccessStructure P}
    (scheme : SecretSharingScheme Γ) {A B : Finset P} (hAB : A ⊆ B) :
    shannonEntropyRVReal (fun ω ↦ (scheme.secretRV ω, scheme.subsetShares A ω)) scheme.prob ≤
      shannonEntropyRVReal (fun ω ↦ (scheme.secretRV ω, scheme.subsetShares B ω))
        scheme.prob := by
  let proj : scheme.Secret × (∀ q : B, scheme.Share q.1) →
      scheme.Secret × (∀ q : A, scheme.Share q.1) :=
    fun ⟨s, sB⟩ ↦ (s, fun q ↦ sB ⟨q.1, hAB q.2⟩)
  have hcomp : (fun ω ↦ (scheme.secretRV ω, scheme.subsetShares A ω)) =
      proj ∘ (fun ω ↦ (scheme.secretRV ω, scheme.subsetShares B ω)) := rfl
  rw [hcomp]
  exact shannonEntropyRVReal_comp_le AEMeasurable.of_discrete Measurable.of_discrete

/-- Singleton share entropy is bounded above by `max_q log |Share q|`. -/
lemma shannonEntropy_subsetShares_singleton_le [Fintype P] [Nonempty P] {Γ : AccessStructure P}
    (scheme : SecretSharingScheme Γ) (p : P) :
    shannonEntropyRVReal (scheme.subsetShares {p}) scheme.prob ≤
      Finset.sup' Finset.univ Finset.univ_nonempty
        (fun q : P ↦ Real.log (Fintype.card (scheme.Share q))) := by
  let fromOne : scheme.Share p → ∀ q : ({p} : Finset P), scheme.Share q.1 :=
    fun s q ↦ (mem_singleton.mp q.2).symm ▸ s
  have hcomp : scheme.subsetShares {p} = fromOne ∘ scheme.shareRV p := by
    ext ω ⟨q, hq⟩
    have hqp : q = p := mem_singleton.mp hq
    subst hqp
    rfl
  have h1 : shannonEntropyRVReal (scheme.subsetShares {p}) scheme.prob ≤
      shannonEntropyRVReal (scheme.shareRV p) scheme.prob := by
    rw [hcomp]
    exact shannonEntropyRVReal_comp_le AEMeasurable.of_discrete Measurable.of_discrete
  have h2 : shannonEntropyRVReal (scheme.shareRV p) scheme.prob ≤
      Real.log (Fintype.card (scheme.Share p)) :=
    shannonEntropyReal_le_log_card _
  exact h1.trans <| h2.trans <|
    Finset.le_sup' (fun q : P ↦ Real.log (Fintype.card (scheme.Share q))) (mem_univ p)

/-- For qualified `U ∈ Γ`, `H(S, Y_U) = H(Y_U)`. -/
lemma shannonEntropy_secret_subsetShares_of_mem {Γ : AccessStructure P}
    (scheme : SecretSharingScheme Γ) {U : Finset P} (hU : U ∈ Γ) :
    shannonEntropyRVReal (fun ω ↦ (scheme.secretRV ω, scheme.subsetShares U ω)) scheme.prob =
      shannonEntropyRVReal (scheme.subsetShares U) scheme.prob := by
  rw [shannonEntropyRVReal_prod_eq_right AEMeasurable.of_discrete AEMeasurable.of_discrete,
    scheme.correct_subsetShares hU, add_zero]

/-- For unqualified `U ∉ Γ`, `H(S, Y_U) = H(Y_U) + H(S)`. -/
lemma shannonEntropy_secret_subsetShares_of_notMem {Γ : AccessStructure P}
    (scheme : SecretSharingScheme Γ) {U : Finset P} (hU : U ∉ Γ) :
    shannonEntropyRVReal (fun ω ↦ (scheme.secretRV ω, scheme.subsetShares U ω)) scheme.prob =
      shannonEntropyRVReal (scheme.subsetShares U) scheme.prob +
        shannonEntropyRVReal scheme.secretRV scheme.prob := by
  rw [shannonEntropyRVReal_prod_eq_right AEMeasurable.of_discrete AEMeasurable.of_discrete,
    scheme.secret_indep_subsetShares hU]

/-- Submodularity of coalition share entropy: `H(Y_{A ∪ B}) + H(Y_{A ∩ B}) ≤ H(Y_A) + H(Y_B)`. -/
lemma shannonEntropy_subsetShares_submod {Γ : AccessStructure P}
    (scheme : SecretSharingScheme Γ) (A B : Finset P) :
    shannonEntropyRVReal (scheme.subsetShares (A ∪ B)) scheme.prob +
        shannonEntropyRVReal (scheme.subsetShares (A ∩ B)) scheme.prob ≤
      shannonEntropyRVReal (scheme.subsetShares A) scheme.prob +
        shannonEntropyRVReal (scheme.subsetShares B) scheme.prob := by
  have hnn := condMutualInfoRVReal_nonneg (U := scheme.subsetShares A)
    (V := scheme.subsetShares B) (W := scheme.subsetShares (A ∩ B)) (P := scheme.prob)
    AEMeasurable.of_discrete AEMeasurable.of_discrete AEMeasurable.of_discrete
  rw [condMutualInfoRVReal_eq_joint AEMeasurable.of_discrete AEMeasurable.of_discrete
    AEMeasurable.of_discrete] at hnn
  have hAW :
      shannonEntropyRVReal (fun ω ↦ (scheme.subsetShares A ω, scheme.subsetShares (A ∩ B) ω))
        scheme.prob = shannonEntropyRVReal (scheme.subsetShares A) scheme.prob :=
    shannonEntropyRVReal_eq_of_factor (fun s ↦ (s, fun q ↦ s ⟨q.1, (mem_inter.mp q.2).1⟩))
      (fun p ↦ p.1) rfl rfl
  have hBW :
      shannonEntropyRVReal (fun ω ↦ (scheme.subsetShares B ω, scheme.subsetShares (A ∩ B) ω))
        scheme.prob = shannonEntropyRVReal (scheme.subsetShares B) scheme.prob :=
    shannonEntropyRVReal_eq_of_factor (fun s ↦ (s, fun q ↦ s ⟨q.1, (mem_inter.mp q.2).2⟩))
      (fun p ↦ p.1) rfl rfl
  have hABW :
      shannonEntropyRVReal
        (fun ω ↦ ((scheme.subsetShares A ω, scheme.subsetShares B ω),
          scheme.subsetShares (A ∩ B) ω)) scheme.prob =
        shannonEntropyRVReal (scheme.subsetShares (A ∪ B)) scheme.prob :=
    shannonEntropyRVReal_eq_of_factor
      (fun s ↦ ((fun q ↦ s ⟨q.1, mem_union_left B q.2⟩,
          fun q ↦ s ⟨q.1, mem_union_right A q.2⟩),
        fun q ↦ s ⟨q.1, mem_union_left B (mem_inter.mp q.2).1⟩))
      (fun ⟨⟨sA, sB⟩, _⟩ q ↦
        if hqA : q.1 ∈ A then sA ⟨q.1, hqA⟩
        else sB ⟨q.1, (mem_union.mp q.2).resolve_left hqA⟩)
      rfl (funext fun ω ↦ funext fun ⟨q, hq⟩ ↦ by by_cases hqA : q ∈ A <;> simp [hqA])
  linarith

/-- Submodularity of joint secret-and-share entropy:
`H(S, Y_{A ∪ B}) + H(S, Y_{A ∩ B}) ≤ H(S, Y_A) + H(S, Y_B)`. -/
lemma shannonEntropy_secret_subsetShares_submod {Γ : AccessStructure P}
    (scheme : SecretSharingScheme Γ) (A B : Finset P) :
    shannonEntropyRVReal (fun ω ↦ (scheme.secretRV ω, scheme.subsetShares (A ∪ B) ω))
        scheme.prob +
      shannonEntropyRVReal (fun ω ↦ (scheme.secretRV ω, scheme.subsetShares (A ∩ B) ω))
        scheme.prob ≤
      shannonEntropyRVReal (fun ω ↦ (scheme.secretRV ω, scheme.subsetShares A ω)) scheme.prob +
        shannonEntropyRVReal
          (fun ω ↦ (scheme.secretRV ω, scheme.subsetShares B ω)) scheme.prob := by
  have hnn := condMutualInfoRVReal_nonneg (U := scheme.subsetShares A)
    (V := scheme.subsetShares B)
    (W := fun ω ↦ (scheme.secretRV ω, scheme.subsetShares (A ∩ B) ω)) (P := scheme.prob)
    AEMeasurable.of_discrete AEMeasurable.of_discrete AEMeasurable.of_discrete
  rw [condMutualInfoRVReal_eq_joint AEMeasurable.of_discrete AEMeasurable.of_discrete
    AEMeasurable.of_discrete] at hnn
  have hAW :
      shannonEntropyRVReal
        (fun ω ↦ (scheme.subsetShares A ω, (scheme.secretRV ω, scheme.subsetShares (A ∩ B) ω)))
        scheme.prob =
        shannonEntropyRVReal (fun ω ↦ (scheme.secretRV ω, scheme.subsetShares A ω)) scheme.prob :=
    shannonEntropyRVReal_eq_of_factor
      (fun ⟨s, sA⟩ ↦ (sA, (s, fun q ↦ sA ⟨q.1, (mem_inter.mp q.2).1⟩)))
      (fun ⟨sA, s, _⟩ ↦ (s, sA)) rfl rfl
  have hBW :
      shannonEntropyRVReal
        (fun ω ↦ (scheme.subsetShares B ω, (scheme.secretRV ω, scheme.subsetShares (A ∩ B) ω)))
        scheme.prob =
        shannonEntropyRVReal (fun ω ↦ (scheme.secretRV ω, scheme.subsetShares B ω)) scheme.prob :=
    shannonEntropyRVReal_eq_of_factor
      (fun ⟨s, sB⟩ ↦ (sB, (s, fun q ↦ sB ⟨q.1, (mem_inter.mp q.2).2⟩)))
      (fun ⟨sB, s, _⟩ ↦ (s, sB)) rfl rfl
  have hABW :
      shannonEntropyRVReal
        (fun ω ↦ ((scheme.subsetShares A ω, scheme.subsetShares B ω),
          (scheme.secretRV ω, scheme.subsetShares (A ∩ B) ω))) scheme.prob =
        shannonEntropyRVReal (fun ω ↦ (scheme.secretRV ω, scheme.subsetShares (A ∪ B) ω))
          scheme.prob :=
    shannonEntropyRVReal_eq_of_factor
      (fun ⟨s, sAB⟩ ↦
        ((fun q ↦ sAB ⟨q.1, mem_union_left B q.2⟩, fun q ↦ sAB ⟨q.1, mem_union_right A q.2⟩),
          (s, fun q ↦ sAB ⟨q.1, mem_union_left B (mem_inter.mp q.2).1⟩)))
      (fun ⟨⟨sA, sB⟩, s, _⟩ ↦
        (s, fun q ↦
          if hqA : q.1 ∈ A then sA ⟨q.1, hqA⟩
          else sB ⟨q.1, (mem_union.mp q.2).resolve_left hqA⟩))
      rfl (funext fun ω ↦ Prod.ext rfl (funext fun ⟨q, hq⟩ ↦ by
        by_cases hqA : q ∈ A
        · change scheme.subsetShares (A ∪ B) ω ⟨q, hq⟩ =
              if hqA' : q ∈ A then scheme.subsetShares A ω ⟨q, hqA'⟩
              else scheme.subsetShares B ω ⟨q, (mem_union.mp hq).resolve_left hqA'⟩
          split_ifs
          rfl
        · change scheme.subsetShares (A ∪ B) ω ⟨q, hq⟩ =
              if hqA' : q ∈ A then scheme.subsetShares A ω ⟨q, hqA'⟩
              else scheme.subsetShares B ω ⟨q, (mem_union.mp hq).resolve_left hqA'⟩
          split_ifs
          rfl))
  linarith

/-- Convert a scheme-wise `3 * H(S) ≤ 2 * max_q log |Share q|` bound into `ρ*(Γ) ≤ 2/3`. -/
lemma rate_le_two_thirds_of_mul [Fintype P] [Nonempty P] {Γ : AccessStructure P}
    (hConn : ∀ p : P, Γ.IsEssential p)
    (hmul : ∀ scheme : SecretSharingScheme Γ,
      3 * shannonEntropyRVReal scheme.secretRV scheme.prob ≤
        2 * Finset.sup' Finset.univ Finset.univ_nonempty
          (fun q : P ↦ Real.log (Fintype.card (scheme.Share q)))) :
    optimalInfoRate Γ ≤ (2 : ℝ) / 3 := by
  refine optimalInfoRate_le (by norm_num) fun scheme ↦ ?_
  obtain ⟨p₀⟩ := ‹Nonempty P›
  obtain ⟨M₀, hM₀, hp₀M₀⟩ := (isEssential_iff_exists_minimalAuthorized Γ p₀).mp (hConn p₀)
  have hden_pos : 0 < Finset.sup' Finset.univ Finset.univ_nonempty
      (fun q : P ↦ Real.log (Fintype.card (scheme.Share q))) :=
    lt_of_lt_of_le scheme.log_card_secret_pos
      ((scheme.log_card_secret_le_log_card_share hM₀ hp₀M₀).trans
        (Finset.le_sup' (fun q : P ↦ Real.log (Fintype.card (scheme.Share q))) (mem_univ p₀)))
  rw [scheme.infoRate_eq_entropy_div, div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 3)]
  linarith [hmul scheme]

end SubsetShareEntropy

section ObstructionBounds

variable {P : Type*} [DecidableEq P]

private noncomputable def shareImg {Γ : AccessStructure P} (scheme : SecretSharingScheme Γ)
    {n : ℕ} (p : Fin n → P) (S : Finset (Fin n)) : ℝ :=
  shannonEntropyRVReal (scheme.subsetShares (S.image p)) scheme.prob

private noncomputable def secretShareImg {Γ : AccessStructure P}
    (scheme : SecretSharingScheme Γ) {n : ℕ} (p : Fin n → P) (S : Finset (Fin n)) : ℝ :=
  shannonEntropyRVReal (fun ω ↦ (scheme.secretRV ω, scheme.subsetShares (S.image p) ω))
    scheme.prob

private lemma shareImg_mono {Γ : AccessStructure P} (scheme : SecretSharingScheme Γ)
    {n : ℕ} (p : Fin n → P) {A B : Finset (Fin n)} (hAB : A ⊆ B) :
    shareImg scheme p A ≤ shareImg scheme p B :=
  shannonEntropy_subsetShares_mono scheme (image_subset_image hAB)

private lemma secretShareImg_mono {Γ : AccessStructure P} (scheme : SecretSharingScheme Γ)
    {n : ℕ} (p : Fin n → P) {A B : Finset (Fin n)} (hAB : A ⊆ B) :
    secretShareImg scheme p A ≤ secretShareImg scheme p B :=
  shannonEntropy_secret_subsetShares_mono scheme (image_subset_image hAB)

private lemma shareImg_submod {Γ : AccessStructure P} (scheme : SecretSharingScheme Γ)
    {n : ℕ} {p : Fin n → P} (hp : Function.Injective p) (A B : Finset (Fin n)) :
    shareImg scheme p (A ∪ B) + shareImg scheme p (A ∩ B) ≤
      shareImg scheme p A + shareImg scheme p B := by
  dsimp only [shareImg]
  rw [image_union, image_inter _ _ hp]
  exact shannonEntropy_subsetShares_submod scheme (A.image p) (B.image p)

private lemma secretShareImg_submod {Γ : AccessStructure P} (scheme : SecretSharingScheme Γ)
    {n : ℕ} {p : Fin n → P} (hp : Function.Injective p) (A B : Finset (Fin n)) :
    secretShareImg scheme p (A ∪ B) + secretShareImg scheme p (A ∩ B) ≤
      secretShareImg scheme p A + secretShareImg scheme p B := by
  dsimp only [secretShareImg]
  rw [image_union, image_inter _ _ hp]
  exact shannonEntropy_secret_subsetShares_submod scheme (A.image p) (B.image p)

private lemma secretShareImg_of_mem {Γ : AccessStructure P} (scheme : SecretSharingScheme Γ)
    {n : ℕ} (p : Fin n → P) {S : Finset (Fin n)} (hq : S.image p ∈ Γ) :
    secretShareImg scheme p S = shareImg scheme p S :=
  shannonEntropy_secret_subsetShares_of_mem scheme hq

private lemma secretShareImg_of_notMem {Γ : AccessStructure P} (scheme : SecretSharingScheme Γ)
    {n : ℕ} (p : Fin n → P) {S : Finset (Fin n)} (hnq : S.image p ∉ Γ) :
    secretShareImg scheme p S =
      shareImg scheme p S + shannonEntropyRVReal scheme.secretRV scheme.prob :=
  shannonEntropy_secret_subsetShares_of_notMem scheme hnq

private lemma shareImg_empty {Γ : AccessStructure P} (scheme : SecretSharingScheme Γ)
    {n : ℕ} (p : Fin n → P) :
    shareImg scheme p ∅ = 0 := by
  dsimp only [shareImg]
  rw [image_empty]
  exact shannonEntropy_subsetShares_empty scheme

private lemma shareImg_singleton {Γ : AccessStructure P} (scheme : SecretSharingScheme Γ)
    {n : ℕ} (p : Fin n → P) (i : Fin n) :
    shareImg scheme p {i} = shannonEntropyRVReal (scheme.subsetShares {p i}) scheme.prob := by
  dsimp only [shareImg]
  rw [image_singleton]

/-- Five-participant Shannon obstruction for Lemma 4.3 (`k = 3`, Case A):
if `{p0, p1, p2}, {p0, p3, p4}, {p1, p3, p4} ∈ Γ` and `{p0, p1, p4}, {p0, p2, p4} ∉ Γ`, then
`3 * H(S) ≤ H(Y_{p1}) + H(Y_{p3})`. -/
lemma caseA_mul_secret_le [Fintype P] {Γ : AccessStructure P} (scheme : SecretSharingScheme Γ)
    (hHom : IsKHomogeneous 3 Γ) {p : Fin 5 → P} (hp : Function.Injective p)
    (hq012 : ({p 0, p 1, p 2} : Finset P) ∈ Γ)
    (hq034 : ({p 0, p 3, p 4} : Finset P) ∈ Γ)
    (hq134 : ({p 1, p 3, p 4} : Finset P) ∈ Γ)
    (hn014 : ({p 0, p 1, p 4} : Finset P) ∉ Γ)
    (hn024 : ({p 0, p 2, p 4} : Finset P) ∉ Γ) :
    3 * shannonEntropyRVReal scheme.secretRV scheme.prob ≤
      shannonEntropyRVReal (scheme.subsetShares {p 1}) scheme.prob +
        shannonEntropyRVReal (scheme.subsetShares {p 3}) scheme.prob := by
  let H := shareImg scheme p
  let HS := secretShareImg scheme p
  have hEmpty : H ∅ = 0 := shareImg_empty scheme p
  have hq0124 : ({0, 1, 2, 4} : Finset (Fin 5)).image p ∈ Γ :=
    Γ.mono (by simp [image_insert, image_singleton]) hq012
  have hq01234 : ({0, 1, 2, 3, 4} : Finset (Fin 5)).image p ∈ Γ :=
    Γ.mono (by simp [image_insert, image_singleton]) hq012
  have hq0134 : ({0, 1, 3, 4} : Finset (Fin 5)).image p ∈ Γ :=
    Γ.mono (by simp [image_insert, image_singleton]) hq034
  have hq0234 : ({0, 2, 3, 4} : Finset (Fin 5)).image p ∈ Γ :=
    Γ.mono (by simp [image_insert, image_singleton]) hq034
  have hq034' : ({0, 3, 4} : Finset (Fin 5)).image p ∈ Γ := by
    simpa [image_insert, image_singleton] using hq034
  have hq134' : ({1, 3, 4} : Finset (Fin 5)).image p ∈ Γ := by
    simpa [image_insert, image_singleton] using hq134
  have hn014' : ({0, 1, 4} : Finset (Fin 5)).image p ∉ Γ := by
    simpa [image_insert, image_singleton] using hn014
  have hn024' : ({0, 2, 4} : Finset (Fin 5)).image p ∉ Γ := by
    simpa [image_insert, image_singleton] using hn024
  have hn34 : ({3, 4} : Finset (Fin 5)).image p ∉ Γ := by
    apply hHom.card_lt_notMem
    rw [card_image_of_injective _ hp]
    decide
  have hm1 : H {0, 2, 3, 4} ≤ H {0, 1, 2, 3, 4} := shareImg_mono scheme p (by decide)
  have hm2 : H {0, 1, 2, 4} ≤ H {0, 1, 2, 3, 4} := shareImg_mono scheme p (by decide)
  have hs3 : H {0, 3} + H ∅ ≤ H {0} + H {3} := by
    have h := shareImg_submod scheme hp {0} {3}
    rwa [show ({0} : Finset (Fin 5)) ∪ {3} = {0, 3} by decide,
      show ({0} : Finset (Fin 5)) ∩ {3} = ∅ by decide] at h
  have hs4 : H {1, 3} + H ∅ ≤ H {1} + H {3} := by
    have h := shareImg_submod scheme hp {1} {3}
    rwa [show ({1} : Finset (Fin 5)) ∪ {3} = {1, 3} by decide,
      show ({1} : Finset (Fin 5)) ∩ {3} = ∅ by decide] at h
  have hs5 : H {0, 3, 4} + H {0} ≤ H {0, 3} + H {0, 4} := by
    have h := shareImg_submod scheme hp {0, 3} {0, 4}
    rwa [show ({0, 3} : Finset (Fin 5)) ∪ {0, 4} = {0, 3, 4} by decide,
      show ({0, 3} : Finset (Fin 5)) ∩ {0, 4} = {0} by decide] at h
  have hs6 : H {1, 3, 4} + H {3} ≤ H {1, 3} + H {3, 4} := by
    have h := shareImg_submod scheme hp {1, 3} {3, 4}
    rwa [show ({1, 3} : Finset (Fin 5)) ∪ {3, 4} = {1, 3, 4} by decide,
      show ({1, 3} : Finset (Fin 5)) ∩ {3, 4} = {3} by decide] at h
  have hs7 : H {0, 1, 2, 4} + H {0, 4} ≤ H {0, 1, 4} + H {0, 2, 4} := by
    have h := shareImg_submod scheme hp {0, 1, 4} {0, 2, 4}
    rwa [show ({0, 1, 4} : Finset (Fin 5)) ∪ {0, 2, 4} = {0, 1, 2, 4} by decide,
      show ({0, 1, 4} : Finset (Fin 5)) ∩ {0, 2, 4} = {0, 4} by decide] at h
  have hs8 : HS {0, 1, 2, 3, 4} + HS {0, 1, 4} ≤ HS {0, 1, 2, 4} + HS {0, 1, 3, 4} := by
    have h := secretShareImg_submod scheme hp {0, 1, 2, 4} {0, 1, 3, 4}
    rwa [show ({0, 1, 2, 4} : Finset (Fin 5)) ∪ {0, 1, 3, 4} = {0, 1, 2, 3, 4} by decide,
      show ({0, 1, 2, 4} : Finset (Fin 5)) ∩ {0, 1, 3, 4} = {0, 1, 4} by decide] at h
  have hs9 : HS {0, 1, 2, 3, 4} + HS {0, 2, 4} ≤ HS {0, 1, 2, 4} + HS {0, 2, 3, 4} := by
    have h := secretShareImg_submod scheme hp {0, 1, 2, 4} {0, 2, 3, 4}
    rwa [show ({0, 1, 2, 4} : Finset (Fin 5)) ∪ {0, 2, 3, 4} = {0, 1, 2, 3, 4} by decide,
      show ({0, 1, 2, 4} : Finset (Fin 5)) ∩ {0, 2, 3, 4} = {0, 2, 4} by decide] at h
  have hs10 : HS {0, 1, 3, 4} + HS {3, 4} ≤ HS {0, 3, 4} + HS {1, 3, 4} := by
    have h := secretShareImg_submod scheme hp {0, 3, 4} {1, 3, 4}
    rwa [show ({0, 3, 4} : Finset (Fin 5)) ∪ {1, 3, 4} = {0, 1, 3, 4} by decide,
      show ({0, 3, 4} : Finset (Fin 5)) ∩ {1, 3, 4} = {3, 4} by decide] at h
  dsimp only [H, HS] at *
  rw [secretShareImg_of_mem scheme p hq01234, secretShareImg_of_notMem scheme p hn014',
    secretShareImg_of_mem scheme p hq0124, secretShareImg_of_mem scheme p hq0134] at hs8
  rw [secretShareImg_of_mem scheme p hq01234, secretShareImg_of_notMem scheme p hn024',
    secretShareImg_of_mem scheme p hq0124, secretShareImg_of_mem scheme p hq0234] at hs9
  rw [secretShareImg_of_mem scheme p hq0134, secretShareImg_of_notMem scheme p hn34,
    secretShareImg_of_mem scheme p hq034', secretShareImg_of_mem scheme p hq134'] at hs10
  have h1 : shareImg scheme p {1} =
      shannonEntropyRVReal (scheme.subsetShares {p 1}) scheme.prob :=
    shareImg_singleton scheme p 1
  have h3 : shareImg scheme p {3} =
      shannonEntropyRVReal (scheme.subsetShares {p 3}) scheme.prob :=
    shareImg_singleton scheme p 3
  linarith

/-- Six-participant Shannon obstruction for Lemma 4.3 (`k = 3`, Case B):
if `{p0, p1, p2}, {p0, p1, p3}, {p1, p2, p3}, {p0, p4, p5} ∈ Γ` and
`{p0, p1, p4}, {p1, p2, p4, p5}, {p1, p3, p4, p5} ∉ Γ`, then
`6 * H(S) ≤ 2 * H(Y_{p0}) + H(Y_{p2}) + H(Y_{p3})`. -/
lemma caseB_mul_secret_le {Γ : AccessStructure P} (scheme : SecretSharingScheme Γ)
    {p : Fin 6 → P} (hp : Function.Injective p)
    (hq012 : ({p 0, p 1, p 2} : Finset P) ∈ Γ)
    (hq013 : ({p 0, p 1, p 3} : Finset P) ∈ Γ)
    (hq123 : ({p 1, p 2, p 3} : Finset P) ∈ Γ)
    (hq045 : ({p 0, p 4, p 5} : Finset P) ∈ Γ)
    (hn014 : ({p 0, p 1, p 4} : Finset P) ∉ Γ)
    (hn1245 : ({p 1, p 2, p 4, p 5} : Finset P) ∉ Γ)
    (hn1345 : ({p 1, p 3, p 4, p 5} : Finset P) ∉ Γ) :
    6 * shannonEntropyRVReal scheme.secretRV scheme.prob ≤
      2 * shannonEntropyRVReal (scheme.subsetShares {p 0}) scheme.prob +
        shannonEntropyRVReal (scheme.subsetShares {p 2}) scheme.prob +
        shannonEntropyRVReal (scheme.subsetShares {p 3}) scheme.prob := by
  let H := shareImg scheme p
  let HS := secretShareImg scheme p
  have hEmpty : H ∅ = 0 := shareImg_empty scheme p
  have hq0124 : ({0, 1, 2, 4} : Finset (Fin 6)).image p ∈ Γ :=
    Γ.mono (by simp [image_insert, image_singleton]) hq012
  have hq0134 : ({0, 1, 3, 4} : Finset (Fin 6)).image p ∈ Γ :=
    Γ.mono (by simp [image_insert, image_singleton]) hq013
  have hq0145 : ({0, 1, 4, 5} : Finset (Fin 6)).image p ∈ Γ :=
    Γ.mono (by simp [image_insert, image_singleton]) hq045
  have hq01245 : ({0, 1, 2, 4, 5} : Finset (Fin 6)).image p ∈ Γ :=
    Γ.mono (by simp [image_insert, image_singleton]) hq012
  have hq01345 : ({0, 1, 3, 4, 5} : Finset (Fin 6)).image p ∈ Γ :=
    Γ.mono (by simp [image_insert, image_singleton]) hq013
  have hq12345 : ({1, 2, 3, 4, 5} : Finset (Fin 6)).image p ∈ Γ :=
    Γ.mono (by simp [image_insert, image_singleton]) hq123
  have hq012345 : ({0, 1, 2, 3, 4, 5} : Finset (Fin 6)).image p ∈ Γ :=
    Γ.mono (by simp [image_insert, image_singleton]) hq012
  have hn014' : ({0, 1, 4} : Finset (Fin 6)).image p ∉ Γ := by
    simpa [image_insert, image_singleton] using hn014
  have hn1245' : ({1, 2, 4, 5} : Finset (Fin 6)).image p ∉ Γ := by
    simpa [image_insert, image_singleton] using hn1245
  have hn1345' : ({1, 3, 4, 5} : Finset (Fin 6)).image p ∉ Γ := by
    simpa [image_insert, image_singleton] using hn1345
  have hm1 : H {1, 2, 3, 4, 5} ≤ H {0, 1, 2, 3, 4, 5} := shareImg_mono scheme p (by decide)
  have hm2 : H {0, 1, 3, 4, 5} ≤ H {0, 1, 2, 3, 4, 5} := shareImg_mono scheme p (by decide)
  have hm3 : H {0, 1, 2, 4, 5} ≤ H {0, 1, 2, 3, 4, 5} := shareImg_mono scheme p (by decide)
  have hs4 : H {0, 1} + H ∅ ≤ H {0} + H {1} := by
    have h := shareImg_submod scheme hp {0} {1}
    rwa [show ({0} : Finset (Fin 6)) ∪ {1} = {0, 1} by decide,
      show ({0} : Finset (Fin 6)) ∩ {1} = ∅ by decide] at h
  have hs5 : H {1, 2} + H ∅ ≤ H {1} + H {2} := by
    have h := shareImg_submod scheme hp {1} {2}
    rwa [show ({1} : Finset (Fin 6)) ∪ {2} = {1, 2} by decide,
      show ({1} : Finset (Fin 6)) ∩ {2} = ∅ by decide] at h
  have hs6 : H {1, 3} + H ∅ ≤ H {1} + H {3} := by
    have h := shareImg_submod scheme hp {1} {3}
    rwa [show ({1} : Finset (Fin 6)) ∪ {3} = {1, 3} by decide,
      show ({1} : Finset (Fin 6)) ∩ {3} = ∅ by decide] at h
  have hs7 : H {0, 1, 2} + H {1} ≤ H {0, 1} + H {1, 2} := by
    have h := shareImg_submod scheme hp {0, 1} {1, 2}
    rwa [show ({0, 1} : Finset (Fin 6)) ∪ {1, 2} = {0, 1, 2} by decide,
      show ({0, 1} : Finset (Fin 6)) ∩ {1, 2} = {1} by decide] at h
  have hs8 : H {0, 1, 3} + H {1} ≤ H {0, 1} + H {1, 3} := by
    have h := shareImg_submod scheme hp {0, 1} {1, 3}
    rwa [show ({0, 1} : Finset (Fin 6)) ∪ {1, 3} = {0, 1, 3} by decide,
      show ({0, 1} : Finset (Fin 6)) ∩ {1, 3} = {1} by decide] at h
  have hs9 : H {0, 1, 4} + H {1} ≤ H {0, 1} + H {1, 4} := by
    have h := shareImg_submod scheme hp {0, 1} {1, 4}
    rwa [show ({0, 1} : Finset (Fin 6)) ∪ {1, 4} = {0, 1, 4} by decide,
      show ({0, 1} : Finset (Fin 6)) ∩ {1, 4} = {1} by decide] at h
  have hs10 : H {0, 1, 2, 4} + H {0, 1} ≤ H {0, 1, 2} + H {0, 1, 4} := by
    have h := shareImg_submod scheme hp {0, 1, 2} {0, 1, 4}
    rwa [show ({0, 1, 2} : Finset (Fin 6)) ∪ {0, 1, 4} = {0, 1, 2, 4} by decide,
      show ({0, 1, 2} : Finset (Fin 6)) ∩ {0, 1, 4} = {0, 1} by decide] at h
  have hs11 : H {0, 1, 3, 4} + H {0, 1} ≤ H {0, 1, 3} + H {0, 1, 4} := by
    have h := shareImg_submod scheme hp {0, 1, 3} {0, 1, 4}
    rwa [show ({0, 1, 3} : Finset (Fin 6)) ∪ {0, 1, 4} = {0, 1, 3, 4} by decide,
      show ({0, 1, 3} : Finset (Fin 6)) ∩ {0, 1, 4} = {0, 1} by decide] at h
  have hs12 : H {0, 1, 4, 5} + H {1, 4} ≤ H {0, 1, 4} + H {1, 4, 5} := by
    have h := shareImg_submod scheme hp {0, 1, 4} {1, 4, 5}
    rwa [show ({0, 1, 4} : Finset (Fin 6)) ∪ {1, 4, 5} = {0, 1, 4, 5} by decide,
      show ({0, 1, 4} : Finset (Fin 6)) ∩ {1, 4, 5} = {1, 4} by decide] at h
  have hs13 : HS {0, 1, 2, 4, 5} + HS {0, 1, 4} ≤ HS {0, 1, 2, 4} + HS {0, 1, 4, 5} := by
    have h := secretShareImg_submod scheme hp {0, 1, 2, 4} {0, 1, 4, 5}
    rwa [show ({0, 1, 2, 4} : Finset (Fin 6)) ∪ {0, 1, 4, 5} = {0, 1, 2, 4, 5} by decide,
      show ({0, 1, 2, 4} : Finset (Fin 6)) ∩ {0, 1, 4, 5} = {0, 1, 4} by decide] at h
  have hs14 : HS {0, 1, 3, 4, 5} + HS {0, 1, 4} ≤ HS {0, 1, 3, 4} + HS {0, 1, 4, 5} := by
    have h := secretShareImg_submod scheme hp {0, 1, 3, 4} {0, 1, 4, 5}
    rwa [show ({0, 1, 3, 4} : Finset (Fin 6)) ∪ {0, 1, 4, 5} = {0, 1, 3, 4, 5} by decide,
      show ({0, 1, 3, 4} : Finset (Fin 6)) ∩ {0, 1, 4, 5} = {0, 1, 4} by decide] at h
  have hs15 : H {1, 2, 3, 4, 5} + H {1, 4, 5} ≤ H {1, 2, 4, 5} + H {1, 3, 4, 5} := by
    have h := shareImg_submod scheme hp {1, 2, 4, 5} {1, 3, 4, 5}
    rwa [show ({1, 2, 4, 5} : Finset (Fin 6)) ∪ {1, 3, 4, 5} = {1, 2, 3, 4, 5} by decide,
      show ({1, 2, 4, 5} : Finset (Fin 6)) ∩ {1, 3, 4, 5} = {1, 4, 5} by decide] at h
  have hs16 :
      HS {0, 1, 2, 3, 4, 5} + HS {1, 2, 4, 5} ≤ HS {0, 1, 2, 4, 5} + HS {1, 2, 3, 4, 5} := by
    have h := secretShareImg_submod scheme hp {0, 1, 2, 4, 5} {1, 2, 3, 4, 5}
    rwa [show ({0, 1, 2, 4, 5} : Finset (Fin 6)) ∪ {1, 2, 3, 4, 5} = {0, 1, 2, 3, 4, 5} by decide,
      show ({0, 1, 2, 4, 5} : Finset (Fin 6)) ∩ {1, 2, 3, 4, 5} = {1, 2, 4, 5} by decide] at h
  have hs17 :
      HS {0, 1, 2, 3, 4, 5} + HS {1, 3, 4, 5} ≤ HS {0, 1, 3, 4, 5} + HS {1, 2, 3, 4, 5} := by
    have h := secretShareImg_submod scheme hp {0, 1, 3, 4, 5} {1, 2, 3, 4, 5}
    rwa [show ({0, 1, 3, 4, 5} : Finset (Fin 6)) ∪ {1, 2, 3, 4, 5} = {0, 1, 2, 3, 4, 5} by decide,
      show ({0, 1, 3, 4, 5} : Finset (Fin 6)) ∩ {1, 2, 3, 4, 5} = {1, 3, 4, 5} by decide] at h
  dsimp only [H, HS] at *
  rw [secretShareImg_of_mem scheme p hq01245, secretShareImg_of_notMem scheme p hn014',
    secretShareImg_of_mem scheme p hq0124, secretShareImg_of_mem scheme p hq0145] at hs13
  rw [secretShareImg_of_mem scheme p hq01345, secretShareImg_of_notMem scheme p hn014',
    secretShareImg_of_mem scheme p hq0134, secretShareImg_of_mem scheme p hq0145] at hs14
  rw [secretShareImg_of_mem scheme p hq012345, secretShareImg_of_notMem scheme p hn1245',
    secretShareImg_of_mem scheme p hq01245, secretShareImg_of_mem scheme p hq12345] at hs16
  rw [secretShareImg_of_mem scheme p hq012345, secretShareImg_of_notMem scheme p hn1345',
    secretShareImg_of_mem scheme p hq01345, secretShareImg_of_mem scheme p hq12345] at hs17
  have h0 : shareImg scheme p {0} =
      shannonEntropyRVReal (scheme.subsetShares {p 0}) scheme.prob :=
    shareImg_singleton scheme p 0
  have h2 : shareImg scheme p {2} =
      shannonEntropyRVReal (scheme.subsetShares {p 2}) scheme.prob :=
    shareImg_singleton scheme p 2
  have h3 : shareImg scheme p {3} =
      shannonEntropyRVReal (scheme.subsetShares {p 3}) scheme.prob :=
    shareImg_singleton scheme p 3
  linarith

/-- Five-participant Shannon obstruction `H` for `threshold_of_k_eq_three`:
if `{p0, p1, p3}, {p0, p1, p4}, {p1, p2, p3} ∈ Γ` and `{p1, p2, p4}, {p1, p3, p4} ∉ Γ`, then
`3 * H(S) ≤ H(Y_{p0}) + H(Y_{p3})`. -/
lemma obstructionH_mul_secret_le [Fintype P] {Γ : AccessStructure P}
    (scheme : SecretSharingScheme Γ)
    (hHom : IsKHomogeneous 3 Γ) {p : Fin 5 → P} (hp : Function.Injective p)
    (hq013 : ({p 0, p 1, p 3} : Finset P) ∈ Γ)
    (hq014 : ({p 0, p 1, p 4} : Finset P) ∈ Γ)
    (hq123 : ({p 1, p 2, p 3} : Finset P) ∈ Γ)
    (hn124 : ({p 1, p 2, p 4} : Finset P) ∉ Γ)
    (hn134 : ({p 1, p 3, p 4} : Finset P) ∉ Γ) :
    3 * shannonEntropyRVReal scheme.secretRV scheme.prob ≤
      shannonEntropyRVReal (scheme.subsetShares {p 0}) scheme.prob +
        shannonEntropyRVReal (scheme.subsetShares {p 3}) scheme.prob := by
  let H := shareImg scheme p
  let HS := secretShareImg scheme p
  have hEmpty : H ∅ = 0 := shareImg_empty scheme p
  have hq013' : ({0, 1, 3} : Finset (Fin 5)).image p ∈ Γ := by
    simpa [image_insert, image_singleton] using hq013
  have hq014' : ({0, 1, 4} : Finset (Fin 5)).image p ∈ Γ := by
    simpa [image_insert, image_singleton] using hq014
  have hq0124 : ({0, 1, 2, 4} : Finset (Fin 5)).image p ∈ Γ :=
    Γ.mono (by simp [image_insert, image_singleton]) hq014
  have hq0134 : ({0, 1, 3, 4} : Finset (Fin 5)).image p ∈ Γ :=
    Γ.mono (by simp [image_insert, image_singleton]) hq013
  have hq1234 : ({1, 2, 3, 4} : Finset (Fin 5)).image p ∈ Γ :=
    Γ.mono (by simp [image_insert, image_singleton]) hq123
  have hq01234 : ({0, 1, 2, 3, 4} : Finset (Fin 5)).image p ∈ Γ :=
    Γ.mono (by simp [image_insert, image_singleton]) hq013
  have hn01 : ({0, 1} : Finset (Fin 5)).image p ∉ Γ := by
    apply hHom.card_lt_notMem
    rw [card_image_of_injective _ hp]
    decide
  have hn124' : ({1, 2, 4} : Finset (Fin 5)).image p ∉ Γ := by
    simpa [image_insert, image_singleton] using hn124
  have hn134' : ({1, 3, 4} : Finset (Fin 5)).image p ∉ Γ := by
    simpa [image_insert, image_singleton] using hn134
  have hm1 : H {1, 2, 3, 4} ≤ H {0, 1, 2, 3, 4} := shareImg_mono scheme p (by decide)
  have hm2 : H {0, 1, 2, 4} ≤ H {0, 1, 2, 3, 4} := shareImg_mono scheme p (by decide)
  have hs3 : H {0, 1, 4} + H {4} ≤ H {0, 4} + H {1, 4} := by
    have h := shareImg_submod scheme hp {0, 4} {1, 4}
    rwa [show ({0, 4} : Finset (Fin 5)) ∪ {1, 4} = {0, 1, 4} by decide,
      show ({0, 4} : Finset (Fin 5)) ∩ {1, 4} = {4} by decide] at h
  have hs4 : HS {0, 1, 2, 3, 4} + HS {1, 3, 4} ≤ HS {0, 1, 3, 4} + HS {1, 2, 3, 4} := by
    have h := secretShareImg_submod scheme hp {0, 1, 3, 4} {1, 2, 3, 4}
    rwa [show ({0, 1, 3, 4} : Finset (Fin 5)) ∪ {1, 2, 3, 4} = {0, 1, 2, 3, 4} by decide,
      show ({0, 1, 3, 4} : Finset (Fin 5)) ∩ {1, 2, 3, 4} = {1, 3, 4} by decide] at h
  have hs5 : H {0, 1, 3} + H {1} ≤ H {0, 1} + H {1, 3} := by
    have h := shareImg_submod scheme hp {0, 1} {1, 3}
    rwa [show ({0, 1} : Finset (Fin 5)) ∪ {1, 3} = {0, 1, 3} by decide,
      show ({0, 1} : Finset (Fin 5)) ∩ {1, 3} = {1} by decide] at h
  have hs6 : HS {0, 1, 2, 3, 4} + HS {1, 2, 4} ≤ HS {0, 1, 2, 4} + HS {1, 2, 3, 4} := by
    have h := secretShareImg_submod scheme hp {0, 1, 2, 4} {1, 2, 3, 4}
    rwa [show ({0, 1, 2, 4} : Finset (Fin 5)) ∪ {1, 2, 3, 4} = {0, 1, 2, 3, 4} by decide,
      show ({0, 1, 2, 4} : Finset (Fin 5)) ∩ {1, 2, 3, 4} = {1, 2, 4} by decide] at h
  have hs7 : H {0, 4} + H ∅ ≤ H {0} + H {4} := by
    have h := shareImg_submod scheme hp {0} {4}
    rwa [show ({0} : Finset (Fin 5)) ∪ {4} = {0, 4} by decide,
      show ({0} : Finset (Fin 5)) ∩ {4} = ∅ by decide] at h
  have hs8 : H {1, 3} + H ∅ ≤ H {1} + H {3} := by
    have h := shareImg_submod scheme hp {1} {3}
    rwa [show ({1} : Finset (Fin 5)) ∪ {3} = {1, 3} by decide,
      show ({1} : Finset (Fin 5)) ∩ {3} = ∅ by decide] at h
  have hs9 : H {1, 2, 3, 4} + H {1, 4} ≤ H {1, 2, 4} + H {1, 3, 4} := by
    have h := shareImg_submod scheme hp {1, 2, 4} {1, 3, 4}
    rwa [show ({1, 2, 4} : Finset (Fin 5)) ∪ {1, 3, 4} = {1, 2, 3, 4} by decide,
      show ({1, 2, 4} : Finset (Fin 5)) ∩ {1, 3, 4} = {1, 4} by decide] at h
  have hs10 : HS {0, 1, 3, 4} + HS {0, 1} ≤ HS {0, 1, 3} + HS {0, 1, 4} := by
    have h := secretShareImg_submod scheme hp {0, 1, 3} {0, 1, 4}
    rwa [show ({0, 1, 3} : Finset (Fin 5)) ∪ {0, 1, 4} = {0, 1, 3, 4} by decide,
      show ({0, 1, 3} : Finset (Fin 5)) ∩ {0, 1, 4} = {0, 1} by decide] at h
  dsimp only [H, HS] at *
  rw [secretShareImg_of_mem scheme p hq01234, secretShareImg_of_notMem scheme p hn134',
    secretShareImg_of_mem scheme p hq0134, secretShareImg_of_mem scheme p hq1234] at hs4
  rw [secretShareImg_of_mem scheme p hq01234, secretShareImg_of_notMem scheme p hn124',
    secretShareImg_of_mem scheme p hq0124, secretShareImg_of_mem scheme p hq1234] at hs6
  rw [secretShareImg_of_mem scheme p hq0134, secretShareImg_of_notMem scheme p hn01,
    secretShareImg_of_mem scheme p hq013', secretShareImg_of_mem scheme p hq014'] at hs10
  have h0 : shareImg scheme p {0} =
      shannonEntropyRVReal (scheme.subsetShares {p 0}) scheme.prob :=
    shareImg_singleton scheme p 0
  have h3 : shareImg scheme p {3} =
      shannonEntropyRVReal (scheme.subsetShares {p 3}) scheme.prob :=
    shareImg_singleton scheme p 3
  linarith

/-- Five-participant Shannon obstruction `H₆` for `threshold_of_k_eq_three`:
if `{p0, p1, p2}, {p1, p2, p3}, {p0, p2, p4} ∈ Γ` and `{p0, p2, p3}, {p2, p3, p4} ∉ Γ`, then
`3 * H(S) ≤ H(Y_{p0}) + H(Y_{p1})`. -/
lemma obstructionH6_mul_secret_le [Fintype P] {Γ : AccessStructure P}
    (scheme : SecretSharingScheme Γ)
    (hHom : IsKHomogeneous 3 Γ) {p : Fin 5 → P} (hp : Function.Injective p)
    (hq012 : ({p 0, p 1, p 2} : Finset P) ∈ Γ)
    (hq123 : ({p 1, p 2, p 3} : Finset P) ∈ Γ)
    (hq024 : ({p 0, p 2, p 4} : Finset P) ∈ Γ)
    (hn023 : ({p 0, p 2, p 3} : Finset P) ∉ Γ)
    (hn234 : ({p 2, p 3, p 4} : Finset P) ∉ Γ) :
    3 * shannonEntropyRVReal scheme.secretRV scheme.prob ≤
      shannonEntropyRVReal (scheme.subsetShares {p 0}) scheme.prob +
        shannonEntropyRVReal (scheme.subsetShares {p 1}) scheme.prob := by
  let H := shareImg scheme p
  let HS := secretShareImg scheme p
  have hEmpty : H ∅ = 0 := shareImg_empty scheme p
  have hq012' : ({0, 1, 2} : Finset (Fin 5)).image p ∈ Γ := by
    simpa [image_insert, image_singleton] using hq012
  have hq123' : ({1, 2, 3} : Finset (Fin 5)).image p ∈ Γ := by
    simpa [image_insert, image_singleton] using hq123
  have hq0123 : ({0, 1, 2, 3} : Finset (Fin 5)).image p ∈ Γ :=
    Γ.mono (by simp [image_insert, image_singleton]) hq012
  have hq0234 : ({0, 2, 3, 4} : Finset (Fin 5)).image p ∈ Γ :=
    Γ.mono (by simp [image_insert, image_singleton]) hq024
  have hn12 : ({1, 2} : Finset (Fin 5)).image p ∉ Γ := by
    apply hHom.card_lt_notMem
    rw [card_image_of_injective _ hp]
    decide
  have hn023' : ({0, 2, 3} : Finset (Fin 5)).image p ∉ Γ := by
    simpa [image_insert, image_singleton] using hn023
  have hn234' : ({2, 3, 4} : Finset (Fin 5)).image p ∉ Γ := by
    simpa [image_insert, image_singleton] using hn234
  have hs1 : H {0, 1} + H ∅ ≤ H {0} + H {1} := by
    have h := shareImg_submod scheme hp {0} {1}
    rwa [show ({0} : Finset (Fin 5)) ∪ {1} = {0, 1} by decide,
      show ({0} : Finset (Fin 5)) ∩ {1} = ∅ by decide] at h
  have hs2 : H {0, 2} + H ∅ ≤ H {0} + H {2} := by
    have h := shareImg_submod scheme hp {0} {2}
    rwa [show ({0} : Finset (Fin 5)) ∪ {2} = {0, 2} by decide,
      show ({0} : Finset (Fin 5)) ∩ {2} = ∅ by decide] at h
  have hs3 : H {0, 1, 2} + H {0} ≤ H {0, 1} + H {0, 2} := by
    have h := shareImg_submod scheme hp {0, 1} {0, 2}
    rwa [show ({0, 1} : Finset (Fin 5)) ∪ {0, 2} = {0, 1, 2} by decide,
      show ({0, 1} : Finset (Fin 5)) ∩ {0, 2} = {0} by decide] at h
  have hs4 : H {1, 2, 3} + H {2} ≤ H {1, 2} + H {2, 3} := by
    have h := shareImg_submod scheme hp {1, 2} {2, 3}
    rwa [show ({1, 2} : Finset (Fin 5)) ∪ {2, 3} = {1, 2, 3} by decide,
      show ({1, 2} : Finset (Fin 5)) ∩ {2, 3} = {2} by decide] at h
  have hs5 : H {0, 2, 3, 4} + H {2, 3} ≤ H {0, 2, 3} + H {2, 3, 4} := by
    have h := shareImg_submod scheme hp {0, 2, 3} {2, 3, 4}
    rwa [show ({0, 2, 3} : Finset (Fin 5)) ∪ {2, 3, 4} = {0, 2, 3, 4} by decide,
      show ({0, 2, 3} : Finset (Fin 5)) ∩ {2, 3, 4} = {2, 3} by decide] at h
  have hs6 : HS {0, 1, 2, 3} + HS {1, 2} ≤ HS {0, 1, 2} + HS {1, 2, 3} := by
    have h := secretShareImg_submod scheme hp {0, 1, 2} {1, 2, 3}
    rwa [show ({0, 1, 2} : Finset (Fin 5)) ∪ {1, 2, 3} = {0, 1, 2, 3} by decide,
      show ({0, 1, 2} : Finset (Fin 5)) ∩ {1, 2, 3} = {1, 2} by decide] at h
  have hm7 : HS {0, 2, 3} ≤ HS {0, 1, 2, 3} := secretShareImg_mono scheme p (by decide)
  have hm8 : HS {2, 3, 4} ≤ HS {0, 2, 3, 4} := secretShareImg_mono scheme p (by decide)
  dsimp only [H, HS] at *
  rw [secretShareImg_of_mem scheme p hq0123, secretShareImg_of_notMem scheme p hn12,
    secretShareImg_of_mem scheme p hq012', secretShareImg_of_mem scheme p hq123'] at hs6
  rw [secretShareImg_of_notMem scheme p hn023', secretShareImg_of_mem scheme p hq0123] at hm7
  rw [secretShareImg_of_notMem scheme p hn234', secretShareImg_of_mem scheme p hq0234] at hm8
  have h0 : shareImg scheme p {0} =
      shannonEntropyRVReal (scheme.subsetShares {p 0}) scheme.prob :=
    shareImg_singleton scheme p 0
  have h1 : shareImg scheme p {1} =
      shannonEntropyRVReal (scheme.subsetShares {p 1}) scheme.prob :=
    shareImg_singleton scheme p 1
  linarith

end ObstructionBounds

end Papers.arxiv_2309_07479
