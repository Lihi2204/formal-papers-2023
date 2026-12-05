module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Marrelec, A. Giron, "Inferring the
   finest pattern of mutual independence from data", arXiv:2306.12984 (v1),
   https://arxiv.org/abs/2306.12984v1, DOI: https://doi.org/10.1007/s00362-023-01455-8. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Classification.RocAuc
public import PaperLib.Statistics.MultipleTesting.Bonferroni
public import Papers.arxiv_2306_12984.Defs
public import Papers.arxiv_2306_12984.GaussianMDI

import Papers.arxiv_2306_12984.MutualIndependence

/-!
# Multiple-Comparison Inference, Asymptotic Consistency, and ROC/AUC Evaluation

This module formalizes Sections 3.3.2–3.3.4, Section 4.2, and Appendix D of G. Marrelec and A.
Giron, *Inferring the finest pattern of mutual
independence from data*, `arXiv:2306.12984v1` (DOI `10.1007/s00362-023-01455-8`, *Statistical
Papers* 65, 1677–1702 (2024)), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Bipartition $p$-values and multiple comparison over $\Omega_2(N)$ (`Bipartition`,
   `bipartitionBlock`, `dichotomicMdiPValue`, `bhDichotomicRejected`, `bhDichotomicAccepted`,
   `bonferroniDichotomicRejected`, `bonferroniDichotomicAccepted`, `bhInferredFinestMutualIndep`,
   `bonferroniInferredFinestMutualIndep`)**: choosing either block $a$ or $\bar{a}$ of a
   bipartition $\delta = a \mid \bar{a} \in \Omega_2(N)$ yields identical MDI statistics, degrees
   of freedom, and $\chi^2$ $p$-values (`mdiStat_bipartitionBlock_eq`,
   `mdiPValue_bipartitionBlock_eq`). Simultaneously testing the ${n \brace 2} = 2^{n-1} - 1$
   dichotomic hypotheses via the Benjamini–Hochberg (BH) step-up procedure or the Bonferroni
   procedure yields accepted bipartition sets $\hat{\Delta}(X)$ and inferred finest mutual
   independence patterns $\hat{\mu}(X) = \bigwedge_{\delta \in \hat{\Delta}(X)} \delta$, with BH
   dominating Bonferroni in rejection power
   (`bonferroniDichotomicRejected_subset_bhDichotomicRejected`,
   `prob_forall_false_null_bhRejected_ge_bonferroniRejected`).
2. **Asymptotic consistency (`tendsto_prob_all_false_null_bonferroniRejected_one`,
   `tendsto_prob_all_false_null_bhRejected_one`,
   `tendsto_prob_inferredFinestMutualIndep_le_true_one`,
   `tendsto_prob_gaussian_bhRejected_all_false_null_one`)**: whenever individual $p$-values for
   false null hypotheses converge to $0$ in probability as sample size $k \to \infty$, both
   Bonferroni and BH simultaneously reject all false null hypotheses with probability tending to
   $1$, and the inferred pattern $\hat{\mu}(X)$ refines or is refined by $\mu(X)$ accordingly.
   Combining this with Gaussian empirical covariance consistency gives unconditional asymptotic
   consistency of BH-based inference for i.i.d. centered multivariate Gaussian samples.
3. **Binary classification evaluation (`IsDichotomicPositiveCase`, `IsDichotomicNegativeCase`,
   `dichotomicTruePositives`, `dichotomicFalsePositives`, `dichotomicTrueNegatives`,
   `dichotomicFalseNegatives`, `dichotomicSensitivity`, `dichotomicSpecificity`, `dichotomicAuc`)**:
   ground-truth positive ($X_a \not\perp X_{\bar{a}}$) and negative ($X_a \perp X_{\bar{a}}$)
   bipartitions, confusion-matrix counts, sensitivity, specificity, and empirical ROC-AUC in
   $[0, 1]$, attaining `dichotomicAuc = 1` if and only if every positive bipartition receives a
   strictly smaller $p$-value than every negative bipartition.

## Main declarations

- `Papers.arxiv_2306_12984.Bipartition`, `Papers.arxiv_2306_12984.bipartitionBlock`,
  `Papers.arxiv_2306_12984.mdiStat_bipartitionBlock_eq`,
  `Papers.arxiv_2306_12984.mdiPValue_bipartitionBlock_eq`,
  `Papers.arxiv_2306_12984.dichotomicMdiPValue`: well-defined bipartition MDI $p$-values over
  $\Omega_2(N)$.
- `Papers.arxiv_2306_12984.bhDichotomicRejected`,
  `Papers.arxiv_2306_12984.bhDichotomicAccepted`,
  `Papers.arxiv_2306_12984.bonferroniDichotomicRejected`,
  `Papers.arxiv_2306_12984.bonferroniDichotomicAccepted`,
  `Papers.arxiv_2306_12984.bhInferredFinestMutualIndep`,
  `Papers.arxiv_2306_12984.bonferroniInferredFinestMutualIndep`,
  `Papers.arxiv_2306_12984.bonferroniDichotomicRejected_subset_bhDichotomicRejected`,
  `Papers.arxiv_2306_12984.prob_forall_false_null_bhRejected_ge_bonferroniRejected`: BH and
  Bonferroni multiple-testing procedures over $\Omega_2(N)$ and power domination.
- `Papers.arxiv_2306_12984.tendsto_prob_all_false_null_bonferroniRejected_one`,
  `Papers.arxiv_2306_12984.tendsto_prob_all_false_null_bhRejected_one`,
  `Papers.arxiv_2306_12984.tendsto_prob_inferredFinestMutualIndep_le_true_one`,
  `Papers.arxiv_2306_12984.tendsto_prob_gaussian_bhRejected_all_false_null_one`: asymptotic
  consistency of Bonferroni and BH dichotomic inference.
- `Papers.arxiv_2306_12984.IsDichotomicPositiveCase`,
  `Papers.arxiv_2306_12984.IsDichotomicNegativeCase`,
  `Papers.arxiv_2306_12984.dichotomicTruePositives`,
  `Papers.arxiv_2306_12984.dichotomicFalsePositives`,
  `Papers.arxiv_2306_12984.dichotomicTrueNegatives`,
  `Papers.arxiv_2306_12984.dichotomicFalseNegatives`,
  `Papers.arxiv_2306_12984.dichotomicSensitivity`,
  `Papers.arxiv_2306_12984.dichotomicSpecificity`,
  `Papers.arxiv_2306_12984.dichotomicAuc`,
  `Papers.arxiv_2306_12984.dichotomicAuc_eq_one_iff`: sensitivity, specificity, and ROC/AUC.

## Source correspondence

- `manuscript.tex` (`arXiv:2306.12984v1`):
  - Section 3.3.2 (`Multiple comparison`, lines 380–387, Equation (8)): `Bipartition`,
    `card_bipartition_eq_two_pow_sub_one`, `bipartitionBlock`, `mdiStat_bipartitionBlock_eq`,
    `mdiPValue_bipartitionBlock_eq`, `dichotomicMdiPValue`, `bhDichotomicRejected`,
    `bhDichotomicAccepted`, `bonferroniDichotomicRejected`, `bonferroniDichotomicAccepted`.
  - Section 3.3.3 (`\label{ss:soip}`, lines 388–397, Equation (9)):
    `bhInferredFinestMutualIndep`, `bonferroniInferredFinestMutualIndep`.
  - Appendix D (`\label{an:consist}`, lines 662–695, Equations `\label{eq:FDR-BP}` and
    `\label{eq:t2:def}`): `bonferroniDichotomicRejected_subset_bhDichotomicRejected`,
    `prob_forall_false_null_bhRejected_ge_bonferroniRejected`,
    `tendsto_prob_all_false_null_bonferroniRejected_one`,
    `tendsto_prob_all_false_null_bhRejected_one`,
    `finFinestMutualIndep_le_bhInferredFinestMutualIndep_of_subset`,
    `bhInferredFinestMutualIndep_eq_finFinestMutualIndep_of_eq`,
    `tendsto_prob_inferredFinestMutualIndep_le_true_one`,
    `tendsto_prob_gaussian_bhRejected_all_false_null_one`.
  - Section 3.3.4 (`Positive versus negative cases`, lines 399–406) and Section 4.2 (lines
    419–422): `IsDichotomicPositiveCase`, `IsDichotomicNegativeCase`, `dichotomicPositiveCases`,
    `dichotomicNegativeCases`, `dichotomicTruePositives`, `dichotomicFalsePositives`,
    `dichotomicTrueNegatives`, `dichotomicFalseNegatives`, `dichotomicSensitivity`,
    `dichotomicSpecificity`, `dichotomicAuc`, `dichotomicSensitivity_mem_Icc`,
    `dichotomicSpecificity_mem_Icc`, `dichotomicAuc_mem_Icc`, `dichotomicAuc_eq_one_iff`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for manuscript-level notes).
-/

public section

namespace Papers.arxiv_2306_12984

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Finset

/-! ### 1. Bipartitions over $\Omega_2(N)$ and Block Invariance of MDI -/

section Bipartitions

/-- The finite subtype of 2-block partitions (bipartitions) of `Finset.univ : Finset n`,
representing $\Omega_2(N)$ on a finite index type `n`. -/
abbrev Bipartition (n : Type*) [Fintype n] [DecidableEq n] : Type _ :=
  ↥(Finpartition.twoBlockPartitions (Finset.univ : Finset n))

/-- The number of bipartitions in $\Omega_2(N)$ for a nonempty finite index set of size `n`
equals $2^{n - 1} - 1$. -/
theorem card_bipartition_eq_two_pow_sub_one (n : Type*) [Fintype n] [DecidableEq n]
    [Nonempty n] :
    Fintype.card (Bipartition n) = 2 ^ (Fintype.card n - 1) - 1 := by
  rw [Fintype.card_coe, Finpartition.card_twoBlockPartitions Finset.univ_nonempty,
    Finset.card_univ]

private lemma card_parts_bipartition {n : Type*} [Fintype n] [DecidableEq n]
    (δ : Bipartition n) : #δ.1.parts = 2 :=
  Finpartition.isCoatom_iff_card_parts_eq_two.mp
    (Finpartition.isCoatom_iff_mem_twoBlockPartitions.mpr δ.2)

private lemma exists_mem_bipartition_parts {n : Type*} [Fintype n] [DecidableEq n]
    (δ : Bipartition n) : ∃ s : Finset n, s ∈ δ.1.parts := by
  have h2 := card_parts_bipartition δ
  exact Finset.card_pos.mp (by omega)

/-- Representative block $a \in \delta$ of a bipartition $\delta = a \mid \bar{a} \in \Omega_2(N)$.
-/
noncomputable def bipartitionBlock {n : Type*} [Fintype n] [DecidableEq n]
    (δ : Bipartition n) : Finset n :=
  Classical.choose (exists_mem_bipartition_parts δ)

/-- The representative block `bipartitionBlock δ` belongs to `δ.1.parts`. -/
theorem bipartitionBlock_mem_parts {n : Type*} [Fintype n] [DecidableEq n]
    (δ : Bipartition n) : bipartitionBlock δ ∈ δ.1.parts :=
  Classical.choose_spec (exists_mem_bipartition_parts δ)

/-- The representative block `bipartitionBlock δ` is nonempty. -/
theorem bipartitionBlock_nonempty {n : Type*} [Fintype n] [DecidableEq n]
    (δ : Bipartition n) : (bipartitionBlock δ).Nonempty :=
  δ.1.nonempty_of_mem_parts (bipartitionBlock_mem_parts δ)

/-- Every bipartition $\delta \in \Omega_2(N)$ has block set
`{bipartitionBlock δ, (bipartitionBlock δ)ᶜ}`. -/
theorem bipartition_parts_eq_pair_compl {n : Type*} [Fintype n] [DecidableEq n]
    (δ : Bipartition n) :
    δ.1.parts = {bipartitionBlock δ, (bipartitionBlock δ)ᶜ} := by
  set a := bipartitionBlock δ
  have ha : a ∈ δ.1.parts := bipartitionBlock_mem_parts δ
  have h2 : #δ.1.parts = 2 := card_parts_bipartition δ
  have herase_card : #(δ.1.parts.erase a) = 1 := by
    rw [Finset.card_erase_of_mem ha, h2]
  obtain ⟨b, hb_eq_singleton⟩ := Finset.card_eq_one.mp herase_card
  have hb_mem_erase : b ∈ δ.1.parts.erase a := by
    rw [hb_eq_singleton]
    exact Finset.mem_singleton_self b
  have hba : b ≠ a := (Finset.mem_erase.mp hb_mem_erase).1
  have hb : b ∈ δ.1.parts := (Finset.mem_erase.mp hb_mem_erase).2
  have hparts : δ.1.parts = {a, b} := by
    rw [← Finset.insert_erase ha, hb_eq_singleton, Finset.insert_eq]
  have hdisj : Disjoint a b := δ.1.disjoint ha hb hba.symm
  have hsup : a ∪ b = Finset.univ := by
    have hs := δ.1.sup_parts
    rw [hparts] at hs
    simpa using hs
  have hb_compl : b = aᶜ := by
    ext x
    simp only [Finset.mem_compl]
    refine ⟨fun hxb hxa ↦ Finset.disjoint_left.mp hdisj hxa hxb, fun hxna ↦ ?_⟩
    have hxu : x ∈ a ∪ b := by
      rw [hsup]
      exact Finset.mem_univ x
    exact (Finset.mem_union.mp hxu).resolve_left hxna
  rw [hparts, hb_compl]

/-- The complementary block `(bipartitionBlock δ)ᶜ` also belongs to `δ.1.parts`. -/
theorem bipartitionBlock_compl_mem_parts {n : Type*} [Fintype n] [DecidableEq n]
    (δ : Bipartition n) : (bipartitionBlock δ)ᶜ ∈ δ.1.parts := by
  rw [bipartition_parts_eq_pair_compl]
  simp

/-- The complementary block `(bipartitionBlock δ)ᶜ` is nonempty. -/
theorem bipartitionBlock_compl_nonempty {n : Type*} [Fintype n] [DecidableEq n]
    (δ : Bipartition n) : (bipartitionBlock δ)ᶜ.Nonempty :=
  δ.1.nonempty_of_mem_parts (bipartitionBlock_compl_mem_parts δ)

/-- The two blocks `bipartitionBlock δ` and `(bipartitionBlock δ)ᶜ` are distinct. -/
theorem bipartitionBlock_ne_compl {n : Type*} [Fintype n] [DecidableEq n]
    (δ : Bipartition n) : bipartitionBlock δ ≠ (bipartitionBlock δ)ᶜ := by
  intro heq
  obtain ⟨x, hx⟩ := bipartitionBlock_nonempty δ
  have hxc : x ∈ (bipartitionBlock δ)ᶜ := heq ▸ hx
  exact Finset.mem_compl.mp hxc hx

/-- The MDI statistic `mdiStat k R s` is independent of which block `s ∈ δ.1.parts` of a
bipartition `δ` is chosen. -/
theorem mdiStat_bipartitionBlock_eq {n : Type*} [Fintype n] [DecidableEq n]
    (k : ℕ) (R : Matrix n n ℝ) (δ : Bipartition n) {s : Finset n} (hs : s ∈ δ.1.parts) :
    mdiStat k R (bipartitionBlock δ) = mdiStat k R s := by
  rw [bipartition_parts_eq_pair_compl] at hs
  rcases Finset.mem_insert.mp hs with rfl | hs'
  · rfl
  · rw [Finset.mem_singleton.mp hs', mdiStat_compl]

/-- The $\chi^2$ degrees of freedom `mdiDegreesOfFreedom (Fintype.card n) s.card` are independent
of which block `s ∈ δ.1.parts` of a bipartition `δ` is chosen. -/
theorem mdiDegreesOfFreedom_bipartitionBlock_eq {n : Type*} [Fintype n] [DecidableEq n]
    (δ : Bipartition n) {s : Finset n} (hs : s ∈ δ.1.parts) :
    mdiDegreesOfFreedom (Fintype.card n) (bipartitionBlock δ).card =
      mdiDegreesOfFreedom (Fintype.card n) s.card := by
  rw [bipartition_parts_eq_pair_compl] at hs
  rcases Finset.mem_insert.mp hs with rfl | hs'
  · rfl
  · rw [Finset.mem_singleton.mp hs', Finset.card_compl, mdiDegreesOfFreedom_def,
      mdiDegreesOfFreedom_def, Nat.sub_sub_self (Finset.card_le_univ _), mul_comm]

/-- The asymptotic $\chi^2$ $p$-value `mdiPValue k R s` is independent of which block
`s ∈ δ.1.parts` of a bipartition `δ` is chosen. -/
theorem mdiPValue_bipartitionBlock_eq {n : Type*} [Fintype n] [DecidableEq n]
    (k : ℕ) (R : Matrix n n ℝ) (δ : Bipartition n) {s : Finset n} (hs : s ∈ δ.1.parts) :
    mdiPValue k R (bipartitionBlock δ) = mdiPValue k R s := by
  rw [mdiPValue_def, mdiPValue_def, mdiDegreesOfFreedom_bipartitionBlock_eq δ hs,
    mdiStat_bipartitionBlock_eq k R δ hs]

/-- The well-defined asymptotic $\chi^2$ $p$-value of the Gaussian MDI test for a bipartition
$\delta \in \Omega_2(N)$. -/
noncomputable def dichotomicMdiPValue (k : ℕ) {n : Type*} [Fintype n] [DecidableEq n]
    (R : Matrix n n ℝ) (δ : Bipartition n) : ℝ :=
  mdiPValue k R (bipartitionBlock δ)

/-- Definitional unfolding of `dichotomicMdiPValue`. -/
theorem dichotomicMdiPValue_def (k : ℕ) {n : Type*} [Fintype n] [DecidableEq n]
    (R : Matrix n n ℝ) (δ : Bipartition n) :
    dichotomicMdiPValue k R δ = mdiPValue k R (bipartitionBlock δ) := by
  rfl

/-- Every `dichotomicMdiPValue` lies in `[0, 1]`. -/
theorem dichotomicMdiPValue_mem_Icc (k : ℕ) {n : Type*} [Fintype n] [DecidableEq n]
    (R : Matrix n n ℝ) (δ : Bipartition n) :
    dichotomicMdiPValue k R δ ∈ Set.Icc 0 1 :=
  mdiPValue_mem_Icc k R (bipartitionBlock δ)

/-- Measurability of `dichotomicMdiPValue k · δ` on `Matrix n n ℝ`. -/
theorem measurable_dichotomicMdiPValue (k : ℕ) {n : Type*} [Fintype n] [DecidableEq n]
    (δ : Bipartition n) :
    Measurable (fun R : Matrix n n ℝ ↦ dichotomicMdiPValue k R δ) :=
  measurable_mdiPValue k (bipartitionBlock δ)

end Bipartitions

/-! ### 2. Benjamini–Hochberg and Bonferroni Multiple Testing over $\Omega_2(N)$ -/

section MultipleComparison

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The set of bipartitions in $\Omega_2(N)$ rejected by the Benjamini–Hochberg (BH) linear
step-up procedure at target FDR level `α`. -/
noncomputable def bhDichotomicRejected (α : ℝ) (p : Bipartition n → ℝ) :
    Finset (Bipartition n) :=
  Statistics.bhRejectionSet α p

/-- Definitional unfolding of `bhDichotomicRejected`. -/
theorem bhDichotomicRejected_def (α : ℝ) (p : Bipartition n → ℝ) :
    bhDichotomicRejected α p = Statistics.bhRejectionSet α p := by
  rfl

/-- The set $\hat{\Delta}_{\mathrm{BH}}(X)$ of non-rejected (accepted) 2-block partitions under
the Benjamini–Hochberg procedure at target FDR level `α`. -/
noncomputable def bhDichotomicAccepted (α : ℝ) (p : Bipartition n → ℝ) :
    Finset (Finpartition (Finset.univ : Finset n)) :=
  (Finset.univ.filter fun δ : Bipartition n ↦ δ ∉ bhDichotomicRejected α p).image Subtype.val

/-- Definitional unfolding of `bhDichotomicAccepted`. -/
theorem bhDichotomicAccepted_def (α : ℝ) (p : Bipartition n → ℝ) :
    bhDichotomicAccepted α p =
      (Finset.univ.filter fun δ : Bipartition n ↦ δ ∉ bhDichotomicRejected α p).image
        Subtype.val := by
  rfl

/-- Membership characterization for `bhDichotomicAccepted`. -/
@[simp, grind =]
theorem mem_bhDichotomicAccepted_iff (α : ℝ) (p : Bipartition n → ℝ)
    (π : Finpartition (Finset.univ : Finset n)) :
    π ∈ bhDichotomicAccepted α p ↔
      ∃ h : π ∈ Finpartition.twoBlockPartitions Finset.univ,
        (⟨π, h⟩ : Bipartition n) ∉ bhDichotomicRejected α p := by
  rw [bhDichotomicAccepted_def, Finset.mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨δ, hδ, rfl⟩
    exact ⟨δ.2, (Finset.mem_filter.mp hδ).2⟩
  · rintro ⟨h, hnot⟩
    exact ⟨⟨π, h⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩, rfl⟩

/-- The set of bipartitions in $\Omega_2(N)$ rejected by the single-step Bonferroni procedure at
target level `α`. -/
noncomputable def bonferroniDichotomicRejected (α : ℝ) (p : Bipartition n → ℝ) :
    Finset (Bipartition n) :=
  Statistics.bonferroniRejectionSet α p

/-- Definitional unfolding of `bonferroniDichotomicRejected`. -/
theorem bonferroniDichotomicRejected_def (α : ℝ) (p : Bipartition n → ℝ) :
    bonferroniDichotomicRejected α p = Statistics.bonferroniRejectionSet α p := by
  rfl

/-- The set of non-rejected (accepted) 2-block partitions under the Bonferroni procedure at
target level `α`. -/
noncomputable def bonferroniDichotomicAccepted (α : ℝ) (p : Bipartition n → ℝ) :
    Finset (Finpartition (Finset.univ : Finset n)) :=
  (Finset.univ.filter fun δ : Bipartition n ↦ δ ∉ bonferroniDichotomicRejected α p).image
    Subtype.val

/-- Definitional unfolding of `bonferroniDichotomicAccepted`. -/
theorem bonferroniDichotomicAccepted_def (α : ℝ) (p : Bipartition n → ℝ) :
    bonferroniDichotomicAccepted α p =
      (Finset.univ.filter fun δ : Bipartition n ↦ δ ∉ bonferroniDichotomicRejected α p).image
        Subtype.val := by
  rfl

/-- Membership characterization for `bonferroniDichotomicAccepted`. -/
@[simp, grind =]
theorem mem_bonferroniDichotomicAccepted_iff (α : ℝ) (p : Bipartition n → ℝ)
    (π : Finpartition (Finset.univ : Finset n)) :
    π ∈ bonferroniDichotomicAccepted α p ↔
      ∃ h : π ∈ Finpartition.twoBlockPartitions Finset.univ,
        (⟨π, h⟩ : Bipartition n) ∉ bonferroniDichotomicRejected α p := by
  rw [bonferroniDichotomicAccepted_def, Finset.mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨δ, hδ, rfl⟩
    exact ⟨δ.2, (Finset.mem_filter.mp hδ).2⟩
  · rintro ⟨h, hnot⟩
    exact ⟨⟨π, h⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩, rfl⟩

/-- The inferred finest pattern of mutual independence $\hat{\mu}(X) = \bigwedge_{\delta \in
\hat{\Delta}_{\mathrm{BH}}(X)} \delta$ produced by the Benjamini–Hochberg procedure. -/
noncomputable def bhInferredFinestMutualIndep (α : ℝ) (p : Bipartition n → ℝ) :
    Finpartition (Finset.univ : Finset n) :=
  finInferredFinestMutualIndep (bhDichotomicAccepted α p)

/-- Definitional unfolding of `bhInferredFinestMutualIndep`. -/
theorem bhInferredFinestMutualIndep_def (α : ℝ) (p : Bipartition n → ℝ) :
    bhInferredFinestMutualIndep α p = finInferredFinestMutualIndep (bhDichotomicAccepted α p) := by
  rfl

/-- The inferred finest pattern of mutual independence $\hat{\mu}_{\mathrm{BP}}(X)$ produced by
the Bonferroni procedure. -/
noncomputable def bonferroniInferredFinestMutualIndep (α : ℝ) (p : Bipartition n → ℝ) :
    Finpartition (Finset.univ : Finset n) :=
  finInferredFinestMutualIndep (bonferroniDichotomicAccepted α p)

/-- Definitional unfolding of `bonferroniInferredFinestMutualIndep`. -/
theorem bonferroniInferredFinestMutualIndep_def (α : ℝ) (p : Bipartition n → ℝ) :
    bonferroniInferredFinestMutualIndep α p =
      finInferredFinestMutualIndep (bonferroniDichotomicAccepted α p) := by
  rfl

/-- Pointwise power domination of Bonferroni by Benjamini–Hochberg on $\Omega_2(N)$: for `0 ≤ α`,
every bipartition rejected by Bonferroni is also rejected by Benjamini–Hochberg. -/
theorem bonferroniDichotomicRejected_subset_bhDichotomicRejected {α : ℝ} (hα : 0 ≤ α)
    (p : Bipartition n → ℝ) :
    bonferroniDichotomicRejected α p ⊆ bhDichotomicRejected α p :=
  Statistics.bonferroniRejectionSet_subset_bhRejectionSet hα p

/-- For `0 ≤ α`, the BH accepted bipartition set is contained in the Bonferroni accepted set. -/
theorem bhDichotomicAccepted_subset_bonferroniDichotomicAccepted {α : ℝ} (hα : 0 ≤ α)
    (p : Bipartition n → ℝ) :
    bhDichotomicAccepted α p ⊆ bonferroniDichotomicAccepted α p := by
  intro π hπ
  obtain ⟨h, hnot⟩ := (mem_bhDichotomicAccepted_iff α p π).mp hπ
  exact (mem_bonferroniDichotomicAccepted_iff α p π).mpr
    ⟨h, fun hbonf ↦ hnot (bonferroniDichotomicRejected_subset_bhDichotomicRejected hα p hbonf)⟩

/-- For `0 ≤ α`, the Bonferroni inferred partition refines the Benjamini–Hochberg inferred
partition (`bonferroniInferredFinestMutualIndep α p ≤ bhInferredFinestMutualIndep α p`). -/
theorem bonferroniInferredFinestMutualIndep_le_bhInferredFinestMutualIndep {α : ℝ} (hα : 0 ≤ α)
    (p : Bipartition n → ℝ) :
    bonferroniInferredFinestMutualIndep α p ≤ bhInferredFinestMutualIndep α p := by
  rw [bonferroniInferredFinestMutualIndep_def, bhInferredFinestMutualIndep_def,
    finInferredFinestMutualIndep_def, finInferredFinestMutualIndep_def]
  exact Finset.inf_mono (bhDichotomicAccepted_subset_bonferroniDichotomicAccepted hα p)

/-- **Probabilistic power domination of Bonferroni by Benjamini–Hochberg**: under any finite
measure `P` and level `0 ≤ α`, the probability that Benjamini–Hochberg simultaneously rejects
every false null hypothesis in `T` is at least the corresponding probability for Bonferroni. -/
theorem prob_forall_false_null_bhRejected_ge_bonferroniRejected
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {α : ℝ} (hα : 0 ≤ α) (P_val : Bipartition n → Ω → ℝ) (T : Finset (Bipartition n)) :
    P.real {ω | ∀ δ ∈ T, δ ∈ bonferroniDichotomicRejected α (fun δ' ↦ P_val δ' ω)} ≤
      P.real {ω | ∀ δ ∈ T, δ ∈ bhDichotomicRejected α (fun δ' ↦ P_val δ' ω)} :=
  Statistics.prob_subset_bonferroniRejectionSet_le_bh hα P_val T

end MultipleComparison

/-! ### 3. Asymptotic Consistency of Bonferroni and BH Inference -/

section AsymptoticConsistency

/-- **Asymptotic full-discovery consistency of Bonferroni over $\Omega_2(N)$**: if for every
false null bipartition `δ ∈ T` and every threshold `τ > 0`, the type-II error probability
`(P k).real {ω | τ < P_val k δ ω}` tends to `0` as $k \to \infty$, then at any target level
`0 < α`, Bonferroni simultaneously rejects all of `T` with probability tending to `1`. -/
theorem tendsto_prob_all_false_null_bonferroniRejected_one
    {Ω n : Type*} [MeasurableSpace Ω] {P : ℕ → Measure Ω} [∀ k, IsProbabilityMeasure (P k)]
    [Fintype n] [DecidableEq n]
    (P_val : ℕ → Bipartition n → Ω → ℝ) (T : Finset (Bipartition n))
    {α : ℝ} (hα : 0 < α)
    (hcons : ∀ δ ∈ T, ∀ τ > 0,
      Filter.Tendsto (fun k ↦ (P k).real {ω | τ < P_val k δ ω}) Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun k ↦ (P k).real
        {ω | ∀ δ ∈ T, δ ∈ bonferroniDichotomicRejected α (fun δ' ↦ P_val k δ' ω)})
      Filter.atTop (nhds 1) := by
  rcases T.eq_empty_or_nonempty with rfl | hT
  · simp
  · obtain ⟨δ₀, hδ₀⟩ := hT
    have hcard_pos : 0 < Fintype.card (Bipartition n) := Fintype.card_pos_iff.mpr ⟨δ₀⟩
    have hthr_pos : 0 < Statistics.bonferroniThreshold (Bipartition n) α := by
      rw [Statistics.bonferroniThreshold_def]
      exact div_pos hα (Nat.cast_pos.mpr hcard_pos)
    exact Statistics.tendsto_prob_subset_bonferroniRejectionSet_one_const P_val T α
      fun δ hδ ↦ hcons δ hδ _ hthr_pos

/-- **Asymptotic full-discovery consistency of Benjamini–Hochberg over $\Omega_2(N)$**: under
coordinatewise in-probability consistency `hcons` on `T` and `0 < α`, Benjamini–Hochberg
simultaneously rejects every false null bipartition `δ ∈ T` with probability tending to `1`
as $k \to \infty$. -/
theorem tendsto_prob_all_false_null_bhRejected_one
    {Ω n : Type*} [MeasurableSpace Ω] {P : ℕ → Measure Ω} [∀ k, IsProbabilityMeasure (P k)]
    [Fintype n] [DecidableEq n]
    (P_val : ℕ → Bipartition n → Ω → ℝ) (T : Finset (Bipartition n))
    {α : ℝ} (hα : 0 < α)
    (hcons : ∀ δ ∈ T, ∀ τ > 0,
      Filter.Tendsto (fun k ↦ (P k).real {ω | τ < P_val k δ ω}) Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun k ↦ (P k).real
        {ω | ∀ δ ∈ T, δ ∈ bhDichotomicRejected α (fun δ' ↦ P_val k δ' ω)})
      Filter.atTop (nhds 1) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_prob_all_false_null_bonferroniRejected_one P_val T hα hcons)
    tendsto_const_nhds
    (fun k ↦ prob_forall_false_null_bhRejected_ge_bonferroniRejected hα.le (P_val k) T)
    (fun k ↦ (measureReal_mono (Set.subset_univ _)).trans_eq (by simp))

/-- The finite set of false null bipartitions $\Delta'(X) = \Omega_2(N) \setminus \Delta(X)$
for which dichotomic independence does not hold on `X` under `P`. -/
noncomputable def falseNullBipartitions {Ω n : Type*} [MeasurableSpace Ω] {E : n → Type*}
    [∀ i, MeasurableSpace (E i)] [Fintype n] [DecidableEq n]
    (X : ∀ i : n, Ω → E i) (P : Measure Ω) : Finset (Bipartition n) :=
  @Finset.filter (Bipartition n) (fun δ : Bipartition n ↦ δ.1 ∉ finDichotomicIndepSet X P)
    (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `falseNullBipartitions`. -/
theorem falseNullBipartitions_def {Ω n : Type*} [MeasurableSpace Ω] {E : n → Type*}
    [∀ i, MeasurableSpace (E i)] [Fintype n] [DecidableEq n]
    (X : ∀ i : n, Ω → E i) (P : Measure Ω) :
    falseNullBipartitions X P =
      @Finset.filter (Bipartition n) (fun δ : Bipartition n ↦ δ.1 ∉ finDichotomicIndepSet X P)
        (Classical.decPred _) Finset.univ := by
  rfl

@[simp, grind =]
theorem mem_falseNullBipartitions_iff {Ω n : Type*} [MeasurableSpace Ω] {E : n → Type*}
    [∀ i, MeasurableSpace (E i)] [Fintype n] [DecidableEq n]
    (X : ∀ i : n, Ω → E i) (P : Measure Ω) (δ : Bipartition n) :
    δ ∈ falseNullBipartitions X P ↔ δ.1 ∉ finDichotomicIndepSet X P := by
  simp [falseNullBipartitions_def]

/-- Whenever every false null bipartition is rejected (`falseNullBipartitions X P ⊆
bhDichotomicRejected α p`), every accepted bipartition is a true pattern of dichotomic
independence (`bhDichotomicAccepted α p ⊆ finDichotomicIndepSet X P`). -/
theorem bhDichotomicAccepted_subset_finDichotomicIndepSet_of_subset
    {Ω n : Type*} [MeasurableSpace Ω] {E : n → Type*} [∀ i, MeasurableSpace (E i)]
    [Fintype n] [DecidableEq n]
    (X : ∀ i : n, Ω → E i) (P : Measure Ω) {α : ℝ} {p : Bipartition n → ℝ}
    (hsub : falseNullBipartitions X P ⊆ bhDichotomicRejected α p) :
    bhDichotomicAccepted α p ⊆ finDichotomicIndepSet X P := by
  intro π hπ
  obtain ⟨h2, hnot_rej⟩ := (mem_bhDichotomicAccepted_iff α p π).mp hπ
  by_contra hnot_ind
  exact hnot_rej (hsub ((mem_falseNullBipartitions_iff X P ⟨π, h2⟩).mpr hnot_ind))

/-- Whenever every false null bipartition is rejected, the true finest pattern of mutual
independence refines the BH-inferred pattern:
`finFinestMutualIndep X P ≤ bhInferredFinestMutualIndep α p`. -/
theorem finFinestMutualIndep_le_bhInferredFinestMutualIndep_of_subset
    {Ω n : Type*} [MeasurableSpace Ω] {E : n → Type*} [∀ i, MeasurableSpace (E i)]
    [Fintype n] [DecidableEq n]
    (X : ∀ i : n, Ω → E i) (P : Measure Ω) {α : ℝ} {p : Bipartition n → ℝ}
    (hsub : falseNullBipartitions X P ⊆ bhDichotomicRejected α p) :
    finFinestMutualIndep X P ≤ bhInferredFinestMutualIndep α p := by
  rw [finFinestMutualIndep_def, bhInferredFinestMutualIndep_def, finInferredFinestMutualIndep_def]
  refine Finset.le_inf fun π hπ ↦ Finset.inf_le ?_
  have hmem := bhDichotomicAccepted_subset_finDichotomicIndepSet_of_subset X P hsub hπ
  exact (mem_finMutualIndepSet_iff X P π).mpr ((mem_finDichotomicIndepSet_iff X P π).mp hmem).2

/-- Exact partition recovery: when the BH rejection set coincides with `falseNullBipartitions X P`
(no false negatives and no false positives), the BH-inferred partition equals the true finest
pattern of mutual independence `finFinestMutualIndep X P`. -/
theorem bhInferredFinestMutualIndep_eq_finFinestMutualIndep_of_eq
    {Ω n : Type*} [MeasurableSpace Ω] {E : n → Type*} [∀ i, MeasurableSpace (E i)]
    [Fintype n] [DecidableEq n]
    {X : ∀ i : n, Ω → E i} (hX : ∀ i, Measurable (X i))
    {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ} {p : Bipartition n → ℝ}
    (heq : bhDichotomicRejected α p = falseNullBipartitions X P) :
    bhInferredFinestMutualIndep α p = finFinestMutualIndep X P := by
  have hacc : bhDichotomicAccepted α p =
      (Finpartition.twoBlockPartitions Finset.univ).filter (finFinestMutualIndep X P ≤ ·) := by
    ext π
    rw [mem_bhDichotomicAccepted_iff, Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · rintro ⟨h2, hnot⟩
      rw [heq, mem_falseNullBipartitions_iff, not_not] at hnot
      refine ⟨h2, finFinestMutualIndep_le_of_mem ?_⟩
      exact (mem_finMutualIndepSet_iff X P π).mpr
        ((mem_finDichotomicIndepSet_iff X P π).mp hnot).2
    · rintro ⟨h2, hle⟩
      refine ⟨h2, ?_⟩
      rw [heq, mem_falseNullBipartitions_iff, not_not, mem_finDichotomicIndepSet_iff]
      refine ⟨h2, ?_⟩
      have hfin := (mem_finMutualIndepSet_iff X P _).mp
        (finFinestMutualIndep_mem_finMutualIndepSet X hX P)
      exact hfin.mono hX hle
  rw [bhInferredFinestMutualIndep_def, finInferredFinestMutualIndep_def, hacc]
  exact Finpartition.inf_twoBlockPartitions_above_eq (finFinestMutualIndep X P)

/-- **Asymptotic partition refinement consistency**: under coordinatewise consistency on all
false null bipartitions `δ ∈ falseNullBipartitions X P₀`, the probability that
`finFinestMutualIndep X P₀ ≤ bhInferredFinestMutualIndep α (fun δ ↦ P_val k δ ω)` converges to
`1` as $k \to \infty$. -/
theorem tendsto_prob_inferredFinestMutualIndep_le_true_one
    {Ω₀ Ω n : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω]
    {E : n → Type*} [∀ i, MeasurableSpace (E i)]
    [Fintype n] [DecidableEq n]
    (X : ∀ i : n, Ω₀ → E i) (P₀ : Measure Ω₀)
    {P : ℕ → Measure Ω} [∀ k, IsProbabilityMeasure (P k)]
    (P_val : ℕ → Bipartition n → Ω → ℝ) {α : ℝ} (hα : 0 < α)
    (hcons : ∀ δ ∈ falseNullBipartitions X P₀, ∀ τ > 0,
      Filter.Tendsto (fun k ↦ (P k).real {ω | τ < P_val k δ ω}) Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun k ↦ (P k).real
        {ω | finFinestMutualIndep X P₀ ≤ bhInferredFinestMutualIndep α (fun δ ↦ P_val k δ ω)})
      Filter.atTop (nhds 1) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_prob_all_false_null_bhRejected_one P_val (falseNullBipartitions X P₀) hα hcons)
    tendsto_const_nhds
    (fun k ↦ measureReal_mono fun _ hω ↦
      finFinestMutualIndep_le_bhInferredFinestMutualIndep_of_subset X P₀ hω)
    (fun k ↦ (measureReal_mono (Set.subset_univ _)).trans_eq (by simp))

/-- **Unconditional Gaussian BH consistency**: for i.i.d. centered multivariate Gaussian
observations `Y t ~ N(0, S)` with `S.PosDef` and any target FDR level `0 < α`, the
Benjamini–Hochberg procedure applied to the Gaussian MDI $p$-values
`dichotomicMdiPValue k (gaussianSampleCov Y k ω) δ` simultaneously rejects every bipartition
`δ : Bipartition n` whose blocks have a nonzero cross-covariance entry `S i j ≠ 0` with
probability tending to `1` as $k \to \infty$. -/
theorem tendsto_prob_gaussian_bhRejected_all_false_null_one
    {Ω n : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [Fintype n] [DecidableEq n]
    {Y : ℕ → Ω → (n → ℝ)} (hY : ∀ t, Measurable (Y t))
    {S : Matrix n n ℝ} (hS : S.PosDef)
    (hindep : ProbabilityTheory.iIndepFun Y P)
    (hlaw : ∀ t : ℕ, ProbabilityTheory.HasLaw (fun ω ↦ WithLp.toLp 2 (Y t ω))
      (ProbabilityTheory.multivariateGaussian 0 S) P)
    {α : ℝ} (hα : 0 < α) :
    let T := @Finset.filter (Bipartition n)
      (fun δ : Bipartition n ↦ ∃ i ∈ bipartitionBlock δ, ∃ j ∉ bipartitionBlock δ, S i j ≠ 0)
      (Classical.decPred _) Finset.univ
    Filter.Tendsto
      (fun k ↦ P.real
        {ω | ∀ δ ∈ T,
          δ ∈ bhDichotomicRejected α
            (fun δ' ↦ dichotomicMdiPValue k (gaussianSampleCov Y k ω) δ')})
      Filter.atTop (nhds 1) := by
  intro T
  refine tendsto_prob_all_false_null_bhRejected_one (P := fun _ ↦ P)
    (fun k δ ω ↦ dichotomicMdiPValue k (gaussianSampleCov Y k ω) δ) T hα ?_
  intro δ hδ τ hτ
  have hoff : ∃ i ∈ bipartitionBlock δ, ∃ j ∉ bipartitionBlock δ, S i j ≠ 0 :=
    (@Finset.mem_filter _ _ (Classical.decPred _) Finset.univ δ).mp hδ |>.2
  simpa only [dichotomicMdiPValue_def] using
    tendsto_prob_mdiPValue_gaussianSampleCov_gt_zero hY hS (bipartitionBlock δ) hindep hlaw
      hoff hτ

end AsymptoticConsistency

/-! ### 4. Positive vs. Negative Cases, Sensitivity, Specificity, and ROC/AUC -/

section ClassificationEvaluation

variable {Ω n : Type*} [MeasurableSpace Ω] {E : n → Type*} [∀ i, MeasurableSpace (E i)]
  [Fintype n] [DecidableEq n]

/-- A bipartition $\delta \in \Omega_2(N)$ is a *positive case* in the ground truth when the
corresponding dichotomic independence hypothesis $X_a \indep X_{\bar{a}}$ does not hold. -/
def IsDichotomicPositiveCase (X : ∀ i : n, Ω → E i) (P : Measure Ω) (δ : Bipartition n) : Prop :=
  ¬ IsFinMutualIndep X P δ.1

/-- Definitional unfolding of `IsDichotomicPositiveCase`. -/
theorem isDichotomicPositiveCase_def (X : ∀ i : n, Ω → E i) (P : Measure Ω)
    (δ : Bipartition n) :
    IsDichotomicPositiveCase X P δ = ¬ IsFinMutualIndep X P δ.1 := by
  rfl

/-- A bipartition $\delta \in \Omega_2(N)$ is a *negative case* in the ground truth when the
corresponding dichotomic independence hypothesis $X_a \indep X_{\bar{a}}$ holds. -/
def IsDichotomicNegativeCase (X : ∀ i : n, Ω → E i) (P : Measure Ω) (δ : Bipartition n) : Prop :=
  IsFinMutualIndep X P δ.1

/-- Definitional unfolding of `IsDichotomicNegativeCase`. -/
theorem isDichotomicNegativeCase_def (X : ∀ i : n, Ω → E i) (P : Measure Ω)
    (δ : Bipartition n) :
    IsDichotomicNegativeCase X P δ = IsFinMutualIndep X P δ.1 := by
  rfl

/-- Every bipartition is a positive case if and only if it is not a negative case. -/
@[simp, grind =]
theorem isDichotomicPositiveCase_iff_not_negative (X : ∀ i : n, Ω → E i) (P : Measure Ω)
    (δ : Bipartition n) :
    IsDichotomicPositiveCase X P δ ↔ ¬ IsDichotomicNegativeCase X P δ :=
  Iff.rfl

/-- The finite set of ground-truth positive bipartitions in $\Omega_2(N)$. -/
noncomputable def dichotomicPositiveCases (X : ∀ i : n, Ω → E i) (P : Measure Ω) :
    Finset (Bipartition n) :=
  @Finset.filter (Bipartition n) (IsDichotomicPositiveCase X P) (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `dichotomicPositiveCases`. -/
theorem dichotomicPositiveCases_def (X : ∀ i : n, Ω → E i) (P : Measure Ω) :
    dichotomicPositiveCases X P =
      @Finset.filter (Bipartition n) (IsDichotomicPositiveCase X P) (Classical.decPred _)
        Finset.univ := by
  rfl

@[simp, grind =]
theorem mem_dichotomicPositiveCases_iff (X : ∀ i : n, Ω → E i) (P : Measure Ω)
    (δ : Bipartition n) :
    δ ∈ dichotomicPositiveCases X P ↔ IsDichotomicPositiveCase X P δ := by
  simp [dichotomicPositiveCases_def]

/-- The finite set of ground-truth negative bipartitions in $\Omega_2(N)$. -/
noncomputable def dichotomicNegativeCases (X : ∀ i : n, Ω → E i) (P : Measure Ω) :
    Finset (Bipartition n) :=
  @Finset.filter (Bipartition n) (IsDichotomicNegativeCase X P) (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `dichotomicNegativeCases`. -/
theorem dichotomicNegativeCases_def (X : ∀ i : n, Ω → E i) (P : Measure Ω) :
    dichotomicNegativeCases X P =
      @Finset.filter (Bipartition n) (IsDichotomicNegativeCase X P) (Classical.decPred _)
        Finset.univ := by
  rfl

@[simp, grind =]
theorem mem_dichotomicNegativeCases_iff (X : ∀ i : n, Ω → E i) (P : Measure Ω)
    (δ : Bipartition n) :
    δ ∈ dichotomicNegativeCases X P ↔ IsDichotomicNegativeCase X P δ := by
  simp [dichotomicNegativeCases_def]

/-- True positives: ground-truth positive bipartitions rejected by the classifier `R`. -/
noncomputable def dichotomicTruePositives (X : ∀ i : n, Ω → E i) (P : Measure Ω)
    (R : Finset (Bipartition n)) : Finset (Bipartition n) :=
  dichotomicPositiveCases X P ∩ R

/-- Definitional unfolding of `dichotomicTruePositives`. -/
theorem dichotomicTruePositives_def (X : ∀ i : n, Ω → E i) (P : Measure Ω)
    (R : Finset (Bipartition n)) :
    dichotomicTruePositives X P R = dichotomicPositiveCases X P ∩ R := by
  rfl

/-- False negatives: ground-truth positive bipartitions not rejected by the classifier `R`. -/
noncomputable def dichotomicFalseNegatives (X : ∀ i : n, Ω → E i) (P : Measure Ω)
    (R : Finset (Bipartition n)) : Finset (Bipartition n) :=
  dichotomicPositiveCases X P \ R

/-- Definitional unfolding of `dichotomicFalseNegatives`. -/
theorem dichotomicFalseNegatives_def (X : ∀ i : n, Ω → E i) (P : Measure Ω)
    (R : Finset (Bipartition n)) :
    dichotomicFalseNegatives X P R = dichotomicPositiveCases X P \ R := by
  rfl

/-- True negatives: ground-truth negative bipartitions not rejected by the classifier `R`. -/
noncomputable def dichotomicTrueNegatives (X : ∀ i : n, Ω → E i) (P : Measure Ω)
    (R : Finset (Bipartition n)) : Finset (Bipartition n) :=
  dichotomicNegativeCases X P \ R

/-- Definitional unfolding of `dichotomicTrueNegatives`. -/
theorem dichotomicTrueNegatives_def (X : ∀ i : n, Ω → E i) (P : Measure Ω)
    (R : Finset (Bipartition n)) :
    dichotomicTrueNegatives X P R = dichotomicNegativeCases X P \ R := by
  rfl

/-- False positives: ground-truth negative bipartitions wrongly rejected by the classifier `R`. -/
noncomputable def dichotomicFalsePositives (X : ∀ i : n, Ω → E i) (P : Measure Ω)
    (R : Finset (Bipartition n)) : Finset (Bipartition n) :=
  dichotomicNegativeCases X P ∩ R

/-- Definitional unfolding of `dichotomicFalsePositives`. -/
theorem dichotomicFalsePositives_def (X : ∀ i : n, Ω → E i) (P : Measure Ω)
    (R : Finset (Bipartition n)) :
    dichotomicFalsePositives X P R = dichotomicNegativeCases X P ∩ R := by
  rfl

/-- Sensitivity (true positive rate) of a rejected bipartition set `R`: the ratio of true
positives to ground-truth positive cases. -/
noncomputable def dichotomicSensitivity (X : ∀ i : n, Ω → E i) (P : Measure Ω)
    (R : Finset (Bipartition n)) : ℝ :=
  ((dichotomicTruePositives X P R).card : ℝ) / ((dichotomicPositiveCases X P).card : ℝ)

/-- Definitional unfolding of `dichotomicSensitivity`. -/
theorem dichotomicSensitivity_def (X : ∀ i : n, Ω → E i) (P : Measure Ω)
    (R : Finset (Bipartition n)) :
    dichotomicSensitivity X P R =
      ((dichotomicTruePositives X P R).card : ℝ) / ((dichotomicPositiveCases X P).card : ℝ) := by
  rfl

/-- Specificity (true negative rate) of a rejected bipartition set `R`: the ratio of true
negatives to ground-truth negative cases. -/
noncomputable def dichotomicSpecificity (X : ∀ i : n, Ω → E i) (P : Measure Ω)
    (R : Finset (Bipartition n)) : ℝ :=
  ((dichotomicTrueNegatives X P R).card : ℝ) / ((dichotomicNegativeCases X P).card : ℝ)

/-- Definitional unfolding of `dichotomicSpecificity`. -/
theorem dichotomicSpecificity_def (X : ∀ i : n, Ω → E i) (P : Measure Ω)
    (R : Finset (Bipartition n)) :
    dichotomicSpecificity X P R =
      ((dichotomicTrueNegatives X P R).card : ℝ) / ((dichotomicNegativeCases X P).card : ℝ) := by
  rfl

/-- Sensitivity always lies in `[0, 1]`. -/
theorem dichotomicSensitivity_mem_Icc (X : ∀ i : n, Ω → E i) (P : Measure Ω)
    (R : Finset (Bipartition n)) :
    dichotomicSensitivity X P R ∈ Set.Icc 0 1 := by
  rw [dichotomicSensitivity_def, dichotomicTruePositives_def]
  refine ⟨by positivity, ?_⟩
  by_cases h0 : (dichotomicPositiveCases X P).card = 0
  · simp [h0]
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0))]
    exact Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)

/-- Specificity always lies in `[0, 1]`. -/
theorem dichotomicSpecificity_mem_Icc (X : ∀ i : n, Ω → E i) (P : Measure Ω)
    (R : Finset (Bipartition n)) :
    dichotomicSpecificity X P R ∈ Set.Icc 0 1 := by
  rw [dichotomicSpecificity_def, dichotomicTrueNegatives_def]
  refine ⟨by positivity, ?_⟩
  by_cases h0 : (dichotomicNegativeCases X P).card = 0
  · simp [h0]
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0))]
    exact Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)

/-- At threshold `τ`, rejecting `{δ | p δ < τ}` yields sensitivity equal to
`ProbabilityTheory.empiricalTpr` on the reversed scores `1 - p δ` at threshold `1 - τ`. -/
theorem dichotomicSensitivity_threshold_eq_empiricalTpr (X : ∀ i : n, Ω → E i) (P : Measure Ω)
    (p : Bipartition n → ℝ) (τ : ℝ) :
    dichotomicSensitivity X P
        (@Finset.filter (Bipartition n) (fun δ ↦ p δ < τ) (Classical.decPred _) Finset.univ) =
      ProbabilityTheory.empiricalTpr
        (fun δ : dichotomicPositiveCases X P ↦ 1 - p δ.1) (1 - τ) := by
  rw [dichotomicSensitivity_def, dichotomicTruePositives_def,
    ProbabilityTheory.empiricalTpr_def, Fintype.card_coe]
  congr 1
  norm_cast
  refine Finset.card_bij (fun δ hδ ↦ ⟨δ, (Finset.mem_inter.mp hδ).1⟩)
    (fun δ hδ ↦ ?_) (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun δ hδ ↦ ?_)
  · have hp : p δ < τ :=
      (@Finset.mem_filter _ _ (Classical.decPred _) Finset.univ δ).mp
        (Finset.mem_inter.mp hδ).2 |>.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, sub_lt_sub_left hp 1⟩
  · have hp : p δ.1 < τ :=
      sub_lt_sub_iff_left 1 |>.mp (Finset.mem_filter.mp hδ).2
    refine ⟨δ.1, Finset.mem_inter.mpr ⟨δ.2, ?_⟩, Subtype.ext rfl⟩
    exact (@Finset.mem_filter _ _ (Classical.decPred _) Finset.univ δ.1).mpr
      ⟨Finset.mem_univ _, hp⟩

/-- For nonempty negative cases, `1 - dichotomicSpecificity` at rejection threshold `τ` equals
`ProbabilityTheory.empiricalFpr` on the reversed scores `1 - p δ` at threshold `1 - τ`. -/
theorem one_sub_dichotomicSpecificity_threshold_eq_empiricalFpr (X : ∀ i : n, Ω → E i)
    (P : Measure Ω) (hneg : (dichotomicNegativeCases X P).Nonempty)
    (p : Bipartition n → ℝ) (τ : ℝ) :
    1 - dichotomicSpecificity X P
        (@Finset.filter (Bipartition n) (fun δ ↦ p δ < τ) (Classical.decPred _) Finset.univ) =
      ProbabilityTheory.empiricalFpr
        (fun δ : dichotomicNegativeCases X P ↦ 1 - p δ.1) (1 - τ) := by
  set R := @Finset.filter (Bipartition n) (fun δ ↦ p δ < τ) (Classical.decPred _) Finset.univ
  have hpos : (0 : ℝ) < (dichotomicNegativeCases X P).card := Nat.cast_pos.mpr hneg.card_pos
  have hpart : (dichotomicNegativeCases X P \ R).card + (dichotomicNegativeCases X P ∩ R).card =
      (dichotomicNegativeCases X P).card :=
    Finset.card_sdiff_add_card_inter (dichotomicNegativeCases X P) R
  have hfp :
      1 - dichotomicSpecificity X P R =
        ((dichotomicFalsePositives X P R).card : ℝ) / ((dichotomicNegativeCases X P).card : ℝ) := by
    rw [dichotomicSpecificity_def, dichotomicTrueNegatives_def, dichotomicFalsePositives_def,
      one_sub_div hpos.ne']
    congr 1
    have hcast : ((dichotomicNegativeCases X P \ R).card : ℝ) +
        ((dichotomicNegativeCases X P ∩ R).card : ℝ) =
        ((dichotomicNegativeCases X P).card : ℝ) := by
      exact_mod_cast hpart
    linarith
  rw [hfp, dichotomicFalsePositives_def, ProbabilityTheory.empiricalFpr_def, Fintype.card_coe]
  congr 1
  norm_cast
  refine Finset.card_bij (fun δ hδ ↦ ⟨δ, (Finset.mem_inter.mp hδ).1⟩)
    (fun δ hδ ↦ ?_) (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun δ hδ ↦ ?_)
  · have hp : p δ < τ :=
      (@Finset.mem_filter _ _ (Classical.decPred _) Finset.univ δ).mp
        (Finset.mem_inter.mp hδ).2 |>.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, sub_lt_sub_left hp 1⟩
  · have hp : p δ.1 < τ :=
      sub_lt_sub_iff_left 1 |>.mp (Finset.mem_filter.mp hδ).2
    refine ⟨δ.1, Finset.mem_inter.mpr ⟨δ.2, ?_⟩, Subtype.ext rfl⟩
    exact (@Finset.mem_filter _ _ (Classical.decPred _) Finset.univ δ.1).mpr
      ⟨Finset.mem_univ _, hp⟩

/-- Area under the ROC curve (AUC) for dichotomic independence classification from $p$-values
`p : Bipartition n → ℝ`, evaluated via `ProbabilityTheory.empiricalAuc` on scores `1 - p δ`
across ground-truth positive and negative bipartitions. -/
noncomputable def dichotomicAuc (X : ∀ i : n, Ω → E i) (P : Measure Ω)
    (p : Bipartition n → ℝ) : ℝ :=
  ProbabilityTheory.empiricalAuc
    (fun δ : dichotomicPositiveCases X P ↦ 1 - p δ.1)
    (fun δ : dichotomicNegativeCases X P ↦ 1 - p δ.1)

/-- Definitional unfolding of `dichotomicAuc`. -/
theorem dichotomicAuc_def (X : ∀ i : n, Ω → E i) (P : Measure Ω)
    (p : Bipartition n → ℝ) :
    dichotomicAuc X P p =
      ProbabilityTheory.empiricalAuc
        (fun δ : dichotomicPositiveCases X P ↦ 1 - p δ.1)
        (fun δ : dichotomicNegativeCases X P ↦ 1 - p δ.1) := by
  rfl

/-- `dichotomicAuc` always lies in `[0, 1]`. -/
theorem dichotomicAuc_mem_Icc (X : ∀ i : n, Ω → E i) (P : Measure Ω)
    (p : Bipartition n → ℝ) :
    dichotomicAuc X P p ∈ Set.Icc 0 1 :=
  ProbabilityTheory.empiricalAuc_mem_Icc _ _

/-- **Perfect ROC separation characterization**: when both `dichotomicPositiveCases X P` and
`dichotomicNegativeCases X P` are nonempty, `dichotomicAuc X P p = 1` holds if and only if
every positive bipartition has a strictly smaller $p$-value than every negative bipartition. -/
theorem dichotomicAuc_eq_one_iff (X : ∀ i : n, Ω → E i) (P : Measure Ω)
    (hpos : (dichotomicPositiveCases X P).Nonempty)
    (hneg : (dichotomicNegativeCases X P).Nonempty)
    (p : Bipartition n → ℝ) :
    dichotomicAuc X P p = 1 ↔
      ∀ δ₁ : Bipartition n, IsDichotomicPositiveCase X P δ₁ →
        ∀ δ₀ : Bipartition n, IsDichotomicNegativeCase X P δ₀ → p δ₁ < p δ₀ := by
  have : Nonempty (dichotomicPositiveCases X P) := hpos.to_subtype
  have : Nonempty (dichotomicNegativeCases X P) := hneg.to_subtype
  rw [dichotomicAuc_def, ProbabilityTheory.empiricalAuc_eq_one_iff]
  refine ⟨fun h δ₁ hδ₁ δ₀ hδ₀ ↦ ?_, fun h δ₁ δ₀ ↦ ?_⟩
  · have hlt := h ⟨δ₁, (mem_dichotomicPositiveCases_iff X P δ₁).mpr hδ₁⟩
      ⟨δ₀, (mem_dichotomicNegativeCases_iff X P δ₀).mpr hδ₀⟩
    exact (sub_lt_sub_iff_left 1).mp hlt
  · exact sub_lt_sub_left
      (h δ₁.1 ((mem_dichotomicPositiveCases_iff X P δ₁.1).mp δ₁.2)
         δ₀.1 ((mem_dichotomicNegativeCases_iff X P δ₀.1).mp δ₀.2)) 1

end ClassificationEvaluation

end Papers.arxiv_2306_12984
