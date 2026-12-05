module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Batya Kenig, "Approximate Implication for
   Probabilistic Graphical Models", arXiv:2310.13942 (v1), https://arxiv.org/abs/2310.13942v1,
   DOI: https://doi.org/10.1613/jair.1.16467. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_13942.Defs

/-!
# Properties of Exact Implication (`arXiv:2310.13942v1`, Section 6)

Characterization and structural properties of exact conditional-independence implication over the
positive polymatroid cone $\Delta_n$ and the full polymatroid cone $\Gamma_n$, formalized under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2310_13942.example_imeasure_seven_vars` (`IMeasureBackround.tex`, Example 6.3)
- `Papers.arxiv_2310_13942.exactImplies_positivePolymatroidCone_iff` (`lem:implicationInclusion`)
- `Papers.arxiv_2310_13942.ciIMeasureSet_subset_of_exactImplies_polymatroidCone`
  (`corr:inclusionGamman`)
- `Papers.arxiv_2310_13942.exactImplies_erase_of_disjoint_ciIMeasureSet` (`lem:excludeSigma`)
- `Papers.arxiv_2310_13942.exactImplies_erase_of_subset_cond` (`corr:excludeSigma`)
- `Papers.arxiv_2310_13942.exists_mem_not_subset_cond_of_exactImplies`
  (`lem:simpleExistenceLemma`, repaired)
- `Papers.arxiv_2310_13942.counterexample_simpleExistenceLemma`
- `Papers.arxiv_2310_13942.ciEval_le_of_subset_triple` (`lem:chainRuleTechnicalLemma`)
- `Papers.arxiv_2310_13942.exists_cover_of_exactImplies_polymatroidCone`
  (`lem:implicationCovers`, repaired)
- `Papers.arxiv_2310_13942.counterexample_implicationCovers_trivialTarget`
- `Papers.arxiv_2310_13942.counterexample_implicationCovers_nonDisjoint`

## Source correspondence

From Batya Kenig, *Approximate Implication for Probabilistic Graphical Models*
(`arXiv:2310.13942v1`), `IMeasureBackround.tex` and
`PropertiesOfExactImplication.tex`:
- `IMeasureBackround.tex` (`\label{tab:ImeasureSummary}`, lines 53–55):
  `example_imeasure_seven_vars`.
- `\label{lem:implicationInclusion}`: `exactImplies_positivePolymatroidCone_iff`.
- `\label{corr:inclusionGamman}`: `ciIMeasureSet_subset_of_exactImplies_polymatroidCone`.
- `\label{lem:excludeSigma}`: `exactImplies_erase_of_disjoint_ciIMeasureSet`.
- `\label{corr:excludeSigma}`: `exactImplies_erase_of_subset_cond`.
- `\label{lem:simpleExistenceLemma}`: `exists_mem_not_subset_cond_of_exactImplies` (with
  explicit non-triviality guards `¬ τ.1 ⊆ τ.2.2` and `¬ τ.2.1 ⊆ τ.2.2`), plus
  `counterexample_simpleExistenceLemma`.
- `\label{lem:chainRuleTechnicalLemma}`: `ciEval_le_of_subset_triple`.
- `\label{lem:implicationCovers}`: `exists_cover_of_exactImplies_polymatroidCone` (with explicit
  non-triviality guards `¬ τ.1 ⊆ τ.2.2`, `¬ τ.2.1 ⊆ τ.2.2` and antecedent disjointness
  `∀ σ ∈ S, Disjoint σ.1 σ.2.1`), plus `counterexample_implicationCovers_trivialTarget` and
  `counterexample_implicationCovers_nonDisjoint`.

## Formalization Notes

1. **`PropertiesOfExactImplication.tex`, `lem:simpleExistenceLemma` (`arXiv:2310.13942v1`)**:
   the unguarded statement omits the non-triviality hypothesis that $\tau = (A; B \mid C)$ has
   $A \not\subseteq C$ and $B \not\subseteq C$. On `Fin 4`, the non-empty antecedent set
   $\Sigma = \{(\{2\}; \{3\} \mid \{1\})\}$ (with pairwise disjoint non-empty components) and
   consequent $\tau = (\{0\}; \{1\} \mid \{0\})$ (with non-empty components and $A \cap B =
   \emptyset$, yet $A \subseteq C$) satisfy $\Delta_4 \models_{\mathrm{EI}} \Sigma \implies \tau$,
   while the sole triple $\sigma \in \Sigma$ has $\sigma_Z = \{1\} \not\subseteq \{0\} = \tau_Z$
   (`counterexample_simpleExistenceLemma`). Adding `¬ τ.1 ⊆ τ.2.2` and `¬ τ.2.1 ⊆ τ.2.2`
   makes the existence claim hold (`exists_mem_not_subset_cond_of_exactImplies`).
2. **`PropertiesOfExactImplication.tex`, `lem:implicationCovers` (`arXiv:2310.13942v1`)**:
   the unguarded statement omits both non-triviality of $\tau$ ($A \not\subseteq C$ and
   $B \not\subseteq C$) and disjointness $X \cap Y = \emptyset$ for antecedents
   $\sigma = (X; Y \mid Z) \in \Sigma$. Without $A \not\subseteq C$ and $B \not\subseteq C$,
   on `Fin 4` the non-empty pairwise-disjoint antecedent set
   $\Sigma = \{(\{2\}; \{3\} \mid \{1\})\}$
   and $\tau = (\{0\}; \{1\} \mid \{0\})$ satisfy $\Gamma_4 \models_{\mathrm{EI}} \Sigma \implies
   \tau$ while $\mathrm{vars}(\tau) = \{0, 1\} \not\subseteq \{1, 2, 3\} = \mathrm{vars}(\sigma)$
   (`counterexample_implicationCovers_trivialTarget`). Without $X \cap Y = \emptyset$ on
   antecedents, on `Fin 3` the non-empty antecedent $\Sigma = \{(\{0\}; \{0\} \mid \{2\})\}$ and
   non-trivial pairwise-disjoint target $\tau = (\{0\}; \{1\} \mid \{2\})$ satisfy
   $\Gamma_3 \models_{\mathrm{EI}} \Sigma \implies \tau$ (since $I_h(\{0\}; \{0\} \mid \{2\}) =
   h(\{0, 2\}) - h(\{2\}) = 0$ forces $I_h(\{0\}; \{1\} \mid \{2\}) = 0$) even though
   $\mathrm{vars}(\tau) = \{0, 1, 2\} \not\subseteq \{0, 2\} = \mathrm{vars}(\sigma)$
   (`counterexample_implicationCovers_nonDisjoint`). Adding `¬ τ.1 ⊆ τ.2.2`, `¬ τ.2.1 ⊆ τ.2.2`,
   and `∀ σ ∈ S, Disjoint σ.1 σ.2.1` yields the repaired theorem
   (`exists_cover_of_exactImplies_polymatroidCone`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2310_13942

/-! ### Exact implication in the positive polymatroid cone $\Delta_n$ -/

section PositivePolymatroidImplication

private lemma entropyAtoms_union {V : Type*} [Fintype V] [DecidableEq V] (A B : Finset V) :
    InformationTheory.entropyAtoms (A ∪ B) =
      InformationTheory.entropyAtoms A ∪ InformationTheory.entropyAtoms B := by
  ext S
  simp only [InformationTheory.mem_entropyAtoms_iff, Finset.mem_union, Finset.Nonempty,
    Finset.mem_inter]
  exact ⟨fun ⟨x, hxS, hx⟩ ↦
      hx.elim (fun hA ↦ Or.inl ⟨x, hxS, hA⟩) (fun hB ↦ Or.inr ⟨x, hxS, hB⟩),
    fun h ↦ h.elim (fun ⟨x, hxS, hA⟩ ↦ ⟨x, hxS, Or.inl hA⟩)
      fun ⟨x, hxS, hB⟩ ↦ ⟨x, hxS, Or.inr hB⟩⟩

/-- **Seven-variable $I$-measure decomposition example** (`IMeasureBackround.tex`, lines 53–55 and
`\label{tab:ImeasureSummary}`): for the three pairwise disjoint variable blocks
$A = \{0, 1, 2\}$, $B = \{3, 4\}$, and $C = \{5, 6\}$ in `Fin 7` and any normalized set function
`h : Finset (Fin 7) → ℝ` (`h ∅ = 0`), $\mathrm{m}(A) = \mathrm{m}(\{0\}) \cup \mathrm{m}(\{1\})
\cup \mathrm{m}(\{2\})$, $\mathrm{m}(B) = \mathrm{m}(\{3\}) \cup \mathrm{m}(\{4\})$,
$\mathrm{m}^c(C) = \mathrm{m}^c(\{5\}) \cap \mathrm{m}^c(\{6\})$, $\mathrm{m}(A; B \mid C) =
\mathrm{m}(A) \cap \mathrm{m}(B) \cap \mathrm{m}^c(C)$, and summing $\mu_h^*$ over these atom
sets recovers $h(A)$, $h(B)$, and $I_h(A; B \mid C)$. -/
theorem example_imeasure_seven_vars {h : Finset (Fin 7) → ℝ} (hh : h ∅ = 0) :
    let A : Finset (Fin 7) := {0, 1, 2}
    let B : Finset (Fin 7) := {3, 4}
    let C : Finset (Fin 7) := {5, 6}
    Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧
    InformationTheory.entropyAtoms A =
      InformationTheory.entropyAtoms ({0} : Finset (Fin 7)) ∪
        InformationTheory.entropyAtoms {1} ∪ InformationTheory.entropyAtoms {2} ∧
    InformationTheory.entropyAtoms B =
      InformationTheory.entropyAtoms ({3} : Finset (Fin 7)) ∪ InformationTheory.entropyAtoms {4} ∧
    (Finset.univ \ InformationTheory.entropyAtoms C) =
      (Finset.univ \ InformationTheory.entropyAtoms ({5} : Finset (Fin 7))) ∩
        (Finset.univ \ InformationTheory.entropyAtoms {6}) ∧
    ciIMeasureSet (A, B, C) =
      InformationTheory.entropyAtoms A ∩ InformationTheory.entropyAtoms B ∩
        (Finset.univ \ InformationTheory.entropyAtoms C) ∧
    h A = ∑ S ∈ InformationTheory.entropyAtoms ({0} : Finset (Fin 7)) ∪
        InformationTheory.entropyAtoms {1} ∪ InformationTheory.entropyAtoms {2},
      InformationTheory.iMeasureAtom h S ∧
    h B = ∑ S ∈ InformationTheory.entropyAtoms ({3} : Finset (Fin 7)) ∪
        InformationTheory.entropyAtoms {4},
      InformationTheory.iMeasureAtom h S ∧
    ciEval h (A, B, C) =
      ∑ S ∈ InformationTheory.entropyAtoms A ∩ InformationTheory.entropyAtoms B ∩
          (Finset.univ \ InformationTheory.entropyAtoms C),
        InformationTheory.iMeasureAtom h S := by
  intro A B C
  have hA_atoms : InformationTheory.entropyAtoms A =
      InformationTheory.entropyAtoms ({0} : Finset (Fin 7)) ∪
        InformationTheory.entropyAtoms {1} ∪ InformationTheory.entropyAtoms {2} := by
    rw [show A = ({0} : Finset (Fin 7)) ∪ {1} ∪ {2} by decide, entropyAtoms_union,
      entropyAtoms_union]
  have hB_atoms : InformationTheory.entropyAtoms B =
      InformationTheory.entropyAtoms ({3} : Finset (Fin 7)) ∪
        InformationTheory.entropyAtoms {4} := by
    rw [show B = ({3} : Finset (Fin 7)) ∪ {4} by decide, entropyAtoms_union]
  have hC_compl : (Finset.univ \ InformationTheory.entropyAtoms C) =
      (Finset.univ \ InformationTheory.entropyAtoms ({5} : Finset (Fin 7))) ∩
        (Finset.univ \ InformationTheory.entropyAtoms {6}) := by
    rw [show C = ({5} : Finset (Fin 7)) ∪ {6} by decide, entropyAtoms_union]
    ext S; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_inter]; tauto
  have hABC_atoms : ciIMeasureSet (A, B, C) =
      InformationTheory.entropyAtoms A ∩ InformationTheory.entropyAtoms B ∩
        (Finset.univ \ InformationTheory.entropyAtoms C) := by
    ext S
    simp only [mem_ciIMeasureSet_iff, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and,
      InformationTheory.mem_entropyAtoms_iff, Finset.disjoint_iff_inter_eq_empty,
      Finset.not_nonempty_iff_eq_empty, and_assoc]
  refine ⟨by decide, by decide, by decide, hA_atoms, hB_atoms, hC_compl, hABC_atoms, ?_, ?_, ?_⟩
  · rw [← hA_atoms, InformationTheory.sum_iMeasureAtom_entropyAtoms hh]
  · rw [← hB_atoms, InformationTheory.sum_iMeasureAtom_entropyAtoms hh]
  · rw [← hABC_atoms, ciEval_eq_sum_iMeasureAtom hh]

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Characterization of exact implication over $\Delta_n$** (`lem:implicationInclusion`):
$\Delta_n \models_{\mathrm{EI}} S \implies \tau$ if and only if
$\mathrm{m}(\tau) \subseteq \mathrm{m}(S)$. -/
theorem exactImplies_positivePolymatroidCone_iff (S : Finset (CITriple V)) (τ : CITriple V) :
    ExactImplies (positivePolymatroidCone V) S τ ↔ ciIMeasureSet τ ⊆ ciSetIMeasureSet S := by
  refine ⟨fun himp A hAτ ↦ ?_, fun hsub h hh hS ↦ ?_⟩
  · by_contra hAS
    let w : Finset V → ℝ := fun B ↦ if B = A then 1 else 0
    let h : Finset V → ℝ := InformationTheory.polymatroidOfAtoms w
    have hh : h ∈ positivePolymatroidCone V :=
      polymatroidOfAtoms_mem_positivePolymatroidCone fun _ _ ↦ by
        dsimp only [w]; split_ifs <;> norm_num
    have hS0 : ciSetEval h S = 0 := by
      rw [ciSetEval_eq_zero_iff_forall_mem_ciSetIMeasureSet hh S]
      intro B hBS
      have hBA : B ≠ A := fun heq ↦ hAS (heq ▸ hBS)
      rw [InformationTheory.iMeasureAtom_polymatroidOfAtoms w
        (nonempty_of_mem_ciSetIMeasureSet hBS)]
      dsimp only [w]
      exact ite_eq_right_iff.mpr fun heq ↦ absurd heq hBA
    have hτ1 : ciEval h τ = 1 := by
      rw [ciEval_polymatroidOfAtoms, Finset.sum_eq_single A]
      · dsimp only [w]; exact ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne
      · intro B _ hBA; dsimp only [w]; exact ite_eq_right_iff.mpr fun heq ↦ absurd heq hBA
      · intro hnot; exact absurd hAτ hnot
    have hτ0 : ciEval h τ = 0 := himp h hh hS0
    linarith
  · rw [ciEval_eq_sum_iMeasureAtom hh.map_empty τ]
    have hzero := (ciSetEval_eq_zero_iff_forall_mem_ciSetIMeasureSet hh S).mp hS
    exact Finset.sum_eq_zero fun A hA ↦ hzero A (hsub hA)

/-- **Necessary $I$-measure inclusion over $\Gamma_n$** (`corr:inclusionGamman`): if
$\Gamma_n \models_{\mathrm{EI}} S \implies \tau$, then
$\mathrm{m}(\tau) \subseteq \mathrm{m}(S)$. -/
theorem ciIMeasureSet_subset_of_exactImplies_polymatroidCone {S : Finset (CITriple V)}
    {τ : CITriple V} (himp : ExactImplies (polymatroidCone V) S τ) :
    ciIMeasureSet τ ⊆ ciSetIMeasureSet S :=
  (exactImplies_positivePolymatroidCone_iff S τ).mp <|
    exactImplies_mono (positivePolymatroidCone_subset_polymatroidCone V) himp

/-- **Disjoint-atom antecedent removal over $\Delta_n$** (`lem:excludeSigma`):
if $\Delta_n \models_{\mathrm{EI}} S \implies \tau$ and $\mathrm{m}(\sigma)$ is disjoint from
$\mathrm{m}(\tau)$, then $\Delta_n \models_{\mathrm{EI}} S \setminus \{\sigma\} \implies \tau$. -/
theorem exactImplies_erase_of_disjoint_ciIMeasureSet {S : Finset (CITriple V)} {τ σ : CITriple V}
    (himp : ExactImplies (positivePolymatroidCone V) S τ)
    (hdisj : Disjoint (ciIMeasureSet σ) (ciIMeasureSet τ)) :
    ExactImplies (positivePolymatroidCone V) (S.erase σ) τ := by
  rw [exactImplies_positivePolymatroidCone_iff] at himp ⊢
  intro A hAτ
  obtain ⟨ρ, hρS, hAρ⟩ := mem_ciSetIMeasureSet_iff.mp (himp hAτ)
  have hρσ : ρ ≠ σ := fun heq ↦
    Finset.disjoint_left.mp hdisj (heq ▸ hAρ) hAτ
  exact mem_ciSetIMeasureSet_iff.mpr ⟨ρ, Finset.mem_erase.mpr ⟨hρσ, hρS⟩, hAρ⟩

/-- **Conditioning-inclusion antecedent removal over $\Delta_n$** (`corr:excludeSigma`):
if $\Delta_n \models_{\mathrm{EI}} S \implies \tau$ and at least one of $\tau_1 \subseteq \sigma_Z$,
$\tau_2 \subseteq \sigma_Z$, $\sigma_1 \subseteq \tau_Z$, or $\sigma_2 \subseteq \tau_Z$ holds,
then $\Delta_n \models_{\mathrm{EI}} S \setminus \{\sigma\} \implies \tau$. -/
theorem exactImplies_erase_of_subset_cond {S : Finset (CITriple V)} {τ σ : CITriple V}
    (himp : ExactImplies (positivePolymatroidCone V) S τ)
    (hsub : τ.1 ⊆ σ.2.2 ∨ τ.2.1 ⊆ σ.2.2 ∨ σ.1 ⊆ τ.2.2 ∨ σ.2.1 ⊆ τ.2.2) :
    ExactImplies (positivePolymatroidCone V) (S.erase σ) τ := by
  refine exactImplies_erase_of_disjoint_ciIMeasureSet himp ?_
  rw [Finset.disjoint_left]
  intro A hAσ hAτ
  rw [mem_ciIMeasureSet_iff] at hAσ hAτ
  rcases hsub with h1 | h2 | h3 | h4
  · obtain ⟨x, hx⟩ := hAτ.1
    rw [Finset.mem_inter] at hx
    exact Finset.disjoint_left.mp hAσ.2.2 hx.1 (h1 hx.2)
  · obtain ⟨x, hx⟩ := hAτ.2.1
    rw [Finset.mem_inter] at hx
    exact Finset.disjoint_left.mp hAσ.2.2 hx.1 (h2 hx.2)
  · obtain ⟨x, hx⟩ := hAσ.1
    rw [Finset.mem_inter] at hx
    exact Finset.disjoint_left.mp hAτ.2.2 hx.1 (h3 hx.2)
  · obtain ⟨x, hx⟩ := hAσ.2.1
    rw [Finset.mem_inter] at hx
    exact Finset.disjoint_left.mp hAτ.2.2 hx.1 (h4 hx.2)

/-- **Repaired existence of a non-trivial conditioning-contained antecedent**
(`lem:simpleExistenceLemma`): if $\Delta_n \models_{\mathrm{EI}} S \implies \tau$ and
$\tau$ satisfies $\tau_1 \not\subseteq \tau_Z$ and $\tau_2 \not\subseteq \tau_Z$, then there
exists $\sigma \in S$ with $\sigma_1 \not\subseteq \tau_Z$, $\sigma_2 \not\subseteq \tau_Z$, and
$\sigma_Z \subseteq \tau_Z$. -/
theorem exists_mem_not_subset_cond_of_exactImplies {S : Finset (CITriple V)} {τ : CITriple V}
    (himp : ExactImplies (positivePolymatroidCone V) S τ)
    (h1 : ¬ τ.1 ⊆ τ.2.2) (h2 : ¬ τ.2.1 ⊆ τ.2.2) :
    ∃ σ ∈ S, ¬ σ.1 ⊆ τ.2.2 ∧ ¬ σ.2.1 ⊆ τ.2.2 ∧ σ.2.2 ⊆ τ.2.2 := by
  rw [exactImplies_positivePolymatroidCone_iff] at himp
  let t : Finset V := Finset.univ \ τ.2.2
  have ht_mem : t ∈ ciIMeasureSet τ := by
    rw [mem_ciIMeasureSet_iff]
    obtain ⟨a, ha1, haZ⟩ := Finset.not_subset.mp h1
    obtain ⟨b, hb2, hbZ⟩ := Finset.not_subset.mp h2
    refine ⟨⟨a, Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, haZ⟩, ha1⟩⟩,
      ⟨b, Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hbZ⟩, hb2⟩⟩, ?_⟩
    exact Finset.sdiff_disjoint
  obtain ⟨σ, hσS, htσ⟩ := mem_ciSetIMeasureSet_iff.mp (himp ht_mem)
  rw [mem_ciIMeasureSet_iff] at htσ
  refine ⟨σ, hσS, ?_, ?_, ?_⟩
  · intro hsub1
    obtain ⟨x, hx⟩ := htσ.1
    rw [Finset.mem_inter] at hx
    exact (Finset.mem_sdiff.mp hx.1).2 (hsub1 hx.2)
  · intro hsub2
    obtain ⟨x, hx⟩ := htσ.2.1
    rw [Finset.mem_inter] at hx
    exact (Finset.mem_sdiff.mp hx.1).2 (hsub2 hx.2)
  · intro z hz
    by_contra hzZ
    have hzt : z ∈ t := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzZ⟩
    exact Finset.disjoint_left.mp htσ.2.2 hzt hz

/-- **Counterexample to unguarded `lem:simpleExistenceLemma`**: on `Fin 4`, the non-empty
antecedent set `S = {({2}, {3}, {1})}` (with pairwise disjoint non-empty components) and consequent
`τ = ({0}, {1}, {0})` (with non-empty components and `Disjoint τ.1 τ.2.1`, yet `τ.1 ⊆ τ.2.2`)
satisfy `ExactImplies (positivePolymatroidCone (Fin 4)) S τ`, while no `σ ∈ S` satisfies
`σ.2.2 ⊆ τ.2.2`. -/
theorem counterexample_simpleExistenceLemma :
    ∃ (S : Finset (CITriple (Fin 4))) (τ : CITriple (Fin 4)),
      S.Nonempty ∧
      (∀ σ ∈ S, σ.1.Nonempty ∧ σ.2.1.Nonempty ∧ σ.2.2.Nonempty ∧
        Disjoint σ.1 σ.2.1 ∧ Disjoint σ.1 σ.2.2 ∧ Disjoint σ.2.1 σ.2.2) ∧
      τ.1.Nonempty ∧ τ.2.1.Nonempty ∧ τ.2.2.Nonempty ∧ Disjoint τ.1 τ.2.1 ∧
      ExactImplies (positivePolymatroidCone (Fin 4)) S τ ∧
      ¬ ∃ σ ∈ S, ¬ σ.1 ⊆ τ.2.2 ∧ ¬ σ.2.1 ⊆ τ.2.2 ∧ σ.2.2 ⊆ τ.2.2 := by
  let σ₀ : CITriple (Fin 4) := ({2}, {3}, {1})
  let S : Finset (CITriple (Fin 4)) := {σ₀}
  let τ : CITriple (Fin 4) := ({0}, {1}, {0})
  refine ⟨S, τ, ⟨σ₀, Finset.mem_singleton_self σ₀⟩, ?_,
    by decide, by decide, by decide, by decide, fun h hh _ ↦ ?_, ?_⟩
  · intro σ hσ; rw [Finset.mem_singleton.mp hσ]; decide
  · exact ciEval_of_subset_left hh.isPolymatroidRank (by decide)
  · rintro ⟨σ, hσ, _, _, hsub⟩
    rw [Finset.mem_singleton] at hσ; subst hσ
    have h1 : (1 : Fin 4) ∈ ({0} : Finset (Fin 4)) := hsub (by decide)
    exact absurd h1 (by decide)

end PositivePolymatroidImplication

/-! ### Exact implication in the full polymatroid cone $\Gamma_n$ -/

section PolymatroidImplication

/-- **Polymatroid chain-rule monotonicity** (`lem:chainRuleTechnicalLemma`): if
$\tau_1 \subseteq \sigma_1$, $\tau_2 \subseteq \sigma_2$, $\sigma_Z \subseteq \tau_Z$, and
$\tau_Z \subseteq \mathrm{vars}(\sigma)$, then $h(\tau) \le h(\sigma)$ for every
$h \in \Gamma_n$. -/
theorem ciEval_le_of_subset_triple {V : Type*} [DecidableEq V] {σ τ : CITriple V}
    (h1 : τ.1 ⊆ σ.1) (h2 : τ.2.1 ⊆ σ.2.1) (h3 : σ.2.2 ⊆ τ.2.2) (h4 : τ.2.2 ⊆ ciVars σ)
    {h : Finset V → ℝ} (hh : h ∈ polymatroidCone V) :
    ciEval h τ ≤ ciEval h σ :=
  ciEval_le_of_subset hh h1 h2 h3 (ciVars_def σ ▸ h4)

private def parityFlip {V : Type*} [DecidableEq V]
    (U : Finset V) (a₁ : V) (f : V → Bool) : V → Bool :=
  if Even (U.filter fun v ↦ f v = true).card then f else Function.update f a₁ (!(f a₁))

private lemma parityFlip_eq_self_of_even {V : Type*} [DecidableEq V]
    (U : Finset V) (a₁ : V) {f : V → Bool}
    (hf : Even (U.filter fun v ↦ f v = true).card) :
    parityFlip U a₁ f = f := by
  dsimp only [parityFlip]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hf h

private lemma parityFlip_eq_update_of_odd {V : Type*} [DecidableEq V]
    (U : Finset V) (a₁ : V) {f : V → Bool}
    (hf : ¬ Even (U.filter fun v ↦ f v = true).card) :
    parityFlip U a₁ f = Function.update f a₁ (!(f a₁)) := by
  dsimp only [parityFlip]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hf

private lemma card_filter_update_toggle {V : Type*} [DecidableEq V]
    (U : Finset V) {v₀ : V} (hv₀ : v₀ ∈ U) (f : V → Bool) :
    (Even (U.filter fun v ↦ Function.update f v₀ (!(f v₀)) v = true).card ↔
      ¬ Even (U.filter fun v ↦ f v = true).card) := by
  let S₀ : Finset V := U.filter fun v ↦ f v = true
  let S₁ : Finset V := U.filter fun v ↦ Function.update f v₀ (!(f v₀)) v = true
  by_cases hfv : f v₀ = true
  · have hv₀S₀ : v₀ ∈ S₀ := Finset.mem_filter.mpr ⟨hv₀, hfv⟩
    have hv₀S₁ : v₀ ∉ S₁ := by simp [S₁, Function.update_self, hfv]
    have hS₁ : S₁ = S₀.erase v₀ := by
      ext v
      by_cases hvv₀ : v = v₀
      · subst hvv₀; simp [hv₀S₁]
      · simp only [S₁, Finset.mem_filter, Finset.mem_erase, hvv₀, ne_eq, not_false_eq_true,
          true_and, Function.update_of_ne hvv₀, S₀]
    have hcard : S₀.card = S₁.card + 1 := by
      rw [hS₁]
      exact (Finset.card_erase_add_one hv₀S₀).symm
    change Even S₁.card ↔ ¬ Even S₀.card
    rw [hcard, Nat.even_add_one, not_not]
  · have hfv' : f v₀ = false := Bool.eq_false_iff.mpr hfv
    have hv₀S₀ : v₀ ∉ S₀ := by simp [S₀, hfv']
    have hv₀S₁ : v₀ ∈ S₁ := by simp [S₁, hv₀, Function.update_self, hfv']
    have hS₁ : S₁ = insert v₀ S₀ := by
      ext v
      by_cases hvv₀ : v = v₀
      · subst hvv₀; simp [hv₀S₁]
      · simp [S₁, S₀, hvv₀]
    have hcard : S₁.card = S₀.card + 1 := by
      rw [hS₁]
      exact Finset.card_insert_of_notMem hv₀S₀
    change Even S₁.card ↔ ¬ Even S₀.card
    rw [hcard, Nat.even_add_one]

private lemma parityFlip_mem_even {V : Type*} [DecidableEq V]
    (U : Finset V) {a₁ : V} (ha₁ : a₁ ∈ U) (f : V → Bool) :
    Even (U.filter fun v ↦ parityFlip U a₁ f v = true).card := by
  by_cases hf : Even (U.filter fun v ↦ f v = true).card
  · rwa [parityFlip_eq_self_of_even U a₁ hf]
  · rw [parityFlip_eq_update_of_odd U a₁ hf]
    exact (card_filter_update_toggle U ha₁ f).mpr hf

private lemma parityFlip_update_even {V : Type*} [DecidableEq V]
    (U : Finset V) {a₁ : V} (ha₁ : a₁ ∈ U) {f : V → Bool}
    (hf : Even (U.filter fun v ↦ f v = true).card) :
    parityFlip U a₁ (Function.update f a₁ (!(f a₁))) = f := by
  have hodd : ¬ Even (U.filter fun v ↦ Function.update f a₁ (!(f a₁)) v = true).card :=
    fun hev ↦ ((card_filter_update_toggle U ha₁ f).mp hev) hf
  rw [parityFlip_eq_update_of_odd U a₁ hodd]
  ext v
  by_cases hv : v = a₁
  · subst hv; simp [Function.update_self]
  · simp [Function.update_of_ne hv]

private lemma parityFlip_preimage_card {V : Type*} [Fintype V] [DecidableEq V]
    (U : Finset V) {a₁ : V} (ha₁ : a₁ ∈ U) (h : V → Bool) :
    (Finset.univ.filter fun f : V → Bool ↦ parityFlip U a₁ f = h).card =
      if Even (U.filter fun v ↦ h v = true).card then 2 else 0 := by
  by_cases hh : Even (U.filter fun v ↦ h v = true).card
  · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hh hnot]
    let h' : V → Bool := Function.update h a₁ (!(h a₁))
    have hne : h ≠ h' := fun heq ↦ by
      have h0 : h a₁ = h' a₁ := congrFun heq a₁
      simp [h', Function.update_self] at h0
    have hpair : (Finset.univ.filter fun f : V → Bool ↦ parityFlip U a₁ f = h) = {h, h'} := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hf
        by_cases hev : Even (U.filter fun v ↦ f v = true).card
        · left; rwa [parityFlip_eq_self_of_even U a₁ hev] at hf
        · right
          rw [parityFlip_eq_update_of_odd U a₁ hev] at hf
          ext v
          by_cases hv : v = a₁
          · subst hv
            have hfa : (!f v) = h v := by
              have h0 := congrFun hf v
              rw [Function.update_self] at h0
              exact h0
            cases hf_val : f v <;> cases hh_val : h v <;>
              simp_all [h', Function.update_self]
          · have hfv : f v = h v := by
              have h0 := congrFun hf v
              rw [Function.update_of_ne hv] at h0
              exact h0
            simp [h', Function.update_of_ne hv, hfv]
      · rintro (rfl | rfl)
        · exact parityFlip_eq_self_of_even U a₁ hh
        · exact parityFlip_update_even U ha₁ hh
    rw [hpair, Finset.card_pair hne]
  · rw [ite_eq_right_iff.mpr fun hnot ↦ absurd hnot hh]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro f _ heq
    exact hh (heq ▸ parityFlip_mem_even U ha₁ f)

private lemma uniformFintype_bool_pi_apply {V : Type*} [Fintype V] (f : V → Bool) :
    (PMF.pi fun _ : V ↦ PMF.uniformFintype Bool) f = ((2 : ℝ≥0∞) ^ Fintype.card V)⁻¹ := by
  rw [PMF.pi_apply]
  have hterm : ∀ v : V, PMF.uniformFintype Bool (f v) = (2 : ℝ≥0∞)⁻¹ := fun v ↦ by
    rw [PMF.uniformFintype_apply, Fintype.card_bool]; norm_num
  simp_rw [hterm, Finset.prod_const, Finset.card_univ, ENNReal.inv_pow]

private lemma pmf_map_apply_fintype {α β : Type*} [Fintype α] [DecidableEq β]
    (p : PMF α) (f : α → β) (y : β) :
    (p.map f) y = ∑ a ∈ Finset.univ.filter (fun a ↦ f a = y), p a := by
  rw [PMF.map_apply, tsum_fintype, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rfl

private lemma parityPMF_apply {V : Type*} [Fintype V] [DecidableEq V]
    (U : Finset V) {a₁ : V} (ha₁ : a₁ ∈ U) (h : V → Bool) :
    let u : PMF (V → Bool) := PMF.pi fun _ : V ↦ PMF.uniformFintype Bool
    (u.map (parityFlip U a₁)) h =
      if Even (U.filter fun v ↦ h v = true).card then
        ((2 : ℝ≥0∞) ^ (Fintype.card V - 1))⁻¹
      else 0 := by
  intro u
  have hcard1 : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨a₁⟩
  rw [pmf_map_apply_fintype,
    Finset.sum_congr rfl (fun f _ ↦ uniformFintype_bool_pi_apply f),
    Finset.sum_const, nsmul_eq_mul, parityFlip_preimage_card U ha₁ h]
  by_cases hh : Even (U.filter fun v ↦ h v = true).card
  · simp only [hh, ↓reduceIte, Nat.cast_ofNat]
    have hpow : (2 : ℝ≥0∞) ^ Fintype.card V = 2 * (2 : ℝ≥0∞) ^ (Fintype.card V - 1) := by
      conv_lhs => rw [show Fintype.card V = 1 + (Fintype.card V - 1) by omega]
      rw [pow_add, pow_one]
    rw [hpow, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by simp)),
      ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  · simp only [hh, ↓reduceIte, Nat.cast_zero, zero_mul]

private lemma parityPMF_map_restrict_of_not_subset {V : Type*} [Fintype V] [DecidableEq V]
    (U : Finset V) {a₁ : V} (ha₁ : a₁ ∈ U) {D : Finset V} (hD : ¬ U ⊆ D) :
    let u : PMF (V → Bool) := PMF.pi fun _ : V ↦ PMF.uniformFintype Bool
    (u.map (parityFlip U a₁)).map D.restrict = u.map D.restrict := by
  intro u
  by_cases ha₁D : a₁ ∈ D
  · obtain ⟨v₀, hv₀U, hv₀D⟩ := Finset.not_subset.mp hD
    have hv₀a₁ : v₀ ≠ a₁ := fun heq ↦ hv₀D (heq ▸ ha₁D)
    ext g
    rw [pmf_map_apply_fintype, pmf_map_apply_fintype]
    let T : (V → Bool) → (V → Bool) := fun f ↦ Function.update f v₀ (!(f v₀))
    have hT_inv : ∀ f, T (T f) = f := fun f ↦ by
      ext v
      by_cases hv : v = v₀
      · subst hv; simp [T, Function.update_self]
      · simp [T, Function.update_of_ne hv]
    have hT_res : ∀ f, D.restrict (T f) = D.restrict f := fun f ↦ by
      ext ⟨v, hv⟩
      have hvv₀ : v ≠ v₀ := fun heq ↦ hv₀D (heq ▸ hv)
      exact Function.update_of_ne hvv₀ _ f
    let S₁ : Finset (V → Bool) := Finset.univ.filter fun f ↦ D.restrict f = g
    have hS₁_T : ∀ f ∈ S₁, T f ∈ S₁ := fun f hf ↦ by
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      rw [hT_res, hf]
    let S₁_even : Finset (V → Bool) :=
      S₁.filter fun f ↦ Even (U.filter fun v ↦ f v = true).card
    let S₁_odd : Finset (V → Bool) :=
      S₁.filter fun f ↦ ¬ Even (U.filter fun v ↦ f v = true).card
    have hbij : S₁_even.card = S₁_odd.card := by
      refine Finset.card_bij (fun f _ ↦ T f) ?_ ?_ ?_
      · intro f hf
        rw [Finset.mem_filter] at hf ⊢
        exact ⟨hS₁_T f hf.1, fun hev ↦ ((card_filter_update_toggle U hv₀U f).mp hev) hf.2⟩
      · intro f₁ _ f₂ _ heq
        simpa only [hT_inv] using congrArg T heq
      · intro f hf
        rw [Finset.mem_filter] at hf
        refine ⟨T f, Finset.mem_filter.mpr ⟨hS₁_T f hf.1, ?_⟩, hT_inv f⟩
        exact (card_filter_update_toggle U hv₀U f).mpr hf.2
    have hpart : S₁.card = S₁_even.card + S₁_odd.card := by
      have hdiff : S₁ \ S₁_even = S₁_odd := by
        ext f
        simp only [Finset.mem_sdiff, S₁_even, S₁_odd, Finset.mem_filter]
        tauto
      have hcs := Finset.card_sdiff_add_card_eq_card
        (Finset.filter_subset (fun f ↦ Even (U.filter fun v ↦ f v = true).card) S₁)
      rw [hdiff] at hcs
      change S₁_odd.card + S₁_even.card = S₁.card at hcs
      omega
    have hS₁_card : S₁.card = 2 * S₁_even.card := by omega
    have hcard1 : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨a₁⟩
    have hlhs : (∑ h ∈ S₁, (u.map (parityFlip U a₁)) h) =
        (S₁_even.card : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ (Fintype.card V - 1))⁻¹ := by
      have hfilt : (∑ h ∈ S₁, (u.map (parityFlip U a₁)) h) =
          ∑ h ∈ S₁_even, ((2 : ℝ≥0∞) ^ (Fintype.card V - 1))⁻¹ := by
        rw [show (∑ h ∈ S₁_even, ((2 : ℝ≥0∞) ^ (Fintype.card V - 1))⁻¹) =
            ∑ h ∈ S₁, if Even (U.filter fun v ↦ h v = true).card then
              ((2 : ℝ≥0∞) ^ (Fintype.card V - 1))⁻¹ else 0 from Finset.sum_filter _ _]
        exact Finset.sum_congr rfl fun h _ ↦ parityPMF_apply U ha₁ h
      rw [hfilt, Finset.sum_const, nsmul_eq_mul]
    have hrhs : (∑ f ∈ S₁, u f) =
        (S₁.card : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ Fintype.card V)⁻¹ := by
      rw [Finset.sum_congr rfl (fun f _ ↦ uniformFintype_bool_pi_apply f),
        Finset.sum_const, nsmul_eq_mul]
    change (∑ h ∈ S₁, (u.map (parityFlip U a₁)) h) = ∑ f ∈ S₁, u f
    rw [hlhs, hrhs, hS₁_card, Nat.cast_mul, Nat.cast_ofNat]
    have hpow : (2 : ℝ≥0∞) ^ Fintype.card V = 2 * (2 : ℝ≥0∞) ^ (Fintype.card V - 1) := by
      conv_lhs => rw [show Fintype.card V = 1 + (Fintype.card V - 1) by omega]
      rw [pow_add, pow_one]
    rw [hpow, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by simp))]
    calc (S₁_even.card : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ (Fintype.card V - 1))⁻¹
        = (S₁_even.card : ℝ≥0∞) *
            ((2 : ℝ≥0∞) * (2⁻¹ * ((2 : ℝ≥0∞) ^ (Fintype.card V - 1))⁻¹)) := by
          rw [← mul_assoc (2 : ℝ≥0∞), ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
      _ = (2 * (S₁_even.card : ℝ≥0∞)) * (2⁻¹ * ((2 : ℝ≥0∞) ^ (Fintype.card V - 1))⁻¹) := by
          ring
  · rw [PMF.map_comp]
    have hcomp : D.restrict ∘ parityFlip U a₁ = D.restrict := by
      ext f ⟨v, hv⟩
      dsimp only [Function.comp_apply, Finset.restrict, parityFlip]
      split_ifs
      · rfl
      · have hva₁ : v ≠ a₁ := fun heq ↦ ha₁D (heq ▸ hv)
        exact Function.update_of_ne hva₁ _ f
    rw [hcomp]

private lemma uniformFintype_bool_entropyBase :
    InformationTheory.pmfEntropyBase 2 (PMF.uniformFintype Bool) = 1 := by
  rw [InformationTheory.pmfEntropyBase_def, ← InformationTheory.pmfShannonEntropyReal_def,
    (InformationTheory.pmfShannonEntropyReal_eq_log_card_iff _).mpr rfl, Fintype.card_bool]
  simp only [Nat.cast_ofNat]
  exact div_self (Real.log_pos (by norm_num)).ne'

private lemma parityPMF_entropyBase_of_not_subset {V : Type*} [Fintype V] [DecidableEq V]
    (U : Finset V) {a₁ : V} (ha₁ : a₁ ∈ U) {D : Finset V} (hD : ¬ U ⊆ D) :
    let u : PMF (V → Bool) := PMF.pi fun _ : V ↦ PMF.uniformFintype Bool
    pmfSubsetEntropyBase (u.map (parityFlip U a₁)) D = D.card := by
  intro u
  rw [pmfSubsetEntropyBase_eq_pmfEntropyBase, parityPMF_map_restrict_of_not_subset U ha₁ hD,
    ← pmfSubsetEntropyBase_eq_pmfEntropyBase (X := fun _ ↦ Bool) u D, pmfSubsetEntropyBase_pi]
  simp [uniformFintype_bool_entropyBase]

private lemma parityPMF_entropyBase_univ_subset {V : Type*} [Fintype V] [DecidableEq V]
    (U : Finset V) {a₁ : V} (ha₁ : a₁ ∈ U) {D : Finset V} (hUD : U ⊆ D) :
    let u : PMF (V → Bool) := PMF.pi fun _ : V ↦ PMF.uniformFintype Bool
    pmfSubsetEntropyBase (u.map (parityFlip U a₁)) D = (D.card : ℝ) - 1 := by
  intro u
  let p : PMF (V → Bool) := u.map (parityFlip U a₁)
  let D' : Finset V := D.erase a₁
  have ha₁D : a₁ ∈ D := hUD ha₁
  have hnotD' : ¬ U ⊆ D' := fun hsub ↦ (Finset.notMem_erase a₁ D) (hsub ha₁)
  let proj : (∀ i : D, Bool) → (∀ i : D', Bool) := fun f i ↦ f ⟨i.1, Finset.erase_subset _ _ i.2⟩
  have hcomp : (D'.restrict : (V → Bool) → (∀ i : D', Bool)) = proj ∘ D.restrict := rfl
  have hproj_inj : Set.InjOn proj (p.map D.restrict).support := by
    intro g₁ hg₁ g₂ hg₂ hproj_eq
    rw [PMF.mem_support_iff, pmf_map_apply_fintype] at hg₁ hg₂
    have hex : ∀ g : ∀ i : D, Bool,
        (∑ f ∈ Finset.univ.filter (fun f : V → Bool ↦ D.restrict f = g), p f) ≠ 0 →
        ∃ f : V → Bool, Even (U.filter fun v ↦ f v = true).card ∧ D.restrict f = g := by
      intro g hne
      by_contra hnone
      apply hne
      refine Finset.sum_eq_zero fun f hf ↦ ?_
      rw [parityPMF_apply U ha₁ f]
      have hodd : ¬ Even (U.filter fun v ↦ f v = true).card := fun hev ↦
        hnone ⟨f, hev, (Finset.mem_filter.mp hf).2⟩
      exact ite_eq_right_iff.mpr fun hev ↦ absurd hev hodd
    obtain ⟨f₁, hf₁_even, hf₁_res⟩ := hex g₁ hg₁
    obtain ⟨f₂, hf₂_even, hf₂_res⟩ := hex g₂ hg₂
    have hagree : ∀ v ∈ D', f₁ v = f₂ v := fun v hv ↦ by
      have hvD : v ∈ D := Finset.erase_subset _ _ hv
      have h1 : proj g₁ ⟨v, hv⟩ = f₁ v := by
        rw [← hf₁_res]; rfl
      have h2 : proj g₂ ⟨v, hv⟩ = f₂ v := by
        rw [← hf₂_res]; rfl
      rw [← h1, ← h2, hproj_eq]
    have hagree_U_erase : ∀ v ∈ U.erase a₁, f₁ v = f₂ v := fun v hv ↦
      hagree v (Finset.erase_subset_erase _ hUD hv)
    have ha₁_eq : f₁ a₁ = f₂ a₁ := by
      let A₁ := U.filter fun v ↦ f₁ v = true
      let A₂ := U.filter fun v ↦ f₂ v = true
      have heq_erase : A₁.erase a₁ = A₂.erase a₁ := by
        ext v
        by_cases hva : v = a₁
        · subst hva; simp
        · simp only [A₁, A₂, Finset.mem_erase, hva, ne_eq, not_false_eq_true, true_and,
            Finset.mem_filter]
          constructor <;> rintro ⟨hvU, hfv⟩
          · exact ⟨hvU, (hagree_U_erase v (Finset.mem_erase.mpr ⟨hva, hvU⟩)).symm.trans hfv⟩
          · exact ⟨hvU, (hagree_U_erase v (Finset.mem_erase.mpr ⟨hva, hvU⟩)).trans hfv⟩
      by_cases hf1a : f₁ a₁ = true <;> by_cases hf2a : f₂ a₁ = true
      · rw [hf1a, hf2a]
      · exfalso
        have ha1 : a₁ ∈ A₁ := Finset.mem_filter.mpr ⟨ha₁, hf1a⟩
        have ha2 : a₁ ∉ A₂ := by simp [A₂, hf2a]
        have hA2_eq : A₂ = A₁.erase a₁ := by rw [heq_erase, Finset.erase_eq_self.mpr ha2]
        have hc : A₁.card = A₂.card + 1 := by
          rw [hA2_eq]; exact (Finset.card_erase_add_one ha1).symm
        obtain ⟨k₁, hk₁⟩ := hf₁_even
        obtain ⟨k₂, hk₂⟩ := hf₂_even
        change A₁.card = k₁ + k₁ at hk₁
        change A₂.card = k₂ + k₂ at hk₂
        omega
      · exfalso
        have ha1 : a₁ ∉ A₁ := by simp [A₁, hf1a]
        have ha2 : a₁ ∈ A₂ := Finset.mem_filter.mpr ⟨ha₁, hf2a⟩
        have hA1_eq : A₁ = A₂.erase a₁ := by rw [← heq_erase, Finset.erase_eq_self.mpr ha1]
        have hc : A₂.card = A₁.card + 1 := by
          rw [hA1_eq]; exact (Finset.card_erase_add_one ha2).symm
        obtain ⟨k₁, hk₁⟩ := hf₁_even
        obtain ⟨k₂, hk₂⟩ := hf₂_even
        change A₁.card = k₁ + k₁ at hk₁
        change A₂.card = k₂ + k₂ at hk₂
        omega
      · rw [Bool.eq_false_iff.mpr hf1a, Bool.eq_false_iff.mpr hf2a]
    rw [← hf₁_res, ← hf₂_res]
    ext ⟨v, hv⟩
    by_cases hva : v = a₁
    · subst hva; exact ha₁_eq
    · exact hagree v (Finset.mem_erase.mpr ⟨hva, hv⟩)
  have hent_eq : pmfSubsetEntropyBase p D = pmfSubsetEntropyBase p D' := by
    rw [pmfSubsetEntropyBase_def, pmfSubsetEntropyBase_def]
    congr 1
    rw [pmfSubsetEntropyReal_eq_pmfShannonEntropyReal,
      pmfSubsetEntropyReal_eq_pmfShannonEntropyReal, hcomp, ← PMF.map_comp]
    exact ((InformationTheory.pmfShannonEntropyReal_map_eq_iff (p.map D.restrict) proj).mpr
      hproj_inj).symm
  rw [hent_eq, parityPMF_entropyBase_of_not_subset U ha₁ hnotD',
    Finset.card_erase_of_mem ha₁D, Nat.cast_sub (Finset.card_pos.mpr ⟨a₁, ha₁D⟩), Nat.cast_one]

private lemma card_union_cond_eq {V : Type*} [DecidableEq V] (X Y Z : Finset V)
    (hXY : X ∩ Y ⊆ Z) :
    ((X ∪ Z).card : ℝ) + ((Y ∪ Z).card : ℝ) = ((X ∪ Y ∪ Z).card : ℝ) + (Z.card : ℝ) := by
  have hun : (X ∪ Z) ∪ (Y ∪ Z) = X ∪ Y ∪ Z := by
    ext v; simp only [Finset.mem_union]; tauto
  have hin : (X ∪ Z) ∩ (Y ∪ Z) = Z := by
    ext v
    simp only [Finset.mem_inter, Finset.mem_union]
    refine ⟨?_, fun hvZ ↦ ⟨Or.inr hvZ, Or.inr hvZ⟩⟩
    rintro ⟨hvX | hvZ, hvY | hvZ'⟩
    · exact hXY (Finset.mem_inter.mpr ⟨hvX, hvY⟩)
    · exact hvZ'
    · exact hvZ
    · exact hvZ
  have hnat : (X ∪ Z).card + (Y ∪ Z).card = (X ∪ Y ∪ Z).card + Z.card := by
    have h := (Finset.card_union_add_card_inter (X ∪ Z) (Y ∪ Z)).symm
    rwa [hun, hin] at h
  exact_mod_cast hnat

private lemma ciEval_parity_eq_zero_of_not_left {V : Type*} [Fintype V] [DecidableEq V]
    (U : Finset V) {a₁ : V} (ha₁ : a₁ ∈ U) (X Y Z : Finset V) (hXY : Disjoint X Y)
    (hmiss : ¬ (U ∩ X).Nonempty) :
    let u : PMF (V → Bool) := PMF.pi fun _ : V ↦ PMF.uniformFintype Bool
    ciEval (pmfSubsetEntropyBase (u.map (parityFlip U a₁))) (X, Y, Z) = 0 := by
  intro u
  have hdisjX : Disjoint U X :=
    Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hmiss)
  have hcard := card_union_cond_eq X Y Z
    (Finset.disjoint_iff_inter_eq_empty.mp hXY ▸ Finset.empty_subset _)
  rw [ciEval_apply]
  by_cases hcov : U ⊆ X ∪ Y ∪ Z
  · have hsub_YZ : U ⊆ Y ∪ Z := by
      intro v hv
      rcases Finset.mem_union.mp (hcov hv) with hvXY | hvZ
      · rcases Finset.mem_union.mp hvXY with hvX | hvY
        · exact absurd hvX (Finset.disjoint_left.mp hdisjX hv)
        · exact Finset.mem_union_left _ hvY
      · exact Finset.mem_union_right _ hvZ
    have hiff_XZ : U ⊆ X ∪ Z ↔ U ⊆ Z := by
      refine ⟨fun hsub v hv ↦ ?_, fun hsub ↦ hsub.trans Finset.subset_union_right⟩
      rcases Finset.mem_union.mp (hsub hv) with hvX | hvZ
      · exact absurd hvX (Finset.disjoint_left.mp hdisjX hv)
      · exact hvZ
    by_cases hZ : U ⊆ Z
    · have hXZ : U ⊆ X ∪ Z := hiff_XZ.mpr hZ
      rw [parityPMF_entropyBase_univ_subset U ha₁ hXZ,
        parityPMF_entropyBase_univ_subset U ha₁ hsub_YZ,
        parityPMF_entropyBase_univ_subset U ha₁ hcov,
        parityPMF_entropyBase_univ_subset U ha₁ hZ]
      linarith
    · have hXZ : ¬ U ⊆ X ∪ Z := fun h ↦ hZ (hiff_XZ.mp h)
      rw [parityPMF_entropyBase_of_not_subset U ha₁ hXZ,
        parityPMF_entropyBase_univ_subset U ha₁ hsub_YZ,
        parityPMF_entropyBase_univ_subset U ha₁ hcov,
        parityPMF_entropyBase_of_not_subset U ha₁ hZ]
      linarith
  · have hnot1 : ¬ U ⊆ X ∪ Z := fun hsub ↦
      hcov (hsub.trans (Finset.union_subset
        (Finset.subset_union_left.trans Finset.subset_union_left) Finset.subset_union_right))
    have hnot2 : ¬ U ⊆ Y ∪ Z := fun hsub ↦
      hcov (hsub.trans (Finset.union_subset
        (Finset.subset_union_right.trans Finset.subset_union_left) Finset.subset_union_right))
    have hnotZ : ¬ U ⊆ Z := fun hsub ↦ hcov (hsub.trans Finset.subset_union_right)
    rw [parityPMF_entropyBase_of_not_subset U ha₁ hnot1,
      parityPMF_entropyBase_of_not_subset U ha₁ hnot2,
      parityPMF_entropyBase_of_not_subset U ha₁ hcov,
      parityPMF_entropyBase_of_not_subset U ha₁ hnotZ]
    linarith

private theorem exists_cover_of_exactImplies_polymatroidCone_finite {V : Type*} [Finite V]
    [DecidableEq V] {S : Finset (CITriple V)} {τ : CITriple V}
    (himp : ExactImplies (polymatroidCone V) S τ)
    (h1 : ¬ τ.1 ⊆ τ.2.2) (h2 : ¬ τ.2.1 ⊆ τ.2.2) (hdisj : ∀ σ ∈ S, Disjoint σ.1 σ.2.1) :
    ∃ σ ∈ S, ciVars τ ⊆ ciVars σ ∧ (ciVars τ ∩ σ.1).Nonempty ∧
      (ciVars τ ∩ σ.2.1).Nonempty := by
  let _ : Fintype V := Fintype.ofFinite V
  have h12 : τ.1 ∩ τ.2.1 ⊆ τ.2.2 := by
    let w₁ : Finset V → ℝ := fun A ↦ if A.card = 1 then 1 else 0
    let h₁ : Finset V → ℝ := InformationTheory.polymatroidOfAtoms w₁
    have hh₁ : h₁ ∈ polymatroidCone V :=
      positivePolymatroidCone_subset_polymatroidCone V <|
        polymatroidOfAtoms_mem_positivePolymatroidCone fun _ _ ↦ by
          dsimp only [w₁]; split_ifs <;> norm_num
    have hS0 : ciSetEval h₁ S = 0 := by
      rw [ciSetEval_eq_zero_iff hh₁ S]
      intro σ hσ
      rw [ciEval_polymatroidOfAtoms]
      refine Finset.sum_eq_zero fun A hA ↦ ?_
      rw [mem_ciIMeasureSet_iff] at hA
      have hne1 : A.card ≠ 1 := by
        obtain ⟨x, hx⟩ := hA.1
        obtain ⟨y, hy⟩ := hA.2.1
        rw [Finset.mem_inter] at hx hy
        have hxy : x ≠ y := fun heq ↦ Finset.disjoint_left.mp (hdisj σ hσ) hx.2 (heq ▸ hy.2)
        have htwo : 2 ≤ A.card := Finset.one_lt_card.mpr ⟨x, hx.1, y, hy.1, hxy⟩
        omega
      dsimp only [w₁]
      exact ite_eq_right_iff.mpr fun h1c ↦ absurd h1c hne1
    have hτ0 : ciEval h₁ τ = 0 := himp h₁ hh₁ hS0
    rw [ciEval_polymatroidOfAtoms] at hτ0
    have hsum0 := (Finset.sum_eq_zero_iff_of_nonneg fun A _ ↦ by
      dsimp only [w₁]; split_ifs <;> norm_num).mp hτ0
    intro x hx
    rw [Finset.mem_inter] at hx
    by_contra hxZ
    have hmem : ({x} : Finset V) ∈ ciIMeasureSet τ := by
      rw [mem_ciIMeasureSet_iff]
      refine ⟨⟨x, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self x, hx.1⟩⟩,
        ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self x, hx.2⟩⟩,
        Finset.disjoint_singleton_left.mpr hxZ⟩
    have hw := hsum0 {x} hmem
    dsimp only [w₁] at hw
    rw [Finset.card_singleton, ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne] at hw
    norm_num at hw
  obtain ⟨a₁, ha₁_1, ha₁_Z⟩ := Finset.not_subset.mp h1
  have ha₁_vars : a₁ ∈ ciVars τ := subset_ciVars_left τ ha₁_1
  let u : PMF (V → Bool) := PMF.pi fun _ : V ↦ PMF.uniformFintype Bool
  let p : PMF (V → Bool) := u.map (parityFlip (ciVars τ) a₁)
  let hP : Finset V → ℝ := pmfSubsetEntropyBase p
  have hhP : hP ∈ polymatroidCone V := pmfSubsetEntropyBase_mem_polymatroidCone p
  have hP_eval_not_cover : ∀ σ ∈ S, ¬ (ciVars τ ⊆ ciVars σ ∧ (ciVars τ ∩ σ.1).Nonempty ∧
      (ciVars τ ∩ σ.2.1).Nonempty) → ciEval hP σ = 0 := by
    intro σ hσ hnot
    by_cases hcov : ciVars τ ⊆ ciVars σ
    · have hmiss : ¬ (ciVars τ ∩ σ.1).Nonempty ∨ ¬ (ciVars τ ∩ σ.2.1).Nonempty := by tauto
      rcases hmiss with hmissX | hmissY
      · exact ciEval_parity_eq_zero_of_not_left (ciVars τ) ha₁_vars σ.1 σ.2.1 σ.2.2
          (hdisj σ hσ) hmissX
      · rw [← ciEval_swap]
        exact ciEval_parity_eq_zero_of_not_left (ciVars τ) ha₁_vars σ.2.1 σ.1 σ.2.2
          (hdisj σ hσ).symm hmissY
    · have hnot1 : ¬ ciVars τ ⊆ σ.1 ∪ σ.2.2 := fun hsub ↦
        hcov (hsub.trans (Finset.union_subset (subset_ciVars_left σ) (subset_ciVars_cond σ)))
      have hnot2 : ¬ ciVars τ ⊆ σ.2.1 ∪ σ.2.2 := fun hsub ↦
        hcov (hsub.trans (Finset.union_subset (subset_ciVars_right σ) (subset_ciVars_cond σ)))
      have hnotZ : ¬ ciVars τ ⊆ σ.2.2 := fun hsub ↦
        hcov (hsub.trans (subset_ciVars_cond σ))
      have hnotU : ¬ ciVars τ ⊆ σ.1 ∪ σ.2.1 ∪ σ.2.2 := by rwa [← ciVars_def σ]
      have hcard := card_union_cond_eq σ.1 σ.2.1 σ.2.2
        (Finset.disjoint_iff_inter_eq_empty.mp (hdisj σ hσ) ▸ Finset.empty_subset _)
      dsimp only [hP, p]
      rw [ciEval_apply,
        parityPMF_entropyBase_of_not_subset (ciVars τ) ha₁_vars hnot1,
        parityPMF_entropyBase_of_not_subset (ciVars τ) ha₁_vars hnot2,
        parityPMF_entropyBase_of_not_subset (ciVars τ) ha₁_vars hnotU,
        parityPMF_entropyBase_of_not_subset (ciVars τ) ha₁_vars hnotZ]
      linarith
  have hP_tau : ciEval hP τ = 1 := by
    have hnot1 : ¬ ciVars τ ⊆ τ.1 ∪ τ.2.2 := by
      obtain ⟨b, hb2, hbZ⟩ := Finset.not_subset.mp h2
      intro hsub
      rcases Finset.mem_union.mp (hsub (subset_ciVars_right τ hb2)) with hb1 | hbZ'
      · exact hbZ (h12 (Finset.mem_inter.mpr ⟨hb1, hb2⟩))
      · exact hbZ hbZ'
    have hnot2 : ¬ ciVars τ ⊆ τ.2.1 ∪ τ.2.2 := by
      intro hsub
      rcases Finset.mem_union.mp (hsub ha₁_vars) with ha2 | haZ'
      · exact ha₁_Z (h12 (Finset.mem_inter.mpr ⟨ha₁_1, ha2⟩))
      · exact ha₁_Z haZ'
    have hnotZ : ¬ ciVars τ ⊆ τ.2.2 := fun hsub ↦ ha₁_Z (hsub ha₁_vars)
    have hsubU : ciVars τ ⊆ τ.1 ∪ τ.2.1 ∪ τ.2.2 := (ciVars_def τ).subset
    have hcard := card_union_cond_eq τ.1 τ.2.1 τ.2.2 h12
    dsimp only [hP, p]
    rw [ciEval_apply,
      parityPMF_entropyBase_of_not_subset (ciVars τ) ha₁_vars hnot1,
      parityPMF_entropyBase_of_not_subset (ciVars τ) ha₁_vars hnot2,
      parityPMF_entropyBase_univ_subset (ciVars τ) ha₁_vars hsubU,
      parityPMF_entropyBase_of_not_subset (ciVars τ) ha₁_vars hnotZ]
    linarith
  by_contra hnone
  have hS0 : ciSetEval hP S = 0 := by
    rw [ciSetEval_eq_zero_iff hhP S]
    intro σ hσ
    exact hP_eval_not_cover σ hσ fun hcov ↦ hnone ⟨σ, hσ, hcov⟩
  linarith [himp hP hhP hS0]

/-- **Repaired covering lemma for exact implication over $\Gamma_n$** (`lem:implicationCovers`):
if $\Gamma_n \models_{\mathrm{EI}} S \implies \tau$, $\tau$ is non-trivial
($\tau_1 \not\subseteq \tau_Z$ and $\tau_2 \not\subseteq \tau_Z$), and all triples in $S$ have
disjoint left and right parts (`∀ σ ∈ S, Disjoint σ.1 σ.2.1`), then there exists $\sigma \in S$
with $\mathrm{vars}(\tau) \subseteq \mathrm{vars}(\sigma)$,
$\mathrm{vars}(\tau) \cap \sigma_1 \ne \emptyset$, and
$\mathrm{vars}(\tau) \cap \sigma_2 \ne \emptyset$. -/
theorem exists_cover_of_exactImplies_polymatroidCone {V : Type*} [DecidableEq V]
    {S : Finset (CITriple V)} {τ : CITriple V}
    (himp : ExactImplies (polymatroidCone V) S τ)
    (h1 : ¬ τ.1 ⊆ τ.2.2) (h2 : ¬ τ.2.1 ⊆ τ.2.2) (hdisj : ∀ σ ∈ S, Disjoint σ.1 σ.2.1) :
    ∃ σ ∈ S, ciVars τ ⊆ ciVars σ ∧ (ciVars τ ∩ σ.1).Nonempty ∧
      (ciVars τ ∩ σ.2.1).Nonempty := by
  let W : Finset V := ciVars τ ∪ ciSetVars S
  let toW : Finset V → Finset ↥W := fun A ↦ W.attach.filter fun x ↦ x.1 ∈ A
  have mem_toW : ∀ (A : Finset V) (x : ↥W), x ∈ toW A ↔ x.1 ∈ A := fun A x ↦ by
    simp [toW]
  have toW_empty : toW ∅ = ∅ := by ext x; simp [mem_toW]
  have toW_mono : ∀ {A B : Finset V}, A ⊆ B → toW A ⊆ toW B := fun hAB x hx ↦
    (mem_toW _ x).mpr (hAB ((mem_toW _ x).mp hx))
  have toW_union : ∀ A B : Finset V, toW (A ∪ B) = toW A ∪ toW B := fun A B ↦ by
    ext x; simp [mem_toW]
  have toW_inter : ∀ A B : Finset V, toW (A ∩ B) = toW A ∩ toW B := fun A B ↦ by
    ext x; simp [mem_toW]
  have subset_of_toW_subset : ∀ {A B : Finset V}, A ⊆ W → toW A ⊆ toW B → A ⊆ B :=
    fun {A B} hAW hsub a ha ↦ (mem_toW B ⟨a, hAW ha⟩).mp (hsub ((mem_toW A ⟨a, hAW ha⟩).mpr ha))
  let tripleToW : CITriple V → CITriple ↥W := fun σ ↦ (toW σ.1, toW σ.2.1, toW σ.2.2)
  have toW_ciVars : ∀ σ : CITriple V, toW (ciVars σ) = ciVars (tripleToW σ) := fun σ ↦ by
    simp [ciVars_def, tripleToW, toW_union]
  let SW : Finset (CITriple ↥W) := S.image tripleToW
  let τW : CITriple ↥W := tripleToW τ
  have himpW : ExactImplies (polymatroidCone ↥W) SW τW := by
    intro g hg hgS
    let gext : Finset V → ℝ := fun A ↦ g (toW A)
    have hgext : gext ∈ polymatroidCone V :=
      ⟨by dsimp only [gext]; rw [toW_empty]; exact hg.map_empty,
        fun _ _ hAB ↦ hg.2.1 (toW_mono hAB),
        fun A B ↦ by dsimp only [gext]; rw [toW_union, toW_inter]; exact hg.2.2 _ _⟩
    have heval : ∀ σ : CITriple V, ciEval gext σ = ciEval g (tripleToW σ) := fun σ ↦ by
      simp [gext, ciEval_apply, tripleToW, toW_union]
    have hgext_S : ciSetEval gext S = 0 := by
      rw [ciSetEval_eq_zero_iff hgext S]
      intro σ hσ
      rw [heval]
      exact (ciSetEval_eq_zero_iff hg SW).mp hgS (tripleToW σ)
        (Finset.mem_image_of_mem tripleToW hσ)
    have hτ0 := himp gext hgext hgext_S
    rwa [heval] at hτ0
  have h1W : ¬ τW.1 ⊆ τW.2.2 := fun hsub ↦
    h1 (subset_of_toW_subset ((subset_ciVars_left τ).trans Finset.subset_union_left) hsub)
  have h2W : ¬ τW.2.1 ⊆ τW.2.2 := fun hsub ↦
    h2 (subset_of_toW_subset ((subset_ciVars_right τ).trans Finset.subset_union_left) hsub)
  have hdisjW : ∀ σW ∈ SW, Disjoint σW.1 σW.2.1 := by
    intro σW hσW
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hσW
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact Finset.disjoint_left.mp (hdisj σ hσ) ((mem_toW σ.1 x).mp hx1) ((mem_toW σ.2.1 x).mp hx2)
  obtain ⟨σW, hσW, hcovW, hxW, hyW⟩ :=
    exists_cover_of_exactImplies_polymatroidCone_finite himpW h1W h2W hdisjW
  obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hσW
  refine ⟨σ, hσ, ?_, ?_, ?_⟩
  · exact subset_of_toW_subset Finset.subset_union_left (by rwa [toW_ciVars, toW_ciVars])
  · obtain ⟨x, hx⟩ := hxW
    rw [← toW_ciVars, ← toW_inter, mem_toW] at hx
    exact ⟨x.1, hx⟩
  · obtain ⟨y, hy⟩ := hyW
    rw [← toW_ciVars, ← toW_inter, mem_toW] at hy
    exact ⟨y.1, hy⟩

/-- **Counterexample to unguarded `lem:implicationCovers` (trivial $\tau$)**: on `Fin 4`, the
non-empty pairwise-disjoint antecedent set `S = {({2}, {3}, {1})}` and consequent
`τ = ({0}, {1}, {0})` (with non-empty components and `Disjoint τ.1 τ.2.1`, yet `τ.1 ⊆ τ.2.2`)
satisfy `ExactImplies (polymatroidCone (Fin 4)) S τ`, while `ciVars τ = {0, 1}` is not contained
in `ciVars ({2}, {3}, {1}) = {1, 2, 3}`. -/
theorem counterexample_implicationCovers_trivialTarget :
    ∃ (S : Finset (CITriple (Fin 4))) (τ : CITriple (Fin 4)),
      S.Nonempty ∧
      (∀ σ ∈ S, σ.1.Nonempty ∧ σ.2.1.Nonempty ∧ σ.2.2.Nonempty ∧
        Disjoint σ.1 σ.2.1 ∧ Disjoint σ.1 σ.2.2 ∧ Disjoint σ.2.1 σ.2.2) ∧
      τ.1.Nonempty ∧ τ.2.1.Nonempty ∧ τ.2.2.Nonempty ∧ Disjoint τ.1 τ.2.1 ∧
      ExactImplies (polymatroidCone (Fin 4)) S τ ∧
      ¬ ∃ σ ∈ S, ciVars τ ⊆ ciVars σ ∧ (ciVars τ ∩ σ.1).Nonempty ∧
        (ciVars τ ∩ σ.2.1).Nonempty := by
  let σ₀ : CITriple (Fin 4) := ({2}, {3}, {1})
  let S : Finset (CITriple (Fin 4)) := {σ₀}
  let τ : CITriple (Fin 4) := ({0}, {1}, {0})
  refine ⟨S, τ, ⟨σ₀, Finset.mem_singleton_self σ₀⟩, ?_,
    by decide, by decide, by decide, by decide, fun h hh _ ↦ ?_, ?_⟩
  · intro σ hσ; rw [Finset.mem_singleton.mp hσ]; decide
  · exact ciEval_of_subset_left hh (by decide)
  · rintro ⟨σ, hσ, hcov, _⟩
    rw [Finset.mem_singleton] at hσ; subst hσ
    have h0 : (0 : Fin 4) ∈ ciVars σ₀ := hcov (by simp [τ])
    simp [σ₀] at h0

/-- **Counterexample to unguarded `lem:implicationCovers` (non-disjoint antecedent)**: on `Fin 3`,
the non-empty antecedent `S = {({0}, {0}, {2})}` and non-trivial pairwise-disjoint target
`τ = ({0}, {1}, {2})` (with non-empty components) satisfy
`ExactImplies (polymatroidCone (Fin 3)) S τ`, yet `ciVars τ = {0, 1, 2}` is not contained in
`ciVars ({0}, {0}, {2}) = {0, 2}`. -/
theorem counterexample_implicationCovers_nonDisjoint :
    ∃ (S : Finset (CITriple (Fin 3))) (τ : CITriple (Fin 3)),
      S.Nonempty ∧
      (∀ σ ∈ S, σ.1.Nonempty ∧ σ.2.1.Nonempty ∧ σ.2.2.Nonempty) ∧
      τ.1.Nonempty ∧ τ.2.1.Nonempty ∧ τ.2.2.Nonempty ∧
      ¬ τ.1 ⊆ τ.2.2 ∧ ¬ τ.2.1 ⊆ τ.2.2 ∧
      Disjoint τ.1 τ.2.1 ∧ Disjoint τ.1 τ.2.2 ∧ Disjoint τ.2.1 τ.2.2 ∧
      ExactImplies (polymatroidCone (Fin 3)) S τ ∧
      ¬ ∃ σ ∈ S, ciVars τ ⊆ ciVars σ ∧ (ciVars τ ∩ σ.1).Nonempty ∧
        (ciVars τ ∩ σ.2.1).Nonempty := by
  let σ₀ : CITriple (Fin 3) := ({0}, {0}, {2})
  let S : Finset (CITriple (Fin 3)) := {σ₀}
  let τ : CITriple (Fin 3) := ({0}, {1}, {2})
  refine ⟨S, τ, ⟨σ₀, Finset.mem_singleton_self σ₀⟩, ?_,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    fun h hh hS ↦ ?_, ?_⟩
  · intro σ hσ; rw [Finset.mem_singleton.mp hσ]; decide
  · rw [ciSetEval_singleton, ciEval_mk, InformationTheory.condMutualInfo_self_eq] at hS
    have hle : ciEval h τ ≤ h ({0} ∪ {2}) - h {2} := by
      have hmono : h ({1} ∪ {2}) ≤ h ({0} ∪ {1} ∪ {2}) :=
        hh.2.1 (Finset.union_subset
          (Finset.subset_union_right.trans Finset.subset_union_left) Finset.subset_union_right)
      dsimp only [τ]
      rw [ciEval_apply]
      linarith
    exact le_antisymm (hle.trans_eq hS) (ciEval_nonneg hh τ)
  · rintro ⟨σ, hσ, hcov, _⟩
    rw [Finset.mem_singleton] at hσ; subst hσ
    have h1 : (1 : Fin 3) ∈ ciVars σ₀ := hcov (by simp [τ])
    simp [σ₀] at h1

end PolymatroidImplication

end Papers.arxiv_2310_13942

end
