module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kel Levick, Ilan Shomorony, "Fundamental
   Limits of Multiple Sequence Reconstruction from Substrings", arXiv:2305.05820 (v1),
   https://arxiv.org/abs/2305.05820v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05820.Multiplicity

/-!
# Section IV.A — Difference De Bruijn Graph, Shared Nodes, and Step Rigidity

This module formalizes the difference de Bruijn graph construction and shared subpath uniqueness
from Section IV.A (`main.tex` lines 579–596) of Kel Levick and Ilan Shomorony,
*Fundamental Limits of Multiple Sequence Reconstruction from Substrings* (`arXiv:2305.05820v1`):

1. **Difference multisets and difference de Bruijn graph
   $\tilde{G}(\mathcal{Y}, \mathcal{X}, \tilde{\mathcal{X}})$**:
   - `commonSeqMultiset` ($\mathcal{X} \cap \tilde{\mathcal{X}}$), `diffSeqMultiset`
     ($\mathcal{X} - \tilde{\mathcal{X}}$), and `diffDistance` ($c = |\mathcal{X} -
     \tilde{\mathcal{X}}|$).
   - `multisetNodeMult_common_add_diff`, `multisetNodeMult_diff_eq`, `multisetEdgeMult_diff_eq`
     (`main.tex` Eqs. (6)–(8), lines 583–588): under
     $\bar{\mathcal{A}} \cap \bar{\mathcal{B}} \cap \bar{\mathcal{C}}$ and
     $\mathcal{Y}(\tilde{\mathcal{X}}) = \mathcal{Y}(\mathcal{X})$, node and edge multiplicities
     in $\mathcal{X} - \tilde{\mathcal{X}}$ equal those in $\tilde{\mathcal{X}} - \mathcal{X}$.
   - `diffSpectrum`, `diffDeBruijnNodes`, `diffDeBruijnGraph`, and symmetry
     `diffDeBruijnGraph_symm` (`main.tex` lines 591–592):
     $\tilde{G}(\mathcal{Y}, \mathcal{X}, \tilde{\mathcal{X}}) =
     \tilde{G}(\mathcal{Y}, \tilde{\mathcal{X}}, \mathcal{X})$.
2. **Shared nodes, maximal shared subpaths, and step rigidity**:
   - `diffSharedNodes`, `IsSharedSubpath`, `IsMaximalSharedSubpath`, and `sharedSubpathStarts`.
   - `step_rigidity_of_adj_diffSharedNodes`, `eq_of_adj_diffSharedNodes_right`,
     `eq_of_adj_diffSharedNodes_left`, and `eq_of_isMaximalSharedSubpath_of_head_eq`: under
     $2 \le k < n$ and $\mathcal{X} \notin \mathcal{A} \cup \mathcal{B} \cup \mathcal{C}$, every
     maximal shared subpath is uniquely determined by its start vertex.

## Main declarations

- `Papers.arxiv_2305_05820.commonSeqMultiset`,
  `Papers.arxiv_2305_05820.diffSeqMultiset`, `Papers.arxiv_2305_05820.diffDistance`
- `Papers.arxiv_2305_05820.multisetNodeMult_diff_eq`,
  `Papers.arxiv_2305_05820.multisetEdgeMult_diff_eq`
- `Papers.arxiv_2305_05820.diffSpectrum`, `Papers.arxiv_2305_05820.diffDeBruijnNodes`,
  `Papers.arxiv_2305_05820.diffDeBruijnGraph`,
  `Papers.arxiv_2305_05820.diffDeBruijnGraph_symm`
- `Papers.arxiv_2305_05820.diffSharedNodes`, `Papers.arxiv_2305_05820.IsSharedSubpath`,
  `Papers.arxiv_2305_05820.IsMaximalSharedSubpath`,
  `Papers.arxiv_2305_05820.sharedSubpathStarts`
- `Papers.arxiv_2305_05820.diffIndexFinset`,
  `Papers.arxiv_2305_05820.diffSeqMultiset_eq_map_diffIndexFinset`
- `Papers.arxiv_2305_05820.step_rigidity_of_adj_diffSharedNodes`,
  `Papers.arxiv_2305_05820.eq_of_isMaximalSharedSubpath_of_head_eq`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2305.05820v1`), Section IV.A
(lines 579–596, Eqs. (6)–(8)).

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2305_05820

/-! ### 1. Difference multisets and difference de Bruijn graph
$\tilde{G}(\mathcal{Y}, \mathcal{X}, \tilde{\mathcal{X}})$ -/

/-- The common sequence multiset $\mathcal{X} \cap \tilde{\mathcal{X}}$ of two ensembles
(`main.tex` line 586). -/
def commonSeqMultiset {m n : ℕ} (X X' : SeqEnsemble m n) : Multiset (Seq n) :=
  ensembleMultiset X ⊓ ensembleMultiset X'

/-- Definitional equation for `commonSeqMultiset`. -/
theorem commonSeqMultiset_def {m n : ℕ} (X X' : SeqEnsemble m n) :
    commonSeqMultiset X X' = ensembleMultiset X ⊓ ensembleMultiset X' := by rfl

/-- The difference sequence multiset $\mathcal{X} - \tilde{\mathcal{X}}$ of two ensembles
(`main.tex` line 581). -/
def diffSeqMultiset {m n : ℕ} (X X' : SeqEnsemble m n) : Multiset (Seq n) :=
  ensembleMultiset X - ensembleMultiset X'

/-- Definitional equation for `diffSeqMultiset`. -/
theorem diffSeqMultiset_def {m n : ℕ} (X X' : SeqEnsemble m n) :
    diffSeqMultiset X X' = ensembleMultiset X - ensembleMultiset X' := by rfl

/-- The set-difference distance $c = |\mathcal{X} - \tilde{\mathcal{X}}|$ between two ensembles
(`main.tex` line 582). -/
def diffDistance {m n : ℕ} (X X' : SeqEnsemble m n) : ℕ :=
  (diffSeqMultiset X X').card

/-- Definitional equation for `diffDistance`. -/
theorem diffDistance_def {m n : ℕ} (X X' : SeqEnsemble m n) :
    diffDistance X X' = (diffSeqMultiset X X').card := by rfl

/-- Symmetry of the common sequence multiset $\mathcal{X} \cap \tilde{\mathcal{X}}$. -/
theorem commonSeqMultiset_symm {m n : ℕ} (X X' : SeqEnsemble m n) :
    commonSeqMultiset X X' = commonSeqMultiset X' X :=
  inf_comm _ _

/-- Decomposition
$\mathcal{X} = (\mathcal{X} \cap \tilde{\mathcal{X}}) + (\mathcal{X} - \tilde{\mathcal{X}})$
as multisets. -/
theorem commonSeqMultiset_add_diffSeqMultiset {m n : ℕ} (X X' : SeqEnsemble m n) :
    commonSeqMultiset X X' + diffSeqMultiset X X' = ensembleMultiset X := by
  rw [commonSeqMultiset_def, diffSeqMultiset_def, add_comm]
  exact Multiset.sub_add_inter (ensembleMultiset X) (ensembleMultiset X')

/-- Symmetry of $c = |\mathcal{X} - \tilde{\mathcal{X}}| = |\tilde{\mathcal{X}} - \mathcal{X}|$. -/
theorem diffDistance_symm {m n : ℕ} (X X' : SeqEnsemble m n) :
    diffDistance X X' = diffDistance X' X := by
  have h1 := congr_arg Multiset.card (commonSeqMultiset_add_diffSeqMultiset X X')
  have h2 := congr_arg Multiset.card (commonSeqMultiset_add_diffSeqMultiset X' X)
  rw [Multiset.card_add, card_ensembleMultiset] at h1 h2
  rw [commonSeqMultiset_symm] at h1
  rw [diffDistance_def, diffDistance_def]
  omega

/-- `diffDistance X X' = 0` if and only if `SameUpToRelabeling X X'`. -/
theorem diffDistance_eq_zero_iff {m n : ℕ} (X X' : SeqEnsemble m n) :
    diffDistance X X' = 0 ↔ SameUpToRelabeling X X' := by
  rw [sameUpToRelabeling_iff_ensembleMultiset_eq]
  constructor
  · intro h0
    have hdiff : diffSeqMultiset X X' = 0 := Multiset.card_eq_zero.mp h0
    have hdiff' : diffSeqMultiset X' X = 0 :=
      Multiset.card_eq_zero.mp ((diffDistance_symm X' X).trans h0)
    have h1 := commonSeqMultiset_add_diffSeqMultiset X X'
    have h2 := commonSeqMultiset_add_diffSeqMultiset X' X
    rw [hdiff, add_zero] at h1
    rw [hdiff', add_zero, commonSeqMultiset_symm] at h2
    exact h1.symm.trans h2
  · intro hEq
    rw [diffDistance_def, diffSeqMultiset_def, hEq, tsub_self, Multiset.card_zero]

/-- Difference-decomposition identity for node multiplicities (`main.tex` lines 585–588):
$\mu_{\mathcal{X} \cap \tilde{\mathcal{X}}}(\mathbf{v}) +
\mu_{\mathcal{X} - \tilde{\mathcal{X}}}(\mathbf{v}) = \mu_{\mathcal{X}}(\mathbf{v})$. -/
theorem multisetNodeMult_common_add_diff {m n k : ℕ} (X X' : SeqEnsemble m n) (v : Seq k) :
    multisetNodeMult k (commonSeqMultiset X X') v +
      multisetNodeMult k (diffSeqMultiset X X') v = nodeMultiplicity k X v := by
  rw [← multisetNodeMult_add, commonSeqMultiset_add_diffSeqMultiset,
    multisetNodeMult_ensembleMultiset]

/-- Difference-decomposition identity for edge multiplicities (`main.tex` lines 585–588):
$\mu_{\mathcal{X} \cap \tilde{\mathcal{X}}}(e) +
\mu_{\mathcal{X} - \tilde{\mathcal{X}}}(e) = \mu_{\mathcal{X}}(e)$. -/
theorem multisetEdgeMult_common_add_diff {m n k : ℕ} (X X' : SeqEnsemble m n) (e : Seq (k + 1)) :
    multisetEdgeMult k (commonSeqMultiset X X') e +
      multisetEdgeMult k (diffSeqMultiset X X') e = edgeMultiplicity k X e := by
  rw [← multisetEdgeMult_add, commonSeqMultiset_add_diffSeqMultiset,
    multisetEdgeMult_ensembleMultiset]

/-- Symmetry of difference-multiset node multiplicities (`main.tex` line 589): under
$\bar{\mathcal{A}} \cap \bar{\mathcal{B}} \cap \bar{\mathcal{C}}$
and $\mathcal{Y}(\tilde{\mathcal{X}}) = \mathcal{Y}(\mathcal{X})$ ($2 \le k < n$),
$\mu_{\mathcal{X} - \tilde{\mathcal{X}}}(\mathbf{v}) =
\mu_{\tilde{\mathcal{X}} - \mathcal{X}}(\mathbf{v})$ for every node $\mathbf{v} \in \{0,1\}^k$. -/
theorem multisetNodeMult_diff_eq {m n k : ℕ} (hk2 : 2 ≤ k) (hkn : k < n)
    {X X' : SeqEnsemble m n} (hA : X ∉ eventA m n k) (hB : X ∉ eventB m n k)
    (hC : X ∉ eventC m n k) (hspec : spectrum k X' = spectrum k X) (v : Seq k) :
    multisetNodeMult k (diffSeqMultiset X X') v =
      multisetNodeMult k (diffSeqMultiset X' X) v := by
  have h1 := multisetNodeMult_common_add_diff X X' v
  have h2 := multisetNodeMult_common_add_diff X' X v
  have hfd := lemma_fulldet hk2 hkn hA hB hC hspec v
  rw [commonSeqMultiset_symm] at h1
  omega

/-- Symmetry of difference-multiset edge multiplicities (`main.tex` lines 589, 591): under
$\bar{\mathcal{A}} \cap \bar{\mathcal{B}} \cap \bar{\mathcal{C}}$ and
$\mathcal{Y}(\tilde{\mathcal{X}}) = \mathcal{Y}(\mathcal{X})$ ($2 \le k < n$),
$\mu_{\mathcal{X} - \tilde{\mathcal{X}}}(e) = \mu_{\tilde{\mathcal{X}} - \mathcal{X}}(e)$ for
every $(k+1)$-mer edge $e \in \{0,1\}^{k+1}$. -/
theorem multisetEdgeMult_diff_eq {m n k : ℕ} (hk2 : 2 ≤ k) (hkn : k < n)
    {X X' : SeqEnsemble m n} (hA : X ∉ eventA m n k) (hB : X ∉ eventB m n k)
    (hC : X ∉ eventC m n k) (hspec : spectrum k X' = spectrum k X) (e : Seq (k + 1)) :
    multisetEdgeMult k (diffSeqMultiset X X') e =
      multisetEdgeMult k (diffSeqMultiset X' X) e := by
  have h1 := multisetEdgeMult_common_add_diff X X' e
  have h2 := multisetEdgeMult_common_add_diff X' X e
  have hfd := lemma_fulldet_edge hk2 hkn hA hB hC hspec e
  rw [commonSeqMultiset_symm] at h1
  omega

/-- The $(k+1)$-mer spectrum of the difference multiset $\mathcal{X} - \tilde{\mathcal{X}}$
(`main.tex` line 591):
$\{e \in \{0,1\}^{k+1} \mid \mu_{\mathcal{X} - \tilde{\mathcal{X}}}(e) > 0\}$. -/
def diffSpectrum {m n : ℕ} (k : ℕ) (X X' : SeqEnsemble m n) : Finset (Seq (k + 1)) :=
  Finset.univ.filter fun e ↦ 0 < multisetEdgeMult k (diffSeqMultiset X X') e

/-- Definitional equation for `diffSpectrum`. -/
theorem diffSpectrum_def {m n : ℕ} (k : ℕ) (X X' : SeqEnsemble m n) :
    diffSpectrum k X X' =
      Finset.univ.filter fun e ↦ 0 < multisetEdgeMult k (diffSeqMultiset X X') e := by rfl

/-- Membership characterization of `diffSpectrum k X X'`. -/
@[simp, grind =]
theorem mem_diffSpectrum {m n k : ℕ} {X X' : SeqEnsemble m n} {e : Seq (k + 1)} :
    e ∈ diffSpectrum k X X' ↔ 0 < multisetEdgeMult k (diffSeqMultiset X X') e := by
  simp [diffSpectrum]

/-- The node set of the difference de Bruijn graph
$\tilde{G}(\mathcal{Y}, \mathcal{X}, \tilde{\mathcal{X}})$ (`main.tex` line 591):
$\{\mathbf{v} \in \{0,1\}^k \mid \mu_{\mathcal{X} - \tilde{\mathcal{X}}}(\mathbf{v}) > 0\}$. -/
def diffDeBruijnNodes {m n : ℕ} (k : ℕ) (X X' : SeqEnsemble m n) : Finset (Seq k) :=
  Finset.univ.filter fun v ↦ 0 < multisetNodeMult k (diffSeqMultiset X X') v

/-- Definitional equation for `diffDeBruijnNodes`. -/
theorem diffDeBruijnNodes_def {m n : ℕ} (k : ℕ) (X X' : SeqEnsemble m n) :
    diffDeBruijnNodes k X X' =
      Finset.univ.filter fun v ↦ 0 < multisetNodeMult k (diffSeqMultiset X X') v := by rfl

/-- Membership characterization of `diffDeBruijnNodes k X X'`. -/
@[simp, grind =]
theorem mem_diffDeBruijnNodes {m n k : ℕ} {X X' : SeqEnsemble m n} {v : Seq k} :
    v ∈ diffDeBruijnNodes k X X' ↔ 0 < multisetNodeMult k (diffSeqMultiset X X') v := by
  simp [diffDeBruijnNodes]

/-- The **difference de Bruijn graph** $\tilde{G}(\mathcal{Y}, \mathcal{X}, \tilde{\mathcal{X}})$
on vertex carrier `Seq k` (`main.tex` lines 591–593), defined as the spectrum de Bruijn subgraph
`spectrumDeBruijnGraph (diffSpectrum k X X')`. -/
def diffDeBruijnGraph {m n : ℕ} (k : ℕ) (X X' : SeqEnsemble m n) : Digraph (Seq k) :=
  spectrumDeBruijnGraph (diffSpectrum k X X')

/-- Definitional identification of `diffDeBruijnGraph` as `spectrumDeBruijnGraph` on
`diffSpectrum k X X'`. -/
theorem diffDeBruijnGraph_def {m n : ℕ} (k : ℕ) (X X' : SeqEnsemble m n) :
    diffDeBruijnGraph k X X' = spectrumDeBruijnGraph (diffSpectrum k X X') := by rfl

/-- Adjacency characterization for `diffDeBruijnGraph k X X'`. -/
@[simp, grind =]
theorem diffDeBruijnGraph_adj {m n : ℕ} (k : ℕ) (X X' : SeqEnsemble m n) (u v : Seq k) :
    (diffDeBruijnGraph k X X').Adj u v ↔
      ∃ e ∈ diffSpectrum k X X', Fin.init e = u ∧ Fin.tail e = v := by
  rw [diffDeBruijnGraph_def, spectrumDeBruijnGraph_adj]

/-- Every edge of `diffDeBruijnGraph k X X'` ($k \ge 1$) is a shift-adjacent edge in the ambient
de Bruijn digraph `deBruijnDigraph Bool k`. -/
theorem deBruijnAdj_of_diffDeBruijnGraph_adj {m n k : ℕ} (hk : 1 ≤ k)
    {X X' : SeqEnsemble m n} {u v : Seq k} (h : (diffDeBruijnGraph k X X').Adj u v) :
    DeBruijnAdj ((DeBruijnVertex.equivTuple Bool k).symm u)
      ((DeBruijnVertex.equivTuple Bool k).symm v) := by
  rw [diffDeBruijnGraph_def] at h
  exact deBruijnAdj_of_spectrumDeBruijnGraph_adj hk h

/-- Under $\bar{\mathcal{A}} \cap \bar{\mathcal{B}} \cap \bar{\mathcal{C}}$ and
$\mathcal{Y}(\tilde{\mathcal{X}}) = \mathcal{Y}(\mathcal{X})$ ($2 \le k < n$), the difference
$(k+1)$-mer spectrum is symmetric (`main.tex` line 592):
`diffSpectrum k X X' = diffSpectrum k X' X`. -/
theorem diffSpectrum_symm {m n k : ℕ} (hk2 : 2 ≤ k) (hkn : k < n)
    {X X' : SeqEnsemble m n} (hA : X ∉ eventA m n k) (hB : X ∉ eventB m n k)
    (hC : X ∉ eventC m n k) (hspec : spectrum k X' = spectrum k X) :
    diffSpectrum k X X' = diffSpectrum k X' X := by
  ext e
  simp only [mem_diffSpectrum, multisetEdgeMult_diff_eq hk2 hkn hA hB hC hspec e]

/-- Under $\bar{\mathcal{A}} \cap \bar{\mathcal{B}} \cap \bar{\mathcal{C}}$ and
$\mathcal{Y}(\tilde{\mathcal{X}}) = \mathcal{Y}(\mathcal{X})$ ($2 \le k < n$), the difference
node set is symmetric (`main.tex` line 591):
`diffDeBruijnNodes k X X' = diffDeBruijnNodes k X' X`. -/
theorem diffDeBruijnNodes_symm {m n k : ℕ} (hk2 : 2 ≤ k) (hkn : k < n)
    {X X' : SeqEnsemble m n} (hA : X ∉ eventA m n k) (hB : X ∉ eventB m n k)
    (hC : X ∉ eventC m n k) (hspec : spectrum k X' = spectrum k X) :
    diffDeBruijnNodes k X X' = diffDeBruijnNodes k X' X := by
  ext v
  simp only [mem_diffDeBruijnNodes, multisetNodeMult_diff_eq hk2 hkn hA hB hC hspec v]

/-- Under $\bar{\mathcal{A}} \cap \bar{\mathcal{B}} \cap \bar{\mathcal{C}}$ and
$\mathcal{Y}(\tilde{\mathcal{X}}) = \mathcal{Y}(\mathcal{X})$ ($2 \le k < n$), the difference de
Bruijn graph is symmetric (`main.tex` line 592):
$\tilde{G}(\mathcal{Y}, \mathcal{X}, \tilde{\mathcal{X}}) =
\tilde{G}(\mathcal{Y}, \tilde{\mathcal{X}}, \mathcal{X})$. -/
theorem diffDeBruijnGraph_symm {m n k : ℕ} (hk2 : 2 ≤ k) (hkn : k < n)
    {X X' : SeqEnsemble m n} (hA : X ∉ eventA m n k) (hB : X ∉ eventB m n k)
    (hC : X ∉ eventC m n k) (hspec : spectrum k X' = spectrum k X) :
    diffDeBruijnGraph k X X' = diffDeBruijnGraph k X' X := by
  ext u v
  simp only [diffDeBruijnGraph_adj, diffSpectrum_symm hk2 hkn hA hB hC hspec]

/-! ### 2. Shared nodes, shared subpaths, maximal shared subpaths, and start nodes -/

/-- Decidability of adjacency in `diffDeBruijnGraph k X X'`. -/
instance instDecidableRelDiffDeBruijnGraphAdj {m n k : ℕ} (X X' : SeqEnsemble m n) :
    DecidableRel (diffDeBruijnGraph k X X').Adj :=
  fun u v ↦ decidable_of_iff
    (∃ e ∈ diffSpectrum k X X', Fin.init e = u ∧ Fin.tail e = v)
    (diffDeBruijnGraph_adj k X X' u v).symm

/-- Shared nodes
$\{\mathbf{v} \in \{0,1\}^k \mid \mu_{\mathcal{X} - \tilde{\mathcal{X}}}(\mathbf{v}) = 2\}$ in
$\tilde{G}(\mathcal{Y}, \mathcal{X}, \tilde{\mathcal{X}})$ (`main.tex` line 595). -/
def diffSharedNodes {m n : ℕ} (k : ℕ) (X X' : SeqEnsemble m n) : Finset (Seq k) :=
  Finset.univ.filter fun v ↦ multisetNodeMult k (diffSeqMultiset X X') v = 2

/-- Membership characterization of `diffSharedNodes k X X'`. -/
@[simp, grind =]
theorem mem_diffSharedNodes {m n k : ℕ} {X X' : SeqEnsemble m n} {v : Seq k} :
    v ∈ diffSharedNodes k X X' ↔ multisetNodeMult k (diffSeqMultiset X X') v = 2 := by
  simp [diffSharedNodes]

/-- Symmetry of `diffSharedNodes` under $\bar{\mathcal{A}} \cap \bar{\mathcal{B}} \cap
\bar{\mathcal{C}}$ and $\mathcal{Y}(\tilde{\mathcal{X}}) = \mathcal{Y}(\mathcal{X})$. -/
theorem diffSharedNodes_symm {m n k : ℕ} (hk2 : 2 ≤ k) (hkn : k < n)
    {X X' : SeqEnsemble m n} (hA : X ∉ eventA m n k) (hB : X ∉ eventB m n k)
    (hC : X ∉ eventC m n k) (hspec : spectrum k X' = spectrum k X) :
    diffSharedNodes k X X' = diffSharedNodes k X' X := by
  ext v; simp only [mem_diffSharedNodes, multisetNodeMult_diff_eq hk2 hkn hA hB hC hspec v]

/-- A non-empty directed walk in $\tilde{G}(\mathcal{Y}, \mathcal{X}, \tilde{\mathcal{X}})$ whose
vertices all lie in `diffSharedNodes k X X'` (`main.tex` line 595). -/
def IsSharedSubpath {m n : ℕ} (k : ℕ) (X X' : SeqEnsemble m n) (p : List (Seq k)) : Prop :=
  p ≠ [] ∧ p.IsChain (diffDeBruijnGraph k X X').Adj ∧ ∀ v ∈ p, v ∈ diffSharedNodes k X X'

/-- Equivalence unfolding `IsSharedSubpath k X X' p`. -/
@[simp, grind =]
theorem isSharedSubpath_iff {m n k : ℕ} {X X' : SeqEnsemble m n} {p : List (Seq k)} :
    IsSharedSubpath k X X' p ↔
      p ≠ [] ∧ p.IsChain (diffDeBruijnGraph k X X').Adj ∧ ∀ v ∈ p, v ∈ diffSharedNodes k X X' :=
  Iff.rfl

/-- Every shared subpath is non-empty. -/
theorem IsSharedSubpath.ne_nil {m n k : ℕ} {X X' : SeqEnsemble m n} {p : List (Seq k)}
    (hp : IsSharedSubpath k X X' p) : p ≠ [] :=
  (isSharedSubpath_iff.mp hp).1

/-- Every shared subpath is a directed chain in `diffDeBruijnGraph k X X'`. -/
theorem IsSharedSubpath.isChain {m n k : ℕ} {X X' : SeqEnsemble m n} {p : List (Seq k)}
    (hp : IsSharedSubpath k X X' p) : p.IsChain (diffDeBruijnGraph k X X').Adj :=
  (isSharedSubpath_iff.mp hp).2.1

/-- Every vertex on a shared subpath belongs to `diffSharedNodes k X X'`. -/
theorem IsSharedSubpath.mem_diffSharedNodes {m n k : ℕ} {X X' : SeqEnsemble m n}
    {p : List (Seq k)} (hp : IsSharedSubpath k X X' p) {v : Seq k} (hv : v ∈ p) :
    v ∈ diffSharedNodes k X X' :=
  (isSharedSubpath_iff.mp hp).2.2 v hv

/-- A **maximal shared subpath** in $\tilde{G}(\mathcal{Y}, \mathcal{X}, \tilde{\mathcal{X}})$
(`main.tex` line 595). -/
def IsMaximalSharedSubpath {m n : ℕ} (k : ℕ) (X X' : SeqEnsemble m n)
    (p : List (Seq k)) : Prop :=
  IsSharedSubpath k X X' p ∧
    (∀ u ∈ diffSharedNodes k X X', ∀ h : p ≠ [], ¬ (diffDeBruijnGraph k X X').Adj u (p.head h)) ∧
    (∀ w ∈ diffSharedNodes k X X', ∀ h : p ≠ [],
      ¬ (diffDeBruijnGraph k X X').Adj (p.getLast h) w)

/-- Equivalence unfolding `IsMaximalSharedSubpath k X X' p`. -/
@[simp, grind =]
theorem isMaximalSharedSubpath_iff {m n k : ℕ} {X X' : SeqEnsemble m n} {p : List (Seq k)} :
    IsMaximalSharedSubpath k X X' p ↔
      IsSharedSubpath k X X' p ∧
        (∀ u ∈ diffSharedNodes k X X', ∀ h : p ≠ [],
          ¬ (diffDeBruijnGraph k X X').Adj u (p.head h)) ∧
        (∀ w ∈ diffSharedNodes k X X', ∀ h : p ≠ [],
          ¬ (diffDeBruijnGraph k X X').Adj (p.getLast h) w) :=
  Iff.rfl

/-- Underlying shared subpath of a maximal shared subpath. -/
theorem IsMaximalSharedSubpath.isSharedSubpath {m n k : ℕ} {X X' : SeqEnsemble m n}
    {p : List (Seq k)} (hp : IsMaximalSharedSubpath k X X' p) :
    IsSharedSubpath k X X' p :=
  (isMaximalSharedSubpath_iff.mp hp).1

/-- Every maximal shared subpath is non-empty. -/
theorem IsMaximalSharedSubpath.ne_nil {m n k : ℕ} {X X' : SeqEnsemble m n} {p : List (Seq k)}
    (hp : IsMaximalSharedSubpath k X X' p) : p ≠ [] :=
  hp.isSharedSubpath.ne_nil

/-- No vertex in `diffSharedNodes k X X'` has an edge into the head of a maximal shared subpath. -/
theorem IsMaximalSharedSubpath.no_pred {m n k : ℕ} {X X' : SeqEnsemble m n} {p : List (Seq k)}
    (hp : IsMaximalSharedSubpath k X X' p) {u : Seq k} (hu : u ∈ diffSharedNodes k X X') :
    ¬ (diffDeBruijnGraph k X X').Adj u (p.head hp.ne_nil) :=
  (isMaximalSharedSubpath_iff.mp hp).2.1 u hu hp.ne_nil

/-- No vertex in `diffSharedNodes k X X'` has an edge out of the last vertex of a maximal shared
subpath. -/
theorem IsMaximalSharedSubpath.no_succ {m n k : ℕ} {X X' : SeqEnsemble m n} {p : List (Seq k)}
    (hp : IsMaximalSharedSubpath k X X' p) {w : Seq k} (hw : w ∈ diffSharedNodes k X X') :
    ¬ (diffDeBruijnGraph k X X').Adj (p.getLast hp.ne_nil) w :=
  (isMaximalSharedSubpath_iff.mp hp).2.2 w hw hp.ne_nil

/-- Start nodes of maximal shared subpaths in
$\tilde{G}(\mathcal{Y}, \mathcal{X}, \tilde{\mathcal{X}})$: nodes in `diffSharedNodes k X X'` with
no incoming edge in $\tilde{G}$ from `diffSharedNodes k X X'`. -/
def sharedSubpathStarts {m n : ℕ} (k : ℕ) (X X' : SeqEnsemble m n) : Finset (Seq k) :=
  (diffSharedNodes k X X').filter fun v ↦
    ∀ u ∈ diffSharedNodes k X X', ¬ (diffDeBruijnGraph k X X').Adj u v

/-- Membership characterization of `sharedSubpathStarts k X X'`. -/
@[simp, grind =]
theorem mem_sharedSubpathStarts {m n k : ℕ} {X X' : SeqEnsemble m n} {v : Seq k} :
    v ∈ sharedSubpathStarts k X X' ↔
      v ∈ diffSharedNodes k X X' ∧
        ∀ u ∈ diffSharedNodes k X X', ¬ (diffDeBruijnGraph k X X').Adj u v := by
  simp [sharedSubpathStarts]

/-- Every start node in `sharedSubpathStarts k X X'` lies in `diffSharedNodes k X X'`. -/
theorem sharedSubpathStarts_subset_diffSharedNodes {m n k : ℕ} (X X' : SeqEnsemble m n) :
    sharedSubpathStarts k X X' ⊆ diffSharedNodes k X X' :=
  Finset.filter_subset _ _

/-- Symmetry of `sharedSubpathStarts` under $\bar{\mathcal{A}} \cap \bar{\mathcal{B}} \cap
\bar{\mathcal{C}}$ and $\mathcal{Y}(\tilde{\mathcal{X}}) = \mathcal{Y}(\mathcal{X})$. -/
theorem sharedSubpathStarts_symm {m n k : ℕ} (hk2 : 2 ≤ k) (hkn : k < n)
    {X X' : SeqEnsemble m n} (hA : X ∉ eventA m n k) (hB : X ∉ eventB m n k)
    (hC : X ∉ eventC m n k) (hspec : spectrum k X' = spectrum k X) :
    sharedSubpathStarts k X X' = sharedSubpathStarts k X' X := by
  ext v
  simp only [mem_sharedSubpathStarts, diffSharedNodes_symm hk2 hkn hA hB hC hspec,
    diffDeBruijnGraph_symm hk2 hkn hA hB hC hspec]

/-- The head vertex of every maximal shared subpath belongs to `sharedSubpathStarts k X X'`. -/
theorem head_mem_sharedSubpathStarts_of_isMaximalSharedSubpath {m n k : ℕ}
    {X X' : SeqEnsemble m n} {p : List (Seq k)} (hp : IsMaximalSharedSubpath k X X' p) :
    p.head hp.ne_nil ∈ sharedSubpathStarts k X X' := by
  rw [mem_sharedSubpathStarts]
  exact ⟨hp.isSharedSubpath.mem_diffSharedNodes (List.head_mem hp.ne_nil), fun _ hu ↦ hp.no_pred hu⟩

/-! ### 3. Difference index set and step rigidity on `diffSharedNodes` -/

private lemma two_le_card_of_two_mem {α : Type*} {s : Finset α}
    {x y : α} (hx : x ∈ s) (hy : y ∈ s) (hne : x ≠ y) : 2 ≤ s.card := by
  classical
  have hsub : ({x, y} : Finset α) ⊆ s := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  simpa [Finset.card_pair hne] using Finset.card_le_card hsub

/-- Sequence indices $i \in \mathrm{Fin}\ m$ with $\mathbf{x}_i \in \mathcal{X} -
\tilde{\mathcal{X}}$. -/
def diffIndexFinset {m n : ℕ} (X X' : SeqEnsemble m n) : Finset (Fin m) :=
  Finset.univ.filter fun i ↦ X i ∈ diffSeqMultiset X X'

/-- Membership characterization of `diffIndexFinset X X'`. -/
@[simp, grind =]
theorem mem_diffIndexFinset {m n : ℕ} {X X' : SeqEnsemble m n} {i : Fin m} :
    i ∈ diffIndexFinset X X' ↔ X i ∈ diffSeqMultiset X X' := by
  simp [diffIndexFinset]

/-- Under $k \le n$ and $\mathcal{X} \notin \mathcal{C}$, `X` is injective. -/
theorem injective_of_not_eventC {m n k : ℕ} (hkn : k ≤ n) {X : SeqEnsemble m n}
    (hC : X ∉ eventC m n k) : Function.Injective X := by
  intro i j hij; by_contra hne
  exact hC (mem_eventC.mpr (Or.inl ⟨hkn, i, j, ⟨0, by omega⟩, Or.inr hne, by rw [hij]⟩))

/-- Under $k \le n$ and $\mathcal{X} \notin \mathcal{C}$,
`diffSeqMultiset X X' = (diffIndexFinset X X').val.map X`. -/
theorem diffSeqMultiset_eq_map_diffIndexFinset {m n k : ℕ} (hkn : k ≤ n)
    {X X' : SeqEnsemble m n} (hC : X ∉ eventC m n k) :
    diffSeqMultiset X X' = (diffIndexFinset X X').val.map X := by
  have hinj := injective_of_not_eventC hkn hC
  have hnodup_ens : Multiset.Nodup (ensembleMultiset X) := by
    rw [ensembleMultiset_def]
    exact Finset.univ.nodup.map hinj
  have hnodup_diff : Multiset.Nodup (diffSeqMultiset X X') :=
    Multiset.nodup_iff_count_le_one.mpr fun x ↦
      (Multiset.count_le_of_le x (Multiset.sub_le_self _ _)).trans
        (Multiset.nodup_iff_count_le_one.mp hnodup_ens x)
  have hnodup_map : Multiset.Nodup ((diffIndexFinset X X').val.map X) :=
    (diffIndexFinset X X').nodup.map hinj
  refine (Multiset.Nodup.ext hnodup_diff hnodup_map).mpr fun y ↦ ?_
  simp only [Multiset.mem_map, Finset.mem_val, mem_diffIndexFinset]
  refine ⟨fun hy ↦ ?_, by rintro ⟨i, hi, rfl⟩; exact hi⟩
  have hy_ens : y ∈ ensembleMultiset X := Multiset.mem_of_le (Multiset.sub_le_self _ _) hy
  simp only [ensembleMultiset_def, Multiset.mem_map, Finset.mem_val, Finset.mem_univ,
    true_and] at hy_ens
  rcases hy_ens with ⟨i, rfl⟩; exact ⟨i, hy, rfl⟩

/-- Under $k \le n$ and $\mathcal{X} \notin \mathcal{C}$,
`(diffIndexFinset X X').card = diffDistance X X'`. -/
theorem card_diffIndexFinset {m n k : ℕ} (hkn : k ≤ n) {X X' : SeqEnsemble m n}
    (hC : X ∉ eventC m n k) :
    (diffIndexFinset X X').card = diffDistance X X' := by
  rw [diffDistance_def, diffSeqMultiset_eq_map_diffIndexFinset hkn hC, Multiset.card_map,
    Finset.card_def]

/-- Node multiplicity in $\mathcal{X} - \tilde{\mathcal{X}}$ as a sum over `diffIndexFinset X X'`.
-/
theorem multisetNodeMult_diffSeqMultiset_eq_sum_diffIndexFinset {m n k : ℕ} (hkn : k ≤ n)
    {X X' : SeqEnsemble m n} (hC : X ∉ eventC m n k) (v : Seq k) :
    multisetNodeMult k (diffSeqMultiset X X') v =
      ∑ i ∈ diffIndexFinset X X', seqNodeMult k (X i) v := by
  simp only [multisetNodeMult_def, diffSeqMultiset_eq_map_diffIndexFinset hkn hC,
    Finset.sum, Multiset.map_map]; rfl

/-- Edge multiplicity in $\mathcal{X} - \tilde{\mathcal{X}}$ as a sum over `diffIndexFinset X X'`.
-/
theorem multisetEdgeMult_diffSeqMultiset_eq_sum_diffIndexFinset {m n k : ℕ} (hkn : k ≤ n)
    {X X' : SeqEnsemble m n} (hC : X ∉ eventC m n k) (e : Seq (k + 1)) :
    multisetEdgeMult k (diffSeqMultiset X X') e =
      ∑ i ∈ diffIndexFinset X X', seqEdgeMult k (X i) e := by
  simp only [multisetEdgeMult_def, diffSeqMultiset_eq_map_diffIndexFinset hkn hC,
    Finset.sum, Multiset.map_map]; rfl

/-- `multisetNodeMult k (diffSeqMultiset X X') v ≤ nodeMultiplicity k X v`. -/
theorem multisetNodeMult_diffSeqMultiset_le_nodeMultiplicity {m n k : ℕ}
    (X X' : SeqEnsemble m n) (v : Seq k) :
    multisetNodeMult k (diffSeqMultiset X X') v ≤ nodeMultiplicity k X v := by
  have h := multisetNodeMult_common_add_diff X X' v; omega

/-- `multisetEdgeMult k (diffSeqMultiset X X') e ≤ edgeMultiplicity k X e`. -/
theorem multisetEdgeMult_diffSeqMultiset_le_edgeMultiplicity {m n k : ℕ}
    (X X' : SeqEnsemble m n) (e : Seq (k + 1)) :
    multisetEdgeMult k (diffSeqMultiset X X') e ≤ edgeMultiplicity k X e := by
  have h := multisetEdgeMult_common_add_diff X X' e; omega

/-- If two distinct sequences $i \ne j$ in `diffIndexFinset X X'` share a $k$-mer $v$, then
$v \in \mathrm{diffSharedNodes}\ k\ X\ X'$. -/
theorem mem_diffSharedNodes_of_two_kmerAt_eq {m n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n)
    {X X' : SeqEnsemble m n} (hA : X ∉ eventA m n k) (hB : X ∉ eventB m n k)
    (hC : X ∉ eventC m n k) {i j : Fin m}
    (hi : i ∈ diffIndexFinset X X') (hj : j ∈ diffIndexFinset X X') (hij : i ≠ j)
    {a b : Fin (n + 1 - k)} {v : Seq k}
    (ha : kmerAt k (X i) a = v) (hb : kmerAt k (X j) b = v) :
    v ∈ diffSharedNodes k X X' := by
  rw [mem_diffSharedNodes]
  have hle2 : multisetNodeMult k (diffSeqMultiset X X') v ≤ 2 :=
    (multisetNodeMult_diffSeqMultiset_le_nodeMultiplicity X X' v).trans
      (nodeMultiplicity_le_two_of_not_eventA_not_eventB_not_eventC hk2 hkn hA hB hC v)
  have hge2 : 2 ≤ multisetNodeMult k (diffSeqMultiset X X') v := by
    rw [multisetNodeMult_diffSeqMultiset_eq_sum_diffIndexFinset hkn hC]
    have hsub : ({i, j} : Finset (Fin m)) ⊆ diffIndexFinset X X' := by
      intro l hl; simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl <;> assumption
    have hi1 : 1 ≤ seqNodeMult k (X i) v := by
      rw [seqNodeMult_def, Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, Finset.card_pos]
      exact ⟨a, by simp [ha]⟩
    have hj1 : 1 ≤ seqNodeMult k (X j) v := by
      rw [seqNodeMult_def, Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, Finset.card_pos]
      exact ⟨b, by simp [hb]⟩
    calc 2 = 1 + 1 := rfl
      _ ≤ seqNodeMult k (X i) v + seqNodeMult k (X j) v := add_le_add hi1 hj1
      _ = ∑ l ∈ ({i, j} : Finset (Fin m)), seqNodeMult k (X l) v := by rw [Finset.sum_pair hij]
      _ ≤ ∑ l ∈ diffIndexFinset X X', seqNodeMult k (X l) v := Finset.sum_le_sum_of_subset hsub
  omega

/-- Every shared node $v \in \mathrm{diffSharedNodes}\ k\ X\ X'$ occurs in two distinct sequences
$i_1 \ne i_2$ in `diffIndexFinset X X'`. -/
theorem exists_two_mem_diffIndexFinset_of_mem_diffSharedNodes {m n k : ℕ} (hkn : k ≤ n)
    {X X' : SeqEnsemble m n} (hA : X ∉ eventA m n k) (hC : X ∉ eventC m n k)
    {v : Seq k} (hv : v ∈ diffSharedNodes k X X') :
    ∃ (i₁ i₂ : Fin m) (a₁ a₂ : Fin (n + 1 - k)),
      i₁ ∈ diffIndexFinset X X' ∧ i₂ ∈ diffIndexFinset X X' ∧ i₁ ≠ i₂ ∧
      kmerAt k (X i₁) a₁ = v ∧ kmerAt k (X i₂) a₂ = v := by
  rw [mem_diffSharedNodes,
    multisetNodeMult_diffSeqMultiset_eq_sum_diffIndexFinset hkn hC] at hv
  let S := (diffIndexFinset X X').filter fun i ↦ 0 < seqNodeMult k (X i) v
  have hsum : ∑ i ∈ diffIndexFinset X X', seqNodeMult k (X i) v =
      ∑ i ∈ S, seqNodeMult k (X i) v := by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hni ↦ ?_
    simp only [S, Finset.mem_filter, hi, true_and, not_lt, Nat.le_zero] at hni; exact hni
  have hcard : 1 < S.card := by
    have hle : ∑ i ∈ S, seqNodeMult k (X i) v ≤ ∑ _i ∈ S, 1 :=
      Finset.sum_le_sum fun i _ ↦ seqNodeMult_le_one_of_not_eventA hA i v
    rw [← hsum, hv, Finset.sum_const, smul_eq_mul, mul_one] at hle; omega
  rw [Finset.one_lt_card_iff] at hcard
  rcases hcard with ⟨i₁, i₂, hi₁, hi₂, hne⟩
  simp only [S, Finset.mem_filter, seqNodeMult_def, Finset.card_pos] at hi₁ hi₂
  rcases hi₁ with ⟨hi₁_mem, ⟨a₁, ha₁⟩⟩; rcases hi₂ with ⟨hi₂_mem, ⟨a₂, ha₂⟩⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha₁ ha₂
  exact ⟨i₁, i₂, a₁, a₂, hi₁_mem, hi₂_mem, hne, ha₁, ha₂⟩

/-- If $i_1 \ne i_2$ and $\mathbf{x}_{i_1}(a_1) = \mathbf{x}_{i_2}(a_2) = v$, then any occurrence
$\mathbf{x}_j(b) = v$ satisfies $(j, b) = (i_1, a_1)$ or $(j, b) = (i_2, a_2)$. -/
theorem eq_or_eq_of_kmerAt_eq_of_two_kmerAt_eq {m n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n)
    {X : SeqEnsemble m n} (hA : X ∉ eventA m n k) (hB : X ∉ eventB m n k)
    (hC : X ∉ eventC m n k) {i₁ i₂ j : Fin m} {a₁ a₂ b : Fin (n + 1 - k)} {v : Seq k}
    (hi12 : i₁ ≠ i₂) (h1 : kmerAt k (X i₁) a₁ = v) (h2 : kmerAt k (X i₂) a₂ = v)
    (hj : kmerAt k (X j) b = v) : (j, b) = (i₁, a₁) ∨ (j, b) = (i₂, a₂) := by
  by_contra hnot; push Not at hnot
  have hle := nodeMultiplicity_le_two_of_not_eventA_not_eventB_not_eventC hk2 hkn hA hB hC v
  rw [nodeMultiplicity_eq_card_filter] at hle
  have hsub : ({(i₁, a₁), (i₂, a₂), (j, b)} : Finset (Fin m × Fin (n + 1 - k))) ⊆
      Finset.univ.filter fun p ↦ kmerAt k (X p.1) p.2 = v := by
    intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hp with rfl | rfl | rfl <;> assumption
  have hcard := Finset.card_le_card hsub
  have h3 : ({(i₁, a₁), (i₂, a₂), (j, b)} : Finset (Fin m × Fin (n + 1 - k))).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair]
    · exact fun h ↦ hnot.2 h.symm
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h ↦ hi12 (congr_arg Prod.fst h), fun h ↦ hnot.1 h.symm⟩
  omega

private lemma kmerAt_succ_eq_of_not_eventB {m n k : ℕ} (hk2 : 2 ≤ k)
    {X : SeqEnsemble m n} (hB : X ∉ eventB m n k) {p q j₂ : Fin m}
    {ap aq b₂ : Fin (n + 1 - k)} (hap : ap.val + 1 < n + 1 - k) (haq : aq.val + 1 < n + 1 - k)
    (hpq : p ≠ q) (hpj2 : p ≠ j₂) (h1 : kmerAt k (X p) ap = kmerAt k (X q) aq)
    (h2 : kmerAt k (X p) ⟨ap.val + 1, hap⟩ = kmerAt k (X j₂) b₂) :
    kmerAt k (X q) ⟨aq.val + 1, haq⟩ = kmerAt k (X j₂) b₂ := by
  have hnotB : ¬ (q ≠ j₂ ∨ (q = j₂ ∧ (b₂.val : ℤ) - (aq.val : ℤ) ≠
      ((ap.val + 1 : ℕ) : ℤ) - (ap.val : ℤ))) := fun hcond ↦
    hB (mem_eventB.mpr ⟨p, q, j₂, ap, ⟨ap.val + 1, hap⟩, aq, b₂, hpq, hpj2, h1, h2,
      by dsimp; omega, by dsimp; omega, hcond⟩)
  push Not at hnotB; obtain ⟨rfl, hdiff⟩ := hnotB
  have hd := hdiff rfl; congr 1; ext; dsimp; omega

/-- **Step rigidity on `diffSharedNodes`**: if $u, v \in \mathrm{diffSharedNodes}\ k\ X\ X'$ are
connected by a directed edge in $\tilde{G}(\mathcal{Y}, \mathcal{X}, \tilde{\mathcal{X}})$ and
$u = \mathbf{x}_{i_1}(a_1) = \mathbf{x}_{i_2}(a_2)$ with $i_1 \ne i_2$, then
$v = \mathbf{x}_{i_1}(a_1 + 1) = \mathbf{x}_{i_2}(a_2 + 1)$. -/
theorem step_rigidity_of_adj_diffSharedNodes {m n k : ℕ} (hk2 : 2 ≤ k) (hkn : k < n)
    {X X' : SeqEnsemble m n} (hA : X ∉ eventA m n k) (hB : X ∉ eventB m n k)
    (hC : X ∉ eventC m n k) {u v : Seq k} (hv : v ∈ diffSharedNodes k X X')
    (hadj : (diffDeBruijnGraph k X X').Adj u v)
    {i₁ i₂ : Fin m} {a₁ a₂ : Fin (n + 1 - k)} (hi12 : i₁ ≠ i₂)
    (hu1 : kmerAt k (X i₁) a₁ = u) (hu2 : kmerAt k (X i₂) a₂ = u) :
    ∃ (ha₁ : a₁.val + 1 < n + 1 - k) (ha₂ : a₂.val + 1 < n + 1 - k),
      kmerAt k (X i₁) ⟨a₁.val + 1, ha₁⟩ = v ∧ kmerAt k (X i₂) ⟨a₂.val + 1, ha₂⟩ = v := by
  have ha1_bounds := pos_and_lt_of_kmerAt_eq_of_not_eventC (by omega) hC
    (fun h ↦ hi12 (congr_arg Prod.fst h)) (hu1.trans hu2.symm)
  have ha2_bounds := pos_and_lt_of_kmerAt_eq_of_not_eventC (by omega) hC
    (fun h ↦ hi12.symm (congr_arg Prod.fst h)) (hu2.trans hu1.symm)
  refine ⟨by omega, by omega, ?_⟩
  rw [diffDeBruijnGraph_adj] at hadj
  rcases hadj with ⟨e, he, hinit, htail⟩
  rw [mem_diffSpectrum] at he
  have he_mem : e ∈ spectrum k X := one_le_edgeMultiplicity_iff_mem_spectrum.mp
    (lt_of_lt_of_le he (multisetEdgeMult_diffSeqMultiset_le_edgeMultiplicity X X' e))
  rw [mem_spectrum] at he_mem; rcases he_mem with ⟨i₀, c₀, rfl⟩
  rw [init_kp1merAt] at hinit; rw [tail_kp1merAt] at htail
  rcases exists_two_mem_diffIndexFinset_of_mem_diffSharedNodes (by omega) hA hC hv with
    ⟨j₁, j₂, b₁, b₂, _, _, hj12, hv1, hv2⟩
  have hstep : ∀ (p q : Fin m) (ap aq : Fin (n + 1 - k)) (hap : ap.val + 1 < n + 1 - k)
      (haq : aq.val + 1 < n + 1 - k),
      p ≠ q → kmerAt k (X p) ap = u → kmerAt k (X q) aq = u →
      kmerAt k (X p) ⟨ap.val + 1, hap⟩ = v → kmerAt k (X q) ⟨aq.val + 1, haq⟩ = v := by
    intro p q ap aq hap haq hpq hpu hqu hpv
    rcases eq_or_eq_of_kmerAt_eq_of_two_kmerAt_eq hk2 (by omega) hA hB hC hj12 hv1 hv2 hpv with
      hpair1 | hpair2
    · have hpj1 : p = j₁ := congr_arg Prod.fst hpair1; subst hpj1
      exact (kmerAt_succ_eq_of_not_eventB hk2 hB hap haq hpq hj12
        (hpu.trans hqu.symm) (hpv.trans hv2.symm)).trans hv2
    · have hpj2 : p = j₂ := congr_arg Prod.fst hpair2; subst hpj2
      exact (kmerAt_succ_eq_of_not_eventB hk2 hB hap haq hpq hj12.symm
        (hpu.trans hqu.symm) (hpv.trans hv1.symm)).trans hv1
  rcases eq_or_eq_of_kmerAt_eq_of_two_kmerAt_eq hk2 (by omega) hA hB hC hi12 hu1 hu2 hinit with
    h01 | h02
  · have hi0 : i₀ = i₁ := congr_arg Prod.fst h01
    have hc0 : c₀.val = a₁.val := congr_arg (fun p ↦ p.2.val) h01; subst hi0
    have hv_i1 : kmerAt k (X i₀) ⟨a₁.val + 1, by omega⟩ = v := by simpa [hc0] using htail
    exact ⟨hv_i1, hstep i₀ i₂ a₁ a₂ (by omega) (by omega) hi12 hu1 hu2 hv_i1⟩
  · have hi0 : i₀ = i₂ := congr_arg Prod.fst h02
    have hc0 : c₀.val = a₂.val := congr_arg (fun p ↦ p.2.val) h02; subst hi0
    have hv_i2 : kmerAt k (X i₀) ⟨a₂.val + 1, by omega⟩ = v := by simpa [hc0] using htail
    exact ⟨hstep i₀ i₁ a₂ a₁ (by omega) (by omega) hi12.symm hu2 hu1 hv_i2, hv_i2⟩

/-- Backward step recovery on `diffSharedNodes`: if $u \to v$ is an edge in
`diffDeBruijnGraph k X X'` between shared nodes and $\mathbf{x}_j(c+1) = v$, then
$\mathbf{x}_j(c) = u$. -/
theorem prev_kmerAt_eq_of_adj_diffSharedNodes {m n k : ℕ} (hk2 : 2 ≤ k) (hkn : k < n)
    {X X' : SeqEnsemble m n} (hA : X ∉ eventA m n k) (hB : X ∉ eventB m n k)
    (hC : X ∉ eventC m n k) {u v : Seq k}
    (hu : u ∈ diffSharedNodes k X X') (hv : v ∈ diffSharedNodes k X X')
    (hadj : (diffDeBruijnGraph k X X').Adj u v)
    {j : Fin m} {c : ℕ} (hc : c + 1 < n + 1 - k)
    (hjv : kmerAt k (X j) ⟨c + 1, hc⟩ = v) : kmerAt k (X j) ⟨c, by omega⟩ = u := by
  rcases exists_two_mem_diffIndexFinset_of_mem_diffSharedNodes (by omega) hA hC hu with
    ⟨i₁, i₂, a₁, a₂, _, _, hi12, hu1, hu2⟩
  obtain ⟨_, _, hv1, hv2⟩ :=
    step_rigidity_of_adj_diffSharedNodes hk2 hkn hA hB hC hv hadj hi12 hu1 hu2
  rcases eq_or_eq_of_kmerAt_eq_of_two_kmerAt_eq hk2 (by omega) hA hB hC hi12 hv1 hv2 hjv with
    hpair1 | hpair2
  · have hj : j = i₁ := congr_arg Prod.fst hpair1
    have hc_eq : (⟨c, by omega⟩ : Fin (n + 1 - k)) = a₁ := by
      ext; have hv_eq := congr_arg (fun p : Fin m × Fin (n + 1 - k) ↦ p.2.val) hpair1
      dsimp at hv_eq ⊢; omega
    rw [hj, hc_eq, hu1]
  · have hj : j = i₂ := congr_arg Prod.fst hpair2
    have hc_eq : (⟨c, by omega⟩ : Fin (n + 1 - k)) = a₂ := by
      ext; have hv_eq := congr_arg (fun p : Fin m × Fin (n + 1 - k) ↦ p.2.val) hpair2
      dsimp at hv_eq ⊢; omega
    rw [hj, hc_eq, hu2]

/-- Every node $u \in \mathrm{diffSharedNodes}\ k\ X\ X'$ has at most one successor in
`diffSharedNodes k X X'`. -/
theorem eq_of_adj_diffSharedNodes_right {m n k : ℕ} (hk2 : 2 ≤ k) (hkn : k < n)
    {X X' : SeqEnsemble m n} (hA : X ∉ eventA m n k) (hB : X ∉ eventB m n k)
    (hC : X ∉ eventC m n k) {u v₁ v₂ : Seq k}
    (hu : u ∈ diffSharedNodes k X X') (hv₁ : v₁ ∈ diffSharedNodes k X X')
    (hv₂ : v₂ ∈ diffSharedNodes k X X')
    (hadj₁ : (diffDeBruijnGraph k X X').Adj u v₁)
    (hadj₂ : (diffDeBruijnGraph k X X').Adj u v₂) : v₁ = v₂ := by
  rcases exists_two_mem_diffIndexFinset_of_mem_diffSharedNodes (by omega) hA hC hu with
    ⟨i₁, i₂, a₁, a₂, _, _, hi12, hu1, hu2⟩
  obtain ⟨_, _, h1, _⟩ := step_rigidity_of_adj_diffSharedNodes hk2 hkn hA hB hC hv₁ hadj₁
    hi12 hu1 hu2
  obtain ⟨_, _, h2, _⟩ := step_rigidity_of_adj_diffSharedNodes hk2 hkn hA hB hC hv₂ hadj₂
    hi12 hu1 hu2
  exact h1.symm.trans h2

/-- Every node $v \in \mathrm{diffSharedNodes}\ k\ X\ X'$ has at most one predecessor in
`diffSharedNodes k X X'`. -/
theorem eq_of_adj_diffSharedNodes_left {m n k : ℕ} (hk2 : 2 ≤ k) (hkn : k < n)
    {X X' : SeqEnsemble m n} (hA : X ∉ eventA m n k) (hB : X ∉ eventB m n k)
    (hC : X ∉ eventC m n k) {u₁ u₂ v : Seq k}
    (hu₁ : u₁ ∈ diffSharedNodes k X X') (hu₂ : u₂ ∈ diffSharedNodes k X X')
    (hv : v ∈ diffSharedNodes k X X')
    (hadj₁ : (diffDeBruijnGraph k X X').Adj u₁ v)
    (hadj₂ : (diffDeBruijnGraph k X X').Adj u₂ v) : u₁ = u₂ := by
  rcases exists_two_mem_diffIndexFinset_of_mem_diffSharedNodes (by omega) hA hC hu₂ with
    ⟨j₁, j₂, b₁, b₂, _, _, hj12, hu2_1, hu2_2⟩
  obtain ⟨hb₁, _, hv2_1, _⟩ :=
    step_rigidity_of_adj_diffSharedNodes hk2 hkn hA hB hC hv hadj₂ hj12 hu2_1 hu2_2
  exact (prev_kmerAt_eq_of_adj_diffSharedNodes hk2 hkn hA hB hC hu₁ hv hadj₁ hb₁ hv2_1).symm.trans
    hu2_1

private lemma eq_of_isChain_of_head_eq {α : Type*} {R : α → α → Prop} {S : Set α}
    (hdet : ∀ u ∈ S, ∀ v₁ ∈ S, ∀ v₂ ∈ S, R u v₁ → R u v₂ → v₁ = v₂) :
    ∀ {p₁ p₂ : List α} (hp₁ : p₁ ≠ []) (hp₂ : p₂ ≠ []),
      p₁.IsChain R → p₂.IsChain R → (∀ v ∈ p₁, v ∈ S) → (∀ v ∈ p₂, v ∈ S) →
      (∀ w ∈ S, ¬ R (p₁.getLast hp₁) w) → (∀ w ∈ S, ¬ R (p₂.getLast hp₂) w) →
      p₁.head hp₁ = p₂.head hp₂ → p₁ = p₂
  | [], _, hp₁, _, _, _, _, _, _, _, _ => (hp₁ rfl).elim
  | _, [], _, hp₂, _, _, _, _, _, _, _ => (hp₂ rfl).elim
  | [x], [y], _, _, _, _, _, _, _, _, hhead => by simp only [List.head_cons] at hhead; rw [hhead]
  | [x], y :: z :: tl, _, _, _, hc₂, _, hS₂, hlast₁, _, hhead => by
    simp only [List.head_cons, List.getLast_singleton] at hhead hlast₁
    subst hhead; rw [List.isChain_cons_cons] at hc₂; exact (hlast₁ z (hS₂ z (by simp)) hc₂.1).elim
  | x :: w :: tl, [y], _, _, hc₁, _, hS₁, _, _, hlast₂, hhead => by
    simp only [List.head_cons, List.getLast_singleton] at hhead hlast₂
    subst hhead; rw [List.isChain_cons_cons] at hc₁; exact (hlast₂ w (hS₁ w (by simp)) hc₁.1).elim
  | x₁ :: w₁ :: tl₁, x₂ :: w₂ :: tl₂, _, _, hc₁, hc₂, hS₁, hS₂, hlast₁, hlast₂, hhead => by
    simp only [List.head_cons] at hhead; subst hhead
    rw [List.isChain_cons_cons] at hc₁ hc₂
    have hw : w₁ = w₂ := hdet x₁ (hS₁ x₁ (by simp)) w₁ (hS₁ w₁ (by simp)) w₂ (hS₂ w₂ (by simp))
      hc₁.1 hc₂.1
    subst hw; congr 1
    exact eq_of_isChain_of_head_eq hdet (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
      hc₁.2 hc₂.2 (fun v hv ↦ hS₁ v (List.mem_cons_of_mem _ hv))
      (fun v hv ↦ hS₂ v (List.mem_cons_of_mem _ hv))
      (by simpa [List.getLast_cons (List.cons_ne_nil w₁ tl₁)] using hlast₁)
      (by simpa [List.getLast_cons (List.cons_ne_nil w₁ tl₂)] using hlast₂) rfl

/-- Two maximal shared subpaths with the same head vertex are equal. -/
theorem eq_of_isMaximalSharedSubpath_of_head_eq {m n k : ℕ} (hk2 : 2 ≤ k) (hkn : k < n)
    {X X' : SeqEnsemble m n} (hA : X ∉ eventA m n k) (hB : X ∉ eventB m n k)
    (hC : X ∉ eventC m n k) {p₁ p₂ : List (Seq k)}
    (hp₁ : IsMaximalSharedSubpath k X X' p₁) (hp₂ : IsMaximalSharedSubpath k X X' p₂)
    (hhead : p₁.head hp₁.ne_nil = p₂.head hp₂.ne_nil) : p₁ = p₂ :=
  eq_of_isChain_of_head_eq (S := (diffSharedNodes k X X' : Set (Seq k)))
    (fun _ hu _ hv₁ _ hv₂ h₁ h₂ ↦
      eq_of_adj_diffSharedNodes_right hk2 hkn hA hB hC hu hv₁ hv₂ h₁ h₂)
    hp₁.ne_nil hp₂.ne_nil hp₁.isSharedSubpath.isChain hp₂.isSharedSubpath.isChain
    (fun _ hv ↦ hp₁.isSharedSubpath.mem_diffSharedNodes hv)
    (fun _ hv ↦ hp₂.isSharedSubpath.mem_diffSharedNodes hv)
    (fun _ hw ↦ hp₁.no_succ hw) (fun _ hw ↦ hp₂.no_succ hw) hhead

end Papers.arxiv_2305_05820
