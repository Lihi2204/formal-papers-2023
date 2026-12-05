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

public import PaperLib.Combinatorics.Words.DeBruijn
public import PaperLib.Combinatorics.Words.SubwordComplexity
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Bernoulli

import Mathlib.MeasureTheory.Measure.Count
import TauCeti.Data.Fintype.Fiber

/-!
# Problem Setting, De Bruijn Graph Representation, and Feasibility Region

This module formalizes the foundational definitions of Section II and the repeat events of
Section IV from Kel Levick and Ilan Shomorony, *Fundamental Limits of Multiple Sequence
Reconstruction from Substrings* (`arXiv:2305.05820v1`):

1. **Source sequences, $k$-mers, and $(k+1)$-mer spectrum $\mathcal{Y}(\mathcal{X})$**:
   binary sequences `Seq n := Fin n → Bool`, $m$-sequence ensembles
   `SeqEnsemble m n := Fin m → Seq n`, $k$-mer window extraction `kmerAt` (built on
   `Tuple.subwordAt` from `PaperLib.Combinatorics.Words.SubwordComplexity`), $(k+1)$-mer
   extraction `kp1merAt`, single-sequence $(k+1)$-mer set `seqSpectrum`, and multi-sequence
   $(k+1)$-mer spectrum `spectrum` ($\mathcal{Y}(\mathcal{X})$).
2. **Reconstruction up to relabeling and the error event $\mathcal{E}$**:
   permutation equivalence `SameUpToRelabeling` (characterized via `ensembleMultiset`),
   unique reconstructibility `Reconstructs`, and the error event `errorEvent` ($\mathcal{E}$).
3. **De Bruijn graph $G(\mathcal{Y})$ and traversal multiplicities**:
   node set `deBruijnNodes`, edge-induced directed graph `spectrumDeBruijnGraph` ($G(\mathcal{Y})$)
   bridged to `DeBruijnVertex Bool k` and `DeBruijnAdj` from
   `PaperLib.Combinatorics.Words.DeBruijn`, and node/edge traversal multiplicities
   `seqNodeMult`, `nodeMultiplicity`, `multisetNodeMult`, `seqEdgeMult`, `edgeMultiplicity`, and
   `multisetEdgeMult` ($\mu_{\mathcal{X}}(\mathbf{v})$ and $\mu_{\mathcal{X}}(e)$).
4. **Uniform i.i.d. $\mathrm{Ber}(1/2)$ probability space and feasibility region $\mathcal{F}$**:
   the canonical probability measure `sourceMeasure m n : Measure (SeqEnsemble m n)` (proved
   identical to the product Bernoulli measure `Measure.pi` of `bernoulliMeasure` in
   `sourceMeasure_eq_pi_bernoulliMeasure`) and real-valued probability `sourceProb m n`,
   asymptotic scaling sequences `mSeq α n = ⌊n^α⌋₊` and `kSeq β n = ⌊β log₂ n⌋₊`, Definition 1
   (`IsFeasiblePair`, `feasibilityRegion`), and the repeat events `NoRepeatedKmers`,
   `hasRepeatEvent`, `eventA`, `eventB`, `eventC`, and `eventD`
   ($\mathcal{A}, \mathcal{B}, \mathcal{C}, \mathcal{D}$).

## Main declarations

- `Papers.arxiv_2305_05820.Seq`, `Papers.arxiv_2305_05820.SeqEnsemble`
- `Papers.arxiv_2305_05820.kmerAt`, `Papers.arxiv_2305_05820.kp1merAt`
- `Papers.arxiv_2305_05820.seqSpectrum`, `Papers.arxiv_2305_05820.spectrum`
- `Papers.arxiv_2305_05820.ensembleMultiset`,
  `Papers.arxiv_2305_05820.SameUpToRelabeling`, `Papers.arxiv_2305_05820.Reconstructs`,
  `Papers.arxiv_2305_05820.errorEvent`
- `Papers.arxiv_2305_05820.deBruijnNodes`, `Papers.arxiv_2305_05820.spectrumDeBruijnGraph`,
  `Papers.arxiv_2305_05820.mem_deBruijnNodes_spectrum_iff`,
  `Papers.arxiv_2305_05820.nodeMultiplicity`, `Papers.arxiv_2305_05820.multisetNodeMult`,
  `Papers.arxiv_2305_05820.edgeMultiplicity`, `Papers.arxiv_2305_05820.multisetEdgeMult`
- `Papers.arxiv_2305_05820.sourceMeasure`,
  `Papers.arxiv_2305_05820.sourceMeasure_eq_pi_bernoulliMeasure`,
  `Papers.arxiv_2305_05820.sourceProb`
- `Papers.arxiv_2305_05820.mSeq`, `Papers.arxiv_2305_05820.kSeq`,
  `Papers.arxiv_2305_05820.IsFeasiblePair`, `Papers.arxiv_2305_05820.feasibilityRegion`
- `Papers.arxiv_2305_05820.NoRepeatedKmers`, `Papers.arxiv_2305_05820.hasRepeatEvent`,
  `Papers.arxiv_2305_05820.eventA`, `Papers.arxiv_2305_05820.eventB`,
  `Papers.arxiv_2305_05820.eventC`, `Papers.arxiv_2305_05820.eventD`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2305.05820v1`):
- Section II (lines 330–360, Definition 1): `Seq`, `SeqEnsemble`, `kmerAt`, `kp1merAt`,
  `seqSpectrum`, `spectrum`, `SameUpToRelabeling`, `Reconstructs`, `errorEvent`,
  `deBruijnNodes`, `spectrumDeBruijnGraph`, `sourceMeasure`,
  `sourceMeasure_eq_pi_bernoulliMeasure`, `sourceProb`, `mSeq`, `kSeq`,
  `IsFeasiblePair`, `feasibilityRegion`.
- Section III (lines 388–400): `NoRepeatedKmers`, `hasRepeatEvent`.
- Section IV (lines 436–452, 564, 583–595): `eventA`, `eventB`, `eventC`, `eventD`,
  `nodeMultiplicity`, `multisetNodeMult`, `edgeMultiplicity`, `multisetEdgeMult`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for statement discrepancies analyzed
in `OverlapRepeat.lean`, `Achievability.lean`, `Converse.lean`, and `DoubleMatch.lean`.
-/

public section

namespace Papers.arxiv_2305_05820

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval

/-! ### 1. Source sequences, $k$-mers, and $(k+1)$-mer spectrum $\mathcal{Y}(\mathcal{X})$ -/

/-- A binary source sequence $\mathbf{x} \in \{0, 1\}^n$ of length $n$, modeled on the canonical
tuple carrier `Fin n → Bool`. -/
abbrev Seq (n : ℕ) : Type := Fin n → Bool

/-- An ensemble $\mathcal{X} = (\mathbf{x}_1, \dots, \mathbf{x}_m)$ of $m$ binary source sequences
of length $n$. -/
abbrev SeqEnsemble (m n : ℕ) : Type := Fin m → Seq n

/-- The $a$-th $k$-mer $\mathbf{x}(a) = \mathbf{x}[a : a + k - 1]$ of a length-$n$ sequence
$\mathbf{x}$, for $a \in \mathrm{Fin}(n + 1 - k)$, defined via `Tuple.subwordAt`. -/
@[expose]
def kmerAt {n : ℕ} (k : ℕ) (x : Seq n) (a : Fin (n + 1 - k)) : Seq k :=
  Tuple.subwordAt x k a

theorem kmerAt_def {n : ℕ} (k : ℕ) (x : Seq n) (a : Fin (n + 1 - k)) :
    kmerAt k x a = Tuple.subwordAt x k a :=
  rfl

@[simp, grind =]
theorem kmerAt_apply {n : ℕ} (k : ℕ) (x : Seq n) (a : Fin (n + 1 - k)) (r : Fin k) :
    kmerAt k x a r = x ⟨a.val + r.val, by omega⟩ :=
  rfl

/-- The $j$-th $(k+1)$-mer $\mathbf{x}[j : j + k]$ of a length-$n$ sequence $\mathbf{x}$, for
$j \in \mathrm{Fin}(n - k)$. -/
@[expose]
def kp1merAt {n : ℕ} (k : ℕ) (x : Seq n) (j : Fin (n - k)) : Seq (k + 1) :=
  fun r ↦ x ⟨j.val + r.val, by omega⟩

theorem kp1merAt_def {n : ℕ} (k : ℕ) (x : Seq n) (j : Fin (n - k)) :
    kp1merAt k x j = fun r ↦ x ⟨j.val + r.val, by omega⟩ :=
  rfl

@[simp, grind =]
theorem kp1merAt_apply {n : ℕ} (k : ℕ) (x : Seq n) (j : Fin (n - k)) (r : Fin (k + 1)) :
    kp1merAt k x j r = x ⟨j.val + r.val, by omega⟩ :=
  rfl

/-- The length-$k$ prefix (`Fin.init`) of the $j$-th $(k+1)$-mer of $\mathbf{x}$ is the $j$-th
$k$-mer $\mathbf{x}(j)$. -/
@[simp]
theorem init_kp1merAt {n : ℕ} (k : ℕ) (x : Seq n) (j : Fin (n - k)) :
    Fin.init (kp1merAt k x j) = kmerAt k x ⟨j.val, by omega⟩ := by
  ext r
  rfl

/-- The length-$k$ suffix (`Fin.tail`) of the $j$-th $(k+1)$-mer of $\mathbf{x}$ is the $(j+1)$-th
$k$-mer $\mathbf{x}(j + 1)$. -/
@[simp]
theorem tail_kp1merAt {n : ℕ} (k : ℕ) (x : Seq n) (j : Fin (n - k)) :
    Fin.tail (kp1merAt k x j) = kmerAt k x ⟨j.val + 1, by omega⟩ := by
  ext r
  simp [Fin.tail, kp1merAt, kmerAt, Nat.add_right_comm, Nat.add_assoc]

/-- The set of all $(k+1)$-mers occurring in a single length-$n$ sequence $\mathbf{x}$. -/
def seqSpectrum {n : ℕ} (k : ℕ) (x : Seq n) : Finset (Seq (k + 1)) :=
  Finset.univ.image (kp1merAt k x)

theorem seqSpectrum_def {n : ℕ} (k : ℕ) (x : Seq n) :
    seqSpectrum k x = Finset.univ.image (kp1merAt k x) := by
  rfl

@[simp, grind =]
theorem mem_seqSpectrum {n : ℕ} {k : ℕ} {x : Seq n} {e : Seq (k + 1)} :
    e ∈ seqSpectrum k x ↔ ∃ j : Fin (n - k), kp1merAt k x j = e := by
  simp [seqSpectrum]

/-- The $(k+1)$-mer spectrum $\mathcal{Y}(\mathcal{X}) = \{\mathbf{x}_i[j : j+k] :
1 \le i \le m,\, 1 \le j \le n - k\}$ of an $m$-sequence ensemble $\mathcal{X}$. -/
def spectrum {m n : ℕ} (k : ℕ) (X : SeqEnsemble m n) : Finset (Seq (k + 1)) :=
  Finset.univ.biUnion fun i : Fin m ↦ seqSpectrum k (X i)

theorem spectrum_def {m n : ℕ} (k : ℕ) (X : SeqEnsemble m n) :
    spectrum k X = Finset.univ.biUnion fun i : Fin m ↦ seqSpectrum k (X i) := by
  rfl

@[simp, grind =]
theorem mem_spectrum {m n : ℕ} {k : ℕ} {X : SeqEnsemble m n} {e : Seq (k + 1)} :
    e ∈ spectrum k X ↔ ∃ (i : Fin m) (j : Fin (n - k)), kp1merAt k (X i) j = e := by
  simp [spectrum]

/-! ### 2. Reconstruction up to relabeling and the error event $\mathcal{E}$ -/

/-- Underlying multiset of sequences in an $m$-sequence ensemble $\mathcal{X}$. -/
def ensembleMultiset {m n : ℕ} (X : SeqEnsemble m n) : Multiset (Seq n) :=
  Finset.univ.val.map X

theorem ensembleMultiset_def {m n : ℕ} (X : SeqEnsemble m n) :
    ensembleMultiset X = Finset.univ.val.map X := by
  rfl

@[simp]
theorem card_ensembleMultiset {m n : ℕ} (X : SeqEnsemble m n) :
    (ensembleMultiset X).card = m := by
  simp [ensembleMultiset]

/-- Two $m$-sequence ensembles $\mathcal{X}$ and $\mathcal{X}'$ coincide up to relabeling if
there is a permutation $\sigma \in S_m$ such that $\mathbf{x}'_i = \mathbf{x}_{\sigma(i)}$
for all $i \in \mathrm{Fin}\ m$. -/
def SameUpToRelabeling {m n : ℕ} (X X' : SeqEnsemble m n) : Prop :=
  ∃ perm : Equiv.Perm (Fin m), X' = X ∘ perm

@[simp, grind =]
theorem sameUpToRelabeling_iff {m n : ℕ} {X X' : SeqEnsemble m n} :
    SameUpToRelabeling X X' ↔ ∃ perm : Equiv.Perm (Fin m), X' = X ∘ perm :=
  Iff.rfl

@[refl]
theorem SameUpToRelabeling.refl {m n : ℕ} (X : SeqEnsemble m n) :
    SameUpToRelabeling X X :=
  ⟨Equiv.refl _, rfl⟩

@[symm]
theorem SameUpToRelabeling.symm {m n : ℕ} {X X' : SeqEnsemble m n}
    (h : SameUpToRelabeling X X') : SameUpToRelabeling X' X := by
  rcases h with ⟨perm, rfl⟩
  refine ⟨perm.symm, ?_⟩
  ext i a
  simp

@[trans]
theorem SameUpToRelabeling.trans {m n : ℕ} {X₁ X₂ X₃ : SeqEnsemble m n}
    (h₁₂ : SameUpToRelabeling X₁ X₂) (h₂₃ : SameUpToRelabeling X₂ X₃) :
    SameUpToRelabeling X₁ X₃ := by
  rcases h₁₂ with ⟨perm₁, rfl⟩
  rcases h₂₃ with ⟨perm₂, rfl⟩
  exact ⟨perm₂.trans perm₁, rfl⟩

/-- Two $m$-sequence ensembles are equal up to relabeling if and only if their underlying multisets
`ensembleMultiset X` and `ensembleMultiset X'` are equal. -/
theorem sameUpToRelabeling_iff_ensembleMultiset_eq {m n : ℕ} {X X' : SeqEnsemble m n} :
    SameUpToRelabeling X X' ↔ ensembleMultiset X = ensembleMultiset X' := by
  constructor
  · rintro ⟨perm, rfl⟩
    simp only [ensembleMultiset]
    have hmap : Finset.univ.val.map perm = Finset.univ.val :=
      congr_arg Finset.val (Finset.map_univ_equiv perm)
    rw [← Multiset.map_map, hmap]
  · intro h
    simp only [ensembleMultiset] at h
    obtain ⟨perm, hperm⟩ := Function.exists_perm_of_map_univ_eq h.symm
    exact ⟨perm, hperm.symm⟩

/-- Relabeling an ensemble leaves its $(k+1)$-mer spectrum $\mathcal{Y}(\mathcal{X})$ invariant. -/
theorem spectrum_eq_of_sameUpToRelabeling {m n : ℕ} (k : ℕ) {X X' : SeqEnsemble m n}
    (h : SameUpToRelabeling X X') : spectrum k X' = spectrum k X := by
  rcases h with ⟨perm, rfl⟩
  ext e
  simp only [mem_spectrum, Function.comp_apply]
  exact ⟨fun ⟨i, j, hj⟩ ↦ ⟨perm i, j, hj⟩, fun ⟨i, j, hj⟩ ↦ ⟨perm.symm i, j, by simpa using hj⟩⟩

/-- The $(k+1)$-mer spectrum $\mathcal{Y}(\mathcal{X})$ reconstructs $\mathcal{X}$ if $\mathcal{X}$
is the unique ensemble of $m$ length-$n$ sequences (up to relabeling) generating
$\mathcal{Y}(\mathcal{X})$. -/
def Reconstructs {m n : ℕ} (k : ℕ) (X : SeqEnsemble m n) : Prop :=
  ∀ X' : SeqEnsemble m n, spectrum k X' = spectrum k X → SameUpToRelabeling X X'

@[simp, grind =]
theorem reconstructs_iff {m n : ℕ} {k : ℕ} {X : SeqEnsemble m n} :
    Reconstructs k X ↔
      ∀ X' : SeqEnsemble m n, spectrum k X' = spectrum k X → SameUpToRelabeling X X' :=
  Iff.rfl

/-- Decidability of `SameUpToRelabeling` on finite sequence ensembles. -/
instance instDecidableRelSameUpToRelabeling {m n : ℕ} :
    DecidableRel (@SameUpToRelabeling m n) :=
  fun X X' ↦ decidable_of_iff _ (sameUpToRelabeling_iff (X := X) (X' := X')).symm

/-- Decidability of `Reconstructs` on finite sequence ensembles. -/
instance instDecidablePredReconstructs {m n : ℕ} (k : ℕ) :
    DecidablePred (@Reconstructs m n k) :=
  fun X ↦ decidable_of_iff _ (reconstructs_iff (k := k) (X := X)).symm

/-- The reconstruction error event $\mathcal{E} = \{\mathcal{Y}(\mathcal{X}) \text{ does not
reconstruct } \mathcal{X}\}$. -/
def errorEvent (m n k : ℕ) : Set (SeqEnsemble m n) :=
  {X | ¬ Reconstructs k X}

theorem errorEvent_def (m n k : ℕ) :
    errorEvent m n k = {X | ¬ Reconstructs k X} := by rfl

@[simp, grind =]
theorem mem_errorEvent {m n k : ℕ} {X : SeqEnsemble m n} :
    X ∈ errorEvent m n k ↔ ¬ Reconstructs k X :=
  Iff.rfl

/-! ### 3. De Bruijn graph $G(\mathcal{Y})$ and node/edge traversal multiplicities -/

/-- The vertex finset of the de Bruijn graph $G(\mathcal{Y})$, consisting of all length-$k$
prefixes and suffixes of the $(k+1)$-mers in $\mathcal{Y}$. -/
def deBruijnNodes {k : ℕ} (Y : Finset (Seq (k + 1))) : Finset (Seq k) :=
  Y.image Fin.init ∪ Y.image Fin.tail

theorem deBruijnNodes_def {k : ℕ} (Y : Finset (Seq (k + 1))) :
    deBruijnNodes Y = Y.image Fin.init ∪ Y.image Fin.tail := by rfl

@[simp, grind =]
theorem mem_deBruijnNodes {k : ℕ} {Y : Finset (Seq (k + 1))} {v : Seq k} :
    v ∈ deBruijnNodes Y ↔
      (∃ e ∈ Y, Fin.init e = v) ∨ (∃ e ∈ Y, Fin.tail e = v) := by
  simp [deBruijnNodes]

/-- The de Bruijn digraph $G(\mathcal{Y})$ associated with a $(k+1)$-mer spectrum $\mathcal{Y}$,
connecting two $k$-mers $u, v \in \{0, 1\}^k$ by a directed edge whenever $u$ and $v$ are the
length-$k$ prefix and suffix of some $(k+1)$-mer $e \in \mathcal{Y}$. -/
def spectrumDeBruijnGraph {k : ℕ} (Y : Finset (Seq (k + 1))) : Digraph (Seq k) where
  Adj u v := ∃ e ∈ Y, Fin.init e = u ∧ Fin.tail e = v

@[simp, grind =]
theorem spectrumDeBruijnGraph_adj {k : ℕ} (Y : Finset (Seq (k + 1))) (u v : Seq k) :
    (spectrumDeBruijnGraph Y).Adj u v ↔ ∃ e ∈ Y, Fin.init e = u ∧ Fin.tail e = v :=
  Iff.rfl

/-- Every directed edge in $G(\mathcal{Y})$ ($k \ge 1$) is a shift-adjacent edge in the ambient
$k$-dimensional de Bruijn digraph `deBruijnDigraph Bool k` under `DeBruijnVertex.equivTuple`. -/
theorem deBruijnAdj_of_spectrumDeBruijnGraph_adj {k : ℕ} (hk : 1 ≤ k)
    {Y : Finset (Seq (k + 1))} {u v : Seq k} (h : (spectrumDeBruijnGraph Y).Adj u v) :
    DeBruijnAdj ((DeBruijnVertex.equivTuple Bool k).symm u)
      ((DeBruijnVertex.equivTuple Bool k).symm v) := by
  rcases h with ⟨e, _, rfl, rfl⟩
  refine ⟨List.ofFn (fun i : Fin (k - 1) ↦ e ⟨i.val + 1, by omega⟩), e 0, e (Fin.last k), ?_, ?_⟩
  · apply List.ext_getElem
    · rw [DeBruijnVertex.length_val, List.length_cons, List.length_ofFn]; omega
    · intro i hi₁ hi₂
      simp only [DeBruijnVertex.equivTuple_symm_apply, DeBruijnVertex.val_mk,
        List.getElem_ofFn, Fin.init]
      rcases i with _ | i
      · rfl
      · simp [List.getElem_cons_succ]
  · apply List.ext_getElem
    · rw [DeBruijnVertex.length_val, List.length_append, List.length_ofFn, List.length_singleton]
      omega
    · intro i hi₁ hi₂
      simp only [DeBruijnVertex.equivTuple_symm_apply, DeBruijnVertex.val_mk,
        List.getElem_ofFn, Fin.tail, Fin.succ]
      by_cases hik : i < k - 1
      · rw [List.getElem_append_left (by simp only [List.length_ofFn]; exact hik)]; simp
      · have hik_eq : i = k - 1 := by rw [DeBruijnVertex.length_val] at hi₁; omega
        rw [List.getElem_append_right (by simp only [List.length_ofFn]; omega)]
        simp [hik_eq, Fin.last]; congr 2; omega

/-- Two $(k+1)$-mers with the same length-$k$ prefix and the same length-$k$ suffix are equal
whenever $k \ge 1$. -/
theorem eq_of_init_eq_of_tail_eq {k : ℕ} (hk : 1 ≤ k) {e₁ e₂ : Seq (k + 1)}
    (hinit : Fin.init e₁ = Fin.init e₂) (htail : Fin.tail e₁ = Fin.tail e₂) :
    e₁ = e₂ := by
  ext r
  by_cases hr : r.val < k
  · exact congr_fun hinit ⟨r.val, hr⟩
  · have hr_eq : r = Fin.last k := by ext; simp [Fin.last]; omega
    rw [hr_eq]
    have hlast := congr_fun htail ⟨k - 1, by omega⟩
    simpa [Fin.tail, Fin.succ, Fin.last, Nat.sub_add_cancel hk] using hlast

/-- Number of times a $k$-mer node $\mathbf{v}$ is traversed by a single sequence $\mathbf{x}$. -/
def seqNodeMult {n : ℕ} (k : ℕ) (x : Seq n) (v : Seq k) : ℕ :=
  (Finset.univ.filter fun a : Fin (n + 1 - k) ↦ kmerAt k x a = v).card

theorem seqNodeMult_def {n : ℕ} (k : ℕ) (x : Seq n) (v : Seq k) :
    seqNodeMult k x v = (Finset.univ.filter fun a : Fin (n + 1 - k) ↦ kmerAt k x a = v).card := by
  rfl

/-- Traversal multiplicity $\mu_{\mathcal{X}}(\mathbf{v})$ of a $k$-mer node $\mathbf{v}$ across
an $m$-sequence ensemble $\mathcal{X}$. -/
def nodeMultiplicity {m n : ℕ} (k : ℕ) (X : SeqEnsemble m n) (v : Seq k) : ℕ :=
  ∑ i : Fin m, seqNodeMult k (X i) v

theorem nodeMultiplicity_def {m n : ℕ} (k : ℕ) (X : SeqEnsemble m n) (v : Seq k) :
    nodeMultiplicity k X v = ∑ i : Fin m, seqNodeMult k (X i) v := by rfl

/-- For $k < n$, a $k$-mer node $\mathbf{v}$ lies in the de Bruijn vertex set
`deBruijnNodes (spectrum k X)` if and only if it has positive traversal multiplicity
`0 < nodeMultiplicity k X v` in $\mathcal{X}$. -/
theorem mem_deBruijnNodes_spectrum_iff {m n k : ℕ} (hkn : k < n) (X : SeqEnsemble m n)
    (v : Seq k) :
    v ∈ deBruijnNodes (spectrum k X) ↔ 0 < nodeMultiplicity k X v := by
  classical
  constructor
  · intro hv
    rw [mem_deBruijnNodes] at hv
    rcases hv with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
    · rw [mem_spectrum] at he; rcases he with ⟨i, j, rfl⟩
      rw [init_kp1merAt, nodeMultiplicity_def]
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum
        (f := fun l ↦ seqNodeMult k (X l) (kmerAt k (X i) ⟨j.val, by omega⟩))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
      rw [seqNodeMult_def, Finset.card_pos]; exact ⟨⟨j.val, by omega⟩, by simp⟩
    · rw [mem_spectrum] at he; rcases he with ⟨i, j, rfl⟩
      rw [tail_kp1merAt, nodeMultiplicity_def]
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum
        (f := fun l ↦ seqNodeMult k (X l) (kmerAt k (X i) ⟨j.val + 1, by omega⟩))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
      rw [seqNodeMult_def, Finset.card_pos]; exact ⟨⟨j.val + 1, by omega⟩, by simp⟩
  · intro hpos
    rw [nodeMultiplicity_def] at hpos; obtain ⟨i, _, hi⟩ := Finset.sum_pos_iff.mp hpos
    rw [seqNodeMult_def, Finset.card_pos] at hi; rcases hi with ⟨a, ha⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha; rw [mem_deBruijnNodes]
    by_cases ha_lt : a.val < n - k
    · left; refine ⟨kp1merAt k (X i) ⟨a.val, ha_lt⟩, ?_, ?_⟩
      · rw [mem_spectrum]; exact ⟨i, ⟨a.val, ha_lt⟩, rfl⟩
      · simpa using ha
    · have ha_pos : 0 < a.val := by omega
      right; refine ⟨kp1merAt k (X i) ⟨a.val - 1, by omega⟩, ?_, ?_⟩
      · rw [mem_spectrum]; exact ⟨i, ⟨a.val - 1, by omega⟩, rfl⟩
      · rw [tail_kp1merAt, ← ha]; congr 1; exact Fin.ext (by dsimp; omega)

/-- Traversal multiplicity $\mu_M(\mathbf{v})$ of a $k$-mer node $\mathbf{v}$ across an arbitrary
multiset $M$ of length-$n$ sequences (used for $\mathcal{X}$, $\tilde{\mathcal{X}}$,
$\mathcal{X} \cap \tilde{\mathcal{X}}$, and $\mathcal{X} - \tilde{\mathcal{X}}$). -/
def multisetNodeMult {n : ℕ} (k : ℕ) (M : Multiset (Seq n)) (v : Seq k) : ℕ :=
  (M.map fun x ↦ seqNodeMult k x v).sum

theorem multisetNodeMult_def {n : ℕ} (k : ℕ) (M : Multiset (Seq n)) (v : Seq k) :
    multisetNodeMult k M v = (M.map fun x ↦ seqNodeMult k x v).sum := by rfl

@[simp]
theorem multisetNodeMult_add {n : ℕ} (k : ℕ) (M₁ M₂ : Multiset (Seq n)) (v : Seq k) :
    multisetNodeMult k (M₁ + M₂) v = multisetNodeMult k M₁ v + multisetNodeMult k M₂ v := by
  simp [multisetNodeMult]

@[simp]
theorem multisetNodeMult_ensembleMultiset {m n : ℕ} (k : ℕ) (X : SeqEnsemble m n) (v : Seq k) :
    multisetNodeMult k (ensembleMultiset X) v = nodeMultiplicity k X v := by
  simp only [multisetNodeMult, nodeMultiplicity, ensembleMultiset, Finset.sum, Multiset.map_map]
  rfl

/-- Number of times a $(k+1)$-mer edge $e$ is traversed by a single sequence $\mathbf{x}$. -/
def seqEdgeMult {n : ℕ} (k : ℕ) (x : Seq n) (e : Seq (k + 1)) : ℕ :=
  (Finset.univ.filter fun j : Fin (n - k) ↦ kp1merAt k x j = e).card

theorem seqEdgeMult_def {n : ℕ} (k : ℕ) (x : Seq n) (e : Seq (k + 1)) :
    seqEdgeMult k x e = (Finset.univ.filter fun j : Fin (n - k) ↦ kp1merAt k x j = e).card := by
  rfl

/-- Traversal multiplicity $\mu_{\mathcal{X}}(e)$ of a $(k+1)$-mer edge $e$ across an $m$-sequence
ensemble $\mathcal{X}$. -/
def edgeMultiplicity {m n : ℕ} (k : ℕ) (X : SeqEnsemble m n) (e : Seq (k + 1)) : ℕ :=
  ∑ i : Fin m, seqEdgeMult k (X i) e

theorem edgeMultiplicity_def {m n : ℕ} (k : ℕ) (X : SeqEnsemble m n) (e : Seq (k + 1)) :
    edgeMultiplicity k X e = ∑ i : Fin m, seqEdgeMult k (X i) e := by rfl

/-- Traversal multiplicity $\mu_M(e)$ of a $(k+1)$-mer edge $e$ across a multiset $M$ of length-$n$
sequences. -/
def multisetEdgeMult {n : ℕ} (k : ℕ) (M : Multiset (Seq n)) (e : Seq (k + 1)) : ℕ :=
  (M.map fun x ↦ seqEdgeMult k x e).sum

theorem multisetEdgeMult_def {n : ℕ} (k : ℕ) (M : Multiset (Seq n)) (e : Seq (k + 1)) :
    multisetEdgeMult k M e = (M.map fun x ↦ seqEdgeMult k x e).sum := by rfl

@[simp]
theorem multisetEdgeMult_add {n : ℕ} (k : ℕ) (M₁ M₂ : Multiset (Seq n)) (e : Seq (k + 1)) :
    multisetEdgeMult k (M₁ + M₂) e = multisetEdgeMult k M₁ e + multisetEdgeMult k M₂ e := by
  simp [multisetEdgeMult]

@[simp]
theorem multisetEdgeMult_ensembleMultiset {m n : ℕ} (k : ℕ) (X : SeqEnsemble m n)
    (e : Seq (k + 1)) :
    multisetEdgeMult k (ensembleMultiset X) e = edgeMultiplicity k X e := by
  simp only [multisetEdgeMult, edgeMultiplicity, ensembleMultiset, Finset.sum, Multiset.map_map]
  rfl

@[simp]
theorem one_le_edgeMultiplicity_iff_mem_spectrum {m n : ℕ} {k : ℕ} {X : SeqEnsemble m n}
    {e : Seq (k + 1)} :
    1 ≤ edgeMultiplicity k X e ↔ e ∈ spectrum k X := by
  simp only [Nat.one_le_iff_ne_zero, ne_eq, edgeMultiplicity, Finset.sum_eq_zero_iff,
    Finset.mem_univ, forall_true_left, not_forall, seqEdgeMult, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff, mem_spectrum]
  push Not; rfl

/-! ### 4. Uniform i.i.d. $\mathrm{Ber}(1/2)$ probability measure and feasibility region -/

/-- Exact cardinality $2^{m n}$ of the ensemble space `SeqEnsemble m n`. -/
theorem card_seqEnsemble (m n : ℕ) :
    Fintype.card (SeqEnsemble m n) = 2 ^ (m * n) := by
  simp [SeqEnsemble, Seq, ← pow_mul, Nat.mul_comm]

/-- The uniform i.i.d. $\mathrm{Ber}(1/2)$ probability measure on `SeqEnsemble m n`, defined as
normalized counting measure $((2 : \mathbb{R}_{\ge 0\infty})^{m n})^{-1} \cdot \mathrm{count}$. -/
noncomputable def sourceMeasure (m n : ℕ) : Measure (SeqEnsemble m n) :=
  (((2 : ℝ≥0∞) ^ (m * n))⁻¹) • Measure.count

theorem sourceMeasure_def (m n : ℕ) :
    sourceMeasure m n = (((2 : ℝ≥0∞) ^ (m * n))⁻¹) • Measure.count := by rfl

/-- `sourceMeasure m n` is a probability measure on `SeqEnsemble m n` for all $m, n \in \mathbb{N}$.
-/
instance instIsProbabilityMeasureSourceMeasure (m n : ℕ) :
    IsProbabilityMeasure (sourceMeasure m n) where
  measure_univ := by
    rw [sourceMeasure_def, smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card,
      card_seqEnsemble, ENat.toENNReal_coe, smul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact ENNReal.inv_mul_cancel (by positivity) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)

/-- `sourceMeasure m n` equals the `Fin m × Fin n` product of fair `Bernoulli(1/2)` measures
(`ProbabilityTheory.bernoulliMeasure true false (1 / 2)` via `MeasureTheory.Measure.pi`). -/
theorem sourceMeasure_eq_pi_bernoulliMeasure (m n : ℕ) :
    sourceMeasure m n =
      Measure.pi (fun _ : Fin m ↦
        Measure.pi (fun _ : Fin n ↦
          bernoulliMeasure true false ⟨(1 / 2 : ℝ), by norm_num⟩)) := by
  refine Measure.ext_of_singleton fun X ↦ ?_
  let p : unitInterval := ⟨(1 / 2 : ℝ), by norm_num⟩
  let μb : Measure Bool := bernoulliMeasure true false p
  have hL : sourceMeasure m n {X} = ((2 : ℝ≥0∞) ^ (m * n))⁻¹ := by
    rw [sourceMeasure_def, smul_apply, Measure.count_singleton' MeasurableSet.of_discrete,
      smul_eq_mul, mul_one]
  have hp_coe : (unitInterval.toNNReal p : ℝ≥0∞) = (2 : ℝ≥0∞)⁻¹ := by
    have hp : unitInterval.toNNReal p = (2 : ℝ≥0)⁻¹ := by ext; norm_num [p]
    rw [hp, ENNReal.coe_inv (by norm_num), ENNReal.coe_ofNat]
  have hps_coe : (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) = (2 : ℝ≥0∞)⁻¹ := by
    have hp : unitInterval.toNNReal (unitInterval.symm p) = (2 : ℝ≥0)⁻¹ := by
      ext; simp [p]; norm_num
    rw [hp, ENNReal.coe_inv (by norm_num), ENNReal.coe_ofNat]
  have hhalf : ∀ b : Bool, μb {b} = (2 : ℝ≥0∞)⁻¹ := fun b ↦ by
    cases b
    · rw [show μb {false} = bernoulliMeasure true false p {false} from rfl,
        bernoulliMeasure_apply_of_notMem_of_mem p MeasurableSet.of_discrete (by simp) rfl]
      exact hps_coe
    · rw [show μb {true} = bernoulliMeasure true false p {true} from rfl,
        bernoulliMeasure_apply_of_mem_of_notMem p MeasurableSet.of_discrete rfl (by simp)]
      exact hp_coe
  have hR : Measure.pi (fun _ : Fin m ↦ Measure.pi (fun _ : Fin n ↦ μb)) {X} =
      ((2 : ℝ≥0∞) ^ (m * n))⁻¹ := by
    rw [Measure.pi_singleton]
    simp_rw [Measure.pi_singleton, hhalf, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← ENNReal.inv_pow, mul_comm m n, pow_mul]
  exact hL.trans hR.symm

/-- Real-valued probability $\Pr(S)$ of an event $S \subseteq \mathrm{SeqEnsemble}\ m\ n$ under
the i.i.d. $\mathrm{Ber}(1/2)$ distribution. -/
noncomputable def sourceProb (m n : ℕ) (S : Set (SeqEnsemble m n)) : ℝ :=
  (sourceMeasure m n).real S

theorem sourceProb_def (m n : ℕ) (S : Set (SeqEnsemble m n)) :
    sourceProb m n S = (sourceMeasure m n).real S := by rfl

/-- Explicit finite-counting formula for `sourceProb m n S`:
$\Pr(S) = |S| / 2^{m n}$. -/
theorem sourceProb_eq_card_div (m n : ℕ) (S : Set (SeqEnsemble m n)) [DecidablePred (· ∈ S)] :
    sourceProb m n S =
      ((Finset.univ.filter fun X : SeqEnsemble m n ↦ X ∈ S).card : ℝ) /
        (2 : ℝ) ^ (m * n) := by
  have hfin : S.Finite := Set.toFinite S
  have hcard : hfin.toFinset.card =
      (Finset.univ.filter fun X : SeqEnsemble m n ↦ X ∈ S).card := by
    congr 1; ext X; simp
  rw [sourceProb_def, measureReal_def, sourceMeasure_def, smul_apply,
    Measure.count_apply_finite S hfin, hcard, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_natCast,
    div_eq_inv_mul]

/-- Exact finite-sum formula for expectation with respect to `sourceMeasure m n`:
$\mathbb{E}[f] = 2^{-mn} \sum_{\mathcal{X}} f(\mathcal{X})$. -/
theorem integral_sourceMeasure (m n : ℕ) (f : SeqEnsemble m n → ℝ) :
    ∫ X, f X ∂(sourceMeasure m n) =
      (∑ X : SeqEnsemble m n, f X) / (2 : ℝ) ^ (m * n) := by
  rw [sourceMeasure_def, integral_smul_measure,
    integral_fintype (Integrable.of_finite), smul_eq_mul,
    ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat, div_eq_inv_mul]
  simp [measureReal_def]

@[simp]
theorem sourceProb_univ (m n : ℕ) : sourceProb m n Set.univ = 1 :=
  probReal_univ

@[simp]
theorem sourceProb_empty (m n : ℕ) : sourceProb m n ∅ = 0 :=
  measureReal_empty

/-- Probability `sourceProb m n S` is nonnegative. -/
theorem sourceProb_nonneg (m n : ℕ) (S : Set (SeqEnsemble m n)) :
    0 ≤ sourceProb m n S :=
  measureReal_nonneg

/-- Probability `sourceProb m n S` is at most `1`. -/
theorem sourceProb_le_one (m n : ℕ) (S : Set (SeqEnsemble m n)) :
    sourceProb m n S ≤ 1 :=
  measureReal_le_one

/-- Monotonicity of `sourceProb` under event inclusion. -/
theorem sourceProb_mono {m n : ℕ} {S T : Set (SeqEnsemble m n)} (h : S ⊆ T) :
    sourceProb m n S ≤ sourceProb m n T :=
  measureReal_mono h

/-- Finite union bound $\Pr(S \cup T) \le \Pr(S) + \Pr(T)$ for `sourceProb`. -/
theorem sourceProb_union_le (m n : ℕ) (S T : Set (SeqEnsemble m n)) :
    sourceProb m n (S ∪ T) ≤ sourceProb m n S + sourceProb m n T :=
  measureReal_union_le S T

/-- Complement law $\Pr(S^c) = 1 - \Pr(S)$ for `sourceProb`. -/
theorem sourceProb_compl (m n : ℕ) (S : Set (SeqEnsemble m n)) :
    sourceProb m n Sᶜ = 1 - sourceProb m n S :=
  probReal_compl_eq_one_sub (MeasurableSet.of_discrete)

/-- Canonical integer sequence count $m(n) = \lfloor n^\alpha \rfloor_+$ in the asymptotic scaling
regime $m = n^\alpha$. -/
noncomputable def mSeq (α : ℝ) (n : ℕ) : ℕ :=
  ⌊(n : ℝ) ^ α⌋₊

theorem mSeq_def (α : ℝ) (n : ℕ) : mSeq α n = ⌊(n : ℝ) ^ α⌋₊ := by rfl

/-- Canonical integer substring length $k(n) = \lfloor \beta \log_2 n \rfloor_+$ in the asymptotic
scaling regime $k = \beta \log_2 n$. -/
noncomputable def kSeq (β : ℝ) (n : ℕ) : ℕ :=
  ⌊β * Real.logb 2 (n : ℝ)⌋₊

theorem kSeq_def (β : ℝ) (n : ℕ) : kSeq β n = ⌊β * Real.logb 2 (n : ℝ)⌋₊ := by rfl

/-- A pair $(\alpha, \beta) \in \mathbb{R}_+^2$ is *feasible* (`main.tex` lines 344–350) if
$\alpha > 0$, $\beta > 0$, and for $m = \lfloor n^\alpha \rfloor_+$ and
$k = \lfloor \beta \log_2 n \rfloor_+$,
$\lim_{n \to \infty} \Pr(\mathcal{Y}(\mathcal{X}) \text{ reconstructs } \mathcal{X}) = 1$. -/
def IsFeasiblePair (α β : ℝ) : Prop :=
  0 < α ∧ 0 < β ∧
    Filter.Tendsto
      (fun n : ℕ ↦ sourceProb (mSeq α n) n {X | Reconstructs (kSeq β n) X})
      Filter.atTop (nhds 1)

@[simp, grind =]
theorem isFeasiblePair_iff {α β : ℝ} :
    IsFeasiblePair α β ↔
      0 < α ∧ 0 < β ∧
        Filter.Tendsto
          (fun n : ℕ ↦ sourceProb (mSeq α n) n {X | Reconstructs (kSeq β n) X})
          Filter.atTop (nhds 1) :=
  Iff.rfl

/-- The feasibility region $\mathcal{F} \subset \mathbb{R}_+^2$ (`main.tex` line 352), consisting
of all feasible $(\alpha, \beta)$ pairs. -/
def feasibilityRegion : Set (ℝ × ℝ) :=
  {p | IsFeasiblePair p.1 p.2}

theorem feasibilityRegion_def :
    feasibilityRegion = {p | IsFeasiblePair p.1 p.2} := by rfl

@[simp, grind =]
theorem mem_feasibilityRegion {p : ℝ × ℝ} :
    p ∈ feasibilityRegion ↔ IsFeasiblePair p.1 p.2 :=
  Iff.rfl

/-- Equivalence between $\Pr(\mathcal{Y} \text{ reconstructs } \mathcal{X}) \to 1$ and
$\Pr(\mathcal{E}) \to 0$ as $n \to \infty$. -/
theorem tendsto_reconstructs_one_iff_tendsto_errorEvent_zero (α β : ℝ) :
    Filter.Tendsto
        (fun n : ℕ ↦ sourceProb (mSeq α n) n {X | Reconstructs (kSeq β n) X})
        Filter.atTop (nhds 1) ↔
      Filter.Tendsto
        (fun n : ℕ ↦ sourceProb (mSeq α n) n (errorEvent (mSeq α n) n (kSeq β n)))
        Filter.atTop (nhds 0) := by
  have hcompl : ∀ n : ℕ,
      sourceProb (mSeq α n) n {X | Reconstructs (kSeq β n) X} =
        1 - sourceProb (mSeq α n) n (errorEvent (mSeq α n) n (kSeq β n)) := fun n ↦ by
    have hset : ({X : SeqEnsemble (mSeq α n) n | Reconstructs (kSeq β n) X} : Set _) =
        (errorEvent (mSeq α n) n (kSeq β n))ᶜ := by ext X; simp [errorEvent]
    rw [hset, sourceProb_compl]
  simp_rw [hcompl]
  have h1 : Filter.Tendsto (fun _ : ℕ ↦ (1 : ℝ)) Filter.atTop (nhds 1) := tendsto_const_nhds
  exact ⟨fun h ↦ by simpa using h1.sub h, fun h ↦ by simpa using h1.sub h⟩

/-! ### 5. Repeat-free condition and repeat events $\mathcal{A}, \mathcal{B}, \mathcal{C}$ -/

/-- A sequence ensemble $\mathcal{X}$ has no repeated $k$-mers across or within its sequences
$\mathbf{x}_1, \dots, \mathbf{x}_m$ (Section III, `main.tex` line 392) if the map
$(i, a) \mapsto \mathbf{x}_i(a)$ is injective on $\mathrm{Fin}\ m \times \mathrm{Fin}(n + 1 - k)$.
-/
def NoRepeatedKmers {m n : ℕ} (k : ℕ) (X : SeqEnsemble m n) : Prop :=
  Function.Injective (fun p : Fin m × Fin (n + 1 - k) ↦ kmerAt k (X p.1) p.2)

@[simp, grind =]
theorem noRepeatedKmers_iff {m n : ℕ} {k : ℕ} {X : SeqEnsemble m n} :
    NoRepeatedKmers k X ↔
      Function.Injective (fun p : Fin m × Fin (n + 1 - k) ↦ kmerAt k (X p.1) p.2) :=
  Iff.rfl

/-- The event that at least one $k$-mer is repeated across or within $\mathbf{x}_1, \dots,
\mathbf{x}_m$. -/
def hasRepeatEvent (m n k : ℕ) : Set (SeqEnsemble m n) :=
  {X | ¬ NoRepeatedKmers k X}

@[simp, grind =]
theorem mem_hasRepeatEvent {m n k : ℕ} {X : SeqEnsemble m n} :
    X ∈ hasRepeatEvent m n k ↔ ¬ NoRepeatedKmers k X :=
  Iff.rfl

/-- Event $\mathcal{A}$ (`main.tex` lines 440, 477): there exists at least one intra-sequence
repeated $k$-mer $\mathbf{x}_i(a) = \mathbf{x}_i(b)$ with $a \ne b$. -/
def eventA (m n k : ℕ) : Set (SeqEnsemble m n) :=
  {X | ∃ (i : Fin m) (a b : Fin (n + 1 - k)), a ≠ b ∧ kmerAt k (X i) a = kmerAt k (X i) b}

@[simp, grind =]
theorem mem_eventA {m n k : ℕ} {X : SeqEnsemble m n} :
    X ∈ eventA m n k ↔
      ∃ (i : Fin m) (a b : Fin (n + 1 - k)), a ≠ b ∧ kmerAt k (X i) a = kmerAt k (X i) b :=
  Iff.rfl

/-- Event $\mathcal{B}$ (`main.tex` lines 441–445, 478–479): there exist two pairs of inter-sequence
repeated $k$-mers $\mathbf{x}_i(a) = \mathbf{x}_j(c)$ ($i \ne j$) and
$\mathbf{x}_i(b) = \mathbf{x}_l(d)$ ($i \ne l$) that overlap in $\mathbf{x}_i$
($a \le b$ and $b - a < k$), with either $j \ne l$ or
($j = l$ and $d - c \ne b - a$ in $\mathbb{Z}$). -/
def eventB (m n k : ℕ) : Set (SeqEnsemble m n) :=
  {X | ∃ (i j l : Fin m) (a b c d : Fin (n + 1 - k)),
    i ≠ j ∧ i ≠ l ∧
    kmerAt k (X i) a = kmerAt k (X j) c ∧
    kmerAt k (X i) b = kmerAt k (X l) d ∧
    a.val ≤ b.val ∧ b.val - a.val < k ∧
    (j ≠ l ∨ (j = l ∧ (d.val : ℤ) - (c.val : ℤ) ≠ (b.val : ℤ) - (a.val : ℤ)))}

@[simp, grind =]
theorem mem_eventB {m n k : ℕ} {X : SeqEnsemble m n} :
    X ∈ eventB m n k ↔
      ∃ (i j l : Fin m) (a b c d : Fin (n + 1 - k)),
        i ≠ j ∧ i ≠ l ∧
        kmerAt k (X i) a = kmerAt k (X j) c ∧
        kmerAt k (X i) b = kmerAt k (X l) d ∧
        a.val ≤ b.val ∧ b.val - a.val < k ∧
        (j ≠ l ∨ (j = l ∧ (d.val : ℤ) - (c.val : ℤ) ≠ (b.val : ℤ) - (a.val : ℤ))) :=
  Iff.rfl

/-- Event $\mathcal{C}$ (`main.tex` lines 446–447, 481): the first or last $k$-mer of some sequence
$\mathbf{x}_i$ appears at another position $(j, a)$ in $\mathcal{X}$. -/
def eventC (m n k : ℕ) : Set (SeqEnsemble m n) :=
  {X | ∃ (hkn : k ≤ n) (i j : Fin m) (a : Fin (n + 1 - k)),
    ((⟨0, by omega⟩ : Fin (n + 1 - k)) ≠ a ∨ i ≠ j) ∧
      kmerAt k (X i) ⟨0, by omega⟩ = kmerAt k (X j) a} ∪
  {X | ∃ (hkn : k ≤ n) (i j : Fin m) (a : Fin (n + 1 - k)),
    ((⟨n - k, by omega⟩ : Fin (n + 1 - k)) ≠ a ∨ i ≠ j) ∧
      kmerAt k (X i) ⟨n - k, by omega⟩ = kmerAt k (X j) a}

theorem eventC_def (m n k : ℕ) :
    eventC m n k =
      {X | ∃ (hkn : k ≤ n) (i j : Fin m) (a : Fin (n + 1 - k)),
        ((⟨0, by omega⟩ : Fin (n + 1 - k)) ≠ a ∨ i ≠ j) ∧
          kmerAt k (X i) ⟨0, by omega⟩ = kmerAt k (X j) a} ∪
      {X | ∃ (hkn : k ≤ n) (i j : Fin m) (a : Fin (n + 1 - k)),
        ((⟨n - k, by omega⟩ : Fin (n + 1 - k)) ≠ a ∨ i ≠ j) ∧
          kmerAt k (X i) ⟨n - k, by omega⟩ = kmerAt k (X j) a} := by rfl

@[simp, grind =]
theorem mem_eventC {m n k : ℕ} {X : SeqEnsemble m n} :
    X ∈ eventC m n k ↔
      (∃ (hkn : k ≤ n) (i j : Fin m) (a : Fin (n + 1 - k)),
        ((⟨0, by omega⟩ : Fin (n + 1 - k)) ≠ a ∨ i ≠ j) ∧
          kmerAt k (X i) ⟨0, by omega⟩ = kmerAt k (X j) a) ∨
      (∃ (hkn : k ≤ n) (i j : Fin m) (a : Fin (n + 1 - k)),
        ((⟨n - k, by omega⟩ : Fin (n + 1 - k)) ≠ a ∨ i ≠ j) ∧
          kmerAt k (X i) ⟨n - k, by omega⟩ = kmerAt k (X j) a) :=
  Iff.rfl

/-- Event $\mathcal{D}$ (`main.tex` lines 449, 482): two distinct sequences $\mathbf{x}_i$ and
$\mathbf{x}_j$ ($i \ne j$) share the same $k$-mer at a common position $a$. -/
def eventD (m n k : ℕ) : Set (SeqEnsemble m n) :=
  {X | ∃ (i j : Fin m) (a : Fin (n + 1 - k)), i ≠ j ∧ kmerAt k (X i) a = kmerAt k (X j) a}

@[simp, grind =]
theorem mem_eventD {m n k : ℕ} {X : SeqEnsemble m n} :
    X ∈ eventD m n k ↔
      ∃ (i j : Fin m) (a : Fin (n + 1 - k)), i ≠ j ∧ kmerAt k (X i) a = kmerAt k (X j) a :=
  Iff.rfl

/-- Decomposition inequality (`\label{eq:error_broken_into_events}`, `main.tex` line 496):
$\Pr(\mathcal{E}) \le \Pr(\mathcal{A}) + \Pr(\mathcal{B}) + \Pr(\mathcal{C}) + \Pr(\mathcal{D}) +
\Pr(\mathcal{E} \cap \bar{\mathcal{A}} \cap \bar{\mathcal{B}} \cap \bar{\mathcal{C}} \cap
\bar{\mathcal{D}})$. -/
theorem sourceProb_errorEvent_le_sum_events (m n k : ℕ) :
    sourceProb m n (errorEvent m n k) ≤
      sourceProb m n (eventA m n k) + sourceProb m n (eventB m n k) +
      sourceProb m n (eventC m n k) + sourceProb m n (eventD m n k) +
      sourceProb m n
        (errorEvent m n k ∩ (eventA m n k)ᶜ ∩ (eventB m n k)ᶜ ∩
          (eventC m n k)ᶜ ∩ (eventD m n k)ᶜ) := by
  let U := eventA m n k ∪ eventB m n k ∪ eventC m n k ∪ eventD m n k
  let R := errorEvent m n k ∩ (eventA m n k)ᶜ ∩ (eventB m n k)ᶜ ∩
    (eventC m n k)ᶜ ∩ (eventD m n k)ᶜ
  have hsub : errorEvent m n k ⊆ U ∪ R := fun X hX ↦ by
    by_cases hU : X ∈ U
    · exact Or.inl hU
    · right; simp only [U, Set.mem_union, not_or] at hU
      exact ⟨⟨⟨⟨hX, hU.1.1.1⟩, hU.1.1.2⟩, hU.1.2⟩, hU.2⟩
  calc sourceProb m n (errorEvent m n k)
      ≤ sourceProb m n (U ∪ R) := sourceProb_mono hsub
    _ ≤ sourceProb m n U + sourceProb m n R := sourceProb_union_le m n U R
    _ ≤ (sourceProb m n (eventA m n k ∪ eventB m n k ∪ eventC m n k) +
          sourceProb m n (eventD m n k)) + sourceProb m n R := by
        gcongr; exact sourceProb_union_le m n _ _
    _ ≤ ((sourceProb m n (eventA m n k ∪ eventB m n k) + sourceProb m n (eventC m n k)) +
          sourceProb m n (eventD m n k)) + sourceProb m n R := by
        gcongr; exact sourceProb_union_le m n _ _
    _ ≤ (((sourceProb m n (eventA m n k) + sourceProb m n (eventB m n k)) +
          sourceProb m n (eventC m n k)) +
          sourceProb m n (eventD m n k)) + sourceProb m n R := by
        gcongr; exact sourceProb_union_le m n _ _

end Papers.arxiv_2305_05820
