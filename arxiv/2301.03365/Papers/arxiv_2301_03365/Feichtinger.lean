module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "Localized Bounded Below
   Approximate Schauder Frames are Finite Unions of Approximate Riesz Sequences",
   arXiv:2301.03365, https://arxiv.org/abs/2301.03365v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.FeichtingerPartition.Basic
public import PaperLib.Analysis.InnerProductSpace.FeichtingerPartition.MarcusSpielmanSrivastava

/-!
# Section 1: The Feichtinger Conjecture / Marcus–Spielman–Srivastava Theorem

Formalization of Section 1 of K. Mahesh Krishna, *Localized Bounded Below
Approximate Schauder Frames are Finite Unions of Approximate Riesz Sequences*
(`arXiv:2301.03365`, `LOCALIZED.tex`).

All theorems and witnesses in this file—including the full Hilbert-space Feichtinger partition
theorems (`feichtinger_pnat`, `feichtinger_nat`, `feichtinger_nonempty_parts_pnat`,
`feichtinger_nonempty_parts_nat`, `feichtinger_uniform_parts`) via
`InnerProductSpace.marcusSpielmanSrivastava_feichtinger`, concrete base-case partition witnesses,
and hypothesis-sharpness counterexamples on `lp (fun _ : ℕ ↦ 𝕜) 2`—are proved solely under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero megatheorems.

## Main declarations

* `Papers.arxiv_2301_03365.feichtinger_pnat`, `Papers.arxiv_2301_03365.feichtinger_nat`:
  the Feichtinger partition theorem for bounded-below `1`- and `0`-indexed Hilbert frames.
* `Papers.arxiv_2301_03365.feichtinger_nonempty_parts_pnat`,
  `Papers.arxiv_2301_03365.feichtinger_nonempty_parts_nat`: explicit nonempty pairwise-disjoint
  partition forms on `ℕ+` and `ℕ`.
* `Papers.arxiv_2301_03365.feichtinger_uniform_parts`: nonempty pairwise-disjoint partition form
  with uniform Riesz sequence bounds `(A', B')` on arbitrary `[Nonempty ι]`.
* `Papers.arxiv_2301_03365.hilbertBasis_nat_feichtinger_witness`,
  `Papers.arxiv_2301_03365.double_lp_two_feichtinger_witness`: concrete Hilbert-frame partition
  witnesses.
* `Papers.arxiv_2301_03365.feichtinger_pos_iInf_sharpness_pnat`,
  `Papers.arxiv_2301_03365.feichtinger_bessel_sharpness_lp_two`: sharpness witnesses showing
  neither `0 < ⨅ n, ‖τ n‖` (even assuming `∀ n, τ n ≠ 0`) nor the Bessel upper bound can be
  dropped.

## Source correspondence

* `LOCALIZED.tex`: Section 1,  (lines 99–105).

## Formalization notes

None in Section 1.
-/

public section

namespace Papers.arxiv_2301_03365

open InnerProductSpace PaperLib.InnerProductSpace
open scoped InnerProductSpace ENNReal lp Function

section MarcusSpielmanSrivastava

/-- **Feichtinger partition theorem (`1`-indexed)**: every `(A, B)`-Hilbert frame `τ : ℕ+ → H`
in a Hilbert space `H` over `𝕜` (`[RCLike 𝕜]`) satisfying `0 < ⨅ n : ℕ+, ‖τ n‖` can be
partitioned into finitely many Riesz sequences. Proved solely under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) via
`InnerProductSpace.marcusSpielmanSrivastava_feichtinger` with zero megatheorems. -/
theorem feichtinger_pnat {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] {τ : ℕ+ → H} {A B : ℝ}
    (hf : IsHilbertFrame 𝕜 τ A B) (hb : 0 < ⨅ n : ℕ+, ‖τ n‖) :
    IsFiniteUnionOfRieszSequences 𝕜 τ :=
  IsHilbertFrame.isFiniteUnionOfRieszSequences_pnat hf hb

/-- **Feichtinger partition theorem (`0`-indexed)**: every `(A, B)`-Hilbert frame `τ : ℕ → H`
in a Hilbert space `H` over `𝕜` (`[RCLike 𝕜]`) satisfying `0 < ⨅ n : ℕ, ‖τ n‖` can be
partitioned into finitely many Riesz sequences. Proved solely under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) via
`InnerProductSpace.marcusSpielmanSrivastava_feichtinger` with zero megatheorems. -/
theorem feichtinger_nat {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] {τ : ℕ → H} {A B : ℝ}
    (hf : IsHilbertFrame 𝕜 τ A B) (hb : 0 < ⨅ n : ℕ, ‖τ n‖) :
    IsFiniteUnionOfRieszSequences 𝕜 τ :=
  IsHilbertFrame.isFiniteUnionOfRieszSequences_nat hf hb

/-- **Feichtinger partition theorem (`1`-indexed, nonempty parts)**: every `(A, B)`-Hilbert
frame `τ : ℕ+ → H` in a Hilbert space `H` over `𝕜` (`[RCLike 𝕜]`) satisfying
`0 < ⨅ n : ℕ+, ‖τ n‖` admits a finite pairwise disjoint partition `Q : Fin N → Set ℕ+` (`0 < N`)
into nonempty parts covering `Set.univ`, each forming a Riesz sequence. Proved solely under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) via
`InnerProductSpace.IsHilbertFrame.isFiniteUnionOfRieszSequences_nonempty_parts` with zero
megatheorems. -/
theorem feichtinger_nonempty_parts_pnat {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] {τ : ℕ+ → H} {A B : ℝ}
    (hf : IsHilbertFrame 𝕜 τ A B) (hb : 0 < ⨅ n : ℕ+, ‖τ n‖) :
    ∃ (N : ℕ) (Q : Fin N → Set ℕ+), 0 < N ∧ Pairwise (Disjoint on Q) ∧
      (⋃ j, Q j) = Set.univ ∧ (∀ j, (Q j).Nonempty) ∧
      ∀ j, ∃ A' B' : ℝ, IsRieszSequence 𝕜 (fun i : Q j ↦ τ i) A' B' :=
  IsHilbertFrame.isFiniteUnionOfRieszSequences_nonempty_parts hf hb

/-- **Feichtinger partition theorem (`0`-indexed, nonempty parts)**: every `(A, B)`-Hilbert
frame `τ : ℕ → H` in a Hilbert space `H` over `𝕜` (`[RCLike 𝕜]`) satisfying `0 < ⨅ n : ℕ, ‖τ n‖`
admits a finite pairwise disjoint partition `Q : Fin N → Set ℕ` (`0 < N`) into nonempty parts
covering `Set.univ`, each forming a Riesz sequence. Proved solely under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) via
`InnerProductSpace.IsHilbertFrame.isFiniteUnionOfRieszSequences_nonempty_parts` with zero
megatheorems. -/
theorem feichtinger_nonempty_parts_nat {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] {τ : ℕ → H} {A B : ℝ}
    (hf : IsHilbertFrame 𝕜 τ A B) (hb : 0 < ⨅ n : ℕ, ‖τ n‖) :
    ∃ (N : ℕ) (Q : Fin N → Set ℕ), 0 < N ∧ Pairwise (Disjoint on Q) ∧
      (⋃ j, Q j) = Set.univ ∧ (∀ j, (Q j).Nonempty) ∧
      ∀ j, ∃ A' B' : ℝ, IsRieszSequence 𝕜 (fun i : Q j ↦ τ i) A' B' :=
  IsHilbertFrame.isFiniteUnionOfRieszSequences_nonempty_parts hf hb

/-- **Feichtinger partition theorem (nonempty uniform-bounds form)**: every `(A, B)`-Hilbert
frame `τ : ι → H` (`[Nonempty ι]`) in a Hilbert space `H` with `0 < ⨅ i : ι, ‖τ i‖` admits a
finite pairwise disjoint partition `Q : Fin N → Set ι` (`0 < N`) into nonempty parts covering
`Set.univ` that share uniform Riesz sequence bounds `(A', B')`. Proved solely under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) via
`InnerProductSpace.marcusSpielmanSrivastava_feichtinger` with zero megatheorems. -/
theorem feichtinger_uniform_parts {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [Nonempty ι] {τ : ι → H} {A B : ℝ}
    (hf : IsHilbertFrame 𝕜 τ A B) (hb : 0 < ⨅ i : ι, ‖τ i‖) :
    ∃ (N : ℕ) (Q : Fin N → Set ι) (A' B' : ℝ), 0 < N ∧ Pairwise (Disjoint on Q) ∧
      (⋃ j, Q j) = Set.univ ∧ (∀ j, (Q j).Nonempty) ∧
      ∀ j, IsRieszSequence 𝕜 (fun i : Q j ↦ τ i) A' B' := by
  obtain ⟨N, Q, hN, hdisj, huniv, hne, hparts⟩ :=
    IsHilbertFrame.isFiniteUnionOfRieszSequences_nonempty_parts hf hb
  choose A_ B_ hAB using hparts
  have hfin : (Finset.univ : Finset (Fin N)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN)
  refine ⟨N, Q, Finset.univ.inf' hfin A_, Finset.univ.sup' hfin B_, hN, hdisj, huniv, hne,
    fun j ↦ ?_⟩
  have hApos : 0 < Finset.univ.inf' hfin A_ :=
    (Finset.lt_inf'_iff hfin).mpr fun k _ ↦ (isRieszSequence_iff.mp (hAB k)).1
  exact PaperLib.InnerProductSpace.IsRieszSequence.mono (hAB j) hApos
    (Finset.inf'_le A_ (Finset.mem_univ j)) (Finset.le_sup' B_ (Finset.mem_univ j))

end MarcusSpielmanSrivastava

section ConcreteWitnesses

/-- Concrete witness (proved solely under standard Lean axioms with zero megatheorems): every
countable orthonormal Hilbert basis `b : HilbertBasis ℕ 𝕜 H` is a Parseval frame with
`⨅ n, ‖b n‖ = 1` and partitions into a single Riesz sequence. -/
theorem hilbertBasis_nat_feichtinger_witness (𝕜 : Type*) {H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] (b : HilbertBasis ℕ 𝕜 H) :
    IsParsevalFrame 𝕜 b ∧ (⨅ n : ℕ, ‖b n‖) = 1 ∧ IsFiniteUnionOfRieszSequences 𝕜 b :=
  hilbertBasis_nat_isFiniteUnionOfRieszSequences 𝕜 b

/-- Redundant frame witness (proved solely under standard Lean axioms with zero megatheorems):
duplicating the canonical orthonormal basis of `lp (fun _ : ℕ ↦ 𝕜) 2` gives a `2`-tight frame with
`⨅ n, ‖τ n‖ = 1` that is not a Riesz sequence yet explicitly partitions into two Riesz
sequences. -/
theorem double_lp_two_feichtinger_witness (𝕜 : Type*) [RCLike 𝕜] :
    ∃ τ : ℕ → lp (fun _ : ℕ ↦ 𝕜) 2,
      IsTightFrame 𝕜 τ 2 ∧ (⨅ n : ℕ, ‖τ n‖) = 1 ∧
        (∀ A B : ℝ, ¬ IsRieszSequence 𝕜 τ A B) ∧ IsFiniteUnionOfRieszSequences 𝕜 τ :=
  isFiniteUnionOfRieszSequences_double_lp_two 𝕜

/-- Sharpness witness (`ℕ+`, proved solely under standard Lean axioms with zero megatheorems):
replacing `0 < ⨅ n : ℕ+, ‖τ n‖` by pointwise nonvanishing `∀ n, τ n ≠ 0` falsifies the
Feichtinger partition conclusion for `(1, 3)`-Hilbert frames on `lp (fun _ : ℕ ↦ 𝕜) 2`. -/
theorem feichtinger_pos_iInf_sharpness_pnat (𝕜 : Type*) [RCLike 𝕜] :
    ∃ τ : ℕ+ → lp (fun _ : ℕ ↦ 𝕜) 2,
      IsHilbertFrame 𝕜 τ 1 3 ∧ (∀ n, τ n ≠ 0) ∧ (⨅ n : ℕ+, ‖τ n‖) = 0 ∧
        ¬ IsFiniteUnionOfRieszSequences 𝕜 τ :=
  exists_hilbertFrame_pnat_forall_ne_zero_not_isFiniteUnionOfRieszSequences 𝕜

/-- Bessel sharpness witness (proved solely under standard Lean axioms with zero megatheorems):
on `lp (fun _ : ℕ ↦ 𝕜) 2`, an orthogonal sequence with `⨅ n, ‖τ n‖ = 1 > 0` and unbounded norms
fails both every Bessel bound and every finite Riesz-sequence partition. -/
theorem feichtinger_bessel_sharpness_lp_two (𝕜 : Type*) [RCLike 𝕜] :
    ∃ τ : ℕ → lp (fun _ : ℕ ↦ 𝕜) 2,
      (⨅ n : ℕ, ‖τ n‖) = 1 ∧ (∀ m n : ℕ, m ≠ n → ⟪τ m, τ n⟫_𝕜 = 0) ∧
        (∀ B : ℝ, ¬ IsBesselFamily 𝕜 τ B) ∧ ¬ IsFiniteUnionOfRieszSequences 𝕜 τ :=
  not_isFiniteUnionOfRieszSequences_unbounded_orthogonal_lp_two 𝕜

end ConcreteWitnesses

end Papers.arxiv_2301_03365
