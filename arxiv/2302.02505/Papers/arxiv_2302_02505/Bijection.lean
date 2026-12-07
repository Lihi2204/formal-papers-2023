module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Seth Ireland, "A Bijection Between Strongly Stable and Totally Symmetric Partitions",
arXiv:2302.02505 (v2), https://arxiv.org/abs/2302.02505v2. Original paper copyright (c) 2023
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2302_02505.IdealBijection

import Mathlib.Data.Fin.Tuple.Sort

/-!
# Section 5 (Part II): Bijections Between Strongly Stable and Totally Symmetric Partitions

Formalization of the main partition bijections in Section 5 of Seth Ireland's paper
*A Bijection Between Strongly Stable and Totally Symmetric Partitions* (`arXiv:2302.02505v2`),
proving Theorem 1 (bijections between strongly stable $d$-dimensional partitions and totally
symmetric $d$-dimensional partitions preserving minimal bounding-box side length, across all
partitions, and inside any hypercube box $[0, n - 1]^d$), field independence of the construction
over any field $K$, and Remark 5.8 (the prefix-sum cell correspondence and orbit-to-volume
identity).

## Main declarations

- **Fixed minimal-box-side bijections (Theorem 1 and Remark 5.8)**:
  - `Papers.arxiv_2302_02505.stronglyStablePartitionBoxEquivPos`,
    `Papers.arxiv_2302_02505.stronglyStablePartitionBoxEquivPos_def`,
    `Papers.arxiv_2302_02505.stronglyStablePartitionBoxEquivPos_eq_over_field`.
  - `Papers.arxiv_2302_02505.stronglyStablePartitionBoxEquiv`,
    `Papers.arxiv_2302_02505.stronglyStablePartitionBoxEquiv_of_pos`,
    `Papers.arxiv_2302_02505.mem_stronglyStablePartitionBoxEquiv_prefixSum_iff`,
    `Papers.arxiv_2302_02505.orbitCount_stronglyStablePartitionBoxEquiv`.
- **Global and box-bounded partition bijections (Theorem 1 and Remark 5.8)**:
  - `Papers.arxiv_2302_02505.stronglyStableEquivTotallySymmetric`,
    `Papers.arxiv_2302_02505.minBoxSide_stronglyStableEquivTotallySymmetric`,
    `Papers.arxiv_2302_02505.orbitCount_stronglyStableEquivTotallySymmetric`.
  - `Papers.arxiv_2302_02505.boxStronglyStableEquivBoxTotallySymmetric`,
    `Papers.arxiv_2302_02505.orbitCount_boxStronglyStableEquivBoxTotallySymmetric`.

## Source correspondence

Corresponds to the partition-level results in Section 5 of `main.tex`
(`arXiv:2302.02505v2`, lines 555–580):
- **Theorem 1 (lines 555–568)**: `stronglyStablePartitionBoxEquivPos`,
  `stronglyStablePartitionBoxEquivPos_def`, `stronglyStablePartitionBoxEquivPos_eq_over_field`,
  `stronglyStablePartitionBoxEquiv`, `stronglyStablePartitionBoxEquiv_of_pos`,
  `stronglyStableEquivTotallySymmetric`, `minBoxSide_stronglyStableEquivTotallySymmetric`,
  `boxStronglyStableEquivBoxTotallySymmetric`.
- **Remark 5.8 (lines 578–580)**: `mem_stronglyStablePartitionBoxEquiv_prefixSum_iff`,
  `orbitCount_stronglyStablePartitionBoxEquiv`, `orbitCount_stronglyStableEquivTotallySymmetric`,
  `orbitCount_boxStronglyStableEquivBoxTotallySymmetric`.

## Formalization Notes

None in the partition-level statements formalized here; the underlying ideal-level proof
discrepancies in Propositions 5.1 and 5.2 are witnessed in
`Papers.arxiv_2302_02505.IdealBijection`.
-/

public section

namespace Papers.arxiv_2302_02505

/-! ### Partition bijections (Theorem 1 and Remark 5.8) -/

section PartitionBijections

open PaperLib MultidimYoungDiagram

private lemma equivFunOnFinite_symm_coe {d : ℕ} (α : Fin d →₀ ℕ) :
    Finsupp.equivFunOnFinite.symm (α : Fin d → ℕ) = α :=
  Finsupp.equivFunOnFinite.symm_apply_apply α

private lemma prefixSum_prefixDiff_fun_of_monotone {d : ℕ} {γ : Fin d → ℕ} (hγ : Monotone γ) :
    (MvPolynomial.prefixSum (MvPolynomial.prefixDiff
      (Finsupp.equivFunOnFinite.symm γ)) : Fin d → ℕ) = γ := by
  have h := MvPolynomial.prefixSum_prefixDiff_of_monotone
    (β := Finsupp.equivFunOnFinite.symm γ) hγ
  exact funext fun k ↦ DFunLike.congr_fun h k

private lemma mem_iff_sort_of_isTotallySymmetric {d : ℕ} {D : MultidimYoungDiagram d}
    (hD : D.IsTotallySymmetric) (β : Fin d → ℕ) :
    β ∈ D ↔ (β ∘ ⇑(Tuple.sort β)) ∈ D := by
  have hts := isTotallySymmetric_iff.mp hD
  refine ⟨fun hmem ↦ ?_, fun hmem ↦ ?_⟩
  · simpa [Function.comp] using hts (Tuple.sort β)⁻¹ β hmem
  · have hid : (β ∘ ⇑(Tuple.sort β)) ∘ ⇑(Tuple.sort β)⁻¹ = β := funext fun k ↦ by simp
    exact hid ▸ hts (Tuple.sort β) (β ∘ ⇑(Tuple.sort β)) hmem

private lemma mem_fieldComp_iff (K : Type*) [Field K] {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (P : StronglyStablePartitionBox d n) (β : Fin d → ℕ) :
    β ∈ (symmetricIdealEquivPartition K hn
        (stronglyStableIdealEquivSymmetricIdeal K hd hn
          ((stronglyStableIdealEquivPartition K hn).symm P))).1 ↔
      (MvPolynomial.prefixDiff (Finsupp.equivFunOnFinite.symm
        (β ∘ ⇑(Tuple.sort β))) : Fin d → ℕ) ∈ P.1 := by
  let I := (stronglyStableIdealEquivPartition K hn).symm P
  let J := stronglyStableIdealEquivSymmetricIdeal K hd hn I
  let Q := symmetricIdealEquivPartition K hn J
  let γ : Fin d → ℕ := β ∘ ⇑(Tuple.sort β)
  let α : Fin d →₀ ℕ := MvPolynomial.prefixDiff (Finsupp.equivFunOnFinite.symm γ)
  have hps : MvPolynomial.prefixSum α = Finsupp.equivFunOnFinite.symm γ :=
    MvPolynomial.prefixSum_prefixDiff_of_monotone (Tuple.monotone_sort β)
  rw [mem_iff_sort_of_isTotallySymmetric Q.2.2 β]
  change γ ∈ Q.1 ↔ (α : Fin d → ℕ) ∈ P.1
  rw [symmetricIdealEquivPartition_coe_apply, mem_idealToPartition_iff, ← hps,
    ← mem_omegaLambda_iff_of_monotone hd hn I α,
    stronglyStableIdealEquivPartition_coe_symm_apply, mem_partitionToIdeal_iff,
    Classical.not_not]

/-- **Theorem 1 (positive box side length)** (`arXiv:2302.02505v2`, Section 5): bijection
$\varphi \circ (\Omega \circ \Lambda) \circ \varphi^{-1} : \tilde{\mathcal{B}}_d(n) \simeq
\tilde{\mathcal{T}}_d(n)$ between strongly stable $d$-dimensional partitions and totally symmetric
$d$-dimensional partitions of positive minimal bounding-box side length `n > 0`. -/
noncomputable def stronglyStablePartitionBoxEquivPos {d n : ℕ} (hd : 0 < d) (hn : 0 < n) :
    StronglyStablePartitionBox d n ≃ TotallySymmetricPartitionBox d n :=
  (stronglyStableIdealEquivPartition ℚ hn).symm.trans
    ((stronglyStableIdealEquivSymmetricIdeal ℚ hd hn).trans
      (symmetricIdealEquivPartition ℚ hn))

/-- Definitional unfolding of `stronglyStablePartitionBoxEquivPos`. -/
theorem stronglyStablePartitionBoxEquivPos_def {d n : ℕ} (hd : 0 < d) (hn : 0 < n) :
    stronglyStablePartitionBoxEquivPos hd hn =
      (stronglyStableIdealEquivPartition ℚ hn).symm.trans
        ((stronglyStableIdealEquivSymmetricIdeal ℚ hd hn).trans
          (symmetricIdealEquivPartition ℚ hn)) := by
  rfl

/-- Field independence of the partition bijection: over any field `K`, composing
`(stronglyStableIdealEquivPartition K hn).symm`, `stronglyStableIdealEquivSymmetricIdeal K hd hn`,
and `symmetricIdealEquivPartition K hn` produces the same equivalence as
`stronglyStablePartitionBoxEquivPos hd hn`. -/
theorem stronglyStablePartitionBoxEquivPos_eq_over_field (K : Type*) [Field K] {d n : ℕ}
    (hd : 0 < d) (hn : 0 < n) :
    (stronglyStableIdealEquivPartition K hn).symm.trans
        ((stronglyStableIdealEquivSymmetricIdeal K hd hn).trans
          (symmetricIdealEquivPartition K hn)) =
      stronglyStablePartitionBoxEquivPos hd hn := by
  refine Equiv.ext fun P ↦ Subtype.ext (MultidimYoungDiagram.ext (Finset.ext fun β ↦ ?_))
  rw [mem_cells, mem_cells]
  exact (mem_fieldComp_iff K hd hn P β).trans (mem_fieldComp_iff ℚ hd hn P β).symm

private lemma mem_stronglyStablePartitionBoxEquivPos_prefixSum_iff {d n : ℕ}
    (hd : 0 < d) (hn : 0 < n) (P : StronglyStablePartitionBox d n) (α : Fin d →₀ ℕ) :
    (MvPolynomial.prefixSum α : Fin d → ℕ) ∈
        (stronglyStablePartitionBoxEquivPos hd hn P).1 ↔
      (α : Fin d → ℕ) ∈ P.1 := by
  have h := mem_fieldComp_iff ℚ hd hn P (MvPolynomial.prefixSum α : Fin d → ℕ)
  have hsort : (MvPolynomial.prefixSum α : Fin d → ℕ) ∘
      ⇑(Tuple.sort (MvPolynomial.prefixSum α : Fin d → ℕ)) =
      (MvPolynomial.prefixSum α : Fin d → ℕ) := by
    rw [Tuple.sort_eq_refl_iff_monotone.mpr (MvPolynomial.monotone_prefixSum α)]
    rfl
  rw [hsort, equivFunOnFinite_symm_coe, MvPolynomial.prefixDiff_prefixSum] at h
  exact h

/-- **Theorem 1 (arbitrary box side length)** (`arXiv:2302.02505v2`, Section 5): bijection
$\tilde{\mathcal{B}}_d(n) \simeq \tilde{\mathcal{T}}_d(n)$ between strongly stable $d$-dimensional
partitions and totally symmetric $d$-dimensional partitions of arbitrary minimal bounding-box side
length `n` (for `d > 0`). -/
noncomputable def stronglyStablePartitionBoxEquiv {d n : ℕ} (hd : 0 < d) :
    StronglyStablePartitionBox d n ≃ TotallySymmetricPartitionBox d n :=
  if hn : 0 < n then stronglyStablePartitionBoxEquivPos hd hn
  else
    { toFun := fun _ ↦ ⟨⊥, hasMinBoxSide_iff.mpr ⟨fitsInBox_bot n, fun h ↦ absurd h hn⟩,
        isTotallySymmetric_bot⟩
      invFun := fun _ ↦ ⟨⊥, hasMinBoxSide_iff.mpr ⟨fitsInBox_bot n, fun h ↦ absurd h hn⟩,
        isStronglyStable_bot⟩
      left_inv := fun P ↦ Subtype.ext <| by
        have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
        exact ((fitsInBox_zero_iff hd).mp (hn0 ▸ (hasMinBoxSide_iff.mp P.2.1).1)).symm
      right_inv := fun Q ↦ Subtype.ext <| by
        have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
        exact ((fitsInBox_zero_iff hd).mp (hn0 ▸ (hasMinBoxSide_iff.mp Q.2.1).1)).symm }

/-- Reduction of `stronglyStablePartitionBoxEquiv` to `stronglyStablePartitionBoxEquivPos` when
`0 < n`. -/
theorem stronglyStablePartitionBoxEquiv_of_pos {d n : ℕ} (hd : 0 < d) (hn : 0 < n) :
    stronglyStablePartitionBoxEquiv (n := n) hd = stronglyStablePartitionBoxEquivPos hd hn :=
  dite_eq_left hn

/-- **Remark 5.8 (cell correspondence)** (`arXiv:2302.02505v2`, Section 5): for `0 < n`,
`prefixSum α` belongs to the totally symmetric image partition
`stronglyStablePartitionBoxEquiv hd P` if and only if `α` belongs to the strongly stable input
partition `P`. -/
theorem mem_stronglyStablePartitionBoxEquiv_prefixSum_iff {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (P : StronglyStablePartitionBox d n) (α : Fin d →₀ ℕ) :
    (MvPolynomial.prefixSum α : Fin d → ℕ) ∈ (stronglyStablePartitionBoxEquiv hd P).1 ↔
      (α : Fin d → ℕ) ∈ P.1 := by
  rw [stronglyStablePartitionBoxEquiv_of_pos hd hn]
  exact mem_stronglyStablePartitionBoxEquivPos_prefixSum_iff hd hn P α

/-- **Remark 5.8 (orbit-to-volume identity)** (`arXiv:2302.02505v2`, Section 5): the number of
$S_d$-orbits of the totally symmetric image partition `stronglyStablePartitionBoxEquiv hd P` equals
the volume of the strongly stable partition `P`. -/
theorem orbitCount_stronglyStablePartitionBoxEquiv {d n : ℕ} (hd : 0 < d)
    (P : StronglyStablePartitionBox d n) :
    (stronglyStablePartitionBoxEquiv hd P).1.orbitCount = P.1.volume := by
  by_cases hn : 0 < n
  · let Q := (stronglyStablePartitionBoxEquiv hd P).1
    have hQts : Q.IsTotallySymmetric := (stronglyStablePartitionBoxEquiv hd P).2.2
    rw [hQts.orbitCount_eq_card_filter_monotone, volume_def]
    refine Finset.card_bij
      (fun β _ ↦ (MvPolynomial.prefixDiff (Finsupp.equivFunOnFinite.symm β) : Fin d → ℕ))
      (fun β hβ ↦ ?_) (fun β₁ hβ₁ β₂ hβ₂ heq ↦ ?_) (fun α hα ↦ ?_)
    · rw [Finset.mem_filter, mem_cells] at hβ
      have hps := prefixSum_prefixDiff_fun_of_monotone hβ.2
      rw [mem_cells, ← mem_stronglyStablePartitionBoxEquiv_prefixSum_iff hd hn P, hps]
      exact hβ.1
    · rw [Finset.mem_filter] at hβ₁ hβ₂
      have h1 := prefixSum_prefixDiff_fun_of_monotone hβ₁.2
      have h2 := prefixSum_prefixDiff_fun_of_monotone hβ₂.2
      have hdiff : MvPolynomial.prefixDiff (Finsupp.equivFunOnFinite.symm β₁) =
          MvPolynomial.prefixDiff (Finsupp.equivFunOnFinite.symm β₂) :=
        DFunLike.coe_injective heq
      rw [← h1, ← h2, hdiff]
    · refine ⟨(MvPolynomial.prefixSum (Finsupp.equivFunOnFinite.symm α) : Fin d → ℕ),
        Finset.mem_filter.mpr ⟨mem_cells.mpr ?_, MvPolynomial.monotone_prefixSum _⟩, ?_⟩
      · rw [mem_stronglyStablePartitionBoxEquiv_prefixSum_iff hd hn P]
        exact mem_cells.mp hα
      · rw [equivFunOnFinite_symm_coe, MvPolynomial.prefixDiff_prefixSum]
        rfl
  · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    have hPbot : P.1 = ⊥ := (fitsInBox_zero_iff hd).mp (hn0 ▸ (hasMinBoxSide_iff.mp P.2.1).1)
    have hQbot : (stronglyStablePartitionBoxEquiv hd P).1 = ⊥ :=
      (fitsInBox_zero_iff hd).mp
        (hn0 ▸ (hasMinBoxSide_iff.mp (stronglyStablePartitionBoxEquiv hd P).2.1).1)
    rw [hQbot, hPbot, isTotallySymmetric_bot.orbitCount_eq_card_filter_monotone]
    simp

/-- **Theorem 1 (global bijection)** (`arXiv:2302.02505v2`, Section 5): bijection between all
$d$-dimensional strongly stable partitions and all $d$-dimensional totally symmetric partitions
(for `d > 0`). -/
noncomputable def stronglyStableEquivTotallySymmetric {d : ℕ} (hd : 0 < d) :
    {P : MultidimYoungDiagram d // P.IsStronglyStable} ≃
      {P : MultidimYoungDiagram d // P.IsTotallySymmetric} where
  toFun P :=
    let Q' := stronglyStablePartitionBoxEquiv hd ⟨P.1, ⟨hasMinBoxSide_minBoxSide P.1, P.2⟩⟩
    ⟨Q'.1, Q'.2.2⟩
  invFun Q :=
    let P' := (stronglyStablePartitionBoxEquiv hd).symm
      ⟨Q.1, ⟨hasMinBoxSide_minBoxSide Q.1, Q.2⟩⟩
    ⟨P'.1, P'.2.2⟩
  left_inv P := Subtype.ext <| by
    let P' : StronglyStablePartitionBox d P.1.minBoxSide :=
      ⟨P.1, ⟨hasMinBoxSide_minBoxSide P.1, P.2⟩⟩
    let Q' := stronglyStablePartitionBoxEquiv hd P'
    have hmin : Q'.1.minBoxSide = P.1.minBoxSide := hasMinBoxSide_iff_minBoxSide_eq.mp Q'.2.1
    have hcast : ∀ {m : ℕ} (h : m = P.1.minBoxSide)
        (Q₁ : TotallySymmetricPartitionBox d m)
        (Q₂ : TotallySymmetricPartitionBox d P.1.minBoxSide), Q₁.1 = Q₂.1 →
        ((stronglyStablePartitionBoxEquiv hd).symm Q₁).1 =
          ((stronglyStablePartitionBoxEquiv hd).symm Q₂).1 := by
      intro m h Q₁ Q₂ hval
      subst h
      rw [Subtype.ext hval]
    calc ((stronglyStablePartitionBoxEquiv hd).symm
          ⟨Q'.1, ⟨hasMinBoxSide_minBoxSide Q'.1, Q'.2.2⟩⟩).1
        = ((stronglyStablePartitionBoxEquiv hd).symm Q').1 := hcast hmin _ Q' rfl
      _ = P.1 := congrArg Subtype.val ((stronglyStablePartitionBoxEquiv hd).symm_apply_apply P')
  right_inv Q := Subtype.ext <| by
    let Q' : TotallySymmetricPartitionBox d Q.1.minBoxSide :=
      ⟨Q.1, ⟨hasMinBoxSide_minBoxSide Q.1, Q.2⟩⟩
    let P' := (stronglyStablePartitionBoxEquiv hd).symm Q'
    have hmin : P'.1.minBoxSide = Q.1.minBoxSide := hasMinBoxSide_iff_minBoxSide_eq.mp P'.2.1
    have hcast : ∀ {m : ℕ} (h : m = Q.1.minBoxSide)
        (P₁ : StronglyStablePartitionBox d m) (P₂ : StronglyStablePartitionBox d Q.1.minBoxSide),
        P₁.1 = P₂.1 →
        (stronglyStablePartitionBoxEquiv hd P₁).1 =
          (stronglyStablePartitionBoxEquiv hd P₂).1 := by
      intro m h P₁ P₂ hval
      subst h
      rw [Subtype.ext hval]
    calc (stronglyStablePartitionBoxEquiv hd
          ⟨P'.1, ⟨hasMinBoxSide_minBoxSide P'.1, P'.2.2⟩⟩).1
        = (stronglyStablePartitionBoxEquiv hd P').1 := hcast hmin _ P' rfl
      _ = Q.1 := congrArg Subtype.val ((stronglyStablePartitionBoxEquiv hd).apply_symm_apply Q')

/-- `stronglyStableEquivTotallySymmetric` preserves the minimal bounding-box side length
`minBoxSide` (**Theorem 1**, `arXiv:2302.02505v2`, Section 5). -/
theorem minBoxSide_stronglyStableEquivTotallySymmetric {d : ℕ} (hd : 0 < d)
    (P : {P : MultidimYoungDiagram d // P.IsStronglyStable}) :
    (stronglyStableEquivTotallySymmetric hd P).1.minBoxSide = P.1.minBoxSide :=
  hasMinBoxSide_iff_minBoxSide_eq.mp
    (stronglyStablePartitionBoxEquiv hd ⟨P.1, ⟨hasMinBoxSide_minBoxSide P.1, P.2⟩⟩).2.1

/-- Orbit-to-volume identity for `stronglyStableEquivTotallySymmetric`: the $S_d$-orbit count of
the totally symmetric image equals the volume of the strongly stable partition (**Remark 5.8**,
`arXiv:2302.02505v2`, Section 5). -/
theorem orbitCount_stronglyStableEquivTotallySymmetric {d : ℕ} (hd : 0 < d)
    (P : {P : MultidimYoungDiagram d // P.IsStronglyStable}) :
    (stronglyStableEquivTotallySymmetric hd P).1.orbitCount = P.1.volume :=
  orbitCount_stronglyStablePartitionBoxEquiv hd ⟨P.1, ⟨hasMinBoxSide_minBoxSide P.1, P.2⟩⟩

/-- Box-bounded bijection between strongly stable partitions in `[0, n - 1]^d` and totally
symmetric partitions in `[0, n - 1]^d` (for `d > 0`; **Theorem 1**, `arXiv:2302.02505v2`,
Section 5). -/
noncomputable def boxStronglyStableEquivBoxTotallySymmetric {d n : ℕ} (hd : 0 < d) :
    {P : BoxMultidimDiagram d n // P.1.IsStronglyStable} ≃
      {P : BoxMultidimDiagram d n // P.1.IsTotallySymmetric} where
  toFun P :=
    ⟨⟨(stronglyStableEquivTotallySymmetric hd ⟨P.1.1, P.2⟩).1, by
      rw [fitsInBox_iff_minBoxSide_le, minBoxSide_stronglyStableEquivTotallySymmetric]
      exact fitsInBox_iff_minBoxSide_le.mp P.1.2⟩,
      (stronglyStableEquivTotallySymmetric hd ⟨P.1.1, P.2⟩).2⟩
  invFun Q :=
    ⟨⟨((stronglyStableEquivTotallySymmetric hd).symm ⟨Q.1.1, Q.2⟩).1, by
      rw [fitsInBox_iff_minBoxSide_le,
        ← minBoxSide_stronglyStableEquivTotallySymmetric hd
          ((stronglyStableEquivTotallySymmetric hd).symm ⟨Q.1.1, Q.2⟩)]
      have hrt : (stronglyStableEquivTotallySymmetric hd
          ((stronglyStableEquivTotallySymmetric hd).symm ⟨Q.1.1, Q.2⟩)).1 = Q.1.1 :=
        congrArg Subtype.val
          ((stronglyStableEquivTotallySymmetric hd).apply_symm_apply ⟨Q.1.1, Q.2⟩)
      rw [hrt]
      exact fitsInBox_iff_minBoxSide_le.mp Q.1.2⟩,
      ((stronglyStableEquivTotallySymmetric hd).symm ⟨Q.1.1, Q.2⟩).2⟩
  left_inv P := Subtype.ext (Subtype.ext <| by
    dsimp only
    exact congrArg Subtype.val
      ((stronglyStableEquivTotallySymmetric hd).symm_apply_apply ⟨P.1.1, P.2⟩))
  right_inv Q := Subtype.ext (Subtype.ext <| by
    dsimp only
    exact congrArg Subtype.val
      ((stronglyStableEquivTotallySymmetric hd).apply_symm_apply ⟨Q.1.1, Q.2⟩))

/-- Orbit-to-volume identity for `boxStronglyStableEquivBoxTotallySymmetric` (**Remark 5.8**,
`arXiv:2302.02505v2`, Section 5). -/
theorem orbitCount_boxStronglyStableEquivBoxTotallySymmetric {d n : ℕ} (hd : 0 < d)
    (P : {P : BoxMultidimDiagram d n // P.1.IsStronglyStable}) :
    (boxStronglyStableEquivBoxTotallySymmetric hd P).1.1.orbitCount = P.1.1.volume :=
  orbitCount_stronglyStableEquivTotallySymmetric hd ⟨P.1.1, P.2⟩

end PartitionBijections

end Papers.arxiv_2302_02505
