module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Bouquet, Andrés R. Vindas-Meléndez,
   "Combinatorial Results on Barcode Lattices", arXiv:2312.08705,
   https://arxiv.org/abs/2312.08705, DOI: https://doi.org/10.1007/s11083-024-09670-0. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.CoxeterPoset.WeakLattice
public import Mathlib.Order.Sigma

/-!
# Symmetric-Group Weak-Order Inversions, Block Indexing, and Top Permutation `β`

This module provides reusable permutation-level foundations for the combinatorial barcode lattice
`BL(m)`:

1. **Weak-order inversions in `S_M`**: characterization of
   `(TauCeti.permCoxeterSystem M).leftInversions σ` as the transpositions `Equiv.swap x y` with
   `x < y` and `σ.symm y < σ.symm x`, yielding an explicit inversion-inclusion criterion for
   `RightWeakLE`.
2. **Lexicographic block indexing**: `finSigmaFinOrderIso m`, upgrading `finSigmaFinEquiv` to an
   order isomorphism `(Σₗ i : Fin n, Fin (m i)) ≃o Fin (∑ i, m i)`, together with
   `val_finSigmaFinEquiv_eq_sum_Iio`, the block-label projection `blockLabel m`, and fiber
   cardinality `card_filter_blockLabel`.
3. **Word first occurrences**: `wordFirstOcc` (earliest position of each label in a word) and
   `wordFirstOcc_blockLabel` on `blockLabel m`.
4. **Block/first-occurrence monotonicity and `betaPerm`**: `BlockMono`, `FirstOccMono`, the top
   permutation `betaPerm m hm`, and `rightWeakLE_betaPerm_iff` characterizing the principal order
   ideal `[1, β]` in `S_M`.

## Main declarations

* `Papers.arxiv_2312_08705.isReflection_permCoxeterSystem_iff`,
  `Papers.arxiv_2312_08705.mem_leftInversions_permCoxeterSystem_iff`,
  `Papers.arxiv_2312_08705.mem_leftInversions_permCoxeterSystem_exists_iff`,
  `Papers.arxiv_2312_08705.rightWeakLE_permCoxeterSystem_iff`: reflection and right weak order
  characterizations in `TauCeti.permCoxeterSystem M`.
* `Papers.arxiv_2312_08705.totalLen`,
  `Papers.arxiv_2312_08705.val_finSigmaFinEquiv_eq_sum_Iio`,
  `Papers.arxiv_2312_08705.finSigmaFinOrderIso`, `Papers.arxiv_2312_08705.blockLabel`:
  lexicographic block indexing of `Fin (∑ i, m i)`.
* `Papers.arxiv_2312_08705.wordFirstOcc`,
  `Papers.arxiv_2312_08705.exists_mem_of_card_eq`,
  `Papers.arxiv_2312_08705.wordFirstOcc_blockLabel`: first-occurrence positions in finite
  words.
* `Papers.arxiv_2312_08705.BlockMono`, `Papers.arxiv_2312_08705.FirstOccMono`,
  `Papers.arxiv_2312_08705.betaPos`, `Papers.arxiv_2312_08705.betaPerm`,
  `Papers.arxiv_2312_08705.rightWeakLE_betaPerm_iff`: block/first-occurrence monotonicity and
  the top permutation `β`.

## Source correspondence

`main.tex` (Section 2, lines 185–191, 268–271; Section 3,
lines 287–309): inversion-set formulation of weak Bruhat order on `S_M`, block indexing
`Mᵢ + j ↦ (i + 1)ⱼ`, and the principal ideal generator `β`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_08705

/-! ### Left inversions and right weak order in the symmetric group -/

section PermWeakOrder

open TauCeti TauCeti.BraidGroup

private lemma mul_swap_mul_inv {α : Type*} [DecidableEq α] (w : Equiv.Perm α) (a b : α) :
    w * Equiv.swap a b * w⁻¹ = Equiv.swap (w a) (w b) := by
  ext z
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.swap_apply_def]
  rw [apply_ite w, apply_ite w, w.apply_symm_apply]
  simp_rw [w.symm_apply_eq]

private lemma permCoxeterSystem_isReflection_swap {M : ℕ} {x y : Fin M} (hxy : x < y) :
    (permCoxeterSystem M).IsReflection (Equiv.swap x y) := by
  let i : Fin (M - 1) := ⟨0, by omega⟩
  obtain ⟨w, -, hwx, hwy⟩ :=
    exists_pair_perm_fixed (s := (∅ : Set (Fin M))) (strand_ne_strandSucc i) hxy.ne
      (Set.notMem_empty _) (Set.notMem_empty _) (Set.notMem_empty _) (Set.notMem_empty _)
  exact ⟨w, i, by rw [permCoxeterSystem_simple, transposition_eq_swap, mul_swap_mul_inv, hwx, hwy]⟩

/-- Every reflection of `TauCeti.permCoxeterSystem M` is a transposition `Equiv.swap x y` with
`x < y`, and conversely. -/
theorem isReflection_permCoxeterSystem_iff {M : ℕ} {t : Equiv.Perm (Fin M)} :
    (permCoxeterSystem M).IsReflection t ↔ ∃ x y : Fin M, x < y ∧ t = Equiv.swap x y := by
  refine ⟨?_, fun ⟨x, y, hxy, h⟩ ↦ h ▸ permCoxeterSystem_isReflection_swap hxy⟩
  rintro ⟨w, i, rfl⟩
  rw [permCoxeterSystem_simple, transposition_eq_swap, mul_swap_mul_inv]
  rcases lt_trichotomy (w (strand i)) (w (strandSucc i)) with h | heq | h
  · exact ⟨w (strand i), w (strandSucc i), h, rfl⟩
  · exact absurd (w.injective heq) (strand_ne_strandSucc i)
  · exact ⟨w (strandSucc i), w (strand i), h, Equiv.swap_comm _ _⟩

private lemma length_swap_mul_lt_of_lt {M : ℕ} (σ : Equiv.Perm (Fin M)) {x y : Fin M}
    (hxy : x < y) (hσ : σ.symm y < σ.symm x) :
    (permCoxeterSystem M).length (Equiv.swap x y * σ) < (permCoxeterSystem M).length σ := by
  have hlt := Finset.card_inversions_comp_swap_lt (Finset.mem_inversions.mpr
    ⟨Finset.mem_univ x, Finset.mem_univ y, hxy, hσ⟩)
  rw [Finset.inversions_univ, Finset.inversions_univ] at hlt
  have hcomp : (⇑σ.symm ∘ ⇑(Equiv.swap x y) : Fin M → Fin M) = ⇑((Equiv.swap x y * σ)⁻¹) := by
    ext z; simp [Equiv.Perm.inv_def]
  have hinv_eq : (σ.symm : Equiv.Perm (Fin M)) = σ⁻¹ := rfl
  rw [hcomp, ← permCoxeterSystem_length_eq_card_inversion, hinv_eq,
    ← permCoxeterSystem_length_eq_card_inversion, (permCoxeterSystem M).length_inv,
    (permCoxeterSystem M).length_inv] at hlt
  exact hlt

/-- For `x < y`, the transposition `Equiv.swap x y` is a left inversion of `σ` in
`TauCeti.permCoxeterSystem M` if and only if `σ.symm y < σ.symm x` (meaning `y` precedes `x` in
the one-line notation of `σ`). -/
theorem mem_leftInversions_permCoxeterSystem_iff {M : ℕ} (σ : Equiv.Perm (Fin M))
    {x y : Fin M} (hxy : x < y) :
    Equiv.swap x y ∈ (permCoxeterSystem M).leftInversions σ ↔ σ.symm y < σ.symm x := by
  rw [(permCoxeterSystem M).mem_leftInversions, CoxeterSystem.IsLeftInversion]
  refine ⟨fun ⟨_, hlen⟩ ↦ ?_, fun hσ ↦ ⟨permCoxeterSystem_isReflection_swap hxy,
    length_swap_mul_lt_of_lt σ hxy hσ⟩⟩
  by_contra hnot
  have hlt : σ.symm x < σ.symm y := lt_of_le_of_ne (not_lt.mp hnot) (σ.symm.injective.ne hxy.ne)
  have hsymm : (Equiv.swap x y * σ).symm = σ.symm * Equiv.swap x y := by
    rw [← Equiv.Perm.inv_def, mul_inv_rev]; simp only [Equiv.Perm.inv_def, Equiv.symm_swap]
  have hlen' := length_swap_mul_lt_of_lt (Equiv.swap x y * σ) hxy (by rw [hsymm]; simpa using hlt)
  rw [← mul_assoc, Equiv.swap_mul_self, one_mul] at hlen'
  omega

/-- Membership in `(TauCeti.permCoxeterSystem M).leftInversions σ` characterizes `leftInversions σ`
as the set of transpositions `Equiv.swap x y` with `x < y` and `σ.symm y < σ.symm x`. -/
theorem mem_leftInversions_permCoxeterSystem_exists_iff {M : ℕ} (σ t : Equiv.Perm (Fin M)) :
    t ∈ (permCoxeterSystem M).leftInversions σ ↔
      ∃ x y : Fin M, x < y ∧ σ.symm y < σ.symm x ∧ t = Equiv.swap x y := by
  refine ⟨fun ht ↦ ?_, fun ⟨x, y, hxy, hσ, ht⟩ ↦
    ht ▸ (mem_leftInversions_permCoxeterSystem_iff σ hxy).mpr hσ⟩
  obtain ⟨x, y, hxy, rfl⟩ := isReflection_permCoxeterSystem_iff.mp
    ((permCoxeterSystem M).isReflection_of_mem_leftInversions ht)
  exact ⟨x, y, hxy, (mem_leftInversions_permCoxeterSystem_iff σ hxy).mp ht, rfl⟩

/-- Right weak order on `Equiv.Perm (Fin M)` is equivalent to inclusion of value-inversion pairs
`{(x, y) | x < y ∧ σ.symm y < σ.symm x}`. -/
theorem rightWeakLE_permCoxeterSystem_iff {M : ℕ} {σ τ : Equiv.Perm (Fin M)} :
    (permCoxeterSystem M).RightWeakLE σ τ ↔
      ∀ ⦃x y : Fin M⦄, x < y → σ.symm y < σ.symm x → τ.symm y < τ.symm x := by
  rw [(permCoxeterSystem M).rightWeakLE_iff_leftInversions_subset]
  refine ⟨fun hsub x y hxy hσ ↦ (mem_leftInversions_permCoxeterSystem_iff τ hxy).mp
      (hsub ((mem_leftInversions_permCoxeterSystem_iff σ hxy).mpr hσ)), fun himp t ht ↦ ?_⟩
  obtain ⟨x, y, hxy, hσ, rfl⟩ := (mem_leftInversions_permCoxeterSystem_exists_iff σ t).mp ht
  exact (mem_leftInversions_permCoxeterSystem_iff τ hxy).mpr (himp hxy hσ)

end PermWeakOrder

/-! ### Lexicographic block indexing -/

section BlockIndexing

/-- Total word length `∑ i : Fin n, m i` associated with multiplicity tuple `m`. -/
abbrev totalLen {n : ℕ} (m : Fin n → ℕ) : ℕ := ∑ i : Fin n, m i

private lemma sum_fin_castLE_eq_sum_Iio {n : ℕ} (m : Fin n → ℕ) (i : Fin n) :
    ∑ k : Fin i, m (Fin.castLE i.2.le k) = ∑ k ∈ Finset.Iio i, m k := by
  refine Finset.sum_bij (fun (k : Fin i) _ ↦ Fin.castLE i.2.le k)
    (fun k _ ↦ Finset.mem_Iio.mpr (Fin.lt_def.mpr k.2))
    (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (fun b hb ↦ ⟨⟨b.1, Fin.lt_def.mp (Finset.mem_Iio.mp hb)⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

/-- Value of `finSigmaFinEquiv ⟨i, j⟩` as the prefix sum `∑ k ∈ Finset.Iio i, m k` plus `j`. -/
theorem val_finSigmaFinEquiv_eq_sum_Iio {n : ℕ} (m : Fin n → ℕ) (p : Σ i : Fin n, Fin (m i)) :
    (finSigmaFinEquiv p : ℕ) = ∑ k ∈ Finset.Iio p.1, m k + p.2 := by
  rw [finSigmaFinEquiv_apply, sum_fin_castLE_eq_sum_Iio]

/-- Strict monotonicity of `finSigmaFinEquiv` with respect to the lexicographic order on
`Σₗ i : Fin n, Fin (m i)`. -/
theorem finSigmaFinEquiv_strictMono {n : ℕ} (m : Fin n → ℕ) :
    StrictMono (fun p : Σₗ i : Fin n, Fin (m i) ↦ finSigmaFinEquiv (ofLex p)) := by
  intro p q hpq
  induction p using Lex.rec with
  | _ p =>
    induction q using Lex.rec with
    | _ q =>
      rcases p with ⟨i₁, j₁⟩; rcases q with ⟨i₂, j₂⟩
      cases hpq with
      | left _ _ hi =>
        dsimp only [ofLex_toLex]
        rw [Fin.lt_def, val_finSigmaFinEquiv_eq_sum_Iio, val_finSigmaFinEquiv_eq_sum_Iio]
        dsimp only
        have hsub : insert i₁ (Finset.Iio i₁) ⊆ Finset.Iio i₂ := fun k hk ↦ by
          rcases Finset.mem_insert.mp hk with rfl | hk'
          · exact Finset.mem_Iio.mpr hi
          · exact Finset.mem_Iio.mpr ((Finset.mem_Iio.mp hk').trans hi)
        have hsum : ∑ k ∈ Finset.Iio i₁, m k + m i₁ ≤ ∑ k ∈ Finset.Iio i₂, m k := by
          rw [add_comm (∑ k ∈ Finset.Iio i₁, m k), ← Finset.sum_insert Finset.notMem_Iio_self]
          exact Finset.sum_le_sum_of_subset hsub
        have hj₁ : (j₁ : ℕ) < m i₁ := j₁.2
        exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj₁ _) hsum)
          (Nat.le_add_right _ _)
      | right _ _ hj =>
        dsimp only [ofLex_toLex]
        rw [Fin.lt_def, val_finSigmaFinEquiv_eq_sum_Iio, val_finSigmaFinEquiv_eq_sum_Iio]
        dsimp only; simp only [Fin.lt_def] at hj; omega

/-- Order isomorphism between the lexicographic sigma type `Σₗ i : Fin n, Fin (m i)` and
`Fin (∑ i : Fin n, m i)` induced by `finSigmaFinEquiv`. -/
def finSigmaFinOrderIso {n : ℕ} (m : Fin n → ℕ) :
    (Σₗ i : Fin n, Fin (m i)) ≃o Fin (∑ i : Fin n, m i) :=
  (finSigmaFinEquiv_strictMono m).orderIsoOfRightInverse _
    (fun k ↦ toLex (finSigmaFinEquiv.symm k)) (fun k ↦ by simp)

/-- Forward evaluation of `finSigmaFinOrderIso`. -/
@[simp, grind =]
theorem finSigmaFinOrderIso_apply {n : ℕ} (m : Fin n → ℕ) (p : Σₗ i : Fin n, Fin (m i)) :
    finSigmaFinOrderIso m p = finSigmaFinEquiv (ofLex p) := (rfl)

/-- Inverse evaluation of `finSigmaFinOrderIso`. -/
@[simp, grind =]
theorem finSigmaFinOrderIso_symm_apply {n : ℕ} (m : Fin n → ℕ) (k : Fin (∑ i : Fin n, m i)) :
    (finSigmaFinOrderIso m).symm k = toLex (finSigmaFinEquiv.symm k) := (rfl)

/-- Strict comparison under `finSigmaFinEquiv` matches lexicographic order on `Σₗ`. -/
theorem finSigmaFinEquiv_lt_iff {n : ℕ} {m : Fin n → ℕ} {p q : Σ i : Fin n, Fin (m i)} :
    finSigmaFinEquiv p < finSigmaFinEquiv q ↔ toLex p < toLex q :=
  (finSigmaFinOrderIso m).lt_iff_lt (x := toLex p) (y := toLex q)

/-- Weak comparison under `finSigmaFinEquiv` matches lexicographic order on `Σₗ`. -/
theorem finSigmaFinEquiv_le_iff {n : ℕ} {m : Fin n → ℕ} {p q : Σ i : Fin n, Fin (m i)} :
    finSigmaFinEquiv p ≤ finSigmaFinEquiv q ↔ toLex p ≤ toLex q :=
  (finSigmaFinOrderIso m).le_iff_le (x := toLex p) (y := toLex q)

/-- Entries from a smaller block precede entries from a larger block under `finSigmaFinEquiv`. -/
theorem finSigmaFinEquiv_mk_lt_mk_of_lt {n : ℕ} {m : Fin n → ℕ} {i₁ i₂ : Fin n} (hi : i₁ < i₂)
    (j₁ : Fin (m i₁)) (j₂ : Fin (m i₂)) :
    finSigmaFinEquiv ⟨i₁, j₁⟩ < finSigmaFinEquiv ⟨i₂, j₂⟩ :=
  finSigmaFinEquiv_lt_iff.mpr (Sigma.Lex.lt_def.mpr (Or.inl hi))

/-- Within a single block, `finSigmaFinEquiv` preserves strict order on the block index. -/
@[simp]
theorem finSigmaFinEquiv_mk_lt_mk_same {n : ℕ} {m : Fin n → ℕ} (i : Fin n) {j₁ j₂ : Fin (m i)} :
    finSigmaFinEquiv ⟨i, j₁⟩ < finSigmaFinEquiv ⟨i, j₂⟩ ↔ j₁ < j₂ := by
  simp only [Fin.lt_def, val_finSigmaFinEquiv_eq_sum_Iio]; omega

/-- Within a single block, `finSigmaFinEquiv` preserves weak order on the block index. -/
@[simp]
theorem finSigmaFinEquiv_mk_le_mk_same {n : ℕ} {m : Fin n → ℕ} (i : Fin n) {j₁ j₂ : Fin (m i)} :
    finSigmaFinEquiv ⟨i, j₁⟩ ≤ finSigmaFinEquiv ⟨i, j₂⟩ ↔ j₁ ≤ j₂ := by
  simp only [Fin.le_def, val_finSigmaFinEquiv_eq_sum_Iio]; omega

/-- Evaluating the second coordinate of `finSigmaFinEquiv.symm (finSigmaFinEquiv p)` as `ℕ`. -/
@[simp]
theorem val_snd_finSigmaFinEquiv_symm {n : ℕ} {m : Fin n → ℕ} (p : Σ i : Fin n, Fin (m i)) :
    ((finSigmaFinEquiv.symm (finSigmaFinEquiv p)).2 : ℕ) = p.2 :=
  congrArg (fun x : Σ i, Fin (m i) ↦ (x.2 : ℕ)) (Equiv.symm_apply_apply finSigmaFinEquiv p)

/-- Block label `i : Fin n` corresponding to position `k : Fin (∑ i, m i)` under
`finSigmaFinEquiv.symm`. -/
def blockLabel {n : ℕ} (m : Fin n → ℕ) (k : Fin (∑ i : Fin n, m i)) : Fin n :=
  (finSigmaFinEquiv.symm k).1

/-- Definitional unfolding of `blockLabel`. -/
theorem blockLabel_def {n : ℕ} (m : Fin n → ℕ) (k : Fin (∑ i : Fin n, m i)) :
    blockLabel m k = (finSigmaFinEquiv.symm k).1 := (rfl)

/-- Evaluating `blockLabel` on `finSigmaFinEquiv ⟨i, j⟩` returns `i`. -/
@[simp, grind =]
theorem blockLabel_finSigmaFinEquiv {n : ℕ} (m : Fin n → ℕ) (i : Fin n) (j : Fin (m i)) :
    blockLabel m (finSigmaFinEquiv ⟨i, j⟩) = i := by simp [blockLabel]

/-- `blockLabel m` is monotone from `Fin (∑ i, m i)` to `Fin n`. -/
theorem blockLabel_monotone {n : ℕ} (m : Fin n → ℕ) : Monotone (blockLabel m) := by
  intro k₁ k₂ hk
  have hlex : toLex (finSigmaFinEquiv.symm k₁) ≤ toLex (finSigmaFinEquiv.symm k₂) :=
    (finSigmaFinOrderIso m).symm.monotone hk
  rw [Sigma.Lex.le_def] at hlex
  rcases hlex with hlt | ⟨heq, _⟩ <;> exact le_of_lt_or_eq (by aesop)

/-- Each block `i : Fin n` has cardinality `m i` in `Fin (∑ i, m i)`. -/
theorem card_filter_blockLabel {n : ℕ} (m : Fin n → ℕ) (i : Fin n) :
    (Finset.univ.filter fun k : Fin (∑ r, m r) ↦ blockLabel m k = i).card = m i := by
  rw [← Fintype.card_fin (m i)]
  refine Finset.card_bij (fun k hk ↦ Fin.cast (by
      rw [← blockLabel_def, (Finset.mem_filter.mp hk).2]) (finSigmaFinEquiv.symm k).2)
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
  · intro k₁ hk₁ k₂ hk₂ h
    have hfst : (finSigmaFinEquiv.symm k₁).1 = (finSigmaFinEquiv.symm k₂).1 :=
      ((Finset.mem_filter.mp hk₁).2).trans ((Finset.mem_filter.mp hk₂).2).symm
    exact finSigmaFinEquiv.symm.injective
      (Sigma.ext hfst ((Fin.heq_ext_iff (by rw [hfst])).mpr (congrArg Fin.val h)))
  · intro j _
    exact ⟨finSigmaFinEquiv ⟨i, j⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩,
      Fin.ext (val_snd_finSigmaFinEquiv_symm ⟨i, j⟩)⟩

end BlockIndexing

/-! ### First occurrence positions in finite words -/

section WordFirstOcc

/-- Minimum position in `Fin M` at which label `i : Fin n` appears in word `w`. -/
def wordFirstOcc {n M : ℕ} (w : Fin M → Fin n) (hw : ∀ i : Fin n, ∃ p : Fin M, w p = i)
    (i : Fin n) : Fin M :=
  (Finset.univ.filter fun p : Fin M ↦ w p = i).min'
    (let ⟨p, hp⟩ := hw i; ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩⟩)

/-- Definitional unfolding of `wordFirstOcc`. -/
theorem wordFirstOcc_def {n M : ℕ} (w : Fin M → Fin n) (hw : ∀ i : Fin n, ∃ p : Fin M, w p = i)
    (i : Fin n) :
    wordFirstOcc w hw i = (Finset.univ.filter fun p : Fin M ↦ w p = i).min'
      (let ⟨p, hp⟩ := hw i; ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩⟩) := (rfl)

/-- The word value at `wordFirstOcc w hw i` is `i`. -/
theorem word_wordFirstOcc {n M : ℕ} (w : Fin M → Fin n) (hw : ∀ i : Fin n, ∃ p : Fin M, w p = i)
    (i : Fin n) : w (wordFirstOcc w hw i) = i := by
  dsimp [wordFirstOcc]
  exact (Finset.mem_filter.mp (Finset.min'_mem (Finset.univ.filter fun p : Fin M ↦ w p = i) _)).2

/-- Any occurrence of `i` in `w` lies at or after `wordFirstOcc w hw i`. -/
theorem wordFirstOcc_le {n M : ℕ} (w : Fin M → Fin n) (hw : ∀ i : Fin n, ∃ p : Fin M, w p = i)
    {p : Fin M} {i : Fin n} (hp : w p = i) : wordFirstOcc w hw i ≤ p :=
  Finset.min'_le _ p (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩)

/-- Characterization of `wordFirstOcc w hw i = p` as the earliest position with value `i`. -/
theorem wordFirstOcc_eq_iff {n M : ℕ} (w : Fin M → Fin n) (hw : ∀ i : Fin n, ∃ p : Fin M, w p = i)
    {p : Fin M} {i : Fin n} : wordFirstOcc w hw i = p ↔ w p = i ∧ ∀ q < p, w q ≠ i :=
  ⟨fun h ↦ h ▸ ⟨word_wordFirstOcc w hw i, fun _ hq hqw ↦ (wordFirstOcc_le w hw hqw).not_gt hq⟩,
    fun ⟨hp, hmin⟩ ↦ le_antisymm (wordFirstOcc_le w hw hp)
      (not_lt.mp fun hlt ↦ hmin _ hlt (word_wordFirstOcc w hw i))⟩

/-- Equivalence between `wordFirstOcc` monotonicity and earlier occurrences before later labels. -/
theorem wordFirstOcc_lt_iff {n M : ℕ} (w : Fin M → Fin n) (hw : ∀ i : Fin n, ∃ p : Fin M, w p = i)
    (i₁ i₂ : Fin n) :
    wordFirstOcc w hw i₁ < wordFirstOcc w hw i₂ ↔ ∀ p : Fin M, w p = i₂ → ∃ q < p, w q = i₁ := by
  refine ⟨fun hlt p hp ↦ ⟨wordFirstOcc w hw i₁, hlt.trans_le (wordFirstOcc_le w hw hp),
      word_wordFirstOcc w hw i₁⟩, fun h ↦ ?_⟩
  obtain ⟨q, hq, hqw⟩ := h (wordFirstOcc w hw i₂) (word_wordFirstOcc w hw i₂)
  exact (wordFirstOcc_le w hw hqw).trans_lt hq

/-- Proof that every label `i` occurs in a word with positive fiber counts `m i`. -/
theorem exists_mem_of_card_eq {n : ℕ} {m : Fin n → ℕ} (hm : ∀ i, 0 < m i)
    {w : Fin (∑ i, m i) → Fin n} (hc : ∀ i : Fin n, (Finset.univ.filter fun p ↦ w p = i).card = m i)
    (i : Fin n) : ∃ p : Fin (∑ i, m i), w p = i := by
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (by rw [hc i]; exact hm i)
  exact ⟨p, (Finset.mem_filter.mp hp).2⟩

/-- On the canonical sorted word `blockLabel m`, the first occurrence of `i` is
`finSigmaFinEquiv ⟨i, ⟨0, hm i⟩⟩`. -/
theorem wordFirstOcc_blockLabel {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 0 < m i) (i : Fin n) :
    wordFirstOcc (blockLabel m) (exists_mem_of_card_eq hm (card_filter_blockLabel m)) i =
      finSigmaFinEquiv ⟨i, ⟨0, hm i⟩⟩ := by
  refine (wordFirstOcc_eq_iff (blockLabel m) _).mpr ⟨by simp, fun q hq hql ↦ ?_⟩
  have hle : (finSigmaFinEquiv ⟨i, ⟨0, hm i⟩⟩ : ℕ) ≤ (q : ℕ) := by
    conv_rhs => rw [← finSigmaFinEquiv.apply_symm_apply q]
    rcases hp : finSigmaFinEquiv.symm q with ⟨a, b⟩
    have hblk : a = i := by rw [blockLabel_def, hp] at hql; exact hql
    subst hblk; rw [val_finSigmaFinEquiv_eq_sum_Iio, val_finSigmaFinEquiv_eq_sum_Iio]
    exact Nat.add_le_add_left (Nat.zero_le _) _
  exact (Fin.le_def.mpr hle).not_gt hq

end WordFirstOcc

/-! ### Block monotonicity, first-occurrence monotonicity, and top permutation `β` -/

section BetaPerm

/-- A permutation `σ` of `Fin (∑ i, m i)` is block-monotone if elements within each block appear
in increasing order in the one-line notation of `σ`. -/
def BlockMono {n : ℕ} (m : Fin n → ℕ) (σ : Equiv.Perm (Fin (∑ i, m i))) : Prop :=
  ∀ ⦃i : Fin n⦄ ⦃j₁ j₂ : Fin (m i)⦄, j₁ < j₂ →
    σ.symm (finSigmaFinEquiv ⟨i, j₁⟩) < σ.symm (finSigmaFinEquiv ⟨i, j₂⟩)

/-- Definitional unfolding of `BlockMono`. -/
theorem blockMono_def {n : ℕ} (m : Fin n → ℕ) (σ : Equiv.Perm (Fin (∑ i, m i))) :
    BlockMono m σ = (∀ ⦃i : Fin n⦄ ⦃j₁ j₂ : Fin (m i)⦄, j₁ < j₂ →
      σ.symm (finSigmaFinEquiv ⟨i, j₁⟩) < σ.symm (finSigmaFinEquiv ⟨i, j₂⟩)) := (rfl)

/-- Equivalent `blockLabel`-based characterization of `BlockMono`. -/
theorem blockMono_iff_blockLabel {n : ℕ} (m : Fin n → ℕ) (σ : Equiv.Perm (Fin (∑ i, m i))) :
    BlockMono m σ ↔
      ∀ ⦃x y : Fin (∑ i, m i)⦄, blockLabel m x = blockLabel m y → x < y → σ.symm x < σ.symm y := by
  refine ⟨fun hb x y hblk hxy ↦ ?_, fun hlbl i j₁ j₂ hj ↦
    hlbl (by simp) ((finSigmaFinEquiv_mk_lt_mk_same i).mpr hj)⟩
  rcases hx : finSigmaFinEquiv.symm x with ⟨i₁, j₁⟩
  rcases hy : finSigmaFinEquiv.symm y with ⟨i₂, j₂⟩
  have hi : i₁ = i₂ := by
    rw [blockLabel_def, hx] at hblk; rw [blockLabel_def, hy] at hblk; exact hblk
  subst hi
  have hx' : x = finSigmaFinEquiv ⟨i₁, j₁⟩ := by
    simpa [hx] using (finSigmaFinEquiv.apply_symm_apply x).symm
  have hy' : y = finSigmaFinEquiv ⟨i₁, j₂⟩ := by
    simpa [hy] using (finSigmaFinEquiv.apply_symm_apply y).symm
  rw [hx', hy'] at hxy ⊢; exact hb ((finSigmaFinEquiv_mk_lt_mk_same i₁).mp hxy)

/-- A permutation `σ` of `Fin (∑ i, m i)` is first-occurrence monotone if the first entry of
block `i₁` precedes the first entry of block `i₂` whenever `i₁ < i₂`. -/
def FirstOccMono {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 0 < m i)
    (σ : Equiv.Perm (Fin (∑ i, m i))) : Prop :=
  ∀ ⦃i₁ i₂ : Fin n⦄, i₁ < i₂ →
    σ.symm (finSigmaFinEquiv ⟨i₁, ⟨0, hm i₁⟩⟩) < σ.symm (finSigmaFinEquiv ⟨i₂, ⟨0, hm i₂⟩⟩)

/-- Definitional unfolding of `FirstOccMono`. -/
theorem firstOccMono_def {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 0 < m i)
    (σ : Equiv.Perm (Fin (∑ i, m i))) :
    FirstOccMono m hm σ = (∀ ⦃i₁ i₂ : Fin n⦄, i₁ < i₂ →
      σ.symm (finSigmaFinEquiv ⟨i₁, ⟨0, hm i₁⟩⟩) < σ.symm (finSigmaFinEquiv ⟨i₂, ⟨0, hm i₂⟩⟩)) :=
  (rfl)

private lemma betaPosVal_lt {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 0 < m i)
    (p : Σ i : Fin n, Fin (m i)) :
    (if p.2.1 = 0 then p.1.1 else n + ∑ k ∈ Finset.Ioi p.1, (m k - 1) + (p.2.1 - 1)) <
      ∑ i : Fin n, m i := by
  rcases p with ⟨i, j⟩; dsimp only; split_ifs with hj
  · calc i.1 < n := i.2
      _ = ∑ _k : Fin n, 1 := by simp
      _ ≤ ∑ k : Fin n, m k := Finset.sum_le_sum fun k _ ↦ hm k
  · have hjlt : j.1 - 1 < m i - 1 := by have := j.2; omega
    have hici : ∑ k ∈ Finset.Ioi i, (m k - 1) + (m i - 1) = ∑ k ∈ Finset.Ici i, (m k - 1) := by
      rw [← Finset.insert_Ioi, Finset.sum_insert (f := fun k ↦ m k - 1) Finset.notMem_Ioi_self,
        add_comm]
    have hle : ∑ k ∈ Finset.Ici i, (m k - 1) ≤ ∑ k : Fin n, (m k - 1) :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    have hsum : (∑ _k : Fin n, 1) + ∑ k : Fin n, (m k - 1) = ∑ k : Fin n, m k := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by have hk := hm k; omega
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hsum
    omega

/-- Position `Fin (∑ i, m i)` of entry `⟨i, j⟩` in the one-line notation of `betaPerm m hm`. -/
def betaPos {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 0 < m i) (p : Σ i : Fin n, Fin (m i)) :
    Fin (∑ i : Fin n, m i) :=
  ⟨if p.2.1 = 0 then p.1.1 else n + ∑ k ∈ Finset.Ioi p.1, (m k - 1) + (p.2.1 - 1),
    by exact betaPosVal_lt m hm p⟩

/-- Numeric value of `betaPos m hm p`. -/
theorem betaPos_val {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 0 < m i) (p : Σ i : Fin n, Fin (m i)) :
    (betaPos m hm p : ℕ) =
      if p.2.1 = 0 then p.1.1 else n + ∑ k ∈ Finset.Ioi p.1, (m k - 1) + (p.2.1 - 1) := (rfl)

private lemma betaPos_rel_of_lex_lt {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 0 < m i)
    {p q : Σ i : Fin n, Fin (m i)} (hpq : toLex p < toLex q) :
    (p.1 < q.1 ∧ 0 < p.2.1 → betaPos m hm q < betaPos m hm p) ∧
    (¬ (p.1 < q.1 ∧ 0 < p.2.1) → betaPos m hm p < betaPos m hm q) := by
  rcases p with ⟨i₁, j₁⟩; rcases q with ⟨i₂, j₂⟩
  cases hpq with
  | left _ _ hi =>
    dsimp only; rcases Nat.eq_zero_or_pos j₁.1 with hj1 | hj1
    · refine ⟨fun h ↦ False.elim (by omega), fun _ ↦ ?_⟩
      simp only [Fin.lt_def, betaPos_val, hj1, ↓reduceIte]
      split_ifs <;> [exact Fin.lt_def.mp hi; exact lt_of_lt_of_le i₁.2 (by omega)]
    · refine ⟨fun _ ↦ ?_, fun h ↦ False.elim (h ⟨hi, hj1⟩)⟩
      simp only [Fin.lt_def, betaPos_val, hj1.ne', ↓reduceIte]; split_ifs
      · exact lt_of_lt_of_le i₂.2 (by omega)
      · have hsub : insert i₂ (Finset.Ioi i₂) ⊆ Finset.Ioi i₁ := fun k hk ↦ by
          rcases Finset.mem_insert.mp hk with rfl | hk'
          · exact Finset.mem_Ioi.mpr hi
          · exact Finset.mem_Ioi.mpr (hi.trans (Finset.mem_Ioi.mp hk'))
        have hsum : (m i₂ - 1) + ∑ k ∈ Finset.Ioi i₂, (m k - 1) ≤
            ∑ k ∈ Finset.Ioi i₁, (m k - 1) := by
          rw [← Finset.sum_insert (f := fun k ↦ m k - 1) Finset.notMem_Ioi_self]
          exact Finset.sum_le_sum_of_subset hsub
        have hj2' : j₂.1 - 1 < m i₂ - 1 := by have := j₂.2; omega
        omega
  | right _ _ hj =>
    refine ⟨fun h ↦ False.elim (lt_irrefl _ h.1), fun _ ↦ ?_⟩
    simp only [Fin.lt_def, betaPos_val] at *; split_ifs <;> omega

private lemma betaPos_injective {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 0 < m i) :
    Function.Injective (betaPos m hm) := by
  intro p q h; by_contra hne
  rcases lt_trichotomy (toLex p) (toLex q) with hlt | heq | hgt
  · have hc := betaPos_rel_of_lex_lt m hm hlt
    by_cases hcond : p.1 < q.1 ∧ 0 < p.2.1 <;> [exact (hc.1 hcond).ne' h; exact (hc.2 hcond).ne h]
  · exact hne (toLex.injective heq)
  · have hc := betaPos_rel_of_lex_lt m hm hgt
    by_cases hcond : q.1 < p.1 ∧ 0 < q.2.1 <;> [exact (hc.1 hcond).ne h; exact (hc.2 hcond).ne' h]

/-- The top permutation `β ∈ S_M` generating `BL(m)` as a principal ideal in the right weak
order: it reads `1₁, …, n₁` first, then `n₂ … n_{mₙ}`, down to `1₂ … 1_{m₁}`. -/
noncomputable def betaPerm {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 0 < m i) :
    Equiv.Perm (Fin (∑ i : Fin n, m i)) :=
  (finSigmaFinEquiv.symm.trans (Equiv.ofBijective (betaPos m hm)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨by exact betaPos_injective m hm, by simp⟩))).symm

/-- Position of `finSigmaFinEquiv p` in the one-line notation of `betaPerm m hm`. -/
@[simp] theorem betaPerm_symm_finSigmaFinEquiv {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 0 < m i)
    (p : Σ i : Fin n, Fin (m i)) :
    (betaPerm m hm).symm (finSigmaFinEquiv p) = betaPos m hm p := by
  dsimp only [betaPerm, Equiv.symm_symm, Equiv.trans_apply]; rw [Equiv.symm_apply_apply]; rfl

/-- Inversion characterization of `betaPerm m hm`: for `x < y`, `y` precedes `x` in `betaPerm`
iff `x` has strictly smaller label than `y` and positive within-block index. -/
theorem betaPerm_symm_lt_iff {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 0 < m i)
    {x y : Fin (∑ i : Fin n, m i)} (hxy : x < y) :
    (betaPerm m hm).symm y < (betaPerm m hm).symm x ↔
      (finSigmaFinEquiv.symm x).1 < (finSigmaFinEquiv.symm y).1 ∧
      0 < (finSigmaFinEquiv.symm x).2.1 := by
  have hlex : toLex (finSigmaFinEquiv.symm x) < toLex (finSigmaFinEquiv.symm y) :=
    (finSigmaFinOrderIso m).symm.lt_iff_lt.mpr hxy
  have hv (z : Fin (∑ i, m i)) :
      (betaPerm m hm).symm z = betaPos m hm (finSigmaFinEquiv.symm z) := by
    conv_lhs => rw [← finSigmaFinEquiv.apply_symm_apply z, betaPerm_symm_finSigmaFinEquiv]
  have hc := betaPos_rel_of_lex_lt m hm hlex
  rw [hv x, hv y]; refine ⟨fun hlt ↦ ?_, hc.1⟩
  by_contra hnot; exact lt_asymm hlt (hc.2 hnot)

/-- `betaPerm m hm` is block-monotone. -/
theorem betaPerm_blockMono {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 0 < m i) :
    BlockMono m (betaPerm m hm) := fun i j₁ j₂ hj ↦ by
  have hxy := (finSigmaFinEquiv_mk_lt_mk_same i).mpr hj
  have hnot : ¬ ((betaPerm m hm).symm (finSigmaFinEquiv ⟨i, j₂⟩) <
      (betaPerm m hm).symm (finSigmaFinEquiv ⟨i, j₁⟩)) := by
    rw [betaPerm_symm_lt_iff m hm hxy]; simp
  exact lt_of_le_of_ne (not_lt.mp hnot) ((betaPerm m hm).symm.injective.ne hxy.ne)

/-- `betaPerm m hm` is first-occurrence monotone. -/
theorem betaPerm_firstOccMono {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 0 < m i) :
    FirstOccMono m hm (betaPerm m hm) := fun i₁ i₂ hi ↦ by
  have hxy := finSigmaFinEquiv_mk_lt_mk_of_lt hi (⟨0, hm i₁⟩) (⟨0, hm i₂⟩)
  have hnot : ¬ ((betaPerm m hm).symm (finSigmaFinEquiv ⟨i₂, ⟨0, hm i₂⟩⟩) <
      (betaPerm m hm).symm (finSigmaFinEquiv ⟨i₁, ⟨0, hm i₁⟩⟩)) := by
    rw [betaPerm_symm_lt_iff m hm hxy, val_snd_finSigmaFinEquiv_symm]; simp
  exact lt_of_le_of_ne (not_lt.mp hnot) ((betaPerm m hm).symm.injective.ne hxy.ne)

/-- A permutation `σ ∈ S_M` lies below `betaPerm m hm` in the right weak order if and only if
`σ` satisfies `BlockMono m σ` and `FirstOccMono m hm σ`. -/
theorem rightWeakLE_betaPerm_iff {n : ℕ} {m : Fin n → ℕ} {hm : ∀ i, 0 < m i}
    (σ : Equiv.Perm (Fin (∑ i, m i))) :
    (TauCeti.permCoxeterSystem (∑ i, m i)).RightWeakLE σ (betaPerm m hm) ↔
      BlockMono m σ ∧ FirstOccMono m hm σ := by
  rw [rightWeakLE_permCoxeterSystem_iff]
  refine ⟨fun h ↦ ⟨fun i j₁ j₂ hj ↦ ?_, fun i₁ i₂ hi ↦ ?_⟩, fun ⟨hb, hf⟩ x y hxy hσ ↦ ?_⟩
  · have hxy := (finSigmaFinEquiv_mk_lt_mk_same i).mpr hj
    by_contra hnot
    have hbeta := h hxy (lt_of_le_of_ne (not_lt.mp hnot) (σ.symm.injective.ne hxy.ne'))
    rw [betaPerm_symm_lt_iff m hm hxy] at hbeta; simp at hbeta
  · have hxy := finSigmaFinEquiv_mk_lt_mk_of_lt hi (⟨0, hm i₁⟩) (⟨0, hm i₂⟩)
    by_contra hnot
    have hbeta := h hxy (lt_of_le_of_ne (not_lt.mp hnot) (σ.symm.injective.ne hxy.ne'))
    rw [betaPerm_symm_lt_iff m hm hxy, val_snd_finSigmaFinEquiv_symm] at hbeta; simp at hbeta
  · rw [betaPerm_symm_lt_iff m hm hxy]
    have hlex := (finSigmaFinOrderIso m).symm.lt_iff_lt.mpr hxy
    rw [finSigmaFinOrderIso_symm_apply, finSigmaFinOrderIso_symm_apply] at hlex
    rcases hx : finSigmaFinEquiv.symm x with ⟨i₁, j₁⟩
    rcases hy : finSigmaFinEquiv.symm y with ⟨i₂, j₂⟩
    have hxe : x = finSigmaFinEquiv ⟨i₁, j₁⟩ := by
      simpa [hx] using (finSigmaFinEquiv.apply_symm_apply x).symm
    have hye : y = finSigmaFinEquiv ⟨i₂, j₂⟩ := by
      simpa [hy] using (finSigmaFinEquiv.apply_symm_apply y).symm
    rw [hx, hy] at hlex
    cases hlex with
    | left _ _ hi =>
      refine ⟨hi, ?_⟩; by_contra hj0
      have hj0' : j₁ = ⟨0, hm i₁⟩ := Fin.ext (Nat.eq_zero_of_not_pos hj0)
      have h2 : σ.symm (finSigmaFinEquiv ⟨i₂, ⟨0, hm i₂⟩⟩) ≤
          σ.symm (finSigmaFinEquiv ⟨i₂, j₂⟩) := by
        rcases Nat.eq_zero_or_pos j₂.1 with hz | hpos
        · rw [show (⟨0, hm i₂⟩ : Fin (m i₂)) = j₂ from Fin.ext hz.symm]
        · exact (hb (Fin.mk_lt_mk.mpr hpos)).le
      exact lt_asymm hσ (by rw [hxe, hye, hj0']; exact (hf hi).trans_le h2)
    | right _ _ hj => exact False.elim (lt_asymm hσ (by rw [hxe, hye]; exact hb hj))

end BetaPerm

end Papers.arxiv_2312_08705
