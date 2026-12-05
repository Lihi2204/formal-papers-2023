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

public import Mathlib.Order.Irreducible
public import Papers.arxiv_2312_08705.Basic

/-!
# Multinomial Newman Lattices `L(m)` and Bennett–Birkhoff Join-Irreducibles

Let `n : ℕ` and let `m : Fin n → ℕ` be an arbitrary multiplicity vector (allowing `m i = 0`) with
total length `M = ∑ i : Fin n, m i`. This module develops the multinomial Newman lattice `L(m)`,
its principal-ideal embedding of `BL(m)`, and Bennett–Birkhoff's enumeration of its
join-irreducible elements:

1. **Carrier and permutation embedding**: `NewmanWord m` (words of length `M` containing `m i`
   copies of each `i : Fin n`), `FunLike`, `Fintype`, `DecidableEq`, `bot`, `rankAt`, `fiberEmb`,
   `toPerm`, `ofPerm`, and `newmanEquivPermSubtype`.
2. **Top permutation and partial order**: `newmanBetaPos`, `newmanBetaPerm`,
   `rightWeakLE_newmanBetaPerm_iff`, `NewmanStep`, `PartialOrder`, `covBy_iff_newmanStep`,
   `newmanOrderIsoPermIic` onto `[1, newmanBetaPerm m]` in `RightWeak`, `Lattice`, `BoundedOrder`,
   `LocallyFiniteOrder`, and `DecidableLE`.
3. **Principal-ideal embedding of `BL(m)`**: `Barcode.toNewmanWord : Barcode m hm ↪o NewmanWord m`
   and `barcodeOrderIsoNewmanIic : Barcode m hm ≃o Set.Iic (Barcode.toNewmanWord ⊤)`.
4. **Join-irreducibles and Bennett–Birkhoff's formula**: `supIrred_iff_existsUnique_covBy`,
   `NewmanWord.supIrred_iff_card_desc_eq_one`, `NewmanWord.joinIrredWord`,
   `NewmanWord.IsPrefixVec`, `card_supIrred_newmanWord_add`, and `card_supIrred_newmanWord`.

## Main declarations

* `Papers.arxiv_2312_08705.NewmanWord`, `Papers.arxiv_2312_08705.NewmanWord.toPerm`,
  `Papers.arxiv_2312_08705.NewmanWord.ofPerm`,
  `Papers.arxiv_2312_08705.newmanEquivPermSubtype`: the multinomial Newman carrier and
  block-monotone permutation equivalence.
* `Papers.arxiv_2312_08705.newmanBetaPerm`,
  `Papers.arxiv_2312_08705.rightWeakLE_newmanBetaPerm_iff`,
  `Papers.arxiv_2312_08705.NewmanStep`, `Papers.arxiv_2312_08705.covBy_iff_newmanStep`,
  `Papers.arxiv_2312_08705.newmanOrderIsoPermIic`: the weak-order partial order, cover
  characterization, and lattice structure on `L(m)`.
* `Papers.arxiv_2312_08705.Barcode.toNewmanWord`,
  `Papers.arxiv_2312_08705.barcodeOrderIsoNewmanIic`: principal-ideal embedding of `BL(m)`
  inside `L(m)`.
* `Papers.arxiv_2312_08705.supIrred_iff_existsUnique_covBy`,
  `Papers.arxiv_2312_08705.NewmanWord.supIrred_iff_card_desc_eq_one`,
  `Papers.arxiv_2312_08705.NewmanWord.joinIrredWord`,
  `Papers.arxiv_2312_08705.card_supIrred_newmanWord_add`,
  `Papers.arxiv_2312_08705.card_supIrred_newmanWord`: unique-cover/unique-descent
  characterizations and Bennett–Birkhoff's formula for `L(m)`.

## Source correspondence

`main.tex` (Section 3, lines 405–423): multinomial Newman lattice
`L(m)`, realization of `BL(m)` as a principal order ideal of `L(m)`, prefix-count vector
characterization of join-irreducible elements, and Bennett–Birkhoff's formula.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_08705

/-! ### Multinomial Newman word carrier and permutation embedding -/

section NewmanCarrier

/-- A multipermutation in the multinomial Newman lattice `L(m)` for arbitrary multiplicities
`m : Fin n → ℕ`: a word of length `∑ i, m i` over `Fin n` containing `m i` copies of each `i`. -/
@[ext]
structure NewmanWord {n : ℕ} (m : Fin n → ℕ) where
  /-- The underlying word of length `∑ i, m i` over `Fin n`. -/
  word : Fin (∑ i, m i) → Fin n
  /-- Each label `i` appears exactly `m i` times in `word`. -/
  count_eq' : ∀ i : Fin n, (Finset.univ.filter fun p ↦ word p = i).card = m i

namespace NewmanWord

variable {n : ℕ} {m : Fin n → ℕ}

/-- Function coercion from `NewmanWord m` to `Fin (∑ i, m i) → Fin n`. -/
instance instFunLike : FunLike (NewmanWord m) (Fin (∑ i, m i)) (Fin n) where
  coe := word
  coe_injective _ _ h := NewmanWord.ext h

/-- Coercing a `NewmanWord` to a function returns `s.word`. -/
@[simp] theorem coe_eq_word (s : NewmanWord m) : (s : Fin (∑ i, m i) → Fin n) = s.word := (rfl)

/-- Every label `i` occurs in `s.word` with multiplicity `m i`. -/
theorem count_eq (s : NewmanWord m) (i : Fin n) :
    (Finset.univ.filter fun p ↦ s.word p = i).card = m i := s.count_eq' i

/-- Decidable equality on `NewmanWord m`. -/
instance instDecidableEq : DecidableEq (NewmanWord m) := fun s t ↦
  decidable_of_iff (s.word = t.word) NewmanWord.ext_iff.symm

/-- Fintype instance on `NewmanWord m`. -/
instance instFintype : Fintype (NewmanWord m) :=
  Fintype.ofEquiv
    {w : Fin (∑ i, m i) → Fin n // ∀ i : Fin n, (Finset.univ.filter fun p ↦ w p = i).card = m i}
    { toFun := fun w ↦ ⟨w.1, w.2⟩
      invFun := fun s ↦ ⟨s.word, s.count_eq'⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- The canonical minimum element `1^{m₁} ⋯ n^{mₙ}` of `L(m)`. -/
def bot (m : Fin n → ℕ) : NewmanWord m where
  word := blockLabel m
  count_eq' := card_filter_blockLabel m

/-- Canonical inhabited instance on `NewmanWord m`, given by `NewmanWord.bot m`. -/
instance instInhabited : Inhabited (NewmanWord m) := ⟨bot m⟩

/-- Number of positions strictly preceding `k` in `s` that carry the same label as `s.word k`. -/
def rankAt (s : NewmanWord m) (k : Fin (∑ i, m i)) : ℕ :=
  (Finset.univ.filter fun p : Fin (∑ i, m i) ↦ p < k ∧ s.word p = s.word k).card

/-- Definitional unfolding of `NewmanWord.rankAt`. -/
theorem rankAt_def (s : NewmanWord m) (k : Fin (∑ i, m i)) :
    s.rankAt k = (Finset.univ.filter fun p : Fin (∑ i, m i) ↦ p < k ∧ s.word p = s.word k).card :=
  (rfl)

/-- `s.rankAt k` is strictly bounded by the multiplicity `m (s.word k)`. -/
theorem rankAt_lt (s : NewmanWord m) (k : Fin (∑ i, m i)) : s.rankAt k < m (s.word k) := by
  rw [← s.count_eq (s.word k)]
  refine Finset.card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr ⟨fun p hp ↦ ?_, fun heq ↦ ?_⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp.2
  · have hk : k ∈ Finset.univ.filter fun p ↦ s.word p = s.word k :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ k, rfl⟩
    rw [← heq] at hk; exact (Finset.mem_filter.mp hk).2.1.false

/-- Increasing enumeration of the positions in `s` that carry label `i`. -/
def fiberEmb (s : NewmanWord m) (i : Fin n) : Fin (m i) ↪o Fin (∑ k, m k) :=
  (Finset.univ.filter fun p : Fin (∑ k, m k) ↦ s.word p = i).orderEmbOfFin (s.count_eq i)

/-- Every value of `s.fiberEmb i` has label `i`. -/
@[simp, grind =] theorem word_fiberEmb (s : NewmanWord m) (i : Fin n) (j : Fin (m i)) :
    s.word (s.fiberEmb i j) = i :=
  (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem _ (s.count_eq i) j)).2

private lemma card_filter_lt_fin' {k : ℕ} (j : Fin k) :
    (Finset.univ.filter fun q : Fin k ↦ q < j).card = j.1 := by
  rw [← Fin.card_Iio j]; congr 1; ext q; simp

private lemma card_filter_lt_and_word_eq' (s : NewmanWord m) (i : Fin n) (j : Fin (m i)) :
    (Finset.univ.filter fun p : Fin (∑ k, m k) ↦
      p < s.fiberEmb i j ∧ s.word p = i).card = j.1 := by
  rw [← card_filter_lt_fin' j]; symm
  refine Finset.card_bij (fun q _ ↦ s.fiberEmb i q) (fun q hq ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      exact ⟨(s.fiberEmb i).lt_iff_lt.mpr hq, s.word_fiberEmb i q⟩)
    (fun _ _ _ _ h ↦ (s.fiberEmb i).injective h) (fun p hp ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
  obtain ⟨q, hq⟩ := (show p ∈ Set.range (s.fiberEmb i) by
    rw [fiberEmb, Finset.range_orderEmbOfFin]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp.2⟩)
  exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q,
    (s.fiberEmb i).lt_iff_lt.mp (hq.symm ▸ hp.1)⟩, hq⟩

/-- `s.fiberEmb (s.word k)` evaluated at `s.rankAt k` recovers `k`. -/
theorem fiberEmb_apply_rankAt (s : NewmanWord m) (k : Fin (∑ i, m i)) :
    s.fiberEmb (s.word k) ⟨s.rankAt k, s.rankAt_lt k⟩ = k := by
  obtain ⟨j, hj⟩ := (show k ∈ Set.range (s.fiberEmb (s.word k)) by
    rw [fiberEmb, Finset.range_orderEmbOfFin]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, rfl⟩)
  have hcard := card_filter_lt_and_word_eq' s (s.word k) j; rw [hj] at hcard
  rw [show (⟨s.rankAt k, s.rankAt_lt k⟩ : Fin (m (s.word k))) = j from Fin.ext hcard, hj]

/-- `s.rankAt` at `s.fiberEmb i j` equals `j`. -/
theorem rankAt_fiberEmb (s : NewmanWord m) (i : Fin n) (j : Fin (m i)) :
    s.rankAt (s.fiberEmb i j) = j.1 := by
  rw [rankAt_def, s.word_fiberEmb i j]; exact card_filter_lt_and_word_eq' s i j

/-- Canonical standardization permutation `s.toPerm : Equiv.Perm (Fin (∑ i, m i))` mapping
position `k` to `finSigmaFinEquiv ⟨s.word k, s.rankAt k⟩`. -/
def toPerm (s : NewmanWord m) : Equiv.Perm (Fin (∑ i, m i)) where
  toFun k := finSigmaFinEquiv ⟨s.word k, ⟨s.rankAt k, s.rankAt_lt k⟩⟩
  invFun e := s.fiberEmb (finSigmaFinEquiv.symm e).1 (finSigmaFinEquiv.symm e).2
  left_inv k := by dsimp only; rw [Equiv.symm_apply_apply]; exact s.fiberEmb_apply_rankAt k
  right_inv e := by
    dsimp only; rcases hp : finSigmaFinEquiv.symm e with ⟨i, j⟩
    rw [(by simpa [hp] using (finSigmaFinEquiv.apply_symm_apply e).symm :
      e = finSigmaFinEquiv ⟨i, j⟩)]
    dsimp only; congr 1
    exact Sigma.ext (s.word_fiberEmb i j)
      ((Fin.heq_ext_iff (congrArg m (s.word_fiberEmb i j))).mpr (s.rankAt_fiberEmb i j))

/-- Forward evaluation of `s.toPerm`. -/
@[simp, grind =] theorem toPerm_apply (s : NewmanWord m) (k : Fin (∑ i, m i)) :
    s.toPerm k = finSigmaFinEquiv ⟨s.word k, ⟨s.rankAt k, s.rankAt_lt k⟩⟩ := (rfl)

/-- Inverse evaluation of `s.toPerm` on `finSigmaFinEquiv ⟨i, j⟩`. -/
@[simp, grind =] theorem toPerm_symm_finSigmaFinEquiv (s : NewmanWord m) (i : Fin n)
    (j : Fin (m i)) : s.toPerm.symm (finSigmaFinEquiv ⟨i, j⟩) = s.fiberEmb i j := by
  change s.fiberEmb (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨i, j⟩)).1
    (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨i, j⟩)).2 = s.fiberEmb i j
  rw [Equiv.symm_apply_apply]

/-- Characterization of `s.toPerm.symm (finSigmaFinEquiv ⟨i, j⟩) = k`. -/
theorem toPerm_symm_finSigmaFinEquiv_eq_iff (s : NewmanWord m) {i : Fin n} {j : Fin (m i)}
    {k : Fin (∑ r, m r)} :
    s.toPerm.symm (finSigmaFinEquiv ⟨i, j⟩) = k ↔ s.word k = i ∧ s.rankAt k = j.1 := by
  rw [Equiv.symm_apply_eq, toPerm_apply, finSigmaFinEquiv.apply_eq_iff_eq]
  refine ⟨fun h ↦ ⟨(congrArg Sigma.fst h).symm, by cases h; rfl⟩,
    fun ⟨hw, hr⟩ ↦ Sigma.ext hw.symm ((Fin.heq_ext_iff (congrArg m hw.symm)).mpr hr.symm)⟩

/-- Projecting `s.toPerm k` via `blockLabel m` recovers `s.word k`. -/
theorem blockLabel_toPerm (s : NewmanWord m) (k : Fin (∑ i, m i)) :
    blockLabel m (s.toPerm k) = s.word k := by rw [toPerm_apply, blockLabel_finSigmaFinEquiv]

/-- Word recovery formula `s.word = blockLabel m ∘ s.toPerm`. -/
theorem word_eq_blockLabel_comp_toPerm (s : NewmanWord m) :
    s.word = blockLabel m ∘ s.toPerm := funext fun k ↦ (s.blockLabel_toPerm k).symm

/-- `s.toPerm` is block-monotone. -/
theorem toPerm_blockMono (s : NewmanWord m) : BlockMono m s.toPerm := fun i _ _ hj ↦ by
  rw [toPerm_symm_finSigmaFinEquiv, toPerm_symm_finSigmaFinEquiv]
  exact (s.fiberEmb i).lt_iff_lt.mpr hj

/-- `NewmanWord.toPerm` is injective. -/
theorem toPerm_injective : Function.Injective (NewmanWord.toPerm (m := m)) := by
  intro s t h; ext p; rw [s.word_eq_blockLabel_comp_toPerm, t.word_eq_blockLabel_comp_toPerm, h]

private lemma word_blockLabel_comp_count_eq' (m : Fin n → ℕ) (σ : Equiv.Perm (Fin (∑ i, m i)))
    (i : Fin n) :
    (Finset.univ.filter fun p : Fin (∑ k, m k) ↦ (blockLabel m ∘ σ) p = i).card = m i := by
  rw [← card_filter_blockLabel m i]; exact Finset.card_equiv σ fun p ↦ by simp

/-- Construct a `NewmanWord m` from a permutation `σ ∈ S_M` by projecting along `blockLabel m`. -/
def ofPerm (m : Fin n → ℕ) (σ : Equiv.Perm (Fin (∑ i, m i))) : NewmanWord m where
  word := blockLabel m ∘ σ
  count_eq' := by exact word_blockLabel_comp_count_eq' m σ

/-- The word of `NewmanWord.ofPerm m σ` is `blockLabel m ∘ σ`. -/
@[simp, grind =] theorem ofPerm_word (m : Fin n → ℕ) (σ : Equiv.Perm (Fin (∑ i, m i))) :
    (ofPerm m σ).word = blockLabel m ∘ σ := (rfl)

/-- Round-tripping a block-monotone permutation `σ` through `ofPerm` and `toPerm` recovers `σ`. -/
@[simp] theorem toPerm_ofPerm (m : Fin n → ℕ) (σ : Equiv.Perm (Fin (∑ i, m i)))
    (hb : BlockMono m σ) : (ofPerm m σ).toPerm = σ := by
  suffices h : (ofPerm m σ).toPerm.symm = σ.symm from Equiv.symm_bijective.injective h
  apply Equiv.Perm.ext; intro p; rcases hp : finSigmaFinEquiv.symm p with ⟨i, j⟩
  have hpe : p = finSigmaFinEquiv ⟨i, j⟩ := by
    simpa [hp] using (finSigmaFinEquiv.apply_symm_apply p).symm
  rw [hpe, toPerm_symm_finSigmaFinEquiv_eq_iff]; refine ⟨by simp, ?_⟩
  rw [rankAt_def, ofPerm_word, ← card_filter_lt_fin' j]; symm
  refine Finset.card_bij (fun q _ ↦ σ.symm (finSigmaFinEquiv ⟨i, q⟩)) (fun q hq ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢; exact ⟨hb hq, by simp⟩)
    (fun q₁ _ q₂ _ h ↦ Fin.ext (by
      have heq := finSigmaFinEquiv.injective (σ.symm.injective h); cases heq; rfl))
    (fun r hr ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, Function.comp_apply, Equiv.apply_symm_apply,
    blockLabel_finSigmaFinEquiv, true_and] at hr
  rcases hsr : finSigmaFinEquiv.symm (σ r) with ⟨i', q⟩
  have hi' : i' = i := by have h := hr.2; rw [blockLabel_def, hsr] at h; exact h
  subst hi'
  have hrq : r = σ.symm (finSigmaFinEquiv ⟨i', q⟩) := by
    rw [← (by simpa [hsr] using (finSigmaFinEquiv.apply_symm_apply (σ r)).symm :
      σ r = finSigmaFinEquiv ⟨i', q⟩), Equiv.symm_apply_apply]
  refine ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, ?_⟩, hrq.symm⟩
  by_contra hnot; rcases eq_or_lt_of_le (not_lt.mp hnot) with rfl | hlt
  · exact hr.1.ne hrq
  · exact hr.1.not_gt (hrq ▸ hb hlt)

/-- Round-tripping a `NewmanWord` through `toPerm` and `ofPerm` recovers it. -/
@[simp] theorem ofPerm_toPerm (s : NewmanWord m) : ofPerm m s.toPerm = s :=
  NewmanWord.ext s.word_eq_blockLabel_comp_toPerm.symm

/-- Equivalence between `NewmanWord m` and the subtype of block-monotone permutations in `S_M`. -/
def _root_.Papers.arxiv_2312_08705.newmanEquivPermSubtype {n : ℕ} (m : Fin n → ℕ) :
    NewmanWord m ≃ {σ : Equiv.Perm (Fin (∑ i, m i)) // BlockMono m σ} where
  toFun s := ⟨s.toPerm, s.toPerm_blockMono⟩
  invFun x := ofPerm m x.1
  left_inv s := ofPerm_toPerm s
  right_inv x := Subtype.ext (toPerm_ofPerm m x.1 x.2)

/-- Coercion of `newmanEquivPermSubtype m s` to `Equiv.Perm` equals `s.toPerm`. -/
@[simp] theorem _root_.Papers.arxiv_2312_08705.newmanEquivPermSubtype_apply_coe
    (s : NewmanWord m) :
    (newmanEquivPermSubtype m s : Equiv.Perm (Fin (∑ i, m i))) = s.toPerm := (rfl)

/-- Applying `toPerm` after `(newmanEquivPermSubtype m).symm` recovers the permutation. -/
@[simp] theorem _root_.Papers.arxiv_2312_08705.toPerm_newmanEquivPermSubtype_symm
    (x : {σ : Equiv.Perm (Fin (∑ i, m i)) // BlockMono m σ}) :
    ((newmanEquivPermSubtype m).symm x).toPerm = x.1 := toPerm_ofPerm m x.1 x.2

end NewmanWord

end NewmanCarrier

/-! ### Top permutation `newmanBetaPerm` -/

section NewmanBeta

private lemma newmanBetaPosVal_lt {n : ℕ} (m : Fin n → ℕ) (p : Σ i : Fin n, Fin (m i)) :
    ∑ k ∈ Finset.Ioi p.1, m k + p.2.1 < ∑ i : Fin n, m i := by
  have hsum : m p.1 + ∑ k ∈ Finset.Ioi p.1, m k ≤ ∑ i : Fin n, m i := by
    rw [← Finset.sum_insert Finset.notMem_Ioi_self]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hj : p.2.1 < m p.1 := p.2.2; omega

/-- Position `Fin (∑ i, m i)` of entry `⟨i, j⟩` in the top permutation `newmanBetaPerm m`. -/
def newmanBetaPos {n : ℕ} (m : Fin n → ℕ) (p : Σ i : Fin n, Fin (m i)) :
    Fin (∑ i : Fin n, m i) :=
  ⟨∑ k ∈ Finset.Ioi p.1, m k + p.2.1, by exact newmanBetaPosVal_lt m p⟩

/-- Numeric value of `newmanBetaPos m p`. -/
theorem newmanBetaPos_val {n : ℕ} (m : Fin n → ℕ) (p : Σ i : Fin n, Fin (m i)) :
    (newmanBetaPos m p : ℕ) = ∑ k ∈ Finset.Ioi p.1, m k + p.2.1 := (rfl)

private lemma newmanBetaPos_rel_of_lex_lt {n : ℕ} (m : Fin n → ℕ) {p q : Σ i : Fin n, Fin (m i)}
    (hpq : toLex p < toLex q) :
    (p.1 < q.1 → newmanBetaPos m q < newmanBetaPos m p) ∧
    (¬ p.1 < q.1 → newmanBetaPos m p < newmanBetaPos m q) := by
  rcases p with ⟨i₁, j₁⟩; rcases q with ⟨i₂, j₂⟩
  cases hpq with
  | left _ _ hi =>
    refine ⟨fun _ ↦ ?_, fun h ↦ absurd hi h⟩
    rw [Fin.lt_def, newmanBetaPos_val, newmanBetaPos_val]; dsimp only
    have hsub : insert i₂ (Finset.Ioi i₂) ⊆ Finset.Ioi i₁ := fun k hk ↦ by
      rcases Finset.mem_insert.mp hk with rfl | hk'
      · exact Finset.mem_Ioi.mpr hi
      · exact Finset.mem_Ioi.mpr (hi.trans (Finset.mem_Ioi.mp hk'))
    have hsum : m i₂ + ∑ k ∈ Finset.Ioi i₂, m k ≤ ∑ k ∈ Finset.Ioi i₁, m k := by
      rw [← Finset.sum_insert Finset.notMem_Ioi_self]; exact Finset.sum_le_sum_of_subset hsub
    have hj₂ : j₂.1 < m i₂ := j₂.2; omega
  | right _ _ hj =>
    refine ⟨fun h ↦ absurd h (lt_irrefl _), fun _ ↦ ?_⟩
    simp only [Fin.lt_def, newmanBetaPos_val] at hj ⊢; omega

private lemma newmanBetaPos_injective {n : ℕ} (m : Fin n → ℕ) :
    Function.Injective (newmanBetaPos m) := by
  intro p q h; by_contra hne
  rcases lt_trichotomy (toLex p) (toLex q) with hlt | heq | hgt
  · have hc := newmanBetaPos_rel_of_lex_lt m hlt
    by_cases hpq : p.1 < q.1 <;> [exact (hc.1 hpq).ne' h; exact (hc.2 hpq).ne h]
  · exact hne (toLex.injective heq)
  · have hc := newmanBetaPos_rel_of_lex_lt m hgt
    by_cases hqp : q.1 < p.1 <;> [exact (hc.1 hqp).ne h; exact (hc.2 hqp).ne' h]

/-- Top permutation generating `L(m)` as a principal ideal in `RightWeak`. -/
noncomputable def newmanBetaPerm {n : ℕ} (m : Fin n → ℕ) :
    Equiv.Perm (Fin (∑ i : Fin n, m i)) :=
  (finSigmaFinEquiv.symm.trans (Equiv.ofBijective (newmanBetaPos m)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨by exact newmanBetaPos_injective m, by simp⟩))).symm

/-- Position of `finSigmaFinEquiv p` in the one-line notation of `newmanBetaPerm m`. -/
@[simp] theorem newmanBetaPerm_symm_finSigmaFinEquiv {n : ℕ} (m : Fin n → ℕ)
    (p : Σ i : Fin n, Fin (m i)) :
    (newmanBetaPerm m).symm (finSigmaFinEquiv p) = newmanBetaPos m p := by
  dsimp only [newmanBetaPerm, Equiv.symm_symm, Equiv.trans_apply]
  rw [Equiv.symm_apply_apply]; rfl

/-- Inversion characterization of `newmanBetaPerm m`. -/
theorem newmanBetaPerm_symm_lt_iff {n : ℕ} (m : Fin n → ℕ) {x y : Fin (∑ i : Fin n, m i)}
    (hxy : x < y) :
    (newmanBetaPerm m).symm y < (newmanBetaPerm m).symm x ↔
      (finSigmaFinEquiv.symm x).1 < (finSigmaFinEquiv.symm y).1 := by
  have hlex : toLex (finSigmaFinEquiv.symm x) < toLex (finSigmaFinEquiv.symm y) :=
    (finSigmaFinOrderIso m).symm.lt_iff_lt.mpr hxy
  have hv (z : Fin (∑ i, m i)) :
      (newmanBetaPerm m).symm z = newmanBetaPos m (finSigmaFinEquiv.symm z) := by
    conv_lhs => rw [← finSigmaFinEquiv.apply_symm_apply z, newmanBetaPerm_symm_finSigmaFinEquiv]
  have hc := newmanBetaPos_rel_of_lex_lt m hlex
  rw [hv x, hv y]; exact ⟨fun hlt ↦ by by_contra hnot; exact lt_asymm hlt (hc.2 hnot), hc.1⟩

/-- `newmanBetaPerm m` is block-monotone. -/
theorem newmanBetaPerm_blockMono {n : ℕ} (m : Fin n → ℕ) : BlockMono m (newmanBetaPerm m) := by
  intro i j₁ j₂ hj
  have hxy := (finSigmaFinEquiv_mk_lt_mk_same i).mpr hj
  have hnot : ¬ ((newmanBetaPerm m).symm (finSigmaFinEquiv ⟨i, j₂⟩) <
      (newmanBetaPerm m).symm (finSigmaFinEquiv ⟨i, j₁⟩)) := by
    rw [newmanBetaPerm_symm_lt_iff m hxy]; simp
  exact lt_of_le_of_ne (not_lt.mp hnot) ((newmanBetaPerm m).symm.injective.ne hxy.ne)

/-- `RightWeakLE σ (newmanBetaPerm m)` holds iff `σ` is block-monotone. -/
theorem rightWeakLE_newmanBetaPerm_iff {n : ℕ} {m : Fin n → ℕ}
    (σ : Equiv.Perm (Fin (∑ i, m i))) :
    (TauCeti.permCoxeterSystem (∑ i, m i)).RightWeakLE σ (newmanBetaPerm m) ↔ BlockMono m σ := by
  rw [rightWeakLE_permCoxeterSystem_iff]
  refine ⟨fun h i j₁ j₂ hj ↦ ?_, fun hb x y hxy hσ ↦ ?_⟩
  · have hxy := (finSigmaFinEquiv_mk_lt_mk_same i).mpr hj
    by_contra hnot
    have hbeta := h hxy (lt_of_le_of_ne (not_lt.mp hnot) (σ.symm.injective.ne hxy.ne'))
    rw [newmanBetaPerm_symm_lt_iff m hxy] at hbeta; simp at hbeta
  · rw [newmanBetaPerm_symm_lt_iff m hxy]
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
    | left _ _ hi => exact hi
    | right _ _ hj => exact False.elim (lt_asymm hσ (by rw [hxe, hye]; exact hb hj))

end NewmanBeta

/-! ### Covering relation, lattice structure, and `BL(m)` principal ideal -/

section NewmanOrder

open TauCeti TauCeti.BraidGroup

variable {n : ℕ} {m : Fin n → ℕ}

/-- Single adjacent-swap covering step on `NewmanWord m`. -/
def NewmanStep (s t : NewmanWord m) : Prop :=
  ∃ k : Fin ((∑ i, m i) - 1),
    s.word (strand k) < s.word (strandSucc k) ∧
    t.word = s.word ∘ Equiv.swap (strand k) (strandSucc k)

/-- Definitional unfolding of `NewmanStep`. -/
theorem newmanStep_def (s t : NewmanWord m) :
    NewmanStep s t = (∃ k : Fin ((∑ i, m i) - 1),
      s.word (strand k) < s.word (strandSucc k) ∧
      t.word = s.word ∘ Equiv.swap (strand k) (strandSucc k)) := (rfl)

private lemma inv_transposition' {M : ℕ} (k : Fin (M - 1)) :
    (transposition k)⁻¹ = transposition k := inv_eq_of_mul_eq_one_right (transposition_mul_self k)

private lemma blockMono_mul_transposition' {σ : Equiv.Perm (Fin (∑ i, m i))}
    (hb : BlockMono m σ) {k : Fin ((∑ i, m i) - 1)}
    (hbl : blockLabel m (σ (strand k)) < blockLabel m (σ (strandSucc k))) :
    BlockMono m (σ * transposition k) := by
  rw [blockMono_iff_blockLabel] at hb ⊢
  intro x y hblk hxy; have h1 : σ.symm x < σ.symm y := hb hblk hxy
  have hsymm : (σ * transposition k).symm = transposition k * σ.symm := by
    rw [← Equiv.Perm.inv_def, mul_inv_rev, inv_transposition', Equiv.Perm.inv_def]
  rw [hsymm, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  by_contra hnot; rcases eq_or_lt_of_le (not_lt.mp hnot) with heq | hlt
  · exact h1.ne' ((transposition k).injective heq)
  · obtain ⟨hs1, hs2⟩ := eq_strand_of_transposition_lt h1 hlt
    rw [show x = σ (strand k) by simpa using congrArg σ hs1,
      show y = σ (strandSucc k) by simpa using congrArg σ hs2] at hblk
    exact hbl.ne hblk

/-- Across a `NewmanStep` at index `k`, `t.toPerm = s.toPerm * transposition k` and `k` is not a
right descent of `s.toPerm`. -/
theorem NewmanStep.toPerm_eq {s t : NewmanWord m} (h : NewmanStep s t) :
    ∃ k : Fin ((∑ i, m i) - 1),
      t.toPerm = s.toPerm * transposition k ∧
      ¬ (permCoxeterSystem (∑ i, m i)).IsRightDescent s.toPerm k := by
  obtain ⟨k, hlt, hword⟩ := h; refine ⟨k, ?_, ?_⟩
  · have hb := blockMono_mul_transposition' s.toPerm_blockMono
      (by simpa [s.blockLabel_toPerm] using hlt)
    have hcomp : blockLabel m ∘ ⇑(s.toPerm * transposition k) = t.word := by
      ext p; rw [Function.comp_apply, Equiv.Perm.mul_apply,
        ← Function.comp_apply (f := blockLabel m), ← s.word_eq_blockLabel_comp_toPerm,
        transposition_eq_swap, hword, Function.comp_apply]
    rw [← (NewmanWord.ext hcomp : NewmanWord.ofPerm m (s.toPerm * transposition k) = t),
      NewmanWord.toPerm_ofPerm _ _ hb]
  · rw [isRightDescent_permCoxeterSystem_iff, not_lt]; by_contra hnot
    have hmono := blockLabel_monotone m (not_le.mp hnot).le
    simp only [s.blockLabel_toPerm] at hmono; exact hlt.not_ge hmono

/-- Total number of label inversions `(p < q, s.word q < s.word p)` in `s : NewmanWord m`. -/
def NewmanWord.invCount (s : NewmanWord m) : ℕ :=
  (Finset.univ.filter fun pq : Fin (∑ i, m i) × Fin (∑ i, m i) ↦
    pq.1 < pq.2 ∧ s.word pq.2 < s.word pq.1).card

/-- Definitional unfolding of `NewmanWord.invCount`. -/
theorem NewmanWord.invCount_def (s : NewmanWord m) :
    s.invCount = (Finset.univ.filter fun pq : Fin (∑ i, m i) × Fin (∑ i, m i) ↦
      pq.1 < pq.2 ∧ s.word pq.2 < s.word pq.1).card := (rfl)

/-- `s.invCount` equals the Coxeter length of `s.toPerm` in `permCoxeterSystem M`. -/
theorem NewmanWord.invCount_eq_length_toPerm (s : NewmanWord m) :
    s.invCount = (permCoxeterSystem (∑ i, m i)).length s.toPerm := by
  rw [invCount_def, permCoxeterSystem_length_eq_card_inversion]
  congr 1; ext ⟨p, q⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_congr_right_iff]
  intro hpq; constructor
  · intro hlt
    rw [s.word_eq_blockLabel_comp_toPerm] at hlt; dsimp only [Function.comp_apply] at hlt
    have hblk : (finSigmaFinEquiv.symm (s.toPerm q)).1 <
        (finSigmaFinEquiv.symm (s.toPerm p)).1 := by simpa [blockLabel_def] using hlt
    have hlex : toLex (finSigmaFinEquiv.symm (s.toPerm q)) <
        toLex (finSigmaFinEquiv.symm (s.toPerm p)) := Sigma.Lex.lt_def.mpr (Or.inl hblk)
    rwa [← finSigmaFinEquiv_lt_iff, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hlex
  · intro hlt
    have hle : s.word q ≤ s.word p := by
      rw [s.word_eq_blockLabel_comp_toPerm]; exact blockLabel_monotone m hlt.le
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hblk : blockLabel m (s.toPerm q) = blockLabel m (s.toPerm p) := by
      simpa [s.blockLabel_toPerm] using heq
    have hmono := (blockMono_iff_blockLabel m s.toPerm).mp s.toPerm_blockMono hblk hlt
    simp only [Equiv.symm_apply_apply] at hmono; exact hpq.not_gt hmono

/-- Every `NewmanStep` increases `invCount` by `1`. -/
theorem NewmanStep.invCount_eq {s t : NewmanWord m} (h : NewmanStep s t) :
    t.invCount = s.invCount + 1 := by
  obtain ⟨k, hperm, hnd⟩ := h.toPerm_eq
  rw [s.invCount_eq_length_toPerm, t.invCount_eq_length_toPerm, hperm]
  rcases (permCoxeterSystem (∑ i, m i)).length_mul_simple s.toPerm k with hgt | hlt
  · simpa [permCoxeterSystem_simple] using hgt
  · exact False.elim (hnd ((permCoxeterSystem (∑ i, m i)).isRightDescent_iff.mpr hlt))

/-- Every `NewmanStep` induces a right weak order comparison on the underlying permutations. -/
theorem NewmanStep.rightWeakLE {s t : NewmanWord m} (h : NewmanStep s t) :
    (permCoxeterSystem (∑ i, m i)).RightWeakLE s.toPerm t.toPerm := by
  obtain ⟨k, hperm, -⟩ := h.toPerm_eq; have hlen := h.invCount_eq
  rw [s.invCount_eq_length_toPerm, t.invCount_eq_length_toPerm] at hlen
  rw [(permCoxeterSystem (∑ i, m i)).rightWeakLE_iff, hperm, inv_mul_cancel_left,
    ← permCoxeterSystem_simple, (permCoxeterSystem (∑ i, m i)).length_simple,
    permCoxeterSystem_simple, ← hperm]
  exact hlen.symm

/-- Every `NewmanWord m` satisfies `RightWeakLE s.toPerm (newmanBetaPerm m)`. -/
theorem NewmanWord.toPerm_rightWeakLE_newmanBetaPerm (s : NewmanWord m) :
    (permCoxeterSystem (∑ i, m i)).RightWeakLE s.toPerm (newmanBetaPerm m) :=
  (rightWeakLE_newmanBetaPerm_iff s.toPerm).mpr s.toPerm_blockMono

/-- Reachability by `NewmanStep` coincides with right weak order on `s.toPerm` and `t.toPerm`. -/
theorem reflTransGen_newmanStep_iff_rightWeakLE {s t : NewmanWord m} :
    Relation.ReflTransGen (NewmanStep (m := m)) s t ↔
      (permCoxeterSystem (∑ i, m i)).RightWeakLE s.toPerm t.toPerm := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction h with
    | refl => exact (permCoxeterSystem (∑ i, m i)).rightWeakLE_refl s.toPerm
    | tail _ hstep ih => exact ih.trans hstep.rightWeakLE
  · suffices H : ∀ (d : ℕ) (s t : NewmanWord m),
        (permCoxeterSystem (∑ i, m i)).length (s.toPerm⁻¹ * t.toPerm) = d →
        (permCoxeterSystem (∑ i, m i)).RightWeakLE s.toPerm t.toPerm →
        Relation.ReflTransGen (NewmanStep (m := m)) s t from
      H ((permCoxeterSystem (∑ i, m i)).length (s.toPerm⁻¹ * t.toPerm)) s t rfl h
    intro d; induction d with
    | zero =>
      intro s t hlen _
      rw [NewmanWord.toPerm_injective
        (inv_mul_eq_one.mp ((permCoxeterSystem (∑ i, m i)).length_eq_zero_iff.mp hlen))]
    | succ d ih =>
      intro s t hlen hst
      let cs := permCoxeterSystem (∑ i, m i)
      change cs.length (s.toPerm⁻¹ * t.toPerm) = d + 1 at hlen
      have hne1 : s.toPerm⁻¹ * t.toPerm ≠ 1 := fun h1 ↦ by
        have hlen0 : cs.length (s.toPerm⁻¹ * t.toPerm) = 0 := by rw [h1, cs.length_one]
        exact Nat.succ_ne_zero d (hlen.symm.trans hlen0)
      obtain ⟨k, hk⟩ := cs.exists_leftDescent_of_ne_one hne1
      let v : Equiv.Perm (Fin (∑ i, m i)) := s.toPerm * transposition k
      have hsimp : cs.simple k = transposition k := permCoxeterSystem_simple k
      have hmul1 : cs.length v ≤ cs.length s.toPerm + 1 := by
        have h1 := cs.length_mul_le s.toPerm (cs.simple k); rwa [cs.length_simple k, hsimp] at h1
      have hmul2 : cs.length t.toPerm ≤
          cs.length v + cs.length (cs.simple k * (s.toPerm⁻¹ * t.toPerm)) := by
        have h2 := cs.length_mul_le v (cs.simple k * (s.toPerm⁻¹ * t.toPerm))
        rwa [show v * (cs.simple k * (s.toPerm⁻¹ * t.toPerm)) = t.toPerm by
          rw [show v = s.toPerm * transposition k from rfl, hsimp, mul_assoc,
            ← mul_assoc (transposition k), transposition_mul_self, one_mul, mul_inv_cancel_left]]
          at h2
      have hki := cs.isLeftDescent_iff.mp hk
      have hst_len := cs.rightWeakLE_iff.mp hst
      have hvlen : cs.length v = cs.length s.toPerm + 1 := by omega
      have hv_inv : v⁻¹ * t.toPerm = cs.simple k * (s.toPerm⁻¹ * t.toPerm) := by
        rw [show v = s.toPerm * transposition k from rfl, mul_inv_rev, inv_transposition', ← hsimp,
          mul_assoc]
      have hvt : cs.RightWeakLE v t.toPerm := by rw [cs.rightWeakLE_iff, hv_inv]; omega
      have hvb : BlockMono m v :=
        (rightWeakLE_newmanBetaPerm_iff v).mp (hvt.trans t.toPerm_rightWeakLE_newmanBetaPerm)
      let u : NewmanWord m := NewmanWord.ofPerm m v
      have hu_perm : u.toPerm = v := NewmanWord.toPerm_ofPerm m v hvb
      have hnd : ¬ cs.IsRightDescent s.toPerm k := fun hd ↦ by
        have hd' := cs.isRightDescent_iff.mp hd; rw [hsimp] at hd'
        change cs.length v + 1 = cs.length s.toPerm at hd'; omega
      rw [isRightDescent_permCoxeterSystem_iff, not_lt] at hnd
      have hlt_perm : s.toPerm (strand k) < s.toPerm (strandSucc k) :=
        lt_of_le_of_ne hnd (s.toPerm.injective.ne (strand_ne_strandSucc k))
      have hlt_word : s.word (strand k) < s.word (strandSucc k) := by
        have hle_w : s.word (strand k) ≤ s.word (strandSucc k) := by
          simpa [s.blockLabel_toPerm] using blockLabel_monotone m hlt_perm.le
        refine lt_of_le_of_ne hle_w fun heq ↦ ?_
        have hvmono := (blockMono_iff_blockLabel m v).mp hvb
          (by simpa [s.blockLabel_toPerm] using heq) hlt_perm
        rw [show v.symm (s.toPerm (strand k)) = strandSucc k by rw [Equiv.symm_apply_eq]; simp [v],
          show v.symm (s.toPerm (strandSucc k)) = strand k by rw [Equiv.symm_apply_eq]; simp [v]]
          at hvmono
        exact lt_asymm hvmono (Fin.lt_def.mpr (by simp))
      have hstep : NewmanStep s u := ⟨k, hlt_word, by
        ext p; rw [NewmanWord.ofPerm_word, Function.comp_apply,
          show v p = s.toPerm (transposition k p) from rfl,
          ← Function.comp_apply (f := blockLabel m), ← s.word_eq_blockLabel_comp_toPerm,
          ← transposition_eq_swap]; rfl⟩
      have hlen_u : cs.length (u.toPerm⁻¹ * t.toPerm) = d := by rw [hu_perm, hv_inv]; omega
      exact Relation.ReflTransGen.head hstep (ih u t hlen_u (hu_perm ▸ hvt))

/-- Partial order instance on `NewmanWord m` generated by `NewmanStep`. -/
instance NewmanWord.instPartialOrder : PartialOrder (NewmanWord m) where
  le := Relation.ReflTransGen NewmanStep
  le_refl _ := Relation.ReflTransGen.refl
  le_trans _ _ _ := Relation.ReflTransGen.trans
  le_antisymm _ _ hst hts := NewmanWord.toPerm_injective
    ((reflTransGen_newmanStep_iff_rightWeakLE.mp hst).antisymm
      (reflTransGen_newmanStep_iff_rightWeakLE.mp hts))

/-- Definitional unfolding of `≤` on `NewmanWord m`. -/
theorem NewmanWord.le_def (s t : NewmanWord m) :
    (s ≤ t) = Relation.ReflTransGen NewmanStep s t := (rfl)

/-- Comparison `s ≤ t` in `NewmanWord m` is equivalent to `RightWeakLE s.toPerm t.toPerm`. -/
@[simp, grind =] theorem NewmanWord.le_iff_rightWeakLE {s t : NewmanWord m} :
    s ≤ t ↔ (permCoxeterSystem (∑ i, m i)).RightWeakLE s.toPerm t.toPerm :=
  reflTransGen_newmanStep_iff_rightWeakLE

/-- Explicit permutation-inversion criterion for `s ≤ t` in `NewmanWord m`. -/
theorem NewmanWord.le_iff_perm_inversion {s t : NewmanWord m} :
    s ≤ t ↔ ∀ ⦃x y : Fin (∑ i, m i)⦄, x < y →
      s.toPerm.symm y < s.toPerm.symm x → t.toPerm.symm y < t.toPerm.symm x := by
  rw [NewmanWord.le_iff_rightWeakLE, rightWeakLE_permCoxeterSystem_iff]

/-- Strict monotonicity of `invCount` along strict comparisons in `NewmanWord m`. -/
theorem NewmanWord.invCount_lt_of_lt {s t : NewmanWord m} (h : s < t) :
    s.invCount < t.invCount := by
  rw [s.invCount_eq_length_toPerm, t.invCount_eq_length_toPerm]
  exact (NewmanWord.le_iff_rightWeakLE.mp h.le).length_lt_of_ne
    (NewmanWord.toPerm_injective.ne h.ne)

/-- Every `NewmanStep` induces a strict order relation `s < t`. -/
theorem NewmanStep.lt {s t : NewmanWord m} (h : NewmanStep s t) : s < t := by
  refine lt_of_le_of_ne (Relation.ReflTransGen.single h) fun heq ↦ ?_
  have hinv := h.invCount_eq; rw [heq] at hinv; omega

/-- Every `NewmanStep` is a covering relation `CovBy s t`. -/
theorem NewmanStep.covBy {s t : NewmanWord m} (h : NewmanStep s t) : CovBy s t := by
  refine ⟨h.lt, fun u hsu hut ↦ ?_⟩
  have h1 := NewmanWord.invCount_lt_of_lt hsu; have h2 := NewmanWord.invCount_lt_of_lt hut
  have h3 := h.invCount_eq; omega

/-- Covering relations in `NewmanWord m` coincide precisely with `NewmanStep`. -/
@[simp, grind =] theorem covBy_iff_newmanStep {s t : NewmanWord m} :
    CovBy s t ↔ NewmanStep s t := by
  refine ⟨fun hcov ↦ ?_, NewmanStep.covBy⟩
  rcases Relation.ReflTransGen.cases_head hcov.le with rfl | ⟨u, hsu, hut⟩
  · exact False.elim (hcov.lt.ne rfl)
  · rcases hcov.eq_or_eq hsu.lt.le hut with heq | heq
    · exact False.elim (hsu.lt.ne heq.symm)
    · exact heq ▸ hsu

/-- `NewmanWord m` is order-isomorphic to `[1, newmanBetaPerm m]` in `RightWeak`. -/
noncomputable def newmanOrderIsoPermIic {n : ℕ} (m : Fin n → ℕ) :
    NewmanWord m ≃o
      Set.Iic (CoxeterSystem.RightWeak.ofElem
        (cs := permCoxeterSystem (∑ i, m i)) (newmanBetaPerm m)) where
  toFun s := ⟨CoxeterSystem.RightWeak.ofElem s.toPerm, s.toPerm_rightWeakLE_newmanBetaPerm⟩
  invFun x := NewmanWord.ofPerm m x.1.elem
  left_inv s := NewmanWord.ofPerm_toPerm s
  right_inv x := Subtype.ext (CoxeterSystem.RightWeak.ext (NewmanWord.toPerm_ofPerm m x.1.elem
    ((rightWeakLE_newmanBetaPerm_iff x.1.elem).mp x.2)))
  map_rel_iff' := @fun s t ↦
    (CoxeterSystem.RightWeak.le_iff (a := CoxeterSystem.RightWeak.ofElem s.toPerm)
      (b := CoxeterSystem.RightWeak.ofElem t.toPerm)).trans NewmanWord.le_iff_rightWeakLE.symm

/-- Evaluation of `newmanOrderIsoPermIic` recovers `s.toPerm`. -/
@[simp] theorem newmanOrderIsoPermIic_apply_elem (s : NewmanWord m) :
    ((newmanOrderIsoPermIic m s :
      CoxeterSystem.RightWeak (permCoxeterSystem (∑ i, m i))).elem) = s.toPerm := (rfl)

/-- Applying `toPerm` to `(newmanOrderIsoPermIic m).symm x` recovers `x.1.elem`. -/
@[simp] theorem toPerm_newmanOrderIsoPermIic_symm
    (x : Set.Iic (CoxeterSystem.RightWeak.ofElem
      (cs := permCoxeterSystem (∑ i, m i)) (newmanBetaPerm m))) :
    ((newmanOrderIsoPermIic m).symm x).toPerm = x.1.elem :=
  NewmanWord.toPerm_ofPerm m x.1.elem ((rightWeakLE_newmanBetaPerm_iff x.1.elem).mp x.2)

/-- Decidable `≤` relation on `NewmanWord m`. -/
instance NewmanWord.instDecidableLE : DecidableRel ((· ≤ ·) : NewmanWord m → NewmanWord m → Prop) :=
  fun s t ↦ decidable_of_iff
    (∀ x y : Fin (∑ i, m i), x < y →
      s.toPerm.symm y < s.toPerm.symm x → t.toPerm.symm y < t.toPerm.symm x)
    NewmanWord.le_iff_perm_inversion.symm

/-- Decidable `<` relation on `NewmanWord m`. -/
instance NewmanWord.instDecidableLT : DecidableRel ((· < ·) : NewmanWord m → NewmanWord m → Prop) :=
  fun s t ↦ decidable_of_iff (s ≤ t ∧ ¬ t ≤ s) lt_iff_le_not_ge.symm

/-- Locally finite order instance on `NewmanWord m`. -/
instance NewmanWord.instLocallyFiniteOrder : LocallyFiniteOrder (NewmanWord m) :=
  Fintype.toLocallyFiniteOrder

private lemma one_blockMono' : BlockMono m (1 : Equiv.Perm (Fin (∑ i, m i))) :=
  fun i _ _ hj ↦ (finSigmaFinEquiv_mk_lt_mk_same i).mpr hj

private lemma bot_toPerm_eq_one' : (NewmanWord.bot m).toPerm = 1 := by
  rw [(NewmanWord.ext rfl : NewmanWord.bot m = NewmanWord.ofPerm m 1),
    NewmanWord.toPerm_ofPerm m 1 one_blockMono']

/-- Bottom element instance on `NewmanWord m`, given by `NewmanWord.bot m`. -/
instance NewmanWord.instOrderBot : OrderBot (NewmanWord m) where
  bot := NewmanWord.bot m
  bot_le s := by
    rw [NewmanWord.le_iff_rightWeakLE, bot_toPerm_eq_one']
    exact (permCoxeterSystem (∑ i, m i)).one_rightWeakLE s.toPerm

/-- The underlying word of `⊥ : NewmanWord m` is `blockLabel m`. -/
@[simp, grind =] theorem NewmanWord.bot_word : (⊥ : NewmanWord m).word = blockLabel m := (rfl)
/-- The standardized permutation of `⊥ : NewmanWord m` is `1`. -/
@[simp] theorem NewmanWord.bot_toPerm : (⊥ : NewmanWord m).toPerm = 1 := bot_toPerm_eq_one'
/-- `invCount` of `⊥ : NewmanWord m` is `0`. -/
@[simp] theorem NewmanWord.invCount_bot : (⊥ : NewmanWord m).invCount = 0 := by
  rw [NewmanWord.invCount_eq_length_toPerm, NewmanWord.bot_toPerm,
    (permCoxeterSystem (∑ i, m i)).length_one]

/-- A `NewmanWord` has `invCount = 0` iff it equals `⊥`. -/
theorem NewmanWord.invCount_eq_zero_iff (s : NewmanWord m) : s.invCount = 0 ↔ s = ⊥ := by
  rw [s.invCount_eq_length_toPerm, (permCoxeterSystem (∑ i, m i)).length_eq_zero_iff,
    ← NewmanWord.bot_toPerm (m := m)]
  exact NewmanWord.toPerm_injective.eq_iff

/-- Top element instance on `NewmanWord m`, given by `NewmanWord.ofPerm m (newmanBetaPerm m)`. -/
noncomputable instance NewmanWord.instOrderTop : OrderTop (NewmanWord m) where
  top := NewmanWord.ofPerm m (newmanBetaPerm m)
  le_top s := by
    rw [NewmanWord.le_iff_rightWeakLE, NewmanWord.toPerm_ofPerm m _ (newmanBetaPerm_blockMono m)]
    exact s.toPerm_rightWeakLE_newmanBetaPerm

/-- The standardized permutation of `⊤ : NewmanWord m` is `newmanBetaPerm m`. -/
@[simp] theorem NewmanWord.top_toPerm : (⊤ : NewmanWord m).toPerm = newmanBetaPerm m :=
  NewmanWord.toPerm_ofPerm m (newmanBetaPerm m) (newmanBetaPerm_blockMono m)
/-- The underlying word of `⊤ : NewmanWord m` is `blockLabel m ∘ newmanBetaPerm m`. -/
@[simp, grind =] theorem NewmanWord.top_word :
    (⊤ : NewmanWord m).word = blockLabel m ∘ newmanBetaPerm m := (rfl)

/-- Bounded order instance on `NewmanWord m`. -/
noncomputable instance NewmanWord.instBoundedOrder : BoundedOrder (NewmanWord m) where

/-- Join-semilattice instance on `NewmanWord m` transported along `newmanOrderIsoPermIic`. -/
noncomputable instance NewmanWord.instSemilatticeSup : SemilatticeSup (NewmanWord m) where
  sup s t := (newmanOrderIsoPermIic m).symm
    (newmanOrderIsoPermIic m s ⊔ newmanOrderIsoPermIic m t)
  le_sup_left s t := (newmanOrderIsoPermIic m).le_iff_le.mp (by simp [le_sup_left])
  le_sup_right s t := (newmanOrderIsoPermIic m).le_iff_le.mp (by simp [le_sup_right])
  sup_le s t u hsu htu := (newmanOrderIsoPermIic m).le_iff_le.mp (by
    simpa using sup_le ((newmanOrderIsoPermIic m).monotone hsu)
      ((newmanOrderIsoPermIic m).monotone htu))

/-- Meet-semilattice instance on `NewmanWord m` transported along `newmanOrderIsoPermIic`. -/
noncomputable instance NewmanWord.instSemilatticeInf : SemilatticeInf (NewmanWord m) where
  inf s t := (newmanOrderIsoPermIic m).symm
    (newmanOrderIsoPermIic m s ⊓ newmanOrderIsoPermIic m t)
  inf_le_left s t := (newmanOrderIsoPermIic m).le_iff_le.mp (by simp [inf_le_left])
  inf_le_right s t := (newmanOrderIsoPermIic m).le_iff_le.mp (by simp [inf_le_right])
  le_inf s t u hus hut := (newmanOrderIsoPermIic m).le_iff_le.mp (by
    simpa using le_inf ((newmanOrderIsoPermIic m).monotone hus)
      ((newmanOrderIsoPermIic m).monotone hut))

/-- Lattice instance on `NewmanWord m`. -/
noncomputable instance NewmanWord.instLattice : Lattice (NewmanWord m) where

/-- The standardized permutation of `s ⊔ t` in `L(m)` is the right-weak join. -/
@[simp] theorem NewmanWord.sup_toPerm (s t : NewmanWord m) :
    (s ⊔ t).toPerm = (permCoxeterSystem (∑ i, m i)).rightWeakSup s.toPerm t.toPerm := by
  let cs := permCoxeterSystem (∑ i, m i)
  refine ((cs.rightWeakSup_eq_iff).mpr ⟨NewmanWord.le_iff_rightWeakLE.mp le_sup_left,
    NewmanWord.le_iff_rightWeakLE.mp le_sup_right, fun w hsw htw ↦ ?_⟩).symm
  let w' := cs.rightWeakInf w (newmanBetaPerm m)
  let x : Set.Iic (CoxeterSystem.RightWeak.ofElem (cs := cs) (newmanBetaPerm m)) :=
    ⟨CoxeterSystem.RightWeak.ofElem w', cs.rightWeakInf_le_right w (newmanBetaPerm m)⟩
  have hsup : newmanOrderIsoPermIic m s ⊔ newmanOrderIsoPermIic m t ≤ x := sup_le
    (by rw [← Subtype.coe_le_coe, CoxeterSystem.RightWeak.le_iff, newmanOrderIsoPermIic_apply_elem]
        exact cs.le_rightWeakInf hsw s.toPerm_rightWeakLE_newmanBetaPerm)
    (by rw [← Subtype.coe_le_coe, CoxeterSystem.RightWeak.le_iff, newmanOrderIsoPermIic_apply_elem]
        exact cs.le_rightWeakInf htw t.toPerm_rightWeakLE_newmanBetaPerm)
  rw [← (newmanOrderIsoPermIic m).map_sup, ← Subtype.coe_le_coe, CoxeterSystem.RightWeak.le_iff,
    newmanOrderIsoPermIic_apply_elem] at hsup
  exact hsup.trans (cs.rightWeakInf_le_left w (newmanBetaPerm m))

/-- The standardized permutation of `s ⊓ t` in `L(m)` is the right-weak meet. -/
@[simp] theorem NewmanWord.inf_toPerm (s t : NewmanWord m) :
    (s ⊓ t).toPerm = (permCoxeterSystem (∑ i, m i)).rightWeakInf s.toPerm t.toPerm := by
  change ((newmanOrderIsoPermIic m).symm
    (newmanOrderIsoPermIic m s ⊓ newmanOrderIsoPermIic m t)).toPerm = _
  rw [toPerm_newmanOrderIsoPermIic_symm, Set.Iic.coe_inf, CoxeterSystem.RightWeak.inf_elem,
    newmanOrderIsoPermIic_apply_elem, newmanOrderIsoPermIic_apply_elem]

/-- Canonical order embedding `Barcode m hm ↪o NewmanWord m`. -/
def Barcode.toNewmanWord {n : ℕ} {m : Fin n → ℕ} {hm : ∀ i, 0 < m i} :
    Barcode m hm ↪o NewmanWord m where
  toFun s := ⟨s.word, s.count_eq'⟩
  inj' _ _ h := Barcode.ext (congrArg NewmanWord.word h)
  map_rel_iff' := @fun s t ↦ by
    have hs : (⟨s.word, s.count_eq'⟩ : NewmanWord m).toPerm = s.toPerm :=
      Equiv.Perm.ext fun _ ↦ rfl
    have ht : (⟨t.word, t.count_eq'⟩ : NewmanWord m).toPerm = t.toPerm :=
      Equiv.Perm.ext fun _ ↦ rfl
    change (⟨s.word, s.count_eq'⟩ : NewmanWord m) ≤ ⟨t.word, t.count_eq'⟩ ↔ s ≤ t
    rw [NewmanWord.le_iff_rightWeakLE, Barcode.le_iff_rightWeakLE, hs, ht]

/-- Underlying word of `Barcode.toNewmanWord s` equals `s.word`. -/
@[simp, grind =] theorem Barcode.toNewmanWord_word {hm : ∀ i, 0 < m i} (s : Barcode m hm) :
    (Barcode.toNewmanWord s).word = s.word := (rfl)

/-- Standardized permutation of `Barcode.toNewmanWord s` equals `s.toPerm`. -/
@[simp] theorem Barcode.toNewmanWord_toPerm {hm : ∀ i, 0 < m i} (s : Barcode m hm) :
    (Barcode.toNewmanWord s).toPerm = s.toPerm := Equiv.Perm.ext fun _ ↦ rfl

/-- Realization of `BL(m)` as the principal order ideal `[⊥, Barcode.toNewmanWord ⊤]` of `L(m)`. -/
noncomputable def barcodeOrderIsoNewmanIic {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 0 < m i) :
    Barcode m hm ≃o Set.Iic (Barcode.toNewmanWord (⊤ : Barcode m hm)) where
  toFun s := ⟨Barcode.toNewmanWord s, Barcode.toNewmanWord.monotone le_top⟩
  invFun x :=
    have hx : (permCoxeterSystem (∑ i, m i)).RightWeakLE x.1.toPerm (betaPerm m hm) := by
      have hx' := NewmanWord.le_iff_rightWeakLE.mp x.2
      rwa [Barcode.toNewmanWord_toPerm, top_toPerm] at hx'
    Barcode.ofPerm m hm x.1.toPerm x.1.toPerm_blockMono
      ((rightWeakLE_betaPerm_iff x.1.toPerm).mp hx).2
  left_inv s := Barcode.ext (by
    change (Barcode.ofPerm m hm _ _ _).word = s.word
    rw [Barcode.ofPerm_word, Barcode.toNewmanWord_toPerm, ← s.word_eq_blockLabel_comp_toPerm])
  right_inv x := Subtype.ext (NewmanWord.ext (by
    change (Barcode.toNewmanWord (Barcode.ofPerm m hm _ _ _)).word = x.1.word
    rw [Barcode.toNewmanWord_word, Barcode.ofPerm_word, ← x.1.word_eq_blockLabel_comp_toPerm]))
  map_rel_iff' := @fun s t ↦ Barcode.toNewmanWord.le_iff_le

end NewmanOrder

/-! ### Join-irreducibles in `L(m)` and Bennett–Birkhoff's formula -/

section BennettBirkhoff

open TauCeti.BraidGroup

/-- In a finite lattice `L`, `SupIrred a` holds iff `a` has a unique lower cover. -/
theorem supIrred_iff_existsUnique_covBy {L : Type*} [Lattice L] [Finite L] {a : L} :
    SupIrred a ↔ ∃! r : L, r ⋖ a := by
  refine ⟨fun ⟨hmin, hsup⟩ ↦ ?_, fun ⟨r₀, hr₀, huniq⟩ ↦ ⟨fun hmin ↦ ?_, fun b c hbc ↦ ?_⟩⟩
  · have hne : {r : L | r < a}.Nonempty := by
      by_contra hem; apply hmin; intro x hxa
      have hnot : ¬ x < a := fun hx ↦ hem ⟨x, hx⟩
      exact (lt_or_eq_of_le hxa).elim (fun h ↦ absurd h hnot) (fun h ↦ h ▸ le_rfl)
    obtain ⟨r₀, hr₀, hmax⟩ := (Set.toFinite {r : L | r < a}).exists_maximal hne
    have hr₀_cov : r₀ ⋖ a := ⟨hr₀, fun c hc hca ↦ (hmax hca hc.le).not_gt hc⟩
    refine ⟨r₀, hr₀_cov, fun r₁ hr₁ ↦ ?_⟩
    by_contra hne1
    have hsup1 : r₁ ⊔ r₀ = a := by
      have hne_r₁ : r₁ ≠ r₁ ⊔ r₀ := fun heq ↦ by
        have h2 : r₀ ≤ r₁ := heq ▸ le_sup_right
        exact (hr₀_cov.eq_or_eq h2 hr₁.le).elim (fun h ↦ hne1 h) (fun h ↦ hr₁.lt.ne h)
      exact (hr₁.eq_or_eq (lt_of_le_of_ne le_sup_left hne_r₁).le
        (sup_le hr₁.le hr₀_cov.le)).resolve_left hne_r₁.symm
    rcases hsup hsup1 with h1 | h2
    · exact hr₁.lt.ne h1
    · exact hr₀.ne h2
  · exact hr₀.lt.not_ge (hmin hr₀.le)
  · by_contra hnot; push Not at hnot
    have hb : b < a := lt_of_le_of_ne (hbc ▸ le_sup_left) hnot.1
    have hc : c < a := lt_of_le_of_ne (hbc ▸ le_sup_right) hnot.2
    obtain ⟨r₁, hr₁, hmax1⟩ := (Set.toFinite {r : L | b ≤ r ∧ r < a}).exists_maximal ⟨b, le_rfl, hb⟩
    obtain ⟨r₂, hr₂, hmax2⟩ := (Set.toFinite {r : L | c ≤ r ∧ r < a}).exists_maximal ⟨c, le_rfl, hc⟩
    have hc1 : r₁ ⋖ a := ⟨hr₁.2, fun d h1 hda ↦ (hmax1 ⟨hr₁.1.trans h1.le, hda⟩ h1.le).not_gt h1⟩
    have hc2 : r₂ ⋖ a := ⟨hr₂.2, fun d h2 hda ↦ (hmax2 ⟨hr₂.1.trans h2.le, hda⟩ h2.le).not_gt h2⟩
    exact hr₀.lt.not_ge (hbc ▸ sup_le (huniq r₁ hc1 ▸ hr₁.1) (huniq r₂ hc2 ▸ hr₂.1))

private def newmanDescSet {n : ℕ} {m : Fin n → ℕ} (s : NewmanWord m) :
    Finset (Fin ((∑ i, m i) - 1)) :=
  Finset.univ.filter fun k ↦ s.word (strandSucc k) < s.word (strand k)

private def swapDownWord {n : ℕ} {m : Fin n → ℕ} (s : NewmanWord m)
    (k : Fin ((∑ i, m i) - 1)) : NewmanWord m where
  word := s.word ∘ Equiv.swap (strand k) (strandSucc k)
  count_eq' i := by
    rw [← s.count_eq i]
    exact Finset.card_equiv (Equiv.swap (strand k) (strandSucc k)) fun p ↦ by simp

private lemma newmanStep_swapDownWord {n : ℕ} {m : Fin n → ℕ} (s : NewmanWord m)
    {k : Fin ((∑ i, m i) - 1)} (hk : s.word (strandSucc k) < s.word (strand k)) :
    NewmanStep (swapDownWord s k) s :=
  ⟨k, by simpa [swapDownWord] using hk, by ext p; simp [swapDownWord, Function.comp_apply]⟩

private lemma swapDownWord_ne_of_lt {n : ℕ} {m : Fin n → ℕ} (s : NewmanWord m)
    {k₁ k₂ : Fin ((∑ i, m i) - 1)} (hk₁ : k₁ ∈ newmanDescSet s) (hlt : k₁ < k₂) :
    swapDownWord s k₁ ≠ swapDownWord s k₂ := fun heq ↦ by
  have hs1 : strand k₁ ≠ strand k₂ := fun h ↦ hlt.ne (Fin.ext (by
    simpa [Fin.ext_iff] using congrArg Fin.val h))
  have hs2 : strand k₁ ≠ strandSucc k₂ := fun h ↦ by
    have hv := congrArg Fin.val h; simp only [val_strand, val_strandSucc] at hv
    have hk := Fin.lt_def.mp hlt; omega
  have h1 := congrArg (fun u : NewmanWord m ↦ u.word (strand k₁)) heq
  simp only [swapDownWord, Function.comp_apply, Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne hs1 hs2] at h1
  exact (Finset.mem_filter.mp hk₁).2.ne h1

/-- A word `s : NewmanWord m` is sup-irreducible iff it has exactly one descent. -/
theorem NewmanWord.supIrred_iff_card_desc_eq_one {n : ℕ} {m : Fin n → ℕ} (s : NewmanWord m) :
    SupIrred s ↔ (Finset.univ.filter fun k : Fin ((∑ i, m i) - 1) ↦
      s.word (strandSucc k) < s.word (strand k)).card = 1 := by
  rw [supIrred_iff_existsUnique_covBy]
  change (∃! r, CovBy r s) ↔ (newmanDescSet s).card = 1
  simp only [covBy_iff_newmanStep]
  constructor
  · rintro ⟨r, ⟨k, hk, hword⟩, huniq⟩
    have hreq : r = swapDownWord s k := NewmanWord.ext (funext fun p ↦ by
      have hw := congrFun hword (Equiv.swap (strand k) (strandSucc k) p)
      simp [swapDownWord, hw])
    have hkmem : k ∈ newmanDescSet s := Finset.mem_filter.mpr ⟨Finset.mem_univ k, by
      have h1 := congrFun hword (strand k); have h2 := congrFun hword (strandSucc k)
      simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] at h1 h2
      rw [h1, h2]; exact hk⟩
    refine Finset.card_eq_one.mpr ⟨k, Finset.eq_singleton_iff_unique_mem.mpr ⟨hkmem, fun j hj ↦ ?_⟩⟩
    by_contra hne
    have heq_r : swapDownWord s j = swapDownWord s k :=
      (huniq _ (newmanStep_swapDownWord s (Finset.mem_filter.mp hj).2)).trans hreq
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact swapDownWord_ne_of_lt s hj hlt heq_r
    · exact swapDownWord_ne_of_lt s hkmem hlt heq_r.symm
  · intro hcard
    obtain ⟨k, hk_eq⟩ := Finset.card_eq_one.mp hcard
    have hkmem : k ∈ newmanDescSet s := by rw [hk_eq]; exact Finset.mem_singleton_self k
    refine ⟨swapDownWord s k, newmanStep_swapDownWord s (Finset.mem_filter.mp hkmem).2, ?_⟩
    rintro r ⟨j, hj, hword⟩
    have hjmem : j ∈ newmanDescSet s := Finset.mem_filter.mpr ⟨Finset.mem_univ j, by
      have h1 := congrFun hword (strand j); have h2 := congrFun hword (strandSucc j)
      simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] at h1 h2
      rw [h1, h2]; exact hj⟩
    rw [hk_eq, Finset.mem_singleton] at hjmem; subst hjmem
    exact NewmanWord.ext (funext fun p ↦ by
      have hw := congrFun hword (Equiv.swap (strand j) (strandSucc j) p)
      simp [swapDownWord, hw])

/-- Decidable `SupIrred` predicate on `NewmanWord m`. -/
instance NewmanWord.instDecidablePredSupIrred {n : ℕ} (m : Fin n → ℕ) :
    DecidablePred (SupIrred : NewmanWord m → Prop) :=
  fun s ↦ decidable_of_iff _ (s.supIrred_iff_card_desc_eq_one).symm

/-- Predicate characterizing prefix count vectors of `NewmanWord.bot m`. -/
def NewmanWord.IsPrefixVec {n : ℕ} (m x : Fin n → ℕ) : Prop :=
  (∀ i, x i ≤ m i) ∧ ∀ ⦃i₁ i₂ : Fin n⦄, i₁ < i₂ → 0 < x i₂ → x i₁ = m i₁

/-- Definitional unfolding of `NewmanWord.IsPrefixVec`. -/
theorem NewmanWord.isPrefixVec_def {n : ℕ} (m x : Fin n → ℕ) :
    NewmanWord.IsPrefixVec m x =
      ((∀ i, x i ≤ m i) ∧ ∀ ⦃i₁ i₂ : Fin n⦄, i₁ < i₂ → 0 < x i₂ → x i₁ = m i₁) := (rfl)

/-- Decidable instance for `NewmanWord.IsPrefixVec m`. -/
instance NewmanWord.instDecidablePredIsPrefixVec {n : ℕ} (m : Fin n → ℕ) :
    DecidablePred (NewmanWord.IsPrefixVec m) := fun x ↦ inferInstanceAs (Decidable
  ((∀ i, x i ≤ m i) ∧ ∀ i₁ i₂ : Fin n, i₁ < i₂ → 0 < x i₂ → x i₁ = m i₁))

/-- Index arithmetic helper for the suffix block of `NewmanWord.joinIrredWord`. -/
theorem joinIrredWord_sub_lt {n : ℕ} {m x : Fin n → ℕ} (hx : ∀ i, x i ≤ m i)
    {p : ℕ} (hp : p < ∑ i, m i) (hle : ∑ i, x i ≤ p) : p - ∑ i, x i < ∑ i, (m i - x i) := by
  have hsum : ∑ i, x i + ∑ i, (m i - x i) = ∑ i, m i := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ Nat.add_sub_of_le (hx i)
  omega

private lemma prefixCount_sum {n M : ℕ} (w : Fin M → Fin n) {L : ℕ} (hL : L ≤ M) :
    ∑ i : Fin n, (Finset.univ.filter fun p : Fin M ↦ p.1 < L ∧ w p = i).card = L := by
  rw [← Finset.card_biUnion (fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun p hp1 hp2 ↦
    hij ((Finset.mem_filter.mp hp1).2.2.symm.trans (Finset.mem_filter.mp hp2).2.2))]
  have heq : (Finset.univ.biUnion fun i : Fin n ↦
      Finset.univ.filter fun p : Fin M ↦ p.1 < L ∧ w p = i) =
      Finset.univ.filter fun p : Fin M ↦ p.1 < L := by ext p; simp
  rw [heq]
  calc (Finset.univ.filter fun p : Fin M ↦ p.1 < L).card
      = (Finset.univ : Finset (Fin L)).card := Finset.card_bij
          (fun p hp ↦ (⟨p.1, (Finset.mem_filter.mp hp).2⟩ : Fin L))
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
          (fun q _ ↦ ⟨⟨q.1, lt_of_lt_of_le q.2 hL⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩, rfl⟩)
    _ = L := Fintype.card_fin L

private lemma eq_blockLabel_of_monotone {n L : ℕ} (y : Fin n → ℕ) (f : Fin L → Fin n)
    (hmono : Monotone f) (hcard : ∀ i, (Finset.univ.filter fun p : Fin L ↦ f p = i).card = y i)
    (hsum : ∑ i : Fin n, y i = L) : f = blockLabel y ∘ finCongr hsum.symm := by
  ext p; set i := f p
  set r := (Finset.univ.filter fun q : Fin L ↦ q < p ∧ f q = i).card
  have hr_lt : r < y i := by
    rw [← hcard i]
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun q hq ↦ ?_, fun heq ↦ ?_⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢; exact hq.2
    · have hp : p ∈ Finset.univ.filter fun q ↦ f q = i :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ p, rfl⟩
      rw [← heq] at hp; exact (Finset.mem_filter.mp hp).2.1.false
  have hpart : Finset.univ.filter (fun q : Fin L ↦ q < p) =
      (Finset.univ.filter fun q : Fin L ↦ f q < i) ∪
      (Finset.univ.filter fun q : Fin L ↦ q < p ∧ f q = i) := by
    ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    exact ⟨fun hqp ↦ (lt_or_eq_of_le (hmono hqp.le)).imp id fun heq ↦ ⟨hqp, heq⟩,
      fun h ↦ h.elim (fun hqf ↦ not_le.mp fun hpq ↦ hqf.not_ge (hmono hpq)) And.left⟩
  have hdisj : Disjoint (Finset.univ.filter fun q : Fin L ↦ f q < i)
      (Finset.univ.filter fun q : Fin L ↦ q < p ∧ f q = i) := by
    rw [Finset.disjoint_left]; intro q h1 h2
    exact ((Finset.mem_filter.mp h1).2).ne ((Finset.mem_filter.mp h2).2.2)
  have hcard_lt : (Finset.univ.filter fun q : Fin L ↦ f q < i).card = ∑ j ∈ Finset.Iio i, y j := by
    rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.Iio i) fun q hq ↦ by
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
        at hq ⊢; exact hq]
    refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [← hcard j]; congr 1; ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    intro hqj; rw [hqj]; exact Finset.mem_Iio.mp hj
  have hlt_p : (Finset.univ.filter fun q : Fin L ↦ q < p).card = p.1 := by
    rw [← Fin.card_Iio p]; congr 1; ext q; simp
  have hval : (p : ℕ) = ∑ j ∈ Finset.Iio i, y j + r := by
    have hc := congrArg Finset.card hpart
    rw [hlt_p, Finset.card_union_of_disjoint hdisj, hcard_lt] at hc; exact hc
  have hfin : finCongr hsum.symm p = finSigmaFinEquiv ⟨i, ⟨r, hr_lt⟩⟩ := by
    apply Fin.ext; rw [finCongr_apply, Fin.val_cast, val_finSigmaFinEquiv_eq_sum_Iio]; exact hval
  rw [Function.comp_apply, hfin, blockLabel_finSigmaFinEquiv]

private lemma joinIrredWord_count_eq {n : ℕ} (m x : Fin n → ℕ) (hx : ∀ i, x i ≤ m i)
    (i : Fin n) :
    let w : Fin (∑ r, m r) → Fin n := fun p ↦
      if hp : p.1 < ∑ r, x r then blockLabel x ⟨p.1, hp⟩
      else blockLabel (fun r ↦ m r - x r)
        ⟨p.1 - ∑ r, x r, joinIrredWord_sub_lt hx p.2 (not_lt.mp hp)⟩
    (Finset.univ.filter fun p : Fin (∑ r, m r) ↦ w p = i).card = m i := by
  intro w
  let L := ∑ r, x r
  let S1 := Finset.univ.filter fun p : Fin (∑ r, m r) ↦ p.1 < L ∧ w p = i
  let S2 := Finset.univ.filter fun p : Fin (∑ r, m r) ↦ L ≤ p.1 ∧ w p = i
  have hsum : L + ∑ r, (m r - x r) = ∑ r, m r := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun r _ ↦ Nat.add_sub_of_le (hx r)
  have hunion : Finset.univ.filter (fun p : Fin (∑ r, m r) ↦ w p = i) = S1 ∪ S2 := by
    ext p; simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    exact ⟨fun hp ↦ (lt_or_ge p.1 L).imp (fun h ↦ ⟨h, hp⟩) (fun h ↦ ⟨h, hp⟩),
      fun h ↦ h.elim And.right And.right⟩
  have hdisj : Disjoint S1 S2 := Finset.disjoint_left.mpr fun p h1 h2 ↦
    ((Finset.mem_filter.mp h1).2.1).not_ge (Finset.mem_filter.mp h2).2.1
  have hc1 : S1.card = x i := by
    rw [← card_filter_blockLabel x i]
    refine Finset.card_bij (fun p hp ↦ ⟨p.1, (Finset.mem_filter.mp hp).2.1⟩) (fun p hp ↦ ?_)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h)) (fun q hq ↦ ?_)
    · have hp' := (Finset.mem_filter.mp hp).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp [w] at hp'; split_ifs at hp' with hlt
      · exact hp'.2
      · exact absurd hp'.1 hlt
    · refine ⟨⟨q.1, by have := q.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2, ?_⟩, rfl⟩
      dsimp [w]; split_ifs with hlt
      · exact (Finset.mem_filter.mp hq).2
      · exact absurd q.2 hlt
  have hc2 : S2.card = m i - x i := by
    rw [← card_filter_blockLabel (fun r ↦ m r - x r) i]
    refine Finset.card_bij (fun p hp ↦
        ⟨p.1 - L, joinIrredWord_sub_lt hx p.2 (Finset.mem_filter.mp hp).2.1⟩)
      (fun p hp ↦ ?_) (fun p₁ h1 p₂ h2 h ↦ ?_) (fun q hq ↦ ?_)
    · have hp' := (Finset.mem_filter.mp hp).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp [w] at hp'; split_ifs at hp' with hlt
      · exact absurd hlt hp'.1.not_gt
      · exact hp'.2
    · have h1' := (Finset.mem_filter.mp h1).2.1; have h2' := (Finset.mem_filter.mp h2).2.1
      have hv := Fin.mk.inj h; exact Fin.ext (by omega)
    · have hq' := (Finset.mem_filter.mp hq).2
      refine ⟨⟨L + q.1, by have := q.2; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right L q.1, ?_⟩,
        Fin.ext (by dsimp; omega)⟩
      dsimp [w]; split_ifs with hlt
      · exact absurd hlt (Nat.not_lt.mpr (Nat.le_add_right L q.1))
      · convert hq' using 2; ext; dsimp; omega
  rw [hunion, Finset.card_union_of_disjoint hdisj, hc1, hc2, Nat.add_sub_of_le (hx i)]

/-- Split word `1^{x₁} ⋯ n^{xₙ} 1^{m₁-x₁} ⋯ n^{mₙ-xₙ} : NewmanWord m` associated with a prefix
count vector `x ≤ m`. -/
def NewmanWord.joinIrredWord {n : ℕ} (m x : Fin n → ℕ) (hx : ∀ i, x i ≤ m i) : NewmanWord m where
  word p := if hp : p.1 < ∑ i, x i then blockLabel x ⟨p.1, hp⟩
    else blockLabel (fun i ↦ m i - x i)
      ⟨p.1 - ∑ i, x i, by exact joinIrredWord_sub_lt hx p.2 (not_lt.mp hp)⟩
  count_eq' := by exact joinIrredWord_count_eq m x hx

/-- Evaluation of `NewmanWord.joinIrredWord m x hx` on prefix indices `p.1 < ∑ i, x i`. -/
theorem NewmanWord.joinIrredWord_lt {n : ℕ} (m x : Fin n → ℕ) (hx : ∀ i, x i ≤ m i)
    {p : Fin (∑ i, m i)} (hp : p.1 < ∑ i, x i) :
    (NewmanWord.joinIrredWord m x hx).word p = blockLabel x ⟨p.1, hp⟩ := by
  dsimp [NewmanWord.joinIrredWord]; split_ifs; rfl

/-- Evaluation of `NewmanWord.joinIrredWord m x hx` on suffix indices `∑ i, x i ≤ p.1`. -/
theorem NewmanWord.joinIrredWord_ge {n : ℕ} (m x : Fin n → ℕ) (hx : ∀ i, x i ≤ m i)
    {p : Fin (∑ i, m i)} (hp : ∑ i, x i ≤ p.1) :
    (NewmanWord.joinIrredWord m x hx).word p =
      blockLabel (fun i ↦ m i - x i) ⟨p.1 - ∑ i, x i, joinIrredWord_sub_lt hx p.2 hp⟩ := by
  dsimp [NewmanWord.joinIrredWord]
  split_ifs with h
  · exact absurd h (not_lt.mpr hp)
  · rfl

private lemma prefixCount_joinIrredWord {n : ℕ} (m x : Fin n → ℕ) (hx : ∀ i, x i ≤ m i)
    (i : Fin n) :
    (Finset.univ.filter fun p : Fin (∑ r, m r) ↦
      p.1 < ∑ r, x r ∧ (NewmanWord.joinIrredWord m x hx).word p = i).card = x i := by
  rw [← card_filter_blockLabel x i]
  refine Finset.card_bij (fun p hp ↦ ⟨p.1, (Finset.mem_filter.mp hp).2.1⟩) (fun p hp ↦ ?_)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h)) (fun q hq ↦ ?_)
  · have hp' := (Finset.mem_filter.mp hp).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [← NewmanWord.joinIrredWord_lt m x hx hp'.1]; exact hp'.2
  · refine ⟨⟨q.1, lt_of_lt_of_le q.2 (Finset.sum_le_sum fun r _ ↦ hx r)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2, ?_⟩, rfl⟩
    rw [NewmanWord.joinIrredWord_lt m x hx q.2]; exact (Finset.mem_filter.mp hq).2

private lemma botPrefixVec_spec {n : ℕ} (m : Fin n → ℕ) (L : ℕ) (hL : L ≤ ∑ i, m i) :
    let v : Fin n → ℕ := fun i ↦
      (Finset.univ.filter fun p : Fin (∑ k, m k) ↦ p.1 < L ∧ blockLabel m p = i).card
    NewmanWord.IsPrefixVec m v ∧ ∑ i : Fin n, v i = L := by
  intro v
  refine ⟨⟨fun i ↦ ?_, fun i₁ i₂ hi hpos ↦ ?_⟩, prefixCount_sum (blockLabel m) hL⟩
  · rw [← card_filter_blockLabel m i]
    exact Finset.card_le_card fun p hp ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp.2
  · obtain ⟨p₂, hp₂⟩ := Finset.card_pos.mp hpos
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₂
    rw [← card_filter_blockLabel m i₁]; dsimp [v]; congr 1; ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    intro hp; refine lt_trans ?_ hp₂.1
    rw [← finSigmaFinEquiv.apply_symm_apply p, ← finSigmaFinEquiv.apply_symm_apply p₂]
    rcases hx : finSigmaFinEquiv.symm p with ⟨a, b⟩
    rcases hy : finSigmaFinEquiv.symm p₂ with ⟨c, d⟩
    have ha : a = i₁ := by rw [blockLabel_def, hx] at hp; exact hp
    have hc : c = i₂ := by rw [blockLabel_def, hy] at hp₂; exact hp₂.2
    subst ha; subst hc; exact finSigmaFinEquiv_mk_lt_mk_of_lt hi b d

private lemma isPrefixVec_iff_exists_botPrefixVec {n : ℕ} (m x : Fin n → ℕ) :
    NewmanWord.IsPrefixVec m x ↔ ∃ L : Fin (∑ i, m i + 1), x = fun i ↦
      (Finset.univ.filter fun p : Fin (∑ k, m k) ↦ p.1 < L.1 ∧ blockLabel m p = i).card := by
  constructor
  · intro ⟨hx, hpref⟩
    have hle : ∑ i, x i ≤ ∑ i, m i := Finset.sum_le_sum fun i _ ↦ hx i
    refine ⟨⟨∑ i, x i, Nat.lt_succ_of_le hle⟩, funext fun i ↦ ?_⟩
    have hmono : Monotone (NewmanWord.joinIrredWord m x hx).word := by
      intro p q hpq
      by_cases hq : q.1 < ∑ r, x r
      · have hp := lt_of_le_of_lt (Fin.le_def.mp hpq) hq
        rw [NewmanWord.joinIrredWord_lt m x hx hp, NewmanWord.joinIrredWord_lt m x hx hq]
        exact blockLabel_monotone x hpq
      · by_cases hp : p.1 < ∑ r, x r
        · rw [NewmanWord.joinIrredWord_lt m x hx hp,
            NewmanWord.joinIrredWord_ge m x hx (not_lt.mp hq)]
          set a := blockLabel x ⟨p.1, hp⟩
          set b := blockLabel (fun r ↦ m r - x r)
            ⟨q.1 - ∑ r, x r, joinIrredWord_sub_lt hx q.2 (not_lt.mp hq)⟩
          have ha_pos : 0 < x a := by
            rw [← card_filter_blockLabel x a]
            exact Finset.card_pos.mpr ⟨⟨p.1, hp⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
          have hb_pos : 0 < m b - x b := by
            rw [← card_filter_blockLabel (fun r ↦ m r - x r) b]
            exact Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
          by_contra hlt; have hxm := hpref (not_le.mp hlt) ha_pos; omega
        · rw [NewmanWord.joinIrredWord_ge m x hx (not_lt.mp hp),
            NewmanWord.joinIrredWord_ge m x hx (not_lt.mp hq)]
          exact blockLabel_monotone (fun r ↦ m r - x r) (Fin.mk_le_mk.mpr (by omega))
    have hsw : (NewmanWord.joinIrredWord m x hx).word = blockLabel m := by
      simpa using eq_blockLabel_of_monotone m (NewmanWord.joinIrredWord m x hx).word hmono
        (NewmanWord.joinIrredWord m x hx).count_eq' rfl
    rw [← prefixCount_joinIrredWord m x hx i, hsw]
  · rintro ⟨L, rfl⟩; exact (botPrefixVec_spec m L.1 (Nat.lt_succ_iff.mp L.2)).1

private lemma exists_witness_of_not_isPrefixVec {n : ℕ} {m x : Fin n → ℕ}
    (hx : ∀ i, x i ≤ m i) (hnp : ¬ NewmanWord.IsPrefixVec m x) :
    ∃ i₁ i₂ : Fin n, i₁ < i₂ ∧ x i₁ < m i₁ ∧ 0 < x i₂ := by
  by_contra hnot
  exact hnp ⟨hx, fun i₁ i₂ hi hpos ↦ le_antisymm (hx i₁)
    (not_lt.mp fun hlt ↦ hnot ⟨i₁, i₂, hi, hlt, hpos⟩)⟩

private lemma newmanDescSet_joinIrredWord {n : ℕ} (m x : Fin n → ℕ) (hx : ∀ i, x i ≤ m i)
    (hnp : ¬ NewmanWord.IsPrefixVec m x) :
    ∃ hL : ∑ i, x i - 1 < (∑ i, m i) - 1,
      0 < ∑ i, x i ∧ newmanDescSet (NewmanWord.joinIrredWord m x hx) = {⟨∑ i, x i - 1, hL⟩} := by
  obtain ⟨a, b, hab, ha, hb⟩ := exists_witness_of_not_isPrefixVec hx hnp
  have hL_pos : 0 < ∑ i, x i :=
    lt_of_lt_of_le hb (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ b))
  have hL_lt : ∑ i, x i < ∑ i, m i := Finset.sum_lt_sum (fun i _ ↦ hx i) ⟨a, Finset.mem_univ a, ha⟩
  have hL : ∑ i, x i - 1 < (∑ i, m i) - 1 := by omega
  refine ⟨hL, hL_pos, ?_⟩
  let k₀ : Fin ((∑ i, m i) - 1) := ⟨∑ i, x i - 1, hL⟩
  have hk₀_desc : (NewmanWord.joinIrredWord m x hx).word (strandSucc k₀) <
      (NewmanWord.joinIrredWord m x hx).word (strand k₀) := by
    have h1 : (strand k₀ : ℕ) < ∑ i, x i := by simp [k₀]; omega
    have h2 : ∑ i, x i ≤ (strandSucc k₀ : ℕ) := by simp [k₀]; omega
    rw [NewmanWord.joinIrredWord_lt m x hx h1, NewmanWord.joinIrredWord_ge m x hx h2]
    have hne_x : (Finset.univ.filter fun i : Fin n ↦ 0 < x i).Nonempty :=
      ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩⟩
    have hne_mx : (Finset.univ.filter fun i : Fin n ↦ 0 < m i - x i).Nonempty :=
      ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, by omega⟩⟩
    let i₂ := (Finset.univ.filter fun i : Fin n ↦ 0 < x i).max' hne_x
    let i₁ := (Finset.univ.filter fun i : Fin n ↦ 0 < m i - x i).min' hne_mx
    have hi₂_pos : 0 < x i₂ := (Finset.mem_filter.mp (Finset.max'_mem _ hne_x)).2
    have hi₁_pos : 0 < m i₁ - x i₁ := (Finset.mem_filter.mp (Finset.min'_mem _ hne_mx)).2
    have hzero2 : ∑ j ∈ Finset.Ioi i₂, x j = 0 := Finset.sum_eq_zero fun j hj ↦ by
      by_contra hnz; exact (Finset.mem_Ioi.mp hj).not_ge
        (Finset.le_max' _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, Nat.pos_of_ne_zero hnz⟩))
    have hzero1 : ∑ j ∈ Finset.Iio i₁, (m j - x j) = 0 := Finset.sum_eq_zero fun j hj ↦ by
      by_contra hnz; exact (Finset.mem_Iio.mp hj).not_ge
        (Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, Nat.pos_of_ne_zero hnz⟩))
    have hsum_x : ∑ j ∈ Finset.Iio i₂, x j + x i₂ + ∑ j ∈ Finset.Ioi i₂, x j = ∑ j, x j := by
      have hdisj : Disjoint (Finset.Iio i₂) (Finset.Ioi i₂) :=
        Finset.disjoint_left.mpr fun j hj1 hj2 ↦
          (Finset.mem_Iio.mp hj1).not_gt (Finset.mem_Ioi.mp hj2)
      have hun : insert i₂ (Finset.Iio i₂ ∪ Finset.Ioi i₂) = Finset.univ := by
        ext j; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_Iio, Finset.mem_Ioi,
          Finset.mem_univ, iff_true]; exact eq_or_ne j i₂ |>.imp id lt_or_gt_of_ne
      rw [add_right_comm, ← Finset.sum_union hdisj, add_comm _ (x i₂),
        ← Finset.sum_insert (by simp), hun]
    have hval0 : finSigmaFinEquiv ⟨i₂, ⟨x i₂ - 1, Nat.sub_lt hi₂_pos zero_lt_one⟩⟩ =
        ⟨(strand k₀ : ℕ), h1⟩ := by
      apply Fin.ext; rw [val_finSigmaFinEquiv_eq_sum_Iio]
      dsimp only [Fin.val_cast]; simp only [k₀, val_strand]; omega
    have hval1 : finSigmaFinEquiv ⟨i₁, ⟨0, hi₁_pos⟩⟩ =
        ⟨(strandSucc k₀ : ℕ) - ∑ i, x i, joinIrredWord_sub_lt hx (strandSucc k₀).2 h2⟩ := by
      apply Fin.ext; rw [val_finSigmaFinEquiv_eq_sum_Iio]
      dsimp only; rw [hzero1, zero_add]; simp only [k₀, val_strandSucc]; omega
    rw [← hval0, ← hval1, blockLabel_finSigmaFinEquiv, blockLabel_finSigmaFinEquiv]
    exact lt_of_le_of_lt (Finset.min'_le _ a (Finset.mem_filter.mpr ⟨Finset.mem_univ a, by omega⟩))
      (lt_of_lt_of_le hab (Finset.le_max' _ b (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩)))
  refine Finset.eq_singleton_iff_unique_mem.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, hk₀_desc⟩, fun j hj ↦ ?_⟩
  have hj_lt := (Finset.mem_filter.mp hj).2
  by_contra hne
  rcases lt_or_gt_of_ne hne with hjk | hkj
  · have h1 : (strand j : ℕ) < ∑ i, x i := by
      have := Fin.lt_def.mp hjk; dsimp [k₀] at this; simp only [val_strand] at this ⊢; omega
    have h2 : (strandSucc j : ℕ) < ∑ i, x i := by
      have := Fin.lt_def.mp hjk; dsimp [k₀] at this; simp only [val_strandSucc] at this ⊢; omega
    rw [NewmanWord.joinIrredWord_lt m x hx h1, NewmanWord.joinIrredWord_lt m x hx h2] at hj_lt
    exact hj_lt.not_ge (blockLabel_monotone x (Fin.mk_le_mk.mpr (by simp)))
  · have h1 : ∑ i, x i ≤ (strand j : ℕ) := by
      have := Fin.lt_def.mp hkj; dsimp [k₀] at this; simp only [val_strand] at this ⊢; omega
    have h2 : ∑ i, x i ≤ (strandSucc j : ℕ) := by
      have := Fin.lt_def.mp hkj; dsimp [k₀] at this; simp only [val_strandSucc] at this ⊢; omega
    rw [NewmanWord.joinIrredWord_ge m x hx h1, NewmanWord.joinIrredWord_ge m x hx h2] at hj_lt
    exact hj_lt.not_ge (blockLabel_monotone (fun r ↦ m r - x r) (Fin.mk_le_mk.mpr (by simp; omega)))

/-- Non-prefix vectors `x ≤ m` yield sup-irreducible words `NewmanWord.joinIrredWord m x hx`. -/
theorem NewmanWord.supIrred_joinIrredWord {n : ℕ} (m x : Fin n → ℕ) (hx : ∀ i, x i ≤ m i)
    (hnp : ¬ NewmanWord.IsPrefixVec m x) : SupIrred (NewmanWord.joinIrredWord m x hx) := by
  rw [NewmanWord.supIrred_iff_card_desc_eq_one]
  obtain ⟨_, _, hdesc⟩ := newmanDescSet_joinIrredWord m x hx hnp
  change (newmanDescSet (NewmanWord.joinIrredWord m x hx)).card = 1
  rw [hdesc, Finset.card_singleton]

/-- `NewmanWord.joinIrredWord` is injective on non-prefix vectors `x ≤ m`. -/
theorem NewmanWord.joinIrredWord_injOn {n : ℕ} (m : Fin n → ℕ) :
    ∀ ⦃x₁ x₂ : Fin n → ℕ⦄ (hx₁ : ∀ i, x₁ i ≤ m i) (hx₂ : ∀ i, x₂ i ≤ m i),
      ¬ NewmanWord.IsPrefixVec m x₁ → ¬ NewmanWord.IsPrefixVec m x₂ →
      NewmanWord.joinIrredWord m x₁ hx₁ = NewmanWord.joinIrredWord m x₂ hx₂ → x₁ = x₂ := by
  intro x₁ x₂ hx₁ hx₂ hnp₁ hnp₂ heq
  obtain ⟨_, hpos1, hd1⟩ := newmanDescSet_joinIrredWord m x₁ hx₁ hnp₁
  obtain ⟨_, hpos2, hd2⟩ := newmanDescSet_joinIrredWord m x₂ hx₂ hnp₂
  have hdeq : newmanDescSet (NewmanWord.joinIrredWord m x₁ hx₁) =
      newmanDescSet (NewmanWord.joinIrredWord m x₂ hx₂) := by rw [heq]
  rw [hd1, hd2, Finset.singleton_inj] at hdeq
  have hsum : ∑ i, x₁ i = ∑ i, x₂ i := by
    have hv := congrArg Fin.val hdeq; dsimp only at hv; omega
  ext i
  rw [← prefixCount_joinIrredWord m x₁ hx₁ i, ← prefixCount_joinIrredWord m x₂ hx₂ i, ← hsum, heq]

private lemma word_mono_of_no_desc {n : ℕ} {m : Fin n → ℕ} (s : NewmanWord m)
    {k : Fin ((∑ i, m i) - 1)} (hk : newmanDescSet s = {k})
    {p q : Fin (∑ i, m i)} (hpq : p ≤ q)
    (hno : ∀ j : Fin ((∑ i, m i) - 1), p.1 ≤ j.1 → j.1 < q.1 → j ≠ k) :
    s.word p ≤ s.word q := by
  suffices H : ∀ d : ℕ, ∀ p : Fin (∑ i, m i), q.1 - p.1 = d → p ≤ q →
      (∀ j : Fin ((∑ i, m i) - 1), p.1 ≤ j.1 → j.1 < q.1 → j ≠ k) → s.word p ≤ s.word q from
    H (q.1 - p.1) p rfl hpq hno
  intro d; induction d with
  | zero =>
    intro p hd hpq _
    have hpq_eq : p = q := Fin.ext (by have := Fin.le_def.mp hpq; omega)
    rw [hpq_eq]
  | succ d ih =>
    intro p hd hpq hno'
    have hlt : p.1 < q.1 := by have := Fin.le_def.mp hpq; omega
    let j : Fin ((∑ i, m i) - 1) := ⟨p.1, by have := q.2; omega⟩
    have hjk : j ≠ k := hno' j (le_refl _) hlt
    have hstep : s.word (strand j) ≤ s.word (strandSucc j) := by
      by_contra hhlt; exact hjk (Finset.mem_singleton.mp (hk ▸ Finset.mem_filter.mpr
        ⟨Finset.mem_univ j, not_le.mp hhlt⟩))
    have hsp : strand j = p := Fin.ext (by simp [j])
    have hnext_le : strandSucc j ≤ q := Fin.le_def.mpr (by simp [j]; omega)
    have hnext_d : q.1 - (strandSucc j).1 = d := by simp [j]; omega
    exact (hsp ▸ hstep).trans (ih (strandSucc j) hnext_d hnext_le
      fun r hr1 hr2 ↦ hno' r (by simp [j] at hr1; omega) hr2)

/-- Every sup-irreducible `s : NewmanWord m` arises as `NewmanWord.joinIrredWord m x hx` for a
unique non-prefix vector `x ≤ m`. -/
theorem NewmanWord.exists_joinIrredWord_eq_of_supIrred {n : ℕ} {m : Fin n → ℕ} {s : NewmanWord m}
    (hs : SupIrred s) :
    ∃ x : Fin n → ℕ, ∃ hx : ∀ i, x i ≤ m i,
      ¬ NewmanWord.IsPrefixVec m x ∧ NewmanWord.joinIrredWord m x hx = s := by
  rw [NewmanWord.supIrred_iff_card_desc_eq_one] at hs
  change (newmanDescSet s).card = 1 at hs
  obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hs
  let x : Fin n → ℕ := fun i ↦
    (Finset.univ.filter fun p : Fin (∑ r, m r) ↦ p.1 < k.1 + 1 ∧ s.word p = i).card
  have hx_le : ∀ i, x i ≤ m i := fun i ↦ by
    rw [← s.count_eq i]
    exact Finset.card_le_card fun p hp ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp.2
  have hsum_x : ∑ i, x i = k.1 + 1 := prefixCount_sum s.word (by have := k.2; omega)
  have hnp : ¬ NewmanWord.IsPrefixVec m x := by
    intro hpref
    have hkmem : k ∈ newmanDescSet s := by rw [hk]; exact Finset.mem_singleton_self k
    have hk_desc : s.word (strandSucc k) < s.word (strand k) := (Finset.mem_filter.mp hkmem).2
    have hx_pos : 0 < x (s.word (strand k)) := Finset.card_pos.mpr
      ⟨strand k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, rfl⟩⟩
    have hx_lt : x (s.word (strandSucc k)) < m (s.word (strandSucc k)) := by
      rw [← s.count_eq (s.word (strandSucc k))]
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun p hp ↦ ?_, fun heq ↦ ?_⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp.2
      · have hmem : strandSucc k ∈ Finset.univ.filter fun p ↦ s.word p = s.word (strandSucc k) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        rw [← heq] at hmem; simp only [Finset.mem_filter, Finset.mem_univ, val_strandSucc,
          true_and] at hmem; exact (lt_irrefl _ hmem.1)
    exact hx_lt.ne (hpref.2 hk_desc hx_pos)
  refine ⟨x, hx_le, hnp, ?_⟩
  apply NewmanWord.ext; funext p
  by_cases hp : p.1 < ∑ i, x i
  · have hp' : p.1 < k.1 + 1 := hsum_x ▸ hp
    let f : Fin (k.1 + 1) → Fin n := fun q ↦ s.word ⟨q.1, by have := k.2; have := q.2; omega⟩
    have hf_mono : Monotone f := fun a b hab ↦
      word_mono_of_no_desc s hk (Fin.mk_le_mk.mpr (Fin.le_def.mp hab)) fun j _ hj2 heq ↦ by
        dsimp at hj2; have hb := b.2; have := congrArg Fin.val heq; omega
    have hf_card : ∀ i, (Finset.univ.filter fun q : Fin (k.1 + 1) ↦ f q = i).card = x i :=
      fun i ↦ Finset.card_bij (fun q hq ↦ ⟨q.1, by have := k.2; have := q.2; omega⟩)
        (fun q hq ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2, (Finset.mem_filter.mp hq).2⟩)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun r hr ↦ ⟨⟨r.1, (Finset.mem_filter.mp hr).2.1⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2.2⟩, rfl⟩)
    rw [NewmanWord.joinIrredWord_lt m x hx_le hp]
    have hres := congrFun (eq_blockLabel_of_monotone x f hf_mono hf_card hsum_x) ⟨p.1, hp'⟩
    rw [Function.comp_apply] at hres
    simpa [f, show finCongr hsum_x.symm ⟨p.1, hp'⟩ = ⟨p.1, hp⟩ from Fin.ext rfl] using hres.symm
  · have hp' : k.1 + 1 ≤ p.1 := by rw [← hsum_x]; exact not_lt.mp hp
    let L2 := ∑ i, (m i - x i)
    have hsum2 : ∑ i, (m i - x i) = L2 := rfl
    have htot : (k.1 + 1) + L2 = ∑ i, m i := by
      rw [← hsum_x, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Nat.add_sub_of_le (hx_le i)
    let g : Fin L2 → Fin n := fun q ↦ s.word ⟨k.1 + 1 + q.1, by have := q.2; omega⟩
    have hg_mono : Monotone g := fun a b hab ↦ word_mono_of_no_desc s hk
      (Fin.mk_le_mk.mpr (by have := Fin.le_def.mp hab; omega)) fun j hj1 _ heq ↦ by
      dsimp at hj1; have := congrArg Fin.val heq; omega
    have hg_card : ∀ i, (Finset.univ.filter fun q : Fin L2 ↦ g q = i).card = m i - x i := fun i ↦ by
      have htot_i : (Finset.univ.filter fun q : Fin L2 ↦ g q = i).card + x i = m i := by
        rw [← s.count_eq i]
        have hdisj : Disjoint
            ((Finset.univ.filter fun q : Fin L2 ↦ g q = i).image
              fun q ↦ ⟨k.1 + 1 + q.1, by have := q.2; omega⟩)
            (Finset.univ.filter fun r : Fin (∑ r, m r) ↦ r.1 < k.1 + 1 ∧ s.word r = i) :=
          Finset.disjoint_left.mpr fun r h1 h2 ↦ by
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
            obtain ⟨q, _, rfl⟩ := h1; exact (Nat.le_add_right (k.1 + 1) q.1).not_gt h2.1
        have hunion : (Finset.univ.filter fun r : Fin (∑ r, m r) ↦ s.word r = i) =
            ((Finset.univ.filter fun q : Fin L2 ↦ g q = i).image
              fun q ↦ ⟨k.1 + 1 + q.1, by have := q.2; omega⟩) ∪
            (Finset.univ.filter fun r : Fin (∑ r, m r) ↦ r.1 < k.1 + 1 ∧ s.word r = i) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_image]
          constructor
          · intro hr; by_cases hlt : r.1 < k.1 + 1
            · exact Or.inr ⟨hlt, hr⟩
            · have hr_ge : k.1 + 1 ≤ r.1 := not_lt.mp hlt
              refine Or.inl ⟨⟨r.1 - (k.1 + 1), by have := r.2; omega⟩, ?_,
                Fin.ext (by dsimp; omega)⟩
              dsimp [g]; convert hr using 2; ext; dsimp; omega
          · rintro (⟨q, hq, rfl⟩ | ⟨_, hr⟩) <;> [exact hq; exact hr]
        rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _
          (fun _ _ h ↦ Fin.ext (by have hv := Fin.mk.inj h; omega))]
      omega
    rw [NewmanWord.joinIrredWord_ge m x hx_le (not_lt.mp hp)]
    have hq_lt : p.1 - (k.1 + 1) < L2 := by have := p.2; omega
    have hres := congrFun (eq_blockLabel_of_monotone (fun i ↦ m i - x i) g hg_mono hg_card hsum2)
      ⟨p.1 - (k.1 + 1), hq_lt⟩
    rw [Function.comp_apply] at hres
    have harg2 : (⟨p.1 - ∑ i, x i, joinIrredWord_sub_lt hx_le p.2 (not_lt.mp hp)⟩ :
        Fin (∑ i, (m i - x i))) = finCongr hsum2.symm ⟨p.1 - (k.1 + 1), hq_lt⟩ :=
      Fin.ext (by simp [hsum_x])
    rw [harg2, ← hres]; dsimp [g]; congr 1; ext; dsimp; omega

/-- Bennett–Birkhoff addition identity for the number of sup-irreducible elements in `L(m)`. -/
theorem card_supIrred_newmanWord_add {n : ℕ} (m : Fin n → ℕ) :
    (Finset.univ.filter fun s : NewmanWord m ↦ SupIrred s).card + (∑ i : Fin n, m i + 1) =
      ∏ i : Fin n, (m i + 1) := by
  let box := Fintype.piFinset fun i : Fin n ↦ Finset.range (m i + 1)
  have hbox_mem : ∀ {x : Fin n → ℕ}, x ∈ box ↔ ∀ i, x i ≤ m i := fun {x} ↦ by
    simp [box, Fintype.mem_piFinset, Finset.mem_range]
  have hbox_card : box.card = ∏ i : Fin n, (m i + 1) := by simp [box, Fintype.card_piFinset]
  have hpref_card : (box.filter (NewmanWord.IsPrefixVec m)).card = ∑ i : Fin n, m i + 1 := by
    have hfin : (Finset.univ : Finset (Fin (∑ i, m i + 1))).card = ∑ i, m i + 1 :=
      Fintype.card_fin _
    rw [← hfin]; symm
    refine Finset.card_bij (fun L _ i ↦
        (Finset.univ.filter fun p : Fin (∑ k, m k) ↦ p.1 < L.1 ∧ blockLabel m p = i).card)
      (fun L _ ↦ Finset.mem_filter.mpr ⟨hbox_mem.mpr
        (botPrefixVec_spec m L.1 (Nat.lt_succ_iff.mp L.2)).1.1,
        (botPrefixVec_spec m L.1 (Nat.lt_succ_iff.mp L.2)).1⟩)
      (fun L₁ _ L₂ _ h ↦ Fin.ext (by
        have h1 := (botPrefixVec_spec m L₁.1 (Nat.lt_succ_iff.mp L₁.2)).2
        have h2 := (botPrefixVec_spec m L₂.1 (Nat.lt_succ_iff.mp L₂.2)).2
        rw [← h1, ← h2]; exact congrArg (fun f ↦ ∑ i, f i) h))
      (fun x hx ↦ by
        obtain ⟨L, hL⟩ := (isPrefixVec_iff_exists_botPrefixVec m x).mp (Finset.mem_filter.mp hx).2
        exact ⟨L, Finset.mem_univ _, hL.symm⟩)
  have hunion : box = (box.filter fun x ↦ ¬ NewmanWord.IsPrefixVec m x) ∪
      (box.filter (NewmanWord.IsPrefixVec m)) := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj : Disjoint (box.filter fun x ↦ ¬ NewmanWord.IsPrefixVec m x)
      (box.filter (NewmanWord.IsPrefixVec m)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1 h2
  have hpart := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj, hbox_card, hpref_card] at hpart
  rw [hpart]; congr 1; symm
  refine Finset.card_bij
    (fun x hx ↦ NewmanWord.joinIrredWord m x (hbox_mem.mp (Finset.mem_filter.mp hx).1))
    (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      NewmanWord.supIrred_joinIrredWord m x (hbox_mem.mp (Finset.mem_filter.mp hx).1)
        (Finset.mem_filter.mp hx).2⟩)
    (fun x₁ hx₁ x₂ hx₂ heq ↦ NewmanWord.joinIrredWord_injOn m
      (hbox_mem.mp (Finset.mem_filter.mp hx₁).1) (hbox_mem.mp (Finset.mem_filter.mp hx₂).1)
      (Finset.mem_filter.mp hx₁).2 (Finset.mem_filter.mp hx₂).2 heq)
    (fun s hs ↦ by
      obtain ⟨x, hx, hnp, rfl⟩ :=
        NewmanWord.exists_joinIrredWord_eq_of_supIrred (Finset.mem_filter.mp hs).2
      exact ⟨x, Finset.mem_filter.mpr ⟨hbox_mem.mpr hx, hnp⟩, rfl⟩)

/-- Bennett–Birkhoff's formula: for all `m : Fin n → ℕ`, the number of join-irreducible elements
in the multinomial Newman lattice `L(m)` is `∏ i, (m i + 1) - (∑ i, m i + 1)`. -/
theorem card_supIrred_newmanWord {n : ℕ} (m : Fin n → ℕ) :
    (Finset.univ.filter fun s : NewmanWord m ↦ SupIrred s).card =
      ∏ i : Fin n, (m i + 1) - (∑ i : Fin n, m i + 1) := by
  have h := card_supIrred_newmanWord_add m; omega

end BennettBirkhoff

end Papers.arxiv_2312_08705
