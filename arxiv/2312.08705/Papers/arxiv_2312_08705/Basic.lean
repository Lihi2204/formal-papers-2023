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

public import Papers.arxiv_2312_08705.PermWeak

/-!
# Combinatorial Barcode Lattices: Carrier, Inversions, and Principal Ideal Realization

Let `n : ℕ` and let `m : Fin n → ℕ` be positive multiplicities (`hm : ∀ i, 0 < m i`) with total
length `M = ∑ i : Fin n, m i`. Building on `Papers.arxiv_2312_08705.PermWeak`, this module
develops the genuine carrier and lattice structure of the combinatorial barcode lattice `BL(m)`:

1. **Barcode carrier**: `Barcode m hm`, defined as multiset permutations `word` of
   `1^{m₁} ⋯ n^{mₙ}` whose first occurrences appear in strictly increasing label order, with
   `FunLike`, `Fintype`, `DecidableEq`, `bot`, `Barcode.toPerm`, `Barcode.ofPerm`, and
   `barcodeEquivPermSubtype`.
2. **Inversion statistics**: `Barcode.phi` (`Φ_s(i_j)`) and `Barcode.invCount`, with `phi_zero`,
   `phi_mono`, `phi_le_sum_gt`, `sum_phi_eq_invCount`, and `invCount_eq_length_toPerm`.
3. **Partial order, principal ideal, and lattice structure**: `BarcodeStep`, `PartialOrder`,
   `covBy_iff_barcodeStep`, the principal order ideal isomorphism `barcodeOrderIsoPermIic` onto
   `[1, betaPerm m hm]`, `Lattice`, `BoundedOrder`, `LocallyFiniteOrder`, and Section 2 concrete
   witnesses.

## Main declarations

* `Papers.arxiv_2312_08705.Barcode`, `Papers.arxiv_2312_08705.Barcode.toPerm`,
  `Papers.arxiv_2312_08705.Barcode.ofPerm`,
  `Papers.arxiv_2312_08705.barcodeEquivPermSubtype`: the barcode carrier and permutation
  embedding.
* `Papers.arxiv_2312_08705.Barcode.phi`, `Papers.arxiv_2312_08705.Barcode.invCount`,
  `Papers.arxiv_2312_08705.Barcode.sum_phi_eq_invCount`,
  `Papers.arxiv_2312_08705.Barcode.invCount_eq_length_toPerm`: the `Φ`-vector and inversion
  length identity.
* `Papers.arxiv_2312_08705.BarcodeStep`,
  `Papers.arxiv_2312_08705.covBy_iff_barcodeStep`,
  `Papers.arxiv_2312_08705.barcodeOrderIsoPermIic`: cover relations, principal ideal
  realization, lattice/bounded-order/locally-finite structure, and Section 2 witnesses.

## Source correspondence

`main.tex` (Section 2, lines 179–278; Section 3, lines 287–309):

* Section 2 (`lines 185–191`, `268–277`): `Barcode`, `BarcodeStep`, `Barcode.phi`, `phi_zero`,
  `phi_mono`, `phi_le_sum_gt`, `exampleThreeTwo`, `bl_two_two_two_nontrivial`.
* Section 3, Proposition `\label{principal ideal}` (`lines 290–309`): `barcodeOrderIsoPermIic`,
  `instLattice`, `instBoundedOrder`.

## Formalization Notes

* `main.tex` (Section 2, line 274): for
  `s = 1₁ 2₁ 2₂ 1₂ 2₃ 1₃ ∈ BL(3²)`, the text states `Φ_s(1₂) = 1`, whereas `1₂` is preceded by
  the two entries `2₁` and `2₂` of label `> 1`, so `Φ_s(1₂) = 2` (`exampleThreeTwo_phi`). The
  alternative word `s' = 1₁ 2₁ 1₂ 2₂ 2₃ 1₃` satisfies `Φ_{s'}(1₂) = 1` and `Φ_{s'}(1₃) = 3`
  (`exampleThreeTwoAlt_phi`).
-/

@[expose] public section

namespace Papers.arxiv_2312_08705

/-! ### Barcode carrier and permutation embedding -/

section BarcodeCarrier

/-- A combinatorial barcode in `BL(m)` for positive multiplicities `m : Fin n → ℕ`: a word
`word : Fin (∑ i, m i) → Fin n` containing `m i` copies of each label `i` such that the first
occurrence of `i₁` strictly precedes that of `i₂` whenever `i₁ < i₂`. -/
@[ext]
structure Barcode {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 0 < m i) where
  /-- The underlying word of length `∑ i, m i` over the label alphabet `Fin n`. -/
  word : Fin (∑ i, m i) → Fin n
  /-- Each label `i` appears exactly `m i` times in `word`. -/
  count_eq' : ∀ i : Fin n, (Finset.univ.filter fun p ↦ word p = i).card = m i
  /-- First occurrences of labels appear in strictly increasing order. -/
  firstOcc_strictMono' : ∀ ⦃i₁ i₂ : Fin n⦄, i₁ < i₂ →
    wordFirstOcc word (exists_mem_of_card_eq hm count_eq') i₁ <
      wordFirstOcc word (exists_mem_of_card_eq hm count_eq') i₂

namespace Barcode

variable {n : ℕ} {m : Fin n → ℕ} {hm : ∀ i, 0 < m i}

instance instFunLike : FunLike (Barcode m hm) (Fin (∑ i, m i)) (Fin n) where
  coe := word
  coe_injective _ _ h := Barcode.ext h

/-- Coercing a barcode to a function returns its underlying word `s.word`. -/
@[simp] theorem coe_eq_word (s : Barcode m hm) : (s : Fin (∑ i, m i) → Fin n) = s.word := (rfl)
/-- Every label `i` occurs in `s.word` with multiplicity `m i`. -/
theorem count_eq (s : Barcode m hm) (i : Fin n) :
    (Finset.univ.filter fun p ↦ s.word p = i).card = m i := s.count_eq' i
/-- Every label `i` occurs at least once in `s.word`. -/
theorem exists_pos (s : Barcode m hm) (i : Fin n) : ∃ p : Fin (∑ k, m k), s.word p = i :=
  exists_mem_of_card_eq hm s.count_eq' i
/-- The position of the first occurrence of label `i` in `s`. -/
def firstOcc (s : Barcode m hm) (i : Fin n) : Fin (∑ k, m k) := wordFirstOcc s.word s.exists_pos i
/-- Definitional unfolding of `Barcode.firstOcc`. -/
theorem firstOcc_def (s : Barcode m hm) (i : Fin n) :
    s.firstOcc i = wordFirstOcc s.word s.exists_pos i := (rfl)
/-- Evaluating `s.word` at `s.firstOcc i` yields `i`. -/
@[simp, grind =] theorem word_firstOcc (s : Barcode m hm) (i : Fin n) :
    s.word (s.firstOcc i) = i := word_wordFirstOcc s.word s.exists_pos i
/-- Any occurrence of `i` in `s.word` lies at or after `s.firstOcc i`. -/
theorem firstOcc_le (s : Barcode m hm) {p : Fin (∑ k, m k)} {i : Fin n} (hp : s.word p = i) :
    s.firstOcc i ≤ p := wordFirstOcc_le s.word s.exists_pos hp
/-- `s.firstOcc` is strictly monotone in the label `i`. -/
theorem firstOcc_strictMono (s : Barcode m hm) : StrictMono s.firstOcc := s.firstOcc_strictMono'
/-- Whenever `i₁ < i₂` and `s.word p = i₂`, some earlier position `q < p` has `s.word q = i₁`. -/
theorem exists_lt_of_word_eq (s : Barcode m hm) {i₁ i₂ : Fin n} (hi : i₁ < i₂)
    {p : Fin (∑ k, m k)} (hp : s.word p = i₂) : ∃ q < p, s.word q = i₁ :=
  (wordFirstOcc_lt_iff s.word s.exists_pos i₁ i₂).mp (s.firstOcc_strictMono hi) p hp
/-- Characterization of `s.firstOcc i = p`. -/
theorem firstOcc_eq_iff (s : Barcode m hm) {p : Fin (∑ k, m k)} {i : Fin n} :
    s.firstOcc i = p ↔ s.word p = i ∧ ∀ q < p, s.word q ≠ i :=
  wordFirstOcc_eq_iff s.word s.exists_pos

instance instDecidableEq : DecidableEq (Barcode m hm) := fun s t ↦
  decidable_of_iff (s.word = t.word) Barcode.ext_iff.symm

instance instFintype : Fintype (Barcode m hm) :=
  Fintype.ofEquiv
    {w : Fin (∑ i, m i) → Fin n //
      (∀ i : Fin n, (Finset.univ.filter fun p ↦ w p = i).card = m i) ∧
      (∀ i₁ i₂ : Fin n, i₁ < i₂ → ∀ p : Fin (∑ i, m i), w p = i₂ → ∃ q < p, w q = i₁)}
    { toFun := fun w ↦ ⟨w.1, w.2.1, fun _ _ hi ↦
        (wordFirstOcc_lt_iff w.1 (exists_mem_of_card_eq hm w.2.1) _ _).mpr (w.2.2 _ _ hi)⟩
      invFun := fun s ↦ ⟨s.word, s.count_eq', fun _ _ hi _ hp ↦ s.exists_lt_of_word_eq hi hp⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- The canonical minimum barcode `1^{m₁} ⋯ n^{mₙ}` with labels sorted in nondecreasing order. -/
def bot (m : Fin n → ℕ) (hm : ∀ i, 0 < m i) : Barcode m hm where
  word := blockLabel m
  count_eq' := card_filter_blockLabel m
  firstOcc_strictMono' i₁ i₂ hi := by
    rw [wordFirstOcc_blockLabel m hm i₁, wordFirstOcc_blockLabel m hm i₂]
    exact finSigmaFinEquiv_mk_lt_mk_of_lt hi _ _

instance instInhabited : Inhabited (Barcode m hm) := ⟨bot m hm⟩

/-- Number of positions strictly preceding `k` in `s` that carry the same label as `s.word k`. -/
def rankAt (s : Barcode m hm) (k : Fin (∑ i, m i)) : ℕ :=
  (Finset.univ.filter fun p : Fin (∑ i, m i) ↦ p < k ∧ s.word p = s.word k).card

/-- Definitional unfolding of `Barcode.rankAt`. -/
theorem rankAt_def (s : Barcode m hm) (k : Fin (∑ i, m i)) :
    s.rankAt k = (Finset.univ.filter fun p : Fin (∑ i, m i) ↦ p < k ∧ s.word p = s.word k).card :=
  (rfl)

/-- `s.rankAt k` is strictly bounded by the multiplicity `m (s.word k)`. -/
theorem rankAt_lt (s : Barcode m hm) (k : Fin (∑ i, m i)) : s.rankAt k < m (s.word k) := by
  rw [← s.count_eq (s.word k)]
  refine Finset.card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr ⟨fun p hp ↦ ?_, fun heq ↦ ?_⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp.2
  · have hk : k ∈ Finset.univ.filter fun p ↦ s.word p = s.word k :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ k, rfl⟩
    rw [← heq] at hk; exact (Finset.mem_filter.mp hk).2.1.false

/-- Increasing enumeration of the positions in `s` that carry label `i`. -/
def fiberEmb (s : Barcode m hm) (i : Fin n) : Fin (m i) ↪o Fin (∑ k, m k) :=
  (Finset.univ.filter fun p : Fin (∑ k, m k) ↦ s.word p = i).orderEmbOfFin (s.count_eq i)

/-- Every value of `s.fiberEmb i` has label `i`. -/
@[simp, grind =] theorem word_fiberEmb (s : Barcode m hm) (i : Fin n) (j : Fin (m i)) :
    s.word (s.fiberEmb i j) = i :=
  (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem _ (s.count_eq i) j)).2

private lemma card_filter_lt_fin {k : ℕ} (j : Fin k) :
    (Finset.univ.filter fun q : Fin k ↦ q < j).card = j.1 := by
  rw [← Fin.card_Iio j]; congr 1; ext q; simp

private lemma card_filter_lt_and_word_eq (s : Barcode m hm) (i : Fin n) (j : Fin (m i)) :
    (Finset.univ.filter fun p : Fin (∑ k, m k) ↦
      p < s.fiberEmb i j ∧ s.word p = i).card = j.1 := by
  rw [← card_filter_lt_fin j]; symm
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
theorem fiberEmb_apply_rankAt (s : Barcode m hm) (k : Fin (∑ i, m i)) :
    s.fiberEmb (s.word k) ⟨s.rankAt k, s.rankAt_lt k⟩ = k := by
  obtain ⟨j, hj⟩ := (show k ∈ Set.range (s.fiberEmb (s.word k)) by
    rw [fiberEmb, Finset.range_orderEmbOfFin]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, rfl⟩)
  have hcard := card_filter_lt_and_word_eq s (s.word k) j; rw [hj] at hcard
  rw [show (⟨s.rankAt k, s.rankAt_lt k⟩ : Fin (m (s.word k))) = j from Fin.ext hcard, hj]

/-- `s.rankAt` at `s.fiberEmb i j` equals `j`. -/
theorem rankAt_fiberEmb (s : Barcode m hm) (i : Fin n) (j : Fin (m i)) :
    s.rankAt (s.fiberEmb i j) = j.1 := by
  rw [rankAt, s.word_fiberEmb i j]; exact card_filter_lt_and_word_eq s i j

/-- Canonical standardization permutation `s.toPerm : Equiv.Perm (Fin (∑ i, m i))` mapping
position `k` to `finSigmaFinEquiv ⟨s.word k, s.rankAt k⟩`. -/
def toPerm (s : Barcode m hm) : Equiv.Perm (Fin (∑ i, m i)) where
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
@[simp, grind =] theorem toPerm_apply (s : Barcode m hm) (k : Fin (∑ i, m i)) :
    s.toPerm k = finSigmaFinEquiv ⟨s.word k, ⟨s.rankAt k, s.rankAt_lt k⟩⟩ := (rfl)

/-- Inverse evaluation of `s.toPerm` on `finSigmaFinEquiv ⟨i, j⟩`. -/
@[simp, grind =] theorem toPerm_symm_finSigmaFinEquiv (s : Barcode m hm) (i : Fin n)
    (j : Fin (m i)) : s.toPerm.symm (finSigmaFinEquiv ⟨i, j⟩) = s.fiberEmb i j := by
  change s.fiberEmb (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨i, j⟩)).1
    (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨i, j⟩)).2 = s.fiberEmb i j
  rw [Equiv.symm_apply_apply]

/-- Characterization of `s.toPerm.symm (finSigmaFinEquiv ⟨i, j⟩) = k` without sorting. -/
theorem toPerm_symm_finSigmaFinEquiv_eq_iff (s : Barcode m hm) {i : Fin n} {j : Fin (m i)}
    {k : Fin (∑ r, m r)} :
    s.toPerm.symm (finSigmaFinEquiv ⟨i, j⟩) = k ↔ s.word k = i ∧ s.rankAt k = j.1 := by
  rw [Equiv.symm_apply_eq, toPerm_apply, finSigmaFinEquiv.apply_eq_iff_eq]
  refine ⟨fun h ↦ ⟨(congrArg Sigma.fst h).symm, by cases h; rfl⟩,
    fun ⟨hw, hr⟩ ↦ Sigma.ext hw.symm ((Fin.heq_ext_iff (congrArg m hw.symm)).mpr hr.symm)⟩

/-- Projecting `s.toPerm k` via `blockLabel m` recovers `s.word k`. -/
theorem blockLabel_toPerm (s : Barcode m hm) (k : Fin (∑ i, m i)) :
    blockLabel m (s.toPerm k) = s.word k := by rw [toPerm_apply, blockLabel_finSigmaFinEquiv]

/-- Word recovery formula `s.word = blockLabel m ∘ s.toPerm`. -/
theorem word_eq_blockLabel_comp_toPerm (s : Barcode m hm) :
    s.word = blockLabel m ∘ s.toPerm := funext fun k ↦ (s.blockLabel_toPerm k).symm

/-- `s.toPerm.symm (finSigmaFinEquiv ⟨i, 0⟩)` is the first occurrence `s.firstOcc i`. -/
theorem toPerm_symm_finSigmaFinEquiv_zero (s : Barcode m hm) (i : Fin n) :
    s.toPerm.symm (finSigmaFinEquiv ⟨i, ⟨0, hm i⟩⟩) = s.firstOcc i := by
  rw [toPerm_symm_finSigmaFinEquiv_eq_iff]
  refine ⟨s.word_firstOcc i, Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun p _ ↦ ?_)⟩
  rintro ⟨hp, hpw⟩; exact (s.firstOcc_le (hpw.trans (s.word_firstOcc i))).not_gt hp

/-- `s.toPerm` is block-monotone. -/
theorem toPerm_blockMono (s : Barcode m hm) : BlockMono m s.toPerm := fun i _ _ hj ↦ by
  rw [toPerm_symm_finSigmaFinEquiv, toPerm_symm_finSigmaFinEquiv]
  exact (s.fiberEmb i).lt_iff_lt.mpr hj

/-- `s.toPerm` is first-occurrence monotone. -/
theorem toPerm_firstOccMono (s : Barcode m hm) : FirstOccMono m hm s.toPerm := fun _ _ hi ↦ by
  rw [toPerm_symm_finSigmaFinEquiv_zero, toPerm_symm_finSigmaFinEquiv_zero]
  exact s.firstOcc_strictMono hi

/-- `Barcode.toPerm` is injective. -/
theorem toPerm_injective : Function.Injective (Barcode.toPerm (m := m) (hm := hm)) := by
  intro s t h; ext p; rw [s.word_eq_blockLabel_comp_toPerm, t.word_eq_blockLabel_comp_toPerm, h]

private lemma word_blockLabel_comp_count_eq (m : Fin n → ℕ) (σ : Equiv.Perm (Fin (∑ i, m i)))
    (i : Fin n) :
    (Finset.univ.filter fun p : Fin (∑ k, m k) ↦ (blockLabel m ∘ σ) p = i).card = m i := by
  rw [← card_filter_blockLabel m i]; exact Finset.card_equiv σ fun p ↦ by simp

private lemma wordFirstOcc_blockLabel_comp (m : Fin n → ℕ) (hm : ∀ i, 0 < m i)
    (σ : Equiv.Perm (Fin (∑ i, m i))) (hb : BlockMono m σ) (i : Fin n) :
    wordFirstOcc (blockLabel m ∘ σ)
        (exists_mem_of_card_eq hm (word_blockLabel_comp_count_eq m σ)) i =
      σ.symm (finSigmaFinEquiv ⟨i, ⟨0, hm i⟩⟩) := by
  refine (wordFirstOcc_eq_iff (blockLabel m ∘ σ) _).mpr ⟨by simp, fun q hq hql ↦ ?_⟩
  rcases hsq : finSigmaFinEquiv.symm (σ q) with ⟨i', j'⟩
  have hi' : i' = i := by
    have h := hql; simp only [Function.comp_apply, blockLabel_def, hsq] at h; exact h
  subst hi'
  have hqeq : q = σ.symm (finSigmaFinEquiv ⟨i', j'⟩) := by
    rw [← (by simpa [hsq] using (finSigmaFinEquiv.apply_symm_apply (σ q)).symm :
      σ q = finSigmaFinEquiv ⟨i', j'⟩), Equiv.symm_apply_apply]
  have hle : σ.symm (finSigmaFinEquiv ⟨i', ⟨0, hm i'⟩⟩) ≤ q := by
    rw [hqeq]; rcases Nat.eq_zero_or_pos j'.1 with hj0 | hjpos
    · rw [show (⟨0, hm i'⟩ : Fin (m i')) = j' from Fin.ext hj0.symm]
    · exact (hb (Fin.mk_lt_mk.mpr hjpos)).le
  exact hle.not_gt hq

/-- Construct a barcode in `BL(m)` from a permutation `σ : Equiv.Perm (Fin (∑ i, m i))`
satisfying `BlockMono m σ` and `FirstOccMono m hm σ`. -/
def ofPerm (m : Fin n → ℕ) (hm : ∀ i, 0 < m i) (σ : Equiv.Perm (Fin (∑ i, m i)))
    (hb : BlockMono m σ) (hf : FirstOccMono m hm σ) : Barcode m hm where
  word := blockLabel m ∘ σ
  count_eq' := by exact word_blockLabel_comp_count_eq m σ
  firstOcc_strictMono' i₁ i₂ hi := by
    rw [wordFirstOcc_blockLabel_comp m hm σ hb i₁, wordFirstOcc_blockLabel_comp m hm σ hb i₂]
    exact hf hi

/-- The word of `Barcode.ofPerm m hm σ hb hf` is `blockLabel m ∘ σ`. -/
@[simp, grind =] theorem ofPerm_word (m : Fin n → ℕ) (hm : ∀ i, 0 < m i)
    (σ : Equiv.Perm (Fin (∑ i, m i))) (hb : BlockMono m σ) (hf : FirstOccMono m hm σ) :
    (ofPerm m hm σ hb hf).word = blockLabel m ∘ σ := (rfl)

/-- Round-tripping a permutation `σ` through `Barcode.ofPerm` and `Barcode.toPerm` recovers `σ`. -/
@[simp] theorem toPerm_ofPerm (m : Fin n → ℕ) (hm : ∀ i, 0 < m i)
    (σ : Equiv.Perm (Fin (∑ i, m i))) (hb : BlockMono m σ) (hf : FirstOccMono m hm σ) :
    (ofPerm m hm σ hb hf).toPerm = σ := by
  suffices h : (ofPerm m hm σ hb hf).toPerm.symm = σ.symm from Equiv.symm_bijective.injective h
  apply Equiv.Perm.ext; intro p; rcases hp : finSigmaFinEquiv.symm p with ⟨i, j⟩
  have hpe : p = finSigmaFinEquiv ⟨i, j⟩ := by
    simpa [hp] using (finSigmaFinEquiv.apply_symm_apply p).symm
  rw [hpe, toPerm_symm_finSigmaFinEquiv_eq_iff]; refine ⟨by simp, ?_⟩
  rw [rankAt_def, ofPerm_word, ← card_filter_lt_fin j]; symm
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

/-- Round-tripping a barcode `s` through `Barcode.toPerm` and `Barcode.ofPerm` recovers `s`. -/
@[simp] theorem ofPerm_toPerm (s : Barcode m hm) :
    ofPerm m hm s.toPerm s.toPerm_blockMono s.toPerm_firstOccMono = s :=
  Barcode.ext s.word_eq_blockLabel_comp_toPerm.symm

/-- Equivalence between `Barcode m hm` and the subtype of permutations in `S_M` that are both
`BlockMono` and `FirstOccMono`. -/
def _root_.Papers.arxiv_2312_08705.barcodeEquivPermSubtype {n : ℕ} (m : Fin n → ℕ)
    (hm : ∀ i, 0 < m i) :
    Barcode m hm ≃ {σ : Equiv.Perm (Fin (∑ i, m i)) // BlockMono m σ ∧ FirstOccMono m hm σ} where
  toFun s := ⟨s.toPerm, s.toPerm_blockMono, s.toPerm_firstOccMono⟩
  invFun x := ofPerm m hm x.1 x.2.1 x.2.2
  left_inv s := ofPerm_toPerm s
  right_inv x := Subtype.ext (toPerm_ofPerm m hm x.1 x.2.1 x.2.2)

/-- Coercion of `barcodeEquivPermSubtype m hm s` to `Equiv.Perm` equals `s.toPerm`. -/
@[simp] theorem _root_.Papers.arxiv_2312_08705.barcodeEquivPermSubtype_apply_coe
    (s : Barcode m hm) :
    (barcodeEquivPermSubtype m hm s : Equiv.Perm (Fin (∑ i, m i))) = s.toPerm := (rfl)

/-- Applying `toPerm` after `(barcodeEquivPermSubtype m hm).symm` recovers the permutation. -/
@[simp] theorem _root_.Papers.arxiv_2312_08705.toPerm_barcodeEquivPermSubtype_symm
    (x : {σ : Equiv.Perm (Fin (∑ i, m i)) // BlockMono m σ ∧ FirstOccMono m hm σ}) :
    ((barcodeEquivPermSubtype m hm).symm x).toPerm = x.1 :=
  toPerm_ofPerm m hm x.1 x.2.1 x.2.2

end Barcode

end BarcodeCarrier

/-! ### Inversion vector `Phi` and Coxeter length identity -/

section InversionStats

namespace Barcode

variable {n : ℕ} {m : Fin n → ℕ} {hm : ∀ i, 0 < m i}

/-- `s.phi i j` (`Φ_s(i_j)`) is the number of entries of `s` preceding the `j`-th occurrence of
label `i` whose label is strictly greater than `i`. -/
def phi (s : Barcode m hm) (i : Fin n) (j : Fin (m i)) : ℕ :=
  (Finset.univ.filter fun p : Fin (∑ k, m k) ↦
    p < s.toPerm.symm (finSigmaFinEquiv ⟨i, j⟩) ∧ i < s.word p).card

/-- Definitional unfolding of `Barcode.phi`. -/
theorem phi_def (s : Barcode m hm) (i : Fin n) (j : Fin (m i)) :
    s.phi i j = (Finset.univ.filter fun p : Fin (∑ k, m k) ↦
      p < s.toPerm.symm (finSigmaFinEquiv ⟨i, j⟩) ∧ i < s.word p).card := (rfl)

/-- The first occurrence of any label `i` has `Φ_s(i_1) = 0`. -/
@[simp] theorem phi_zero (s : Barcode m hm) (i : Fin n) : s.phi i ⟨0, hm i⟩ = 0 := by
  rw [phi_def, s.toPerm_symm_finSigmaFinEquiv_zero i, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  rintro p - ⟨hp, hgt⟩; obtain ⟨q, hq, hqw⟩ := s.exists_lt_of_word_eq hgt rfl
  exact (hq.trans hp).not_ge (s.firstOcc_le hqw)

/-- `Φ_s(i_j)` is monotone in the occurrence index `j`. -/
theorem phi_mono (s : Barcode m hm) (i : Fin n) : Monotone (s.phi i) := by
  intro j₁ j₂ hj; rw [phi_def, phi_def]
  refine Finset.card_le_card fun p hp ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  rcases eq_or_lt_of_le hj with rfl | hlt
  · exact hp
  · exact ⟨hp.1.trans (s.toPerm_blockMono hlt), hp.2⟩

/-- `Φ_s(i_j)` is bounded above by the total multiplicity of labels strictly greater than `i`. -/
theorem phi_le_sum_gt (s : Barcode m hm) (i : Fin n) (j : Fin (m i)) :
    s.phi i j ≤ ∑ k ∈ Finset.Ioi i, m k := by
  rw [phi_def]
  have hsub : (Finset.univ.filter fun p : Fin (∑ r, m r) ↦
      p < s.toPerm.symm (finSigmaFinEquiv ⟨i, j⟩) ∧ i < s.word p) ⊆
      Finset.univ.filter fun p : Fin (∑ r, m r) ↦ s.word p ∈ Finset.Ioi i := fun p hp ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_Ioi, true_and] at hp ⊢; exact hp.2
  have hsum : (Finset.univ.filter fun p : Fin (∑ r, m r) ↦ s.word p ∈ Finset.Ioi i).card =
      ∑ k ∈ Finset.Ioi i, m k := by
    rw [Finset.card_eq_sum_card_fiberwise (f := s.word) (t := Finset.Ioi i) fun p hp ↦ by
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp]
    refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [← s.count_eq k]; congr 1; ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    intro hp; rw [hp]; exact hk
  exact (Finset.card_le_card hsub).trans_eq hsum

/-- Any barcode has `Φ_s(i_j) = 0` when no labels exceed `i`. -/
theorem phi_eq_zero_of_Ioi_eq_empty (s : Barcode m hm) {i : Fin n} (hi : Finset.Ioi i = ∅)
    (j : Fin (m i)) : s.phi i j = 0 :=
  Nat.eq_zero_of_le_zero (by simpa [hi] using s.phi_le_sum_gt i j)

/-- Total number of label inversions `(p < q, s.word q < s.word p)` in `s`. -/
def invCount (s : Barcode m hm) : ℕ :=
  (Finset.univ.filter fun pq : Fin (∑ i, m i) × Fin (∑ i, m i) ↦
    pq.1 < pq.2 ∧ s.word pq.2 < s.word pq.1).card

/-- Definitional unfolding of `Barcode.invCount`. -/
theorem invCount_def (s : Barcode m hm) :
    s.invCount = (Finset.univ.filter fun pq : Fin (∑ i, m i) × Fin (∑ i, m i) ↦
      pq.1 < pq.2 ∧ s.word pq.2 < s.word pq.1).card := (rfl)

/-- The sum of all `Φ_s(i_j)` equals the inversion count `s.invCount`. -/
theorem sum_phi_eq_invCount (s : Barcode m hm) :
    ∑ i : Fin n, ∑ j : Fin (m i), s.phi i j = s.invCount := by
  rw [← Fintype.sum_sigma']
  let e : (Σ i : Fin n, Fin (m i)) ≃ Fin (∑ i, m i) := finSigmaFinEquiv.trans s.toPerm.symm
  have he : ∀ p : Σ i : Fin n, Fin (m i), s.word (e p) = p.1 := fun ⟨i, j⟩ ↦ by
    simp only [e, Equiv.trans_apply, toPerm_symm_finSigmaFinEquiv, word_fiberEmb]
  calc ∑ p : Σ i : Fin n, Fin (m i), s.phi p.1 p.2
      = ∑ p : Σ i : Fin n, Fin (m i), (Finset.univ.filter fun r : Fin (∑ i, m i) ↦
          r < e p ∧ s.word (e p) < s.word r).card :=
        Finset.sum_congr rfl fun ⟨i, j⟩ _ ↦ by rw [phi_def, he ⟨i, j⟩]; rfl
    _ = ∑ q : Fin (∑ i, m i), (Finset.univ.filter fun r : Fin (∑ i, m i) ↦
          r < q ∧ s.word q < s.word r).card :=
        Equiv.sum_comp e (fun q ↦ (Finset.univ.filter fun r ↦ r < q ∧ s.word q < s.word r).card)
    _ = s.invCount := by
        rw [invCount_def, Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
        exact Finset.sum_congr rfl fun q _ ↦ by rw [Finset.card_filter]

/-- `s.invCount` equals the Coxeter length of `s.toPerm` in `TauCeti.permCoxeterSystem M`. -/
theorem invCount_eq_length_toPerm (s : Barcode m hm) :
    s.invCount = (TauCeti.permCoxeterSystem (∑ i, m i)).length s.toPerm := by
  rw [invCount_def, TauCeti.permCoxeterSystem_length_eq_card_inversion]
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

end Barcode

end InversionStats

/-! ### Covering relation, partial order, principal ideal, and lattice structure -/

section BarcodeOrder

open TauCeti TauCeti.BraidGroup

variable {n : ℕ} {m : Fin n → ℕ} {hm : ∀ i, 0 < m i}

/-- Single adjacent-swap covering step on `Barcode m hm`: `t` is obtained from `s` by swapping an
increasing adjacent pair `s.word (strand k) < s.word (strandSucc k)`. -/
def BarcodeStep (s t : Barcode m hm) : Prop :=
  ∃ k : Fin ((∑ i, m i) - 1),
    s.word (strand k) < s.word (strandSucc k) ∧
    t.word = s.word ∘ Equiv.swap (strand k) (strandSucc k)

/-- Definitional unfolding of `BarcodeStep`. -/
theorem barcodeStep_def (s t : Barcode m hm) :
    BarcodeStep s t = (∃ k : Fin ((∑ i, m i) - 1),
      s.word (strand k) < s.word (strandSucc k) ∧
      t.word = s.word ∘ Equiv.swap (strand k) (strandSucc k)) := (rfl)

private lemma inv_transposition {M : ℕ} (k : Fin (M - 1)) :
    (transposition k)⁻¹ = transposition k := inv_eq_of_mul_eq_one_right (transposition_mul_self k)

private lemma blockMono_mul_transposition {σ : Equiv.Perm (Fin (∑ i, m i))}
    (hb : BlockMono m σ) {k : Fin ((∑ i, m i) - 1)}
    (hbl : blockLabel m (σ (strand k)) < blockLabel m (σ (strandSucc k))) :
    BlockMono m (σ * transposition k) := by
  rw [blockMono_iff_blockLabel] at hb ⊢
  intro x y hblk hxy; have h1 : σ.symm x < σ.symm y := hb hblk hxy
  have hsymm : (σ * transposition k).symm = transposition k * σ.symm := by
    rw [← Equiv.Perm.inv_def, mul_inv_rev, inv_transposition, Equiv.Perm.inv_def]
  rw [hsymm, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  by_contra hnot; rcases eq_or_lt_of_le (not_lt.mp hnot) with heq | hlt
  · exact h1.ne' ((transposition k).injective heq)
  · obtain ⟨hs1, hs2⟩ := eq_strand_of_transposition_lt h1 hlt
    rw [show x = σ (strand k) by simpa using congrArg σ hs1,
      show y = σ (strandSucc k) by simpa using congrArg σ hs2] at hblk
    exact hbl.ne hblk

/-- Across a `BarcodeStep` at index `k`, `t.toPerm = s.toPerm * transposition k` and `k` is not a
right descent of `s.toPerm`. -/
theorem BarcodeStep.toPerm_eq {s t : Barcode m hm} (h : BarcodeStep s t) :
    ∃ k : Fin ((∑ i, m i) - 1),
      t.toPerm = s.toPerm * transposition k ∧
      ¬ (permCoxeterSystem (∑ i, m i)).IsRightDescent s.toPerm k := by
  obtain ⟨k, hlt, hword⟩ := h; refine ⟨k, ?_, ?_⟩
  · have hb := blockMono_mul_transposition s.toPerm_blockMono
      (by simpa [s.blockLabel_toPerm] using hlt)
    have hcomp : blockLabel m ∘ ⇑(s.toPerm * transposition k) = t.word := by
      ext p; rw [Function.comp_apply, Equiv.Perm.mul_apply,
        ← Function.comp_apply (f := blockLabel m), ← s.word_eq_blockLabel_comp_toPerm,
        transposition_eq_swap, hword, Function.comp_apply]
    have hf : FirstOccMono m hm (s.toPerm * transposition k) := fun i₁ i₂ hi ↦ by
      rw [← Barcode.wordFirstOcc_blockLabel_comp m hm (s.toPerm * transposition k) hb i₁,
        ← Barcode.wordFirstOcc_blockLabel_comp m hm (s.toPerm * transposition k) hb i₂]
      have hfirst : ∀ i, wordFirstOcc (blockLabel m ∘ ⇑(s.toPerm * transposition k))
          (exists_mem_of_card_eq hm (Barcode.word_blockLabel_comp_count_eq m _)) i =
          t.firstOcc i := fun i ↦ by
        symm; rw [t.firstOcc_eq_iff, ← hcomp]
        exact ⟨word_wordFirstOcc _ _ i, fun q hq heq ↦ (wordFirstOcc_le _ _ heq).not_gt hq⟩
      rw [hfirst i₁, hfirst i₂]; exact t.firstOcc_strictMono hi
    rw [← (Barcode.ext hcomp : Barcode.ofPerm m hm (s.toPerm * transposition k) hb hf = t),
      Barcode.toPerm_ofPerm]
  · rw [isRightDescent_permCoxeterSystem_iff, not_lt]; by_contra hnot
    have hmono := blockLabel_monotone m (not_le.mp hnot).le
    simp only [s.blockLabel_toPerm] at hmono; exact hlt.not_ge hmono

/-- Every `BarcodeStep` increases `invCount` by `1`. -/
theorem BarcodeStep.invCount_eq {s t : Barcode m hm} (h : BarcodeStep s t) :
    t.invCount = s.invCount + 1 := by
  obtain ⟨k, hperm, hnd⟩ := h.toPerm_eq
  rw [s.invCount_eq_length_toPerm, t.invCount_eq_length_toPerm, hperm]
  rcases (permCoxeterSystem (∑ i, m i)).length_mul_simple s.toPerm k with hgt | hlt
  · simpa [permCoxeterSystem_simple] using hgt
  · exact False.elim (hnd ((permCoxeterSystem (∑ i, m i)).isRightDescent_iff.mpr hlt))

/-- Every `BarcodeStep` induces a right weak order comparison on the underlying permutations. -/
theorem BarcodeStep.rightWeakLE {s t : Barcode m hm} (h : BarcodeStep s t) :
    (permCoxeterSystem (∑ i, m i)).RightWeakLE s.toPerm t.toPerm := by
  obtain ⟨k, hperm, -⟩ := h.toPerm_eq; have hlen := h.invCount_eq
  rw [s.invCount_eq_length_toPerm, t.invCount_eq_length_toPerm] at hlen
  rw [(permCoxeterSystem (∑ i, m i)).rightWeakLE_iff, hperm, inv_mul_cancel_left,
    ← permCoxeterSystem_simple, (permCoxeterSystem (∑ i, m i)).length_simple,
    permCoxeterSystem_simple, ← hperm]
  exact hlen.symm

/-- Every barcode `s : Barcode m hm` satisfies `RightWeakLE s.toPerm (betaPerm m hm)`. -/
theorem Barcode.toPerm_rightWeakLE_betaPerm (s : Barcode m hm) :
    (permCoxeterSystem (∑ i, m i)).RightWeakLE s.toPerm (betaPerm m hm) :=
  (rightWeakLE_betaPerm_iff s.toPerm).mpr ⟨s.toPerm_blockMono, s.toPerm_firstOccMono⟩

/-- Reachability by `BarcodeStep` coincides with right weak order on `s.toPerm` and `t.toPerm`. -/
theorem reflTransGen_barcodeStep_iff_rightWeakLE {s t : Barcode m hm} :
    Relation.ReflTransGen (BarcodeStep (m := m) (hm := hm)) s t ↔
      (permCoxeterSystem (∑ i, m i)).RightWeakLE s.toPerm t.toPerm := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction h with
    | refl => exact (permCoxeterSystem (∑ i, m i)).rightWeakLE_refl s.toPerm
    | tail _ hstep ih => exact ih.trans hstep.rightWeakLE
  · suffices H : ∀ (d : ℕ) (s t : Barcode m hm),
        (permCoxeterSystem (∑ i, m i)).length (s.toPerm⁻¹ * t.toPerm) = d →
        (permCoxeterSystem (∑ i, m i)).RightWeakLE s.toPerm t.toPerm →
        Relation.ReflTransGen (BarcodeStep (m := m) (hm := hm)) s t from
      H ((permCoxeterSystem (∑ i, m i)).length (s.toPerm⁻¹ * t.toPerm)) s t rfl h
    intro d; induction d with
    | zero =>
      intro s t hlen _
      rw [Barcode.toPerm_injective
        (inv_mul_eq_one.mp ((permCoxeterSystem (∑ i, m i)).length_eq_zero_iff.mp hlen))]
    | succ d ih =>
      intro s t hlen hst
      let cs := permCoxeterSystem (∑ i, m i)
      change cs.length (s.toPerm⁻¹ * t.toPerm) = d + 1 at hlen
      have hne1 : s.toPerm⁻¹ * t.toPerm ≠ 1 := fun h1 ↦ by
        have hlen0 : cs.length (s.toPerm⁻¹ * t.toPerm) = 0 := by rw [h1, cs.length_one]
        exact Nat.succ_ne_zero d (hlen.symm.trans hlen0)
      obtain ⟨k, hk⟩ := cs.exists_leftDescent_of_ne_one hne1
      have hki := cs.isLeftDescent_iff.mp hk
      let v : Equiv.Perm (Fin (∑ i, m i)) := s.toPerm * transposition k
      have hsimp : cs.simple k = transposition k := permCoxeterSystem_simple k
      have hmul1 : cs.length v ≤ cs.length s.toPerm + 1 := by
        have h1 := cs.length_mul_le s.toPerm (cs.simple k)
        rwa [cs.length_simple k, hsimp] at h1
      have hmul2 : cs.length t.toPerm ≤
          cs.length v + cs.length (cs.simple k * (s.toPerm⁻¹ * t.toPerm)) := by
        have h2 := cs.length_mul_le v (cs.simple k * (s.toPerm⁻¹ * t.toPerm))
        rwa [show v * (cs.simple k * (s.toPerm⁻¹ * t.toPerm)) = t.toPerm by
          rw [show v = s.toPerm * transposition k from rfl, hsimp, mul_assoc,
            ← mul_assoc (transposition k), transposition_mul_self, one_mul, mul_inv_cancel_left]]
          at h2
      have hst_len := cs.rightWeakLE_iff.mp hst
      have hvlen : cs.length v = cs.length s.toPerm + 1 := by omega
      have hv_inv : v⁻¹ * t.toPerm = cs.simple k * (s.toPerm⁻¹ * t.toPerm) := by
        rw [show v = s.toPerm * transposition k from rfl, mul_inv_rev, inv_transposition, ← hsimp,
          mul_assoc]
      have hvt : cs.RightWeakLE v t.toPerm := by rw [cs.rightWeakLE_iff, hv_inv]; omega
      obtain ⟨hvb, hvf⟩ := (rightWeakLE_betaPerm_iff v).mp (hvt.trans t.toPerm_rightWeakLE_betaPerm)
      let u : Barcode m hm := Barcode.ofPerm m hm v hvb hvf
      have hu_perm : u.toPerm = v := Barcode.toPerm_ofPerm m hm v hvb hvf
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
      have hstep : BarcodeStep s u := ⟨k, hlt_word, by
        ext p; rw [Barcode.ofPerm_word, Function.comp_apply,
          show v p = s.toPerm (transposition k p) from rfl,
          ← Function.comp_apply (f := blockLabel m), ← s.word_eq_blockLabel_comp_toPerm,
          ← transposition_eq_swap]; rfl⟩
      have hlen_u : cs.length (u.toPerm⁻¹ * t.toPerm) = d := by rw [hu_perm, hv_inv]; omega
      exact Relation.ReflTransGen.head hstep (ih u t hlen_u (hu_perm ▸ hvt))

instance instPartialOrder : PartialOrder (Barcode m hm) where
  le := Relation.ReflTransGen BarcodeStep
  le_refl _ := Relation.ReflTransGen.refl
  le_trans _ _ _ := Relation.ReflTransGen.trans
  le_antisymm _ _ hst hts := Barcode.toPerm_injective
    ((reflTransGen_barcodeStep_iff_rightWeakLE.mp hst).antisymm
      (reflTransGen_barcodeStep_iff_rightWeakLE.mp hts))

/-- Definitional unfolding of `≤` on `Barcode m hm`. -/
theorem Barcode.le_def (s t : Barcode m hm) :
    (s ≤ t) = Relation.ReflTransGen BarcodeStep s t := (rfl)

/-- Comparison `s ≤ t` in `Barcode m hm` is equivalent to `RightWeakLE s.toPerm t.toPerm`. -/
@[simp, grind =] theorem Barcode.le_iff_rightWeakLE {s t : Barcode m hm} :
    s ≤ t ↔ (permCoxeterSystem (∑ i, m i)).RightWeakLE s.toPerm t.toPerm :=
  reflTransGen_barcodeStep_iff_rightWeakLE

/-- Explicit permutation-inversion criterion for `s ≤ t` in `Barcode m hm`. -/
theorem Barcode.le_iff_perm_inversion {s t : Barcode m hm} :
    s ≤ t ↔ ∀ ⦃x y : Fin (∑ i, m i)⦄, x < y →
      s.toPerm.symm y < s.toPerm.symm x → t.toPerm.symm y < t.toPerm.symm x := by
  rw [Barcode.le_iff_rightWeakLE, rightWeakLE_permCoxeterSystem_iff]

/-- Strict monotonicity of `invCount` along strict order comparisons in `Barcode m hm`. -/
theorem Barcode.invCount_lt_of_lt {s t : Barcode m hm} (h : s < t) : s.invCount < t.invCount := by
  rw [s.invCount_eq_length_toPerm, t.invCount_eq_length_toPerm]
  exact (Barcode.le_iff_rightWeakLE.mp h.le).length_lt_of_ne (Barcode.toPerm_injective.ne h.ne)

/-- Every `BarcodeStep` induces a strict order relation `s < t`. -/
theorem BarcodeStep.lt {s t : Barcode m hm} (h : BarcodeStep s t) : s < t := by
  refine lt_of_le_of_ne (Relation.ReflTransGen.single h) fun heq ↦ ?_
  have hinv := h.invCount_eq; rw [heq] at hinv; omega

/-- Every `BarcodeStep` is a covering relation `CovBy s t`. -/
theorem BarcodeStep.covBy {s t : Barcode m hm} (h : BarcodeStep s t) : CovBy s t := by
  refine ⟨h.lt, fun u hsu hut ↦ ?_⟩
  have h1 := Barcode.invCount_lt_of_lt hsu; have h2 := Barcode.invCount_lt_of_lt hut
  have h3 := h.invCount_eq; omega

/-- Covering relations in `Barcode m hm` coincide precisely with `BarcodeStep`. -/
@[simp, grind =] theorem covBy_iff_barcodeStep {s t : Barcode m hm} :
    CovBy s t ↔ BarcodeStep s t := by
  refine ⟨fun hcov ↦ ?_, BarcodeStep.covBy⟩
  rcases Relation.ReflTransGen.cases_head hcov.le with rfl | ⟨u, hsu, hut⟩
  · exact False.elim (hcov.lt.ne rfl)
  · rcases hcov.eq_or_eq hsu.lt.le hut with heq | heq
    · exact False.elim (hsu.lt.ne heq.symm)
    · exact heq ▸ hsu

end BarcodeOrder

section PrincipalIdeal

open TauCeti

/-- Proposition `\label{principal ideal}`: `Barcode m hm` is order-isomorphic to the principal
order ideal `[1, β]` in the right weak order on `Equiv.Perm (Fin (∑ i, m i))`. -/
noncomputable def barcodeOrderIsoPermIic {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 0 < m i) :
    Barcode m hm ≃o
      Set.Iic (CoxeterSystem.RightWeak.ofElem
        (cs := permCoxeterSystem (∑ i, m i)) (betaPerm m hm)) where
  toFun s := ⟨CoxeterSystem.RightWeak.ofElem s.toPerm, s.toPerm_rightWeakLE_betaPerm⟩
  invFun x := Barcode.ofPerm m hm x.1.elem
    ((rightWeakLE_betaPerm_iff (hm := hm) x.1.elem).mp x.2).1
    ((rightWeakLE_betaPerm_iff (hm := hm) x.1.elem).mp x.2).2
  left_inv s := Barcode.ofPerm_toPerm s
  right_inv x := Subtype.ext (CoxeterSystem.RightWeak.ext (Barcode.toPerm_ofPerm m hm x.1.elem
    ((rightWeakLE_betaPerm_iff (hm := hm) x.1.elem).mp x.2).1
    ((rightWeakLE_betaPerm_iff (hm := hm) x.1.elem).mp x.2).2))
  map_rel_iff' := @fun s t ↦
    (CoxeterSystem.RightWeak.le_iff (a := CoxeterSystem.RightWeak.ofElem s.toPerm)
      (b := CoxeterSystem.RightWeak.ofElem t.toPerm)).trans Barcode.le_iff_rightWeakLE.symm

end PrincipalIdeal

section BarcodeLatticeInst

open TauCeti

variable {n : ℕ} {m : Fin n → ℕ} {hm : ∀ i, 0 < m i}

/-- Evaluation of `barcodeOrderIsoPermIic` recovers `s.toPerm` as the underlying permutation. -/
@[simp] theorem barcodeOrderIsoPermIic_apply_elem (s : Barcode m hm) :
    ((barcodeOrderIsoPermIic m hm s :
      CoxeterSystem.RightWeak (permCoxeterSystem (∑ i, m i))).elem) = s.toPerm := (rfl)

/-- Applying `toPerm` to `(barcodeOrderIsoPermIic m hm).symm x` recovers `x.1.elem`. -/
@[simp] theorem toPerm_barcodeOrderIsoPermIic_symm
    (x : Set.Iic (CoxeterSystem.RightWeak.ofElem
      (cs := permCoxeterSystem (∑ i, m i)) (betaPerm m hm))) :
    ((barcodeOrderIsoPermIic m hm).symm x).toPerm = x.1.elem :=
  Barcode.toPerm_ofPerm m hm x.1.elem
    ((rightWeakLE_betaPerm_iff (hm := hm) x.1.elem).mp x.2).1
    ((rightWeakLE_betaPerm_iff (hm := hm) x.1.elem).mp x.2).2

instance instDecidableLE : DecidableRel ((· ≤ ·) : Barcode m hm → Barcode m hm → Prop) :=
  fun s t ↦ decidable_of_iff
    (∀ x y : Fin (∑ i, m i), x < y →
      s.toPerm.symm y < s.toPerm.symm x → t.toPerm.symm y < t.toPerm.symm x)
    Barcode.le_iff_perm_inversion.symm

instance instDecidableLT : DecidableRel ((· < ·) : Barcode m hm → Barcode m hm → Prop) :=
  fun s t ↦ decidable_of_iff (s ≤ t ∧ ¬ t ≤ s) lt_iff_le_not_ge.symm

instance instLocallyFiniteOrder : LocallyFiniteOrder (Barcode m hm) := Fintype.toLocallyFiniteOrder

private lemma one_blockMono : BlockMono m (1 : Equiv.Perm (Fin (∑ i, m i))) :=
  fun i _ _ hj ↦ (finSigmaFinEquiv_mk_lt_mk_same i).mpr hj

private lemma one_firstOccMono : FirstOccMono m hm (1 : Equiv.Perm (Fin (∑ i, m i))) :=
  fun _ _ hi ↦ finSigmaFinEquiv_mk_lt_mk_of_lt hi _ _

private lemma bot_toPerm_eq_one : (Barcode.bot m hm).toPerm = 1 := by
  rw [(Barcode.ext rfl : Barcode.bot m hm = Barcode.ofPerm m hm 1 one_blockMono one_firstOccMono),
    Barcode.toPerm_ofPerm]

instance instOrderBot : OrderBot (Barcode m hm) where
  bot := Barcode.bot m hm
  bot_le s := by
    rw [Barcode.le_iff_rightWeakLE, bot_toPerm_eq_one]
    exact (permCoxeterSystem (∑ i, m i)).one_rightWeakLE s.toPerm

/-- The underlying word of `⊥ : Barcode m hm` is `blockLabel m`. -/
@[simp, grind =] theorem bot_word : (⊥ : Barcode m hm).word = blockLabel m := (rfl)
/-- The standardized permutation of `⊥ : Barcode m hm` is the identity `1`. -/
@[simp] theorem bot_toPerm : (⊥ : Barcode m hm).toPerm = 1 := bot_toPerm_eq_one
/-- `invCount` of `⊥ : Barcode m hm` is `0`. -/
@[simp] theorem Barcode.invCount_bot : (⊥ : Barcode m hm).invCount = 0 := by
  rw [Barcode.invCount_eq_length_toPerm, bot_toPerm, (permCoxeterSystem (∑ i, m i)).length_one]
/-- A barcode has `invCount = 0` if and only if it equals `⊥`. -/
theorem Barcode.invCount_eq_zero_iff (s : Barcode m hm) : s.invCount = 0 ↔ s = ⊥ := by
  rw [s.invCount_eq_length_toPerm, (permCoxeterSystem (∑ i, m i)).length_eq_zero_iff,
    ← bot_toPerm (m := m) (hm := hm)]
  exact Barcode.toPerm_injective.eq_iff

noncomputable instance instOrderTop : OrderTop (Barcode m hm) where
  top := Barcode.ofPerm m hm (betaPerm m hm) (betaPerm_blockMono m hm) (betaPerm_firstOccMono m hm)
  le_top s := by
    rw [Barcode.le_iff_rightWeakLE, Barcode.toPerm_ofPerm]; exact s.toPerm_rightWeakLE_betaPerm

/-- The standardized permutation of `⊤ : Barcode m hm` is `betaPerm m hm`. -/
@[simp] theorem top_toPerm : (⊤ : Barcode m hm).toPerm = betaPerm m hm :=
  Barcode.toPerm_ofPerm m hm (betaPerm m hm) (betaPerm_blockMono m hm) (betaPerm_firstOccMono m hm)
/-- The underlying word of `⊤ : Barcode m hm` is `blockLabel m ∘ betaPerm m hm`. -/
@[simp, grind =] theorem top_word : (⊤ : Barcode m hm).word = blockLabel m ∘ betaPerm m hm := (rfl)
/-- The first `n` letters of `⊤ : Barcode m hm` are `0, 1, …, n - 1` in order. -/
theorem top_word_apply_lt (k : Fin (∑ i, m i)) (hk : k.1 < n) :
    (⊤ : Barcode m hm).word k = ⟨k.1, hk⟩ := by
  rw [top_word, Function.comp_apply]
  have hbp : betaPerm m hm k = finSigmaFinEquiv ⟨⟨k.1, hk⟩, ⟨0, hm ⟨k.1, hk⟩⟩⟩ := by
    apply (betaPerm m hm).symm.injective
    rw [Equiv.symm_apply_apply, betaPerm_symm_finSigmaFinEquiv]
    ext; simp [betaPos_val]
  rw [hbp, blockLabel_finSigmaFinEquiv]

noncomputable instance instBoundedOrder : BoundedOrder (Barcode m hm) where

noncomputable instance instSemilatticeSup : SemilatticeSup (Barcode m hm) where
  sup s t := (barcodeOrderIsoPermIic m hm).symm
    (barcodeOrderIsoPermIic m hm s ⊔ barcodeOrderIsoPermIic m hm t)
  le_sup_left s t := (barcodeOrderIsoPermIic m hm).le_iff_le.mp (by simp [le_sup_left])
  le_sup_right s t := (barcodeOrderIsoPermIic m hm).le_iff_le.mp (by simp [le_sup_right])
  sup_le s t u hsu htu := (barcodeOrderIsoPermIic m hm).le_iff_le.mp (by
    simpa using sup_le ((barcodeOrderIsoPermIic m hm).monotone hsu)
      ((barcodeOrderIsoPermIic m hm).monotone htu))

noncomputable instance instSemilatticeInf : SemilatticeInf (Barcode m hm) where
  inf s t := (barcodeOrderIsoPermIic m hm).symm
    (barcodeOrderIsoPermIic m hm s ⊓ barcodeOrderIsoPermIic m hm t)
  inf_le_left s t := (barcodeOrderIsoPermIic m hm).le_iff_le.mp (by simp [inf_le_left])
  inf_le_right s t := (barcodeOrderIsoPermIic m hm).le_iff_le.mp (by simp [inf_le_right])
  le_inf s t u hus hut := (barcodeOrderIsoPermIic m hm).le_iff_le.mp (by
    simpa using le_inf ((barcodeOrderIsoPermIic m hm).monotone hus)
      ((barcodeOrderIsoPermIic m hm).monotone hut))

noncomputable instance instLattice : Lattice (Barcode m hm) where

/-- `barcodeOrderIsoPermIic` preserves joins `⊔`. -/
theorem barcodeOrderIsoPermIic_sup (s t : Barcode m hm) :
    barcodeOrderIsoPermIic m hm (s ⊔ t) =
      barcodeOrderIsoPermIic m hm s ⊔ barcodeOrderIsoPermIic m hm t :=
  (barcodeOrderIsoPermIic m hm).map_sup s t
/-- `barcodeOrderIsoPermIic` preserves meets `⊓`. -/
theorem barcodeOrderIsoPermIic_inf (s t : Barcode m hm) :
    barcodeOrderIsoPermIic m hm (s ⊓ t) =
      barcodeOrderIsoPermIic m hm s ⊓ barcodeOrderIsoPermIic m hm t :=
  (barcodeOrderIsoPermIic m hm).map_inf s t
/-- `barcodeOrderIsoPermIic` preserves `⊥`. -/
theorem barcodeOrderIsoPermIic_bot : barcodeOrderIsoPermIic m hm ⊥ = ⊥ :=
  (barcodeOrderIsoPermIic m hm).map_bot
/-- `barcodeOrderIsoPermIic` preserves `⊤`. -/
theorem barcodeOrderIsoPermIic_top : barcodeOrderIsoPermIic m hm ⊤ = ⊤ :=
  (barcodeOrderIsoPermIic m hm).map_top

/-- The standardized permutation of the join `s ⊔ t` is the right-weak join of `s.toPerm` and
`t.toPerm`. -/
@[simp] theorem sup_toPerm (s t : Barcode m hm) :
    (s ⊔ t).toPerm = (permCoxeterSystem (∑ i, m i)).rightWeakSup s.toPerm t.toPerm := by
  let cs := permCoxeterSystem (∑ i, m i)
  refine ((cs.rightWeakSup_eq_iff).mpr ⟨Barcode.le_iff_rightWeakLE.mp le_sup_left,
    Barcode.le_iff_rightWeakLE.mp le_sup_right, fun w hsw htw ↦ ?_⟩).symm
  let w' := cs.rightWeakInf w (betaPerm m hm)
  let x : Set.Iic (CoxeterSystem.RightWeak.ofElem (cs := cs) (betaPerm m hm)) :=
    ⟨CoxeterSystem.RightWeak.ofElem w', cs.rightWeakInf_le_right w (betaPerm m hm)⟩
  have hsup : barcodeOrderIsoPermIic m hm s ⊔ barcodeOrderIsoPermIic m hm t ≤ x := sup_le
    (by rw [← Subtype.coe_le_coe, CoxeterSystem.RightWeak.le_iff, barcodeOrderIsoPermIic_apply_elem]
        exact cs.le_rightWeakInf hsw s.toPerm_rightWeakLE_betaPerm)
    (by rw [← Subtype.coe_le_coe, CoxeterSystem.RightWeak.le_iff, barcodeOrderIsoPermIic_apply_elem]
        exact cs.le_rightWeakInf htw t.toPerm_rightWeakLE_betaPerm)
  rw [← barcodeOrderIsoPermIic_sup, ← Subtype.coe_le_coe, CoxeterSystem.RightWeak.le_iff,
    barcodeOrderIsoPermIic_apply_elem] at hsup
  exact hsup.trans (cs.rightWeakInf_le_left w (betaPerm m hm))

/-- The standardized permutation of the meet `s ⊓ t` is the right-weak meet of `s.toPerm` and
`t.toPerm`. -/
@[simp] theorem inf_toPerm (s t : Barcode m hm) :
    (s ⊓ t).toPerm = (permCoxeterSystem (∑ i, m i)).rightWeakInf s.toPerm t.toPerm := by
  change ((barcodeOrderIsoPermIic m hm).symm
    (barcodeOrderIsoPermIic m hm s ⊓ barcodeOrderIsoPermIic m hm t)).toPerm = _
  rw [toPerm_barcodeOrderIsoPermIic_symm, Set.Iic.coe_inf, CoxeterSystem.RightWeak.inf_elem,
    barcodeOrderIsoPermIic_apply_elem, barcodeOrderIsoPermIic_apply_elem]

end BarcodeLatticeInst

/-! ### Concrete witnesses from Section 2 -/

section Witnesses

private lemma count_eq_comp_finCongr {n : ℕ} {m : Fin n → ℕ} (hsum : ∑ i, m i = 6)
    (w : Fin 6 → Fin n) (hc : ∀ i : Fin n, (Finset.univ.filter fun p : Fin 6 ↦ w p = i).card = m i)
    (i : Fin n) :
    (Finset.univ.filter fun p : Fin (∑ i, m i) ↦ (w ∘ finCongr hsum) p = i).card = m i := by
  rw [← hc i]; exact Finset.card_equiv (finCongr hsum) fun p ↦ by simp

private lemma firstOcc_comp_finCongr {n : ℕ} {m : Fin n → ℕ} {hm : ∀ i, 0 < m i}
    {hsum : ∑ i, m i = 6} {w : Fin 6 → Fin n}
    {hc : ∀ i : Fin n,
      (Finset.univ.filter fun p : Fin (∑ i, m i) ↦ (w ∘ finCongr hsum) p = i).card = m i}
    (hf : ∀ i₁ i₂ : Fin n, i₁ < i₂ → ∀ q : Fin 6, w q = i₂ → ∃ r < q, w r = i₁)
    ⦃i₁ i₂ : Fin n⦄ (hi : i₁ < i₂) :
    wordFirstOcc (w ∘ finCongr hsum) (exists_mem_of_card_eq hm hc) i₁ <
      wordFirstOcc (w ∘ finCongr hsum) (exists_mem_of_card_eq hm hc) i₂ := by
  rw [wordFirstOcc_lt_iff]; intro p hp
  obtain ⟨r, hr, hrw⟩ := hf i₁ i₂ hi (finCongr hsum p) hp
  exact ⟨(finCongr hsum).symm r, by
    simpa [Fin.lt_def, finCongr_symm, finCongr_apply, Fin.val_cast] using hr,
    by simpa using hrw⟩

private lemma phi_comp_finCongr {n : ℕ} {m : Fin n → ℕ} {hm : ∀ i, 0 < m i}
    (hsum : ∑ i, m i = 6) (s : Barcode m hm) (w : Fin 6 → Fin n) (hw : s.word = w ∘ finCongr hsum)
    {i : Fin n} {j : Fin (m i)} {k : Fin 6}
    (h1 : w k = i) (h2 : (Finset.univ.filter fun q : Fin 6 ↦ q < k ∧ w q = w k).card = j.1) :
    s.phi i j = (Finset.univ.filter fun q : Fin 6 ↦ q < k ∧ i < w q).card := by
  have hperm : s.toPerm.symm (finSigmaFinEquiv ⟨i, j⟩) = (finCongr hsum).symm k := by
    rw [Barcode.toPerm_symm_finSigmaFinEquiv_eq_iff, hw, Function.comp_apply,
      Equiv.apply_symm_apply]
    refine ⟨h1, ?_⟩; rw [Barcode.rankAt_def, hw]
    have he := Finset.card_equiv (finCongr hsum) (s := Finset.univ.filter fun p ↦
        p < (finCongr hsum).symm k ∧ (w ∘ finCongr hsum) p = w k)
      (t := Finset.univ.filter fun q : Fin 6 ↦ q < k ∧ w q = w k) (fun p ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
          finCongr_symm, finCongr_apply, Fin.lt_def, Fin.val_cast])
    simpa [Function.comp_apply, Equiv.apply_symm_apply] using he.trans h2
  rw [Barcode.phi_def, hperm, hw]
  exact Finset.card_equiv (finCongr hsum) fun p ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
      finCongr_symm, finCongr_apply, Fin.lt_def, Fin.val_cast]

/-- Concrete barcode `1₁ 2₁ 2₂ 1₂ 2₃ 1₃ ∈ BL(3²)`, corresponding to `![0, 1, 1, 0, 1, 0]`. -/
def exampleThreeTwo : Barcode ![3, 3] (by decide) where
  word := ![0, 1, 1, 0, 1, 0] ∘ finCongr (by decide : ∑ i : Fin 2, ![3, 3] i = 6)
  count_eq' := by
    exact count_eq_comp_finCongr (m := ![3, 3]) (by decide) ![0, 1, 1, 0, 1, 0] (by decide)
  firstOcc_strictMono' := by
    apply firstOcc_comp_finCongr (hm := by decide)
    · decide
    · exact count_eq_comp_finCongr (m := ![3, 3]) (by decide) ![0, 1, 1, 0, 1, 0] (by decide)

/-- For `exampleThreeTwo = 1₁ 2₁ 2₂ 1₂ 2₃ 1₃ ∈ BL(3²)`, `Φ_s(1₂) = 2` (correcting the printed `1`
in line 274 of `main.tex`, since both `2₁` and `2₂` precede `1₂`), while `Φ_s(1₃) = 3`. -/
theorem exampleThreeTwo_phi :
    exampleThreeTwo.phi ⟨0, by decide⟩ ⟨1, by decide⟩ = 2 ∧
    exampleThreeTwo.phi ⟨0, by decide⟩ ⟨1, by decide⟩ ≠ 1 ∧
    exampleThreeTwo.phi ⟨0, by decide⟩ ⟨2, by decide⟩ = 3 ∧
    exampleThreeTwo.invCount = 5 := by
  have hsum : ∑ i : Fin 2, ![3, 3] i = 6 := by decide
  have h1 : exampleThreeTwo.phi ⟨0, by decide⟩ ⟨1, by decide⟩ = 2 := by
    rw [phi_comp_finCongr hsum exampleThreeTwo ![0, 1, 1, 0, 1, 0] rfl (k := 3)
      (by decide) (by decide)]; decide
  have h2 : exampleThreeTwo.phi ⟨0, by decide⟩ ⟨2, by decide⟩ = 3 := by
    rw [phi_comp_finCongr hsum exampleThreeTwo ![0, 1, 1, 0, 1, 0] rfl (k := 5)
      (by decide) (by decide)]; decide
  have hinv : exampleThreeTwo.invCount = 5 := by
    rw [← Barcode.sum_phi_eq_invCount, Fin.sum_univ_two]
    have hsum0 : ∑ j : Fin (![3, 3] 0), exampleThreeTwo.phi 0 j = 5 := by
      have he : (Finset.univ : Finset (Fin (![3, 3] 0))) =
          {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
      rw [he, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      change exampleThreeTwo.phi ⟨0, by decide⟩ ⟨0, by decide⟩ +
        (exampleThreeTwo.phi ⟨0, by decide⟩ ⟨1, by decide⟩ +
          exampleThreeTwo.phi ⟨0, by decide⟩ ⟨2, by decide⟩) = 5
      rw [exampleThreeTwo.phi_zero, h1, h2]
    have hsum1 : ∑ j : Fin (![3, 3] 1), exampleThreeTwo.phi 1 j = 0 :=
      Finset.sum_eq_zero fun j _ ↦ exampleThreeTwo.phi_eq_zero_of_Ioi_eq_empty (by decide) j
    rw [hsum0, hsum1]
  exact ⟨h1, by omega, h2, hinv⟩

/-- Concrete barcode `1₁ 2₁ 1₂ 2₂ 2₃ 1₃ ∈ BL(3²)` (`![0, 1, 0, 1, 1, 0]`) realizing `(1, 3)`. -/
def exampleThreeTwoAlt : Barcode ![3, 3] (by decide) where
  word := ![0, 1, 0, 1, 1, 0] ∘ finCongr (by decide : ∑ i : Fin 2, ![3, 3] i = 6)
  count_eq' := by
    exact count_eq_comp_finCongr (m := ![3, 3]) (by decide) ![0, 1, 0, 1, 1, 0] (by decide)
  firstOcc_strictMono' := by
    apply firstOcc_comp_finCongr (hm := by decide)
    · decide
    · exact count_eq_comp_finCongr (m := ![3, 3]) (by decide) ![0, 1, 0, 1, 1, 0] (by decide)

/-- For `exampleThreeTwoAlt = 1₁ 2₁ 1₂ 2₂ 2₃ 1₃ ∈ BL(3²)`, `Φ_s(1₂) = 1` and `Φ_s(1₃) = 3`. -/
theorem exampleThreeTwoAlt_phi :
    exampleThreeTwoAlt.phi ⟨0, by decide⟩ ⟨1, by decide⟩ = 1 ∧
    exampleThreeTwoAlt.phi ⟨0, by decide⟩ ⟨2, by decide⟩ = 3 := by
  have hsum : ∑ i : Fin 2, ![3, 3] i = 6 := by decide
  refine ⟨?_, ?_⟩
  · rw [phi_comp_finCongr hsum exampleThreeTwoAlt ![0, 1, 0, 1, 1, 0] rfl (k := 2)
      (by decide) (by decide)]; decide
  · rw [phi_comp_finCongr hsum exampleThreeTwoAlt ![0, 1, 0, 1, 1, 0] rfl (k := 5)
      (by decide) (by decide)]; decide

/-- Concrete barcode `1₁ 2₁ 1₂ 2₂ 3₁ 3₂ ∈ BL(2, 2, 2)` distinct from `⊥ = 1₁ 1₂ 2₁ 2₂ 3₁ 3₂`. -/
def exampleTwoTwoTwoStep : Barcode ![2, 2, 2] (by decide) where
  word := ![0, 1, 0, 1, 2, 2] ∘ finCongr (by decide : ∑ i : Fin 3, ![2, 2, 2] i = 6)
  count_eq' := by
    exact count_eq_comp_finCongr (m := ![2, 2, 2]) (by decide) ![0, 1, 0, 1, 2, 2] (by decide)
  firstOcc_strictMono' := by
    apply firstOcc_comp_finCongr (hm := by decide)
    · decide
    · exact count_eq_comp_finCongr (m := ![2, 2, 2]) (by decide) ![0, 1, 0, 1, 2, 2] (by decide)

/-- `BL(2, 2, 2)` is nontrivial (`⊥ < ⊤`), witnessed by `⊥ ≠ exampleTwoTwoTwoStep`. -/
theorem bl_two_two_two_nontrivial :
    Nontrivial (Barcode ![2, 2, 2] (by decide)) ∧
    (⊥ : Barcode ![2, 2, 2] (by decide)) < ⊤ := by
  have hsum : ∑ i : Fin 3, ![2, 2, 2] i = 6 := by decide
  have hp1 : finSigmaFinEquiv (n := ![2, 2, 2]) ⟨0, ⟨1, by decide⟩⟩ = (finCongr hsum).symm 1 := by
    apply Fin.ext; rw [val_finSigmaFinEquiv_eq_sum_Iio]
    have h0 : ∑ k ∈ Finset.Iio (0 : Fin 3), (![2, 2, 2] : Fin 3 → ℕ) k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ absurd (Finset.mem_Iio.mp hk) (Fin.not_lt_zero k)
    dsimp only; rw [h0]; simp [finCongr_symm, finCongr_apply]
  have hne : (⊥ : Barcode ![2, 2, 2] (by decide)) ≠ exampleTwoTwoTwoStep := fun h ↦ by
    have hw := congrArg (fun s : Barcode ![2, 2, 2] (by decide) ↦
      s.word ((finCongr hsum).symm 1)) h
    rw [bot_word, ← hp1, blockLabel_finSigmaFinEquiv] at hw
    exact absurd hw (by decide)
  have hnt : Nontrivial (Barcode ![2, 2, 2] (by decide)) := ⟨⟨⊥, exampleTwoTwoTwoStep, hne⟩⟩
  exact ⟨hnt, @bot_lt_top _ _ _ hnt⟩

end Witnesses

end Papers.arxiv_2312_08705
