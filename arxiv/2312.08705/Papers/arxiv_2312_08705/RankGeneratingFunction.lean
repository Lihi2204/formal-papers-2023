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

public import PaperLib.Combinatorics.Enumerative.QBinomialPartition
public import Papers.arxiv_2312_08705.Basic

/-!
# Combinatorial Barcode Lattices: Inversion Vectors and Rank-Generating Function

Let `n : ℕ` and let `m : Fin n → ℕ` be positive multiplicities (`hm : ∀ i, 0 < m i`). Building on
`Papers.arxiv_2312_08705.Basic` and `PaperLib.Combinatorics.Enumerative.QBinomialPartition`,
this module develops the auxiliary inversion-vector lattice `V(m)` (`InvVector m hm`), the
rank-preserving inversion-vector bijection `barcodeEquivInvVector`, and the product formula for the
rank-generating function of `BL(m)`:

1. **Auxiliary vector lattice `InvVector m hm`**: tuples `vec : ∀ i : Fin n, Fin (m i) → ℕ`
   satisfying `vec i ⟨0, hm i⟩ = 0`, `Monotone (vec i)`, and `vec i j ≤ ∑ k ∈ Finset.Ioi i, m k`,
   equipped with componentwise `PartialOrder`, `Lattice`, `BoundedOrder`, `Fintype`, `DecidableEq`,
   `InvVector.rank`, and the covering characterization `invVector_covBy_iff`.
2. **Inversion vector bijection `barcodeEquivInvVector`**: constructive bijection
   `Barcode m hm ≃ InvVector m hm` sending `s ↦ fun i j ↦ s.phi i j`, with inverse
   `InvVector.toBarcode` built iteratively from `n - 1` down to `0` by inserting block `i` at the
   positions prescribed by `v.vec i`. Proves `rank_barcodeEquivInvVector`,
   `barcodeEquivInvVector_covBy`, `monotone_barcodeEquivInvVector`, and an explicit witness on
   `BL(2, 2, 2)` showing that `barcodeEquivInvVector` is not an order isomorphism.
3. **Rank-generating function (`thm:rank_gen_func`)**: `invVectorEquivPiRectBox` identifying
   `InvVector m hm` with `Π i : Fin n, QAnalogue.rectBox (m i - 1) (∑ k ∈ Finset.Ioi i, m k)`,
   yielding
   `sum_q_pow_invCount_barcode_eq`, `rankGeneratingPoly_barcode_eq`, `card_barcode_invCount_eq`,
   total cardinality formulas, and concrete witnesses for `BL(2, 2, 2)`, `V(4, 3)`, and
   `BL(4, 3, 3, 3)`.

## Main declarations

* `Papers.arxiv_2312_08705.InvVector`, `Papers.arxiv_2312_08705.InvVector.rank`,
  `Papers.arxiv_2312_08705.invVector_covBy_iff`: the auxiliary vector lattice `V(m)` and its
  covering relation.
* `Papers.arxiv_2312_08705.InvVector.toBarcode`,
  `Papers.arxiv_2312_08705.barcodeEquivInvVector`,
  `Papers.arxiv_2312_08705.rank_barcodeEquivInvVector`,
  `Papers.arxiv_2312_08705.barcodeEquivInvVector_covBy`,
  `Papers.arxiv_2312_08705.monotone_barcodeEquivInvVector`,
  `Papers.arxiv_2312_08705.barcodeEquivInvVector_not_orderReflecting`: the inversion vector
  bijection, rank and cover preservation, and non-isomorphism witness.
* `Papers.arxiv_2312_08705.invVectorEquivPiRectBox`,
  `Papers.arxiv_2312_08705.sum_q_pow_invCount_barcode_eq`,
  `Papers.arxiv_2312_08705.rankGeneratingPoly_barcode_eq`,
  `Papers.arxiv_2312_08705.card_barcode_invCount_eq`: the rectangular-partition product
  factorization and rank-generating function formulas.
* `Papers.arxiv_2312_08705.rankGeneratingPoly_barcode_two_two_two`,
  `Papers.arxiv_2312_08705.card_barcode_two_two_two`,
  `Papers.arxiv_2312_08705.card_invVector_four_three`: concrete witnesses for `BL(2, 2, 2)`
  and `V(4, 3)`.

## Source correspondence

`main.tex` (Section 4, lines 524–677):

* Definition of `V(m)` and cover relation (`lines 527–530`): `InvVector`, `invVector_covBy_iff`.
* Inversion vector bijection `f` and rank preservation (`lines 615–647`): `InvVector.toBarcode`,
  `barcodeEquivInvVector`, `rank_barcodeEquivInvVector`,
  `barcodeEquivInvVector_not_orderReflecting`, `exampleFourThreeThreeThree_word_and_invCount`.
* Theorem `\label{thm:rank_gen_func}` (`lines 649–673`): `invVectorEquivPiRectBox`,
  `sum_q_pow_invCount_barcode_eq`, `rankGeneratingPoly_barcode_eq`, `card_barcode_invCount_eq`.
* Figures `\ref{BL 2,2,2}` and `\ref{V(4,3)}` (`lines 193–263`, `532–613`):
  `rankGeneratingPoly_barcode_two_two_two`, `card_barcode_two_two_two`,
  `card_invVector_four_three`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Polynomial

namespace Papers.arxiv_2312_08705

/-! ### Auxiliary inversion vector lattice `InvVector` -/

section InvVectorLattice

/-- An inversion vector in `V(m)` for positive multiplicities `m : Fin n → ℕ`: a tuple
`vec : ∀ i : Fin n, Fin (m i) → ℕ` with `vec i ⟨0, hm i⟩ = 0`, `Monotone (vec i)`, and
`vec i j ≤ ∑ k ∈ Finset.Ioi i, m k` for all `i` and `j`. -/
@[ext]
structure InvVector {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 0 < m i) where
  /-- Coordinate entry `x_{i, j}` for label `i` and occurrence index `j`. -/
  vec : ∀ i : Fin n, Fin (m i) → ℕ
  /-- The first entry of each block vanishes. -/
  vec_zero' : ∀ i : Fin n, vec i ⟨0, hm i⟩ = 0
  /-- Coordinates are weakly increasing within each block. -/
  vec_mono' : ∀ i : Fin n, Monotone (vec i)
  /-- Coordinates in block `i` are bounded by `∑ k ∈ Finset.Ioi i, m k`. -/
  vec_le' : ∀ (i : Fin n) (j : Fin (m i)), vec i j ≤ ∑ k ∈ Finset.Ioi i, m k

namespace InvVector

variable {n : ℕ} {m : Fin n → ℕ} {hm : ∀ i, 0 < m i}

/-- The first coordinate of block `i` in an `InvVector` is `0`. -/
@[simp, grind =] theorem vec_zero (v : InvVector m hm) (i : Fin n) :
    v.vec i ⟨0, hm i⟩ = 0 := v.vec_zero' i

/-- Any index `j` with numeric value `0` has `v.vec i j = 0`. -/
theorem vec_zero_of_val_eq_zero (v : InvVector m hm) {i : Fin n} {j : Fin (m i)}
    (hj : j.1 = 0) : v.vec i j = 0 := by
  rw [show j = ⟨0, hm i⟩ from Fin.ext hj, v.vec_zero i]

/-- Within each block `i`, `v.vec i` is monotone. -/
theorem vec_mono (v : InvVector m hm) (i : Fin n) : Monotone (v.vec i) := v.vec_mono' i

/-- Every entry `v.vec i j` is bounded above by `∑ k ∈ Finset.Ioi i, m k`. -/
theorem vec_le (v : InvVector m hm) (i : Fin n) (j : Fin (m i)) :
    v.vec i j ≤ ∑ k ∈ Finset.Ioi i, m k := v.vec_le' i j

/-- When no labels exceed `i`, every entry `v.vec i j` vanishes. -/
theorem vec_eq_zero_of_Ioi_eq_empty (v : InvVector m hm) {i : Fin n} (hi : Finset.Ioi i = ∅)
    (j : Fin (m i)) : v.vec i j = 0 :=
  Nat.eq_zero_of_le_zero (by simpa [hi] using v.vec_le i j)

instance instDecidableEq : DecidableEq (InvVector m hm) := fun u v ↦
  decidable_of_iff (∀ (i : Fin n) (j : Fin (m i)), u.vec i j = v.vec i j)
    ⟨fun h ↦ InvVector.ext (funext fun i ↦ funext (h i)), fun h _ _ ↦ h ▸ rfl⟩

instance instFintype : Fintype (InvVector m hm) :=
  Fintype.ofEquiv
    {f : ∀ i : Fin n, Fin (m i) → Fin ((∑ k ∈ Finset.Ioi i, m k) + 1) //
      (∀ i, (f i ⟨0, hm i⟩).1 = 0) ∧
        (∀ (i : Fin n) (a b : Fin (m i)), a ≤ b → (f i a).1 ≤ (f i b).1)}
    { toFun := fun f ↦
        ⟨fun i j ↦ (f.1 i j).1, f.2.1, fun i _ _ h ↦ f.2.2 i _ _ h,
          fun i j ↦ Nat.lt_succ_iff.mp (f.1 i j).2⟩
      invFun := fun v ↦
        ⟨fun i j ↦ ⟨v.vec i j, Nat.lt_succ_of_le (v.vec_le i j)⟩,
          v.vec_zero, fun i _ _ h ↦ v.vec_mono i h⟩
      left_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ funext fun _ ↦ Fin.ext rfl)
      right_inv := fun _ ↦ InvVector.ext (funext fun _ ↦ funext fun _ ↦ rfl) }

/-- Total coordinate sum (`rank`) of an inversion vector `v : InvVector m hm`. -/
def rank (v : InvVector m hm) : ℕ := ∑ i : Fin n, ∑ j : Fin (m i), v.vec i j

/-- Definitional unfolding of `InvVector.rank`. -/
theorem rank_def (v : InvVector m hm) :
    v.rank = ∑ i : Fin n, ∑ j : Fin (m i), v.vec i j := (rfl)

instance instPartialOrder : PartialOrder (InvVector m hm) where
  le u v := ∀ (i : Fin n) (j : Fin (m i)), u.vec i j ≤ v.vec i j
  le_refl _ _ _ := le_rfl
  le_trans _ _ _ huv hvw i j := (huv i j).trans (hvw i j)
  le_antisymm _ _ huv hvu := InvVector.ext (funext fun i ↦ funext fun j ↦
    le_antisymm (huv i j) (hvu i j))

/-- Definitional unfolding of `≤` on `InvVector m hm`. -/
theorem le_def (u v : InvVector m hm) :
    (u ≤ v) = ∀ (i : Fin n) (j : Fin (m i)), u.vec i j ≤ v.vec i j := (rfl)

/-- Componentwise characterization of `u ≤ v` in `InvVector m hm`. -/
@[simp, grind =] theorem le_iff {u v : InvVector m hm} :
    u ≤ v ↔ ∀ (i : Fin n) (j : Fin (m i)), u.vec i j ≤ v.vec i j := Iff.rfl

instance instDecidableLE : DecidableRel ((· ≤ ·) : InvVector m hm → InvVector m hm → Prop) :=
  fun u v ↦ decidable_of_iff
    (∀ (i : Fin n) (j : Fin (m i)), u.vec i j ≤ v.vec i j) InvVector.le_iff.symm

instance instDecidableLT : DecidableRel ((· < ·) : InvVector m hm → InvVector m hm → Prop) :=
  fun u v ↦ decidable_of_iff (u ≤ v ∧ ¬ v ≤ u) lt_iff_le_not_ge.symm

instance instLocallyFiniteOrder : LocallyFiniteOrder (InvVector m hm) :=
  Fintype.toLocallyFiniteOrder

/-- Monotonicity of `InvVector.rank` with respect to `≤`. -/
theorem rank_le_of_le {u v : InvVector m hm} (h : u ≤ v) : u.rank ≤ v.rank := by
  rw [rank_def, rank_def]
  exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ h i j

/-- Strict monotonicity of `InvVector.rank` with respect to `<`. -/
theorem rank_lt_of_lt {u v : InvVector m hm} (h : u < v) : u.rank < v.rank := by
  have hle : u ≤ v := h.le
  have hne : ∃ (i₀ : Fin n) (j₀ : Fin (m i₀)), u.vec i₀ j₀ < v.vec i₀ j₀ := by
    by_contra hnot; push Not at hnot
    exact h.ne (le_antisymm hle fun i j ↦ hnot i j)
  obtain ⟨i₀, j₀, hlt⟩ := hne
  rw [rank_def, rank_def]
  exact Finset.sum_lt_sum (fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hle i j)
    ⟨i₀, Finset.mem_univ i₀, Finset.sum_lt_sum (fun j _ ↦ hle i₀ j)
      ⟨j₀, Finset.mem_univ j₀, hlt⟩⟩

instance instSemilatticeSup : SemilatticeSup (InvVector m hm) where
  sup u v :=
    { vec := fun i j ↦ max (u.vec i j) (v.vec i j)
      vec_zero' := fun i ↦ by simp
      vec_mono' := fun i _ _ hj ↦ max_le_max (u.vec_mono i hj) (v.vec_mono i hj)
      vec_le' := fun i j ↦ max_le (u.vec_le i j) (v.vec_le i j) }
  le_sup_left _ _ _ _ := le_max_left _ _
  le_sup_right _ _ _ _ := le_max_right _ _
  sup_le _ _ _ hu hv i j := max_le (hu i j) (hv i j)

/-- Coordinatewise evaluation of `u ⊔ v` in `InvVector m hm`. -/
@[simp, grind =] theorem sup_vec (u v : InvVector m hm) (i : Fin n) (j : Fin (m i)) :
    (u ⊔ v).vec i j = max (u.vec i j) (v.vec i j) := (rfl)

instance instSemilatticeInf : SemilatticeInf (InvVector m hm) where
  inf u v :=
    { vec := fun i j ↦ min (u.vec i j) (v.vec i j)
      vec_zero' := fun i ↦ by simp
      vec_mono' := fun i _ _ hj ↦ min_le_min (u.vec_mono i hj) (v.vec_mono i hj)
      vec_le' := fun i j ↦ (min_le_left _ _).trans (u.vec_le i j) }
  inf_le_left _ _ _ _ := min_le_left _ _
  inf_le_right _ _ _ _ := min_le_right _ _
  le_inf _ _ _ hu hv i j := le_min (hu i j) (hv i j)

/-- Coordinatewise evaluation of `u ⊓ v` in `InvVector m hm`. -/
@[simp, grind =] theorem inf_vec (u v : InvVector m hm) (i : Fin n) (j : Fin (m i)) :
    (u ⊓ v).vec i j = min (u.vec i j) (v.vec i j) := (rfl)

instance instLattice : Lattice (InvVector m hm) where

instance instOrderBot : OrderBot (InvVector m hm) where
  bot :=
    { vec := fun _ _ ↦ 0
      vec_zero' := fun _ ↦ rfl
      vec_mono' := fun _ _ _ _ ↦ le_rfl
      vec_le' := fun _ _ ↦ Nat.zero_le _ }
  bot_le _ _ _ := Nat.zero_le _

/-- Every coordinate of `⊥ : InvVector m hm` is `0`. -/
@[simp, grind =] theorem bot_vec (i : Fin n) (j : Fin (m i)) :
    (⊥ : InvVector m hm).vec i j = 0 := (rfl)

/-- `InvVector.rank` of `⊥ : InvVector m hm` is `0`. -/
@[simp] theorem rank_bot : (⊥ : InvVector m hm).rank = 0 := by simp [rank_def]

instance instOrderTop : OrderTop (InvVector m hm) where
  top :=
    { vec := fun i j ↦ if j.1 = 0 then 0 else ∑ k ∈ Finset.Ioi i, m k
      vec_zero' := fun _ ↦ rfl
      vec_mono' := fun i j₁ j₂ hj ↦ by
        change (if j₁.1 = 0 then 0 else _) ≤ (if j₂.1 = 0 then 0 else _)
        split_ifs with h1 h2 h2
        · exact le_rfl
        · exact Nat.zero_le _
        · exact False.elim (h1 (Nat.eq_zero_of_le_zero ((Fin.le_def.mp hj).trans h2.le)))
        · exact le_rfl
      vec_le' := fun i j ↦ by
        split_ifs <;> [exact Nat.zero_le _; exact le_rfl] }
  le_top v i j := by
    change v.vec i j ≤ if j.1 = 0 then 0 else ∑ k ∈ Finset.Ioi i, m k
    split_ifs with hj
    · rw [v.vec_zero_of_val_eq_zero hj]
    · exact v.vec_le i j

/-- Coordinate evaluation of `⊤ : InvVector m hm`. -/
@[simp, grind =] theorem top_vec (i : Fin n) (j : Fin (m i)) :
    (⊤ : InvVector m hm).vec i j = if j.1 = 0 then 0 else ∑ k ∈ Finset.Ioi i, m k := by rfl

instance instBoundedOrder : BoundedOrder (InvVector m hm) where

instance instInhabited : Inhabited (InvVector m hm) := ⟨⊥⟩

end InvVector

/-- Covering characterization in `InvVector m hm`: `u ⋖ v` holds if and only if `u` and `v`
differ at a single coordinate `(i₀, j₀)` where `v.vec i₀ j₀ = u.vec i₀ j₀ + 1`. -/
theorem invVector_covBy_iff {n : ℕ} {m : Fin n → ℕ} {hm : ∀ i, 0 < m i}
    {u v : InvVector m hm} :
    CovBy u v ↔ ∃ (i₀ : Fin n) (j₀ : Fin (m i₀)),
      v.vec i₀ j₀ = u.vec i₀ j₀ + 1 ∧
      (∀ j ≠ j₀, v.vec i₀ j = u.vec i₀ j) ∧
      (∀ i ≠ i₀, v.vec i = u.vec i) := by
  refine ⟨fun hcov ↦ ?_, fun ⟨i₀, j₀, hinc, hsame, hother⟩ ↦ ?_⟩
  · have hlt := hcov.lt
    have hex_i : ∃ i : Fin n, u.vec i ≠ v.vec i := by
      by_contra hnot; push Not at hnot; exact hlt.ne (InvVector.ext (funext hnot))
    obtain ⟨i₀, hi₀⟩ := hex_i
    let S := Finset.univ.filter fun j : Fin (m i₀) ↦ u.vec i₀ j < v.vec i₀ j
    have hne_j : S.Nonempty := by
      by_contra hnot; rw [Finset.not_nonempty_iff_eq_empty] at hnot
      apply hi₀; funext j
      have hnot_lt : ¬ (u.vec i₀ j < v.vec i₀ j) := fun h ↦
        (Finset.eq_empty_iff_forall_notMem.mp hnot j) (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
      exact le_antisymm (hlt.le i₀ j) (not_lt.mp hnot_lt)
    let j₀ := S.max' hne_j
    have hj₀_lt : u.vec i₀ j₀ < v.vec i₀ j₀ := (Finset.mem_filter.mp (S.max'_mem hne_j)).2
    have hj₀_max : ∀ j : Fin (m i₀), j₀ < j → u.vec i₀ j = v.vec i₀ j := fun j hj ↦ by
      have hnot_mem : j ∉ S := fun hm ↦ (S.le_max' j hm).not_gt hj
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hnot_mem
      exact le_antisymm (hlt.le i₀ j) (not_lt.mp hnot_mem)
    let w : InvVector m hm :=
      { vec := fun i j ↦ if i = i₀ ∧ j.1 = j₀.1 then u.vec i j + 1 else u.vec i j
        vec_zero' := fun i ↦ by
          change (if i = i₀ ∧ (0 : ℕ) = j₀.1 then _ else _) = 0
          split_ifs with h
          · rcases h with ⟨rfl, hj0⟩
            rw [show j₀ = ⟨0, hm i⟩ from Fin.ext hj0.symm, u.vec_zero, v.vec_zero] at hj₀_lt
            exact absurd hj₀_lt (lt_irrefl 0)
          · exact u.vec_zero i
        vec_mono' := fun i j₁ j₂ hj ↦ by
          change (if i = i₀ ∧ j₁.1 = j₀.1 then _ else _) ≤ (if i = i₀ ∧ j₂.1 = j₀.1 then _ else _)
          split_ifs with h1 h2 h2
          · exact Nat.add_le_add_right (u.vec_mono i hj) 1
          · rcases h1 with ⟨rfl, hj1⟩
            have hj1eq : j₁ = j₀ := Fin.ext hj1
            have hlt12 : j₀ < j₂ := lt_of_le_of_ne (hj1eq ▸ hj) fun heq ↦
              h2 ⟨rfl, congrArg Fin.val heq.symm⟩
            rw [hj1eq, hj₀_max j₂ hlt12]
            exact hj₀_lt.trans_le (v.vec_mono i (hj1eq ▸ hj))
          · exact (u.vec_mono i hj).trans (Nat.le_succ _)
          · exact u.vec_mono i hj
        vec_le' := fun i j ↦ by
          split_ifs with h
          · rcases h with ⟨rfl, hj'⟩; rw [show j = j₀ from Fin.ext hj']
            exact hj₀_lt.trans_le (v.vec_le i j₀)
          · exact u.vec_le i j }
    have huw : u < w := lt_of_le_of_ne (fun i j ↦ by
        change u.vec i j ≤ if _ then _ else _; split_ifs <;> [exact Nat.le_succ _; exact le_rfl])
      fun heq ↦ by
        have hwj := congrArg (fun x : InvVector m hm ↦ x.vec i₀ j₀) heq
        change u.vec i₀ j₀ = if i₀ = i₀ ∧ j₀.1 = j₀.1 then _ else _ at hwj
        split_ifs at hwj with h_eq <;> [omega; exact h_eq ⟨rfl, rfl⟩]
    have hwv : w ≤ v := fun i j ↦ by
      change (if i = i₀ ∧ j.1 = j₀.1 then _ else _) ≤ _
      split_ifs with h
      · rcases h with ⟨rfl, hj'⟩; rw [show j = j₀ from Fin.ext hj']; exact hj₀_lt
      · exact hlt.le i j
    have hw_eq := (hcov.eq_or_eq huw.le hwv).resolve_left huw.ne'
    refine ⟨i₀, j₀, ?_, fun j hj ↦ ?_, fun i hi ↦ ?_⟩
    · rw [← hw_eq]; change (if i₀ = i₀ ∧ j₀.1 = j₀.1 then _ else _) = _; simp
    · rw [← hw_eq]; change (if i₀ = i₀ ∧ j.1 = j₀.1 then _ else _) = _
      split_ifs with h_eq <;> [exact absurd (Fin.ext h_eq.2) hj; rfl]
    · rw [← hw_eq]; funext j; change (if i = i₀ ∧ j.1 = j₀.1 then _ else _) = _
      split_ifs with h_eq <;> [exact absurd h_eq.1 hi; rfl]
  · have huv : u ≤ v := fun i j ↦ by
      by_cases hi : i = i₀
      · subst hi; by_cases hj : j = j₀ <;> [exact hj ▸ hinc ▸ Nat.le_succ _; rw [hsame j hj]]
      · rw [hother i hi]
    have hlt : u < v := lt_of_le_of_ne huv fun heq ↦ by
      have h := congrArg (fun x : InvVector m hm ↦ x.vec i₀ j₀) heq; omega
    refine ⟨hlt, fun w huw hwv ↦ ?_⟩
    have hfix : ∀ (i : Fin n) (j : Fin (m i)), ¬ (i = i₀ ∧ j.1 = j₀.1) →
        w.vec i j = u.vec i j ∧ v.vec i j = u.vec i j := fun i j hne ↦ by
      by_cases hi : i = i₀
      · subst hi; have hj : j ≠ j₀ := fun h ↦ hne ⟨rfl, congrArg Fin.val h⟩
        have hw1 := huw.le i j; have hw2 := hwv.le i j
        rw [hsame j hj] at hw2; exact ⟨le_antisymm hw2 hw1, hsame j hj⟩
      · have hw1 := huw.le i j; have hw2 := hwv.le i j
        have hoth := congrFun (hother i hi) j
        rw [hoth] at hw2; exact ⟨le_antisymm hw2 hw1, hoth⟩
    rcases Nat.eq_or_lt_of_le (huw.le i₀ j₀) with h_eq | h_lt
    · apply huw.ne; ext i j
      by_cases hi : i = i₀
      · subst hi; by_cases hj : j = j₀
        · subst hj; exact h_eq
        · exact (hfix i j fun h ↦ hj (Fin.ext h.2)).1.symm
      · exact (hfix i j fun h ↦ hi h.1).1.symm
    · apply hwv.ne; ext i j
      by_cases hi : i = i₀
      · subst hi; by_cases hj : j = j₀
        · subst hj; have hw2 := hwv.le i j; omega
        · have hf := hfix i j fun h ↦ hj (Fin.ext h.2); exact hf.1.trans hf.2.symm
      · have hf := hfix i j fun h ↦ hi h.1; exact hf.1.trans hf.2.symm

/-- Every covering step `u ⋖ v` in `InvVector m hm` increases `InvVector.rank` by `1`. -/
theorem InvVector.rank_covBy {n : ℕ} {m : Fin n → ℕ} {hm : ∀ i, 0 < m i}
    {u v : InvVector m hm} (h : CovBy u v) : v.rank = u.rank + 1 := by
  obtain ⟨i₀, j₀, hinc, hsame, hother⟩ := invVector_covBy_iff.mp h
  rw [InvVector.rank_def, InvVector.rank_def,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
    ← Finset.add_sum_erase Finset.univ (fun i ↦ ∑ j : Fin (m i), u.vec i j) (Finset.mem_univ i₀)]
  have hrest : ∑ i ∈ Finset.univ.erase i₀, ∑ j : Fin (m i), v.vec i j =
      ∑ i ∈ Finset.univ.erase i₀, ∑ j : Fin (m i), u.vec i j :=
    Finset.sum_congr rfl fun i hi ↦ by rw [hother i (Finset.mem_erase.mp hi).1]
  have hblk : ∑ j : Fin (m i₀), v.vec i₀ j = (∑ j : Fin (m i₀), u.vec i₀ j) + 1 := by
    rw [← Finset.add_sum_erase Finset.univ (v.vec i₀) (Finset.mem_univ j₀),
      ← Finset.add_sum_erase Finset.univ (u.vec i₀) (Finset.mem_univ j₀)]
    have hrem : ∑ j ∈ Finset.univ.erase j₀, v.vec i₀ j =
        ∑ j ∈ Finset.univ.erase j₀, u.vec i₀ j :=
      Finset.sum_congr rfl fun j hj ↦ hsame j (Finset.mem_erase.mp hj).1
    rw [hinc, hrem]; omega
  rw [hrest, hblk]; omega

end InvVectorLattice

/-! ### Inversion vector bijection `barcodeEquivInvVector` -/

section InversionBijection

/-- Insert a single label `i` at threshold `t` into an indexed list `ys : List (Fin n × ℕ)`,
continuing with `tailFn` once `t ≤ pos`. -/
def InvVector.insertBlockStep {n : ℕ} (i : Fin n) (t : ℕ)
    (tailFn : List (Fin n × ℕ) → List (Fin n)) : List (Fin n × ℕ) → List (Fin n)
  | [] => i :: tailFn []
  | (y, pos) :: ys' =>
    if t ≤ pos then i :: tailFn ((y, pos) :: ys')
    else y :: insertBlockStep i t tailFn ys'

/-- Interleave `ts.length` copies of label `i` with a list `ys : List (Fin n × ℕ)` of indexed
larger-label entries, inserting each copy before the first `(y, pos)` with `t ≤ pos`. -/
def InvVector.insertBlock {n : ℕ} (i : Fin n) :
    List ℕ → List (Fin n × ℕ) → List (Fin n)
  | [], ys => ys.map Prod.fst
  | t :: ts', ys => InvVector.insertBlockStep i t (insertBlock i ts') ys

private lemma insertBlock_nil_left {n : ℕ} (i : Fin n) (ys : List (Fin n × ℕ)) :
    InvVector.insertBlock i [] ys = ys.map Prod.fst := rfl

private lemma insertBlock_nil_right {n : ℕ} (i : Fin n) (ts : List ℕ) :
    InvVector.insertBlock i ts [] = List.replicate ts.length i := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [InvVector.insertBlock, InvVector.insertBlockStep, ih, List.replicate_succ]

private lemma insertBlock_cons_cons {n : ℕ} (i : Fin n) (t : ℕ) (ts : List ℕ)
    (y : Fin n) (pos : ℕ) (ys : List (Fin n × ℕ)) :
    InvVector.insertBlock i (t :: ts) ((y, pos) :: ys) =
      if t ≤ pos then i :: InvVector.insertBlock i ts ((y, pos) :: ys)
      else y :: InvVector.insertBlock i (t :: ts) ys := rfl

private lemma list_map_fst_zipIdx {α : Type*} (l : List α) (k : ℕ) :
    (l.zipIdx k).map Prod.fst = l := by
  induction l generalizing k with
  | nil => simp
  | cons x xs ih => simp [List.zipIdx_cons, ih]

private lemma insertBlock_perm {n : ℕ} (i : Fin n) (ts : List ℕ) (ys : List (Fin n × ℕ)) :
    (InvVector.insertBlock i ts ys).Perm (List.replicate ts.length i ++ ys.map Prod.fst) := by
  induction ts generalizing ys with
  | nil => simp [insertBlock_nil_left]
  | cons t ts ih_ts =>
    induction ys with
    | nil => simp [insertBlock_nil_right]
    | cons yp ys ih_ys =>
      rcases yp with ⟨y, pos⟩
      rw [insertBlock_cons_cons]
      split_ifs with hle
      · simpa [List.replicate_succ] using (ih_ts ((y, pos) :: ys)).cons i
      · exact (ih_ys.cons y).trans
          (by simpa using (List.perm_middle (l₁ := List.replicate (ts.length + 1) i)).symm)

private lemma insertBlock_length {n : ℕ} (i : Fin n) (ts : List ℕ) (ys : List (Fin n × ℕ)) :
    (InvVector.insertBlock i ts ys).length = ts.length + ys.length := by
  simpa using (insertBlock_perm i ts ys).length_eq

private lemma insertBlock_count {n : ℕ} (i : Fin n) (ts : List ℕ) (ys : List (Fin n × ℕ))
    (k : Fin n) :
    (InvVector.insertBlock i ts ys).count k =
      (if k = i then ts.length else 0) + (ys.map Prod.fst).count k := by
  rw [(insertBlock_perm i ts ys).count_eq, List.count_append, List.count_replicate]
  by_cases hki : k = i <;> simp [hki, Ne.symm]

private lemma insertBlock_mem {n : ℕ} {i x : Fin n} {ts : List ℕ} {ys : List (Fin n × ℕ)} :
    x ∈ InvVector.insertBlock i ts ys → x = i ∨ x ∈ ys.map Prod.fst := by
  intro hx
  have hx' := (insertBlock_perm i ts ys).mem_iff.mp hx
  rw [List.mem_append, List.mem_replicate] at hx'
  rcases hx' with ⟨_, rfl⟩ | hmem <;> [exact Or.inl rfl; exact Or.inr hmem]

private lemma insertBlock_filter_false {n : ℕ} (i : Fin n) (P : Fin n → Bool) (hPi : P i = false)
    (ts : List ℕ) (ys : List (Fin n × ℕ)) :
    (InvVector.insertBlock i ts ys).filter P = (ys.map Prod.fst).filter P := by
  induction ts generalizing ys with
  | nil => simp [insertBlock_nil_left]
  | cons t ts ih_ts =>
    induction ys with
    | nil =>
      rw [insertBlock_nil_right, List.map_nil, List.filter_nil, List.filter_eq_nil_iff]
      intro x hx; rw [List.mem_replicate] at hx; rw [hx.2, hPi]; simp
    | cons yp ys ih_ys =>
      rcases yp with ⟨y, pos⟩
      rw [insertBlock_cons_cons]
      split_ifs with hle
      · rw [List.filter_cons, hPi]; exact ih_ts ((y, pos) :: ys)
      · rw [List.filter_cons, List.map_cons, List.filter_cons, ih_ys]

private lemma insertBlock_head_of_zero {n : ℕ} (i : Fin n) (ts : List ℕ) (xs : List (Fin n)) :
    InvVector.insertBlock i (0 :: ts) (xs.zipIdx 0) =
      i :: InvVector.insertBlock i ts (xs.zipIdx 0) := by
  cases xs with
  | nil => simp [insertBlock_nil_right, List.replicate_succ]
  | cons x xs => simp [insertBlock_cons_cons, List.zipIdx_cons]

private lemma insertBlock_countP_before {n : ℕ} (i : Fin n) :
    ∀ (ts : List ℕ) (xs : List (Fin n)) (off : ℕ),
      ts.Pairwise (· ≤ ·) →
      (∀ t ∈ ts, off ≤ t ∧ t ≤ off + xs.length) →
      (∀ x ∈ xs, i < x) →
      ∀ (k : ℕ) (hk : k < (InvVector.insertBlock i ts (xs.zipIdx off)).length),
        (InvVector.insertBlock i ts (xs.zipIdx off))[k] = i →
        ∃ (hj : ((InvVector.insertBlock i ts (xs.zipIdx off)).take k).count i < ts.length),
          ((InvVector.insertBlock i ts (xs.zipIdx off)).take k).countP
              (fun x ↦ decide (i < x)) =
            ts[((InvVector.insertBlock i ts (xs.zipIdx off)).take k).count i] - off := by
  intro ts
  induction ts with
  | nil =>
    intro xs off _ _ hgt k hk heq
    have hk' : k < xs.length := by simpa [insertBlock_nil_left] using hk
    have heq' : xs[k]'hk' = i := by simpa [insertBlock_nil_left, list_map_fst_zipIdx] using heq
    exact False.elim ((hgt _ (by rw [← heq']; exact List.getElem_mem hk')).ne' rfl)
  | cons t ts ih_ts =>
    intro xs
    induction xs with
    | nil =>
      intro off _ hbnd _ k hk _
      simp only [List.zipIdx_nil, insertBlock_nil_right] at hk ⊢
      have hk_lt : k < (t :: ts).length := by simpa [List.length_replicate] using hk
      have htake : (List.replicate (t :: ts).length i).take k = List.replicate k i := by
        rw [List.take_replicate, min_eq_left hk_lt.le]
      simp only [htake, List.count_replicate, beq_self_eq_true, ite_true, List.countP_replicate,
        lt_self_iff_false, decide_false, Bool.false_eq_true, ite_false]
      refine ⟨hk_lt, ?_⟩
      have hb := hbnd _ (List.getElem_mem hk_lt)
      simp only [List.length_nil, add_zero] at hb
      omega
    | cons x xs ih_xs =>
      intro off hsort hbnd hgt k hk heq
      by_cases hle : t ≤ off
      · simp only [List.zipIdx_cons, insertBlock_cons_cons, hle, ite_true] at hk heq ⊢
        cases k with
        | zero =>
          have hb := hbnd t (by simp)
          exact ⟨by simp, by simp; omega⟩
        | succ k' =>
          obtain ⟨hj', hcnt'⟩ := ih_ts (x :: xs) off (List.pairwise_cons.mp hsort).2
            (fun t' ht' ↦ hbnd t' (by simp [ht'])) hgt k' (by simpa using hk) (by simpa using heq)
          simp only [List.take_succ_cons, List.count_cons, beq_self_eq_true, ite_true,
            List.countP_cons, lt_self_iff_false, decide_false, Bool.false_eq_true, ite_false,
            add_zero]
          refine ⟨by simpa using Nat.succ_lt_succ hj', ?_⟩
          simpa only [List.getElem_cons_succ, List.zipIdx_cons] using hcnt'
      · have hix : i < x := hgt x (by simp)
        simp only [List.zipIdx_cons, insertBlock_cons_cons, hle, ite_false] at hk heq ⊢
        cases k with
        | zero =>
          simp only [List.getElem_cons_zero] at heq
          exact absurd heq.symm hix.ne
        | succ k' =>
          have hbnd_tail : ∀ t' ∈ t :: ts, off + 1 ≤ t' ∧ t' ≤ off + 1 + xs.length := by
            intro t' ht'
            have hb := hbnd t' ht'
            simp only [List.length_cons] at hb
            have hle_t : t ≤ t' := by
              rcases List.mem_cons.mp ht' with rfl | hmem
              · exact le_rfl
              · exact (List.pairwise_cons.mp hsort).1 t' hmem
            omega
          obtain ⟨hj', hcnt'⟩ := ih_xs (off + 1) hsort hbnd_tail (fun y hy ↦ hgt y (by simp [hy]))
            k' (by simpa using hk) (by simpa using heq)
          simp only [List.take_succ_cons, List.count_cons, List.countP_cons, hix, decide_true]
          have hbeq : (x == i) = false := beq_false_of_ne hix.ne'
          simp only [hbeq, Bool.false_eq_true, ite_false, add_zero]
          refine ⟨hj', ?_⟩
          have hsub_eq : ∀ a b : ℕ, b + 1 ≤ a → a - (b + 1) + 1 = a - b := fun a b h ↦ by omega
          rw [hcnt']
          exact hsub_eq _ off (hbnd_tail _ (List.getElem_mem hj')).1

private lemma list_take_ofFn {α : Type*} {M : ℕ} (f : Fin M → α) (k : Fin M) :
    (List.ofFn f).take k.1 = List.ofFn (fun p : Fin k.1 ↦ f ⟨p.1, p.2.trans k.2⟩) := by
  refine List.ext_getElem (by simp) fun p hp1 hp2 ↦ ?_
  simp

private lemma list_ofFn_take_countP {α : Type*} {M : ℕ} (f : Fin M → α) (k : Fin M)
    (P : α → Bool) :
    ((List.ofFn f).take k.1).countP P =
      (Finset.univ.filter fun p : Fin M ↦ p < k ∧ P (f p) = true).card := by
  rw [list_take_ofFn, List.countP_ofFn]
  refine Finset.card_bij (fun p _ ↦ ⟨p.1, p.2.trans k.2⟩)
    (fun p hp ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨Fin.lt_def.mpr p.2, hp⟩)
    (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val (n := M)) h))
    (fun p hp ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨⟨p.1, Fin.lt_def.mp hp.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2⟩,
        Fin.ext rfl⟩)

private lemma list_ofFn_take_count {α : Type*} [DecidableEq α] {M : ℕ} (f : Fin M → α)
    (k : Fin M) (a : α) :
    ((List.ofFn f).take k.1).count a =
      (Finset.univ.filter fun p : Fin M ↦ p < k ∧ f p = a).card := by
  rw [List.count_eq_countP, list_ofFn_take_countP]
  simp only [beq_iff_eq]

private lemma filter_take_preserves_counts {α : Type*} [DecidableEq α] (P Q : α → Bool) (i : α)
    (hPi : P i = true) (hQP : ∀ x, Q x = true → P x = true) :
    ∀ (zs : List α) (k : ℕ) (hk : k < zs.length), zs[k] = i →
      ∃ (k' : ℕ) (hk' : k' < (zs.filter P).length),
        (zs.filter P)[k'] = i ∧
        ((zs.filter P).take k').count i = (zs.take k).count i ∧
        ((zs.filter P).take k').countP Q = (zs.take k).countP Q := by
  intro zs
  induction zs with
  | nil => intro k hk; simp at hk
  | cons z zs ih =>
    intro k hk heq
    by_cases hPz : P z = true
    · rw [List.filter_cons_of_pos hPz]
      cases k with
      | zero => exact ⟨0, by simp, heq, by simp, by simp⟩
      | succ k' =>
        obtain ⟨r', hr', heq', hcnt', hcntP'⟩ := ih k' (by simpa using hk) heq
        refine ⟨r' + 1, Nat.succ_lt_succ hr', heq', ?_, ?_⟩
        · simp [List.take_succ_cons, List.count_cons, hcnt']
        · simp [List.take_succ_cons, List.countP_cons, hcntP']
    · have hPz_false : P z = false := Bool.eq_false_iff.mpr hPz
      rw [List.filter_cons_of_neg (by simp [hPz_false])]
      have hzi : z ≠ i := fun h ↦ by subst h; exact hPz hPi
      have hQz : Q z = false := Bool.eq_false_iff.mpr fun h ↦ hPz (hQP z h)
      cases k with
      | zero => exact absurd heq hzi
      | succ k' =>
        obtain ⟨r', hr', heq', hcnt', hcntP'⟩ := ih k' (by simpa using hk) heq
        refine ⟨r', hr', heq', ?_, ?_⟩
        · simpa [List.take_succ_cons, List.count_cons, hzi] using hcnt'
        · simpa [List.take_succ_cons, List.countP_cons, hQz] using hcntP'

/-- Iteratively construct the suffix word on blocks `{k | r ≤ k.1}` from an inversion vector `v`
by inserting each block `i = r` from `n - 1` down to `0`. -/
def InvVector.suffixWord {n : ℕ} {m : Fin n → ℕ} {hm : ∀ i, 0 < m i}
    (v : InvVector m hm) (r : ℕ) : List (Fin n) :=
  if hr : r < n then
    InvVector.insertBlock ⟨r, hr⟩ (List.ofFn (v.vec ⟨r, hr⟩)) ((suffixWord v (r + 1)).zipIdx 0)
  else []
termination_by n - r

private lemma suffixWord_lt {n : ℕ} {m : Fin n → ℕ} {hm : ∀ i, 0 < m i}
    (v : InvVector m hm) {r : ℕ} (hr : r < n) :
    v.suffixWord r =
      InvVector.insertBlock ⟨r, hr⟩ (List.ofFn (v.vec ⟨r, hr⟩))
        ((v.suffixWord (r + 1)).zipIdx 0) := by
  conv_lhs => rw [InvVector.suffixWord]
  split_ifs; rfl

private lemma suffixWord_ge_len {n : ℕ} {m : Fin n → ℕ} {hm : ∀ i, 0 < m i}
    (v : InvVector m hm) {r : ℕ} (hr : n ≤ r) :
    v.suffixWord r = [] := by
  conv_lhs => rw [InvVector.suffixWord]
  split_ifs with h
  · exact absurd h (not_lt.mpr hr)
  · rfl

private lemma suffixWord_ge {n : ℕ} {m : Fin n → ℕ} {hm : ∀ i, 0 < m i}
    (v : InvVector m hm) (r : ℕ) :
    ∀ x ∈ v.suffixWord r, r ≤ x.1 := by
  fun_induction InvVector.suffixWord v r with
  | case1 r hr ih =>
    intro x hx
    rcases insertBlock_mem hx with rfl | hmem
    · exact le_rfl
    · rw [list_map_fst_zipIdx] at hmem
      exact Nat.le_of_succ_le (ih x hmem)
  | case2 r hr => intro x hx; simp at hx

private lemma suffixWord_count {n : ℕ} {m : Fin n → ℕ} {hm : ∀ i, 0 < m i}
    (v : InvVector m hm) (r : ℕ) (k : Fin n) :
    (v.suffixWord r).count k = if r ≤ k.1 then m k else 0 := by
  fun_induction InvVector.suffixWord v r with
  | case1 r hr ih =>
    rw [insertBlock_count, list_map_fst_zipIdx, ih, List.length_ofFn]
    by_cases hk : k = ⟨r, hr⟩
    · subst hk; simp [show ¬ (r + 1 ≤ r) by omega]
    · have hne : k.1 ≠ r := fun h ↦ hk (Fin.ext h)
      have hiff : r ≤ k.1 ↔ r + 1 ≤ k.1 := by omega
      simp [hk, hiff]
  | case2 r hr =>
    have hnot : ¬ (r ≤ k.1) := by have := k.2; omega
    simp [hnot]

private lemma suffixWord_length {n : ℕ} {m : Fin n → ℕ} {hm : ∀ i, 0 < m i}
    (v : InvVector m hm) (r : ℕ) :
    (v.suffixWord r).length =
      ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ r ≤ k.1), m k := by
  fun_induction InvVector.suffixWord v r with
  | case1 r hr ih =>
    rw [insertBlock_length, List.length_zipIdx, List.length_ofFn, ih]
    have hins : Finset.univ.filter (fun k : Fin n ↦ r ≤ k.1) =
        insert ⟨r, hr⟩ (Finset.univ.filter fun k : Fin n ↦ r + 1 ≤ k.1) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    have hnot : (⟨r, hr⟩ : Fin n) ∉ Finset.univ.filter fun k : Fin n ↦ r + 1 ≤ k.1 := by simp
    rw [hins, Finset.sum_insert hnot]
  | case2 r hr =>
    have hemp : Finset.univ.filter (fun k : Fin n ↦ r ≤ k.1) = ∅ := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_le]
      exact Nat.lt_of_lt_of_le k.2 (not_lt.mp hr)
    simp [hemp]

private lemma suffixWord_length_succ {n : ℕ} {m : Fin n → ℕ} {hm : ∀ i, 0 < m i}
    (v : InvVector m hm) (i : Fin n) :
    (v.suffixWord (i.1 + 1)).length = ∑ k ∈ Finset.Ioi i, m k := by
  rw [suffixWord_length]; congr 1; ext k
  rw [Finset.mem_filter, Finset.mem_Ioi, Fin.lt_def]
  simp only [Finset.mem_univ, true_and]; omega

private lemma suffixWord_filter_ge {n : ℕ} {m : Fin n → ℕ} {hm : ∀ i, 0 < m i}
    (v : InvVector m hm) (r s : ℕ) (hrs : r ≤ s) :
    (v.suffixWord r).filter (fun x ↦ decide (s ≤ x.1)) = v.suffixWord s := by
  fun_induction InvVector.suffixWord v r with
  | case1 r hr ih =>
    by_cases hsr : s = r
    · subst hsr
      rw [← suffixWord_lt v hr, List.filter_eq_self]
      intro x hx; simpa using suffixWord_ge v s x hx
    · have hrs' : r + 1 ≤ s := by omega
      have hfalse : decide (s ≤ (⟨r, hr⟩ : Fin n).1) = false := by
        simp [show ¬ (s ≤ r) by omega]
      rw [insertBlock_filter_false _ _ hfalse, list_map_fst_zipIdx, ih hrs']
  | case2 r hr => simp [suffixWord_ge_len v (hrs.trans' (not_lt.mp hr))]

private lemma suffixWord_head {n : ℕ} {m : Fin n → ℕ} {hm : ∀ i, 0 < m i}
    (v : InvVector m hm) (i : Fin n) :
    ∃ rest, v.suffixWord i.1 = i :: rest := by
  rw [suffixWord_lt v i.2]
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (hm i).ne'
  have hofFn : List.ofFn (v.vec i) =
      0 :: List.ofFn (fun j : Fin k ↦ v.vec i ⟨j.1 + 1, by omega⟩) := by
    rw [← v.vec_zero i]
    refine List.ext_getElem (by simp [hk]) fun p hp1 hp2 ↦ ?_
    cases p <;> simp
  rw [show (⟨i.1, i.2⟩ : Fin n) = i from Fin.eta i i.2, hofFn, insertBlock_head_of_zero]
  exact ⟨_, rfl⟩

private lemma exists_lt_of_filter_head {α : Type*} (P : α → Bool) {i₁ i₂ : α} (hne : i₁ ≠ i₂)
    (hPi₂ : P i₂ = true) :
    ∀ (l : List α) {rest : List α}, l.filter P = i₁ :: rest →
      ∀ (p : ℕ) (hp : p < l.length), l[p] = i₂ → ∃ q, ∃ (_ : q < p), l[q] = i₁ := by
  intro l
  induction l with
  | nil => intro _ _ p hp; simp at hp
  | cons x xs ih =>
    intro rest hfilt p hp heq
    cases p with
    | zero =>
      simp only [List.getElem_cons_zero] at heq; subst heq
      rw [List.filter_cons_of_pos hPi₂] at hfilt
      exact absurd (List.cons.inj hfilt).1 hne.symm
    | succ p' =>
      by_cases hPx : P x = true
      · rw [List.filter_cons_of_pos hPx] at hfilt
        exact ⟨0, Nat.succ_pos p', (List.cons.inj hfilt).1⟩
      · rw [List.filter_cons_of_neg hPx] at hfilt
        obtain ⟨q', hq', hqeq⟩ := ih hfilt p' (by simpa using hp) heq
        exact ⟨q' + 1, Nat.succ_lt_succ hq', hqeq⟩

/-- Reconstruct a barcode in `BL(m)` from an inversion vector `v : InvVector m hm` by
iteratively inserting each block `i` from `n - 1` down to `0`. -/
def InvVector.toBarcode {n : ℕ} {m : Fin n → ℕ} {hm : ∀ i, 0 < m i}
    (v : InvVector m hm) : Barcode m hm where
  word p := (v.suffixWord 0)[p.1]'(by rw [suffixWord_length]; simp)
  count_eq' i := by
    have hlen : (v.suffixWord 0).length = ∑ k : Fin n, m k := by
      rw [suffixWord_length]; simp
    have hfilt : (Finset.univ.filter fun p : Fin (∑ k, m k) ↦
        (v.suffixWord 0)[p.1]'(by omega) = i).card = (v.suffixWord 0).count i := by
      conv_rhs => rw [List.count_eq_countP, ← List.ofFn_getElem (xs := v.suffixWord 0),
        List.countP_ofFn]
      refine Finset.card_bij (fun p _ ↦ ⟨p.1, by omega⟩)
        (fun p hp ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, beq_iff_eq, true_and] at hp ⊢
          exact hp)
        (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val (n := (v.suffixWord 0).length)) h))
        (fun p hp ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, beq_iff_eq, true_and] at hp
          exact ⟨⟨p.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, Fin.ext rfl⟩)
    rw [hfilt, suffixWord_count]
    simp
  firstOcc_strictMono' i₁ i₂ hi := by
    rw [wordFirstOcc_lt_iff]
    intro p hp
    obtain ⟨rest, hhead⟩ := suffixWord_head v i₁
    have hfilt := suffixWord_filter_ge v 0 i₁.1 (Nat.zero_le _)
    rw [hhead] at hfilt
    have hlen : (v.suffixWord 0).length = ∑ k : Fin n, m k := by
      rw [suffixWord_length]; simp
    obtain ⟨q, hq, hqeq⟩ := exists_lt_of_filter_head (fun x : Fin n ↦ decide (i₁.1 ≤ x.1))
      hi.ne (by simp [hi.le]) (v.suffixWord 0) hfilt p.1 (by omega) hp
    exact ⟨⟨q, hq.trans p.2⟩, hq, hqeq⟩

/-- Underlying list of `v.toBarcode.word` is `v.suffixWord 0`. -/
theorem list_ofFn_toBarcode_word {n : ℕ} {m : Fin n → ℕ} {hm : ∀ i, 0 < m i}
    (v : InvVector m hm) :
    List.ofFn v.toBarcode.word = v.suffixWord 0 := by
  have hlen : (v.suffixWord 0).length = ∑ k : Fin n, m k := by
    rw [suffixWord_length]; simp
  refine List.ext_getElem (by simp [hlen]) fun p hp1 hp2 ↦ ?_
  simp [InvVector.toBarcode]

private lemma invVector_of_toBarcode {n : ℕ} {m : Fin n → ℕ} {hm : ∀ i, 0 < m i}
    (v : InvVector m hm) (i : Fin n) (j : Fin (m i)) :
    v.toBarcode.phi i j = v.vec i j := by
  let s := v.toBarcode
  let k := s.toPerm.symm (finSigmaFinEquiv ⟨i, j⟩)
  have hk_prop : s.word k = i ∧ s.rankAt k = j.1 :=
    (s.toPerm_symm_finSigmaFinEquiv_eq_iff).mp rfl
  have hk_rank : ((List.ofFn s.word).take k.1).count i = j.1 := by
    rw [list_ofFn_take_count, ← hk_prop.2, Barcode.rankAt_def, hk_prop.1]
  have hk_phi : ((List.ofFn s.word).take k.1).countP (fun x ↦ decide (i < x)) = s.phi i j := by
    rw [list_ofFn_take_countP, Barcode.phi_def]
    congr 1
  obtain ⟨k', hk', heq', hcnt', hphi'⟩ := filter_take_preserves_counts
    (fun x : Fin n ↦ decide (i.1 ≤ x.1)) (fun x : Fin n ↦ decide (i < x)) i (by simp)
    (fun x hx ↦ by simp only [decide_eq_true_eq] at hx ⊢; exact hx.le)
    (List.ofFn s.word) k.1 (by simp) (by simp [hk_prop.1])
  have hcomb : (List.ofFn s.word).filter (fun x ↦ decide (i.1 ≤ x.1)) =
      InvVector.insertBlock i (List.ofFn (v.vec i)) ((v.suffixWord (i.1 + 1)).zipIdx 0) := by
    rw [show s = v.toBarcode from rfl, list_ofFn_toBarcode_word,
      suffixWord_filter_ge v 0 i.1 (Nat.zero_le _), suffixWord_lt v i.2,
      show (⟨i.1, i.2⟩ : Fin n) = i from Fin.eta i i.2]
  have hsort : (List.ofFn (v.vec i)).Pairwise (· ≤ ·) := by
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    simp only [List.getElem_ofFn]
    exact v.vec_mono i (Fin.mk_le_mk.mpr hab.le)
  have hbnd : ∀ t ∈ List.ofFn (v.vec i),
      0 ≤ t ∧ t ≤ 0 + (v.suffixWord (i.1 + 1)).length := by
    intro t ht
    rw [List.mem_ofFn] at ht; obtain ⟨j', rfl⟩ := ht
    refine ⟨Nat.zero_le _, ?_⟩
    rw [Nat.zero_add, suffixWord_length_succ]
    exact v.vec_le i j'
  have hgt : ∀ x ∈ v.suffixWord (i.1 + 1), i < x := fun x hx ↦
    Fin.lt_def.mpr (Nat.lt_of_succ_le (suffixWord_ge v (i.1 + 1) x hx))
  have hk'_len : k' < (InvVector.insertBlock i (List.ofFn (v.vec i))
      ((v.suffixWord (i.1 + 1)).zipIdx 0)).length := hcomb ▸ hk'
  have heq'_m : (InvVector.insertBlock i (List.ofFn (v.vec i))
      ((v.suffixWord (i.1 + 1)).zipIdx 0))[k']'hk'_len = i := by
    have hopt : (InvVector.insertBlock i (List.ofFn (v.vec i))
        ((v.suffixWord (i.1 + 1)).zipIdx 0))[k']? = some i := by
      rw [← hcomb, List.getElem?_eq_getElem hk', heq']
    exact Option.some.inj ((List.getElem?_eq_getElem hk'_len).symm.trans hopt)
  obtain ⟨hj, hcntP⟩ := insertBlock_countP_before i (List.ofFn (v.vec i))
    (v.suffixWord (i.1 + 1)) 0 hsort hbnd hgt k' hk'_len heq'_m
  have hcnt'' : ((InvVector.insertBlock i (List.ofFn (v.vec i))
      ((v.suffixWord (i.1 + 1)).zipIdx 0)).take k').count i = j.1 := by
    rw [← hcomb, hcnt', hk_rank]
  have hphi'' : ((InvVector.insertBlock i (List.ofFn (v.vec i))
      ((v.suffixWord (i.1 + 1)).zipIdx 0)).take k').countP (fun x ↦ decide (i < x)) =
      s.phi i j := by
    rw [← hcomb, hphi', hk_phi]
  rw [← hphi'', hcntP, Nat.sub_zero]
  simp [hcnt'']

private lemma barcode_word_eq_of_phi_eq {n : ℕ} {m : Fin n → ℕ} {hm : ∀ i, 0 < m i}
    {s t : Barcode m hm} (hphi : ∀ i j, s.phi i j = t.phi i j) : s.word = t.word := by
  have hlt_absurd : ∀ {a b : Barcode m hm} (p : Fin (∑ i, m i)),
      (∀ q < p, a.word q = b.word q) → a.word p < b.word p →
      (∀ i j, a.phi i j = b.phi i j) → False := by
    intro a b p ih hlt hab
    let i := a.word p
    let j : Fin (m i) := ⟨a.rankAt p, a.rankAt_lt p⟩
    have ha_pos : a.toPerm.symm (finSigmaFinEquiv ⟨i, j⟩) = p :=
      (a.toPerm_symm_finSigmaFinEquiv_eq_iff).mpr ⟨rfl, rfl⟩
    let p' := b.toPerm.symm (finSigmaFinEquiv ⟨i, j⟩)
    have hb_prop : b.word p' = i ∧ b.rankAt p' = j.1 :=
      (b.toPerm_symm_finSigmaFinEquiv_eq_iff).mp rfl
    have hp_lt_p' : p < p' := by
      by_contra hnot
      rcases eq_or_lt_of_le (not_lt.mp hnot) with hp_eq | hp'_lt
      · rw [hp_eq] at hb_prop; exact hlt.ne' hb_prop.1
      · have hrank_eq : b.rankAt p' = (Finset.univ.filter fun q ↦ q < p' ∧ a.word q = i).card := by
          rw [Barcode.rankAt_def, hb_prop.1]
          congr 1; ext q
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_congr_right_iff]
          intro hqp'; rw [ih q (hqp'.trans hp'_lt)]
        have hsub : (Finset.univ.filter fun q ↦ q < p' ∧ a.word q = i) ⊂
            (Finset.univ.filter fun q ↦ q < p ∧ a.word q = i) := by
          rw [Finset.ssubset_iff_of_subset fun q hq ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
            exact ⟨hq.1.trans hp'_lt, hq.2⟩]
          exact ⟨p', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp'_lt,
            (ih p' hp'_lt).trans hb_prop.1⟩, fun hmem ↦ (Finset.mem_filter.mp hmem).2.1.false⟩
        have hlt_card := Finset.card_lt_card hsub
        rw [← hrank_eq, ← Barcode.rankAt_def] at hlt_card
        exact hlt_card.ne hb_prop.2
    have hphi_sub : (Finset.univ.filter fun q ↦ q < p ∧ i < a.word q) ⊂
        (Finset.univ.filter fun q ↦ q < p' ∧ i < b.word q) := by
      rw [Finset.ssubset_iff_of_subset fun q hq ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        exact ⟨hq.1.trans hp_lt_p', ih q hq.1 ▸ hq.2⟩]
      exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_lt_p', hlt⟩,
        fun hmem ↦ (Finset.mem_filter.mp hmem).2.1.false⟩
    have hphi_lt := Finset.card_lt_card hphi_sub
    have hphi_eq : a.phi i j = (Finset.univ.filter fun q ↦ q < p ∧ i < a.word q).card := by
      rw [Barcode.phi_def, ha_pos]
    rw [← hphi_eq] at hphi_lt
    change a.phi i j < b.phi i j at hphi_lt
    exact hphi_lt.ne (hab i j)
  funext p
  induction hval : p.1 using Nat.strong_induction_on generalizing p with
  | ind k ih =>
    have ih' : ∀ q < p, s.word q = t.word q := fun q hq ↦
      ih q.1 (hval ▸ Fin.lt_def.mp hq) q rfl
    rcases lt_trichotomy (s.word p) (t.word p) with hlt | heq | hgt
    · exact absurd hlt (fun h ↦ hlt_absurd p ih' h hphi)
    · exact heq
    · exact absurd hgt (fun h ↦ hlt_absurd p (fun q hq ↦ (ih' q hq).symm) h
        fun i j ↦ (hphi i j).symm)

/-- Injectivity of the inversion vector map `s ↦ s.phi` on `Barcode m hm`. -/
theorem Barcode.phi_injective {n : ℕ} {m : Fin n → ℕ} {hm : ∀ i, 0 < m i}
    {s t : Barcode m hm} (h : ∀ i j, s.phi i j = t.phi i j) : s = t :=
  Barcode.ext (barcode_word_eq_of_phi_eq h)

/-- Bijection `f : BL(m) ≃ V(m)` sending each barcode `s` to its inversion vector
`fun i j ↦ s.phi i j`. -/
def barcodeEquivInvVector {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 0 < m i) :
    Barcode m hm ≃ InvVector m hm where
  toFun s := ⟨s.phi, s.phi_zero, s.phi_mono, s.phi_le_sum_gt⟩
  invFun v := v.toBarcode
  left_inv s := by
    exact Barcode.phi_injective fun i j ↦ invVector_of_toBarcode
      ⟨s.phi, s.phi_zero, s.phi_mono, s.phi_le_sum_gt⟩ i j
  right_inv v := by ext i j; exact invVector_of_toBarcode v i j

/-- Forward evaluation of `barcodeEquivInvVector` on coordinates. -/
@[simp, grind =] theorem barcodeEquivInvVector_apply_vec {n : ℕ} (m : Fin n → ℕ)
    (hm : ∀ i, 0 < m i) (s : Barcode m hm) (i : Fin n) (j : Fin (m i)) :
    (barcodeEquivInvVector m hm s).vec i j = s.phi i j := by rfl

/-- Inverse evaluation of `barcodeEquivInvVector` equals `InvVector.toBarcode`. -/
@[simp, grind =] theorem barcodeEquivInvVector_symm_apply {n : ℕ} (m : Fin n → ℕ)
    (hm : ∀ i, 0 < m i) (v : InvVector m hm) :
    (barcodeEquivInvVector m hm).symm v = v.toBarcode := by rfl

/-- Applying `Barcode.phi` to `InvVector.toBarcode v` recovers `v.vec`. -/
@[simp, grind =] theorem InvVector.phi_toBarcode {n : ℕ} {m : Fin n → ℕ} {hm : ∀ i, 0 < m i}
    (v : InvVector m hm) (i : Fin n) (j : Fin (m i)) :
    v.toBarcode.phi i j = v.vec i j :=
  invVector_of_toBarcode v i j

/-- Inverse evaluation of `barcodeEquivInvVector` recovers coordinates via `phi`. -/
theorem phi_barcodeEquivInvVector_symm {n : ℕ} (m : Fin n → ℕ)
    (hm : ∀ i, 0 < m i) (v : InvVector m hm) (i : Fin n) (j : Fin (m i)) :
    ((barcodeEquivInvVector m hm).symm v).phi i j = v.vec i j :=
  invVector_of_toBarcode v i j

/-- `barcodeEquivInvVector` preserves rank: `(barcodeEquivInvVector m hm s).rank = s.invCount`. -/
theorem rank_barcodeEquivInvVector {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 0 < m i)
    (s : Barcode m hm) :
    (barcodeEquivInvVector m hm s).rank = s.invCount := by
  rw [InvVector.rank_def]
  exact s.sum_phi_eq_invCount

/-- Inverse `barcodeEquivInvVector` sends `InvVector.rank` to `Barcode.invCount`. -/
theorem invCount_barcodeEquivInvVector_symm {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 0 < m i)
    (v : InvVector m hm) :
    ((barcodeEquivInvVector m hm).symm v).invCount = v.rank := by
  rw [← rank_barcodeEquivInvVector, (barcodeEquivInvVector m hm).apply_symm_apply]

private lemma phi_eq_of_barcodeStep_ne {n : ℕ} {m : Fin n → ℕ} {hm : ∀ i, 0 < m i}
    {s t : Barcode m hm} (k : Fin ((∑ i, m i) - 1))
    (hlt_w : s.word (TauCeti.BraidGroup.strand k) <
      s.word (TauCeti.BraidGroup.strandSucc k))
    (hword : t.word = s.word ∘
      Equiv.swap (TauCeti.BraidGroup.strand k) (TauCeti.BraidGroup.strandSucc k))
    (hperm : t.toPerm = s.toPerm * TauCeti.BraidGroup.transposition k)
    {i : Fin n} {j : Fin (m i)}
    (hne : s.toPerm.symm (finSigmaFinEquiv ⟨i, j⟩) ≠ TauCeti.BraidGroup.strand k) :
    t.phi i j = s.phi i j := by
  let sk := TauCeti.BraidGroup.strand k
  let sk1 := TauCeti.BraidGroup.strandSucc k
  have htsymm : t.toPerm.symm = Equiv.swap sk sk1 * s.toPerm.symm := by
    rw [← Equiv.Perm.inv_def, hperm, mul_inv_rev,
      inv_eq_of_mul_eq_one_right (TauCeti.BraidGroup.transposition_mul_self k),
      Equiv.Perm.inv_def, TauCeti.BraidGroup.transposition_eq_swap]
  have hsk_val : sk.1 = k.1 := TauCeti.BraidGroup.val_strand k
  have hsk1_val : sk1.1 = k.1 + 1 := TauCeti.BraidGroup.val_strandSucc k
  have hsk_lt_sk1 : sk < sk1 := Fin.lt_def.mpr (by omega)
  have hlt_sk1 : ∀ p : Fin (∑ r, m r), p < sk1 ↔ p < sk ∨ p = sk := fun p ↦ by
    simp only [Fin.lt_def, Fin.ext_iff]; omega
  have htw_eq : ∀ p : Fin (∑ r, m r), p < sk → t.word p = s.word p := fun p hp ↦ by
    rw [hword, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hp.ne (hp.trans hsk_lt_sk1).ne]
  let p₀ := s.toPerm.symm (finSigmaFinEquiv ⟨i, j⟩)
  rw [Barcode.phi_def, Barcode.phi_def]
  by_cases hp₀_sk1 : p₀ = sk1
  · have htp : t.toPerm.symm (finSigmaFinEquiv ⟨i, j⟩) = sk := by
      rw [htsymm, Equiv.Perm.mul_apply]; change Equiv.swap sk sk1 p₀ = sk
      rw [hp₀_sk1, Equiv.swap_apply_right]
    have hi_eq : i = s.word sk1 := ((s.toPerm_symm_finSigmaFinEquiv_eq_iff).mp hp₀_sk1).1.symm
    rw [htp]; change (Finset.univ.filter fun p ↦ p < sk ∧ i < t.word p).card =
      (Finset.univ.filter fun p ↦ p < p₀ ∧ i < s.word p).card
    rw [hp₀_sk1]; congr 1; ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hlt_sk1]
    refine ⟨fun ⟨hp, hgt⟩ ↦ ⟨Or.inl hp, htw_eq p hp ▸ hgt⟩, ?_⟩
    rintro ⟨hp | rfl, hgt⟩
    · exact ⟨hp, (htw_eq p hp).symm ▸ hgt⟩
    · exact absurd (hi_eq ▸ hgt : s.word sk1 < s.word sk) hlt_w.not_gt
  · have htp : t.toPerm.symm (finSigmaFinEquiv ⟨i, j⟩) = p₀ := by
      rw [htsymm, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne hp₀_sk1]
    rw [htp]; refine Finset.card_equiv (Equiv.swap sk sk1) fun p ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hword, Function.comp_apply]
    have hswap_lt : Equiv.swap sk sk1 p < p₀ ↔ p < p₀ := by
      have hp0_ne1 : p₀.1 ≠ k.1 := fun h ↦ hne (Fin.ext (h.trans hsk_val.symm))
      have hp0_ne2 : p₀.1 ≠ k.1 + 1 := fun h ↦ hp₀_sk1 (Fin.ext (h.trans hsk1_val.symm))
      rw [Equiv.swap_apply_def]
      split_ifs with h1 h2
      · subst h1; simp only [Fin.lt_def]; omega
      · subst h2; simp only [Fin.lt_def]; omega
      · rfl
    rw [hswap_lt]

/-- `barcodeEquivInvVector` preserves covering relations `CovBy`. -/
theorem barcodeEquivInvVector_covBy {n : ℕ} {m : Fin n → ℕ} {hm : ∀ i, 0 < m i}
    {s t : Barcode m hm} (h : CovBy s t) :
    CovBy (barcodeEquivInvVector m hm s) (barcodeEquivInvVector m hm t) := by
  obtain ⟨k, hlt_w, hword⟩ := covBy_iff_barcodeStep.mp h
  obtain ⟨k', hperm, -⟩ := (covBy_iff_barcodeStep.mp h).toPerm_eq
  have hk_eq : k' = k := by
    have hsw : t.word = s.word ∘ ⇑(TauCeti.BraidGroup.transposition k') := by
      rw [t.word_eq_blockLabel_comp_toPerm, hperm]; ext p; simp
    by_contra hne
    have hne_val : k'.1 ≠ k.1 := fun h ↦ hne (Fin.ext h)
    rcases lt_or_gt_of_ne hne_val with hlt | hgt
    · have hfix : TauCeti.BraidGroup.transposition k' (TauCeti.BraidGroup.strandSucc k) =
          TauCeti.BraidGroup.strandSucc k := by
        rw [TauCeti.BraidGroup.transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne] <;>
          simp only [ne_eq, Fin.ext_iff, TauCeti.BraidGroup.val_strand,
            TauCeti.BraidGroup.val_strandSucc] <;> omega
      have htw := congrArg (fun f ↦ f (TauCeti.BraidGroup.strandSucc k)) hsw
      rw [Function.comp_apply, hfix, hword, Function.comp_apply, Equiv.swap_apply_right] at htw
      exact hlt_w.ne htw
    · have hfix : TauCeti.BraidGroup.transposition k' (TauCeti.BraidGroup.strand k) =
          TauCeti.BraidGroup.strand k := by
        rw [TauCeti.BraidGroup.transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne] <;>
          simp only [ne_eq, Fin.ext_iff, TauCeti.BraidGroup.val_strand,
            TauCeti.BraidGroup.val_strandSucc] <;> omega
      have htw := congrArg (fun f ↦ f (TauCeti.BraidGroup.strand k)) hsw
      rw [Function.comp_apply, hfix, hword, Function.comp_apply, Equiv.swap_apply_left] at htw
      exact hlt_w.ne htw.symm
  obtain rfl := hk_eq.symm
  let sk := TauCeti.BraidGroup.strand k
  let sk1 := TauCeti.BraidGroup.strandSucc k
  let i₀ : Fin n := s.word sk
  let j₀ : Fin (m i₀) := ⟨s.rankAt sk, s.rankAt_lt sk⟩
  have hs_pos : s.toPerm.symm (finSigmaFinEquiv ⟨i₀, j₀⟩) = sk :=
    (s.toPerm_symm_finSigmaFinEquiv_eq_iff).mpr ⟨rfl, rfl⟩
  have ht_pos : t.toPerm.symm (finSigmaFinEquiv ⟨i₀, j₀⟩) = sk1 := by
    rw [← Equiv.Perm.inv_def, hperm, mul_inv_rev,
      inv_eq_of_mul_eq_one_right (TauCeti.BraidGroup.transposition_mul_self k),
      Equiv.Perm.inv_def, TauCeti.BraidGroup.transposition_eq_swap,
      Equiv.Perm.mul_apply, hs_pos, Equiv.swap_apply_left]
  rw [invVector_covBy_iff]
  refine ⟨i₀, j₀, ?_, fun j hj ↦ ?_, fun i hi ↦ ?_⟩
  · simp only [barcodeEquivInvVector_apply_vec, Barcode.phi_def, hs_pos, ht_pos]
    have hset : (Finset.univ.filter fun p : Fin (∑ r, m r) ↦ p < sk1 ∧ i₀ < t.word p) =
        insert sk (Finset.univ.filter fun p : Fin (∑ r, m r) ↦ p < sk ∧ i₀ < s.word p) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      have hlt_sk1 : p < sk1 ↔ p < sk ∨ p = sk := by
        simp only [Fin.lt_def, Fin.ext_iff, sk, sk1,
          TauCeti.BraidGroup.val_strand, TauCeti.BraidGroup.val_strandSucc]; omega
      have hsk_lt : sk < sk1 := Fin.lt_def.mpr (by simp [sk, sk1])
      rw [hlt_sk1]
      refine ⟨?_, ?_⟩
      · rintro ⟨hp | rfl, hgt⟩
        · right; refine ⟨hp, ?_⟩
          rwa [hword, Function.comp_apply,
            Equiv.swap_apply_of_ne_of_ne hp.ne (hp.trans hsk_lt).ne] at hgt
        · exact Or.inl rfl
      · rintro (rfl | ⟨hp, hgt⟩)
        · refine ⟨Or.inr rfl, ?_⟩
          rwa [hword, Function.comp_apply, Equiv.swap_apply_left]
        · refine ⟨Or.inl hp, ?_⟩
          rwa [hword, Function.comp_apply,
            Equiv.swap_apply_of_ne_of_ne hp.ne (hp.trans hsk_lt).ne]
    rw [hset, Finset.card_insert_of_notMem (by simp)]
  · exact phi_eq_of_barcodeStep_ne k hlt_w hword hperm fun heq ↦
      hj (Fin.ext ((s.toPerm_symm_finSigmaFinEquiv_eq_iff).mp heq).2.symm)
  · funext j
    exact phi_eq_of_barcodeStep_ne k hlt_w hword hperm fun heq ↦
      hi ((s.toPerm_symm_finSigmaFinEquiv_eq_iff).mp heq).1.symm

/-- `barcodeEquivInvVector` is order-preserving (`Monotone`). -/
theorem monotone_barcodeEquivInvVector {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 0 < m i) :
    Monotone (barcodeEquivInvVector m hm) := by
  intro s t hst
  rw [Barcode.le_def] at hst
  induction hst with
  | refl => exact le_rfl
  | tail _ hstep ih => exact ih.trans (barcodeEquivInvVector_covBy hstep.covBy).le

end InversionBijection

/-! ### Non-order-isomorphism witness on `BL(2, 2, 2)` -/

section NonIsoWitness

/-- Inversion vector `⟨0, 2; 0, 0; 0, 0⟩ ∈ V(2, 2, 2)`. -/
def exampleTwoTwoTwoVecA : InvVector ![2, 2, 2] (by decide) where
  vec i j := match i.1, j.1 with
    | 0, 1 => 2
    | _, _ => 0
  vec_zero' i := by fin_cases i <;> rfl
  vec_mono' i j₁ j₂ hj := by fin_cases i <;> fin_cases j₁ <;> fin_cases j₂ <;> revert hj <;> decide
  vec_le' i j := by fin_cases i <;> fin_cases j <;> decide

/-- Inversion vector `⟨0, 2; 0, 1; 0, 0⟩ ∈ V(2, 2, 2)`. -/
def exampleTwoTwoTwoVecB : InvVector ![2, 2, 2] (by decide) where
  vec i j := match i.1, j.1 with
    | 0, 1 => 2
    | 1, 1 => 1
    | _, _ => 0
  vec_zero' i := by fin_cases i <;> rfl
  vec_mono' i j₁ j₂ hj := by fin_cases i <;> fin_cases j₁ <;> fin_cases j₂ <;> revert hj <;> decide
  vec_le' i j := by fin_cases i <;> fin_cases j <;> decide

/-- Concrete barcode `1₁ 2₁ 2₂ 1₂ 3₁ 3₂ ∈ BL(2, 2, 2)`. -/
def exampleTwoTwoTwoA : Barcode ![2, 2, 2] (by decide) :=
  (barcodeEquivInvVector ![2, 2, 2] (by decide)).symm exampleTwoTwoTwoVecA

/-- Concrete barcode `1₁ 2₁ 3₁ 1₂ 2₂ 3₂ ∈ BL(2, 2, 2)`. -/
def exampleTwoTwoTwoB : Barcode ![2, 2, 2] (by decide) :=
  (barcodeEquivInvVector ![2, 2, 2] (by decide)).symm exampleTwoTwoTwoVecB

private lemma toPerm_symm_of_word_list {n : ℕ} {m : Fin n → ℕ} {hm : ∀ i, 0 < m i}
    (s : Barcode m hm) (l : List (Fin n)) (hl : List.ofFn s.word = l)
    {i : Fin n} {j : Fin (m i)} {k : Fin (∑ r, m r)}
    (h1 : l[k.1]'(by rw [← hl]; simp) = i)
    (h2 : (l.take k.1).count i = j.1) :
    s.toPerm.symm (finSigmaFinEquiv ⟨i, j⟩) = k := by
  rw [Barcode.toPerm_symm_finSigmaFinEquiv_eq_iff]
  have hw : s.word k = i := by simpa [← hl] using h1
  refine ⟨hw, ?_⟩
  rw [Barcode.rankAt_def, ← list_ofFn_take_count, hw, hl]
  exact h2

/-- On `BL(2, 2, 2)`, `barcodeEquivInvVector` is not an order isomorphism:
`f(1₁ 2₁ 2₂ 1₂ 3₁ 3₂) ⋖ f(1₁ 2₁ 3₁ 1₂ 2₂ 3₂)` in `V(2, 2, 2)` while
`¬ (1₁ 2₁ 2₂ 1₂ 3₁ 3₂ ≤ 1₁ 2₁ 3₁ 1₂ 2₂ 3₂)` in `BL(2, 2, 2)`. -/
theorem barcodeEquivInvVector_not_orderReflecting :
    ∃ s t : Barcode ![2, 2, 2] (by decide),
      CovBy (barcodeEquivInvVector ![2, 2, 2] (by decide) s)
        (barcodeEquivInvVector ![2, 2, 2] (by decide) t) ∧
      barcodeEquivInvVector ![2, 2, 2] (by decide) s ≤
        barcodeEquivInvVector ![2, 2, 2] (by decide) t ∧
      ¬ (s ≤ t) := by
  have hcov_vec : CovBy exampleTwoTwoTwoVecA exampleTwoTwoTwoVecB := by
    rw [invVector_covBy_iff]
    refine ⟨⟨1, by decide⟩, ⟨1, by decide⟩, rfl, fun j hj ↦ ?_, fun i hi ↦ ?_⟩
    · fin_cases j <;> [rfl; exact absurd rfl hj]
    · fin_cases i
      · funext j; fin_cases j <;> rfl
      · exact absurd rfl hi
      · funext j; fin_cases j <;> rfl
  have hcov : CovBy (barcodeEquivInvVector ![2, 2, 2] (by decide) exampleTwoTwoTwoA)
      (barcodeEquivInvVector ![2, 2, 2] (by decide) exampleTwoTwoTwoB) := by
    rw [exampleTwoTwoTwoA, exampleTwoTwoTwoB, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hcov_vec
  refine ⟨exampleTwoTwoTwoA, exampleTwoTwoTwoB, hcov, hcov.le, fun hle ↦ ?_⟩
  rw [Barcode.le_iff_perm_inversion] at hle
  have hwA : List.ofFn exampleTwoTwoTwoA.word = [0, 1, 1, 0, 2, 2] := by
    rw [exampleTwoTwoTwoA, barcodeEquivInvVector_symm_apply, list_ofFn_toBarcode_word,
      suffixWord_lt exampleTwoTwoTwoVecA (by decide : 0 < 3),
      suffixWord_lt exampleTwoTwoTwoVecA (by decide : 1 < 3),
      suffixWord_lt exampleTwoTwoTwoVecA (by decide : 2 < 3),
      suffixWord_ge_len exampleTwoTwoTwoVecA (by decide : 3 ≤ 3)]
    decide
  have hwB : List.ofFn exampleTwoTwoTwoB.word = [0, 1, 2, 0, 1, 2] := by
    rw [exampleTwoTwoTwoB, barcodeEquivInvVector_symm_apply, list_ofFn_toBarcode_word,
      suffixWord_lt exampleTwoTwoTwoVecB (by decide : 0 < 3),
      suffixWord_lt exampleTwoTwoTwoVecB (by decide : 1 < 3),
      suffixWord_lt exampleTwoTwoTwoVecB (by decide : 2 < 3),
      suffixWord_ge_len exampleTwoTwoTwoVecB (by decide : 3 ≤ 3)]
    decide
  let x := finSigmaFinEquiv (n := ![2, 2, 2]) ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩
  let y := finSigmaFinEquiv (n := ![2, 2, 2]) ⟨⟨1, by decide⟩, ⟨1, by decide⟩⟩
  have hxy : x < y := finSigmaFinEquiv_mk_lt_mk_of_lt (by decide) _ _
  have hAx := toPerm_symm_of_word_list exampleTwoTwoTwoA [0, 1, 1, 0, 2, 2] hwA
    (i := ⟨0, by decide⟩) (j := ⟨1, by decide⟩) (k := ⟨3, by decide⟩) rfl (by decide)
  have hAy := toPerm_symm_of_word_list exampleTwoTwoTwoA [0, 1, 1, 0, 2, 2] hwA
    (i := ⟨1, by decide⟩) (j := ⟨1, by decide⟩) (k := ⟨2, by decide⟩) rfl (by decide)
  have hBx := toPerm_symm_of_word_list exampleTwoTwoTwoB [0, 1, 2, 0, 1, 2] hwB
    (i := ⟨0, by decide⟩) (j := ⟨1, by decide⟩) (k := ⟨3, by decide⟩) rfl (by decide)
  have hBy := toPerm_symm_of_word_list exampleTwoTwoTwoB [0, 1, 2, 0, 1, 2] hwB
    (i := ⟨1, by decide⟩) (j := ⟨1, by decide⟩) (k := ⟨4, by decide⟩) rfl (by decide)
  have hltA : exampleTwoTwoTwoA.toPerm.symm y < exampleTwoTwoTwoA.toPerm.symm x := by
    rw [hAx, hAy]; decide
  have hltB := hle hxy hltA
  rw [hBx, hBy] at hltB
  exact absurd hltB (by decide)

end NonIsoWitness

/-! ### Equivalence with rectangular partitions and Theorem `thm:rank_gen_func` -/

section RankGeneratingFunction

/-- Equivalence between `InvVector m hm` and products of rectangular partition boxes
`Π i : Fin n, QAnalogue.rectBox (m i - 1) (∑ k ∈ Finset.Ioi i, m k)`, reversing each block's
nonzero coordinates so monotone vectors become antitone partitions. -/
def invVectorEquivPiRectBox {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 0 < m i) :
    InvVector m hm ≃ Π i : Fin n, QAnalogue.rectBox (m i - 1) (∑ k ∈ Finset.Ioi i, m k) where
  toFun v i :=
    ⟨fun j ↦ v.vec i ⟨m i - 1 - j.1, by omega⟩,
      QAnalogue.mem_rectBox_iff.mpr
        ⟨fun j₁ j₂ hj ↦ v.vec_mono i (Fin.mk_le_mk.mpr (by
            have hj1 := j₁.2; have hj2 := j₂.2; have hij : j₁.1 ≤ j₂.1 := hj; omega)),
          fun j ↦ v.vec_le i _⟩⟩
  invFun f :=
    { vec := fun i j ↦
        if h : j.1 = 0 then 0 else (f i).1 ⟨m i - 1 - j.1, by have := j.2; omega⟩
      vec_zero' := fun i ↦ by simp
      vec_mono' := fun i j₁ j₂ hj ↦ by
        change (if h : j₁.1 = 0 then 0 else _) ≤ (if h : j₂.1 = 0 then 0 else _)
        split_ifs with h1 h2 h2
        · exact le_rfl
        · exact Nat.zero_le _
        · exact False.elim (h1 (Nat.eq_zero_of_le_zero ((Fin.le_def.mp hj).trans h2.le)))
        · exact (QAnalogue.mem_rectBox_iff.mp (f i).2).1
            (Fin.mk_le_mk.mpr (by have hj1 := j₁.2; have hj2 := j₂.2; omega))
      vec_le' := fun i j ↦ by
        split_ifs with h
        · exact Nat.zero_le _
        · exact (QAnalogue.mem_rectBox_iff.mp (f i).2).2 _ }
  left_inv v := by
    ext i j
    change (if h : j.1 = 0 then 0 else v.vec i ⟨m i - 1 - (m i - 1 - j.1), _⟩) = v.vec i j
    split_ifs with hj
    · exact (v.vec_zero_of_val_eq_zero hj).symm
    · congr 1; apply Fin.ext; dsimp only; have := j.2; omega
  right_inv f := by
    funext i; apply Subtype.ext; funext j
    change (if h : m i - 1 - j.1 = 0 then 0 else (f i).1 ⟨m i - 1 - (m i - 1 - j.1), _⟩) =
      (f i).1 j
    split_ifs with h
    · exact absurd h (by have := j.2; omega)
    · exact congrArg (f i).1 (Fin.ext (by dsimp only; have := j.2; omega))

/-- Forward evaluation of `invVectorEquivPiRectBox`. -/
@[simp, grind =] theorem invVectorEquivPiRectBox_apply_coe {n : ℕ} (m : Fin n → ℕ)
    (hm : ∀ i, 0 < m i) (v : InvVector m hm) (i : Fin n) (j : Fin (m i - 1)) :
    (invVectorEquivPiRectBox m hm v i : Fin (m i - 1) → ℕ) j =
      v.vec i ⟨m i - 1 - j.1, by omega⟩ := by rfl

/-- Inverse evaluation of `invVectorEquivPiRectBox`. -/
@[simp, grind =] theorem invVectorEquivPiRectBox_symm_apply_vec {n : ℕ} (m : Fin n → ℕ)
    (hm : ∀ i, 0 < m i)
    (f : Π i : Fin n, QAnalogue.rectBox (m i - 1) (∑ k ∈ Finset.Ioi i, m k))
    (i : Fin n) (j : Fin (m i)) :
    ((invVectorEquivPiRectBox m hm).symm f).vec i j =
      if hj : j.1 = 0 then 0 else (f i : Fin (m i - 1) → ℕ) ⟨m i - 1 - j.1, by
        have hpos := hm i; have := j.2; omega⟩ := by rfl

/-- `invVectorEquivPiRectBox` preserves total coordinate sums. -/
theorem sum_invVectorEquivPiRectBox {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 0 < m i)
    (v : InvVector m hm) :
    (∑ i : Fin n, ∑ j : Fin (m i - 1),
      (invVectorEquivPiRectBox m hm v i : Fin (m i - 1) → ℕ) j) = v.rank := by
  rw [InvVector.rank_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmi : m i = (m i - 1) + 1 := (Nat.sub_add_cancel (hm i)).symm
  have hcast : ∑ j : Fin (m i), v.vec i j =
      ∑ j : Fin ((m i - 1) + 1), v.vec i (Fin.cast hmi.symm j) :=
    Fintype.sum_equiv (finCongr hmi) _ _ fun _ ↦ rfl
  rw [hcast, Fin.sum_univ_succ]
  have hz : v.vec i (Fin.cast hmi.symm 0) = 0 := v.vec_zero_of_val_eq_zero rfl
  rw [hz, zero_add]
  refine Fintype.sum_bijective Fin.rev Fin.rev_involutive.bijective _ _ fun j ↦ ?_
  rw [invVectorEquivPiRectBox_apply_coe]
  congr 1; apply Fin.ext
  simp only [Fin.val_cast, Fin.val_succ, Fin.val_rev]
  have := j.2; omega

private lemma sum_Ioi_add_sub_one {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 0 < m i) (i : Fin n) :
    (∑ k ∈ Finset.Ioi i, m k) + (m i - 1) = (∑ j ∈ Finset.Ici i, m j) - 1 := by
  have hici : ∑ j ∈ Finset.Ici i, m j = m i + ∑ k ∈ Finset.Ioi i, m k := by
    rw [← Finset.insert_Ioi, Finset.sum_insert Finset.notMem_Ioi_self]
  have hpos := hm i
  omega

/-- Over any commutative semiring `R`, the `q`-weight sum over `InvVector m hm` factors as the
product of Gaussian `q`-binomial coefficients. -/
theorem sum_q_pow_invVector_eq {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 0 < m i)
    {R : Type*} [CommSemiring R] (q : R) :
    ∑ v : InvVector m hm, q ^ v.rank =
      ∏ i : Fin n, QAnalogue.qBinom q ((∑ j ∈ Finset.Ici i, m j) - 1) (m i - 1) := by
  calc ∑ v : InvVector m hm, q ^ v.rank
      = ∑ f : (Π i : Fin n, QAnalogue.rectBox (m i - 1) (∑ k ∈ Finset.Ioi i, m k)),
          q ^ (∑ i : Fin n, ∑ j : Fin (m i - 1), (f i : Fin (m i - 1) → ℕ) j) := by
        refine Fintype.sum_equiv (invVectorEquivPiRectBox m hm) _ _ fun v ↦ ?_
        rw [sum_invVectorEquivPiRectBox]
    _ = ∑ f : (Π i : Fin n, QAnalogue.rectBox (m i - 1) (∑ k ∈ Finset.Ioi i, m k)),
          ∏ i : Fin n, q ^ (∑ j : Fin (m i - 1), (f i : Fin (m i - 1) → ℕ) j) := by
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        rw [Finset.prod_pow_eq_pow_sum]
    _ = ∏ i : Fin n, ∑ lam : QAnalogue.rectBox (m i - 1) (∑ k ∈ Finset.Ioi i, m k),
          q ^ (∑ j : Fin (m i - 1), (lam : Fin (m i - 1) → ℕ) j) :=
        (Fintype.prod_sum fun i (lam : QAnalogue.rectBox (m i - 1) (∑ k ∈ Finset.Ioi i, m k)) ↦
          q ^ (∑ j : Fin (m i - 1), (lam : Fin (m i - 1) → ℕ) j)).symm
    _ = ∏ i : Fin n, QAnalogue.qBinom q ((∑ j ∈ Finset.Ici i, m j) - 1) (m i - 1) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_coe_sort (QAnalogue.rectBox (m i - 1) (∑ k ∈ Finset.Ioi i, m k))
          (fun lam ↦ q ^ (∑ j : Fin (m i - 1), lam j)),
          ← QAnalogue.qBinom_eq_sum_rectBox, sum_Ioi_add_sub_one m hm i]

/-- **Theorem `\label{thm:rank_gen_func}` (`q`-specialization)**: over any commutative semiring `R`,
`∑ s : Barcode m hm, q ^ s.invCount = ∏ i : Fin n, qBinom q ((∑ j ∈ Ici i, m j) - 1) (m i - 1)`. -/
theorem sum_q_pow_invCount_barcode_eq {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 0 < m i)
    {R : Type*} [CommSemiring R] (q : R) :
    ∑ s : Barcode m hm, q ^ s.invCount =
      ∏ i : Fin n, QAnalogue.qBinom q ((∑ j ∈ Finset.Ici i, m j) - 1) (m i - 1) := by
  calc ∑ s : Barcode m hm, q ^ s.invCount
      = ∑ v : InvVector m hm, q ^ v.rank :=
        Fintype.sum_equiv (barcodeEquivInvVector m hm) _ _ fun s ↦ by
          rw [rank_barcodeEquivInvVector]
    _ = ∏ i : Fin n, QAnalogue.qBinom q ((∑ j ∈ Finset.Ici i, m j) - 1) (m i - 1) :=
        sum_q_pow_invVector_eq m hm q

/-- Polynomial rank-generating function of `InvVector m hm` over any commutative semiring `R`. -/
theorem rankGeneratingPoly_invVector_eq_of_commSemiring {n : ℕ} (m : Fin n → ℕ)
    (hm : ∀ i, 0 < m i) (R : Type*) [CommSemiring R] :
    ∑ v : InvVector m hm, (Polynomial.X : R[X]) ^ v.rank =
      ∏ i : Fin n, QAnalogue.polyQBinom R ((∑ j ∈ Finset.Ici i, m j) - 1) (m i - 1) := by
  simpa [QAnalogue.polyQBinom_def] using sum_q_pow_invVector_eq m hm (Polynomial.X : R[X])

/-- Polynomial rank-generating function of `Barcode m hm` over any commutative semiring `R`. -/
theorem rankGeneratingPoly_barcode_eq_of_commSemiring {n : ℕ} (m : Fin n → ℕ)
    (hm : ∀ i, 0 < m i) (R : Type*) [CommSemiring R] :
    ∑ s : Barcode m hm, (Polynomial.X : R[X]) ^ s.invCount =
      ∏ i : Fin n, QAnalogue.polyQBinom R ((∑ j ∈ Finset.Ici i, m j) - 1) (m i - 1) := by
  simpa [QAnalogue.polyQBinom_def] using sum_q_pow_invCount_barcode_eq m hm (Polynomial.X : R[X])

/-- **Theorem `\label{thm:rank_gen_func}` (polynomial form in `ℤ[X]`)**:
`∑ s : Barcode m hm, X ^ s.invCount` equals the product of `polyQBinom ℤ` over blocks. -/
theorem rankGeneratingPoly_barcode_eq {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 0 < m i) :
    ∑ s : Barcode m hm, (Polynomial.X : ℤ[X]) ^ s.invCount =
      ∏ i : Fin n, QAnalogue.polyQBinom ℤ ((∑ j ∈ Finset.Ici i, m j) - 1) (m i - 1) :=
  rankGeneratingPoly_barcode_eq_of_commSemiring m hm ℤ

/-- Rank-`r` cardinality corollary: the number of barcodes in `BL(m)` of rank (inversion count) `r`
equals the `X^r` coefficient of `∏ i, polyQBinom ℕ ((∑ j ∈ Ici i, m j) - 1) (m i - 1)`. -/
theorem card_barcode_invCount_eq {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 0 < m i) (r : ℕ) :
    (Finset.univ.filter fun s : Barcode m hm ↦ s.invCount = r).card =
      (∏ i : Fin n, QAnalogue.polyQBinom ℕ ((∑ j ∈ Finset.Ici i, m j) - 1) (m i - 1)).coeff r := by
  rw [← rankGeneratingPoly_barcode_eq_of_commSemiring m hm ℕ, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_X_pow, Finset.card_filter]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases h : s.invCount = r <;> simp [h, Ne.symm]

/-- Specialization at `q = 1`: total cardinality of `InvVector m hm`. -/
theorem card_invVector_eq_prod_choose {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 0 < m i) :
    Fintype.card (InvVector m hm) =
      ∏ i : Fin n, ((∑ j ∈ Finset.Ici i, m j) - 1).choose (m i - 1) := by
  have h := sum_q_pow_invVector_eq m hm (1 : ℕ)
  simpa [QAnalogue.qBinom_one_left] using h

/-- Specialization at `q = 1`: total cardinality of `Barcode m hm`. -/
theorem card_barcode_eq_prod_choose {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 0 < m i) :
    Fintype.card (Barcode m hm) =
      ∏ i : Fin n, ((∑ j ∈ Finset.Ici i, m j) - 1).choose (m i - 1) := by
  rw [Fintype.card_congr (barcodeEquivInvVector m hm)]
  exact card_invVector_eq_prod_choose m hm

end RankGeneratingFunction

/-! ### Concrete witnesses from Section 4 -/

section Witnesses

/-- Concrete rank-generating polynomial of `BL(2, 2, 2)`:
`1 + 2 * X + 3 * X ^ 2 + 3 * X ^ 3 + 3 * X ^ 4 + 2 * X ^ 5 + X ^ 6`. -/
theorem rankGeneratingPoly_barcode_two_two_two :
    ∑ s : Barcode ![2, 2, 2] (by decide), (Polynomial.X : ℤ[X]) ^ s.invCount =
      1 + 2 * Polynomial.X + 3 * Polynomial.X ^ 2 + 3 * Polynomial.X ^ 3 +
        3 * Polynomial.X ^ 4 + 2 * Polynomial.X ^ 5 + Polynomial.X ^ 6 := by
  rw [rankGeneratingPoly_barcode_eq, Fin.prod_univ_three]
  have h0 : (∑ j ∈ Finset.Ici (0 : Fin 3), (![2, 2, 2] : Fin 3 → ℕ) j) - 1 = 5 := by decide
  have h1 : (∑ j ∈ Finset.Ici (1 : Fin 3), (![2, 2, 2] : Fin 3 → ℕ) j) - 1 = 3 := by decide
  have h2 : (∑ j ∈ Finset.Ici (2 : Fin 3), (![2, 2, 2] : Fin 3 → ℕ) j) - 1 = 1 := by decide
  have hm0 : (![2, 2, 2] : Fin 3 → ℕ) 0 - 1 = 1 := rfl
  have hm1 : (![2, 2, 2] : Fin 3 → ℕ) 1 - 1 = 1 := rfl
  have hm2 : (![2, 2, 2] : Fin 3 → ℕ) 2 - 1 = 1 := rfl
  rw [h0, h1, h2, hm0, hm1, hm2]
  have hp5 : QAnalogue.polyQBinom ℤ 5 1 =
      1 + Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3 + Polynomial.X ^ 4 := by
    rw [QAnalogue.polyQBinom_def, QAnalogue.qBinom_one_right, ← QAnalogue.polyQInt_def]
    simp only [QAnalogue.polyQInt_succ, QAnalogue.polyQInt_zero, zero_add]
    ring
  have hp3 : QAnalogue.polyQBinom ℤ 3 1 = 1 + Polynomial.X + Polynomial.X ^ 2 := by
    rw [QAnalogue.polyQBinom_def, QAnalogue.qBinom_one_right, ← QAnalogue.polyQInt_def]
    simp only [QAnalogue.polyQInt_succ, QAnalogue.polyQInt_zero, zero_add]
    ring
  have hp1 : QAnalogue.polyQBinom ℤ 1 1 = 1 := by
    rw [QAnalogue.polyQBinom_def, QAnalogue.qBinom_self]
  rw [hp5, hp3, hp1]
  ring

/-- Concrete cardinality `Fintype.card (Barcode ![2, 2, 2] _) = 15`. -/
theorem card_barcode_two_two_two :
    Fintype.card (Barcode ![2, 2, 2] (by decide)) = 15 := by
  rw [card_barcode_eq_prod_choose, Fin.prod_univ_three]
  decide

/-- Concrete cardinality of `V(4, 3)` (`Figure \ref{V(4,3)}`): `(4 + 3 - 1).choose 3 = 20`. -/
theorem card_invVector_four_three :
    Fintype.card (InvVector ![4, 3] (by decide)) = (4 + 3 - 1).choose 3 ∧
      Fintype.card (InvVector ![4, 3] (by decide)) = 20 := by
  have hcard : Fintype.card (InvVector ![4, 3] (by decide)) = 20 := by
    rw [card_invVector_eq_prod_choose, Fin.prod_univ_two]
    decide
  exact ⟨by rw [hcard]; decide, hcard⟩

/-- Concrete inversion vector `⟨0, 0, 3, 7; 0, 1, 4; 0, 1, 3; 0, 0, 0⟩ ∈ V(4, 3, 3, 3)`
from the Section 4 reconstruction example (`lines 618–635`). -/
def exampleFourThreeThreeThreeVec : InvVector ![4, 3, 3, 3] (by decide) where
  vec i j := match i.1, j.1 with
    | 0, 0 => 0
    | 0, 1 => 0
    | 0, 2 => 3
    | 0, 3 => 7
    | 1, 0 => 0
    | 1, 1 => 1
    | 1, 2 => 4
    | 2, 0 => 0
    | 2, 1 => 1
    | 2, 2 => 3
    | _, _ => 0
  vec_zero' i := by fin_cases i <;> rfl
  vec_mono' i j₁ j₂ hj := by fin_cases i <;> fin_cases j₁ <;> fin_cases j₂ <;> revert hj <;> decide
  vec_le' i j := by fin_cases i <;> fin_cases j <;> decide

/-- Verifies the Section 4 reconstruction example: `(barcodeEquivInvVector _ _).symm` sends
`exampleFourThreeThreeThreeVec` to `1₁ 1₂ 2₁ 3₁ 2₂ 1₃ 4₁ 3₂ 4₂ 2₃ 1₄ 4₃ 3₃` of rank `19`. -/
theorem exampleFourThreeThreeThree_word_and_invCount :
    List.ofFn ((barcodeEquivInvVector ![4, 3, 3, 3] (by decide)).symm
        exampleFourThreeThreeThreeVec).word =
      [0, 0, 1, 2, 1, 0, 3, 2, 3, 1, 0, 3, 2] ∧
      ((barcodeEquivInvVector ![4, 3, 3, 3] (by decide)).symm
        exampleFourThreeThreeThreeVec).invCount = 19 := by
  refine ⟨?_, ?_⟩
  · rw [barcodeEquivInvVector_symm_apply, list_ofFn_toBarcode_word,
      suffixWord_lt exampleFourThreeThreeThreeVec (by decide : 0 < 4),
      suffixWord_lt exampleFourThreeThreeThreeVec (by decide : 1 < 4),
      suffixWord_lt exampleFourThreeThreeThreeVec (by decide : 2 < 4),
      suffixWord_lt exampleFourThreeThreeThreeVec (by decide : 3 < 4),
      suffixWord_ge_len exampleFourThreeThreeThreeVec (by decide : 4 ≤ 4)]
    decide
  · rw [invCount_barcodeEquivInvVector_symm, InvVector.rank_def]
    decide

end Witnesses

end Papers.arxiv_2312_08705
