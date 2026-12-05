module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hunter Waldron, "A combinatorial proof of a
   partition perimeter inequality", arXiv:2302.00645, https://arxiv.org/abs/2302.00645. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_00645.Defs

/-!
# Composition–Perimeter Proposition via Conjugation for Waldron (2023)

This module formalizes Proposition  from Hunter Waldron's *A
Combinatorial Proof of a Partition Perimeter Inequality* (`arXiv:2302.00645`): for `2 ≤ m`,
`1 ≤ n`, and `k : ℕ`, compositions of `n` with `k` parts all `≤ m` and last part `< m` are in
explicit bijection (`examplePropositionEquiv`) with compositions of `n` having `(c.length : ℤ) =
(n : ℤ) - k + 1` parts and no `m - 1` consecutive `1`'s outside the last part, via
`Composition.perimeterEquiv`, `Nat.Partition.conjugate`, and `countRestricted_conjugate_iff`.

## Main declarations

- `compLeLastLt`, `compLenNoConsecOnes`: the two restricted composition families.
- `hasMaxGapAndSmallestLt_toSigmaPartition_iff`: block-bound characterization of
  `HasMaxGapAndSmallestLt m c.toSigmaPartition`.
- `perimeterEquiv_symm_toSigmaPartition`, `perimeterEquiv_symm_toSigma`: round-trip API lemmas
  for `(Composition.perimeterEquiv n).symm`.
- `examplePropositionEquiv`, `example_proposition`: explicit bijection and cardinality equality.
- `example_proposition_truncation_sharpness`: non-vacuity at `(2, 4, 3)` and `ℕ`-subtraction
  sharpness witness at `(2, 2, 3)`.

## Source correspondence

- `draft.tex:433-450`:
  `compLeLastLt`, `compLenNoConsecOnes`, `hasMaxGapAndSmallestLt_toSigmaPartition_iff`,
  `examplePropositionEquiv`, `example_proposition`, `example_proposition_truncation_sharpness`.

## Formalization Notes

None (the `ℤ`-cast `(c.length : ℤ) = (n : ℤ) - k + 1` in `compLenNoConsecOnes` faithfully encodes
integer subtraction `n - k + 1` in `draft.tex:438` without `ℕ` truncation).
-/

public section

namespace Papers.arxiv_2302_00645

open scoped Finset

/-! ### Proposition -/

/-- Compositions of `n` with `k` parts, all parts at most `m`, and last part strictly less
than `m`. -/
def compLeLastLt (n k m : ℕ) : Finset (Composition n) :=
  Finset.univ.filter fun c ↦
    c.length = k ∧ (∀ x ∈ c.blocks, x ≤ m) ∧
      if h : c.blocks ≠ [] then c.blocks.getLast h < m else False

/-- Definitional unfolding of `compLeLastLt`. -/
theorem compLeLastLt_def (n k m : ℕ) :
    compLeLastLt n k m =
      Finset.univ.filter fun c ↦
        c.length = k ∧ (∀ x ∈ c.blocks, x ≤ m) ∧
          if h : c.blocks ≠ [] then c.blocks.getLast h < m else False := by rfl

@[simp]
theorem mem_compLeLastLt {n k m : ℕ} {c : Composition n} :
    c ∈ compLeLastLt n k m ↔
      c.length = k ∧ (∀ x ∈ c.blocks, x ≤ m) ∧ ∃ h : c.blocks ≠ [], c.blocks.getLast h < m := by
  rw [compLeLastLt_def, Finset.mem_filter]; simp only [Finset.mem_univ, true_and]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_; by_cases h : c.blocks ≠ [] <;> simp [h]

/-- Compositions of `n` with `(c.length : ℤ) = (n : ℤ) - k + 1` parts and no contiguous run of
`m - 1` or more `1`'s outside the last part. The `ℤ`-cast avoids `ℕ` truncation for `k > n`. -/
def compLenNoConsecOnes (n k m : ℕ) : Finset (Composition n) :=
  Finset.univ.filter fun c ↦
    (c.length : ℤ) = (n : ℤ) - k + 1 ∧ ¬ (List.replicate (m - 1) 1 <:+: c.blocks.dropLast)

/-- Definitional unfolding of `compLenNoConsecOnes`. -/
theorem compLenNoConsecOnes_def (n k m : ℕ) :
    compLenNoConsecOnes n k m =
      Finset.univ.filter fun c ↦
        (c.length : ℤ) = (n : ℤ) - k + 1 ∧ ¬ (List.replicate (m - 1) 1 <:+: c.blocks.dropLast) := by
  rfl

@[simp]
theorem mem_compLenNoConsecOnes {n k m : ℕ} {c : Composition n} :
    c ∈ compLenNoConsecOnes n k m ↔
      (c.length : ℤ) = (n : ℤ) - k + 1 ∧ ¬ (List.replicate (m - 1) 1 <:+: c.blocks.dropLast) := by
  simp [compLenNoConsecOnes_def]

private theorem smallestPart_toSigmaPartition {n : ℕ} (hn : 1 ≤ n) (c : Composition n)
    (hc : c.blocks ≠ []) : c.toSigmaPartition.2.smallestPart = c.blocks.getLast hc := by
  have hpos : 0 < c.blocks.getLast hc := c.blocks_pos (List.getLast_mem hc)
  rw [Nat.Partition.smallestPart_eq_iff hpos, c.toSigmaPartition_snd_parts]
  have hrow_last : c.toPartitionRowLens[c.length - 1]'(by
      rw [c.length_toPartitionRowLens]; exact Nat.sub_lt (c.length_pos_of_pos hn) Nat.one_pos) =
      c.blocks.getLast hc := by
    rw [List.getLast_eq_getElem hc]; exact c.getElem_toPartitionRowLens_last hn
  refine ⟨Multiset.mem_coe.mpr (hrow_last ▸ List.getElem_mem _), fun a ha ↦ ?_⟩
  rcases List.mem_iff_getElem.mp (Multiset.mem_coe.mp ha) with ⟨j, hj, rfl⟩
  have hjc : j < c.length := c.length_toPartitionRowLens ▸ hj
  rw [← hrow_last]
  rcases eq_or_lt_of_le (by omega : j ≤ c.length - 1) with rfl | hlt
  · exact le_rfl
  · exact c.toPartitionRowLens_sortedGE.pairwise.rel_get_of_lt hlt

/-- Characterization of `HasMaxGapAndSmallestLt m c.toSigmaPartition` on `c : Composition n`. -/
theorem hasMaxGapAndSmallestLt_toSigmaPartition_iff {n m : ℕ} (hn : 1 ≤ n)
    (c : Composition n) :
    HasMaxGapAndSmallestLt m c.toSigmaPartition ↔
      (∀ x ∈ c.blocks, x ≤ m) ∧ ∃ h : c.blocks ≠ [], c.blocks.getLast h < m := by
  have hcne : c.blocks ≠ [] := by rw [ne_eq, c.blocks_eq_nil]; omega
  have hcb : c.blocks.length = c.length := c.blocks_length
  rw [hasMaxGapAndSmallestLt_iff, hasMaxGap_iff, smallestPart_toSigmaPartition hn c hcne]
  have hsort := c.toSigmaPartition_parts_sort
  have hlen := c.length_toPartitionRowLens
  constructor
  · rintro ⟨hgap, hlast⟩
    refine ⟨fun x hx ↦ ?_, hcne, hlast⟩
    rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
    have hic : i < c.length := hcb ▸ hi
    rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hic) with hlt | heq
    · have hi1 : i + 1 < c.length := by omega
      have hg := hgap i (by simpa [hsort, hlen] using hi1)
      have hsub := c.getElem_toPartitionRowLens_sub_succ hi1
      simp only [hsort] at hg; omega
    · have hget : c.blocks[i]'hi = c.blocks.getLast hcne := by
        rw [List.getLast_eq_getElem hcne]; simp [heq, hcb]
      omega
  · rintro ⟨hle, _, hlast⟩
    refine ⟨fun i hi ↦ ?_, hlast⟩
    have hi1 : i + 1 < c.length := by simpa [hsort, hlen] using hi
    have hsub := c.getElem_toPartitionRowLens_sub_succ hi1
    have hbi : c.blocks[i]'(by rw [hcb]; omega) ≤ m := hle _ (List.getElem_mem _)
    simp only [hsort]; omega

private theorem replicate_isPrefix_of_sortedGE {v : List ℕ} (hs : v.SortedGE) {x : ℕ} :
    ∀ {m : ℕ}, (∀ z ∈ v, z ≤ x) → m ≤ v.count x → List.replicate m x <+: v := by
  induction v with
  | nil =>
    intro m _ hm
    have hm0 : m = 0 := by simp only [List.count_nil, Nat.le_zero] at hm; exact hm
    subst hm0; exact List.nil_prefix
  | cons y ys ih =>
    intro m hle hm; cases m with
    | zero => simp
    | succ k =>
      have hyx : y ≤ x := hle y List.mem_cons_self
      have hmem : x ∈ y :: ys := List.count_pos_iff.mp (by omega)
      rcases eq_or_lt_of_le hyx with rfl | hlt
      · have hk : k ≤ ys.count y := by rw [List.count_cons_self] at hm; omega
        obtain ⟨t, ht⟩ := ih hs.pairwise.tail.sortedGE
          (fun z hz ↦ hle z (List.mem_cons_of_mem y hz)) hk
        exact ⟨t, by simpa [List.replicate_succ] using ht⟩
      · have hxy := (List.pairwise_cons.mp hs.pairwise).1 x
          ((List.mem_cons.mp hmem).resolve_left (Nat.ne_of_lt hlt).symm)
        omega

private theorem replicate_isInfix_of_sortedGE {v : List ℕ} (hs : v.SortedGE) {x m : ℕ}
    (hm : m ≤ v.count x) : List.replicate m x <:+: v := by
  induction v with
  | nil =>
    have hm0 : m = 0 := by simp only [List.count_nil, Nat.le_zero] at hm; exact hm
    subst hm0; exact List.nil_infix
  | cons y ys ih =>
    by_cases hyx : y = x
    · subst hyx
      have hle : ∀ z ∈ y :: ys, z ≤ y := fun z hz ↦
        (List.mem_cons.mp hz).elim (fun h ↦ h ▸ le_rfl) (hs.pairwise.rel_head_tail)
      exact (replicate_isPrefix_of_sortedGE hs hle hm).isInfix
    · simp only [List.count_cons, beq_iff_eq, hyx, ↓reduceIte, add_zero] at hm
      exact List.infix_cons_iff.mpr (Or.inr (ih hs.pairwise.tail.sortedGE hm))

private theorem getElem_of_append_replicate {a b l : List ℕ} {k x t : ℕ}
    (hab : a ++ List.replicate k x ++ b = l) (ht : t < k)
    (hidx : a.length + t < l.length) : l[a.length + t]'hidx = x := by
  have hget := congrArg (fun u : List ℕ ↦ u[a.length + t]?) hab
  have htr : t < (List.replicate k x).length := by simpa using ht
  rw [List.getElem?_eq_getElem hidx, List.append_assoc,
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.getElem?_append_left htr, List.getElem?_eq_getElem htr, List.getElem_replicate] at hget
  exact Option.some.inj hget.symm

private theorem count_lt_iff_not_replicate_infix {n m : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    (d : Composition n) :
    (∀ x ∈ d.toSigmaPartition.2.parts, d.toSigmaPartition.2.parts.count x < m) ↔
      ¬ (List.replicate (m - 1) 1 <:+: d.blocks.dropLast) := by
  have hparts := d.toSigmaPartition_snd_parts
  have hlen : d.toPartitionRowLens.length = d.length := d.length_toPartitionRowLens
  have hcb : d.blocks.length = d.length := d.blocks_length
  have hlen_pos : 0 < d.length := d.length_pos_of_pos hn
  have hdrop_len : d.blocks.dropLast.length = d.length - 1 := by rw [List.length_dropLast, hcb]
  have hstep : ∀ i (hi : i + 1 < d.length),
      d.blocks.dropLast[i]'(by rw [hdrop_len]; omega) = 1 ↔
        d.toPartitionRowLens[i]'(by rw [hlen]; omega) =
          d.toPartitionRowLens[i + 1]'(by rw [hlen]; omega) := by
    intro i hi; rw [List.getElem_dropLast (by rw [hdrop_len]; omega)]
    have hsub := d.getElem_toPartitionRowLens_sub_succ hi
    have hge : d.toPartitionRowLens[i + 1]'(by rw [hlen]; omega) ≤
        d.toPartitionRowLens[i]'(by rw [hlen]; omega) :=
      d.toPartitionRowLens_sortedGE.pairwise.rel_get_of_lt (Nat.lt_succ_self i)
    have hidb : i < d.blocks.length := by rw [hcb]; omega
    change d.toPartitionRowLens[i]'(by rw [hlen]; omega) -
      d.toPartitionRowLens[i + 1]'(by rw [hlen]; omega) + 1 = d.blocks[i]'hidb at hsub
    omega
  suffices h : (∃ x ∈ d.toSigmaPartition.2.parts, m ≤ d.toSigmaPartition.2.parts.count x) ↔
      List.replicate (m - 1) 1 <:+: d.blocks.dropLast by rw [← not_iff_not]; push Not; exact h
  constructor
  · rintro ⟨x, _, hmx⟩
    have hcnt : m ≤ d.toPartitionRowLens.count x := by simpa [hparts, Multiset.coe_count] using hmx
    obtain ⟨a, b, hab⟩ := replicate_isInfix_of_sortedGE d.toPartitionRowLens_sortedGE hcnt
    have hv_len : d.length = a.length + m + b.length := by rw [← hlen, ← hab]; simp [add_assoc]
    have him : a.length + m ≤ d.length := by omega
    have hv_eq : ∀ (t : ℕ) (ht : t < m),
        d.toPartitionRowLens[a.length + t]'(by rw [hlen]; omega) = x := fun t ht ↦
      getElem_of_append_replicate hab ht (by rw [hlen]; omega)
    have hslice : (d.blocks.dropLast.drop a.length).take (m - 1) = List.replicate (m - 1) 1 := by
      refine List.ext_getElem (by simp; omega) fun t ht1 _ ↦ ?_
      have htm : t < m - 1 := by
        rw [List.length_take, List.length_drop, hdrop_len] at ht1; omega
      rw [List.getElem_take, List.getElem_drop, List.getElem_replicate,
        hstep (a.length + t) (by omega), hv_eq t (by omega)]
      have h1 : d.toPartitionRowLens[a.length + t + 1]'(by rw [hlen]; omega) = x := by
        simpa only [Nat.add_assoc] using hv_eq (t + 1) (by omega)
      exact h1.symm
    rw [← hslice]; exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix
  · rintro ⟨a, b, hab⟩
    have hdl : d.length - 1 = a.length + (m - 1) + b.length := by
      rw [← hdrop_len, ← hab]; simp [add_assoc]
    have him : a.length + (m - 1) ≤ d.length - 1 := by omega
    have hblk_eq : ∀ (t : ℕ) (ht : t < m - 1),
        d.blocks.dropLast[a.length + t]'(by rw [hdrop_len]; omega) = 1 := fun t ht ↦
      getElem_of_append_replicate hab ht (by rw [hdrop_len]; omega)
    have hv_eq : ∀ (t : ℕ) (ht : t < m),
        d.toPartitionRowLens[a.length + t]'(by rw [hlen]; omega) =
          d.toPartitionRowLens[a.length]'(by rw [hlen]; omega) := by
      intro t ht; induction t with
      | zero => simp
      | succ t iht =>
        have h1 : d.toPartitionRowLens[a.length + (t + 1)]'(by rw [hlen]; omega) =
            d.toPartitionRowLens[a.length + t]'(by rw [hlen]; omega) := by
          simpa only [Nat.add_assoc] using
            ((hstep (a.length + t) (by omega)).mp (hblk_eq t (by omega))).symm
        exact h1.trans (iht (by omega))
    set x := d.toPartitionRowLens[a.length]'(by rw [hlen]; omega)
    refine ⟨x, by rw [hparts, Multiset.mem_coe]; exact List.getElem_mem _, ?_⟩
    have hv_slice : (d.toPartitionRowLens.drop a.length).take m = List.replicate m x := by
      refine List.ext_getElem (by simp; omega) fun t ht1 _ ↦ ?_
      have htm : t < m := by
        rw [List.length_take, List.length_drop, hlen] at ht1; omega
      rw [List.getElem_take, List.getElem_drop, List.getElem_replicate]; exact hv_eq t htm
    have hle1 : m ≤ ((d.toPartitionRowLens.drop a.length).take m).count x := by
      rw [hv_slice, List.count_replicate_self]
    have hle3 : (d.toPartitionRowLens.drop a.length).count x ≤ d.toPartitionRowLens.count x := by
      conv_rhs => rw [← List.take_append_drop a.length d.toPartitionRowLens, List.count_append]
      exact Nat.le_add_left _ _
    simpa [hparts, Multiset.coe_count] using
      hle1.trans (((List.take_prefix m _).count_le x).trans hle3)

private theorem len_eq_sub_add_one_iff_largestPart {n k : ℕ} (hn : 1 ≤ n) (d : Composition n) :
    d.toSigmaPartition.2.largestPart = k ↔ (d.length : ℤ) = (n : ℤ) - k + 1 := by
  have hpos : 0 < d.toSigmaPartition.1 :=
    Nat.Partition.perimeter_pos_iff.mp (by rw [d.perimeter_toSigmaPartition]; exact hn)
  have hperim := Nat.Partition.perimeter_add_one hpos d.toSigmaPartition.2
  rw [d.perimeter_toSigmaPartition, d.card_toSigmaPartition_parts] at hperim; omega

/-- Taking `toSigmaPartition` after `(Composition.perimeterEquiv n).symm` recovers the underlying
partition pair. -/
theorem perimeterEquiv_symm_toSigmaPartition {n : ℕ}
    (x : { q : Σ s : ℕ, Nat.Partition s // q.2.perimeter = n }) :
    ((Composition.perimeterEquiv n).symm x).toSigmaPartition = x.1 :=
  (congrArg Subtype.val
    (Composition.perimeterEquiv_apply n ((Composition.perimeterEquiv n).symm x))).symm.trans
    (congrArg Subtype.val ((Composition.perimeterEquiv n).apply_symm_apply x))

/-- Applying `(Composition.perimeterEquiv n).symm` to `⟨c.toSigmaPartition, ...⟩` recovers `c`. -/
theorem perimeterEquiv_symm_toSigma {n : ℕ} (c : Composition n) :
    (Composition.perimeterEquiv n).symm ⟨c.toSigmaPartition, c.perimeter_toSigmaPartition⟩ =
      c := by
  have h : (⟨c.toSigmaPartition, c.perimeter_toSigmaPartition⟩ :
      { q : Σ s : ℕ, Nat.Partition s // q.2.perimeter = n }) =
      Composition.perimeterEquiv n c := (Composition.perimeterEquiv_apply n c).symm
  rw [h]; exact (Composition.perimeterEquiv n).symm_apply_apply c

/-- Explicit bijection proving Proposition  (`draft.tex:433-450`):
`compLeLastLt n k m` → `{ p ∈ perimMaxGapAndSmallestLt n m // p.2.parts.card = k }` (via `π`)
→ `{ q ∈ perimCountRestricted n m // q.2.largestPart = k }` (via conjugation)
→ `compLenNoConsecOnes n k m` (via `π⁻¹`). -/
def examplePropositionEquiv (m n k : ℕ) (hm : 2 ≤ m) (hn : 1 ≤ n) :
    compLeLastLt n k m ≃ compLenNoConsecOnes n k m :=
  let e1 : compLeLastLt n k m ≃ { p : perimMaxGapAndSmallestLt n m // p.1.2.parts.card = k } :=
    { toFun := fun c ↦
        ⟨⟨c.1.toSigmaPartition, mem_perimMaxGapAndSmallestLt.mpr ⟨c.1.perimeter_toSigmaPartition,
          (hasMaxGapAndSmallestLt_toSigmaPartition_iff hn c.1).mpr
            (mem_compLeLastLt.mp c.2).2⟩⟩,
         by rw [c.1.card_toSigmaPartition_parts]; exact (mem_compLeLastLt.mp c.2).1⟩
      invFun := fun p ↦
        ⟨(Composition.perimeterEquiv n).symm ⟨p.1.1, (mem_perimMaxGapAndSmallestLt.mp p.1.2).1⟩,
          by
            set x : { q : Σ s : ℕ, Nat.Partition s // q.2.perimeter = n } :=
              ⟨p.1.1, (mem_perimMaxGapAndSmallestLt.mp p.1.2).1⟩
            set c := (Composition.perimeterEquiv n).symm x
            have hsig := perimeterEquiv_symm_toSigmaPartition x
            rw [mem_compLeLastLt, ← c.card_toSigmaPartition_parts,
              ← hasMaxGapAndSmallestLt_toSigmaPartition_iff hn c, hsig]
            exact ⟨p.2, (mem_perimMaxGapAndSmallestLt.mp p.1.2).2⟩⟩
      left_inv := fun c ↦ Subtype.ext (perimeterEquiv_symm_toSigma c.1)
      right_inv := fun p ↦ Subtype.ext (Subtype.ext (perimeterEquiv_symm_toSigmaPartition
        ⟨p.1.1, (mem_perimMaxGapAndSmallestLt.mp p.1.2).1⟩)) }
  let e2 : { p : perimMaxGapAndSmallestLt n m // p.1.2.parts.card = k } ≃
      { q : perimCountRestricted n m // q.1.2.largestPart = k } :=
    { toFun := fun p ↦
        ⟨⟨⟨p.1.1.1, p.1.1.2.conjugate⟩,
            (mem_perimCountRestricted_conjugate_iff (by omega)).mpr p.1.2⟩,
         by rw [Nat.Partition.largestPart_conjugate]; exact p.2⟩
      invFun := fun q ↦
        ⟨⟨⟨q.1.1.1, q.1.1.2.conjugate⟩,
          (mem_perimCountRestricted_conjugate_iff (by omega)).mp
            (by simp [Nat.Partition.conjugate_conjugate])⟩,
         by rw [Nat.Partition.card_conjugate_parts]; exact q.2⟩
      left_inv := fun p ↦ Subtype.ext (Subtype.ext (Sigma.ext rfl
        (heq_of_eq (Nat.Partition.conjugate_conjugate p.1.1.2))))
      right_inv := fun q ↦ Subtype.ext (Subtype.ext (Sigma.ext rfl
        (heq_of_eq (Nat.Partition.conjugate_conjugate q.1.1.2)))) }
  let e3 : { q : perimCountRestricted n m // q.1.2.largestPart = k } ≃ compLenNoConsecOnes n k m :=
    { toFun := fun q ↦
        ⟨(Composition.perimeterEquiv n).symm ⟨q.1.1, (mem_perimCountRestricted.mp q.1.2).1⟩,
          by
            set x : { p : Σ s : ℕ, Nat.Partition s // p.2.perimeter = n } :=
              ⟨q.1.1, (mem_perimCountRestricted.mp q.1.2).1⟩
            set d := (Composition.perimeterEquiv n).symm x
            have hsig := perimeterEquiv_symm_toSigmaPartition x
            rw [mem_compLenNoConsecOnes]
            refine ⟨(len_eq_sub_add_one_iff_largestPart hn d).mp (hsig ▸ q.2), ?_⟩
            rw [← count_lt_iff_not_replicate_infix hm hn d, hsig]
            exact (mem_perimCountRestricted.mp q.1.2).2⟩
      invFun := fun d ↦
        ⟨⟨d.1.toSigmaPartition, mem_perimCountRestricted.mpr ⟨d.1.perimeter_toSigmaPartition,
          (count_lt_iff_not_replicate_infix hm hn d.1).mpr (mem_compLenNoConsecOnes.mp d.2).2⟩⟩,
         (len_eq_sub_add_one_iff_largestPart hn d.1).mpr (mem_compLenNoConsecOnes.mp d.2).1⟩
      left_inv := fun q ↦ Subtype.ext (Subtype.ext (perimeterEquiv_symm_toSigmaPartition
        ⟨q.1.1, (mem_perimCountRestricted.mp q.1.2).1⟩))
      right_inv := fun d ↦ Subtype.ext (perimeterEquiv_symm_toSigma d.1) }
  e1.trans (e2.trans e3)

/-- **Proposition (, `draft.tex:433-440`)**: for all `m ≥ 2`,
`n ≥ 1`, and `k : ℕ` (in particular `k ≥ 1`), compositions of `n` with `k` parts all `≤ m` and
last part `< m` are equinumerous with compositions of `n` having `(n : ℤ) - k + 1` parts and no
block of `m - 1` consecutive `1`'s outside the last part. -/
theorem example_proposition (m n k : ℕ) (hm : 2 ≤ m) (hn : 1 ≤ n) :
    (compLeLastLt n k m).card = (compLenNoConsecOnes n k m).card := by
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr (examplePropositionEquiv m n k hm hn)

/-- Non-vacuity and `ℤ`-guard sharpness for `example_proposition`:
at `(m, n, k) = (2, 4, 3)`, both families have cardinality `> 0`; at `(m, n, k) = (2, 2, 3)`,
both families are empty (`card = 0`), whereas naive `ℕ` truncation `2 - 3 + 1 = 1` gives `1`. -/
theorem example_proposition_truncation_sharpness :
    0 < (compLeLastLt 4 3 2).card ∧
      (compLeLastLt 4 3 2).card = (compLenNoConsecOnes 4 3 2).card ∧
      (compLeLastLt 2 3 2).card = 0 ∧ (compLenNoConsecOnes 2 3 2).card = 0 ∧
      (Finset.univ.filter fun c : Composition 2 ↦
        c.length = 2 - 3 + 1 ∧ ¬ (List.replicate (2 - 1) 1 <:+: c.blocks.dropLast)).card = 1 := by
  let c₁ : Composition 4 := ⟨[1, 2, 1], by decide, by decide⟩
  have hc₁ : c₁ ∈ compLeLastLt 4 3 2 := by
    rw [mem_compLeLastLt]; refine ⟨by decide, by decide, by decide, by decide⟩
  have h_left0 : compLeLastLt 2 3 2 = ∅ := by
    ext c; simp only [mem_compLeLastLt, Finset.notMem_empty, iff_false]
    intro h; have := c.length_le; omega
  have h_right0 : compLenNoConsecOnes 2 3 2 = ∅ := by
    ext c; simp only [mem_compLenNoConsecOnes, Finset.notMem_empty, iff_false]
    intro h; have := c.length_pos_of_pos (by omega : 0 < 2); omega
  have h_trunc :
      (Finset.univ.filter fun c : Composition 2 ↦
        c.length = 2 - 3 + 1 ∧ ¬ (List.replicate (2 - 1) 1 <:+: c.blocks.dropLast)).card = 1 := by
    refine Finset.card_eq_one.mpr ⟨⟨[2], by decide, by decide⟩, ?_⟩
    ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun ⟨hlen, _⟩ ↦ ?_, fun h ↦ h ▸ by decide⟩
    rcases List.length_eq_one_iff.mp (by simpa using hlen : c.blocks.length = 1) with ⟨a, ha⟩
    have hsum : a = 2 := by simpa [ha] using c.blocks_sum
    ext1; rw [ha, hsum]
  exact ⟨Finset.card_pos.mpr ⟨c₁, hc₁⟩, example_proposition 2 4 3 (by omega) (by omega),
    by rw [h_left0, Finset.card_empty], by rw [h_right0, Finset.card_empty], h_trunc⟩

end Papers.arxiv_2302_00645
