module

/- Source paper attribution (adapted work):
   Katie Anders, Madeline Locus Dawsey, Bruce Reznick, and Simone Sisneros-Thiry,
   "Representations of integers as quotients of sums of distinct powers of three",
   arXiv:2308.07252v1 (2023-08-14), https://arxiv.org/abs/2308.07252v1.
   Copyright © 2023 Katie Anders, Madeline Locus Dawsey, Bruce Reznick, Simone Sisneros-Thiry.
   Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode) without warranties (Section 5).
   This Lean 4 formalization is an AI-generated adapted work derived from the source preprint.
   The authors and licensors do not endorse this formalization (no endorsement is implied). -/

public import Papers.arxiv_2308_07252.TransducerDigraph

/-!
# Indecomposable Walk Splitting and Non-Representability Certificates

Formalization of indecomposable and decomposable representations, block-shift concatenation,
example $m = 22$, and closed-trap non-representability certificates for `{529, 592, 601, 616}`
(Section 1.2 and Section 5.1 of Anders, Dawsey, Reznick, and Sisneros-Thiry, `arXiv:2308.07252v1`).

## Main declarations

- **Indecomposable and decomposable representations and splitting**:
  - `Papers.arxiv_2308_07252.IsIndecomposableTrace`,
    `Papers.arxiv_2308_07252.isIndecomposableTraceBool`,
    `Papers.arxiv_2308_07252.IsIndecomposableRep`,
    `Papers.arxiv_2308_07252.IsDecomposableRep`,
    `Papers.arxiv_2308_07252.IsIndecomposableRep.toRep`,
    `Papers.arxiv_2308_07252.IsIndecomposableRep.exists_unique_trace`,
    `Papers.arxiv_2308_07252.joinTraceBlocks`,
    `Papers.arxiv_2308_07252.exists_indecomposable_split_of_validTrace`,
    `Papers.arxiv_2308_07252.exists_sum_indecomposable_of_isTernaryQuotientRep`,
    `Papers.arxiv_2308_07252.exists_sum_indecomposable_of_isDecomposableRep`,
    `Papers.arxiv_2308_07252.isDecomposableRep_shift_add`.
- **Examples and non-representability certificates**:
  - `Papers.arxiv_2308_07252.example_22_indecomposable_reps`,
    `Papers.arxiv_2308_07252.notMem_ternaryQuotientSet_of_closed_finset`,
    `Papers.arxiv_2308_07252.isClosedCarryListBool`,
    `Papers.arxiv_2308_07252.notMem_ternaryQuotientSet_of_isClosedCarryListBool`,
    `Papers.arxiv_2308_07252.notMem_ternaryQuotientSet_529`,
    `Papers.arxiv_2308_07252.notMem_ternaryQuotientSet_592`,
    `Papers.arxiv_2308_07252.notMem_ternaryQuotientSet_601`,
    `Papers.arxiv_2308_07252.notMem_ternaryQuotientSet_616`.

## Source correspondence

- `arXiv:2308.07252v1`:
  - Example `\label{22 example}`, Figure `\label{22digraph}`, Figure
    `\label{subgraphoftransducer}`:
    `Papers.arxiv_2308_07252.example_22_indecomposable_reps`.
  - Definition `\label{decomposable and indecomposable}` and concatenation identity:
    `Papers.arxiv_2308_07252.IsIndecomposableTrace`,
    `Papers.arxiv_2308_07252.IsIndecomposableRep`,
    `Papers.arxiv_2308_07252.IsDecomposableRep`,
    `Papers.arxiv_2308_07252.exists_indecomposable_split_of_validTrace`,
    `Papers.arxiv_2308_07252.exists_sum_indecomposable_of_isTernaryQuotientRep`,
    `Papers.arxiv_2308_07252.isDecomposableRep_shift_add`.
  - Non-representable exceptions (`529`, `592`, `601`, `616`):
    `Papers.arxiv_2308_07252.notMem_ternaryQuotientSet_of_closed_finset`,
    `Papers.arxiv_2308_07252.notMem_ternaryQuotientSet_529`,
    `Papers.arxiv_2308_07252.notMem_ternaryQuotientSet_592`,
    `Papers.arxiv_2308_07252.notMem_ternaryQuotientSet_601`,
    `Papers.arxiv_2308_07252.notMem_ternaryQuotientSet_616`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_07252

open Polynomial

/-! ### Indecomposable and Decomposable Representations and Walk Splitting -/

section Decomposition

/-- A valid closed trace at $0$ starting with `(true, true)` is **indecomposable** if it never
returns to $0$ as a strictly interior carry. -/
def IsIndecomposableTrace (m : ℕ) (tr : List (Bool × Bool)) : Prop :=
  tr.head? = some (true, true) ∧ IsValidTransducerTrace m 0 0 tr ∧ 0 ∉ traceCarries m 0 tr

/-- Unfolding equation for `Papers.arxiv_2308_07252.IsIndecomposableTrace`. -/
theorem isIndecomposableTrace_def (m : ℕ) (tr : List (Bool × Bool)) :
    IsIndecomposableTrace m tr ↔
      tr.head? = some (true, true) ∧ IsValidTransducerTrace m 0 0 tr ∧
        0 ∉ traceCarries m 0 tr := Iff.rfl

/-- Characterization of `Papers.arxiv_2308_07252.IsIndecomposableTrace`. -/
@[simp, grind =] theorem isIndecomposableTrace_iff (m : ℕ) (tr : List (Bool × Bool)) :
    IsIndecomposableTrace m tr ↔
      tr.head? = some (true, true) ∧ IsValidTransducerTrace m 0 0 tr ∧
        0 ∉ traceCarries m 0 tr := Iff.rfl

/-- Fast Boolean checker for `Papers.arxiv_2308_07252.IsIndecomposableTrace`. -/
def isIndecomposableTraceBool (m : ℕ) (tr : List (Bool × Bool)) : Bool :=
  decide (tr.head? = some (true, true)) &&
    isValidTransducerTraceBool m 0 0 tr && !(traceCarries m 0 tr).contains 0

/-- Unfolding equation for `Papers.arxiv_2308_07252.isIndecomposableTraceBool`. -/
theorem isIndecomposableTraceBool_def (m : ℕ) (tr : List (Bool × Bool)) :
    isIndecomposableTraceBool m tr = (decide (tr.head? = some (true, true)) &&
      isValidTransducerTraceBool m 0 0 tr && !(traceCarries m 0 tr).contains 0) := rfl

/-- Equivalence between `isIndecomposableTraceBool` and `IsIndecomposableTrace`. -/
theorem isIndecomposableTraceBool_eq_true_iff (m : ℕ) (tr : List (Bool × Bool)) :
    isIndecomposableTraceBool m tr = true ↔ IsIndecomposableTrace m tr := by
  rw [isIndecomposableTraceBool_def, isIndecomposableTrace_iff]
  simp [isValidTransducerTraceBool_eq_true_iff, and_assoc]

/-- Decidability of `Papers.arxiv_2308_07252.IsIndecomposableTrace`. -/
instance instDecidableIsIndecomposableTrace (m : ℕ) (tr : List (Bool × Bool)) :
    Decidable (IsIndecomposableTrace m tr) :=
  decidable_of_iff (isIndecomposableTraceBool m tr = true)
    (isIndecomposableTraceBool_eq_true_iff m tr)

/-- Every indecomposable trace ends with `pBit = true` (when $m \ge 1$ and $m \equiv 1 \pmod{3}$).
-/
theorem IsIndecomposableTrace.getLast?_fst_eq_true {m : ℕ} {tr : List (Bool × Bool)}
    (hm : 1 ≤ m) (hm3 : m % 3 = 1) (h : IsIndecomposableTrace m tr) :
    (tr.map Prod.fst).getLast? = some true := by
  have hne : tr ≠ [] := by intro h0; have hh := h.1; simp [h0] at hh
  have hsplit : tr.dropLast ++ [tr.getLast hne] = tr := List.dropLast_append_getLast hne
  rcases hlast_eq : tr.getLast hne with ⟨pb, qb⟩
  rw [← hsplit, List.map_append, List.map_singleton, hlast_eq,
    List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
  cases pb with
  | true => simp
  | false =>
    exfalso
    have htr' : IsValidTransducerTrace m 0 0 (tr.dropLast ++ [(false, qb)]) := by
      rw [← hlast_eq, hsplit]; exact h.2.1
    obtain ⟨w, hpre, _, hstep, hnil⟩ :=
      (isValidTransducerTrace_append m 0 0 tr.dropLast [(false, qb)]).mp htr'
    rw [isValidTransducerTrace_nil] at hnil; subst hnil
    obtain ⟨rfl, rfl⟩ := transducerStep_right_zero_of_pBit_false hm hm3 hstep
    cases hpre_eq : tr.dropLast with
    | nil => have hh := h.1; rw [← hsplit, hpre_eq, hlast_eq] at hh; simp at hh
    | cons s rs =>
      rw [hpre_eq] at hpre
      have h0mem : 0 ∈ traceCarries m 0 tr := by
        rw [← hsplit, hlast_eq, hpre_eq, traceCarries_append (List.cons_ne_nil _ _)
          (List.cons_ne_nil _ _) hpre]; simp
      exact h.2.2 h0mem

/-- Length of an indecomposable trace equals `p.natDegree + 1`. -/
theorem IsIndecomposableTrace.length_eq_natDegree_add_one {m : ℕ} {tr : List (Bool × Bool)}
    (hm : 1 ≤ m) (hm3 : m % 3 = 1) (h : IsIndecomposableTrace m tr) :
    tr.length = (bitsToPoly (tr.map Prod.fst)).natDegree + 1 := by
  have hdeg := natDegree_bitsToPoly_add_one_eq (h.getLast?_fst_eq_true hm hm3)
  simp only [List.length_map] at hdeg; exact hdeg.symm

/-- An indecomposable trace is uniquely determined by its numerator polynomial `p`. -/
theorem IsIndecomposableTrace.unique_of_bitsToPoly_fst {m : ℕ} {tr₁ tr₂ : List (Bool × Bool)}
    (hm : 1 ≤ m) (hm3 : m % 3 = 1) (h₁ : IsIndecomposableTrace m tr₁)
    (h₂ : IsIndecomposableTrace m tr₂)
    (hpoly : bitsToPoly (tr₁.map Prod.fst) = bitsToPoly (tr₂.map Prod.fst)) : tr₁ = tr₂ := by
  have hlen_fst : (tr₁.map Prod.fst).length = (tr₂.map Prod.fst).length := by
    simp only [List.length_map]
    rw [h₁.length_eq_natDegree_add_one hm hm3, h₂.length_eq_natDegree_add_one hm hm3, hpoly]
  exact (h₁.2.1.unique_of_fst h₂.2.1 (eq_of_length_eq_of_bitsToPoly_eq hlen_fst hpoly)).1

private lemma toNat_one_le_modEq {m : ℤ} (hpos : 0 < m) (hmod : m ≡ 1 [ZMOD 3]) :
    1 ≤ m.toNat ∧ m.toNat % 3 = 1 ∧ (m.toNat : ℤ) = m := by
  refine ⟨by omega, ?_, Int.toNat_of_nonneg hpos.le⟩; change m % 3 = 1 % 3 at hmod; omega

/-- A pair $(p, q)$ is an **indecomposable representation** of $m$ if $m > 0$,
$m \equiv 1 \pmod{3}$, and $(p, q)$ arises from an indecomposable trace for $m$. -/
def IsIndecomposableRep (m : ℤ) (p q : ℤ[X]) : Prop :=
  0 < m ∧ m ≡ 1 [ZMOD 3] ∧ ∃ tr : List (Bool × Bool), IsIndecomposableTrace m.toNat tr ∧
    p = bitsToPoly (tr.map Prod.fst) ∧ q = bitsToPoly (tr.map Prod.snd)

/-- Unfolding equation for `Papers.arxiv_2308_07252.IsIndecomposableRep`. -/
theorem isIndecomposableRep_def (m : ℤ) (p q : ℤ[X]) :
    IsIndecomposableRep m p q ↔ 0 < m ∧ m ≡ 1 [ZMOD 3] ∧ ∃ tr : List (Bool × Bool),
      IsIndecomposableTrace m.toNat tr ∧
        p = bitsToPoly (tr.map Prod.fst) ∧ q = bitsToPoly (tr.map Prod.snd) := Iff.rfl

/-- Expanded characterization of `Papers.arxiv_2308_07252.IsIndecomposableRep`. -/
theorem isIndecomposableRep_iff (m : ℤ) (p q : ℤ[X]) :
    IsIndecomposableRep m p q ↔ 0 < m ∧ m ≡ 1 [ZMOD 3] ∧ ∃ tr : List (Bool × Bool),
      tr.head? = some (true, true) ∧ IsValidTransducerTrace m.toNat 0 0 tr ∧
        0 ∉ traceCarries m.toNat 0 tr ∧
        p = bitsToPoly (tr.map Prod.fst) ∧ q = bitsToPoly (tr.map Prod.snd) := by
  simp only [isIndecomposableRep_def, isIndecomposableTrace_iff, and_assoc]

/-- Every indecomposable representation is a valid ternary quotient representation. -/
theorem IsIndecomposableRep.toRep {m : ℤ} {p q : ℤ[X]} (h : IsIndecomposableRep m p q) :
    IsTernaryQuotientRep m p q := by
  obtain ⟨hm_pos, hm_mod, tr, htr, hp, hq⟩ := h
  obtain ⟨hm1, hm3, hm_cast⟩ := toNat_one_le_modEq hm_pos hm_mod; rw [← hm_cast]
  exact (isTernaryQuotientRep_iff_exists_validTrace hm1 hm3 p q).mpr ⟨tr, htr.1, htr.2.1, hp, hq⟩

/-- Every indecomposable representation `(p, q)` has a unique indecomposable trace, of length
`p.natDegree + 1`. -/
theorem IsIndecomposableRep.exists_unique_trace {m : ℤ} {p q : ℤ[X]}
    (h : IsIndecomposableRep m p q) :
    ∃! tr : List (Bool × Bool), IsIndecomposableTrace m.toNat tr ∧
      tr.length = p.natDegree + 1 ∧ p = bitsToPoly (tr.map Prod.fst) ∧
      q = bitsToPoly (tr.map Prod.snd) := by
  obtain ⟨hm_pos, hm_mod, tr, htr, hp, hq⟩ := h
  obtain ⟨hm1, hm3, _⟩ := toNat_one_le_modEq hm_pos hm_mod
  refine ⟨tr, ⟨htr, hp ▸ htr.length_eq_natDegree_add_one hm1 hm3, hp, hq⟩, ?_⟩
  rintro tr' ⟨htr', -, hp', -⟩; exact htr'.unique_of_bitsToPoly_fst hm1 hm3 htr (hp'.symm.trans hp)

/-- Fast decidable certificate producing an indecomposable representation from a Boolean-verified
indecomposable trace. -/
theorem isIndecomposableRep_of_validTrace_bool {m : ℕ} (hm : 1 ≤ m) (hm3 : m % 3 = 1)
    (tr : List (Bool × Bool)) (htrace : isIndecomposableTraceBool m tr = true) :
    IsIndecomposableRep (m : ℤ) (bitsToPoly (tr.map Prod.fst)) (bitsToPoly (tr.map Prod.snd)) := by
  refine ⟨by omega, ?_, tr, (isIndecomposableTraceBool_eq_true_iff m tr).mp htrace, rfl, rfl⟩
  change ((m : ℤ) % 3) = 1 % 3; omega

/-- A ternary quotient representation $(p, q)$ of $m$ is **decomposable** if it is not
indecomposable. -/
def IsDecomposableRep (m : ℤ) (p q : ℤ[X]) : Prop :=
  IsTernaryQuotientRep m p q ∧ ¬ IsIndecomposableRep m p q

/-- Unfolding equation for `Papers.arxiv_2308_07252.IsDecomposableRep`. -/
theorem isDecomposableRep_def (m : ℤ) (p q : ℤ[X]) :
    IsDecomposableRep m p q ↔ IsTernaryQuotientRep m p q ∧ ¬ IsIndecomposableRep m p q := Iff.rfl

/-- Expanded characterization of `Papers.arxiv_2308_07252.IsDecomposableRep`. -/
theorem isDecomposableRep_iff (m : ℤ) (p q : ℤ[X]) :
    IsDecomposableRep m p q ↔ p.IsNewmanPoly ∧ q.IsNewmanPoly ∧ m * q.eval 3 = p.eval 3 ∧
      ¬ IsIndecomposableRep m p q := by
  simp only [isDecomposableRep_def, isTernaryQuotientRep_def, and_assoc]

/-- Every decomposable representation is a valid ternary quotient representation. -/
theorem IsDecomposableRep.toRep {m : ℤ} {p q : ℤ[X]} (h : IsDecomposableRep m p q) :
    IsTernaryQuotientRep m p q := h.1

/-- Every ternary quotient representation is either indecomposable or decomposable. -/
theorem isIndecomposableRep_or_isDecomposableRep {m : ℤ} {p q : ℤ[X]}
    (h : IsTernaryQuotientRep m p q) : IsIndecomposableRep m p q ∨ IsDecomposableRep m p q := by
  by_cases hind : IsIndecomposableRep m p q
  · exact Or.inl hind
  · exact Or.inr ⟨h, hind⟩

/-- Every valid trace realizing a decomposable representation visits $0$ as a strictly interior
carry. -/
theorem IsDecomposableRep.zero_mem_traceCarries {m : ℕ} {p q : ℤ[X]}
    (hdec : IsDecomposableRep (m : ℤ) p q) {tr : List (Bool × Bool)}
    (hhead : tr.head? = some (true, true)) (htrace : IsValidTransducerTrace m 0 0 tr)
    (hp : p = bitsToPoly (tr.map Prod.fst)) (hq : q = bitsToPoly (tr.map Prod.snd)) :
    0 ∈ traceCarries m 0 tr := by
  by_contra hnot
  exact hdec.2 ⟨hdec.toRep.pos, hdec.toRep.modEq_one, tr, ⟨hhead, htrace, hnot⟩, hp, hq⟩

/-- Concatenate trace blocks separated by specified numbers of `(false, false)` self-loops at
carry $0$. -/
def joinTraceBlocks : List (List (Bool × Bool) × ℕ) → List (Bool × Bool)
  | [] => []
  | (blk, z) :: rest => blk ++ List.replicate z (false, false) ++ joinTraceBlocks rest

/-- Unfolding equation for `Papers.arxiv_2308_07252.joinTraceBlocks`. -/
theorem joinTraceBlocks_def (blocks : List (List (Bool × Bool) × ℕ)) :
    joinTraceBlocks blocks = match blocks with
      | [] => []
      | (blk, z) :: rest => blk ++ List.replicate z (false, false) ++ joinTraceBlocks rest := by
  cases blocks <;> rfl

/-- Empty block list joins to the empty trace. -/
@[simp, grind =] theorem joinTraceBlocks_nil : joinTraceBlocks [] = [] := rfl

/-- Cons step for `Papers.arxiv_2308_07252.joinTraceBlocks`. -/
@[simp, grind =] theorem joinTraceBlocks_cons (blk : List (Bool × Bool)) (z : ℕ)
    (rest : List (List (Bool × Bool) × ℕ)) :
    joinTraceBlocks ((blk, z) :: rest) =
      blk ++ List.replicate z (false, false) ++ joinTraceBlocks rest := rfl

private def blockOffset (blocks : List (List (Bool × Bool) × ℕ)) (j : ℕ) : ℕ :=
  ((blocks.take j).map fun b ↦ b.1.length + b.2).sum

private lemma blockOffset_zero (blocks : List (List (Bool × Bool) × ℕ)) :
    blockOffset blocks 0 = 0 := by simp [blockOffset]

private lemma blockOffset_cons_succ (blk : List (Bool × Bool)) (z : ℕ)
    (rest : List (List (Bool × Bool) × ℕ)) (j : ℕ) :
    blockOffset ((blk, z) :: rest) (j + 1) = blk.length + z + blockOffset rest j := by
  simp [blockOffset]

private lemma blockOffset_succ {blocks : List (List (Bool × Bool) × ℕ)} {j : ℕ}
    (hj : j < blocks.length) :
    blockOffset blocks (j + 1) = blockOffset blocks j + blocks[j].1.length + blocks[j].2 := by
  simp only [blockOffset, List.take_succ_eq_append_getElem hj, List.map_append, List.map_singleton,
    List.sum_append, List.sum_singleton]; omega

private lemma bitsToPoly_joinTraceBlocks (blocks : List (List (Bool × Bool) × ℕ))
    (proj : Bool × Bool → Bool) (hproj : proj (false, false) = false) :
    bitsToPoly ((joinTraceBlocks blocks).map proj) =
      ∑ j ∈ Finset.range blocks.length,
        X ^ blockOffset blocks j * bitsToPoly ((blocks[j]?.getD ([], 0)).1.map proj) := by
  induction blocks with
  | nil => simp
  | cons hd rest ih =>
    rcases hd with ⟨blk, z⟩
    rw [joinTraceBlocks_cons, List.map_append, List.map_append,
      bitsToPoly_append, bitsToPoly_append]
    have hrep : (List.replicate z (false, false)).map proj = List.replicate z false := by
      apply List.ext_getElem (by simp); intro i _ _; simp [hproj]
    rw [hrep, bitsToPoly_replicate_false, mul_zero, add_zero, ih, List.length_cons,
      Finset.sum_range_succ', Finset.mul_sum, add_comm]
    simp only [blockOffset_zero, pow_zero, one_mul, List.getElem?_cons_zero, Option.getD_some,
      List.length_append, List.length_map, List.length_replicate]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [blockOffset_cons_succ, List.getElem?_cons_succ, ← mul_assoc, ← pow_add]

private lemma exists_minimal_zero_split {m : ℕ} :
    ∀ (v_end : ℕ) (tr : List (Bool × Bool)),
      IsValidTransducerTrace m 0 v_end tr → 0 ∈ traceCarries m 0 tr →
      ∃ tr₁ suf : List (Bool × Bool), tr₁ ≠ [] ∧ suf ≠ [] ∧ tr = tr₁ ++ suf ∧
        IsValidTransducerTrace m 0 0 tr₁ ∧ IsValidTransducerTrace m 0 v_end suf ∧
        0 ∉ traceCarries m 0 tr₁ := by
  intro v_end tr
  induction hlen : tr.length using Nat.strong_induction_on generalizing tr v_end with
  | ind n ih =>
    intro htrace h0
    obtain ⟨a, b, ha, hb, heq, hta, htb⟩ := (mem_traceCarries_iff_split htrace).mp h0
    by_cases h0a : 0 ∈ traceCarries m 0 a
    · have ha_lt : a.length < n := by
        have hb_pos : 0 < b.length := List.length_pos_of_ne_nil hb
        rw [← hlen, heq, List.length_append]; omega
      obtain ⟨tr₁, mid, htr₁_ne, _, ha_eq, htr₁_v, hmid_v, h0_tr₁⟩ :=
        ih a.length ha_lt 0 a rfl hta h0a
      exact ⟨tr₁, mid ++ b, htr₁_ne, List.append_ne_nil_of_right_ne_nil mid hb,
        by rw [heq, ha_eq, List.append_assoc], htr₁_v,
        (isValidTransducerTrace_append m 0 v_end mid b).mpr ⟨0, hmid_v, htb⟩, h0_tr₁⟩
    · exact ⟨a, b, ha, hb, heq, hta, htb, h0a⟩

private lemma split_leading_zero_loops {m : ℕ} :
    ∀ (suf : List (Bool × Bool)), IsValidTransducerTrace m 0 0 suf →
      ∃ (ℓ : ℕ) (suf' : List (Bool × Bool)), suf = List.replicate ℓ (false, false) ++ suf' ∧
        IsValidTransducerTrace m 0 0 suf' ∧ (suf' = [] ∨ suf'.head? = some (true, true)) := by
  intro suf; induction suf with
  | nil => intro _; exact ⟨0, [], rfl, rfl, Or.inl rfl⟩
  | cons step rest ih =>
    intro htrace; rcases step with ⟨pb, qb⟩; obtain ⟨w, hstep, hrest⟩ := htrace
    rw [transducerStep_zero_left_iff] at hstep
    rcases hstep with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · obtain ⟨ℓ, suf', heq, hvalid', hhd⟩ := ih hrest
      exact ⟨ℓ + 1, suf', by rw [List.replicate_succ, List.cons_append, heq], hvalid', hhd⟩
    · exact ⟨0, (true, true) :: rest, rfl, ⟨(m - 1) / 3, by simp, hrest⟩, Or.inr rfl⟩

/-- **Trace splitting theorem**: every valid closed trace at $0$ starting with `(true, true)`
decomposes into finitely many indecomposable traces separated by `(false, false)` self-loops at
carry $0$. -/
theorem exists_indecomposable_split_of_validTrace {m : ℕ} :
    ∀ (tr : List (Bool × Bool)),
      tr.head? = some (true, true) → IsValidTransducerTrace m 0 0 tr →
      ∃ blocks : List (List (Bool × Bool) × ℕ),
        blocks ≠ [] ∧ (∀ b ∈ blocks, IsIndecomposableTrace m b.1) ∧
          tr = joinTraceBlocks blocks := by
  intro tr
  induction hlen : tr.length using Nat.strong_induction_on generalizing tr with
  | ind n ih =>
    intro hhead htrace
    by_cases h0 : 0 ∈ traceCarries m 0 tr
    · obtain ⟨tr₁, suf, htr₁_ne, hsuf_ne, heq, htr₁_v, hsuf_v, h0_tr₁⟩ :=
        exists_minimal_zero_split 0 tr htrace h0
      have hhead₁ : tr₁.head? = some (true, true) := by
        cases tr₁ with | nil => exact absurd rfl htr₁_ne | cons s rs =>
          have hh : (s :: (rs ++ suf)).head? = some (true, true) := by simpa [heq] using hhead
          simpa using hh
      have hind₁ : IsIndecomposableTrace m tr₁ := ⟨hhead₁, htr₁_v, h0_tr₁⟩
      obtain ⟨ℓ, suf', hsuf_eq, hsuf'_v, hhd'⟩ := split_leading_zero_loops suf hsuf_v
      rcases hhd' with rfl | hhead'
      · exact ⟨[(tr₁, ℓ)], List.cons_ne_nil _ _,
          fun b hb ↦ by simp only [List.mem_singleton] at hb; subst hb; exact hind₁,
          by simp [heq, hsuf_eq]⟩
      · have hsuf'_lt : suf'.length < n := by
          have htr₁_pos : 0 < tr₁.length := List.length_pos_of_ne_nil htr₁_ne
          have hsuf_len : suf.length = ℓ + suf'.length := by
            rw [hsuf_eq, List.length_append, List.length_replicate]
          rw [← hlen, heq, List.length_append, hsuf_len]; omega
        obtain ⟨blocks', _, hblocks', hsuf'_join⟩ :=
          ih suf'.length hsuf'_lt suf' rfl hhead' hsuf'_v
        refine ⟨(tr₁, ℓ) :: blocks', List.cons_ne_nil _ _, fun b hb ↦ ?_, ?_⟩
        · exact (List.mem_cons.mp hb).elim (fun h ↦ h ▸ hind₁) (hblocks' b)
        · rw [joinTraceBlocks_cons, List.append_assoc, ← hsuf'_join, ← hsuf_eq, heq]
    · exact ⟨[(tr, 0)], List.cons_ne_nil _ _,
        fun b hb ↦ by simp only [List.mem_singleton] at hb; subst hb; exact ⟨hhead, htrace, h0⟩,
        by simp⟩

/-- **Sum-of-indecomposables decomposition**: every ternary quotient representation $(p, q)$ of
$m$ expands as shifted sums $p = \sum_{j=0}^{w-1} X^{n_j} p_j$ and
$q = \sum_{j=0}^{w-1} X^{n_j} q_j$ of indecomposable representations $(p_j, q_j)$ of $m$ with
$n_0 = 0$ and strict partial-sum degree separation $\mathrm{natDegree}(\sum_{i \le j} \cdots) <
n_{j+1}$; moreover $w \ge 2$ whenever $(p, q)$ is decomposable. -/
theorem exists_sum_indecomposable_of_isTernaryQuotientRep {m : ℤ} {p q : ℤ[X]}
    (hrep : IsTernaryQuotientRep m p q) :
    ∃ (w : ℕ) (n : ℕ → ℕ) (ps qs : ℕ → ℤ[X]), 1 ≤ w ∧ n 0 = 0 ∧
      (∀ j < w, IsIndecomposableRep m (ps j) (qs j)) ∧
      (∀ j, j + 1 < w → (∑ i ∈ Finset.range (j + 1), X ^ n i * ps i).natDegree < n (j + 1)) ∧
      (∀ j, j + 1 < w → (∑ i ∈ Finset.range (j + 1), X ^ n i * qs i).natDegree < n (j + 1)) ∧
      p = ∑ j ∈ Finset.range w, X ^ n j * ps j ∧
      q = ∑ j ∈ Finset.range w, X ^ n j * qs j ∧
      (IsDecomposableRep m p q → 2 ≤ w) := by
  have hm_pos : 0 < m := hrep.pos; have hm_mod : m ≡ 1 [ZMOD 3] := hrep.modEq_one
  obtain ⟨hm1, hm3, hm_cast⟩ := toNat_one_le_modEq hm_pos hm_mod
  have hrep_nat : IsTernaryQuotientRep (m.toNat : ℤ) p q := by rwa [hm_cast]
  obtain ⟨tr, hhead, htrace, -, hp_tr, hq_tr⟩ := hrep_nat.exists_minimal_validTrace hm1 hm3
  obtain ⟨blocks, hblocks_ne, hblocks_ind, htr_join⟩ :=
    exists_indecomposable_split_of_validTrace tr hhead htrace
  let w : ℕ := blocks.length; let n : ℕ → ℕ := blockOffset blocks
  let ps : ℕ → ℤ[X] := fun j ↦ bitsToPoly ((blocks[j]?.getD ([], 0)).1.map Prod.fst)
  let qs : ℕ → ℤ[X] := fun j ↦ bitsToPoly ((blocks[j]?.getD ([], 0)).1.map Prod.snd)
  have hw_pos : 1 ≤ w := List.length_pos_of_ne_nil hblocks_ne
  have hblocks_mem : ∀ j < w, blocks[j]?.getD ([], 0) ∈ blocks := fun j hj ↦ by
    rw [List.getElem?_eq_getElem hj, Option.getD_some]; exact List.getElem_mem hj
  have hind_rep : ∀ j < w, IsIndecomposableRep m (ps j) (qs j) := fun j hj ↦
    ⟨hm_pos, hm_mod, (blocks[j]?.getD ([], 0)).1, hblocks_ind _ (hblocks_mem j hj), rfl, rfl⟩
  have hgap_sum :
      ∀ (proj : Bool × Bool → Bool),
        (∀ j < w, (bitsToPoly ((blocks[j]?.getD ([], 0)).1.map proj)).IsNewmanPoly) →
        ∀ j, j + 1 < w →
          (∑ i ∈ Finset.range (j + 1),
            X ^ n i * bitsToPoly ((blocks[i]?.getD ([], 0)).1.map proj)).natDegree < n (j + 1) := by
    intro proj hnew j hj
    have hstep : ∀ i, i + 1 < w →
        n i + (bitsToPoly ((blocks[i]?.getD ([], 0)).1.map proj)).natDegree < n (i + 1) := by
      intro i hi; have hiw : i < w := by omega
      have hne : (blocks[i]?.getD ([], 0)).1 ≠ [] := by
        intro h0; have hh := (hblocks_ind _ (hblocks_mem i hiw)).1; simp [h0] at hh
      have hdeg_lt := natDegree_bitsToPoly_lt (bs := (blocks[i]?.getD ([], 0)).1.map proj)
        (by simpa)
      rw [List.length_map, List.getElem?_eq_getElem hiw, Option.getD_some] at hdeg_lt
      have hsucc := blockOffset_succ hiw; dsimp only [n]
      rw [hsucc, List.getElem?_eq_getElem hiw, Option.getD_some]; omega
    have hdeg_eq := IsNewmanPoly.natDegree_sum_shift (w := j + 1) (by omega)
      (fun i hi ↦ hnew i (by omega)) (fun i hi ↦ hstep i (by omega))
    rw [hdeg_eq, Nat.add_sub_cancel]; exact hstep j hj
  have hp_eq : p = ∑ j ∈ Finset.range w, X ^ n j * ps j := by
    rw [hp_tr, htr_join]; exact bitsToPoly_joinTraceBlocks blocks Prod.fst rfl
  have hq_eq : q = ∑ j ∈ Finset.range w, X ^ n j * qs j := by
    rw [hq_tr, htr_join]; exact bitsToPoly_joinTraceBlocks blocks Prod.snd rfl
  have hdec_w : IsDecomposableRep m p q → 2 ≤ w := by
    intro hdec; by_contra hlt; have hw1 : w = 1 := by omega
    have hind0 := hind_rep 0 (by omega)
    have hp0 : p = ps 0 := by rw [hp_eq, hw1, Finset.sum_range_one]; simp [n, blockOffset_zero]
    have hq0 : q = qs 0 := by rw [hq_eq, hw1, Finset.sum_range_one]; simp [n, blockOffset_zero]
    rw [← hp0, ← hq0] at hind0; exact hdec.2 hind0
  exact ⟨w, n, ps, qs, hw_pos, blockOffset_zero blocks, hind_rep,
    hgap_sum Prod.fst (fun j hj ↦ (hind_rep j hj).toRep.1),
    hgap_sum Prod.snd (fun j hj ↦ (hind_rep j hj).toRep.2.1), hp_eq, hq_eq, hdec_w⟩

/-- Every decomposable representation splits as a shifted sum of $w \ge 2$ indecomposable
representations. -/
theorem exists_sum_indecomposable_of_isDecomposableRep {m : ℤ} {p q : ℤ[X]}
    (hdec : IsDecomposableRep m p q) :
    ∃ (w : ℕ) (n : ℕ → ℕ) (ps qs : ℕ → ℤ[X]), 2 ≤ w ∧ n 0 = 0 ∧
      (∀ j < w, IsIndecomposableRep m (ps j) (qs j)) ∧
      (∀ j, j + 1 < w → (∑ i ∈ Finset.range (j + 1), X ^ n i * ps i).natDegree < n (j + 1)) ∧
      (∀ j, j + 1 < w → (∑ i ∈ Finset.range (j + 1), X ^ n i * qs i).natDegree < n (j + 1)) ∧
      p = ∑ j ∈ Finset.range w, X ^ n j * ps j ∧ q = ∑ j ∈ Finset.range w, X ^ n j * qs j := by
  obtain ⟨w, n, ps, qs, -, hn0, hind, hgp, hgq, hp, hq, hw2⟩ :=
    exists_sum_indecomposable_of_isTernaryQuotientRep hdec.toRep
  exact ⟨w, n, ps, qs, hw2 hdec, hn0, hind, hgp, hgq, hp, hq⟩

/-- **Explicit concatenation lemma**: if $(p_1, q_1)$ and $(p_2, q_2)$ are ternary quotient
representations of $m$ and $\mathrm{natDegree}(p_2) < k$, then $(X^k p_1 + p_2, X^k q_1 + q_2)$ is
a decomposable representation of $m$. -/
theorem isDecomposableRep_shift_add {m : ℤ} {p₁ q₁ p₂ q₂ : ℤ[X]} {k : ℕ}
    (h₁ : IsTernaryQuotientRep m p₁ q₁) (h₂ : IsTernaryQuotientRep m p₂ q₂)
    (hk : p₂.natDegree < k) :
    IsDecomposableRep m (X ^ k * p₁ + p₂) (X ^ k * q₁ + q₂) := by
  have hqk : q₂.natDegree < k :=
    lt_of_le_of_lt (natDegree_right_le_left_of_isTernaryQuotientRep h₂) hk
  have hp_newman : (X ^ k * p₁ + p₂).IsNewmanPoly := by rw [add_comm]; exact h₂.1.shift_add h₁.1 hk
  have hq_newman : (X ^ k * q₁ + q₂).IsNewmanPoly := by
    rw [add_comm]; exact h₂.2.1.shift_add h₁.2.1 hqk
  have heval : m * (X ^ k * q₁ + q₂).eval 3 = (X ^ k * p₁ + p₂).eval 3 := by
    simp only [eval_add, eval_mul, eval_pow, eval_X]
    linear_combination (3 : ℤ) ^ k * h₁.2.2 + h₂.2.2
  refine ⟨⟨hp_newman, hq_newman, heval⟩, fun hind ↦ ?_⟩
  obtain ⟨hm1, hm3, hm_cast⟩ := toNat_one_le_modEq h₁.pos h₁.modEq_one
  have h₁_nat : IsTernaryQuotientRep (m.toNat : ℤ) p₁ q₁ := by rwa [hm_cast]
  have h₂_nat : IsTernaryQuotientRep (m.toNat : ℤ) p₂ q₂ := by rwa [hm_cast]
  obtain ⟨tr₁, hhead₁, htr₁, hlen₁, hp₁_eq, _⟩ := h₁_nat.exists_minimal_validTrace hm1 hm3
  obtain ⟨tr₂, hhead₂, htr₂, hlen₂, hp₂_eq, _⟩ := h₂_nat.exists_minimal_validTrace hm1 hm3
  let ℓ : ℕ := k - (p₂.natDegree + 1)
  let tr : List (Bool × Bool) := tr₂ ++ List.replicate ℓ (false, false) ++ tr₁
  have hℓ_len : tr₂.length + ℓ = k := by omega
  have htr_rep : IsValidTransducerTrace m.toNat 0 0 (List.replicate ℓ (false, false)) := by
    clear hℓ_len
    induction ℓ with | zero => simp | succ d ih =>
      rw [List.replicate_succ, isValidTransducerTrace_cons]
      exact ⟨0, transducerStep_zero_false_false _, ih⟩
  have htr_valid : IsValidTransducerTrace m.toNat 0 0 tr := by
    rw [show tr = tr₂ ++ (List.replicate ℓ (false, false) ++ tr₁) by simp [tr, List.append_assoc]]
    exact (isValidTransducerTrace_append m.toNat 0 0 tr₂ _).mpr
      ⟨0, htr₂, (isValidTransducerTrace_append m.toNat 0 0 _ tr₁).mpr ⟨0, htr_rep, htr₁⟩⟩
  have htr_fst : bitsToPoly (tr.map Prod.fst) = X ^ k * p₁ + p₂ := by
    have hrep_fst : (List.replicate ℓ (false, false)).map Prod.fst = List.replicate ℓ false := by
      apply List.ext_getElem (by simp); intro i _ _; simp
    rw [show tr = (tr₂ ++ List.replicate ℓ (false, false)) ++ tr₁ from rfl,
      List.map_append, List.map_append, bitsToPoly_append, hrep_fst,
      bitsToPoly_append_replicate_false, List.length_append, List.length_map,
      List.length_replicate, hℓ_len, ← hp₂_eq, ← hp₁_eq, add_comm]
  have hdeg_full : (X ^ k * p₁ + p₂).natDegree = k + p₁.natDegree := by
    rw [add_comm]; exact h₁.1.natDegree_shift_add hk
  have htr_len : tr.length = (X ^ k * p₁ + p₂).natDegree + 1 := by
    rw [hdeg_full]; simp only [tr, List.length_append, List.length_replicate, hlen₁, hlen₂]; omega
  obtain ⟨tr', ⟨htr'_ind, htr'_len, hp'_eq, -⟩, -⟩ := hind.exists_unique_trace
  have hfst_list : tr'.map Prod.fst = tr.map Prod.fst :=
    eq_of_length_eq_of_bitsToPoly_eq (by simp [htr'_len, htr_len]) (hp'_eq.symm.trans htr_fst.symm)
  have htr_eq : tr' = tr := (htr'_ind.2.1.unique_of_fst htr_valid hfst_list).1
  have h0_mem : 0 ∈ traceCarries m.toNat 0 tr := by
    have htr₂_ne : tr₂ ≠ [] := by intro h0; simp [h0] at hhead₂
    have htail_ne : List.replicate ℓ (false, false) ++ tr₁ ≠ [] :=
      List.append_ne_nil_of_right_ne_nil _ fun h0 ↦ by simp [h0] at hhead₁
    have htail_valid :
        IsValidTransducerTrace m.toNat 0 0 (List.replicate ℓ (false, false) ++ tr₁) :=
      (isValidTransducerTrace_append m.toNat 0 0 _ tr₁).mpr ⟨0, htr_rep, htr₁⟩
    have htr_valid' :
        IsValidTransducerTrace m.toNat 0 0 (tr₂ ++ (List.replicate ℓ (false, false) ++ tr₁)) := by
      simpa [tr, List.append_assoc] using htr_valid
    have hsplit : 0 ∈ traceCarries m.toNat 0 (tr₂ ++ (List.replicate ℓ (false, false) ++ tr₁)) :=
      (mem_traceCarries_iff_split htr_valid').mpr
        ⟨tr₂, List.replicate ℓ (false, false) ++ tr₁, htr₂_ne, htail_ne, rfl, htr₂, htail_valid⟩
    simpa [tr, List.append_assoc] using hsplit
  rw [← htr_eq] at h0_mem; exact htr'_ind.2.2 h0_mem

end Decomposition

/-! ### Example 22 and Non-Representability Certificates -/

section ExamplesAndNonRepresentable

/-- Indecomposable and decomposable representations of $m = 22$ (`814 / 37`, `22198 / 1009`, and
`(3^7 * 814 + 814) / (3^7 * 37 + 37)`). -/
theorem example_22_indecomposable_reps :
    IsIndecomposableRep 22 (X ^ 6 + X ^ 4 + X + 1) (X ^ 3 + X ^ 2 + 1) ∧
      (X ^ 6 + X ^ 4 + X + 1 : ℤ[X]).eval 3 = 814 ∧
      (X ^ 3 + X ^ 2 + 1 : ℤ[X]).eval 3 = 37 ∧
      IsIndecomposableRep 22 (X ^ 9 + X ^ 7 + X ^ 5 + X ^ 4 + X + 1)
        (X ^ 6 + X ^ 5 + X ^ 3 + X ^ 2 + 1) ∧
      (X ^ 9 + X ^ 7 + X ^ 5 + X ^ 4 + X + 1 : ℤ[X]).eval 3 = 22198 ∧
      (X ^ 6 + X ^ 5 + X ^ 3 + X ^ 2 + 1 : ℤ[X]).eval 3 = 1009 ∧
      IsDecomposableRep 22 (X ^ 7 * (X ^ 6 + X ^ 4 + X + 1) + (X ^ 6 + X ^ 4 + X + 1))
        (X ^ 7 * (X ^ 3 + X ^ 2 + 1) + (X ^ 3 + X ^ 2 + 1)) ∧
      (X ^ 7 * (X ^ 6 + X ^ 4 + X + 1) + (X ^ 6 + X ^ 4 + X + 1) : ℤ[X]).eval 3 =
        3 ^ 7 * 814 + 814 ∧
      (X ^ 7 * (X ^ 3 + X ^ 2 + 1) + (X ^ 3 + X ^ 2 + 1) : ℤ[X]).eval 3 =
        3 ^ 7 * 37 + 37 := by
  let tr₁ : List (Bool × Bool) :=
    [(true, true), (true, false), (false, true), (false, true),
     (true, false), (false, false), (true, false)]
  let tr₂ : List (Bool × Bool) :=
    [(true, true), (true, false), (false, true), (false, true), (true, false),
     (true, true), (false, true), (true, false), (false, false), (true, false)]
  have h1_raw := isIndecomposableRep_of_validTrace_bool (by decide : 1 ≤ 22) (by decide) tr₁
    (by decide)
  have hp1 : bitsToPoly (tr₁.map Prod.fst) = X ^ 6 + X ^ 4 + X + 1 := by
    simp [tr₁, bitsToPoly_cons, bitsToPoly_nil]; ring
  have hq1 : bitsToPoly (tr₁.map Prod.snd) = X ^ 3 + X ^ 2 + 1 := by
    simp [tr₁, bitsToPoly_cons, bitsToPoly_nil]; ring
  have h1 : IsIndecomposableRep 22 (X ^ 6 + X ^ 4 + X + 1) (X ^ 3 + X ^ 2 + 1) := by
    simpa [hp1, hq1] using h1_raw
  have h2_raw := isIndecomposableRep_of_validTrace_bool (by decide : 1 ≤ 22) (by decide) tr₂
    (by decide)
  have hp2 : bitsToPoly (tr₂.map Prod.fst) = X ^ 9 + X ^ 7 + X ^ 5 + X ^ 4 + X + 1 := by
    simp [tr₂, bitsToPoly_cons, bitsToPoly_nil]; ring
  have hq2 : bitsToPoly (tr₂.map Prod.snd) = X ^ 6 + X ^ 5 + X ^ 3 + X ^ 2 + 1 := by
    simp [tr₂, bitsToPoly_cons, bitsToPoly_nil]; ring
  have h2 :
      IsIndecomposableRep 22 (X ^ 9 + X ^ 7 + X ^ 5 + X ^ 4 + X + 1)
        (X ^ 6 + X ^ 5 + X ^ 3 + X ^ 2 + 1) := by simpa [hp2, hq2] using h2_raw
  have hdeg1 : (X ^ 6 + X ^ 4 + X + 1 : ℤ[X]).natDegree < 7 := by
    have hle : (X ^ 6 + X ^ 4 + X + 1 : ℤ[X]).natDegree ≤ 6 := by compute_degree!
    omega
  refine ⟨h1, ?_, ?_, h2, ?_, ?_, isDecomposableRep_shift_add h1.toRep h1.toRep hdeg1, ?_, ?_⟩ <;>
    norm_num [eval_add, eval_mul, eval_pow, eval_X, eval_one]

/-- **Closed-trap non-representability criterion**: if $m > 1$ satisfies $m \equiv 1 \pmod{3}$
and $S$ is a finite set of carries containing $\lfloor (m - 1)/3 \rfloor$, excluding $0$, and closed
under every transducer transition from $S$, then $m \notin \mathcal{A}/\mathcal{A}$. -/
theorem notMem_ternaryQuotientSet_of_closed_finset {m : ℕ} (hm : 1 < m) (hm3 : m % 3 = 1)
    (S : Finset ℕ) (hstart : (m - 1) / 3 ∈ S) (hzero : 0 ∉ S)
    (hclosed : ∀ v ∈ S, ∀ pb qb w, transducerStep m v w pb qb → w ∈ S) :
    (m : ℤ) ∉ ternaryQuotientSet := by
  intro hmem; rw [mem_ternaryQuotientSet_iff_exists_rep] at hmem
  obtain ⟨p, q, hrep⟩ := hmem
  obtain ⟨tr, hhead, htrace, -, -⟩ :=
    (isTernaryQuotientRep_iff_exists_validTrace (by omega : 1 ≤ m) hm3 p q).mp hrep
  cases tr with
  | nil => simp at hhead
  | cons step rest =>
    simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
    obtain ⟨w, hstep0, hrest⟩ := htrace; rw [transducerStep_zero_left_iff] at hstep0
    rcases hstep0 with ⟨_, hfalse, _⟩ | ⟨rfl, _, _⟩
    · simp at hfalse
    · have hreach_mem : ∀ (r : List (Bool × Bool)) (v : ℕ),
          v ∈ S → IsValidTransducerTrace m v 0 r → 0 ∈ S := by
        intro r; induction r with
        | nil => intro v hv hr; rw [isValidTransducerTrace_nil] at hr; exact hr ▸ hv
        | cons st rs ih =>
          intro v hv hr; rcases st with ⟨pb, qb⟩; obtain ⟨u, hstep, hrs⟩ := hr
          exact ih u (hclosed v hv pb qb u hstep) hrs
      exact hzero (hreach_mem rest ((m - 1) / 3) hstart hrest)

/-- Fast Boolean forward-closure checker on a list of carries `L` for proving $m \notin
\mathcal{A}/\mathcal{A}$. -/
def isClosedCarryListBool (m : ℕ) (L : List ℕ) : Bool :=
  L.contains ((m - 1) / 3) && !L.contains 0 &&
    L.all fun v ↦
      if v % 3 = 0 then L.contains (v / 3) && L.contains (v / 3 + (m - 1) / 3)
      else if v % 3 = 1 then L.contains (v / 3) else L.contains (v / 3 + (m - 1) / 3 + 1)

/-- Unfolding equation for `Papers.arxiv_2308_07252.isClosedCarryListBool`. -/
theorem isClosedCarryListBool_def (m : ℕ) (L : List ℕ) :
    isClosedCarryListBool m L = (L.contains ((m - 1) / 3) && !L.contains 0 &&
      L.all fun v ↦
        if v % 3 = 0 then L.contains (v / 3) && L.contains (v / 3 + (m - 1) / 3)
        else if v % 3 = 1 then L.contains (v / 3) else L.contains (v / 3 + (m - 1) / 3 + 1)) := rfl

/-- Non-representability certificate from `Papers.arxiv_2308_07252.isClosedCarryListBool`. -/
theorem notMem_ternaryQuotientSet_of_isClosedCarryListBool {m : ℕ}
    (hm : 1 < m) (hm3 : m % 3 = 1) (L : List ℕ)
    (hclosed : isClosedCarryListBool m L = true) : (m : ℤ) ∉ ternaryQuotientSet := by
  classical
  rw [isClosedCarryListBool_def, Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    List.all_eq_true] at hclosed
  rcases hclosed with ⟨⟨hstart, hzero⟩, hall⟩
  refine notMem_ternaryQuotientSet_of_closed_finset hm hm3 L.toFinset (by simpa using hstart)
    (by simpa using hzero) fun v hv pb qb w hstep ↦ ?_
  have hcheck := hall v (List.mem_toFinset.mp hv); rw [transducerStep_def] at hstep
  split_ifs at hstep hcheck with h0 h1
  · simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hcheck
    rcases hstep with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
    · exact List.mem_toFinset.mpr hcheck.1
    · exact List.mem_toFinset.mpr hcheck.2
  · simp only [List.contains_eq_mem, decide_eq_true_eq] at hcheck
    rcases hstep with ⟨rfl, _, _⟩; exact List.mem_toFinset.mpr hcheck
  · simp only [List.contains_eq_mem, decide_eq_true_eq] at hcheck
    rcases hstep with ⟨rfl, _, _⟩; exact List.mem_toFinset.mpr hcheck

/-- Non-representability of $529$: $529 \notin \mathcal{A}/\mathcal{A}$, witnessed by a
forward-closed carry set of size $29$. -/
theorem notMem_ternaryQuotientSet_529 : (529 : ℤ) ∉ ternaryQuotientSet :=
  notMem_ternaryQuotientSet_of_isClosedCarryListBool (by decide) (by decide)
    [2, 7, 22, 26, 29, 59, 62, 65, 66, 67, 68, 78, 79, 87, 176, 177, 185, 186,
     196, 197, 198, 199, 202, 205, 235, 238, 242, 257, 262] (by decide)

/-- Non-representability of $592$: $592 \notin \mathcal{A}/\mathcal{A}$, witnessed by a
forward-closed carry set of size $26$. -/
theorem notMem_ternaryQuotientSet_592 : (592 : ℤ) ∉ ternaryQuotientSet :=
  notMem_ternaryQuotientSet_of_isClosedCarryListBool (by decide) (by decide)
    [8, 23, 24, 25, 29, 32, 68, 69, 73, 76, 88, 95, 97, 197, 200, 205, 207, 208,
     220, 229, 263, 264, 266, 285, 286, 292] (by decide)

/-- Non-representability of $601$: $601 \notin \mathcal{A}/\mathcal{A}$, witnessed by a
forward-closed carry set of size $29$. -/
theorem notMem_ternaryQuotientSet_601 : (601 : ℤ) ∉ ternaryQuotientSet :=
  notMem_ternaryQuotientSet_of_isClosedCarryListBool (by decide) (by decide)
    [8, 23, 25, 32, 69, 70, 74, 75, 77, 89, 92, 96, 97, 200, 203, 208, 211, 223,
     225, 226, 230, 231, 232, 267, 268, 275, 277, 289, 292] (by decide)

/-- Non-representability of $616$: $616 \notin \mathcal{A}/\mathcal{A}$, witnessed by a
forward-closed carry set of size $44$. -/
theorem notMem_ternaryQuotientSet_616 : (616 : ℤ) ∉ ternaryQuotientSet :=
  notMem_ternaryQuotientSet_of_isClosedCarryListBool (by decide) (by decide)
    [8, 11, 23, 24, 25, 26, 33, 34, 68, 69, 71, 72, 76, 79, 92, 95, 99, 100, 101,
     102, 205, 208, 209, 213, 214, 216, 228, 229, 236, 237, 238, 239, 275, 276,
     277, 281, 284, 285, 297, 299, 300, 304, 305, 307] (by decide)

end ExamplesAndNonRepresentable

end Papers.arxiv_2308_07252
