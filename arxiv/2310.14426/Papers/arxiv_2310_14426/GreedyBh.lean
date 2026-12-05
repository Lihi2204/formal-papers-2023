module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, "The third positive
   element in the greedy $B_h$-set", arXiv:2310.14426v2 (submitted 2023-11-18; manuscript dated
   November 19, 2023), https://arxiv.org/abs/2310.14426v2. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2310_14426.BhSets

/-!
# The Greedy $B_h$-Set, Growth Recurrence, and Geometric Partial-Sum $B_h$-Sets

This module formalizes the greedy $B_h$-set construction, its initial terms, the one-step
multiplicative growth bound $a_{k+1}(h) \le h a_k(h) + 1$, the infinite geometric partial-sum
$B_h$-set $\{0\} \cup \{\sum_{j=0}^{i-1} h^j : i \ge 1\}$, and the geometric upper bounds on
$a_k(h)$ from Sections 1 and 2 of Melvyn B. Nathanson, *The third positive element in the greedy
$B_h$-set* (`arXiv:2310.14426v2`). All declarations are scoped inside
`namespace Papers.arxiv_2310_14426`.

## Main declarations

* `Finset.isAddSidonOfOrder_insert_mul_max_add_one`,
  `Finset.isAddSidonOfOrder_insert_mul_max'_add_one`: adjoining $h \max(A) + 1$ to a nonempty
  finite $B_h$-set of nonnegative integers ($h \ge 1$) preserves the $B_h$-property.
* `Nat.IsBhExt`, `Nat.isBhExt_def`, `Nat.isBhExt_iff`, `Nat.IsBhExt.instDecidable`,
  `Nat.isBhExt_mul_max'_add_one`, `Nat.exists_isBhExt_of_isAddSidonOfOrder`: one-step
  $B_h$-admissibility on finite prefixes and unconditional existence of admissible extensions.
* `Nat.greedyBhSeq`, `Nat.greedyBhPrefix`, `Nat.greedyBhSet`, `Nat.greedyBhSeq_def`,
  `Nat.greedyBhPrefix_def`, `Nat.greedyBhSet_def`: the greedy $B_h$-sequence $a_k(h)$, its finite
  prefixes $\{a_0(h), \dots, a_k(h)\}$, and the infinite greedy $B_h$-set.
* `Nat.greedyBhSeq_zero`, `Nat.strictMono_greedyBhSeq`, `Nat.greedyBhSeq_pos`,
  `Nat.isAddSidonOfOrder_greedyBhPrefix`, `Nat.isAddSidonOfOrder_greedyBhSet`,
  `Nat.infinite_greedyBhSet`, `Nat.greedyBhSeq_succ_le`,
  `Nat.not_isAddSidonOfOrder_of_lt_greedyBhSeq_succ`, `Nat.greedyBhSeq_succ_eq_of_min`,
  `Nat.greedyBhSeq_succ_le_of_notMem`, `Nat.greedyBhSeq_succ_eq_of_min_notMem`: structural,
  minimality, and uniqueness properties of the greedy $B_h$-sequence and $B_h$-set.
* `Nat.greedyBhSeq_one_eq`, `Nat.greedyBhSet_one`, `Nat.greedyBhSeq_one_value`,
  `Nat.greedyBhSeq_two_value`: explicit values $a_k(1) = k$, $\mathrm{greedyBhSet}(1) = \mathbb{N}$,
  $a_1(h) = 1$, and $a_2(h) = h + 1$ ($h \ge 1$).
* `Nat.greedyBhSeq_succ_le_mul_add_one`: growth inequality $a_{k+1}(h) \le h a_k(h) + 1$ for
  $h \ge 1$.
* `Nat.geomPartialSumFinset`, `Nat.geomPartialSumFinset_def`, `Nat.geomPartialSumSet`,
  `Nat.geomPartialSumSet_def`, `Nat.isAddSidonOfOrder_geomPartialSumFinset`,
  `Nat.isAddSidonOfOrder_geomPartialSumSet`, `Nat.infinite_geomPartialSumSet`: the finite and
  infinite geometric partial-sum $B_h$-sets $\{0\} \cup \{\sum_{j=0}^{i-1} h^j : i \ge 1\}$.
* `Nat.greedyBhSeq_le_sum_range_pow`, `Nat.sum_range_pow_lt_pow_nat`,
  `Nat.sum_range_pow_lt_zpow_rat`, `Nat.greedyBhSeq_lt_pow_nat`,
  `Nat.greedyBhSeq_lt_zpow_rat`, `Nat.greedyBhSeq_lt_zpow_real`: upper bounds
  $a_k(h) \le \sum_{i=0}^{k-1} h^i < h^{k-1} + 2 h^{k-2}$.

## Source correspondence

Sections 1 and 2 (`lines 240–359`) of `main.tex`:
* Lines `241–246` (and `lines 154–156`): `Nat.IsBhExt`, `Nat.exists_isBhExt_of_isAddSidonOfOrder`,
  `Nat.greedyBhSeq`, `Nat.greedyBhPrefix`, `Nat.greedyBhSet`, `Nat.greedyBhSeq_zero`,
  `Nat.strictMono_greedyBhSeq`, `Nat.greedyBhSeq_pos`, `Nat.isAddSidonOfOrder_greedyBhPrefix`,
  `Nat.isAddSidonOfOrder_greedyBhSet`, `Nat.infinite_greedyBhSet`, `Nat.greedyBhSeq_succ_le`,
  `Nat.not_isAddSidonOfOrder_of_lt_greedyBhSeq_succ`, `Nat.greedyBhSeq_succ_eq_of_min`,
  `Nat.greedyBhSeq_succ_le_of_notMem`, `Nat.greedyBhSeq_succ_eq_of_min_notMem`.
* Lines `247–254`: `Nat.greedyBhSeq_one_eq`, `Nat.greedyBhSet_one`, `Nat.greedyBhSeq_one_value`,
  `Nat.greedyBhSeq_two_value`.
* `\label{Bh-third:lemma:k+1}` (`lines 275–322`):
  `Finset.isAddSidonOfOrder_insert_mul_max_add_one`,
  `Finset.isAddSidonOfOrder_insert_mul_max'_add_one`, `Nat.greedyBhSeq_succ_le_mul_add_one`.
* Lines `324–335` (unlabelled corollary): `Nat.geomPartialSumFinset`, `Nat.geomPartialSumSet`,
  `Nat.isAddSidonOfOrder_geomPartialSumFinset`, `Nat.isAddSidonOfOrder_geomPartialSumSet`,
  `Nat.infinite_geomPartialSumSet`.
* `\label{Bh-third:lemma:ak}` (`lines 337–358`): `Nat.greedyBhSeq_le_sum_range_pow`,
  `Nat.sum_range_pow_lt_pow_nat`, `Nat.sum_range_pow_lt_zpow_rat`, `Nat.greedyBhSeq_lt_pow_nat`,
  `Nat.greedyBhSeq_lt_zpow_rat`, `Nat.greedyBhSeq_lt_zpow_real`.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2310_14426.Finset

/-! ### Adjoining $h \max(A) + 1$ to a Finite $B_h$-Set -/

/-- If `A` is a finite $B_h$-set of natural numbers (`1 ≤ h`) with greatest element `a`, then
`insert (h * a + 1) (A : Set ℕ)` is also a $B_h$-set. -/
theorem isAddSidonOfOrder_insert_mul_max_add_one {A : Finset ℕ} {h a : ℕ}
    (hh : 1 ≤ h) (ha : IsGreatest (A : Set ℕ) a)
    (hB : Set.IsAddSidonOfOrder (A : Set ℕ) h 1) :
    Set.IsAddSidonOfOrder (insert (h * a + 1) (A : Set ℕ)) h 1 := by
  let b : ℕ := h * a + 1
  change Set.IsAddSidonOfOrder (insert b (A : Set ℕ)) h 1
  rw [← Finset.coe_insert, isAddSidonOfOrder_one_iff_coeff]
  have haA : a ∈ A := Finset.mem_coe.mp ha.1
  have hle_a : ∀ x ∈ A, x ≤ a := fun x hx ↦ ha.2 (Finset.mem_coe.mpr hx)
  have hab : a < b := by
    have hmul : 1 * a ≤ h * a := Nat.mul_le_mul_right a hh
    omega
  have hbA : b ∉ A := fun hb ↦ (hle_a b hb).not_gt hab
  intro c d hc0 hd0 hcsum hdsum hwsum
  let m : ℕ → ℕ := fun x ↦ min (c x) (d x)
  let c' : ℕ → ℕ := fun x ↦ c x - m x
  let d' : ℕ → ℕ := fun x ↦ d x - m x
  let A' : Finset ℕ := insert b A
  let ℓ : ℕ := ∑ x ∈ A', c' x
  have hc_split : ∀ x, c x = c' x + m x := fun x ↦ (Nat.sub_add_cancel (min_le_left _ _)).symm
  have hd_split : ∀ x, d x = d' x + m x := fun x ↦ (Nat.sub_add_cancel (min_le_right _ _)).symm
  have hdisj : ∀ x, c' x = 0 ∨ d' x = 0 := by
    intro x
    rcases le_total (c x) (d x) with hcd | hdc
    · left; simp [c', m, min_eq_left hcd]
    · right; simp [d', m, min_eq_right hdc]
  have hc'_add_m : ℓ + ∑ x ∈ A', m x = h := by
    rw [← Finset.sum_add_distrib]
    simpa [A', ← hc_split] using hcsum
  have hd'_add_m : (∑ x ∈ A', d' x) + ∑ x ∈ A', m x = h := by
    rw [← Finset.sum_add_distrib]
    simpa [A', ← hd_split] using hdsum
  have hℓ_le : ℓ ≤ h := by omega
  have hd'_sum : ∑ x ∈ A', d' x = ℓ := by omega
  have hw' : ∑ x ∈ A', c' x * x = ∑ x ∈ A', d' x * x := by
    have hcw : (∑ x ∈ A', c' x * x) + ∑ x ∈ A', m x * x = ∑ x ∈ A', c x • x := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [smul_eq_mul, ← add_mul, ← hc_split]
    have hdw : (∑ x ∈ A', d' x * x) + ∑ x ∈ A', m x * x = ∑ x ∈ A', d x • x := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [smul_eq_mul, ← add_mul, ← hd_split]
    change ∑ x ∈ A', c x • x = ∑ x ∈ A', d x • x at hwsum
    omega
  have hno_pos : ∀ u v : ℕ → ℕ, 1 ≤ u b → v b = 0 → ∑ x ∈ A', v x ≤ h →
      ∑ x ∈ A', u x * x = ∑ x ∈ A', v x * x → False := by
    intro u v hub hvb hvle huvw
    have h1 : b ≤ u b * b := by simpa using Nat.mul_le_mul_right b hub
    have h2 : u b * b ≤ ∑ x ∈ A', u x * x :=
      Finset.single_le_sum (f := fun x ↦ u x * x) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_insert_self b A)
    have h3 : ∑ x ∈ A', v x * x = ∑ x ∈ A, v x * x := by
      rw [Finset.sum_insert hbA, hvb, zero_mul, zero_add]
    have h4 : ∑ x ∈ A, v x * x ≤ (∑ x ∈ A, v x) * a := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun x hx ↦ Nat.mul_le_mul_left (v x) (hle_a x hx)
    have h5 : ∑ x ∈ A, v x ≤ h := by
      have hvins : ∑ x ∈ A', v x = ∑ x ∈ A, v x := by
        rw [Finset.sum_insert hbA, hvb, zero_add]
      omega
    have h6 : (∑ x ∈ A, v x) * a ≤ h * a := Nat.mul_le_mul_right a h5
    omega
  have hc'b : c' b = 0 := by
    by_contra hne
    have h1 : 1 ≤ c' b := Nat.pos_iff_ne_zero.mpr hne
    have hd'b0 : d' b = 0 := (hdisj b).resolve_left hne
    exact hno_pos c' d' h1 hd'b0 (hd'_sum.trans_le hℓ_le) hw'
  have hd'b : d' b = 0 := by
    by_contra hne
    have h1 : 1 ≤ d' b := Nat.pos_iff_ne_zero.mpr hne
    exact hno_pos d' c' h1 hc'b hℓ_le hw'.symm
  let pad : ℕ → ℕ := fun x ↦ if x = a then h - ℓ else 0
  let c'' : ℕ → ℕ := fun x ↦ c' x + pad x
  let d'' : ℕ → ℕ := fun x ↦ d' x + pad x
  have hpad_sum : ∑ x ∈ A, pad x = h - ℓ := by
    simp [pad, haA]
  have hc''0 : ∀ x ∉ A, c'' x = 0 := by
    intro x hxA
    have hxa : x ≠ a := fun hEq ↦ hxA (hEq ▸ haA)
    by_cases hxb : x = b
    · subst hxb; simp [c'', pad, hxa, hc'b]
    · have hxA' : x ∉ A' := by simp [A', hxb, hxA]
      simp [c'', c', pad, hxa, hc0 x hxA']
  have hd''0 : ∀ x ∉ A, d'' x = 0 := by
    intro x hxA
    have hxa : x ≠ a := fun hEq ↦ hxA (hEq ▸ haA)
    by_cases hxb : x = b
    · subst hxb; simp [d'', pad, hxa, hd'b]
    · have hxA' : x ∉ A' := by simp [A', hxb, hxA]
      simp [d'', d', pad, hxa, hd0 x hxA']
  have hc'_A : ∑ x ∈ A, c' x = ℓ := by
    have hins : ℓ = c' b + ∑ x ∈ A, c' x := Finset.sum_insert hbA
    omega
  have hd'_A : ∑ x ∈ A, d' x = ℓ := by
    have hins : ∑ x ∈ A', d' x = d' b + ∑ x ∈ A, d' x := Finset.sum_insert hbA
    omega
  have hc''_sum : ∑ x ∈ A, c'' x = h := by
    rw [Finset.sum_add_distrib, hc'_A, hpad_sum, Nat.add_sub_of_le hℓ_le]
  have hd''_sum : ∑ x ∈ A, d'' x = h := by
    rw [Finset.sum_add_distrib, hd'_A, hpad_sum, Nat.add_sub_of_le hℓ_le]
  have hcd''_w : ∑ x ∈ A, c'' x • x = ∑ x ∈ A, d'' x • x := by
    have hcwA : ∑ x ∈ A, c' x * x = ∑ x ∈ A', c' x * x := by
      rw [show A' = insert b A from rfl, Finset.sum_insert hbA, hc'b, zero_mul, zero_add]
    have hdwA : ∑ x ∈ A, d' x * x = ∑ x ∈ A', d' x * x := by
      rw [show A' = insert b A from rfl, Finset.sum_insert hbA, hd'b, zero_mul, zero_add]
    simp_rw [smul_eq_mul, c'', d'', add_mul, Finset.sum_add_distrib]
    rw [hcwA, hdwA, hw']
  have hcd''_eq :=
    isAddSidonOfOrder_one_iff_coeff.mp hB c'' d'' hc''0 hd''0 hc''_sum hd''_sum hcd''_w
  intro x hxA'
  have hc'd' : c' x = d' x := by
    rcases Finset.mem_insert.mp hxA' with rfl | hxA
    · rw [hc'b, hd'b]
    · exact Nat.add_right_cancel (hcd''_eq x hxA)
  rw [hc_split x, hd_split x, hc'd']

/-- If `A` is a nonempty finite $B_h$-set of natural numbers (`1 ≤ h`), then adjoining
`h * A.max' hA + 1` preserves the $B_h$-property. -/
theorem isAddSidonOfOrder_insert_mul_max'_add_one {A : Finset ℕ} {h : ℕ}
    (hh : 1 ≤ h) (hA : A.Nonempty) (hB : Set.IsAddSidonOfOrder (A : Set ℕ) h 1) :
    Set.IsAddSidonOfOrder (insert (h * A.max' hA + 1) (A : Set ℕ)) h 1 :=
  isAddSidonOfOrder_insert_mul_max_add_one hh
    ⟨Finset.mem_coe.mpr (A.max'_mem hA), fun x hx ↦ A.le_max' x (Finset.mem_coe.mp hx)⟩ hB

end Papers.arxiv_2310_14426.Finset

end

/-! ### One-Step $B_h$-Admissibility and the Greedy $B_h$-Sequence -/

@[expose] public section

namespace Papers.arxiv_2310_14426.Nat

/-- One-step $B_h$-admissibility: `x : ℕ` validly extends a finite prefix `A : Finset ℕ` if every
element of `A` is strictly less than `x`, `0 < x`, and `insert x (A : Set ℕ)` is a $B_h$-set. -/
def IsBhExt (h : ℕ) (A : Finset ℕ) (x : ℕ) : Prop :=
  (∀ a ∈ A, a < x) ∧ 0 < x ∧ Set.IsAddSidonOfOrder (insert x (A : Set ℕ)) h 1

/-- Definitional equality unfolding `Nat.IsBhExt`. -/
theorem isBhExt_def (h : ℕ) (A : Finset ℕ) (x : ℕ) :
    IsBhExt h A x =
      ((∀ a ∈ A, a < x) ∧ 0 < x ∧ Set.IsAddSidonOfOrder (insert x (A : Set ℕ)) h 1) :=
  rfl

/-- Logical characterization unfolding `Nat.IsBhExt`. -/
@[simp, grind =]
theorem isBhExt_iff {h : ℕ} {A : Finset ℕ} {x : ℕ} :
    IsBhExt h A x ↔
      (∀ a ∈ A, a < x) ∧ 0 < x ∧ Set.IsAddSidonOfOrder (insert x (A : Set ℕ)) h 1 :=
  Iff.rfl

/-- Decidability of one-step $B_h$-admissibility `Nat.IsBhExt h A x`. -/
instance IsBhExt.instDecidable (h : ℕ) (A : Finset ℕ) (x : ℕ) : Decidable (IsBhExt h A x) :=
  decidable_of_iff
    ((∀ a ∈ A, a < x) ∧ 0 < x ∧ Set.IsAddSidonOfOrder ((insert x A : Finset ℕ) : Set ℕ) h 1)
    (by rw [Finset.coe_insert, isBhExt_iff])

/-- For `1 ≤ h` and any nonempty finite $B_h$-set `A`, `h * A.max' hA + 1` is a $B_h$-admissible
extension of `A`. -/
theorem isBhExt_mul_max'_add_one {h : ℕ} (hh : 1 ≤ h) {A : Finset ℕ} (hA : A.Nonempty)
    (hB : Set.IsAddSidonOfOrder (A : Set ℕ) h 1) :
    IsBhExt h A (h * A.max' hA + 1) := by
  refine ⟨fun a ha ↦ ?_, by omega, Finset.isAddSidonOfOrder_insert_mul_max'_add_one hh hA hB⟩
  have hle : a ≤ A.max' hA := A.le_max' a ha
  have hmul : 1 * A.max' hA ≤ h * A.max' hA := Nat.mul_le_mul_right _ hh
  omega

/-- Every finite $B_h$-set `A : Finset ℕ` admits at least one positive $B_h$-admissible extension
strictly exceeding all elements of `A`. -/
theorem exists_isBhExt_of_isAddSidonOfOrder {h : ℕ} {A : Finset ℕ}
    (hB : Set.IsAddSidonOfOrder (A : Set ℕ) h 1) : ∃ x, IsBhExt h A x := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · exact ⟨1, by simp, Nat.one_pos,
      by simpa using (Set.subsingleton_singleton (a := 1)).isAddSidonOfOrder le_rfl⟩
  · rcases eq_or_ne h 0 with rfl | hh
    · refine ⟨A.max' hA + 1, fun a ha ↦ ?_, by omega, Set.isAddSidonOfOrder_zero le_rfl⟩
      exact Nat.lt_succ_of_le (A.le_max' a ha)
    · exact ⟨h * A.max' hA + 1, isBhExt_mul_max'_add_one (Nat.pos_iff_ne_zero.mpr hh) hA hB⟩

end Papers.arxiv_2310_14426.Nat

end

public section

namespace Papers.arxiv_2310_14426.Nat

private lemma strictMono_snoc_nat {k : ℕ} {f : Fin (k + 1) → ℕ} {x : ℕ}
    (hf : StrictMono f) (hx : ∀ i, f i < x) :
    StrictMono (Fin.snoc (α := fun _ ↦ ℕ) f x) := by
  intro i j
  refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
  · refine Fin.lastCases (fun hij ↦ (lt_irrefl _ hij).elim) (fun i₀ _ ↦ ?_) i
    rw [Fin.snoc_castSucc, Fin.snoc_last]
    exact hx i₀
  · refine Fin.lastCases (fun hij ↦ ?_) (fun i₀ hij ↦ ?_) i
    · exact absurd hij (not_lt_of_ge (Fin.le_last _))
    · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact hf (Fin.castSucc_lt_castSucc_iff.mp hij)

private def greedyBhPrefixFn (h : ℕ) :
    ∀ k : ℕ, {f : Fin (k + 1) → ℕ // f 0 = 0 ∧ StrictMono f ∧
      Set.IsAddSidonOfOrder (Set.range f) h 1}
  | 0 =>
    ⟨fun _ ↦ 0, rfl, fun i j hij ↦ by omega,
      by
        have hrng : Set.range (fun _ : Fin 1 ↦ (0 : ℕ)) = {0} := by ext x; simp
        rw [hrng]
        exact Set.subsingleton_singleton.isAddSidonOfOrder le_rfl⟩
  | k + 1 =>
    let p := greedyBhPrefixFn h k
    let A : Finset ℕ := Finset.univ.image p.1
    have hA_coe : (A : Set ℕ) = Set.range p.1 := by simp [A]
    have hB : Set.IsAddSidonOfOrder (A : Set ℕ) h 1 := hA_coe ▸ p.2.2.2
    let hex : ∃ x, IsBhExt h A x := exists_isBhExt_of_isAddSidonOfOrder hB
    let x : ℕ := Nat.find hex
    have hx : IsBhExt h A x := Nat.find_spec hex
    ⟨Fin.snoc (α := fun _ ↦ ℕ) p.1 x,
      by
        change Fin.snoc (α := fun _ ↦ ℕ) p.1 x (0 : Fin (k + 1)).castSucc = 0
        rw [Fin.snoc_castSucc]
        exact p.2.1,
      strictMono_snoc_nat p.2.2.1
        (fun i₀ ↦ hx.1 (p.1 i₀) (Finset.mem_image_of_mem p.1 (Finset.mem_univ i₀))),
      by
        rw [Fin.range_snoc, ← hA_coe]
        exact hx.2.2⟩

/-- The `k`-th element $a_k(h)$ of the greedy $B_h$-set: $a_0(h) = 0$, and $a_{k+1}(h)$ is the
least positive integer strictly exceeding $a_k(h)$ whose insertion into
$\{a_0(h), \dots, a_k(h)\}$ yields a $B_h$-set. -/
def greedyBhSeq (h k : ℕ) : ℕ :=
  (greedyBhPrefixFn h k).1 (Fin.last k)

private lemma greedyBhSeq_zero_aux (h : ℕ) : greedyBhSeq h 0 = 0 :=
  rfl

private lemma greedyBhPrefixFn_apply (h k : ℕ) (i : Fin (k + 1)) :
    (greedyBhPrefixFn h k).1 i = greedyBhSeq h i.val := by
  induction k with
  | zero =>
    have hi : i = Fin.last 0 := by ext; omega
    subst hi; rfl
  | succ m ih =>
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rfl
    · change Fin.snoc (α := fun _ ↦ ℕ) (greedyBhPrefixFn h m).1 _ j.castSucc =
        greedyBhSeq h j.castSucc.val
      rw [Fin.snoc_castSucc, ih j, Fin.val_castSucc]

private lemma greedyBhSeq_lt_succ (h k : ℕ) : greedyBhSeq h k < greedyBhSeq h (k + 1) := by
  have hlt : (Fin.last k).castSucc < Fin.last (k + 1) := Fin.castSucc_lt_last (Fin.last k)
  have hmono := (greedyBhPrefixFn h (k + 1)).2.2.1 hlt
  rwa [greedyBhPrefixFn_apply, greedyBhPrefixFn_apply, Fin.val_castSucc, Fin.val_last,
    Fin.val_last] at hmono

end Papers.arxiv_2310_14426.Nat

end

@[expose] public section

namespace Papers.arxiv_2310_14426.Nat

/-- The finite initial prefix $\{a_0(h), a_1(h), \dots, a_k(h)\}$ of the greedy $B_h$-set. -/
def greedyBhPrefix (h k : ℕ) : Finset ℕ :=
  (Finset.range (k + 1)).image (greedyBhSeq h)

/-- Definitional equality unfolding `Nat.greedyBhPrefix`. -/
theorem greedyBhPrefix_def (h k : ℕ) :
    greedyBhPrefix h k = (Finset.range (k + 1)).image (greedyBhSeq h) :=
  rfl

/-- The infinite greedy $B_h$-set $\{a_0(h), a_1(h), a_2(h), \dots\} \subseteq \mathbb{N}$. -/
def greedyBhSet (h : ℕ) : Set ℕ :=
  Set.range (greedyBhSeq h)

/-- Definitional equality unfolding `Nat.greedyBhSet`. -/
theorem greedyBhSet_def (h : ℕ) : greedyBhSet h = Set.range (greedyBhSeq h) :=
  rfl

private lemma image_greedyBhPrefixFn_eq (h k : ℕ) :
    Finset.univ.image (greedyBhPrefixFn h k).1 = greedyBhPrefix h k := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, greedyBhPrefix_def, Finset.mem_range]
  refine ⟨fun ⟨i, hi⟩ ↦ ⟨i.val, i.isLt, by rw [← greedyBhPrefixFn_apply, hi]⟩,
    fun ⟨m, hm, hmx⟩ ↦ ⟨⟨m, hm⟩, by rw [greedyBhPrefixFn_apply, hmx]⟩⟩

/-- At index `0`, the initial element of the greedy $B_h$-sequence is `0`. -/
@[simp, grind =]
theorem greedyBhSeq_zero (h : ℕ) : greedyBhSeq h 0 = 0 :=
  greedyBhSeq_zero_aux h

/-- The greedy $B_h$-sequence `k ↦ greedyBhSeq h k` is strictly increasing. -/
theorem strictMono_greedyBhSeq (h : ℕ) : StrictMono (greedyBhSeq h) :=
  strictMono_nat_of_lt_succ (greedyBhSeq_lt_succ h)

/-- For `1 ≤ k`, the `k`-th element `greedyBhSeq h k` of the greedy $B_h$-set is positive. -/
theorem greedyBhSeq_pos {h k : ℕ} (hk : 1 ≤ k) : 0 < greedyBhSeq h k := by
  rw [← greedyBhSeq_zero h]
  exact strictMono_greedyBhSeq h hk

/-- Every finite prefix `greedyBhPrefix h k` of the greedy $B_h$-sequence is a $B_h$-set. -/
theorem isAddSidonOfOrder_greedyBhPrefix (h k : ℕ) :
    Set.IsAddSidonOfOrder (greedyBhPrefix h k : Set ℕ) h 1 := by
  rw [← image_greedyBhPrefixFn_eq, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  exact (greedyBhPrefixFn h k).2.2.2

/-- Recursive characterization unfolding `Nat.greedyBhSeq`: `greedyBhSeq h 0 = 0`, and
`greedyBhSeq h (k + 1)` is `Nat.find` of `IsBhExt h (greedyBhPrefix h k)`. -/
theorem greedyBhSeq_def (h k : ℕ) :
    greedyBhSeq h k =
      match k with
      | 0 => 0
      | m + 1 =>
        Nat.find (exists_isBhExt_of_isAddSidonOfOrder (isAddSidonOfOrder_greedyBhPrefix h m)) := by
  cases k with
  | zero => exact greedyBhSeq_zero_aux h
  | succ m =>
    change Fin.snoc (α := fun _ ↦ ℕ) (greedyBhPrefixFn h m).1 _ (Fin.last (m + 1)) = _
    rw [Fin.snoc_last]
    have hEq : Finset.univ.image (greedyBhPrefixFn h m).1 = greedyBhPrefix h m :=
      image_greedyBhPrefixFn_eq h m
    exact Nat.find_congr' (by intro n; rw [hEq])

/-- Membership characterization for `Nat.greedyBhPrefix h k`. -/
theorem mem_greedyBhPrefix_iff {h k x : ℕ} :
    x ∈ greedyBhPrefix h k ↔ ∃ m ≤ k, greedyBhSeq h m = x := by
  simp only [greedyBhPrefix_def, Finset.mem_image, Finset.mem_range, Nat.lt_succ_iff]

/-- At `k = 0`, `Nat.greedyBhPrefix h 0` is `{0}`. -/
@[simp]
theorem greedyBhPrefix_zero (h : ℕ) : greedyBhPrefix h 0 = {0} := by
  ext x; simp [greedyBhPrefix_def]

/-- Step equation for `Nat.greedyBhPrefix`: `greedyBhPrefix h (k + 1)` inserts
`greedyBhSeq h (k + 1)` into `greedyBhPrefix h k`. -/
theorem greedyBhPrefix_succ (h k : ℕ) :
    greedyBhPrefix h (k + 1) = insert (greedyBhSeq h (k + 1)) (greedyBhPrefix h k) := by
  rw [greedyBhPrefix_def, Finset.range_add_one, Finset.image_insert, ← greedyBhPrefix_def]

/-- `0` belongs to every greedy prefix `greedyBhPrefix h k`. -/
@[simp]
theorem zero_mem_greedyBhPrefix (h k : ℕ) : 0 ∈ greedyBhPrefix h k :=
  mem_greedyBhPrefix_iff.mpr ⟨0, Nat.zero_le k, greedyBhSeq_zero h⟩

/-- Every prefix term `greedyBhSeq h m` (`m ≤ k`) belongs to `greedyBhPrefix h k`. -/
theorem greedyBhSeq_mem_greedyBhPrefix {h m k : ℕ} (hm : m ≤ k) :
    greedyBhSeq h m ∈ greedyBhPrefix h k :=
  mem_greedyBhPrefix_iff.mpr ⟨m, hm, rfl⟩

/-- `greedyBhSeq h k` is the greatest element of `greedyBhPrefix h k`. -/
theorem isGreatest_greedyBhPrefix (h k : ℕ) :
    IsGreatest (greedyBhPrefix h k : Set ℕ) (greedyBhSeq h k) := by
  refine ⟨Finset.mem_coe.mpr (greedyBhSeq_mem_greedyBhPrefix le_rfl), fun x hx ↦ ?_⟩
  obtain ⟨m, hm, rfl⟩ := mem_greedyBhPrefix_iff.mp (Finset.mem_coe.mp hx)
  exact (strictMono_greedyBhSeq h).monotone hm

/-- The infinite greedy $B_h$-set `greedyBhSet h` is a $B_h$-set. -/
theorem isAddSidonOfOrder_greedyBhSet (h : ℕ) :
    Set.IsAddSidonOfOrder (greedyBhSet h) h 1 := by
  have hcov : greedyBhSet h = ⋃ k : ℕ, (greedyBhPrefix h k : Set ℕ) := by
    ext x
    simp only [greedyBhSet_def, Set.mem_range, Set.mem_iUnion, Finset.mem_coe,
      mem_greedyBhPrefix_iff]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, k, le_rfl, hk⟩, fun ⟨_, m, _, hm⟩ ↦ ⟨m, hm⟩⟩
  rw [hcov]
  refine Set.isAddSidonOfOrder_iUnion_of_monotone (fun i j hij ↦ ?_)
    (isAddSidonOfOrder_greedyBhPrefix h)
  exact Finset.image_subset_image (Finset.range_mono (Nat.add_le_add_right hij 1))

/-- The greedy $B_h$-set `greedyBhSet h` is infinite. -/
theorem infinite_greedyBhSet (h : ℕ) : (greedyBhSet h).Infinite :=
  Set.infinite_range_of_injective (strictMono_greedyBhSeq h).injective

/-- Greedy minimality upper bound: if `greedyBhSeq h k < x` and inserting `x` into
`greedyBhPrefix h k` yields a $B_h$-set, then `greedyBhSeq h (k + 1) ≤ x`. -/
theorem greedyBhSeq_succ_le {h k x : ℕ} (hkx : greedyBhSeq h k < x)
    (hB : Set.IsAddSidonOfOrder (insert x (greedyBhPrefix h k : Set ℕ)) h 1) :
    greedyBhSeq h (k + 1) ≤ x := by
  rw [greedyBhSeq_def]
  refine Nat.find_min' _ ⟨fun a ha ↦ ?_, by omega, hB⟩
  exact ((isGreatest_greedyBhPrefix h k).2 (Finset.mem_coe.mpr ha)).trans_lt hkx

/-- Every integer strictly between `greedyBhSeq h k` and `greedyBhSeq h (k + 1)` fails to form a
$B_h$-set when adjoined to `greedyBhPrefix h k`. -/
theorem not_isAddSidonOfOrder_of_lt_greedyBhSeq_succ {h k x : ℕ}
    (hkx : greedyBhSeq h k < x) (hx : x < greedyBhSeq h (k + 1)) :
    ¬ Set.IsAddSidonOfOrder (insert x (greedyBhPrefix h k : Set ℕ)) h 1 :=
  fun hB ↦ hx.not_ge (greedyBhSeq_succ_le hkx hB)

/-- Uniqueness characterization of `greedyBhSeq h (k + 1)` as the least integer strictly greater
than `greedyBhSeq h k` whose insertion into `greedyBhPrefix h k` is a $B_h$-set. -/
theorem greedyBhSeq_succ_eq_of_min {h k x : ℕ} (hkx : greedyBhSeq h k < x)
    (hB : Set.IsAddSidonOfOrder (insert x (greedyBhPrefix h k : Set ℕ)) h 1)
    (hmin : ∀ y, greedyBhSeq h k < y → y < x →
      ¬ Set.IsAddSidonOfOrder (insert y (greedyBhPrefix h k : Set ℕ)) h 1) :
    greedyBhSeq h (k + 1) = x := by
  refine le_antisymm (greedyBhSeq_succ_le hkx hB) ?_
  by_contra! hlt
  refine hmin (greedyBhSeq h (k + 1)) (strictMono_greedyBhSeq h (Nat.lt_succ_self k)) hlt ?_
  rw [← Finset.coe_insert, ← greedyBhPrefix_succ]
  exact isAddSidonOfOrder_greedyBhPrefix h (k + 1)

private lemma not_isAddSidonOfOrder_of_pos_of_lt_of_notMem {h k y : ℕ}
    (hypos : 0 < y) (hylt : y < greedyBhSeq h k) (hymem : y ∉ greedyBhPrefix h k) :
    ¬ Set.IsAddSidonOfOrder (insert y (greedyBhPrefix h k : Set ℕ)) h 1 := by
  induction k with
  | zero => simp at hylt
  | succ m ih =>
    intro hB
    rw [greedyBhPrefix_succ, Finset.mem_insert, not_or] at hymem
    have hBm : Set.IsAddSidonOfOrder (insert y (greedyBhPrefix h m : Set ℕ)) h 1 := by
      refine hB.mono ?_
      rw [greedyBhPrefix_succ, Finset.coe_insert]
      exact Set.insert_subset_insert (Set.subset_insert _ _)
    rcases lt_trichotomy y (greedyBhSeq h m) with hlt | rfl | hgt
    · exact ih hlt hymem.2 hBm
    · exact hymem.2 (greedyBhSeq_mem_greedyBhPrefix le_rfl)
    · exact not_isAddSidonOfOrder_of_lt_greedyBhSeq_succ hgt hylt hBm

/-- Any positive integer `x ∉ greedyBhPrefix h k` whose insertion into `greedyBhPrefix h k` yields
a $B_h$-set satisfies `greedyBhSeq h (k + 1) ≤ x`. -/
theorem greedyBhSeq_succ_le_of_notMem {h k x : ℕ} (hxpos : 0 < x)
    (hxmem : x ∉ greedyBhPrefix h k)
    (hB : Set.IsAddSidonOfOrder (insert x (greedyBhPrefix h k : Set ℕ)) h 1) :
    greedyBhSeq h (k + 1) ≤ x := by
  rcases lt_trichotomy (greedyBhSeq h k) x with hgt | rfl | hlt
  · exact greedyBhSeq_succ_le hgt hB
  · exact (hxmem (greedyBhSeq_mem_greedyBhPrefix le_rfl)).elim
  · exact (not_isAddSidonOfOrder_of_pos_of_lt_of_notMem hxpos hlt hxmem hB).elim

/-- Equivalence with the positive non-member greedy rule: `greedyBhSeq h (k + 1)` is the least
positive integer `x ∉ greedyBhPrefix h k` such that `insert x (greedyBhPrefix h k)` is a
$B_h$-set. -/
theorem greedyBhSeq_succ_eq_of_min_notMem {h k x : ℕ} (hxpos : 0 < x)
    (hxmem : x ∉ greedyBhPrefix h k)
    (hB : Set.IsAddSidonOfOrder (insert x (greedyBhPrefix h k : Set ℕ)) h 1)
    (hmin : ∀ y, 0 < y → y < x → y ∉ greedyBhPrefix h k →
      ¬ Set.IsAddSidonOfOrder (insert y (greedyBhPrefix h k : Set ℕ)) h 1) :
    greedyBhSeq h (k + 1) = x := by
  refine le_antisymm (greedyBhSeq_succ_le_of_notMem hxpos hxmem hB) ?_
  by_contra! hlt
  have hypos : 0 < greedyBhSeq h (k + 1) := greedyBhSeq_pos (Nat.succ_pos k)
  have hymem : greedyBhSeq h (k + 1) ∉ greedyBhPrefix h k := fun hmem ↦
    (strictMono_greedyBhSeq h (Nat.lt_succ_self k)).not_ge
      ((isGreatest_greedyBhPrefix h k).2 (Finset.mem_coe.mpr hmem))
  refine hmin (greedyBhSeq h (k + 1)) hypos hlt hymem ?_
  rw [← Finset.coe_insert, ← greedyBhPrefix_succ]
  exact isAddSidonOfOrder_greedyBhPrefix h (k + 1)

/-! ### Initial Terms of the Greedy $B_h$-Set -/

/-- At order `h = 1`, the `k`-th element of the greedy $B_1$-sequence is `k`. -/
@[simp]
theorem greedyBhSeq_one_eq (k : ℕ) : greedyBhSeq 1 k = k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    refine greedyBhSeq_succ_eq_of_min (by omega) (Set.isAddSidonOfOrder_one le_rfl) ?_
    intro y hy1 hy2
    omega

/-- The greedy $B_1$-set is the entire set `Set.univ` of natural numbers. -/
@[simp]
theorem greedyBhSet_one : greedyBhSet 1 = Set.univ := by
  ext k
  simp [greedyBhSet_def, greedyBhSeq_one_eq]

/-- For every `1 ≤ h`, the first positive element of the greedy $B_h$-set is `1`. -/
theorem greedyBhSeq_one_value {h : ℕ} (hh : 1 ≤ h) : greedyBhSeq h 1 = 1 := by
  refine greedyBhSeq_succ_eq_of_min (by simp) ?_ (fun y hy0 hy1 ↦ by omega)
  have hmax : IsGreatest (greedyBhPrefix h 0 : Set ℕ) 0 := isGreatest_greedyBhPrefix h 0
  simpa using Finset.isAddSidonOfOrder_insert_mul_max_add_one hh hmax
    (isAddSidonOfOrder_greedyBhPrefix h 0)

/-- For every `1 ≤ h`, the second positive element of the greedy $B_h$-set is `h + 1`. -/
theorem greedyBhSeq_two_value {h : ℕ} (hh : 1 ≤ h) : greedyBhSeq h 2 = h + 1 := by
  have h1 : greedyBhSeq h 1 = 1 := greedyBhSeq_one_value hh
  have hpref1 : greedyBhPrefix h 1 = {0, 1} := by
    rw [greedyBhPrefix_succ, greedyBhPrefix_zero, h1]
    ext x; simp [or_comm]
  refine greedyBhSeq_succ_eq_of_min (by omega) ?_ ?_
  · have hmax : IsGreatest (greedyBhPrefix h 1 : Set ℕ) 1 := by
      simpa [h1] using isGreatest_greedyBhPrefix h 1
    simpa using Finset.isAddSidonOfOrder_insert_mul_max_add_one hh hmax
      (isAddSidonOfOrder_greedyBhPrefix h 1)
  · intro y hy1 hyh hBy
    rw [h1] at hy1
    rw [hpref1, ← Finset.coe_insert, Finset.isAddSidonOfOrder_one_iff_coeff] at hBy
    let B : Finset ℕ := insert y {0, 1}
    let c : ℕ → ℕ := fun x ↦ if x = y then 1 else if x = 0 then h - 1 else 0
    let d : ℕ → ℕ := fun x ↦ if x = 1 then y else if x = 0 then h - y else 0
    have hy0 : y ≠ 0 := by omega
    have hy1' : y ≠ 1 := by omega
    have hc0 : ∀ a ∉ B, c a = 0 := by
      intro a ha
      have hay : a ≠ y := fun hEq ↦ ha (by simp [B, hEq])
      have ha0 : a ≠ 0 := fun hEq ↦ ha (by simp [B, hEq])
      simp [c, hay, ha0]
    have hd0 : ∀ a ∉ B, d a = 0 := by
      intro a ha
      have ha1 : a ≠ 1 := fun hEq ↦ ha (by simp [B, hEq])
      have ha0 : a ≠ 0 := fun hEq ↦ ha (by simp [B, hEq])
      simp [d, ha1, ha0]
    have hB_sum : ∀ f : ℕ → ℕ, ∑ a ∈ B, f a = f y + f 0 + f 1 := by
      intro f
      have hy_not : y ∉ ({0, 1} : Finset ℕ) := by simp [hy0, hy1']
      rw [Finset.sum_insert hy_not, Finset.sum_pair zero_ne_one, add_assoc]
    have hcy : c y = 1 := by simp [c]
    have hc0' : c 0 = h - 1 := by simp [c, hy0.symm]
    have hc1' : c 1 = 0 := by simp [c, hy1'.symm]
    have hdy : d y = 0 := by simp [d, hy1', hy0]
    have hd0' : d 0 = h - y := by simp [d]
    have hd1' : d 1 = y := by simp [d]
    have hcsum : ∑ a ∈ B, c a = h := by
      rw [hB_sum, hcy, hc0', hc1']
      omega
    have hdsum : ∑ a ∈ B, d a = h := by
      rw [hB_sum, hdy, hd0', hd1']
      omega
    have hcdw : ∑ a ∈ B, c a • a = ∑ a ∈ B, d a • a := by
      rw [hB_sum (fun a ↦ c a • a), hB_sum (fun a ↦ d a • a)]
      simp only [smul_eq_mul, hcy, hc0', hc1', hdy, hd0', hd1']
      omega
    have heq := hBy c d hc0 hd0 hcsum hdsum hcdw y (Finset.mem_insert_self y _)
    omega

/-! ### Multiplicative Step Bound and Geometric Partial-Sum $B_h$-Sets -/

/-- For every `1 ≤ h` and `k : ℕ`, `greedyBhSeq h (k + 1) ≤ h * greedyBhSeq h k + 1`. -/
theorem greedyBhSeq_succ_le_mul_add_one {h : ℕ} (hh : 1 ≤ h) (k : ℕ) :
    greedyBhSeq h (k + 1) ≤ h * greedyBhSeq h k + 1 := by
  refine greedyBhSeq_succ_le ?_
    (Finset.isAddSidonOfOrder_insert_mul_max_add_one hh
      (isGreatest_greedyBhPrefix h k) (isAddSidonOfOrder_greedyBhPrefix h k))
  have hmul : 1 * greedyBhSeq h k ≤ h * greedyBhSeq h k := Nat.mul_le_mul_right _ hh
  omega

/-- The finite set $\{0\} \cup \{\sum_{j=0}^{i-1} h^j : 1 \le i \le k\}$ of geometric partial
sums. -/
def geomPartialSumFinset (h k : ℕ) : Finset ℕ :=
  insert 0 ((Finset.Icc 1 k).image fun i ↦ ∑ j ∈ Finset.range i, h ^ j)

/-- Definitional equality unfolding `Nat.geomPartialSumFinset`. -/
theorem geomPartialSumFinset_def (h k : ℕ) :
    geomPartialSumFinset h k =
      insert 0 ((Finset.Icc 1 k).image fun i ↦ ∑ j ∈ Finset.range i, h ^ j) :=
  rfl

/-- The infinite set $\{0\} \cup \{\sum_{j=0}^{i-1} h^j : i \ge 1\}$ of geometric partial sums. -/
def geomPartialSumSet (h : ℕ) : Set ℕ :=
  insert 0 {x : ℕ | ∃ i : ℕ, 1 ≤ i ∧ x = ∑ j ∈ Finset.range i, h ^ j}

/-- Definitional equality unfolding `Nat.geomPartialSumSet`. -/
theorem geomPartialSumSet_def (h : ℕ) :
    geomPartialSumSet h =
      insert 0 {x : ℕ | ∃ i : ℕ, 1 ≤ i ∧ x = ∑ j ∈ Finset.range i, h ^ j} :=
  rfl

private lemma mul_sum_range_pow_add_one (h k : ℕ) :
    h * (∑ j ∈ Finset.range k, h ^ j) + 1 = ∑ j ∈ Finset.range (k + 1), h ^ j := by
  rw [Finset.sum_range_succ', _root_.pow_zero, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ (_root_.pow_succ' h j).symm

private lemma geomPartialSumFinset_succ (h k : ℕ) :
    geomPartialSumFinset h (k + 1) =
      insert (∑ j ∈ Finset.range (k + 1), h ^ j) (geomPartialSumFinset h k) := by
  have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  ext x
  simp only [geomPartialSumFinset_def, hIcc, Finset.image_insert, Finset.mem_insert]
  tauto

private lemma isGreatest_geomPartialSumFinset (h k : ℕ) :
    IsGreatest (geomPartialSumFinset h k : Set ℕ) (∑ j ∈ Finset.range k, h ^ j) := by
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rcases eq_or_ne k 0 with rfl | hk
    · simp [geomPartialSumFinset_def]
    · rw [Finset.mem_coe, geomPartialSumFinset_def, Finset.mem_insert]
      exact Or.inr (Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, rfl⟩)
  · rw [Finset.mem_coe, geomPartialSumFinset_def, Finset.mem_insert] at hx
    rcases hx with rfl | hx'
    · exact Nat.zero_le _
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx'
      exact Finset.sum_le_sum_of_subset (Finset.range_mono (Finset.mem_Icc.mp hi).2)

/-- For every `1 ≤ h` and `k : ℕ`, `geomPartialSumFinset h k` is a $B_h$-set. -/
theorem isAddSidonOfOrder_geomPartialSumFinset {h : ℕ} (hh : 1 ≤ h) (k : ℕ) :
    Set.IsAddSidonOfOrder (geomPartialSumFinset h k : Set ℕ) h 1 := by
  induction k with
  | zero =>
    have h0 : (geomPartialSumFinset h 0 : Set ℕ) = {0} := by
      ext x; simp [geomPartialSumFinset_def]
    rw [h0]
    exact Set.subsingleton_singleton.isAddSidonOfOrder le_rfl
  | succ m ih =>
    rw [geomPartialSumFinset_succ, Finset.coe_insert, ← mul_sum_range_pow_add_one]
    exact Finset.isAddSidonOfOrder_insert_mul_max_add_one hh
      (isGreatest_geomPartialSumFinset h m) ih

/-- For every `1 ≤ h`, `geomPartialSumSet h` is a $B_h$-set. -/
theorem isAddSidonOfOrder_geomPartialSumSet {h : ℕ} (hh : 1 ≤ h) :
    Set.IsAddSidonOfOrder (geomPartialSumSet h) h 1 := by
  have hcov : geomPartialSumSet h = ⋃ k : ℕ, (geomPartialSumFinset h k : Set ℕ) := by
    ext x
    simp only [geomPartialSumSet_def, Set.mem_insert_iff, Set.mem_ofPred_eq, Set.mem_iUnion,
      Finset.mem_coe, geomPartialSumFinset_def, Finset.mem_insert, Finset.mem_image,
      Finset.mem_Icc]
    refine ⟨?_, ?_⟩
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨0, Or.inl rfl⟩
      · exact ⟨i, Or.inr ⟨i, ⟨hi, le_rfl⟩, rfl⟩⟩
    · rintro ⟨k, rfl | ⟨i, ⟨hi, _⟩, rfl⟩⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨i, hi, rfl⟩
  rw [hcov]
  refine Set.isAddSidonOfOrder_iUnion_of_monotone (fun i j hij ↦ ?_)
    (isAddSidonOfOrder_geomPartialSumFinset hh)
  rw [geomPartialSumFinset_def, geomPartialSumFinset_def]
  exact Finset.insert_subset_insert 0
    (Finset.image_subset_image (Finset.Icc_subset_Icc_right hij))

/-- For every `1 ≤ h`, `geomPartialSumSet h` is infinite. -/
theorem infinite_geomPartialSumSet {h : ℕ} (hh : 1 ≤ h) :
    (geomPartialSumSet h).Infinite := by
  let g : ℕ → ℕ := fun n ↦ ∑ j ∈ Finset.range (n + 1), h ^ j
  have hg_mono : StrictMono g := by
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    change ∑ j ∈ Finset.range (n + 1), h ^ j < ∑ j ∈ Finset.range (n + 2), h ^ j
    conv_rhs => rw [Finset.sum_range_succ]
    exact Nat.lt_add_of_pos_right (Nat.pow_pos hh)
  refine (Set.infinite_range_of_injective hg_mono.injective).mono ?_
  rintro _ ⟨n, rfl⟩
  exact Set.mem_insert_of_mem 0 ⟨n + 1, Nat.succ_pos n, rfl⟩

/-! ### Geometric Upper Bounds on $a_k(h)$ -/

/-- For all `1 ≤ h` and `1 ≤ k`, the `k`-th positive element of the greedy $B_h$-set satisfies
`greedyBhSeq h k ≤ ∑ i ∈ Finset.range k, h ^ i`. -/
theorem greedyBhSeq_le_sum_range_pow {h k : ℕ} (hh : 1 ≤ h) (hk : 1 ≤ k) :
    greedyBhSeq h k ≤ ∑ i ∈ Finset.range k, h ^ i := by
  induction k, hk using Nat.le_induction with
  | base => simp [greedyBhSeq_one_value hh]
  | succ m _ ih =>
    calc greedyBhSeq h (m + 1)
        ≤ h * greedyBhSeq h m + 1 := greedyBhSeq_succ_le_mul_add_one hh m
      _ ≤ h * (∑ i ∈ Finset.range m, h ^ i) + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul_left h ih) 1
      _ = ∑ i ∈ Finset.range (m + 1), h ^ i := mul_sum_range_pow_add_one h m

private lemma sum_range_pow_lt_pow_nat_aux {h : ℕ} (hh : 2 ≤ h) (m : ℕ) :
    ∑ i ∈ Finset.range (m + 2), h ^ i < h ^ (m + 1) + 2 * h ^ m := by
  induction m with
  | zero =>
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.zero_add, _root_.pow_zero, _root_.pow_one, mul_one]
    omega
  | succ n ih =>
    calc ∑ i ∈ Finset.range (n + 3), h ^ i
        = h * (∑ i ∈ Finset.range (n + 2), h ^ i) + 1 :=
          (mul_sum_range_pow_add_one h (n + 2)).symm
      _ < h * (∑ i ∈ Finset.range (n + 2), h ^ i) + h :=
          Nat.add_lt_add_left hh _
      _ = h * (∑ i ∈ Finset.range (n + 2), h ^ i + 1) := by ring
      _ ≤ h * (h ^ (n + 1) + 2 * h ^ n) := Nat.mul_le_mul_left h ih
      _ = h ^ (n + 2) + 2 * h ^ (n + 1) := by ring

/-- For all `2 ≤ h` and `2 ≤ k`, the geometric partial sum satisfies
`∑ i ∈ Finset.range k, h ^ i < h ^ (k - 1) + 2 * h ^ (k - 2)` in `ℕ`. -/
theorem sum_range_pow_lt_pow_nat {h k : ℕ} (hh : 2 ≤ h) (hk : 2 ≤ k) :
    ∑ i ∈ Finset.range k, h ^ i < h ^ (k - 1) + 2 * h ^ (k - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 2 := ⟨k - 2, by omega⟩
  simpa [show m + 2 - 1 = m + 1 by omega] using sum_range_pow_lt_pow_nat_aux hh m

/-- For all `2 ≤ h` and `1 ≤ k`, the geometric partial sum satisfies
`∑ i ∈ Finset.range k, h ^ i < h ^ (k - 1) + 2 * h ^ (k - 2)` in `ℚ` with integer exponents. -/
theorem sum_range_pow_lt_zpow_rat {h k : ℕ} (hh : 2 ≤ h) (hk : 1 ≤ k) :
    ((∑ i ∈ Finset.range k, h ^ i : ℕ) : ℚ) <
      (h : ℚ) ^ ((k : ℤ) - 1) + 2 * (h : ℚ) ^ ((k : ℤ) - 2) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simp only [Finset.sum_range_one, pow_zero, Nat.cast_one, Nat.cast_one (R := ℤ), sub_self,
      zpow_zero]
    have hhpos : (0 : ℚ) < (h : ℚ) := by positivity
    have hinv : (0 : ℚ) < 2 * (h : ℚ) ^ ((1 : ℤ) - 2) := by
      rw [show (1 : ℤ) - 2 = -1 by norm_num, zpow_neg_one]
      positivity
    linarith
  · have hk2' : 2 ≤ k := hk2
    have hnat := sum_range_pow_lt_pow_nat hh hk2'
    have he1 : (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) := by omega
    have he2 : (k : ℤ) - 2 = ((k - 2 : ℕ) : ℤ) := by omega
    rw [he1, he2, zpow_natCast, zpow_natCast]
    exact_mod_cast hnat

/-- For all `2 ≤ h` and `2 ≤ k`, `greedyBhSeq h k < h ^ (k - 1) + 2 * h ^ (k - 2)` in `ℕ`. -/
theorem greedyBhSeq_lt_pow_nat {h k : ℕ} (hh : 2 ≤ h) (hk : 2 ≤ k) :
    greedyBhSeq h k < h ^ (k - 1) + 2 * h ^ (k - 2) :=
  (greedyBhSeq_le_sum_range_pow (by omega) (by omega)).trans_lt (sum_range_pow_lt_pow_nat hh hk)

/-- For all `2 ≤ h` and `1 ≤ k`, `greedyBhSeq h k < h ^ (k - 1) + 2 * h ^ (k - 2)` in `ℚ` with
integer exponents. -/
theorem greedyBhSeq_lt_zpow_rat {h k : ℕ} (hh : 2 ≤ h) (hk : 1 ≤ k) :
    (greedyBhSeq h k : ℚ) < (h : ℚ) ^ ((k : ℤ) - 1) + 2 * (h : ℚ) ^ ((k : ℤ) - 2) := by
  have hle : (greedyBhSeq h k : ℚ) ≤ ((∑ i ∈ Finset.range k, h ^ i : ℕ) : ℚ) := by
    exact_mod_cast greedyBhSeq_le_sum_range_pow (by omega) hk
  exact hle.trans_lt (sum_range_pow_lt_zpow_rat hh hk)

/-- For all `2 ≤ h` and `1 ≤ k`, `greedyBhSeq h k < h ^ (k - 1) + 2 * h ^ (k - 2)` in `ℝ` with
integer exponents. -/
theorem greedyBhSeq_lt_zpow_real {h k : ℕ} (hh : 2 ≤ h) (hk : 1 ≤ k) :
    (greedyBhSeq h k : ℝ) < (h : ℝ) ^ ((k : ℤ) - 1) + 2 * (h : ℝ) ^ ((k : ℤ) - 2) := by
  have hrat := greedyBhSeq_lt_zpow_rat hh hk
  have hcast : ((greedyBhSeq h k : ℚ) : ℝ) <
      (((h : ℚ) ^ ((k : ℤ) - 1) + 2 * (h : ℚ) ^ ((k : ℤ) - 2) : ℚ) : ℝ) :=
    Rat.cast_lt.mpr hrat
  simpa using hcast

end Papers.arxiv_2310_14426.Nat

end
