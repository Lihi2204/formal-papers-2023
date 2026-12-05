module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Praise Adeyemo, "On The Toric Ideals of the
   Coloured Graphs of Reduced Words", arXiv:2310.17613 (v1), https://arxiv.org/abs/2310.17613.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Papers.arxiv_2310_17613.StaircaseParity
public import TauCeti.RingTheory.MvPolynomial.ToricIdeal.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Bounded Partition Identities, CSPI Toric Ideal, and Two-Binomial Subidentity Ideal

This module formalizes the first half of Section 4 of Adeyemo (`arXiv:2310.17613v1`) in Lean under
standard Lean axioms:

1. **Bounded positive integer partition identities and primitivity**: `PartitionIdentity`,
   `PartitionIdentity.IsPrimitive`, proper-sublist characterization
   `PartitionIdentity.isPrimitive_iff_no_proper_sublist`, and singleton-RHS primitivity
   `PartitionIdentity.isPrimitive_of_rhs_singleton`.
2. **Colour separation partition identity (`cspi`)**: `cspiParts`, `cspiIdentity`
   ($1 + 2 + \dots + \ell = |\mu| + |\kappa|$), distinctness of all $\ell + 2$ parts for
   $\ell \ge 5$ (`nodup_cspiParts`) and exact characterization `nodup_cspiParts_iff`,
   non-primitivity `not_isPrimitive_cspiIdentity`, and primitivity of the two canonical odd/even
   parity subidentities `cspiOddSubidentity` and `cspiEvenSubidentity`.
3. **Matrix toric ideal vs. two-binomial subidentity ideal**: comparison of the genuine
   monomial-map toric ideal `cspiToricIdeal` ($\ker(x_i \mapsto t^{a_i})$) against the displayed
   two-binomial subidentity ideal `cspiSubidentityIdeal`, proving both explicit counterexamples to
   their equality (`x_1^2 - x_2`) and the sharp algebraic properties of each ideal
   (`(R[x] / cspiToricIdeal) ≃ₐ[R] R[t]` of Krull dimension $1$ over a field vs.
   `(R[x] / cspiSubidentityIdeal) ≃ₐ[R] MvPolynomial (Fin ℓ) R` of Krull dimension $\ell$, minimal
   $2$-binomial generation, and generator total-degree product
   $\lceil \ell / 2 \rceil \cdot \lfloor \ell / 2 \rfloor$).

## Main declarations

- `Papers.«arxiv-2310.17613».PartitionIdentity`,
  `Papers.«arxiv-2310.17613».PartitionIdentity.IsPrimitive`,
  `Papers.«arxiv-2310.17613».cspiParts`,
  `Papers.«arxiv-2310.17613».cspiIdentity`,
  `Papers.«arxiv-2310.17613».nodup_cspiParts`,
  `Papers.«arxiv-2310.17613».nodup_cspiParts_iff`,
  `Papers.«arxiv-2310.17613».cspiOddSubidentity`,
  `Papers.«arxiv-2310.17613».cspiEvenSubidentity`,
  `Papers.«arxiv-2310.17613».not_isPrimitive_cspiIdentity`,
  `Papers.«arxiv-2310.17613».isPrimitive_cspiOddSubidentity`,
  `Papers.«arxiv-2310.17613».isPrimitive_cspiEvenSubidentity`,
  `Papers.«arxiv-2310.17613».cspiMatrix`,
  `Papers.«arxiv-2310.17613».cspiToricIdeal`,
  `Papers.«arxiv-2310.17613».cspiSubidentityIdeal`,
  `Papers.«arxiv-2310.17613».cspiSubidentityQuotientAlgEquiv`,
  `Papers.«arxiv-2310.17613».ringKrullDim_quotient_cspiSubidentityIdeal`,
  `Papers.«arxiv-2310.17613».cspiEvenBinomial_notMem_span_cspiOddBinomial`,
  `Papers.«arxiv-2310.17613».cspiOddBinomial_notMem_span_cspiEvenBinomial`,
  `Papers.«arxiv-2310.17613».mul_totalDegree_cspiBinomials`,
  `Papers.«arxiv-2310.17613».cspiSubidentityIdeal_ne_cspiToricIdeal`,
  `Papers.«arxiv-2310.17613».cspiToricQuotientAlgEquiv`,
  `Papers.«arxiv-2310.17613».ringKrullDim_quotient_cspiToricIdeal`.

## Source correspondence

Source file: `main.tex` (`arXiv:2310.17613v1`, Section 4,
lines 679–711):

- Eq. (4.1), primitivity, Eq. (4.2), Lemma 4.1, and parity subidentities (lines 679–700):
  `PartitionIdentity`, `PartitionIdentity.IsPrimitive`, `cspiParts`, `cspiIdentity`,
  `nodup_cspiParts`, `nodup_cspiParts_iff`, `cspiOddSubidentity`, `cspiEvenSubidentity`,
  `not_isPrimitive_cspiIdentity`, `isPrimitive_cspiOddSubidentity`,
  `isPrimitive_cspiEvenSubidentity`.
- Matrix $\mathcal{A}$, toric ideal vs. subidentity ideal, and Conjecture I / Remark 4.2
  (lines 700–711):
  `cspiMatrix`, `cspiToricIdeal`, `cspiSubidentityIdeal`, `cspiSubidentityQuotientAlgEquiv`,
  `ringKrullDim_quotient_cspiSubidentityIdeal`, `cspiEvenBinomial_notMem_span_cspiOddBinomial`,
  `cspiOddBinomial_notMem_span_cspiEvenBinomial`, `mul_totalDegree_cspiBinomials`,
  `cspiSubidentityIdeal_ne_cspiToricIdeal`, `cspiToricQuotientAlgEquiv`,
  `ringKrullDim_quotient_cspiToricIdeal`.
-/

public section

open scoped BigOperators Finset List

namespace Papers.arxiv_2310_17613

/-! ### 1. Partition Identities, Primitivity, and the Colour Separation Partition Identity -/

/-- A bounded positive integer partition identity $x_1 + \dots + x_r = y_1 + \dots + y_d$ with
parts in $\{1, \dots, n\}$ (allowing repeated parts). -/
structure PartitionIdentity (n : ℕ) where
  /-- Left-hand side part list $x_1, \dots, x_r$. -/
  lhs : List ℕ
  /-- Right-hand side part list $y_1, \dots, y_d$. -/
  rhs : List ℕ
  /-- Nonemptiness of the left-hand side ($r \ge 1$). -/
  lhs_nonempty : lhs ≠ []
  /-- Nonemptiness of the right-hand side ($d \ge 1$). -/
  rhs_nonempty : rhs ≠ []
  /-- Strict positivity of every left-hand side part. -/
  lhs_pos : ∀ x ∈ lhs, 0 < x
  /-- Upper bound $x_i \le n$ on every left-hand side part. -/
  lhs_le : ∀ x ∈ lhs, x ≤ n
  /-- Strict positivity of every right-hand side part. -/
  rhs_pos : ∀ y ∈ rhs, 0 < y
  /-- Upper bound $y_j \le n$ on every right-hand side part. -/
  rhs_le : ∀ y ∈ rhs, y ≤ n
  /-- Equality of sums $\sum_i x_i = \sum_j y_j$. -/
  sum_eq : lhs.sum = rhs.sum

/-- The ambient part bound `n` of any `PartitionIdentity n` is strictly positive. -/
theorem PartitionIdentity.bound_pos {n : ℕ} (P : PartitionIdentity n) : 0 < n := by
  rcases List.exists_mem_of_ne_nil P.lhs P.lhs_nonempty with ⟨x, hx⟩
  exact lt_of_lt_of_le (P.lhs_pos x hx) (P.lhs_le x hx)

/-- Concatenated list of all parts $x_1, \dots, x_r, y_1, \dots, y_d$ of a partition identity. -/
def PartitionIdentity.parts {n : ℕ} (P : PartitionIdentity n) : List ℕ :=
  P.lhs ++ P.rhs

/-- Definitional formula for `PartitionIdentity.parts`. -/
@[simp]
theorem PartitionIdentity.parts_def {n : ℕ} (P : PartitionIdentity n) :
    P.parts = P.lhs ++ P.rhs := by
  rfl

/-- Primitivity of a partition identity: there do not exist sublists `l' <+ P.lhs` and
`r' <+ P.rhs` with equal sum and total length $1 < m + k \le r + d - 1$. -/
def PartitionIdentity.IsPrimitive {n : ℕ} (P : PartitionIdentity n) : Prop :=
  ¬ ∃ l' r' : List ℕ,
    l' <+ P.lhs ∧ r' <+ P.rhs ∧ l'.sum = r'.sum ∧
      1 < l'.length + r'.length ∧ l'.length + r'.length + 1 ≤ P.lhs.length + P.rhs.length

/-- Definitional formula for `PartitionIdentity.IsPrimitive`. -/
theorem PartitionIdentity.isPrimitive_def {n : ℕ} (P : PartitionIdentity n) :
    P.IsPrimitive ↔
      ¬ ∃ l' r' : List ℕ,
        l' <+ P.lhs ∧ r' <+ P.rhs ∧ l'.sum = r'.sum ∧
          1 < l'.length + r'.length ∧ l'.length + r'.length + 1 ≤ P.lhs.length + P.rhs.length := by
  rfl

/-- Characterization of `PartitionIdentity.IsPrimitive`. -/
@[simp]
theorem PartitionIdentity.isPrimitive_iff {n : ℕ} {P : PartitionIdentity n} :
    P.IsPrimitive ↔
      ¬ ∃ l' r' : List ℕ,
        l' <+ P.lhs ∧ r' <+ P.rhs ∧ l'.sum = r'.sum ∧
          1 < l'.length + r'.length ∧ l'.length + r'.length + 1 ≤ P.lhs.length + P.rhs.length := by
  rfl

/-- For a list of strictly positive natural numbers, `l.sum = 0` iff `l = []`. -/
private lemma list_sum_eq_zero_iff_of_pos {l : List ℕ} (hpos : ∀ x ∈ l, 0 < x) :
    l.sum = 0 ↔ l = [] := by
  cases l with
  | nil => simp
  | cons a t =>
    have ha : 0 < a := hpos a List.mem_cons_self
    simp only [List.sum_cons, reduceCtorEq, iff_false]
    omega

/-- Monotonicity of `List.sum` under `List.Sublist` on `List ℕ`. -/
private lemma sublist_sum_le {l₁ l₂ : List ℕ} (h : l₁ <+ l₂) : l₁.sum ≤ l₂.sum := by
  induction h with
  | slnil => simp
  | cons _ _ ih => simp only [List.sum_cons]; omega
  | cons_cons _ _ ih => simp only [List.sum_cons]; omega

/-- If `l' <+ l` on a list of strictly positive natural numbers and `l'.sum = l.sum`, then
`l' = l`. -/
private lemma sublist_eq_of_sum_eq_of_pos {l' l : List ℕ} (hsub : l' <+ l)
    (hpos : ∀ x ∈ l, 0 < x) (hsum : l'.sum = l.sum) : l' = l := by
  induction hsub with
  | slnil => rfl
  | cons a hsub _ =>
    have ha : 0 < a := hpos a List.mem_cons_self
    have hle := sublist_sum_le hsub
    simp only [List.sum_cons] at hsum
    omega
  | cons_cons a _ ih =>
    simp only [List.sum_cons] at hsum
    exact congrArg (a :: ·) (ih (fun x hx ↦ hpos x (List.mem_cons_of_mem a hx)) (by omega))

/-- Equivalence between `PartitionIdentity.IsPrimitive` and the absence of nonempty proper
sublist subidentities. -/
theorem PartitionIdentity.isPrimitive_iff_no_proper_sublist {n : ℕ} (P : PartitionIdentity n) :
    P.IsPrimitive ↔
      ¬ ∃ l' r' : List ℕ,
        l' <+ P.lhs ∧ r' <+ P.rhs ∧ l' ≠ [] ∧ r' ≠ [] ∧ l'.sum = r'.sum ∧
          (l' ≠ P.lhs ∨ r' ≠ P.rhs) := by
  rw [PartitionIdentity.isPrimitive_def]
  refine not_congr ⟨fun ⟨l', r', hl', hr', hsum, hgt, hlt⟩ ↦ ?_,
    fun ⟨l', r', hl', hr', hlnil, hrnil, hsum, hproper⟩ ↦ ?_⟩
  · have hlpos : ∀ x ∈ l', 0 < x := fun x hx ↦ P.lhs_pos x (hl'.subset hx)
    have hrpos : ∀ y ∈ r', 0 < y := fun y hy ↦ P.rhs_pos y (hr'.subset hy)
    have hlnil : l' ≠ [] := by
      rintro rfl
      simp only [List.sum_nil] at hsum
      have hr0 : r' = [] := (list_sum_eq_zero_iff_of_pos hrpos).mp hsum.symm
      subst hr0
      simp at hgt
    have hrnil : r' ≠ [] := by
      rintro rfl
      simp only [List.sum_nil] at hsum
      have hl0 : l' = [] := (list_sum_eq_zero_iff_of_pos hlpos).mp hsum
      exact hlnil hl0
    have hproper : l' ≠ P.lhs ∨ r' ≠ P.rhs := by
      by_contra hnot
      push Not at hnot
      rcases hnot with ⟨rfl, rfl⟩
      omega
    exact ⟨l', r', hl', hr', hlnil, hrnil, hsum, hproper⟩
  · have hllen : 1 ≤ l'.length := List.length_pos_iff.mpr hlnil
    have hrlen : 1 ≤ r'.length := List.length_pos_iff.mpr hrnil
    have hle1 : l'.length ≤ P.lhs.length := hl'.length_le
    have hle2 : r'.length ≤ P.rhs.length := hr'.length_le
    have hstrict : l'.length + r'.length < P.lhs.length + P.rhs.length := by
      rcases hproper with hne | hne
      · have hlt1 : l'.length < P.lhs.length :=
          lt_of_le_of_ne hle1 fun heq ↦ hne (hl'.eq_of_length heq)
        omega
      · have hlt2 : r'.length < P.rhs.length :=
          lt_of_le_of_ne hle2 fun heq ↦ hne (hr'.eq_of_length heq)
        omega
    exact ⟨l', r', hl', hr', hsum, by omega, by omega⟩

/-- Any partition identity whose right-hand side is a singleton list `[s]` is primitive. -/
theorem PartitionIdentity.isPrimitive_of_rhs_singleton {n : ℕ} (P : PartitionIdentity n)
    {s : ℕ} (hrhs : P.rhs = [s]) : P.IsPrimitive := by
  rw [P.isPrimitive_iff_no_proper_sublist]
  rintro ⟨l', r', hl', hr', -, hrnil, hsum, hproper⟩
  rw [hrhs] at hr' hproper
  have hr_eq : r' = [s] := by
    rcases List.sublist_singleton.mp hr' with rfl | rfl
    · exact False.elim (hrnil rfl)
    · rfl
  subst hr_eq
  have hsum_lhs : l'.sum = P.lhs.sum := by
    have hPsum := P.sum_eq
    rw [hrhs, List.sum_singleton] at hPsum
    rw [List.sum_singleton] at hsum
    omega
  have hl_eq : l' = P.lhs := sublist_eq_of_sum_eq_of_pos hl' P.lhs_pos hsum_lhs
  rcases hproper with hne | hne
  · exact hne hl_eq
  · exact hne rfl

/-- Strict positivity of `μCard ℓ` for `1 ≤ ℓ`. -/
theorem μCard_pos {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : 0 < μCard ℓ :=
  lt_of_le_of_lt (Nat.zero_le _) (κCard_lt_μCard hℓ)

/-- Strict positivity of `κCard ℓ` for `2 ≤ ℓ`. -/
theorem κCard_pos {ℓ : ℕ} (hℓ : 2 ≤ ℓ) : 0 < κCard ℓ := by
  rcases Nat.even_or_odd ℓ with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [← two_mul, κCard_two_mul]
    have hm : 1 ≤ m := by omega
    nlinarith
  · rw [κCard_two_mul_add_one]
    have hm : 1 ≤ m := by omega
    nlinarith

/-- For every `ℓ : ℕ`, `ℓ ≤ μCard ℓ`. -/
theorem le_μCard (ℓ : ℕ) : ℓ ≤ μCard ℓ := by
  rcases Nat.even_or_odd ℓ with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [← two_mul, μCard_two_mul]
    rcases m with _ | k
    · simp
    · nlinarith
  · rw [μCard_two_mul_add_one]
    nlinarith

/-- For `5 ≤ ℓ`, `ℓ < κCard ℓ`. -/
theorem lt_κCard_of_five_le {ℓ : ℕ} (hℓ : 5 ≤ ℓ) : ℓ < κCard ℓ := by
  rcases Nat.even_or_odd ℓ with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [← two_mul, κCard_two_mul]
    have hm : 3 ≤ m := by omega
    nlinarith
  · rw [κCard_two_mul_add_one]
    have hm : 2 ≤ m := by omega
    nlinarith

/-- Sum of `(List.range ℓ).map (· + 1)` equals `triangularNumber ℓ`. -/
private lemma sum_map_range_add_one (ℓ : ℕ) :
    ((List.range ℓ).map (· + 1)).sum = triangularNumber ℓ := by
  induction ℓ with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, List.map_singleton,
      List.sum_singleton, triangularNumber_succ]

/-- The list of all $\ell + 2$ parts $1, 2, \dots, \ell, |\mu|, |\kappa|$ of the colour separation
partition identity. -/
def cspiParts (ℓ : ℕ) : List ℕ :=
  (List.range ℓ).map (· + 1) ++ [μCard ℓ, κCard ℓ]

/-- Definitional formula for `cspiParts`. -/
theorem cspiParts_def (ℓ : ℕ) :
    cspiParts ℓ = (List.range ℓ).map (· + 1) ++ [μCard ℓ, κCard ℓ] := by
  rfl

/-- Length of `cspiParts ℓ` is `ℓ + 2`. -/
@[simp]
theorem length_cspiParts (ℓ : ℕ) : (cspiParts ℓ).length = ℓ + 2 := by
  simp [cspiParts_def]

/-- The colour separation partition identity $1 + 2 + \dots + \ell = |\mu| + |\kappa|$ for
`2 ≤ ℓ`, bounded by `μCard ℓ`. -/
def cspiIdentity {ℓ : ℕ} (hℓ : 2 ≤ ℓ) : PartitionIdentity (μCard ℓ) where
  lhs := (List.range ℓ).map (· + 1)
  rhs := [μCard ℓ, κCard ℓ]
  lhs_nonempty := by
    simp only [ne_eq, List.map_eq_nil_iff, List.range_eq_nil]
    omega
  rhs_nonempty := List.cons_ne_nil _ _
  lhs_pos := by
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨a, -, rfl⟩
    omega
  lhs_le := by
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨a, ha, rfl⟩
    rw [List.mem_range] at ha
    exact le_trans (by omega : a + 1 ≤ ℓ) (le_μCard ℓ)
  rhs_pos := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact μCard_pos (by omega)
    · exact κCard_pos hℓ
  rhs_le := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact le_rfl
    · exact le_of_lt (κCard_lt_μCard (by omega))
  sum_eq := by
    rw [sum_map_range_add_one]
    simp only [List.sum_cons, List.sum_nil, add_zero]
    exact (μCard_add_κCard ℓ).symm

/-- Left-hand side of `cspiIdentity`. -/
@[simp]
theorem lhs_cspiIdentity {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (cspiIdentity hℓ).lhs = (List.range ℓ).map (· + 1) := by
  rfl

/-- Right-hand side of `cspiIdentity`. -/
@[simp]
theorem rhs_cspiIdentity {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (cspiIdentity hℓ).rhs = [μCard ℓ, κCard ℓ] := by
  rfl

/-- Concatenated parts of `cspiIdentity hℓ` equal `cspiParts ℓ`. -/
theorem parts_cspiIdentity {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (cspiIdentity hℓ).parts = cspiParts ℓ := by
  rfl

/-- For `5 ≤ ℓ`, all `ℓ + 2` parts `1, 2, ..., ℓ, μCard ℓ, κCard ℓ` of the colour separation
partition identity are pairwise distinct. -/
theorem nodup_cspiParts {ℓ : ℕ} (hℓ : 5 ≤ ℓ) : (cspiParts ℓ).Nodup := by
  rw [cspiParts_def, List.nodup_append]
  have hκ : ℓ < κCard ℓ := lt_κCard_of_five_le hℓ
  have hμ : κCard ℓ < μCard ℓ := κCard_lt_μCard (by omega)
  refine ⟨List.Nodup.map (fun a b h ↦ by omega) List.nodup_range, ?_, ?_⟩
  · simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
      List.nodup_nil, and_self, and_true]
    omega
  · intro x hx y hy
    rw [List.mem_map] at hx
    rcases hx with ⟨a, ha, rfl⟩
    rw [List.mem_range] at ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl <;> omega

/-- Sharpness characterization: `(cspiParts ℓ).Nodup` holds if and only if `5 ≤ ℓ`. -/
theorem nodup_cspiParts_iff {ℓ : ℕ} : (cspiParts ℓ).Nodup ↔ 5 ≤ ℓ := by
  refine ⟨fun h ↦ ?_, nodup_cspiParts⟩
  by_contra hlt
  have hμ0 : μCard 0 = 0 := by simpa using μCard_two_mul 0
  have hκ0 : κCard 0 = 0 := by simpa using κCard_two_mul 0
  rcases (by omega : ℓ = 0 ∨ ℓ = 1 ∨ ℓ = 2 ∨ ℓ = 3 ∨ ℓ = 4) with
    rfl | rfl | rfl | rfl | rfl
  · have h0 : cspiParts 0 = [0, 0] := by simp [cspiParts_def, hμ0, hκ0]
    rw [h0] at h; exact absurd h (by decide)
  · have h1 : cspiParts 1 = [1, 1, 0] := by simp [cspiParts_def, hμ0, hκ0]
    rw [h1] at h; exact absurd h (by decide)
  · have h2 : cspiParts 2 = [1, 2, 2, 1] := by simp [cspiParts_def, List.range_succ, hμ0, hκ0]
    rw [h2] at h; exact absurd h (by decide)
  · have h3 : cspiParts 3 = [1, 2, 3, 4, 2] := by simp [cspiParts_def, List.range_succ, hμ0, hκ0]
    rw [h3] at h; exact absurd h (by decide)
  · have h4 : cspiParts 4 = [1, 2, 3, 4, 6, 4] := by simp [cspiParts_def, List.range_succ, hμ0, hκ0]
    rw [h4] at h; exact absurd h (by decide)

/-- Ascending list of odd parts in `{1, ..., ℓ}`. -/
def oddPartsUpTo (ℓ : ℕ) : List ℕ :=
  ((List.range ℓ).map (· + 1)).filter (fun x ↦ decide (Odd x))

/-- Definitional formula for `oddPartsUpTo`. -/
theorem oddPartsUpTo_def (ℓ : ℕ) :
    oddPartsUpTo ℓ = ((List.range ℓ).map (· + 1)).filter (fun x ↦ decide (Odd x)) := by
  rfl

/-- Ascending list of even parts in `{1, ..., ℓ}`. -/
def evenPartsUpTo (ℓ : ℕ) : List ℕ :=
  ((List.range ℓ).map (· + 1)).filter (fun x ↦ decide (Even x))

/-- Definitional formula for `evenPartsUpTo`. -/
theorem evenPartsUpTo_def (ℓ : ℕ) :
    evenPartsUpTo ℓ = ((List.range ℓ).map (· + 1)).filter (fun x ↦ decide (Even x)) := by
  rfl

/-- `oddPartsUpTo ℓ` is a sublist of `(List.range ℓ).map (· + 1)`. -/
theorem oddPartsUpTo_sublist (ℓ : ℕ) :
    oddPartsUpTo ℓ <+ (List.range ℓ).map (· + 1) :=
  List.filter_sublist

/-- `evenPartsUpTo ℓ` is a sublist of `(List.range ℓ).map (· + 1)`. -/
theorem evenPartsUpTo_sublist (ℓ : ℕ) :
    evenPartsUpTo ℓ <+ (List.range ℓ).map (· + 1) :=
  List.filter_sublist

/-- Sum of `oddPartsUpTo ℓ` equals `μCard ℓ` when `Odd ℓ` and `κCard ℓ` when `Even ℓ`. -/
theorem sum_oddPartsUpTo (ℓ : ℕ) :
    (oddPartsUpTo ℓ).sum = if Odd ℓ then μCard ℓ else κCard ℓ := by
  let L := ((List.range ℓ).map (· + 1)).filter (fun x ↦ decide (Odd x))
  have hnodup : L.Nodup :=
    (List.Nodup.map (fun a b h ↦ by omega) List.nodup_range).filter _
  have hsum : L.sum = ∑ x ∈ L.toFinset, x := by
    simpa using (List.sum_toFinset id hnodup).symm
  rw [oddPartsUpTo_def, show ((List.range ℓ).map (· + 1)).filter _ = L from rfl, hsum]
  have hfin : L.toFinset = (Finset.Icc 1 ℓ).filter Odd := by
    ext x
    simp only [L, List.mem_toFinset, List.mem_filter, List.mem_map, List.mem_range,
      decide_eq_true_eq, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hodd⟩
      exact ⟨⟨by omega, by omega⟩, hodd⟩
    · rintro ⟨⟨h1, h2⟩, hodd⟩
      exact ⟨⟨x - 1, by omega, by omega⟩, hodd⟩
  rw [hfin]
  split_ifs with hodd
  · exact (μCard_odd_eq_sum hodd).symm
  · have heven : Even ℓ := Nat.not_odd_iff_even.mp hodd
    rw [κCard_even_eq_sum heven]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext x
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨fun ⟨⟨h1, h2⟩, hx⟩ ↦ ⟨⟨h1, ?_⟩, hx⟩, fun ⟨⟨h1, h2⟩, hx⟩ ↦ ⟨⟨h1, by omega⟩, hx⟩⟩
    have hne : x ≠ ℓ := fun heq ↦ hodd (heq ▸ hx)
    omega

/-- Sum of `evenPartsUpTo ℓ` equals `κCard ℓ` when `Odd ℓ` and `μCard ℓ` when `Even ℓ`. -/
theorem sum_evenPartsUpTo (ℓ : ℕ) :
    (evenPartsUpTo ℓ).sum = if Odd ℓ then κCard ℓ else μCard ℓ := by
  let L := ((List.range ℓ).map (· + 1)).filter (fun x ↦ decide (Even x))
  have hnodup : L.Nodup :=
    (List.Nodup.map (fun a b h ↦ by omega) List.nodup_range).filter _
  have hsum : L.sum = ∑ x ∈ L.toFinset, x := by
    simpa using (List.sum_toFinset id hnodup).symm
  rw [evenPartsUpTo_def, show ((List.range ℓ).map (· + 1)).filter _ = L from rfl, hsum]
  have hfin : L.toFinset = (Finset.Icc 1 ℓ).filter Even := by
    ext x
    simp only [L, List.mem_toFinset, List.mem_filter, List.mem_map, List.mem_range,
      decide_eq_true_eq, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hev⟩
      exact ⟨⟨by omega, by omega⟩, hev⟩
    · rintro ⟨⟨h1, h2⟩, hev⟩
      exact ⟨⟨x - 1, by omega, by omega⟩, hev⟩
  rw [hfin]
  split_ifs with hodd
  · rw [κCard_odd_eq_sum hodd]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext x
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨fun ⟨⟨h1, h2⟩, hx⟩ ↦ ⟨⟨h1, ?_⟩, hx⟩, fun ⟨⟨h1, h2⟩, hx⟩ ↦ ⟨⟨h1, by omega⟩, hx⟩⟩
    have hne : x ≠ ℓ := fun heq ↦ (Nat.not_even_iff_odd.mpr hodd) (heq ▸ hx)
    omega
  · have heven : Even ℓ := Nat.not_odd_iff_even.mp hodd
    exact (μCard_even_eq_sum heven).symm

/-- The odd-parts proper subidentity of `cspiIdentity`:
$1 + 3 + \dots = |\mu|$ when $\ell$ is odd and $1 + 3 + \dots = |\kappa|$ when $\ell$ is even. -/
def cspiOddSubidentity {ℓ : ℕ} (hℓ : 2 ≤ ℓ) : PartitionIdentity (μCard ℓ) where
  lhs := oddPartsUpTo ℓ
  rhs := [if Odd ℓ then μCard ℓ else κCard ℓ]
  lhs_nonempty := by
    intro hnil
    have hmem : 1 ∈ oddPartsUpTo ℓ := by
      rw [oddPartsUpTo_def, List.mem_filter, List.mem_map]
      exact ⟨⟨0, List.mem_range.mpr (by omega), rfl⟩, decide_eq_true ⟨0, rfl⟩⟩
    rw [hnil] at hmem
    exact List.not_mem_nil hmem
  rhs_nonempty := List.cons_ne_nil _ _
  lhs_pos := fun x hx ↦ (cspiIdentity hℓ).lhs_pos x ((oddPartsUpTo_sublist ℓ).subset hx)
  lhs_le := fun x hx ↦ (cspiIdentity hℓ).lhs_le x ((oddPartsUpTo_sublist ℓ).subset hx)
  rhs_pos := by
    intro y hy
    rw [List.mem_singleton] at hy
    subst hy
    split_ifs
    · exact μCard_pos (by omega)
    · exact κCard_pos hℓ
  rhs_le := by
    intro y hy
    rw [List.mem_singleton] at hy
    subst hy
    split_ifs
    · exact le_rfl
    · exact le_of_lt (κCard_lt_μCard (by omega))
  sum_eq := by
    rw [List.sum_singleton]
    exact sum_oddPartsUpTo ℓ

/-- Left-hand side of `cspiOddSubidentity`. -/
@[simp]
theorem lhs_cspiOddSubidentity {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (cspiOddSubidentity hℓ).lhs = oddPartsUpTo ℓ := by
  rfl

/-- Right-hand side of `cspiOddSubidentity`. -/
@[simp]
theorem rhs_cspiOddSubidentity {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (cspiOddSubidentity hℓ).rhs = [if Odd ℓ then μCard ℓ else κCard ℓ] := by
  rfl

/-- The even-parts proper subidentity of `cspiIdentity`:
$2 + 4 + \dots = |\kappa|$ when $\ell$ is odd and $2 + 4 + \dots = |\mu|$ when $\ell$ is even. -/
def cspiEvenSubidentity {ℓ : ℕ} (hℓ : 2 ≤ ℓ) : PartitionIdentity (μCard ℓ) where
  lhs := evenPartsUpTo ℓ
  rhs := [if Odd ℓ then κCard ℓ else μCard ℓ]
  lhs_nonempty := by
    intro hnil
    have hmem : 2 ∈ evenPartsUpTo ℓ := by
      rw [evenPartsUpTo_def, List.mem_filter, List.mem_map]
      exact ⟨⟨1, List.mem_range.mpr (by omega), rfl⟩, decide_eq_true ⟨1, rfl⟩⟩
    rw [hnil] at hmem
    exact List.not_mem_nil hmem
  rhs_nonempty := List.cons_ne_nil _ _
  lhs_pos := fun x hx ↦ (cspiIdentity hℓ).lhs_pos x ((evenPartsUpTo_sublist ℓ).subset hx)
  lhs_le := fun x hx ↦ (cspiIdentity hℓ).lhs_le x ((evenPartsUpTo_sublist ℓ).subset hx)
  rhs_pos := by
    intro y hy
    rw [List.mem_singleton] at hy
    subst hy
    split_ifs
    · exact κCard_pos hℓ
    · exact μCard_pos (by omega)
  rhs_le := by
    intro y hy
    rw [List.mem_singleton] at hy
    subst hy
    split_ifs
    · exact le_of_lt (κCard_lt_μCard (by omega))
    · exact le_rfl
  sum_eq := by
    rw [List.sum_singleton]
    exact sum_evenPartsUpTo ℓ

/-- Left-hand side of `cspiEvenSubidentity`. -/
@[simp]
theorem lhs_cspiEvenSubidentity {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (cspiEvenSubidentity hℓ).lhs = evenPartsUpTo ℓ := by
  rfl

/-- Right-hand side of `cspiEvenSubidentity`. -/
@[simp]
theorem rhs_cspiEvenSubidentity {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (cspiEvenSubidentity hℓ).rhs = [if Odd ℓ then κCard ℓ else μCard ℓ] := by
  rfl

/-- Primitivity of the odd-parts subidentity `cspiOddSubidentity`. -/
theorem isPrimitive_cspiOddSubidentity {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (cspiOddSubidentity hℓ).IsPrimitive :=
  (cspiOddSubidentity hℓ).isPrimitive_of_rhs_singleton rfl

/-- Primitivity of the even-parts subidentity `cspiEvenSubidentity`. -/
theorem isPrimitive_cspiEvenSubidentity {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (cspiEvenSubidentity hℓ).IsPrimitive :=
  (cspiEvenSubidentity hℓ).isPrimitive_of_rhs_singleton rfl

/-- Both `cspiOddSubidentity` and `cspiEvenSubidentity` are sublist subidentities of
`cspiIdentity`. -/
theorem sublists_cspiSubidentities {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    ((cspiOddSubidentity hℓ).lhs <+ (cspiIdentity hℓ).lhs ∧
      (cspiOddSubidentity hℓ).rhs <+ (cspiIdentity hℓ).rhs) ∧
    ((cspiEvenSubidentity hℓ).lhs <+ (cspiIdentity hℓ).lhs ∧
      (cspiEvenSubidentity hℓ).rhs <+ (cspiIdentity hℓ).rhs) := by
  refine ⟨⟨oddPartsUpTo_sublist ℓ, ?_⟩, ⟨evenPartsUpTo_sublist ℓ, ?_⟩⟩ <;>
    (simp only [rhs_cspiOddSubidentity, rhs_cspiEvenSubidentity, rhs_cspiIdentity];
     split_ifs <;> simp)

/-- The colour separation partition identity `cspiIdentity` is not primitive for any `2 ≤ ℓ`. -/
theorem not_isPrimitive_cspiIdentity {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    ¬ (cspiIdentity hℓ).IsPrimitive := by
  rw [(cspiIdentity hℓ).isPrimitive_iff_no_proper_sublist]
  push Not
  refine ⟨(cspiOddSubidentity hℓ).lhs, (cspiOddSubidentity hℓ).rhs,
    (sublists_cspiSubidentities hℓ).1.1, (sublists_cspiSubidentities hℓ).1.2,
    (cspiOddSubidentity hℓ).lhs_nonempty, (cspiOddSubidentity hℓ).rhs_nonempty,
    (cspiOddSubidentity hℓ).sum_eq, Or.inr ?_⟩
  intro heq
  have hlen := congrArg List.length heq
  simp at hlen



/-! ### 2. Matrix Toric Ideal, Subidentity Binomial Ideal, and Graver Basis -/

/-- Embedding of part index `j : Fin ℓ` (representing weight `j + 1`) into `Fin (ℓ + 2)`. -/
def cspiPartIdx (ℓ : ℕ) (j : Fin ℓ) : Fin (ℓ + 2) :=
  ⟨j.1, by omega⟩

/-- Definitional formula for `cspiPartIdx`. -/
@[simp]
theorem val_cspiPartIdx (ℓ : ℕ) (j : Fin ℓ) : (cspiPartIdx ℓ j).1 = j.1 := by
  rfl

/-- Injectivity of `cspiPartIdx ℓ`. -/
theorem cspiPartIdx_injective (ℓ : ℕ) : Function.Injective (cspiPartIdx ℓ) := by
  intro j₁ j₂ h
  ext
  simpa using congrArg Fin.val h

/-- Penultimate column index `⟨ℓ, _⟩` corresponding to `μCard ℓ`. -/
def cspiMuIdx (ℓ : ℕ) : Fin (ℓ + 2) :=
  ⟨ℓ, by omega⟩

/-- Definitional formula for `cspiMuIdx`. -/
@[simp]
theorem val_cspiMuIdx (ℓ : ℕ) : (cspiMuIdx ℓ).1 = ℓ := by
  rfl

/-- Final column index `⟨ℓ + 1, _⟩` corresponding to `κCard ℓ`. -/
def cspiKappaIdx (ℓ : ℕ) : Fin (ℓ + 2) :=
  ⟨ℓ + 1, by omega⟩

/-- Definitional formula for `cspiKappaIdx`. -/
@[simp]
theorem val_cspiKappaIdx (ℓ : ℕ) : (cspiKappaIdx ℓ).1 = ℓ + 1 := by
  rfl

/-- Column weights $(1, 2, \dots, \ell, |\mu|, |\kappa|)$ on `Fin (ℓ + 2)`. -/
def cspiWeight (ℓ : ℕ) (i : Fin (ℓ + 2)) : ℕ :=
  if i.1 < ℓ then i.1 + 1 else if i.1 = ℓ then μCard ℓ else κCard ℓ

/-- Definitional formula for `cspiWeight`. -/
theorem cspiWeight_def (ℓ : ℕ) (i : Fin (ℓ + 2)) :
    cspiWeight ℓ i = if i.1 < ℓ then i.1 + 1 else if i.1 = ℓ then μCard ℓ else κCard ℓ := by
  rfl

/-- Weight at `cspiPartIdx ℓ j` equals `j + 1`. -/
@[simp]
theorem cspiWeight_cspiPartIdx (ℓ : ℕ) (j : Fin ℓ) :
    cspiWeight ℓ (cspiPartIdx ℓ j) = j.1 + 1 := by
  rw [cspiWeight_def, val_cspiPartIdx, ite_eq_left_iff.mpr fun h ↦ absurd j.2 h]

/-- Weight at `cspiMuIdx ℓ` equals `μCard ℓ`. -/
@[simp]
theorem cspiWeight_cspiMuIdx (ℓ : ℕ) :
    cspiWeight ℓ (cspiMuIdx ℓ) = μCard ℓ := by
  rw [cspiWeight_def, val_cspiMuIdx]
  simp

/-- Weight at `cspiKappaIdx ℓ` equals `κCard ℓ`. -/
@[simp]
theorem cspiWeight_cspiKappaIdx (ℓ : ℕ) :
    cspiWeight ℓ (cspiKappaIdx ℓ) = κCard ℓ := by
  rw [cspiWeight_def, val_cspiKappaIdx]
  split_ifs <;> omega

/-- The $1 \times (\ell + 2)$ integer matrix
$\mathcal{A} = (1\ 2\ \dots\ \ell\ |\mu|\ |\kappa|)$. -/
def cspiMatrix (ℓ : ℕ) : Matrix (Fin 1) (Fin (ℓ + 2)) ℤ :=
  Matrix.of fun _ i ↦ (cspiWeight ℓ i : ℤ)

/-- Entry formula for `cspiMatrix`. -/
@[simp]
theorem cspiMatrix_apply (ℓ : ℕ) (r : Fin 1) (i : Fin (ℓ + 2)) :
    cspiMatrix ℓ r i = (cspiWeight ℓ i : ℤ) := by
  rfl

/-- Monomial-map toric ideal $\mathcal{I}_{\mathcal{A}} = \ker(x_i \mapsto t^{a_i})$ associated
with the weight vector `cspiWeight ℓ`. -/
noncomputable def cspiToricIdeal (R : Type*) [CommRing R] (ℓ : ℕ) :
    Ideal (MvPolynomial (Fin (ℓ + 2)) R) :=
  TauCeti.toricIdeal R (cspiWeight ℓ)

/-- `cspiToricIdeal R ℓ` equals the kernel of the univariate monomial homomorphism
$x_i \mapsto t^{\mathrm{cspiWeight}\,\ell\,i}$. -/
theorem cspiToricIdeal_eq_ker_aeval (R : Type*) [CommRing R] (ℓ : ℕ) :
    cspiToricIdeal R ℓ =
      RingHom.ker (MvPolynomial.aeval
        fun i : Fin (ℓ + 2) ↦ (Polynomial.X : Polynomial R) ^ cspiWeight ℓ i) := by
  ext p
  rw [cspiToricIdeal, TauCeti.mem_toricIdeal_iff, RingHom.mem_ker]
  have hfun :
      (fun i : Fin (ℓ + 2) ↦ (Polynomial.X : Polynomial R) ^ cspiWeight ℓ i) =
      fun i : Fin (ℓ + 2) ↦ AddMonoidAlgebra.single (cspiWeight ℓ i) (1 : R) := by
    funext i
    induction cspiWeight ℓ i with
    | zero =>
      rw [pow_zero]
      rfl
    | succ n ih =>
      rw [pow_succ, ih]
      change AddMonoidAlgebra.single n (1 : R) * AddMonoidAlgebra.single 1 (1 : R) =
        AddMonoidAlgebra.single (n + 1) (1 : R)
      rw [AddMonoidAlgebra.single_mul_single, mul_one]
  rw [hfun]

/-- Odd-part parity-subidentity binomial
$(\prod_{j+1\text{ odd}} x_{j+1}) - x_{|\mu|}$ (for odd $\ell$) or
$(\prod_{j+1\text{ odd}} x_{j+1}) - x_{|\kappa|}$ (for even $\ell$). -/
noncomputable def cspiOddBinomial (R : Type*) [CommRing R] (ℓ : ℕ) :
    MvPolynomial (Fin (ℓ + 2)) R :=
  (∏ j ∈ Finset.univ.filter (fun j : Fin ℓ ↦ Odd (j.1 + 1)),
    MvPolynomial.X (cspiPartIdx ℓ j)) -
    MvPolynomial.X (if Odd ℓ then cspiMuIdx ℓ else cspiKappaIdx ℓ)

/-- Even-part parity-subidentity binomial
$(\prod_{j+1\text{ even}} x_{j+1}) - x_{|\kappa|}$ (for odd $\ell$) or
$(\prod_{j+1\text{ even}} x_{j+1}) - x_{|\mu|}$ (for even $\ell$). -/
noncomputable def cspiEvenBinomial (R : Type*) [CommRing R] (ℓ : ℕ) :
    MvPolynomial (Fin (ℓ + 2)) R :=
  (∏ j ∈ Finset.univ.filter (fun j : Fin ℓ ↦ Even (j.1 + 1)),
    MvPolynomial.X (cspiPartIdx ℓ j)) -
    MvPolynomial.X (if Odd ℓ then cspiKappaIdx ℓ else cspiMuIdx ℓ)

/-- The two-binomial subidentity ideal generated by `cspiOddBinomial R ℓ` and
`cspiEvenBinomial R ℓ`. -/
noncomputable def cspiSubidentityIdeal (R : Type*) [CommRing R] (ℓ : ℕ) :
    Ideal (MvPolynomial (Fin (ℓ + 2)) R) :=
  Ideal.span {cspiOddBinomial R ℓ, cspiEvenBinomial R ℓ}

/-- Sum of `j.1 + 1` over `j : Fin ℓ` with `Odd (j.1 + 1)`. -/
theorem sum_fin_odd_eq (ℓ : ℕ) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin ℓ ↦ Odd (j.1 + 1)), (j.1 + 1) =
      if Odd ℓ then μCard ℓ else κCard ℓ := by
  rw [← sum_oddPartsUpTo]
  let L := ((List.range ℓ).map (· + 1)).filter (fun x ↦ decide (Odd x))
  have hnodup : L.Nodup :=
    (List.Nodup.map (fun a b h ↦ by omega) List.nodup_range).filter _
  have hsum : L.sum = ∑ x ∈ L.toFinset, x := by
    simpa using (List.sum_toFinset id hnodup).symm
  rw [oddPartsUpTo_def, show ((List.range ℓ).map (· + 1)).filter _ = L from rfl, hsum]
  refine Finset.sum_nbij (fun j : Fin ℓ ↦ j.1 + 1) (fun j hj ↦ ?_) (fun j₁ _ j₂ _ h ↦ ?_)
    (fun x hx ↦ ?_) (fun _ _ ↦ rfl)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp only [L, List.mem_toFinset, List.mem_filter, List.mem_map, List.mem_range,
      decide_eq_true_eq]
    exact ⟨⟨j.1, j.2, rfl⟩, hj⟩
  · ext; dsimp only at h; omega
  · simp only [Finset.mem_coe, L, List.mem_toFinset, List.mem_filter, List.mem_map,
      List.mem_range, decide_eq_true_eq] at hx
    rcases hx with ⟨⟨a, ha, rfl⟩, hodd⟩
    exact ⟨⟨a, ha⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hodd⟩), rfl⟩

/-- Sum of `j.1 + 1` over `j : Fin ℓ` with `Even (j.1 + 1)`. -/
theorem sum_fin_even_eq (ℓ : ℕ) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin ℓ ↦ Even (j.1 + 1)), (j.1 + 1) =
      if Odd ℓ then κCard ℓ else μCard ℓ := by
  rw [← sum_evenPartsUpTo]
  let L := ((List.range ℓ).map (· + 1)).filter (fun x ↦ decide (Even x))
  have hnodup : L.Nodup :=
    (List.Nodup.map (fun a b h ↦ by omega) List.nodup_range).filter _
  have hsum : L.sum = ∑ x ∈ L.toFinset, x := by
    simpa using (List.sum_toFinset id hnodup).symm
  rw [evenPartsUpTo_def, show ((List.range ℓ).map (· + 1)).filter _ = L from rfl, hsum]
  refine Finset.sum_nbij (fun j : Fin ℓ ↦ j.1 + 1) (fun j hj ↦ ?_) (fun j₁ _ j₂ _ h ↦ ?_)
    (fun x hx ↦ ?_) (fun _ _ ↦ rfl)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp only [L, List.mem_toFinset, List.mem_filter, List.mem_map, List.mem_range,
      decide_eq_true_eq]
    exact ⟨⟨j.1, j.2, rfl⟩, hj⟩
  · ext; dsimp only at h; omega
  · simp only [Finset.mem_coe, L, List.mem_toFinset, List.mem_filter, List.mem_map,
      List.mem_range, decide_eq_true_eq] at hx
    rcases hx with ⟨⟨a, ha, rfl⟩, hev⟩
    exact ⟨⟨a, ha⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hev⟩), rfl⟩

/-- Both parity-subidentity binomials lie in the toric ideal `cspiToricIdeal R ℓ`. -/
theorem cspiSubidentityIdeal_le_cspiToricIdeal (R : Type*) [CommRing R] (ℓ : ℕ) :
    cspiSubidentityIdeal R ℓ ≤ cspiToricIdeal R ℓ := by
  rw [cspiSubidentityIdeal, cspiToricIdeal_eq_ker_aeval, Ideal.span_le]
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rw [SetLike.mem_coe, RingHom.mem_ker]
  rcases hp with rfl | rfl
  · rw [cspiOddBinomial, map_sub, map_prod]
    simp only [MvPolynomial.aeval_X, cspiWeight_cspiPartIdx]
    rw [Finset.prod_pow_eq_pow_sum, sum_fin_odd_eq]
    split_ifs <;> simp
  · rw [cspiEvenBinomial, map_sub, map_prod]
    simp only [MvPolynomial.aeval_X, cspiWeight_cspiPartIdx]
    rw [Finset.prod_pow_eq_pow_sum, sum_fin_even_eq]
    split_ifs <;> simp

/-- Elimination algebra homomorphism `MvPolynomial (Fin (ℓ + 2)) R →ₐ[R] MvPolynomial (Fin ℓ) R`
substituting the parity monomials for `x_{|μ|}` and `x_{|κ|}`. -/
private noncomputable def cspiElimHom (R : Type*) [CommRing R] (ℓ : ℕ) :
    MvPolynomial (Fin (ℓ + 2)) R →ₐ[R] MvPolynomial (Fin ℓ) R :=
  MvPolynomial.aeval fun i : Fin (ℓ + 2) ↦
    if hi : i.1 < ℓ then MvPolynomial.X ⟨i.1, hi⟩
    else if i.1 = ℓ then
      if Odd ℓ then ∏ j ∈ Finset.univ.filter (fun j : Fin ℓ ↦ Odd (j.1 + 1)), MvPolynomial.X j
      else ∏ j ∈ Finset.univ.filter (fun j : Fin ℓ ↦ Even (j.1 + 1)), MvPolynomial.X j
    else
      if Odd ℓ then ∏ j ∈ Finset.univ.filter (fun j : Fin ℓ ↦ Even (j.1 + 1)), MvPolynomial.X j
      else ∏ j ∈ Finset.univ.filter (fun j : Fin ℓ ↦ Odd (j.1 + 1)), MvPolynomial.X j

/-- Explicit `R`-algebra isomorphism
`(MvPolynomial (Fin (ℓ + 2)) R ⧸ cspiSubidentityIdeal R ℓ) ≃ₐ[R] MvPolynomial (Fin ℓ) R`. -/
noncomputable def cspiSubidentityQuotientAlgEquiv (R : Type*) [CommRing R] (ℓ : ℕ) :
    (MvPolynomial (Fin (ℓ + 2)) R ⧸ cspiSubidentityIdeal R ℓ) ≃ₐ[R] MvPolynomial (Fin ℓ) R := by
  refine AlgEquiv.ofAlgHom
    (Ideal.Quotient.liftₐ (cspiSubidentityIdeal R ℓ) (cspiElimHom R ℓ) ?_)
    (MvPolynomial.aeval fun j : Fin ℓ ↦
      Ideal.Quotient.mk (cspiSubidentityIdeal R ℓ) (MvPolynomial.X (cspiPartIdx ℓ j)))
    ?_ ?_
  · have hle : cspiSubidentityIdeal R ℓ ≤ RingHom.ker (cspiElimHom R ℓ) := by
      rw [cspiSubidentityIdeal, Ideal.span_le]
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rw [SetLike.mem_coe, RingHom.mem_ker]
      rcases hp with rfl | rfl
      · rw [cspiOddBinomial, map_sub, map_prod]
        have hprod :
            (∏ x ∈ Finset.univ.filter (fun x : Fin ℓ ↦ Odd (x.1 + 1)),
              cspiElimHom R ℓ (MvPolynomial.X (cspiPartIdx ℓ x))) =
            ∏ j ∈ Finset.univ.filter (fun j : Fin ℓ ↦ Odd (j.1 + 1)), MvPolynomial.X j :=
          Finset.prod_congr rfl fun j _ ↦ by simp [cspiElimHom]
        rw [hprod]
        split_ifs with hodd <;> simp [cspiElimHom, hodd]
      · rw [cspiEvenBinomial, map_sub, map_prod]
        have hprod :
            (∏ x ∈ Finset.univ.filter (fun x : Fin ℓ ↦ Even (x.1 + 1)),
              cspiElimHom R ℓ (MvPolynomial.X (cspiPartIdx ℓ x))) =
            ∏ j ∈ Finset.univ.filter (fun j : Fin ℓ ↦ Even (j.1 + 1)), MvPolynomial.X j :=
          Finset.prod_congr rfl fun j _ ↦ by simp [cspiElimHom]
        rw [hprod]
        split_ifs with hodd <;> simp [cspiElimHom, hodd]
    exact fun _ ha ↦ hle ha
  · refine MvPolynomial.algHom_ext fun j ↦ ?_
    simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X]
    change cspiElimHom R ℓ (MvPolynomial.X (cspiPartIdx ℓ j)) = MvPolynomial.X j
    simp [cspiElimHom]
  · refine Ideal.Quotient.algHom_ext R (MvPolynomial.algHom_ext fun i ↦ ?_)
    simp only [AlgHom.comp_apply, AlgHom.id_apply, Ideal.Quotient.mkₐ_eq_mk]
    change (MvPolynomial.aeval fun j : Fin ℓ ↦
        Ideal.Quotient.mk (cspiSubidentityIdeal R ℓ) (MvPolynomial.X (cspiPartIdx ℓ j)))
      (cspiElimHom R ℓ (MvPolynomial.X i)) =
      Ideal.Quotient.mk (cspiSubidentityIdeal R ℓ) (MvPolynomial.X i)
    by_cases hi : i.1 < ℓ
    · have hi_eq : cspiPartIdx ℓ ⟨i.1, hi⟩ = i := by ext; rfl
      simp [cspiElimHom, hi, hi_eq]
    · have hodd_mem :
          Ideal.Quotient.mk (cspiSubidentityIdeal R ℓ)
            (∏ j ∈ Finset.univ.filter (fun j : Fin ℓ ↦ Odd (j.1 + 1)),
              MvPolynomial.X (cspiPartIdx ℓ j)) =
          Ideal.Quotient.mk (cspiSubidentityIdeal R ℓ)
            (MvPolynomial.X (if Odd ℓ then cspiMuIdx ℓ else cspiKappaIdx ℓ)) := by
        rw [Ideal.Quotient.eq]
        exact Ideal.subset_span (Set.mem_insert _ _)
      have heven_mem :
          Ideal.Quotient.mk (cspiSubidentityIdeal R ℓ)
            (∏ j ∈ Finset.univ.filter (fun j : Fin ℓ ↦ Even (j.1 + 1)),
              MvPolynomial.X (cspiPartIdx ℓ j)) =
          Ideal.Quotient.mk (cspiSubidentityIdeal R ℓ)
            (MvPolynomial.X (if Odd ℓ then cspiKappaIdx ℓ else cspiMuIdx ℓ)) := by
        rw [Ideal.Quotient.eq]
        exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
      by_cases hiℓ : i.1 = ℓ
      · have hi_mu : i = cspiMuIdx ℓ := by ext; exact hiℓ
        subst hi_mu
        simp only [cspiElimHom, MvPolynomial.aeval_X, cspiMuIdx, lt_irrefl, dite_false, ite_true]
        split_ifs with hodd
        · simpa [map_prod, hodd, cspiMuIdx] using hodd_mem
        · simpa [map_prod, hodd, cspiMuIdx] using heven_mem
      · have hi_kap : i = cspiKappaIdx ℓ := by ext; change i.1 = ℓ + 1; omega
        subst hi_kap
        have h1 : ¬ (ℓ + 1 < ℓ) := by omega
        have h2 : ¬ (ℓ + 1 = ℓ) := by omega
        simp only [cspiElimHom, MvPolynomial.aeval_X, cspiKappaIdx, h1, h2, dite_false, ite_false]
        split_ifs with hodd
        · simpa [map_prod, hodd, cspiKappaIdx] using heven_mem
        · simpa [map_prod, hodd, cspiKappaIdx] using hodd_mem
/-- Action of `cspiSubidentityQuotientAlgEquiv` on the first `ℓ` coordinate variables. -/
@[simp]
theorem cspiSubidentityQuotientAlgEquiv_mk_part (R : Type*) [CommRing R] (ℓ : ℕ) (j : Fin ℓ) :
    cspiSubidentityQuotientAlgEquiv R ℓ
      (Ideal.Quotient.mk (cspiSubidentityIdeal R ℓ) (MvPolynomial.X (cspiPartIdx ℓ j))) =
      MvPolynomial.X j := by
  change cspiElimHom R ℓ (MvPolynomial.X (cspiPartIdx ℓ j)) = MvPolynomial.X j
  simp [cspiElimHom]
/-- Over any field `K`, the quotient by `cspiSubidentityIdeal K ℓ` has Krull dimension `ℓ`. -/
theorem ringKrullDim_quotient_cspiSubidentityIdeal (K : Type*) [Field K] (ℓ : ℕ) :
    ringKrullDim (MvPolynomial (Fin (ℓ + 2)) K ⧸ cspiSubidentityIdeal K ℓ) = ℓ := by
  rw [ringKrullDim_eq_of_ringEquiv (cspiSubidentityQuotientAlgEquiv K ℓ).toRingEquiv,
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Evaluation witness separating `cspiOddBinomial` and `cspiEvenBinomial`. -/
private lemma cspiBinomials_eval_witness (R : Type*) [CommRing R] (ℓ : ℕ) (b : Bool) :
    ∃ v : Fin (ℓ + 2) → R,
      MvPolynomial.eval v (if b then cspiOddBinomial R ℓ else cspiEvenBinomial R ℓ) = 0 ∧
      MvPolynomial.eval v (if b then cspiEvenBinomial R ℓ else cspiOddBinomial R ℓ) = -1 := by
  let idxOdd : Fin (ℓ + 2) := if Odd ℓ then cspiMuIdx ℓ else cspiKappaIdx ℓ
  let idxEven : Fin (ℓ + 2) := if Odd ℓ then cspiKappaIdx ℓ else cspiMuIdx ℓ
  let valOdd : R :=
    (∏ _j ∈ Finset.univ.filter (fun j : Fin ℓ ↦ Odd (j.1 + 1)), (0 : R)) + if b then 0 else 1
  let valEven : R :=
    (∏ _j ∈ Finset.univ.filter (fun j : Fin ℓ ↦ Even (j.1 + 1)), (0 : R)) + if b then 1 else 0
  let v : Fin (ℓ + 2) → R := fun i ↦
    if i = idxOdd then valOdd else if i = idxEven then valEven else 0
  have hne_idx : idxOdd ≠ idxEven := by
    intro heq; have hv := congrArg Fin.val heq
    dsimp [idxOdd, idxEven] at hv; split_ifs at hv <;> simp at hv
  have hpart : ∀ j : Fin ℓ, v (cspiPartIdx ℓ j) = 0 := by
    intro j
    have h1 : cspiPartIdx ℓ j ≠ idxOdd := by
      intro h; have hv := congrArg Fin.val h; dsimp [idxOdd] at hv
      split_ifs at hv <;> (simp at hv; omega)
    have h2 : cspiPartIdx ℓ j ≠ idxEven := by
      intro h; have hv := congrArg Fin.val h; dsimp [idxEven] at hv
      split_ifs at hv <;> (simp at hv; omega)
    simp [v, h1, h2]
  have heval_odd : MvPolynomial.eval v (cspiOddBinomial R ℓ) = if b then 0 else -1 := by
    rw [cspiOddBinomial, map_sub, map_prod]
    simp_rw [MvPolynomial.eval_X, hpart]
    cases b <;> simp [v, idxOdd, valOdd]
  have heval_even : MvPolynomial.eval v (cspiEvenBinomial R ℓ) = if b then -1 else 0 := by
    rw [cspiEvenBinomial, map_sub, map_prod]
    simp_rw [MvPolynomial.eval_X, hpart]
    cases b <;> simp [v, idxEven, hne_idx.symm, valEven]
  refine ⟨v, ?_, ?_⟩ <;> cases b <;> simp [heval_odd, heval_even]

/-- Minimal generation (first direction): `cspiEvenBinomial R ℓ` does not belong to the principal
ideal spanned by `cspiOddBinomial R ℓ` over any nontrivial commutative ring. -/
theorem cspiEvenBinomial_notMem_span_cspiOddBinomial (R : Type*) [CommRing R] [Nontrivial R]
    (ℓ : ℕ) :
    cspiEvenBinomial R ℓ ∉ Ideal.span {cspiOddBinomial R ℓ} := by
  rcases cspiBinomials_eval_witness R ℓ true with ⟨v, h0, hm1⟩
  have h0' : MvPolynomial.eval v (cspiOddBinomial R ℓ) = 0 := h0
  have hm1' : MvPolynomial.eval v (cspiEvenBinomial R ℓ) = -1 := hm1
  intro hmem
  rcases Ideal.mem_span_singleton.mp hmem with ⟨q, hq⟩
  have hev := congrArg (MvPolynomial.eval v) hq
  rw [hm1', map_mul, h0', zero_mul] at hev
  exact neg_ne_zero.mpr one_ne_zero hev

/-- Minimal generation (second direction): `cspiOddBinomial R ℓ` does not belong to the principal
ideal spanned by `cspiEvenBinomial R ℓ` over any nontrivial commutative ring. -/
theorem cspiOddBinomial_notMem_span_cspiEvenBinomial (R : Type*) [CommRing R] [Nontrivial R]
    (ℓ : ℕ) :
    cspiOddBinomial R ℓ ∉ Ideal.span {cspiEvenBinomial R ℓ} := by
  rcases cspiBinomials_eval_witness R ℓ false with ⟨v, h0, hm1⟩
  have h0' : MvPolynomial.eval v (cspiEvenBinomial R ℓ) = 0 := h0
  have hm1' : MvPolynomial.eval v (cspiOddBinomial R ℓ) = -1 := hm1
  intro hmem
  rcases Ideal.mem_span_singleton.mp hmem with ⟨q, hq⟩
  have hev := congrArg (MvPolynomial.eval v) hq
  rw [hm1', map_mul, h0', zero_mul] at hev
  exact neg_ne_zero.mpr one_ne_zero hev

/-- The two generators of `cspiSubidentityIdeal R ℓ` are distinct over any nontrivial ring. -/
theorem cspiOddBinomial_ne_cspiEvenBinomial (R : Type*) [CommRing R] [Nontrivial R] (ℓ : ℕ) :
    cspiOddBinomial R ℓ ≠ cspiEvenBinomial R ℓ := fun heq ↦
  cspiOddBinomial_notMem_span_cspiEvenBinomial R ℓ
    (heq ▸ Ideal.subset_span (Set.mem_singleton _))

/-- Helper computing the total degree of $(\prod_{j \in S} X_{f(j)}) - X_k$ when $k \notin f '' S$
and $S$ is nonempty. -/
private lemma totalDegree_prod_X_sub_X {R : Type*} [CommRing R] [Nontrivial R] {ℓ : ℕ}
    {S : Finset (Fin ℓ)} (hS : S.Nonempty) (k : Fin (ℓ + 2)) (hk : ℓ ≤ k.1) :
    ((∏ j ∈ S, (MvPolynomial.X (cspiPartIdx ℓ j) : MvPolynomial (Fin (ℓ + 2)) R)) -
      MvPolynomial.X k).totalDegree = S.card := by
  have hcard : 1 ≤ S.card := Finset.card_pos.mpr hS
  have hprod : ∀ T : Finset (Fin ℓ),
      (∏ j ∈ T, (MvPolynomial.X (cspiPartIdx ℓ j) : MvPolynomial (Fin (ℓ + 2)) R)) =
      MvPolynomial.monomial (∑ j ∈ T, Finsupp.single (cspiPartIdx ℓ j) 1) 1 := by
    intro T; induction T using Finset.induction_on with
    | empty => simp
    | insert a s has ih =>
      rw [Finset.prod_insert has, Finset.sum_insert has, ih, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, one_mul]
  have hd₁k : ∀ T : Finset (Fin ℓ), (∑ j ∈ T, Finsupp.single (cspiPartIdx ℓ j) 1) k = 0 := by
    intro T; induction T using Finset.induction_on with
    | empty => simp
    | insert a s has ih =>
      rw [Finset.sum_insert has, Finsupp.add_apply, ih, add_zero, Finsupp.single_apply]
      refine ite_eq_right_iff.mpr fun heq ↦ ?_
      have hv := congrArg Fin.val heq; simp only [val_cspiPartIdx] at hv; omega
  have hsum_d₁ : ∀ T : Finset (Fin ℓ),
      ((∑ j ∈ T, Finsupp.single (cspiPartIdx ℓ j) 1).sum fun _ e ↦ e) = T.card := by
    intro T; induction T using Finset.induction_on with
    | empty => simp
    | insert a s has ih =>
      rw [Finset.sum_insert has, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), ih,
        Finset.card_insert_of_notMem has, Finsupp.sum_single_index rfl, add_comm]
  let d₁ : Fin (ℓ + 2) →₀ ℕ := ∑ j ∈ S, Finsupp.single (cspiPartIdx ℓ j) 1
  let d₂ : Fin (ℓ + 2) →₀ ℕ := Finsupp.single k 1
  have hne : d₁ ≠ d₂ := by
    intro heq
    have hk1 : d₁ k = d₂ k := congrFun (congrArg DFunLike.coe heq) k
    simp [d₁, d₂, hd₁k S] at hk1
  have hsupp :
      (MvPolynomial.monomial d₁ (1 : R) - MvPolynomial.monomial d₂ (1 : R)).support = {d₁, d₂} := by
    ext m
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub, MvPolynomial.coeff_monomial,
      MvPolynomial.coeff_monomial, Finset.mem_insert, Finset.mem_singleton]
    by_cases hm1 : m = d₁
    · subst hm1
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne, sub_zero]
      exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ one_ne_zero⟩
    · by_cases hm2 : m = d₂
      · subst hm2
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hm1,
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h, zero_sub]
        exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ neg_ne_zero.mpr one_ne_zero⟩
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hm1,
          ite_eq_right_iff.mpr fun h ↦ absurd h.symm hm2, sub_self]
        simp [hm1, hm2]
  rw [hprod S, show (MvPolynomial.X k : MvPolynomial (Fin (ℓ + 2)) R) = MvPolynomial.monomial d₂ 1
    from rfl, MvPolynomial.totalDegree, hsupp]
  simp only [Finset.sup_insert, Finset.sup_singleton, d₁, d₂, hsum_d₁ S, Finsupp.sum_single_index]
  omega

/-- Cardinality of `{j : Fin ℓ | Odd (j.1 + 1)}` equals `(ℓ + 1) / 2`. -/
private lemma card_fin_odd (ℓ : ℕ) :
    (Finset.univ.filter (fun j : Fin ℓ ↦ Odd (j.1 + 1))).card = (ℓ + 1) / 2 := by
  induction ℓ with
  | zero => simp
  | succ n ih =>
    rw [Finset.card_filter, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [← Finset.card_filter, ih]
    rcases Nat.even_or_odd (n + 1) with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hnot : ¬ Odd (n + 1) := Nat.not_odd_iff_even.mpr ⟨m, hm⟩
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]; omega
    · have hodd : Odd (n + 1) := ⟨m, hm⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hodd h]; omega

/-- Cardinality of `{j : Fin ℓ | Even (j.1 + 1)}` equals `ℓ / 2`. -/
private lemma card_fin_even (ℓ : ℕ) :
    (Finset.univ.filter (fun j : Fin ℓ ↦ Even (j.1 + 1))).card = ℓ / 2 := by
  have hcompl :
      (Finset.univ.filter (fun j : Fin ℓ ↦ Odd (j.1 + 1))).card +
        (Finset.univ.filter (fun j : Fin ℓ ↦ Even (j.1 + 1))).card = ℓ := by
    rw [← Finset.card_union_of_disjoint]
    · have huniv :
          Finset.univ.filter (fun j : Fin ℓ ↦ Odd (j.1 + 1)) ∪
            Finset.univ.filter (fun j : Fin ℓ ↦ Even (j.1 + 1)) = Finset.univ := by
        ext j
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact (Nat.even_or_odd (j.1 + 1)).symm
      rw [huniv, Finset.card_fin]
    · rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
      exact (Nat.not_even_iff_odd.mpr hj1) hj2
  rw [card_fin_odd] at hcompl
  omega

/-- Total degree of `cspiOddBinomial R ℓ` equals `(ℓ + 1) / 2` (`⌈ℓ / 2⌉`) for `1 ≤ ℓ`. -/
theorem totalDegree_cspiOddBinomial (R : Type*) [CommRing R] [Nontrivial R] {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) :
    (cspiOddBinomial R ℓ).totalDegree = (ℓ + 1) / 2 := by
  rw [cspiOddBinomial, totalDegree_prod_X_sub_X]
  · exact card_fin_odd ℓ
  · exact ⟨⟨0, hℓ⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨0, rfl⟩⟩⟩
  · split_ifs <;> simp
/-- Total degree of `cspiEvenBinomial R ℓ` equals `ℓ / 2` (`⌊ℓ / 2⌋`) for `2 ≤ ℓ`. -/
theorem totalDegree_cspiEvenBinomial (R : Type*) [CommRing R] [Nontrivial R] {ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) :
    (cspiEvenBinomial R ℓ).totalDegree = ℓ / 2 := by
  rw [cspiEvenBinomial, totalDegree_prod_X_sub_X]
  · exact card_fin_even ℓ
  · exact ⟨⟨1, hℓ⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨1, rfl⟩⟩⟩
  · split_ifs <;> simp
/-- Product of the total degrees of the two minimal generators of `cspiSubidentityIdeal R ℓ`
equals `((ℓ + 1) / 2) * (ℓ / 2)` (`⌈ℓ / 2⌉ * ⌊ℓ / 2⌋`) for `2 ≤ ℓ`. -/
theorem mul_totalDegree_cspiBinomials (R : Type*) [CommRing R] [Nontrivial R] {ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) :
    (cspiOddBinomial R ℓ).totalDegree * (cspiEvenBinomial R ℓ).totalDegree =
      ((ℓ + 1) / 2) * (ℓ / 2) := by
  rw [totalDegree_cspiOddBinomial R (by omega), totalDegree_cspiEvenBinomial R hℓ]
/-- Counterexample binomial $x_1^2 - x_2$: belongs to `cspiToricIdeal R ℓ` for every `2 ≤ ℓ`. -/
theorem cspiQuadricRelation_mem_cspiToricIdeal (R : Type*) [CommRing R] {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    MvPolynomial.X (cspiPartIdx ℓ ⟨0, by omega⟩) ^ 2 -
        MvPolynomial.X (cspiPartIdx ℓ ⟨1, by omega⟩) ∈
      cspiToricIdeal R ℓ := by
  rw [cspiToricIdeal_eq_ker_aeval, RingHom.mem_ker, map_sub, map_pow]
  simp
/-- Counterexample binomial $x_1^2 - x_2$: does not belong to `cspiSubidentityIdeal R ℓ` over any
nontrivial commutative ring for `2 ≤ ℓ`. -/
theorem cspiQuadricRelation_notMem_cspiSubidentityIdeal (R : Type*) [CommRing R] [Nontrivial R]
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    MvPolynomial.X (cspiPartIdx ℓ ⟨0, by omega⟩) ^ 2 -
        MvPolynomial.X (cspiPartIdx ℓ ⟨1, by omega⟩) ∉
      cspiSubidentityIdeal R ℓ := by
  intro hmem
  have hmk :
      Ideal.Quotient.mk (cspiSubidentityIdeal R ℓ)
        (MvPolynomial.X (cspiPartIdx ℓ ⟨0, by omega⟩) ^ 2 -
          MvPolynomial.X (cspiPartIdx ℓ ⟨1, by omega⟩)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  have himg := congrArg (cspiSubidentityQuotientAlgEquiv R ℓ) hmk
  simp only [map_zero, map_sub, map_pow, cspiSubidentityQuotientAlgEquiv_mk_part] at himg
  have heval := congrArg (MvPolynomial.eval fun j : Fin ℓ ↦ if j.1 = 1 then (1 : R) else 0) himg
  simp at heval
/-- Strict inequality `cspiSubidentityIdeal R ℓ ≠ cspiToricIdeal R ℓ` over any nontrivial
commutative ring for every `2 ≤ ℓ` (in particular for all `5 ≤ ℓ`). -/
theorem cspiSubidentityIdeal_ne_cspiToricIdeal (R : Type*) [CommRing R] [Nontrivial R] {ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) :
    cspiSubidentityIdeal R ℓ ≠ cspiToricIdeal R ℓ := fun heq ↦
  cspiQuadricRelation_notMem_cspiSubidentityIdeal R hℓ
    (heq ▸ cspiQuadricRelation_mem_cspiToricIdeal R hℓ)
/-- Explicit `R`-algebra isomorphism
`(MvPolynomial (Fin (ℓ + 2)) R ⧸ cspiToricIdeal R ℓ) ≃ₐ[R] Polynomial R` for `1 ≤ ℓ`. -/
noncomputable def cspiToricQuotientAlgEquiv (R : Type*) [CommRing R] {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (MvPolynomial (Fin (ℓ + 2)) R ⧸ cspiToricIdeal R ℓ) ≃ₐ[R] Polynomial R := by
  have hclosure : AddSubmonoid.closure (Set.range (cspiWeight ℓ)) = ⊤ := by
    rw [eq_top_iff]
    intro n _
    have h1 : 1 ∈ AddSubmonoid.closure (Set.range (cspiWeight ℓ)) := by
      refine AddSubmonoid.subset_closure ⟨cspiPartIdx ℓ ⟨0, hℓ⟩, ?_⟩
      simp
    simpa using nsmul_mem h1 n
  exact TauCeti.quotientToricIdealAlgEquiv R hclosure
/-- Over any field `K` and `1 ≤ ℓ`, the quotient by the genuine toric ideal `cspiToricIdeal K ℓ`
has Krull dimension `1` (and hence is never equal to `ℓ` for `2 ≤ ℓ`). -/
theorem ringKrullDim_quotient_cspiToricIdeal (K : Type*) [Field K] {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ringKrullDim (MvPolynomial (Fin (ℓ + 2)) K ⧸ cspiToricIdeal K ℓ) = 1 := by
  rw [ringKrullDim_eq_of_ringEquiv (cspiToricQuotientAlgEquiv K hℓ).toRingEquiv,
    Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add]
/-- Disproof of the `dim = ℓ` claim for the genuine toric ideal `cspiToricIdeal K ℓ` whenever
`2 ≤ ℓ` (and in particular for all `5 ≤ ℓ`). -/
theorem ringKrullDim_quotient_cspiToricIdeal_ne (K : Type*) [Field K] {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    ringKrullDim (MvPolynomial (Fin (ℓ + 2)) K ⧸ cspiToricIdeal K ℓ) ≠ (ℓ : WithBot ℕ∞) := by
  rw [ringKrullDim_quotient_cspiToricIdeal K (by omega)]
  intro heq
  have h1 : (1 : ℕ) = ℓ := by exact_mod_cast heq
  omega

end Papers.arxiv_2310_17613
