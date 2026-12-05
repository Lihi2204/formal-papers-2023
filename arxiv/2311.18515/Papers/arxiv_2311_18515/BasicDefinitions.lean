module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Se Wook Jang, Byeong Moon Kim, Kwang Hoon
   Kim, "The Euler-Glaisher Theorem over Totally Real Number Fields", arXiv:2311.18515,
   https://arxiv.org/abs/2311.18515v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.NumberField.TotallyRealBounded
public import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.NumberField.Norm

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.RingTheory.Trace.Basic

/-!
# Basic Definitions and Finiteness of Partitions over Totally Real Number Fields

Let $K$ be a totally real number field with ring of integers $\mathcal{O}_K$, and write
$\mathcal{O}_K^+$ for the set of totally positive algebraic integers of $K$. This module develops
the foundational partition definitions, classical rational-integer partition identities of Euler
and Glaisher, and the finiteness theorems for totally positive algebraic integers and partitions
from Section 2 of Jang, Kim, and Kim (`arXiv:2311.18515`).

1. **Totally positive algebraic integers and additive cone structure**:
   We define `totallyPosIntegers K` ($\mathcal{O}_K^+$) and `totallyPosOrZero K`
   ($\mathcal{O}_K^+ \cup \{0\}$), prove closure under addition, finite sums, and natural-number
   scalar multiplication, establish the antisymmetry law
   $(\beta - \alpha \in \mathcal{O}_K^+ \cup \{0\} \wedge
   \alpha - \beta \in \mathcal{O}_K^+ \cup \{0\}) \leftrightarrow \alpha = \beta$, and show that
   every $\alpha \in \mathcal{O}_K^+$ has rational and integral trace at least $1$.
2. **Classical natural-number partition theorems**:
   We formalize restricted partition counts `natPartCountIn` ($p(''H'', n)$) and
   `natPartCountInLe` ($p(''H''(\le d), n)$), together with `posNatNotDvd` ($\mathbb{Z}_d^+$),
   Euler's odd-versus-distinct partition identity (`euler_partition`, `natPartCountIn_odd_eq`), and
   Glaisher's indivisibility-versus-bounded-multiplicity partition identity (`glaisher_partition`).
3. **Alternating-sign polynomials and finiteness of totally positive integers and partitions**:
   We formalize `altSignPoly`, prove the sharp degree-$n \ge 2$ finiteness lemma for positive
   constant terms yielding $n$ distinct positive real roots
   (`finite_pos_const_of_n_distinct_pos_roots`) together with the $n = 1$ counterexample
   (`infinite_pos_const_has_one_pos_root_deg_one`), deduce finiteness of totally positive algebraic
   integers of fixed degree and bounded trace (`finite_totallyPosAlgInt_natDegree_eq_trace_lt`),
   finiteness of $\mathcal{O}_K^+$ elements of bounded trace (`finite_totallyPosIntegers_trace_le`),
   finiteness of additive decompositions $\delta = \alpha + \beta$
   (`finite_add_eq_totallyPosIntegers`, `finite_add_eq_totallyPosOrZero`, `addAntidiag`), and
   finiteness of ordered sequences and unordered partitions of any $\delta \in \mathcal{O}_K$
   (`Partition`, `finite_list_sum_eq_totallyPosIntegers`, `finite_partitions_sum_eq`,
   `partitionsOf`, `partCount`, `partCountSub`, `partsIn`, `partsInCountLe`).

## Main declarations

- `Papers.arxiv_2311_18515.totallyPosIntegers`,
  `Papers.arxiv_2311_18515.totallyPosOrZero`: the subsets $\mathcal{O}_K^+$ and
  $\mathcal{O}_K^+ \cup \{0\}$ of $\mathcal{O}_K$, with additive closure, antisymmetry
  (`sub_mem_and_sub_mem_totallyPosOrZero_iff`), and trace lower bounds
  (`one_le_trace_int_of_mem_totallyPosIntegers`, `one_le_trace_rat_of_mem_totallyPosIntegers`).
- `Papers.arxiv_2311_18515.posNatNotDvd`, `Papers.arxiv_2311_18515.natPartCountIn`,
  `Papers.arxiv_2311_18515.natPartCountInLe`, `Papers.arxiv_2311_18515.euler_partition`,
  `Papers.arxiv_2311_18515.natPartCountIn_odd_eq`,
  `Papers.arxiv_2311_18515.glaisher_partition`: restricted natural-number partition counts and
  the classical Euler and Glaisher theorems.
- `Papers.arxiv_2311_18515.altSignPoly`,
  `Papers.arxiv_2311_18515.finite_pos_const_of_n_distinct_pos_roots`,
  `Papers.arxiv_2311_18515.infinite_pos_const_has_one_pos_root_deg_one`: the alternating-sign
  polynomial $a_n X^n - a_{n-1} X^{n-1} + \cdots + (-1)^n a_0$, its finiteness theorem for
  $n \ge 2$, and the explicit $n = 1$ boundary counterexample.
- `Papers.arxiv_2311_18515.finite_totallyPosAlgInt_natDegree_eq_trace_lt`,
  `Papers.arxiv_2311_18515.finite_totallyPosIntegers_trace_le`,
  `Papers.arxiv_2311_18515.finite_add_eq_totallyPosIntegers`,
  `Papers.arxiv_2311_18515.finite_add_eq_totallyPosOrZero`,
  `Papers.arxiv_2311_18515.addAntidiag`: finiteness of bounded-trace totally positive algebraic
  integers and additive antidiagonals.
- `Papers.arxiv_2311_18515.Partition`, `Papers.arxiv_2311_18515.partMult`,
  `Papers.arxiv_2311_18515.partitionOfFinsupp`,
  `Papers.arxiv_2311_18515.finite_list_sum_eq_totallyPosIntegers`,
  `Papers.arxiv_2311_18515.finite_partitions_sum_eq`,
  `Papers.arxiv_2311_18515.partitionsOf`, `Papers.arxiv_2311_18515.partCount`,
  `Papers.arxiv_2311_18515.partCountSub`, `Papers.arxiv_2311_18515.partsIn`,
  `Papers.arxiv_2311_18515.partsInCountLe`: partitions over $K$, multiplicity API, finiteness,
  and restricted partition counting functions $p(\delta)$, $p(S, \delta)$, $''H''$, and
  $''H''(\le d)$.

## Source correspondence

- `main.tex` (Section 2, lines 48–95):
  - Partition definitions (`main.tex`, lines 50–53): `totallyPosIntegers`, `totallyPosOrZero`,
    `Partition`, `partCount`, `partCountSub`, `partsIn`, `partsInCountLe`.
  - Euler's theorem (`\label{eu}`, lines 56–58): `euler_partition`, `natPartCountIn_odd_eq`.
  - Glaisher's theorem (`\label{gl}`, lines 60–62): `posNatNotDvd`, `glaisher_partition`.
  - Distinct positive roots lemma (`\label{ndissol}`, lines 66–75): `altSignPoly`,
    `finite_pos_const_of_n_distinct_pos_roots`, `infinite_pos_const_has_one_pos_root_deg_one`.
  - Fixed-degree bounded-trace corollary (`main.tex`, lines 77–82):
    `finite_totallyPosAlgInt_natDegree_eq_trace_lt`.
  - Bounded-trace corollary over $K$ (`\label{tr<M}`, lines 84–86):
    `finite_totallyPosIntegers_trace_le`.
  - Additive decomposition corollary (`\label{d=a+b}`, lines 88–90):
    `finite_add_eq_totallyPosIntegers`, `finite_add_eq_totallyPosOrZero`, `addAntidiag`.
  - Partition finiteness corollary (`\label{finiteness}`, lines 92–94):
    `finite_list_sum_eq_totallyPosIntegers`, `finite_partitions_sum_eq`, `partitionsOf`.

## Formalization Notes

- Statement discrepancy in `\label{ndissol}` (`main.tex`, lines
  66–75): the statement quantifies over $n \in \mathbb{Z}^+$, whereas the proof selects the
  smallest positive root $\alpha$ of $f'(x) = 0$ among $n - 1$ distinct positive roots, which
  requires $n \ge 2$. When $n = 1$ and $a_1 = 1$, the polynomial $x - a_0$ has the single positive
  root $x = a_0$ for every $a_0 \in \mathbb{Z}^+$, giving infinitely many positive integers $a_0$
  (`infinite_pos_const_has_one_pos_root_deg_one`). We formalize the sharp repaired statement under
  $2 \le n$ (`finite_pos_const_of_n_distinct_pos_roots`). All subsequent corollaries and main
  results in the paper remain unaffected: in the fixed-degree bounded-trace corollary (`main.tex`,
  lines 77–82), the degree-$1$ case has $\mathrm{tr}(\alpha) = a_0 < M$ directly, and for higher
  degree the inductive step invokes `\label{ndissol}` only at degrees $n - r \ge 2$ while the
  linear coefficient $a_{n-1} = \mathrm{tr}(\alpha) < M$ is already bounded.
-/

@[expose] public section

open scoped NumberField IntermediateField
open Polynomial

namespace Papers.arxiv_2311_18515

/-! ### Totally Positive Algebraic Integers -/

/-- The set $\mathcal{O}_K^+$ of totally positive algebraic integers of a field $K$. -/
def totallyPosIntegers (K : Type*) [Field K] : Set (𝓞 K) :=
  {α : 𝓞 K | NumberField.IsTotallyPositive (α : K)}

theorem totallyPosIntegers_def (K : Type*) [Field K] :
    totallyPosIntegers K = {α : 𝓞 K | NumberField.IsTotallyPositive (α : K)} :=
  rfl

/-- The set $\mathcal{O}_K^+ \cup \{0\}$ of algebraic integers of $K$ that are totally positive or
zero. -/
def totallyPosOrZero (K : Type*) [Field K] : Set (𝓞 K) :=
  insert 0 (totallyPosIntegers K)

theorem totallyPosOrZero_def (K : Type*) [Field K] :
    totallyPosOrZero K = insert 0 (totallyPosIntegers K) :=
  rfl

section TotallyPosField

variable {K : Type*} [Field K]

@[simp, grind =]
theorem mem_totallyPosIntegers {α : 𝓞 K} :
    α ∈ totallyPosIntegers K ↔ NumberField.IsTotallyPositive (α : K) :=
  Iff.rfl

@[simp, grind =]
theorem mem_totallyPosOrZero {α : 𝓞 K} :
    α ∈ totallyPosOrZero K ↔ α = 0 ∨ α ∈ totallyPosIntegers K :=
  Set.mem_insert_iff

/-- Zero belongs to $\mathcal{O}_K^+ \cup \{0\}$. -/
theorem zero_mem_totallyPosOrZero : (0 : 𝓞 K) ∈ totallyPosOrZero K :=
  Set.mem_insert 0 _

theorem subset_totallyPosOrZero : totallyPosIntegers K ⊆ totallyPosOrZero K :=
  Set.subset_insert 0 _

/-- The multiplicative identity $1 \in \mathcal{O}_K$ is totally positive. -/
theorem one_mem_totallyPosIntegers : (1 : 𝓞 K) ∈ totallyPosIntegers K := by
  rw [mem_totallyPosIntegers]
  push_cast
  exact NumberField.isTotallyPositive_one

theorem one_mem_totallyPosOrZero : (1 : 𝓞 K) ∈ totallyPosOrZero K :=
  subset_totallyPosOrZero one_mem_totallyPosIntegers

theorem natCast_mem_totallyPosIntegers {d : ℕ} (hd : 0 < d) :
    (d : 𝓞 K) ∈ totallyPosIntegers K := by
  rw [mem_totallyPosIntegers]
  have hcast : (((d : 𝓞 K) : K)) = ((d : ℤ) : K) := by norm_cast
  rw [hcast]
  exact NumberField.isTotallyPositive_intCast (Int.natCast_pos.mpr hd)

/-- Every natural-number cast in $\mathcal{O}_K$ lies in $\mathcal{O}_K^+ \cup \{0\}$. -/
theorem natCast_mem_totallyPosOrZero (d : ℕ) : (d : 𝓞 K) ∈ totallyPosOrZero K := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · exact subset_totallyPosOrZero (natCast_mem_totallyPosIntegers hd)

theorem add_mem_totallyPosIntegers {α β : 𝓞 K} (hα : α ∈ totallyPosIntegers K)
    (hβ : β ∈ totallyPosIntegers K) : α + β ∈ totallyPosIntegers K := by
  rw [mem_totallyPosIntegers] at hα hβ ⊢
  push_cast
  exact hα.add hβ

theorem mul_mem_totallyPosIntegers {α β : 𝓞 K} (hα : α ∈ totallyPosIntegers K)
    (hβ : β ∈ totallyPosIntegers K) : α * β ∈ totallyPosIntegers K := by
  rw [mem_totallyPosIntegers] at hα hβ ⊢
  push_cast
  exact hα.mul hβ

theorem add_mem_totallyPosOrZero {α β : 𝓞 K} (hα : α ∈ totallyPosOrZero K)
    (hβ : β ∈ totallyPosOrZero K) : α + β ∈ totallyPosOrZero K := by
  rcases mem_totallyPosOrZero.mp hα with rfl | hα'
  · simpa using hβ
  · rcases mem_totallyPosOrZero.mp hβ with rfl | hβ'
    · simpa using subset_totallyPosOrZero hα'
    · exact subset_totallyPosOrZero (add_mem_totallyPosIntegers hα' hβ')

theorem sum_mem_totallyPosOrZero {ι : Type*} (s : Finset ι) {f : ι → 𝓞 K}
    (hf : ∀ i ∈ s, f i ∈ totallyPosOrZero K) :
    (∑ i ∈ s, f i) ∈ totallyPosOrZero K := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact add_mem_totallyPosOrZero (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem multiset_sum_mem_totallyPosOrZero {m : Multiset (𝓞 K)}
    (hm : ∀ x ∈ m, x ∈ totallyPosOrZero K) : m.sum ∈ totallyPosOrZero K := by
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons a m ih =>
    rw [Multiset.sum_cons]
    exact add_mem_totallyPosOrZero (hm a (Multiset.mem_cons_self a m))
      (ih fun x hx ↦ hm x (Multiset.mem_cons_of_mem hx))

theorem nsmul_mem_totallyPosIntegers {k : ℕ} (hk : 0 < k) {α : 𝓞 K}
    (hα : α ∈ totallyPosIntegers K) : k • α ∈ totallyPosIntegers K := by
  induction k with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simpa using hα
    · rw [succ_nsmul]
      exact add_mem_totallyPosIntegers (ih hm) hα

theorem nsmul_mem_totallyPosOrZero (k : ℕ) {α : 𝓞 K} (hα : α ∈ totallyPosOrZero K) :
    k • α ∈ totallyPosOrZero K := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rcases mem_totallyPosOrZero.mp hα with rfl | hα'
    · simp
    · exact subset_totallyPosOrZero (nsmul_mem_totallyPosIntegers hk hα')

end TotallyPosField

section NumberFieldTrace

variable {K : Type*} [Field K] [NumberField K]

/-- Coercion compatibility between the $\mathbb{Q}$-trace on $K$ and the $\mathbb{Z}$-trace on
$\mathcal{O}_K$, viewed in $\mathbb{R}$. -/
theorem trace_rat_eq_trace_int_real (α : 𝓞 K) :
    (Algebra.trace ℚ K (α : K) : ℝ) = (Algebra.trace ℤ (𝓞 K) α : ℝ) := by
  rw [← Algebra.coe_trace_int α]
  norm_cast

end NumberFieldTrace

section TotallyRealField

variable {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyReal K]

/-- In a totally real number field, $0 \notin \mathcal{O}_K^+$. -/
theorem zero_notMem_totallyPosIntegers : (0 : 𝓞 K) ∉ totallyPosIntegers K := by
  rw [mem_totallyPosIntegers]
  push_cast
  exact NumberField.not_isTotallyPositive_zero

theorem ne_zero_of_mem_totallyPosIntegers {α : 𝓞 K} (hα : α ∈ totallyPosIntegers K) :
    α ≠ 0 := by
  rintro rfl
  exact zero_notMem_totallyPosIntegers hα

theorem mem_totallyPosIntegers_iff_mem_totallyPosOrZero_and_ne_zero {α : 𝓞 K} :
    α ∈ totallyPosIntegers K ↔ α ∈ totallyPosOrZero K ∧ α ≠ 0 := by
  refine ⟨fun h ↦ ⟨subset_totallyPosOrZero h, ne_zero_of_mem_totallyPosIntegers h⟩, ?_⟩
  rintro ⟨h, hne⟩
  rcases mem_totallyPosOrZero.mp h with rfl | h'
  · exact (hne rfl).elim
  · exact h'

theorem neg_notMem_totallyPosIntegers {α : 𝓞 K} (hα : α ∈ totallyPosIntegers K) :
    -α ∉ totallyPosIntegers K := by
  rw [mem_totallyPosIntegers] at hα ⊢
  push_cast
  exact NumberField.not_isTotallyPositive_neg_of_isTotallyPositive hα

theorem add_eq_zero_iff_of_mem_totallyPosOrZero {α β : 𝓞 K} (hα : α ∈ totallyPosOrZero K)
    (hβ : β ∈ totallyPosOrZero K) : α + β = 0 ↔ α = 0 ∧ β = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ by rw [h1, h2, add_zero]⟩
  rcases mem_totallyPosOrZero.mp hα with rfl | hα'
  · exact ⟨rfl, by simpa using h⟩
  · rcases mem_totallyPosOrZero.mp hβ with rfl | hβ'
    · exact ⟨by simpa using h, rfl⟩
    · exfalso
      exact zero_notMem_totallyPosIntegers (h ▸ add_mem_totallyPosIntegers hα' hβ')

/-- Antisymmetry of the totally-positive-or-zero cone on $\mathcal{O}_K$: both $\beta - \alpha$ and
$\alpha - \beta$ belong to $\mathcal{O}_K^+ \cup \{0\}$ if and only if $\alpha = \beta$. -/
theorem sub_mem_and_sub_mem_totallyPosOrZero_iff {α β : 𝓞 K} :
    β - α ∈ totallyPosOrZero K ∧ α - β ∈ totallyPosOrZero K ↔ α = β := by
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ by subst h; simp⟩
  have hsum : (β - α) + (α - β) = 0 := by ring
  have ⟨hba, _⟩ := (add_eq_zero_iff_of_mem_totallyPosOrZero h1 h2).mp hsum
  exact (sub_eq_zero.mp hba).symm

/-- In a totally real number field, the rational trace of `x : K` equals the sum of its real
embeddings induced by `K →+* ℂ`. -/
theorem trace_rat_eq_sum_complexEmbeddings (x : K) :
    (Algebra.trace ℚ K x : ℝ) =
      ∑ φ : K →+* ℂ, (NumberField.IsTotallyReal.complexEmbedding_isReal φ).embedding x := by
  have hC : ((Algebra.trace ℚ K x : ℚ) : ℂ) = ∑ φ : K →+* ℂ, φ x := by
    rw [← eq_ratCast (algebraMap ℚ ℂ) (Algebra.trace ℚ K x), trace_eq_sum_embeddings ℂ]
    exact (Fintype.sum_equiv (RingHom.equivRatAlgHom K ℂ) (fun φ : K →+* ℂ ↦ φ x)
      (fun σ : K →ₐ[ℚ] ℂ ↦ σ x) fun φ ↦ by simp [RingHom.equivRatAlgHom]).symm
  apply Complex.ofReal_injective
  rw [Complex.ofReal_ratCast, hC, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun φ _ ↦ ?_
  exact ((NumberField.IsTotallyReal.complexEmbedding_isReal φ).coe_embedding_apply x).symm

/-- Every real conjugate `σ x` of a totally positive element `x : K` in a totally real number field
is bounded above by `(Algebra.trace ℚ K x : ℝ)`. -/
theorem ringHom_real_le_trace_of_isTotallyPositive {x : K}
    (hx : NumberField.IsTotallyPositive x) (σ : K →+* ℝ) :
    σ x ≤ (Algebra.trace ℚ K x : ℝ) := by
  rw [trace_rat_eq_sum_complexEmbeddings]
  let φ₀ : K →+* ℂ := Complex.ofRealHom.comp σ
  have hφ₀ : (NumberField.IsTotallyReal.complexEmbedding_isReal φ₀).embedding x = σ x := by
    apply Complex.ofReal_injective
    rw [(NumberField.IsTotallyReal.complexEmbedding_isReal φ₀).coe_embedding_apply]
    rfl
  rw [← hφ₀]
  exact Finset.single_le_sum
    (fun φ _ ↦ (hx.pos_of_ringHom_real
      (NumberField.IsTotallyReal.complexEmbedding_isReal φ).embedding).le)
    (Finset.mem_univ φ₀)

/-- Every complex conjugate `φ x` of a totally positive element `x : K` in a totally real number
field has complex norm bounded above by `(Algebra.trace ℚ K x : ℝ)`. -/
theorem norm_complexEmbedding_le_trace_of_isTotallyPositive {x : K}
    (hx : NumberField.IsTotallyPositive x) (φ : K →+* ℂ) :
    ‖φ x‖ ≤ (Algebra.trace ℚ K x : ℝ) := by
  have hφ := NumberField.IsTotallyReal.complexEmbedding_isReal φ
  have hnorm : ‖φ x‖ = hφ.embedding x := by
    rw [← hφ.coe_embedding_apply, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (hx.pos_of_ringHom_real hφ.embedding)]
  rw [hnorm]
  exact ringHom_real_le_trace_of_isTotallyPositive hx hφ.embedding

/-- Every totally positive element of a totally real number field has strictly positive rational
trace. -/
theorem trace_rat_pos_of_isTotallyPositive {x : K} (hx : NumberField.IsTotallyPositive x) :
    0 < (Algebra.trace ℚ K x : ℝ) := by
  rw [trace_rat_eq_sum_complexEmbeddings]
  exact Finset.sum_pos
    (fun φ _ ↦ hx.pos_of_ringHom_real
      (NumberField.IsTotallyReal.complexEmbedding_isReal φ).embedding)
    Finset.univ_nonempty

/-- Every totally positive algebraic integer $\alpha \in \mathcal{O}_K^+$ has integral trace at
least $1$. -/
theorem one_le_trace_int_of_mem_totallyPosIntegers {α : 𝓞 K}
    (hα : α ∈ totallyPosIntegers K) : 1 ≤ Algebra.trace ℤ (𝓞 K) α := by
  have hpos : (0 : ℝ) < (Algebra.trace ℤ (𝓞 K) α : ℝ) := by
    rw [← trace_rat_eq_trace_int_real]
    exact trace_rat_pos_of_isTotallyPositive hα
  have hint : (0 : ℤ) < Algebra.trace ℤ (𝓞 K) α := by exact_mod_cast hpos
  omega

/-- Every totally positive algebraic integer $\alpha \in \mathcal{O}_K^+$ has real-cast rational
trace at least $1$. -/
theorem one_le_trace_rat_of_mem_totallyPosIntegers {α : 𝓞 K}
    (hα : α ∈ totallyPosIntegers K) : (1 : ℝ) ≤ (Algebra.trace ℚ K (α : K) : ℝ) := by
  rw [trace_rat_eq_trace_int_real]
  exact_mod_cast one_le_trace_int_of_mem_totallyPosIntegers hα

theorem trace_int_nonneg_of_mem_totallyPosOrZero {α : 𝓞 K}
    (hα : α ∈ totallyPosOrZero K) : 0 ≤ Algebra.trace ℤ (𝓞 K) α := by
  rcases mem_totallyPosOrZero.mp hα with rfl | hα'
  · simp
  · exact Int.le_trans (by norm_num) (one_le_trace_int_of_mem_totallyPosIntegers hα')

theorem trace_rat_nonneg_of_mem_totallyPosOrZero {α : 𝓞 K}
    (hα : α ∈ totallyPosOrZero K) : (0 : ℝ) ≤ (Algebra.trace ℚ K (α : K) : ℝ) := by
  rw [trace_rat_eq_trace_int_real]
  exact_mod_cast trace_int_nonneg_of_mem_totallyPosOrZero hα

end TotallyRealField

/-! ### Classical Natural-Number Partitions: Euler and Glaisher Theorems -/

/-- The set $\mathbb{Z}_d^+$ of positive integers not divisible by $d$. -/
def posNatNotDvd (d : ℕ) : Set ℕ :=
  {k : ℕ | 0 < k ∧ ¬ d ∣ k}

theorem posNatNotDvd_def (d : ℕ) : posNatNotDvd d = {k : ℕ | 0 < k ∧ ¬ d ∣ k} :=
  rfl

@[simp, grind =]
theorem mem_posNatNotDvd {d k : ℕ} : k ∈ posNatNotDvd d ↔ 0 < k ∧ ¬ d ∣ k :=
  Iff.rfl

/-- The number $p(''H'', n)$ of partitions of $n \in \mathbb{N}$ whose parts all lie in
$H \subseteq \mathbb{N}$. -/
noncomputable def natPartCountIn (H : Set ℕ) (n : ℕ) : ℕ :=
  {μ : n.Partition | ∀ x ∈ μ.parts, x ∈ H}.ncard

theorem natPartCountIn_def (H : Set ℕ) (n : ℕ) :
    natPartCountIn H n = {μ : n.Partition | ∀ x ∈ μ.parts, x ∈ H}.ncard :=
  rfl

theorem natPartCountIn_eq_card_filter (H : Set ℕ) [DecidablePred (· ∈ H)] (n : ℕ) :
    natPartCountIn H n = (Finset.univ.filter fun μ : n.Partition ↦ ∀ x ∈ μ.parts, x ∈ H).card := by
  rw [natPartCountIn_def, ← Set.ncard_coe_finset]
  congr 1
  ext μ
  simp

@[simp]
theorem natPartCountIn_zero (H : Set ℕ) : natPartCountIn H 0 = 1 := by
  classical
  rw [natPartCountIn_eq_card_filter]
  have huniv : (Finset.univ.filter fun μ : Nat.Partition 0 ↦ ∀ x ∈ μ.parts, x ∈ H) =
      Finset.univ := by
    ext μ
    simp
  rw [huniv, Finset.card_univ, Fintype.card_unique]

/-- The number $p(''H''(\le d), n)$ of partitions of $n \in \mathbb{N}$ whose parts all lie in $H$
and in which each part appears at most $d$ times. -/
noncomputable def natPartCountInLe (H : Set ℕ) (d n : ℕ) : ℕ :=
  {μ : n.Partition | (∀ x ∈ μ.parts, x ∈ H) ∧
    ∀ x ∈ μ.parts, Multiset.count x μ.parts ≤ d}.ncard

theorem natPartCountInLe_def (H : Set ℕ) (d n : ℕ) :
    natPartCountInLe H d n =
      {μ : n.Partition | (∀ x ∈ μ.parts, x ∈ H) ∧
        ∀ x ∈ μ.parts, Multiset.count x μ.parts ≤ d}.ncard :=
  rfl

theorem natPartCountInLe_eq_card_filter (H : Set ℕ) [DecidablePred (· ∈ H)] (d n : ℕ) :
    natPartCountInLe H d n =
      (Finset.univ.filter fun μ : n.Partition ↦
        (∀ x ∈ μ.parts, x ∈ H) ∧ ∀ x ∈ μ.parts, Multiset.count x μ.parts ≤ d).card := by
  rw [natPartCountInLe_def, ← Set.ncard_coe_finset]
  congr 1
  ext μ
  simp

@[simp]
theorem natPartCountInLe_zero (H : Set ℕ) (d : ℕ) : natPartCountInLe H d 0 = 1 := by
  classical
  rw [natPartCountInLe_eq_card_filter]
  have huniv : (Finset.univ.filter fun μ : Nat.Partition 0 ↦
      (∀ x ∈ μ.parts, x ∈ H) ∧ ∀ x ∈ μ.parts, Multiset.count x μ.parts ≤ d) = Finset.univ := by
    ext μ
    simp
  rw [huniv, Finset.card_univ, Fintype.card_unique]

/-- **Euler's partition theorem**: for every $n \in \mathbb{N}$, the number of partitions of $n$
into odd parts equals the number of partitions of $n$ into distinct parts. -/
theorem euler_partition (n : ℕ) :
    (Nat.Partition.odds n).card = (Nat.Partition.distincts n).card :=
  Nat.Partition.card_odds_eq_card_distincts n

/-- **Euler's partition theorem** in restricted-set notation
$p(''H'', n) = p(''\mathbb{Z}^+''(\le 1), n)$: the number of partitions of $n$ into positive odd
integers equals the number of partitions of $n$ into positive integers with multiplicity at most
$1$. -/
theorem natPartCountIn_odd_eq (n : ℕ) :
    natPartCountIn {k : ℕ | 0 < k ∧ Odd k} n = natPartCountInLe {k : ℕ | 0 < k} 1 n := by
  classical
  rw [natPartCountIn_eq_card_filter, natPartCountInLe_eq_card_filter]
  have hodds : (Finset.univ.filter fun μ : n.Partition ↦
      ∀ x ∈ μ.parts, x ∈ {k : ℕ | 0 < k ∧ Odd k}) = Nat.Partition.odds n := by
    ext μ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      Nat.Partition.odds, Nat.Partition.restricted, Nat.not_even_iff_odd]
    exact ⟨fun h x hx ↦ (h x hx).2, fun h x hx ↦ ⟨μ.parts_pos hx, h x hx⟩⟩
  have hdist : (Finset.univ.filter fun μ : n.Partition ↦
      (∀ x ∈ μ.parts, x ∈ {k : ℕ | 0 < k}) ∧ ∀ x ∈ μ.parts, Multiset.count x μ.parts ≤ 1) =
      Nat.Partition.distincts n := by
    ext μ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      Nat.Partition.distincts, Multiset.nodup_iff_count_le_one]
    refine ⟨fun h a ↦ ?_, fun h ↦ ⟨fun x hx ↦ μ.parts_pos hx, fun x _ ↦ h x⟩⟩
    by_cases ha : a ∈ μ.parts
    · exact h.2 a ha
    · simp [Multiset.count_eq_zero.mpr ha]
  rw [hodds, hdist]
  exact euler_partition n

/-- **Glaisher's partition theorem**: for every $d, n \in \mathbb{N}$, the number of partitions of
$n$ into positive integers not divisible by $d + 1$ equals the number of partitions of $n$ into
positive integers in which each part appears at most $d$ times. -/
theorem glaisher_partition (d n : ℕ) :
    natPartCountIn (posNatNotDvd (d + 1)) n = natPartCountInLe {k : ℕ | 0 < k} d n := by
  classical
  rw [natPartCountIn_eq_card_filter, natPartCountInLe_eq_card_filter]
  have hrest : (Finset.univ.filter fun μ : n.Partition ↦
      ∀ x ∈ μ.parts, x ∈ posNatNotDvd (d + 1)) =
      Nat.Partition.restricted n (¬ (d + 1) ∣ ·) := by
    ext μ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_posNatNotDvd,
      Nat.Partition.restricted]
    exact ⟨fun h x hx ↦ (h x hx).2, fun h x hx ↦ ⟨μ.parts_pos hx, h x hx⟩⟩
  have hcnt : (Finset.univ.filter fun μ : n.Partition ↦
      (∀ x ∈ μ.parts, x ∈ {k : ℕ | 0 < k}) ∧ ∀ x ∈ μ.parts, Multiset.count x μ.parts ≤ d) =
      Nat.Partition.countRestricted n (d + 1) := by
    ext μ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      Nat.Partition.countRestricted, Nat.lt_succ_iff]
    exact ⟨fun h x hx ↦ h.2 x hx, fun h ↦ ⟨fun x hx ↦ μ.parts_pos hx, h⟩⟩
  rw [hrest, hcnt]
  exact Nat.Partition.card_restricted_eq_card_countRestricted n (Nat.succ_pos d)

/-! ### Alternating-Sign Polynomials and Finiteness of Totally Positive Integers -/

/-- The alternating-sign real polynomial
$\sum_{k=1}^n (-1)^{n-k} a_k X^k + (-1)^n a_0 = a_n X^n - a_{n-1} X^{n-1} + \cdots + (-1)^n a_0$. -/
noncomputable def altSignPoly (n : ℕ) (a : ℕ → ℕ) (a₀ : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.Icc 1 n, C ((-1 : ℝ) ^ (n - k) * (a k : ℝ)) * X ^ k +
    C ((-1 : ℝ) ^ n * (a₀ : ℝ))

theorem altSignPoly_def (n : ℕ) (a : ℕ → ℕ) (a₀ : ℕ) :
    altSignPoly n a a₀ =
      ∑ k ∈ Finset.Icc 1 n, C ((-1 : ℝ) ^ (n - k) * (a k : ℝ)) * X ^ k +
        C ((-1 : ℝ) ^ n * (a₀ : ℝ)) :=
  rfl

@[simp]
theorem eval_altSignPoly (n : ℕ) (a : ℕ → ℕ) (a₀ : ℕ) (x : ℝ) :
    (altSignPoly n a a₀).eval x =
      (∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (n - k) * (a k : ℝ) * x ^ k) +
        (-1 : ℝ) ^ n * (a₀ : ℝ) := by
  change evalRingHom x (altSignPoly n a a₀) = _
  rw [altSignPoly_def, map_add, map_sum]
  simp [evalRingHom]

private noncomputable def altSignHomog (n : ℕ) (a : ℕ → ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.Icc 1 n, C ((-1 : ℝ) ^ (n - k) * (a k : ℝ)) * X ^ k

private lemma altSignPoly_eq_homog_add_C (n : ℕ) (a : ℕ → ℕ) (a₀ : ℕ) :
    altSignPoly n a a₀ = altSignHomog n a + C ((-1 : ℝ) ^ n * (a₀ : ℝ)) :=
  rfl

private lemma eval_altSignHomog (n : ℕ) (a : ℕ → ℕ) (x : ℝ) :
    (altSignHomog n a).eval x =
      ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (n - k) * (a k : ℝ) * x ^ k := by
  change evalRingHom x (altSignHomog n a) = _
  rw [altSignHomog, map_sum]
  simp [evalRingHom]

private lemma coeff_altSignHomog (n k : ℕ) (a : ℕ → ℕ) :
    (altSignHomog n a).coeff k =
      ∑ i ∈ Finset.Icc 1 n, if k = i then (-1 : ℝ) ^ (n - i) * (a i : ℝ) else 0 := by
  change lcoeff ℝ k (altSignHomog n a) = _
  rw [altSignHomog, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (C ((-1 : ℝ) ^ (n - i) * (a i : ℝ)) * X ^ i).coeff k = _
  rw [coeff_C_mul, coeff_X_pow]
  split_ifs <;> ring

private lemma coeff_altSignHomog_of_mem {n k : ℕ} (hk : k ∈ Finset.Icc 1 n) (a : ℕ → ℕ) :
    (altSignHomog n a).coeff k = (-1 : ℝ) ^ (n - k) * (a k : ℝ) := by
  rw [coeff_altSignHomog, Finset.sum_ite_eq, ite_eq_left_iff.mpr fun h ↦ (h hk).elim]

private lemma coeff_altSignHomog_of_notMem {n k : ℕ} (hk : k ∉ Finset.Icc 1 n) (a : ℕ → ℕ) :
    (altSignHomog n a).coeff k = 0 := by
  rw [coeff_altSignHomog, Finset.sum_ite_eq, ite_eq_right_iff.mpr fun h ↦ (hk h).elim]

private lemma natDegree_altSignHomog {n : ℕ} (hn : 1 ≤ n) {a : ℕ → ℕ} (han : 0 < a n) :
    (altSignHomog n a).natDegree = n := by
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro m hm
    apply coeff_altSignHomog_of_notMem
    simp only [Finset.mem_Icc]
    omega
  · refine le_natDegree_of_ne_zero ?_
    rw [coeff_altSignHomog_of_mem (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩), Nat.sub_self, pow_zero,
      one_mul]
    exact Nat.cast_ne_zero.mpr han.ne'

private lemma coeff_top_altSignPoly {n : ℕ} (hn : 1 ≤ n) (a : ℕ → ℕ) (a₀ : ℕ) :
    (altSignPoly n a a₀).coeff n = (a n : ℝ) := by
  have hn0 : n ≠ 0 := by omega
  rw [altSignPoly_eq_homog_add_C, coeff_add,
    coeff_altSignHomog_of_mem (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩),
    Nat.sub_self, pow_zero, one_mul, coeff_C,
    ite_eq_right_iff.mpr fun h ↦ (hn0 h).elim, add_zero]

private lemma natDegree_altSignPoly {n : ℕ} (hn : 1 ≤ n) {a : ℕ → ℕ} (han : 0 < a n) (a₀ : ℕ) :
    (altSignPoly n a a₀).natDegree = n := by
  apply le_antisymm
  · rw [altSignPoly_eq_homog_add_C]
    refine (natDegree_add_le _ _).trans ?_
    rw [natDegree_altSignHomog hn han, natDegree_C]
    exact max_le le_rfl (Nat.zero_le n)
  · refine le_natDegree_of_ne_zero ?_
    rw [coeff_top_altSignPoly hn]
    exact Nat.cast_ne_zero.mpr han.ne'

private lemma leadingCoeff_altSignPoly {n : ℕ} (hn : 1 ≤ n) {a : ℕ → ℕ} (han : 0 < a n)
    (a₀ : ℕ) : (altSignPoly n a a₀).leadingCoeff = (a n : ℝ) := by
  rw [leadingCoeff, natDegree_altSignPoly hn han, coeff_top_altSignPoly hn]

private lemma derivative_altSignPoly (n : ℕ) (a : ℕ → ℕ) (a₀ : ℕ) :
    (altSignPoly n a a₀).derivative = (altSignHomog n a).derivative := by
  rw [altSignPoly_eq_homog_add_C, derivative_add, derivative_C, add_zero]

private lemma derivative_altSignHomog_ne_zero {n : ℕ} (hn : 2 ≤ n) {a : ℕ → ℕ} (han : 0 < a n) :
    (altSignHomog n a).derivative ≠ 0 := by
  have h1 : 1 ≤ n := by omega
  intro h0
  have hc := congrArg (fun p : ℝ[X] ↦ p.coeff (n - 1)) h0
  simp only [coeff_derivative, coeff_zero] at hc
  have hsub : n - 1 + 1 = n := by omega
  rw [hsub, coeff_altSignHomog_of_mem (Finset.mem_Icc.mpr ⟨h1, le_rfl⟩), Nat.sub_self, pow_zero,
    one_mul] at hc
  have hpos : (0 : ℝ) < (a n : ℝ) * ((n - 1 : ℕ) + 1 : ℝ) := by positivity
  linarith

private lemma eq_C_mul_prod_of_card_roots {f : ℝ[X]} {n : ℕ} (hdeg : f.natDegree = n)
    (hf0 : f ≠ 0) {s : Finset ℝ} (hcard : s.card = n) (hroots : ∀ x ∈ s, f.eval x = 0) :
    f = C f.leadingCoeff * ∏ r ∈ s, (X - C r) := by
  have hle : s.val ≤ f.roots := by
    rw [Multiset.le_iff_count]
    intro x
    by_cases hx : x ∈ s
    · rw [Multiset.count_eq_one_of_mem s.nodup hx, count_roots]
      exact (rootMultiplicity_pos hf0).mpr (hroots x hx)
    · rw [Multiset.count_eq_zero.mpr hx]
      exact Nat.zero_le _
  have hcard_le : n ≤ f.roots.card := by
    calc
      n = s.card := hcard.symm
      _ = s.val.card := rfl
      _ ≤ f.roots.card := Multiset.card_le_card hle
  have hcard_eq : f.roots.card = n := le_antisymm (f.card_roots'.trans_eq hdeg) hcard_le
  have hms_eq : s.val = f.roots :=
    Multiset.eq_of_le_of_card_le hle (by rw [hcard_eq]; exact hcard.symm.le)
  have hfact := C_leadingCoeff_mul_prod_multiset_X_sub_C (hcard_eq.trans hdeg.symm)
  rw [← hms_eq] at hfact
  rw [Finset.prod_eq_multiset_prod]
  exact hfact.symm

/-- **Finiteness of constant terms for polynomials with $n$ distinct positive roots**: for
$n \ge 2$ and positive integers $a_1, \ldots, a_n$, only finitely many positive integers $a_0$ make
the alternating-sign polynomial $a_n X^n - a_{n-1} X^{n-1} + \cdots + (-1)^n a_0$ have $n$ distinct
positive real roots. -/
theorem finite_pos_const_of_n_distinct_pos_roots {n : ℕ} (hn : 2 ≤ n) {a : ℕ → ℕ}
    (ha : ∀ k ∈ Finset.Icc 1 n, 0 < a k) :
    {a₀ : ℕ | 0 < a₀ ∧ ∃ s : Finset ℝ, s.card = n ∧
      ∀ x ∈ s, 0 < x ∧ (altSignPoly n a a₀).eval x = 0}.Finite := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
  have h1 : 1 ≤ m + 2 := by omega
  have han : 0 < a (m + 2) := ha (m + 2) (Finset.mem_Icc.mpr ⟨h1, le_rfl⟩)
  let g : ℝ[X] := altSignHomog (m + 2) a
  have hg' : g.derivative ≠ 0 := derivative_altSignHomog_ne_zero (by omega) han
  let Z : Finset ℝ := g.derivative.roots.toFinset
  let B : ℝ := ∑ z ∈ Z, |g.eval z|
  refine (Set.finite_Iic (Nat.floor B)).subset ?_
  rintro a₀ ⟨_, s, hscard, hsroots⟩
  rw [Set.mem_Iic]
  let f : ℝ[X] := altSignPoly (m + 2) a a₀
  have hfdeg : f.natDegree = m + 2 := natDegree_altSignPoly h1 han a₀
  have hflc : f.leadingCoeff = (a (m + 2) : ℝ) := leadingCoeff_altSignPoly h1 han a₀
  have hf0 : f ≠ 0 := by
    intro h0
    have := congrArg leadingCoeff h0
    rw [hflc, leadingCoeff_zero] at this
    exact (Nat.cast_ne_zero.mpr han.ne') this
  have hffact : f = C (a (m + 2) : ℝ) * ∏ r ∈ s, (X - C r) := by
    rw [← hflc]
    exact eq_C_mul_prod_of_card_roots hfdeg hf0 hscard fun x hx ↦ (hsroots x hx).2
  let e : Fin (m + 2) ↪o ℝ := s.orderEmbOfFin hscard
  have hr01 : e 0 < e 1 := e.strictMono (by simp)
  have hmem_e : ∀ i : Fin (m + 2), e i ∈ s := fun i ↦ s.orderEmbOfFin_mem hscard i
  have heval0 : f.eval (e 0) = 0 := (hsroots (e 0) (hmem_e 0)).2
  have heval1 : f.eval (e 1) = 0 := (hsroots (e 1) (hmem_e 1)).2
  obtain ⟨α, hαIoo, hderiv⟩ :=
    exists_deriv_eq_zero hr01 f.continuousOn (heval0.trans heval1.symm)
  have hαZ : α ∈ Z := by
    rw [Multiset.mem_toFinset, mem_roots hg', IsRoot, ← derivative_altSignPoly (m + 2) a a₀,
      ← Polynomial.deriv]
    exact hderiv
  have hfeval : f.eval α = (a (m + 2) : ℝ) * ∏ i : Fin (m + 2), (α - e i) := by
    have hprod_eval : (∏ r ∈ s, (X - C r : ℝ[X])).eval α = ∏ r ∈ s, (α - r) := by
      change evalRingHom α (∏ r ∈ s, (X - C r)) = _
      rw [map_prod]
      simp [evalRingHom]
    calc
      f.eval α = (C (a (m + 2) : ℝ) * ∏ r ∈ s, (X - C r)).eval α := by rw [← hffact]
      _ = (a (m + 2) : ℝ) * ∏ r ∈ s, (α - r) := by rw [eval_mul, eval_C, hprod_eval]
      _ = (a (m + 2) : ℝ) * ∏ i : Fin (m + 2), (α - e i) := by
        rw [← s.map_orderEmbOfFin_univ hscard, Finset.prod_map]
        rfl
  have hsign_pos : 0 < (-1 : ℝ) ^ (m + 1) * f.eval α := by
    have hprod_flip :
        (-1 : ℝ) ^ (m + 1) * ∏ i : Fin (m + 2), (α - e i) =
          (α - e 0) * ∏ j : Fin (m + 1), (e j.succ - α) := by
      rw [Fin.prod_univ_succ]
      have hneg_prod : (-1 : ℝ) ^ (m + 1) = ∏ _j : Fin (m + 1), (-1 : ℝ) := by simp
      rw [hneg_prod, mul_left_comm, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      ring
    have hpos_prod : 0 < ∏ j : Fin (m + 1), (e j.succ - α) := by
      refine Finset.prod_pos fun j _ ↦ ?_
      have hj1 : (1 : Fin (m + 2)) ≤ j.succ := by
        rw [Fin.le_iff_val_le_val]
        exact Nat.succ_pos j.val
      have he1j : e 1 ≤ e j.succ := e.monotone hj1
      linarith [hαIoo.2]
    have hpos0 : 0 < α - e 0 := sub_pos.mpr hαIoo.1
    have han_pos : (0 : ℝ) < (a (m + 2) : ℝ) := Nat.cast_pos.mpr han
    have hrew : (-1 : ℝ) ^ (m + 1) * f.eval α =
        (a (m + 2) : ℝ) * ((α - e 0) * ∏ j : Fin (m + 1), (e j.succ - α)) := by
      rw [hfeval, mul_left_comm, hprod_flip]
    rw [hrew]
    positivity
  have hfeval_add : f.eval α = g.eval α + (-1 : ℝ) ^ (m + 2) * (a₀ : ℝ) := by
    change (altSignHomog (m + 2) a + C ((-1 : ℝ) ^ (m + 2) * (a₀ : ℝ))).eval α = _
    rw [eval_add, eval_C]
  have hsign_const : (-1 : ℝ) ^ (m + 1) * ((-1 : ℝ) ^ (m + 2) * (a₀ : ℝ)) = -(a₀ : ℝ) := by
    have hp : (-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ (m + 2) = -1 := by
      rw [pow_succ (-1 : ℝ) (m + 1), ← mul_assoc, ← sq, ← pow_mul, mul_comm (m + 1) 2, pow_mul,
        neg_one_sq, one_pow, one_mul]
    calc
      (-1 : ℝ) ^ (m + 1) * ((-1 : ℝ) ^ (m + 2) * (a₀ : ℝ)) =
          ((-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ (m + 2)) * (a₀ : ℝ) := by ring
      _ = -(a₀ : ℝ) := by rw [hp, neg_one_mul]
  have ha0_lt_abs : (a₀ : ℝ) < |g.eval α| := by
    rw [hfeval_add, mul_add, hsign_const] at hsign_pos
    have hlt : (a₀ : ℝ) < (-1 : ℝ) ^ (m + 1) * g.eval α := by linarith
    have hle_abs : (-1 : ℝ) ^ (m + 1) * g.eval α ≤ |g.eval α| := by
      calc
        (-1 : ℝ) ^ (m + 1) * g.eval α ≤ |(-1 : ℝ) ^ (m + 1) * g.eval α| := le_abs_self _
        _ = |(-1 : ℝ) ^ (m + 1)| * |g.eval α| := abs_mul _ _
        _ = |g.eval α| := by rw [abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact hlt.trans_le hle_abs
  have habs_le_B : |g.eval α| ≤ B :=
    Finset.single_le_sum (f := fun z : ℝ ↦ |g.eval z|) (fun _ _ ↦ abs_nonneg _) hαZ
  exact Nat.le_floor (ha0_lt_abs.le.trans habs_le_B)

/-- **Sharpness at degree $n = 1$**: for $n = 1$ and $a_1 = 1$, the alternating-sign polynomial is
$X - a_0$, which has $1$ positive real root $x = a_0$ for every positive integer $a_0$, so the set
of admissible positive constant terms is infinite. -/
theorem infinite_pos_const_has_one_pos_root_deg_one :
    {a₀ : ℕ | 0 < a₀ ∧ ∃ s : Finset ℝ, s.card = 1 ∧
      ∀ x ∈ s, 0 < x ∧ (altSignPoly 1 (fun _ ↦ 1) a₀).eval x = 0} = {a₀ : ℕ | 0 < a₀} ∧
    {a₀ : ℕ | 0 < a₀ ∧ ∃ s : Finset ℝ, s.card = 1 ∧
      ∀ x ∈ s, 0 < x ∧ (altSignPoly 1 (fun _ ↦ 1) a₀).eval x = 0}.Infinite := by
  have heq :
      {a₀ : ℕ | 0 < a₀ ∧ ∃ s : Finset ℝ, s.card = 1 ∧
        ∀ x ∈ s, 0 < x ∧ (altSignPoly 1 (fun _ ↦ 1) a₀).eval x = 0} = {a₀ : ℕ | 0 < a₀} := by
    ext a₀
    simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
    intro ha₀
    refine ⟨{(a₀ : ℝ)}, Finset.card_singleton _, ?_⟩
    intro x hx
    rw [Finset.mem_singleton] at hx
    subst hx
    refine ⟨Nat.cast_pos.mpr ha₀, ?_⟩
    simp [eval_altSignPoly]
  refine ⟨heq, ?_⟩
  rw [heq]
  exact Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ k + 1)
    (fun _ _ h ↦ Nat.succ.inj h) (fun k ↦ Nat.succ_pos k)

/-- **Finiteness of totally positive algebraic integers of fixed degree and bounded trace**: in any
characteristic-zero field $L$, for $n > 0$ and $M > 0$, only finitely many algebraic integers
$\alpha \in L$ generate a totally real simple extension $\mathbb{Q}(\alpha)$ of degree $n$ in which
$\alpha$ is totally positive and $\mathrm{tr}_{\mathbb{Q}(\alpha)/\mathbb{Q}}(\alpha) < M$. -/
theorem finite_totallyPosAlgInt_natDegree_eq_trace_lt {L : Type*} [Field L] [CharZero L]
    {n : ℕ} (hn : 0 < n) {M : ℝ} (hM : 0 < M) :
    {α : L | IsIntegral ℤ α ∧ NumberField.IsTotallyReal ℚ⟮α⟯ ∧
      NumberField.IsTotallyPositive (IntermediateField.AdjoinSimple.gen ℚ α) ∧
      (minpoly ℚ α).natDegree = n ∧
      (Algebra.trace ℚ ℚ⟮α⟯ (IntermediateField.AdjoinSimple.gen ℚ α) : ℝ) < M}.Finite := by
  classical
  let C : ℕ := Nat.ceil ((M + 1) ^ n * (n.choose (n / 2) : ℝ))
  have h1lt : (1 : ℝ) < (M + 1) ^ n := one_lt_pow₀ (by linarith) hn.ne'
  have hchoose_pos : (1 : ℝ) ≤ (n.choose (n / 2) : ℝ) := by
    exact_mod_cast Nat.succ_le_iff.mpr (Nat.choose_pos (n.div_le_self 2))
  have h1leC : (1 : ℤ) ≤ (C : ℤ) := by
    have hprod : (1 : ℝ) ≤ (M + 1) ^ n * (n.choose (n / 2) : ℝ) :=
      one_le_mul_of_one_le_of_one_le h1lt.le hchoose_pos
    exact_mod_cast hprod.trans (Nat.le_ceil _)
  refine (bUnion_roots_finite (algebraMap ℤ L) n (Set.finite_Icc (-C : ℤ) C)).subset ?_
  rintro α ⟨hint, htr, hpos, hdeg, htrace⟩
  rw [Set.mem_iUnion₂]
  have hintQ : IsIntegral ℚ α := IsIntegral.tower_top hint
  let γ : ℚ⟮α⟯ := IntermediateField.AdjoinSimple.gen ℚ α
  have hfd : FiniteDimensional ℚ ℚ⟮α⟯ := IntermediateField.adjoin.finiteDimensional hintQ
  have hnf : NumberField ℚ⟮α⟯ := { to_charZero := inferInstance, to_finiteDimensional := hfd }
  have hmin_eq : minpoly ℚ γ = minpoly ℚ α :=
    (minpoly.algebraMap_eq (algebraMap ℚ⟮α⟯ L).injective γ).symm
  have hmap_min : (minpoly ℤ α).map (algebraMap ℤ ℚ) = minpoly ℚ α :=
    (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint).symm
  have hdegZ : (minpoly ℤ α).natDegree = n := by
    rw [← (minpoly.monic hint).natDegree_map (algebraMap ℤ ℚ), hmap_min, hdeg]
  refine ⟨minpoly ℤ α, ⟨hdegZ.le, fun i ↦ ?_⟩, ?_⟩
  · rcases lt_trichotomy i n with hin | rfl | hni
    · have hroots_le : ∀ z ∈ ((minpoly ℚ γ).map (algebraMap ℚ ℂ)).roots, ‖z‖ ≤ M := by
        intro z hz
        have hz' : z ∈ (minpoly ℚ γ).rootSet ℂ := by
          rwa [rootSet_def, aroots_def, Finset.mem_coe, Multiset.mem_toFinset]
        obtain ⟨φ, rfl⟩ :=
          (NumberField.Embeddings.range_eval_eq_rootSet_minpoly ℚ⟮α⟯ ℂ γ).symm.subset hz'
        exact (norm_complexEmbedding_le_trace_of_isTotallyPositive hpos φ).trans htrace.le
      have hint_γ : IsIntegral ℚ γ := Algebra.IsSeparable.isIntegral ℚ γ
      have hcoeff_le := coeff_le_of_roots_le (f := algebraMap ℚ ℂ) i (minpoly.monic hint_γ)
        (IsAlgClosed.splits _) hroots_le
      have hdeg_γ : (minpoly ℚ γ).natDegree = n := by rw [hmin_eq, hdeg]
      rw [hdeg_γ] at hcoeff_le
      have hnorm_eq :
          ‖((minpoly ℚ γ).map (algebraMap ℚ ℂ)).coeff i‖ = |((minpoly ℤ α).coeff i : ℝ)| := by
        rw [hmin_eq, ← hmap_min, Polynomial.coeff_map, Polynomial.coeff_map,
          ← IsScalarTower.algebraMap_apply ℤ ℚ ℂ, eq_intCast, Complex.norm_intCast]
      rw [hnorm_eq] at hcoeff_le
      have hpow_le : M ^ (n - i) ≤ (M + 1) ^ n :=
        (pow_le_pow_left₀ hM.le (by linarith) (n - i)).trans
          (pow_le_pow_right₀ (by linarith) (Nat.sub_le n i))
      have hch_le : (n.choose i : ℝ) ≤ (n.choose (n / 2) : ℝ) := by
        exact_mod_cast i.choose_le_middle n
      have habs_le : |((minpoly ℤ α).coeff i : ℝ)| ≤ (C : ℝ) := by
        refine (hcoeff_le.trans ?_).trans (Nat.le_ceil _)
        exact mul_le_mul hpow_le hch_le (Nat.cast_nonneg _) (by positivity)
      rw [Set.mem_Icc, ← abs_le]
      exact_mod_cast habs_le
    · rw [← hdegZ, coeff_natDegree, (minpoly.monic hint).leadingCoeff, Set.mem_Icc]
      omega
    · rw [coeff_eq_zero_of_natDegree_lt (hdegZ.trans_lt hni), Set.mem_Icc]
      omega
  · rw [Finset.mem_coe, Multiset.mem_toFinset,
      mem_roots ((minpoly.monic hint).map (algebraMap ℤ L)).ne_zero,
      IsRoot, eval_map, ← aeval_def, minpoly.aeval ℤ α]

section BoundedTraceCorollaries

variable {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyReal K]

/-- **Finiteness of totally positive algebraic integers of bounded trace**: in a totally real
number field $K$, for any real bound $M$, only finitely many $\alpha \in \mathcal{O}_K^+$ satisfy
$\mathrm{tr}_{K/\mathbb{Q}}(\alpha) \le M$. -/
theorem finite_totallyPosIntegers_trace_le (M : ℝ) :
    {α : 𝓞 K | α ∈ totallyPosIntegers K ∧ (Algebra.trace ℚ K (α : K) : ℝ) ≤ M}.Finite := by
  refine (NumberField.finite_ringOfIntegers_of_forall_realEmbedding_abs_le (K := K) M).subset ?_
  rintro α ⟨hα, htr⟩ σ
  rw [abs_of_pos (hα.pos_of_ringHom_real σ)]
  exact (ringHom_real_le_trace_of_isTotallyPositive hα σ).trans htr

theorem finite_totallyPosOrZero_trace_le (M : ℝ) :
    {α : 𝓞 K | α ∈ totallyPosOrZero K ∧ (Algebra.trace ℚ K (α : K) : ℝ) ≤ M}.Finite := by
  refine ((finite_totallyPosIntegers_trace_le (K := K) M).insert 0).subset ?_
  rintro α ⟨hα, htr⟩
  rcases mem_totallyPosOrZero.mp hα with rfl | hα'
  · exact Set.mem_insert 0 _
  · exact Set.mem_insert_of_mem 0 ⟨hα', htr⟩

/-- **Finiteness of totally positive additive decompositions**: for every
$\delta \in \mathcal{O}_K^+$, only finitely many pairs $(\alpha, \beta) \in \mathcal{O}_K^+ \times
\mathcal{O}_K^+$ satisfy $\alpha + \beta = \delta$. -/
theorem finite_add_eq_totallyPosIntegers {δ : 𝓞 K} (hδ : δ ∈ totallyPosIntegers K) :
    {p : 𝓞 K × 𝓞 K | p.1 ∈ totallyPosIntegers K ∧ p.2 ∈ totallyPosIntegers K ∧
      p.1 + p.2 = δ}.Finite := by
  have hδ_tr : 1 ≤ Algebra.trace ℤ (𝓞 K) δ := one_le_trace_int_of_mem_totallyPosIntegers hδ
  let N : ℕ := (Algebra.trace ℤ (𝓞 K) δ).toNat
  have hN : (N : ℤ) = Algebra.trace ℤ (𝓞 K) δ := Int.toNat_of_nonneg (by omega)
  let S : Set (𝓞 K) :=
    {α : 𝓞 K | α ∈ totallyPosIntegers K ∧ (Algebra.trace ℚ K (α : K) : ℝ) ≤ (N : ℝ)}
  have hS : S.Finite := finite_totallyPosIntegers_trace_le (N : ℝ)
  refine (hS.prod hS).subset ?_
  rintro ⟨α, β⟩ ⟨hα, hβ, hsum⟩
  have htr_sum : Algebra.trace ℤ (𝓞 K) α + Algebra.trace ℤ (𝓞 K) β = Algebra.trace ℤ (𝓞 K) δ := by
    rw [← map_add, hsum]
  have hα1 : 1 ≤ Algebra.trace ℤ (𝓞 K) α := one_le_trace_int_of_mem_totallyPosIntegers hα
  have hβ1 : 1 ≤ Algebra.trace ℤ (𝓞 K) β := one_le_trace_int_of_mem_totallyPosIntegers hβ
  refine ⟨⟨hα, ?_⟩, ⟨hβ, ?_⟩⟩
  · rw [trace_rat_eq_trace_int_real]
    exact_mod_cast (show Algebra.trace ℤ (𝓞 K) α ≤ (N : ℤ) by omega)
  · rw [trace_rat_eq_trace_int_real]
    exact_mod_cast (show Algebra.trace ℤ (𝓞 K) β ≤ (N : ℤ) by omega)

/-- For every $\delta \in \mathcal{O}_K$, only finitely many pairs
$(\alpha, \beta) \in (\mathcal{O}_K^+ \cup \{0\}) \times (\mathcal{O}_K^+ \cup \{0\})$ satisfy
$\alpha + \beta = \delta$. -/
theorem finite_add_eq_totallyPosOrZero (δ : 𝓞 K) :
    {p : 𝓞 K × 𝓞 K | p.1 ∈ totallyPosOrZero K ∧ p.2 ∈ totallyPosOrZero K ∧
      p.1 + p.2 = δ}.Finite := by
  by_cases hδ0 : δ = 0
  · subst hδ0
    refine (Set.finite_singleton ((0 : 𝓞 K), (0 : 𝓞 K))).subset ?_
    rintro ⟨α, β⟩ ⟨hα, hβ, hsum⟩
    have ⟨hα0, hβ0⟩ := (add_eq_zero_iff_of_mem_totallyPosOrZero hα hβ).mp hsum
    exact Set.mem_singleton_iff.mpr (Prod.ext hα0 hβ0)
  · by_cases hδ : δ ∈ totallyPosIntegers K
    · refine (((finite_add_eq_totallyPosIntegers hδ).insert (0, δ)).insert (δ, 0)).subset ?_
      rintro ⟨α, β⟩ ⟨hα, hβ, hsum⟩
      rcases mem_totallyPosOrZero.mp hα with rfl | hα'
      · simp [← hsum]
      · rcases mem_totallyPosOrZero.mp hβ with rfl | hβ'
        · simp [← hsum]
        · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨hα', hβ', hsum⟩)
    · refine Set.finite_empty.subset ?_
      rintro ⟨α, β⟩ ⟨hα, hβ, rfl⟩
      rcases mem_totallyPosOrZero.mp (add_mem_totallyPosOrZero hα hβ) with h0 | hpos
      · exact hδ0 h0
      · exact hδ hpos

end BoundedTraceCorollaries

/-- The finite additive antidiagonal of pairs $(\alpha, \beta) \in (\mathcal{O}_K^+ \cup \{0\})^2$
satisfying $\alpha + \beta = \delta$. -/
noncomputable def addAntidiag (K : Type*) [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    (δ : 𝓞 K) : Finset (𝓞 K × 𝓞 K) :=
  (finite_add_eq_totallyPosOrZero δ).toFinset

theorem addAntidiag_def (K : Type*) [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    (δ : 𝓞 K) : addAntidiag K δ = (finite_add_eq_totallyPosOrZero δ).toFinset :=
  rfl

section AddAntidiagLemmas

variable {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyReal K]

@[simp, grind =]
theorem mem_addAntidiag {δ : 𝓞 K} {p : 𝓞 K × 𝓞 K} :
    p ∈ addAntidiag K δ ↔
      p.1 ∈ totallyPosOrZero K ∧ p.2 ∈ totallyPosOrZero K ∧ p.1 + p.2 = δ := by
  simp [addAntidiag_def]

theorem addAntidiag_eq_empty_of_notMem {δ : 𝓞 K} (hδ : δ ∉ totallyPosOrZero K) :
    addAntidiag K δ = ∅ := by
  ext ⟨α, β⟩
  simp only [mem_addAntidiag, Finset.notMem_empty, iff_false]
  rintro ⟨hα, hβ, rfl⟩
  exact hδ (add_mem_totallyPosOrZero hα hβ)

@[simp]
theorem addAntidiag_zero : addAntidiag K 0 = {(0, 0)} := by
  ext ⟨α, β⟩
  simp only [mem_addAntidiag, Finset.mem_singleton, Prod.mk.injEq]
  refine ⟨fun ⟨hα, hβ, hsum⟩ ↦ (add_eq_zero_iff_of_mem_totallyPosOrZero hα hβ).mp hsum, ?_⟩
  rintro ⟨rfl, rfl⟩
  simp

/-- Swapping coordinates preserves membership in `addAntidiag K δ`. -/
theorem swap_mem_addAntidiag {δ : 𝓞 K} {p : 𝓞 K × 𝓞 K} :
    p.swap ∈ addAntidiag K δ ↔ p ∈ addAntidiag K δ := by
  rcases p with ⟨α, β⟩
  simp only [Prod.swap_prod_mk, mem_addAntidiag]
  exact ⟨fun ⟨h1, h2, hs⟩ ↦ ⟨h2, h1, by rw [add_comm]; exact hs⟩,
    fun ⟨h1, h2, hs⟩ ↦ ⟨h2, h1, by rw [add_comm]; exact hs⟩⟩

end AddAntidiagLemmas

/-! ### Partitions over Totally Real Number Fields and Finiteness -/

/-- An unordered partition over $K$, represented by a finite multiset of totally positive algebraic
integers in $\mathcal{O}_K^+$. -/
@[ext]
structure Partition (K : Type*) [Field K] where
  /-- Multiset of totally positive algebraic integer parts. -/
  parts : Multiset (𝓞 K)
  /-- Every part lies in $\mathcal{O}_K^+$. -/
  parts_totallyPos : ∀ x ∈ parts, x ∈ totallyPosIntegers K

/-- The empty partition over $K$ with zero parts. -/
def emptyPartition (K : Type*) [Field K] : Partition K :=
  ⟨0, by simp⟩

section PartitionField

variable {K : Type*} [Field K]

@[simp, grind =]
theorem emptyPartition_parts : (emptyPartition K).parts = 0 :=
  rfl

theorem parts_sum_mem_totallyPosOrZero (μ : Partition K) :
    μ.parts.sum ∈ totallyPosOrZero K :=
  multiset_sum_mem_totallyPosOrZero fun x hx ↦ subset_totallyPosOrZero (μ.parts_totallyPos x hx)

theorem parts_sum_mem_totallyPosIntegers_of_parts_ne_zero {μ : Partition K}
    (hμ : μ.parts ≠ 0) : μ.parts.sum ∈ totallyPosIntegers K := by
  rcases μ with ⟨m, hm⟩
  dsimp only at hμ ⊢
  induction m using Multiset.induction_on with
  | empty => exact (hμ rfl).elim
  | @cons a m ih =>
    rw [Multiset.sum_cons]
    by_cases hm0 : m = 0
    · subst hm0
      simpa using hm a (Multiset.mem_cons_self a 0)
    · exact add_mem_totallyPosIntegers (hm a (Multiset.mem_cons_self a m))
        (ih (fun x hx ↦ hm x (Multiset.mem_cons_of_mem hx)) hm0)

/-- Multiplicity of $x \in \mathcal{O}_K$ as a part of $\mu \in \mathrm{Partition}\,K$. -/
noncomputable def partMult (μ : Partition K) (x : 𝓞 K) : ℕ :=
  @Multiset.count (𝓞 K) (Classical.decEq (𝓞 K)) x μ.parts

theorem partMult_def (μ : Partition K) (x : 𝓞 K) :
    partMult μ x = @Multiset.count (𝓞 K) (Classical.decEq (𝓞 K)) x μ.parts :=
  rfl

theorem partMult_eq_count [DecidableEq (𝓞 K)] (μ : Partition K) (x : 𝓞 K) :
    partMult μ x = Multiset.count x μ.parts := by
  rw [partMult_def]
  congr!

@[simp, grind =]
theorem partMult_emptyPartition (x : 𝓞 K) : partMult (emptyPartition K) x = 0 := by
  classical
  simp [partMult_eq_count]

@[simp, grind =]
theorem partMult_pos_iff {μ : Partition K} {x : 𝓞 K} :
    0 < partMult μ x ↔ x ∈ μ.parts := by
  classical
  rw [partMult_eq_count, Multiset.count_pos]

@[simp, grind =]
theorem partMult_eq_zero_iff {μ : Partition K} {x : 𝓞 K} :
    partMult μ x = 0 ↔ x ∉ μ.parts := by
  classical
  rw [partMult_eq_count, Multiset.count_eq_zero]

theorem partMult_eq_zero_of_notMem {μ : Partition K} {x : 𝓞 K} (hx : x ∉ μ.parts) :
    partMult μ x = 0 :=
  partMult_eq_zero_iff.mpr hx

theorem Partition.ext_partMult {μ₁ μ₂ : Partition K}
    (h : ∀ x : 𝓞 K, partMult μ₁ x = partMult μ₂ x) : μ₁ = μ₂ := by
  classical
  ext1
  rw [Multiset.ext]
  intro x
  simpa [partMult_eq_count] using h x

/-- Adjoining a totally positive part $a \in \mathcal{O}_K^+$ to a partition $\mu$. -/
def consPartition (a : 𝓞 K) (ha : a ∈ totallyPosIntegers K) (μ : Partition K) : Partition K where
  parts := a ::ₘ μ.parts
  parts_totallyPos x hx := by
    rcases Multiset.mem_cons.mp hx with rfl | hx'
    · exact ha
    · exact μ.parts_totallyPos x hx'

@[simp, grind =]
theorem consPartition_parts (a : 𝓞 K) (ha : a ∈ totallyPosIntegers K) (μ : Partition K) :
    (consPartition a ha μ).parts = a ::ₘ μ.parts :=
  rfl

@[simp]
theorem partMult_consPartition_self (a : 𝓞 K) (ha : a ∈ totallyPosIntegers K) (μ : Partition K) :
    partMult (consPartition a ha μ) a = partMult μ a + 1 := by
  classical
  simp [partMult_eq_count]

theorem partMult_consPartition_of_ne {a x : 𝓞 K} (ha : a ∈ totallyPosIntegers K) (μ : Partition K)
    (h : x ≠ a) : partMult (consPartition a ha μ) x = partMult μ x := by
  classical
  rw [partMult_eq_count, partMult_eq_count, consPartition_parts, Multiset.count_cons_of_ne h]

/-- Disjoint-union sum of two partitions over $K$. -/
def addPartition (μ₁ μ₂ : Partition K) : Partition K where
  parts := μ₁.parts + μ₂.parts
  parts_totallyPos x hx := by
    rcases Multiset.mem_add.mp hx with hx₁ | hx₂
    · exact μ₁.parts_totallyPos x hx₁
    · exact μ₂.parts_totallyPos x hx₂

@[simp, grind =]
theorem addPartition_parts (μ₁ μ₂ : Partition K) :
    (addPartition μ₁ μ₂).parts = μ₁.parts + μ₂.parts :=
  rfl

@[simp]
theorem partMult_addPartition (μ₁ μ₂ : Partition K) (x : 𝓞 K) :
    partMult (addPartition μ₁ μ₂) x = partMult μ₁ x + partMult μ₂ x := by
  classical
  simp [partMult_eq_count]

/-- Partition consisting of $k$ copies of a totally positive algebraic integer $a$. -/
def replicatePartition (k : ℕ) (a : 𝓞 K) (ha : a ∈ totallyPosIntegers K) : Partition K where
  parts := Multiset.replicate k a
  parts_totallyPos _ hx := (Multiset.eq_of_mem_replicate hx) ▸ ha

@[simp, grind =]
theorem replicatePartition_parts (k : ℕ) (a : 𝓞 K) (ha : a ∈ totallyPosIntegers K) :
    (replicatePartition k a ha).parts = Multiset.replicate k a :=
  rfl

@[simp]
theorem partMult_replicatePartition_self (k : ℕ) (a : 𝓞 K) (ha : a ∈ totallyPosIntegers K) :
    partMult (replicatePartition k a ha) a = k := by
  classical
  simp [partMult_eq_count]

theorem partMult_replicatePartition_of_ne (k : ℕ) {a x : 𝓞 K} (ha : a ∈ totallyPosIntegers K)
    (h : x ≠ a) : partMult (replicatePartition k a ha) x = 0 := by
  classical
  rw [partMult_eq_count, replicatePartition_parts, Multiset.count_replicate,
    ite_eq_right_iff.mpr fun hax ↦ (h hax.symm).elim]

/-- Constructing a `Partition K` from a finitely supported multiplicity function
$f : \mathcal{O}_K \to_0 \mathbb{N}$ supported inside $\mathcal{O}_K^+$. -/
def partitionOfFinsupp (f : 𝓞 K →₀ ℕ)
    (hf : ∀ x ∈ f.support, x ∈ totallyPosIntegers K) : Partition K where
  parts := f.toMultiset
  parts_totallyPos x hx := hf x ((Finsupp.mem_toMultiset f x).mp hx)

@[simp, grind =]
theorem partitionOfFinsupp_parts (f : 𝓞 K →₀ ℕ)
    (hf : ∀ x ∈ f.support, x ∈ totallyPosIntegers K) :
    (partitionOfFinsupp f hf).parts = f.toMultiset :=
  rfl

@[simp]
theorem partMult_partitionOfFinsupp (f : 𝓞 K →₀ ℕ)
    (hf : ∀ x ∈ f.support, x ∈ totallyPosIntegers K) (x : 𝓞 K) :
    partMult (partitionOfFinsupp f hf) x = f x := by
  classical
  rw [partMult_eq_count, partitionOfFinsupp_parts, Finsupp.count_toMultiset]

/-- The sum of the parts of `partitionOfFinsupp f hf` equals $\sum_x f(x) \cdot x$. -/
theorem sum_parts_partitionOfFinsupp (f : 𝓞 K →₀ ℕ)
    (hf : ∀ x ∈ f.support, x ∈ totallyPosIntegers K) :
    (partitionOfFinsupp f hf).parts.sum = f.sum fun x c ↦ c • x := by
  rw [partitionOfFinsupp_parts, Finsupp.sum_toMultiset]

theorem sum_partMult_smul_eq_sum {s : Finset (𝓞 K)} (μ : Partition K)
    (hs : ∀ x ∈ μ.parts, x ∈ s) :
    ∑ x ∈ s, partMult μ x • x = μ.parts.sum := by
  classical
  have hsub : μ.parts.toFinset ⊆ s := fun x hx ↦ hs x (Multiset.mem_toFinset.mp hx)
  calc
    ∑ x ∈ s, partMult μ x • x = ∑ x ∈ s, Multiset.count x μ.parts • x :=
      Finset.sum_congr rfl fun x _ ↦ by rw [partMult_eq_count]
    _ = ∑ x ∈ μ.parts.toFinset, Multiset.count x μ.parts • x := by
      refine (Finset.sum_subset hsub ?_).symm
      intro x _ hxnot
      rw [Multiset.mem_toFinset] at hxnot
      rw [Multiset.count_eq_zero.mpr hxnot, zero_nsmul]
    _ = μ.parts.sum := (Finset.sum_multiset_count μ.parts).symm

/-- The set $''H''$ of partitions over $K$ whose parts all belong to $H \subseteq \mathcal{O}_K$. -/
def partsIn (H : Set (𝓞 K)) : Set (Partition K) :=
  {μ : Partition K | ∀ x ∈ μ.parts, x ∈ H}

theorem partsIn_def (H : Set (𝓞 K)) :
    partsIn H = {μ : Partition K | ∀ x ∈ μ.parts, x ∈ H} :=
  rfl

@[simp, grind =]
theorem mem_partsIn {H : Set (𝓞 K)} {μ : Partition K} :
    μ ∈ partsIn H ↔ ∀ x ∈ μ.parts, x ∈ H :=
  Iff.rfl

/-- The empty partition belongs to `partsIn H` for every $H$. -/
theorem emptyPartition_mem_partsIn {H : Set (𝓞 K)} : emptyPartition K ∈ partsIn H := by
  simp

@[simp]
theorem partsIn_totallyPosIntegers_eq_univ :
    partsIn (totallyPosIntegers K) = Set.univ := by
  ext μ
  simp only [mem_partsIn, Set.mem_univ, iff_true]
  exact μ.parts_totallyPos

theorem partsIn_mono {H₁ H₂ : Set (𝓞 K)} (h : H₁ ⊆ H₂) : partsIn H₁ ⊆ partsIn H₂ :=
  fun _ hμ x hx ↦ h (hμ x hx)

/-- The set $''H''(\le d)$ of partitions over $K$ whose parts belong to $H$ and in which each part
appears at most $d$ times. -/
def partsInCountLe (H : Set (𝓞 K)) (d : ℕ) : Set (Partition K) :=
  {μ : Partition K | (∀ x ∈ μ.parts, x ∈ H) ∧ ∀ x ∈ μ.parts, partMult μ x ≤ d}

theorem partsInCountLe_def (H : Set (𝓞 K)) (d : ℕ) :
    partsInCountLe H d =
      {μ : Partition K | (∀ x ∈ μ.parts, x ∈ H) ∧ ∀ x ∈ μ.parts, partMult μ x ≤ d} :=
  rfl

@[simp, grind =]
theorem mem_partsInCountLe {H : Set (𝓞 K)} {d : ℕ} {μ : Partition K} :
    μ ∈ partsInCountLe H d ↔
      (∀ x ∈ μ.parts, x ∈ H) ∧ ∀ x ∈ μ.parts, partMult μ x ≤ d :=
  Iff.rfl

theorem mem_partsInCountLe_iff_forall {H : Set (𝓞 K)} {d : ℕ} {μ : Partition K} :
    μ ∈ partsInCountLe H d ↔
      (∀ x ∈ μ.parts, x ∈ H) ∧ ∀ x : 𝓞 K, partMult μ x ≤ d := by
  rw [mem_partsInCountLe]
  refine and_congr_right fun _ ↦ ⟨fun h x ↦ ?_, fun h x _ ↦ h x⟩
  by_cases hx : x ∈ μ.parts
  · exact h x hx
  · rw [partMult_eq_zero_of_notMem hx]
    exact Nat.zero_le d

/-- The empty partition belongs to `partsInCountLe H d` for every $H$ and $d$. -/
theorem emptyPartition_mem_partsInCountLe {H : Set (𝓞 K)} {d : ℕ} :
    emptyPartition K ∈ partsInCountLe H d := by
  simp

@[simp]
theorem partsInCountLe_zero_eq_singleton {H : Set (𝓞 K)} :
    partsInCountLe H 0 = {emptyPartition K} := by
  ext μ
  simp only [mem_partsInCountLe, Nat.le_zero, partMult_eq_zero_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun h ↦ by subst h; simp⟩
  ext1
  simpa using Multiset.eq_zero_of_forall_notMem fun x hx ↦ h x hx hx

theorem partsInCountLe_subset_partsIn (H : Set (𝓞 K)) (d : ℕ) :
    partsInCountLe H d ⊆ partsIn H :=
  fun _ hμ ↦ hμ.1

/-- The restricted partition number $p(S, \delta)$ counting partitions of $\delta$ that belong to
$S \subseteq \mathrm{Partition}\,K$. -/
noncomputable def partCountSub (S : Set (Partition K)) (δ : 𝓞 K) : ℕ :=
  {μ : Partition K | μ.parts.sum = δ ∧ μ ∈ S}.ncard

theorem partCountSub_def (S : Set (Partition K)) (δ : 𝓞 K) :
    partCountSub S δ = {μ : Partition K | μ.parts.sum = δ ∧ μ ∈ S}.ncard :=
  rfl

@[simp]
theorem partCountSub_empty (δ : 𝓞 K) :
    partCountSub (∅ : Set (Partition K)) δ = 0 := by
  simp [partCountSub_def]

theorem partCountSub_congr {S₁ S₂ : Set (Partition K)} {δ : 𝓞 K}
    (h : ∀ μ : Partition K, μ.parts.sum = δ → (μ ∈ S₁ ↔ μ ∈ S₂)) :
    partCountSub S₁ δ = partCountSub S₂ δ := by
  rw [partCountSub_def, partCountSub_def]
  congr 1
  ext μ
  exact and_congr_right (h μ)

theorem partCountSub_eq_of_equiv {S₁ S₂ : Set (Partition K)} {δ : 𝓞 K}
    (e : {μ : Partition K // μ.parts.sum = δ ∧ μ ∈ S₁} ≃
      {μ : Partition K // μ.parts.sum = δ ∧ μ ∈ S₂}) :
    partCountSub S₁ δ = partCountSub S₂ δ := by
  rw [partCountSub_def, partCountSub_def, Set.ncard_def, Set.ncard_def]
  exact Nat.card_congr e

end PartitionField

section PartitionTotallyReal

variable {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyReal K]

/-- Over a totally real number field, the sum of parts of $\mu$ lies in $\mathcal{O}_K^+$ if and
only if $\mu$ is nonempty. -/
@[grind =]
theorem parts_sum_mem_totallyPosIntegers_iff_parts_ne_zero {μ : Partition K} :
    μ.parts.sum ∈ totallyPosIntegers K ↔ μ.parts ≠ 0 := by
  refine ⟨fun h h0 ↦ ?_, parts_sum_mem_totallyPosIntegers_of_parts_ne_zero⟩
  rw [h0, Multiset.sum_zero] at h
  exact zero_notMem_totallyPosIntegers h

theorem parts_eq_zero_iff_sum_eq_zero {μ : Partition K} :
    μ.parts = 0 ↔ μ.parts.sum = 0 := by
  refine ⟨fun h ↦ by simp [h], fun h ↦ ?_⟩
  by_contra hne
  have hpos := parts_sum_mem_totallyPosIntegers_of_parts_ne_zero hne
  rw [h] at hpos
  exact zero_notMem_totallyPosIntegers hpos

theorem eq_emptyPartition_iff_parts_sum_eq_zero {μ : Partition K} :
    μ = emptyPartition K ↔ μ.parts.sum = 0 := by
  rw [Partition.ext_iff, emptyPartition_parts, parts_eq_zero_iff_sum_eq_zero]

/-- The number of parts of any partition $\mu$ over a totally real number field $K$ is bounded by
$|\mathrm{tr}_{\mathcal{O}_K/\mathbb{Z}}(\sum \mu)|$. -/
theorem card_parts_le_natAbs_trace (μ : Partition K) :
    μ.parts.card ≤ (Algebra.trace ℤ (𝓞 K) μ.parts.sum).natAbs := by
  have hle : (μ.parts.card : ℤ) ≤ Algebra.trace ℤ (𝓞 K) μ.parts.sum := by
    rcases μ with ⟨m, hm⟩
    dsimp only
    induction m using Multiset.induction_on with
    | empty => simp
    | @cons a m ih =>
      rw [Multiset.card_cons, Multiset.sum_cons, map_add]
      have ha : 1 ≤ Algebra.trace ℤ (𝓞 K) a :=
        one_le_trace_int_of_mem_totallyPosIntegers (hm a (Multiset.mem_cons_self a m))
      have hm' : (m.card : ℤ) ≤ Algebra.trace ℤ (𝓞 K) m.sum :=
        ih fun x hx ↦ hm x (Multiset.mem_cons_of_mem hx)
      omega
  omega

private lemma list_length_and_elem_trace_le {l : List (𝓞 K)}
    (hl : ∀ x ∈ l, x ∈ totallyPosIntegers K) :
    (l.length : ℤ) ≤ Algebra.trace ℤ (𝓞 K) l.sum ∧
      ∀ x ∈ l, Algebra.trace ℤ (𝓞 K) x ≤ Algebra.trace ℤ (𝓞 K) l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha : 1 ≤ Algebra.trace ℤ (𝓞 K) a :=
      one_le_trace_int_of_mem_totallyPosIntegers (hl a List.mem_cons_self)
    have ⟨hlen, helem⟩ := ih fun x hx ↦ hl x (List.mem_cons_of_mem a hx)
    rw [List.length_cons, List.sum_cons, map_add]
    refine ⟨by omega, fun x hx ↦ ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · omega
    · have hxl := helem x hx'
      omega

/-- **Finiteness of ordered totally positive decompositions**: for every $\delta \in \mathcal{O}_K$,
only finitely many finite lists $[\delta_1, \ldots, \delta_n]$ of elements in $\mathcal{O}_K^+$
satisfy $\delta_1 + \cdots + \delta_n = \delta$. -/
theorem finite_list_sum_eq_totallyPosIntegers (δ : 𝓞 K) :
    {l : List (𝓞 K) | (∀ x ∈ l, x ∈ totallyPosIntegers K) ∧ l.sum = δ}.Finite := by
  let T : Set (𝓞 K) :=
    {x : 𝓞 K | x ∈ totallyPosIntegers K ∧
      (Algebra.trace ℚ K (x : K) : ℝ) ≤ (Algebra.trace ℤ (𝓞 K) δ : ℝ)}
  have hT : T.Finite := finite_totallyPosIntegers_trace_le (Algebra.trace ℤ (𝓞 K) δ : ℝ)
  let N : ℕ := (Algebra.trace ℤ (𝓞 K) δ).natAbs
  have hU : (⋃ k : Fin (N + 1),
      List.ofFn '' {f : Fin k.val → 𝓞 K | ∀ i, f i ∈ T}).Finite := by
    refine Set.finite_iUnion fun k ↦ ?_
    have hpi : {f : Fin k.val → 𝓞 K | ∀ i, f i ∈ T}.Finite :=
      (Set.Finite.pi fun _ ↦ hT).subset fun f hf i _ ↦ hf i
    exact hpi.image List.ofFn
  refine hU.subset ?_
  rintro l ⟨hlpos, rfl⟩
  have ⟨hlen, helem⟩ := list_length_and_elem_trace_le hlpos
  rw [Set.mem_iUnion]
  refine ⟨⟨l.length, by omega⟩, fun i : Fin l.length ↦ l[i], ?_, List.ofFn_getElem⟩
  intro i
  have hmem : l[i] ∈ l := List.getElem_mem i.isLt
  refine ⟨hlpos l[i] hmem, ?_⟩
  change (Algebra.trace ℚ K (l[i] : K) : ℝ) ≤ (Algebra.trace ℤ (𝓞 K) l.sum : ℝ)
  rw [trace_rat_eq_trace_int_real]
  exact Int.cast_le.mpr (helem l[i] hmem)

/-- **Finiteness of partitions over $K$**: for every $\delta \in \mathcal{O}_K$, only finitely many
partitions $\mu \in \mathrm{Partition}\,K$ satisfy $\sum \mu = \delta$. -/
theorem finite_partitions_sum_eq (δ : 𝓞 K) :
    {μ : Partition K | μ.parts.sum = δ}.Finite := by
  classical
  let toPart : List (𝓞 K) → Partition K := fun l ↦
    if hl : ∀ x ∈ l, x ∈ totallyPosIntegers K then
      ⟨(l : Multiset (𝓞 K)), fun x hx ↦ hl x (Multiset.mem_coe.mp hx)⟩
    else emptyPartition K
  refine ((finite_list_sum_eq_totallyPosIntegers (K := K) δ).image toPart).subset ?_
  rintro μ hsum
  obtain ⟨l, hl_eq⟩ := Quotient.exists_rep μ.parts
  have hl_coe : (l : Multiset (𝓞 K)) = μ.parts := hl_eq
  have hlpos : ∀ x ∈ l, x ∈ totallyPosIntegers K :=
    fun x hx ↦ μ.parts_totallyPos x (hl_coe ▸ Multiset.mem_coe.mpr hx)
  refine ⟨l, ⟨hlpos, ?_⟩, ?_⟩
  · rw [← Multiset.sum_coe, hl_coe, hsum]
  · change (if hl : ∀ x ∈ l, x ∈ totallyPosIntegers K then
        (⟨(l : Multiset (𝓞 K)), fun x hx ↦ hl x (Multiset.mem_coe.mp hx)⟩ : Partition K)
      else emptyPartition K) = μ
    split_ifs
    ext1
    exact hl_coe

end PartitionTotallyReal

/-- The finite set of all partitions of $\delta \in \mathcal{O}_K$ into totally positive algebraic
integers of $K$. -/
noncomputable def partitionsOf (K : Type*) [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    (δ : 𝓞 K) : Finset (Partition K) :=
  (finite_partitions_sum_eq δ).toFinset

theorem partitionsOf_def (K : Type*) [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    (δ : 𝓞 K) : partitionsOf K δ = (finite_partitions_sum_eq δ).toFinset :=
  rfl

/-- The unrestricted partition number $p(\delta)$ over $K$. -/
noncomputable def partCount (K : Type*) [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    (δ : 𝓞 K) : ℕ :=
  (partitionsOf K δ).card

theorem partCount_def (K : Type*) [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    (δ : 𝓞 K) : partCount K δ = (partitionsOf K δ).card :=
  rfl

section PartitionsOfLemmas

variable {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyReal K]

@[simp, grind =]
theorem mem_partitionsOf {δ : 𝓞 K} {μ : Partition K} :
    μ ∈ partitionsOf K δ ↔ μ.parts.sum = δ := by
  simp [partitionsOf_def]

@[simp]
theorem partitionsOf_zero : partitionsOf K 0 = {emptyPartition K} := by
  ext μ
  rw [mem_partitionsOf, Finset.mem_singleton, eq_emptyPartition_iff_parts_sum_eq_zero]

theorem partitionsOf_eq_empty_of_notMem {δ : 𝓞 K} (hδ : δ ∉ totallyPosOrZero K) :
    partitionsOf K δ = ∅ := by
  ext μ
  simp only [mem_partitionsOf, Finset.notMem_empty, iff_false]
  rintro rfl
  exact hδ (parts_sum_mem_totallyPosOrZero μ)

theorem partCount_eq_ncard (δ : 𝓞 K) :
    partCount K δ = {μ : Partition K | μ.parts.sum = δ}.ncard := by
  rw [partCount_def, ← Set.ncard_coe_finset]
  congr 1
  ext μ
  simp

@[simp]
theorem partCount_zero : partCount K 0 = 1 := by
  simp [partCount_def]

theorem partCount_eq_zero_of_notMem {δ : 𝓞 K} (hδ : δ ∉ totallyPosOrZero K) :
    partCount K δ = 0 := by
  rw [partCount_def, partitionsOf_eq_empty_of_notMem hδ, Finset.card_empty]

theorem partCountSub_eq_card_filter (S : Set (Partition K)) [DecidablePred (· ∈ S)] (δ : 𝓞 K) :
    partCountSub S δ = ((partitionsOf K δ).filter (· ∈ S)).card := by
  rw [partCountSub_def, ← Set.ncard_coe_finset]
  congr 1
  ext μ
  simp

@[simp]
theorem partCountSub_univ (δ : 𝓞 K) :
    partCountSub (Set.univ : Set (Partition K)) δ = partCount K δ := by
  rw [partCountSub_def, partCount_eq_ncard]
  simp

theorem partCountSub_zero_of_mem {S : Set (Partition K)} (hS : emptyPartition K ∈ S) :
    partCountSub S 0 = 1 := by
  classical
  rw [partCountSub_eq_card_filter, partitionsOf_zero, Finset.filter_singleton,
    ite_eq_left_iff.mpr fun h ↦ (h hS).elim, Finset.card_singleton]

theorem partCountSub_eq_zero_of_notMem {S : Set (Partition K)} {δ : 𝓞 K}
    (hδ : δ ∉ totallyPosOrZero K) : partCountSub S δ = 0 := by
  classical
  rw [partCountSub_eq_card_filter, partitionsOf_eq_empty_of_notMem hδ, Finset.filter_empty,
    Finset.card_empty]

@[simp]
theorem partCountSub_partsIn_zero (H : Set (𝓞 K)) :
    partCountSub (partsIn H) 0 = 1 :=
  partCountSub_zero_of_mem emptyPartition_mem_partsIn

@[simp]
theorem partCountSub_partsInCountLe_zero (H : Set (𝓞 K)) (d : ℕ) :
    partCountSub (partsInCountLe H d) 0 = 1 :=
  partCountSub_zero_of_mem emptyPartition_mem_partsInCountLe

end PartitionsOfLemmas

end Papers.arxiv_2311_18515
