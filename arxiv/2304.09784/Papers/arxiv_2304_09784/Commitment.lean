module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claude Crépeau, John Stuart,
   "Zero-Knowledge MIPs using Homomorphic Commitment Schemes", arXiv:2304.09784,
   https://arxiv.org/abs/2304.09784. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Relativistic Homomorphic Bit Commitment Scheme

Algebraic formalization of the two-prover relativistic commitment scheme over a finite field
$\mathbb{F}_Q$ presented in Section 2 of Claude Crépeau and John Stuart,
*Zero-Knowledge MIPs using Homomorphic Commitment Schemes* (`arXiv:2304.09784`).

## Main definitions

* `Papers.arxiv_2304_09784.relCommit`: the commitment value `a * b + c` in a field `F`.

## Main results

* `Papers.arxiv_2304_09784.relCommit_hiding`: perfect hiding (for every challenge `a`,
  commitment `w`, and candidate message `b`, there is a unique opening key `c`).
* `Papers.arxiv_2304_09784.relCommit_binding`: algebraic binding (opening a commitment `w` to
  two distinct values `b ≠ b'` uniquely determines the challenge `a = (c' - c) / (b - b')`).
* `Papers.arxiv_2304_09784.relCommit_add`, `Papers.arxiv_2304_09784.relCommit_sub`,
  `Papers.arxiv_2304_09784.relCommit_linear_comb`: additive and linear homomorphic properties.
-/

public section

namespace Papers.arxiv_2304_09784

section RelativisticCommitment

variable {F : Type*} [Field F]

/-- The relativistic two-prover commitment `w = a * b + c` to a value `b : F` under challenge
`a : F` and opening key `c : F` (`main.tex`, Section 2.1). -/
@[expose] def relCommit (a b c : F) : F :=
  a * b + c

/-- Perfect hiding (`main.tex`, Section 2.2): given any challenge `a` and commitment `w`, every
candidate committed value `b` admits a unique opening key `c = w - a * b` satisfying
`relCommit a b c = w`. -/
theorem relCommit_hiding (a w b : F) : ∃! c : F, relCommit a b c = w := by
  refine ⟨w - a * b, ?_, fun c hc => ?_⟩
  · simp [relCommit]
  · rw [← hc, relCommit]
    ring

/-- Algebraic binding (`main.tex`, Section 2.3): if the same commitment `w` under challenge `a`
can be opened to two distinct values `b ≠ b'` with keys `c, c'`, then the challenge `a` is
uniquely determined by `(b, c, b', c')` as `(c' - c) / (b - b')`. -/
theorem relCommit_binding {a b b' c c' w : F} (h : relCommit a b c = w)
    (h' : relCommit a b' c' = w) (hne : b ≠ b') :
    a = (c' - c) / (b - b') := by
  have hsub : b - b' ≠ 0 := sub_ne_zero.mpr hne
  have heq : a * (b - b') = c' - c := by
    have h1 : a * b + c = a * b' + c' := by rw [← relCommit, ← relCommit, h, h']
    calc
      a * (b - b') = (a * b + c) - (a * b' + c) := by ring
      _ = (a * b' + c') - (a * b' + c) := by rw [h1]
      _ = c' - c := by ring
  exact eq_div_of_mul_eq hsub heq

/-- Additive homomorphism (`main.tex`, Section 2.4): adding two commitments made under the same
challenge `a` yields a commitment to the sum `b + b'` with key `c + c'`. -/
theorem relCommit_add (a b b' c c' : F) :
    relCommit a b c + relCommit a b' c' = relCommit a (b + b') (c + c') := by
  simp only [relCommit]
  ring

/-- Difference homomorphism (`main.tex`, Section 2.4): subtracting two commitments made under the
same challenge `a` yields a commitment to `b - b'` with key `c - c'`. -/
theorem relCommit_sub (a b b' c c' : F) :
    relCommit a b c - relCommit a b' c' = relCommit a (b - b') (c - c') := by
  simp only [relCommit]
  ring

/-- General linear homomorphism (`main.tex`, Section 2.4): any linear combination of commitments
under the same challenge `a` is a commitment to the corresponding linear combination of values. -/
theorem relCommit_linear_comb {ι : Type*} (s : Finset ι) (a : F) (r b c : ι → F) :
    ∑ i ∈ s, r i * relCommit a (b i) (c i) =
      relCommit a (∑ i ∈ s, r i * b i) (∑ i ∈ s, r i * c i) := by
  simp only [relCommit, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

end RelativisticCommitment

end Papers.arxiv_2304_09784
