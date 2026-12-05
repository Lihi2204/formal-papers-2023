module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamed Hatami, Kaave Hosseini, Shachar
   Lovett, Anthony Ostuni, "Refuting approaches to the log-rank conjecture for XOR functions",
   arXiv:2312.09400, https://arxiv.org/abs/2312.09400. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_09400.RandomSubspaces
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Subspace addressing and refutation of the greedy folding approach (Section 3)

This module formalizes Section 3 (`sec:one`) and Theorem 1.3 (`thm:nogreedy`) of
`arXiv:2312.09400`, together with the addressing warm-up (Example 3.2), the subspace addressing
construction (Example 3.3, `ex:subspaceAddressing`), the Fourier sparsity lower bound
(Claim 3.5, `claim:sizeOfS`), the folding upper bound (Claim 3.7), Theorem 3.1
(`thm:preciseGreedy`), Theorem 1.3 (`thm:nogreedy`), the refutation of the polylogarithmic
greedy folding conjecture (`not_polylogFoldingConjecture`), the parametric improved bound
(Remark 3.8, `rmk:improvedBounds`), and the simple `7k + 1`-query PDT for the subspace
addressing function (Section 5, `sec:conc`).

## Main definitions

* `Papers.arxiv_2312_09400.addressingFn`: the standard addressing function (Example 3.2).
* `Papers.arxiv_2312_09400.subspaceAddressingFn`: the subspace addressing function
  (Example 3.3, `ex:subspaceAddressing`).

## Main results

* `Papers.arxiv_2312_09400.addressingFn_eq_sum`: sum-of-indicators identity for Example 3.2.
* `Papers.arxiv_2312_09400.card_fourierSupport_subspaceAddressing_ge`: **Claim 3.5**
  (`claim:sizeOfS`), `|𝒮| ≥ 2^(6k)`.
* `Papers.arxiv_2312_09400.foldingSize_subspaceAddressing_le`: **Claim 3.7**,
  `|(𝒮 + γ₁) ∩ (𝒮 + γ₂)| ≤ 2^(5k+4)` for all distinct `γ₁, γ₂`.
* `Papers.arxiv_2312_09400.preciseGreedy`: **Theorem 3.1 (`thm:preciseGreedy`)**.
* `Papers.arxiv_2312_09400.noGreedy`: **Theorem 1.3 (`thm:nogreedy`)**, with explicit constant
  `16`, `|(𝒮 + γ₁) ∩ (𝒮 + γ₂)| ≤ 16 * |𝒮|^(5/6)` for infinitely many `n`.
* `Papers.arxiv_2312_09400.not_polylogFoldingConjecture`: refutation of the polylogarithmic
  greedy folding approach.
* `Papers.arxiv_2312_09400.improvedGreedy`: **Remark 3.8 (`rmk:improvedBounds`)**,
  exponent `(4q+1)/(5q+1) → 4/5` via ambient dimension `(6 + 1/q) k`.
* `Papers.arxiv_2312_09400.subspaceAddressing_pdtComplexity_le`: Section 5 observation that the
  subspace addressing function has PDT depth at most `m + 1` (`7k + 1` for `m = 7k`).
-/

public section

namespace Papers.arxiv_2312_09400

open Finset Module Cslib.BitString
open scoped BigOperators

/-! ### Example 3.2: Standard addressing function -/

/-- **Example 3.2 (Addressing)**: `f(x, y) = (-1)^{y_x}` on `𝔽₂^k × 𝔽₂^{𝔽₂^k}`. -/
def addressingFn (k : ℕ) (z : Fin k ⊕ (Fin k → ZMod 2) → ZMod 2) : ℝ :=
  (-1 : ℝ) ^ (z (Sum.inr (z ∘ Sum.inl))).val

/-- The addressing function takes values in `{-1, 1}`. -/
theorem addressingFn_isBooleanSign (k : ℕ) : IsBooleanSign (addressingFn k) := by
  rw [isBooleanSign_iff]
  intro z
  rw [addressingFn]
  rcases zmod2_eq_zero_or_one (z (Sum.inr (z ∘ Sum.inl))) with h | h
  · right; simp [h]
  · left; simp [h, show (1 : ZMod 2).val = 1 from rfl]

/-- Indicator-sum expansion of the addressing function (Example 3.2):
`f(x, y) = ∑_{a ∈ 𝔽₂^k} 𝟙_a(x) (-1)^{y_a}`. -/
theorem addressingFn_eq_sum (k : ℕ) (z : Fin k ⊕ (Fin k → ZMod 2) → ZMod 2) :
    addressingFn k z =
      ∑ a : Fin k → ZMod 2,
        (if z ∘ Sum.inl = a then (1 : ℝ) else 0) * (-1 : ℝ) ^ (z (Sum.inr a)).val := by
  simp [addressingFn]

/-! ### Example 3.3: Subspace addressing function -/

/-- **Example 3.3 (`ex:subspaceAddressing`)**: given a sample `ω : SubspaceSample k m` defining
affine subspaces `A_1, …, A_{2^k} ⊆ 𝔽₂^m`, the subspace addressing function on
`𝔽₂^m × 𝔽₂^{2^k}` is `f(x, y) = 1 + ∑_i 𝟙_{A_i}(x) ((-1)^{y_i} - 1)`. When the `A_i` are pairwise
disjoint, `f(x, y) = (-1)^{y_i}` for `x ∈ A_i` and `f(x, y) = 1` outside `⋃_i A_i`. -/
noncomputable def subspaceAddressingFn {k m : ℕ} (ω : SubspaceSample k m)
    (z : Fin m ⊕ Fin (2 ^ k) → ZMod 2) : ℝ :=
  1 + ∑ i : Fin (2 ^ k),
    (sampleAff ω i : Set (Fin m → ZMod 2)).indicator (fun _ => (1 : ℝ)) (z ∘ Sum.inl) *
      ((-1 : ℝ) ^ (z (Sum.inr i)).val - 1)

/-- When the affine subspaces are pairwise disjoint and `x ∈ A_i`, `f(x, y) = (-1)^{y_i}`. -/
theorem subspaceAddressingFn_of_mem {k m : ℕ} {ω : SubspaceSample k m}
    (hdisj : ∀ i j : Fin (2 ^ k), i ≠ j →
      Disjoint (sampleAff ω i : Set (Fin m → ZMod 2)) (sampleAff ω j : Set (Fin m → ZMod 2)))
    {z : Fin m ⊕ Fin (2 ^ k) → ZMod 2} {i : Fin (2 ^ k)}
    (hx : z ∘ Sum.inl ∈ sampleAff ω i) :
    subspaceAddressingFn ω z = (-1 : ℝ) ^ (z (Sum.inr i)).val := by
  rw [subspaceAddressingFn, Finset.sum_eq_single i]
  · rw [Set.indicator_of_mem hx]
    ring
  · intro j _ hji
    have hnot : z ∘ Sum.inl ∉ sampleAff ω j :=
      Set.disjoint_left.mp (hdisj i j hji.symm) hx
    rw [Set.indicator_of_notMem hnot, zero_mul]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- When `x ∉ ⋃_i A_i`, `f(x, y) = 1`. -/
theorem subspaceAddressingFn_of_notMem {k m : ℕ} (ω : SubspaceSample k m)
    {z : Fin m ⊕ Fin (2 ^ k) → ZMod 2}
    (hx : ∀ i : Fin (2 ^ k), z ∘ Sum.inl ∉ sampleAff ω i) :
    subspaceAddressingFn ω z = 1 := by
  rw [subspaceAddressingFn]
  have hzero : ∀ i ∈ (Finset.univ : Finset (Fin (2 ^ k))),
      (sampleAff ω i : Set (Fin m → ZMod 2)).indicator (fun _ => (1 : ℝ)) (z ∘ Sum.inl) *
        ((-1 : ℝ) ^ (z (Sum.inr i)).val - 1) = 0 := fun i _ => by
    rw [Set.indicator_of_notMem (hx i), zero_mul]
  rw [Finset.sum_eq_zero hzero, add_zero]

/-- When the affine subspaces are pairwise disjoint, `subspaceAddressingFn ω` is
`{-1, 1}`-valued. -/
theorem subspaceAddressingFn_isBooleanSign {k m : ℕ} {ω : SubspaceSample k m}
    (hdisj : ∀ i j : Fin (2 ^ k), i ≠ j →
      Disjoint (sampleAff ω i : Set (Fin m → ZMod 2)) (sampleAff ω j : Set (Fin m → ZMod 2))) :
    IsBooleanSign (subspaceAddressingFn ω) := by
  rw [isBooleanSign_iff]
  intro z
  by_cases hex : ∃ i : Fin (2 ^ k), z ∘ Sum.inl ∈ sampleAff ω i
  · obtain ⟨i, hi⟩ := hex
    rw [subspaceAddressingFn_of_mem hdisj hi]
    rcases zmod2_eq_zero_or_one (z (Sum.inr i)) with h | h
    · right; simp [h]
    · left; simp [h, show (1 : ZMod 2).val = 1 from rfl]
  · push Not at hex
    right
    exact subspaceAddressingFn_of_notMem ω hex

/-! ### Exact Fourier spectrum of `subspaceAddressingFn` -/

/-- Exact Fourier coefficients of `subspaceAddressingFn ω`. -/
theorem fourierCoeff_subspaceAddressingFn {k m : ℕ} (ω : SubspaceSample k m)
    (γ : Fin m ⊕ Fin (2 ^ k) → ZMod 2) :
    fourierCoeff (subspaceAddressingFn ω) γ =
      (if γ = 0 then (1 : ℝ) else 0) +
        ∑ i : Fin (2 ^ k),
          ((if γ ∘ Sum.inr = Pi.single i 1 then
              fourierCoeff ((sampleAff ω i : Set (Fin m → ZMod 2)).indicator (fun _ => (1 : ℝ)))
                (γ ∘ Sum.inl)
            else 0) -
           (if γ ∘ Sum.inr = 0 then
              fourierCoeff ((sampleAff ω i : Set (Fin m → ZMod 2)).indicator (fun _ => (1 : ℝ)))
                (γ ∘ Sum.inl)
            else 0)) := by
  have hfun : subspaceAddressingFn ω =
      fun z => (1 : ℝ) + ∑ i : Fin (2 ^ k),
        ((sampleAff ω i : Set (Fin m → ZMod 2)).indicator (fun _ => (1 : ℝ)) (z ∘ Sum.inl) *
            chi (Pi.single i 1) (z ∘ Sum.inr) -
          (sampleAff ω i : Set (Fin m → ZMod 2)).indicator (fun _ => (1 : ℝ)) (z ∘ Sum.inl) *
            chi 0 (z ∘ Sum.inr)) := by
    funext z
    rw [subspaceAddressingFn]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [chi_single, chi_zero_left, Function.comp_apply]
    ring
  rw [hfun, fourierCoeff_add, fourierCoeff_const, fourierCoeff_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fourierCoeff_sub, fourierCoeff_sum_mul_chi_inr, fourierCoeff_sum_mul_chi_inr]

private theorem pi_single_one_ne_zero {n : ℕ} (i : Fin n) :
    (Pi.single i (1 : ZMod 2) : Fin n → ZMod 2) ≠ 0 := by
  intro h
  have hi := congrFun h i
  simp at hi

private theorem pi_single_one_inj {n : ℕ} {i j : Fin n}
    (h : (Pi.single i (1 : ZMod 2) : Fin n → ZMod 2) = Pi.single j 1) : i = j := by
  by_contra hij
  have hi := congrFun h i
  simp [hij] at hi

/-- On the `y`-slice `γ ∘ Sum.inr = e_i`, the Fourier coefficient of `subspaceAddressingFn ω`
equals that of `𝟙_{A_i}` at `γ ∘ Sum.inl`. -/
theorem fourierCoeff_subspaceAddressingFn_single {k m : ℕ} (ω : SubspaceSample k m)
    (i : Fin (2 ^ k)) (γ : Fin m ⊕ Fin (2 ^ k) → ZMod 2)
    (hy : γ ∘ Sum.inr = Pi.single i 1) :
    fourierCoeff (subspaceAddressingFn ω) γ =
      fourierCoeff ((sampleAff ω i : Set (Fin m → ZMod 2)).indicator (fun _ => (1 : ℝ)))
        (γ ∘ Sum.inl) := by
  rw [fourierCoeff_subspaceAddressingFn]
  have hγ0 : γ ≠ 0 := by
    intro h0
    apply pi_single_one_ne_zero i
    rw [← hy, h0]
    rfl
  simp only [hγ0, ↓reduceIte, zero_add]
  rw [Finset.sum_eq_single i]
  · simp [hy, pi_single_one_ne_zero i]
  · intro j _ hji
    have hne : (Pi.single i (1 : ZMod 2) : Fin (2 ^ k) → ZMod 2) ≠ Pi.single j 1 :=
      fun heq => hji (pi_single_one_inj heq).symm
    simp [hy, hne, pi_single_one_ne_zero i]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Structure of the Fourier support of `subspaceAddressingFn ω`:
every element `γ ∈ 𝒮` has either `γ_y = 0` with `γ_x ∈ V_i^⊥` for some `i`, or
`γ_y = e_i` with `γ_x ∈ V_i^⊥`. -/
theorem mem_fourierSupport_subspaceAddressingFn_imp {k m : ℕ} (ω : SubspaceSample k m)
    {γ : Fin m ⊕ Fin (2 ^ k) → ZMod 2} (hγ : γ ∈ fourierSupport (subspaceAddressingFn ω)) :
    (γ ∘ Sum.inr = 0 ∧ ∃ i : Fin (2 ^ k), γ ∘ Sum.inl ∈ orthogonal (sampleLin ω i)) ∨
      (∃ i : Fin (2 ^ k), γ ∘ Sum.inr = Pi.single i 1 ∧
        γ ∘ Sum.inl ∈ orthogonal (sampleLin ω i)) := by
  rw [mem_fourierSupport, fourierCoeff_subspaceAddressingFn] at hγ
  by_cases hy0 : γ ∘ Sum.inr = 0
  · left
    refine ⟨hy0, ?_⟩
    by_cases hx0 : γ ∘ Sum.inl = 0
    · refine ⟨⟨0, by positivity⟩, ?_⟩
      rw [hx0]
      exact (orthogonal _).zero_mem
    · have hγ0 : γ ≠ 0 := by
        intro h0
        apply hx0
        rw [h0]
        rfl
      by_contra hnone
      push Not at hnone
      apply hγ
      simp only [hγ0, ↓reduceIte, zero_add]
      refine Finset.sum_eq_zero fun i _ => ?_
      simp only [hy0, (pi_single_one_ne_zero i).symm, ↓reduceIte]
      rw [fourierCoeff_indicator_sampleAff, Set.indicator_of_notMem (hnone i), sub_self]
  · right
    by_cases he : ∃ i : Fin (2 ^ k), γ ∘ Sum.inr = Pi.single i 1
    · obtain ⟨i, hi⟩ := he
      refine ⟨i, hi, ?_⟩
      by_contra hnot
      have hcoef := fourierCoeff_subspaceAddressingFn_single ω i γ hi
      rw [fourierCoeff_indicator_sampleAff, Set.indicator_of_notMem hnot] at hcoef
      rw [← fourierCoeff_subspaceAddressingFn] at hγ
      exact hγ hcoef
    · push Not at he
      exfalso
      apply hγ
      have hγ0 : γ ≠ 0 := by
        intro h0
        apply hy0
        rw [h0]
        rfl
      simp only [hγ0, ↓reduceIte, zero_add]
      refine Finset.sum_eq_zero fun i _ => ?_
      simp only [he i, hy0, ↓reduceIte, sub_self]

/-! ### Claim 3.5: Lower bound `|𝒮| ≥ 2^(6k)` -/

/-- Parametric version of **Claim 3.5 (`claim:sizeOfS`)**: if every `V_i` has dimension `2k`,
then `|supp(f̂)| ≥ 2^k * 2^(m - 2k)`. -/
theorem card_fourierSupport_subspaceAddressing_param_ge {k m : ℕ} (ω : SubspaceSample k m)
    (hdim : ∀ i : Fin (2 ^ k), finrank (ZMod 2) (sampleLin ω i) = 2 * k) :
    2 ^ k * 2 ^ (m - 2 * k) ≤ fourierSparsity (subspaceAddressingFn ω) := by
  let slice (i : Fin (2 ^ k)) : Finset (Fin m ⊕ Fin (2 ^ k) → ZMod 2) :=
    (submoduleFinset (orthogonal (sampleLin ω i))).image
      fun x => Sum.elim x (Pi.single i 1)
  have hsub : Finset.univ.biUnion slice ⊆ fourierSupport (subspaceAddressingFn ω) := by
    intro γ hγ
    rw [Finset.mem_biUnion] at hγ
    obtain ⟨i, _, hγi⟩ := hγ
    rw [Finset.mem_image] at hγi
    obtain ⟨x, hx, rfl⟩ := hγi
    rw [mem_submoduleFinset] at hx
    rw [mem_fourierSupport, fourierCoeff_subspaceAddressingFn_single ω i _ (by funext j; rfl),
      fourierCoeff_indicator_sampleAff]
    have hx' : Sum.elim x (Pi.single i 1) ∘ Sum.inl ∈ orthogonal (sampleLin ω i) := by
      simpa using hx
    rw [Set.indicator_of_mem hx']
    exact mul_ne_zero (inv_ne_zero (by positivity)) (chi_ne_zero _ _)
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin (2 ^ k))) : Set (Fin (2 ^ k)))
      slice := by
    intro i _ j _ hij
    change Disjoint (slice i) (slice j)
    rw [Finset.disjoint_left]
    intro γ hγi hγj
    rw [Finset.mem_image] at hγi hγj
    obtain ⟨x₁, _, rfl⟩ := hγi
    obtain ⟨x₂, _, heq⟩ := hγj
    have hy : (Pi.single j (1 : ZMod 2) : Fin (2 ^ k) → ZMod 2) = Pi.single i 1 := by
      funext l
      exact congrFun heq (Sum.inr l)
    exact hij (pi_single_one_inj hy).symm
  have hcard_slice (i : Fin (2 ^ k)) : (slice i).card = 2 ^ (m - 2 * k) := by
    rw [Finset.card_image_of_injective]
    · rw [card_orthogonal_zmod2, Fintype.card_fin, hdim i]
    · intro x₁ x₂ h
      funext l
      exact congrFun h (Sum.inl l)
  calc 2 ^ k * 2 ^ (m - 2 * k)
      = ∑ _i : Fin (2 ^ k), 2 ^ (m - 2 * k) := by simp
    _ = ∑ i : Fin (2 ^ k), (slice i).card := Finset.sum_congr rfl fun i _ => (hcard_slice i).symm
    _ = (Finset.univ.biUnion slice).card := (Finset.card_biUnion hdisj).symm
    _ ≤ fourierSparsity (subspaceAddressingFn ω) := by
        rw [fourierSparsity_eq_card]
        exact Finset.card_le_card hsub

/-- **Claim 3.5 (`claim:sizeOfS`)**: for `m = 7k`, `|𝒮| ≥ 2^(6k)`. -/
theorem card_fourierSupport_subspaceAddressing_ge {k : ℕ} (ω : SubspaceSample k (7 * k))
    (hgood : GoodSubspaceFamily k (7 * k) 7 ω) :
    2 ^ (6 * k) ≤ fourierSparsity (subspaceAddressingFn ω) := by
  have h := card_fourierSupport_subspaceAddressing_param_ge ω hgood.finrank_eq
  have hexp : 2 ^ k * 2 ^ (7 * k - 2 * k) = 2 ^ (6 * k) := by
    rw [← pow_add, show k + (7 * k - 2 * k) = 6 * k by omega]
  rwa [hexp] at h

/-! ### Claim 3.7: Upper bound on all folding directions -/

/-- Auxiliary: if `u, v : Fin n → ZMod 2` each have at most one nonzero coordinate, then
`u + v` is either `0`, a single unit vector `e_i`, or a sum of two distinct unit vectors
`e_{i₁} + e_{i₂}`. -/
private theorem single_add_single_eq_imp {n : ℕ} {i j i₁ i₂ : Fin n} (hij : i ≠ j)
    (h12 : i₁ ≠ i₂)
    (heq : (Pi.single i (1 : ZMod 2) : Fin n → ZMod 2) + Pi.single j 1 =
      Pi.single i₁ 1 + Pi.single i₂ 1) :
    (i = i₁ ∧ j = i₂) ∨ (i = i₂ ∧ j = i₁) := by
  have hi := congrFun heq i
  simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij, add_zero] at hi
  by_cases hi1 : i = i₁
  · subst hi1
    left
    refine ⟨rfl, ?_⟩
    have hj := congrFun heq j
    simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij.symm, zero_add] at hj
    by_contra hj2
    rw [Pi.single_eq_of_ne hj2] at hj
    exact (by decide : (1 : ZMod 2) ≠ 0) hj
  · right
    have hi2 : i = i₂ := by
      by_contra hi2
      rw [Pi.single_eq_of_ne hi1, Pi.single_eq_of_ne hi2, add_zero] at hi
      exact (by decide : (1 : ZMod 2) ≠ 0) hi
    subst hi2
    refine ⟨rfl, ?_⟩
    have hj := congrFun heq j
    simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij.symm, zero_add] at hj
    by_contra hj1
    rw [Pi.single_eq_of_ne hj1, add_zero] at hj
    exact (by decide : (1 : ZMod 2) ≠ 0) hj

/-- Parametric version of **Claim 3.7**: for any `GoodSubspaceFamily k m t ω` with `4k ≤ m` and
`1 ≤ t`, every pair of distinct `γ₁, γ₂ ∈ 𝔽₂^{m + 2^k}` satisfies
`|(𝒮 + γ₁) ∩ (𝒮 + γ₂)| ≤ (1 + 2t) * 2^(m - 2k)`. -/
theorem foldingSize_subspaceAddressing_param_le {k m t : ℕ} (ω : SubspaceSample k m)
    (hgood : GoodSubspaceFamily k m t ω) (hm : 4 * k ≤ m) (ht : 1 ≤ t)
    {γ₁ γ₂ : Fin m ⊕ Fin (2 ^ k) → ZMod 2} (hne : γ₁ ≠ γ₂) :
    foldingSize (fourierSupport (subspaceAddressingFn ω)) γ₁ γ₂ ≤
      (1 + 2 * t) * 2 ^ (m - 2 * k) := by
  classical
  let S := fourierSupport (subspaceAddressingFn ω)
  let γ := γ₁ + γ₂
  have hγ_ne : γ ≠ 0 := by
    intro h0
    apply hne
    have h1 := congrArg (· + γ₂) h0
    simpa only [γ, add_add_cancel_right_zmod2, zero_add] using h1
  let γx : Fin m → ZMod 2 := γ ∘ Sum.inl
  let γy : Fin (2 ^ k) → ZMod 2 := γ ∘ Sum.inr
  rw [foldingSize_eq_card_inter_add]
  change (S ∩ translateSupport S γ).card ≤ (1 + 2 * t) * 2 ^ (m - 2 * k)
  let I : Finset (Fin m ⊕ Fin (2 ^ k) → ZMod 2) := S ∩ translateSupport S γ
  have hmemI : ∀ s ∈ I, s ∈ S ∧ s + γ ∈ S := by
    intro s hs
    simp only [I, Finset.mem_inter, mem_translateSupport] at hs
    exact hs
  -- Split by the Hamming weight of `γy`: 0, 1, 2, or ≥ 3.
  by_cases hy0 : γy = 0
  · -- Case 1: `γy = 0`, so `γx ≠ 0`.
    have hγx_ne : γx ≠ 0 := by
      intro hx0
      apply hγ_ne
      funext u
      cases u with
      | inl a => exact congrFun hx0 a
      | inr b => exact congrFun hy0 b
    let I₀ : Finset (Fin m ⊕ Fin (2 ^ k) → ZMod 2) := I.filter fun s => s ∘ Sum.inr = 0
    let I₁ : Finset (Fin m ⊕ Fin (2 ^ k) → ZMod 2) := I.filter fun s => s ∘ Sum.inr ≠ 0
    have hsplit : I.card = I₀.card + I₁.card :=
      (Finset.card_filter_add_card_filter_not (s := I) (fun s => s ∘ Sum.inr = 0)).symm
    let pairsNe : Finset (Fin (2 ^ k) × Fin (2 ^ k)) :=
      Finset.univ.filter fun p => p.1 ≠ p.2
    let hitSet : Finset (Fin (2 ^ k)) :=
      Finset.univ.filter fun i => γx ∈ orthogonal (sampleLin ω i)
    have hhit_card : hitSet.card ≤ t := by
      have h := hgood.ortho_card_le γx hγx_ne
      have heq : hitSet = @Finset.filter _ (fun i : Fin (2 ^ k) => γx ∈ orthogonal (sampleLin ω i))
          (Classical.decPred _) Finset.univ := by
        ext i; simp [hitSet]
      rwa [heq]
    -- Bound `I₀`: `yPart s = 0` and `xPart s ∈ V_i^⊥ ∩ (V_j^⊥ + γx)`.
    let blkNe (p : Fin (2 ^ k) × Fin (2 ^ k)) : Finset (Fin m ⊕ Fin (2 ^ k) → ZMod 2) :=
      (submoduleFinset (orthogonal (sampleLin ω p.1)) ∩
        translateSupport (submoduleFinset (orthogonal (sampleLin ω p.2))) γx).image
        fun x => Sum.elim x 0
    let blkEq₀ (i : Fin (2 ^ k)) : Finset (Fin m ⊕ Fin (2 ^ k) → ZMod 2) :=
      (submoduleFinset (orthogonal (sampleLin ω i))).image fun x => Sum.elim x 0
    have hI₀_sub : I₀ ⊆ pairsNe.biUnion blkNe ∪ hitSet.biUnion blkEq₀ := by
      intro s hs
      rw [Finset.mem_filter] at hs
      obtain ⟨hsS, hsgS⟩ := hmemI s hs.1
      have hsy : s ∘ Sum.inr = 0 := hs.2
      have hsgy : (s + γ) ∘ Sum.inr = 0 := by
        change s ∘ Sum.inr + γy = 0
        rw [hsy, hy0, add_zero]
      rcases mem_fourierSupport_subspaceAddressingFn_imp ω hsS with
        ⟨_, i, hxi⟩ | ⟨i, hsi, _⟩
      · rcases mem_fourierSupport_subspaceAddressingFn_imp ω hsgS with
          ⟨_, j, hxj⟩ | ⟨j, hsgj, _⟩
        · have hxj' : s ∘ Sum.inl + γx ∈ orthogonal (sampleLin ω j) := hxj
          have hseq : Sum.elim (s ∘ Sum.inl) 0 = s := by
            funext u; cases u with
            | inl a => rfl
            | inr b => exact (congrFun hsy b).symm
          by_cases hij : i = j
          · subst hij
            rw [Finset.mem_union]
            right
            rw [Finset.mem_biUnion]
            have hγxi : γx ∈ orthogonal (sampleLin ω i) := by
              have h := (orthogonal (sampleLin ω i)).add_mem hxi hxj'
              simpa only [add_add_cancel_left_zmod2] using h
            refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hγxi⟩, ?_⟩
            rw [Finset.mem_image]
            exact ⟨s ∘ Sum.inl, mem_submoduleFinset.mpr hxi, hseq⟩
          · rw [Finset.mem_union]
            left
            rw [Finset.mem_biUnion]
            refine ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, ?_⟩
            rw [Finset.mem_image]
            refine ⟨s ∘ Sum.inl, ?_, hseq⟩
            simp [mem_submoduleFinset, mem_translateSupport, hxi, hxj']
        · exfalso; exact pi_single_one_ne_zero j (hsgj.symm.trans hsgy)
      · exfalso; exact pi_single_one_ne_zero i (hsi.symm.trans hsy)
    have hI₀_card : I₀.card ≤ 2 ^ (m - 2 * k) + t * 2 ^ (m - 2 * k) := by
      have h1 : (pairsNe.biUnion blkNe).card ≤ 2 ^ (m - 2 * k) := by
        calc (pairsNe.biUnion blkNe).card
            ≤ ∑ p ∈ pairsNe, (blkNe p).card := Finset.card_biUnion_le
          _ ≤ ∑ _p ∈ pairsNe, 2 ^ (m - 4 * k) := by
              refine Finset.sum_le_sum fun p hp => ?_
              have hpne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
              refine Finset.card_image_le.trans ?_
              rw [card_orthogonal_inter_translate _ _ (hgood.lin_disjoint p.1 p.2 hpne),
                Fintype.card_fin, hgood.finrank_eq p.1, hgood.finrank_eq p.2,
                show m - 2 * k - 2 * k = m - 4 * k by omega]
          _ = pairsNe.card * 2 ^ (m - 4 * k) := by simp
          _ ≤ 2 ^ (2 * k) * 2 ^ (m - 4 * k) := by
              refine Nat.mul_le_mul_right _ ?_
              have hle : pairsNe.card ≤ Fintype.card (Fin (2 ^ k) × Fin (2 ^ k)) :=
                Finset.card_le_univ _
              rwa [Fintype.card_prod, Fintype.card_fin, ← pow_add, ← two_mul] at hle
          _ = 2 ^ (m - 2 * k) := by
              rw [← pow_add, show 2 * k + (m - 4 * k) = m - 2 * k by omega]
      have h2 : (hitSet.biUnion blkEq₀).card ≤ t * 2 ^ (m - 2 * k) := by
        calc (hitSet.biUnion blkEq₀).card
            ≤ ∑ i ∈ hitSet, (blkEq₀ i).card := Finset.card_biUnion_le
          _ ≤ ∑ _i ∈ hitSet, 2 ^ (m - 2 * k) := by
              refine Finset.sum_le_sum fun i _ => Finset.card_image_le.trans_eq ?_
              rw [card_orthogonal_zmod2, Fintype.card_fin, hgood.finrank_eq i]
          _ = hitSet.card * 2 ^ (m - 2 * k) := by simp
          _ ≤ t * 2 ^ (m - 2 * k) := Nat.mul_le_mul_right _ hhit_card
      exact (Finset.card_le_card hI₀_sub).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add h1 h2))
    -- Bound `I₁`: `yPart s = e_i`, `yPart (s + γ) = e_i`, so `γx ∈ V_i^⊥`.
    let blkEq₁ (i : Fin (2 ^ k)) : Finset (Fin m ⊕ Fin (2 ^ k) → ZMod 2) :=
      (submoduleFinset (orthogonal (sampleLin ω i))).image fun x => Sum.elim x (Pi.single i 1)
    have hI₁_sub : I₁ ⊆ hitSet.biUnion blkEq₁ := by
      intro s hs
      rw [Finset.mem_filter] at hs
      obtain ⟨hsS, hsgS⟩ := hmemI s hs.1
      rcases mem_fourierSupport_subspaceAddressingFn_imp ω hsS with
        ⟨hsy0, _⟩ | ⟨i, hsi, hxi⟩
      · exact absurd hsy0 hs.2
      · have hsgy : (s + γ) ∘ Sum.inr = Pi.single i 1 := by
          change s ∘ Sum.inr + γy = Pi.single i 1
          rw [hsi, hy0, add_zero]
        rcases mem_fourierSupport_subspaceAddressingFn_imp ω hsgS with
          ⟨hsg0, _⟩ | ⟨j, hsgj, hxj⟩
        · exfalso; exact pi_single_one_ne_zero i (hsgy.symm.trans hsg0)
        · have hij : i = j := pi_single_one_inj (hsgy.symm.trans hsgj)
          subst hij
          have hxj' : s ∘ Sum.inl + γx ∈ orthogonal (sampleLin ω i) := hxj
          have hγxi : γx ∈ orthogonal (sampleLin ω i) := by
            have h := (orthogonal (sampleLin ω i)).add_mem hxi hxj'
            simpa only [add_add_cancel_left_zmod2] using h
          rw [Finset.mem_biUnion]
          refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hγxi⟩, ?_⟩
          rw [Finset.mem_image]
          refine ⟨s ∘ Sum.inl, mem_submoduleFinset.mpr hxi, ?_⟩
          funext u; cases u with
          | inl a => rfl
          | inr b => exact (congrFun hsi b).symm
    have hI₁_card : I₁.card ≤ t * 2 ^ (m - 2 * k) := by
      calc I₁.card
          ≤ (hitSet.biUnion blkEq₁).card := Finset.card_le_card hI₁_sub
        _ ≤ ∑ i ∈ hitSet, (blkEq₁ i).card := Finset.card_biUnion_le
        _ ≤ ∑ _i ∈ hitSet, 2 ^ (m - 2 * k) := by
            refine Finset.sum_le_sum fun i _ => Finset.card_image_le.trans_eq ?_
            rw [card_orthogonal_zmod2, Fintype.card_fin, hgood.finrank_eq i]
        _ = hitSet.card * 2 ^ (m - 2 * k) := by simp
        _ ≤ t * 2 ^ (m - 2 * k) := Nat.mul_le_mul_right _ hhit_card
    rw [hsplit]
    have hcomb : 2 ^ (m - 2 * k) + t * 2 ^ (m - 2 * k) + t * 2 ^ (m - 2 * k) =
        (1 + 2 * t) * 2 ^ (m - 2 * k) := by ring
    omega
  · by_cases hy1 : ∃ i₀ : Fin (2 ^ k), γy = Pi.single i₀ 1
    · -- Case 2: `γy = e_{i₀}` (weight 1).
      obtain ⟨i₀, hi₀⟩ := hy1
      let B₁ : Finset (Fin m ⊕ Fin (2 ^ k) → ZMod 2) :=
        (submoduleFinset (orthogonal (sampleLin ω i₀))).image fun x => Sum.elim (x + γx) 0
      let B₂ : Finset (Fin m ⊕ Fin (2 ^ k) → ZMod 2) :=
        (submoduleFinset (orthogonal (sampleLin ω i₀))).image fun x => Sum.elim x (Pi.single i₀ 1)
      have hI_sub : I ⊆ B₁ ∪ B₂ := by
        intro s hs
        obtain ⟨hsS, hsgS⟩ := hmemI s hs
        rcases mem_fourierSupport_subspaceAddressingFn_imp ω hsS with
          ⟨hsy0, _⟩ | ⟨i, hsi, hxi⟩
        · -- `s_y = 0`, so `(s + γ)_y = e_{i₀}`.
          have hsgy : (s + γ) ∘ Sum.inr = Pi.single i₀ 1 := by
            change s ∘ Sum.inr + γy = Pi.single i₀ 1
            rw [hsy0, hi₀, zero_add]
          rcases mem_fourierSupport_subspaceAddressingFn_imp ω hsgS with
            ⟨hsg0, _⟩ | ⟨j, hsgj, hxj⟩
          · exfalso; exact pi_single_one_ne_zero i₀ (hsgy.symm.trans hsg0)
          · have hij : i₀ = j := pi_single_one_inj (hsgy.symm.trans hsgj)
            subst hij
            rw [Finset.mem_union]
            left
            rw [Finset.mem_image]
            refine ⟨s ∘ Sum.inl + γx, mem_submoduleFinset.mpr hxj, ?_⟩
            funext u; cases u with
            | inl a => simp [add_add_cancel_right_zmod2]
            | inr b => exact (congrFun hsy0 b).symm
        · -- `s_y = e_i`, so `(s + γ)_y = e_i + e_{i₀}`.
          rcases mem_fourierSupport_subspaceAddressingFn_imp ω hsgS with
            ⟨hsg0, _⟩ | ⟨j, hsgj, _⟩
          · have hii₀ : i = i₀ := by
              have hsum : (Pi.single i (1 : ZMod 2) : Fin (2 ^ k) → ZMod 2) +
                  Pi.single i₀ 1 = 0 := by
                rw [← hsi, ← hi₀]
                exact hsg0
              have heq := congrArg (· + Pi.single i₀ 1) hsum
              simp only [add_add_cancel_right_zmod2, zero_add] at heq
              exact pi_single_one_inj heq
            subst hii₀
            rw [Finset.mem_union]
            right
            rw [Finset.mem_image]
            refine ⟨s ∘ Sum.inl, mem_submoduleFinset.mpr hxi, ?_⟩
            funext u; cases u with
            | inl a => rfl
            | inr b => exact (congrFun hsi b).symm
          · -- `e_i + e_{i₀} = e_j` is impossible in `𝔽₂`.
            exfalso
            have hsum : (Pi.single i (1 : ZMod 2) : Fin (2 ^ k) → ZMod 2) + Pi.single i₀ 1 =
                Pi.single j 1 := by
              rw [← hsi, ← hi₀]
              exact hsgj
            by_cases hii₀ : i = i₀
            · subst hii₀
              rw [add_self_zmod2] at hsum
              exact pi_single_one_ne_zero j hsum.symm
            · have h1 := congrFun hsum i
              have h2 := congrFun hsum i₀
              simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hii₀,
                Pi.single_eq_of_ne (Ne.symm hii₀), add_zero, zero_add] at h1 h2
              have hij : i = j := by
                by_contra h
                rw [Pi.single_eq_of_ne h] at h1
                exact (by decide : (1 : ZMod 2) ≠ 0) h1
              have hi₀j : i₀ = j := by
                by_contra h
                rw [Pi.single_eq_of_ne h] at h2
                exact (by decide : (1 : ZMod 2) ≠ 0) h2
              exact hii₀ (hij.trans hi₀j.symm)
      have hB₁ : B₁.card ≤ 2 ^ (m - 2 * k) :=
        Finset.card_image_le.trans_eq
          (by rw [card_orthogonal_zmod2, Fintype.card_fin, hgood.finrank_eq i₀])
      have hB₂ : B₂.card ≤ 2 ^ (m - 2 * k) :=
        Finset.card_image_le.trans_eq
          (by rw [card_orthogonal_zmod2, Fintype.card_fin, hgood.finrank_eq i₀])
      have hI_le : I.card ≤ 2 * 2 ^ (m - 2 * k) := by
        have := (Finset.card_le_card hI_sub).trans
          ((Finset.card_union_le _ _).trans (Nat.add_le_add hB₁ hB₂))
        omega
      have hbound : 2 * 2 ^ (m - 2 * k) ≤ (1 + 2 * t) * 2 ^ (m - 2 * k) :=
        Nat.mul_le_mul_right _ (by omega)
      exact hI_le.trans hbound
    · by_cases hy2 : ∃ i₁ i₂ : Fin (2 ^ k), i₁ ≠ i₂ ∧ γy = Pi.single i₁ 1 + Pi.single i₂ 1
      · -- Case 3: `γy = e_{i₁} + e_{i₂}` (weight 2).
        obtain ⟨i₁, i₂, h12, hi12⟩ := hy2
        let C₁ : Finset (Fin m ⊕ Fin (2 ^ k) → ZMod 2) :=
          (submoduleFinset (orthogonal (sampleLin ω i₁))).image
            fun x => Sum.elim x (Pi.single i₁ 1)
        let C₂ : Finset (Fin m ⊕ Fin (2 ^ k) → ZMod 2) :=
          (submoduleFinset (orthogonal (sampleLin ω i₂))).image
            fun x => Sum.elim x (Pi.single i₂ 1)
        have hI_sub : I ⊆ C₁ ∪ C₂ := by
          intro s hs
          obtain ⟨hsS, hsgS⟩ := hmemI s hs
          rcases mem_fourierSupport_subspaceAddressingFn_imp ω hsS with
            ⟨hsy0, _⟩ | ⟨i, hsi, hxi⟩
          · -- `s_y = 0`, so `(s + γ)_y = γy = e_{i₁} + e_{i₂}` cannot be `0` or `e_j`.
            exfalso
            have hsgy : (s + γ) ∘ Sum.inr = Pi.single i₁ 1 + Pi.single i₂ 1 := by
              change s ∘ Sum.inr + γy = Pi.single i₁ 1 + Pi.single i₂ 1
              rw [hsy0, hi12, zero_add]
            rcases mem_fourierSupport_subspaceAddressingFn_imp ω hsgS with
              ⟨hsg0, _⟩ | ⟨j, hsgj, _⟩
            · exact hy0 (hi12.trans (hsgy.symm.trans hsg0))
            · exact hy1 ⟨j, hi12.trans (hsgy.symm.trans hsgj)⟩
          · rcases mem_fourierSupport_subspaceAddressingFn_imp ω hsgS with
              ⟨hsg0, _⟩ | ⟨j, hsgj, _⟩
            · exfalso
              have hγyi : γy = Pi.single i 1 := by
                have h : (Pi.single i (1 : ZMod 2) : Fin (2 ^ k) → ZMod 2) + γy = 0 := by
                  rw [← hsi]
                  exact hsg0
                have h2 := congrArg (Pi.single i (1 : ZMod 2) + ·) h
                simpa only [add_add_cancel_left_zmod2, add_zero] using h2
              exact hy1 ⟨i, hγyi⟩
            · have hsum : (Pi.single i (1 : ZMod 2) : Fin (2 ^ k) → ZMod 2) + Pi.single j 1 =
                  Pi.single i₁ 1 + Pi.single i₂ 1 := by
                rw [← hi12, ← hsi, ← hsgj]
                change s ∘ Sum.inr + (s ∘ Sum.inr + γy) = γy
                exact add_add_cancel_left_zmod2 _ _
              have hij : i ≠ j := by
                rintro rfl
                rw [add_self_zmod2] at hsum
                exact hy0 (hi12.trans hsum.symm)
              rcases single_add_single_eq_imp hij h12 hsum with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rw [Finset.mem_union]
                left
                rw [Finset.mem_image]
                refine ⟨s ∘ Sum.inl, mem_submoduleFinset.mpr hxi, ?_⟩
                funext u; cases u with
                | inl a => rfl
                | inr b => exact (congrFun hsi b).symm
              · rw [Finset.mem_union]
                right
                rw [Finset.mem_image]
                refine ⟨s ∘ Sum.inl, mem_submoduleFinset.mpr hxi, ?_⟩
                funext u; cases u with
                | inl a => rfl
                | inr b => exact (congrFun hsi b).symm
        have hC₁ : C₁.card ≤ 2 ^ (m - 2 * k) :=
          Finset.card_image_le.trans_eq
            (by rw [card_orthogonal_zmod2, Fintype.card_fin, hgood.finrank_eq i₁])
        have hC₂ : C₂.card ≤ 2 ^ (m - 2 * k) :=
          Finset.card_image_le.trans_eq
            (by rw [card_orthogonal_zmod2, Fintype.card_fin, hgood.finrank_eq i₂])
        have hI_le : I.card ≤ 2 * 2 ^ (m - 2 * k) := by
          have := (Finset.card_le_card hI_sub).trans
            ((Finset.card_union_le _ _).trans (Nat.add_le_add hC₁ hC₂))
          omega
        exact hI_le.trans (Nat.mul_le_mul_right _ (by omega))
      · -- Case 4: Hamming weight of `γy` is ≥ 3, so `I = ∅`.
        have hI_empty : I = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro s hs
          obtain ⟨hsS, hsgS⟩ := hmemI s hs
          have hγy_eq : γy = s ∘ Sum.inr + (s + γ) ∘ Sum.inr := by
            funext l
            simp only [γy, Function.comp_apply, Pi.add_apply]
            rw [← add_assoc, zmod2_add_self, zero_add]
          rcases mem_fourierSupport_subspaceAddressingFn_imp ω hsS with
            ⟨hsy0, _⟩ | ⟨i, hsi, _⟩ <;>
            rcases mem_fourierSupport_subspaceAddressingFn_imp ω hsgS with
              ⟨hsg0, _⟩ | ⟨j, hsgj, _⟩
          · exact hy0 (by rw [hγy_eq, hsy0, hsg0, add_zero])
          · exact hy1 ⟨j, by rw [hγy_eq, hsy0, hsgj, zero_add]⟩
          · exact hy1 ⟨i, by rw [hγy_eq, hsi, hsg0, add_zero]⟩
          · by_cases hij : i = j
            · subst hij
              exact hy0 (by rw [hγy_eq, hsi, hsgj, add_self_zmod2])
            · exact hy2 ⟨i, j, hij, by rw [hγy_eq, hsi, hsgj]⟩
        change I.card ≤ (1 + 2 * t) * 2 ^ (m - 2 * k)
        rw [hI_empty, Finset.card_empty]
        exact Nat.zero_le _

/-- **Claim 3.7**: for `m = 7k` and `t = 7`, every pair of distinct `γ₁, γ₂ ∈ 𝔽₂^{7k + 2^k}`
satisfies `|(𝒮 + γ₁) ∩ (𝒮 + γ₂)| ≤ 2^(5k + 4)`. -/
theorem foldingSize_subspaceAddressing_le {k : ℕ} (ω : SubspaceSample k (7 * k))
    (hgood : GoodSubspaceFamily k (7 * k) 7 ω)
    {γ₁ γ₂ : Fin (7 * k) ⊕ Fin (2 ^ k) → ZMod 2} (hne : γ₁ ≠ γ₂) :
    foldingSize (fourierSupport (subspaceAddressingFn ω)) γ₁ γ₂ ≤ 2 ^ (5 * k + 4) := by
  have h := foldingSize_subspaceAddressing_param_le ω hgood (by omega) (by omega) hne
  have h15 : (1 + 2 * 7) * 2 ^ (7 * k - 2 * k) ≤ 2 ^ (5 * k + 4) := by
    rw [show 7 * k - 2 * k = 5 * k by omega, pow_add]
    norm_num
    omega
  exact h.trans h15

/-! ### Theorem 3.1 (`thm:preciseGreedy`), Theorem 1.3 (`thm:nogreedy`), and refutation -/

/-- **Theorem 3.1 (`thm:preciseGreedy`)**: for `n = 2^k + 7k` with `k ≥ 3`, there exists a
Boolean function `f : 𝔽₂ⁿ → {-1, 1}` whose Fourier support `𝒮 = supp(f̂)` satisfies
`|𝒮| ≥ 2^(6k)` and `|(𝒮 + γ₁) ∩ (𝒮 + γ₂)| ≤ 2^(5k+4)` for all distinct `γ₁, γ₂ ∈ 𝔽₂ⁿ`. -/
theorem preciseGreedy {k : ℕ} (hk : 3 ≤ k) :
    ∃ f : (Fin (2 ^ k + 7 * k) → ZMod 2) → ℝ,
      IsBooleanSign f ∧
      2 ^ (6 * k) ≤ fourierSparsity f ∧
      ∀ γ₁ γ₂ : Fin (2 ^ k + 7 * k) → ZMod 2, γ₁ ≠ γ₂ →
        foldingSize (fourierSupport f) γ₁ γ₂ ≤ 2 ^ (5 * k + 4) := by
  obtain ⟨ω, hgood⟩ := exists_goodSubspaceFamily hk
  let e : Fin (7 * k) ⊕ Fin (2 ^ k) ≃ Fin (2 ^ k + 7 * k) :=
    (Equiv.sumComm (Fin (7 * k)) (Fin (2 ^ k))).trans finSumFinEquiv
  refine ⟨fun x => subspaceAddressingFn ω (x ∘ e),
    isBooleanSign_comp_equiv e (subspaceAddressingFn_isBooleanSign hgood.aff_disjoint), ?_, ?_⟩
  · rw [fourierSparsity_comp_equiv]
    exact card_fourierSupport_subspaceAddressing_ge ω hgood
  · intro γ₁ γ₂ hne
    rw [foldingSize_comp_equiv]
    refine foldingSize_subspaceAddressing_le ω hgood ?_
    intro heq
    apply hne
    funext i
    have hi := congrFun heq (e.symm i)
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hi

/-- **Theorem 1.3 (`thm:nogreedy`)**: for infinitely many `n`, there is a Boolean function
`f : 𝔽₂ⁿ → {-1, 1}` with `|(𝒮 + γ₁) ∩ (𝒮 + γ₂)| ≤ 16 * |𝒮|^(5/6)` for all distinct
`γ₁, γ₂ ∈ 𝔽₂ⁿ`. -/
theorem noGreedy (N : ℕ) :
    ∃ n ≥ N, ∃ f : (Fin n → ZMod 2) → ℝ,
      IsBooleanSign f ∧
      ∀ γ₁ γ₂ : Fin n → ZMod 2, γ₁ ≠ γ₂ →
        (foldingSize (fourierSupport f) γ₁ γ₂ : ℝ) ≤
          16 * (fourierSparsity f : ℝ) ^ ((5 : ℝ) / 6) := by
  let k := max 3 N
  have hk3 : 3 ≤ k := le_max_left 3 N
  have hNk : N ≤ 2 ^ k + 7 * k := by
    have h1 : N ≤ k := le_max_right 3 N
    calc N ≤ k := h1
      _ ≤ 7 * k := by omega
      _ ≤ 2 ^ k + 7 * k := Nat.le_add_left _ _
  obtain ⟨f, hbool, hspar, hfold⟩ := preciseGreedy hk3
  refine ⟨2 ^ k + 7 * k, hNk, f, hbool, fun γ₁ γ₂ hne => ?_⟩
  have h1 : (foldingSize (fourierSupport f) γ₁ γ₂ : ℝ) ≤ (2 : ℝ) ^ (5 * k + 4) := by
    exact_mod_cast hfold γ₁ γ₂ hne
  have h2 : (2 : ℝ) ^ (6 * k) ≤ (fourierSparsity f : ℝ) := by
    exact_mod_cast hspar
  have hpow : (2 : ℝ) ^ (5 * k + 4) = 16 * ((2 : ℝ) ^ (6 * k)) ^ ((5 : ℝ) / 6) := by
    rw [pow_add, show (2 : ℝ) ^ 4 = 16 by norm_num, mul_comm _ (16 : ℝ)]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    push_cast
    ring
  calc (foldingSize (fourierSupport f) γ₁ γ₂ : ℝ)
      ≤ (2 : ℝ) ^ (5 * k + 4) := h1
    _ = 16 * ((2 : ℝ) ^ (6 * k)) ^ ((5 : ℝ) / 6) := hpow
    _ ≤ 16 * (fourierSparsity f : ℝ) ^ ((5 : ℝ) / 6) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact Real.rpow_le_rpow (by positivity) h2 (by norm_num)

/-- Refutation of the polylogarithmic greedy folding approach (`polylogFoldingConjecture`):
no bound `|(𝒮 + γ₁) ∩ (𝒮 + γ₂)| ≥ c * |𝒮| / (log₂ |𝒮| + 1)^p` can hold for all Boolean
functions. -/
theorem not_polylogFoldingConjecture : ¬ polylogFoldingConjecture := by
  rw [polylogFoldingConjecture_iff]
  rintro ⟨c, p, hc, hconj⟩
  have hbound : ∀ k : ℕ, 3 ≤ k →
      ∃ n : ℕ, ∃ f : (Fin n → ZMod 2) → ℝ,
        IsBooleanSign f ∧ 2 ^ (6 * k) ≤ fourierSparsity f ∧
        fourierSparsity f ≤ 2 ^ (6 * k + 1) ∧
        ∀ γ₁ γ₂ : Fin n → ZMod 2, γ₁ ≠ γ₂ →
          foldingSize (fourierSupport f) γ₁ γ₂ ≤ 2 ^ (5 * k + 4) := by
    intro k hk
    obtain ⟨ω, hgood⟩ := exists_goodSubspaceFamily hk
    let e : Fin (7 * k) ⊕ Fin (2 ^ k) ≃ Fin (2 ^ k + 7 * k) :=
      (Equiv.sumComm (Fin (7 * k)) (Fin (2 ^ k))).trans finSumFinEquiv
    refine ⟨2 ^ k + 7 * k, fun x => subspaceAddressingFn ω (x ∘ e),
      isBooleanSign_comp_equiv e (subspaceAddressingFn_isBooleanSign hgood.aff_disjoint),
      ?_, ?_, ?_⟩
    · rw [fourierSparsity_comp_equiv]
      exact card_fourierSupport_subspaceAddressing_ge ω hgood
    · rw [fourierSparsity_comp_equiv]
      -- `fourierSupport (subspaceAddressingFn ω)` lies in `2 * 2^k` subspaces of size `2^(5k)`.
      let U₀ (i : Fin (2 ^ k)) : Finset (Fin (7 * k) ⊕ Fin (2 ^ k) → ZMod 2) :=
        (submoduleFinset (orthogonal (sampleLin ω i))).image fun x => Sum.elim x 0
      let U₁ (i : Fin (2 ^ k)) : Finset (Fin (7 * k) ⊕ Fin (2 ^ k) → ZMod 2) :=
        (submoduleFinset (orthogonal (sampleLin ω i))).image fun x => Sum.elim x (Pi.single i 1)
      have hsub : fourierSupport (subspaceAddressingFn ω) ⊆
          Finset.univ.biUnion U₀ ∪ Finset.univ.biUnion U₁ := by
        intro γ hγ
        rcases mem_fourierSupport_subspaceAddressingFn_imp ω hγ with
          ⟨hy0, i, hxi⟩ | ⟨i, hyi, hxi⟩
        · rw [Finset.mem_union]
          left
          rw [Finset.mem_biUnion]
          refine ⟨i, Finset.mem_univ _,
            Finset.mem_image.mpr ⟨γ ∘ Sum.inl, mem_submoduleFinset.mpr hxi, ?_⟩⟩
          funext u; cases u with
          | inl a => rfl
          | inr b => exact (congrFun hy0 b).symm
        · rw [Finset.mem_union]
          right
          rw [Finset.mem_biUnion]
          refine ⟨i, Finset.mem_univ _,
            Finset.mem_image.mpr ⟨γ ∘ Sum.inl, mem_submoduleFinset.mpr hxi, ?_⟩⟩
          funext u; cases u with
          | inl a => rfl
          | inr b => exact (congrFun hyi b).symm
      have hU₀ : (Finset.univ.biUnion U₀).card ≤ 2 ^ (6 * k) := by
        calc (Finset.univ.biUnion U₀).card
            ≤ ∑ i : Fin (2 ^ k), (U₀ i).card := Finset.card_biUnion_le
          _ ≤ ∑ _i : Fin (2 ^ k), 2 ^ (5 * k) := by
              refine Finset.sum_le_sum fun i _ => Finset.card_image_le.trans_eq ?_
              rw [card_orthogonal_zmod2, Fintype.card_fin, hgood.finrank_eq i,
                show 7 * k - 2 * k = 5 * k by omega]
          _ = 2 ^ (6 * k) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
                ← pow_add, show k + 5 * k = 6 * k by omega]
      have hU₁ : (Finset.univ.biUnion U₁).card ≤ 2 ^ (6 * k) := by
        calc (Finset.univ.biUnion U₁).card
            ≤ ∑ i : Fin (2 ^ k), (U₁ i).card := Finset.card_biUnion_le
          _ ≤ ∑ _i : Fin (2 ^ k), 2 ^ (5 * k) := by
              refine Finset.sum_le_sum fun i _ => Finset.card_image_le.trans_eq ?_
              rw [card_orthogonal_zmod2, Fintype.card_fin, hgood.finrank_eq i,
                show 7 * k - 2 * k = 5 * k by omega]
          _ = 2 ^ (6 * k) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
                ← pow_add, show k + 5 * k = 6 * k by omega]
      rw [fourierSparsity_eq_card]
      calc (fourierSupport (subspaceAddressingFn ω)).card
          ≤ (Finset.univ.biUnion U₀ ∪ Finset.univ.biUnion U₁).card := Finset.card_le_card hsub
        _ ≤ (Finset.univ.biUnion U₀).card + (Finset.univ.biUnion U₁).card :=
            Finset.card_union_le _ _
        _ ≤ 2 ^ (6 * k) + 2 ^ (6 * k) := Nat.add_le_add hU₀ hU₁
        _ = 2 ^ (6 * k + 1) := by rw [pow_succ, mul_two]
    · intro γ₁ γ₂ hne
      rw [foldingSize_comp_equiv]
      refine foldingSize_subspaceAddressing_le ω hgood ?_
      intro heq
      apply hne
      funext i
      have hi := congrFun heq (e.symm i)
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hi
  -- Choose `r` and `k = (2p + 1) r` large enough that `16 * (6k + 2)^p < c * 2^k`.
  obtain ⟨M, hM⟩ := exists_nat_gt (16 / c)
  let r : ℕ := max 4 (max M (8 * (2 * p + 1)))
  let k : ℕ := (2 * p + 1) * r
  have hr4 : 4 ≤ r := le_max_left _ _
  have hrM : M ≤ r := le_trans (le_max_left _ _) (le_max_right _ _)
  have hr8 : 8 * (2 * p + 1) ≤ r := le_trans (le_max_right _ _) (le_max_right _ _)
  have hk3 : 3 ≤ k := by
    have : 1 * 4 ≤ (2 * p + 1) * r := Nat.mul_le_mul (by omega) hr4
    omega
  obtain ⟨n, f, hbool, hlo, hhi, hfold⟩ := hbound k hk3
  have hspar2 : 2 ≤ fourierSparsity f := by
    have : 2 ≤ 2 ^ (6 * k) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (6 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact this.trans hlo
  obtain ⟨γ₁, γ₂, hne, hbig⟩ := hconj n f hbool hspar2
  have hlog : Nat.log 2 (fourierSparsity f) + 1 ≤ 6 * k + 2 := by
    have hlog_le : Nat.log 2 (fourierSparsity f) ≤ 6 * k + 1 := by
      have := Nat.log_mono_right (b := 2) hhi
      rwa [Nat.log_pow (by norm_num : 1 < 2)] at this
    omega
  have h6k2_le : 6 * k + 2 ≤ 2 ^ (2 * r) := by
    have hlt : r < 2 ^ r := Nat.lt_two_pow_self
    calc 6 * k + 2 ≤ 8 * k := by omega
      _ = 8 * (2 * p + 1) * r := by simp [k]; ring
      _ ≤ r * r := Nat.mul_le_mul_right r hr8
      _ ≤ 2 ^ r * 2 ^ r := Nat.mul_le_mul (le_of_lt hlt) (le_of_lt hlt)
      _ = 2 ^ (2 * r) := by rw [← pow_add, two_mul]
  have hpow_log : ((Nat.log 2 (fourierSparsity f) + 1 : ℕ) : ℝ) ^ p ≤ (2 : ℝ) ^ (2 * p * r) := by
    have hnat : (Nat.log 2 (fourierSparsity f) + 1) ^ p ≤ 2 ^ (2 * p * r) := by
      calc (Nat.log 2 (fourierSparsity f) + 1) ^ p
          ≤ (2 ^ (2 * r)) ^ p := Nat.pow_le_pow_left (hlog.trans h6k2_le) p
        _ = 2 ^ (2 * p * r) := by rw [← pow_mul, show 2 * r * p = 2 * p * r by ring]
    exact_mod_cast hnat
  have hfold_r : (foldingSize (fourierSupport f) γ₁ γ₂ : ℝ) ≤ 16 * (2 : ℝ) ^ (5 * k) := by
    have h1 : (foldingSize (fourierSupport f) γ₁ γ₂ : ℝ) ≤ (2 : ℝ) ^ (5 * k + 4) := by
      exact_mod_cast hfold γ₁ γ₂ hne
    rw [pow_add, show (2 : ℝ) ^ 4 = 16 by norm_num, mul_comm] at h1
    exact h1
  have hspar_r : (2 : ℝ) ^ (6 * k) ≤ (fourierSparsity f : ℝ) := by exact_mod_cast hlo
  have hden_pos : (0 : ℝ) < ((Nat.log 2 (fourierSparsity f) + 1 : ℕ) : ℝ) ^ p := by positivity
  have hmul : c * (2 : ℝ) ^ (6 * k) ≤
      16 * (2 : ℝ) ^ (5 * k) * (2 : ℝ) ^ (2 * p * r) := by
    have hstep1 : c * (fourierSparsity f : ℝ) ≤
        (foldingSize (fourierSupport f) γ₁ γ₂ : ℝ) *
          ((Nat.log 2 (fourierSparsity f) + 1 : ℕ) : ℝ) ^ p :=
      (div_le_iff₀ hden_pos).mp hbig
    calc c * (2 : ℝ) ^ (6 * k)
        ≤ c * (fourierSparsity f : ℝ) := mul_le_mul_of_nonneg_left hspar_r hc.le
      _ ≤ (foldingSize (fourierSupport f) γ₁ γ₂ : ℝ) *
            ((Nat.log 2 (fourierSparsity f) + 1 : ℕ) : ℝ) ^ p := hstep1
      _ ≤ (16 * (2 : ℝ) ^ (5 * k)) * (2 : ℝ) ^ (2 * p * r) :=
          mul_le_mul hfold_r hpow_log (by positivity) (by positivity)
  have h16c : (16 : ℝ) < c * (2 : ℝ) ^ r := by
    have hr_gt : 16 / c < (r : ℝ) := hM.trans_le (by exact_mod_cast hrM)
    have hr_lt_pow : (r : ℝ) < (2 : ℝ) ^ r := by exact_mod_cast (Nat.lt_two_pow_self (n := r))
    have hlt : 16 / c < (2 : ℝ) ^ r := hr_gt.trans hr_lt_pow
    rwa [div_lt_iff₀ hc, mul_comm] at hlt
  have h2k : (2 : ℝ) ^ (6 * k) = (2 : ℝ) ^ (5 * k) * ((2 : ℝ) ^ r * (2 : ℝ) ^ (2 * p * r)) := by
    rw [← pow_add, ← pow_add]
    congr 1
    simp only [k]
    ring
  rw [h2k] at hmul
  have hstrict : 16 * (2 : ℝ) ^ (5 * k) * (2 : ℝ) ^ (2 * p * r) <
      c * ((2 : ℝ) ^ (5 * k) * ((2 : ℝ) ^ r * (2 : ℝ) ^ (2 * p * r))) := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (5 * k) * (2 : ℝ) ^ (2 * p * r) := by positivity
    calc 16 * (2 : ℝ) ^ (5 * k) * (2 : ℝ) ^ (2 * p * r)
        = 16 * ((2 : ℝ) ^ (5 * k) * (2 : ℝ) ^ (2 * p * r)) := by ring
      _ < (c * (2 : ℝ) ^ r) * ((2 : ℝ) ^ (5 * k) * (2 : ℝ) ^ (2 * p * r)) :=
          mul_lt_mul_of_pos_right h16c hpos
      _ = c * ((2 : ℝ) ^ (5 * k) * ((2 : ℝ) ^ r * (2 : ℝ) ^ (2 * p * r))) := by ring
  linarith

/-- **Remark 3.8 (`rmk:improvedBounds`)**: choosing `2^(q*r)` affine subspaces in
`𝔽₂^((6*q+1)*r)` (ambient dimension `(6 + 1/q) k`) produces, for every `q ≥ 1` and infinitely
many `n`, a Boolean function `f : 𝔽₂ⁿ → {-1, 1}` with
`|(𝒮 + γ₁) ∩ (𝒮 + γ₂)| ≤ 16 * |𝒮| ^ ((4*q + 1) / (5*q + 1))` for all `γ₁ ≠ γ₂`, where the
exponent `(4*q + 1) / (5*q + 1) → 4/5` as `q → ∞`. -/
theorem improvedGreedy {q : ℕ} (hq : 1 ≤ q) (N : ℕ) :
    ∃ n ≥ N, ∃ f : (Fin n → ZMod 2) → ℝ,
      IsBooleanSign f ∧
      ∀ γ₁ γ₂ : Fin n → ZMod 2, γ₁ ≠ γ₂ →
        (foldingSize (fourierSupport f) γ₁ γ₂ : ℝ) ≤
          16 * (fourierSparsity f : ℝ) ^ (((4 * q + 1 : ℕ) : ℝ) / ((5 * q + 1 : ℕ) : ℝ)) := by
  let r := max 3 N
  have hr3 : 3 ≤ r := le_max_left 3 N
  let k := q * r
  let m := (6 * q + 1) * r
  have hNk : N ≤ 2 ^ k + m := by
    have h1 : N ≤ r := le_max_right 3 N
    have h2 : r ≤ m := by
      simp only [m]
      nlinarith
    exact h1.trans (h2.trans (Nat.le_add_left _ _))
  obtain ⟨ω, hgood⟩ := exists_goodSubspaceFamily_param hq hr3
  let e : Fin m ⊕ Fin (2 ^ k) ≃ Fin (2 ^ k + m) :=
    (Equiv.sumComm (Fin m) (Fin (2 ^ k))).trans finSumFinEquiv
  let f : (Fin (2 ^ k + m) → ZMod 2) → ℝ := fun x => subspaceAddressingFn ω (x ∘ e)
  refine ⟨2 ^ k + m, hNk, f,
    isBooleanSign_comp_equiv e (subspaceAddressingFn_isBooleanSign hgood.aff_disjoint),
    fun γ₁ γ₂ hne => ?_⟩
  have hspar : 2 ^ ((5 * q + 1) * r) ≤ fourierSparsity f := by
    rw [fourierSparsity_comp_equiv]
    have h := card_fourierSupport_subspaceAddressing_param_ge ω hgood.finrank_eq
    have hexp : 2 ^ k * 2 ^ (m - 2 * k) = 2 ^ ((5 * q + 1) * r) := by
      rw [← pow_add]
      congr 1
      have hsub : m - 2 * k = (4 * q + 1) * r := by
        have : 2 * k + (4 * q + 1) * r = m := by simp only [k, m]; ring
        omega
      rw [hsub]
      simp only [k]; ring
    rwa [hexp] at h
  have hfold : foldingSize (fourierSupport f) γ₁ γ₂ ≤ 16 * 2 ^ ((4 * q + 1) * r) := by
    rw [foldingSize_comp_equiv]
    have hne' : γ₁ ∘ e ≠ γ₂ ∘ e := by
      intro heq; apply hne; funext i
      have hi := congrFun heq (e.symm i)
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hi
    have h := foldingSize_subspaceAddressing_param_le ω hgood (by nlinarith)
      (by omega) hne'
    have hsub : m - 2 * k = (4 * q + 1) * r := by
      have : 2 * k + (4 * q + 1) * r = m := by simp only [k, m]; ring
      omega
    rw [hsub] at h
    exact h.trans (Nat.mul_le_mul_right _ (by norm_num))
  have h1 : (foldingSize (fourierSupport f) γ₁ γ₂ : ℝ) ≤ 16 * (2 : ℝ) ^ ((4 * q + 1) * r) := by
    exact_mod_cast hfold
  have h2 : (2 : ℝ) ^ ((5 * q + 1) * r) ≤ (fourierSparsity f : ℝ) := by
    exact_mod_cast hspar
  have hpow : (2 : ℝ) ^ ((4 * q + 1) * r) =
      ((2 : ℝ) ^ ((5 * q + 1) * r)) ^ (((4 * q + 1 : ℕ) : ℝ) / ((5 * q + 1 : ℕ) : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    have hpos : ((5 * q + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
  calc (foldingSize (fourierSupport f) γ₁ γ₂ : ℝ)
      ≤ 16 * (2 : ℝ) ^ ((4 * q + 1) * r) := h1
    _ = 16 * ((2 : ℝ) ^ ((5 * q + 1) * r)) ^
          (((4 * q + 1 : ℕ) : ℝ) / ((5 * q + 1 : ℕ) : ℝ)) := by rw [hpow]
    _ ≤ 16 * (fourierSparsity f : ℝ) ^ (((4 * q + 1 : ℕ) : ℝ) / ((5 * q + 1 : ℕ) : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact Real.rpow_le_rpow (by positivity) h2 (by positivity)

/-! ### Section 5 observation: simple PDT for subspace addressing -/

private def queryCoords {ι β : Type*} [Fintype ι] [DecidableEq ι] :
    List ι → ((ι → ZMod 2) → ParityDecisionTree ι β) → (ι → ZMod 2) →
      ParityDecisionTree ι β
  | [], cont, a => cont a
  | i :: l, cont, a =>
      .node (Pi.single i 1)
        (queryCoords l cont (Function.update a i 0))
        (queryCoords l cont (Function.update a i 1))

private theorem eval_queryCoords {ι β : Type*} [Fintype ι] [DecidableEq ι]
    (l : List ι) (cont : (ι → ZMod 2) → ParityDecisionTree ι β) (a x : ι → ZMod 2) :
    (queryCoords l cont a).eval x =
      (cont fun j => if j ∈ l then x j else a j).eval x := by
  induction l generalizing a with
  | nil => simp [queryCoords]
  | cons i l ih =>
    simp only [queryCoords, ParityDecisionTree.eval_node, dotProduct_single, mul_one]
    have hstep :
        (if x i = 0 then (queryCoords l cont (Function.update a i 0)).eval x
          else (queryCoords l cont (Function.update a i 1)).eval x) =
        (queryCoords l cont (Function.update a i (x i))).eval x := by
      rcases zmod2_eq_zero_or_one (x i) with h | h <;> simp [h]
    rw [hstep, ih]
    congr 2
    funext j
    by_cases hjl : j ∈ l
    · simp [hjl]
    · by_cases hji : j = i
      · subst hji; simp [hjl]
      · simp [hjl, hji]

private theorem depth_queryCoords_le {ι β : Type*} [Fintype ι] [DecidableEq ι]
    (l : List ι) (cont : (ι → ZMod 2) → ParityDecisionTree ι β) (a : ι → ZMod 2)
    {d : ℕ} (hcont : ∀ b, (cont b).depth ≤ d) :
    (queryCoords l cont a).depth ≤ l.length + d := by
  induction l generalizing a with
  | nil => simpa [queryCoords] using hcont a
  | cons i l ih =>
    simp only [queryCoords, ParityDecisionTree.depth_node, List.length_cons]
    have h0 := ih (Function.update a i 0)
    have h1 := ih (Function.update a i 1)
    omega

/-- **Section 5 (`sec:conc`)**: the subspace addressing function on `𝔽₂^m × 𝔽₂^{2^k}` admits a
parity decision tree (in fact, a standard decision tree) of depth at most `m + 1` (for `m = 7k`,
depth at most `7k + 1`): query all `m` address bits `x`, then query `y_i` if `x ∈ A_i` or output
`1` otherwise. -/
theorem subspaceAddressing_pdtComplexity_le {k m : ℕ} {ω : SubspaceSample k m}
    (hdisj : ∀ i j : Fin (2 ^ k), i ≠ j →
      Disjoint (sampleAff ω i : Set (Fin m → ZMod 2)) (sampleAff ω j : Set (Fin m → ZMod 2))) :
    ParityDecisionTree.complexity (subspaceAddressingFn ω) ≤ m + 1 := by
  classical
  let addrList : List (Fin m ⊕ Fin (2 ^ k)) := (List.finRange m).map Sum.inl
  let cont (a : Fin m ⊕ Fin (2 ^ k) → ZMod 2) :
      ParityDecisionTree (Fin m ⊕ Fin (2 ^ k)) ℝ :=
    if h : ∃ i : Fin (2 ^ k), a ∘ Sum.inl ∈ sampleAff ω i then
      .node (Pi.single (Sum.inr h.choose) 1) (.leaf 1) (.leaf (-1))
    else
      .leaf 1
  let tree : ParityDecisionTree (Fin m ⊕ Fin (2 ^ k)) ℝ := queryCoords addrList cont 0
  have hcomp : tree.Computes (subspaceAddressingFn ω) := by
    rw [ParityDecisionTree.computes_iff]
    intro z
    change (queryCoords addrList cont 0).eval z = subspaceAddressingFn ω z
    rw [eval_queryCoords]
    have hcont_eq : ∀ a : Fin m ⊕ Fin (2 ^ k) → ZMod 2, a ∘ Sum.inl = z ∘ Sum.inl →
        (cont a).eval z = subspaceAddressingFn ω z := by
      intro a ha
      simp only [cont]
      split_ifs with hex
      · have hi : z ∘ Sum.inl ∈ sampleAff ω hex.choose := ha ▸ hex.choose_spec
        rw [subspaceAddressingFn_of_mem hdisj hi]
        simp only [ParityDecisionTree.eval_node, ParityDecisionTree.eval_leaf, dotProduct_single,
          mul_one]
        rcases zmod2_eq_zero_or_one (z (Sum.inr hex.choose)) with h | h <;>
          simp [h, show (1 : ZMod 2).val = 1 from rfl]
      · push Not at hex
        have hex' : ∀ i : Fin (2 ^ k), z ∘ Sum.inl ∉ sampleAff ω i := fun i => ha ▸ hex i
        rw [subspaceAddressingFn_of_notMem ω hex', ParityDecisionTree.eval_leaf]
    refine hcont_eq _ ?_
    funext a
    have hmem : Sum.inl a ∈ addrList := List.mem_map.mpr ⟨a, List.mem_finRange a, rfl⟩
    simp [hmem]
  have hdepth : tree.depth ≤ m + 1 := by
    have hcont : ∀ b, (cont b).depth ≤ 1 := by
      intro b
      simp only [cont]
      split_ifs <;> simp
    have hlen : addrList.length = m := by simp [addrList]
    simpa [hlen] using depth_queryCoords_le addrList cont 0 hcont
  exact (ParityDecisionTree.complexity_le_depth hcomp).trans hdepth

end Papers.arxiv_2312_09400
