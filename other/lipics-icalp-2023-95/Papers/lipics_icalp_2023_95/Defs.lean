module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rotem Oshman and Tal Roth, "The Communication
   Complexity of Set Intersection Under Product Distributions", lipics-icalp-2023-95, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2023.95. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Entropy
public import CslibFrontier.Probability.Product
public import Mathlib.Data.Nat.Log
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.TakeDrop

/-!
# Multiparty Set Intersection and Communication Models

Core definitions for the formalization of Oshman and Roth,
*The Communication Complexity of Set Intersection Under Product Distributions* (ICALP 2023,
DOI `10.4230/LIPIcs.ICALP.2023.95`).

## Main definitions

* `Papers.lipics_icalp_2023_95.Input`: `k`-party inputs in `({0, 1}^n)^k`.
* `Papers.lipics_icalp_2023_95.intersectionBit`, `intersection`, `intersectionSize`:
  coordinate-wise and full set intersection `INT_{n,k}(X^1, …, X^k) = ⋂_ℓ X^ℓ`.
* `Papers.lipics_icalp_2023_95.ProductDist`: product distributions `μ = μ^1 × ⋯ × μ^k`
  over `k` independent players, each with an arbitrary distribution over `{0, 1}^n`.
* `Papers.lipics_icalp_2023_95.IsPrefixFree`, `encodeFinset`, `encodeRestriction`:
  prefix-free binary encodings of subsets of `Fin n` used in coordinator protocols.
* `Papers.lipics_icalp_2023_95.BlackboardProtocol`: deterministic multiparty shared-blackboard
  protocol tree with variable-length bit transcripts and expected communication cost.
* `Papers.lipics_icalp_2023_95.WeakOutputSpec`, `WeakBlackboardProtocol`: weak output model
  where each player `j` outputs bits `{S_i : i ∈ I_j(τ)}` as a function of `(τ, X^j)`.
* `Papers.lipics_icalp_2023_95.CoordinatorProtocol`: multi-round deterministic coordinator-model
  protocol over raw prefix-free bitstrings enforcing private-channel player views.
* `Papers.lipics_icalp_2023_95.RandomizedBlackboardProtocol`: randomized multiparty
  shared-blackboard protocols and worst-case randomized communication complexity.
-/

public section

namespace Papers.lipics_icalp_2023_95

open Cslib.Probability.PMF

/-! ### Set intersection inputs and product distributions -/

/-- A `k`-party input to the set intersection problem on universe `Fin n`: each player `ℓ` holds
the characteristic vector `X ℓ : Fin n → Bool` of a subset of `[n]`. -/
abbrev Input (n k : ℕ) : Type := Fin k → Fin n → Bool

/-- Indicator bit `S_i` for whether coordinate `i` lies in the intersection `⋂_ℓ X^ℓ`. -/
@[expose] def intersectionBit {n k : ℕ} (X : Input n k) (i : Fin n) : Bool :=
  decide (∀ ℓ : Fin k, X ℓ i = true)

/-- The full intersection characteristic vector `S = ⋂_ℓ X^ℓ`. -/
@[expose] def intersection {n k : ℕ} (X : Input n k) : Fin n → Bool :=
  fun i ↦ intersectionBit X i

/-- The cardinality `|S|` of the intersection `⋂_ℓ X^ℓ`. -/
@[expose] def intersectionSize {n k : ℕ} (X : Input n k) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ intersectionBit X i = true).card

theorem intersection_apply {n k : ℕ} (X : Input n k) (i : Fin n) :
    intersection X i = intersectionBit X i := by rfl

theorem intersectionBit_eq_decide {n k : ℕ} (X : Input n k) (i : Fin n) :
    intersectionBit X i = decide (∀ ℓ : Fin k, X ℓ i = true) := by rfl

theorem intersectionBit_eq_true_iff {n k : ℕ} (X : Input n k) (i : Fin n) :
    intersectionBit X i = true ↔ ∀ ℓ : Fin k, X ℓ i = true := by
  simp [intersectionBit]

theorem intersectionBit_eq_false_iff {n k : ℕ} (X : Input n k) (i : Fin n) :
    intersectionBit X i = false ↔ ∃ ℓ : Fin k, X ℓ i = false := by
  simp [intersectionBit]

theorem intersectionSize_eq_sum {n k : ℕ} (X : Input n k) :
    (intersectionSize X : ℝ) = ∑ i : Fin n, if intersectionBit X i then (1 : ℝ) else 0 := by
  simp [intersectionSize, Finset.sum_boole]

/-- A product distribution `μ = μ^1 × ⋯ × μ^k` over `k` independent players, where each player `ℓ`
draws `X^ℓ ∈ {0, 1}^n` from an arbitrary (possibly correlated across coordinates) distribution
`μ ℓ : PMF (Fin n → Bool)`. -/
abbrev ProductDist (n k : ℕ) : Type := Fin k → PMF (Fin n → Bool)

/-- The joint PMF `Cslib.Probability.PMF.pi μ` associated to a product distribution `μ`. -/
@[expose] noncomputable def ProductDist.toPMF {n k : ℕ} (μ : ProductDist n k) :
    PMF (Input n k) :=
  pi μ

theorem ProductDist.toPMF_eq_pi {n k : ℕ} (μ : ProductDist n k) :
    μ.toPMF = pi μ := by rfl

/-- The marginal probability `μ_i^ℓ = Pr[X_i^ℓ = 1] = E[X_i^ℓ]` for player `ℓ` and
coordinate `i`. -/
noncomputable def marginal {n k : ℕ} (μ : ProductDist n k) (ℓ : Fin k) (i : Fin n) : ℝ :=
  ((μ ℓ).map (fun x ↦ x i) true).toReal

theorem marginal_eq {n k : ℕ} (μ : ProductDist n k) (ℓ : Fin k) (i : Fin n) :
    marginal μ ℓ i = ((μ ℓ).map (fun x ↦ x i) true).toReal := by rfl

/-- Expected value `E_μ[S_i] = Pr_μ[S_i = 1]` of the `i`-th intersection bit. -/
noncomputable def expectedIntersectionBit {n k : ℕ} (μ : PMF (Input n k)) (i : Fin n) : ℝ :=
  (μ.map (fun X ↦ intersectionBit X i) true).toReal

theorem expectedIntersectionBit_eq {n k : ℕ} (μ : PMF (Input n k)) (i : Fin n) :
    expectedIntersectionBit μ i = (μ.map (fun X ↦ intersectionBit X i) true).toReal := by rfl

/-- Expected size `E_μ[|S|]` of the intersection under `μ`. -/
noncomputable def expectedIntersectionSize {n k : ℕ} (μ : PMF (Input n k)) : ℝ :=
  ∑ X : Input n k, (μ X).toReal * (intersectionSize X : ℝ)

/-- Shannon entropy `H_μ(S)` (in bits) of the intersection vector `S` under `μ`. -/
noncomputable def intersectionEntropy {n k : ℕ} (μ : PMF (Input n k)) : ℝ :=
  entropy (μ.map intersection)

theorem intersectionEntropy_eq {n k : ℕ} (μ : PMF (Input n k)) :
    intersectionEntropy μ = entropy (μ.map intersection) := by rfl

theorem marginal_nonneg {n k : ℕ} (μ : ProductDist n k) (ℓ : Fin k) (i : Fin n) :
    0 ≤ marginal μ ℓ i :=
  ENNReal.toReal_nonneg

theorem marginal_le_one {n k : ℕ} (μ : ProductDist n k) (ℓ : Fin k) (i : Fin n) :
    marginal μ ℓ i ≤ 1 := by
  unfold marginal
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by simpa only [ENNReal.ofReal_one] using PMF.coe_le_one ((μ ℓ).map (fun x ↦ x i)) true)

theorem marginal_eq_sum {n k : ℕ} (μ : ProductDist n k) (ℓ : Fin k) (i : Fin n) :
    marginal μ ℓ i = ∑ x : Fin n → Bool, (μ ℓ x).toReal * if x i then (1 : ℝ) else 0 := by
  unfold marginal
  have h1 := sum_map_mul (μ ℓ) (fun x : Fin n → Bool ↦ x i)
    (fun b : Bool ↦ if b then (1 : ℝ) else 0)
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, mul_one, mul_zero,
    add_zero] at h1
  exact h1

theorem one_sub_marginal_eq_sum {n k : ℕ} (μ : ProductDist n k) (ℓ : Fin k) (i : Fin n) :
    1 - marginal μ ℓ i = ∑ x : Fin n → Bool, (μ ℓ x).toReal * if x i then (0 : ℝ) else 1 := by
  rw [marginal_eq_sum]
  have hsum : ∑ x : Fin n → Bool, (μ ℓ x).toReal = 1 := sum_toReal (μ ℓ)
  calc
    1 - ∑ x : Fin n → Bool, (μ ℓ x).toReal * (if x i then (1 : ℝ) else 0)
        = (∑ x : Fin n → Bool, (μ ℓ x).toReal) -
            ∑ x : Fin n → Bool, (μ ℓ x).toReal * (if x i then (1 : ℝ) else 0) := by rw [hsum]
    _ = ∑ x : Fin n → Bool, ((μ ℓ x).toReal - (μ ℓ x).toReal * (if x i then 1 else 0)) := by
          rw [← Finset.sum_sub_distrib]
    _ = ∑ x : Fin n → Bool, (μ ℓ x).toReal * if x i then (0 : ℝ) else 1 := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          cases x i <;> simp

theorem expectedIntersectionBit_nonneg {n k : ℕ} (μ : PMF (Input n k)) (i : Fin n) :
    0 ≤ expectedIntersectionBit μ i :=
  ENNReal.toReal_nonneg

theorem expectedIntersectionBit_le_one {n k : ℕ} (μ : PMF (Input n k)) (i : Fin n) :
    expectedIntersectionBit μ i ≤ 1 := by
  unfold expectedIntersectionBit
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by
      simpa only [ENNReal.ofReal_one] using
        PMF.coe_le_one (μ.map (fun X ↦ intersectionBit X i)) true)

theorem expectedIntersectionBit_eq_sum {n k : ℕ} (μ : PMF (Input n k)) (i : Fin n) :
    expectedIntersectionBit μ i =
      ∑ X : Input n k, (μ X).toReal * if intersectionBit X i then (1 : ℝ) else 0 := by
  unfold expectedIntersectionBit
  have h1 := sum_map_mul μ (fun X : Input n k ↦ intersectionBit X i)
    (fun b : Bool ↦ if b then (1 : ℝ) else 0)
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, mul_one, mul_zero,
    add_zero] at h1
  exact h1

theorem expectedIntersectionSize_eq_sum {n k : ℕ} (μ : PMF (Input n k)) :
    expectedIntersectionSize μ = ∑ i : Fin n, expectedIntersectionBit μ i := by
  unfold expectedIntersectionSize
  simp_rw [intersectionSize_eq_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ (expectedIntersectionBit_eq_sum μ i).symm

/-- For a product distribution `μ`, the probability that coordinate `i` lies in the intersection
factors as the product of the player marginals `∏ ℓ, μ_i^ℓ`. -/
theorem expectedIntersectionBit_product {n k : ℕ} (μ : ProductDist n k) (i : Fin n) :
    expectedIntersectionBit μ.toPMF i = ∏ ℓ : Fin k, marginal μ ℓ i := by
  rw [expectedIntersectionBit_eq_sum]
  simp_rw [marginal_eq_sum]
  have hprod :
      ∏ ℓ : Fin k, ∑ x : Fin n → Bool, (μ ℓ x).toReal * (if x i then (1 : ℝ) else 0) =
        ∑ X : Input n k, ∏ ℓ : Fin k, ((μ ℓ (X ℓ)).toReal * if X ℓ i then (1 : ℝ) else 0) :=
    (Fintype.prod_sum fun ℓ x ↦ (μ ℓ x).toReal * if x i then (1 : ℝ) else 0)
  rw [hprod]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  rw [ProductDist.toPMF, pi_apply, ENNReal.toReal_prod, Finset.prod_mul_distrib]
  congr 1
  by_cases h : ∀ ℓ : Fin k, X ℓ i = true
  · have h1 : intersectionBit X i = true := (intersectionBit_eq_true_iff X i).mpr h
    rw [h1, ite_eq_left rfl]
    symm
    exact Finset.prod_eq_one fun ℓ _ ↦ by rw [h ℓ, ite_eq_left rfl]
  · have h0 : intersectionBit X i = false := by
      rw [intersectionBit_eq_false_iff]
      push Not at h
      obtain ⟨ℓ₀, hℓ₀⟩ := h
      exact ⟨ℓ₀, Bool.eq_false_iff.mpr hℓ₀⟩
    rw [h0, ite_eq_right Bool.false_ne_true]
    push Not at h
    obtain ⟨ℓ₀, hℓ₀⟩ := h
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ ℓ₀) (ite_eq_right hℓ₀)

/-! ### Prefix-free binary encodings of finite subsets -/

/-- A binary encoding `enc : α → List Bool` is prefix-free if no codeword is a prefix of a
distinct codeword. -/
@[expose] def IsPrefixFree {α : Type*} (enc : α → List Bool) : Prop :=
  ∀ a b, enc a <+: enc b → a = b

theorem isPrefixFree_const_nil {α : Type*} [Subsingleton α] :
    IsPrefixFree (fun _ : α ↦ ([] : List Bool)) :=
  fun a b _ ↦ Subsingleton.elim a b

/-- Fixed-width `w`-bit binary representation of a natural number `m` (LSB first). -/
@[expose] def natToBits : ℕ → ℕ → List Bool
  | 0, _ => []
  | w + 1, m => (m % 2 == 1) :: natToBits w (m / 2)

theorem length_natToBits (w m : ℕ) : (natToBits w m).length = w := by
  induction w generalizing m with
  | zero => rfl
  | succ w ih => simp [natToBits, ih]

theorem natToBits_injective {w m₁ m₂ : ℕ} (h₁ : m₁ < 2 ^ w) (h₂ : m₂ < 2 ^ w)
    (heq : natToBits w m₁ = natToBits w m₂) : m₁ = m₂ := by
  induction w generalizing m₁ m₂ with
  | zero => omega
  | succ w ih =>
    simp only [natToBits, List.cons.injEq] at heq
    have hdiv : m₁ / 2 = m₂ / 2 :=
      ih (by rw [pow_succ'] at h₁; omega) (by rw [pow_succ'] at h₂; omega) heq.2
    have hmod : m₁ % 2 = m₂ % 2 := by
      have hm1 : m₁ % 2 = 0 ∨ m₁ % 2 = 1 := Nat.mod_two_eq_zero_or_one m₁
      have hm2 : m₂ % 2 = 0 ∨ m₂ % 2 = 1 := Nat.mod_two_eq_zero_or_one m₂
      rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2 <;> simp_all
    omega

/-- Prefix-free binary encoding of a list of indices in `Fin n` using width `w = Nat.clog 2 n`:
each element is prefixed by `true` followed by its `w`-bit index, terminated by `false`. -/
@[expose] def encodeFinList (n : ℕ) : List (Fin n) → List Bool
  | [] => [false]
  | i :: rest => true :: (natToBits (Nat.clog 2 n) i.val ++ encodeFinList n rest)

theorem length_encodeFinList (n : ℕ) (l : List (Fin n)) :
    (encodeFinList n l).length = l.length * (Nat.clog 2 n + 1) + 1 := by
  induction l with
  | nil => simp [encodeFinList]
  | cons i rest ih =>
    simp only [encodeFinList, List.length_cons, List.length_append, length_natToBits, ih]
    ring

theorem encodeFinList_prefix_free (n : ℕ) : IsPrefixFree (encodeFinList n) := by
  intro l₁ l₂ hpre
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons j rest₂ =>
      simp only [encodeFinList] at hpre
      rcases hpre with ⟨t, ht⟩
      simp at ht
  | cons i rest₁ ih =>
    cases l₂ with
    | nil =>
      simp only [encodeFinList] at hpre
      rcases hpre with ⟨t, ht⟩
      simp at ht
    | cons j rest₂ =>
      simp only [encodeFinList] at hpre
      rcases hpre with ⟨t, ht⟩
      simp only [List.cons_append, List.cons.injEq, true_and] at ht
      have htake := congrArg (List.take (Nat.clog 2 n)) ht
      have hdrop := congrArg (List.drop (Nat.clog 2 n)) ht
      rw [List.append_assoc, List.take_left' (length_natToBits _ _),
        List.take_left' (length_natToBits _ _)] at htake
      rw [List.append_assoc, List.drop_left' (length_natToBits _ _),
        List.drop_left' (length_natToBits _ _)] at hdrop
      have hpow : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide : 1 < 2) n
      have hij : i = j :=
        Fin.ext (natToBits_injective (lt_of_lt_of_le i.isLt hpow)
          (lt_of_lt_of_le j.isLt hpow) htake)
      have hrest : rest₁ = rest₂ := ih rest₂ ⟨t, hdrop⟩
      rw [hij, hrest]

/-- Prefix-free binary encoding of a subset `s : Finset (Fin n)` using sorted elements. -/
@[expose] def encodeFinset (n : ℕ) (s : Finset (Fin n)) : List Bool :=
  encodeFinList n (s.sort (· ≤ ·))

theorem length_encodeFinset (n : ℕ) (s : Finset (Fin n)) :
    (encodeFinset n s).length = s.card * (Nat.clog 2 n + 1) + 1 := by
  rw [encodeFinset, length_encodeFinList, Finset.length_sort]

theorem isPrefixFree_encodeFinset (n : ℕ) : IsPrefixFree (encodeFinset n) := by
  intro s₁ s₂ hpre
  have hsort : s₁.sort (· ≤ ·) = s₂.sort (· ≤ ·) := encodeFinList_prefix_free n _ _ hpre
  ext i
  rw [← Finset.mem_sort (r := (· ≤ ·)), hsort, Finset.mem_sort (r := (· ≤ ·))]

private theorem prefix_of_append_eq {a b c d : List Bool} (h : a ++ b = c ++ d)
    (hlen : a.length ≤ c.length) : a <+: c := by
  have htake := congrArg (List.take a.length) h
  rw [List.take_left, List.take_append_of_le_length hlen] at htake
  rw [htake]
  exact List.take_prefix a.length c

/-- Prefix-free encoding of a pair of subsets `Finset (Fin n) × Finset (Fin n)` by concatenation
of their prefix-free encodings. -/
@[expose] def encodeFinsetPair (n : ℕ) (p : Finset (Fin n) × Finset (Fin n)) : List Bool :=
  encodeFinset n p.1 ++ encodeFinset n p.2

theorem length_encodeFinsetPair (n : ℕ) (p : Finset (Fin n) × Finset (Fin n)) :
    (encodeFinsetPair n p).length = (p.1.card + p.2.card) * (Nat.clog 2 n + 1) + 2 := by
  rw [encodeFinsetPair, List.length_append, length_encodeFinset, length_encodeFinset]
  ring

theorem isPrefixFree_append {α β : Type*} {e₁ : α → List Bool} {e₂ : β → List Bool}
    (h₁ : IsPrefixFree e₁) (h₂ : IsPrefixFree e₂) :
    IsPrefixFree (fun p : α × β ↦ e₁ p.1 ++ e₂ p.2) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨t, ht⟩
  dsimp only at ht
  have ha : a₁ = a₂ := by
    by_cases hlen : (e₁ a₁).length ≤ (e₁ a₂).length
    · exact h₁ a₁ a₂ (prefix_of_append_eq (by simpa [List.append_assoc] using ht) hlen)
    · exact (h₁ a₂ a₁ (prefix_of_append_eq (by simpa [List.append_assoc] using ht.symm)
        (Nat.le_of_not_ge hlen))).symm
  subst ha
  have hb : e₂ b₁ ++ t = e₂ b₂ := by simpa [List.append_assoc] using ht
  exact Prod.ext rfl (h₂ b₁ b₂ ⟨t, hb⟩)

theorem isPrefixFree_encodeFinsetPair (n : ℕ) : IsPrefixFree (encodeFinsetPair n) :=
  isPrefixFree_append (isPrefixFree_encodeFinset n) (isPrefixFree_encodeFinset n)

/-- Prefix-free encoding of a finite tuple of messages `Fin k → α` by concatenation. -/
@[expose] def encodeTuple {k : ℕ} {α : Type*} (enc : α → List Bool) (f : Fin k → α) : List Bool :=
  (List.finRange k).flatMap (fun ℓ ↦ enc (f ℓ))

theorem length_encodeTuple {k : ℕ} {α : Type*} (enc : α → List Bool) (f : Fin k → α) :
    (encodeTuple enc f).length = ∑ ℓ : Fin k, (enc (f ℓ)).length := by
  unfold encodeTuple
  rw [List.length_flatMap, ← Fin.sum_univ_def]

private theorem isPrefixFree_flatMap_list {α β : Type*} {enc : α → List Bool}
    (henc : IsPrefixFree enc) (xs : List β) (f g : β → α)
    (hpre : xs.flatMap (fun b ↦ enc (f b)) <+: xs.flatMap (fun b ↦ enc (g b))) :
    ∀ b ∈ xs, f b = g b := by
  induction xs with
  | nil => intro b hb; simp at hb
  | cons x rest ih =>
    simp only [List.flatMap_cons] at hpre
    rcases hpre with ⟨t, ht⟩
    have hx : f x = g x := by
      by_cases hlen : (enc (f x)).length ≤ (enc (g x)).length
      · exact henc (f x) (g x) (prefix_of_append_eq (by simpa [List.append_assoc] using ht) hlen)
      · exact (henc (g x) (f x) (prefix_of_append_eq (by simpa [List.append_assoc] using ht.symm)
          (Nat.le_of_not_ge hlen))).symm
    have hrest : rest.flatMap (fun b ↦ enc (f b)) ++ t = rest.flatMap (fun b ↦ enc (g b)) := by
      rw [hx] at ht
      simpa [List.append_assoc] using ht
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact hx
    · exact ih ⟨t, hrest⟩ b hb'

theorem isPrefixFree_encodeTuple {k : ℕ} {α : Type*} {enc : α → List Bool}
    (henc : IsPrefixFree enc) : IsPrefixFree (encodeTuple (k := k) enc) := by
  intro f g hpre
  funext ℓ
  exact isPrefixFree_flatMap_list henc (List.finRange k) f g hpre ℓ (List.mem_finRange ℓ)

/-- Fixed-length `|T|`-bit encoding of a bit vector restricted to `T : Finset (Fin n)`:
1 bit per element of `T` in canonical sorted order. -/
@[expose] def encodeRestriction {n : ℕ} (T : Finset (Fin n)) (v : T → Bool) : List Bool :=
  (T.sort (· ≤ ·)).attach.map fun ⟨i, hi⟩ ↦ v ⟨i, (Finset.mem_sort (r := (· ≤ ·))).mp hi⟩

theorem length_encodeRestriction {n : ℕ} (T : Finset (Fin n)) (v : T → Bool) :
    (encodeRestriction T v).length = T.card := by
  simp [encodeRestriction, Finset.length_sort]

theorem isPrefixFree_encodeRestriction {n : ℕ} (T : Finset (Fin n)) :
    IsPrefixFree (encodeRestriction T) := by
  intro v₁ v₂ hpre
  have hlen : (encodeRestriction T v₁).length = (encodeRestriction T v₂).length := by
    simp [length_encodeRestriction]
  have heq : encodeRestriction T v₁ = encodeRestriction T v₂ :=
    List.IsPrefix.eq_of_length hpre hlen
  funext ⟨i, hi⟩
  have hmem : i ∈ T.sort (· ≤ ·) := (Finset.mem_sort (r := (· ≤ ·))).mpr hi
  obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hmem
  have hget := congrArg (fun l : List Bool ↦ l[idx]?) heq
  simp only [encodeRestriction, List.getElem?_map, List.getElem?_attach,
    List.getElem?_eq_getElem hidx_lt] at hget
  simpa [hidx_eq] using hget

/-- Classical inverse decoder for any prefix-free encoding `enc : α → List Bool`, returning a
default value outside the range of `enc`. -/
noncomputable def decodeOfPrefixFree {α : Type*} [Nonempty α] (enc : α → List Bool)
    (bits : List Bool) : α := by
  classical
  exact if h : ∃ a, enc a = bits then h.choose else Classical.arbitrary α

theorem decodeOfPrefixFree_encode {α : Type*} [Nonempty α] {enc : α → List Bool}
    (henc : IsPrefixFree enc) (a : α) :
    decodeOfPrefixFree enc (enc a) = a := by
  classical
  unfold decodeOfPrefixFree
  have hex : ∃ b, enc b = enc a := ⟨a, rfl⟩
  rw [dite_eq_left hex]
  exact henc hex.choose a (by rw [hex.choose_spec])

/-! ### Shared blackboard multiparty communication model -/

/-- A deterministic `k`-player Number-In-Hand (NIH) protocol in the shared blackboard model.
At each internal node, a player `player : Fin k` determined by the blackboard transcript writes one
bit `send (x player) : Bool` to the blackboard. -/
inductive BlackboardProtocol {k : ℕ} (X : Fin k → Type*) (Z : Type*) where
  | output (z : Z)
  | speak (player : Fin k) (send : X player → Bool)
      (left right : BlackboardProtocol X Z)

namespace BlackboardProtocol

variable {k : ℕ} {X : Fin k → Type*} {Z : Type*}

/-- Output produced by a shared-blackboard protocol on input `x`. -/
@[expose] def run : BlackboardProtocol X Z → (∀ ℓ, X ℓ) → Z
  | .output z, _ => z
  | .speak p send l r, x => cond (send (x p)) (r.run x) (l.run x)

/-- Binary transcript written on the blackboard on input `x`. -/
@[expose] def transcript : BlackboardProtocol X Z → (∀ ℓ, X ℓ) → List Bool
  | .output _, _ => []
  | .speak p send l r, x =>
      let b := send (x p)
      b :: cond b (r.transcript x) (l.transcript x)

/-- Number of bits written on the blackboard on input `x`. -/
@[expose] def commCost (P : BlackboardProtocol X Z) (x : ∀ ℓ, X ℓ) : ℕ :=
  (P.transcript x).length

/-- Number of leaves of the protocol tree. -/
@[expose] def leafCount : BlackboardProtocol X Z → ℕ
  | .output _ => 1
  | .speak _ _ l r => l.leafCount + r.leafCount

theorem leafCount_pos (P : BlackboardProtocol X Z) : 0 < P.leafCount := by
  induction P with
  | output _ => exact Nat.zero_lt_one
  | speak _ _ _ _ ihl ihr => exact Nat.add_pos_left ihl _

/-- Index of the leaf reached on input `x`. -/
@[expose] def leaf : (P : BlackboardProtocol X Z) → (∀ ℓ, X ℓ) → Fin P.leafCount
  | .output _, _ => ⟨0, Nat.zero_lt_one⟩
  | .speak p send l r, x =>
      if send (x p) then
        ⟨l.leafCount + (r.leaf x).val, Nat.add_lt_add_left (r.leaf x).isLt _⟩
      else
        ⟨(l.leaf x).val, Nat.lt_of_lt_of_le (l.leaf x).isLt (Nat.le_add_right _ _)⟩

/-- Depth (number of bits sent) of leaf `τ : Fin P.leafCount`. -/
@[expose] def leafDepth : (P : BlackboardProtocol X Z) → Fin P.leafCount → ℕ
  | .output _, _ => 0
  | .speak _ _ l r, τ =>
      if h : τ.val < l.leafCount then
        l.leafDepth ⟨τ.val, h⟩ + 1
      else
        r.leafDepth ⟨τ.val - l.leafCount, by
          have hlt := τ.isLt
          simp only [leafCount] at hlt
          omega⟩ + 1

theorem leafDepth_leaf (P : BlackboardProtocol X Z) (x : ∀ ℓ, X ℓ) :
    P.leafDepth (P.leaf x) = P.commCost x := by
  induction P with
  | output z => rfl
  | speak p send l r ihl ihr =>
    by_cases hb : send (x p) = true
    · have hnot : ¬ (l.leafCount + (r.leaf x).val < l.leafCount) := by omega
      simp only [commCost, transcript, leaf, leafDepth, hb, ↓reduceIte, Bool.cond_true,
        List.length_cons, hnot, dite_false, Nat.add_sub_cancel_left]
      exact congrArg (· + 1) ihr
    · have hb' : send (x p) = false := Bool.eq_false_iff.mpr hb
      simp only [commCost, transcript, leaf, leafDepth, hb', Bool.false_eq_true, ↓reduceIte,
        Bool.cond_false, List.length_cons, (l.leaf x).isLt, dite_true]
      exact congrArg (· + 1) ihl

/-- Expected communication cost `E_{x ~ μ}[commCost P x]` of `P` under `μ`. -/
noncomputable def expectedCost [∀ ℓ, Fintype (X ℓ)] (P : BlackboardProtocol X Z)
    (μ : PMF (∀ ℓ, X ℓ)) : ℝ :=
  ∑ x : ∀ ℓ, X ℓ, (μ x).toReal * (P.commCost x : ℝ)

theorem expectedCost_eq [∀ ℓ, Fintype (X ℓ)] (P : BlackboardProtocol X Z) (μ : PMF (∀ ℓ, X ℓ)) :
    P.expectedCost μ = ∑ x : ∀ ℓ, X ℓ, (μ x).toReal * (P.commCost x : ℝ) := by rfl

theorem run_output (z : Z) (x : ∀ ℓ, X ℓ) :
    (BlackboardProtocol.output z).run x = z := by rfl

theorem run_speak (p : Fin k) (send : X p → Bool) (l r : BlackboardProtocol X Z) (x : ∀ ℓ, X ℓ) :
    (BlackboardProtocol.speak p send l r).run x =
      cond (send (x p)) (r.run x) (l.run x) := by rfl

theorem transcript_output (z : Z) (x : ∀ ℓ, X ℓ) :
    (BlackboardProtocol.output z).transcript x = [] := by rfl

theorem transcript_speak (p : Fin k) (send : X p → Bool) (l r : BlackboardProtocol X Z)
    (x : ∀ ℓ, X ℓ) :
    (BlackboardProtocol.speak p send l r).transcript x =
      send (x p) :: cond (send (x p)) (r.transcript x) (l.transcript x) := by rfl

theorem commCost_output (z : Z) (x : ∀ ℓ, X ℓ) :
    (BlackboardProtocol.output z).commCost x = 0 := by rfl

theorem commCost_speak (p : Fin k) (send : X p → Bool) (l r : BlackboardProtocol X Z)
    (x : ∀ ℓ, X ℓ) :
    (BlackboardProtocol.speak p send l r).commCost x =
      cond (send (x p)) (r.commCost x) (l.commCost x) + 1 := by
  cases h : send (x p) <;> simp [commCost, transcript, h]

theorem leafCount_output (z : Z) :
    (BlackboardProtocol.output z : BlackboardProtocol X Z).leafCount = 1 := by rfl

theorem leafCount_speak (p : Fin k) (send : X p → Bool) (l r : BlackboardProtocol X Z) :
    (BlackboardProtocol.speak p send l r).leafCount = l.leafCount + r.leafCount := by rfl

theorem leaf_output (z : Z) (x : ∀ ℓ, X ℓ) :
    (BlackboardProtocol.output z).leaf x = ⟨0, Nat.zero_lt_one⟩ := by rfl

theorem leaf_speak_true (p : Fin k) (send : X p → Bool) (l r : BlackboardProtocol X Z)
    (x : ∀ ℓ, X ℓ) (h : send (x p) = true) :
    (BlackboardProtocol.speak p send l r).leaf x =
      ⟨l.leafCount + (r.leaf x).val, Nat.add_lt_add_left (r.leaf x).isLt _⟩ := by
  simp [leaf, h]

theorem leaf_speak_false (p : Fin k) (send : X p → Bool) (l r : BlackboardProtocol X Z)
    (x : ∀ ℓ, X ℓ) (h : send (x p) = false) :
    (BlackboardProtocol.speak p send l r).leaf x =
      ⟨(l.leaf x).val, Nat.lt_of_lt_of_le (l.leaf x).isLt (Nat.le_add_right _ _)⟩ := by
  simp [leaf, h]

theorem leafDepth_output (z : Z)
    (τ : Fin (BlackboardProtocol.output z : BlackboardProtocol X Z).leafCount) :
    (BlackboardProtocol.output z : BlackboardProtocol X Z).leafDepth τ = 0 := by rfl

theorem leafDepth_speak_castAdd (p : Fin k) (send : X p → Bool) (l r : BlackboardProtocol X Z)
    (τ : Fin l.leafCount) :
    (BlackboardProtocol.speak p send l r).leafDepth (Fin.castAdd r.leafCount τ) =
      l.leafDepth τ + 1 := by
  simp [leafDepth, τ.isLt]

theorem leafDepth_speak_natAdd (p : Fin k) (send : X p → Bool) (l r : BlackboardProtocol X Z)
    (τ : Fin r.leafCount) :
    (BlackboardProtocol.speak p send l r).leafDepth (Fin.natAdd l.leafCount τ) =
      r.leafDepth τ + 1 := by
  have h : ¬ (l.leafCount + τ.val < l.leafCount) := by omega
  simp [leafDepth, h]

end BlackboardProtocol

/-! ### Weak output model (Section 3, lower bounds) -/

/-- A leaf output specification in the weak output model: each player `j` chooses an index set
`sets j ⊆ Fin n` (determined by the transcript) covering `Fin n`, and outputs a bit
`outputVal j (X j) i` for each `i ∈ sets j` as a function of player `j`'s input `X j`. -/
@[ext] structure WeakOutputSpec (n k : ℕ) where
  /-- Index set `I_j` assigned to player `j`. -/
  sets : Fin k → Finset (Fin n)
  /-- Every coordinate `i ∈ [n]` is output by at least one player. -/
  covers : ∀ i : Fin n, ∃ j : Fin k, i ∈ sets j
  /-- Bit value output by player `j` for coordinate `i`, depending only on `X^j`. -/
  outputVal : (j : Fin k) → (Fin n → Bool) → Fin n → Bool

/-- In the weak output model, a leaf specification is correct on input `X` iff every player `j`
assigned coordinate `i` outputs the true intersection bit `S_i(X)` (disagreement is an error). -/
@[expose] def WeakOutputSpec.Correct {n k : ℕ} (spec : WeakOutputSpec n k) (X : Input n k) :
    Prop :=
  ∀ j : Fin k, ∀ i ∈ spec.sets j, spec.outputVal j (X j) i = intersectionBit X i

instance {n k : ℕ} (spec : WeakOutputSpec n k) (X : Input n k) :
    Decidable (spec.Correct X) := by
  unfold WeakOutputSpec.Correct
  infer_instance

/-- A deterministic shared-blackboard protocol in the weak output model for `INT_{n,k}`. -/
abbrev WeakBlackboardProtocol (n k : ℕ) : Type :=
  BlackboardProtocol (fun _ : Fin k ↦ Fin n → Bool) (WeakOutputSpec n k)

/-- Event that a weak-output blackboard protocol correctly computes the entire intersection. -/
@[expose] def WeakBlackboardProtocol.CorrectEvent {n k : ℕ} (P : WeakBlackboardProtocol n k) :
    Set (Input n k) :=
  {X | (P.run X).Correct X}

/-- Error probability `Pr_{X ~ μ}[¬ Correct(X)]` of a weak-output blackboard protocol under `μ`. -/
noncomputable def WeakBlackboardProtocol.errorProb {n k : ℕ} (P : WeakBlackboardProtocol n k)
    (μ : PMF (Input n k)) : ℝ :=
  (μ.toOuterMeasure (P.CorrectEvent)ᶜ).toReal

theorem WeakBlackboardProtocol.errorProb_eq {n k : ℕ} (P : WeakBlackboardProtocol n k)
    (μ : PMF (Input n k)) :
    P.errorProb μ = (μ.toOuterMeasure (P.CorrectEvent)ᶜ).toReal := by rfl

/-! ### Coordinator model (Section 3, upper bounds) -/

/-- A deterministic multi-round protocol in the coordinator model with private channels over
prefix-free bitstrings. At each round, each player `ℓ` computes an upstream bitstring strictly
from `(X ℓ, view ℓ)` (where `view ℓ : List (List Bool)` is the sequence of downstream messages
received by player `ℓ` on their private channel), forming a prefix-free set of codewords for
fixed `view ℓ`; the coordinator sees all upstream bitstrings `u : Fin k → List Bool`, replies to
each player `ℓ` with a prefix-free downstream bitstring `coordDown u ℓ`, and continues. -/
inductive CoordinatorProtocol {k : ℕ} (X : Fin k → Type*) (Z : Type*) where
  | halt (z : Z)
  | round
      (sendUp : ∀ ℓ, X ℓ → List (List Bool) → List Bool)
      (hUp : ∀ ℓ v x₁ x₂, sendUp ℓ x₁ v <+: sendUp ℓ x₂ v → sendUp ℓ x₁ v = sendUp ℓ x₂ v)
      (coordDown : (Fin k → List Bool) → (Fin k → List Bool))
      (hDown : ∀ ℓ u₁ u₂, coordDown u₁ ℓ <+: coordDown u₂ ℓ → coordDown u₁ ℓ = coordDown u₂ ℓ)
      (next : (Fin k → List Bool) → CoordinatorProtocol X Z)

namespace CoordinatorProtocol

variable {k : ℕ} {X : Fin k → Type*} {Z : Type*}

/-- Output produced by a coordinator protocol on input `x` and current private player views `v`. -/
@[expose] def run : CoordinatorProtocol X Z → (∀ ℓ, X ℓ) → (Fin k → List (List Bool)) → Z
  | .halt z, _, _ => z
  | .round sendUp _ coordDown _ next, x, v =>
      let u := fun ℓ ↦ sendUp ℓ (x ℓ) (v ℓ)
      let d := coordDown u
      (next u).run x (fun ℓ ↦ v ℓ ++ [d ℓ])

/-- Total number of bits communicated (both upstream and downstream across all private channels)
on input `x` from views `v`. -/
@[expose] def commCost : CoordinatorProtocol X Z → (∀ ℓ, X ℓ) → (Fin k → List (List Bool)) → ℕ
  | .halt _, _, _ => 0
  | .round sendUp _ coordDown _ next, x, v =>
      let u := fun ℓ ↦ sendUp ℓ (x ℓ) (v ℓ)
      let d := coordDown u
      (∑ ℓ : Fin k, (u ℓ).length) + (∑ ℓ : Fin k, (d ℓ).length) +
        (next u).commCost x (fun ℓ ↦ v ℓ ++ [d ℓ])

/-- Number of communication rounds executed on input `x` from views `v`. -/
@[expose] def roundsOn : CoordinatorProtocol X Z → (∀ ℓ, X ℓ) → (Fin k → List (List Bool)) → ℕ
  | .halt _, _, _ => 0
  | .round sendUp _ coordDown _ next, x, v =>
      let u := fun ℓ ↦ sendUp ℓ (x ℓ) (v ℓ)
      let d := coordDown u
      1 + (next u).roundsOn x (fun ℓ ↦ v ℓ ++ [d ℓ])

/-- Execute a coordinator protocol from empty initial views. -/
@[expose] def eval (P : CoordinatorProtocol X Z) (x : ∀ ℓ, X ℓ) : Z :=
  P.run x (fun _ ↦ [])

/-- Total bits communicated by a coordinator protocol from empty initial views. -/
@[expose] def totalCost (P : CoordinatorProtocol X Z) (x : ∀ ℓ, X ℓ) : ℕ :=
  P.commCost x (fun _ ↦ [])

/-- Number of rounds executed by a coordinator protocol from empty initial views. -/
@[expose] def totalRounds (P : CoordinatorProtocol X Z) (x : ∀ ℓ, X ℓ) : ℕ :=
  P.roundsOn x (fun _ ↦ [])

/-- Expected communication cost of a coordinator protocol under distribution `μ`. -/
noncomputable def expectedCost [∀ ℓ, Fintype (X ℓ)] (P : CoordinatorProtocol X Z)
    (μ : PMF (∀ ℓ, X ℓ)) : ℝ :=
  ∑ x : ∀ ℓ, X ℓ, (μ x).toReal * (P.totalCost x : ℝ)

theorem expectedCost_eq [∀ ℓ, Fintype (X ℓ)] (P : CoordinatorProtocol X Z) (μ : PMF (∀ ℓ, X ℓ)) :
    P.expectedCost μ = ∑ x : ∀ ℓ, X ℓ, (μ x).toReal * (P.totalCost x : ℝ) := by rfl

/-- A coordinator protocol is zero-error for `f` if it outputs `f x` on every input `x`. -/
@[expose] def IsZeroError (P : CoordinatorProtocol X Z) (f : (∀ ℓ, X ℓ) → Z) : Prop :=
  ∀ x, P.eval x = f x

/-- A coordinator protocol has worst-case round bound `R` if `totalRounds P x ≤ R` for all `x`. -/
@[expose] def HasRoundBound (P : CoordinatorProtocol X Z) (R : ℕ) : Prop :=
  ∀ x, P.totalRounds x ≤ R

theorem run_halt (z : Z) (x : ∀ ℓ, X ℓ) (v : Fin k → List (List Bool)) :
    (CoordinatorProtocol.halt z).run x v = z := by rfl

theorem run_round
    (sendUp : ∀ ℓ, X ℓ → List (List Bool) → List Bool)
    (hUp : ∀ ℓ v x₁ x₂, sendUp ℓ x₁ v <+: sendUp ℓ x₂ v → sendUp ℓ x₁ v = sendUp ℓ x₂ v)
    (coordDown : (Fin k → List Bool) → (Fin k → List Bool))
    (hDown : ∀ ℓ u₁ u₂, coordDown u₁ ℓ <+: coordDown u₂ ℓ → coordDown u₁ ℓ = coordDown u₂ ℓ)
    (next : (Fin k → List Bool) → CoordinatorProtocol X Z)
    (x : ∀ ℓ, X ℓ) (v : Fin k → List (List Bool)) :
    (CoordinatorProtocol.round sendUp hUp coordDown hDown next).run x v =
      (next (fun ℓ ↦ sendUp ℓ (x ℓ) (v ℓ))).run x
        (fun ℓ ↦ v ℓ ++ [coordDown (fun ℓ ↦ sendUp ℓ (x ℓ) (v ℓ)) ℓ]) := by rfl

theorem commCost_halt (z : Z) (x : ∀ ℓ, X ℓ) (v : Fin k → List (List Bool)) :
    (CoordinatorProtocol.halt z).commCost x v = 0 := by rfl

theorem commCost_round
    (sendUp : ∀ ℓ, X ℓ → List (List Bool) → List Bool)
    (hUp : ∀ ℓ v x₁ x₂, sendUp ℓ x₁ v <+: sendUp ℓ x₂ v → sendUp ℓ x₁ v = sendUp ℓ x₂ v)
    (coordDown : (Fin k → List Bool) → (Fin k → List Bool))
    (hDown : ∀ ℓ u₁ u₂, coordDown u₁ ℓ <+: coordDown u₂ ℓ → coordDown u₁ ℓ = coordDown u₂ ℓ)
    (next : (Fin k → List Bool) → CoordinatorProtocol X Z)
    (x : ∀ ℓ, X ℓ) (v : Fin k → List (List Bool)) :
    (CoordinatorProtocol.round sendUp hUp coordDown hDown next).commCost x v =
      (∑ ℓ : Fin k, (sendUp ℓ (x ℓ) (v ℓ)).length) +
        (∑ ℓ : Fin k, (coordDown (fun ℓ ↦ sendUp ℓ (x ℓ) (v ℓ)) ℓ).length) +
        (next (fun ℓ ↦ sendUp ℓ (x ℓ) (v ℓ))).commCost x
          (fun ℓ ↦ v ℓ ++ [coordDown (fun ℓ ↦ sendUp ℓ (x ℓ) (v ℓ)) ℓ]) := by rfl

theorem roundsOn_halt (z : Z) (x : ∀ ℓ, X ℓ) (v : Fin k → List (List Bool)) :
    (CoordinatorProtocol.halt z).roundsOn x v = 0 := by rfl

theorem roundsOn_round
    (sendUp : ∀ ℓ, X ℓ → List (List Bool) → List Bool)
    (hUp : ∀ ℓ v x₁ x₂, sendUp ℓ x₁ v <+: sendUp ℓ x₂ v → sendUp ℓ x₁ v = sendUp ℓ x₂ v)
    (coordDown : (Fin k → List Bool) → (Fin k → List Bool))
    (hDown : ∀ ℓ u₁ u₂, coordDown u₁ ℓ <+: coordDown u₂ ℓ → coordDown u₁ ℓ = coordDown u₂ ℓ)
    (next : (Fin k → List Bool) → CoordinatorProtocol X Z)
    (x : ∀ ℓ, X ℓ) (v : Fin k → List (List Bool)) :
    (CoordinatorProtocol.round sendUp hUp coordDown hDown next).roundsOn x v =
      1 + (next (fun ℓ ↦ sendUp ℓ (x ℓ) (v ℓ))).roundsOn x
        (fun ℓ ↦ v ℓ ++ [coordDown (fun ℓ ↦ sendUp ℓ (x ℓ) (v ℓ)) ℓ]) := by rfl

theorem eval_eq_run (P : CoordinatorProtocol X Z) (x : ∀ ℓ, X ℓ) :
    P.eval x = P.run x (fun _ ↦ []) := by rfl

theorem totalCost_eq_commCost (P : CoordinatorProtocol X Z) (x : ∀ ℓ, X ℓ) :
    P.totalCost x = P.commCost x (fun _ ↦ []) := by rfl

theorem totalRounds_eq_roundsOn (P : CoordinatorProtocol X Z) (x : ∀ ℓ, X ℓ) :
    P.totalRounds x = P.roundsOn x (fun _ ↦ []) := by rfl

end CoordinatorProtocol

/-! ### Randomized multiparty protocols (Section 5, Observation 17) -/

/-- A randomized `k`-player shared-blackboard protocol modeled as a finite probability distribution
over deterministic shared-blackboard protocols. -/
structure RandomizedBlackboardProtocol (n k : ℕ) (Z : Type*) where
  /-- Type of random coin strings. -/
  Seed : Type
  /-- Finiteness of the random seed space. -/
  [instFintype : Fintype Seed]
  /-- Distribution over random seeds. -/
  seedDist : PMF Seed
  /-- Deterministic protocol selected for each seed. -/
  proto : Seed → BlackboardProtocol (fun _ : Fin k ↦ Fin n → Bool) Z

namespace RandomizedBlackboardProtocol

variable {n k : ℕ} {Z : Type*}

/-- Success probability of `P` on a fixed input `X` for computing `f`. -/
noncomputable def successProbOn (P : RandomizedBlackboardProtocol n k Z)
    (f : Input n k → Z) (X : Input n k) : ℝ :=
  (P.seedDist.toOuterMeasure {r | (P.proto r).run X = f X}).toReal

/-- Success probability of `P` under an input distribution `μ` (jointly over `X ~ μ` and seeds). -/
noncomputable def successProb (P : RandomizedBlackboardProtocol n k Z)
    (f : Input n k → Z) (μ : PMF (Input n k)) : ℝ :=
  ∑ X : Input n k, (μ X).toReal * P.successProbOn f X

theorem successProb_eq (P : RandomizedBlackboardProtocol n k Z) (f : Input n k → Z)
    (μ : PMF (Input n k)) :
    P.successProb f μ = ∑ X : Input n k, (μ X).toReal * P.successProbOn f X := by rfl

/-- Expected communication cost of `P` on a fixed input `X`. -/
noncomputable def expectedCostOn (P : RandomizedBlackboardProtocol n k Z)
    (X : Input n k) : ℝ :=
  let _ : Fintype P.Seed := P.instFintype
  ∑ r : P.Seed, (P.seedDist r).toReal * ((P.proto r).commCost X : ℝ)

/-- Expected communication cost of `P` under an input distribution `μ`. -/
noncomputable def expectedCost (P : RandomizedBlackboardProtocol n k Z)
    (μ : PMF (Input n k)) : ℝ :=
  ∑ X : Input n k, (μ X).toReal * P.expectedCostOn X

theorem expectedCost_eq (P : RandomizedBlackboardProtocol n k Z) (μ : PMF (Input n k)) :
    P.expectedCost μ = ∑ X : Input n k, (μ X).toReal * P.expectedCostOn X := by rfl

/-- Worst-case expected communication cost `max_X E_r[cost(P(r), X)]` of `P`. -/
noncomputable def worstCaseExpectedCost (P : RandomizedBlackboardProtocol n k Z) : ℝ :=
  ⨆ X : Input n k, P.expectedCostOn X

theorem worstCaseExpectedCost_eq (P : RandomizedBlackboardProtocol n k Z) :
    P.worstCaseExpectedCost = ⨆ X : Input n k, P.expectedCostOn X := by rfl

/-- `P` computes `f` with worst-case error probability at most `ε` on every input `X`. -/
@[expose] def ComputesWithWorstCaseError (P : RandomizedBlackboardProtocol n k Z)
    (f : Input n k → Z) (ε : ℝ) : Prop :=
  ∀ X : Input n k, 1 - ε ≤ P.successProbOn f X

end RandomizedBlackboardProtocol

end Papers.lipics_icalp_2023_95
