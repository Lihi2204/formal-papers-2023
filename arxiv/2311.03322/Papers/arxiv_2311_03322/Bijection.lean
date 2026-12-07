module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Shakov, "Infinite Primes From Integer
   Partitions", arXiv:2311.03322 (v3), https://arxiv.org/abs/2311.03322. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Nth
public import Papers.arxiv_2311_03322.PartitionBound

import Mathlib.Data.Nat.Prime.Nth

/-!
# Bijection Between Positive Integers and Ferrers Diagrams

This module completes Section 1 and Section 2 of Anton Shakov's *Infinite Primes From Integer
Partitions* (`arXiv:2311.03322v3`), constructing the 1-indexed prime enumeration `nthPrime` and
the full bijection $\mathcal{F} : \mathbf{N} \simeq \mathrm{YoungDiagram}$ (`ferrersEquiv`) using
`Papers.arxiv_2311_03322.infinite_primes` (proved non-circularly in
`Papers.arxiv_2311_03322.PartitionBound`), together with prime-power formulas and explicit
verifications for $n \le 10$ and the partitions of $3$.

## Main declarations

- `Papers.arxiv_2311_03322.nthPrime`: 1-indexed enumeration $p_1 = 2, p_2 = 3, p_3 = 5, \dots$ of
  prime numbers, proved prime and strictly monotone via `infinite_primes`.
- `Papers.arxiv_2311_03322.ferrersInv`, `Papers.arxiv_2311_03322.ferrersEquiv`: the inverse map
  and bundled bijection $\mathcal{F} : \mathbf{N} \simeq \mathrm{YoungDiagram}$.
- `Papers.arxiv_2311_03322.ferrers_two_pow`, `Papers.arxiv_2311_03322.ferrers_nthPrime`,
  `Papers.arxiv_2311_03322.ferrers_prime_pow`: prime-power, vertical $k \times 1$, and horizontal
  $1 \times k$ diagram formulas.
- `Papers.arxiv_2311_03322.rowLens_ferrers_one` through
  `Papers.arxiv_2311_03322.rowLens_ferrers_ten`: explicit verification of the Ferrers diagrams
  for $n \le 10$ and the three partitions of $3$.

## Source correspondence

- `main.tex`, Section 1 (Introduction): `partitions_of_three_distinct`.
- `main.tex`, Section 2 (Eq. (1), Table 1, Remark 1): `nthPrime`, `ferrersInv`, `ferrersEquiv`,
  `ferrers_two_pow`, `ferrers_nthPrime`, `ferrers_prime_pow`, and `rowLens_ferrers_one` through
  `rowLens_ferrers_ten`.
-/

public section

namespace Papers.arxiv_2311_03322

/-! ### 1-Indexed Prime Enumeration -/

/-- The `k`-th prime number, 1-indexed so that `nthPrime 1 = 2`, `nthPrime 2 = 3`,
`nthPrime 3 = 5`, etc. -/
noncomputable def nthPrime (k : ℕ+) : ℕ :=
  Nat.nth Nat.Prime (k - 1)

/-- Definition of `nthPrime` in terms of `Nat.nth Nat.Prime`. -/
theorem nthPrime_def (k : ℕ+) : nthPrime k = Nat.nth Nat.Prime (k - 1) := by
  rfl

/-- For every `k : ℕ+`, `nthPrime k` is prime (proved from `infinite_primes`). -/
theorem prime_nthPrime (k : ℕ+) : (nthPrime k).Prime :=
  Nat.nth_mem_of_infinite infinite_primes (k - 1)

/-- Every `nthPrime k` is at least `2`. -/
theorem two_le_nthPrime (k : ℕ+) : 2 ≤ nthPrime k :=
  (prime_nthPrime k).two_le

/-- Every `nthPrime k` is positive. -/
theorem pos_nthPrime (k : ℕ+) : 0 < nthPrime k :=
  (prime_nthPrime k).pos

/-- The 1-indexed prime sequence `nthPrime` is strictly increasing. -/
theorem nthPrime_strictMono : StrictMono nthPrime := by
  intro a b hab
  have hsub : (a : ℕ) - 1 < (b : ℕ) - 1 := by
    have ha := a.pos
    have hb : (a : ℕ) < (b : ℕ) := hab
    omega
  exact Nat.nth_strictMono infinite_primes hsub

/-- The 1-indexed prime sequence `nthPrime` is injective. -/
theorem nthPrime_injective : Function.Injective nthPrime :=
  nthPrime_strictMono.injective

/-- The first prime is `2`. -/
@[simp]
theorem nthPrime_one : nthPrime 1 = 2 := by
  simp [nthPrime_def]

/-- The second prime is `3`. -/
@[simp]
theorem nthPrime_two : nthPrime 2 = 3 := by
  simp [nthPrime_def]

/-- The third prime is `5`. -/
@[simp]
theorem nthPrime_three : nthPrime 3 = 5 := by
  simp [nthPrime_def]

/-- The fourth prime is `7`. -/
@[simp]
theorem nthPrime_four : nthPrime 4 = 7 := by
  simp [nthPrime_def]

/-- `primeIndex` is left inverse to `nthPrime`. -/
@[simp]
theorem primeIndex_nthPrime (k : ℕ+) : primeIndex (nthPrime k) = k := by
  apply PNat.eq
  have hk := k.pos
  have hcnt : Nat.count Nat.Prime (Nat.nth Nat.Prime (k - 1)) = (k : ℕ) - 1 :=
    Nat.count_nth_of_infinite infinite_primes (k - 1)
  rw [primeIndex_def, nthPrime_def]
  change Nat.count Nat.Prime (Nat.nth Nat.Prime (k - 1)) + 1 = (k : ℕ)
  omega

/-- `nthPrime` is left inverse to `primeIndex` on primes. -/
@[simp]
theorem nthPrime_primeIndex {p : ℕ} (hp : p.Prime) : nthPrime (primeIndex p) = p := by
  rw [nthPrime_def, primeIndex_def]
  change Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1 - 1) = p
  rw [Nat.add_sub_cancel]
  exact Nat.nth_count hp

/-- The prime counting function at `nthPrime k` equals `k`. -/
@[simp]
theorem primeCounting_nthPrime (k : ℕ+) : Nat.primeCounting (nthPrime k) = (k : ℕ) := by
  have hk := k.pos
  have hcnt : Nat.count Nat.Prime (nthPrime k) = (k : ℕ) - 1 := by
    rw [nthPrime_def]
    exact Nat.count_nth_of_infinite infinite_primes (k - 1)
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_succ, ite_eq_left (prime_nthPrime k), hcnt]
  omega

/-! ### Inverse Map and Bijection $\mathcal{F} : \mathbf{N} \simeq \mathrm{YoungDiagram}$ -/

private theorem list_prod_pos : ∀ l : List ℕ, (∀ x ∈ l, 0 < x) → 0 < l.prod
  | [], _ => Nat.one_pos
  | x :: xs, h => Nat.mul_pos (h x List.mem_cons_self)
      (list_prod_pos xs fun y hy ↦ h y (List.mem_cons_of_mem x hy))

/-- Positivity of the product of primes indexed by the row lengths of a Ferrers diagram. -/
theorem ferrersInv_pos (μ : YoungDiagram) :
    0 < (μ.rowLens.map fun k ↦ Nat.nth Nat.Prime (k - 1)).prod := by
  refine list_prod_pos _ fun p hp ↦ ?_
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hp
  exact (Nat.nth_mem_of_infinite infinite_primes (k - 1)).pos

/-- The inverse map $\mathcal{F}^{-1} : \mathrm{YoungDiagram} \to \mathbf{N}$ sending a Ferrers
diagram with positive row lengths $\alpha_1 \ge \dots \ge \alpha_r$ to $\prod_{i=1}^r p_{\alpha_i}$.
-/
noncomputable def ferrersInv (μ : YoungDiagram) : ℕ+ :=
  ⟨(μ.rowLens.map fun k ↦ Nat.nth Nat.Prime (k - 1)).prod, ferrersInv_pos μ⟩

/-- Value of `ferrersInv μ` as a natural number. -/
theorem coe_ferrersInv (μ : YoungDiagram) :
    (ferrersInv μ : ℕ) = (μ.rowLens.map fun k ↦ Nat.nth Nat.Prime (k - 1)).prod := by
  rfl

/-- `ferrersInv` is left inverse to `ferrers`. -/
@[simp]
theorem ferrersInv_ferrers (n : ℕ+) : ferrersInv (ferrers n) = n := by
  apply PNat.eq
  rw [coe_ferrersInv, rowLens_ferrers, List.map_map]
  have hcongr :
      List.map ((fun k ↦ Nat.nth Nat.Prime (k - 1)) ∘ fun p ↦ (primeIndex p : ℕ))
        (n : ℕ).primeFactorsList.reverse =
      List.map id (n : ℕ).primeFactorsList.reverse := by
    refine List.map_congr_left fun p hp ↦ ?_
    rw [List.mem_reverse] at hp
    have h := nthPrime_primeIndex (Nat.prime_of_mem_primeFactorsList hp)
    rw [nthPrime_def] at h
    simpa [Function.comp_apply] using h
  rw [hcongr, List.map_id, List.prod_reverse]
  exact Nat.prod_primeFactorsList n.ne_zero

/-- `ferrers` is left inverse to `ferrersInv`. -/
@[simp]
theorem ferrers_ferrersInv (μ : YoungDiagram) : ferrers (ferrersInv μ) = μ := by
  let L := (μ.rowLens.map fun k ↦ Nat.nth Nat.Prime (k - 1)).reverse
  have hprimes : ∀ p ∈ L, p.Prime := by
    intro p hp
    rw [List.mem_reverse, List.mem_map] at hp
    obtain ⟨k, _, rfl⟩ := hp
    exact Nat.nth_mem_of_infinite infinite_primes (k - 1)
  have hsortedL : L.Pairwise (· ≤ ·) := by
    rw [List.pairwise_reverse]
    refine List.pairwise_map.mpr (μ.rowLens_sorted.pairwise.imp_of_mem fun {a b} _ hb hab ↦ ?_)
    have hbpos : 0 < b := μ.pos_of_mem_rowLens b hb
    rcases eq_or_lt_of_le (show b ≤ a from hab) with rfl | hlt
    · exact le_rfl
    · have hsub : b - 1 < a - 1 := by omega
      exact (Nat.nth_strictMono infinite_primes hsub).le
  have hperm : L.Perm (ferrersInv μ : ℕ).primeFactorsList :=
    Nat.primeFactorsList_unique (by simp [L, coe_ferrersInv]) hprimes
  have hpf : (ferrersInv μ : ℕ).primeFactorsList = L :=
    (hperm.eq_of_pairwise' hsortedL (Nat.primeFactorsList_sorted _).pairwise).symm
  have hrow : ((ferrersInv μ : ℕ).primeFactorsList.reverse.map fun p ↦ (primeIndex p : ℕ)) =
      μ.rowLens := by
    rw [hpf]
    simp only [L, List.reverse_reverse, List.map_map]
    conv_rhs => rw [← List.map_id μ.rowLens]
    refine List.map_congr_left fun k hk ↦ ?_
    have hkpos : 0 < k := μ.pos_of_mem_rowLens k hk
    have hprime : (Nat.nth Nat.Prime (k - 1)).Prime :=
      Nat.nth_mem_of_infinite infinite_primes (k - 1)
    have hidx : nthPrime (primeIndex (Nat.nth Nat.Prime (k - 1))) = Nat.nth Nat.Prime (k - 1) :=
      nthPrime_primeIndex hprime
    rw [nthPrime_def] at hidx
    have heq : (primeIndex (Nat.nth Nat.Prime (k - 1)) : ℕ) - 1 = k - 1 :=
      (Nat.nth_injective infinite_primes) hidx
    have hpos' : 0 < (primeIndex (Nat.nth Nat.Prime (k - 1)) : ℕ) := (primeIndex _).pos
    dsimp only [Function.comp_apply, id_eq]
    omega
  have hrow' : (ferrers (ferrersInv μ)).rowLens = μ.rowLens := by
    rw [rowLens_ferrers, hrow]
  exact le_antisymm
    (le_iff_rowLens.mpr ⟨(congrArg List.length hrow').le, fun i hi ↦ by simp [hrow']⟩)
    (le_iff_rowLens.mpr ⟨(congrArg List.length hrow'.symm).le, fun i hi ↦ by simp [hrow']⟩)

/-- The bundled equivalence $\mathcal{F} : \mathbf{N} \xrightarrow{\sim} \mathrm{YoungDiagram}$
between positive integers and Ferrers diagrams. -/
noncomputable def ferrersEquiv : ℕ+ ≃ YoungDiagram where
  toFun := ferrers
  invFun := ferrersInv
  left_inv := ferrersInv_ferrers
  right_inv := ferrers_ferrersInv

/-- Evaluation of `ferrersEquiv`. -/
@[simp]
theorem ferrersEquiv_apply (n : ℕ+) : ferrersEquiv n = ferrers n := by
  rfl

/-- Evaluation of `ferrersEquiv.symm`. -/
@[simp]
theorem ferrersEquiv_symm_apply (μ : YoungDiagram) : ferrersEquiv.symm μ = ferrersInv μ := by
  rfl

/-! ### Prime Powers, Remark 1, and Examples ($n \le 10$ and Partitions of $3$) -/

/-- $\mathcal{F}^{-1}(\emptyset) = 1$. -/
@[simp]
theorem ferrersInv_bot : ferrersInv ⊥ = 1 := by
  apply PNat.eq
  rw [coe_ferrersInv, rowLens_bot]
  rfl

/-- For every prime $p_k$ and exponent $e \ge 0$, $\mathcal{F}(p_k^e)$ is the $e \times k$
rectangular Ferrers diagram. -/
theorem ferrers_prime_pow (k : ℕ+) (e : ℕ) :
    ferrers (⟨nthPrime k ^ e, pow_pos (pos_nthPrime k) e⟩ : ℕ+) = rectangle e k := by
  apply ferrersEquiv.symm.injective
  apply PNat.eq
  have hrl : (rectangle e k).rowLens = List.replicate e (k : ℕ) := by
    refine List.ext_getElem ?_ fun i hi1 hi2 ↦ ?_
    · rw [YoungDiagram.length_rowLens, ← height_def, height_rectangle_of_pos e k.pos,
        List.length_replicate]
    · rw [YoungDiagram.get_rowLens, rowLen_rectangle, List.getElem_replicate]
      rw [List.length_replicate] at hi2
      rw [ite_eq_left hi2]
  have hleft : ferrersInv (ferrers (⟨nthPrime k ^ e, pow_pos (pos_nthPrime k) e⟩ : ℕ+)) =
      (⟨nthPrime k ^ e, pow_pos (pos_nthPrime k) e⟩ : ℕ+) :=
    ferrersInv_ferrers _
  rw [ferrersEquiv_symm_apply, hleft, ferrersEquiv_symm_apply, coe_ferrersInv,
    PNat.mk_coe, hrl, List.map_replicate, List.prod_replicate, nthPrime_def]

/-- Remark 1 (part 1): $\mathcal{F}(2^k)$ is a vertical $k \times 1$ Ferrers diagram. -/
theorem ferrers_two_pow (k : ℕ) :
    ferrers (⟨2 ^ k, pow_pos (by decide) k⟩ : ℕ+) = rectangle k 1 := by
  simpa using ferrers_prime_pow 1 k

/-- Remark 1 (part 2): $\mathcal{F}(p_k)$ is a horizontal $1 \times k$ Ferrers diagram. -/
theorem ferrers_nthPrime (k : ℕ+) :
    ferrers (⟨nthPrime k, pos_nthPrime k⟩ : ℕ+) = rectangle 1 k := by
  simpa using ferrers_prime_pow k 1

private theorem rowLens_ferrers_eq_of_ferrersInv (n : ℕ+) (w : List ℕ) (hw : w.SortedGE)
    (hpos : ∀ x ∈ w, 0 < x) (hinv : ferrersInv (YoungDiagram.ofRowLens w hw) = n) :
    (ferrers n).rowLens = w := by
  have hferr : ferrers n = YoungDiagram.ofRowLens w hw := by
    rw [← hinv, ferrers_ferrersInv]
  rw [hferr]
  exact YoungDiagram.rowLens_ofRowLens_eq_self hpos

/-- Table 1 ($n = 1$): $\mathcal{F}(1)$ has row lengths `[]`. -/
theorem rowLens_ferrers_one : (ferrers 1).rowLens = [] := by
  simp

/-- Table 1 ($n = 2 = p_1$): $\mathcal{F}(2)$ has row lengths `[1]`. -/
theorem rowLens_ferrers_two : (ferrers 2).rowLens = [1] :=
  rowLens_ferrers_eq_of_ferrersInv 2 [1] (List.Pairwise.sortedGE (by decide)) (by decide) (by
    apply PNat.eq
    rw [coe_ferrersInv, YoungDiagram.rowLens_ofRowLens_eq_self (by decide)]
    simp)

/-- Table 1 ($n = 3 = p_2$): $\mathcal{F}(3)$ has row lengths `[2]`. -/
theorem rowLens_ferrers_three : (ferrers 3).rowLens = [2] :=
  rowLens_ferrers_eq_of_ferrersInv 3 [2] (List.Pairwise.sortedGE (by decide)) (by decide) (by
    apply PNat.eq
    rw [coe_ferrersInv, YoungDiagram.rowLens_ofRowLens_eq_self (by decide)]
    simp)

/-- Table 1 ($n = 4 = p_1^2$): $\mathcal{F}(4)$ has row lengths `[1, 1]`. -/
theorem rowLens_ferrers_four : (ferrers 4).rowLens = [1, 1] :=
  rowLens_ferrers_eq_of_ferrersInv 4 [1, 1] (List.Pairwise.sortedGE (by decide)) (by decide) (by
    apply PNat.eq
    rw [coe_ferrersInv, YoungDiagram.rowLens_ofRowLens_eq_self (by decide)]
    simp)

/-- Table 1 ($n = 5 = p_3$): $\mathcal{F}(5)$ has row lengths `[3]`. -/
theorem rowLens_ferrers_five : (ferrers 5).rowLens = [3] :=
  rowLens_ferrers_eq_of_ferrersInv 5 [3] (List.Pairwise.sortedGE (by decide)) (by decide) (by
    apply PNat.eq
    rw [coe_ferrersInv, YoungDiagram.rowLens_ofRowLens_eq_self (by decide)]
    simp)

/-- Table 1 ($n = 6 = p_1 p_2$): $\mathcal{F}(6)$ has row lengths `[2, 1]`. -/
theorem rowLens_ferrers_six : (ferrers 6).rowLens = [2, 1] :=
  rowLens_ferrers_eq_of_ferrersInv 6 [2, 1] (List.Pairwise.sortedGE (by decide)) (by decide) (by
    apply PNat.eq
    rw [coe_ferrersInv, YoungDiagram.rowLens_ofRowLens_eq_self (by decide)]
    simp)

/-- Table 1 ($n = 7 = p_4$): $\mathcal{F}(7)$ has row lengths `[4]`. -/
theorem rowLens_ferrers_seven : (ferrers 7).rowLens = [4] :=
  rowLens_ferrers_eq_of_ferrersInv 7 [4] (List.Pairwise.sortedGE (by decide)) (by decide) (by
    apply PNat.eq
    rw [coe_ferrersInv, YoungDiagram.rowLens_ofRowLens_eq_self (by decide)]
    simp)

/-- Table 1 ($n = 8 = p_1^3$): $\mathcal{F}(8)$ has row lengths `[1, 1, 1]`. -/
theorem rowLens_ferrers_eight : (ferrers 8).rowLens = [1, 1, 1] :=
  rowLens_ferrers_eq_of_ferrersInv 8 [1, 1, 1] (List.Pairwise.sortedGE (by decide)) (by decide) (by
    apply PNat.eq
    rw [coe_ferrersInv, YoungDiagram.rowLens_ofRowLens_eq_self (by decide)]
    simp)

/-- Table 1 ($n = 9 = p_2^2$): $\mathcal{F}(9)$ has row lengths `[2, 2]`. -/
theorem rowLens_ferrers_nine : (ferrers 9).rowLens = [2, 2] :=
  rowLens_ferrers_eq_of_ferrersInv 9 [2, 2] (List.Pairwise.sortedGE (by decide)) (by decide) (by
    apply PNat.eq
    rw [coe_ferrersInv, YoungDiagram.rowLens_ofRowLens_eq_self (by decide)]
    simp)

/-- Table 1 ($n = 10 = p_1 p_3$): $\mathcal{F}(10)$ has row lengths `[3, 1]`. -/
theorem rowLens_ferrers_ten : (ferrers 10).rowLens = [3, 1] :=
  rowLens_ferrers_eq_of_ferrersInv 10 [3, 1] (List.Pairwise.sortedGE (by decide)) (by decide) (by
    apply PNat.eq
    rw [coe_ferrersInv, YoungDiagram.rowLens_ofRowLens_eq_self (by decide)]
    simp)

/-- Section 1 introductory example: the three partitions `1 + 1 + 1`, `1 + 2`, and `3` of `3`
give three pairwise distinct Ferrers diagrams of size `3` (corresponding to `8`, `6`, and `5`). -/
theorem partitions_of_three_distinct :
    (ferrers 8).card = 3 ∧ (ferrers 6).card = 3 ∧ (ferrers 5).card = 3 ∧
      ferrers 8 ≠ ferrers 6 ∧ ferrers 8 ≠ ferrers 5 ∧ ferrers 6 ≠ ferrers 5 := by
  have hc8 : (ferrers 8).card = 3 := by
    rw [← (ferrers 8).sum_rowLens_eq_card, rowLens_ferrers_eight]; decide
  have hc6 : (ferrers 6).card = 3 := by
    rw [← (ferrers 6).sum_rowLens_eq_card, rowLens_ferrers_six]; decide
  have hc5 : (ferrers 5).card = 3 := by
    rw [← (ferrers 5).sum_rowLens_eq_card, rowLens_ferrers_five]; decide
  refine ⟨hc8, hc6, hc5, ?_, ?_, ?_⟩
  · intro h
    have := congrArg (fun n : ℕ+ ↦ (n : ℕ)) (ferrers_injective h)
    norm_num at this
  · intro h
    have := congrArg (fun n : ℕ+ ↦ (n : ℕ)) (ferrers_injective h)
    norm_num at this
  · intro h
    have := congrArg (fun n : ℕ+ ↦ (n : ℕ)) (ferrers_injective h)
    norm_num at this

end Papers.arxiv_2311_03322
