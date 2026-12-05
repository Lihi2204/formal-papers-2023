module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Langton, Netanel Raviv, "A Generalized
   Covering Algorithm for Chained Codes", arXiv:2305.05157 (v1),
   https://arxiv.org/abs/2305.05157. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05157.ReedMullerChained
public import PaperLib.InformationTheory.Coding.ReedMuller.MinimumWeight

/-!
# Binary Reed–Muller Canonical Representations and GHW Hierarchy (Theorems 4–5 & Example 1)

This module formalizes Section 2.2 (binary Reed–Muller `(u, u+v)` construction, Theorems 4–5,
and Example 1) of Langton and Raviv (`arXiv:2305.05157v1`):
* **$(u, u+v)$ construction (`reedMullerCode_zmod_two_uv`)**: `reedMullerCode (ZMod 2) r (m + 1)`
  consists precisely of the functions whose `(rmSplit₀, rmSplit₁)` pair has the form
  `(u, u + v)` with `u ∈ reedMullerCode (ZMod 2) r m` and `v ∈ reedMullerCode (ZMod 2) (r - 1) m`,
  matching the binary case of `rmChainedGeneratorMatrix (ZMod 2) r (m + 1)`.
* **Dimension formula (`rmBinomDim`, `finrank_reedMullerCode_zmod_two`)**:
  `Module.finrank (ZMod 2) (reedMullerCode (ZMod 2) (r : ℤ) m) = rmBinomDim r m`.
* **Theorem 4 (`IsCanonicalRMRep`, `existsUnique_canonicalRMRep`)**: Every integer
  $0 \le t \le \rho(r, m) = \sum_{i=0}^r \binom{m}{i}$ with $r \le m$ admits a unique canonical
  $(r, m)$-representation as a list `[(r₁, m₁), ..., (rₖ, mₖ)]` with
  $t = \sum_{i=0}^{k-1} \rho(r_i, m_i)$, nonincreasing $r_i \ge r_{i+1}$, and
  $m_i - r_i = m - r - i$.
* **Example 1 (`example1_canonicalRMRep_seven`)**: Concrete verification of
  $7 = \rho(1, 4) + \rho(0, 2) + \rho(0, 1) = 5 + 1 + 1$.
* **Theorem 5 (`generalizedHammingWeight_reedMullerCode_zmod_two`)**: Wei's GHW formula
  $d_t(\mathrm{RM}_2(r, m)) = \sum_{i=0}^{k-1} 2^{m_i}$ proved unconditionally from Theorem 11
  and the binary $(r, m)$-radix recursion.

## Source correspondence

* `conference_101719.tex` (`arXiv:2305.05157v1`, Section 2.2):
  * `(u, u + v)` construction (`443-447`): `reedMullerCode_zmod_two_uv`
  * $\rho(r, m)$ (`450`): `rmBinomDim`
  * Theorem 4 (`\label{decomposition}`, `453-455`): `IsCanonicalRMRep`,
    `existsUnique_canonicalRMRep`
  * Example 1 (`457-459`): `example1_canonicalRMRep_seven`
  * Theorem 5 (`\label{Reed-Muller GHWs}`, `465-469`):
    `generalizedHammingWeight_reedMullerCode_zmod_two`
-/

public section

open Finset Function Set Submodule TauCeti
open scoped BigOperators

namespace Papers.arxiv_2305_05157

section BinaryReedMullerUVAndDim

/-- **$(u, u+v)$ characterization of binary Reed–Muller codes**:
a function `f : (Fin (m + 1) → ZMod 2) → ZMod 2` lies in `reedMullerCode (ZMod 2) r (m + 1)`
if and only if `rmSplit₀ f = u` and `rmSplit₁ f = u + v` for some
`u ∈ reedMullerCode (ZMod 2) r m` and `v ∈ reedMullerCode (ZMod 2) (r - 1) m`. -/
theorem reedMullerCode_zmod_two_uv (r : ℤ) (m : ℕ)
    (f : (Fin (m + 1) → ZMod 2) → ZMod 2) :
    f ∈ reedMullerCode (ZMod 2) r (m + 1) ↔
      ∃ u ∈ reedMullerCode (ZMod 2) r m,
        ∃ v ∈ reedMullerCode (ZMod 2) (r - 1) m,
          rmSplit₀ f = u ∧ rmSplit₁ f = u + v := by
  rw [mem_reedMullerCode_succ_iff]
  constructor
  · rintro ⟨hu, hv⟩
    refine ⟨rmSplit₀ f, hu, rmSplit₀ f + rmSplit₁ f, hv, rfl, ?_⟩
    ext x
    have h2 : (rmSplit₀ f x + rmSplit₀ f x : ZMod 2) = 0 := CharTwo.add_self_eq_zero _
    calc
      rmSplit₁ f x = 0 + rmSplit₁ f x := (zero_add _).symm
      _ = (rmSplit₀ f x + rmSplit₀ f x) + rmSplit₁ f x := by rw [h2]
      _ = rmSplit₀ f x + (rmSplit₀ f x + rmSplit₁ f x) := add_assoc _ _ _
  · rintro ⟨u, hu, v, hv, h0, h1⟩
    have huv : rmSplit₀ f + rmSplit₁ f = v := by
      ext x
      have hx0 := congrFun h0 x
      have hx1 := congrFun h1 x
      have h2 : (u x + u x : ZMod 2) = 0 := CharTwo.add_self_eq_zero _
      calc
        (rmSplit₀ f + rmSplit₁ f) x = u x + (u x + v x) := by
          simp only [Pi.add_apply, hx0, hx1]
        _ = (u x + u x) + v x := (add_assoc _ _ _).symm
        _ = v x := by rw [h2, zero_add]
    exact ⟨h0 ▸ hu, huv ▸ hv⟩

/-- The binary Reed–Muller $(r, m)$-dimension function
$\rho(r, m) = \sum_{i=0}^r \binom{m}{i}$. For $r \le m$ this equals $\dim \mathrm{RM}_2(r, m)$,
and for $r \ge m$ it saturates at $2^m$. -/
def rmBinomDim (r m : ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc 0 r, Nat.choose m i

/-- Formula for `rmBinomDim r m` as `∑ i ∈ Finset.range (r + 1), m.choose i`. -/
theorem rmBinomDim_def (r m : ℕ) :
    rmBinomDim r m = ∑ i ∈ Finset.range (r + 1), Nat.choose m i := by
  dsimp [rmBinomDim]
  congr 1
  ext i
  simp [Finset.mem_Icc, Finset.mem_range]

@[simp]
theorem rmBinomDim_zero_left (m : ℕ) : rmBinomDim 0 m = 1 := by
  simp [rmBinomDim_def]

@[simp]
theorem rmBinomDim_zero_right (r : ℕ) : rmBinomDim r 0 = 1 := by
  rw [rmBinomDim_def, Finset.sum_range_succ']
  simp

theorem rmBinomDim_succ_succ (r m : ℕ) :
    rmBinomDim (r + 1) (m + 1) = rmBinomDim (r + 1) m + rmBinomDim r m := by
  rw [rmBinomDim_def, Finset.sum_range_succ', Nat.choose_zero_right]
  have hsplit : ∑ x ∈ Finset.range (r + 1), (m + 1).choose (x + 1) =
      ∑ x ∈ Finset.range (r + 1), (m.choose x + m.choose (x + 1)) :=
    Finset.sum_congr rfl fun x _ ↦ Nat.choose_succ_succ m x
  rw [hsplit, Finset.sum_add_distrib]
  nth_rw 2 [rmBinomDim_def]
  rw [rmBinomDim_def]
  have hrhs : ∑ i ∈ Finset.range (r + 1 + 1), m.choose i =
      (∑ x ∈ Finset.range (r + 1), m.choose (x + 1)) + 1 := by
    rw [Finset.sum_range_succ', Nat.choose_zero_right]
  rw [hrhs]
  ring

theorem rmBinomDim_eq_pow_of_le {r m : ℕ} (hmr : m ≤ r) : rmBinomDim r m = 2 ^ m := by
  rw [rmBinomDim_def]
  have hsub : Finset.range (m + 1) ⊆ Finset.range (r + 1) :=
    Finset.range_mono (Nat.succ_le_succ hmr)
  rw [← Finset.sum_sdiff hsub]
  have hzero : ∑ i ∈ Finset.range (r + 1) \ Finset.range (m + 1), m.choose i = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    simp only [Finset.mem_sdiff, Finset.mem_range] at hi
    exact Nat.choose_eq_zero_of_lt (by omega)
  rw [hzero, zero_add, Nat.sum_range_choose]

theorem rmBinomDim_mono_left {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) (m : ℕ) :
    rmBinomDim r₁ m ≤ rmBinomDim r₂ m := by
  rw [rmBinomDim_def, rmBinomDim_def]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hr))

theorem rmBinomDim_mono_right (r : ℕ) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    rmBinomDim r m₁ ≤ rmBinomDim r m₂ := by
  rw [rmBinomDim_def, rmBinomDim_def]
  exact Finset.sum_le_sum fun i _ ↦ Nat.choose_le_choose i hm

private lemma card_reducedExponentsLE_two_succ (r m : ℕ) :
    #(reducedExponentsLE 2 ((r + 1 : ℕ) : ℤ) (m + 1)) =
      #(reducedExponentsLE 2 ((r + 1 : ℕ) : ℤ) m) +
        #(reducedExponentsLE 2 (r : ℤ) m) := by
  let S0 : Finset (Fin (m + 1) → ℕ) :=
    (reducedExponentsLE 2 ((r + 1 : ℕ) : ℤ) (m + 1)).filter fun e ↦ e (Fin.last m) = 0
  let S1 : Finset (Fin (m + 1) → ℕ) :=
    (reducedExponentsLE 2 ((r + 1 : ℕ) : ℤ) (m + 1)).filter fun e ↦ e (Fin.last m) = 1
  have hdisj : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]
    intro e he0 he1
    have h0 := (Finset.mem_filter.mp he0).2
    have h1 := (Finset.mem_filter.mp he1).2
    omega
  have hunion : reducedExponentsLE 2 ((r + 1 : ℕ) : ℤ) (m + 1) = S0 ∪ S1 := by
    ext e
    simp only [S0, S1, Finset.mem_union, Finset.mem_filter, mem_reducedExponentsLE_iff]
    constructor
    · rintro ⟨h2, hsum⟩
      have hlast : e (Fin.last m) < 2 := h2 (Fin.last m)
      rcases (by omega : e (Fin.last m) = 0 ∨ e (Fin.last m) = 1) with h0 | h1
      · exact Or.inl ⟨⟨h2, hsum⟩, h0⟩
      · exact Or.inr ⟨⟨h2, hsum⟩, h1⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hcard0 : #S0 = #(reducedExponentsLE 2 ((r + 1 : ℕ) : ℤ) m) := by
    refine Finset.card_bij (fun e _ j ↦ e j.castSucc) ?_ ?_ ?_
    · intro e he
      simp only [S0, Finset.mem_filter, mem_reducedExponentsLE_iff] at he ⊢
      refine ⟨fun j ↦ he.1.1 j.castSucc, ?_⟩
      have hsum := he.1.2
      rw [Fin.sum_univ_castSucc, he.2] at hsum
      simpa using hsum
    · intro e₁ he₁ e₂ he₂ hfun
      ext j
      refine Fin.lastCases ?_ (fun k ↦ congrFun hfun k) j
      rw [(Finset.mem_filter.mp he₁).2, (Finset.mem_filter.mp he₂).2]
    · intro e' he'
      refine ⟨Fin.snoc e' 0, ?_, by ext j; simp⟩
      simp only [S0, Finset.mem_filter, mem_reducedExponentsLE_iff] at he' ⊢
      refine ⟨⟨Fin.lastCases (by simp) (fun j ↦ by simp [he'.1 j]), ?_⟩, by simp⟩
      rw [Fin.sum_univ_castSucc]
      simpa using he'.2
  have hcard1 : #S1 = #(reducedExponentsLE 2 (r : ℤ) m) := by
    refine Finset.card_bij (fun e _ j ↦ e j.castSucc) ?_ ?_ ?_
    · intro e he
      simp only [S1, Finset.mem_filter, mem_reducedExponentsLE_iff] at he ⊢
      refine ⟨fun j ↦ he.1.1 j.castSucc, ?_⟩
      have hsum := he.1.2
      rw [Fin.sum_univ_castSucc, he.2] at hsum
      have hsum_nat : ∑ x : Fin m, e x.castSucc + 1 ≤ r + 1 := by exact_mod_cast hsum
      exact_mod_cast (by omega : ∑ x : Fin m, e x.castSucc ≤ r)
    · intro e₁ he₁ e₂ he₂ hfun
      ext j
      refine Fin.lastCases ?_ (fun k ↦ congrFun hfun k) j
      rw [(Finset.mem_filter.mp he₁).2, (Finset.mem_filter.mp he₂).2]
    · intro e' he'
      refine ⟨Fin.snoc e' 1, ?_, by ext j; simp⟩
      simp only [S1, Finset.mem_filter, mem_reducedExponentsLE_iff] at he' ⊢
      refine ⟨⟨Fin.lastCases (by simp) (fun j ↦ by simp [he'.1 j]), ?_⟩, by simp⟩
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, Nat.cast_one]
      omega
  rw [hunion, Finset.card_union_of_disjoint hdisj, hcard0, hcard1]

theorem card_reducedExponentsLE_two (r m : ℕ) :
    #(reducedExponentsLE 2 (r : ℤ) m) = rmBinomDim r m := by
  induction m generalizing r with
  | zero =>
    rw [rmBinomDim_zero_right]
    have heq : reducedExponentsLE 2 (r : ℤ) 0 = {fun i ↦ i.elim0} := by
      ext e
      simp only [mem_reducedExponentsLE_iff, Finset.mem_singleton]
      constructor
      · intro _; ext i; exact i.elim0
      · rintro rfl; exact ⟨fun i ↦ i.elim0, by simp⟩
    rw [heq, Finset.card_singleton]
  | succ m ihm =>
    cases r with
    | zero =>
      rw [rmBinomDim_zero_left]
      have heq : reducedExponentsLE 2 (0 : ℤ) (m + 1) = {fun _ ↦ 0} := by
        ext e
        simp only [mem_reducedExponentsLE_iff, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hsum⟩
          have hsum_nat : ∑ j : Fin (m + 1), e j ≤ 0 := by exact_mod_cast hsum
          ext j
          have hle := Finset.single_le_sum (f := e) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
          omega
        · rintro rfl; exact ⟨fun _ ↦ Nat.zero_lt_two, by simp⟩
      have hcard := congrArg Finset.card heq
      rw [Finset.card_singleton] at hcard
      exact hcard
    | succ r =>
      rw [card_reducedExponentsLE_two_succ, ihm (r + 1), ihm r, rmBinomDim_succ_succ]

theorem finrank_reedMullerCode_zmod_two (r m : ℕ) :
    Module.finrank (ZMod 2) (reedMullerCode (ZMod 2) (r : ℤ) m) = rmBinomDim r m := by
  have h1 := finrank_reindex (reedMullerCode (ZMod 2) (r : ℤ) m) (vecEquivFin (ZMod 2) m)
  rw [finrank_reindex_reedMullerCode] at h1
  rw [← h1, length_rmExponentsList Fintype.card_pos, ZMod.card, card_reducedExponentsLE_two]

end BinaryReedMullerUVAndDim

section CanonicalRMRepresentation

/-- **Canonical $(r, m)$-representation** (Theorem 4, `\label{decomposition}`):
a list `L = [(r₀, m₀), ..., (rₖ₋₁, mₖ₋₁)] : List (ℕ × ℕ)` representing `t` as
`∑ p ∈ L, rmBinomDim p.1 p.2` such that:
* the orders `L.map Prod.fst` are nonincreasing (`List.Pairwise (· ≥ ·)`), and
* for each `i : Fin L.length`, `(L[i].2 : ℤ) - (L[i].1 : ℤ) = (m : ℤ) - (r : ℤ) - (i.1 : ℤ)`
  (i.e. $m_i - r_i = m - r - i$ in 0-based indexing). -/
def IsCanonicalRMRep (r m t : ℕ) (L : List (ℕ × ℕ)) : Prop :=
  (L.map fun p ↦ rmBinomDim p.1 p.2).sum = t ∧
    (L.map Prod.fst).Pairwise (· ≥ ·) ∧
    ∀ i : Fin L.length, (L[i].2 : ℤ) - (L[i].1 : ℤ) = (m : ℤ) - (r : ℤ) - (i.1 : ℤ)

/-- Explicit unfolding lemma for `IsCanonicalRMRep`. -/
theorem isCanonicalRMRep_iff (r m t : ℕ) (L : List (ℕ × ℕ)) :
    IsCanonicalRMRep r m t L ↔
      (L.map fun p ↦ rmBinomDim p.1 p.2).sum = t ∧
        (L.map Prod.fst).Pairwise (· ≥ ·) ∧
        ∀ i : Fin L.length, (L[i].2 : ℤ) - (L[i].1 : ℤ) = (m : ℤ) - (r : ℤ) - (i.1 : ℤ) := by
  dsimp only [IsCanonicalRMRep]
  rfl

private lemma rmBinomDim_pos (a b : ℕ) : 1 ≤ rmBinomDim a b := by
  rw [rmBinomDim_def, Finset.sum_range_succ', Nat.choose_zero_right]
  omega

private lemma sum_rmBinomDim_range (r : ℕ) (hr : 1 ≤ r) :
    ∀ m : ℕ, ∑ j ∈ Finset.range m, rmBinomDim (r - 1) j = rmBinomDim r m - 1
  | 0 => by simp
  | m + 1 => by
      rw [Finset.sum_range_succ, sum_rmBinomDim_range r hr m]
      obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
      have hpos := rmBinomDim_pos (r' + 1) m
      have hrec := rmBinomDim_succ_succ r' m
      simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at hpos ⊢
      omega

private lemma rmBinomDim_le_of_le_sub_eq {a₁ b₁ a₂ b₂ : ℕ} (ha : a₁ ≤ a₂)
    (hdiff : (b₁ : ℤ) - (a₁ : ℤ) = (b₂ : ℤ) - (a₂ : ℤ)) :
    rmBinomDim a₁ b₁ ≤ rmBinomDim a₂ b₂ := by
  have hb : b₁ ≤ b₂ := by omega
  exact (rmBinomDim_mono_left ha b₁).trans (rmBinomDim_mono_right a₂ hb)

private lemma rmBinomDim_lt_of_gt_sub_eq {r m r₀ m₀ : ℕ} (hr : r < r₀)
    (hdiff : (m₀ : ℤ) - (r₀ : ℤ) = (m : ℤ) - (r : ℤ)) :
    rmBinomDim r m < rmBinomDim r₀ m₀ := by
  have h1 : rmBinomDim (r + 1) (m + 1) ≤ rmBinomDim r₀ m₀ :=
    rmBinomDim_le_of_le_sub_eq hr (by omega)
  have hrec := rmBinomDim_succ_succ r m
  have hpos := rmBinomDim_pos (r + 1) m
  omega

private lemma list_sum_map_eq_sum_fin {α : Type*} (L : List α) (f : α → ℕ) :
    (L.map f).sum = ∑ i : Fin L.length, f L[i] := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons, List.sum_cons, ih]
    exact (Fin.sum_univ_succ (fun i : Fin (L.length + 1) ↦ f (a :: L)[i])).symm

private lemma canonical_tail_bound {r m t : ℕ} {L : List (ℕ × ℕ)}
    (hL : IsCanonicalRMRep r m t L) (hr1 : 1 ≤ r) (hr_lt : ∀ p ∈ L, p.1 ≤ r - 1) :
    t < rmBinomDim r m := by
  rcases hL with ⟨hsum, _, hdiff⟩
  cases L with
  | nil =>
    simp only [List.map_nil, List.sum_nil] at hsum
    have hpos := rmBinomDim_pos r m
    omega
  | cons p₀ L' =>
    have hlen_le : (p₀ :: L').length ≤ m := by
      let ilast : Fin (p₀ :: L').length :=
        ⟨(p₀ :: L').length - 1, Nat.sub_lt (by simp) Nat.one_pos⟩
      have hdl := hdiff ilast
      have hil_val : ilast.1 = (p₀ :: L').length - 1 := rfl
      have hlt_r : (p₀ :: L')[ilast].1 ≤ r - 1 := hr_lt _ (List.getElem_mem ilast.2)
      have h0m : (0 : ℤ) ≤ ((p₀ :: L')[ilast].2 : ℤ) := Int.natCast_nonneg _
      have hr1_z : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
      have hlen_pos : 1 ≤ (p₀ :: L').length := by simp
      omega
    have hterm : ∀ i : Fin (p₀ :: L').length,
        rmBinomDim (p₀ :: L')[i].1 (p₀ :: L')[i].2 ≤ rmBinomDim (r - 1) (m - 1 - i.1) := by
      intro i
      have hi_lt : i.1 < m := lt_of_lt_of_le i.2 hlen_le
      have hlt_r : (p₀ :: L')[i].1 ≤ r - 1 := hr_lt _ (List.getElem_mem i.2)
      have hdi := hdiff i
      exact rmBinomDim_le_of_le_sub_eq hlt_r (by omega)
    have ht_eq : t = ∑ i : Fin (p₀ :: L').length,
        rmBinomDim (p₀ :: L')[i].1 (p₀ :: L')[i].2 := by
      rw [← hsum, list_sum_map_eq_sum_fin]
    let g : Fin (p₀ :: L').length → ℕ := fun i ↦ m - 1 - i.1
    have hg_inj : Function.Injective g := fun a b hab ↦ by
      have ha : a.1 < m := lt_of_lt_of_le a.2 hlen_le
      have hb : b.1 < m := lt_of_lt_of_le b.2 hlen_le
      dsimp [g] at hab
      exact Fin.ext (by omega)
    have hg_mem : ∀ i ∈ (Finset.univ : Finset (Fin (p₀ :: L').length)),
        g i ∈ Finset.range m := fun i _ ↦ by
      have hi : i.1 < m := lt_of_lt_of_le i.2 hlen_le
      rw [Finset.mem_range]
      dsimp [g]
      omega
    have hle_sum :
        (∑ i : Fin (p₀ :: L').length, rmBinomDim (r - 1) (m - 1 - i.1)) ≤
          ∑ j ∈ Finset.range m, rmBinomDim (r - 1) j := by
      calc
        (∑ i : Fin (p₀ :: L').length, rmBinomDim (r - 1) (m - 1 - i.1))
            = ∑ j ∈ Finset.univ.image g, rmBinomDim (r - 1) j :=
              (Finset.sum_image fun a _ b _ hab ↦ hg_inj hab).symm
        _ ≤ ∑ j ∈ Finset.range m, rmBinomDim (r - 1) j :=
              Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr fun i hi ↦ hg_mem i hi)
    have hsum_range := sum_rmBinomDim_range r hr1 m
    have hpos := rmBinomDim_pos r m
    calc
      t = ∑ i : Fin (p₀ :: L').length, rmBinomDim (p₀ :: L')[i].1 (p₀ :: L')[i].2 := ht_eq
      _ ≤ ∑ i : Fin (p₀ :: L').length, rmBinomDim (r - 1) (m - 1 - i.1) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ ≤ ∑ j ∈ Finset.range m, rmBinomDim (r - 1) j := hle_sum
      _ = rmBinomDim r m - 1 := hsum_range
      _ < rmBinomDim r m := by omega

/-- Constructive greedy/recursive **canonical $(r, m)$-representation** of $t$
(`Theorem 4`, `\label{decomposition}`). -/
def canonicalRMRep (r m t : ℕ) : List (ℕ × ℕ) :=
  if t = 0 then []
  else if t = rmBinomDim r m then [(r, m)]
  else match r, m with
    | 0, _ => []
    | _ + 1, 0 => []
    | r' + 1, m' + 1 =>
      if t ≤ rmBinomDim r' m' then canonicalRMRep r' m' t
      else (r', m') :: canonicalRMRep (r' + 1) m' (t - rmBinomDim r' m')
termination_by r + m

private lemma canonicalRMRep_zero (r m : ℕ) : canonicalRMRep r m 0 = [] := by
  rw [canonicalRMRep.eq_def]
  simp

private lemma canonicalRMRep_self (r m : ℕ) :
    canonicalRMRep r m (rmBinomDim r m) = [(r, m)] := by
  have hpos := rmBinomDim_pos r m
  rw [canonicalRMRep.eq_def]
  simp [Nat.ne_of_gt hpos]

private lemma canonicalRMRep_succ_succ {r' m' t : ℕ} (ht0 : t ≠ 0)
    (htne : t ≠ rmBinomDim (r' + 1) (m' + 1)) :
    canonicalRMRep (r' + 1) (m' + 1) t =
      if t ≤ rmBinomDim r' m' then canonicalRMRep r' m' t
      else (r', m') :: canonicalRMRep (r' + 1) m' (t - rmBinomDim r' m') := by
  rw [canonicalRMRep.eq_def]
  simp [ht0, htne]

private lemma isCanonicalRMRep_and_fst_le :
    ∀ (k : ℕ) (r m t : ℕ), r + m ≤ k → t ≤ rmBinomDim r m →
      IsCanonicalRMRep r m t (canonicalRMRep r m t) ∧
        (t < rmBinomDim r m → ∀ p ∈ canonicalRMRep r m t, p.1 < r)
  | 0, r, m, t, hkm, ht => by
      have hr0 : r = 0 := by omega
      have hm0 : m = 0 := by omega
      subst hr0 hm0
      rw [rmBinomDim_zero_left] at ht
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht with rfl | rfl
      · rw [canonicalRMRep_zero]
        simp [IsCanonicalRMRep]
      · have hcan : canonicalRMRep 0 0 1 = [(0, 0)] := by
          simpa using canonicalRMRep_self 0 0
        rw [hcan]
        refine ⟨⟨by decide, by decide, fun i ↦ by fin_cases i; simp⟩, fun hlt ↦ by
          rw [rmBinomDim_zero_left] at hlt; omega⟩
  | k + 1, r, m, t, hkm, ht => by
      by_cases ht0 : t = 0
      · subst ht0
        rw [canonicalRMRep_zero]
        simp [IsCanonicalRMRep]
      · by_cases hteq : t = rmBinomDim r m
        · subst hteq
          rw [canonicalRMRep_self]
          refine ⟨⟨by simp, List.pairwise_singleton _ _, fun i ↦ by simp⟩, fun hlt ↦ by omega⟩
        · have ht_lt : t < rmBinomDim r m := lt_of_le_of_ne ht hteq
          cases r with
          | zero =>
            rw [rmBinomDim_zero_left] at ht_lt
            omega
          | succ r' =>
            cases m with
            | zero =>
              rw [rmBinomDim_zero_right] at ht_lt
              omega
            | succ m' =>
              rw [canonicalRMRep_succ_succ ht0 hteq]
              split_ifs with hle
              · obtain ⟨ih_rep, _⟩ :=
                  isCanonicalRMRep_and_fst_le k r' m' t (by omega) hle
                rcases ih_rep with ⟨hsum, hpair, hdiff⟩
                refine ⟨⟨hsum, hpair, fun i ↦ ?_⟩, fun _ p hp ↦ ?_⟩
                · have hdi := hdiff i
                  omega
                · by_cases hteq' : t = rmBinomDim r' m'
                  · subst hteq'
                    rw [canonicalRMRep_self, List.mem_singleton] at hp
                    subst hp; omega
                  · obtain ⟨_, ih_lt⟩ :=
                      isCanonicalRMRep_and_fst_le k r' m' t (by omega) hle
                    exact Nat.lt_succ_of_lt (ih_lt (lt_of_le_of_ne hle hteq') p hp)
              · have hrec := rmBinomDim_succ_succ r' m'
                have ht'_le : t - rmBinomDim r' m' ≤ rmBinomDim (r' + 1) m' := by omega
                have ht'_lt : t - rmBinomDim r' m' < rmBinomDim (r' + 1) m' := by omega
                obtain ⟨ih_rep, ih_lt⟩ :=
                  isCanonicalRMRep_and_fst_le k (r' + 1) m' (t - rmBinomDim r' m')
                    (by omega) ht'_le
                rcases ih_rep with ⟨hsum, hpair, hdiff⟩
                refine ⟨⟨?_, ?_, fun i ↦ ?_⟩, fun _ p hp ↦ ?_⟩
                · rw [List.map_cons, List.sum_cons]
                  dsimp only
                  omega
                · rw [List.map_cons, List.pairwise_cons]
                  refine ⟨fun x hx ↦ ?_, hpair⟩
                  rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
                  exact Nat.le_of_lt_succ (ih_lt ht'_lt p hp)
                · cases i using Fin.cases with
                  | zero => simp
                  | succ j =>
                    have hdj := hdiff j
                    simp only [Fin.getElem_fin, Fin.val_succ, List.getElem_cons_succ] at hdj ⊢
                    omega
                · rcases List.mem_cons.mp hp with rfl | hp'
                  · omega
                  · exact ih_lt ht'_lt p hp'

private lemma eq_canonicalRMRep_of_isCanonicalRMRep :
    ∀ (k : ℕ) (r m t : ℕ) (L : List (ℕ × ℕ)), r + m ≤ k → t ≤ rmBinomDim r m →
      IsCanonicalRMRep r m t L → L = canonicalRMRep r m t
  | 0, r, m, t, L, hkm, ht, hL => by
      have hr0 : r = 0 := by omega
      have hm0 : m = 0 := by omega
      subst hr0 hm0
      rw [rmBinomDim_zero_left] at ht
      rcases hL with ⟨hsum, _, hdiff⟩
      cases L with
      | nil =>
        simp only [List.map_nil, List.sum_nil] at hsum
        subst hsum
        rw [canonicalRMRep_zero]
      | cons p₀ L' =>
        have hpos := rmBinomDim_pos p₀.1 p₀.2
        have hL'_nil : L' = [] := by
          cases L' with
          | nil => rfl
          | cons p₁ L'' =>
            have hpos1 := rmBinomDim_pos p₁.1 p₁.2
            simp only [List.map_cons, List.sum_cons] at hsum
            omega
        subst hL'_nil
        simp only [List.map_singleton, List.sum_singleton] at hsum
        have ht1 : t = 1 := by omega
        subst ht1
        have hd0 := hdiff ⟨0, by simp⟩
        simp only [Fin.getElem_fin, List.getElem_singleton, CharP.cast_eq_zero, sub_zero] at hd0
        have hp_eq : p₀.1 = p₀.2 := by omega
        have hp0 : p₀.1 = 0 := by
          by_contra hne
          have hgt := rmBinomDim_lt_of_gt_sub_eq (r := 0) (m := 0) (r₀ := p₀.1) (m₀ := p₀.2)
            (Nat.pos_of_ne_zero hne) (by omega)
          rw [rmBinomDim_zero_left] at hgt
          omega
        have hp_pair : p₀ = (0, 0) := Prod.ext hp0 (by omega)
        subst hp_pair
        have hcan : canonicalRMRep 0 0 1 = [(0, 0)] := by
          simpa using canonicalRMRep_self 0 0
        exact hcan.symm
  | k + 1, r, m, t, L, hkm, ht, hL => by
      rcases hL with ⟨hsum, hpair, hdiff⟩
      by_cases ht0 : t = 0
      · subst ht0
        have hnil : L = [] := by
          cases L with
          | nil => rfl
          | cons p L' =>
            have hpos := rmBinomDim_pos p.1 p.2
            simp only [List.map_cons, List.sum_cons] at hsum
            omega
        rw [hnil, canonicalRMRep_zero]
      · cases L with
        | nil =>
          simp only [List.map_nil, List.sum_nil] at hsum
          exact absurd hsum.symm ht0
        | cons p₀ L' =>
          have hd0 := hdiff ⟨0, by simp⟩
          simp only [Fin.getElem_fin, List.getElem_cons_zero, Nat.cast_zero, sub_zero] at hd0
          have hp0_le_r : p₀.1 ≤ r := by
            by_contra hgt
            have hlt := Nat.not_le.mp hgt
            have hdim := rmBinomDim_lt_of_gt_sub_eq hlt hd0
            simp only [List.map_cons, List.sum_cons] at hsum
            omega
          rcases eq_or_lt_of_le hp0_le_r with hp0_eq | hp0_lt
          · have hm0_eq : p₀.2 = m := by omega
            have hp0_eq_pair : p₀ = (r, m) := Prod.ext hp0_eq hm0_eq
            have hL'_nil : L' = [] := by
              cases L' with
              | nil => rfl
              | cons p₁ L'' =>
                have hpos := rmBinomDim_pos p₁.1 p₁.2
                simp only [List.map_cons, List.sum_cons, hp0_eq_pair] at hsum
                omega
            subst hL'_nil
            simp only [List.map_singleton, List.sum_singleton, hp0_eq_pair] at hsum
            subst hsum
            rw [hp0_eq_pair, canonicalRMRep_self]
          · have hr_pos : 1 ≤ r := by omega
            obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
            simp only [Nat.succ_eq_add_one] at hkm ht hd0 hp0_lt hdiff ⊢
            have hpair' : (p₀.1 :: L'.map Prod.fst).Pairwise (· ≥ ·) := by simpa using hpair
            have hfor_le : ∀ p ∈ p₀ :: L', p.1 ≤ r' := by
              intro p hp
              rcases List.mem_cons.mp hp with rfl | hp'
              · omega
              · have hle_p := (List.pairwise_cons.mp hpair').1 _ (List.mem_map_of_mem hp')
                omega
            have ht_lt : t < rmBinomDim (r' + 1) m :=
              canonical_tail_bound ⟨hsum, hpair, hdiff⟩ (by omega) hfor_le
            have hteq : t ≠ rmBinomDim (r' + 1) m := ne_of_lt ht_lt
            have hm_pos : 1 ≤ m := by
              by_contra hm0
              have hm0' : m = 0 := by omega
              subst hm0'
              rw [rmBinomDim_zero_right] at ht_lt
              omega
            obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
            simp only [Nat.succ_eq_add_one] at hkm ht hd0 hdiff hteq ht_lt ⊢
            rw [canonicalRMRep_succ_succ ht0 hteq]
            split_ifs with hle
            · have hL_sub : IsCanonicalRMRep r' m' t (p₀ :: L') := by
                refine ⟨hsum, hpair, fun i ↦ ?_⟩
                have hdi := hdiff i
                omega
              exact eq_canonicalRMRep_of_isCanonicalRMRep k r' m' t (p₀ :: L') (by omega) hle hL_sub
            · have hp0_eq : p₀.1 = r' := by
                by_contra hne
                have hp0_lt' : p₀.1 ≤ r' - 1 := by omega
                have hr'_pos : 1 ≤ r' := by omega
                have hfor_le' : ∀ p ∈ p₀ :: L', p.1 ≤ r' - 1 := by
                  intro p hp
                  rcases List.mem_cons.mp hp with rfl | hp'
                  · exact hp0_lt'
                  · have hle_p := (List.pairwise_cons.mp hpair').1 _ (List.mem_map_of_mem hp')
                    omega
                have hL_sub : IsCanonicalRMRep r' m' t (p₀ :: L') := by
                  refine ⟨hsum, hpair, fun i ↦ ?_⟩
                  have hdi := hdiff i
                  omega
                have ht_lt' := canonical_tail_bound hL_sub hr'_pos hfor_le'
                omega
              have hm0_eq : p₀.2 = m' := by omega
              have hp0_pair : p₀ = (r', m') := Prod.ext hp0_eq hm0_eq
              have hL'_rep : IsCanonicalRMRep (r' + 1) m' (t - rmBinomDim r' m') L' := by
                refine ⟨?_, (List.pairwise_cons.mp hpair').2, fun j ↦ ?_⟩
                · simp only [List.map_cons, List.sum_cons, hp0_pair] at hsum
                  omega
                · have hdj := hdiff j.succ
                  simp only [Fin.getElem_fin, Fin.val_succ, List.getElem_cons_succ] at hdj ⊢
                  omega
              have hrec := rmBinomDim_succ_succ r' m'
              have ht'_le : t - rmBinomDim r' m' ≤ rmBinomDim (r' + 1) m' := by omega
              have hL'_eq := eq_canonicalRMRep_of_isCanonicalRMRep k (r' + 1) m'
                (t - rmBinomDim r' m') L' (by omega) ht'_le hL'_rep
              rw [hp0_pair, hL'_eq]

/-- **Theorem 4 (`\label{decomposition}`, Canonical $(r, m)$-representation)**:
For all $r, m \in \mathbb{N}$ and $0 \le t \le \rho(r, m)$, there exists a unique list
`L : List (ℕ × ℕ)` satisfying `IsCanonicalRMRep r m t L`, explicitly computed by
`canonicalRMRep r m t`. -/
theorem existsUnique_canonicalRMRep (r m t : ℕ) (ht : t ≤ rmBinomDim r m) :
    ∃! L : List (ℕ × ℕ), IsCanonicalRMRep r m t L := by
  refine ⟨canonicalRMRep r m t,
    (isCanonicalRMRep_and_fst_le (r + m) r m t le_rfl ht).1,
    fun L hL ↦ eq_canonicalRMRep_of_isCanonicalRMRep (r + m) r m t L le_rfl ht hL⟩

/-- `canonicalRMRep r m t` satisfies `IsCanonicalRMRep r m t`. -/
theorem isCanonicalRMRep_canonicalRMRep {r m t : ℕ} (ht : t ≤ rmBinomDim r m) :
    IsCanonicalRMRep r m t (canonicalRMRep r m t) :=
  (isCanonicalRMRep_and_fst_le (r + m) r m t le_rfl ht).1

/-- Any `L` satisfying `IsCanonicalRMRep r m t L` (for `t ≤ rmBinomDim r m`) equals
`canonicalRMRep r m t`. -/
theorem eq_canonicalRMRep {r m t : ℕ} {L : List (ℕ × ℕ)} (ht : t ≤ rmBinomDim r m)
    (hL : IsCanonicalRMRep r m t L) :
    L = canonicalRMRep r m t :=
  eq_canonicalRMRep_of_isCanonicalRMRep (r + m) r m t L le_rfl ht hL

/-- **Example 1**: For $(r, m) = (2, 5)$ (so $m - r = 3$ and $\rho(2, 5) = 16 \ge 7$), the
canonical $(2, 5)$-representation of $7$ is
$7 = \rho(1, 4) + \rho(0, 2) + \rho(0, 1) = 5 + 1 + 1$. -/
theorem example1_canonicalRMRep_seven :
    canonicalRMRep 2 5 7 = [(1, 4), (0, 2), (0, 1)] ∧
      IsCanonicalRMRep 2 5 7 [(1, 4), (0, 2), (0, 1)] := by
  have h1 : IsCanonicalRMRep 2 5 7 [(1, 4), (0, 2), (0, 1)] := by
    refine ⟨?_, ?_, fun i ↦ ?_⟩
    · decide
    · decide
    · fin_cases i <;> decide
  have hle : 7 ≤ rmBinomDim 2 5 := by decide
  exact ⟨(eq_canonicalRMRep hle h1).symm, h1⟩

end CanonicalRMRepresentation

section WeiBinaryRMGHW

private lemma rmExponentsList_two_succ_succ (r m : ℕ) :
    rmExponentsList 2 (r + 1) (m + 1) =
      (rmExponentsList 2 r m).map (fun e' ↦ Fin.snoc e' 1) ++
        (rmExponentsList 2 (r + 1) m).map (fun e' ↦ Fin.snoc e' 0) := by
  rw [rmExponentsList_succ_vars]
  have hw : min (r + 1) (2 - 1) = 1 := by omega
  rw [hw]
  simp [List.range_succ]

private lemma ghw_reedMullerCode_zmod_two_eq_radix (r m t : ℕ)
    (ht1 : 1 ≤ t) (ht : t ≤ rmBinomDim r m) :
    generalizedHammingWeight (reedMullerCode (ZMod 2) (r : ℤ) m) t =
      1 + radixVal 2 m
        (complExp 2 m
          ((rmExponentsList 2 r m)[t - 1]'(by
            rw [length_rmExponentsList (by omega), card_reducedExponentsLE_two]
            omega))) := by
  have hlen : (rmExponentsList 2 r m).length = rmBinomDim r m := by
    rw [length_rmExponentsList (by omega), card_reducedExponentsLE_two]
  have hdim_code : Module.finrank (ZMod 2) (reedMullerCode (ZMod 2) (r : ℤ) m) =
      rmBinomDim r m := finrank_reedMullerCode_zmod_two r m
  let e := vecEquivFin (ZMod 2) m
  let C' := TauCeti.reindex (reedMullerCode (ZMod 2) (r : ℤ) m) e
  have hdim_C' : Module.finrank (ZMod 2) C' = (rmExponentsList 2 r m).length := by
    rw [finrank_reindex, hdim_code, hlen]
  have hΓ := isChainedGeneratorMatrix_rmChainedGeneratorMatrix (ZMod 2) r m
  let idx : Fin (Module.finrank (ZMod 2) C') := ⟨t - 1, by rw [hdim_C', hlen]; omega⟩
  have hghw_idx := hΓ.2.2.1 idx
  have ht_eq : idx.1 + 1 = t := by dsimp [idx]; omega
  rw [ht_eq, generalizedHammingWeight_reindex] at hghw_idx
  rw [hghw_idx]
  let hfin := finrank_reindex_reedMullerCode (ZMod 2) r m
  let Γ := (rmChainedGeneratorMatrix (ZMod 2) r m).submatrix (finCongr hfin) id
  let s : Fin (rmExponentsList (Fintype.card (ZMod 2)) r m).length := finCongr hfin idx
  have hunion : (⋃ i ≤ idx, Function.support (Γ.row i)) =
      ⋃ s' ≤ s, Function.support ((rmChainedGeneratorMatrix (ZMod 2) r m).row s') := by
    ext col
    simp only [Set.mem_iUnion, Function.mem_support]
    constructor
    · rintro ⟨i, hir, hne⟩
      refine ⟨finCongr hfin i, hir, ?_⟩
      simpa [Γ, Matrix.row_apply] using hne
    · rintro ⟨s', hs', hne⟩
      refine ⟨(finCongr hfin).symm s', ?_, ?_⟩
      · simpa [s, Fin.le_def] using hs'
      · simpa [Γ, Matrix.row_apply] using hne
  change (⋃ i ≤ idx, Function.support (Γ.row i)).ncard = _
  rw [hunion, ncard_prefixSupport_rmChainedGeneratorMatrix (ZMod 2) r m s]
  have hs_val : s.1 = t - 1 := by simp [s, idx]
  have hrad : ∀ (q : ℕ) (hq : q = 2) (k : ℕ) (hk : k < (rmExponentsList q r m).length)
      (hk2 : k < (rmExponentsList 2 r m).length),
      k = t - 1 →
      1 + radixVal q m (fun i ↦ q - 1 - ((rmExponentsList q r m)[k]'hk) i) =
        1 + radixVal 2 m (complExp 2 m ((rmExponentsList 2 r m)[k]'hk2)) := by
    intro q hq k hk hk2 _
    subst hq
    congr 2
    ext i
    exact (complExp_apply 2 m _ i).symm
  exact hrad (Fintype.card (ZMod 2)) (ZMod.card 2) s.1 s.2 (by rw [hlen]; omega) hs_val

private lemma ghw_reedMullerCode_zmod_two_rec (r m t : ℕ)
    (ht1 : 1 ≤ t) (ht : t ≤ rmBinomDim (r + 1) (m + 1)) :
    generalizedHammingWeight (reedMullerCode (ZMod 2) ((r + 1 : ℕ) : ℤ) (m + 1)) t =
      if t ≤ rmBinomDim r m then
        generalizedHammingWeight (reedMullerCode (ZMod 2) (r : ℤ) m) t
      else
        2 ^ m + generalizedHammingWeight (reedMullerCode (ZMod 2) ((r + 1 : ℕ) : ℤ) m)
          (t - rmBinomDim r m) := by
  have hlen_top : (rmExponentsList 2 (r + 1) (m + 1)).length = rmBinomDim (r + 1) (m + 1) := by
    rw [length_rmExponentsList (by omega), card_reducedExponentsLE_two]
  have hlen_l : (rmExponentsList 2 r m).length = rmBinomDim r m := by
    rw [length_rmExponentsList (by omega), card_reducedExponentsLE_two]
  have hlen_r : (rmExponentsList 2 (r + 1) m).length = rmBinomDim (r + 1) m := by
    rw [length_rmExponentsList (by omega), card_reducedExponentsLE_two]
  have htop := ghw_reedMullerCode_zmod_two_eq_radix (r + 1) (m + 1) t ht1 ht
  split_ifs with hle
  · have hl := ghw_reedMullerCode_zmod_two_eq_radix r m t ht1 hle
    rw [htop, hl]
    have helem : (rmExponentsList 2 (r + 1) (m + 1))[t - 1]'(by rw [hlen_top]; omega) =
        Fin.snoc ((rmExponentsList 2 r m)[t - 1]'(by rw [hlen_l]; omega)) 1 := by
      simp_rw [rmExponentsList_two_succ_succ]
      rw [List.getElem_append_left (by rw [List.length_map, hlen_l]; omega), List.getElem_map]
    rw [helem]
    have hcompl : complExp 2 (m + 1)
          (Fin.snoc ((rmExponentsList 2 r m)[t - 1]'(by rw [hlen_l]; omega)) 1) =
        Fin.snoc (complExp 2 m ((rmExponentsList 2 r m)[t - 1]'(by rw [hlen_l]; omega))) 0 := by
      ext j
      refine Fin.lastCases (by simp [complExp_apply]) (fun k ↦ by simp [complExp_apply]) j
    rw [hcompl, radixVal_snoc, zero_mul, zero_add]
  · have hrec_dim := rmBinomDim_succ_succ r m
    have ht'_pos : 1 ≤ t - rmBinomDim r m := by omega
    have ht'_le : t - rmBinomDim r m ≤ rmBinomDim (r + 1) m := by omega
    have hr' := ghw_reedMullerCode_zmod_two_eq_radix (r + 1) m (t - rmBinomDim r m) ht'_pos ht'_le
    rw [htop, hr']
    have helem : (rmExponentsList 2 (r + 1) (m + 1))[t - 1]'(by rw [hlen_top]; omega) =
        Fin.snoc ((rmExponentsList 2 (r + 1) m)[t - rmBinomDim r m - 1]'(by
          rw [hlen_r]; omega)) 0 := by
      simp_rw [rmExponentsList_two_succ_succ]
      rw [List.getElem_append_right (by rw [List.length_map, hlen_l]; omega), List.getElem_map]
      congr 2
      simp only [List.length_map, hlen_l]
      omega
    rw [helem]
    have hcompl : complExp 2 (m + 1)
          (Fin.snoc ((rmExponentsList 2 (r + 1) m)[t - rmBinomDim r m - 1]'(by
            rw [hlen_r]; omega)) 0) =
        Fin.snoc (complExp 2 m
          ((rmExponentsList 2 (r + 1) m)[t - rmBinomDim r m - 1]'(by rw [hlen_r]; omega))) 1 := by
      ext j
      refine Fin.lastCases (by simp [complExp_apply]) (fun k ↦ by simp [complExp_apply]) j
    rw [hcompl, radixVal_snoc, one_mul]
    omega

private lemma ghw_reedMullerCode_zmod_two_top (r m : ℕ) :
    generalizedHammingWeight (reedMullerCode (ZMod 2) (r : ℤ) m) (rmBinomDim r m) = 2 ^ m := by
  rw [← finrank_reedMullerCode_zmod_two r m]
  have hcard : 2 ^ m = Fintype.card (Fin m → ZMod 2) := by simp [ZMod.card]
  rw [hcard, generalizedHammingWeight_finrank_eq_card_iff]
  ext x
  simp only [mem_subcodeSupport, Set.mem_univ, iff_true]
  refine ⟨fun _ ↦ 1, ?_, one_ne_zero⟩
  have h1 : (fun _ : Fin m → ZMod 2 ↦ (1 : ZMod 2)) = monomialFun (ZMod 2) (0 : Fin m → ℕ) := by
    rw [monomialFun_zero]; rfl
  rw [h1]
  exact monomialFun_mem_reedMullerCode_of_sum_le (ZMod 2) (r := r) (n := m) (by simp)

/-- **Theorem 5 (`\label{Reed-Muller GHWs}`, Wei's binary Reed–Muller GHW formula)**:
for every $r, m \in \mathbb{N}$ and every $t \le \rho(r, m)$, if $L$ is the canonical
$(r, m)$-representation of $t$ (`IsCanonicalRMRep r m t L`), then
$$d_t(\mathrm{RM}_2(r, m)) = \sum_{(r_i, m_i) \in L} 2^{m_i}.$$ -/
theorem generalizedHammingWeight_reedMullerCode_zmod_two :
    ∀ (r m t : ℕ) (L : List (ℕ × ℕ)), t ≤ rmBinomDim r m → IsCanonicalRMRep r m t L →
      generalizedHammingWeight (reedMullerCode (ZMod 2) (r : ℤ) m) t =
        (L.map fun p ↦ 2 ^ p.2).sum := by
  suffices h : ∀ (k : ℕ) (r m t : ℕ), r + m ≤ k → t ≤ rmBinomDim r m →
      generalizedHammingWeight (reedMullerCode (ZMod 2) (r : ℤ) m) t =
        ((canonicalRMRep r m t).map fun p ↦ 2 ^ p.2).sum by
    intro r m t L ht hL
    rw [eq_canonicalRMRep ht hL]
    exact h (r + m) r m t le_rfl ht
  intro k
  induction k with
  | zero =>
    intro r m t hkm ht
    have hr0 : r = 0 := by omega
    have hm0 : m = 0 := by omega
    subst hr0 hm0
    rw [rmBinomDim_zero_left] at ht
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht with rfl | rfl
    · rw [canonicalRMRep_zero]
      simp
    · have hcan : canonicalRMRep 0 0 1 = [(0, 0)] := by
        simpa using canonicalRMRep_self 0 0
      rw [hcan, List.map_singleton, List.sum_singleton]
      simpa using ghw_reedMullerCode_zmod_two_top 0 0
  | succ k ih =>
    intro r m t hkm ht
    by_cases ht0 : t = 0
    · subst ht0
      rw [canonicalRMRep_zero]
      simp
    · by_cases hteq : t = rmBinomDim r m
      · subst hteq
        rw [canonicalRMRep_self, List.map_singleton, List.sum_singleton]
        exact ghw_reedMullerCode_zmod_two_top r m
      · have ht_lt : t < rmBinomDim r m := lt_of_le_of_ne ht hteq
        cases r with
        | zero =>
          rw [rmBinomDim_zero_left] at ht_lt
          omega
        | succ r' =>
          cases m with
          | zero =>
            rw [rmBinomDim_zero_right] at ht_lt
            omega
          | succ m' =>
            rw [ghw_reedMullerCode_zmod_two_rec r' m' t (Nat.pos_of_ne_zero ht0) ht,
              canonicalRMRep_succ_succ ht0 hteq]
            split_ifs with hle
            · exact ih r' m' t (by omega) hle
            · have hrec := rmBinomDim_succ_succ r' m'
              have ht'_le : t - rmBinomDim r' m' ≤ rmBinomDim (r' + 1) m' := by omega
              rw [List.map_cons, List.sum_cons, ih (r' + 1) m' (t - rmBinomDim r' m')
                (by omega) ht'_le]

end WeiBinaryRMGHW

end Papers.arxiv_2305_05157
