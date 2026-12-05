module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nima Anari, Moses Charikar, Prasanna
   Ramakrishnan, "Distortion in metric matching with ordinal preferences", arXiv:2305.12119,
   https://arxiv.org/abs/2305.12119, DOI: https://doi.org/10.1145/3580507.3597740. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Karger's Near-Minimum Cut Counting Theorem

Self-contained proof of Karger's polynomial bound on the number of near-minimum cuts in any
real-weighted undirected graph (`Kar93`), used in Section 7 (`thm:high-prob`, `main.tex:593-603`)
of `arXiv:2305.12119`.

## Main definitions

- `graphCutWeight`: total undirected weight of edges crossing `(S, Sᶜ)` in a weighted graph on
  `Fin k`.
- `nontrivialCuts`: the set of all nonempty proper subsets of `Fin k`.

## Main results

- `card_near_min_cuts_le`: in a nonnegative symmetric weighted graph on `k ≥ 2` vertices whose
  minimum nontrivial cut weight is at least `c > 0`, for every integer `ℓ ≥ 1`, at most
  `k ^ (2 * ℓ)` nontrivial subsets `S : Finset (Fin k)` satisfy `graphCutWeight w S ≤ ℓ * c`.
- `card_near_min_cuts_on_finset_le`: transfer of `card_near_min_cuts_le` to any finite subset
  `C : Finset α` with `2 ≤ C.card`.
- `sum_pow_le_pow_sum`: `∑ i ∈ I, (f i) ^ d ≤ (∑ i ∈ I, f i) ^ d` for `d ≥ 1` and `f : ι → ℕ`,
  giving `∑_i |C_i|^{2ℓ} ≤ (2n)^{2ℓ}` over connected components.

## References

- D. R. Karger, *Global min-cuts in RNC, and other ramifications of a simple min-cut algorithm*,
  SODA 1993, 21–30.
- N. Anari, M. Charikar, P. Ramakrishnan, *Distortion in metric matching with ordinal preferences*,
  EC 2023 / `arXiv:2305.12119`, Section 7 (`thm:high-prob`).
-/

public section

namespace Papers.arxiv_2305_12119

open Finset

/-! ### Undirected cut weights and contraction -/

/-- Total undirected weight of edges crossing `(S, Sᶜ)` in a weighted graph `w` on `Fin k`. -/
def graphCutWeight {k : ℕ} (w : Fin k → Fin k → ℝ) (S : Finset (Fin k)) : ℝ :=
  ∑ x ∈ S, ∑ y ∈ Sᶜ, w x y

/-- The set of all nontrivial cuts (nonempty proper subsets) of `Fin k`. -/
def nontrivialCuts (k : ℕ) : Finset (Finset (Fin k)) :=
  Finset.univ.filter fun S : Finset (Fin k) ↦ S.Nonempty ∧ S ≠ Finset.univ

private theorem card_nontrivialCuts {k : ℕ} (hk : 2 ≤ k) :
    (nontrivialCuts k).card = 2 ^ k - 2 := by
  have h1 : nontrivialCuts k = (Finset.univ.erase (∅ : Finset (Fin k))).erase Finset.univ := by
    ext S
    simp only [nontrivialCuts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
      Finset.nonempty_iff_ne_empty]
    tauto
  have hne : (Finset.univ : Finset (Fin k)) ≠ ∅ :=
    Finset.nonempty_iff_ne_empty.1 ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  rw [h1, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_finset,
    Fintype.card_fin]
  omega

/-- Ordered unordered-edge index set `{(u, v) | u < v}` on `Fin k`. -/
private def ltPairs (k : ℕ) : Finset (Fin k × Fin k) :=
  Finset.univ.filter fun p : Fin k × Fin k ↦ p.1 < p.2

/-- Total undirected edge weight `E(w) = ∑_{u < v} w(u, v)`. -/
private def totalEdgeWeight {k : ℕ} (w : Fin k → Fin k → ℝ) : ℝ :=
  ∑ p ∈ ltPairs k, w p.1 p.2

private theorem two_mul_totalEdgeWeight {k : ℕ} {w : Fin k → Fin k → ℝ}
    (hsym : ∀ x y, w x y = w y x) (hdiag : ∀ x, w x x = 0) :
    2 * totalEdgeWeight w = ∑ x : Fin k, graphCutWeight w {x} := by
  have hdeg : ∀ x : Fin k, graphCutWeight w {x} = ∑ y : Fin k, w x y := by
    intro x
    unfold graphCutWeight
    rw [Finset.sum_singleton]
    have hadd := Finset.add_sum_erase (Finset.univ : Finset (Fin k)) (fun y ↦ w x y)
      (Finset.mem_univ x)
    have hcompl : ({x} : Finset (Fin k))ᶜ = Finset.univ.erase x := by
      ext y; simp [ne_comm]
    rw [hdiag x, zero_add] at hadd
    rw [hcompl]
    exact hadd
  simp_rw [hdeg]
  have hgt : totalEdgeWeight w = ∑ p ∈ Finset.univ.filter (fun p : Fin k × Fin k ↦ p.2 < p.1),
      w p.1 p.2 := by
    unfold totalEdgeWeight ltPairs
    refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ hEq
      exact Prod.ext (congrArg Prod.snd hEq) (congrArg Prod.fst hEq)
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      exact ⟨(q.2, q.1), Finset.mem_filter.2 ⟨Finset.mem_univ _, hq⟩, rfl⟩
    · intro p _; exact hsym p.1 p.2
  have hdisj : Disjoint (ltPairs k) (Finset.univ.filter fun p : Fin k × Fin k ↦ p.2 < p.1) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [ltPairs, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact lt_asymm h1 h2
  have hsum_union : 2 * totalEdgeWeight w =
      ∑ p ∈ ltPairs k ∪ Finset.univ.filter (fun p : Fin k × Fin k ↦ p.2 < p.1), w p.1 p.2 := by
    rw [Finset.sum_union hdisj, two_mul]
    congr 1
  rw [hsum_union, ← Finset.sum_product']
  have huniv : (Finset.univ : Finset (Fin k)) ×ˢ (Finset.univ : Finset (Fin k)) = Finset.univ := by
    ext p; simp
  rw [huniv]
  refine (Finset.sum_subset (Finset.subset_univ _) fun p _ hp ↦ ?_)
  simp only [Finset.mem_union, ltPairs, Finset.mem_filter, Finset.mem_univ, true_and, not_or,
    not_lt] at hp
  have heq : p.1 = p.2 := le_antisymm hp.2 hp.1
  rw [heq, hdiag]

private theorem graphCutWeight_eq_sum_ltPairs {k : ℕ} {w : Fin k → Fin k → ℝ}
    (hsym : ∀ x y, w x y = w y x) (S : Finset (Fin k)) :
    graphCutWeight w S =
      ∑ p ∈ ltPairs k, if (p.1 ∈ S) = (p.2 ∈ S) then 0 else w p.1 p.2 := by
  have hsplit : ∑ p ∈ ltPairs k, (if (p.1 ∈ S) = (p.2 ∈ S) then 0 else w p.1 p.2) =
      (∑ p ∈ (ltPairs k).filter (fun p ↦ p.1 ∈ S ∧ p.2 ∉ S), w p.1 p.2) +
      (∑ p ∈ (ltPairs k).filter (fun p ↦ p.1 ∉ S ∧ p.2 ∈ S), w p.1 p.2) := by
    have hA : Disjoint ((ltPairs k).filter fun p ↦ p.1 ∈ S ∧ p.2 ∉ S)
        ((ltPairs k).filter fun p ↦ p.1 ∉ S ∧ p.2 ∈ S) := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      exact (Finset.mem_filter.1 h1).2.2 (Finset.mem_filter.1 h2).2.2
    rw [← Finset.sum_union hA]
    have hfilt : (ltPairs k).filter (fun p ↦ (p.1 ∈ S) ≠ (p.2 ∈ S)) =
        (ltPairs k).filter (fun p ↦ p.1 ∈ S ∧ p.2 ∉ S) ∪
        (ltPairs k).filter (fun p ↦ p.1 ∉ S ∧ p.2 ∈ S) := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter]
      by_cases h1 : p.1 ∈ S <;> by_cases h2 : p.2 ∈ S <;> simp [h1, h2]
    rw [← hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases h : (p.1 ∈ S) = (p.2 ∈ S) <;> simp [h]
  rw [hsplit]
  have hswap : ∑ p ∈ (ltPairs k).filter (fun p ↦ p.1 ∉ S ∧ p.2 ∈ S), w p.1 p.2 =
      ∑ p ∈ (S ×ˢ Sᶜ).filter (fun p : Fin k × Fin k ↦ p.2 < p.1), w p.1 p.2 := by
    refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [ltPairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
        Finset.mem_compl] at hp ⊢
      exact ⟨⟨hp.2.2, hp.2.1⟩, hp.1⟩
    · intro p₁ _ p₂ _ hEq
      exact Prod.ext (congrArg Prod.snd hEq) (congrArg Prod.fst hEq)
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at hq
      exact ⟨(q.2, q.1), Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hq.2⟩,
        hq.1.2, hq.1.1⟩, rfl⟩
    · intro p _; exact hsym p.1 p.2
  have h1 : (ltPairs k).filter (fun p ↦ p.1 ∈ S ∧ p.2 ∉ S) =
      (S ×ˢ Sᶜ).filter (fun p : Fin k × Fin k ↦ p.1 < p.2) := by
    ext p
    simp only [ltPairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      Finset.mem_compl]
    tauto
  rw [h1, hswap]
  have hdisj : Disjoint ((S ×ˢ Sᶜ).filter fun p : Fin k × Fin k ↦ p.1 < p.2)
      ((S ×ˢ Sᶜ).filter fun p : Fin k × Fin k ↦ p.2 < p.1) := by
    rw [Finset.disjoint_left]
    intro p ha hb
    exact lt_asymm (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2
  rw [← Finset.sum_union hdisj]
  have hunion : (S ×ˢ Sᶜ).filter (fun p : Fin k × Fin k ↦ p.1 < p.2) ∪
      (S ×ˢ Sᶜ).filter (fun p : Fin k × Fin k ↦ p.2 < p.1) = S ×ˢ Sᶜ := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_compl]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · rintro ⟨h1, h2⟩
      have hne : p.1 ≠ p.2 := fun hEq ↦ h2 (hEq ▸ h1)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨⟨h1, h2⟩, hlt⟩
      · exact Or.inr ⟨⟨h1, h2⟩, hgt⟩
  rw [hunion, Finset.sum_product]
  rfl

/-- Vertex contraction map `Fin (k + 1) → Fin k` merging `v` into `u` (for `u < v`). -/
private def contractMap {k : ℕ} {u v : Fin (k + 1)} (huv : u < v) (x : Fin (k + 1)) : Fin k :=
  if x = v then ⟨u.val, by omega⟩
  else if hlt : x.val < v.val then ⟨x.val, by omega⟩
  else ⟨x.val - 1, by omega⟩

private theorem contractMap_u_eq_v {k : ℕ} {u v : Fin (k + 1)} (huv : u < v) :
    contractMap huv u = contractMap huv v := by
  have hne : u ≠ v := ne_of_lt huv
  have hlt : u.val < v.val := huv
  simp [contractMap, hne, hlt]

private theorem contractMap_succAbove {k : ℕ} {u v : Fin (k + 1)} (huv : u < v) (y : Fin k) :
    contractMap huv (v.succAbove y) = y := by
  unfold contractMap
  have hne : v.succAbove y ≠ v := Fin.succAbove_ne v y
  simp only [hne, ↓reduceIte]
  by_cases hlt : y.castSucc < v
  · have hval : (v.succAbove y).val = y.val := by rw [Fin.succAbove_of_castSucc_lt _ _ hlt]; rfl
    have hlt' : (v.succAbove y).val < v.val := by rw [hval]; exact hlt
    simp only [hlt', ↓reduceDIte]
    exact Fin.ext hval
  · push Not at hlt
    have hval : (v.succAbove y).val = y.val + 1 := by
      rw [Fin.succAbove_of_le_castSucc _ _ hlt]; rfl
    have hnot : ¬ ((v.succAbove y).val < v.val) := by
      rw [hval]; have : v.val ≤ y.val := hlt; omega
    simp only [hnot, ↓reduceDIte]
    exact Fin.ext (by dsimp only; omega)

private theorem succAbove_contractMap {k : ℕ} {u v : Fin (k + 1)} (huv : u < v)
    {x : Fin (k + 1)} (hx : x ≠ v) :
    v.succAbove (contractMap huv x) = x := by
  unfold contractMap
  simp only [hx, ↓reduceIte]
  by_cases hlt : x.val < v.val
  · simp only [hlt, ↓reduceDIte]
    have hlt' : (⟨x.val, by omega⟩ : Fin k).castSucc < v := hlt
    rw [Fin.succAbove_of_castSucc_lt _ _ hlt']
    exact Fin.ext rfl
  · simp only [hlt, ↓reduceDIte]
    have hge : v ≤ (⟨x.val - 1, by omega⟩ : Fin k).castSucc := by
      change v.val ≤ x.val - 1
      have : x.val ≠ v.val := fun h ↦ hx (Fin.ext h)
      omega
    rw [Fin.succAbove_of_le_castSucc _ _ hge]
    apply Fin.ext
    change (x.val - 1) + 1 = x.val
    have : x.val ≠ v.val := fun h ↦ hx (Fin.ext h)
    omega

/-- Contracted edge weights on `Fin k` obtained by merging `v` into `u` (zeroing self-loops). -/
private def contractWeight {k : ℕ} {u v : Fin (k + 1)} (huv : u < v)
    (w : Fin (k + 1) → Fin (k + 1) → ℝ) (y z : Fin k) : ℝ :=
  if y = z then 0
  else
    ∑ x₁ ∈ Finset.univ.filter (fun x : Fin (k + 1) ↦ contractMap huv x = y),
      ∑ x₂ ∈ Finset.univ.filter (fun x : Fin (k + 1) ↦ contractMap huv x = z),
        w x₁ x₂

private theorem contractWeight_symm {k : ℕ} {u v : Fin (k + 1)} (huv : u < v)
    {w : Fin (k + 1) → Fin (k + 1) → ℝ} (hsym : ∀ x y, w x y = w y x) (y z : Fin k) :
    contractWeight huv w y z = contractWeight huv w z y := by
  unfold contractWeight
  by_cases hyz : y = z
  · subst hyz; simp
  · have hzy : z ≠ y := Ne.symm hyz
    simp only [hyz, hzy, ↓reduceIte]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₂ _ ↦ Finset.sum_congr rfl fun x₁ _ ↦ hsym x₁ x₂

private theorem contractWeight_nonneg {k : ℕ} {u v : Fin (k + 1)} (huv : u < v)
    {w : Fin (k + 1) → Fin (k + 1) → ℝ} (hnn : ∀ x y, 0 ≤ w x y) (y z : Fin k) :
    0 ≤ contractWeight huv w y z := by
  unfold contractWeight
  split_ifs
  · exact le_rfl
  · exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hnn _ _

private theorem contractWeight_diag {k : ℕ} {u v : Fin (k + 1)} (huv : u < v)
    (w : Fin (k + 1) → Fin (k + 1) → ℝ) (y : Fin k) :
    contractWeight huv w y y = 0 := by
  simp [contractWeight]

private theorem graphCutWeight_contractWeight {k : ℕ} {u v : Fin (k + 1)} (huv : u < v)
    (w : Fin (k + 1) → Fin (k + 1) → ℝ) (T : Finset (Fin k)) :
    graphCutWeight (contractWeight huv w) T =
      graphCutWeight w (Finset.univ.filter fun x : Fin (k + 1) ↦ contractMap huv x ∈ T) := by
  let S : Finset (Fin (k + 1)) := Finset.univ.filter fun x ↦ contractMap huv x ∈ T
  have hSc : Sᶜ = Finset.univ.filter fun x ↦ contractMap huv x ∈ Tᶜ := by
    ext x; simp [S]
  unfold graphCutWeight
  have hinner : ∀ y ∈ T, ∀ z ∈ Tᶜ,
      contractWeight huv w y z =
        ∑ x₁ ∈ Finset.univ.filter (fun x : Fin (k + 1) ↦ contractMap huv x = y),
          ∑ x₂ ∈ Finset.univ.filter (fun x : Fin (k + 1) ↦ contractMap huv x = z),
            w x₁ x₂ := by
    intro y hy z hz
    have hne : y ≠ z := fun hEq ↦ (Finset.mem_compl.1 hz) (hEq ▸ hy)
    simp [contractWeight, hne]
  calc
    ∑ y ∈ T, ∑ z ∈ Tᶜ, contractWeight huv w y z
        = ∑ y ∈ T, ∑ z ∈ Tᶜ,
            ∑ x₁ ∈ Finset.univ.filter (fun x ↦ contractMap huv x = y),
              ∑ x₂ ∈ Finset.univ.filter (fun x ↦ contractMap huv x = z), w x₁ x₂ :=
          Finset.sum_congr rfl fun y hy ↦ Finset.sum_congr rfl fun z hz ↦ hinner y hy z hz
    _ = ∑ y ∈ T, ∑ x₁ ∈ Finset.univ.filter (fun x ↦ contractMap huv x = y),
          ∑ z ∈ Tᶜ, ∑ x₂ ∈ Finset.univ.filter (fun x ↦ contractMap huv x = z), w x₁ x₂ := by
          refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_comm
    _ = ∑ x₁ ∈ S, ∑ z ∈ Tᶜ, ∑ x₂ ∈ Finset.univ.filter (fun x ↦ contractMap huv x = z), w x₁ x₂ := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := contractMap huv) (t := T)
            (fun x hx ↦ (Finset.mem_filter.1 hx).2)]
          refine Finset.sum_congr rfl fun y hy ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h ↦ ⟨h.symm ▸ hy, h⟩, fun h ↦ h.2⟩
    _ = ∑ x₁ ∈ S, ∑ x₂ ∈ Sᶜ, w x₁ x₂ := by
          refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
          rw [hSc]
          rw [← Finset.sum_fiberwise_of_maps_to (g := contractMap huv) (t := Tᶜ)
            (fun x hx ↦ (Finset.mem_filter.1 hx).2)]
          refine Finset.sum_congr rfl fun z hz ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h ↦ ⟨h.symm ▸ hz, h⟩, fun h ↦ h.2⟩

private theorem preimage_image_contractMap {k : ℕ} {u v : Fin (k + 1)} (huv : u < v)
    {S : Finset (Fin (k + 1))} (hsame : (u ∈ S) = (v ∈ S)) :
    (Finset.univ.filter fun x : Fin (k + 1) ↦
      contractMap huv x ∈ S.image (contractMap huv)) = S := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨x', hx'S, hEq⟩
    by_cases hxv : x = v
    · subst x
      by_cases hx'v : x' = v
      · exact hx'v ▸ hx'S
      · have hEq' : contractMap huv x' = contractMap huv u :=
          hEq.trans (contractMap_u_eq_v huv).symm
        have hx'u : x' = u := by
          have := congrArg v.succAbove hEq'
          rwa [succAbove_contractMap huv hx'v, succAbove_contractMap huv (ne_of_lt huv)] at this
        have huS : u ∈ S := hx'u ▸ hx'S
        exact hsame ▸ huS
    · by_cases hx'v : x' = v
      · subst x'
        have hEq' : contractMap huv u = contractMap huv x := (contractMap_u_eq_v huv).trans hEq
        have hux : u = x := by
          have := congrArg v.succAbove hEq'
          rwa [succAbove_contractMap huv (ne_of_lt huv), succAbove_contractMap huv hxv] at this
        have huS : u ∈ S := hsame.symm ▸ hx'S
        exact hux ▸ huS
      · have : x' = x := by
          have := congrArg v.succAbove hEq
          rwa [succAbove_contractMap huv hx'v, succAbove_contractMap huv hxv] at this
        exact this ▸ hx'S
  · intro hxS
    exact ⟨x, hxS, rfl⟩

private theorem image_preimage_contractMap {k : ℕ} {u v : Fin (k + 1)} (huv : u < v)
    (T : Finset (Fin k)) :
    (Finset.univ.filter fun x : Fin (k + 1) ↦ contractMap huv x ∈ T).image (contractMap huv) =
      T := by
  ext y
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact hx
  · intro hy
    exact ⟨v.succAbove y, by simpa [contractMap_succAbove] using hy, contractMap_succAbove huv y⟩

private theorem nontrivial_preimage_iff {k : ℕ} {u v : Fin (k + 1)} (huv : u < v)
    (T : Finset (Fin k)) :
    (Finset.univ.filter fun x : Fin (k + 1) ↦ contractMap huv x ∈ T) ∈ nontrivialCuts (k + 1) ↔
      T ∈ nontrivialCuts k := by
  simp only [nontrivialCuts, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨x, hx⟩, hne⟩
    refine ⟨⟨contractMap huv x, (Finset.mem_filter.1 hx).2⟩, fun hT ↦ hne ?_⟩
    ext z; simp [hT]
  · rintro ⟨⟨y, hy⟩, hne⟩
    refine ⟨⟨v.succAbove y, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      simpa [contractMap_succAbove] using hy⟩⟩, fun hS ↦ hne ?_⟩
    ext z
    simp only [Finset.mem_univ, iff_true]
    have hmem : v.succAbove z ∈
        Finset.univ.filter (fun x : Fin (k + 1) ↦ contractMap huv x ∈ T) :=
      hS.symm ▸ Finset.mem_univ _
    simpa [contractMap_succAbove] using (Finset.mem_filter.1 hmem).2

/-! ### Karger's contraction survival probability -/

/-- Probability that a cut `S` survives Karger's random contraction down to `2 * ℓ` vertices
(normalized uniformly over all `2^(2ℓ) - 2` nontrivial cuts at the stopping size). -/
private noncomputable def survProb (ℓ : ℕ) : ∀ {k : ℕ}, (Fin k → Fin k → ℝ) → Finset (Fin k) → ℝ
  | 0, _, _ => 0
  | k + 1, w, S =>
    if k + 1 ≤ 2 * ℓ then
      if S ∈ nontrivialCuts (k + 1) then ((2 ^ (k + 1) - 2 : ℕ) : ℝ)⁻¹ else 0
    else
      let E := totalEdgeWeight w
      if E = 0 then 0
      else E⁻¹ * ∑ p ∈ ltPairs (k + 1),
        if hlt : p.1 < p.2 then
          if (p.1 ∈ S) = (p.2 ∈ S) then
            w p.1 p.2 * survProb ℓ (contractWeight hlt w) (S.image (contractMap hlt))
          else 0
        else 0

private theorem sum_survProb_le_one {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {k : ℕ} (hk : 2 ≤ k) :
    ∀ (w : Fin k → Fin k → ℝ), (∀ x y, 0 ≤ w x y) →
      ∑ S ∈ nontrivialCuts k, survProb ℓ w S ≤ 1 := by
  induction k with
  | zero => omega
  | succ m ih =>
    intro w hnn
    by_cases hle : m + 1 ≤ 2 * ℓ
    · have hterm : ∀ S ∈ nontrivialCuts (m + 1),
          survProb ℓ w S = ((2 ^ (m + 1) - 2 : ℕ) : ℝ)⁻¹ := by
        intro S hS; dsimp only [survProb]; simp only [hle, ↓reduceIte, hS]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_nontrivialCuts hk, nsmul_eq_mul]
      have hpos : (0 : ℝ) < ((2 ^ (m + 1) - 2 : ℕ) : ℝ) := by
        have h4 : 4 ≤ 2 ^ (m + 1) := by
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) hk
        exact_mod_cast (show 0 < 2 ^ (m + 1) - 2 by omega)
      rw [mul_inv_cancel₀ (ne_of_gt hpos)]
    · have hm2 : 2 ≤ m := by omega
      by_cases hE0 : totalEdgeWeight w = 0
      · have h0 : ∀ S ∈ nontrivialCuts (m + 1), survProb ℓ w S = 0 := by
          intro S _; dsimp only [survProb]; simp [hle, hE0]
        rw [Finset.sum_congr rfl h0, Finset.sum_const_zero]
        norm_num
      · have hE_nn : 0 ≤ totalEdgeWeight w :=
          Finset.sum_nonneg fun p _ ↦ hnn p.1 p.2
        have hE_pos : 0 < totalEdgeWeight w := lt_of_le_of_ne hE_nn (Ne.symm hE0)
        have hterm : ∀ S ∈ nontrivialCuts (m + 1),
            survProb ℓ w S = (totalEdgeWeight w)⁻¹ * ∑ p ∈ ltPairs (m + 1),
              if hlt : p.1 < p.2 then
                if (p.1 ∈ S) = (p.2 ∈ S) then
                  w p.1 p.2 * survProb ℓ (contractWeight hlt w) (S.image (contractMap hlt))
                else 0
              else 0 := by
          intro S _; dsimp only [survProb]; simp only [hle, ↓reduceIte, hE0]
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_comm]
        have hinner : ∀ p ∈ ltPairs (m + 1),
            ∑ S ∈ nontrivialCuts (m + 1),
              (if hlt : p.1 < p.2 then
                if (p.1 ∈ S) = (p.2 ∈ S) then
                  w p.1 p.2 * survProb ℓ (contractWeight hlt w) (S.image (contractMap hlt))
                else 0
              else 0) ≤ w p.1 p.2 := by
          intro p hp
          have hlt : p.1 < p.2 := (Finset.mem_filter.1 hp).2
          simp only [hlt, ↓reduceDIte]
          rw [← Finset.sum_filter, ← Finset.mul_sum]
          have hbij :
              ∑ S ∈ (nontrivialCuts (m + 1)).filter (fun S ↦ (p.1 ∈ S) = (p.2 ∈ S)),
                survProb ℓ (contractWeight hlt w) (S.image (contractMap hlt)) =
              ∑ T ∈ nontrivialCuts m, survProb ℓ (contractWeight hlt w) T := by
            refine Finset.sum_bij (fun S _ ↦ S.image (contractMap hlt)) ?_ ?_ ?_ ?_
            · intro S hS
              rcases Finset.mem_filter.1 hS with ⟨hS_nt, hsame⟩
              rw [← nontrivial_preimage_iff hlt, preimage_image_contractMap hlt hsame]
              exact hS_nt
            · intro S₁ hS₁ S₂ hS₂ hEq
              rw [← preimage_image_contractMap hlt (Finset.mem_filter.1 hS₁).2,
                ← preimage_image_contractMap hlt (Finset.mem_filter.1 hS₂).2, hEq]
            · intro T hT
              let S := Finset.univ.filter fun x : Fin (m + 1) ↦ contractMap hlt x ∈ T
              have hsame : (p.1 ∈ S) = (p.2 ∈ S) := by
                simp only [S, Finset.mem_filter, Finset.mem_univ, true_and,
                  contractMap_u_eq_v hlt]
              refine ⟨S, Finset.mem_filter.2 ⟨(nontrivial_preimage_iff hlt T).2 hT, hsame⟩,
                image_preimage_contractMap hlt T⟩
            · intro _ _; rfl
          rw [hbij]
          calc
            w p.1 p.2 * ∑ T ∈ nontrivialCuts m, survProb ℓ (contractWeight hlt w) T
                ≤ w p.1 p.2 * 1 :=
                  mul_le_mul_of_nonneg_left
                    (ih hm2 (contractWeight hlt w) (contractWeight_nonneg hlt hnn)) (hnn p.1 p.2)
            _ = w p.1 p.2 := mul_one _
        calc
          (totalEdgeWeight w)⁻¹ * ∑ p ∈ ltPairs (m + 1),
                ∑ S ∈ nontrivialCuts (m + 1),
                  (if hlt : p.1 < p.2 then
                    if (p.1 ∈ S) = (p.2 ∈ S) then
                      w p.1 p.2 * survProb ℓ (contractWeight hlt w) (S.image (contractMap hlt))
                    else 0
                  else 0)
              ≤ (totalEdgeWeight w)⁻¹ * ∑ p ∈ ltPairs (m + 1), w p.1 p.2 :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum hinner)
                  (inv_nonneg.2 (le_of_lt hE_pos))
          _ = (totalEdgeWeight w)⁻¹ * totalEdgeWeight w := rfl
          _ = 1 := inv_mul_cancel₀ (ne_of_gt hE_pos)

private theorem survProb_ge_of_near_min_cut {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {k : ℕ} (hk : 2 * ℓ ≤ k) :
    ∀ {w : Fin k → Fin k → ℝ} {c : ℝ}, 0 < c →
      (∀ x y, w x y = w y x) → (∀ x y, 0 ≤ w x y) → (∀ x, w x x = 0) →
      (∀ U ∈ nontrivialCuts k, c ≤ graphCutWeight w U) →
      ∀ S ∈ nontrivialCuts k, graphCutWeight w S ≤ (ℓ : ℝ) * c →
        ((Nat.choose k (2 * ℓ) : ℝ) * ((2 ^ (2 * ℓ) - 2 : ℕ) : ℝ))⁻¹ ≤ survProb ℓ w S := by
  induction k with
  | zero => omega
  | succ m ih =>
    intro w c hc hsym hnn hdiag hmin S hS hScut
    by_cases hle : m + 1 ≤ 2 * ℓ
    · have heq : m + 1 = 2 * ℓ := by omega
      dsimp only [survProb]
      simp only [hle, ↓reduceIte, hS]
      rw [heq, Nat.choose_self, Nat.cast_one, one_mul]
    · have hm_ge : 2 * ℓ ≤ m := by omega
      have h2m : 2 ≤ m := by omega
      -- Every vertex `{x}` is a nontrivial cut (since `m + 1 ≥ 3`), so `2 E ≥ (m + 1) c`.
      have hE_ge : ((m + 1 : ℕ) : ℝ) * c / 2 ≤ totalEdgeWeight w := by
        have h2E := two_mul_totalEdgeWeight hsym hdiag
        have hsum_ge : ((m + 1 : ℕ) : ℝ) * c ≤ ∑ x : Fin (m + 1), graphCutWeight w {x} := by
          calc
            ((m + 1 : ℕ) : ℝ) * c = ∑ _x : Fin (m + 1), c := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            _ ≤ ∑ x : Fin (m + 1), graphCutWeight w {x} := by
              refine Finset.sum_le_sum fun x _ ↦ hmin {x} ?_
              simp only [nontrivialCuts, Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨Finset.singleton_nonempty x, fun hEq ↦ ?_⟩
              have hcard := congrArg Finset.card hEq
              rw [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at hcard
              omega
        linarith
      have hE_pos : 0 < totalEdgeWeight w := by
        have h1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) * c / 2 := by positivity
        linarith
      have hE0 : totalEdgeWeight w ≠ 0 := ne_of_gt hE_pos
      unfold survProb
      simp only [hle, ↓reduceIte, hE0]
      -- Total weight of non-crossing edges equals `E - graphCutWeight w S`.
      have hnoncross_sum :
          ∑ p ∈ ltPairs (m + 1), (if (p.1 ∈ S) = (p.2 ∈ S) then w p.1 p.2 else 0) =
            totalEdgeWeight w - graphCutWeight w S := by
        rw [graphCutWeight_eq_sum_ltPairs hsym S]
        unfold totalEdgeWeight
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        by_cases h : (p.1 ∈ S) = (p.2 ∈ S) <;> simp [h]
      set B : ℝ := ((Nat.choose m (2 * ℓ) : ℝ) * ((2 ^ (2 * ℓ) - 2 : ℕ) : ℝ))⁻¹
      have hB_pos : 0 < B := by
        have hc_pos : 0 < Nat.choose m (2 * ℓ) := Nat.choose_pos hm_ge
        have h4 : 4 ≤ 2 ^ (2 * ℓ) := by
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ (2 * ℓ) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have hp_pos : (0 : ℝ) < ((2 ^ (2 * ℓ) - 2 : ℕ) : ℝ) := by
          exact_mod_cast (show 0 < 2 ^ (2 * ℓ) - 2 by omega)
        have hc_posR : (0 : ℝ) < (Nat.choose m (2 * ℓ) : ℝ) := by exact_mod_cast hc_pos
        positivity
      have hterm_ge : ∀ p ∈ ltPairs (m + 1),
          (if (p.1 ∈ S) = (p.2 ∈ S) then w p.1 p.2 else 0) * B ≤
            if hlt : p.1 < p.2 then
              if (p.1 ∈ S) = (p.2 ∈ S) then
                w p.1 p.2 * survProb ℓ (contractWeight hlt w) (S.image (contractMap hlt))
              else 0
            else 0 := by
        intro p hp
        have hlt : p.1 < p.2 := (Finset.mem_filter.1 hp).2
        simp only [hlt, ↓reduceDIte]
        by_cases hsame : (p.1 ∈ S) = (p.2 ∈ S)
        · simp only [hsame, ↓reduceIte]
          refine mul_le_mul_of_nonneg_left ?_ (hnn p.1 p.2)
          have hmin' : ∀ U ∈ nontrivialCuts m, c ≤ graphCutWeight (contractWeight hlt w) U := by
            intro U hU
            rw [graphCutWeight_contractWeight]
            exact hmin _ ((nontrivial_preimage_iff hlt U).2 hU)
          have hS' : S.image (contractMap hlt) ∈ nontrivialCuts m := by
            rw [← nontrivial_preimage_iff hlt, preimage_image_contractMap hlt hsame]
            exact hS
          have hcut' : graphCutWeight (contractWeight hlt w) (S.image (contractMap hlt)) ≤
              (ℓ : ℝ) * c := by
            rw [graphCutWeight_contractWeight, preimage_image_contractMap hlt hsame]
            exact hScut
          exact ih hm_ge hc (contractWeight_symm hlt hsym) (contractWeight_nonneg hlt hnn)
            (contractWeight_diag hlt w) hmin' _ hS' hcut'
        · simp [hsame]
      have hratio : ((m + 1 - 2 * ℓ : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) ≤
          (totalEdgeWeight w)⁻¹ * (totalEdgeWeight w - graphCutWeight w S) := by
        have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        have hsub : ((m + 1 - 2 * ℓ : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) - 2 * (ℓ : ℝ) := by
          have : m + 1 - 2 * ℓ + 2 * ℓ = m + 1 := by omega
          have hcast : ((m + 1 - 2 * ℓ : ℕ) : ℝ) + ((2 * ℓ : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) := by
            exact_mod_cast this
          have h2l : ((2 * ℓ : ℕ) : ℝ) = 2 * (ℓ : ℝ) := by push_cast; rfl
          linarith
        rw [hsub, inv_mul_eq_div, div_le_div_iff₀ hm1_pos hE_pos]
        nlinarith
      have hchoose_id : ((m + 1 - 2 * ℓ : ℕ) : ℝ) * (Nat.choose (m + 1) (2 * ℓ) : ℝ) =
          ((m + 1 : ℕ) : ℝ) * (Nat.choose m (2 * ℓ) : ℝ) := by
        have hnat : (m + 1 - 2 * ℓ) * Nat.choose (m + 1) (2 * ℓ) =
            (m + 1) * Nat.choose m (2 * ℓ) := by
          have hden_pos : 0 < Nat.factorial (2 * ℓ) * Nat.factorial (m - 2 * ℓ) :=
            Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
          apply Nat.eq_of_mul_eq_mul_right hden_pos
          have hsub_succ : m + 1 - 2 * ℓ = (m - 2 * ℓ) + 1 := by omega
          have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : 2 * ℓ ≤ m + 1)
          have h2 := Nat.choose_mul_factorial_mul_factorial hm_ge
          calc
            (m + 1 - 2 * ℓ) * Nat.choose (m + 1) (2 * ℓ) *
                (Nat.factorial (2 * ℓ) * Nat.factorial (m - 2 * ℓ))
                = Nat.choose (m + 1) (2 * ℓ) * Nat.factorial (2 * ℓ) *
                    (((m - 2 * ℓ) + 1) * Nat.factorial (m - 2 * ℓ)) := by rw [hsub_succ]; ring
            _ = Nat.choose (m + 1) (2 * ℓ) * Nat.factorial (2 * ℓ) *
                    Nat.factorial (m + 1 - 2 * ℓ) := by rw [hsub_succ, Nat.factorial_succ]
            _ = Nat.factorial (m + 1) := h1
            _ = (m + 1) * Nat.factorial m := Nat.factorial_succ m
            _ = (m + 1) * (Nat.choose m (2 * ℓ) * Nat.factorial (2 * ℓ) *
                    Nat.factorial (m - 2 * ℓ)) := by rw [h2]
            _ = (m + 1) * Nat.choose m (2 * ℓ) *
                    (Nat.factorial (2 * ℓ) * Nat.factorial (m - 2 * ℓ)) := by ring
        exact_mod_cast hnat
      have hB_step :
          ((Nat.choose (m + 1) (2 * ℓ) : ℝ) * ((2 ^ (2 * ℓ) - 2 : ℕ) : ℝ))⁻¹ =
            (((m + 1 - 2 * ℓ : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) * B := by
        dsimp only [B]
        have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hcm_ne : (Nat.choose m (2 * ℓ) : ℝ) ≠ 0 := by
          exact_mod_cast (Nat.choose_pos hm_ge).ne'
        have hcm1_ne : (Nat.choose (m + 1) (2 * ℓ) : ℝ) ≠ 0 := by
          exact_mod_cast (Nat.choose_pos (by omega : 2 * ℓ ≤ m + 1)).ne'
        have h4 : 4 ≤ 2 ^ (2 * ℓ) := by
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ (2 * ℓ) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have hp_ne : ((2 ^ (2 * ℓ) - 2 : ℕ) : ℝ) ≠ 0 := by
          exact_mod_cast (show 2 ^ (2 * ℓ) - 2 ≠ 0 by omega)
        field_simp [hm1_ne, hcm_ne, hcm1_ne, hp_ne]
        linarith
      calc
        ((Nat.choose (m + 1) (2 * ℓ) : ℝ) * ((2 ^ (2 * ℓ) - 2 : ℕ) : ℝ))⁻¹
            = (((m + 1 - 2 * ℓ : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) * B := hB_step
        _ ≤ ((totalEdgeWeight w)⁻¹ * (totalEdgeWeight w - graphCutWeight w S)) * B :=
              mul_le_mul_of_nonneg_right hratio (le_of_lt hB_pos)
        _ = (totalEdgeWeight w)⁻¹ *
              ∑ p ∈ ltPairs (m + 1), (if (p.1 ∈ S) = (p.2 ∈ S) then w p.1 p.2 else 0) * B := by
              rw [← Finset.sum_mul, hnoncross_sum, mul_assoc]
        _ ≤ (totalEdgeWeight w)⁻¹ * ∑ p ∈ ltPairs (m + 1),
              if hlt : p.1 < p.2 then
                if (p.1 ∈ S) = (p.2 ∈ S) then
                  w p.1 p.2 * survProb ℓ (contractWeight hlt w) (S.image (contractMap hlt))
                else 0
              else 0 :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_ge)
                (inv_nonneg.2 (le_of_lt hE_pos))

/-! ### Numeric factorial / binomial inequality and main theorem -/

private theorem two_pow_two_mul_le_factorial {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    2 ^ (2 * ℓ) ≤ Nat.factorial (2 * ℓ) := by
  induction ℓ with
  | zero => omega
  | succ m ih =>
    by_cases hm : m < 2
    · have : m = 1 := by omega
      subst this; norm_num [Nat.factorial]
    · push Not at hm
      have hprev := ih hm
      have h1 : 2 ^ (2 * (m + 1)) = 4 * 2 ^ (2 * m) := by
        rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]; ring
      have h2 : Nat.factorial (2 * (m + 1)) =
          (2 * m + 2) * (2 * m + 1) * Nat.factorial (2 * m) := by
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
        ring
      rw [h1, h2]
      have h4 : 4 ≤ (2 * m + 2) * (2 * m + 1) := by nlinarith
      exact Nat.mul_le_mul h4 hprev

private theorem choose_mul_pow_sub_two_le (k ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    Nat.choose k (2 * ℓ) * (2 ^ (2 * ℓ) - 2) ≤ k ^ (2 * ℓ) := by
  by_cases hℓ1 : ℓ = 1
  · subst hℓ1
    have h2 : 2 ^ (2 * 1) - 2 = 2 := by norm_num
    rw [h2, mul_one, Nat.choose_two_right]
    have hmul : k * (k - 1) / 2 * 2 ≤ k * (k - 1) := Nat.div_mul_le_self _ 2
    have hsq : k * (k - 1) ≤ k ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul_left k (Nat.sub_le k 1)
    exact le_trans hmul hsq
  · have hℓ2 : 2 ≤ ℓ := by omega
    have hfac := two_pow_two_mul_le_factorial hℓ2
    have hsub : 2 ^ (2 * ℓ) - 2 ≤ Nat.factorial (2 * ℓ) := le_trans (Nat.sub_le _ 2) hfac
    calc
      Nat.choose k (2 * ℓ) * (2 ^ (2 * ℓ) - 2)
          ≤ Nat.choose k (2 * ℓ) * Nat.factorial (2 * ℓ) := Nat.mul_le_mul_left _ hsub
      _ = Nat.factorial (2 * ℓ) * Nat.choose k (2 * ℓ) := mul_comm _ _
      _ = Nat.descFactorial k (2 * ℓ) := (Nat.descFactorial_eq_factorial_mul_choose k (2 * ℓ)).symm
      _ ≤ k ^ (2 * ℓ) := Nat.descFactorial_le_pow k (2 * ℓ)

/-- Karger's near-minimum cut counting theorem (`Kar93`; `main.tex:593-595, 603`): in any
real-weighted undirected graph `w` on `k ≥ 2` vertices whose minimum nontrivial cut has weight
at least `c > 0`, for every integer `ℓ ≥ 1`, at most `k ^ (2 * ℓ)` nontrivial subsets
`S : Finset (Fin k)` satisfy `graphCutWeight w S ≤ ℓ * c`. -/
theorem card_near_min_cuts_le {k ℓ : ℕ} (hk : 2 ≤ k) (hℓ : 1 ≤ ℓ)
    {w : Fin k → Fin k → ℝ} {c : ℝ} (hc : 0 < c)
    (hsym : ∀ x y, w x y = w y x) (hnn : ∀ x y, 0 ≤ w x y) (hdiag : ∀ x, w x x = 0)
    (hmin : ∀ U ∈ nontrivialCuts k, c ≤ graphCutWeight w U) :
    ((nontrivialCuts k).filter fun S ↦ graphCutWeight w S ≤ (ℓ : ℝ) * c).card ≤ k ^ (2 * ℓ) := by
  by_cases hk2ℓ : k < 2 * ℓ
  · calc
      ((nontrivialCuts k).filter fun S ↦ graphCutWeight w S ≤ (ℓ : ℝ) * c).card
          ≤ (nontrivialCuts k).card := Finset.card_filter_le _ _
      _ = 2 ^ k - 2 := card_nontrivialCuts hk
      _ ≤ 2 ^ k := Nat.sub_le _ _
      _ ≤ 2 ^ (2 * ℓ) := Nat.pow_le_pow_right (by norm_num) (le_of_lt hk2ℓ)
      _ ≤ k ^ (2 * ℓ) := Nat.pow_le_pow_left hk (2 * ℓ)
  · push Not at hk2ℓ
    let Near := (nontrivialCuts k).filter fun S ↦ graphCutWeight w S ≤ (ℓ : ℝ) * c
    set M : ℕ := Nat.choose k (2 * ℓ) * (2 ^ (2 * ℓ) - 2)
    have hM_pos : (0 : ℝ) < (M : ℝ) := by
      have hc_pos : 0 < Nat.choose k (2 * ℓ) := Nat.choose_pos hk2ℓ
      have h4 : 4 ≤ 2 ^ (2 * ℓ) := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (2 * ℓ) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hsub_pos : 0 < 2 ^ (2 * ℓ) - 2 := by omega
      exact_mod_cast Nat.mul_pos hc_pos hsub_pos
    have hM_cast : (M : ℝ) = (Nat.choose k (2 * ℓ) : ℝ) * ((2 ^ (2 * ℓ) - 2 : ℕ) : ℝ) := by
      exact_mod_cast rfl
    have hsurv_nn : ∀ S ∈ nontrivialCuts k, 0 ≤ survProb ℓ w S := by
      -- Prove nonnegativity of `survProb` for all `k` and nonnegative `w`.
      have hgen : ∀ {m : ℕ} (w' : Fin m → Fin m → ℝ), (∀ x y, 0 ≤ w' x y) →
          ∀ U : Finset (Fin m), 0 ≤ survProb ℓ w' U := by
        intro m
        induction m with
        | zero => intro _ _ _; unfold survProb; exact le_rfl
        | succ m' ihm =>
          intro w' hnn' U
          dsimp only [survProb]
          by_cases hle : m' + 1 ≤ 2 * ℓ
          · simp only [hle, ↓reduceIte]
            split_ifs
            · positivity
            · exact le_rfl
          · simp only [hle, ↓reduceIte]
            by_cases hE : totalEdgeWeight w' = 0
            · simp only [hE, ↓reduceIte]; exact le_rfl
            · simp only [hE, ↓reduceIte]
              refine mul_nonneg (inv_nonneg.2 (Finset.sum_nonneg fun p _ ↦ hnn' p.1 p.2))
                (Finset.sum_nonneg fun p _ ↦ ?_)
              split_ifs with hlt hsame
              · exact mul_nonneg (hnn' p.1 p.2)
                  (ihm (contractWeight hlt w') (contractWeight_nonneg hlt hnn') _)
              · exact le_rfl
              · exact le_rfl
      intro S _
      exact hgen w hnn S
    have hsum_ge : (Near.card : ℝ) * (M : ℝ)⁻¹ ≤ 1 := by
      calc
        (Near.card : ℝ) * (M : ℝ)⁻¹ = ∑ _S ∈ Near, (M : ℝ)⁻¹ := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ S ∈ Near, survProb ℓ w S := by
              refine Finset.sum_le_sum fun S hS ↦ ?_
              rcases Finset.mem_filter.1 hS with ⟨hS_nt, hS_cut⟩
              rw [hM_cast]
              exact survProb_ge_of_near_min_cut hℓ hk2ℓ hc hsym hnn hdiag hmin S hS_nt hS_cut
        _ ≤ ∑ S ∈ nontrivialCuts k, survProb ℓ w S :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun S hS _ ↦ hsurv_nn S hS
        _ ≤ 1 := sum_survProb_le_one hℓ hk w hnn
    have hcard_le_M : Near.card ≤ M := by
      have hreal : (Near.card : ℝ) ≤ (M : ℝ) := by
        have := mul_le_mul_of_nonneg_right hsum_ge (le_of_lt hM_pos)
        rwa [mul_assoc, inv_mul_cancel₀ (ne_of_gt hM_pos), mul_one, one_mul] at this
      exact_mod_cast hreal
    exact le_trans hcard_le_M (choose_mul_pow_sub_two_le k ℓ hℓ)

/-- Transfer of `card_near_min_cuts_le` to an arbitrary finite subset `C : Finset α` with
`2 ≤ C.card` and symmetric nonnegative edge weight `w : α → α → ℝ` (`w x x = 0`). -/
theorem card_near_min_cuts_on_finset_le {α : Type*} [DecidableEq α]
    {C : Finset α} (hC : 2 ≤ C.card) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {w : α → α → ℝ} {c : ℝ} (hc : 0 < c)
    (hsym : ∀ x y, w x y = w y x) (hnn : ∀ x y, 0 ≤ w x y) (hdiag : ∀ x, w x x = 0)
    (hmin : ∀ S ∈ C.powerset, S.Nonempty → S ≠ C →
      c ≤ ∑ x ∈ S, ∑ y ∈ C \ S, w x y) :
    (C.powerset.filter fun S ↦ S.Nonempty ∧ S ≠ C ∧
      ∑ x ∈ S, ∑ y ∈ C \ S, w x y ≤ (ℓ : ℝ) * c).card ≤ C.card ^ (2 * ℓ) := by
  let e : Fin C.card ≃ C := (Fintype.equivFinOfCardEq (Fintype.card_coe C)).symm
  let w' : Fin C.card → Fin C.card → ℝ := fun i j ↦ w (e i).val (e j).val
  have hcut_eq : ∀ U : Finset (Fin C.card),
      graphCutWeight w' U =
        ∑ x ∈ U.image (fun i ↦ (e i).val), ∑ y ∈ C \ U.image (fun i ↦ (e i).val), w x y := by
    intro U
    unfold graphCutWeight
    have hinj : Function.Injective (fun i : Fin C.card ↦ (e i).val) :=
      Subtype.val_injective.comp e.injective
    have hcompl_img : C \ U.image (fun i ↦ (e i).val) = Uᶜ.image (fun i ↦ (e i).val) := by
      ext y
      simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_compl]
      constructor
      · rintro ⟨hyC, hnot⟩
        refine ⟨e.symm ⟨y, hyC⟩, ?_, by simp⟩
        intro hmem
        exact hnot ⟨e.symm ⟨y, hyC⟩, hmem, by simp⟩
      · rintro ⟨j, hj, rfl⟩
        refine ⟨(e j).property, ?_⟩
        rintro ⟨i, hi, hEq⟩
        exact hj (hinj hEq ▸ hi)
    rw [hcompl_img, Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
  have hmin' : ∀ U ∈ nontrivialCuts C.card, c ≤ graphCutWeight w' U := by
    intro U hU
    rw [hcut_eq U]
    rcases (Finset.mem_filter.1 hU).2 with ⟨hUne, hUne_univ⟩
    have hsub : U.image (fun i ↦ (e i).val) ⊆ C := by
      intro x hx
      rcases Finset.mem_image.1 hx with ⟨i, _, rfl⟩
      exact (e i).property
    have hne : U.image (fun i ↦ (e i).val) ≠ C := by
      intro hEq
      apply hUne_univ
      ext i
      simp only [Finset.mem_univ, iff_true]
      have hmem : (e i).val ∈ U.image (fun j ↦ (e j).val) := hEq.symm ▸ (e i).property
      rcases Finset.mem_image.1 hmem with ⟨j, hj, hji⟩
      have : j = i := e.injective (Subtype.ext hji)
      exact this ▸ hj
    exact hmin _ (Finset.mem_powerset.2 hsub) (hUne.image _) hne
  have hbij :
      (C.powerset.filter fun S ↦ S.Nonempty ∧ S ≠ C ∧
        ∑ x ∈ S, ∑ y ∈ C \ S, w x y ≤ (ℓ : ℝ) * c).card =
      ((nontrivialCuts C.card).filter fun U ↦ graphCutWeight w' U ≤ (ℓ : ℝ) * c).card := by
    have hinj : Function.Injective (fun i : Fin C.card ↦ (e i).val) :=
      Subtype.val_injective.comp e.injective
    refine Finset.card_bij
      (fun S _ ↦ Finset.univ.filter fun i : Fin C.card ↦ (e i).val ∈ S) ?_ ?_ ?_
    · intro S hS
      rcases Finset.mem_filter.1 hS with ⟨hSp, hSne, hSneC, hScut⟩
      have hSsub : S ⊆ C := Finset.mem_powerset.1 hSp
      let U := Finset.univ.filter fun i : Fin C.card ↦ (e i).val ∈ S
      have hUimg : U.image (fun i ↦ (e i).val) = S := by
        ext x
        simp only [U, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact hi
        · intro hxS
          exact ⟨e.symm ⟨x, hSsub hxS⟩, by simpa using hxS, by simp⟩
      refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
      · rcases hSne with ⟨x, hxS⟩
        exact ⟨e.symm ⟨x, hSsub hxS⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using hxS⟩⟩
      · intro hUuniv
        apply hSneC
        have hUuniv' : U = Finset.univ := hUuniv
        rw [← hUimg, hUuniv']
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).property, fun hxC ↦ ⟨e.symm ⟨x, hxC⟩, by simp⟩⟩
      · rw [hcut_eq U, hUimg]; exact hScut
    · intro S₁ hS₁ S₂ hS₂ hEq
      have h1 : S₁ ⊆ C := Finset.mem_powerset.1 (Finset.mem_filter.1 hS₁).1
      have h2 : S₂ ⊆ C := Finset.mem_powerset.1 (Finset.mem_filter.1 hS₂).1
      ext x
      by_cases hxC : x ∈ C
      · have := Finset.ext_iff.1 hEq (e.symm ⟨x, hxC⟩)
        simpa using this
      · exact ⟨fun h ↦ absurd (h1 h) hxC, fun h ↦ absurd (h2 h) hxC⟩
    · intro U hU
      rcases Finset.mem_filter.1 hU with ⟨hUnt, hUcut⟩
      rcases (Finset.mem_filter.1 hUnt).2 with ⟨hUne, hUne_univ⟩
      let S := U.image (fun i ↦ (e i).val)
      have hsub : S ⊆ C := by
        intro x hx; rcases Finset.mem_image.1 hx with ⟨i, _, rfl⟩; exact (e i).property
      have hSneC : S ≠ C := by
        intro hEq; apply hUne_univ; ext i; simp only [Finset.mem_univ, iff_true]
        have hm : (e i).val ∈ S := hEq.symm ▸ (e i).property
        rcases Finset.mem_image.1 hm with ⟨j, hj, hji⟩
        exact hinj hji ▸ hj
      refine ⟨S, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hsub, hUne.image _, hSneC, ?_⟩, ?_⟩
      · rw [← hcut_eq U]; exact hUcut
      · ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, Finset.mem_image]
        exact ⟨fun ⟨j, hj, hji⟩ ↦ hinj hji ▸ hj, fun hi ↦ ⟨i, hi, rfl⟩⟩
  rw [hbij]
  exact card_near_min_cuts_le hC hℓ hc (fun _ _ ↦ hsym _ _) (fun _ _ ↦ hnn _ _)
    (fun _ ↦ hdiag _) hmin'

/-- Superadditivity of integer powers `d ≥ 1` on nonnegative integers:
`∑ i ∈ I, (f i) ^ d ≤ (∑ i ∈ I, f i) ^ d` (used to sum Karger's bound over connected
components: `∑_i |C_i|^{2ℓ} ≤ (2n)^{2ℓ}`). -/
theorem sum_pow_le_pow_sum {ι : Type*} (I : Finset ι) (f : ι → ℕ) {d : ℕ} (hd : 1 ≤ d) :
    ∑ i ∈ I, (f i) ^ d ≤ (∑ i ∈ I, f i) ^ d := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [Nat.zero_pow (by omega : 0 < d)]
  | @insert a I ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hadd : ∀ x y : ℕ, x ^ d + y ^ d ≤ (x + y) ^ d := by
      intro x y
      have h1 : ∀ m : ℕ, x ^ (m + 1) + y ^ (m + 1) ≤ (x + y) ^ (m + 1) := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [pow_succ, pow_succ, pow_succ]
          calc
            x ^ (m + 1) * x + y ^ (m + 1) * y
                ≤ x ^ (m + 1) * (x + y) + y ^ (m + 1) * (x + y) :=
                  Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_add_right x y))
                    (Nat.mul_le_mul_left _ (Nat.le_add_left y x))
            _ = (x ^ (m + 1) + y ^ (m + 1)) * (x + y) := by ring
            _ ≤ (x + y) ^ (m + 1) * (x + y) := Nat.mul_le_mul_right _ ihm
      rcases Nat.exists_eq_add_of_le' hd with ⟨m, rfl⟩
      exact h1 m
    exact le_trans (Nat.add_le_add_left ih _) (hadd (f a) (∑ i ∈ I, f i))

end Papers.arxiv_2305_12119

end
