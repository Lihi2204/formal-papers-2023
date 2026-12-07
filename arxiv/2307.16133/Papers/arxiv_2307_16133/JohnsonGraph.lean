module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingwen Wang, Ying Jiang, Shiguang Feng,
   Lvzhou Li, "Universal approach to deterministic spatial search via alternating quantum
   walks", arXiv:2307.16133v4, https://arxiv.org/abs/2307.16133. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.JohnsonMetric
public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import PaperLib.Combinatorics.SpectralGraph.JohnsonSpectrum
public import Papers.arxiv_2307_16133.SearchFramework

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic Spatial Search on Johnson Graphs (Theorem 2)

Formalizes Theorem 2 (`main.tex:368-375`) from Wang, Jiang, Feng, and Li
(`arXiv:2307.16133v4`) unconditionally under standard Lean axioms, reusing `PaperLib`'s
`SimpleGraph.johnsonGraph`, `SimpleGraph.connected_johnsonGraph`,
`SimpleGraph.exists_perm_johnsonGraphIso_apply`, and `SimpleGraph.JohnsonSpectrum` API.

## Main definitions

* `Papers.arxiv_2307_16133.KSubset`: the finite type `{ s : Finset (Fin n) // s.card = k }` of
  `k`-subsets of `Fin n`, with cardinality `n.choose k`.
* `Papers.arxiv_2307_16133.johnsonGraph`: alias for `SimpleGraph.johnsonGraph (Fin n) k` on
  `KSubset n k` (`main.tex:365`).

## Main results

* `Papers.arxiv_2307_16133.connected_johnsonGraph`: `J(n, k)` is connected for all `k ≤ n`.
* `Papers.arxiv_2307_16133.isVertexTransitive_johnsonGraph`: `J(n, k)` is vertex-transitive.
* `Papers.arxiv_2307_16133.lapMatrix_johnsonGraph_eigenvalues`: for `1 ≤ k` and `2 * k ≤ n`,
  the Laplacian eigenvalues of `J(n, k)` are exactly `μ_ℓ = ℓ * (n + 1 - ℓ)` (`0 ≤ ℓ ≤ k`) with
  exact multiplicities `m_0 = 1` and `m_ℓ = n.choose ℓ - n.choose (ℓ - 1)` for `1 ≤ ℓ ≤ k`.
* `Papers.arxiv_2307_16133.theorem2_johnsonGraph`: **Theorem 2**: for every
  fixed `k ≥ 1`, there exist `C > 0` (`C = 5 ^ k / 2`) and `n₀` (`n₀ = 6 * k`) such that for every
  `n ≥ n₀`, there exist marked-vertex-independent parameters `(p, γ, θ, t)` with
  `p ≤ C * √(n.choose k)` such that `altSearchProd` deterministically finds any marked vertex
  `m : KSubset n k` from `|s⟩` with measurement probability `1`.
-/

public section

open scoped BigOperators ComplexConjugate Matrix InnerProductSpace
open Cslib.Quantum

namespace Papers.arxiv_2307_16133

/-! ### 1. Johnson Graph Definition, Cardinality, Connectedness, and Vertex-Transitivity -/

section JohnsonBasics

/-- The type of `k`-element subsets of `Fin n` (`main.tex:365`). -/
abbrev KSubset (n k : ℕ) : Type :=
  { s : Finset (Fin n) // s.card = k }

/-- Cardinality of `KSubset n k` equals `n.choose k`. -/
theorem card_kSubset (n k : ℕ) : Fintype.card (KSubset n k) = n.choose k := by
  simp [KSubset]

/-- The Johnson graph `J(n, k)` (`main.tex:365`), reusing `PaperLib`'s
`SimpleGraph.johnsonGraph (Fin n) k`. -/
abbrev johnsonGraph (n k : ℕ) : SimpleGraph (KSubset n k) :=
  SimpleGraph.johnsonGraph (Fin n) k

/-- Adjacency criterion for `johnsonGraph n k`. -/
theorem johnsonGraph_adj_iff (n k : ℕ) (s t : KSubset n k) :
    (johnsonGraph n k).Adj s t ↔ (s.val ∩ t.val).card + 1 = k :=
  SimpleGraph.johnsonGraph_adj k s t

/-- Swap characterization of Johnson adjacency: `s` and `t` are adjacent iff `t` is obtained from
`s` by removing one element `x ∈ s` and inserting one element `y ∉ s`. -/
theorem johnsonGraph_adj_iff_exists_swap {n k : ℕ} (s t : KSubset n k) :
    (johnsonGraph n k).Adj s t ↔
      ∃ x ∈ s.val, ∃ y ∉ s.val, t.val = insert y (s.val.erase x) := by
  rw [johnsonGraph_adj_iff]
  constructor
  · intro h
    have hsd : (s.val \ t.val).card = 1 := by
      have hs := Finset.card_sdiff_add_card_inter s.val t.val
      rw [s.property] at hs; omega
    have htd : (t.val \ s.val).card = 1 := by
      have ht := Finset.card_sdiff_add_card_inter t.val s.val
      rw [Finset.inter_comm, t.property] at ht; omega
    obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hsd
    obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp htd
    have hx_mem : x ∈ s.val \ t.val := by rw [hx_eq]; simp
    have hy_mem : y ∈ t.val \ s.val := by rw [hy_eq]; simp
    refine ⟨x, (Finset.mem_sdiff.mp hx_mem).1, y, (Finset.mem_sdiff.mp hy_mem).2, ?_⟩
    ext z
    simp only [Finset.mem_insert, Finset.mem_erase]
    constructor
    · intro hzt
      by_cases hzs : z ∈ s.val
      · right
        refine ⟨?_, hzs⟩
        intro hzx; subst hzx
        exact (Finset.mem_sdiff.mp hx_mem).2 hzt
      · left
        have hz_ts : z ∈ t.val \ s.val := Finset.mem_sdiff.mpr ⟨hzt, hzs⟩
        rw [hy_eq, Finset.mem_singleton] at hz_ts
        exact hz_ts
    · rintro (rfl | ⟨hzx, hzs⟩)
      · exact (Finset.mem_sdiff.mp hy_mem).1
      · by_contra hzt
        have hz_st : z ∈ s.val \ t.val := Finset.mem_sdiff.mpr ⟨hzs, hzt⟩
        rw [hx_eq, Finset.mem_singleton] at hz_st
        exact hzx hz_st
  · rintro ⟨x, hxs, y, hys, ht⟩
    have hinter : s.val ∩ t.val = s.val.erase x := by
      ext z
      rw [ht, Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨hzs, rfl | ⟨hzx, _⟩⟩
        · exact absurd hzs hys
        · exact ⟨hzx, hzs⟩
      · rintro ⟨hzx, hzs⟩
        exact ⟨hzs, Or.inr ⟨hzx, hzs⟩⟩
    rw [hinter, Finset.card_erase_of_mem hxs, s.property]
    have hk : 1 ≤ k := by
      have := Finset.card_pos.mpr ⟨x, hxs⟩
      omega
    omega

/-- `J(n, k)` is connected whenever `k ≤ n`. -/
theorem connected_johnsonGraph {n k : ℕ} (hkn : k ≤ n) : (johnsonGraph n k).Connected :=
  SimpleGraph.connected_johnsonGraph (V := Fin n) (by simpa using hkn)

/-- `J(n, k)` is vertex-transitive for all `n, k`. -/
theorem isVertexTransitive_johnsonGraph (n k : ℕ) : (johnsonGraph n k).IsVertexTransitive := by
  intro s t
  obtain ⟨σ, hσ⟩ := SimpleGraph.exists_perm_johnsonGraphIso_apply (V := Fin n) (k := k) s t
  exact ⟨SimpleGraph.johnsonGraphIso σ k, hσ⟩

end JohnsonBasics

/-! ### 2. Exact Laplacian Spectrum of `J(n, k)` via `PaperLib` Johnson Spectrum -/

section JohnsonSpectrum

/-- **Exact Laplacian Spectrum of `J(n, k)` (`main.tex:373`, Brouwer–Haemers)**:
For `1 ≤ k` and `2 * k ≤ n`, all Laplacian eigenvalues of `J(n, k)` are integers of the form
`μ_ℓ = ℓ * (n + 1 - ℓ)` (`0 ≤ ℓ ≤ k`), with exact multiplicity `1` for `ℓ = 0` and
`n.choose ℓ - n.choose (ℓ - 1)` for `1 ≤ ℓ ≤ k`. -/
theorem lapMatrix_johnsonGraph_eigenvalues {n k : ℕ} (hk : 1 ≤ k) (h2k : 2 * k ≤ n) :
    ∃ lam : KSubset n k → ℤ,
      (∀ i, ((johnsonGraph n k).isHermitian_lapMatrix ℝ).eigenvalues i = (lam i : ℝ)) ∧
      (∀ i, ∃ ℓ ≤ k, lam i = ((ℓ * (n + 1 - ℓ) : ℕ) : ℤ)) ∧
      ∀ ℓ ≤ k,
        (Finset.univ.filter fun i : KSubset n k ↦ lam i = ((ℓ * (n + 1 - ℓ) : ℕ) : ℤ)).card =
          if ℓ = 0 then 1 else n.choose ℓ - n.choose (ℓ - 1) := by
  let G := johnsonGraph n k
  let hL := G.isHermitian_lapMatrix ℝ
  let μ : ℕ → ℕ := fun ℓ ↦ ℓ * (n + 1 - ℓ)
  have hμ_strict : ∀ ℓ₁ ℓ₂, ℓ₁ < ℓ₂ → ℓ₂ ≤ k → μ ℓ₁ < μ ℓ₂ := by
    intro ℓ₁ ℓ₂ hlt hle
    have h1 : ℓ₁ + ℓ₂ < n + 1 := by omega
    have hdiff : ((μ ℓ₂ : ℤ) - (μ ℓ₁ : ℤ)) =
        ((ℓ₂ : ℤ) - (ℓ₁ : ℤ)) * (((n + 1 : ℕ) : ℤ) - (ℓ₁ : ℤ) - (ℓ₂ : ℤ)) := by
      simp only [μ]
      have ha : ((n + 1 - ℓ₁ : ℕ) : ℤ) = ((n + 1 : ℕ) : ℤ) - (ℓ₁ : ℤ) := Int.ofNat_sub (by omega)
      have hb : ((n + 1 - ℓ₂ : ℕ) : ℤ) = ((n + 1 : ℕ) : ℤ) - (ℓ₂ : ℤ) := Int.ofNat_sub (by omega)
      push_cast [ha, hb]
      ring
    have hpos : (0 : ℤ) < (μ ℓ₂ : ℤ) - (μ ℓ₁ : ℤ) := by
      rw [hdiff]
      exact mul_pos (by omega) (by omega)
    omega
  have hμ_inj : ∀ ℓ₁ ℓ₂, ℓ₁ ≤ k → ℓ₂ ≤ k → μ ℓ₁ = μ ℓ₂ → ℓ₁ = ℓ₂ := by
    intro ℓ₁ ℓ₂ h1 h2 heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (hμ_strict ℓ₁ ℓ₂ hlt h2).ne heq
    · exact (hμ_strict ℓ₂ ℓ₁ hgt h1).ne heq.symm
  -- Lower bound on `finrank (G.lapEuclideanEigenspace (μ ℓ))` from `PaperLib.JohnsonSpectrum`.
  have hreg : G.IsRegularOfDegree (k * (n - k)) := by
    simpa [G, Fintype.card_fin] using SimpleGraph.isRegularOfDegree_johnsonGraph (V := Fin n) k
  have hfin_ge : ∀ ℓ ≤ k,
      (if ℓ = 0 then 1 else n.choose ℓ - n.choose (ℓ - 1)) ≤
        Module.finrank ℝ (G.lapEuclideanEigenspace ((μ ℓ : ℕ) : ℝ)) := by
    intro ℓ hℓk
    have heig : ((k * (n - k) : ℕ) : ℝ) - ((μ ℓ : ℕ) : ℝ) =
        SimpleGraph.johnsonEigenvalue (Fintype.card (Fin n)) k ℓ := by
      have hsub :=
        SimpleGraph.johnsonEigenvalue_zero_sub (n := n) (k := k) (ℓ := ℓ) hℓk (by omega)
      have h0 := SimpleGraph.johnsonEigenvalue_zero n k
      have hμ_cast : ((μ ℓ : ℕ) : ℝ) = (ℓ : ℝ) * ((n : ℝ) - (ℓ : ℝ) + 1) := by
        have hnℓ : ℓ ≤ n + 1 := by omega
        simp only [μ, Nat.cast_mul, Nat.cast_sub hnℓ, Nat.cast_add, Nat.cast_one]
        ring
      rw [Fintype.card_fin, hμ_cast, ← hsub, h0]
      push_cast
      ring
    rw [hreg.lapEuclideanEigenspace_eq ((μ ℓ : ℕ) : ℝ), heig]
    have hfr := SimpleGraph.finrank_adjEuclideanEigenspace_johnsonGraph_eq (V := Fin n)
      (k := k) (ℓ := ℓ) (by simpa using h2k) hℓk
    have hfr' : Module.finrank ℝ (G.adjEuclideanEigenspace
        (SimpleGraph.johnsonEigenvalue (Fintype.card (Fin n)) k ℓ)) =
        SimpleGraph.johnsonMultiplicity n ℓ := by
      simpa [G, Fintype.card_fin] using hfr
    rw [hfr', SimpleGraph.johnsonMultiplicity_def]
  -- Express each `finrank (G.lapEuclideanEigenspace r)` as the count of `hL.eigenvalues i = r`.
  have hfin_eq_card : ∀ r : ℝ,
      Module.finrank ℝ (G.lapEuclideanEigenspace r) =
        (Finset.univ.filter fun i : KSubset n k ↦ hL.eigenvalues i = r).card := by
    intro r
    rw [G.finrank_lapEuclideanEigenspace_eq_count_roots, hL.roots_charpoly_eq_eigenvalues,
      Multiset.count_map]
    simp only [RCLike.ofReal_real_eq_id, Function.id_comp, Finset.card_def]
    exact congrArg Multiset.card (Multiset.filter_congr fun _ _ ↦ eq_comm)
  -- Sum of multiplicities over `ℓ ∈ range (k + 1)` telescopes to `n.choose k = card (KSubset n k)`.
  have htele : ∑ ℓ ∈ Finset.range (k + 1), (if ℓ = 0 then 1 else n.choose ℓ - n.choose (ℓ - 1)) =
      n.choose k := by
    have hmono : ∀ j < k, n.choose j ≤ n.choose (j + 1) := by
      intro j hj
      have hsucc := Nat.choose_succ_right_eq n j
      have : j + 1 ≤ n - j := by omega
      nlinarith
    have hrec : ∀ m ≤ k,
        ∑ ℓ ∈ Finset.range (m + 1), (if ℓ = 0 then 1 else n.choose ℓ - n.choose (ℓ - 1)) =
          n.choose m := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        rw [Finset.sum_range_succ, ih (by omega)]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        have hle := hmono m (by omega)
        omega
    exact hrec k le_rfl
  -- The filtered sets `S_ℓ = { i | eigenvalues i = μ ℓ }` are pairwise disjoint.
  let S : ℕ → Finset (KSubset n k) := fun ℓ ↦
    Finset.univ.filter fun i : KSubset n k ↦ hL.eigenvalues i = ((μ ℓ : ℕ) : ℝ)
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (k + 1)) : Set ℕ) S := by
    intro ℓ₁ h1 ℓ₂ h2 hne
    rw [Finset.mem_coe, Finset.mem_range] at h1 h2
    refine Finset.disjoint_filter.mpr fun i _ ha hb ↦ ?_
    have heq : ((μ ℓ₁ : ℕ) : ℝ) = ((μ ℓ₂ : ℕ) : ℝ) := ha.symm.trans hb
    exact hne (hμ_inj ℓ₁ ℓ₂ (by omega) (by omega) (Nat.cast_injective heq))
  have hsum_le : ∑ ℓ ∈ Finset.range (k + 1), (S ℓ).card ≤ n.choose k := by
    rw [← Finset.card_biUnion hdisj, ← card_kSubset n k]
    exact Finset.card_le_univ _
  have hsum_ge : n.choose k ≤ ∑ ℓ ∈ Finset.range (k + 1), (S ℓ).card := by
    rw [← htele]
    refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
    rw [Finset.mem_range] at hℓ
    rw [← hfin_eq_card]
    exact hfin_ge ℓ (by omega)
  have hcard_eq : ∀ ℓ ≤ k, (S ℓ).card = if ℓ = 0 then 1 else n.choose ℓ - n.choose (ℓ - 1) := by
    intro ℓ hℓ
    have hge_all : ∀ j ∈ Finset.range (k + 1),
        (if j = 0 then 1 else n.choose j - n.choose (j - 1)) ≤ (S j).card := by
      intro j hj
      rw [Finset.mem_range] at hj
      rw [← hfin_eq_card]
      exact hfin_ge j (by omega)
    have hsum_eq : ∑ j ∈ Finset.range (k + 1), (S j).card =
        ∑ j ∈ Finset.range (k + 1), (if j = 0 then 1 else n.choose j - n.choose (j - 1)) := by
      rw [htele]; omega
    exact (Finset.sum_eq_sum_iff_of_le hge_all).mp hsum_eq.symm ℓ
      (Finset.mem_range.mpr (by omega)) |>.symm
  -- Hence `biUnion S = Finset.univ`, so every eigenvalue equals some `μ ℓ`.
  have huniv : (Finset.range (k + 1)).biUnion S = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_biUnion hdisj, card_kSubset]
    omega
  have hall_mem : ∀ i : KSubset n k, ∃ ℓ ≤ k, hL.eigenvalues i = ((μ ℓ : ℕ) : ℝ) := by
    intro i
    have hi : i ∈ (Finset.range (k + 1)).biUnion S := by rw [huniv]; exact Finset.mem_univ i
    obtain ⟨ℓ, hℓ, hiS⟩ := Finset.mem_biUnion.mp hi
    exact ⟨ℓ, by rw [Finset.mem_range] at hℓ; omega, (Finset.mem_filter.mp hiS).2⟩
  classical
  let lam : KSubset n k → ℤ := fun i ↦ ((μ (Classical.choose (hall_mem i)) : ℕ) : ℤ)
  have hlam : ∀ i, hL.eigenvalues i = (lam i : ℝ) := fun i ↦ by
    simp only [lam, Int.cast_natCast]
    exact (Classical.choose_spec (hall_mem i)).2
  refine ⟨lam, hlam, fun i ↦ ⟨Classical.choose (hall_mem i),
    (Classical.choose_spec (hall_mem i)).1, rfl⟩, fun ℓ hℓ ↦ ?_⟩
  have hfilt : (Finset.univ.filter fun i : KSubset n k ↦ lam i = ((μ ℓ : ℕ) : ℤ)) = S ℓ := by
    ext i
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hlam i]
    exact ⟨fun h ↦ by exact_mod_cast h, fun h ↦ by exact_mod_cast h⟩
  rw [hfilt]
  exact hcard_eq ℓ hℓ

end JohnsonSpectrum

/-! ### 3. Telescoping Split Separation and Theorem 2 -/

section Theorem2

/-- **Theorem 2 (`main.tex:368-375`)**:
For every fixed positive integer `k ≥ 1`, there exist a constant `C > 0` (`C = 5 ^ k / 2`) and a
threshold `n₀` (`n₀ = 6 * k`) such that for every `n ≥ n₀`, there exist marked-vertex-independent
parameters `(p, γ, θ, t)` with `p ≤ C * √(n.choose k)` such that the alternating quantum walk
search `altSearchProd` on the Johnson graph `J(n, k)` deterministically finds every marked vertex
`m : KSubset n k` from `|s⟩` with measurement probability `1`. -/
theorem theorem2_johnsonGraph {k : ℕ} (hk : 1 ≤ k) :
    ∃ (C : ℝ) (n₀ : ℕ), 0 < C ∧ ∀ {n : ℕ}, n₀ ≤ n →
      ∃ (p : ℕ) (γ : ℝ) (θ t : Fin p → ℝ),
        (p : ℝ) ≤ C * Real.sqrt ((n.choose k : ℕ) : ℝ) ∧
        ∀ m : KSubset n k,
          let ψ := Matrix.toEuclideanLin
            (altSearchProd ((johnsonGraph n k).lapMatrix ℂ) m θ t) (uniformState (KSubset n k))
          ket m = Complex.exp (-Complex.I * (γ : ℂ)) • ψ ∧ measureProb ψ {m} = 1 := by
  refine ⟨(5 : ℝ) ^ k / 2, 6 * k, by positivity, fun {n} hn ↦ ?_⟩
  obtain ⟨lam, hlam, hmem, hmult⟩ :=
    lapMatrix_johnsonGraph_eigenvalues (n := n) (k := k) hk (by omega)
  let μ : ℕ → ℤ := fun ℓ ↦ ((ℓ * (n + 1 - ℓ) : ℕ) : ℤ)
  have hμ_inj : ∀ ℓ₁ ℓ₂, ℓ₁ ≤ k → ℓ₂ ≤ k → μ ℓ₁ = μ ℓ₂ → ℓ₁ = ℓ₂ := by
    intro ℓ₁ ℓ₂ h1 h2 heq
    have hnat : ℓ₁ * (n + 1 - ℓ₁) = ℓ₂ * (n + 1 - ℓ₂) := by
      dsimp only [μ] at heq; exact_mod_cast heq
    by_contra hne
    wlog hlt : ℓ₁ < ℓ₂ generalizing ℓ₁ ℓ₂
    · exact this ℓ₂ ℓ₁ h2 h1 heq.symm hnat.symm (Ne.symm hne) (by omega)
    have hdiff : ((ℓ₂ * (n + 1 - ℓ₂) : ℕ) : ℤ) - ((ℓ₁ * (n + 1 - ℓ₁) : ℕ) : ℤ) =
        ((ℓ₂ : ℤ) - (ℓ₁ : ℤ)) * (((n + 1 : ℕ) : ℤ) - (ℓ₁ : ℤ) - (ℓ₂ : ℤ)) := by
      have ha : ((n + 1 - ℓ₁ : ℕ) : ℤ) = ((n + 1 : ℕ) : ℤ) - (ℓ₁ : ℤ) := Int.ofNat_sub (by omega)
      have hb : ((n + 1 - ℓ₂ : ℕ) : ℤ) = ((n + 1 : ℕ) : ℤ) - (ℓ₂ : ℤ) := Int.ofNat_sub (by omega)
      push_cast [ha, hb]; ring
    have hpos : (0 : ℤ) < ((ℓ₂ * (n + 1 - ℓ₂) : ℕ) : ℤ) - ((ℓ₁ * (n + 1 - ℓ₁) : ℕ) : ℤ) := by
      rw [hdiff]; exact mul_pos (by omega) (by omega)
    omega
  -- Depth bound `spectralDepth lam ≤ k`.
  have h0_ex : ∃ i : KSubset n k, lam i = 0 := by
    have hc := hmult 0 (Nat.zero_le k)
    simp only [zero_mul, Nat.cast_zero, ↓reduceIte] at hc
    have hpos : 0 < (Finset.univ.filter fun i ↦ lam i = 0).card := by omega
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
    exact ⟨i, (Finset.mem_filter.mp hi).2⟩
  have hd_le : spectralDepth lam ≤ k := by
    have hlt := spectralDepth_lt_card_image lam h0_ex
    have himg : (Finset.univ.image lam) ⊆ (Finset.range (k + 1)).image μ := by
      intro z hz
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨ℓ, hℓ, hli⟩ := hmem i
      exact Finset.mem_image.mpr ⟨ℓ, Finset.mem_range.mpr (by omega), hli.symm⟩
    have hcard : (Finset.univ.image lam).card ≤ k + 1 :=
      le_trans (Finset.card_le_card himg)
        (le_trans Finset.card_image_le (by rw [Finset.card_range]))
    omega
  -- Helper: cardinality of any eigen-level set `S` closed under equal eigenvalues equals
  -- `∑_{ℓ ∈ I} m_ℓ`.
  let m : ℕ → ℕ := fun ℓ ↦ if ℓ = 0 then 1 else n.choose ℓ - n.choose (ℓ - 1)
  have hsum_m : ∀ j ≤ k, ∑ ℓ ∈ Finset.range (j + 1), m ℓ = n.choose j := by
    intro j
    induction j with
    | zero => intro _; simp [m]
    | succ j ih =>
      intro hj
      rw [Finset.sum_range_succ, ih (by omega)]
      simp only [m, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      have hle : n.choose j ≤ n.choose (j + 1) := by
        have hsucc := Nat.choose_succ_right_eq n j
        have : j + 1 ≤ n - j := by omega
        nlinarith
      omega
  -- Dominant top-multiplicity inequality for `n ≥ 6k`: for `1 ≤ j ≤ k`, `m j ≥ 4 * C(n, j - 1)`.
  have hm_dom : ∀ j, 1 ≤ j → j ≤ k → 4 * n.choose (j - 1) ≤ m j := by
    intro j hj1 hjk
    simp only [m, show j ≠ 0 by omega, ↓reduceIte]
    have hsucc := Nat.choose_succ_right_eq n (j - 1)
    have hsub : j - 1 + 1 = j := by omega
    rw [hsub] at hsucc
    have h5 : 5 * j ≤ n - (j - 1) := by omega
    have hmul : 5 * j * n.choose (j - 1) ≤ j * n.choose j := by
      rw [mul_comm j (n.choose j), hsucc]
      have : (n - (j - 1)) * n.choose (j - 1) = n.choose (j - 1) * (n - (j - 1)) := mul_comm _ _
      nlinarith
    have h5le : 5 * n.choose (j - 1) ≤ n.choose j := by
      nlinarith
    omega
  -- Helper: express `card S` for any `lam`-saturated `S : Finset (KSubset n k)` via its index set
  -- `I ⊆ range (k + 1)`.
  classical
  let idxSet : Finset (KSubset n k) → Finset ℕ := fun S ↦
    (Finset.range (k + 1)).filter fun ℓ ↦ ∃ i ∈ S, lam i = μ ℓ
  have hcard_of_sat : ∀ (S : Finset (KSubset n k)),
      (∀ i₁ i₂, lam i₁ = lam i₂ → (i₁ ∈ S ↔ i₂ ∈ S)) →
      S.card = ∑ ℓ ∈ idxSet S, m ℓ := by
    intro S hsat
    let fib : ℕ → Finset (KSubset n k) := fun ℓ ↦ Finset.univ.filter fun i ↦ lam i = μ ℓ
    have hdisj : Set.PairwiseDisjoint (↑(idxSet S) : Set ℕ) fib := by
      intro ℓ₁ h1 ℓ₂ h2 hne
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at h1 h2
      refine Finset.disjoint_filter.mpr fun i _ ha hb ↦
        hne (hμ_inj ℓ₁ ℓ₂ (by omega) (by omega) (ha.symm.trans hb))
    have hS_eq : S = (idxSet S).biUnion fib := by
      ext i
      simp only [Finset.mem_biUnion, idxSet, fib, Finset.mem_filter, Finset.mem_range,
        Finset.mem_univ, true_and]
      constructor
      · intro hiS
        obtain ⟨ℓ, hℓ, hli⟩ := hmem i
        exact ⟨ℓ, ⟨by omega, ⟨i, hiS, hli⟩⟩, hli⟩
      · rintro ⟨ℓ, ⟨_, ⟨i', hi'S, hli'⟩⟩, hli⟩
        exact (hsat i' i (hli'.trans hli.symm)).mp hi'S
    conv_lhs => rw [hS_eq]
    rw [Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    have hℓk : ℓ ≤ k := by
      have := (Finset.mem_filter.mp hℓ).1
      rw [Finset.mem_range] at this; omega
    exact hmult ℓ hℓk
  -- Every `lambdaIdx lam r` is `lam`-saturated.
  have hsat_lambdaIdx : ∀ r i₁ i₂, lam i₁ = lam i₂ →
      (i₁ ∈ lambdaIdx lam r ↔ i₂ ∈ lambdaIdx lam r) := by
    intro r
    induction r with
    | zero => intro i₁ i₂ _; simp [lambdaIdx_zero]
    | succ r ih =>
      intro i₁ i₂ h
      simp only [lambdaIdx_succ, Finset.mem_filter, h, ih i₁ i₂ h]
  -- Prove the separated-split condition for every `r < spectralDepth lam`.
  have hsep : ∀ r < spectralDepth lam,
      4 * (lambdaIdx lam (r + 1)).card ≤ (lambdaIdx lam r).card ∨
      3 * (lambdaIdx lam r).card ≤ 4 * (lambdaIdx lam (r + 1)).card ∨
      (r + 1 = spectralDepth lam ∧ 2 * (lambdaIdx lam (r + 1)).card = (lambdaIdx lam r).card) := by
    intro r hr
    let I_r := idxSet (lambdaIdx lam r)
    let I_r1 := idxSet (lambdaIdx lam (r + 1))
    have hsubI : I_r1 ⊆ I_r := by
      intro ℓ hℓ
      rw [Finset.mem_filter] at hℓ ⊢
      obtain ⟨hℓr, i, hi, hli⟩ := hℓ
      exact ⟨hℓr, i, lambdaIdx_succ_subset lam r hi, hli⟩
    have hcard_r : (lambdaIdx lam r).card = ∑ ℓ ∈ I_r, m ℓ :=
      hcard_of_sat (lambdaIdx lam r) (hsat_lambdaIdx r)
    have hcard_r1 : (lambdaIdx lam (r + 1)).card = ∑ ℓ ∈ I_r1, m ℓ :=
      hcard_of_sat (lambdaIdx lam (r + 1)) (hsat_lambdaIdx (r + 1))
    obtain ⟨i_nz, hi_nz, hne0⟩ := exists_nonzero_of_lt_spectralDepth lam hr
    obtain ⟨ℓ_nz, hℓ_nz_le, hℓ_nz_eq⟩ := hmem i_nz
    have hℓ_nz_pos : 1 ≤ ℓ_nz := by
      by_contra h0
      have hℓ0 : ℓ_nz = 0 := by omega
      subst hℓ0
      simp only [zero_mul, Nat.cast_zero] at hℓ_nz_eq
      exact hne0 hℓ_nz_eq
    have hIr_ne : I_r.Nonempty :=
      ⟨ℓ_nz, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), i_nz, hi_nz, hℓ_nz_eq⟩⟩
    let j : ℕ := I_r.max' hIr_ne
    have hj_mem : j ∈ I_r := Finset.max'_mem I_r hIr_ne
    have hj_le_k : j ≤ k := by
      have := (Finset.mem_filter.mp hj_mem).1
      rw [Finset.mem_range] at this; omega
    have hj_ge1 : 1 ≤ j := by
      have hle : ℓ_nz ≤ j := Finset.le_max' I_r ℓ_nz
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), i_nz, hi_nz, hℓ_nz_eq⟩)
      omega
    have hIr_erase_sub : I_r.erase j ⊆ Finset.range j := by
      intro ℓ hℓ
      rw [Finset.mem_range]
      have hne : ℓ ≠ j := (Finset.mem_erase.mp hℓ).1
      have hle : ℓ ≤ j := Finset.le_max' I_r ℓ (Finset.mem_erase.mp hℓ).2
      omega
    have hsum_rest : ∑ ℓ ∈ I_r.erase j, m ℓ ≤ n.choose (j - 1) := by
      have h1 : ∑ ℓ ∈ I_r.erase j, m ℓ ≤ ∑ ℓ ∈ Finset.range j, m ℓ :=
        Finset.sum_le_sum_of_subset hIr_erase_sub
      have h2 : Finset.range j = Finset.range ((j - 1) + 1) := by congr 1; omega
      rw [h2, hsum_m (j - 1) (by omega)] at h1
      exact h1
    have hdom := hm_dom j hj_ge1 hj_le_k
    have hsplit_r : ∑ ℓ ∈ I_r, m ℓ = m j + ∑ ℓ ∈ I_r.erase j, m ℓ :=
      (Finset.add_sum_erase I_r m hj_mem).symm
    by_cases hj1 : j ∈ I_r1
    · right; left
      have hle_diff : ∑ ℓ ∈ I_r \ I_r1, m ℓ ≤ ∑ ℓ ∈ I_r.erase j, m ℓ := by
        refine Finset.sum_le_sum_of_subset fun ℓ hℓ ↦ ?_
        rw [Finset.mem_sdiff] at hℓ
        exact Finset.mem_erase.mpr ⟨fun heq ↦ hℓ.2 (heq ▸ hj1), hℓ.1⟩
      have hmj_le : m j ≤ ∑ ℓ ∈ I_r1, m ℓ := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hj1
      have hunion : ∑ ℓ ∈ I_r, m ℓ = (∑ ℓ ∈ I_r1, m ℓ) + ∑ ℓ ∈ I_r \ I_r1, m ℓ := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsubI]
      rw [hcard_r, hcard_r1]
      omega
    · left
      have hsub_er : I_r1 ⊆ I_r.erase j := fun ℓ hℓ ↦
        Finset.mem_erase.mpr ⟨fun heq ↦ hj1 (heq ▸ hℓ), hsubI hℓ⟩
      have hle_r1 : ∑ ℓ ∈ I_r1, m ℓ ≤ ∑ ℓ ∈ I_r.erase j, m ℓ :=
        Finset.sum_le_sum_of_subset hsub_er
      rw [hcard_r, hcard_r1, hsplit_r]
      omega
  obtain ⟨p, γ, θ, t, hp, hsearch⟩ := theorem1_search_of_separated_splits
    (connected_johnsonGraph (by omega)) (isVertexTransitive_johnsonGraph n k) hlam hsep
  rw [card_kSubset] at hp
  have hpow_le : (5 : ℝ) ^ (spectralDepth lam) ≤ (5 : ℝ) ^ k :=
    pow_le_pow_right₀ (by norm_num) hd_le
  have hC_le : (5 : ℝ) ^ (spectralDepth lam) / 2 * Real.sqrt ((n.choose k : ℕ) : ℝ) ≤
      (5 : ℝ) ^ k / 2 * Real.sqrt ((n.choose k : ℕ) : ℝ) := by
    have hdiv : (5 : ℝ) ^ (spectralDepth lam) / 2 ≤ (5 : ℝ) ^ k / 2 := by linarith
    exact mul_le_mul_of_nonneg_right hdiv (Real.sqrt_nonneg _)
  exact ⟨p, γ, θ, t, le_trans hp hC_le, hsearch⟩

end Theorem2

end Papers.arxiv_2307_16133
