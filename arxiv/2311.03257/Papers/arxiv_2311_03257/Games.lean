module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Gurvich, Mariya Naumova, "GM-rule
   and its applications to impartial games", arXiv:2311.03257, https://arxiv.org/abs/2311.03257.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ImpartialGame.Remoteness
public import PaperLib.Optimization.GameTheory.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Papers.arxiv_2311_03257.Basic

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact Slow NIM, the M-Rule, Even-Shift Invariance, and Multiplayer Equilibria

This module formalizes under standard Lean axioms the impartial and multiplayer game-theoretic
applications of the Gurvich–Naumova GM-rule:

1. **Exact Slow NIM `NIM(n, k)`**:
   - The canonical game digraph `exactSlowNimDigraph n k` on `Fin n → ℕ`, reverse well-foundedness
     for `1 ≤ k`, out-local finiteness, sink characterization, and coordinate-permutation
     automorphisms `exactSlowNimPermIso` preserving `Digraph.remoteness`, `Digraph.height`, and
     `Digraph.IsPPosition`.
   - Exact closed-form formulas in the boundary cases `k = 1` (both height and remoteness equal
     `∑ i, x i`) and `k = n` (`[NeZero n]`, both height and remoteness equal `minPile x`).
2. **Sub-maximal case `n = k + 1`, the M-rule, and even-shift invariance**:
   - Terminal sink predicate `IsNimSubOneTerminal`, monotone characterization `x ⟨1, hn⟩ = 0`, the
     M-rule (`mRulePivot`, `mRuleMove`), exact coincidence `mRulePivot = gmPivot 2 ∘ natToIntVec`,
     legality and non-truncation `natToIntVec (mRuleMove x) = gmMove 2 (natToIntVec x)` prior to
     termination, M-rule move count `mRuleSteps`, nonnegativity of `gmSeq 2 (natToIntVec x)` up to
     termination, monotone threshold characterization `isNimSubOneTerminal_gmSeq_iff_mRuleSteps_le`,
     and concrete `NIM(3, 2)` remoteness verifications on `![0, 2, 2]` and `![1, 2, 3]`.
   - Uniform optimality under shift by any `c : ℤ` divisible by `ℓ` (in particular any even `c`
     when `ℓ = 2`), together with an odd-shift sharpness counterexample at `c = 1`.
3. **Multiplayer `NIM(n, n - 1)` and analysis of the uniform GM Nash equilibrium conjecture**:
   - Uniform position strategies `MultiplayerStrategy n`, `gmMultiplayerStrategy n ℓ`, cyclic
     multiplayer play outcomes (`multiplayerOutcome`, `multiplayerLoser`, `multiplayerPlayLength`),
     zero-sum payoffs `multiplayerPayoff`, invariance of Nash equilibria with respect to the
     horizon constant `C`, `IsGMUniformNashAt`, and `GMUniformNashConjecture`.
   - Unconditional proof of `isGMUniformNashAt_two` for `n = 2` and all `ℓ ≥ 2`, contrasted with
     explicit refutations at `n = 3, ℓ = 3` (`x₀ = ![4, 4, 5]` and `x₀ = ![5, 5, 6]`), establishing
     `not_isGMUniformNashAt_three_three` and `not_gmUniformNashConjecture`.

## Main declarations

- `Papers.«arxiv-2311.03257».exactSlowNimDigraph`,
  `Papers.«arxiv-2311.03257».exactSlowNimPermIso`,
  `Papers.«arxiv-2311.03257».remoteness_exactSlowNim_one`,
  `Papers.«arxiv-2311.03257».remoteness_exactSlowNim_self`
- `Papers.«arxiv-2311.03257».IsNimSubOneTerminal`,
  `Papers.«arxiv-2311.03257».mRulePivot`, `Papers.«arxiv-2311.03257».mRuleMove`,
  `Papers.«arxiv-2311.03257».mRulePivot_eq_gmPivot`, `Papers.«arxiv-2311.03257».mRuleSteps`,
  `Papers.«arxiv-2311.03257».natToIntVec_mRuleMove_iterate`,
  `Papers.«arxiv-2311.03257».isNimSubOneTerminal_gmSeq_iff_mRuleSteps_le`
- `Papers.«arxiv-2311.03257».gmPivot_add_const`, `Papers.«arxiv-2311.03257».gmSeq_add_const`,
  `Papers.«arxiv-2311.03257».gmPivot_two_add_one_ne`
- `Papers.«arxiv-2311.03257».MultiplayerStrategy`,
  `Papers.«arxiv-2311.03257».gmMultiplayerStrategy`,
  `Papers.«arxiv-2311.03257».multiplayerPayoff`,
  `Papers.«arxiv-2311.03257».IsGMUniformNashAt`,
  `Papers.«arxiv-2311.03257».GMUniformNashConjecture`,
  `Papers.«arxiv-2311.03257».isGMUniformNashAt_two`,
  `Papers.«arxiv-2311.03257».not_isGMUniformNashAt_three_three`,
  `Papers.«arxiv-2311.03257».not_gmUniformNashConjecture`

## Source correspondence

- `main.tex`, Section 1 (lines 286–324), Section 3
  (`\label{s-games}`, `\label{ss00}`, `\label{ss01}`, `\label{con-1}`, lines 938–1151), and
  Section 4 (lines 1152–1192).

-/

@[expose] public section

namespace Papers.arxiv_2311_03257

/-! ### Exact Slow NIM `NIM(n, k)`: digraph, symmetry, and boundary cases -/

/-- The game digraph of Exact Slow NIM `NIM(n, k)` on `n` piles `Fin n → ℕ`, where a legal move
selects a subset `S` of `k` positive piles and reduces each pile in `S` by `1`. -/
def exactSlowNimDigraph (n k : ℕ) : Digraph (Fin n → ℕ) where
  Adj x y := ∃ S : Finset (Fin n), S.card = k ∧ (∀ i ∈ S, 1 ≤ x i) ∧
    ∀ i : Fin n, y i = if i ∈ S then x i - 1 else x i

/-- Definitional unfolding of `exactSlowNimDigraph`. -/
theorem exactSlowNimDigraph_def (n k : ℕ) :
    exactSlowNimDigraph n k = ⟨fun x y ↦ ∃ S : Finset (Fin n), S.card = k ∧
      (∀ i ∈ S, 1 ≤ x i) ∧ ∀ i : Fin n, y i = if i ∈ S then x i - 1 else x i⟩ := rfl

/-- Move relation characterization in `exactSlowNimDigraph n k`. -/
@[grind =] theorem exactSlowNimDigraph_adj_iff {n k : ℕ} {x y : Fin n → ℕ} :
    (exactSlowNimDigraph n k).Adj x y ↔ ∃ S : Finset (Fin n), S.card = k ∧
      (∀ i ∈ S, 1 ≤ x i) ∧ ∀ i : Fin n, y i = if i ∈ S then x i - 1 else x i := Iff.rfl

/-- Every legal move in `NIM(n, k)` decreases the total number of stones `∑ i, x i` by `k`. -/
theorem sum_eq_sub_of_exactSlowNim_adj {n k : ℕ} {x y : Fin n → ℕ}
    (h : (exactSlowNimDigraph n k).Adj x y) :
    ∑ i : Fin n, y i + k = ∑ i : Fin n, x i := by
  rcases h with ⟨S, hcard, hpos, hy⟩
  have hcoord : ∀ i : Fin n, y i + (if i ∈ S then 1 else 0) = x i := fun i ↦ by
    rw [hy i]; split_ifs with hi
    · have := hpos i hi; omega
    · omega
  calc
    ∑ i : Fin n, y i + k
      = ∑ i : Fin n, y i + ∑ i : Fin n, (if i ∈ S then 1 else 0) := by simp [hcard]
    _ = ∑ i : Fin n, (y i + if i ∈ S then 1 else 0) := Finset.sum_add_distrib.symm
    _ = ∑ i : Fin n, x i := Finset.sum_congr rfl fun i _ ↦ hcoord i

/-- When `1 ≤ k`, every legal move in `NIM(n, k)` strictly decreases `∑ i, x i`. -/
theorem sum_lt_of_exactSlowNim_adj {n k : ℕ} (hk : 1 ≤ k) {x y : Fin n → ℕ}
    (h : (exactSlowNimDigraph n k).Adj x y) :
    ∑ i : Fin n, y i < ∑ i : Fin n, x i := by
  have hsum := sum_eq_sub_of_exactSlowNim_adj h; omega

/-- When `1 ≤ k`, the reverse move relation of `exactSlowNimDigraph n k` is well-founded. -/
theorem exactSlowNimDigraph_wellFounded_flip {n k : ℕ} (hk : 1 ≤ k) :
    WellFounded (flip (exactSlowNimDigraph n k).Adj) :=
  Digraph.wellFounded_flip_of_measure (G := exactSlowNimDigraph n k)
    (f := fun x : Fin n → ℕ ↦ ∑ i : Fin n, x i) fun h ↦ sum_lt_of_exactSlowNim_adj hk h

/-- For all `n` and `k`, `exactSlowNimDigraph n k` is out-locally finite. -/
theorem exactSlowNimDigraph_isOutLocallyFinite (n k : ℕ) :
    (exactSlowNimDigraph n k).IsOutLocallyFinite := by
  intro x
  let opts : Finset (Fin n → ℕ) :=
    ((Finset.univ : Finset (Fin n)).powersetCard k).image
      fun S i ↦ if i ∈ S then x i - 1 else x i
  refine opts.finite_toSet.subset fun y hy ↦ ?_
  rcases hy with ⟨S, hcard, -, hy_eq⟩
  exact Finset.mem_coe.mpr (Finset.mem_image.mpr
    ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hcard⟩, (funext hy_eq).symm⟩)

/-- A position `x` in `exactSlowNimDigraph n k` is a sink if and only if fewer than `k` piles are
positive. -/
theorem isSink_exactSlowNimDigraph_iff {n k : ℕ} (x : Fin n → ℕ) :
    (exactSlowNimDigraph n k).IsSink x ↔
      (Finset.univ.filter (fun i : Fin n ↦ 1 ≤ x i)).card < k := by
  set P : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ 1 ≤ x i)
  constructor
  · intro hsink
    by_contra hge
    obtain ⟨S, hSP, hcard⟩ := Finset.exists_subset_card_eq (Nat.le_of_not_lt hge)
    exact hsink (fun i ↦ if i ∈ S then x i - 1 else x i)
      ⟨S, hcard, fun i hi ↦ (Finset.mem_filter.mp (hSP hi)).2, fun _ ↦ rfl⟩
  · rintro hlt y ⟨S, hcard, hpos, -⟩
    have hSP : S ⊆ P := fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos i hi⟩
    have hle : k ≤ P.card := hcard ▸ Finset.card_le_card hSP
    omega

private theorem exactSlowNim_adj_comp_perm {n k : ℕ} (σ : Equiv.Perm (Fin n))
    {x y : Fin n → ℕ} (h : (exactSlowNimDigraph n k).Adj x y) :
    (exactSlowNimDigraph n k).Adj (x ∘ σ) (y ∘ σ) := by
  rcases h with ⟨S, hcard, hpos, hy⟩
  refine ⟨S.map σ.symm.toEmbedding, by simp [hcard], ?_, ?_⟩
  · intro i hi
    rcases Finset.mem_map.mp hi with ⟨j, hjS, rfl⟩
    simpa using hpos j hjS
  · intro i
    have hmem : i ∈ S.map σ.symm.toEmbedding ↔ σ i ∈ S := by
      rw [Finset.mem_map_equiv]; rfl
    change y (σ i) = if i ∈ S.map σ.symm.toEmbedding then x (σ i) - 1 else x (σ i)
    rw [hy (σ i)]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (hmem.mpr h1) h2
    · exact absurd (hmem.mp h2) h1
    · rfl

/-- Coordinate permutation `x ↦ x ∘ σ` as a digraph automorphism of `exactSlowNimDigraph n k`. -/
def exactSlowNimPermIso (n k : ℕ) (σ : Equiv.Perm (Fin n)) :
    (exactSlowNimDigraph n k).Iso (exactSlowNimDigraph n k) where
  toFun x := x ∘ σ
  invFun x := x ∘ σ.symm
  left_inv x := by ext i; simp
  right_inv x := by ext i; simp
  map_rel_iff' := by
    intro x y
    change (exactSlowNimDigraph n k).Adj (x ∘ σ) (y ∘ σ) ↔ (exactSlowNimDigraph n k).Adj x y
    refine ⟨fun h ↦ ?_, exactSlowNim_adj_comp_perm σ⟩
    have h' := exactSlowNim_adj_comp_perm σ.symm h
    have hx : (x ∘ σ) ∘ σ.symm = x := by ext i; simp
    have hy : (y ∘ σ) ∘ σ.symm = y := by ext i; simp
    rwa [hx, hy] at h'

/-- Evaluation of `exactSlowNimPermIso n k σ` on a position `x` is `x ∘ σ`. -/
@[simp] theorem exactSlowNimPermIso_apply (n k : ℕ) (σ : Equiv.Perm (Fin n)) (x : Fin n → ℕ) :
    exactSlowNimPermIso n k σ x = x ∘ σ := rfl

/-- Evaluation of `(exactSlowNimPermIso n k σ).symm` on a position `x` is `x ∘ σ.symm`. -/
@[simp] theorem exactSlowNimPermIso_symm_apply (n k : ℕ) (σ : Equiv.Perm (Fin n))
    (x : Fin n → ℕ) :
    (exactSlowNimPermIso n k σ).symm x = x ∘ σ.symm := rfl

/-- Smith's remoteness of `NIM(n, k)` (`1 ≤ k`) is invariant under pile permutations. -/
theorem remoteness_exactSlowNim_comp_perm {n k : ℕ} (hk : 1 ≤ k) (σ : Equiv.Perm (Fin n))
    (x : Fin n → ℕ) :
    (exactSlowNimDigraph n k).remoteness (exactSlowNimDigraph_wellFounded_flip hk)
      (exactSlowNimDigraph_isOutLocallyFinite n k) (x ∘ σ) =
    (exactSlowNimDigraph n k).remoteness (exactSlowNimDigraph_wellFounded_flip hk)
      (exactSlowNimDigraph_isOutLocallyFinite n k) x :=
  (exactSlowNimPermIso n k σ).remoteness_eq (exactSlowNimDigraph_wellFounded_flip hk)
    (exactSlowNimDigraph_isOutLocallyFinite n k) (exactSlowNimDigraph_wellFounded_flip hk)
    (exactSlowNimDigraph_isOutLocallyFinite n k) x

/-- The longest-path height of `NIM(n, k)` (`1 ≤ k`) is invariant under pile permutations. -/
theorem height_exactSlowNim_comp_perm {n k : ℕ} (hk : 1 ≤ k) (σ : Equiv.Perm (Fin n))
    (x : Fin n → ℕ) :
    (exactSlowNimDigraph n k).height (exactSlowNimDigraph_wellFounded_flip hk)
      (exactSlowNimDigraph_isOutLocallyFinite n k) (x ∘ σ) =
    (exactSlowNimDigraph n k).height (exactSlowNimDigraph_wellFounded_flip hk)
      (exactSlowNimDigraph_isOutLocallyFinite n k) x :=
  (exactSlowNimPermIso n k σ).height_eq (exactSlowNimDigraph_wellFounded_flip hk)
    (exactSlowNimDigraph_isOutLocallyFinite n k) (exactSlowNimDigraph_wellFounded_flip hk)
    (exactSlowNimDigraph_isOutLocallyFinite n k) x

/-- Being a P-position in `NIM(n, k)` (`1 ≤ k`) is invariant under pile permutations. -/
theorem isPPosition_exactSlowNim_comp_perm_iff {n k : ℕ} (hk : 1 ≤ k) (σ : Equiv.Perm (Fin n))
    (x : Fin n → ℕ) :
    (exactSlowNimDigraph n k).IsPPosition (exactSlowNimDigraph_wellFounded_flip hk) (x ∘ σ) ↔
      (exactSlowNimDigraph n k).IsPPosition (exactSlowNimDigraph_wellFounded_flip hk) x :=
  (exactSlowNimPermIso n k σ).isPPosition_iff (exactSlowNimDigraph_wellFounded_flip hk)
    (exactSlowNimDigraph_wellFounded_flip hk) x

private theorem height_and_remoteness_eq_of_unit_step {V : Type*} {G : Digraph V}
    (hwf : WellFounded (flip G.Adj)) (hfin : G.IsOutLocallyFinite) (φ : V → ℕ)
    (hsink : ∀ s : V, G.IsSink s ↔ φ s = 0)
    (hstep : ∀ {s t : V}, G.Adj s t → φ t + 1 = φ s) (s : V) :
    G.height hwf hfin s = φ s ∧ G.remoteness hwf hfin s = φ s := by
  induction s using hwf.induction with
  | h s ih =>
    by_cases hs : G.IsSink s
    · rw [Digraph.height_eq_zero_of_isSink hs, Digraph.remoteness_eq_zero_of_isSink hs,
        (hsink s).mp hs]
      exact ⟨rfl, rfl⟩
    · obtain ⟨t_h, hst_h, ht_h⟩ := Digraph.exists_adj_height_add_one (hwf := hwf) (hfin := hfin) hs
      refine ⟨by rw [← ht_h, (ih t_h hst_h).1, hstep hst_h], ?_⟩
      by_cases hev : ∃ t : V, G.Adj s t ∧ Even (G.remoteness hwf hfin t)
      · obtain ⟨t_r, hst_r, -, ht_r⟩ :=
          Digraph.exists_adj_even_remoteness_add_one_of_exists_even (hwf := hwf) (hfin := hfin) hev
        rw [← ht_r, (ih t_r hst_r).2, hstep hst_r]
      · push Not at hev
        have hodd : ∀ u : V, G.Adj s u → Odd (G.remoteness hwf hfin u) :=
          fun u hsu ↦ hev u hsu
        obtain ⟨t_r, hst_r, ht_r⟩ :=
          Digraph.exists_adj_remoteness_add_one_of_forall_odd (hwf := hwf) (hfin := hfin) hs hodd
        rw [← ht_r, (ih t_r hst_r).2, hstep hst_r]

private theorem isSink_exactSlowNim_one_iff {n : ℕ} (x : Fin n → ℕ) :
    (exactSlowNimDigraph n 1).IsSink x ↔ ∑ i : Fin n, x i = 0 := by
  rw [isSink_exactSlowNimDigraph_iff, Nat.lt_one_iff, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff, Finset.sum_eq_zero_iff]
  exact ⟨fun h i hi ↦ by have := h hi; omega, fun h i hi ↦ by have := h i hi; omega⟩

/-- In `NIM(n, 1)`, the longest-path height of `x` equals the stone sum `∑ i, x i`. -/
theorem height_exactSlowNim_one {n : ℕ} (x : Fin n → ℕ) :
    (exactSlowNimDigraph n 1).height (exactSlowNimDigraph_wellFounded_flip le_rfl)
      (exactSlowNimDigraph_isOutLocallyFinite n 1) x = ∑ i : Fin n, x i :=
  (height_and_remoteness_eq_of_unit_step (exactSlowNimDigraph_wellFounded_flip le_rfl)
    (exactSlowNimDigraph_isOutLocallyFinite n 1) (fun y ↦ ∑ i : Fin n, y i)
    isSink_exactSlowNim_one_iff sum_eq_sub_of_exactSlowNim_adj x).1

/-- In `NIM(n, 1)`, Smith's remoteness of `x` equals the stone sum `∑ i, x i`. -/
theorem remoteness_exactSlowNim_one {n : ℕ} (x : Fin n → ℕ) :
    (exactSlowNimDigraph n 1).remoteness (exactSlowNimDigraph_wellFounded_flip le_rfl)
      (exactSlowNimDigraph_isOutLocallyFinite n 1) x = ∑ i : Fin n, x i :=
  (height_and_remoteness_eq_of_unit_step (exactSlowNimDigraph_wellFounded_flip le_rfl)
    (exactSlowNimDigraph_isOutLocallyFinite n 1) (fun y ↦ ∑ i : Fin n, y i)
    isSink_exactSlowNim_one_iff sum_eq_sub_of_exactSlowNim_adj x).2

/-- A position `x` in `NIM(n, 1)` is a P-position if and only if `∑ i, x i` is even. -/
theorem isPPosition_exactSlowNim_one_iff {n : ℕ} (x : Fin n → ℕ) :
    (exactSlowNimDigraph n 1).IsPPosition (exactSlowNimDigraph_wellFounded_flip le_rfl) x ↔
      Even (∑ i : Fin n, x i) := by
  rw [Digraph.isPPosition_iff_even_remoteness (hfin := exactSlowNimDigraph_isOutLocallyFinite n 1),
    remoteness_exactSlowNim_one]

/-- The minimal pile size `min_i x_i` of a position `x : Fin n → ℕ` (`[NeZero n]`). -/
def minPile {n : ℕ} [NeZero n] (x : Fin n → ℕ) : ℕ :=
  have hU : (Finset.univ : Finset (Fin n)).Nonempty := ⟨firstIdx n, Finset.mem_univ _⟩
  (Finset.univ.image x).min' (hU.image x)

/-- Definitional unfolding of `minPile`. -/
theorem minPile_def {n : ℕ} [NeZero n] (x : Fin n → ℕ) :
    minPile x = (Finset.univ.image x).min'
      (Finset.Nonempty.image ⟨firstIdx n, Finset.mem_univ _⟩ x) := rfl

/-- `minPile x` bounds every pile size `x i` from below. -/
theorem minPile_le {n : ℕ} [NeZero n] (x : Fin n → ℕ) (i : Fin n) : minPile x ≤ x i :=
  Finset.min'_le _ _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)

/-- Some coordinate `i : Fin n` attains `x i = minPile x`. -/
theorem exists_eq_minPile {n : ℕ} [NeZero n] (x : Fin n → ℕ) : ∃ i : Fin n, x i = minPile x := by
  rcases Finset.mem_image.mp (Finset.min'_mem (Finset.univ.image x) _) with ⟨i, -, hi⟩
  exact ⟨i, hi⟩

/-- Lower-bound characterization of `minPile x`. -/
theorem le_minPile_iff {n : ℕ} [NeZero n] {x : Fin n → ℕ} {m : ℕ} :
    m ≤ minPile x ↔ ∀ i : Fin n, m ≤ x i :=
  ⟨fun hm i ↦ hm.trans (minPile_le x i), fun h ↦ by
    rcases exists_eq_minPile x with ⟨i, hi⟩; exact hi ▸ h i⟩

private theorem isSink_exactSlowNim_self_iff {n : ℕ} [NeZero n] (x : Fin n → ℕ) :
    (exactSlowNimDigraph n n).IsSink x ↔ minPile x = 0 := by
  rw [isSink_exactSlowNimDigraph_iff]
  constructor
  · intro hlt
    by_contra hne
    have hall : ∀ i : Fin n, 1 ≤ x i := le_minPile_iff.mp (Nat.pos_of_ne_zero hne)
    rw [Finset.filter_true_of_mem fun i _ ↦ hall i, Finset.card_fin] at hlt
    omega
  · intro h0
    rcases exists_eq_minPile x with ⟨i₀, hi₀⟩
    have hsub : Finset.univ.filter (fun i : Fin n ↦ 1 ≤ x i) ⊆ Finset.univ.erase i₀ := fun i hi ↦
      Finset.mem_erase.mpr ⟨fun heq ↦ by subst heq; have := (Finset.mem_filter.mp hi).2; omega,
        Finset.mem_univ i⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin] at hle
    have hpos : 0 < n := NeZero.pos n; omega

private theorem minPile_step_of_exactSlowNim_self_adj {n : ℕ} [NeZero n] {x y : Fin n → ℕ}
    (h : (exactSlowNimDigraph n n).Adj x y) :
    minPile y + 1 = minPile x := by
  rcases h with ⟨S, hcard, hpos, hy⟩
  have hS : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hcard)
  subst hS
  have hm_pos : 1 ≤ minPile x := le_minPile_iff.mpr fun i ↦ hpos i (Finset.mem_univ i)
  have hle1 : minPile x - 1 ≤ minPile y := le_minPile_iff.mpr fun i ↦ by
    rw [hy i, ite_eq_left (Finset.mem_univ i)]; exact Nat.sub_le_sub_right (minPile_le x i) 1
  rcases exists_eq_minPile x with ⟨i₀, hi₀⟩
  have hle2 : minPile y ≤ minPile x - 1 := by
    have h := minPile_le y i₀; rwa [hy i₀, ite_eq_left (Finset.mem_univ i₀), hi₀] at h
  omega

/-- In `NIM(n, n)` (`[NeZero n]`), the longest-path height of `x` equals `minPile x`. -/
theorem height_exactSlowNim_self {n : ℕ} [NeZero n] (x : Fin n → ℕ) :
    (exactSlowNimDigraph n n).height (exactSlowNimDigraph_wellFounded_flip (NeZero.pos n))
      (exactSlowNimDigraph_isOutLocallyFinite n n) x = minPile x :=
  (height_and_remoteness_eq_of_unit_step (exactSlowNimDigraph_wellFounded_flip (NeZero.pos n))
    (exactSlowNimDigraph_isOutLocallyFinite n n) minPile
    isSink_exactSlowNim_self_iff minPile_step_of_exactSlowNim_self_adj x).1

/-- In `NIM(n, n)` (`[NeZero n]`), Smith's remoteness of `x` equals `minPile x`. -/
theorem remoteness_exactSlowNim_self {n : ℕ} [NeZero n] (x : Fin n → ℕ) :
    (exactSlowNimDigraph n n).remoteness (exactSlowNimDigraph_wellFounded_flip (NeZero.pos n))
      (exactSlowNimDigraph_isOutLocallyFinite n n) x = minPile x :=
  (height_and_remoteness_eq_of_unit_step (exactSlowNimDigraph_wellFounded_flip (NeZero.pos n))
    (exactSlowNimDigraph_isOutLocallyFinite n n) minPile
    isSink_exactSlowNim_self_iff minPile_step_of_exactSlowNim_self_adj x).2

/-- A position `x` in `NIM(n, n)` (`[NeZero n]`) is a P-position if and only if `minPile x` is
even. -/
theorem isPPosition_exactSlowNim_self_iff {n : ℕ} [NeZero n] (x : Fin n → ℕ) :
    (exactSlowNimDigraph n n).IsPPosition
      (exactSlowNimDigraph_wellFounded_flip (NeZero.pos n)) x ↔ Even (minPile x) := by
  rw [Digraph.isPPosition_iff_even_remoteness (hfin := exactSlowNimDigraph_isOutLocallyFinite n n),
    remoteness_exactSlowNim_self]

/-! ### Case `n = k + 1`: terminal sinks, keep-moves, M-rule, and GM-rule coincidence -/

/-- A position `x : Fin n → ℕ` is terminal for `NIM(n, n - 1)` when at least two piles are `0`. -/
def IsNimSubOneTerminal {n : ℕ} (x : Fin n → ℕ) : Prop :=
  2 ≤ (Finset.univ.filter (fun i : Fin n ↦ x i = 0)).card

/-- Definitional unfolding of `IsNimSubOneTerminal`. -/
theorem isNimSubOneTerminal_def {n : ℕ} (x : Fin n → ℕ) :
    IsNimSubOneTerminal x = (2 ≤ (Finset.univ.filter (fun i : Fin n ↦ x i = 0)).card) := rfl

/-- Characterization of `IsNimSubOneTerminal x` via zero-pile count. -/
@[simp, grind =] theorem isNimSubOneTerminal_iff {n : ℕ} {x : Fin n → ℕ} :
    IsNimSubOneTerminal x ↔ 2 ≤ (Finset.univ.filter (fun i : Fin n ↦ x i = 0)).card := Iff.rfl

/-- Decidability of `IsNimSubOneTerminal` on finite stone vectors. -/
instance instDecidableIsNimSubOneTerminal {n : ℕ} (x : Fin n → ℕ) :
    Decidable (IsNimSubOneTerminal x) :=
  decidable_of_iff _ isNimSubOneTerminal_iff.symm

/-- `IsNimSubOneTerminal x` holds if and only if `x` vanishes at two distinct coordinates. -/
theorem isNimSubOneTerminal_iff_exists_ne {n : ℕ} {x : Fin n → ℕ} :
    IsNimSubOneTerminal x ↔ ∃ i j : Fin n, i ≠ j ∧ x i = 0 ∧ x j = 0 := by
  rw [isNimSubOneTerminal_iff, (by omega : ∀ c : ℕ, 2 ≤ c ↔ 1 < c), Finset.one_lt_card_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, j, hi, hj, hij⟩ ↦ ⟨i, j, hij, hi, hj⟩,
    fun ⟨i, j, hij, hi, hj⟩ ↦ ⟨i, j, hi, hj, hij⟩⟩

/-- For `2 ≤ n`, `x` is a sink of `exactSlowNimDigraph n (n - 1)` if and only if
`IsNimSubOneTerminal x`. -/
theorem isSink_exactSlowNim_sub_one_iff {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℕ) :
    (exactSlowNimDigraph n (n - 1)).IsSink x ↔ IsNimSubOneTerminal x := by
  rw [isSink_exactSlowNimDigraph_iff, isNimSubOneTerminal_iff]
  have hpart : (Finset.univ.filter (fun i : Fin n ↦ 1 ≤ x i)).card +
      (Finset.univ.filter (fun i : Fin n ↦ ¬ 1 ≤ x i)).card = n := by
    simpa using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun i : Fin n ↦ 1 ≤ x i)
  have heq : Finset.univ.filter (fun i : Fin n ↦ ¬ 1 ≤ x i) =
      Finset.univ.filter (fun i : Fin n ↦ x i = 0) :=
    Finset.filter_congr fun i _ ↦ by omega
  rw [heq] at hpart; omega

/-- For `2 ≤ n` and a monotone vector `x : Fin n → ℕ`, `IsNimSubOneTerminal x` holds if and only if
the second-smallest coordinate `x ⟨1, hn⟩` is `0`. -/
theorem isNimSubOneTerminal_iff_of_monotone {n : ℕ} (hn : 2 ≤ n) {x : Fin n → ℕ}
    (hmono : Monotone x) :
    IsNimSubOneTerminal x ↔ x ⟨1, hn⟩ = 0 := by
  rw [isNimSubOneTerminal_iff_exists_ne]
  constructor
  · rintro ⟨i, j, hij, hi, hj⟩
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have hle := hmono (by change 1 ≤ j.1; change i.1 < j.1 at hlt; omega : (⟨1, hn⟩ : Fin n) ≤ j)
      omega
    · exact (hij rfl).elim
    · have hle := hmono (by change 1 ≤ i.1; change j.1 < i.1 at hgt; omega : (⟨1, hn⟩ : Fin n) ≤ i)
      omega
  · intro hx1
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, hn⟩
    have h01 : i₀ ≤ i₁ := by change 0 ≤ 1; omega
    have hx0 : x i₀ = 0 := Nat.eq_zero_of_le_zero ((hmono h01).trans hx1.le)
    exact ⟨i₀, i₁, by intro h; injection h with h'; omega, hx0, hx1⟩

/-- Keep coordinate `q` unchanged and decrement every other coordinate of `x : Fin n → ℕ` by `1`. -/
def keepMove {n : ℕ} (x : Fin n → ℕ) (q : Fin n) : Fin n → ℕ :=
  fun i ↦ if i = q then x i else x i - 1

/-- Definitional unfolding of `keepMove`. -/
theorem keepMove_def {n : ℕ} (x : Fin n → ℕ) (q : Fin n) :
    keepMove x q = fun i ↦ if i = q then x i else x i - 1 := rfl

/-- Coordinatewise evaluation of `keepMove x q`. -/
@[simp, grind =] theorem keepMove_apply {n : ℕ} (x : Fin n → ℕ) (q i : Fin n) :
    keepMove x q i = if i = q then x i else x i - 1 := rfl

/-- Legality predicate for keeping coordinate `q` in `NIM(n, n - 1)`: every other coordinate is
at least `1`. -/
def IsLegalKeep {n : ℕ} (x : Fin n → ℕ) (q : Fin n) : Prop :=
  ∀ i : Fin n, i ≠ q → 1 ≤ x i

/-- Definitional unfolding of `IsLegalKeep`. -/
theorem isLegalKeep_def {n : ℕ} (x : Fin n → ℕ) (q : Fin n) :
    IsLegalKeep x q = (∀ i : Fin n, i ≠ q → 1 ≤ x i) := rfl

/-- Characterization of `IsLegalKeep x q`. -/
@[simp, grind =] theorem isLegalKeep_iff {n : ℕ} {x : Fin n → ℕ} {q : Fin n} :
    IsLegalKeep x q ↔ ∀ i : Fin n, i ≠ q → 1 ≤ x i := Iff.rfl

/-- Decidability of `IsLegalKeep x q`. -/
instance instDecidableIsLegalKeep {n : ℕ} (x : Fin n → ℕ) (q : Fin n) :
    Decidable (IsLegalKeep x q) :=
  decidable_of_iff _ isLegalKeep_iff.symm

/-- When `1 ≤ n`, legal moves of `NIM(n, n - 1)` correspond to keeping a coordinate `q` satisfying
`IsLegalKeep x q`. -/
theorem exactSlowNim_sub_one_adj_iff_keepMove {n : ℕ} (hn : 1 ≤ n) (x y : Fin n → ℕ) :
    (exactSlowNimDigraph n (n - 1)).Adj x y ↔ ∃ q : Fin n, IsLegalKeep x q ∧ y = keepMove x q := by
  rw [exactSlowNimDigraph_adj_iff]
  constructor
  · rintro ⟨S, hcard, hpos, hy⟩
    have hc_card : Sᶜ.card = 1 := by rw [Finset.card_compl, Fintype.card_fin, hcard]; omega
    rcases Finset.card_eq_one.mp hc_card with ⟨q, hSc⟩
    have hmem : ∀ i : Fin n, i ∈ S ↔ i ≠ q := fun i ↦ by
      rw [← Finset.notMem_compl, hSc, Finset.mem_singleton]
    refine ⟨q, fun i hi ↦ hpos i ((hmem i).mpr hi), funext fun i ↦ ?_⟩
    rw [hy i, keepMove_apply]
    by_cases hiq : i = q
    · have hqS : q ∉ S := (hmem q).not.mpr (not_not.mpr rfl); simp [hiq, hqS]
    · have hiS : i ∈ S := (hmem i).mpr hiq; simp [hiq, hiS]
  · rintro ⟨q, hleg, rfl⟩
    refine ⟨Finset.univ.erase q, ?_, fun i hi ↦ hleg i (Finset.ne_of_mem_erase hi), fun i ↦ ?_⟩
    · rw [Finset.card_erase_of_mem (Finset.mem_univ q), Finset.card_fin]
    · rw [keepMove_apply]; by_cases hiq : i = q <;> simp [hiq]

/-- Every legal `keepMove x q` decreases the stone sum `∑ i, x i` by `n - 1`. -/
theorem sum_keepMove_of_isLegalKeep {n : ℕ} {x : Fin n → ℕ} {q : Fin n} (hq : IsLegalKeep x q) :
    ∑ i : Fin n, keepMove x q i + (n - 1) = ∑ i : Fin n, x i :=
  sum_eq_sub_of_exactSlowNim_adj ((exactSlowNim_sub_one_adj_iff_keepMove
    (Nat.one_le_iff_ne_zero.mpr fun h0 ↦ Fin.elim0 (h0 ▸ q)) x (keepMove x q)).mpr ⟨q, hq, rfl⟩)

/-- If `IsLegalKeep x q` holds for some `q`, then `x` is not terminal for `NIM(n, n - 1)`. -/
theorem not_isNimSubOneTerminal_of_isLegalKeep {n : ℕ} {x : Fin n → ℕ} {q : Fin n}
    (hq : IsLegalKeep x q) : ¬ IsNimSubOneTerminal x := by
  rw [isNimSubOneTerminal_iff_exists_ne]
  rintro ⟨i, j, hij, hi, hj⟩
  by_cases hiq : i = q
  · subst hiq; have := hq j hij.symm; omega
  · have := hq i hiq; omega

/-- When `2 ≤ n`, a legal keep-move exists at `x` if and only if `¬ IsNimSubOneTerminal x`. -/
theorem exists_isLegalKeep_iff_not_terminal {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℕ) :
    (∃ q : Fin n, IsLegalKeep x q) ↔ ¬ IsNimSubOneTerminal x := by
  refine ⟨fun ⟨q, hq⟩ ↦ not_isNimSubOneTerminal_of_isLegalKeep hq, fun hnt ↦ ?_⟩
  have hns : ¬ (exactSlowNimDigraph n (n - 1)).IsSink x :=
    (isSink_exactSlowNim_sub_one_iff hn x).not.mpr hnt
  rw [Digraph.isSink_iff] at hns; push Not at hns
  rcases hns with ⟨y, hy⟩
  rcases (exactSlowNim_sub_one_adj_iff_keepMove (by omega) x y).mp hy with ⟨q, hq, -⟩
  exact ⟨q, hq⟩

/-- Embed a stone-count vector `x : Fin n → ℕ` coordinatewise into `Fin n → ℤ`. -/
def natToIntVec {n : ℕ} (x : Fin n → ℕ) : Fin n → ℤ := fun i ↦ (x i : ℤ)

/-- Definitional unfolding of `natToIntVec`. -/
theorem natToIntVec_def {n : ℕ} (x : Fin n → ℕ) : natToIntVec x = fun i ↦ (x i : ℤ) := rfl

/-- Coordinatewise evaluation of `natToIntVec`. -/
@[simp, grind =] theorem natToIntVec_apply {n : ℕ} (x : Fin n → ℕ) (i : Fin n) :
    natToIntVec x i = (x i : ℤ) := rfl

/-- Every coordinate of `natToIntVec x` is nonnegative. -/
theorem natToIntVec_nonneg {n : ℕ} (x : Fin n → ℕ) (i : Fin n) : 0 ≤ natToIntVec x i :=
  Int.natCast_nonneg (x i)

/-- `natToIntVec x` is monotone if and only if `x` is monotone. -/
@[simp] theorem monotone_natToIntVec_iff {n : ℕ} {x : Fin n → ℕ} :
    Monotone (natToIntVec x) ↔ Monotone x :=
  ⟨fun h _ _ hij ↦ Int.ofNat_le.mp (h hij), fun h _ _ hij ↦ Int.ofNat_le.mpr (h hij)⟩

/-- Pivot chosen by the M-rule on `x : Fin n → ℕ` (`[NeZero n]`): the rightmost index attaining
`min {x i | 2 ∣ x i}` when an even pile exists, and the rightmost index attaining `max_i x_i` when
all piles are odd. -/
def mRulePivot {n : ℕ} [NeZero n] (x : Fin n → ℕ) : Fin n :=
  if h : ∃ i : Fin n, 2 ∣ x i then
    let S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ 2 ∣ x i)
    have hS : S.Nonempty := by
      rcases h with ⟨i, hi⟩; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let m : ℕ := (S.image x).min' (hS.image x)
    have hSm : (S.filter (fun i ↦ x i = m)).Nonempty := by
      rcases Finset.mem_image.mp (Finset.min'_mem (S.image x) (hS.image x)) with ⟨i, hiS, hix⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨hiS, hix⟩⟩
    (S.filter (fun i ↦ x i = m)).max' hSm
  else
    have hU : (Finset.univ : Finset (Fin n)).Nonempty := ⟨firstIdx n, Finset.mem_univ _⟩
    let M : ℕ := (Finset.univ.image x).max' (hU.image x)
    have hUM : (Finset.univ.filter (fun i : Fin n ↦ x i = M)).Nonempty := by
      rcases Finset.mem_image.mp (Finset.max'_mem _ (hU.image x)) with ⟨i, _, hix⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hix⟩⟩
    (Finset.univ.filter (fun i : Fin n ↦ x i = M)).max' hUM

/-- One M-rule move on `x : Fin n → ℕ` (`[NeZero n]`): keep `mRulePivot x` and reduce every other
pile by `1`. -/
def mRuleMove {n : ℕ} [NeZero n] (x : Fin n → ℕ) : Fin n → ℕ :=
  keepMove x (mRulePivot x)

/-- Definitional unfolding of `mRuleMove`. -/
theorem mRuleMove_def {n : ℕ} [NeZero n] (x : Fin n → ℕ) :
    mRuleMove x = fun i ↦ if i = mRulePivot x then x i else x i - 1 := rfl

/-- Coordinatewise evaluation of `mRuleMove`. -/
@[simp, grind =] theorem mRuleMove_apply {n : ℕ} [NeZero n] (x : Fin n → ℕ) (i : Fin n) :
    mRuleMove x i = if i = mRulePivot x then x i else x i - 1 := rfl

/-- The M-rule pivot on `Fin n → ℕ` coincides identically with the GM-rule pivot at `ℓ = 2` on
`natToIntVec x` (both when an even pile exists and in the all-odd fallback). -/
theorem mRulePivot_eq_gmPivot {n : ℕ} [NeZero n] (x : Fin n → ℕ) :
    mRulePivot x = gmPivot 2 (natToIntVec x) := by
  have hdvd_iff : ∀ j : Fin n, (2 : ℤ) ∣ natToIntVec x j ↔ 2 ∣ x j :=
    fun _ ↦ Int.natCast_dvd_natCast
  by_cases h : ∃ i : Fin n, 2 ∣ x i
  · symm
    unfold mRulePivot; simp only [h, ↓reduceDIte]
    set S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ 2 ∣ x i)
    have hS : S.Nonempty := by
      rcases h with ⟨i, hi⟩; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    set m : ℕ := (S.image x).min' (hS.image x)
    have hSm : (S.filter (fun i ↦ x i = m)).Nonempty := by
      rcases Finset.mem_image.mp (Finset.min'_mem (S.image x) (hS.image x)) with ⟨i, hiS, hix⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨hiS, hix⟩⟩
    set p : Fin n := (S.filter (fun i ↦ x i = m)).max' hSm
    have hp_mem : p ∈ S.filter (fun i ↦ x i = m) := Finset.max'_mem _ hSm
    have hp_S : p ∈ S := (Finset.mem_filter.mp hp_mem).1
    have hp_val : x p = m := (Finset.mem_filter.mp hp_mem).2
    refine gmPivot_eq_of_isPivot ((hdvd_iff p).mpr (Finset.mem_filter.mp hp_S).2) ?_ ?_
    · intro j hj
      have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, (hdvd_iff j).mp hj⟩
      exact Int.ofNat_le.mpr (hp_val ▸ Finset.min'_le _ _ (Finset.mem_image_of_mem x hjS))
    · intro j hj heq
      have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, (hdvd_iff j).mp hj⟩
      exact Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨hjS, (Int.ofNat_inj.mp heq).trans hp_val⟩)
  · have hno : ¬ HasMultipleOf 2 (natToIntVec x) := by
      rw [hasMultipleOf_iff]; rintro ⟨i, hi⟩; exact h ⟨i, (hdvd_iff i).mp hi⟩
    unfold mRulePivot; simp only [h, ↓reduceDIte]
    have hU : (Finset.univ : Finset (Fin n)).Nonempty := ⟨firstIdx n, Finset.mem_univ _⟩
    set M : ℕ := (Finset.univ.image x).max' (hU.image x)
    have hUM : (Finset.univ.filter (fun i : Fin n ↦ x i = M)).Nonempty := by
      rcases Finset.mem_image.mp (Finset.max'_mem _ (hU.image x)) with ⟨i, _, hix⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hix⟩⟩
    set p : Fin n := (Finset.univ.filter (fun i : Fin n ↦ x i = M)).max' hUM
    set q : Fin n := gmPivot 2 (natToIntVec x)
    have hp_val : x p = M := (Finset.mem_filter.mp (Finset.max'_mem _ hUM)).2
    have hqp : x q ≤ x p :=
      hp_val ▸ Finset.le_max' _ _ (Finset.mem_image_of_mem x (Finset.mem_univ q))
    have hpq : x p ≤ x q := Int.ofNat_le.mp (le_gmPivot_of_not_hasMultipleOf hno p)
    have heq : x p = x q := le_antisymm hpq hqp
    exact le_antisymm (le_gmPivot_of_not_hasMultipleOf_of_eq hno (congrArg Nat.cast heq))
      (Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ q, heq.symm.trans hp_val⟩))

/-- For any parameter `ℓ : ℕ` and non-terminal `x : Fin n → ℕ`, keeping `gmPivot ℓ (natToIntVec x)`
is legal: every coordinate `i ≠ gmPivot ℓ (natToIntVec x)` satisfies `1 ≤ x i`. -/
theorem isLegalKeep_gmPivot_of_not_terminal {n : ℕ} [NeZero n] (ℓ : ℕ) {x : Fin n → ℕ}
    (hterm : ¬ IsNimSubOneTerminal x) :
    IsLegalKeep x (gmPivot ℓ (natToIntVec x)) := by
  intro i hi
  by_contra hlt
  have hxi : x i = 0 := by omega
  have hxiZ : natToIntVec x i = 0 := by rw [natToIntVec_apply, hxi]; rfl
  have hp0 : natToIntVec x (gmPivot ℓ (natToIntVec x)) = 0 :=
    (gmPivot_eq_zero_of_nonneg (ℓ := ℓ) (natToIntVec_nonneg x) hxiZ).1
  have hxp : x (gmPivot ℓ (natToIntVec x)) = 0 := Int.ofNat_inj.mp hp0
  exact hterm (isNimSubOneTerminal_iff_exists_ne.mpr ⟨i, gmPivot ℓ (natToIntVec x), hi, hxi, hxp⟩)

/-- Whenever `¬ IsNimSubOneTerminal x`, `mRulePivot x` is a legal keep-coordinate. -/
theorem isLegalKeep_mRulePivot_of_not_terminal {n : ℕ} [NeZero n] {x : Fin n → ℕ}
    (hterm : ¬ IsNimSubOneTerminal x) : IsLegalKeep x (mRulePivot x) :=
  mRulePivot_eq_gmPivot x ▸ isLegalKeep_gmPivot_of_not_terminal 2 hterm

/-- Whenever `¬ IsNimSubOneTerminal x`, `mRuleMove x` is a legal move of `NIM(n, n - 1)`. -/
theorem exactSlowNim_adj_mRuleMove {n : ℕ} [NeZero n] {x : Fin n → ℕ}
    (hterm : ¬ IsNimSubOneTerminal x) :
    (exactSlowNimDigraph n (n - 1)).Adj x (mRuleMove x) :=
  (exactSlowNim_sub_one_adj_iff_keepMove (NeZero.pos n) x (mRuleMove x)).mpr
    ⟨mRulePivot x, isLegalKeep_mRulePivot_of_not_terminal hterm, rfl⟩

/-- Prior to termination (`¬ IsNimSubOneTerminal x`), `mRuleMove x` coincides with
`gmMove 2 (natToIntVec x)` without natural-number subtraction truncation. -/
theorem natToIntVec_mRuleMove {n : ℕ} [NeZero n] {x : Fin n → ℕ}
    (hterm : ¬ IsNimSubOneTerminal x) :
    natToIntVec (mRuleMove x) = gmMove 2 (natToIntVec x) := by
  ext i
  rw [natToIntVec_apply, mRuleMove_apply, gmMove_apply, ← mRulePivot_eq_gmPivot]
  split_ifs with hi
  · rfl
  · simp [Nat.cast_sub (isLegalKeep_mRulePivot_of_not_terminal hterm i hi)]

/-- Number of M-rule moves from `x : Fin n → ℕ` until reaching a terminal position in
`NIM(n, n - 1)` (`0` when `n < 2` or `IsNimSubOneTerminal x`). -/
def mRuleSteps {n : ℕ} [NeZero n] (x : Fin n → ℕ) : ℕ :=
  if _ : 2 ≤ n then
    if hterm : IsNimSubOneTerminal x then 0
    else mRuleSteps (mRuleMove x) + 1
  else 0
termination_by ∑ i : Fin n, x i
decreasing_by
  have hsum := sum_eq_sub_of_exactSlowNim_adj (exactSlowNim_adj_mRuleMove hterm)
  omega

/-- At any terminal position `x`, `mRuleSteps x = 0`. -/
theorem mRuleSteps_eq_zero_of_terminal {n : ℕ} [NeZero n] {x : Fin n → ℕ}
    (hterm : IsNimSubOneTerminal x) : mRuleSteps x = 0 := by
  rw [mRuleSteps]; split_ifs <;> rfl

/-- For `2 ≤ n` and a non-terminal position `x`, `mRuleSteps x = mRuleSteps (mRuleMove x) + 1`. -/
theorem mRuleSteps_eq_succ_of_not_terminal {n : ℕ} [NeZero n] (hn : 2 ≤ n) {x : Fin n → ℕ}
    (hterm : ¬ IsNimSubOneTerminal x) :
    mRuleSteps x = mRuleSteps (mRuleMove x) + 1 := by
  conv_lhs => rw [mRuleSteps]
  rw [dite_eq_left hn, dite_eq_right hterm]

/-- For `2 ≤ n`, `mRuleSteps x = 0` if and only if `IsNimSubOneTerminal x`. -/
theorem mRuleSteps_eq_zero_iff {n : ℕ} [NeZero n] (hn : 2 ≤ n) (x : Fin n → ℕ) :
    mRuleSteps x = 0 ↔ IsNimSubOneTerminal x := by
  refine ⟨fun h0 ↦ ?_, mRuleSteps_eq_zero_of_terminal⟩
  by_contra hnt; rw [mRuleSteps_eq_succ_of_not_terminal hn hnt] at h0; exact Nat.succ_ne_zero _ h0

/-- For every `j < mRuleSteps x`, the `j`-th M-rule iterate `(mRuleMove)^[j] x` is non-terminal. -/
theorem not_isNimSubOneTerminal_iterate_of_lt {n : ℕ} [NeZero n] {x : Fin n → ℕ} {j : ℕ}
    (hj : j < mRuleSteps x) : ¬ IsNimSubOneTerminal ((mRuleMove)^[j] x) := by
  induction j generalizing x with
  | zero =>
    intro hterm
    have hterm' : IsNimSubOneTerminal x := hterm
    rw [mRuleSteps_eq_zero_of_terminal hterm'] at hj
    exact Nat.not_lt_zero 0 hj
  | succ j ih =>
    have hnt : ¬ IsNimSubOneTerminal x := fun hterm ↦ by
      rw [mRuleSteps_eq_zero_of_terminal hterm] at hj; exact Nat.not_lt_zero _ hj
    have hn : 2 ≤ n := by
      by_contra hlt; rw [mRuleSteps, dite_eq_right hlt] at hj; exact Nat.not_lt_zero _ hj
    rw [mRuleSteps_eq_succ_of_not_terminal hn hnt] at hj
    rw [Function.iterate_succ_apply]
    exact ih (Nat.lt_of_succ_lt_succ hj)

/-- For `2 ≤ n`, iterating `mRuleMove` `mRuleSteps x` times reaches a terminal position. -/
theorem isNimSubOneTerminal_iterate_mRuleSteps {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (x : Fin n → ℕ) : IsNimSubOneTerminal ((mRuleMove)^[mRuleSteps x] x) := by
  generalize hm : mRuleSteps x = m
  induction m generalizing x with
  | zero => exact (mRuleSteps_eq_zero_iff hn x).mp hm
  | succ m ih =>
    have hnt : ¬ IsNimSubOneTerminal x := fun hterm ↦ by
      rw [mRuleSteps_eq_zero_of_terminal hterm] at hm; exact Nat.noConfusion hm
    rw [mRuleSteps_eq_succ_of_not_terminal hn hnt] at hm
    rw [Function.iterate_succ_apply]
    exact ih (mRuleMove x) (Nat.succ.inj hm)

/-- Up to termination (`j ≤ mRuleSteps x`), `gmSeq 2 (natToIntVec x) j` agrees with the `j`-th
M-rule iterate `natToIntVec ((mRuleMove)^[j] x)`. -/
theorem natToIntVec_mRuleMove_iterate {n : ℕ} [NeZero n] {x : Fin n → ℕ} {j : ℕ}
    (hj : j ≤ mRuleSteps x) :
    gmSeq 2 (natToIntVec x) j = natToIntVec ((mRuleMove)^[j] x) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hlt : j < mRuleSteps x := Nat.lt_of_succ_le hj
    rw [gmSeq_succ, ih hlt.le, Function.iterate_succ_apply',
      natToIntVec_mRuleMove (not_isNimSubOneTerminal_iterate_of_lt hlt)]

/-- No coordinate of `gmSeq 2 (natToIntVec x) j` becomes negative for `j ≤ mRuleSteps x`. -/
theorem gmSeq_two_nonneg_of_le_mRuleSteps {n : ℕ} [NeZero n] {x : Fin n → ℕ} {j : ℕ}
    (hj : j ≤ mRuleSteps x) (i : Fin n) :
    0 ≤ gmSeq 2 (natToIntVec x) j i := by
  rw [natToIntVec_mRuleMove_iterate hj]; exact natToIntVec_nonneg _ i

/-- For `2 ≤ n` and monotone `x : Fin n → ℕ`, the second-smallest coordinate of
`gmSeq 2 (natToIntVec x) j` is nonpositive if and only if `mRuleSteps x ≤ j`. -/
theorem isNimSubOneTerminal_gmSeq_iff_mRuleSteps_le {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {x : Fin n → ℕ} (hmono : Monotone x) (j : ℕ) :
    gmSeq 2 (natToIntVec x) j ⟨1, hn⟩ ≤ 0 ↔ mRuleSteps x ≤ j := by
  have hmonoZ : Monotone (natToIntVec x) := monotone_natToIntVec_iff.mpr hmono
  constructor
  · intro hle
    by_contra hlt
    have hlt' : j < mRuleSteps x := Nat.lt_of_not_ge hlt
    have heq := natToIntVec_mRuleMove_iterate hlt'.le
    have hmono_j : Monotone ((mRuleMove)^[j] x) :=
      monotone_natToIntVec_iff.mp (heq ▸ monotone_gmSeq 2 hmonoZ j)
    have h0 : ((mRuleMove)^[j] x) ⟨1, hn⟩ = 0 := by
      have hcast : (((mRuleMove)^[j] x) ⟨1, hn⟩ : ℤ) ≤ 0 := by simpa [heq] using hle
      omega
    exact not_isNimSubOneTerminal_iterate_of_lt hlt'
      ((isNimSubOneTerminal_iff_of_monotone hn hmono_j).mpr h0)
  · intro hj
    let m := mRuleSteps x
    rw [(by omega : j = m + (j - m)), gmSeq_add]
    have hle_m := gmSeq_le 2 (gmSeq 2 (natToIntVec x) m) (j - m) ⟨1, hn⟩
    have heq_m := natToIntVec_mRuleMove_iterate (le_rfl : m ≤ mRuleSteps x)
    have hmono_m : Monotone ((mRuleMove)^[m] x) :=
      monotone_natToIntVec_iff.mp (heq_m ▸ monotone_gmSeq 2 hmonoZ m)
    have hterm_m : ((mRuleMove)^[m] x) ⟨1, hn⟩ = 0 :=
      (isNimSubOneTerminal_iff_of_monotone hn hmono_m).mp
        (isNimSubOneTerminal_iterate_mRuleSteps hn x)
    have hm0 : gmSeq 2 (natToIntVec x) m ⟨1, hn⟩ = 0 := by simp [heq_m, hterm_m]
    linarith

/-! ### Concrete 3-pile benchmark verification (`NIM(3, 2)`) -/

private theorem remoteness_eq_succ_of_unique_adj {V : Type*} {G : Digraph V}
    {hwf : WellFounded (flip G.Adj)} {hfin : G.IsOutLocallyFinite} {s t : V}
    (huniq : ∀ u : V, G.Adj s u ↔ u = t) :
    G.remoteness hwf hfin s = G.remoteness hwf hfin t + 1 := by
  have hst : G.Adj s t := (huniq t).mpr rfl
  have hs : ¬ G.IsSink s := fun h ↦ h t hst
  obtain ⟨u, hsu, hu⟩ := Digraph.exists_isRemotenessOptimal (hwf := hwf) (hfin := hfin) hs
  rw [← hu, (huniq u).mp hsu]

private theorem nim32_unique_keep_zero {b c : ℕ} (hb : 1 ≤ b) (hc : 1 ≤ c) (u : Fin 3 → ℕ) :
    (exactSlowNimDigraph 3 2).Adj ![0, b, c] u ↔ u = ![0, b - 1, c - 1] := by
  rw [exactSlowNim_sub_one_adj_iff_keepMove (by decide)]
  constructor
  · rintro ⟨q, hq, rfl⟩
    have hq0 : q = 0 := by by_contra hne; have h1 := hq 0 (Ne.symm hne); simp at h1
    subst hq0; ext i; fin_cases i <;> simp
  · rintro rfl
    refine ⟨0, fun i hi ↦ ?_, by ext i; fin_cases i <;> simp⟩
    fin_cases i
    · exact (hi rfl).elim
    · simpa using hb
    · simpa using hc

/-- In `NIM(3, 2)`, the position `![0, 2, 2]` is a P-position whose Smith remoteness and M-rule
step count both equal `2`. -/
theorem remoteness_exactSlowNim_three_two_zero_two_two :
    (exactSlowNimDigraph 3 2).remoteness (exactSlowNimDigraph_wellFounded_flip (by decide))
      (exactSlowNimDigraph_isOutLocallyFinite 3 2) ![0, 2, 2] = mRuleSteps (![0, 2, 2] : Fin 3 → ℕ)
    ∧ mRuleSteps (![0, 2, 2] : Fin 3 → ℕ) = 2
    ∧ (exactSlowNimDigraph 3 2).IsPPosition (exactSlowNimDigraph_wellFounded_flip (by decide))
        ![0, 2, 2] := by
  let hwf := exactSlowNimDigraph_wellFounded_flip (n := 3) (k := 2) (by decide)
  let hfin := exactSlowNimDigraph_isOutLocallyFinite 3 2
  have hsink000 : (exactSlowNimDigraph 3 2).IsSink (![0, 0, 0] : Fin 3 → ℕ) :=
    (isSink_exactSlowNim_sub_one_iff (by decide) _).mpr (by decide)
  have hr000 : (exactSlowNimDigraph 3 2).remoteness hwf hfin ![0, 0, 0] = 0 :=
    Digraph.remoteness_eq_zero_of_isSink hsink000
  have hr011 : (exactSlowNimDigraph 3 2).remoteness hwf hfin ![0, 1, 1] = 1 := by
    rw [remoteness_eq_succ_of_unique_adj (nim32_unique_keep_zero le_rfl le_rfl), hr000]
  have hr022 : (exactSlowNimDigraph 3 2).remoteness hwf hfin ![0, 2, 2] = 2 := by
    rw [remoteness_eq_succ_of_unique_adj (nim32_unique_keep_zero (by decide) (by decide)), hr011]
  have hpiv1 : mRulePivot (![0, 2, 2] : Fin 3 → ℕ) = 0 :=
    (mRulePivot_eq_gmPivot _).trans (gmPivot_eq_of_isPivot (by decide) (by decide) (by decide))
  have hmov1 : mRuleMove (![0, 2, 2] : Fin 3 → ℕ) = ![0, 1, 1] := by
    ext i; rw [mRuleMove_apply, hpiv1]; fin_cases i <;> rfl
  have hpiv2 : mRulePivot (![0, 1, 1] : Fin 3 → ℕ) = 0 :=
    (mRulePivot_eq_gmPivot _).trans (gmPivot_eq_of_isPivot (by decide) (by decide) (by decide))
  have hmov2 : mRuleMove (![0, 1, 1] : Fin 3 → ℕ) = ![0, 0, 0] := by
    ext i; rw [mRuleMove_apply, hpiv2]; fin_cases i <;> rfl
  have hm : mRuleSteps (![0, 2, 2] : Fin 3 → ℕ) = 2 := by
    rw [mRuleSteps_eq_succ_of_not_terminal (by decide) (by decide), hmov1,
      mRuleSteps_eq_succ_of_not_terminal (by decide) (by decide), hmov2,
      mRuleSteps_eq_zero_of_terminal (by decide)]
  refine ⟨by rw [hr022, hm], hm, ?_⟩
  rw [Digraph.isPPosition_iff_even_remoteness (hfin := hfin), hr022]; decide

/-- In `NIM(3, 2)`, the position `![1, 2, 3]` is an N-position whose Smith remoteness and M-rule
step count both equal `3`. -/
theorem remoteness_exactSlowNim_three_two_one_two_three :
    (exactSlowNimDigraph 3 2).remoteness (exactSlowNimDigraph_wellFounded_flip (by decide))
      (exactSlowNimDigraph_isOutLocallyFinite 3 2) ![1, 2, 3] = mRuleSteps (![1, 2, 3] : Fin 3 → ℕ)
    ∧ mRuleSteps (![1, 2, 3] : Fin 3 → ℕ) = 3
    ∧ (exactSlowNimDigraph 3 2).IsNPosition (exactSlowNimDigraph_wellFounded_flip (by decide))
        ![1, 2, 3] := by
  let hwf := exactSlowNimDigraph_wellFounded_flip (n := 3) (k := 2) (by decide)
  let hfin := exactSlowNimDigraph_isOutLocallyFinite 3 2
  obtain ⟨hr022_eq, hm022, hP022⟩ := remoteness_exactSlowNim_three_two_zero_two_two
  have hr022 : (exactSlowNimDigraph 3 2).remoteness hwf hfin ![0, 2, 2] = 2 :=
    hr022_eq.trans hm022
  have hsink002 : (exactSlowNimDigraph 3 2).IsSink (![0, 0, 2] : Fin 3 → ℕ) :=
    (isSink_exactSlowNim_sub_one_iff (by decide) _).mpr (by decide)
  have hr002 : (exactSlowNimDigraph 3 2).remoteness hwf hfin ![0, 0, 2] = 0 :=
    Digraph.remoteness_eq_zero_of_isSink hsink002
  have hr013 : (exactSlowNimDigraph 3 2).remoteness hwf hfin ![0, 1, 3] = 1 := by
    rw [remoteness_eq_succ_of_unique_adj (nim32_unique_keep_zero le_rfl (by decide)), hr002]
  have hadj_112_002 : (exactSlowNimDigraph 3 2).Adj ![1, 1, 2] ![0, 0, 2] :=
    (exactSlowNim_sub_one_adj_iff_keepMove (by decide) _ _).mpr
      ⟨2, by decide, by ext i; fin_cases i <;> rfl⟩
  have hr112 : (exactSlowNimDigraph 3 2).remoteness hwf hfin ![1, 1, 2] = 1 := by
    have hle := Digraph.remoteness_le_succ_of_adj_even (hwf := hwf) (hfin := hfin) hadj_112_002
      (by rw [hr002]; exact Even.zero)
    have hne : (exactSlowNimDigraph 3 2).remoteness hwf hfin ![1, 1, 2] ≠ 0 :=
      (Digraph.remoteness_eq_zero_iff_isSink (hwf := hwf) (hfin := hfin)).not.mpr
        fun hs ↦ hs _ hadj_112_002
    omega
  have hadj_123_022 : (exactSlowNimDigraph 3 2).Adj ![1, 2, 3] ![0, 2, 2] :=
    (exactSlowNim_sub_one_adj_iff_keepMove (by decide) _ _).mpr
      ⟨1, by decide, by ext i; fin_cases i <;> rfl⟩
  have hr123 : (exactSlowNimDigraph 3 2).remoteness hwf hfin ![1, 2, 3] = 3 := by
    obtain ⟨u, hu_adj, hu_ev, hu_eq⟩ :=
      Digraph.exists_adj_even_remoteness_add_one_of_exists_even (hwf := hwf) (hfin := hfin)
        ⟨![0, 2, 2], hadj_123_022, by rw [hr022]; decide⟩
    rcases (exactSlowNim_sub_one_adj_iff_keepMove (by decide) ![1, 2, 3] u).mp hu_adj with
      ⟨q, -, rfl⟩
    fin_cases q
    · have hq0 : keepMove (![1, 2, 3] : Fin 3 → ℕ) 0 = ![1, 1, 2] := by ext i; fin_cases i <;> rfl
      dsimp only at hu_ev; rw [Fin.zero_eta, hq0, hr112] at hu_ev; exact absurd hu_ev (by decide)
    · have hq1 : keepMove (![1, 2, 3] : Fin 3 → ℕ) 1 = ![0, 2, 2] := by ext i; fin_cases i <;> rfl
      dsimp only at hu_eq; rw [Fin.mk_one, hq1, hr022] at hu_eq; exact hu_eq.symm
    · have hq2 : keepMove (![1, 2, 3] : Fin 3 → ℕ) ⟨2, by omega⟩ = ![0, 1, 3] := by
        ext i; fin_cases i <;> rfl
      dsimp only at hu_ev; rw [hq2, hr013] at hu_ev; exact absurd hu_ev (by decide)
  have hpiv : mRulePivot (![1, 2, 3] : Fin 3 → ℕ) = 1 :=
    (mRulePivot_eq_gmPivot _).trans (gmPivot_eq_of_isPivot (by decide) (by decide) (by decide))
  have hmov : mRuleMove (![1, 2, 3] : Fin 3 → ℕ) = ![0, 2, 2] := by
    ext i; rw [mRuleMove_apply, hpiv]; fin_cases i <;> rfl
  have hm123 : mRuleSteps (![1, 2, 3] : Fin 3 → ℕ) = 3 := by
    rw [mRuleSteps_eq_succ_of_not_terminal (by decide) (by decide), hmov, hm022]
  exact ⟨by rw [hr123, hm123], hm123, ⟨![0, 2, 2], hadj_123_022, hP022⟩⟩

/-! ### Uniform optimality: invariance under shifts divisible by `ℓ` and odd-shift sharpness -/

/-- Shifting every coordinate of `x : Fin n → ℤ` by an integer `c` divisible by `ℓ` preserves
`HasMultipleOf ℓ`. -/
theorem hasMultipleOf_add_const_iff {n : ℕ} {ℓ : ℕ} (x : Fin n → ℤ) {c : ℤ}
    (hc : (ℓ : ℤ) ∣ c) :
    HasMultipleOf ℓ (fun i ↦ x i + c) ↔ HasMultipleOf ℓ x := by
  simp only [hasMultipleOf_iff, dvd_add_left hc]

/-- Shifting every coordinate of `x : Fin n → ℤ` by `c` with `(ℓ : ℤ) ∣ c` leaves `gmPivot ℓ`
unchanged. -/
theorem gmPivot_add_const {n : ℕ} [NeZero n] {ℓ : ℕ} (x : Fin n → ℤ) {c : ℤ}
    (hc : (ℓ : ℤ) ∣ c) :
    gmPivot ℓ (fun i ↦ x i + c) = gmPivot ℓ x := by
  by_cases hmult : HasMultipleOf ℓ x
  · refine gmPivot_eq_of_isPivot (dvd_add (gmPivot_dvd hmult) hc) ?_ ?_
    · intro j hj; linarith [gmPivot_le_of_dvd ((dvd_add_left hc).mp hj)]
    · intro j hj heq; exact le_gmPivot_of_dvd_of_eq ((dvd_add_left hc).mp hj) (by linarith)
  · have hmult' : ¬ HasMultipleOf ℓ (fun i ↦ x i + c) :=
      (hasMultipleOf_add_const_iff x hc).not.mpr hmult
    set p := gmPivot ℓ x; set q := gmPivot ℓ (fun i ↦ x i + c)
    have hpq : x p + c ≤ x q + c := le_gmPivot_of_not_hasMultipleOf hmult' p
    have hqp : x q ≤ x p := le_gmPivot_of_not_hasMultipleOf hmult q
    exact le_antisymm (le_gmPivot_of_not_hasMultipleOf_of_eq hmult (by linarith))
      (le_gmPivot_of_not_hasMultipleOf_of_eq hmult' (by linarith))

/-- Shifting every coordinate by `c` with `(ℓ : ℤ) ∣ c` commutes with `gmMove ℓ`. -/
theorem gmMove_add_const {n : ℕ} [NeZero n] {ℓ : ℕ} (x : Fin n → ℤ) {c : ℤ}
    (hc : (ℓ : ℤ) ∣ c) :
    gmMove ℓ (fun i ↦ x i + c) = fun i ↦ gmMove ℓ x i + c := by
  ext i; rw [gmMove_apply, gmMove_apply, gmPivot_add_const x hc]; split_ifs <;> ring

/-- Shifting every coordinate by `c` with `(ℓ : ℤ) ∣ c` commutes with `gmSeq ℓ` at every step `j`.
-/
theorem gmSeq_add_const {n : ℕ} [NeZero n] {ℓ : ℕ} (x : Fin n → ℤ) {c : ℤ}
    (hc : (ℓ : ℤ) ∣ c) (j : ℕ) :
    gmSeq ℓ (fun i ↦ x i + c) j = fun i ↦ gmSeq ℓ x j i + c := by
  induction j with
  | zero => rfl
  | succ j ih => rw [gmSeq_succ, gmSeq_succ, ih, gmMove_add_const _ hc]

/-- For `(ℓ : ℤ) ∣ c`, the set of coordinates of `gmSeq ℓ (fun k ↦ x k + c) j` bounded above by
`c` is identical to the set of nonpositive coordinates of `gmSeq ℓ x j`. -/
theorem setOf_gmSeq_add_const_le_eq {n : ℕ} [NeZero n] {ℓ : ℕ} (x : Fin n → ℤ) {c : ℤ}
    (hc : (ℓ : ℤ) ∣ c) (j : ℕ) :
    {i : Fin n | gmSeq ℓ (fun k ↦ x k + c) j i ≤ c} = {i : Fin n | gmSeq ℓ x j i ≤ 0} := by
  ext i
  simp only [Set.mem_ofPred_eq, gmSeq_add_const x hc j]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- For `(ℓ : ℤ) ∣ c` and any threshold count `d : ℕ`, `gmSeq ℓ (fun k ↦ x k + c) j` has at least
`d` entries `≤ c` if and only if `gmSeq ℓ x j` has at least `d` nonpositive entries. -/
theorem card_gmSeq_add_const_le_iff {n : ℕ} [NeZero n] {ℓ : ℕ} (x : Fin n → ℤ) {c : ℤ}
    (hc : (ℓ : ℤ) ∣ c) (d j : ℕ) :
    d ≤ (Finset.univ.filter (fun i : Fin n ↦ gmSeq ℓ (fun k ↦ x k + c) j i ≤ c)).card ↔
      d ≤ (Finset.univ.filter (fun i : Fin n ↦ gmSeq ℓ x j i ≤ 0)).card := by
  have hfilt : Finset.univ.filter (fun i : Fin n ↦ gmSeq ℓ (fun k ↦ x k + c) j i ≤ c) =
      Finset.univ.filter (fun i : Fin n ↦ gmSeq ℓ x j i ≤ 0) :=
    Finset.filter_congr fun i _ ↦ by
      rw [gmSeq_add_const x hc j]; dsimp only
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hfilt]

/-- At `ℓ = 2`, shifting every coordinate by any even integer `c : ℤ` preserves `gmPivot 2`,
commutes with `gmSeq 2`, and leaves the finish threshold set `{i | gmSeq 2 (x + c) j i ≤ c}`
equal to `{i | gmSeq 2 x j i ≤ 0}`. -/
theorem gmSeq_two_add_even_invariance {n : ℕ} [NeZero n] (x : Fin n → ℤ) {c : ℤ} (hc : Even c)
    (j : ℕ) :
    gmPivot 2 (fun i ↦ x i + c) = gmPivot 2 x ∧
      gmSeq 2 (fun i ↦ x i + c) j = (fun i ↦ gmSeq 2 x j i + c) ∧
      {i : Fin n | gmSeq 2 (fun k ↦ x k + c) j i ≤ c} = {i : Fin n | gmSeq 2 x j i ≤ 0} := by
  have hdvd : (2 : ℤ) ∣ c := even_iff_two_dvd.mp hc
  exact ⟨gmPivot_add_const x hdvd, gmSeq_add_const x hdvd j, setOf_gmSeq_add_const_le_eq x hdvd j⟩

/-- Odd-shift sharpness witness (`c = 1`, `ℓ = 2`, `x = ![0, 1]`): `gmPivot 2 ![0, 1] = 0`,
whereas shifting by `1` gives `![1, 2]` with `gmPivot 2 ![1, 2] = 1`, showing that evenness of `c`
is essential for `ℓ = 2` shift invariance. -/
theorem gmPivot_two_add_one_ne :
    gmPivot 2 (![0, 1] : Fin 2 → ℤ) = 0 ∧
      gmPivot 2 (fun i : Fin 2 ↦ (![0, 1] : Fin 2 → ℤ) i + 1) = 1 ∧
      gmPivot 2 (![1, 2] : Fin 2 → ℤ) = 1 := by
  have h01 : gmPivot 2 (![0, 1] : Fin 2 → ℤ) = 0 :=
    gmPivot_eq_of_isPivot (by decide) (by decide) (by decide)
  have h12 : gmPivot 2 (![1, 2] : Fin 2 → ℤ) = 1 :=
    gmPivot_eq_of_isPivot (by decide) (by decide) (by decide)
  have hshift : (fun i : Fin 2 ↦ (![0, 1] : Fin 2 → ℤ) i + 1) = ![1, 2] := by
    ext i; fin_cases i <;> rfl
  exact ⟨h01, hshift.symm ▸ h12, h12⟩

/-! ### `ℓ`-player `NIM(n, n - 1)` and uniform GM Nash equilibria -/

/-- A uniform (position-based) strategy in `NIM(n, n - 1)`, assigning to each position `x` a kept
coordinate `choose x` that is legal whenever at least one legal keep-move exists at `x`. -/
@[ext]
structure MultiplayerStrategy (n : ℕ) : Type where
  /-- Coordinate index kept unchanged at position `x`. -/
  choose : (Fin n → ℕ) → Fin n
  /-- Legality of `choose x` whenever `x` admits a legal keep-move. -/
  legal : ∀ x : Fin n → ℕ, (∃ q : Fin n, IsLegalKeep x q) → IsLegalKeep x (choose x)

/-- For `2 ≤ n` and a non-terminal position `x`, any `MultiplayerStrategy n` selects a legal
keep-coordinate. -/
theorem MultiplayerStrategy.isLegalKeep_of_not_terminal {n : ℕ} (s : MultiplayerStrategy n)
    (hn : 2 ≤ n) {x : Fin n → ℕ} (hterm : ¬ IsNimSubOneTerminal x) :
    IsLegalKeep x (s.choose x) :=
  s.legal x ((exists_isLegalKeep_iff_not_terminal hn x).mpr hterm)

/-- The uniform GM-strategy for `NIM(n, n - 1)` with parameter `ℓ`, keeping
`gmPivot ℓ (natToIntVec x)` at every position `x`. -/
def gmMultiplayerStrategy (n ℓ : ℕ) [NeZero n] : MultiplayerStrategy n where
  choose x := gmPivot ℓ (natToIntVec x)
  legal := by
    intro x ⟨_, hq⟩
    exact isLegalKeep_gmPivot_of_not_terminal ℓ (not_isNimSubOneTerminal_of_isLegalKeep hq)

/-- Coordinate choice of `gmMultiplayerStrategy n ℓ` at `x` is `gmPivot ℓ (natToIntVec x)`. -/
@[simp, grind =] theorem gmMultiplayerStrategy_choose (n ℓ : ℕ) [NeZero n] (x : Fin n → ℕ) :
    (gmMultiplayerStrategy n ℓ).choose x = gmPivot ℓ (natToIntVec x) := rfl

/-- Next player `(turn + 1) mod ℓ` in cyclic turn order among `Fin ℓ`. -/
def nextPlayer {ℓ : ℕ} [NeZero ℓ] (turn : Fin ℓ) : Fin ℓ :=
  ⟨(turn.1 + 1) % ℓ, Nat.mod_lt _ (NeZero.pos ℓ)⟩

/-- Underlying natural number of `nextPlayer turn`. -/
@[simp, grind =] theorem val_nextPlayer {ℓ : ℕ} [NeZero ℓ] (turn : Fin ℓ) :
    (nextPlayer turn).1 = (turn.1 + 1) % ℓ := rfl

/-- Play outcome `(loser, remainingLength)` of `ℓ`-player `NIM(n, n - 1)` (`2 ≤ n`, `[NeZero ℓ]`)
under strategy profile `σ`, starting at position `x` with player `turn` to move. -/
def multiplayerOutcome {n ℓ : ℕ} (hn : 2 ≤ n) [NeZero ℓ]
    (σ : Fin ℓ → MultiplayerStrategy n) (x : Fin n → ℕ) (turn : Fin ℓ) : Fin ℓ × ℕ :=
  if hterm : IsNimSubOneTerminal x then
    (turn, 0)
  else
    let res := multiplayerOutcome hn σ (keepMove x ((σ turn).choose x)) (nextPlayer turn)
    (res.1, res.2 + 1)
termination_by ∑ i : Fin n, x i
decreasing_by
  have hsum := sum_keepMove_of_isLegalKeep ((σ turn).isLegalKeep_of_not_terminal hn hterm)
  omega

/-- At a terminal position `x`, `multiplayerOutcome` terminates immediately with `(turn, 0)`. -/
theorem multiplayerOutcome_of_terminal {n ℓ : ℕ} (hn : 2 ≤ n) [NeZero ℓ]
    (σ : Fin ℓ → MultiplayerStrategy n) {x : Fin n → ℕ} (hterm : IsNimSubOneTerminal x)
    (turn : Fin ℓ) :
    multiplayerOutcome hn σ x turn = (turn, 0) := by
  rw [multiplayerOutcome, dite_eq_left hterm]

/-- At a non-terminal position `x`, `multiplayerOutcome` steps to `keepMove x ((σ turn).choose x)`
and `nextPlayer turn`, incrementing play length by `1`. -/
theorem multiplayerOutcome_of_not_terminal {n ℓ : ℕ} (hn : 2 ≤ n) [NeZero ℓ]
    (σ : Fin ℓ → MultiplayerStrategy n) {x : Fin n → ℕ} (hterm : ¬ IsNimSubOneTerminal x)
    (turn : Fin ℓ) :
    multiplayerOutcome hn σ x turn =
      let res := multiplayerOutcome hn σ (keepMove x ((σ turn).choose x)) (nextPlayer turn)
      (res.1, res.2 + 1) := by
  conv_lhs => rw [multiplayerOutcome]
  rw [dite_eq_right hterm]

private theorem multiplayerOutcome_fst_and_bound {n ℓ : ℕ} (hn : 2 ≤ n) [NeZero ℓ]
    (σ : Fin ℓ → MultiplayerStrategy n) (x : Fin n → ℕ) (turn : Fin ℓ) :
    (multiplayerOutcome hn σ x turn).1.1 =
      (turn.1 + (multiplayerOutcome hn σ x turn).2) % ℓ ∧
    (multiplayerOutcome hn σ x turn).2 ≤ ∑ i : Fin n, x i := by
  generalize hs : (∑ i : Fin n, x i) = s
  induction s using Nat.strongRecOn generalizing x turn with
  | ind s ih =>
    by_cases hterm : IsNimSubOneTerminal x
    · simp [multiplayerOutcome_of_terminal hn σ hterm, Nat.mod_eq_of_lt turn.2]
    · have hsum := sum_keepMove_of_isLegalKeep ((σ turn).isLegalKeep_of_not_terminal hn hterm)
      have hlt : ∑ i : Fin n, keepMove x ((σ turn).choose x) i < s := by omega
      obtain ⟨hfst, hsnd⟩ := ih _ hlt (keepMove x ((σ turn).choose x)) (nextPlayer turn) rfl
      rw [multiplayerOutcome_of_not_terminal hn σ hterm]
      dsimp only
      refine ⟨?_, by omega⟩
      rw [hfst, val_nextPlayer, Nat.mod_add_mod, Nat.add_assoc,
        Nat.add_comm 1 (multiplayerOutcome hn σ _ _).2]

/-- The losing player in `ℓ`-player `NIM(n, n - 1)` from initial position `x₀` (starting with
player `0`). -/
def multiplayerLoser {n ℓ : ℕ} (hn : 2 ≤ n) [NeZero ℓ]
    (σ : Fin ℓ → MultiplayerStrategy n) (x₀ : Fin n → ℕ) : Fin ℓ :=
  (multiplayerOutcome hn σ x₀ (firstIdx ℓ)).1

/-- Definitional unfolding of `multiplayerLoser`. -/
theorem multiplayerLoser_def {n ℓ : ℕ} (hn : 2 ≤ n) [NeZero ℓ]
    (σ : Fin ℓ → MultiplayerStrategy n) (x₀ : Fin n → ℕ) :
    multiplayerLoser hn σ x₀ = (multiplayerOutcome hn σ x₀ (firstIdx ℓ)).1 := rfl

/-- Total number of moves played in `ℓ`-player `NIM(n, n - 1)` from initial position `x₀` (starting
with player `0`). -/
def multiplayerPlayLength {n ℓ : ℕ} (hn : 2 ≤ n) [NeZero ℓ]
    (σ : Fin ℓ → MultiplayerStrategy n) (x₀ : Fin n → ℕ) : ℕ :=
  (multiplayerOutcome hn σ x₀ (firstIdx ℓ)).2

/-- Definitional unfolding of `multiplayerPlayLength`. -/
theorem multiplayerPlayLength_def {n ℓ : ℕ} (hn : 2 ≤ n) [NeZero ℓ]
    (σ : Fin ℓ → MultiplayerStrategy n) (x₀ : Fin n → ℕ) :
    multiplayerPlayLength hn σ x₀ = (multiplayerOutcome hn σ x₀ (firstIdx ℓ)).2 := rfl

/-- Because turns cycle modulo `ℓ` starting at `0`, the losing player equals
`multiplayerPlayLength hn σ x₀ mod ℓ`. -/
theorem multiplayerLoser_eq_mod {n ℓ : ℕ} (hn : 2 ≤ n) [NeZero ℓ]
    (σ : Fin ℓ → MultiplayerStrategy n) (x₀ : Fin n → ℕ) :
    multiplayerLoser hn σ x₀ =
      ⟨multiplayerPlayLength hn σ x₀ % ℓ, Nat.mod_lt _ (NeZero.pos ℓ)⟩ := by
  ext
  simpa [multiplayerLoser, multiplayerPlayLength] using
    (multiplayerOutcome_fst_and_bound hn σ x₀ (firstIdx ℓ)).1

/-- Every play from `x₀` in `ℓ`-player `NIM(n, n - 1)` has length at most `∑ i, x₀ i`. -/
theorem multiplayerPlayLength_le_sum {n ℓ : ℕ} (hn : 2 ≤ n) [NeZero ℓ]
    (σ : Fin ℓ → MultiplayerStrategy n) (x₀ : Fin n → ℕ) :
    multiplayerPlayLength hn σ x₀ ≤ ∑ i : Fin n, x₀ i :=
  (multiplayerOutcome_fst_and_bound hn σ x₀ (firstIdx ℓ)).2

/-- At `ℓ = 2`, when both players follow `gmMultiplayerStrategy n 2`, the multiplayer play length
from `x₀` equals `mRuleSteps x₀`. -/
theorem multiplayerPlayLength_gm_two {n : ℕ} (hn : 2 ≤ n) (x₀ : Fin n → ℕ) :
    multiplayerPlayLength hn (fun _ : Fin 2 ↦ @gmMultiplayerStrategy n 2 ⟨by omega⟩) x₀ =
      @mRuleSteps n ⟨by omega⟩ x₀ := by
  let instN : NeZero n := ⟨by omega⟩
  suffices ∀ (x : Fin n → ℕ) (turn : Fin 2),
      (multiplayerOutcome hn (fun _ : Fin 2 ↦ gmMultiplayerStrategy n 2) x turn).2 =
        mRuleSteps x from this x₀ (firstIdx 2)
  intro x turn; generalize hm : mRuleSteps x = m
  induction m generalizing x turn with
  | zero =>
    simp [multiplayerOutcome_of_terminal hn _ ((mRuleSteps_eq_zero_iff hn x).mp hm)]
  | succ m ih =>
    have hnt : ¬ IsNimSubOneTerminal x := fun hterm ↦ by
      rw [mRuleSteps_eq_zero_of_terminal hterm] at hm; exact Nat.noConfusion hm
    rw [mRuleSteps_eq_succ_of_not_terminal hn hnt] at hm
    rw [multiplayerOutcome_of_not_terminal hn _ hnt]
    dsimp only; rw [gmMultiplayerStrategy_choose, ← mRulePivot_eq_gmPivot]
    change (multiplayerOutcome hn _ (mRuleMove x) (nextPlayer turn)).2 + 1 = m + 1
    rw [ih (mRuleMove x) (nextPlayer turn) (Nat.succ.inj hm)]

/-- Payoff of player `p` in `ℓ`-player `NIM(n, n - 1)` from initial position `x₀` with horizon
constant `C`: the loser receives `-(C - L)` and each of the `ℓ - 1` winners receives
`(C - L) / (ℓ - 1)`, where `L = multiplayerPlayLength hn σ x₀`. -/
noncomputable def multiplayerPayoff {n ℓ : ℕ} (hn : 2 ≤ n) [NeZero ℓ] (x₀ : Fin n → ℕ)
    (C : ℝ) (p : Fin ℓ) (σ : Fin ℓ → MultiplayerStrategy n) : ℝ :=
  let L : ℝ := multiplayerPlayLength hn σ x₀
  if multiplayerLoser hn σ x₀ = p then -(C - L) else (C - L) / ((ℓ : ℝ) - 1)

/-- Definitional unfolding of `multiplayerPayoff`. -/
theorem multiplayerPayoff_def {n ℓ : ℕ} (hn : 2 ≤ n) [NeZero ℓ] (x₀ : Fin n → ℕ)
    (C : ℝ) (p : Fin ℓ) (σ : Fin ℓ → MultiplayerStrategy n) :
    multiplayerPayoff hn x₀ C p σ =
      if multiplayerLoser hn σ x₀ = p then -(C - (multiplayerPlayLength hn σ x₀ : ℝ))
      else (C - (multiplayerPlayLength hn σ x₀ : ℝ)) / ((ℓ : ℝ) - 1) := rfl

/-- For `2 ≤ ℓ`, `multiplayerPayoff` is a zero-sum game: payoffs across `Fin ℓ` sum to `0`. -/
theorem sum_multiplayerPayoff_eq_zero {n ℓ : ℕ} (hn : 2 ≤ n) [NeZero ℓ] (hℓ : 2 ≤ ℓ)
    (x₀ : Fin n → ℕ) (C : ℝ) (σ : Fin ℓ → MultiplayerStrategy n) :
    ∑ p : Fin ℓ, multiplayerPayoff hn x₀ C p σ = 0 := by
  set loser := multiplayerLoser hn σ x₀
  set L : ℝ := (multiplayerPlayLength hn σ x₀ : ℝ)
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ loser)]
  have hloser : multiplayerPayoff hn x₀ C loser σ = -(C - L) := by
    simp [multiplayerPayoff, loser, L]
  have hwin : ∑ p ∈ Finset.univ.erase loser, multiplayerPayoff hn x₀ C p σ = C - L := by
    have hcongr : ∀ p ∈ Finset.univ.erase loser,
        multiplayerPayoff hn x₀ C p σ = (C - L) / ((ℓ : ℝ) - 1) := fun p hp ↦ by
      simp [multiplayerPayoff, loser, L, (Finset.ne_of_mem_erase hp).symm]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ loser), Finset.card_fin, nsmul_eq_mul,
      Nat.cast_sub (by omega : 1 ≤ ℓ), Nat.cast_one]
    have hne0 : (ℓ : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (ℓ : ℝ) := Nat.ofNat_le_cast.mpr hℓ; linarith
    exact mul_div_cancel₀ (C - L) hne0
  rw [hloser, hwin]; ring

/-- Ordinal comparison of `multiplayerPayoff` for `2 ≤ ℓ` and any `C` strictly exceeding both play
lengths: winners strictly beat losers, winners prefer shorter plays, and losers prefer longer
plays, independently of `C`. -/
theorem multiplayerPayoff_le_iff {n ℓ : ℕ} (hn : 2 ≤ n) [NeZero ℓ] (hℓ : 2 ≤ ℓ)
    {x₀ : Fin n → ℕ} {C : ℝ} {p : Fin ℓ} {τ₁ τ₂ : Fin ℓ → MultiplayerStrategy n}
    (hC₁ : (multiplayerPlayLength hn τ₁ x₀ : ℝ) < C)
    (hC₂ : (multiplayerPlayLength hn τ₂ x₀ : ℝ) < C) :
    multiplayerPayoff hn x₀ C p τ₁ ≤ multiplayerPayoff hn x₀ C p τ₂ ↔
      (multiplayerLoser hn τ₁ x₀ = p ∧ multiplayerLoser hn τ₂ x₀ ≠ p) ∨
      (multiplayerLoser hn τ₁ x₀ = p ∧ multiplayerLoser hn τ₂ x₀ = p ∧
        multiplayerPlayLength hn τ₁ x₀ ≤ multiplayerPlayLength hn τ₂ x₀) ∨
      (multiplayerLoser hn τ₁ x₀ ≠ p ∧ multiplayerLoser hn τ₂ x₀ ≠ p ∧
        multiplayerPlayLength hn τ₂ x₀ ≤ multiplayerPlayLength hn τ₁ x₀) := by
  have hℓ1 : (0 : ℝ) < (ℓ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (ℓ : ℝ) := Nat.ofNat_le_cast.mpr hℓ; linarith
  rw [multiplayerPayoff_def, multiplayerPayoff_def]
  split_ifs with h1 h2 h2
  · refine ⟨fun h ↦ .inr (.inl ⟨h1, h2, Nat.cast_le (α := ℝ).mp (by linarith)⟩), ?_⟩
    rintro (⟨-, hne⟩ | ⟨-, -, hle⟩ | ⟨hne, -⟩)
    · exact (hne h2).elim
    · linarith [Nat.cast_le (α := ℝ).mpr hle]
    · exact (hne h1).elim
  · have hpos := div_pos (by linarith : 0 < C - (multiplayerPlayLength hn τ₂ x₀ : ℝ)) hℓ1
    exact ⟨fun _ ↦ .inl ⟨h1, h2⟩, fun _ ↦ by linarith⟩
  · have hpos := div_pos (by linarith : 0 < C - (multiplayerPlayLength hn τ₁ x₀ : ℝ)) hℓ1
    refine ⟨fun h ↦ by exfalso; linarith, fun h ↦ ?_⟩
    rcases h with ⟨heq, -⟩ | ⟨heq, -⟩ | ⟨-, heq, -⟩
    · exact (h1 heq).elim
    · exact (h1 heq).elim
    · exact (heq h2).elim
  · rw [div_le_div_iff_of_pos_right hℓ1]
    refine ⟨fun h ↦ .inr (.inr ⟨h1, h2, Nat.cast_le (α := ℝ).mp (by linarith)⟩), ?_⟩
    rintro (⟨heq, -⟩ | ⟨heq, -⟩ | ⟨-, -, hle⟩)
    · exact (h1 heq).elim
    · exact (h1 heq).elim
    · linarith [Nat.cast_le (α := ℝ).mpr hle]

/-- For `2 ≤ ℓ`, whether a strategy profile `σ` is a pure Nash equilibrium of `multiplayerPayoff`
is independent of the choice of constant `C` strictly exceeding all play lengths from `x₀`. -/
theorem isNashEquilibrium_multiplayerPayoff_iff {n ℓ : ℕ} (hn : 2 ≤ n) [NeZero ℓ] (hℓ : 2 ≤ ℓ)
    (x₀ : Fin n → ℕ) {C₁ C₂ : ℝ}
    (hC₁ : ∀ τ : Fin ℓ → MultiplayerStrategy n, (multiplayerPlayLength hn τ x₀ : ℝ) < C₁)
    (hC₂ : ∀ τ : Fin ℓ → MultiplayerStrategy n, (multiplayerPlayLength hn τ x₀ : ℝ) < C₂)
    (σ : Fin ℓ → MultiplayerStrategy n) :
    GameTheory.IsNashEquilibrium (multiplayerPayoff hn x₀ C₁) σ ↔
      GameTheory.IsNashEquilibrium (multiplayerPayoff hn x₀ C₂) σ := by
  simp only [GameTheory.isNashEquilibrium_iff]
  refine forall_congr' fun p ↦ forall_congr' fun s ↦ ?_
  rw [multiplayerPayoff_le_iff hn hℓ (hC₁ _) (hC₁ _),
    multiplayerPayoff_le_iff hn hℓ (hC₂ _) (hC₂ _)]

/-- Predicate asserting that for fixed `(n, ℓ)` (`2 ≤ n`, `[NeZero ℓ]`), the `ℓ`-tuple of uniform
GM-strategies forms a pure Nash equilibrium of `multiplayerPayoff hn x₀ C` from every initial
position `x₀` and every constant `C` exceeding all play lengths from `x₀`. -/
def IsGMUniformNashAt (n ℓ : ℕ) (hn : 2 ≤ n) [NeZero ℓ] : Prop :=
  have : NeZero n := ⟨by omega⟩
  ∀ (x₀ : Fin n → ℕ) (C : ℝ),
    (∀ σ : Fin ℓ → MultiplayerStrategy n, (multiplayerPlayLength hn σ x₀ : ℝ) < C) →
      GameTheory.IsNashEquilibrium (multiplayerPayoff hn x₀ C)
        (fun _ : Fin ℓ ↦ gmMultiplayerStrategy n ℓ)

/-- Definitional unfolding of `IsGMUniformNashAt`. -/
theorem isGMUniformNashAt_def (n ℓ : ℕ) (hn : 2 ≤ n) [NeZero ℓ] :
    IsGMUniformNashAt n ℓ hn =
      (∀ (x₀ : Fin n → ℕ) (C : ℝ),
        (∀ σ : Fin ℓ → MultiplayerStrategy n, (multiplayerPlayLength hn σ x₀ : ℝ) < C) →
          GameTheory.IsNashEquilibrium (multiplayerPayoff hn x₀ C)
            (fun _ : Fin ℓ ↦ @gmMultiplayerStrategy n ℓ ⟨by omega⟩)) := rfl

/-- For `2 ≤ ℓ`, `IsGMUniformNashAt n ℓ hn` is equivalent to Nash equilibrium holding for every
`x₀` and every `C > ∑ i, x₀ i`. -/
theorem isGMUniformNashAt_iff_sum_lt {n ℓ : ℕ} (hn : 2 ≤ n) [NeZero ℓ] (hℓ : 2 ≤ ℓ) :
    IsGMUniformNashAt n ℓ hn ↔
      ∀ (x₀ : Fin n → ℕ) (C : ℝ), (∑ i : Fin n, (x₀ i : ℝ)) < C →
        GameTheory.IsNashEquilibrium (multiplayerPayoff hn x₀ C)
          (fun _ : Fin ℓ ↦ @gmMultiplayerStrategy n ℓ ⟨by omega⟩) := by
  constructor
  · intro h x₀ C hC
    refine h x₀ C fun σ ↦ lt_of_le_of_lt ?_ hC
    exact_mod_cast multiplayerPlayLength_le_sum hn σ x₀
  · intro h x₀ C hC
    let C' : ℝ := (∑ i : Fin n, (x₀ i : ℝ)) + 1
    have hC' : ∀ τ : Fin ℓ → MultiplayerStrategy n,
        (multiplayerPlayLength hn τ x₀ : ℝ) < C' := fun τ ↦ by
      have hle : (multiplayerPlayLength hn τ x₀ : ℝ) ≤ ∑ i : Fin n, (x₀ i : ℝ) := by
        exact_mod_cast multiplayerPlayLength_le_sum hn τ x₀
      linarith
    exact (isNashEquilibrium_multiplayerPayoff_iff hn hℓ x₀ hC hC' _).mpr
      (h x₀ C' (by linarith))

/-- Statement of the Gurvich–Naumova conjecture that for all `n ≥ 2` and `ℓ ≥ 2`, the `ℓ` uniform
GM-strategies form a pure Nash equilibrium of `ℓ`-player `NIM(n, n - 1)`. -/
def GMUniformNashConjecture : Prop :=
  ∀ (n ℓ : ℕ) (hn : 2 ≤ n) (hℓ : 2 ≤ ℓ), @IsGMUniformNashAt n ℓ hn ⟨by omega⟩

/-- Definitional unfolding of `GMUniformNashConjecture`. -/
theorem gmUniformNashConjecture_def :
    GMUniformNashConjecture =
      ∀ (n ℓ : ℕ) (hn : 2 ≤ n) (hℓ : 2 ≤ ℓ), @IsGMUniformNashAt n ℓ hn ⟨by omega⟩ := rfl

/-- Characterization of `GMUniformNashConjecture`. -/
@[simp, grind =] theorem gmUniformNashConjecture_iff :
    GMUniformNashConjecture ↔
      ∀ (n ℓ : ℕ) (hn : 2 ≤ n) (hℓ : 2 ≤ ℓ), @IsGMUniformNashAt n ℓ hn ⟨by omega⟩ := Iff.rfl

/-! ### Positive resolution for `n = 2` and refutation at `n = 3, ℓ = 3` -/

private theorem isNimSubOneTerminal_two_iff (x : Fin 2 → ℕ) :
    IsNimSubOneTerminal x ↔ x 0 + x 1 = 0 := by
  rw [isNimSubOneTerminal_iff_exists_ne]
  refine ⟨fun ⟨i, j, hij, hi, hj⟩ ↦ ?_, fun h ↦ ⟨0, 1, by decide, by omega, by omega⟩⟩
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · simp only [Fin.zero_eta, Fin.mk_one] at hi hj; omega
  · simp only [Fin.mk_one, Fin.zero_eta] at hi hj; omega
  · exact (hij rfl).elim

/-- For `n = 2`, every strategy profile `σ` produces exact play length `x₀ 0 + x₀ 1` and loser
`(x₀ 0 + x₀ 1) mod ℓ`. -/
theorem multiplayerPlayLength_two {ℓ : ℕ} [NeZero ℓ] (σ : Fin ℓ → MultiplayerStrategy 2)
    (x₀ : Fin 2 → ℕ) :
    multiplayerPlayLength le_rfl σ x₀ = x₀ 0 + x₀ 1 ∧
      multiplayerLoser le_rfl σ x₀ = ⟨(x₀ 0 + x₀ 1) % ℓ, Nat.mod_lt _ (NeZero.pos ℓ)⟩ := by
  have hlen : ∀ (x : Fin 2 → ℕ) (turn : Fin ℓ),
      (multiplayerOutcome le_rfl σ x turn).2 = x 0 + x 1 := by
    intro x turn; generalize hs : x 0 + x 1 = s
    induction s generalizing x turn with
    | zero =>
      simp [multiplayerOutcome_of_terminal le_rfl σ ((isNimSubOneTerminal_two_iff x).mpr hs)]
    | succ s ih =>
      have hnt : ¬ IsNimSubOneTerminal x := by rw [isNimSubOneTerminal_two_iff]; omega
      have hsum := sum_keepMove_of_isLegalKeep ((σ turn).isLegalKeep_of_not_terminal le_rfl hnt)
      rw [Fin.sum_univ_two, Fin.sum_univ_two] at hsum
      rw [multiplayerOutcome_of_not_terminal le_rfl σ hnt]
      dsimp only; rw [ih (keepMove x ((σ turn).choose x)) (nextPlayer turn) (by omega)]
  have hL : multiplayerPlayLength le_rfl σ x₀ = x₀ 0 + x₀ 1 := hlen x₀ (firstIdx ℓ)
  exact ⟨hL, by rw [multiplayerLoser_eq_mod, hL]⟩

/-- For `n = 2` and all `ℓ ≥ 2`, the uniform GM-strategies form a pure Nash equilibrium from every
initial position `x₀ : Fin 2 → ℕ`. -/
theorem isGMUniformNashAt_two {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    @IsGMUniformNashAt 2 ℓ le_rfl ⟨by omega⟩ := by
  let instL : NeZero ℓ := ⟨by omega⟩
  intro x₀ C _ p s
  obtain ⟨hL1, hlos1⟩ := multiplayerPlayLength_two
    (Function.update (fun _ : Fin ℓ ↦ gmMultiplayerStrategy 2 ℓ) p s) x₀
  obtain ⟨hL2, hlos2⟩ := multiplayerPlayLength_two (fun _ : Fin ℓ ↦ gmMultiplayerStrategy 2 ℓ) x₀
  rw [multiplayerPayoff_def, multiplayerPayoff_def, hL1, hlos1, hL2, hlos2]

private def devStrategyAt (x₀ : Fin 3 → ℕ) (hq : IsLegalKeep x₀ 1) : MultiplayerStrategy 3 where
  choose x := if x = x₀ then 1 else gmPivot 3 (natToIntVec x)
  legal := by
    intro x ⟨_, hqx⟩; split_ifs with heq
    · subst heq; exact hq
    · exact isLegalKeep_gmPivot_of_not_terminal 3 (not_isNimSubOneTerminal_of_isLegalKeep hqx)

private def IsGM3Step (x y : Fin 3 → ℕ) (p : Fin 3) : Prop :=
  ((3 : ℤ) ∣ natToIntVec x p ∧
    (∀ j : Fin 3, (3 : ℤ) ∣ natToIntVec x j → natToIntVec x p ≤ natToIntVec x j) ∧
    (∀ j : Fin 3, (3 : ℤ) ∣ natToIntVec x j → natToIntVec x j = natToIntVec x p → j ≤ p) ∨
  ¬ HasMultipleOf 3 (natToIntVec x) ∧
    (∀ j : Fin 3, natToIntVec x j ≤ natToIntVec x p) ∧
    (∀ j : Fin 3, natToIntVec x j = natToIntVec x p → j ≤ p)) ∧
  ∀ i : Fin 3, keepMove x p i = y i

private instance instDecidableIsGM3Step (x y : Fin 3 → ℕ) (p : Fin 3) :
    Decidable (IsGM3Step x y p) := by
  unfold IsGM3Step; infer_instance

private theorem keepMove_gmPivot_of_isGM3Step {x y : Fin 3 → ℕ} {p : Fin 3}
    (h : IsGM3Step x y p) : keepMove x (gmPivot 3 (natToIntVec x)) = y := by
  rcases h with ⟨⟨hp_dvd, hp_min, hp_max⟩ | ⟨hno, hp_ge, hp_max⟩, hy⟩
  · rw [gmPivot_eq_of_isPivot hp_dvd hp_min hp_max]; exact funext hy
  · set q := gmPivot 3 (natToIntVec x)
    have heq : natToIntVec x p = natToIntVec x q :=
      le_antisymm (le_gmPivot_of_not_hasMultipleOf hno p) (hp_ge q)
    rw [le_antisymm (hp_max q heq.symm) (le_gmPivot_of_not_hasMultipleOf_of_eq hno heq)]
    exact funext hy

private theorem step_gm3 {σ : Fin 3 → MultiplayerStrategy 3} {x y : Fin 3 → ℕ} {p turn : Fin 3}
    (hterm : ¬ IsNimSubOneTerminal x)
    (hchoose : (σ turn).choose x = gmPivot 3 (natToIntVec x))
    (hstep : IsGM3Step x y p) :
    multiplayerOutcome (by decide) σ x turn =
      let res := multiplayerOutcome (by decide) σ y (nextPlayer turn)
      (res.1, res.2 + 1) := by
  rw [multiplayerOutcome_of_not_terminal (by decide) σ hterm turn, hchoose,
    keepMove_gmPivot_of_isGM3Step hstep]

/-- Counterexample at `n = 3, ℓ = 3, x₀ = ![4, 4, 5]`: under `(gmMultiplayerStrategy 3 3)` all
players follow the GM-rule and player `0` loses in `6` moves, whereas a unilateral deviation by
player `0` keeping index `1` at `![4, 4, 5]` makes player `2` lose in `5` moves, strictly
increasing player `0`'s payoff for every `C > 6`. -/
theorem exists_profitable_deviation_four_four_five :
    let σGM : Fin 3 → MultiplayerStrategy 3 := fun _ ↦ gmMultiplayerStrategy 3 3
    multiplayerOutcome (by decide) σGM ![4, 4, 5] 0 = (0, 6) ∧
    ∃ s : MultiplayerStrategy 3,
      multiplayerOutcome (by decide) (Function.update σGM 0 s) ![4, 4, 5] 0 = (2, 5) ∧
      ∀ C : ℝ, 6 < C →
        multiplayerPayoff (by decide) ![4, 4, 5] C 0 σGM <
          multiplayerPayoff (by decide) ![4, 4, 5] C 0 (Function.update σGM 0 s) := by
  intro σGM
  have houtGM : multiplayerOutcome (by decide) σGM ![4, 4, 5] 0 = (0, 6) := by
    rw [step_gm3 (y := ![3, 3, 5]) (p := 2) (by decide) rfl (by decide),
      step_gm3 (y := ![2, 3, 4]) (p := 1) (by decide) rfl (by decide),
      step_gm3 (y := ![1, 3, 3]) (p := 1) (by decide) rfl (by decide),
      step_gm3 (y := ![0, 2, 3]) (p := 2) (by decide) rfl (by decide),
      step_gm3 (y := ![0, 1, 2]) (p := 0) (by decide) rfl (by decide),
      step_gm3 (y := ![0, 0, 1]) (p := 0) (by decide) rfl (by decide),
      multiplayerOutcome_of_terminal (by decide) σGM (by decide)]; decide
  let s : MultiplayerStrategy 3 := devStrategyAt ![4, 4, 5] (by decide)
  let σDev := Function.update σGM 0 s
  have hd1 : keepMove (![4, 4, 5] : Fin 3 → ℕ) ((σDev 0).choose ![4, 4, 5]) = ![3, 4, 4] := by
    have hch : (σDev 0).choose ![4, 4, 5] = 1 := by simp [σDev, s, devStrategyAt]
    rw [hch]; ext i; fin_cases i <;> rfl
  have hneq223 : (![2, 2, 3] : Fin 3 → ℕ) ≠ ![4, 4, 5] := fun h ↦ by
    have := congrFun h 0; norm_num at this
  have hn0 : nextPlayer (0 : Fin 3) = 1 := by decide
  have hn1 : nextPlayer (1 : Fin 3) = 2 := by decide
  have hn2 : nextPlayer (2 : Fin 3) = 0 := by decide
  have houtDev : multiplayerOutcome (by decide) σDev ![4, 4, 5] 0 = (2, 5) := by
    rw [multiplayerOutcome_of_not_terminal (by decide) σDev (by decide) 0, hd1,
      hn0, step_gm3 (y := ![3, 3, 3]) (p := 0) (by decide) (by simp [σDev, σGM]) (by decide),
      hn1, step_gm3 (y := ![2, 2, 3]) (p := 2) (by decide) (by simp [σDev, σGM]) (by decide),
      hn2, step_gm3 (y := ![1, 1, 3]) (p := 2) (by decide)
        (by simp [σDev, s, devStrategyAt, hneq223]) (by decide),
      hn0, step_gm3 (y := ![0, 0, 3]) (p := 2) (by decide) (by simp [σDev, σGM]) (by decide),
      hn1, multiplayerOutcome_of_terminal (by decide) σDev (by decide)]
  refine ⟨houtGM, s, houtDev, fun C hC ↦ ?_⟩
  have hf0 : firstIdx 3 = (0 : Fin 3) := rfl
  rw [multiplayerPayoff_def, multiplayerPayoff_def, multiplayerLoser_def, multiplayerLoser_def,
    multiplayerPlayLength_def, multiplayerPlayLength_def, hf0, houtGM, houtDev]
  norm_num; linarith

/-- Multiple-of-`3` counterexample at `n = 3, ℓ = 3, x₀ = ![5, 5, 6]`: `![5, 5, 6]` satisfies
`HasMultipleOf 3 (natToIntVec ![5, 5, 6])`, yet player `0` shortens a winning play from `8` moves
to `7` moves by keeping index `1` at `![5, 5, 6]`, strictly improving payoff `(C - 8) / 2` to
`(C - 7) / 2` for every `C : ℝ`. -/
theorem exists_profitable_deviation_five_five_six :
    let σGM : Fin 3 → MultiplayerStrategy 3 := fun _ ↦ gmMultiplayerStrategy 3 3
    HasMultipleOf 3 (natToIntVec ![5, 5, 6]) ∧
    multiplayerOutcome (by decide) σGM ![5, 5, 6] 0 = (2, 8) ∧
    ∃ s : MultiplayerStrategy 3,
      multiplayerOutcome (by decide) (Function.update σGM 0 s) ![5, 5, 6] 0 = (1, 7) ∧
      ∀ C : ℝ,
        multiplayerPayoff (by decide) ![5, 5, 6] C 0 σGM <
          multiplayerPayoff (by decide) ![5, 5, 6] C 0 (Function.update σGM 0 s) := by
  intro σGM
  have houtGM : multiplayerOutcome (by decide) σGM ![5, 5, 6] 0 = (2, 8) := by
    rw [step_gm3 (y := ![4, 4, 6]) (p := 2) (by decide) rfl (by decide),
      step_gm3 (y := ![3, 3, 6]) (p := 2) (by decide) rfl (by decide),
      step_gm3 (y := ![2, 3, 5]) (p := 1) (by decide) rfl (by decide),
      step_gm3 (y := ![1, 3, 4]) (p := 1) (by decide) rfl (by decide),
      step_gm3 (y := ![0, 3, 3]) (p := 1) (by decide) rfl (by decide),
      step_gm3 (y := ![0, 2, 2]) (p := 0) (by decide) rfl (by decide),
      step_gm3 (y := ![0, 1, 1]) (p := 0) (by decide) rfl (by decide),
      step_gm3 (y := ![0, 0, 0]) (p := 0) (by decide) rfl (by decide),
      multiplayerOutcome_of_terminal (by decide) σGM (by decide)]; decide
  let s : MultiplayerStrategy 3 := devStrategyAt ![5, 5, 6] (by decide)
  let σDev := Function.update σGM 0 s
  have hd1 : keepMove (![5, 5, 6] : Fin 3 → ℕ) ((σDev 0).choose ![5, 5, 6]) = ![4, 5, 5] := by
    have hch : (σDev 0).choose ![5, 5, 6] = 1 := by simp [σDev, s, devStrategyAt]
    rw [hch]; ext i; fin_cases i <;> rfl
  have hneq334 : (![3, 3, 4] : Fin 3 → ℕ) ≠ ![5, 5, 6] := fun h ↦ by
    have := congrFun h 0; norm_num at this
  have hneq013 : (![0, 1, 3] : Fin 3 → ℕ) ≠ ![5, 5, 6] := fun h ↦ by
    have := congrFun h 0; norm_num at this
  have hn0 : nextPlayer (0 : Fin 3) = 1 := by decide
  have hn1 : nextPlayer (1 : Fin 3) = 2 := by decide
  have hn2 : nextPlayer (2 : Fin 3) = 0 := by decide
  have houtDev : multiplayerOutcome (by decide) σDev ![5, 5, 6] 0 = (1, 7) := by
    rw [multiplayerOutcome_of_not_terminal (by decide) σDev (by decide) 0, hd1,
      hn0, step_gm3 (y := ![3, 4, 5]) (p := 2) (by decide) (by simp [σDev, σGM]) (by decide),
      hn1, step_gm3 (y := ![3, 3, 4]) (p := 0) (by decide) (by simp [σDev, σGM]) (by decide),
      hn2, step_gm3 (y := ![2, 3, 3]) (p := 1) (by decide)
        (by simp [σDev, s, devStrategyAt, hneq334]) (by decide),
      hn0, step_gm3 (y := ![1, 2, 3]) (p := 2) (by decide) (by simp [σDev, σGM]) (by decide),
      hn1, step_gm3 (y := ![0, 1, 3]) (p := 2) (by decide) (by simp [σDev, σGM]) (by decide),
      hn2, step_gm3 (y := ![0, 0, 2]) (p := 0) (by decide)
        (by simp [σDev, s, devStrategyAt, hneq013]) (by decide),
      hn0, multiplayerOutcome_of_terminal (by decide) σDev (by decide)]
  refine ⟨⟨2, ⟨2, rfl⟩⟩, houtGM, s, houtDev, fun C ↦ ?_⟩
  have hf0 : firstIdx 3 = (0 : Fin 3) := rfl
  rw [multiplayerPayoff_def, multiplayerPayoff_def, multiplayerLoser_def, multiplayerLoser_def,
    multiplayerPlayLength_def, multiplayerPlayLength_def, hf0, houtGM, houtDev]
  norm_num; linarith

/-- At `n = 3, ℓ = 3`, the uniform GM-strategies do not form a pure Nash equilibrium across all
initial positions. -/
theorem not_isGMUniformNashAt_three_three : ¬ @IsGMUniformNashAt 3 3 (by decide) ⟨by decide⟩ := by
  intro h
  obtain ⟨-, s, -, hstrict⟩ := exists_profitable_deviation_four_four_five
  have hC : ∀ σ : Fin 3 → MultiplayerStrategy 3,
      (multiplayerPlayLength (by decide) σ ![4, 4, 5] : ℝ) < 14 := fun σ ↦ by
    have hle : multiplayerPlayLength (by decide) σ ![4, 4, 5] ≤ 13 := by
      simpa [Fin.sum_univ_three] using multiplayerPlayLength_le_sum (by decide) σ ![4, 4, 5]
    have hleR : (multiplayerPlayLength (by decide) σ ![4, 4, 5] : ℝ) ≤ 13 := by exact_mod_cast hle
    linarith
  exact not_lt_of_ge (h ![4, 4, 5] 14 hC 0 s) (hstrict 14 (by norm_num))

/-- `GMUniformNashConjecture` is false in general (disproved at `n = 3, ℓ = 3`). -/
theorem not_gmUniformNashConjecture : ¬ GMUniformNashConjecture :=
  fun h ↦ not_isGMUniformNashAt_three_three (h 3 3 (by decide) (by decide))

end Papers.arxiv_2311_03257
