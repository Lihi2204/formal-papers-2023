module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rikio Ichishima, Francesc A.
   Muntaner-Batle, "On the super edge-magicness of graphs with a specific degree sequence",
   arXiv:2308.10661, https://arxiv.org/abs/2308.10661. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.CactusGraph.Basic
public import PaperLib.Combinatorics.SimpleGraph.EdgeMagic.Basic
public import PaperLib.Combinatorics.SimpleGraph.EdgeMagic.Intervals
public import PaperLib.Combinatorics.SimpleGraph.EdgeMagic.Perfect
public import Papers.arxiv_2308_10661.Basic
public import Papers.arxiv_2308_10661.CycleUnion
public import Papers.arxiv_2308_10661.CactusStructure

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Partial Solution to Problem 1, Necessary Conditions, Intervals, and `C(3, 5)` Counterexample

Formalizes Sections 2 (partial solution to Problem 1, reduction to Problem 2, necessary condition
$4 \mid m + n$ for $C(m, n)$, and disproof of the Section 2 non-super-edge-magic claim for
$C(3, 5)$) and 3 (super edge-magic intervals $I_G$, super edge-magic valences $\sigma_G$,
perfectness, and concrete perfect cycle-block witnesses $C(3, 5)$ and $C(4, 4)$ for Problems 2–4)
of Rikio Ichishima and Francesc A. Muntaner-Batle, *On the super edge-magicness of graphs with a
specific degree sequence* (`arXiv:2308.10661`), under standard Lean axioms.

## Main declarations

- **Partial solution to Problem 1 and reduction to Problem 2**:
  `Papers.arxiv_2308_10661.even_card_edgeFinset_of_odd_of_hasSpecificDegreeSequence`,
  `Papers.arxiv_2308_10661.not_isSuperEdgeMagic_of_odd_of_mod_four_ne_zero`,
  `Papers.arxiv_2308_10661.not_isSuperEdgeMagic_of_card_eq_five`,
  `Papers.arxiv_2308_10661.mod_four_eq_zero_and_seven_le_of_odd_of_isSuperEdgeMagic`.
- **Necessary condition $4 \mid (m + n)$ for `C(m, n)` and `C(3, 3)` witness**:
  `Papers.arxiv_2308_10661.not_isSuperEdgeMagic_cycleOnePointUnion_of_mod_four_ne_zero`,
  `Papers.arxiv_2308_10661.four_dvd_add_of_isSuperEdgeMagic_cycleOnePointUnion`,
  `Papers.arxiv_2308_10661.IsTwoCycleOnePointUnion.four_dvd_add_of_isSuperEdgeMagic`,
  `Papers.arxiv_2308_10661.not_isSuperEdgeMagic_cycleOnePointUnion_three_three`.
- **Valence intervals and super edge-magic valences for degree sequence `4, 2, ..., 2`**:
  `Papers.arxiv_2308_10661.superEdgeMagicInterval_eq_of_deg_four_odd`,
  `Papers.arxiv_2308_10661.superEdgeMagicInterval_eq_of_deg_four_even`,
  `Papers.arxiv_2308_10661.superEdgeMagicValences_eq_empty_of_deg_four_even`,
  `Papers.arxiv_2308_10661.not_isPerfectSuperEdgeMagic_of_deg_four_even`,
  `Papers.arxiv_2308_10661.superEdgeMagicValences_ne_interval_of_deg_four_even`,
  `Papers.arxiv_2308_10661.superEdgeMagicInterval_cycleOnePointUnion_even_add`,
  `Papers.arxiv_2308_10661.superEdgeMagicInterval_cycleOnePointUnion_odd_add`,
  `Papers.arxiv_2308_10661.superEdgeMagicValences_cycleOnePointUnion_odd_add`.
- **Section 2 erratum counterexample `C(3, 5)` and `C(4, 4)` witness**:
  `Papers.arxiv_2308_10661.exists_labeling_nineteen_cycleOnePointUnion_three_five`,
  `Papers.arxiv_2308_10661.exists_labeling_twenty_cycleOnePointUnion_three_five`,
  `Papers.arxiv_2308_10661.isSuperEdgeMagic_cycleOnePointUnion_three_five`,
  `Papers.arxiv_2308_10661.IsTwoCycleOnePointUnion.isSuperEdgeMagic_of_three_five`,
  `Papers.arxiv_2308_10661.cycleOnePointUnion_three_five_satisfies_paper_hypotheses`,
  `Papers.arxiv_2308_10661.superEdgeMagicInterval_cycleOnePointUnion_three_five`,
  `Papers.arxiv_2308_10661.superEdgeMagicValences_cycleOnePointUnion_three_five`,
  `Papers.arxiv_2308_10661.isPerfectSuperEdgeMagic_cycleOnePointUnion_three_five`,
  `Papers.arxiv_2308_10661.exists_labeling_nineteen_cycleOnePointUnion_four_four`,
  `Papers.arxiv_2308_10661.exists_labeling_twenty_cycleOnePointUnion_four_four`,
  `Papers.arxiv_2308_10661.isSuperEdgeMagic_cycleOnePointUnion_four_four`,
  `Papers.arxiv_2308_10661.superEdgeMagicInterval_cycleOnePointUnion_four_four`,
  `Papers.arxiv_2308_10661.superEdgeMagicValences_cycleOnePointUnion_four_four`,
  `Papers.arxiv_2308_10661.isPerfectSuperEdgeMagic_cycleOnePointUnion_four_four`,
  `Papers.arxiv_2308_10661.isUniformCactus_four_cycleOnePointUnion_four_four`,
  `Papers.arxiv_2308_10661.hasAllCycleBlocks_cycleOnePointUnion_four_four`.

## Source correspondence

Corresponds to `main.tex` (Sections 2 and 3):
- Section 2: partial solution to Problem 1 and reduction
  to `7 ≤ n` and `#E ≡ 0 (mod 4)`.
- Section 2 (line 199): necessary condition `4 ∣ (m + n)` for `C(m, n)`.
- Section 2 (line 207): explicit super edge-magic labelings of `C(3, 5)` of valences `19` and
  `20`, disproving the claim that `C(3, 5)` is not super edge-magic.
- Section 3: exact super edge-magic intervals for degree sequence
  $4, 2, 2, \ldots, 2$, and perfect super edge-magicness of `C(3, 5)` and `C(4, 4)`.

## Formalization Notes

Section 2 (line 207) of `main.tex` claims that an exhaustive computer search shows $C(3, 5)$ is not
super edge-magic. In fact $C(3, 5)$ is super edge-magic (with valences `19` and `20`) and perfect
super edge-magic (`I_{C(3,5)} = σ_{C(3,5)} = {19, 20}`), verified in
`Papers.arxiv_2308_10661.isSuperEdgeMagic_cycleOnePointUnion_three_five` and
`Papers.arxiv_2308_10661.isPerfectSuperEdgeMagic_cycleOnePointUnion_three_five`. See
`README.md#formalization-notes`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2308_10661

/-! ### 1. Partial Solution to Problem 1 and Reduction to Problem 2 -/

/-- Every graph of odd order with degree sequence $4, 2, 2, \ldots, 2$ has an even number of
edges. -/
theorem even_card_edgeFinset_of_odd_of_hasSpecificDegreeSequence {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hodd : Odd (Fintype.card V))
    (hdeg : HasSpecificDegreeSequence G) :
    Even #G.edgeFinset := by
  rw [hdeg.card_edgeFinset_eq]
  obtain ⟨r, hr⟩ := hodd
  exact ⟨r + 1, by omega⟩

/-- Partial solution to Problem 1: a graph of odd order with degree sequence $4, 2, 2, \ldots, 2$
whose edge count is not divisible by `4` is not super edge-magic. -/
theorem not_isSuperEdgeMagic_of_odd_of_mod_four_ne_zero {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hodd : Odd (Fintype.card V))
    (hdeg : HasSpecificDegreeSequence G) (hmod : #G.edgeFinset % 4 ≠ 0) :
    ¬G.IsSuperEdgeMagic := by
  obtain ⟨k, hk⟩ := even_card_edgeFinset_of_odd_of_hasSpecificDegreeSequence G hodd hdeg
  exact lemma_not_SEM G hdeg.even_degree (by omega)

/-- Any simple graph of order `5` with degree sequence $4, 2, 2, 2, 2$ has `6` edges and is not
super edge-magic. -/
theorem not_isSuperEdgeMagic_of_card_eq_five {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hcard : Fintype.card V = 5) (hdeg : HasSpecificDegreeSequence G) :
    ¬G.IsSuperEdgeMagic := by
  refine lemma_not_SEM G hdeg.even_degree ?_
  rw [hdeg.card_edgeFinset_eq, hcard]

/-- Reduction from Problem 1 to Problem 2: any super edge-magic graph of odd order with degree
sequence $4, 2, 2, \ldots, 2$ (necessarily of order `n ≥ 5`) satisfies `4 ∣ #E` and `n ≥ 7`. -/
theorem mod_four_eq_zero_and_seven_le_of_odd_of_isSuperEdgeMagic {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hodd : Odd (Fintype.card V))
    (hdeg : HasSpecificDegreeSequence G) (hsem : G.IsSuperEdgeMagic) :
    #G.edgeFinset % 4 = 0 ∧ 7 ≤ Fintype.card V := by
  have hmod : #G.edgeFinset % 4 = 0 := by
    by_contra hne
    exact not_isSuperEdgeMagic_of_odd_of_mod_four_ne_zero G hodd hdeg hne hsem
  have hedge := hdeg.card_edgeFinset_eq
  have h5 := hdeg.five_le_card
  obtain ⟨r, hr⟩ := hodd
  exact ⟨hmod, by omega⟩

/-! ### 2. Necessary Condition `4 ∣ m + n` for `C(m, n)` -/

/-- For `3 ≤ m` and `3 ≤ n`, `cycleOnePointUnion m n` is not super edge-magic unless
`4 ∣ (m + n)`. -/
theorem not_isSuperEdgeMagic_cycleOnePointUnion_of_mod_four_ne_zero (m n : ℕ) [NeZero m]
    [NeZero n] (hm : 3 ≤ m) (hn : 3 ≤ n) (hmod : (m + n) % 4 ≠ 0) :
    ¬(cycleOnePointUnion m n).IsSuperEdgeMagic := by
  rcases Nat.even_or_odd (m + n) with heven | hodd
  · obtain ⟨k, hk⟩ := heven
    refine lemma_not_SEM (cycleOnePointUnion m n)
      (hasSpecificDegreeSequence_cycleOnePointUnion m n hm hn).even_degree ?_
    rw [card_edgeFinset_cycleOnePointUnion m n hm hn]
    omega
  · exact not_isSuperEdgeMagic_cycleOnePointUnion_of_odd m n hm hn hodd

/-- Necessary condition for `C(m, n)` (`3 ≤ m`, `3 ≤ n`) to be super edge-magic: `4 ∣ (m + n)`. -/
theorem four_dvd_add_of_isSuperEdgeMagic_cycleOnePointUnion (m n : ℕ) [NeZero m] [NeZero n]
    (hm : 3 ≤ m) (hn : 3 ≤ n) (hsem : (cycleOnePointUnion m n).IsSuperEdgeMagic) :
    4 ∣ m + n := by
  refine Nat.dvd_of_mod_eq_zero ?_
  by_contra hmod
  exact not_isSuperEdgeMagic_cycleOnePointUnion_of_mod_four_ne_zero m n hm hn hmod hsem

/-- Any super edge-magic graph isomorphic to `C(m, n)` (`3 ≤ m`, `3 ≤ n`) satisfies
`4 ∣ (m + n)`. -/
theorem IsTwoCycleOnePointUnion.four_dvd_add_of_isSuperEdgeMagic {V : Type*} [Fintype V]
    {G : SimpleGraph V} {m n : ℕ} (hG : IsTwoCycleOnePointUnion G m n) (hsem : G.IsSuperEdgeMagic) :
    4 ∣ m + n := by
  obtain ⟨hm, hn, hm0, hn0, ⟨e⟩⟩ := (isTwoCycleOnePointUnion_iff _ _ _).mp hG
  rw [e.isSuperEdgeMagic_iff] at hsem
  exact four_dvd_add_of_isSuperEdgeMagic_cycleOnePointUnion m n hm hn hsem

/-- Concrete witness for the `2 (mod 4)` obstruction: `C(3, 3)` has `6` edges and is not super
edge-magic. -/
theorem not_isSuperEdgeMagic_cycleOnePointUnion_three_three :
    ¬(cycleOnePointUnion 3 3).IsSuperEdgeMagic :=
  not_isSuperEdgeMagic_cycleOnePointUnion_of_mod_four_ne_zero 3 3 (by omega) (by omega) (by decide)

/-! ### 3. Valence Intervals and Super Edge-Magic Valences for Degree Sequence `4, 2, ..., 2` -/

private lemma exists_bijOn_with_center_val {V : Type*} [Fintype V] (w : V) (k : ℕ)
    (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card V) :
    ∃ g : V → ℕ, Set.BijOn g Set.univ (Set.Icc 1 (Fintype.card V)) ∧ g w = k := by
  let e := Fintype.equivFin V
  let τ : Equiv.Perm (Fin (Fintype.card V)) := Equiv.swap (e w) ⟨k - 1, by omega⟩
  let g : V → ℕ := fun v ↦ (τ (e v)).1 + 1
  refine ⟨g, ⟨fun v _ ↦ ?_, fun u _ v _ huv ↦ ?_, fun y hy ↦ ?_⟩, ?_⟩
  · have hlt := (τ (e v)).isLt
    dsimp only [g]
    exact ⟨by omega, by omega⟩
  · dsimp only [g] at huv
    exact e.injective (τ.injective (Fin.ext (by omega)))
  · obtain ⟨hy1, hy2⟩ := hy
    refine ⟨e.symm (τ.symm ⟨y - 1, by omega⟩), Set.mem_univ _, ?_⟩
    simp only [g, Equiv.apply_symm_apply]
    omega
  · simp only [g, τ, Equiv.swap_apply_left]
    omega

private lemma superEdgeMagicValenceCandidates_min_max_deg_four {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w : V} (hw : G.degree w = 4)
    (hrest : ∀ v : V, v ≠ w → G.degree v = 2) :
    let hdeg : HasSpecificDegreeSequence G := (hasSpecificDegreeSequence_iff).mpr ⟨w, hw, hrest⟩
    let hfin := G.superEdgeMagicValenceCandidates_finite
    let hne := G.superEdgeMagicValenceCandidates_nonempty hdeg.edgeSet_nonempty
    hfin.toFinset.min' (hfin.toFinset_nonempty.mpr hne) =
        (((Fintype.card V + 1) * (5 * Fintype.card V + 2) + 4 : ℕ) : ℚ) /
          ((2 * (Fintype.card V + 1) : ℕ) : ℚ) ∧
      hfin.toFinset.max' (hfin.toFinset_nonempty.mpr hne) =
        (((Fintype.card V + 1) * (5 * Fintype.card V + 2) + 4 * Fintype.card V : ℕ) : ℚ) /
          ((2 * (Fintype.card V + 1) : ℕ) : ℚ) := by
  have hdeg : HasSpecificDegreeSequence G := (hasSpecificDegreeSequence_iff).mpr ⟨w, hw, hrest⟩
  have hedge := hdeg.edgeSet_nonempty
  have h5 : 5 ≤ Fintype.card V := hdeg.five_le_card
  set n := Fintype.card V
  set den : ℚ := ((2 * (n + 1) : ℕ) : ℚ)
  set rMin : ℚ := (((n + 1) * (5 * n + 2) + 4 : ℕ) : ℚ) / den
  set rMax : ℚ := (((n + 1) * (5 * n + 2) + 4 * n : ℕ) : ℚ) / den
  have hden_pos : (0 : ℚ) < den := by positivity
  obtain ⟨g₁, hg₁, hgw₁⟩ := exists_bijOn_with_center_val w 1 (by omega) (by omega)
  obtain ⟨gₙ, hgₙ, hgwₙ⟩ := exists_bijOn_with_center_val w n (by omega) le_rfl
  set hfin := G.superEdgeMagicValenceCandidates_finite
  set hne := G.superEdgeMagicValenceCandidates_nonempty hedge
  have hrMin_mem : rMin ∈ hfin.toFinset := by
    rw [Set.Finite.mem_toFinset, SimpleGraph.mem_superEdgeMagicValenceCandidates_iff]
    refine ⟨hedge, g₁, hg₁, ?_⟩
    rw [candidateValence_of_deg_four hw hrest hg₁, hgw₁]
  have hrMax_mem : rMax ∈ hfin.toFinset := by
    rw [Set.Finite.mem_toFinset, SimpleGraph.mem_superEdgeMagicValenceCandidates_iff]
    refine ⟨hedge, gₙ, hgₙ, ?_⟩
    rw [candidateValence_of_deg_four hw hrest hgₙ, hgwₙ]
  have hbounds : ∀ r ∈ hfin.toFinset, rMin ≤ r ∧ r ≤ rMax := by
    intro r hr
    rw [Set.Finite.mem_toFinset, SimpleGraph.mem_superEdgeMagicValenceCandidates_iff] at hr
    obtain ⟨-, g, hg, rfl⟩ := hr
    rw [candidateValence_of_deg_four hw hrest hg]
    obtain ⟨h1, h2⟩ := hg.mapsTo (Set.mem_univ w)
    have h2' : g w ≤ n := h2
    refine ⟨div_le_div_of_nonneg_right ?_ (le_of_lt hden_pos),
      div_le_div_of_nonneg_right ?_ (le_of_lt hden_pos)⟩
    · change (((n + 1) * (5 * n + 2) + 4 : ℕ) : ℚ) ≤
        (((n + 1) * (5 * n + 2) + 4 * g w : ℕ) : ℚ)
      exact_mod_cast Nat.add_le_add_left (by omega : 4 ≤ 4 * g w) _
    · change (((n + 1) * (5 * n + 2) + 4 * g w : ℕ) : ℚ) ≤
        (((n + 1) * (5 * n + 2) + 4 * n : ℕ) : ℚ)
      exact_mod_cast Nat.add_le_add_left (by omega : 4 * g w ≤ 4 * n) _
  refine ⟨le_antisymm (Finset.min'_le _ _ hrMin_mem)
      (Finset.le_min' _ _ _ fun r hr ↦ (hbounds r hr).1),
    le_antisymm (Finset.max'_le _ _ _ fun r hr ↦ (hbounds r hr).2)
      (Finset.le_max' _ _ hrMax_mem)⟩

/-- Exact super edge-magic interval for a graph of odd order `n = 2r + 1` with degree sequence
$4, 2, 2, \ldots, 2$: $I_G = \{5r + 4, 5r + 5\}$. -/
theorem superEdgeMagicInterval_eq_of_deg_four_odd {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {r : ℕ} (hcard : Fintype.card V = 2 * r + 1)
    (hdeg : HasSpecificDegreeSequence G) :
    G.superEdgeMagicInterval = Set.Icc (5 * r + 4) (5 * r + 5) := by
  have h5 : 5 ≤ Fintype.card V := hdeg.five_le_card
  have hr2 : 2 ≤ r := by omega
  obtain ⟨w, hw, hrest⟩ := (hasSpecificDegreeSequence_iff).mp hdeg
  obtain ⟨hmin, hmax⟩ := superEdgeMagicValenceCandidates_min_max_deg_four hw hrest
  have hint := G.superEdgeMagicInterval_eq_Icc hdeg.edgeSet_nonempty
  set hfin := G.superEdgeMagicValenceCandidates_finite
  set hne := G.superEdgeMagicValenceCandidates_nonempty hdeg.edgeSet_nonempty
  have hceil : ⌈hfin.toFinset.min' (hfin.toFinset_nonempty.mpr hne)⌉₊ = 5 * r + 4 := by
    rw [hmin, hcard]
    refine (Nat.ceil_eq_iff (by positivity)).mpr ⟨?_, ?_⟩
    · rw [lt_div_iff₀ (by positivity)]
      have hnat : (5 * r + 3) * (2 * (2 * r + 1 + 1)) <
          (2 * r + 1 + 1) * (5 * (2 * r + 1) + 2) + 4 := by nlinarith
      exact_mod_cast hnat
    · rw [div_le_iff₀ (by positivity)]
      have hnat : (2 * r + 1 + 1) * (5 * (2 * r + 1) + 2) + 4 ≤
          (5 * r + 4) * (2 * (2 * r + 1 + 1)) := by nlinarith
      exact_mod_cast hnat
  have hfloor : ⌊hfin.toFinset.max' (hfin.toFinset_nonempty.mpr hne)⌋₊ = 5 * r + 5 := by
    rw [hmax, hcard]
    refine (Nat.floor_eq_iff (by positivity)).mpr ⟨?_, ?_⟩
    · rw [le_div_iff₀ (by positivity)]
      have hnat : (5 * r + 5) * (2 * (2 * r + 1 + 1)) ≤
          (2 * r + 1 + 1) * (5 * (2 * r + 1) + 2) + 4 * (2 * r + 1) := by nlinarith
      exact_mod_cast hnat
    · rw [div_lt_iff₀ (by positivity)]
      have hnat : (2 * r + 1 + 1) * (5 * (2 * r + 1) + 2) + 4 * (2 * r + 1) <
          (5 * r + 6) * (2 * (2 * r + 1 + 1)) := by nlinarith
      exact_mod_cast hnat
  rw [hint, hceil, hfloor]

/-- Exact super edge-magic interval for a graph of even order `n = 2m` with degree sequence
$4, 2, 2, \ldots, 2$: $I_G = \{5m + 2\}$. -/
theorem superEdgeMagicInterval_eq_of_deg_four_even {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {m : ℕ} (hcard : Fintype.card V = 2 * m)
    (hdeg : HasSpecificDegreeSequence G) :
    G.superEdgeMagicInterval = {5 * m + 2} := by
  have h5 : 5 ≤ Fintype.card V := hdeg.five_le_card
  have hm3 : 3 ≤ m := by omega
  obtain ⟨w, hw, hrest⟩ := (hasSpecificDegreeSequence_iff).mp hdeg
  obtain ⟨hmin, hmax⟩ := superEdgeMagicValenceCandidates_min_max_deg_four hw hrest
  have hint := G.superEdgeMagicInterval_eq_Icc hdeg.edgeSet_nonempty
  set hfin := G.superEdgeMagicValenceCandidates_finite
  set hne := G.superEdgeMagicValenceCandidates_nonempty hdeg.edgeSet_nonempty
  have hceil : ⌈hfin.toFinset.min' (hfin.toFinset_nonempty.mpr hne)⌉₊ = 5 * m + 2 := by
    rw [hmin, hcard]
    refine (Nat.ceil_eq_iff (by positivity)).mpr ⟨?_, ?_⟩
    · rw [lt_div_iff₀ (by positivity)]
      have hnat : (5 * m + 1) * (2 * (2 * m + 1)) < (2 * m + 1) * (5 * (2 * m) + 2) + 4 := by
        nlinarith
      exact_mod_cast hnat
    · rw [div_le_iff₀ (by positivity)]
      have hnat : (2 * m + 1) * (5 * (2 * m) + 2) + 4 ≤ (5 * m + 2) * (2 * (2 * m + 1)) := by
        nlinarith
      exact_mod_cast hnat
  have hfloor : ⌊hfin.toFinset.max' (hfin.toFinset_nonempty.mpr hne)⌋₊ = 5 * m + 2 := by
    rw [hmax, hcard]
    refine (Nat.floor_eq_iff (by positivity)).mpr ⟨?_, ?_⟩
    · rw [le_div_iff₀ (by positivity)]
      have hnat : (5 * m + 2) * (2 * (2 * m + 1)) ≤
          (2 * m + 1) * (5 * (2 * m) + 2) + 4 * (2 * m) := by nlinarith
      exact_mod_cast hnat
    · rw [div_lt_iff₀ (by positivity)]
      have hnat : (2 * m + 1) * (5 * (2 * m) + 2) + 4 * (2 * m) <
          (5 * m + 3) * (2 * (2 * m + 1)) := by nlinarith
      exact_mod_cast hnat
  rw [hint, hceil, hfloor, Set.Icc_self]

/-- Every graph of even order with degree sequence $4, 2, 2, \ldots, 2$ has empty super edge-magic
valence set $\sigma_G = \emptyset$. -/
theorem superEdgeMagicValences_eq_empty_of_deg_four_even {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (heven : Even (Fintype.card V))
    (hdeg : HasSpecificDegreeSequence G) :
    G.superEdgeMagicValences = ∅ := by
  have hnot := theorem_main_1 G heven hdeg
  ext k
  simp only [SimpleGraph.mem_superEdgeMagicValences_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨_, f, hf⟩
  exact hnot (SimpleGraph.isSuperEdgeMagic_iff.mpr ⟨f, k, hf⟩)

/-- No graph of even order with degree sequence $4, 2, 2, \ldots, 2$ satisfies
$\sigma_G = I_G$. -/
theorem superEdgeMagicValences_ne_interval_of_deg_four_even {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (heven : Even (Fintype.card V))
    (hdeg : HasSpecificDegreeSequence G) :
    G.superEdgeMagicValences ≠ G.superEdgeMagicInterval := by
  obtain ⟨m, hm⟩ := heven
  rw [superEdgeMagicValences_eq_empty_of_deg_four_even G ⟨m, hm⟩ hdeg,
    superEdgeMagicInterval_eq_of_deg_four_even G (m := m) (by omega) hdeg]
  exact Set.empty_ne_singleton (5 * m + 2)

/-- No graph of even order with degree sequence $4, 2, 2, \ldots, 2$ is perfect super edge-magic. -/
theorem not_isPerfectSuperEdgeMagic_of_deg_four_even {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (heven : Even (Fintype.card V)) (hdeg : HasSpecificDegreeSequence G) :
    ¬G.IsPerfectSuperEdgeMagic := by
  intro hperf
  exact theorem_main_1 G heven hdeg hperf.isSuperEdgeMagic

/-- Super edge-magic interval of `C(m, n)` when `m + n = 2 * r + 2` (`3 ≤ m`, `3 ≤ n`):
`I_{C(m, n)} = {5 * r + 4, 5 * r + 5}`. -/
theorem superEdgeMagicInterval_cycleOnePointUnion_even_add (m n : ℕ) [NeZero m] [NeZero n]
    (hm : 3 ≤ m) (hn : 3 ≤ n) {r : ℕ} (hsum : m + n = 2 * r + 2) :
    (cycleOnePointUnion m n).superEdgeMagicInterval = Set.Icc (5 * r + 4) (5 * r + 5) :=
  superEdgeMagicInterval_eq_of_deg_four_odd (cycleOnePointUnion m n)
    (by rw [card_cycleOnePointUnionVertex]; omega)
    (hasSpecificDegreeSequence_cycleOnePointUnion m n hm hn)

/-- Super edge-magic interval of `C(m, n)` when `m + n = 2 * k + 1` (`3 ≤ m`, `3 ≤ n`):
`I_{C(m, n)} = {5 * k + 2}`. -/
theorem superEdgeMagicInterval_cycleOnePointUnion_odd_add (m n : ℕ) [NeZero m] [NeZero n]
    (hm : 3 ≤ m) (hn : 3 ≤ n) {k : ℕ} (hsum : m + n = 2 * k + 1) :
    (cycleOnePointUnion m n).superEdgeMagicInterval = {5 * k + 2} :=
  superEdgeMagicInterval_eq_of_deg_four_even (cycleOnePointUnion m n)
    (by rw [card_cycleOnePointUnionVertex]; omega)
    (hasSpecificDegreeSequence_cycleOnePointUnion m n hm hn)

/-- Super edge-magic valence set of `C(m, n)` when `m + n` is odd (`3 ≤ m`, `3 ≤ n`):
`\sigma_{C(m, n)} = \emptyset`. -/
theorem superEdgeMagicValences_cycleOnePointUnion_odd_add (m n : ℕ) [NeZero m] [NeZero n]
    (hm : 3 ≤ m) (hn : 3 ≤ n) (hodd : Odd (m + n)) :
    (cycleOnePointUnion m n).superEdgeMagicValences = ∅ := by
  refine superEdgeMagicValences_eq_empty_of_deg_four_even (cycleOnePointUnion m n) ?_
    (hasSpecificDegreeSequence_cycleOnePointUnion m n hm hn)
  rw [card_cycleOnePointUnionVertex]
  obtain ⟨k, hk⟩ := hodd
  exact ⟨k, by omega⟩

/-! ### 4. Counterexample `C(3, 5)` and Witness `C(4, 4)` -/

private lemma bijOn_comp_equiv {α β γ : Type*} (e : α ≃ β) (g : β → γ) (s : Set γ)
    (hg : Set.BijOn g Set.univ s) :
    Set.BijOn (g ∘ e) Set.univ s := by
  refine ⟨fun a _ ↦ hg.mapsTo (Set.mem_univ (e a)),
    fun a₁ _ a₂ _ h ↦ e.injective (hg.injOn (Set.mem_univ _) (Set.mem_univ _) h),
    fun y hy ↦ ?_⟩
  obtain ⟨b, -, rfl⟩ := hg.surjOn hy
  exact ⟨e.symm b, Set.mem_univ _, by simp⟩

private lemma mem_inducedEdgeSums_cycleOnePointUnion_iff (m n : ℕ) [NeZero m] [NeZero n]
    (g : CycleOnePointUnionVertex m n → ℕ) (x : ℕ) :
    x ∈ (cycleOnePointUnion m n).inducedEdgeSums g ↔
      (∃ i₁ i₂ : Fin m, (SimpleGraph.cycleGraph m).Adj i₁ i₂ ∧
        g (cycleOnePointUnionLeft m n i₁) + g (cycleOnePointUnionLeft m n i₂) = x) ∨
      (∃ j₁ j₂ : Fin n, (SimpleGraph.cycleGraph n).Adj j₁ j₂ ∧
        g (cycleOnePointUnionRight m n j₁) + g (cycleOnePointUnionRight m n j₂) = x) := by
  rw [SimpleGraph.mem_inducedEdgeSums_iff]
  constructor
  · rintro ⟨u, v, huv, rfl⟩
    obtain ⟨i₁, rfl⟩ | ⟨j₁, rfl⟩ := cycleOnePointUnionVertex_eq_left_or_right m n u <;>
      obtain ⟨i₂, rfl⟩ | ⟨j₂, rfl⟩ := cycleOnePointUnionVertex_eq_left_or_right m n v
    · exact Or.inl ⟨i₁, i₂, (cycleOnePointUnion_adj_left_left m n).mp huv, rfl⟩
    · rw [cycleOnePointUnion_adj_left_right_iff] at huv
      rcases huv with ⟨rfl, hadj⟩ | ⟨rfl, hadj⟩
      · refine Or.inr ⟨0, j₂, hadj, ?_⟩
        rw [cycleOnePointUnionLeft_zero, cycleOnePointUnionRight_zero]
      · refine Or.inl ⟨i₁, 0, hadj, ?_⟩
        rw [cycleOnePointUnionLeft_zero, cycleOnePointUnionRight_zero]
    · rw [SimpleGraph.adj_comm, cycleOnePointUnion_adj_left_right_iff] at huv
      rcases huv with ⟨rfl, hadj⟩ | ⟨rfl, hadj⟩
      · refine Or.inr ⟨j₁, 0, hadj.symm, ?_⟩
        rw [cycleOnePointUnionLeft_zero, cycleOnePointUnionRight_zero]
      · refine Or.inl ⟨0, i₂, hadj.symm, ?_⟩
        rw [cycleOnePointUnionLeft_zero, cycleOnePointUnionRight_zero]
    · exact Or.inr ⟨j₁, j₂, (cycleOnePointUnion_adj_right_right m n).mp huv, rfl⟩
  · rintro (⟨i₁, i₂, hadj, rfl⟩ | ⟨j₁, j₂, hadj, rfl⟩)
    · exact ⟨cycleOnePointUnionLeft m n i₁, cycleOnePointUnionLeft m n i₂,
        (cycleOnePointUnion_adj_left_left m n).mpr hadj, rfl⟩
    · exact ⟨cycleOnePointUnionRight m n j₁, cycleOnePointUnionRight m n j₂,
        (cycleOnePointUnion_adj_right_right m n).mpr hadj, rfl⟩

private lemma cycleOnePointUnion_perfect_nineteen_twenty {m n : ℕ} [NeZero m] [NeZero n]
    (hm : 3 ≤ m) (hn : 3 ≤ n) (hsum : m + n = 8)
    (h19 : ∃ f, (cycleOnePointUnion m n).IsSuperEdgeMagicLabeling f 19) :
    (∃ f, (cycleOnePointUnion m n).IsSuperEdgeMagicLabeling f 20) ∧
      (cycleOnePointUnion m n).IsSuperEdgeMagic ∧
      (cycleOnePointUnion m n).superEdgeMagicInterval = Set.Icc 19 20 ∧
      (cycleOnePointUnion m n).superEdgeMagicValences = Set.Icc 19 20 ∧
      (cycleOnePointUnion m n).IsPerfectSuperEdgeMagic := by
  have hedge_pos : 0 < #(cycleOnePointUnion m n).edgeFinset := by
    rw [card_edgeFinset_cycleOnePointUnion m n hm hn]
    omega
  have hedge : (cycleOnePointUnion m n).edgeSet.Nonempty := by
    obtain ⟨e, he⟩ := Finset.card_pos.mp hedge_pos
    exact ⟨e, (cycleOnePointUnion m n).mem_edgeFinset.mp he⟩
  have hint : (cycleOnePointUnion m n).superEdgeMagicInterval = Set.Icc 19 20 := by
    simpa using superEdgeMagicInterval_cycleOnePointUnion_even_add m n hm hn (r := 3) hsum
  have h19_mem : 19 ∈ (cycleOnePointUnion m n).superEdgeMagicValences :=
    (SimpleGraph.mem_superEdgeMagicValences_iff_exists hedge 19).mpr h19
  have hdual_eq : 4 * Fintype.card (CycleOnePointUnionVertex m n) +
      (cycleOnePointUnion m n).edgeSet.ncard + 3 - 19 = 20 := by
    rw [← (cycleOnePointUnion m n).coe_edgeFinset, Set.ncard_coe_finset,
      card_cycleOnePointUnionVertex, card_edgeFinset_cycleOnePointUnion m n hm hn]
    omega
  have h20_mem : 20 ∈ (cycleOnePointUnion m n).superEdgeMagicValences := by
    have := SimpleGraph.sub_mem_superEdgeMagicValences h19_mem
    rwa [hdual_eq] at this
  have h20 : ∃ f, (cycleOnePointUnion m n).IsSuperEdgeMagicLabeling f 20 :=
    (SimpleGraph.mem_superEdgeMagicValences_iff_exists hedge 20).mp h20_mem
  have hset : (cycleOnePointUnion m n).superEdgeMagicValences = Set.Icc 19 20 := by
    apply Set.Subset.antisymm
    · rw [← hint]
      exact (cycleOnePointUnion m n).superEdgeMagicValences_subset_superEdgeMagicInterval
    · intro k hk
      have hcases : k = 19 ∨ k = 20 := by
        rw [Set.mem_Icc] at hk
        omega
      rcases hcases with rfl | rfl <;> assumption
  have hsem : (cycleOnePointUnion m n).IsSuperEdgeMagic :=
    SimpleGraph.isSuperEdgeMagic_iff.mpr ⟨h19.choose, 19, h19.choose_spec⟩
  have hperf : (cycleOnePointUnion m n).IsPerfectSuperEdgeMagic :=
    SimpleGraph.isPerfectSuperEdgeMagic_iff.mpr ⟨hedge, hsem, hset.trans hint.symm⟩
  exact ⟨h20, hsem, hint, hset, hperf⟩

private def g35 : CycleOnePointUnionVertex 3 5 → ℕ :=
  (![2, 5, 6, 4, 1, 3, 7] : Fin (3 + 5 - 1) → ℕ) ∘ cycleOnePointUnionVertexEquiv 3 5

private lemma g35_left (i : Fin 3) :
    g35 (cycleOnePointUnionLeft 3 5 i) = (![2, 5, 6] : Fin 3 → ℕ) i := by
  dsimp only [g35]
  rw [Function.comp_apply, cycleOnePointUnionVertexEquiv_left]
  fin_cases i <;> rfl

private lemma g35_right (j : Fin 5) :
    g35 (cycleOnePointUnionRight 3 5 j) = (![2, 4, 1, 3, 7] : Fin 5 → ℕ) j := by
  dsimp only [g35]
  rw [Function.comp_apply]
  by_cases hj : j = 0
  · subst hj
    rw [cycleOnePointUnionRight_zero, cycleOnePointUnionVertexEquiv_center]
    rfl
  · rw [cycleOnePointUnionVertexEquiv_right_of_ne 3 5 hj]
    fin_cases j
    · exact absurd rfl hj
    all_goals rfl

private lemma g35_bijOn :
    Set.BijOn g35 Set.univ (Set.Icc 1 (Fintype.card (CycleOnePointUnionVertex 3 5))) := by
  rw [card_cycleOnePointUnionVertex]
  refine bijOn_comp_equiv (cycleOnePointUnionVertexEquiv 3 5) _ _ ⟨fun i _ ↦ ?_, ?_, ?_⟩
  · fin_cases i <;> decide
  · intro i _ j _ hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro y hy
    obtain ⟨h1, h2⟩ := hy
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl :
        y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 6 ∨ y = 7 := by omega
    · exact ⟨4, Set.mem_univ _, rfl⟩
    · exact ⟨0, Set.mem_univ _, rfl⟩
    · exact ⟨5, Set.mem_univ _, rfl⟩
    · exact ⟨3, Set.mem_univ _, rfl⟩
    · exact ⟨1, Set.mem_univ _, rfl⟩
    · exact ⟨2, Set.mem_univ _, rfl⟩
    · exact ⟨6, Set.mem_univ _, rfl⟩

private lemma inducedEdgeSums_g35 :
    (cycleOnePointUnion 3 5).inducedEdgeSums g35 =
      Set.Ico 4 (4 + (cycleOnePointUnion 3 5).edgeSet.ncard) := by
  have hcardE : (cycleOnePointUnion 3 5).edgeSet.ncard = 8 := by
    rw [← (cycleOnePointUnion 3 5).coe_edgeFinset, Set.ncard_coe_finset,
      card_edgeFinset_cycleOnePointUnion 3 5 (by omega) (by omega)]
  rw [hcardE]
  ext x
  rw [mem_inducedEdgeSums_cycleOnePointUnion_iff, Set.mem_Ico]
  constructor
  · rintro (⟨i₁, i₂, hadj, rfl⟩ | ⟨j₁, j₂, hadj, rfl⟩)
    · fin_cases i₁ <;> fin_cases i₂
      all_goals
        first
        | exact absurd hadj (by decide)
        | (simp only [g35_left]; decide)
    · fin_cases j₁ <;> fin_cases j₂
      all_goals
        first
        | exact absurd hadj (by decide)
        | (simp only [g35_right]; decide)
  · intro ⟨hx1, hx2⟩
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
        x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11 := by omega
    · exact Or.inr ⟨2, 3, by decide, by simp only [g35_right]; decide⟩
    · exact Or.inr ⟨1, 2, by decide, by simp only [g35_right]; decide⟩
    · exact Or.inr ⟨0, 1, by decide, by simp only [g35_right]; decide⟩
    · exact Or.inl ⟨0, 1, by decide, by simp only [g35_left]; decide⟩
    · exact Or.inl ⟨0, 2, by decide, by simp only [g35_left]; decide⟩
    · exact Or.inr ⟨0, 4, by decide, by simp only [g35_right]; decide⟩
    · exact Or.inr ⟨3, 4, by decide, by simp only [g35_right]; decide⟩
    · exact Or.inl ⟨1, 2, by decide, by simp only [g35_left]; decide⟩

/-- Concrete super edge-magic labeling of `C(3, 5)` with valence `19`, disproving the Section 2
claim (`main.tex:207`) that `C(3, 5)` is not super edge-magic. -/
theorem exists_labeling_nineteen_cycleOnePointUnion_three_five :
    ∃ f, (cycleOnePointUnion 3 5).IsSuperEdgeMagicLabeling f 19 := by
  have hcardV : Fintype.card (CycleOnePointUnionVertex 3 5) = 7 :=
    card_cycleOnePointUnionVertex 3 5
  have hcardE : (cycleOnePointUnion 3 5).edgeSet.ncard = 8 := by
    rw [← (cycleOnePointUnion 3 5).coe_edgeFinset, Set.ncard_coe_finset,
      card_edgeFinset_cycleOnePointUnion 3 5 (by omega) (by omega)]
  obtain ⟨⟨f, -, hf⟩, -⟩ :=
    lemma_trivial_extension (G := cycleOnePointUnion 3 5) g35_bijOn inducedEdgeSums_g35
  rw [hcardV, hcardE] at hf
  exact ⟨f, hf⟩

private lemma c35_summary :
    (∃ f, (cycleOnePointUnion 3 5).IsSuperEdgeMagicLabeling f 20) ∧
      (cycleOnePointUnion 3 5).IsSuperEdgeMagic ∧
      (cycleOnePointUnion 3 5).superEdgeMagicInterval = Set.Icc 19 20 ∧
      (cycleOnePointUnion 3 5).superEdgeMagicValences = Set.Icc 19 20 ∧
      (cycleOnePointUnion 3 5).IsPerfectSuperEdgeMagic :=
  cycleOnePointUnion_perfect_nineteen_twenty (by omega) (by omega) rfl
    exists_labeling_nineteen_cycleOnePointUnion_three_five

/-- Dual super edge-magic labeling of `C(3, 5)` with valence `20`. -/
theorem exists_labeling_twenty_cycleOnePointUnion_three_five :
    ∃ f, (cycleOnePointUnion 3 5).IsSuperEdgeMagicLabeling f 20 :=
  c35_summary.1

/-- `C(3, 5)` is super edge-magic, refuting the Section 2 claim (`main.tex:207`) that `C(3, 5)` is
not super edge-magic. -/
theorem isSuperEdgeMagic_cycleOnePointUnion_three_five :
    (cycleOnePointUnion 3 5).IsSuperEdgeMagic :=
  c35_summary.2.1

/-- Isomorphism-invariant form of the `C(3, 5)` refutation: every graph `G` isomorphic to
`C(3, 5)` is super edge-magic. -/
theorem IsTwoCycleOnePointUnion.isSuperEdgeMagic_of_three_five {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : IsTwoCycleOnePointUnion G 3 5) :
    G.IsSuperEdgeMagic := by
  obtain ⟨-, -, hm0, hn0, ⟨e⟩⟩ := (isTwoCycleOnePointUnion_iff _ _ _).mp hG
  rw [e.isSuperEdgeMagic_iff]
  exact isSuperEdgeMagic_cycleOnePointUnion_three_five

/-- Standing-hypothesis non-vacuity witness for the `C(3, 5)` refutation: `cycleOnePointUnion 3 5`
is a simple graph isomorphic to `C(3, 5)` of odd order `7` and size `8` with degree sequence
`4, 2, ..., 2` whose blocks are all cycles. -/
theorem cycleOnePointUnion_three_five_satisfies_paper_hypotheses :
    IsTwoCycleOnePointUnion (cycleOnePointUnion 3 5) 3 5 ∧
      HasSpecificDegreeSequence (cycleOnePointUnion 3 5) ∧
      HasAllCycleBlocks (cycleOnePointUnion 3 5) ∧
      Fintype.card (CycleOnePointUnionVertex 3 5) = 7 ∧
      #(cycleOnePointUnion 3 5).edgeFinset = 8 :=
  ⟨isTwoCycleOnePointUnion_cycleOnePointUnion 3 5 (by omega) (by omega),
    hasSpecificDegreeSequence_cycleOnePointUnion 3 5 (by omega) (by omega),
    hasAllCycleBlocks_cycleOnePointUnion 3 5 (by omega) (by omega),
    card_cycleOnePointUnionVertex 3 5,
    card_edgeFinset_cycleOnePointUnion 3 5 (by omega) (by omega)⟩

/-- The super edge-magic interval of `C(3, 5)` is `{19, 20}`. -/
theorem superEdgeMagicInterval_cycleOnePointUnion_three_five :
    (cycleOnePointUnion 3 5).superEdgeMagicInterval = Set.Icc 19 20 :=
  c35_summary.2.2.1

/-- The super edge-magic valence set of `C(3, 5)` is `{19, 20}`. -/
theorem superEdgeMagicValences_cycleOnePointUnion_three_five :
    (cycleOnePointUnion 3 5).superEdgeMagicValences = Set.Icc 19 20 :=
  c35_summary.2.2.2.1

/-- `C(3, 5)` is perfect super edge-magic (`I_{C(3,5)} = σ_{C(3,5)} = {19, 20}`). -/
theorem isPerfectSuperEdgeMagic_cycleOnePointUnion_three_five :
    (cycleOnePointUnion 3 5).IsPerfectSuperEdgeMagic :=
  c35_summary.2.2.2.2

private def g44 : CycleOnePointUnionVertex 4 4 → ℕ :=
  (![2, 3, 1, 5, 6, 4, 7] : Fin (4 + 4 - 1) → ℕ) ∘ cycleOnePointUnionVertexEquiv 4 4

private lemma g44_left (i : Fin 4) :
    g44 (cycleOnePointUnionLeft 4 4 i) = (![2, 3, 1, 5] : Fin 4 → ℕ) i := by
  dsimp only [g44]
  rw [Function.comp_apply, cycleOnePointUnionVertexEquiv_left]
  fin_cases i <;> rfl

private lemma g44_right (j : Fin 4) :
    g44 (cycleOnePointUnionRight 4 4 j) = (![2, 6, 4, 7] : Fin 4 → ℕ) j := by
  dsimp only [g44]
  rw [Function.comp_apply]
  by_cases hj : j = 0
  · subst hj
    rw [cycleOnePointUnionRight_zero, cycleOnePointUnionVertexEquiv_center]
    rfl
  · rw [cycleOnePointUnionVertexEquiv_right_of_ne 4 4 hj]
    fin_cases j
    · exact absurd rfl hj
    all_goals rfl

private lemma g44_bijOn :
    Set.BijOn g44 Set.univ (Set.Icc 1 (Fintype.card (CycleOnePointUnionVertex 4 4))) := by
  rw [card_cycleOnePointUnionVertex]
  refine bijOn_comp_equiv (cycleOnePointUnionVertexEquiv 4 4) _ _ ⟨fun i _ ↦ ?_, ?_, ?_⟩
  · fin_cases i <;> decide
  · intro i _ j _ hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro y hy
    obtain ⟨h1, h2⟩ := hy
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl :
        y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 6 ∨ y = 7 := by omega
    · exact ⟨2, Set.mem_univ _, rfl⟩
    · exact ⟨0, Set.mem_univ _, rfl⟩
    · exact ⟨1, Set.mem_univ _, rfl⟩
    · exact ⟨5, Set.mem_univ _, rfl⟩
    · exact ⟨3, Set.mem_univ _, rfl⟩
    · exact ⟨4, Set.mem_univ _, rfl⟩
    · exact ⟨6, Set.mem_univ _, rfl⟩

private lemma inducedEdgeSums_g44 :
    (cycleOnePointUnion 4 4).inducedEdgeSums g44 =
      Set.Ico 4 (4 + (cycleOnePointUnion 4 4).edgeSet.ncard) := by
  have hcardE : (cycleOnePointUnion 4 4).edgeSet.ncard = 8 := by
    rw [← (cycleOnePointUnion 4 4).coe_edgeFinset, Set.ncard_coe_finset,
      card_edgeFinset_cycleOnePointUnion 4 4 (by omega) (by omega)]
  rw [hcardE]
  ext x
  rw [mem_inducedEdgeSums_cycleOnePointUnion_iff, Set.mem_Ico]
  constructor
  · rintro (⟨i₁, i₂, hadj, rfl⟩ | ⟨j₁, j₂, hadj, rfl⟩)
    · fin_cases i₁ <;> fin_cases i₂
      all_goals
        first
        | exact absurd hadj (by decide)
        | (simp only [g44_left]; decide)
    · fin_cases j₁ <;> fin_cases j₂
      all_goals
        first
        | exact absurd hadj (by decide)
        | (simp only [g44_right]; decide)
  · intro ⟨hx1, hx2⟩
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
        x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11 := by omega
    · exact Or.inl ⟨1, 2, by decide, by simp only [g44_left]; decide⟩
    · exact Or.inl ⟨0, 1, by decide, by simp only [g44_left]; decide⟩
    · exact Or.inl ⟨2, 3, by decide, by simp only [g44_left]; decide⟩
    · exact Or.inl ⟨0, 3, by decide, by simp only [g44_left]; decide⟩
    · exact Or.inr ⟨0, 1, by decide, by simp only [g44_right]; decide⟩
    · exact Or.inr ⟨0, 3, by decide, by simp only [g44_right]; decide⟩
    · exact Or.inr ⟨1, 2, by decide, by simp only [g44_right]; decide⟩
    · exact Or.inr ⟨2, 3, by decide, by simp only [g44_right]; decide⟩

/-- Concrete super edge-magic labeling of `C(4, 4)` with valence `19`. -/
theorem exists_labeling_nineteen_cycleOnePointUnion_four_four :
    ∃ f, (cycleOnePointUnion 4 4).IsSuperEdgeMagicLabeling f 19 := by
  have hcardV : Fintype.card (CycleOnePointUnionVertex 4 4) = 7 :=
    card_cycleOnePointUnionVertex 4 4
  have hcardE : (cycleOnePointUnion 4 4).edgeSet.ncard = 8 := by
    rw [← (cycleOnePointUnion 4 4).coe_edgeFinset, Set.ncard_coe_finset,
      card_edgeFinset_cycleOnePointUnion 4 4 (by omega) (by omega)]
  obtain ⟨⟨f, -, hf⟩, -⟩ :=
    lemma_trivial_extension (G := cycleOnePointUnion 4 4) g44_bijOn inducedEdgeSums_g44
  rw [hcardV, hcardE] at hf
  exact ⟨f, hf⟩

private lemma c44_summary :
    (∃ f, (cycleOnePointUnion 4 4).IsSuperEdgeMagicLabeling f 20) ∧
      (cycleOnePointUnion 4 4).IsSuperEdgeMagic ∧
      (cycleOnePointUnion 4 4).superEdgeMagicInterval = Set.Icc 19 20 ∧
      (cycleOnePointUnion 4 4).superEdgeMagicValences = Set.Icc 19 20 ∧
      (cycleOnePointUnion 4 4).IsPerfectSuperEdgeMagic :=
  cycleOnePointUnion_perfect_nineteen_twenty (by omega) (by omega) rfl
    exists_labeling_nineteen_cycleOnePointUnion_four_four

/-- Dual super edge-magic labeling of `C(4, 4)` with valence `20`. -/
theorem exists_labeling_twenty_cycleOnePointUnion_four_four :
    ∃ f, (cycleOnePointUnion 4 4).IsSuperEdgeMagicLabeling f 20 :=
  c44_summary.1

/-- `C(4, 4)` is super edge-magic. -/
theorem isSuperEdgeMagic_cycleOnePointUnion_four_four :
    (cycleOnePointUnion 4 4).IsSuperEdgeMagic :=
  c44_summary.2.1

/-- The super edge-magic interval of `C(4, 4)` is `{19, 20}`. -/
theorem superEdgeMagicInterval_cycleOnePointUnion_four_four :
    (cycleOnePointUnion 4 4).superEdgeMagicInterval = Set.Icc 19 20 :=
  c44_summary.2.2.1

/-- The super edge-magic valence set of `C(4, 4)` is `{19, 20}`. -/
theorem superEdgeMagicValences_cycleOnePointUnion_four_four :
    (cycleOnePointUnion 4 4).superEdgeMagicValences = Set.Icc 19 20 :=
  c44_summary.2.2.2.1

/-- `C(4, 4)` is perfect super edge-magic (`I_{C(4,4)} = σ_{C(4,4)} = {19, 20}`). -/
theorem isPerfectSuperEdgeMagic_cycleOnePointUnion_four_four :
    (cycleOnePointUnion 4 4).IsPerfectSuperEdgeMagic :=
  c44_summary.2.2.2.2

/-- `C(4, 4)` is a `4`-uniform cactus graph. -/
theorem isUniformCactus_four_cycleOnePointUnion_four_four :
    (cycleOnePointUnion 4 4).IsUniformCactus 4 :=
  (isUniformCactus_cycleOnePointUnion_iff 4 4 (by omega) (by omega)).mpr rfl

/-- Every block of `C(4, 4)` is a cycle block. -/
theorem hasAllCycleBlocks_cycleOnePointUnion_four_four :
    HasAllCycleBlocks (cycleOnePointUnion 4 4) :=
  hasAllCycleBlocks_cycleOnePointUnion 4 4 (by omega) (by omega)

end Papers.arxiv_2308_10661
