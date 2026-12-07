module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John C. Mayer, Michael J. Moorman, Gabriel
   B. Quijano, Matthew C. Williams, "Counting Rotational Sets for Laminations of the Unit Disk
   from First Principles", arXiv:2309.11660, https://arxiv.org/abs/2309.11660v2. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sym
public import Papers.arxiv_2309_11660.PreimagePlacement

import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Sym.Card

/-!
# Inclusion-Exclusion and Stars-and-Bars Counting of Rotational Sets (`arXiv:2309.11660`)

Completes the closed-form enumeration of rotational sets $\mathcal{B}(d, p/q, k)$ for angle
$d$-tupling on the circle under standard Lean axioms, establishing the main counting formula
from Section 3.1 of Mayer–Moorman–Quijano–Williams, *Counting Rotational Sets for Laminations
of the Unit Disk from First Principles* (`arXiv:2309.11660`).

## Main declarations

- `interGaps`, `card_interGaps`, `disjoint_intraGaps_interGaps`, `intraGaps_union_interGaps`,
  `principalGapIndex_mem_interGaps`, `gapArc_eq_complementaryGapArc_of_pos_of_lt`,
  `mem_intraGaps_iff_endpoints_same_rotationalGroup`,
  `mem_interGaps_iff_endpoints_consecutive_rotationalGroups`: geometric characterization of
  intra-group and inter-group gaps relative to `Dynamics.rotationalGroup` and proof that the
  complement $\lambda \setminus \psi$ has cardinality $q + 1$.
- `intraSubsets`, `validIntraSubsets`, `invalidIntraSubsets`, `missingClassIntraSubsets`:
  size-$i$ intra-group gap subsets $T_i$, valid congruence-covering subsets $\gamma_i$,
  complement $W_i = T_i \setminus \gamma_i$, and missing-class families $C_{r+1}$.
- `invalidIntraSubsets_eq_biUnion`, `card_invalidIntraSubsets`, `card_validIntraSubsets`:
  inclusion-exclusion enumeration of $|W_i|$ and $|\gamma_i|$.
- `intraSupportFiber`, `intraSupportFiberEquivSym`, `card_intraSupportFiber`:
  stars-and-bars bijection between valid placements with fixed intra-group support $g \in \gamma_i$
  and multisets of size $d - 2 - i$ on $g \cup (\lambda \setminus \psi)$, yielding fiber size
  $\binom{d + q - 2}{d - 2 - i}$.
- `maxIntraSupport`, `card_validPlacements`, `card_rotationalSets`: main closed-form formula for
  $|\mathcal{B}|$.
- `validIntraSubsets_counterexample_card`,
  `card_rotationalSets_intraSupport_eq_one_example`,
  `card_rotationalSets_sum_intraPreimages_eq_one_example`: concrete $(d, p, q, k, i) =
  (4, 1, 2, 2, 1)$ counterexample showing that the alternating sum $|\gamma_i| = 2$ differs from
  both readings ($8$ and $6$) of the count of rotational sets with $i$ intra-group preimages.

## Source correspondence

- `main.tex` (`arXiv:2309.11660v2`):
  - Section 2 (Definitions 19–20, intra-group and inter-group gaps) & Section 3.1, gap families
    $\lambda \setminus \psi$, $T_i$, $\gamma_i$, $W_i$, $C_j$: `interGaps`,
    `principalGapIndex_mem_interGaps`, `gapArc_eq_complementaryGapArc_of_pos_of_lt`,
    `mem_intraGaps_iff_endpoints_same_rotationalGroup`,
    `mem_interGaps_iff_endpoints_consecutive_rotationalGroups`, `intraSubsets`, `validIntraSubsets`,
    `invalidIntraSubsets`, `missingClassIntraSubsets`.
  - Section 3.1, Lemma 24 proof (Equations 426–433): `invalidIntraSubsets_eq_biUnion`,
    `card_invalidIntraSubsets`, `card_validIntraSubsets`.
  - Section 3.1, stars-and-bars completion count (lines 437–441): `intraSupportFiberEquivSym`,
    `card_intraSupportFiber`.
  - Section 3.1, Theorem 21 (`\label{count}`, Equations 319–330 and 460): `maxIntraSupport`,
    `card_validPlacements`, `card_rotationalSets`.

## Formalization Notes

- In Section 3.1, the prose statement of Lemma 24 attributes the alternating sum
  $\sum_{j=0}^{k-1} (-1)^j \binom{k-1}{j} \binom{q(k-1-j)}{i}$ to the number of rotational sets
  in $\mathcal{B}$ having $i$ preimages in intra-group gaps, whereas its proof computes
  $|\gamma_i|$ before multiplying by the fiber count $\binom{d + q - 2}{d - 2 - i}$. For
  $(d, p, q, k, i) = (4, 1, 2, 2, 1)$, $|\gamma_1| = 2$, while the number of rotational sets is
  $8$ under occupied intra-group gap count and $6$ under total intra-group preimage multiplicity;
  see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2309_11660

open Dynamics Function Set

section GapFamilies

/-- Set $\lambda \setminus \psi$ of inter-group gap indices `g : Fin (q * k + 1)` satisfying
`g.1 % k = 0`. -/
def interGaps (q k : ℕ) : Finset (Fin (q * k + 1)) :=
  Finset.univ.filter (fun g ↦ g.1 % k = 0)

/-- Definitional unfolding of `interGaps`. -/
lemma interGaps_def (q k : ℕ) :
    interGaps q k = Finset.univ.filter (fun g : Fin (q * k + 1) ↦ g.1 % k = 0) := by rfl

/-- Membership characterization for `interGaps`. -/
@[simp, grind =] lemma mem_interGaps_iff (q k : ℕ) (g : Fin (q * k + 1)) :
    g ∈ interGaps q k ↔ g.1 % k = 0 := by
  simp [interGaps_def]

/-- Intra-group gaps and inter-group gaps are disjoint. -/
theorem disjoint_intraGaps_interGaps (q k : ℕ) :
    Disjoint (intraGaps q k) (interGaps q k) :=
  Finset.disjoint_left.mpr fun g h₁ h₂ ↦
    ((mem_intraGaps_iff q k g).mp h₁) ((mem_interGaps_iff q k g).mp h₂)

/-- Intra-group gaps and inter-group gaps partition `Fin (q * k + 1)`. -/
theorem intraGaps_union_interGaps (q k : ℕ) :
    intraGaps q k ∪ interGaps q k = Finset.univ := by
  ext g
  simp only [Finset.mem_union, mem_intraGaps_iff, mem_interGaps_iff, Finset.mem_univ, iff_true]
  exact ne_or_eq (g.1 % k) 0

/-- Exact cardinality `|λ \ ψ| = q + 1` of inter-group gaps when `0 < k`. -/
theorem card_interGaps (q : ℕ) {k : ℕ} (hk : 0 < k) :
    (interGaps q k).card = q + 1 := by
  have hunion := congrArg Finset.card (intraGaps_union_interGaps q k)
  rw [Finset.card_union_of_disjoint (disjoint_intraGaps_interGaps q k),
    card_intraGaps q hk, Finset.card_univ, Fintype.card_fin] at hunion
  have hmul : q * (k - 1) + q = q * k := by
    calc q * (k - 1) + q = q * (k - 1) + q * 1 := by rw [mul_one]
      _ = q * (k - 1 + 1) := (Nat.mul_add q (k - 1) 1).symm
      _ = q * k := by rw [Nat.sub_add_cancel hk]
  omega

/-- The principal gap index `(q - p % q) * k` always belongs to `interGaps q k`. -/
theorem principalGapIndex_mem_interGaps (p q k : ℕ) :
    (⟨principalGapIndex p q k, Nat.lt_succ_of_le (principalGapIndex_le p q k)⟩ :
      Fin (q * k + 1)) ∈ interGaps q k := by
  rw [mem_interGaps_iff]
  dsimp only [principalGapIndex_def]
  exact Nat.mul_mod_left (q - p % q) k

/-- Every interior fundamental-domain gap `gapArc P g` (`0 < g < P.card`) coincides with the
`(g - 1)`-th circular complementary gap `complementaryGapArc P ⟨g - 1, _⟩`. -/
theorem gapArc_eq_complementaryGapArc_of_pos_of_lt {P : Finset UnitAddCircle} {g : ℕ}
    (hg0 : 0 < g) (hg : g < P.card) :
    gapArc P g = complementaryGapArc P ⟨g - 1, lt_of_le_of_lt (Nat.sub_le g 1) hg⟩ := by
  have hP : P.Nonempty := Finset.card_pos.mp (lt_trans hg0 hg)
  have hg_ne : g ≠ 0 := Nat.ne_of_gt hg0
  have hsucc : g - 1 + 1 < P.card := by omega
  rw [gapArc_def, dite_eq_left hP, ite_eq_right hg_ne, dite_eq_left hg,
    complementaryGapArc_def, dite_eq_left hsucc]
  congr 2
  exact congrArg (spatialPoint P) (Fin.ext (by dsimp only; omega))

private lemma spatialPoint_mem_rotationalGroup_iff (P : Finset UnitAddCircle) (k i : ℕ)
    (j : Fin P.card) :
    spatialPoint P j ∈ rotationalGroup P k i ↔ j.1 / k = i := by
  rw [mem_rotationalGroup_iff]
  exact ⟨fun ⟨j', hj', heq⟩ ↦ by rw [← spatialPoint_injective P heq, hj'],
    fun hj ↦ ⟨j, hj, rfl⟩⟩

/-- For `P.card = q * k` and an interior gap `g : Fin (q * k + 1)` (`0 < g.1 < q * k`), `g` is an
intra-group gap (`g ∈ intraGaps q k`) if and only if its endpoints `spatialPoint P ⟨g.1 - 1, _⟩`
and `spatialPoint P ⟨g.1, _⟩` belong to the same spatial group `rotationalGroup P k i`. -/
theorem mem_intraGaps_iff_endpoints_same_rotationalGroup {P : Finset UnitAddCircle} {q k : ℕ}
    (hcard : P.card = q * k) {g : Fin (q * k + 1)} (hg0 : 0 < g.1) (hg : g.1 < q * k) :
    g ∈ intraGaps q k ↔
      ∃ i < q,
        spatialPoint P ⟨g.1 - 1,
          lt_of_le_of_lt (Nat.sub_le g.1 1) (lt_of_lt_of_eq hg hcard.symm)⟩ ∈
          rotationalGroup P k i ∧
        spatialPoint P ⟨g.1, lt_of_lt_of_eq hg hcard.symm⟩ ∈ rotationalGroup P k i := by
  have hk : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ by
    have hqk0 : q * k = 0 := by simp [hk0]
    omega
  simp only [mem_intraGaps_iff, spatialPoint_mem_rotationalGroup_iff]
  constructor
  · intro hmod
    have hrem_pos : 1 ≤ g.1 % k := Nat.pos_of_ne_zero hmod
    have hrem_lt : g.1 % k - 1 < k := lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt g.1 hk)
    have hdecomp : g.1 - 1 = (g.1 / k) * k + (g.1 % k - 1) := by
      have hdiv := Nat.div_add_mod g.1 k
      rw [mul_comm k (g.1 / k)] at hdiv
      omega
    have hdiv_eq : (g.1 - 1) / k = g.1 / k := by
      rw [hdecomp, Nat.add_comm, Nat.add_mul_div_right _ _ hk,
        Nat.div_eq_of_lt hrem_lt, zero_add]
    exact ⟨g.1 / k, Nat.div_lt_of_lt_mul (mul_comm q k ▸ hg), hdiv_eq, rfl⟩
  · rintro ⟨i, _, hdiv1, rfl⟩ hmod0
    have hdiv_pos : 0 < g.1 / k := by
      by_contra h0
      have hd0 : g.1 / k = 0 := Nat.eq_zero_of_not_pos h0
      have hdiv := Nat.div_add_mod g.1 k
      rw [hd0, mul_zero, zero_add, hmod0] at hdiv
      omega
    have hdecomp : g.1 - 1 = (g.1 / k - 1) * k + (k - 1) := by
      have hdiv := Nat.div_add_mod g.1 k
      rw [hmod0, add_zero, mul_comm k (g.1 / k)] at hdiv
      have h1 : g.1 / k = (g.1 / k - 1) + 1 := (Nat.sub_add_cancel hdiv_pos).symm
      have hg_eq : g.1 = ((g.1 / k - 1) + 1) * k := by rw [← h1]; exact hdiv.symm
      rw [Nat.add_mul, one_mul] at hg_eq
      omega
    have hdiv_prev : (g.1 - 1) / k = g.1 / k - 1 := by
      rw [hdecomp, Nat.add_comm, Nat.add_mul_div_right _ _ hk,
        Nat.div_eq_of_lt (Nat.sub_lt hk zero_lt_one), zero_add]
    omega

/-- For `P.card = q * k` and an interior gap `g : Fin (q * k + 1)` (`0 < g.1 < q * k`), `g` is an
inter-group gap (`g ∈ interGaps q k`) if and only if its endpoints belong to the consecutive
spatial groups `rotationalGroup P k (g.1 / k - 1)` and `rotationalGroup P k (g.1 / k)` with
`g.1 / k - 1 < g.1 / k`. -/
theorem mem_interGaps_iff_endpoints_consecutive_rotationalGroups {P : Finset UnitAddCircle}
    {q k : ℕ} (hcard : P.card = q * k) {g : Fin (q * k + 1)} (hg0 : 0 < g.1)
    (hg : g.1 < q * k) :
    g ∈ interGaps q k ↔
      spatialPoint P ⟨g.1 - 1,
        lt_of_le_of_lt (Nat.sub_le g.1 1) (lt_of_lt_of_eq hg hcard.symm)⟩ ∈
        rotationalGroup P k (g.1 / k - 1) ∧
      spatialPoint P ⟨g.1, lt_of_lt_of_eq hg hcard.symm⟩ ∈ rotationalGroup P k (g.1 / k) ∧
      g.1 / k - 1 < g.1 / k := by
  have hk : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ by
    have hqk0 : q * k = 0 := by simp [hk0]
    omega
  rw [mem_interGaps_iff, spatialPoint_mem_rotationalGroup_iff,
    spatialPoint_mem_rotationalGroup_iff]
  constructor
  · intro hmod0
    have hdiv_pos : 0 < g.1 / k := by
      by_contra h0
      have hd0 : g.1 / k = 0 := Nat.eq_zero_of_not_pos h0
      have hdiv := Nat.div_add_mod g.1 k
      rw [hd0, mul_zero, zero_add, hmod0] at hdiv
      omega
    have hdecomp : g.1 - 1 = (g.1 / k - 1) * k + (k - 1) := by
      have hdiv := Nat.div_add_mod g.1 k
      rw [hmod0, add_zero, mul_comm k (g.1 / k)] at hdiv
      have h1 : g.1 / k = (g.1 / k - 1) + 1 := (Nat.sub_add_cancel hdiv_pos).symm
      have hg_eq : g.1 = ((g.1 / k - 1) + 1) * k := by rw [← h1]; exact hdiv.symm
      rw [Nat.add_mul, one_mul] at hg_eq
      omega
    have hdiv_prev : (g.1 - 1) / k = g.1 / k - 1 := by
      rw [hdecomp, Nat.add_comm, Nat.add_mul_div_right _ _ hk,
        Nat.div_eq_of_lt (Nat.sub_lt hk zero_lt_one), zero_add]
    exact ⟨hdiv_prev, rfl, Nat.sub_lt hdiv_pos zero_lt_one⟩
  · rintro ⟨hdiv1, _, hlt⟩
    dsimp only at hdiv1
    by_contra hmod
    have hsame := (mem_intraGaps_iff_endpoints_same_rotationalGroup hcard hg0 hg).mp
      ((mem_intraGaps_iff q k g).mpr hmod)
    obtain ⟨i, _, hi1, hi2⟩ := hsame
    simp only [spatialPoint_mem_rotationalGroup_iff] at hi1 hi2
    omega

/-- Family $T_i$ of all $i$-element subsets of the intra-group gap set `intraGaps q k`. -/
def intraSubsets (q k i : ℕ) : Finset (Finset (Fin (q * k + 1))) :=
  (intraGaps q k).powersetCard i

/-- Definitional unfolding of `intraSubsets`. -/
lemma intraSubsets_def (q k i : ℕ) :
    intraSubsets q k i = (intraGaps q k).powersetCard i := by rfl

/-- Membership characterization for `intraSubsets`. -/
@[simp, grind =] lemma mem_intraSubsets_iff (q k i : ℕ) (g : Finset (Fin (q * k + 1))) :
    g ∈ intraSubsets q k i ↔ g ⊆ intraGaps q k ∧ g.card = i :=
  Finset.mem_powersetCard

/-- Exact cardinality `|T_i| = (q * (k - 1)).choose i` when `0 < k`. -/
theorem card_intraSubsets (q : ℕ) {k : ℕ} (hk : 0 < k) (i : ℕ) :
    (intraSubsets q k i).card = (q * (k - 1)).choose i := by
  rw [intraSubsets_def, Finset.card_powersetCard, card_intraGaps q hk]

/-- Subfamily $\gamma_i \subseteq T_i$ of $i$-element intra-group gap subsets meeting every
nonzero congruence class modulo `k`. -/
def validIntraSubsets (q k i : ℕ) : Finset (Finset (Fin (q * k + 1))) :=
  (intraSubsets q k i).filter (fun g ↦ ∀ r : Fin k, r.1 ≠ 0 → ∃ x ∈ g, x.1 % k = r.1)

/-- Definitional unfolding of `validIntraSubsets`. -/
lemma validIntraSubsets_def (q k i : ℕ) :
    validIntraSubsets q k i =
      (intraSubsets q k i).filter (fun g ↦ ∀ r : Fin k, r.1 ≠ 0 → ∃ x ∈ g, x.1 % k = r.1) := by
  rfl

/-- Membership characterization for `validIntraSubsets`. -/
@[simp, grind =] lemma mem_validIntraSubsets_iff (q k i : ℕ) (g : Finset (Fin (q * k + 1))) :
    g ∈ validIntraSubsets q k i ↔
      g ∈ intraSubsets q k i ∧ ∀ r : Fin k, r.1 ≠ 0 → ∃ x ∈ g, x.1 % k = r.1 :=
  Finset.mem_filter

/-- Complement $W_i = T_i \setminus \gamma_i$ of $i$-element intra-group gap subsets missing at
least one nonzero congruence class modulo `k`. -/
def invalidIntraSubsets (q k i : ℕ) : Finset (Finset (Fin (q * k + 1))) :=
  intraSubsets q k i \ validIntraSubsets q k i

/-- Definitional unfolding of `invalidIntraSubsets`. -/
lemma invalidIntraSubsets_def (q k i : ℕ) :
    invalidIntraSubsets q k i = intraSubsets q k i \ validIntraSubsets q k i := by rfl

/-- Membership characterization for `invalidIntraSubsets`. -/
@[simp, grind =] lemma mem_invalidIntraSubsets_iff (q k i : ℕ) (g : Finset (Fin (q * k + 1))) :
    g ∈ invalidIntraSubsets q k i ↔
      g ∈ intraSubsets q k i ∧ ¬ ∀ r : Fin k, r.1 ≠ 0 → ∃ x ∈ g, x.1 % k = r.1 := by
  rw [invalidIntraSubsets_def, Finset.mem_sdiff, mem_validIntraSubsets_iff]
  tauto

/-- Subfamily $C_{r+1} \subseteq T_i$ of $i$-element intra-group gap subsets containing no element
in residue class `r.1 + 1` modulo `k` for `r : Fin (k - 1)`. -/
def missingClassIntraSubsets (q k i : ℕ) (r : Fin (k - 1)) :
    Finset (Finset (Fin (q * k + 1))) :=
  (intraSubsets q k i).filter (fun g ↦ ∀ x ∈ g, x.1 % k ≠ r.1 + 1)

/-- Definitional unfolding of `missingClassIntraSubsets`. -/
lemma missingClassIntraSubsets_def (q k i : ℕ) (r : Fin (k - 1)) :
    missingClassIntraSubsets q k i r =
      (intraSubsets q k i).filter (fun g ↦ ∀ x ∈ g, x.1 % k ≠ r.1 + 1) := by rfl

/-- Membership characterization for `missingClassIntraSubsets`. -/
@[simp, grind =] lemma mem_missingClassIntraSubsets_iff (q k i : ℕ) (r : Fin (k - 1))
    (g : Finset (Fin (q * k + 1))) :
    g ∈ missingClassIntraSubsets q k i r ↔
      g ∈ intraSubsets q k i ∧ ∀ x ∈ g, x.1 % k ≠ r.1 + 1 :=
  Finset.mem_filter

end GapFamilies

section InclusionExclusion

/-- The invalid intra-group subset family $W_i$ is the union of the missing-class families
$C_{r+1}$ over all `r : Fin (k - 1)`. -/
theorem invalidIntraSubsets_eq_biUnion (q k i : ℕ) :
    invalidIntraSubsets q k i = Finset.univ.biUnion (missingClassIntraSubsets q k i) := by
  ext g
  simp only [mem_invalidIntraSubsets_iff, Finset.mem_biUnion, Finset.mem_univ, true_and,
    mem_missingClassIntraSubsets_iff]
  constructor
  · rintro ⟨hg, hnot⟩
    push Not at hnot
    obtain ⟨r, hr0, hmiss⟩ := hnot
    refine ⟨⟨r.1 - 1, by omega⟩, hg, fun x hx ↦ ?_⟩
    dsimp only
    rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hr0)]
    exact hmiss x hx
  · rintro ⟨r, hg, hmiss⟩
    refine ⟨hg, fun hall ↦ ?_⟩
    obtain ⟨x, hx, hmod⟩ := hall ⟨r.1 + 1, by omega⟩ (by dsimp only; omega)
    exact hmiss x hx hmod

private lemma card_intraGaps_avoiding (q : ℕ) {k : ℕ} (hk : 0 < k) (t : Finset (Fin (k - 1))) :
    ((intraGaps q k).filter (fun x ↦ ∀ r ∈ t, x.1 % k ≠ r.1 + 1)).card =
      q * (k - 1 - t.card) := by
  let f : Fin q × Fin (k - 1) → Fin (q * k + 1) := fun ⟨a, r⟩ ↦
    ⟨a.1 * k + (r.1 + 1), by nlinarith [a.isLt, r.isLt, Nat.sub_add_cancel hk]⟩
  have hf_inj : Function.Injective f := fun ⟨a₁, r₁⟩ ⟨a₂, r₂⟩ heq ↦ by
    have hv := congrArg Fin.val heq
    dsimp only [f] at hv
    have hr₁ : r₁.1 + 1 < k := by omega
    have hr₂ : r₂.1 + 1 < k := by omega
    have hdiv₁ : (a₁.1 * k + (r₁.1 + 1)) / k = a₁.1 := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hr₁, zero_add]
    have hdiv₂ : (a₂.1 * k + (r₂.1 + 1)) / k = a₂.1 := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hr₂, zero_add]
    have ha : a₁ = a₂ := Fin.ext (by rw [← hdiv₁, ← hdiv₂, hv])
    subst ha
    exact Prod.ext rfl (Fin.ext (by nlinarith))
  have himg : (intraGaps q k).filter (fun x ↦ ∀ r ∈ t, x.1 % k ≠ r.1 + 1) =
      ((Finset.univ : Finset (Fin q)) ×ˢ (Finset.univ \ t)).image f := by
    ext x
    simp only [Finset.mem_filter, mem_intraGaps_iff, Finset.mem_image, Finset.mem_product,
      Finset.mem_univ, Finset.mem_sdiff, true_and, Prod.exists]
    constructor
    · rintro ⟨hmod, havoid⟩
      have hlt_qk : x.1 < q * k := by
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ x.isLt) with hqkeq | hlt
        · rw [hqkeq, Nat.mul_mod_left] at hmod; exact absurd rfl hmod
        · exact hlt
      have hm_pos : 1 ≤ x.1 % k := Nat.pos_of_ne_zero hmod
      let r₀ : Fin (k - 1) := ⟨x.1 % k - 1, by have := Nat.mod_lt x.1 hk; omega⟩
      refine ⟨⟨x.1 / k, Nat.div_lt_of_lt_mul (mul_comm q k ▸ hlt_qk)⟩, r₀,
        fun hr₀ ↦ havoid r₀ hr₀ (by dsimp only [r₀]; omega), Fin.ext ?_⟩
      dsimp only [f, r₀]
      rw [Nat.sub_add_cancel hm_pos, mul_comm (x.1 / k) k, Nat.div_add_mod]
    · rintro ⟨a, r, hrt, rfl⟩
      have hmod : (f (a, r)).1 % k = r.1 + 1 := by
        dsimp only [f]
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      refine ⟨by rw [hmod]; omega, fun r' hr' heq ↦ hrt ?_⟩
      have hr_eq : r = r' := Fin.ext (by rw [hmod] at heq; omega)
      exact hr_eq ▸ hr'
  rw [himg, Finset.card_image_of_injective _ hf_inj, Finset.card_product,
    Finset.card_sdiff_of_subset (Finset.subset_univ t), Finset.card_univ, Finset.card_univ,
    Fintype.card_fin, Fintype.card_fin]

private lemma card_inf_missingClassIntraSubsets (q : ℕ) {k : ℕ} (hk : 0 < k) (i : ℕ)
    {t : Finset (Fin (k - 1))} (ht : t.Nonempty) :
    (t.inf' ht (missingClassIntraSubsets q k i)).card =
      (q * (k - 1 - t.card)).choose i := by
  have heq : t.inf' ht (missingClassIntraSubsets q k i) =
      ((intraGaps q k).filter (fun x ↦ ∀ r ∈ t, x.1 % k ≠ r.1 + 1)).powersetCard i := by
    ext g
    simp only [Finset.mem_inf', mem_missingClassIntraSubsets_iff, mem_intraSubsets_iff,
      Finset.mem_powersetCard, Finset.subset_iff, Finset.mem_filter]
    obtain ⟨r₀, hr₀⟩ := ht
    constructor
    · intro h
      refine ⟨fun x hxg ↦ ⟨(h r₀ hr₀).1.1 hxg, fun r hr ↦ (h r hr).2 x hxg⟩,
        (h r₀ hr₀).1.2⟩
    · rintro ⟨hsub, hcard⟩ r hr
      exact ⟨⟨fun x hxg ↦ (hsub hxg).1, hcard⟩, fun x hxg ↦ (hsub hxg).2 r hr⟩
  rw [heq, Finset.card_powersetCard, card_intraGaps_avoiding q hk t]

/-- Inclusion-exclusion formula for the number of invalid $i$-element intra-group gap subsets
$|W_i|$ when `0 < k`. -/
theorem card_invalidIntraSubsets (q : ℕ) {k : ℕ} (hk : 0 < k) (i : ℕ) :
    ((invalidIntraSubsets q k i).card : ℤ) =
      ∑ j ∈ Finset.Ico 1 k,
        (-1 : ℤ) ^ (j + 1) * ((k - 1).choose j : ℤ) * ((q * (k - 1 - j)).choose i : ℤ) := by
  let U : Finset (Fin (k - 1)) := Finset.univ
  let F : ℕ → ℤ := fun j ↦ (-1 : ℤ) ^ (j + 1) * ((q * (k - 1 - j)).choose i : ℤ)
  rw [invalidIntraSubsets_eq_biUnion,
    Finset.inclusion_exclusion_card_biUnion U (missingClassIntraSubsets q k i)]
  have hterm : ∀ t : U.powerset.filter (·.Nonempty),
      (-1 : ℤ) ^ (t.1.card + 1) *
        ((t.1.inf' (Finset.mem_filter.mp t.2).2 (missingClassIntraSubsets q k i)).card : ℤ) =
        F t.1.card := fun t ↦ by
    rw [card_inf_missingClassIntraSubsets q hk i (Finset.mem_filter.mp t.2).2]
  simp_rw [hterm]
  rw [Finset.sum_coe_sort (U.powerset.filter (·.Nonempty)) (fun t ↦ F t.card)]
  have hfilt : U.powerset.filter (·.Nonempty) = U.powerset.erase ∅ := by
    ext t
    simp [Finset.nonempty_iff_ne_empty, and_comm]
  rw [hfilt]
  have herase := Finset.add_sum_erase U.powerset (fun t ↦ F t.card) (Finset.empty_mem_powerset U)
  have hpow := Finset.sum_powerset_apply_card F (x := U)
  have hU_card : U.card + 1 = k := by
    simp only [U, Finset.card_univ, Fintype.card_fin]
    omega
  rw [hU_card] at hpow
  simp only [U, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hpow
  have hrange : Finset.range k = insert 0 (Finset.Ico 1 k) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [hrange, Finset.sum_insert (by simp)] at hpow
  have h0 : (((k - 1).choose 0 : ℕ) : ℤ) * F 0 = F (∅ : Finset (Fin (k - 1))).card := by
    simp
  rw [h0] at hpow
  have hsum_eq : ∑ t ∈ U.powerset.erase ∅, F t.card =
      ∑ j ∈ Finset.Ico 1 k, (((k - 1).choose j : ℕ) : ℤ) * F j := by
    linarith
  rw [hsum_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [F]
  ring

/-- Alternating-sum formula for the number of valid $i$-element intra-group gap subsets $|\gamma_i|$
covering every nonzero congruence class modulo `k` when `0 < k`. -/
theorem card_validIntraSubsets (q : ℕ) {k : ℕ} (hk : 0 < k) (i : ℕ) :
    ((validIntraSubsets q k i).card : ℤ) =
      ∑ j ∈ Finset.range k,
        (-1 : ℤ) ^ j * ((k - 1).choose j : ℤ) * ((q * (k - 1 - j)).choose i : ℤ) := by
  have hsub : validIntraSubsets q k i ⊆ intraSubsets q k i := Finset.filter_subset _ _
  have hsdiff : (invalidIntraSubsets q k i).card =
      (intraSubsets q k i).card - (validIntraSubsets q k i).card := by
    rw [invalidIntraSubsets_def, Finset.card_sdiff_of_subset hsub]
  have hle : (validIntraSubsets q k i).card ≤ (intraSubsets q k i).card :=
    Finset.card_le_card hsub
  have hcast : ((validIntraSubsets q k i).card : ℤ) =
      ((intraSubsets q k i).card : ℤ) - ((invalidIntraSubsets q k i).card : ℤ) := by
    omega
  rw [hcast, card_intraSubsets q hk i, card_invalidIntraSubsets q hk i]
  have hrange : Finset.range k = insert 0 (Finset.Ico 1 k) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [hrange, Finset.sum_insert (by simp)]
  have h0 : (-1 : ℤ) ^ 0 * (((k - 1).choose 0 : ℕ) : ℤ) *
      (((q * (k - 1 - 0)).choose i : ℕ) : ℤ) = (((q * (k - 1)).choose i : ℕ) : ℤ) := by
    simp
  rw [h0, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pow_succ]
  ring

end InclusionExclusion

section StarsAndBarsFiber

/-- Fiber of valid size-`(d - 2)` preimage placements having exact intra-group gap support `g`. -/
def intraSupportFiber (d q k : ℕ) (g : Finset (Fin (q * k + 1))) :
    Finset (Sym (Fin (q * k + 1)) (d - 2)) :=
  (validPlacements d q k).filter (fun s ↦ intraSupport q k s = g)

/-- Definitional unfolding of `intraSupportFiber`. -/
lemma intraSupportFiber_def (d q k : ℕ) (g : Finset (Fin (q * k + 1))) :
    intraSupportFiber d q k g =
      (validPlacements d q k).filter (fun s ↦ intraSupport q k s = g) := by rfl

/-- Membership characterization for `intraSupportFiber`. -/
@[simp, grind =] lemma mem_intraSupportFiber_iff {d q k : ℕ} {g : Finset (Fin (q * k + 1))}
    (s : Sym (Fin (q * k + 1)) (d - 2)) :
    s ∈ intraSupportFiber d q k g ↔ s ∈ validPlacements d q k ∧ intraSupport q k s = g :=
  Finset.mem_filter

private lemma val_le_of_intraSupport_eq {q k n : ℕ} {s : Sym (Fin (q * k + 1)) n}
    {g : Finset (Fin (q * k + 1))} (hs : intraSupport q k s = g) :
    g.val ≤ (s : Multiset (Fin (q * k + 1))) := by
  rw [Multiset.le_iff_count]
  intro x
  rcases Nat.eq_zero_or_pos (Multiset.count x g.val) with h0 | hpos
  · rw [h0]; exact Nat.zero_le _
  · have hxg : x ∈ g := Multiset.count_pos.mp hpos
    rw [← hs] at hxg
    have hxs : x ∈ (s : Multiset (Fin (q * k + 1))) :=
      Sym.mem_coe.mpr ((mem_intraSupport_iff s x).mp hxg).1
    exact le_trans (Multiset.nodup_iff_count_le_one.mp g.nodup x) (Multiset.count_pos.mpr hxs)

/-- Stars-and-bars bijection between valid placements with fixed intra-group support
`g ∈ validIntraSubsets q k i` (`i ≤ d - 2`) and multisets of size `d - 2 - i` drawn from
`g ∪ interGaps q k`. -/
def intraSupportFiberEquivSym {d q k i : ℕ} {g : Finset (Fin (q * k + 1))}
    (hg : g ∈ validIntraSubsets q k i) (hi : i ≤ d - 2) :
    ↥(intraSupportFiber d q k g) ≃ ↥((g ∪ interGaps q k).sym (d - 2 - i)) where
  toFun s :=
    have hs_mem := (mem_intraSupportFiber_iff s.1).mp s.2
    have hle : g.val ≤ (s.1 : Multiset (Fin (q * k + 1))) := val_le_of_intraSupport_eq hs_mem.2
    have hg_card : g.card = i := ((mem_intraSubsets_iff q k i g).mp
      ((mem_validIntraSubsets_iff q k i g).mp hg).1).2
    ⟨Sym.mk ((s.1 : Multiset (Fin (q * k + 1))) - g.val) (by
      rw [Multiset.card_sub hle, Sym.card_coe, Finset.card_val, hg_card]), by
      rw [Finset.mem_sym_iff]
      intro x hx
      rw [Sym.mem_mk] at hx
      have hxs : x ∈ s.1 := Sym.mem_coe.mp (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx)
      by_cases hmod : x.1 % k = 0
      · exact Finset.mem_union_right g ((mem_interGaps_iff q k x).mpr hmod)
      · have hxi : x ∈ g := hs_mem.2 ▸ (mem_intraSupport_iff s.1 x).mpr ⟨hxs, hmod⟩
        exact Finset.mem_union_left (interGaps q k) hxi⟩
  invFun t :=
    have hg_mem := (mem_validIntraSubsets_iff q k i g).mp hg
    have hg_sub := ((mem_intraSubsets_iff q k i g).mp hg_mem.1).1
    have hg_card := ((mem_intraSubsets_iff q k i g).mp hg_mem.1).2
    ⟨Sym.mk (g.val + (t.1 : Multiset (Fin (q * k + 1)))) (by
      rw [Multiset.card_add, Finset.card_val, hg_card, Sym.card_coe, Nat.add_sub_of_le hi]), by
      rw [mem_intraSupportFiber_iff]
      refine ⟨(mem_validPlacements_iff _).mpr fun r hr ↦ ?_, ?_⟩
      · obtain ⟨x, hxg, hmod⟩ := hg_mem.2 r hr
        exact ⟨x, (Sym.mem_mk x _ _).mpr (Multiset.mem_add.mpr (Or.inl hxg)), hmod⟩
      · ext x
        rw [mem_intraSupport_iff, Sym.mem_mk, Multiset.mem_add]
        constructor
        · rintro ⟨hxg | hxt, hmod⟩
          · exact hxg
          · have hxt' : x ∈ t.1 := Sym.mem_coe.mp hxt
            rcases Finset.mem_union.mp ((Finset.mem_sym_iff.mp t.2) x hxt') with hxg | hxinter
            · exact hxg
            · exact absurd ((mem_interGaps_iff q k x).mp hxinter) hmod
        · intro hxg
          exact ⟨Or.inl hxg, (mem_intraGaps_iff q k x).mp (hg_sub hxg)⟩⟩
  left_inv s := by
    have hle := val_le_of_intraSupport_eq ((mem_intraSupportFiber_iff s.1).mp s.2).2
    refine Subtype.ext (Sym.ext ?_)
    rw [Sym.coe_mk, Sym.coe_mk]
    exact add_tsub_cancel_of_le hle
  right_inv t := by
    refine Subtype.ext (Sym.ext ?_)
    rw [Sym.coe_mk, Sym.coe_mk]
    exact add_tsub_cancel_left g.val (t.1 : Multiset (Fin (q * k + 1)))

private lemma card_finset_sym {α : Type*} [DecidableEq α] (S : Finset α) (n : ℕ) :
    (S.sym n).card = (S.card + n - 1).choose n := by
  have hmap := Finset.sym_map (n := n) (Function.Embedding.subtype (· ∈ S))
    (Finset.univ : Finset ↥S)
  have huniv : (Finset.univ : Finset ↥S).map (Function.Embedding.subtype (· ∈ S)) = S := by
    rw [← Finset.attach_eq_univ, Finset.attach_map_val]
  rw [huniv, Finset.sym_univ] at hmap
  rw [hmap, Finset.card_map, Finset.card_univ, Sym.card_sym_eq_choose, Fintype.card_coe]

/-- For every `g ∈ validIntraSubsets q k i` with `i ≤ d - 2` and `0 < k`, the fiber of valid
placements with intra-group support `g` has cardinality `(d + q - 2).choose (d - 2 - i)`. -/
theorem card_intraSupportFiber {d q k i : ℕ} (hk : 0 < k) {g : Finset (Fin (q * k + 1))}
    (hg : g ∈ validIntraSubsets q k i) (hi : i ≤ d - 2) :
    (intraSupportFiber d q k g).card = (d + q - 2).choose (d - 2 - i) := by
  have hbij : (intraSupportFiber d q k g).card = ((g ∪ interGaps q k).sym (d - 2 - i)).card := by
    simpa only [Fintype.card_coe] using Fintype.card_congr (intraSupportFiberEquivSym hg hi)
  rw [hbij, card_finset_sym]
  have hg_sub := ((mem_intraSubsets_iff q k i g).mp ((mem_validIntraSubsets_iff q k i g).mp hg).1).1
  have hg_card :=
    ((mem_intraSubsets_iff q k i g).mp ((mem_validIntraSubsets_iff q k i g).mp hg).1).2
  have hdisj : Disjoint g (interGaps q k) :=
    Disjoint.mono_left hg_sub (disjoint_intraGaps_interGaps q k)
  rw [Finset.card_union_of_disjoint hdisj, hg_card, card_interGaps q hk]
  rcases lt_or_ge d 2 with hd2 | hd2
  · have hzero : d - 2 - i = 0 := by omega
    simp [hzero]
  · congr 1
    omega

end StarsAndBarsFiber

section MainCountingTheorem

/-- Upper summation bound $l$ on the number of occupied intra-group gaps: `q * (k - 1)` when
`q * (k - 1) < d - 2`, and `d - 2` otherwise. -/
def maxIntraSupport (d q k : ℕ) : ℕ :=
  if q * (k - 1) < d - 2 then q * (k - 1) else d - 2

/-- Definitional unfolding of `maxIntraSupport`. -/
lemma maxIntraSupport_def (d q k : ℕ) :
    maxIntraSupport d q k = if q * (k - 1) < d - 2 then q * (k - 1) else d - 2 := by rfl

/-- `maxIntraSupport d q k` coincides with `min (q * (k - 1)) (d - 2)`. -/
@[simp, grind =] theorem maxIntraSupport_eq_min (d q k : ℕ) :
    maxIntraSupport d q k = min (q * (k - 1)) (d - 2) := by
  rw [maxIntraSupport_def]
  split_ifs <;> omega

private lemma intraSupport_mem_validIntraSubsets {d q k : ℕ}
    {s : Sym (Fin (q * k + 1)) (d - 2)} (hs : s ∈ validPlacements d q k) :
    intraSupport q k s ∈ validIntraSubsets q k (intraSupport q k s).card := by
  rw [mem_validIntraSubsets_iff, mem_intraSubsets_iff]
  refine ⟨⟨fun g hg ↦ (mem_intraGaps_iff q k g).mpr ((mem_intraSupport_iff s g).mp hg).2, rfl⟩,
    fun r hr ↦ ?_⟩
  obtain ⟨g, hgs, hmod⟩ := (mem_validPlacements_iff s).mp hs r hr
  have hg_ne : g.1 % k ≠ 0 := by rw [hmod]; exact hr
  exact ⟨g, (mem_intraSupport_iff s g).mpr ⟨hgs, hg_ne⟩, hmod⟩

/-- Exact cardinality of valid size-`(d - 2)` placements with `i` occupied intra-group gaps
when `0 < k` and `i ≤ d - 2`. -/
theorem card_validPlacements_intraSupport_card_eq {d q k i : ℕ} (hk : 0 < k) (hi : i ≤ d - 2) :
    ((validPlacements d q k).filter (fun s ↦ (intraSupport q k s).card = i)).card =
      (d + q - 2).choose (d - 2 - i) * (validIntraSubsets q k i).card := by
  have hpart := Finset.card_eq_sum_card_fiberwise
    (s := (validPlacements d q k).filter (fun s ↦ (intraSupport q k s).card = i))
    (t := validIntraSubsets q k i)
    (f := intraSupport q k)
    (fun s hs ↦ by
      obtain ⟨hs_val, hcard⟩ := Finset.mem_filter.mp hs
      exact hcard ▸ intraSupport_mem_validIntraSubsets hs_val)
  rw [hpart]
  have hfib : ∀ g ∈ validIntraSubsets q k i,
      (((validPlacements d q k).filter (fun s ↦ (intraSupport q k s).card = i)).filter
        (fun s ↦ intraSupport q k s = g)).card = (d + q - 2).choose (d - 2 - i) := fun g hg ↦ by
    have hg_card :=
      ((mem_intraSubsets_iff q k i g).mp ((mem_validIntraSubsets_iff q k i g).mp hg).1).2
    have heq : ((validPlacements d q k).filter (fun s ↦ (intraSupport q k s).card = i)).filter
        (fun s ↦ intraSupport q k s = g) = intraSupportFiber d q k g := by
      ext s
      simp only [Finset.mem_filter, mem_intraSupportFiber_iff]
      exact ⟨fun ⟨⟨hs, _⟩, hsg⟩ ↦ ⟨hs, hsg⟩, fun ⟨hs, hsg⟩ ↦ ⟨⟨hs, hsg ▸ hg_card⟩, hsg⟩⟩
    rw [heq, card_intraSupportFiber hk hg hi]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]

/-- Closed-form cardinality of `validPlacements d q k` when `0 < k`. -/
theorem card_validPlacements {d q k : ℕ} (hk : 0 < k) :
    ((validPlacements d q k).card : ℤ) =
      ∑ i ∈ Finset.Icc (k - 1) (maxIntraSupport d q k),
        ((d + q - 2).choose (d - 2 - i) : ℤ) *
          ∑ j ∈ Finset.range k,
            (-1 : ℤ) ^ j * ((k - 1).choose j : ℤ) * ((q * (k - 1 - j)).choose i : ℤ) := by
  have hpart := Finset.card_eq_sum_card_fiberwise
    (s := validPlacements d q k)
    (t := Finset.Icc (k - 1) (maxIntraSupport d q k))
    (f := fun s ↦ (intraSupport q k s).card)
    (fun s hs ↦ by
      dsimp only
      rw [Finset.mem_coe, Finset.mem_Icc, maxIntraSupport_eq_min]
      exact card_intraSupport_bounds hk hs)
  rw [hpart, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_le : i ≤ d - 2 := by
    have hhi := (Finset.mem_Icc.mp hi).2
    rw [maxIntraSupport_eq_min] at hhi
    exact le_trans hhi (min_le_right _ _)
  rw [card_validPlacements_intraSupport_card_eq hk hi_le, Nat.cast_mul,
    card_validIntraSubsets q hk i]

/-- Closed-form cardinality of the collection `rotationalSets d p q k` of rotational sets for
degree `d > 1`, reduced rotation number `p / q` (`q > 0`, `Nat.Coprime p q`), and `k > 0`
orbits. -/
theorem card_rotationalSets {d p q k : ℕ} (hd : 1 < d) (hq : 0 < q) (hk : 0 < k)
    (hcop : Nat.Coprime p q) :
    ((rotationalSets d p q k).card : ℤ) =
      ∑ i ∈ Finset.Icc (k - 1) (maxIntraSupport d q k),
        ((d + q - 2).choose (d - 2 - i) : ℤ) *
          ∑ j ∈ Finset.range k,
            (-1 : ℤ) ^ j * ((k - 1).choose j : ℤ) * ((q * (k - 1 - j)).choose i : ℤ) := by
  rw [card_rotationalSets_eq_card_validPlacements hd hq hk hcop, card_validPlacements hk]

end MainCountingTheorem

section IntraPreimageCounterexample

private lemma eq_of_prefix_and_total_sum_eq {n : ℕ} (hn : 0 < n)
    {f₁ f₂ : Fin (n + 1) → ℕ}
    (hpref : ∀ j : Fin n,
      (∑ g : Fin (n + 1), if g.1 ≤ j.1 then f₁ g else 0) =
        ∑ g : Fin (n + 1), if g.1 ≤ j.1 then f₂ g else 0)
    (htot : ∑ g : Fin (n + 1), f₁ g = ∑ g : Fin (n + 1), f₂ g) :
    ∀ g : Fin (n + 1), f₁ g = f₂ g := fun g ↦ by
  rcases eq_or_ne g.1 0 with h0 | hpos
  · have hg0 : g = ⟨0, Nat.lt_succ_of_lt hn⟩ := Fin.ext h0
    subst hg0
    have hz := hpref ⟨0, hn⟩
    have hsingle : ∀ u : Fin (n + 1) → ℕ,
        (∑ x : Fin (n + 1), if x.1 ≤ 0 then u x else 0) = u ⟨0, Nat.lt_succ_of_lt hn⟩ :=
      fun u ↦ by
        rw [Finset.sum_eq_single ⟨0, Nat.lt_succ_of_lt hn⟩]
        · simp
        · intro x _ hne
          exact ite_eq_right_iff.mpr fun hx ↦ absurd (Fin.ext (Nat.le_zero.mp hx)) hne
        · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    simpa only [hsingle] using hz
  · rcases lt_or_eq_of_le (Nat.le_of_lt_succ g.isLt) with hlt | hlast
    · have hstep : ∀ u : Fin (n + 1) → ℕ,
          (∑ x : Fin (n + 1), if x.1 ≤ g.1 then u x else 0) =
            (∑ x : Fin (n + 1), if x.1 ≤ g.1 - 1 then u x else 0) + u g := fun u ↦ by
        have hadd : ∀ x : Fin (n + 1),
            (if x.1 ≤ g.1 then u x else 0) =
              (if x.1 ≤ g.1 - 1 then u x else 0) + (if x = g then u x else 0) := fun x ↦ by
          by_cases hxeq : x = g
          · rw [hxeq, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h,
              ite_eq_right_iff.mpr fun h ↦ by omega, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
              zero_add]
          · have hne : x.1 ≠ g.1 := fun h ↦ hxeq (Fin.ext h)
            by_cases hle : x.1 ≤ g.1
            · have hle' : x.1 ≤ g.1 - 1 := by omega
              simp [hle, hle', hxeq]
            · have hle' : ¬ (x.1 ≤ g.1 - 1) := by omega
              simp [hle, hle', hxeq]
        simp_rw [hadd, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single g]
        · simp
        · intro x _ hne; exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
        · intro hnot; exact (hnot (Finset.mem_univ g)).elim
      have he₁ := hpref ⟨g.1 - 1, by omega⟩
      have he₂ := hpref ⟨g.1, hlt⟩
      dsimp only at he₁ he₂
      rw [hstep f₁, hstep f₂, he₁] at he₂
      omega
    · have hg_eq : g = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hlast
      subst hg_eq
      have hsplit : ∀ u : Fin (n + 1) → ℕ,
          ∑ x : Fin (n + 1), u x =
            (∑ x : Fin (n + 1), if x.1 ≤ n - 1 then u x else 0) +
              u ⟨n, Nat.lt_succ_self n⟩ := fun u ↦ by
        have hadd : ∀ x : Fin (n + 1),
            u x = (if x.1 ≤ n - 1 then u x else 0) +
              (if x = ⟨n, Nat.lt_succ_self n⟩ then u x else 0) := fun x ↦ by
          by_cases hxeq : x = ⟨n, Nat.lt_succ_self n⟩
          · rw [hxeq, ite_eq_right_iff.mpr fun h ↦ by dsimp only at h; omega,
              ite_eq_left_iff.mpr fun h ↦ absurd rfl h, zero_add]
          · have hle : x.1 ≤ n - 1 := by
              have := x.isLt
              have hne : x.1 ≠ n := fun h ↦ hxeq (Fin.ext h)
              omega
            simp [hle, hxeq]
        conv_lhs => rw [Finset.sum_congr rfl fun x _ ↦ hadd x]
        rw [Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single ⟨n, Nat.lt_succ_self n⟩]
        · simp
        · intro x _ hne; exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
        · intro hnot; exact (hnot (Finset.mem_univ _)).elim
      have he := hpref ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
      dsimp only at he
      rw [hsplit f₁, hsplit f₂, he] at htot
      omega

private lemma spatialPoint_of_eq {Q₁ Q₂ : Finset UnitAddCircle} (h : Q₁ = Q₂) (m : ℕ)
    (hm₁ : m < Q₁.card) (hm₂ : m < Q₂.card) :
    spatialPoint Q₁ ⟨m, hm₁⟩ = spatialPoint Q₂ ⟨m, hm₂⟩ := by
  subst h
  rfl

/-- For every rotational set `P ∈ rotationalSets d p q k`, the non-principal zero-preimage count
`preimageGapCount d p q k P g` in gap `g` equals the multiplicity of `g` in
`rotationalSetToPlacement d p q k P`. -/
theorem preimageGapCount_eq_count {d p q k : ℕ} {P : Finset UnitAddCircle}
    (hP : P ∈ rotationalSets d p q k) (g : Fin (q * k + 1)) :
    preimageGapCount d p q k P g =
      Multiset.count g (rotationalSetToPlacement d p q k P) := by
  classical
  have hP' := (mem_rotationalSets_iff d p q k P).mp hP
  have hd := hP'.one_lt_degree
  have hq := hP'.period_pos
  have hk := hP'.orbits_pos
  have hcop := hP'.coprime
  let s := rotationalSetToPlacement d p q k P
  have hs : s ∈ validPlacements d q k := rotationalSetToPlacement_mem_validPlacements hP
  have hrec : placementToRotationalSet d p q k s = P :=
    placementToRotationalSet_rotationalSetToPlacement hP
  have hpref : ∀ j : Fin (q * k),
      (∑ x : Fin (q * k + 1), if x.1 ≤ j.1 then totalPreimageGapCount d q k P x else 0) =
        ∑ x : Fin (q * k + 1), if x.1 ≤ j.1 then gapMultiplicity p q k s x else 0 := fun j ↦ by
    rw [← cumDigit_def]
    let jP : Fin P.card := ⟨j.1, lt_of_lt_of_eq j.isLt hP'.card_eq.symm⟩
    have hdig : baseDigit d (spatialPoint P jP) = cumDigit p q k s j := by
      have hjR : j.1 < (placementToRotationalSet d p q k s).card :=
        lt_of_lt_of_eq j.isLt (card_placementToRotationalSet hd hq hk hcop hs).symm
      have hsp : spatialPoint P jP = placementPoint d p q k s j := by
        calc spatialPoint P jP
            = spatialPoint (placementToRotationalSet d p q k s) ⟨j.1, hjR⟩ :=
              spatialPoint_of_eq hrec.symm j.1 jP.isLt hjR
          _ = placementPoint d p q k s j := by
              simpa using spatialPoint_placementToRotationalSet hd hq hk hcop hs ⟨j.1, hjR⟩
      rw [hsp, baseDigit_placementPoint hd hq hk hcop s j]
    rw [← hdig, baseDigit_spatialPoint_eq_card_filter_gapIndexOf (zero_lt_one.trans hd) P jP,
      ← Finset.sum_filter]
    simp_rw [totalPreimageGapCount_def]
    have hpart := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.Ico (1 : ℕ) d).filter
        (fun m : ℕ ↦ gapIndexOf P (((m : ℝ) / d : ℝ) : UnitAddCircle) ≤ jP.1))
      (t := Finset.univ.filter (fun x : Fin (q * k + 1) ↦ x.1 ≤ j.1))
      (f := fun m : ℕ ↦ (⟨gapIndexOf P (((m : ℝ) / d : ℝ) : UnitAddCircle), by
        have := gapIndexOf_le_card P (((m : ℝ) / d : ℝ) : UnitAddCircle)
        have := hP'.card_eq
        omega⟩ : Fin (q * k + 1)))
      (fun m hm ↦ by
        dsimp only
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp hm).2⟩))
    rw [hpart]
    symm
    refine Finset.sum_congr rfl fun x hx ↦ congrArg Finset.card ?_
    have hxj : x.1 ≤ j.1 := (Finset.mem_filter.mp hx).2
    ext m
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨⟨hm_ico, _⟩, hfeq⟩ ↦ ⟨hm_ico, congrArg Fin.val hfeq⟩,
      fun ⟨hm_ico, hgeq⟩ ↦ ⟨⟨hm_ico, hgeq ▸ hxj⟩, Fin.ext hgeq⟩⟩
  have htot : ∑ x : Fin (q * k + 1), totalPreimageGapCount d q k P x =
      ∑ x : Fin (q * k + 1), gapMultiplicity p q k s x := by
    rw [sum_gapMultiplicity hd s]
    simp_rw [totalPreimageGapCount_def]
    have hpart := (Finset.card_eq_sum_card_fiberwise (s := Finset.Ico (1 : ℕ) d)
      (t := Finset.univ)
      (f := fun m : ℕ ↦ (⟨gapIndexOf P (((m : ℝ) / d : ℝ) : UnitAddCircle), by
        have := gapIndexOf_le_card P (((m : ℝ) / d : ℝ) : UnitAddCircle)
        have := hP'.card_eq
        omega⟩ : Fin (q * k + 1)))
      (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _))).symm
    rw [Nat.card_Ico] at hpart
    convert hpart using 1
    refine Finset.sum_congr rfl fun x _ ↦ congrArg Finset.card ?_
    ext m
    simp [Fin.ext_iff]
  have heq_all := eq_of_prefix_and_total_sum_eq (Nat.mul_pos hq hk) hpref htot g
  rw [preimageGapCount_def, heq_all, gapMultiplicity_def, Nat.add_sub_cancel]

/-- At `(q, k, i) = (2, 2, 1)`, the alternating sum evaluates to `2`, matching
`(validIntraSubsets 2 2 1).card`. -/
theorem validIntraSubsets_counterexample_card :
    (∑ j ∈ Finset.range 2,
      (-1 : ℤ) ^ j * ((2 - 1).choose j : ℤ) * ((2 * (2 - 1 - j)).choose 1 : ℤ) = 2) ∧
      (validIntraSubsets 2 2 1).card = 2 := by
  have hsum : ∑ j ∈ Finset.range 2,
      (-1 : ℤ) ^ j * ((2 - 1).choose j : ℤ) * ((2 * (2 - 1 - j)).choose 1 : ℤ) = 2 := by
    decide
  refine ⟨hsum, ?_⟩
  have hcard := card_validIntraSubsets 2 (by omega : 0 < 2) 1
  rw [hsum] at hcard
  exact_mod_cast hcard

/-- At `(d, p, q, k, i) = (4, 1, 2, 2, 1)`, the subset of rotational sets whose placement occupies
`1` intra-group gap has cardinality `8` (and in particular `≠ 2`). -/
theorem card_rotationalSets_intraSupport_eq_one_example :
    ((rotationalSets 4 1 2 2).filter
      (fun P ↦ (intraSupport 2 2 (rotationalSetToPlacement 4 1 2 2 P)).card = 1)).card = 8 ∧
    ((rotationalSets 4 1 2 2).filter
      (fun P ↦ (intraSupport 2 2 (rotationalSetToPlacement 4 1 2 2 P)).card = 1)).card ≠ 2 := by
  classical
  have hbij : ((rotationalSets 4 1 2 2).filter
      (fun P ↦ (intraSupport 2 2 (rotationalSetToPlacement 4 1 2 2 P)).card = 1)).card =
      ((validPlacements 4 2 2).filter (fun s ↦ (intraSupport 2 2 s).card = 1)).card := by
    refine Finset.card_bij (fun P _ ↦ rotationalSetToPlacement 4 1 2 2 P)
      (fun P hP ↦ ?_) (fun P₁ hP₁ P₂ hP₂ heq ↦ ?_) (fun s hs ↦ ?_)
    · obtain ⟨hPr, hcard⟩ := Finset.mem_filter.mp hP
      exact Finset.mem_filter.mpr ⟨rotationalSetToPlacement_mem_validPlacements hPr, hcard⟩
    · have h₁ := placementToRotationalSet_rotationalSetToPlacement (Finset.mem_filter.mp hP₁).1
      have h₂ := placementToRotationalSet_rotationalSetToPlacement (Finset.mem_filter.mp hP₂).1
      rw [← h₁, ← h₂, heq]
    · obtain ⟨hsv, hcard⟩ := Finset.mem_filter.mp hs
      have hcop : Nat.Coprime 1 2 := by decide
      refine ⟨placementToRotationalSet 4 1 2 2 s, Finset.mem_filter.mpr
        ⟨placementToRotationalSet_mem_rotationalSets (by omega) (by omega) (by omega) hcop hsv,
          ?_⟩, rotationalSetToPlacement_placementToRotationalSet (by omega) (by omega)
            (by omega) hcop hsv⟩
      rw [rotationalSetToPlacement_placementToRotationalSet (by omega) (by omega) (by omega)
        hcop hsv, hcard]
  have hval : ((validPlacements 4 2 2).filter (fun s ↦ (intraSupport 2 2 s).card = 1)).card =
      8 := by
    rw [card_validPlacements_intraSupport_card_eq (by omega : 0 < 2) (by omega : 1 ≤ 4 - 2),
      validIntraSubsets_counterexample_card.2]
    decide
  rw [hbij, hval]
  exact ⟨rfl, by omega⟩

private lemma count_pair_intraGaps (x y : Fin (2 * 2 + 1)) :
    (∑ g ∈ intraGaps 2 2,
      Multiset.count g ((x ::ₛ y ::ₛ Sym.nil : Sym (Fin (2 * 2 + 1)) 2) :
        Multiset (Fin (2 * 2 + 1)))) =
      (if x ∈ intraGaps 2 2 then 1 else 0) + (if y ∈ intraGaps 2 2 then 1 else 0) := by
  have hsingle : ∀ z : Fin (2 * 2 + 1),
      (∑ g ∈ intraGaps 2 2, if g = z then 1 else 0) =
        if z ∈ intraGaps 2 2 then 1 else 0 := fun z ↦ by
    by_cases hz : z ∈ intraGaps 2 2
    · rw [Finset.sum_eq_single z]
      · simp [hz]
      · intro g _ hne; exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
      · intro hnot; exact (hnot hz).elim
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hz]
      exact Finset.sum_eq_zero fun g hg ↦
        ite_eq_right_iff.mpr fun heq ↦ absurd (heq ▸ hg) hz
  have hcnt : ∀ g : Fin (2 * 2 + 1),
      Multiset.count g ((x ::ₛ y ::ₛ Sym.nil : Sym (Fin (2 * 2 + 1)) 2) :
        Multiset (Fin (2 * 2 + 1))) =
        (if g = x then 1 else 0) + (if g = y then 1 else 0) := fun g ↦ by
    simp only [Sym.coe_cons, Sym.coe_nil, Multiset.count_cons, Multiset.count_zero]
    omega
  simp_rw [hcnt, Finset.sum_add_distrib, hsingle]

/-- At `(d, p, q, k, i) = (4, 1, 2, 2, 1)`, the subset of rotational sets having total
non-principal preimage multiplicity `1` across intra-group gaps has cardinality `6` (and in
particular `≠ 2`). -/
theorem card_rotationalSets_sum_intraPreimages_eq_one_example :
    ((rotationalSets 4 1 2 2).filter
      (fun P ↦ ∑ g ∈ intraGaps 2 2, preimageGapCount 4 1 2 2 P g = 1)).card = 6 ∧
    ((rotationalSets 4 1 2 2).filter
      (fun P ↦ ∑ g ∈ intraGaps 2 2, preimageGapCount 4 1 2 2 P g = 1)).card ≠ 2 := by
  classical
  let pred : Sym (Fin (2 * 2 + 1)) (4 - 2) → Prop :=
    fun s ↦ ∑ g ∈ intraGaps 2 2, Multiset.count g (s : Multiset (Fin (2 * 2 + 1))) = 1
  have hbij : ((rotationalSets 4 1 2 2).filter
      (fun P ↦ ∑ g ∈ intraGaps 2 2, preimageGapCount 4 1 2 2 P g = 1)).card =
      ((validPlacements 4 2 2).filter pred).card := by
    refine Finset.card_bij (fun P _ ↦ rotationalSetToPlacement 4 1 2 2 P)
      (fun P hP ↦ ?_) (fun P₁ hP₁ P₂ hP₂ heq ↦ ?_) (fun s hs ↦ ?_)
    · obtain ⟨hPr, hsum⟩ := Finset.mem_filter.mp hP
      refine Finset.mem_filter.mpr ⟨rotationalSetToPlacement_mem_validPlacements hPr, ?_⟩
      dsimp only [pred]
      have hcongr : ∑ g ∈ intraGaps 2 2,
          Multiset.count g (rotationalSetToPlacement 4 1 2 2 P) =
          ∑ g ∈ intraGaps 2 2, preimageGapCount 4 1 2 2 P g :=
        Finset.sum_congr rfl fun g _ ↦ (preimageGapCount_eq_count hPr g).symm
      exact hcongr.trans hsum
    · have h₁ := placementToRotationalSet_rotationalSetToPlacement (Finset.mem_filter.mp hP₁).1
      have h₂ := placementToRotationalSet_rotationalSetToPlacement (Finset.mem_filter.mp hP₂).1
      rw [← h₁, ← h₂, heq]
    · obtain ⟨hsv, hsum⟩ := Finset.mem_filter.mp hs
      have hcop : Nat.Coprime 1 2 := by decide
      have hmem := placementToRotationalSet_mem_rotationalSets (d := 4) (p := 1) (q := 2) (k := 2)
        (by omega) (by omega) (by omega) hcop hsv
      have hrinv := rotationalSetToPlacement_placementToRotationalSet (d := 4) (p := 1) (q := 2)
        (k := 2) (by omega) (by omega) (by omega) hcop hsv
      refine ⟨placementToRotationalSet 4 1 2 2 s, Finset.mem_filter.mpr ⟨hmem, ?_⟩, hrinv⟩
      have hcongr : ∑ g ∈ intraGaps 2 2,
          preimageGapCount 4 1 2 2 (placementToRotationalSet 4 1 2 2 s) g =
          ∑ g ∈ intraGaps 2 2, Multiset.count g (s : Multiset (Fin (2 * 2 + 1))) := by
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        rw [preimageGapCount_eq_count hmem g, hrinv]
      exact hcongr.trans hsum
  have hprod : ((intraGaps 2 2) ×ˢ (interGaps 2 2)).card =
      ((validPlacements 4 2 2).filter pred).card := by
    refine Finset.card_bij (fun p _ ↦ (p.1 ::ₛ p.2 ::ₛ Sym.nil : Sym (Fin (2 * 2 + 1)) 2))
      (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun s hs ↦ ?_)
    · obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
      have ha_mod : p.1.1 % 2 = 1 := by
        have hne := (mem_intraGaps_iff 2 2 p.1).mp ha
        omega
      have hb_not : p.2 ∉ intraGaps 2 2 := fun hb' ↦
        ((mem_intraGaps_iff 2 2 p.2).mp hb') ((mem_interGaps_iff 2 2 p.2).mp hb)
      refine Finset.mem_filter.mpr ⟨(mem_validPlacements_iff _).mpr fun r hr ↦ ?_, ?_⟩
      · have hr1 : r.1 = 1 := by omega
        exact ⟨p.1, Sym.mem_cons_self _ _, ha_mod.trans hr1.symm⟩
      · dsimp only [pred]
        rw [count_pair_intraGaps, ite_eq_left_iff.mpr fun h ↦ absurd ha h,
          ite_eq_right_iff.mpr fun h ↦ absurd h hb_not]
    · obtain ⟨ha₁, hb₁⟩ := Finset.mem_product.mp hp₁
      obtain ⟨ha₂, hb₂⟩ := Finset.mem_product.mp hp₂
      have ha₂_mem : p₂.1 ∈ (p₁.1 ::ₛ p₁.2 ::ₛ Sym.nil : Sym (Fin (2 * 2 + 1)) 2) := by
        rw [heq]; exact Sym.mem_cons_self _ _
      have hb₂_mem : p₂.2 ∈ (p₁.1 ::ₛ p₁.2 ::ₛ Sym.nil : Sym (Fin (2 * 2 + 1)) 2) := by
        rw [heq]; exact Sym.mem_cons_of_mem (Sym.mem_cons_self _ _)
      simp only [Sym.mem_cons, Sym.notMem_nil, or_false] at ha₂_mem hb₂_mem
      have h₁ : p₁.1 = p₂.1 := by
        rcases ha₂_mem with h | h
        · exact h.symm
        · exact absurd ((mem_interGaps_iff 2 2 p₁.2).mp hb₁)
            (h ▸ (mem_intraGaps_iff 2 2 p₂.1).mp ha₂)
      have h₂ : p₁.2 = p₂.2 := by
        rcases hb₂_mem with h | h
        · exact absurd ((mem_interGaps_iff 2 2 p₂.2).mp hb₂)
            (h ▸ (mem_intraGaps_iff 2 2 p₁.1).mp ha₁)
        · exact h.symm
      exact Prod.ext h₁ h₂
    · obtain ⟨_, hsum⟩ := Finset.mem_filter.mp hs
      dsimp only [pred] at hsum
      obtain ⟨x, s₁, rfl⟩ := Sym.exists_eq_cons_of_succ s
      obtain ⟨y, s₀, rfl⟩ := Sym.exists_eq_cons_of_succ s₁
      rw [Sym.eq_nil_of_card_zero s₀] at hsum ⊢
      rw [count_pair_intraGaps] at hsum
      by_cases hx : x ∈ intraGaps 2 2
      · have hy : y ∉ intraGaps 2 2 := fun hy' ↦ by simp [hx, hy'] at hsum
        have hy_inter : y ∈ interGaps 2 2 := by
          rw [mem_interGaps_iff]; rw [mem_intraGaps_iff, not_not] at hy; exact hy
        exact ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy_inter⟩, rfl⟩
      · have hy : y ∈ intraGaps 2 2 := by
          by_contra hy'
          simp [hx, hy'] at hsum
        have hx_inter : x ∈ interGaps 2 2 := by
          rw [mem_interGaps_iff]; rw [mem_intraGaps_iff, not_not] at hx; exact hx
        exact ⟨(y, x), Finset.mem_product.mpr ⟨hy, hx_inter⟩, Sym.cons_swap y x Sym.nil⟩
  have hval : ((validPlacements 4 2 2).filter pred).card = 6 := by
    rw [← hprod, Finset.card_product, card_intraGaps 2 (by omega : 0 < 2),
      card_interGaps 2 (by omega : 0 < 2)]
  rw [hbij, hval]
  exact ⟨rfl, by omega⟩

end IntraPreimageCounterexample

end Papers.arxiv_2309_11660
