module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, "Permutation Patterns
   of the Iterated Syracuse Function", arXiv:2308.00644, https://arxiv.org/abs/2308.00644v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_00644.DensityDefs

import Mathlib.Tactic.FinCases

/-!
# Permutation Patterns for Pairs and for Non-5 Modulo 8 Triples

Formalizes Sections 2 and 3 of Melvyn B. Nathanson, *Permutation Patterns of the Iterated
Syracuse Function* (`arXiv:2308.00644`, Integers 24A (2024), #A14, pp. 1–24):

1. Exact characterization and permutation densities `1/2` for pairs `(1, 2)` and `(2, 1)`.
2. The Section 2 Corollary partitioning `(1, 2)` into `(1, 2, 3)`, `(1, 3, 2)`, `(2, 3, 1)` and
   `(2, 1)` (outside `r0Set`) into `(2, 1, 3)`, `(3, 1, 2)`, `(3, 2, 1)`, together with the
   proof counterexamples `m = 5` and `rSeq k` (`k ≥ 1`) and the repaired density `1/2` proof.
3. Explicit two-step Syracuse formulas, the exact 5-class partition of odd integers
   $m \not\equiv 5 \pmod 8$, pattern determination, and relative densities (`1/4` and four `1/8`s)
   for triples with $m \not\equiv 5 \pmod 8$.

Every declaration lives inside `namespace Papers.arxiv_2308_00644` and is proved under standard
Lean axioms.

## Main declarations

- `collatzSyracuseStep_of_mod_four_eq_three`, `hasSyracusePattern_perm12_of_mod_four_eq_three`,
  `hasSyracusePattern_perm21_of_mod_four_eq_one`, `syracusePatternSet_perm12_eq`,
  `syracusePatternSet_perm21_eq`, `theorem_pairs_densities`, `theorem_pairs`.
- `pair12TripleSet`, `pair21TripleSet`, `hasSyracusePattern_perm12_iff_triple`,
  `pair12TripleSet_eq`, `mem_pair21TripleSet_iff`, `pair21TripleSet_eq`,
  `erratum_sec2_proof_counterexample_rSeq`, `erratum_sec2_proof_counterexample_five`,
  `erratum_sec2_proof_not_iff`, `corollary_pair_triple_densities`.
- `nonFiveClass`, `odd_not_mod_eight_eq_five_partition`, `iUnion_nonFiveClass_eq`,
  `not_hasSyracusePattern_perm312_of_mod_eight_ne_five`, `nonFiveClass_densities`,
  `hasRelativeDensity_odd_not_mod_eight_eq_five`, `theorem_triples_not_five_densities`,
  `theorem_triples_not_five`.

## Source correspondence

- `main.tex`:
  - Section 2 (`\label{Syracuse:theorem:pairs}`, Corollary): `theorem_pairs_densities`,
    `theorem_pairs`, `erratum_sec2_proof_not_iff`, `corollary_pair_triple_densities`.
  - Section 3: `odd_not_mod_eight_eq_five_partition`,
    `theorem_triples_not_five_densities`, `theorem_triples_not_five`.

## Formalization notes

- The Section 2 Corollary proof (`main.tex:445–447`, `arXiv:2308.00644v1`) states that
  `(m, S(m))` has pattern `(2, 1)` iff `(m, S(m), S^2(m))` has pattern `(2, 1, 3)`, `(3, 1, 2)`, or
  `(3, 2, 1)`. This equivalence omits the exceptional set `r0Set` (`m = 5` and `rSeq k` for
  `k ≥ 1`), where `S(m) = 1 = S^2(m)`. Formalized via `erratum_sec2_proof_counterexample_five`,
  `erratum_sec2_proof_counterexample_rSeq`, `erratum_sec2_proof_not_iff`, `pair21TripleSet_eq`,
  and `corollary_pair_triple_densities`.
-/

public section

open Filter
open scoped Topology symmDiff

namespace Papers.arxiv_2308_00644

private lemma odd_of_hasSyracusePattern {σ : PatternPerm} {m : ℕ}
    (hm : HasSyracusePattern σ m) : Odd m :=
  mem_omegaSet.mp (syracusePatternSet_subset_omegaSet σ ((mem_syracusePatternSet σ m).mpr hm))

private lemma one_lt_of_hasSyracusePattern {σ : PatternPerm} (hsz : 2 ≤ σ.size) {m : ℕ}
    (hm : HasSyracusePattern σ m) : 1 < m := by
  rw [hasSyracusePattern_def] at hm
  rcases hm with ⟨hm_odd, hinj, _⟩
  have hm0 : 0 < m := pos_of_mem_omegaSet (mem_omegaSet.mpr hm_odd)
  by_contra hle
  have hm1 : m = 1 := by omega
  subst hm1
  have h01 : (⟨0, by omega⟩ : Fin σ.size) = ⟨1, by omega⟩ :=
    hinj (by simp [syracuseTuple_apply])
  simp at h01

private lemma hasRelativeDensity_gt_one {P : ℕ → Prop} {d : ℝ}
    (h : HasRelativeDensity {m : ℕ | Odd m ∧ P m} omegaSet d) :
    HasRelativeDensity {m : ℕ | Odd m ∧ P m ∧ 1 < m} omegaSet d := by
  have hA0 : 0 ∉ {m : ℕ | Odd m ∧ P m} := fun hm ↦ by simp at hm
  have hB0 : 0 ∉ {m : ℕ | Odd m ∧ P m ∧ 1 < m} := fun hm ↦ by simp at hm
  have hfin : ({m : ℕ | Odd m ∧ P m} ∆ {m : ℕ | Odd m ∧ P m ∧ 1 < m}).Finite := by
    refine (Set.finite_singleton 1).subset fun m hm ↦ ?_
    simp only [Set.mem_symmDiff, Set.mem_ofPred_eq, Set.mem_singleton_iff] at hm ⊢
    rcases hm with ⟨⟨hm_odd, hP⟩, hnot⟩ | ⟨⟨hm_odd, hP, _⟩, hnot⟩
    · have := pos_of_mem_omegaSet (mem_omegaSet.mpr hm_odd)
      by_contra hne
      exact hnot ⟨hm_odd, hP, by omega⟩
    · exact absurd ⟨hm_odd, hP⟩ hnot
  exact HasRelativeDensity.congr_symmDiff_omega hA0 hB0 hfin h

/-! ### 1. Permutation Patterns for Pairs (Section 2) -/

/-- Explicit Syracuse step on integers congruent to `3 (mod 4)`: $S(3 + 4x) = 5 + 6x$. -/
theorem collatzSyracuseStep_of_mod_four_eq_three (x : ℕ) :
    Nat.collatzSyracuseStep (3 + 4 * x) = 5 + 6 * x :=
  collatzSyracuseStep_eq_of_eq_two_pow_mul (e := 1) ⟨2 + 3 * x, by ring⟩ (by ring)

/-- If $m \equiv 3 \pmod 4$, then $(m, S(m))$ has permutation pattern `(1, 2)`. -/
theorem hasSyracusePattern_perm12_of_mod_four_eq_three {m : ℕ} (hm : m % 4 = 3) :
    HasSyracusePattern PatternPerm.perm12 m := by
  set x := m / 4
  have hm_eq : m = 3 + 4 * x := by omega
  have hs : Nat.collatzSyracuseStep m = 5 + 6 * x := by
    rw [hm_eq, collatzSyracuseStep_of_mod_four_eq_three]
  exact (hasSyracusePattern_perm12_iff m).mpr ⟨⟨2 * x + 1, by omega⟩, by omega⟩

/-- If $m \equiv 1 \pmod 4$ and $m > 1$, then $(m, S(m))$ has permutation pattern `(2, 1)`. -/
theorem hasSyracusePattern_perm21_of_mod_four_eq_one {m : ℕ} (hm : m % 4 = 1) (hm1 : 1 < m) :
    HasSyracusePattern PatternPerm.perm21 m := by
  set x := m / 4
  have hm_eq : m = 1 + 4 * x := by omega
  have hx : 1 ≤ x := by omega
  have hs_le : Nat.collatzSyracuseStep m ≤ 1 + 3 * x :=
    collatzSyracuseStep_le_of_eq_two_pow_mul (e := 2) (by omega)
  exact (hasSyracusePattern_perm21_iff m).mpr ⟨⟨2 * x, by omega⟩, by omega⟩

/-- Exact characterization of odd integers with pair pattern `(1, 2)`. -/
theorem syracusePatternSet_perm12_eq :
    syracusePatternSet PatternPerm.perm12 = {m : ℕ | Odd m ∧ m % 4 = 3} := by
  ext m
  simp only [mem_syracusePatternSet, hasSyracusePattern_perm12_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hm_odd, hlt⟩ ↦ ?_, fun ⟨_, h3⟩ ↦
    (hasSyracusePattern_perm12_iff m).mp (hasSyracusePattern_perm12_of_mod_four_eq_three h3)⟩
  have hm2 : m % 2 = 1 := Nat.odd_iff.mp hm_odd
  rcases (by omega : m % 4 = 1 ∨ m % 4 = 3) with h1 | h3
  · have hm_pos : 0 < m := pos_of_mem_omegaSet (mem_omegaSet.mpr hm_odd)
    by_cases hm1 : m = 1
    · subst hm1; simp at hlt
    · have h21 := (hasSyracusePattern_perm21_iff m).mp
        (hasSyracusePattern_perm21_of_mod_four_eq_one h1 (by omega))
      omega
  · exact ⟨hm_odd, h3⟩

/-- Exact characterization of odd integers with pair pattern `(2, 1)`. -/
theorem syracusePatternSet_perm21_eq :
    syracusePatternSet PatternPerm.perm21 = {m : ℕ | Odd m ∧ m % 4 = 1 ∧ 1 < m} := by
  ext m
  simp only [mem_syracusePatternSet, hasSyracusePattern_perm21_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hm_odd, hlt⟩ ↦ ?_, fun ⟨_, h1, hm1⟩ ↦
    (hasSyracusePattern_perm21_iff m).mp (hasSyracusePattern_perm21_of_mod_four_eq_one h1 hm1)⟩
  have hm2 : m % 2 = 1 := Nat.odd_iff.mp hm_odd
  have hm_pos : 0 < m := pos_of_mem_omegaSet (mem_omegaSet.mpr hm_odd)
  have hm1 : 1 < m := by
    by_contra hle
    have : m = 1 := by omega
    subst this; simp at hlt
  rcases (by omega : m % 4 = 1 ∨ m % 4 = 3) with h1 | h3
  · exact ⟨hm_odd, h1, hm1⟩
  · have h12 := (hasSyracusePattern_perm12_iff m).mp
      (hasSyracusePattern_perm12_of_mod_four_eq_three h3)
    omega

/-- Permutation densities for pairs: both `(1, 2)` and `(2, 1)` have permutation density `1 / 2`. -/
theorem theorem_pairs_densities :
    HasPermDensity PatternPerm.perm12 (1 / 2) ∧ HasPermDensity PatternPerm.perm21 (1 / 2) := by
  refine ⟨?_, ?_⟩
  · rw [hasPermDensity_iff_hasRelativeDensity, syracusePatternSet_perm12_eq]
    have hmod := hasRelativeDensity_mod_omega (q := 4) (by decide) (by decide) (r := 3) (by decide)
    norm_num at hmod
    exact hmod
  · rw [hasPermDensity_iff_hasRelativeDensity, syracusePatternSet_perm21_eq]
    have hmod := hasRelativeDensity_mod_omega (q := 4) (by decide) (by decide) (r := 1) (by decide)
    norm_num at hmod
    exact hasRelativeDensity_gt_one hmod

/-- Full pair-pattern classification and permutation density theorem: for $m \in \Omega$,
$m \equiv 3 \pmod 4$ gives pair pattern `(1, 2)`, $m \equiv 1 \pmod 4$ with $m > 1$ gives pair
pattern `(2, 1)`, and both patterns have permutation density `1 / 2`. -/
theorem theorem_pairs :
    (∀ m ∈ omegaSet, m % 4 = 3 → HasSyracusePattern PatternPerm.perm12 m) ∧
      (∀ m ∈ omegaSet, m % 4 = 1 → 1 < m → HasSyracusePattern PatternPerm.perm21 m) ∧
      HasPermDensity PatternPerm.perm12 (1 / 2) ∧
      HasPermDensity PatternPerm.perm21 (1 / 2) :=
  ⟨fun _ _ h3 ↦ hasSyracusePattern_perm12_of_mod_four_eq_three h3,
    fun _ _ h1 hm1 ↦ hasSyracusePattern_perm21_of_mod_four_eq_one h1 hm1,
    theorem_pairs_densities.1, theorem_pairs_densities.2⟩

/-! ### 2. Pair-to-Triple Corollary and Section 2 Proof Erratum -/

/-- The set $A$ of odd positive integers whose triple $(m, S(m), S^2(m))$ has permutation
pattern `(1, 2, 3)`, `(1, 3, 2)`, or `(2, 3, 1)`. -/
def pair12TripleSet : Set ℕ :=
  syracusePatternSet PatternPerm.perm123 ∪ syracusePatternSet PatternPerm.perm132 ∪
    syracusePatternSet PatternPerm.perm231

/-- Definitional unfolding of `pair12TripleSet`. -/
lemma pair12TripleSet_def :
    pair12TripleSet =
      syracusePatternSet PatternPerm.perm123 ∪ syracusePatternSet PatternPerm.perm132 ∪
        syracusePatternSet PatternPerm.perm231 := by rfl

/-- Membership characterization for `pair12TripleSet`. -/
@[simp]
theorem mem_pair12TripleSet (m : ℕ) :
    m ∈ pair12TripleSet ↔
      HasSyracusePattern PatternPerm.perm123 m ∨
        HasSyracusePattern PatternPerm.perm132 m ∨
        HasSyracusePattern PatternPerm.perm231 m := by
  simp only [pair12TripleSet, Set.mem_union, mem_syracusePatternSet]
  tauto

/-- The set $B$ of odd positive integers whose triple $(m, S(m), S^2(m))$ has permutation
pattern `(2, 1, 3)`, `(3, 1, 2)`, or `(3, 2, 1)`. -/
def pair21TripleSet : Set ℕ :=
  syracusePatternSet PatternPerm.perm213 ∪ syracusePatternSet PatternPerm.perm312 ∪
    syracusePatternSet PatternPerm.perm321

/-- Definitional unfolding of `pair21TripleSet`. -/
lemma pair21TripleSet_def :
    pair21TripleSet =
      syracusePatternSet PatternPerm.perm213 ∪ syracusePatternSet PatternPerm.perm312 ∪
        syracusePatternSet PatternPerm.perm321 := by rfl

/-- Membership characterization for `pair21TripleSet`. -/
@[simp]
theorem mem_pair21TripleSet (m : ℕ) :
    m ∈ pair21TripleSet ↔
      HasSyracusePattern PatternPerm.perm213 m ∨
        HasSyracusePattern PatternPerm.perm312 m ∨
        HasSyracusePattern PatternPerm.perm321 m := by
  simp only [pair21TripleSet, Set.mem_union, mem_syracusePatternSet]
  tauto

private lemma step_two_ne_self_and_step {m : ℕ} (hm : Odd m) (hm1 : m ≠ 1)
    (hs1 : Nat.collatzSyracuseStep m ≠ 1) :
    Nat.collatzSyracuseStep^[2] m ≠ m ∧
      Nat.collatzSyracuseStep^[2] m ≠ Nat.collatzSyracuseStep m := by
  refine ⟨fun h ↦ hm1 ((iterate_two_collatzSyracuseStep_eq_self_iff hm).mp h), fun h ↦ ?_⟩
  rw [Function.iterate_succ_apply', Function.iterate_one] at h
  exact hs1 ((collatzSyracuseStep_eq_self_iff (Nat.odd_collatzSyracuseStep m)).mp h)

/-- For every $m \in \mathbb{N}$, `(m, S(m))` has pattern `(1, 2)` iff `m ∈ pair12TripleSet`. -/
theorem hasSyracusePattern_perm12_iff_triple (m : ℕ) :
    HasSyracusePattern PatternPerm.perm12 m ↔ m ∈ pair12TripleSet := by
  rw [mem_pair12TripleSet]
  simp only [hasSyracusePattern_perm12_iff, hasSyracusePattern_perm123_iff,
    hasSyracusePattern_perm132_iff, hasSyracusePattern_perm231_iff]
  constructor
  · rintro ⟨hm_odd, hlt⟩
    have hm_pos : 0 < m := pos_of_mem_omegaSet (mem_omegaSet.mpr hm_odd)
    have hm1 : m ≠ 1 := by rintro rfl; simp at hlt
    obtain ⟨h2ne, h2ne1⟩ := step_two_ne_self_and_step hm_odd hm1 (by omega)
    rcases lt_trichotomy (Nat.collatzSyracuseStep m) (Nat.collatzSyracuseStep^[2] m) with
        hgt | heq | hlt2
    · exact Or.inl ⟨hm_odd, hlt, hgt⟩
    · exact absurd heq.symm h2ne1
    · rcases lt_trichotomy m (Nat.collatzSyracuseStep^[2] m) with hm2 | heqm | h2m
      · exact Or.inr (Or.inl ⟨hm_odd, hm2, hlt2⟩)
      · exact absurd heqm.symm h2ne
      · exact Or.inr (Or.inr ⟨hm_odd, h2m, hlt⟩)
  · rintro (⟨hm_odd, h1, _⟩ | ⟨hm_odd, h1, h2⟩ | ⟨hm_odd, _, h2⟩)
    · exact ⟨hm_odd, h1⟩
    · exact ⟨hm_odd, h1.trans h2⟩
    · exact ⟨hm_odd, h2⟩

/-- Exact equality `pair12TripleSet = syracusePatternSet PatternPerm.perm12`. -/
theorem pair12TripleSet_eq : pair12TripleSet = syracusePatternSet PatternPerm.perm12 := by
  ext m; rw [mem_syracusePatternSet, hasSyracusePattern_perm12_iff_triple]

private lemma not_mem_r0Set_of_step_ne {m : ℕ} (hm : Odd m)
    (hne : Nat.collatzSyracuseStep^[2] m ≠ Nat.collatzSyracuseStep m) : m ∉ r0Set := by
  intro hr0
  have hs1 : Nat.collatzSyracuseStep m = 1 :=
    (collatzSyracuseStep_eq_one_iff hm).mpr (Or.inr hr0)
  apply hne
  rw [Function.iterate_succ_apply', Function.iterate_one, hs1, Nat.collatzSyracuseStep_one]

/-- Corrected membership equivalence for `pair21TripleSet`: `(m, S(m), S^2(m))` has pattern
`(2, 1, 3)`, `(3, 1, 2)`, or `(3, 2, 1)` iff `(m, S(m))` has pattern `(2, 1)` and
`m ∉ r0Set`. -/
theorem mem_pair21TripleSet_iff (m : ℕ) :
    m ∈ pair21TripleSet ↔ HasSyracusePattern PatternPerm.perm21 m ∧ m ∉ r0Set := by
  rw [mem_pair21TripleSet]
  simp only [hasSyracusePattern_perm21_iff, hasSyracusePattern_perm213_iff,
    hasSyracusePattern_perm312_iff, hasSyracusePattern_perm321_iff]
  constructor
  · rintro (⟨hm_odd, h1, h2⟩ | ⟨hm_odd, h1, h2⟩ | ⟨hm_odd, h1, h2⟩)
    · exact ⟨⟨hm_odd, h1⟩, not_mem_r0Set_of_step_ne hm_odd (h1.trans h2).ne'⟩
    · exact ⟨⟨hm_odd, h1.trans h2⟩, not_mem_r0Set_of_step_ne hm_odd h1.ne'⟩
    · exact ⟨⟨hm_odd, h2⟩, not_mem_r0Set_of_step_ne hm_odd h1.ne⟩
  · rintro ⟨⟨hm_odd, hlt⟩, hr0⟩
    have hm1 : m ≠ 1 := by rintro rfl; simp at hlt
    have hs1 : Nat.collatzSyracuseStep m ≠ 1 := fun h ↦ by
      rcases (collatzSyracuseStep_eq_one_iff hm_odd).mp h with rfl | hr0'
      · exact hm1 rfl
      · exact hr0 hr0'
    obtain ⟨h2ne, h2ne1⟩ := step_two_ne_self_and_step hm_odd hm1 hs1
    rcases lt_trichotomy (Nat.collatzSyracuseStep^[2] m) (Nat.collatzSyracuseStep m) with
        h2lt | h2eq | hs2lt
    · exact Or.inr (Or.inr ⟨hm_odd, h2lt, hlt⟩)
    · exact absurd h2eq h2ne1
    · rcases lt_trichotomy (Nat.collatzSyracuseStep^[2] m) m with h2m | h2eqm | hm2
      · exact Or.inr (Or.inl ⟨hm_odd, hs2lt, h2m⟩)
      · exact absurd h2eqm h2ne
      · exact Or.inl ⟨hm_odd, hlt, hm2⟩

/-- Exact set identity `pair21TripleSet = syracusePatternSet PatternPerm.perm21 \ r0Set`. -/
theorem pair21TripleSet_eq : pair21TripleSet = syracusePatternSet PatternPerm.perm21 \ r0Set := by
  ext m; simp only [Set.mem_sdiff, mem_syracusePatternSet]; exact mem_pair21TripleSet_iff m

/-- General counterexample family for the pair-to-triple claim: every `rSeq k` (`k ≥ 1`) has pair
pattern `(2, 1)` but does not belong to `pair21TripleSet` (since `S(rSeq k) = 1 = S^2(rSeq k)`). -/
theorem erratum_sec2_proof_counterexample_rSeq {k : ℕ} (hk : 1 ≤ k) :
    HasSyracusePattern PatternPerm.perm21 (rSeq k) ∧ rSeq k ∉ pair21TripleSet := by
  have hr0 : rSeq k ∈ r0Set := mem_r0Set.mpr ⟨k, hk, rfl⟩
  have hodd : Odd (rSeq k) := odd_rSeq k
  have hs1 : Nat.collatzSyracuseStep (rSeq k) = 1 :=
    (collatzSyracuseStep_eq_one_iff hodd).mpr (Or.inr hr0)
  have h4 : 4 ≤ 4 ^ k := by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 4) hk
  have hge4 : 4 ≤ rSeq k := h4.trans (pow_four_le_rSeq k)
  refine ⟨(hasSyracusePattern_perm21_iff (rSeq k)).mpr ⟨hodd, by omega⟩, fun hmem ↦ ?_⟩
  exact ((mem_pair21TripleSet_iff (rSeq k)).mp hmem).2 hr0

/-- Concrete counterexample `m = 5` for the pair-to-triple claim: `(5, S(5)) = (5, 1)` has pattern
`(2, 1)` while `(5, S(5), S^2(5)) = (5, 1, 1)` has no triple permutation pattern. -/
theorem erratum_sec2_proof_counterexample_five :
    HasSyracusePattern PatternPerm.perm21 5 ∧ 5 ∉ pair21TripleSet := by
  simpa [rSeq_one] using erratum_sec2_proof_counterexample_rSeq (k := 1) le_rfl

/-- Direct negation of the universal pair-to-triple equivalence on odd positive integers: there
exists an odd integer (`m = 5`) with pair pattern `(2, 1)` outside `pair21TripleSet`. -/
theorem erratum_sec2_proof_not_iff :
    ¬ (∀ m : ℕ, Odd m → (HasSyracusePattern PatternPerm.perm21 m ↔ m ∈ pair21TripleSet)) := by
  intro hall
  obtain ⟨h21, hnot⟩ := erratum_sec2_proof_counterexample_five
  exact hnot ((hall 5 (by decide)).mp h21)

/-- Repaired pair-to-triple density corollary: `pair12TripleSet` and `pair21TripleSet` each have
relative density `1 / 2` in `omegaSet`. -/
theorem corollary_pair_triple_densities :
    HasRelativeDensity pair12TripleSet omegaSet (1 / 2) ∧
      HasRelativeDensity pair21TripleSet omegaSet (1 / 2) := by
  refine ⟨?_, ?_⟩
  · rw [pair12TripleSet_eq, ← hasPermDensity_iff_hasRelativeDensity]
    exact theorem_pairs_densities.1
  · rw [pair21TripleSet_eq]
    exact HasRelativeDensity.diff_r0Set_omega
      (zero_not_mem_syracusePatternSet PatternPerm.perm21)
      ((hasPermDensity_iff_hasRelativeDensity PatternPerm.perm21 (1 / 2)).mp
        theorem_pairs_densities.2)

/-! ### 3. Explicit Two-Step Syracuse Formulas for $m \not\equiv 5 \pmod 8$ (Section 3) -/

/-- One-step Syracuse formula on `7 + 8 * x`: $S(7 + 8x) = 11 + 12x$. -/
theorem collatzSyracuseStep_of_mod_eight_eq_seven (x : ℕ) :
    Nat.collatzSyracuseStep (7 + 8 * x) = 11 + 12 * x :=
  collatzSyracuseStep_eq_of_eq_two_pow_mul (e := 1) ⟨5 + 6 * x, by ring⟩ (by ring)

/-- Two-step Syracuse formula on `7 + 8 * x`: $S^2(7 + 8x) = 17 + 18x$. -/
theorem iterate_two_of_mod_eight_eq_seven (x : ℕ) :
    Nat.collatzSyracuseStep^[2] (7 + 8 * x) = 17 + 18 * x := by
  rw [Function.iterate_succ_apply', Function.iterate_one, collatzSyracuseStep_of_mod_eight_eq_seven]
  exact collatzSyracuseStep_eq_of_eq_two_pow_mul (e := 1) ⟨8 + 9 * x, by ring⟩ (by ring)

/-- One-step Syracuse formula on `9 + 16 * x`: $S(9 + 16x) = 7 + 12x$. -/
theorem collatzSyracuseStep_of_mod_sixteen_eq_nine (x : ℕ) :
    Nat.collatzSyracuseStep (9 + 16 * x) = 7 + 12 * x :=
  collatzSyracuseStep_eq_of_eq_two_pow_mul (e := 2) ⟨3 + 6 * x, by ring⟩ (by ring)

/-- Two-step Syracuse formula on `9 + 16 * x`: $S^2(9 + 16x) = 11 + 18x$. -/
theorem iterate_two_of_mod_sixteen_eq_nine (x : ℕ) :
    Nat.collatzSyracuseStep^[2] (9 + 16 * x) = 11 + 18 * x := by
  rw [Function.iterate_succ_apply', Function.iterate_one,
    collatzSyracuseStep_of_mod_sixteen_eq_nine]
  exact collatzSyracuseStep_eq_of_eq_two_pow_mul (e := 1) ⟨5 + 9 * x, by ring⟩ (by ring)

/-- One-step Syracuse formula on `11 + 16 * x`: $S(11 + 16x) = 17 + 24x$. -/
theorem collatzSyracuseStep_of_mod_sixteen_eq_eleven (x : ℕ) :
    Nat.collatzSyracuseStep (11 + 16 * x) = 17 + 24 * x :=
  collatzSyracuseStep_eq_of_eq_two_pow_mul (e := 1) ⟨8 + 12 * x, by ring⟩ (by ring)

/-- Two-step Syracuse formula on `11 + 16 * x`: $S^2(11 + 16x) = 13 + 18x$. -/
theorem iterate_two_of_mod_sixteen_eq_eleven (x : ℕ) :
    Nat.collatzSyracuseStep^[2] (11 + 16 * x) = 13 + 18 * x := by
  rw [Function.iterate_succ_apply', Function.iterate_one,
    collatzSyracuseStep_of_mod_sixteen_eq_eleven]
  exact collatzSyracuseStep_eq_of_eq_two_pow_mul (e := 2) ⟨6 + 9 * x, by ring⟩ (by ring)

/-- One-step Syracuse formula on `3 + 16 * x`: $S(3 + 16x) = 5 + 24x$. -/
theorem collatzSyracuseStep_of_mod_sixteen_eq_three (x : ℕ) :
    Nat.collatzSyracuseStep (3 + 16 * x) = 5 + 24 * x :=
  collatzSyracuseStep_eq_of_eq_two_pow_mul (e := 1) ⟨2 + 12 * x, by ring⟩ (by ring)

/-- Two-step Syracuse upper bound on `3 + 16 * x`: $S^2(3 + 16x) \le 2 + 9x$. -/
theorem iterate_two_le_of_mod_sixteen_eq_three (x : ℕ) :
    Nat.collatzSyracuseStep^[2] (3 + 16 * x) ≤ 2 + 9 * x := by
  rw [Function.iterate_succ_apply', Function.iterate_one,
    collatzSyracuseStep_of_mod_sixteen_eq_three]
  exact collatzSyracuseStep_le_of_eq_two_pow_mul (e := 3) (by ring)

/-- One-step Syracuse formula on `1 + 16 * x`: $S(1 + 16x) = 1 + 12x$. -/
theorem collatzSyracuseStep_of_mod_sixteen_eq_one (x : ℕ) :
    Nat.collatzSyracuseStep (1 + 16 * x) = 1 + 12 * x :=
  collatzSyracuseStep_eq_of_eq_two_pow_mul (e := 2) ⟨6 * x, by ring⟩ (by ring)

/-- Two-step Syracuse upper bound on `1 + 16 * x`: $S^2(1 + 16x) \le 1 + 9x$. -/
theorem iterate_two_le_of_mod_sixteen_eq_one (x : ℕ) :
    Nat.collatzSyracuseStep^[2] (1 + 16 * x) ≤ 1 + 9 * x := by
  rw [Function.iterate_succ_apply', Function.iterate_one,
    collatzSyracuseStep_of_mod_sixteen_eq_one]
  exact collatzSyracuseStep_le_of_eq_two_pow_mul (e := 2) (by ring)

/-! ### 4. Five-Class Partition and Triple Densities for $m \not\equiv 5 \pmod 8$ -/

/-- The five congruence classes partitioning odd integers $m \not\equiv 5 \pmod 8$:
`0 ↦ 7 (mod 8)`, `1 ↦ 9 (mod 16)`, `2 ↦ 11 (mod 16)`, `3 ↦ 3 (mod 16)`, `4 ↦ 1 (mod 16)`. -/
def nonFiveClass (i : Fin 5) : Set ℕ :=
  match i with
  | 0 => {m : ℕ | Odd m ∧ m % 8 = 7}
  | 1 => {m : ℕ | Odd m ∧ m % 16 = 9}
  | 2 => {m : ℕ | Odd m ∧ m % 16 = 11}
  | 3 => {m : ℕ | Odd m ∧ m % 16 = 3}
  | 4 => {m : ℕ | Odd m ∧ m % 16 = 1}

/-- Definitional unfolding of `nonFiveClass`. -/
lemma nonFiveClass_def (i : Fin 5) :
    nonFiveClass i =
      match i with
      | 0 => {m : ℕ | Odd m ∧ m % 8 = 7}
      | 1 => {m : ℕ | Odd m ∧ m % 16 = 9}
      | 2 => {m : ℕ | Odd m ∧ m % 16 = 11}
      | 3 => {m : ℕ | Odd m ∧ m % 16 = 3}
      | 4 => {m : ℕ | Odd m ∧ m % 16 = 1} := by rfl

/-- Evaluation of `nonFiveClass` at `0`: odd integers congruent to `7 (mod 8)`. -/
@[simp] theorem nonFiveClass_zero : nonFiveClass 0 = {m : ℕ | Odd m ∧ m % 8 = 7} := by rfl
/-- Evaluation of `nonFiveClass` at `1`: odd integers congruent to `9 (mod 16)`. -/
@[simp] theorem nonFiveClass_one : nonFiveClass 1 = {m : ℕ | Odd m ∧ m % 16 = 9} := by rfl
/-- Evaluation of `nonFiveClass` at `2`: odd integers congruent to `11 (mod 16)`. -/
@[simp] theorem nonFiveClass_two : nonFiveClass 2 = {m : ℕ | Odd m ∧ m % 16 = 11} := by rfl
/-- Evaluation of `nonFiveClass` at `3`: odd integers congruent to `3 (mod 16)`. -/
@[simp] theorem nonFiveClass_three : nonFiveClass 3 = {m : ℕ | Odd m ∧ m % 16 = 3} := by rfl
/-- Evaluation of `nonFiveClass` at `4`: odd integers congruent to `1 (mod 16)`. -/
@[simp] theorem nonFiveClass_four : nonFiveClass 4 = {m : ℕ | Odd m ∧ m % 16 = 1} := by rfl

/-- Membership characterization for `nonFiveClass i` (`i : Fin 5`). -/
theorem mem_nonFiveClass (i : Fin 5) (m : ℕ) :
    m ∈ nonFiveClass i ↔
      Odd m ∧ ((i.1 = 0 ∧ m % 8 = 7) ∨ (i.1 = 1 ∧ m % 16 = 9) ∨
        (i.1 = 2 ∧ m % 16 = 11) ∨ (i.1 = 3 ∧ m % 16 = 3) ∨ (i.1 = 4 ∧ m % 16 = 1)) := by
  rcases i with ⟨v, hv⟩
  rcases (by omega : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4) with rfl | rfl | rfl | rfl | rfl
  · change m ∈ nonFiveClass 0 ↔ _
    rw [nonFiveClass_zero, Set.mem_ofPred_eq]
    exact ⟨fun ⟨ho, h⟩ ↦ ⟨ho, Or.inl ⟨rfl, h⟩⟩, fun ⟨ho, h⟩ ↦ ⟨ho, by dsimp only at h; omega⟩⟩
  · change m ∈ nonFiveClass 1 ↔ _
    rw [nonFiveClass_one, Set.mem_ofPred_eq]
    exact ⟨fun ⟨ho, h⟩ ↦ ⟨ho, Or.inr (Or.inl ⟨rfl, h⟩)⟩,
      fun ⟨ho, h⟩ ↦ ⟨ho, by dsimp only at h; omega⟩⟩
  · change m ∈ nonFiveClass 2 ↔ _
    rw [nonFiveClass_two, Set.mem_ofPred_eq]
    exact ⟨fun ⟨ho, h⟩ ↦ ⟨ho, Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))⟩,
      fun ⟨ho, h⟩ ↦ ⟨ho, by dsimp only at h; omega⟩⟩
  · change m ∈ nonFiveClass 3 ↔ _
    rw [nonFiveClass_three, Set.mem_ofPred_eq]
    exact ⟨fun ⟨ho, h⟩ ↦ ⟨ho, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩)))⟩,
      fun ⟨ho, h⟩ ↦ ⟨ho, by dsimp only at h; omega⟩⟩
  · change m ∈ nonFiveClass 4 ↔ _
    rw [nonFiveClass_four, Set.mem_ofPred_eq]
    exact ⟨fun ⟨ho, h⟩ ↦ ⟨ho, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, h⟩)))⟩,
      fun ⟨ho, h⟩ ↦ ⟨ho, by dsimp only at h; omega⟩⟩

/-- Every odd integer with $m \not\equiv 5 \pmod 8$ lies in one of the five congruence classes
`7 (mod 8)`, `9 (mod 16)`, `11 (mod 16)`, `3 (mod 16)`, `1 (mod 16)`. -/
theorem odd_not_mod_eight_eq_five_cases {m : ℕ} (hm : Odd m) (hm5 : m % 8 ≠ 5) :
    m % 8 = 7 ∨ m % 16 = 9 ∨ m % 16 = 11 ∨ m % 16 = 3 ∨ m % 16 = 1 := by
  rcases hm with ⟨t, rfl⟩
  omega

/-- The five congruence classes in `nonFiveClass` are pairwise disjoint. -/
theorem nonFiveClass_pairwiseDisjoint :
    (Set.univ : Set (Fin 5)).PairwiseDisjoint nonFiveClass := by
  intro i _ j _ hij
  rw [Function.onFun, Set.disjoint_left]
  intro m hmi hmj
  rw [mem_nonFiveClass] at hmi hmj
  have hijv : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
  omega

/-- Exact 5-class partition theorem: every odd integer with $m \not\equiv 5 \pmod 8$ belongs to
a unique class `nonFiveClass i` (`i : Fin 5`). -/
theorem odd_not_mod_eight_eq_five_partition {m : ℕ} (hm : Odd m) (hm5 : m % 8 ≠ 5) :
    ∃! i : Fin 5, m ∈ nonFiveClass i := by
  have huniq : ∀ {i j : Fin 5}, m ∈ nonFiveClass i → m ∈ nonFiveClass j → j = i := by
    intro i j hi hj
    by_contra hne
    exact (Set.disjoint_left.mp
      (nonFiveClass_pairwiseDisjoint (Set.mem_univ j) (Set.mem_univ i) hne)) hj hi
  rcases odd_not_mod_eight_eq_five_cases hm hm5 with h7 | h9 | h11 | h3 | h1
  · exact ⟨0, ⟨hm, h7⟩, fun j hj ↦ huniq ⟨hm, h7⟩ hj⟩
  · exact ⟨1, ⟨hm, h9⟩, fun j hj ↦ huniq ⟨hm, h9⟩ hj⟩
  · exact ⟨2, ⟨hm, h11⟩, fun j hj ↦ huniq ⟨hm, h11⟩ hj⟩
  · exact ⟨3, ⟨hm, h3⟩, fun j hj ↦ huniq ⟨hm, h3⟩ hj⟩
  · exact ⟨4, ⟨hm, h1⟩, fun j hj ↦ huniq ⟨hm, h1⟩ hj⟩

/-- Union identity for the 5-class partition of odd integers with $m \not\equiv 5 \pmod 8$. -/
theorem iUnion_nonFiveClass_eq :
    (⋃ i : Fin 5, nonFiveClass i) = {m : ℕ | Odd m ∧ m % 8 ≠ 5} := by
  ext m
  simp only [Set.mem_iUnion, mem_nonFiveClass, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, hm, hcases⟩
    exact ⟨hm, by omega⟩
  · rintro ⟨hm, hm5⟩
    obtain ⟨i, hi, _⟩ := odd_not_mod_eight_eq_five_partition hm hm5
    rw [mem_nonFiveClass] at hi
    exact ⟨i, hi⟩

/-- If $m \equiv 7 \pmod 8$, then $(m, S(m), S^2(m))$ has pattern `(1, 2, 3)`. -/
theorem hasSyracusePattern_perm123_of_mod_eight_eq_seven {m : ℕ} (hm : m % 8 = 7) :
    HasSyracusePattern PatternPerm.perm123 m := by
  set x := m / 8
  have hm_eq : m = 7 + 8 * x := by omega
  have hs1 : Nat.collatzSyracuseStep m = 11 + 12 * x := by
    rw [hm_eq, collatzSyracuseStep_of_mod_eight_eq_seven]
  have hs2 : Nat.collatzSyracuseStep^[2] m = 17 + 18 * x := by
    rw [hm_eq, iterate_two_of_mod_eight_eq_seven]
  exact (hasSyracusePattern_perm123_iff m).mpr ⟨⟨3 + 4 * x, by omega⟩, by omega, by omega⟩

/-- If $m \equiv 9 \pmod{16}$, then $(m, S(m), S^2(m))$ has pattern `(2, 1, 3)`. -/
theorem hasSyracusePattern_perm213_of_mod_sixteen_eq_nine {m : ℕ} (hm : m % 16 = 9) :
    HasSyracusePattern PatternPerm.perm213 m := by
  set x := m / 16
  have hm_eq : m = 9 + 16 * x := by omega
  have hs1 : Nat.collatzSyracuseStep m = 7 + 12 * x := by
    rw [hm_eq, collatzSyracuseStep_of_mod_sixteen_eq_nine]
  have hs2 : Nat.collatzSyracuseStep^[2] m = 11 + 18 * x := by
    rw [hm_eq, iterate_two_of_mod_sixteen_eq_nine]
  exact (hasSyracusePattern_perm213_iff m).mpr ⟨⟨4 + 8 * x, by omega⟩, by omega, by omega⟩

/-- If $m \equiv 11 \pmod{16}$, then $(m, S(m), S^2(m))$ has pattern `(1, 3, 2)`. -/
theorem hasSyracusePattern_perm132_of_mod_sixteen_eq_eleven {m : ℕ} (hm : m % 16 = 11) :
    HasSyracusePattern PatternPerm.perm132 m := by
  set x := m / 16
  have hm_eq : m = 11 + 16 * x := by omega
  have hs1 : Nat.collatzSyracuseStep m = 17 + 24 * x := by
    rw [hm_eq, collatzSyracuseStep_of_mod_sixteen_eq_eleven]
  have hs2 : Nat.collatzSyracuseStep^[2] m = 13 + 18 * x := by
    rw [hm_eq, iterate_two_of_mod_sixteen_eq_eleven]
  exact (hasSyracusePattern_perm132_iff m).mpr ⟨⟨5 + 8 * x, by omega⟩, by omega, by omega⟩

/-- If $m \equiv 3 \pmod{16}$, then $(m, S(m), S^2(m))$ has pattern `(2, 3, 1)`. -/
theorem hasSyracusePattern_perm231_of_mod_sixteen_eq_three {m : ℕ} (hm : m % 16 = 3) :
    HasSyracusePattern PatternPerm.perm231 m := by
  set x := m / 16
  have hm_eq : m = 3 + 16 * x := by omega
  have hs1 : Nat.collatzSyracuseStep m = 5 + 24 * x := by
    rw [hm_eq, collatzSyracuseStep_of_mod_sixteen_eq_three]
  have hs2 : Nat.collatzSyracuseStep^[2] m ≤ 2 + 9 * x := by
    rw [hm_eq]; exact iterate_two_le_of_mod_sixteen_eq_three x
  exact (hasSyracusePattern_perm231_iff m).mpr ⟨⟨1 + 8 * x, by omega⟩, by omega, by omega⟩

/-- If $m \equiv 1 \pmod{16}$ and $m > 1$, then $(m, S(m), S^2(m))$ has pattern `(3, 2, 1)`. -/
theorem hasSyracusePattern_perm321_of_mod_sixteen_eq_one {m : ℕ} (hm : m % 16 = 1)
    (hm1 : 1 < m) : HasSyracusePattern PatternPerm.perm321 m := by
  set x := m / 16
  have hm_eq : m = 1 + 16 * x := by omega
  have hx : 1 ≤ x := by omega
  have hs1 : Nat.collatzSyracuseStep m = 1 + 12 * x := by
    rw [hm_eq, collatzSyracuseStep_of_mod_sixteen_eq_one]
  have hs2 : Nat.collatzSyracuseStep^[2] m ≤ 1 + 9 * x := by
    rw [hm_eq]; exact iterate_two_le_of_mod_sixteen_eq_one x
  exact (hasSyracusePattern_perm321_iff m).mpr ⟨⟨8 * x, by omega⟩, by omega, by omega⟩

private lemma eq_of_hasSyracusePattern_three {σ τ : PatternPerm} (hσ : σ.size = 3)
    (hτ : τ.size = 3) {m : ℕ} (hmσ : HasSyracusePattern σ m) (hmτ : HasSyracusePattern τ m) :
    σ = τ := by
  by_contra hne
  exact Set.disjoint_left.mp (disjoint_syracusePatternSet_of_ne (hσ.trans hτ.symm) hne)
    ((mem_syracusePatternSet σ m).mpr hmσ) ((mem_syracusePatternSet τ m).mpr hmτ)

private lemma mod_of_hasSyracusePattern_not_five_elim {σ : PatternPerm} (hsz : σ.size = 3)
    {m : ℕ} (hm : HasSyracusePattern σ m) (hm5 : m % 8 ≠ 5) :
    (σ = PatternPerm.perm123 → m % 8 = 7) ∧
      (σ = PatternPerm.perm213 → m % 16 = 9) ∧
      (σ = PatternPerm.perm132 → m % 16 = 11) ∧
      (σ = PatternPerm.perm231 → m % 16 = 3) ∧
      (σ = PatternPerm.perm321 → m % 16 = 1 ∧ 1 < m) ∧
      σ ≠ PatternPerm.perm312 := by
  have hm1 : 1 < m := one_lt_of_hasSyracusePattern (by omega) hm
  rcases odd_not_mod_eight_eq_five_cases (odd_of_hasSyracusePattern hm) hm5 with
      h7 | h9 | h11 | h3 | h1
  · have h := eq_of_hasSyracusePattern_three hsz rfl hm
      (hasSyracusePattern_perm123_of_mod_eight_eq_seven h7)
    subst h
    exact ⟨fun _ ↦ h7, fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide),
      fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide), by decide⟩
  · have h := eq_of_hasSyracusePattern_three hsz PatternPerm.size_perm213 hm
      (hasSyracusePattern_perm213_of_mod_sixteen_eq_nine h9)
    subst h
    exact ⟨fun h ↦ absurd h (by decide), fun _ ↦ h9, fun h ↦ absurd h (by decide),
      fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide), by decide⟩
  · have h := eq_of_hasSyracusePattern_three hsz PatternPerm.size_perm132 hm
      (hasSyracusePattern_perm132_of_mod_sixteen_eq_eleven h11)
    subst h
    exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide), fun _ ↦ h11,
      fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide), by decide⟩
  · have h := eq_of_hasSyracusePattern_three hsz PatternPerm.size_perm231 hm
      (hasSyracusePattern_perm231_of_mod_sixteen_eq_three h3)
    subst h
    exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide),
      fun h ↦ absurd h (by decide), fun _ ↦ h3, fun h ↦ absurd h (by decide), by decide⟩
  · have h := eq_of_hasSyracusePattern_three hsz rfl hm
      (hasSyracusePattern_perm321_of_mod_sixteen_eq_one h1 hm1)
    subst h
    exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide),
      fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide), fun _ ↦ ⟨h1, hm1⟩, by decide⟩

private lemma syracusePatternSet_inter_not_five_eq_of {σ : PatternPerm} {P : ℕ → Prop}
    (h1 : ∀ {m}, HasSyracusePattern σ m → m % 8 ≠ 5 → P m)
    (h2 : ∀ {m}, Odd m → P m → HasSyracusePattern σ m ∧ m % 8 ≠ 5) :
    syracusePatternSet σ ∩ {m : ℕ | m % 8 ≠ 5} = {m : ℕ | Odd m ∧ P m} := by
  ext m
  simp only [Set.mem_inter_iff, mem_syracusePatternSet, Set.mem_ofPred_eq]
  exact ⟨fun ⟨hm, hm5⟩ ↦ ⟨odd_of_hasSyracusePattern hm, h1 hm hm5⟩, fun ⟨ho, hp⟩ ↦ h2 ho hp⟩

/-- Pattern `(3, 1, 2)` never occurs for odd integers $m \not\equiv 5 \pmod 8$. -/
theorem not_hasSyracusePattern_perm312_of_mod_eight_ne_five {m : ℕ} (hm5 : m % 8 ≠ 5) :
    ¬ HasSyracusePattern PatternPerm.perm312 m :=
  fun hm ↦ (mod_of_hasSyracusePattern_not_five_elim PatternPerm.size_perm312 hm hm5).2.2.2.2.2 rfl

/-- Set form: `syracusePatternSet PatternPerm.perm312 ∩ {m : ℕ | m % 8 ≠ 5} = ∅`. -/
theorem syracusePatternSet_perm312_inter_not_five_eq_empty :
    syracusePatternSet PatternPerm.perm312 ∩ {m : ℕ | m % 8 ≠ 5} = ∅ := by
  ext m
  simp only [Set.mem_inter_iff, mem_syracusePatternSet, Set.mem_ofPred_eq,
    Set.mem_empty_iff_false, iff_false, not_and]
  exact fun hm hm5 ↦ not_hasSyracusePattern_perm312_of_mod_eight_ne_five hm5 hm

/-- Exact characterization of `(1, 2, 3)` among integers $m \not\equiv 5 \pmod 8$. -/
theorem syracusePatternSet_perm123_inter_not_five_eq :
    syracusePatternSet PatternPerm.perm123 ∩ {m : ℕ | m % 8 ≠ 5} =
      {m : ℕ | Odd m ∧ m % 8 = 7} :=
  syracusePatternSet_inter_not_five_eq_of
    (fun hm hm5 ↦ (mod_of_hasSyracusePattern_not_five_elim rfl hm hm5).1 rfl)
    (fun _ h7 ↦ ⟨hasSyracusePattern_perm123_of_mod_eight_eq_seven h7, by omega⟩)

/-- Exact characterization of `(2, 1, 3)` among integers $m \not\equiv 5 \pmod 8$. -/
theorem syracusePatternSet_perm213_inter_not_five_eq :
    syracusePatternSet PatternPerm.perm213 ∩ {m : ℕ | m % 8 ≠ 5} =
      {m : ℕ | Odd m ∧ m % 16 = 9} :=
  syracusePatternSet_inter_not_five_eq_of
    (fun hm hm5 ↦
      (mod_of_hasSyracusePattern_not_five_elim PatternPerm.size_perm213 hm hm5).2.1 rfl)
    (fun _ h9 ↦ ⟨hasSyracusePattern_perm213_of_mod_sixteen_eq_nine h9, by omega⟩)

/-- Exact characterization of `(1, 3, 2)` among integers $m \not\equiv 5 \pmod 8$. -/
theorem syracusePatternSet_perm132_inter_not_five_eq :
    syracusePatternSet PatternPerm.perm132 ∩ {m : ℕ | m % 8 ≠ 5} =
      {m : ℕ | Odd m ∧ m % 16 = 11} :=
  syracusePatternSet_inter_not_five_eq_of
    (fun hm hm5 ↦
      (mod_of_hasSyracusePattern_not_five_elim PatternPerm.size_perm132 hm hm5).2.2.1 rfl)
    (fun _ h11 ↦ ⟨hasSyracusePattern_perm132_of_mod_sixteen_eq_eleven h11, by omega⟩)

/-- Exact characterization of `(2, 3, 1)` among integers $m \not\equiv 5 \pmod 8$. -/
theorem syracusePatternSet_perm231_inter_not_five_eq :
    syracusePatternSet PatternPerm.perm231 ∩ {m : ℕ | m % 8 ≠ 5} =
      {m : ℕ | Odd m ∧ m % 16 = 3} :=
  syracusePatternSet_inter_not_five_eq_of
    (fun hm hm5 ↦
      (mod_of_hasSyracusePattern_not_five_elim PatternPerm.size_perm231 hm hm5).2.2.2.1 rfl)
    (fun _ h3 ↦ ⟨hasSyracusePattern_perm231_of_mod_sixteen_eq_three h3, by omega⟩)

/-- Exact characterization of `(3, 2, 1)` among integers $m \not\equiv 5 \pmod 8$. -/
theorem syracusePatternSet_perm321_inter_not_five_eq :
    syracusePatternSet PatternPerm.perm321 ∩ {m : ℕ | m % 8 ≠ 5} =
      {m : ℕ | Odd m ∧ m % 16 = 1 ∧ 1 < m} :=
  syracusePatternSet_inter_not_five_eq_of
    (fun hm hm5 ↦ (mod_of_hasSyracusePattern_not_five_elim rfl hm hm5).2.2.2.2.1 rfl)
    (fun _ ⟨h1, hm1⟩ ↦ ⟨hasSyracusePattern_perm321_of_mod_sixteen_eq_one h1 hm1, by omega⟩)

private lemma hasRelativeDensity_mod_eight {r : ℕ} (hr : Odd r) :
    HasRelativeDensity {m : ℕ | Odd m ∧ m % 8 = r % 8} omegaSet (1 / 4) := by
  have h := hasRelativeDensity_mod_omega (q := 8) (by decide) (by decide) hr
  norm_num [show (2 : ℝ) / 8 = 1 / 4 by norm_num] at h ⊢
  exact h

private lemma hasRelativeDensity_mod_sixteen {r : ℕ} (hr : Odd r) :
    HasRelativeDensity {m : ℕ | Odd m ∧ m % 16 = r % 16} omegaSet (1 / 8) := by
  have h := hasRelativeDensity_mod_omega (q := 16) (by decide) (by decide) hr
  norm_num [show (2 : ℝ) / 16 = 1 / 8 by norm_num] at h ⊢
  exact h

/-- Relative densities in `omegaSet` of the five congruence classes `nonFiveClass 0..4`:
`1/4`, `1/8`, `1/8`, `1/8`, `1/8`. -/
theorem nonFiveClass_densities :
    HasRelativeDensity (nonFiveClass 0) omegaSet (1 / 4) ∧
      HasRelativeDensity (nonFiveClass 1) omegaSet (1 / 8) ∧
      HasRelativeDensity (nonFiveClass 2) omegaSet (1 / 8) ∧
      HasRelativeDensity (nonFiveClass 3) omegaSet (1 / 8) ∧
      HasRelativeDensity (nonFiveClass 4) omegaSet (1 / 8) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa using hasRelativeDensity_mod_eight (r := 7) (by decide)
  · simpa using hasRelativeDensity_mod_sixteen (r := 9) (by decide)
  · simpa using hasRelativeDensity_mod_sixteen (r := 11) (by decide)
  · simpa using hasRelativeDensity_mod_sixteen (r := 3) (by decide)
  · simpa using hasRelativeDensity_mod_sixteen (r := 1) (by decide)

/-- The set of odd positive integers $m \not\equiv 5 \pmod 8$ has relative density `3 / 4` in
`omegaSet`. -/
theorem hasRelativeDensity_odd_not_mod_eight_eq_five :
    HasRelativeDensity {m : ℕ | Odd m ∧ m % 8 ≠ 5} omegaSet (3 / 4) := by
  rw [← iUnion_nonFiveClass_eq]
  have h0 : ∀ i ∈ (Finset.univ : Finset (Fin 5)), 0 ∉ nonFiveClass i := fun i _ hi ↦ by
    rw [mem_nonFiveClass] at hi
    exact absurd hi.1 (by decide)
  have hbi := hasRelativeDensity_biUnion_omega Finset.univ h0
    (fun i _ j _ hij ↦ nonFiveClass_pairwiseDisjoint (Set.mem_univ i) (Set.mem_univ j) hij)
    (d := ![1 / 4, 1 / 8, 1 / 8, 1 / 8, 1 / 8]) fun i _ ↦ by
      fin_cases i
      · exact nonFiveClass_densities.1
      · exact nonFiveClass_densities.2.1
      · exact nonFiveClass_densities.2.2.1
      · exact nonFiveClass_densities.2.2.2.1
      · exact nonFiveClass_densities.2.2.2.2
  have hsum : (∑ i : Fin 5, (![1 / 4, 1 / 8, 1 / 8, 1 / 8, 1 / 8] : Fin 5 → ℝ) i) = 3 / 4 := by
    simp [Fin.sum_univ_five]
    norm_num
  have hU : (⋃ i ∈ (Finset.univ : Finset (Fin 5)), nonFiveClass i) =
      ⋃ i : Fin 5, nonFiveClass i := by
    simp
  rwa [hU, hsum] at hbi

/-- Relative densities in `omegaSet` of the five triple patterns restricted to $m \not\equiv 5
\pmod 8$: `1/4` for `(1, 2, 3)` and `1/8` each for `(2, 1, 3)`, `(1, 3, 2)`, `(2, 3, 1)`, and
`(3, 2, 1)`. -/
theorem theorem_triples_not_five_densities :
    HasRelativeDensity (syracusePatternSet PatternPerm.perm123 ∩ {m : ℕ | m % 8 ≠ 5}) omegaSet
        (1 / 4) ∧
      HasRelativeDensity (syracusePatternSet PatternPerm.perm213 ∩ {m : ℕ | m % 8 ≠ 5}) omegaSet
        (1 / 8) ∧
      HasRelativeDensity (syracusePatternSet PatternPerm.perm132 ∩ {m : ℕ | m % 8 ≠ 5}) omegaSet
        (1 / 8) ∧
      HasRelativeDensity (syracusePatternSet PatternPerm.perm231 ∩ {m : ℕ | m % 8 ≠ 5}) omegaSet
        (1 / 8) ∧
      HasRelativeDensity (syracusePatternSet PatternPerm.perm321 ∩ {m : ℕ | m % 8 ≠ 5}) omegaSet
        (1 / 8) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [syracusePatternSet_perm123_inter_not_five_eq]; exact nonFiveClass_densities.1
  · rw [syracusePatternSet_perm213_inter_not_five_eq]; exact nonFiveClass_densities.2.1
  · rw [syracusePatternSet_perm132_inter_not_five_eq]; exact nonFiveClass_densities.2.2.1
  · rw [syracusePatternSet_perm231_inter_not_five_eq]; exact nonFiveClass_densities.2.2.2.1
  · rw [syracusePatternSet_perm321_inter_not_five_eq]
    have h4 := nonFiveClass_densities.2.2.2.2
    rw [nonFiveClass_four] at h4
    exact hasRelativeDensity_gt_one h4

/-- Full triple-pattern classification and relative density theorem for odd integers
$m \not\equiv 5 \pmod 8$: every such $m$ belongs to a unique class `nonFiveClass i` (`i : Fin 5`),
each class uniquely determines the triple permutation pattern for all $m > 1$ in that class, and
the five patterns have relative densities `1/4, 1/8, 1/8, 1/8, 1/8` in `omegaSet`. -/
theorem theorem_triples_not_five :
    (∀ m ∈ omegaSet, m % 8 ≠ 5 → ∃! i : Fin 5, m ∈ nonFiveClass i) ∧
    (∀ m ∈ nonFiveClass 0, 1 < m →
      HasSyracusePattern PatternPerm.perm123 m ∧
        ∀ σ : PatternPerm, σ.size = 3 → HasSyracusePattern σ m → σ = PatternPerm.perm123) ∧
    (∀ m ∈ nonFiveClass 1, 1 < m →
      HasSyracusePattern PatternPerm.perm213 m ∧
        ∀ σ : PatternPerm, σ.size = 3 → HasSyracusePattern σ m → σ = PatternPerm.perm213) ∧
    (∀ m ∈ nonFiveClass 2, 1 < m →
      HasSyracusePattern PatternPerm.perm132 m ∧
        ∀ σ : PatternPerm, σ.size = 3 → HasSyracusePattern σ m → σ = PatternPerm.perm132) ∧
    (∀ m ∈ nonFiveClass 3, 1 < m →
      HasSyracusePattern PatternPerm.perm231 m ∧
        ∀ σ : PatternPerm, σ.size = 3 → HasSyracusePattern σ m → σ = PatternPerm.perm231) ∧
    (∀ m ∈ nonFiveClass 4, 1 < m →
      HasSyracusePattern PatternPerm.perm321 m ∧
        ∀ σ : PatternPerm, σ.size = 3 → HasSyracusePattern σ m → σ = PatternPerm.perm321) ∧
    HasRelativeDensity (syracusePatternSet PatternPerm.perm123 ∩ {m : ℕ | m % 8 ≠ 5})
      omegaSet (1 / 4) ∧
    HasRelativeDensity (syracusePatternSet PatternPerm.perm213 ∩ {m : ℕ | m % 8 ≠ 5})
      omegaSet (1 / 8) ∧
    HasRelativeDensity (syracusePatternSet PatternPerm.perm132 ∩ {m : ℕ | m % 8 ≠ 5})
      omegaSet (1 / 8) ∧
    HasRelativeDensity (syracusePatternSet PatternPerm.perm231 ∩ {m : ℕ | m % 8 ≠ 5})
      omegaSet (1 / 8) ∧
    HasRelativeDensity (syracusePatternSet PatternPerm.perm321 ∩ {m : ℕ | m % 8 ≠ 5})
      omegaSet (1 / 8) := by
  refine ⟨fun m hm hm5 ↦ odd_not_mod_eight_eq_five_partition (mem_omegaSet.mp hm) hm5,
    ?_, ?_, ?_, ?_, ?_, theorem_triples_not_five_densities⟩
  · intro m hm _
    have hpat := hasSyracusePattern_perm123_of_mod_eight_eq_seven hm.2
    exact ⟨hpat, fun σ hsz hσ ↦ eq_of_hasSyracusePattern_three hsz rfl hσ hpat⟩
  · intro m hm _
    have hpat := hasSyracusePattern_perm213_of_mod_sixteen_eq_nine hm.2
    exact ⟨hpat, fun σ hsz hσ ↦
      eq_of_hasSyracusePattern_three hsz PatternPerm.size_perm213 hσ hpat⟩
  · intro m hm _
    have hpat := hasSyracusePattern_perm132_of_mod_sixteen_eq_eleven hm.2
    exact ⟨hpat, fun σ hsz hσ ↦
      eq_of_hasSyracusePattern_three hsz PatternPerm.size_perm132 hσ hpat⟩
  · intro m hm _
    have hpat := hasSyracusePattern_perm231_of_mod_sixteen_eq_three hm.2
    exact ⟨hpat, fun σ hsz hσ ↦
      eq_of_hasSyracusePattern_three hsz PatternPerm.size_perm231 hσ hpat⟩
  · intro m hm hm1
    have hpat := hasSyracusePattern_perm321_of_mod_sixteen_eq_one hm.2 hm1
    exact ⟨hpat, fun σ hsz hσ ↦ eq_of_hasSyracusePattern_three hsz rfl hσ hpat⟩

end Papers.arxiv_2308_00644
