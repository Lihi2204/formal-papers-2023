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

/-!
# Congruence-Class Orbit Lemmas and Partition Relative Density

Formalizes the four congruence-class orbit lemmas (`\label{Syracuse:lemma:1}`–
`\label{Syracuse:lemma:4}`) and the partition relative density lemma from Section 4 of Melvyn B.
Nathanson, *Permutation Patterns
of the Iterated Syracuse Function* (`arXiv:2308.00644`, Integers 24A (2024), #A14, pp. 1–24).

Every declaration lives inside `namespace Papers.arxiv_2308_00644` and is proved under standard
Lean axioms.

## Main declarations

- `pos_and_odd_of_mod_eight_eq_five`, `pos_and_odd_of_modEq_eight_five`.
- `syracuse_lemma_1`, `syracuse_lemma_2`, `syracuse_lemma_3`, `syracuse_lemma_4`.
- `relativeDensity_partition_of_subsets`.

## Source correspondence

- `main.tex` Section 4:
  - `\label{Syracuse:lemma:1}`: `syracuse_lemma_1`.
  - `\label{Syracuse:lemma:2}`: `syracuse_lemma_2`.
  - `\label{Syracuse:lemma:3}`: `syracuse_lemma_3`.
  - `\label{Syracuse:lemma:4}`: `syracuse_lemma_4`.
  - `\label{Syracuse:lemma:densityW}`: `relativeDensity_partition_of_subsets`.

## Formalization Notes

None.
-/

public section

open Filter
open scoped Topology

namespace Papers.arxiv_2308_00644

/-! ### 1. Arithmetic and Modular Helpers -/

/-- Any natural number satisfying `m % 8 = 5` is positive and odd. -/
theorem pos_and_odd_of_mod_eight_eq_five {m : ℕ} (h : m % 8 = 5) : 0 < m ∧ Odd m :=
  ⟨by omega, Nat.odd_iff.mpr (by omega)⟩

/-- Any natural number congruent to `5` modulo `8` is positive and odd. -/
theorem pos_and_odd_of_modEq_eight_five {m : ℕ} (h : m ≡ 5 [MOD 8]) : 0 < m ∧ Odd m :=
  pos_and_odd_of_mod_eight_eq_five (by simpa [Nat.ModEq] using h)

private lemma eq_add_mul_of_modEq_lt {q m a : ℕ} (ha : a < q) (h : m ≡ a [MOD q]) :
    ∃ x : ℕ, m = a + q * x := by
  change m % q = a % q at h
  rw [Nat.mod_eq_of_lt ha] at h
  exact ⟨m / q, by have hdiv := Nat.div_add_mod m q; omega⟩

private lemma two_pow_two_mul (n : ℕ) : 2 ^ (2 * n) = 4 ^ n := by
  rw [pow_mul]
  norm_num

private lemma two_pow_two_mul_add_one (n : ℕ) : 2 ^ (2 * n + 1) = 2 * 4 ^ n := by
  rw [pow_succ', two_pow_two_mul]

private lemma eight_dvd_two_mul_pow_four {k : ℕ} (hk : 1 ≤ k) : 8 ∣ 2 * 4 ^ k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  exact ⟨4 ^ j, by ring⟩

private lemma eight_dvd_pow_four_succ {k : ℕ} (hk : 1 ≤ k) : 8 ∣ 4 ^ (k + 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  exact ⟨2 * 4 ^ j, by ring⟩

private lemma mod_eight_add_dvd {a b : ℕ} (ha : a % 8 = 5) (hb : 8 ∣ b) :
    (a + b) % 8 = 5 := by
  rcases hb with ⟨t, rfl⟩
  omega

/-! ### 2. Congruence-Class Orbit Lemmas (`Syracuse:lemma:1`–`Syracuse:lemma:4`) -/

/-- For $k \ge 1$, every integer $m \equiv r_k + 2 \cdot 4^k \pmod{2 \cdot 4^{k+1}}$ satisfies
$m \equiv 5 \pmod 8$ and has Syracuse permutation pattern `(3, 2, 1)`. -/
theorem syracuse_lemma_1 {k m : ℕ} (hk : 1 ≤ k)
    (hmod : m ≡ rSeq k + 2 * 4 ^ k [MOD 2 * 4 ^ (k + 1)]) :
    m % 8 = 5 ∧ HasSyracusePattern PatternPerm.perm321 m := by
  have hlt_mod : rSeq k + 2 * 4 ^ k < 2 * 4 ^ (k + 1) := by
    have hr := rSeq_lt_pow_four_succ k
    have h4 : 4 ^ (k + 1) = 4 * 4 ^ k := by ring
    omega
  obtain ⟨x, hm⟩ := eq_add_mul_of_modEq_lt hlt_mod hmod
  have hm8 : m % 8 = 5 := by
    rw [hm]
    exact mod_eight_add_dvd
      (mod_eight_add_dvd (rSeq_mod_eight hk) (eight_dvd_two_mul_pow_four hk))
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (eight_dvd_pow_four_succ hk) 2) x)
  have hm_odd : Odd m := (pos_and_odd_of_mod_eight_eq_five hm8).2
  have h3m : 3 * m + 1 = 2 ^ (2 * k + 1) * (5 + 12 * x) := by
    have hr := three_mul_rSeq_add_one k
    have h4 : 4 ^ (k + 1) = 4 * 4 ^ k := by ring
    rw [hm, two_pow_two_mul_add_one]
    calc
      3 * (rSeq k + 2 * 4 ^ k + 2 * 4 ^ (k + 1) * x) + 1
          = (3 * rSeq k + 1) + 6 * 4 ^ k + 6 * 4 ^ (k + 1) * x := by ring
      _ = 4 ^ (k + 1) + 6 * 4 ^ k + 6 * 4 ^ (k + 1) * x := by rw [hr]
      _ = 4 * 4 ^ k + 6 * 4 ^ k + 6 * (4 * 4 ^ k) * x := by rw [h4]
      _ = 2 * 4 ^ k * (5 + 12 * x) := by ring
  have hS1 : Nat.collatzSyracuseStep m = 5 + 12 * x :=
    collatzSyracuseStep_eq_of_eq_two_pow_mul ⟨2 + 6 * x, by ring⟩ h3m
  have hS2_le : Nat.collatzSyracuseStep^[2] m ≤ 4 + 9 * x := by
    rw [Function.iterate_succ_apply', Function.iterate_one, hS1]
    exact collatzSyracuseStep_le_of_eq_two_pow_mul (e := 2) (k := 4 + 9 * x) (by ring)
  have hm_ge : 12 + 32 * x ≤ m := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have h4j : 1 ≤ 4 ^ j := Nat.one_le_pow j 4 (by omega)
    have hr := pow_four_le_rSeq (j + 1)
    have h4a : 4 ^ (j + 1) = 4 * 4 ^ j := by ring
    have h4b : 4 ^ (j + 1 + 1) = 16 * 4 ^ j := by ring
    rw [hm]
    nlinarith
  refine ⟨hm8, (hasSyracusePattern_perm321_iff m).mpr ⟨hm_odd, ?_, ?_⟩⟩
  · omega
  · omega

/-- For $k \ge 1$, every integer $m \equiv r_k \pmod{4^{k+2}}$ satisfies $m \equiv 5 \pmod 8$, and
either $m = r_k$ with $S(m) = S^2(m) = 1$ or $(m, S(m), S^2(m))$ has permutation pattern
`(3, 2, 1)`. -/
theorem syracuse_lemma_2 {k m : ℕ} (hk : 1 ≤ k) (hmod : m ≡ rSeq k [MOD 4 ^ (k + 2)]) :
    m % 8 = 5 ∧
      ((m = rSeq k ∧ Nat.collatzSyracuseStep m = 1 ∧ Nat.collatzSyracuseStep^[2] m = 1) ∨
        (m ≠ rSeq k ∧ HasSyracusePattern PatternPerm.perm321 m)) := by
  have hlt_mod : rSeq k < 4 ^ (k + 2) := by
    have hr := rSeq_lt_pow_four_succ k
    have h4 : 4 ^ (k + 2) = 4 * 4 ^ (k + 1) := by ring
    have hpos : 0 < 4 ^ (k + 1) := by positivity
    omega
  obtain ⟨x, hm⟩ := eq_add_mul_of_modEq_lt hlt_mod hmod
  have hm8 : m % 8 = 5 := by
    have h4 : 4 ^ (k + 2) = 4 * 4 ^ (k + 1) := by ring
    rw [hm, h4]
    exact mod_eight_add_dvd (rSeq_mod_eight hk)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (eight_dvd_pow_four_succ hk) 4) x)
  refine ⟨hm8, ?_⟩
  rcases Nat.eq_zero_or_pos x with rfl | hxpos
  · left
    have hmr : m = rSeq k := by simp [hm]
    have h3m : 3 * m + 1 = 2 ^ (2 * (k + 1)) * 1 := by
      rw [hmr, three_mul_rSeq_add_one, two_pow_two_mul, mul_one]
    have hS1 : Nat.collatzSyracuseStep m = 1 :=
      collatzSyracuseStep_eq_of_eq_two_pow_mul (by decide : Odd 1) h3m
    have hS2 : Nat.collatzSyracuseStep^[2] m = 1 := by
      rw [Function.iterate_succ_apply', Function.iterate_one, hS1, Nat.collatzSyracuseStep_one]
    exact ⟨hmr, hS1, hS2⟩
  · right
    have hm_ne : m ≠ rSeq k := by
      have hpos : 0 < 4 ^ (k + 2) := by positivity
      have hmul_pos : 0 < 4 ^ (k + 2) * x := Nat.mul_pos hpos hxpos
      omega
    have hm_odd : Odd m := (pos_and_odd_of_mod_eight_eq_five hm8).2
    have h3m : 3 * m + 1 = 2 ^ (2 * (k + 1)) * (1 + 12 * x) := by
      have hr := three_mul_rSeq_add_one k
      have h4 : 4 ^ (k + 2) = 4 * 4 ^ (k + 1) := by ring
      rw [hm, two_pow_two_mul]
      calc
        3 * (rSeq k + 4 ^ (k + 2) * x) + 1
            = (3 * rSeq k + 1) + 3 * 4 ^ (k + 2) * x := by ring
        _ = 4 ^ (k + 1) + 3 * (4 * 4 ^ (k + 1)) * x := by rw [hr, h4]
        _ = 4 ^ (k + 1) * (1 + 12 * x) := by ring
    have hS1 : Nat.collatzSyracuseStep m = 1 + 12 * x :=
      collatzSyracuseStep_eq_of_eq_two_pow_mul ⟨6 * x, by ring⟩ h3m
    have hS2_le : Nat.collatzSyracuseStep^[2] m ≤ 1 + 9 * x := by
      rw [Function.iterate_succ_apply', Function.iterate_one, hS1]
      exact collatzSyracuseStep_le_of_eq_two_pow_mul (e := 2) (k := 1 + 9 * x) (by ring)
    have hm_ge : 4 + 64 * x ≤ m := by
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have h4j : 1 ≤ 4 ^ j := Nat.one_le_pow j 4 (by omega)
      have hr := pow_four_le_rSeq (j + 1)
      have h4a : 4 ^ (j + 1) = 4 * 4 ^ j := by ring
      have h4b : 4 ^ (j + 1 + 2) = 64 * 4 ^ j := by ring
      rw [hm]
      nlinarith
    refine ⟨hm_ne, (hasSyracusePattern_perm321_iff m).mpr ⟨hm_odd, ?_, ?_⟩⟩
    · omega
    · omega

/-- For $k \ge 1$, every integer $m \equiv r_{k+1} + 2 \cdot 4^k \pmod{2 \cdot 4^{k+1}}$ satisfies
$m \equiv 5 \pmod 8$ and has Syracuse permutation pattern `(3, 1, 2)`. -/
theorem syracuse_lemma_3 {k m : ℕ} (hk : 1 ≤ k)
    (hmod : m ≡ rSeq (k + 1) + 2 * 4 ^ k [MOD 2 * 4 ^ (k + 1)]) :
    m % 8 = 5 ∧ HasSyracusePattern PatternPerm.perm312 m := by
  have hlt_mod : rSeq (k + 1) + 2 * 4 ^ k < 2 * 4 ^ (k + 1) := by
    have hr := three_mul_rSeq_add_one (k + 1)
    have h4a : 4 ^ (k + 2) = 16 * 4 ^ k := by ring
    have h4b : 4 ^ (k + 1) = 4 * 4 ^ k := by ring
    have hpos : 0 < 4 ^ k := by positivity
    omega
  obtain ⟨x, hm⟩ := eq_add_mul_of_modEq_lt hlt_mod hmod
  have hm8 : m % 8 = 5 := by
    rw [hm]
    exact mod_eight_add_dvd
      (mod_eight_add_dvd (rSeq_mod_eight (by omega : 1 ≤ k + 1)) (eight_dvd_two_mul_pow_four hk))
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (eight_dvd_pow_four_succ hk) 2) x)
  have hm_odd : Odd m := (pos_and_odd_of_mod_eight_eq_five hm8).2
  have h3m : 3 * m + 1 = 2 ^ (2 * k + 1) * (11 + 12 * x) := by
    have hr := three_mul_rSeq_add_one (k + 1)
    have h4a : 4 ^ (k + 1 + 1) = 16 * 4 ^ k := by ring
    have h4b : 4 ^ (k + 1) = 4 * 4 ^ k := by ring
    rw [hm, two_pow_two_mul_add_one]
    calc
      3 * (rSeq (k + 1) + 2 * 4 ^ k + 2 * 4 ^ (k + 1) * x) + 1
          = (3 * rSeq (k + 1) + 1) + 6 * 4 ^ k + 6 * 4 ^ (k + 1) * x := by ring
      _ = 16 * 4 ^ k + 6 * 4 ^ k + 6 * (4 * 4 ^ k) * x := by rw [hr, h4a, h4b]
      _ = 2 * 4 ^ k * (11 + 12 * x) := by ring
  have hS1 : Nat.collatzSyracuseStep m = 11 + 12 * x :=
    collatzSyracuseStep_eq_of_eq_two_pow_mul ⟨5 + 6 * x, by ring⟩ h3m
  have hS2 : Nat.collatzSyracuseStep^[2] m = 17 + 18 * x := by
    rw [Function.iterate_succ_apply', Function.iterate_one, hS1]
    exact collatzSyracuseStep_eq_of_eq_two_pow_mul (e := 1) ⟨8 + 9 * x, by ring⟩ (by ring)
  have hm_ge : 24 + 32 * x ≤ m := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have h4j : 1 ≤ 4 ^ j := Nat.one_le_pow j 4 (by omega)
    have hr := pow_four_le_rSeq (j + 1 + 1)
    have h4a : 4 ^ (j + 1) = 4 * 4 ^ j := by ring
    have h4b : 4 ^ (j + 1 + 1) = 16 * 4 ^ j := by ring
    rw [hm]
    nlinarith
  refine ⟨hm8, (hasSyracusePattern_perm312_iff m).mpr ⟨hm_odd, ?_, ?_⟩⟩
  · omega
  · omega

/-- For $k \ge 1$, every integer $m \equiv r_{k+1} + 4^{k+1} \pmod{4^{k+2}}$ satisfies
$m \equiv 5 \pmod 8$ and has Syracuse permutation pattern `(3, 1, 2)`. -/
theorem syracuse_lemma_4 {k m : ℕ} (hk : 1 ≤ k)
    (hmod : m ≡ rSeq (k + 1) + 4 ^ (k + 1) [MOD 4 ^ (k + 2)]) :
    m % 8 = 5 ∧ HasSyracusePattern PatternPerm.perm312 m := by
  have hlt_mod : rSeq (k + 1) + 4 ^ (k + 1) < 4 ^ (k + 2) := by
    have hr := three_mul_rSeq_add_one (k + 1)
    have h4 : 4 ^ (k + 2) = 4 * 4 ^ (k + 1) := by ring
    have hpos : 0 < 4 ^ (k + 1) := by positivity
    omega
  obtain ⟨x, hm⟩ := eq_add_mul_of_modEq_lt hlt_mod hmod
  have hm8 : m % 8 = 5 := by
    have h4 : 4 ^ (k + 2) = 4 * 4 ^ (k + 1) := by ring
    rw [hm, h4]
    exact mod_eight_add_dvd
      (mod_eight_add_dvd (rSeq_mod_eight (by omega : 1 ≤ k + 1)) (eight_dvd_pow_four_succ hk))
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (eight_dvd_pow_four_succ hk) 4) x)
  have hm_odd : Odd m := (pos_and_odd_of_mod_eight_eq_five hm8).2
  have h3m : 3 * m + 1 = 2 ^ (2 * (k + 1)) * (7 + 12 * x) := by
    have hr := three_mul_rSeq_add_one (k + 1)
    have h4 : 4 ^ (k + 2) = 4 * 4 ^ (k + 1) := by ring
    rw [hm, two_pow_two_mul]
    calc
      3 * (rSeq (k + 1) + 4 ^ (k + 1) + 4 ^ (k + 2) * x) + 1
          = (3 * rSeq (k + 1) + 1) + 3 * 4 ^ (k + 1) + 3 * 4 ^ (k + 2) * x := by ring
      _ = 4 * 4 ^ (k + 1) + 3 * 4 ^ (k + 1) + 3 * (4 * 4 ^ (k + 1)) * x := by rw [hr, h4]
      _ = 4 ^ (k + 1) * (7 + 12 * x) := by ring
  have hS1 : Nat.collatzSyracuseStep m = 7 + 12 * x :=
    collatzSyracuseStep_eq_of_eq_two_pow_mul ⟨3 + 6 * x, by ring⟩ h3m
  have hS2 : Nat.collatzSyracuseStep^[2] m = 11 + 18 * x := by
    rw [Function.iterate_succ_apply', Function.iterate_one, hS1]
    exact collatzSyracuseStep_eq_of_eq_two_pow_mul (e := 1) ⟨5 + 9 * x, by ring⟩ (by ring)
  have hm_ge : 32 + 64 * x ≤ m := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have h4j : 1 ≤ 4 ^ j := Nat.one_le_pow j 4 (by omega)
    have hr := pow_four_le_rSeq (j + 1 + 1)
    have h4a : 4 ^ (j + 1 + 1) = 16 * 4 ^ j := by ring
    have h4b : 4 ^ (j + 1 + 2) = 64 * 4 ^ j := by ring
    rw [hm]
    nlinarith
  refine ⟨hm8, (hasSyracusePattern_perm312_iff m).mpr ⟨hm_odd, ?_, ?_⟩⟩
  · omega
  · omega

/-! ### 3. Partition Relative Density Lemma (`Syracuse:lemma:densityW`) -/

private lemma countingFn_partition {W R₀ : Set ℕ} {t : ℕ} {R : Fin t → Set ℕ}
    (hpart : W = R₀ ∪ ⋃ i : Fin t, R i) (hdisj₀ : ∀ i : Fin t, Disjoint R₀ (R i))
    (hdisj : Pairwise fun i j ↦ Disjoint (R i) (R j)) (M : ℕ) :
    countingFn W M = countingFn R₀ M + ∑ i : Fin t, countingFn (R i) M := by
  have hdisj_U : Disjoint R₀ (⋃ i : Fin t, R i) := Set.disjoint_iUnion_right.mpr hdisj₀
  have hpd : ((Finset.univ : Finset (Fin t)) : Set (Fin t)).PairwiseDisjoint R :=
    fun i _ j _ hij ↦ hdisj hij
  have hU_eq : (⋃ i : Fin t, R i) = ⋃ i ∈ (Finset.univ : Finset (Fin t)), R i := by simp
  rw [hpart, countingFn_union_disjoint hdisj_U M, hU_eq, countingFn_biUnion_disjoint _ hpd M]

/-- Partition relative density lemma: if $W$ has positive relative density $\omega = \sum_{i}
\alpha_i$ ($\alpha_i > 0$) with respect to $X$, $W = R_0 \sqcup \bigsqcup_{i} R_i$ with
$d_X(R_0) = 0$, and every $R_i$ contains subsets of relative density $\alpha_i - \varepsilon$ for
all small $\varepsilon > 0$, then $d_X(R_j) = \alpha_j$ for all $j$. -/
theorem relativeDensity_partition_of_subsets {X W R₀ : Set ℕ} {t : ℕ} (ht : 0 < t)
    {R : Fin t → Set ℕ} {ω : ℝ} (hω : 0 < ω)
    (hW_dens : HasRelativeDensity W X ω)
    (hpart : W = R₀ ∪ ⋃ i : Fin t, R i)
    (hdisj₀ : ∀ i : Fin t, Disjoint R₀ (R i))
    (hdisj : Pairwise fun i j ↦ Disjoint (R i) (R j))
    {α : Fin t → ℝ} (hα_pos : ∀ i : Fin t, 0 < α i)
    (hα_sum : ∑ i : Fin t, α i = ω)
    (hR₀_dens : HasRelativeDensity R₀ X 0)
    (happrox : ∀ ε : ℝ, 0 < ε → (∀ i : Fin t, ε < α i) →
      ∀ i : Fin t, ∃ R_eps : Set ℕ, R_eps ⊆ R i ∧ HasRelativeDensity R_eps X (α i - ε)) :
    ∀ j : Fin t, HasRelativeDensity (R j) X (α j) := by
  intro j
  rw [hasRelativeDensity_def]
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hne : (Finset.univ : Finset (Fin t)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, ht⟩⟩
  let α_min : ℝ := (Finset.univ : Finset (Fin t)).inf' hne α
  have hα_min_pos : 0 < α_min := by
    dsimp only [α_min]
    rw [Finset.lt_inf'_iff]
    exact fun i _ ↦ hα_pos i
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  let ε : ℝ := min (δ / (2 * (t : ℝ))) (α_min / 2)
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  have hε_lt : ∀ i : Fin t, ε < α i := fun i ↦ by
    have h1 : ε ≤ α_min / 2 := min_le_right _ _
    have h2 : α_min ≤ α i := Finset.inf'_le α (Finset.mem_univ i)
    linarith
  choose R_eps hR_eps_sub hR_eps_dens using fun i ↦ happrox ε hε_pos hε_lt i
  let η : ℝ := δ / (4 * ((t : ℝ) + 1))
  have hη_pos : 0 < η := by positivity
  have hX_pos_ev : ∀ᶠ M in Filter.atTop, (0 : ℝ) < (countingFn X M : ℝ) := by
    rw [hasRelativeDensity_def, Metric.tendsto_atTop] at hW_dens
    obtain ⟨N, hN⟩ := hW_dens (ω / 2) (by positivity)
    refine Filter.eventually_atTop.mpr ⟨N, fun M hM ↦ ?_⟩
    have hdist := hN M hM
    rw [Real.dist_eq, abs_lt] at hdist
    have hdiv_pos : (0 : ℝ) < (countingFn W M : ℝ) / (countingFn X M : ℝ) := by linarith
    by_contra hle
    have hX0 : (countingFn X M : ℝ) = 0 := le_antisymm (not_lt.mp hle) (Nat.cast_nonneg _)
    rw [hX0, div_zero] at hdiv_pos
    linarith
  have hW_ev : ∀ᶠ M in Filter.atTop,
      |(countingFn W M : ℝ) / (countingFn X M : ℝ) - ω| < η := by
    rw [hasRelativeDensity_def, Metric.tendsto_atTop] at hW_dens
    obtain ⟨N, hN⟩ := hW_dens η hη_pos
    refine Filter.eventually_atTop.mpr ⟨N, fun M hM ↦ ?_⟩
    rw [← Real.dist_eq]
    exact hN M hM
  have hR0_ev : ∀ᶠ M in Filter.atTop,
      |(countingFn R₀ M : ℝ) / (countingFn X M : ℝ) - 0| < η := by
    rw [hasRelativeDensity_def, Metric.tendsto_atTop] at hR₀_dens
    obtain ⟨N, hN⟩ := hR₀_dens η hη_pos
    refine Filter.eventually_atTop.mpr ⟨N, fun M hM ↦ ?_⟩
    rw [← Real.dist_eq]
    exact hN M hM
  have hRe_ev : ∀ᶠ M in Filter.atTop, ∀ i : Fin t,
      |(countingFn (R_eps i) M : ℝ) / (countingFn X M : ℝ) - (α i - ε)| < η := by
    refine Filter.eventually_all.mpr fun i ↦ ?_
    have hi := hR_eps_dens i
    rw [hasRelativeDensity_def, Metric.tendsto_atTop] at hi
    obtain ⟨N, hN⟩ := hi η hη_pos
    refine Filter.eventually_atTop.mpr ⟨N, fun M hM ↦ ?_⟩
    rw [← Real.dist_eq]
    exact hN M hM
  have hcomb : ∀ᶠ M in Filter.atTop,
      dist ((countingFn (R j) M : ℝ) / (countingFn X M : ℝ)) (α j) < δ := by
    filter_upwards [hX_pos_ev, hW_ev, hR0_ev, hRe_ev] with M hX hW hR0 hRe
    have hpartM := countingFn_partition hpart hdisj₀ hdisj M
    have hsplit : ∑ i : Fin t, countingFn (R i) M =
        countingFn (R j) M + ∑ i ∈ Finset.univ.erase j, countingFn (R i) M :=
      (Finset.add_sum_erase Finset.univ (fun i ↦ countingFn (R i) M) (Finset.mem_univ j)).symm
    have hsub_sum : ∑ i ∈ Finset.univ.erase j, countingFn (R_eps i) M ≤
        ∑ i ∈ Finset.univ.erase j, countingFn (R i) M :=
      Finset.sum_le_sum fun i _ ↦ countingFn_mono (hR_eps_sub i) M
    have hRj_ub_nat : countingFn R₀ M + countingFn (R j) M +
        ∑ i ∈ Finset.univ.erase j, countingFn (R_eps i) M ≤ countingFn W M := by
      omega
    have hRj_ub_real : (countingFn (R j) M : ℝ) ≤ (countingFn W M : ℝ) - (countingFn R₀ M : ℝ) -
        ∑ i ∈ Finset.univ.erase j, (countingFn (R_eps i) M : ℝ) := by
      have hcast : (countingFn R₀ M : ℝ) + (countingFn (R j) M : ℝ) +
          ∑ i ∈ Finset.univ.erase j, (countingFn (R_eps i) M : ℝ) ≤ (countingFn W M : ℝ) := by
        exact_mod_cast hRj_ub_nat
      linarith
    have hRj_lb_real : (countingFn (R_eps j) M : ℝ) ≤ (countingFn (R j) M : ℝ) := by
      exact_mod_cast countingFn_mono (hR_eps_sub j) M
    have hq_lb : (countingFn (R_eps j) M : ℝ) / (countingFn X M : ℝ) ≤
        (countingFn (R j) M : ℝ) / (countingFn X M : ℝ) :=
      div_le_div_of_nonneg_right hRj_lb_real hX.le
    have hq_ub : (countingFn (R j) M : ℝ) / (countingFn X M : ℝ) ≤
        (countingFn W M : ℝ) / (countingFn X M : ℝ) -
          (countingFn R₀ M : ℝ) / (countingFn X M : ℝ) -
          ∑ i ∈ Finset.univ.erase j,
            (countingFn (R_eps i) M : ℝ) / (countingFn X M : ℝ) := by
      have hdiv := div_le_div_of_nonneg_right hRj_ub_real hX.le
      simpa only [div_eq_mul_inv, sub_mul, Finset.sum_mul] using hdiv
    have hW_lt : (countingFn W M : ℝ) / (countingFn X M : ℝ) < ω + η := by
      have := (abs_lt.mp hW).2
      linarith
    have hR0_gt : -η < (countingFn R₀ M : ℝ) / (countingFn X M : ℝ) := by
      have := (abs_lt.mp hR0).1
      linarith
    have hRe_j : α j - ε - η < (countingFn (R_eps j) M : ℝ) / (countingFn X M : ℝ) := by
      have := (abs_lt.mp (hRe j)).1
      linarith
    have hsum_ge : ∑ i ∈ Finset.univ.erase j, (α i - ε - η) ≤
        ∑ i ∈ Finset.univ.erase j,
          (countingFn (R_eps i) M : ℝ) / (countingFn X M : ℝ) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have := (abs_lt.mp (hRe i)).1
      linarith
    have hcard : (Finset.univ.erase j : Finset (Fin t)).card = t - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
    have hsum_eval : ∑ i ∈ Finset.univ.erase j, (α i - ε - η) =
        (ω - α j) - ((t - 1 : ℕ) : ℝ) * ε - ((t - 1 : ℕ) : ℝ) * η := by
      have hα_split : α j + ∑ i ∈ Finset.univ.erase j, α i = ω := by
        rw [Finset.add_sum_erase Finset.univ α (Finset.mem_univ j), hα_sum]
      simp only [Finset.sum_sub_distrib, Finset.sum_const, hcard, nsmul_eq_mul]
      linarith
    have hε_bound1 : ε ≤ δ / 2 := by
      have h1 : ε ≤ δ / (2 * (t : ℝ)) := min_le_left _ _
      have h2 : δ / (2 * (t : ℝ)) ≤ δ / 2 := by
        have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
        exact div_le_div_of_nonneg_left hδ.le (by positivity) (by linarith)
      exact h1.trans h2
    have hε_bound2 : ((t - 1 : ℕ) : ℝ) * ε ≤ δ / 2 := by
      have h1 : ε ≤ δ / (2 * (t : ℝ)) := min_le_left _ _
      have hle : ((t - 1 : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast Nat.sub_le t 1
      calc
        ((t - 1 : ℕ) : ℝ) * ε ≤ (t : ℝ) * ε :=
          mul_le_mul_of_nonneg_right hle hε_pos.le
        _ ≤ (t : ℝ) * (δ / (2 * (t : ℝ))) := mul_le_mul_of_nonneg_left h1 ht_pos.le
        _ = δ / 2 := by field_simp
    have hη_bound1 : η < δ / 4 := by
      have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
      have hden : (4 : ℝ) < 4 * ((t : ℝ) + 1) := by linarith
      dsimp only [η]
      exact div_lt_div_of_pos_left hδ (by positivity) hden
    have hη_bound2 : (((t - 1 : ℕ) : ℝ) + 2) * η = δ / 4 := by
      have ht_sub : ((t - 1 : ℕ) : ℝ) + 2 = (t : ℝ) + 1 := by
        have hnat : t - 1 + 2 = t + 1 := by omega
        exact_mod_cast hnat
      rw [ht_sub]
      dsimp only [η]
      field_simp
    have hlow : α j - δ < (countingFn (R j) M : ℝ) / (countingFn X M : ℝ) := by linarith
    have hhigh : (countingFn (R j) M : ℝ) / (countingFn X M : ℝ) < α j + δ := by linarith
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  exact Filter.eventually_atTop.mp hcomb

end Papers.arxiv_2308_00644
