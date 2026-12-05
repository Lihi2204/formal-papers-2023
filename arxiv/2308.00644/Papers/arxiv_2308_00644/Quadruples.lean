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

public import Papers.arxiv_2308_00644.PairsAndNonFive

/-!
# Quadruple Permutation Patterns and Impossible Patterns for All $n \ge 4$

Formalizes Section 5 and the non-occurrence propagation from Section 1 of Melvyn B. Nathanson,
*Permutation Patterns of the Iterated Syracuse Function* (`arXiv:2308.00644`, Integers 24A (2024),
#A14, pp. 1–24):

1. Exact modular characterizations of triples `(1, 2, 3)` (`7 mod 8`), `(1, 3, 2)` (`11 mod 16`),
   and `(2, 1, 3)` (`9 mod 16`), via the contraction bound $S(m) < m$ and $S^2(m) < m$ for
   $m \equiv 5 \pmod 8$.
2. Classification, exact modular characterizations, non-occurrence of `(1, 3, 4, 2)`, and
   permutation densities (`1/8, 1/16, 1/16, 0`) for quadruples extending `(1, 2, 3)`.
3. Classification, exact modular characterizations, non-occurrence of `(1, 4, 2, 3)` and
   `(1, 4, 3, 2)`, and permutation densities (`1/16, 1/16, 0, 0`) for quadruples extending
   `(1, 3, 2)`.
4. Classification, exact modular characterizations, non-occurrence of `(2, 1, 4, 3)`, and
   permutation densities (`1/16, 1/32, 1/32, 0`) for quadruples extending `(2, 1, 3)`.
5. Existence of impossible permutation patterns of zero density for every length $n \ge 4$.

Every declaration lives inside `namespace Papers.arxiv_2308_00644` and is proved under standard
Lean axioms.

## Main declarations

- `step_and_step_two_lt_of_mod_eight_eq_five`, `hasSyracusePattern_perm123_iff_mod_eight_eq_seven`,
  `hasSyracusePattern_perm132_iff_mod_sixteen_eq_eleven`,
  `hasSyracusePattern_perm213_iff_mod_sixteen_eq_nine`.
- `not_hasSyracusePattern_perm1342`, `syracusePatternSet_perm1234_eq`..`perm1342_eq`,
  `theorem_quad_123`.
- `not_hasSyracusePattern_perm1423`, `not_hasSyracusePattern_perm1432`,
  `syracusePatternSet_perm1324_eq`..`perm1432_eq`, `theorem_quad_132`.
- `not_hasSyracusePattern_perm2143`, `syracusePatternSet_perm2134_eq`..`perm2143_eq`,
  `theorem_quad_213`, `exists_impossible_syracusePattern`.

## Source correspondence

- `main.tex`:
  - Section 1 (lines 343–346): `exists_impossible_syracusePattern`.
  - Section 5 (`\label{Syracuse:theorem:quad-123}`, `quad-132`, `quad-213`): `theorem_quad_123`,
    `theorem_quad_132`, `theorem_quad_213`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_00644

open Filter
open scoped Topology

/-! ### 1. Triple Characterizations via Contraction on $5 \pmod 8$ -/

private lemma collatzSyracuseStep_le_half {n : ℕ} (hn : Odd n) :
    2 * Nat.collatzSyracuseStep n ≤ 3 * n + 1 := by
  have he := Nat.one_le_multiplicity_two_three_mul_add_one hn
  have hmul := Nat.two_pow_mul_collatzSyracuseStep n
  have hpow : 2 ≤ 2 ^ multiplicity 2 (3 * n + 1) := by
    simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) he
  nlinarith

private lemma iterate_two_le_half {m : ℕ} :
    2 * Nat.collatzSyracuseStep^[2] m ≤ 3 * Nat.collatzSyracuseStep m + 1 :=
  collatzSyracuseStep_le_half (Nat.odd_collatzSyracuseStep m)

/-- For every $m \equiv 5 \pmod 8$, both $S(m) < m$ and $S^2(m) < m$. -/
theorem step_and_step_two_lt_of_mod_eight_eq_five {m : ℕ} (hm : m % 8 = 5) :
    Nat.collatzSyracuseStep m < m ∧ Nat.collatzSyracuseStep^[2] m < m := by
  rcases Nat.even_or_odd (m / 8) with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hm_eq : m = 5 + 16 * k := by omega
    have hs1 : Nat.collatzSyracuseStep m ≤ 1 + 3 * k :=
      collatzSyracuseStep_le_of_eq_two_pow_mul (e := 4) (by omega)
    have hs2 := iterate_two_le_half (m := m)
    omega
  · have hm_eq : m = 13 + 16 * k := by omega
    have hs1 : Nat.collatzSyracuseStep m = 5 + 6 * k :=
      collatzSyracuseStep_eq_of_eq_two_pow_mul (e := 3) ⟨2 + 3 * k, by ring⟩ (by omega)
    have hs2 := iterate_two_le_half (m := m)
    omega

private lemma mod_of_hasSyracusePattern_inter_not_five {σ : PatternPerm} {P : ℕ → Prop}
    (heq : syracusePatternSet σ ∩ {m : ℕ | m % 8 ≠ 5} = {m : ℕ | Odd m ∧ P m})
    {m : ℕ} (hm : HasSyracusePattern σ m) (hnot : m % 8 ≠ 5) : P m := by
  have hmem : m ∈ syracusePatternSet σ ∩ {m : ℕ | m % 8 ≠ 5} :=
    ⟨(mem_syracusePatternSet σ m).mpr hm, hnot⟩
  rw [heq] at hmem
  exact hmem.2

private lemma mod_eight_ne_five_of_lt_step_two {m : ℕ}
    (h : m < Nat.collatzSyracuseStep^[2] m) : m % 8 ≠ 5 := fun h5 ↦ by
  have := (step_and_step_two_lt_of_mod_eight_eq_five h5).2
  omega

/-- Exact modular characterization of triple pattern `(1, 2, 3)`: $m \equiv 7 \pmod 8$. -/
theorem hasSyracusePattern_perm123_iff_mod_eight_eq_seven {m : ℕ} :
    HasSyracusePattern PatternPerm.perm123 m ↔ m % 8 = 7 := by
  refine ⟨fun hm ↦ ?_, hasSyracusePattern_perm123_of_mod_eight_eq_seven⟩
  rcases (hasSyracusePattern_perm123_iff m).mp hm with ⟨_, h1, h2⟩
  exact mod_of_hasSyracusePattern_inter_not_five syracusePatternSet_perm123_inter_not_five_eq
    hm (mod_eight_ne_five_of_lt_step_two (h1.trans h2))

/-- Exact modular characterization of triple pattern `(1, 3, 2)`: $m \equiv 11 \pmod{16}$. -/
theorem hasSyracusePattern_perm132_iff_mod_sixteen_eq_eleven {m : ℕ} :
    HasSyracusePattern PatternPerm.perm132 m ↔ m % 16 = 11 := by
  refine ⟨fun hm ↦ ?_, hasSyracusePattern_perm132_of_mod_sixteen_eq_eleven⟩
  rcases (hasSyracusePattern_perm132_iff m).mp hm with ⟨_, h1, _⟩
  exact mod_of_hasSyracusePattern_inter_not_five syracusePatternSet_perm132_inter_not_five_eq
    hm (mod_eight_ne_five_of_lt_step_two h1)

/-- Exact modular characterization of triple pattern `(2, 1, 3)`: $m \equiv 9 \pmod{16}$. -/
theorem hasSyracusePattern_perm213_iff_mod_sixteen_eq_nine {m : ℕ} :
    HasSyracusePattern PatternPerm.perm213 m ↔ m % 16 = 9 := by
  refine ⟨fun hm ↦ ?_, hasSyracusePattern_perm213_of_mod_sixteen_eq_nine⟩
  rcases (hasSyracusePattern_perm213_iff m).mp hm with ⟨_, _, h2⟩
  exact mod_of_hasSyracusePattern_inter_not_five syracusePatternSet_perm213_inter_not_five_eq
    hm (mod_eight_ne_five_of_lt_step_two h2)

/-! ### 2. Shared Congruence, Pattern, Candidate, and Density Helpers -/

private lemma iterate_three_eq_of_eq_two_pow_mul {m e k : ℕ} (hk : Odd k)
    (h : 3 * Nat.collatzSyracuseStep^[2] m + 1 = 2 ^ e * k) :
    Nat.collatzSyracuseStep^[3] m = k := by
  rw [Function.iterate_succ_apply']
  exact collatzSyracuseStep_eq_of_eq_two_pow_mul hk h

private lemma iterate_three_le_of_eq_two_pow_mul {m e k : ℕ}
    (h : 3 * Nat.collatzSyracuseStep^[2] m + 1 = 2 ^ e * k) :
    Nat.collatzSyracuseStep^[3] m ≤ k := by
  rw [Function.iterate_succ_apply']
  exact collatzSyracuseStep_le_of_eq_two_pow_mul h

private lemma steps_of_mod_eight_eq_seven {m x : ℕ} (hm : m = 7 + 8 * x) :
    Nat.collatzSyracuseStep m = 11 + 12 * x ∧
      Nat.collatzSyracuseStep^[2] m = 17 + 18 * x :=
  hm ▸ ⟨collatzSyracuseStep_of_mod_eight_eq_seven x, iterate_two_of_mod_eight_eq_seven x⟩

private lemma steps_of_mod_sixteen_eq_eleven {m x : ℕ} (hm : m = 11 + 16 * x) :
    Nat.collatzSyracuseStep m = 17 + 24 * x ∧
      Nat.collatzSyracuseStep^[2] m = 13 + 18 * x :=
  hm ▸ ⟨collatzSyracuseStep_of_mod_sixteen_eq_eleven x, iterate_two_of_mod_sixteen_eq_eleven x⟩

private lemma steps_of_mod_sixteen_eq_nine {m x : ℕ} (hm : m = 9 + 16 * x) :
    Nat.collatzSyracuseStep m = 7 + 12 * x ∧
      Nat.collatzSyracuseStep^[2] m = 11 + 18 * x :=
  hm ▸ ⟨collatzSyracuseStep_of_mod_sixteen_eq_nine x, iterate_two_of_mod_sixteen_eq_nine x⟩

private lemma syracusePatternSet_eq_of_iff {σ : PatternPerm} {P : ℕ → Prop}
    (hfwd : ∀ {m}, HasSyracusePattern σ m → P m)
    (hbwd : ∀ {m}, P m → HasSyracusePattern σ m) :
    syracusePatternSet σ = {m : ℕ | Odd m ∧ P m} := by
  ext m
  simp only [mem_syracusePatternSet, Set.mem_ofPred_eq]
  refine ⟨fun hm ↦ ⟨?_, hfwd hm⟩, fun ⟨_, hp⟩ ↦ hbwd hp⟩
  rw [hasSyracusePattern_def] at hm
  exact hm.1

private lemma syracusePatternSet_eq_empty_of_forall_not {σ : PatternPerm}
    (h : ∀ m : ℕ, ¬ HasSyracusePattern σ m) : syracusePatternSet σ = ∅ := by
  ext m
  simp only [mem_syracusePatternSet, Set.mem_empty_iff_false, iff_false]
  exact h m

private lemma hasPermDensity_of_set_eq_mod {σ : PatternPerm} {q r : ℕ}
    (heq : syracusePatternSet σ = {m : ℕ | Odd m ∧ m % q = r})
    (hq : q ≠ 0) (hq2 : 2 ∣ q) (hr : Odd r) (hqr : r < q)
    {d : ℝ} (hd : (2 : ℝ) / (q : ℝ) = d) : HasPermDensity σ d := by
  rw [hasPermDensity_iff_hasRelativeDensity, heq, ← hd]
  simpa [Nat.mod_eq_of_lt hqr] using hasRelativeDensity_mod_omega hq hq2 hr

private lemma hasPermDensity_zero_of_forall_not {σ : PatternPerm}
    (h : ∀ m : ℕ, ¬ HasSyracusePattern σ m) : HasPermDensity σ 0 := by
  rw [hasPermDensity_def]
  have hzero : (fun M : ℕ ↦ (gamma σ M : ℝ) / ((M : ℝ) / 2)) = fun _ ↦ 0 := by
    ext M
    have hcard : gamma σ M = 0 := by
      classical
      rw [gamma_def, countingFn_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro m _ hm
      exact h m ((mem_syracusePatternSet σ m).mp hm)
    simp [hcard]
  rw [hzero]
  exact tendsto_const_nhds

private lemma inj_of_hasSyracusePattern_four {σ : PatternPerm} (hsz : σ.size = 4) {m : ℕ}
    (hm : HasSyracusePattern σ m) : Function.Injective (syracuseTuple 4 m) := by
  rw [hasSyracusePattern_def] at hm
  rcases hm with ⟨_, hinj, _⟩
  intro i j hij
  have hij' : syracuseTuple σ.size m (i.cast hsz.symm) =
      syracuseTuple σ.size m (j.cast hsz.symm) := by
    simpa using hij
  exact Fin.ext (by simpa using congrArg Fin.val (hinj hij'))

private lemma syracuseTuple_four_step3_ne {m : ℕ}
    (hinj : Function.Injective (syracuseTuple 4 m)) :
    Nat.collatzSyracuseStep^[3] m ≠ m ∧
      Nat.collatzSyracuseStep^[3] m ≠ Nat.collatzSyracuseStep m ∧
      Nat.collatzSyracuseStep^[3] m ≠ Nat.collatzSyracuseStep^[2] m :=
  ⟨fun h ↦ by
    have := hinj (show syracuseTuple 4 m 3 = syracuseTuple 4 m 0 by simpa using h)
    simp at this,
   fun h ↦ by
    have := hinj (show syracuseTuple 4 m 3 = syracuseTuple 4 m 1 by simpa using h)
    simp at this,
   fun h ↦ by
    have := hinj (show syracuseTuple 4 m 3 = syracuseTuple 4 m 2 by simpa using h)
    simp at this⟩

private lemma insert_fourth_lt {u v w z : ℕ} (huv : u < v) (hvw : v < w)
    (hzu : z ≠ u) (hzv : z ≠ v) (hzw : z ≠ w) :
    (u < v ∧ v < w ∧ w < z) ∨ (u < v ∧ v < z ∧ z < w) ∨
      (u < z ∧ z < v ∧ v < w) ∨ (z < u ∧ u < v ∧ v < w) := by
  omega

private lemma ofTuple_mem_four_of_patterns {σ₁ σ₂ σ₃ σ₄ : PatternPerm}
    (h1 : σ₁.size = 4) (h2 : σ₂.size = 4) (h3 : σ₃.size = 4) (h4 : σ₄.size = 4)
    {m : ℕ} (hinj : Function.Injective (syracuseTuple 4 m))
    (hdisj : HasSyracusePattern σ₁ m ∨ HasSyracusePattern σ₂ m ∨
      HasSyracusePattern σ₃ m ∨ HasSyracusePattern σ₄ m) :
    PatternPerm.ofTuple (by decide) (syracuseTuple 4 m) hinj ∈
      ({σ₁, σ₂, σ₃, σ₄} : Finset PatternPerm) := by
  have hof : ∀ {σ : PatternPerm}, σ.size = 4 → HasSyracusePattern σ m →
      PatternPerm.ofTuple (by decide) (syracuseTuple 4 m) hinj = σ := by
    intro σ hσ hm
    rw [hasSyracusePattern_iff_isOrderIsomorphic] at hm
    symm
    refine PatternPerm.ofTuple_eq_of_isOrderIsomorphic (by decide) hinj hσ fun i j ↦ ?_
    simpa using (hm.2.2 (i.cast hσ.symm) (j.cast hσ.symm)).symm
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases hdisj with h | h | h | h
  · exact Or.inl (hof h1 h)
  · exact Or.inr (Or.inl (hof h2 h))
  · exact Or.inr (Or.inr (Or.inl (hof h3 h)))
  · exact Or.inr (Or.inr (Or.inr (hof h4 h)))

/-! ### 3. Quadruples Extending $(1, 2, 3)$ -/

/-- If $m \equiv 15 \pmod{16}$, then $(m, S(m), S^2(m), S^3(m))$ has pattern `(1, 2, 3, 4)`. -/
theorem hasSyracusePattern_perm1234_of_mod_sixteen_eq_fifteen {m : ℕ} (hm : m % 16 = 15) :
    HasSyracusePattern perm1234 m := by
  obtain ⟨hs1, hs2⟩ := steps_of_mod_eight_eq_seven (show m = 7 + 8 * (2 * (m / 16) + 1) by omega)
  have hs3 := iterate_three_eq_of_eq_two_pow_mul (e := 1) ⟨26 + 27 * (m / 16), by ring⟩
    (by omega : 3 * Nat.collatzSyracuseStep^[2] m + 1 = 2 ^ 1 * (53 + 54 * (m / 16)))
  exact (hasSyracusePattern_perm1234_iff m).mpr
    ⟨Nat.odd_iff.mpr (by omega), by omega, by omega, by omega⟩

/-- If $m \equiv 7 \pmod{32}$, then $(m, S(m), S^2(m), S^3(m))$ has pattern `(1, 2, 4, 3)`. -/
theorem hasSyracusePattern_perm1243_of_mod_thirtytwo_eq_seven {m : ℕ} (hm : m % 32 = 7) :
    HasSyracusePattern perm1243 m := by
  obtain ⟨hs1, hs2⟩ := steps_of_mod_eight_eq_seven (show m = 7 + 8 * (4 * (m / 32)) by omega)
  have hs3 := iterate_three_eq_of_eq_two_pow_mul (e := 2) ⟨6 + 27 * (m / 32), by ring⟩
    (by omega : 3 * Nat.collatzSyracuseStep^[2] m + 1 = 2 ^ 2 * (13 + 54 * (m / 32)))
  exact (hasSyracusePattern_perm1243_iff m).mpr
    ⟨Nat.odd_iff.mpr (by omega), by omega, by omega, by omega⟩

/-- If $m \equiv 23 \pmod{32}$, then $(m, S(m), S^2(m), S^3(m))$ has pattern `(2, 3, 4, 1)`. -/
theorem hasSyracusePattern_perm2341_of_mod_thirtytwo_eq_twentythree {m : ℕ} (hm : m % 32 = 23) :
    HasSyracusePattern perm2341 m := by
  obtain ⟨hs1, hs2⟩ := steps_of_mod_eight_eq_seven (show m = 7 + 8 * (2 + 4 * (m / 32)) by omega)
  have hs3 := iterate_three_le_of_eq_two_pow_mul (e := 3)
    (by omega : 3 * Nat.collatzSyracuseStep^[2] m + 1 = 2 ^ 3 * (20 + 27 * (m / 32)))
  exact (hasSyracusePattern_perm2341_iff m).mpr
    ⟨Nat.odd_iff.mpr (by omega), by omega, by omega, by omega⟩

private lemma quad123_mod_of_has {m : ℕ} (hm : HasSyracusePattern PatternPerm.perm123 m) :
    (m % 16 = 15 ∧ Nat.collatzSyracuseStep^[2] m < Nat.collatzSyracuseStep^[3] m) ∨
    (m % 32 = 7 ∧ Nat.collatzSyracuseStep m < Nat.collatzSyracuseStep^[3] m ∧
      Nat.collatzSyracuseStep^[3] m < Nat.collatzSyracuseStep^[2] m) ∨
    (m % 32 = 23 ∧ Nat.collatzSyracuseStep^[3] m < m) := by
  have h7 := hasSyracusePattern_perm123_iff_mod_eight_eq_seven.mp hm
  rcases (by omega : m % 16 = 15 ∨ m % 32 = 7 ∨ m % 32 = 23) with h | h | h
  · have := (hasSyracusePattern_perm1234_iff m).mp
      (hasSyracusePattern_perm1234_of_mod_sixteen_eq_fifteen h)
    exact Or.inl ⟨h, this.2.2.2⟩
  · have := (hasSyracusePattern_perm1243_iff m).mp
      (hasSyracusePattern_perm1243_of_mod_thirtytwo_eq_seven h)
    exact Or.inr (Or.inl ⟨h, this.2.2.1, this.2.2.2⟩)
  · have := (hasSyracusePattern_perm2341_iff m).mp
      (hasSyracusePattern_perm2341_of_mod_thirtytwo_eq_twentythree h)
    exact Or.inr (Or.inr ⟨h, this.2.1⟩)

/-- Pattern `(1, 3, 4, 2)` never occurs for any natural number `m`. -/
theorem not_hasSyracusePattern_perm1342 (m : ℕ) : ¬ HasSyracusePattern perm1342 m := by
  intro hm
  rcases (hasSyracusePattern_perm1342_iff m).mp hm with ⟨ho, h1, h2, h3⟩
  rcases quad123_mod_of_has ((hasSyracusePattern_perm123_iff m).mpr ⟨ho, h1.trans h2, h3⟩) with
    ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega

/-- Exact set characterization for quadruple pattern `(1, 2, 3, 4)`. -/
theorem syracusePatternSet_perm1234_eq :
    syracusePatternSet perm1234 = {m : ℕ | Odd m ∧ m % 16 = 15} :=
  syracusePatternSet_eq_of_iff (fun hm ↦ by
    rcases (hasSyracusePattern_perm1234_iff _).mp hm with ⟨ho, h1, h2, h3⟩
    rcases quad123_mod_of_has ((hasSyracusePattern_perm123_iff _).mpr ⟨ho, h1, h2⟩) with
      ⟨h, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> first | exact h | omega)
    hasSyracusePattern_perm1234_of_mod_sixteen_eq_fifteen

/-- Exact set characterization for quadruple pattern `(1, 2, 4, 3)`. -/
theorem syracusePatternSet_perm1243_eq :
    syracusePatternSet perm1243 = {m : ℕ | Odd m ∧ m % 32 = 7} :=
  syracusePatternSet_eq_of_iff (fun hm ↦ by
    rcases (hasSyracusePattern_perm1243_iff _).mp hm with ⟨ho, h1, h2, h3⟩
    rcases quad123_mod_of_has ((hasSyracusePattern_perm123_iff _).mpr ⟨ho, h1, h2.trans h3⟩) with
      ⟨_, _⟩ | ⟨h, _⟩ | ⟨_, _⟩ <;> first | exact h | omega)
    hasSyracusePattern_perm1243_of_mod_thirtytwo_eq_seven

/-- Exact set characterization for quadruple pattern `(2, 3, 4, 1)`. -/
theorem syracusePatternSet_perm2341_eq :
    syracusePatternSet perm2341 = {m : ℕ | Odd m ∧ m % 32 = 23} :=
  syracusePatternSet_eq_of_iff (fun hm ↦ by
    rcases (hasSyracusePattern_perm2341_iff _).mp hm with ⟨ho, h1, h2, h3⟩
    rcases quad123_mod_of_has ((hasSyracusePattern_perm123_iff _).mpr ⟨ho, h2, h3⟩) with
      ⟨_, _⟩ | ⟨_, _⟩ | ⟨h, _⟩ <;> first | exact h | omega)
    hasSyracusePattern_perm2341_of_mod_thirtytwo_eq_twentythree

/-- Exact set characterization for quadruple pattern `(1, 3, 4, 2)`: empty set. -/
theorem syracusePatternSet_perm1342_eq : syracusePatternSet perm1342 = ∅ :=
  syracusePatternSet_eq_empty_of_forall_not not_hasSyracusePattern_perm1342

private lemma quad123_candidates_iff (m : ℕ) :
    (HasSyracusePattern perm1234 m ∨ HasSyracusePattern perm1243 m ∨
      HasSyracusePattern perm2341 m ∨ HasSyracusePattern perm1342 m) ↔
      HasSyracusePattern PatternPerm.perm123 m ∧ Function.Injective (syracuseTuple 4 m) := by
  constructor
  · rintro (hm | hm | hm | hm)
    · have hinj := inj_of_hasSyracusePattern_four size_perm1234 hm
      rcases (hasSyracusePattern_perm1234_iff m).mp hm with ⟨ho, h1, h2, _⟩
      exact ⟨(hasSyracusePattern_perm123_iff m).mpr ⟨ho, h1, h2⟩, hinj⟩
    · have hinj := inj_of_hasSyracusePattern_four size_perm1243 hm
      rcases (hasSyracusePattern_perm1243_iff m).mp hm with ⟨ho, h1, h2, h3⟩
      exact ⟨(hasSyracusePattern_perm123_iff m).mpr ⟨ho, h1, h2.trans h3⟩, hinj⟩
    · have hinj := inj_of_hasSyracusePattern_four size_perm2341 hm
      rcases (hasSyracusePattern_perm2341_iff m).mp hm with ⟨ho, _, h2, h3⟩
      exact ⟨(hasSyracusePattern_perm123_iff m).mpr ⟨ho, h2, h3⟩, hinj⟩
    · exact absurd hm (not_hasSyracusePattern_perm1342 m)
  · rintro ⟨hm, hinj⟩
    rcases (hasSyracusePattern_perm123_iff m).mp hm with ⟨ho, h01, h12⟩
    obtain ⟨h30, h31, h32⟩ := syracuseTuple_four_step3_ne hinj
    rcases insert_fourth_lt h01 h12 h30 h31 h32 with h | h | h | h
    · exact Or.inl ((hasSyracusePattern_perm1234_iff m).mpr ⟨ho, h⟩)
    · exact Or.inr (Or.inl ((hasSyracusePattern_perm1243_iff m).mpr ⟨ho, h⟩))
    · exact Or.inr (Or.inr (Or.inr ((hasSyracusePattern_perm1342_iff m).mpr ⟨ho, h⟩)))
    · exact Or.inr (Or.inr (Or.inl ((hasSyracusePattern_perm2341_iff m).mpr ⟨ho, h⟩)))

/-- Classification of quadruple permutation patterns extending `(1, 2, 3)`: exhaustiveness of
`(1, 2, 3, 4)`, `(1, 2, 4, 3)`, and `(2, 3, 4, 1)`, equivalence with the four candidate patterns,
densities `1/8, 1/16, 1/16, 0`, and non-occurrence of `(1, 3, 4, 2)`. -/
theorem theorem_quad_123 :
    (∀ m : ℕ, HasSyracusePattern PatternPerm.perm123 m →
      HasSyracusePattern perm1234 m ∨ HasSyracusePattern perm1243 m ∨
        HasSyracusePattern perm2341 m) ∧
    (∀ m : ℕ, (HasSyracusePattern perm1234 m ∨ HasSyracusePattern perm1243 m ∨
        HasSyracusePattern perm2341 m ∨ HasSyracusePattern perm1342 m) ↔
      (HasSyracusePattern PatternPerm.perm123 m ∧ Function.Injective (syracuseTuple 4 m))) ∧
    (∀ (m : ℕ) (hinj : Function.Injective (syracuseTuple 4 m)),
      HasSyracusePattern PatternPerm.perm123 m →
      PatternPerm.ofTuple (by decide) (syracuseTuple 4 m) hinj ∈
        ({perm1234, perm1243, perm2341, perm1342} : Finset PatternPerm)) ∧
    HasPermDensity perm1234 (1 / 8) ∧
    HasPermDensity perm1243 (1 / 16) ∧
    HasPermDensity perm2341 (1 / 16) ∧
    HasPermDensity perm1342 0 ∧
    (∀ m : ℕ, ¬ HasSyracusePattern perm1342 m) := by
  refine ⟨?_, quad123_candidates_iff, ?_, ?_, ?_, ?_, ?_, not_hasSyracusePattern_perm1342⟩
  · intro m hm
    rcases quad123_mod_of_has hm with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inl (hasSyracusePattern_perm1234_of_mod_sixteen_eq_fifteen h)
    · exact Or.inr (Or.inl (hasSyracusePattern_perm1243_of_mod_thirtytwo_eq_seven h))
    · exact Or.inr (Or.inr (hasSyracusePattern_perm2341_of_mod_thirtytwo_eq_twentythree h))
  · intro m hinj hm
    exact ofTuple_mem_four_of_patterns size_perm1234 size_perm1243 size_perm2341 size_perm1342
      hinj ((quad123_candidates_iff m).mpr ⟨hm, hinj⟩)
  · exact hasPermDensity_of_set_eq_mod syracusePatternSet_perm1234_eq
      (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact hasPermDensity_of_set_eq_mod syracusePatternSet_perm1243_eq
      (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact hasPermDensity_of_set_eq_mod syracusePatternSet_perm2341_eq
      (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact hasPermDensity_zero_of_forall_not not_hasSyracusePattern_perm1342

/-! ### 4. Quadruples Extending $(1, 3, 2)$ -/

/-- If $m \equiv 27 \pmod{32}$, then $(m, S(m), S^2(m), S^3(m))$ has pattern `(1, 3, 2, 4)`. -/
theorem hasSyracusePattern_perm1324_of_mod_thirtytwo_eq_twentyseven {m : ℕ} (hm : m % 32 = 27) :
    HasSyracusePattern perm1324 m := by
  obtain ⟨hs1, hs2⟩ :=
    steps_of_mod_sixteen_eq_eleven (show m = 11 + 16 * (2 * (m / 32) + 1) by omega)
  have hs3 := iterate_three_eq_of_eq_two_pow_mul (e := 1) ⟨23 + 27 * (m / 32), by ring⟩
    (by omega : 3 * Nat.collatzSyracuseStep^[2] m + 1 = 2 ^ 1 * (47 + 54 * (m / 32)))
  exact (hasSyracusePattern_perm1324_iff m).mpr
    ⟨Nat.odd_iff.mpr (by omega), by omega, by omega, by omega⟩

/-- If $m \equiv 11 \pmod{32}$, then $(m, S(m), S^2(m), S^3(m))$ has pattern `(2, 4, 3, 1)`. -/
theorem hasSyracusePattern_perm2431_of_mod_thirtytwo_eq_eleven {m : ℕ} (hm : m % 32 = 11) :
    HasSyracusePattern perm2431 m := by
  obtain ⟨hs1, hs2⟩ :=
    steps_of_mod_sixteen_eq_eleven (show m = 11 + 16 * (2 * (m / 32)) by omega)
  have hs3 := iterate_three_le_of_eq_two_pow_mul (e := 2)
    (by omega : 3 * Nat.collatzSyracuseStep^[2] m + 1 = 2 ^ 2 * (10 + 27 * (m / 32)))
  exact (hasSyracusePattern_perm2431_iff m).mpr
    ⟨Nat.odd_iff.mpr (by omega), by omega, by omega, by omega⟩

private lemma quad132_mod_of_has {m : ℕ} (hm : HasSyracusePattern PatternPerm.perm132 m) :
    (m % 32 = 27 ∧ Nat.collatzSyracuseStep m < Nat.collatzSyracuseStep^[3] m) ∨
    (m % 32 = 11 ∧ Nat.collatzSyracuseStep^[3] m < m) := by
  have h11 := hasSyracusePattern_perm132_iff_mod_sixteen_eq_eleven.mp hm
  rcases (by omega : m % 32 = 27 ∨ m % 32 = 11) with h | h
  · have := (hasSyracusePattern_perm1324_iff m).mp
      (hasSyracusePattern_perm1324_of_mod_thirtytwo_eq_twentyseven h)
    exact Or.inl ⟨h, this.2.2.2⟩
  · have := (hasSyracusePattern_perm2431_iff m).mp
      (hasSyracusePattern_perm2431_of_mod_thirtytwo_eq_eleven h)
    exact Or.inr ⟨h, this.2.1⟩

/-- Pattern `(1, 4, 2, 3)` never occurs for any natural number `m`. -/
theorem not_hasSyracusePattern_perm1423 (m : ℕ) : ¬ HasSyracusePattern perm1423 m := by
  intro hm
  rcases (hasSyracusePattern_perm1423_iff m).mp hm with ⟨ho, h1, h2, h3⟩
  rcases quad132_mod_of_has ((hasSyracusePattern_perm132_iff m).mpr ⟨ho, h1, h2.trans h3⟩) with
    ⟨_, _⟩ | ⟨_, _⟩ <;> omega

/-- Pattern `(1, 4, 3, 2)` never occurs for any natural number `m`. -/
theorem not_hasSyracusePattern_perm1432 (m : ℕ) : ¬ HasSyracusePattern perm1432 m := by
  intro hm
  rcases (hasSyracusePattern_perm1432_iff m).mp hm with ⟨ho, h1, h2, h3⟩
  rcases quad132_mod_of_has ((hasSyracusePattern_perm132_iff m).mpr ⟨ho, h1.trans h2, h3⟩) with
    ⟨_, _⟩ | ⟨_, _⟩ <;> omega

/-- Exact set characterization for quadruple pattern `(1, 3, 2, 4)`. -/
theorem syracusePatternSet_perm1324_eq :
    syracusePatternSet perm1324 = {m : ℕ | Odd m ∧ m % 32 = 27} :=
  syracusePatternSet_eq_of_iff (fun hm ↦ by
    rcases (hasSyracusePattern_perm1324_iff _).mp hm with ⟨ho, h1, h2, h3⟩
    rcases quad132_mod_of_has ((hasSyracusePattern_perm132_iff _).mpr ⟨ho, h1, h2⟩) with
      ⟨h, _⟩ | ⟨_, _⟩ <;> first | exact h | omega)
    hasSyracusePattern_perm1324_of_mod_thirtytwo_eq_twentyseven

/-- Exact set characterization for quadruple pattern `(2, 4, 3, 1)`. -/
theorem syracusePatternSet_perm2431_eq :
    syracusePatternSet perm2431 = {m : ℕ | Odd m ∧ m % 32 = 11} :=
  syracusePatternSet_eq_of_iff (fun hm ↦ by
    rcases (hasSyracusePattern_perm2431_iff _).mp hm with ⟨ho, h1, h2, h3⟩
    rcases quad132_mod_of_has ((hasSyracusePattern_perm132_iff _).mpr ⟨ho, h2, h3⟩) with
      ⟨_, _⟩ | ⟨h, _⟩ <;> first | exact h | omega)
    hasSyracusePattern_perm2431_of_mod_thirtytwo_eq_eleven

/-- Exact set characterization for quadruple pattern `(1, 4, 2, 3)`: empty set. -/
theorem syracusePatternSet_perm1423_eq : syracusePatternSet perm1423 = ∅ :=
  syracusePatternSet_eq_empty_of_forall_not not_hasSyracusePattern_perm1423

/-- Exact set characterization for quadruple pattern `(1, 4, 3, 2)`: empty set. -/
theorem syracusePatternSet_perm1432_eq : syracusePatternSet perm1432 = ∅ :=
  syracusePatternSet_eq_empty_of_forall_not not_hasSyracusePattern_perm1432

private lemma quad132_candidates_iff (m : ℕ) :
    (HasSyracusePattern perm1324 m ∨ HasSyracusePattern perm2431 m ∨
      HasSyracusePattern perm1423 m ∨ HasSyracusePattern perm1432 m) ↔
      HasSyracusePattern PatternPerm.perm132 m ∧ Function.Injective (syracuseTuple 4 m) := by
  constructor
  · rintro (hm | hm | hm | hm)
    · have hinj := inj_of_hasSyracusePattern_four size_perm1324 hm
      rcases (hasSyracusePattern_perm1324_iff m).mp hm with ⟨ho, h1, h2, _⟩
      exact ⟨(hasSyracusePattern_perm132_iff m).mpr ⟨ho, h1, h2⟩, hinj⟩
    · have hinj := inj_of_hasSyracusePattern_four size_perm2431 hm
      rcases (hasSyracusePattern_perm2431_iff m).mp hm with ⟨ho, _, h2, h3⟩
      exact ⟨(hasSyracusePattern_perm132_iff m).mpr ⟨ho, h2, h3⟩, hinj⟩
    · exact absurd hm (not_hasSyracusePattern_perm1423 m)
    · exact absurd hm (not_hasSyracusePattern_perm1432 m)
  · rintro ⟨hm, hinj⟩
    rcases (hasSyracusePattern_perm132_iff m).mp hm with ⟨ho, h02, h21⟩
    obtain ⟨h30, h31, h32⟩ := syracuseTuple_four_step3_ne hinj
    rcases insert_fourth_lt h02 h21 h30 h32 h31 with h | h | h | h
    · exact Or.inl ((hasSyracusePattern_perm1324_iff m).mpr ⟨ho, h⟩)
    · exact Or.inr (Or.inr (Or.inl ((hasSyracusePattern_perm1423_iff m).mpr ⟨ho, h⟩)))
    · exact Or.inr (Or.inr (Or.inr ((hasSyracusePattern_perm1432_iff m).mpr ⟨ho, h⟩)))
    · exact Or.inr (Or.inl ((hasSyracusePattern_perm2431_iff m).mpr ⟨ho, h⟩))

/-- Classification of quadruple permutation patterns extending `(1, 3, 2)`: exhaustiveness of
`(1, 3, 2, 4)` and `(2, 4, 3, 1)`, equivalence with the four candidate patterns, densities
`1/16, 1/16, 0, 0`, and non-occurrence of `(1, 4, 2, 3)` and `(1, 4, 3, 2)`. -/
theorem theorem_quad_132 :
    (∀ m : ℕ, HasSyracusePattern PatternPerm.perm132 m →
      HasSyracusePattern perm1324 m ∨ HasSyracusePattern perm2431 m) ∧
    (∀ m : ℕ, (HasSyracusePattern perm1324 m ∨ HasSyracusePattern perm2431 m ∨
        HasSyracusePattern perm1423 m ∨ HasSyracusePattern perm1432 m) ↔
      (HasSyracusePattern PatternPerm.perm132 m ∧ Function.Injective (syracuseTuple 4 m))) ∧
    (∀ (m : ℕ) (hinj : Function.Injective (syracuseTuple 4 m)),
      HasSyracusePattern PatternPerm.perm132 m →
      PatternPerm.ofTuple (by decide) (syracuseTuple 4 m) hinj ∈
        ({perm1324, perm2431, perm1423, perm1432} : Finset PatternPerm)) ∧
    HasPermDensity perm1324 (1 / 16) ∧
    HasPermDensity perm2431 (1 / 16) ∧
    HasPermDensity perm1423 0 ∧
    HasPermDensity perm1432 0 ∧
    (∀ m : ℕ, ¬ HasSyracusePattern perm1423 m) ∧
    (∀ m : ℕ, ¬ HasSyracusePattern perm1432 m) := by
  refine ⟨?_, quad132_candidates_iff, ?_, ?_, ?_, ?_, ?_,
    not_hasSyracusePattern_perm1423, not_hasSyracusePattern_perm1432⟩
  · intro m hm
    rcases quad132_mod_of_has hm with ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inl (hasSyracusePattern_perm1324_of_mod_thirtytwo_eq_twentyseven h)
    · exact Or.inr (hasSyracusePattern_perm2431_of_mod_thirtytwo_eq_eleven h)
  · intro m hinj hm
    exact ofTuple_mem_four_of_patterns size_perm1324 size_perm2431 size_perm1423 size_perm1432
      hinj ((quad132_candidates_iff m).mpr ⟨hm, hinj⟩)
  · exact hasPermDensity_of_set_eq_mod syracusePatternSet_perm1324_eq
      (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact hasPermDensity_of_set_eq_mod syracusePatternSet_perm2431_eq
      (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact hasPermDensity_zero_of_forall_not not_hasSyracusePattern_perm1423
  · exact hasPermDensity_zero_of_forall_not not_hasSyracusePattern_perm1432

/-! ### 5. Quadruples Extending $(2, 1, 3)$ -/

/-- If $m \equiv 9 \pmod{32}$, then $(m, S(m), S^2(m), S^3(m))$ has pattern `(2, 1, 3, 4)`. -/
theorem hasSyracusePattern_perm2134_of_mod_thirtytwo_eq_nine {m : ℕ} (hm : m % 32 = 9) :
    HasSyracusePattern perm2134 m := by
  obtain ⟨hs1, hs2⟩ := steps_of_mod_sixteen_eq_nine (show m = 9 + 16 * (2 * (m / 32)) by omega)
  have hs3 := iterate_three_eq_of_eq_two_pow_mul (e := 1) ⟨8 + 27 * (m / 32), by ring⟩
    (by omega : 3 * Nat.collatzSyracuseStep^[2] m + 1 = 2 ^ 1 * (17 + 54 * (m / 32)))
  exact (hasSyracusePattern_perm2134_iff m).mpr
    ⟨Nat.odd_iff.mpr (by omega), by omega, by omega, by omega⟩

/-- If $m \equiv 57 \pmod{64}$, then $(m, S(m), S^2(m), S^3(m))$ has pattern `(3, 1, 4, 2)`. -/
theorem hasSyracusePattern_perm3142_of_mod_sixtyfour_eq_fiftyseven {m : ℕ} (hm : m % 64 = 57) :
    HasSyracusePattern perm3142 m := by
  obtain ⟨hs1, hs2⟩ :=
    steps_of_mod_sixteen_eq_nine (show m = 9 + 16 * (3 + 4 * (m / 64)) by omega)
  have hs3 := iterate_three_eq_of_eq_two_pow_mul (e := 2) ⟨24 + 27 * (m / 64), by ring⟩
    (by omega : 3 * Nat.collatzSyracuseStep^[2] m + 1 = 2 ^ 2 * (49 + 54 * (m / 64)))
  exact (hasSyracusePattern_perm3142_iff m).mpr
    ⟨Nat.odd_iff.mpr (by omega), by omega, by omega, by omega⟩

/-- If $m \equiv 25 \pmod{64}$, then $(m, S(m), S^2(m), S^3(m))$ has pattern `(3, 2, 4, 1)`. -/
theorem hasSyracusePattern_perm3241_of_mod_sixtyfour_eq_twentyfive {m : ℕ} (hm : m % 64 = 25) :
    HasSyracusePattern perm3241 m := by
  obtain ⟨hs1, hs2⟩ :=
    steps_of_mod_sixteen_eq_nine (show m = 9 + 16 * (1 + 4 * (m / 64)) by omega)
  have hs3 := iterate_three_le_of_eq_two_pow_mul (e := 3)
    (by omega : 3 * Nat.collatzSyracuseStep^[2] m + 1 = 2 ^ 3 * (11 + 27 * (m / 64)))
  exact (hasSyracusePattern_perm3241_iff m).mpr
    ⟨Nat.odd_iff.mpr (by omega), by omega, by omega, by omega⟩

private lemma quad213_mod_of_has {m : ℕ} (hm : HasSyracusePattern PatternPerm.perm213 m) :
    (m % 32 = 9 ∧ Nat.collatzSyracuseStep^[2] m < Nat.collatzSyracuseStep^[3] m) ∨
    (m % 64 = 57 ∧ Nat.collatzSyracuseStep m < Nat.collatzSyracuseStep^[3] m ∧
      Nat.collatzSyracuseStep^[3] m < m) ∨
    (m % 64 = 25 ∧ Nat.collatzSyracuseStep^[3] m < Nat.collatzSyracuseStep m) := by
  have h9 := hasSyracusePattern_perm213_iff_mod_sixteen_eq_nine.mp hm
  rcases (by omega : m % 32 = 9 ∨ m % 64 = 57 ∨ m % 64 = 25) with h | h | h
  · have := (hasSyracusePattern_perm2134_iff m).mp
      (hasSyracusePattern_perm2134_of_mod_thirtytwo_eq_nine h)
    exact Or.inl ⟨h, this.2.2.2⟩
  · have := (hasSyracusePattern_perm3142_iff m).mp
      (hasSyracusePattern_perm3142_of_mod_sixtyfour_eq_fiftyseven h)
    exact Or.inr (Or.inl ⟨h, this.2.1, this.2.2.1⟩)
  · have := (hasSyracusePattern_perm3241_iff m).mp
      (hasSyracusePattern_perm3241_of_mod_sixtyfour_eq_twentyfive h)
    exact Or.inr (Or.inr ⟨h, this.2.1⟩)

/-- Pattern `(2, 1, 4, 3)` never occurs for any natural number `m`. -/
theorem not_hasSyracusePattern_perm2143 (m : ℕ) : ¬ HasSyracusePattern perm2143 m := by
  intro hm
  rcases (hasSyracusePattern_perm2143_iff m).mp hm with ⟨ho, h1, h2, h3⟩
  rcases quad213_mod_of_has ((hasSyracusePattern_perm213_iff m).mpr ⟨ho, h1, h2.trans h3⟩) with
    ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega

/-- Exact set characterization for quadruple pattern `(2, 1, 3, 4)`. -/
theorem syracusePatternSet_perm2134_eq :
    syracusePatternSet perm2134 = {m : ℕ | Odd m ∧ m % 32 = 9} :=
  syracusePatternSet_eq_of_iff (fun hm ↦ by
    rcases (hasSyracusePattern_perm2134_iff _).mp hm with ⟨ho, h1, h2, h3⟩
    rcases quad213_mod_of_has ((hasSyracusePattern_perm213_iff _).mpr ⟨ho, h1, h2⟩) with
      ⟨h, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> first | exact h | omega)
    hasSyracusePattern_perm2134_of_mod_thirtytwo_eq_nine

/-- Exact set characterization for quadruple pattern `(3, 1, 4, 2)`. -/
theorem syracusePatternSet_perm3142_eq :
    syracusePatternSet perm3142 = {m : ℕ | Odd m ∧ m % 64 = 57} :=
  syracusePatternSet_eq_of_iff (fun hm ↦ by
    rcases (hasSyracusePattern_perm3142_iff _).mp hm with ⟨ho, h1, h2, h3⟩
    rcases quad213_mod_of_has ((hasSyracusePattern_perm213_iff _).mpr ⟨ho, h1.trans h2, h3⟩) with
      ⟨_, _⟩ | ⟨h, _⟩ | ⟨_, _⟩ <;> first | exact h | omega)
    hasSyracusePattern_perm3142_of_mod_sixtyfour_eq_fiftyseven

/-- Exact set characterization for quadruple pattern `(3, 2, 4, 1)`. -/
theorem syracusePatternSet_perm3241_eq :
    syracusePatternSet perm3241 = {m : ℕ | Odd m ∧ m % 64 = 25} :=
  syracusePatternSet_eq_of_iff (fun hm ↦ by
    rcases (hasSyracusePattern_perm3241_iff _).mp hm with ⟨ho, h1, h2, h3⟩
    rcases quad213_mod_of_has ((hasSyracusePattern_perm213_iff _).mpr ⟨ho, h2, h3⟩) with
      ⟨_, _⟩ | ⟨_, _⟩ | ⟨h, _⟩ <;> first | exact h | omega)
    hasSyracusePattern_perm3241_of_mod_sixtyfour_eq_twentyfive

/-- Exact set characterization for quadruple pattern `(2, 1, 4, 3)`: empty set. -/
theorem syracusePatternSet_perm2143_eq : syracusePatternSet perm2143 = ∅ :=
  syracusePatternSet_eq_empty_of_forall_not not_hasSyracusePattern_perm2143

private lemma quad213_candidates_iff (m : ℕ) :
    (HasSyracusePattern perm2134 m ∨ HasSyracusePattern perm3142 m ∨
      HasSyracusePattern perm3241 m ∨ HasSyracusePattern perm2143 m) ↔
      HasSyracusePattern PatternPerm.perm213 m ∧ Function.Injective (syracuseTuple 4 m) := by
  constructor
  · rintro (hm | hm | hm | hm)
    · have hinj := inj_of_hasSyracusePattern_four size_perm2134 hm
      rcases (hasSyracusePattern_perm2134_iff m).mp hm with ⟨ho, h1, h2, _⟩
      exact ⟨(hasSyracusePattern_perm213_iff m).mpr ⟨ho, h1, h2⟩, hinj⟩
    · have hinj := inj_of_hasSyracusePattern_four size_perm3142 hm
      rcases (hasSyracusePattern_perm3142_iff m).mp hm with ⟨ho, h1, h2, h3⟩
      exact ⟨(hasSyracusePattern_perm213_iff m).mpr ⟨ho, h1.trans h2, h3⟩, hinj⟩
    · have hinj := inj_of_hasSyracusePattern_four size_perm3241 hm
      rcases (hasSyracusePattern_perm3241_iff m).mp hm with ⟨ho, _, h2, h3⟩
      exact ⟨(hasSyracusePattern_perm213_iff m).mpr ⟨ho, h2, h3⟩, hinj⟩
    · exact absurd hm (not_hasSyracusePattern_perm2143 m)
  · rintro ⟨hm, hinj⟩
    rcases (hasSyracusePattern_perm213_iff m).mp hm with ⟨ho, h10, h02⟩
    obtain ⟨h30, h31, h32⟩ := syracuseTuple_four_step3_ne hinj
    rcases insert_fourth_lt h10 h02 h31 h30 h32 with h | h | h | h
    · exact Or.inl ((hasSyracusePattern_perm2134_iff m).mpr ⟨ho, h⟩)
    · exact Or.inr (Or.inr (Or.inr ((hasSyracusePattern_perm2143_iff m).mpr ⟨ho, h⟩)))
    · exact Or.inr (Or.inl ((hasSyracusePattern_perm3142_iff m).mpr ⟨ho, h⟩))
    · exact Or.inr (Or.inr (Or.inl ((hasSyracusePattern_perm3241_iff m).mpr ⟨ho, h⟩)))

/-- Classification of quadruple permutation patterns extending `(2, 1, 3)`: exhaustiveness of
`(2, 1, 3, 4)`, `(3, 1, 4, 2)`, and `(3, 2, 4, 1)`, equivalence with the four candidate patterns,
densities `1/16, 1/32, 1/32, 0`, and non-occurrence of `(2, 1, 4, 3)`. -/
theorem theorem_quad_213 :
    (∀ m : ℕ, HasSyracusePattern PatternPerm.perm213 m →
      HasSyracusePattern perm2134 m ∨ HasSyracusePattern perm3142 m ∨
        HasSyracusePattern perm3241 m) ∧
    (∀ m : ℕ, (HasSyracusePattern perm2134 m ∨ HasSyracusePattern perm3142 m ∨
        HasSyracusePattern perm3241 m ∨ HasSyracusePattern perm2143 m) ↔
      (HasSyracusePattern PatternPerm.perm213 m ∧ Function.Injective (syracuseTuple 4 m))) ∧
    (∀ (m : ℕ) (hinj : Function.Injective (syracuseTuple 4 m)),
      HasSyracusePattern PatternPerm.perm213 m →
      PatternPerm.ofTuple (by decide) (syracuseTuple 4 m) hinj ∈
        ({perm2134, perm3142, perm3241, perm2143} : Finset PatternPerm)) ∧
    HasPermDensity perm2134 (1 / 16) ∧
    HasPermDensity perm3142 (1 / 32) ∧
    HasPermDensity perm3241 (1 / 32) ∧
    HasPermDensity perm2143 0 ∧
    (∀ m : ℕ, ¬ HasSyracusePattern perm2143 m) := by
  refine ⟨?_, quad213_candidates_iff, ?_, ?_, ?_, ?_, ?_, not_hasSyracusePattern_perm2143⟩
  · intro m hm
    rcases quad213_mod_of_has hm with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inl (hasSyracusePattern_perm2134_of_mod_thirtytwo_eq_nine h)
    · exact Or.inr (Or.inl (hasSyracusePattern_perm3142_of_mod_sixtyfour_eq_fiftyseven h))
    · exact Or.inr (Or.inr (hasSyracusePattern_perm3241_of_mod_sixtyfour_eq_twentyfive h))
  · intro m hinj hm
    exact ofTuple_mem_four_of_patterns size_perm2134 size_perm3142 size_perm3241 size_perm2143
      hinj ((quad213_candidates_iff m).mpr ⟨hm, hinj⟩)
  · exact hasPermDensity_of_set_eq_mod syracusePatternSet_perm2134_eq
      (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact hasPermDensity_of_set_eq_mod syracusePatternSet_perm3142_eq
      (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact hasPermDensity_of_set_eq_mod syracusePatternSet_perm3241_eq
      (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact hasPermDensity_zero_of_forall_not not_hasSyracusePattern_perm2143

/-! ### 6. Impossible Permutation Patterns for Every Length $n \ge 4$ (Section 1) -/

/-- For every $n \ge 4$, there exists a permutation pattern `τ` of size `n` that never occurs as a
Syracuse orbit pattern (and hence has permutation density `0`). -/
theorem exists_impossible_syracusePattern {n : ℕ} (hn : 4 ≤ n) :
    ∃ τ : PatternPerm, τ.size = n ∧ (∀ m : ℕ, ¬ HasSyracusePattern τ m) ∧ HasPermDensity τ 0 := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 4 := ⟨n - 4, by omega⟩
  induction k with
  | zero =>
    exact ⟨perm1342, size_perm1342, not_hasSyracusePattern_perm1342,
      hasPermDensity_zero_of_forall_not not_hasSyracusePattern_perm1342⟩
  | succ k ih =>
    rcases ih (by omega) with ⟨τ, hsz, hno, _⟩
    have hno' := not_exists_hasSyracusePattern_appendTop hno
    exact ⟨τ.appendTop, by rw [PatternPerm.size_appendTop, hsz], hno',
      hasPermDensity_zero_of_forall_not hno'⟩

end Papers.arxiv_2308_00644
