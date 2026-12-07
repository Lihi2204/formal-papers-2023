module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Lind, "Some remarks related to the
   density of $\{(b^n\pmod n)/n:n\in\mathbb{N}\}$", arXiv:2308.14354,
   https://arxiv.org/abs/2308.14354v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_14354.StructureAndCounting

/-!
# Counterexamples for Quantifier-Domain Notes (`arXiv:2308.14354`)

Formalizes concrete counterexamples on genuine carriers for the two quantifier-domain notes in
Martin Lind, *Some remarks related to the density of $\{(b^n\pmod n)/n:n\in\mathbb{N}\}$*
(`arXiv:2308.14354v2`):

1. **Theorem 9(2) (, Section 3, eq. (18))**: states that $\beta_k(\alpha)$
   exists uniquely for every $\alpha \in (\mathbb{Z}/(q-1)\mathbb{Z})^\times$, whereas eq. (19) and
   the proof body restrict $\alpha$ to $(\mathbb{Z}/(q-1)\mathbb{Z})^\times \setminus \mathcal{N}$.
   For $\alpha \in \mathcal{N}$ (e.g. $\alpha = 1$), $b^{\alpha \bmod \delta} \equiv b \pmod{q}$
   reduces eq. (18) to $k\beta \equiv 0 \pmod{q}$, which has no unit solution when $k \ne 0$.
2. **Proposition 3(i) (, Section 1)**: omits the Section 3 standing assumption
   $\gcd(b, q) = 1$ (equivalently $q \nmid b$). At $b = 2, q = 2$, $b^2 \equiv 0 \not\equiv 1
   \pmod{2}$, yet $Z_1 = \emptyset$ and $\mathcal{S}_{2,2}' \ne \{0, 1/2\}$.

## Main declarations

- `Papers.arxiv_2308_14354.not_exists_betaSol_at_one`: counterexample at $b = 2, q = 13, k = 8,
  \alpha = 1 \in \mathcal{N}$ for Theorem 9(2) eq. (18).
- `Papers.arxiv_2308_14354.two_sq_ne_one_mod_two`,
  `Papers.arxiv_2308_14354.solSet_two_two_one_empty`,
  `Papers.arxiv_2308_14354.derivedSet_primePairSeqSet_two_two_ne_limitRationalSet`:
  counterexample at $b = 2, q = 2$ for Proposition 3(i) without $\gcd(b, q) = 1$.

See `README.md#formalization-notes` for full prose documentation and references to the sharp
repaired theorems in `Papers/arxiv_2308_14354/StructureAndCounting.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2308_14354

/-! ### Note 1: Domain of $\beta_k(\alpha)$ in Theorem 9(2) -/

/-- At $b = 2, q = 13, k = 8 \ne 0$, and $\alpha = 1 \in \mathcal{N} \subseteq
(\mathbb{Z}/12\mathbb{Z})^\times$, the congruence $2 - 8\beta \equiv 2^{1 \bmod 12} \pmod{13}$
has no solution $\beta \in (\mathbb{Z}/13\mathbb{Z})^\times$. -/
theorem not_exists_betaSol_at_one :
    (1 : (ZMod (13 - 1))ˣ) ∈ normalUnits 2 13 (by decide) ∧
      ¬ ∃ β : (ZMod 13)ˣ,
        (2 : ZMod 13) - (8 : ZMod 13) * β.val =
          (2 : ZMod 13) ^ (1 % baseOrder 2 13 (by decide)) := by
  refine ⟨?_, ?_⟩
  · rw [mem_normalUnits_iff, baseOrder_two_thirteen]
    decide
  · rintro ⟨β, hβ⟩
    rw [baseOrder_two_thirteen] at hβ
    revert β
    decide

/-! ### Note 2: Standing Coprimality Assumption $\gcd(b, q) = 1$ in Proposition 3(i) -/

/-- For $b = 2$ and $q = 2$, $b^2 \equiv 0 \not\equiv 1 \pmod{2}$ while $\gcd(2, 2) = 2 \ne 1$. -/
theorem two_sq_ne_one_mod_two : ((2 : ZMod 2) ^ 2) ≠ 1 ∧ ¬ Nat.Coprime 2 2 := by
  decide

/-- For $b = 2$ and $q = 2$, the fiber $Z_1 \subseteq (\mathbb{Z}/2\mathbb{Z})^\times$ is empty. -/
theorem solSet_two_two_one_empty : solSet 2 2 1 = ∅ := by
  ext x
  simp only [mem_solSet_iff, Finset.notMem_empty, iff_false]
  revert x
  decide

private lemma two_pow_two_mul_mod_eq_four {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    2 ^ (2 * p) % (2 * p) = 4 := by
  have : Fact p.Prime := ⟨hp⟩
  have hcop2p : Nat.Coprime 2 p :=
    Nat.prime_two.coprime_iff_not_dvd.mpr fun hdvd ↦ by
      rw [Nat.prime_dvd_prime_iff_eq Nat.prime_two hp] at hdvd
      omega
  have hmodp : 2 ^ (2 * p) ≡ 4 [MOD p] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    have h2ne : ((2 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hdvd
      have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
      omega
    have hflt : (2 : ZMod p) ^ (p - 1) = 1 := by
      simpa using ZMod.pow_card_sub_one_eq_one h2ne
    calc
      ((2 : ZMod p) ^ (2 * p)) = ((2 : ZMod p) ^ (p - 1)) ^ 2 * (2 : ZMod p) ^ 2 := by
        rw [← pow_mul, ← pow_add]
        congr 1
        omega
      _ = 1 ^ 2 * (2 : ZMod p) ^ 2 := by rw [hflt]
      _ = 4 := by norm_num
  have hmod2 : 2 ^ (2 * p) ≡ 4 [MOD 2] := by
    have h2p : 2 * p = 2 + (2 * p - 2) := by omega
    rw [Nat.ModEq, h2p, pow_add, show 2 ^ 2 = 4 by norm_num]
    omega
  have hmod2p : 2 ^ (2 * p) ≡ 4 [MOD 2 * p] :=
    (Nat.modEq_and_modEq_iff_modEq_mul hcop2p).mp ⟨hmod2, hmodp⟩
  rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 4 < 2 * p)] at hmod2p
  exact hmod2p

/-- For $b = 2$ and $q = 2$, $1/2 \notin \mathcal{S}_{2,2}'$ (every prime $p \ge 5$ yields
$4/(2p) = 2/p \le 2/5$, while $p = 2, 3$ yield $0$ and $2/3$), so
$\mathcal{S}_{2,2}' \ne \{0, 1/2\}$. -/
theorem derivedSet_primePairSeqSet_two_two_ne_limitRationalSet :
    derivedSet (primePairSeqSet 2 2) ≠ limitRationalSet 2 := by
  intro h
  have hhalf : (1 / 2 : ℝ) ∈ limitRationalSet 2 := ⟨1, by norm_num, by norm_num⟩
  rw [← h, mem_derivedSet, accPt_iff_nhds] at hhalf
  rcases hhalf (Metric.ball (1 / 2 : ℝ) (1 / 12))
    (Metric.ball_mem_nhds _ (by norm_num)) with ⟨y, ⟨hy_ball, p, hp, rfl⟩, _⟩
  rw [Metric.mem_ball, Real.dist_eq] at hy_ball
  by_cases hp2 : p = 2
  · subst hp2
    norm_num [abs_of_neg] at hy_ball
  · by_cases hp3 : p = 3
    · subst hp3
      norm_num [abs_of_pos] at hy_ball
    · have hp5 : 5 ≤ p := by
        have h2le := hp.two_le
        have hne4 : p ≠ 4 := fun h4 ↦ (by decide : ¬ Nat.Prime 4) (h4 ▸ hp)
        omega
      rw [two_pow_two_mul_mod_eq_four hp hp5] at hy_ball
      have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
      have hp_ge5 : (5 : ℝ) ≤ p := Nat.cast_le.mpr hp5
      have hdiv_le : ((4 : ℕ) : ℝ) / ((2 * p : ℕ) : ℝ) ≤ 2 / 5 := by
        push_cast
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      rw [abs_of_neg (by linarith)] at hy_ball
      linarith

end Papers.arxiv_2308_14354
