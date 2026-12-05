module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar Defrain, Jean-Florent Raymond,
   "Sparse graphs without long induced paths", arXiv:2304.09679,
   https://arxiv.org/abs/2304.09679, DOI: https://doi.org/10.1016/j.jctb.2023.12.003. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_09679.BasicProperties
public import Papers.arxiv_2304_09679.InducedPaths
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Main Theorem and Disproof of the Esperet–Lemoine–Maffray Conjecture

This module proves the main theorem (`th:main`) of Defrain–Raymond (`arXiv:2304.09679`) and the
consequent refutation of the Esperet–Lemoine–Maffray conjecture (`conj:esp`), all under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2304_09679.main_theorem`:
  existence of infinitely many $2$-degenerate graphs with a path of order $n$ and no induced path
  of order exceeding $c (\log_2 \log_2 n)^2$ (`th:main`).
- `Papers.arxiv_2304_09679.main_theorem_of_two_le`:
  extension of `main_theorem` to $k$-degenerate graphs for every $k \ge 2$.
- `Papers.arxiv_2304_09679.EsperetLemoineMaffrayAt`,
  `Papers.arxiv_2304_09679.EsperetLemoineMaffrayConjecture`:
  formalization of the Esperet–Lemoine–Maffray polylogarithmic induced-path conjecture
  (`conj:esp`).
- `Papers.arxiv_2304_09679.not_esperetLemoineMaffray_at_k`,
  `Papers.arxiv_2304_09679.not_esperetLemoineMaffrayConjecture`:
  disproof of `EsperetLemoineMaffrayAt k` for every $k \ge 2$, and hence of
  `EsperetLemoineMaffrayConjecture`.

## Source correspondence

- `\label{th:main}`: `Papers.arxiv_2304_09679.main_theorem`,
  `Papers.arxiv_2304_09679.main_theorem_of_two_le`.
- `\label{conj:esp}`: `Papers.arxiv_2304_09679.EsperetLemoineMaffrayConjecture`,
  `Papers.arxiv_2304_09679.not_esperetLemoineMaffray_at_k`,
  `Papers.arxiv_2304_09679.not_esperetLemoineMaffrayConjecture`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_09679

private lemma one_lt_two_real : (1 : ℝ) < 2 := by
  exact_mod_cast (by decide : 1 < 2)

private lemma logb_two_two_pow_nat (m : ℕ) :
    Real.logb 2 ((2 : ℝ) ^ m) = (m : ℝ) := by
  rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two_real, mul_one]

private lemma card_blowUpVertex_ge_real {l : ℕ} (hl : 1 ≤ l) :
    (2 : ℝ) ^ (2 ^ (l + 1) : ℕ) ≤ (Fintype.card (BlowUpVertex (intervalHeight l)) : ℝ) := by
  exact_mod_cast card_blowUpVertex_ge hl

private lemma add_one_le_logb_logb_card {l : ℕ} (hl : 1 ≤ l) :
    ((l + 1 : ℕ) : ℝ) ≤
      Real.logb 2 (Real.logb 2 (Fintype.card (BlowUpVertex (intervalHeight l)) : ℝ)) := by
  have h1 : ((2 ^ (l + 1) : ℕ) : ℝ) ≤
      Real.logb 2 (Fintype.card (BlowUpVertex (intervalHeight l)) : ℝ) := by
    have hpow := card_blowUpVertex_ge_real hl
    rw [← logb_two_two_pow_nat (2 ^ (l + 1))]
    exact Real.logb_le_logb_of_le one_lt_two_real (by positivity) hpow
  rw [← logb_two_two_pow_nat (l + 1)]
  exact Real.logb_le_logb_of_le one_lt_two_real (by positivity) (by simpa using h1)

private lemma le_two_pow_two_pow_add_one (l : ℕ) : l ≤ 2 ^ (2 ^ (l + 1)) := by
  have h1 : l < 2 ^ l := Nat.lt_two_pow_self
  have h2 : l + 1 < 2 ^ (l + 1) := Nat.lt_two_pow_self
  have h3 : 2 ^ (l + 1) < 2 ^ (2 ^ (l + 1)) := Nat.lt_two_pow_self
  omega

private lemma cube_lt_two_pow_of_ten_le {t : ℕ} (ht : 10 ≤ t) : t ^ 3 < 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have h1 : 3 * k + 1 ≤ 10 * k := by omega
    have h2 : 10 * k ≤ k * k := Nat.mul_le_mul_right k hk
    have h3 : 3 * k + 1 ≤ k * k := h1.trans h2
    have h4 : 3 * (k * k) + (3 * k + 1) ≤ 4 * (k * k) := by omega
    have h5 : 4 * (k * k) < 10 * (k * k) := by
      have hk2 : 0 < k * k := Nat.mul_pos (by omega) (by omega)
      omega
    have h6 : 10 * (k * k) ≤ k * (k * k) := Nat.mul_le_mul_right (k * k) hk
    have hk3 : k ^ 3 = k * (k * k) := by rw [pow_succ, sq, Nat.mul_comm]
    have hsq : (k + 1) ^ 2 = k * k + 2 * k + 1 := by
      rw [sq, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega
    have hsucc : (k + 1) ^ 3 = k ^ 3 + (3 * (k * k) + (3 * k + 1)) := by
      rw [pow_succ, hsq, Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.add_mul,
        Nat.mul_assoc k k k, ← hk3, Nat.mul_assoc 2 k k, Nat.one_mul]
      omega
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, Nat.mul_comm]
    omega

private lemma ulift_walk_bounds.{u} {l : ℕ} (hl : 1 ≤ l) :
    let V : Type u := ULift.{u} (BlowUpVertex (intervalHeight l))
    let G : SimpleGraph V := (graph l).comap ULift.down
    G.IsDegenerate 2 ∧
      (∃ u v : V, ∃ p : G.Walk u v, p.IsPath ∧ p.support.length = Fintype.card V) ∧
      (∀ u v : V, ∀ q : G.Walk u v, q.IsInducedPath →
        q.support.length ≤ 12719 * l ^ 2) := by
  intro V G
  let φ : G ≃g graph l :=
    { toEquiv := Equiv.ulift
      map_rel_iff' := Iff.rfl }
  refine ⟨φ.isDegenerate_iff.mpr (graph_isDegenerate l), ?_, ?_⟩
  · obtain ⟨u₀, v₀, p₀, hp₀, hlen⟩ := graph_exists_path_card hl
    let p : G.Walk (φ.symm u₀) (φ.symm v₀) := p₀.map φ.symm.toHom
    refine ⟨φ.symm u₀, φ.symm v₀, p, ?_, ?_⟩
    · exact SimpleGraph.Walk.IsPath.mk'
        (by rw [SimpleGraph.Walk.support_map]; exact hp₀.support_nodup.map φ.symm.injective)
    · rw [SimpleGraph.Walk.support_map, List.length_map, hlen, Fintype.card_ulift]
  · intro u v q hq
    have hq₀ : (q.map φ.toHom).IsInducedPath := SimpleGraph.Walk.IsInducedPath.map φ hq
    have hlen := isInducedPath_support_length_le hl (q.map φ.toHom) hq₀
    rwa [SimpleGraph.Walk.support_map, List.length_map] at hlen

/-- Main theorem (`th:main`): there is a constant `c > 0` such that for arbitrarily large `n`,
there exists a `2`-degenerate finite graph containing a path of order `n` and no induced path of
order greater than `c * (log_2 (log_2 n)) ^ 2`. -/
theorem main_theorem.{u} :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, ∃ n ≥ N,
      ∃ (V : Type u) (_ : Fintype V) (G : SimpleGraph V),
        G.IsDegenerate 2 ∧
        (∃ u v : V, ∃ p : G.Walk u v, p.IsPath ∧ p.support.length = n) ∧
        (∀ u v : V, ∀ q : G.Walk u v, q.IsInducedPath →
          (q.support.length : ℝ) ≤ c * (Real.logb 2 (Real.logb 2 (n : ℝ))) ^ 2) := by
  refine ⟨(12719 : ℝ), by exact_mod_cast (by decide : 0 < 12719), fun N ↦ ?_⟩
  let l : ℕ := max 1 N
  have hl : 1 ≤ l := le_max_left 1 N
  have hNl : N ≤ l := le_max_right 1 N
  let V : Type u := ULift.{u} (BlowUpVertex (intervalHeight l))
  let G : SimpleGraph V := (graph l).comap ULift.down
  have hn_ge : N ≤ Fintype.card V := by
    rw [Fintype.card_ulift]
    exact hNl.trans ((le_two_pow_two_pow_add_one l).trans (card_blowUpVertex_ge hl))
  obtain ⟨hdeg, hpath, hind⟩ := ulift_walk_bounds.{u} (l := l) hl
  refine ⟨Fintype.card V, hn_ge, V, inferInstance, G, hdeg, hpath, fun u v q hq ↦ ?_⟩
  have hq_nat : q.support.length ≤ 12719 * l ^ 2 := hind u v q hq
  have hq_real : (q.support.length : ℝ) ≤ (12719 : ℝ) * (l : ℝ) ^ 2 := by
    exact_mod_cast hq_nat
  have hl_log : (l : ℝ) ≤ Real.logb 2 (Real.logb 2 (Fintype.card V : ℝ)) := by
    rw [Fintype.card_ulift]
    have h1 : (l : ℝ) ≤ ((l + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ l
    exact h1.trans (add_one_le_logb_logb_card hl)
  have hl_sq : (l : ℝ) ^ 2 ≤ (Real.logb 2 (Real.logb 2 (Fintype.card V : ℝ))) ^ 2 := by
    have h0 : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
    rw [sq, sq]
    exact mul_self_le_mul_self h0 hl_log
  have hmul : (12719 : ℝ) * (l : ℝ) ^ 2 ≤
      (12719 : ℝ) * (Real.logb 2 (Real.logb 2 (Fintype.card V : ℝ))) ^ 2 :=
    mul_le_mul_of_nonneg_left hl_sq (by exact_mod_cast (Nat.zero_le 12719))
  exact hq_real.trans hmul

/-- Corollary of `main_theorem` for every degeneracy parameter `k ≥ 2` (`main.tex`, Section 1). -/
theorem main_theorem_of_two_le.{u} {k : ℕ} (hk : 2 ≤ k) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, ∃ n ≥ N,
      ∃ (V : Type u) (_ : Fintype V) (G : SimpleGraph V),
        G.IsDegenerate k ∧
        (∃ u v : V, ∃ p : G.Walk u v, p.IsPath ∧ p.support.length = n) ∧
        (∀ u v : V, ∀ q : G.Walk u v, q.IsInducedPath →
          (q.support.length : ℝ) ≤ c * (Real.logb 2 (Real.logb 2 (n : ℝ))) ^ 2) := by
  obtain ⟨c, hc, hmain⟩ := main_theorem.{u}
  refine ⟨c, hc, fun N ↦ ?_⟩
  obtain ⟨n, hn, V, hfin, G, hdeg2, hpath, hind⟩ := hmain N
  exact ⟨n, hn, V, hfin, G, hdeg2.mono hk, hpath, hind⟩

/-- The `k`-degeneracy slice of the Esperet–Lemoine–Maffray conjecture (`conj:esp`): there exists
`c > 0` such that every `k`-degenerate finite graph containing a path of order `n ≥ 1` contains an
induced path of order at least `(log_2 n) ^ c`. -/
def EsperetLemoineMaffrayAt.{u} (k : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ (V : Type u) [Fintype V] (G : SimpleGraph V), G.IsDegenerate k →
      ∀ n : ℕ, 1 ≤ n →
        (∃ u v : V, ∃ p : G.Walk u v, p.IsPath ∧ p.support.length = n) →
        ∃ u v : V, ∃ q : G.Walk u v,
          q.IsInducedPath ∧ (Real.logb 2 (n : ℝ)) ^ c ≤ (q.support.length : ℝ)

/-- Definitional expansion of `EsperetLemoineMaffrayAt`. -/
theorem esperetLemoineMaffrayAt_def.{u} (k : ℕ) :
    EsperetLemoineMaffrayAt.{u} k =
      (∃ c : ℝ, 0 < c ∧
        ∀ (V : Type u) [Fintype V] (G : SimpleGraph V), G.IsDegenerate k →
          ∀ n : ℕ, 1 ≤ n →
            (∃ u v : V, ∃ p : G.Walk u v, p.IsPath ∧ p.support.length = n) →
            ∃ u v : V, ∃ q : G.Walk u v,
              q.IsInducedPath ∧ (Real.logb 2 (n : ℝ)) ^ c ≤ (q.support.length : ℝ)) := by
  dsimp [EsperetLemoineMaffrayAt]

/-- Characterization of `EsperetLemoineMaffrayAt`. -/
theorem esperetLemoineMaffrayAt_iff.{u} (k : ℕ) :
    EsperetLemoineMaffrayAt.{u} k ↔
      ∃ c : ℝ, 0 < c ∧
        ∀ (V : Type u) [Fintype V] (G : SimpleGraph V), G.IsDegenerate k →
          ∀ n : ℕ, 1 ≤ n →
            (∃ u v : V, ∃ p : G.Walk u v, p.IsPath ∧ p.support.length = n) →
            ∃ u v : V, ∃ q : G.Walk u v,
              q.IsInducedPath ∧ (Real.logb 2 (n : ℝ)) ^ c ≤ (q.support.length : ℝ) := by
  rw [esperetLemoineMaffrayAt_def]

/-- The Esperet–Lemoine–Maffray conjecture (`conj:esp`, Esperet–Lemoine–Maffray 2017,
Conjecture 1.1): `EsperetLemoineMaffrayAt k` holds for every `k : ℕ`. -/
def EsperetLemoineMaffrayConjecture.{u} : Prop :=
  ∀ k : ℕ, EsperetLemoineMaffrayAt.{u} k

/-- Definitional expansion of `EsperetLemoineMaffrayConjecture`. -/
theorem esperetLemoineMaffrayConjecture_def.{u} :
    EsperetLemoineMaffrayConjecture.{u} = (∀ k : ℕ, EsperetLemoineMaffrayAt.{u} k) := by
  dsimp [EsperetLemoineMaffrayConjecture]

/-- Characterization of `EsperetLemoineMaffrayConjecture`. -/
theorem esperetLemoineMaffrayConjecture_iff.{u} :
    EsperetLemoineMaffrayConjecture.{u} ↔ ∀ k : ℕ, EsperetLemoineMaffrayAt.{u} k := by
  rw [esperetLemoineMaffrayConjecture_def]

/-- Refutation of `EsperetLemoineMaffrayAt k` for every degeneracy parameter `k ≥ 2`. -/
theorem not_esperetLemoineMaffray_at_k.{u} {k : ℕ} (hk : 2 ≤ k) :
    ¬ EsperetLemoineMaffrayAt.{u} k := by
  rw [esperetLemoineMaffrayAt_iff]
  rintro ⟨c, hc, hbound⟩
  obtain ⟨m₀, hm₀⟩ := exists_nat_one_div_lt hc
  let m : ℕ := m₀ + 1
  have hm_pos : 1 ≤ m := Nat.succ_pos m₀
  have hm_cast : (1 : ℝ) / (m : ℝ) ≤ c := by
    dsimp only [m]
    rw [Nat.cast_add, Nat.cast_one]
    exact hm₀.le
  let C : ℕ := 12719 * m ^ 2
  let t : ℕ := max 10 (C + 1)
  have ht10 : 10 ≤ t := le_max_left 10 (C + 1)
  have hCt : C < t := lt_of_lt_of_le (Nat.lt_succ_self C) (le_max_right 10 (C + 1))
  let l : ℕ := m * t
  have hl : 1 ≤ l := Nat.mul_pos hm_pos (by omega)
  have hlt_pow : 12719 * l ^ 2 < 2 ^ t := by
    have hmul_sq : 12719 * l ^ 2 = C * t ^ 2 := by
      dsimp only [C, l]
      rw [mul_pow, ← Nat.mul_assoc]
    have ht2 : 0 < t ^ 2 := Nat.pow_pos (by omega)
    have h1 : C * t ^ 2 < t * t ^ 2 := Nat.mul_lt_mul_of_pos_right hCt ht2
    have h2 : t * t ^ 2 = t ^ 3 := (pow_succ' t 2).symm
    have h3 : t ^ 3 < 2 ^ t := cube_lt_two_pow_of_ten_le ht10
    omega
  let V : Type u := ULift.{u} (BlowUpVertex (intervalHeight l))
  let G : SimpleGraph V := (graph l).comap ULift.down
  obtain ⟨hdeg2, hpath, hind⟩ := ulift_walk_bounds.{u} (l := l) hl
  have hn1 : 1 ≤ Fintype.card V := by
    rw [Fintype.card_ulift]
    have hpow := card_blowUpVertex_ge hl
    have hp1 : 1 ≤ 2 ^ (2 ^ (l + 1)) := Nat.one_le_two_pow
    omega
  obtain ⟨u, v, q, hq_ind, hq_lb⟩ :=
    hbound V G (hdeg2.mono hk) (Fintype.card V) hn1 hpath
  have hq_ub_nat : q.support.length ≤ 12719 * l ^ 2 := hind u v q hq_ind
  have hq_ub : (q.support.length : ℝ) < (2 : ℝ) ^ t := by
    have hlt_real : ((12719 * l ^ 2 : ℕ) : ℝ) < ((2 ^ t : ℕ) : ℝ) := by exact_mod_cast hlt_pow
    have hle_real : (q.support.length : ℝ) ≤ ((12719 * l ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast hq_ub_nat
    have hpow_cast : ((2 ^ t : ℕ) : ℝ) = (2 : ℝ) ^ t := by
      rw [Nat.cast_pow, Nat.cast_ofNat]
    rw [← hpow_cast]
    exact hle_real.trans_lt hlt_real
  have hlog_ge : (2 : ℝ) ^ l ≤ Real.logb 2 (Fintype.card V : ℝ) := by
    rw [Fintype.card_ulift]
    have h1 : ((2 ^ (l + 1) : ℕ) : ℝ) ≤
        Real.logb 2 (Fintype.card (BlowUpVertex (intervalHeight l)) : ℝ) := by
      rw [← logb_two_two_pow_nat (2 ^ (l + 1))]
      exact Real.logb_le_logb_of_le one_lt_two_real (by positivity)
        (card_blowUpVertex_ge_real hl)
    have h2 : (2 : ℝ) ^ l ≤ ((2 ^ (l + 1) : ℕ) : ℝ) := by
      have hnat : 2 ^ l ≤ 2 ^ (l + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ l)
      exact_mod_cast hnat
    exact h2.trans h1
  have hrpow1 : ((2 : ℝ) ^ l) ^ c ≤ (Real.logb 2 (Fintype.card V : ℝ)) ^ c :=
    Real.rpow_le_rpow (by positivity) hlog_ge hc.le
  have hrpow2 : ((2 : ℝ) ^ l) ^ ((1 : ℝ) / (m : ℝ)) ≤ ((2 : ℝ) ^ l) ^ c := by
    have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ l := by exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ l)
    exact Real.rpow_le_rpow_of_exponent_le h1_le hm_cast
  have hrpow_eq : ((2 : ℝ) ^ l) ^ ((1 : ℝ) / (m : ℝ)) = (2 : ℝ) ^ t := by
    have hl_eq : (2 : ℝ) ^ l = ((2 : ℝ) ^ t) ^ m := by
      dsimp only [l]
      rw [← pow_mul, Nat.mul_comm t m]
    have hm_pos_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    rw [hl_eq, ← Real.rpow_natCast ((2 : ℝ) ^ t) m, ← Real.rpow_mul (by positivity),
      one_div, mul_inv_cancel₀ hm_pos_real.ne', Real.rpow_one]
  have hcontra : (2 : ℝ) ^ t ≤ (q.support.length : ℝ) := by
    calc (2 : ℝ) ^ t = ((2 : ℝ) ^ l) ^ ((1 : ℝ) / (m : ℝ)) := hrpow_eq.symm
      _ ≤ ((2 : ℝ) ^ l) ^ c := hrpow2
      _ ≤ (Real.logb 2 (Fintype.card V : ℝ)) ^ c := hrpow1
      _ ≤ (q.support.length : ℝ) := hq_lb
  exact not_lt_of_ge hcontra hq_ub

/-- Disproof of the Esperet–Lemoine–Maffray conjecture (`conj:esp`). -/
theorem not_esperetLemoineMaffrayConjecture.{u} : ¬ EsperetLemoineMaffrayConjecture.{u} :=
  fun h ↦ not_esperetLemoineMaffray_at_k.{u} (k := 2) le_rfl (h 2)

end Papers.arxiv_2304_09679
