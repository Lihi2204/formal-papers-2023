module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac M. Sonin, "Symmetric Case of Locks,
   Bombs and Testing Model", arXiv:2307.01810 (v1), https://arxiv.org/abs/2307.01810. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_01810.KeyRatio

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetric LBT Model: Lemma 4, Advantage Levels, $d$-UAP Strategies, and Lemma 5

This module formalizes the first part of Section 4 of Isaac M. Sonin's
*"Symmetric Case of Locks, Bombs and Testing Model"* (`arXiv:2307.01810v1`):

- **Lemma 4 (`\label{Lem4}`, `\ref{ws}`)**: representation of conditional expected destruction
  `symSignalDamage` through $p^+(x) [r(x) \sum_{i \in B^-(s)} p(u_i) + \sum_{i \in B^+(s)} p(u_i)]$
  and invariance under permutations preserving $B^-(s)$ and $B^+(s)$.
- **Advantage level and $d$-UAP allocations**: `advLevel` ($d(x) = \min \{i \ge 1 : r(x) q^i < 1\}$,
  `\ref{dx}`), `UAPTuple` ($T(x, m) = (l^-, e^-, l^+, e^+)$), `uapTuple`, canonical allocation
  `uapAlloc`, and strategy `uapStrategy`.
- **Single-bomb transfer and Lemma 5**: `transferAlloc` and the proof that any
  optimal allocation places bomb counts differing by at most $1$ across boxes with the same test
  sign (`lem5_optimal_diff_le_one`).

## Main declarations

- `Papers.arxiv_2307_01810.symSignalDamage`, `Papers.arxiv_2307_01810.IsOptimalAt`,
  `Papers.arxiv_2307_01810.expectedDamage_le_iff_isOptimalAt`,
  `Papers.arxiv_2307_01810.lem4_symSignalDamage_eq`,
  `Papers.arxiv_2307_01810.lem4_symSignalDamage_perm_eq`.
- `Papers.arxiv_2307_01810.advLevel`, `Papers.arxiv_2307_01810.UAPTuple`,
  `Papers.arxiv_2307_01810.uapTuple`, `Papers.arxiv_2307_01810.uapAlloc`,
  `Papers.arxiv_2307_01810.uapStrategy`.
- `Papers.arxiv_2307_01810.transferAlloc`,
  `Papers.arxiv_2307_01810.lem5_optimal_diff_le_one`.

## Source correspondence

Source file: `main.tex` (`arXiv:2307.01810v1`):

- Lemma 4: `lem4_symSignalDamage_eq`,
  `lem4_symSignalDamage_perm_eq`.
- Advantage level and $T(x, m)$: `advLevel`, `UAPTuple`, `uapTuple`, `uapAlloc`,
  `uapStrategy`.
- Lemma 5 (`\label{Lem5}`, `main.tex:1070-1072, 1321-1328`): `lem5_optimal_diff_le_one`.

## Formalization Notes

None for Lemma 4 or Lemma 5 (Lemma 6 and Theorem 1, together with their Case-1 disproofs and
repairs, appear in `Papers.arxiv_2307_01810.Theorem1`).
-/

public section

open scoped BigOperators ENNReal ProbabilityTheory

namespace Papers.arxiv_2307_01810

section Lemma4AndOptimality

/-- Conditional expected destruction $w^\varphi(s, x, m)$ under the S-LBT uniform prior $\pi_*$
and unit site costs $c_i = 1$. -/
noncomputable def symSignalDamage {n k : ℕ} (hk : k ≤ n) (a b p : ℝ) (s : Signal n)
    (u : Fin n → ℕ) : ℝ :=
  signalDamage (uniformPrior hk) (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ 1) p s u

lemma symSignalDamage_def {n k : ℕ} (hk : k ≤ n) (a b p : ℝ) (s : Signal n) (u : Fin n → ℕ) :
    symSignalDamage hk a b p s u =
      ∑ i : Fin n,
        posteriorUnlocked (uniformPrior hk) (fun _ ↦ a) (fun _ ↦ b) i s *
          explosionProb p (u i) := by
  simp [symSignalDamage, signalDamage_def]

lemma priorSignalProb_uniform_pos {n k : ℕ} (hk : k ≤ n) {a b : ℝ}
    (ha : a ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 1) (s : Signal n) :
    0 < priorSignalProb (uniformPrior hk) (fun _ ↦ a) (fun _ ↦ b) s := by
  have ha0 : a ∈ Set.Icc 0 1 := ⟨ha.1.le, ha.2.le⟩
  have hb0 : b ∈ Set.Icc 0 1 := ⟨hb.1.le, hb.2.le⟩
  have h1 := prop1_priorSignalProb (uniformPrior hk) (fun _ ↦ a) (fun _ ↦ b)
    (fun _ ↦ ha0) (fun _ ↦ hb0) s
  have h2 := prop4_signal_inter_minusCount hk a b ha0 hb0 s
  have h12 : priorSignalProb (uniformPrior hk) (fun _ ↦ a) (fun _ ↦ b) s =
      poissonBinomProb n k a b (minusCount s) / (n.choose (minusCount s) : ℝ) := by
    rw [priorSignalProb_def, ← h1]
    simpa [symJointPMF_def] using h2
  rw [h12]
  exact div_pos (poissonBinomProb_pos hk (minusCount_le s) ha hb)
    (Nat.cast_pos.mpr (Nat.choose_pos (minusCount_le s)))

/-- **Lemma 4, representation (`\ref{ws}`)**: for $k < n$, $0 < N(s) < n$, and $a, b \in (0, 1)$,
$w(s, x) = p^+(x) [r(x) \sum_{i \in B^-(s)} p(u_i) + \sum_{i \in B^+(s)} p(u_i)]$. -/
theorem lem4_symSignalDamage_eq {n k : ℕ} (hk : k < n) {a b : ℝ}
    (ha : a ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 1) (p : ℝ) (s : Signal n)
    (hx0 : 0 < minusCount s) (hxn : minusCount s < n) (u : Fin n → ℕ) :
    symSignalDamage hk.le a b p s u =
      pPlus n k a b (minusCount s) *
        (keyRatio n k a b (minusCount s) *
            (∑ i : Fin n with s i = false, explosionProb p (u i)) +
          ∑ i : Fin n with s i = true, explosionProb p (u i)) := by
  let ha0 : a ∈ Set.Icc 0 1 := ⟨ha.1.le, ha.2.le⟩
  let hb0 : b ∈ Set.Icc 0 1 := ⟨hb.1.le, hb.2.le⟩
  rw [symSignalDamage_def,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ s i = false)]
  have hfalse : ∑ i : Fin n with s i = false,
        posteriorUnlocked (uniformPrior hk.le) (fun _ ↦ a) (fun _ ↦ b) i s *
          explosionProb p (u i) =
      pPlus n k a b (minusCount s) * keyRatio n k a b (minusCount s) *
        ∑ i : Fin n with s i = false, explosionProb p (u i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [lem2_pMinus_eq_posteriorUnlocked hk.le a b ha0 hb0 i s hi,
      lem2_pMinus_eq_keyRatio_mul_pPlus hk hx0 hxn ha hb, mul_comm (keyRatio _ _ _ _ _)]
  have htrue : ∑ i : Fin n with ¬ s i = false,
        posteriorUnlocked (uniformPrior hk.le) (fun _ ↦ a) (fun _ ↦ b) i s *
          explosionProb p (u i) =
      pPlus n k a b (minusCount s) * ∑ i : Fin n with s i = true, explosionProb p (u i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr (by ext i; simp [Bool.not_eq_false]) fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [lem2_pPlus_eq_posteriorUnlocked hk.le a b ha0 hb0 i s hi]
  rw [hfalse, htrue]
  ring

/-- Boundary damage formula when $N(s) = 0$ or $N(s) = n$:
$w(s) = \frac{n - k}{n} \sum_{i=1}^n p(u_i)$. -/
theorem symSignalDamage_eq_zero_or_n {n k : ℕ} (hk : k ≤ n) {a b : ℝ}
    (ha : a ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 1) (p : ℝ) (s : Signal n)
    (hx : minusCount s = 0 ∨ minusCount s = n) (u : Fin n → ℕ) :
    symSignalDamage hk a b p s u =
      ((n - k : ℕ) : ℝ) / n * ∑ i : Fin n, explosionProb p (u i) := by
  have hs := (priorSignalProb_uniform_pos hk ha hb s).ne'
  rw [symSignalDamage_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [posteriorUnlocked_uniform_eq_zero_or_n hk a b s hx hs i]

/-- **Lemma 4, permutation invariance**: any permutation of bomb counts within
the minus boxes $B^-(s)$ and within the plus boxes $B^+(s)$ preserves expected destruction. -/
theorem lem4_symSignalDamage_perm_eq {n k : ℕ} (hk : k ≤ n) {a b : ℝ}
    (ha : a ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 1) (p : ℝ) (s : Signal n)
    (τ : Equiv.Perm (Fin n)) (hτ : ∀ i : Fin n, s (τ i) = s i) (u : Fin n → ℕ) :
    symSignalDamage hk a b p s (fun i ↦ u (τ i)) = symSignalDamage hk a b p s u := by
  have hpos := (priorSignalProb_uniform_pos hk ha hb s).ne'
  have hconst : ∀ i : Fin n,
      posteriorUnlocked (uniformPrior hk) (fun _ ↦ a) (fun _ ↦ b) (τ i) s =
        posteriorUnlocked (uniformPrior hk) (fun _ ↦ a) (fun _ ↦ b) i s := by
    intro i
    by_cases h0 : minusCount s = 0
    · rw [posteriorUnlocked_uniform_eq_zero_or_n hk a b s (Or.inl h0) hpos (τ i),
        posteriorUnlocked_uniform_eq_zero_or_n hk a b s (Or.inl h0) hpos i]
    · by_cases hn : minusCount s = n
      · rw [posteriorUnlocked_uniform_eq_zero_or_n hk a b s (Or.inr hn) hpos (τ i),
          posteriorUnlocked_uniform_eq_zero_or_n hk a b s (Or.inr hn) hpos i]
      · have hx0 : 0 < minusCount s := Nat.pos_of_ne_zero h0
        have hxn : minusCount s < n := lt_of_le_of_ne (minusCount_le s) hn
        have ha0 : a ∈ Set.Icc 0 1 := ⟨ha.1.le, ha.2.le⟩
        have hb0 : b ∈ Set.Icc 0 1 := ⟨hb.1.le, hb.2.le⟩
        cases hsi : s i
        · have hτi : s (τ i) = false := (hτ i).trans hsi
          rw [lem2_pMinus_eq_posteriorUnlocked hk a b ha0 hb0 (τ i) s hτi,
            lem2_pMinus_eq_posteriorUnlocked hk a b ha0 hb0 i s hsi]
        · have hτi : s (τ i) = true := (hτ i).trans hsi
          rw [lem2_pPlus_eq_posteriorUnlocked hk a b ha0 hb0 (τ i) s hτi,
            lem2_pPlus_eq_posteriorUnlocked hk a b ha0 hb0 i s hsi]
  rw [symSignalDamage_def, symSignalDamage_def]
  refine Fintype.sum_equiv τ _ _ fun i ↦ ?_
  rw [hconst i]

/-- Pointwise optimality predicate at signal $s$: `u : Alloc n m` maximizes `symSignalDamage`
among all $m$-bomb allocations. -/
def IsOptimalAt {n k m : ℕ} (hk : k ≤ n) (a b p : ℝ) (s : Signal n) (u : Alloc n m) : Prop :=
  ∀ v : Alloc n m,
    symSignalDamage hk a b p s (fun i ↦ (v.1 i : ℕ)) ≤
      symSignalDamage hk a b p s (fun i ↦ (u.1 i : ℕ))

lemma isOptimalAt_def {n k m : ℕ} (hk : k ≤ n) (a b p : ℝ) (s : Signal n) (u : Alloc n m) :
    IsOptimalAt hk a b p s u =
      (∀ v : Alloc n m,
        symSignalDamage hk a b p s (fun i ↦ (v.1 i : ℕ)) ≤
          symSignalDamage hk a b p s (fun i ↦ (u.1 i : ℕ))) := by
  rw [IsOptimalAt]

/-- Global strategy optimality equivalence: under $a, b \in (0, 1)$, $\varphi$ maximizes
`expectedDamage` under $\pi_*$ iff $\varphi(s)$ satisfies `IsOptimalAt` for every $s$. -/
theorem expectedDamage_le_iff_isOptimalAt {n k m : ℕ} (hk : k ≤ n) {a b : ℝ}
    (ha : a ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 1) (p : ℝ) (φ : Signal n → Alloc n m) :
    (∀ ψ : Signal n → Alloc n m,
        expectedDamage (uniformPrior hk) (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ 1) p ψ ≤
          expectedDamage (uniformPrior hk) (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ 1) p φ) ↔
      ∀ s : Signal n, IsOptimalAt hk a b p s (φ s) := by
  constructor
  · intro hopt s v
    let ψ : Signal n → Alloc n m := fun s' ↦ if s' = s then v else φ s'
    have hle := hopt ψ
    have hsig_eq : ∀ (ψ' : Signal n → Alloc n m) (s' : Signal n),
        signalDamage (uniformPrior hk) (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ 1) p s'
          (fun i ↦ ((ψ' s').1 i : ℕ)) =
          symSignalDamage hk a b p s' (fun i ↦ ((ψ' s').1 i : ℕ)) := fun _ _ ↦ rfl
    simp only [expectedDamage_def, hsig_eq] at hle
    have hsplit_ψ : ∑ s' : Signal n,
          priorSignalProb (uniformPrior hk) (fun _ ↦ a) (fun _ ↦ b) s' *
            symSignalDamage hk a b p s' (fun i ↦ ((ψ s').1 i : ℕ)) =
        priorSignalProb (uniformPrior hk) (fun _ ↦ a) (fun _ ↦ b) s *
            symSignalDamage hk a b p s (fun i ↦ (v.1 i : ℕ)) +
          ∑ s' ∈ Finset.univ.erase s,
            priorSignalProb (uniformPrior hk) (fun _ ↦ a) (fun _ ↦ b) s' *
              symSignalDamage hk a b p s' (fun i ↦ ((φ s').1 i : ℕ)) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s)]
      congr 1
      · simp [ψ]
      · refine Finset.sum_congr rfl fun s' hs' ↦ ?_
        have hne : s' ≠ s := (Finset.mem_erase.mp hs').1
        simp [ψ, hne]
    have hsplit_φ : ∑ s' : Signal n,
          priorSignalProb (uniformPrior hk) (fun _ ↦ a) (fun _ ↦ b) s' *
            symSignalDamage hk a b p s' (fun i ↦ ((φ s').1 i : ℕ)) =
        priorSignalProb (uniformPrior hk) (fun _ ↦ a) (fun _ ↦ b) s *
            symSignalDamage hk a b p s (fun i ↦ ((φ s).1 i : ℕ)) +
          ∑ s' ∈ Finset.univ.erase s,
            priorSignalProb (uniformPrior hk) (fun _ ↦ a) (fun _ ↦ b) s' *
              symSignalDamage hk a b p s' (fun i ↦ ((φ s').1 i : ℕ)) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s)]
    rw [hsplit_ψ, hsplit_φ, add_le_add_iff_right] at hle
    exact le_of_mul_le_mul_left hle (priorSignalProb_uniform_pos hk ha hb s)
  · intro hopt ψ
    simp only [expectedDamage_def]
    exact Finset.sum_le_sum fun s _ ↦
      mul_le_mul_of_nonneg_left (hopt s (ψ s)) (priorSignalProb_uniform_pos hk ha hb s).le

end Lemma4AndOptimality

section AdvantageLevelAndUAP

/-- Advantage level $d(x) = \min \{i \ge 1 : r_{n,k}(x) (1 - p)^i < 1\}$ (`\ref{dx}`),
equal to $1$ when $p = 1$. -/
noncomputable def advLevel (n k : ℕ) (a b p : ℝ) (x : ℕ) : ℕ :=
  max 1 (sInf {i : ℕ | 1 ≤ i ∧ keyRatio n k a b x * (1 - p) ^ i < 1})

lemma advLevel_def (n k : ℕ) (a b p : ℝ) (x : ℕ) :
    advLevel n k a b p x =
      max 1 (sInf {i : ℕ | 1 ≤ i ∧ keyRatio n k a b x * (1 - p) ^ i < 1}) := by
  rw [advLevel]

lemma exists_advLevel {n k x : ℕ} {a b p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∃ i : ℕ, 1 ≤ i ∧ keyRatio n k a b x * (1 - p) ^ i < 1 := by
  by_cases hp_eq : p = 1
  · subst hp_eq
    exact ⟨1, le_rfl, by norm_num⟩
  · have hq0 : 0 ≤ 1 - p := by linarith
    have hq1 : 1 - p < 1 := by linarith
    rcases le_or_gt (keyRatio n k a b x) 0 with hr0 | hr_pos
    · exact ⟨1, le_rfl,
        (mul_nonpos_of_nonpos_of_nonneg hr0 (pow_nonneg hq0 1)).trans_lt zero_lt_one⟩
    · obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos zero_lt_one hr_pos) hq1
      refine ⟨N + 1, Nat.le_add_left 1 N, ?_⟩
      have hpow : (1 - p) ^ (N + 1) ≤ (1 - p) ^ N :=
        pow_le_pow_of_le_one hq0 hq1.le (Nat.le_succ N)
      have hmul := mul_lt_mul_of_pos_left (hpow.trans_lt hN) hr_pos
      rwa [mul_div_cancel₀ _ hr_pos.ne'] at hmul

lemma advLevel_pos (n k : ℕ) (a b p : ℝ) (x : ℕ) : 1 ≤ advLevel n k a b p x := by
  rw [advLevel_def]
  exact le_max_left 1 _

lemma advLevel_mul_pow_lt_one {n k x : ℕ} {a b p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    keyRatio n k a b x * (1 - p) ^ advLevel n k a b p x < 1 := by
  have hex : ({i : ℕ | 1 ≤ i ∧ keyRatio n k a b x * (1 - p) ^ i < 1}).Nonempty :=
    exists_advLevel hp0 hp1
  have hmem := Nat.sInf_mem hex
  rw [advLevel_def, max_eq_right hmem.1]
  exact hmem.2

lemma one_le_advLevel_mul_pow_pred {n k x : ℕ} (hk1 : 1 ≤ k) (hk : k < n) (hx0 : 0 < x)
    (hxn : x < n) {a b p : ℝ} (ha : a ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 1) (hab : 1 < a + b)
    (hp0 : 0 < p) (hp1 : p ≤ 1) :
    1 ≤ keyRatio n k a b x * (1 - p) ^ (advLevel n k a b p x - 1) := by
  have hex : ({i : ℕ | 1 ≤ i ∧ keyRatio n k a b x * (1 - p) ^ i < 1}).Nonempty :=
    exists_advLevel hp0 hp1
  have hmem := Nat.sInf_mem hex
  set d := sInf {i : ℕ | 1 ≤ i ∧ keyRatio n k a b x * (1 - p) ^ i < 1}
  rw [advLevel_def, max_eq_right hmem.1]
  rcases eq_or_lt_of_le hmem.1 with hd_eq | hd_gt
  · rw [← hd_eq, Nat.sub_self, pow_zero, mul_one]
    exact (lem2_keyRatio_gt_one_of_add_gt_one hk1 hk hx0 hxn ha hb hab).le
  · by_contra hlt
    push Not at hlt
    have hmem' : d - 1 ∈ {i : ℕ | 1 ≤ i ∧ keyRatio n k a b x * (1 - p) ^ i < 1} :=
      ⟨by omega, hlt⟩
    have hle := Nat.sInf_le hmem'
    change d ≤ d - 1 at hle
    omega

lemma advLevel_eq_of {n k x d : ℕ} {a b p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hd1 : 1 ≤ d)
    (hlt : keyRatio n k a b x * (1 - p) ^ d < 1)
    (hge : 1 ≤ keyRatio n k a b x * (1 - p) ^ (d - 1)) :
    advLevel n k a b p x = d := by
  let S : Set ℕ := {i : ℕ | 1 ≤ i ∧ keyRatio n k a b x * (1 - p) ^ i < 1}
  have hmem : d ∈ S := ⟨hd1, hlt⟩
  have hle : sInf S ≤ d := Nat.sInf_le hmem
  have hq0 : 0 ≤ 1 - p := by linarith
  have hr_pos : 0 < keyRatio n k a b x := by
    by_contra hr0
    push Not at hr0
    have hnonpos := mul_nonpos_of_nonpos_of_nonneg hr0 (pow_nonneg hq0 (d - 1))
    linarith
  have hge_sInf : d ≤ sInf S := by
    refine le_csInf ⟨d, hmem⟩ fun m hm ↦ ?_
    by_contra hmd
    have hmd1 : m ≤ d - 1 := by omega
    have hpow : (1 - p) ^ (d - 1) ≤ (1 - p) ^ m :=
      pow_le_pow_of_le_one hq0 (by linarith) hmd1
    have hmul := mul_le_mul_of_nonneg_left hpow hr_pos.le
    linarith [hm.2]
  have hs_eq : sInf S = d := le_antisymm hle hge_sInf
  rw [advLevel_def]
  change max 1 (sInf S) = d
  rw [hs_eq, max_eq_right hd1]

/-- Tuple $T(x, m) = (l^-, e^-, l^+, e^+)$ describing a $d$-UAP allocation. -/
structure UAPTuple where
  /-- Complete layers in minus boxes. -/
  lMinus : ℕ
  /-- Extra bombs in incomplete minus layer. -/
  eMinus : ℕ
  /-- Complete layers in plus boxes. -/
  lPlus : ℕ
  /-- Extra bombs in incomplete plus layer. -/
  ePlus : ℕ
  deriving DecidableEq, Repr

/-- Canonical $d$-UAP tuple $T(x, m) = (l^-, e^-, l^+, e^+)$ (`main.tex:1013-1016, 1098-1099`). -/
def uapTuple (n x d m : ℕ) : UAPTuple :=
  if x = 0 then ⟨0, 0, m / n, m % n⟩
  else if n ≤ x then ⟨m / n, m % n, 0, 0⟩
  else if m ≤ x * d then ⟨m / x, m % x, 0, 0⟩
  else
    let r := m - x * d
    let q := r / n
    let rem := r % n
    if rem < n - x then ⟨d + q, 0, q, rem⟩
    else ⟨d + q, rem - (n - x), q + 1, 0⟩

lemma uapTuple_def (n x d m : ℕ) :
    uapTuple n x d m =
      if x = 0 then ⟨0, 0, m / n, m % n⟩
      else if n ≤ x then ⟨m / n, m % n, 0, 0⟩
      else if m ≤ x * d then ⟨m / x, m % x, 0, 0⟩
      else
        let r := m - x * d
        let q := r / n
        let rem := r % n
        if rem < n - x then ⟨d + q, 0, q, rem⟩
        else ⟨d + q, rem - (n - x), q + 1, 0⟩ := by
  rw [uapTuple]

lemma uapTuple_sum {n x d m : ℕ} (hx : x ≤ n) :
    let T := uapTuple n x d m
    T.lMinus * x + T.eMinus + (T.lPlus * (n - x) + T.ePlus) = m := by
  dsimp only [uapTuple]
  split_ifs with hx0 hnx hm hrem <;> dsimp only
  · subst hx0; simp only [mul_zero, add_zero, Nat.sub_zero, zero_add]
    have hdiv := Nat.div_add_mod m n; linarith
  · have hxn : x = n := le_antisymm hx hnx
    subst hxn
    simp only [Nat.sub_self, mul_zero, add_zero]
    have hdiv := Nat.div_add_mod m x; linarith
  · simp only [zero_mul, add_zero]
    have hdiv := Nat.div_add_mod m x; linarith
  · have hdiv := Nat.div_add_mod (m - x * d) n
    have hsub : x + (n - x) = n := by omega
    have h1 : (d + (m - x * d) / n) * x + 0 + ((m - x * d) / n * (n - x) + (m - x * d) % n) =
        x * d + (n * ((m - x * d) / n) + (m - x * d) % n) := by
      calc (d + (m - x * d) / n) * x + 0 + ((m - x * d) / n * (n - x) + (m - x * d) % n)
          = x * d + ((m - x * d) / n * (x + (n - x)) + (m - x * d) % n) := by ring
        _ = x * d + (n * ((m - x * d) / n) + (m - x * d) % n) := by rw [hsub]; ring
    rw [h1, hdiv]
    omega
  · have hdiv := Nat.div_add_mod (m - x * d) n
    have hsub : x + (n - x) = n := by omega
    have hrem_ge : n - x ≤ (m - x * d) % n := Nat.le_of_not_lt hrem
    have hlt_m : x * d < m := Nat.lt_of_not_ge hm
    have hrem_eq : (m - x * d) % n - (n - x) + (n - x) = (m - x * d) % n :=
      Nat.sub_add_cancel hrem_ge
    calc (d + (m - x * d) / n) * x + ((m - x * d) % n - (n - x)) +
          (((m - x * d) / n + 1) * (n - x) + 0)
        = x * d + (m - x * d) / n * (x + (n - x)) +
            (((m - x * d) % n - (n - x)) + (n - x)) := by ring
      _ = x * d + (n * ((m - x * d) / n) + (m - x * d) % n) := by rw [hsub, hrem_eq]; ring
      _ = x * d + (m - x * d) := by rw [hdiv]
      _ = m := Nat.add_sub_of_le hlt_m.le

lemma uapTuple_bounds {n x d m : ℕ} (hn : 0 < n) (hx : x ≤ n) :
    let T := uapTuple n x d m
    (x = 0 → T.lMinus = 0 ∧ T.eMinus = 0 ∧ T.ePlus < n) ∧
    (x = n → T.lPlus = 0 ∧ T.ePlus = 0 ∧ T.eMinus < n) ∧
    (0 < x → x < n →
      T.eMinus < x ∧ T.ePlus < n - x ∧ T.eMinus * T.ePlus = 0 ∧
      (m ≤ x * d → T.lPlus = 0 ∧ T.ePlus = 0 ∧
        (0 < T.eMinus → T.lMinus + 1 ≤ d) ∧ (T.eMinus = 0 → T.lMinus ≤ d)) ∧
      (x * d < m →
        (0 < T.ePlus → T.eMinus = 0 ∧ T.lMinus = T.lPlus + d) ∧
        (T.ePlus = 0 → 1 ≤ T.lPlus ∧
          (T.eMinus = 0 ∧ T.lMinus = T.lPlus + d ∨ T.lMinus + 1 = T.lPlus + d)))) := by
  dsimp only [uapTuple]
  split_ifs with hx0 hnx hm hrem <;> dsimp only
  · subst hx0
    refine ⟨fun _ ↦ ⟨rfl, rfl, Nat.mod_lt m hn⟩, fun h ↦ absurd h.symm hn.ne',
      fun h _ ↦ absurd h (lt_irrefl 0)⟩
  · have hxn : x = n := le_antisymm hx hnx
    refine ⟨fun h ↦ absurd h hx0, fun _ ↦ ⟨rfl, rfl, Nat.mod_lt m hn⟩,
      fun _ h ↦ absurd h (not_lt_of_ge hnx)⟩
  · have hxpos : 0 < x := Nat.pos_of_ne_zero hx0
    have hxn : x < n := Nat.lt_of_not_ge hnx
    refine ⟨fun h ↦ absurd h hx0, fun h ↦ absurd h hxn.ne, fun _ _ ↦ ?_⟩
    refine ⟨Nat.mod_lt m hxpos, by omega, mul_zero _, ?_, fun hlt ↦ absurd hlt (not_lt_of_ge hm)⟩
    intro _
    refine ⟨rfl, rfl, fun hmod ↦ ?_, fun _ ↦ ?_⟩
    · have hdiv := Nat.div_add_mod m x
      have hlt : m / x * x < d * x := by nlinarith
      exact (Nat.lt_of_mul_lt_mul_right hlt).succ_le
    · have hdiv := Nat.div_add_mod m x
      have hle : m / x * x ≤ d * x := by nlinarith
      exact Nat.le_of_mul_le_mul_right hle hxpos
  · have hxpos : 0 < x := Nat.pos_of_ne_zero hx0
    have hxn : x < n := Nat.lt_of_not_ge hnx
    have hlt_m : x * d < m := Nat.lt_of_not_ge hm
    refine ⟨fun h ↦ absurd h hx0, fun h ↦ absurd h hxn.ne, fun _ _ ↦ ?_⟩
    refine ⟨hxpos, hrem, zero_mul _, fun hle ↦ absurd hle (not_le_of_gt hlt_m), fun _ ↦ ?_⟩
    refine ⟨fun _ ↦ ⟨rfl, by omega⟩, fun hrem0 ↦ ?_⟩
    have hdiv := Nat.div_add_mod (m - x * d) n
    have hq_pos : 1 ≤ (m - x * d) / n := by
      by_contra hq0
      have hq : (m - x * d) / n = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge hq0)
      rw [hq, hrem0, mul_zero, zero_add] at hdiv
      omega
    exact ⟨hq_pos, Or.inl ⟨rfl, by omega⟩⟩
  · have hxpos : 0 < x := Nat.pos_of_ne_zero hx0
    have hxn : x < n := Nat.lt_of_not_ge hnx
    have hlt_m : x * d < m := Nat.lt_of_not_ge hm
    have hrem_lt : (m - x * d) % n < n := Nat.mod_lt _ hn
    have hrem_ge : n - x ≤ (m - x * d) % n := Nat.le_of_not_lt hrem
    refine ⟨fun h ↦ absurd h hx0, fun h ↦ absurd h hxn.ne, fun _ _ ↦ ?_⟩
    refine ⟨by omega, by omega, mul_zero _, fun hle ↦ absurd hle (not_le_of_gt hlt_m), fun _ ↦ ?_⟩
    refine ⟨fun h0 ↦ absurd h0 (lt_irrefl 0), fun _ ↦ ⟨Nat.le_add_left 1 _, Or.inr (by omega)⟩⟩

end AdvantageLevelAndUAP


section UAPAllocAndLemma5

private lemma sum_filter_lt_card {n : ℕ} (k : ℕ) :
    ∀ (S : Finset (Fin n)), S.card = k → ∀ {M : Type*} [AddCommMonoid M] (f : ℕ → M),
      ∑ i ∈ S, f (S.filter fun j ↦ j < i).card = ∑ r ∈ Finset.range k, f r := by
  induction k with
  | zero =>
    intro S hS M _ f
    rw [Finset.card_eq_zero.mp hS]
    simp
  | succ k ih =>
    intro S hS M _ f
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    let m := S.max' hne
    let S' := S.erase m
    have hm_mem : m ∈ S := Finset.max'_mem S hne
    have hS'_card : S'.card = k := by
      rw [Finset.card_erase_of_mem hm_mem, hS]
      rfl
    have hS'_lt : ∀ j ∈ S', j < m := fun j hj ↦ by
      have hj_mem : j ∈ S := (Finset.mem_erase.mp hj).2
      have hj_ne : j ≠ m := (Finset.mem_erase.mp hj).1
      exact lt_of_le_of_ne (Finset.le_max' S j hj_mem) hj_ne
    have hsplit : ∑ i ∈ S, f (S.filter fun j ↦ j < i).card =
        (∑ i ∈ S', f (S.filter fun j ↦ j < i).card) + f (S.filter fun j ↦ j < m).card := by
      rw [← Finset.add_sum_erase S _ hm_mem, add_comm]
    have hfilt_m : (S.filter fun j ↦ j < m) = S' := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_erase, S']
      exact ⟨fun ⟨hj, hlt⟩ ↦ ⟨hlt.ne, hj⟩,
        fun ⟨hne', hj⟩ ↦ ⟨hj, hS'_lt j (Finset.mem_erase.mpr ⟨hne', hj⟩)⟩⟩
    have hfilt_i : ∀ i ∈ S', (S.filter fun j ↦ j < i) = (S'.filter fun j ↦ j < i) := by
      intro i hi
      ext j
      simp only [Finset.mem_filter, Finset.mem_erase, S']
      refine ⟨fun ⟨hj, hlt⟩ ↦ ⟨⟨fun hjm ↦ ?_, hj⟩, hlt⟩, fun ⟨⟨_, hj⟩, hlt⟩ ↦ ⟨hj, hlt⟩⟩
      subst hjm
      exact (lt_asymm hlt (hS'_lt i hi)).elim
    rw [hsplit, Finset.sum_congr rfl fun i hi ↦ by rw [hfilt_i i hi], hfilt_m, hS'_card,
      ih S' hS'_card f, Finset.sum_range_succ]

private lemma sum_filter_lt_card_eq {n : ℕ} (S : Finset (Fin n)) {M : Type*} [AddCommMonoid M]
    (f : ℕ → M) :
    ∑ i ∈ S, f (S.filter fun j ↦ j < i).card = ∑ r ∈ Finset.range S.card, f r :=
  sum_filter_lt_card S.card S rfl f

private lemma sum_range_ite_nat (c e a b : ℕ) (he : e ≤ c) :
    ∑ r ∈ Finset.range c, (if r < e then a else b) = e * a + (c - e) * b := by
  have hsplit : ∑ r ∈ Finset.range c, (if r < e then a else b) =
      (∑ r ∈ Finset.range e, (if r < e then a else b)) +
        ∑ r ∈ Finset.Ico e c, (if r < e then a else b) := by
    have h : Finset.range e ∪ Finset.Ico e c = Finset.range c := by
      ext r; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    rw [← Finset.sum_union (Finset.disjoint_left.mpr fun r hr1 hr2 ↦ by
      simp only [Finset.mem_range, Finset.mem_Ico] at hr1 hr2; omega), h]
  have h1 : ∑ r ∈ Finset.range e, (if r < e then a else b) = e * a := by
    rw [Finset.sum_congr rfl fun r hr ↦ ite_eq_left_iff.mpr fun h ↦
        absurd (Finset.mem_range.mp hr) h,
      Finset.sum_const, Finset.card_range, smul_eq_mul]
  have h2 : ∑ r ∈ Finset.Ico e c, (if r < e then a else b) = (c - e) * b := by
    rw [Finset.sum_congr rfl fun r hr ↦ ite_eq_right_iff.mpr fun h ↦ by
        simp only [Finset.mem_Ico] at hr; omega,
      Finset.sum_const, Nat.card_Ico, smul_eq_mul]
  rw [hsplit, h1, h2]

private lemma sum_range_ite_real (c e : ℕ) (a b : ℝ) (he : e ≤ c) :
    ∑ r ∈ Finset.range c, (if r < e then a else b) = (e : ℝ) * a + ((c - e : ℕ) : ℝ) * b := by
  have hsplit : ∑ r ∈ Finset.range c, (if r < e then a else b) =
      (∑ r ∈ Finset.range e, (if r < e then a else b)) +
        ∑ r ∈ Finset.Ico e c, (if r < e then a else b) := by
    have h : Finset.range e ∪ Finset.Ico e c = Finset.range c := by
      ext r; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    rw [← Finset.sum_union (Finset.disjoint_left.mpr fun r hr1 hr2 ↦ by
      simp only [Finset.mem_range, Finset.mem_Ico] at hr1 hr2; omega), h]
  have h1 : ∑ r ∈ Finset.range e, (if r < e then a else b) = (e : ℝ) * a := by
    rw [Finset.sum_congr rfl fun r hr ↦ ite_eq_left_iff.mpr fun h ↦
        absurd (Finset.mem_range.mp hr) h,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h2 : ∑ r ∈ Finset.Ico e c, (if r < e then a else b) = ((c - e : ℕ) : ℝ) * b := by
    rw [Finset.sum_congr rfl fun r hr ↦ ite_eq_right_iff.mpr fun h ↦ by
        simp only [Finset.mem_Ico] at hr; omega,
      Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  rw [hsplit, h1, h2]

/-- Raw bomb count per box associated with signal `s` and `UAPTuple` `T`. -/
def uapCount {n : ℕ} (s : Signal n) (T : UAPTuple) (i : Fin n) : ℕ :=
  if s i = false then
    let r := ((Finset.univ.filter fun j : Fin n ↦ s j = false).filter fun j ↦ j < i).card
    if r < T.eMinus then T.lMinus + 1 else T.lMinus
  else
    let r := ((Finset.univ.filter fun j : Fin n ↦ s j = true).filter fun j ↦ j < i).card
    if r < T.ePlus then T.lPlus + 1 else T.lPlus

lemma uapCount_def {n : ℕ} (s : Signal n) (T : UAPTuple) (i : Fin n) :
    uapCount s T i =
      if s i = false then
        let r := ((Finset.univ.filter fun j : Fin n ↦ s j = false).filter fun j ↦ j < i).card
        if r < T.eMinus then T.lMinus + 1 else T.lMinus
      else
        let r := ((Finset.univ.filter fun j : Fin n ↦ s j = true).filter fun j ↦ j < i).card
        if r < T.ePlus then T.lPlus + 1 else T.lPlus := by
  rw [uapCount]

lemma sum_uapCount_false {n : ℕ} (s : Signal n) (T : UAPTuple)
    {M : Type*} [AddCommMonoid M] (g : ℕ → M) :
    (∑ i : Fin n with s i = false, g (uapCount s T i)) =
      ∑ r ∈ Finset.range (minusCount s), g (if r < T.eMinus then T.lMinus + 1 else T.lMinus) := by
  let S := Finset.univ.filter fun j : Fin n ↦ s j = false
  have hS : S.card = minusCount s := (minusCount_def s).symm
  have hcong : ∑ i ∈ S, g (uapCount s T i) = ∑ i ∈ S,
      g (if (S.filter fun j ↦ j < i).card < T.eMinus then T.lMinus + 1 else T.lMinus) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hsi : s i = false := (Finset.mem_filter.mp hi).2
    simp only [uapCount_def, hsi, ↓reduceIte, S]
  rw [hcong, sum_filter_lt_card_eq S (fun c ↦ g (if c < T.eMinus then T.lMinus + 1 else T.lMinus)),
    hS]

lemma card_filter_true_eq {n : ℕ} (s : Signal n) :
    (Finset.univ.filter fun j : Fin n ↦ s j = true).card = n - minusCount s := by
  rw [minusCount_def]
  have hdisj : Disjoint (Finset.univ.filter fun j : Fin n ↦ s j = true)
      (Finset.univ.filter fun j : Fin n ↦ s j = false) := by
    rw [Finset.disjoint_filter]; intro j _ h1 h2; simp [h1] at h2
  have hunion : (Finset.univ.filter fun j : Fin n ↦ s j = true) ∪
      (Finset.univ.filter fun j : Fin n ↦ s j = false) = Finset.univ := by
    ext j; cases s j <;> simp
  have hsum := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ, Fintype.card_fin] at hsum
  omega

lemma sum_uapCount_true {n : ℕ} (s : Signal n) (T : UAPTuple)
    {M : Type*} [AddCommMonoid M] (g : ℕ → M) :
    (∑ i : Fin n with s i = true, g (uapCount s T i)) =
      ∑ r ∈ Finset.range (n - minusCount s),
        g (if r < T.ePlus then T.lPlus + 1 else T.lPlus) := by
  let S := Finset.univ.filter fun j : Fin n ↦ s j = true
  have hS : S.card = n - minusCount s := card_filter_true_eq s
  have hcong : ∑ i ∈ S, g (uapCount s T i) = ∑ i ∈ S,
      g (if (S.filter fun j ↦ j < i).card < T.ePlus then T.lPlus + 1 else T.lPlus) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hsi : s i = true := (Finset.mem_filter.mp hi).2
    simp only [uapCount_def, hsi, Bool.true_eq_false, ↓reduceIte, S]
  rw [hcong, sum_filter_lt_card_eq S (fun c ↦ g (if c < T.ePlus then T.lPlus + 1 else T.lPlus)),
    hS]

lemma sum_uapCount_eq {n d m : ℕ} (hn : 0 < n) (s : Signal n) :
    let T := uapTuple n (minusCount s) d m
    ∑ i : Fin n, uapCount s T i = m := by
  intro T
  have hx : minusCount s ≤ n := minusCount_le s
  have htb := uapTuple_bounds (d := d) (m := m) hn hx
  have heM : T.eMinus ≤ minusCount s := by
    rcases Nat.eq_zero_or_pos (minusCount s) with h0 | hpos
    · have h0' := htb.1 h0
      rw [h0'.2.1, h0]
    · rcases eq_or_lt_of_le hx with hxn | hlt
      · have hn' := htb.2.1 hxn
        exact hn'.2.2.le.trans_eq hxn.symm
      · exact (htb.2.2 hpos hlt).1.le
  have heP : T.ePlus ≤ n - minusCount s := by
    rcases Nat.eq_zero_or_pos (minusCount s) with h0 | hpos
    · have h0' := htb.1 h0
      rw [h0, Nat.sub_zero]
      exact h0'.2.2.le
    · rcases eq_or_lt_of_le hx with hxn | hlt
      · have hn' := htb.2.1 hxn
        rw [hn'.2.1]
        exact Nat.zero_le _
      · exact (htb.2.2 hpos hlt).2.1.le
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ s i = false)]
  have htrue_filt : (Finset.univ.filter fun i : Fin n ↦ ¬ s i = false) =
      (Finset.univ.filter fun i : Fin n ↦ s i = true) := by
    ext i; simp [Bool.not_eq_false]
  rw [htrue_filt, sum_uapCount_false s T (fun x ↦ x), sum_uapCount_true s T (fun x ↦ x),
    sum_range_ite_nat (minusCount s) T.eMinus (T.lMinus + 1) T.lMinus heM,
    sum_range_ite_nat (n - minusCount s) T.ePlus (T.lPlus + 1) T.lPlus heP]
  have hsum := uapTuple_sum (d := d) (m := m) hx
  dsimp only at hsum
  have hidM : T.eMinus * (T.lMinus + 1) + (minusCount s - T.eMinus) * T.lMinus =
      T.lMinus * minusCount s + T.eMinus := by
    zify [heM]; ring
  have hidP : T.ePlus * (T.lPlus + 1) + (n - minusCount s - T.ePlus) * T.lPlus =
      T.lPlus * (n - minusCount s) + T.ePlus := by
    zify [heP]; ring
  rw [hidM, hidP, hsum]

lemma uapCount_le {n d m : ℕ} (hn : 0 < n) (s : Signal n) (i : Fin n) :
    uapCount s (uapTuple n (minusCount s) d m) i ≤ m := by
  have hle : uapCount s (uapTuple n (minusCount s) d m) i ≤
      ∑ j : Fin n, uapCount s (uapTuple n (minusCount s) d m) j :=
    Finset.single_le_sum (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  exact hle.trans_eq (sum_uapCount_eq hn s)

/-- Canonical `d`-UAP allocation `u : Alloc n m` built from `uapTuple n (minusCount s) d m`. -/
def uapAlloc {n d m : ℕ} (hn : 0 < n) (s : Signal n) : Alloc n m :=
  ⟨fun i ↦ ⟨uapCount s (uapTuple n (minusCount s) d m) i, Nat.lt_succ_of_le (uapCount_le hn s i)⟩,
    by simp [sum_uapCount_eq hn s]⟩

lemma uapAlloc_apply {n d m : ℕ} (hn : 0 < n) (s : Signal n) (i : Fin n) :
    ((uapAlloc (d := d) (m := m) hn s).1 i : ℕ) =
      uapCount s (uapTuple n (minusCount s) d m) i := by
  rw [uapAlloc]

/-- Canonical $d(x)$-UAP strategy $\varphi_{\mathrm{opt}}$ for Theorem 1 (`\ref{th:1}`). -/
noncomputable def uapStrategy (n k : ℕ) (hn : 0 < n) (a b p : ℝ) (m : ℕ) (s : Signal n) :
    Alloc n m :=
  uapAlloc (d := advLevel n k a b p (minusCount s)) hn s

lemma uapStrategy_apply {n k : ℕ} (hn : 0 < n) (a b p : ℝ) (m : ℕ) (s : Signal n) (i : Fin n) :
    ((uapStrategy n k hn a b p m s).1 i : ℕ) =
      uapCount s (uapTuple n (minusCount s) (advLevel n k a b p (minusCount s)) m) i := by
  rw [uapStrategy, uapAlloc_apply]

lemma sum_uapCount_explosionProb_false {n : ℕ} (s : Signal n) (T : UAPTuple)
    (he : T.eMinus ≤ minusCount s) (p : ℝ) :
    (∑ i : Fin n with s i = false, explosionProb p (uapCount s T i)) =
      (T.eMinus : ℝ) * explosionProb p (T.lMinus + 1) +
        ((minusCount s - T.eMinus : ℕ) : ℝ) * explosionProb p T.lMinus := by
  rw [sum_uapCount_false s T (fun u ↦ explosionProb p u)]
  have hite : ∑ r ∈ Finset.range (minusCount s),
        explosionProb p (if r < T.eMinus then T.lMinus + 1 else T.lMinus) =
      ∑ r ∈ Finset.range (minusCount s),
        (if r < T.eMinus then explosionProb p (T.lMinus + 1) else explosionProb p T.lMinus) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    split_ifs <;> rfl
  rw [hite, sum_range_ite_real _ _ _ _ he]

lemma sum_uapCount_explosionProb_true {n : ℕ} (s : Signal n) (T : UAPTuple)
    (he : T.ePlus ≤ n - minusCount s) (p : ℝ) :
    (∑ i : Fin n with s i = true, explosionProb p (uapCount s T i)) =
      (T.ePlus : ℝ) * explosionProb p (T.lPlus + 1) +
        ((n - minusCount s - T.ePlus : ℕ) : ℝ) * explosionProb p T.lPlus := by
  rw [sum_uapCount_true s T (fun u ↦ explosionProb p u)]
  have hite : ∑ r ∈ Finset.range (n - minusCount s),
        explosionProb p (if r < T.ePlus then T.lPlus + 1 else T.lPlus) =
      ∑ r ∈ Finset.range (n - minusCount s),
        (if r < T.ePlus then explosionProb p (T.lPlus + 1) else explosionProb p T.lPlus) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    split_ifs <;> rfl
  rw [hite, sum_range_ite_real _ _ _ _ he]

/-- Single-bomb transfer allocation moving one bomb from `a_box` to `b_box`. -/
def transferAlloc {n m : ℕ} (u : Alloc n m) (a_box b_box : Fin n) (hab : a_box ≠ b_box)
    (ha_pos : 1 ≤ (u.1 a_box : ℕ)) : Alloc n m :=
  ⟨fun i ↦
    if i = b_box then
      ⟨(u.1 b_box : ℕ) + 1, by
        have hsum_ge : (u.1 a_box : ℕ) + (u.1 b_box : ℕ) ≤ ∑ j : Fin n, (u.1 j : ℕ) := by
          have ha_mem : a_box ∈ Finset.univ.erase b_box :=
            Finset.mem_erase.mpr ⟨hab, Finset.mem_univ _⟩
          have hle := Finset.single_le_sum (f := fun j ↦ (u.1 j : ℕ))
            (fun _ _ ↦ Nat.zero_le _) ha_mem
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b_box)]
          omega
        have htot : ∑ j : Fin n, (u.1 j : ℕ) = m := u.2
        omega⟩
    else if i = a_box then ⟨(u.1 a_box : ℕ) - 1, by have := (u.1 a_box).isLt; omega⟩
    else u.1 i, by
      have hsplit : ∀ (g : Fin n → ℕ), ∑ i : Fin n, g i =
          g b_box + g a_box + ∑ i ∈ (Finset.univ.erase b_box).erase a_box, g i := by
        intro g
        rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ b_box),
          ← Finset.add_sum_erase (Finset.univ.erase b_box) g
            (Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a_box⟩)]
        ring
      have hsum_v : ∑ i : Fin n, (if i = b_box then (u.1 b_box : ℕ) + 1
          else if i = a_box then (u.1 a_box : ℕ) - 1 else (u.1 i : ℕ)) =
          ((u.1 b_box : ℕ) + 1) + ((u.1 a_box : ℕ) - 1) +
            ∑ i ∈ (Finset.univ.erase b_box).erase a_box, (u.1 i : ℕ) := by
        rw [hsplit (fun i ↦ if i = b_box then (u.1 b_box : ℕ) + 1
          else if i = a_box then (u.1 a_box : ℕ) - 1 else (u.1 i : ℕ))]
        simp only [↓reduceIte, hab]
        congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hia : i ≠ a_box := (Finset.mem_erase.mp hi).1
        have hib : i ≠ b_box := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        simp [hib, hia]
      have hgoal : (∑ i : Fin n, ((if i = b_box then ⟨(u.1 b_box : ℕ) + 1, by
            have hsum_ge : (u.1 a_box : ℕ) + (u.1 b_box : ℕ) ≤ ∑ j : Fin n, (u.1 j : ℕ) := by
              have ha_mem : a_box ∈ Finset.univ.erase b_box :=
                Finset.mem_erase.mpr ⟨hab, Finset.mem_univ _⟩
              have hle := Finset.single_le_sum (f := fun j ↦ (u.1 j : ℕ))
                (fun _ _ ↦ Nat.zero_le _) ha_mem
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b_box)]
              omega
            have htot : ∑ j : Fin n, (u.1 j : ℕ) = m := u.2
            omega⟩
          else if i = a_box then ⟨(u.1 a_box : ℕ) - 1, by have := (u.1 a_box).isLt; omega⟩
          else u.1 i : Fin (m + 1)) : ℕ)) =
          ∑ i : Fin n, (if i = b_box then (u.1 b_box : ℕ) + 1
            else if i = a_box then (u.1 a_box : ℕ) - 1 else (u.1 i : ℕ)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs <;> rfl
      rw [hgoal, hsum_v]
      have htot : ∑ i : Fin n, (u.1 i : ℕ) = m := u.2
      rw [hsplit (fun i ↦ (u.1 i : ℕ))] at htot
      omega⟩

lemma transferAlloc_apply_self_left {n m : ℕ} (u : Alloc n m) (a_box b_box : Fin n)
    (hab : a_box ≠ b_box) (ha_pos : 1 ≤ (u.1 a_box : ℕ)) :
    ((transferAlloc u a_box b_box hab ha_pos).1 a_box : ℕ) = (u.1 a_box : ℕ) - 1 := by
  rw [transferAlloc]
  simp [hab]

lemma transferAlloc_apply_self_right {n m : ℕ} (u : Alloc n m) (a_box b_box : Fin n)
    (hab : a_box ≠ b_box) (ha_pos : 1 ≤ (u.1 a_box : ℕ)) :
    ((transferAlloc u a_box b_box hab ha_pos).1 b_box : ℕ) = (u.1 b_box : ℕ) + 1 := by
  rw [transferAlloc]
  simp

lemma transferAlloc_apply_ne {n m : ℕ} (u : Alloc n m) (a_box b_box i : Fin n)
    (hab : a_box ≠ b_box) (ha_pos : 1 ≤ (u.1 a_box : ℕ)) (hia : i ≠ a_box) (hib : i ≠ b_box) :
    ((transferAlloc u a_box b_box hab ha_pos).1 i : ℕ) = (u.1 i : ℕ) := by
  rw [transferAlloc]
  simp [hia, hib]

lemma symSignalDamage_transferAlloc_sub {n k m : ℕ} (hk : k ≤ n) (a b p : ℝ) (s : Signal n)
    (u : Alloc n m) (a_box b_box : Fin n) (hab : a_box ≠ b_box) (ha_pos : 1 ≤ (u.1 a_box : ℕ)) :
    symSignalDamage hk a b p s (fun i ↦ ((transferAlloc u a_box b_box hab ha_pos).1 i : ℕ)) -
        symSignalDamage hk a b p s (fun i ↦ (u.1 i : ℕ)) =
      posteriorUnlocked (uniformPrior hk) (fun _ ↦ a) (fun _ ↦ b) a_box s *
          (explosionProb p ((u.1 a_box : ℕ) - 1) - explosionProb p (u.1 a_box : ℕ)) +
        posteriorUnlocked (uniformPrior hk) (fun _ ↦ a) (fun _ ↦ b) b_box s *
          (explosionProb p ((u.1 b_box : ℕ) + 1) - explosionProb p (u.1 b_box : ℕ)) := by
  let v := transferAlloc u a_box b_box hab ha_pos
  have hsplit : ∀ (f : Fin n → ℝ), ∑ i : Fin n, f i =
      f b_box + f a_box + ∑ i ∈ (Finset.univ.erase b_box).erase a_box, f i := by
    intro f
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ b_box),
      ← Finset.add_sum_erase (Finset.univ.erase b_box) f
        (Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a_box⟩)]
    ring
  rw [symSignalDamage_def, symSignalDamage_def, hsplit, hsplit]
  have hsum_eq : ∑ i ∈ (Finset.univ.erase b_box).erase a_box,
        posteriorUnlocked (uniformPrior hk) (fun _ ↦ a) (fun _ ↦ b) i s *
          explosionProb p (v.1 i : ℕ) =
      ∑ i ∈ (Finset.univ.erase b_box).erase a_box,
        posteriorUnlocked (uniformPrior hk) (fun _ ↦ a) (fun _ ↦ b) i s *
          explosionProb p (u.1 i : ℕ) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hia : i ≠ a_box := (Finset.mem_erase.mp hi).1
    have hib : i ≠ b_box := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    rw [transferAlloc_apply_ne u a_box b_box i hab ha_pos hia hib]
  rw [hsum_eq, transferAlloc_apply_self_left, transferAlloc_apply_self_right]
  ring

lemma posteriorUnlocked_uniform_pos {n k : ℕ} (hk : k < n) {a b : ℝ}
    (ha : a ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 1) (s : Signal n) (i : Fin n) :
    0 < posteriorUnlocked (uniformPrior hk.le) (fun _ ↦ a) (fun _ ↦ b) i s := by
  have hs := (priorSignalProb_uniform_pos hk.le ha hb s).ne'
  by_cases h0 : minusCount s = 0
  · rw [posteriorUnlocked_uniform_eq_zero_or_n hk.le a b s (Or.inl h0) hs i]
    exact div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
  · by_cases hn : minusCount s = n
    · rw [posteriorUnlocked_uniform_eq_zero_or_n hk.le a b s (Or.inr hn) hs i]
      exact div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
    · have hx0 : 0 < minusCount s := Nat.pos_of_ne_zero h0
      have hxn : minusCount s < n := lt_of_le_of_ne (minusCount_le s) hn
      have ha0 : a ∈ Set.Icc 0 1 := ⟨ha.1.le, ha.2.le⟩
      have hb0 : b ∈ Set.Icc 0 1 := ⟨hb.1.le, hb.2.le⟩
      cases hsi : s i
      · rw [lem2_pMinus_eq_posteriorUnlocked hk.le a b ha0 hb0 i s hsi]
        exact pMinus_pos hk hx0 hxn ha hb
      · rw [lem2_pPlus_eq_posteriorUnlocked hk.le a b ha0 hb0 i s hsi]
        exact pPlus_pos hk hx0 hxn ha hb

/-- **Lemma 5** (`\label{Lem5}`, `main.tex:1070-1072, 1321-1328`):
for $k < n$, $a, b \in (0, 1)$, and $0 < p < 1$, any optimal allocation at signal $s$ assigns
bomb counts differing by at most $1$ on boxes sharing the same signal sign. -/
theorem lem5_optimal_diff_le_one {n k m : ℕ} (hk : k < n) {a b p : ℝ}
    (ha : a ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 1) (hp0 : 0 < p) (hp1 : p < 1)
    (s : Signal n) (u : Alloc n m) (hopt : IsOptimalAt hk.le a b p s u)
    {r t : Fin n} (hrt : s r = s t) :
    (u.1 r : ℕ) ≤ (u.1 t : ℕ) + 1 := by
  by_contra hlt
  have h2 : (u.1 t : ℕ) + 2 ≤ (u.1 r : ℕ) := by omega
  have hne : r ≠ t := fun h ↦ by subst h; omega
  have hr_pos : 1 ≤ (u.1 r : ℕ) := by omega
  let v := transferAlloc u r t hne hr_pos
  have hle := hopt v
  have hdiff := symSignalDamage_transferAlloc_sub hk.le a b p s u r t hne hr_pos
  have hα : posteriorUnlocked (uniformPrior hk.le) (fun _ ↦ a) (fun _ ↦ b) r s =
      posteriorUnlocked (uniformPrior hk.le) (fun _ ↦ a) (fun _ ↦ b) t s := by
    have hs := (priorSignalProb_uniform_pos hk.le ha hb s).ne'
    by_cases h0 : minusCount s = 0
    · rw [posteriorUnlocked_uniform_eq_zero_or_n hk.le a b s (Or.inl h0) hs r,
        posteriorUnlocked_uniform_eq_zero_or_n hk.le a b s (Or.inl h0) hs t]
    · by_cases hn : minusCount s = n
      · rw [posteriorUnlocked_uniform_eq_zero_or_n hk.le a b s (Or.inr hn) hs r,
          posteriorUnlocked_uniform_eq_zero_or_n hk.le a b s (Or.inr hn) hs t]
      · have hx0 : 0 < minusCount s := Nat.pos_of_ne_zero h0
        have hxn : minusCount s < n := lt_of_le_of_ne (minusCount_le s) hn
        have ha0 : a ∈ Set.Icc 0 1 := ⟨ha.1.le, ha.2.le⟩
        have hb0 : b ∈ Set.Icc 0 1 := ⟨hb.1.le, hb.2.le⟩
        cases hsr : s r
        · have hst : s t = false := hrt.symm.trans hsr
          rw [lem2_pMinus_eq_posteriorUnlocked hk.le a b ha0 hb0 r s hsr,
            lem2_pMinus_eq_posteriorUnlocked hk.le a b ha0 hb0 t s hst]
        · have hst : s t = true := hrt.symm.trans hsr
          rw [lem2_pPlus_eq_posteriorUnlocked hk.le a b ha0 hb0 r s hsr,
            lem2_pPlus_eq_posteriorUnlocked hk.le a b ha0 hb0 t s hst]
  have hconc := explosionProb_strictConcave_step hp0 hp1 h2
  have hα_pos := posteriorUnlocked_uniform_pos hk ha hb s t
  have hpos_diff : 0 < posteriorUnlocked (uniformPrior hk.le) (fun _ ↦ a) (fun _ ↦ b) t s *
      ((explosionProb p ((u.1 r : ℕ) - 1) - explosionProb p (u.1 r : ℕ)) +
        (explosionProb p ((u.1 t : ℕ) + 1) - explosionProb p (u.1 t : ℕ))) :=
    mul_pos hα_pos (by linarith)
  have hdiff_eq : symSignalDamage hk.le a b p s (fun i ↦ (v.1 i : ℕ)) -
        symSignalDamage hk.le a b p s (fun i ↦ (u.1 i : ℕ)) =
      posteriorUnlocked (uniformPrior hk.le) (fun _ ↦ a) (fun _ ↦ b) t s *
        ((explosionProb p ((u.1 r : ℕ) - 1) - explosionProb p (u.1 r : ℕ)) +
          (explosionProb p ((u.1 t : ℕ) + 1) - explosionProb p (u.1 t : ℕ))) := by
    rw [hdiff, hα]
    ring
  linarith

end UAPAllocAndLemma5

end Papers.arxiv_2307_01810
