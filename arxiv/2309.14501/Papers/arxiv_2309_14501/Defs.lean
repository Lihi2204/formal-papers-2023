module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molly FitzGibbons, Steven J. Miller, Amanda
   Verga, "Dynamics of the Fibonacci Order of Appearance Map", arXiv:2309.14501,
   https://arxiv.org/abs/2309.14501. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.LehmerSequence.LucasBridge
public import PaperLib.NumberTheory.LehmerSequence.RankOfAppearance
public import Mathlib.Data.Nat.Fib.Basic

/-!
# Fibonacci Order of Appearance and Fixed Point Order

This module defines the Fibonacci order of appearance $z(n)$ (`fibOrder`), Fibonacci fixed points
(`IsFibFixedPoint`), and the fixed point order (`fixedPointOrder`) on top of the canonical Layer 3
Lehmer rank `lehmerRank 1 (-1)` and Mathlib's `Nat.fib`. It proves the fundamental `sInf` and
divisibility characterizations, the least-common-multiple homomorphism laws, exact small evaluations
for $n = 1, \dots, 12$, and the API for `fixedPointOrder`.

## Main declarations

* `Papers.arxiv_2309_14501.lehmerSeqInt_one_neg_one_eq_fib`: identification
  `lehmerSeqInt 1 (-1) k = (Nat.fib k : ℤ)`.
* `Papers.arxiv_2309_14501.fibOrder`: order of appearance $z(n)$ in the Fibonacci sequence.
* `Papers.arxiv_2309_14501.fibOrder_eq_sInf`,
  `Papers.arxiv_2309_14501.dvd_fib_iff_fibOrder_dvd`: least positive index characterization and
  divisibility equivalence $n \mid F_m \iff z(n) \mid m$.
* `Papers.arxiv_2309_14501.fibOrder_lcm`,
  `Papers.arxiv_2309_14501.fibOrder_finset_lcm`,
  `Papers.arxiv_2309_14501.fibOrder_mul_of_coprime`: least-common-multiple and coprime product
  laws.
* `Papers.arxiv_2309_14501.fibOrder_zero` through `Papers.arxiv_2309_14501.fibOrder_sixty`:
  exact values $z(n)$ for $n \le 12$ and $n \in \{15, 20, 30, 60\}$.
* `Papers.arxiv_2309_14501.IsFibFixedPoint`,
  `Papers.arxiv_2309_14501.HasFiniteFixedPointOrder`,
  `Papers.arxiv_2309_14501.fixedPointOrder`,
  `Papers.arxiv_2309_14501.fibOrder_table_one_to_twelve`: fixed points, fixed point order, and
  complete iteration table for $1 \le n \le 12$.

## Source correspondence

* `main.tex` (`arXiv:2309.14501`):
  * Definition 1.1 (`fibOrder`, `fibOrder_eq_sInf`).
  * Definition 1.2 (`IsFibFixedPoint`, `HasFiniteFixedPointOrder`, `fixedPointOrder`).
  * Table `\label{table:zkiterations}` (`fibOrder_one` through `fibOrder_sixty`,
    `fibOrder_table_one_to_twelve`).
  * Lemma `\label{general z(n)=lcm(p^e's)}` (`fibOrder_lcm`, `fibOrder_finset_lcm`).
  * Lemma `\label{ifndividesF_m}` (`fibOrder_dvd_of_dvd_fib`, `dvd_fib_iff_fibOrder_dvd`).

## Formalization Notes

None in the definitions or characterizations formalized in this module.
-/

@[expose] public section

namespace Papers.arxiv_2309_14501

/-! ### Order of appearance $z(n)$ and divisibility characterization -/

/-- The Fibonacci integer Lehmer sequence `lehmerSeqInt 1 (-1)` agrees identically with `Nat.fib`
cast to `ℤ`. -/
theorem lehmerSeqInt_one_neg_one_eq_fib (k : ℕ) :
    lehmerSeqInt 1 (-1) k = (Nat.fib k : ℤ) := by
  induction k using Nat.twoStepInduction with
  | zero => rw [Nat.fib_zero]; rfl
  | one => rw [Nat.fib_one]; rfl
  | more k ih0 ih1 =>
    rw [lehmerSeqInt_add_two, Nat.fib_add_two]
    simp only [ih0, ih1, Nat.cast_add]
    split_ifs <;> ring

/-- The order (or rank) of appearance $z(n)$ of a positive integer $n$ in the Fibonacci sequence:
the smallest positive integer $\ell$ such that $n \mid F_\ell$ (returning $0$ at the boundary
$n = 0$). Defined as the canonical Lehmer rank `lehmerRank 1 (-1) n`. -/
noncomputable def fibOrder (n : ℕ) : ℕ :=
  lehmerRank 1 (-1) n

/-- Definitional unfolding of `fibOrder`. -/
lemma fibOrder_def (n : ℕ) : fibOrder n = lehmerRank 1 (-1) n :=
  rfl

/-- Bridge identifying `fibOrder n` with the Lucas rank of apparition `lucasRank 1 (-1) n`. -/
theorem fibOrder_eq_lucasRank (n : ℕ) : fibOrder n = lucasRank 1 (-1) n := by
  have hseq (k : ℕ) : lehmerSeqInt 1 (-1) k = lucasSeqInt 1 (-1) k := by
    rcases Nat.even_or_odd k with hk | hk
    · rw [lucasSeqInt_of_even 1 (-1) hk, one_pow, one_mul]
    · rw [lucasSeqInt_of_odd 1 (-1) hk, one_pow]
  simp only [fibOrder_def, lehmerRank_def, lucasRank_def, hseq]

/-- Characterization of `fibOrder` as the least positive index $\ell \ge 1$ with $n \mid F_\ell$
for $n \ge 1$ (and $0$ at $n = 0$). -/
theorem fibOrder_eq_sInf (n : ℕ) :
    fibOrder n = if 1 ≤ n then sInf {ℓ : ℕ | 1 ≤ ℓ ∧ n ∣ Nat.fib ℓ} else 0 := by
  rw [fibOrder_def, lehmerRank_def]
  simp [lehmerSeqInt_one_neg_one_eq_fib, Int.natCast_dvd_natCast]

/-- Boundary value $z(0) = 0$. -/
@[simp, grind =]
theorem fibOrder_zero : fibOrder 0 = 0 := by
  rw [fibOrder_def, lehmerRank_zero]

/-- Base value $z(1) = 1$. -/
@[simp, grind =]
theorem fibOrder_one : fibOrder 1 = 1 := by
  rw [fibOrder_def, lehmerRank_one]

/-- Positivity $1 \le z(n)$ for every $n \ge 1$. -/
theorem fibOrder_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ fibOrder n := by
  rw [fibOrder_def]
  exact lehmerRank_pos 1 hn (Nat.coprime_one_right n)

/-- Positivity equivalence $0 < z(n) \iff 0 < n$. -/
@[simp]
theorem fibOrder_pos_iff {n : ℕ} : 0 < fibOrder n ↔ 0 < n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact ⟨fun _ ↦ hn, fun _ ↦ fibOrder_pos hn⟩

/-- Zero characterization $z(n) = 0 \iff n = 0$. -/
@[simp]
theorem fibOrder_eq_zero_iff {n : ℕ} : fibOrder n = 0 ↔ n = 0 := by
  have h := fibOrder_pos_iff (n := n)
  omega

/-- Divisibility $n \mid F_{z(n)}$ for every $n \ge 1$. -/
theorem dvd_fib_fibOrder {n : ℕ} (hn : 1 ≤ n) : n ∣ Nat.fib (fibOrder n) := by
  rw [fibOrder_def, ← Int.natCast_dvd_natCast, ← lehmerSeqInt_one_neg_one_eq_fib]
  exact dvd_lehmerSeqInt_lehmerRank 1 hn (Nat.coprime_one_right n)

/-- Minimality: if $n \ge 1$, $m \ge 1$, and $n \mid F_m$, then $z(n) \le m$. -/
theorem fibOrder_le_of_dvd {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hdvd : n ∣ Nat.fib m) :
    fibOrder n ≤ m := by
  rw [fibOrder_def]
  refine lehmerRank_le_of_dvd hn (Nat.coprime_one_right n) hm ?_
  rw [lehmerSeqInt_one_neg_one_eq_fib, Int.natCast_dvd_natCast]
  exact hdvd

/-- Fundamental divisibility equivalence: for $n \ge 1$ and $m \ge 0$,
$n \mid F_m \iff z(n) \mid m$. -/
theorem dvd_fib_iff_fibOrder_dvd {n m : ℕ} (hn : 1 ≤ n) :
    n ∣ Nat.fib m ↔ fibOrder n ∣ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rw [fibOrder_def, ← Int.natCast_dvd_natCast, ← lehmerSeqInt_one_neg_one_eq_fib]
    have hiff := @IsLehmerPair.dvd_lehmerSeqInt_iff fibLehmerZeta fibLehmerEta 1 (-1)
      instIsLehmerPairFib n m hn hm
    simpa [Nat.coprime_one_right] using hiff

/-- Divisibility deduction: if $n \ge 1$ and $n \mid F_m$, then $z(n) \mid m$. -/
theorem fibOrder_dvd_of_dvd_fib {n m : ℕ} (hn : 1 ≤ n) (hdvd : n ∣ Nat.fib m) :
    fibOrder n ∣ m :=
  (dvd_fib_iff_fibOrder_dvd hn).mp hdvd

/-- Exact value characterization: for $n \ge 1$ and $r \ge 1$, if $n \mid F_r$ and $n \nmid F_k$
for all $1 \le k < r$, then $z(n) = r$. -/
theorem fibOrder_eq_of_minimal {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    (hdvd : n ∣ Nat.fib r) (hmin : ∀ k, 1 ≤ k → k < r → ¬ n ∣ Nat.fib k) :
    fibOrder n = r := by
  have hle : fibOrder n ≤ r := fibOrder_le_of_dvd hn hr hdvd
  have hpos : 1 ≤ fibOrder n := fibOrder_pos hn
  by_contra hne
  exact hmin (fibOrder n) hpos (lt_of_le_of_ne hle hne) (dvd_fib_fibOrder hn)

/-! ### Least common multiple homomorphism laws -/

/-- Two-argument LCM law: for positive integers $a, b \ge 1$,
$z(\mathrm{lcm}(a, b)) = \mathrm{lcm}(z(a), z(b))$. -/
theorem fibOrder_lcm {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    fibOrder (Nat.lcm a b) = Nat.lcm (fibOrder a) (fibOrder b) := by
  have hlab_pos : 1 ≤ Nat.lcm a b := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
  refine Nat.dvd_antisymm ?_ ?_
  · refine fibOrder_dvd_of_dvd_fib hlab_pos ?_
    exact Nat.lcm_dvd
      ((dvd_fib_iff_fibOrder_dvd ha).mpr (Nat.dvd_lcm_left (fibOrder a) (fibOrder b)))
      ((dvd_fib_iff_fibOrder_dvd hb).mpr (Nat.dvd_lcm_right (fibOrder a) (fibOrder b)))
  · have hdvd_fib : Nat.lcm a b ∣ Nat.fib (fibOrder (Nat.lcm a b)) :=
      dvd_fib_fibOrder hlab_pos
    exact Nat.lcm_dvd
      (fibOrder_dvd_of_dvd_fib ha (dvd_trans (Nat.dvd_lcm_left a b) hdvd_fib))
      (fibOrder_dvd_of_dvd_fib hb (dvd_trans (Nat.dvd_lcm_right a b) hdvd_fib))

private lemma one_le_finset_lcm {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ s.lcm f := by
  refine Nat.pos_of_ne_zero ?_
  rw [Finset.lcm_ne_zero_iff]
  intro i hi
  exact Nat.ne_of_gt (hf i hi)

/-- Finite LCM homomorphism: for any finite family of positive integers $(m_i)_{i \in s}$,
$z(\mathrm{lcm}_{i \in s} m_i) = \mathrm{lcm}_{i \in s} z(m_i)$. -/
theorem fibOrder_finset_lcm {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, 1 ≤ f i) :
    fibOrder (s.lcm f) = s.lcm (fun i ↦ fibOrder (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_pos : 1 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs_pos : ∀ i ∈ s, 1 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hslcm_pos : 1 ≤ s.lcm f := one_le_finset_lcm s f hs_pos
    rw [Finset.lcm_insert, Finset.lcm_insert, lcm_eq_nat_lcm, lcm_eq_nat_lcm,
      fibOrder_lcm ha_pos hslcm_pos, ih hs_pos]

/-- Coprime product law: if $a, b \ge 1$ and $\gcd(a, b) = 1$, then
$z(a b) = \mathrm{lcm}(z(a), z(b))$. -/
theorem fibOrder_mul_of_coprime {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : Nat.Coprime a b) :
    fibOrder (a * b) = Nat.lcm (fibOrder a) (fibOrder b) := by
  rw [← hcop.lcm_eq_mul, fibOrder_lcm ha hb]

/-! ### Concrete small evaluations -/

/-- Concrete evaluation $z(2) = 3$. -/
@[simp, grind =]
theorem fibOrder_two : fibOrder 2 = 3 := by
  refine fibOrder_eq_of_minimal (by decide) (by decide) (by decide) fun k hk1 hk3 ↦ ?_
  interval_cases k <;> decide

/-- Concrete evaluation $z(3) = 4$. -/
@[simp, grind =]
theorem fibOrder_three : fibOrder 3 = 4 := by
  refine fibOrder_eq_of_minimal (by decide) (by decide) (by decide) fun k hk1 hk4 ↦ ?_
  interval_cases k <;> decide

/-- Concrete evaluation $z(4) = 6$. -/
@[simp, grind =]
theorem fibOrder_four : fibOrder 4 = 6 := by
  refine fibOrder_eq_of_minimal (by decide) (by decide) (by decide) fun k hk1 hk6 ↦ ?_
  interval_cases k <;> decide

/-- Concrete evaluation $z(5) = 5$. -/
@[simp, grind =]
theorem fibOrder_five : fibOrder 5 = 5 := by
  refine fibOrder_eq_of_minimal (by decide) (by decide) (by decide) fun k hk1 hk5 ↦ ?_
  interval_cases k <;> decide

/-- Concrete evaluation $z(6) = 12$. -/
@[simp, grind =]
theorem fibOrder_six : fibOrder 6 = 12 := by
  rw [show (6 : ℕ) = 2 * 3 by decide, fibOrder_mul_of_coprime (by decide) (by decide) (by decide),
    fibOrder_two, fibOrder_three]
  decide

/-- Concrete evaluation $z(7) = 8$. -/
theorem fibOrder_seven : fibOrder 7 = 8 := by
  refine fibOrder_eq_of_minimal (by decide) (by decide) (by decide) fun k hk1 hk8 ↦ ?_
  interval_cases k <;> decide

/-- Concrete evaluation $z(8) = 6$. -/
theorem fibOrder_eight : fibOrder 8 = 6 := by
  refine fibOrder_eq_of_minimal (by decide) (by decide) (by decide) fun k hk1 hk6 ↦ ?_
  interval_cases k <;> decide

/-- Concrete evaluation $z(9) = 12$. -/
theorem fibOrder_nine : fibOrder 9 = 12 := by
  refine fibOrder_eq_of_minimal (by decide) (by decide) (by decide) fun k hk1 hk12 ↦ ?_
  interval_cases k <;> decide

/-- Concrete evaluation $z(10) = 15$. -/
theorem fibOrder_ten : fibOrder 10 = 15 := by
  rw [show (10 : ℕ) = 2 * 5 by decide, fibOrder_mul_of_coprime (by decide) (by decide) (by decide),
    fibOrder_two, fibOrder_five]
  decide

/-- Concrete evaluation $z(11) = 10$. -/
theorem fibOrder_eleven : fibOrder 11 = 10 := by
  refine fibOrder_eq_of_minimal (by decide) (by decide) (by decide) fun k hk1 hk10 ↦ ?_
  interval_cases k <;> decide

/-- Concrete evaluation $z(12) = 12$. -/
@[simp, grind =]
theorem fibOrder_twelve : fibOrder 12 = 12 := by
  rw [show (12 : ℕ) = 4 * 3 by decide, fibOrder_mul_of_coprime (by decide) (by decide) (by decide),
    fibOrder_four, fibOrder_three]
  decide

/-- Concrete evaluation $z(15) = 20$. -/
theorem fibOrder_fifteen : fibOrder 15 = 20 := by
  rw [show (15 : ℕ) = 3 * 5 by decide, fibOrder_mul_of_coprime (by decide) (by decide) (by decide),
    fibOrder_three, fibOrder_five]
  decide

/-- Concrete evaluation $z(20) = 30$. -/
theorem fibOrder_twenty : fibOrder 20 = 30 := by
  rw [show (20 : ℕ) = 4 * 5 by decide, fibOrder_mul_of_coprime (by decide) (by decide) (by decide),
    fibOrder_four, fibOrder_five]
  decide

/-- Concrete evaluation $z(30) = 60$. -/
theorem fibOrder_thirty : fibOrder 30 = 60 := by
  rw [show (30 : ℕ) = 6 * 5 by decide, fibOrder_mul_of_coprime (by decide) (by decide) (by decide),
    fibOrder_six, fibOrder_five]
  decide

/-- Concrete evaluation $z(60) = 60$. -/
theorem fibOrder_sixty : fibOrder 60 = 60 := by
  rw [show (60 : ℕ) = 12 * 5 by decide, fibOrder_mul_of_coprime (by decide) (by decide) (by decide),
    fibOrder_twelve, fibOrder_five]
  decide

/-! ### Fibonacci fixed points and fixed point order -/

/-- A positive integer $n \ge 1$ is a fixed point of the Fibonacci order of appearance map if
$z(n) = n$. -/
def IsFibFixedPoint (n : ℕ) : Prop :=
  1 ≤ n ∧ fibOrder n = n

/-- Unfolding characterization of `IsFibFixedPoint`. -/
@[grind =]
theorem isFibFixedPoint_iff {n : ℕ} : IsFibFixedPoint n ↔ 1 ≤ n ∧ fibOrder n = n :=
  Iff.rfl

/-- Boundary non-fixed-point: $0$ is not a Fibonacci fixed point. -/
@[simp]
theorem not_isFibFixedPoint_zero : ¬ IsFibFixedPoint 0 :=
  fun h ↦ by have := h.1; omega

/-- Base fixed point: $1$ is a Fibonacci fixed point. -/
theorem isFibFixedPoint_one : IsFibFixedPoint 1 :=
  ⟨le_rfl, fibOrder_one⟩

/-- Prime fixed point: $5$ is a Fibonacci fixed point. -/
theorem isFibFixedPoint_five : IsFibFixedPoint 5 :=
  ⟨by decide, fibOrder_five⟩

/-- Composite base fixed point: $12$ is a Fibonacci fixed point. -/
theorem isFibFixedPoint_twelve : IsFibFixedPoint 12 :=
  ⟨by decide, fibOrder_twelve⟩

/-- Composite fixed point: $60$ is a Fibonacci fixed point. -/
theorem isFibFixedPoint_sixty : IsFibFixedPoint 60 :=
  ⟨by decide, fibOrder_sixty⟩

/-- Once $z^h(n)$ is a fixed point, every subsequent iterate $z^g(n)$ ($g \ge h$) equals
$z^h(n)$. -/
theorem fibOrder_iterate_eq_of_isFibFixedPoint {n h : ℕ}
    (hf : IsFibFixedPoint (fibOrder^[h] n)) {g : ℕ} (hgh : h ≤ g) :
    fibOrder^[g] n = fibOrder^[h] n := by
  obtain ⟨ℓ, rfl⟩ := Nat.exists_eq_add_of_le hgh
  clear hgh
  rw [add_comm, Function.iterate_add_apply]
  induction ℓ with
  | zero => rfl
  | succ ℓ ih => rw [Function.iterate_succ_apply', ih, hf.2]

/-- Once $z^h(n)$ is a fixed point, every subsequent iterate $z^g(n)$ ($g \ge h$) is also a fixed
point. -/
theorem isFibFixedPoint_iterate_of_le {n h g : ℕ} (hgh : h ≤ g)
    (hf : IsFibFixedPoint (fibOrder^[h] n)) :
    IsFibFixedPoint (fibOrder^[g] n) := by
  rwa [fibOrder_iterate_eq_of_isFibFixedPoint hf hgh]

/-- Positive iterates preserve `1 ≤ fibOrder^[k] n` whenever `1 ≤ n`. -/
theorem one_le_fibOrder_iterate {n : ℕ} (hn : 1 ≤ n) (k : ℕ) : 1 ≤ fibOrder^[k] n := by
  induction k with
  | zero => exact hn
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact fibOrder_pos ih

/-- A positive integer $n$ has finite fixed point order if some iterate $z^k(n)$ is a fixed
point. -/
def HasFiniteFixedPointOrder (n : ℕ) : Prop :=
  1 ≤ n ∧ ∃ k : ℕ, IsFibFixedPoint (fibOrder^[k] n)

/-- Unfolding characterization of `HasFiniteFixedPointOrder`. -/
@[grind =]
theorem hasFiniteFixedPointOrder_iff {n : ℕ} :
    HasFiniteFixedPointOrder n ↔ 1 ≤ n ∧ ∃ k : ℕ, IsFibFixedPoint (fibOrder^[k] n) :=
  Iff.rfl

/-- The fixed point order of $n \in \mathbb{N}$: if $n \ge 1$ iterates to a fixed point, the least
$k \ge 0$ such that $z^k(n)$ is a fixed point (so fixed points have order $0$, and non-fixed points
have the least positive $k$ such that $z^k(n)$ is a fixed point); otherwise $0$. -/
noncomputable def fixedPointOrder (n : ℕ) : ℕ :=
  @dite ℕ (1 ≤ n ∧ ∃ k : ℕ, IsFibFixedPoint (fibOrder^[k] n)) (Classical.propDecidable _)
    (fun h ↦ @Nat.find _ (Classical.decPred _) h.2)
    (fun _ ↦ 0)

/-- Definitional unfolding of `fixedPointOrder`. -/
lemma fixedPointOrder_def (n : ℕ) :
    fixedPointOrder n =
      @dite ℕ (1 ≤ n ∧ ∃ k : ℕ, IsFibFixedPoint (fibOrder^[k] n)) (Classical.propDecidable _)
        (fun h ↦ @Nat.find _ (Classical.decPred _) h.2)
        (fun _ ↦ 0) :=
  rfl

/-- Boundary value: `fixedPointOrder 0 = 0`. -/
@[simp, grind =]
theorem fixedPointOrder_zero : fixedPointOrder 0 = 0 := by
  rw [fixedPointOrder_def, dite_eq_right (fun h ↦ absurd h.1 (by omega))]

/-- Fixed points have fixed point order `0`. -/
theorem fixedPointOrder_eq_zero_of_isFibFixedPoint {n : ℕ} (hf : IsFibFixedPoint n) :
    fixedPointOrder n = 0 := by
  have hex : 1 ≤ n ∧ ∃ k : ℕ, IsFibFixedPoint (fibOrder^[k] n) := ⟨hf.1, 0, hf⟩
  rw [fixedPointOrder_def, dite_eq_left hex]
  exact Nat.eq_zero_of_le_zero (@Nat.find_min' _ (Classical.decPred _) hex.2 0 hf)

/-- When $n$ has finite fixed point order, `z^[fixedPointOrder n] n` is a fixed point. -/
theorem isFibFixedPoint_iterate_fixedPointOrder {n : ℕ} (hn : HasFiniteFixedPointOrder n) :
    IsFibFixedPoint (fibOrder^[fixedPointOrder n] n) := by
  rw [fixedPointOrder_def, dite_eq_left (hasFiniteFixedPointOrder_iff.mp hn)]
  exact @Nat.find_spec _ (Classical.decPred _) hn.2

/-- Minimality: if $n \ge 1$ and $z^k(n)$ is a fixed point, then `fixedPointOrder n ≤ k`. -/
theorem fixedPointOrder_le_of_isFibFixedPoint {n k : ℕ} (hn : 1 ≤ n)
    (hf : IsFibFixedPoint (fibOrder^[k] n)) : fixedPointOrder n ≤ k := by
  have hex : 1 ≤ n ∧ ∃ j : ℕ, IsFibFixedPoint (fibOrder^[j] n) := ⟨hn, k, hf⟩
  rw [fixedPointOrder_def, dite_eq_left hex]
  exact @Nat.find_min' _ (Classical.decPred _) hex.2 k hf

/-- Characterization of `fixedPointOrder n = k` when $n \ge 1$ has finite fixed point order. -/
theorem fixedPointOrder_eq_iff {n k : ℕ} (hn : HasFiniteFixedPointOrder n) :
    fixedPointOrder n = k ↔
      IsFibFixedPoint (fibOrder^[k] n) ∧ ∀ j < k, ¬ IsFibFixedPoint (fibOrder^[j] n) := by
  rw [fixedPointOrder_def, dite_eq_left (hasFiniteFixedPointOrder_iff.mp hn)]
  constructor
  · rintro rfl
    exact ⟨@Nat.find_spec _ (Classical.decPred _) hn.2,
      fun j hj ↦ @Nat.find_min _ (Classical.decPred _) hn.2 j hj⟩
  · rintro ⟨hk, hmin⟩
    exact le_antisymm (@Nat.find_min' _ (Classical.decPred _) hn.2 k hk)
      (by
        by_contra! hlt
        exact hmin _ hlt (@Nat.find_spec _ (Classical.decPred _) hn.2))

/-- For $n$ with finite fixed point order, `fixedPointOrder n = 0` iff $n$ is a fixed point. -/
theorem fixedPointOrder_eq_zero_iff {n : ℕ} (hn : HasFiniteFixedPointOrder n) :
    fixedPointOrder n = 0 ↔ IsFibFixedPoint n := by
  rw [fixedPointOrder_eq_iff hn]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun j hj ↦ absurd hj (Nat.not_lt_zero j)⟩⟩

/-- Positive-step characterization: for $n \ge 1$ and $k \ge 1$, `fixedPointOrder n = k` if and
only if $z^k(n)$ is a fixed point and $z^{k-1}(n)$ is not a fixed point. -/
theorem fixedPointOrder_eq_of_pos {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hfp : IsFibFixedPoint (fibOrder^[k] n))
    (hnfp : ¬ IsFibFixedPoint (fibOrder^[k - 1] n)) :
    fixedPointOrder n = k := by
  have hfin : HasFiniteFixedPointOrder n := ⟨hn, k, hfp⟩
  refine (fixedPointOrder_eq_iff hfin).mpr ⟨hfp, fun j hj hf ↦ ?_⟩
  exact hnfp (isFibFixedPoint_iterate_of_le (by omega) hf)

/-- Positivity of `fixedPointOrder` when $n$ has finite fixed point order and is not itself a
fixed point. -/
theorem fixedPointOrder_pos_of_not_isFibFixedPoint {n : ℕ} (hn : HasFiniteFixedPointOrder n)
    (hnfp : ¬ IsFibFixedPoint n) : 1 ≤ fixedPointOrder n := by
  have hne : fixedPointOrder n ≠ 0 := mt (fixedPointOrder_eq_zero_iff hn).mp hnfp
  omega

/-- One-step shift relation for fixed point order: if $n \ge 1$ is not a fixed point and $z(n)$ has
finite fixed point order, then $n$ has finite fixed point order equal to
`fixedPointOrder (z n) + 1`. -/
theorem fixedPointOrder_succ_of_not_isFibFixedPoint {n : ℕ} (hn : 1 ≤ n)
    (hnfp : ¬ IsFibFixedPoint n) (hz : HasFiniteFixedPointOrder (fibOrder n)) :
    HasFiniteFixedPointOrder n ∧ fixedPointOrder n = fixedPointOrder (fibOrder n) + 1 := by
  obtain ⟨k, hk⟩ := hz.2
  have hk' : IsFibFixedPoint (fibOrder^[k + 1] n) := by
    rwa [Function.iterate_succ_apply]
  have hfin : HasFiniteFixedPointOrder n := ⟨hn, k + 1, hk'⟩
  refine ⟨hfin, ?_⟩
  have hfp_n : IsFibFixedPoint (fibOrder^[fixedPointOrder (fibOrder n) + 1] n) := by
    rw [Function.iterate_succ_apply]
    exact isFibFixedPoint_iterate_fixedPointOrder hz
  refine (fixedPointOrder_eq_iff hfin).mpr ⟨hfp_n, fun j hj hfj ↦ ?_⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj_pos
  · exact hnfp hfj
  · have hlt : j - 1 < fixedPointOrder (fibOrder n) := by omega
    have hfj' : IsFibFixedPoint (fibOrder^[j - 1] (fibOrder n)) := by
      rwa [← Function.iterate_succ_apply fibOrder (j - 1), Nat.succ_eq_add_one,
        Nat.sub_add_cancel hj_pos]
    exact ((fixedPointOrder_eq_iff hz).mp rfl).2 (j - 1) hlt hfj'

/-- Concrete iteration table values for $1 \le n \le 12$: exact fixed point orders and terminal
fixed points. -/
theorem fibOrder_table_one_to_twelve :
    fixedPointOrder 1 = 0 ∧ fibOrder^[0] 1 = 1 ∧
    fixedPointOrder 2 = 4 ∧ fibOrder^[4] 2 = 12 ∧
    fixedPointOrder 3 = 3 ∧ fibOrder^[3] 3 = 12 ∧
    fixedPointOrder 4 = 2 ∧ fibOrder^[2] 4 = 12 ∧
    fixedPointOrder 5 = 0 ∧ fibOrder^[0] 5 = 5 ∧
    fixedPointOrder 6 = 1 ∧ fibOrder^[1] 6 = 12 ∧
    fixedPointOrder 7 = 3 ∧ fibOrder^[3] 7 = 12 ∧
    fixedPointOrder 8 = 2 ∧ fibOrder^[2] 8 = 12 ∧
    fixedPointOrder 9 = 1 ∧ fibOrder^[1] 9 = 12 ∧
    fixedPointOrder 10 = 4 ∧ fibOrder^[4] 10 = 60 ∧
    fixedPointOrder 11 = 5 ∧ fibOrder^[5] 11 = 60 ∧
    fixedPointOrder 12 = 0 ∧ fibOrder^[0] 12 = 12 := by
  have h1 : fibOrder^[0] 1 = 1 := rfl
  have h5 : fibOrder^[0] 5 = 5 := rfl
  have h12 : fibOrder^[0] 12 = 12 := rfl
  have h6 : fibOrder^[1] 6 = 12 := by simp [fibOrder_six]
  have h9 : fibOrder^[1] 9 = 12 := by simp [fibOrder_nine]
  have h4 : fibOrder^[2] 4 = 12 := by simp [fibOrder_four, fibOrder_six]
  have h8 : fibOrder^[2] 8 = 12 := by simp [fibOrder_eight, fibOrder_six]
  have h3 : fibOrder^[3] 3 = 12 := by
    simp [Function.iterate_succ_apply', fibOrder_three, fibOrder_four, fibOrder_six]
  have h7 : fibOrder^[3] 7 = 12 := by
    simp [Function.iterate_succ_apply', fibOrder_seven, fibOrder_eight, fibOrder_six]
  have h2 : fibOrder^[4] 2 = 12 := by
    simp [Function.iterate_succ_apply', fibOrder_two, fibOrder_three, fibOrder_four, fibOrder_six]
  have h10 : fibOrder^[4] 10 = 60 := by
    simp [Function.iterate_succ_apply', fibOrder_ten, fibOrder_fifteen, fibOrder_twenty,
      fibOrder_thirty]
  have h11 : fibOrder^[5] 11 = 60 := by
    simp [Function.iterate_succ_apply', fibOrder_eleven, fibOrder_ten, fibOrder_fifteen,
      fibOrder_twenty, fibOrder_thirty]
  refine ⟨fixedPointOrder_eq_zero_of_isFibFixedPoint isFibFixedPoint_one, h1, ?_, h2, ?_, h3,
    ?_, h4, fixedPointOrder_eq_zero_of_isFibFixedPoint isFibFixedPoint_five, h5, ?_, h6,
    ?_, h7, ?_, h8, ?_, h9, ?_, h10, ?_, h11,
    fixedPointOrder_eq_zero_of_isFibFixedPoint isFibFixedPoint_twelve, h12⟩
  · refine fixedPointOrder_eq_of_pos (by decide) (by decide)
      (h2 ▸ isFibFixedPoint_twelve) ?_
    simp [Function.iterate_succ_apply', fibOrder_two, fibOrder_three, fibOrder_four,
      isFibFixedPoint_iff, fibOrder_six]
  · refine fixedPointOrder_eq_of_pos (by decide) (by decide)
      (h3 ▸ isFibFixedPoint_twelve) ?_
    simp [Function.iterate_succ_apply', fibOrder_three, fibOrder_four,
      isFibFixedPoint_iff, fibOrder_six]
  · refine fixedPointOrder_eq_of_pos (by decide) (by decide)
      (h4 ▸ isFibFixedPoint_twelve) ?_
    simp [fibOrder_four, isFibFixedPoint_iff, fibOrder_six]
  · refine fixedPointOrder_eq_of_pos (by decide) (by decide)
      (h6 ▸ isFibFixedPoint_twelve) ?_
    simp [isFibFixedPoint_iff, fibOrder_six]
  · refine fixedPointOrder_eq_of_pos (by decide) (by decide)
      (h7 ▸ isFibFixedPoint_twelve) ?_
    simp [Function.iterate_succ_apply', fibOrder_seven, fibOrder_eight,
      isFibFixedPoint_iff, fibOrder_six]
  · refine fixedPointOrder_eq_of_pos (by decide) (by decide)
      (h8 ▸ isFibFixedPoint_twelve) ?_
    simp [fibOrder_eight, isFibFixedPoint_iff, fibOrder_six]
  · refine fixedPointOrder_eq_of_pos (by decide) (by decide)
      (h9 ▸ isFibFixedPoint_twelve) ?_
    simp [isFibFixedPoint_iff, fibOrder_nine]
  · refine fixedPointOrder_eq_of_pos (by decide) (by decide)
      (h10 ▸ isFibFixedPoint_sixty) ?_
    simp [Function.iterate_succ_apply', fibOrder_ten, fibOrder_fifteen, fibOrder_twenty,
      isFibFixedPoint_iff, fibOrder_thirty]
  · refine fixedPointOrder_eq_of_pos (by decide) (by decide)
      (h11 ▸ isFibFixedPoint_sixty) ?_
    simp [Function.iterate_succ_apply', fibOrder_eleven, fibOrder_ten, fibOrder_fifteen,
      fibOrder_twenty, isFibFixedPoint_iff, fibOrder_thirty]

end Papers.arxiv_2309_14501
