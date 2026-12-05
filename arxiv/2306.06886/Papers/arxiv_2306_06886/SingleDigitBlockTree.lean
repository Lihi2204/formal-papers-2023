module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Brown-Sarre, Gerardo González Robert,
   Mumtaz Hussain, "Metrical properties of weighted products of consecutive L\"uroth digits",
   arXiv:2306.06886 (arXiv:2306.06886v1), https://arxiv.org/abs/2306.06886v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_06886.ExponentEquation
public import Papers.arxiv_2306_06886.LurothBasics

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Block Concatenation, Equal-Frequency Families, and Sparse Spike Schedules

This module provides the symbolic block-concatenation identities, lexicographic interval ordering,
equal-frequency pigeonhole block selection, and sparse spike scheduling lemmas supporting the
Hausdorff dimension lower bound for single-digit exponential Lüroth limsup sets along arbitrary
infinite index sets in Section 4 of Brown-Sarre, González Robert, and
Hussain (`arXiv:2306.06886v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2306_06886.lurothConvergent_cast`,
  `Papers.arxiv_2306_06886.lurothCylinderLength_cast`,
  `Papers.arxiv_2306_06886.lurothCylinderLength_add`,
  `Papers.arxiv_2306_06886.lurothConvergent_add`: reindexing and word-concatenation formulas
  for finite Lüroth convergents and cylinder lengths.
* `Papers.arxiv_2306_06886.lurothConvergent_nonneg`,
  `Papers.arxiv_2306_06886.lurothConvergent_add_len_le_one`,
  `Papers.arxiv_2306_06886.lurothConvergent_singleton`,
  `Papers.arxiv_2306_06886.lurothCylinderLength_singleton`,
  `Papers.arxiv_2306_06886.lurothConvergent_add_len_le_of_first_lt`: endpoint bounds,
  single-digit formulas, and reverse lexicographic ordering of Lüroth cylinder intervals.
* `Papers.arxiv_2306_06886.exists_uniformLength_lurothBlock`,
  `Papers.arxiv_2306_06886.exists_padded_lurothBlock`: equal-frequency pigeonhole block family
  on $\{2, \dots, M\}^N$ and padded exponential growth estimate below the pressure root.
* `Papers.arxiv_2306_06886.exists_sparse_spike_schedule`: sparse Cantor-tree spike schedule
  landing on any infinite subset $S \subseteq \mathbb{N}$ with spacing factor $R = 7 N + 23$.

## Source correspondence

* Section 4 (`\label{LEM:WWB-LUROTH}`, lines 714–725): block-tree concatenation, separation,
  pigeonhole block families, and subsequence spike scheduling for the lower bound on
  $\dim_{\mathrm{H}}\{x \in (0, 1] \mid B^n < d_n(x) \text{ for infinitely many } n \in S\}$.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2306_06886

/-! ### 1. Word Concatenation and Lexicographic Ordering of Lüroth Cylinders -/

/-- Reindexing a finite digit word along an equality of lengths preserves `lurothConvergent`. -/
theorem lurothConvergent_cast {n₁ n₂ : ℕ} (h : n₁ = n₂) (u : Fin n₂ → ℕ) :
    lurothConvergent (u ∘ Fin.cast h) = lurothConvergent u := by
  subst h; rfl

/-- Reindexing a finite digit word along an equality of lengths preserves
`lurothCylinderLength`. -/
theorem lurothCylinderLength_cast {n₁ n₂ : ℕ} (h : n₁ = n₂) (u : Fin n₂ → ℕ) :
    lurothCylinderLength (u ∘ Fin.cast h) = lurothCylinderLength u := by
  subst h; rfl

/-- Cylinder lengths are multiplicative under concatenation of finite digit words. -/
theorem lurothCylinderLength_add {m n : ℕ} (a : Fin m → ℕ) (b : Fin n → ℕ) :
    lurothCylinderLength (Fin.append a b) =
      lurothCylinderLength a * lurothCylinderLength b := by
  rw [lurothCylinderLength_def, lurothCylinderLength_def, lurothCylinderLength_def,
    Fin.prod_univ_add]
  congr 1 <;> refine Finset.prod_congr rfl fun i _ ↦ by simp [Fin.append]

/-- Concatenation formula for finite Lüroth convergents:
$\langle a b \rangle = \langle a \rangle + \lambda(I(a)) \langle b \rangle$. -/
theorem lurothConvergent_add {m n : ℕ} (a : Fin m → ℕ) (b : Fin n → ℕ) :
    lurothConvergent (Fin.append a b) =
      lurothConvergent a + lurothCylinderLength a * lurothConvergent b := by
  induction n with
  | zero =>
    have hb0 : b = Fin.elim0 := by ext i; exact i.elim0
    subst hb0
    have happ : Fin.append a Fin.elim0 = a ∘ Fin.cast (Nat.add_zero m) := by
      ext i; simp [Fin.append, Fin.addCases]
      congr 1
    rw [happ, lurothConvergent_cast, lurothConvergent_zero, mul_zero, add_zero]
  | succ n ih =>
    let b' : Fin n → ℕ := Fin.init b
    let d : ℕ := b (Fin.last n)
    have hsplit : Fin.append a (Fin.snoc b' d) =
        Fin.snoc (Fin.append a b') d ∘ Fin.cast (Nat.add_assoc m n 1).symm := by
      ext i
      by_cases hi : i.1 < m
      · let j : Fin m := ⟨i.1, hi⟩
        have hi_eq : i = Fin.castAdd (n + 1) j := Fin.ext rfl
        have hcast_eq : Fin.cast (Nat.add_assoc m n 1).symm i = (Fin.castAdd n j).castSucc :=
          Fin.ext rfl
        rw [Function.comp_apply, hcast_eq, hi_eq, Fin.append_left, Fin.snoc_castSucc,
          Fin.append_left]
      · by_cases hi2 : i.1 < m + n
        · let j : Fin n := ⟨i.1 - m, by omega⟩
          have hi_eq : i = Fin.natAdd m j.castSucc := Fin.ext (by dsimp [j]; omega)
          have hcast_eq : Fin.cast (Nat.add_assoc m n 1).symm i = (Fin.natAdd m j).castSucc :=
            Fin.ext (by dsimp [j]; omega)
          rw [Function.comp_apply, hcast_eq, hi_eq, Fin.append_right, Fin.snoc_castSucc,
            Fin.snoc_castSucc, Fin.append_right]
        · have hi_eq : i = Fin.natAdd m (Fin.last n) := Fin.ext (by dsimp; omega)
          have hcast_eq : Fin.cast (Nat.add_assoc m n 1).symm i = Fin.last (m + n) :=
            Fin.ext (by dsimp; omega)
          rw [Function.comp_apply, hcast_eq, hi_eq, Fin.append_right, Fin.snoc_last,
            Fin.snoc_last]
    rw [(Fin.snoc_init_self b).symm, hsplit, lurothConvergent_cast, lurothConvergent_snoc,
      lurothConvergent_snoc, ih b', lurothCylinderLength_add]
    ring

/-- Every valid finite Lüroth word has nonnegative convergent. -/
theorem lurothConvergent_nonneg {m : ℕ} (a : Fin m → ℕ) (ha : ∀ j, 2 ≤ a j) :
    0 ≤ lurothConvergent a := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [lurothConvergent_def]; simp
  · exact (lurothConvergent_pos hm ha).le

/-- The upper endpoint $\langle a \rangle + \lambda(I(a))$ of any valid Lüroth cylinder lies
at most $1$. -/
theorem lurothConvergent_add_len_le_one {m : ℕ} (a : Fin m → ℕ) (ha : ∀ j, 2 ≤ a j) :
    lurothConvergent a + lurothCylinderLength a ≤ 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [lurothConvergent_zero, lurothCylinderLength_zero]; norm_num
  · rw [← lurothUpperEndpoint_sub_lurothConvergent hm ha, add_sub_cancel]
    exact lurothUpperEndpoint_le_one hm ha

/-- The convergent of a single-digit word $(d)$ is $1 / d$. -/
theorem lurothConvergent_singleton (d : ℕ) :
    lurothConvergent (![d] : Fin 1 → ℕ) = 1 / (d : ℝ) := by
  have : (![d] : Fin 1 → ℕ) = Fin.snoc (![] : Fin 0 → ℕ) d := by ext i; fin_cases i; rfl
  rw [this, lurothConvergent_snoc, lurothConvergent_zero, lurothCylinderLength_zero]; simp

/-- The cylinder length of a single-digit word $(d)$ is $1 / (d (d - 1))$. -/
theorem lurothCylinderLength_singleton (d : ℕ) :
    lurothCylinderLength (![d] : Fin 1 → ℕ) = 1 / ((d : ℝ) * ((d : ℝ) - 1)) := by
  have : (![d] : Fin 1 → ℕ) = Fin.snoc (![] : Fin 0 → ℕ) d := by ext i; fin_cases i; rfl
  rw [this, lurothCylinderLength_snoc, lurothCylinderLength_zero]; simp

/-- Lexicographically larger cylinder words lie to the left of smaller ones: if $a$ and $b$ first
differ at $j_0$ with $a_{j_0} < b_{j_0}$, then $\langle b \rangle + \lambda(I(b)) \le
\langle a \rangle$. -/
theorem lurothConvergent_add_len_le_of_first_lt {m : ℕ} {a b : Fin m → ℕ}
    (ha : ∀ j, 2 ≤ a j) (hb : ∀ j, 2 ≤ b j)
    (hdiff : ∃ j : Fin m, (∀ i : Fin m, i < j → a i = b i) ∧ a j < b j) :
    lurothConvergent b + lurothCylinderLength b ≤ lurothConvergent a := by
  obtain ⟨j₀, hpre, hlt⟩ := hdiff
  let p : Fin j₀.1 → ℕ := fun i ↦ a ⟨i.1, by omega⟩
  let q_a : Fin (m - j₀.1) → ℕ := fun i ↦ a ⟨j₀.1 + i.1, by omega⟩
  let q_b : Fin (m - j₀.1) → ℕ := fun i ↦ b ⟨j₀.1 + i.1, by omega⟩
  have hdecomp_a : a = Fin.append p q_a ∘ Fin.cast (Nat.add_sub_of_le j₀.2.le).symm := by
    ext i; by_cases hi : i.1 < j₀.1
    · simp [Fin.append, Fin.addCases, hi, p]
    · simp [Fin.append, Fin.addCases, hi, q_a, Nat.add_sub_of_le (Nat.le_of_not_lt hi)]
  have hdecomp_b : b = Fin.append p q_b ∘ Fin.cast (Nat.add_sub_of_le j₀.2.le).symm := by
    ext i; by_cases hi : i.1 < j₀.1
    · simp [Fin.append, Fin.addCases, hi, p, hpre i hi]
    · simp [Fin.append, Fin.addCases, hi, q_b, Nat.add_sub_of_le (Nat.le_of_not_lt hi)]
  rw [hdecomp_a, hdecomp_b, lurothConvergent_cast, lurothConvergent_cast,
    lurothCylinderLength_cast, lurothConvergent_add, lurothConvergent_add,
    lurothCylinderLength_add, add_assoc, ← mul_add]
  have hp_pos : 0 < lurothCylinderLength p := lurothCylinderLength_pos fun i ↦ ha ⟨i.1, by omega⟩
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hp_pos.le)
  let m' : ℕ := m - j₀.1
  have hm' : 1 ≤ m' := by dsimp [m']; omega
  let a0 : ℕ := q_a ⟨0, hm'⟩
  let b0 : ℕ := q_b ⟨0, hm'⟩
  let ta : Fin (m' - 1) → ℕ := fun i ↦ q_a ⟨i.1 + 1, by omega⟩
  let tb : Fin (m' - 1) → ℕ := fun i ↦ q_b ⟨i.1 + 1, by omega⟩
  have hqa_app : q_a = Fin.append ![a0] ta ∘ Fin.cast (by omega : m' = 1 + (m' - 1)) := by
    ext i; rcases Nat.eq_zero_or_pos i.1 with h0 | hpos
    · have hi1 : i.1 < 1 := by omega
      simp only [Function.comp_apply, Fin.append, Fin.addCases, Fin.val_cast, hi1, ↓reduceDIte,
        Matrix.cons_val_fin_one, a0]
      exact congr_arg q_a (Fin.ext h0)
    · simp [Fin.append, Fin.addCases, hpos.ne', ta, Nat.sub_add_cancel hpos]
  have hqb_app : q_b = Fin.append ![b0] tb ∘ Fin.cast (by omega : m' = 1 + (m' - 1)) := by
    ext i; rcases Nat.eq_zero_or_pos i.1 with h0 | hpos
    · have hi1 : i.1 < 1 := by omega
      simp only [Function.comp_apply, Fin.append, Fin.addCases, Fin.val_cast, hi1, ↓reduceDIte,
        Matrix.cons_val_fin_one, b0]
      exact congr_arg q_b (Fin.ext h0)
    · simp [Fin.append, Fin.addCases, hpos.ne', tb, Nat.sub_add_cancel hpos]
  rw [hqa_app, hqb_app, lurothConvergent_cast, lurothConvergent_cast, lurothCylinderLength_cast,
    lurothConvergent_add, lurothConvergent_add, lurothCylinderLength_add,
    lurothConvergent_singleton, lurothConvergent_singleton,
    lurothCylinderLength_singleton, lurothCylinderLength_singleton, add_assoc, ← mul_add]
  have htb_le1 := lurothConvergent_add_len_le_one tb (fun i ↦ hb _)
  have hta_nonneg := lurothConvergent_nonneg ta (fun i ↦ ha _)
  have ha0_real : (2 : ℝ) ≤ (a0 : ℝ) := by exact_mod_cast (ha _ : 2 ≤ a0)
  have hb0_real : (a0 : ℝ) + 1 ≤ (b0 : ℝ) := by exact_mod_cast (hlt : a0 + 1 ≤ b0)
  have hb_pos : 0 < 1 / ((b0 : ℝ) * ((b0 : ℝ) - 1)) := by
    have : 0 < (b0 : ℝ) * ((b0 : ℝ) - 1) := by nlinarith
    positivity
  have hb_eq : 1 / (b0 : ℝ) + 1 / ((b0 : ℝ) * ((b0 : ℝ) - 1)) = 1 / ((b0 : ℝ) - 1) := by
    have hb0_ne : (b0 : ℝ) ≠ 0 := by linarith
    have hb1_ne : (b0 : ℝ) - 1 ≠ 0 := by linarith
    field_simp; ring
  have hmid : 1 / ((b0 : ℝ) - 1) ≤ 1 / (a0 : ℝ) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  have ha_pos : 0 ≤ 1 / ((a0 : ℝ) * ((a0 : ℝ) - 1)) := by
    have : 0 ≤ (a0 : ℝ) * ((a0 : ℝ) - 1) := by nlinarith
    positivity
  nlinarith [mul_le_mul_of_nonneg_left htb_le1 hb_pos.le, mul_nonneg ha_pos hta_nonneg]

/-! ### 2. Equal-Frequency Pigeonhole Block Family -/

/-- Pigeonhole on $\{2, \dots, M\}^N$: finds an equal-frequency subset $W$ with constant cylinder
length $L$ and $|W| \cdot L^s \ge \bigl(\sum_{d=2}^M (d (d - 1))^{-s}\bigr)^N /
(N + 1)^{M - 1}$. -/
theorem exists_uniformLength_lurothBlock (M N : ℕ) (hM : 2 ≤ M) (s : ℝ) :
    ∃ (W : Finset (Fin N → ℕ)) (L : ℝ),
      0 < L ∧ W.Nonempty ∧
      (∀ w ∈ W, ∀ j, 2 ≤ w j ∧ w j ≤ M) ∧
      (∀ w ∈ W, lurothCylinderLength w = L) ∧
      ((∑ d ∈ Finset.Icc 2 M, (1 / ((d : ℝ) * ((d : ℝ) - 1))) ^ s) ^ N) /
          ((N + 1 : ℕ) ^ (M - 1) : ℝ) ≤
        (W.card : ℝ) * L ^ s := by
  let S : Finset (Fin N → ℕ) := Fintype.piFinset fun _ : Fin N ↦ Finset.Icc 2 M
  let prof (w : Fin N → ℕ) : Fin (M - 1) → ℕ :=
    fun a ↦ (Finset.univ.filter fun j : Fin N ↦ w j = a.1 + 2).card
  let P : Finset (Fin (M - 1) → ℕ) :=
    Fintype.piFinset fun _ : Fin (M - 1) ↦ Finset.Icc 0 N
  have hS_sub : ∀ w ∈ S, prof w ∈ P := fun w _ ↦ by
    rw [Fintype.mem_piFinset]; intro a; rw [Finset.mem_Icc]
    exact ⟨Nat.zero_le _, (Finset.card_filter_le _ _).trans (by simp)⟩
  have hP_card : P.card = (N + 1) ^ (M - 1) := by
    dsimp [P]; rw [Fintype.card_piFinset]
    simp [Nat.card_Icc, Finset.prod_const, Fintype.card_fin]
  have hlen_prof : ∀ {w₁ w₂ : Fin N → ℕ}, w₁ ∈ S → w₂ ∈ S → prof w₁ = prof w₂ →
      lurothCylinderLength w₁ = lurothCylinderLength w₂ := by
    intro w₁ w₂ hw₁ hw₂ heq
    have hprod_fib : ∀ w ∈ S, lurothCylinderLength w =
        ∏ a : Fin (M - 1),
          (1 / (((a.1 + 2 : ℕ) : ℝ) * (((a.1 + 2 : ℕ) : ℝ) - 1))) ^ (prof w a) := by
      intro w hw; rw [lurothCylinderLength_def]
      have hmaps : ∀ j ∈ (Finset.univ : Finset (Fin N)),
          (⟨w j - 2, by have := Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hw) j); omega⟩ :
            Fin (M - 1)) ∈ (Finset.univ : Finset (Fin (M - 1))) := fun _ _ ↦ Finset.mem_univ _
      rw [← Finset.prod_fiberwise_of_maps_to hmaps
        (fun j ↦ 1 / ((w j : ℝ) * ((w j : ℝ) - 1)))]
      refine Finset.prod_congr rfl fun a _ ↦ ?_
      have hfilt : (Finset.univ.filter fun j : Fin N ↦
          (⟨w j - 2, by have := Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hw) j); omega⟩ :
            Fin (M - 1)) = a) =
          Finset.univ.filter fun j : Fin N ↦ w j = a.1 + 2 := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
        have := Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hw) j); omega
      rw [hfilt]
      calc ∏ j ∈ Finset.univ.filter (fun j : Fin N ↦ w j = a.1 + 2),
              1 / ((w j : ℝ) * ((w j : ℝ) - 1))
          = ∏ _j ∈ Finset.univ.filter (fun j : Fin N ↦ w j = a.1 + 2),
              (1 / (((a.1 + 2 : ℕ) : ℝ) * (((a.1 + 2 : ℕ) : ℝ) - 1))) :=
            Finset.prod_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]
        _ = (1 / (((a.1 + 2 : ℕ) : ℝ) * (((a.1 + 2 : ℕ) : ℝ) - 1))) ^ (prof w a) := by
            rw [Finset.prod_const]
    rw [hprod_fib w₁ hw₁, hprod_fib w₂ hw₂, heq]
  let Q : ℝ := ∑ d ∈ Finset.Icc 2 M, (1 / ((d : ℝ) * ((d : ℝ) - 1))) ^ s
  have hsum_eq : ∑ p ∈ P, ∑ w ∈ S with prof w = p, (lurothCylinderLength w) ^ s = Q ^ N := by
    rw [Finset.sum_fiberwise_of_maps_to hS_sub (fun w ↦ (lurothCylinderLength w) ^ s)]
    dsimp [Q, S]
    have hterm : ∀ w ∈ Fintype.piFinset (fun _ : Fin N ↦ Finset.Icc 2 M),
        (lurothCylinderLength w) ^ s =
          ∏ j : Fin N, (1 / ((w j : ℝ) * ((w j : ℝ) - 1))) ^ s := by
      intro w hw
      rw [lurothCylinderLength_def, ← Real.finsetProd_rpow _ _ fun j _ ↦ ?_]
      have hj : (2 : ℝ) ≤ (w j : ℝ) := by
        exact_mod_cast (Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hw) j)).1
      have : 0 < (w j : ℝ) * ((w j : ℝ) - 1) := by nlinarith
      positivity
    rw [Finset.sum_congr rfl hterm, ← Finset.prod_univ_sum (fun _ : Fin N ↦ Finset.Icc 2 M)
      (fun _ d ↦ (1 / ((d : ℝ) * ((d : ℝ) - 1))) ^ s)]
    simp [Finset.prod_const, Fintype.card_fin]
  have hQ_pos : 0 < Q := Finset.sum_pos (fun d hd ↦ by
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd).1
    have : 0 < (d : ℝ) * ((d : ℝ) - 1) := by nlinarith
    positivity) ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, hM⟩⟩
  have hP_ne : P.Nonempty := ⟨prof (fun _ ↦ 2), hS_sub (fun _ ↦ 2)
    (Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_Icc.mpr ⟨le_rfl, hM⟩)⟩
  obtain ⟨p₀, _, hp₀_max⟩ :=
    Finset.exists_max_image P (fun p ↦ ∑ w ∈ S with prof w = p, (lurothCylinderLength w) ^ s) hP_ne
  let W : Finset (Fin N → ℕ) := S.filter fun w ↦ prof w = p₀
  have hsum_le_card : Q ^ N ≤ (P.card : ℝ) * ∑ w ∈ W, (lurothCylinderLength w) ^ s := by
    calc Q ^ N = ∑ p ∈ P, ∑ w ∈ S with prof w = p, (lurothCylinderLength w) ^ s := hsum_eq.symm
      _ ≤ ∑ _p ∈ P, ∑ w ∈ W, (lurothCylinderLength w) ^ s :=
          Finset.sum_le_sum fun p hp ↦ hp₀_max p hp
      _ = (P.card : ℝ) * ∑ w ∈ W, (lurothCylinderLength w) ^ s := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hW_ne : W.Nonempty := by
    by_contra hmt; rw [Finset.not_nonempty_iff_eq_empty] at hmt
    rw [hmt, Finset.sum_empty, mul_zero] at hsum_le_card; linarith [pow_pos hQ_pos N]
  have ⟨w₀, hw₀⟩ := hW_ne
  have hw₀S : w₀ ∈ S := (Finset.mem_filter.mp hw₀).1
  let L : ℝ := lurothCylinderLength w₀
  have hL_pos : 0 < L :=
    lurothCylinderLength_pos fun j ↦ (Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hw₀S) j)).1
  have hW_len : ∀ w ∈ W, lurothCylinderLength w = L := fun w hw ↦
    hlen_prof (Finset.mem_filter.mp hw).1 hw₀S
      ((Finset.mem_filter.mp hw).2.trans (Finset.mem_filter.mp hw₀).2.symm)
  refine ⟨W, L, hL_pos, hW_ne, fun w hw j ↦
    Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp hw).1) j), hW_len, ?_⟩
  have hsum_W : ∑ w ∈ W, (lurothCylinderLength w) ^ s = (W.card : ℝ) * L ^ s := by
    rw [Finset.sum_congr rfl fun w hw ↦ by rw [hW_len w hw], Finset.sum_const, nsmul_eq_mul]
  rw [hsum_W, hP_card, Nat.cast_pow] at hsum_le_card
  refine (div_le_iff₀ (by positivity : (0 : ℝ) < ((N + 1 : ℕ) ^ (M - 1) : ℝ))).mpr ?_
  rw [mul_comm]
  exact hsum_le_card

private lemma id_strictMono_Ioi : StrictMonoOn (id : ℝ → ℝ) (Set.Ioi 0) := fun _ _ _ _ h ↦ h
private lemma id_cont_Ioi : ContinuousOn (id : ℝ → ℝ) (Set.Ioi 0) := continuous_id.continuousOn
private lemma id_pos_Ioi : ∀ s > 0, 0 < (id : ℝ → ℝ) s := fun _ hs ↦ hs

/-- Constructs an equal-frequency block family $W \subseteq \{2, \dots, M\}^N$ padded with digit
$3$ satisfying $4 B^{s (N + 1) + 2 s} \le |W| (L / 6)^s$ and $4 \le B^N$ for any
$s \in (0, s_0(B, \mathrm{id}))$. -/
theorem exists_padded_lurothBlock {B s : ℝ} (hB : 1 < B) (hs0 : 0 < s)
    (hs_lt : s < genInfPressureRoot B id) :
    ∃ (N : ℕ) (W : Finset (Fin N → ℕ)) (L : ℝ),
      4 ≤ N ∧ 4 ≤ B ^ N ∧ 0 < L ∧ L ≤ 1 ∧ 2 ≤ W.card ∧
      (∀ w ∈ W, ∀ j, 2 ≤ w j) ∧ (∀ w ∈ W, lurothCylinderLength w = L) ∧
      4 * B ^ (s * ((N + 1 : ℕ) : ℝ) + 2 * s) ≤ (W.card : ℝ) * (L / 6) ^ s := by
  have hB0 : 0 < B := zero_lt_one.trans hB
  have hP_gt1 : 1 < genInfinitePressure B id s :=
    (lt_genInfPressureRoot_iff hB id_strictMono_Ioi id_cont_Ioi id_pos_Ioi).mp hs_lt
  obtain ⟨M, hM4, hM_gt1⟩ : ∃ M : ℕ, 4 ≤ M ∧
      1 < (∑ d ∈ Finset.Icc 2 M, (1 / ((d : ℝ) * ((d : ℝ) - 1))) ^ s) / B ^ s := by
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
      ((tendsto_ofReal_genFinitePressure hB0 id s).eventually (lt_mem_nhds hP_gt1))
    refine ⟨max 4 M₀, le_max_left 4 M₀, ?_⟩
    have hlt := ENNReal.one_lt_ofReal.mp (hM₀ _ (le_max_right 4 M₀))
    rw [genFinitePressure_def] at hlt
    refine hlt.trans_eq ?_; rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd).1
    have hd1 : 0 < (d : ℝ) - 1 := by linarith
    rw [Real.div_rpow (by norm_num) (by positivity), Real.one_rpow,
      Real.mul_rpow (by positivity) hd1.le, id_eq]
    ring
  let Q : ℝ := ∑ d ∈ Finset.Icc 2 M, (1 / ((d : ℝ) * ((d : ℝ) - 1))) ^ s
  let C_blk : ℝ := 4 * (6 : ℝ) ^ s * B ^ (3 * s)
  have hQ_pos : 0 < Q := (div_pos_iff_of_pos_right (Real.rpow_pos_of_pos hB0 s)).mp
    (zero_lt_one.trans hM_gt1)
  have htend_blk : Tendsto (fun N : ℕ ↦
      (Q / B ^ s) ^ N / (((N + 1 : ℕ) : ℝ) ^ (M - 1) * C_blk)) atTop atTop := by
    have h1 := (tendsto_pow_const_div_const_pow_of_one_lt (M - 1) hM_gt1).comp
      (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun N : ℕ ↦
        (((N + 1 : ℕ) : ℝ) ^ (M - 1) * C_blk) / (Q / B ^ s) ^ N) atTop (𝓝 0) := by
      have hmul := h1.const_mul (C_blk * (Q / B ^ s))
      rw [mul_zero] at hmul
      refine hmul.congr fun N ↦ ?_
      change C_blk * (Q / B ^ s) * (((N + 1 : ℕ) : ℝ) ^ (M - 1) / (Q / B ^ s) ^ (N + 1)) =
        (((N + 1 : ℕ) : ℝ) ^ (M - 1) * C_blk) / (Q / B ^ s) ^ N
      have hBs_ne : B ^ s ≠ 0 := (Real.rpow_pos_of_pos hB0 s).ne'
      have hq0 : Q / B ^ s ≠ 0 := (zero_lt_one.trans hM_gt1).ne'
      rw [pow_succ]; field_simp [hq0, hQ_pos.ne', hBs_ne]
    have ht0 : Tendsto (fun N : ℕ ↦
        (((N + 1 : ℕ) : ℝ) ^ (M - 1) * C_blk) / (Q / B ^ s) ^ N) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h2
        (Eventually.of_forall fun N ↦ by rw [Set.mem_Ioi]; positivity)
    exact (tendsto_inv_nhdsGT_zero.comp ht0).congr fun N ↦ by rw [Function.comp_apply, inv_div]
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (htend_blk.eventually_ge_atTop 1)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt hB).eventually_ge_atTop 4)
  let N : ℕ := max 4 (max N₀ N₁)
  have hBN : 4 ≤ B ^ N := hN₁ N (le_trans (le_max_right _ _) (le_max_right _ _))
  have hratio_ge : ((N + 1 : ℕ) : ℝ) ^ (M - 1) * C_blk ≤ (Q / B ^ s) ^ N :=
    (one_le_div (by positivity)).mp (hN₀ N (le_trans (le_max_left _ _) (le_max_right _ _)))
  obtain ⟨W, L, hL_pos, hW_ne, hW_mem, hW_len, hW_card_bound⟩ :=
    exists_uniformLength_lurothBlock M N (by omega) s
  have hW_ge2 : ∀ w ∈ W, ∀ j, 2 ≤ w j := fun w hw j ↦ (hW_mem w hw j).1
  have hL_le1 : L ≤ 1 := by
    obtain ⟨w₀, hw₀⟩ := hW_ne; rw [← hW_len w₀ hw₀, lurothCylinderLength_def]
    calc ∏ j : Fin N, 1 / ((w₀ j : ℝ) * ((w₀ j : ℝ) - 1))
        ≤ ∏ _j : Fin N, (1 : ℝ) :=
          Finset.prod_le_prod₀ (fun j _ ↦ by
            have hj : (2 : ℝ) ≤ (w₀ j : ℝ) := by exact_mod_cast hW_ge2 w₀ hw₀ j
            have : (0 : ℝ) < (w₀ j : ℝ) * ((w₀ j : ℝ) - 1) := by nlinarith
            positivity) (fun j _ ↦ by
            have hj : (2 : ℝ) ≤ (w₀ j : ℝ) := by exact_mod_cast hW_ge2 w₀ hw₀ j
            exact div_le_one_of_le₀ (by nlinarith) (by nlinarith))
      _ = 1 := by simp
  have hW_key : B ^ (s * (N : ℝ)) * C_blk ≤ (W.card : ℝ) * L ^ s := by
    have hpow_eq : (B ^ s) ^ N = B ^ (s * (N : ℝ)) := by
      rw [← Real.rpow_natCast (B ^ s) N, ← Real.rpow_mul hB0.le]
    have h1 : (((N + 1 : ℕ) : ℝ) ^ (M - 1) * C_blk) * B ^ (s * (N : ℝ)) ≤ Q ^ N := by
      rw [← hpow_eq]
      exact (le_div_iff₀ (pow_pos (Real.rpow_pos_of_pos hB0 s) N)).mp
        (hratio_ge.trans_eq (div_pow _ _ _))
    have h2 : B ^ (s * (N : ℝ)) * C_blk ≤ Q ^ N / ((N + 1 : ℕ) : ℝ) ^ (M - 1) :=
      (le_div_iff₀ (by positivity : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) ^ (M - 1))).mpr
        (by linarith [h1])
    exact h2.trans hW_card_bound
  have hKL_key : 4 * B ^ (s * ((N + 1 : ℕ) : ℝ) + 2 * s) ≤ (W.card : ℝ) * (L / 6) ^ s := by
    have h6s_pos : 0 < (6 : ℝ) ^ s := by positivity
    rw [Real.div_rpow hL_pos.le (by norm_num : (0 : ℝ) ≤ 6), ← mul_div_assoc]
    refine le_trans ?_ (div_le_div_of_nonneg_right hW_key h6s_pos.le)
    have hB_exp : B ^ (s * ((N + 1 : ℕ) : ℝ) + 2 * s) = B ^ (s * (N : ℝ)) * B ^ (3 * s) := by
      rw [← Real.rpow_add hB0]; congr 1; push_cast; ring
    have heq : 4 * B ^ (s * ((N + 1 : ℕ) : ℝ) + 2 * s) =
        B ^ (s * (N : ℝ)) * C_blk / (6 : ℝ) ^ s := by
      dsimp [C_blk]; rw [hB_exp]; field_simp [h6s_pos.ne']
    exact heq.le
  have hK_ge2 : 2 ≤ W.card := by
    have hB1 : 1 ≤ B ^ (s * ((N + 1 : ℕ) : ℝ) + 2 * s) :=
      Real.one_le_rpow hB.le (by positivity)
    have hLs1 : (L / 6) ^ s ≤ 1 := Real.rpow_le_one (by positivity) (by linarith) hs0.le
    have hK4 : (4 : ℝ) ≤ (W.card : ℝ) := by nlinarith
    exact_mod_cast (by linarith : (2 : ℝ) ≤ (W.card : ℝ))
  exact ⟨N, W, L, le_max_left _ _, hBN, hL_pos, hL_le1, hK_ge2, hW_ge2, hW_len, hKL_key⟩

/-! ### 3. Sparse Spike Schedule Along an Arbitrary Infinite Index Set -/

/-- Builds a sparse spike schedule landing on an infinite index set $S \subseteq \mathbb{N}$
with spacing factor $R = 7 N + 23$ and block length $N + 1$. -/
theorem exists_sparse_spike_schedule (N : ℕ) {S : Set ℕ} (hS : S.Infinite) :
    let R := 7 * N + 23
    ∃ (target rem spkLvl : ℕ → ℕ) (isSpk : ℕ → Bool) (spkCnt blockCnt stepLen digCnt : ℕ → ℕ),
      (∀ r, target r ∈ S ∧ 2 ≤ target r ∧ N ≤ target r) ∧
      StrictMono target ∧ (∀ m, m + 2 ≤ target m) ∧
      (∀ m, ∑ r' ∈ Finset.range (m + 1), target r' ≤ 2 * target m) ∧
      (∀ r, rem r ≤ N) ∧ StrictMono spkLvl ∧
      (∀ j, isSpk j = true ↔ ∃ r, spkLvl r = j) ∧
      (∀ k, blockCnt k = ((Finset.range k).filter fun j ↦ isSpk j = false).card ∧
        spkCnt k = ((Finset.range k).filter fun j ↦ isSpk j = true).card ∧
        blockCnt k + spkCnt k = k ∧ R * spkCnt k ≤ blockCnt k) ∧
      (∀ k, (Finset.range k).filter (fun j ↦ isSpk j = true) =
          (Finset.range (spkCnt k)).image spkLvl ∧
        (∀ r, spkLvl r < k ↔ r < spkCnt k)) ∧
      (∀ {k}, isSpk k = true → k = spkLvl (spkCnt k)) ∧
      (∀ r, spkCnt (spkLvl r) = r ∧ R ≤ blockCnt (spkLvl 0) ∧
        (R - 1) * target r ≤ blockCnt (spkLvl (r + 1)) ∧
        target r ≤ (blockCnt (spkLvl r) + (r + 1)) * (N + 1)) ∧
      Monotone blockCnt ∧
      (∀ j, stepLen j = if isSpk j then rem (spkCnt j) + 1 else N + 1) ∧
      digCnt 0 = 0 ∧ (∀ k, digCnt (k + 1) = digCnt k + stepLen k) ∧
      (∀ r, digCnt (spkLvl r + 1) = target r) := by
  classical
  dsimp only
  let R : ℕ := 7 * N + 23
  have hR_ge23 : 23 ≤ R := by dsimp [R]; omega
  have hRN : 2 ≤ R * (N + 1) := by nlinarith
  have hex_gt : ∀ b : ℕ, ∃ n, n ∈ S ∧ b < n := fun b ↦ by
    obtain ⟨n, hnb, hnS⟩ :=
      Filter.frequently_atTop.mp (Nat.frequently_atTop_iff_infinite.mpr hS) (b + 1)
    exact ⟨n, hnS, by omega⟩
  let nextInS (b : ℕ) : ℕ := (hex_gt b).choose
  let target : ℕ → ℕ := Nat.rec (nextInS (R * (N + 1) + (N + 1)))
    (fun _ prev ↦ nextInS (R * (N + 1) * prev + (N + 2)))
  have htarget_mem : ∀ r, target r ∈ S := fun r ↦ by cases r <;> exact (hex_gt _).choose_spec.1
  have htarget0 : R * (N + 1) + (N + 1) < target 0 := (hex_gt _).choose_spec.2
  have htarget_succ : ∀ r, R * (N + 1) * target r + (N + 2) < target (r + 1) :=
    fun r ↦ (hex_gt _).choose_spec.2
  have htarget_ge2 : ∀ r, 2 ≤ target r := fun r ↦ by
    induction r with
    | zero => nlinarith
    | succ r ih => have := htarget_succ r; nlinarith
  have htarget_double : ∀ r, 2 * target r ≤ target (r + 1) := fun r ↦ by
    have := htarget_succ r; have := htarget_ge2 r; nlinarith
  have htarget_strict : StrictMono target := strictMono_nat_of_lt_succ fun r ↦ by
    have := htarget_double r; have := htarget_ge2 r; omega
  have htarget_ge_add2 : ∀ m, m + 2 ≤ target m := fun m ↦ by
    induction m with
    | zero => exact htarget_ge2 0
    | succ m ih => have := htarget_double m; omega
  have htarget_sum_le : ∀ m, ∑ r' ∈ Finset.range (m + 1), target r' ≤ 2 * target m := fun m ↦ by
    induction m with
    | zero => simp; omega
    | succ m ih => rw [Finset.sum_range_succ]; have := htarget_double m; omega
  let q : ℕ → ℕ
    | 0 => (target 0 - 1) / (N + 1)
    | r + 1 => (target (r + 1) - target r - 1) / (N + 1)
  let rem : ℕ → ℕ
    | 0 => (target 0 - 1) % (N + 1)
    | r + 1 => (target (r + 1) - target r - 1) % (N + 1)
  have hrem_le : ∀ r, rem r ≤ N := fun r ↦ by
    cases r <;> exact Nat.lt_succ_iff.mp (Nat.mod_lt _ (by omega))
  have hq0_ge : R ≤ q 0 := by
    change R ≤ (target 0 - 1) / (N + 1)
    rw [Nat.le_div_iff_mul_le (by omega)]
    omega
  have hq_succ_ge : ∀ r, (R - 1) * target r + 1 ≤ q (r + 1) := fun r ↦ by
    change (R - 1) * target r + 1 ≤ (target (r + 1) - target r - 1) / (N + 1)
    rw [Nat.le_div_iff_mul_le (by omega)]
    have h1 := htarget_succ r; have h2 := htarget_ge2 r
    have hmul : (R - 1) * target r * (N + 1) + target r * (N + 1) = R * (N + 1) * target r := by
      calc (R - 1) * target r * (N + 1) + target r * (N + 1)
          = ((R - 1) + 1) * (N + 1) * target r := by ring
        _ = R * (N + 1) * target r := by rw [Nat.sub_add_cancel (by omega)]
    have hsub : target (r + 1) - target r - 1 + target r + 1 = target (r + 1) := by
      have := htarget_double r; omega
    nlinarith
  have hq_ge_R : ∀ r, R ≤ q r := fun r ↦ by
    cases r with
    | zero => exact hq0_ge
    | succ r =>
      have := hq_succ_ge r; have := htarget_ge2 r
      have hR1 : R - 1 + 1 = R := Nat.sub_add_cancel (by omega)
      nlinarith
  have hq0_eq : q 0 * (N + 1) + rem 0 + 1 = target 0 := by
    change (target 0 - 1) / (N + 1) * (N + 1) + (target 0 - 1) % (N + 1) + 1 = target 0
    have hdm := Nat.div_add_mod (target 0 - 1) (N + 1)
    have hmc := Nat.mul_comm ((target 0 - 1) / (N + 1)) (N + 1)
    have := htarget_ge2 0; omega
  have hq_succ_eq : ∀ r, target r + q (r + 1) * (N + 1) + rem (r + 1) + 1 = target (r + 1) :=
    fun r ↦ by
      change target r + (target (r + 1) - target r - 1) / (N + 1) * (N + 1) +
        (target (r + 1) - target r - 1) % (N + 1) + 1 = target (r + 1)
      have hdm := Nat.div_add_mod (target (r + 1) - target r - 1) (N + 1)
      have hmc := Nat.mul_comm ((target (r + 1) - target r - 1) / (N + 1)) (N + 1)
      have := htarget_double r; have := htarget_ge2 r; omega
  let spkLvl : ℕ → ℕ := Nat.rec (q 0) (fun r prev ↦ prev + 1 + q (r + 1))
  have hspk_strict : StrictMono spkLvl := strictMono_nat_of_lt_succ fun r ↦ by
    change spkLvl r < spkLvl r + 1 + q (r + 1); omega
  let isSpk (j : ℕ) : Bool := @decide (∃ r : ℕ, spkLvl r = j) (Classical.propDecidable _)
  have hisSpk_iff : ∀ j, isSpk j = true ↔ ∃ r, spkLvl r = j := fun j ↦ by
    dsimp [isSpk]; exact decide_eq_true_iff
  let spkCnt (k : ℕ) : ℕ := ((Finset.range k).filter fun j ↦ isSpk j = true).card
  let blockCnt (k : ℕ) : ℕ := ((Finset.range k).filter fun j ↦ isSpk j = false).card
  have hcnt_add : ∀ k, blockCnt k + spkCnt k = k := fun k ↦ by
    dsimp [blockCnt, spkCnt]
    have hnot : (Finset.range k).filter (fun j ↦ isSpk j = false) =
        (Finset.range k).filter (fun j ↦ ¬ isSpk j = true) := by ext j; simp
    rw [hnot, add_comm]
    simpa using Finset.card_filter_add_card_filter_not (s := Finset.range k)
      (p := fun j ↦ isSpk j = true)
  have hblockCnt_mono : Monotone blockCnt := fun _ _ hab ↦
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hab))
  have hspk_struct : ∀ k,
      (Finset.range k).filter (fun j ↦ isSpk j = true) =
        (Finset.range (spkCnt k)).image spkLvl ∧
      (∀ r, spkLvl r < k ↔ r < spkCnt k) := by
    intro k; induction k with
    | zero => simp [spkCnt]
    | succ k ih =>
      cases hk : isSpk k with
      | false =>
        have hfilt : (Finset.range (k + 1)).filter (fun j ↦ isSpk j = true) =
            (Finset.range k).filter (fun j ↦ isSpk j = true) := by
          rw [Finset.range_add_one, Finset.filter_insert, ite_eq_right (by simp [hk])]
        have hcnt : spkCnt (k + 1) = spkCnt k := by dsimp [spkCnt]; rw [hfilt]
        refine ⟨by rw [hfilt, hcnt, ih.1], fun r ↦ ?_⟩
        rw [hcnt, ← ih.2 r]
        refine ⟨fun hlt ↦ ?_, fun hlt ↦ Nat.lt_succ_of_lt hlt⟩
        have hne : spkLvl r ≠ k := fun heq ↦ by
          have := (hisSpk_iff k).mpr ⟨r, heq⟩; simp [hk] at this
        omega
      | true =>
        have hfilt : (Finset.range (k + 1)).filter (fun j ↦ isSpk j = true) =
            insert k ((Finset.range k).filter (fun j ↦ isSpk j = true)) := by
          rw [Finset.range_add_one, Finset.filter_insert, ite_eq_left hk]
        have hcnt : spkCnt (k + 1) = spkCnt k + 1 := by
          dsimp [spkCnt]; rw [hfilt, Finset.card_insert_of_notMem (by simp)]
        obtain ⟨r₀, hr₀⟩ := (hisSpk_iff k).mp hk
        have hr₀_eq : r₀ = spkCnt k := by
          by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
          · have := (ih.2 r₀).mpr hlt; omega
          · have hlt' : spkLvl (spkCnt k) < k := (hspk_strict hgt).trans_eq hr₀
            have := (ih.2 (spkCnt k)).mp hlt'; omega
        have hk_eq : spkLvl (spkCnt k) = k := hr₀_eq ▸ hr₀
        refine ⟨by rw [hfilt, hcnt, ih.1, Finset.range_add_one, Finset.image_insert, hk_eq],
          fun r ↦ ?_⟩
        rw [hcnt, Nat.lt_succ_iff, Nat.lt_succ_iff]
        conv_lhs => rw [← hk_eq]
        exact hspk_strict.le_iff_le
  have hspk_eq_spkCnt : ∀ {k}, isSpk k = true → k = spkLvl (spkCnt k) := fun {k} hk ↦ by
    obtain ⟨r₀, hr₀⟩ := (hisSpk_iff k).mp hk
    have hr₀_eq : r₀ = spkCnt k := by
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := ((hspk_struct k).2 r₀).mpr hlt; omega
      · have hlt' : spkLvl (spkCnt k) < k := (hspk_strict hgt).trans_eq hr₀
        have := ((hspk_struct k).2 (spkCnt k)).mp hlt'; omega
    exact (hr₀_eq ▸ hr₀).symm
  have hspkCnt_spkLvl : ∀ r, spkCnt (spkLvl r) = r := fun r ↦
    hspk_strict.injective (hspk_eq_spkCnt ((hisSpk_iff _).mpr ⟨r, rfl⟩)).symm
  have hblockCnt_spkLvl0 : blockCnt (spkLvl 0) = q 0 := by
    have h1 := hcnt_add (spkLvl 0); rw [hspkCnt_spkLvl 0] at h1
    have h0 : spkLvl 0 = q 0 := rfl
    omega
  have hblockCnt_spkLvl_succ : ∀ r, blockCnt (spkLvl (r + 1)) = blockCnt (spkLvl r) + q (r + 1) :=
    fun r ↦ by
      have h1 := hcnt_add (spkLvl r); rw [hspkCnt_spkLvl r] at h1
      have h2 := hcnt_add (spkLvl (r + 1)); rw [hspkCnt_spkLvl (r + 1)] at h2
      have hstep : spkLvl (r + 1) = spkLvl r + 1 + q (r + 1) := rfl
      omega
  have hblockCnt_spkLvl_ge : ∀ r, R * (r + 1) ≤ blockCnt (spkLvl r) := fun r ↦ by
    induction r with
    | zero => rw [hblockCnt_spkLvl0]; simpa using hq0_ge
    | succ r ih => rw [hblockCnt_spkLvl_succ]; have := hq_ge_R (r + 1); nlinarith
  have hblockCnt_ge_R_spkCnt : ∀ k, R * spkCnt k ≤ blockCnt k := fun k ↦ by
    rcases Nat.eq_zero_or_pos (spkCnt k) with h0 | hpos
    · rw [h0]; simp
    · obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      rw [hr]
      exact (hblockCnt_spkLvl_ge r).trans (hblockCnt_mono (((hspk_struct k).2 r).mpr (by omega)).le)
  let stepLen (j : ℕ) : ℕ := if isSpk j then rem (spkCnt j) + 1 else N + 1
  have hstepLen_le : ∀ j, stepLen j ≤ N + 1 := fun j ↦ by
    dsimp [stepLen]; split_ifs
    · have := hrem_le (spkCnt j); omega
    · exact le_rfl
  let digCnt : ℕ → ℕ := Nat.rec 0 (fun j prev ↦ prev + stepLen j)
  have hdigCnt_block_run : ∀ a b, a ≤ b → (∀ j, a ≤ j → j < b → isSpk j = false) →
      digCnt b = digCnt a + (b - a) * (N + 1) := by
    intro a b hab hno; induction b with
    | zero =>
      have ha0 : a = 0 := by omega
      subst ha0; simp
    | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · simp
      · have hle : a ≤ b := Nat.lt_succ_iff.mp hlt
        have hfb : isSpk b = false := hno b hle (Nat.lt_succ_self b)
        change digCnt b + stepLen b = _
        rw [ih hle fun j hj1 hj2 ↦ hno j hj1 (Nat.lt_succ_of_lt hj2),
          show stepLen b = N + 1 by simp [stepLen, hfb],
          show b + 1 - a = (b - a) + 1 by omega]; ring
  have hdigCnt_spkLvl_succ : ∀ r, digCnt (spkLvl r + 1) = target r := fun r ↦ by
    induction r with
    | zero =>
      have hpre := hdigCnt_block_run 0 (spkLvl 0) (Nat.zero_le _) fun j _ hj ↦ by
        rw [Bool.eq_false_iff, ne_eq, hisSpk_iff]; rintro ⟨r', hr'⟩
        have := hspk_strict.monotone (Nat.zero_le r'); omega
      have hsp : isSpk (spkLvl 0) = true := (hisSpk_iff _).mpr ⟨0, rfl⟩
      have hd0 : digCnt 0 = 0 := rfl
      have hs0 : spkLvl 0 = q 0 := rfl
      change digCnt (spkLvl 0) + stepLen (spkLvl 0) = target 0
      rw [hpre, hd0, show stepLen (spkLvl 0) = rem 0 + 1 by simp [stepLen, hsp, hspkCnt_spkLvl 0],
        hs0]
      simp only [zero_add, Nat.sub_zero]
      omega
    | succ r ih =>
      have hle : spkLvl r + 1 ≤ spkLvl (r + 1) := by
        change spkLvl r + 1 ≤ spkLvl r + 1 + q (r + 1); omega
      have hpre := hdigCnt_block_run (spkLvl r + 1) (spkLvl (r + 1)) hle fun j hj1 hj2 ↦ by
        rw [Bool.eq_false_iff, ne_eq, hisSpk_iff]; rintro ⟨r', hr'⟩
        have h1 : r < r' := hspk_strict.lt_iff_lt.mp (by omega)
        have h2 : r' < r + 1 := hspk_strict.lt_iff_lt.mp (by omega)
        omega
      have hsp : isSpk (spkLvl (r + 1)) = true := (hisSpk_iff _).mpr ⟨r + 1, rfl⟩
      change digCnt (spkLvl (r + 1)) + stepLen (spkLvl (r + 1)) = target (r + 1)
      rw [hpre, ih, show stepLen (spkLvl (r + 1)) = rem (r + 1) + 1 by
        simp [stepLen, hsp, hspkCnt_spkLvl (r + 1)],
        show spkLvl (r + 1) - (spkLvl r + 1) = q (r + 1) by
          change spkLvl r + 1 + q (r + 1) - (spkLvl r + 1) = q (r + 1); omega]
      have := hq_succ_eq r; omega
  have htarget_le_block : ∀ r, target r ≤ (blockCnt (spkLvl r) + (r + 1)) * (N + 1) := fun r ↦ by
    have hdig_le : ∀ k, digCnt k ≤ k * (N + 1) := fun k ↦ by
      induction k with
      | zero => simp [digCnt]
      | succ k ih => change digCnt k + stepLen k ≤ _; have := hstepLen_le k; nlinarith
    rw [← hdigCnt_spkLvl_succ r]
    have h1 := hdig_le (spkLvl r + 1)
    have hcnt := hcnt_add (spkLvl r); rw [hspkCnt_spkLvl r] at hcnt
    have hsub : spkLvl r + 1 = blockCnt (spkLvl r) + (r + 1) := by omega
    rwa [← hsub]
  refine ⟨target, rem, spkLvl, isSpk, spkCnt, blockCnt, stepLen, digCnt,
    fun r ↦ ⟨htarget_mem r, htarget_ge2 r, ?_⟩, htarget_strict, htarget_ge_add2,
    htarget_sum_le, hrem_le, hspk_strict, hisSpk_iff,
    fun k ↦ ⟨rfl, rfl, hcnt_add k, hblockCnt_ge_R_spkCnt k⟩, hspk_struct, hspk_eq_spkCnt,
    fun r ↦ ⟨hspkCnt_spkLvl r, hblockCnt_spkLvl0.symm ▸ hq0_ge, ?_, htarget_le_block r⟩,
    hblockCnt_mono, fun _ ↦ rfl, rfl, fun _ ↦ rfl, hdigCnt_spkLvl_succ⟩
  · have := htarget_strict.monotone (Nat.zero_le r); nlinarith
  · change (R - 1) * target r ≤ blockCnt (spkLvl (r + 1))
    rw [hblockCnt_spkLvl_succ]; have := hq_succ_ge r; omega

end Papers.arxiv_2306_06886
end
