module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yun-Han Li, Ryan Gabrys, Jin Sima, Ilan
   Shomorony, Olgica Milenkovic, "Finding a Burst of Positives via Nonadaptive Semiquantitative
   Group Testing", arXiv:2304.01365 (v1), https://arxiv.org/abs/2304.01365v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_01365.Formulation
import Mathlib.Tactic

/-!
# Periodic Threshold Measurement Row and Outcome Matrices (Lemma 1)

This module formalizes the outcome matrix $\mathbf{O}$, threshold indicator building blocks
$\vec{B}_\ell(x)$ and $\reflectbox{\vec{\reflectbox{B}}}_\ell(x)$, distance-separated burst
distinguishability, and Lemma 1 (`repeat_lemma`) of Section IV-A1 of Yun-Han Li, Ryan Gabrys,
Jin Sima, Ilan Shomorony, and Olgica Milenkovic, *"Finding a Burst of Positives via Nonadaptive
Semiquantitative Group Testing"* (`arXiv:2304.01365v1`), under standard Lean axioms.

## Main declarations

* Outcome matrix and distance-separated burst distinguishability:
  - `outcomeMatrix`, `outcomeMatrix_apply`: the $h \times (n - \ell + 1)$ outcome matrix
    $\mathbf{O} = [\underline{\eta}(\mathbf{K}\mathbf{b}^0), \dots,
    \underline{\eta}(\mathbf{K}\mathbf{b}^{n-\ell})]$.
  - `rightOnesBlock`, `leftOnesBlock`, `reverseCols_rightOnesBlock`, `reverseCols_leftOnesBlock`:
    length-$\ell$ binary blocks $\vec{B}_\ell(x) = \mathbf{0}^{\ell - x}\mathbf{1}^x$ and
    $\reflectbox{\vec{\reflectbox{B}}}_\ell(x) = \mathbf{1}^x\mathbf{0}^{\ell - x}$.
  - `DistinguishesBurstsGt`, `DistinguishesBurstsGt_def`, `DistinguishesBurstsGt.mono`,
    `distinguishesBurstsGt_zero_iff_solvesFixedBurst`: predicate that a measurement matrix
    distinguishes all fixed-length bursts at head distance strictly greater than $d$.
* Window sums on fixed-length bursts:
  - `measDot_fixedBurstVec`: consecutive window-sum representation of $\mathbf{m}\mathbf{b}^i$.
  - `sum_fin_ite_Ico`, `sum_fin_ite_ge`, `sum_fin_ite_lt`, `sum_fin_add_mod`,
    `sum_rightOnesBlock`, `sum_leftOnesBlock`: summation identities over `Fin ℓ`.
* Periodic measurement row $\mathbf{m}(c)$ and Lemma 1:
  - `repeatBlockBase`, `repeatBlockSep`, `repeatBlockSep_def`, `repeatMeasPeriod`,
    `repeatMeasPeriod_apply`, `repeatMeas`: construction of the periodic measurement row
    $\mathbf{m}(c)$ of period $2(s + 1)(c\ell + 1)$.
  - `lt_period_of_block`, `repeatMeasPeriod_block_apply`, `repeatBlockBase_zero`,
    `repeatBlockBase_low`, `repeatBlockBase_mid`, `repeatBlockBase_high`,
    `quantize_sum_repeatMeasPeriod`, `pairedGrayDigit_div_mod_mul`: block-wise evaluation and
    quantized window-sum identities on `repeatMeasPeriod`.
  - `exampleThresholdsOneTwoFour`, `repeatMeasPeriod_example_one_two_four`: verification of the
    paper's example $\underline{\eta} = (1, 2, 4)$, $\ell = 6$, $c = 1$.
  - `measOutcome_repeatMeas`, `outcomeMatrix_repeatMeas`: Lemma 1,
    showing that $\mathbf{m}(c)$ produces quantized outcomes matching
    $([0, \dots, s, s, \dots, 0] \otimes \mathbf{1}^{c\ell + 1})^\infty$.
-/

public section

namespace Papers.arxiv_2304_01365

/-! ### Outcome Matrix, Building-Block Row Vectors, and Distance-Separated Burst Identification -/

/-- The $h \times (n - \ell + 1)$ outcome matrix
$\mathbf{O} = [\underline{\eta}(\mathbf{K}\mathbf{b}^0), \dots,
\underline{\eta}(\mathbf{K}\mathbf{b}^{n-\ell})]$ collecting the quantized outcomes for all
length-$\ell$ bursts $\mathbf{b}^i$ ($0 \le i \le n - \ell$). -/
@[expose] def outcomeMatrix (n ℓ : ℕ) {s h : ℕ} (T : Thresholds s n)
    (K : Fin h → Fin n → ℕ) : Fin h → Fin (n - ℓ + 1) → ℕ :=
  fun r i ↦ measOutcome T K (fixedBurstVec n ℓ i.1) r

@[simp] theorem outcomeMatrix_apply (n ℓ : ℕ) {s h : ℕ} (T : Thresholds s n)
    (K : Fin h → Fin n → ℕ) (r : Fin h) (i : Fin (n - ℓ + 1)) :
    outcomeMatrix n ℓ T K r i = measOutcome T K (fixedBurstVec n ℓ i.1) r := rfl

/-- Building-block length-$\ell$ row vector $\vec{B}_\ell(x) := \mathbf{0}^{\ell - x}\mathbf{1}^x$,
with $\ell - x$ leading zeros followed by $x$ ones. -/
@[expose] def rightOnesBlock (ℓ x : ℕ) : Fin 1 → Fin ℓ → ℕ :=
  fun _ j ↦ if ℓ - x ≤ j.1 then 1 else 0

@[simp] theorem rightOnesBlock_apply (ℓ x : ℕ) (r : Fin 1) (j : Fin ℓ) :
    rightOnesBlock ℓ x r j = if ℓ - x ≤ j.1 then 1 else 0 := rfl

theorem isBinaryMatrix_rightOnesBlock (ℓ x : ℕ) : IsBinaryMatrix (rightOnesBlock ℓ x) := by
  intro r j; simp only [rightOnesBlock_apply]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]

/-- Building-block length-$\ell$ row vector
$\reflectbox{\vec{\reflectbox{B}}}_\ell(x) := \mathbf{1}^x\mathbf{0}^{\ell - x}$, with $x$ leading
ones followed by $\ell - x$ zeros. -/
@[expose] def leftOnesBlock (ℓ x : ℕ) : Fin 1 → Fin ℓ → ℕ :=
  fun _ j ↦ if j.1 < x then 1 else 0

@[simp] theorem leftOnesBlock_apply (ℓ x : ℕ) (r : Fin 1) (j : Fin ℓ) :
    leftOnesBlock ℓ x r j = if j.1 < x then 1 else 0 := rfl

theorem isBinaryMatrix_leftOnesBlock (ℓ x : ℕ) : IsBinaryMatrix (leftOnesBlock ℓ x) := by
  intro r j; simp only [leftOnesBlock_apply]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]

@[simp] theorem reverseCols_rightOnesBlock (ℓ x : ℕ) (hx : x ≤ ℓ) :
    reverseCols (rightOnesBlock ℓ x) = leftOnesBlock ℓ x := by
  ext r j; simp only [reverseCols_apply, rightOnesBlock_apply, leftOnesBlock_apply]
  have hj := j.2; simp [show (ℓ - x ≤ ℓ - 1 - j.1) ↔ (j.1 < x) by omega]

@[simp] theorem reverseCols_leftOnesBlock (ℓ x : ℕ) (hx : x ≤ ℓ) :
    reverseCols (leftOnesBlock ℓ x) = rightOnesBlock ℓ x := by
  rw [← reverseCols_rightOnesBlock ℓ x hx, reverseCols_reverseCols]

/-- A binary measurement matrix $\mathbf{M}$ of size $m \times n$ distinguishes all fixed-length
bursts of length $\ell$ at distance strictly greater than $d$ if all valid burst heads $i, j$ with
$i + \ell \le n$, $j + \ell \le n$, and $|i - j| > d$ yield distinct quantized outcome vectors. -/
@[expose] def DistinguishesBurstsGt (d n ℓ : ℕ) {s m : ℕ} (T : Thresholds s n)
    (M : Fin m → Fin n → ℕ) : Prop :=
  IsBinaryMatrix M ∧
    ∀ i j : ℕ, i + ℓ ≤ n → j + ℓ ≤ n → d < burstDist i j →
      measOutcome T M (fixedBurstVec n ℓ i) ≠ measOutcome T M (fixedBurstVec n ℓ j)

theorem DistinguishesBurstsGt_def (d n ℓ : ℕ) {s m : ℕ} (T : Thresholds s n)
    (M : Fin m → Fin n → ℕ) :
    DistinguishesBurstsGt d n ℓ T M ↔
      IsBinaryMatrix M ∧
        ∀ i j : ℕ, i + ℓ ≤ n → j + ℓ ≤ n → d < burstDist i j →
          measOutcome T M (fixedBurstVec n ℓ i) ≠ measOutcome T M (fixedBurstVec n ℓ j)
  := by rfl

theorem DistinguishesBurstsGt.mono {d₁ d₂ n ℓ s m : ℕ} {T : Thresholds s n}
    {M : Fin m → Fin n → ℕ} (hM : DistinguishesBurstsGt d₁ n ℓ T M) (hd : d₁ ≤ d₂) :
    DistinguishesBurstsGt d₂ n ℓ T M :=
  ⟨hM.1, fun i j hi hj hdist ↦ hM.2 i j hi hj (Nat.lt_of_le_of_lt hd hdist)⟩

theorem distinguishesBurstsGt_zero_iff_solvesFixedBurst (n ℓ : ℕ) {s m : ℕ}
    (T : Thresholds s n) (M : Fin m → Fin n → ℕ) :
    DistinguishesBurstsGt 0 n ℓ T M ↔ SolvesFixedBurst n ℓ T M := by
  simp only [DistinguishesBurstsGt_def, SolvesFixedBurst_def, burstDist_pos_iff]

/-! ### Window Sums on Fixed-Length Bursts -/

/-- For a valid burst head $i$ with $i + \ell \le n$, the raw dot product $\mathbf{m}\mathbf{b}^i$
equals the sum of $\ell$ consecutive entries $\sum_{k=0}^{\ell-1} \mathbf{m}(i + k)$. -/
theorem measDot_fixedBurstVec {n ℓ i : ℕ} (hi : i + ℓ ≤ n) (m : Fin n → ℕ) :
    measDot m (fixedBurstVec n ℓ i) = ∑ k : Fin ℓ, m ⟨i + k.1, by omega⟩ := by
  rw [measDot_def]
  rw [show (∑ j : Fin n, m j * fixedBurstVec n ℓ i j) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ j.1 ∧ j.1 < i + ℓ), m j by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [fixedBurstVec_apply]; split_ifs <;> omega]
  symm
  refine Finset.sum_bij (fun (k : Fin ℓ) _ ↦ (⟨i + k.1, by omega⟩ : Fin n)) ?_ ?_ ?_ ?_
  · intro k _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨Nat.le_add_right i k.1, Nat.add_lt_add_left k.2 i⟩
  · intro k₁ _ k₂ _ hEq; ext; have hval := congrArg Fin.val hEq; dsimp at hval; omega
  · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨⟨j.1 - i, by omega⟩, Finset.mem_univ _, by ext; dsimp; omega⟩
  · intro k _; rfl

/-- Sum of an indicator `if a ≤ k.1 ∧ k.1 < b then 1 else 0` over `k : Fin ℓ`. -/
theorem sum_fin_ite_Ico (ℓ a b : ℕ) :
    (∑ k : Fin ℓ, if a ≤ k.1 ∧ k.1 < b then 1 else 0) = min b ℓ - min a (min b ℓ) := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]; split_ifs with h <;> omega

theorem sum_fin_ite_ge (ℓ a : ℕ) :
    (∑ k : Fin ℓ, if a ≤ k.1 then 1 else 0) = ℓ - min a ℓ := by
  rw [show (∑ k : Fin ℓ, if a ≤ k.1 then 1 else 0) =
      ∑ k : Fin ℓ, if a ≤ k.1 ∧ k.1 < ℓ then 1 else 0 from
    Finset.sum_congr rfl fun k _ ↦ by simp [k.2], sum_fin_ite_Ico, min_self]

theorem sum_fin_ite_lt (ℓ b : ℕ) :
    (∑ k : Fin ℓ, if k.1 < b then 1 else 0) = min b ℓ := by
  rw [show (∑ k : Fin ℓ, if k.1 < b then 1 else 0) =
      ∑ k : Fin ℓ, if 0 ≤ k.1 ∧ k.1 < b then 1 else 0 from
    Finset.sum_congr rfl fun k _ ↦ by simp, sum_fin_ite_Ico]; omega

private theorem add_mod_of_lt {a b ℓ : ℕ} (ha : a < ℓ) (hb : b < ℓ) :
    (a + b) % ℓ = if a + b < ℓ then a + b else a + b - ℓ := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · conv_lhs => rw [show a + b = (a + b - ℓ) + ℓ by omega]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem sum_fin_add_mod {ℓ : ℕ} (hℓ : 0 < ℓ) (t : ℕ) (f : Fin ℓ → ℕ) :
    (∑ k : Fin ℓ, f ⟨(t + k.1) % ℓ, Nat.mod_lt _ hℓ⟩) = ∑ k : Fin ℓ, f k := by
  refine Finset.sum_bij (fun (k : Fin ℓ) _ ↦ ⟨(t + k.1) % ℓ, Nat.mod_lt _ hℓ⟩)
    (fun k _ ↦ Finset.mem_univ _) ?_ ?_ (fun k _ ↦ rfl)
  · intro k₁ _ k₂ _ hEq
    have hval := congrArg Fin.val hEq; dsimp at hval
    have ht : t % ℓ < ℓ := Nat.mod_lt t hℓ
    rw [← Nat.mod_add_mod t ℓ k₁.1, ← Nat.mod_add_mod t ℓ k₂.1,
      add_mod_of_lt ht k₁.2, add_mod_of_lt ht k₂.2] at hval
    ext; split_ifs at hval <;> omega
  · intro u _
    have ht : t % ℓ < ℓ := Nat.mod_lt t hℓ; have hu := u.2
    refine ⟨⟨(u.1 + ℓ - t % ℓ) % ℓ, Nat.mod_lt _ hℓ⟩, Finset.mem_univ _, ?_⟩
    ext; dsimp; rw [← Nat.mod_add_mod t ℓ ((u.1 + ℓ - t % ℓ) % ℓ)]
    have hk_eq :
        (u.1 + ℓ - t % ℓ) % ℓ = if t % ℓ ≤ u.1 then u.1 - t % ℓ else u.1 + ℓ - t % ℓ := by
      split_ifs with hle
      · conv_lhs => rw [show u.1 + ℓ - t % ℓ = (u.1 - t % ℓ) + ℓ by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · exact Nat.mod_eq_of_lt (by omega)
    rw [hk_eq, add_mod_of_lt ht (by split_ifs <;> omega)]; split_ifs <;> omega

theorem sum_rightOnesBlock {ℓ x : ℕ} (hx : x ≤ ℓ) :
    (∑ k : Fin ℓ, rightOnesBlock ℓ x 0 k) = x := by
  simp only [rightOnesBlock_apply, sum_fin_ite_ge]; omega

theorem sum_leftOnesBlock {ℓ x : ℕ} (hx : x ≤ ℓ) :
    (∑ k : Fin ℓ, leftOnesBlock ℓ x 0 k) = x := by
  simp only [leftOnesBlock_apply, sum_fin_ite_lt]; omega

private theorem sum_rightOnesBlock_left {ℓ x d : ℕ} (_hx : x ≤ ℓ) (hdℓ : d ≤ ℓ) :
    (∑ k : Fin ℓ,
      if hk : k.1 < ℓ - d then rightOnesBlock ℓ x 0 ⟨d + k.1, by omega⟩ else 0) =
      min x (ℓ - d) := by
  rw [show (∑ k : Fin ℓ, if hk : k.1 < ℓ - d then rightOnesBlock ℓ x 0 ⟨d + k.1, by omega⟩ else 0) =
    ∑ k : Fin ℓ, if (ℓ - x) - d ≤ k.1 ∧ k.1 < ℓ - d then 1 else 0 from
    Finset.sum_congr rfl fun k _ ↦ by simp only [rightOnesBlock_apply]; split_ifs <;> omega,
    sum_fin_ite_Ico]; omega

private theorem sum_rightOnesBlock_right {ℓ x d : ℕ} (_hx : x ≤ ℓ) (hdℓ : d ≤ ℓ) :
    (∑ k : Fin ℓ,
      if hk : ℓ - d < k.1 then rightOnesBlock ℓ x 0 ⟨k.1 - (ℓ - d + 1), by omega⟩ else 0) =
      (d - 1) - (ℓ - x) := by
  rw [show (∑ k : Fin ℓ,
      if hk : ℓ - d < k.1 then rightOnesBlock ℓ x 0 ⟨k.1 - (ℓ - d + 1), by omega⟩ else 0) =
    ∑ k : Fin ℓ, if (2 * ℓ + 1 - d - x) ≤ k.1 ∧ k.1 < ℓ then 1 else 0 from
    Finset.sum_congr rfl fun k _ ↦ by
      have := k.2; simp only [rightOnesBlock_apply]; split_ifs <;> omega,
    sum_fin_ite_Ico]; omega

private theorem sum_leftOnesBlock_left {ℓ x d : ℕ} (_hx : x ≤ ℓ) (hd : 1 ≤ d) (hdℓ : d ≤ ℓ) :
    (∑ k : Fin ℓ,
      if hk : k.1 < ℓ - d then leftOnesBlock ℓ x 0 ⟨d + k.1, by omega⟩ else 0) = x - d := by
  rw [show (∑ k : Fin ℓ, if hk : k.1 < ℓ - d then leftOnesBlock ℓ x 0 ⟨d + k.1, by omega⟩ else 0) =
    ∑ k : Fin ℓ, if 0 ≤ k.1 ∧ k.1 < x - d then 1 else 0 from
    Finset.sum_congr rfl fun k _ ↦ by simp only [leftOnesBlock_apply]; split_ifs <;> omega,
    sum_fin_ite_Ico]; omega

private theorem sum_leftOnesBlock_right {ℓ x d : ℕ} (hd : 1 ≤ d) (hdℓ : d ≤ ℓ) :
    (∑ k : Fin ℓ,
      if hk : ℓ - d < k.1 then leftOnesBlock ℓ x 0 ⟨k.1 - (ℓ - d + 1), by omega⟩ else 0) =
      min (d - 1) x := by
  rw [show (∑ k : Fin ℓ,
      if hk : ℓ - d < k.1 then leftOnesBlock ℓ x 0 ⟨k.1 - (ℓ - d + 1), by omega⟩ else 0) =
    ∑ k : Fin ℓ, if ℓ - d + 1 ≤ k.1 ∧ k.1 < ℓ - d + 1 + x then 1 else 0 from
    Finset.sum_congr rfl fun k _ ↦ by simp only [leftOnesBlock_apply]; split_ifs <;> omega,
    sum_fin_ite_Ico]; omega

private theorem sum_fin_ite_eq_single {ℓ a : ℕ} (ha : a < ℓ) (v : ℕ) :
    (∑ k : Fin ℓ, if k.1 = a then v else 0) = v := by
  let ka : Fin ℓ := ⟨a, ha⟩
  rw [show (∑ k : Fin ℓ, if k.1 = a then v else 0) = ∑ k : Fin ℓ, if k = ka then v else 0 from
    Finset.sum_congr rfl fun k _ ↦ by simp [ka, Fin.ext_iff], Finset.sum_ite_eq']; simp

private theorem sum_split_three {ℓ m : ℕ} (f : Fin ℓ → ℕ) :
    (∑ k : Fin ℓ, f k) =
      (∑ k : Fin ℓ, if k.1 < m then f k else 0) +
      (∑ k : Fin ℓ, if k.1 = m then f k else 0) +
      (∑ k : Fin ℓ, if m < k.1 then f k else 0) := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> omega

/-! ### Periodic Threshold Measurement Row $\mathbf{m}(c)$ (Lemma 1) -/

/-- Base length-$\ell$ pattern of the $q$-th block ($0 \le q < 2(s + 1)$) in the single period of
$\mathbf{m}(c)$. -/
@[expose] def repeatBlockBase (ℓ : ℕ) {s n : ℕ} (T : Thresholds s n) (q : ℕ) :
    Fin 1 → Fin ℓ → ℕ :=
  if q = 0 then rightOnesBlock ℓ 0
  else if hq1 : q - 1 < s then rightOnesBlock ℓ (T.η ⟨q - 1, hq1⟩)
  else if q = s + 1 then leftOnesBlock ℓ ℓ
  else if hq2 : 2 * s + 1 - q < s then leftOnesBlock ℓ (T.η ⟨2 * s + 1 - q, hq2⟩ - 1)
  else rightOnesBlock ℓ 0

/-- Separator bit at the end of the $q$-th block ($0 \le q < 2(s + 1)$) of $\mathbf{m}(c)$, equal
to $1$ for $s \le q \le 2s$ and $0$ otherwise. -/
@[expose] def repeatBlockSep (s q : ℕ) : ℕ :=
  if s ≤ q ∧ q ≤ 2 * s then 1 else 0

theorem repeatBlockSep_def (s q : ℕ) :
    repeatBlockSep s q = if s ≤ q ∧ q ≤ 2 * s then 1 else 0 := rfl

/-- Single period of the measurement row $\mathbf{m}(c)$ of width $2(s + 1)(c\ell + 1)$. -/
@[expose] def repeatMeasPeriod (c ℓ : ℕ) {s n : ℕ} (T : Thresholds s n) :
    Fin 1 → Fin (2 * (s + 1) * (c * ℓ + 1)) → ℕ :=
  fun r j ↦
    let L := c * ℓ + 1; let q := j.1 / L; let t := j.1 % L
    if ht : t < c * ℓ then
      have hℓ : 0 < ℓ := by
        by_contra h0
        have : ℓ = 0 := by omega
        subst this; omega
      repeatBlockBase ℓ T q r ⟨t % ℓ, Nat.mod_lt _ hℓ⟩
    else repeatBlockSep s q

theorem repeatMeasPeriod_apply (c ℓ : ℕ) {s n : ℕ} (T : Thresholds s n)
    (r : Fin 1) (j : Fin (2 * (s + 1) * (c * ℓ + 1))) :
    repeatMeasPeriod c ℓ T r j =
      let L := c * ℓ + 1; let q := j.1 / L; let t := j.1 % L
      if ht : t < c * ℓ then
        have hℓ : 0 < ℓ := by
          by_contra h0
          have : ℓ = 0 := by omega
          subst this; omega
        repeatBlockBase ℓ T q r ⟨t % ℓ, Nat.mod_lt _ hℓ⟩
      else repeatBlockSep s q := rfl

/-- The periodic measurement row $\mathbf{m}(c)$ of width $n$, obtained by extending
`repeatMeasPeriod c ℓ T` periodically to $n$ columns. -/
@[expose] def repeatMeas (n c ℓ : ℕ) {s : ℕ} (T : Thresholds s n) : Fin 1 → Fin n → ℕ :=
  periodicCols n (repeatMeasPeriod c ℓ T)

theorem isBinaryMatrix_repeatBlockBase (ℓ : ℕ) {s n : ℕ} (T : Thresholds s n) (q : ℕ) :
    IsBinaryMatrix (repeatBlockBase ℓ T q) := by
  change IsBinaryMatrix (if q = 0 then rightOnesBlock ℓ 0
    else if hq1 : q - 1 < s then rightOnesBlock ℓ (T.η ⟨q - 1, hq1⟩)
    else if q = s + 1 then leftOnesBlock ℓ ℓ
    else if hq2 : 2 * s + 1 - q < s then leftOnesBlock ℓ (T.η ⟨2 * s + 1 - q, hq2⟩ - 1)
    else rightOnesBlock ℓ 0)
  split_ifs <;>
    first | exact isBinaryMatrix_rightOnesBlock ℓ _ | exact isBinaryMatrix_leftOnesBlock ℓ _

theorem isBinaryMatrix_repeatMeasPeriod (c ℓ : ℕ) {s n : ℕ} (T : Thresholds s n) :
    IsBinaryMatrix (repeatMeasPeriod c ℓ T) := by
  intro r j; unfold repeatMeasPeriod; dsimp
  split_ifs with ht
  · exact isBinaryMatrix_repeatBlockBase ℓ T (j.1 / (c * ℓ + 1)) r _
  · unfold repeatBlockSep; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]

theorem isBinaryMatrix_repeatMeas (n c ℓ : ℕ) {s : ℕ} (T : Thresholds s n) :
    IsBinaryMatrix (repeatMeas n c ℓ T) :=
  (isBinaryMatrix_repeatMeasPeriod c ℓ T).periodicCols n

/-- Threshold vector $\underline{\eta} = (1, 2, 4)$ from the paper's illustration of Lemma 1. -/
def exampleThresholdsOneTwoFour : Thresholds 3 56 where
  η i := if i.1 = 0 then 1 else if i.1 = 1 then 2 else 4
  pos i := by split_ifs <;> omega
  strictMono i j hij := by
    have hi := i.2; have hj := j.2; change i.1 < j.1 at hij
    change (if i.1 = 0 then 1 else if i.1 = 1 then 2 else 4) <
      (if j.1 = 0 then 1 else if j.1 = 1 then 2 else 4)
    split_ifs <;> omega
  le_n i := by split_ifs <;> omega

/-- Verification of the paper's example for $\underline{\eta} = (1, 2, 4)$, $\ell = 6$, and $c = 1$:
one period of $\mathbf{m}(1)$ has width $2(3 + 1)(6 + 1) = 56$. -/
theorem repeatMeasPeriod_example_one_two_four :
    ∀ j : Fin 56,
      repeatMeasPeriod 1 6 exampleThresholdsOneTwoFour 0 j =
        [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1,
         0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0,
         1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0].getD j.1 0 := by decide

theorem lt_period_of_block {c ℓ s q t : ℕ} (hq : q < 2 * (s + 1)) (ht : t < c * ℓ + 1) :
    q * (c * ℓ + 1) + t < 2 * (s + 1) * (c * ℓ + 1) := by
  calc
    q * (c * ℓ + 1) + t < q * (c * ℓ + 1) + (c * ℓ + 1) := Nat.add_lt_add_left ht _
    _ = (q + 1) * (c * ℓ + 1) := by ring
    _ ≤ 2 * (s + 1) * (c * ℓ + 1) := Nat.mul_le_mul_right _ hq

theorem repeatMeasPeriod_block_apply {c ℓ s n : ℕ} (T : Thresholds s n)
    (hℓ : 0 < ℓ) {q t : ℕ} (hq : q < 2 * (s + 1)) (ht : t < c * ℓ + 1) :
    repeatMeasPeriod c ℓ T 0 ⟨q * (c * ℓ + 1) + t, lt_period_of_block hq ht⟩ =
      if t < c * ℓ then repeatBlockBase ℓ T q 0 ⟨t % ℓ, Nat.mod_lt _ hℓ⟩
      else repeatBlockSep s q := by
  unfold repeatMeasPeriod; dsimp
  have hdiv : (q * (c * ℓ + 1) + t) / (c * ℓ + 1) = q := by
    rw [Nat.mul_comm q, Nat.mul_add_div (Nat.succ_pos _), Nat.div_eq_of_lt ht, add_zero]
  have hmod : (q * (c * ℓ + 1) + t) % (c * ℓ + 1) = t := by
    rw [Nat.mul_comm q, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
  simp only [hdiv, hmod]; split_ifs with hlt <;> rfl

private theorem sub_one_mul_add {c : ℕ} (hc : 0 < c) (ℓ : ℕ) : (c - 1) * ℓ + ℓ = c * ℓ := by
  rw [Nat.sub_one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left ℓ hc)]

private theorem sum_repeatMeasPeriod_within {c ℓ s n : ℕ} (T : Thresholds s n)
    (hc : 0 < c) (hℓ : 0 < ℓ) {q t : ℕ} (hq : q < 2 * (s + 1)) (ht : t ≤ (c - 1) * ℓ) :
    (∑ k : Fin ℓ,
      repeatMeasPeriod c ℓ T 0
        ⟨(q * (c * ℓ + 1) + t + k.1) % (2 * (s + 1) * (c * ℓ + 1)),
          Nat.mod_lt _ (by positivity)⟩) =
      ∑ u : Fin ℓ, repeatBlockBase ℓ T q 0 u := by
  have hc_split := sub_one_mul_add hc ℓ
  refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans (sum_fin_add_mod hℓ t _)
  have htk : t + k.1 < c * ℓ := by
    have := k.2
    omega
  have htk1 : t + k.1 < c * ℓ + 1 := by omega
  have hltW := lt_period_of_block hq htk1
  rw [show (⟨(q * (c * ℓ + 1) + t + k.1) % (2 * (s + 1) * (c * ℓ + 1)),
      Nat.mod_lt _ (by positivity)⟩ : Fin (2 * (s + 1) * (c * ℓ + 1))) =
      ⟨q * (c * ℓ + 1) + (t + k.1), hltW⟩ by
    ext; dsimp; rw [Nat.add_assoc, Nat.mod_eq_of_lt hltW],
    repeatMeasPeriod_block_apply T hℓ hq htk1]
  simp [htk]

private theorem sum_repeatMeasPeriod_cross {c ℓ s n : ℕ} (T : Thresholds s n)
    (hc : 0 < c) (hℓ : 0 < ℓ) {q d : ℕ} (hq : q < 2 * (s + 1)) (hd1 : 1 ≤ d) (hdℓ : d ≤ ℓ) :
    (∑ k : Fin ℓ,
      repeatMeasPeriod c ℓ T 0
        ⟨(q * (c * ℓ + 1) + ((c - 1) * ℓ + d) + k.1) % (2 * (s + 1) * (c * ℓ + 1)),
          Nat.mod_lt _ (by positivity)⟩) =
      (∑ k : Fin ℓ,
        if hk : k.1 < ℓ - d then repeatBlockBase ℓ T q 0 ⟨d + k.1, by omega⟩ else 0) +
      repeatBlockSep s q +
      (∑ k : Fin ℓ,
        if hk : ℓ - d < k.1 then
          repeatBlockBase ℓ T ((q + 1) % (2 * (s + 1))) 0 ⟨k.1 - (ℓ - d + 1), by omega⟩
        else 0) := by
  have hc_split := sub_one_mul_add hc ℓ
  rw [sum_split_three (m := ℓ - d)]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hk : k.1 < ℓ - d
      · simp only [hk, ↓reduceIte, ↓reduceDIte]
        have htk : (c - 1) * ℓ + d + k.1 < c * ℓ := by omega
        have htk1 : (c - 1) * ℓ + d + k.1 < c * ℓ + 1 := by omega
        have hltW := lt_period_of_block hq htk1
        rw [show (⟨(q * (c * ℓ + 1) + ((c - 1) * ℓ + d) + k.1) % (2 * (s + 1) * (c * ℓ + 1)),
            Nat.mod_lt _ (by positivity)⟩ : Fin (2 * (s + 1) * (c * ℓ + 1))) =
            ⟨q * (c * ℓ + 1) + ((c - 1) * ℓ + d + k.1), hltW⟩ by
          ext; dsimp; rw [Nat.add_assoc (q * (c * ℓ + 1)), Nat.mod_eq_of_lt hltW],
          repeatMeasPeriod_block_apply T hℓ hq htk1]
        simp only [htk, ↓reduceIte]
        congr 1; apply Fin.ext; dsimp
        rw [show (c - 1) * ℓ + d + k.1 = ℓ * (c - 1) + (d + k.1) by ring,
          Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      · simp [hk]
    · rw [show (∑ k : Fin ℓ,
          if k.1 = ℓ - d then
            repeatMeasPeriod c ℓ T 0
              ⟨(q * (c * ℓ + 1) + ((c - 1) * ℓ + d) + k.1) % (2 * (s + 1) * (c * ℓ + 1)),
                Nat.mod_lt _ (by positivity)⟩
          else 0) =
        ∑ k : Fin ℓ, if k.1 = ℓ - d then repeatBlockSep s q else 0 by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hk : k.1 = ℓ - d
        · simp only [hk, ↓reduceIte]
          have htk1 : c * ℓ < c * ℓ + 1 := Nat.lt_succ_self _
          have hltW := lt_period_of_block hq htk1
          rw [show (⟨(q * (c * ℓ + 1) + ((c - 1) * ℓ + d) + (ℓ - d)) %
              (2 * (s + 1) * (c * ℓ + 1)), Nat.mod_lt _ (by positivity)⟩ :
              Fin (2 * (s + 1) * (c * ℓ + 1))) = ⟨q * (c * ℓ + 1) + c * ℓ, hltW⟩ by
            ext; dsimp
            rw [Nat.add_assoc (q * (c * ℓ + 1)), show (c - 1) * ℓ + d + (ℓ - d) = c * ℓ by omega,
              Nat.mod_eq_of_lt hltW],
            repeatMeasPeriod_block_apply T hℓ hq htk1]
          simp
        · simp [hk], sum_fin_ite_eq_single (by omega)]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : ℓ - d < k.1
    · simp only [hk, ↓reduceIte, ↓reduceDIte]
      set u := k.1 - (ℓ - d + 1)
      have hu_lt : u < ℓ := by
        have := k.2
        omega
      have hu_cℓ : u < c * ℓ := lt_of_lt_of_le hu_lt (by simpa using Nat.mul_le_mul_right ℓ hc)
      have hu_L : u < c * ℓ + 1 := by omega
      have hq' : (q + 1) % (2 * (s + 1)) < 2 * (s + 1) := Nat.mod_lt _ (by positivity)
      have hltW := lt_period_of_block hq' hu_L
      have hsum_eq : q * (c * ℓ + 1) + ((c - 1) * ℓ + d) + k.1 = (q + 1) * (c * ℓ + 1) + u := by
        have : (c - 1) * ℓ + d + k.1 = (c * ℓ + 1) + u := by dsimp [u]; omega
        have : (q + 1) * (c * ℓ + 1) = q * (c * ℓ + 1) + (c * ℓ + 1) := by ring
        omega
      have hmodW : ((q + 1) * (c * ℓ + 1) + u) % (2 * (s + 1) * (c * ℓ + 1)) =
          ((q + 1) % (2 * (s + 1))) * (c * ℓ + 1) + u := by
        by_cases hq_end : q + 1 < 2 * (s + 1)
        · rw [Nat.mod_eq_of_lt hq_end]
          exact Nat.mod_eq_of_lt (by simpa [Nat.mod_eq_of_lt hq_end] using hltW)
        · rw [show q + 1 = 2 * (s + 1) by omega, Nat.mod_self, zero_mul, zero_add,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [show (⟨(q * (c * ℓ + 1) + ((c - 1) * ℓ + d) + k.1) % (2 * (s + 1) * (c * ℓ + 1)),
          Nat.mod_lt _ (by positivity)⟩ : Fin (2 * (s + 1) * (c * ℓ + 1))) =
          ⟨((q + 1) % (2 * (s + 1))) * (c * ℓ + 1) + u, hltW⟩ by ext; dsimp; rw [hsum_eq, hmodW],
        repeatMeasPeriod_block_apply T hℓ hq' hu_L]
      simp only [hu_cℓ, ↓reduceIte]; congr 1; apply Fin.ext; exact Nat.mod_eq_of_lt hu_lt
    · simp [hk]

theorem repeatBlockBase_zero (ℓ : ℕ) {s n : ℕ} (T : Thresholds s n) :
    repeatBlockBase ℓ T 0 = rightOnesBlock ℓ 0 := by
  rcases T with ⟨_, _, _, _⟩; simp [repeatBlockBase]

theorem repeatBlockBase_low (ℓ : ℕ) {s n : ℕ} (T : Thresholds s n)
    {q : ℕ} (hq1 : 1 ≤ q) (hqs : q ≤ s) :
    repeatBlockBase ℓ T q = rightOnesBlock ℓ (T.η ⟨q - 1, by omega⟩) := by
  change repeatBlockBase ℓ T q = rightOnesBlock ℓ (T.η ⟨q - 1, by omega⟩)
  simp [repeatBlockBase, show q ≠ 0 by omega, show q - 1 < s by omega]

theorem repeatBlockBase_mid (ℓ : ℕ) {s n : ℕ} (T : Thresholds s n) :
    repeatBlockBase ℓ T (s + 1) = leftOnesBlock ℓ ℓ := by
  rcases T with ⟨_, _, _, _⟩; simp [repeatBlockBase]

theorem repeatBlockBase_high (ℓ : ℕ) {s n : ℕ} (T : Thresholds s n)
    {q : ℕ} (hq1 : s + 2 ≤ q) (hq2 : q ≤ 2 * s + 1) :
    repeatBlockBase ℓ T q = leftOnesBlock ℓ (T.η ⟨2 * s + 1 - q, by omega⟩ - 1) := by
  change repeatBlockBase ℓ T q = leftOnesBlock ℓ (T.η ⟨2 * s + 1 - q, by omega⟩ - 1)
  simp [repeatBlockBase, show q ≠ 0 by omega, show ¬ (q - 1 < s) by omega,
    show q ≠ s + 1 by omega, show 2 * s + 1 - q < s by omega]

theorem quantize_sum_repeatMeasPeriod {c ℓ s n : ℕ} (T : Thresholds s n)
    (hc : 0 < c) (hs : 0 < s) (hℓ : 0 < ℓ)
    (hη : T.η ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ ≤ ℓ)
    {q t : ℕ} (hq : q < 2 * (s + 1)) (ht : t < c * ℓ + 1) :
    T.quantize
      (∑ k : Fin ℓ,
        repeatMeasPeriod c ℓ T 0
          ⟨(q * (c * ℓ + 1) + t + k.1) % (2 * (s + 1) * (c * ℓ + 1)),
            Nat.mod_lt _ (by positivity)⟩) =
      pairedGrayDigit (s + 1) q := by
  have hη_le : ∀ idx : Fin s, T.η idx ≤ ℓ := fun idx ↦
    (T.monotone (by change idx.1 ≤ s - 1; omega)).trans hη
  have hη_pos : ∀ idx : Fin s, 0 < T.η idx := T.pos
  have hc_split := sub_one_mul_add hc ℓ
  have hdigit : pairedGrayDigit (s + 1) q = if q < s + 1 then q else 2 * (s + 1) - 1 - q := by
    rw [pairedGrayDigit_def, Nat.mod_eq_of_lt hq]
  have hη0_le := hη_le ⟨0, hs⟩; have hη0_pos := hη_pos ⟨0, hs⟩
  have hηs_pos := hη_pos ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩
  by_cases htw : t ≤ (c - 1) * ℓ
  · rw [sum_repeatMeasPeriod_within T hc hℓ hq htw, hdigit]
    by_cases hq0 : q = 0
    · subst hq0; simp only [Nat.zero_lt_succ, ↓reduceIte, T.quantize_eq_zero_iff hs,
        repeatBlockBase_zero, sum_rightOnesBlock (Nat.zero_le ℓ)]; exact hη0_pos
    · by_cases hqs : q < s
      · simp only [show q < s + 1 by omega, ↓reduceIte]
        let i₁ : Fin s := ⟨q - 1, by omega⟩
        rw [repeatBlockBase_low ℓ T (by omega) (Nat.le_of_lt hqs)]
        change T.quantize (∑ u : Fin ℓ, rightOnesBlock ℓ (T.η i₁) 0 u) = q
        rw [sum_rightOnesBlock (hη_le i₁)]
        exact (T.quantize_eq_mid i₁ (by dsimp [i₁]; omega) le_rfl
          (T.strictMono (Nat.lt_succ_self _))).trans (by dsimp [i₁]; omega)
      · by_cases hq_eq_s : q = s
        · rw [hq_eq_s]; simp only [Nat.lt_succ_self, ↓reduceIte, T.quantize_eq_s_iff hs,
            repeatBlockBase_low ℓ T hs le_rfl, sum_rightOnesBlock hη, le_rfl]
        · by_cases hq_eq_s1 : q = s + 1
          · subst hq_eq_s1; simp only [Nat.lt_irrefl, ↓reduceIte,
              show 2 * (s + 1) - 1 - (s + 1) = s by omega,
              T.quantize_eq_s_iff hs, repeatBlockBase_mid, sum_leftOnesBlock le_rfl, hη]
          · by_cases hq_lt_last : q ≤ 2 * s
            · simp only [show ¬ (q < s + 1) by omega, ↓reduceIte,
                show 2 * (s + 1) - 1 - q = (2 * s - q) + 1 by omega]
              let i₁ : Fin s := ⟨2 * s - q, by omega⟩; let i₂ : Fin s := ⟨2 * s - q + 1, by omega⟩
              have hη2_le := hη_le i₂; have hη2_pos := hη_pos i₂
              have hlt_η : T.η i₁ < T.η i₂ := T.strictMono (Nat.lt_succ_self _)
              rw [repeatBlockBase_high ℓ T (by omega) (by omega),
                show (⟨2 * s + 1 - q, by omega⟩ : Fin s) = i₂ by ext; dsimp [i₂]; omega,
                sum_leftOnesBlock (by omega)]
              refine T.quantize_eq_mid i₁ (by dsimp [i₁]; omega) (by omega) ?_
              change T.η i₂ - 1 < T.η i₂; omega
            · have hq_last : q = 2 * s + 1 := by omega
              subst hq_last
              simp only [show ¬ (2 * s + 1 < s + 1) by omega, ↓reduceIte,
                show 2 * (s + 1) - 1 - (2 * s + 1) = 0 by omega, T.quantize_eq_zero_iff hs]
              rw [repeatBlockBase_high ℓ T (by omega) le_rfl,
                show (⟨2 * s + 1 - (2 * s + 1), by omega⟩ : Fin s) = ⟨0, hs⟩ by ext; simp,
                sum_leftOnesBlock (by omega)]; omega
  · set d := t - (c - 1) * ℓ
    have hd1 : 1 ≤ d := by omega
    have hdℓ : d ≤ ℓ := by omega
    rw [show t = (c - 1) * ℓ + d by omega, sum_repeatMeasPeriod_cross T hc hℓ hq hd1 hdℓ, hdigit]
    by_cases hq0 : q = 0
    · subst hq0; simp only [Nat.zero_lt_succ, ↓reduceIte, T.quantize_eq_zero_iff hs,
        Nat.mod_eq_of_lt (show 0 + 1 < 2 * (s + 1) by omega), repeatBlockBase_zero,
        repeatBlockBase_low ℓ T le_rfl hs, sum_rightOnesBlock_left (Nat.zero_le ℓ) hdℓ,
        sum_rightOnesBlock_right hη0_le hdℓ]; unfold repeatBlockSep; split_ifs <;> omega
    · by_cases hqs : q < s
      · simp only [show q < s + 1 by omega, ↓reduceIte,
          Nat.mod_eq_of_lt (show q + 1 < 2 * (s + 1) by omega)]
        let i₁ : Fin s := ⟨q - 1, by omega⟩; let i₂ : Fin s := ⟨q - 1 + 1, by omega⟩
        have hη1_le := hη_le i₁; have hη2_le := hη_le i₂
        have hlt_η : T.η i₁ < T.η i₂ := T.strictMono (Nat.lt_succ_self _)
        rw [repeatBlockBase_low ℓ T (by omega) (Nat.le_of_lt hqs),
          repeatBlockBase_low ℓ T (by omega) (by omega),
          show (⟨q + 1 - 1, by omega⟩ : Fin s) = i₂ by ext; dsimp [i₂]; omega,
          sum_rightOnesBlock_left hη1_le hdℓ, sum_rightOnesBlock_right hη2_le hdℓ]
        refine (T.quantize_eq_mid i₁ (by dsimp [i₁]; omega) ?_ ?_).trans (by dsimp [i₁]; omega)
        · unfold repeatBlockSep; split_ifs <;> omega
        · change min (T.η i₁) (ℓ - d) + repeatBlockSep s q + (d - 1 - (ℓ - T.η i₂)) < T.η i₂
          unfold repeatBlockSep; split_ifs <;> omega
      · by_cases hq_eq_s : q = s
        · rw [hq_eq_s]; simp only [Nat.lt_succ_self, ↓reduceIte, T.quantize_eq_s_iff hs]
          rw [Nat.mod_eq_of_lt (show s + 1 < 2 * (s + 1) by omega),
            repeatBlockBase_low ℓ T hs le_rfl, repeatBlockBase_mid,
            sum_rightOnesBlock_left hη hdℓ, sum_leftOnesBlock_right hd1 hdℓ]
          unfold repeatBlockSep; split_ifs <;> omega
        · by_cases hq_eq_s1 : q = s + 1
          · subst hq_eq_s1; simp only [Nat.lt_irrefl, ↓reduceIte,
              show 2 * (s + 1) - 1 - (s + 1) = s by omega,
              T.quantize_eq_s_iff hs, Nat.mod_eq_of_lt (show s + 1 + 1 < 2 * (s + 1) by omega),
              repeatBlockBase_mid]
            rw [repeatBlockBase_high ℓ T le_rfl (by omega),
              show (⟨2 * s + 1 - (s + 2), by omega⟩ : Fin s) =
                ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ by ext; dsimp; omega,
              sum_leftOnesBlock_left le_rfl hd1 hdℓ, sum_leftOnesBlock_right hd1 hdℓ]
            unfold repeatBlockSep; split_ifs <;> omega
          · by_cases hq_lt_last : q ≤ 2 * s
            · simp only [show ¬ (q < s + 1) by omega, ↓reduceIte,
                show 2 * (s + 1) - 1 - q = (2 * s - q) + 1 by omega,
                Nat.mod_eq_of_lt (show q + 1 < 2 * (s + 1) by omega)]
              let i₁ : Fin s := ⟨2 * s - q, by omega⟩; let i₂ : Fin s := ⟨2 * s - q + 1, by omega⟩
              have hη1_le := hη_le i₁; have hη2_le := hη_le i₂
              have hη1_pos := hη_pos i₁; have hη2_pos := hη_pos i₂
              have hlt_η : T.η i₁ < T.η i₂ := T.strictMono (Nat.lt_succ_self _)
              rw [repeatBlockBase_high ℓ T (by omega) (by omega),
                repeatBlockBase_high ℓ T (by omega) (by omega),
                show (⟨2 * s + 1 - q, by omega⟩ : Fin s) = i₂ by ext; dsimp [i₂]; omega,
                show (⟨2 * s + 1 - (q + 1), by omega⟩ : Fin s) = i₁ by ext; dsimp [i₁]; omega,
                sum_leftOnesBlock_left (by omega) hd1 hdℓ, sum_leftOnesBlock_right hd1 hdℓ]
              refine T.quantize_eq_mid i₁ (by dsimp [i₁]; omega) ?_ ?_
              · unfold repeatBlockSep; split_ifs <;> omega
              · change (T.η i₂ - 1 - d) + repeatBlockSep s q + min (d - 1) (T.η i₁ - 1) < T.η i₂
                unfold repeatBlockSep; split_ifs <;> omega
            · have hq_last : q = 2 * s + 1 := by omega
              subst hq_last
              simp only [show ¬ (2 * s + 1 < s + 1) by omega, ↓reduceIte,
                show 2 * (s + 1) - 1 - (2 * s + 1) = 0 by omega, T.quantize_eq_zero_iff hs,
                show (2 * s + 1 + 1) % (2 * (s + 1)) = 0 by
                  rw [show 2 * s + 1 + 1 = 2 * (s + 1) by omega, Nat.mod_self]]
              rw [repeatBlockBase_high ℓ T (by omega) le_rfl,
                show (⟨2 * s + 1 - (2 * s + 1), by omega⟩ : Fin s) = ⟨0, hs⟩ by ext; simp,
                repeatBlockBase_zero, sum_leftOnesBlock_left (by omega) hd1 hdℓ,
                sum_rightOnesBlock_right (Nat.zero_le ℓ) hdℓ]
              unfold repeatBlockSep; split_ifs <;> omega

theorem pairedGrayDigit_div_mod_mul (m b a i : ℕ) (hb : 0 < b) :
    pairedGrayDigit m ((i % (b * (2 * m * a))) / b) = pairedGrayDigit m (i / b) := by
  set W := b * (2 * m * a)
  have hdiv : i / b = 2 * m * (a * (i / W)) + (i % W) / b := by
    have hi_decomp : i = b * (2 * m * (a * (i / W))) + i % W := by
      calc
        i = W * (i / W) + i % W := (Nat.div_add_mod i W).symm
        _ = b * (2 * m * (a * (i / W))) + i % W := by dsimp [W]; ring
    conv_lhs => rw [hi_decomp]
    rw [Nat.mul_add_div hb]
  rw [← pairedGrayDigit_mod m (i / b), hdiv, Nat.mul_add_mod, pairedGrayDigit_mod]

/-- **Lemma 1**: For $c \ge 1$, $s \ge 1$, $\ell \ge 1$, and
$\eta_s \le \ell$, the periodic measurement row $\mathbf{m}(c) = \text{repeatMeas } n c \ell T$
produces the quantized outcome $\text{pairedGrayDigit } (s + 1) \lfloor i / (c\ell + 1) \rfloor$ on
every fixed-length burst $\mathbf{b}^i$ ($i + \ell \le n$). -/
theorem measOutcome_repeatMeas {n c ℓ s : ℕ} (T : Thresholds s n)
    (hc : 0 < c) (hs : 0 < s) (hℓ : 0 < ℓ)
    (hη : T.η ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ ≤ ℓ)
    {i : ℕ} (hi : i + ℓ ≤ n) :
    measOutcome T (repeatMeas n c ℓ T) (fixedBurstVec n ℓ i) 0 =
      pairedGrayDigit (s + 1) (i / (c * ℓ + 1)) := by
  set L := c * ℓ + 1; set W := 2 * (s + 1) * L
  have hL : 0 < L := Nat.succ_pos _; have hW : 0 < W := by positivity
  simp only [measOutcome_apply, measApply_apply, measDot_fixedBurstVec hi, repeatMeas,
    periodicCols_apply_of_pos _ _ hW]
  set i₀ := i % W; set q := i₀ / L; set t := i₀ % L
  have hi₀_lt : i₀ < W := Nat.mod_lt i hW
  have hq : q < 2 * (s + 1) := Nat.div_lt_of_lt_mul (by simpa [W, Nat.mul_comm] using hi₀_lt)
  have ht : t < L := Nat.mod_lt i₀ hL
  have hi₀_eq : q * L + t = i₀ := by dsimp [q, t]; rw [Nat.mul_comm, Nat.div_add_mod]
  rw [show (∑ k : Fin ℓ, repeatMeasPeriod c ℓ T 0 ⟨(i + k.1) % W, Nat.mod_lt _ hW⟩) =
      ∑ k : Fin ℓ, repeatMeasPeriod c ℓ T 0 ⟨(q * L + t + k.1) % W, Nat.mod_lt _ hW⟩ from
    Finset.sum_congr rfl fun k _ ↦ by congr 1; ext; dsimp [i₀]; rw [hi₀_eq, Nat.mod_add_mod],
    quantize_sum_repeatMeasPeriod T hc hs hℓ hη hq ht]
  dsimp [q, i₀]
  rw [show W = L * (2 * (s + 1) * 1) by dsimp [W]; ring,
    pairedGrayDigit_div_mod_mul (s + 1) L 1 i hL]

/-- Matrix-form statement of Lemma 1: the outcome matrix of `repeatMeas n c ℓ T` equals
$([0, \dots, s, s, \dots, 0] \otimes \mathbf{1}^{c\ell + 1})^\infty$. -/
theorem outcomeMatrix_repeatMeas {n c ℓ s : ℕ} (T : Thresholds s n)
    (hc : 0 < c) (hs : 0 < s) (hℓ : 0 < ℓ) (hℓn : ℓ ≤ n)
    (hη : T.η ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ ≤ ℓ)
    (r : Fin 1) (i : Fin (n - ℓ + 1)) :
    outcomeMatrix n ℓ T (repeatMeas n c ℓ T) r i =
      periodicCols (n - ℓ + 1) (kronOnes (c * ℓ + 1) (pairedGrayCode (s + 1) 1)) r i := by
  have hr : r = 0 := Fin.ext (by omega); subst hr
  rw [outcomeMatrix_apply, measOutcome_repeatMeas T hc hs hℓ hη (by omega)]
  set L := c * ℓ + 1
  have hL : 0 < L := Nat.succ_pos _; have hW : 0 < 2 * (s + 1) ^ 1 * L := by positivity
  simp only [periodicCols_apply_of_pos _ _ hW, kronOnes_apply_of_pos _ _ hL,
    pairedGrayCode_apply, Nat.sub_self, pow_one]
  change pairedGrayDigit (s + 1) (i.1 / L) =
    pairedGrayDigit (s + 1) ((i.1 % (2 * (s + 1) * L) / L) / (s + 1) ^ 0)
  rw [pow_zero, Nat.div_one, show 2 * (s + 1) * L = L * (2 * (s + 1) * 1) by ring,
    pairedGrayDigit_div_mod_mul (s + 1) L 1 i.1 hL]

attribute [nolint defsWithUnderscore] outcomeMatrix rightOnesBlock leftOnesBlock
  DistinguishesBurstsGt repeatBlockBase repeatBlockSep repeatMeasPeriod repeatMeas
  exampleThresholdsOneTwoFour

end Papers.arxiv_2304_01365
