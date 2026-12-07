module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudhir R. Ghorpade, Rati Ludhani, "On the
   Minimum Distance, Minimum Weight Codewords, and the Dimension of Projective Reed-Muller
   Codes", arXiv:2309.10196 (v2), https://arxiv.org/abs/2309.10196, DOI:
   https://doi.org/10.3934/amc.2023035. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_10196.EnumerationFibers
public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import PaperLib.LinearAlgebra.Projectivization.Subspace

import Mathlib.Data.Nat.Cast.Field
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Enumeration of Minimum Weight Codewords: Main Formula and Geometric Remark

Formalizes Section 5 (Part 2: Theorem 5.1 `thm:enum` and Remark 5.8 `rmk:Nathan`) of Sudhir R.
Ghorpade and Rati Ludhani, *"On the Minimum Distance, Minimum Weight Codewords, and the Dimension
of Projective Reed-Muller Codes"* (`arXiv:2309.10196v2`), under standard Lean axioms.

## Main declarations

- **Exact enumeration function and divisibility**:
  `Papers.«arxiv-2309.10196».prmMinWeightCount`,
  `Papers.«arxiv-2309.10196».dvd_sub_one_mul_sub_one`,
  `Papers.«arxiv-2309.10196».dvd_prmMinWeightNumerator`.
- **Theorem 5.1 (`thm:enum`)**:
  `Papers.«arxiv-2309.10196».card_minWeightCodewords_eq` ($\mathbb{N}$ form),
  `Papers.«arxiv-2309.10196».card_minWeightCodewords_eq_rat` ($\mathbb{Q}$ form matching (5.1)).
- **Remark 5.8 (`rmk:Nathan`) and collinear $k$-subsets**:
  `Papers.«arxiv-2309.10196».prmMinWeightCount_pos_eq_div`,
  `Papers.«arxiv-2309.10196».prmMinWeightCount_pos_gt_zero`,
  `Papers.«arxiv-2309.10196».prmMinWeightCount_pos`,
  `Papers.«arxiv-2309.10196».card_minWeightCodewords_of_sub_one`,
  `Papers.«arxiv-2309.10196».card_minWeightCodewords_of_sub_one_rat`,
  `Papers.«arxiv-2309.10196».collinearKSubsets`,
  `Papers.«arxiv-2309.10196».card_collinearKSubsets`,
  `Papers.«arxiv-2309.10196».card_minWeightCodewords_eq_sub_one_mul_card_collinearKSubsets`.
-/

public section

namespace Papers.arxiv_2309_10196

open Finset ReedMuller TauCeti
open scoped BigOperators LinearAlgebra.Projectivization

/-! ### 1. Counting formula `prmMinWeightCount` and exact integer divisibility -/

/-- Exact number $(q^{m+1} - 1)\binom{m}{t}_q N_s$ of minimum-weight codewords of
$\mathrm{PRM}_q(d, m)$ when $d - 1 = t(q - 1) + s$ with $0 \le s < q - 1$, where $N_0 = 1$ and
for $s > 0$ the full product is divided by $s + 1$. -/
def prmMinWeightCount (q m t s : ℕ) : ℕ :=
  if s = 0 then (q ^ (m + 1) - 1) * qBinom q m t
  else ((q ^ (m + 1) - 1) * qBinom q m t * q.choose s * qBinom q (m - t) 1) / (s + 1)

/-- Unfolding equation for `prmMinWeightCount`. -/
theorem prmMinWeightCount_def (q m t s : ℕ) :
    prmMinWeightCount q m t s =
      if s = 0 then (q ^ (m + 1) - 1) * qBinom q m t
      else ((q ^ (m + 1) - 1) * qBinom q m t * q.choose s * qBinom q (m - t) 1) / (s + 1) := by
  rfl

/-- At $s = 0$, `prmMinWeightCount q m t 0` equals $(q^{m+1} - 1)\binom{m}{t}_q$. -/
@[simp]
theorem prmMinWeightCount_zero (q m t : ℕ) :
    prmMinWeightCount q m t 0 = (q ^ (m + 1) - 1) * qBinom q m t := by
  simp [prmMinWeightCount]

/-- When $s \ne 0$, `prmMinWeightCount q m t s` equals the quotient by $s + 1$. -/
theorem prmMinWeightCount_of_ne_zero {q m t s : ℕ} (hs : s ≠ 0) :
    prmMinWeightCount q m t s =
      ((q ^ (m + 1) - 1) * qBinom q m t * q.choose s * qBinom q (m - t) 1) / (s + 1) := by
  simp [prmMinWeightCount, hs]

private lemma qBinom_succ_succ_mul_sub_one' {q n k : ℕ} (hq : 1 ≤ q) (hk : k ≤ n) :
    qBinom q (n + 1) (k + 1) * (q ^ (k + 1) - 1) = (q ^ (n + 1) - 1) * qBinom q n k := by
  have h1 := qBinom_mul_pow_sub_one q n k
  have hp1 : 1 ≤ q ^ (k + 1) := Nat.one_le_pow _ _ hq
  have hp2 : 1 ≤ q ^ (n - k) := Nat.one_le_pow _ _ hq
  have hp3 : 1 ≤ q ^ (n + 1) := Nat.one_le_pow _ _ hq
  rw [qBinom_succ_succ]
  zify [hp1, hp2, hp3] at h1 ⊢
  have hexp : (q : ℤ) ^ (k + 1) * (q : ℤ) ^ (n - k) = (q : ℤ) ^ (n + 1) := by
    rw [← pow_add, show k + 1 + (n - k) = n + 1 by omega]
  linear_combination (q : ℤ) ^ (k + 1) * h1 + ((qBinom q n k : ℕ) : ℤ) * hexp

private lemma qBinom_mul_pow_sub_one_eq {q m t : ℕ} (hq : 1 ≤ q) (htm : t < m) :
    qBinom q m t * (q ^ (m - t) - 1) = (q ^ m - 1) * qBinom q (m - 1) t := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, (Nat.sub_add_cancel htm.pos).symm⟩
  have htn : t ≤ n := Nat.lt_succ_iff.mp htm
  have h1 := qBinom_succ_succ_mul_sub_one' hq (Nat.sub_le n t)
  rw [show n - t + 1 = n + 1 - t by omega, qBinom_symm q (by omega : t ≤ n + 1),
    qBinom_symm q htn] at h1
  simpa [Nat.add_sub_cancel] using h1

/-- **Remark 5.8 divisibility**: for $q \ge 2$ and $m \in \mathbb{N}$, $(q + 1)(q - 1)$ always
divides $(q^{m+1} - 1)(q^m - 1)$ because one of $m$ and $m + 1$ is even. -/
theorem dvd_sub_one_mul_sub_one {q m : ℕ} (hq : 2 ≤ q) :
    (q + 1) * (q - 1) ∣ (q ^ (m + 1) - 1) * (q ^ m - 1) := by
  have hsq : (q + 1) * (q - 1) = q ^ 2 - 1 := by
    zify [show 1 ≤ q by omega, Nat.one_le_pow 2 q (by omega)]
    ring
  have hdvd_even : ∀ k : ℕ, (q + 1) * (q - 1) ∣ q ^ (2 * k) - 1 := fun k ↦ by
    refine ⟨qBinom (q ^ 2) k 1, ?_⟩
    have h := qBinom_one_right_mul_sub_one (q ^ 2) k
    rw [← hsq, ← pow_mul, mul_comm] at h
    exact h.symm
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · exact dvd_mul_of_dvd_right (hdvd_even k) _
  · refine dvd_mul_of_dvd_left ?_ _
    simpa [show 2 * (k + 1) = 2 * k + 1 + 1 by omega] using hdvd_even (k + 1)

private lemma prmMinWeightNumerator_eq {q m t s : ℕ} (hq : 2 ≤ q) (htm : t < m) :
    (q ^ (m + 1) - 1) * qBinom q m t * q.choose s * qBinom q (m - t) 1 =
      (s + 1) * (((q ^ (m + 1) - 1) * (q ^ m - 1) / ((q + 1) * (q - 1))) *
        qBinom q (m - 1) t * (q + 1).choose (s + 1)) := by
  have hq1 : 1 ≤ q := by omega
  have hqsub : 0 < q - 1 := by omega
  let K := (q ^ (m + 1) - 1) * (q ^ m - 1) / ((q + 1) * (q - 1))
  have hK : K * ((q + 1) * (q - 1)) = (q ^ (m + 1) - 1) * (q ^ m - 1) :=
    Nat.div_mul_cancel (dvd_sub_one_mul_sub_one hq)
  have hqb : qBinom q m t * (qBinom q (m - t) 1 * (q - 1)) = (q ^ m - 1) * qBinom q (m - 1) t := by
    rw [qBinom_one_right_mul_sub_one, qBinom_mul_pow_sub_one_eq hq1 htm]
  have hch : (q + 1) * q.choose s = (q + 1).choose (s + 1) * (s + 1) :=
    Nat.add_one_mul_choose_eq q s
  apply Nat.eq_of_mul_eq_mul_right hqsub
  calc (q ^ (m + 1) - 1) * qBinom q m t * q.choose s * qBinom q (m - t) 1 * (q - 1)
      = (q ^ (m + 1) - 1) * (qBinom q m t * (qBinom q (m - t) 1 * (q - 1))) * q.choose s := by
          ring
    _ = ((q ^ (m + 1) - 1) * (q ^ m - 1)) * qBinom q (m - 1) t * q.choose s := by
          rw [hqb]; ring
    _ = K * ((q + 1) * (q - 1)) * qBinom q (m - 1) t * q.choose s := by rw [← hK]
    _ = K * qBinom q (m - 1) t * ((q + 1) * q.choose s) * (q - 1) := by ring
    _ = K * qBinom q (m - 1) t * ((q + 1).choose (s + 1) * (s + 1)) * (q - 1) := by rw [hch]
    _ = (s + 1) * (K * qBinom q (m - 1) t * (q + 1).choose (s + 1)) * (q - 1) := by ring

/-- Exact divisibility of the full numerator of Theorem 5.1 by $s + 1$: although the individual
factor $N_s = \frac{1}{s+1}\binom{q}{s}\binom{m-t}{1}_q$ need not be an integer (for example,
$q = 3, m = 2, t = 1, s = 1$ gives $N_1 = 3/2$), the full numerator
$(q^{m+1}-1)\binom{m}{t}_q \binom{q}{s}\binom{m-t}{1}_q$ is always divisible by $s + 1$. -/
theorem dvd_prmMinWeightNumerator {q m t s : ℕ} (hq : 2 ≤ q) (htm : t < m) :
    (s + 1) ∣ (q ^ (m + 1) - 1) * qBinom q m t * q.choose s * qBinom q (m - t) 1 := by
  exact ⟨_, prmMinWeightNumerator_eq hq htm⟩

/-! ### 2. Theorem 5.1 (`thm:enum`): enumeration of minimum-weight codewords -/

private lemma t_lt_m_of_pos_s {q m d t s : ℕ} (hd_le : d ≤ m * (q - 1) + 1)
    (hd_eq : d - 1 = t * (q - 1) + s) (hs0 : 0 < s) : t < m := by
  by_contra hge
  have hle : m ≤ t := Nat.le_of_not_gt hge
  have hmul : m * (q - 1) ≤ t * (q - 1) := Nat.mul_le_mul_right (q - 1) hle
  omega

/-- **Theorem 5.1 (`thm:enum`, $\mathbb{N}$ form)**: for $1 \le d \le m(q - 1) + 1$ with
$d - 1 = t(q - 1) + s$ and $0 \le s < q - 1$, the number of minimum-weight codewords of
`projectiveReedMullerCode F d m` equals `prmMinWeightCount (Fintype.card F) m t s`. -/
theorem card_minWeightCodewords_eq (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {m d t s : ℕ} (hd : 1 ≤ d) (hd_le : d ≤ m * (Fintype.card F - 1) + 1)
    (hd_eq : d - 1 = t * (Fintype.card F - 1) + s) (hs : s < Fintype.card F - 1) :
    #(minWeightCodewords F d m) = prmMinWeightCount (Fintype.card F) m t s := by
  classical
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  rcases Nat.eq_zero_or_pos s with rfl | hs0
  · rw [prmMinWeightCount_zero]
    exact card_minWeightCodewords_of_s_eq_zero F hd hd_le (by omega)
  · have htm : t < m := t_lt_m_of_pos_s hd_le hd_eq hs0
    let _ : Fintype (EnumTuple F m t s) := Fintype.ofFinite (EnumTuple F m t s)
    have hfib_enum :
        #(Finset.univ : Finset (EnumTuple F m t s)) =
          ∑ σ ∈ minWeightSupports F d m,
            #((Finset.univ : Finset (EnumTuple F m t s)).filter fun x ↦ psiMap x = σ) :=
      Finset.card_eq_sum_card_fiberwise fun x _ ↦
        psiMap_mem_minWeightSupports hd hd_le hd_eq hs0 hs x
    have hfib_const : ∀ σ ∈ minWeightSupports F d m,
        #((Finset.univ : Finset (EnumTuple F m t s)).filter fun x ↦ psiMap x = σ) =
          (s + 1) * (q - 1) ^ 2 * q ^ (2 * t + 1) := by
      intro σ hσ
      obtain ⟨x₀, rfl⟩ := psiMap_surjective hd hd_le hd_eq hs0 hs σ hσ
      have hcard := natCard_psiMap_fiber hs0 hs x₀
      let e :
          ↥((Finset.univ : Finset (EnumTuple F m t s)).filter fun x ↦
              psiMap x = psiMap x₀) ≃
            {y : EnumTuple F m t s // psiMap y = psiMap x₀} :=
        ⟨fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩,
          fun y ↦ ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr e]
      exact hcard
    have hEnum :
        Nat.card (EnumTuple F m t s) =
          #(minWeightSupports F d m) * ((s + 1) * (q - 1) ^ 2 * q ^ (2 * t + 1)) := by
      rw [Nat.card_eq_fintype_card, ← Finset.card_univ, hfib_enum,
        Finset.sum_congr rfl hfib_const, Finset.sum_const, smul_eq_mul]
    rw [natCard_enumTuple F htm] at hEnum
    have hcw := card_minWeightCodewords_eq_sub_one_mul_card_minWeightSupports F d m
    let W := (s + 1) * (q - 1) ^ 2 * q ^ (2 * t + 1)
    have hW_pos : 0 < W := by
      have h1 : 0 < q - 1 := by omega
      have h2 : 0 < q ^ (2 * t + 1) := pow_pos (by omega) _
      positivity
    have hLHS : #(minWeightCodewords F d m) * W =
        (q - 1) * (qBinom q (m + 1) (m + 1 - t) *
          (q ^ (m + 1) - q ^ t) * (q ^ (m + 1) - q ^ (t + 1)) * q.choose s) := by
      dsimp only [W]
      calc #(minWeightCodewords F d m) * ((s + 1) * (q - 1) ^ 2 * q ^ (2 * t + 1))
          = (q - 1) * (#(minWeightSupports F d m) *
              ((s + 1) * (q - 1) ^ 2 * q ^ (2 * t + 1))) := by rw [hcw]; ring
        _ = (q - 1) * (qBinom q (m + 1) (m + 1 - t) *
              (q ^ (m + 1) - q ^ t) * (q ^ (m + 1) - q ^ (t + 1)) * q.choose s) := by
            rw [← hEnum]
    have hdvd := dvd_prmMinWeightNumerator hq htm (s := s)
    have hprm_mul :
        prmMinWeightCount q m t s * (s + 1) =
          (q ^ (m + 1) - 1) * qBinom q m t * q.choose s * qBinom q (m - t) 1 := by
      rw [prmMinWeightCount_of_ne_zero (Nat.ne_of_gt hs0)]
      exact Nat.div_mul_cancel hdvd
    have hfac1 : q ^ (m + 1) - q ^ t = q ^ t * (q ^ (m + 1 - t) - 1) := by
      rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, show t + (m + 1 - t) = m + 1 by omega]
    have hfac2 : q ^ (m + 1) - q ^ (t + 1) = q ^ (t + 1) * (q ^ (m - t) - 1) := by
      rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, show t + 1 + (m - t) = m + 1 by omega]
    have hpow_t : q ^ t * q ^ (t + 1) = q ^ (2 * t + 1) := by
      rw [← pow_add, show t + (t + 1) = 2 * t + 1 by omega]
    have hqbm : qBinom q (m + 1) (m + 1 - t) = qBinom q (m + 1) t :=
      qBinom_symm q (by omega : t ≤ m + 1)
    have hqb_step : qBinom q (m + 1) t * (q ^ (m + 1 - t) - 1) =
        (q ^ (m + 1) - 1) * qBinom q m t :=
      qBinom_mul_pow_sub_one_eq (by omega) (by omega : t < m + 1)
    have hRHS : prmMinWeightCount q m t s * W =
        (q - 1) * (qBinom q (m + 1) (m + 1 - t) *
          (q ^ (m + 1) - q ^ t) * (q ^ (m + 1) - q ^ (t + 1)) * q.choose s) := by
      dsimp only [W]
      calc prmMinWeightCount q m t s * ((s + 1) * (q - 1) ^ 2 * q ^ (2 * t + 1))
          = (prmMinWeightCount q m t s * (s + 1)) * (q - 1) * (q - 1) * q ^ (2 * t + 1) := by
              ring
        _ = (q ^ (m + 1) - 1) * qBinom q m t * q.choose s *
              (qBinom q (m - t) 1 * (q - 1)) * (q - 1) * q ^ (2 * t + 1) := by
              rw [hprm_mul]; ring
        _ = (q - 1) * ((q ^ (m + 1) - 1) * qBinom q m t * (q ^ (m - t) - 1) *
              q.choose s * (q ^ t * q ^ (t + 1))) := by
              rw [qBinom_one_right_mul_sub_one, hpow_t]; ring
        _ = (q - 1) * (qBinom q (m + 1) t * (q ^ (m + 1 - t) - 1) *
              (q ^ (m - t) - 1) * q.choose s * (q ^ t * q ^ (t + 1))) := by
              rw [← hqb_step]
        _ = (q - 1) * (qBinom q (m + 1) (m + 1 - t) *
              (q ^ (m + 1) - q ^ t) * (q ^ (m + 1) - q ^ (t + 1)) * q.choose s) := by
              rw [hqbm, hfac1, hfac2]; ring
    exact Nat.eq_of_mul_eq_mul_right hW_pos (hLHS.trans hRHS.symm)

private lemma cast_qBinom_rat (q n k : ℕ) :
    ((qBinom q n k : ℕ) : ℚ) = qBinom (q : ℚ) n k :=
  RingHom.map_qBinom (Nat.castRingHom ℚ) q n k

/-- **Theorem 5.1 (`thm:enum`, rational form matching (5.1) verbatim)**: over a finite field $F$
of size $q$, for $1 \le d \le m(q - 1) + 1$ with $d - 1 = t(q - 1) + s$ and $0 \le s < q - 1$,
\[
|\mathcal{M}_q(d, m)| = (q^{m+1} - 1)\binom{m}{t}_q N_s,
\]
where $N_0 = 1$ and $N_s = \frac{1}{s+1}\binom{q}{s}\binom{m-t}{1}_q$ for $s \ne 0$. -/
theorem card_minWeightCodewords_eq_rat (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {m d t s : ℕ} (hd : 1 ≤ d) (hd_le : d ≤ m * (Fintype.card F - 1) + 1)
    (hd_eq : d - 1 = t * (Fintype.card F - 1) + s) (hs : s < Fintype.card F - 1) :
    (#(minWeightCodewords F d m) : ℚ) =
      ((Fintype.card F : ℚ) ^ (m + 1) - 1) * (qBinom (Fintype.card F) m t : ℚ) *
        (if s = 0 then 1
         else (((Fintype.card F).choose s : ℚ) *
           (qBinom (Fintype.card F) (m - t) 1 : ℚ)) / ((s : ℚ) + 1)) := by
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hpow : 1 ≤ q ^ (m + 1) := Nat.one_le_pow (m + 1) q (by omega)
  rw [card_minWeightCodewords_eq F hd hd_le hd_eq hs]
  rcases Nat.eq_zero_or_pos s with rfl | hs0
  · simp only [prmMinWeightCount_zero, ↓reduceIte, mul_one, Nat.cast_mul]
    rw [Nat.cast_sub hpow]
    dsimp only [q]
    rw [cast_qBinom_rat]
    push_cast; rfl
  · have htm : t < m := t_lt_m_of_pos_s hd_le hd_eq hs0
    have hdvd := dvd_prmMinWeightNumerator hq htm (s := s)
    rw [prmMinWeightCount_of_ne_zero (Nat.ne_of_gt hs0),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.ne_of_gt hs0))]
    rw [Nat.cast_div hdvd (by positivity)]
    push_cast [Nat.cast_sub hpow]
    dsimp only [q]
    rw [cast_qBinom_rat, cast_qBinom_rat]
    ring

/-! ### 3. Remark 5.8 (`rmk:Nathan`): positive integrality and collinear $k$-subsets -/

/-- **Remark 5.8 rewritten product formula**: for $q \ge 2$, $t < m$, and $s > 0$,
`prmMinWeightCount q m t s` factors as a product of three integers:
$\frac{(q^{m+1} - 1)(q^m - 1)}{(q + 1)(q - 1)} \binom{m - 1}{t}_q \binom{q + 1}{s + 1}$. -/
theorem prmMinWeightCount_pos_eq_div {q m t s : ℕ} (hq : 2 ≤ q) (htm : t < m) (hs0 : 0 < s) :
    prmMinWeightCount q m t s =
      ((q ^ (m + 1) - 1) * (q ^ m - 1) / ((q + 1) * (q - 1))) *
        qBinom q (m - 1) t * (q + 1).choose (s + 1) := by
  rw [prmMinWeightCount_of_ne_zero (Nat.ne_of_gt hs0), prmMinWeightNumerator_eq hq htm,
    Nat.mul_div_right _ (Nat.succ_pos s)]

/-- **Remark 5.8 strict positivity** (for $s > 0$, $s < q - 1$, $t < m$, $q \ge 2$):
`prmMinWeightCount q m t s` is always a strictly positive integer. -/
theorem prmMinWeightCount_pos_gt_zero {q m t s : ℕ} (hq : 2 ≤ q) (htm : t < m) (hs0 : 0 < s)
    (hs : s < q - 1) : 0 < prmMinWeightCount q m t s := by
  rw [prmMinWeightCount_pos_eq_div hq htm hs0]
  have hm1 : 1 ≤ m := htm.pos
  have hden_pos : 0 < (q + 1) * (q - 1) := Nat.mul_pos (by omega) (by omega)
  have hsq_le : (q + 1) * (q - 1) ≤ (q ^ (m + 1) - 1) * (q ^ m - 1) := by
    have hsq : (q + 1) * (q - 1) = q ^ 2 - 1 := by
      zify [show 1 ≤ q by omega, Nat.one_le_pow 2 q (by omega)]
      ring
    have hpow2 : q ^ 2 - 1 ≤ q ^ (m + 1) - 1 :=
      Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ m + 1)) 1
    have hpow_m : 1 ≤ q ^ m - 1 := by
      have : q ^ 1 ≤ q ^ m := Nat.pow_le_pow_right (by omega) hm1
      rw [pow_one] at this
      omega
    calc (q + 1) * (q - 1)
        = (q ^ 2 - 1) * 1 := by rw [hsq, mul_one]
      _ ≤ (q ^ (m + 1) - 1) * (q ^ m - 1) := Nat.mul_le_mul hpow2 hpow_m
  have h1 : 0 < (q ^ (m + 1) - 1) * (q ^ m - 1) / ((q + 1) * (q - 1)) :=
    Nat.div_pos hsq_le hden_pos
  have h2 : 0 < qBinom q (m - 1) t := Nat.qBinom_pos q (by omega : t ≤ m - 1)
  have h3 : 0 < (q + 1).choose (s + 1) := Nat.choose_pos (by omega : s + 1 ≤ q + 1)
  exact Nat.mul_pos (Nat.mul_pos h1 h2) h3

/-- Combined positivity of `prmMinWeightCount q m t s` across all valid $(t, s)$ parameters
($s = 0$ with $t \le m$, or $0 < s < q - 1$ with $t < m$). -/
theorem prmMinWeightCount_pos {q m t s : ℕ} (hq : 2 ≤ q) (hs : s < q - 1)
    (htm : if s = 0 then t ≤ m else t < m) : 0 < prmMinWeightCount q m t s := by
  rcases Nat.eq_zero_or_pos s with rfl | hs0
  · simp only [↓reduceIte] at htm
    rw [prmMinWeightCount_zero]
    have h1 : 0 < q ^ (m + 1) - 1 := by
      have : q ^ 1 ≤ q ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      rw [pow_one] at this
      omega
    exact Nat.mul_pos h1 (Nat.qBinom_pos q htm)
  · simp only [Nat.ne_of_gt hs0, ↓reduceIte] at htm
    exact prmMinWeightCount_pos_gt_zero hq htm hs0 hs

private lemma qBinom_add_one_two_mul_sub_one (q m : ℕ) :
    qBinom q (m + 1) 2 * (q - 1) = (q ^ (m + 1) - 1) * (q ^ m - 1) / ((q + 1) * (q - 1)) := by
  rcases le_or_gt q 1 with hq | hq
  · interval_cases q
    · simp
    · simp [qBinom_one_eq_choose]
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [qBinom_eq_zero_of_lt]
    · have h1 := qBinom_mul_pow_sub_one q (m + 1) 1
      rw [show (1 + 1 : ℕ) = 2 by rfl, show m + 1 - 1 = m by omega] at h1
      have hsq : q ^ 2 - 1 = (q + 1) * (q - 1) := by
        zify [show 1 ≤ q by omega, Nat.one_le_pow 2 q (by omega)]
        ring
      have hmul : qBinom q (m + 1) 2 * ((q + 1) * (q - 1)) * (q - 1) =
          (q ^ (m + 1) - 1) * (q ^ m - 1) := by
        calc qBinom q (m + 1) 2 * ((q + 1) * (q - 1)) * (q - 1)
            = (qBinom q (m + 1) 2 * (q ^ 2 - 1)) * (q - 1) := by rw [hsq]
          _ = qBinom q (m + 1) 1 * (q ^ m - 1) * (q - 1) := by rw [h1]
          _ = (qBinom q (m + 1) 1 * (q - 1)) * (q ^ m - 1) := by ring
          _ = (q ^ (m + 1) - 1) * (q ^ m - 1) := by rw [qBinom_one_right_mul_sub_one]
      have hden_pos : 0 < (q + 1) * (q - 1) := Nat.mul_pos (by omega) (by omega)
      rw [← hmul, show qBinom q (m + 1) 2 * ((q + 1) * (q - 1)) * (q - 1) =
        (qBinom q (m + 1) 2 * (q - 1)) * ((q + 1) * (q - 1)) by ring]
      exact (Nat.mul_div_cancel _ hden_pos).symm

/-- **Remark 5.8 specialization ($\mathbb{N}$ form)**: when $t = m - 1$ ($m \ge 1$) and
$s = q - k$ ($2 \le k \le q - 1$),
$|\mathcal{M}_q(d, m)| = (q - 1) \binom{m+1}{2}_q \binom{q+1}{k}$. -/
theorem card_minWeightCodewords_of_sub_one (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {m d k : ℕ} (hm : 1 ≤ m) (hk2 : 2 ≤ k) (hk : k ≤ Fintype.card F - 1)
    (hd_eq : d - 1 = (m - 1) * (Fintype.card F - 1) + (Fintype.card F - k)) :
    #(minWeightCodewords F d m) =
      (Fintype.card F - 1) * qBinom (Fintype.card F) (m + 1) 2 * (Fintype.card F + 1).choose k := by
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hs0 : 0 < q - k := by omega
  have hs : q - k < q - 1 := by omega
  have hd : 1 ≤ d := by omega
  have hd_le : d ≤ m * (q - 1) + 1 := by
    have hmul : (m - 1) * (q - 1) + (q - 1) = m * (q - 1) := by
      zify [hm]; ring
    omega
  rw [card_minWeightCodewords_eq F hd hd_le hd_eq hs,
    prmMinWeightCount_pos_eq_div hq (by omega : m - 1 < m) hs0,
    qBinom_self, mul_one, ← qBinom_add_one_two_mul_sub_one q m,
    show q - k + 1 = q + 1 - k by omega, Nat.choose_symm (by omega : k ≤ q + 1)]
  ring

/-- **Remark 5.8 specialization ($\mathbb{Q}$ form)**: when $t = m - 1$ ($m \ge 1$) and
$s = q - k$ ($2 \le k \le q - 1$),
$|\mathcal{M}_q(d, m)| = \frac{q - 1}{q + 1} p_m p_{m-1} \binom{q + 1}{k}$. -/
theorem card_minWeightCodewords_of_sub_one_rat (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {m d k : ℕ} (hm : 1 ≤ m) (hk2 : 2 ≤ k) (hk : k ≤ Fintype.card F - 1)
    (hd_eq : d - 1 = (m - 1) * (Fintype.card F - 1) + (Fintype.card F - k)) :
    (#(minWeightCodewords F d m) : ℚ) =
      ((Fintype.card F : ℚ) - 1) / ((Fintype.card F : ℚ) + 1) *
        (projCard (Fintype.card F) (m : ℤ) : ℚ) *
        (projCard (Fintype.card F) ((m : ℤ) - 1) : ℚ) *
        ((Fintype.card F + 1).choose k : ℚ) := by
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hs0 : 0 < q - k := by omega
  have hs : q - k < q - 1 := by omega
  have hd : 1 ≤ d := by omega
  have hd_le : d ≤ m * (q - 1) + 1 := by
    have hmul : (m - 1) * (q - 1) + (q - 1) = m * (q - 1) := by
      zify [hm]; ring
    omega
  rw [card_minWeightCodewords_eq F hd hd_le hd_eq hs,
    prmMinWeightCount_pos_eq_div hq (by omega : m - 1 < m) hs0,
    qBinom_self, mul_one, show q - k + 1 = q + 1 - k by omega,
    Nat.choose_symm (by omega : k ≤ q + 1)]
  have hm_eq : ((m : ℤ) - 1) = ((m - 1 : ℕ) : ℤ) := by omega
  have hp_m : projCard q (m : ℤ) * (q - 1) = q ^ (m + 1) - 1 :=
    projCard_mul_sub_one (by omega) m
  have hp_m1 : projCard q ((m : ℤ) - 1) * (q - 1) = q ^ m - 1 := by
    rw [hm_eq]
    simpa [show m - 1 + 1 = m by omega] using projCard_mul_sub_one (by omega) (m - 1)
  have hq_rat1 : (q : ℚ) + 1 ≠ 0 := by positivity
  have hq_rat2 : (q : ℚ) - 1 ≠ 0 := by
    have : (2 : ℚ) ≤ q := Nat.ofNat_le_cast.mpr hq
    linarith
  rw [Nat.cast_mul, Nat.cast_div (dvd_sub_one_mul_sub_one hq)
    (by push_cast [Nat.cast_sub (by omega : 1 ≤ q)]; exact mul_ne_zero hq_rat1 hq_rat2)]
  have hp_m_q : (q : ℚ) ^ (m + 1) - 1 = (projCard q (m : ℤ) : ℚ) * ((q : ℚ) - 1) := by
    have := congrArg (Nat.cast (R := ℚ)) hp_m
    push_cast [Nat.cast_sub (Nat.one_le_pow (m + 1) q (by omega)),
      Nat.cast_sub (by omega : 1 ≤ q)] at this
    exact this.symm
  have hp_m1_q : (q : ℚ) ^ m - 1 = (projCard q ((m : ℤ) - 1) : ℚ) * ((q : ℚ) - 1) := by
    have := congrArg (Nat.cast (R := ℚ)) hp_m1
    push_cast [Nat.cast_sub (Nat.one_le_pow m q (by omega)),
      Nat.cast_sub (by omega : 1 ≤ q)] at this
    exact this.symm
  push_cast [Nat.cast_sub (Nat.one_le_pow (m + 1) q (by omega)),
    Nat.cast_sub (Nat.one_le_pow m q (by omega)), Nat.cast_sub (by omega : 1 ≤ q)]
  rw [hp_m_q, hp_m1_q]
  field_simp

/-- The finite set of all $k$-element collinear subsets of $\mathbb{P}^m(F)$. -/
noncomputable def collinearKSubsets (F : Type*) [Field F] [Fintype F] (m k : ℕ) :
    Finset (Finset (ℙ F (Fin (m + 1) → F))) := by
  classical
  exact Finset.univ.filter fun S ↦
    #S = k ∧ Projectivization.IsCollinear (S : Set (ℙ F (Fin (m + 1) → F)))

/-- Unfolding equation for `collinearKSubsets`. -/
theorem collinearKSubsets_def (F : Type*) [Field F] [Fintype F] (m k : ℕ) :
    collinearKSubsets F m k = by
      classical
      exact Finset.univ.filter fun S ↦
        #S = k ∧ Projectivization.IsCollinear (S : Set (ℙ F (Fin (m + 1) → F))) := by
  rfl

/-- Membership criterion for `collinearKSubsets`. -/
@[simp, grind =]
theorem mem_collinearKSubsets_iff {F : Type*} [Field F] [Fintype F] {m k : ℕ}
    {S : Finset (ℙ F (Fin (m + 1) → F))} :
    S ∈ collinearKSubsets F m k ↔
      #S = k ∧ Projectivization.IsCollinear (S : Set (ℙ F (Fin (m + 1) → F))) := by
  classical simp [collinearKSubsets]

private noncomputable def linePoints {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (M : Grassmannian F 2 (Fin (m + 1) → F)) : Finset (ℙ F (Fin (m + 1) → F)) := by
  classical
  exact Finset.univ.filter fun P ↦ P.submodule ≤ M.submodule

private lemma mem_linePoints_iff {F : Type*} [Field F] [Fintype F] {m : ℕ}
    {M : Grassmannian F 2 (Fin (m + 1) → F)} {P : ℙ F (Fin (m + 1) → F)} :
    P ∈ linePoints M ↔ P.submodule ≤ M.submodule := by
  classical simp [linePoints]

private lemma card_linePoints {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (M : Grassmannian F 2 (Fin (m + 1) → F)) :
    #(linePoints M) = Fintype.card F + 1 := by
  let V := Fin (m + 1) → F
  let e : ↥(linePoints M) ≃ {H : Grassmannian F 1 V // H.submodule ≤ M.submodule} :=
    { toFun := fun P ↦
        ⟨(Grassmannian.equivProjectivization F V).symm P.1, by
          rw [Grassmannian.equivProjectivization_symm_submodule]
          exact mem_linePoints_iff.mp P.2⟩
      invFun := fun H ↦
        ⟨Grassmannian.equivProjectivization F V H.1,
          mem_linePoints_iff.mpr <| by
            rw [Grassmannian.submodule_equivProjectivization]; exact H.2⟩
      left_inv := fun P ↦
        Subtype.ext ((Grassmannian.equivProjectivization F V).apply_symm_apply P.1)
      right_inv := fun H ↦
        Subtype.ext ((Grassmannian.equivProjectivization F V).symm_apply_apply H.1) }
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr e,
    Grassmannian.natCard_le_submodule, M.finrank_submodule, Nat.card_eq_fintype_card,
    qBinom_one_right, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]
  ring

private lemma finrank_span_eq_two_of_mem_collinearKSubsets {F : Type*} [Field F] [Fintype F]
    {m k : ℕ} (hk : 2 ≤ k) {S : Finset (ℙ F (Fin (m + 1) → F))}
    (hS : S ∈ collinearKSubsets F m k) :
    Module.finrank F
      (Projectivization.Subspace.span (S : Set (ℙ F (Fin (m + 1) → F)))).submodule = 2 := by
  obtain ⟨hcard, hcoll⟩ := mem_collinearKSubsets_iff.mp hS
  have hle2 : Module.finrank F
      (Projectivization.Subspace.span (S : Set (ℙ F (Fin (m + 1) → F)))).submodule ≤ 2 :=
    ((Projectivization.isCollinear_iff_span (S : Set (ℙ F (Fin (m + 1) → F)))).mp hcoll).2
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le one_lt_two (hcard ▸ hk))
  have hjoin_le : Projectivization.joinLine p q ≤
      Projectivization.Subspace.span (S : Set (ℙ F (Fin (m + 1) → F))) :=
    Projectivization.joinLine_le_iff.mpr
      ⟨Projectivization.Subspace.subset_span _ hp, Projectivization.Subspace.subset_span _ hq⟩
  have hge2 : 2 ≤ Module.finrank F
      (Projectivization.Subspace.span (S : Set (ℙ F (Fin (m + 1) → F)))).submodule := by
    rw [← Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr hpq]
    exact Submodule.finrank_mono (Projectivization.Subspace.submodule.monotone hjoin_le)
  exact le_antisymm hle2 hge2

/-- **Remark 5.8 geometric count**: for $m \ge 1$ and $k \ge 2$, the number of $k$-element
collinear subsets of $\mathbb{P}^m(F)$ equals $\binom{m+1}{2}_q \binom{q+1}{k}$. -/
theorem card_collinearKSubsets (F : Type*) [Field F] [Fintype F] {m k : ℕ}
    (hm : 1 ≤ m) (hk : 2 ≤ k) :
    #(collinearKSubsets F m k) =
      qBinom (Fintype.card F) (m + 1) 2 * (Fintype.card F + 1).choose k := by
  classical
  let V := Fin (m + 1) → F
  let L := Grassmannian F 2 V
  let _ : Fintype L := Fintype.ofFinite L
  obtain ⟨M₀⟩ := Grassmannian.nonempty_iff.mpr
    (by rw [Module.finrank_fin_fun]; omega : 2 ≤ Module.finrank F V)
  let lineOf (S : Finset (ℙ F V)) : L :=
    if hS : S ∈ collinearKSubsets F m k then
      ⟨(Projectivization.Subspace.span (S : Set (ℙ F V))).submodule, inferInstance,
        finrank_span_eq_two_of_mem_collinearKSubsets hk hS⟩
    else M₀
  have hlineOf_eq : ∀ {S : Finset (ℙ F V)} (hS : S ∈ collinearKSubsets F m k) (M : L),
      lineOf S = M ↔ S ⊆ linePoints M := by
    intro S hS M
    have hsp_fin :
        Module.finrank F (Projectivization.Subspace.span (S : Set (ℙ F V))).submodule = 2 :=
      finrank_span_eq_two_of_mem_collinearKSubsets hk hS
    have hline : (lineOf S).submodule =
        (Projectivization.Subspace.span (S : Set (ℙ F V))).submodule := by
      change (lineOf S).1 = _
      simp [lineOf, hS]
    constructor
    · rintro rfl P hPS
      rw [mem_linePoints_iff, hline]
      have hP : P ∈ Projectivization.Subspace.span (S : Set (ℙ F V)) :=
        Projectivization.Subspace.subset_span _ hPS
      exact Projectivization.Subspace.mem_iff_submodule_le.mp hP
    · intro hsub
      apply Grassmannian.ext
      rw [hline]
      have hle : (Projectivization.Subspace.span (S : Set (ℙ F V))).submodule ≤ M.submodule := by
        rw [Projectivization.Subspace.submodule_span]
        exact iSup₂_le fun P hPS ↦ mem_linePoints_iff.mp (hsub hPS)
      exact Submodule.eq_of_le_of_finrank_eq hle (hsp_fin.trans M.finrank_submodule.symm)
  have hpart :
      #(collinearKSubsets F m k) =
        ∑ M : L, #((collinearKSubsets F m k).filter fun S ↦ lineOf S = M) :=
    Finset.card_eq_sum_card_fiberwise fun _ _ ↦ Finset.mem_univ _
  have hfib : ∀ M : L,
      #((collinearKSubsets F m k).filter fun S ↦ lineOf S = M) = (Fintype.card F + 1).choose k := by
    intro M
    have hfilt : (collinearKSubsets F m k).filter (fun S ↦ lineOf S = M) =
        (linePoints M).powersetCard k := by
      ext S
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      constructor
      · rintro ⟨hS, hM⟩
        exact ⟨(hlineOf_eq hS M).mp hM, (mem_collinearKSubsets_iff.mp hS).1⟩
      · rintro ⟨hsub, hcard⟩
        have hcoll : Projectivization.IsCollinear (S : Set (ℙ F V)) := by
          rw [Projectivization.IsCollinear_iff]
          refine ⟨M.submodule.projectivization, ?_, ?_, fun P hP ↦ ?_⟩
          · rw [Submodule.projectivization, Projectivization.Subspace.submodule.apply_symm_apply]
            exact M.instFiniteDimensionalSubmodule
          · rw [Submodule.projectivization, Projectivization.Subspace.submodule.apply_symm_apply]
            exact M.finrank_submodule.le
          · rw [SetLike.mem_coe, Projectivization.Subspace.mem_iff_submodule_le,
              Submodule.projectivization, Projectivization.Subspace.submodule.apply_symm_apply]
            exact mem_linePoints_iff.mp (hsub hP)
        have hS : S ∈ collinearKSubsets F m k := mem_collinearKSubsets_iff.mpr ⟨hcard, hcoll⟩
        exact ⟨hS, (hlineOf_eq hS M).mpr hsub⟩
    rw [hfilt, Finset.card_powersetCard, card_linePoints M]
  rw [hpart, Finset.sum_congr rfl fun M _ ↦ hfib M, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, ← Nat.card_eq_fintype_card, Grassmannian.natCard_eq_qBinom,
    Module.finrank_fin_fun, Nat.card_eq_fintype_card]

/-- **Remark 5.8 geometric identity**: when $t = m - 1$ ($m \ge 1$) and $s = q - k$
($2 \le k \le q - 1$), $|\mathcal{M}_q(d, m)|$ equals $(q - 1)$ times the number of $k$-element
collinear subsets of $\mathbb{P}^m(F)$. -/
theorem card_minWeightCodewords_eq_sub_one_mul_card_collinearKSubsets
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] {m d k : ℕ}
    (hm : 1 ≤ m) (hk2 : 2 ≤ k) (hk : k ≤ Fintype.card F - 1)
    (hd_eq : d - 1 = (m - 1) * (Fintype.card F - 1) + (Fintype.card F - k)) :
    #(minWeightCodewords F d m) = (Fintype.card F - 1) * #(collinearKSubsets F m k) := by
  rw [card_minWeightCodewords_of_sub_one F hm hk2 hk hd_eq, card_collinearKSubsets F hm hk2]
  ring

end Papers.arxiv_2309_10196
