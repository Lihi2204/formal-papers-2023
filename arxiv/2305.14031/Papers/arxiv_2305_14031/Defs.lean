module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhonghua Li, Lu Yan, "Generating functions
   of multiple $t$-star values of general level", arXiv:2305.14031,
   https://arxiv.org/abs/2305.14031, DOI: https://doi.org/10.1016/j.aam.2025.102853. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.MultipleZeta.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Core Definitions for Multiple $t$-Star Values of General Level

This module defines the fundamental mathematical objects studied in Li and Yan's paper
*Generating functions of multiple $t$-star values of general level* (`arXiv:2305.14031`):
* multiple $t$-values $t_{N,a}(\boldsymbol{s})$ and multiple $t$-star values
  $t_{N,a}^\star(\boldsymbol{s})$ of level $N$, together with their finite, interval, and tail
  variants ${}_n t_{N,a}^\star(\boldsymbol{s})$, ${}_{n,m} t_{N,a}^\star(\boldsymbol{s})$, and
  ${}_{\infty,m} t_{N,a}^\star(\boldsymbol{s})$;
* the weighted multiple harmonic sums $W_{k,m}^\#(\boldsymbol{s})$ and indicator functions
  $\triangle(k, m)$ and $\delta(c)$;
* the block-of-twos index builder `twoBlockList`, the finite and infinite generating functions
  $D_n(\boldsymbol{c}; \boldsymbol{z})$ and $D(\boldsymbol{c}; \boldsymbol{z})$, the Pochhammer
  Beta kernel $U_{k,n}$, and the inner sums $\widetilde{D}_{k_0}(\boldsymbol{c}; \boldsymbol{z})$
  and $\widetilde{D}_{k_0}(\boldsymbol{c}; \boldsymbol{b})$.

## Main declarations

- `tLevelN`, `tStarLevelN`, `finiteTStarLevelN`, `intervalTStarLevelN`, `tailTStarLevelN`
- `tri`, `delta`, `wHash`, `wHash_cons`, `wHash_zero_zero`
- `twoBlockList`, `finiteGenFun`, `genFun`
- `cExt`, `deltaIdx`, `betaKernel`, `tildeD`, `tildeDCoef`
-/

@[expose] public section

namespace Papers.arxiv_2305_14031

open Finset

/-! ### Indicator Functions and Weighted Sums $W_{k,m}^\#$ -/

/-- The Kronecker non-equality indicator $\triangle(k, m)$ from Section 1 (`main.tex:147-151`):
$0$ if $k = m$ and $1$ if $k \ne m$. -/
def tri (k m : ℤ) : ℕ :=
  if k = m then 0 else 1

@[simp] theorem tri_self (k : ℤ) : tri k k = 0 := by simp [tri]

@[simp] theorem tri_of_ne {k m : ℤ} (h : k ≠ m) : tri k m = 1 := by simp [tri, h]

theorem tri_comm (k m : ℤ) : tri k m = tri m k := by
  by_cases h : k = m <;> simp [tri, h, eq_comm]

theorem tri_le_one (k m : ℤ) : tri k m ≤ 1 := by
  by_cases h : k = m <;> simp [tri, h]

/-- The indicator $\delta(c)$ from Section 1 (`main.tex:154-159`):
$\delta(0) = 2$, $\delta(1) = 1$, and $\delta(c) = 0$ for $c \ge 3$ (and $c = 2$). -/
def delta (c : ℕ) : ℕ :=
  match c with
  | 0 => 2
  | 1 => 1
  | _ => 0

@[simp] theorem delta_zero : delta 0 = 2 := rfl

@[simp] theorem delta_one : delta 1 = 1 := rfl

@[simp] theorem delta_of_two_le {c : ℕ} (hc : 2 ≤ c) : delta c = 0 := by
  match c, hc with
  | n + 2, _ => rfl

theorem delta_le_two (c : ℕ) : delta c ≤ 2 := by
  match c with
  | 0 => decide
  | 1 => decide
  | n + 2 => simp [delta]

theorem delta_le_one_of_pos {c : ℕ} (hc : 1 ≤ c) : delta c ≤ 1 := by
  match c, hc with
  | 1, _ => decide
  | n + 2, _ => simp [delta]

/-- The weighted multiple harmonic sum $W_{k,m}^\#(\boldsymbol{s})$ from eq. (1.1)
(`main.tex:137-144`). When $\boldsymbol{s} = (s_1, \dots, s_u) \neq \emptyset$ and $0 \le m \le k$,
$$W_{k,m}^\#(\boldsymbol{s}) = \sum_{k \ge l_1 \ge \cdots \ge l_u \ge m}
  \frac{2^{\triangle(k, l_1) + \triangle(l_1, l_2) + \cdots + \triangle(l_u, m)}}
       {(N l_1 + a)^{s_1} \cdots (N l_u + a)^{s_u}},$$
and otherwise $W_{k,m}^\#(\boldsymbol{s}) = 2^{\triangle(k, m)}$. -/
noncomputable def wHash (N a : ℕ) (k m : ℤ) (s : List ℕ) : ℝ :=
  if h : s ≠ [] ∧ 0 ≤ m ∧ m ≤ k then
    ∑ l : {l : Fin s.length → Finset.Icc m.toNat k.toNat // Antitone l},
      (2 : ℝ) ^ (tri k (l.1 ⟨0, List.length_pos_of_ne_nil h.1⟩ : ℕ) +
        (∑ i : Fin (s.length - 1),
          tri (l.1 ⟨i.1, by have := List.length_pos_of_ne_nil h.1; omega⟩ : ℕ)
              (l.1 ⟨i.1 + 1, by have := List.length_pos_of_ne_nil h.1; omega⟩ : ℕ)) +
        tri (l.1 ⟨s.length - 1, by have := List.length_pos_of_ne_nil h.1; omega⟩ : ℕ) m) /
        ∏ i : Fin s.length, ((N * (l.1 i : ℕ) + a : ℝ) ^ s[i])
  else
    (2 : ℝ) ^ tri k m

@[simp] theorem wHash_nil (N a : ℕ) (k m : ℤ) : wHash N a k m [] = (2 : ℝ) ^ tri k m := by
  simp [wHash]

theorem wHash_of_lt (N a : ℕ) {k m : ℤ} (h : k < m) (s : List ℕ) :
    wHash N a k m s = (2 : ℝ) ^ tri k m := by
  have hnot : ¬ (s ≠ [] ∧ 0 ≤ m ∧ m ≤ k) := fun ⟨_, _, hmk⟩ => not_lt_of_ge hmk h
  simp [wHash, hnot]

@[simp] theorem wHash_neg_one (N a m : ℕ) (s : List ℕ) :
    wHash N a (-1) (m : ℤ) s = 2 := by
  rw [wHash_of_lt N a (by omega)]
  have hne : (-1 : ℤ) ≠ (m : ℤ) := by omega
  rw [tri_of_ne hne, pow_one]

theorem wHash_nonneg (N a : ℕ) (k m : ℤ) (s : List ℕ) : 0 ≤ wHash N a k m s := by
  unfold wHash
  split_ifs with h
  · apply Finset.sum_nonneg
    intro l _
    exact div_nonneg (by positivity) (Finset.prod_nonneg fun i _ => by positivity)
  · positivity

private def antitoneIccConsEquiv {u m k : ℕ} :
    {l : Fin (u + 1) → Finset.Icc m k // Antitone l} ≃
      Σ l₀ : Finset.Icc m k, {l : Fin u → Finset.Icc m (l₀ : ℕ) // Antitone l} where
  toFun l :=
    ⟨l.1 0, ⟨fun i => ⟨(l.1 i.succ : ℕ), Finset.mem_Icc.2
      ⟨(Finset.mem_Icc.1 (l.1 i.succ).2).1, l.2 (Fin.zero_le i.succ)⟩⟩,
      fun _ _ hij => l.2 (Fin.succ_le_succ_iff.2 hij)⟩⟩
  invFun p :=
    ⟨Fin.cons p.1 (fun i => ⟨(p.2.1 i : ℕ), Finset.mem_Icc.2
      ⟨(Finset.mem_Icc.1 (p.2.1 i).2).1,
        le_trans (Finset.mem_Icc.1 (p.2.1 i).2).2 (Finset.mem_Icc.1 p.1.2).2⟩⟩), by
      intro i j hij
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact le_rfl
        | succ j' => exact (Finset.mem_Icc.1 (p.2.1 j').2).2
      | succ i' =>
        cases j using Fin.cases with
        | zero => exact absurd hij (not_le_of_gt (Fin.succ_pos i'))
        | succ j' => exact p.2.2 (Fin.succ_le_succ_iff.1 hij)⟩
  left_inv l := by
    ext i
    cases i using Fin.cases <;> rfl
  right_inv p := by
    cases p with
    | mk l₀ rest =>
      ext
      · rfl
      · apply heq_of_eq
        ext i
        rfl

private def antitoneIccZeroEquiv (m k : ℕ) :
    {l : Fin 0 → Finset.Icc m k // Antitone l} ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨Fin.elim0, fun i => i.elim0⟩
  left_inv l := by ext i; exact i.elim0
  right_inv _ := rfl

private theorem wHash_singleton (N a : ℕ) {k m : ℕ} (hmk : m ≤ k) (r : ℕ) :
    wHash N a k m [r] =
      ∑ l ∈ Finset.Icc m k, (2 : ℝ) ^ tri k l / ((N * l + a : ℝ) ^ r) * (2 : ℝ) ^ tri l m := by
  have hcond : ([r] : List ℕ) ≠ [] ∧ (0 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) ≤ (k : ℤ) :=
    ⟨List.cons_ne_nil _ _, Int.natCast_nonneg m, Int.ofNat_le.2 hmk⟩
  rw [wHash, dite_eq_left hcond]
  let heq :
      {l : Fin ([r] : List ℕ).length → Finset.Icc (m : ℤ).toNat (k : ℤ).toNat // Antitone l} ≃
        Finset.Icc m k :=
    { toFun := fun l => ⟨(l.1 0 : ℕ), by simp⟩
      invFun := fun x => ⟨fun _ => ⟨(x : ℕ), by simp⟩, fun _ _ _ => le_rfl⟩
      left_inv := fun l => by ext i; fin_cases i; rfl
      right_inv := fun x => by ext; rfl }
  rw [Fintype.sum_equiv heq _ (fun x : Finset.Icc m k =>
      (2 : ℝ) ^ tri k (x : ℕ) / ((N * (x : ℕ) + a : ℝ) ^ r) * (2 : ℝ) ^ tri (x : ℕ) m)]
  · exact Finset.sum_coe_sort (Finset.Icc m k)
      (fun l => (2 : ℝ) ^ tri k l / ((N * l + a : ℝ) ^ r) * (2 : ℝ) ^ tri l m)
  · intro l
    have hsum0 :
        (∑ i : Fin (([r] : List ℕ).length - 1),
          tri (l.1 ⟨i.1, by have := i.2; simp at this⟩ : ℕ)
              (l.1 ⟨i.1 + 1, by have := i.2; simp at this⟩ : ℕ)) = 0 := by
      simp
    simp only [hsum0, add_zero]
    rw [pow_add, mul_div_right_comm]
    change (2 : ℝ) ^ tri k (l.1 0 : ℕ) /
        (∏ i : Fin 1, (N * (l.1 i : ℕ) + a : ℝ) ^ ([r] : List ℕ)[i]) *
        (2 : ℝ) ^ tri (l.1 0 : ℕ) m = _
    rw [Fin.prod_univ_one]
    rfl

/-- Fundamental recursive decomposition of $W_{k,m}^\#(r :: \boldsymbol{s})$ for $m \le k$. -/
theorem wHash_cons (N a : ℕ) {k m : ℕ} (hmk : m ≤ k) (r : ℕ) (s : List ℕ) :
    wHash N a k m (r :: s) =
      ∑ l ∈ Finset.Icc m k,
        (2 : ℝ) ^ tri k l / ((N * l + a : ℝ) ^ r) * wHash N a l m s := by
  cases s with
  | nil =>
    simpa [wHash_nil] using wHash_singleton N a hmk r
  | cons r' s' =>
    have hcond : (r :: r' :: s') ≠ [] ∧ (0 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) ≤ (k : ℤ) :=
      ⟨List.cons_ne_nil _ _, Int.natCast_nonneg m, Int.ofNat_le.2 hmk⟩
    rw [wHash, dite_eq_left hcond]
    let heq :
        {l : Fin (r :: r' :: s').length → Finset.Icc (m : ℤ).toNat (k : ℤ).toNat // Antitone l} ≃
          Σ l₀ : Finset.Icc m k,
            {l : Fin (r' :: s').length → Finset.Icc m (l₀ : ℕ) // Antitone l} :=
      antitoneIccConsEquiv (u := (r' :: s').length) (m := m) (k := k)
    rw [Fintype.sum_equiv heq _
      (fun p : Σ l₀ : Finset.Icc m k,
          {l : Fin (r' :: s').length → Finset.Icc m (l₀ : ℕ) // Antitone l} =>
        ((2 : ℝ) ^ tri k (p.1 : ℕ) / ((N * (p.1 : ℕ) + a : ℝ) ^ r)) *
          ((2 : ℝ) ^ (tri (p.1 : ℕ) (p.2.1 ⟨0, by simp⟩ : ℕ) +
            (∑ i : Fin ((r' :: s').length - 1),
              tri (p.2.1 ⟨i.1, by omega⟩ : ℕ) (p.2.1 ⟨i.1 + 1, by omega⟩ : ℕ)) +
            tri (p.2.1 ⟨(r' :: s').length - 1, by simp⟩ : ℕ) m) /
            ∏ i : Fin (r' :: s').length, ((N * (p.2.1 i : ℕ) + a : ℝ) ^ (r' :: s')[i])))]
    · rw [Fintype.sum_sigma]
      rw [← Finset.sum_coe_sort (Finset.Icc m k) (fun l =>
        (2 : ℝ) ^ tri k l / ((N * l + a : ℝ) ^ r) * wHash N a l m (r' :: s'))]
      refine Finset.sum_congr rfl fun l₀ _ => ?_
      dsimp only
      rw [← Finset.mul_sum]
      congr 1
      have hcond' : (r' :: s') ≠ [] ∧ (0 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) ≤ ((l₀ : ℕ) : ℤ) :=
        ⟨List.cons_ne_nil _ _, Int.natCast_nonneg m,
          Int.ofNat_le.2 (Finset.mem_Icc.1 l₀.2).1⟩
      rw [wHash, dite_eq_left hcond']
      rfl
    · intro l
      have hlen : (r :: r' :: s').length = s'.length + 2 := rfl
      change
        (2 : ℝ) ^ (tri k (l.1 0 : ℕ) +
          (∑ i : Fin (s'.length + 1),
            tri (l.1 ⟨i.1, by omega⟩ : ℕ) (l.1 ⟨i.1 + 1, by omega⟩ : ℕ)) +
          tri (l.1 ⟨s'.length + 1, by simp⟩ : ℕ) m) /
          ∏ i : Fin (s'.length + 1 + 1), ((N * (l.1 i : ℕ) + a : ℝ) ^ (r :: r' :: s')[i]) = _
      have hprod :
          ∏ i : Fin (s'.length + 1 + 1), ((N * (l.1 i : ℕ) + a : ℝ) ^ (r :: r' :: s')[i]) =
            ((N * (l.1 0 : ℕ) + a : ℝ) ^ r) *
              ∏ i : Fin (s'.length + 1),
                ((N * (l.1 i.succ : ℕ) + a : ℝ) ^ (r' :: s')[i]) := by
        rw [Fin.prod_univ_succ]
        rfl
      have hsum :
          ∑ i : Fin (s'.length + 1),
            tri (l.1 ⟨i.1, by omega⟩ : ℕ) (l.1 ⟨i.1 + 1, by omega⟩ : ℕ) =
            tri (l.1 0 : ℕ) (l.1 ⟨1, by simp⟩ : ℕ) +
              ∑ i : Fin s'.length,
                tri (l.1 ⟨i.1 + 1, by omega⟩ : ℕ) (l.1 ⟨i.1 + 2, by omega⟩ : ℕ) := by
        rw [Fin.sum_univ_succ]
        rfl
      rw [hprod, hsum]
      have hpow :
          (2 : ℝ) ^ (tri k (l.1 0 : ℕ) +
              (tri (l.1 0 : ℕ) (l.1 ⟨1, by simp⟩ : ℕ) +
                ∑ i : Fin s'.length,
                  tri (l.1 ⟨i.1 + 1, by omega⟩ : ℕ)
                      (l.1 ⟨i.1 + 2, by omega⟩ : ℕ)) +
              tri (l.1 ⟨s'.length + 1, by simp⟩ : ℕ) m) =
            (2 : ℝ) ^ tri k (l.1 0 : ℕ) *
              (2 : ℝ) ^ (tri (l.1 0 : ℕ) (l.1 ⟨1, by simp⟩ : ℕ) +
                (∑ i : Fin s'.length,
                  tri (l.1 ⟨i.1 + 1, by omega⟩ : ℕ)
                      (l.1 ⟨i.1 + 2, by omega⟩ : ℕ)) +
                tri (l.1 ⟨s'.length + 1, by simp⟩ : ℕ) m) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hpow, mul_div_mul_comm]
      rfl

theorem wHash_replicate_one_succ (N a : ℕ) {k m : ℕ} (hmk : m ≤ k) (c : ℕ) :
    wHash N a k m (List.replicate (c + 1) 1) =
      ∑ l ∈ Finset.Icc m k,
        (2 : ℝ) ^ tri k l / (N * l + a : ℝ) * wHash N a l m (List.replicate c 1) := by
  simpa [List.replicate_succ] using wHash_cons N a hmk 1 (List.replicate c 1)

theorem wHash_zero_zero (N a : ℕ) (s : List ℕ) :
    wHash N a 0 0 s = 1 / (a : ℝ) ^ s.sum := by
  induction s with
  | nil => simp [wHash_nil]
  | cons r s ih =>
    have h0 : (0 : ℤ) = ((0 : ℕ) : ℤ) := rfl
    rw [h0, wHash_cons N a le_rfl r s]
    simp only [Finset.Icc_self, Finset.sum_singleton, tri_self, pow_zero, Nat.cast_zero, ih,
      List.sum_cons, pow_add]
    ring

/-! ### Multiple $t$-(Star) Values of Level $N$ and Finite / Interval Variants -/

/-- The multiple $t$-value of level $N$,
$t_{N,a}(s_1, \dots, s_u) = \sum_{k_1 > \cdots > k_u \ge 0}
  \frac{1}{(N k_1 + a)^{s_1} \cdots (N k_u + a)^{s_u}}$
(`main.tex:117`). -/
noncomputable def tLevelN (N a : ℕ) (s : List ℕ) : ℝ :=
  ∑' k : {k : Fin s.length → ℕ // StrictAnti k},
    ∏ i : Fin s.length, 1 / ((N * k.1 i + a : ℝ) ^ s[i])

/-- The multiple $t$-star value of level $N$,
$t_{N,a}^\star(s_1, \dots, s_u) = \sum_{k_1 \ge \cdots \ge k_u \ge 0}
  \frac{1}{(N k_1 + a)^{s_1} \cdots (N k_u + a)^{s_u}}$
(`main.tex:118`). -/
noncomputable def tStarLevelN (N a : ℕ) (s : List ℕ) : ℝ :=
  ∑' k : {k : Fin s.length → ℕ // Antitone k},
    ∏ i : Fin s.length, 1 / ((N * k.1 i + a : ℝ) ^ s[i])

/-- The finite form of multiple $t$-star value of level $N$,
${}_n t_{N,a}^\star(s_1, \dots, s_u) = \sum_{n \ge k_1 \ge \cdots \ge k_u \ge 0}
  \frac{1}{(N k_1 + a)^{s_1} \cdots (N k_u + a)^{s_u}}$
(`main.tex:168`). -/
noncomputable def finiteTStarLevelN (N a n : ℕ) (s : List ℕ) : ℝ :=
  ∑ k : {k : Fin s.length → Fin (n + 1) // Antitone k},
    ∏ i : Fin s.length, 1 / ((N * (k.1 i : ℕ) + a : ℝ) ^ s[i])

/-- The interval finite multiple $t$-star value of level $N$,
${}_{n,m} t_{N,a}^\star(s_1, \dots, s_u) = \sum_{n \ge k_1 \ge \cdots \ge k_u \ge m}
  \frac{1}{(N k_1 + a)^{s_1} \cdots (N k_u + a)^{s_u}}$
(`main.tex:417`). -/
noncomputable def intervalTStarLevelN (N a m n : ℕ) (s : List ℕ) : ℝ :=
  ∑ k : {k : Fin s.length → Finset.Icc m n // Antitone k},
    ∏ i : Fin s.length, 1 / ((N * (k.1 i : ℕ) + a : ℝ) ^ s[i])

/-- The tail multiple $t$-star value of level $N$,
${}_{\infty,m} t_{N,a}^\star(s_1, \dots, s_u) = \sum_{k_1 \ge \cdots \ge k_u \ge m}
  \frac{1}{(N k_1 + a)^{s_1} \cdots (N k_u + a)^{s_u}}$
(`main.tex:420`). -/
noncomputable def tailTStarLevelN (N a m : ℕ) (s : List ℕ) : ℝ :=
  ∑' k : {k : Fin s.length → ℕ // Antitone k},
    ∏ i : Fin s.length, 1 / ((N * (k.1 i + m) + a : ℝ) ^ s[i])

theorem tLevelN_one_one_eq_multipleZeta (s : List ℕ) :
    tLevelN 1 1 s = MultipleZeta.multipleZeta s := by
  rw [tLevelN, MultipleZeta.multipleZeta_def]
  simp

theorem tStarLevelN_one_one_eq_multipleZetaStar (s : List ℕ) :
    tStarLevelN 1 1 s = MultipleZeta.multipleZetaStar s := by
  rw [tStarLevelN, MultipleZeta.multipleZetaStar_def]
  simp

theorem tailTStarLevelN_zero (N a : ℕ) (s : List ℕ) :
    tailTStarLevelN N a 0 s = tStarLevelN N a s := by
  simp [tailTStarLevelN, tStarLevelN]

@[simp] theorem tLevelN_nil (N a : ℕ) : tLevelN N a [] = 1 := by
  rw [tLevelN]
  have h1 : ∀ k : {k : Fin ([] : List ℕ).length → ℕ // StrictAnti k},
      (∏ i : Fin ([] : List ℕ).length, 1 / ((N * k.1 i + a : ℝ) ^ ([])[i])) = 1 := by
    intro _; simp
  simp_rw [h1]
  rw [show (∑' _ : {k : Fin ([] : List ℕ).length → ℕ // StrictAnti k}, (1 : ℝ)) =
      ∑' _ : Unit, (1 : ℝ) from MultipleZeta.strictAntiFinZeroEquiv.tsum_eq (fun _ : Unit => 1)]
  simp

@[simp] theorem tStarLevelN_nil (N a : ℕ) : tStarLevelN N a [] = 1 := by
  rw [tStarLevelN]
  have h1 : ∀ k : {k : Fin ([] : List ℕ).length → ℕ // Antitone k},
      (∏ i : Fin ([] : List ℕ).length, 1 / ((N * k.1 i + a : ℝ) ^ ([])[i])) = 1 := by
    intro _; simp
  simp_rw [h1]
  rw [show (∑' _ : {k : Fin ([] : List ℕ).length → ℕ // Antitone k}, (1 : ℝ)) =
      ∑' _ : Unit, (1 : ℝ) from MultipleZeta.antitoneFinZeroEquiv.tsum_eq (fun _ : Unit => 1)]
  simp

@[simp] theorem tailTStarLevelN_nil (N a m : ℕ) : tailTStarLevelN N a m [] = 1 := by
  rw [tailTStarLevelN]
  have h1 : ∀ k : {k : Fin ([] : List ℕ).length → ℕ // Antitone k},
      (∏ i : Fin ([] : List ℕ).length, 1 / ((N * (k.1 i + m) + a : ℝ) ^ ([])[i])) = 1 := by
    intro _; simp
  simp_rw [h1]
  rw [show (∑' _ : {k : Fin ([] : List ℕ).length → ℕ // Antitone k}, (1 : ℝ)) =
      ∑' _ : Unit, (1 : ℝ) from MultipleZeta.antitoneFinZeroEquiv.tsum_eq (fun _ : Unit => 1)]
  simp

@[simp] theorem finiteTStarLevelN_nil (N a n : ℕ) : finiteTStarLevelN N a n [] = 1 := by
  unfold finiteTStarLevelN
  have heq : {k : Fin ([] : List ℕ).length → Fin (n + 1) // Antitone k} ≃ Unit :=
    MultipleZeta.boundedAntitoneZeroEquiv n
  rw [Fintype.sum_equiv heq _ (fun _ : Unit => (1 : ℝ))]
  · simp
  · intro _; simp

@[simp] theorem intervalTStarLevelN_nil (N a m n : ℕ) : intervalTStarLevelN N a m n [] = 1 := by
  unfold intervalTStarLevelN
  have heq : {k : Fin ([] : List ℕ).length → Finset.Icc m n // Antitone k} ≃ Unit :=
    antitoneIccZeroEquiv m n
  rw [Fintype.sum_equiv heq _ (fun _ : Unit => (1 : ℝ))]
  · simp
  · intro _; simp

theorem tLevelN_nonneg (N a : ℕ) (s : List ℕ) : 0 ≤ tLevelN N a s :=
  tsum_nonneg fun _ => Finset.prod_nonneg fun _ _ => by positivity

theorem tStarLevelN_nonneg (N a : ℕ) (s : List ℕ) : 0 ≤ tStarLevelN N a s :=
  tsum_nonneg fun _ => Finset.prod_nonneg fun _ _ => by positivity

theorem tailTStarLevelN_nonneg (N a m : ℕ) (s : List ℕ) : 0 ≤ tailTStarLevelN N a m s :=
  tsum_nonneg fun _ => Finset.prod_nonneg fun _ _ => by positivity

theorem finiteTStarLevelN_nonneg (N a n : ℕ) (s : List ℕ) : 0 ≤ finiteTStarLevelN N a n s :=
  Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity

theorem intervalTStarLevelN_nonneg (N a m n : ℕ) (s : List ℕ) :
    0 ≤ intervalTStarLevelN N a m n s :=
  Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity

theorem intervalTStarLevelN_zero_left (N a n : ℕ) (s : List ℕ) :
    intervalTStarLevelN N a 0 n s = finiteTStarLevelN N a n s := by
  let e : {k : Fin s.length → Finset.Icc 0 n // Antitone k} ≃
      {k : Fin s.length → Fin (n + 1) // Antitone k} :=
    { toFun := fun k =>
        ⟨fun i => ⟨(k.1 i : ℕ), Nat.lt_succ_of_le (Finset.mem_Icc.1 (k.1 i).2).2⟩,
          fun _ _ hij => k.2 hij⟩
      invFun := fun k =>
        ⟨fun i => ⟨(k.1 i : ℕ), Finset.mem_Icc.2 ⟨Nat.zero_le _, Nat.le_of_lt_succ (k.1 i).2⟩⟩,
          fun _ _ hij => k.2 hij⟩
      left_inv := fun k => by ext i; rfl
      right_inv := fun k => by ext i; rfl }
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

theorem finiteTStarLevelN_zero (N a : ℕ) (s : List ℕ) :
    finiteTStarLevelN N a 0 s = 1 / (a : ℝ) ^ s.sum := by
  let e : {k : Fin s.length → Fin 1 // Antitone k} ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨fun _ => 0, fun _ _ _ => le_rfl⟩
      left_inv := fun k => by
        ext i
        have h : k.1 i = 0 := Fin.eq_zero (k.1 i)
        simp [h]
      right_inv := fun _ => rfl }
  rw [finiteTStarLevelN, Fintype.sum_equiv e _ (fun _ => 1 / (a : ℝ) ^ s.sum)]
  · simp
  · intro k
    have h0 : ∀ i : Fin s.length, (k.1 i : ℕ) = 0 := fun i => by simp [Fin.eq_zero (k.1 i)]
    simp only [h0, Nat.cast_zero, mul_zero, zero_add, one_div, Finset.prod_inv_distrib]
    congr 1
    rw [Finset.prod_pow_eq_pow_sum]
    congr 1
    rw [← List.sum_ofFn]
    have hof : List.ofFn (fun i : Fin s.length => s[i]) = s := by
      simp
    rw [hof]

private def antitoneIccSplitTopEquiv {r m n : ℕ} (hmn : m ≤ n + 1) :
    {k : Fin (r + 1) → Finset.Icc m (n + 1) // Antitone k} ≃
      {k : Fin (r + 1) → Finset.Icc m n // Antitone k} ⊕
      {k : Fin r → Finset.Icc m (n + 1) // Antitone k} where
  toFun k :=
    if htop : (k.1 0 : ℕ) = n + 1 then
      Sum.inr ⟨fun i => k.1 i.succ, fun _ _ hij => k.2 (Fin.succ_le_succ_iff.2 hij)⟩
    else
      Sum.inl ⟨fun i => ⟨(k.1 i : ℕ), Finset.mem_Icc.2
        ⟨(Finset.mem_Icc.1 (k.1 i).2).1, by
          have hi : (k.1 i : ℕ) ≤ (k.1 0 : ℕ) := k.2 (Fin.zero_le i)
          have h0 : (k.1 0 : ℕ) ≤ n + 1 := (Finset.mem_Icc.1 (k.1 0).2).2
          omega⟩⟩,
        fun _ _ hij => k.2 hij⟩
  invFun
    | Sum.inl k =>
      ⟨fun i => ⟨(k.1 i : ℕ), Finset.mem_Icc.2
        ⟨(Finset.mem_Icc.1 (k.1 i).2).1,
          le_trans (Finset.mem_Icc.1 (k.1 i).2).2 (Nat.le_succ n)⟩⟩,
        fun _ _ hij => k.2 hij⟩
    | Sum.inr k =>
      ⟨Fin.cons ⟨n + 1, Finset.mem_Icc.2 ⟨hmn, le_rfl⟩⟩ k.1, by
        intro i j hij
        cases i using Fin.cases with
        | zero =>
          cases j using Fin.cases with
          | zero => exact le_rfl
          | succ j' => exact (Finset.mem_Icc.1 (k.1 j').2).2
        | succ i' =>
          cases j using Fin.cases with
          | zero => exact absurd hij (not_le_of_gt (Fin.succ_pos i'))
          | succ j' => exact k.2 (Fin.succ_le_succ_iff.1 hij)⟩
  left_inv k := by
    by_cases htop : (k.1 0 : ℕ) = n + 1
    · simp only [htop, ↓reduceDIte]
      ext i
      cases i using Fin.cases with
      | zero => exact htop.symm
      | succ i' => rfl
    · simp only [htop, ↓reduceDIte]
  right_inv x := by
    cases x with
    | inl k =>
      have hne : (k.1 0 : ℕ) ≠ n + 1 := by
        have h0 := (Finset.mem_Icc.1 (k.1 0).2).2; omega
      simp only [hne, ↓reduceDIte]
    | inr k =>
      simp only [Fin.cons_zero, ↓reduceDIte, Fin.cons_succ]

theorem intervalTStarLevelN_cons (N a : ℕ) {m n : ℕ} (hmn : m ≤ n + 1) (c : ℕ) (s : List ℕ) :
    intervalTStarLevelN N a m (n + 1) (c :: s) =
      intervalTStarLevelN N a m n (c :: s) +
        (1 / ((N * (n + 1) + a : ℝ) ^ c)) * intervalTStarLevelN N a m (n + 1) s := by
  unfold intervalTStarLevelN
  let heq :
      {k : Fin (c :: s).length → Finset.Icc m (n + 1) // Antitone k} ≃
        {k : Fin (c :: s).length → Finset.Icc m n // Antitone k} ⊕
        {k : Fin s.length → Finset.Icc m (n + 1) // Antitone k} :=
    antitoneIccSplitTopEquiv (r := s.length) hmn
  rw [Fintype.sum_equiv heq _
      (Sum.elim
        (fun k : {k : Fin (c :: s).length → Finset.Icc m n // Antitone k} =>
          ∏ i : Fin (c :: s).length, 1 / ((N * (k.1 i : ℕ) + a : ℝ) ^ (c :: s)[i]))
        (fun k : {k : Fin s.length → Finset.Icc m (n + 1) // Antitone k} =>
          (1 / ((N * (n + 1) + a : ℝ) ^ c)) *
            ∏ i : Fin s.length, 1 / ((N * (k.1 i : ℕ) + a : ℝ) ^ s[i])))]
  · rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum]
  · intro k
    by_cases htop : (k.1 0 : ℕ) = n + 1
    · simp only [heq, antitoneIccSplitTopEquiv, Equiv.coe_fn_mk, htop, ↓reduceDIte, Sum.elim_inr]
      change ∏ i : Fin (s.length + 1),
          1 / ((N * (k.1 i : ℕ) + a : ℝ) ^ (c :: s)[i]) = _
      rw [Fin.prod_univ_succ]
      simp [htop]
    · simp only [heq, antitoneIccSplitTopEquiv, Equiv.coe_fn_mk, htop, ↓reduceDIte, Sum.elim_inl]

theorem finiteTStarLevelN_cons (N a n c : ℕ) (s : List ℕ) :
    finiteTStarLevelN N a (n + 1) (c :: s) =
      finiteTStarLevelN N a n (c :: s) +
        (1 / ((N * (n + 1) + a : ℝ) ^ c)) * finiteTStarLevelN N a (n + 1) s := by
  simpa [intervalTStarLevelN_zero_left] using
    intervalTStarLevelN_cons N a (Nat.zero_le (n + 1)) c s

theorem finiteTStarLevelN_replicate_two (N a n b : ℕ) :
    finiteTStarLevelN N a (n + 1) (List.replicate b 2) =
      ∑ k ∈ Finset.range (b + 1),
        (1 / ((N * (n + 1) + a : ℝ) ^ (2 * (b - k)))) *
          finiteTStarLevelN N a n (List.replicate k 2) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [List.replicate_succ, finiteTStarLevelN_cons, ih, Finset.mul_sum]
    rw [Finset.sum_range_succ (n := b + 1)]
    simp only [Nat.sub_self, mul_zero, pow_zero, div_one, one_mul, List.replicate_succ]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkb : k ≤ b := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    rw [← mul_assoc]
    congr 1
    have hexp : 2 + 2 * (b - k) = 2 * (b + 1 - k) := by omega
    rw [one_div_mul_one_div, ← pow_add, hexp]

theorem finiteTStarLevelN_replicate_two_append_cons (N a n b c : ℕ) (rest : List ℕ) :
    finiteTStarLevelN N a (n + 1) (List.replicate b 2 ++ c :: rest) =
      (∑ k ∈ Finset.range (b + 1),
        (1 / ((N * (n + 1) + a : ℝ) ^ (2 * (b - k)))) *
          finiteTStarLevelN N a n (List.replicate k 2 ++ c :: rest)) +
      (1 / ((N * (n + 1) + a : ℝ) ^ (2 * b + c))) *
        finiteTStarLevelN N a (n + 1) rest := by
  induction b with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, Finset.range_one, Finset.sum_singleton,
      Nat.sub_self, mul_zero, pow_zero, div_one, one_mul, zero_add]
    exact finiteTStarLevelN_cons N a n c rest
  | succ b ih =>
    rw [List.replicate_succ, List.cons_append, finiteTStarLevelN_cons, ih, mul_add,
      Finset.mul_sum]
    rw [Finset.sum_range_succ (n := b + 1)]
    simp only [Nat.sub_self, mul_zero, pow_zero, div_one, one_mul, List.replicate_succ,
      List.cons_append]
    have hlast :
        (1 / ((N * (n + 1) + a : ℝ) ^ 2)) *
          ((1 / ((N * (n + 1) + a : ℝ) ^ (2 * b + c))) *
            finiteTStarLevelN N a (n + 1) rest) =
          (1 / ((N * (n + 1) + a : ℝ) ^ (2 * (b + 1) + c))) *
            finiteTStarLevelN N a (n + 1) rest := by
      have hexp : 2 + (2 * b + c) = 2 * (b + 1) + c := by omega
      rw [← mul_assoc, one_div_mul_one_div, ← pow_add, hexp]
    rw [hlast]
    have hsum :
        ∑ k ∈ Finset.range (b + 1),
          (1 / ((N * (n + 1) + a : ℝ) ^ 2)) *
            ((1 / ((N * (n + 1) + a : ℝ) ^ (2 * (b - k)))) *
              finiteTStarLevelN N a n (List.replicate k 2 ++ c :: rest)) =
        ∑ k ∈ Finset.range (b + 1),
          (1 / ((N * (n + 1) + a : ℝ) ^ (2 * (b + 1 - k)))) *
            finiteTStarLevelN N a n (List.replicate k 2 ++ c :: rest) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkb : k ≤ b := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      have hexp : 2 + 2 * (b - k) = 2 * (b + 1 - k) := by omega
      rw [← mul_assoc, one_div_mul_one_div, ← pow_add, hexp]
    rw [hsum]
    ring

/-! ### Block-of-Twos Lists, Generating Functions, and Beta Kernel -/

/-- Builds the index list $(\{2\}^{b_0}, c_1, \{2\}^{b_1}, \ldots, c_d, \{2\}^{b_d})$. -/
def twoBlockList : {d : ℕ} → (Fin d → ℕ) → (Fin (d + 1) → ℕ) → List ℕ
  | 0, _, b => List.replicate (b 0) 2
  | _ + 1, c, b =>
    List.replicate (b 0) 2 ++ c 0 :: twoBlockList (fun i => c i.succ) (fun i => b i.succ)

@[simp] theorem twoBlockList_zero (c : Fin 0 → ℕ) (b : Fin 1 → ℕ) :
    twoBlockList c b = List.replicate (b 0) 2 := rfl

theorem twoBlockList_succ {d : ℕ} (c : Fin (d + 1) → ℕ) (b : Fin (d + 2) → ℕ) :
    twoBlockList c b =
      List.replicate (b 0) 2 ++ c 0 :: twoBlockList (fun i => c i.succ) (fun i => b i.succ) :=
  rfl

theorem twoBlockList_sum {d : ℕ} (c : Fin d → ℕ) (b : Fin (d + 1) → ℕ) :
    (twoBlockList c b).sum = (∑ i : Fin d, c i) + 2 * (∑ i : Fin (d + 1), b i) := by
  induction d with
  | zero =>
    simp [twoBlockList, mul_comm]
  | succ d ih =>
    rw [twoBlockList_succ, List.sum_append, List.sum_cons, List.sum_replicate, smul_eq_mul,
      ih, Fin.sum_univ_succ (f := c), Fin.sum_univ_succ (f := b)]
    ring

/-- The finite generating function $D_n(\boldsymbol{c}; \boldsymbol{z})$ (`main.tex:172`). -/
noncomputable def finiteGenFun (N a n : ℕ) {d : ℕ} (c : Fin d → ℕ)
    (z : Fin (d + 1) → ℂ) : ℂ :=
  ∑' b : Fin (d + 1) → ℕ,
    (finiteTStarLevelN N a n (twoBlockList c b) : ℂ) * ∏ i : Fin (d + 1), (z i) ^ (2 * b i)

/-- The generating function $D(\boldsymbol{c}; \boldsymbol{z})$ (`main.tex:394`). -/
noncomputable def genFun (N a : ℕ) {d : ℕ} (c : Fin d → ℕ) (z : Fin (d + 1) → ℂ) : ℂ :=
  ∑' b : Fin (d + 1) → ℕ,
    (tStarLevelN N a (twoBlockList c b) : ℂ) * ∏ i : Fin (d + 1), (z i) ^ (2 * b i)

/-- The extended vector $(c_0, c_1, \dots, c_d, c_{d+1})$ with $c_0 = 1$ and $c_{d+1} = 0$
(`main.tex:256`). -/
def cExt {d : ℕ} (c : Fin d → ℕ) (i : Fin (d + 2)) : ℕ :=
  if h0 : i.1 = 0 then 1
  else if hd : i.1 ≤ d then c ⟨i.1 - 1, by omega⟩
  else 0

@[simp] theorem cExt_zero {d : ℕ} (c : Fin d → ℕ) : cExt c 0 = 1 := by simp [cExt]

@[simp] theorem cExt_last {d : ℕ} (c : Fin d → ℕ) : cExt c (Fin.last (d + 1)) = 0 := by
  simp [cExt]

theorem cExt_succ_castSucc {d : ℕ} (c : Fin d → ℕ) (i : Fin d) :
    cExt c i.succ.castSucc = c i := by
  have h2 : i.1 + 1 ≤ d := i.2
  simp [cExt, h2]

/-- The index weight $\delta_i = \delta(c_i) + \delta(c_{i+1})$ for $i \in \{0, \dots, d\}$
(`main.tex:256`). -/
def deltaIdx {d : ℕ} (c : Fin d → ℕ) (i : Fin (d + 1)) : ℕ :=
  delta (cExt c i.castSucc) + delta (cExt c i.succ)

theorem deltaIdx_def {d : ℕ} (c : Fin d → ℕ) (i : Fin (d + 1)) :
    deltaIdx c i = delta (cExt c i.castSucc) + delta (cExt c i.succ) := rfl

@[simp] theorem deltaIdx_d_zero (c : Fin 0 → ℕ) : deltaIdx c 0 = 3 := by
  simp [deltaIdx, cExt, delta]

theorem deltaIdx_zero_of_succ {d : ℕ} (c : Fin (d + 1) → ℕ) :
    deltaIdx c 0 = 1 + delta (c 0) := by
  simp [deltaIdx, cExt, delta]

theorem deltaIdx_succ_of_succ {d : ℕ} (c : Fin (d + 1) → ℕ) (i : Fin (d + 1)) :
    deltaIdx c i.succ = delta (c i) + delta (cExt (fun j => c j.succ) i.succ) := by
  unfold deltaIdx
  have h1 : cExt c i.succ.castSucc = c i := cExt_succ_castSucc c i
  rw [h1]
  congr 1
  by_cases hlast : i.1 = d
  · have hl1 : i.succ.succ = Fin.last (d + 2) := by ext; simp [hlast]
    have hl2 : i.succ = Fin.last (d + 1) := by ext; simp [hlast]
    rw [hl1, hl2, cExt_last, cExt_last]
  · have hilt : i.1 < d := by omega
    have h2 : cExt c i.succ.succ = c ⟨i.1 + 1, by omega⟩ := by
      have : i.succ.succ = (⟨i.1 + 1, by omega⟩ : Fin (d + 1)).succ.castSucc := by ext; simp
      rw [this, cExt_succ_castSucc]
    have h3 : cExt (fun j => c j.succ) i.succ = c ⟨i.1 + 1, by omega⟩ := by
      have : i.succ = (⟨i.1, hilt⟩ : Fin d).succ.castSucc := by ext; simp
      rw [this, cExt_succ_castSucc]
      rfl
    rw [h2, h3]

theorem deltaIdx_le_three {d : ℕ} (c : Fin d → ℕ) (hc : ∀ j, 1 ≤ c j) (i : Fin (d + 1)) :
    deltaIdx c i ≤ 3 := by
  unfold deltaIdx
  by_cases hi : i.1 = 0
  · have h0 : i.castSucc = 0 := Fin.ext hi
    rw [h0, cExt_zero, delta_one]
    have := delta_le_two (cExt c i.succ)
    omega
  · have h1 : delta (cExt c i.castSucc) ≤ 1 := by
      have hc' : cExt c i.castSucc = c ⟨i.1 - 1, by omega⟩ := by
        simp [cExt, hi, show i.1 ≤ d by omega]
      rw [hc']
      exact delta_le_one_of_pos (hc _)
    have h2 := delta_le_two (cExt c i.succ)
    omega

theorem deltaIdx_last_of_succ {d : ℕ} (c : Fin (d + 1) → ℕ) :
    deltaIdx c (Fin.last (d + 1)) = delta (c (Fin.last d)) + 2 := by
  unfold deltaIdx
  have h1 : cExt c (Fin.last (d + 1)).castSucc = c (Fin.last d) := by
    have : (Fin.last (d + 1)).castSucc = (Fin.last d).succ.castSucc := by ext; simp
    rw [this, cExt_succ_castSucc]
  have h2 : cExt c (Fin.last (d + 1)).succ = 0 := by
    have : (Fin.last (d + 1)).succ = Fin.last (d + 2) := by ext; simp
    rw [this, cExt_last]
  rw [h1, h2, delta_zero]

theorem deltaIdx_middle_le_two {d : ℕ} (c : Fin (d + 1) → ℕ) (hc : ∀ j, 1 ≤ c j)
    (i : Fin d) : deltaIdx c i.succ.castSucc ≤ 2 := by
  unfold deltaIdx
  have h1 : cExt c i.succ.castSucc.castSucc = c i.castSucc := by
    have : i.succ.castSucc.castSucc = i.castSucc.succ.castSucc := by ext; simp
    rw [this, cExt_succ_castSucc]
  have h2 : cExt c i.succ.castSucc.succ = c i.succ := by
    have : i.succ.castSucc.succ = i.succ.succ.castSucc := by ext; simp
    rw [this, cExt_succ_castSucc]
  rw [h1, h2]
  have ha := delta_le_one_of_pos (hc i.castSucc)
  have hb := delta_le_one_of_pos (hc i.succ)
  omega

/-- Evaluation of the ascending Pochhammer polynomial at $x > 0$ is strictly positive. -/
theorem ascPochhammer_eval_pos {x : ℝ} (hx : 0 < x) (n : ℕ) :
    0 < (ascPochhammer ℝ n).eval x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_pos ih (by positivity)

theorem ascPochhammer_eval_ne_zero {x : ℝ} (hx : 0 < x) (n : ℕ) :
    (ascPochhammer ℝ n).eval x ≠ 0 :=
  (ascPochhammer_eval_pos hx n).ne'

/-- The Beta-Pochhammer weight kernel $U_{k,n}$ from Section 3 (`main.tex:493`):
$$U_{k,n} = \frac{N \left[\left(\frac{a}{N}\right)_{n+1}\right]^2}
                 {(n-k)! \left(\frac{2a}{N}\right)_{n+k+1}}.$$ -/
noncomputable def betaKernel (N a k n : ℕ) : ℝ :=
  (N : ℝ) * ((ascPochhammer ℝ (n + 1)).eval ((a : ℝ) / N)) ^ 2 /
    (((n - k).factorial : ℝ) * (ascPochhammer ℝ (n + k + 1)).eval ((2 * a : ℝ) / N))

/-- Antitone chains $k_0 \ge k_1 \ge \cdots \ge k_d \ge 0$ with fixed top entry $k_0$. -/
abbrev AntitoneChain (d k₀ : ℕ) : Type :=
  {k : Fin (d + 1) → Fin (k₀ + 1) // Antitone k ∧ (k 0 : ℕ) = k₀}

/-- Helper extracting $k_{i-1}$ as an integer, with convention $k_{-1} = -1$. -/
def prevIndex {d k₀ : ℕ} (k : AntitoneChain d k₀) (i : Fin (d + 1)) : ℤ :=
  if h : i.1 = 0 then -1 else ((k.1 ⟨i.1 - 1, by omega⟩ : ℕ) : ℤ)

@[simp] theorem prevIndex_zero {d k₀ : ℕ} (k : AntitoneChain d k₀) :
    prevIndex k 0 = -1 := by
  simp [prevIndex]

/-- The inner generating-function sum $\widetilde{D}_{k_0}(\boldsymbol{c}; \boldsymbol{z})$ from
eq. (3.7) (`main.tex:525`). -/
noncomputable def tildeD (N a : ℕ) {d : ℕ} (c : Fin d → ℕ) (z : Fin (d + 1) → ℂ)
    (k₀ : ℕ) : ℂ :=
  ∑ k : AntitoneChain d k₀,
    (((ascPochhammer ℝ (k.1 (Fin.last d) : ℕ)).eval ((2 * a : ℝ) / N) /
        (((k.1 (Fin.last d) : ℕ).factorial : ℝ) *
          (N * (k.1 (Fin.last d) : ℕ) + a : ℝ)) : ℝ) : ℂ) *
      ∏ i : Fin (d + 1),
        ((-1 : ℂ) ^ ((k.1 i : ℕ) * deltaIdx c i) *
          ((N * (k.1 i : ℕ) + a : ℂ) ^ ((deltaIdx c i : ℤ) - 1)) /
            ((N * (k.1 i : ℕ) + a : ℂ) ^ 2 - (z i) ^ 2)) *
          (wHash N a (prevIndex k i) (k.1 i : ℕ)
            (List.replicate (cExt c i.castSucc - 3) 1) : ℂ)

/-- Definitional unfolding of `tildeD`. -/
theorem tildeD_def (N a : ℕ) {d : ℕ} (c : Fin d → ℕ) (z : Fin (d + 1) → ℂ) (k₀ : ℕ) :
    tildeD N a c z k₀ =
      ∑ k : AntitoneChain d k₀,
        (((ascPochhammer ℝ (k.1 (Fin.last d) : ℕ)).eval ((2 * a : ℝ) / N) /
            (((k.1 (Fin.last d) : ℕ).factorial : ℝ) *
              (N * (k.1 (Fin.last d) : ℕ) + a : ℝ)) : ℝ) : ℂ) *
          ∏ i : Fin (d + 1),
            ((-1 : ℂ) ^ ((k.1 i : ℕ) * deltaIdx c i) *
              ((N * (k.1 i : ℕ) + a : ℂ) ^ ((deltaIdx c i : ℤ) - 1)) /
                ((N * (k.1 i : ℕ) + a : ℂ) ^ 2 - (z i) ^ 2)) *
              (wHash N a (prevIndex k i) (k.1 i : ℕ)
                (List.replicate (cExt c i.castSucc - 3) 1) : ℂ) :=
  rfl

/-- The coefficient-extracted inner sum $\widetilde{D}_{k_0}(\boldsymbol{c}; \boldsymbol{b})$ from
Theorem 3.5 (`main.tex:604`). -/
noncomputable def tildeDCoef (N a : ℕ) {d : ℕ} (c : Fin d → ℕ) (b : Fin (d + 1) → ℕ)
    (k₀ : ℕ) : ℝ :=
  ∑ k : AntitoneChain d k₀,
    ((ascPochhammer ℝ (k.1 (Fin.last d) : ℕ)).eval ((2 * a : ℝ) / N) /
        (((k.1 (Fin.last d) : ℕ).factorial : ℝ) *
          (N * (k.1 (Fin.last d) : ℕ) + a : ℝ))) *
      ∏ i : Fin (d + 1),
        ((-1 : ℝ) ^ ((k.1 i : ℕ) * deltaIdx c i) /
          ((N * (k.1 i : ℕ) + a : ℝ) ^ (2 * b i + 3 - deltaIdx c i))) *
          wHash N a (prevIndex k i) (k.1 i : ℕ)
            (List.replicate (cExt c i.castSucc - 3) 1)

/-- Definitional unfolding of `tildeDCoef`. -/
theorem tildeDCoef_def (N a : ℕ) {d : ℕ} (c : Fin d → ℕ) (b : Fin (d + 1) → ℕ) (k₀ : ℕ) :
    tildeDCoef N a c b k₀ =
      ∑ k : AntitoneChain d k₀,
        ((ascPochhammer ℝ (k.1 (Fin.last d) : ℕ)).eval ((2 * a : ℝ) / N) /
            (((k.1 (Fin.last d) : ℕ).factorial : ℝ) *
              (N * (k.1 (Fin.last d) : ℕ) + a : ℝ))) *
          ∏ i : Fin (d + 1),
            ((-1 : ℝ) ^ ((k.1 i : ℕ) * deltaIdx c i) /
              ((N * (k.1 i : ℕ) + a : ℝ) ^ (2 * b i + 3 - deltaIdx c i))) *
              wHash N a (prevIndex k i) (k.1 i : ℕ)
                (List.replicate (cExt c i.castSucc - 3) 1) :=
  rfl

/-- The right-hand side $\widetilde{D}_n(\boldsymbol{c}; \boldsymbol{z})$ of Theorem 2.3
(`main.tex:253-254`). -/
noncomputable def finiteGenFunRHS (N a n : ℕ) {d : ℕ} (c : Fin d → ℕ)
    (z : Fin (d + 1) → ℂ) : ℂ :=
  ∑ k₀ ∈ Finset.range (n + 1), (betaKernel N a k₀ n : ℂ) * tildeD N a c z k₀

/-- The right-hand side of Corollary 2.4 (`main.tex:270-271`). -/
noncomputable def finiteCoefRHS (N a n : ℕ) {d : ℕ} (c : Fin d → ℕ)
    (b : Fin (d + 1) → ℕ) : ℝ :=
  ∑ k₀ ∈ Finset.range (n + 1), betaKernel N a k₀ n * tildeDCoef N a c b k₀

end Papers.arxiv_2305_14031
