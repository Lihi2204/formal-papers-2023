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

public import Papers.arxiv_2305_14031.Defs
public import PaperLib.NumberTheory.MultipleZeta.EvenTwoProduct
public import PaperLib.NumberTheory.MultipleZeta.EulerSum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Limit Transfer and Growth Bounds (Lemmas 3.1 and 3.3)

This module formalizes the analytic convergence and growth estimates in Section 3 of
Li and Yan's *Generating functions of multiple $t$-star values of general level*
(`arXiv:2305.14031`):
* convergence and summability of level-$N$ multiple $t$-star values $t_{N,a}^\star(\boldsymbol{s})$
  and their finite, interval, and tail variants;
* generating product identities for level-$N$ blocks of twos $\{2\}^l$ (eq. (3.2)), Euler sine
  upper bounds (eq. (3.4)), and uniform tail product estimates (eq. (3.5));
* Lemma 3.1 (`lemma_3_1_uniform`, `lemma_3_1`): uniform and pointwise convergence
  $\lim_{n \to \infty} D_n(\boldsymbol{c}; \boldsymbol{z}) = D(\boldsymbol{c}; \boldsymbol{z})$
  on closed polydiscs $|z_j| \le u_j < 1$;
* Lemma 3.3 (`lemma_3_3`) for $d \ge 1$ and the coefficient-extracted bound `tildeDCoef_bound`
  (eq. (3.11)) together with absolute summability (`summable_norm_tildeD`,
  `summable_abs_tildeDCoef`).

## Main declarations

- `summable_tStarLevelN_term`, `tendsto_finiteTStarLevelN`, `finiteTStarLevelN_le_tStarLevelN`
- `summable_tailTStarLevelN_term`, `tendsto_intervalTStarLevelN`, `tailTStarLevelN_le_tStarLevelN`
- `hasSum_intervalTStarLevelN_replicate_two`, `multipliable_one_sub_div_sq_levelN`,
  `hasSum_tailTStarLevelN_replicate_two`
- `tprod_inv_one_sub_div_sq_levelN_le_real`, `norm_tprod_inv_one_sub_div_sq_levelN_sub_one_le`
- `lemma_3_1_uniform`, `lemma_3_1`
- `poch_div_factorial_mul_le_one`, `wHash_replicate_one_le`
- `lemma_3_3`, `tildeDCoef_bound`, `summable_norm_tildeD`, `summable_abs_tildeDCoef`
-/

@[expose] public section

namespace Papers.arxiv_2305_14031

open Filter Finset
open scoped Topology

/-! ### Part A.1: Convergence of Level-$N$ Multiple $t$-Star Values -/

private lemma nat_add_one_le_levelN {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) (k m : ℕ) :
    k + 1 ≤ N * (k + m) + a := by
  have : k ≤ N * k := Nat.le_mul_of_pos_left k (le_trans ha1 haN)
  have : N * k ≤ N * (k + m) := Nat.mul_le_mul_left N (Nat.le_add_right k m)
  omega

private lemma cast_add_one_le_levelN {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) (k : ℕ) :
    (k + 1 : ℝ) ≤ (N * k + a : ℝ) := by
  have h := nat_add_one_le_levelN ha1 haN k 0; simp only [Nat.add_zero] at h; exact_mod_cast h

private lemma one_le_levelN (N : ℕ) {a : ℕ} (ha1 : 1 ≤ a) (k : ℕ) :
    (1 : ℝ) ≤ (N * k + a : ℝ) := by exact_mod_cast (by omega : 1 ≤ N * k + a)

private lemma levelN_pos (N : ℕ) {a : ℕ} (ha1 : 1 ≤ a) (k : ℕ) : (0 : ℝ) < (N * k + a : ℝ) :=
  lt_of_lt_of_le zero_lt_one (one_le_levelN N ha1 k)

private lemma one_le_mem_replicate_two (l : ℕ) : ∀ r ∈ List.replicate l 2, 1 ≤ r :=
  fun _ hr => by rw [List.eq_of_mem_replicate hr]; omega

private lemma two_le_head_replicate_two (l : ℕ) (hne : List.replicate l 2 ≠ []) :
    2 ≤ (List.replicate l 2).head hne := by
  cases l with | zero => exact (hne rfl).elim | succ _ => simp

/-- For $1 \le a \le N$, $m \in \mathbb{N}$, and an admissible weight list $\boldsymbol{s}$, the
series defining ${}_{\infty,m} t_{N,a}^\star(\boldsymbol{s})$ is summable. -/
theorem summable_tailTStarLevelN_term {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) (m : ℕ) {s : List ℕ}
    (hs : ∀ r ∈ s, 1 ≤ r) (hhead : ∀ hne : s ≠ [], 2 ≤ s.head hne) :
    Summable (fun k : {k : Fin s.length → ℕ // Antitone k} =>
      ∏ i : Fin s.length, 1 / ((N * (k.1 i + m) + a : ℝ) ^ s[i])) :=
  Summable.of_nonneg_of_le (fun _ => Finset.prod_nonneg fun _ _ => by positivity)
    (fun k => Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ =>
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity)
        (by exact_mod_cast nat_add_one_le_levelN ha1 haN (k.1 i) m) s[i]))
    (MultipleZeta.summable_multipleZetaStar hs hhead)

/-- For $1 \le a \le N$ and an admissible weight list $\boldsymbol{s}$, the series defining
$t_{N,a}^\star(\boldsymbol{s})$ is summable. -/
theorem summable_tStarLevelN_term {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) {s : List ℕ}
    (hs : ∀ r ∈ s, 1 ≤ r) (hhead : ∀ hne : s ≠ [], 2 ≤ s.head hne) :
    Summable (fun k : {k : Fin s.length → ℕ // Antitone k} =>
      ∏ i : Fin s.length, 1 / ((N * k.1 i + a : ℝ) ^ s[i])) := by
  simpa using summable_tailTStarLevelN_term ha1 haN 0 hs hhead

/-- Monotonicity of ${}_{n,m} t_{N,a}^\star(\boldsymbol{s})$ in the upper endpoint $n$. -/
theorem monotone_intervalTStarLevelN (N a m : ℕ) (s : List ℕ) :
    Monotone (fun n : ℕ => intervalTStarLevelN N a m n s) := fun n₁ n₂ hn => by
  let emb : {k : Fin s.length → Icc m n₁ // Antitone k} ↪
      {k : Fin s.length → Icc m n₂ // Antitone k} :=
    ⟨fun k => ⟨fun i => ⟨(k.1 i).1, mem_Icc.mpr
        ⟨(mem_Icc.mp (k.1 i).2).1, le_trans (mem_Icc.mp (k.1 i).2).2 hn⟩⟩,
        fun _ _ hij => k.2 hij⟩,
      fun _ _ h => Subtype.ext (funext fun i =>
        Subtype.ext (Subtype.mk.inj (congrFun (Subtype.mk.inj h) i)))⟩
  have heq : intervalTStarLevelN N a m n₁ s =
      ∑ k ∈ univ.map emb, ∏ i : Fin s.length, 1 / ((N * (k.1 i : ℕ) + a : ℝ) ^ s[i]) := by
    rw [sum_map]; rfl
  dsimp only; rw [heq]
  exact sum_le_univ_sum_of_nonneg fun _ => prod_nonneg fun _ _ => by positivity

/-- Monotonicity of ${}_n t_{N,a}^\star(\boldsymbol{s})$ in $n$. -/
theorem monotone_finiteTStarLevelN (N a : ℕ) (s : List ℕ) :
    Monotone (fun n : ℕ => finiteTStarLevelN N a n s) := by
  simpa [intervalTStarLevelN_zero_left] using monotone_intervalTStarLevelN N a 0 s

/-- Convergence ${}_n t_{N,a}^\star(\boldsymbol{s}) \to t_{N,a}^\star(\boldsymbol{s})$ as
$n \to \infty$ for $1 \le a \le N$ and admissible $\boldsymbol{s}$. -/
theorem tendsto_finiteTStarLevelN {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) {s : List ℕ}
    (hs : ∀ r ∈ s, 1 ≤ r) (hhead : ∀ hne : s ≠ [], 2 ≤ s.head hne) :
    Tendsto (fun n : ℕ => finiteTStarLevelN N a n s) atTop (𝓝 (tStarLevelN N a s)) :=
  ((MultipleZeta.tendsto_sum_finAntitone_tsum
    (summable_tStarLevelN_term ha1 haN hs hhead)).comp (tendsto_add_atTop_nat 1)).congr fun _ => rfl

/-- Upper bound ${}_n t_{N,a}^\star(\boldsymbol{s}) \le t_{N,a}^\star(\boldsymbol{s})$. -/
theorem finiteTStarLevelN_le_tStarLevelN {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) {s : List ℕ}
    (hs : ∀ r ∈ s, 1 ≤ r) (hhead : ∀ hne : s ≠ [], 2 ≤ s.head hne) (n : ℕ) :
    finiteTStarLevelN N a n s ≤ tStarLevelN N a s :=
  (monotone_finiteTStarLevelN N a s).ge_of_tendsto (tendsto_finiteTStarLevelN ha1 haN hs hhead) n

/-- Convergence ${}_{n,m} t_{N,a}^\star(\boldsymbol{s}) \to
{}_{\infty,m} t_{N,a}^\star(\boldsymbol{s})$ as $n \to \infty$. -/
theorem tendsto_intervalTStarLevelN {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) (m : ℕ) {s : List ℕ}
    (hs : ∀ r ∈ s, 1 ≤ r) (hhead : ∀ hne : s ≠ [], 2 ≤ s.head hne) :
    Tendsto (fun n : ℕ => intervalTStarLevelN N a m n s) atTop (𝓝 (tailTStarLevelN N a m s)) := by
  have hshift : Tendsto (fun M : ℕ => intervalTStarLevelN N a m (m + M) s) atTop
      (𝓝 (tailTStarLevelN N a m s)) := by
    refine ((MultipleZeta.tendsto_sum_finAntitone_tsum
      (summable_tailTStarLevelN_term ha1 haN m hs hhead)).comp
        (tendsto_add_atTop_nat 1)).congr fun M => ?_
    dsimp only [Function.comp_apply]
    let e : {u : Fin s.length → Fin (M + 1) // Antitone u} ≃
        {k : Fin s.length → Icc m (m + M) // Antitone k} :=
      { toFun := fun u => ⟨fun i => ⟨(u.1 i : ℕ) + m,
            mem_Icc.mpr ⟨Nat.le_add_left m _, by have := (u.1 i).2; omega⟩⟩,
          fun _ _ hij => Subtype.mk_le_mk.mpr (Nat.add_le_add_right (u.2 hij) m)⟩
        invFun := fun k => ⟨fun i => ⟨(k.1 i : ℕ) - m, by
            have := mem_Icc.mp (k.1 i).2; omega⟩,
          fun _ _ hij => Fin.mk_le_mk.mpr (Nat.sub_le_sub_right (k.2 hij) m)⟩
        left_inv := fun _ => Subtype.ext (funext fun _ => Fin.ext (Nat.add_sub_cancel _ m))
        right_inv := fun k => Subtype.ext (funext fun i =>
          Subtype.ext (Nat.sub_add_cancel (mem_Icc.mp (k.1 i).2).1)) }
    change _ = ∑ k : {k : Fin s.length → Icc m (m + M) // Antitone k},
      ∏ i : Fin s.length, 1 / ((N * (k.1 i : ℕ) + a : ℝ) ^ s[i])
    rw [← e.sum_comp]
    exact sum_congr rfl fun _ _ => prod_congr rfl fun _ _ => by simp [e]
  have hidx : Tendsto (fun n : ℕ => n - m) atTop atTop :=
    tendsto_atTop.mpr fun M => eventually_atTop.mpr ⟨M + m, fun n hn => by omega⟩
  refine (hshift.comp hidx).congr' ?_
  filter_upwards [eventually_ge_atTop m] with n hn
  dsimp only [Function.comp_apply]; rw [Nat.add_sub_cancel' hn]

/-- Upper bound ${}_{n,m} t_{N,a}^\star(\boldsymbol{s}) \le
{}_{\infty,m} t_{N,a}^\star(\boldsymbol{s})$. -/
theorem intervalTStarLevelN_le_tailTStarLevelN {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) (m : ℕ)
    {s : List ℕ} (hs : ∀ r ∈ s, 1 ≤ r) (hhead : ∀ hne : s ≠ [], 2 ≤ s.head hne) (n : ℕ) :
    intervalTStarLevelN N a m n s ≤ tailTStarLevelN N a m s :=
  (monotone_intervalTStarLevelN N a m s).ge_of_tendsto
    (tendsto_intervalTStarLevelN ha1 haN m hs hhead) n

/-- Upper bound ${}_{\infty,m} t_{N,a}^\star(\boldsymbol{s}) \le t_{N,a}^\star(\boldsymbol{s})$. -/
theorem tailTStarLevelN_le_tStarLevelN {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) (m : ℕ) {s : List ℕ}
    (hs : ∀ r ∈ s, 1 ≤ r) (hhead : ∀ hne : s ≠ [], 2 ≤ s.head hne) :
    tailTStarLevelN N a m s ≤ tStarLevelN N a s :=
  (summable_tailTStarLevelN_term ha1 haN m hs hhead).tsum_le_tsum (fun k =>
    prod_le_prod₀ (fun _ _ => by positivity) fun i _ =>
      one_div_le_one_div_of_le (pow_pos (levelN_pos N ha1 (k.1 i)) _)
        (pow_le_pow_left₀ (levelN_pos N ha1 (k.1 i)).le
          (show (N * k.1 i + a : ℝ) ≤ (N * (k.1 i + m) + a : ℝ) by
            exact_mod_cast Nat.add_le_add_right
              (Nat.mul_le_mul_left N (Nat.le_add_right _ m)) a) s[i]))
    (summable_tStarLevelN_term ha1 haN hs hhead)

/-! ### Part A.2: Two-Block Product Identities and Bounds (Eqs. (3.2), (3.4), (3.5)) -/

private lemma intervalTStarLevelN_of_lt_of_ne_nil (N a : ℕ) {m n : ℕ} (hnm : n < m)
    {s : List ℕ} (hs : s ≠ []) : intervalTStarLevelN N a m n s = 0 := by
  have : IsEmpty {k : Fin s.length → Finset.Icc m n // Antitone k} :=
    ⟨fun k => by have := Finset.mem_Icc.mp (k.1 ⟨0, List.length_pos_of_ne_nil hs⟩).2; omega⟩
  exact Fintype.sum_empty _

private lemma intervalTStarLevelN_replicate_two (N a : ℕ) {m n : ℕ} (hmn : m ≤ n + 1) (l : ℕ) :
    intervalTStarLevelN N a m (n + 1) (List.replicate l 2) =
      ∑ k ∈ Finset.range (l + 1),
        (1 / ((N * (n + 1) + a : ℝ) ^ (2 * (l - k)))) *
          intervalTStarLevelN N a m n (List.replicate k 2) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [List.replicate_succ, intervalTStarLevelN_cons N a hmn, ih, Finset.mul_sum,
      Finset.sum_range_succ (n := l + 1)]
    simp only [Nat.sub_self, mul_zero, pow_zero, div_one, one_mul, List.replicate_succ]
    rw [add_comm]; congr 1; refine Finset.sum_congr rfl fun k hk => ?_
    have hkl : k ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [← mul_assoc]; congr 1
    rw [one_div_mul_one_div, ← pow_add, show 2 + 2 * (l - k) = 2 * (l + 1 - k) by omega]

private lemma norm_sq_div_levelN_sq_lt_one (N : ℕ) {a : ℕ} (ha1 : 1 ≤ a) (k : ℕ) {z : ℂ}
    (hz : ‖z‖ < 1) : ‖z ^ 2 / (N * k + a : ℂ) ^ 2‖ < 1 := by
  rw [show (N * k + a : ℂ) = ((N * k + a : ℝ) : ℂ) by push_cast; rfl,
    norm_div, norm_pow, norm_pow, Complex.norm_of_nonneg (levelN_pos N ha1 k).le]
  exact (div_lt_one (by positivity)).mpr
    (pow_lt_pow_left₀ (lt_of_lt_of_le hz (one_le_levelN N ha1 k)) (norm_nonneg z) (by decide))

private lemma intervalTStarLevelN_replicate_two_mul_pow (N a : ℕ) {m n : ℕ} (hmn : m ≤ n + 1)
    (z : ℂ) (l : ℕ) :
    (intervalTStarLevelN N a m (n + 1) (List.replicate l 2) : ℂ) * z ^ (2 * l) =
      ∑ k ∈ Finset.range (l + 1),
        ((intervalTStarLevelN N a m n (List.replicate k 2) : ℂ) * z ^ (2 * k)) *
          (z ^ 2 / (N * (n + 1 : ℕ) + a : ℂ) ^ 2) ^ (l - k) := by
  rw [intervalTStarLevelN_replicate_two N a hmn l, Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hexp : 2 * k + 2 * (l - k) = 2 * l := by have := Finset.mem_range.mp hk; omega
  rw [div_pow, ← pow_mul, ← pow_mul, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_pow, ← hexp, pow_add, div_eq_mul_inv, div_eq_mul_inv]; push_cast; ring

private lemma summable_norm_and_hasSum_interval_replicate_two (N : ℕ) {a : ℕ} (ha1 : 1 ≤ a)
    (m n : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun l : ℕ =>
      ‖(intervalTStarLevelN N a m n (List.replicate l 2) : ℂ) * z ^ (2 * l)‖) ∧
    HasSum
      (fun l : ℕ => (intervalTStarLevelN N a m n (List.replicate l 2) : ℂ) * z ^ (2 * l))
      (∏ k ∈ Finset.Icc m n, (1 - z ^ 2 / (N * k + a : ℂ) ^ 2)⁻¹) := by
  have hlt_case : ∀ k : ℕ, k < m →
      Summable (fun l : ℕ =>
        ‖(intervalTStarLevelN N a m k (List.replicate l 2) : ℂ) * z ^ (2 * l)‖) ∧
      HasSum (fun l : ℕ => (intervalTStarLevelN N a m k (List.replicate l 2) : ℂ) * z ^ (2 * l))
        (∏ j ∈ Finset.Icc m k, (1 - z ^ 2 / (N * j + a : ℂ) ^ 2)⁻¹) := fun k hkm => by
    rw [Finset.Icc_eq_empty_of_lt hkm, Finset.prod_empty]
    refine ⟨(hasSum_ite_eq 0 (1 : ℝ)).summable.congr fun l => ?_,
      (hasSum_ite_eq 0 (1 : ℂ)).congr_fun fun l => ?_⟩ <;>
    · rcases eq_or_ne l 0 with rfl | hl
      · simp
      · have hne : List.replicate l 2 ≠ [] := by simp [hl]
        simp [hl, intervalTStarLevelN_of_lt_of_ne_nil N a hkm hne]
  induction n with
  | zero =>
    by_cases hm0 : m = 0
    · subst hm0; rw [Finset.Icc_self, Finset.prod_singleton]
      have h0 := norm_sq_div_levelN_sq_lt_one N ha1 0 hz
      have hterm : ∀ l : ℕ, (z ^ 2 / (N * (0 : ℕ) + a : ℂ) ^ 2) ^ l =
          (intervalTStarLevelN N a 0 0 (List.replicate l 2) : ℂ) * z ^ (2 * l) := fun l => by
        rw [intervalTStarLevelN_zero_left, finiteTStarLevelN_zero,
          show (List.replicate l 2).sum = 2 * l by simp [mul_comm], div_pow, ← pow_mul, ← pow_mul]
        push_cast; ring
      exact ⟨((summable_geometric_of_lt_one (norm_nonneg _) h0).congr fun l =>
          (norm_pow _ l).symm).congr fun l => by rw [hterm l],
        (hasSum_geometric_of_norm_lt_one h0).congr_fun fun l => (hterm l).symm⟩
    · exact hlt_case 0 (by omega)
  | succ n ih =>
    by_cases hlt : n + 1 < m
    · exact hlt_case (n + 1) hlt
    · have hle : m ≤ n + 1 := Nat.not_lt.mp hlt
      have hnorm := norm_sq_div_levelN_sq_lt_one N ha1 (n + 1) hz
      have hg : Summable (fun j : ℕ => ‖(z ^ 2 / (N * (n + 1 : ℕ) + a : ℂ) ^ 2) ^ j‖) :=
        (summable_geometric_of_lt_one (norm_nonneg _) hnorm).congr fun j => (norm_pow _ j).symm
      refine ⟨(summable_norm_sum_mul_range_of_summable_norm ih.1 hg).congr fun l => by
          rw [← intervalTStarLevelN_replicate_two_mul_pow N a hle z l], ?_⟩
      have hcauchy := hasSum_sum_range_mul_of_summable_norm ih.1 hg
      rw [ih.2.tsum_eq, (hasSum_geometric_of_norm_lt_one hnorm).tsum_eq,
        ← Finset.prod_Icc_succ_top hle (fun k : ℕ => (1 - z ^ 2 / (N * k + a : ℂ) ^ 2)⁻¹)]
        at hcauchy
      exact hcauchy.congr_fun fun l => intervalTStarLevelN_replicate_two_mul_pow N a hle z l

/-- Finite interval product generating identity eq. (3.2) (`main.tex:413`):
$$\sum_{l=0}^{\infty} {}_{n,m} t_{N,a}^\star(\{2\}^l)\,z^{2l}
  = \prod_{k=m}^{n} \left(1 - \frac{z^2}{(Nk+a)^2}\right)^{-1}.$$ -/
theorem hasSum_intervalTStarLevelN_replicate_two (N : ℕ) {a : ℕ} (ha1 : 1 ≤ a)
    (m n : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum
      (fun l : ℕ => (intervalTStarLevelN N a m n (List.replicate l 2) : ℂ) * z ^ (2 * l))
      (∏ k ∈ Finset.Icc m n, (1 - z ^ 2 / (N * k + a : ℂ) ^ 2)⁻¹) :=
  (summable_norm_and_hasSum_interval_replicate_two N ha1 m n hz).2

private lemma summable_sq_div_levelN_sq {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) (m : ℕ) (r : ℝ) :
    Summable (fun k : ℕ => r ^ 2 / (N * (k + m) + a : ℝ) ^ 2) := by
  have hp : Summable (fun k : ℕ => r ^ 2 * (1 / ((k + 1 : ℕ) : ℝ) ^ 2)) :=
    (((summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr one_lt_two)).mul_left
      (r ^ 2)).congr fun _ => by simp [one_div]
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) hp
  rw [div_eq_mul_inv, ← one_div]
  exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast nat_add_one_le_levelN ha1 haN k m) 2))
    (sq_nonneg r)

/-- Multipliability of $\prod_{k=0}^\infty \left(1 - \frac{z^2}{(N(k+m)+a)^2}\right)^{-1}$ for
$1 \le a \le N$ and $\|z\| < 1$. -/
theorem multipliable_one_sub_div_sq_levelN {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) (m : ℕ)
    {z : ℂ} (hz : ‖z‖ < 1) :
    Multipliable (fun k : ℕ => (1 - z ^ 2 / (N * (k + m) + a : ℂ) ^ 2)⁻¹) := by
  have hnorm_sum : Summable (fun k : ℕ => ‖z ^ 2 / (N * (k + m) + a : ℂ) ^ 2‖) :=
    (summable_sq_div_levelN_sq ha1 haN m ‖z‖).congr fun k => by
      rw [show (N * (k + m) + a : ℂ) = ((N * ((k + m : ℕ) : ℝ) + a : ℝ) : ℂ) by push_cast; rfl,
        show (N * (k + m) + a : ℝ) = (N * ((k + m : ℕ) : ℝ) + a : ℝ) by push_cast; rfl,
        norm_div, norm_pow, norm_pow, Complex.norm_of_nonneg (levelN_pos N ha1 (k + m)).le]
  refine ((multipliable_one_sub_of_summable hnorm_sum).hasProd.inv₀ ?_).multipliable
  rw [show (fun k : ℕ => 1 - z ^ 2 / (N * (k + m) + a : ℂ) ^ 2) =
      fun k : ℕ => 1 + (-(z ^ 2 / (N * (k + m) + a : ℂ) ^ 2)) by ext k; ring]
  refine tprod_one_add_ne_zero_of_summable (fun k h0 => ?_)
    (hnorm_sum.congr fun k => (norm_neg _).symm)
  have hn : ‖z ^ 2 / (N * (k + m) + a : ℂ) ^ 2‖ = 1 := by
    rw [show z ^ 2 / (N * (k + m) + a : ℂ) ^ 2 = 1 by linear_combination -h0, norm_one]
  have hlt := norm_sq_div_levelN_sq_lt_one N ha1 (k + m) hz
  rw [show (N * (k + m) + a : ℂ) = (N * ((k + m : ℕ) : ℂ) + a : ℂ) by push_cast; rfl] at hn
  linarith

/-- Infinite tail product generating identity for level-$N$ blocks of twos (`main.tex:420-426`):
$$\sum_{l=0}^{\infty} {}_{\infty,m} t_{N,a}^\star(\{2\}^l)\,z^{2l}
  = \prod_{k=0}^{\infty} \left(1 - \frac{z^2}{(N(k+m)+a)^2}\right)^{-1}.$$ -/
theorem hasSum_tailTStarLevelN_replicate_two {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) (m : ℕ)
    {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum
      (fun l : ℕ => (tailTStarLevelN N a m (List.replicate l 2) : ℂ) * z ^ (2 * l))
      (∏' k : ℕ, (1 - z ^ 2 / (N * (k + m) + a : ℂ) ^ 2)⁻¹) := by
  have hprod_tendsto : ∀ w : ℂ, ‖w‖ < 1 →
      Tendsto (fun n : ℕ => ∏ k ∈ Icc m n, (1 - w ^ 2 / (N * k + a : ℂ) ^ 2)⁻¹) atTop
        (𝓝 (∏' k : ℕ, (1 - w ^ 2 / (N * (k + m) + a : ℂ) ^ 2)⁻¹)) := fun w hw => by
    have hidx : Tendsto (fun n : ℕ => n + 1 - m) atTop atTop :=
      tendsto_atTop.mpr fun M => eventually_atTop.mpr ⟨M + m, fun n hn => by omega⟩
    refine (((multipliable_one_sub_div_sq_levelN ha1 haN m hw).hasProd.tendsto_prod_nat).comp
      hidx).congr' ?_
    filter_upwards [eventually_ge_atTop m] with n hn
    dsimp only [Function.comp_apply]
    rw [← Ico_add_one_right_eq_Icc, prod_Ico_eq_prod_range]
    exact prod_congr rfl fun _ _ => by push_cast; ring
  let bound : ℕ → ℝ := fun l => tailTStarLevelN N a m (List.replicate l 2) * ‖z‖ ^ (2 * l)
  have hcast_prod : ∀ n : ℕ,
      (∏ k ∈ Icc m n, (1 - (‖z‖ : ℂ) ^ 2 / (N * k + a : ℂ) ^ 2)⁻¹) =
        ((∏ k ∈ Icc m n, (1 - ‖z‖ ^ 2 / (N * k + a : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := fun _ => by
    push_cast; rfl
  have hbound_sum : Summable bound := by
    have hw_lt : ‖(‖z‖ : ℂ)‖ < 1 := by simpa using hz
    have hreal_lim : Tendsto
        (fun n : ℕ => ∏ k ∈ Icc m n, (1 - ‖z‖ ^ 2 / (N * k + a : ℝ) ^ 2)⁻¹) atTop
        (𝓝 (Complex.re (∏' k : ℕ, (1 - (‖z‖ : ℂ) ^ 2 / (N * (k + m) + a : ℂ) ^ 2)⁻¹))) :=
      ((Complex.continuous_re.tendsto _).comp (hprod_tendsto (‖z‖ : ℂ) hw_lt)).congr fun n => by
        dsimp only [Function.comp_apply]; rw [hcast_prod n, Complex.ofReal_re]
    refine summable_of_sum_range_le
      (fun l => mul_nonneg (tailTStarLevelN_nonneg N a m _) (by positivity))
      (c := Complex.re (∏' k : ℕ, (1 - (‖z‖ : ℂ) ^ 2 / (N * (k + m) + a : ℂ) ^ 2)⁻¹)) fun M => ?_
    have hpt : Tendsto (fun n : ℕ => ∑ l ∈ range M,
          intervalTStarLevelN N a m n (List.replicate l 2) * ‖z‖ ^ (2 * l))
        atTop (𝓝 (∑ l ∈ range M, bound l)) :=
      tendsto_finsetSum _ fun l _ => (tendsto_intervalTStarLevelN ha1 haN m
        (one_le_mem_replicate_two l) (two_le_head_replicate_two l)).mul_const _
    refine le_of_tendsto_of_tendsto hpt hreal_lim (Eventually.of_forall fun n => ?_)
    dsimp only
    have hhs : HasSum
        (fun l : ℕ => intervalTStarLevelN N a m n (List.replicate l 2) * ‖z‖ ^ (2 * l))
        (∏ k ∈ Icc m n, (1 - ‖z‖ ^ 2 / (N * k + a : ℝ) ^ 2)⁻¹) := by
      have hc := Complex.hasSum_re (hasSum_intervalTStarLevelN_replicate_two N ha1 m n hw_lt)
      rw [hcast_prod n, Complex.ofReal_re] at hc
      exact hc.congr_fun fun l => by
        rw [show ((intervalTStarLevelN N a m n (List.replicate l 2) : ℂ) * (‖z‖ : ℂ) ^ (2 * l)) =
            ((intervalTStarLevelN N a m n (List.replicate l 2) * ‖z‖ ^ (2 * l) : ℝ) : ℂ) by
          push_cast; rfl, Complex.ofReal_re]
    rw [← hhs.tsum_eq]
    exact hhs.summable.sum_le_tsum (range M) fun _ _ =>
      mul_nonneg (intervalTStarLevelN_nonneg N a m n _) (by positivity)
  have htannery : Tendsto
      (fun n : ℕ => ∑' l : ℕ, (intervalTStarLevelN N a m n (List.replicate l 2) : ℂ) * z ^ (2 * l))
      atTop (𝓝 (∑' l : ℕ, (tailTStarLevelN N a m (List.replicate l 2) : ℂ) * z ^ (2 * l))) :=
    tendsto_tsum_of_dominated_convergence hbound_sum
      (fun l => ((Complex.continuous_ofReal.tendsto _).comp (tendsto_intervalTStarLevelN ha1 haN m
        (one_le_mem_replicate_two l) (two_le_head_replicate_two l))).mul_const _)
      (Eventually.of_forall fun n l => by
        rw [norm_mul, Complex.norm_of_nonneg (intervalTStarLevelN_nonneg N a m n _), norm_pow]
        exact mul_le_mul_of_nonneg_right (intervalTStarLevelN_le_tailTStarLevelN ha1 haN m
          (one_le_mem_replicate_two l) (two_le_head_replicate_two l) n) (by positivity))
  have htsum_eq := tendsto_nhds_unique
    (htannery.congr fun n => (hasSum_intervalTStarLevelN_replicate_two N ha1 m n hz).tsum_eq)
    (hprod_tendsto z hz)
  exact htsum_eq ▸ (hbound_sum.of_norm_bounded fun l => by
    rw [norm_mul, Complex.norm_of_nonneg (tailTStarLevelN_nonneg N a m _), norm_pow]).hasSum

private lemma real_one_sub_div_sq_pos {r u : ℝ} (hr : 1 ≤ r) (hu0 : 0 ≤ u) (hu1 : u < 1) :
    0 < 1 - u ^ 2 / r ^ 2 :=
  sub_pos.mpr ((div_lt_one (by positivity)).mpr
    (pow_lt_pow_left₀ (lt_of_lt_of_le hu1 hr) hu0 (by decide)))

private lemma multipliable_inv_one_sub_div_sq_levelN_real {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N)
    (m : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    Multipliable (fun k : ℕ => (1 - u ^ 2 / (N * (k + m) + a : ℝ) ^ 2)⁻¹) := by
  have hns : Summable (fun k : ℕ => ‖u ^ 2 / (N * (k + m) + a : ℝ) ^ 2‖) :=
    (summable_sq_div_levelN_sq ha1 haN m u).congr fun _ =>
      (Real.norm_of_nonneg (by positivity)).symm
  refine ((multipliable_one_sub_of_summable hns).hasProd.inv₀ ?_).multipliable
  rw [show (fun k : ℕ => 1 - u ^ 2 / (N * (k + m) + a : ℝ) ^ 2) =
      fun k : ℕ => 1 + (-(u ^ 2 / (N * (k + m) + a : ℝ) ^ 2)) by ext k; ring]
  refine tprod_one_add_ne_zero_of_summable (fun k => ?_) (hns.congr fun _ => (norm_neg _).symm)
  have hpos := real_one_sub_div_sq_pos (one_le_levelN N ha1 (k + m)) hu0 hu1
  rw [show (N * (k + m) + a : ℝ) = (N * ((k + m : ℕ) : ℝ) + a : ℝ) by push_cast; rfl]; linarith

/-- Real Euler sine upper bound for the level-$N$ inverse tail product (`main.tex:447`):
$$\prod_{k=0}^\infty \left(1 - \frac{u^2}{(N(k+m)+a)^2}\right)^{-1}
  \le \frac{\pi u}{\sin(\pi u)}.$$ -/
theorem tprod_inv_one_sub_div_sq_levelN_le_real {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) (m : ℕ)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    ∏' k : ℕ, (1 - u ^ 2 / (N * (k + m) + a : ℝ) ^ 2)⁻¹ ≤
      Real.pi * u / Real.sin (Real.pi * u) := by
  rw [← MultipleZeta.tprod_inv_one_sub_div_sq_real hu0 hu1]
  have hmL := multipliable_inv_one_sub_div_sq_levelN_real ha1 haN m hu0.le hu1
  have hmR : Multipliable (fun k : ℕ => (1 - u ^ 2 / ((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
    simpa using multipliable_inv_one_sub_div_sq_levelN_real (N := 1) (a := 1) le_rfl le_rfl 0
      hu0.le hu1
  refine le_of_tendsto_of_tendsto hmL.hasProd.tendsto_prod_nat hmR.hasProd.tendsto_prod_nat
    (Eventually.of_forall fun _ => prod_le_prod₀ (fun k _ => ?_) (fun k _ => ?_))
  · rw [show (N * (k + m) + a : ℝ) = (N * ((k + m : ℕ) : ℝ) + a : ℝ) by push_cast; rfl]
    exact inv_nonneg.mpr (real_one_sub_div_sq_pos (one_le_levelN N ha1 (k + m)) hu0.le hu1).le
  · have hposR : 0 < 1 - u ^ 2 / ((k + 1 : ℕ) : ℝ) ^ 2 :=
      real_one_sub_div_sq_pos (by exact_mod_cast Nat.succ_pos k) hu0.le hu1
    have hdiv : u ^ 2 / (N * (k + m) + a : ℝ) ^ 2 ≤ u ^ 2 / ((k + 1 : ℕ) : ℝ) ^ 2 :=
      div_le_div_of_nonneg_left (sq_nonneg u) (by positivity)
        (pow_le_pow_left₀ (by positivity) (by exact_mod_cast nat_add_one_le_levelN ha1 haN k m) 2)
    exact inv_anti₀ hposR (by linarith)

private lemma norm_finProd_inv_one_sub_div_sq_le {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N)
    (m n : ℕ) {z : ℂ} {u : ℝ} (hzu : ‖z‖ ≤ u) (hu0 : 0 < u) (hu1 : u < 1) :
    ‖∏ k ∈ Icc m n, (1 - z ^ 2 / (N * k + a : ℂ) ^ 2)⁻¹‖ ≤
      Real.pi * u / Real.sin (Real.pi * u) := by
  have h1 : ‖∏ k ∈ Icc m n, (1 - z ^ 2 / (N * k + a : ℂ) ^ 2)⁻¹‖ ≤
      ∏ k ∈ Icc m n, (1 - u ^ 2 / (N * k + a : ℝ) ^ 2)⁻¹ := by
    rw [norm_prod]; refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k _ => ?_
    have hpos := real_one_sub_div_sq_pos (one_le_levelN N ha1 k) hu0.le hu1
    rw [show (N * k + a : ℂ) = ((N * k + a : ℝ) : ℂ) by push_cast; rfl, norm_inv]
    refine inv_anti₀ hpos ?_
    have h2 := norm_sub_norm_le (1 : ℂ) (z ^ 2 / ((N * k + a : ℝ) : ℂ) ^ 2)
    rw [norm_one, norm_div, norm_pow, norm_pow,
      Complex.norm_of_nonneg (levelN_pos N ha1 k).le] at h2
    have := div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg z) hzu 2)
      (sq_nonneg (N * k + a : ℝ))
    linarith
  have hmR := multipliable_inv_one_sub_div_sq_levelN_real ha1 haN m hu0.le hu1
  have hge1 : ∀ k : ℕ, 1 ≤ (1 - u ^ 2 / (N * (k + m) + a : ℝ) ^ 2)⁻¹ := fun k => by
    rw [show (N * (k + m) + a : ℝ) = (N * ((k + m : ℕ) : ℝ) + a : ℝ) by push_cast; rfl]
    have hpos := real_one_sub_div_sq_pos (one_le_levelN N ha1 (k + m)) hu0.le hu1
    have : 0 ≤ u ^ 2 / (N * ((k + m : ℕ) : ℝ) + a : ℝ) ^ 2 := by positivity
    exact (one_le_inv₀ hpos).mpr (by linarith)
  have hmono : Monotone (fun M : ℕ =>
      ∏ k ∈ range M, (1 - u ^ 2 / (N * (k + m) + a : ℝ) ^ 2)⁻¹) :=
    monotone_nat_of_le_succ fun M => by
      rw [prod_range_succ]
      exact le_mul_of_one_le_right (prod_nonneg fun k _ => le_trans zero_le_one (hge1 k)) (hge1 M)
  have h2 : ∏ k ∈ Icc m n, (1 - u ^ 2 / (N * k + a : ℝ) ^ 2)⁻¹ ≤
      ∏' k : ℕ, (1 - u ^ 2 / (N * (k + m) + a : ℝ) ^ 2)⁻¹ := by
    by_cases hmn : m ≤ n
    · rw [show ∏ k ∈ Icc m n, (1 - u ^ 2 / (N * k + a : ℝ) ^ 2)⁻¹ =
          ∏ k ∈ range (n + 1 - m), (1 - u ^ 2 / (N * (k + m) + a : ℝ) ^ 2)⁻¹ by
        rw [← Ico_add_one_right_eq_Icc, prod_Ico_eq_prod_range]
        exact prod_congr rfl fun _ _ => by push_cast; ring]
      exact hmono.ge_of_tendsto hmR.hasProd.tendsto_prod_nat (n + 1 - m)
    · rw [Icc_eq_empty_of_lt (Nat.lt_of_not_ge hmn), prod_empty]
      simpa using hmono.ge_of_tendsto hmR.hasProd.tendsto_prod_nat 0
  exact (h1.trans h2).trans (tprod_inv_one_sub_div_sq_levelN_le_real ha1 haN m hu0 hu1)

private lemma norm_tprod_inv_one_sub_div_sq_le {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N)
    (m : ℕ) {z : ℂ} {u : ℝ} (hzu : ‖z‖ ≤ u) (hu0 : 0 < u) (hu1 : u < 1) :
    ‖∏' k : ℕ, (1 - z ^ 2 / (N * (k + m) + a : ℂ) ^ 2)⁻¹‖ ≤
      Real.pi * u / Real.sin (Real.pi * u) := by
  have hm := multipliable_one_sub_div_sq_levelN ha1 haN m (lt_of_le_of_lt hzu hu1)
  refine le_of_tendsto hm.hasProd.tendsto_prod_nat.norm (Eventually.of_forall fun M => ?_)
  by_cases hM : M = 0
  · subst hM; simp only [range_zero, prod_empty, norm_one]
    have hpos := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hu0) (by nlinarith [Real.pi_pos])
    rw [le_div_iff₀ hpos, one_mul]; exact Real.sin_le (mul_nonneg Real.pi_pos.le hu0.le)
  · rw [show ∏ k ∈ range M, (1 - z ^ 2 / (N * (k + m) + a : ℂ) ^ 2)⁻¹ =
        ∏ k ∈ Icc m (m + M - 1), (1 - z ^ 2 / (N * k + a : ℂ) ^ 2)⁻¹ by
      rw [← Ico_add_one_right_eq_Icc, prod_Ico_eq_prod_range, show m + M - 1 + 1 - m = M by omega]
      exact prod_congr rfl fun _ _ => by push_cast; ring]
    exact norm_finProd_inv_one_sub_div_sq_le ha1 haN m (m + M - 1) hzu hu0 hu1

/-- Uniform tail product estimate (`main.tex:465`): for $1 \le a \le N$, $n \ge 1$, and
$\|z\| < 1$,
$$\left\|\prod_{k=0}^\infty \left(1 - \frac{z^2}{(N(k+n+1)+a)^2}\right)^{-1} - 1\right\|
  \le \frac{1}{n}.$$ -/
theorem norm_tprod_inv_one_sub_div_sq_levelN_sub_one_le {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N)
    {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖(∏' k : ℕ, (1 - z ^ 2 / (N * (k + (n + 1)) + a : ℂ) ^ 2)⁻¹) - 1‖ ≤ 1 / (n : ℝ) := by
  have hsub : HasSum (fun l : ℕ =>
        (tailTStarLevelN N a (n + 1) (List.replicate (l + 1) 2) : ℂ) * z ^ (2 * (l + 1)))
      ((∏' k : ℕ, (1 - z ^ 2 / (N * (k + (n + 1)) + a : ℂ) ^ 2)⁻¹) - 1) := by
    simpa [Finset.sum_range_one, tailTStarLevelN_nil] using
      (hasSum_nat_add_iff' 1).mpr (hasSum_tailTStarLevelN_replicate_two ha1 haN (n + 1) hz)
  set r : ℝ := 1 / ((n + 1 : ℕ) : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hr1 : r < 1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast (by omega : 1 < n + 1))
  have hgeom : HasSum (fun l : ℕ => r ^ (l + 1)) (1 / (n : ℝ)) := by
    have hg := (hasSum_geometric_of_lt_one (by positivity) hr1).mul_left r
    rw [show r * (1 - r)⁻¹ = 1 / (n : ℝ) by
      dsimp only [r]; push_cast; have h1 := hn_pos.ne'; have h2 : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [h1, h2]; ring] at hg
    exact hg.congr_fun fun l => by rw [pow_succ']
  have hbound : ∀ l : ℕ,
      ‖(tailTStarLevelN N a (n + 1) (List.replicate (l + 1) 2) : ℂ) * z ^ (2 * (l + 1))‖ ≤
        r ^ (l + 1) := fun l => by
    rw [norm_mul, Complex.norm_of_nonneg (tailTStarLevelN_nonneg N a (n + 1) _), norm_pow]
    have hcomp : tailTStarLevelN N a (n + 1) (List.replicate (l + 1) 2) ≤
        MultipleZeta.unsignedZetaStarFrom (n + 2) (List.replicate (l + 1) 2) := by
      rw [MultipleZeta.unsignedZetaStarFrom_def]
      exact (summable_tailTStarLevelN_term ha1 haN (n + 1)
        (one_le_mem_replicate_two _) (two_le_head_replicate_two _)).tsum_le_tsum (fun k =>
          prod_le_prod₀ (fun _ _ => by positivity) fun i _ =>
            one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) (by
              have : 1 ≤ N := le_trans ha1 haN
              exact_mod_cast (by nlinarith : k.1 i + (n + 2) ≤ N * (k.1 i + (n + 1)) + a))
              (List.replicate (l + 1) 2)[i]))
        (MultipleZeta.summable_unsignedZetaStarFrom (by omega)
          (one_le_mem_replicate_two _) (two_le_head_replicate_two _))
    have hlt := MultipleZeta.unsignedZetaStarFrom_succ_replicate_two_lt
      (n := n + 1) (l := l + 1) (by omega) (Nat.succ_pos l)
    rw [← one_div_pow] at hlt
    exact (mul_le_of_le_one_right (tailTStarLevelN_nonneg N a (n + 1) _)
      (pow_le_one₀ (norm_nonneg z) hz.le)).trans (hcomp.trans hlt.le)
  rw [← hsub.tsum_eq, ← hgeom.tsum_eq]
  have hns := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound hgeom.summable
  exact (norm_tsum_le_tsum_norm hns).trans (hns.tsum_le_tsum hbound hgeom.summable)

/-! ### Part A.3: Lemma 3.1 (Uniform and Pointwise Convergence of $D_n \to D$) -/

private lemma intervalTStarLevelN_append_cons (N a m : ℕ) (s₁ : List ℕ) (c₀ : ℕ) (s₂ : List ℕ) :
    ∀ n : ℕ, intervalTStarLevelN N a m n (s₁ ++ c₀ :: s₂) =
      ∑ k ∈ Icc m n,
        intervalTStarLevelN N a k n s₁ * (1 / ((N * k + a : ℝ) ^ c₀)) *
          intervalTStarLevelN N a m k s₂ := by
  induction s₁ with
  | nil =>
    intro n; simp only [List.nil_append, intervalTStarLevelN_nil, one_mul]
    induction n with
    | zero =>
      by_cases hm : m = 0
      · subst hm; simp [intervalTStarLevelN_zero_left, finiteTStarLevelN_zero, pow_add]; ring
      · rw [intervalTStarLevelN_of_lt_of_ne_nil N a (by omega) (List.cons_ne_nil _ _),
          Icc_eq_empty_of_lt (by omega), sum_empty]
    | succ n ih =>
      by_cases hmn : m ≤ n + 1
      · rw [intervalTStarLevelN_cons N a hmn, ih, sum_Icc_succ_top hmn]; push_cast; rfl
      · rw [intervalTStarLevelN_of_lt_of_ne_nil N a (by omega) (List.cons_ne_nil _ _),
          Icc_eq_empty_of_lt (by omega), sum_empty]
  | cons r s₁ ih₁ =>
    intro n; induction n with
    | zero =>
      by_cases hm : m = 0
      · subst hm; simp only [Icc_self, sum_singleton, intervalTStarLevelN_zero_left,
          finiteTStarLevelN_zero, List.cons_append, List.sum_cons, List.sum_append,
          Nat.cast_zero, mul_zero, zero_add, pow_add]; ring
      · rw [List.cons_append,
          intervalTStarLevelN_of_lt_of_ne_nil N a (by omega) (List.cons_ne_nil _ _),
          Icc_eq_empty_of_lt (by omega), sum_empty]
    | succ n ihn =>
      by_cases hmn : m ≤ n + 1
      · rw [List.cons_append] at ihn ⊢
        rw [intervalTStarLevelN_cons N a hmn, ihn, ih₁ (n + 1), mul_sum,
          sum_Icc_succ_top hmn, sum_Icc_succ_top hmn, ← add_assoc, ← sum_add_distrib]
        congr 1
        · exact sum_congr rfl fun k hk => by
            rw [intervalTStarLevelN_cons N a (le_trans (mem_Icc.mp hk).2 (Nat.le_succ n))]; ring
        · have h0 := intervalTStarLevelN_cons N a (m := n + 1) (n := n) le_rfl r s₁
          rw [intervalTStarLevelN_of_lt_of_ne_nil N a (Nat.lt_succ_self n) (List.cons_ne_nil _ _),
            zero_add] at h0; rw [h0]; ring
      · rw [List.cons_append,
          intervalTStarLevelN_of_lt_of_ne_nil N a (by omega) (List.cons_ne_nil _ _),
          Icc_eq_empty_of_lt (by omega), sum_empty]

private noncomputable def finiteProdSum (N a m n : ℕ) :
    {d : ℕ} → (Fin d → ℕ) → (Fin (d + 1) → ℂ) → ℂ
  | 0, _, z => ∏ j ∈ Icc m n, (1 - (z 0) ^ 2 / (N * j + a : ℂ) ^ 2)⁻¹
  | _ + 1, c, z => ∑ k ∈ Icc m n, (∏ j ∈ Icc k n, (1 - (z 0) ^ 2 / (N * j + a : ℂ) ^ 2)⁻¹) *
      (1 / ((N * k + a : ℂ) ^ c 0)) * finiteProdSum N a m k (fun i => c i.succ) (fun i => z i.succ)

private lemma hasSum_and_summable_norm_intervalGenFun (N : ℕ) {a : ℕ} (ha1 : 1 ≤ a) :
    ∀ {d : ℕ} (m n : ℕ) (c : Fin d → ℕ) (z : Fin (d + 1) → ℂ), (∀ j, ‖z j‖ < 1) →
      Summable (fun b : Fin (d + 1) → ℕ =>
        ‖(intervalTStarLevelN N a m n (twoBlockList c b) : ℂ) *
          ∏ i : Fin (d + 1), (z i) ^ (2 * b i)‖) ∧
      HasSum (fun b : Fin (d + 1) → ℕ =>
        (intervalTStarLevelN N a m n (twoBlockList c b) : ℂ) *
          ∏ i : Fin (d + 1), (z i) ^ (2 * b i)) (finiteProdSum N a m n c z)
  | 0, m, n, c, z, hz => by
    let e : (Fin 1 → ℕ) ≃ ℕ := Equiv.funUnique (Fin 1) ℕ
    have h := summable_norm_and_hasSum_interval_replicate_two N ha1 m n (hz 0)
    refine ⟨((e.summable_iff (f := fun l : ℕ =>
        ‖(intervalTStarLevelN N a m n (List.replicate l 2) : ℂ) * (z 0) ^ (2 * l)‖)).mpr h.1).congr
        fun _ => by simp [e], ?_⟩
    exact ((e.hasSum_iff (f := fun l : ℕ =>
      (intervalTStarLevelN N a m n (List.replicate l 2) : ℂ) * (z 0) ^ (2 * l))).mpr h.2).congr_fun
      fun _ => by simp [e]
  | d + 1, m, n, c, z, hz => by
    let c' : Fin d → ℕ := fun i => c i.succ
    let z' : Fin (d + 1) → ℂ := fun i => z i.succ
    let e : (Fin (d + 2) → ℕ) ≃ ℕ × (Fin (d + 1) → ℕ) :=
      (Fin.consEquiv (fun _ : Fin (d + 2) => ℕ)).symm
    let term : ℕ → ℕ × (Fin (d + 1) → ℕ) → ℂ := fun k p =>
      ((intervalTStarLevelN N a k n (List.replicate p.1 2) : ℂ) * (z 0) ^ (2 * p.1)) *
        ((1 / ((N * k + a : ℂ) ^ c 0)) *
          ((intervalTStarLevelN N a m k (twoBlockList c' p.2) : ℂ) *
            ∏ i : Fin (d + 1), (z' i) ^ (2 * p.2 i)))
    have hsplit : ∀ b : Fin (d + 2) → ℕ,
        (intervalTStarLevelN N a m n (twoBlockList c b) : ℂ) *
            ∏ i : Fin (d + 2), (z i) ^ (2 * b i) = ∑ k ∈ Icc m n, term k (e b) := fun b => by
      rw [twoBlockList_succ, intervalTStarLevelN_append_cons, Complex.ofReal_sum, sum_mul]
      refine sum_congr rfl fun k _ => ?_
      rw [Fin.prod_univ_succ]; simp only [term, e, Fin.consEquiv_symm_apply, c', z']
      rw [show Fin.tail b = fun i => b i.succ from rfl]; push_cast; ring
    have hterm_norm : ∀ k ∈ Icc m n, Summable (fun p => ‖term k p‖) := fun k _ => by
      have hf := (summable_norm_and_hasSum_interval_replicate_two N ha1 k n (hz 0)).1
      have hg := (hasSum_and_summable_norm_intervalGenFun N ha1 m k c' z' (fun j => hz j.succ)).1
      exact (summable_mul_of_summable_norm hf
        ((hg.mul_left ‖(1 / ((N * k + a : ℂ) ^ c 0))‖).congr fun _ => (norm_mul _ _).symm)).norm
    have hterm_hs : ∀ k ∈ Icc m n, HasSum (term k)
        ((∏ j ∈ Icc k n, (1 - (z 0) ^ 2 / (N * j + a : ℂ) ^ 2)⁻¹) *
          ((1 / ((N * k + a : ℂ) ^ c 0)) * finiteProdSum N a m k c' z')) := fun k hk =>
      (summable_norm_and_hasSum_interval_replicate_two N ha1 k n (hz 0)).2.mul
        ((hasSum_and_summable_norm_intervalGenFun N ha1 m k c' z'
          (fun j => hz j.succ)).2.mul_left _) (hterm_norm k hk).of_norm
    refine ⟨Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun b => by rw [hsplit b]; exact norm_sum_le _ _)
        ((e.summable_iff).mpr (summable_sum hterm_norm)), ?_⟩
    rw [show finiteProdSum N a m n c z = ∑ k ∈ Icc m n,
        (∏ j ∈ Icc k n, (1 - (z 0) ^ 2 / (N * j + a : ℂ) ^ 2)⁻¹) *
          ((1 / ((N * k + a : ℂ) ^ c 0)) * finiteProdSum N a m k c' z') by
      simp only [finiteProdSum, c', z']; exact sum_congr rfl fun _ _ => by ring]
    exact ((e.hasSum_iff).mpr (hasSum_sum hterm_hs)).congr_fun hsplit

private lemma finiteGenFun_eq_finiteProdSum (N : ℕ) {a : ℕ} (ha1 : 1 ≤ a) (n : ℕ) {d : ℕ}
    (c : Fin d → ℕ) {z : Fin (d + 1) → ℂ} (hz : ∀ j, ‖z j‖ < 1) :
    finiteGenFun N a n c z = finiteProdSum N a 0 n c z := by
  rw [← (hasSum_and_summable_norm_intervalGenFun N ha1 0 n c z hz).2.tsum_eq]
  exact tsum_congr fun _ => by rw [intervalTStarLevelN_zero_left]

private lemma norm_finiteProdSum_le {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) :
    ∀ {d : ℕ} (m n : ℕ) (c : Fin d → ℕ) (z : Fin (d + 1) → ℂ) (u : Fin (d + 1) → ℝ),
      (∀ j, ‖z j‖ ≤ u j) → (∀ j, 0 < u j) → (∀ j, u j < 1) →
      ‖finiteProdSum N a m n c z‖ ≤
        (∏ j : Fin (d + 1), Real.pi * u j / Real.sin (Real.pi * u j)) *
          intervalTStarLevelN N a m n (List.ofFn c)
  | 0, m, n, c, z, u, hzu, hu0, hu1 => by
    simp only [finiteProdSum, List.ofFn_zero, intervalTStarLevelN_nil, mul_one,
      Fin.prod_univ_succ, Fin.prod_univ_zero]
    exact norm_finProd_inv_one_sub_div_sq_le ha1 haN m n (hzu 0) (hu0 0) (hu1 0)
  | d + 1, m, n, c, z, u, hzu, hu0, hu1 => by
    simp only [finiteProdSum]
    have hstep : ∀ k ∈ Icc m n,
        ‖(∏ j ∈ Icc k n, (1 - (z 0) ^ 2 / (N * j + a : ℂ) ^ 2)⁻¹) *
            (1 / ((N * k + a : ℂ) ^ c 0)) *
            finiteProdSum N a m k (fun i => c i.succ) (fun i => z i.succ)‖ ≤
          (∏ j : Fin (d + 2), Real.pi * u j / Real.sin (Real.pi * u j)) *
            ((1 / ((N * k + a : ℝ) ^ c 0)) *
              intervalTStarLevelN N a m k (List.ofFn fun i => c i.succ)) := fun k _ => by
      rw [norm_mul, norm_mul]
      have h1 := norm_finProd_inv_one_sub_div_sq_le ha1 haN k n (hzu 0) (hu0 0) (hu1 0)
      have h2 : ‖(1 : ℂ) / ((N * k + a : ℂ) ^ c 0)‖ = 1 / ((N * k + a : ℝ) ^ c 0) := by
        rw [show (N * k + a : ℂ) = ((N * k + a : ℝ) : ℂ) by push_cast; rfl,
          norm_div, norm_one, norm_pow, Complex.norm_of_nonneg (levelN_pos N ha1 k).le]
      have h3 := norm_finiteProdSum_le ha1 haN m k (fun i => c i.succ) (fun i => z i.succ)
        (fun i => u i.succ) (fun j => hzu j.succ) (fun j => hu0 j.succ) (fun j => hu1 j.succ)
      rw [h2]
      refine (mul_le_mul (mul_le_mul_of_nonneg_right h1 (by positivity)) h3 (norm_nonneg _)
        (mul_nonneg (le_trans (norm_nonneg _) h1) (by positivity))).trans (le_of_eq ?_)
      rw [Fin.prod_univ_succ (f := fun j : Fin (d + 2) =>
        Real.pi * u j / Real.sin (Real.pi * u j))]; ring
    refine (norm_sum_le _ _).trans ((sum_le_sum hstep).trans (le_of_eq ?_))
    rw [← mul_sum, List.ofFn_succ]
    have hsp := intervalTStarLevelN_append_cons N a m [] (c 0) (List.ofFn fun i => c i.succ) n
    simp only [List.nil_append, intervalTStarLevelN_nil, one_mul] at hsp; rw [hsp]

private lemma twoBlockList_mem_pos {d : ℕ} {c : Fin d → ℕ} (hc : ∀ i, 1 ≤ c i)
    (b : Fin (d + 1) → ℕ) : ∀ r ∈ twoBlockList c b, 1 ≤ r := by
  induction d with
  | zero => exact one_le_mem_replicate_two (b 0)
  | succ d ih =>
    intro r hr; rw [twoBlockList_succ] at hr; simp only [List.mem_append, List.mem_cons] at hr
    rcases hr with hrep | rfl | hrest
    · exact one_le_mem_replicate_two (b 0) r hrep
    · exact hc 0
    · exact ih (fun i => hc i.succ) (fun i => b i.succ) r hrest

private lemma twoBlockList_head_ge_two {d : ℕ} {c : Fin d → ℕ}
    (hc0 : ∀ h : 0 < d, 2 ≤ c ⟨0, h⟩) (b : Fin (d + 1) → ℕ)
    (hne : twoBlockList c b ≠ []) : 2 ≤ (twoBlockList c b).head hne := by
  cases d with
  | zero => exact two_le_head_replicate_two (b 0) hne
  | succ d =>
    cases hb0 : b 0 with
    | zero =>
      simp only [show twoBlockList c b = c 0 :: twoBlockList (fun i => c i.succ) (fun i => b i.succ)
        by rw [twoBlockList_succ, hb0]; rfl, List.head_cons]; exact hc0 (Nat.succ_pos d)
    | succ k =>
      simp [show twoBlockList c b = 2 :: (List.replicate k 2 ++
        c 0 :: twoBlockList (fun i => c i.succ) (fun i => b i.succ)) by
          rw [twoBlockList_succ, hb0, List.replicate_succ, List.cons_append]]

private lemma tprod_inv_split_at {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N)
    {k n : ℕ} (hkn : k ≤ n) {z : ℂ} (hz : ‖z‖ < 1) :
    (∏' j : ℕ, (1 - z ^ 2 / (N * (j + k) + a : ℂ) ^ 2)⁻¹) =
      (∏ j ∈ Icc k n, (1 - z ^ 2 / (N * j + a : ℂ) ^ 2)⁻¹) *
        (∏' j : ℕ, (1 - z ^ 2 / (N * (j + (n + 1)) + a : ℂ) ^ 2)⁻¹) := by
  have hm1 := (multipliable_one_sub_div_sq_levelN ha1 haN k hz).hasProd.tendsto_prod_nat
  have hm2 := (multipliable_one_sub_div_sq_levelN ha1 haN (n + 1) hz).hasProd.tendsto_prod_nat
  have hcn : ((n + 1 : ℕ) : ℂ) = (n : ℂ) + 1 := by push_cast; rfl
  simp_rw [hcn] at hm2
  refine tendsto_nhds_unique (hm1.comp (tendsto_add_atTop_nat (n + 1 - k)))
    ((hm2.const_mul (∏ j ∈ Icc k n, (1 - z ^ 2 / (N * j + a : ℂ) ^ 2)⁻¹)).congr fun M => ?_)
  dsimp only [Function.comp_apply]; rw [add_comm M (n + 1 - k), prod_range_add]; congr 1
  · rw [← Ico_add_one_right_eq_Icc, prod_Ico_eq_prod_range]
    exact prod_congr rfl fun _ _ => by push_cast; ring
  · refine prod_congr rfl fun j _ => ?_
    have hcast : (((n + 1 - k) + j : ℕ) : ℂ) + (k : ℂ) = (j : ℂ) + ((n + 1 : ℕ) : ℂ) := by
      exact_mod_cast (by omega : (n + 1 - k) + j + k = j + (n + 1))
    rw [hcast, hcn]

private lemma lemma_3_1_uniform_succ {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) {d : ℕ}
    (c : Fin (d + 1) → ℕ) (hc : ∀ i, 1 ≤ c i) (hc0 : 3 ≤ c 0)
    (u' : Fin (d + 2) → ℝ) (hu'0 : ∀ j, 0 < u' j) (hu'1 : ∀ j, u' j < 1) :
    TendstoUniformlyOn (fun n z => finiteGenFun N a n c z) (fun z => genFun N a c z)
      atTop {z : Fin (d + 2) → ℂ | ∀ j, ‖z j‖ ≤ u' j} := by
  let c' : Fin d → ℕ := fun i => c i.succ
  let M : ℝ := ∏ j : Fin (d + 2), Real.pi * u' j / Real.sin (Real.pi * u' j)
  have hM_nn : 0 ≤ M := Finset.prod_nonneg fun j _ =>
    div_nonneg (mul_nonneg Real.pi_pos.le (hu'0 j).le)
      (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (hu'0 j))
        (by nlinarith [Real.pi_pos, hu'1 j])).le
  have hc_mem : ∀ r ∈ List.ofFn c, 1 ≤ r := fun _ hr => by
    rcases List.mem_ofFn.mp hr with ⟨i, rfl⟩; exact hc i
  have hc_head : ∀ hne : List.ofFn c ≠ [], 2 ≤ (List.ofFn c).head hne := fun _ => by
    simp only [List.ofFn_succ, List.head_cons]; omega
  let scal : ℕ → ℝ := fun k =>
    (1 / ((N * k + a : ℝ) ^ c 0)) * finiteTStarLevelN N a k (List.ofFn c')
  have hscal_sum : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), scal k =
      finiteTStarLevelN N a n (List.ofFn c) := fun n => by
    rw [← intervalTStarLevelN_zero_left, List.ofFn_succ]
    have hsp := intervalTStarLevelN_append_cons N a 0 [] (c 0) (List.ofFn c') n
    simp only [List.nil_append, intervalTStarLevelN_nil, one_mul] at hsp
    change ∑ k ∈ Finset.range (n + 1), scal k = intervalTStarLevelN N a 0 n (c 0 :: List.ofFn c')
    rw [hsp]
    exact Finset.sum_congr (by ext k; simp) fun k _ => by simp [scal, intervalTStarLevelN_zero_left]
  have hscal_hs : HasSum scal (tStarLevelN N a (List.ofFn c)) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun k =>
      mul_nonneg (by positivity) (finiteTStarLevelN_nonneg N a k _))]
    exact (tendsto_add_atTop_iff_nat 1).mp
      ((tendsto_finiteTStarLevelN ha1 haN hc_mem hc_head).congr fun n => (hscal_sum n).symm)
  let term : (Fin (d + 2) → ℂ) → ℕ → ℂ := fun z k =>
    (∏' j : ℕ, (1 - (z 0) ^ 2 / (N * (j + k) + a : ℂ) ^ 2)⁻¹) *
      (1 / ((N * k + a : ℂ) ^ c 0)) * finiteProdSum N a 0 k c' (fun i => z i.succ)
  have hterm_le : ∀ z ∈ {z : Fin (d + 2) → ℂ | ∀ j, ‖z j‖ ≤ u' j}, ∀ k : ℕ,
      ‖term z k‖ ≤ M * scal k := fun z hz k => by
    dsimp only [term, scal]; rw [norm_mul, norm_mul]
    have h1 := norm_tprod_inv_one_sub_div_sq_le ha1 haN k (hz 0) (hu'0 0) (hu'1 0)
    have h2 : ‖(1 : ℂ) / ((N * k + a : ℂ) ^ c 0)‖ = 1 / ((N * k + a : ℝ) ^ c 0) := by
      rw [show (N * k + a : ℂ) = ((N * k + a : ℝ) : ℂ) by push_cast; rfl,
        norm_div, norm_one, norm_pow, Complex.norm_of_nonneg (levelN_pos N ha1 k).le]
    have h3 := norm_finiteProdSum_le ha1 haN 0 k c' (fun i => z i.succ) (fun i => u' i.succ)
      (fun j => hz j.succ) (fun j => hu'0 j.succ) (fun j => hu'1 j.succ)
    rw [intervalTStarLevelN_zero_left] at h3; rw [h2]
    refine (mul_le_mul (mul_le_mul_of_nonneg_right h1 (by positivity)) h3 (norm_nonneg _)
      (mul_nonneg (le_trans (norm_nonneg _) h1) (by positivity))).trans (le_of_eq ?_)
    dsimp only [M]
    rw [Fin.prod_univ_succ (f := fun j : Fin (d + 2) =>
      Real.pi * u' j / Real.sin (Real.pi * u' j))]; ring
  have hterm_sum : ∀ z ∈ {z : Fin (d + 2) → ℂ | ∀ j, ‖z j‖ ≤ u' j},
      Summable (fun k : ℕ => ‖term z k‖) := fun z hz =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hterm_le z hz)
      (hscal_hs.summable.mul_left M)
  let err : ℕ → ℝ := fun n =>
    M * (tStarLevelN N a (List.ofFn c) - finiteTStarLevelN N a n (List.ofFn c)) +
    M * tStarLevelN N a (List.ofFn c) * (1 / (n : ℝ))
  have herr_zero : Tendsto err atTop (𝓝 0) := by
    have hsub := (tendsto_const_nhds (x := tStarLevelN N a (List.ofFn c))).sub
      (tendsto_finiteTStarLevelN ha1 haN hc_mem hc_head)
    rw [sub_self] at hsub
    have hdiv : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa [err] using (hsub.const_mul M).add (hdiv.const_mul (M * tStarLevelN N a (List.ofFn c)))
  have hdiff : ∀ n : ℕ, 1 ≤ n → ∀ z ∈ {z : Fin (d + 2) → ℂ | ∀ j, ‖z j‖ ≤ u' j},
      ‖(∑' k : ℕ, term z k) - finiteGenFun N a n c z‖ ≤ err n := fun n hn1 z hz => by
    have hz_lt : ∀ j, ‖z j‖ < 1 := fun j => lt_of_le_of_lt (hz j) (hu'1 j)
    let semi : ℂ := ∑ k ∈ range (n + 1), term z k
    set Q : ℂ := ∏' j : ℕ, (1 - (z 0) ^ 2 / (N * (j + (n + 1)) + a : ℂ) ^ 2)⁻¹
    have hsemi : semi = Q * finiteProdSum N a 0 n c z := by
      dsimp only [semi, term, finiteProdSum]
      rw [mul_sum, show range (n + 1) = Icc 0 n by ext k; simp]
      exact sum_congr rfl fun k hk => by
        rw [tprod_inv_split_at ha1 haN (mem_Icc.mp hk).2 (hz_lt 0)]; ring
    have htri : ‖(∑' k : ℕ, term z k) - finiteGenFun N a n c z‖ ≤
        ‖(∑' k : ℕ, term z k) - semi‖ + ‖semi - finiteGenFun N a n c z‖ := by
      simpa using norm_add_le ((∑' k : ℕ, term z k) - semi) (semi - finiteGenFun N a n c z)
    refine htri.trans (add_le_add ?_ ?_)
    · rw [show (∑' k : ℕ, term z k) - semi = ∑' k : ℕ, term z (k + (n + 1)) by
        rw [← (hterm_sum z hz).of_norm.sum_add_tsum_nat_add (n + 1)]; ring]
      have hnt := (hterm_sum z hz).comp_injective (add_left_injective (n + 1))
      have hst := (hscal_hs.summable.mul_left M).comp_injective (add_left_injective (n + 1))
      refine (norm_tsum_le_tsum_norm hnt).trans
        ((hnt.tsum_le_tsum (fun k => hterm_le z hz (k + (n + 1))) hst).trans (le_of_eq ?_))
      rw [tsum_mul_left]; congr 1
      have hadd := hscal_hs.summable.sum_add_tsum_nat_add (n + 1)
      rw [hscal_sum n, hscal_hs.tsum_eq] at hadd; linarith
    · rw [finiteGenFun_eq_finiteProdSum N ha1 n c hz_lt, hsemi,
        show Q * finiteProdSum N a 0 n c z - finiteProdSum N a 0 n c z =
          finiteProdSum N a 0 n c z * (Q - 1) by ring, norm_mul]
      have hb1 : ‖finiteProdSum N a 0 n c z‖ ≤ M * tStarLevelN N a (List.ofFn c) := by
        have h1 := norm_finiteProdSum_le ha1 haN 0 n c z u' hz hu'0 hu'1
        rw [intervalTStarLevelN_zero_left] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left
          (finiteTStarLevelN_le_tStarLevelN ha1 haN hc_mem hc_head n) hM_nn)
      exact mul_le_mul hb1 (norm_tprod_inv_one_sub_div_sq_levelN_sub_one_le ha1 haN hn1 (hz_lt 0))
        (norm_nonneg _) (mul_nonneg hM_nn (tStarLevelN_nonneg N a _))
  have hgen_eq : ∀ z ∈ {z : Fin (d + 2) → ℂ | ∀ j, ‖z j‖ ≤ u' j},
      genFun N a c z = ∑' k : ℕ, term z k := fun z hz => by
    have hconv_inf : Tendsto (fun n : ℕ => finiteGenFun N a n c z) atTop
        (𝓝 (∑' k : ℕ, term z k)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      rcases eventually_atTop.mp ((herr_zero.eventually (gt_mem_nhds hε)).and
        (eventually_ge_atTop 1)) with ⟨N₀, hN₀⟩
      exact ⟨N₀, fun n hn => by
        rw [dist_comm, dist_eq_norm]; exact lt_of_le_of_lt (hdiff n (hN₀ n hn).2 z hz) (hN₀ n hn).1⟩
    let bound : (Fin (d + 2) → ℕ) → ℝ := fun b =>
      tStarLevelN N a (twoBlockList c b) * ∏ i : Fin (d + 2), ‖z i‖ ^ (2 * b i)
    have hbound_sum : Summable bound := by
      refine summable_of_sum_le
        (fun _ => mul_nonneg (tStarLevelN_nonneg N a _) (prod_nonneg fun _ _ => by positivity))
        (c := M * tStarLevelN N a (List.ofFn c)) fun F => ?_
      have hpt : Tendsto (fun n : ℕ => ∑ b ∈ F,
          finiteTStarLevelN N a n (twoBlockList c b) * ∏ i : Fin (d + 2), ‖z i‖ ^ (2 * b i))
          atTop (𝓝 (∑ b ∈ F, bound b)) :=
        tendsto_finsetSum F fun b _ => (tendsto_finiteTStarLevelN ha1 haN
          (twoBlockList_mem_pos hc b)
          (twoBlockList_head_ge_two (fun _ => by change 2 ≤ c 0; omega) b)).mul_const _
      refine le_of_tendsto hpt (Eventually.of_forall fun n => ?_)
      let zR : Fin (d + 2) → ℂ := fun i => (‖z i‖ : ℂ)
      have hzR_le : ∀ j, ‖zR j‖ ≤ u' j := fun j => by simpa [zR] using hz j
      have hhsR : HasSum (fun b : Fin (d + 2) → ℕ =>
          finiteTStarLevelN N a n (twoBlockList c b) * ∏ i : Fin (d + 2), ‖z i‖ ^ (2 * b i))
          (Complex.re (finiteProdSum N a 0 n c zR)) :=
        (Complex.hasSum_re (hasSum_and_summable_norm_intervalGenFun N ha1 0 n c zR
          (fun j => lt_of_le_of_lt (hzR_le j) (hu'1 j))).2).congr_fun fun b => by
            rw [intervalTStarLevelN_zero_left]
            rw [show ((finiteTStarLevelN N a n (twoBlockList c b) : ℂ) *
                ∏ i : Fin (d + 2), (zR i) ^ (2 * b i)) =
              ((finiteTStarLevelN N a n (twoBlockList c b) *
                ∏ i : Fin (d + 2), ‖z i‖ ^ (2 * b i) : ℝ) : ℂ) by simp [zR], Complex.ofReal_re]
      have hle1 : ∑ b ∈ F, finiteTStarLevelN N a n (twoBlockList c b) *
          ∏ i : Fin (d + 2), ‖z i‖ ^ (2 * b i) ≤ Complex.re (finiteProdSum N a 0 n c zR) :=
        hhsR.tsum_eq ▸ hhsR.summable.sum_le_tsum F fun _ _ =>
          mul_nonneg (finiteTStarLevelN_nonneg N a n _) (prod_nonneg fun _ _ => by positivity)
      have hle2 := (Complex.re_le_norm _).trans
        (norm_finiteProdSum_le ha1 haN 0 n c zR u' hzR_le hu'0 hu'1)
      rw [intervalTStarLevelN_zero_left] at hle2
      exact hle1.trans (hle2.trans (mul_le_mul_of_nonneg_left
        (finiteTStarLevelN_le_tStarLevelN ha1 haN hc_mem hc_head n) hM_nn))
    have hconv_gen : Tendsto (fun n : ℕ => finiteGenFun N a n c z) atTop (𝓝 (genFun N a c z)) :=
      tendsto_tsum_of_dominated_convergence hbound_sum
        (fun b => ((Complex.continuous_ofReal.tendsto _).comp
          (tendsto_finiteTStarLevelN ha1 haN (twoBlockList_mem_pos hc b)
            (twoBlockList_head_ge_two (fun _ => by change 2 ≤ c 0; omega) b))).mul_const _)
        (Eventually.of_forall fun n b => by
          rw [norm_mul, Complex.norm_of_nonneg (finiteTStarLevelN_nonneg N a n _), norm_prod]
          simp_rw [norm_pow]
          exact mul_le_mul_of_nonneg_right
            (finiteTStarLevelN_le_tStarLevelN ha1 haN (twoBlockList_mem_pos hc b)
              (twoBlockList_head_ge_two (fun _ => by change 2 ≤ c 0; omega) b) n)
            (prod_nonneg fun _ _ => by positivity))
    exact tendsto_nhds_unique hconv_gen hconv_inf
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  filter_upwards [(herr_zero.eventually (gt_mem_nhds hε)).and (eventually_ge_atTop 1)]
    with n ⟨hnε, hn1⟩ z hz
  rw [dist_eq_norm, hgen_eq z hz]; exact lt_of_le_of_lt (hdiff n hn1 z hz) hnε

/-- Lemma 3.1 (uniform convergence, `main.tex:401-479`): on any closed polydisc
$\{\boldsymbol{z} \mid \forall j,\, \|z_j\| \le u_j\}$ with $0 \le u_j < 1$,
$D_n(\boldsymbol{c}; \boldsymbol{z}) \to D(\boldsymbol{c}; \boldsymbol{z})$ uniformly as
$n \to \infty$. -/
theorem lemma_3_1_uniform {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) {d : ℕ} (c : Fin d → ℕ)
    (hc : ∀ i, 1 ≤ c i ∧ c i ≠ 2) (hc0 : ∀ h : 0 < d, 3 ≤ c ⟨0, h⟩)
    (u : Fin (d + 1) → ℝ) (hu : ∀ j, 0 ≤ u j ∧ u j < 1) :
    TendstoUniformlyOn (fun n z => finiteGenFun N a n c z) (fun z => genFun N a c z)
      atTop {z : Fin (d + 1) → ℂ | ∀ j, ‖z j‖ ≤ u j} := by
  let u' : Fin (d + 1) → ℝ := fun j => (u j + 1) / 2
  have hu'0 : ∀ j, 0 < u' j := fun j => by dsimp only [u']; linarith [(hu j).1]
  have hu'1 : ∀ j, u' j < 1 := fun j => by dsimp only [u']; linarith [(hu j).2]
  have hsub : {z : Fin (d + 1) → ℂ | ∀ j, ‖z j‖ ≤ u j} ⊆
      {z : Fin (d + 1) → ℂ | ∀ j, ‖z j‖ ≤ u' j} := fun _ hz j => by
    dsimp only [u']; linarith [hz j, (hu j).2]
  cases d with
  | zero =>
    let M : ℝ := Real.pi * u' 0 / Real.sin (Real.pi * u' 0)
    have hM_nn : 0 ≤ M := div_nonneg (mul_nonneg Real.pi_pos.le (hu'0 0).le)
      (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (hu'0 0))
        (by nlinarith [Real.pi_pos, hu'1 0])).le
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    have hlim : Tendsto (fun n : ℕ => M * (1 / (n : ℝ))) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        tendsto_natCast_atTop_atTop).const_mul M
    filter_upwards [(hlim.eventually (gt_mem_nhds hε)).and (eventually_ge_atTop 1)]
      with n ⟨hnε, hn1⟩ z hz
    have hz' : ∀ j, ‖z j‖ ≤ u' j := hsub hz
    have hz_lt : ∀ j, ‖z j‖ < 1 := fun j => lt_of_le_of_lt (hz' j) (hu'1 j)
    rw [dist_eq_norm, finiteGenFun_eq_finiteProdSum N ha1 n c hz_lt]
    have hinf_eq : genFun N a c z =
        ∏' j : ℕ, (1 - (z 0) ^ 2 / (N * (j + (0 : ℕ)) + a : ℂ) ^ 2)⁻¹ := by
      let e : (Fin 1 → ℕ) ≃ ℕ := Equiv.funUnique (Fin 1) ℕ
      rw [← ((e.hasSum_iff (f := fun l : ℕ =>
        (tailTStarLevelN N a 0 (List.replicate l 2) : ℂ) * (z 0) ^ (2 * l))).mpr
        (hasSum_tailTStarLevelN_replicate_two ha1 haN 0 (hz_lt 0))).tsum_eq]
      exact tsum_congr fun _ => by simp [e, tailTStarLevelN_zero]
    set P : ℂ := ∏ j ∈ Icc 0 n, (1 - (z 0) ^ 2 / (N * j + a : ℂ) ^ 2)⁻¹
    set Q : ℂ := ∏' j : ℕ, (1 - (z 0) ^ 2 / (N * (j + (n + 1)) + a : ℂ) ^ 2)⁻¹
    rw [hinf_eq, finiteProdSum, tprod_inv_split_at ha1 haN (Nat.zero_le n) (hz_lt 0),
      show P * Q - P = P * (Q - 1) by ring, norm_mul]
    exact lt_of_le_of_lt (mul_le_mul
      (norm_finProd_inv_one_sub_div_sq_le ha1 haN 0 n (hz' 0) (hu'0 0) (hu'1 0))
      (norm_tprod_inv_one_sub_div_sq_levelN_sub_one_le ha1 haN hn1 (hz_lt 0))
      (norm_nonneg _) hM_nn) hnε
  | succ d =>
    exact (lemma_3_1_uniform_succ ha1 haN c (fun i => (hc i).1) (hc0 (Nat.succ_pos d))
      u' hu'0 hu'1).mono hsub

/-- Lemma 3.1 (pointwise convergence, `main.tex:401-408`): for $1 \le a \le N$,
$\boldsymbol{c} \in (\mathbb{N}\setminus\{2\})^d$ with $c_1 \ge 3$ (when $d \ge 1$), and
$\|z_j\| < 1$, $D_n(\boldsymbol{c}; \boldsymbol{z}) \to D(\boldsymbol{c}; \boldsymbol{z})$ as
$n \to \infty$. -/
theorem lemma_3_1 {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) {d : ℕ} (c : Fin d → ℕ)
    (hc : ∀ i, 1 ≤ c i ∧ c i ≠ 2) (hc0 : ∀ h : 0 < d, 3 ≤ c ⟨0, h⟩)
    (z : Fin (d + 1) → ℂ) (hz : ∀ j, ‖z j‖ < 1) :
    Tendsto (fun n : ℕ => finiteGenFun N a n c z) atTop (𝓝 (genFun N a c z)) :=
  (lemma_3_1_uniform ha1 haN c hc hc0 (fun j => ‖z j‖)
    (fun j => ⟨norm_nonneg (z j), hz j⟩)).tendsto_at (fun _ => le_rfl)

/-! ### Part B: Growth Bounds — Lemma 3.3 and Eq. (3.11) -/

private lemma ascPochhammer_eval_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (k : ℕ) :
    (ascPochhammer ℝ k).eval x ≤ (ascPochhammer ℝ k).eval y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    have hx_nn : 0 ≤ (ascPochhammer ℝ k).eval x := by
      clear ih hxy; induction k with
      | zero => simp
      | succ _ ihk => rw [ascPochhammer_succ_eval]; exact mul_nonneg ihk (by positivity)
    exact mul_le_mul ih (by linarith) (by positivity) (le_trans hx_nn ih)

private lemma ascPochhammer_eval_two (k : ℕ) :
    (ascPochhammer ℝ k).eval 2 = ((k + 1).factorial : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih => rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ (k + 1)]; push_cast; ring

/-- Pochhammer factor bound (`main.tex:546`): for $1 \le a \le N$ and $k \in \mathbb{N}$,
$$\frac{(2a/N)_k}{k!\,(Nk+a)} \le 1.$$ -/
theorem poch_div_factorial_mul_le_one {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) (k : ℕ) :
    (ascPochhammer ℝ k).eval ((2 * a : ℝ) / N) /
      ((k.factorial : ℝ) * (N * k + a : ℝ)) ≤ 1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast lt_of_lt_of_le ha1 haN
  have hle2 : (2 * a : ℝ) / N ≤ 2 := by
    rw [div_le_iff₀ hNpos]; exact_mod_cast (by omega : 2 * a ≤ 2 * N)
  have hpoch : (ascPochhammer ℝ k).eval ((2 * a : ℝ) / N) ≤ ((k + 1).factorial : ℝ) := by
    rw [← ascPochhammer_eval_two k]; exact ascPochhammer_eval_mono (by positivity) hle2 k
  have hka := cast_add_one_le_levelN ha1 haN k
  rw [div_le_one (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos k)) (levelN_pos N ha1 k))]
  refine hpoch.trans ?_; rw [Nat.factorial_succ]; push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) k.factorial]

private lemma poch_div_nonneg {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) (k : ℕ) :
    0 ≤ (ascPochhammer ℝ k).eval ((2 * a : ℝ) / N) /
      ((k.factorial : ℝ) * (N * k + a : ℝ)) := by
  have : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
  have : (0 : ℝ) < (N : ℝ) := by exact_mod_cast le_trans ha1 haN
  exact div_nonneg (ascPochhammer_eval_pos (by positivity) _).le
    (mul_nonneg (Nat.cast_nonneg _) (levelN_pos N ha1 k).le)

private lemma log_levelN_ge_log_two {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) (k : ℕ) :
    Real.log 2 ≤ Real.log (N * k + N + a : ℝ) :=
  Real.log_le_log (by norm_num) (by
    have : 1 ≤ N := le_trans ha1 haN; exact_mod_cast (by omega : 2 ≤ N * k + N + a))

private lemma log_levelN_pos {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) (k : ℕ) :
    0 < Real.log (N * k + N + a : ℝ) :=
  lt_of_lt_of_le (Real.log_pos (by norm_num)) (log_levelN_ge_log_two ha1 haN k)

private lemma log_levelN_mono {N a : ℕ} (ha1 : 1 ≤ a) {l k : ℕ} (hlk : l ≤ k) :
    Real.log (N * l + N + a : ℝ) ≤ Real.log (N * k + N + a : ℝ) :=
  Real.log_le_log (by have := levelN_pos N ha1 l; positivity)
    (by exact_mod_cast (by nlinarith : N * l + N + a ≤ N * k + N + a))

private lemma one_le_inv_log_two_mul_log {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) (k : ℕ) :
    1 ≤ (1 / Real.log 2) * Real.log (N * k + N + a : ℝ) := by
  rw [one_div, inv_mul_eq_div, le_div_iff₀ (Real.log_pos (by norm_num)), one_mul]
  exact log_levelN_ge_log_two ha1 haN k

private lemma one_le_H_mul_log {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) (k : ℕ) :
    1 ≤ (1 / Real.log 2 + 1) * Real.log (N * k + N + a : ℝ) := by
  have := one_le_inv_log_two_mul_log ha1 haN k; have := log_levelN_pos ha1 haN k; nlinarith

private lemma sum_inv_levelN_le_log {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) (k : ℕ) :
    ∑ l ∈ Finset.Icc 0 k, (1 : ℝ) / (N * l + a : ℝ) ≤
      (1 / Real.log 2 + 1) * Real.log (N * k + N + a : ℝ) := by
  have hstep : ∑ l ∈ Finset.Icc 0 k, (1 : ℝ) / (N * l + a : ℝ) ≤ 1 + Real.log (k + 1 : ℝ) := by
    induction k with
    | zero =>
      simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_zero, mul_zero, zero_add,
        Real.log_one, add_zero]
      exact div_le_one_of_le₀ (by exact_mod_cast ha1) (by positivity)
    | succ k ih =>
      rw [Finset.sum_Icc_succ_top (Nat.zero_le (k + 1))]
      have hle1 : (1 : ℝ) / (N * (k + 1 : ℕ) + a : ℝ) ≤ 1 / ((k + 1 : ℕ) + 1 : ℝ) :=
        one_div_le_one_div_of_le (by positivity) (cast_add_one_le_levelN ha1 haN (k + 1))
      have hpos1 : (0 : ℝ) < (k + 1 : ℝ) := by positivity
      have hpos2 : (0 : ℝ) < ((k + 1 : ℕ) + 1 : ℝ) := by positivity
      have hlog := Real.log_le_sub_one_of_pos (div_pos hpos1 hpos2)
      rw [Real.log_div hpos1.ne' hpos2.ne', show (k + 1 : ℝ) / ((k + 1 : ℕ) + 1 : ℝ) - 1 =
          -(1 / ((k + 1 : ℕ) + 1 : ℝ)) by push_cast; field_simp; ring] at hlog
      linarith
  have hlog_le : Real.log (k + 1 : ℝ) ≤ Real.log (N * k + N + a : ℝ) :=
    Real.log_le_log (by positivity) (by
      have : 1 ≤ N := le_trans ha1 haN; exact_mod_cast (by nlinarith : k + 1 ≤ N * k + N + a))
  have := one_le_inv_log_two_mul_log ha1 haN k; nlinarith

/-- Logarithmic upper bound on $W_{k,m}^\#(\{1\}^c)$ (`main.tex:534-545`): for $1 \le a \le N$
and $c \in \mathbb{N}$, there exists $C > 0$ such that for all $m \le k$,
$$W_{k,m}^\#(\{1\}^c) \le C \log^c(Nk + N + a).$$ -/
theorem wHash_replicate_one_le {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) (c : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {k m : ℕ}, m ≤ k →
      wHash N a k m (List.replicate c 1) ≤ C * (Real.log (N * k + N + a : ℝ)) ^ c := by
  let H : ℝ := 1 / Real.log 2 + 1
  have hH : 0 < H := by have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
  refine ⟨2 * (2 * H) ^ c, by positivity, ?_⟩
  induction c with
  | zero =>
    intro k m _; simp only [List.replicate_zero, wHash_nil, pow_zero, mul_one]
    exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (tri_le_one k m)).trans (by norm_num)
  | succ c ih =>
    intro k m hmk; rw [wHash_replicate_one_succ N a hmk c]
    have hlog_pos := log_levelN_pos ha1 haN k
    have hterm : ∀ l ∈ Finset.Icc m k,
        (2 : ℝ) ^ tri k l / (N * l + a : ℝ) * wHash N a l m (List.replicate c 1) ≤
          (2 * (2 * (2 * H) ^ c * (Real.log (N * k + N + a : ℝ)) ^ c)) *
            ((1 : ℝ) / (N * l + a : ℝ)) := fun l hl => by
      have h2tri : (2 : ℝ) ^ tri k l ≤ 2 :=
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (tri_le_one k l)).trans (by norm_num)
      have hw' := (ih (Finset.mem_Icc.mp hl).1).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (log_levelN_pos ha1 haN l).le
          (log_levelN_mono ha1 (Finset.mem_Icc.mp hl).2) c) (by positivity))
      have hdiv : (2 : ℝ) ^ tri k l / (N * l + a : ℝ) ≤ 2 * (1 / (N * l + a : ℝ)) := by
        rw [mul_one_div]; exact div_le_div_of_nonneg_right h2tri (levelN_pos N ha1 l).le
      exact (mul_le_mul hdiv hw' (wHash_nonneg N a l m _) (by positivity)).trans
        (le_of_eq (by ring))
    refine ((Finset.sum_le_sum hterm).trans (by rw [← Finset.mul_sum])).trans ?_
    refine (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Icc_subset_Icc_left (Nat.zero_le m)) fun _ _ _ => by positivity).trans
      (sum_inv_levelN_le_log ha1 haN k)) (by positivity)).trans (le_of_eq ?_)
    rw [pow_succ, pow_succ]; ring

private lemma deltaIdx_succ_succ_eq {d : ℕ} (c : Fin (d + 1) → ℕ) (i : Fin d) :
    deltaIdx c i.succ.succ = deltaIdx (fun j => c j.succ) i.succ := by
  change _ = delta (cExt (fun j => c j.succ) i.succ.castSucc) +
    delta (cExt (fun j => c j.succ) i.succ.succ)
  rw [deltaIdx_succ_of_succ c i.succ, cExt_succ_castSucc]

private noncomputable def tailKernelSum (N a : ℕ) : {d : ℕ} → (Fin d → ℕ) → ℕ → ℝ
  | 0, _, _ => 1
  | _ + 1, c, M =>
    ∑ m ∈ Icc 0 M,
      (1 / ((N * m + a : ℝ) ^ (3 - deltaIdx c 1))) * tailKernelSum N a (fun i => c i.succ) m

private lemma sum_boundedAntitone_eq_tailKernelSum (N a : ℕ) :
    ∀ {d : ℕ} (c : Fin d → ℕ) (M : ℕ),
      (∑ k : MultipleZeta.BoundedAntitone d M,
        ∏ i : Fin d, 1 / ((N * (k.1 i : ℕ) + a : ℝ) ^ (3 - deltaIdx c i.succ))) =
      tailKernelSum N a c M
  | 0, c, M => by
    rw [Fintype.sum_equiv (MultipleZeta.boundedAntitoneZeroEquiv M) _ (fun _ => (1 : ℝ))
      (fun _ => by simp)]; simp [tailKernelSum]
  | d + 1, c, M => by
    rw [Fintype.sum_equiv (MultipleZeta.boundedAntitoneSuccEquiv d M) _ (fun p =>
        (1 / ((N * (p.1 : ℕ) + a : ℝ) ^ (3 - deltaIdx c 1))) *
          ∏ i : Fin d, 1 / ((N * (p.2.1 i : ℕ) + a : ℝ) ^
            (3 - deltaIdx (fun j => c j.succ) i.succ)))
        (fun k => by
          rw [Fin.prod_univ_succ]; congr 1
          exact prod_congr rfl fun i _ => by rw [deltaIdx_succ_succ_eq c i]; rfl),
      Fintype.sum_sigma]
    simp_rw [← mul_sum, sum_boundedAntitone_eq_tailKernelSum N a (fun i => c i.succ)]
    rw [Fin.sum_univ_eq_sum_range (fun m =>
      (1 / ((N * m + a : ℝ) ^ (3 - deltaIdx c 1))) * tailKernelSum N a (fun i => c i.succ) m),
      tailKernelSum]
    exact sum_congr (by ext m; simp) fun _ _ => rfl

private lemma tailKernelSum_bound {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) :
    ∀ {d : ℕ} (c : Fin (d + 1) → ℕ), (∀ i, 1 ≤ c i) →
      ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ,
        tailKernelSum N a c M ≤
          C * ((M + 1 : ℝ) ^ delta (c 0)) * (Real.log (N * M + N + a : ℝ)) ^ (d + 1)
  | 0, c, hc => by
    let H : ℝ := 1 / Real.log 2 + 1
    have hH : 0 < H := by have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
    refine ⟨H, hH, fun M => ?_⟩
    simp only [tailKernelSum, mul_one]
    have hdelta : deltaIdx c 1 = delta (c 0) + 2 := by simpa using deltaIdx_last_of_succ c
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (delta_le_one_of_pos (hc 0)) with h0 | h1
    · rw [hdelta, h0]; simp only [zero_add, Nat.reduceSub, pow_one, pow_zero, mul_one]
      exact sum_inv_levelN_le_log ha1 haN M
    · rw [hdelta, h1]
      simp only [Nat.reduceAdd, Nat.sub_self, pow_zero, div_one, pow_one,
        sum_const, Nat.card_Icc, Nat.sub_zero, nsmul_eq_mul, mul_one]
      rw [show ((M + 1 : ℕ) : ℝ) = (M + 1 : ℝ) * 1 by push_cast; ring]
      exact (mul_le_mul_of_nonneg_left (one_le_H_mul_log ha1 haN M) (by positivity)).trans
        (le_of_eq (by ring))
  | d + 1, c, hc => by
    let c' : Fin (d + 1) → ℕ := fun i => c i.succ
    rcases tailKernelSum_bound ha1 haN c' (fun i => hc i.succ) with ⟨C', hC'pos, hC'⟩
    let H : ℝ := 1 / Real.log 2 + 1
    have hH : 0 < H := by have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
    refine ⟨C' * H, mul_pos hC'pos hH, fun M => ?_⟩
    rw [tailKernelSum]
    have hdelta1 : deltaIdx c 1 = delta (c 0) + delta (c' 0) := by
      have hce : cExt c' (0 : Fin (d + 2)).succ = c' 0 := by
        rw [show (0 : Fin (d + 2)).succ = (0 : Fin (d + 1)).succ.castSucc by ext; simp,
          cExt_succ_castSucc]
      change deltaIdx c (0 : Fin (d + 2)).succ = delta (c 0) + delta (c' 0)
      rw [deltaIdx_succ_of_succ c 0, hce]
    have hd1_le : delta (c' 0) ≤ 1 := delta_le_one_of_pos (hc (0 : Fin (d + 1)).succ)
    have hlogM_pos := log_levelN_pos ha1 haN M
    have hsum1 :
        ∑ m ∈ Icc 0 M, (1 / ((N * m + a : ℝ) ^ (3 - deltaIdx c 1))) * tailKernelSum N a c' m ≤
          C' * (Real.log (N * M + N + a : ℝ)) ^ (d + 1) *
            ∑ m ∈ Icc 0 M, (m + 1 : ℝ) ^ delta (c' 0) / ((N * m + a : ℝ) ^ (3 - deltaIdx c 1)) := by
      rw [mul_sum]; refine sum_le_sum fun m hm => ?_
      have hih := (hC' m).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (log_levelN_pos ha1 haN m).le
          (log_levelN_mono ha1 (mem_Icc.mp hm).2) (d + 1)) (by positivity))
      exact (mul_le_mul_of_nonneg_left hih (by positivity)).trans (le_of_eq (by ring))
    refine hsum1.trans ?_
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (delta_le_one_of_pos (hc 0)) with h0 | h1
    · have hterm : ∀ m ∈ Icc 0 M,
          (m + 1 : ℝ) ^ delta (c' 0) / ((N * m + a : ℝ) ^ (3 - deltaIdx c 1)) ≤
            1 / (N * m + a : ℝ) := fun m _ => by
        have hpos := levelN_pos N ha1 m
        have h1' : (m + 1 : ℝ) ^ delta (c' 0) / ((N * m + a : ℝ) ^ (3 - deltaIdx c 1)) ≤
            (N * m + a : ℝ) ^ delta (c' 0) / ((N * m + a : ℝ) ^ (delta (c' 0) + 1)) :=
          div_le_div₀ (by positivity)
            (pow_le_pow_left₀ (by positivity) (cast_add_one_le_levelN ha1 haN m) _)
            (pow_pos hpos _) (pow_le_pow_right₀ (one_le_levelN N ha1 m) (by omega))
        refine h1'.trans (le_of_eq ?_); rw [pow_succ]; have hne := hpos.ne'; field_simp [hne]
      refine (mul_le_mul_of_nonneg_left ((sum_le_sum hterm).trans
        (sum_inv_levelN_le_log ha1 haN M)) (by positivity)).trans (le_of_eq ?_)
      rw [h0, pow_zero, mul_one, pow_succ]; ring
    · have hsum_le : ∑ m ∈ Icc 0 M,
          (m + 1 : ℝ) ^ delta (c' 0) / ((N * m + a : ℝ) ^ (3 - deltaIdx c 1)) ≤ (M + 1 : ℝ) :=
        (sum_le_sum fun m _ => by
          rw [div_le_one (pow_pos (levelN_pos N ha1 m) _)]
          exact (pow_le_pow_left₀ (by positivity) (cast_add_one_le_levelN ha1 haN m) _).trans
            (pow_le_pow_right₀ (one_le_levelN N ha1 m) (by omega))).trans (by simp [Nat.card_Icc])
      have hstep := (mul_le_mul_of_nonneg_left hsum_le (by positivity :
        0 ≤ C' * (Real.log (N * M + N + a : ℝ)) ^ (d + 1))).trans
        (le_mul_of_one_le_right (by positivity) (one_le_H_mul_log ha1 haN M))
      exact hstep.trans (le_of_eq (by rw [h1, pow_one, pow_succ]; ring))

private def antitoneChainTailEquiv (d k₀ : ℕ) :
    AntitoneChain d k₀ ≃ MultipleZeta.BoundedAntitone d k₀ where
  toFun k := ⟨fun i => k.1 i.succ, fun _ _ hij => k.2.1 (Fin.succ_le_succ_iff.mpr hij)⟩
  invFun k :=
    ⟨Fin.cons ⟨k₀, Nat.lt_succ_self k₀⟩ k.1, fun i j hij => by
        cases i using Fin.cases with
        | zero => cases j using Fin.cases with
          | zero => exact le_rfl | succ j' => exact Nat.lt_succ_iff.mp (k.1 j').2
        | succ i' => cases j using Fin.cases with
          | zero => exact absurd hij (not_le_of_gt (Fin.succ_pos i'))
          | succ j' => exact k.2 (Fin.succ_le_succ_iff.mp hij),
      rfl⟩
  left_inv k := by ext i; cases i using Fin.cases with | zero => exact k.2.2.symm | succ _ => rfl
  right_inv _ := by ext i; rfl

private lemma norm_zpow_div_sq_sub_sq_le (N : ℕ) {a : ℕ} (ha1 : 1 ≤ a) (k : ℕ) {δ : ℕ}
    (hδ : δ ≤ 3) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖(-1 : ℂ) ^ (k * δ) * ((N * k + a : ℂ) ^ ((δ : ℤ) - 1)) /
        ((N * k + a : ℂ) ^ 2 - z ^ 2)‖ ≤
      (1 - ‖z‖ ^ 2)⁻¹ / ((N * k + a : ℝ) ^ (3 - δ)) := by
  set x : ℝ := (N * k + a : ℝ)
  have hx1 : 1 ≤ x := one_le_levelN N ha1 k; have hxpos : 0 < x := levelN_pos N ha1 k
  have hγ : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hden : (1 - ‖z‖ ^ 2) * x ^ 2 ≤ ‖(x : ℂ) ^ 2 - z ^ 2‖ := by
    have h1 := norm_sub_norm_le ((x : ℂ) ^ 2) (z ^ 2)
    rw [norm_pow, norm_pow, Complex.norm_of_nonneg hxpos.le] at h1
    have : 0 ≤ ‖z‖ ^ 2 * (x ^ 2 - 1) := mul_nonneg (sq_nonneg _) (by nlinarith)
    linarith
  rw [show (N * k + a : ℂ) = (x : ℂ) by dsimp only [x]; push_cast; rfl, norm_div, norm_mul,
    norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_zpow, Complex.norm_of_nonneg hxpos.le]
  refine (div_le_div_of_nonneg_left (zpow_nonneg hxpos.le _) (by positivity) hden).trans
    (le_of_eq ?_)
  have hexp : x ^ ((δ : ℤ) - 1) / x ^ 2 = 1 / x ^ (3 - δ) := by
    rw [← zpow_natCast x 2, ← zpow_sub₀ hxpos.ne',
      show ((δ : ℤ) - 1) - ((2 : ℕ) : ℤ) = -((3 - δ : ℕ) : ℤ) by omega,
      zpow_neg, zpow_natCast, one_div]
  rw [div_eq_mul_inv, mul_inv, ← mul_assoc, mul_comm (x ^ _), mul_assoc, ← div_eq_mul_inv, hexp]
  ring

private lemma sq_levelN_ge_sq_add_one {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) (k : ℕ) :
    (k : ℝ) ^ (2 : ℝ) + 1 ≤ (N * k + a : ℝ) ^ 2 := by
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have := cast_add_one_le_levelN ha1 haN k; nlinarith [Nat.cast_nonneg (α := ℝ) k]

private lemma lt_succ_mul_log_div_sq_add_one {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N)
    {C₀ x : ℝ} (hC₀ : 0 < C₀) (q k₀ : ℕ)
    (hx : x ≤ C₀ * (Real.log (N * k₀ + N + a : ℝ)) ^ q / (N * k₀ + a : ℝ) ^ 2) :
    x < (C₀ + 1) * (Real.log (N * k₀ + N + a : ℝ)) ^ (q : ℝ) / ((k₀ : ℝ) ^ (2 : ℝ) + 1) := by
  have hlog := log_levelN_pos ha1 haN k₀; rw [Real.rpow_natCast]
  exact (hx.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (sq_levelN_ge_sq_add_one ha1 haN k₀))).trans_lt
    (div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by linarith) (pow_pos hlog _))
      (by positivity))

private lemma prod_wHash_bound {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) {d : ℕ} (c : Fin d → ℕ) :
    ∃ (Cw : ℝ) (qw : ℕ), 0 < Cw ∧ ∀ (k₀ : ℕ) (k : AntitoneChain d k₀),
      ∏ i : Fin d, wHash N a (prevIndex k i.succ) (k.1 i.succ : ℕ)
          (List.replicate (cExt c i.succ.castSucc - 3) 1) ≤
        Cw * (Real.log (N * k₀ + N + a : ℝ)) ^ qw := by
  choose Cf hCf_pos hCf_le using fun i : Fin d => wHash_replicate_one_le ha1 haN (c i - 3)
  refine ⟨∏ i : Fin d, Cf i, ∑ i : Fin d, (c i - 3),
    prod_pos fun i _ => hCf_pos i, fun k₀ k => ?_⟩
  rw [← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun _ _ => wHash_nonneg N a _ _ _) fun i _ => ?_
  rw [show prevIndex k i.succ = ((k.1 i.castSucc : ℕ) : ℤ) from rfl, cExt_succ_castSucc c i]
  have hle_k0 : (k.1 i.castSucc : ℕ) ≤ k₀ := by have := k.2.1 (Fin.zero_le i.castSucc); omega
  exact (hCf_le i (k.2.1 (Fin.castSucc_le_succ i))).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (log_levelN_pos ha1 haN _).le (log_levelN_mono ha1 hle_k0) _) (hCf_pos i).le)

private lemma sum_antitoneChain_prod_bound {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) {d : ℕ}
    (c : Fin (d + 1) → ℕ) (k₀ : ℕ) (α : Fin (d + 2) → ℝ) (hα : ∀ i, 0 ≤ α i)
    (e : Fin (d + 2) → ℕ) (he : ∀ i : Fin (d + 1), 3 - deltaIdx c i.succ ≤ e i.succ)
    {Cw : ℝ} {qw : ℕ}
    (hCw : ∀ k : AntitoneChain (d + 1) k₀,
      ∏ i : Fin (d + 1), wHash N a (prevIndex k i.succ) (k.1 i.succ : ℕ)
          (List.replicate (cExt c i.succ.castSucc - 3) 1) ≤
        Cw * (Real.log (N * k₀ + N + a : ℝ)) ^ qw) :
    (∑ k : AntitoneChain (d + 1) k₀,
      ((ascPochhammer ℝ (k.1 (Fin.last (d + 1)) : ℕ)).eval ((2 * a : ℝ) / N) /
          (((k.1 (Fin.last (d + 1)) : ℕ).factorial : ℝ) *
            (N * (k.1 (Fin.last (d + 1)) : ℕ) + a : ℝ))) *
        ∏ i : Fin (d + 2),
          (α i / ((N * (k.1 i : ℕ) + a : ℝ) ^ e i)) *
            wHash N a (prevIndex k i) (k.1 i : ℕ)
              (List.replicate (cExt c i.castSucc - 3) 1)) ≤
    (2 * (∏ i : Fin (d + 2), α i) * Cw * (Real.log (N * k₀ + N + a : ℝ)) ^ qw /
        ((N * k₀ + a : ℝ) ^ e 0)) * tailKernelSum N a c k₀ := by
  have hterm : ∀ k : AntitoneChain (d + 1) k₀,
      ((ascPochhammer ℝ (k.1 (Fin.last (d + 1)) : ℕ)).eval ((2 * a : ℝ) / N) /
          (((k.1 (Fin.last (d + 1)) : ℕ).factorial : ℝ) *
            (N * (k.1 (Fin.last (d + 1)) : ℕ) + a : ℝ))) *
        (∏ i : Fin (d + 2), (α i / ((N * (k.1 i : ℕ) + a : ℝ) ^ e i)) *
            wHash N a (prevIndex k i) (k.1 i : ℕ) (List.replicate (cExt c i.castSucc - 3) 1)) ≤
      (2 * (∏ i : Fin (d + 2), α i) * Cw * (Real.log (N * k₀ + N + a : ℝ)) ^ qw /
          ((N * k₀ + a : ℝ) ^ e 0)) *
        ∏ i : Fin (d + 1), 1 / ((N * (k.1 i.succ : ℕ) + a : ℝ) ^ (3 - deltaIdx c i.succ)) := by
    intro k
    refine (mul_le_of_le_one_left (prod_nonneg fun i _ =>
      mul_nonneg (div_nonneg (hα i) (by positivity)) (wHash_nonneg N a _ _ _))
      (poch_div_factorial_mul_le_one ha1 haN (k.1 (Fin.last (d + 1)) : ℕ))).trans ?_
    rw [prod_mul_distrib,
      Fin.prod_univ_succ (f := fun i : Fin (d + 2) => α i / ((N * (k.1 i : ℕ) + a : ℝ) ^ e i)),
      Fin.prod_univ_succ (f := fun i : Fin (d + 2) => wHash N a (prevIndex k i) (k.1 i : ℕ)
        (List.replicate (cExt c i.castSucc - 3) 1)),
      show wHash N a (prevIndex k 0) (k.1 0 : ℕ)
          (List.replicate (cExt c (0 : Fin (d + 2)).castSucc - 3) 1) = 2 by
        rw [show prevIndex k 0 = -1 from rfl, wHash_neg_one], k.2.2]
    have hsplit : (∏ i : Fin (d + 1), α i.succ / ((N * (k.1 i.succ : ℕ) + a : ℝ) ^ e i.succ)) ≤
        (∏ i : Fin (d + 1), α i.succ) *
          ∏ i : Fin (d + 1), 1 / ((N * (k.1 i.succ : ℕ) + a : ℝ) ^ (3 - deltaIdx c i.succ)) := by
      rw [← prod_mul_distrib]
      refine prod_le_prod₀ (fun i _ => div_nonneg (hα i.succ) (by positivity)) fun i _ => ?_
      rw [mul_one_div]
      exact div_le_div_of_nonneg_left (hα i.succ) (pow_pos (levelN_pos N ha1 _) _)
        (pow_le_pow_right₀ (one_le_levelN N ha1 _) (he i))
    have hnn1 : 0 ≤ α 0 / ((N * k₀ + a : ℝ) ^ e 0) := div_nonneg (hα 0) (by positivity)
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hsplit hnn1)
      (mul_le_mul_of_nonneg_left (hCw k) (by norm_num))
      (mul_nonneg (by norm_num) (prod_nonneg fun _ _ => wHash_nonneg N a _ _ _))
      (mul_nonneg hnn1 (mul_nonneg (prod_nonneg fun i _ => hα i.succ)
        (prod_nonneg fun _ _ => by positivity)))).trans (le_of_eq ?_)
    rw [Fin.prod_univ_succ (f := α)]; ring
  refine (sum_le_sum fun k _ => hterm k).trans ?_
  rw [← mul_sum, show (∑ k : AntitoneChain (d + 1) k₀,
      ∏ i : Fin (d + 1), 1 / ((N * (k.1 i.succ : ℕ) + a : ℝ) ^ (3 - deltaIdx c i.succ))) =
      tailKernelSum N a c k₀ from
    (Fintype.sum_equiv (antitoneChainTailEquiv (d + 1) k₀) _ _ (fun _ => rfl)).trans
      (sum_boundedAntitone_eq_tailKernelSum N a c k₀)]

/-- Lemma 3.3 (`main.tex:521-562`, for $d \ge 1$): for $1 \le a \le N$, $d \ge 1$,
$\boldsymbol{c} \in (\mathbb{N}\setminus\{2\})^d$ with $c_1 \ge 3$, and $\|z_j\| < 1$,
there exist $\varepsilon, p, q, C \in \mathbb{R}$ with $p > 1$ and $\varepsilon, C > 0$ such that
$$\|\widetilde{D}_{k_0}(\boldsymbol{c}; \boldsymbol{z})\|
  < \frac{C \log^q(Nk_0 + N + a)}{k_0^p + \varepsilon}$$
for all $k_0 \in \mathbb{N}$. -/
theorem lemma_3_3 {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) {d : ℕ} (hd : 1 ≤ d)
    (c : Fin d → ℕ) (hc : ∀ i, 1 ≤ c i ∧ c i ≠ 2) (hc0 : 3 ≤ c ⟨0, by omega⟩)
    (z : Fin (d + 1) → ℂ) (hz : ∀ j, ‖z j‖ < 1) :
    ∃ ε p q C : ℝ, 1 < p ∧ 0 < ε ∧ 0 < C ∧ ∀ k₀ : ℕ,
      ‖tildeD N a c z k₀‖ < C * (Real.log (N * k₀ + N + a : ℝ)) ^ q / ((k₀ : ℝ) ^ p + ε) := by
  cases d with
  | zero => omega
  | succ d =>
    have hc0' : 3 ≤ c 0 := hc0
    rcases prod_wHash_bound ha1 haN c with ⟨Cw, qw, hCw_pos, hCw⟩
    rcases tailKernelSum_bound ha1 haN c (fun i => (hc i).1) with ⟨Ct, hCt_pos, hCt⟩
    let α : Fin (d + 2) → ℝ := fun i => (1 - ‖z i‖ ^ 2)⁻¹
    have hα : ∀ i, 0 ≤ α i := fun i => inv_nonneg.mpr (by nlinarith [hz i, norm_nonneg (z i)])
    let C₀ : ℝ := 2 * (∏ i : Fin (d + 2), α i) * Cw * Ct
    have hC₀_pos : 0 < C₀ := mul_pos (mul_pos (mul_pos two_pos
      (prod_pos fun i _ => inv_pos.mpr (by nlinarith [hz i, norm_nonneg (z i)]))) hCw_pos) hCt_pos
    refine ⟨1, 2, ((qw + (d + 1) : ℕ) : ℝ), C₀ + 1, by norm_num, by norm_num, by linarith,
      fun k₀ => lt_succ_mul_log_div_sq_add_one ha1 haN hC₀_pos (qw + (d + 1)) k₀ ?_⟩
    have hδ0 : deltaIdx c 0 = 1 := by
      rw [deltaIdx_zero_of_succ, delta_of_two_le (by omega : 2 ≤ c 0)]
    have hsum_le : ‖tildeD N a c z k₀‖ ≤
        (2 * (∏ i : Fin (d + 2), α i) * Cw * (Real.log (N * k₀ + N + a : ℝ)) ^ qw /
            ((N * k₀ + a : ℝ) ^ (3 - deltaIdx c 0))) * tailKernelSum N a c k₀ := by
      refine (norm_sum_le _ _).trans ((sum_le_sum fun k _ => ?_).trans
        (sum_antitoneChain_prod_bound ha1 haN c k₀ α hα (fun i => 3 - deltaIdx c i)
          (fun _ => le_rfl) (hCw k₀)))
      rw [norm_mul, norm_prod, Complex.norm_of_nonneg (poch_div_nonneg ha1 haN _)]
      refine mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ => norm_nonneg _)
        fun i _ => ?_) (poch_div_nonneg ha1 haN _)
      rw [norm_mul, Complex.norm_of_nonneg (wHash_nonneg N a _ _ _)]
      exact mul_le_mul_of_nonneg_right (norm_zpow_div_sq_sub_sq_le N ha1 (k.1 i : ℕ)
        (deltaIdx_le_three c (fun j => (hc j).1) i) (hz i)) (wHash_nonneg N a _ _ _)
    have hct := hCt k₀; have hlog_pos := log_levelN_pos ha1 haN k₀
    rw [delta_of_two_le (by omega : 2 ≤ c 0), pow_zero, mul_one] at hct; rw [hδ0] at hsum_le
    refine (hsum_le.trans (mul_le_mul_of_nonneg_left hct (div_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg (by norm_num) (prod_nonneg fun i _ => hα i)) hCw_pos.le)
      (by positivity)) (by positivity)))).trans (le_of_eq ?_)
    dsimp only [C₀]; rw [pow_add]; ring

/-- Coefficient-extracted growth bound eq. (3.11) (`main.tex:608`): for $1 \le a \le N$,
$\boldsymbol{c} \in (\mathbb{N}\setminus\{2\})^d$, $\boldsymbol{b} \in \mathbb{N}_0^{d+1}$ with
$b_0 = 0 \implies c_1 \ge 3$ (when $d \ge 1$) and $d \ge 1 \lor b_0 \ge 1$, there exist
$\varepsilon, p, q, C \in \mathbb{R}$ with $p > 1$ and $\varepsilon, C > 0$ such that
$$|\widetilde{D}_{k_0}(\boldsymbol{c}; \boldsymbol{b})|
  < \frac{C \log^q(Nk_0 + N + a)}{k_0^p + \varepsilon}$$
for all $k_0 \in \mathbb{N}$. -/
theorem tildeDCoef_bound {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) {d : ℕ}
    (c : Fin d → ℕ) (hc : ∀ i, 1 ≤ c i ∧ c i ≠ 2) (b : Fin (d + 1) → ℕ)
    (hc1 : ∀ h : 0 < d, b 0 = 0 → 3 ≤ c ⟨0, h⟩) (hpos : 1 ≤ d ∨ 1 ≤ b 0) :
    ∃ ε p q C : ℝ, 1 < p ∧ 0 < ε ∧ 0 < C ∧ ∀ k₀ : ℕ,
      |tildeDCoef N a c b k₀| < C * (Real.log (N * k₀ + N + a : ℝ)) ^ q / ((k₀ : ℝ) ^ p + ε) := by
  cases d with
  | zero =>
    have hb0 : 1 ≤ b 0 := by rcases hpos with h | h <;> omega
    refine ⟨1, 2, ((0 : ℕ) : ℝ), 2 + 1, by norm_num, by norm_num, by norm_num, fun k₀ =>
      lt_succ_mul_log_div_sq_add_one ha1 haN (C₀ := 2) (by norm_num) 0 k₀ ?_⟩
    rw [pow_zero, mul_one]
    have huniq : AntitoneChain 0 k₀ ≃ Unit :=
      ⟨fun _ => (), fun _ => ⟨fun _ => ⟨k₀, Nat.lt_succ_self k₀⟩, fun _ _ _ => le_rfl, rfl⟩,
        fun k => Subtype.ext (funext fun i => by rw [Fin.eq_zero i]; exact Fin.ext k.2.2.symm),
        fun _ => rfl⟩
    have hsum : tildeDCoef N a c b k₀ = ∑ _ : Unit,
        ((ascPochhammer ℝ k₀).eval ((2 * a : ℝ) / N) / ((k₀.factorial : ℝ) * (N * k₀ + a : ℝ))) *
        (((-1 : ℝ) ^ (k₀ * 3) / ((N * k₀ + a : ℝ) ^ (2 * b 0 + 3 - 3))) * 2) :=
      Fintype.sum_equiv huniq _ _ fun k => by
        rw [Fin.prod_univ_one, show Fin.last 0 = (0 : Fin 1) from rfl, k.2.2, deltaIdx_d_zero,
          show prevIndex k 0 = -1 from rfl, wHash_neg_one]
    rw [hsum]; simp only [univ_unique, PUnit.default_eq_unit, sum_singleton, Nat.add_sub_cancel]
    rw [abs_mul, abs_of_nonneg (poch_div_nonneg ha1 haN k₀), abs_mul, abs_div, abs_pow, abs_neg,
      abs_one, one_pow, abs_pow, abs_of_nonneg (levelN_pos N ha1 k₀).le,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hpow := pow_le_pow_right₀ (one_le_levelN N ha1 k₀) (show 2 ≤ 2 * b 0 by omega)
    exact (mul_le_mul (poch_div_factorial_mul_le_one ha1 haN k₀)
      (mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity) hpow) (by norm_num))
      (by positivity) zero_le_one).trans (le_of_eq (by ring))
  | succ d =>
    rcases prod_wHash_bound ha1 haN c with ⟨Cw, qw, hCw_pos, hCw⟩
    rcases tailKernelSum_bound ha1 haN c (fun i => (hc i).1) with ⟨Ct, hCt_pos, hCt⟩
    let C₀ : ℝ := 2 * Cw * Ct
    have hC₀_pos : 0 < C₀ := by positivity
    refine ⟨1, 2, ((qw + (d + 1) : ℕ) : ℝ), C₀ + 1, by norm_num, by norm_num, by linarith,
      fun k₀ => lt_succ_mul_log_div_sq_add_one ha1 haN hC₀_pos (qw + (d + 1)) k₀ ?_⟩
    have hlog_pos := log_levelN_pos ha1 haN k₀
    have hsum_le : |tildeDCoef N a c b k₀| ≤
        (2 * Cw * (Real.log (N * k₀ + N + a : ℝ)) ^ qw /
            ((N * k₀ + a : ℝ) ^ (2 * b 0 + 3 - deltaIdx c 0))) * tailKernelSum N a c k₀ := by
      have hmain := sum_antitoneChain_prod_bound ha1 haN c k₀ (fun _ => 1) (fun _ => zero_le_one)
        (fun i => 2 * b i + 3 - deltaIdx c i) (fun i => by omega) (hCw k₀)
      simp only [prod_const_one, mul_one] at hmain
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k _ => ?_).trans hmain)
      rw [abs_mul, abs_prod, abs_of_nonneg (poch_div_nonneg ha1 haN _)]
      refine le_of_eq (congrArg _ (prod_congr rfl fun i _ => ?_))
      rw [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
        abs_of_nonneg (by positivity), abs_of_nonneg (wHash_nonneg N a _ _ _)]
    have hdelta0 : deltaIdx c 0 = 1 + delta (c 0) := deltaIdx_zero_of_succ c
    have hratio : (k₀ + 1 : ℝ) ^ delta (c 0) / ((N * k₀ + a : ℝ) ^ (2 * b 0 + 3 - deltaIdx c 0)) ≤
        1 / (N * k₀ + a : ℝ) ^ 2 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (delta_le_one_of_pos (hc 0).1) with h0 | h1
      · rw [h0, pow_zero]
        exact one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_right₀ (one_le_levelN N ha1 k₀) (by omega))
      · have hb0_pos : 1 ≤ b 0 := by
          by_contra hb0_zero
          have h3 : 3 ≤ c 0 := hc1 (Nat.succ_pos d) (by omega)
          have : delta (c 0) = 0 := delta_of_two_le (by omega); omega
        rw [h1, pow_one]
        refine (div_le_div₀ (levelN_pos N ha1 k₀).le (cast_add_one_le_levelN ha1 haN k₀)
          (pow_pos (levelN_pos N ha1 k₀) 3)
          (pow_le_pow_right₀ (one_le_levelN N ha1 k₀) (by omega))).trans (le_of_eq ?_)
        have hne := (levelN_pos N ha1 k₀).ne'; field_simp [hne]
    have h1 := (hsum_le.trans (mul_le_mul_of_nonneg_left (hCt k₀) (by positivity))).trans
      (le_of_eq (by dsimp only [C₀]; rw [pow_add]; ring) :
        _ ≤ C₀ * (Real.log (N * k₀ + N + a : ℝ)) ^ (qw + (d + 1)) *
          ((k₀ + 1 : ℝ) ^ delta (c 0) / ((N * k₀ + a : ℝ) ^ (2 * b 0 + 3 - deltaIdx c 0))))
    exact (h1.trans (mul_le_mul_of_nonneg_left hratio (by positivity))).trans (le_of_eq (by ring))

private theorem summable_log_rpow_div_rpow_add_aux {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N)
    {ε p q : ℝ} (hp : 1 < p) (hε : 0 < ε) :
    Summable (fun k : ℕ => (Real.log (N * k + N + a : ℝ)) ^ q / ((k : ℝ) ^ p + ε)) := by
  let r : ℝ := (p - 1) / 2
  have hr : 0 < r := by dsimp only [r]; linarith
  have hpr : 1 < p - r := by dsimp only [r]; linarith
  have hlim : Tendsto (fun k : ℕ => (N * k + N + a : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun k : ℕ => by
      have : 1 ≤ N := le_trans ha1 haN; exact_mod_cast (by nlinarith : k ≤ N * k + N + a))
      tendsto_natCast_atTop_atTop
  have hev_log : ∀ᶠ k : ℕ in atTop,
      (Real.log (N * k + N + a : ℝ)) ^ q ≤ (N * k + N + a : ℝ) ^ r := by
    filter_upwards [((isLittleO_log_rpow_rpow_atTop q hr).comp_tendsto hlim).bound one_pos]
      with k hk
    dsimp only [Function.comp_apply] at hk
    rwa [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (log_levelN_pos ha1 haN k).le q),
      Real.norm_of_nonneg (by positivity)] at hk
  refine Summable.of_norm_bounded_eventually (g := fun k : ℕ =>
      ((2 * N + a : ℝ) ^ r) * ((k : ℝ) ^ (p - r))⁻¹)
    ((Real.summable_nat_rpow_inv.mpr hpr).mul_left ((2 * N + a : ℝ) ^ r)) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hev_log, eventually_ge_atTop 1] with k hk hk1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hden_pos : 0 < (k : ℝ) ^ p + ε := by positivity
  rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg (log_levelN_pos ha1 haN k).le q)
    hden_pos.le)]
  have hlin : (N * k + N + a : ℝ) ≤ (2 * N + a : ℝ) * (k : ℝ) := by
    exact_mod_cast (by nlinarith : N * k + N + a ≤ (2 * N + a) * k)
  refine ((div_le_div_of_nonneg_right hk hden_pos.le).trans
    (div_le_div₀ (by positivity) (Real.rpow_le_rpow (by positivity) hlin hr.le)
      (Real.rpow_pos_of_pos hk_pos p) (by linarith))).trans (le_of_eq ?_)
  rw [Real.mul_rpow (by positivity) hk_pos.le, Real.rpow_sub hk_pos, inv_div]; ring

/-- Absolute summability of $\widetilde{D}_{k_0}(\boldsymbol{c}; \boldsymbol{z})$ over
$k_0 \in \mathbb{N}$ for $d \ge 1$. -/
theorem summable_norm_tildeD {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) {d : ℕ} (hd : 1 ≤ d)
    (c : Fin d → ℕ) (hc : ∀ i, 1 ≤ c i ∧ c i ≠ 2) (hc0 : 3 ≤ c ⟨0, by omega⟩)
    (z : Fin (d + 1) → ℂ) (hz : ∀ j, ‖z j‖ < 1) :
    Summable (fun k₀ : ℕ => ‖tildeD N a c z k₀‖) := by
  rcases lemma_3_3 ha1 haN hd c hc hc0 z hz with ⟨ε, p, q, C, hp, hε, _, hbound⟩
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun k₀ => by simpa [mul_div_assoc] using (hbound k₀).le)
    ((summable_log_rpow_div_rpow_add_aux ha1 haN hp hε (q := q)).mul_left C)

/-- Absolute summability of $\widetilde{D}_{k_0}(\boldsymbol{c}; \boldsymbol{b})$ over
$k_0 \in \mathbb{N}$ for $d \ge 1 \lor b_0 \ge 1$. -/
theorem summable_abs_tildeDCoef {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) {d : ℕ}
    (c : Fin d → ℕ) (hc : ∀ i, 1 ≤ c i ∧ c i ≠ 2) (b : Fin (d + 1) → ℕ)
    (hc1 : ∀ h : 0 < d, b 0 = 0 → 3 ≤ c ⟨0, h⟩) (hpos : 1 ≤ d ∨ 1 ≤ b 0) :
    Summable (fun k₀ : ℕ => |tildeDCoef N a c b k₀|) := by
  rcases tildeDCoef_bound ha1 haN c hc b hc1 hpos with ⟨ε, p, q, C, hp, hε, _, hbound⟩
  exact Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
    (fun k₀ => by simpa [mul_div_assoc] using (hbound k₀).le)
    ((summable_log_rpow_div_rpow_add_aux ha1 haN hp hε (q := q)).mul_left C)

end Papers.arxiv_2305_14031
