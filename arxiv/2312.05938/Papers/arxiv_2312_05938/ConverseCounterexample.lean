module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K Vishnu Namboothiri, Vinod Sivadasan, "A
   reciprocity theorem for the Cohen-Ramanujan sums and its application to Cohen-Ramanujan
   expansions in the second variable", arXiv:2312.05938, https://arxiv.org/abs/2312.05938.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_05938.BertrandBlocks
public import Papers.arxiv_2312_05938.DirectExpansions

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Counterexamples to the Literal Converse and Hardy–Wright Inversion (`main.tex:125-126, 237-239`)

This module disproves the literal Converse Theorem at `main.tex:237-239` (whose sharp repair under
`HasDoubleAbsConv s b` is proved in `Papers.arxiv-2312.05938.DirectExpansions`) and the literal
Hardy–Wright Theorem 270 restatement at `main.tex:125-126` omitting double absolute summability:

> "Suppose that $f$ has a series representation as in (`eq:muk-fk`) with
> $\sum_{k=1}^\infty b(k^s) < \infty$ and $b(n) = 0$ if $n \neq (\overline{n})^s$. Then $b(k^s)$
> is given by (`eq:bk-defn`)."

## Construction

Using the Bertrand prime blocks $N_m = \prod_{j=0}^{2m+2} p_{m,j}$ and cutoffs
$X_m = p_{m,2m+2}^{m+1}$ from `Papers.arxiv-2312.05938.BertrandBlocks`, we set $b(1) = 1$,
$b(N_m^s) = (m + 1)^{-2}$, and $b(n) = 0$ otherwise. This gives nonnegative real coefficients with
$\sum_{k=1}^\infty \|b(k^s)\| < \infty$ and $b(n) = 0$ off $(\overline{n})^s$, an absolutely
convergent $CR$-type expansion `ceF s`, and `ceA s = crDualCoeff s (ceF s)`, yet the inversion
series $\sum_{n=1}^\infty \mu(n)\, a(n^s)$ diverges (with unbounded ordered partial sums) because
partial sums up to $X_m$ contain the oscillating term
$\frac{(-1)^{m+1}}{(m + 1)^2} \binom{2m + 2}{m + 1}$. Setting $s = 1$ also refutes the literal
Hardy–Wright infinite Möbius inversion restatement without `HasDoubleProductSummable`.

## Main declarations

- `not_crExpansion_converse_literal`: refutation of the literal Converse Theorem
  (`main.tex:237-239`) for every $s \ge 1$, retaining absolute convergence $\sum_k \|b(k^s)\| <
  \infty$, nonnegativity of $b$, and `eq:fk-defn` for all $k \ge 1$.
- `not_hardy_wright_inversion_literal`: refutation of the literal Hardy–Wright Theorem 270
  restatement (`main.tex:125-126`) omitting double absolute summability.

## Source correspondence (`main.tex`)

- Hardy–Wright Theorem 270 restatement (`main.tex:125-126`): `not_hardy_wright_inversion_literal`.
- Converse theorem (`main.tex:237-239`): `not_crExpansion_converse_literal`.
-/

public section

namespace Papers.arxiv_2312_05938

open PaperLib
open scoped ArithmeticFunction.Moebius

/-! ### Counterexample Sequence and Divergence Proof -/

section CounterexampleConstruction

private noncomputable def ceBReal (s n : ℕ) : ℝ := by
  classical
  exact if n = 1 then 1
    else if h : ∃ m : ℕ, n = blockNum m ^ s then 1 / ((Classical.choose h + 1 : ℝ) ^ 2)
    else 0

private noncomputable def ceB (s n : ℕ) : ℂ :=
  (ceBReal s n : ℂ)

private lemma ceBReal_nonneg (s n : ℕ) : 0 ≤ ceBReal s n := by
  dsimp only [ceBReal]
  split_ifs
  · exact zero_le_one
  · positivity
  · exact le_rfl

private lemma ceBReal_one (s : ℕ) : ceBReal s 1 = 1 := by
  dsimp only [ceBReal]
  exact ite_eq_left rfl

private lemma ceB_one (s : ℕ) : ceB s 1 = 1 := by
  simp [ceB, ceBReal_one]

private lemma ceB_blockNum_pow {s : ℕ} (hs : 1 ≤ s) (m : ℕ) :
    ceB s (blockNum m ^ s) = 1 / ((m + 1 : ℂ) ^ 2) := by
  have hge2 : 2 ≤ blockNum m ^ s := by
    calc
      2 ≤ blockNum m := two_le_blockNum m
      _ = blockNum m ^ 1 := (pow_one _).symm
      _ ≤ blockNum m ^ s := Nat.pow_le_pow_right (blockNum_pos m) hs
  have hne1 : blockNum m ^ s ≠ 1 := by omega
  have hex : ∃ k : ℕ, blockNum m ^ s = blockNum k ^ s := ⟨m, rfl⟩
  have hchoose : Classical.choose hex = m := by
    have heq := Classical.choose_spec hex
    exact (blockNum_strictMono.injective (Nat.pow_left_injective (by omega) heq)).symm
  dsimp only [ceB, ceBReal]
  rw [ite_eq_right hne1, dite_eq_left hex, hchoose]
  push_cast
  rfl

private lemma ceB_eq_zero_of_ne {s n : ℕ} (hn1 : n ≠ 1) (hno : ¬ ∃ m : ℕ, n = blockNum m ^ s) :
    ceB s n = 0 := by
  dsimp only [ceB, ceBReal]
  rw [ite_eq_right hn1, dite_eq_right hno, Complex.ofReal_zero]

private lemma ceB_eq_zero_of_ne_core_pow {s : ℕ} (hs : 1 ≤ s) {n : ℕ}
    (hn : n ≠ core n ^ s) : ceB s n = 0 := by
  by_cases hn1 : n = 1
  · exfalso; subst hn1; simp at hn
  · by_cases hex : ∃ m : ℕ, n = blockNum m ^ s
    · exfalso
      obtain ⟨m, rfl⟩ := hex
      exact hn ((pow_eq_core_pow_iff hs).mpr (blockNum_squarefree m))
    · exact ceB_eq_zero_of_ne hn1 hex

private lemma summable_inv_nat_succ_sq :
    Summable (fun m : ℕ ↦ 1 / ((m + 1 : ℝ) ^ 2)) := by
  have h := (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num : 1 < 2)
  exact (h.comp_injective Nat.succ_injective).congr fun m ↦ by simp

private lemma summable_norm_ceB_pow {s : ℕ} (hs : 1 ≤ s) :
    Summable (fun k : ℕ ↦ ‖ceB s ((k + 1) ^ s)‖) := by
  classical
  let g : ℕ → ℝ := fun k ↦
    if h : ∃ m : ℕ, k + 1 = blockNum m then 1 / ((Classical.choose h + 1 : ℝ) ^ 2) else 0
  have heq : (fun k : ℕ ↦ ‖ceB s ((k + 1) ^ s)‖) =
      fun k ↦ (if k = 0 then (1 : ℝ) else 0) + g k := by
    ext k
    rw [ceB, Complex.norm_real, Real.norm_of_nonneg (ceBReal_nonneg s ((k + 1) ^ s))]
    rcases eq_or_ne k 0 with rfl | hk0
    · have hno : ¬ ∃ m : ℕ, 0 + 1 = blockNum m := fun ⟨m, hm⟩ ↦ by
        have h2 := two_le_blockNum m; omega
      rw [zero_add, one_pow, ceBReal_one, ite_eq_left rfl]
      dsimp only [g]
      rw [dite_eq_right hno, add_zero]
    · have hkpow_ne1 : (k + 1) ^ s ≠ 1 := by
        have h2 : 2 ≤ (k + 1) ^ s :=
          (by omega : 2 ≤ k + 1).trans (Nat.le_self_pow (by omega : s ≠ 0) (k + 1))
        omega
      by_cases hex : ∃ m : ℕ, k + 1 = blockNum m
      · obtain ⟨m, hm⟩ := hex
        have hex_pow : ∃ m' : ℕ, (k + 1) ^ s = blockNum m' ^ s := ⟨m, by rw [hm]⟩
        have hc1 : Classical.choose hex_pow = m := by
          have h1 := Classical.choose_spec hex_pow
          exact blockNum_strictMono.injective
            ((Nat.pow_left_injective (by omega) h1).symm.trans hm)
        have hex' : ∃ m' : ℕ, k + 1 = blockNum m' := ⟨m, hm⟩
        have hc2 : Classical.choose hex' = m :=
          blockNum_strictMono.injective ((Classical.choose_spec hex').symm.trans hm)
        dsimp only [ceBReal, g]
        rw [ite_eq_right hkpow_ne1, dite_eq_left hex_pow, ite_eq_right hk0, zero_add,
          dite_eq_left hex', hc1, hc2]
      · have hno_pow : ¬ ∃ m : ℕ, (k + 1) ^ s = blockNum m ^ s := fun ⟨m, hm⟩ ↦
          hex ⟨m, Nat.pow_left_injective (by omega) hm⟩
        dsimp only [ceBReal, g]
        rw [ite_eq_right hkpow_ne1, dite_eq_right hno_pow, ite_eq_right hk0, zero_add,
          dite_eq_right hex]
  rw [heq]
  have h1 : Summable (fun k : ℕ ↦ if k = 0 then (1 : ℝ) else 0) :=
    (hasSum_ite_eq 0 (1 : ℝ)).summable
  let φ : ℕ → ℕ := fun m ↦ blockNum m - 1
  have hφ_inj : Function.Injective φ := fun m₁ m₂ h ↦ by
    have h1 := two_le_blockNum m₁
    have h2 := two_le_blockNum m₂
    dsimp only [φ] at h
    exact blockNum_strictMono.injective (by omega)
  have hnot_range : ∀ k : ℕ, k ∉ Set.range φ → g k = 0 := by
    intro k hk
    by_cases hex : ∃ m : ℕ, k + 1 = blockNum m
    · obtain ⟨m, hm⟩ := hex
      exact False.elim (hk ⟨m, by dsimp only [φ]; omega⟩)
    · dsimp only [g]
      exact dite_eq_right hex
  have h2 : Summable g := by
    rw [← hφ_inj.summable_iff hnot_range]
    refine summable_inv_nat_succ_sq.congr fun m ↦ ?_
    dsimp only [Function.comp_def, φ, g]
    have h2m := two_le_blockNum m
    have hex : ∃ m' : ℕ, blockNum m - 1 + 1 = blockNum m' := ⟨m, by omega⟩
    have hc : Classical.choose hex = m :=
      blockNum_strictMono.injective ((Classical.choose_spec hex).symm.trans (by omega))
    rw [dite_eq_left hex, hc]
  exact h1.add h2

private noncomputable def ceF (s k : ℕ) : ℂ :=
  (μ (core k) : ℂ) * ∑' n : ℕ, ceB s ((n + 1) ^ s) *
    Complex.cohenRamanujanSum s (core k) (((n + 1) ^ s : ℕ) : ℤ)

private noncomputable def ceA (s : ℕ) : ℕ → ℂ :=
  crDualCoeff s (ceF s)

private lemma ceF_crSeries_eq {s : ℕ} (hs : 1 ≤ s) {k : ℕ} (hk : Squarefree k) :
    Summable (fun n : ℕ ↦
        ‖ceB s ((n + 1) ^ s) * Complex.cohenRamanujanSum s k (((n + 1) ^ s : ℕ) : ℤ)‖) ∧
      (μ k : ℂ) * ceF s k =
        ∑' n : ℕ, ceB s ((n + 1) ^ s) *
          Complex.cohenRamanujanSum s k (((n + 1) ^ s : ℕ) : ℤ) := by
  have hb_abs := summable_norm_ceB_pow hs
  have hsumm : Summable (fun n : ℕ ↦
      ‖ceB s ((n + 1) ^ s) * Complex.cohenRamanujanSum s k (((n + 1) ^ s : ℕ) : ℤ)‖) := by
    refine (hb_abs.mul_left (k ^ s : ℝ)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [norm_mul, mul_comm (k ^ s : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    simpa only [Nat.cast_pow] using
      Complex.norm_cohenRamanujanSum_le s k (((n + 1) ^ s : ℕ) : ℤ)
  refine ⟨hsumm, ?_⟩
  have hmu_sq : (μ k : ℂ) * (μ k : ℂ) = 1 := by
    have h : μ k * μ k = 1 := by
      simpa only [sq] using ArithmeticFunction.moebius_sq_eq_one_of_squarefree hk
    exact_mod_cast h
  dsimp only [ceF]
  rw [core_eq_self_of_squarefree hk, ← mul_assoc, hmu_sq, one_mul]

private lemma ceF_eq_sum_divisors_tail {s : ℕ} (hs : 1 ≤ s) {r : ℕ} (hr : Squarefree r) :
    ceF s r = ∑ d ∈ r.divisors, ((d ^ s : ℕ) : ℂ) * (μ d : ℂ) *
      ∑' m : ℕ, ceB s (((m + 1) * d) ^ s) := by
  have hb_abs := summable_norm_ceB_pow hs
  have hsumm_d : ∀ d ∈ r.divisors, Summable (fun n : ℕ ↦
      if d ∣ n + 1 then ((d ^ s : ℕ) : ℂ) * (μ d : ℂ) * ceB s ((n + 1) ^ s) else 0) := by
    intro d _
    refine Summable.of_norm ((hb_abs.mul_left ‖((d ^ s : ℕ) : ℂ) * (μ d : ℂ)‖).of_nonneg_of_le
      (fun _ ↦ norm_nonneg (_ : ℂ)) fun n ↦ ?_)
    by_cases hdvd : d ∣ n + 1
    · rw [ite_eq_left hdvd, norm_mul]
    · rw [ite_eq_right hdvd, norm_zero]
      positivity
  have hcr := (ceF_crSeries_eq hs hr).2
  have hmu_sq : (μ r : ℂ) * (μ r : ℂ) = 1 := by
    have h : μ r * μ r = 1 := by
      simpa only [sq] using ArithmeticFunction.moebius_sq_eq_one_of_squarefree hr
    exact_mod_cast h
  calc
    ceF s r = (μ r : ℂ) * ((μ r : ℂ) * ceF s r) := by rw [← mul_assoc, hmu_sq, one_mul]
    _ = (μ r : ℂ) * ∑' n : ℕ, ceB s ((n + 1) ^ s) *
          Complex.cohenRamanujanSum s r (((n + 1) ^ s : ℕ) : ℤ) := by rw [hcr]
    _ = ∑' n : ℕ, ceB s ((n + 1) ^ s) *
          ((μ r : ℂ) * Complex.cohenRamanujanSum s r (((n + 1) ^ s : ℕ) : ℤ)) := by
        rw [← tsum_mul_left]
        refine tsum_congr fun n ↦ by ring
    _ = ∑' n : ℕ, ceB s ((n + 1) ^ s) *
          ∑ d ∈ r.divisors.filter (· ∣ n + 1), ((d ^ s : ℕ) : ℂ) * (μ d : ℂ) := by
        refine tsum_congr fun n ↦ ?_
        rw [sum_divisors_core_pow_eval hs hr]
    _ = ∑' n : ℕ, ∑ d ∈ r.divisors,
          (if d ∣ n + 1 then ((d ^ s : ℕ) : ℂ) * (μ d : ℂ) * ceB s ((n + 1) ^ s) else 0) := by
        refine tsum_congr fun n ↦ ?_
        rw [Finset.mul_sum, ← Finset.sum_filter]
        refine Finset.sum_congr rfl fun d _ ↦ mul_comm _ _
    _ = ∑ d ∈ r.divisors, ∑' n : ℕ,
          (if d ∣ n + 1 then ((d ^ s : ℕ) : ℂ) * (μ d : ℂ) * ceB s ((n + 1) ^ s) else 0) :=
        Summable.tsum_finsetSum hsumm_d
    _ = ∑ d ∈ r.divisors, ((d ^ s : ℕ) : ℂ) * (μ d : ℂ) *
          ∑' m : ℕ, ceB s (((m + 1) * d) ^ s) := by
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        have hpull : (fun n : ℕ ↦
              if d ∣ n + 1 then ((d ^ s : ℕ) : ℂ) * (μ d : ℂ) * ceB s ((n + 1) ^ s) else 0) =
            fun n : ℕ ↦ ((d ^ s : ℕ) : ℂ) * (μ d : ℂ) *
              (if d ∣ n + 1 then ceB s ((n + 1) ^ s) else 0) := by
          ext n; split_ifs <;> ring
        rw [tsum_congr fun n ↦ congrFun hpull n, tsum_mul_left,
          tsum_ite_dvd_eq (h := fun x ↦ ceB s (x ^ s)) (Nat.pos_of_mem_divisors hd)]

private lemma ceA_pow_of_squarefree {s : ℕ} (hs : 1 ≤ s) {d : ℕ} (hd : Squarefree d) :
    ceA s (d ^ s) = ∑' m : ℕ, ceB s (((m + 1) * d) ^ s) := by
  let a' : ℕ → ℂ := fun k ↦
    if k ≠ 0 ∧ k = core k ^ s then ∑' m : ℕ, ceB s (((m + 1) * core k) ^ s) else 0
  have ha0 : a' 0 = 0 := by simp [a']
  have ha_supp : ∀ k : ℕ, 1 ≤ k → k ≠ core k ^ s → a' k = 0 := fun k _ hk ↦ by
    dsimp only [a']
    exact ite_eq_right fun h ↦ hk h.2
  have hf_rec : ∀ r : ℕ, Squarefree r →
      ceF s r = ∑ e ∈ r.divisors, ((e ^ s : ℕ) : ℂ) * (μ e : ℂ) * a' (e ^ s) := by
    intro r hr
    rw [ceF_eq_sum_divisors_tail hs hr]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have he_sq := hr.squarefree_of_dvd (Nat.dvd_of_mem_divisors he)
    have hcore : core (e ^ s) = e := by rw [core_pow e hs, core_eq_self_of_squarefree he_sq]
    have hne : e ^ s ≠ 0 := pow_ne_zero s he_sq.ne_zero
    dsimp only [a']
    rw [ite_eq_left ⟨hne, by rw [hcore]⟩, hcore]
  have huniq := crDualCoeff_unique hs ha0 ha_supp hf_rec (d ^ s)
  have hcore : core (d ^ s) = d := by rw [core_pow d hs, core_eq_self_of_squarefree hd]
  have hne : d ^ s ≠ 0 := pow_ne_zero s hd.ne_zero
  have ha' : a' (d ^ s) = ∑' m : ℕ, ceB s (((m + 1) * d) ^ s) := by
    dsimp only [a']
    rw [ite_eq_left ⟨hne, by rw [hcore]⟩, hcore]
  exact huniq.symm.trans ha'

private lemma ceF_eq_sum_divisors_ceA {s : ℕ} (hs : 1 ≤ s) {k : ℕ} (hk : 1 ≤ k) :
    ceF s k = ∑ d ∈ k.divisors, ((d ^ s : ℕ) : ℂ) * (μ d : ℂ) * ceA s (d ^ s) := by
  have hcore_eq : ceF s k = ceF s (core k) := by
    simp only [ceF, core_core]
  rw [hcore_eq, ← sum_divisors_crDualCoeff hs (ceF s) (squarefree_core k)]
  change ∑ d ∈ (core k).divisors, ((d ^ s : ℕ) : ℂ) * (μ d : ℂ) * ceA s (d ^ s) =
    ∑ d ∈ k.divisors, ((d ^ s : ℕ) : ℂ) * (μ d : ℂ) * ceA s (d ^ s)
  have hsub : (core k).divisors ⊆ k.divisors := by
    intro d hd
    rw [Nat.mem_divisors] at hd ⊢
    exact ⟨hd.1.trans (core_dvd k), by omega⟩
  refine Finset.sum_subset hsub fun d hd hnot ↦ ?_
  have hnsq : ¬ Squarefree d := fun hsq ↦ by
    apply hnot
    exact Nat.mem_divisors.mpr
      ⟨(dvd_core_iff_of_squarefree hsq hk).mpr (Nat.mem_divisors.mp hd).1, core_ne_zero k⟩
  simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]

private lemma ceA_pow_of_dvd_blockNum {s j d : ℕ} (hs : 1 ≤ s) (hd1 : 1 < d)
    (hdsq : Squarefree d) (hdvd : d ∣ blockNum j) :
    ceA s (d ^ s) = 1 / ((j + 1 : ℂ) ^ 2) := by
  rw [ceA_pow_of_squarefree hs hdsq]
  set m₀ := blockNum j / d - 1
  have hm₀_pos : 1 ≤ blockNum j / d :=
    Nat.div_pos (Nat.le_of_dvd (blockNum_pos j) hdvd) (by omega)
  have hm₀_eq : (m₀ + 1) * d = blockNum j := by
    dsimp only [m₀]
    rw [Nat.sub_add_cancel hm₀_pos, Nat.div_mul_cancel hdvd]
  have hfun : (fun m : ℕ ↦ ceB s (((m + 1) * d) ^ s)) =
      fun m ↦ if m = m₀ then 1 / ((j + 1 : ℂ) ^ 2) else 0 := by
    ext m
    split_ifs with hm
    · subst hm
      rw [hm₀_eq, ceB_blockNum_pow hs j]
    · have hne1 : ((m + 1) * d) ^ s ≠ 1 := by
        have hgt : 1 < ((m + 1) * d) ^ s := by
          calc
            1 < d := hd1
            _ ≤ (m + 1) * d := Nat.le_mul_of_pos_left d (by omega)
            _ ≤ ((m + 1) * d) ^ s := Nat.le_self_pow (by omega : s ≠ 0) _
        omega
      have hno : ¬ ∃ j' : ℕ, ((m + 1) * d) ^ s = blockNum j' ^ s := by
        rintro ⟨j', hj'⟩
        have hmul_eq : (m + 1) * d = blockNum j' := Nat.pow_left_injective (by omega) hj'
        have hdj' : d ∣ blockNum j' := ⟨m + 1, by rw [mul_comm, hmul_eq]⟩
        have hj'_eq : j' = j := by
          by_contra hne
          have hcop := blockNum_coprime_of_ne hne
          have hd1' : d ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd hdj' hdvd
          have hd_le1 := Nat.le_of_dvd zero_lt_one hd1'
          omega
        subst hj'_eq
        have hm_eq : (m + 1) * d = (m₀ + 1) * d := hmul_eq.trans hm₀_eq.symm
        exact hm (Nat.succ_inj.mp (Nat.eq_of_mul_eq_mul_right (by omega) hm_eq))
      exact ceB_eq_zero_of_ne hne1 hno
  rw [hfun, tsum_ite_eq]

private lemma ceA_pow_of_not_dvd_blockNum {s d : ℕ} (hs : 1 ≤ s) (hd1 : 1 < d)
    (hdsq : Squarefree d) (hno : ∀ j : ℕ, ¬ d ∣ blockNum j) :
    ceA s (d ^ s) = 0 := by
  rw [ceA_pow_of_squarefree hs hdsq]
  have hfun : (fun m : ℕ ↦ ceB s (((m + 1) * d) ^ s)) = fun _ ↦ 0 := by
    ext m
    have hne1 : ((m + 1) * d) ^ s ≠ 1 := by
      have hgt : 1 < ((m + 1) * d) ^ s := by
        calc
          1 < d := hd1
          _ ≤ (m + 1) * d := Nat.le_mul_of_pos_left d (by omega)
          _ ≤ ((m + 1) * d) ^ s := Nat.le_self_pow (by omega : s ≠ 0) _
      omega
    have hno' : ¬ ∃ j : ℕ, ((m + 1) * d) ^ s = blockNum j ^ s := by
      rintro ⟨j, hj⟩
      have hmul_eq : (m + 1) * d = blockNum j := Nat.pow_left_injective (by omega) hj
      exact hno j ⟨m + 1, by rw [mul_comm, hmul_eq]⟩
    exact ceB_eq_zero_of_ne hne1 hno'
  rw [hfun, tsum_zero]

private lemma partial_sum_eval {s : ℕ} (hs : 1 ≤ s) (m : ℕ) :
    ∑ n ∈ Finset.range (blockCutoff m), (μ (n + 1) : ℂ) * ceA s ((n + 1) ^ s) =
      ceA s 1 - (∑ j ∈ Finset.range (m + 1), (1 : ℂ) / ((j + 1 : ℂ) ^ 2)) +
        (-1 : ℂ) ^ (m + 1) * (((2 * m + 2).choose (m + 1) : ℕ) : ℂ) /
          ((m + 1 : ℂ) ^ 2) := by
  have hshift :
      ∑ n ∈ Finset.range (blockCutoff m), (μ (n + 1) : ℂ) * ceA s ((n + 1) ^ s) =
        ∑ d ∈ Finset.Icc 1 (blockCutoff m), (μ d : ℂ) * ceA s (d ^ s) := by
    refine Finset.sum_bij (fun n _ ↦ n + 1) ?_ ?_ ?_ ?_
    · intro n hn
      rw [Finset.mem_range] at hn
      exact Finset.mem_Icc.mpr ⟨by omega, hn⟩
    · intro _ _ _ _ h; omega
    · intro d hd
      rw [Finset.mem_Icc] at hd
      exact ⟨d - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro _ _; rfl
  have h1cut : 1 ≤ blockCutoff m := one_le_blockCutoff m
  have hIcc_split :
      ∑ d ∈ Finset.Icc 1 (blockCutoff m), (μ d : ℂ) * ceA s (d ^ s) =
        ceA s 1 + ∑ d ∈ Finset.Icc 2 (blockCutoff m), (μ d : ℂ) * ceA s (d ^ s) := by
    have h1mem : (1 : ℕ) ∈ Finset.Icc 1 (blockCutoff m) := Finset.mem_Icc.mpr ⟨le_rfl, h1cut⟩
    have herase : (Finset.Icc 1 (blockCutoff m)).erase 1 = Finset.Icc 2 (blockCutoff m) := by
      ext d
      simp only [Finset.mem_erase, Finset.mem_Icc]
      omega
    have hadd := Finset.add_sum_erase (Finset.Icc 1 (blockCutoff m))
      (fun d ↦ (μ d : ℂ) * ceA s (d ^ s)) h1mem
    rw [herase, ArithmeticFunction.moebius_apply_one, Int.cast_one, one_pow, one_mul] at hadd
    exact hadd.symm
  let F : ℕ → Finset ℕ := fun j ↦
    (blockNum j).divisors.filter (fun d ↦ 1 < d ∧ d ≤ blockCutoff m)
  have hdisj : Set.PairwiseDisjoint (Finset.range (m + 1) : Set ℕ) F := by
    intro j₁ _ j₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro d hd₁ hd₂
    simp only [F, Finset.mem_filter, Nat.mem_divisors] at hd₁ hd₂
    have hcop := blockNum_coprime_of_ne hne
    have hd1 : d ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd hd₁.1.1 hd₂.1.1
    have hd_le := Nat.le_of_dvd zero_lt_one hd1
    omega
  have hsub_union : (Finset.range (m + 1)).biUnion F ⊆ Finset.Icc 2 (blockCutoff m) := by
    intro d hd
    rw [Finset.mem_biUnion] at hd
    obtain ⟨j, _, hdj⟩ := hd
    simp only [F, Finset.mem_filter] at hdj
    exact Finset.mem_Icc.mpr ⟨hdj.2.1, hdj.2.2⟩
  have hzero_out : ∀ d ∈ Finset.Icc 2 (blockCutoff m),
      d ∉ (Finset.range (m + 1)).biUnion F → (μ d : ℂ) * ceA s (d ^ s) = 0 := by
    intro d hd hnot
    rw [Finset.mem_Icc] at hd
    by_cases hsq : Squarefree d
    · have hno : ∀ j : ℕ, ¬ d ∣ blockNum j := by
        intro j hdvd
        by_cases hjm : j < m + 1
        · exact hnot (Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hjm,
            Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, (blockNum_pos j).ne'⟩,
              by omega, hd.2⟩⟩)
        · exact not_dvd_blockNum_of_gt (by omega) (by omega) hd.2 hdvd
      rw [ceA_pow_of_not_dvd_blockNum hs (by omega) hsq hno, mul_zero]
    · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq, Int.cast_zero, zero_mul]
  have hsum_biUnion :
      ∑ d ∈ Finset.Icc 2 (blockCutoff m), (μ d : ℂ) * ceA s (d ^ s) =
        ∑ j ∈ Finset.range (m + 1),
          ∑ d ∈ F j, (μ d : ℂ) * ceA s (d ^ s) := by
    rw [← Finset.sum_subset hsub_union hzero_out, Finset.sum_biUnion hdisj]
  have hinner : ∀ j ∈ Finset.range (m + 1),
      ∑ d ∈ F j, (μ d : ℂ) * ceA s (d ^ s) =
        (∑ d ∈ F j, (μ d : ℂ)) * (1 / ((j + 1 : ℂ) ^ 2)) := by
    intro j _
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    simp only [F, Finset.mem_filter, Nat.mem_divisors] at hd
    have hd_sq := (blockNum_squarefree j).squarefree_of_dvd hd.1.1
    rw [ceA_pow_of_dvd_blockNum hs hd.2.1 hd_sq hd.1.1]
  have hFj_lt : ∀ j ∈ Finset.range m,
      (∑ d ∈ F j, (μ d : ℂ)) = (-1 : ℂ) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hF_eq : F j = (blockNum j).divisors.filter (fun d ↦ 1 < d) := by
      ext d
      simp only [F, Finset.mem_filter, Nat.mem_divisors]
      refine ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, ?_⟩⟩
      exact dvd_blockNum_lt_cutoff hj h1.1
    rw [hF_eq]
    have hcast := congrArg (Int.cast : ℤ → ℂ) (sum_divisors_moebius_gt_one j)
    simpa only [Int.cast_sum, Int.cast_neg, Int.cast_one] using hcast
  have hFm : (∑ d ∈ F m, (μ d : ℂ)) =
      (-1 : ℂ) + (-1 : ℂ) ^ (m + 1) * (((2 * m + 2).choose (m + 1) : ℕ) : ℂ) := by
    have hcast := congrArg (Int.cast : ℤ → ℂ) (sum_divisors_moebius_le_cutoff m)
    simpa only [Int.cast_sum, Int.cast_add, Int.cast_neg, Int.cast_one, Int.cast_mul,
      Int.cast_pow, Int.cast_natCast] using hcast
  have hsum_j :
      ∑ j ∈ Finset.range (m + 1), ∑ d ∈ F j, (μ d : ℂ) * ceA s (d ^ s) =
        -(∑ j ∈ Finset.range (m + 1), (1 : ℂ) / ((j + 1 : ℂ) ^ 2)) +
          (-1 : ℂ) ^ (m + 1) * (((2 * m + 2).choose (m + 1) : ℕ) : ℂ) /
            ((m + 1 : ℂ) ^ 2) := by
    rw [Finset.sum_congr rfl hinner, Finset.sum_range_succ, Finset.sum_range_succ]
    have hlt_sum :
        ∑ j ∈ Finset.range m, (∑ d ∈ F j, (μ d : ℂ)) * (1 / ((j + 1 : ℂ) ^ 2)) =
          ∑ j ∈ Finset.range m, (-1 : ℂ) * (1 / ((j + 1 : ℂ) ^ 2)) :=
      Finset.sum_congr rfl fun j hj ↦ by rw [hFj_lt j hj]
    rw [hlt_sum, hFm, ← Finset.mul_sum]
    ring
  rw [hshift, hIcc_split, hsum_biUnion, hsum_j]
  ring

private lemma ceA_inversion_not_tendsto {s : ℕ} (hs : 1 ≤ s) :
    ¬ ∃ L : ℂ, Filter.Tendsto (fun N : ℕ ↦
        ∑ n ∈ Finset.range N, (μ (n + 1) : ℂ) * ceA s ((n + 1) ^ s * 1 ^ s))
      Filter.atTop (nhds L) := by
  rintro ⟨L, hL⟩
  have hnorm : Filter.Tendsto (fun N : ℕ ↦
      ‖∑ n ∈ Finset.range N, (μ (n + 1) : ℂ) * ceA s ((n + 1) ^ s * 1 ^ s)‖)
      Filter.atTop (nhds ‖L‖) := hL.norm
  have hbdd : BddAbove (Set.range (fun N : ℕ ↦
      ‖∑ n ∈ Finset.range N, (μ (n + 1) : ℂ) * ceA s ((n + 1) ^ s * 1 ^ s)‖)) :=
    hnorm.bddAbove_range
  obtain ⟨M, hM⟩ := hbdd
  obtain ⟨B, hB⟩ :
      ∃ B : ℝ, B = ‖ceA s 1‖ + ∑' j : ℕ, (1 : ℝ) / ((j + 1 : ℝ) ^ 2) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = Nat.ceil (max M 0 + B) + 9 := ⟨_, rfl⟩
  have hm9 : 10 ≤ m + 1 := by omega
  have hsub_le : ‖∑ n ∈ Finset.range (blockCutoff m),
      (μ (n + 1) : ℂ) * ceA s ((n + 1) ^ s * 1 ^ s)‖ ≤ M :=
    hM ⟨blockCutoff m, rfl⟩
  have hpartial := partial_sum_eval hs m
  simp only [one_pow, mul_one] at hsub_le
  obtain ⟨main, hmain⟩ : ∃ main : ℂ,
      main = (-1 : ℂ) ^ (m + 1) * (((2 * m + 2).choose (m + 1) : ℕ) : ℂ) /
        ((m + 1 : ℂ) ^ 2) := ⟨_, rfl⟩
  obtain ⟨err, herr⟩ : ∃ err : ℂ,
      err = ceA s 1 - ∑ j ∈ Finset.range (m + 1), (1 : ℂ) / ((j + 1 : ℂ) ^ 2) := ⟨_, rfl⟩
  have hnorm_err : ‖err‖ ≤ B := by
    have hfin_le : ‖∑ j ∈ Finset.range (m + 1), (1 : ℂ) / ((j + 1 : ℂ) ^ 2)‖ ≤
        ∑' j : ℕ, (1 : ℝ) / ((j + 1 : ℝ) ^ 2) := by
      calc
        ‖∑ j ∈ Finset.range (m + 1), (1 : ℂ) / ((j + 1 : ℂ) ^ 2)‖
          ≤ ∑ j ∈ Finset.range (m + 1), ‖(1 : ℂ) / ((j + 1 : ℂ) ^ 2)‖ := norm_sum_le _ _
        _ = ∑ j ∈ Finset.range (m + 1), (1 : ℝ) / ((j + 1 : ℝ) ^ 2) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [norm_div, norm_one, norm_pow,
              show (j + 1 : ℂ) = ((j + 1 : ℕ) : ℂ) from by push_cast; rfl,
              Complex.norm_natCast]
            push_cast
            rfl
        _ ≤ ∑' j : ℕ, (1 : ℝ) / ((j + 1 : ℝ) ^ 2) :=
            summable_inv_nat_succ_sq.sum_le_tsum (Finset.range (m + 1)) fun j _ ↦ by positivity
    calc
      ‖err‖ = ‖ceA s 1 - ∑ j ∈ Finset.range (m + 1), (1 : ℂ) / ((j + 1 : ℂ) ^ 2)‖ := by rw [herr]
      _ ≤ ‖ceA s 1‖ + ‖∑ j ∈ Finset.range (m + 1), (1 : ℂ) / ((j + 1 : ℂ) ^ 2)‖ :=
          norm_sub_le _ _
      _ ≤ ‖ceA s 1‖ + ∑' j : ℕ, (1 : ℝ) / ((j + 1 : ℝ) ^ 2) := add_le_add le_rfl hfin_le
      _ = B := hB.symm
  have hnorm_main : (((2 * m + 2).choose (m + 1) : ℕ) : ℝ) / ((m + 1 : ℝ) ^ 2) = ‖main‖ := by
    rw [hmain, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
      Complex.norm_natCast,
      show (m + 1 : ℂ) = ((m + 1 : ℕ) : ℂ) from by push_cast; rfl,
      Complex.norm_natCast]
    push_cast
    rfl
  have htri : ‖main‖ ≤ ‖err + main‖ + ‖err‖ := by
    simpa only [add_sub_cancel_left] using norm_sub_le (err + main) err
  have hsum_eq : err + main =
      ∑ n ∈ Finset.range (blockCutoff m), (μ (n + 1) : ℂ) * ceA s ((n + 1) ^ s) := by
    rw [herr, hmain]
    exact hpartial.symm
  have hchoose_ge : (m + 1) ^ 3 ≤ (2 * m + 2).choose (m + 1) := by
    have hc := (cube_le_two_pow (m + 1) hm9).trans (two_pow_le_central_choose (m + 1))
    simpa only [show 2 * (m + 1) = 2 * m + 2 from by omega] using hc
  have hm1_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
  have hlower : (m + 1 : ℝ) ≤ (((2 * m + 2).choose (m + 1) : ℕ) : ℝ) / ((m + 1 : ℝ) ^ 2) := by
    rw [le_div_iff₀ (pow_pos hm1_pos 2)]
    have hc : ((m + 1 : ℝ) ^ 3) ≤ (((2 * m + 2).choose (m + 1) : ℕ) : ℝ) := by
      exact_mod_cast hchoose_ge
    simpa only [show (m + 1 : ℝ) * (m + 1 : ℝ) ^ 2 = (m + 1 : ℝ) ^ 3 from by ring] using hc
  have hm_gt : max M 0 + B < (m + 1 : ℝ) := by
    have hceil : max M 0 + B ≤ (Nat.ceil (max M 0 + B) : ℝ) := Nat.le_ceil _
    have hm_cast : (m + 1 : ℝ) = (Nat.ceil (max M 0 + B) : ℝ) + 10 := by
      rw [hm]
      push_cast
      ring
    have hpos10 : (0 : ℝ) < 10 := by norm_num
    calc
      max M 0 + B < max M 0 + B + 10 := lt_add_of_pos_right _ hpos10
      _ ≤ (Nat.ceil (max M 0 + B) : ℝ) + 10 := add_le_add hceil le_rfl
      _ = (m + 1 : ℝ) := hm_cast.symm
  have hm_gt_M : M + B < (m + 1 : ℝ) := (add_le_add (le_max_left M 0) le_rfl).trans_lt hm_gt
  have hchain : (m + 1 : ℝ) ≤ M + B := by
    calc
      (m + 1 : ℝ) ≤ (((2 * m + 2).choose (m + 1) : ℕ) : ℝ) / ((m + 1 : ℝ) ^ 2) := hlower
      _ = ‖main‖ := hnorm_main
      _ ≤ ‖err + main‖ + ‖err‖ := htri
      _ ≤ M + B := add_le_add (hsum_eq.symm ▸ hsub_le) hnorm_err
  exact absurd (hchain.trans_lt hm_gt_M) (lt_irrefl _)

/-- **Disproof of the literal Converse Theorem (`main.tex:237-239`)**: for every order $s \ge 1$,
there exist a nonnegative real sequence `bReal : ℕ → ℝ` with complex lift `b n = (bReal n : ℂ)`,
an arithmetical function `f : ℕ → ℂ`, and recursive coefficients `a = crDualCoeff s f` such that:
1. $a(0) = 0$, $a(k) = 0$ for $k \ne (\overline{k})^s$, and
   $f(k) = \sum_{d \mid k} d^s \mu(d) a(d^s)$ for all $k \ge 1$;
2. $b(n) = 0$ whenever $n \ne (\overline{n})^s$ and $\sum_{k=1}^\infty \|b(k^s)\| < \infty$;
3. $\mu(k) f(k) = \sum_{n=1}^\infty b(n^s) c_k^{(s)}(n^s)$ converges absolutely for all squarefree
   $k$;
yet at $k = 1$, the ordered partial sums $\sum_{n=1}^N \mu(n) a(n^s)$ diverge (have no finite
limit in $\mathbb{C}$), and the series is not `Summable`. -/
theorem not_crExpansion_converse_literal {s : ℕ} (hs : 1 ≤ s) :
    ∃ (bReal : ℕ → ℝ) (f a b : ℕ → ℂ),
      (∀ n : ℕ, 0 ≤ bReal n) ∧
      (∀ n : ℕ, b n = (bReal n : ℂ)) ∧
      Summable (fun k : ℕ ↦ ‖b ((k + 1) ^ s)‖) ∧
      (∀ n : ℕ, 1 ≤ n → n ≠ core n ^ s → b n = 0) ∧
      a = crDualCoeff s f ∧
      a 0 = 0 ∧
      (∀ k : ℕ, 1 ≤ k → k ≠ core k ^ s → a k = 0) ∧
      (∀ k : ℕ, 1 ≤ k → f k = ∑ d ∈ k.divisors, ((d ^ s : ℕ) : ℂ) * (μ d : ℂ) * a (d ^ s)) ∧
      (∀ k : ℕ, Squarefree k →
        Summable (fun n : ℕ ↦
          ‖b ((n + 1) ^ s) * Complex.cohenRamanujanSum s k (((n + 1) ^ s : ℕ) : ℤ)‖) ∧
          (μ k : ℂ) * f k =
            ∑' n : ℕ, b ((n + 1) ^ s) *
              Complex.cohenRamanujanSum s k (((n + 1) ^ s : ℕ) : ℤ)) ∧
      ¬ Summable (fun n : ℕ ↦ (μ (n + 1) : ℂ) * a ((n + 1) ^ s * 1 ^ s)) ∧
      ¬ ∃ L : ℂ, Filter.Tendsto (fun N : ℕ ↦
          ∑ n ∈ Finset.range N, (μ (n + 1) : ℂ) * a ((n + 1) ^ s * 1 ^ s))
        Filter.atTop (nhds L) := by
  refine ⟨ceBReal s, ceF s, ceA s, ceB s, ceBReal_nonneg s, fun _ ↦ rfl,
    summable_norm_ceB_pow hs, fun _ _ ↦ ceB_eq_zero_of_ne_core_pow hs, rfl,
    crDualCoeff_zero s (ceF s), fun _ _ ↦ crDualCoeff_eq_zero_of_ne_core_pow (ceF s),
    fun _ hk ↦ ceF_eq_sum_divisors_ceA hs hk, fun _ hk ↦ ceF_crSeries_eq hs hk, ?_⟩
  have hnot_tend := ceA_inversion_not_tendsto hs
  refine ⟨fun hsumm ↦ hnot_tend ⟨_, hsumm.hasSum.tendsto_sum_nat⟩, hnot_tend⟩

/-- **Disproof of literal Hardy–Wright Theorem 270 restatement (`main.tex:125-126`)**: without the
double absolute summability condition `HasDoubleProductSummable g`, even a nonnegative real
sequence `g` with $\sum_{n=1}^\infty \|g(n)\| < \infty$ and $f(k) = \sum_{n=1}^\infty g(nk)$ for
all $k \ge 1$ can have divergent ordered partial sums $\sum_{n=1}^N \mu(n) f(n)$ at $k = 1$. -/
theorem not_hardy_wright_inversion_literal :
    ∃ (gReal : ℕ → ℝ) (f g : ℕ → ℂ),
      (∀ n : ℕ, 0 ≤ gReal n) ∧
      (∀ n : ℕ, g n = (gReal n : ℂ)) ∧
      Summable (fun n : ℕ ↦ ‖g (n + 1)‖) ∧
      (∀ k : ℕ, 1 ≤ k →
        Summable (fun n : ℕ ↦ ‖g ((n + 1) * k)‖) ∧ f k = ∑' n : ℕ, g ((n + 1) * k)) ∧
      ¬ Summable (fun n : ℕ ↦ (μ (n + 1) : ℂ) * f ((n + 1) * 1)) ∧
      ¬ ∃ L : ℂ, Filter.Tendsto (fun N : ℕ ↦
          ∑ n ∈ Finset.range N, (μ (n + 1) : ℂ) * f ((n + 1) * 1))
        Filter.atTop (nhds L) := by
  have hb_abs : Summable (fun n : ℕ ↦ ‖ceB 1 (n + 1)‖) := by
    simpa only [pow_one] using summable_norm_ceB_pow (s := 1) le_rfl
  refine ⟨ceBReal 1, ceA 1, ceB 1, ceBReal_nonneg 1, fun _ ↦ rfl, hb_abs, fun k hk ↦ ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · have hinj : Function.Injective (fun n : ℕ ↦ (n + 1) * k - 1) := by
        intro n₁ n₂ heq
        dsimp only at heq
        have h1 : 1 ≤ (n₁ + 1) * k := Nat.mul_pos (by omega) hk
        have h2 : 1 ≤ (n₂ + 1) * k := Nat.mul_pos (by omega) hk
        have hmul : (n₁ + 1) * k = (n₂ + 1) * k := by omega
        exact Nat.succ_inj.mp (Nat.eq_of_mul_eq_mul_right hk hmul)
      have hcomp := hb_abs.comp_injective hinj
      refine hcomp.congr fun n ↦ ?_
      dsimp only [Function.comp_def]
      rw [Nat.sub_add_cancel (Nat.mul_pos (by omega) hk)]
    · by_cases hsq : Squarefree k
      · simpa only [pow_one] using ceA_pow_of_squarefree (s := 1) le_rfl hsq
      · have hk_ne : k ≠ core k ^ 1 := by
          rw [pow_one, ne_comm]
          exact (core_eq_self_iff k).not.mpr hsq
        dsimp only [ceA]
        rw [crDualCoeff_eq_zero_of_ne_core_pow (ceF 1) hk_ne]
        have hzero : ∀ n : ℕ, ceB 1 ((n + 1) * k) = 0 := fun n ↦ by
          have hnsq : ¬ Squarefree ((n + 1) * k) := fun h ↦
            hsq (h.squarefree_of_dvd (dvd_mul_left k (n + 1)))
          have hne : (n + 1) * k ≠ core ((n + 1) * k) ^ 1 := by
            rw [pow_one, ne_comm]
            exact (core_eq_self_iff ((n + 1) * k)).not.mpr hnsq
          exact ceB_eq_zero_of_ne_core_pow (s := 1) le_rfl hne
        simp_rw [hzero]
        exact tsum_zero.symm
  · have hnot : ¬ ∃ L : ℂ, Filter.Tendsto (fun N : ℕ ↦
          ∑ n ∈ Finset.range N, (μ (n + 1) : ℂ) * ceA 1 ((n + 1) * 1))
        Filter.atTop (nhds L) := by
      simpa only [pow_one] using ceA_inversion_not_tendsto (s := 1) le_rfl
    exact ⟨fun hsumm ↦ hnot ⟨_, hsumm.hasSum.tendsto_sum_nat⟩, hnot⟩

end CounterexampleConstruction

end Papers.arxiv_2312_05938
