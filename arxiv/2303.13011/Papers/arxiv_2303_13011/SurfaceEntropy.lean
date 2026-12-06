module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jung-Chao Ban, Wen-Guei Hu, Guan-Yu Lai,
   "The entropy structures of axial products on $\mathbb{N}^d$ and Trees", arXiv:2303.13011
   (v1), https://arxiv.org/abs/2303.13011v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2303_13011.Defs
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Surface Entropy of Multiplicative Shifts and Full Axial Extensions (`arXiv:2303.13011v1`, §3.2)

This module formalizes Section 3.2 of Ban, Hu, and Lai (`arXiv:2303.13011v1`):
* Exact $p$-geometric chain decomposition and block-complexity formula for the $1$-dimensional
  $p$-multiplicative shift $X_\Omega^p$ (`multiplicativeShift p Ω`) on $\mathbb{Z}_N$.
* Topological entropy formula `multiplicativeShiftEntropy p Ω` and uniform $O(\log_p N)$ linear-term
  remainder estimate for $\log |\mathcal{P}(\mathbb{Z}_N, X_\Omega^p)| - N h(X_\Omega^p)$.
* **Theorem 3.3** (`theorem_3_3_part1` and `theorem_3_3_part2`, `banaxialextension.tex`
  lines 531--541): asymptotic expansion of
  $\log |\mathcal{P}(\mathbb{Z}_{x_n}, X_\Omega^p)| - x_n h$ with remainder $o(a_n x_n)$ and
  $O(n)$ surface-entropy bound for $x_n = p^n \pm k$ ($1 \le k \le p$).
* **Theorem 3.4** (`theorem_3_4_part1`, `theorem_3_4_part2`, and `theorem_3_4_part2_d2`,
  `banaxialextension.tex` lines 544--568): exact projection cardinality, topological entropy,
  and surface-entropy asymptotic expansion for the $(d - 1)$-full axial extension
  $E^{d-1} \times \Omega$ on the $d$-tree ball $\Delta_n$.
-/

public section

noncomputable section

open Filter Function Set SymbolicDynamics.FullShift
open scoped Topology BigOperators

namespace Papers.arxiv_2303_13011

/-! ### 1. Maximal $p$-geometric chain decomposition of $\{1, \dots, N\}$ -/

/-- The number of maximal $p$-geometric chains
$\{i, i p, \dots, i p^{j-1}\} \subseteq \{1, \dots, N\}$
(with $1 \le i \le N$ and $p \nmid i$) of exact length $j \ge 1$
(`banaxialextension.tex` lines 519--536). -/
@[nolint defsWithUnderscore]
def multChainCount (p N j : ℕ) : ℕ :=
  (N / p ^ (j - 1) - N / p ^ j) - (N / p ^ j - N / p ^ (j + 1))

/-- Definitional expansion of `multChainCount`. -/
theorem multChainCount_def (p N j : ℕ) :
    multChainCount p N j =
      (N / p ^ (j - 1) - N / p ^ j) - (N / p ^ j - N / p ^ (j + 1)) := by rfl

/-- For $j > \log_p N + 1$, there are no chains of length $j$ in $\{1, \dots, N\}$. -/
theorem multChainCount_eq_zero_of_gt {p N j : ℕ} (hp : 2 ≤ p) (hj : Nat.log p N + 1 < j) :
    multChainCount p N j = 0 := by
  rw [multChainCount_def]
  have h1 : N < p ^ (j - 1) := by
    by_cases hN : N = 0
    · subst hN
      exact Nat.one_le_pow _ _ (by omega)
    · exact (Nat.log_lt_iff_lt_pow (by omega) hN).mp (by omega)
  have h2 : N < p ^ j := lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
  have h3 : N < p ^ (j + 1) := lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by omega) (by omega))
  simp [Nat.div_eq_zero_iff.mpr (Or.inr h1), Nat.div_eq_zero_iff.mpr (Or.inr h2),
    Nat.div_eq_zero_iff.mpr (Or.inr h3)]

/-- The $p$-free base of a positive integer $k$: the unique $i$ with $p \nmid i$ and $k = i p^l$. -/
private def multBase (p k : ℕ) : ℕ :=
  if _ : 2 ≤ p ∧ 1 ≤ k ∧ p ∣ k then multBase p (k / p) else k
termination_by k
decreasing_by exact Nat.div_lt_self (by omega) (by omega)

/-- The $p$-adic valuation exponent $l$ of a positive integer $k = i p^l$ ($p \nmid i$). -/
private def multLog (p k : ℕ) : ℕ :=
  if _ : 2 ≤ p ∧ 1 ≤ k ∧ p ∣ k then multLog p (k / p) + 1 else 0
termination_by k
decreasing_by exact Nat.div_lt_self (by omega) (by omega)

private theorem multBase_pos {p k : ℕ} (hp : 2 ≤ p) (hk : 1 ≤ k) :
    1 ≤ multBase p k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rw [multBase]; split_ifs with h
    · exact ih (k / p) (Nat.div_lt_self hk (by omega))
        (Nat.div_pos (Nat.le_of_dvd hk h.2.2) (by omega))
    · exact hk

private theorem not_dvd_multBase {p k : ℕ} (hp : 2 ≤ p) (hk : 1 ≤ k) :
    ¬ (p ∣ multBase p k) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rw [multBase]; split_ifs with h
    · exact ih (k / p) (Nat.div_lt_self hk (by omega))
        (Nat.div_pos (Nat.le_of_dvd hk h.2.2) (by omega))
    · exact fun hdvd ↦ h ⟨hp, hk, hdvd⟩

private theorem multBase_mul_pow_multLog {p k : ℕ} (hp : 2 ≤ p) (hk : 1 ≤ k) :
    multBase p k * p ^ multLog p k = k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rw [multBase, multLog]; split_ifs with h
    · have hkdiv : 1 ≤ k / p := Nat.div_pos (Nat.le_of_dvd hk h.2.2) (by omega)
      rw [pow_succ, ← mul_assoc, ih (k / p) (Nat.div_lt_self hk (by omega)) hkdiv]
      exact Nat.div_mul_cancel h.2.2
    · simp

private theorem multBase_le_self {p k : ℕ} (hp : 2 ≤ p) (hk : 1 ≤ k) :
    multBase p k ≤ k := by
  have heq := multBase_mul_pow_multLog hp hk
  have hpow : 1 ≤ p ^ multLog p k := Nat.one_le_pow _ _ (by omega)
  nlinarith

private theorem multBase_mul_pow {p i : ℕ} (hp : 2 ≤ p) (hi : 1 ≤ i) (hndvd : ¬ (p ∣ i))
    (l : ℕ) : multBase p (i * p ^ l) = i := by
  induction l with
  | zero =>
    simp only [pow_zero, mul_one]; rw [multBase, dite_eq_right_iff]
    exact fun h ↦ (hndvd h.2.2).elim
  | succ l ih =>
    have hpos : 1 ≤ i * p ^ (l + 1) := by
      have : 1 ≤ p ^ (l + 1) := Nat.one_le_pow _ _ (by omega); nlinarith
    have hdvd : p ∣ i * p ^ (l + 1) := by
      rw [pow_succ, ← mul_assoc]; exact dvd_mul_left p (i * p ^ l)
    rw [multBase, dite_eq_left ⟨hp, hpos, hdvd⟩]
    have hdiv : i * p ^ (l + 1) / p = i * p ^ l := by
      rw [pow_succ, ← mul_assoc]; exact Nat.mul_div_cancel _ (by omega)
    rw [hdiv, ih]

private theorem multLog_mul_pow {p i : ℕ} (hp : 2 ≤ p) (hi : 1 ≤ i) (hndvd : ¬ (p ∣ i))
    (l : ℕ) : multLog p (i * p ^ l) = l := by
  induction l with
  | zero =>
    simp only [pow_zero, mul_one]; rw [multLog, dite_eq_right_iff]
    exact fun h ↦ (hndvd h.2.2).elim
  | succ l ih =>
    have hpos : 1 ≤ i * p ^ (l + 1) := by
      have : 1 ≤ p ^ (l + 1) := Nat.one_le_pow _ _ (by omega); nlinarith
    have hdvd : p ∣ i * p ^ (l + 1) := by
      rw [pow_succ, ← mul_assoc]; exact dvd_mul_left p (i * p ^ l)
    rw [multLog, dite_eq_left ⟨hp, hpos, hdvd⟩]
    have hdiv : i * p ^ (l + 1) / p = i * p ^ l := by
      rw [pow_succ, ← mul_assoc]; exact Nat.mul_div_cancel _ (by omega)
    rw [hdiv, ih]

/-- Length of the $p$-geometric chain starting at $i$ inside $\{1, \dots, N\}$. -/
private def multChainLen (p N i : ℕ) : ℕ :=
  if i ≤ N then Nat.log p (N / i) + 1 else 0

private theorem mul_pow_le_iff_lt_multChainLen {p N i l : ℕ} (hp : 2 ≤ p) (hi : 1 ≤ i) :
    i * p ^ l ≤ N ↔ l < multChainLen p N i := by
  rw [multChainLen]; split_ifs with hle
  · have hdiv_pos : N / i ≠ 0 := by have := Nat.div_pos hle hi; omega
    rw [Nat.lt_succ_iff, Nat.le_log_iff_pow_le (by omega) hdiv_pos,
      Nat.le_div_iff_mul_le hi, mul_comm]
  · simp only [not_lt_zero, iff_false, not_le]
    have h1 : 1 ≤ p ^ l := Nat.one_le_pow _ _ (by omega); nlinarith

private theorem multChainLen_mem_Icc {p N i : ℕ} (hiN : i ≤ N) :
    multChainLen p N i ∈ Finset.Icc 1 (Nat.log p N + 1) := by
  rw [Finset.mem_Icc, multChainLen, ite_eq_left hiN]
  exact ⟨by omega, Nat.add_le_add_right (Nat.log_mono_right (Nat.div_le_self N i)) 1⟩

private theorem multChainLen_eq_iff {p N i j : ℕ} (hp : 2 ≤ p) (hi : 1 ≤ i) (hj : 1 ≤ j) :
    multChainLen p N i = j ↔ i ∈ Finset.Ioc (N / p ^ j) (N / p ^ (j - 1)) := by
  rw [Finset.mem_Ioc]
  have h1 : j - 1 < multChainLen p N i ↔ i ≤ N / p ^ (j - 1) := by
    rw [← mul_pow_le_iff_lt_multChainLen hp hi,
      Nat.le_div_iff_mul_le (Nat.one_le_pow _ _ (by omega)), mul_comm]
  have h2 : j < multChainLen p N i ↔ i ≤ N / p ^ j := by
    rw [← mul_pow_le_iff_lt_multChainLen hp hi,
      Nat.le_div_iff_mul_le (Nat.one_le_pow _ _ (by omega)), mul_comm]
  refine ⟨fun heq ↦ ?_, fun ⟨hgt, hle⟩ ↦ ?_⟩
  · have ha : j - 1 < multChainLen p N i := by omega
    have hb : ¬ (j < multChainLen p N i) := by omega
    exact ⟨not_le.mp (hb ∘ h2.mpr), h1.mp ha⟩
  · have ha : j - 1 < multChainLen p N i := h1.mpr hle
    have hb : ¬ (j < multChainLen p N i) := fun h ↦ not_le.mpr hgt (h2.mp h)
    omega

private theorem card_filter_dvd_Ioc {p a b : ℕ} (hp : 2 ≤ p) :
    ((Finset.Ioc a b).filter (fun i ↦ p ∣ i)).card = b / p - a / p := by
  have heq : (Finset.Ioc a b).filter (fun i ↦ p ∣ i) =
      (Finset.Ioc (a / p) (b / p)).map
        ⟨fun m ↦ m * p, fun m₁ m₂ h ↦ Nat.eq_of_mul_eq_mul_right (by omega) h⟩ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_map]
    constructor
    · rintro ⟨⟨ha, hb⟩, hdvd⟩
      refine ⟨i / p, ⟨?_, Nat.div_le_div_right hb⟩, Nat.div_mul_cancel hdvd⟩
      by_contra hle; push Not at hle
      have h1 : (i / p) * p ≤ (a / p) * p := Nat.mul_le_mul_right p hle
      have h2 : (a / p) * p ≤ a := Nat.div_mul_le_self a p
      rw [Nat.div_mul_cancel hdvd] at h1; omega
    · rintro ⟨m, ⟨ha, hb⟩, hmi⟩
      change m * p = i at hmi; subst hmi
      refine ⟨⟨?_, (Nat.le_div_iff_mul_le (by omega)).mp hb⟩, dvd_mul_left p m⟩
      have h1 : a < (a / p + 1) * p := by rw [mul_comm]; exact Nat.lt_mul_div_succ a (by omega)
      have h2 : (a / p + 1) * p ≤ m * p := Nat.mul_le_mul_right p ha
      omega
  rw [heq, Finset.card_map, Nat.card_Ioc]

private theorem card_filter_not_dvd_Ioc {p a b : ℕ} (hp : 2 ≤ p) :
    ((Finset.Ioc a b).filter (fun i ↦ ¬ (p ∣ i))).card = (b - a) - (b / p - a / p) := by
  have hsum : ((Finset.Ioc a b).filter (fun i ↦ p ∣ i)).card +
      ((Finset.Ioc a b).filter (fun i ↦ ¬ (p ∣ i))).card = (Finset.Ioc a b).card :=
    Finset.card_filter_add_card_filter_not (fun i ↦ p ∣ i)
  rw [card_filter_dvd_Ioc hp, Nat.card_Ioc] at hsum; omega

private theorem card_filter_multChainLen_eq {p N j : ℕ} (hp : 2 ≤ p) (hj : 1 ≤ j) :
    (((Finset.Icc 1 N).filter (fun i ↦ ¬ (p ∣ i))).filter
      (fun i ↦ multChainLen p N i = j)).card = multChainCount p N j := by
  have hset : (((Finset.Icc 1 N).filter (fun i ↦ ¬ (p ∣ i))).filter
      (fun i ↦ multChainLen p N i = j)) =
      (Finset.Ioc (N / p ^ j) (N / p ^ (j - 1))).filter (fun i ↦ ¬ (p ∣ i)) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    refine ⟨fun ⟨⟨⟨hi1, _⟩, hndvd⟩, hlen⟩ ↦
      ⟨Finset.mem_Ioc.mp ((multChainLen_eq_iff hp hi1 hj).mp hlen), hndvd⟩, ?_⟩
    rintro ⟨⟨hgt, hle⟩, hndvd⟩
    have hi1 : 1 ≤ i := lt_of_le_of_lt (Nat.zero_le _) hgt
    exact ⟨⟨⟨hi1, le_trans hle (Nat.div_le_self N _)⟩, hndvd⟩,
      (multChainLen_eq_iff hp hi1 hj).mpr (Finset.mem_Ioc.mpr ⟨hgt, hle⟩)⟩
  rw [hset, card_filter_not_dvd_Ioc hp, multChainCount_def]
  have hdiv1 : N / p ^ (j - 1) / p = N / p ^ j := by
    rw [Nat.div_div_eq_div_mul, ← pow_succ, Nat.sub_add_cancel hj]
  have hdiv2 : N / p ^ j / p = N / p ^ (j + 1) := by rw [Nat.div_div_eq_div_mul, ← pow_succ]
  rw [hdiv1, hdiv2]

/-- Exact projection cardinality formula for the $1$-dimensional $p$-multiplicative shift
$X_\Omega^p$ on $\mathbb{Z}_N$:
$$|\mathcal{P}(\mathbb{Z}_N, X_\Omega^p)|
  = \prod_{j=1}^{\lfloor \log_p N \rfloor + 1} |\Omega_j|^{\mathrm{multChainCount}(p, N, j)}$$
(`banaxialextension.tex` lines 519--536). -/
theorem projCard_natBox1D_multiplicativeShift {A : Type*} (p : ℕ) (hp : 2 ≤ p)
    (Ω : Set (ℕ → A)) (hΩ : Ω.Nonempty) (N : ℕ) :
    projCard (natBox1D N) (multiplicativeShift p Ω) =
      ∏ j ∈ Finset.Icc 1 (Nat.log p N + 1), (wordComplexity Ω j) ^ (multChainCount p N j) := by
  classical
  let R : Finset ℕ := (Finset.Icc 1 N).filter (fun i ↦ ¬ (p ∣ i))
  have hentry : ∀ (i : R) (l : Fin (multChainLen p N i.1)),
      i.1 * p ^ l.1 - 1 ∈ natBox1D N := by
    intro i l
    have hi1 : 1 ≤ i.1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp i.2).1).1
    have hle : i.1 * p ^ l.1 ≤ N := (mul_pow_le_iff_lt_multChainLen hp hi1).mpr l.2
    have hpos : 1 ≤ i.1 * p ^ l.1 := by
      have : 1 ≤ p ^ l.1 := Nat.one_le_pow _ _ (by omega); nlinarith
    rw [mem_natBox1D]; omega
  let restrictMap : admissibleBlocks (multiplicativeShift p Ω) (natBox1D N) →
      (∀ i : R, prefixBlocks Ω (multChainLen p N i.1)) :=
    fun u i ↦ ⟨fun l : Fin (multChainLen p N i.1) ↦ u.1 ⟨i.1 * p ^ l.1 - 1, hentry i l⟩, by
      rcases mem_admissibleBlocks_iff.mp u.2 with ⟨x, hx, hxu⟩
      rw [← hxu]
      have hi1 : 1 ≤ i.1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp i.2).1).1
      have hndvd : ¬ (p ∣ i.1) := (Finset.mem_filter.mp i.2).2
      exact ⟨fun l ↦ x (i.1 * p ^ l - 1), mem_multiplicativeShift_iff.mp hx i.1 hi1 hndvd, rfl⟩⟩
  have hbij : Function.Bijective restrictMap := by
    constructor
    · intro u₁ u₂ h
      ext ⟨m, hm⟩
      have hm' : m < N := mem_natBox1D.mp hm
      have hk1 : 1 ≤ m + 1 := by omega
      let i₀ := multBase p (m + 1)
      let l₀ := multLog p (m + 1)
      have hi₀1 : 1 ≤ i₀ := multBase_pos hp hk1
      have hi₀N : i₀ ≤ N := le_trans (multBase_le_self hp hk1) (by omega)
      have heq₀ : i₀ * p ^ l₀ = m + 1 := multBase_mul_pow_multLog hp hk1
      have hiR : i₀ ∈ R :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hi₀1, hi₀N⟩, not_dvd_multBase hp hk1⟩
      have hl₀ : l₀ < multChainLen p N i₀ :=
        (mul_pow_le_iff_lt_multChainLen hp hi₀1).mp (by omega)
      have hcongr := congr_fun (congr_arg Subtype.val (congr_fun h ⟨i₀, hiR⟩)) ⟨l₀, hl₀⟩
      dsimp [restrictMap] at hcongr
      have hm_eq : (⟨i₀ * p ^ l₀ - 1, hentry ⟨i₀, hiR⟩ ⟨l₀, hl₀⟩⟩ : natBox1D N) = ⟨m, hm⟩ := by
        apply Subtype.ext; dsimp; omega
      simpa [hm_eq] using hcongr
    · intro w
      rcases hΩ with ⟨ω₀, hω₀⟩
      choose y hy hwy using fun i : R ↦ (mem_prefixBlocks_iff.mp (w i).2)
      let x : ℕ → A := fun m ↦
        if hiR : multBase p (m + 1) ∈ R then
          y ⟨multBase p (m + 1), hiR⟩ (multLog p (m + 1))
        else ω₀ (multLog p (m + 1))
      have hx : x ∈ multiplicativeShift p Ω := by
        rw [mem_multiplicativeShift_iff]; intro i hi1 hndvd
        have hfun : (fun l : ℕ ↦ x (i * p ^ l - 1)) =
            if hiR : i ∈ R then y ⟨i, hiR⟩ else ω₀ := by
          ext l
          have hpos : 1 ≤ i * p ^ l := by
            have : 1 ≤ p ^ l := Nat.one_le_pow _ _ (by omega); nlinarith
          have hsub : i * p ^ l - 1 + 1 = i * p ^ l := by omega
          dsimp [x]
          rw [hsub, multBase_mul_pow hp hi1 hndvd l, multLog_mul_pow hp hi1 hndvd l]
          split_ifs <;> rfl
        rw [hfun]; split_ifs with hiR
        · exact hy ⟨i, hiR⟩
        · exact hω₀
      refine ⟨⟨fun m : natBox1D N ↦ x m.1, mem_admissibleBlocks_iff.mpr ⟨x, hx, rfl⟩⟩, ?_⟩
      ext i l
      have hi1 : 1 ≤ i.1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp i.2).1).1
      have hndvd : ¬ (p ∣ i.1) := (Finset.mem_filter.mp i.2).2
      have hpos : 1 ≤ i.1 * p ^ l.1 := by
        have : 1 ≤ p ^ l.1 := Nat.one_le_pow _ _ (by omega); nlinarith
      have hsub : i.1 * p ^ l.1 - 1 + 1 = i.1 * p ^ l.1 := by omega
      dsimp [restrictMap, x]
      rw [hsub, multBase_mul_pow hp hi1 hndvd l.1, multLog_mul_pow hp hi1 hndvd l.1,
        dite_eq_left i.2]
      exact congr_fun (hwy i) l
  rw [projCard_def, Nat.card_congr (Equiv.ofBijective restrictMap hbij), Nat.card_pi]
  simp only [← wordComplexity_def]
  rw [Finset.prod_coe_sort R (fun i ↦ wordComplexity Ω (multChainLen p N i))]
  have hmaps : ∀ i ∈ R, multChainLen p N i ∈ Finset.Icc 1 (Nat.log p N + 1) :=
    fun i hi ↦ multChainLen_mem_Icc (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).2
  rw [← Finset.prod_fiberwise_of_maps_to hmaps]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [Finset.prod_congr rfl (fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]),
    Finset.prod_const, card_filter_multChainLen_eq hp (Finset.mem_Icc.mp hj).1]

/-! ### 2. Entropy of $X_\Omega^p$ and Theorem 3.3 -/

/-- The topological entropy
$h(X_\Omega^p) = \left(1 - \frac{1}{p}\right)^2 \sum_{i=1}^\infty \frac{\log |\Omega_i|}{p^{i-1}}$
of the $1$-dimensional $p$-multiplicative shift $X_\Omega^p$
(`banaxialextension.tex` lines 532--536). -/
@[nolint defsWithUnderscore]
def multiplicativeShiftEntropy {A : Type*} (p : ℕ) (Ω : Set (ℕ → A)) : ℝ :=
  (1 - 1 / (p : ℝ)) ^ 2 * ∑' i : ℕ, Real.log (wordComplexity Ω (i + 1)) / ((p : ℝ) ^ i)

/-- Definitional expansion of `multiplicativeShiftEntropy`. -/
theorem multiplicativeShiftEntropy_def {A : Type*} (p : ℕ) (Ω : Set (ℕ → A)) :
    multiplicativeShiftEntropy p Ω =
      (1 - 1 / (p : ℝ)) ^ 2 *
        ∑' i : ℕ, Real.log (wordComplexity Ω (i + 1)) / ((p : ℝ) ^ i) := by rfl

private theorem nat_add_one_le_two_mul_three_halves_pow (k : ℕ) :
    ((k : ℝ) + 1) ≤ 2 * (3 / 2 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    push_cast
    by_cases hk : k = 0
    · subst hk; norm_num
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr (by omega)
      have hpow : (3 / 2 : ℝ) * (2 * (3 / 2 : ℝ) ^ k) = 2 * (3 / 2 : ℝ) ^ (k + 1) := by
        rw [pow_succ']; ring
      nlinarith

private theorem nat_add_one_div_pow_le_three_fourths {p : ℕ} (hp : 2 ≤ p) (k : ℕ) :
    ((k : ℝ) + 1) / (p : ℝ) ^ k ≤ 2 * (3 / 4 : ℝ) ^ k := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr hp
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos (by norm_num) k
  have hdiv : ((k : ℝ) + 1) / (p : ℝ) ^ k ≤ ((k : ℝ) + 1) / (2 : ℝ) ^ k :=
    div_le_div_of_nonneg_left (by positivity) h2pos (pow_le_pow_left₀ (by norm_num) hp2 k)
  have h1 := div_le_div_of_nonneg_right (nat_add_one_le_two_mul_three_halves_pow k)
    (le_of_lt h2pos)
  have h2 : 2 * (3 / 2 : ℝ) ^ k / (2 : ℝ) ^ k = 2 * (3 / 4 : ℝ) ^ k := by
    rw [mul_div_assoc, ← div_pow]; norm_num
  linarith

private theorem one_div_pow_le_three_fourths {p : ℕ} (hp : 2 ≤ p) (k : ℕ) :
    1 / (p : ℝ) ^ k ≤ (3 / 4 : ℝ) ^ k := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr hp
  have h1 : (1 / (p : ℝ)) ^ k ≤ (3 / 4 : ℝ) ^ k := by
    refine pow_le_pow_left₀ (by positivity) ?_ k
    have : 1 / (p : ℝ) ≤ 1 / (2 : ℝ) := one_div_le_one_div_of_le (by norm_num) hp2
    linarith
  simpa [one_div_pow] using h1

private theorem log_wordComplexity_le_mul_log_card {A : Type*} [Fintype A]
    (Ω : Set (ℕ → A)) (n : ℕ) :
    Real.log (wordComplexity Ω n) ≤ (n : ℝ) * Real.log (Fintype.card A) := by
  by_cases h0 : wordComplexity Ω n = 0
  · rw [h0, Nat.cast_zero, Real.log_zero]
    exact mul_nonneg (Nat.cast_nonneg n) (Real.log_natCast_nonneg (Fintype.card A))
  · have hpos : (0 : ℝ) < (wordComplexity Ω n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    have hle : (wordComplexity Ω n : ℝ) ≤ ((Fintype.card A : ℝ) ^ n) := by
      exact_mod_cast wordComplexity_le_card_pow Ω n
    simpa [Real.log_pow] using Real.log_le_log hpos hle

private theorem log_wordComplexity_div_pow_le_geom {A : Type*} [Fintype A]
    {p : ℕ} (hp : 2 ≤ p) (Ω : Set (ℕ → A)) (r k : ℕ) :
    Real.log (wordComplexity Ω (r + 1 + k)) / ((p : ℝ) ^ k) ≤
      (((r : ℝ) + 2) * Real.log (Fintype.card A)) * (3 / 4 : ℝ) ^ k := by
  have h1 : Real.log (wordComplexity Ω (r + 1 + k)) / (p : ℝ) ^ k ≤
      (((r + 1 + k : ℕ) : ℝ) * Real.log (Fintype.card A)) / (p : ℝ) ^ k :=
    div_le_div_of_nonneg_right (log_wordComplexity_le_mul_log_card Ω (r + 1 + k))
      (pow_nonneg (Nat.cast_nonneg p) k)
  have h2 : (((r + 1 + k : ℕ) : ℝ) / (p : ℝ) ^ k) ≤ ((r : ℝ) + 2) * (3 / 4 : ℝ) ^ k := by
    have hsplit : (((r + 1 + k : ℕ) : ℝ) / (p : ℝ) ^ k) =
        (r : ℝ) * (1 / (p : ℝ) ^ k) + ((k : ℝ) + 1) / (p : ℝ) ^ k := by push_cast; ring
    rw [hsplit]
    have ha := mul_le_mul_of_nonneg_left (one_div_pow_le_three_fourths hp k) (Nat.cast_nonneg r)
    have hb := nat_add_one_div_pow_le_three_fourths hp k
    linarith
  calc
    Real.log (wordComplexity Ω (r + 1 + k)) / (p : ℝ) ^ k
      ≤ (((r + 1 + k : ℕ) : ℝ) / (p : ℝ) ^ k) * Real.log (Fintype.card A) := by
        simpa [mul_div_right_comm] using h1
    _ ≤ (((r : ℝ) + 2) * (3 / 4 : ℝ) ^ k) * Real.log (Fintype.card A) :=
        mul_le_mul_of_nonneg_right h2 (Real.log_natCast_nonneg _)
    _ = (((r : ℝ) + 2) * Real.log (Fintype.card A)) * (3 / 4 : ℝ) ^ k := by ring

private theorem summable_log_wordComplexity_div_pow {A : Type*} [Finite A]
    {p : ℕ} (hp : 2 ≤ p) (Ω : Set (ℕ → A)) (r : ℕ) :
    Summable (fun k : ℕ ↦ Real.log (wordComplexity Ω (r + 1 + k)) / ((p : ℝ) ^ k)) := by
  cases nonempty_fintype A
  refine Summable.of_nonneg_of_le
    (fun k ↦ div_nonneg (Real.log_natCast_nonneg _) (pow_nonneg (Nat.cast_nonneg p) k))
    (log_wordComplexity_div_pow_le_geom hp Ω r)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)

private theorem tsum_log_wordComplexity_div_pow_le {A : Type*} [Fintype A]
    {p : ℕ} (hp : 2 ≤ p) (Ω : Set (ℕ → A)) (r : ℕ) :
    (∑' k : ℕ, Real.log (wordComplexity Ω (r + 1 + k)) / ((p : ℝ) ^ k)) ≤
      4 * ((r : ℝ) + 2) * Real.log (Fintype.card A) := by
  have hle := Summable.tsum_le_tsum (log_wordComplexity_div_pow_le_geom hp Ω r)
    (summable_log_wordComplexity_div_pow hp Ω r)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hle
  linarith

/-- Summation-by-parts bound for a monotone non-negative sequence `b` weighted by a difference
`δ k - δ (k + 1)` with `|δ k| ≤ 1`. -/
private theorem abs_sum_range_sub_mul_le_two_mul {δ b : ℕ → ℝ}
    (hδ : ∀ k, |δ k| ≤ 1) (hb0 : 0 ≤ b 0) (hbm : Monotone b) (m : ℕ) :
    |∑ k ∈ Finset.range m, (δ k - δ (k + 1)) * b k| ≤ 2 * b m := by
  have hid : ∑ k ∈ Finset.range m, (δ k - δ (k + 1)) * b k =
      (δ 0 * b 0 - δ m * b m) + ∑ k ∈ Finset.range m, δ (k + 1) * (b (k + 1) - b k) := by
    rw [← Finset.sum_range_sub' (fun k ↦ δ k * b k) m, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hid]
  have hbm_nonneg : 0 ≤ b m := le_trans hb0 (hbm (Nat.zero_le m))
  have h1 : |δ 0 * b 0 - δ m * b m| ≤ b 0 + b m := by
    calc
      |δ 0 * b 0 - δ m * b m| ≤ |δ 0 * b 0| + |δ m * b m| := abs_sub _ _
      _ = |δ 0| * b 0 + |δ m| * b m := by
        rw [abs_mul, abs_mul, abs_of_nonneg hb0, abs_of_nonneg hbm_nonneg]
      _ ≤ 1 * b 0 + 1 * b m := add_le_add (mul_le_mul_of_nonneg_right (hδ 0) hb0)
        (mul_le_mul_of_nonneg_right (hδ m) hbm_nonneg)
      _ = b 0 + b m := by ring
  have h2 : |∑ k ∈ Finset.range m, δ (k + 1) * (b (k + 1) - b k)| ≤ b m - b 0 := by
    calc
      |∑ k ∈ Finset.range m, δ (k + 1) * (b (k + 1) - b k)|
        ≤ ∑ k ∈ Finset.range m, |δ (k + 1) * (b (k + 1) - b k)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range m, (b (k + 1) - b k) := Finset.sum_le_sum fun k _ ↦ by
        have hdiff : 0 ≤ b (k + 1) - b k := sub_nonneg.mpr (hbm (Nat.le_succ k))
        rw [abs_mul, abs_of_nonneg hdiff]
        simpa using mul_le_mul_of_nonneg_right (hδ (k + 1)) hdiff
      _ = b m - b 0 := Finset.sum_range_sub b m
  linarith [abs_add_le (δ 0 * b 0 - δ m * b m)
    (∑ k ∈ Finset.range m, δ (k + 1) * (b (k + 1) - b k))]

private theorem log_projCard_natBox1D_multiplicativeShift {A : Type*} [Finite A]
    (p : ℕ) (hp : 2 ≤ p) (Ω : Set (ℕ → A)) (hΩ : Ω.Nonempty) (N : ℕ) :
    Real.log (projCard (natBox1D N) (multiplicativeShift p Ω)) =
      ∑ k ∈ Finset.range (Nat.log p N + 1),
        (multChainCount p N (k + 1) : ℝ) * Real.log (wordComplexity Ω (k + 1)) := by
  rw [projCard_natBox1D_multiplicativeShift p hp Ω hΩ N]
  have hIcc : Finset.Icc 1 (Nat.log p N + 1) = Finset.Ico 1 (Nat.log p N + 1 + 1) := rfl
  rw [hIcc, Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel, Nat.cast_prod, Real.log_prod]
  · refine Finset.sum_congr rfl fun k _ ↦ by rw [add_comm 1 k, Nat.cast_pow, Real.log_pow]
  · intro k _; rw [Nat.cast_ne_zero]
    exact ne_of_gt (Nat.pow_pos ((wordComplexity_pos_iff (n := 1 + k)).mpr hΩ))

private theorem multChainCount_cast_sub_exact (p N k : ℕ) (hp : 2 ≤ p) :
    (multChainCount p N (k + 1) : ℝ) -
      (N : ℝ) * (1 - 1 / (p : ℝ)) ^ 2 / (p : ℝ) ^ k =
    ((((N / p ^ k : ℕ) : ℝ) - ((N / p ^ (k + 1) : ℕ) : ℝ)) -
      ((N : ℝ) / (p : ℝ) ^ k - (N : ℝ) / (p : ℝ) ^ (k + 1))) -
    ((((N / p ^ (k + 1) : ℕ) : ℝ) - ((N / p ^ (k + 2) : ℕ) : ℝ)) -
      ((N : ℝ) / (p : ℝ) ^ (k + 1) - (N : ℝ) / (p : ℝ) ^ (k + 2))) := by
  have hle1 : N / p ^ (k + 1) ≤ N / p ^ k :=
    Nat.div_le_div_left (Nat.pow_le_pow_right (by omega) (Nat.le_succ k))
      (Nat.one_le_pow _ _ (by omega))
  have hle2 : N / p ^ (k + 2) ≤ N / p ^ (k + 1) :=
    Nat.div_le_div_left (Nat.pow_le_pow_right (by omega) (Nat.le_succ (k + 1)))
      (Nat.one_le_pow _ _ (by omega))
  have hle3 : N / p ^ (k + 1) - N / p ^ (k + 2) ≤ N / p ^ k - N / p ^ (k + 1) := by
    have hsum := Finset.card_filter_add_card_filter_not
      (s := Finset.Ioc (N / p ^ (k + 1)) (N / p ^ k)) (fun i ↦ p ∣ i)
    have hdiv1 : N / p ^ k / p = N / p ^ (k + 1) := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ]
    have hdiv2 : N / p ^ (k + 1) / p = N / p ^ (k + 2) := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ]
    rw [card_filter_dvd_Ioc hp, Nat.card_Ioc, hdiv1, hdiv2] at hsum
    omega
  have hmcc : (multChainCount p N (k + 1) : ℝ) =
      (((N / p ^ k : ℕ) : ℝ) - ((N / p ^ (k + 1) : ℕ) : ℝ)) -
        (((N / p ^ (k + 1) : ℕ) : ℝ) - ((N / p ^ (k + 2) : ℕ) : ℝ)) := by
    rw [multChainCount_def, Nat.add_sub_cancel, Nat.cast_sub hle3,
      Nat.cast_sub hle1, Nat.cast_sub hle2]
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hexact : (N : ℝ) * (1 - 1 / (p : ℝ)) ^ 2 / (p : ℝ) ^ k =
      ((N : ℝ) / (p : ℝ) ^ k - (N : ℝ) / (p : ℝ) ^ (k + 1)) -
        ((N : ℝ) / (p : ℝ) ^ (k + 1) - (N : ℝ) / (p : ℝ) ^ (k + 2)) := by
    rw [pow_succ (p : ℝ) (k + 1), pow_succ (p : ℝ) k]; field_simp [hp0]
  rw [hmcc, hexact]; ring

private theorem abs_chain_delta_le_one (p N k : ℕ) (hp : 2 ≤ p) :
    |(((N / p ^ k : ℕ) : ℝ) - ((N / p ^ (k + 1) : ℕ) : ℝ)) -
      ((N : ℝ) / (p : ℝ) ^ k - (N : ℝ) / (p : ℝ) ^ (k + 1))| ≤ 1 := by
  have hbound : ∀ m : ℕ, 0 ≤ (N : ℝ) / (p : ℝ) ^ m - ((N / p ^ m : ℕ) : ℝ) ∧
      (N : ℝ) / (p : ℝ) ^ m - ((N / p ^ m : ℕ) : ℝ) ≤ 1 := fun m ↦ by
    have hpow_pos : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.mpr (by omega)) m
    have h1r : ((N / p ^ m : ℕ) : ℝ) * (p : ℝ) ^ m ≤ (N : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self N (p ^ m)
    have h2 : N < (N / p ^ m + 1) * p ^ m := by
      rw [mul_comm]; exact Nat.lt_mul_div_succ N (Nat.one_le_pow _ _ (by omega))
    have h2r : (N : ℝ) ≤ (((N / p ^ m : ℕ) : ℝ) + 1) * (p : ℝ) ^ m := by
      exact_mod_cast le_of_lt h2
    exact ⟨by rwa [sub_nonneg, le_div_iff₀ hpow_pos],
      by rw [sub_le_iff_le_add, div_le_iff₀ hpow_pos]; linarith⟩
  rw [abs_le]; constructor <;> linarith [hbound k, hbound (k + 1)]

private theorem abs_log_projCard_sub_partialSum_le {A : Type*} [Fintype A]
    (p : ℕ) (hp : 2 ≤ p) (Ω : Set (ℕ → A)) (hΩ : Ω.Nonempty) (N : ℕ) :
    |Real.log (projCard (natBox1D N) (multiplicativeShift p Ω)) -
      ∑ k ∈ Finset.range (Nat.log p N + 1),
        ((N : ℝ) * (1 - 1 / (p : ℝ)) ^ 2 / (p : ℝ) ^ k) *
          Real.log (wordComplexity Ω (k + 1))| ≤
      4 * Real.log (Fintype.card A) * ((Nat.log p N : ℝ) + 1) := by
  rw [log_projCard_natBox1D_multiplicativeShift p hp Ω hΩ N, ← Finset.sum_sub_distrib]
  let δ : ℕ → ℝ := fun k ↦ (((N / p ^ k : ℕ) : ℝ) - ((N / p ^ (k + 1) : ℕ) : ℝ)) -
    ((N : ℝ) / (p : ℝ) ^ k - (N : ℝ) / (p : ℝ) ^ (k + 1))
  let b : ℕ → ℝ := fun k ↦ Real.log (wordComplexity Ω (k + 1))
  have hcongr : ∑ k ∈ Finset.range (Nat.log p N + 1),
      ((multChainCount p N (k + 1) : ℝ) * Real.log (wordComplexity Ω (k + 1)) -
        ((N : ℝ) * (1 - 1 / (p : ℝ)) ^ 2 / (p : ℝ) ^ k) *
          Real.log (wordComplexity Ω (k + 1))) =
      ∑ k ∈ Finset.range (Nat.log p N + 1), (δ k - δ (k + 1)) * b k :=
    Finset.sum_congr rfl fun k _ ↦ by rw [← sub_mul, multChainCount_cast_sub_exact p N k hp]
  rw [hcongr]
  have hbm : Monotone b := fun i j hij ↦
    Real.log_le_log (Nat.cast_pos.mpr ((wordComplexity_pos_iff (n := i + 1)).mpr hΩ))
      (by exact_mod_cast wordComplexity_monotone Ω (Nat.add_le_add_right hij 1))
  have habs := abs_sum_range_sub_mul_le_two_mul
    (fun k ↦ abs_chain_delta_le_one p N k hp) (Real.log_natCast_nonneg _) hbm (Nat.log p N + 1)
  have hlog := log_wordComplexity_le_mul_log_card Ω (Nat.log p N + 1 + 1)
  have hcast : ((Nat.log p N + 1 + 1 : ℕ) : ℝ) ≤ 2 * ((Nat.log p N : ℝ) + 1) := by
    push_cast; linarith
  nlinarith [Real.log_natCast_nonneg (Fintype.card A)]

private theorem tail_multiplicativeShiftEntropy_le {A : Type*} [Fintype A]
    (p : ℕ) (hp : 2 ≤ p) (Ω : Set (ℕ → A)) (N m : ℕ) (hm : Nat.log p N ≤ m) :
    (1 - 1 / (p : ℝ)) ^ 2 *
      (∑' k : ℕ, ((N : ℝ) / ((p : ℝ) ^ (m + k))) *
        Real.log (wordComplexity Ω (m + 1 + k))) ≤
      4 * (p : ℝ) * Real.log (Fintype.card A) * ((m : ℝ) + 2) := by
  have hN_le : (N : ℝ) ≤ (p : ℝ) ^ (m + 1) := by
    by_cases hN : N = 0
    · subst hN; rw [Nat.cast_zero]; exact pow_nonneg (Nat.cast_nonneg p) (m + 1)
    · exact_mod_cast le_of_lt ((Nat.log_lt_iff_lt_pow (by omega) hN).mp (Nat.lt_succ_of_le hm))
  have hN_div : (N : ℝ) / (p : ℝ) ^ m ≤ (p : ℝ) := by
    rw [div_le_iff₀ (pow_pos (Nat.cast_pos.mpr (by omega)) m), ← pow_succ']; exact hN_le
  have hfactor : (∑' k : ℕ, ((N : ℝ) / ((p : ℝ) ^ (m + k))) *
      Real.log (wordComplexity Ω (m + 1 + k))) =
      ((N : ℝ) / (p : ℝ) ^ m) *
        ∑' k : ℕ, Real.log (wordComplexity Ω (m + 1 + k)) / ((p : ℝ) ^ k) := by
    rw [← tsum_mul_left]; refine tsum_congr fun k ↦ by rw [pow_add]; ring
  rw [hfactor]
  have hp1 : (1 - 1 / (p : ℝ)) ^ 2 ≤ 1 := by
    have : 1 / (p : ℝ) ≤ 1 := div_le_one_of_le₀ (by norm_cast; omega) (Nat.cast_nonneg p)
    have : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
    nlinarith
  have htsum_nonneg : 0 ≤ ∑' k : ℕ, Real.log (wordComplexity Ω (m + 1 + k)) / ((p : ℝ) ^ k) :=
    tsum_nonneg fun k ↦ div_nonneg (Real.log_natCast_nonneg _) (pow_nonneg (Nat.cast_nonneg p) k)
  have hmul := mul_le_mul hp1
    (mul_le_mul hN_div (tsum_log_wordComplexity_div_pow_le hp Ω m)
      htsum_nonneg (Nat.cast_nonneg p))
    (mul_nonneg (by positivity) htsum_nonneg) (by norm_num)
  linarith

private theorem abs_log_projCard_multiplicativeShift_sub_le_explicit {A : Type*} [Fintype A]
    (p : ℕ) (hp : 2 ≤ p) (Ω : Set (ℕ → A)) (hΩ : Ω.Nonempty) (N : ℕ) :
    |Real.log (projCard (natBox1D N) (multiplicativeShift p Ω)) -
      (N : ℝ) * multiplicativeShiftEntropy p Ω| ≤
      (4 + 12 * (p : ℝ)) * Real.log (Fintype.card A) * ((Nat.log p N : ℝ) + 1) := by
  let r := Nat.log p N
  have hsum : Summable (fun k : ℕ ↦ Real.log (wordComplexity Ω (k + 1)) / ((p : ℝ) ^ k)) := by
    simpa [add_comm 1] using summable_log_wordComplexity_div_pow hp Ω 0
  have hsplit := hsum.sum_add_tsum_nat_add (r + 1)
  have hent : (N : ℝ) * multiplicativeShiftEntropy p Ω =
      (∑ k ∈ Finset.range (r + 1),
        ((N : ℝ) * (1 - 1 / (p : ℝ)) ^ 2 / (p : ℝ) ^ k) *
          Real.log (wordComplexity Ω (k + 1))) +
      (1 - 1 / (p : ℝ)) ^ 2 *
        ∑' k : ℕ, ((N : ℝ) / ((p : ℝ) ^ (r + 1 + k))) *
          Real.log (wordComplexity Ω (r + 1 + 1 + k)) := by
    rw [multiplicativeShiftEntropy_def, ← hsplit, ← mul_assoc, mul_add,
      Finset.mul_sum, mul_comm (N : ℝ) ((1 - 1 / (p : ℝ)) ^ 2), mul_assoc, ← tsum_mul_left]
    congr 1
    · exact Finset.sum_congr rfl fun k _ ↦ by ring
    · congr 1; refine tsum_congr fun k ↦ ?_
      have hk : k + (r + 1) + 1 = r + 1 + 1 + k := by omega
      have hk' : k + (r + 1) = r + 1 + k := by omega
      rw [hk, hk']; ring
  have htail_nonneg : 0 ≤ (1 - 1 / (p : ℝ)) ^ 2 *
      ∑' k : ℕ, ((N : ℝ) / ((p : ℝ) ^ (r + 1 + k))) *
        Real.log (wordComplexity Ω (r + 1 + 1 + k)) :=
    mul_nonneg (sq_nonneg _) (tsum_nonneg fun k ↦
      mul_nonneg (div_nonneg (Nat.cast_nonneg N) (pow_nonneg (Nat.cast_nonneg p) _))
        (Real.log_natCast_nonneg _))
  have h1 := tail_multiplicativeShiftEntropy_le p hp Ω N (r + 1) (Nat.le_succ r)
  have h2 : ((r + 1 : ℕ) : ℝ) + 2 ≤ 3 * ((r : ℝ) + 1) := by
    push_cast; linarith [Nat.cast_nonneg (α := ℝ) r]
  have htail_le : (1 - 1 / (p : ℝ)) ^ 2 *
      (∑' k : ℕ, ((N : ℝ) / ((p : ℝ) ^ (r + 1 + k))) *
        Real.log (wordComplexity Ω (r + 1 + 1 + k))) ≤
      12 * (p : ℝ) * Real.log (Fintype.card A) * ((r : ℝ) + 1) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) p, Real.log_natCast_nonneg (Fintype.card A)]
  have hpart := abs_log_projCard_sub_partialSum_le p hp Ω hΩ N
  have hsub := abs_sub
    (Real.log (projCard (natBox1D N) (multiplicativeShift p Ω)) -
      ∑ k ∈ Finset.range (r + 1),
        ((N : ℝ) * (1 - 1 / (p : ℝ)) ^ 2 / (p : ℝ) ^ k) * Real.log (wordComplexity Ω (k + 1)))
    ((1 - 1 / (p : ℝ)) ^ 2 *
      ∑' k : ℕ, ((N : ℝ) / ((p : ℝ) ^ (r + 1 + k))) * Real.log (wordComplexity Ω (r + 1 + 1 + k)))
  rw [hent, sub_add_eq_sub_sub]
  rw [abs_of_nonneg htail_nonneg] at hsub
  linarith

/-- Uniform $O(\log_p N + 1)$ remainder bound for the $1$-dimensional $p$-multiplicative shift
$X_\Omega^p$ on $\mathbb{Z}_N$ (`banaxialextension.tex` lines 531--541). -/
theorem abs_log_projCard_multiplicativeShift_sub_le {A : Type*} [Finite A]
    (p : ℕ) (hp : 2 ≤ p) (Ω : Set (ℕ → A)) (hΩ : Ω.Nonempty) :
    ∃ C ≥ 0, ∀ N ≥ 1,
      |Real.log (projCard (natBox1D N) (multiplicativeShift p Ω)) -
        (N : ℝ) * multiplicativeShiftEntropy p Ω| ≤
      C * ((Nat.log p N : ℝ) + 1) := by
  cases nonempty_fintype A
  refine ⟨(4 + 12 * (p : ℝ)) * Real.log (Fintype.card A),
    mul_nonneg (by positivity) (Real.log_natCast_nonneg _),
    fun N _ ↦ abs_log_projCard_multiplicativeShift_sub_le_explicit p hp Ω hΩ N⟩

private theorem sq_le_two_pow_add_one (r : ℕ) : r * r ≤ 2 ^ r + 1 := by
  induction r with
  | zero => omega
  | succ r ih =>
    rcases r with _ | _ | _ | r <;> try omega
    have hpow : 2 ^ (r + 1 + 1 + 1 + 1) = 2 * 2 ^ (r + 1 + 1 + 1) := by rw [pow_succ']
    nlinarith

private theorem tendsto_nat_log_add_one_div_atTop {p : ℕ} (hp : 2 ≤ p) :
    Tendsto (fun N : ℕ ↦ ((Nat.log p (N + 1) : ℝ) + 1) / ((N + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
  have hcast : Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hlog : Tendsto (fun N : ℕ ↦ (Nat.log p (N + 1) : ℝ) / ((N + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero (g := fun N : ℕ ↦ Real.sqrt (2 / ((N + 1 : ℕ) : ℝ)))
      (fun N ↦ by positivity) (fun N ↦ ?_) ?_
    · let r := Nat.log p (N + 1)
      have hr2 : r * r ≤ N + 2 :=
        le_trans (sq_le_two_pow_add_one r)
          (Nat.add_le_add_right (le_trans (Nat.pow_le_pow_left hp r)
            (Nat.pow_log_le_self p (by omega))) 1)
      have hr2_real : ((r : ℝ)) ^ 2 ≤ 2 * ((N + 1 : ℕ) : ℝ) := by
        have h1 : (r : ℝ) * (r : ℝ) ≤ ((N + 2 : ℕ) : ℝ) := by exact_mod_cast hr2
        push_cast at h1 ⊢; linarith
      have hNpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
      have hsq : ((r : ℝ) / ((N + 1 : ℕ) : ℝ)) ^ 2 ≤ 2 / ((N + 1 : ℕ) : ℝ) := by
        rw [div_pow, div_le_iff₀ (sq_pos_of_pos hNpos)]
        calc
          (r : ℝ) ^ 2 ≤ 2 * ((N + 1 : ℕ) : ℝ) := hr2_real
          _ = 2 / ((N + 1 : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ) ^ 2 := by field_simp [ne_of_gt hNpos]
      rw [← Real.sqrt_sq (div_nonneg (Nat.cast_nonneg r) (le_of_lt hNpos))]
      exact Real.sqrt_le_sqrt hsq
    · have hsqrt := (Real.continuous_sqrt.tendsto 0).comp
        ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop hcast)
      rwa [Real.sqrt_zero] at hsqrt
  simpa [add_div] using hlog.add ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hcast)

/-- The normalized logarithmic block complexity of the $1$-dimensional $p$-multiplicative shift
$X_\Omega^p$ converges to `multiplicativeShiftEntropy p Ω`
(`banaxialextension.tex` lines 531--536). -/
theorem tendsto_log_projCard_multiplicativeShift_div {A : Type*} [Finite A]
    (p : ℕ) (hp : 2 ≤ p) (Ω : Set (ℕ → A)) (hΩ : Ω.Nonempty) :
    Tendsto (fun N : ℕ ↦
      Real.log (projCard (natBox1D (N + 1)) (multiplicativeShift p Ω)) / ((N + 1 : ℕ) : ℝ))
      atTop (𝓝 (multiplicativeShiftEntropy p Ω)) := by
  cases nonempty_fintype A
  rw [← tendsto_sub_nhds_zero_iff]
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  let C := (4 + 12 * (p : ℝ)) * Real.log (Fintype.card A)
  refine squeeze_zero
    (g := fun N : ℕ ↦ C * (((Nat.log p (N + 1) : ℝ) + 1) / ((N + 1 : ℕ) : ℝ)))
    (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
    (by simpa using (tendsto_nat_log_add_one_div_atTop hp).const_mul C)
  have hNpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hsub :
      Real.log (projCard (natBox1D (N + 1)) (multiplicativeShift p Ω)) / ((N + 1 : ℕ) : ℝ) -
        multiplicativeShiftEntropy p Ω =
      (Real.log (projCard (natBox1D (N + 1)) (multiplicativeShift p Ω)) -
        ((N + 1 : ℕ) : ℝ) * multiplicativeShiftEntropy p Ω) / ((N + 1 : ℕ) : ℝ) := by
    field_simp [ne_of_gt hNpos]
  rw [Real.norm_eq_abs, hsub, abs_div, abs_of_pos hNpos, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (abs_log_projCard_multiplicativeShift_sub_le_explicit p hp Ω hΩ (N + 1)) (le_of_lt hNpos)

/-- **Theorem 3.3(1)** (`banaxialextension.tex` lines 532--536):
For any $p \ge 2$, any nonempty shift $\Omega \subseteq A^{\mathbb{N}}$ over a finite alphabet $A$,
any sequence $x : \mathbb{N} \to \mathbb{N}$ with $x_n \ge 1$, and any sequence
$a : \mathbb{N} \to \mathbb{R}$ with $\lim_{n \to \infty} a_n = \infty$, setting
$r_n = \lfloor \log_p x_n \rfloor$, the remainder
$$\left(\log |\mathcal{P}(\mathbb{Z}_{x_n}, X_\Omega^p)| - x_n h(X_\Omega^p)\right)
  - \left(1 - \frac{1}{p}\right)^2 \sum_{k=0}^\infty \frac{x_n}{p^{r_n + k}}
      \log |\Omega_{r_n + 1 + k}|$$
is $o(a_n x_n)$. -/
theorem theorem_3_3_part1 {A : Type*} [Finite A]
    (p : ℕ) (hp : 2 ≤ p) (Ω : Set (ℕ → A)) (hΩ : Ω.Nonempty)
    (x : ℕ → ℕ) (hx : ∀ n, 1 ≤ x n)
    (a : ℕ → ℝ) (ha : Tendsto a atTop atTop) :
    Tendsto (fun n : ℕ ↦
      let r_n := Nat.log p (x n)
      (((Real.log (projCard (natBox1D (x n)) (multiplicativeShift p Ω)) -
          (x n : ℝ) * multiplicativeShiftEntropy p Ω) -
        (1 - 1 / (p : ℝ)) ^ 2 *
          ∑' k : ℕ, ((x n : ℝ) / ((p : ℝ) ^ (r_n + k))) *
            Real.log (wordComplexity Ω (r_n + 1 + k))) /
        (a n * (x n : ℝ))))
      atTop (𝓝 0) := by
  cases nonempty_fintype A
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  let C := (4 + 20 * (p : ℝ)) * Real.log (Fintype.card A)
  have hbound : ∀ n : ℕ,
      let r_n := Nat.log p (x n)
      |(Real.log (projCard (natBox1D (x n)) (multiplicativeShift p Ω)) -
          (x n : ℝ) * multiplicativeShiftEntropy p Ω) -
        (1 - 1 / (p : ℝ)) ^ 2 *
          ∑' k : ℕ, ((x n : ℝ) / ((p : ℝ) ^ (r_n + k))) *
            Real.log (wordComplexity Ω (r_n + 1 + k))| ≤
      (2 * C) * (x n : ℝ) := fun n ↦ by
    let r_n := Nat.log p (x n)
    have h1 := abs_log_projCard_multiplicativeShift_sub_le_explicit p hp Ω hΩ (x n)
    have h2 := tail_multiplicativeShiftEntropy_le p hp Ω (x n) r_n le_rfl
    have h2_nonneg : 0 ≤ (1 - 1 / (p : ℝ)) ^ 2 *
        ∑' k : ℕ, ((x n : ℝ) / ((p : ℝ) ^ (r_n + k))) *
          Real.log (wordComplexity Ω (r_n + 1 + k)) :=
      mul_nonneg (sq_nonneg _) (tsum_nonneg fun k ↦
        mul_nonneg (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg p) _))
          (Real.log_natCast_nonneg _))
    have h2' : (1 - 1 / (p : ℝ)) ^ 2 *
        (∑' k : ℕ, ((x n : ℝ) / ((p : ℝ) ^ (r_n + k))) *
          Real.log (wordComplexity Ω (r_n + 1 + k))) ≤
        8 * (p : ℝ) * Real.log (Fintype.card A) * ((r_n : ℝ) + 1) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) r_n, Nat.cast_nonneg (α := ℝ) p,
        Real.log_natCast_nonneg (Fintype.card A)]
    have hr_le_x : (r_n : ℝ) + 1 ≤ 2 * (x n : ℝ) := by
      have : (r_n : ℝ) ≤ (x n : ℝ) := Nat.cast_le.mpr (Nat.log_le_self p (x n))
      linarith [Nat.one_le_cast (α := ℝ).mpr (hx n)]
    have hsub := abs_sub
      (Real.log (projCard (natBox1D (x n)) (multiplicativeShift p Ω)) -
        (x n : ℝ) * multiplicativeShiftEntropy p Ω)
      ((1 - 1 / (p : ℝ)) ^ 2 *
        ∑' k : ℕ, ((x n : ℝ) / ((p : ℝ) ^ (r_n + k))) *
          Real.log (wordComplexity Ω (r_n + 1 + k)))
    rw [abs_of_nonneg h2_nonneg] at hsub
    have hC_nonneg : 0 ≤ C := mul_nonneg (by positivity) (Real.log_natCast_nonneg _)
    nlinarith
  refine squeeze_zero' (g := fun n : ℕ ↦ (2 * C) / a n)
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    ((tendsto_const_nhds (x := 2 * C)).div_atTop ha)
  filter_upwards [ha.eventually_gt_atTop 0] with n han
  have hxpos : (0 : ℝ) < (x n : ℝ) := Nat.cast_pos.mpr (hx n)
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos han, abs_of_pos hxpos,
    div_le_iff₀ (mul_pos han hxpos)]
  calc
    |(Real.log (projCard (natBox1D (x n)) (multiplicativeShift p Ω)) -
        (x n : ℝ) * multiplicativeShiftEntropy p Ω) -
      (1 - 1 / (p : ℝ)) ^ 2 *
        ∑' k : ℕ, ((x n : ℝ) / ((p : ℝ) ^ (Nat.log p (x n) + k))) *
          Real.log (wordComplexity Ω (Nat.log p (x n) + 1 + k))|
      ≤ (2 * C) * (x n : ℝ) := hbound n
    _ = (2 * C) / a n * (a n * (x n : ℝ)) := by field_simp [ne_of_gt han]

/-- **Theorem 3.3(2)** (`banaxialextension.tex` lines 537--540):
If $x_n = p^n + k$ or $x_n = p^n - k$ with $1 \le k \le p$, then
$\log |\mathcal{P}(\mathbb{Z}_{x_n}, X_\Omega^p)| - x_n h(X_\Omega^p) = O(n)$. -/
theorem theorem_3_3_part2 {A : Type*} [Finite A]
    (p : ℕ) (hp : 2 ≤ p) (Ω : Set (ℕ → A)) (hΩ : Ω.Nonempty)
    (x : ℕ → ℕ)
    (hx : ∀ n ≥ 1, ∃ k ∈ Finset.Icc 1 p, x n = p ^ n + k ∨ x n = p ^ n - k) :
    ∃ C > 0, ∀ n ≥ 1,
      |Real.log (projCard (natBox1D (x n)) (multiplicativeShift p Ω)) -
        (x n : ℝ) * multiplicativeShiftEntropy p Ω| ≤ C * (n : ℝ) := by
  cases nonempty_fintype A
  let C₀ := (4 + 12 * (p : ℝ)) * Real.log (Fintype.card A)
  have hC₀ : 0 ≤ C₀ := mul_nonneg (by positivity) (Real.log_natCast_nonneg _)
  refine ⟨3 * C₀ + 1, by linarith, fun n hn ↦ ?_⟩
  rcases hx n hn with ⟨k, hk, hxk⟩
  have hkp : k ≤ p := (Finset.mem_Icc.mp hk).2
  have hxn_lt : x n < p ^ (n + 2) := by
    have hpn : p ≤ p ^ n := by simpa using Nat.pow_le_pow_right (by omega) hn
    have hpow2 : p ^ (n + 2) = p ^ n * (p * p) := by rw [pow_add, pow_two]
    have hp4 : 4 ≤ p * p := Nat.mul_le_mul hp hp
    rcases hxk with hadd | hsub
    · nlinarith
    · nlinarith [Nat.sub_le (p ^ n) k]
  have hlog_le : Nat.log p (x n) ≤ n + 1 := by
    by_cases hx0 : x n = 0
    · simp [hx0]
    · have := (Nat.log_lt_iff_lt_pow (by omega) hx0).mpr hxn_lt; omega
  have hlog_real : (Nat.log p (x n) : ℝ) + 1 ≤ 3 * (n : ℝ) := by
    have : (Nat.log p (x n) : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hlog_le
    linarith [Nat.one_le_cast (α := ℝ).mpr hn]
  have h1 := abs_log_projCard_multiplicativeShift_sub_le_explicit p hp Ω hΩ (x n)
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

/-! ### 3. Full $(d - 1)$-axial extension $E^{d-1} \times X$ on $\mathcal{T}_d$ and Theorem 3.4 -/

private def stripHead {α : Type*} [DecidableEq α] (c : α) : List α → List α
  | [] => []
  | a :: l => if a = c then stripHead c l else a :: l

private def countHead {α : Type*} [DecidableEq α] (c : α) : List α → ℕ
  | [] => 0
  | a :: l => if a = c then countHead c l + 1 else 0

private theorem replicate_countHead_append_stripHead {α : Type*} [DecidableEq α]
    (c : α) (l : List α) :
    List.replicate (countHead c l) c ++ stripHead c l = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [countHead, stripHead]
    split_ifs with h
    · subst h
      rw [Nat.add_comm, List.replicate_add, List.replicate_one, List.singleton_append,
        List.cons_append, ih]
    · rfl

private theorem head?_stripHead_ne {α : Type*} [DecidableEq α] (c : α) (l : List α) :
    (stripHead c l).head? ≠ some c := by
  induction l with
  | nil => simp [stripHead]
  | cons a l ih =>
    rw [stripHead]
    split_ifs with h
    · exact ih
    · simp [h]

private theorem stripHead_replicate_append {α : Type*} [DecidableEq α] (c : α)
    {l : List α} (hl : l.head? ≠ some c) (k : ℕ) :
    stripHead c (List.replicate k c ++ l) = l := by
  induction k with
  | zero =>
    cases l with
    | nil => rfl
    | cons a t =>
      have hne : a ≠ c := fun h ↦ hl (by simp [h])
      simp [stripHead, hne]
  | succ k ih =>
    simp [List.replicate_succ, stripHead, ih]

private theorem countHead_replicate_append {α : Type*} [DecidableEq α] (c : α)
    {l : List α} (hl : l.head? ≠ some c) (k : ℕ) :
    countHead c (List.replicate k c ++ l) = k := by
  induction k with
  | zero =>
    cases l with
    | nil => rfl
    | cons a t =>
      have hne : a ≠ c := fun h ↦ hl (by simp [h])
      simp [countHead, hne]
  | succ k ih =>
    simp [List.replicate_succ, countHead, ih]

private theorem toList_of_pow {α : Type*} (c : α) (k : ℕ) :
    ((FreeMonoid.of c) ^ k).toList = List.replicate k c := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', FreeMonoid.toList_mul, FreeMonoid.toList_of, ih, List.replicate_succ,
      List.singleton_append]

private def NotEndsWith {d : ℕ} (c : Fin d) (g : FreeMonoid (Fin d)) : Prop :=
  g.toList.reverse.head? ≠ some c

private instance instDecidableNotEndsWith {d : ℕ} (c : Fin d) :
    DecidablePred (NotEndsWith c) :=
  fun g ↦ inferInstanceAs (Decidable (g.toList.reverse.head? ≠ some c))

private def trailBase {d : ℕ} (c : Fin d) (w : FreeMonoid (Fin d)) : FreeMonoid (Fin d) :=
  FreeMonoid.ofList (stripHead c w.toList.reverse).reverse

private def trailExp {d : ℕ} (c : Fin d) (w : FreeMonoid (Fin d)) : ℕ :=
  countHead c w.toList.reverse

private theorem trailBase_mul_pow_trailExp {d : ℕ} (c : Fin d) (w : FreeMonoid (Fin d)) :
    trailBase c w * (FreeMonoid.of c) ^ trailExp c w = w := by
  rw [FreeMonoid.ext_iff, FreeMonoid.toList_mul, trailBase, FreeMonoid.toList_ofList,
    toList_of_pow]
  have hrev := congr_arg List.reverse (replicate_countHead_append_stripHead c w.toList.reverse)
  simpa [trailExp, List.reverse_append] using hrev

private theorem notEndsWith_trailBase {d : ℕ} (c : Fin d) (w : FreeMonoid (Fin d)) :
    NotEndsWith c (trailBase c w) := by
  rw [NotEndsWith, trailBase, FreeMonoid.toList_ofList, List.reverse_reverse]
  exact head?_stripHead_ne c w.toList.reverse

private theorem length_trailBase_add_trailExp {d : ℕ} (c : Fin d) (w : FreeMonoid (Fin d)) :
    (trailBase c w).toList.length + trailExp c w = w.toList.length := by
  have h := congr_arg (fun u : FreeMonoid (Fin d) ↦ u.toList.length)
    (trailBase_mul_pow_trailExp c w)
  rwa [FreeMonoid.toList_mul, toList_of_pow, List.length_append, List.length_replicate] at h

private theorem trailBase_mul_pow {d : ℕ} (c : Fin d) {g : FreeMonoid (Fin d)}
    (hg : NotEndsWith c g) (k : ℕ) :
    trailBase c (g * (FreeMonoid.of c) ^ k) = g := by
  rw [FreeMonoid.ext_iff, trailBase, FreeMonoid.toList_ofList, FreeMonoid.toList_mul,
    toList_of_pow, List.reverse_append, List.reverse_replicate,
    stripHead_replicate_append c hg k, List.reverse_reverse]

private theorem trailExp_mul_pow {d : ℕ} (c : Fin d) {g : FreeMonoid (Fin d)}
    (hg : NotEndsWith c g) (k : ℕ) :
    trailExp c (g * (FreeMonoid.of c) ^ k) = k := by
  rw [trailExp, FreeMonoid.toList_mul, toList_of_pow, List.reverse_append,
    List.reverse_replicate, countHead_replicate_append c hg k]

private theorem card_treeSphere_filter_notEndsWith {d : ℕ} (c : Fin d) {m : ℕ} (hm : 1 ≤ m) :
    ((treeSphere d m).filter (NotEndsWith c)).card = (d - 1) * d ^ (m - 1) := by
  have hcompl : ((treeSphere d m).filter (fun g ↦ ¬ NotEndsWith c g)) =
      (treeSphere d (m - 1)).map ⟨fun g' ↦ g' * FreeMonoid.of c, fun g₁ g₂ h ↦ by
        rw [FreeMonoid.ext_iff] at h ⊢
        simpa [FreeMonoid.toList_mul, FreeMonoid.toList_of] using h⟩ := by
    ext g
    simp only [Finset.mem_filter, mem_treeSphere, NotEndsWith, Classical.not_not, Finset.mem_map]
    constructor
    · rintro ⟨hlen, hhead⟩
      cases hrev : g.toList.reverse with
      | nil => simp [hrev] at hhead
      | cons a t =>
        have hac : a = c := by simpa [hrev] using hhead
        subst hac
        refine ⟨FreeMonoid.ofList t.reverse, ?_, ?_⟩
        · rw [FreeMonoid.toList_ofList, List.length_reverse]
          have hlen_rev : g.toList.reverse.length = m := by simpa using hlen
          rw [hrev, List.length_cons] at hlen_rev; omega
        · change FreeMonoid.ofList t.reverse * FreeMonoid.of a = g
          rw [FreeMonoid.ext_iff, FreeMonoid.toList_mul, FreeMonoid.toList_ofList,
            FreeMonoid.toList_of]
          simpa using (congr_arg List.reverse hrev).symm
    · rintro ⟨g', hg', hg⟩
      change g' * FreeMonoid.of c = g at hg; subst hg
      rw [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.length_append,
        List.length_singleton, hg', Nat.sub_add_cancel hm, List.reverse_append]
      exact ⟨rfl, rfl⟩
  have hsum : ((treeSphere d m).filter (NotEndsWith c)).card +
      ((treeSphere d m).filter (fun g ↦ ¬ NotEndsWith c g)).card = (treeSphere d m).card :=
    Finset.card_filter_add_card_filter_not (NotEndsWith c)
  rw [hcompl, Finset.card_map, card_treeSphere, card_treeSphere] at hsum
  have hpow : d ^ m = d * d ^ (m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']
  rw [hpow] at hsum
  rw [Nat.sub_mul, one_mul]
  omega

/-- Exact projection cardinality formula for the $(d - 1)$-full axial extension
$E^{d-1} \times X$ (`singleFullTreeAxialExtension d X`) on the $d$-tree ball $\Delta_n$:
$$|\mathcal{P}(\Delta_n, E^{d-1} \times X)|
  = |\mathcal{P}(\mathbb{Z}_{n+1}, X)|
    \prod_{i=1}^n |\mathcal{P}(\mathbb{Z}_i, X)|^{(d - 1) d^{n - i}}$$
(`banaxialextension.tex` lines 545--548, 562--566). -/
theorem projCard_treeBall_singleFullTreeAxialExtension {A : Type*} (d : ℕ) (hd : 2 ≤ d)
    (X : Set (ℕ → A)) (hX : X.Nonempty) (hinv : MapsTo (shift (1 : ℕ)) X X) (n : ℕ) :
    projCard (treeBall d n) (singleFullTreeAxialExtension d X) =
      projCard (natBox1D (n + 1)) X *
        ∏ i ∈ Finset.Icc 1 n, (projCard (natBox1D i) X) ^ ((d - 1) * d ^ (n - i)) := by
  classical
  let c : Fin d := ⟨d - 1, by omega⟩
  let R : Finset (FreeMonoid (Fin d)) := (treeBall d n).filter (NotEndsWith c)
  let L : FreeMonoid (Fin d) → ℕ := fun g ↦ n + 1 - g.toList.length
  have hentry : ∀ (g : R) (k : Fin (L g.1)),
      g.1 * (FreeMonoid.of c) ^ k.1 ∈ treeBall d n := by
    intro g k
    have hg : g.1.toList.length ≤ n := mem_treeBall.mp (Finset.mem_filter.mp g.2).1
    have hk : k.1 < n + 1 - g.1.toList.length := k.2
    rw [mem_treeBall, FreeMonoid.toList_mul, toList_of_pow, List.length_append,
      List.length_replicate]; omega
  have hmem_ext : ∀ t : FreeMonoid (Fin d) → A,
      t ∈ singleFullTreeAxialExtension d X ↔ ∀ g : FreeMonoid (Fin d), treeRay t g c ∈ X := by
    intro t
    rw [singleFullTreeAxialExtension_def, fullTreeAxialExtension_def, mem_treeAxialProduct_iff]
    constructor
    · intro ht g
      have hfac := fullAxialFactors_of_le (fun _ ↦ X) (le_refl c.1)
      have htc := ht g c
      rwa [hfac] at htc
    · intro ht g i
      by_cases hi : i.1 < d - 1
      · rw [fullAxialFactors_of_lt _ hi]; exact mem_univ _
      · have hic : i = c := Fin.ext (by have := i.2; change i.1 = d - 1; omega)
        subst hic
        rw [fullAxialFactors_of_le _ (le_refl c.1)]
        exact ht g
  let restrictMap : admissibleBlocks (singleFullTreeAxialExtension d X) (treeBall d n) →
      (∀ g : R, prefixBlocks X (L g.1)) :=
    fun u g ↦ ⟨fun k : Fin (L g.1) ↦ u.1 ⟨g.1 * (FreeMonoid.of c) ^ k.1, hentry g k⟩, by
      rcases mem_admissibleBlocks_iff.mp u.2 with ⟨t, ht, htu⟩
      rw [← htu]
      exact ⟨treeRay t g.1 c, (hmem_ext t).mp ht g.1, funext fun k ↦ treeRay_apply t g.1 c k.1⟩⟩
  have hbij : Function.Bijective restrictMap := by
    constructor
    · intro u₁ u₂ h
      ext ⟨w, hw⟩
      have hw' : w.toList.length ≤ n := mem_treeBall.mp hw
      let g₀ := trailBase c w
      let k₀ := trailExp c w
      have hlen₀ : g₀.toList.length + k₀ = w.toList.length := length_trailBase_add_trailExp c w
      have hg₀R : g₀ ∈ R :=
        Finset.mem_filter.mpr ⟨mem_treeBall.mpr (by omega), notEndsWith_trailBase c w⟩
      have hk₀ : k₀ < L g₀ := by dsimp [L]; omega
      have hcongr := congr_fun (congr_arg Subtype.val (congr_fun h ⟨g₀, hg₀R⟩)) ⟨k₀, hk₀⟩
      dsimp [restrictMap] at hcongr
      have hw_eq :
          (⟨g₀ * (FreeMonoid.of c) ^ k₀, hentry ⟨g₀, hg₀R⟩ ⟨k₀, hk₀⟩⟩ : treeBall d n) =
            ⟨w, hw⟩ := Subtype.ext (trailBase_mul_pow_trailExp c w)
      simpa [hw_eq] using hcongr
    · intro w
      rcases hX with ⟨x₀, hx₀⟩
      choose y hy hwy using fun g : R ↦ (mem_prefixBlocks_iff.mp (w g).2)
      let t : FreeMonoid (Fin d) → A := fun v ↦
        if hgR : trailBase c v ∈ R then y ⟨trailBase c v, hgR⟩ (trailExp c v) else x₀ (trailExp c v)
      have ht : t ∈ singleFullTreeAxialExtension d X := by
        rw [hmem_ext]
        intro g
        let g₀ := trailBase c g
        let k₀ := trailExp c g
        have hg₀_ne : NotEndsWith c g₀ := notEndsWith_trailBase c g
        have hgeq : g = g₀ * (FreeMonoid.of c) ^ k₀ := (trailBase_mul_pow_trailExp c g).symm
        have hray : treeRay t g c =
            shift k₀ (if hgR : g₀ ∈ R then y ⟨g₀, hgR⟩ else x₀) := by
          ext k
          rw [treeRay_apply, shift_apply]
          dsimp [t]
          rw [hgeq, mul_assoc, ← pow_add, trailBase_mul_pow c hg₀_ne (k₀ + k),
            trailExp_mul_pow c hg₀_ne (k₀ + k), add_comm k₀ k]
          split_ifs <;> rfl
        rw [hray]
        refine mapsTo_shift_of_mapsTo_one hinv k₀ ?_
        split_ifs with hgR
        · exact hy ⟨g₀, hgR⟩
        · exact hx₀
      refine ⟨⟨fun v : treeBall d n ↦ t v.1, mem_admissibleBlocks_iff.mpr ⟨t, ht, rfl⟩⟩, ?_⟩
      ext g k
      have hgne : NotEndsWith c g.1 := (Finset.mem_filter.mp g.2).2
      dsimp [restrictMap, t]
      rw [trailBase_mul_pow c hgne k.1, trailExp_mul_pow c hgne k.1, dite_eq_left g.2]
      exact congr_fun (hwy g) k
  rw [projCard_def, Nat.card_congr (Equiv.ofBijective restrictMap hbij), Nat.card_pi]
  simp only [← wordComplexity_def, projCard_natBox1D_eq_wordComplexity]
  rw [Finset.prod_coe_sort R (fun g ↦ wordComplexity X (L g))]
  have hmaps : ∀ g ∈ R, L g ∈ Finset.Icc 1 (n + 1) := fun g hg ↦ by
    have := mem_treeBall.mp (Finset.mem_filter.mp hg).1; rw [Finset.mem_Icc]; dsimp [L]; omega
  rw [← Finset.prod_fiberwise_of_maps_to hmaps]
  have hcongr_all :
      ∏ i ∈ Finset.Icc 1 (n + 1), ∏ g ∈ R.filter (fun g ↦ L g = i), wordComplexity X (L g) =
        ∏ i ∈ Finset.Icc 1 (n + 1), (wordComplexity X i) ^ (R.filter (fun g ↦ L g = i)).card := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Finset.prod_congr rfl (fun g hg ↦ by rw [(Finset.mem_filter.mp hg).2]), Finset.prod_const]
  rw [hcongr_all, Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1), mul_comm]
  congr 1
  · have htop : R.filter (fun g ↦ L g = n + 1) = {1} := by
      ext g; simp only [R, L, Finset.mem_filter, mem_treeBall, Finset.mem_singleton]
      refine ⟨fun ⟨_, hlen⟩ ↦ ?_, ?_⟩
      · rw [FreeMonoid.ext_iff, FreeMonoid.toList_one]
        exact List.eq_nil_of_length_eq_zero (by omega)
      · rintro rfl; simp [NotEndsWith, FreeMonoid.toList_one]
    rw [htop, Finset.card_singleton, pow_one]
  · refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hin : i ≤ n := (Finset.mem_Icc.mp hi).2
    have hfib : R.filter (fun g ↦ L g = i) =
        (treeSphere d (n + 1 - i)).filter (NotEndsWith c) := by
      ext g; simp only [R, L, Finset.mem_filter, mem_treeBall, mem_treeSphere]
      exact ⟨fun ⟨⟨_, hne⟩, _⟩ ↦ ⟨by omega, hne⟩, fun ⟨_, hne⟩ ↦ ⟨⟨by omega, hne⟩, by omega⟩⟩
    have hsub : n + 1 - i - 1 = n - i := by omega
    rw [hfib, card_treeSphere_filter_notEndsWith c (by omega : 1 ≤ n + 1 - i), hsub]

private theorem log_projCard_treeBall_singleFullTreeAxialExtension {A : Type*} [Finite A]
    (d : ℕ) (hd : 2 ≤ d) (X : Set (ℕ → A)) (hX : X.Nonempty)
    (hinv : MapsTo (shift (1 : ℕ)) X X) (n : ℕ) :
    Real.log (projCard (treeBall d n) (singleFullTreeAxialExtension d X)) =
      Real.log (wordComplexity X (n + 1)) +
        ∑ k ∈ Finset.range n,
          ((d : ℝ) - 1) * (d : ℝ) ^ (n - 1 - k) * Real.log (wordComplexity X (k + 1)) := by
  rw [projCard_treeBall_singleFullTreeAxialExtension d hd X hX hinv n]
  simp only [projCard_natBox1D_eq_wordComplexity]
  have hpos1 : (wordComplexity X (n + 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt ((wordComplexity_pos_iff (n := n + 1)).mpr hX))
  have hpos2 :
      ((∏ i ∈ Finset.Icc 1 n, (wordComplexity X i) ^ ((d - 1) * d ^ (n - i)) : ℕ) : ℝ) ≠ 0 := by
    rw [Nat.cast_ne_zero, Finset.prod_ne_zero_iff]
    intro i _; exact ne_of_gt (Nat.pow_pos ((wordComplexity_pos_iff (n := i)).mpr hX))
  rw [Nat.cast_mul, Real.log_mul hpos1 hpos2]
  congr 1
  have hIcc : Finset.Icc 1 n = Finset.Ico 1 (n + 1) := rfl
  rw [hIcc, Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel, Nat.cast_prod, Real.log_prod]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k < n := Finset.mem_range.mp hk
    have hsub : n - (1 + k) = n - 1 - k := by omega
    rw [hsub, add_comm 1 k, Nat.cast_pow, Real.log_pow, Nat.cast_mul,
      Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one, Nat.cast_pow]
  · intro k _
    rw [Nat.cast_ne_zero]
    exact ne_of_gt (Nat.pow_pos ((wordComplexity_pos_iff (n := 1 + k)).mpr hX))

private theorem card_treeBall_cast_mul_sub_one (d n : ℕ) :
    ((treeBall d n).card : ℝ) * ((d : ℝ) - 1) = (d : ℝ) ^ (n + 1) - 1 := by
  rw [card_treeBall, Nat.cast_sum]
  simpa using geom_sum_mul (d : ℝ) (n + 1)

private theorem abs_log_projCard_treeBall_sub_le_explicit {A : Type*} [Fintype A]
    (d : ℕ) (hd : 2 ≤ d) (X : Set (ℕ → A)) (hX : X.Nonempty)
    (hinv : MapsTo (shift (1 : ℕ)) X X) (n : ℕ) :
    |Real.log (projCard (treeBall d n) (singleFullTreeAxialExtension d X)) -
      ((treeBall d n).card : ℝ) *
        (((d : ℝ) - 1) ^ 2 *
          ∑' i : ℕ, Real.log (projCard (natBox1D (i + 1)) X) / ((d : ℝ) ^ (i + 2)))| ≤
      9 * (d : ℝ) * Real.log (Fintype.card A) * ((n : ℝ) + 2) := by
  simp only [projCard_natBox1D_eq_wordComplexity]
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum : Summable (fun k : ℕ ↦ Real.log (wordComplexity X (k + 1)) / ((d : ℝ) ^ (k + 2))) := by
    refine ((summable_log_wordComplexity_div_pow hd X 0).mul_left
      (1 / (d : ℝ) ^ 2)).congr fun k ↦ ?_
    rw [zero_add, add_comm 1 k, pow_add (d : ℝ) k 2]; ring
  have hsplit := hsum.sum_add_tsum_nat_add n
  have hball_eq : ((treeBall d n).card : ℝ) * (((d : ℝ) - 1) ^ 2) =
      (d : ℝ) ^ (n + 1) * ((d : ℝ) - 1) - ((d : ℝ) - 1) := by
    rw [sq, ← mul_assoc, card_treeBall_cast_mul_sub_one d n]; ring
  have hent_expand :
      ((treeBall d n).card : ℝ) *
        (((d : ℝ) - 1) ^ 2 *
          ∑' i : ℕ, Real.log (wordComplexity X (i + 1)) / ((d : ℝ) ^ (i + 2))) =
      (∑ k ∈ Finset.range n,
        ((d : ℝ) - 1) * (d : ℝ) ^ (n - 1 - k) * Real.log (wordComplexity X (k + 1))) +
      (((d : ℝ) - 1) / (d : ℝ)) *
        (∑' k : ℕ, Real.log (wordComplexity X (n + 1 + k)) / ((d : ℝ) ^ k)) -
      ((d : ℝ) - 1) *
        (∑' i : ℕ, Real.log (wordComplexity X (i + 1)) / ((d : ℝ) ^ (i + 2))) := by
    rw [← mul_assoc, hball_eq, sub_mul]
    congr 1
    rw [← hsplit, mul_add, Finset.mul_sum, ← tsum_mul_left]
    congr 1
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k < n := Finset.mem_range.mp hk
      have hpow : (d : ℝ) ^ (n + 1) = (d : ℝ) ^ (n - 1 - k) * (d : ℝ) ^ (k + 2) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow]; field_simp [hd0]
    · rw [← tsum_mul_left]
      refine tsum_congr fun k ↦ ?_
      have hk1 : k + n + 1 = n + 1 + k := by omega
      have hk2 : (d : ℝ) ^ (k + n + 2) = (d : ℝ) ^ (n + 1) * (d : ℝ) * (d : ℝ) ^ k := by
        rw [← pow_succ, ← pow_add]; congr 1; omega
      rw [hk1, hk2]; field_simp [hd0]
  rw [log_projCard_treeBall_singleFullTreeAxialExtension d hd X hX hinv n, hent_expand]
  have hcancel :
      (Real.log (wordComplexity X (n + 1)) +
        ∑ k ∈ Finset.range n,
          ((d : ℝ) - 1) * (d : ℝ) ^ (n - 1 - k) * Real.log (wordComplexity X (k + 1))) -
      ((∑ k ∈ Finset.range n,
          ((d : ℝ) - 1) * (d : ℝ) ^ (n - 1 - k) * Real.log (wordComplexity X (k + 1))) +
        (((d : ℝ) - 1) / (d : ℝ)) *
          (∑' k : ℕ, Real.log (wordComplexity X (n + 1 + k)) / ((d : ℝ) ^ k)) -
        ((d : ℝ) - 1) *
          (∑' i : ℕ, Real.log (wordComplexity X (i + 1)) / ((d : ℝ) ^ (i + 2)))) =
      Real.log (wordComplexity X (n + 1)) +
        ((d : ℝ) - 1) *
          (∑' i : ℕ, Real.log (wordComplexity X (i + 1)) / ((d : ℝ) ^ (i + 2))) -
        (((d : ℝ) - 1) / (d : ℝ)) *
          (∑' k : ℕ, Real.log (wordComplexity X (n + 1 + k)) / ((d : ℝ) ^ k)) := by ring
  rw [hcancel]
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
  have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by linarith
  have hd_le : (d : ℝ) - 1 ≤ (d : ℝ) := by linarith
  have hterm1_nonneg : 0 ≤ Real.log (wordComplexity X (n + 1)) := Real.log_natCast_nonneg _
  have hterm1_le : Real.log (wordComplexity X (n + 1)) ≤
      (d : ℝ) * Real.log (Fintype.card A) * ((n : ℝ) + 2) := by
    have h1 := log_wordComplexity_le_mul_log_card X (n + 1)
    have h2 : ((n + 1 : ℕ) : ℝ) ≤ (d : ℝ) * ((n : ℝ) + 2) := by
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
    nlinarith [Real.log_natCast_nonneg (Fintype.card A)]
  have hterm2_nonneg :
      0 ≤ ((d : ℝ) - 1) *
        (∑' i : ℕ, Real.log (wordComplexity X (i + 1)) / ((d : ℝ) ^ (i + 2))) :=
    mul_nonneg hd1 (tsum_nonneg fun i ↦
      div_nonneg (Real.log_natCast_nonneg _) (pow_nonneg (Nat.cast_nonneg d) _))
  have hterm2_le :
      ((d : ℝ) - 1) *
        (∑' i : ℕ, Real.log (wordComplexity X (i + 1)) / ((d : ℝ) ^ (i + 2))) ≤
      4 * (d : ℝ) * Real.log (Fintype.card A) * ((n : ℝ) + 2) := by
    have hle_sum :
        (∑' i : ℕ, Real.log (wordComplexity X (i + 1)) / ((d : ℝ) ^ (i + 2))) ≤
        ∑' i : ℕ, Real.log (wordComplexity X (0 + 1 + i)) / ((d : ℝ) ^ i) := by
      refine Summable.tsum_le_tsum (fun i ↦ ?_) hsum (summable_log_wordComplexity_div_pow hd X 0)
      rw [zero_add, add_comm 1 i]
      exact div_le_div_of_nonneg_left (Real.log_natCast_nonneg _)
        (pow_pos (Nat.cast_pos.mpr (by omega)) i)
        (pow_le_pow_right₀ (by norm_cast; omega) (by omega))
    have h0 := le_trans hle_sum (tsum_log_wordComplexity_div_pow_le hd X 0)
    rw [Nat.cast_zero, zero_add] at h0
    have hmul := mul_le_mul hd_le h0
      (tsum_nonneg fun _ ↦
        div_nonneg (Real.log_natCast_nonneg _) (pow_nonneg (Nat.cast_nonneg d) _))
      (Nat.cast_nonneg d)
    nlinarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) d,
      Real.log_natCast_nonneg (Fintype.card A)]
  have hterm3_nonneg :
      0 ≤ (((d : ℝ) - 1) / (d : ℝ)) *
        (∑' k : ℕ, Real.log (wordComplexity X (n + 1 + k)) / ((d : ℝ) ^ k)) :=
    mul_nonneg (div_nonneg hd1 (Nat.cast_nonneg d))
      (tsum_nonneg fun k ↦
        div_nonneg (Real.log_natCast_nonneg _) (pow_nonneg (Nat.cast_nonneg d) k))
  have hterm3_le :
      (((d : ℝ) - 1) / (d : ℝ)) *
        (∑' k : ℕ, Real.log (wordComplexity X (n + 1 + k)) / ((d : ℝ) ^ k)) ≤
      4 * (d : ℝ) * Real.log (Fintype.card A) * ((n : ℝ) + 2) := by
    have hdiv_le : ((d : ℝ) - 1) / (d : ℝ) ≤ (d : ℝ) := by
      have : ((d : ℝ) - 1) / (d : ℝ) ≤ 1 := div_le_one_of_le₀ hd_le (Nat.cast_nonneg d)
      linarith
    have hmul := mul_le_mul hdiv_le (tsum_log_wordComplexity_div_pow_le hd X n)
      (tsum_nonneg fun k ↦
        div_nonneg (Real.log_natCast_nonneg _) (pow_nonneg (Nat.cast_nonneg d) k))
      (Nat.cast_nonneg d)
    linarith
  rw [abs_le]
  constructor <;> linarith

private theorem card_treeBall_lt_pow_succ (d : ℕ) (hd : 2 ≤ d) (n : ℕ) :
    (treeBall d n).card < d ^ (n + 1) := by
  rw [card_treeBall]
  induction n with
  | zero => simp; omega
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ' d (n + 1)]
    have : 2 * d ^ (n + 1) ≤ d * d ^ (n + 1) := Nat.mul_le_mul_right _ hd
    omega

private theorem nat_log_card_treeBall (d : ℕ) (hd : 2 ≤ d) (n : ℕ) :
    Nat.log d ((treeBall d n).card) = n := by
  have hpos : (treeBall d n).card ≠ 0 := by
    rw [card_treeBall, Finset.sum_range_succ]
    have : 1 ≤ d ^ n := Nat.one_le_pow n d (by omega)
    omega
  apply le_antisymm
  · rw [← Nat.lt_succ_iff, Nat.log_lt_iff_lt_pow (by omega) hpos]
    exact card_treeBall_lt_pow_succ d hd n
  · rw [Nat.le_log_iff_pow_le (by omega) hpos, card_treeBall, Finset.sum_range_succ]
    exact Nat.le_add_left (d ^ n) _

private theorem card_treeBall_ge_add_two (d : ℕ) (hd : 2 ≤ d) (n : ℕ) :
    n + 1 ≤ (treeBall d n).card := by
  rw [card_treeBall]
  calc
    n + 1 = ∑ _k ∈ Finset.range (n + 1), 1 := by simp
    _ ≤ ∑ k ∈ Finset.range (n + 1), d ^ k :=
      Finset.sum_le_sum fun k _ ↦ Nat.one_le_pow k d (by omega)

/-- **Theorem 3.4(1)** (`banaxialextension.tex` lines 545--548, 562--566):
For $d \ge 2$ and any nonempty subshift $X \subseteq A^{\mathbb{N}}$ over a finite alphabet $A$,
the topological entropy of the $(d - 1)$-full axial extension $E^{d-1} \times X$ on the $d$-tree
$\mathcal{T}_d$ exists and equals
$$h(E^{d-1} \times X)
  = (d - 1)^2 \sum_{i=1}^\infty \frac{\log |\mathcal{P}(\mathbb{Z}_i, X)|}{d^{i+1}}.$$ -/
theorem theorem_3_4_part1 {A : Type*} [Finite A] (d : ℕ) (hd : 2 ≤ d)
    (X : Set (ℕ → A)) (hX : X.Nonempty) (hinv : MapsTo (shift (1 : ℕ)) X X) :
    HasTreeEntropy (singleFullTreeAxialExtension d X)
      (((d : ℝ) - 1) ^ 2 *
        ∑' i : ℕ, Real.log (projCard (natBox1D (i + 1)) X) / ((d : ℝ) ^ (i + 2))) ∧
    treeEntropy (singleFullTreeAxialExtension d X) =
      ((d : ℝ) - 1) ^ 2 *
        ∑' i : ℕ, Real.log (projCard (natBox1D (i + 1)) X) / ((d : ℝ) ^ (i + 2)) := by
  have hhas :
      HasTreeEntropy (singleFullTreeAxialExtension d X)
        (((d : ℝ) - 1) ^ 2 *
          ∑' i : ℕ, Real.log (projCard (natBox1D (i + 1)) X) / ((d : ℝ) ^ (i + 2))) := by
    cases nonempty_fintype A
    rw [hasTreeEntropy_def, ← tendsto_sub_nhds_zero_iff]
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    let C := 9 * (d : ℝ) * Real.log (Fintype.card A)
    have hlim :
        Tendsto (fun n : ℕ ↦
          C * (2 * (((Nat.log d ((treeBall d n).card) : ℝ) + 1) /
            ((treeBall d n).card : ℝ)))) atTop (𝓝 0) := by
      have hsubseq : Tendsto (fun n : ℕ ↦ (treeBall d n).card - 1) atTop atTop := by
        refine tendsto_atTop_mono (fun n ↦ ?_) tendsto_id
        dsimp
        have := card_treeBall_ge_add_two d hd n
        omega
      have hcomp := (tendsto_nat_log_add_one_div_atTop hd).comp hsubseq
      have heq :
          (fun n : ℕ ↦
            C * (2 * (((Nat.log d ((treeBall d n).card) : ℝ) + 1) /
              ((treeBall d n).card : ℝ)))) =
          fun n : ℕ ↦
            (2 * C) *
              (((Nat.log d (((treeBall d n).card - 1) + 1) : ℝ) + 1) /
                ((((treeBall d n).card - 1) + 1 : ℕ) : ℝ)) := by
        ext n
        have hpos : 1 ≤ (treeBall d n).card :=
          le_trans (by omega : 1 ≤ n + 1) (card_treeBall_ge_add_two d hd n)
        rw [Nat.sub_add_cancel hpos]; ring
      rw [heq]
      simpa using hcomp.const_mul (2 * C)
    refine squeeze_zero
      (g := fun n : ℕ ↦
        C * (2 * (((Nat.log d ((treeBall d n).card) : ℝ) + 1) / ((treeBall d n).card : ℝ))))
      (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hlim
    have hcard_pos : (0 : ℝ) < ((treeBall d n).card : ℝ) :=
      Nat.cast_pos.mpr (le_trans (by omega : 1 ≤ n + 1) (card_treeBall_ge_add_two d hd n))
    have hsub :
        Real.log (projCard (treeBall d n) (singleFullTreeAxialExtension d X)) /
            ((treeBall d n).card : ℝ) -
          ((d : ℝ) - 1) ^ 2 *
            ∑' i : ℕ, Real.log (projCard (natBox1D (i + 1)) X) / ((d : ℝ) ^ (i + 2)) =
        (Real.log (projCard (treeBall d n) (singleFullTreeAxialExtension d X)) -
          ((treeBall d n).card : ℝ) *
            (((d : ℝ) - 1) ^ 2 *
              ∑' i : ℕ, Real.log (projCard (natBox1D (i + 1)) X) / ((d : ℝ) ^ (i + 2)))) /
          ((treeBall d n).card : ℝ) := by
      field_simp [ne_of_gt hcard_pos]
    rw [Real.norm_eq_abs, treeEntropyRatio_def, hsub, abs_div, abs_of_pos hcard_pos,
      nat_log_card_treeBall d hd n]
    have hn2 : (n : ℝ) + 2 ≤ 2 * ((n : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hC : 0 ≤ C := mul_nonneg (by positivity) (Real.log_natCast_nonneg _)
    calc
      |Real.log (projCard (treeBall d n) (singleFullTreeAxialExtension d X)) -
          ((treeBall d n).card : ℝ) *
            (((d : ℝ) - 1) ^ 2 *
              ∑' i : ℕ, Real.log (projCard (natBox1D (i + 1)) X) / ((d : ℝ) ^ (i + 2)))| /
          ((treeBall d n).card : ℝ)
        ≤ (C * ((n : ℝ) + 2)) / ((treeBall d n).card : ℝ) :=
          div_le_div_of_nonneg_right
            (abs_log_projCard_treeBall_sub_le_explicit d hd X hX hinv n) (le_of_lt hcard_pos)
      _ ≤ (C * (2 * ((n : ℝ) + 1))) / ((treeBall d n).card : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hn2 hC) (le_of_lt hcard_pos)
      _ = C * (2 * (((n : ℝ) + 1) / ((treeBall d n).card : ℝ))) := by ring
  exact ⟨hhas, hhas.treeEntropy_eq⟩

/-- **Theorem 3.4(2)** (`banaxialextension.tex` lines 549--554):
For $d \ge 2$, any nonempty subshift $\Omega \subseteq A^{\mathbb{N}}$ over a finite alphabet $A$,
and any sequence $a : \mathbb{N} \to \mathbb{R}$ with $\lim_{n \to \infty} a_n = \infty$, setting
$r_n = \lfloor \log_d |\Delta_n| \rfloor$, the remainder
$$\log |\mathcal{P}(\Delta_n, E^{d-1} \times \Omega)|
  - |\Delta_n| h(E^{d-1} \times \Omega)
  - (d - 1)^2 \sum_{k=0}^\infty \frac{|\Delta_n|}{d^{r_n + k}}
      \log |\mathcal{P}(\mathbb{Z}_{r_n + 1 + k}, \Omega)|$$
is $o(a_n |\Delta_n|)$. -/
theorem theorem_3_4_part2 {A : Type*} [Finite A] (d : ℕ) (hd : 2 ≤ d)
    (Ω : Set (ℕ → A)) (hΩ : Ω.Nonempty) (hinv : MapsTo (shift (1 : ℕ)) Ω Ω)
    (a : ℕ → ℝ) (ha : Tendsto a atTop atTop) :
    Tendsto (fun n : ℕ ↦
      let r_n := Nat.log d ((treeBall d n).card)
      ((Real.log (projCard (treeBall d n) (singleFullTreeAxialExtension d Ω)) -
          ((treeBall d n).card : ℝ) * treeEntropy (singleFullTreeAxialExtension d Ω) -
        ((d : ℝ) - 1) ^ 2 *
          ∑' k : ℕ, (((treeBall d n).card : ℝ) / ((d : ℝ) ^ (r_n + k))) *
            Real.log (projCard (natBox1D (r_n + 1 + k)) Ω)) /
        (a n * ((treeBall d n).card : ℝ))))
      atTop (𝓝 0) := by
  cases nonempty_fintype A
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  let C := (9 * (d : ℝ) + 4 * (d : ℝ) ^ 3) * Real.log (Fintype.card A)
  have hent := (theorem_3_4_part1 d hd Ω hΩ hinv).2
  have hbound : ∀ n : ℕ,
      let r_n := Nat.log d ((treeBall d n).card)
      |Real.log (projCard (treeBall d n) (singleFullTreeAxialExtension d Ω)) -
          ((treeBall d n).card : ℝ) * treeEntropy (singleFullTreeAxialExtension d Ω) -
        ((d : ℝ) - 1) ^ 2 *
          ∑' k : ℕ, (((treeBall d n).card : ℝ) / ((d : ℝ) ^ (r_n + k))) *
            Real.log (projCard (natBox1D (r_n + 1 + k)) Ω)| ≤
      (2 * C) * ((treeBall d n).card : ℝ) := by
    intro n
    dsimp only
    rw [hent, nat_log_card_treeBall d hd n]
    have h1 := abs_log_projCard_treeBall_sub_le_explicit d hd Ω hΩ hinv n
    have h2 :
        0 ≤ ((d : ℝ) - 1) ^ 2 *
          ∑' k : ℕ, (((treeBall d n).card : ℝ) / ((d : ℝ) ^ (n + k))) *
            Real.log (projCard (natBox1D (n + 1 + k)) Ω) := by
      refine mul_nonneg (sq_nonneg _) (tsum_nonneg fun k ↦ ?_)
      rw [projCard_natBox1D_eq_wordComplexity]
      exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg d) _))
        (Real.log_natCast_nonneg _)
    have h2_le :
        ((d : ℝ) - 1) ^ 2 *
          (∑' k : ℕ, (((treeBall d n).card : ℝ) / ((d : ℝ) ^ (n + k))) *
            Real.log (projCard (natBox1D (n + 1 + k)) Ω)) ≤
        4 * (d : ℝ) ^ 3 * Real.log (Fintype.card A) * ((n : ℝ) + 2) := by
      simp only [projCard_natBox1D_eq_wordComplexity]
      have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hsq : ((d : ℝ) - 1) ^ 2 = (d : ℝ) ^ 2 * (1 - 1 / (d : ℝ)) ^ 2 := by field_simp [hd0]
      rw [hsq, mul_assoc]
      have htail := tail_multiplicativeShiftEntropy_le d hd Ω ((treeBall d n).card) n
        (le_of_eq (nat_log_card_treeBall d hd n))
      calc
        (d : ℝ) ^ 2 *
            ((1 - 1 / (d : ℝ)) ^ 2 *
              ∑' k : ℕ, (((treeBall d n).card : ℝ) / ((d : ℝ) ^ (n + k))) *
                Real.log (wordComplexity Ω (n + 1 + k)))
          ≤ (d : ℝ) ^ 2 * (4 * (d : ℝ) * Real.log (Fintype.card A) * ((n : ℝ) + 2)) :=
            mul_le_mul_of_nonneg_left htail (sq_nonneg _)
        _ = 4 * (d : ℝ) ^ 3 * Real.log (Fintype.card A) * ((n : ℝ) + 2) := by ring
    have hn_le_card : (n : ℝ) + 2 ≤ 2 * ((treeBall d n).card : ℝ) := by
      have hle : (n : ℝ) + 1 ≤ ((treeBall d n).card : ℝ) := by
        exact_mod_cast card_treeBall_ge_add_two d hd n
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hC_nonneg : 0 ≤ C := mul_nonneg (by positivity) (Real.log_natCast_nonneg _)
    calc
      |Real.log (projCard (treeBall d n) (singleFullTreeAxialExtension d Ω)) -
          ((treeBall d n).card : ℝ) *
            (((d : ℝ) - 1) ^ 2 *
              ∑' i : ℕ, Real.log (projCard (natBox1D (i + 1)) Ω) / ((d : ℝ) ^ (i + 2))) -
        ((d : ℝ) - 1) ^ 2 *
          ∑' k : ℕ, (((treeBall d n).card : ℝ) / ((d : ℝ) ^ (n + k))) *
            Real.log (projCard (natBox1D (n + 1 + k)) Ω)|
        ≤ |Real.log (projCard (treeBall d n) (singleFullTreeAxialExtension d Ω)) -
            ((treeBall d n).card : ℝ) *
              (((d : ℝ) - 1) ^ 2 *
                ∑' i : ℕ, Real.log (projCard (natBox1D (i + 1)) Ω) / ((d : ℝ) ^ (i + 2)))| +
          |((d : ℝ) - 1) ^ 2 *
            ∑' k : ℕ, (((treeBall d n).card : ℝ) / ((d : ℝ) ^ (n + k))) *
              Real.log (projCard (natBox1D (n + 1 + k)) Ω)| := abs_sub _ _
      _ ≤ 9 * (d : ℝ) * Real.log (Fintype.card A) * ((n : ℝ) + 2) +
          4 * (d : ℝ) ^ 3 * Real.log (Fintype.card A) * ((n : ℝ) + 2) := by
          rw [abs_of_nonneg h2]
          exact add_le_add h1 h2_le
      _ = C * ((n : ℝ) + 2) := by ring
      _ ≤ C * (2 * ((treeBall d n).card : ℝ)) :=
          mul_le_mul_of_nonneg_left hn_le_card hC_nonneg
      _ = (2 * C) * ((treeBall d n).card : ℝ) := by ring
  refine squeeze_zero' (g := fun n : ℕ ↦ (2 * C) / a n)
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    ((tendsto_const_nhds (x := 2 * C)).div_atTop ha)
  filter_upwards [ha.eventually_gt_atTop 0] with n han
  have hcard_pos : (0 : ℝ) < ((treeBall d n).card : ℝ) :=
    Nat.cast_pos.mpr (le_trans (by omega : 1 ≤ n + 1) (card_treeBall_ge_add_two d hd n))
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos han, abs_of_pos hcard_pos,
    div_le_iff₀ (mul_pos han hcard_pos)]
  calc
    |Real.log (projCard (treeBall d n) (singleFullTreeAxialExtension d Ω)) -
        ((treeBall d n).card : ℝ) * treeEntropy (singleFullTreeAxialExtension d Ω) -
      ((d : ℝ) - 1) ^ 2 *
        ∑' k : ℕ, (((treeBall d n).card : ℝ) / ((d : ℝ) ^ (Nat.log d ((treeBall d n).card) + k))) *
          Real.log (projCard (natBox1D (Nat.log d ((treeBall d n).card) + 1 + k)) Ω)|
      ≤ (2 * C) * ((treeBall d n).card : ℝ) := hbound n
    _ = (2 * C) / a n * (a n * ((treeBall d n).card : ℝ)) := by
      field_simp [ne_of_gt han]

/-- **Theorem 3.4(2) for $d = 2$** (`banaxialextension.tex` lines 555--558):
On the binary tree $\mathcal{T}_2$, for any nonempty subshift $\Omega \subseteq A^{\mathbb{N}}$
over a finite alphabet $A$,
$$\log |\mathcal{P}(\Delta_n, E \times \Omega)|
  = |\Delta_n| h(E \times \Omega) + O(n).$$ -/
theorem theorem_3_4_part2_d2 {A : Type*} [Finite A]
    (Ω : Set (ℕ → A)) (hΩ : Ω.Nonempty) (hinv : MapsTo (shift (1 : ℕ)) Ω Ω) :
    ∃ C > 0, ∀ n ≥ 1,
      |Real.log (projCard (treeBall 2 n) (singleFullTreeAxialExtension 2 Ω)) -
        ((treeBall 2 n).card : ℝ) * treeEntropy (singleFullTreeAxialExtension 2 Ω)| ≤
      C * (n : ℝ) := by
  cases nonempty_fintype A
  let C₀ := 9 * (2 : ℝ) * Real.log (Fintype.card A)
  have hC₀ : 0 ≤ C₀ := mul_nonneg (by positivity) (Real.log_natCast_nonneg _)
  refine ⟨3 * C₀ + 1, by linarith, fun n hn ↦ ?_⟩
  rw [(theorem_3_4_part1 2 (by omega) Ω hΩ hinv).2]
  have h1 := abs_log_projCard_treeBall_sub_le_explicit 2 (by omega) Ω hΩ hinv n
  have hn2 : (n : ℝ) + 2 ≤ 3 * (n : ℝ) := by linarith [Nat.one_le_cast (α := ℝ).mpr hn]
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  calc
    |Real.log (projCard (treeBall 2 n) (singleFullTreeAxialExtension 2 Ω)) -
        ((treeBall 2 n).card : ℝ) *
          (((2 : ℝ) - 1) ^ 2 *
            ∑' i : ℕ, Real.log (projCard (natBox1D (i + 1)) Ω) / ((2 : ℝ) ^ (i + 2)))|
      ≤ C₀ * ((n : ℝ) + 2) := h1
    _ ≤ C₀ * (3 * (n : ℝ)) := mul_le_mul_of_nonneg_left hn2 hC₀
    _ ≤ (3 * C₀ + 1) * (n : ℝ) := by nlinarith

end Papers.arxiv_2303_13011
