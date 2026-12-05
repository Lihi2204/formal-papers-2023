module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, "Progress on the union-closed
   conjecture and offsprings in winter 2022-2023", arXiv:2306.12351v1,
   https://arxiv.org/abs/2306.12351. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.UnionClosed
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2306_12351.BinaryEntropyBound

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Approximate Union-Closed Sharpness Constructions (Chase–Lovett and Yuster)

This module formalizes Figure 2 (`\label{fig:CLconstr}`, Section 3) and its Section 4 $k$-union
generalization from Stijn Cambie, *"Progress on the union-closed conjecture and offsprings in
winter 2022-2023"* (`arXiv:2306.12351v1`, `NAW.tex`), all proved
under standard Lean axioms:

1. **Threshold bounds**: $0 < \psi_k$ for $k \ge 1$ and $\psi_k < 1/2$ for $k \ge 2$ for Yuster's
   unique root $\psi_k \in [0, 1]$ of $(1 - x)^k = x$.
2. **Layered families**: `layerEq n s` ($\binom{[n]}{s}$), `layerGe n t` ($\binom{[n]}{\ge t}$),
   `approxUnionClosedFamily n s t`, `yusterApproxFamily k g n`, `chaseLovettApproxFamily g n`,
   and `chaseLovettStandardFamily n` ($g(n) = n^{2/3}$), with exact cardinalities, disjointness,
   and element frequencies.
3. **Asymptotic layer dominance and element frequencies**: elementary ratio bound showing
   $|\mathcal{F}_2| / |\mathcal{F}_1| \to 0$ and uniform convergence of all element frequencies to
   $\psi_k$ whenever $n \gg g(n) \gg n^{1/2}$.
4. **Exact expectation, negative-correlation variance bound, and exact $k = 2$ hypergeometric
   variance**: exact mean $\mathbb{E}[|\bigcup_{r=1}^k A_r|] = n(1 - (1 - s/n)^k)$, negative
   correlation upper bound $\mathrm{Var}(|\bigcup_{r=1}^k A_r|) \le n/4$, exact $k = 2$ identity
   $\mathrm{Var}(|A_1 \cup A_2|) = s^2(n - s)^2 / (n^2(n - 1))$, and divergence of
   $\mathrm{Var}(|A_1 \cup A_2|) / \sqrt{n} \to +\infty$ (showing the true variance is $\Theta(n)$
   while the standard deviation is $O(\sqrt{n})$).
5. **Chebyshev concentration and approximate $k$-union-closure**: Chebyshev bound for
   $1 - \Pr[\bigcup_{r=1}^k A_r \in \mathcal{F}]$ and convergence to $1$ for any
   $n \gg g(n) \gg n^{1/2}$, specialized to $g(n) = n^{2/3}$.
-/

public section

open Filter Finset PaperLib.Finset
open scoped BigOperators Topology

namespace Papers.arxiv_2306_12351

/-! ### 1. Threshold Bounds for $\psi_k$ -/

/-- For every $k \ge 1$, Yuster's threshold satisfies $0 < \psi_k$. -/
theorem kUnionClosedThreshold_pos {k : ℕ} (hk : 1 ≤ k) :
    0 < kUnionClosedThreshold k := by
  have hmem := kUnionClosedThreshold_mem_Icc hk
  have hpow := one_sub_kUnionClosedThreshold_pow hk
  rcases hmem.1.eq_or_lt with h0 | hpos
  · exfalso; rw [← h0, sub_zero, one_pow] at hpow; linarith
  · exact hpos

/-- For every $k \ge 2$, Yuster's threshold satisfies $\psi_k < 1/2$. -/
theorem kUnionClosedThreshold_lt_half {k : ℕ} (hk : 2 ≤ k) :
    kUnionClosedThreshold k < 1 / 2 := by
  have hk1 : 1 ≤ k := by omega
  have hmem := kUnionClosedThreshold_mem_Icc hk1
  have hpow := one_sub_kUnionClosedThreshold_pow hk1
  by_contra hle
  push Not at hle
  have h1 : (1 - kUnionClosedThreshold k) ^ k ≤ (1 / 2 : ℝ) ^ k :=
    pow_le_pow_left₀ (sub_nonneg.mpr hmem.2) (by linarith) k
  have h2 : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ 2 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  linarith [hpow, h1, h2, show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]

/-! ### 2. Layered Families and Approximate $k$-Union-Closure Definitions -/

/-- The uniform $s$-layer $\binom{[n]}{s}$ of subsets of `Fin n` of cardinality $s$. -/
def layerEq (n s : ℕ) : Finset (Finset (Fin n)) := powersetCard s univ

theorem layerEq_def (n s : ℕ) : layerEq n s = powersetCard s univ := by rfl

@[simp]
theorem mem_layerEq {n s : ℕ} {A : Finset (Fin n)} : A ∈ layerEq n s ↔ #A = s := by
  simp [layerEq_def]

/-- The upper layer $\binom{[n]}{\ge t}$ of subsets of `Fin n` of cardinality at least $t$. -/
def layerGe (n t : ℕ) : Finset (Finset (Fin n)) :=
  univ.filter (fun A : Finset (Fin n) ↦ t ≤ #A)

theorem layerGe_def (n t : ℕ) :
    layerGe n t = univ.filter (fun A : Finset (Fin n) ↦ t ≤ #A) := by rfl

@[simp]
theorem mem_layerGe {n t : ℕ} {A : Finset (Fin n)} : A ∈ layerGe n t ↔ t ≤ #A := by
  simp [layerGe_def]

/-- The two-layer approximate union-closed family $\binom{[n]}{s} \cup \binom{[n]}{\ge t}$. -/
def approxUnionClosedFamily (n s t : ℕ) : Finset (Finset (Fin n)) :=
  layerEq n s ∪ layerGe n t

theorem approxUnionClosedFamily_def (n s t : ℕ) :
    approxUnionClosedFamily n s t = layerEq n s ∪ layerGe n t := by rfl

@[simp]
theorem mem_approxUnionClosedFamily {n s t : ℕ} {A : Finset (Fin n)} :
    A ∈ approxUnionClosedFamily n s t ↔ #A = s ∨ t ≤ #A := by
  simp [approxUnionClosedFamily_def]

/-- Lower layer size $s_n = \lfloor \psi_k n + g(n) \rfloor$. -/
noncomputable def approxThresholdSize (k : ℕ) (g : ℕ → ℝ) (n : ℕ) : ℕ :=
  Nat.floor (kUnionClosedThreshold k * (n : ℝ) + g n)

theorem approxThresholdSize_def (k : ℕ) (g : ℕ → ℝ) (n : ℕ) :
    approxThresholdSize k g n = Nat.floor (kUnionClosedThreshold k * (n : ℝ) + g n) := by rfl

/-- Upper layer cutoff $t_n = \lceil (1 - \psi_k) n \rceil$. -/
noncomputable def approxUpperThreshold (k : ℕ) (n : ℕ) : ℕ :=
  Nat.ceil ((1 - kUnionClosedThreshold k) * (n : ℝ))

theorem approxUpperThreshold_def (k : ℕ) (n : ℕ) :
    approxUpperThreshold k n = Nat.ceil ((1 - kUnionClosedThreshold k) * (n : ℝ)) := by rfl

/-- Yuster's approximate $k$-union-closed family with perturbation function $g$. -/
noncomputable def yusterApproxFamily (k : ℕ) (g : ℕ → ℝ) (n : ℕ) : Finset (Finset (Fin n)) :=
  approxUnionClosedFamily n (approxThresholdSize k g n) (approxUpperThreshold k n)

theorem yusterApproxFamily_def (k : ℕ) (g : ℕ → ℝ) (n : ℕ) :
    yusterApproxFamily k g n =
      approxUnionClosedFamily n (approxThresholdSize k g n) (approxUpperThreshold k n) := by rfl

/-- The Chase–Lovett approximate union-closed family ($k = 2$) with perturbation function $g$. -/
noncomputable def chaseLovettApproxFamily (g : ℕ → ℝ) (n : ℕ) : Finset (Finset (Fin n)) :=
  yusterApproxFamily 2 g n

theorem chaseLovettApproxFamily_def (g : ℕ → ℝ) (n : ℕ) :
    chaseLovettApproxFamily g n = yusterApproxFamily 2 g n := by rfl

/-- The standard Chase–Lovett approximate union-closed family with $g(n) = n^{2/3}$. -/
noncomputable def chaseLovettStandardFamily (n : ℕ) : Finset (Finset (Fin n)) :=
  chaseLovettApproxFamily (fun m ↦ (m : ℝ) ^ ((2 : ℝ) / 3)) n

theorem chaseLovettStandardFamily_def (n : ℕ) :
    chaseLovettStandardFamily n =
      chaseLovettApproxFamily (fun m ↦ (m : ℝ) ^ ((2 : ℝ) / 3)) n := by rfl

/-- Cardinality of the union $\bigcup_{r=1}^k f(r)$ of a $k$-tuple of subsets of `Fin n`. -/
def kUnionCard {n k : ℕ} (f : Fin k → Finset (Fin n)) : ℕ := #(univ.biUnion f)

theorem kUnionCard_def {n k : ℕ} (f : Fin k → Finset (Fin n)) :
    kUnionCard f = #(univ.biUnion f) := by rfl

/-- Expected union cardinality of $k$ i.i.d. uniform draws from $\binom{[n]}{s}$. -/
noncomputable def expectedKUnionCard (n s k : ℕ) : ℝ :=
  (∑ f ∈ Fintype.piFinset (fun _ : Fin k ↦ layerEq n s), (kUnionCard f : ℝ)) /
    ((n.choose s : ℝ) ^ k)

theorem expectedKUnionCard_def (n s k : ℕ) :
    expectedKUnionCard n s k =
      (∑ f ∈ Fintype.piFinset (fun _ : Fin k ↦ layerEq n s), (kUnionCard f : ℝ)) /
        ((n.choose s : ℝ) ^ k) := by rfl

/-- Variance of the union cardinality of $k$ i.i.d. uniform draws from $\binom{[n]}{s}$. -/
noncomputable def varianceKUnionCard (n s k : ℕ) : ℝ :=
  (∑ f ∈ Fintype.piFinset (fun _ : Fin k ↦ layerEq n s),
      ((kUnionCard f : ℝ) - expectedKUnionCard n s k) ^ 2) /
    ((n.choose s : ℝ) ^ k)

theorem varianceKUnionCard_def (n s k : ℕ) :
    varianceKUnionCard n s k =
      (∑ f ∈ Fintype.piFinset (fun _ : Fin k ↦ layerEq n s),
          ((kUnionCard f : ℝ) - expectedKUnionCard n s k) ^ 2) /
        ((n.choose s : ℝ) ^ k) := by rfl

/-- Probability that the union of $k$ i.i.d. uniform draws from $\mathcal{F}$ lies in
$\mathcal{F}$. -/
noncomputable def kUnionClosedProb (k : ℕ) {n : ℕ} (ℱ : Finset (Finset (Fin n))) : ℝ :=
  (#((Fintype.piFinset (fun _ : Fin k ↦ ℱ)).filter (fun f ↦ univ.biUnion f ∈ ℱ)) : ℝ) /
    ((#ℱ : ℝ) ^ k)

theorem kUnionClosedProb_def (k : ℕ) {n : ℕ} (ℱ : Finset (Finset (Fin n))) :
    kUnionClosedProb k ℱ =
      (#((Fintype.piFinset (fun _ : Fin k ↦ ℱ)).filter (fun f ↦ univ.biUnion f ∈ ℱ)) : ℝ) /
        ((#ℱ : ℝ) ^ k) := by rfl

/-! ### 3. Exact Layer Cardinalities and Element Frequencies -/

@[simp]
theorem card_layerEq (n s : ℕ) : #(layerEq n s) = n.choose s := by
  simp [layerEq_def]

theorem card_layerGe (n t : ℕ) : #(layerGe n t) = ∑ j ∈ Icc t n, n.choose j := by
  have hbi : layerGe n t = (Icc t n).biUnion (fun j ↦ layerEq n j) := by
    ext A
    simp only [mem_layerGe, mem_biUnion, mem_Icc, mem_layerEq]
    exact ⟨fun h ↦ ⟨#A, ⟨h, by simpa using A.card_le_univ⟩, rfl⟩,
      fun ⟨_, ⟨htj, _⟩, hj⟩ ↦ hj ▸ htj⟩
  have hdisj : Set.PairwiseDisjoint (Icc t n : Set ℕ) (fun j ↦ layerEq n j) := by
    intro a _ b _ hab
    refine Finset.disjoint_left.mpr fun A hA1 hA2 ↦ ?_
    simp only [mem_layerEq] at hA1 hA2
    exact hab (hA1.symm.trans hA2)
  rw [hbi, Finset.card_biUnion hdisj]
  simp [card_layerEq]

theorem disjoint_layerEq_layerGe {n s t : ℕ} (hst : s < t) :
    Disjoint (layerEq n s) (layerGe n t) := by
  refine Finset.disjoint_left.mpr fun A hA1 hA2 ↦ ?_
  simp only [mem_layerEq, mem_layerGe] at hA1 hA2
  omega

theorem card_approxUnionClosedFamily {n s t : ℕ} (hst : s < t) :
    #(approxUnionClosedFamily n s t) = #(layerEq n s) + #(layerGe n t) := by
  rw [approxUnionClosedFamily_def, Finset.card_union_of_disjoint (disjoint_layerEq_layerGe hst)]

theorem memberFreq_layerEq {n s : ℕ} (hs1 : 1 ≤ s) (i : Fin n) :
    memberFreq (layerEq n s) i = (n - 1).choose (s - 1) := by
  rw [PaperLib.Finset.memberFreq_def]
  have hcard : #((layerEq n s).filter (i ∈ ·)) = #((univ.erase i).powersetCard (s - 1)) := by
    refine Finset.card_bij (fun A _ ↦ A.erase i) ?_ ?_ ?_
    · intro A hA
      simp only [mem_filter, mem_layerEq] at hA
      rw [mem_powersetCard]
      exact ⟨fun x hx ↦ mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_univ x⟩,
        by rw [card_erase_of_mem hA.2, hA.1]⟩
    · intro A₁ hA₁ A₂ hA₂ heq
      simp only [mem_filter] at hA₁ hA₂
      rw [← insert_erase hA₁.2, ← insert_erase hA₂.2, heq]
    · intro B hB
      rw [mem_powersetCard] at hB
      have hiB : i ∉ B := fun hi ↦ (mem_erase.mp (hB.1 hi)).1 rfl
      refine ⟨insert i B, ?_, erase_insert hiB⟩
      simp only [mem_filter, mem_layerEq, mem_insert, true_or, and_true]
      rw [card_insert_of_notMem hiB, hB.2]
      omega
  rw [hcard, card_powersetCard, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]

private lemma memberFreq_union_of_disjoint {α : Type*} [DecidableEq α]
    {ℱ 𝒢 : Finset (Finset α)} (hdisj : Disjoint ℱ 𝒢) (x : α) :
    memberFreq (ℱ ∪ 𝒢) x = memberFreq ℱ x + memberFreq 𝒢 x := by
  rw [PaperLib.Finset.memberFreq_def, PaperLib.Finset.memberFreq_def,
    PaperLib.Finset.memberFreq_def, Finset.filter_union]
  exact Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)

/-! ### 4. Asymptotic Layer Dominance $|\mathcal{F}_2| / |\mathcal{F}_1| \to 0$ -/

private lemma choose_sub_le_choose_mul_pow {n s : ℕ} (hsn : s < n) :
    ∀ d ≤ s, (n.choose (s - d) : ℝ) ≤
      (n.choose s : ℝ) * ((s : ℝ) / ((n : ℝ) - s)) ^ d
  | 0, _ => by simp
  | d + 1, hd => by
      have ih := choose_sub_le_choose_mul_pow hsn d (by omega)
      set m := s - d
      have hms : m ≤ s := Nat.sub_le s d
      rw [show s - (d + 1) = m - 1 by omega, pow_succ]
      have hrec : n.choose m * m = n.choose (m - 1) * (n - (m - 1)) := by
        have h := Nat.choose_succ_right_eq n (m - 1)
        rwa [show m - 1 + 1 = m by omega] at h
      have hrecR : (n.choose m : ℝ) * (m : ℝ) =
          (n.choose (m - 1) : ℝ) * ((n - (m - 1) : ℕ) : ℝ) := by exact_mod_cast hrec
      have hns_pos : (0 : ℝ) < (n : ℝ) - s := by
        have : (s : ℝ) < (n : ℝ) := by exact_mod_cast hsn
        linarith
      have hns_le : (n : ℝ) - s ≤ ((n - (m - 1) : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : m - 1 ≤ n)]
        have : ((m - 1 : ℕ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : m - 1 ≤ s)
        linarith
      have hstep : (n.choose (m - 1) : ℝ) * ((n : ℝ) - s) ≤ (n.choose m : ℝ) * (s : ℝ) :=
        calc (n.choose (m - 1) : ℝ) * ((n : ℝ) - s)
          _ ≤ (n.choose (m - 1) : ℝ) * ((n - (m - 1) : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_left hns_le (Nat.cast_nonneg _)
          _ = (n.choose m : ℝ) * (m : ℝ) := hrecR.symm
          _ ≤ (n.choose m : ℝ) * (s : ℝ) :=
              mul_le_mul_of_nonneg_left (by exact_mod_cast hms) (Nat.cast_nonneg _)
      have hstep' : (n.choose (m - 1) : ℝ) ≤ (n.choose m : ℝ) * ((s : ℝ) / ((n : ℝ) - s)) := by
        rw [← mul_div_assoc, le_div_iff₀ hns_pos]; exact hstep
      have hrat0 : 0 ≤ (s : ℝ) / ((n : ℝ) - s) := div_nonneg (Nat.cast_nonneg _) hns_pos.le
      calc (n.choose (m - 1) : ℝ)
        _ ≤ (n.choose m : ℝ) * ((s : ℝ) / ((n : ℝ) - s)) := hstep'
        _ ≤ ((n.choose s : ℝ) * ((s : ℝ) / ((n : ℝ) - s)) ^ d) *
              ((s : ℝ) / ((n : ℝ) - s)) := mul_le_mul_of_nonneg_right ih hrat0
        _ = (n.choose s : ℝ) * (((s : ℝ) / ((n : ℝ) - s)) ^ d * ((s : ℝ) / ((n : ℝ) - s))) := by
            ring

/-- Elementary ratio bound on the upper tail $|\mathcal{F}_2| / |\mathcal{F}_1|$. -/
theorem card_layerGe_div_card_layerEq_le {n s t : ℕ} (hsn : s < n) (hst : n < s + t)
    (hs_half : s ≤ n - s) :
    (#(layerGe n t) : ℝ) / (#(layerEq n s) : ℝ) ≤
      (n + 1 : ℝ) * ((s : ℝ) / (n - s : ℝ)) ^ (s + t - n) := by
  rw [card_layerEq, card_layerGe, Nat.cast_sum]
  have hns_pos : (0 : ℝ) < (n : ℝ) - s := by
    have : (s : ℝ) < (n : ℝ) := by exact_mod_cast hsn
    linarith
  have hrat0 : 0 ≤ (s : ℝ) / ((n : ℝ) - s) := div_nonneg (Nat.cast_nonneg _) hns_pos.le
  have hrat1 : (s : ℝ) / ((n : ℝ) - s) ≤ 1 := by
    rw [div_le_one hns_pos]
    have : (s : ℝ) + (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : s + s ≤ n)
    linarith
  have hch_pos : (0 : ℝ) < (n.choose s : ℝ) := by exact_mod_cast Nat.choose_pos hsn.le
  have hterm : ∀ j ∈ Icc t n, (n.choose j : ℝ) ≤
      (n.choose s : ℝ) * ((s : ℝ) / ((n : ℝ) - s)) ^ (s + t - n) := by
    intro j hj
    rw [mem_Icc] at hj
    rw [← Nat.choose_symm hj.2]
    set d := s - (n - j)
    rw [show n - j = s - d by omega]
    exact (choose_sub_le_choose_mul_pow hsn d (Nat.sub_le _ _)).trans
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hrat0 hrat1 (by omega : s + t - n ≤ d)) hch_pos.le)
  have hsum : ∑ j ∈ Icc t n, (n.choose j : ℝ) ≤
      (#(Icc t n) : ℝ) * ((n.choose s : ℝ) * ((s : ℝ) / ((n : ℝ) - s)) ^ (s + t - n)) := by
    simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul (Icc t n) _ _ hterm
  have hcard_le : (#(Icc t n) : ℝ) ≤ (n + 1 : ℝ) := by
    exact_mod_cast (show #(Icc t n) ≤ n + 1 by rw [Nat.card_Icc]; omega)
  have hbound := hsum.trans (mul_le_mul_of_nonneg_right hcard_le (by positivity))
  rw [div_le_iff₀ hch_pos]
  linarith

private lemma tendsto_approxThresholdSize_div_self {k : ℕ} (hk : 1 ≤ k) {g : ℕ → ℝ}
    (hg_lin : Tendsto (fun n ↦ g n / (n : ℝ)) atTop (nhds 0)) :
    Tendsto (fun n ↦ (approxThresholdSize k g n : ℝ) / (n : ℝ))
      atTop (nhds (kUnionClosedThreshold k)) := by
  set ψ := kUnionClosedThreshold k
  have hψ_pos : 0 < ψ := kUnionClosedThreshold_pos hk
  have hev : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ -(ψ / 2) < g n / (n : ℝ) :=
    (eventually_ge_atTop 1).and (hg_lin.eventually (Ioi_mem_nhds (by linarith)))
  have hlo : Tendsto (fun n : ℕ ↦ ψ + g n / (n : ℝ) - 1 / (n : ℝ)) atTop (nhds ψ) := by
    simpa using ((tendsto_const_nhds (x := ψ)).add hg_lin).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  have hhi : Tendsto (fun n : ℕ ↦ ψ + g n / (n : ℝ)) atTop (nhds ψ) := by
    simpa using (tendsto_const_nhds (x := ψ)).add hg_lin
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [hev] with n ⟨hn1, _⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hlt : ψ * (n : ℝ) + g n - 1 < (approxThresholdSize k g n : ℝ) := by
      rw [approxThresholdSize_def]; exact Nat.sub_one_lt_floor _
    have hdiv := div_le_div_of_nonneg_right hlt.le hn_pos.le
    rw [show (ψ * (n : ℝ) + g n - 1) / (n : ℝ) = ψ + g n / (n : ℝ) - 1 / (n : ℝ) by
      field_simp [hn_pos.ne']] at hdiv
    exact hdiv
  · filter_upwards [hev] with n ⟨hn1, hgn⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have harg : 0 ≤ ψ * (n : ℝ) + g n := by
      have := (lt_div_iff₀ hn_pos).mp hgn; nlinarith
    have hle : (approxThresholdSize k g n : ℝ) ≤ ψ * (n : ℝ) + g n := by
      rw [approxThresholdSize_def]; exact Nat.floor_le harg
    have hdiv := div_le_div_of_nonneg_right hle hn_pos.le
    rw [show (ψ * (n : ℝ) + g n) / (n : ℝ) = ψ + g n / (n : ℝ) by
      field_simp [hn_pos.ne']] at hdiv
    exact hdiv

private lemma sq_div_two_le_exp {x : ℝ} (hx : 0 ≤ x) : x ^ 2 / 2 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 3
  simp [Finset.sum_range_succ, Nat.factorial] at h
  linarith

/-- For every $k \ge 2$ and $n \gg g(n) \gg n^{1/2}$, the upper layer is asymptotically negligible
compared to the lower layer: $|\mathcal{F}_2| / |\mathcal{F}_1| \to 0$. -/
theorem tendsto_card_layerGe_div_layerEq_zero {k : ℕ} (hk : 2 ≤ k) {g : ℕ → ℝ}
    (hg_sqrt : Tendsto (fun n ↦ g n / Real.sqrt n) atTop atTop)
    (hg_lin : Tendsto (fun n ↦ g n / (n : ℝ)) atTop (nhds 0)) :
    Tendsto (fun n ↦
      (#(layerGe n (approxUpperThreshold k n)) : ℝ) /
        (#(layerEq n (approxThresholdSize k g n)) : ℝ)) atTop (nhds 0) := by
  set ψ := kUnionClosedThreshold k
  have hk1 : 1 ≤ k := by omega
  have hψ_pos : 0 < ψ := kUnionClosedThreshold_pos hk1
  have hψ_half : ψ < 1 / 2 := kUnionClosedThreshold_lt_half hk
  have h1ψ_pos : 0 < 1 - ψ := by linarith
  have hratio_lt : ψ / (1 - ψ) < 1 := (div_lt_one h1ψ_pos).mpr (by linarith)
  set r : ℝ := (ψ / (1 - ψ) + 1) / 2
  have hr_pos : 0 < r := by positivity
  have hr_lt : r < 1 := by dsimp only [r]; linarith
  have hψr : ψ / (1 - ψ) < r := by dsimp only [r]; linarith
  set a : ℝ := -Real.log r
  have ha_pos : 0 < a := neg_pos.mpr (Real.log_neg hr_pos hr_lt)
  have hs_lim := tendsto_approxThresholdSize_div_self hk1 hg_lin
  have hrat_lim : Tendsto (fun n ↦ (approxThresholdSize k g n : ℝ) /
      ((n : ℝ) - (approxThresholdSize k g n : ℝ))) atTop (nhds (ψ / (1 - ψ))) := by
    refine (hs_lim.div ((tendsto_const_nhds (x := (1 : ℝ))).sub hs_lim) h1ψ_pos.ne').congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    dsimp only [Pi.div_apply]
    field_simp [hn_pos.ne']
  have hsqrt_atTop : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hgm1_sqrt : Tendsto (fun n : ℕ ↦ (g n - 1) / Real.sqrt (n : ℝ)) atTop atTop := by
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / Real.sqrt (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hsqrt_atTop
    have hsub : Tendsto (fun n : ℕ ↦ g n / Real.sqrt (n : ℝ) - 1 / Real.sqrt (n : ℝ))
        atTop atTop := by
      simpa [sub_eq_add_neg] using hg_sqrt.atTop_add (by simpa using hinv.neg)
    exact hsub.congr fun n ↦ by ring
  have hupper_lim : Tendsto (fun n : ℕ ↦
      (2 / a ^ 2) * (((n : ℝ) + 1) / (n : ℝ)) *
        (1 / ((g n - 1) / Real.sqrt (n : ℝ)) ^ 2)) atTop (nhds 0) := by
    have hnp1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (n : ℝ)) atTop (nhds 1) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / (n : ℝ)) atTop (nhds (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      refine (by simpa using h1 :
          Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / (n : ℝ)) atTop (nhds 1)).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      field_simp [hn_pos.ne']
    have hinv_sq : Tendsto (fun n : ℕ ↦ 1 / ((g n - 1) / Real.sqrt (n : ℝ)) ^ 2)
        atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hgm1_sqrt)
    simpa using (tendsto_const_nhds.mul hnp1).mul hinv_sq
  refine squeeze_zero'
    (Filter.Eventually.of_forall fun _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    ?_ hupper_lim
  have hev : ∀ᶠ n : ℕ in atTop,
      1 ≤ n ∧
      (approxThresholdSize k g n : ℝ) / (n : ℝ) < 1 / 2 ∧
      (approxThresholdSize k g n : ℝ) / ((n : ℝ) - (approxThresholdSize k g n : ℝ)) < r ∧
      1 < (g n - 1) / Real.sqrt (n : ℝ) :=
    (eventually_ge_atTop 1).and ((hs_lim.eventually (Iio_mem_nhds hψ_half)).and
      ((hrat_lim.eventually (Iio_mem_nhds hψr)).and
        (hgm1_sqrt.eventually (eventually_gt_atTop 1))))
  filter_upwards [hev] with n ⟨hn1, hs_half_n, hrat_n, hgm1⟩
  set s := approxThresholdSize k g n
  set t := approxUpperThreshold k n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hgm1_pos : 0 < g n - 1 := by
    have := (lt_div_iff₀ hsqrt_pos).mp hgm1; linarith
  have hs_lt_half : (s : ℝ) < (n : ℝ) / 2 := by
    have := (div_lt_iff₀ hn_pos).mp hs_half_n; linarith
  have h2s : 2 * s ≤ n := by
    exact_mod_cast (show (2 * s : ℝ) ≤ (n : ℝ) by linarith)
  have hsn : s < n := by omega
  have hs_le_sub : s ≤ n - s := by omega
  have hs_gt : ψ * (n : ℝ) + g n - 1 < (s : ℝ) := by
    rw [show s = Nat.floor (ψ * (n : ℝ) + g n) from approxThresholdSize_def k g n]
    exact Nat.sub_one_lt_floor _
  have ht_ge : (1 - ψ) * (n : ℝ) ≤ (t : ℝ) := by
    rw [show t = Nat.ceil ((1 - ψ) * (n : ℝ)) from approxUpperThreshold_def k n]
    exact Nat.le_ceil _
  have hst : n < s + t := by
    have : (n : ℝ) < ((s + t : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  set d := s + t - n
  have hd_ge : g n - 1 ≤ (d : ℝ) := by
    have : (d : ℝ) = (s : ℝ) + (t : ℝ) - (n : ℝ) := by rw [Nat.cast_sub hst.le, Nat.cast_add]
    linarith
  have hns_pos : (0 : ℝ) < (n : ℝ) - (s : ℝ) := by
    have : (s : ℝ) < (n : ℝ) := by exact_mod_cast hsn
    linarith
  have hpow_le : ((s : ℝ) / ((n : ℝ) - (s : ℝ))) ^ d ≤ r ^ d :=
    pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) hns_pos.le) hrat_n.le d
  have hr_exp : r ^ d = (Real.exp (a * (d : ℝ)))⁻¹ := by
    have hr_eq : r = Real.exp (-a) := by dsimp only [a]; rw [neg_neg, Real.exp_log hr_pos]
    rw [hr_eq, ← Real.exp_nat_mul, show (d : ℝ) * (-a) = -(a * (d : ℝ)) by ring, Real.exp_neg]
  have had_pos : 0 < a * (d : ℝ) := mul_pos ha_pos (lt_of_lt_of_le hgm1_pos hd_ge)
  have hexp_ge : (a * (g n - 1)) ^ 2 / 2 ≤ Real.exp (a * (d : ℝ)) :=
    (by gcongr : (a * (g n - 1)) ^ 2 / 2 ≤ (a * (d : ℝ)) ^ 2 / 2).trans
      (sq_div_two_le_exp had_pos.le)
  have hinv_le : (Real.exp (a * (d : ℝ)))⁻¹ ≤ 2 / (a * (g n - 1)) ^ 2 :=
    (inv_anti₀ (by positivity) hexp_ge).trans (by field_simp; rfl)
  calc (#(layerGe n t) : ℝ) / (#(layerEq n s) : ℝ)
    _ ≤ (n + 1 : ℝ) * ((s : ℝ) / ((n : ℝ) - (s : ℝ))) ^ d :=
        card_layerGe_div_card_layerEq_le hsn hst hs_le_sub
    _ ≤ (n + 1 : ℝ) * r ^ d := mul_le_mul_of_nonneg_left hpow_le (by positivity)
    _ ≤ (n + 1 : ℝ) * (2 / (a * (g n - 1)) ^ 2) := by
        rw [hr_exp]; exact mul_le_mul_of_nonneg_left hinv_le (by positivity)
    _ = (2 / a ^ 2) * (((n : ℝ) + 1) / (n : ℝ)) *
          (1 / ((g n - 1) / Real.sqrt (n : ℝ)) ^ 2) := by
        rw [div_pow, Real.sq_sqrt hn_pos.le]
        field_simp [ha_pos.ne', hgm1_pos.ne', hn_pos.ne']

/-! ### 5. Uniform Convergence of Element Frequencies to $\psi_k$ -/

private lemma memberFreq_approxUnionClosedFamily_dist_le {n s t : ℕ}
    (hs1 : 1 ≤ s) (hst : s < t) (hsn : s ≤ n) (i : Fin n) :
    |(memberFreq (approxUnionClosedFamily n s t) i : ℝ) /
        (#(approxUnionClosedFamily n s t) : ℝ) - (s : ℝ) / (n : ℝ)| ≤
      (#(layerGe n t) : ℝ) / (#(layerEq n s) : ℝ) := by
  have hn1 : 1 ≤ n := le_trans hs1 hsn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hfreq : memberFreq (approxUnionClosedFamily n s t) i =
      memberFreq (layerEq n s) i + memberFreq (layerGe n t) i := by
    rw [approxUnionClosedFamily_def]
    exact memberFreq_union_of_disjoint (disjoint_layerEq_layerGe hst) i
  have hcard := card_approxUnionClosedFamily (n := n) hst
  have hf1_eq : (memberFreq (layerEq n s) i : ℝ) =
      ((s : ℝ) / (n : ℝ)) * (#(layerEq n s) : ℝ) := by
    rw [memberFreq_layerEq hs1 i, card_layerEq]
    have hid : n * (n - 1).choose (s - 1) = n.choose s * s := by
      have h := Nat.add_one_mul_choose_eq (n - 1) (s - 1)
      rw [show n - 1 + 1 = n by omega, show s - 1 + 1 = s by omega] at h
      linarith
    have hidR : (n : ℝ) * ((n - 1).choose (s - 1) : ℝ) = (n.choose s : ℝ) * (s : ℝ) := by
      exact_mod_cast hid
    field_simp [hn_pos.ne']; linarith
  set N₁ : ℝ := (#(layerEq n s) : ℝ)
  set N₂ : ℝ := (#(layerGe n t) : ℝ)
  set f₂ : ℝ := (memberFreq (layerGe n t) i : ℝ)
  have hN₁_pos : 0 < N₁ := by
    dsimp only [N₁]; rw [card_layerEq]; exact_mod_cast Nat.choose_pos hsn
  have hN₂_nonneg : 0 ≤ N₂ := Nat.cast_nonneg _
  have hf₂_nonneg : 0 ≤ f₂ := Nat.cast_nonneg _
  have hf₂_le : f₂ ≤ N₂ := by
    dsimp only [f₂, N₂]; exact_mod_cast PaperLib.Finset.memberFreq_le_card (layerGe n t) i
  have hsn_nonneg : 0 ≤ (s : ℝ) / (n : ℝ) := by positivity
  have hsn_le_one : (s : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hsn)
  have hden_pos : 0 < N₁ + N₂ := by linarith
  have hdiff : (memberFreq (approxUnionClosedFamily n s t) i : ℝ) /
      (#(approxUnionClosedFamily n s t) : ℝ) - (s : ℝ) / (n : ℝ) =
      (f₂ - ((s : ℝ) / (n : ℝ)) * N₂) / (N₁ + N₂) := by
    rw [hfreq, hcard, Nat.cast_add, Nat.cast_add, hf1_eq]
    dsimp only [N₁, N₂, f₂] at hden_pos ⊢
    field_simp [hn_pos.ne', hden_pos.ne']
    ring
  rw [hdiff, abs_div, abs_of_pos hden_pos]
  have habs_le : |f₂ - ((s : ℝ) / (n : ℝ)) * N₂| ≤ N₂ := by
    rw [abs_le]; constructor <;> nlinarith
  exact (div_le_div_of_nonneg_right habs_le hden_pos.le).trans
    (div_le_div_of_nonneg_left hN₂_nonneg hN₁_pos (by linarith))

/-- Uniform convergence of all element frequencies in `yusterApproxFamily k g n` to $\psi_k$. -/
theorem eventually_memberFreq_yusterApproxFamily_close {k : ℕ} (hk : 2 ≤ k) {g : ℕ → ℝ}
    (hg_sqrt : Tendsto (fun n ↦ g n / Real.sqrt n) atTop atTop)
    (hg_lin : Tendsto (fun n ↦ g n / (n : ℝ)) atTop (nhds 0)) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ i : Fin n,
      |(memberFreq (yusterApproxFamily k g n) i : ℝ) /
          (#(yusterApproxFamily k g n) : ℝ) - kUnionClosedThreshold k| < ε := by
  intro ε hε
  set ψ := kUnionClosedThreshold k
  have hk1 : 1 ≤ k := by omega
  have hψ_pos : 0 < ψ := kUnionClosedThreshold_pos hk1
  have hψ_half : ψ < 1 / 2 := kUnionClosedThreshold_lt_half hk
  have hs_lim := tendsto_approxThresholdSize_div_self hk1 hg_lin
  have hev_dom := (tendsto_card_layerGe_div_layerEq_zero hk hg_sqrt hg_lin).eventually
    (Iio_mem_nhds (show (0 : ℝ) < ε / 2 by linarith))
  have hev_s : ∀ᶠ n : ℕ in atTop, |(approxThresholdSize k g n : ℝ) / (n : ℝ) - ψ| < ε / 2 :=
    (Metric.tendsto_nhds.mp hs_lim (ε / 2) (by linarith)).mono fun n hn ↦ by
      simpa [Real.dist_eq] using hn
  have hev_pos : ∀ᶠ n : ℕ in atTop,
      1 ≤ approxThresholdSize k g n ∧
      approxThresholdSize k g n < approxUpperThreshold k n ∧
      approxThresholdSize k g n ≤ n := by
    filter_upwards [hs_lim.eventually (Ioi_mem_nhds (by linarith : ψ / 2 < ψ)),
      hs_lim.eventually (Iio_mem_nhds hψ_half),
      tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (2 / ψ)),
      eventually_ge_atTop 1] with n hn1 hn2 hn3 hnge1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnge1
    have hs_gt1 : (1 : ℝ) < (approxThresholdSize k g n : ℝ) := by
      have hmul := (lt_div_iff₀ hn_pos).mp hn1
      have h2n := (div_lt_iff₀ hψ_pos).mp hn3
      linarith
    have hs_lt_half : (approxThresholdSize k g n : ℝ) < (n : ℝ) / 2 := by
      have := (div_lt_iff₀ hn_pos).mp hn2; linarith
    have ht_ge : (1 - ψ) * (n : ℝ) ≤ (approxUpperThreshold k n : ℝ) := by
      rw [approxUpperThreshold_def]; exact Nat.le_ceil _
    refine ⟨by exact_mod_cast hs_gt1.le, ?_,
      by exact_mod_cast (by linarith : (approxThresholdSize k g n : ℝ) ≤ (n : ℝ))⟩
    have : (approxThresholdSize k g n : ℝ) < (approxUpperThreshold k n : ℝ) := by nlinarith
    exact_mod_cast this
  filter_upwards [hev_dom, hev_s, hev_pos] with n hdom_n hs_n ⟨hs1, hst, hsn⟩ i
  rw [yusterApproxFamily_def]
  have htri := memberFreq_approxUnionClosedFamily_dist_le hs1 hst hsn i
  linarith [abs_sub_le
    ((memberFreq (approxUnionClosedFamily n (approxThresholdSize k g n)
        (approxUpperThreshold k n)) i : ℝ) /
      (#(approxUnionClosedFamily n (approxThresholdSize k g n)
        (approxUpperThreshold k n)) : ℝ))
    ((approxThresholdSize k g n : ℝ) / (n : ℝ)) ψ]

/-! ### 6. Exact Expectation, Negative-Correlation Variance Bound, and Exact $k = 2$ Variance -/

private lemma card_layerEq_filter_disjoint (n s : ℕ) (S : Finset (Fin n)) :
    #((layerEq n s).filter (fun A ↦ Disjoint A S)) = (n - #S).choose s := by
  have heq : (layerEq n s).filter (fun A ↦ Disjoint A S) = (univ \ S).powersetCard s := by
    ext A
    simp only [mem_filter, mem_layerEq, mem_powersetCard, subset_sdiff, subset_univ, true_and]
    tauto
  rw [heq, card_powersetCard, card_sdiff, Finset.inter_univ, card_univ, Fintype.card_fin]

private lemma card_piFinset_layerEq (n s k : ℕ) :
    #(Fintype.piFinset (fun _ : Fin k ↦ layerEq n s)) = (n.choose s) ^ k := by
  rw [Fintype.card_piFinset]; simp [card_layerEq]

private lemma card_piFinset_layerEq_filter_disjoint (n s k : ℕ) (S : Finset (Fin n)) :
    #((Fintype.piFinset (fun _ : Fin k ↦ layerEq n s)).filter
        (fun f ↦ Disjoint (univ.biUnion f) S)) =
      ((n - #S).choose s) ^ k := by
  have heq : (Fintype.piFinset (fun _ : Fin k ↦ layerEq n s)).filter
      (fun f ↦ Disjoint (univ.biUnion f) S) =
      Fintype.piFinset (fun _ : Fin k ↦ (layerEq n s).filter (fun A ↦ Disjoint A S)) := by
    ext f
    simp only [mem_filter, Fintype.mem_piFinset, Finset.disjoint_biUnion_left, mem_univ,
      forall_const]
    exact ⟨fun ⟨h1, h2⟩ r ↦ ⟨h1 r, h2 r⟩, fun h ↦ ⟨fun r ↦ (h r).1, fun r ↦ (h r).2⟩⟩
  rw [heq, Fintype.card_piFinset]
  simp [card_layerEq_filter_disjoint]

private def missInd {n k : ℕ} (i : Fin n) (f : Fin k → Finset (Fin n)) : ℝ :=
  if i ∉ univ.biUnion f then 1 else 0

private lemma kUnionCard_eq_sub_sum_missInd {n k : ℕ} (f : Fin k → Finset (Fin n)) :
    (kUnionCard f : ℝ) = (n : ℝ) - ∑ i : Fin n, missInd i f := by
  rw [kUnionCard_def]
  have hsum : ∑ i : Fin n, missInd i f =
      (#(univ.filter (fun i : Fin n ↦ i ∉ univ.biUnion f)) : ℝ) := by
    simp [missInd, Finset.sum_boole]
  rw [hsum]
  have hpart := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
    (p := fun i ↦ i ∈ univ.biUnion f)
  have hmem : univ.filter (fun i : Fin n ↦ i ∈ univ.biUnion f) = univ.biUnion f := by
    ext i; simp
  rw [hmem, card_univ, Fintype.card_fin] at hpart
  have hpartR : (#(univ.biUnion f) : ℝ) +
      (#(univ.filter (fun i : Fin n ↦ i ∉ univ.biUnion f)) : ℝ) = (n : ℝ) := by
    exact_mod_cast hpart
  linarith

private lemma sum_missInd (n s k : ℕ) (i : Fin n) :
    ∑ f ∈ Fintype.piFinset (fun _ : Fin k ↦ layerEq n s), missInd i f =
      ((n - 1).choose s : ℝ) ^ k := by
  have h1 : ∑ f ∈ Fintype.piFinset (fun _ : Fin k ↦ layerEq n s), missInd i f =
      (#((Fintype.piFinset (fun _ : Fin k ↦ layerEq n s)).filter
          (fun f ↦ Disjoint (univ.biUnion f) {i})) : ℝ) := by
    simp [missInd, Finset.sum_boole, Finset.disjoint_singleton_right]
  rw [h1, card_piFinset_layerEq_filter_disjoint, card_singleton]
  push_cast; rfl

private lemma sum_missInd_mul (n s k : ℕ) {i j : Fin n} (hij : i ≠ j) :
    ∑ f ∈ Fintype.piFinset (fun _ : Fin k ↦ layerEq n s), missInd i f * missInd j f =
      ((n - 2).choose s : ℝ) ^ k := by
  have hprod : ∀ f : Fin k → Finset (Fin n),
      missInd i f * missInd j f = if Disjoint (univ.biUnion f) {i, j} then 1 else 0 := by
    intro f
    simp only [missInd, Finset.disjoint_insert_right, Finset.disjoint_singleton_right]
    split_ifs <;> simp_all
  have h1 : ∑ f ∈ Fintype.piFinset (fun _ : Fin k ↦ layerEq n s), missInd i f * missInd j f =
      (#((Fintype.piFinset (fun _ : Fin k ↦ layerEq n s)).filter
          (fun f ↦ Disjoint (univ.biUnion f) {i, j})) : ℝ) := by
    simp [hprod, Finset.sum_boole]
  rw [h1, card_piFinset_layerEq_filter_disjoint, card_pair hij]
  push_cast; rfl

private lemma mul_choose_sub_one {n s : ℕ} (hn : 1 ≤ n) (hsn : s ≤ n) :
    n * (n - 1).choose s = (n - s) * n.choose s := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  by_cases hsm : s = m + 1
  · subst hsm; simp
  · have hle : s ≤ m := by omega
    simp only [Nat.add_sub_cancel]
    rw [← Nat.choose_symm hle, ← Nat.choose_symm hsn, show m + 1 - s = (m - s) + 1 by omega]
    linarith [Nat.add_one_mul_choose_eq m (m - s)]

private lemma choose_sub_one_div {n s : ℕ} (hn : 1 ≤ n) (hsn : s ≤ n) :
    ((n - 1).choose s : ℝ) / (n.choose s : ℝ) = 1 - (s : ℝ) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hch_pos : (0 : ℝ) < (n.choose s : ℝ) := by exact_mod_cast Nat.choose_pos hsn
  have hidR : (n : ℝ) * ((n - 1).choose s : ℝ) = ((n - s : ℕ) : ℝ) * (n.choose s : ℝ) := by
    exact_mod_cast mul_choose_sub_one hn hsn
  rw [Nat.cast_sub hsn] at hidR
  field_simp [hn_pos.ne', hch_pos.ne']; linarith

private lemma choose_sub_two_div {n s : ℕ} (hn : 2 ≤ n) (hsn : s ≤ n) :
    ((n - 2).choose s : ℝ) / (n.choose s : ℝ) =
      (((n : ℝ) - s) * ((n : ℝ) - s - 1)) / ((n : ℝ) * ((n : ℝ) - 1)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hch_pos : (0 : ℝ) < (n.choose s : ℝ) := by exact_mod_cast Nat.choose_pos hsn
  by_cases hs_eq : s = n
  · rw [hs_eq, Nat.choose_eq_zero_of_lt (by omega : n - 2 < n)]
    simp
  · by_cases hs_eq1 : s = n - 1
    · rw [hs_eq1, Nat.choose_eq_zero_of_lt (by omega : n - 2 < n - 1), Nat.cast_zero, zero_div,
        Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      ring
    · have h1 := mul_choose_sub_one (by omega : 1 ≤ n) hsn
      have h2 := mul_choose_sub_one (n := n - 1) (s := s) (by omega) (by omega)
      rw [show n - 1 - 1 = n - 2 by omega] at h2
      have hmul : n * (n - 1) * (n - 2).choose s = (n - s) * (n - 1 - s) * n.choose s :=
        calc n * (n - 1) * (n - 2).choose s
          _ = n * ((n - 1) * (n - 2).choose s) := by ring
          _ = n * ((n - 1 - s) * (n - 1).choose s) := by rw [h2]
          _ = (n - 1 - s) * (n * (n - 1).choose s) := by ring
          _ = (n - 1 - s) * ((n - s) * n.choose s) := by rw [h1]
          _ = (n - s) * (n - 1 - s) * n.choose s := by ring
      have hmulR : (n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2).choose s : ℝ) =
          ((n - s : ℕ) : ℝ) * ((n - 1 - s : ℕ) : ℝ) * (n.choose s : ℝ) := by
        exact_mod_cast hmul
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub hsn,
        Nat.cast_sub (by omega : s ≤ n - 1), Nat.cast_sub (by omega : 1 ≤ n),
        Nat.cast_one] at hmulR
      field_simp [hn_pos.ne', hn1_pos.ne', hch_pos.ne']
      linarith

/-- Exact expected cardinality of the union of $k$ i.i.d. uniform $s$-subsets of $[n]$. -/
theorem expectedKUnionCard_eq {n s k : ℕ} (hn : 1 ≤ n) (hsn : s ≤ n) :
    expectedKUnionCard n s k = (n : ℝ) * (1 - (1 - (s : ℝ) / (n : ℝ)) ^ k) := by
  rw [expectedKUnionCard_def]
  set Ω := Fintype.piFinset (fun _ : Fin k ↦ layerEq n s)
  set N : ℝ := (n.choose s : ℝ) ^ k
  have hN_pos : 0 < N := pow_pos (by exact_mod_cast Nat.choose_pos hsn) k
  have hcardΩ : (#Ω : ℝ) = N := by
    dsimp only [Ω, N]; rw [card_piFinset_layerEq]; push_cast; rfl
  have hsum : ∑ f ∈ Ω, (kUnionCard f : ℝ) =
      N * (n : ℝ) - (n : ℝ) * ((n - 1).choose s : ℝ) ^ k :=
    calc ∑ f ∈ Ω, (kUnionCard f : ℝ)
      _ = ∑ f ∈ Ω, ((n : ℝ) - ∑ i : Fin n, missInd i f) :=
          Finset.sum_congr rfl fun f _ ↦ kUnionCard_eq_sub_sum_missInd f
      _ = ∑ _f ∈ Ω, (n : ℝ) - ∑ f ∈ Ω, ∑ i : Fin n, missInd i f := by
          rw [Finset.sum_sub_distrib]
      _ = (#Ω : ℝ) * (n : ℝ) - ∑ i : Fin n, ∑ f ∈ Ω, missInd i f := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_comm]
      _ = N * (n : ℝ) - (n : ℝ) * ((n - 1).choose s : ℝ) ^ k := by
          rw [hcardΩ]; dsimp only [Ω]; simp [sum_missInd, Finset.sum_const, Fintype.card_fin]
  rw [hsum, sub_div, mul_div_cancel_left₀ _ hN_pos.ne', mul_div_assoc]
  have hq : ((n - 1).choose s : ℝ) ^ k / N = (1 - (s : ℝ) / (n : ℝ)) ^ k := by
    dsimp only [N]; rw [← div_pow, choose_sub_one_div hn hsn]
  rw [hq]; ring

private lemma varianceKUnionCard_exact_decomp {n s k : ℕ} (hn : 2 ≤ n) (hsn : s ≤ n) :
    varianceKUnionCard n s k =
      (n : ℝ) * ((1 - (s : ℝ) / (n : ℝ)) ^ k) * (1 - (1 - (s : ℝ) / (n : ℝ)) ^ k) +
      (n : ℝ) * ((n : ℝ) - 1) *
        ((((((n : ℝ) - s) * ((n : ℝ) - s - 1)) / ((n : ℝ) * ((n : ℝ) - 1))) ^ k) -
          ((1 - (s : ℝ) / (n : ℝ)) ^ k) ^ 2) := by
  have hn1 : 1 ≤ n := by omega
  set Ω := Fintype.piFinset (fun _ : Fin k ↦ layerEq n s)
  set N : ℝ := (n.choose s : ℝ) ^ k
  set q : ℝ := (1 - (s : ℝ) / (n : ℝ)) ^ k
  set q₂ : ℝ := ((((n : ℝ) - s) * ((n : ℝ) - s - 1)) / ((n : ℝ) * ((n : ℝ) - 1))) ^ k
  have hN_pos : 0 < N := pow_pos (by exact_mod_cast Nat.choose_pos hsn) k
  have hcardΩ : (#Ω : ℝ) = N := by
    dsimp only [Ω, N]; rw [card_piFinset_layerEq]; push_cast; rfl
  have hq_eq : ((n - 1).choose s : ℝ) ^ k = N * q := by
    dsimp only [q]
    rw [← choose_sub_one_div hn1 hsn, div_pow]
    exact (mul_div_cancel₀ _ hN_pos.ne').symm
  have hq₂_eq : ((n - 2).choose s : ℝ) ^ k = N * q₂ := by
    dsimp only [q₂]
    rw [← choose_sub_two_div hn hsn, div_pow]
    exact (mul_div_cancel₀ _ hN_pos.ne').symm
  have hS1 : ∑ f ∈ Ω, (∑ i : Fin n, missInd i f) = N * ((n : ℝ) * q) := by
    rw [Finset.sum_comm]
    simp [Ω, sum_missInd, hq_eq, Finset.sum_const, Fintype.card_fin]
    ring
  have hS2 : ∑ f ∈ Ω, (∑ i : Fin n, missInd i f) ^ 2 =
      N * ((n : ℝ) * q + (n : ℝ) * ((n : ℝ) - 1) * q₂) := by
    have hexp : ∀ f ∈ Ω, (∑ i : Fin n, missInd i f) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, missInd i f * missInd j f := fun f _ ↦ by
      rw [sq, Finset.sum_mul_sum]
    rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
    have hinner : ∀ i : Fin n,
        ∑ f ∈ Ω, ∑ j : Fin n, missInd i f * missInd j f =
          N * q + ((n : ℝ) - 1) * (N * q₂) := by
      intro i
      rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ (mem_univ i)]
      have hdiag : ∑ f ∈ Ω, missInd i f * missInd i f = N * q := by
        have hsq : ∀ f : Fin k → Finset (Fin n), missInd i f * missInd i f = missInd i f := by
          intro f; simp only [missInd]; split_ifs <;> norm_num
        dsimp only [Ω]; simp only [hsq, sum_missInd, hq_eq]
      have hoff : ∑ j ∈ univ.erase i, ∑ f ∈ Ω, missInd i f * missInd j f =
          ((n : ℝ) - 1) * (N * q₂) := by
        have hcongr : ∀ j ∈ univ.erase i, ∑ f ∈ Ω, missInd i f * missInd j f = N * q₂ :=
          fun j hj ↦ by rw [sum_missInd_mul n s k (Finset.ne_of_mem_erase hj).symm, hq₂_eq]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul,
          card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, Nat.cast_sub hn1,
          Nat.cast_one]
      rw [hdiag, hoff]
    rw [Finset.sum_congr rfl fun i _ ↦ hinner i, Finset.sum_const, nsmul_eq_mul,
      card_univ, Fintype.card_fin]
    ring
  rw [varianceKUnionCard_def, expectedKUnionCard_eq hn1 hsn]
  have hterm : ∀ f ∈ Ω,
      ((kUnionCard f : ℝ) - (n : ℝ) * (1 - q)) ^ 2 =
        (∑ i : Fin n, missInd i f) ^ 2 -
          2 * ((n : ℝ) * q) * (∑ i : Fin n, missInd i f) + ((n : ℝ) * q) ^ 2 := fun f _ ↦ by
    rw [kUnionCard_eq_sub_sum_missInd f]; ring
  have htot : ∑ f ∈ Ω, ((kUnionCard f : ℝ) - (n : ℝ) * (1 - q)) ^ 2 =
      N * ((n : ℝ) * q * (1 - q) + (n : ℝ) * ((n : ℝ) - 1) * (q₂ - q ^ 2)) := by
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hS2, hS1, Finset.sum_const, nsmul_eq_mul, hcardΩ]
    ring
  rw [htot, mul_div_cancel_left₀ _ hN_pos.ne']

/-- Negative-correlation upper bound on the union-size variance:
$\mathrm{Var}(|\bigcup_{r=1}^k A_r|) \le n/4$. -/
theorem varianceKUnionCard_le {n s k : ℕ} (hn : 2 ≤ n) (hsn : s ≤ n) :
    varianceKUnionCard n s k ≤ (n : ℝ) / 4 := by
  rw [varianceKUnionCard_exact_decomp hn hsn]
  set b : ℝ := 1 - (s : ℝ) / (n : ℝ)
  set a : ℝ := (((n : ℝ) - s) * ((n : ℝ) - s - 1)) / ((n : ℝ) * ((n : ℝ) - 1))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have ha_nonneg : 0 ≤ a := by
    dsimp only [a]
    by_cases hs_eq : s = n
    · rw [hs_eq]; simp
    · have h1 : (0 : ℝ) ≤ (n : ℝ) - (s : ℝ) := by
        have : (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast hsn
        linarith
      have h2 : (0 : ℝ) ≤ (n : ℝ) - (s : ℝ) - 1 := by
        have hle : (s : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : s ≤ n - 1)
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hle
        linarith
      exact div_nonneg (mul_nonneg h1 h2) (mul_pos hn_pos hn1_pos).le
  have ha_le_bsq : a ≤ b ^ 2 := by
    have hdiff : b ^ 2 - a =
        ((n : ℝ) - s) * (s : ℝ) / ((n : ℝ) ^ 2 * ((n : ℝ) - 1)) := by
      dsimp only [a, b]; field_simp [hn_pos.ne', hn1_pos.ne']; ring
    have h1 : (0 : ℝ) ≤ (n : ℝ) - (s : ℝ) := by
      have : (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast hsn
      linarith
    have hnonneg : 0 ≤ b ^ 2 - a := by
      rw [hdiff]; exact div_nonneg (mul_nonneg h1 (Nat.cast_nonneg _)) (by positivity)
    linarith
  have hcov : a ^ k - (b ^ k) ^ 2 ≤ 0 := by
    have hpow : a ^ k ≤ (b ^ 2) ^ k := pow_le_pow_left₀ ha_nonneg ha_le_bsq k
    rw [← pow_mul, mul_comm 2 k, pow_mul] at hpow
    linarith
  have hterm2 := mul_nonpos_of_nonneg_of_nonpos (mul_pos hn_pos hn1_pos).le hcov
  have hq_le : b ^ k * (1 - b ^ k) ≤ 1 / 4 := by nlinarith [sq_nonneg (b ^ k - 1 / 2)]
  nlinarith

/-- Exact hypergeometric variance formula for $k = 2$:
$\mathrm{Var}(|A_1 \cup A_2|) = \frac{s^2 (n - s)^2}{n^2 (n - 1)}$. -/
theorem varianceKUnionCard_two_eq {n s : ℕ} (hn : 2 ≤ n) (hsn : s ≤ n) :
    varianceKUnionCard n s 2 =
      ((s : ℝ) ^ 2 * ((n : ℝ) - s) ^ 2) / ((n : ℝ) ^ 2 * ((n : ℝ) - 1)) := by
  rw [varianceKUnionCard_exact_decomp hn hsn]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  field_simp [hn_pos.ne', hn1_pos.ne']
  ring

/-- The true variance of $|A_1 \cup A_2|$ for $s_n = \lfloor \psi n + g(n) \rfloor$ grows like
$\Theta(n)$, so $\mathrm{Var}(|A_1 \cup A_2|) / \sqrt{n} \to +\infty$ (refuting the literal
$O(n^{1/2})$ variance claim; it is the standard deviation that is $O(n^{1/2})$). -/
theorem tendsto_varianceKUnionCard_two_div_sqrt_atTop {g : ℕ → ℝ}
    (hg_lin : Tendsto (fun n ↦ g n / (n : ℝ)) atTop (nhds 0)) :
    Tendsto (fun n ↦
      varianceKUnionCard n (approxThresholdSize 2 g n) 2 / Real.sqrt n) atTop atTop := by
  set ψ := kUnionClosedThreshold 2
  have hψ_pos : 0 < ψ := kUnionClosedThreshold_pos (by norm_num)
  have hψ_half : ψ < 1 / 2 := kUnionClosedThreshold_lt_half (by norm_num)
  have hs_lim := tendsto_approxThresholdSize_div_self (k := 2) (by norm_num) hg_lin
  have hnn1 : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) - 1)) atTop (nhds 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (1 - 1 / (n : ℝ))) atTop (nhds (1 / (1 - 0))) :=
      tendsto_const_nhds.div
        (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop))
        (by norm_num)
    refine (by simpa using h1 :
        Tendsto (fun n : ℕ ↦ (1 : ℝ) / (1 - 1 / (n : ℝ))) atTop (nhds 1)).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      linarith
    field_simp [hn_pos.ne', hn1_pos.ne']
  have hcoeff_lim :=
    ((hs_lim.pow 2).mul (((tendsto_const_nhds (x := (1 : ℝ))).sub hs_lim).pow 2)).mul hnn1
  have hpos_lim : 0 < ψ ^ 2 * (1 - ψ) ^ 2 * 1 := by
    have : 0 < 1 - ψ := by linarith
    positivity
  have hprod := Filter.Tendsto.pos_mul_atTop hpos_lim hcoeff_lim
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 2, hs_lim.eventually (Iio_mem_nhds hψ_half)] with
      n hn2 hs_half
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    linarith
  have hsn : approxThresholdSize 2 g n ≤ n := by
    have := (div_lt_iff₀ hn_pos).mp hs_half
    exact_mod_cast (by linarith : (approxThresholdSize 2 g n : ℝ) ≤ (n : ℝ))
  rw [varianceKUnionCard_two_eq hn2 hsn]
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  field_simp [hn_pos.ne', hn1_pos.ne', hsqrt_pos.ne']
  simp only [Function.comp_apply]
  rw [mul_assoc, Real.mul_self_sqrt hn_pos.le]
  ring

/-! ### 7. Chebyshev's Inequality and Approximate $k$-Union-Closure -/

/-- Chebyshev bound on the failure probability of $k$-union-closure for
`approxUnionClosedFamily n s t`. -/
theorem one_sub_kUnionClosedProb_le_chebyshev {n s t k : ℕ} (hsn : s ≤ n)
    (hμ : (t : ℝ) < expectedKUnionCard n s k) :
    1 - kUnionClosedProb k (approxUnionClosedFamily n s t) ≤
      varianceKUnionCard n s k / (expectedKUnionCard n s k - t) ^ 2 := by
  set ℱ := approxUnionClosedFamily n s t
  set Piℱ := Fintype.piFinset (fun _ : Fin k ↦ ℱ)
  set Ω := Fintype.piFinset (fun _ : Fin k ↦ layerEq n s)
  set μ := expectedKUnionCard n s k
  have hchoose_pos : (0 : ℝ) < (n.choose s : ℝ) := by exact_mod_cast Nat.choose_pos hsn
  have hN_pos : (0 : ℝ) < (n.choose s : ℝ) ^ k := pow_pos hchoose_pos k
  have hsub_layer : layerEq n s ⊆ ℱ := by
    rw [show ℱ = layerEq n s ∪ layerGe n t from rfl]
    exact subset_union_left
  have hcard_le : (n.choose s : ℝ) ≤ (#ℱ : ℝ) := by
    rw [← card_layerEq n s]
    exact_mod_cast Finset.card_le_card hsub_layer
  have hFpow_pos : (0 : ℝ) < (#ℱ : ℝ) ^ k := pow_pos (lt_of_lt_of_le hchoose_pos hcard_le) k
  have hN_le_F : (n.choose s : ℝ) ^ k ≤ (#ℱ : ℝ) ^ k :=
    pow_le_pow_left₀ hchoose_pos.le hcard_le k
  have hpart := Finset.card_filter_add_card_filter_not (s := Piℱ)
    (p := fun f ↦ univ.biUnion f ∈ ℱ)
  rw [show #Piℱ = (#ℱ) ^ k by dsimp only [Piℱ]; rw [Fintype.card_piFinset]; simp] at hpart
  have hpartR : (#(Piℱ.filter (fun f ↦ univ.biUnion f ∈ ℱ)) : ℝ) +
      (#(Piℱ.filter (fun f ↦ univ.biUnion f ∉ ℱ)) : ℝ) = (#ℱ : ℝ) ^ k := by exact_mod_cast hpart
  have h1sub : 1 - kUnionClosedProb k ℱ =
      (#(Piℱ.filter (fun f ↦ univ.biUnion f ∉ ℱ)) : ℝ) / ((#ℱ : ℝ) ^ k) := by
    rw [kUnionClosedProb_def]; field_simp [hFpow_pos.ne']; linarith
  have hbad_sub : Piℱ.filter (fun f ↦ univ.biUnion f ∉ ℱ) ⊆
      Ω.filter (fun f ↦ kUnionCard f < t) := by
    intro f hf
    simp only [mem_filter, Piℱ, Ω, Fintype.mem_piFinset] at hf ⊢
    have hlt_t : kUnionCard f < t := by
      by_contra hge
      push Not at hge
      exact hf.2 (by
        rw [show ℱ = layerEq n s ∪ layerGe n t from rfl]
        exact mem_union_right _ (mem_layerGe.mpr hge))
    refine ⟨fun r ↦ ?_, hlt_t⟩
    have hfr := hf.1 r
    have hfr_card : #(f r) < t :=
      lt_of_le_of_lt (Finset.card_le_card (Finset.subset_biUnion_of_mem f (mem_univ r))) hlt_t
    rw [show ℱ = layerEq n s ∪ layerGe n t from rfl, mem_union] at hfr
    rcases hfr with h1 | h2
    · exact h1
    · rw [mem_layerGe] at h2; omega
  have hbad_card : (#(Piℱ.filter (fun f ↦ univ.biUnion f ∉ ℱ)) : ℝ) ≤
      (#(Ω.filter (fun f ↦ kUnionCard f < t)) : ℝ) := by
    exact_mod_cast Finset.card_le_card hbad_sub
  have hcheb_sum : (#(Ω.filter (fun f ↦ kUnionCard f < t)) : ℝ) * (μ - (t : ℝ)) ^ 2 ≤
      ∑ f ∈ Ω, ((kUnionCard f : ℝ) - μ) ^ 2 := by
    have hterm : ∀ f ∈ Ω.filter (fun f ↦ kUnionCard f < t),
        (μ - (t : ℝ)) ^ 2 ≤ ((kUnionCard f : ℝ) - μ) ^ 2 := by
      intro f hf
      have hft : (kUnionCard f : ℝ) < (t : ℝ) := by exact_mod_cast (mem_filter.mp hf).2
      nlinarith
    calc (#(Ω.filter (fun f ↦ kUnionCard f < t)) : ℝ) * (μ - (t : ℝ)) ^ 2
      _ = ∑ _f ∈ Ω.filter (fun f ↦ kUnionCard f < t), (μ - (t : ℝ)) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ f ∈ Ω.filter (fun f ↦ kUnionCard f < t), ((kUnionCard f : ℝ) - μ) ^ 2 :=
          Finset.sum_le_sum hterm
      _ ≤ ∑ f ∈ Ω, ((kUnionCard f : ℝ) - μ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
  have hμt_pos : 0 < μ - (t : ℝ) := sub_pos.mpr hμ
  rw [h1sub, varianceKUnionCard_def]
  calc (#(Piℱ.filter (fun f ↦ univ.biUnion f ∉ ℱ)) : ℝ) / ((#ℱ : ℝ) ^ k)
    _ ≤ (#(Ω.filter (fun f ↦ kUnionCard f < t)) : ℝ) / ((#ℱ : ℝ) ^ k) :=
        div_le_div_of_nonneg_right hbad_card hFpow_pos.le
    _ ≤ (#(Ω.filter (fun f ↦ kUnionCard f < t)) : ℝ) / ((n.choose s : ℝ) ^ k) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) hN_pos hN_le_F
    _ ≤ (∑ f ∈ Ω, ((kUnionCard f : ℝ) - μ) ^ 2) / ((n.choose s : ℝ) ^ k) / (μ - (t : ℝ)) ^ 2 := by
        rw [div_div, div_le_div_iff₀ hN_pos (mul_pos hN_pos (sq_pos_of_pos hμt_pos))]
        nlinarith [hcheb_sum]

private lemma pow_sub_pow_ge_mul_pow {a b : ℝ} {k : ℕ} (hk : 1 ≤ k) (hb : 0 ≤ b) (hba : b ≤ a) :
    (a - b) * a ^ (k - 1) ≤ a ^ k - b ^ k := by
  have hid : a ^ k - b ^ k = (a - b) * a ^ (k - 1) + b * (a ^ (k - 1) - b ^ (k - 1)) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ', pow_succ']
    ring
  rw [hid]
  nlinarith [pow_le_pow_left₀ hb hba (k - 1)]

private lemma kUnionClosedProb_le_one (k : ℕ) {n : ℕ} (ℱ : Finset (Finset (Fin n))) :
    kUnionClosedProb k ℱ ≤ 1 := by
  rw [kUnionClosedProb_def]
  have hle : #((Fintype.piFinset (fun _ : Fin k ↦ ℱ)).filter (fun f ↦ univ.biUnion f ∈ ℱ)) ≤
      (#ℱ) ^ k :=
    (Finset.card_filter_le _ _).trans (by rw [Fintype.card_piFinset]; simp)
  by_cases hℱ : #ℱ = 0
  · rw [hℱ, Nat.cast_zero]
    by_cases hk : k = 0
    · subst hk; exact_mod_cast (by simpa using hle)
    · rw [zero_pow hk, div_zero]; norm_num
  · have hpos : (0 : ℝ) < (#ℱ : ℝ) ^ k :=
      pow_pos (by exact_mod_cast Nat.pos_of_ne_zero hℱ) k
    rw [div_le_one hpos]
    exact_mod_cast hle

/-- For every $k \ge 2$ and $n \gg g(n) \gg n^{1/2}$, Yuster's family `yusterApproxFamily k g n`
is asymptotically $k$-union-closed: `kUnionClosedProb k (yusterApproxFamily k g n) → 1`. -/
theorem tendsto_kUnionClosedProb_yusterApproxFamily {k : ℕ} (hk : 2 ≤ k) {g : ℕ → ℝ}
    (hg_sqrt : Tendsto (fun n ↦ g n / Real.sqrt n) atTop atTop)
    (hg_lin : Tendsto (fun n ↦ g n / (n : ℝ)) atTop (nhds 0)) :
    Tendsto (fun n ↦ kUnionClosedProb k (yusterApproxFamily k g n)) atTop (nhds 1) := by
  set ψ := kUnionClosedThreshold k
  have hk1 : 1 ≤ k := by omega
  have hψ_pos : 0 < ψ := kUnionClosedThreshold_pos hk1
  have hψ_half : ψ < 1 / 2 := kUnionClosedThreshold_lt_half hk
  have hψ_pow : (1 - ψ) ^ k = ψ := one_sub_kUnionClosedThreshold_pow hk1
  set c : ℝ := (1 - ψ) ^ (k - 1)
  have hc_pos : 0 < c := pow_pos (by linarith) (k - 1)
  have hsqrt_atTop : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hmargin_atTop : Tendsto (fun n : ℕ ↦ (c * (g n - 1) - 1) / Real.sqrt (n : ℝ))
      atTop atTop := by
    have h1 := Filter.Tendsto.const_mul_atTop hc_pos hg_sqrt
    have h2 : Tendsto (fun n : ℕ ↦ (c + 1) / Real.sqrt (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hsqrt_atTop
    have hsub : Tendsto (fun n : ℕ ↦ c * (g n / Real.sqrt (n : ℝ)) - (c + 1) / Real.sqrt (n : ℝ))
        atTop atTop := by
      simpa [sub_eq_add_neg] using h1.atTop_add (by simpa using h2.neg)
    exact hsub.congr fun n ↦ by ring
  have hbound_zero : Tendsto (fun n : ℕ ↦
      (1 / 4 : ℝ) / ((c * (g n - 1) - 1) / Real.sqrt (n : ℝ)) ^ 2) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hmargin_atTop)
  have hs_lim := tendsto_approxThresholdSize_div_self hk1 hg_lin
  have hsub_zero : Tendsto (fun n ↦ 1 - kUnionClosedProb k (yusterApproxFamily k g n))
      atTop (nhds 0) := by
    refine squeeze_zero'
      (Filter.Eventually.of_forall fun n ↦
        sub_nonneg.mpr (kUnionClosedProb_le_one k (yusterApproxFamily k g n)))
      ?_ hbound_zero
    filter_upwards [eventually_ge_atTop 2, hs_lim.eventually (Iio_mem_nhds hψ_half),
      hmargin_atTop.eventually (eventually_gt_atTop 1)] with n hn2 hs_half hmarg
    set s := approxThresholdSize k g n
    set t := approxUpperThreshold k n
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hmarg_pos : 0 < c * (g n - 1) - 1 := by
      have := (lt_div_iff₀ hsqrt_pos).mp hmarg; linarith
    have hgm1_pos : 0 < g n - 1 := by nlinarith
    have hsn : s ≤ n := by
      have := (div_lt_iff₀ hn_pos).mp hs_half
      exact_mod_cast (by linarith : (s : ℝ) ≤ (n : ℝ))
    have ht_lt : (t : ℝ) < (1 - ψ) * (n : ℝ) + 1 := by
      rw [show t = Nat.ceil ((1 - ψ) * (n : ℝ)) from approxUpperThreshold_def k n]
      exact Nat.ceil_lt_add_one (mul_nonneg (by linarith) hn_pos.le)
    have hs_gt : ψ * (n : ℝ) + g n - 1 < (s : ℝ) := by
      rw [show s = Nat.floor (ψ * (n : ℝ) + g n) from approxThresholdSize_def k g n]
      exact Nat.sub_one_lt_floor _
    have hb_nonneg : 0 ≤ 1 - (s : ℝ) / (n : ℝ) := by
      have : (s : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hsn)
      linarith
    have hb_le : 1 - (s : ℝ) / (n : ℝ) ≤ 1 - ψ := by
      have : ψ < (s : ℝ) / (n : ℝ) := (lt_div_iff₀ hn_pos).mpr (by linarith)
      linarith
    have hpow_gap := pow_sub_pow_ge_mul_pow hk1 hb_nonneg hb_le
    have hgap_ge : c * (g n - 1) - 1 < expectedKUnionCard n s k - (t : ℝ) := by
      rw [expectedKUnionCard_eq (by omega) hsn]
      have h1 : (n : ℝ) * (1 - (1 - (s : ℝ) / (n : ℝ)) ^ k) =
          (1 - ψ) * (n : ℝ) + (n : ℝ) * ((1 - ψ) ^ k - (1 - (s : ℝ) / (n : ℝ)) ^ k) := by
        rw [hψ_pow]; ring
      have h3 : (n : ℝ) * (((1 - ψ) - (1 - (s : ℝ) / (n : ℝ))) * c) =
          ((s : ℝ) - ψ * (n : ℝ)) * c := by field_simp [hn_pos.ne']; ring
      have h4 := mul_le_mul_of_nonneg_left hpow_gap hn_pos.le
      nlinarith
    rw [yusterApproxFamily_def]
    calc 1 - kUnionClosedProb k (approxUnionClosedFamily n s t)
      _ ≤ varianceKUnionCard n s k / (expectedKUnionCard n s k - (t : ℝ)) ^ 2 :=
          one_sub_kUnionClosedProb_le_chebyshev hsn (by linarith)
      _ ≤ ((n : ℝ) / 4) / (expectedKUnionCard n s k - (t : ℝ)) ^ 2 :=
          div_le_div_of_nonneg_right (varianceKUnionCard_le hn2 hsn) (sq_nonneg _)
      _ ≤ ((n : ℝ) / 4) / (c * (g n - 1) - 1) ^ 2 := by gcongr
      _ = (1 / 4 : ℝ) / ((c * (g n - 1) - 1) / Real.sqrt (n : ℝ)) ^ 2 := by
          rw [div_pow, Real.sq_sqrt hn_pos.le]
          field_simp [hn_pos.ne', hmarg_pos.ne']
  have h1 : Tendsto (fun n ↦ (1 : ℝ) - (1 - kUnionClosedProb k (yusterApproxFamily k g n)))
      atTop (nhds (1 - 0)) := tendsto_const_nhds.sub hsub_zero
  simpa using h1

/-! ### 8. Concrete $g(n) = n^{2/3}$ Corollaries -/

/-- The perturbation $g(n) = n^{2/3}$ satisfies $g(n) / \sqrt{n} \to +\infty$. -/
theorem tendsto_rpow_two_thirds_div_sqrt_atTop :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((2 : ℝ) / 3) / Real.sqrt n) atTop atTop := by
  have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 6)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp tendsto_natCast_atTop_atTop
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hn_pos]
  norm_num

/-- The perturbation $g(n) = n^{2/3}$ satisfies $g(n) / n \to 0$. -/
theorem tendsto_rpow_two_thirds_div_self_zero :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((2 : ℝ) / 3) / (n : ℝ)) atTop (nhds 0) := by
  have hlim : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ ((1 : ℝ) / 3))⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  rw [← Real.rpow_neg hn_pos.le,
    show (n : ℝ) ^ ((2 : ℝ) / 3) / (n : ℝ) = (n : ℝ) ^ ((2 : ℝ) / 3) / (n : ℝ) ^ (1 : ℝ) by
      rw [Real.rpow_one],
    ← Real.rpow_sub hn_pos]
  norm_num

/-- Packaged sharpness theorem for Yuster's $k$-union-closed family with $g(n) = n^{2/3}$:
layer dominance $|\mathcal{F}_2| / |\mathcal{F}_1| \to 0$, uniform element frequency
convergence to $\psi_k$, and approximate $k$-union-closure probability tending to $1$. -/
theorem yusterStandardFamily_main {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun n ↦
        (#(layerGe n (approxUpperThreshold k n)) : ℝ) /
          (#(layerEq n (approxThresholdSize k (fun m ↦ (m : ℝ) ^ ((2 : ℝ) / 3)) n)) : ℝ))
        atTop (nhds 0) ∧
      (∀ ε > 0, ∀ᶠ n in atTop, ∀ i : Fin n,
        |(memberFreq (yusterApproxFamily k (fun m ↦ (m : ℝ) ^ ((2 : ℝ) / 3)) n) i : ℝ) /
            (#(yusterApproxFamily k (fun m ↦ (m : ℝ) ^ ((2 : ℝ) / 3)) n) : ℝ) -
          kUnionClosedThreshold k| < ε) ∧
      Tendsto (fun n ↦
        kUnionClosedProb k (yusterApproxFamily k (fun m ↦ (m : ℝ) ^ ((2 : ℝ) / 3)) n))
        atTop (nhds 1) :=
  ⟨tendsto_card_layerGe_div_layerEq_zero hk
      tendsto_rpow_two_thirds_div_sqrt_atTop tendsto_rpow_two_thirds_div_self_zero,
    eventually_memberFreq_yusterApproxFamily_close hk
      tendsto_rpow_two_thirds_div_sqrt_atTop tendsto_rpow_two_thirds_div_self_zero,
    tendsto_kUnionClosedProb_yusterApproxFamily hk
      tendsto_rpow_two_thirds_div_sqrt_atTop tendsto_rpow_two_thirds_div_self_zero⟩

/-- Packaged sharpness theorem for the Chase–Lovett approximate union-closed family with
$g(n) = n^{2/3}$: layer dominance $|\mathcal{F}_2| / |\mathcal{F}_1| \to 0$, uniform element
frequency convergence to $\psi$, approximate union-closure probability tending to $1$, and
$\mathrm{Var}(|A_1 \cup A_2|) / \sqrt{n} \to +\infty$. -/
theorem chaseLovettStandardFamily_main :
    Tendsto (fun n ↦
        (#(layerGe n (approxUpperThreshold 2 n)) : ℝ) /
          (#(layerEq n (approxThresholdSize 2 (fun m ↦ (m : ℝ) ^ ((2 : ℝ) / 3)) n)) : ℝ))
        atTop (nhds 0) ∧
      (∀ ε > 0, ∀ᶠ n in atTop, ∀ i : Fin n,
        |(memberFreq (chaseLovettStandardFamily n) i : ℝ) /
            (#(chaseLovettStandardFamily n) : ℝ) - gilmerThreshold| < ε) ∧
      Tendsto (fun n ↦ kUnionClosedProb 2 (chaseLovettStandardFamily n)) atTop (nhds 1) ∧
      Tendsto (fun n ↦
        varianceKUnionCard n (approxThresholdSize 2 (fun m ↦ (m : ℝ) ^ ((2 : ℝ) / 3)) n) 2 /
          Real.sqrt n) atTop atTop := by
  obtain ⟨h1, h2, h3⟩ := yusterStandardFamily_main (k := 2) (by norm_num)
  refine ⟨h1, ?_, ?_,
    tendsto_varianceKUnionCard_two_div_sqrt_atTop tendsto_rpow_two_thirds_div_self_zero⟩
  · simpa [chaseLovettStandardFamily_def, chaseLovettApproxFamily_def, kUnionClosedThreshold_two]
      using h2
  · simpa [chaseLovettStandardFamily_def, chaseLovettApproxFamily_def] using h3

end Papers.arxiv_2306_12351
