module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin O'Bryant, "Bounds for Greedy
   $B_h$-Sets", arXiv:2312.10910, https://arxiv.org/abs/2312.10910, DOI:
   https://doi.org/10.37236/12977. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_2312_10910.Defs

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Sym.Card
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Combinatorial and Forbidden-Element Bounds for $B_h$-Sets

This module formalizes all results from Section 2 of Kevin O'Bryant's *Bounds for Greedy $B_h$-Sets*
(`arXiv:2312.10910`), namely:
* Lemma: the elementary combinatorial lower bound
  $a_k \ge a_0 + \frac{1}{h} \bigl[\binom{k+h}{k} - 1\bigr]$ (and diameter form
  $\binom{k+h}{k} - 1 \le h(\mathrm{diam}(\mathcal{A}) - 1)$) for any $(k+1)$-element $B_h$-set
  $a_0 < a_1 < \dots < a_k$.
* Lemma: the explicit upper bound
  $\sum_{r=1}^{h-1} \sum_{M=1}^{h} \binom{k}{M}\binom{k-M+h-r}{h-r}
  \bigl[\binom{h}{M}-\binom{r}{M}\bigr]$ (together with its $\min(k, h)$ truncation-safe form and
  $\sum_{M=1}^{\infty}$ infinite-series form) on the number of forbidden integers $f > a_k$ for
  which $A \cup \{f\}$ fails to be a $B_h$-set, the repaired interval bound
  $f \in [a_0, h a_k - (h - 1) a_0] \subseteq [a_0, h a_k]$, its $a_0 = 0$ specialization
  $f \in [h a_0, h a_k]$, and a counterexample showing that $f < h a_0$ can occur when $a_0 > 0$.
* Lemma and Section 2 upper bounds: the specializations to
  $\gamma_k(h)$, including explicit and Landau `IsBigO` fixed-$k$ and fixed-$h$ asymptotic lower
  bounds, $\gamma_{k+1}(h) \le \gamma_k(h) + 1 + \mathrm{greedyBhForbiddenCount}(h, k)$,
  $\gamma_{k+1}(h) \le h \gamma_k(h) + 1$, explicit polynomial upper bounds in $k$ for $h = 2$ and
  $h = 3$, and explicit and `IsBigO` forms of
  $\gamma_k(h) \le \frac{1}{h!(h-1)!} k^{2h-1} + O_h(k^{2h-2})$.

## Main declarations

* `Papers.arxiv_2312_10910.isAddSidonOfOrder_combinatorial_lower_bound`,
  `Papers.arxiv_2312_10910.isAddSidonOfOrder_combinatorial_lower_bound_intDiam`,
  `Papers.arxiv_2312_10910.isAddSidonOfOrder_combinatorial_lower_bound_real`:
  `\label{lem:combinatorics lower}`.
* `Papers.arxiv_2312_10910.greedyBhForbiddenCount`,
  `Papers.arxiv_2312_10910.greedyBhForbiddenCount_eq_sum_min`,
  `Papers.arxiv_2312_10910.greedyBhForbiddenCount_eq_tsum`,
  `Papers.arxiv_2312_10910.finite_not_isAddSidonOfOrder_insert`,
  `Papers.arxiv_2312_10910.ncard_not_isAddSidonOfOrder_insert_le`,
  `Papers.arxiv_2312_10910.mem_Icc_of_not_isAddSidonOfOrder_insert`,
  `Papers.arxiv_2312_10910.mem_Icc_zero_of_not_isAddSidonOfOrder_insert`,
  `Papers.arxiv_2312_10910.greedyBhForbidden_interval_counterexample`:
  `\label{lem:greedy forbiddens}` and the counterexample to `[h * a 0, h * a k]` when `a 0 > 0`.
* `Papers.arxiv_2312_10910.greedyBhSeq_combinatorial_lower_bound`,
  `Papers.arxiv_2312_10910.greedyBhSeq_asymptotic_lower_fixed_k`,
  `Papers.arxiv_2312_10910.greedyBhSeq_asymptotic_lower_fixed_k_isBigO`,
  `Papers.arxiv_2312_10910.greedyBhSeq_asymptotic_lower_fixed_h`,
  `Papers.arxiv_2312_10910.greedyBhSeq_asymptotic_lower_fixed_h_isBigO`,
  `Papers.arxiv_2312_10910.greedyBhSeq_succ_le_add_forbiddenCount`,
  `Papers.arxiv_2312_10910.greedyBhSeq_succ_le_mul_add_one`,
  `Papers.arxiv_2312_10910.greedyBhSeq_upper_h2`,
  `Papers.arxiv_2312_10910.greedyBhSeq_upper_h3`,
  `Papers.arxiv_2312_10910.greedyBhSeq_upper_asymptotic_fixed_h`,
  `Papers.arxiv_2312_10910.greedyBhSeq_upper_asymptotic_fixed_h_isBigO`:
  `\label{lem:combinatorics}` and Section 2 upper bounds under standard Lean axioms.

## Source correspondence

* Section 2 (`main.tex` lines 156–205): `\label{lem:combinatorics lower}`
  (`main.tex` lines 156–161), `\label{lem:greedy forbiddens}` (`main.tex` lines 164–183),
  `\label{lem:combinatorics}` (`main.tex` lines 187–193), and Section 2 upper bounds
  (`main.tex` lines 195–204).

## Formalization Notes

* In `\label{lem:greedy forbiddens}` (`main.tex` line 167), the paper states that all forbidden
  integers $f > a_k$ lie in $[h a_0, h a_k]$ by assuming $a_0 = 0$ via translation invariance.
  For $a_0 > 0$ and $h \ge 2$, a forbidden $f > a_k$ lies in
  $[a_0, h a_k - (h - 1) a_0] \subseteq [a_0, h a_k]$ and can be strictly smaller than $h a_0$;
  see `Papers.arxiv_2312_10910.greedyBhForbidden_interval_counterexample`.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2312_10910

open Asymptotics

section CombinatorialLower

/-- Combinatorial lower bound for a finite $B_h$-set $a_0 < a_1 < \dots < a_k$ in `ℤ`:
`((k + h).choose k - 1 : ℤ) ≤ h * (a k - a 0)`. -/
theorem isAddSidonOfOrder_combinatorial_lower_bound {h k : ℕ} (hh : 1 ≤ h)
    {a : Fin (k + 1) → ℤ} (ha_mono : StrictMono a)
    (ha_sidon : Set.IsAddSidonOfOrder (Set.range a) h 1) :
    ((Nat.choose (k + h) k - 1 : ℕ) : ℤ) ≤
      (h : ℤ) * (a ⟨k, Nat.lt_succ_self k⟩ - a ⟨0, Nat.zero_lt_succ k⟩) := by
  classical
  let S : Finset (Sym (Fin (k + 1)) h) := Finset.univ
  let sumMap (m : Sym (Fin (k + 1)) h) : ℤ := ((m : Multiset (Fin (k + 1))).map a).sum
  have hinj : Set.InjOn sumMap (S : Set (Sym (Fin (k + 1)) h)) := by
    intro m₁ _ m₂ _ hsum
    have hm'_eq : m₁.map a = m₂.map a := by
      have hmem (s : Sym (Fin (k + 1)) h) : ∀ z ∈ s.map a, z ∈ Set.range a := fun z hz ↦ by
        rcases Sym.mem_map.mp hz with ⟨i, _, rfl⟩; exact ⟨i, rfl⟩
      have hcard := ha_sidon (sumMap m₁) {m₁.map a, m₂.map a} fun m hm ↦ by
        rcases Finset.mem_insert.mp hm with rfl | hm'
        · exact ⟨hmem m₁, by simp [sumMap]⟩
        · rw [Finset.mem_singleton.mp hm']; exact ⟨hmem m₂, by simpa [sumMap] using hsum.symm⟩
      by_contra hne; rw [Finset.card_pair hne] at hcard; omega
    ext i
    have hc := congrArg (Multiset.count (a i)) (congrArg Sym.toMultiset hm'_eq)
    simpa [Sym.coe_map, Multiset.count_map_eq_count' _ _ ha_mono.injective] using hc
  have hcard_image : (S.image sumMap).card = Nat.choose (k + h) k := by
    rw [Finset.card_image_of_injOn hinj]
    simp only [S, Finset.card_univ, Sym.card_sym_eq_multichoose, Fintype.card_fin,
      Nat.multichoose_eq]
    rw [show k + 1 + h - 1 = k + h by omega, Nat.choose_symm_add]
  let lo : ℤ := (h : ℤ) * a ⟨0, Nat.zero_lt_succ k⟩
  let hi : ℤ := (h : ℤ) * a ⟨k, Nat.lt_succ_self k⟩
  have hsub : S.image sumMap ⊆ Finset.Icc lo hi := by
    intro y hy; rcases Finset.mem_image.mp hy with ⟨m, _, rfl⟩
    have hle : ∀ z ∈ (m : Multiset (Fin (k + 1))).map a,
        a ⟨0, Nat.zero_lt_succ k⟩ ≤ z ∧ z ≤ a ⟨k, Nat.lt_succ_self k⟩ := fun z hz ↦ by
      rcases Multiset.mem_map.mp hz with ⟨i, _, rfl⟩
      exact ⟨ha_mono.monotone (Fin.zero_le i), ha_mono.monotone (Fin.le_last i)⟩
    have hc : ((m : Multiset (Fin (k + 1))).map a).card = h := by simp
    exact Finset.mem_Icc.mpr
      ⟨by simpa [lo, hc] using Multiset.card_nsmul_le_sum fun z hz ↦ (hle z hz).1,
       by simpa [hi, hc] using Multiset.sum_le_card_nsmul _ _ fun z hz ↦ (hle z hz).2⟩
  have hcard_le := Finset.card_le_card hsub
  rw [hcard_image, Int.card_Icc] at hcard_le
  have hlo_le_hi : lo ≤ hi :=
    mul_le_mul_of_nonneg_left (ha_mono.monotone (Fin.zero_le _)) (Int.natCast_nonneg h)
  have hle_z : (Nat.choose (k + h) k : ℤ) ≤ hi + 1 - lo := by
    have := Int.ofNat_le.mpr hcard_le; rwa [Int.toNat_of_nonneg (by omega)] at this
  have hsub_z : ((Nat.choose (k + h) k - 1 : ℕ) : ℤ) = (Nat.choose (k + h) k : ℤ) - 1 := by
    rw [Int.ofNat_sub (Nat.choose_pos (Nat.le_add_right k h))]; simp
  rw [hsub_z]; dsimp [lo, hi] at hle_z ⊢; linarith

/-- Diameter form of the combinatorial lower bound for any $(k + 1)$-element $B_h$-set
$A \subseteq \mathbb{Z}$: $\binom{k+h}{k} - 1 \le h (\mathrm{diam}(A) - 1)$. -/
theorem isAddSidonOfOrder_combinatorial_lower_bound_intDiam {h k : ℕ} (hh : 1 ≤ h)
    {A : Finset ℤ} (hcard : A.card = k + 1)
    (ha_sidon : Set.IsAddSidonOfOrder (A : Set ℤ) h 1) :
    ((Nat.choose (k + h) k - 1 : ℕ) : ℤ) ≤ (h : ℤ) * (intDiam A - 1) := by
  let e := A.orderEmbOfFin hcard
  have hpos : 0 < k + 1 := Nat.zero_lt_succ k
  have hne : A.Nonempty := Finset.card_pos.mp (hcard.symm ▸ hpos)
  have ha_sidon' : Set.IsAddSidonOfOrder (Set.range e) h 1 := by
    rwa [Finset.range_orderEmbOfFin]
  have hbound := isAddSidonOfOrder_combinatorial_lower_bound hh e.strictMono ha_sidon'
  have he0 : e ⟨0, hpos⟩ = A.min' hne := Finset.orderEmbOfFin_zero hcard hpos
  have hek : e ⟨k, Nat.lt_succ_self k⟩ = A.max' hne := Finset.orderEmbOfFin_last hcard hpos
  rw [he0, hek] at hbound
  rw [intDiam_of_nonempty hne]
  linarith

/-- Real-valued combinatorial lower bound:
$a_0 + \frac{1}{h} \bigl[\binom{k+h}{k} - 1\bigr] \le a_k$. -/
theorem isAddSidonOfOrder_combinatorial_lower_bound_real {h k : ℕ} (hh : 1 ≤ h)
    {a : Fin (k + 1) → ℤ} (ha_mono : StrictMono a)
    (ha_sidon : Set.IsAddSidonOfOrder (Set.range a) h 1) :
    (a ⟨0, Nat.zero_lt_succ k⟩ : ℝ) + ((Nat.choose (k + h) k - 1 : ℕ) : ℝ) / h ≤
      (a ⟨k, Nat.lt_succ_self k⟩ : ℝ) := by
  have hr : ((Nat.choose (k + h) k - 1 : ℕ) : ℝ) ≤
      (h : ℝ) * ((a ⟨k, Nat.lt_succ_self k⟩ : ℝ) - (a ⟨0, Nat.zero_lt_succ k⟩ : ℝ)) := by
    exact_mod_cast isAddSidonOfOrder_combinatorial_lower_bound hh ha_mono ha_sidon
  rw [add_comm, ← le_sub_iff_add_le, div_le_iff₀ (Nat.cast_pos.mpr hh)]
  linarith

end CombinatorialLower

section GreedyBhCombinatorialLower

/-- Combinatorial lower bound for the greedy $B_h$-sequence:
for all $k \ge 0$ and $h \ge 1$, $\frac{1}{h}\bigl[\binom{k+h}{k} - 1\bigr] \le \gamma_k(h)$. -/
theorem greedyBhSeq_combinatorial_lower_bound {k h : ℕ} (hh : 1 ≤ h) :
    (((Nat.choose (k + h) k - 1 : ℕ) : ℝ) / h) ≤ (greedyBhSeq h k : ℝ) := by
  let a : Fin (k + 1) → ℤ := fun i ↦ (greedyBhSeq h i.1 : ℤ)
  have ha_mono : StrictMono a := fun _ _ hij ↦ by
    dsimp [a]; exact_mod_cast strictMono_greedyBhSeq hh hij
  have ha_sidon : Set.IsAddSidonOfOrder (Set.range a) h 1 := by
    intro p F hF
    let toNatSym : Sym ℤ h → Sym ℕ h := Sym.map Int.toNat
    have hpos (m : Sym ℤ h) (hm : m ∈ F) : ∀ w ∈ (m : Multiset ℤ), 0 ≤ w := fun w hw ↦ by
      obtain ⟨i, hi⟩ := (hF m hm).1 w (Sym.mem_coe.mp hw); rw [← hi]; exact Int.natCast_nonneg _
    have hm_eq (m : Sym ℤ h) (hm : m ∈ F) :
        ((m : Multiset ℤ).map Int.toNat).map Nat.cast = (m : Multiset ℤ) := by
      rw [Multiset.map_map]
      exact (Multiset.map_congr rfl fun w hw ↦
        Int.toNat_of_nonneg (hpos m hm w hw)).trans (Multiset.map_id _)
    have hF' : ∀ m' ∈ F.image toNatSym,
        (∀ z ∈ m', z ∈ greedyBhSet h) ∧ (m' : Multiset ℕ).sum = p.toNat := by
      intro m' hm'; rcases Finset.mem_image.mp hm' with ⟨m, hm, rfl⟩
      refine ⟨fun z hz ↦ ?_, ?_⟩
      · rcases Sym.mem_map.mp hz with ⟨w, hw, rfl⟩
        obtain ⟨i, hi⟩ := (hF m hm).1 w hw
        rw [← hi, Int.toNat_natCast, greedyBhSet_def]; exact ⟨i.1, rfl⟩
      · have hcast_sum : ∀ s : Multiset ℕ, (s.sum : ℤ) = (s.map Nat.cast).sum := fun s ↦ by
          induction s using Multiset.induction_on <;> simp [*]
        have h1 : ((toNatSym m : Multiset ℕ).sum : ℤ) = (m : Multiset ℤ).sum := by
          rw [hcast_sum]; simp only [toNatSym, Sym.coe_map, hm_eq m hm]
        rw [← Int.toNat_natCast (toNatSym m : Multiset ℕ).sum, h1, (hF m hm).2]
    have hinj : Set.InjOn toNatSym (F : Set (Sym ℤ h)) := by
      intro m₁ hm₁ m₂ hm₂ heq
      have heq' : (m₁ : Multiset ℤ).map Int.toNat = (m₂ : Multiset ℤ).map Int.toNat := by
        simpa [toNatSym, Sym.coe_map] using congrArg Sym.toMultiset heq
      exact Sym.ext (by rw [← hm_eq m₁ hm₁, ← hm_eq m₂ hm₂, heq'])
    rw [← Finset.card_image_of_injOn hinj]
    exact isAddSidonOfOrder_greedyBhSet hh p.toNat _ hF'
  simpa [a, greedyBhSeq_zero] using
    isAddSidonOfOrder_combinatorial_lower_bound_real hh ha_mono ha_sidon

private lemma pow_div_factorial_le_choose (a b : ℕ) :
    (a : ℝ) ^ b / (b.factorial : ℝ) ≤ (Nat.choose (a + b) b : ℝ) := by
  refine le_trans ?_ (Nat.pow_le_choose (α := ℝ) b (a + b))
  gcongr; exact_mod_cast (by omega : a ≤ a + b + 1 - b)

private lemma asymptotic_lower_helper {h k : ℕ} (hh : 1 ≤ h) (M D : ℝ) (hD : 0 < D)
    (hM : M / D ≤ (Nat.choose (k + h) k : ℝ)) :
    M / (D * h) - 1 / h ≤ (greedyBhSeq h k : ℝ) := by
  have hcomb := greedyBhSeq_combinatorial_lower_bound (k := k) hh
  have hhr : (0 : ℝ) < h := Nat.cast_pos.mpr hh
  have hcomb2 : ((Nat.choose (k + h) k : ℝ) - 1) / h ≤ (greedyBhSeq h k : ℝ) := by
    rwa [← Nat.cast_one, ← Nat.cast_sub (Nat.choose_pos (Nat.le_add_right k h))]
  calc M / (D * h) - 1 / h = (M / D - 1) / h := by field_simp [hhr.ne', hD.ne']
    _ ≤ ((Nat.choose (k + h) k : ℝ) - 1) / h :=
        div_le_div_of_nonneg_right (sub_le_sub_right hM 1) hhr.le
    _ ≤ (greedyBhSeq h k : ℝ) := hcomb2

/-- Explicit fixed-$k$ asymptotic lower bound: for fixed $k \ge 1$, there exists $C \in \mathbb{R}$
such that $\frac{1}{k!} h^{k-1} - C h^{k-2} \le \gamma_k(h)$ for all $h \ge 1$ (using `zpow` on
$\mathbb{R}$ so $k = 1$ gives $h^{-1}$). -/
theorem greedyBhSeq_asymptotic_lower_fixed_k (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, ∀ h : ℕ, 1 ≤ h →
      (1 / (k.factorial : ℝ)) * (h : ℝ) ^ (k - 1) - C * (h : ℝ) ^ ((k : ℤ) - 2) ≤
        (greedyBhSeq h k : ℝ) := by
  refine ⟨1, fun h hh ↦ ?_⟩
  have hhr : (0 : ℝ) < h := Nat.cast_pos.mpr hh
  have hkf : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hM := asymptotic_lower_helper (k := k) hh ((h : ℝ) ^ k) (k.factorial : ℝ) hkf
    (by simpa [add_comm] using pow_div_factorial_le_choose h k)
  have hhpow : (h : ℝ) ^ k = (h : ℝ) * (h : ℝ) ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    rw [mul_comm]
  have hsplit : (h : ℝ) ^ k / ((k.factorial : ℝ) * h) =
      (1 / (k.factorial : ℝ)) * (h : ℝ) ^ (k - 1) := by
    rw [hhpow]; field_simp [hhr.ne', hkf.ne']
  have hge1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hinv : 1 / (h : ℝ) ≤ 1 * (h : ℝ) ^ ((k : ℤ) - 2) := by
    rw [one_mul, one_div, ← zpow_neg_one]
    exact zpow_le_zpow_right₀ hge1 (by omega : (-1 : ℤ) ≤ (k : ℤ) - 2)
  linarith

/-- Landau `IsBigO` form of the fixed-$k$ asymptotic lower bound: for fixed $k \ge 1$,
$\gamma_k(h) \ge \frac{1}{k!} h^{k-1} + O_k(h^{k-2})$ as $h \to \infty$. -/
theorem greedyBhSeq_asymptotic_lower_fixed_k_isBigO (k : ℕ) (hk : 1 ≤ k) :
    ∃ E : ℕ → ℝ, E =O[Filter.atTop] (fun h : ℕ ↦ (h : ℝ) ^ ((k : ℤ) - 2)) ∧
      ∀ h : ℕ, 1 ≤ h →
        (1 / (k.factorial : ℝ)) * (h : ℝ) ^ (k - 1) + E h ≤ (greedyBhSeq h k : ℝ) := by
  obtain ⟨C, hC⟩ := greedyBhSeq_asymptotic_lower_fixed_k k hk
  refine ⟨fun h ↦ -C * (h : ℝ) ^ ((k : ℤ) - 2),
    IsBigO.of_bound ‖C‖ (Filter.Eventually.of_forall fun h ↦ by rw [norm_mul, norm_neg]),
    fun h hh ↦ by linarith [hC h hh]⟩

/-- Explicit fixed-$h$ asymptotic lower bound: for fixed $h \ge 1$, there exists $C \in \mathbb{R}$
such that $\frac{1}{h \cdot h!} k^h - C k^{h-1} \le \gamma_k(h)$ for all $k \ge 1$. -/
theorem greedyBhSeq_asymptotic_lower_fixed_h (h : ℕ) (hh : 1 ≤ h) :
    ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k →
      (1 / ((h : ℝ) * (h.factorial : ℝ))) * (k : ℝ) ^ h - C * (k : ℝ) ^ (h - 1) ≤
        (greedyBhSeq h k : ℝ) := by
  refine ⟨1, fun k hk ↦ ?_⟩
  have hhr : (0 : ℝ) < h := Nat.cast_pos.mpr hh
  have hhf : (0 : ℝ) < h.factorial := Nat.cast_pos.mpr (Nat.factorial_pos h)
  have hM := asymptotic_lower_helper (k := k) hh ((k : ℝ) ^ h) (h.factorial : ℝ) hhf
    (by simpa [Nat.choose_symm_add] using pow_div_factorial_le_choose k h)
  have hge1_h : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hge1_k : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hinv : 1 / (h : ℝ) ≤ 1 * (k : ℝ) ^ (h - 1) := by
    rw [one_mul]; exact (div_le_one_of_le₀ hge1_h hhr.le).trans (one_le_pow₀ hge1_k)
  have hsplit : (k : ℝ) ^ h / ((h.factorial : ℝ) * h) =
      (1 / ((h : ℝ) * (h.factorial : ℝ))) * (k : ℝ) ^ h := by ring
  linarith

/-- Landau `IsBigO` form of the fixed-$h$ asymptotic lower bound: for fixed $h \ge 1$,
$\gamma_k(h) \ge \frac{1}{h \cdot h!} k^h + O_h(k^{h-1})$ as $k \to \infty$. -/
theorem greedyBhSeq_asymptotic_lower_fixed_h_isBigO (h : ℕ) (hh : 1 ≤ h) :
    ∃ E : ℕ → ℝ, E =O[Filter.atTop] (fun k : ℕ ↦ (k : ℝ) ^ (h - 1)) ∧
      ∀ k : ℕ, 1 ≤ k →
        (1 / ((h : ℝ) * (h.factorial : ℝ))) * (k : ℝ) ^ h + E k ≤ (greedyBhSeq h k : ℝ) := by
  obtain ⟨C, hC⟩ := greedyBhSeq_asymptotic_lower_fixed_h h hh
  refine ⟨fun k ↦ -C * (k : ℝ) ^ (h - 1),
    IsBigO.of_bound ‖C‖ (Filter.Eventually.of_forall fun k ↦ by rw [norm_mul, norm_neg]),
    fun k hk ↦ by linarith [hC k hk]⟩

end GreedyBhCombinatorialLower

section SharedHelpers

private lemma multiset_split_count (m : Multiset ℕ) (x : ℕ) :
    m = Multiset.replicate (m.count x) x + m.filter (· ≠ x) := by
  ext y; rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_filter]
  by_cases hy : y = x <;> simp [hy, Ne.symm]

private lemma sum_count_le_card (M : Multiset ℕ) (T : Finset ℕ) :
    ∑ z ∈ T, M.count z ≤ M.card := by
  induction M using Multiset.induction_on with
  | empty => simp
  | @cons x s ih =>
    have hite : ∑ z ∈ T, (if z = x then 1 else 0) = if x ∈ T then 1 else 0 := by
      simp
    rw [Multiset.card_cons]
    simp only [Multiset.count_cons, Finset.sum_add_distrib, hite]
    split_ifs <;> omega

private lemma multiset_sum_eq_card_mul_add_sum_count {a0 : ℕ} (S : Finset ℕ)
    (M : Multiset ℕ) (hge : ∀ z ∈ M, a0 ≤ z) (hmem : ∀ z ∈ M, z = a0 ∨ z ∈ S) :
    M.sum = M.card * a0 + ∑ z ∈ S, M.count z * (z - a0) := by
  induction M using Multiset.induction_on with
  | empty => simp
  | @cons x t ih =>
    have hx : a0 ≤ x := hge x (Multiset.mem_cons_self _ _)
    rw [Multiset.sum_cons, Multiset.card_cons, ih (fun z hz ↦ hge z (Multiset.mem_cons_of_mem hz))
      (fun z hz ↦ hmem z (Multiset.mem_cons_of_mem hz)), add_mul, one_mul]
    have hstep (z : ℕ) : (x ::ₘ t).count z * (z - a0) =
        (if z = x then z - a0 else 0) + t.count z * (z - a0) := by
      rw [Multiset.count_cons]; by_cases hxz : z = x <;> simp [hxz, add_mul, add_comm]
    have hite : ∑ z ∈ S, (if z = x then z - a0 else 0) = if x ∈ S then x - a0 else 0 :=
      Finset.sum_ite_eq' S x (· - a0)
    have hsum_cnt : ∑ z ∈ S, (x ::ₘ t).count z * (z - a0) =
        (if x ∈ S then x - a0 else 0) + ∑ z ∈ S, t.count z * (z - a0) := by
      simp_rw [hstep, Finset.sum_add_distrib, hite]
    rcases hmem x (Multiset.mem_cons_self _ _) with rfl | hxS
    · split_ifs at hsum_cnt <;> simp only [Nat.sub_self, zero_add] at hsum_cnt <;> omega
    · simp only [hxS, ↓reduceIte] at hsum_cnt; omega

private lemma exists_lt_count_of_not_isAddSidonOfOrder_insert {h k : ℕ}
    {a : Fin (k + 1) → ℕ} (ha_sidon : Set.IsAddSidonOfOrder (Set.range a) h 1)
    {f : ℕ} (hfail : ¬ Set.IsAddSidonOfOrder (insert f (Set.range a)) h 1) :
    ∃ p : ℕ, ∃ F : Finset (Sym ℕ h),
      (∀ m ∈ F, (∀ x ∈ m, x ∈ insert f (Set.range a)) ∧ (m : Multiset ℕ).sum = p) ∧
      ∃ mA ∈ F, ∃ mB ∈ F, (mA : Multiset ℕ).count f < (mB : Multiset ℕ).count f := by
  classical
  rw [Set.isAddSidonOfOrder_iff] at hfail; push Not at hfail
  obtain ⟨p, F, hFp, hFcard⟩ := hfail
  obtain ⟨m₁, hm₁, m₂, hm₂, hmne⟩ := Finset.one_lt_card.mp hFcard
  have hc_ne : (m₁ : Multiset ℕ).count f ≠ (m₂ : Multiset ℕ).count f := by
    intro hcnt
    let c := (m₁ : Multiset ℕ).count f
    let a0 := a ⟨0, Nat.zero_lt_succ k⟩
    let r (m : Sym ℕ h) := (m : Multiset ℕ).filter (· ≠ f)
    have hr_card (m : Sym ℕ h) (hc : (m : Multiset ℕ).count f = c) : (r m).card = h - c := by
      have hm_c : (m : Multiset ℕ).card = h := m.2
      have h1 := congrArg Multiset.card (multiset_split_count (m : Multiset ℕ) f)
      rw [Multiset.card_add, Multiset.card_replicate, hm_c, hc] at h1
      change h = c + (r m).card at h1; omega
    have hc_le : c ≤ h := by simpa [c, m₁.2] using Multiset.count_le_card f (m₁ : Multiset ℕ)
    let m' (m : Sym ℕ h) (hc : (m : Multiset ℕ).count f = c) : Sym ℕ h :=
      ⟨Multiset.replicate c a0 + r m, by
        rw [Multiset.card_add, Multiset.card_replicate, hr_card m hc]; omega⟩
    have hm'_mem (m : Sym ℕ h) (hm : m ∈ F) :
        ∀ z ∈ Multiset.replicate c a0 + r m, z ∈ Set.range a := by
      intro z hz; rcases Multiset.mem_add.mp hz with hrep | hfilt
      · obtain ⟨_, rfl⟩ := Multiset.mem_replicate.mp hrep; exact ⟨⟨0, Nat.zero_lt_succ k⟩, rfl⟩
      · rw [Multiset.mem_filter] at hfilt
        exact ((hFp m hm).1 z (Sym.mem_coe.mp hfilt.1)).resolve_left hfilt.2
    have hs (m : Sym ℕ h) (hc : (m : Multiset ℕ).count f = c) :
        (m : Multiset ℕ).sum = c * f + (r m).sum := by
      conv_lhs => rw [multiset_split_count (m : Multiset ℕ) f]
      rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, hc]
    have hsum'_eq : (m' m₁ rfl : Multiset ℕ).sum = (m' m₂ hcnt.symm : Multiset ℕ).sum := by
      have h1 := (hFp m₁ hm₁).2.trans (hFp m₂ hm₂).2.symm
      rw [hs m₁ rfl, hs m₂ hcnt.symm] at h1
      change (Multiset.replicate c a0 + r m₁).sum = (Multiset.replicate c a0 + r m₂).sum
      simp only [Multiset.sum_add]; omega
    have hm'_ne : m' m₁ rfl ≠ m' m₂ hcnt.symm := by
      intro heq
      have hmult : r m₁ = r m₂ := by
        simpa [m'] using congrArg Sym.toMultiset heq
      apply hmne; ext y; by_cases hy : y = f
      · subst hy; exact hcnt
      · simpa [r, hy] using congrArg (Multiset.count y) hmult
    have hcard := ha_sidon (m' m₁ rfl : Multiset ℕ).sum {m' m₁ rfl, m' m₂ hcnt.symm} fun m hm ↦ by
      rcases Finset.mem_insert.mp hm with rfl | hm'
      · exact ⟨fun z hz ↦ hm'_mem m₁ hm₁ z (Sym.mem_coe.mp hz), rfl⟩
      · rw [Finset.mem_singleton.mp hm']
        exact ⟨fun z hz ↦ hm'_mem m₂ hm₂ z (Sym.mem_coe.mp hz), hsum'_eq.symm⟩
    rw [Finset.card_pair hm'_ne] at hcard; omega
  rcases lt_or_gt_of_ne hc_ne with hlt | hlt
  · exact ⟨p, F, hFp, m₁, hm₁, m₂, hm₂, hlt⟩
  · exact ⟨p, F, hFp, m₂, hm₂, m₁, hm₁, hlt⟩

private lemma exists_forbidden_tuple_of_insert {h k : ℕ}
    {a : Fin (k + 1) → ℕ} (ha_mono : StrictMono a)
    (ha_sidon : Set.IsAddSidonOfOrder (Set.range a) h 1)
    {f : ℕ} (hf_gt : a ⟨k, Nat.lt_succ_self k⟩ < f)
    (hfail : ¬ Set.IsAddSidonOfOrder (insert f (Set.range a)) h 1) :
    ∃ r : ℕ, ∃ m n : Fin k → ℕ,
      1 ≤ r ∧ r < ∑ i, m i ∧ ∑ i, m i ≤ h ∧ ∑ i, n i ≤ h - r ∧
        (∀ i, m i = 0 ∨ n i = 0) ∧
        r * (f - a ⟨0, Nat.zero_lt_succ k⟩) +
          ∑ i : Fin k, n i * (a ⟨i.1 + 1, by omega⟩ - a ⟨0, Nat.zero_lt_succ k⟩) =
          ∑ i : Fin k, m i * (a ⟨i.1 + 1, by omega⟩ - a ⟨0, Nat.zero_lt_succ k⟩) := by
  classical
  obtain ⟨p, F, hFp, mA, hmA, mB, hmB, hcnt_lt⟩ :=
    exists_lt_count_of_not_isAddSidonOfOrder_insert ha_sidon hfail
  let a0 := a ⟨0, Nat.zero_lt_succ k⟩
  let ai : Fin k → ℕ := fun i ↦ a ⟨i.1 + 1, by omega⟩
  let cA := (mA : Multiset ℕ).count f
  let cB := (mB : Multiset ℕ).count f
  let r := cB - cA
  have hr1 : 1 ≤ r := by omega
  let m : Fin k → ℕ := fun i ↦ (mA : Multiset ℕ).count (ai i) - (mB : Multiset ℕ).count (ai i)
  let n : Fin k → ℕ := fun i ↦ (mB : Multiset ℕ).count (ai i) - (mA : Multiset ℕ).count (ai i)
  let Spos : Finset ℕ := (Finset.univ : Finset (Fin k)).image ai
  let S : Finset ℕ := insert f Spos
  have hf_not_Spos : f ∉ Spos := fun hf' ↦ by
    rcases Finset.mem_image.mp hf' with ⟨i, _, hi⟩
    have : ai i ≤ a ⟨k, Nat.lt_succ_self k⟩ := ha_mono.monotone (Fin.mk_le_mk.mpr (by omega))
    omega
  have hinj_a : Function.Injective ai := fun i j hij ↦ by
    ext; have := ha_mono.injective hij; simp only [Fin.mk.injEq] at this; omega
  have hsum_rel (M₀ : Sym ℕ h) (hM₀ : M₀ ∈ F) :
      (M₀ : Multiset ℕ).sum = h * a0 +
        ((M₀ : Multiset ℕ).count f * (f - a0) +
          ∑ i : Fin k, (M₀ : Multiset ℕ).count (ai i) * (ai i - a0)) := by
    have hge : ∀ z ∈ (M₀ : Multiset ℕ), a0 ≤ z := fun z hz ↦ by
      rcases (hFp M₀ hM₀).1 z (Sym.mem_coe.mp hz) with rfl | ⟨j, rfl⟩
      · exact le_of_lt (lt_of_le_of_lt (ha_mono.monotone (Fin.zero_le _)) hf_gt)
      · exact ha_mono.monotone (Fin.zero_le j)
    have hmem : ∀ z ∈ (M₀ : Multiset ℕ), z = a0 ∨ z ∈ S := fun z hz ↦ by
      rcases (hFp M₀ hM₀).1 z (Sym.mem_coe.mp hz) with rfl | ⟨j, rfl⟩
      · exact Or.inr (Finset.mem_insert_self _ _)
      · rcases eq_or_lt_of_le (Nat.zero_le j.1) with hj0 | hjpos
        · exact Or.inl (congrArg a (Fin.ext hj0.symm))
        · exact Or.inr (Finset.mem_insert_of_mem (Finset.mem_image.mpr
            ⟨⟨j.1 - 1, by omega⟩, Finset.mem_univ _,
              congrArg a (Fin.ext (by simp [Nat.sub_add_cancel hjpos]))⟩))
    have hM0c : (M₀ : Multiset ℕ).card = h := M₀.2
    have hms := multiset_sum_eq_card_mul_add_sum_count S (M₀ : Multiset ℕ) hge hmem
    rw [hM0c, Finset.sum_insert hf_not_Spos, Finset.sum_image (fun i _ j _ h ↦ hinj_a h)] at hms
    exact hms
  have heq_cancel : r * (f - a0) + ∑ i : Fin k, n i * (ai i - a0) =
      ∑ i : Fin k, m i * (ai i - a0) := by
    have hsumA := hsum_rel mA hmA
    have hsumB := hsum_rel mB hmB
    have heqAB := (hFp mA hmA).2.trans (hFp mB hmB).2.symm
    have hsub_eq : (mA : Multiset ℕ).count f * (f - a0) + r * (f - a0) =
        (mB : Multiset ℕ).count f * (f - a0) := by
      rw [← add_mul, show (mA : Multiset ℕ).count f + r = (mB : Multiset ℕ).count f by
        dsimp [r, cA, cB]; omega]
    have hs : ∑ i : Fin k, (mA : Multiset ℕ).count (ai i) * (ai i - a0) +
          ∑ i : Fin k, n i * (ai i - a0) =
        ∑ i : Fin k, (mB : Multiset ℕ).count (ai i) * (ai i - a0) +
          ∑ i : Fin k, m i * (ai i - a0) := by
      simp only [← Finset.sum_add_distrib, ← add_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by dsimp [m, n]; congr 1; omega
    linarith
  have hm_sum_le : ∑ i : Fin k, m i ≤ h := by
    calc ∑ i : Fin k, m i ≤ ∑ i : Fin k, (mA : Multiset ℕ).count (ai i) :=
          Finset.sum_le_sum fun i _ ↦ by dsimp [m]; omega
      _ = ∑ z ∈ Spos, (mA : Multiset ℕ).count z :=
          (Finset.sum_image (f := fun z ↦ (mA : Multiset ℕ).count z)
            (fun i _ j _ h ↦ hinj_a h)).symm
      _ ≤ (mA : Multiset ℕ).card := sum_count_le_card _ _
      _ = h := mA.2
  have hn_sum_le : ∑ i : Fin k, n i ≤ h - r := by
    have hsumS := (sum_count_le_card (mB : Multiset ℕ) S).trans_eq mB.2
    rw [Finset.sum_insert hf_not_Spos,
      Finset.sum_image (f := fun z ↦ (mB : Multiset ℕ).count z) (fun i _ j _ h ↦ hinj_a h)] at hsumS
    have hle := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ (by dsimp [n]; omega :
      n i ≤ (mB : Multiset ℕ).count (ai i))
    change cB + ∑ i : Fin k, (mB : Multiset ℕ).count (ai i) ≤ h at hsumS; omega
  have hr_lt_sum : r < ∑ i : Fin k, m i := by
    let ak0 := a ⟨k, Nat.lt_succ_self k⟩ - a0
    have ha0_le_ak : a ⟨0, Nat.zero_lt_succ k⟩ ≤ a ⟨k, Nat.lt_succ_self k⟩ :=
      ha_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le k))
    have hdi (i : Fin k) : ai i - a0 ≤ ak0 :=
      Nat.sub_le_sub_right (ha_mono.monotone (Fin.mk_le_mk.mpr (by omega : i.1 + 1 ≤ k))) _
    have hbound : r * (f - a0) ≤ (∑ i : Fin k, m i) * ak0 := by
      calc r * (f - a0) ≤ r * (f - a0) + ∑ i : Fin k, n i * (ai i - a0) := Nat.le_add_right _ _
        _ = ∑ i : Fin k, m i * (ai i - a0) := heq_cancel
        _ ≤ ∑ i : Fin k, m i * ak0 := Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left _ (hdi i)
        _ = (∑ i : Fin k, m i) * ak0 := (Finset.sum_mul _ _ _).symm
    have hlt_diff : ak0 < f - a0 := Nat.sub_lt_sub_right ha0_le_ak hf_gt
    by_contra hnot_lt
    have h1 := Nat.mul_le_mul_right ak0 (not_lt.mp hnot_lt)
    have h2 := Nat.mul_lt_mul_of_pos_left hlt_diff hr1
    omega
  exact ⟨r, m, n, hr1, hr_lt_sum, hm_sum_le, hn_sum_le, fun i ↦ by dsimp [m, n]; omega, heq_cancel⟩


private lemma choose_vandermonde_split (a b : ℕ) :
    ∑ N ∈ Finset.range (a + 1), Nat.choose a N * Nat.choose b N = Nat.choose (a + b) b := by
  rw [← (Nat.add_choose_eq a b b).symm, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  trans ∑ N ∈ Finset.range (min a b + 1), Nat.choose a N * Nat.choose b N
  · symm; refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (min_le_left a b)))
      fun N hN1 hN2 ↦ ?_
    rw [Finset.mem_range] at hN1 hN2
    rcases lt_or_ge a N with haN | haN
    · rw [Nat.choose_eq_zero_of_lt haN, zero_mul]
    · rw [Nat.choose_eq_zero_of_lt (by omega : b < N), mul_zero]
  · trans ∑ N ∈ Finset.range (min a b + 1), Nat.choose a N * Nat.choose b (b - N)
    · refine Finset.sum_congr rfl fun N hN ↦ ?_
      rw [Nat.choose_symm (by rw [Finset.mem_range] at hN; omega)]
    · refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (min_le_right a b)))
        fun N hN1 hN2 ↦ ?_
      rw [Finset.mem_range] at hN1 hN2; rw [Nat.choose_eq_zero_of_lt (by omega : a < N), zero_mul]

private lemma sum_range_choose_right (n c : ℕ) :
    ∑ s ∈ Finset.range n, Nat.choose s c = Nat.choose n (c + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, add_comm]

private def boundedTupleFinset (k B : ℕ) : Finset (Fin k → ℕ) :=
  Fintype.piFinset fun _ : Fin k ↦ Finset.range (B + 1)

private lemma mem_boundedTupleFinset_iff {k B : ℕ} {g : Fin k → ℕ} :
    g ∈ boundedTupleFinset k B ↔ ∀ i, g i ≤ B := by
  simp [boundedTupleFinset, Fintype.mem_piFinset]

private lemma le_of_sum_le {k B : ℕ} {g : Fin k → ℕ} (h : ∑ i, g i ≤ B) (i : Fin k) : g i ≤ B :=
  (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans h

private def suppFin {k : ℕ} (g : Fin k → ℕ) : Finset (Fin k) :=
  Finset.univ.filter fun i ↦ g i ≠ 0

private lemma mem_suppFin_iff {k : ℕ} {g : Fin k → ℕ} {i : Fin k} :
    i ∈ suppFin g ↔ g i ≠ 0 := by
  simp [suppFin]

private def posTuplesLe (k B : ℕ) : Finset (Fin k → ℕ) :=
  (boundedTupleFinset k B).filter fun g ↦ (∀ i, 1 ≤ g i) ∧ ∑ i, g i ≤ B

private lemma mem_posTuplesLe_iff {k B : ℕ} {g : Fin k → ℕ} :
    g ∈ posTuplesLe k B ↔ (∀ i, 1 ≤ g i) ∧ ∑ i, g i ≤ B := by
  simp only [posTuplesLe, Finset.mem_filter, mem_boundedTupleFinset_iff, and_iff_right_iff_imp]
  exact fun ⟨_, hs⟩ ↦ le_of_sum_le hs

private lemma card_pos_tuples_sum_le (k B : ℕ) : (posTuplesLe k B).card = Nat.choose B k := by
  classical
  induction k generalizing B with
  | zero =>
    have h1 : posTuplesLe 0 B = boundedTupleFinset 0 B := by
      ext g; simp [posTuplesLe, mem_boundedTupleFinset_iff]
    rw [h1, boundedTupleFinset, Fintype.card_piFinset]; simp
  | succ k ih =>
    rcases Nat.eq_zero_or_pos B with rfl | hB
    · have h0 : posTuplesLe (k + 1) 0 = ∅ := Finset.filter_eq_empty_iff.mpr fun g _ ⟨hp, hs⟩ ↦ by
        have := le_of_sum_le hs 0; have := hp 0; omega
      simp [h0]
    · have hbi : posTuplesLe (k + 1) B = (Finset.range B).biUnion fun s ↦
          (posTuplesLe k (B - (s + 1))).image (@Fin.cons k (fun _ ↦ ℕ) (s + 1)) := by
        ext g; simp only [mem_posTuplesLe_iff, Finset.mem_biUnion, Finset.mem_range,
          Finset.mem_image]
        constructor
        · rintro ⟨hp, hs⟩
          have hg0 := hp 0; have h0B := le_of_sum_le hs 0
          rw [Fin.sum_univ_succ g] at hs
          refine ⟨g 0 - 1, by omega, Fin.tail g, ⟨fun i ↦ hp i.succ, by
            change g 0 + ∑ i, Fin.tail g i ≤ B at hs; omega⟩,
            by ext i; exact Fin.cases (Nat.sub_add_cancel hg0) (fun _ ↦ rfl) i⟩
        · rintro ⟨s, hs, g', ⟨hp', hs'⟩, rfl⟩
          refine ⟨fun i ↦ Fin.cases (Nat.succ_pos s) hp' i, ?_⟩
          rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
          have : s + 1 ≤ B := hs; omega
      rw [hbi, Finset.card_biUnion]
      · have hsum_term : ∑ s ∈ Finset.range B,
            ((posTuplesLe k (B - (s + 1))).image (@Fin.cons k (fun _ ↦ ℕ) (s + 1))).card =
            ∑ s ∈ Finset.range B, Nat.choose (B - (s + 1)) k :=
          Finset.sum_congr rfl fun s _ ↦ by
            rw [Finset.card_image_of_injective _ fun g₁ g₂ h ↦
              funext fun i ↦ by simpa using congrFun h i.succ]; exact ih _
        rw [hsum_term, show ∑ s ∈ Finset.range B, Nat.choose (B - (s + 1)) k =
            ∑ m ∈ Finset.range B, Nat.choose m k from
          Finset.sum_bij (fun s _ ↦ B - (s + 1))
            (fun s hs ↦ Finset.mem_range.mpr (by rw [Finset.mem_range] at hs; omega))
            (fun s₁ hs₁ s₂ hs₂ heq ↦ by rw [Finset.mem_range] at hs₁ hs₂; omega)
            (fun m hm ↦ ⟨B - 1 - m, Finset.mem_range.mpr
              (by rw [Finset.mem_range] at hm; omega),
              by rw [Finset.mem_range] at hm; omega⟩)
            fun _ _ ↦ rfl]
        exact sum_range_choose_right B k
      · intro s₁ _ s₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
        intro g hg₁ hg₂; rw [Finset.mem_image] at hg₁ hg₂
        rcases hg₁ with ⟨g₁, _, rfl⟩; rcases hg₂ with ⟨g₂, _, hcons⟩
        have h0 := congrArg (fun f : Fin (k + 1) → ℕ ↦ f 0) hcons; simp at h0; omega

private lemma card_tuples_exact_supp_sum_le (k B : ℕ) (S : Finset (Fin k)) :
    ((boundedTupleFinset k B).filter (fun g ↦ suppFin g = S ∧ ∑ i, g i ≤ B)).card =
      Nat.choose B S.card := by
  classical
  let e := S.equivFin
  have hsum_eq (g : Fin k → ℕ) (hg : suppFin g = S) :
      ∑ j : Fin S.card, g (e.symm j).1 = ∑ i : Fin k, g i :=
    calc ∑ j : Fin S.card, g (e.symm j).1
        = ∑ x : S, g x.1 := Fintype.sum_equiv e.symm _ (fun x : S ↦ g x.1) fun _ ↦ rfl
      _ = ∑ x ∈ S, g x := Finset.sum_coe_sort S g
      _ = ∑ i : Fin k, g i := Finset.sum_subset (Finset.subset_univ S) fun i _ hiS ↦
          by_contra fun h ↦ hiS (hg ▸ mem_suppFin_iff.mpr h)
  rw [← card_pos_tuples_sum_le S.card B]
  refine Finset.card_bij (fun g _ j ↦ g (e.symm j).1)
    (fun g hg ↦ by
      rw [Finset.mem_filter] at hg; rw [mem_posTuplesLe_iff]
      refine ⟨fun j ↦ Nat.pos_of_ne_zero (mem_suppFin_iff.mp (hg.2.1 ▸ (e.symm j).2)), ?_⟩
      rw [hsum_eq g hg.2.1]; exact hg.2.2)
    (fun g₁ hg₁ g₂ hg₂ heq ↦ by
      rw [Finset.mem_filter] at hg₁ hg₂; ext i
      by_cases hi : i ∈ S
      · simpa using congrFun heq (e ⟨i, hi⟩)
      · have h1 : g₁ i = 0 := by_contra fun h ↦ hi (hg₁.2.1 ▸ mem_suppFin_iff.mpr h)
        have h2 : g₂ i = 0 := by_contra fun h ↦ hi (hg₂.2.1 ▸ mem_suppFin_iff.mpr h)
        exact h1.trans h2.symm)
    fun u hu ↦ by
      rw [mem_posTuplesLe_iff] at hu
      let g : Fin k → ℕ := fun i ↦ if hi : i ∈ S then u (e ⟨i, hi⟩) else 0
      have hsupp : suppFin g = S := by
        ext i; rw [mem_suppFin_iff]; by_cases hi : i ∈ S
        · have := hu.1 (e ⟨i, hi⟩); simp [g, hi]; omega
        · simp [g, hi]
      refine ⟨g, Finset.mem_filter.mpr ⟨mem_boundedTupleFinset_iff.mpr fun i ↦ ?_, hsupp, ?_⟩,
        by ext j; simp [g]⟩
      · by_cases hi : i ∈ S
        · simp only [g, hi, ↓reduceDIte]; exact le_of_sum_le hu.2 _
        · simp [g, hi]
      · rw [← hsum_eq g hsupp]; simpa [g] using hu.2

private lemma card_tuples_subset_sum_le (k B : ℕ) (Z : Finset (Fin k)) :
    ((boundedTupleFinset k B).filter (fun n ↦ suppFin n ⊆ Z ∧ ∑ i, n i ≤ B)).card =
      Nat.choose (Z.card + B) B := by
  classical
  have hpart : (boundedTupleFinset k B).filter (fun n ↦ suppFin n ⊆ Z ∧ ∑ i, n i ≤ B) =
      Z.powerset.biUnion fun Sn ↦
        (boundedTupleFinset k B).filter (fun n ↦ suppFin n = Sn ∧ ∑ i, n i ≤ B) := by
    ext n; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_powerset,
      mem_boundedTupleFinset_iff]
    exact ⟨fun ⟨hb, hsub, hsum⟩ ↦ ⟨suppFin n, hsub, hb, rfl, hsum⟩,
      fun ⟨_, hSnZ, hb, rfl, hsum⟩ ↦ ⟨hb, hSnZ, hsum⟩⟩
  rw [hpart, Finset.card_biUnion]
  · simp_rw [card_tuples_exact_supp_sum_le k B]
    have hp : Z.powerset = (Finset.range (Z.card + 1)).biUnion Z.powersetCard := by
      ext S; simp only [Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range,
        Finset.mem_powersetCard]
      exact ⟨fun h ↦ ⟨S.card, Nat.lt_succ_of_le (Finset.card_le_card h), h, rfl⟩,
        fun ⟨_, _, h, _⟩ ↦ h⟩
    rw [hp, Finset.sum_biUnion]
    · simp_rw [show ∀ N, ∑ S ∈ Z.powersetCard N, Nat.choose B S.card =
          Nat.choose Z.card N * Nat.choose B N from fun N ↦ by
        rw [Finset.sum_congr rfl (fun S hS ↦ by rw [(Finset.mem_powersetCard.mp hS).2]),
          Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]]
      exact choose_vandermonde_split Z.card B
    · intro N₁ _ N₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
      intro S h₁ h₂; exact hne ((Finset.mem_powersetCard.mp h₁).2.symm.trans
        (Finset.mem_powersetCard.mp h₂).2)
  · intro S₁ _ S₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
    intro n h₁ h₂; rw [Finset.mem_filter] at h₁ h₂; exact hne (h₁.2.1.symm.trans h₂.2.1)

private lemma card_tuples_sum_le_support_card (k h b M : ℕ) (hb : b ≤ h) :
    ((boundedTupleFinset k h).filter (fun m ↦ ∑ i, m i ≤ b ∧ (suppFin m).card = M)).card =
      Nat.choose k M * Nat.choose b M := by
  classical
  have hpart : (boundedTupleFinset k h).filter (fun m ↦ ∑ i, m i ≤ b ∧ (suppFin m).card = M) =
      ((Finset.univ : Finset (Fin k)).powersetCard M).biUnion fun Sm ↦
        (boundedTupleFinset k b).filter (fun m ↦ suppFin m = Sm ∧ ∑ i, m i ≤ b) := by
    ext m; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_powersetCard,
      Finset.subset_univ, mem_boundedTupleFinset_iff]
    exact ⟨fun ⟨_, hm_le, hc⟩ ↦ ⟨suppFin m, ⟨trivial, hc⟩, le_of_sum_le hm_le, rfl, hm_le⟩,
      fun ⟨_, ⟨_, hSc⟩, hmb, hsupp, hm_le⟩ ↦ ⟨fun i ↦ (hmb i).trans hb, hm_le, hsupp ▸ hSc⟩⟩
  rw [hpart, Finset.card_biUnion]
  · simp_rw [card_tuples_exact_supp_sum_le k b]
    rw [Finset.sum_congr rfl fun Sm hSm ↦ by rw [(Finset.mem_powersetCard.mp hSm).2]]
    simp [Finset.card_powersetCard]
  · intro S₁ _ S₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
    intro m h₁ h₂; rw [Finset.mem_filter] at h₁ h₂; exact hne (h₁.2.1.symm.trans h₂.2.1)

private lemma card_tuples_support_card_range (k h lo M : ℕ) (hlo : lo ≤ h) :
    ((boundedTupleFinset k h).filter
      (fun m ↦ lo < ∑ i, m i ∧ ∑ i, m i ≤ h ∧ (suppFin m).card = M)).card =
      Nat.choose k M * (Nat.choose h M - Nat.choose lo M) := by
  let A := (boundedTupleFinset k h).filter fun m ↦ ∑ i, m i ≤ h ∧ (suppFin m).card = M
  let B := (boundedTupleFinset k h).filter fun m ↦ ∑ i, m i ≤ lo ∧ (suppFin m).card = M
  have hsub : B ⊆ A := fun m hm ↦ by
    rw [Finset.mem_filter] at hm ⊢; exact ⟨hm.1, hm.2.1.trans hlo, hm.2.2⟩
  have hsdiff : A \ B = (boundedTupleFinset k h).filter
      (fun m ↦ lo < ∑ i, m i ∧ ∑ i, m i ≤ h ∧ (suppFin m).card = M) := by
    ext m; simp only [A, B, Finset.mem_sdiff, Finset.mem_filter]
    exact ⟨fun ⟨⟨hb, hm_le, hc⟩, hnot⟩ ↦ ⟨hb, lt_of_not_ge fun hle ↦ hnot ⟨hb, hle, hc⟩, hm_le, hc⟩,
      fun ⟨hb, hlt, hm_le, hc⟩ ↦ ⟨⟨hb, hm_le, hc⟩, fun ⟨_, hle, _⟩ ↦ by omega⟩⟩
  rw [← hsdiff, Finset.card_sdiff_of_subset hsub, card_tuples_sum_le_support_card k h h M le_rfl,
    card_tuples_sum_le_support_card k h lo M hlo, Nat.mul_sub]

private noncomputable def disjointPairFinset (k h r lo : ℕ) :
    Finset ((Fin k → ℕ) × (Fin k → ℕ)) :=
  ((boundedTupleFinset k h).filter (fun m ↦ lo < ∑ i, m i ∧ ∑ i, m i ≤ h)).biUnion fun m ↦
    ((boundedTupleFinset k h).filter
      (fun n ↦ (∀ i, m i = 0 ∨ n i = 0) ∧ ∑ i, n i ≤ h - r)).image (m, ·)

private lemma mem_disjointPairFinset_iff {k h r lo : ℕ} {mn : (Fin k → ℕ) × (Fin k → ℕ)} :
    mn ∈ disjointPairFinset k h r lo ↔
      lo < ∑ i, mn.1 i ∧ ∑ i, mn.1 i ≤ h ∧
        (∀ i, mn.1 i = 0 ∨ mn.2 i = 0) ∧ ∑ i, mn.2 i ≤ h - r := by
  classical
  simp only [disjointPairFinset, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image,
    mem_boundedTupleFinset_iff]
  constructor
  · rintro ⟨m, ⟨_, hlo, hm⟩, n, ⟨_, hd, hn⟩, rfl⟩; exact ⟨hlo, hm, hd, hn⟩
  · rintro ⟨hlo, hm, hd, hn⟩
    exact ⟨mn.1, ⟨le_of_sum_le hm, hlo, hm⟩,
      mn.2, ⟨le_of_sum_le (hn.trans (Nat.sub_le h r)), hd, hn⟩, rfl⟩

private lemma card_disjointPairFinset (k h r lo : ℕ) (hlo : lo ≤ h) :
    (disjointPairFinset k h r lo).card =
      ∑ M ∈ Finset.Icc 1 h,
        Nat.choose k M * Nat.choose (k - M + (h - r)) (h - r) *
          (Nat.choose h M - Nat.choose lo M) := by
  classical
  let Fm := (boundedTupleFinset k h).filter (fun m ↦ lo < ∑ i, m i ∧ ∑ i, m i ≤ h)
  change (Fm.biUnion fun m ↦ ((boundedTupleFinset k h).filter
    (fun n ↦ (∀ i, m i = 0 ∨ n i = 0) ∧ ∑ i, n i ≤ h - r)).image (m, ·)).card = _
  rw [Finset.card_biUnion]
  · have hsum_m : ∑ m ∈ Fm, (((boundedTupleFinset k h).filter
        (fun n ↦ (∀ i, m i = 0 ∨ n i = 0) ∧ ∑ i, n i ≤ h - r)).image (m, ·)).card =
        ∑ m ∈ Fm, Nat.choose (k - (suppFin m).card + (h - r)) (h - r) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2]
      let Z := (Finset.univ : Finset (Fin k)) \ suppFin m
      have hZ_card : Z.card = k - (suppFin m).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      have hFn_eq : (boundedTupleFinset k h).filter
          (fun n ↦ (∀ i, m i = 0 ∨ n i = 0) ∧ ∑ i, n i ≤ h - r) =
          (boundedTupleFinset k (h - r)).filter (fun n ↦ suppFin n ⊆ Z ∧ ∑ i, n i ≤ h - r) := by
        ext n; simp only [Finset.mem_filter, mem_boundedTupleFinset_iff, Finset.subset_iff,
          Finset.mem_sdiff, Finset.mem_univ, true_and, mem_suppFin_iff, ne_eq, not_not, Z]
        exact ⟨fun ⟨_, hd, hs⟩ ↦ ⟨le_of_sum_le hs, fun _ hni ↦ (hd _).resolve_right hni, hs⟩,
          fun ⟨hb, hsub, hs⟩ ↦ ⟨fun i ↦ (hb i).trans (Nat.sub_le h r),
            fun i ↦ if hni : n i = 0 then Or.inr hni else Or.inl (hsub hni), hs⟩⟩
      rw [hFn_eq, card_tuples_subset_sum_le k (h - r) Z, hZ_card]
    have hFm_part : Fm = (Finset.Icc 1 h).biUnion fun M ↦
        (boundedTupleFinset k h).filter (fun m ↦ lo < ∑ i, m i ∧ ∑ i, m i ≤ h ∧
          (suppFin m).card = M) := by
      ext m; simp only [Fm, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc,
        mem_boundedTupleFinset_iff]
      refine ⟨fun ⟨hb, hlo_lt, hm_le⟩ ↦ ?_, fun ⟨_, _, hb, hlo_lt, hm_le, _⟩ ↦ ⟨hb, hlo_lt, hm_le⟩⟩
      have hpos : 1 ≤ (suppFin m).card := Finset.card_pos.mpr (by
        by_contra hne; rw [Finset.not_nonempty_iff_eq_empty] at hne
        have : ∑ i, m i = 0 := Finset.sum_eq_zero fun i _ ↦
          by_contra fun h0 ↦ absurd (hne ▸ mem_suppFin_iff.mpr h0) (Finset.notMem_empty _)
        omega)
      have hle : (suppFin m).card ≤ h := hm_le.trans' <|
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun _ _ _ ↦ Nat.zero_le _).trans'
        (by simpa using Finset.sum_le_sum fun i hi ↦ show 1 ≤ m i from
          Nat.pos_of_ne_zero (mem_suppFin_iff.mp hi))
      exact ⟨(suppFin m).card, ⟨hpos, hle⟩, hb, hlo_lt, hm_le, rfl⟩
    rw [hsum_m, hFm_part, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun M _ ↦ ?_
      rw [Finset.sum_congr rfl (fun m hm ↦ by rw [(Finset.mem_filter.mp hm).2.2.2]),
        Finset.sum_const, smul_eq_mul, card_tuples_support_card_range k h lo M hlo]
      ring
    · intro M₁ _ M₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
      intro m h₁ h₂; rw [Finset.mem_filter] at h₁ h₂; exact hne (h₁.2.2.2.symm.trans h₂.2.2.2)
  · intro m₁ _ m₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
    intro p hp₁ hp₂; rw [Finset.mem_image] at hp₁ hp₂
    rcases hp₁ with ⟨n₁, _, rfl⟩; rcases hp₂ with ⟨n₂, _, heq⟩
    exact hne (congrArg Prod.fst heq).symm

private noncomputable def forbiddenTupleFinset (k h : ℕ) (lo : ℕ → ℕ) (R : Finset ℕ) :
    Finset (ℕ × (Fin k → ℕ) × (Fin k → ℕ)) :=
  R.biUnion fun r ↦ (disjointPairFinset k h r (lo r)).image (r, ·)

private lemma mem_forbiddenTupleFinset_iff {k h : ℕ} {lo : ℕ → ℕ} {R : Finset ℕ}
    {t : ℕ × (Fin k → ℕ) × (Fin k → ℕ)} :
    t ∈ forbiddenTupleFinset k h lo R ↔
      t.1 ∈ R ∧ lo t.1 < ∑ i, t.2.1 i ∧ ∑ i, t.2.1 i ≤ h ∧
        (∀ i, t.2.1 i = 0 ∨ t.2.2 i = 0) ∧ ∑ i, t.2.2 i ≤ h - t.1 := by
  classical
  simp only [forbiddenTupleFinset, Finset.mem_biUnion, Finset.mem_image, mem_disjointPairFinset_iff]
  constructor
  · rintro ⟨r, hr, ⟨m, n⟩, hmn, rfl⟩; exact ⟨hr, hmn⟩
  · rintro ⟨hr, hmn⟩; exact ⟨t.1, hr, t.2, hmn, rfl⟩

private lemma card_forbiddenTupleFinset (k h : ℕ) (lo : ℕ → ℕ) (R : Finset ℕ)
    (hR : ∀ r ∈ R, lo r ≤ h) :
    (forbiddenTupleFinset k h lo R).card =
      ∑ r ∈ R, ∑ M ∈ Finset.Icc 1 h,
        Nat.choose k M * Nat.choose (k - M + (h - r)) (h - r) *
          (Nat.choose h M - Nat.choose (lo r) M) := by
  classical
  rw [forbiddenTupleFinset, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2]
    exact card_disjointPairFinset k h r (lo r) (hR r hr)
  · intro r₁ _ r₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
    intro t ht₁ ht₂; rw [Finset.mem_image] at ht₁ ht₂
    rcases ht₁ with ⟨p₁, _, rfl⟩; rcases ht₂ with ⟨p₂, _, heq⟩
    exact hne (congrArg Prod.fst heq).symm

private lemma card_le_forbiddenTupleFinset_of_witness {k h : ℕ} {lo : ℕ → ℕ} {R : Finset ℕ}
    (S : Finset ℕ) (a0 : ℕ) (ha0 : ∀ x ∈ S, a0 ≤ x) (w : Fin k → ℕ)
    (hw : ∀ x ∈ S, ∃ t ∈ forbiddenTupleFinset k h lo R, 1 ≤ t.1 ∧
      t.1 * (x - a0) + ∑ i, t.2.2 i * w i = ∑ i, t.2.1 i * w i) :
    S.card ≤ (forbiddenTupleFinset k h lo R).card := by
  classical
  refine Finset.card_le_card_of_injOn
    (fun x ↦ if hx : x ∈ S then Classical.choose (hw x hx) else (0, 0, 0))
    (fun x hx ↦ by
      rw [Finset.mem_coe] at hx; dsimp only; rw [dite_eq_left_of_eq_true (eq_true hx)]
      exact (Classical.choose_spec (hw x hx)).1) ?_
  intro x₁ hx₁ x₂ hx₂ heq
  rw [Finset.mem_coe] at hx₁ hx₂; dsimp only at heq
  rw [dite_eq_left_of_eq_true (eq_true hx₁), dite_eq_left_of_eq_true (eq_true hx₂)] at heq
  obtain ⟨_, hr, h2⟩ := Classical.choose_spec (hw x₂ hx₂)
  have h1 := (Classical.choose_spec (hw x₁ hx₁)).2.2
  rw [heq] at h1
  have hsub := Nat.eq_of_mul_eq_mul_left hr (by omega :
    (Classical.choose (hw x₂ hx₂)).1 * (x₁ - a0) = (Classical.choose (hw x₂ hx₂)).1 * (x₂ - a0))
  have := ha0 x₁ hx₁; have := ha0 x₂ hx₂; omega

end SharedHelpers



section GreedyForbiddens

/-- The explicit upper bound formula for the number of forbidden extensions above $a_k$:
$$\sum_{r=1}^{h-1} \sum_{M=1}^{h} \binom{k}{M}\binom{k-M+h-r}{h-r}
\left[\binom{h}{M} - \binom{r}{M}\right].$$ -/
def greedyBhForbiddenCount (h k : ℕ) : ℕ :=
  ∑ r ∈ Finset.Ico 1 h, ∑ M ∈ Finset.Icc 1 h,
    Nat.choose k M * Nat.choose (k - M + (h - r)) (h - r) * (Nat.choose h M - Nat.choose r M)

/-- Definitional equality for `greedyBhForbiddenCount`. -/
theorem greedyBhForbiddenCount_def (h k : ℕ) :
    greedyBhForbiddenCount h k =
      ∑ r ∈ Finset.Ico 1 h, ∑ M ∈ Finset.Icc 1 h,
        Nat.choose k M * Nat.choose (k - M + (h - r)) (h - r) *
          (Nat.choose h M - Nat.choose r M) :=
  rfl

/-- Truncation-safety identity restricting the inner sum in `greedyBhForbiddenCount` to
`1 ≤ M ≤ min k h`, showing that terms with `M > k` vanish via `Nat.choose k M = 0`. -/
theorem greedyBhForbiddenCount_eq_sum_min (h k : ℕ) :
    greedyBhForbiddenCount h k =
      ∑ r ∈ Finset.Ico 1 h, ∑ M ∈ Finset.Icc 1 (min k h),
        Nat.choose k M * Nat.choose (k - M + (h - r)) (h - r) *
          (Nat.choose h M - Nat.choose r M) := by
  rw [greedyBhForbiddenCount_def]
  refine Finset.sum_congr rfl fun r _ ↦ (Finset.sum_subset ?_ ?_).symm
  · exact Finset.Icc_subset_Icc_right (min_le_right k h)
  · intro M hM1 hM2
    rw [Finset.mem_Icc] at hM1 hM2
    rw [Nat.choose_eq_zero_of_lt (by omega : k < M), zero_mul, zero_mul]

/-- Infinite-series representation of `greedyBhForbiddenCount` over $M \ge 1$ in $\mathbb{R}$,
matching $\sum_{r=1}^{h-1} \sum_{M=1}^{\infty} \binom{k}{M}\binom{k-M+h-r}{h-r}
\bigl[\binom{h}{M} - \binom{r}{M}\bigr]$. -/
theorem greedyBhForbiddenCount_eq_tsum (h k : ℕ) :
    (greedyBhForbiddenCount h k : ℝ) =
      ∑ r ∈ Finset.Ico 1 h, ∑' M : ℕ,
        if 1 ≤ M then
          (Nat.choose k M : ℝ) * (Nat.choose (k - M + (h - r)) (h - r) : ℝ) *
            ((Nat.choose h M : ℝ) - (Nat.choose r M : ℝ))
        else 0 := by
  rw [greedyBhForbiddenCount_def, Nat.cast_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrh : r < h := (Finset.mem_Ico.mp hr).2
  rw [tsum_eq_sum (s := Finset.Icc 1 h)]
  · rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun M hM ↦ ?_
    have hM1 : 1 ≤ M := (Finset.mem_Icc.mp hM).1
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hM1 h), Nat.cast_mul, Nat.cast_mul,
      Nat.cast_sub (Nat.choose_le_choose M hrh.le)]
  · intro M hM
    by_cases hM1 : 1 ≤ M
    · have hMh : h < M := by
        rw [Finset.mem_Icc, not_and_or] at hM
        rcases hM with h1 | h2
        · exact absurd hM1 h1
        · omega
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hM1 h), Nat.choose_eq_zero_of_lt hMh,
        Nat.choose_eq_zero_of_lt (lt_trans hrh hMh)]
      simp
    · simp [hM1]

/-- Repaired interval bound for forbidden extensions: for any $B_h$-set
$A = \{a_0 < a_1 < \dots < a_k\} \subseteq \mathbb{N}$ (with $1 \le h$) and any integer $f > a_k$
such that $A \cup \{f\}$ is not a $B_h$-set,
$f \in [a_0, h a_k - (h - 1) a_0] \subseteq [a_0, h a_k]$. -/
theorem mem_Icc_of_not_isAddSidonOfOrder_insert {h k : ℕ} (hh : 1 ≤ h)
    {a : Fin (k + 1) → ℕ} (ha_mono : StrictMono a)
    (ha_sidon : Set.IsAddSidonOfOrder (Set.range a) h 1)
    {f : ℕ} (hf_gt : a ⟨k, Nat.lt_succ_self k⟩ < f)
    (hfail : ¬ Set.IsAddSidonOfOrder (insert f (Set.range a)) h 1) :
    f ∈ Finset.Icc (a ⟨0, Nat.zero_lt_succ k⟩)
      (h * a ⟨k, Nat.lt_succ_self k⟩ - (h - 1) * a ⟨0, Nat.zero_lt_succ k⟩) := by
  let a0 := a ⟨0, Nat.zero_lt_succ k⟩
  let ak := a ⟨k, Nat.lt_succ_self k⟩
  have ha0_ak : a0 ≤ ak := ha_mono.monotone (Fin.zero_le _)
  change f ∈ Finset.Icc a0 (h * ak - (h - 1) * a0)
  rw [Finset.mem_Icc]
  refine ⟨le_of_lt (lt_of_le_of_lt ha0_ak hf_gt), ?_⟩
  obtain ⟨r, m, n, hr1, _, hm_le, _, _, heq⟩ :=
    exists_forbidden_tuple_of_insert ha_mono ha_sidon hf_gt hfail
  have hbound : r * (f - a0) ≤ r * (h * (ak - a0)) := by
    calc r * (f - a0)
        ≤ r * (f - a0) + ∑ i : Fin k, n i * (a ⟨i.1 + 1, by omega⟩ - a0) := Nat.le_add_right _ _
      _ = ∑ i : Fin k, m i * (a ⟨i.1 + 1, by omega⟩ - a0) := heq
      _ ≤ ∑ i : Fin k, m i * (ak - a0) := Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left _
        (Nat.sub_le_sub_right (ha_mono.monotone (Fin.mk_le_mk.mpr (by omega : i.1 + 1 ≤ k))) a0)
      _ = (∑ i : Fin k, m i) * (ak - a0) := (Finset.sum_mul _ _ _).symm
      _ ≤ h * (ak - a0) := Nat.mul_le_mul_right _ hm_le
      _ ≤ r * (h * (ak - a0)) := Nat.le_mul_of_pos_left _ hr1
  have hf_le : f - a0 ≤ h * (ak - a0) := Nat.le_of_mul_le_mul_left hbound hr1
  have heq_rhs : h * (ak - a0) + a0 = h * ak - (h - 1) * a0 := by
    have h1 : (h - 1) * a0 ≤ h * ak := Nat.mul_le_mul (Nat.sub_le h 1) ha0_ak
    zify [h1, ha0_ak, hh]; ring
  have hf_ge_a0 : a0 ≤ f := le_of_lt (lt_of_le_of_lt ha0_ak hf_gt)
  omega

/-- Specialization of `mem_Icc_of_not_isAddSidonOfOrder_insert` to normalized $B_h$-sets with
$a_0 = 0$, giving $f \in [h a_0, h a_k]$. -/
theorem mem_Icc_zero_of_not_isAddSidonOfOrder_insert {h k : ℕ} (hh : 1 ≤ h)
    {a : Fin (k + 1) → ℕ} (ha_mono : StrictMono a) (ha0 : a ⟨0, Nat.zero_lt_succ k⟩ = 0)
    (ha_sidon : Set.IsAddSidonOfOrder (Set.range a) h 1)
    {f : ℕ} (hf_gt : a ⟨k, Nat.lt_succ_self k⟩ < f)
    (hfail : ¬ Set.IsAddSidonOfOrder (insert f (Set.range a)) h 1) :
    f ∈ Finset.Icc (h * a ⟨0, Nat.zero_lt_succ k⟩) (h * a ⟨k, Nat.lt_succ_self k⟩) := by
  have hmem := mem_Icc_of_not_isAddSidonOfOrder_insert hh ha_mono ha_sidon hf_gt hfail
  rw [ha0] at hmem ⊢
  simpa using hmem

/-- Finiteness of the set of forbidden integers $f > a_k$ for which $A \cup \{f\}$ fails the
$B_h$-property. -/
theorem finite_not_isAddSidonOfOrder_insert {h k : ℕ} (hh : 1 ≤ h)
    {a : Fin (k + 1) → ℕ} (ha_mono : StrictMono a)
    (ha_sidon : Set.IsAddSidonOfOrder (Set.range a) h 1) :
    { f : ℕ | a ⟨k, Nat.lt_succ_self k⟩ < f ∧
      ¬ Set.IsAddSidonOfOrder (insert f (Set.range a)) h 1 }.Finite :=
  (Finset.Icc (a ⟨0, Nat.zero_lt_succ k⟩)
    (h * a ⟨k, Nat.lt_succ_self k⟩ - (h - 1) * a ⟨0, Nat.zero_lt_succ k⟩)).finite_toSet.subset
    fun _ ⟨hf_gt, hfail⟩ ↦
      Finset.mem_coe.mpr (mem_Icc_of_not_isAddSidonOfOrder_insert hh ha_mono ha_sidon hf_gt hfail)

/-- Forbidden-element cardinality bound: for any finite $B_h$-set
$A = \{a_0 < a_1 < \dots < a_k\} \subseteq \mathbb{N}$ (with $1 \le h$), the number of integers
$f > a_k$ such that $A \cup \{f\}$ is not a $B_h$-set is at most `greedyBhForbiddenCount h k`. -/
theorem ncard_not_isAddSidonOfOrder_insert_le {h k : ℕ} (hh : 1 ≤ h)
    {a : Fin (k + 1) → ℕ} (ha_mono : StrictMono a)
    (ha_sidon : Set.IsAddSidonOfOrder (Set.range a) h 1) :
    Set.ncard { f : ℕ | a ⟨k, Nat.lt_succ_self k⟩ < f ∧
      ¬ Set.IsAddSidonOfOrder (insert f (Set.range a)) h 1 } ≤
      greedyBhForbiddenCount h k := by
  classical
  let bad := (Finset.Ioc (a ⟨k, Nat.lt_succ_self k⟩)
    (h * a ⟨k, Nat.lt_succ_self k⟩ - (h - 1) * a ⟨0, Nat.zero_lt_succ k⟩)).filter
    (fun f ↦ ¬ Set.IsAddSidonOfOrder (insert f (Set.range a)) h 1)
  have hS_eq : { f : ℕ | a ⟨k, Nat.lt_succ_self k⟩ < f ∧
      ¬ Set.IsAddSidonOfOrder (insert f (Set.range a)) h 1 } = (bad : Set ℕ) := by
    ext f; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc, bad]
    exact ⟨fun ⟨hf_gt, hfail⟩ ↦ ⟨⟨hf_gt, (Finset.mem_Icc.mp
        (mem_Icc_of_not_isAddSidonOfOrder_insert hh ha_mono ha_sidon hf_gt hfail)).2⟩, hfail⟩,
      fun ⟨⟨hf_gt, _⟩, hfail⟩ ↦ ⟨hf_gt, hfail⟩⟩
  rw [hS_eq, Set.ncard_coe_finset]
  have hw := card_le_forbiddenTupleFinset_of_witness (k := k) (h := h) (lo := id)
    (R := Finset.Ico 1 h) bad (a ⟨0, Nat.zero_lt_succ k⟩)
    (fun f hf ↦ le_of_lt (lt_of_le_of_lt (ha_mono.monotone (Fin.zero_le _))
      (Finset.mem_Ioc.mp (Finset.mem_filter.mp hf).1).1))
    (fun i ↦ a ⟨i.1 + 1, by omega⟩ - a ⟨0, Nat.zero_lt_succ k⟩)
    fun f hf ↦ by
      rw [Finset.mem_filter, Finset.mem_Ioc] at hf
      obtain ⟨r, m, n, hr1, hr_lt, hm_le, hn_le, hdisj, heq⟩ :=
        exists_forbidden_tuple_of_insert ha_mono ha_sidon hf.1.1 hf.2
      exact ⟨(r, m, n), mem_forbiddenTupleFinset_iff.mpr
        ⟨Finset.mem_Ico.mpr ⟨hr1, lt_of_lt_of_le hr_lt hm_le⟩, hr_lt, hm_le, hdisj, hn_le⟩,
        hr1, heq⟩
  rw [card_forbiddenTupleFinset k h id (Finset.Ico 1 h) fun _ hr ↦
    (Finset.mem_Ico.mp hr).2.le] at hw
  simpa [greedyBhForbiddenCount_def] using hw

/-- Counterexample showing that the literal interval `[h * a 0, h * a k]` fails when `a 0 > 0`:
for `h = 2` and `A = {10, 11, 13}`, `A` is a $B_2$-set, `f = 14 > 13` makes `A ∪ {14}` fail $B_2$
(since `10 + 14 = 11 + 13`), yet `14 < 2 * 10 = 20`. -/
theorem greedyBhForbidden_interval_counterexample :
    let a : Fin 3 → ℕ := ![10, 11, 13]
    StrictMono a ∧ Set.IsAddSidonOfOrder (Set.range a) 2 1 ∧ a 2 < 14 ∧
      ¬ Set.IsAddSidonOfOrder (insert 14 (Set.range a)) 2 1 ∧
      14 ∉ Finset.Icc (2 * a 0) (2 * a 2) := by
  let a : Fin 3 → ℕ := ![10, 11, 13]
  have hr : Set.range a = (({10, 11, 13} : Finset ℕ) : Set ℕ) := by
    ext x
    simp only [Set.mem_range, Fin.exists_fin_succ, Fin.isValue, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, IsEmpty.exists_iff, or_false, Finset.coe_insert,
      Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff, a,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    tauto
  refine ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢,
    by rw [hr]; decide, by decide, by rw [hr, ← Finset.coe_insert]; decide, by decide⟩

end GreedyForbiddens

section GreedyBhUpperBounds

/-- Greedy step upper bound from the forbidden-element count: for all $h \ge 1$ and $k \ge 0$,
$\gamma_{k+1}(h) \le \gamma_k(h) + 1 + \mathrm{greedyBhForbiddenCount}(h, k)$. -/
theorem greedyBhSeq_succ_le_add_forbiddenCount {h : ℕ} (hh : 1 ≤ h) (k : ℕ) :
    greedyBhSeq h (k + 1) ≤ greedyBhSeq h k + 1 + greedyBhForbiddenCount h k := by
  by_contra hlt
  let a : Fin (k + 1) → ℕ := fun i ↦ greedyBhSeq h i.1
  have ha_mono : StrictMono a := fun _ _ hij ↦ strictMono_greedyBhSeq hh hij
  have hr : Set.range a = (((Finset.range (k + 1)).image (greedyBhSeq h) : Finset ℕ) : Set ℕ) := by
    ext x; simp only [Set.mem_range, Finset.mem_coe, Finset.mem_image, Finset.mem_range, a]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.1, i.2, hi⟩, fun ⟨i, hi, hix⟩ ↦ ⟨⟨i, hi⟩, hix⟩⟩
  have ha_sidon : Set.IsAddSidonOfOrder (Set.range a) h 1 := by
    rw [hr]; exact isAddSidonOfOrder_greedyBhSeq_range hh k
  let B : Set ℕ :=
    { f : ℕ | a ⟨k, Nat.lt_succ_self k⟩ < f ∧
      ¬ Set.IsAddSidonOfOrder (insert f (Set.range a)) h 1 }
  let I : Finset ℕ :=
    Finset.Icc (greedyBhSeq h k + 1) (greedyBhSeq h k + 1 + greedyBhForbiddenCount h k)
  have hsub : (I : Set ℕ) ⊆ B := by
    intro f hf
    rcases Finset.mem_Icc.mp (Finset.mem_coe.mp hf) with ⟨hlo, hhi⟩
    refine ⟨by dsimp [a]; omega, ?_⟩
    have hnot := (greedyBhSeq_succ_spec hh k).2 f (by omega)
    rw [isBhExt_def, not_and] at hnot
    have hfail := hnot fun i hi ↦
      lt_of_le_of_lt ((strictMono_greedyBhSeq hh).monotone hi) (by omega)
    simpa only [Finset.coe_insert, ← hr] using hfail
  have hcard_I : (I : Set ℕ).ncard = greedyBhForbiddenCount h k + 1 := by
    rw [Set.ncard_coe_finset]
    simp [I, Nat.card_Icc]; omega
  have hle := Set.ncard_le_ncard hsub (finite_not_isAddSidonOfOrder_insert hh ha_mono ha_sidon)
  have hB := ncard_not_isAddSidonOfOrder_insert_le hh ha_mono ha_sidon
  change B.ncard ≤ greedyBhForbiddenCount h k at hB
  omega

/-- Multiplicative step upper bound:
for all $h \ge 1$ and $k \ge 0$, $\gamma_{k+1}(h) \le h \cdot \gamma_k(h) + 1$. -/
theorem greedyBhSeq_succ_le_mul_add_one {h : ℕ} (hh : 1 ≤ h) (k : ℕ) :
    greedyBhSeq h (k + 1) ≤ h * greedyBhSeq h k + 1 := by
  by_contra hlt
  have hnot := (greedyBhSeq_succ_spec hh k).2 _ (not_le.mp hlt)
  rw [isBhExt_def, not_and] at hnot
  have hfail := hnot fun i hi ↦
    ((strictMono_greedyBhSeq hh).monotone hi).trans_lt
      (Nat.lt_succ_of_le (Nat.le_mul_of_pos_left _ hh))
  let a : Fin (k + 1) → ℕ := fun i ↦ greedyBhSeq h i.1
  have hr : Set.range a = (((Finset.range (k + 1)).image (greedyBhSeq h) : Finset ℕ) : Set ℕ) := by
    ext x; simp only [Set.mem_range, Finset.mem_coe, Finset.mem_image, Finset.mem_range, a]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.1, i.2, hi⟩, fun ⟨i, hi, hix⟩ ↦ ⟨⟨i, hi⟩, hix⟩⟩
  have hgt : a ⟨k, Nat.lt_succ_self k⟩ < h * greedyBhSeq h k + 1 :=
    Nat.lt_succ_of_le (Nat.le_mul_of_pos_left (greedyBhSeq h k) hh)
  have hmem := mem_Icc_of_not_isAddSidonOfOrder_insert hh
    (fun _ _ hij ↦ strictMono_greedyBhSeq hh hij)
    (by rw [hr]; exact isAddSidonOfOrder_greedyBhSeq_range hh k) hgt
    (by simpa only [Finset.coe_insert, ← hr] using hfail)
  have hle : h * greedyBhSeq h k + 1 ≤ h * greedyBhSeq h k :=
    (Finset.mem_Icc.mp hmem).2.trans (Nat.sub_le _ _)
  omega

private lemma greedyBhSeq_le_forbidden_sum {h k : ℕ} (hh : 1 ≤ h) (hk : 1 ≤ k) :
    greedyBhSeq h k ≤ 1 + ∑ r ∈ Finset.Icc 1 h, ∑ M ∈ Finset.Icc 1 h,
      Nat.choose (k - 1) M * Nat.choose (k - 1 - M + (h - r)) (h - r) * Nat.choose h M := by
  classical
  let k' := k - 1
  rw [show k = k' + 1 from (Nat.sub_add_cancel hk).symm, greedyBhSeq_succ_eq_mex hh k']
  let S := Finset.Ioo 0 (setMex (greedyBhForbidden h k'))
  have hle_S : setMex (greedyBhForbidden h k') ≤ 1 + S.card := by
    have hcard : S.card = setMex (greedyBhForbidden h k') - 1 := by simp [S, Nat.card_Ioo]
    omega
  have hw := card_le_forbiddenTupleFinset_of_witness (k := k') (h := h) (lo := fun _ ↦ 0)
    (R := Finset.Icc 1 h) S 0 (fun _ _ ↦ Nat.zero_le _) (fun i ↦ greedyBhSeq h (i.1 + 1))
    fun x hx ↦ by
      rw [Finset.mem_Ioo] at hx
      obtain ⟨r, hr, m, m', hm, hm', hq⟩ := lt_setMex_imp_mem hx.2
      have hr1 : 1 ≤ r := hr.1
      have hr_pos : (0 : ℚ) < r := Nat.cast_pos.mpr hr1
      have hq_nat : r * x + ∑ i : Fin k', m' i * greedyBhSeq h (i.1 + 1) =
          ∑ i : Fin k', m i * greedyBhSeq h (i.1 + 1) := by
        have h1 : (r : ℚ) * x =
            ∑ i : Fin k', (greedyBhSeq h (i.1 + 1) : ℚ) * ((m i : ℚ) - (m' i : ℚ)) := by
          rw [hq]; field_simp [hr_pos.ne']
        simp only [mul_sub, Finset.sum_sub_distrib] at h1
        have h2 : (r : ℚ) * x + ∑ i : Fin k', (greedyBhSeq h (i.1 + 1) : ℚ) * (m' i : ℚ) =
            ∑ i : Fin k', (greedyBhSeq h (i.1 + 1) : ℚ) * (m i : ℚ) := by linarith
        simp_rw [mul_comm (greedyBhSeq h _ : ℚ)] at h2; exact_mod_cast h2
      let u : Fin k' → ℕ := fun i ↦ m i - m' i
      let v : Fin k' → ℕ := fun i ↦ m' i - m i
      have huv_eq : r * (x - 0) + ∑ i : Fin k', v i * greedyBhSeq h (i.1 + 1) =
          ∑ i : Fin k', u i * greedyBhSeq h (i.1 + 1) := by
        have hs : ∑ i : Fin k', (m i + v i) * greedyBhSeq h (i.1 + 1) =
            ∑ i : Fin k', (m' i + u i) * greedyBhSeq h (i.1 + 1) :=
          Finset.sum_congr rfl fun i _ ↦ by dsimp [u, v]; congr 1; omega
        simp only [add_mul, Finset.sum_add_distrib] at hs; rw [Nat.sub_zero]; omega
      have hu_pos : 0 < ∑ i, u i := by
        by_contra hu0
        have hz : ∀ i ∈ (Finset.univ : Finset (Fin k')), u i = 0 :=
          Finset.sum_eq_zero_iff.mp (by omega)
        have h0 : ∑ i : Fin k', u i * greedyBhSeq h (i.1 + 1) = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by simp [hz i hi]
        have hrx : 0 < r * (x - 0) := Nat.mul_pos hr1 (by omega)
        omega
      exact ⟨(r, u, v), mem_forbiddenTupleFinset_iff.mpr
        ⟨Finset.mem_Icc.mpr ⟨hr1, hr.2⟩, hu_pos,
          (Finset.sum_le_sum fun i _ ↦ by dsimp [u]; omega).trans hm,
          fun i ↦ by dsimp [u, v]; omega,
          (Finset.sum_le_sum fun i _ ↦ by dsimp [v]; omega).trans hm'⟩, hr1, huv_eq⟩
  rw [card_forbiddenTupleFinset k' h (fun _ ↦ 0) (Finset.Icc 1 h) fun _ _ ↦ Nat.zero_le _] at hw
  have hT_eq : (∑ r ∈ Finset.Icc 1 h, ∑ M ∈ Finset.Icc 1 h,
      Nat.choose k' M * Nat.choose (k' - M + (h - r)) (h - r) *
        (Nat.choose h M - Nat.choose 0 M)) =
      ∑ r ∈ Finset.Icc 1 h, ∑ M ∈ Finset.Icc 1 h,
        Nat.choose k' M * Nat.choose (k' - M + (h - r)) (h - r) * Nat.choose h M :=
    Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun M hM ↦ by
      rw [Nat.choose_eq_zero_of_lt (Finset.mem_Icc.mp hM).1, Nat.sub_zero]
  simpa [k'] using le_trans hle_S (Nat.add_le_add_left (hw.trans_eq hT_eq) 1)

private lemma cast_choose_three (n : ℕ) :
    (Nat.choose n 3 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 6 := by
  rcases n with _ | _ | n
  · simp
  · norm_num [show Nat.choose 1 3 = 0 by decide]
  · have h := Nat.descFactorial_eq_factorial_mul_choose (n + 2) 3
    rw [Nat.descFactorial_eq_prod_range, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_one, show Nat.factorial 3 = 6 by decide] at h
    have hr : ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * n = 6 * (Nat.choose (n + 2) 3 : ℝ) := by
      exact_mod_cast (show (n + 2) * (n + 1) * n = 6 * Nat.choose (n + 2) 3 by
        simpa [mul_assoc, mul_comm, mul_left_comm] using h)
    push_cast at hr ⊢; linarith

/-- Explicit upper bound for $h = 2$:
for all $k \ge 0$, $\gamma_k(2) \le \frac{1}{2} k^3 + \frac{1}{2} k$. -/
theorem greedyBhSeq_upper_h2 (k : ℕ) :
    (greedyBhSeq 2 k : ℝ) ≤ (1 / 2 : ℝ) * (k : ℝ) ^ 3 + (1 / 2 : ℝ) * (k : ℝ) := by
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
  · simp
  have hbound := greedyBhSeq_le_forbidden_sum (by omega : 1 ≤ 2) hk
  rw [show Finset.Icc 1 2 = {1, 2} by decide] at hbound
  simp only [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)] at hbound
  rcases Nat.lt_or_ge k 3 with hk3 | hk3
  · rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
    · have : (greedyBhSeq 2 1 : ℝ) ≤ 1 := by exact_mod_cast hbound.trans (by decide)
      linarith
    · have : (greedyBhSeq 2 2 : ℝ) ≤ 5 := by exact_mod_cast hbound.trans (by decide)
      linarith
  · have hr := Nat.cast_le (α := ℝ).mpr hbound; push_cast at hr
    rw [show k - 1 - 1 + (2 - 1) = k - 1 by omega, show k - 1 - 2 + (2 - 1) = k - 2 by omega,
      show k - 1 - 1 + (2 - 2) = k - 2 by omega, show k - 1 - 2 + (2 - 2) = k - 3 by omega] at hr
    simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, Nat.cast_one,
      Nat.cast_ofNat, Nat.cast_choose_two] at hr
    have hc1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    have hc2 : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; simp
    rw [hc1, hc2] at hr; linarith

/-- Explicit upper bound for $h = 3$:
for all $k \ge 0$,
$\gamma_k(3) \le \frac{1}{12} k^5 + \frac{5}{12} k^4 + \frac{3}{4} k^3 + \frac{13}{12} k^2 +
\frac{2}{3} k$. -/
theorem greedyBhSeq_upper_h3 (k : ℕ) :
    (greedyBhSeq 3 k : ℝ) ≤
      (1 / 12 : ℝ) * (k : ℝ) ^ 5 + (5 / 12 : ℝ) * (k : ℝ) ^ 4 + (3 / 4 : ℝ) * (k : ℝ) ^ 3 +
        (13 / 12 : ℝ) * (k : ℝ) ^ 2 + (2 / 3 : ℝ) * (k : ℝ) := by
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
  · simp
  have hbound := greedyBhSeq_le_forbidden_sum (by omega : 1 ≤ 3) hk
  rw [show Finset.Icc 1 3 = {1, 2, 3} by decide] at hbound
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    Finset.sum_pair (by decide : (2 : ℕ) ≠ 3)] at hbound
  rcases Nat.lt_or_ge k 4 with hk4 | hk4
  · rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl
    · have : (greedyBhSeq 3 1 : ℝ) ≤ 1 := by exact_mod_cast hbound.trans (by decide)
      linarith
    · have : (greedyBhSeq 3 2 : ℝ) ≤ 10 := by exact_mod_cast hbound.trans (by decide)
      linarith
    · have : (greedyBhSeq 3 3 : ℝ) ≤ 46 := by exact_mod_cast hbound.trans (by decide)
      linarith
  · have hr := Nat.cast_le (α := ℝ).mpr hbound; push_cast at hr
    rw [show k - 1 - 1 + (3 - 1) = k by omega, show k - 1 - 2 + (3 - 1) = k - 1 by omega,
      show k - 1 - 3 + (3 - 1) = k - 2 by omega, show k - 1 - 1 + (3 - 2) = k - 1 by omega,
      show k - 1 - 2 + (3 - 2) = k - 2 by omega, show k - 1 - 3 + (3 - 2) = k - 3 by omega,
      show k - 1 - 1 + (3 - 3) = k - 2 by omega, show k - 1 - 2 + (3 - 3) = k - 3 by omega,
      show k - 1 - 3 + (3 - 3) = k - 4 by omega, show Nat.choose 3 1 = 3 by decide,
      show Nat.choose 3 2 = 3 by decide, show Nat.choose 3 3 = 1 by decide] at hr
    simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, Nat.cast_ofNat,
      Nat.cast_choose_two, cast_choose_three] at hr
    have hc1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    have hc2 : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; simp
    have hc3 : ((k - 3 : ℕ) : ℝ) = (k : ℝ) - 3 := by rw [Nat.cast_sub (by omega)]; simp
    rw [hc1, hc2, hc3] at hr
    have hkr : (4 : ℝ) ≤ k := by exact_mod_cast hk4
    have h5k : (0 : ℝ) ≤ 5 * k - 4 := by linarith
    have hnonneg : 0 ≤ ((k : ℝ) ^ 3 * (5 * k - 4) + (k : ℝ) * (19 * k + 4)) / 12 := by positivity
    linarith

/-- Explicit fixed-$h$ asymptotic upper bound: for fixed $h \ge 1$, there exists $C \in \mathbb{R}$
such that $\gamma_k(h) \le \frac{1}{h! (h - 1)!} k^{2h - 1} + C k^{2h - 2}$ for all $k \ge 1$. -/
theorem greedyBhSeq_upper_asymptotic_fixed_h (h : ℕ) (hh : 1 ≤ h) :
    ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k →
      (greedyBhSeq h k : ℝ) ≤
        (1 / ((h.factorial : ℝ) * ((h - 1).factorial : ℝ))) * (k : ℝ) ^ (2 * h - 1) +
          C * (k : ℝ) ^ (2 * h - 2) := by
  let C0 : ℝ := ((h + 1 : ℕ) : ℝ) ^ h * (2 : ℝ) ^ h
  refine ⟨1 + (h * h : ℝ) * C0, fun k hk ↦ ?_⟩
  have hbound := greedyBhSeq_le_forbidden_sum hh hk
  have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  let P := Finset.Icc 1 h ×ˢ Finset.Icc 1 h
  let f (p : ℕ × ℕ) : ℝ :=
    (Nat.choose (k - 1) p.2 : ℝ) *
      (Nat.choose (k - 1 - p.2 + (h - p.1)) (h - p.1) : ℝ) * (Nat.choose h p.2 : ℝ)
  have hcast : (greedyBhSeq h k : ℝ) ≤ 1 + ∑ p ∈ P, f p := by
    have h0 := Nat.cast_le (α := ℝ).mpr hbound
    push_cast at h0; simpa only [P, f, ← Finset.sum_product'] using h0
  have hmem1h : (1, h) ∈ P :=
    Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨le_refl 1, hh⟩, Finset.mem_Icc.mpr ⟨hh, le_refl h⟩⟩
  have hsplit : ∑ p ∈ P, f p = f (1, h) + ∑ p ∈ P.erase (1, h), f p :=
    (Finset.add_sum_erase _ f hmem1h).symm
  have hmain : f (1, h) ≤
      (1 / ((h.factorial : ℝ) * ((h - 1).factorial : ℝ))) * (k : ℝ) ^ (2 * h - 1) := by
    dsimp [f]; rw [Nat.choose_self, Nat.cast_one, mul_one]
    by_cases hkh : k - 1 < h
    · rw [Nat.choose_eq_zero_of_lt hkh, Nat.cast_zero, zero_mul]; positivity
    · have hle : h ≤ k - 1 := not_lt.mp hkh
      rw [show k - 1 - h + (h - 1) = k - 2 by omega]
      have h1 : (Nat.choose (k - 1) h : ℝ) ≤ (k : ℝ) ^ h / (h.factorial : ℝ) :=
        (Nat.choose_le_pow_div (α := ℝ) h (k - 1)).trans (by gcongr; exact_mod_cast Nat.sub_le k 1)
      have h2 : (Nat.choose (k - 2) (h - 1) : ℝ) ≤
          (k : ℝ) ^ (h - 1) / ((h - 1).factorial : ℝ) :=
        (Nat.choose_le_pow_div (α := ℝ) (h - 1) (k - 2)).trans
          (by gcongr; exact_mod_cast Nat.sub_le k 2)
      have hpow : (k : ℝ) ^ h * (k : ℝ) ^ (h - 1) = (k : ℝ) ^ (2 * h - 1) := by
        rw [← pow_add]; congr 1; omega
      calc (Nat.choose (k - 1) h : ℝ) * (Nat.choose (k - 2) (h - 1) : ℝ)
          ≤ ((k : ℝ) ^ h / h.factorial) * ((k : ℝ) ^ (h - 1) / (h - 1).factorial) :=
            mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
        _ = (1 / ((h.factorial : ℝ) * ((h - 1).factorial : ℝ))) * (k : ℝ) ^ (2 * h - 1) := by
            rw [← hpow]; ring
  have hterm_le : ∀ p ∈ P.erase (1, h), f p ≤ C0 * (k : ℝ) ^ (2 * h - 2) := by
    intro p hp
    have hne := Finset.ne_of_mem_erase hp
    rcases Finset.mem_product.mp (Finset.mem_of_mem_erase hp) with ⟨hr, hM⟩
    rcases Finset.mem_Icc.mp hr with ⟨_, hrh⟩; rcases Finset.mem_Icc.mp hM with ⟨_, hMh⟩
    have hdeg : p.2 + (h - p.1) ≤ 2 * h - 2 := by
      by_cases hr1' : p.1 = 1
      · have hM_lt : p.2 < h := lt_of_le_of_ne hMh fun hEq ↦ hne (Prod.ext hr1' hEq)
        omega
      · omega
    have h1' := Nat.cast_le (α := ℝ).mpr (Nat.choose_le_pow (k - 1) p.2)
    rw [Nat.cast_pow] at h1'
    have h1 : (Nat.choose (k - 1) p.2 : ℝ) ≤ (k : ℝ) ^ p.2 :=
      h1'.trans (by gcongr; exact_mod_cast Nat.sub_le k 1)
    have h2' := Nat.cast_le (α := ℝ).mpr (Nat.choose_le_pow (k - 1 - p.2 + (h - p.1)) (h - p.1))
    rw [Nat.cast_pow] at h2'
    have h2 : (Nat.choose (k - 1 - p.2 + (h - p.1)) (h - p.1) : ℝ) ≤
        (((h + 1 : ℕ) : ℝ) * k) ^ (h - p.1) := by
      refine h2'.trans ?_; gcongr
      exact_mod_cast (show k - 1 - p.2 + (h - p.1) ≤ (h + 1) * k by
        calc k - 1 - p.2 + (h - p.1) ≤ k + h := by omega
          _ ≤ k + h * k := Nat.add_le_add_left (Nat.le_mul_of_pos_right h hk) k
          _ = (h + 1) * k := by ring)
    have h3 : (Nat.choose h p.2 : ℝ) ≤ (2 : ℝ) ^ h := by exact_mod_cast Nat.choose_le_two_pow h p.2
    have hmul := mul_le_mul (mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)) h3
      (Nat.cast_nonneg _) (by positivity)
    have hpow1 : ((h + 1 : ℕ) : ℝ) ^ (h - p.1) ≤ ((h + 1 : ℕ) : ℝ) ^ h :=
      pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ h + 1)) (Nat.sub_le h p.1)
    have hpow2 : (k : ℝ) ^ (p.2 + (h - p.1)) ≤ (k : ℝ) ^ (2 * h - 2) :=
      pow_le_pow_right₀ hk_ge1 hdeg
    calc f p ≤ (k : ℝ) ^ p.2 * (((h + 1 : ℕ) : ℝ) * k) ^ (h - p.1) * (2 : ℝ) ^ h := hmul
      _ = ((h + 1 : ℕ) : ℝ) ^ (h - p.1) * (2 : ℝ) ^ h * (k : ℝ) ^ (p.2 + (h - p.1)) := by
          rw [mul_pow, pow_add]; ring
      _ ≤ C0 * (k : ℝ) ^ (2 * h - 2) := by dsimp [C0]; gcongr
  have hrem_sum : ∑ p ∈ P.erase (1, h), f p ≤ (h * h : ℝ) * C0 * (k : ℝ) ^ (2 * h - 2) :=
    calc ∑ p ∈ P.erase (1, h), f p
        ≤ ∑ _p ∈ P.erase (1, h), C0 * (k : ℝ) ^ (2 * h - 2) := Finset.sum_le_sum hterm_le
      _ = ((P.erase (1, h)).card : ℝ) * (C0 * (k : ℝ) ^ (2 * h - 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (h * h : ℝ) * (C0 * (k : ℝ) ^ (2 * h - 2)) := by
          gcongr; exact_mod_cast (Finset.card_erase_le.trans (by simp [P, Finset.card_product]))
      _ = (h * h : ℝ) * C0 * (k : ℝ) ^ (2 * h - 2) := by ring
  have h1_le : (1 : ℝ) ≤ (k : ℝ) ^ (2 * h - 2) := one_le_pow₀ hk_ge1
  linarith

/-- Landau `IsBigO` form of the fixed-$h$ asymptotic upper bound: for fixed $h \ge 1$,
$\gamma_k(h) \le \frac{1}{h! (h - 1)!} k^{2h - 1} + O_h(k^{2h - 2})$ as $k \to \infty$. -/
theorem greedyBhSeq_upper_asymptotic_fixed_h_isBigO (h : ℕ) (hh : 1 ≤ h) :
    ∃ E : ℕ → ℝ, E =O[Filter.atTop] (fun k : ℕ ↦ (k : ℝ) ^ (2 * h - 2)) ∧
      ∀ k : ℕ, 1 ≤ k →
        (greedyBhSeq h k : ℝ) ≤
          (1 / ((h.factorial : ℝ) * ((h - 1).factorial : ℝ))) * (k : ℝ) ^ (2 * h - 1) + E k := by
  obtain ⟨C, hC⟩ := greedyBhSeq_upper_asymptotic_fixed_h h hh
  refine ⟨fun k ↦ C * (k : ℝ) ^ (2 * h - 2),
    IsBigO.of_bound ‖C‖ (Filter.Eventually.of_forall fun k ↦ by rw [norm_mul]),
    fun k hk ↦ hC k hk⟩

end GreedyBhUpperBounds

end Papers.arxiv_2312_10910
