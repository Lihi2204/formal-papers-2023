module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalie Behague, Akina Kuperus, Natasha
   Morrison, Ashna Wright, "Improved Bounds for Cross-Sperner Systems", arXiv:2302.02516,
   https://arxiv.org/abs/2302.02516, DOI: https://doi.org/10.37236/11860. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2302_02516.ProductLower

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/-!
# Disproof of the Gerbner–Lemons–Palmer–Patkós–Szécsi Conjecture

This module formalizes the 2011/2012 conjecture of Gerbner, Lemons, Palmer, Patkós, and Szécsi
(GLPP) on the maximum product $\pi(n, k)$ of family sizes in a cross-Sperner $k$-tuple, their
antichain lower-bound construction, a concrete counterexample at $(n, k) = (8, 4)$, and the
exponential disproof deduced from the asymptotic product lower bound.

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2302_02516.glppEllStar`: $\ell^*(k)$, the least positive integer $\ell \ge 1$
  such that $\binom{\ell}{\lfloor \ell / 2 \rfloor} \ge k$.
- `Papers.arxiv_2302_02516.glppEllStar_pos`,
  `Papers.arxiv_2302_02516.le_choose_half_glppEllStar`,
  `Papers.arxiv_2302_02516.glppEllStar_le_of_le_choose`,
  `Papers.arxiv_2302_02516.glppEllStar_four`: basic API and evaluation $\ell^*(4) = 4$.
- `Papers.arxiv_2302_02516.maxCrossSpernerProd_ge_of_antichain`,
  `Papers.arxiv_2302_02516.maxCrossSpernerProd_ge_glpp_lower`: the GLPP antichain
  construction showing $\pi(n, k) \ge 2^{k(n - \ell)}$ and $\pi(n, k) \ge 2^{k(n - \ell^*(k))}$.
- `Papers.arxiv_2302_02516.choose_half_le_two_pow_div_sqrt`,
  `Papers.arxiv_2302_02516.two_pow_glppEllStar_ge`,
  `Papers.arxiv_2302_02516.glppEllStar_unbounded`: elementary upper bound on central binomial
  coefficients and divergence of $\ell^*(k)$.
- `Papers.arxiv_2302_02516.GLPPConjecture`, `Papers.arxiv_2302_02516.glppConjecture_def`:
  statement of the GLPP conjecture $\pi(n, k) \le 2^{k(n - \ell^*(k))}$.
- `Papers.arxiv_2302_02516.glpp_counterexample_four_eight`,
  `Papers.arxiv_2302_02516.not_glppConjecture`: explicit counterexample at $(n, k) = (8, 4)$
  and refutation of `GLPPConjecture`.
- `Papers.arxiv_2302_02516.maxCrossSpernerProd_exponentially_gt_glpp`: for every
  $C \in \mathbb{R}$ and all sufficiently large $k$ and $n$,
  $\pi(n, k) \ge C^k \cdot 2^{k(n - \ell^*(k))}$.

## Source correspondence

From `sperner20230201.tex` (arXiv:2302.02516):

- Abstract (line 84) and Section 1 (lines 120–134): `glppEllStar`,
  `maxCrossSpernerProd_ge_of_antichain`, `maxCrossSpernerProd_ge_glpp_lower`, `GLPPConjecture`,
  `glpp_counterexample_four_eight`, `not_glppConjecture`,
  `maxCrossSpernerProd_exponentially_gt_glpp`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_02516

open Finset

section ConjectureDisproof

/-- For every natural number `k`, there exists a positive integer `ℓ ≥ 1` with
`k ≤ ℓ.choose (ℓ / 2)`. -/
private lemma exists_le_choose_half (k : ℕ) : ∃ ℓ : ℕ, 1 ≤ ℓ ∧ k ≤ ℓ.choose (ℓ / 2) :=
  ⟨k + 1, Nat.succ_pos k, by
    have h1 : k ≤ (k + 1).choose 1 := by
      rw [Nat.choose_one_right]
      omega
    exact h1.trans (Nat.choose_le_middle 1 (k + 1))⟩

/-- The least positive integer $\ell^*(k) \ge 1$ such that
$\binom{\ell^*(k)}{\lfloor \ell^*(k) / 2 \rfloor} \ge k$. -/
noncomputable def glppEllStar (k : ℕ) : ℕ :=
  Nat.find (exists_le_choose_half k)

/-- For every `k`, `glppEllStar k` is strictly positive. -/
lemma glppEllStar_pos (k : ℕ) : 0 < glppEllStar k :=
  (Nat.find_spec (exists_le_choose_half k)).1

/-- By definition, `k ≤ (glppEllStar k).choose (glppEllStar k / 2)`. -/
lemma le_choose_half_glppEllStar (k : ℕ) :
    k ≤ (glppEllStar k).choose (glppEllStar k / 2) :=
  (Nat.find_spec (exists_le_choose_half k)).2

/-- Minimality of `glppEllStar k`: any positive integer `ℓ ≥ 1` with `k ≤ ℓ.choose (ℓ / 2)`
satisfies `glppEllStar k ≤ ℓ`. -/
lemma glppEllStar_le_of_le_choose {k ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hk : k ≤ ℓ.choose (ℓ / 2)) :
    glppEllStar k ≤ ℓ :=
  Nat.find_min' (exists_le_choose_half k) ⟨hℓ, hk⟩

/-- Evaluation $\ell^*(4) = 4$, since $\binom{3}{1} = 3 < 4 \le 6 = \binom{4}{2}$. -/
theorem glppEllStar_four : glppEllStar 4 = 4 := by
  have hle : glppEllStar 4 ≤ 4 :=
    glppEllStar_le_of_le_choose (by omega) (by decide)
  have hpos : 0 < glppEllStar 4 := glppEllStar_pos 4
  have hch : 4 ≤ (glppEllStar 4).choose (glppEllStar 4 / 2) := le_choose_half_glppEllStar 4
  set ℓ := glppEllStar 4
  interval_cases ℓ <;> simp_all

/-- Given an antichain $A_1, \dots, A_k$ in $\mathcal{P}(\mathrm{Fin}\ \ell)$ with $\ell \le n$,
the families $\mathcal{F}_i = \{F \subseteq \mathrm{Fin}\ n : F \cap [\ell] = A_i\}$ form a
cross-Sperner $k$-tuple with $|\mathcal{F}_i| = 2^{n - \ell}$, yielding
$2^{k(n - \ell)} \le \pi(n, k)$. -/
theorem maxCrossSpernerProd_ge_of_antichain {n k ℓ : ℕ} (hℓn : ℓ ≤ n)
    (A : Fin k → Finset (Fin ℓ)) (hA : ∀ ⦃i j⦄, i ≠ j → ¬ A i ⊆ A j) :
    2 ^ (k * (n - ℓ)) ≤ maxCrossSpernerProd n k := by
  obtain ⟨hdisj, _, _, hRcard⟩ := fin_split_lt_ge (k := n) hℓn
  set L : Finset (Fin n) := univ.filter fun x : Fin n ↦ x.val < ℓ
  set R : Finset (Fin n) := univ.filter fun x : Fin n ↦ ℓ ≤ x.val
  let B : Fin k → Finset (Fin n) := fun i ↦ (A i).image (Fin.castLE hℓn)
  have hBL : ∀ i, B i ⊆ L := by
    intro i x hx
    obtain ⟨a, _, rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨mem_univ _, a.isLt⟩
  have hBdisj : ∀ i, Disjoint (B i) R := fun i ↦ disjoint_of_subset_left (hBL i) hdisj
  let F : Fin k → Finset (Finset (Fin n)) := fun i ↦ R.powerset.image fun T ↦ B i ∪ T
  have hInterL : ∀ i (T : Finset (Fin n)), T ⊆ R → (B i ∪ T) ∩ L = B i := by
    intro i T hT
    rw [union_inter_distrib_right, inter_eq_left.mpr (hBL i),
      disjoint_iff_inter_eq_empty.mp (disjoint_of_subset_left hT hdisj.symm), union_empty]
  have hInterR : ∀ i (T : Finset (Fin n)), T ⊆ R → (B i ∪ T) ∩ R = T := by
    intro i T hT
    rw [union_inter_distrib_right, disjoint_iff_inter_eq_empty.mp (hBdisj i), empty_union,
      inter_eq_left.mpr hT]
  have hFcard : ∀ i, #(F i) = 2 ^ (n - ℓ) := by
    intro i
    have hinj : Set.InjOn (fun T ↦ B i ∪ T) R.powerset := by
      intro T₁ hT₁ T₂ hT₂ heq
      have h1 := congrArg (fun S ↦ S ∩ R) heq
      rwa [hInterR i T₁ (mem_powerset.mp hT₁), hInterR i T₂ (mem_powerset.mp hT₂)] at h1
    rw [card_image_of_injOn hinj, card_powerset, hRcard]
  have hFcs : IsCrossSperner F := by
    refine isCrossSperner_def.mpr ⟨fun i ↦ ?_, fun i j hij S hS T hT hST ↦ ?_⟩
    · rw [← card_pos, hFcard i]
      positivity
    · obtain ⟨S', hS', rfl⟩ := mem_image.mp hS
      obtain ⟨T', hT', rfl⟩ := mem_image.mp hT
      have hBsub : B i ⊆ B j := by
        have h1 := inter_subset_inter_right (u := L) hST
        rwa [hInterL i S' (mem_powerset.mp hS'), hInterL j T' (mem_powerset.mp hT')] at h1
      have hAsub : A i ⊆ A j := by
        intro a ha
        have hmem : Fin.castLE hℓn a ∈ B j := hBsub (mem_image_of_mem _ ha)
        obtain ⟨b, hb, hba⟩ := mem_image.mp hmem
        exact (Fin.castLE_injective hℓn hba) ▸ hb
      exact hA hij hAsub
  have hprod : ∏ i : Fin k, #(F i) = 2 ^ (k * (n - ℓ)) := by
    simp only [hFcard, prod_const, card_univ, Fintype.card_fin, ← pow_mul, mul_comm (n - ℓ) k]
  calc 2 ^ (k * (n - ℓ)) = ∏ i : Fin k, #(F i) := hprod.symm
    _ ≤ maxCrossSpernerProd n k := prod_card_le_maxCrossSpernerProd hFcs

/-- Instantiating the antichain construction on the middle layer of $\mathcal{P}(\mathrm{Fin}\
\ell^*(k))$ gives $2^{k(n - \ell^*(k))} \le \pi(n, k)$ whenever $\ell^*(k) \le n$. -/
theorem maxCrossSpernerProd_ge_glpp_lower {n k : ℕ} (hn : glppEllStar k ≤ n) :
    2 ^ (k * (n - glppEllStar k)) ≤ maxCrossSpernerProd n k := by
  set ℓ := glppEllStar k
  set M : Finset (Finset (Fin ℓ)) := (univ : Finset (Fin ℓ)).powersetCard (ℓ / 2)
  have hMcard : #M = ℓ.choose (ℓ / 2) := by
    rw [card_powersetCard, card_univ, Fintype.card_fin]
  have hkM : k ≤ #M := hMcard ▸ le_choose_half_glppEllStar k
  let e : M ≃ Fin #M := M.equivFin
  let A : Fin k → Finset (Fin ℓ) := fun i ↦ (e.symm (Fin.castLE hkM i)).val
  have hAinj : Function.Injective A :=
    Subtype.val_injective.comp (e.symm.injective.comp (Fin.castLE_injective hkM))
  have hAcard : ∀ i, #(A i) = ℓ / 2 := fun i ↦
    (mem_powersetCard.mp (e.symm (Fin.castLE hkM i)).property).2
  have hA : ∀ ⦃i j⦄, i ≠ j → ¬ A i ⊆ A j := by
    intro i j hij hsub
    have heq : A i = A j := eq_of_subset_of_card_le hsub (by rw [hAcard i, hAcard j])
    exact hij (hAinj heq)
  exact maxCrossSpernerProd_ge_of_antichain hn A hA

/-- Doubling identity for central binomial coefficients:
$2 \binom{2m + 1}{m} = \binom{2m + 2}{m + 1}$. -/
private lemma two_mul_choose_odd (m : ℕ) :
    2 * (2 * m + 1).choose m = (2 * m + 2).choose (m + 1) := by
  have hsymm : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
    have h := Nat.choose_symm (show m + 1 ≤ 2 * m + 1 by omega)
    simpa [show 2 * m + 1 - (m + 1) = m by omega] using h.symm
  rw [Nat.choose_succ_succ (2 * m + 1) m, hsymm, two_mul]

/-- Recurrence for central binomial coefficients:
$(m + 1) \binom{2(m + 1)}{m + 1} = 2 (2m + 1) \binom{2m}{m}$. -/
private lemma central_choose_recurrence (m : ℕ) :
    (m + 1) * (2 * (m + 1)).choose (m + 1) = 2 * (2 * m + 1) * (2 * m).choose m := by
  have hstep : (2 * m + 1) * (2 * m).choose m = (2 * m + 1).choose (m + 1) * (m + 1) :=
    Nat.add_one_mul_choose_eq (2 * m) m
  have hsymm : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
    have h := Nat.choose_symm (show m + 1 ≤ 2 * m + 1 by omega)
    simpa [show 2 * m + 1 - (m + 1) = m by omega] using h.symm
  have hdbl : 2 * (2 * m + 1).choose m = (2 * (m + 1)).choose (m + 1) := by
    simpa [Nat.mul_add] using two_mul_choose_odd m
  calc (m + 1) * (2 * (m + 1)).choose (m + 1)
      = (m + 1) * (2 * (2 * m + 1).choose m) := by rw [← hdbl]
    _ = 2 * ((2 * m + 1).choose (m + 1) * (m + 1)) := by rw [hsymm]; ring
    _ = 2 * ((2 * m + 1) * (2 * m).choose m) := by rw [← hstep]
    _ = 2 * (2 * m + 1) * (2 * m).choose m := by ring

/-- Squared integer upper bound on even central binomial coefficients:
$\binom{2m}{m}^2 (2m + 1) \le (2^{2m})^2$. -/
private lemma sq_choose_even_mul_le (m : ℕ) :
    ((2 * m).choose m) ^ 2 * (2 * m + 1) ≤ (2 ^ (2 * m)) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hpos : 0 < (m + 1) ^ 2 := by positivity
    refine Nat.le_of_mul_le_mul_left ?_ hpos
    have hrec := central_choose_recurrence m
    have h1 : (m + 1) ^ 2 * (((2 * (m + 1)).choose (m + 1)) ^ 2 * (2 * (m + 1) + 1)) =
        4 * (2 * m + 1) * (2 * m + 3) * (((2 * m).choose m) ^ 2 * (2 * m + 1)) := by
      have hsq : ((m + 1) * (2 * (m + 1)).choose (m + 1)) ^ 2 =
          (2 * (2 * m + 1) * (2 * m).choose m) ^ 2 := congrArg (· ^ 2) hrec
      nlinarith
    have h2 : 4 * (2 * m + 1) * (2 * m + 3) ≤ 16 * (m + 1) ^ 2 := by nlinarith
    have h3 : (m + 1) ^ 2 * (2 ^ (2 * (m + 1))) ^ 2 =
        16 * (m + 1) ^ 2 * (2 ^ (2 * m)) ^ 2 := by
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]
      ring
    calc (m + 1) ^ 2 * (((2 * (m + 1)).choose (m + 1)) ^ 2 * (2 * (m + 1) + 1))
        = 4 * (2 * m + 1) * (2 * m + 3) * (((2 * m).choose m) ^ 2 * (2 * m + 1)) := h1
      _ ≤ 4 * (2 * m + 1) * (2 * m + 3) * (2 ^ (2 * m)) ^ 2 := Nat.mul_le_mul_left _ ih
      _ ≤ 16 * (m + 1) ^ 2 * (2 ^ (2 * m)) ^ 2 := Nat.mul_le_mul_right _ h2
      _ = (m + 1) ^ 2 * (2 ^ (2 * (m + 1))) ^ 2 := h3.symm

/-- Squared integer upper bound on all middle binomial coefficients:
$\binom{\ell}{\lfloor \ell / 2 \rfloor}^2 (\ell + 1) \le (2^\ell)^2$. -/
private lemma sq_choose_half_mul_le (ℓ : ℕ) :
    (ℓ.choose (ℓ / 2)) ^ 2 * (ℓ + 1) ≤ (2 ^ ℓ) ^ 2 := by
  rcases Nat.even_or_odd' ℓ with ⟨m, rfl | rfl⟩
  · simpa [Nat.mul_div_cancel_left m (by omega : 0 < 2)] using sq_choose_even_mul_le m
  · have hdiv : (2 * m + 1) / 2 = m := by omega
    rw [hdiv]
    refine Nat.le_of_mul_le_mul_left ?_ (by omega : 0 < 4)
    have hdbl := two_mul_choose_odd m
    have heven := sq_choose_even_mul_le (m + 1)
    have h1 : 4 * (((2 * m + 1).choose m) ^ 2 * (2 * m + 1 + 1)) =
        ((2 * (m + 1)).choose (m + 1)) ^ 2 * (2 * m + 2) := by
      have hsq : (2 * (2 * m + 1).choose m) ^ 2 = ((2 * (m + 1)).choose (m + 1)) ^ 2 := by
        rw [show 2 * (m + 1) = 2 * m + 2 by omega, hdbl]
      nlinarith
    have h2 : 4 * (2 ^ (2 * m + 1)) ^ 2 = (2 ^ (2 * (m + 1))) ^ 2 := by
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, pow_succ]
      ring
    calc 4 * (((2 * m + 1).choose m) ^ 2 * (2 * m + 1 + 1))
        = ((2 * (m + 1)).choose (m + 1)) ^ 2 * (2 * m + 2) := h1
      _ ≤ ((2 * (m + 1)).choose (m + 1)) ^ 2 * (2 * (m + 1) + 1) :=
          Nat.mul_le_mul_left _ (by omega)
      _ ≤ (2 ^ (2 * (m + 1))) ^ 2 := heven
      _ = 4 * (2 ^ (2 * m + 1)) ^ 2 := h2.symm

/-- Elementary upper bound on middle binomial coefficients:
$\binom{\ell}{\lfloor \ell / 2 \rfloor} \le 2^\ell / \sqrt{\ell + 1}$. -/
theorem choose_half_le_two_pow_div_sqrt (ℓ : ℕ) :
    (ℓ.choose (ℓ / 2) : ℝ) ≤ (2 : ℝ) ^ ℓ / Real.sqrt ((ℓ : ℝ) + 1) := by
  have hpos : (0 : ℝ) < (ℓ : ℝ) + 1 := by positivity
  have hsqrt_pos : 0 < Real.sqrt ((ℓ : ℝ) + 1) := Real.sqrt_pos.mpr hpos
  rw [le_div_iff₀ hsqrt_pos]
  have hsqNat : ((ℓ.choose (ℓ / 2) : ℝ)) ^ 2 * ((ℓ : ℝ) + 1) ≤ ((2 : ℝ) ^ ℓ) ^ 2 := by
    exact_mod_cast sq_choose_half_mul_le ℓ
  have hsq : ((ℓ.choose (ℓ / 2) : ℝ) * Real.sqrt ((ℓ : ℝ) + 1)) ^ 2 ≤ ((2 : ℝ) ^ ℓ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hpos.le]
    exact hsqNat
  nlinarith [mul_nonneg (Nat.cast_nonneg (ℓ.choose (ℓ / 2))) hsqrt_pos.le,
    pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ℓ]

/-- Exponential growth lower bound on $2^{\ell^*(k)}$:
$k \sqrt{\ell^*(k) + 1} \le 2^{\ell^*(k)}$. -/
theorem two_pow_glppEllStar_ge (k : ℕ) :
    (k : ℝ) * Real.sqrt ((glppEllStar k : ℝ) + 1) ≤ (2 : ℝ) ^ glppEllStar k := by
  have hsqrt_pos : 0 < Real.sqrt ((glppEllStar k : ℝ) + 1) :=
    Real.sqrt_pos.mpr (by positivity)
  have hk : (k : ℝ) ≤ ((glppEllStar k).choose (glppEllStar k / 2) : ℝ) := by
    exact_mod_cast le_choose_half_glppEllStar k
  have hch : ((glppEllStar k).choose (glppEllStar k / 2) : ℝ) *
      Real.sqrt ((glppEllStar k : ℝ) + 1) ≤ (2 : ℝ) ^ glppEllStar k :=
    (le_div_iff₀ hsqrt_pos).mp (choose_half_le_two_pow_div_sqrt (glppEllStar k))
  exact (mul_le_mul_of_nonneg_right hk hsqrt_pos.le).trans hch

/-- The parameter $\ell^*(k)$ tends to infinity with $k$. -/
theorem glppEllStar_unbounded (M : ℕ) : ∃ K : ℕ, ∀ k ≥ K, M ≤ glppEllStar k := by
  refine ⟨2 ^ M, fun k hk ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have hch : k ≤ (glppEllStar k).choose (glppEllStar k / 2) := le_choose_half_glppEllStar k
  have hle_pow : (glppEllStar k).choose (glppEllStar k / 2) ≤ 2 ^ glppEllStar k := by
    have hsq := sq_choose_half_mul_le (glppEllStar k)
    have hsq' : ((glppEllStar k).choose (glppEllStar k / 2)) ^ 2 ≤ (2 ^ glppEllStar k) ^ 2 :=
      le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) hsq
    exact Nat.le_of_not_lt fun hgt ↦ not_lt_of_ge hsq' (Nat.pow_lt_pow_left hgt (by omega : 2 ≠ 0))
  have hpow_lt : 2 ^ glppEllStar k < 2 ^ M :=
    Nat.pow_lt_pow_right (by omega : 1 < 2) hlt
  omega

/-- The Gerbner–Lemons–Palmer–Patkós–Szécsi (GLPP) conjecture: for all $k \ge 2$ and
$n \ge \ell^*(k)$, $\pi(n, k) \le 2^{k(n - \ell^*(k))}$. -/
def GLPPConjecture : Prop :=
  ∀ n k : ℕ, 2 ≤ k → glppEllStar k ≤ n →
    maxCrossSpernerProd n k ≤ 2 ^ (k * (n - glppEllStar k))

/-- Definitional unfolding of `GLPPConjecture`. -/
lemma glppConjecture_def :
    GLPPConjecture ↔
      ∀ n k : ℕ, 2 ≤ k → glppEllStar k ≤ n →
        maxCrossSpernerProd n k ≤ 2 ^ (k * (n - glppEllStar k)) :=
  Iff.rfl

/-- Concrete counterexample to the GLPP conjecture at $(n, k) = (8, 4)$:
$2^{4(8 - \ell^*(4))} = 2^{16} = 65536 < 531441 = 27^4 \le \pi(8, 4)$. -/
theorem glpp_counterexample_four_eight :
    2 ^ (4 * (8 - glppEllStar 4)) < maxCrossSpernerProd 8 4 := by
  rw [glppEllStar_four]
  have hlb := maxCrossSpernerProd_ge_of_pow_two (n := 8) (r := 2) (by omega) (by norm_num)
  have h4 : (2 ^ 2 : ℕ) = 4 := rfl
  rw [h4] at hlb
  have hR : ((2 ^ (4 * (8 - 4)) : ℕ) : ℝ) < (maxCrossSpernerProd 8 4 : ℝ) := by
    have hnum : ((2 ^ (4 * (8 - 4)) : ℕ) : ℝ) <
        (((1 / ((4 : ℕ) : ℝ)) * (1 - 1 / ((4 : ℕ) : ℝ)) ^ (4 - 1)) ^ 4) *
          (2 : ℝ) ^ (4 * 8) := by
      norm_num
    exact hnum.trans_le hlb
  exact_mod_cast hR

/-- Refutation of the GLPP conjecture. -/
theorem not_glppConjecture : ¬ GLPPConjecture := by
  intro h
  rw [glppConjecture_def] at h
  have hle := h 8 4 (by omega) (by rw [glppEllStar_four]; omega)
  exact not_le_of_gt glpp_counterexample_four_eight hle

/-- Exponential disproof of the GLPP conjecture: for every $C \in \mathbb{R}$, for all
sufficiently large $k$ and all sufficiently large $n$ (depending on $k$),
$\ell^*(k) \le n$ and $C^k \cdot 2^{k(n - \ell^*(k))} \le \pi(n, k)$. -/
theorem maxCrossSpernerProd_exponentially_gt_glpp (C : ℝ) :
    ∃ K : ℕ, ∀ k ≥ K, ∃ N : ℕ, ∀ n ≥ N,
      glppEllStar k ≤ n ∧
        C ^ k * ((2 ^ (k * (n - glppEllStar k)) : ℕ) : ℝ) ≤ (maxCrossSpernerProd n k : ℝ) := by
  obtain ⟨M₀, hM₀⟩ := exists_nat_ge ((Real.exp 1 * |C|) ^ 2)
  obtain ⟨K₀, hK₀⟩ := glppEllStar_unbounded M₀
  refine ⟨max K₀ 2, fun k hk ↦ ?_⟩
  have hkK₀ : K₀ ≤ k := (le_max_left K₀ 2).trans hk
  have hk2 : 2 ≤ k := (le_max_right K₀ 2).trans hk
  obtain ⟨N₀, hN₀⟩ := maxCrossSpernerProd_ge_exp_eventually hk2
  refine ⟨max N₀ (glppEllStar k), fun n hn ↦ ?_⟩
  have hnN₀ : N₀ ≤ n := (le_max_left N₀ (glppEllStar k)).trans hn
  have hℓn : glppEllStar k ≤ n := (le_max_right N₀ (glppEllStar k)).trans hn
  refine ⟨hℓn, ?_⟩
  set ℓ := glppEllStar k
  have hM₀ℓ : M₀ ≤ ℓ := hK₀ k hkK₀
  have hsqrt_ge : Real.exp 1 * |C| ≤ Real.sqrt ((ℓ : ℝ) + 1) := by
    refine Real.le_sqrt_of_sq_le ?_
    have hM₀R : (M₀ : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hM₀ℓ
    linarith
  have hkR_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hexp_pos : 0 < Real.exp 1 * (k : ℝ) := mul_pos (Real.exp_pos 1) hkR_pos
  have hratio : |C| * (Real.exp 1 * (k : ℝ)) ≤ (2 : ℝ) ^ ℓ := by
    calc |C| * (Real.exp 1 * (k : ℝ))
        = (k : ℝ) * (Real.exp 1 * |C|) := by ring
      _ ≤ (k : ℝ) * Real.sqrt ((ℓ : ℝ) + 1) := mul_le_mul_of_nonneg_left hsqrt_ge hkR_pos.le
      _ ≤ (2 : ℝ) ^ ℓ := two_pow_glppEllStar_ge k
  have hbase : |C| * (2 : ℝ) ^ (n - ℓ) ≤ (2 : ℝ) ^ n / (Real.exp 1 * (k : ℝ)) := by
    rw [le_div_iff₀ hexp_pos]
    have hmul_pow : (2 : ℝ) ^ (n - ℓ) * (2 : ℝ) ^ ℓ = (2 : ℝ) ^ n := by
      rw [← pow_add, Nat.sub_add_cancel hℓn]
    calc |C| * (2 : ℝ) ^ (n - ℓ) * (Real.exp 1 * (k : ℝ))
        = (|C| * (Real.exp 1 * (k : ℝ))) * (2 : ℝ) ^ (n - ℓ) := by ring
      _ ≤ (2 : ℝ) ^ ℓ * (2 : ℝ) ^ (n - ℓ) := mul_le_mul_of_nonneg_right hratio (by positivity)
      _ = (2 : ℝ) ^ n := by rw [mul_comm, hmul_pow]
  have hpow_le : (|C| * (2 : ℝ) ^ (n - ℓ)) ^ k ≤
      ((2 : ℝ) ^ n / (Real.exp 1 * (k : ℝ))) ^ k :=
    pow_le_pow_left₀ (by positivity) hbase k
  have hcast : ((2 ^ (k * (n - ℓ)) : ℕ) : ℝ) = ((2 : ℝ) ^ (n - ℓ)) ^ k := by
    rw [Nat.cast_pow, Nat.cast_ofNat, mul_comm k (n - ℓ), pow_mul]
  have hC_le : C ^ k ≤ |C| ^ k := by
    rw [← abs_pow]
    exact le_abs_self (C ^ k)
  calc C ^ k * ((2 ^ (k * (n - ℓ)) : ℕ) : ℝ)
      ≤ |C| ^ k * ((2 ^ (k * (n - ℓ)) : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right hC_le (Nat.cast_nonneg _)
    _ = (|C| * (2 : ℝ) ^ (n - ℓ)) ^ k := by rw [hcast, mul_pow]
    _ ≤ ((2 : ℝ) ^ n / (Real.exp 1 * (k : ℝ))) ^ k := hpow_le
    _ ≤ (maxCrossSpernerProd n k : ℝ) := hN₀ n hnN₀

end ConjectureDisproof

end Papers.arxiv_2302_02516
