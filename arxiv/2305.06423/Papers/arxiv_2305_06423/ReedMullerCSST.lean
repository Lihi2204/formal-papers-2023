module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emma Andrade, Jessalyn Bolkema, Thomas
   Dexter, Harrison Eggers, Victoria Luongo, Felice Manganiello, Luke Szramowski, "CSS-T Codes
   from Reed Muller Codes", arXiv:2305.06423 (v2), https://arxiv.org/abs/2305.06423, DOI:
   https://doi.org/10.1109/JSAIT.2025.3583217. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_06423.ReedMullerBounds

import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# CSS-T Codes from Binary Reed–Muller Codes

Formalization of the second half of Section 4 (`\label{s:CSS-T-RM}`, lines 284–351 of
`main-3.tex`) of Andrade et al., *CSS-T Codes From Reed Muller Codes* (`arXiv:2305.06423v2`),
under standard Lean axioms. (Corollary 7 and Lemma 8 `\label{l:rate}` are formalized in
`Papers.arxiv_2305_06423.ReedMullerBounds`.)

## Main declarations

* `Papers.arxiv_2305_06423.isCSSTPair_rmCode_iff`,
  `Papers.arxiv_2305_06423.isCSSTCode_rmCode_iff`, and
  `Papers.arxiv_2305_06423.isCSSTPair_rmCode_full_iff` (Theorem 13): for
  $C_1 = \mathrm{RM}(\lfloor(m-1)/2\rfloor - t, m)$ and $C_2 = \mathrm{RM}(r_2, m)$,
  $\mathrm{CSS}(C_1, C_2)$ is a CSS-T code if and only if $r_2 \le 2t + 1$ for $m$ even or
  $r_2 \le 2t$ for $m$ odd.
* `Papers.arxiv_2305_06423.csst_rmCode_family_params`,
  `Papers.arxiv_2305_06423.csst_rmCode_family_params_eq`,
  `Papers.arxiv_2305_06423.csst_rmCode_family_isNonDegenerate`,
  `Papers.arxiv_2305_06423.eventually_cssPair_rmCode_of_tendsto_real`,
  `Papers.arxiv_2305_06423.tendsto_cssRate_csst_rmCode_of_tendsto_real`,
  `Papers.arxiv_2305_06423.tendsto_cssRate_csst_rmCode_of_tendsto_real_of_forall`,
  `Papers.arxiv_2305_06423.tendsto_cssRate_csst_rmCode_of_tendsto_atTop`, and
  `tendsto_cssRate_csst_rmCode_of_tendsto_atTop_of_forall` (Theorem 14): parameters,
  non-degeneracy, exact minimum distance $2^{r_2(m)+1}$
  for $r_2(m) < r_1(m)$, and asymptotic rate $\Phi(-2c) \in (0, 1/2]$ (or $0$ when
  $t(m)/\sqrt{m} \to \infty$).

## Source correspondence

* Section 4 (`main-3.tex`, lines 284–351): Theorem 13 (`\label{t:css-t}`, lines 284–319) and
  Theorem 14 (`\label{t:css-t-family}`, lines 324–351).

## Formalization notes

In Theorem 14 (`\label{t:css-t-family}`, `main-3.tex` lines 326 and 335), the number of logical
qubits of $\mathrm{CSS}(C_1(m), C_2(m))$ is written as $\lfloor(m-1)/2\rfloor - t(m) - r_2(m)$
(the difference of polynomial degrees) rather than
$\dim C_1(m) - \dim C_2(m) = \sum_{i = r_2(m) + 1}^{\lfloor(m-1)/2\rfloor - t(m)} \binom{m}{i}$.
`Papers.arxiv_2305_06423.csst_rmCode_family_params` records the exact logical qubit count; see
`Papers/arxiv_2305_06423/README.md` (`## Formalization Notes`) and
`Papers/arxiv_2305_06423/Examples.lean`.
-/

public section

namespace Papers.arxiv_2305_06423

open Filter Matrix Module Submodule TauCeti
open scoped Topology

section CompleteCharacterization

private theorem parity_gap_eq (m : ℕ) (hm : 1 ≤ m) (t : ℤ) :
    ((m : ℤ) - 1) - 2 * (((m : ℤ) - 1) / 2 - t) =
      if Even m then 2 * t + 1 else 2 * t := by
  split_ifs with hev
  · obtain ⟨h, rfl⟩ := hev
    omega
  · rw [Nat.not_even_iff_odd] at hev
    obtain ⟨h, rfl⟩ := hev
    omega

private theorem monomialFun_mul_eq_union {m : ℕ} (A B : Finset (Fin m)) (v : Fin m → ZMod 2) :
    TauCeti.monomialFun (ZMod 2) (fun j ↦ if j ∈ A then 1 else 0) v *
      TauCeti.monomialFun (ZMod 2) (fun j ↦ if j ∈ B then 1 else 0) v =
      TauCeti.monomialFun (ZMod 2) (fun j ↦ if j ∈ A ∪ B then 1 else 0) v := by
  simp only [TauCeti.monomialFun_apply, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  by_cases hjA : j ∈ A <;> by_cases hjB : j ∈ B
  · simp only [hjA, hjB, Finset.mem_union, or_self, ↓reduceIte, pow_one]
    generalize v j = a
    fin_cases a <;> rfl
  · simp only [hjA, hjB, Finset.mem_union, or_false, ↓reduceIte, pow_one, pow_zero, mul_one]
  · simp only [hjA, hjB, Finset.mem_union, false_or, ↓reduceIte, pow_zero, pow_one, one_mul]
  · simp only [hjA, hjB, Finset.mem_union, or_self, ↓reduceIte, pow_zero, mul_one]

private theorem exists_union_card_eq_min {m r₁ r₂ : ℕ} (hr₁ : r₁ ≤ m) (hr₂ : r₂ ≤ m) :
    ∃ A B : Finset (Fin m), A.card = r₂ ∧ B.card = r₁ ∧ (A ∪ B).card = min (r₁ + r₂) m := by
  by_cases hsum : r₁ + r₂ ≤ m
  · let A : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ j.1 < r₂
    let B : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ r₂ ≤ j.1 ∧ j.1 < r₂ + r₁
    have hA_card : A.card = r₂ := by
      rw [Finset.card_eq_of_bijective (f := fun (i : ℕ) (hi : i < r₂) ↦ (⟨i, by omega⟩ : Fin m))]
      · intro x hx
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact ⟨x.1, hx, rfl⟩
      · intro i hi
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hi
      · intro i j hi hj hij
        exact congrArg Fin.val hij
    have hB_card : B.card = r₁ := by
      rw [Finset.card_eq_of_bijective (f := fun (i : ℕ) (hi : i < r₁) ↦
          (⟨r₂ + i, by omega⟩ : Fin m))]
      · intro x hx
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        refine ⟨x.1 - r₂, by omega, Fin.ext ?_⟩
        dsimp
        omega
      · intro i hi
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · intro i j hi hj hij
        have := congrArg Fin.val hij
        dsimp at this
        omega
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hxA hxB
      omega
    refine ⟨A, B, hA_card, hB_card, ?_⟩
    rw [Finset.card_union_of_disjoint hdisj, hA_card, hB_card, Nat.min_eq_left hsum]
    omega
  · let A : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ j.1 < r₂
    let B : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ m - r₁ ≤ j.1
    have hA_card : A.card = r₂ := by
      rw [Finset.card_eq_of_bijective (f := fun (i : ℕ) (hi : i < r₂) ↦ (⟨i, by omega⟩ : Fin m))]
      · intro x hx
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact ⟨x.1, hx, rfl⟩
      · intro i hi
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hi
      · intro i j hi hj hij
        exact congrArg Fin.val hij
    have hB_card : B.card = r₁ := by
      rw [Finset.card_eq_of_bijective (f := fun (i : ℕ) (hi : i < r₁) ↦
          (⟨m - r₁ + i, by omega⟩ : Fin m))]
      · intro x hx
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        refine ⟨x.1 - (m - r₁), by omega, Fin.ext ?_⟩
        dsimp
        omega
      · intro i hi
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · intro i j hi hj hij
        have := congrArg Fin.val hij
        dsimp at this
        omega
    have huniv : A ∪ B = Finset.univ := by
      ext x
      simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      omega
    refine ⟨A, B, hA_card, hB_card, ?_⟩
    rw [huniv, Finset.card_univ, Fintype.card_fin, Nat.min_eq_right (by omega)]

/-- Theorem 13: for $C_1 = \mathrm{RM}(\lfloor(m-1)/2\rfloor - t, m)$ and
$C_2 = \mathrm{RM}(r_2, m)$ with $r_2 \le r_1$, $(C_1, C_2)$ is a CSS-T pair if and only if
$r_2 \le 2t + 1$ for $m$ even, or $r_2 \le 2t$ for $m$ odd. -/
theorem isCSSTPair_rmCode_iff {m : ℕ} (hm : 1 ≤ m) (t : ℤ) (r₂ : ℕ)
    (hr₁_nonneg : 0 ≤ ((m : ℤ) - 1) / 2 - t)
    (hr₂_le : r₂ ≤ (((m : ℤ) - 1) / 2 - t).toNat) :
    IsCSSTPair (rmCode (((m : ℤ) - 1) / 2 - t).toNat m) (rmCode r₂ m) ↔
      if Even m then (r₂ : ℤ) ≤ 2 * t + 1 else (r₂ : ℤ) ≤ 2 * t := by
  let r₁ : ℕ := (((m : ℤ) - 1) / 2 - t).toNat
  have hr₁_cast : (r₁ : ℤ) = ((m : ℤ) - 1) / 2 - t := Int.toNat_of_nonneg hr₁_nonneg
  have hgap : ((m : ℤ) - 1) - 2 * (r₁ : ℤ) =
      if Even m then 2 * t + 1 else 2 * t := by
    rw [hr₁_cast]
    exact parity_gap_eq m hm t
  have hpair : CSSPair (rmCode r₁ m) (rmCode r₂ m) := rmCode_mono hr₂_le m
  constructor
  · intro hcsst
    have hr₁_le : r₁ ≤ m := by
      have h := (cssRate_rmCode_le_half hpair hcsst).2.1
      omega
    have hmul := (isCSSTPair_iff_mul_mem_euclideanDual hpair).mp hcsst
    by_contra hnot
    have hlt_int : (m : ℤ) - 1 - 2 * (r₁ : ℤ) < (r₂ : ℤ) := by
      by_cases hev : Even m
      · simp only [hev, ↓reduceIte] at hgap hnot
        omega
      · simp only [hev, ↓reduceIte] at hgap hnot
        omega
    obtain ⟨A, B, hA_card, hB_card, hAB_card⟩ :=
      exists_union_card_eq_min hr₁_le (hr₂_le.trans hr₁_le)
    change B.card = r₁ at hB_card
    change (A ∪ B).card = min (r₁ + r₂) m at hAB_card
    let x : (Fin m → ZMod 2) → ZMod 2 :=
      TauCeti.monomialFun (ZMod 2) (fun j ↦ if j ∈ A then 1 else 0)
    let y : (Fin m → ZMod 2) → ZMod 2 :=
      TauCeti.monomialFun (ZMod 2) (fun j ↦ if j ∈ B then 1 else 0)
    have hx_mem : x ∈ rmCode r₂ m := by
      rw [rmCode_def]
      refine TauCeti.monomialFun_mem_reedMullerCode_of_sum_le (ZMod 2) ?_
      simp only [Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter, Finset.univ_inter,
        hA_card, le_rfl]
    have hy_mem : y ∈ rmCode r₁ m := by
      rw [rmCode_def]
      refine TauCeti.monomialFun_mem_reedMullerCode_of_sum_le (ZMod 2) ?_
      simp only [Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter, Finset.univ_inter,
        hB_card, le_rfl]
    have hxy_eq : (fun v ↦ x v * y v) =
        TauCeti.monomialFun (ZMod 2) (fun j ↦ if j ∈ A ∪ B then 1 else 0) := by
      ext v
      exact monomialFun_mul_eq_union A B v
    have hxy_dual :
        TauCeti.monomialFun (ZMod 2) (fun j ↦ if j ∈ A ∪ B then 1 else 0) ∈
          (rmCode r₁ m).euclideanDual := by
      rw [← hxy_eq]
      exact hmul x hx_mem y hy_mem
    let d : ℕ := min (r₁ + r₂) m
    let T : Finset (Fin m) := Finset.univ \ (A ∪ B)
    let w : (Fin m → ZMod 2) → ZMod 2 :=
      TauCeti.flatIndicator (ZMod 2) (TauCeti.coordZeroFlat T : Set (Fin m → ZMod 2))
    have hT_card : T.card = m - d := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hAB_card]
    have hd_le : d ≤ m := Nat.min_le_right _ _
    have hd_gt : m - 1 - r₁ < d := Nat.lt_min.mpr ⟨by omega, by omega⟩
    have hsub_le : m - (m - T.card) ≤ r₁ := by
      rw [hT_card]
      omega
    have hw_mem : w ∈ rmCode r₁ m := by
      rw [rmCode_def]
      refine TauCeti.flatIndicator_mem_reedMullerCode_of_finrank_le
        (TauCeti.coordAffineSubspace_nonempty T 0) ?_
      rw [TauCeti.finrank_direction_coordZeroFlat]
      exact Int.ofNat_le.mpr hsub_le
    have hdot_zero :
        TauCeti.monomialFun (ZMod 2) (fun j ↦ if j ∈ A ∪ B then 1 else 0) ⬝ᵥ w = 0 := by
      rw [dotProduct_comm]
      exact Submodule.mem_euclideanDual.mp hxy_dual w hw_mem
    have hdot_one :
        TauCeti.monomialFun (ZMod 2) (fun j ↦ if j ∈ A ∪ B then 1 else 0) ⬝ᵥ w = 1 := by
      rw [TauCeti.dotProduct_monomialFun_coordZeroFlat (A ∪ B) T]
      have hcond : Disjoint (A ∪ B) T ∧ (A ∪ B) ∪ T = Finset.univ :=
        ⟨Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ _)⟩
      simp [hcond]
    rw [hdot_zero] at hdot_one
    exact zero_ne_one hdot_one
  · intro hbound
    rw [isCSSTPair_iff_mul_mem_euclideanDual hpair]
    intro x hx y hy
    have hle_int : (r₂ : ℤ) ≤ (m : ℤ) - 1 - 2 * (r₁ : ℤ) := by
      rw [hgap]
      split_ifs at hbound ⊢ <;> omega
    have hr₁_lt : r₁ < m := by omega
    rw [euclideanDual_rmCode hr₁_lt]
    obtain ⟨p, hp_deg, rfl⟩ := mem_rmCode_iff_exists_totalDegree_le.mp hx
    obtain ⟨q, hq_deg, rfl⟩ := mem_rmCode_iff_exists_totalDegree_le.mp hy
    have hmul_eval :
        (fun v ↦ evalFuncLinearMap (ZMod 2) m p v * evalFuncLinearMap (ZMod 2) m q v) =
          evalFuncLinearMap (ZMod 2) m (p * q) := by
      ext v
      simp [TauCeti.evalFuncLinearMap_apply]
    rw [hmul_eval, mem_rmCode_iff_exists_totalDegree_le]
    refine ⟨p * q, ?_, rfl⟩
    exact (MvPolynomial.totalDegree_mul p q).trans (by omega)

/-- Quantum-code formulation of Theorem 13:
`IsCSSTCode (cssCodeOfPair (rmCode_mono hr₂_le m))` holds if and only if $r_2 \le 2t + 1$ for
$m$ even or $r_2 \le 2t$ for $m$ odd. -/
theorem isCSSTCode_rmCode_iff {m : ℕ} (hm : 1 ≤ m) (t : ℤ) (r₂ : ℕ)
    (hr₁_nonneg : 0 ≤ ((m : ℤ) - 1) / 2 - t)
    (hr₂_le : r₂ ≤ (((m : ℤ) - 1) / 2 - t).toNat) :
    IsCSSTCode (cssCodeOfPair (rmCode_mono hr₂_le m)) ↔
      if Even m then (r₂ : ℤ) ≤ 2 * t + 1 else (r₂ : ℤ) ≤ 2 * t := by
  let h : CSSPair (rmCode (((m : ℤ) - 1) / 2 - t).toNat m) (rmCode r₂ m) := rmCode_mono hr₂_le m
  change IsCSSTCode (cssCodeOfPair h) ↔ _
  rw [isCSSTCode_cssCodeOfPair_iff]
  exact isCSSTPair_rmCode_iff hm t r₂ hr₁_nonneg hr₂_le

/-- Full characterization of when `(rmCode r₁ m, rmCode r₂ m)` is a CSS-T pair without
assuming `r₂ ≤ r₁` a priori. -/
theorem isCSSTPair_rmCode_full_iff {m : ℕ} (hm : 1 ≤ m) (t : ℤ) (r₂ : ℕ)
    (hr₁_nonneg : 0 ≤ ((m : ℤ) - 1) / 2 - t) :
    IsCSSTPair (rmCode (((m : ℤ) - 1) / 2 - t).toNat m) (rmCode r₂ m) ↔
      r₂ ≤ (((m : ℤ) - 1) / 2 - t).toNat ∧
        if Even m then (r₂ : ℤ) ≤ 2 * t + 1 else (r₂ : ℤ) ≤ 2 * t := by
  constructor
  · intro hcsst
    have hr₁_lt : (((m : ℤ) - 1) / 2 - t).toNat < m := by
      have h := (cssRate_rmCode_le_half hcsst.1 hcsst).2.1
      omega
    have hr₂_m : r₂ ≤ m := by
      by_contra hnot
      have htop2 : rmCode r₂ m = ⊤ := rmCode_eq_top_of_le (by omega)
      have htop1 : rmCode (((m : ℤ) - 1) / 2 - t).toNat m = ⊤ :=
        eq_top_iff.mpr (htop2 ▸ hcsst.1)
      have hm_le := lt_of_rmCode_eq_top htop1
      omega
    have hr₂_le : r₂ ≤ (((m : ℤ) - 1) / 2 - t).toNat :=
      le_of_rmCode_le hr₂_m hcsst.1
    exact ⟨hr₂_le, (isCSSTPair_rmCode_iff hm t r₂ hr₁_nonneg hr₂_le).mp hcsst⟩
  · rintro ⟨hr₂_le, hbound⟩
    exact (isCSSTPair_rmCode_iff hm t r₂ hr₁_nonneg hr₂_le).mpr hbound

end CompleteCharacterization

section MainFamilyTheorem

/-- Per-block-length parameters of the Reed–Muller CSS-T family in Theorem 14: for $C_1 =
\mathrm{RM}(r_1, m)$ with
$r_1 = \lfloor(m-1)/2\rfloor - t$ and $C_2 = \mathrm{RM}(r_2, m)$ satisfying
$r_2 \le 2t + 1$ ($m$ even) or $r_2 \le 2t$ ($m$ odd) and $r_2 \le r_1$,
$\mathrm{CSS}(C_1, C_2)$ is a CSS-T code with $\sum_{i = r_2 + 1}^{r_1} \binom{m}{i}$ logical
qubits and minimum distance equal to $2^{r_2 + 1}$ (in particular $\ge 2^{r_2 + 1}$) whenever
$r_2 < r_1$. -/
theorem csst_rmCode_family_params {m : ℕ} (hm : 1 ≤ m) (t : ℤ) (r₂ : ℕ)
    (hr₁_nonneg : 0 ≤ ((m : ℤ) - 1) / 2 - t)
    (hr₂_le : r₂ ≤ (((m : ℤ) - 1) / 2 - t).toNat)
    (hbound : if Even m then (r₂ : ℤ) ≤ 2 * t + 1 else (r₂ : ℤ) ≤ 2 * t) :
    IsCSSTCode (cssCodeOfPair (rmCode_mono hr₂_le m)) ∧
      (cssCodeOfPair (rmCode_mono hr₂_le m)).logicalQubits =
        ∑ i ∈ Finset.Ioc r₂ (((m : ℤ) - 1) / 2 - t).toNat, m.choose i ∧
      (r₂ < (((m : ℤ) - 1) / 2 - t).toNat →
        (cssCodeOfPair (rmCode_mono hr₂_le m)).minDist = 2 ^ (r₂ + 1)) := by
  let r₁ : ℕ := (((m : ℤ) - 1) / 2 - t).toNat
  let h : CSSPair (rmCode r₁ m) (rmCode r₂ m) := rmCode_mono hr₂_le m
  change IsCSSTCode (cssCodeOfPair h) ∧
    (cssCodeOfPair h).logicalQubits = ∑ i ∈ Finset.Ioc r₂ r₁, m.choose i ∧
    (r₂ < r₁ → (cssCodeOfPair h).minDist = 2 ^ (r₂ + 1))
  have hcsst : IsCSSTCode (cssCodeOfPair h) :=
    (isCSSTCode_rmCode_iff hm t r₂ hr₁_nonneg hr₂_le).mpr hbound
  have hr₁_le : r₁ ≤ m := by
    have h1 := (cssRate_rmCode_le_half h ((isCSSTCode_cssCodeOfPair_iff h).mp hcsst)).2.1
    omega
  have hq : (cssCodeOfPair h).logicalQubits = ∑ i ∈ Finset.Ioc r₂ r₁, m.choose i := by
    rw [cssCodeOfPair_logicalQubits, finrank_rmCode, finrank_rmCode]
    have hsub : Finset.range (r₂ + 1) ⊆ Finset.range (r₁ + 1) :=
      Finset.range_mono (Nat.succ_le_succ hr₂_le)
    have hdiff : Finset.range (r₁ + 1) \ Finset.range (r₂ + 1) = Finset.Ioc r₂ r₁ := by
      ext i
      simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Ioc]
      omega
    have hsum := Finset.sum_sdiff (f := fun i ↦ m.choose i) hsub
    rw [hdiff] at hsum
    omega
  refine ⟨hcsst, hq, fun hlt ↦ ?_⟩
  have hr₁_cast : (r₁ : ℤ) = ((m : ℤ) - 1) / 2 - t := Int.toNat_of_nonneg hr₁_nonneg
  have hgap : ((m : ℤ) - 1) - 2 * (r₁ : ℤ) = if Even m then 2 * t + 1 else 2 * t := by
    rw [hr₁_cast]
    exact parity_gap_eq m hm t
  have hr₂_sum : r₁ + r₂ ≤ m - 1 - r₁ := by
    have : (r₂ : ℤ) ≤ (m : ℤ) - 1 - 2 * (r₁ : ℤ) := by
      rw [hgap]
      split_ifs at hbound ⊢ <;> omega
    omega
  rw [cssCodeOfPair_rmCode_minDist_eq hr₁_le hlt h, min_eq_right]
  exact Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega)

/-- Non-degeneracy and minimum-distance lower bound `2 ^ (r₂ + 1) ≤ minDist` for Theorem 14
(`\label{t:css-t-family}`, matching `main-3.tex:326`) when `r₂ < r₁`. -/
theorem csst_rmCode_family_isNonDegenerate {m : ℕ} (hm : 1 ≤ m) (t : ℤ) (r₂ : ℕ)
    (hr₁_nonneg : 0 ≤ ((m : ℤ) - 1) / 2 - t)
    (hr₂_le : r₂ ≤ (((m : ℤ) - 1) / 2 - t).toNat)
    (hbound : if Even m then (r₂ : ℤ) ≤ 2 * t + 1 else (r₂ : ℤ) ≤ 2 * t) :
    IsNonDegenerateCSS (cssCodeOfPair (rmCode_mono hr₂_le m)) ∧
      (r₂ < (((m : ℤ) - 1) / 2 - t).toNat →
        2 ^ (r₂ + 1) ≤ (cssCodeOfPair (rmCode_mono hr₂_le m)).minDist) :=
  ⟨isNonDegenerateCSS_cssCodeOfPair_rmCode (rmCode_mono hr₂_le m),
    fun hlt ↦ ((csst_rmCode_family_params hm t r₂ hr₁_nonneg hr₂_le hbound).2.2 hlt).ge⟩

/-- Degenerate equality case of the Reed–Muller CSS-T family parameters: when
`r₂ = ⌊(m - 1) / 2⌋ - t`, the resulting CSS-T code encodes `0` logical qubits and has
minimum distance `0`. -/
theorem csst_rmCode_family_params_eq {m : ℕ} (hm : 1 ≤ m) (t : ℤ) (r₂ : ℕ)
    (hr₁_nonneg : 0 ≤ ((m : ℤ) - 1) / 2 - t)
    (hr₂_eq : r₂ = (((m : ℤ) - 1) / 2 - t).toNat)
    (hbound : if Even m then (r₂ : ℤ) ≤ 2 * t + 1 else (r₂ : ℤ) ≤ 2 * t) :
    IsCSSTCode (cssCodeOfPair (rmCode_mono hr₂_eq.le m)) ∧
      (cssCodeOfPair (rmCode_mono hr₂_eq.le m)).logicalQubits = 0 ∧
      (cssCodeOfPair (rmCode_mono hr₂_eq.le m)).minDist = 0 := by
  let r₁ : ℕ := (((m : ℤ) - 1) / 2 - t).toNat
  let h : CSSPair (rmCode r₁ m) (rmCode r₂ m) := rmCode_mono hr₂_eq.le m
  change IsCSSTCode (cssCodeOfPair h) ∧
    (cssCodeOfPair h).logicalQubits = 0 ∧ (cssCodeOfPair h).minDist = 0
  refine ⟨(csst_rmCode_family_params hm t r₂ hr₁_nonneg hr₂_eq.le hbound).1, ?_, ?_⟩
  · rw [cssCodeOfPair_logicalQubits, hr₂_eq, Nat.sub_self]
  · rw [CSSCode.minDist_def, CSSCode.distX_def]
    have hempty :
        {d : ℕ | ∃ x ∈ (cssCodeOfPair h).codeX,
          x ∉ (cssCodeOfPair h).stabX ∧ hammingNorm x = d} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨x, hx, hxS, _⟩ ↦ ?_
      rw [cssCodeOfPair_codeX] at hx
      rw [cssCodeOfPair_stabX, hr₂_eq] at hxS
      exact hxS hx
    rw [hempty, Nat.sInf_empty, min_eq_left (Nat.zero_le _)]

/-- When `t(m) / √m → c ≥ 0` and `r₂(m)` eventually satisfies the CSS-T degree bound,
`r₁(m) = ⌊(m - 1) / 2⌋ - t(m)` is eventually nonnegative and strictly exceeds `r₂(m)`,
so `(rmCode r₁(m) m, rmCode r₂(m) m)` is eventually a CSS pair. -/
theorem eventually_cssPair_rmCode_of_tendsto_real {t : ℕ → ℤ} {r₂ : ℕ → ℕ} {c : ℝ} (hc0 : 0 ≤ c)
    (ht : Tendsto (fun m : ℕ ↦ (t m : ℝ) / Real.sqrt (m : ℝ)) atTop (nhds c))
    (hbound : ∀ᶠ m : ℕ in atTop,
      if Even m then (r₂ m : ℤ) ≤ 2 * t m + 1 else (r₂ m : ℤ) ≤ 2 * t m) :
    ∀ᶠ m : ℕ in atTop,
      0 ≤ ((m : ℤ) - 1) / 2 - t m ∧
        r₂ m < (((m : ℤ) - 1) / 2 - t m).toNat ∧
        CSSPair (rmCode (((m : ℤ) - 1) / 2 - t m).toNat m) (rmCode (r₂ m) m) := by
  let B : ℝ := c + 1
  have hB_ge : 1 ≤ B := by linarith
  have ht_lt : ∀ᶠ m : ℕ in atTop, (t m : ℝ) / Real.sqrt (m : ℝ) < B :=
    ht.eventually (gt_mem_nhds (by linarith))
  have hm_ge : ∀ᶠ m : ℕ in atTop, (6 * B + 6) ^ 2 ≤ (m : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop ((6 * B + 6) ^ 2)
  filter_upwards [eventually_ge_atTop 1, ht_lt, hm_ge, hbound] with m hm htd hmsq hb
  have hsq_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
  have hsq_ge : 6 * B + 6 ≤ Real.sqrt (m : ℝ) := Real.le_sqrt_of_sq_le hmsq
  have h1 : 1 ≤ Real.sqrt (m : ℝ) := by linarith
  have ht_le : (t m : ℝ) ≤ B * Real.sqrt (m : ℝ) := ((div_lt_iff₀ hsq_pos).mp htd).le
  have hsq_mul : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg m)
  have h6t : 6 * (t m : ℝ) + 4 ≤ (m : ℝ) - 2 := by nlinarith
  have hm_div : ((m : ℝ) - 2) ≤ 2 * ((((m : ℤ) - 1) / 2 : ℤ) : ℝ) := by
    have : (m : ℤ) - 2 ≤ 2 * (((m : ℤ) - 1) / 2) := by omega
    exact_mod_cast this
  have h3t_real : ((3 * t m + 2 : ℤ) : ℝ) ≤ ((((m : ℤ) - 1) / 2 : ℤ) : ℝ) := by
    push_cast; linarith
  have h3t : 3 * t m + 2 ≤ ((m : ℤ) - 1) / 2 := Int.cast_le.mp h3t_real
  have ht0 : 0 ≤ t m := by split_ifs at hb <;> omega
  have hr₂_le_int : (r₂ m : ℤ) ≤ 2 * t m + 1 := by split_ifs at hb <;> omega
  have hr₁_nn : 0 ≤ ((m : ℤ) - 1) / 2 - t m := by omega
  have hr₂_lt : r₂ m < (((m : ℤ) - 1) / 2 - t m).toNat := by omega
  exact ⟨hr₁_nn, hr₂_lt, rmCode_mono hr₂_lt.le m⟩

private theorem eventually_csst_rmCode_family_params {t : ℕ → ℤ} {r₂ : ℕ → ℕ}
    (hr₁_nonneg : ∀ᶠ m : ℕ in atTop, 0 ≤ ((m : ℤ) - 1) / 2 - t m)
    (hbound : ∀ᶠ m : ℕ in atTop,
      if Even m then (r₂ m : ℤ) ≤ 2 * t m + 1 else (r₂ m : ℤ) ≤ 2 * t m)
    (h : ∀ᶠ m : ℕ in atTop,
      CSSPair (rmCode (((m : ℤ) - 1) / 2 - t m).toNat m) (rmCode (r₂ m) m)) :
    ∀ᶠ m : ℕ in atTop,
      ∃ hm : CSSPair (rmCode (((m : ℤ) - 1) / 2 - t m).toNat m) (rmCode (r₂ m) m),
        IsCSSTCode (cssCodeOfPair hm) ∧
          (cssCodeOfPair hm).logicalQubits =
            ∑ i ∈ Finset.Ioc (r₂ m) (((m : ℤ) - 1) / 2 - t m).toNat, m.choose i ∧
          (r₂ m < (((m : ℤ) - 1) / 2 - t m).toNat →
            (cssCodeOfPair hm).minDist = 2 ^ (r₂ m + 1)) := by
  have hr₁_lt : ∀ᶠ m : ℕ in atTop, (((m : ℤ) - 1) / 2 - t m).toNat < m := by
    filter_upwards [eventually_ge_atTop 1, hr₁_nonneg, hbound] with m hm hnn hb
    have ht0 : 0 ≤ t m := by split_ifs at hb <;> omega
    omega
  have hr₂_le : ∀ᶠ m : ℕ in atTop, r₂ m ≤ (((m : ℤ) - 1) / 2 - t m).toNat := by
    filter_upwards [hr₁_lt, h] with m hlt hpair
    have hr₂_m : r₂ m ≤ m := by
      by_contra hnot
      have htop2 : rmCode (r₂ m) m = ⊤ := rmCode_eq_top_of_le (by omega)
      have htop1 : rmCode (((m : ℤ) - 1) / 2 - t m).toNat m = ⊤ :=
        eq_top_iff.mpr (htop2 ▸ hpair)
      have hm_le := lt_of_rmCode_eq_top htop1
      omega
    exact le_of_rmCode_le hr₂_m hpair
  filter_upwards [eventually_ge_atTop 1, hr₁_nonneg, hr₂_le, hbound] with m hm hnn h2 hb
  exact ⟨rmCode_mono h2 m, csst_rmCode_family_params hm (t m) (r₂ m) hnn h2 hb⟩

/-- When $t(m)/\sqrt{m} \to c \in [0, \infty)$ and $r_2(m)$ eventually satisfies the CSS-T degree
bound, $(C_1(m), C_2(m))$ is eventually a CSS-T pair with exact logical qubit count, exact minimum
distance $2^{r_2(m) + 1}$ for $r_2(m) < r_1(m)$, and nonvanishing asymptotic rate
$\Phi(-2c) \in (0, 1/2]$. -/
theorem tendsto_cssRate_csst_rmCode_of_tendsto_real {t : ℕ → ℤ} {r₂ : ℕ → ℕ} {c : ℝ} (hc0 : 0 ≤ c)
    (ht : Tendsto (fun m : ℕ ↦ (t m : ℝ) / Real.sqrt (m : ℝ)) atTop (nhds c))
    (hbound : ∀ᶠ m : ℕ in atTop,
      if Even m then (r₂ m : ℤ) ≤ 2 * t m + 1 else (r₂ m : ℤ) ≤ 2 * t m) :
    (∀ᶠ m : ℕ in atTop,
      ∃ h : CSSPair (rmCode (((m : ℤ) - 1) / 2 - t m).toNat m) (rmCode (r₂ m) m),
        IsCSSTCode (cssCodeOfPair h) ∧
          (cssCodeOfPair h).logicalQubits =
            ∑ i ∈ Finset.Ioc (r₂ m) (((m : ℤ) - 1) / 2 - t m).toNat, m.choose i ∧
          (r₂ m < (((m : ℤ) - 1) / 2 - t m).toNat →
            (cssCodeOfPair h).minDist = 2 ^ (r₂ m + 1))) ∧
      Tendsto
        (fun m : ℕ ↦
          @dite ℝ (CSSPair (rmCode (((m : ℤ) - 1) / 2 - t m).toNat m) (rmCode (r₂ m) m))
            (Classical.propDecidable _) (fun h ↦ cssRate (cssCodeOfPair h)) (fun _ ↦ 0))
        atTop (nhds (stdNormalCDF (-2 * c))) ∧
      0 < stdNormalCDF (-2 * c) ∧
      stdNormalCDF (-2 * c) ≤ 1 / 2 := by
  have hev := eventually_cssPair_rmCode_of_tendsto_real hc0 ht hbound
  have hparams : ∀ᶠ m : ℕ in atTop,
      ∃ h : CSSPair (rmCode (((m : ℤ) - 1) / 2 - t m).toNat m) (rmCode (r₂ m) m),
        IsCSSTCode (cssCodeOfPair h) ∧
          (cssCodeOfPair h).logicalQubits =
            ∑ i ∈ Finset.Ioc (r₂ m) (((m : ℤ) - 1) / 2 - t m).toNat, m.choose i ∧
          (r₂ m < (((m : ℤ) - 1) / 2 - t m).toNat →
            (cssCodeOfPair h).minDist = 2 ^ (r₂ m + 1)) := by
    filter_upwards [eventually_ge_atTop 1, hev, hbound] with m hm ⟨hnn, hlt, _⟩ hb
    exact ⟨rmCode_mono hlt.le m, csst_rmCode_family_params hm (t m) (r₂ m) hnn hlt.le hb⟩
  have h1_res := tendsto_codeRate_rmCode_half_sub_ne_zero_iff (EReal.tendsto_coe.mpr ht)
  have hneg2_coe : (-2 : EReal) * (c : EReal) = ((-2 * c : ℝ) : EReal) := by
    rw [EReal.neg_mul, neg_mul, EReal.coe_neg, EReal.coe_mul]
    rfl
  have hrate1 : Tendsto (fun m : ℕ ↦ codeRate (rmCode (((m : ℤ) - 1) / 2 - t m).toNat m))
      atTop (nhds (stdNormalCDF (-2 * c))) := by
    have h1' := h1_res.1
    rw [hneg2_coe, stdNormalCDFEReal_coe] at h1'
    exact h1'
  have hsqrt_top : Tendsto (fun m : ℕ ↦ Real.sqrt (m : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hupper_r2 : Tendsto (fun m : ℕ ↦
      (4 * (t m : ℝ) + 2 - (m : ℝ)) / Real.sqrt (m : ℝ)) atTop atBot := by
    have h1 : Tendsto (fun m : ℕ ↦ 4 * ((t m : ℝ) / Real.sqrt (m : ℝ))) atTop (nhds (4 * c)) :=
      ht.const_mul 4
    have h2 : Tendsto (fun m : ℕ ↦ 2 * (Real.sqrt (m : ℝ))⁻¹) atTop (nhds 0) := by
      simpa using (tendsto_inv_atTop_zero.comp hsqrt_top).const_mul (2 : ℝ)
    have h3 : Tendsto (fun m : ℕ ↦ -Real.sqrt (m : ℝ)) atTop atBot :=
      Filter.tendsto_neg_atTop_atBot.comp hsqrt_top
    refine ((h1.add h2).add_atBot h3).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m _
    have hsq : (m : ℝ) / Real.sqrt (m : ℝ) = Real.sqrt (m : ℝ) := Real.div_sqrt
    calc
      4 * ((t m : ℝ) / Real.sqrt (m : ℝ)) + 2 * (Real.sqrt (m : ℝ))⁻¹ + -Real.sqrt (m : ℝ) =
          (4 * (t m : ℝ) + 2) / Real.sqrt (m : ℝ) - (m : ℝ) / Real.sqrt (m : ℝ) := by
        rw [hsq]; ring
      _ = (4 * (t m : ℝ) + 2 - (m : ℝ)) / Real.sqrt (m : ℝ) := by ring
  have hr₂_bot : Tendsto (fun m : ℕ ↦
      (((2 * (r₂ m : ℝ) - (m : ℝ)) / Real.sqrt (m : ℝ) : ℝ) : EReal)) atTop (nhds ⊥) := by
    rw [EReal.tendsto_coe_nhds_bot_iff]
    refine tendsto_atBot_mono' atTop ?_ hupper_r2
    filter_upwards [eventually_ge_atTop 1, hbound] with m _ hb
    have hr₂_int : (r₂ m : ℤ) ≤ 2 * t m + 1 := by split_ifs at hb <;> omega
    have hr₂_real : (r₂ m : ℝ) ≤ 2 * (t m : ℝ) + 1 := by exact_mod_cast hr₂_int
    exact div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  have hrate2 : Tendsto (fun m : ℕ ↦ codeRate (rmCode (r₂ m) m)) atTop (nhds 0) := by
    simpa using tendsto_codeRate_rmCode tendsto_id hr₂_bot
  have hrate : Tendsto
      (fun m : ℕ ↦
        @dite ℝ (CSSPair (rmCode (((m : ℤ) - 1) / 2 - t m).toNat m) (rmCode (r₂ m) m))
          (Classical.propDecidable _) (fun h ↦ cssRate (cssCodeOfPair h)) (fun _ ↦ 0))
      atTop (nhds (stdNormalCDF (-2 * c))) := by
    have hsub : Tendsto
        (fun m : ℕ ↦
          codeRate (rmCode (((m : ℤ) - 1) / 2 - t m).toNat m) - codeRate (rmCode (r₂ m) m))
        atTop (nhds (stdNormalCDF (-2 * c))) := by
      simpa using hrate1.sub hrate2
    refine hsub.congr' ?_
    filter_upwards [hev] with m ⟨_, _, hpair⟩
    simp only [hpair, ↓reduceDIte, cssRate_def, cssCodeOfPair_logicalQubits, codeRate_def]
    have hle : Module.finrank (ZMod 2) (rmCode (r₂ m) m) ≤
        Module.finrank (ZMod 2) (rmCode (((m : ℤ) - 1) / 2 - t m).toNat m) :=
      Submodule.finrank_mono hpair
    rw [Nat.cast_sub hle, sub_div]
  have hle_half : stdNormalCDF (-2 * c) ≤ 1 / 2 := by
    rw [← stdNormalCDF_zero]
    exact strictMono_stdNormalCDF.monotone (by linarith)
  exact ⟨hparams, hrate, stdNormalCDF_pos (-2 * c), hle_half⟩

/-- Global-hypothesis corollary of `tendsto_cssRate_csst_rmCode_of_tendsto_real` when a `CSSPair`
witness is already provided for every `m : ℕ`. -/
theorem tendsto_cssRate_csst_rmCode_of_tendsto_real_of_forall {t : ℕ → ℤ} {r₂ : ℕ → ℕ} {c : ℝ}
    (hc0 : 0 ≤ c)
    (ht : Tendsto (fun m : ℕ ↦ (t m : ℝ) / Real.sqrt (m : ℝ)) atTop (nhds c))
    (hbound : ∀ᶠ m : ℕ in atTop,
      if Even m then (r₂ m : ℤ) ≤ 2 * t m + 1 else (r₂ m : ℤ) ≤ 2 * t m)
    (h : ∀ m : ℕ, CSSPair (rmCode (((m : ℤ) - 1) / 2 - t m).toNat m) (rmCode (r₂ m) m)) :
    (∀ᶠ m : ℕ in atTop,
      IsCSSTCode (cssCodeOfPair (h m)) ∧
        (cssCodeOfPair (h m)).logicalQubits =
          ∑ i ∈ Finset.Ioc (r₂ m) (((m : ℤ) - 1) / 2 - t m).toNat, m.choose i ∧
        (r₂ m < (((m : ℤ) - 1) / 2 - t m).toNat →
          (cssCodeOfPair (h m)).minDist = 2 ^ (r₂ m + 1))) ∧
      Tendsto (fun m : ℕ ↦ cssRate (cssCodeOfPair (h m))) atTop
        (nhds (stdNormalCDF (-2 * c))) ∧
      0 < stdNormalCDF (-2 * c) ∧
      stdNormalCDF (-2 * c) ≤ 1 / 2 := by
  obtain ⟨hparams, hrate, hpos, hhalf⟩ :=
    tendsto_cssRate_csst_rmCode_of_tendsto_real hc0 ht hbound
  refine ⟨hparams.mono fun m ⟨_, hm⟩ ↦ hm, hrate.congr fun m ↦ ?_, hpos, hhalf⟩
  simp only [h m, ↓reduceDIte]

/-- When $t(m)/\sqrt{m} \to +\infty$ and $(C_1(m), C_2(m))$ is eventually a CSS pair satisfying the
CSS-T degree bound, the family is eventually a CSS-T code with exact logical qubit count, exact
minimum distance $2^{r_2(m) + 1}$ for $r_2(m) < r_1(m)$, and vanishing asymptotic rate (`0`). -/
theorem tendsto_cssRate_csst_rmCode_of_tendsto_atTop {t : ℕ → ℤ} {r₂ : ℕ → ℕ}
    (ht : Tendsto (fun m : ℕ ↦ (t m : ℝ) / Real.sqrt (m : ℝ)) atTop atTop)
    (hr₁_nonneg : ∀ᶠ m : ℕ in atTop, 0 ≤ ((m : ℤ) - 1) / 2 - t m)
    (hbound : ∀ᶠ m : ℕ in atTop,
      if Even m then (r₂ m : ℤ) ≤ 2 * t m + 1 else (r₂ m : ℤ) ≤ 2 * t m)
    (h : ∀ᶠ m : ℕ in atTop,
      CSSPair (rmCode (((m : ℤ) - 1) / 2 - t m).toNat m) (rmCode (r₂ m) m)) :
    (∀ᶠ m : ℕ in atTop,
      ∃ hm : CSSPair (rmCode (((m : ℤ) - 1) / 2 - t m).toNat m) (rmCode (r₂ m) m),
        IsCSSTCode (cssCodeOfPair hm) ∧
          (cssCodeOfPair hm).logicalQubits =
            ∑ i ∈ Finset.Ioc (r₂ m) (((m : ℤ) - 1) / 2 - t m).toNat, m.choose i ∧
          (r₂ m < (((m : ℤ) - 1) / 2 - t m).toNat →
            (cssCodeOfPair hm).minDist = 2 ^ (r₂ m + 1))) ∧
      Tendsto
        (fun m : ℕ ↦
          @dite ℝ (CSSPair (rmCode (((m : ℤ) - 1) / 2 - t m).toNat m) (rmCode (r₂ m) m))
            (Classical.propDecidable _) (fun hm ↦ cssRate (cssCodeOfPair hm)) (fun _ ↦ 0))
        atTop (nhds 0) := by
  have h1_res := tendsto_codeRate_rmCode_half_sub_ne_zero_iff
    (EReal.tendsto_coe_nhds_top_iff.mpr ht)
  have hneg2_top : (-2 : EReal) * ⊤ = ⊥ := EReal.mul_top_of_neg (by norm_num)
  have hrate1 : Tendsto (fun m : ℕ ↦ codeRate (rmCode (((m : ℤ) - 1) / 2 - t m).toNat m))
      atTop (nhds 0) := by
    have h1' := h1_res.1
    rw [hneg2_top, stdNormalCDFEReal_bot] at h1'
    exact h1'
  refine ⟨eventually_csst_rmCode_family_params hr₁_nonneg hbound h,
    squeeze_zero (fun m ↦ ?_) (fun m ↦ ?_) hrate1⟩
  · split_ifs
    · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · exact le_rfl
  · split_ifs
    · rw [cssRate_def, cssCodeOfPair_logicalQubits, codeRate_def]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (Nat.cast_nonneg _)
    · rw [codeRate_def]
      exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Global-hypothesis corollary of `tendsto_cssRate_csst_rmCode_of_tendsto_atTop` when a `CSSPair`
witness is already provided for every `m : ℕ`. -/
theorem tendsto_cssRate_csst_rmCode_of_tendsto_atTop_of_forall {t : ℕ → ℤ} {r₂ : ℕ → ℕ}
    (ht : Tendsto (fun m : ℕ ↦ (t m : ℝ) / Real.sqrt (m : ℝ)) atTop atTop)
    (hr₁_nonneg : ∀ᶠ m : ℕ in atTop, 0 ≤ ((m : ℤ) - 1) / 2 - t m)
    (hbound : ∀ᶠ m : ℕ in atTop,
      if Even m then (r₂ m : ℤ) ≤ 2 * t m + 1 else (r₂ m : ℤ) ≤ 2 * t m)
    (h : ∀ m : ℕ, CSSPair (rmCode (((m : ℤ) - 1) / 2 - t m).toNat m) (rmCode (r₂ m) m)) :
    (∀ᶠ m : ℕ in atTop,
      IsCSSTCode (cssCodeOfPair (h m)) ∧
        (cssCodeOfPair (h m)).logicalQubits =
          ∑ i ∈ Finset.Ioc (r₂ m) (((m : ℤ) - 1) / 2 - t m).toNat, m.choose i ∧
        (r₂ m < (((m : ℤ) - 1) / 2 - t m).toNat →
          (cssCodeOfPair (h m)).minDist = 2 ^ (r₂ m + 1))) ∧
      Tendsto (fun m : ℕ ↦ cssRate (cssCodeOfPair (h m))) atTop (nhds 0) := by
  obtain ⟨hparams, hrate⟩ :=
    tendsto_cssRate_csst_rmCode_of_tendsto_atTop ht hr₁_nonneg hbound
      (Filter.Eventually.of_forall h)
  refine ⟨hparams.mono fun m ⟨_, hm⟩ ↦ hm, hrate.congr fun m ↦ ?_⟩
  simp only [h m, ↓reduceDIte]

end MainFamilyTheorem

end Papers.arxiv_2305_06423
