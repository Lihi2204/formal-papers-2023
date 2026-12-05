module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahiro Watanabe, "On the calculation of
   the ramified Siegel series", arXiv:2302.04429 (v2), https://arxiv.org/abs/2302.04429, DOI:
   https://doi.org/10.1007/s40993-026-00708-3. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04429.GeneralLevelBijection
public import Papers.arxiv_2302_04429.ExplicitZeroMain
import PaperLib.NumberTheory.LocalField.WeilConstant
import PaperLib.NumberTheory.LocalField.WeilHilbertCocycle
import TauCeti.NumberTheory.LocalField.QuadraticForm.OddResidue.Padic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Prime.Infinite

/-!
# General Ramified Siegel Series (Theorems 1.1 & 4.1 and Proposition 4.1)

This module proves the explicit combinatorial formula for the general ramified Siegel series
$S_t(B, s)^\chi$ for all $0 \le t \le n$ (`v2` Theorems 1.1 and 4.1; `v1` Theorems 1.2 and 5.1)
and the polynomial identity of `v2` Proposition 4.1 (`v1` Proposition 5.1) of Masahiro Watanabe,
*On the calculation of the ramified Siegel series* (`arXiv:2302.04429v2`), under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2302_04429.siegelSeries_chi_explicit_diag_of_pos`,
  `Papers.arxiv_2302_04429.siegelSeries_chi_explicit_of_pos`: `v2` Theorems 1.1 and 4.1 (`v1`
  Theorems 1.2 and 5.1) for $0 < t \le n$.
- `Papers.arxiv_2302_04429.siegelSeries_chi_explicit_diag`,
  `Papers.arxiv_2302_04429.siegelSeries_chi_explicit`,
  `Papers.arxiv_2302_04429.siegelSeries_chi_exists_explicit`: unified **`v2` Theorems 1.1 and
  4.1** (`v1` Theorems 1.2 and 5.1) for all $0 \le t \le n$ and arbitrary integral nondegenerate
  symmetric matrices $B \in \mathrm{Sym}_n(\mathfrak{o}_F) \cap S_n(F)$.
- `Papers.arxiv_2302_04429.prop51CombinatorialSum_eq_one`,
  `Papers.arxiv_2302_04429.prop51CombinatorialSum_localField`: **`v2` Proposition 4.1** (`v1`
  Proposition 5.1) proving `prop51CombinatorialSum q n = 1` for every integer $q > 1$ and every
  $n \in \mathbb{N}$ (and for $q = \mathrm{card}(\mathfrak{k}_F)$ of any nonarchimedean local
  field $F$).

## Source correspondence

- `On_the_calculation_of_the_ramified_Siegel_series_250901.tex`
  lines 218–237 (`v2` Theorem 1.1), lines 871–1232 (`v2` Theorem 4.1 `\label{mainthm}` and
  proof), and lines 1234–1258 (`v2` Section 4.1 and Proposition 4.1).
-/

public section

namespace Papers.arxiv_2302_04429

open Filter IsLocalRing IsNonarchimedeanLocalField Matrix MeasureTheory TauCeti
open scoped ValuativeRel

/-! ### Orbit Evaluation, Series Summation, and Theorems 1.1 & 4.1 -/

section ExplicitSeries

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private lemma isOrderZeroAddChar_of_conductor_zero {ψ : AddChar F ℂ}
    (hψ : IsSmoothUnitaryAddChar ψ) (hc : addCharConductor hψ = 0) : IsOrderZeroAddChar ψ :=
  (isOrderZeroAddChar_def ψ).mpr ⟨hψ, hc⟩

private lemma fin_sum_cast {α : Type*} [AddCommMonoid α] {m r : ℕ} (h : m = r)
    (f : Fin r → α) : (∑ a : Fin m, f ⟨a.val, h ▸ a.isLt⟩) = ∑ l : Fin r, f l := by
  subst h; rfl

@[to_additive]
private lemma fin_prod_filter_lt {α : Type*} [CommMonoid α] {r k : ℕ} (hk : k ≤ r)
    (f : Fin r → α) :
    (∏ l ∈ Finset.univ.filter (fun l : Fin r ↦ l.val < k), f l) =
      ∏ j : Fin k, f ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ :=
  Finset.prod_bij (fun l hl ↦ ⟨l.val, (Finset.mem_filter.mp hl).2⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun j _ ↦ ⟨⟨j.val, lt_of_lt_of_le j.isLt hk⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩) fun _ _ ↦ rfl

private lemma zpow_sum_eq_prod {ι : Type*} (s : Finset ι) {z : ℂ} (hz : z ≠ 0) (f : ι → ℤ) :
    z ^ (∑ i ∈ s, f i) = ∏ i ∈ s, z ^ f i := by
  induction s using Finset.cons_induction with
  | empty => simp | cons _ _ _ ih => rw [Finset.sum_cons, Finset.prod_cons, zpow_add₀ hz, ih]

private lemma cpow_sum_eq_prod {ι : Type*} (s : Finset ι) {z : ℂ} (hz : z ≠ 0) (f : ι → ℂ) :
    z ^ (∑ i ∈ s, f i) = ∏ i ∈ s, z ^ f i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons _ _ _ ih => rw [Finset.sum_cons, Finset.prod_cons, Complex.cpow_add _ _ hz, ih]

private lemma hasSum_fin_pi_geometric {N : ℕ} (c : Fin N → ℂ) (hc : ∀ j : Fin N, ‖c j‖ < 1) :
    HasSum (fun m : Fin N → ℕ ↦ ∏ j : Fin N, c j ^ m j) (∏ j : Fin N, (1 - c j)⁻¹) ∧
      Summable (fun m : Fin N → ℕ ↦ ∏ j : Fin N, ‖c j‖ ^ m j) := by
  induction N with
  | zero =>
    have : Unique (Fin 0 → ℕ) := ⟨⟨Fin.elim0⟩, fun f ↦ funext (Fin.elim0 ·)⟩
    exact ⟨by simpa only [Finset.univ_eq_empty, Finset.prod_empty] using
        hasSum_unique (fun _ : Fin 0 → ℕ ↦ (1 : ℂ)), (hasSum_fintype _).summable⟩
  | succ N ih =>
    obtain ⟨ihSum, ihNorm⟩ := ih (fun j ↦ c j.succ) fun j ↦ hc j.succ
    have h0Sum := hasSum_geometric_of_norm_lt_one (hc 0)
    have h0Norm := (hasSum_geometric_of_lt_one (norm_nonneg _) (hc 0)).summable
    have hprodNorm : Summable (fun x : ℕ × (Fin N → ℕ) ↦
        ‖c 0‖ ^ x.1 * ∏ j : Fin N, ‖c j.succ‖ ^ x.2 j) :=
      h0Norm.mul_of_nonneg ihNorm (fun _ ↦ pow_nonneg (norm_nonneg _) _)
        (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _)
    have hprodC : Summable (fun x : ℕ × (Fin N → ℕ) ↦
        c 0 ^ x.1 * ∏ j : Fin N, c j.succ ^ x.2 j) :=
      Summable.of_norm_bounded hprodNorm fun x ↦ by
        rw [norm_mul, norm_pow, norm_prod]; simp only [norm_pow]; exact le_rfl
    let e := (Fin.consEquiv (fun _ : Fin (N + 1) ↦ ℕ)).symm
    exact ⟨by
        rw [Fin.prod_univ_succ, show (fun m : Fin (N + 1) → ℕ ↦ ∏ j : Fin (N + 1), c j ^ m j) =
          (fun x : ℕ × (Fin N → ℕ) ↦ c 0 ^ x.1 * ∏ j : Fin N, c j.succ ^ x.2 j) ∘ e from
          funext fun m ↦ by rw [Fin.prod_univ_succ]; rfl]
        exact (Equiv.hasSum_iff e).mpr (h0Sum.mul ihSum hprodC),
      by
        rw [show (fun m : Fin (N + 1) → ℕ ↦ ∏ j : Fin (N + 1), ‖c j‖ ^ m j) =
          (fun x : ℕ × (Fin N → ℕ) ↦ ‖c 0‖ ^ x.1 * ∏ j : Fin N, ‖c j.succ‖ ^ x.2 j) ∘ e from
          funext fun m ↦ by rw [Fin.prod_univ_succ]; rfl]
        exact (Equiv.summable_iff e).mpr hprodNorm⟩

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private lemma sum_bool_prod_fixed [DecidableEq 𝒪[F]ˣ] {n : ℕ} {δ : 𝒪[F]ˣ} (hδ : ¬ IsSquare δ)
    (σ : Equiv.Perm (Fin n)) (G : Fin n → 𝒪[F]ˣ → ℂ) :
    (∑ b : ↥(Finset.univ.filter fun i : Fin n ↦ σ i = i) → Bool,
      ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ σ i = i), G i (epsOfBool δ σ b i)) =
      ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ σ i = i),
        ∑ u ∈ ({1, δ} : Finset 𝒪[F]ˣ), G i u := by
  set S := Finset.univ.filter fun i : Fin n ↦ σ i = i
  have hcoe : ∀ b : S → Bool, (∏ i ∈ S, G i (epsOfBool δ σ b i)) =
      ∏ i : S, G i.1 (if b i then 1 else δ) := fun b ↦ by
    rw [← Finset.prod_coe_sort S]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [epsOfBool_def]; simp only [(Finset.mem_filter.mp i.2).2, ↓reduceDIte]; rfl
  rw [Finset.sum_congr rfl fun b _ ↦ hcoe b]
  trans ∏ i : S, ∑ u : Bool, G i.1 (if u then 1 else δ)
  · exact (Fintype.prod_sum (fun (i : S) (u : Bool) ↦ G i.1 (if u then 1 else δ))).symm
  · rw [← Finset.prod_coe_sort S]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have h1δ : (1 : 𝒪[F]ˣ) ≠ δ := fun heq ↦ hδ ⟨1, by rw [mul_one, heq]⟩
    rw [Fintype.sum_bool, Finset.sum_pair h1δ]; simp [add_comm]

private lemma tailCount_eq_sum_filter_le {n : ℕ} (L : List (Finset (Fin n))) (s : ℕ) :
    (tailCount L s : ℤ) =
      ∑ l ∈ Finset.univ.filter (fun l : Fin L.length ↦ s ≤ l.val), (L[l].card : ℤ) := by
  rw [tailCount_def, ← Nat.cast_sum]; congr 1
  induction L generalizing s with
  | nil => simp
  | cons a t ih =>
    rw [Finset.sum_filter]
    change _ = ∑ l : Fin (t.length + 1), if s ≤ l.val then (a :: t)[l].card else 0
    cases s with
    | zero =>
      rw [List.drop_zero, List.map_cons, List.sum_cons, Fin.sum_univ_succ]
      have ih0 := ih 0; rw [List.drop_zero, Finset.sum_filter] at ih0
      simp only [Nat.zero_le, ↓reduceIte, Fin.val_zero, Fin.getElem_fin,
        List.getElem_cons_zero]
      rw [ih0]; simp
    | succ s =>
      rw [List.drop_succ_cons, Fin.sum_univ_succ]
      have ihs := ih s; rw [Finset.sum_filter] at ihs
      rw [ihs, ite_eq_right_iff.mpr (by simp), zero_add]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Fin.val_succ, Nat.succ_le_succ_iff, Fin.getElem_fin, List.getElem_cons_succ]

private lemma sum_neg_h_eq {n : ℕ} {σ : Equiv.Perm (Fin n)} {L : List (Finset (Fin n))}
    (hL : IsSigmaPartition σ L) {k : ℕ} (hk : k < L.length) {e : Fin n → ℤ} {ν : Fin k → ℤ}
    (hν : ν ∈ nuIndexSet σ L k e) (m : Fin (L.length - k) → ℕ) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ lamToH L (lamOfNuM hk ν m) i < 0),
        lamToH L (lamOfNuM hk ν m) i) =
      ∑ j : Fin k, ν j * ((tailCount L j.val : ℤ) - (tailCount L k : ℤ)) := by
  let h := lamToH L (lamOfNuM hk ν m)
  have hpart : Finset.univ.filter (fun i : Fin n ↦ h i < 0) =
      (Finset.univ.filter (fun l : Fin L.length ↦ l.val < k)).biUnion (fun l ↦ L[l]) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    obtain ⟨l, hl, _⟩ := exists_unique_block_of_isSigmaPartition hL i
    rw [show h i = lamOfNuM hk ν m l from lamToH_apply_of_mem hL _ hl]
    exact ⟨fun hneg ↦ ⟨l, (lamOfNuM_lt_zero_iff hk hν m l).mp hneg, hl⟩, fun ⟨l', hl', hil'⟩ ↦ by
      rw [← (exists_unique_block_of_isSigmaPartition hL i).unique hil' hl]
      exact (lamOfNuM_lt_zero_iff hk hν m l').mpr hl'⟩
  rw [hpart, Finset.sum_biUnion (pairwiseDisjoint_blocks hL _), Finset.sum_congr rfl fun l _ ↦ by
      rw [Finset.sum_congr rfl fun i hi ↦ lamToH_apply_of_mem hL _ hi,
        Finset.sum_const, nsmul_eq_mul], fin_sum_filter_lt hk.le]
  simp only [Fin.getElem_fin]
  rw [Finset.sum_congr rfl fun l _ ↦ by
    rw [lamOfNuM_lt hk ν m (l := ⟨l.val, lt_trans l.isLt hk⟩) l.isLt]]
  simp_rw [Finset.mul_sum]
  have hswap : (∑ l : Fin k, ∑ j ∈ Finset.univ.filter (· ≤ l),
        (L[l.val]'(lt_trans l.isLt hk) |>.card : ℤ) * ν j) =
      ∑ j : Fin k, ν j * ∑ l ∈ Finset.univ.filter (j ≤ ·),
        (L[l.val]'(lt_trans l.isLt hk) |>.card : ℤ) := by
    simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by split_ifs <;> ring
  rw [hswap]; refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
  rw [tailCount_eq_sum_filter_le L j.val, tailCount_eq_sum_filter_le L k]
  conv_rhs => rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  rw [show (∑ l ∈ Finset.univ.filter (j ≤ ·), (L[l.val]'(lt_trans l.isLt hk) |>.card : ℤ)) =
      ∑ l : Fin L.length, if l.val < k then
          if j.val ≤ l.val then (L[l].card : ℤ) else 0
        else 0 from by
      symm
      rw [← Finset.sum_filter (s := Finset.univ) (p := fun l : Fin L.length ↦ l.val < k),
        fin_sum_filter_lt hk.le, Finset.sum_filter]
      exact Finset.sum_congr rfl fun l _ ↦ by simp only [Fin.le_def, Fin.getElem_fin]]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases hl : l.val < k
  · simp [hl, show ¬ k ≤ l.val by omega]
  · have hkl : k ≤ l.val := by omega
    have hjl : j.val ≤ l.val := by omega
    simp [hl, hkl, hjl]

private lemma sum_step_mul_tailTriangular_eq {n r k : ℕ} (hk : k < r)
    (L : List (Finset (Fin n))) (ν : Fin k → ℤ) (m : Fin (r - k) → ℕ) :
    -(∑ l : Fin r, stepOfNuM hk ν m l * (tailTriangular L l.val : ℤ)) =
      (∑ j : Fin k, ν j * ((tailTriangular L k : ℤ) - (tailTriangular L j.val : ℤ))) +
        (-(m ⟨0, Nat.sub_pos_of_lt hk⟩ : ℤ) * (tailTriangular L k : ℤ) -
          ∑ j ∈ Finset.univ.filter (fun j : Fin (r - k) ↦ 0 < j.val),
            ((m j : ℤ) + 1) * (tailTriangular L (k + j.val) : ℤ)) := by
  have hpart1 : (Finset.univ : Finset (Fin r)) =
      (Finset.univ.filter fun l : Fin r ↦ l.val < k) ∪
        insert ⟨k, hk⟩ (Finset.univ.filter fun l : Fin r ↦ k < l.val) := by
    ext l; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_insert,
      true_and, true_iff, Fin.ext_iff]; omega
  have hsum_gt : (∑ l ∈ Finset.univ.filter (fun l : Fin r ↦ k < l.val),
        stepOfNuM hk ν m l * (tailTriangular L l.val : ℤ)) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (r - k) ↦ 0 < j.val),
        ((m j : ℤ) + 1) * (tailTriangular L (k + j.val) : ℤ) :=
    Finset.sum_bij (fun l _ ↦ (⟨l.val - k, by have := l.isLt; omega⟩ : Fin (r - k)))
      (fun l hl ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hl).2; dsimp; omega⟩)
      (fun a ha b hb hab ↦ Fin.ext (by
        have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2
        have := Fin.mk.inj hab; omega))
      (fun j hj ↦ ⟨⟨k + j.val, by omega⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hj).2; dsimp; omega⟩,
        Fin.ext (by simp)⟩)
      fun l hl ↦ by
        have hkl := (Finset.mem_filter.mp hl).2
        rw [stepOfNuM_def]; split_ifs with h1 h2
        · exact absurd h1 (by omega)
        · exact absurd h2 (by omega)
        · rw [show k + (l.val - k) = l.val by omega]
  conv_lhs => rw [hpart1]
  rw [Finset.sum_union (Finset.disjoint_right.mpr fun l hl1 hl2 ↦ by
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.ext_iff] at hl1 hl2; omega), Finset.sum_insert (by simp),
    show (∑ l ∈ Finset.univ.filter (fun l : Fin r ↦ l.val < k),
        stepOfNuM hk ν m l * (tailTriangular L l.val : ℤ)) =
      ∑ j : Fin k, ν j * (tailTriangular L j.val : ℤ) from by
      rw [fin_sum_filter_lt hk.le]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [stepOfNuM_def]; simp only [j.isLt, ↓reduceDIte],
    show stepOfNuM hk ν m ⟨k, hk⟩ * (tailTriangular L k : ℤ) =
      (m ⟨0, Nat.sub_pos_of_lt hk⟩ : ℤ) * (tailTriangular L k : ℤ) -
        ∑ j : Fin k, ν j * (tailTriangular L k : ℤ) from by
      rw [stepOfNuM_def]; split_ifs with h1 h2
      · exact absurd h1 (lt_irrefl k)
      · rw [sub_mul, Finset.sum_mul]
      · exact absurd rfl h2,
    hsum_gt]
  simp_rw [mul_sub, Finset.sum_sub_distrib]; ring

private lemma two_mul_c2Neg_add_c1Neg_eq {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ involutionSet n) {L : List (Finset (Fin n))} (hL : IsSigmaPartition σ L)
    {k : ℕ} (hk : k < L.length) {e : Fin n → ℤ} {ν : Fin k → ℤ} (hν : ν ∈ nuIndexSet σ L k e)
    (m : Fin (L.length - k) → ℕ) (tval : ℕ) (htk : tailCount L k = tval)
    (hcard_nn : (Finset.univ.filter fun i : Fin n ↦ 0 ≤ lamToH L (lamOfNuM hk ν m) i).card =
      tailCount L k) :
    (∑ l ∈ Finset.univ.filter (fun l : Fin L.length ↦ l.val < k), blockFixedCount σ L[l]) +
      2 * c2Neg σ (lamToH L (lamOfNuM hk ν m)) = n - tval := by
  let h := lamToH L (lamOfNuM hk ν m)
  have hneg_card : (Finset.univ.filter fun i : Fin n ↦ h i < 0).card = n - tval := by
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (fun i : Fin n ↦ 0 ≤ h i)
    rw [Finset.card_univ, Fintype.card_fin, hcard_nn, htk,
      show (Finset.univ.filter fun i : Fin n ↦ ¬ 0 ≤ h i) =
        Finset.univ.filter fun i : Fin n ↦ h i < 0 from by ext i; simp] at hsum; omega
  have hc1_neg : (∑ l ∈ Finset.univ.filter (fun l : Fin L.length ↦ l.val < k),
        blockFixedCount σ L[l]) =
      (Finset.univ.filter fun i : Fin n ↦ σ i = i ∧ h i < 0).card := by
    have hpart : (Finset.univ.filter fun i : Fin n ↦ σ i = i ∧ h i < 0) =
        (Finset.univ.filter fun l : Fin L.length ↦ l.val < k).biUnion
          (fun l ↦ L[l].filter fun i ↦ σ i = i) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      obtain ⟨l, hl, _⟩ := exists_unique_block_of_isSigmaPartition hL i
      rw [show h i = lamOfNuM hk ν m l from lamToH_apply_of_mem hL _ hl]
      exact ⟨fun ⟨hσi, hneg⟩ ↦ ⟨l, (lamOfNuM_lt_zero_iff hk hν m l).mp hneg, hl, hσi⟩,
        fun ⟨l', hl', hil', hσi⟩ ↦ by
          rw [← (exists_unique_block_of_isSigmaPartition hL i).unique hil' hl]
          exact ⟨hσi, (lamOfNuM_lt_zero_iff hk hν m l').mpr hl'⟩⟩
    rw [hpart, Finset.card_biUnion (pairwiseDisjoint_blocks_filter hL _ _)]
    simp only [blockFixedCount_def]
  have hc2_even :
      2 * c2Neg σ h = (Finset.univ.filter fun i : Fin n ↦ σ i ≠ i ∧ h i < 0).card := by
    let S_lt := Finset.univ.filter fun i : Fin n ↦ i < σ i ∧ h i < 0
    let S_gt := Finset.univ.filter fun i : Fin n ↦ σ i < i ∧ h i < 0
    have hinv : ∀ i : Fin n, h (σ i) = h i := fun i ↦ lamToH_perm_invariant hL _ i
    have hbij : S_lt.card = S_gt.card := Finset.card_bij (fun i _ ↦ σ i)
      (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rw [involutionSet_apply_apply hσ]; exact (Finset.mem_filter.mp hi).2.1,
        by rw [hinv]; exact (Finset.mem_filter.mp hi).2.2⟩)
      (fun _ _ _ _ heq ↦ σ.injective heq)
      fun j hj ↦ ⟨σ j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rw [involutionSet_apply_apply hσ]; exact (Finset.mem_filter.mp hj).2.1,
        by rw [hinv]; exact (Finset.mem_filter.mp hj).2.2⟩, involutionSet_apply_apply hσ j⟩
    rw [c2Neg_def,
      show (Finset.univ.filter fun i : Fin n ↦ σ i ≠ i ∧ h i < 0) = S_lt ∪ S_gt from by
        ext i; simp only [S_lt, S_gt, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_union, ne_iff_lt_or_gt]; tauto,
      Finset.card_union_of_disjoint
        (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1.1 h2.1),
      hbij, ← two_mul, Nat.mul_div_cancel_left _ zero_lt_two]
  rw [hc1_neg, hc2_even, ← hneg_card,
    ← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2.1 h1.1)]
  congr 1; ext i
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto

private lemma orbitTerm_single [MeasurableSpace F] [BorelSpace F] (h2u : IsUnit (2 : 𝒪[F]))
    {δ : 𝒪[F]ˣ} {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    (hc : addCharConductor hψ = 0) {ϖ : Fˣ} (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1)
    {n : ℕ} (t : Fin (n + 1)) (ht : 0 < t.val) (α : Fin n → 𝒪[F]ˣ) {e : Fin n → ℤ}
    (he : ∀ i : Fin n, 0 ≤ e i) (K : ContribKey n t e) (m : Fin (K.L.1.length - K.k.1) → ℕ)
    (b : ↥(Finset.univ.filter fun i : Fin n ↦ K.σ.1 i = i) → Bool) (s : ℂ) :
    let σ := K.σ.1; let L := K.L.1; let hk := contribKey_k_lt ht K
    let h := lamToH L (lamOfNuM hk K.ν.1 m)
    let B : symSubmodule F n := symDiagonal fun i ↦ ((α i : 𝒪[F]) : F) * (ϖ : F) ^ (e i)
    let q : ℕ := Nat.card 𝓀[F]
    orbitTerm ϖ ψ (ramifiedQuadChar h2u ϖ) B σ h (epsOfBool δ σ b) s =
      (chiNegOne h2u ϖ ^ c2Neg σ h *
        chiNegOne h2u ϖ ^ (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ h i < 0), h i) *
        (q : ℂ) ^ (s * ((∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ h i < 0), h i : ℤ) : ℂ)) *
        ((1 - (q : ℂ)⁻¹) ^ (2 * twoCycleCount σ) *
          (q : ℂ) ^ (-(↑(n * (n - 1) / 2) : ℤ) + twoCycleExp σ h e)) *
        ((2 : ℂ)⁻¹ ^ fixedCount σ * (1 - (q : ℂ)⁻¹) ^ (-(twoCycleCount σ : ℤ)) *
          (q : ℂ) ^ (↑(n * (n - 1) / 2) - (partitionInversion L : ℤ) -
            (sigmaCrossing σ L : ℤ) - (twoCycleCount σ : ℤ) -
            ∑ l : Fin L.length, stepOfNuM hk K.ν.1 m l * (tailTriangular L l.val : ℤ)))) *
        ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ σ i = i),
          fixedColumnTerm ψ ϖ α e i (h i) (fun u ↦ if h i < 0 then chiUnit h2u ϖ u else 1)
            (epsOfBool δ σ b i) := by
  classical
  intro σ L hk h B q
  have hσ := K.σ.2; have hL := mem_sigmaPartitions_iff.mp K.L.2
  have htc := (Finset.mem_filter.mp K.k.2).2; have hν := K.ν.2
  have hψ0 := isOrderZeroAddChar_of_conductor_zero hψ hc
  have hsm := strictMono_lamOfNuM hk hν m
  obtain ⟨hcard_im, _⟩ := iwahoriSortedValues_lamToH hL hsm
  have hε := epsOfBool_prop δ σ b
  have hcon := isContribOrbitIndex_lamToH he hσ hL hk htc hν m hε.1 hε.2
  have hidx := (isContribOrbitIndex_iff.mp hcon).1
  have hle := (isContribOrbitIndex_iff.mp hcon).2.2
  rw [orbitTerm_def]
  have hSymm : @dite ℂ ((iwahoriRepMat ϖ σ h (epsOfBool δ σ b)).IsSymm)
      (Classical.propDecidable _) (fun hS ↦ ((iwahoriLocalDensity F n (mkSym _ hS) : ℂ))⁻¹)
      (fun _ ↦ 0) = ((iwahoriLocalDensity F n (iwahoriRepSym ϖ hidx) : ℝ) : ℂ)⁻¹ := by
    split_ifs with hS
    · rw [← iwahoriRepSym_def ϖ hidx]
    · exact absurd (isSymm_iwahoriRepMat ϖ hidx) hS
  have hdens_val : ((iwahoriLocalDensity F n (iwahoriRepSym ϖ hidx) : ℝ) : ℂ)⁻¹ =
      (2 : ℂ)⁻¹ ^ fixedCount σ * (1 - (q : ℂ)⁻¹) ^ (-(twoCycleCount σ : ℤ)) *
        (q : ℂ) ^ (↑(n * (n - 1) / 2) - (partitionInversion L : ℤ) - (sigmaCrossing σ L : ℤ) -
          (twoCycleCount σ : ℤ) -
          ∑ l : Fin L.length, stepOfNuM hk K.ν.1 m l * (tailTriangular L l.val : ℤ)) := by
    rw [iwahoriLocalDensity_iwahoriRepSym_level h2u hϖ hidx,
      show iwahoriFixedCount σ = fixedCount σ by rw [iwahoriFixedCount_def, fixedCount_def],
      show iwahoriPairCount σ = twoCycleCount σ by rw [iwahoriPairCount_def, twoCycleCount_def],
      ← Nat.cast_sum, ← iwahoriExpInvCount_eq_level_sum, iwahoriExpInvCount_lamToH hL hsm,
      ← Nat.cast_sum, ← iwahoriPermInvCount_eq_level_sum, iwahoriPermInvCount_lamToH hL hsm,
      show (∑ l : Fin (Finset.univ.image h).card,
          iwahoriLevelStep h l * (iwahoriTailTriangular h l : ℤ)) =
        ∑ l : Fin L.length, stepOfNuM hk K.ν.1 m l * (tailTriangular L l.val : ℤ) from by
        rw [← fin_sum_cast hcard_im]; refine Finset.sum_congr rfl fun a _ ↦ ?_
        let l : Fin L.length := ⟨a.val, hcard_im ▸ a.isLt⟩
        rw [show a = ⟨l.val, hcard_im.symm ▸ l.isLt⟩ from rfl,
          iwahoriLevelStep_lamOfNuM hL hk hν m hcard_im l,
          iwahoriTailTriangular_lamToH hL hsm hcard_im l]]
    simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_inv, Complex.ofReal_zpow, Complex.ofReal_natCast, Complex.ofReal_ofNat]
    rw [mul_inv, mul_inv, inv_pow, ← zpow_natCast (1 - (q : ℂ)⁻¹), ← _root_.zpow_neg,
      ← _root_.zpow_neg]
    congr 2; ring
  have hgauss_val : iwahoriGaussIntegral ψ (iwahoriRepMat ϖ σ h (epsOfBool δ σ b))
        (B : Matrix _ _ F) =
      (1 - (q : ℂ)⁻¹) ^ (2 * twoCycleCount σ) *
        (q : ℂ) ^ (-(↑(n * (n - 1) / 2) : ℤ) + twoCycleExp σ h e) *
        ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ σ i = i),
          fixedColumnTerm ψ ϖ α e i (h i) (fun _ ↦ 1) (epsOfBool δ σ b i) := by
    dsimp only [B]
    rw [coe_symDiagonal, iwahoriGaussIntegral_iwahoriRepMat h2u hψ0 hϖ hidx α e hle,
      show (Finset.univ.filter fun i : Fin n ↦ i < σ i).card = twoCycleCount σ from by
        rw [twoCycleCount_def, ← iwahoriPairCount_def,
          iwahoriPairCount_eq_card_lt (mem_involutionSet_iff.mp hσ)],
      show iwahoriGaussTwoCycleExp σ h e = twoCycleExp σ h e by
        rw [iwahoriGaussTwoCycleExp_def, twoCycleExp_def]]
    congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [fixedColumnTerm_def, one_mul, add_comm (h i) (e i)]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl
      (Finset.prod_congr rfl fun k _ ↦ by rw [add_comm (h i) (e k)]))
      (Finset.prod_congr rfl fun k _ ↦ by rw [add_comm (h i) (e k)])
  have hω_eps : (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ h i < 0),
        (ramifiedQuadChar h2u ϖ
          (Units.map (Subring.subtype 𝒪[F]).toMonoidHom (epsOfBool δ σ b i)) : ℂ)) =
      ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ σ i = i),
        (if h i < 0 then chiUnit h2u ϖ (epsOfBool δ σ b i) else 1) := by
    rw [← Finset.prod_filter_mul_prod_filter_not
      (Finset.univ.filter fun i : Fin n ↦ h i < 0) (fun i ↦ σ i = i)]
    have htriv : (∏ x ∈ (Finset.univ.filter fun i : Fin n ↦ h i < 0).filter (fun i ↦ ¬ σ i = i),
        (ramifiedQuadChar h2u ϖ
          (Units.map (Subring.subtype 𝒪[F]).toMonoidHom (epsOfBool δ σ b x)) : ℂ)) = 1 :=
      Finset.prod_eq_one fun x hx ↦ by rw [hε.2 x (Finset.mem_filter.mp hx).2]; simp
    rw [htriv, mul_one,
      show ((Finset.univ.filter fun i : Fin n ↦ h i < 0).filter fun i ↦ σ i = i) =
        (Finset.univ.filter fun i : Fin n ↦ σ i = i).filter fun i ↦ h i < 0 from by
        ext i; simp only [Finset.mem_filter]; tauto,
      ← Finset.prod_filter (p := fun i ↦ h i < 0)
        (s := Finset.univ.filter fun i : Fin n ↦ σ i = i)
        (f := fun i ↦ chiUnit h2u ϖ (epsOfBool δ σ b i))]
    exact Finset.prod_congr rfl fun i _ ↦ (chiUnit_def h2u ϖ _).symm
  have hprod_merge :
      (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ σ i = i),
        (if h i < 0 then chiUnit h2u ϖ (epsOfBool δ σ b i) else 1)) *
      (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ σ i = i),
        fixedColumnTerm ψ ϖ α e i (h i) (fun _ ↦ 1) (epsOfBool δ σ b i)) =
      ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ σ i = i),
        fixedColumnTerm ψ ϖ α e i (h i) (fun u ↦ if h i < 0 then chiUnit h2u ϖ u else 1)
          (epsOfBool δ σ b i) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by simp only [fixedColumnTerm_def]; ring
  rw [hSymm, hdens_val, hgauss_val, ← chiNegOne_def h2u ϖ,
    show (ramifiedQuadChar h2u ϖ ϖ : ℂ) = chiNegOne h2u ϖ from by
      rw [ramifiedQuadChar_self, chiNegOne_def], hω_eps, ← hprod_merge]
  dsimp only [q]; ring

private lemma prod_fixed_split_blocks [MeasurableSpace F] [BorelSpace F] [DecidableEq 𝒪[F]ˣ]
    (h2u : IsUnit (2 : 𝒪[F])) {δ : 𝒪[F]ˣ} (hδ : ¬ IsSquare δ) {ψ : AddChar F ℂ}
    (hψ : IsSmoothUnitaryAddChar ψ) (hc : addCharConductor hψ = 0) {ϖ : Fˣ}
    (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1) {n : ℕ} {σ : Equiv.Perm (Fin n)}
    {L : List (Finset (Fin n))} (hL : IsSigmaPartition σ L) {k : ℕ} (hk : k < L.length)
    (α : Fin n → 𝒪[F]ˣ) {e : Fin n → ℤ} (he : ∀ i : Fin n, 0 ≤ e i) {ν : Fin k → ℤ}
    (hν : ν ∈ nuIndexSet σ L k e) (m : Fin (L.length - k) → ℕ) :
    let h := lamToH L (lamOfNuM hk ν m); let q : ℕ := Nat.card 𝓀[F]
    (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ σ i = i),
      ∑ u ∈ ({1, δ} : Finset 𝒪[F]ˣ),
        fixedColumnTerm ψ ϖ α e i (h i) (fun u_1 ↦ if h i < 0 then chiUnit h2u ϖ u_1 else 1) u) =
      (2 : ℂ) ^ (∑ l ∈ Finset.univ.filter (fun l : Fin L.length ↦ l.val < k),
          blockFixedCount σ L[l]) *
        weilConstant hψ (two_ne_zero_of_isUnit_int h2u) ϖ ^
          (∑ l ∈ Finset.univ.filter (fun l : Fin L.length ↦ l.val < k),
            blockFixedCount σ L[l]) *
        (q : ℂ) ^ (∑ l ∈ Finset.univ.filter (fun l : Fin L.length ↦ l.val < k),
          ∑ i ∈ L[l].filter (fun i ↦ σ i = i),
            ((fixedOffDiagExpTwo e i (lamOfNuM hk ν m l) +
              min (e i + lamOfNuM hk ν m l) 0 : ℤ) : ℂ) / 2) *
        (∏ l : Fin k, ∏ i ∈ (L.getD l.val ∅).filter (fun i ↦ σ i = i),
          xiFactorChi q (chiUnit h2u ϖ) (chiNegOne h2u ϖ) α e i
            (lamOfNuM hk ν m ⟨l.val, lt_trans l.isLt hk⟩)) *
        ((2 : ℂ) ^ (∑ l ∈ Finset.univ.filter (fun l : Fin L.length ↦ k ≤ l.val),
            blockFixedCount σ L[l]) *
          (1 - (q : ℂ)⁻¹) ^ (∑ l ∈ Finset.univ.filter (fun l : Fin L.length ↦ k ≤ l.val),
            blockFixedCount σ L[l])) := by
  intro h q
  have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.card_pos (α := 𝓀[F])).ne'
  set Slt := Finset.univ.filter (fun l : Fin L.length ↦ l.val < k)
  set Sge := Finset.univ.filter (fun l : Fin L.length ↦ k ≤ l.val)
  rw [biUnion_blocks_filter_fixed hL, Finset.prod_biUnion (pairwiseDisjoint_blocks_filter hL _ _)]
  conv_lhs => rw [show (Finset.univ : Finset (Fin L.length)) = Slt ∪ Sge from by
      ext l; simp [Slt, Sge]; omega,
    Finset.prod_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega)]
  congr 1
  · have hblk_lt (l : Fin L.length) (hl : l ∈ Slt) :
        (∏ i ∈ L[l].filter (fun i ↦ σ i = i), ∑ u ∈ ({1, δ} : Finset 𝒪[F]ˣ),
          fixedColumnTerm ψ ϖ α e i (h i)
            (fun u_1 ↦ if h i < 0 then chiUnit h2u ϖ u_1 else 1) u) =
        (2 : ℂ) ^ blockFixedCount σ L[l] *
          weilConstant hψ (two_ne_zero_of_isUnit_int h2u) ϖ ^ blockFixedCount σ L[l] *
          (q : ℂ) ^ (∑ i ∈ L[l].filter (fun i ↦ σ i = i),
            ((fixedOffDiagExpTwo e i (lamOfNuM hk ν m l) +
              min (e i + lamOfNuM hk ν m l) 0 : ℤ) : ℂ) / 2) *
          ∏ i ∈ L[l].filter (fun i ↦ σ i = i),
            xiFactorChi q (chiUnit h2u ϖ) (chiNegOne h2u ϖ) α e i (lamOfNuM hk ν m l) := by
      rw [Finset.prod_congr rfl fun i hi ↦ by
        rw [show h i = lamOfNuM hk ν m l from
            lamToH_apply_of_mem hL _ (Finset.mem_filter.mp hi).1,
          ← fixedColumnFactorGen_def, fixedColumnFactorGen_of_neg h2u ψ ϖ δ α e i
            ((lamOfNuM_lt_zero_iff hk hν m l).mpr (Finset.mem_filter.mp hl).2)]]
      simp_rw [fixedColumnFactorChi_eq h2u hψ hc hϖ hδ, Finset.prod_mul_distrib,
        Finset.prod_const, ← blockFixedCount_def, cpow_sum_eq_prod _ hq_ne]; rfl
    rw [Finset.prod_congr rfl hblk_lt]
    simp_rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    rw [cpow_sum_eq_prod _ hq_ne, fin_prod_filter_lt hk.le (fun l ↦
      ∏ i ∈ L[l].filter (fun i ↦ σ i = i),
        xiFactorChi q (chiUnit h2u ϖ) (chiNegOne h2u ϖ) α e i (lamOfNuM hk ν m l))]
    congr 1; exact Finset.prod_congr rfl fun l _ ↦ by
      rw [List.getD_eq_getElem _ _ (lt_trans l.isLt hk)]; rfl
  · have hblk_ge (l : Fin L.length) (hl : l ∈ Sge) :
        (∏ i ∈ L[l].filter (fun i ↦ σ i = i), ∑ u ∈ ({1, δ} : Finset 𝒪[F]ˣ),
          fixedColumnTerm ψ ϖ α e i (h i)
            (fun u_1 ↦ if h i < 0 then chiUnit h2u ϖ u_1 else 1) u) =
        (2 * (1 - (q : ℂ)⁻¹)) ^ blockFixedCount σ L[l] := by
      have hnn : 0 ≤ lamOfNuM hk ν m l := not_lt.mp fun hlt ↦
        absurd ((lamOfNuM_lt_zero_iff hk hν m l).mp hlt) (not_lt.mpr (Finset.mem_filter.mp hl).2)
      rw [← prod_fixedColumnFactorGen_of_nonneg h2u hψ hc hϖ hδ σ L[l] α he hnn]
      exact Finset.prod_congr rfl fun i hi ↦ by
        rw [show h i = lamOfNuM hk ν m l from
            lamToH_apply_of_mem hL _ (Finset.mem_filter.mp hi).1,
          fixedColumnFactorGen_def]
    rw [Finset.prod_congr rfl hblk_ge]
    simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

private noncomputable def keyPreFactor (h2u : IsUnit (2 : 𝒪[F]))
    {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ) (ϖ : Fˣ) {n : ℕ}
    (α : Fin n → 𝒪[F]ˣ) (e : Fin n → ℤ) (s : ℂ) (tval : ℕ)
    (σ : Equiv.Perm (Fin n)) (L : List (Finset (Fin n))) (k : ℕ) (ν : Fin k → ℤ) : ℂ :=
  let q : ℕ := Nat.card 𝓀[F]
  weilConstant hψ (two_ne_zero_of_isUnit_int h2u) ϖ ^ (n - tval) *
    (1 - (q : ℂ)⁻¹) ^ twoCycleCount σ * (q : ℂ) ^ (-(twoCycleCount σ : ℤ)) *
    (q : ℂ) ^ (-((partitionInversion L + sigmaCrossing σ L : ℕ) : ℤ)) *
    (1 - (q : ℂ)⁻¹) ^ (∑ l ∈ Finset.Ico k L.length, blockFixedCount σ (L.getD l ∅)) *
    ∏ l : Fin k,
      let lam : ℤ := ∑ j ∈ Finset.univ.filter (· ≤ l), ν j
      chiNegOne h2u ϖ ^ (ν l * ((tailCount L l.val : ℤ) - (tailCount L k : ℤ))) *
      (q : ℂ) ^ ((ν l : ℂ) *
          ((s * (tailCount L l.val : ℂ) - (tailTriangular L l.val : ℂ)) -
           (s * (tailCount L k : ℂ) - (tailTriangular L k : ℂ))) +
        (rhoTildeTwo σ (L.getD l.val ∅) e lam : ℂ) / 2) *
      ∏ i ∈ (L.getD l.val ∅).filter (fun i ↦ σ i = i),
        xiFactorChi q (chiUnit h2u ϖ) (chiNegOne h2u ϖ) α e i lam

private lemma orbitTerm_sum_bool [MeasurableSpace F] [BorelSpace F] (h2u : IsUnit (2 : 𝒪[F]))
    {δ : 𝒪[F]ˣ} (hδ : ¬ IsSquare δ) {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    (hc : addCharConductor hψ = 0) {ϖ : Fˣ} (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1)
    {n : ℕ} (t : Fin (n + 1)) (ht : 0 < t.val) (α : Fin n → 𝒪[F]ˣ) {e : Fin n → ℤ}
    (he : ∀ i : Fin n, 0 ≤ e i) (K : ContribKey n t e) (m : Fin (K.L.1.length - K.k.1) → ℕ)
    (s : ℂ) :
    let σ := K.σ.1; let L := K.L.1; let k := K.k.1; let ν := K.ν.1
    let hk := contribKey_k_lt ht K; let q : ℕ := Nat.card 𝓀[F]
    (∑ b : ↥(Finset.univ.filter fun i : Fin n ↦ σ i = i) → Bool,
      orbitTerm ϖ ψ (ramifiedQuadChar h2u ϖ)
        (symDiagonal fun i ↦ ((α i : 𝒪[F]) : F) * (ϖ : F) ^ (e i))
        σ (lamToH L (lamOfNuM hk ν m)) (epsOfBool δ σ b) s) =
      keyPreFactor h2u hψ ϖ α e s t.val σ L k ν *
        (q : ℂ) ^ (-(m ⟨0, Nat.sub_pos_of_lt hk⟩ : ℤ) * (tailTriangular L k : ℤ) -
          ∑ j ∈ Finset.univ.filter (fun j : Fin (L.length - k) ↦ 0 < j.val),
            ((m j : ℤ) + 1) * (tailTriangular L (k + j.val) : ℤ)) := by
  classical
  intro σ L k ν hk q
  have hσ := K.σ.2; have hL := mem_sigmaPartitions_iff.mp K.L.2
  have htc := (Finset.mem_filter.mp K.k.2).2; have hν := K.ν.2
  have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.card_pos (α := 𝓀[F])).ne'
  have h1mq_ne : (1 - (q : ℂ)⁻¹) ≠ 0 := fun h0 ↦ by
    have hlt : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[F])
    have hpos : (0 : ℝ) < 1 - (q : ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hlt)
    have hre := congrArg Complex.re h0; simp at hre; linarith
  rw [Finset.sum_congr rfl fun b _ ↦ orbitTerm_single h2u hψ hc hϖ t ht α he K m b s,
    ← Finset.mul_sum, sum_bool_prod_fixed hδ σ,
    prod_fixed_split_blocks h2u hδ hψ hc hϖ hL hk α he hν m]
  set h := lamToH L (lamOfNuM hk ν m)
  set Slt := Finset.univ.filter (fun l : Fin L.length ↦ l.val < k)
  set Sge := Finset.univ.filter (fun l : Fin L.length ↦ k ≤ l.val)
  set c1lt := ∑ l ∈ Slt, blockFixedCount σ L[l]
  set c1ge := ∑ l ∈ Sge, blockFixedCount σ L[l]
  set sumNegH := ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ h i < 0), h i
  set sumStep := ∑ l : Fin L.length, stepOfNuM hk ν m l * (tailTriangular L l.val : ℤ)
  set sumFixLt : ℂ := ∑ l ∈ Slt, ∑ i ∈ L[l].filter (fun i ↦ σ i = i),
    ((fixedOffDiagExpTwo e i (lamOfNuM hk ν m l) + min (e i + lamOfNuM hk ν m l) 0 : ℤ) : ℂ) / 2
  set wc := weilConstant hψ (two_ne_zero_of_isUnit_int h2u) ϖ
  set cn := chiNegOne h2u ϖ
  have hc_sum := two_mul_c2Neg_add_c1Neg_eq hσ hL hk hν m t.val htc
    (card_nonneg_lamToH hL hk hν m)
  have hsum_neg_h := sum_neg_h_eq hL hk hν m
  have hstep_tri := sum_step_mul_tailTriangular_eq hk L ν m
  have h2_cancel : (2 : ℂ)⁻¹ ^ fixedCount σ * (2 : ℂ) ^ c1lt * (2 : ℂ) ^ c1ge = 1 := by
    rw [mul_assoc, ← pow_add, ← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by
        omega), show Slt ∪ Sge = Finset.univ from by ext l; simp [Slt, Sge]; omega,
      show (∑ l : Fin L.length, blockFixedCount σ L[l]) = fixedCount σ from by
        rw [fixedCount_def, biUnion_blocks_filter_fixed hL,
          Finset.card_biUnion (pairwiseDisjoint_blocks_filter hL _ _)]
        dsimp only [L, σ]; simp only [blockFixedCount_def],
      ← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
  have hweil_pow : cn ^ c2Neg σ h * wc ^ c1lt = wc ^ (n - t.val) := by
    have hαsq : wc ^ 2 = cn := by
      dsimp only [wc, cn]
      rw [weilConstant_sq_uniformizer hψ hc h2u hϖ, chiNegOne_def, ramifiedQuadChar_apply]; rfl
    rw [← hαsq, ← pow_mul, mul_comm 2 (c2Neg σ h), ← pow_add, add_comm (c2Neg σ h * 2),
      mul_comm (c2Neg σ h) 2, hc_sum]
  have h1mq_c2 : (1 - (q : ℂ)⁻¹) ^ (2 * twoCycleCount σ) *
      (1 - (q : ℂ)⁻¹) ^ (-(twoCycleCount σ : ℤ)) = (1 - (q : ℂ)⁻¹) ^ twoCycleCount σ := by
    rw [← zpow_natCast (1 - (q : ℂ)⁻¹) (2 * twoCycleCount σ),
      ← zpow_natCast (1 - (q : ℂ)⁻¹) (twoCycleCount σ), ← zpow_add₀ h1mq_ne]
    congr 1; push_cast; ring
  have hIco_fix : c1ge = ∑ l ∈ Finset.Ico k L.length, blockFixedCount σ (L.getD l ∅) :=
    Finset.sum_bij (fun l _ ↦ l.val)
      (fun l hl ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hl).2, l.isLt⟩)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun l hl ↦ ⟨⟨l, (Finset.mem_Ico.mp hl).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hl).1⟩, rfl⟩)
      fun l _ ↦ by rw [List.getD_eq_getElem _ _ l.isLt, Fin.getElem_fin]
  have hchi_sum : cn ^ sumNegH =
      ∏ l : Fin k, cn ^ (ν l * ((tailCount L l.val : ℤ) - (tailCount L k : ℤ))) := by
    rw [show sumNegH = _ from hsum_neg_h, zpow_sum_eq_prod _ (chiNegOne_ne_zero h2u ϖ)]
  have hrho := two_mul_twoCycleExp_add_fixed_lt_eq_sum_rhoTildeTwo_lt hσ hL k he
    (lamOfNuM hk ν m) h (fun l _ hi ↦ lamToH_apply_of_mem hL _ hi)
    (fun l hlk ↦ by
      rw [lamOfNuM_lt hk ν m hlk]; simp only [Fin.getElem_fin]
      rw [← List.getD_eq_getElem _ _ (lt_trans hlk hk)]
      exact ((mem_nuIndexSet_iff.mp hν).2 ⟨l.val, hlk⟩).1)
    fun l hkl ↦ not_lt.mp fun hlt ↦
      absurd ((lamOfNuM_lt_zero_iff hk hν m l).mp hlt) (not_lt.mpr hkl)
  have hrho_c : (twoCycleExp σ h e : ℂ) + sumFixLt =
      ∑ l : Fin k, (rhoTildeTwo σ (L.getD l.val ∅) e
        (lamOfNuM hk ν m ⟨l.val, lt_trans l.isLt hk⟩) : ℂ) / 2 := by
    have hcast : ((2 * twoCycleExp σ h e + ∑ l ∈ Slt, ∑ i ∈ L[l].filter (fun i ↦ σ i = i),
        (fixedOffDiagExpTwo e i (lamOfNuM hk ν m l) + min (e i + lamOfNuM hk ν m l) 0) : ℤ) : ℂ) =
        ((∑ l ∈ Slt, rhoTildeTwo σ L[l] e (lamOfNuM hk ν m l) : ℤ) : ℂ) := by exact_mod_cast hrho
    push_cast at hcast
    rw [show (twoCycleExp σ h e : ℂ) + sumFixLt =
        ∑ l ∈ Slt, (rhoTildeTwo σ L[l] e (lamOfNuM hk ν m l) : ℂ) / 2 from by
      dsimp only [sumFixLt]; simp_rw [← Finset.sum_div, Int.cast_add]
      linear_combination hcast / 2, fin_sum_filter_lt hk.le]
    exact Finset.sum_congr rfl fun l _ ↦ by
      simp only [Fin.getElem_fin]; rw [← List.getD_eq_getElem _ _ (lt_trans l.isLt hk)]
  have hq_exp : (q : ℂ) ^ (s * (sumNegH : ℂ)) *
      (q : ℂ) ^ (-(↑(n * (n - 1) / 2) : ℤ) + twoCycleExp σ h e) *
      (q : ℂ) ^ (↑(n * (n - 1) / 2) - (partitionInversion L : ℤ) - (sigmaCrossing σ L : ℤ) -
        (twoCycleCount σ : ℤ) - sumStep) * (q : ℂ) ^ sumFixLt =
      (q : ℂ) ^ (-(twoCycleCount σ : ℤ)) *
        (q : ℂ) ^ (-((partitionInversion L + sigmaCrossing σ L : ℕ) : ℤ)) *
        (∏ l : Fin k, (q : ℂ) ^ ((ν l : ℂ) *
            ((s * (tailCount L l.val : ℂ) - (tailTriangular L l.val : ℂ)) -
             (s * (tailCount L k : ℂ) - (tailTriangular L k : ℂ))) +
          (rhoTildeTwo σ (L.getD l.val ∅) e
            (lamOfNuM hk ν m ⟨l.val, lt_trans l.isLt hk⟩) : ℂ) / 2)) *
        (q : ℂ) ^ (-(m ⟨0, Nat.sub_pos_of_lt hk⟩ : ℤ) * (tailTriangular L k : ℤ) -
          ∑ j ∈ Finset.univ.filter (fun j : Fin (L.length - k) ↦ 0 < j.val),
            ((m j : ℤ) + 1) * (tailTriangular L (k + j.val) : ℤ)) := by
    simp_rw [← Complex.cpow_intCast, ← Complex.cpow_add _ _ hq_ne]
    rw [← cpow_sum_eq_prod _ hq_ne, ← Complex.cpow_add _ _ hq_ne, ← Complex.cpow_add _ _ hq_ne]
    congr 1; rw [show sumNegH = _ from hsum_neg_h, sub_eq_add_neg (_ - _ - _ - _),
      show -sumStep = _ from hstep_tri]; push_cast
    rw [Finset.mul_sum, Finset.sum_add_distrib]
    have hsum_combine :
        (∑ j : Fin k, s * ((ν j : ℂ) * ((tailCount L j.val : ℂ) - (tailCount L k : ℂ)))) +
        (∑ j : Fin k, (ν j : ℂ) * ((tailTriangular L k : ℂ) - (tailTriangular L j.val : ℂ))) +
        (∑ l : Fin k, (rhoTildeTwo σ (L.getD l.val ∅) e
          (lamOfNuM hk ν m ⟨l.val, lt_trans l.isLt hk⟩) : ℂ) / 2) =
        (∑ l : Fin k, (ν l : ℂ) * ((s * (tailCount L l.val : ℂ) -
            (tailTriangular L l.val : ℂ)) -
          (s * (tailCount L k : ℂ) - (tailTriangular L k : ℂ)))) +
          ∑ l : Fin k, (rhoTildeTwo σ (L.getD l.val ∅) e
            (lamOfNuM hk ν m ⟨l.val, lt_trans l.isLt hk⟩) : ℂ) / 2 := by
      rw [← Finset.sum_add_distrib]; congr 1; exact Finset.sum_congr rfl fun l _ ↦ by ring
    linear_combination hrho_c + hsum_combine
  let A2 := (2 : ℂ)⁻¹ ^ fixedCount σ * (2 : ℂ) ^ c1lt * (2 : ℂ) ^ c1ge
  let Aw := cn ^ c2Neg σ h * wc ^ c1lt
  let A1 := (1 - (q : ℂ)⁻¹) ^ (2 * twoCycleCount σ) *
    (1 - (q : ℂ)⁻¹) ^ (-(twoCycleCount σ : ℤ))
  let Aq := (q : ℂ) ^ (s * (sumNegH : ℂ)) *
    (q : ℂ) ^ (-↑(n * (n - 1) / 2) + twoCycleExp σ h e) *
    (q : ℂ) ^ (↑(n * (n - 1) / 2) - (partitionInversion L : ℤ) -
      (sigmaCrossing σ L : ℤ) - (twoCycleCount σ : ℤ) - sumStep) * (q : ℂ) ^ sumFixLt
  trans A2 * Aw * A1 * Aq * (1 - (q : ℂ)⁻¹) ^ c1ge * cn ^ sumNegH *
      ∏ l : Fin k, ∏ i ∈ (L.getD l.val ∅).filter (fun i ↦ σ i = i),
        xiFactorChi q (chiUnit h2u ϖ) cn α e i (lamOfNuM hk ν m ⟨l.val, lt_trans l.isLt hk⟩)
  · dsimp only [A2, Aw, A1, Aq, c1lt, c1ge, sumNegH, sumStep, sumFixLt, wc, cn, σ, L, k, ν, h, q]
    ring
  · dsimp only [A2, Aw, A1, Aq]
    rw [h2_cancel, one_mul, hweil_pow, h1mq_c2, hq_exp, hIco_fix, hchi_sum]
    have hlam_lt : ∀ l : Fin k, lamOfNuM hk ν m ⟨l.val, lt_trans l.isLt hk⟩ =
        ∑ j ∈ Finset.univ.filter (· ≤ l), ν j := fun l ↦ lamOfNuM_lt hk ν m l.isLt
    simp only [hlam_lt]
    conv_rhs => dsimp only [keyPreFactor]; rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    dsimp only [wc, cn]; ring

private lemma tailTriangular_pos_of_lt {n : ℕ} {σ : Equiv.Perm (Fin n)}
    {L : List (Finset (Fin n))} (hL : IsSigmaPartition σ L) {l : ℕ} (hl : l < L.length) :
    0 < tailTriangular L l := by
  obtain ⟨_, hi⟩ := ((isSigmaPartition_def σ L).mp hL).1 L[l] (List.getElem_mem hl)
  have hcard_pos : (0 : ℤ) < (L[l].card : ℤ) := by
    exact_mod_cast Finset.Nonempty.card_pos ⟨_, hi⟩
  have hc : 0 < tailCount L l := by
    rw [← Int.ofNat_lt]
    change (0 : ℤ) < (tailCount L l : ℤ)
    rw [tailCount_eq_sum_filter_le L l]
    exact lt_of_lt_of_le hcard_pos
      (Finset.single_le_sum (fun j _ ↦ Int.natCast_nonneg (L[j].card))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ (⟨l, hl⟩ : Fin L.length), le_rfl⟩))
  rw [tailTriangular_def]; have h1 : 2 ≤ tailCount L l * (tailCount L l + 1) := by nlinarith
  omega

private lemma hasSum_m_tail_series {n : ℕ} {σ : Equiv.Perm (Fin n)} {L : List (Finset (Fin n))}
    (hL : IsSigmaPartition σ L) {k : ℕ} (hk : k < L.length) (q : ℕ) (hq : 1 < q) :
    HasSum (fun m : Fin (L.length - k) → ℕ ↦
        (q : ℂ) ^ (-(m ⟨0, Nat.sub_pos_of_lt hk⟩ : ℤ) * (tailTriangular L k : ℤ) -
          ∑ j ∈ Finset.univ.filter (fun j : Fin (L.length - k) ↦ 0 < j.val),
            ((m j : ℤ) + 1) * (tailTriangular L (k + j.val) : ℤ)))
      ((q : ℂ) ^ tailTriangular L k /
        ∏ l ∈ Finset.Ico k L.length, ((q : ℂ) ^ tailTriangular L l - 1)) := by
  have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let N := L.length - k; have hN : 0 < N := Nat.sub_pos_of_lt hk; let j0 : Fin N := ⟨0, hN⟩
  set Spos := Finset.univ.filter (fun j : Fin N ↦ 0 < j.val)
  let c : Fin N → ℂ := fun j ↦ (q : ℂ) ^ (-(tailTriangular L (k + j.val) : ℤ))
  have hc_norm : ∀ j : Fin N, ‖c j‖ < 1 := fun j ↦ by
    have hpos := tailTriangular_pos_of_lt hL (by omega : k + j.val < L.length)
    dsimp only [c]; rw [Complex.norm_zpow, Complex.norm_natCast, _root_.zpow_neg, zpow_natCast]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by exact_mod_cast hq : (1 : ℝ) < q) hpos.ne')
  have hsplit : (Finset.univ : Finset (Fin N)) = insert j0 Spos := by
    ext j; simp only [Spos, Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and,
      true_iff, Fin.ext_iff, j0]; omega
  have hnot : j0 ∉ Spos := by simp [Spos, j0]
  have hterm_eq : ∀ m : Fin N → ℕ,
      (q : ℂ) ^ (-(m j0 : ℤ) * (tailTriangular L k : ℤ) -
        ∑ j ∈ Spos, ((m j : ℤ) + 1) * (tailTriangular L (k + j.val) : ℤ)) =
      (∏ j ∈ Spos, c j) * (∏ j : Fin N, c j ^ m j) := fun m ↦ by
    rw [sub_eq_add_neg, zpow_add₀ hq_ne, show (q : ℂ) ^ (-(m j0 : ℤ) * (tailTriangular L k : ℤ)) =
        c j0 ^ m j0 from by dsimp only [c, j0]; rw [add_zero, ← zpow_natCast ((q : ℂ) ^ _),
          ← _root_.zpow_mul]; congr 1; ring,
      show (q : ℂ) ^ (-∑ j ∈ Spos, ((m j : ℤ) + 1) * (tailTriangular L (k + j.val) : ℤ)) =
        ∏ j ∈ Spos, (c j * c j ^ m j) from by
        rw [← Finset.sum_neg_distrib, zpow_sum_eq_prod _ hq_ne]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        dsimp only [c]; rw [← zpow_natCast ((q : ℂ) ^ _), ← _root_.zpow_mul, ← zpow_add₀ hq_ne]
        congr 1; ring, Finset.prod_mul_distrib]
    conv_rhs => rhs; rw [hsplit, Finset.prod_insert hnot]
    ring
  have hsum := HasSum.congr_fun
    (HasSum.mul_left (∏ j ∈ Spos, c j) (hasSum_fin_pi_geometric c hc_norm).1) hterm_eq
  have hval_eq : (∏ j ∈ Spos, c j) * (∏ j : Fin N, (1 - c j)⁻¹) =
      (q : ℂ) ^ tailTriangular L k /
        ∏ l ∈ Finset.Ico k L.length, ((q : ℂ) ^ tailTriangular L l - 1) := by
    conv_lhs => rhs; rw [hsplit, Finset.prod_insert hnot]
    have h0_inv : (1 - c j0)⁻¹ =
        (q : ℂ) ^ tailTriangular L k / ((q : ℂ) ^ tailTriangular L k - 1) := by
      dsimp only [c, j0]; rw [add_zero, _root_.zpow_neg, zpow_natCast]
      have hpow_ne : (q : ℂ) ^ tailTriangular L k ≠ 0 := pow_ne_zero _ hq_ne
      have hsub_ne : (q : ℂ) ^ tailTriangular L k - 1 ≠ 0 := fun h0 ↦ by
        have hnorm := congrArg (fun z : ℂ ↦ ‖z‖) (sub_eq_zero.mp h0)
        rw [norm_pow, norm_one] at hnorm
        have h1lt : (1 : ℝ) < ‖(q : ℂ)‖ := by rw [Complex.norm_natCast]; exact_mod_cast hq
        linarith [one_lt_pow₀ h1lt (tailTriangular_pos_of_lt hL hk).ne']
      field_simp [hpow_ne, hsub_ne]
    have hrest_inv : ∀ j ∈ Spos,
        c j * (1 - c j)⁻¹ = ((q : ℂ) ^ tailTriangular L (k + j.val) - 1)⁻¹ := fun j _ ↦ by
      dsimp only [c]; rw [_root_.zpow_neg, zpow_natCast]
      field_simp [pow_ne_zero (tailTriangular L (k + j.val)) hq_ne]
    rw [show (∏ j ∈ Spos, c j) * ((1 - c j0)⁻¹ * ∏ j ∈ Spos, (1 - c j)⁻¹) =
        (1 - c j0)⁻¹ * ∏ j ∈ Spos, (c j * (1 - c j)⁻¹) by
        rw [mul_left_comm, ← Finset.prod_mul_distrib], h0_inv, Finset.prod_congr rfl hrest_inv,
      show (∏ l ∈ Finset.Ico k L.length, ((q : ℂ) ^ tailTriangular L l - 1)) =
        ((q : ℂ) ^ tailTriangular L k - 1) *
          ∏ j ∈ Spos, ((q : ℂ) ^ tailTriangular L (k + j.val) - 1) from by
        rw [show Finset.Ico k L.length = insert k (Finset.Ico (k + 1) L.length) from by
            ext l; simp only [Finset.mem_Ico, Finset.mem_insert]; omega,
          Finset.prod_insert (by simp)]
        congr 1; refine (Finset.prod_bij (fun j _ ↦ k + j.val)
          (fun j hj ↦ Finset.mem_Ico.mpr ⟨by have := (Finset.mem_filter.mp hj).2; omega,
            by have := j.isLt; dsimp only [N] at *; omega⟩)
          (fun _ _ _ _ heq ↦ Fin.ext (by omega))
          (fun l hl ↦ ⟨⟨l - k, by have := Finset.mem_Ico.mp hl; dsimp only [N]; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by have := Finset.mem_Ico.mp hl; dsimp; omega⟩,
            by have := Finset.mem_Ico.mp hl; dsimp; omega⟩)
          fun _ _ ↦ rfl).symm,
      Finset.prod_inv_distrib, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_assoc]
  rwa [hval_eq] at hsum

private lemma hasSum_sigma4_finset {α β γ : Type*} {δ : γ → Type*}
    (S₁ : Finset α) (S₂ : α → Finset β) (S₃ : α → β → Finset γ)
    (S₄ : (a : α) → (b : β) → (c : γ) → Finset (δ c))
    (F : (a : α) → β → (c : γ) → δ c → ℂ) (L : ℂ)
    (h : HasSum (fun p : (a : S₁) × (b : S₂ a.1) × (c : S₃ a.1 b.1) × S₄ a.1 b.1 c.1 ↦
      F p.1.1 p.2.1.1 p.2.2.1.1 p.2.2.2.1) L) :
    L = ∑ a ∈ S₁, ∑ b ∈ S₂ a, ∑ c ∈ S₃ a b, ∑ d ∈ S₄ a b c, F a b c d := by
  rw [h.unique (hasSum_fintype _), Fintype.sum_sigma,
    Finset.sum_coe_sort (M := ℂ) S₁ (fun a ↦ ∑ y : (b : S₂ a) × (c : S₃ a b.1) × S₄ a b.1 c.1,
      F a y.1.1 y.2.1.1 y.2.2.1)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Fintype.sum_sigma,
    Finset.sum_coe_sort (M := ℂ) (S₂ a) (fun b ↦ ∑ y : (c : S₃ a b) × S₄ a b c.1,
      F a b y.1.1 y.2.1)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Fintype.sum_sigma,
    Finset.sum_coe_sort (M := ℂ) (S₃ a b) (fun c ↦ ∑ d : S₄ a b c, F a b c d.1)]
  exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_coe_sort (M := ℂ) (S₄ a b c) (F a b c)

/-- **`v2` Theorems 1.1 and 4.1** (`v1` Theorems 1.2 and 5.1;
`On_the_calculation_of_the_ramified_Siegel_series_250901.tex:218-237, 871-1232`, diagonal $B$,
$0 < t \le n$): explicit combinatorial formula for the ramified Siegel series $S_t(B, s)^\chi$
when $B = \mathrm{diag}(\alpha_1 \pi^{e_1}, \dots, \alpha_n \pi^{e_n})$ with $e_i \ge 0$ and
$0 < t \le n$. -/
theorem siegelSeries_chi_explicit_diag_of_pos [MeasurableSpace F] [BorelSpace F]
    (h2u : IsUnit (2 : 𝒪[F])) {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    (hc : addCharConductor hψ = 0) {ϖ : Fˣ}
    (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1)
    {n : ℕ} (t : Fin (n + 1)) (ht : 0 < t.val) (α : Fin n → 𝒪[F]ˣ)
    {e : Fin n → ℤ} (he : ∀ i : Fin n, 0 ≤ e i) (s : ℂ) :
    let B : symSubmodule F n :=
      symDiagonal fun i ↦ ((α i : 𝒪[F]) : F) * (ϖ : F) ^ (e i)
    siegelSeries h2u ψ (ramifiedQuadChar h2u ϖ) (ramifiedQuadChar_sq h2u ϖ) t B s =
      explicitSiegelSeriesChi h2u hψ ϖ t.val α e s := by
  classical
  intro B; obtain ⟨δ, hδ⟩ := exists_nonsquare_unit (F := F) h2u
  have hhas := siegelSeries_hasSum h2u hδ hϖ (isOrderZeroAddChar_of_conductor_zero hψ hc)
    (ramifiedQuadChar h2u ϖ) (ramifiedQuadChar_sq h2u ϖ) t α e s
  let fOrb : (K : ContribKey n t e) × (Fin (K.L.1.length - K.k.1) → ℕ) ×
      (↥(Finset.univ.filter fun i : Fin n ↦ K.σ.1 i = i) → Bool) → ℂ := fun x ↦
    orbitTerm ϖ ψ (ramifiedQuadChar h2u ϖ) B x.1.σ.1
      (lamToH x.1.L.1 (lamOfNuM (contribKey_k_lt ht x.1) x.1.ν.1 x.2.1))
      (epsOfBool δ x.1.σ.1 x.2.2) s
  have hhas_eq : HasSum fOrb
      (siegelSeries h2u ψ (ramifiedQuadChar h2u ϖ) (ramifiedQuadChar_sq h2u ϖ) t B s) :=
    HasSum.congr_fun ((Equiv.hasSum_iff (contribOrbitEquiv hδ ht he).symm).mpr hhas)
      fun x ↦ by dsimp only [Function.comp_def, fOrb]; rw [contribOrbitEquiv_symm_apply]
  let eAssoc : ((p : (K : ContribKey n t e) × (Fin (K.L.1.length - K.k.1) → ℕ)) ×
      (↥(Finset.univ.filter fun i : Fin n ↦ p.1.σ.1 i = i) → Bool)) ≃
      ((K : ContribKey n t e) × (Fin (K.L.1.length - K.k.1) → ℕ) ×
      (↥(Finset.univ.filter fun i : Fin n ↦ K.σ.1 i = i) → Bool)) :=
    ⟨fun x ↦ ⟨x.1.1, x.1.2, x.2⟩, fun y ↦ ⟨⟨y.1, y.2.1⟩, y.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hsum_eps : HasSum (fun x : (K : ContribKey n t e) × (Fin (K.L.1.length - K.k.1) → ℕ) ↦
      ∑ b : ↥(Finset.univ.filter fun i : Fin n ↦ x.1.σ.1 i = i) → Bool,
        fOrb ⟨x.1, x.2, b⟩)
      (siegelSeries h2u ψ (ramifiedQuadChar h2u ϖ) (ramifiedQuadChar_sq h2u ϖ) t B s) :=
    ((Equiv.hasSum_iff eAssoc).mpr hhas_eq).sigma fun _ ↦ hasSum_fintype _
  let q := Nat.card 𝓀[F]
  let keyFun : (σ : Equiv.Perm (Fin n)) → (L : List (Finset (Fin n))) →
      (k : ℕ) → (Fin k → ℤ) → ℂ := fun σ L k ν ↦
    keyPreFactor h2u hψ ϖ α e s t.val σ L k ν *
      ((q : ℂ) ^ tailTriangular L k /
        ∏ l ∈ Finset.Ico k L.length, ((q : ℂ) ^ tailTriangular L l - 1))
  have hhas_m : ∀ K : ContribKey n t e,
      HasSum (fun m : Fin (K.L.1.length - K.k.1) → ℕ ↦
        ∑ b : ↥(Finset.univ.filter fun i : Fin n ↦ K.σ.1 i = i) → Bool, fOrb ⟨K, m, b⟩)
        (keyFun K.σ.1 K.L.1 K.k.1 K.ν.1) := fun K ↦ by
    have hk := contribKey_k_lt ht K; have hL := mem_sigmaPartitions_iff.mp K.L.2
    exact HasSum.congr_fun (HasSum.mul_left
      (keyPreFactor h2u hψ ϖ α e s t.val K.σ.1 K.L.1 K.k.1 K.ν.1)
      (hasSum_m_tail_series hL hk q (Finite.one_lt_card : 1 < q))) fun m ↦ by
        dsimp only [fOrb]; rw [orbitTerm_sum_bool h2u hδ hψ hc hϖ t ht α he K m s]
  have hsum_key : HasSum (fun p : (σ : {σ // σ ∈ involutionSet n}) ×
      (L : {L // L ∈ sigmaPartitions n σ.1}) ×
      (k : {k // k ∈ (Finset.range (L.1.length + 1)).filter
        (fun k ↦ tailCount L.1 k = t.val)}) ×
      {ν // ν ∈ nuIndexSet σ.1 L.1 k.1 e} ↦ keyFun p.1.1 p.2.1.1 p.2.2.1.1 p.2.2.2.1)
      (siegelSeries h2u ψ (ramifiedQuadChar h2u ϖ) (ramifiedQuadChar_sq h2u ϖ) t B s) :=
    HasSum.congr_fun ((Equiv.hasSum_iff (contribKeyEquiv n t e).symm).mpr
      (hsum_eps.sigma hhas_m)) fun p ↦ by
        dsimp only [Function.comp_def]; rw [contribKeyEquiv_symm_apply]
  have huniq := hasSum_sigma4_finset (involutionSet n) (sigmaPartitions n)
    (fun _ L ↦ (Finset.range (L.length + 1)).filter (fun k ↦ tailCount L k = t.val))
    (fun σ L k ↦ nuIndexSet σ L k e) keyFun _ hsum_key
  rw [huniq, explicitSiegelSeriesChi_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun L _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  dsimp only [keyFun, keyPreFactor]; ring

/-- **`v2` Theorems 1.1 and 4.1** (`v1` Theorems 1.2 and 5.1;
`On_the_calculation_of_the_ramified_Siegel_series_250901.tex:218-237, 871-1232`, general
$\mathrm{GL}_n(\mathfrak{o}_F)$-congruent $B$, $0 < t \le n$): explicit combinatorial formula for
$S_t(B, s)^\chi$ when
$B = {}^{\mathrm{T}} U\,\mathrm{diag}(\alpha_1 \pi^{e_1}, \dots, \alpha_n \pi^{e_n})\,U$ with
$U \in \mathrm{GL}_n(\mathfrak{o}_F)$, $e_i \ge 0$, and $0 < t \le n$. -/
theorem siegelSeries_chi_explicit_of_pos [MeasurableSpace F] [BorelSpace F]
    (h2u : IsUnit (2 : 𝒪[F])) {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    (hc : addCharConductor hψ = 0) {ϖ : Fˣ}
    (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1)
    {n : ℕ} (t : Fin (n + 1)) (ht : 0 < t.val) (U : GL (Fin n) 𝒪[F])
    (α : Fin n → 𝒪[F]ˣ) {e : Fin n → ℤ} (he : ∀ i : Fin n, 0 ≤ e i) (s : ℂ) :
    let B : symSubmodule F n := symCongrTranspose (U.val.map (algebraMap 𝒪[F] F))
      (symDiagonal fun i ↦ ((α i : 𝒪[F]) : F) * (ϖ : F) ^ (e i))
    siegelSeries h2u ψ (ramifiedQuadChar h2u ϖ) (ramifiedQuadChar_sq h2u ϖ) t B s =
      explicitSiegelSeriesChi h2u hψ ϖ t.val α e s := by
  intro B; rw [siegelSeries_symCongrTranspose]
  exact siegelSeries_chi_explicit_diag_of_pos h2u hψ hc hϖ t ht α he s

/-- **`v2` Theorems 1.1 and 4.1** (`v1` Theorems 1.2 and 5.1;
`On_the_calculation_of_the_ramified_Siegel_series_250901.tex:218-237, 871-1232`, diagonal $B$,
$0 \le t \le n$): explicit combinatorial formula for $S_t(B, s)^\chi$ when
$B = \mathrm{diag}(\alpha_1 \pi^{e_1}, \dots, \alpha_n \pi^{e_n})$ with $e_i \ge 0$ and all
$0 \le t \le n$. -/
theorem siegelSeries_chi_explicit_diag [MeasurableSpace F] [BorelSpace F]
    (h2u : IsUnit (2 : 𝒪[F])) {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    (hc : addCharConductor hψ = 0) {ϖ : Fˣ}
    (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1)
    {n : ℕ} (t : Fin (n + 1)) (α : Fin n → 𝒪[F]ˣ)
    {e : Fin n → ℤ} (he : ∀ i : Fin n, 0 ≤ e i) (s : ℂ) :
    let B : symSubmodule F n :=
      symDiagonal fun i ↦ ((α i : 𝒪[F]) : F) * (ϖ : F) ^ (e i)
    siegelSeries h2u ψ (ramifiedQuadChar h2u ϖ) (ramifiedQuadChar_sq h2u ϖ) t B s =
      explicitSiegelSeriesChi h2u hψ ϖ t.val α e s := by
  intro B
  rcases Nat.eq_zero_or_pos t.val with ht0 | htpos
  · obtain rfl : t = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext ht0
    change siegelSeries h2u ψ (ramifiedQuadChar h2u ϖ) (ramifiedQuadChar_sq h2u ϖ)
        ⟨0, Nat.zero_lt_succ n⟩ B s = explicitSiegelSeriesChi h2u hψ ϖ 0 α e s
    rw [explicitSiegelSeriesChi_zero]
    exact siegelSeries_zero_chi_explicit_diag h2u hψ hc hϖ α e s
  · exact siegelSeries_chi_explicit_diag_of_pos h2u hψ hc hϖ t htpos α he s

/-- **`v2` Theorems 1.1 and 4.1** (`v1` Theorems 1.2 and 5.1;
`On_the_calculation_of_the_ramified_Siegel_series_250901.tex:218-237, 871-1232`, general
$\mathrm{GL}_n(\mathfrak{o}_F)$-congruent $B$, $0 \le t \le n$): explicit combinatorial formula for
$S_t(B, s)^\chi$ when
$B = {}^{\mathrm{T}} U\,\mathrm{diag}(\alpha_1 \pi^{e_1}, \dots, \alpha_n \pi^{e_n})\,U$ with
$U \in \mathrm{GL}_n(\mathfrak{o}_F)$, $e_i \ge 0$, and all $0 \le t \le n$. -/
theorem siegelSeries_chi_explicit [MeasurableSpace F] [BorelSpace F]
    (h2u : IsUnit (2 : 𝒪[F])) {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    (hc : addCharConductor hψ = 0) {ϖ : Fˣ}
    (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1)
    {n : ℕ} (t : Fin (n + 1)) (U : GL (Fin n) 𝒪[F])
    (α : Fin n → 𝒪[F]ˣ) {e : Fin n → ℤ} (he : ∀ i : Fin n, 0 ≤ e i) (s : ℂ) :
    let B : symSubmodule F n := symCongrTranspose (U.val.map (algebraMap 𝒪[F] F))
      (symDiagonal fun i ↦ ((α i : 𝒪[F]) : F) * (ϖ : F) ^ (e i))
    siegelSeries h2u ψ (ramifiedQuadChar h2u ϖ) (ramifiedQuadChar_sq h2u ϖ) t B s =
      explicitSiegelSeriesChi h2u hψ ϖ t.val α e s := by
  intro B; rw [siegelSeries_symCongrTranspose]
  exact siegelSeries_chi_explicit_diag h2u hψ hc hϖ t α he s

/-- **`v2` Theorems 1.1 and 4.1** (`v1` Theorems 1.2 and 5.1;
`On_the_calculation_of_the_ramified_Siegel_series_250901.tex:218-237, 871-1232`, arbitrary
integral nondegenerate $B$, $0 \le t \le n$): explicit combinatorial formula for $S_t(B, s)^\chi$
for any $B \in \mathrm{Sym}_n(\mathfrak{o}_F) \cap S_n(F)$ via Jordan splitting. -/
theorem siegelSeries_chi_exists_explicit [MeasurableSpace F] [BorelSpace F]
    (h2u : IsUnit (2 : 𝒪[F])) {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    (hc : addCharConductor hψ = 0) {ϖ : Fˣ}
    (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1)
    {n : ℕ} (t : Fin (n + 1)) {B : symSubmodule F n}
    (hB : B ∈ symLattice F n 0 ∩ nondegSymSet F n) :
    ∃ (α : Fin n → 𝒪[F]ˣ) (e : Fin n → ℤ),
      Monotone e ∧ (∀ i, 0 ≤ e i) ∧
        (∃ U : GL (Fin n) 𝒪[F],
          B = symCongrTranspose (U.val.map (algebraMap 𝒪[F] F))
            (symDiagonal fun i ↦ ((α i : 𝒪[F]) : F) * (ϖ : F) ^ (e i))) ∧
        ∀ s : ℂ,
          siegelSeries h2u ψ (ramifiedQuadChar h2u ϖ) (ramifiedQuadChar_sq h2u ϖ) t B s =
            explicitSiegelSeriesChi h2u hψ ϖ t.val α e s := by
  obtain ⟨U, α, e, hmono, hnn, hBeq⟩ := integral_jordan_splitting h2u hϖ hB
  refine ⟨α, e, hmono, hnn, ⟨U, hBeq⟩, fun s ↦ ?_⟩
  rw [hBeq]
  exact siegelSeries_chi_explicit h2u hψ hc hϖ t U α hnn s

end ExplicitSeries

/-! ### Proposition 4.1: Combinatorial Polynomial Identity -/

section Proposition51

private lemma prop51CombinatorialSum_odd_prime (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (n : ℕ) :
    prop51CombinatorialSum p n = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  let _ : MeasurableSpace ℚ_[p] := borel ℚ_[p]
  have _ : BorelSpace ℚ_[p] := ⟨rfl⟩
  have h2u : IsUnit (2 : 𝒪[ℚ_[p]]) := Padic.isUnit_two_integerRing hp2
  let ψ := padicNegStdAddChar p
  have hψ := isSmoothUnitaryAddChar_padicNegStdAddChar p
  have hc := addCharConductor_padicNegStdAddChar p
  have hψ0 := isOrderZeroAddChar_padicNegStdAddChar p
  have hp_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  let ϖ : ℚ_[p]ˣ := Units.mk0 (p : ℚ_[p]) hp_ne
  have hϖ : TauCeti.normalizedValuation ℚ_[p] ϖ = .ofAdd 1 :=
    (TauCeti.isUniformizer_def ϖ).mp (TauCeti.Padic.isUniformizer_natCast_self p)
  let α : Fin n → 𝒪[ℚ_[p]]ˣ := fun _ ↦ 1
  let e : Fin n → ℤ := fun _ ↦ 0
  let B : symSubmodule ℚ_[p] n :=
    symDiagonal fun i ↦ ((α i : 𝒪[ℚ_[p]]) : ℚ_[p]) * (ϖ : ℚ_[p]) ^ (e i)
  have hB : B ∈ symLattice ℚ_[p] n 0 := by
    rw [symLattice_zero ℚ_[p] n]; intro i j
    dsimp only [B]; rw [coe_symDiagonal]
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, α, e, zpow_zero, mul_one, Units.val_one,
        OneMemClass.coe_one, one_mem]
    · simp only [Matrix.diagonal_apply_ne _ hij, zero_mem]
  have h1 := siegelSeries_last_eq_one h2u hψ0 (ramifiedQuadChar h2u ϖ)
    (ramifiedQuadChar_sq h2u ϖ) hB 0
  have h2 := siegelSeries_chi_explicit_diag h2u hψ hc hϖ ⟨n, Nat.lt_succ_self n⟩ α
    (fun _ ↦ le_rfl) 0
  have h3 := explicitSiegelSeriesChi_self h2u hψ ϖ α e 0
  have h2' : (1 : ℂ) = explicitSiegelSeriesChi h2u hψ ϖ n α e 0 := h1.symm.trans h2
  rw [h3, Padic.natCard_residueField p] at h2'
  exact h2'.symm

private lemma tailCount_zero_eq {n : ℕ} {σ : Equiv.Perm (Fin n)} {L : List (Finset (Fin n))}
    (hL : IsSigmaPartition σ L) : tailCount L 0 = n := by
  rw [tailCount_eq_card_foldr_drop hL 0, List.drop_zero,
    ((isSigmaPartition_def σ L).mp hL).2.2.2, Finset.card_univ, Fintype.card_fin]

private lemma tailCount_strictAnti_lt {n : ℕ} {σ : Equiv.Perm (Fin n)}
    {L : List (Finset (Fin n))} (hL : IsSigmaPartition σ L) {j k : ℕ} (hjk : j < k)
    (hk : k < L.length) : tailCount L k < tailCount L j := by
  have hj : j < L.length := lt_trans hjk hk
  rw [← Int.ofNat_lt, tailCount_eq_sum_filter_le L k, tailCount_eq_sum_filter_le L j,
    Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_lt_sum (fun l _ ↦ by split_ifs <;> omega)
    ⟨⟨j, hj⟩, Finset.mem_univ _, ?_⟩
  obtain ⟨_, hi⟩ := ((isSigmaPartition_def σ L).mp hL).1 L[j] (List.getElem_mem hj)
  have hpos : (0 : ℤ) < (L[j].card : ℤ) := by
    exact_mod_cast Finset.Nonempty.card_pos ⟨_, hi⟩
  simp only [show ¬ k ≤ j by omega, ↓reduceIte, le_refl, Fin.getElem_fin]
  exact hpos

private lemma tailTriangular_strictAnti_lt {n : ℕ} {σ : Equiv.Perm (Fin n)}
    {L : List (Finset (Fin n))} (hL : IsSigmaPartition σ L) {j k : ℕ} (hjk : j < k)
    (hk : k < L.length) : tailTriangular L k < tailTriangular L j := by
  have hlt := tailCount_strictAnti_lt hL hjk hk
  rw [tailTriangular_def, tailTriangular_def]
  have he1 := Nat.mul_div_cancel' (Nat.even_mul_succ_self (tailCount L k)).two_dvd
  have he2 := Nat.mul_div_cancel' (Nat.even_mul_succ_self (tailCount L j)).two_dvd
  nlinarith

private lemma tailTriangular_le_top_of_lt {n : ℕ} {σ : Equiv.Perm (Fin n)}
    {L : List (Finset (Fin n))} (hL : IsSigmaPartition σ L) {l : ℕ} (hl : l < L.length) :
    tailTriangular L l ≤ n * (n + 1) / 2 := by
  have hle : tailCount L l ≤ n := by
    have h0 := tailCount_zero_eq hL
    rcases Nat.eq_zero_or_pos l with rfl | hpos
    · exact h0.le
    · exact (tailCount_strictAnti_lt hL hpos hl).le.trans h0.le
  rw [tailTriangular_def]
  have he1 := Nat.mul_div_cancel' (Nat.even_mul_succ_self (tailCount L l)).two_dvd
  have he2 := Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd
  nlinarith

private lemma tailTriangular_injOn {n : ℕ} {σ : Equiv.Perm (Fin n)} {L : List (Finset (Fin n))}
    (hL : IsSigmaPartition σ L) : Set.InjOn (tailTriangular L) ↑(Finset.range L.length) := by
  intro a ha b hb hab
  simp only [Finset.coe_range, Set.mem_Iio] at ha hb
  rcases lt_trichotomy a b with h | rfl | h
  · exact absurd hab.symm (tailTriangular_strictAnti_lt hL h hb).ne
  · rfl
  · exact absurd hab (tailTriangular_strictAnti_lt hL h ha).ne

/-- **`v2` Proposition 4.1** (`v1` Proposition 5.1;
`On_the_calculation_of_the_ramified_Siegel_series_250901.tex:1234-1258`, lines 1250–1258): for
every integer $q > 1$ and every $n \in \mathbb{N}$, the combinatorial sum
`prop51CombinatorialSum q n` equals $1$. -/
theorem prop51CombinatorialSum_eq_one (q : ℕ) (hq : 1 < q) (n : ℕ) :
    prop51CombinatorialSum q n = 1 := by
  let S : Finset ℕ := Finset.Icc 1 (n * (n + 1) / 2)
  let M : ℕ := (involutionSet n).sup fun σ ↦
    (sigmaPartitions n σ).sup fun L ↦ partitionInversion L + sigmaCrossing σ L
  let D : Polynomial ℂ :=
    Polynomial.X ^ (n + M) * ∏ t ∈ S, (Polynomial.X ^ t - 1)
  let N : Polynomial ℂ :=
    ∑ σ ∈ involutionSet n,
      (Polynomial.X - 1) ^ (n - twoCycleCount σ) *
      ∑ L ∈ sigmaPartitions n σ,
        Polynomial.X ^ (M - (partitionInversion L + sigmaCrossing σ L) + n * (n + 1) / 2) *
        ∏ t ∈ S \ (Finset.range L.length).image (tailTriangular L), (Polynomial.X ^ t - 1)
  have pow_sub_one_ne : ∀ r : ℕ, 1 < r → ∀ t : ℕ, 0 < t → (r : ℂ) ^ t - 1 ≠ 0 := by
    intro r hr t ht h0
    have hnorm := congrArg (fun z : ℂ ↦ ‖z‖) (sub_eq_zero.mp h0)
    rw [norm_pow, norm_one, Complex.norm_natCast] at hnorm
    linarith [one_lt_pow₀ (by exact_mod_cast hr : (1 : ℝ) < r) ht.ne']
  have hD_ne : ∀ r : ℕ, 1 < r → D.eval (r : ℂ) ≠ 0 := fun r hr ↦ by
    have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [D, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one]
    exact mul_ne_zero (pow_ne_zero _ hr0)
      (Finset.prod_ne_zero_iff.mpr fun t ht ↦ pow_sub_one_ne r hr t (Finset.mem_Icc.mp ht).1)
  have hpoly : ∀ r : ℕ, 1 < r → D.eval (r : ℂ) * prop51CombinatorialSum r n = N.eval (r : ℂ) := by
    intro r hr
    have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [D, N, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_finsetSum]
    rw [prop51CombinatorialSum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ hσ ↦ ?_
    have hc2_le : twoCycleCount σ ≤ n := by
      have hfix := fixedCount_add_two_mul_twoCycleCount hσ; omega
    have hσ_fac : (r : ℂ) ^ n *
        ((1 - (r : ℂ)⁻¹) ^ (n - twoCycleCount σ) * (r : ℂ) ^ (-(twoCycleCount σ : ℤ))) =
        ((r : ℂ) - 1) ^ (n - twoCycleCount σ) := by
      rw [show (1 - (r : ℂ)⁻¹) = ((r : ℂ) - 1) * (r : ℂ)⁻¹ by
          rw [sub_mul, mul_inv_cancel₀ hr0, one_mul],
        mul_pow, inv_pow, ← zpow_natCast (r : ℂ) n, ← zpow_natCast (r : ℂ) (n - twoCycleCount σ),
        ← _root_.zpow_neg]
      calc (r : ℂ) ^ (n : ℤ) *
            (((r : ℂ) - 1) ^ (n - twoCycleCount σ) *
              (r : ℂ) ^ (-((n - twoCycleCount σ : ℕ) : ℤ)) *
              (r : ℂ) ^ (-(twoCycleCount σ : ℤ)))
          = ((r : ℂ) - 1) ^ (n - twoCycleCount σ) *
              ((r : ℂ) ^ (n : ℤ) * (r : ℂ) ^ (-((n - twoCycleCount σ : ℕ) : ℤ)) *
                (r : ℂ) ^ (-(twoCycleCount σ : ℤ))) := by ring
        _ = ((r : ℂ) - 1) ^ (n - twoCycleCount σ) *
              (r : ℂ) ^ ((n : ℤ) + -((n - twoCycleCount σ : ℕ) : ℤ) +
                -(twoCycleCount σ : ℤ)) := by
            rw [zpow_add₀ hr0, zpow_add₀ hr0]
        _ = ((r : ℂ) - 1) ^ (n - twoCycleCount σ) := by
            rw [show (n : ℤ) + -((n - twoCycleCount σ : ℕ) : ℤ) + -(twoCycleCount σ : ℤ) = 0 by
              omega, zpow_zero, mul_one]
    have hpull : (r : ℂ) ^ (n + M) * (∏ x ∈ S, ((r : ℂ) ^ x - 1)) *
        ((1 - (r : ℂ)⁻¹) ^ (n - twoCycleCount σ) * (r : ℂ) ^ (-(twoCycleCount σ : ℤ)) *
          ∑ L ∈ sigmaPartitions n σ,
            (r : ℂ) ^ (-((partitionInversion L + sigmaCrossing σ L : ℕ) : ℤ)) *
              ((r : ℂ) ^ (n * (n + 1) / 2) /
                ∏ l ∈ Finset.range L.length, ((r : ℂ) ^ tailTriangular L l - 1))) =
        ((r : ℂ) ^ n *
            ((1 - (r : ℂ)⁻¹) ^ (n - twoCycleCount σ) * (r : ℂ) ^ (-(twoCycleCount σ : ℤ)))) *
          ∑ L ∈ sigmaPartitions n σ,
            ((r : ℂ) ^ M * ∏ x ∈ S, ((r : ℂ) ^ x - 1)) *
              ((r : ℂ) ^ (-((partitionInversion L + sigmaCrossing σ L : ℕ) : ℤ)) *
                ((r : ℂ) ^ (n * (n + 1) / 2) /
                  ∏ l ∈ Finset.range L.length, ((r : ℂ) ^ tailTriangular L l - 1))) := by
      rw [← Finset.mul_sum, pow_add]; ring
    rw [hpull, hσ_fac]
    congr 1; refine Finset.sum_congr rfl fun L hL ↦ ?_
    have hLp := mem_sigmaPartitions_iff.mp hL
    have heL : partitionInversion L + sigmaCrossing σ L ≤ M :=
      (Finset.le_sup (f := fun L' ↦ partitionInversion L' + sigmaCrossing σ L') hL).trans
        (Finset.le_sup (f := fun σ' ↦ (sigmaPartitions n σ').sup
          fun L' ↦ partitionInversion L' + sigmaCrossing σ' L') hσ)
    have hpow_r : (r : ℂ) ^ M *
        ((r : ℂ) ^ (-((partitionInversion L + sigmaCrossing σ L : ℕ) : ℤ)) *
          (r : ℂ) ^ (n * (n + 1) / 2)) =
        (r : ℂ) ^ (M - (partitionInversion L + sigmaCrossing σ L) + n * (n + 1) / 2) := by
      rw [← zpow_natCast (r : ℂ) M, ← zpow_natCast (r : ℂ) (n * (n + 1) / 2),
        ← zpow_natCast (r : ℂ) (M - (partitionInversion L + sigmaCrossing σ L) + n * (n + 1) / 2),
        ← mul_assoc, ← zpow_add₀ hr0, ← zpow_add₀ hr0]
      congr 1; omega
    have hsub : (Finset.range L.length).image (tailTriangular L) ⊆ S := by
      intro t ht; obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp ht
      exact Finset.mem_Icc.mpr ⟨tailTriangular_pos_of_lt hLp (Finset.mem_range.mp hl),
        tailTriangular_le_top_of_lt hLp (Finset.mem_range.mp hl)⟩
    have hprod_eq : (∏ t ∈ (Finset.range L.length).image (tailTriangular L), ((r : ℂ) ^ t - 1)) =
        ∏ l ∈ Finset.range L.length, ((r : ℂ) ^ tailTriangular L l - 1) :=
      Finset.prod_image fun a ha b hb hab ↦ tailTriangular_injOn hLp ha hb hab
    have hprod_ne : (∏ l ∈ Finset.range L.length, ((r : ℂ) ^ tailTriangular L l - 1)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun l hl ↦
        pow_sub_one_ne r hr _ (tailTriangular_pos_of_lt hLp (Finset.mem_range.mp hl))
    have hprod_div : (∏ t ∈ S, ((r : ℂ) ^ t - 1)) *
        (∏ l ∈ Finset.range L.length, ((r : ℂ) ^ tailTriangular L l - 1))⁻¹ =
        ∏ t ∈ S \ (Finset.range L.length).image (tailTriangular L), ((r : ℂ) ^ t - 1) := by
      rw [← Finset.prod_sdiff hsub, hprod_eq, mul_inv_cancel_right₀ hprod_ne]
    calc ((r : ℂ) ^ M * ∏ t ∈ S, ((r : ℂ) ^ t - 1)) *
          ((r : ℂ) ^ (-((partitionInversion L + sigmaCrossing σ L : ℕ) : ℤ)) *
            ((r : ℂ) ^ (n * (n + 1) / 2) /
              ∏ l ∈ Finset.range L.length, ((r : ℂ) ^ tailTriangular L l - 1)))
        = ((r : ℂ) ^ M * ((r : ℂ) ^ (-((partitionInversion L + sigmaCrossing σ L : ℕ) : ℤ)) *
            (r : ℂ) ^ (n * (n + 1) / 2))) *
            ((∏ t ∈ S, ((r : ℂ) ^ t - 1)) *
              (∏ l ∈ Finset.range L.length, ((r : ℂ) ^ tailTriangular L l - 1))⁻¹) := by
          rw [div_eq_mul_inv]; ring
      _ = _ := by rw [hpow_r, hprod_div]
  let P : Polynomial ℂ := N - D
  have hroot : ∀ p : ℕ, p.Prime → p ≠ 2 → P.IsRoot (p : ℂ) := fun p hp hp2 ↦ by
    rw [Polynomial.IsRoot.def, Polynomial.eval_sub, ← hpoly p hp.one_lt,
      prop51CombinatorialSum_odd_prime p hp hp2 n, mul_one, sub_self]
  have hinf_nat : {p : ℕ | p.Prime ∧ p ≠ 2}.Infinite :=
    Set.infinite_iff_exists_gt.mpr fun m ↦ by
      obtain ⟨p, hmp, hp⟩ := Nat.exists_infinite_primes (max (m + 1) 3)
      exact ⟨p, ⟨hp, by omega⟩, by omega⟩
  have hinf : {x : ℂ | P.IsRoot x}.Infinite :=
    (hinf_nat.image (fun _ _ _ _ h ↦ Nat.cast_injective h)).mono fun x hx ↦ by
      rcases hx with ⟨p, ⟨hp, hp2⟩, rfl⟩
      exact hroot p hp hp2
  have hP0 : P = 0 := Polynomial.eq_zero_of_infinite_isRoot P hinf
  have hND : N.eval (q : ℂ) = D.eval (q : ℂ) := sub_eq_zero.mp (by
    rw [← Polynomial.eval_sub]; change P.eval (q : ℂ) = 0; rw [hP0, Polynomial.eval_zero])
  exact mul_left_cancel₀ (hD_ne q hq) (by rw [hpoly q hq, hND, mul_one])

/-- **`v2` Proposition 4.1** (`v1` Proposition 5.1;
`On_the_calculation_of_the_ramified_Siegel_series_250901.tex:1234-1258`, lines 1250–1258):
specialization of `prop51CombinatorialSum_eq_one` to the residue cardinality
$q = \mathrm{card}(\mathfrak{k}_F)$ of any nonarchimedean local field $F$. -/
theorem prop51CombinatorialSum_localField {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : ℕ) :
    prop51CombinatorialSum (Nat.card 𝓀[F]) n = 1 :=
  prop51CombinatorialSum_eq_one (Nat.card 𝓀[F]) Finite.one_lt_card n

end Proposition51

end Papers.arxiv_2302_04429
