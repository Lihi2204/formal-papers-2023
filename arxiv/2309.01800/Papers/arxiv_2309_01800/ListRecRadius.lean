module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Resch, Chen Yuan, Yihan Zhang,
   "Tight Bounds on List-Decodable and List-Recoverable Zero-Rate Codes", arXiv:2309.01800 (v1),
   https://arxiv.org/abs/2309.01800. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_01800.SimplexDefs
public import Papers.arxiv_2309_01800.LinearProgramming

import PaperLib.Optimization.Minimax.SionMinimax
import PaperLib.Analysis.PolyhedralBanach.Polytope
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# List-Recovery LP Relaxation, Sion Minimax Duality, and Finite Weight Sets

Formalizes Section 4.1 (`list-rec-radius.tex`) of
`arXiv:2309.01800v1`:

1. `radLR_le_radLRRelaxed_add`: LP rounding bound
   `radLR (ℓ := ℓ) c ≤ radLRRelaxed (phiLRVec ℓ ∘ c) + (L : ℝ) / (n : ℝ)`.
2. `avgRadLR_eq_sum_sub_maxOmegaLR`: separable formula
   `avgRadLR ω (phiLRVec ℓ ∘ c) = 1 - (n : ℝ)⁻¹ * ∑ j, maxOmegaLR ℓ ω (fun i ↦ c i j)`.
3. `exists_mem_stdSimplex_avgRadLR_eq_radLRRelaxed`, `radLRRelaxed_eq_sSup_avgRadLR`: Sion minimax
   attainment and equality over `piStdSimplex (Fin L)`.
4. `exists_finset_omega_radLRRelaxed`: finite weight set
   `Ω ⊆ Optimization.piStdSimplex (Fin L)` independent of `n` and `c`.

## Main declarations

- `radLR_le_radLRRelaxed_add`
- `avgRadLR_eq_sum_sub_maxOmegaLR`
- `exists_mem_stdSimplex_avgRadLR_eq_radLRRelaxed`
- `radLRRelaxed_eq_sSup_avgRadLR`
- `exists_finset_omega_radLRRelaxed`

## Source correspondence

- `list-rec-radius.tex`: `\label{lm:lrconvert}`, `\label{lm:lrfinite}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2309_01800

open Finset Function
open scoped Matrix

section Helpers

private lemma nonempty_lSet {q ℓ : ℕ} (hℓq : ℓ ≤ q) : Nonempty (LSet q ℓ) := by
  obtain ⟨A, hA⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin q)))
    (by simpa using hℓq)
  exact ⟨⟨A, hA.2⟩⟩

private lemma maxOmegaLR_eq_sup' {q ℓ L : ℕ} (hℓq : ℓ ≤ q) (ω : Fin L → ℝ)
    (u : Fin L → Fin q) :
    let _ : Nonempty (LSet q ℓ) := nonempty_lSet hℓq
    maxOmegaLR ℓ ω u = Finset.univ.sup' Finset.univ_nonempty
      fun A : LSet q ℓ ↦ ∑ i : Fin L, if u i ∈ A.1 then ω i else 0 := by
  simp only [maxOmegaLR_def, hℓq, ↓reduceDIte]

private lemma radLRRelaxed_eq_inv_mul {q n ℓ L : ℕ} (hL : 0 < L)
    (x : Fin L → Fin n → LSet q ℓ → ℝ) :
    radLRRelaxed x = (n : ℝ)⁻¹ * sInf ((fun y : Fin n → LSet q ℓ → ℝ ↦
      Finset.univ.sup' ⟨⟨0, hL⟩, Finset.mem_univ _⟩ fun i : Fin L ↦ dLRSimplexVec (x i) y) ''
        simplexBlockSet n (LSet q ℓ)) := by
  simp only [radLRRelaxed_def, hL, ↓reduceDIte]

private lemma dLRSimplexVec_phiLRVec_eq_sum {q n ℓ : ℕ} (hℓ : 1 ≤ ℓ) (x : Fin n → Fin q)
    {y : Fin n → LSet q ℓ → ℝ} (hy : y ∈ simplexBlockSet n (LSet q ℓ)) :
    dLRSimplexVec (phiLRVec ℓ x) y =
      ∑ j : Fin n, ∑ A : LSet q ℓ, (if x j ∈ A.1 then (0 : ℝ) else 1) * y j A := by
  rw [dLRSimplexVec_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hyj := mem_simplexBlockSet_iff.mp hy j
  have hsum1 := (Optimization.mem_piStdSimplex_iff.mp hyj).sum_eq_one
  rw [phiLRVec_apply, dLRSimplex_phiLR_eq hℓ (x j) hyj]
  have hsub : ∑ A : LSet q ℓ, (if x j ∈ A.1 then (0 : ℝ) else 1) * y j A =
      (∑ A : LSet q ℓ, y j A) - ∑ A : LSet q ℓ, if x j ∈ A.1 then y j A else 0 := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun A _ ↦ by split_ifs <;> ring
  rw [hsub, hsum1]

private lemma continuous_dLRSimplexVec {q n ℓ : ℕ} (u : Fin n → LSet q ℓ → ℝ) :
    Continuous (fun y : Fin n → LSet q ℓ → ℝ ↦ dLRSimplexVec u y) := by
  simp_rw [dLRSimplexVec_def, dLRSimplex_def]
  exact continuous_finsetSum Finset.univ fun j _ ↦
    continuous_const.mul (((continuous_finsetSum Finset.univ fun A _ ↦
      (continuous_const.sub ((continuous_apply A).comp (continuous_apply j))).abs).sub
        continuous_const).add continuous_const)

private lemma continuous_sup'_univ {ι α : Type*} [Fintype ι] [Nonempty ι] [TopologicalSpace α]
    (f : ι → α → ℝ) (hf : ∀ i, Continuous (f i)) :
    Continuous fun x ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ f i x) := by
  classical
  have h : ∀ s : Finset ι, (hs : s.Nonempty) → Continuous fun x ↦ s.sup' hs (f · x) := by
    intro s; induction s using Finset.induction_on with
    | empty => intro hs; simp at hs
    | @insert a s _ ih =>
      intro _
      rcases s.eq_empty_or_nonempty with rfl | hs'
      · simpa using hf a
      · simp_rw [Finset.sup'_insert hs']; exact (hf a).max (ih hs')
  exact h Finset.univ Finset.univ_nonempty

private lemma sum_if_mem_le_maxOmegaLR {q ℓ L : ℕ} (hℓq : ℓ ≤ q) (ω : Fin L → ℝ)
    (u : Fin L → Fin q) (A : LSet q ℓ) :
    (∑ i : Fin L, if u i ∈ A.1 then ω i else 0) ≤ maxOmegaLR ℓ ω u := by
  let _ : Nonempty (LSet q ℓ) := nonempty_lSet hℓq
  rw [maxOmegaLR_eq_sup' hℓq]
  exact Finset.le_sup' (fun B : LSet q ℓ ↦ ∑ i : Fin L, if u i ∈ B.1 then ω i else 0)
    (Finset.mem_univ A)

private lemma exists_lSet_sum_eq_maxOmegaLR {q ℓ L : ℕ} (hℓq : ℓ ≤ q) (ω : Fin L → ℝ)
    (u : Fin L → Fin q) :
    ∃ A : LSet q ℓ, (∑ i : Fin L, if u i ∈ A.1 then ω i else 0) = maxOmegaLR ℓ ω u := by
  let _ : Nonempty (LSet q ℓ) := nonempty_lSet hℓq
  rw [maxOmegaLR_eq_sup' hℓq]
  obtain ⟨A, _, hA⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun A : LSet q ℓ ↦ ∑ i : Fin L, if u i ∈ A.1 then ω i else 0)
  exact ⟨A, hA.symm⟩

end Helpers

/-! ### 1. LP Rounding Bound for List-Recovery -/

section LPRounding

private noncomputable def lrLPMatrix {q n ℓ L : ℕ} (c : Fin L → Fin n → Fin q) :
    Matrix (Fin n ⊕ Fin L) ((Fin n × LSet q ℓ) ⊕ Fin L) ℝ :=
  Matrix.of fun row col ↦ match row, col with
    | Sum.inl j, Sum.inl (j', _) => if j = j' then 1 else 0
    | Sum.inl _, Sum.inr _ => 0
    | Sum.inr i, Sum.inl (j', A) => if c i j' ∈ A.1 then 0 else 1
    | Sum.inr i, Sum.inr i' => if i = i' then 1 else 0

private def lrLPRhs (n L : ℕ) (t : ℝ) : Fin n ⊕ Fin L → ℝ
  | Sum.inl _ => 1
  | Sum.inr _ => t

private lemma lrLPMatrix_mulVec_inl {q n ℓ L : ℕ} (c : Fin L → Fin n → Fin q)
    (x : (Fin n × LSet q ℓ) ⊕ Fin L → ℝ) (j : Fin n) :
    (lrLPMatrix c *ᵥ x) (Sum.inl j) = ∑ A : LSet q ℓ, x (Sum.inl (j, A)) := by
  simp only [Matrix.mulVec, dotProduct, lrLPMatrix, Matrix.of_apply, Fintype.sum_sum_type,
    zero_mul, Finset.sum_const_zero, add_zero, Fintype.sum_prod_type]
  simp

private lemma lrLPMatrix_mulVec_inr {q n ℓ L : ℕ} (c : Fin L → Fin n → Fin q)
    (x : (Fin n × LSet q ℓ) ⊕ Fin L → ℝ) (i : Fin L) :
    (lrLPMatrix c *ᵥ x) (Sum.inr i) =
      (∑ j' : Fin n, ∑ A : LSet q ℓ,
        (if c i j' ∈ A.1 then (0 : ℝ) else 1) * x (Sum.inl (j', A))) + x (Sum.inr i) := by
  simp only [Matrix.mulVec, dotProduct, lrLPMatrix, Matrix.of_apply, Fintype.sum_sum_type,
    Fintype.sum_prod_type]
  have hcol : ∀ i' : Fin L, (if i = i' then (1 : ℝ) else 0) * x (Sum.inr i') =
      if i = i' then x (Sum.inr i') else 0 := fun i' ↦ by split_ifs <;> simp
  simp [hcol]

private lemma radLR_le_radLRRelaxed_add_pos {q n ℓ L : ℕ} (hℓ : 1 ≤ ℓ) (hℓq : ℓ ≤ q)
    (hn : 0 < n) (hL : 0 < L) (c : Fin L → Fin n → Fin q) :
    radLR (ℓ := ℓ) c ≤ radLRRelaxed (phiLRVec ℓ ∘ c) + (L : ℝ) / (n : ℝ) := by
  classical
  let AInit : LSet q ℓ := (nonempty_lSet hℓq).some
  let _ : Nonempty (LSet q ℓ) := ⟨AInit⟩
  let _ : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  let g : (Fin n → LSet q ℓ → ℝ) → ℝ := fun y ↦
    Finset.univ.sup' Finset.univ_nonempty fun i : Fin L ↦ dLRSimplexVec (phiLRVec ℓ (c i)) y
  have hg_cont : Continuous g := continuous_sup'_univ _ fun _ ↦ continuous_dLRSimplexVec _
  obtain ⟨y₀, hy₀_mem, hy₀_min⟩ := isCompact_simplexBlockSet.exists_isMinOn
    (nonempty_simplexBlockSet (n := n) (ι := LSet q ℓ)) hg_cont.continuousOn
  let t : ℝ := g y₀
  have hsInf_t : sInf (g '' simplexBlockSet n (LSet q ℓ)) = t := le_antisymm
    (csInf_le ⟨t, fun _ ⟨_, hy, h⟩ ↦ h ▸ hy₀_min hy⟩ ⟨y₀, hy₀_mem, rfl⟩)
    (le_csInf ((nonempty_simplexBlockSet (n := n) (ι := LSet q ℓ)).image g)
      fun _ ⟨_, hy, h⟩ ↦ h ▸ hy₀_min hy)
  have hrad_eq : radLRRelaxed (phiLRVec ℓ ∘ c) = (n : ℝ)⁻¹ * t := by
    rw [radLRRelaxed_eq_inv_mul hL]; simpa [g, t] using congrArg ((n : ℝ)⁻¹ * ·) hsInf_t
  have hy₀_le : ∀ i : Fin L, dLRSimplexVec (phiLRVec ℓ (c i)) y₀ ≤ t := fun i ↦
    Finset.le_sup' (fun i : Fin L ↦ dLRSimplexVec (phiLRVec ℓ (c i)) y₀) (Finset.mem_univ i)
  let x₀ : (Fin n × LSet q ℓ) ⊕ Fin L → ℝ := fun col ↦ match col with
    | Sum.inl (j, A) => y₀ j A
    | Sum.inr i => t - dLRSimplexVec (phiLRVec ℓ (c i)) y₀
  have hx₀_feas : LinearProgramming.IsPrimalFeasible (lrLPMatrix c) (lrLPRhs n L t) x₀ := by
    rw [LinearProgramming.isPrimalFeasible_iff]
    refine ⟨funext fun row ↦ ?_, fun col ↦ ?_⟩
    · rcases row with j | i
      · rw [lrLPMatrix_mulVec_inl]
        exact (Optimization.mem_piStdSimplex_iff.mp
          (mem_simplexBlockSet_iff.mp hy₀_mem j)).sum_eq_one
      · rw [lrLPMatrix_mulVec_inr]
        change (∑ j' : Fin n, ∑ A : LSet q ℓ, (if c i j' ∈ A.1 then (0 : ℝ) else 1) * y₀ j' A) +
          (t - dLRSimplexVec (phiLRVec ℓ (c i)) y₀) = t
        rw [← dLRSimplexVec_phiLRVec_eq_sum hℓ (c i) hy₀_mem]; ring
    · rcases col with ⟨j, _⟩ | i
      · exact (Optimization.mem_piStdSimplex_iff.mp (mem_simplexBlockSet_iff.mp hy₀_mem j)).nonneg _
      · exact sub_nonneg.mpr (hy₀_le i)
  obtain ⟨xStar, hxStar_bfs, hcard_supp⟩ :=
    exists_basic_feasible_sol (lrLPMatrix c) (lrLPRhs n L t) ⟨x₀, hx₀_feas⟩
  let yStar : Fin n → LSet q ℓ → ℝ := fun j A ↦ xStar (Sum.inl (j, A))
  have hyStar_mem : yStar ∈ simplexBlockSet n (LSet q ℓ) := by
    rw [mem_simplexBlockSet_iff]; intro j
    rw [Optimization.mem_piStdSimplex_iff, ProbabilityTheory.isProbDist_iff]
    refine ⟨fun A ↦ hxStar_bfs.isPrimalFeasible.nonneg (Sum.inl (j, A)), ?_⟩
    have hrow := congrFun hxStar_bfs.isPrimalFeasible.mulVec_eq (Sum.inl j)
    rw [lrLPMatrix_mulVec_inl] at hrow; exact hrow
  have hyStar_le : ∀ i : Fin L, dLRSimplexVec (phiLRVec ℓ (c i)) yStar ≤ t := fun i ↦ by
    have hrow := (lrLPMatrix_mulVec_inr c xStar i).symm.trans
      (congrFun hxStar_bfs.isPrimalFeasible.mulVec_eq (Sum.inr i))
    have hnn : 0 ≤ xStar (Sum.inr i) := hxStar_bfs.isPrimalFeasible.nonneg (Sum.inr i)
    change (∑ j' : Fin n, ∑ A : LSet q ℓ, (if c i j' ∈ A.1 then (0 : ℝ) else 1) * yStar j' A) +
      xStar (Sum.inr i) = t at hrow
    rw [← dLRSimplexVec_phiLRVec_eq_sum hℓ (c i) hyStar_mem] at hrow; linarith
  let supp : Fin n → Finset (LSet q ℓ) := fun j ↦ Finset.univ.filter fun A ↦ yStar j A ≠ 0
  have hsupp_pos : ∀ j : Fin n, 1 ≤ (supp j).card := fun j ↦ by
    by_contra! hlt
    have hzero : ∀ A, yStar j A = 0 := fun A ↦ by
      by_contra hne
      exact Finset.notMem_empty A (Finset.card_eq_zero.mp (Nat.lt_one_iff.mp hlt) ▸
        Finset.mem_filter.mpr ⟨Finset.mem_univ A, hne⟩)
    have h1 := (Optimization.mem_piStdSimplex_iff.mp
      (mem_simplexBlockSet_iff.mp hyStar_mem j)).sum_eq_one
    simp [hzero] at h1
  let Sy : Finset (Fin n × LSet q ℓ) := Finset.univ.filter fun p ↦ yStar p.1 p.2 ≠ 0
  have hSy_le : Sy.card ≤ n + L := by
    have hinj : Sy.card ≤ (activeSupport xStar).card :=
      Finset.card_le_card_of_injOn Sum.inl (fun p hp ↦ by
        rw [Finset.mem_coe, mem_activeSupport]; exact (Finset.mem_filter.mp hp).2)
        (fun _ _ _ _ h ↦ Sum.inl.inj h)
    exact hinj.trans (by simpa using hcard_supp)
  have hsum_supp : ∑ j : Fin n, (supp j).card = Sy.card := by
    simp only [supp, Sy, Finset.card_filter, Fintype.sum_prod_type]
  let good : Finset (Fin n) := Finset.univ.filter fun j ↦ (supp j).card = 1
  let bad : Finset (Fin n) := Finset.univ.filter fun j ↦ (supp j).card ≠ 1
  have hpart : good.card + bad.card = n := by
    simpa [good, bad] using
      (Finset.univ : Finset (Fin n)).card_filter_add_card_filter_not (fun j ↦ (supp j).card = 1)
  have hbad_le : bad.card ≤ L := by
    have hsum_split : ∑ j ∈ good, (supp j).card + ∑ j ∈ bad, (supp j).card =
        ∑ j : Fin n, (supp j).card :=
      Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ (supp j).card = 1) _
    have hgood_sum : ∑ j ∈ good, (supp j).card = good.card := by
      rw [Finset.sum_congr rfl fun j hj ↦ (Finset.mem_filter.mp hj).2,
        Finset.sum_const, smul_eq_mul, mul_one]
    have hbad_sum : 2 * bad.card ≤ ∑ j ∈ bad, (supp j).card := by
      calc 2 * bad.card = ∑ _j ∈ bad, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ j ∈ bad, (supp j).card := Finset.sum_le_sum fun j hj ↦ by
            have := (Finset.mem_filter.mp hj).2; have := hsupp_pos j; omega
    omega
  let Y : Fin n → LSet q ℓ := fun j ↦
    if hj : (supp j).card = 1 then (Finset.card_eq_one.mp hj).choose else AInit
  have hyStar_good : ∀ j ∈ good, yStar j = Pi.single (Y j) (1 : ℝ) := fun j hj ↦ by
    have hj1 : (supp j).card = 1 := (Finset.mem_filter.mp hj).2
    have hsupp_eq : supp j = {Y j} := by
      simpa [Y, hj1] using (Finset.card_eq_one.mp hj1).choose_spec
    have hzero : ∀ B : LSet q ℓ, B ≠ Y j → yStar j B = 0 := fun B hB ↦ by
      by_contra hne
      exact hB (Finset.mem_singleton.mp (hsupp_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ B, hne⟩))
    have hsum1 := (Optimization.mem_piStdSimplex_iff.mp
      (mem_simplexBlockSet_iff.mp hyStar_mem j)).sum_eq_one
    rw [Finset.sum_eq_single (Y j) (fun B _ hB ↦ hzero B hB)
      (fun hmem ↦ (hmem (Finset.mem_univ _)).elim)] at hsum1
    ext B; by_cases hB : B = Y j
    · subst hB; simp [hsum1]
    · simp [hzero B hB, Pi.single_eq_of_ne hB]
  have hdist_le : ∀ i : Fin L, (distLR (c i) Y : ℝ) ≤ t + (L : ℝ) := fun i ↦ by
    have hdist_sum : (distLR (c i) Y : ℝ) =
        ∑ j : Fin n, if c i j ∈ (Y j).1 then (0 : ℝ) else 1 := by
      rw [distLR_def, Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
    have hdiff : (distLR (c i) Y : ℝ) - dLRSimplexVec (phiLRVec ℓ (c i)) yStar ≤
        (bad.card : ℝ) := by
      rw [hdist_sum, dLRSimplexVec_def, ← Finset.sum_sub_distrib,
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ (supp j).card = 1)]
      have hgood0 : ∑ j ∈ good, ((if c i j ∈ (Y j).1 then (0 : ℝ) else 1) -
          dLRSimplex (phiLRVec ℓ (c i) j) (yStar j)) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          rw [phiLRVec_apply, hyStar_good j hj, dLRSimplex_phiLR_single hℓ, sub_self]
      have hbad1 : ∑ j ∈ bad, ((if c i j ∈ (Y j).1 then (0 : ℝ) else 1) -
          dLRSimplex (phiLRVec ℓ (c i) j) (yStar j)) ≤ (bad.card : ℝ) := by
        calc _ ≤ ∑ _j ∈ bad, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
              have h1 : (if c i j ∈ (Y j).1 then (0 : ℝ) else 1) ≤ (1 : ℝ) := by
                split_ifs <;> norm_num
              have h2 := dLRSimplex_phiLR_nonneg hℓ (c i j)
                (mem_simplexBlockSet_iff.mp hyStar_mem j)
              rw [← phiLRVec_apply] at h2; linarith
          _ = (bad.card : ℝ) := by simp
      change ∑ j ∈ good, _ + ∑ j ∈ bad, _ ≤ (bad.card : ℝ); linarith
    have hbad_cast : (bad.card : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hbad_le
    linarith [hyStar_le i]
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hrhs_nn : 0 ≤ radLRRelaxed (phiLRVec ℓ ∘ c) + (L : ℝ) / (n : ℝ) := by
    have ht_nn : 0 ≤ t := by
      refine le_trans ?_ (hy₀_le ⟨0, hL⟩)
      rw [dLRSimplexVec_def]
      exact Finset.sum_nonneg fun j _ ↦ by
        rw [phiLRVec_apply]
        exact dLRSimplex_phiLR_nonneg hℓ _ (mem_simplexBlockSet_iff.mp hy₀_mem j)
    rw [hrad_eq]; positivity
  refine (radLR_le_iff hℓq hn hrhs_nn).mpr ⟨Y, fun i ↦ ?_⟩
  rw [hrad_eq, div_eq_inv_mul, div_eq_inv_mul, ← mul_add, mul_le_mul_iff_right₀ (inv_pos.mpr hnpos)]
  exact hdist_le i

/-- **LP rounding bound for list-recovery** (`list-rec-radius.tex`):
rounding a basic feasible solution of the standard-form LP relaxation yields a list tuple whose
normalized `ℓ`-radius exceeds `radLRRelaxed (phiLRVec ℓ ∘ c)` by at most `L / n`. -/
theorem radLR_le_radLRRelaxed_add {q n ℓ L : ℕ} (hℓ : 1 ≤ ℓ) (hℓq : ℓ ≤ q)
    (c : Fin L → Fin n → Fin q) :
    radLR (ℓ := ℓ) c ≤ radLRRelaxed (phiLRVec ℓ ∘ c) + (L : ℝ) / (n : ℝ) := by
  by_cases hn : n = 0
  · subst hn; simp [radLR_def, radLRRelaxed_def]
  · by_cases hL : L = 0
    · subst hL
      let AInit : LSet q ℓ := (nonempty_lSet hℓq).some
      have hnat0 : natRadLR (ℓ := ℓ) c = 0 :=
        Nat.eq_zero_of_le_zero ((natRadLR_le_iff hℓq).mpr ⟨fun _ ↦ AInit, fun i ↦ Fin.elim0 i⟩)
      rw [radLR_def, hnat0, radLRRelaxed_def]; simp
    · exact radLR_le_radLRRelaxed_add_pos hℓ hℓq (Nat.pos_of_ne_zero hn)
        (Nat.pos_of_ne_zero hL) c

end LPRounding

/-! ### 2. Separable Evaluation of Weighted Average `ℓ`-Radius -/

section AvgRadFormula

private lemma weighted_sum_dLRSimplexVec_eq {q n ℓ L : ℕ} (hℓ : 1 ≤ ℓ)
    {ω : Fin L → ℝ} (hω : ω ∈ Optimization.piStdSimplex (Fin L))
    {y : Fin n → LSet q ℓ → ℝ} (hy : y ∈ simplexBlockSet n (LSet q ℓ))
    (c : Fin L → Fin n → Fin q) :
    (∑ i : Fin L, ω i * dLRSimplexVec ((phiLRVec ℓ ∘ c) i) y) =
      ∑ j : Fin n,
        (1 - ∑ A : LSet q ℓ, y j A * ∑ i : Fin L, if c i j ∈ A.1 then ω i else 0) := by
  have hω_sum : ∑ i : Fin L, ω i = 1 := (Optimization.mem_piStdSimplex_iff.mp hω).sum_eq_one
  simp only [Function.comp_apply, dLRSimplexVec_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hterm : ∀ i : Fin L, ω i * dLRSimplex (phiLRVec ℓ (c i) j) (y j) =
      ω i - ∑ A : LSet q ℓ, y j A * (if c i j ∈ A.1 then ω i else 0) := fun i ↦ by
    rw [phiLRVec_apply, dLRSimplex_phiLR_eq hℓ (c i j) (mem_simplexBlockSet_iff.mp hy j),
      mul_sub, mul_one, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun A _ ↦ by split_ifs <;> ring
  simp_rw [hterm, Finset.sum_sub_distrib, hω_sum]
  congr 1; rw [Finset.sum_comm]

/-- **Separable formula for weighted average `ℓ`-radius** (`list-rec-radius.tex`): when
`1 ≤ ℓ ≤ q`, `0 < n`, and `ω ∈ Optimization.piStdSimplex (Fin L)`,
`avgRadLR ω (phiLRVec ℓ ∘ c) = 1 - (n : ℝ)⁻¹ * ∑ j : Fin n, maxOmegaLR ℓ ω (fun i ↦ c i j)`. -/
theorem avgRadLR_eq_sum_sub_maxOmegaLR {q n ℓ L : ℕ} (hℓ : 1 ≤ ℓ) (hℓq : ℓ ≤ q)
    (hn : 0 < n) {ω : Fin L → ℝ} (hω : ω ∈ Optimization.piStdSimplex (Fin L))
    (c : Fin L → Fin n → Fin q) :
    avgRadLR ω (phiLRVec ℓ ∘ c) =
      1 - (n : ℝ)⁻¹ * ∑ j : Fin n, maxOmegaLR ℓ ω (fun i ↦ c i j) := by
  classical
  let _ : Nonempty (LSet q ℓ) := nonempty_lSet hℓq
  let S : Set ℝ := (fun y : Fin n → LSet q ℓ → ℝ ↦
    ∑ i : Fin L, ω i * dLRSimplexVec ((phiLRVec ℓ ∘ c) i) y) '' simplexBlockSet n (LSet q ℓ)
  let target : ℝ := (n : ℝ) - ∑ j : Fin n, maxOmegaLR ℓ ω (fun i ↦ c i j)
  have hge : ∀ v ∈ S, target ≤ v := by
    rintro _ ⟨y, hy, rfl⟩; dsimp only
    rw [weighted_sum_dLRSimplexVec_eq hℓ hω hy c]
    rw [show target = ∑ j : Fin n, (1 - maxOmegaLR ℓ ω (fun i ↦ c i j)) by
      simp [target, Finset.sum_sub_distrib]]
    refine Finset.sum_le_sum fun j _ ↦ sub_le_sub_left ?_ 1
    have hyj := Optimization.mem_piStdSimplex_iff.mp (mem_simplexBlockSet_iff.mp hy j)
    calc ∑ A : LSet q ℓ, y j A * ∑ i : Fin L, (if c i j ∈ A.1 then ω i else 0)
        ≤ ∑ A : LSet q ℓ, y j A * maxOmegaLR ℓ ω (fun i ↦ c i j) :=
          Finset.sum_le_sum fun A _ ↦ mul_le_mul_of_nonneg_left
            (sum_if_mem_le_maxOmegaLR hℓq ω (fun i ↦ c i j) A) (hyj.nonneg A)
      _ = (∑ A : LSet q ℓ, y j A) * maxOmegaLR ℓ ω (fun i ↦ c i j) := (Finset.sum_mul _ _ _).symm
      _ = maxOmegaLR ℓ ω (fun i ↦ c i j) := by rw [hyj.sum_eq_one, one_mul]
  choose Y hY using fun j : Fin n ↦ exists_lSet_sum_eq_maxOmegaLR hℓq ω (fun i ↦ c i j)
  let yStar : Fin n → LSet q ℓ → ℝ := fun j ↦ Pi.single (Y j) (1 : ℝ)
  have hyStar_mem : yStar ∈ simplexBlockSet n (LSet q ℓ) :=
    mem_simplexBlockSet_iff.mpr fun j ↦ Optimization.single_mem_piStdSimplex (Y j)
  have hyStar_val : (∑ i : Fin L, ω i * dLRSimplexVec ((phiLRVec ℓ ∘ c) i) yStar) = target := by
    rw [weighted_sum_dLRSimplexVec_eq hℓ hω hyStar_mem c]
    have hsum : ∀ j : Fin n,
        (∑ A : LSet q ℓ, yStar j A * ∑ i : Fin L, if c i j ∈ A.1 then ω i else 0) =
          maxOmegaLR ℓ ω (fun i ↦ c i j) := fun j ↦ by
      rw [Finset.sum_eq_single (Y j)]
      · simp [yStar, hY j]
      · intro A _ hA; simp [yStar, Pi.single_eq_of_ne hA]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    simp_rw [hsum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]; rfl
  have hsInf_eq : sInf S = target := le_antisymm
    (csInf_le ⟨target, fun _ hv ↦ hge _ hv⟩ ⟨yStar, hyStar_mem, hyStar_val⟩)
    (le_csInf ⟨target, yStar, hyStar_mem, hyStar_val⟩ fun _ hv ↦ hge _ hv)
  rw [avgRadLR_def]
  change (n : ℝ)⁻¹ * sInf S = 1 - (n : ℝ)⁻¹ * ∑ j : Fin n, maxOmegaLR ℓ ω (fun i ↦ c i j)
  rw [hsInf_eq]; dsimp only [target]
  rw [mul_sub, inv_mul_cancel₀ (Nat.cast_pos.mpr hn).ne']

end AvgRadFormula

/-! ### 3. Sion Minimax Duality and Attainment -/

section MinimaxDuality

/-- **Minimax attainment for relaxed `ℓ`-radius** (`list-rec-radius.tex`):
when `1 ≤ ℓ ≤ q` and `0 < L`, there exists `ω ∈ Optimization.piStdSimplex (Fin L)` with
`avgRadLR ω (phiLRVec ℓ ∘ c) = radLRRelaxed (phiLRVec ℓ ∘ c)`. -/
theorem exists_mem_stdSimplex_avgRadLR_eq_radLRRelaxed {q n ℓ L : ℕ} (hℓ : 1 ≤ ℓ)
    (hℓq : ℓ ≤ q) (hL : 0 < L) (c : Fin L → Fin n → Fin q) :
    ∃ ω ∈ Optimization.piStdSimplex (Fin L),
      avgRadLR ω (phiLRVec ℓ ∘ c) = radLRRelaxed (phiLRVec ℓ ∘ c) := by
  let _ : Nonempty (LSet q ℓ) := nonempty_lSet hℓq
  let _ : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  let X : Set (Fin n → LSet q ℓ → ℝ) := simplexBlockSet n (LSet q ℓ)
  let Y : Set (Fin L → ℝ) := Optimization.piStdSimplex (Fin L)
  let K : (Fin n → LSet q ℓ → ℝ) → (Fin L → ℝ) → ℝ := fun y ω ↦
    ∑ i : Fin L, ω i * dLRSimplexVec ((phiLRVec ℓ ∘ c) i) y
  have hbdd_below : ∀ ω ∈ Y, BddBelow ((fun y ↦ K y ω) '' X) := fun ω hω ↦ ⟨0, by
    rintro _ ⟨y, hy, rfl⟩
    refine Finset.sum_nonneg fun i _ ↦
      mul_nonneg ((Optimization.mem_piStdSimplex_iff.mp hω).nonneg i) ?_
    rw [Function.comp_apply, dLRSimplexVec_def]
    exact Finset.sum_nonneg fun j _ ↦ by
      rw [phiLRVec_apply]; exact dLRSimplex_phiLR_nonneg hℓ _ (mem_simplexBlockSet_iff.mp hy j)⟩
  have hlsc : ∀ ω ∈ Y, LowerSemicontinuousOn (fun y ↦ K y ω) X := fun _ _ ↦
    (continuous_finsetSum Finset.univ fun i _ ↦
      continuous_const.mul (continuous_dLRSimplexVec _)).continuousOn.lowerSemicontinuousOn
  have hqconv : ∀ ω ∈ Y, QuasiconvexOn ℝ X (fun y ↦ K y ω) := fun ω _ ↦ by
    refine ConvexOn.quasiconvexOn ⟨convex_simplexBlockSet, fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ ?_⟩
    have hy_mem : a • y₁ + b • y₂ ∈ X := convex_simplexBlockSet hy₁ hy₂ ha hb hab
    have hd_lin : ∀ (i : Fin L) (j : Fin n),
        dLRSimplex (phiLR q ℓ (c i j)) ((a • y₁ + b • y₂) j) =
          a * dLRSimplex (phiLR q ℓ (c i j)) (y₁ j) +
            b * dLRSimplex (phiLR q ℓ (c i j)) (y₂ j) := fun i j ↦ by
      rw [dLRSimplex_phiLR_eq hℓ _ (mem_simplexBlockSet_iff.mp hy_mem j),
        dLRSimplex_phiLR_eq hℓ _ (mem_simplexBlockSet_iff.mp hy₁ j),
        dLRSimplex_phiLR_eq hℓ _ (mem_simplexBlockSet_iff.mp hy₂ j)]
      let s₁ := ∑ A : LSet q ℓ, if c i j ∈ A.1 then y₁ j A else 0
      let s₂ := ∑ A : LSet q ℓ, if c i j ∈ A.1 then y₂ j A else 0
      have hsum_lin : (∑ A : LSet q ℓ, if c i j ∈ A.1 then (a • y₁ + b • y₂) j A else 0) =
          a * s₁ + b * s₂ := by
        simp only [s₁, s₂, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun A _ ↦ by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring
      rw [hsum_lin]; calc 1 - (a * s₁ + b * s₂) = (a + b) - (a * s₁ + b * s₂) := by rw [hab]
        _ = a * (1 - s₁) + b * (1 - s₂) := by ring
    refine le_of_eq ?_
    simp only [K, Function.comp_apply, dLRSimplexVec_def, phiLRVec_apply, hd_lin, smul_eq_mul,
      mul_add, Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) ?_ ?_ <;>
      · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.mul_sum]; ring
  have husc : ∀ y ∈ X, UpperSemicontinuousOn (fun ω ↦ K y ω) Y := fun _ _ ↦
    (continuous_finsetSum Finset.univ fun i _ ↦
      (continuous_apply i).mul continuous_const).continuousOn.upperSemicontinuousOn
  have hqconc : ∀ y ∈ X, QuasiconcaveOn ℝ Y (fun ω ↦ K y ω) := fun _ _ ↦ by
    refine ConcaveOn.quasiconcaveOn ⟨Optimization.convex_piStdSimplex, fun ω₁ _ ω₂ _ a b _ _ _ ↦ ?_⟩
    refine ge_of_eq ?_
    simp only [K, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) ?_ ?_ <;>
      · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  obtain ⟨ωStar, hωStar_mem, hωStar_eq, _⟩ :=
    Optimization.exists_sInf_eq_minimaxValue_of_quasiconvexOn
      (nonempty_simplexBlockSet (n := n) (ι := LSet q ℓ))
      (Optimization.nonempty_piStdSimplex (ι := Fin L))
      Optimization.isCompact_piStdSimplex hbdd_below hlsc hqconv husc hqconc
  have hrow_sup : ∀ y : Fin n → LSet q ℓ → ℝ, sSup ((fun ω ↦ K y ω) '' Y) =
      Finset.univ.sup' ⟨⟨0, hL⟩, Finset.mem_univ _⟩
        fun i : Fin L ↦ dLRSimplexVec ((phiLRVec ℓ ∘ c) i) y := fun y ↦ by
    classical
    let M : ℝ := Finset.univ.sup' ⟨⟨0, hL⟩, Finset.mem_univ _⟩
      fun i : Fin L ↦ dLRSimplexVec ((phiLRVec ℓ ∘ c) i) y
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup'
      (⟨⟨0, hL⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin L)).Nonempty)
      fun i : Fin L ↦ dLRSimplexVec ((phiLRVec ℓ ∘ c) i) y
    let ω₀ : Fin L → ℝ := Pi.single i₀ 1
    have hω₀_mem : ω₀ ∈ Y := Optimization.single_mem_piStdSimplex i₀
    have hω₀_val : K y ω₀ = M := by
      dsimp only [K, M, ω₀]; rw [Finset.sum_eq_single i₀]
      · rw [Pi.single_eq_same, one_mul, hi₀]
      · intro i _ hi; simp [Pi.single_eq_of_ne hi]
      · intro hi; exact False.elim (hi (Finset.mem_univ i₀))
    have hle_M : ∀ ω ∈ Y, K y ω ≤ M := fun ω hω ↦ by
      have hω' := Optimization.mem_piStdSimplex_iff.mp hω
      calc K y ω ≤ ∑ i : Fin L, ω i * M := Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
            (Finset.le_sup' (fun k : Fin L ↦ dLRSimplexVec ((phiLRVec ℓ ∘ c) k) y)
              (Finset.mem_univ i)) (hω'.nonneg i)
        _ = M := by rw [← Finset.sum_mul, hω'.sum_eq_one, one_mul]
    change sSup ((fun ω ↦ K y ω) '' Y) = M
    refine le_antisymm (csSup_le ⟨M, ω₀, hω₀_mem, hω₀_val⟩ fun _ ⟨ω, hω, h⟩ ↦ h ▸ hle_M ω hω) ?_
    rw [← hω₀_val]
    exact le_csSup ⟨M, fun _ ⟨ω, hω, h⟩ ↦ h ▸ hle_M ω hω⟩ ⟨ω₀, hω₀_mem, rfl⟩
  have hminimax_eq : GameTheory.minimaxValue X Y K =
      sInf ((fun y : Fin n → LSet q ℓ → ℝ ↦
        Finset.univ.sup' ⟨⟨0, hL⟩, Finset.mem_univ _⟩
          fun i : Fin L ↦ dLRSimplexVec ((phiLRVec ℓ ∘ c) i) y) '' X) := by
    rw [GameTheory.minimaxValue_def]
    congr 1; ext v; simp only [Set.mem_image]
    exact exists_congr fun y ↦ and_congr_right fun _ ↦ by rw [hrow_sup y]
  refine ⟨ωStar, hωStar_mem, ?_⟩
  rw [avgRadLR_def, radLRRelaxed_eq_inv_mul hL]
  exact congrArg (fun v : ℝ ↦ (n : ℝ)⁻¹ * v) (hωStar_eq.trans hminimax_eq)

/-- **Sion minimax equality for relaxed `ℓ`-radius** (`list-rec-radius.tex`): for `1 ≤ ℓ ≤ q` and
`0 < L`, `radLRRelaxed (phiLRVec ℓ ∘ c)` equals the supremum of `avgRadLR ω (phiLRVec ℓ ∘ c)` over
`ω ∈ Optimization.piStdSimplex (Fin L)`. -/
theorem radLRRelaxed_eq_sSup_avgRadLR {q n ℓ L : ℕ} (hℓ : 1 ≤ ℓ) (hℓq : ℓ ≤ q)
    (hL : 0 < L) (c : Fin L → Fin n → Fin q) :
    radLRRelaxed (phiLRVec ℓ ∘ c) =
      sSup ((fun ω ↦ avgRadLR ω (phiLRVec ℓ ∘ c)) '' Optimization.piStdSimplex (Fin L)) := by
  let _ : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  obtain ⟨ωStar, hωStar_mem, hωStar_eq⟩ :=
    exists_mem_stdSimplex_avgRadLR_eq_radLRRelaxed hℓ hℓq hL c
  have hbdd :
      BddAbove ((fun ω ↦ avgRadLR ω (phiLRVec ℓ ∘ c)) '' Optimization.piStdSimplex (Fin L)) :=
    ⟨radLRRelaxed (phiLRVec ℓ ∘ c), fun _ ⟨_, hω, h⟩ ↦ h ▸ avgRadLR_le_radLRRelaxed hℓ hℓq hL hω c⟩
  exact le_antisymm (hωStar_eq ▸ le_csSup hbdd ⟨ωStar, hωStar_mem, rfl⟩)
    (csSup_le (Optimization.nonempty_piStdSimplex.image _) fun _ ⟨_, hω, h⟩ ↦
      h ▸ avgRadLR_le_radLRRelaxed hℓ hℓq hL hω c)

end MinimaxDuality

/-! ### 4. Finite Set of Optimal Weight Vectors -/

section FiniteWeights

private def linSubConst {L : ℕ} (w : Fin L → ℝ) (c : ℝ) : (Fin L → ℝ) →ᴬ[ℝ] ℝ where
  toFun ω := (∑ i : Fin L, w i * ω i) - c
  linear := ∑ i : Fin L, w i • LinearMap.proj i
  map_vadd' p v := by
    simp only [vadd_eq_add, Pi.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.proj_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
    ring
  cont := (continuous_finsetSum Finset.univ fun i _ ↦
    continuous_const.mul (continuous_apply i)).sub continuous_const

private lemma linSubConst_apply {L : ℕ} (w : Fin L → ℝ) (c : ℝ) (ω : Fin L → ℝ) :
    linSubConst w c ω = (∑ i : Fin L, w i * ω i) - c := rfl

private def sigPolytopeLR {q ℓ L : ℕ} (S : (Fin L → Fin q) → LSet q ℓ) : Set (Fin L → ℝ) :=
  {ω ∈ Optimization.piStdSimplex (Fin L) |
    ∀ (u : Fin L → Fin q) (B : LSet q ℓ),
      (∑ i : Fin L, if u i ∈ B.1 then ω i else 0) ≤
        ∑ i : Fin L, if u i ∈ (S u).1 then ω i else 0}

private lemma isConvexPolyhedron_sigPolytopeLR {q ℓ L : ℕ} (S : (Fin L → Fin q) → LSet q ℓ) :
    TauCeti.IsConvexPolyhedron (sigPolytopeLR S) := by
  classical
  let g : (Fin L ⊕ Bool) ⊕ ((Fin L → Fin q) × LSet q ℓ) → ((Fin L → ℝ) →ᴬ[ℝ] ℝ)
    | Sum.inl (Sum.inl i) => linSubConst (fun j ↦ if j = i then -1 else 0) 0
    | Sum.inl (Sum.inr true) => linSubConst (fun _ ↦ 1) 1
    | Sum.inl (Sum.inr false) => linSubConst (fun _ ↦ -1) (-1)
    | Sum.inr (u, B) =>
        linSubConst (fun i ↦ (if u i ∈ B.1 then (1 : ℝ) else 0) -
          (if u i ∈ (S u).1 then 1 else 0)) 0
  have hdiff (u : Fin L → Fin q) (B : LSet q ℓ) (ω : Fin L → ℝ) :
      ∑ i : Fin L, ((if u i ∈ B.1 then (1 : ℝ) else 0) -
        (if u i ∈ (S u).1 then 1 else 0)) * ω i =
      (∑ i : Fin L, if u i ∈ B.1 then ω i else 0) -
        ∑ i : Fin L, if u i ∈ (S u).1 then ω i else 0 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
  have heq : sigPolytopeLR S = {ω : Fin L → ℝ | ∀ α, g α ω ≤ 0} := by
    ext ω
    simp only [sigPolytopeLR, ProbabilityTheory.isProbDist_iff,
      Set.mem_ofPred_eq, Sum.forall, Bool.forall_bool, Prod.forall, g, linSubConst_apply]
    constructor
    · rintro ⟨⟨hnn, hsum1⟩, hsig⟩
      refine ⟨⟨fun i ↦ by have := hnn i; simp; linarith, by simp; linarith, by simp; linarith⟩,
        fun u B ↦ by rw [hdiff]; linarith [hsig u B]⟩
    · rintro ⟨⟨hnn, hge1, hle1⟩, hsig⟩
      refine ⟨⟨fun i ↦ by have hi := hnn i; simp at hi; linarith,
          by simp at hge1 hle1; linarith⟩,
        fun u B ↦ by have huB := hsig u B; rw [hdiff] at huB; linarith⟩
  rw [heq]; exact TauCeti.isConvexPolyhedron_setOf_forall g

private lemma isCompact_sigPolytopeLR {q ℓ L : ℕ} (S : (Fin L → Fin q) → LSet q ℓ) :
    IsCompact (sigPolytopeLR S) :=
  Optimization.isCompact_piStdSimplex.of_isClosed_subset
    (isConvexPolyhedron_sigPolytopeLR S).isClosed fun _ hω ↦ hω.1

private lemma extremePoints_sigPolytopeLR_finite {q ℓ L : ℕ}
    (S : (Fin L → Fin q) → LSet q ℓ) : ((sigPolytopeLR S).extremePoints ℝ).Finite := by
  by_cases hne : (sigPolytopeLR S).Nonempty
  · exact (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp
      ⟨hne, isCompact_sigPolytopeLR S, isConvexPolyhedron_sigPolytopeLR S⟩).2.extremePoints_finite
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, extremePoints_empty]; exact Set.finite_empty

private lemma sum_tupleType_mul {q n L : ℕ} (c : Fin L → Fin n → Fin q)
    (g : (Fin L → Fin q) → ℝ) :
    (∑ u : Fin L → Fin q, tupleType c u * g u) =
      (n : ℝ)⁻¹ * ∑ j : Fin n, g (fun i ↦ c i j) := by
  classical
  have hterm : ∀ u : Fin L → Fin q, tupleType c u * g u =
      (n : ℝ)⁻¹ * ∑ j : Fin n, if (fun i ↦ c i j) = u then g u else 0 := fun u ↦ by
    rw [tupleType_def, Finset.card_filter, Nat.cast_sum, mul_assoc, Finset.sum_mul]
    exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp)
  simp_rw [hterm, ← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single (fun i ↦ c i j)]
  · simp
  · intro u _ hu; simp [Ne.symm hu]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- **Finite set of optimal weight vectors for relaxed `ℓ`-radius** (`list-rec-radius.tex`): for
every `q`, `ℓ` (`1 ≤ ℓ ≤ q`), and `L > 0`, there exists a finite set
`Ω ⊆ Optimization.piStdSimplex (Fin L)` such that for all `n` and `c : Fin L → Fin n → Fin q`,
some `ω ∈ Ω` achieves `avgRadLR ω (phiLRVec ℓ ∘ c) = radLRRelaxed (phiLRVec ℓ ∘ c)`. -/
theorem exists_finset_omega_radLRRelaxed (q ℓ L : ℕ) (hℓ : 1 ≤ ℓ) (hℓq : ℓ ≤ q)
    (hL : 0 < L) :
    ∃ Ω : Finset (Fin L → ℝ),
      (∀ ω ∈ Ω, ω ∈ Optimization.piStdSimplex (Fin L)) ∧
        ∀ (n : ℕ) (c : Fin L → Fin n → Fin q),
          ∃ ω ∈ Ω, avgRadLR ω (phiLRVec ℓ ∘ c) = radLRRelaxed (phiLRVec ℓ ∘ c) := by
  classical
  let _ : Nonempty (LSet q ℓ) := nonempty_lSet hℓq
  let Ω : Finset (Fin L → ℝ) :=
    Finset.univ.biUnion fun S : (Fin L → Fin q) → LSet q ℓ ↦
      (extremePoints_sigPolytopeLR_finite S).toFinset
  refine ⟨Ω, fun ω hω ↦ ?_, fun n c ↦ ?_⟩
  · obtain ⟨S, _, hωS⟩ := Finset.mem_biUnion.mp hω
    exact (extremePoints_subset ((Set.Finite.mem_toFinset _).mp hωS)).1
  · obtain ⟨ωStar, hωStar_mem, hωStar_eq⟩ :=
      exists_mem_stdSimplex_avgRadLR_eq_radLRRelaxed hℓ hℓq hL c
    choose S hS using fun u : Fin L → Fin q ↦ exists_lSet_sum_eq_maxOmegaLR hℓq ωStar u
    have hωStar_poly : ωStar ∈ sigPolytopeLR S :=
      ⟨hωStar_mem, fun u B ↦ (sum_if_mem_le_maxOmegaLR hℓq ωStar u B).trans_eq (hS u).symm⟩
    have hPoly : Convex.IsPolytope (sigPolytopeLR S) :=
      (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp
        ⟨⟨ωStar, hωStar_poly⟩, isCompact_sigPolytopeLR S,
          isConvexPolyhedron_sigPolytopeLR S⟩).2
    let V : Finset (Fin L → ℝ) := (extremePoints_sigPolytopeLR_finite S).toFinset
    have hhull : ωStar ∈ convexHull ℝ (V : Set (Fin L → ℝ)) := by
      rw [(extremePoints_sigPolytopeLR_finite S).coe_toFinset, ← hPoly.convexHull_extremePoints]
      exact hωStar_poly
    obtain ⟨w, hw_nn, hw_sum, hw_comb⟩ := Finset.mem_convexHull'.mp hhull
    have hV_ne : V.Nonempty := by
      by_contra hV
      rw [Finset.not_nonempty_iff_eq_empty.mp hV, Finset.sum_empty] at hw_sum
      exact one_ne_zero hw_sum.symm
    by_cases hn : n = 0
    · subst hn; obtain ⟨v₀, hv₀⟩ := hV_ne
      refine ⟨v₀, Finset.mem_biUnion.mpr ⟨S, Finset.mem_univ S, hv₀⟩, ?_⟩
      rw [avgRadLR_def, radLRRelaxed_eq_inv_mul hL]; simp
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
      let L_c : (Fin L → ℝ) →ₗ[ℝ] ℝ :=
        ∑ u : Fin L → Fin q, tupleType c u •
          ∑ i : Fin L, if u i ∈ (S u).1 then LinearMap.proj i else 0
      let LS : (Fin L → ℝ) → ℝ := fun ω ↦ 1 - L_c ω
      have hL_c : ∀ ω : Fin L → ℝ, L_c ω =
          ∑ u : Fin L → Fin q, tupleType c u *
            ∑ i : Fin L, if u i ∈ (S u).1 then ω i else 0 := fun ω ↦ by
        simp only [L_c, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun u _ ↦ congrArg _
          (Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp)
      have havg_LS : ∀ ω ∈ sigPolytopeLR S, avgRadLR ω (phiLRVec ℓ ∘ c) = LS ω := fun ω hω ↦ by
        rw [avgRadLR_eq_sum_sub_maxOmegaLR hℓ hℓq hn_pos hω.1 c]
        have hmax_eq : ∀ u : Fin L → Fin q,
            maxOmegaLR ℓ ω u = ∑ i : Fin L, if u i ∈ (S u).1 then ω i else 0 := fun u ↦ by
          rw [maxOmegaLR_eq_sup' hℓq]
          exact le_antisymm (Finset.sup'_le _ _ fun B _ ↦ hω.2 u B)
            (Finset.le_sup' (fun B : LSet q ℓ ↦ ∑ i : Fin L, if u i ∈ B.1 then ω i else 0)
              (Finset.mem_univ (S u)))
        dsimp only [LS]
        rw [hL_c ω, sum_tupleType_mul c (fun u ↦ ∑ i : Fin L, if u i ∈ (S u).1 then ω i else 0)]
        congr 2; exact Finset.sum_congr rfl fun j _ ↦ hmax_eq (fun i ↦ c i j)
      have hLS_aff : LS ωStar = ∑ v ∈ V, w v * LS v := by
        dsimp only [LS]; rw [← hw_comb, map_sum]
        calc 1 - ∑ v ∈ V, L_c (w v • v)
            = (∑ v ∈ V, w v) * 1 - ∑ v ∈ V, w v * L_c v := by
                rw [hw_sum, one_mul]; simp_rw [map_smul, smul_eq_mul]
          _ = ∑ v ∈ V, w v * (1 - L_c v) := by
              rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun v _ ↦ by ring
      obtain ⟨v₀, hv₀, hv₀_max⟩ := V.exists_max_image LS hV_ne
      have hv₀_poly : v₀ ∈ sigPolytopeLR S :=
        extremePoints_subset ((Set.Finite.mem_toFinset _).mp hv₀)
      refine ⟨v₀, Finset.mem_biUnion.mpr ⟨S, Finset.mem_univ S, hv₀⟩,
        le_antisymm (avgRadLR_le_radLRRelaxed hℓ hℓq hL hv₀_poly.1 c) ?_⟩
      rw [← hωStar_eq, havg_LS ωStar hωStar_poly, havg_LS v₀ hv₀_poly, hLS_aff]
      calc (∑ v ∈ V, w v * LS v)
          ≤ ∑ v ∈ V, w v * LS v₀ :=
            Finset.sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_left (hv₀_max v hv) (hw_nn v hv)
        _ = LS v₀ := by rw [← Finset.sum_mul, hw_sum, one_mul]

end FiniteWeights

end Papers.arxiv_2309_01800
