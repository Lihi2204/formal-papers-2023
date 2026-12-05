module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jop Briët, Davi Castro-Silva, "On the
   Threshold for Szemerédi's Theorem with Random Differences", arXiv:2304.03234 (v2),
   https://arxiv.org/abs/2304.03234v2, DOI: https://doi.org/10.37236/12415. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.MixedOperatorNorm
public import PaperLib.Combinatorics.Hypergraph.MultiHypergraph
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.SymmDiff
public import Papers.arxiv_2304_03234.Reduction

import PaperLib.Probability.Concentration.HypergraphPolynomial.Basic
import PaperLib.Probability.Concentration.HypergraphPolynomial.UniformSubset
import PaperLib.Probability.RandomMatrix.RademacherKhintchine
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Upper Bound on Critical Thresholds for Even Progression Lengths

Formalizes the even progression length case (`k = 2 * r`, `r ≥ 2`, `k ≥ 4`) from Section 3
(Footnote 1) of Briët–Castro-Silva (`arXiv:2304.03234v2`) under standard Lean axioms:

1. **Progressions and sign lift**: `evenProg` for `(2 * r)`-term progressions with coprime
   cardinality formula `card_evenProg_eq`, and lifted sign product `evenLiftSign` with symmetric
   difference multiplication identity `evenLiftSign_mul_evenLiftSign`.
2. **Pigeonhole fix of `D`**: `exists_fixed_diff_even_xorFormNonzero` extracts a fixed difference
   sequence `D : Fin m → G` from the average `xorFormNonzero` correlation lower bound.
3. **Symmetric single-index matrices**: `evenMatrix D r s i` on `s`-element subsets of `G`,
   symmetry `evenMatrix_isSymm`, exact quadratic-form identity `sum_evenMatrix_mul_evenLiftSign`,
   and the Rademacher `ℓ∞ → ℓ¹` lower bound `avg_inftyToOneNorm_evenMatrix_ge`.
4. **Hypergraph pruning and Khintchine bound**: `evenHypergraph` and `evenHypergraph_prune_tail`
   via uniform-subset hypergraph polynomial concentration, `prunedEvenMatrix` with operator-norm
   and pruning-error estimates (`l2OpNorm_prunedEvenMatrix_le`,
   `inftyToOneNorm_sub_prunedEvenMatrix_le`), and Rademacher Khintchine cancellation yielding the
   threshold bound `even_card_bound_of_xorFormNonzero`.

## Main declarations

* `evenProg`, `evenProg_def`, `mem_evenProg_iff`, `card_evenProg_eq`: even-length progressions.
* `evenLiftSign`, `evenLiftSign_def`, `evenLiftSign_abs`, `evenLiftSign_mul_evenLiftSign`: lifted
  `{-1, 1}` sign product on finite subsets.
* `exists_fixed_diff_even_xorFormNonzero`: finite pigeonhole extraction of a fixed sequence `D`.
* `evenMatrix`, `evenMatrix_def`, `evenMatrix_apply`, `evenMatrix_isSymm`,
  `sum_evenMatrix_mul_evenLiftSign`, `avg_inftyToOneNorm_evenMatrix_ge`: symmetric matrices and
  their `ℓ∞ → ℓ¹` lower bound.
* `evenHypergraph`, `evenHypergraph_verts`, `evenHypergraph_edges`, `evenHypergraph_inc`,
  `card_evenHypergraph_inc`, `rowL1Norm_evenMatrix_eq`, `rowL1Norm_evenMatrix_le_card`,
  `evenHypergraph_prune_tail`: hypergraph upper-tail bound on row `ℓ¹` weights.
* `prunedEvenMatrix`, `prunedEvenMatrix_def`, `prunedEvenMatrix_apply`,
  `prunedEvenMatrix_isSymm`, `l2OpNorm_prunedEvenMatrix_le`,
  `inftyToOneNorm_sub_prunedEvenMatrix_le`: pruned matrices and norm estimates.
* `even_card_bound_of_xorFormNonzero`: upper bound on `m` in terms of `(log |G|) ^ (2 * r + 1)`
  times `|G| ^ (1 - 2 / (2 * r))`.

## Source correspondence

* Jop Briët and Davi Castro-Silva, *On the Threshold for Szemerédi's Theorem with Random
  Differences*, `arXiv:2304.03234v2` (`random_szemeredi.tex`): Section 3, Footnote 1 and
  Sections 3.1, 3.3–3.5 (pp. 8–13, lines 582–594, 637, 710–982).

## Formalization Notes

None in this even-length module; the pruning step uses the repaired uniform-subset hypergraph tail
bound (`ProbabilityTheory.uniformSubset_hypergraphPoly_tail_of_pos`) with explicit `r`-dependent
constants `C_even, C'_tail > 0`.
-/

@[expose] public section

open Finset
open scoped BigOperators Matrix.Norms.L2Operator symmDiff

namespace Papers.arxiv_2304_03234

/-! ### Progressions and Sign Lift -/

/-- The `2 * r`-term arithmetic progression `{x + ℓ • D i | ℓ : Fin (2 * r)}` in `G`. -/
def evenProg {G : Type*} [AddCommGroup G] [DecidableEq G] {m : ℕ}
    (D : Fin m → G) (i : Fin m) (r : ℕ) (x : G) : Finset G :=
  Finset.univ.image fun ℓ : Fin (2 * r) ↦ x + (ℓ : ℕ) • D i

/-- Definitional unfolding of `evenProg`. -/
theorem evenProg_def {G : Type*} [AddCommGroup G] [DecidableEq G] {m : ℕ}
    (D : Fin m → G) (i : Fin m) (r : ℕ) (x : G) :
    evenProg D i r x = Finset.univ.image fun ℓ : Fin (2 * r) ↦ x + (ℓ : ℕ) • D i :=
  rfl

/-- Membership characterization of `evenProg`. -/
@[simp, grind =]
theorem mem_evenProg_iff {G : Type*} [AddCommGroup G] [DecidableEq G] {m : ℕ}
    (D : Fin m → G) (i : Fin m) (r : ℕ) (x y : G) :
    y ∈ evenProg D i r x ↔ ∃ ℓ : Fin (2 * r), x + (ℓ : ℕ) • D i = y := by
  simp [evenProg_def]

/-- When `D i ≠ 0` and `Fintype.card G` is coprime to `(2 * r - 1)!`, `evenProg D i r x` has
cardinality `2 * r`. -/
theorem card_evenProg_eq {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m : ℕ} {D : Fin m → G} {i : Fin m} {r : ℕ} (x : G)
    (hcop : Nat.Coprime (Fintype.card G) (2 * r - 1).factorial) (hDi : D i ≠ 0) :
    #(evenProg D i r x) = 2 * r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [evenProg_def]
  · have hinj : Function.Injective (fun ℓ : Fin (2 * r) ↦ x + (ℓ : ℕ) • D i) :=
      inj_arithProg_of_coprime (by omega) hcop hDi x
    rw [evenProg_def, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- The lifted `{-1, 1}` sign product `∏ y ∈ S, signZ Z y` on a finite subset `S : Finset G`. -/
def evenLiftSign {G : Type*} (Z : G → Bool) (S : Finset G) : ℝ :=
  ∏ y ∈ S, signZ Z y

/-- Definitional unfolding of `evenLiftSign`. -/
theorem evenLiftSign_def {G : Type*} (Z : G → Bool) (S : Finset G) :
    evenLiftSign Z S = ∏ y ∈ S, signZ Z y :=
  rfl

/-- Every lifted sign `evenLiftSign Z S` has absolute value `1`. -/
@[simp]
theorem evenLiftSign_abs {G : Type*} (Z : G → Bool) (S : Finset G) :
    |evenLiftSign Z S| = 1 := by
  rw [evenLiftSign_def, Finset.abs_prod]
  exact Finset.prod_eq_one fun y _ ↦ signZ_abs Z y

/-- Multiplicative cancellation of lifted signs across symmetric difference:
`evenLiftSign Z S * evenLiftSign Z T = ∏ y ∈ symmDiff S T, signZ Z y`. -/
theorem evenLiftSign_mul_evenLiftSign {G : Type*} [DecidableEq G]
    (Z : G → Bool) (S T : Finset G) :
    evenLiftSign Z S * evenLiftSign Z T = ∏ y ∈ symmDiff S T, signZ Z y := by
  have hST_eq : S \ (S ∩ T) = S \ T := by
    ext y
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hTS_eq : T \ (S ∩ T) = T \ S := by
    ext y
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hS : ∏ y ∈ S, signZ Z y = (∏ y ∈ S \ T, signZ Z y) * (∏ y ∈ S ∩ T, signZ Z y) := by
    rw [← hST_eq, Finset.prod_sdiff Finset.inter_subset_left]
  have hT : ∏ y ∈ T, signZ Z y = (∏ y ∈ T \ S, signZ Z y) * (∏ y ∈ S ∩ T, signZ Z y) := by
    rw [← hTS_eq, Finset.prod_sdiff Finset.inter_subset_right]
  have hsq : (∏ y ∈ S ∩ T, signZ Z y) * (∏ y ∈ S ∩ T, signZ Z y) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun y _ ↦ ?_
    rw [← sq, signZ_sq]
  have hdisj : Disjoint (S \ T) (T \ S) :=
    Finset.disjoint_left.mpr fun y hy1 hy2 ↦
      (Finset.mem_sdiff.mp hy2).2 (Finset.mem_sdiff.mp hy1).1
  rw [evenLiftSign_def, evenLiftSign_def, hS, hT]
  calc
    ((∏ y ∈ S \ T, signZ Z y) * (∏ y ∈ S ∩ T, signZ Z y)) *
        ((∏ y ∈ T \ S, signZ Z y) * (∏ y ∈ S ∩ T, signZ Z y))
      = ((∏ y ∈ S \ T, signZ Z y) * (∏ y ∈ T \ S, signZ Z y)) *
          ((∏ y ∈ S ∩ T, signZ Z y) * (∏ y ∈ S ∩ T, signZ Z y)) := by ring
    _ = (∏ y ∈ S \ T ∪ T \ S, signZ Z y) * 1 := by rw [Finset.prod_union hdisj, hsq]
    _ = ∏ y ∈ symmDiff S T, signZ Z y := by rw [mul_one, Finset.symmDiff_def]

/-! ### Pigeonhole Selection of Fixed Difference Sequence -/

/-- Finite pigeonhole over `D : Fin m → G`: an average lower bound `c₀` on the supremum of
`|xorFormNonzero (2 * r) D σ Z|` yields a fixed difference sequence `D : Fin m → G` whose
unnormalized sign-average supremum is at least `c₀ * m * |G|`. -/
theorem exists_fixed_diff_even_xorFormNonzero
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m r : ℕ} (hm : 1 ≤ m) {c₀ : ℝ}
    (h : c₀ ≤ ((Fintype.card G : ℝ) ^ m * (2 : ℝ) ^ m)⁻¹ *
      ∑ D : Fin m → G, ∑ σ : Fin m → Bool,
        (Finset.univ : Finset (G → Bool)).sup' ⟨fun _ ↦ true, Finset.mem_univ _⟩
          (fun Z ↦ |xorFormNonzero (2 * r) D σ Z|)) :
    ∃ D : Fin m → G,
      c₀ * (m : ℝ) * (Fintype.card G : ℝ) ≤
        ((2 : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Bool,
          (Finset.univ : Finset (G → Bool)).sup' ⟨fun _ ↦ true, Finset.mem_univ _⟩
            (fun Z ↦ |∑ i : Fin m, if D i ≠ 0 then
              (if σ i then (1 : ℝ) else -1) *
                ∑ x : G, ∏ ℓ : Fin (2 * r), signZ Z (x + (ℓ : ℕ) • D i)
              else 0|) := by
  let N : ℝ := (Fintype.card G : ℝ)
  have hN_pos : 0 < N := by dsimp only [N]; exact_mod_cast Fintype.card_pos (α := G)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hNm_pos : 0 < N ^ m := by positivity
  let UZ : Finset (G → Bool) := Finset.univ
  let hUZ : UZ.Nonempty := ⟨fun _ ↦ true, Finset.mem_univ _⟩
  let avg : (Fin m → G) → ℝ := fun D ↦
    ((2 : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Bool, UZ.sup' hUZ (fun Z ↦ |xorFormNonzero (2 * r) D σ Z|)
  have hexists : ∃ D : Fin m → G, c₀ ≤ avg D := by
    by_contra hno
    push Not at hno
    have hsum_lt : ∑ D : Fin m → G, avg D < ∑ _D : Fin m → G, c₀ :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun D _ ↦ hno D
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_pow] at hsum_lt
    have hmul_lt : (N ^ m)⁻¹ * ∑ D : Fin m → G, avg D < c₀ := by
      have hlt := mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr hNm_pos)
      rwa [← mul_assoc, inv_mul_cancel₀ hNm_pos.ne', one_mul] at hlt
    have hrew : ((N ^ m * (2 : ℝ) ^ m)⁻¹ * ∑ D : Fin m → G, ∑ σ : Fin m → Bool,
        UZ.sup' hUZ (fun Z ↦ |xorFormNonzero (2 * r) D σ Z|)) = (N ^ m)⁻¹ * ∑ D, avg D := by
      dsimp only [avg]; rw [← Finset.mul_sum, mul_inv, mul_assoc]
    linarith [h.trans_eq hrew]
  rcases hexists with ⟨D, hD⟩
  refine ⟨D, ?_⟩
  have hmN_pos : 0 < (m : ℝ) * N := mul_pos hm_pos hN_pos
  have havg_eq :
      ((m : ℝ) * N) * avg D =
        ((2 : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Bool,
          UZ.sup' hUZ (fun Z ↦ |∑ i : Fin m, if D i ≠ 0 then
            (if σ i then (1 : ℝ) else -1) *
              ∑ x : G, ∏ ℓ : Fin (2 * r), signZ Z (x + (ℓ : ℕ) • D i)
            else 0|) := by
    dsimp only [avg]
    rw [mul_left_comm ((m : ℝ) * N) ((2 : ℝ) ^ m)⁻¹ _, Finset.mul_sum]
    refine congr_arg _ (Finset.sum_congr rfl fun σ _ ↦ ?_)
    have hsup_eq : ((m : ℝ) * N) * UZ.sup' hUZ (fun Z ↦ |xorFormNonzero (2 * r) D σ Z|) =
        UZ.sup' hUZ (fun Z ↦ ((m : ℝ) * N) * |xorFormNonzero (2 * r) D σ Z|) := by
      refine le_antisymm ?_ (Finset.sup'_le hUZ _ fun Z hZ ↦ mul_le_mul_of_nonneg_left
        (Finset.le_sup' (fun Z' ↦ |xorFormNonzero (2 * r) D σ Z'|) hZ) hmN_pos.le)
      obtain ⟨Z₀, hZ₀_mem, hZ₀⟩ :=
        Finset.exists_mem_eq_sup' hUZ (fun Z ↦ |xorFormNonzero (2 * r) D σ Z|)
      exact hZ₀ ▸ Finset.le_sup' (fun Z ↦ ((m : ℝ) * N) * |xorFormNonzero (2 * r) D σ Z|) hZ₀_mem
    rw [hsup_eq]
    congr 1; ext Z
    rw [xorFormNonzero_def]
    change ((m : ℝ) * N) * |((m : ℝ) * N)⁻¹ * ∑ i : Fin m, if D i ≠ 0 then
        ∑ x : G, (if σ i then (1 : ℝ) else -1) * ∏ ℓ : Fin (2 * r), signZ Z (x + (ℓ : ℕ) • D i)
      else 0| = _
    rw [abs_mul, abs_of_pos (inv_pos.mpr hmN_pos), ← mul_assoc,
      mul_inv_cancel₀ hmN_pos.ne', one_mul]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hDi : D i ≠ 0
    · rw [ite_eq_left hDi, ite_eq_left hDi, Finset.mul_sum]
    · rw [ite_eq_right hDi, ite_eq_right hDi]
  calc
    c₀ * (m : ℝ) * N = ((m : ℝ) * N) * c₀ := by ring
    _ ≤ ((m : ℝ) * N) * avg D := mul_le_mul_of_nonneg_left hD hmN_pos.le
    _ = _ := havg_eq

/-! ### Symmetric Single-Index Matrices and Lower Bound -/

/-- For `D : Fin m → G`, progression half-length `r`, subset size `s`, and index `i : Fin m`,
`evenMatrix D r s i` is the symmetric matrix indexed by `s`-element subsets of `G` whose `(S, T)`
entry counts progressions `evenProg D i r x` equal to `symmDiff S.1 T.1` and intersecting `S.1`
in `r` elements (when `D i ≠ 0`, and `0` otherwise). -/
def evenMatrix {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m : ℕ} (D : Fin m → G) (r s : ℕ) (i : Fin m) :
    Matrix ((Finset.univ : Finset G).powersetCard s)
      ((Finset.univ : Finset G).powersetCard s) ℝ :=
  Matrix.of fun S T ↦
    if D i ≠ 0 then
      ∑ x : G, if #(S.1 ∩ evenProg D i r x) = r ∧ symmDiff S.1 T.1 = evenProg D i r x
        then (1 : ℝ) else 0
    else 0

/-- Definitional unfolding of `evenMatrix`. -/
theorem evenMatrix_def {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m : ℕ} (D : Fin m → G) (r s : ℕ) (i : Fin m) :
    evenMatrix D r s i = Matrix.of fun S T ↦
      if D i ≠ 0 then
        ∑ x : G, if #(S.1 ∩ evenProg D i r x) = r ∧ symmDiff S.1 T.1 = evenProg D i r x
          then (1 : ℝ) else 0
      else 0 :=
  rfl

/-- Entrywise evaluation of `evenMatrix`. -/
@[simp, grind =]
theorem evenMatrix_apply {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m : ℕ} (D : Fin m → G) (r s : ℕ) (i : Fin m)
    (S T : (Finset.univ : Finset G).powersetCard s) :
    evenMatrix D r s i S T =
      if D i ≠ 0 then
        ∑ x : G, if #(S.1 ∩ evenProg D i r x) = r ∧ symmDiff S.1 T.1 = evenProg D i r x
          then (1 : ℝ) else 0
      else 0 :=
  rfl

private lemma card_inter_symmDiff_eq {G : Type*} [DecidableEq G] {S T P : Finset G}
    (hST : #S = #T) (hP : symmDiff S T = P) : #(S ∩ P) = #(T ∩ P) := by
  have hSP : S ∩ P = S \ T := by
    ext x
    rw [← hP]
    simp only [Finset.mem_inter, Finset.mem_symmDiff, Finset.mem_sdiff]
    tauto
  have hTP : T ∩ P = T \ S := by
    ext x
    rw [← hP]
    simp only [Finset.mem_inter, Finset.mem_symmDiff, Finset.mem_sdiff]
    tauto
  have hS_split : #(S \ T) + #(S ∩ T) = #S := Finset.card_sdiff_add_card_inter S T
  have hT_split : #(T \ S) + #(T ∩ S) = #T := Finset.card_sdiff_add_card_inter T S
  rw [hSP, hTP]
  rw [Finset.inter_comm] at hT_split
  omega

/-- Every `evenMatrix D r s i` is symmetric. -/
theorem evenMatrix_isSymm {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m : ℕ} (D : Fin m → G) (r s : ℕ) (i : Fin m) :
    (evenMatrix D r s i).IsSymm := by
  ext S T
  rw [Matrix.transpose_apply, evenMatrix_apply, evenMatrix_apply]
  by_cases hDi : D i ≠ 0
  · rw [ite_eq_left hDi, ite_eq_left hDi]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hST : #S.1 = #T.1 := by
      have hS := (Finset.mem_powersetCard.mp S.2).2
      have hT := (Finset.mem_powersetCard.mp T.2).2
      omega
    have hiff :
        (#(T.1 ∩ evenProg D i r x) = r ∧ symmDiff T.1 S.1 = evenProg D i r x) ↔
          (#(S.1 ∩ evenProg D i r x) = r ∧ symmDiff S.1 T.1 = evenProg D i r x) := by
      constructor <;> rintro ⟨hc, hsd⟩
      · have hsd' : symmDiff S.1 T.1 = evenProg D i r x := by rwa [symmDiff_comm]
        exact ⟨(card_inter_symmDiff_eq hST hsd').symm ▸ hc, hsd'⟩
      · have hsd' : symmDiff T.1 S.1 = evenProg D i r x := by rwa [symmDiff_comm]
        exact ⟨card_inter_symmDiff_eq hST hsd ▸ hc, hsd'⟩
    simp only [hiff]
  · rw [ite_eq_right hDi, ite_eq_right hDi]

private lemma symmDiff_eq_iff_eq_symmDiff {G : Type*} [DecidableEq G] (S T P : Finset G) :
    symmDiff S T = P ↔ T = symmDiff S P := by
  constructor <;> intro h <;> ext x <;> have hx := Finset.ext_iff.mp h x <;>
    simp only [Finset.mem_symmDiff] at hx ⊢ <;> tauto

private lemma card_symmDiff_eq_of_card_inter {G : Type*} [DecidableEq G] {S P : Finset G}
    {r s : ℕ} (hS : #S = s) (hP : #P = 2 * r) (hSP : #(S ∩ P) = r) :
    #(symmDiff S P) = s := by
  have h1 : #(S \ P) + #(S ∩ P) = #S := Finset.card_sdiff_add_card_inter S P
  have h2 : #(P \ S) + #(P ∩ S) = #P := Finset.card_sdiff_add_card_inter P S
  rw [Finset.inter_comm] at h2
  have hdisj : Disjoint (S \ P) (P \ S) :=
    Finset.disjoint_left.mpr fun y hy1 hy2 ↦
      (Finset.mem_sdiff.mp hy2).2 (Finset.mem_sdiff.mp hy1).1
  rw [Finset.symmDiff_def, Finset.card_union_of_disjoint hdisj]
  omega

private lemma prod_evenProg_eq {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m : ℕ} {D : Fin m → G} {i : Fin m} {r : ℕ} (Z : G → Bool) (x : G)
    (hcop : Nat.Coprime (Fintype.card G) (2 * r - 1).factorial) (hDi : D i ≠ 0) :
    ∏ y ∈ evenProg D i r x, signZ Z y = ∏ ℓ : Fin (2 * r), signZ Z (x + (ℓ : ℕ) • D i) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [evenProg_def]
  · have hinj : Function.Injective (fun ℓ : Fin (2 * r) ↦ x + (ℓ : ℕ) • D i) :=
      inj_arithProg_of_coprime (by omega) hcop hDi x
    rw [evenProg_def, Finset.prod_image fun a _ b _ hab ↦ hinj hab]

private lemma union_inter_eq_left {α : Type*} [DecidableEq α] {A B P : Finset α}
    (hAP : A ⊆ P) (hBP : Disjoint B P) : (A ∪ B) ∩ P = A := by
  ext y
  simp only [Finset.mem_inter, Finset.mem_union]
  exact ⟨fun ⟨hy, hyP⟩ ↦ hy.elim id (fun hyB ↦ False.elim (Finset.disjoint_left.mp hBP hyB hyP)),
    fun hy ↦ ⟨Or.inl hy, hAP hy⟩⟩

private lemma union_sdiff_eq_right {α : Type*} [DecidableEq α] {A B P : Finset α}
    (hAP : A ⊆ P) (hBP : Disjoint B P) : (A ∪ B) \ P = B := by
  ext y
  simp only [Finset.mem_sdiff, Finset.mem_union]
  exact ⟨fun ⟨hy, hnP⟩ ↦ hy.elim (fun hyA ↦ False.elim (hnP (hAP hyA))) id,
    fun hy ↦ ⟨Or.inr hy, Finset.disjoint_left.mp hBP hy⟩⟩

private lemma card_filter_powersetCard_inter {G : Type*} [Fintype G] [DecidableEq G]
    {P : Finset G} {r s : ℕ} (hP : #P = 2 * r) (hrs : r ≤ s) :
    #((Finset.univ : Finset ((Finset.univ : Finset G).powersetCard s)).filter
        (fun S ↦ #(S.1 ∩ P) = r)) =
      Nat.choose (2 * r) r * Nat.choose (Fintype.card G - 2 * r) (s - r) := by
  have hbij :
      #((Finset.univ : Finset ((Finset.univ : Finset G).powersetCard s)).filter
          (fun S ↦ #(S.1 ∩ P) = r)) =
        #(P.powersetCard r ×ˢ (Finset.univ \ P).powersetCard (s - r)) := by
    symm
    refine Finset.card_bij
      (fun AB hAB ↦ ⟨AB.1 ∪ AB.2, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩⟩)
      ?_ ?_ ?_
    · rcases Finset.mem_product.mp hAB with ⟨hA, hB⟩
      have hAP : AB.1 ⊆ P := (Finset.mem_powersetCard.mp hA).1
      have hAc : #AB.1 = r := (Finset.mem_powersetCard.mp hA).2
      have hBP : AB.2 ⊆ Finset.univ \ P := (Finset.mem_powersetCard.mp hB).1
      have hBc : #AB.2 = s - r := (Finset.mem_powersetCard.mp hB).2
      have hdisj : Disjoint AB.1 AB.2 :=
        Finset.disjoint_left.mpr fun y hy1 hy2 ↦ (Finset.mem_sdiff.mp (hBP hy2)).2 (hAP hy1)
      rw [Finset.card_union_of_disjoint hdisj, hAc, hBc]; omega
    · intro AB hAB
      rcases Finset.mem_product.mp hAB with ⟨hA, hB⟩
      have hAP : AB.1 ⊆ P := (Finset.mem_powersetCard.mp hA).1
      have hAc : #AB.1 = r := (Finset.mem_powersetCard.mp hA).2
      have hBP : Disjoint AB.2 P := Finset.disjoint_left.mpr fun y hy hyP ↦
        (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hB).1 hy)).2 hyP
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp only
      rw [union_inter_eq_left hAP hBP, hAc]
    · intro AB₁ hAB₁ AB₂ hAB₂ hEq
      have hA₁P : AB₁.1 ⊆ P := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hAB₁).1).1
      have hB₁P : Disjoint AB₁.2 P := Finset.disjoint_left.mpr fun y hy hyP ↦
        (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp
          (Finset.mem_product.mp hAB₁).2).1 hy)).2 hyP
      have hA₂P : AB₂.1 ⊆ P := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hAB₂).1).1
      have hB₂P : Disjoint AB₂.2 P := Finset.disjoint_left.mpr fun y hy hyP ↦
        (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp
          (Finset.mem_product.mp hAB₂).2).1 hy)).2 hyP
      have hset : AB₁.1 ∪ AB₁.2 = AB₂.1 ∪ AB₂.2 := congrArg Subtype.val hEq
      refine Prod.ext ?_ ?_
      · calc AB₁.1 = (AB₁.1 ∪ AB₁.2) ∩ P := (union_inter_eq_left hA₁P hB₁P).symm
          _ = (AB₂.1 ∪ AB₂.2) ∩ P := by rw [hset]
          _ = AB₂.1 := union_inter_eq_left hA₂P hB₂P
      · calc AB₁.2 = (AB₁.1 ∪ AB₁.2) \ P := (union_sdiff_eq_right hA₁P hB₁P).symm
          _ = (AB₂.1 ∪ AB₂.2) \ P := by rw [hset]
          _ = AB₂.2 := union_sdiff_eq_right hA₂P hB₂P
    · intro S hS
      have hSr : #(S.1 ∩ P) = r := (Finset.mem_filter.mp hS).2
      have hSc : #S.1 = s := (Finset.mem_powersetCard.mp S.2).2
      have hsdiff_c : #(S.1 \ P) = s - r := by
        have hsum : #(S.1 \ P) + #(S.1 ∩ P) = #S.1 := Finset.card_sdiff_add_card_inter S.1 P
        omega
      refine ⟨(S.1 ∩ P, S.1 \ P), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
      · exact Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hSr⟩
      · exact Finset.mem_powersetCard.mpr
          ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _) le_rfl, hsdiff_c⟩
      · apply Subtype.ext; dsimp only
        exact (Finset.union_comm _ _).trans (Finset.sdiff_union_inter S.1 P)
  rw [hbij, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
    Finset.card_sdiff_of_subset (Finset.subset_univ P), Finset.card_univ, hP]

/-- Exact quadratic-form identity for `evenMatrix`: when `D i ≠ 0`, `|G|` is coprime to
`(2 * r - 1)!`, and `r ≤ s`, pairing `evenMatrix D r s i` with `evenLiftSign Z` reproduces
the progression sign sum scaled by `choose (2 * r) r * choose (|G| - 2 * r) (s - r)`. -/
theorem sum_evenMatrix_mul_evenLiftSign {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m : ℕ} (D : Fin m → G) (i : Fin m) {r s : ℕ} (Z : G → Bool)
    (hcop : Nat.Coprime (Fintype.card G) (2 * r - 1).factorial) (hDi : D i ≠ 0) (hrs : r ≤ s) :
    ∑ S : (Finset.univ : Finset G).powersetCard s,
      ∑ T : (Finset.univ : Finset G).powersetCard s,
        evenLiftSign Z S.1 * evenMatrix D r s i S T * evenLiftSign Z T.1 =
      (Nat.choose (2 * r) r : ℝ) * (Nat.choose (Fintype.card G - 2 * r) (s - r) : ℝ) *
        ∑ x : G, ∏ ℓ : Fin (2 * r), signZ Z (x + (ℓ : ℕ) • D i) := by
  have hterm : ∀ S T : (Finset.univ : Finset G).powersetCard s,
      evenLiftSign Z S.1 * evenMatrix D r s i S T * evenLiftSign Z T.1 =
        ∑ x : G, if #(S.1 ∩ evenProg D i r x) = r ∧ symmDiff S.1 T.1 = evenProg D i r x then
          ∏ y ∈ evenProg D i r x, signZ Z y
        else 0 := by
    intro S T
    rw [evenMatrix_apply, ite_eq_left hDi]
    have hmul :
        evenLiftSign Z S.1 *
            (∑ x : G, if #(S.1 ∩ evenProg D i r x) = r ∧ symmDiff S.1 T.1 = evenProg D i r x
              then (1 : ℝ) else 0) * evenLiftSign Z T.1 =
          (∑ x : G, if #(S.1 ∩ evenProg D i r x) = r ∧ symmDiff S.1 T.1 = evenProg D i r x
              then (1 : ℝ) else 0) * (evenLiftSign Z S.1 * evenLiftSign Z T.1) := by
      ring
    rw [hmul, Finset.sum_mul, evenLiftSign_mul_evenLiftSign]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs with h
    · rw [one_mul, h.2]
    · simp
  simp_rw [hterm]
  have hswap :
      (∑ S : (Finset.univ : Finset G).powersetCard s,
          ∑ T : (Finset.univ : Finset G).powersetCard s,
            ∑ x : G, if #(S.1 ∩ evenProg D i r x) = r ∧ symmDiff S.1 T.1 = evenProg D i r x then
              ∏ y ∈ evenProg D i r x, signZ Z y
            else 0) =
        ∑ x : G, ∑ S : (Finset.univ : Finset G).powersetCard s,
          ∑ T : (Finset.univ : Finset G).powersetCard s,
            if #(S.1 ∩ evenProg D i r x) = r ∧ symmDiff S.1 T.1 = evenProg D i r x then
              ∏ y ∈ evenProg D i r x, signZ Z y
            else 0 := by
    calc
      (∑ S, ∑ T, ∑ x, _) = ∑ S, ∑ x, ∑ T, _ := Finset.sum_congr rfl fun S _ ↦ Finset.sum_comm
      _ = ∑ x, ∑ S, ∑ T, _ := Finset.sum_comm
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hPx_card : #(evenProg D i r x) = 2 * r := card_evenProg_eq x hcop hDi
  have hinner_S : ∀ S : (Finset.univ : Finset G).powersetCard s,
      (∑ T : (Finset.univ : Finset G).powersetCard s,
          if #(S.1 ∩ evenProg D i r x) = r ∧ symmDiff S.1 T.1 = evenProg D i r x then
            ∏ y ∈ evenProg D i r x, signZ Z y
          else 0) =
        if #(S.1 ∩ evenProg D i r x) = r then ∏ y ∈ evenProg D i r x, signZ Z y else 0 := by
    intro S
    by_cases hSP : #(S.1 ∩ evenProg D i r x) = r
    · rw [ite_eq_left hSP]
      have hSc : #S.1 = s := (Finset.mem_powersetCard.mp S.2).2
      let T₀ : (Finset.univ : Finset G).powersetCard s :=
        ⟨symmDiff S.1 (evenProg D i r x), Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
          card_symmDiff_eq_of_card_inter hSc hPx_card hSP⟩⟩
      have huniq : ∀ T : (Finset.univ : Finset G).powersetCard s,
          (#(S.1 ∩ evenProg D i r x) = r ∧ symmDiff S.1 T.1 = evenProg D i r x) ↔ T = T₀ := by
        intro T
        rw [and_iff_right hSP, symmDiff_eq_iff_eq_symmDiff]
        exact ⟨fun hT ↦ Subtype.ext hT, fun hT ↦ congrArg Subtype.val hT⟩
      simp_rw [huniq]
      simp
    · have hzero : ∀ T : (Finset.univ : Finset G).powersetCard s,
          (if #(S.1 ∩ evenProg D i r x) = r ∧ symmDiff S.1 T.1 = evenProg D i r x then
            ∏ y ∈ evenProg D i r x, signZ Z y else 0) = 0 :=
        fun T ↦ ite_eq_right fun h ↦ hSP h.1
      simp_rw [hzero, Finset.sum_const_zero]
      exact (ite_eq_right hSP).symm
  simp_rw [hinner_S]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    card_filter_powersetCard_inter hPx_card hrs, prod_evenProg_eq Z x hcop hDi]
  push_cast
  ring

/-- Lower bound on the Rademacher average of `Matrix.inftyToOneNorm` of the signed sum of
`evenMatrix D r s i` from a fixed difference sequence `D : Fin m → G`. -/
theorem avg_inftyToOneNorm_evenMatrix_ge {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m r s : ℕ} (D : Fin m → G) (hcop : Nat.Coprime (Fintype.card G) (2 * r - 1).factorial)
    (hrs : r ≤ s) {c₀ : ℝ}
    (hD : c₀ * (m : ℝ) * (Fintype.card G : ℝ) ≤
      ((2 : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Bool,
        (Finset.univ : Finset (G → Bool)).sup' ⟨fun _ ↦ true, Finset.mem_univ _⟩
          (fun Z ↦ |∑ i : Fin m, if D i ≠ 0 then
            (if σ i then (1 : ℝ) else -1) *
              ∑ x : G, ∏ ℓ : Fin (2 * r), signZ Z (x + (ℓ : ℕ) • D i)
            else 0|)) :
    c₀ * (Nat.choose (2 * r) r : ℝ) * (Nat.choose (Fintype.card G - 2 * r) (s - r) : ℝ) *
        (m : ℝ) * (Fintype.card G : ℝ) ≤
      ((2 : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Bool,
        Matrix.inftyToOneNorm
          (∑ i : Fin m, (if σ i then (1 : ℝ) else -1) • evenMatrix D r s i) := by
  let K : ℝ := (Nat.choose (2 * r) r : ℝ) * (Nat.choose (Fintype.card G - 2 * r) (s - r) : ℝ)
  have hK_nn : 0 ≤ K := by dsimp only [K]; positivity
  let UZ : Finset (G → Bool) := Finset.univ
  let hUZ : UZ.Nonempty := ⟨fun _ ↦ true, Finset.mem_univ _⟩
  have hσ_le : ∀ σ : Fin m → Bool,
      K * UZ.sup' hUZ (fun Z ↦ |∑ i : Fin m, if D i ≠ 0 then
          (if σ i then (1 : ℝ) else -1) *
            ∑ x : G, ∏ ℓ : Fin (2 * r), signZ Z (x + (ℓ : ℕ) • D i)
          else 0|) ≤
        Matrix.inftyToOneNorm
          (∑ i : Fin m, (if σ i then (1 : ℝ) else -1) • evenMatrix D r s i) := by
    intro σ
    obtain ⟨Z, _, hZ⟩ := Finset.exists_mem_eq_sup' hUZ (fun Z ↦ |∑ i : Fin m, if D i ≠ 0 then
      (if σ i then (1 : ℝ) else -1) * ∑ x : G, ∏ ℓ : Fin (2 * r), signZ Z (x + (ℓ : ℕ) • D i)
      else 0|)
    rw [hZ]
    let Aσ := ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) • evenMatrix D r s i
    let u : ((Finset.univ : Finset G).powersetCard s) → ℝ := fun S ↦ evenLiftSign Z S.1
    have hu : ∀ S, |u S| ≤ 1 := fun S ↦ by simp [u]
    have hnorm := Matrix.abs_sum_mul_le_inftyToOneNorm Aσ hu hu
    have hid :
        (∑ S, ∑ T, u S * Aσ S T * u T) =
          K * ∑ i : Fin m, if D i ≠ 0 then
            (if σ i then (1 : ℝ) else -1) *
              ∑ x : G, ∏ ℓ : Fin (2 * r), signZ Z (x + (ℓ : ℕ) • D i)
          else 0 := by
      have hexp : (∑ S, ∑ T, u S * Aσ S T * u T) =
          ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) *
            ∑ S, ∑ T, evenLiftSign Z S.1 * evenMatrix D r s i S T * evenLiftSign Z T.1 := by
        simp_rw [Aσ, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, u]
        have h1 : ∀ S T : (Finset.univ : Finset G).powersetCard s,
            evenLiftSign Z S.1 *
                (∑ i : Fin m, (if σ i then (1 : ℝ) else -1) * evenMatrix D r s i S T) *
                evenLiftSign Z T.1 =
              ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) *
                (evenLiftSign Z S.1 * evenMatrix D r s i S T * evenLiftSign Z T.1) := by
          intro S T; rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        simp_rw [h1]
        rw [Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_comm), Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ by simp_rw [← Finset.mul_sum]
      rw [hexp, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hDi : D i ≠ 0
      · rw [ite_eq_left hDi, sum_evenMatrix_mul_evenLiftSign D i Z hcop hDi hrs]
        dsimp only [K]; ring
      · rw [ite_eq_right hDi, mul_zero]
        have hzero : (∑ S : (Finset.univ : Finset G).powersetCard s,
            ∑ T : (Finset.univ : Finset G).powersetCard s,
              evenLiftSign Z S.1 * evenMatrix D r s i S T * evenLiftSign Z T.1) = 0 :=
          Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
            rw [evenMatrix_apply, ite_eq_right hDi]; simp
        rw [hzero, mul_zero]
    rw [hid, abs_mul, abs_of_nonneg hK_nn] at hnorm
    exact hnorm
  calc
    c₀ * (Nat.choose (2 * r) r : ℝ) * (Nat.choose (Fintype.card G - 2 * r) (s - r) : ℝ) *
        (m : ℝ) * (Fintype.card G : ℝ)
      = K * (c₀ * (m : ℝ) * (Fintype.card G : ℝ)) := by dsimp only [K]; ring
    _ ≤ ((2 : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Bool,
          K * UZ.sup' hUZ (fun Z ↦ |∑ i : Fin m, if D i ≠ 0 then
            (if σ i then (1 : ℝ) else -1) *
              ∑ x : G, ∏ ℓ : Fin (2 * r), signZ Z (x + (ℓ : ℕ) • D i)
            else 0|) := by
          refine (mul_le_mul_of_nonneg_left hD hK_nn).trans_eq ?_
          rw [← mul_assoc, mul_comm K ((2 : ℝ) ^ m)⁻¹, mul_assoc, Finset.mul_sum]
    _ ≤ ((2 : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Bool, Matrix.inftyToOneNorm
          (∑ i : Fin m, (if σ i then (1 : ℝ) else -1) • evenMatrix D r s i) := by
        gcongr with σ; exact hσ_le σ

/-! ### Hypergraph Pruning and Khintchine Bound -/

/-- The `r`-uniform multi-hypergraph on `G` with edge indices
`(x, I) ∈ G × powersetCard r (Fin (2 * r))` and incidence sets `I.image (fun ℓ ↦ x + ℓ • D i)`. -/
def evenHypergraph {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m : ℕ} (D : Fin m → G) (r : ℕ) (i : Fin m) :
    MultiHypergraph G (G × Finset (Fin (2 * r))) where
  verts := Finset.univ
  edges := Finset.univ ×ˢ (Finset.univ : Finset (Fin (2 * r))).powersetCard r
  inc e := if #e.2 = r then e.2.image (fun ℓ : Fin (2 * r) ↦ e.1 + (ℓ : ℕ) • D i) else ∅
  inc_subset_verts _ _ := Finset.subset_univ _
  inc_eq_empty_of_notMem _ he := ite_eq_right fun hcard ↦ he (Finset.mem_product.mpr
    ⟨Finset.mem_univ _, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩⟩)

/-- The vertex set of `evenHypergraph D r i` is `Finset.univ`. -/
@[simp, grind =]
theorem evenHypergraph_verts {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m : ℕ} (D : Fin m → G) (r : ℕ) (i : Fin m) :
    (evenHypergraph D r i).verts = Finset.univ := rfl

/-- The edge-index set of `evenHypergraph D r i`. -/
theorem evenHypergraph_edges {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m : ℕ} (D : Fin m → G) (r : ℕ) (i : Fin m) :
    (evenHypergraph D r i).edges =
      Finset.univ ×ˢ (Finset.univ : Finset (Fin (2 * r))).powersetCard r := rfl

/-- Incidence map of `evenHypergraph D r i`. -/
@[simp, grind =]
theorem evenHypergraph_inc {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m : ℕ} (D : Fin m → G) (r : ℕ) (i : Fin m) (e : G × Finset (Fin (2 * r))) :
    (evenHypergraph D r i).inc e =
      if #e.2 = r then e.2.image (fun ℓ : Fin (2 * r) ↦ e.1 + (ℓ : ℕ) • D i) else ∅ := rfl

/-- When `D i ≠ 0` and `|G|` is coprime to `(2 * r - 1)!`, every hyperedge of
`evenHypergraph D r i` has cardinality `r`. -/
theorem card_evenHypergraph_inc {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m : ℕ} (D : Fin m → G) (r : ℕ) (i : Fin m)
    (hcop : Nat.Coprime (Fintype.card G) (2 * r - 1).factorial) (hDi : D i ≠ 0)
    {e : G × Finset (Fin (2 * r))} (he : e ∈ (evenHypergraph D r i).edges) :
    #((evenHypergraph D r i).inc e) = r := by
  rw [evenHypergraph_edges] at he
  have hec : #e.2 = r := (Finset.mem_powersetCard.mp (Finset.mem_product.mp he).2).2
  rw [evenHypergraph_inc, ite_eq_left hec]
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [Finset.card_eq_zero.mp hec]
  · have hinj : Function.Injective (fun ℓ : Fin (2 * r) ↦ e.1 + (ℓ : ℕ) • D i) :=
      inj_arithProg_of_coprime (by omega) hcop hDi e.1
    rw [Finset.card_image_of_injective _ hinj, hec]

/-- Exact row `ℓ¹` norm formula for `evenMatrix D r s i` when `D i ≠ 0` and `|G|` is coprime to
`(2 * r - 1)!`. -/
theorem rowL1Norm_evenMatrix_eq {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m : ℕ} (D : Fin m → G) (i : Fin m) {r s : ℕ}
    (hcop : Nat.Coprime (Fintype.card G) (2 * r - 1).factorial) (hDi : D i ≠ 0)
    (S : (Finset.univ : Finset G).powersetCard s) :
    Matrix.rowL1Norm (evenMatrix D r s i) S =
      ∑ x : G, if #(S.1 ∩ evenProg D i r x) = r then (1 : ℝ) else 0 := by
  rw [Matrix.rowL1Norm_def]
  have hnonneg : ∀ T : (Finset.univ : Finset G).powersetCard s,
      ‖evenMatrix D r s i S T‖ = evenMatrix D r s i S T := fun T ↦ by
    rw [Real.norm_of_nonneg, evenMatrix_apply, ite_eq_left hDi]
    rw [evenMatrix_apply, ite_eq_left hDi]
    exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
  simp_rw [hnonneg, evenMatrix_apply, ite_eq_left hDi]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hPx_card : #(evenProg D i r x) = 2 * r := card_evenProg_eq x hcop hDi
  by_cases hSP : #(S.1 ∩ evenProg D i r x) = r
  · rw [ite_eq_left hSP]
    have hSc : #S.1 = s := (Finset.mem_powersetCard.mp S.2).2
    let T₀ : (Finset.univ : Finset G).powersetCard s :=
      ⟨symmDiff S.1 (evenProg D i r x), Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        card_symmDiff_eq_of_card_inter hSc hPx_card hSP⟩⟩
    have huniq : ∀ T : (Finset.univ : Finset G).powersetCard s,
        (#(S.1 ∩ evenProg D i r x) = r ∧ symmDiff S.1 T.1 = evenProg D i r x) ↔ T = T₀ := fun T ↦
      by rw [and_iff_right hSP, symmDiff_eq_iff_eq_symmDiff]
         exact ⟨fun hT ↦ Subtype.ext hT, fun hT ↦ congrArg Subtype.val hT⟩
    simp_rw [huniq]
    simp
  · rw [ite_eq_right hSP]
    exact Finset.sum_eq_zero fun T _ ↦ ite_eq_right fun h ↦ hSP h.1

/-- Unconditional upper bound `rowL1Norm (evenMatrix D r s i) S ≤ |G|`. -/
theorem rowL1Norm_evenMatrix_le_card {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m : ℕ} (D : Fin m → G) (r s : ℕ) (i : Fin m)
    (S : (Finset.univ : Finset G).powersetCard s) :
    Matrix.rowL1Norm (evenMatrix D r s i) S ≤ (Fintype.card G : ℝ) := by
  by_cases hDi : D i ≠ 0
  · rw [Matrix.rowL1Norm_def]
    have hnonneg : ∀ T : (Finset.univ : Finset G).powersetCard s,
        ‖evenMatrix D r s i S T‖ = evenMatrix D r s i S T := fun T ↦ by
      rw [Real.norm_of_nonneg, evenMatrix_apply, ite_eq_left hDi]
      rw [evenMatrix_apply, ite_eq_left hDi]
      exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
    simp_rw [hnonneg, evenMatrix_apply, ite_eq_left hDi]
    rw [Finset.sum_comm]
    calc
      (∑ x : G, ∑ T : (Finset.univ : Finset G).powersetCard s,
          if #(S.1 ∩ evenProg D i r x) = r ∧ symmDiff S.1 T.1 = evenProg D i r x
          then (1 : ℝ) else 0)
        ≤ ∑ _x : G, (1 : ℝ) := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          let p : ((Finset.univ : Finset G).powersetCard s) → Prop :=
            fun T ↦ #(S.1 ∩ evenProg D i r x) = r ∧ symmDiff S.1 T.1 = evenProg D i r x
          have hcard : #((Finset.univ : Finset ((Finset.univ : Finset G).powersetCard s)).filter
              p) ≤ 1 := by
            refine Finset.card_le_one.mpr fun T₁ hT₁ T₂ hT₂ ↦ ?_
            have hp1 := (symmDiff_eq_iff_eq_symmDiff _ _ _).mp (Finset.mem_filter.mp hT₁).2.2
            have hp2 := (symmDiff_eq_iff_eq_symmDiff _ _ _).mp (Finset.mem_filter.mp hT₂).2.2
            exact Subtype.ext (hp1.trans hp2.symm)
          have hsum_eq :
              (∑ T : (Finset.univ : Finset G).powersetCard s, if p T then (1 : ℝ) else 0) =
                (#((Finset.univ : Finset ((Finset.univ : Finset G).powersetCard s)).filter p) :
                  ℝ) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          rw [hsum_eq]
          exact_mod_cast hcard
      _ = (Fintype.card G : ℝ) := by simp
  · have hzero : evenMatrix D r s i = 0 := by ext; simp [evenMatrix_apply, hDi]
    rw [hzero, Matrix.rowL1Norm_zero]
    exact Nat.cast_nonneg _

private lemma rowL1Norm_evenMatrix_le_hypergraphPoly
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m : ℕ} (D : Fin m → G) (i : Fin m) {r s : ℕ}
    (hcop : Nat.Coprime (Fintype.card G) (2 * r - 1).factorial) (hDi : D i ≠ 0)
    (S : (Finset.univ : Finset G).powersetCard s) :
    Matrix.rowL1Norm (evenMatrix D r s i) S ≤
      ProbabilityTheory.hypergraphPoly (evenHypergraph D r i) (fun _ ↦ 1)
        (fun v ↦ if v ∈ S.1 then 1 else 0) := by
  rw [rowL1Norm_evenMatrix_eq D i hcop hDi S, ProbabilityTheory.hypergraphPoly_def,
    evenHypergraph_edges, Finset.sum_product]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  by_cases hSP : #(S.1 ∩ evenProg D i r x) = r
  · rw [ite_eq_left hSP]
    let f : Fin (2 * r) → G := fun ℓ ↦ x + (ℓ : ℕ) • D i
    let I₀ : Finset (Fin (2 * r)) := Finset.univ.filter (fun ℓ ↦ f ℓ ∈ S.1)
    have hI₀_img : I₀.image f = S.1 ∩ evenProg D i r x := by
      ext y
      simp only [I₀, f, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_inter, mem_evenProg_iff]
      constructor
      · rintro ⟨ℓ, hℓ, hxy⟩; exact ⟨hxy ▸ hℓ, ℓ, hxy⟩
      · rintro ⟨hy, ℓ, hxy⟩; exact ⟨ℓ, hxy.symm ▸ hy, hxy⟩
    have hI₀_card : #I₀ = r := by
      rcases Nat.eq_zero_or_pos r with rfl | hr
      · exact Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun ℓ _ ↦ ℓ.elim0)
      · rw [← Finset.card_image_of_injective I₀ (inj_arithProg_of_coprime (by omega) hcop hDi x),
          hI₀_img, hSP]
    have hI₀_mem : I₀ ∈ (Finset.univ : Finset (Fin (2 * r))).powersetCard r :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hI₀_card⟩
    have hinc_sub : (evenHypergraph D r i).inc (x, I₀) ⊆ S.1 := by
      rw [evenHypergraph_inc, ite_eq_left hI₀_card]
      exact hI₀_img ▸ Finset.inter_subset_left
    have hterm_one :
        (1 : ℝ) * ∏ v ∈ (evenHypergraph D r i).inc (x, I₀),
          (if v ∈ S.1 then (1 : ℝ) else 0) = 1 := by
      rw [one_mul]; exact Finset.prod_eq_one fun v hv ↦ ite_eq_left (hinc_sub hv)
    calc
      (1 : ℝ) = (1 : ℝ) * ∏ v ∈ (evenHypergraph D r i).inc (x, I₀),
          (if v ∈ S.1 then (1 : ℝ) else 0) := hterm_one.symm
      _ ≤ ∑ I ∈ (Finset.univ : Finset (Fin (2 * r))).powersetCard r,
            (1 : ℝ) * ∏ v ∈ (evenHypergraph D r i).inc (x, I),
              (if v ∈ S.1 then (1 : ℝ) else 0) :=
          Finset.single_le_sum (f := fun I ↦ (1 : ℝ) *
              ∏ v ∈ (evenHypergraph D r i).inc (x, I), if v ∈ S.1 then (1 : ℝ) else 0)
            (fun _ _ ↦ mul_nonneg zero_le_one
              (Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> norm_num))
            hI₀_mem
  · rw [ite_eq_right hSP]
    exact Finset.sum_nonneg fun _ _ ↦
      mul_nonneg zero_le_one (Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> norm_num)

private lemma maxPolyExp_evenHypergraph_bounds
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m : ℕ} (D : Fin m → G) (i : Fin m) {r s : ℕ} (hr : 1 ≤ r)
    (hcop : Nat.Coprime (Fintype.card G) (2 * r - 1).factorial) (hDi : D i ≠ 0)
    (hN8 : 8 ≤ Fintype.card G) (hs9 : 9 ≤ s) (h3s : 3 * s ≤ Fintype.card G)
    (hs_le : (s : ℝ) ≤ (Fintype.card G : ℝ) ^ (1 - 2 / ((2 * r : ℕ) : ℝ))) :
    let p : Set.Icc (0 : ℝ) 1 := ⟨2 * (s : ℝ) / (Fintype.card G : ℝ), by positivity, by
      rw [div_le_one (by exact_mod_cast (by omega : 0 < Fintype.card G))]
      exact_mod_cast (by omega : 2 * s ≤ Fintype.card G)⟩
    0 < ProbabilityTheory.maxPolyExp (evenHypergraph D r i) (fun _ ↦ 1) p ∧
      ProbabilityTheory.maxPolyExp (evenHypergraph D r i) (fun _ ↦ 1) p ≤
        (2 : ℝ) ^ r * ((2 * r : ℕ) : ℝ) * (Nat.choose (2 * r) r : ℝ) := by
  intro p
  let N : ℕ := Fintype.card G
  let H := evenHypergraph D r i
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hp_pos : 0 < (p : ℝ) := by change 0 < 2 * (s : ℝ) / (N : ℝ); positivity
  have hp_le1 : (p : ℝ) ≤ 1 := p.2.2
  have hcards : #H.edges = N * Nat.choose (2 * r) r := by
    rw [evenHypergraph_edges, Finset.card_product, Finset.card_univ, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin]
  have hexp0 :
      ProbabilityTheory.hypergraphPolyPartialExp H (fun _ ↦ 1) p ∅ =
        (N : ℝ) * (Nat.choose (2 * r) r : ℝ) * (p : ℝ) ^ r := by
    rw [ProbabilityTheory.hypergraphPolyPartialExp_def,
      Finset.filter_true_of_mem (fun _ _ ↦ Finset.empty_subset _)]
    have hterm : ∀ e ∈ H.edges, (1 : ℝ) * (p : ℝ) ^ #(H.inc e \ ∅) = (p : ℝ) ^ r :=
      fun e he ↦ by rw [Finset.sdiff_empty, one_mul, card_evenHypergraph_inc D r i hcop hDi he]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hcards]
    push_cast; ring
  have hpos : 0 < ProbabilityTheory.maxPolyExp H (fun _ ↦ 1) p := by
    have hch_pos : 0 < Nat.choose (2 * r) r := Nat.choose_pos (by omega)
    have h0_pos : 0 < ProbabilityTheory.hypergraphPolyPartialExp H (fun _ ↦ 1) p ∅ := by
      rw [hexp0]; positivity
    exact h0_pos.trans_le
      (ProbabilityTheory.hypergraphPolyPartialExp_le_maxPolyExp p ∅ (fun _ _ ↦ zero_le_one))
  have hbound : ProbabilityTheory.maxPolyExp H (fun _ ↦ 1) p ≤
      (2 : ℝ) ^ r * ((2 * r : ℕ) : ℝ) * (Nat.choose (2 * r) r : ℝ) := by
    rw [ProbabilityTheory.maxPolyExp_def]
    refine Finset.sup'_le _ _ fun j _ ↦ ?_
    rw [ProbabilityTheory.maxPartialExp_def]
    split_ifs with hne
    · refine Finset.sup'_le _ _ fun A _ ↦ ?_
      rcases A.eq_empty_or_nonempty with rfl | hAne
      · rw [hexp0]
        have hsN_rpow : ((s : ℝ) / (N : ℝ)) ^ r ≤ (N : ℝ)⁻¹ := by
          have hk_r : ((2 * r : ℕ) : ℝ) = 2 * (r : ℝ) := by push_cast; ring
          have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
          have h1 : (N : ℝ) ^ (1 - 2 / ((2 * r : ℕ) : ℝ)) / (N : ℝ) =
              (N : ℝ) ^ (-(2 / ((2 * r : ℕ) : ℝ))) := by
            conv_lhs => rhs; rw [← Real.rpow_one (N : ℝ)]
            rw [← Real.rpow_sub hN_pos]
            congr 1; ring
          have hdiv_le : (s : ℝ) / (N : ℝ) ≤ (N : ℝ) ^ (-(2 / ((2 * r : ℕ) : ℝ))) :=
            h1 ▸ div_le_div_of_nonneg_right hs_le hN_pos.le
          have hpow := pow_le_pow_left₀ (by positivity) hdiv_le r
          rw [← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hN_pos.le, hk_r] at hpow
          have hexp : -(2 / (2 * (r : ℝ))) * (r : ℝ) = -1 := by field_simp [hr_ne]
          rwa [hexp, Real.rpow_neg_one] at hpow
        have hp_eq : (p : ℝ) ^ r = (2 : ℝ) ^ r * ((s : ℝ) / (N : ℝ)) ^ r := by
          change (2 * (s : ℝ) / (N : ℝ)) ^ r = _; rw [mul_div_assoc, mul_pow]
        have hch_nn : (0 : ℝ) ≤ (Nat.choose (2 * r) r : ℝ) := Nat.cast_nonneg _
        have h2r_ge1 : (1 : ℝ) ≤ ((2 * r : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * r)
        calc
          (N : ℝ) * (Nat.choose (2 * r) r : ℝ) * (p : ℝ) ^ r
            = (2 : ℝ) ^ r * (Nat.choose (2 * r) r : ℝ) * ((N : ℝ) * ((s : ℝ) / (N : ℝ)) ^ r) := by
                rw [hp_eq]; ring
          _ ≤ (2 : ℝ) ^ r * (Nat.choose (2 * r) r : ℝ) * ((N : ℝ) * (N : ℝ)⁻¹) := by gcongr
          _ = (2 : ℝ) ^ r * (Nat.choose (2 * r) r : ℝ) * 1 := by
                rw [mul_inv_cancel₀ hN_pos.ne']
          _ ≤ (2 : ℝ) ^ r * (Nat.choose (2 * r) r : ℝ) * ((2 * r : ℕ) : ℝ) := by gcongr
          _ = (2 : ℝ) ^ r * ((2 * r : ℕ) : ℝ) * (Nat.choose (2 * r) r : ℝ) := by ring
      · obtain ⟨v, hvA⟩ := hAne
        let Xv : Finset G :=
          (Finset.univ : Finset (Fin (2 * r))).image (fun ℓ : Fin (2 * r) ↦ v - (ℓ : ℕ) • D i)
        have hsub : H.edges.filter (fun e ↦ A ⊆ H.inc e) ⊆
            Xv ×ˢ (Finset.univ : Finset (Fin (2 * r))).powersetCard r := by
          intro e he
          rcases Finset.mem_filter.mp he with ⟨heE, hAe⟩
          rw [evenHypergraph_edges] at heE
          have heI := (Finset.mem_product.mp heE).2
          have hec : #e.2 = r := (Finset.mem_powersetCard.mp heI).2
          have hv_inc := hAe hvA
          rw [evenHypergraph_inc, ite_eq_left hec] at hv_inc
          rcases Finset.mem_image.mp hv_inc with ⟨ℓ, _, hℓ⟩
          exact Finset.mem_product.mpr
            ⟨Finset.mem_image.mpr ⟨ℓ, Finset.mem_univ ℓ, (eq_sub_of_add_eq hℓ).symm⟩, heI⟩
        have hXv_card : #Xv ≤ 2 * r :=
          Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_fin])
        have hfilt_card : #(H.edges.filter (fun e ↦ A ⊆ H.inc e)) ≤
            (2 * r) * Nat.choose (2 * r) r := by
          calc
            #(H.edges.filter (fun e ↦ A ⊆ H.inc e))
              ≤ #(Xv ×ˢ (Finset.univ : Finset (Fin (2 * r))).powersetCard r) :=
                Finset.card_le_card hsub
            _ = #Xv * Nat.choose (2 * r) r := by
                rw [Finset.card_product, Finset.card_powersetCard, Finset.card_univ,
                  Fintype.card_fin]
            _ ≤ (2 * r) * Nat.choose (2 * r) r := Nat.mul_le_mul_right _ hXv_card
        have h2r_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
        calc
          ProbabilityTheory.hypergraphPolyPartialExp H (fun _ ↦ 1) p A
            ≤ ∑ _e ∈ H.edges.filter (fun e ↦ A ⊆ H.inc e), (1 : ℝ) := by
              rw [ProbabilityTheory.hypergraphPolyPartialExp_def]
              refine Finset.sum_le_sum fun e _ ↦ ?_
              rw [one_mul]; exact pow_le_one₀ hp_pos.le hp_le1
          _ = (#(H.edges.filter (fun e ↦ A ⊆ H.inc e)) : ℝ) := by simp
          _ ≤ 1 * (((2 * r : ℕ) : ℝ) * (Nat.choose (2 * r) r : ℝ)) := by
              rw [one_mul]; exact_mod_cast hfilt_card
          _ ≤ (2 : ℝ) ^ r * (((2 * r : ℕ) : ℝ) * (Nat.choose (2 * r) r : ℝ)) :=
              mul_le_mul_of_nonneg_right h2r_ge1 (by positivity)
          _ = (2 : ℝ) ^ r * ((2 * r : ℕ) : ℝ) * (Nat.choose (2 * r) r : ℝ) := by ring
    · positivity
  exact ⟨hpos, hbound⟩

/-- Hypergraph upper-tail bound on row `ℓ¹` sums of `evenMatrix D r s i`: the fraction of
`s`-subsets `S` whose row `ℓ¹` weight exceeds `C_even(r) * (log |G|) ^ r` is at most
`C'_tail(r) / |G| ^ 4`. -/
theorem evenHypergraph_prune_tail (r : ℕ) (hr : 1 ≤ r) :
    ∃ C_even C'_tail : ℝ, 0 < C_even ∧ 0 < C'_tail ∧
      ∀ {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
        {m : ℕ} (D : Fin m → G) (i : Fin m),
        Nat.Coprime (Fintype.card G) (2 * r - 1).factorial →
        ∀ {s : ℕ}, 8 ≤ Fintype.card G → 9 ≤ s → 3 * s ≤ Fintype.card G →
        (s : ℝ) ≤ (Fintype.card G : ℝ) ^ (1 - 2 / ((2 * r : ℕ) : ℝ)) →
        ((Nat.choose (Fintype.card G) s : ℝ)⁻¹ *
          ((Finset.univ : Finset ((Finset.univ : Finset G).powersetCard s)).filter
            (fun S ↦ C_even * (Real.log (Fintype.card G : ℝ)) ^ r ≤
              Matrix.rowL1Norm (evenMatrix D r s i) S)).card : ℝ) ≤
          C'_tail / (Fintype.card G : ℝ) ^ 4 := by
  obtain ⟨C, C', hC, hC', htail⟩ := ProbabilityTheory.uniformSubset_hypergraphPoly_tail_of_pos r
  let Mr : ℝ := (2 : ℝ) ^ r * ((2 * r : ℕ) : ℝ) * (Nat.choose (2 * r) r : ℝ)
  have hch_pos : 0 < Nat.choose (2 * r) r := Nat.choose_pos (by omega)
  have hMr_pos : 0 < Mr := by dsimp only [Mr]; positivity
  refine ⟨C * Mr, C', mul_pos hC hMr_pos, hC', ?_⟩
  intro G _ _ _ m D i hcop s hN8 hs9 h3s hs_le
  let N : ℕ := Fintype.card G
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  by_cases hDi : D i ≠ 0
  · let p : Set.Icc (0 : ℝ) 1 := ⟨2 * (s : ℝ) / (N : ℝ), by positivity, by
      rw [div_le_one hN_pos]; exact_mod_cast (by omega : 2 * s ≤ N)⟩
    have hp_low : 16 / (N : ℝ) < (p : ℝ) :=
      div_lt_div_of_pos_right (by exact_mod_cast (by omega : 16 < 2 * s)) hN_pos
    have hp_high : (p : ℝ) < 1 := by
      change 2 * (s : ℝ) / (N : ℝ) < 1
      rw [div_lt_one hN_pos]; exact_mod_cast (by omega : 2 * s < N)
    have ht : (s : ℝ) ≤ (p : ℝ) * (N : ℝ) / 2 := by
      change (s : ℝ) ≤ (2 * (s : ℝ) / (N : ℝ)) * (N : ℝ) / 2
      field_simp [hN_pos.ne']; rfl
    have hpoly_bounds := maxPolyExp_evenHypergraph_bounds D i hr hcop hDi hN8 hs9 h3s hs_le
    have htail_H := htail (evenHypergraph D r i) (fun _ ↦ 1) (fun _ _ ↦ zero_le_one)
      (fun e he ↦ (card_evenHypergraph_inc D r i hcop hDi he).le)
      (evenHypergraph_verts D r i) (by omega) p hp_low hp_high hpoly_bounds.1 ht
    have hcard_le :
        ((Finset.univ : Finset ((Finset.univ : Finset G).powersetCard s)).filter
            (fun S ↦ C * Mr * (Real.log (N : ℝ)) ^ r ≤
              Matrix.rowL1Norm (evenMatrix D r s i) S)).card ≤
          ((Finset.univ.powersetCard s).filter fun S ↦
            C * (Real.log (N : ℝ)) ^ r *
              ProbabilityTheory.maxPolyExp (evenHypergraph D r i) (fun _ ↦ 1) p ≤
              ProbabilityTheory.hypergraphPoly (evenHypergraph D r i) (fun _ ↦ 1)
                (fun v ↦ if v ∈ S then 1 else 0)).card := by
      refine Finset.card_le_card_of_injOn Subtype.val ?_ fun S₁ _ S₂ _ h ↦ Subtype.ext h
      intro S hS
      refine Finset.mem_filter.mpr ⟨S.2, ?_⟩
      have h1 : C * (Real.log (N : ℝ)) ^ r *
          ProbabilityTheory.maxPolyExp (evenHypergraph D r i) (fun _ ↦ 1) p ≤
          C * Mr * (Real.log (N : ℝ)) ^ r := by
        rw [show C * Mr * (Real.log (N : ℝ)) ^ r = C * (Real.log (N : ℝ)) ^ r * Mr by ring]
        exact mul_le_mul_of_nonneg_left hpoly_bounds.2 (by positivity)
      exact h1.trans
        ((Finset.mem_filter.mp hS).2.trans (rowL1Norm_evenMatrix_le_hypergraphPoly D i hcop hDi S))
    calc
      ((Nat.choose N s : ℝ)⁻¹ *
          ((Finset.univ : Finset ((Finset.univ : Finset G).powersetCard s)).filter
            (fun S ↦ C * Mr * (Real.log (N : ℝ)) ^ r ≤
              Matrix.rowL1Norm (evenMatrix D r s i) S)).card : ℝ)
        ≤ (Nat.choose N s : ℝ)⁻¹ *
            (((Finset.univ.powersetCard s).filter fun S ↦
              C * (Real.log (N : ℝ)) ^ r *
                ProbabilityTheory.maxPolyExp (evenHypergraph D r i) (fun _ ↦ 1) p ≤
                ProbabilityTheory.hypergraphPoly (evenHypergraph D r i) (fun _ ↦ 1)
                  (fun v ↦ if v ∈ S then 1 else 0)).card : ℝ) := by gcongr
      _ ≤ C' / (N : ℝ) ^ 4 := htail_H
  · have hfilt_empty :
        ((Finset.univ : Finset ((Finset.univ : Finset G).powersetCard s)).filter
          (fun S ↦ C * Mr * (Real.log (N : ℝ)) ^ r ≤
            Matrix.rowL1Norm (evenMatrix D r s i) S)) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro S hS
      have hzero : evenMatrix D r s i = 0 := by ext; simp [evenMatrix_apply, hDi]
      have hle := (Finset.mem_filter.mp hS).2
      rw [hzero, Matrix.rowL1Norm_zero] at hle
      have hthr_pos : 0 < C * Mr * (Real.log (N : ℝ)) ^ r := by positivity
      linarith
    rw [hfilt_empty, Finset.card_empty, Nat.cast_zero, mul_zero]
    positivity

/-- The pruned matrix `prunedEvenMatrix D r s B i`, obtained from `evenMatrix D r s i` by zeroing
every row and column whose `ℓ¹` weight in `evenMatrix D r s i` is at least `B`. -/
noncomputable def prunedEvenMatrix {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m : ℕ} (D : Fin m → G) (r s : ℕ) (B : ℝ) (i : Fin m) :
    Matrix ((Finset.univ : Finset G).powersetCard s)
      ((Finset.univ : Finset G).powersetCard s) ℝ :=
  Matrix.of fun S T ↦
    if Matrix.rowL1Norm (evenMatrix D r s i) S < B ∧
        Matrix.rowL1Norm (evenMatrix D r s i) T < B
    then evenMatrix D r s i S T else 0

/-- Definitional unfolding of `prunedEvenMatrix`. -/
theorem prunedEvenMatrix_def {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m : ℕ} (D : Fin m → G) (r s : ℕ) (B : ℝ) (i : Fin m) :
    prunedEvenMatrix D r s B i = Matrix.of fun S T ↦
      if Matrix.rowL1Norm (evenMatrix D r s i) S < B ∧
          Matrix.rowL1Norm (evenMatrix D r s i) T < B
      then evenMatrix D r s i S T else 0 := rfl

/-- Entrywise evaluation of `prunedEvenMatrix`. -/
@[simp, grind =]
theorem prunedEvenMatrix_apply {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m : ℕ} (D : Fin m → G) (r s : ℕ) (B : ℝ) (i : Fin m)
    (S T : (Finset.univ : Finset G).powersetCard s) :
    prunedEvenMatrix D r s B i S T =
      if Matrix.rowL1Norm (evenMatrix D r s i) S < B ∧
          Matrix.rowL1Norm (evenMatrix D r s i) T < B
      then evenMatrix D r s i S T else 0 := rfl

/-- Every `prunedEvenMatrix D r s B i` is symmetric. -/
theorem prunedEvenMatrix_isSymm {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m : ℕ} (D : Fin m → G) (r s : ℕ) (B : ℝ) (i : Fin m) :
    (prunedEvenMatrix D r s B i).IsSymm := by
  ext S T
  rw [Matrix.transpose_apply, prunedEvenMatrix_apply, prunedEvenMatrix_apply]
  have hsymm : evenMatrix D r s i T S = evenMatrix D r s i S T :=
    congr_fun (congr_fun (evenMatrix_isSymm D r s i) S) T
  by_cases hS : Matrix.rowL1Norm (evenMatrix D r s i) S < B <;>
    by_cases hT : Matrix.rowL1Norm (evenMatrix D r s i) T < B
  · rw [ite_eq_left ⟨hT, hS⟩, ite_eq_left ⟨hS, hT⟩, hsymm]
  · rw [ite_eq_right fun h ↦ hT h.1, ite_eq_right fun h ↦ hT h.2]
  · rw [ite_eq_right fun h ↦ hS h.2, ite_eq_right fun h ↦ hS h.1]
  · rw [ite_eq_right fun h ↦ hT h.1, ite_eq_right fun h ↦ hS h.1]

/-- Spectral operator-norm bound `‖prunedEvenMatrix D r s B i‖ ≤ B` for `0 ≤ B`. -/
theorem l2OpNorm_prunedEvenMatrix_le {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m : ℕ} (D : Fin m → G) (r s : ℕ) {B : ℝ} (hB : 0 ≤ B) (i : Fin m) :
    ‖prunedEvenMatrix D r s B i‖ ≤ B := by
  refine (Matrix.l2_opNorm_le_maxRowL1_of_isSymm (prunedEvenMatrix_isSymm D r s B i)).trans ?_
  rw [Matrix.maxRowL1Norm_le_iff]
  refine ⟨hB, fun S ↦ ?_⟩
  rw [Matrix.rowL1Norm_def]
  by_cases hS : Matrix.rowL1Norm (evenMatrix D r s i) S < B
  · calc
      ∑ T : (Finset.univ : Finset G).powersetCard s, ‖prunedEvenMatrix D r s B i S T‖
        ≤ ∑ T : (Finset.univ : Finset G).powersetCard s, ‖evenMatrix D r s i S T‖ := by
          refine Finset.sum_le_sum fun T _ ↦ ?_
          rw [prunedEvenMatrix_apply]
          split_ifs
          · exact le_rfl
          · simp
      _ = Matrix.rowL1Norm (evenMatrix D r s i) S := (Matrix.rowL1Norm_def _ _).symm
      _ ≤ B := hS.le
  · have hzero : ∀ T : (Finset.univ : Finset G).powersetCard s,
        ‖prunedEvenMatrix D r s B i S T‖ = 0 := fun T ↦ by
      rw [prunedEvenMatrix_apply, ite_eq_right fun h ↦ hS h.1, norm_zero]
    simp_rw [hzero, Finset.sum_const_zero]
    exact hB

/-- Mixed `ℓ∞ → ℓ¹` pruning error bound: removing rows and columns of `ℓ¹` weight `≥ B` changes
`evenMatrix D r s i` by at most `(2 * C'_tail / |G| ^ 3) * choose |G| s` in `inftyToOneNorm`. -/
theorem inftyToOneNorm_sub_prunedEvenMatrix_le
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m : ℕ} (D : Fin m → G) (r s : ℕ) (B C'_tail : ℝ) (i : Fin m)
    (htail : ((Nat.choose (Fintype.card G) s : ℝ)⁻¹ *
      ((Finset.univ : Finset ((Finset.univ : Finset G).powersetCard s)).filter
        (fun S ↦ B ≤ Matrix.rowL1Norm (evenMatrix D r s i) S)).card : ℝ) ≤
      C'_tail / (Fintype.card G : ℝ) ^ 4) :
    Matrix.inftyToOneNorm (evenMatrix D r s i - prunedEvenMatrix D r s B i) ≤
      2 * C'_tail / (Fintype.card G : ℝ) ^ 3 * (Nat.choose (Fintype.card G) s : ℝ) := by
  let U := (Finset.univ : Finset G).powersetCard s
  let heavy : Finset U :=
    (Finset.univ : Finset U).filter (fun S ↦ B ≤ Matrix.rowL1Norm (evenMatrix D r s i) S)
  have hN_pos : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos (α := G)
  have hentry : ∀ S T : U,
      ‖(evenMatrix D r s i - prunedEvenMatrix D r s B i) S T‖ ≤
        (if B ≤ Matrix.rowL1Norm (evenMatrix D r s i) S then
            ‖evenMatrix D r s i S T‖ else 0) +
          (if B ≤ Matrix.rowL1Norm (evenMatrix D r s i) T then
            ‖evenMatrix D r s i S T‖ else 0) := by
    intro S T
    rw [Matrix.sub_apply, prunedEvenMatrix_apply]
    by_cases hST : Matrix.rowL1Norm (evenMatrix D r s i) S < B ∧
        Matrix.rowL1Norm (evenMatrix D r s i) T < B
    · rw [ite_eq_left hST, sub_self, norm_zero]; positivity
    · rw [ite_eq_right hST, sub_zero]
      rw [not_and_or, not_lt, not_lt] at hST
      rcases hST with hS | hT
      · rw [ite_eq_left hS]; exact le_add_of_nonneg_right (by split_ifs <;> positivity)
      · rw [ite_eq_left hT]; exact le_add_of_nonneg_left (by split_ifs <;> positivity)
  have hsymm : ∀ T : U,
      Matrix.colL1Norm (evenMatrix D r s i) T = Matrix.rowL1Norm (evenMatrix D r s i) T := fun T ↦
    by rw [Matrix.colL1Norm_eq_rowL1Norm_transpose, (evenMatrix_isSymm D r s i).eq]
  have hrow_sum :
      (∑ S : U, ∑ T : U,
          if B ≤ Matrix.rowL1Norm (evenMatrix D r s i) S then ‖evenMatrix D r s i S T‖ else 0) =
        ∑ S : U, if B ≤ Matrix.rowL1Norm (evenMatrix D r s i) S then
          Matrix.rowL1Norm (evenMatrix D r s i) S else 0 := by
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    by_cases hS : B ≤ Matrix.rowL1Norm (evenMatrix D r s i) S
    · simp_rw [ite_eq_left hS]; exact (Matrix.rowL1Norm_def _ S).symm
    · simp [hS]
  have hcol_sum :
      (∑ S : U, ∑ T : U,
          if B ≤ Matrix.rowL1Norm (evenMatrix D r s i) T then ‖evenMatrix D r s i S T‖ else 0) =
        ∑ T : U, if B ≤ Matrix.rowL1Norm (evenMatrix D r s i) T then
          Matrix.colL1Norm (evenMatrix D r s i) T else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    by_cases hT : B ≤ Matrix.rowL1Norm (evenMatrix D r s i) T
    · simp_rw [ite_eq_left hT]; exact (Matrix.colL1Norm_def _ T).symm
    · simp [hT]
  have hsum_bound :
      Matrix.inftyToOneNorm (evenMatrix D r s i - prunedEvenMatrix D r s B i) ≤
        2 * (Fintype.card G : ℝ) * (#heavy : ℝ) := by
    calc
      Matrix.inftyToOneNorm (evenMatrix D r s i - prunedEvenMatrix D r s B i)
        ≤ ∑ S : U, Matrix.rowL1Norm (evenMatrix D r s i - prunedEvenMatrix D r s B i) S :=
          Matrix.inftyToOneNorm_le_sum_rowL1Norm _
      _ = ∑ S : U, ∑ T : U, ‖(evenMatrix D r s i - prunedEvenMatrix D r s B i) S T‖ :=
          Finset.sum_congr rfl fun S _ ↦ Matrix.rowL1Norm_def _ S
      _ ≤ ∑ S : U, ∑ T : U,
            ((if B ≤ Matrix.rowL1Norm (evenMatrix D r s i) S then
                ‖evenMatrix D r s i S T‖ else 0) +
              (if B ≤ Matrix.rowL1Norm (evenMatrix D r s i) T then
                ‖evenMatrix D r s i S T‖ else 0)) :=
          Finset.sum_le_sum fun S _ ↦ Finset.sum_le_sum fun T _ ↦ hentry S T
      _ = (∑ S : U, if B ≤ Matrix.rowL1Norm (evenMatrix D r s i) S then
              Matrix.rowL1Norm (evenMatrix D r s i) S else 0) +
            (∑ T : U, if B ≤ Matrix.rowL1Norm (evenMatrix D r s i) T then
              Matrix.colL1Norm (evenMatrix D r s i) T else 0) := by
          simp_rw [Finset.sum_add_distrib, hrow_sum, hcol_sum]
      _ = 2 * ∑ S : U, if B ≤ Matrix.rowL1Norm (evenMatrix D r s i) S then
              Matrix.rowL1Norm (evenMatrix D r s i) S else 0 := by
          simp_rw [hsymm]; ring
      _ ≤ 2 * ∑ S : U, if B ≤ Matrix.rowL1Norm (evenMatrix D r s i) S then
              (Fintype.card G : ℝ) else 0 := by
          gcongr with S
          split_ifs
          · exact rowL1Norm_evenMatrix_le_card D r s i S
          · exact le_rfl
      _ = 2 * (Fintype.card G : ℝ) * (#heavy : ℝ) := by
          have hcard_eq : (∑ S : U, if B ≤ Matrix.rowL1Norm (evenMatrix D r s i) S then
              (Fintype.card G : ℝ) else 0) = (Fintype.card G : ℝ) * (#heavy : ℝ) := by
            rw [← Finset.sum_filter]
            change ∑ _S ∈ heavy, (Fintype.card G : ℝ) = _
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
          rw [hcard_eq, mul_assoc]
  by_cases hsN : s ≤ Fintype.card G
  · have hch_pos : (0 : ℝ) < (Nat.choose (Fintype.card G) s : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos hsN)
    have hheavy_le : (#heavy : ℝ) ≤
        (Nat.choose (Fintype.card G) s : ℝ) * (C'_tail / (Fintype.card G : ℝ) ^ 4) := by
      have h1 := mul_le_mul_of_nonneg_left htail hch_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hch_pos.ne', one_mul] at h1
    calc
      Matrix.inftyToOneNorm (evenMatrix D r s i - prunedEvenMatrix D r s B i)
        ≤ 2 * (Fintype.card G : ℝ) * (#heavy : ℝ) := hsum_bound
      _ ≤ 2 * (Fintype.card G : ℝ) *
            ((Nat.choose (Fintype.card G) s : ℝ) * (C'_tail / (Fintype.card G : ℝ) ^ 4)) := by
          gcongr
      _ = 2 * C'_tail / (Fintype.card G : ℝ) ^ 3 * (Nat.choose (Fintype.card G) s : ℝ) := by
          field_simp [hN_pos.ne']
  · have hch0 : Nat.choose (Fintype.card G) s = 0 :=
      Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hsN)
    have hempty : IsEmpty U := by
      rw [← Fintype.card_eq_zero_iff, Fintype.card_coe, Finset.card_powersetCard,
        Finset.card_univ, hch0]
    rw [Matrix.inftyToOneNorm_of_isEmpty_left, hch0, Nat.cast_zero, mul_zero]

/-! ### Main Even-Case Bound from `xorFormNonzero` -/

private lemma two_le_choose_of_one_le_lt {N s : ℕ} (hs1 : 1 ≤ s) (hsN : s + 1 ≤ N) :
    2 ≤ Nat.choose N s := by
  have hN1 : N = (N - 1) + 1 := by omega
  have hs1' : s = (s - 1).succ := by omega
  rw [hN1, hs1', Nat.choose_succ_succ, ← hs1']
  exact Nat.add_le_add (Nat.choose_pos (by omega : s - 1 ≤ N - 1))
    (Nat.choose_pos (by omega : s ≤ N - 1))

private lemma even_choose_ratio {N r s : ℕ} (hN_pos : (0 : ℝ) < (N : ℝ))
    (hr : 1 ≤ r) (h2rs : 2 * r ≤ s) (h2sN : 2 * s ≤ N) (h4rN : 4 * r ≤ N)
    (hs_half_rpow : 1 / 2 * (N : ℝ) ^ (1 - 2 / ((2 * r : ℕ) : ℝ)) ≤ (s : ℝ)) :
    (Nat.choose N s : ℝ) ≤
      (16 : ℝ) ^ r * (N : ℝ) * (Nat.choose (N - 2 * r) (s - r) : ℝ) := by
  have hbinom_real : (Nat.choose N s : ℝ) * (s : ℝ) ^ r ≤
      (8 : ℝ) ^ r * (N : ℝ) ^ r * (Nat.choose (N - 2 * r) (s - r) : ℝ) := by
    exact_mod_cast choose_mul_pow_le_choose_sub h2rs h2sN h4rN
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hNr_le : (N : ℝ) ^ r ≤ (2 : ℝ) ^ r * (N : ℝ) * (s : ℝ) ^ r := by
    have hk_r : ((2 * r : ℕ) : ℝ) = 2 * (r : ℝ) := by push_cast; ring
    have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
    have hpow := pow_le_pow_left₀ (by positivity) hs_half_rpow r
    rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hN_pos.le] at hpow
    have hexp : (1 - 2 / ((2 * r : ℕ) : ℝ)) * (r : ℝ) = (r : ℝ) - 1 := by
      rw [hk_r]; field_simp [hr_ne]
    rw [hexp, Real.rpow_sub hN_pos, Real.rpow_natCast, Real.rpow_one] at hpow
    have hhalf2 : (1 / 2 : ℝ) ^ r * (2 : ℝ) ^ r = 1 := by rw [← mul_pow]; norm_num
    have h1 : (N : ℝ) ^ r = (2 : ℝ) ^ r * (N : ℝ) * ((1 / 2 : ℝ) ^ r * ((N : ℝ) ^ r / (N : ℝ))) :=
      by rw [show (2 : ℝ) ^ r * (N : ℝ) * ((1 / 2 : ℝ) ^ r * ((N : ℝ) ^ r / (N : ℝ))) =
          ((1 / 2 : ℝ) ^ r * (2 : ℝ) ^ r) * ((N : ℝ) * ((N : ℝ) ^ r / (N : ℝ))) by ring, hhalf2,
          one_mul, mul_div_cancel₀ _ hN_pos.ne']
    exact h1 ▸ mul_le_mul_of_nonneg_left hpow (by positivity)
  have h16 : (16 : ℝ) ^ r = (8 : ℝ) ^ r * (2 : ℝ) ^ r := by rw [← mul_pow]; norm_num
  have hmul_sr : (Nat.choose N s : ℝ) * (s : ℝ) ^ r ≤
      ((16 : ℝ) ^ r * (N : ℝ) * (Nat.choose (N - 2 * r) (s - r) : ℝ)) * (s : ℝ) ^ r := by
    calc
      (Nat.choose N s : ℝ) * (s : ℝ) ^ r
        ≤ (8 : ℝ) ^ r * (N : ℝ) ^ r * (Nat.choose (N - 2 * r) (s - r) : ℝ) := hbinom_real
      _ ≤ (8 : ℝ) ^ r * ((2 : ℝ) ^ r * (N : ℝ) * (s : ℝ) ^ r) *
            (Nat.choose (N - 2 * r) (s - r) : ℝ) := by gcongr
      _ = ((16 : ℝ) ^ r * (N : ℝ) * (Nat.choose (N - 2 * r) (s - r) : ℝ)) * (s : ℝ) ^ r := by
          rw [h16]; ring
  exact le_of_mul_le_mul_right hmul_sr (pow_pos hs_pos r)

private lemma even_algebraic_finish {r : ℕ}
    {denom A C_even K N_r m_r s_r logN : ℝ}
    (hdenom_pos : 0 < denom) (hK_pos : 0 < K) (hN_pos : 0 < N_r) (hm_pos : 0 < m_r)
    (hs_nn : 0 ≤ s_r) (hlog_nn : 0 ≤ logN)
    (hhalf_sub : denom * K * m_r * N_r ≤
      (10 * A * C_even * Real.sqrt (s_r * logN) * (Real.sqrt m_r * logN ^ r)) * K * N_r) :
    m_r ≤ (10 * A * C_even / denom) ^ 2 * (s_r * logN ^ (2 * r + 1)) := by
  have hcancel_KN : denom * m_r ≤
      10 * A * C_even * Real.sqrt (s_r * logN) * (Real.sqrt m_r * logN ^ r) := by
    rw [show denom * K * m_r * N_r = (denom * m_r) * (K * N_r) by ring,
      show (10 * A * C_even * Real.sqrt (s_r * logN) * (Real.sqrt m_r * logN ^ r)) * K * N_r =
        (10 * A * C_even * Real.sqrt (s_r * logN) * (Real.sqrt m_r * logN ^ r)) * (K * N_r)
        by ring] at hhalf_sub
    exact le_of_mul_le_mul_right hhalf_sub (mul_pos hK_pos hN_pos)
  have hcancel_sqrt_m : denom * Real.sqrt m_r ≤
      10 * A * C_even * Real.sqrt (s_r * logN) * logN ^ r := by
    have hm_eq : m_r = Real.sqrt m_r * Real.sqrt m_r := (Real.mul_self_sqrt hm_pos.le).symm
    have hrew1 : denom * m_r = (denom * Real.sqrt m_r) * Real.sqrt m_r := by
      conv_lhs => rw [hm_eq]
      ring
    have hrew2 : 10 * A * C_even * Real.sqrt (s_r * logN) * (Real.sqrt m_r * logN ^ r) =
        (10 * A * C_even * Real.sqrt (s_r * logN) * logN ^ r) * Real.sqrt m_r := by ring
    rw [hrew1, hrew2] at hcancel_KN
    exact le_of_mul_le_mul_right hcancel_KN (Real.sqrt_pos.mpr hm_pos)
  have hsq_raw := pow_le_pow_left₀ (by positivity) hcancel_sqrt_m 2
  have hL : (denom * Real.sqrt m_r) ^ 2 = denom ^ 2 * m_r := by
    rw [mul_pow, Real.sq_sqrt hm_pos.le]
  have hR : (10 * A * C_even * Real.sqrt (s_r * logN) * logN ^ r) ^ 2 =
      (10 * A * C_even) ^ 2 * (s_r * logN ^ (2 * r + 1)) := by
    calc
      (10 * A * C_even * Real.sqrt (s_r * logN) * logN ^ r) ^ 2
        = (10 * A * C_even) ^ 2 * (Real.sqrt (s_r * logN)) ^ 2 * (logN ^ r) ^ 2 := by ring
      _ = (10 * A * C_even) ^ 2 * (s_r * logN) * logN ^ (2 * r) := by
          rw [Real.sq_sqrt (mul_nonneg hs_nn hlog_nn), ← pow_mul, mul_comm r 2]
      _ = (10 * A * C_even) ^ 2 * (s_r * logN ^ (2 * r + 1)) := by
          rw [pow_succ]; ring
  rw [hL, hR] at hsq_raw
  have hsq' : denom ^ 2 * m_r ≤ denom ^ 2 * ((10 * A * C_even / denom) ^ 2 *
      (s_r * logN ^ (2 * r + 1))) := by
    refine hsq_raw.trans_eq ?_
    rw [div_pow]
    field_simp [hdenom_pos.ne']
  exact le_of_mul_le_mul_left hsq' (sq_pos_of_pos hdenom_pos)

/-- **Even-length threshold bound from `xorFormNonzero`**: for `2 ≤ r` and `0 < c₀`, there exist
`C > 0` and `N₀ ≥ 8` such that in any finite abelian group `G` of size `N ≥ N₀` coprime to
`(2 * r - 1)!`, any `m ≥ 1` satisfying the `xorFormNonzero (2 * r)` discrepancy lower bound `c₀`
satisfies `m ≤ C * (log |G|) ^ (2 * r + 1) * |G| ^ (1 - 2 / (2 * r))`. -/
theorem even_card_bound_of_xorFormNonzero (r : ℕ) (hr : 2 ≤ r) (c₀ : ℝ) (hc₀ : 0 < c₀) :
    ∃ C > 0, ∃ N₀ : ℕ, 8 ≤ N₀ ∧
      ∀ {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G],
        N₀ ≤ Fintype.card G →
        Nat.Coprime (Fintype.card G) (2 * r - 1).factorial →
        ∀ {m : ℕ}, 1 ≤ m →
        c₀ ≤ ((Fintype.card G : ℝ) ^ m * (2 : ℝ) ^ m)⁻¹ *
          ∑ D : Fin m → G, ∑ σ : Fin m → Bool,
            (Finset.univ : Finset (G → Bool)).sup' ⟨fun _ ↦ true, Finset.mem_univ _⟩
              (fun Z ↦ |xorFormNonzero (2 * r) D σ Z|) →
        (m : ℝ) ≤ C * (Real.log (Fintype.card G : ℝ)) ^ (2 * r + 1) *
          (Fintype.card G : ℝ) ^ (1 - 2 / ((2 * r : ℕ) : ℝ)) := by
  obtain ⟨C_even, C'_tail, hC_even, hC'_tail, hprune⟩ :=
    evenHypergraph_prune_tail r (by omega : 1 ≤ r)
  let denom : ℝ := (c₀ / 2) * (Nat.choose (2 * r) r : ℝ)
  have hch_2r_pos : (0 : ℝ) < (Nat.choose (2 * r) r : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hdenom_pos : 0 < denom := mul_pos (half_pos hc₀) hch_2r_pos
  let C : ℝ := (10 * (16 : ℝ) ^ r * C_even / denom) ^ 2
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  let M_thresh : ℕ := max 9 (2 * r)
  let N₀ : ℕ :=
    max 8 (max (3 ^ (2 * r)) (max ((2 * M_thresh) ^ 2)
      (Nat.ceil (4 * (16 : ℝ) ^ r * C'_tail / c₀))))
  refine ⟨C, hC_pos, N₀, le_max_left _ _, ?_⟩
  intro G _ _ _ hN₀ hcop m hm1 hxor
  let N : ℕ := Fintype.card G
  have hN8 : 8 ≤ N := (le_max_left _ _).trans hN₀
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1_real : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hlogN_pos : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hN_pow3 : 3 ^ (2 * r) ≤ N ^ 2 := by
    have h1 : 3 ^ (2 * r) ≤ N :=
      ((le_max_left _ _).trans (le_max_right 8 _)).trans hN₀
    nlinarith
  have hN_sq_M : (2 * M_thresh) ^ 2 ≤ N :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right 8 _)).trans hN₀
  have hN_ceil : 4 * (16 : ℝ) ^ r * C'_tail / c₀ ≤ (N : ℝ) := by
    have h1 : Nat.ceil (4 * (16 : ℝ) ^ r * C'_tail / c₀) ≤ N :=
      (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right 8 _)).trans hN₀
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  let s : ℕ := Nat.floor ((N : ℝ) ^ (1 - 2 / ((2 * r : ℕ) : ℝ)))
  obtain ⟨hs2, hs_le_rpow, hs_half_rpow, h3s⟩ :=
    floor_rpow_one_sub_bounds (by omega : 3 ≤ 2 * r) hN8 hN_pow3
  have hs_ge_M : M_thresh ≤ s := by
    have hsq_real : ((2 * M_thresh : ℕ) : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast hN_sq_M
    have h2M_le_sqrt : ((2 * M_thresh : ℕ) : ℝ) ≤ Real.sqrt (N : ℝ) := by
      rw [← Real.sqrt_sq (Nat.cast_nonneg _)]
      exact Real.sqrt_le_sqrt hsq_real
    have hexp_ge_half : (1 / 2 : ℝ) ≤ 1 - 2 / ((2 * r : ℕ) : ℝ) := by
      have h4le : (4 : ℝ) ≤ ((2 * r : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ 2 * r)
      have hdiv : 2 / ((2 * r : ℕ) : ℝ) ≤ 2 / 4 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) h4le
      linarith
    have hsqrt_le_rpow : Real.sqrt (N : ℝ) ≤ (N : ℝ) ^ (1 - 2 / ((2 * r : ℕ) : ℝ)) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hN1_real hexp_ge_half
    have hM_real : (M_thresh : ℝ) ≤ (s : ℝ) := by
      have h2M_cast : ((2 * M_thresh : ℕ) : ℝ) = 2 * (M_thresh : ℝ) := by push_cast; ring
      linarith
    exact_mod_cast hM_real
  have hs9 : 9 ≤ s := (le_max_left 9 (2 * r)).trans hs_ge_M
  have h2rs : 2 * r ≤ s := (le_max_right 9 (2 * r)).trans hs_ge_M
  have hrs : r ≤ s := by omega
  have hsr_sub : s - r ≤ N - 2 * r := by omega
  obtain ⟨D, hD⟩ := exists_fixed_diff_even_xorFormNonzero hm1 hxor
  have hlower := avg_inftyToOneNorm_evenMatrix_ge D hcop hrs hD
  let B : ℝ := C_even * (Real.log (N : ℝ)) ^ r
  have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
  let U := (Finset.univ : Finset G).powersetCard s
  let εsign : (Fin m → Bool) → Fin m → ℝ := fun σ i ↦ if σ i then 1 else -1
  have hprune_i : ∀ i : Fin m,
      Matrix.inftyToOneNorm (evenMatrix D r s i - prunedEvenMatrix D r s B i) ≤
        2 * C'_tail / (N : ℝ) ^ 3 * (Nat.choose N s : ℝ) := fun i ↦
    inftyToOneNorm_sub_prunedEvenMatrix_le D r s B C'_tail i
      (hprune D i hcop hN8 hs9 h3s hs_le_rpow)
  have hcard_U : Fintype.card U = Nat.choose N s := by
    rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ]
  have hsplit_σ : ∀ σ : Fin m → Bool,
      Matrix.inftyToOneNorm (∑ i : Fin m, εsign σ i • evenMatrix D r s i) ≤
        (Nat.choose N s : ℝ) * ‖∑ i : Fin m, εsign σ i • prunedEvenMatrix D r s B i‖ +
          (m : ℝ) * (2 * C'_tail / (N : ℝ) ^ 3 * (Nat.choose N s : ℝ)) := fun σ ↦ by
    have hdecomp : (∑ i : Fin m, εsign σ i • evenMatrix D r s i) =
        (∑ i : Fin m, εsign σ i • prunedEvenMatrix D r s B i) +
          ∑ i : Fin m, εsign σ i • (evenMatrix D r s i - prunedEvenMatrix D r s B i) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [← smul_add, add_sub_cancel]
    have hnorm1 : Matrix.inftyToOneNorm (∑ i : Fin m, εsign σ i • prunedEvenMatrix D r s B i) ≤
        (Nat.choose N s : ℝ) * ‖∑ i : Fin m, εsign σ i • prunedEvenMatrix D r s B i‖ := by
      have h := Matrix.inftyToOneNorm_le_card_mul_l2OpNorm
        (∑ i : Fin m, εsign σ i • prunedEvenMatrix D r s B i)
      rwa [hcard_U] at h
    have hnorm2 : Matrix.inftyToOneNorm
        (∑ i : Fin m, εsign σ i • (evenMatrix D r s i - prunedEvenMatrix D r s B i)) ≤
        (m : ℝ) * (2 * C'_tail / (N : ℝ) ^ 3 * (Nat.choose N s : ℝ)) := by
      calc
        Matrix.inftyToOneNorm
            (∑ i : Fin m, εsign σ i • (evenMatrix D r s i - prunedEvenMatrix D r s B i))
          ≤ ∑ i : Fin m, Matrix.inftyToOneNorm
              (εsign σ i • (evenMatrix D r s i - prunedEvenMatrix D r s B i)) :=
            Matrix.inftyToOneNorm_sum_le _ _
        _ = ∑ i : Fin m,
              Matrix.inftyToOneNorm (evenMatrix D r s i - prunedEvenMatrix D r s B i) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Matrix.inftyToOneNorm_smul]
            have h1 : |εsign σ i| = 1 := by dsimp only [εsign]; cases σ i <;> simp
            rw [h1, one_mul]
        _ ≤ ∑ _i : Fin m, (2 * C'_tail / (N : ℝ) ^ 3 * (Nat.choose N s : ℝ)) :=
            Finset.sum_le_sum fun i _ ↦ hprune_i i
        _ = (m : ℝ) * (2 * C'_tail / (N : ℝ) ^ 3 * (Nat.choose N s : ℝ)) := by simp
    exact (hdecomp ▸ Matrix.inftyToOneNorm_add_le _ _).trans (add_le_add hnorm1 hnorm2)
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have havg_split :
      ((2 : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Bool,
          Matrix.inftyToOneNorm (∑ i : Fin m, εsign σ i • evenMatrix D r s i) ≤
        (Nat.choose N s : ℝ) * (((2 : ℝ) ^ m)⁻¹ *
            ∑ σ : Fin m → Bool, ‖∑ i : Fin m, εsign σ i • prunedEvenMatrix D r s B i‖) +
          (m : ℝ) * (2 * C'_tail / (N : ℝ) ^ 3 * (Nat.choose N s : ℝ)) := by
    calc
      ((2 : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Bool,
          Matrix.inftyToOneNorm (∑ i : Fin m, εsign σ i • evenMatrix D r s i)
        ≤ ((2 : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Bool,
            ((Nat.choose N s : ℝ) * ‖∑ i : Fin m, εsign σ i • prunedEvenMatrix D r s B i‖ +
              (m : ℝ) * (2 * C'_tail / (N : ℝ) ^ 3 * (Nat.choose N s : ℝ))) := by
          gcongr with σ; exact hsplit_σ σ
      _ = _ := by
          simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
            Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
            ← Finset.mul_sum]
          field_simp [h2m_pos.ne']
  have hch_ge2 : 2 ≤ Nat.choose N s := two_le_choose_of_one_le_lt (by omega) (by omega)
  have hkhin := Matrix.rademacher_bool_sum_l2_opNorm_le_ten (hcard_U.symm ▸ hch_ge2)
    (fun i : Fin m ↦ prunedEvenMatrix D r s B i)
  rw [Fintype.card_fin, hcard_U] at hkhin
  have hlog_choose_le : Real.log (Nat.choose N s : ℝ) ≤ (s : ℝ) * Real.log (N : ℝ) := by
    have hch_pos : (0 : ℝ) < (Nat.choose N s : ℝ) := by
      exact_mod_cast (by omega : 0 < Nat.choose N s)
    calc
      Real.log (Nat.choose N s : ℝ) ≤ Real.log ((N : ℝ) ^ s) :=
        Real.log_le_log hch_pos (by exact_mod_cast Nat.choose_le_pow N s)
      _ = (s : ℝ) * Real.log (N : ℝ) := Real.log_pow (N : ℝ) s
  have hsqrt_norm_le : Real.sqrt (∑ i : Fin m, ‖prunedEvenMatrix D r s B i‖ ^ 2) ≤
      Real.sqrt (m : ℝ) * B := by
    have hsum_le : (∑ i : Fin m, ‖prunedEvenMatrix D r s B i‖ ^ 2) ≤ (m : ℝ) * B ^ 2 :=
      (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _)
        (l2OpNorm_prunedEvenMatrix_le D r s hB_nn i) 2).trans_eq (by simp)
    exact (Real.sqrt_le_sqrt hsum_le).trans_eq
      (by rw [Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq hB_nn])
  have hkhin_bound :
      ((2 : ℝ) ^ m)⁻¹ *
          ∑ σ : Fin m → Bool, ‖∑ i : Fin m, εsign σ i • prunedEvenMatrix D r s B i‖ ≤
        10 * Real.sqrt ((s : ℝ) * Real.log (N : ℝ)) * (Real.sqrt (m : ℝ) * B) := by
    refine hkhin.trans ?_
    have hlog_ch_nn : 0 ≤ Real.log (Nat.choose N s : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Nat.choose N s))
    gcongr
  have hchoose_ratio :
      (Nat.choose N s : ℝ) ≤
        (16 : ℝ) ^ r * (N : ℝ) * (Nat.choose (N - 2 * r) (s - r) : ℝ) :=
    even_choose_ratio hN_pos (by omega) h2rs (by omega) (by omega) hs_half_rpow
  let K : ℝ := (Nat.choose (N - 2 * r) (s - r) : ℝ)
  have hK_pos : 0 < K := Nat.cast_pos.mpr (Nat.choose_pos hsr_sub)
  have herr_absorb :
      (m : ℝ) * (2 * C'_tail / (N : ℝ) ^ 3 * (Nat.choose N s : ℝ)) ≤
        (c₀ / 2) * (Nat.choose (2 * r) r : ℝ) * K * (m : ℝ) * (N : ℝ) := by
    have h2C_le : 2 * (16 : ℝ) ^ r * C'_tail / (N : ℝ) ^ 3 ≤ c₀ / 2 := by
      rw [div_le_iff₀ (pow_pos hN_pos 3)]
      have h1 : 4 * (16 : ℝ) ^ r * C'_tail ≤ c₀ * (N : ℝ) := by
        linarith [(div_le_iff₀ hc₀).mp hN_ceil]
      have hN2 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith [hN1_real]
      have hN3 : (N : ℝ) ≤ (N : ℝ) ^ 3 := by nlinarith [hN2, hN_pos]
      nlinarith [mul_le_mul_of_nonneg_left hN3 hc₀.le]
    have h1_ch : (1 : ℝ) ≤ (Nat.choose (2 * r) r : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : r ≤ 2 * r)
    calc
      (m : ℝ) * (2 * C'_tail / (N : ℝ) ^ 3 * (Nat.choose N s : ℝ))
        ≤ (m : ℝ) * (2 * C'_tail / (N : ℝ) ^ 3 * ((16 : ℝ) ^ r * (N : ℝ) * K)) := by gcongr
      _ = (2 * (16 : ℝ) ^ r * C'_tail / (N : ℝ) ^ 3) * K * (m : ℝ) * (N : ℝ) := by ring
      _ ≤ (c₀ / 2) * K * (m : ℝ) * (N : ℝ) := by gcongr
      _ = ((c₀ / 2) * 1) * (K * (m : ℝ) * (N : ℝ)) := by ring
      _ ≤ ((c₀ / 2) * (Nat.choose (2 * r) r : ℝ)) * (K * (m : ℝ) * (N : ℝ)) := by gcongr
      _ = (c₀ / 2) * (Nat.choose (2 * r) r : ℝ) * K * (m : ℝ) * (N : ℝ) := by ring
  have hcomb :
      c₀ * (Nat.choose (2 * r) r : ℝ) * K * (m : ℝ) * (N : ℝ) ≤
        ((16 : ℝ) ^ r * (N : ℝ) * K) *
            (10 * Real.sqrt ((s : ℝ) * Real.log (N : ℝ)) * (Real.sqrt (m : ℝ) * B)) +
          (c₀ / 2) * (Nat.choose (2 * r) r : ℝ) * K * (m : ℝ) * (N : ℝ) := by
    refine hlower.trans (havg_split.trans (add_le_add ?_ herr_absorb))
    calc
      (Nat.choose N s : ℝ) * (((2 : ℝ) ^ m)⁻¹ *
          ∑ σ : Fin m → Bool, ‖∑ i : Fin m, εsign σ i • prunedEvenMatrix D r s B i‖)
        ≤ (Nat.choose N s : ℝ) *
            (10 * Real.sqrt ((s : ℝ) * Real.log (N : ℝ)) * (Real.sqrt (m : ℝ) * B)) := by gcongr
      _ ≤ ((16 : ℝ) ^ r * (N : ℝ) * K) *
            (10 * Real.sqrt ((s : ℝ) * Real.log (N : ℝ)) * (Real.sqrt (m : ℝ) * B)) := by gcongr
  have hhalf_sub :
      denom * K * (m : ℝ) * (N : ℝ) ≤
        (10 * (16 : ℝ) ^ r * C_even * Real.sqrt ((s : ℝ) * Real.log (N : ℝ)) *
          (Real.sqrt (m : ℝ) * (Real.log (N : ℝ)) ^ r)) * K * (N : ℝ) := by
    have h1 : denom * K * (m : ℝ) * (N : ℝ) =
        c₀ * (Nat.choose (2 * r) r : ℝ) * K * (m : ℝ) * (N : ℝ) -
          (c₀ / 2) * (Nat.choose (2 * r) r : ℝ) * K * (m : ℝ) * (N : ℝ) := by
      dsimp only [denom]; ring
    have h2 :
        ((16 : ℝ) ^ r * (N : ℝ) * K) *
            (10 * Real.sqrt ((s : ℝ) * Real.log (N : ℝ)) * (Real.sqrt (m : ℝ) * B)) =
          (10 * (16 : ℝ) ^ r * C_even * Real.sqrt ((s : ℝ) * Real.log (N : ℝ)) *
            (Real.sqrt (m : ℝ) * (Real.log (N : ℝ)) ^ r)) * K * (N : ℝ) := by
      dsimp only [B]; ring
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_div : (m : ℝ) ≤ C * ((s : ℝ) * (Real.log (N : ℝ)) ^ (2 * r + 1)) :=
    even_algebraic_finish hdenom_pos hK_pos hN_pos hm_pos (Nat.cast_nonneg s)
      hlogN_pos.le hhalf_sub
  calc
    (m : ℝ) ≤ C * ((s : ℝ) * (Real.log (N : ℝ)) ^ (2 * r + 1)) := hm_div
    _ ≤ C * ((N : ℝ) ^ (1 - 2 / ((2 * r : ℕ) : ℝ)) * (Real.log (N : ℝ)) ^ (2 * r + 1)) := by
        gcongr
    _ = C * (Real.log (N : ℝ)) ^ (2 * r + 1) * (N : ℝ) ^ (1 - 2 / ((2 * r : ℕ) : ℝ)) := by ring

end Papers.arxiv_2304_03234
