module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Langton, Netanel Raviv, "A Generalized
   Covering Algorithm for Chained Codes", arXiv:2305.05157 (v1),
   https://arxiv.org/abs/2305.05157. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.ReedMuller.Basic
public import Papers.arxiv_2305_05157.ChainedCode

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Block Decomposition and Recursive Chained Generator Matrix for $q$-ary Reed–Muller Codes

This module formalizes Theorems 9–10, the recursive matrix construction $\Gamma(G_{r,m})$ of
Section 4.1 of Langton and Raviv (`arXiv:2305.05157v1`), and the concrete counterexample for
Theorem 11's unscaled block form over $\mathbb{F}_3$:
* **Coordinate & monomial ordering (`fieldEquivFin`, `vecEquivFin`, `rmExponentsList`)**:
  Enumerates $\mathbb{F}_q = \{\alpha_0, \ldots, \alpha_{q-1}\}$ with $\alpha_{q-1} = 0$, induces
  the lexicographic coordinate equivalence
  $\mathrm{Fin}(q^m) \simeq (\mathrm{Fin}\, m \to \mathbb{F}_q)$,
  and orders reduced monomial exponents of degree $\le r$ by decreasing degree in the last
  variable $x_m$.
* **Theorem 9 (`rmGeneratorMatrix_block_apply`, `generatedBy_rmGeneratorMatrix`)**:
  Generator matrix $G_{r,m}$ of $\mathrm{RM}_q(r, m)$ and its $(w+1) \times q$ block decomposition
  with $(d, c)$-block $\alpha_c^d G_{r - d, m - 1}$ for $w = \min(r, q - 1)$.
* **Theorem 10 (`exists_blockLowerTriangular_rowReduction`)**: Explicit unit upper-triangular
  block row-reduction matrix $U$ constructed from the Newton polynomials
  $P_d(X) = \prod_{j=0}^{d-1} (X - \alpha_{q-1-j})$ reducing $G_{r, m+1}$ to block
  lower-triangular form with $(d, c)$-block $P_d(\alpha_c) G_{r - d, m}$ (vanishing for
  $c > q - 1 - d$ and nonzero-scaled for $c \le q - 1 - d$).
* **Recursive matrix $\Gamma(G_{r,m})$ (`rmChainedGeneratorMatrix`)**: Explicit recursive
  construction preserving the block scalar multipliers $P_d(\alpha_c)$, proof that it is a
  linearly independent generator matrix of $\mathrm{RM}_q(r, m)$
  (`generatedBy_rmChainedGeneratorMatrix`, `linearIndependent_rmChainedGeneratorMatrix_row`),
  base-case formulas ($r = 0$ and $q = 2$), and explicit tensor evaluation
  `rmChainedGeneratorMatrix_apply`.
* **Theorem 11 scalar-weight erratum (`rmq_unscaled_not_mem_f3`)**: For $q \ge 3$ ($q = 3, r = 1,
  m = 1$), omitting the Newton scalars $P_d(\alpha_c)$ produces
  $(1, 1, 0) \notin \mathrm{RM}_3(1,1)$.

## Source correspondence

* `conference_101719.tex` (`arXiv:2305.05157v1`, Section 4.1):
  * `\label{theorem:RMgeneratormatrixq}`: `rmGeneratorMatrix`, `rmGeneratorMatrix_block_apply`,
    `generatedBy_rmGeneratorMatrix`, `linearIndependent_rmGeneratorMatrix_row`.
  * `\label{theorem:rowReduction}`: `exists_blockLowerTriangular_rowReduction`.
  * `\label{theorem:RMqChainedMatrix}` (generator-matrix & linear-independence parts):
    `rmChainedGeneratorMatrix`, `rmChainedGeneratorMatrix_apply`,
    `generatedBy_rmChainedGeneratorMatrix`, `linearIndependent_rmChainedGeneratorMatrix_row`.
-/

public section

open Finset Function Matrix Polynomial Set Submodule TauCeti
open scoped BigOperators

namespace Papers.arxiv_2305_05157

section CoordinateAndExponentOrdering

variable (F : Type*) [Field F] [Fintype F]

/-- Enumeration $\alpha : \mathrm{Fin}\, q \simeq \mathbb{F}_q$ with $\alpha_{q-1} = 0$, matching
the column block ordering $\mathbb{F}_q = \{\alpha_0, \ldots, \alpha_{q-2}, 0\}$ of Section 4.1. -/
noncomputable def fieldEquivFin : Fin (Fintype.card F) ≃ F :=
  let e0 : Fin (Fintype.card F) ≃ F := (Fintype.equivFin F).symm
  let lastIdx : Fin (Fintype.card F) :=
    ⟨Fintype.card F - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  (Equiv.swap (e0.symm 0) lastIdx).trans e0

/-- The last field element in `fieldEquivFin F` is `0`. -/
@[simp]
theorem fieldEquivFin_last :
    fieldEquivFin F ⟨Fintype.card F - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ = 0 := by
  simp [fieldEquivFin]

/-- For $c < q - 1$, `fieldEquivFin F c ≠ 0`. -/
theorem fieldEquivFin_ne_zero {c : Fin (Fintype.card F)} (hc : c.1 < Fintype.card F - 1) :
    fieldEquivFin F c ≠ 0 := by
  intro h0
  have hinj := (fieldEquivFin F).injective (h0.trans (fieldEquivFin_last F).symm)
  have hval := congrArg Fin.val hinj
  dsimp at hval
  omega

/-- Coordinate equivalence $\mathrm{Fin}(q^m) \simeq (\mathrm{Fin}\, m \to F)$ ordering ambient
coordinates into $q$ contiguous blocks of size $q^{m-1}$ indexed by the last variable $x_m$. -/
noncomputable def vecEquivFin : ∀ m : ℕ, Fin (Fintype.card F ^ m) ≃ (Fin m → F)
  | 0 =>
      { toFun := fun _ i ↦ i.elim0
        invFun := fun _ ↦ ⟨0, by simp⟩
        left_inv := fun x ↦ by
          have hx : x.1 < 1 := by simpa using x.2
          exact Fin.ext (Nat.lt_one_iff.mp hx).symm
        right_inv := fun v ↦ by
          ext i
          exact i.elim0 }
  | m + 1 =>
      (finCongr (by rw [pow_succ, mul_comm])).trans <|
        finProdFinEquiv.symm.trans <|
          (Equiv.prodComm (Fin (Fintype.card F)) (Fin (Fintype.card F ^ m))).trans <|
            (Equiv.prodCongr (vecEquivFin m) (fieldEquivFin F)).trans
              { toFun := fun p ↦ Fin.snoc p.1 p.2
                invFun := fun v ↦ (fun j ↦ v j.castSucc, v (Fin.last m))
                left_inv := fun p ↦ Prod.ext (by ext j; simp) (by simp)
                right_inv := fun v ↦ by
                  ext j
                  refine Fin.lastCases (by simp) (fun k ↦ by simp) j }

/-- Block-column action of `vecEquivFin F (m + 1)`: block $c \in \mathrm{Fin}\, q$ and local index
$j' \in \mathrm{Fin}(q^m)$ map to `Fin.snoc (vecEquivFin F m j') (fieldEquivFin F c)`. -/
theorem vecEquivFin_succ_block (m : ℕ) (c : Fin (Fintype.card F))
    (j' : Fin (Fintype.card F ^ m)) :
    vecEquivFin F (m + 1)
        ((finCongr (by rw [pow_succ, mul_comm])).symm (finProdFinEquiv (c, j'))) =
      Fin.snoc (vecEquivFin F m j') (fieldEquivFin F c) := by
  simp [vecEquivFin]

/-- Newton polynomial $P_d(X) = \prod_{j=0}^{d-1} (X - \alpha_{q - 1 - j})$ over `F` associated
with the field ordering `fieldEquivFin F`. -/
noncomputable def rmNewtonPoly (d : ℕ) : F[X] :=
  ∏ j ∈ Finset.range d,
    (Polynomial.X - Polynomial.C (fieldEquivFin F ⟨Fintype.card F - 1 - j, by
      have hpos : 0 < Fintype.card F := Fintype.card_pos
      omega⟩))

/-- `rmNewtonPoly F d` is monic of degree `d`. -/
theorem rmNewtonPoly_monic (d : ℕ) : (rmNewtonPoly F d).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _

/-- `natDegree` of `rmNewtonPoly F d` equals `d`. -/
theorem natDegree_rmNewtonPoly (d : ℕ) : (rmNewtonPoly F d).natDegree = d := by
  dsimp [rmNewtonPoly]
  rw [Polynomial.natDegree_prod _ _ fun _ _ ↦ Polynomial.X_sub_C_ne_zero _]
  simp

/-- `rmNewtonPoly F 0` equals `1`. -/
@[simp]
theorem rmNewtonPoly_zero : rmNewtonPoly F 0 = 1 := by
  dsimp [rmNewtonPoly]

/-- Vanishing criterion for `rmNewtonPoly F d` at `fieldEquivFin F c` when `d < q`:
`(rmNewtonPoly F d).eval (fieldEquivFin F c) ≠ 0 ↔ c.1 ≤ q - 1 - d`. -/
theorem eval_rmNewtonPoly_ne_zero_iff {d : ℕ} (hd : d < Fintype.card F)
    (c : Fin (Fintype.card F)) :
    (rmNewtonPoly F d).eval (fieldEquivFin F c) ≠ 0 ↔ c.1 ≤ Fintype.card F - 1 - d := by
  dsimp [rmNewtonPoly]
  rw [Polynomial.eval_prod]
  change (∏ j ∈ Finset.range d, _) ≠ 0 ↔ _
  rw [Finset.prod_ne_zero_iff]
  constructor
  · intro h
    by_contra hgt
    push Not at hgt
    let j := Fintype.card F - 1 - c.1
    have hj : j ∈ Finset.range d := Finset.mem_range.mpr (by omega)
    have hne := h j hj
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero] at hne
    apply hne
    congr 1
    exact Fin.ext (by dsimp [j]; omega)
  · intro hle j hj
    rw [Finset.mem_range] at hj
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
    intro heq
    have hinj := (fieldEquivFin F).injective heq
    have hval := congrArg Fin.val hinj
    dsimp at hval
    omega

/-- For $q = 2$, $d \le 1$, and $c \le 1 - d$,
`(rmNewtonPoly F d).eval (fieldEquivFin F c) = 1`. -/
theorem eval_rmNewtonPoly_binary (hq : Fintype.card F = 2) {d : ℕ} (hd1 : d ≤ 1)
    {c : Fin (Fintype.card F)} (hc : c.1 ≤ 1 - d) :
    (rmNewtonPoly F d).eval (fieldEquivFin F c) = 1 := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [rmNewtonPoly]
  · have hc0 : c.1 = 0 := by omega
    have hdeq : d = 1 := by omega
    subst hdeq
    dsimp [rmNewtonPoly]
    change Polynomial.eval (fieldEquivFin F c) (∏ j ∈ Finset.range 1, _) = 1
    rw [Finset.range_one, Finset.prod_singleton, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
    have hlast : (⟨Fintype.card F - 1 - 0, by omega⟩ : Fin (Fintype.card F)) =
        ⟨Fintype.card F - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := Fin.ext (by simp)
    rw [hlast, fieldEquivFin_last, sub_zero]
    have hne1 : fieldEquivFin F c ≠ 0 := fieldEquivFin_ne_zero F (by omega)
    have hcard : (Finset.univ : Finset F).card = 2 := by simpa [Finset.card_univ] using hq
    have hsq : ∀ x : F, x ≠ 0 → x = 1 := fun x hx0 ↦ by
      by_contra hx1
      have hsub3 : ({0, 1, x} : Finset F) ⊆ Finset.univ := Finset.subset_univ _
      have hcard3 : ({0, 1, x} : Finset F).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [zero_ne_one, hx0.symm]),
          Finset.card_insert_of_notMem (by simp [Ne.symm hx1]), Finset.card_singleton]
      have := Finset.card_le_card hsub3
      omega
    exact hsq _ hne1

end CoordinateAndExponentOrdering

section ExponentOrdering

private lemma idxOf_getElem_of_nodup {α : Type*} [DecidableEq α] {l : List α}
    (hn : l.Nodup) (i : Fin l.length) : l.idxOf l[i] = i.1 := by
  have hi : l.idxOf l[i] < l.length := List.idxOf_lt_length_iff.mpr (List.getElem_mem i.2)
  have hget : l[l.idxOf l[i]] = l[i.1] := List.getElem_idxOf hi
  exact (List.Nodup.getElem_inj_iff hn).mp hget

/-- Ordered list of $q$-reduced exponent tuples in $m$ variables of total degree $\le r$, grouped
from top to bottom by decreasing degree $d = w, w - 1, \ldots, 0$ ($w = \min(r, q - 1)$) in the
last variable $x_m$. -/
def rmExponentsList (q : ℕ) : ℕ → ∀ m : ℕ, List (Fin m → ℕ)
  | _, 0 => [fun i ↦ i.elim0]
  | r, m + 1 =>
      let w := min r (q - 1)
      ((List.range (w + 1)).map fun idx ↦
        let d := w - idx
        (rmExponentsList q (r - d) m).map fun e' ↦ Fin.snoc e' d).flatten

/-- Membership criterion for a `Fin.snoc` block row in `rmExponentsList q r (m + 1)`. -/
theorem mem_rmExponentsList_snoc {q r m idx : ℕ}
    (hidx : idx < min r (q - 1) + 1) {e' : Fin m → ℕ}
    (he' : e' ∈ rmExponentsList q (r - (min r (q - 1) - idx)) m) :
    Fin.snoc e' (min r (q - 1) - idx) ∈ rmExponentsList q r (m + 1) := by
  dsimp only [rmExponentsList]
  refine List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨idx, List.mem_range.mpr hidx, rfl⟩, ?_⟩
  exact List.mem_map.mpr ⟨e', he', rfl⟩

/-- Every tuple in `rmExponentsList q r m` belongs to `reducedExponentsLE q r m` when `1 ≤ q`. -/
theorem mem_reducedExponentsLE_of_mem_rmExponentsList {q : ℕ} (hq : 1 ≤ q) :
    ∀ {r m : ℕ} {e : Fin m → ℕ},
      e ∈ rmExponentsList q r m → e ∈ reducedExponentsLE q (r : ℤ) m
  | _, 0, e, _ => by
      rw [mem_reducedExponentsLE_iff]
      refine ⟨fun i ↦ i.elim0, ?_⟩
      simp
  | r, m + 1, e, he => by
      dsimp only [rmExponentsList] at he
      rcases List.mem_flatten.mp he with ⟨sub, hsub_mem, he_sub⟩
      rcases List.mem_map.mp hsub_mem with ⟨idx, hidx_mem, rfl⟩
      rw [List.mem_range] at hidx_mem
      rcases List.mem_map.mp he_sub with ⟨e', he', rfl⟩
      have hsub := mem_reducedExponentsLE_of_mem_rmExponentsList hq he'
      rw [mem_reducedExponentsLE_iff] at hsub ⊢
      let w := min r (q - 1)
      let d := w - idx
      have hd_lt : d < q := by
        have hw : w ≤ q - 1 := Nat.min_le_right r (q - 1)
        dsimp [d]
        omega
      have hd_le_r : d ≤ r := by
        have hw : w ≤ r := Nat.min_le_left r (q - 1)
        dsimp [d]
        omega
      refine ⟨fun j ↦ ?_, ?_⟩
      · refine Fin.lastCases ?_ ?_ j
        · simp only [Fin.snoc_last]
          exact hd_lt
        · intro j'
          simp [hsub.1 j']
      · rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        have hsum' := hsub.2
        omega

/-- Every tuple in `reducedExponentsLE q r m` appears in `rmExponentsList q r m`. -/
theorem mem_rmExponentsList_of_mem_reducedExponentsLE {q : ℕ} :
    ∀ {r m : ℕ} {e : Fin m → ℕ},
      e ∈ reducedExponentsLE q (r : ℤ) m → e ∈ rmExponentsList q r m
  | _, 0, e, _ => by
      have he : e = fun i : Fin 0 ↦ i.elim0 := funext fun i ↦ i.elim0
      simp [rmExponentsList, he]
  | r, m + 1, e, he => by
      rw [mem_reducedExponentsLE_iff] at he
      let w := min r (q - 1)
      let d := e (Fin.last m)
      have hd_lt : d < q := he.1 (Fin.last m)
      have hsum_split : ∑ j : Fin m, e j.castSucc + d ≤ r := by
        have h := he.2
        rw [Fin.sum_univ_castSucc] at h
        have h' : (∑ j : Fin m, (e j.castSucc : ℤ)) + (d : ℤ) ≤ (r : ℤ) := h
        exact_mod_cast h'
      have hd_le_w : d ≤ w := by
        dsimp [w]
        omega
      let e' : Fin m → ℕ := fun j ↦ e j.castSucc
      have he' : e' ∈ reducedExponentsLE q ((r - d : ℕ) : ℤ) m := by
        rw [mem_reducedExponentsLE_iff]
        refine ⟨fun j ↦ he.1 j.castSucc, ?_⟩
        have hle : ∑ j : Fin m, e' j ≤ r - d := by
          dsimp [e']
          omega
        exact_mod_cast hle
      have he'_mem := mem_rmExponentsList_of_mem_reducedExponentsLE he'
      have he_eq : Fin.snoc e' d = e := by
        ext j
        refine Fin.lastCases (by simp [d]) (fun k ↦ by simp [e']) j
      have hwd : w - (w - d) = d := by omega
      have hmem := mem_rmExponentsList_snoc (q := q) (r := r) (idx := w - d) (by omega)
        (hwd ▸ he'_mem)
      rwa [hwd, he_eq] at hmem

/-- `rmExponentsList q r m` has no duplicate elements. -/
theorem nodup_rmExponentsList (q : ℕ) : ∀ (r m : ℕ), (rmExponentsList q r m).Nodup
  | _, 0 => List.nodup_singleton _
  | r, m + 1 => by
      dsimp only [rmExponentsList]
      rw [List.nodup_flatten]
      refine ⟨?_, ?_⟩
      · intro l hl
        rw [List.mem_map] at hl
        rcases hl with ⟨idx, _, rfl⟩
        refine (nodup_rmExponentsList q (r - (min r (q - 1) - idx)) m).map ?_
        intro a b hab
        ext j
        simpa using congrFun hab j.castSucc
      · rw [List.pairwise_map]
        refine List.Pairwise.imp_of_mem ?_ (List.nodup_range)
        intro idx₁ idx₂ h1 h2 hne
        simp only [List.mem_range] at h1 h2
        rw [List.disjoint_left]
        intro e he1 he2
        rw [List.mem_map] at he1 he2
        rcases he1 with ⟨a, _, rfl⟩
        rcases he2 with ⟨b, _, hb⟩
        have hlast := congrFun hb (Fin.last m)
        simp only [Fin.snoc_last] at hlast
        have hw1 : idx₁ ≤ min r (q - 1) := Nat.lt_succ_iff.mp h1
        have hw2 : idx₂ ≤ min r (q - 1) := Nat.lt_succ_iff.mp h2
        omega

/-- The length of `rmExponentsList q r m` equals `#(reducedExponentsLE q r m)`. -/
theorem length_rmExponentsList {q : ℕ} (hq : 1 ≤ q) (r m : ℕ) :
    (rmExponentsList q r m).length = (reducedExponentsLE q (r : ℤ) m).card := by
  have hperm : (rmExponentsList q r m).Perm (reducedExponentsLE q (r : ℤ) m).toList := by
    refine (List.perm_ext_iff_of_nodup (nodup_rmExponentsList q r m)
      (Finset.nodup_toList _)).mpr ?_
    intro e
    rw [Finset.mem_toList]
    exact ⟨mem_reducedExponentsLE_of_mem_rmExponentsList hq,
      mem_rmExponentsList_of_mem_reducedExponentsLE⟩
  rw [hperm.length_eq, Finset.length_toList]

/-- When `r₁ ≤ r₂`, every row of `rmExponentsList q r₁ m` also belongs to
`rmExponentsList q r₂ m`. -/
theorem mem_rmExponentsList_of_le {q r₁ r₂ m : ℕ} (hr : r₁ ≤ r₂) {e : Fin m → ℕ}
    (he : e ∈ rmExponentsList q r₁ m) :
    e ∈ rmExponentsList q r₂ m := by
  by_cases hq : 1 ≤ q
  · have h1 := mem_reducedExponentsLE_of_mem_rmExponentsList hq he
    rw [mem_reducedExponentsLE_iff] at h1
    refine mem_rmExponentsList_of_mem_reducedExponentsLE ?_
    rw [mem_reducedExponentsLE_iff]
    refine ⟨h1.1, h1.2.trans (Int.ofNat_le.mpr hr)⟩
  · have hq0 : q = 0 := by omega
    subst hq0
    cases m with
    | zero => simpa [rmExponentsList] using he
    | succ m =>
      have hw1 : min r₁ (0 - 1) = 0 := by simp
      have hw2 : min r₂ (0 - 1) = 0 := by simp
      dsimp only [rmExponentsList] at he ⊢
      rcases List.mem_flatten.mp he with ⟨sub, hsub, he_sub⟩
      rcases List.mem_map.mp hsub with ⟨idx, hidx, rfl⟩
      rw [List.mem_range, hw1] at hidx
      have hidx0 : idx = 0 := by omega
      subst hidx0
      rcases List.mem_map.mp he_sub with ⟨e', he', rfl⟩
      simp only [hw1, Nat.sub_zero, hw2] at he' ⊢
      refine List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), rfl⟩,
        List.mem_map.mpr ⟨e', mem_rmExponentsList_of_le hr he', rfl⟩⟩

/-- When `r = 0`, `rmExponentsList q 0 m` is the singleton list `[fun _ ↦ 0]`. -/
theorem rmExponentsList_zero (q : ℕ) (hq : 1 ≤ q) :
    ∀ m : ℕ, rmExponentsList q 0 m = [fun _ ↦ 0]
  | 0 => by
      simp only [rmExponentsList]
      congr 1
      ext i
      exact i.elim0
  | m + 1 => by
      have hw : min 0 (q - 1) = 0 := Nat.zero_min (q - 1)
      simp only [rmExponentsList, hw, zero_add, List.range_one, List.map_singleton, Nat.sub_zero,
        List.flatten_singleton, rmExponentsList_zero q hq m, List.map_singleton]
      congr 1
      ext j
      refine Fin.lastCases (by simp) (fun k ↦ by simp) j

end ExponentOrdering

section ReedMullerGeneratorMatrix

variable (F : Type*) [Field F] [Fintype F]

/-- Canonical generator matrix $G_{r,m}$ of
`TauCeti.reindex (reedMullerCode F r m) (vecEquivFin F m)` with rows ordered by
`rmExponentsList (Fintype.card F) r m` and columns ordered by `vecEquivFin F m`. -/
noncomputable def rmGeneratorMatrix (r m : ℕ) :
    Matrix (Fin (rmExponentsList (Fintype.card F) r m).length) (Fin (Fintype.card F ^ m)) F :=
  Matrix.of fun row col ↦
    monomialFun F ((rmExponentsList (Fintype.card F) r m)[row]) (vecEquivFin F m col)

/-- **Generator-matrix property of $G_{r,m}$**: the row-span of `rmGeneratorMatrix F r m` equals
`TauCeti.reindex (reedMullerCode F (r : ℤ) m) (vecEquivFin F m)`. -/
theorem generatedBy_rmGeneratorMatrix (r m : ℕ) :
    (rmGeneratorMatrix F r m).generatedBy =
      TauCeti.reindex (reedMullerCode F (r : ℤ) m) (vecEquivFin F m) := by
  apply le_antisymm
  · rw [Matrix.generatedBy_le_iff]
    intro row
    rw [mem_reindex]
    refine ⟨monomialFun F ((rmExponentsList (Fintype.card F) r m)[row]), ?_, fun _ ↦ rfl⟩
    have hmem := mem_reducedExponentsLE_of_mem_rmExponentsList Fintype.card_pos
      (List.getElem_mem row.2)
    rw [mem_reducedExponentsLE_iff] at hmem
    exact monomialFun_mem_reedMullerCode F (mem_reducedExponents_iff.mpr hmem.1) hmem.2
  · intro x hx
    rcases mem_reindex.mp hx with ⟨f, hfRM, hxf⟩
    have hx_eq : x = f ∘ vecEquivFin F m := funext fun j ↦ (hxf j).symm
    rw [hx_eq]
    have hspan_sub : ∀ g ∈ reedMullerCode F (r : ℤ) m,
        g ∘ vecEquivFin F m ∈ (rmGeneratorMatrix F r m).generatedBy := by
      intro g hg
      rw [reedMullerCode_def] at hg
      induction hg using Submodule.span_induction with
      | mem h hh =>
        rcases hh with ⟨e, he, rfl⟩
        have he_list := mem_rmExponentsList_of_mem_reducedExponentsLE he
        rw [List.mem_iff_getElem] at he_list
        rcases he_list with ⟨idx, hidx, rfl⟩
        have hrow : monomialFun F ((rmExponentsList (Fintype.card F) r m)[idx]) ∘ vecEquivFin F m =
            (rmGeneratorMatrix F r m).row ⟨idx, hidx⟩ := by
          ext j; rfl
        rw [hrow]
        exact (rmGeneratorMatrix F r m).row_mem_generatedBy ⟨idx, hidx⟩
      | zero => exact Submodule.zero_mem _
      | add f₁ f₂ _ _ ih₁ ih₂ => exact Submodule.add_mem _ ih₁ ih₂
      | smul a f₁ _ ih₁ => exact Submodule.smul_mem _ a ih₁
    exact hspan_sub f hfRM

/-- Linear independence of the rows of `rmGeneratorMatrix F r m`. -/
theorem linearIndependent_rmGeneratorMatrix_row (r m : ℕ) :
    LinearIndependent F (rmGeneratorMatrix F r m).row := by
  let q := Fintype.card F
  let L := rmExponentsList q r m
  let emb : Fin L.length → {i // i ∈ reducedExponentsLE q (r : ℤ) m} :=
    fun row ↦ ⟨L[row], mem_reducedExponentsLE_of_mem_rmExponentsList Fintype.card_pos
      (List.getElem_mem row.2)⟩
  have hemb_inj : Function.Injective emb := by
    intro a b hab
    have hval : L[a.1] = L[b.1] := congrArg Subtype.val hab
    exact Fin.ext ((List.Nodup.getElem_inj_iff (nodup_rmExponentsList q r m)).mp hval)
  have hcomp : (rmGeneratorMatrix F r m).row =
      (LinearMap.funLeft F F (vecEquivFin F m)) ∘
        (fun i : {i // i ∈ reducedExponentsLE q (r : ℤ) m} ↦ monomialFun F i.1) ∘ emb := by
    ext row col
    rfl
  rw [hcomp]
  have hli0 : LinearIndependent F
      (fun i : {i // i ∈ reducedExponentsLE q (r : ℤ) m} ↦ monomialFun F i.1) := by
    have hcoe : (fun i : {i // i ∈ reducedExponentsLE q (r : ℤ) m} ↦ monomialFun F i.1) =
        (reedMullerCode F (r : ℤ) m).subtype ∘ (reedMullerCodeBasis F (r : ℤ) m) := by
      ext i x
      simp
    rw [hcoe]
    exact (reedMullerCodeBasis F (r : ℤ) m).linearIndependent.map'
      (reedMullerCode F (r : ℤ) m).subtype (reedMullerCode F (r : ℤ) m).ker_subtype
  have hli1 := hli0.map' (LinearEquiv.funCongrLeft F F (vecEquivFin F m)).toLinearMap
    (LinearEquiv.ker _)
  exact hli1.comp emb hemb_inj

/-- Row index in `rmExponentsList q r (m + 1)` corresponding to block `idx` and sub-row `row'`. -/
def rmBlockRow (q r m idx : ℕ) (hidx : idx < min r (q - 1) + 1)
    (row' : Fin (rmExponentsList q (r - (min r (q - 1) - idx)) m).length) :
    Fin (rmExponentsList q r (m + 1)).length :=
  let d := min r (q - 1) - idx
  have hmem : Fin.snoc ((rmExponentsList q (r - d) m)[row']) d ∈ rmExponentsList q r (m + 1) :=
    mem_rmExponentsList_snoc hidx (List.getElem_mem row'.2)
  ⟨(rmExponentsList q r (m + 1)).idxOf (Fin.snoc ((rmExponentsList q (r - d) m)[row']) d),
    List.idxOf_lt_length_iff.mpr hmem⟩

/-- Exponent tuple at `rmBlockRow q r m idx hidx row'`. -/
theorem rmExponentsList_rmBlockRow (q r m idx : ℕ) (hidx : idx < min r (q - 1) + 1)
    (row' : Fin (rmExponentsList q (r - (min r (q - 1) - idx)) m).length) :
    (rmExponentsList q r (m + 1))[rmBlockRow q r m idx hidx row'] =
      Fin.snoc ((rmExponentsList q (r - (min r (q - 1) - idx)) m)[row'])
        (min r (q - 1) - idx) :=
  List.getElem_idxOf _

/-- Underlying list index of `rmBlockRow q r m idx hidx row'`. -/
theorem rmBlockRow_val_def (q r m idx : ℕ) (hidx : idx < min r (q - 1) + 1)
    (row' : Fin (rmExponentsList q (r - (min r (q - 1) - idx)) m).length) :
    (rmBlockRow q r m idx hidx row').1 =
      (rmExponentsList q r (m + 1)).idxOf
        (Fin.snoc ((rmExponentsList q (r - (min r (q - 1) - idx)) m)[row'])
          (min r (q - 1) - idx)) := by
  dsimp only [rmBlockRow]

/-- Column index in `Fin (q ^ (m + 1))` corresponding to block column `c` and sub-column `j'`. -/
def rmBlockCol (q m : ℕ) (c : Fin q) (j' : Fin (q ^ m)) : Fin (q ^ (m + 1)) :=
  (finCongr (by rw [pow_succ, mul_comm])).symm (finProdFinEquiv (c, j'))

/-- Equation lemma for `rmExponentsList q r 0`. -/
theorem rmExponentsList_zero_vars (q r : ℕ) :
    rmExponentsList q r 0 = [fun i ↦ i.elim0] := by
  dsimp only [rmExponentsList]

/-- Equation lemma for `rmExponentsList q r (m + 1)`. -/
theorem rmExponentsList_succ_vars (q r m : ℕ) :
    rmExponentsList q r (m + 1) =
      let w := min r (q - 1)
      ((List.range (w + 1)).map fun idx ↦
        let d := w - idx
        (rmExponentsList q (r - d) m).map fun e' ↦ Fin.snoc e' d).flatten := by
  dsimp only [rmExponentsList]

/-- Unfolding lemma for `rmBlockCol`. -/
theorem rmBlockCol_apply (q m : ℕ) (c : Fin q) (j' : Fin (q ^ m)) :
    rmBlockCol q m c j' =
      (finCongr (by rw [pow_succ, mul_comm])).symm (finProdFinEquiv (c, j')) := by
  dsimp only [rmBlockCol]

/-- Linear index value of `rmBlockCol q m c j'`. -/
theorem rmBlockCol_val (q m : ℕ) (c : Fin q) (j' : Fin (q ^ m)) :
    (rmBlockCol q m c j').1 = c.1 * q ^ m + j'.1 := by
  simp only [rmBlockCol, finProdFinEquiv, Equiv.coe_fn_mk, finCongr_symm, finCongr_apply,
    Fin.val_cast]
  have hmul : c.1 * q ^ m = q ^ m * c.1 := Nat.mul_comm _ _
  omega

/-- Every column in `Fin (q ^ (m + 1))` decomposes uniquely as `rmBlockCol q m c j'`. -/
theorem exists_rmBlockCol (q m : ℕ) (col : Fin (q ^ (m + 1))) :
    ∃ (c : Fin q) (j' : Fin (q ^ m)), col = rmBlockCol q m c j' := by
  have hpow_eq : q ^ (m + 1) = q * q ^ m := by rw [pow_succ, mul_comm]
  let p : Fin q × Fin (q ^ m) := finProdFinEquiv.symm ((finCongr hpow_eq) col)
  refine ⟨p.1, p.2, ?_⟩
  simp only [rmBlockCol, p, Prod.mk.eta, Equiv.apply_symm_apply, Equiv.symm_apply_apply]

/-- **Theorem 9 (`rmGeneratorMatrix_block_apply`)**: In `rmGeneratorMatrix F r (m + 1)`, the
$(d, c)$-block entry (for $d = \min(r, q - 1) - \mathrm{idx}$ and block column
$c \in \mathrm{Fin}\, q$) equals $\alpha_c^d \cdot G_{r - d, m}$. -/
theorem rmGeneratorMatrix_block_apply (r m : ℕ) (idx : ℕ)
    (hidx : idx < min r (Fintype.card F - 1) + 1)
    (row' :
      Fin (rmExponentsList (Fintype.card F) (r - (min r (Fintype.card F - 1) - idx)) m).length)
    (c : Fin (Fintype.card F)) (j' : Fin (Fintype.card F ^ m)) :
    let q := Fintype.card F
    let d := min r (q - 1) - idx
    have hmem :
        Fin.snoc ((rmExponentsList q (r - d) m)[row']) d ∈ rmExponentsList q r (m + 1) :=
      mem_rmExponentsList_snoc hidx (List.getElem_mem row'.2)
    let row : Fin (rmExponentsList q r (m + 1)).length :=
      ⟨(rmExponentsList q r (m + 1)).idxOf (Fin.snoc ((rmExponentsList q (r - d) m)[row']) d),
        List.idxOf_lt_length_iff.mpr hmem⟩
    let col : Fin (q ^ (m + 1)) :=
      (finCongr (by rw [pow_succ, mul_comm])).symm (finProdFinEquiv (c, j'))
    rmGeneratorMatrix F r (m + 1) row col =
      (fieldEquivFin F c) ^ d * rmGeneratorMatrix F (r - d) m row' j' := by
  intro q d _ _ _
  have hrow_eq := rmExponentsList_rmBlockRow q r m idx hidx row'
  have hcol_eq : vecEquivFin F (m + 1) (rmBlockCol q m c j') =
      Fin.snoc (vecEquivFin F m j') (fieldEquivFin F c) :=
    vecEquivFin_succ_block F m c j'
  change rmGeneratorMatrix F r (m + 1) (rmBlockRow q r m idx hidx row') (rmBlockCol q m c j') = _
  simp only [rmGeneratorMatrix, Matrix.of_apply, hcol_eq, monomialFun_apply,
    Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, hrow_eq, mul_comm, q]
  rfl

private def rmExponentsSublist (q r m k : ℕ) : List (Fin (m + 1) → ℕ) :=
  ((List.range k).map fun idx ↦
    let d := min r (q - 1) - idx
    (rmExponentsList q (r - d) m).map fun e' ↦ Fin.snoc e' d).flatten

private lemma rmExponentsSublist_last_le_of_lt {q r m : ℕ} :
    ∀ (k : ℕ) (i₁ i₂ : Fin (rmExponentsSublist q r m k).length),
      i₁ < i₂ →
      (rmExponentsSublist q r m k)[i₂] (Fin.last m) ≤
        (rmExponentsSublist q r m k)[i₁] (Fin.last m)
  | 0, i₁, _, _ => by
      exfalso
      have hi := i₁.2
      simp [rmExponentsSublist] at hi
  | k + 1, i₁, i₂, hi12 => by
      let w := min r (q - 1)
      set A := rmExponentsSublist q r m k
      set B : List (Fin (m + 1) → ℕ) :=
        (rmExponentsList q (r - (w - k)) m).map fun e' : Fin m → ℕ ↦ Fin.snoc e' (w - k)
      have hsub_eq : rmExponentsSublist q r m (k + 1) = A ++ B := by
        simp [rmExponentsSublist, List.range_succ, A, B, w]
      have hi1' : i₁.1 < (A ++ B).length := hsub_eq ▸ i₁.2
      have hi2' : i₂.1 < (A ++ B).length := hsub_eq ▸ i₂.2
      have hget1 : (rmExponentsSublist q r m (k + 1))[i₁] = (A ++ B)[i₁.1]'hi1' := by
        simp [hsub_eq]
      have hget2 : (rmExponentsSublist q r m (k + 1))[i₂] = (A ++ B)[i₂.1]'hi2' := by
        simp [hsub_eq]
      rw [hget1, hget2]
      by_cases h1A : i₁.1 < A.length
      · rw [List.getElem_append_left h1A]
        by_cases h2A : i₂.1 < A.length
        · rw [List.getElem_append_left h2A]
          exact rmExponentsSublist_last_le_of_lt k ⟨i₁.1, h1A⟩ ⟨i₂.1, h2A⟩ hi12
        · have hi2B : i₂.1 - A.length < B.length := by
            rw [List.length_append] at hi2'
            omega
          rw [List.getElem_append_right (by omega)]
          have hB_last : B[i₂.1 - A.length] (Fin.last m) = w - k := by
            have hmB : B[i₂.1 - A.length] ∈ B := List.getElem_mem hi2B
            rcases List.mem_map.mp hmB with ⟨e', _, heqB⟩
            simp [← heqB]
          have hA_last : ∀ x ∈ A, w - k ≤ x (Fin.last m) := by
            intro x hxA
            dsimp only [A, rmExponentsSublist] at hxA
            rcases List.mem_flatten.mp hxA with ⟨_, hsub_mem, hx_sub⟩
            rcases List.mem_map.mp hsub_mem with ⟨idx, hidx, rfl⟩
            rw [List.mem_range] at hidx
            rcases List.mem_map.mp hx_sub with ⟨e', _, rfl⟩
            simp only [Fin.snoc_last]
            omega
          rw [hB_last]
          exact hA_last _ (List.getElem_mem h1A)
      · have h2A : ¬i₂.1 < A.length := by
          have := Fin.lt_def.mp hi12
          omega
        have hi1B : i₁.1 - A.length < B.length := by
          rw [List.length_append] at hi1'
          omega
        have hi2B : i₂.1 - A.length < B.length := by
          rw [List.length_append] at hi2'
          omega
        rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        have hm1 : B[i₁.1 - A.length] ∈ B := List.getElem_mem hi1B
        have hm2 : B[i₂.1 - A.length] ∈ B := List.getElem_mem hi2B
        rcases List.mem_map.mp hm1 with ⟨e₁', _, he1⟩
        rcases List.mem_map.mp hm2 with ⟨e₂', _, he2⟩
        simp [← he1, ← he2]

private noncomputable def rmReductionMatrix (r m : ℕ) :
    Matrix (Fin (rmExponentsList (Fintype.card F) r (m + 1)).length)
      (Fin (rmExponentsList (Fintype.card F) r (m + 1)).length) F :=
  let L := rmExponentsList (Fintype.card F) r (m + 1)
  Matrix.of fun row₁ row₂ ↦
    let e₁ := L[row₁]
    let e₂ := L[row₂]
    let d₁ := e₁ (Fin.last m)
    let d₂ := e₂ (Fin.last m)
    if (fun j : Fin m ↦ e₁ j.castSucc) = (fun j : Fin m ↦ e₂ j.castSucc) then
      if d₂ ≤ d₁ then (rmNewtonPoly F d₁).coeff d₂ else 0
    else 0

private lemma rmReductionMatrix_isUnit_det (r m : ℕ) :
    IsUnit (rmReductionMatrix F r m).det := by
  let q := Fintype.card F
  let w := min r (q - 1)
  let L := rmExponentsList q r (m + 1)
  have hU_tri : ∀ row₁ row₂ : Fin L.length,
      row₂ < row₁ → rmReductionMatrix F r m row₁ row₂ = 0 := by
    intro row₁ row₂ hlt
    dsimp [rmReductionMatrix]
    split_ifs with hpref hle
    · exfalso
      rcases eq_or_lt_of_le hle with heq | hlt_d
      · have he_eq : L[row₁] = L[row₂] := by
          ext j
          exact Fin.lastCases heq.symm (fun k ↦ congrFun hpref k) j
        have hrow_eq : row₁ = row₂ :=
          Fin.ext ((List.Nodup.getElem_inj_iff (nodup_rmExponentsList q r (m + 1))).mp he_eq)
        omega
      · have hL_eq : L = rmExponentsSublist q r m (w + 1) := rfl
        have h := rmExponentsSublist_last_le_of_lt (q := q) (r := r) (m := m) (w + 1)
          (row₂.cast (congrArg List.length hL_eq))
          (row₁.cast (congrArg List.length hL_eq))
          (Fin.lt_def.mpr hlt)
        exact absurd (show L[row₁] (Fin.last m) ≤ L[row₂] (Fin.last m) from h)
          (not_le_of_gt hlt_d)
    · rfl
    · rfl
  have hU_diag : ∀ row : Fin L.length, rmReductionMatrix F r m row row = 1 := by
    intro row
    dsimp [rmReductionMatrix]
    simp only [le_refl, ↓reduceIte]
    have hdeg := (natDegree_rmNewtonPoly F (L[row] (Fin.last m))).symm
    have hm := (rmNewtonPoly_monic F (L[row] (Fin.last m))).leadingCoeff
    rwa [Polynomial.leadingCoeff, ← hdeg] at hm
  have htri : (rmReductionMatrix F r m)ᵀ.IsLowerTriangular := fun i j hij ↦ hU_tri j i hij
  rw [← Matrix.det_transpose (rmReductionMatrix F r m),
    Matrix.det_of_isLowerTriangular (rmReductionMatrix F r m)ᵀ htri]
  have hprod : ∏ i : Fin L.length, (rmReductionMatrix F r m)ᵀ i i = 1 :=
    Finset.prod_eq_one fun i _ ↦ hU_diag i
  rw [hprod]
  exact isUnit_one

/-- **Theorem 10 (`exists_blockLowerTriangular_rowReduction`)**: Left multiplication by a unit
upper-triangular row-operation matrix $U$ (obtained via the Newton polynomials `rmNewtonPoly F d`)
reduces $G_{r, m+1}$ to block lower-triangular form: in block row
$d = \min(r, q - 1) - \mathrm{idx}$ and block column $c \in \mathrm{Fin}\, q$, the reduced matrix
has $(d, c)$-block $P_d(\alpha_c) \cdot G_{r - d, m}$, which vanishes for $c > q - 1 - d$ and is
nonzero-scaled for $c \le q - 1 - d$. -/
theorem exists_blockLowerTriangular_rowReduction (r m : ℕ) :
    let q := Fintype.card F
    let w := min r (q - 1)
    ∃ U : Matrix (Fin (rmExponentsList q r (m + 1)).length)
        (Fin (rmExponentsList q r (m + 1)).length) F,
      IsUnit U.det ∧
      ∀ (idx : ℕ) (hidx : idx < w + 1)
        (row' : Fin (rmExponentsList q (r - (w - idx)) m).length)
        (c : Fin q) (j' : Fin (q ^ m)),
        let d := w - idx
        have hmem : Fin.snoc ((rmExponentsList q (r - d) m)[row']) d ∈
            rmExponentsList q r (m + 1) :=
          mem_rmExponentsList_snoc hidx (List.getElem_mem row'.2)
        let row : Fin (rmExponentsList q r (m + 1)).length :=
          ⟨(rmExponentsList q r (m + 1)).idxOf
              (Fin.snoc ((rmExponentsList q (r - d) m)[row']) d),
            List.idxOf_lt_length_iff.mpr hmem⟩
        let col : Fin (q ^ (m + 1)) :=
          (finCongr (by rw [pow_succ, mul_comm])).symm (finProdFinEquiv (c, j'))
        (U * rmGeneratorMatrix F r (m + 1)) row col =
          (rmNewtonPoly F d).eval (fieldEquivFin F c) * rmGeneratorMatrix F (r - d) m row' j' ∧
          (q - 1 - d < c.1 → (rmNewtonPoly F d).eval (fieldEquivFin F c) = 0) ∧
          (c.1 ≤ q - 1 - d → (rmNewtonPoly F d).eval (fieldEquivFin F c) ≠ 0) := by
  intro q w
  let L := rmExponentsList q r (m + 1)
  have hw_lt_q : w < q := by
    have : w ≤ q - 1 := Nat.min_le_right r (q - 1)
    have : 0 < q := Fintype.card_pos
    omega
  refine ⟨rmReductionMatrix F r m, rmReductionMatrix_isUnit_det F r m, ?_⟩
  intro idx hidx row' c j' d hmem row col
  have hrow_eq : L[row] = Fin.snoc ((rmExponentsList q (r - d) m)[row']) d :=
    List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hmem)
  have hd_lt_q : d < q := by
    dsimp [d]
    omega
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.mul_apply]
    let embRow : Fin (d + 1) → Fin L.length := fun s ↦
      have hmem_s :
          Fin.snoc ((rmExponentsList q (r - d) m)[row']) s.1 ∈ rmExponentsList q r (m + 1) := by
        have hr_le : r - d ≤ r - s.1 := by omega
        have he'_s : (rmExponentsList q (r - d) m)[row'] ∈ rmExponentsList q (r - s.1) m :=
          mem_rmExponentsList_of_le hr_le (List.getElem_mem row'.2)
        have hws : w - (w - s.1) = s.1 := by omega
        have hm := mem_rmExponentsList_snoc (q := q) (r := r) (idx := w - s.1) (by omega)
          (hws ▸ he'_s)
        rwa [hws] at hm
      ⟨L.idxOf (Fin.snoc ((rmExponentsList q (r - d) m)[row']) s.1),
        List.idxOf_lt_length_iff.mpr hmem_s⟩
    have hemb_get : ∀ s : Fin (d + 1),
        L[embRow s] = Fin.snoc ((rmExponentsList q (r - d) m)[row']) s.1 := fun s ↦
      List.getElem_idxOf _
    have hemb_inj : Function.Injective embRow := by
      intro s₁ s₂ hs
      have h1 := congrFun (congrArg (fun r₀ : Fin L.length ↦ L[r₀]) hs) (Fin.last m)
      rw [hemb_get s₁, hemb_get s₂, Fin.snoc_last, Fin.snoc_last] at h1
      exact Fin.ext h1
    have hsum_supp :
        (∑ row₂ : Fin L.length,
            rmReductionMatrix F r m row row₂ * rmGeneratorMatrix F r (m + 1) row₂ col) =
          ∑ s : Fin (d + 1),
            rmReductionMatrix F r m row (embRow s) *
              rmGeneratorMatrix F r (m + 1) (embRow s) col := by
      rw [← Finset.sum_image
        (f := fun row₂ ↦
          rmReductionMatrix F r m row row₂ * rmGeneratorMatrix F r (m + 1) row₂ col)
        (g := embRow) (fun _ _ _ _ h ↦ hemb_inj h)]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun row₂ _ hnot ↦ ?_
      rw [Finset.mem_image] at hnot
      push Not at hnot
      have hU0 : rmReductionMatrix F r m row row₂ = 0 := by
        dsimp [rmReductionMatrix]
        have hr0 : (fun j : Fin m ↦ L[row] j.castSucc) = (rmExponentsList q (r - d) m)[row'] := by
          ext j; simp [hrow_eq]
        have hr1 : L[row] (Fin.last m) = d := by simp [hrow_eq]
        change (if (fun j : Fin m ↦ L[row] j.castSucc) = (fun j : Fin m ↦ L[row₂] j.castSucc) then
          if L[row₂] (Fin.last m) ≤ L[row] (Fin.last m) then
            (rmNewtonPoly F (L[row] (Fin.last m))).coeff (L[row₂] (Fin.last m))
          else 0 else 0) = 0
        rw [hr0, hr1]
        split_ifs with hpref hle
        · exfalso
          let s : Fin (d + 1) := ⟨L[row₂] (Fin.last m), Nat.lt_succ_of_le hle⟩
          refine hnot s (Finset.mem_univ s) ?_
          have heq_e : L[embRow s] = L[row₂] := by
            rw [hemb_get s]
            ext j
            refine Fin.lastCases (by simp [s]) (fun k ↦ by simpa using congrFun hpref k) j
          exact Fin.ext ((List.Nodup.getElem_inj_iff (nodup_rmExponentsList q r (m + 1))).mp heq_e)
        · rfl
        · rfl
      rw [hU0, zero_mul]
    rw [hsum_supp]
    have hcol_eq : vecEquivFin F (m + 1) col =
        Fin.snoc (vecEquivFin F m j') (fieldEquivFin F c) :=
      vecEquivFin_succ_block F m c j'
    have hterm : ∀ s : Fin (d + 1),
        rmReductionMatrix F r m row (embRow s) *
            rmGeneratorMatrix F r (m + 1) (embRow s) col =
          ((rmNewtonPoly F d).coeff s.1 * (fieldEquivFin F c) ^ s.1) *
            rmGeneratorMatrix F (r - d) m row' j' := by
      intro s
      have hU_val : rmReductionMatrix F r m row (embRow s) = (rmNewtonPoly F d).coeff s.1 := by
        dsimp [rmReductionMatrix]
        have hr_get : L[row] = Fin.snoc ((rmExponentsList q (r - d) m)[row']) d := hrow_eq
        have he_get : L[embRow s] = Fin.snoc ((rmExponentsList q (r - d) m)[row']) s.1 :=
          hemb_get s
        change (if (fun j : Fin m ↦ L[row] j.castSucc) = (fun j : Fin m ↦ L[embRow s] j.castSucc)
            then if L[embRow s] (Fin.last m) ≤ L[row] (Fin.last m) then
              (rmNewtonPoly F (L[row] (Fin.last m))).coeff (L[embRow s] (Fin.last m)) else 0
            else 0) = (rmNewtonPoly F d).coeff s.1
        rw [hr_get, he_get]
        simp [Nat.le_of_lt_succ s.2]
      have hG_val : rmGeneratorMatrix F r (m + 1) (embRow s) col =
          (fieldEquivFin F c) ^ s.1 * rmGeneratorMatrix F (r - d) m row' j' := by
        have he_get : (rmExponentsList q r (m + 1))[embRow s] =
            Fin.snoc ((rmExponentsList q (r - d) m)[row']) s.1 := hemb_get s
        change monomialFun F ((rmExponentsList q r (m + 1))[embRow s])
            (vecEquivFin F (m + 1) col) =
          (fieldEquivFin F c) ^ s.1 *
            monomialFun F ((rmExponentsList q (r - d) m)[row']) (vecEquivFin F m j')
        rw [hcol_eq, he_get, monomialFun_apply, monomialFun_apply, Fin.prod_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, mul_comm]
      rw [hU_val, hG_val]
      ring
    simp_rw [hterm, ← Finset.sum_mul]
    congr 1
    rw [Polynomial.eval_eq_sum_range, natDegree_rmNewtonPoly F d, ← Fin.sum_univ_eq_sum_range]
  · intro hc_gt
    by_contra hne
    have hle := (eval_rmNewtonPoly_ne_zero_iff F hd_lt_q c).mp hne
    omega
  · intro hc_le
    exact (eval_rmNewtonPoly_ne_zero_iff F hd_lt_q c).mpr hc_le

end ReedMullerGeneratorMatrix

section RecursiveChainedMatrix

variable (F : Type*) [Field F] [Fintype F]

/-- Recursive construction $\Gamma(G_{r,m})$ of Section 4.1 (`\label{theorem:RMqChainedMatrix}`)
with the Newton scalar multipliers `rmNewtonPoly F d` from Theorem 10 preserved:
* For $m = 0$: the $1 \times 1$ all-ones matrix $[1]$;
* For $m + 1$: block lower-triangular matrix with block rows ordered from $d = w$ (top) down to
  $d = 0$ (bottom) ($w = \min(r, q - 1)$) and block columns $c = 0, \ldots, q - 1$, where the
  $(d, c)$-block equals `(rmNewtonPoly F d).eval (fieldEquivFin F c) • Γ(G_{r - d, m})`
  (vanishing identically for $c > q - 1 - d$ and reducing to `1` for $q = 2$). -/
noncomputable def rmChainedGeneratorMatrix : ∀ (r m : ℕ),
    Matrix (Fin (rmExponentsList (Fintype.card F) r m).length) (Fin (Fintype.card F ^ m)) F
  | _, 0 => Matrix.of fun _ _ ↦ 1
  | r, m + 1 =>
      let q := Fintype.card F
      Matrix.of fun row col ↦
        let e := (rmExponentsList q r (m + 1))[row]
        let d := e (Fin.last m)
        let e' : Fin m → ℕ := fun j ↦ e j.castSucc
        let c := (finProdFinEquiv.symm ((finCongr (by rw [pow_succ, mul_comm])) col)).1
        let j' := (finProdFinEquiv.symm ((finCongr (by rw [pow_succ, mul_comm])) col)).2
        if he' : e' ∈ rmExponentsList q (r - d) m then
          let row' : Fin (rmExponentsList q (r - d) m).length :=
            ⟨(rmExponentsList q (r - d) m).idxOf e', List.idxOf_lt_length_iff.mpr he'⟩
          (rmNewtonPoly F d).eval (fieldEquivFin F c) *
            rmChainedGeneratorMatrix (r - d) m row' j'
        else 0

/-- Block evaluation formula for `rmChainedGeneratorMatrix F r (m + 1)` at block row
$d = \min(r, q - 1) - \mathrm{idx}$ and block column $c \in \mathrm{Fin}\, q$. -/
theorem rmChainedGeneratorMatrix_block_apply (r m : ℕ) (idx : ℕ)
    (hidx : idx < min r (Fintype.card F - 1) + 1)
    (row' :
      Fin (rmExponentsList (Fintype.card F) (r - (min r (Fintype.card F - 1) - idx)) m).length)
    (c : Fin (Fintype.card F)) (j' : Fin (Fintype.card F ^ m)) :
    let q := Fintype.card F
    let d := min r (q - 1) - idx
    have hmem :
        Fin.snoc ((rmExponentsList q (r - d) m)[row']) d ∈ rmExponentsList q r (m + 1) :=
      mem_rmExponentsList_snoc hidx (List.getElem_mem row'.2)
    let row : Fin (rmExponentsList q r (m + 1)).length :=
      ⟨(rmExponentsList q r (m + 1)).idxOf (Fin.snoc ((rmExponentsList q (r - d) m)[row']) d),
        List.idxOf_lt_length_iff.mpr hmem⟩
    let col : Fin (q ^ (m + 1)) :=
      (finCongr (by rw [pow_succ, mul_comm])).symm (finProdFinEquiv (c, j'))
    rmChainedGeneratorMatrix F r (m + 1) row col =
      (rmNewtonPoly F d).eval (fieldEquivFin F c) *
        rmChainedGeneratorMatrix F (r - d) m row' j' := by
  intro q d _ _ _
  have hrow_eq := rmExponentsList_rmBlockRow q r m idx hidx row'
  have hcol_pair : finProdFinEquiv.symm
      ((finCongr (by rw [pow_succ, mul_comm])) (rmBlockCol q m c j')) = (c, j') := by
    simp [rmBlockCol]
  change rmChainedGeneratorMatrix F r (m + 1)
    (rmBlockRow q r m idx hidx row') (rmBlockCol q m c j') = _
  dsimp only [rmChainedGeneratorMatrix, Matrix.of_apply]
  rw [hcol_pair]
  have hd_last :
      (rmExponentsList q r (m + 1))[rmBlockRow q r m idx hidx row'] (Fin.last m) = d := by
    simp [hrow_eq, d]
  have he'_eq : (fun j : Fin m ↦
      (rmExponentsList q r (m + 1))[rmBlockRow q r m idx hidx row'] j.castSucc) =
      (rmExponentsList q (r - d) m)[row'] := by
    ext j; simp [hrow_eq, d]
  have he' : (fun j : Fin m ↦
      (rmExponentsList q r (m + 1))[rmBlockRow q r m idx hidx row'] j.castSucc) ∈
      rmExponentsList q
        (r - (rmExponentsList q r (m + 1))[rmBlockRow q r m idx hidx row'] (Fin.last m)) m := by
    rw [hd_last, he'_eq]
    exact List.getElem_mem row'.2
  split_ifs with he_pos
  · have hgen : ∀ (d' : ℕ) (hd' : d' = d)
        (he'' : (fun j : Fin m ↦
            (rmExponentsList q r (m + 1))[rmBlockRow q r m idx hidx row'] j.castSucc) ∈
          rmExponentsList q (r - d') m),
        (rmNewtonPoly F d').eval (fieldEquivFin F c) *
          rmChainedGeneratorMatrix F (r - d') m
            ⟨(rmExponentsList q (r - d') m).idxOf (fun j : Fin m ↦
                (rmExponentsList q r (m + 1))[rmBlockRow q r m idx hidx row'] j.castSucc),
              List.idxOf_lt_length_iff.mpr he''⟩ j' =
        (rmNewtonPoly F d).eval (fieldEquivFin F c) *
          rmChainedGeneratorMatrix F (r - d) m row' j' := by
      rintro d' rfl he''
      congr 2
      refine Fin.ext ?_
      dsimp only
      rw [he'_eq]
      exact idxOf_getElem_of_nodup (nodup_rmExponentsList q (r - d) m) row'
    exact hgen _ hd_last he_pos
  · exact absurd he' he_pos

/-- Clean `rmBlockRow`/`rmBlockCol` form of `rmChainedGeneratorMatrix_block_apply`. -/
theorem rmChainedGeneratorMatrix_block_apply_row_col (r m : ℕ) (idx : ℕ)
    (hidx : idx < min r (Fintype.card F - 1) + 1)
    (row' :
      Fin (rmExponentsList (Fintype.card F) (r - (min r (Fintype.card F - 1) - idx)) m).length)
    (c : Fin (Fintype.card F)) (j' : Fin (Fintype.card F ^ m)) :
    rmChainedGeneratorMatrix F r (m + 1)
        (rmBlockRow (Fintype.card F) r m idx hidx row')
        (rmBlockCol (Fintype.card F) m c j') =
      (rmNewtonPoly F (min r (Fintype.card F - 1) - idx)).eval (fieldEquivFin F c) *
        rmChainedGeneratorMatrix F (r - (min r (Fintype.card F - 1) - idx)) m row' j' := by
  have hblk := rmChainedGeneratorMatrix_block_apply F r m idx hidx row' c j'
  dsimp only at hblk
  exact hblk

/-- In the binary case (`Fintype.card F = 2`), `rmChainedGeneratorMatrix F r (m + 1)` has
the exact unscaled `(Γ(G_{r-w, m}), 0; Γ(G_{r, m}), Γ(G_{r, m}))` block form of Theorem 11. -/
theorem rmChainedGeneratorMatrix_binary_block_apply (hq : Fintype.card F = 2)
    (r m : ℕ) (idx : ℕ) (hidx : idx < min r (Fintype.card F - 1) + 1)
    (row' :
      Fin (rmExponentsList (Fintype.card F) (r - (min r (Fintype.card F - 1) - idx)) m).length)
    (c : Fin (Fintype.card F)) (j' : Fin (Fintype.card F ^ m)) :
    let d := min r (Fintype.card F - 1) - idx
    rmChainedGeneratorMatrix F r (m + 1)
        (rmBlockRow (Fintype.card F) r m idx hidx row')
        (rmBlockCol (Fintype.card F) m c j') =
      if c.1 ≤ 1 - d then rmChainedGeneratorMatrix F (r - d) m row' j' else 0 := by
  let q := Fintype.card F
  intro d
  have hblk := rmChainedGeneratorMatrix_block_apply F r m idx hidx row' c j'
  dsimp only at hblk
  change rmChainedGeneratorMatrix F r (m + 1)
    (rmBlockRow q r m idx hidx row') (rmBlockCol q m c j') = _ at hblk ⊢
  rw [hblk]
  have hd_le : min r (q - 1) - idx ≤ 1 := by
    have : min r (q - 1) ≤ q - 1 := Nat.min_le_right r (q - 1)
    omega
  split_ifs with hc
  · rw [eval_rmNewtonPoly_binary F hq hd_le hc, one_mul]
  · have hzero : (rmNewtonPoly F (min r (q - 1) - idx)).eval (fieldEquivFin F c) = 0 := by
      by_contra hne
      have hle := (eval_rmNewtonPoly_ne_zero_iff F (by omega : min r (q - 1) - idx < q) c).mp hne
      omega
    rw [hzero, zero_mul]

/-- Explicit tensor-product entry formula for `rmChainedGeneratorMatrix F r m`: row `e` evaluated at
`col` equals `∏ i : Fin m, (rmNewtonPoly F (e i)).eval (vecEquivFin F m col i)`. -/
theorem rmChainedGeneratorMatrix_apply :
    ∀ (r m : ℕ) (row : Fin (rmExponentsList (Fintype.card F) r m).length)
      (col : Fin (Fintype.card F ^ m)),
      rmChainedGeneratorMatrix F r m row col =
        ∏ i : Fin m, (rmNewtonPoly F ((rmExponentsList (Fintype.card F) r m)[row] i)).eval
          (vecEquivFin F m col i)
  | _, 0, _, _ => by
      simp [rmChainedGeneratorMatrix]
      rfl
  | r, m + 1, row, col => by
      let q := Fintype.card F
      let w := min r (q - 1)
      let e := (rmExponentsList q r (m + 1))[row]
      let d := e (Fin.last m)
      have he_mem := mem_reducedExponentsLE_of_mem_rmExponentsList Fintype.card_pos
        (List.getElem_mem row.2)
      rw [mem_reducedExponentsLE_iff] at he_mem
      have hd_le_w : d ≤ w := by
        have hsum : e (Fin.last m) ≤ ∑ j : Fin (m + 1), e j :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (Fin.last m))
        have hsum_r : ∑ j : Fin (m + 1), e j ≤ r := by
          have h2 : (∑ j : Fin (m + 1), (e j : ℤ)) ≤ (r : ℤ) := he_mem.2
          exact_mod_cast h2
        have hlt : e (Fin.last m) < q := he_mem.1 (Fin.last m)
        dsimp [w, d]
        omega
      let idx := w - d
      have hidx : idx < w + 1 := by omega
      have hd_eq : w - idx = d := by omega
      let e' : Fin m → ℕ := fun j ↦ e j.castSucc
      have he'_red : e' ∈ reducedExponentsLE q ((r - d : ℕ) : ℤ) m := by
        rw [mem_reducedExponentsLE_iff]
        refine ⟨fun j ↦ he_mem.1 j.castSucc, ?_⟩
        have h2 : (∑ j : Fin (m + 1), (e j : ℤ)) ≤ (r : ℤ) := he_mem.2
        have h2n : ∑ j : Fin (m + 1), e j ≤ r := by exact_mod_cast h2
        rw [Fin.sum_univ_castSucc] at h2n
        have hle : ∑ j : Fin m, e' j ≤ r - d := by
          dsimp [e', d]
          omega
        exact_mod_cast hle
      have he'_mem : e' ∈ rmExponentsList q (r - d) m :=
        mem_rmExponentsList_of_mem_reducedExponentsLE he'_red
      let row' : Fin (rmExponentsList q (r - (w - idx)) m).length :=
        ⟨(rmExponentsList q (r - (w - idx)) m).idxOf e',
          List.idxOf_lt_length_iff.mpr (hd_eq ▸ he'_mem)⟩
      have hpow_eq : Fintype.card F ^ (m + 1) = Fintype.card F * Fintype.card F ^ m := by
        rw [pow_succ, mul_comm]
      let p : Fin q × Fin (q ^ m) := finProdFinEquiv.symm ((finCongr hpow_eq) col)
      have hcol_repr : col = (finCongr hpow_eq).symm (finProdFinEquiv (p.1, p.2)) := by
        dsimp only [p]
        rw [Prod.mk.eta, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
      have hsnoc_e : Fin.snoc ((rmExponentsList q (r - (w - idx)) m)[row']) (w - idx) = e := by
        have hget : (rmExponentsList q (r - (w - idx)) m)[row'] = e' := List.getElem_idxOf _
        rw [hget, hd_eq]
        ext j
        refine Fin.lastCases (by simp [d]) (fun k ↦ by simp [e']) j
      have hmem :
          Fin.snoc ((rmExponentsList q (r - (w - idx)) m)[row']) (w - idx) ∈
            rmExponentsList q r (m + 1) := by
        rw [hsnoc_e]
        exact List.getElem_mem row.2
      have hrow_idx :
          (⟨(rmExponentsList q r (m + 1)).idxOf
              (Fin.snoc ((rmExponentsList q (r - (w - idx)) m)[row']) (w - idx)),
            List.idxOf_lt_length_iff.mpr hmem⟩ :
              Fin (rmExponentsList q r (m + 1)).length) = row := by
        refine Fin.ext ?_
        dsimp only
        rw [hsnoc_e]
        exact idxOf_getElem_of_nodup (nodup_rmExponentsList q r (m + 1)) row
      have hblk := rmChainedGeneratorMatrix_block_apply F r m idx hidx row' p.1 p.2
      dsimp only at hblk
      rw [hrow_idx] at hblk
      have hcol_eq' :
          (finCongr (by rw [pow_succ, mul_comm])).symm (finProdFinEquiv (p.1, p.2)) = col := by
        simp [hcol_repr]
      rw [hcol_eq'] at hblk
      rw [hblk, rmChainedGeneratorMatrix_apply (r - (w - idx)) m row' p.2]
      have hvec_eq : vecEquivFin F (m + 1) col =
          Fin.snoc (vecEquivFin F m p.2) (fieldEquivFin F p.1) := by
        conv_lhs => rw [hcol_repr]
        exact vecEquivFin_succ_block F m p.1 p.2
      rw [hvec_eq, Fin.prod_univ_castSucc, Fin.snoc_last, mul_comm]
      congr 1
      · refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hget : (rmExponentsList (Fintype.card F) (r - (w - idx)) m)[row'] = e' :=
          List.getElem_idxOf _
        have hej : (rmExponentsList (Fintype.card F) r (m + 1))[row] j.castSucc = e' j := by
          change e j.castSucc = e' j
          rw [← hsnoc_e, hget, Fin.snoc_castSucc]
        rw [hget, Fin.snoc_castSucc, hej]
      · congr 2

/-- Base case $r = 0$: `rmChainedGeneratorMatrix F 0 m` is the $1 \times q^m$ all-ones matrix. -/
theorem rmChainedGeneratorMatrix_zero (m : ℕ)
    (row : Fin (rmExponentsList (Fintype.card F) 0 m).length)
    (col : Fin (Fintype.card F ^ m)) :
    rmChainedGeneratorMatrix F 0 m row col = 1 := by
  rw [rmChainedGeneratorMatrix_apply]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  have hrow0 : (rmExponentsList (Fintype.card F) 0 m)[row] = fun _ ↦ 0 := by
    have hmem : (rmExponentsList (Fintype.card F) 0 m)[row] ∈
        ([fun _ ↦ 0] : List (Fin m → ℕ)) := by
      rw [← rmExponentsList_zero (Fintype.card F) Fintype.card_pos m]
      exact List.getElem_mem row.2
    exact List.mem_singleton.mp hmem
  simp [hrow0, rmNewtonPoly]

private lemma blockMatrix_row_mem_of_lift
    {r m : ℕ} {M₁ M₂ : ∀ r₀, Matrix (Fin (rmExponentsList (Fintype.card F) r₀ m).length)
      (Fin (Fintype.card F ^ m)) F}
    {N₁ N₂ : Matrix (Fin (rmExponentsList (Fintype.card F) r (m + 1)).length)
      (Fin (Fintype.card F ^ (m + 1))) F}
    (hspec₁ : ∀ (idx : ℕ) (hidx : idx < min r (Fintype.card F - 1) + 1)
      (r' : Fin (rmExponentsList (Fintype.card F)
        (r - (min r (Fintype.card F - 1) - idx)) m).length)
      (c : Fin (Fintype.card F)) (j' : Fin (Fintype.card F ^ m)),
      N₁ (rmBlockRow (Fintype.card F) r m idx hidx r') (rmBlockCol (Fintype.card F) m c j') =
        (rmNewtonPoly F (min r (Fintype.card F - 1) - idx)).eval (fieldEquivFin F c) *
          M₁ (r - (min r (Fintype.card F - 1) - idx)) r' j')
    (hspec₂ : ∀ (idx : ℕ) (hidx : idx < min r (Fintype.card F - 1) + 1)
      (r' : Fin (rmExponentsList (Fintype.card F)
        (r - (min r (Fintype.card F - 1) - idx)) m).length)
      (c : Fin (Fintype.card F)) (j' : Fin (Fintype.card F ^ m)),
      N₂ (rmBlockRow (Fintype.card F) r m idx hidx r') (rmBlockCol (Fintype.card F) m c j') =
        (rmNewtonPoly F (min r (Fintype.card F - 1) - idx)).eval (fieldEquivFin F c) *
          M₂ (r - (min r (Fintype.card F - 1) - idx)) r' j')
    (hih : ∀ (d : ℕ), (M₁ (r - d)).generatedBy ≤ (M₂ (r - d)).generatedBy) :
    N₁.generatedBy ≤ N₂.generatedBy := by
  let q := Fintype.card F
  let w := min r (q - 1)
  have hmkEmb_inj : ∀ (idx : ℕ) (hidx : idx < w + 1),
      Function.Injective (rmBlockRow q r m idx hidx) := by
    intro idx hidx r₁ r₂ hr
    have h1 := congrArg (fun r₀ : Fin (rmExponentsList q r (m + 1)).length ↦
      (rmExponentsList q r (m + 1))[r₀]) hr
    rw [rmExponentsList_rmBlockRow, rmExponentsList_rmBlockRow] at h1
    have h2 : (rmExponentsList q (r - (w - idx)) m)[r₁] =
        (rmExponentsList q (r - (w - idx)) m)[r₂] := by
      ext j; simpa using congrFun h1 j.castSucc
    exact Fin.ext ((List.Nodup.getElem_inj_iff
      (nodup_rmExponentsList q (r - (w - idx)) m)).mp h2)
  have hdecomp_row : ∀ row : Fin (rmExponentsList q r (m + 1)).length,
      ∃ (idx : ℕ) (hidx : idx < w + 1)
        (row' : Fin (rmExponentsList q (r - (w - idx)) m).length),
        row = rmBlockRow q r m idx hidx row' := by
    intro row
    let e := (rmExponentsList q r (m + 1))[row]
    have he_mem := mem_reducedExponentsLE_of_mem_rmExponentsList Fintype.card_pos
      (List.getElem_mem row.2)
    rw [mem_reducedExponentsLE_iff] at he_mem
    let d := e (Fin.last m)
    have hd_le_w : d ≤ w := by
      have hsum : e (Fin.last m) ≤ ∑ j : Fin (m + 1), e j :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (Fin.last m))
      have hsum_r : ∑ j : Fin (m + 1), e j ≤ r := by exact_mod_cast he_mem.2
      have hlt : e (Fin.last m) < q := he_mem.1 (Fin.last m)
      dsimp [w, d]; omega
    let idx := w - d
    have hidx : idx < w + 1 := by omega
    have hd_eq : w - idx = d := by omega
    let e' : Fin m → ℕ := fun j ↦ e j.castSucc
    have he'_mem : e' ∈ rmExponentsList q (r - (w - idx)) m := by
      refine mem_rmExponentsList_of_mem_reducedExponentsLE ?_
      rw [mem_reducedExponentsLE_iff]
      refine ⟨fun j ↦ he_mem.1 j.castSucc, ?_⟩
      have h2n : ∑ j : Fin (m + 1), e j ≤ r := by exact_mod_cast he_mem.2
      rw [Fin.sum_univ_castSucc] at h2n
      have hle : ∑ j : Fin m, e' j ≤ r - (w - idx) := by
        dsimp [e', d] at hd_eq ⊢; omega
      exact_mod_cast hle
    let row' : Fin (rmExponentsList q (r - (w - idx)) m).length :=
      ⟨(rmExponentsList q (r - (w - idx)) m).idxOf e', List.idxOf_lt_length_iff.mpr he'_mem⟩
    refine ⟨idx, hidx, row', Fin.ext ?_⟩
    have hsnoc : Fin.snoc ((rmExponentsList q (r - (w - idx)) m)[row']) (w - idx) = e := by
      have hget : (rmExponentsList q (r - (w - idx)) m)[row'] = e' := List.getElem_idxOf _
      rw [hget, hd_eq]
      ext j; refine Fin.lastCases (by simp [d]) (fun k ↦ by simp [e']) j
    dsimp only [rmBlockRow]
    rw [hsnoc]
    exact (idxOf_getElem_of_nodup (nodup_rmExponentsList q r (m + 1)) row).symm
  have hpow_eq : Fintype.card F ^ (m + 1) = Fintype.card F * Fintype.card F ^ m := by
    rw [pow_succ, mul_comm]
  rw [Matrix.generatedBy_le_iff]
  intro row
  obtain ⟨idx, hidx, row', rfl⟩ := hdecomp_row row
  let d := w - idx
  have hmem_m : (M₁ (r - d)).row row' ∈ (M₂ (r - d)).generatedBy :=
    hih d (Matrix.row_mem_generatedBy _ row')
  obtain ⟨a', ha'⟩ := Matrix.mem_generatedBy_iff.mp hmem_m
  rw [Matrix.mem_generatedBy_iff]
  let a : Fin (rmExponentsList q r (m + 1)).length → F := fun r₀ ↦
    if hpref : (fun j : Fin m ↦ (rmExponentsList q r (m + 1))[r₀] j.castSucc) ∈
        rmExponentsList q (r - d) m ∧
        (rmExponentsList q r (m + 1))[r₀] (Fin.last m) = d then
      a' ⟨(rmExponentsList q (r - d) m).idxOf _, List.idxOf_lt_length_iff.mpr hpref.1⟩
    else 0
  refine ⟨a, ?_⟩
  ext col
  let p : Fin q × Fin (q ^ m) := finProdFinEquiv.symm ((finCongr hpow_eq) col)
  have hcol_repr : col = rmBlockCol q m p.1 p.2 := by
    dsimp only [rmBlockCol, p]
    rw [Prod.mk.eta, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  rw [hcol_repr]
  change (a ᵥ* N₂) (rmBlockCol q m p.1 p.2) =
    N₁ (rmBlockRow q r m idx hidx row') (rmBlockCol q m p.1 p.2)
  rw [hspec₁ idx hidx row' p.1 p.2]
  change (∑ r₀ : Fin (rmExponentsList q r (m + 1)).length,
      a r₀ * N₂ r₀ (rmBlockCol q m p.1 p.2)) = _
  have hsum_eq :
      (∑ r₀ : Fin (rmExponentsList q r (m + 1)).length, a r₀ * N₂ r₀ (rmBlockCol q m p.1 p.2)) =
      ∑ r' : Fin (rmExponentsList q (r - d) m).length,
        a (rmBlockRow q r m idx hidx r') * N₂ (rmBlockRow q r m idx hidx r')
          (rmBlockCol q m p.1 p.2) := by
    rw [← Finset.sum_image
      (f := fun r₀ ↦ a r₀ * N₂ r₀ (rmBlockCol q m p.1 p.2))
      (g := rmBlockRow q r m idx hidx) (fun _ _ _ _ h ↦ hmkEmb_inj idx hidx h)]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun r₀ _ hnot ↦ ?_
    rw [Finset.mem_image] at hnot
    push Not at hnot
    have ha0 : a r₀ = 0 := by
      dsimp [a]
      split_ifs with hpref
      · exfalso
        let r' : Fin (rmExponentsList q (r - d) m).length :=
          ⟨(rmExponentsList q (r - d) m).idxOf _, List.idxOf_lt_length_iff.mpr hpref.1⟩
        refine hnot r' (Finset.mem_univ r') ?_
        have he_eq : (rmExponentsList q r (m + 1))[rmBlockRow q r m idx hidx r'] =
            (rmExponentsList q r (m + 1))[r₀] := by
          rw [rmExponentsList_rmBlockRow]
          ext j
          refine Fin.lastCases (by simp [hpref.2, d, w]) (fun k ↦ ?_) j
          have hget : (rmExponentsList q (r - d) m)[r'] =
              fun k' : Fin m ↦ (rmExponentsList q r (m + 1))[r₀] k'.castSucc :=
            List.getElem_idxOf _
          simp only [Fin.snoc_castSucc]
          change (rmExponentsList q (r - d) m)[r'] k = _
          rw [hget]
        exact Fin.ext ((List.Nodup.getElem_inj_iff
          (nodup_rmExponentsList q r (m + 1))).mp he_eq)
      · rfl
    rw [ha0, zero_mul]
  rw [hsum_eq]
  have hterm' : ∀ r' : Fin (rmExponentsList q (r - d) m).length,
      a (rmBlockRow q r m idx hidx r') *
        N₂ (rmBlockRow q r m idx hidx r') (rmBlockCol q m p.1 p.2) =
      (rmNewtonPoly F d).eval (fieldEquivFin F p.1) * (a' r' * M₂ (r - d) r' p.2) := by
    intro r'
    have ha_emb : a (rmBlockRow q r m idx hidx r') = a' r' := by
      dsimp [a]
      have he_emb := rmExponentsList_rmBlockRow q r m idx hidx r'
      have heq :
          (fun j : Fin m ↦
              (rmExponentsList q r (m + 1))[rmBlockRow q r m idx hidx r'] j.castSucc) =
            (rmExponentsList q (r - d) m)[r'] := by
        ext j; simp [he_emb, d, w]
      have hp1 :
          (fun j : Fin m ↦
              (rmExponentsList q r (m + 1))[rmBlockRow q r m idx hidx r'] j.castSucc) ∈
            rmExponentsList q (r - d) m := by
        rw [heq]; exact List.getElem_mem r'.2
      have hp2 :
          (rmExponentsList q r (m + 1))[rmBlockRow q r m idx hidx r'] (Fin.last m) = d := by
        simp [he_emb, d, w]
      split_ifs with hpref
      · congr 1
        refine Fin.ext ?_
        dsimp only
        change List.idxOf (fun j : Fin m ↦
            (rmExponentsList q r (m + 1))[rmBlockRow q r m idx hidx r'] j.castSucc)
          (rmExponentsList q (r - d) m) = r'.1
        rw [heq]
        exact idxOf_getElem_of_nodup (nodup_rmExponentsList q (r - d) m) r'
      · exact absurd ⟨hp1, hp2⟩ hpref
    rw [ha_emb, hspec₂ idx hidx r' p.1 p.2]
    ring
  simp_rw [hterm', ← Finset.mul_sum]
  congr 1
  exact congrFun ha' p.2

/-- Row-span equivalence between `rmChainedGeneratorMatrix F r m` and
`rmGeneratorMatrix F r m`. -/
theorem generatedBy_rmChainedGeneratorMatrix (r : ℕ) :
    ∀ m : ℕ, (rmChainedGeneratorMatrix F r m).generatedBy = (rmGeneratorMatrix F r m).generatedBy
  | 0 => by
      ext x
      simp only [Matrix.mem_generatedBy_iff]
      constructor
      · rintro ⟨a, rfl⟩
        refine ⟨a, ?_⟩
        ext col
        simp [rmChainedGeneratorMatrix, rmGeneratorMatrix, Matrix.vecMul, dotProduct,
          monomialFun_apply]
      · rintro ⟨a, rfl⟩
        refine ⟨a, ?_⟩
        ext col
        simp [rmChainedGeneratorMatrix, rmGeneratorMatrix, Matrix.vecMul, dotProduct,
          monomialFun_apply]
  | m + 1 => by
      let q := Fintype.card F
      let w := min r (q - 1)
      obtain ⟨U, hU_unit, hU_spec⟩ := exists_blockLowerTriangular_rowReduction F r m
      have hU_gen : (U * rmGeneratorMatrix F r (m + 1)).generatedBy =
          (rmGeneratorMatrix F r (m + 1)).generatedBy := by
        apply le_antisymm
        · rw [Matrix.generatedBy_le_iff]
          intro row
          rw [Matrix.mem_generatedBy_iff]
          refine ⟨fun r₂ ↦ U row r₂, ?_⟩
          ext col
          simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]
        · rw [Matrix.generatedBy_le_iff]
          intro row
          rw [Matrix.mem_generatedBy_iff]
          refine ⟨fun r₂ ↦ U⁻¹ row r₂, ?_⟩
          have hinv :
              U⁻¹ * (U * rmGeneratorMatrix F r (m + 1)) = rmGeneratorMatrix F r (m + 1) := by
            rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul U hU_unit, Matrix.one_mul]
          ext col
          have hrow := congrFun (congrArg (fun M : Matrix _ _ F ↦ M row) hinv) col
          simpa [Matrix.vecMul, dotProduct, Matrix.mul_apply] using hrow
      rw [← hU_gen]
      refine le_antisymm ?_ ?_
      · exact blockMatrix_row_mem_of_lift F
          (M₁ := fun r₀ ↦ rmChainedGeneratorMatrix F r₀ m)
          (M₂ := fun r₀ ↦ rmGeneratorMatrix F r₀ m)
          (fun idx hidx r' c j' ↦ rmChainedGeneratorMatrix_block_apply F r m idx hidx r' c j')
          (fun idx hidx r' c j' ↦ (hU_spec idx hidx r' c j').1)
          (fun d ↦ le_of_eq (generatedBy_rmChainedGeneratorMatrix (r - d) m))
      · exact blockMatrix_row_mem_of_lift F
          (M₁ := fun r₀ ↦ rmGeneratorMatrix F r₀ m)
          (M₂ := fun r₀ ↦ rmChainedGeneratorMatrix F r₀ m)
          (fun idx hidx r' c j' ↦ (hU_spec idx hidx r' c j').1)
          (fun idx hidx r' c j' ↦ rmChainedGeneratorMatrix_block_apply F r m idx hidx r' c j')
          (fun d ↦ le_of_eq (generatedBy_rmChainedGeneratorMatrix (r - d) m).symm)

/-- Exact generator-matrix property for `rmChainedGeneratorMatrix F r m`: its row-span equals
`TauCeti.reindex (reedMullerCode F (r : ℤ) m) (vecEquivFin F m)`. -/
theorem generatedBy_rmChainedGeneratorMatrix_eq_reedMullerCode (r m : ℕ) :
    (rmChainedGeneratorMatrix F r m).generatedBy =
      TauCeti.reindex (reedMullerCode F (r : ℤ) m) (vecEquivFin F m) :=
  (generatedBy_rmChainedGeneratorMatrix F r m).trans (generatedBy_rmGeneratorMatrix F r m)

/-- Dimension of `TauCeti.reindex (reedMullerCode F (r : ℤ) m) (vecEquivFin F m)` equals
`(rmExponentsList (Fintype.card F) r m).length`. -/
theorem finrank_reindex_reedMullerCode (r m : ℕ) :
    Module.finrank F (TauCeti.reindex (reedMullerCode F (r : ℤ) m) (vecEquivFin F m)) =
      (rmExponentsList (Fintype.card F) r m).length := by
  rw [finrank_reindex, finrank_reedMullerCode, length_rmExponentsList Fintype.card_pos,
    reducedExponentsLE_def]

/-- Linear independence of the rows of `rmChainedGeneratorMatrix F r m`. -/
theorem linearIndependent_rmChainedGeneratorMatrix_row (r m : ℕ) :
    LinearIndependent F (rmChainedGeneratorMatrix F r m).row := by
  have hspan : Submodule.span F (Set.range (rmChainedGeneratorMatrix F r m).row) =
      TauCeti.reindex (reedMullerCode F (r : ℤ) m) (vecEquivFin F m) := by
    rw [← Matrix.generatedBy_eq_span_rows]
    exact generatedBy_rmChainedGeneratorMatrix_eq_reedMullerCode F r m
  have h1 : Module.finrank F (Submodule.span F (Set.range (rmChainedGeneratorMatrix F r m).row)) =
      Fintype.card (Fin (rmExponentsList (Fintype.card F) r m).length) := by
    rw [hspan, finrank_reindex_reedMullerCode, Fintype.card_fin]
  exact linearIndependent_iff_card_eq_finrank_span.mpr (by rw [Set.finrank, h1])

end RecursiveChainedMatrix

section Theorem11UnscaledErratum

/-- **Counterexample to omitting the Newton scalar multipliers $P_d(\alpha_c)$ in Theorem 11**:
over $\mathbb{F}_3 = \mathrm{ZMod}\, 3$ with $r = 1, m = 1$ (length $3$, dimension $2$), the
unscaled top row $(1, 1, 0)$ (obtained by placing $\Gamma(G_{0, 0}) = [1]$ with scalar $1$ in
columns $c = 0, 1$ and $0$ in column $c = 2$) does not belong to $\mathrm{RM}_3(1, 1)$ under any
coordinate ordering, whereas the scaled Newton matrix `rmChainedGeneratorMatrix (ZMod 3) 1 1`
generates `TauCeti.reindex (reedMullerCode (ZMod 3) 1 1) (vecEquivFin (ZMod 3) 1)`. -/
theorem rmq_unscaled_not_mem_f3 :
    (∀ (e : Fin 3 ≃ (Fin 1 → ZMod 3)),
      ![(1 : ZMod 3), 1, 0] ∉ TauCeti.reindex (reedMullerCode (ZMod 3) 1 1) e) ∧
    (rmChainedGeneratorMatrix (ZMod 3) 1 1).generatedBy =
      TauCeti.reindex (reedMullerCode (ZMod 3) 1 1) (vecEquivFin (ZMod 3) 1) := by
  refine ⟨?_, generatedBy_rmChainedGeneratorMatrix_eq_reedMullerCode (ZMod 3) 1 1⟩
  intro e hmem
  rcases mem_reindex.mp hmem with ⟨f, hfRM, hf_eq⟩
  have hf_sum : f = ∑ i : {i // i ∈ reducedExponentsLE (Fintype.card (ZMod 3)) 1 1},
      ((reedMullerCodeBasis (ZMod 3) 1 1).repr ⟨f, hfRM⟩ i) • monomialFun (ZMod 3) i.1 := by
    have h1 := congrArg (fun z : reedMullerCode (ZMod 3) 1 1 ↦ (z : (Fin 1 → ZMod 3) → ZMod 3))
      ((reedMullerCodeBasis (ZMod 3) 1 1).sum_repr ⟨f, hfRM⟩)
    rw [Submodule.coe_sum] at h1
    ext x
    have h2 := congrFun h1 x
    simp only [Finset.sum_apply, Pi.smul_apply, SetLike.val_smul,
      coe_reedMullerCodeBasis_apply] at h2 ⊢
    exact h2.symm
  let c0 : Fin 1 → ℕ := fun _ ↦ 0
  let c1 : Fin 1 → ℕ := fun _ ↦ 1
  have hc0 : c0 ∈ reducedExponentsLE (Fintype.card (ZMod 3)) 1 1 := by
    rw [mem_reducedExponentsLE_iff]
    refine ⟨fun _ ↦ by decide, by simp [c0]⟩
  have hc1 : c1 ∈ reducedExponentsLE (Fintype.card (ZMod 3)) 1 1 := by
    rw [mem_reducedExponentsLE_iff]
    refine ⟨fun _ ↦ by decide, by simp [c1]⟩
  have huniv :
      (reducedExponentsLE (Fintype.card (ZMod 3)) 1 1 : Finset (Fin 1 → ℕ)) = {c0, c1} := by
    ext g
    rw [mem_reducedExponentsLE_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hg
      have hg0 : g 0 ≤ 1 := by
        have := hg.2
        simp at this
        omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hg0 with h0 | h1
      · left; ext j; fin_cases j; exact h0
      · right; ext j; fin_cases j; exact h1
    · rintro (rfl | rfl)
      · exact (mem_reducedExponentsLE_iff.mp hc0)
      · exact (mem_reducedExponentsLE_iff.mp hc1)
  let a0 := (reedMullerCodeBasis (ZMod 3) 1 1).repr ⟨f, hfRM⟩ ⟨c0, hc0⟩
  let a1 := (reedMullerCodeBasis (ZMod 3) 1 1).repr ⟨f, hfRM⟩ ⟨c1, hc1⟩
  have hf_val : ∀ x : ZMod 3, f (fun _ ↦ x) = a0 + a1 * x := by
    intro x
    conv_lhs => rw [hf_sum]
    have hc01 : c0 ≠ c1 := fun h ↦ by
      have := congrFun h 0
      simp [c0, c1] at this
    have hattach :
        (Finset.univ : Finset {i // i ∈ reducedExponentsLE (Fintype.card (ZMod 3)) 1 1}) =
          {⟨c0, hc0⟩, ⟨c1, hc1⟩} := by
      ext ⟨g, hg⟩
      have hgm : g ∈ ({c0, c1} : Finset (Fin 1 → ℕ)) := huniv ▸ hg
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
        true_iff] at hgm ⊢
      exact hgm
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hattach, Finset.sum_pair (fun h ↦ hc01 (congrArg Subtype.val h))]
    simp [c0, c1, a0, a1, monomialFun_apply]
  have hf_vec : ∀ x : Fin 1 → ZMod 3, f x = a0 + a1 * x 0 := fun x ↦ by
    have hx : x = fun _ ↦ x 0 := by ext j; fin_cases j; rfl
    rw [hx, hf_val]
  have he0 : f (e 0) = 1 := hf_eq 0
  have he1 : f (e 1) = 1 := hf_eq 1
  have he2 : f (e 2) = 0 := hf_eq 2
  rw [hf_vec] at he0 he1 he2
  have hinj01 : e 0 0 ≠ e 1 0 := fun h ↦ by
    have heq : e 0 = e 1 := by ext j; fin_cases j; exact h
    exact absurd (e.injective heq) (by decide)
  have ha1_ne : a1 ≠ 0 := by
    intro h0
    rw [h0, zero_mul, add_zero] at he0 he2
    rw [he0] at he2
    exact one_ne_zero he2
  have heq01 : a1 * (e 0 0 - e 1 0) = 0 := by
    calc
      a1 * (e 0 0 - e 1 0) = (a0 + a1 * e 0 0) - (a0 + a1 * e 1 0) := by ring
      _ = 1 - 1 := by rw [he0, he1]
      _ = 0 := sub_self 1
  rcases mul_eq_zero.mp heq01 with ha0 | hdiff
  · exact ha1_ne ha0
  · exact hinj01 (sub_eq_zero.mp hdiff)

end Theorem11UnscaledErratum

end Papers.arxiv_2305_05157
