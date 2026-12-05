module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamar Friedmann, Phil Hanlon, Michelle L.
   Wachs, "A New Presentation for Specht Modules with Distinct Parts", arXiv:2307.00587,
   https://arxiv.org/abs/2307.00587, DOI: https://doi.org/10.37236/12554. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.Symmetric.ColumnTabloid

import Mathlib.Data.Finset.Card
import Mathlib.GroupTheory.Perm.Fin

/-!
# Two-Column Tabloid Space $V_{n,m}$ and Canonical Basis $\{v_S\}$

For integers $m \le n$, this file formalizes the two-column Young diagram $2^m 1^{n-m}$, the
column-tabloid module $V_{n,m} := M^{2^m 1^{n-m}}_k$, its canonical basis
$\{v_S : S \in \binom{[n+m]}{n}\}$, the maximal Garnir vectors $g_S := g^{t_S}_{0, m}$, and the
canonical tabloid representation lemmas used in `arXiv:2307.00587`.

## Main declarations

* `Papers.arxiv_2307_00587.twoColumnDiagram`, `Papers.arxiv_2307_00587.twoColumnPartition`:
  the two-column Young diagram and partition of shape $2^m 1^{n-m}$ for $m \le n$.
* `Papers.arxiv_2307_00587.twoColumnTabloidSpace`,
  `Papers.arxiv_2307_00587.twoColumnTabloidModule`: the column-tabloid space $V_{n,m}$ and its
  $S_{n+m}$-representation.
* `Papers.arxiv_2307_00587.twoColumnTableau`, `Papers.arxiv_2307_00587.vBasisVec`,
  `Papers.arxiv_2307_00587.vBasis`, `Papers.arxiv_2307_00587.finrank_twoColumnTabloidSpace`,
  `Papers.arxiv_2307_00587.basisCoeff`: the canonical basis $\{v_S\}$ indexed by $n$-subsets of
  $\mathrm{Fin}\,(n + m)$ and its coordinate functionals.
* `Papers.arxiv_2307_00587.garnirVec`: the maximal Garnir vectors $g_S$.

## Source correspondence

* `Papers.arxiv_2307_00587.vBasis`: canonical basis `\label{basiseq}` in `arXiv:2307.00587`.
* `Papers.arxiv_2307_00587.basisCoeff`, `Papers.arxiv_2307_00587.garnirVec`: basis
  coordinates and two-column maximal Garnir generators for `\label{coefth}`.

## Formalization Notes

* None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2307_00587

/-! ## Two-column Young diagram $2^m 1^{n-m}$ -/

/-- The two-column Young diagram $2^m 1^{n-m}$ having $n$ cells in column `0` and $m$ cells in
column `1`. -/
def twoColumnDiagram (n m : ℕ) : YoungDiagram where
  cells := (Finset.range n ×ˢ ({0} : Finset ℕ)) ∪ (Finset.range (min m n) ×ˢ ({1} : Finset ℕ))
  isLowerSet := by
    rintro ⟨r₁, c₁⟩ ⟨r₂, c₂⟩ ⟨hr, hc⟩ hmem
    dsimp only at hr hc
    simp only [Finset.coe_union, Finset.coe_product, Finset.coe_range, Finset.coe_singleton,
      Set.mem_union, Set.mem_prod, Set.mem_Iio, Set.mem_singleton_iff] at hmem ⊢
    rcases hmem with ⟨hr1, rfl⟩ | ⟨hr1, rfl⟩
    · left
      exact ⟨lt_of_le_of_lt hr hr1, Nat.eq_zero_of_le_zero hc⟩
    · rcases Nat.eq_zero_or_pos c₂ with rfl | hcpos
      · left
        have hr1' : r₁ < n := lt_of_lt_of_le hr1 (Nat.min_le_right m n)
        exact ⟨lt_of_le_of_lt hr hr1', rfl⟩
      · right
        exact ⟨lt_of_le_of_lt hr hr1, by omega⟩

theorem mem_twoColumnDiagram_iff_min {n m r c : ℕ} :
    (r, c) ∈ twoColumnDiagram n m ↔ (r < n ∧ c = 0) ∨ (r < min m n ∧ c = 1) := by
  change (r, c) ∈ (Finset.range n ×ˢ ({0} : Finset ℕ)) ∪
    (Finset.range (min m n) ×ˢ ({1} : Finset ℕ)) ↔ _
  simp only [Finset.mem_union, Finset.mem_product, Finset.mem_range, Finset.mem_singleton]

@[simp]
theorem mem_twoColumnDiagram_iff {n m r c : ℕ} (hm : m ≤ n) :
    (r, c) ∈ twoColumnDiagram n m ↔ (r < n ∧ c = 0) ∨ (r < m ∧ c = 1) := by
  rw [mem_twoColumnDiagram_iff_min, min_eq_left hm]

@[simp]
theorem colLen_twoColumnDiagram_zero (n m : ℕ) :
    (twoColumnDiagram n m).colLen 0 = n := by
  apply le_antisymm
  · by_contra hlt
    have hmem : (n, 0) ∈ twoColumnDiagram n m :=
      YoungDiagram.mem_iff_lt_colLen.mpr (Nat.lt_of_not_ge hlt)
    rw [mem_twoColumnDiagram_iff_min] at hmem
    omega
  · exact Nat.le_of_not_lt fun hlt ↦
      lt_irrefl ((twoColumnDiagram n m).colLen 0)
        (YoungDiagram.mem_iff_lt_colLen.mp (mem_twoColumnDiagram_iff_min.mpr (Or.inl ⟨hlt, rfl⟩)))

@[simp]
theorem colLen_twoColumnDiagram_one {n m : ℕ} (hm : m ≤ n) :
    (twoColumnDiagram n m).colLen 1 = m := by
  apply le_antisymm
  · by_contra hlt
    have hmem : (m, 1) ∈ twoColumnDiagram n m :=
      YoungDiagram.mem_iff_lt_colLen.mpr (Nat.lt_of_not_ge hlt)
    rw [mem_twoColumnDiagram_iff hm] at hmem
    omega
  · exact Nat.le_of_not_lt fun hlt ↦
      lt_irrefl ((twoColumnDiagram n m).colLen 1)
        (YoungDiagram.mem_iff_lt_colLen.mp (mem_twoColumnDiagram_iff hm |>.mpr (Or.inr ⟨hlt, rfl⟩)))

@[simp]
theorem colLen_twoColumnDiagram_add_two (n m c : ℕ) :
    (twoColumnDiagram n m).colLen (c + 2) = 0 := by
  by_contra hne
  have hmem : (0, c + 2) ∈ twoColumnDiagram n m :=
    YoungDiagram.mem_iff_lt_colLen.mpr (Nat.pos_of_ne_zero hne)
  rw [mem_twoColumnDiagram_iff_min] at hmem
  omega

@[simp]
theorem rowLen_twoColumnDiagram_zero {n m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ n) :
    (twoColumnDiagram n m).rowLen 0 = 2 := by
  apply le_antisymm
  · by_contra hlt
    have hmem : (0, 2) ∈ twoColumnDiagram n m :=
      YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.lt_of_not_ge hlt)
    rw [mem_twoColumnDiagram_iff hm] at hmem
    omega
  · exact Nat.succ_le_of_lt (YoungDiagram.mem_iff_lt_rowLen.mp
      ((mem_twoColumnDiagram_iff hm).mpr (Or.inr ⟨hm1, rfl⟩)))

theorem card_twoColumnDiagram {n m : ℕ} (hm : m ≤ n) : (twoColumnDiagram n m).card = n + m := by
  change (twoColumnDiagram n m).cells.card = n + m
  rw [twoColumnDiagram, Finset.card_union_of_disjoint]
  · simp [min_eq_left hm]
  · rw [Finset.disjoint_left]
    intro x h1 h2
    rcases Finset.mem_product.mp h1 with ⟨_, h1'⟩
    rcases Finset.mem_product.mp h2 with ⟨_, h2'⟩
    simp only [Finset.mem_singleton] at h1' h2'
    omega

/-- The partition $2^m 1^{n-m} \vdash (n + m)$ for $m \le n$. -/
def twoColumnPartition {n m : ℕ} (hm : m ≤ n) : (n + m).Partition :=
  (twoColumnDiagram n m).toPartition (card_twoColumnDiagram hm)

@[simp]
theorem ofPartition_twoColumnPartition {n m : ℕ} (hm : m ≤ n) :
    YoungDiagram.ofPartition (twoColumnPartition hm) = twoColumnDiagram n m :=
  YoungDiagram.ofPartition_toPartition _

/-! ## Column-tabloid space $V_{n,m}$ and canonical basis $\{v_S\}$ -/

/-- The column-tabloid space $V_{n,m} := M^{2^m 1^{n-m}}_k$ over a commutative ring `k`. -/
abbrev twoColumnTabloidSpace (k : Type*) [CommRing k] (n m : ℕ) :=
  SymmetricGroup.columnTabloidSpace k (twoColumnDiagram n m)

/-- The symmetric-group representation of $S_{\mathrm{card}(2^m 1^{n-m})}$ on $V_{n,m}$. -/
noncomputable abbrev twoColumnTabloidRep (k : Type*) [CommRing k] (n m : ℕ) :=
  SymmetricGroup.columnTabloidRep k (twoColumnDiagram n m)

/-- The $S_{n+m}$-module $V_{n,m}$ bundled as an `FDRep k (Equiv.Perm (Fin (n + m)))`. -/
noncomputable abbrev twoColumnTabloidModule (k : Type*) [CommRing k] {n m : ℕ} (hm : m ≤ n) :
    FDRep k (Equiv.Perm (Fin (n + m))) :=
  SymmetricGroup.columnTabloidModule k (twoColumnPartition hm)

/-- Canonical index equivalence between cells of `twoColumnDiagram n m` and `Fin (n + m)`. -/
def twoColumnCardEquiv {n m : ℕ} (hm : m ≤ n) : Fin (twoColumnDiagram n m).card ≃ Fin (n + m) :=
  finCongr (card_twoColumnDiagram hm)

@[simp]
theorem coe_twoColumnCardEquiv {n m : ℕ} (hm : m ≤ n) (x : Fin (twoColumnDiagram n m).card) :
    (twoColumnCardEquiv hm x : ℕ) = (x : ℕ) := by rfl

@[simp]
theorem twoColumnCardEquiv_lt_iff {n m : ℕ} (hm : m ≤ n)
    {x y : Fin (twoColumnDiagram n m).card} :
    twoColumnCardEquiv hm x < twoColumnCardEquiv hm y ↔ x < y := by rfl

/-- Smart constructor for a cell of `twoColumnDiagram n m`. -/
def mkTwoColumnCell {n m : ℕ} {r c : ℕ} (h : (r, c) ∈ twoColumnDiagram n m) :
    ↥(twoColumnDiagram n m).cells :=
  ⟨(r, c), (YoungDiagram.mem_cells _).mpr h⟩

@[simp]
theorem coe_mkTwoColumnCell {n m r c : ℕ} (h : (r, c) ∈ twoColumnDiagram n m) :
    (mkTwoColumnCell h : ℕ × ℕ) = (r, c) := by rfl

theorem mkTwoColumnCell_eq_mk {n m r c : ℕ} (h : (r, c) ∈ twoColumnDiagram n m)
    (h' : (r, c) ∈ (twoColumnDiagram n m).cells) :
    mkTwoColumnCell h = ⟨(r, c), h'⟩ := by rfl

/-- Complement cardinality inside `Fin (n + m)`. -/
theorem card_compl_finset {N n m : ℕ} (hN : N = n + m)
    {S : Finset (Fin N)} (hS : S.card = n) :
    (Finset.univ \ S).card = m := by
  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  omega

private def twoColumnTableauFun {n m : ℕ} (hm : m ≤ n)
    (S : Finset (Fin (n + m))) (hS : S.card = n)
    (x : ↥(twoColumnDiagram n m).cells) : Fin (twoColumnDiagram n m).card :=
  let Sc := Finset.univ \ S
  have hSc : Sc.card = m := card_compl_finset rfl hS
  (twoColumnCardEquiv hm).symm <|
    if hc : (x : ℕ × ℕ).2 = 0 then
      have hr : (x : ℕ × ℕ).1 < n := by
        rcases (mem_twoColumnDiagram_iff hm).mp ((YoungDiagram.mem_cells _).mp x.2) with h | h
        · exact h.1
        · exact absurd h.2 (by simp [hc])
      S.orderEmbOfFin hS ⟨(x : ℕ × ℕ).1, hr⟩
    else
      have hr : (x : ℕ × ℕ).1 < m := by
        rcases (mem_twoColumnDiagram_iff hm).mp ((YoungDiagram.mem_cells _).mp x.2) with h | h
        · exact absurd h.2 hc
        · exact h.1
      Sc.orderEmbOfFin hSc ⟨(x : ℕ × ℕ).1, hr⟩

private def twoColumnTableauInv {n m : ℕ} (hm : m ≤ n)
    (S : Finset (Fin (n + m))) (hS : S.card = n)
    (k : Fin (twoColumnDiagram n m).card) : ↥(twoColumnDiagram n m).cells :=
  let Sc := Finset.univ \ S
  have hSc : Sc.card = m := card_compl_finset rfl hS
  let a := twoColumnCardEquiv hm k
  if ha : a ∈ S then
    let r := (S.orderIsoOfFin hS).symm ⟨a, ha⟩
    mkTwoColumnCell ((mem_twoColumnDiagram_iff hm).mpr (Or.inl ⟨r.2, rfl⟩))
  else
    have haSc : a ∈ Sc := Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩
    let r := (Sc.orderIsoOfFin hSc).symm ⟨a, haSc⟩
    mkTwoColumnCell ((mem_twoColumnDiagram_iff hm).mpr (Or.inr ⟨r.2, rfl⟩))

/-- The canonical column-strict Young tableau $t_S$ of shape $2^m 1^{n-m}$ whose column `0`
contains $S$ in increasing order and whose column `1` contains $[n+m] \setminus S$ in increasing
order. -/
def twoColumnTableau {n m : ℕ} (hm : m ≤ n) (S : Finset (Fin (n + m))) (hS : S.card = n) :
    TauCeti.YoungTableau (twoColumnDiagram n m) where
  toFun := twoColumnTableauFun hm S hS
  invFun := twoColumnTableauInv hm S hS
  left_inv x := by
    dsimp only [twoColumnTableauFun, twoColumnTableauInv]
    by_cases hc : (x : ℕ × ℕ).2 = 0
    · simp only [hc, ↓reduceDIte, Equiv.apply_symm_apply]
      set r : Fin n := ⟨(x : ℕ × ℕ).1, by
        rcases (mem_twoColumnDiagram_iff hm).mp ((YoungDiagram.mem_cells _).mp x.2) with h | h
        · exact h.1
        · exact absurd h.2 (by simp [hc])⟩
      have hmem : S.orderEmbOfFin hS r ∈ S := Finset.orderEmbOfFin_mem S hS r
      split_ifs with hmem'
      · have hsub : (⟨S.orderEmbOfFin hS r, hmem⟩ : ↥S) = S.orderIsoOfFin hS r := Subtype.ext rfl
        refine Subtype.ext (Prod.ext ?_ hc.symm)
        dsimp only [mkTwoColumnCell]
        rw [hsub, OrderIso.symm_apply_apply]
      · exact absurd hmem hmem'
    · simp only [hc, ↓reduceDIte, Equiv.apply_symm_apply]
      set Sc := Finset.univ \ S
      have hSc : Sc.card = m := card_compl_finset rfl hS
      set r : Fin m := ⟨(x : ℕ × ℕ).1, by
        rcases (mem_twoColumnDiagram_iff hm).mp ((YoungDiagram.mem_cells _).mp x.2) with h | h
        · exact absurd h.2 hc
        · exact h.1⟩
      have hmem : Sc.orderEmbOfFin hSc r ∈ Sc := Finset.orderEmbOfFin_mem Sc hSc r
      have hnotS : Sc.orderEmbOfFin hSc r ∉ S := (Finset.mem_sdiff.mp hmem).2
      split_ifs with hmem'
      · exact absurd hmem' hnotS
      · have hsub : (⟨Sc.orderEmbOfFin hSc r, hmem⟩ : ↥Sc) = Sc.orderIsoOfFin hSc r :=
          Subtype.ext rfl
        have hc1 : (x : ℕ × ℕ).2 = 1 := by
          rcases (mem_twoColumnDiagram_iff hm).mp ((YoungDiagram.mem_cells _).mp x.2) with h | h
          · exact absurd h.2 hc
          · exact h.2
        refine Subtype.ext (Prod.ext ?_ hc1.symm)
        dsimp only [mkTwoColumnCell]
        rw [hsub, OrderIso.symm_apply_apply]
  right_inv k := by
    dsimp only [twoColumnTableauFun, twoColumnTableauInv]
    by_cases ha : twoColumnCardEquiv hm k ∈ S
    · simp only [ha, ↓reduceDIte, mkTwoColumnCell]
      have hval : (S.orderEmbOfFin hS ((S.orderIsoOfFin hS).symm ⟨twoColumnCardEquiv hm k, ha⟩)) =
          twoColumnCardEquiv hm k := by
        rw [← Finset.coe_orderIsoOfFin_apply]
        exact congrArg Subtype.val
          (OrderIso.apply_symm_apply (S.orderIsoOfFin hS) ⟨twoColumnCardEquiv hm k, ha⟩)
      exact (Equiv.symm_apply_eq (twoColumnCardEquiv hm)).mpr hval
    · simp only [ha, ↓reduceDIte, mkTwoColumnCell, one_ne_zero]
      set Sc := Finset.univ \ S
      have hSc : Sc.card = m := card_compl_finset rfl hS
      have haSc : twoColumnCardEquiv hm k ∈ Sc :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha⟩
      have hval :
          (Sc.orderEmbOfFin hSc ((Sc.orderIsoOfFin hSc).symm ⟨twoColumnCardEquiv hm k, haSc⟩)) =
          twoColumnCardEquiv hm k := by
        rw [← Finset.coe_orderIsoOfFin_apply]
        exact congrArg Subtype.val
          (OrderIso.apply_symm_apply (Sc.orderIsoOfFin hSc) ⟨twoColumnCardEquiv hm k, haSc⟩)
      exact (Equiv.symm_apply_eq (twoColumnCardEquiv hm)).mpr hval

theorem twoColumnTableau_apply_col_zero {n m : ℕ} (hm : m ≤ n)
    (S : Finset (Fin (n + m))) (hS : S.card = n) {r : ℕ} (hr : r < n)
    {hcell : (r, 0) ∈ twoColumnDiagram n m} :
    twoColumnTableau hm S hS (mkTwoColumnCell hcell) =
      (twoColumnCardEquiv hm).symm (S.orderEmbOfFin hS ⟨r, hr⟩) := by
  change twoColumnTableauFun hm S hS (mkTwoColumnCell hcell) = _
  simp [twoColumnTableauFun, mkTwoColumnCell]

theorem twoColumnTableau_apply_col_one {n m : ℕ} (hm : m ≤ n)
    (S : Finset (Fin (n + m))) (hS : S.card = n) {r : ℕ} (hr : r < m)
    {hcell : (r, 1) ∈ twoColumnDiagram n m} :
    twoColumnTableau hm S hS (mkTwoColumnCell hcell) =
      (twoColumnCardEquiv hm).symm
        ((Finset.univ \ S).orderEmbOfFin (card_compl_finset rfl hS) ⟨r, hr⟩) := by
  change twoColumnTableauFun hm S hS (mkTwoColumnCell hcell) = _
  simp [twoColumnTableauFun, mkTwoColumnCell]

theorem twoColumnTableau_isColumnStrict {n m : ℕ} (hm : m ≤ n)
    (S : Finset (Fin (n + m))) (hS : S.card = n) :
    (twoColumnTableau hm S hS).IsColumnStrict := by
  rw [TauCeti.YoungTableau.isColumnStrict_iff]
  rintro ⟨⟨r₁, c₁⟩, h₁⟩ ⟨⟨r₂, c₂⟩, h₂⟩ hcol hrow
  dsimp only at hcol hrow
  subst hcol
  have hx := (mem_twoColumnDiagram_iff hm).mp ((YoungDiagram.mem_cells _).mp h₂)
  rcases hx with ⟨hr2, rfl⟩ | ⟨hr2, rfl⟩
  · have hr1 : r₁ < n := lt_trans hrow hr2
    have hcell1 : (r₁, 0) ∈ twoColumnDiagram n m :=
      (mem_twoColumnDiagram_iff hm).mpr (Or.inl ⟨hr1, rfl⟩)
    have hcell2 : (r₂, 0) ∈ twoColumnDiagram n m :=
      (mem_twoColumnDiagram_iff hm).mpr (Or.inl ⟨hr2, rfl⟩)
    change twoColumnTableau hm S hS (mkTwoColumnCell hcell1) <
      twoColumnTableau hm S hS (mkTwoColumnCell hcell2)
    rw [twoColumnTableau_apply_col_zero hm S hS hr1, twoColumnTableau_apply_col_zero hm S hS hr2]
    exact (S.orderEmbOfFin hS).lt_iff_lt.mpr (Fin.mk_lt_mk.mpr hrow)
  · have hr1 : r₁ < m := lt_trans hrow hr2
    have hcell1 : (r₁, 1) ∈ twoColumnDiagram n m :=
      (mem_twoColumnDiagram_iff hm).mpr (Or.inr ⟨hr1, rfl⟩)
    have hcell2 : (r₂, 1) ∈ twoColumnDiagram n m :=
      (mem_twoColumnDiagram_iff hm).mpr (Or.inr ⟨hr2, rfl⟩)
    change twoColumnTableau hm S hS (mkTwoColumnCell hcell1) <
      twoColumnTableau hm S hS (mkTwoColumnCell hcell2)
    rw [twoColumnTableau_apply_col_one hm S hS hr1, twoColumnTableau_apply_col_one hm S hS hr2]
    exact ((Finset.univ \ S).orderEmbOfFin (card_compl_finset rfl hS)).lt_iff_lt.mpr
      (Fin.mk_lt_mk.mpr hrow)

/-- The $n$-element subset of $\mathrm{Fin}\,(n + m)$ appearing in column `0` of tableau `t`. -/
def colZeroSubset {n m : ℕ} (hm : m ≤ n)
    (t : TauCeti.YoungTableau (twoColumnDiagram n m)) : Finset (Fin (n + m)) :=
  Finset.univ.image fun r : Fin n ↦
    twoColumnCardEquiv hm
      (t (mkTwoColumnCell ((mem_twoColumnDiagram_iff hm).mpr (Or.inl ⟨r.2, rfl⟩))))

theorem colZeroSubset_def {n m : ℕ} (hm : m ≤ n)
    (t : TauCeti.YoungTableau (twoColumnDiagram n m)) :
    colZeroSubset hm t = Finset.univ.image fun r : Fin n ↦
      twoColumnCardEquiv hm
        (t (mkTwoColumnCell ((mem_twoColumnDiagram_iff hm).mpr (Or.inl ⟨r.2, rfl⟩)))) := by rfl

theorem card_colZeroSubset {n m : ℕ} (hm : m ≤ n)
    (t : TauCeti.YoungTableau (twoColumnDiagram n m)) :
    (colZeroSubset hm t).card = n := by
  rw [colZeroSubset, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
  intro r₁ r₂ h
  have hcell := t.injective ((twoColumnCardEquiv hm).injective h)
  exact Fin.ext (congrArg (fun z : ↥(twoColumnDiagram n m).cells ↦ (z : ℕ × ℕ).1) hcell)

theorem colZeroSubset_twoColumnTableau {n m : ℕ} (hm : m ≤ n)
    (S : Finset (Fin (n + m))) (hS : S.card = n) :
    colZeroSubset hm (twoColumnTableau hm S hS) = S := by
  ext x
  simp only [colZeroSubset, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨r, rfl⟩
    rw [twoColumnTableau_apply_col_zero hm S hS r.2, Equiv.apply_symm_apply]
    exact Finset.orderEmbOfFin_mem S hS r
  · intro hx
    refine ⟨(S.orderIsoOfFin hS).symm ⟨x, hx⟩, ?_⟩
    rw [twoColumnTableau_apply_col_zero hm S hS ((S.orderIsoOfFin hS).symm ⟨x, hx⟩).2,
      Equiv.apply_symm_apply, Fin.eta, ← Finset.coe_orderIsoOfFin_apply]
    exact congrArg Subtype.val (OrderIso.apply_symm_apply (S.orderIsoOfFin hS) ⟨x, hx⟩)

theorem twoColumnTableau_colZeroSubset {n m : ℕ} (hm : m ≤ n)
    {t : TauCeti.YoungTableau (twoColumnDiagram n m)} (ht : t.IsColumnStrict) :
    twoColumnTableau hm (colZeroSubset hm t) (card_colZeroSubset hm t) = t := by
  set S := colZeroSubset hm t
  have hS : S.card = n := card_colZeroSubset hm t
  ext x
  have hx := (mem_twoColumnDiagram_iff hm).mp ((YoungDiagram.mem_cells _).mp x.2)
  rcases hx with ⟨hr, hc⟩ | ⟨hr, hc⟩
  · have hcell : (x.1.1, 0) ∈ twoColumnDiagram n m :=
      (mem_twoColumnDiagram_iff hm).mpr (Or.inl ⟨hr, rfl⟩)
    have hx_eq : x = mkTwoColumnCell hcell := Subtype.ext (Prod.ext rfl hc)
    rw [hx_eq, twoColumnTableau_apply_col_zero hm S hS hr]
    let f : Fin n → Fin (n + m) := fun r ↦
      twoColumnCardEquiv hm
        (t (mkTwoColumnCell ((mem_twoColumnDiagram_iff hm).mpr (Or.inl ⟨r.2, rfl⟩))))
    have hfs : ∀ r, f r ∈ S := fun r ↦ Finset.mem_image_of_mem _ (Finset.mem_univ r)
    have hmono : StrictMono f := fun r₁ r₂ hrlt ↦
      Fin.lt_def.mpr ((TauCeti.YoungTableau.isColumnStrict_iff.mp ht) _ _ rfl hrlt)
    rw [← Finset.orderEmbOfFin_unique hS hfs hmono]
    simp [f]
  · have hcell : (x.1.1, 1) ∈ twoColumnDiagram n m :=
      (mem_twoColumnDiagram_iff hm).mpr (Or.inr ⟨hr, rfl⟩)
    have hx_eq : x = mkTwoColumnCell hcell := Subtype.ext (Prod.ext rfl hc)
    rw [hx_eq, twoColumnTableau_apply_col_one hm S hS hr]
    let g : Fin m → Fin (n + m) := fun r ↦
      twoColumnCardEquiv hm
        (t (mkTwoColumnCell ((mem_twoColumnDiagram_iff hm).mpr (Or.inr ⟨r.2, rfl⟩))))
    have hgs : ∀ r, g r ∈ Finset.univ \ S := by
      intro r
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_univ _, ?_⟩
      simp only [S, colZeroSubset, Finset.mem_image, Finset.mem_univ, true_and]
      rintro ⟨r', hr'⟩
      have hcell' := t.injective ((twoColumnCardEquiv hm).injective hr')
      have hcol := congrArg (fun z : ↥(twoColumnDiagram n m).cells ↦ (z : ℕ × ℕ).2) hcell'
      simp [mkTwoColumnCell] at hcol
    have hmono : StrictMono g := fun r₁ r₂ hrlt ↦
      Fin.lt_def.mpr ((TauCeti.YoungTableau.isColumnStrict_iff.mp ht) _ _ rfl hrlt)
    rw [← Finset.orderEmbOfFin_unique (card_compl_finset rfl hS) hgs hmono]
    simp [g]

/-- Bijection between $n$-element subsets of $\mathrm{Fin}\,(n + m)$ and column-strict tableaux
of shape $2^m 1^{n-m}$. -/
def subsetEquivColumnStrict {n m : ℕ} (hm : m ≤ n) :
    {S : Finset (Fin (n + m)) // S.card = n} ≃
      {t : TauCeti.YoungTableau (twoColumnDiagram n m) // t.IsColumnStrict} where
  toFun S := ⟨twoColumnTableau hm S.1 S.2, twoColumnTableau_isColumnStrict hm S.1 S.2⟩
  invFun t := ⟨colZeroSubset hm t.1, card_colZeroSubset hm t.1⟩
  left_inv S := Subtype.ext (colZeroSubset_twoColumnTableau hm S.1 S.2)
  right_inv t := Subtype.ext (twoColumnTableau_colZeroSubset hm t.2)

/-- The canonical basis vector $v_S := \overline{t_S} \in V_{n,m}$ indexed by an $n$-subset
$S \subseteq \mathrm{Fin}\,(n + m)$. -/
noncomputable def vBasisVec (k : Type*) [CommRing k] {n m : ℕ} (hm : m ≤ n)
    (S : {S : Finset (Fin (n + m)) // S.card = n}) : twoColumnTabloidSpace k n m :=
  SymmetricGroup.columnTabloid k (twoColumnTableau hm S.1 S.2)

theorem vBasisVec_def (k : Type*) [CommRing k] {n m : ℕ} (hm : m ≤ n)
    (S : {S : Finset (Fin (n + m)) // S.card = n}) :
    vBasisVec k hm S = SymmetricGroup.columnTabloid k (twoColumnTableau hm S.1 S.2) := by rfl

/-- The canonical basis $\{v_S : S \in \binom{[n+m]}{n}\}$ of $V_{n,m}$. -/
noncomputable def vBasis (k : Type*) [CommRing k] {n m : ℕ} (hm : m ≤ n) :
    Module.Basis {S : Finset (Fin (n + m)) // S.card = n} k (twoColumnTabloidSpace k n m) :=
  (SymmetricGroup.columnTabloidBasis k (twoColumnDiagram n m)).reindex
    (subsetEquivColumnStrict hm).symm

@[simp]
theorem vBasis_apply (k : Type*) [CommRing k] {n m : ℕ} (hm : m ≤ n)
    (S : {S : Finset (Fin (n + m)) // S.card = n}) :
    vBasis k hm S = vBasisVec k hm S := by
  simp [vBasis, vBasisVec, subsetEquivColumnStrict]

/-- Over any field `k`, $\dim_k V_{n,m} = \binom{n + m}{n}$. -/
theorem finrank_twoColumnTabloidSpace (k : Type*) [Field k] {n m : ℕ} (hm : m ≤ n) :
    Module.finrank k (twoColumnTabloidSpace k n m) = Nat.choose (n + m) n := by
  rw [Module.finrank_eq_card_basis (vBasis k hm),
    Fintype.card_congr (Equiv.subtypeEquivRight fun S ↦
      (and_iff_right (Finset.subset_univ S)).symm.trans Finset.mem_powersetCard.symm),
    Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- The coordinate functional $\langle v, v_S \rangle$ extracting the coefficient of $v_S$ in the
basis $\{v_S\}$ of $V_{n,m}$. -/
noncomputable def basisCoeff (k : Type*) [CommRing k] {n m : ℕ} (hm : m ≤ n)
    (v : twoColumnTabloidSpace k n m) (S : {S : Finset (Fin (n + m)) // S.card = n}) : k :=
  (vBasis k hm).repr v S

theorem basisCoeff_def (k : Type*) [CommRing k] {n m : ℕ} (hm : m ≤ n)
    (v : twoColumnTabloidSpace k n m) (S : {S : Finset (Fin (n + m)) // S.card = n}) :
    basisCoeff k hm v S = (vBasis k hm).repr v S := by rfl

/-! ## The maximal Garnir vectors $g_S$ and Lemma `coefth` -/

/-- The maximal Garnir relation $g_S := g^{t_S}_{0, m} \in V_{n,m}$ for an $n$-subset
$S \subseteq \mathrm{Fin}\,(n + m)$. -/
noncomputable def garnirVec (k : Type*) [CommRing k] {n m : ℕ} (hm : m ≤ n)
    (S : {S : Finset (Fin (n + m)) // S.card = n}) : twoColumnTabloidSpace k n m :=
  TauCeti.YoungTableau.fultonGarnir k (twoColumnTableau hm S.1 S.2) 0 m
    (by simp [colLen_twoColumnDiagram_one hm])

theorem garnirVec_def (k : Type*) [CommRing k] {n m : ℕ} (hm : m ≤ n)
    (S : {S : Finset (Fin (n + m)) // S.card = n}) :
    garnirVec k hm S =
      TauCeti.YoungTableau.fultonGarnir k (twoColumnTableau hm S.1 S.2) 0 m
        (by simp [colLen_twoColumnDiagram_one hm]) := by rfl

/-- Any two $n$-element subsets $S, T \subseteq \mathrm{Fin}\,(n + m)$ satisfy
$n - m \le \lvert S \cap T \rvert$. -/
theorem sub_le_card_inter {n m : ℕ} (S T : {S : Finset (Fin (n + m)) // S.card = n}) :
    n - m ≤ (S.1 ∩ T.1).card := by
  have hunion : (S.1 ∪ T.1).card ≤ n + m :=
    (Finset.card_le_univ _).trans (by simp)
  have hadd := Finset.card_union_add_card_inter S.1 T.1
  rw [S.2, T.2] at hadd
  omega

/-- Equivalence identifying `Fin n ⊕ Fin m` with the cells of `twoColumnDiagram n m`. -/
def twoColumnSumEquiv {n m : ℕ} (hm : m ≤ n) :
    Fin n ⊕ Fin m ≃ ↥(twoColumnDiagram n m).cells where
  toFun
    | Sum.inl r => mkTwoColumnCell ((mem_twoColumnDiagram_iff hm).mpr (Or.inl ⟨r.2, rfl⟩))
    | Sum.inr j => mkTwoColumnCell ((mem_twoColumnDiagram_iff hm).mpr (Or.inr ⟨j.2, rfl⟩))
  invFun cell :=
    if hc : (cell : ℕ × ℕ).2 = 0 then
      Sum.inl ⟨(cell : ℕ × ℕ).1, by
        rcases (mem_twoColumnDiagram_iff hm).mp ((YoungDiagram.mem_cells _).mp cell.2) with h | h
        · exact h.1
        · exact absurd (hc ▸ h.2) (by decide)⟩
    else
      Sum.inr ⟨(cell : ℕ × ℕ).1, by
        rcases (mem_twoColumnDiagram_iff hm).mp ((YoungDiagram.mem_cells _).mp cell.2) with h | h
        · exact absurd h.2 hc
        · exact h.1⟩
  left_inv x := by
    cases x <;> rfl
  right_inv cell := by
    by_cases hc : (cell : ℕ × ℕ).2 = 0
    · simp only [hc, ↓reduceDIte, mkTwoColumnCell]
      exact Subtype.ext (Prod.ext rfl hc.symm)
    · have hc1 : (cell : ℕ × ℕ).2 = 1 := by
        rcases (mem_twoColumnDiagram_iff hm).mp ((YoungDiagram.mem_cells _).mp cell.2) with h | h
        · exact absurd h.2 hc
        · exact h.2
      simp only [hc, ↓reduceDIte, mkTwoColumnCell]
      exact Subtype.ext (Prod.ext rfl hc1.symm)

/-- Cell equivalence between `Fin (n + m)` and `twoColumnDiagram n m` (`Fin.castAdd` → column `0`,
`Fin.natAdd` → column `1`). -/
def twoColumnFinSumEquiv {n m : ℕ} (hm : m ≤ n) :
    Fin (n + m) ≃ ↥(twoColumnDiagram n m).cells :=
  finSumFinEquiv.symm.trans (twoColumnSumEquiv hm)

@[simp]
theorem twoColumnFinSumEquiv_castAdd {n m : ℕ} (hm : m ≤ n) (r : Fin n) :
    twoColumnFinSumEquiv hm (Fin.castAdd m r) =
      mkTwoColumnCell ((mem_twoColumnDiagram_iff hm).mpr (Or.inl ⟨r.2, rfl⟩)) := by
  simp [twoColumnFinSumEquiv, twoColumnSumEquiv]

@[simp]
theorem twoColumnFinSumEquiv_natAdd {n m : ℕ} (hm : m ≤ n) (j : Fin m) :
    twoColumnFinSumEquiv hm (Fin.natAdd n j) =
      mkTwoColumnCell ((mem_twoColumnDiagram_iff hm).mpr (Or.inr ⟨j.2, rfl⟩)) := by
  simp [twoColumnFinSumEquiv, twoColumnSumEquiv]

theorem mem_colZeroSubset_iff {n m : ℕ} (hm : m ≤ n)
    (u : TauCeti.YoungTableau (twoColumnDiagram n m)) (x : Fin (n + m)) :
    x ∈ colZeroSubset hm u ↔
      TauCeti.YoungTableau.colIndex u ((twoColumnCardEquiv hm).symm x) = 0 := by
  simp only [colZeroSubset, Finset.mem_image, Finset.mem_univ, true_and,
    TauCeti.YoungTableau.colIndex_def]
  constructor
  · rintro ⟨r, rfl⟩
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rfl
  · intro hc
    let c := u.symm ((twoColumnCardEquiv hm).symm x)
    have hr : (c : ℕ × ℕ).1 < n := by
      rcases (mem_twoColumnDiagram_iff hm).mp ((YoungDiagram.mem_cells _).mp c.2) with h | h
      · exact h.1
      · exact absurd h.2 (by simp [c, hc])
    refine ⟨⟨(c : ℕ × ℕ).1, hr⟩, ?_⟩
    have hcell : mkTwoColumnCell ((mem_twoColumnDiagram_iff hm).mpr (Or.inl ⟨hr, rfl⟩)) = c :=
      Subtype.ext (Prod.ext rfl hc.symm)
    rw [hcell]
    simp [c]

theorem colZeroSubset_sortCol {n m : ℕ} (hm : m ≤ n)
    (u : TauCeti.YoungTableau (twoColumnDiagram n m)) :
    colZeroSubset hm (TauCeti.YoungTableau.sortCol u) = colZeroSubset hm u := by
  ext x
  rw [mem_colZeroSubset_iff, mem_colZeroSubset_iff, ← TauCeti.YoungTableau.relabel_colSortPerm,
    TauCeti.YoungTableau.colIndex_relabel,
    TauCeti.YoungTableau.mem_colSubgroup.mp
      (inv_mem (TauCeti.YoungTableau.colSortPerm_mem_colSubgroup u))]

theorem vBasis_repr_columnTabloid (k : Type*) [CommRing k] {n m : ℕ} (hm : m ≤ n)
    (u : TauCeti.YoungTableau (twoColumnDiagram n m))
    (T : {S : Finset (Fin (n + m)) // S.card = n}) :
    (vBasis k hm).repr (SymmetricGroup.columnTabloid k u) T =
      if colZeroSubset hm u = T.1 then ((Equiv.Perm.sign u.colSortPerm : ℤ) : k) else 0 := by
  let U : {S : Finset (Fin (n + m)) // S.card = n} :=
    ⟨colZeroSubset hm u, card_colZeroSubset hm u⟩
  have hsort : TauCeti.YoungTableau.sortCol u = twoColumnTableau hm U.1 U.2 := by
    have h1 := twoColumnTableau_colZeroSubset hm (TauCeti.YoungTableau.sortCol_isColumnStrict u)
    have hcol : colZeroSubset hm (TauCeti.YoungTableau.sortCol u) = U.1 :=
      colZeroSubset_sortCol hm u
    rw [← h1]
    simp only [hcol]
  have hvec : SymmetricGroup.columnTabloid k u =
      ((Equiv.Perm.sign u.colSortPerm : ℤ) : k) • vBasis k hm U := by
    rw [SymmetricGroup.columnTabloid_eq_sign_smul_sortCol, hsort, vBasis_apply, vBasisVec]
  rw [hvec, map_smul, Finsupp.smul_apply, Module.Basis.repr_self, smul_eq_mul,
    Finsupp.single_apply]
  have hUT : U = T ↔ colZeroSubset hm u = T.1 := Subtype.ext_iff
  by_cases h1 : U = T
  · simp [h1, hUT.mp h1]
  · simp [h1, mt hUT.mpr h1]

theorem neg_one_pow_zeroIndexed_eq_oneIndexed {n m : ℕ}
    {D : Finset (Fin (n + m))} (hD : D.card = n - m) (k : Type*) [Ring k] :
    (-1 : k) ^ ((∑ d ∈ D, (d : ℕ)) + Nat.choose (n - m) 2 + 1) =
      (-1 : k) ^ ((∑ d ∈ D, ((d : ℕ) + 1)) + Nat.choose (n - m + 1) 2 + 1) := by
  have hsum : ∑ d ∈ D, ((d : ℕ) + 1) = (∑ d ∈ D, (d : ℕ)) + (n - m) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, hD, smul_eq_mul, mul_one]
  have hchoose : Nat.choose (n - m + 1) 2 = Nat.choose (n - m) 2 + (n - m) := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
  rw [hsum, hchoose]
  have hexp : ((∑ d ∈ D, (d : ℕ)) + (n - m) + (Nat.choose (n - m) 2 + (n - m)) + 1) =
      ((∑ d ∈ D, (d : ℕ)) + Nat.choose (n - m) 2 + 1) + (n - m) * 2 := by omega
  rw [hexp, pow_add (-1 : k) _ ((n - m) * 2), mul_comm (n - m) 2, pow_mul, neg_one_sq, one_pow,
    mul_one]

end Papers.arxiv_2307_00587
