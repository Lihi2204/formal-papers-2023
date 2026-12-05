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

public import PaperLib.RepresentationTheory.Symmetric.GarnirPresentation
public import Papers.arxiv_2307_00587.TwoColumnSpace

/-!
# Columnwise Two-Column Reduction

This file proves the columnwise two-column reduction for `arXiv:2307.00587`: for any Young diagram
$\mu$, column index $c$, and commutative ring $k$, equality of the column-$c$ maximal and full
Garnir submodules $G^{\mu,\max}_{k,c} = G^\mu_{k,c}$ holds if and only if the corresponding
two-column diagram $2^{\mu'_{c+1}} 1^{\mu'_c - \mu'_{c+1}}$ satisfies $G^{\max}_k = G_k$. It also
records the global reduction across all adjacent column pairs and the resulting Specht-module
presentation $M^\lambda_k / G^{\lambda,\max}_k \cong S^\lambda_k$ whenever
$G^{\lambda,\max}_k = G^\lambda_k$ over a characteristic-zero field.

## Main declarations

* `Papers.arxiv_2307_00587.garnirSubmodule_twoColumnDiagram_eq_garnirColSubmodule_zero`,
  `Papers.arxiv_2307_00587.garnirMaxSubmodule_twoColumnDiagram_eq_garnirMaxColSubmodule_zero`:
  for a two-column diagram, the full and maximal Garnir submodules equal their column-`0` parts.
* `Papers.arxiv_2307_00587.garnirMaxColSubmodule_eq_garnirColSubmodule_of_twoColumn`,
  `Papers.arxiv_2307_00587.garnirMaxSubmodule_twoColumn_eq_of_garnirMaxColSubmodule_eq`,
  `Papers.arxiv_2307_00587.garnirMaxColSubmodule_eq_garnirColSubmodule_iff`:
  columnwise equivalence $G^{\mu,\max}_{k,c} = G^\mu_{k,c} \iff G^{D,\max}_k = G^D_k$ where
  $D = 2^{\mu'_{c+1}} 1^{\mu'_c - \mu'_{c+1}}$.
* `Papers.arxiv_2307_00587.garnirMaxSubmodule_eq_garnirSubmodule_of_forall_twoColumn`:
  global reduction from all adjacent column pairs to the two-column case.
* `Papers.arxiv_2307_00587.garnirMaxQuotientModule_iso_spechtModule_of_eq`:
  deduces $M^\lambda_k / G^{\lambda,\max}_k \cong S^\lambda_k$ from
  $G^{\lambda,\max}_k = G^\lambda_k$.

## Source correspondence

* `Papers.arxiv_2307_00587.garnirMaxColSubmodule_eq_garnirColSubmodule_iff`: two-column
  columnwise reduction `\label{eq:twocoleq}` in `arXiv:2307.00587`.
-/

public section

open CategoryTheory
open scoped BigOperators

namespace Papers.arxiv_2307_00587

/-! ## Columnwise Two-Column Reduction -/

/-- For a two-column diagram, the full Garnir submodule equals its column-`0` component. -/
theorem garnirSubmodule_twoColumnDiagram_eq_garnirColSubmodule_zero
    (k : Type*) [CommRing k] (a b : ℕ) :
    SymmetricGroup.garnirSubmodule k (twoColumnDiagram a b) =
      SymmetricGroup.garnirColSubmodule k (twoColumnDiagram a b) 0 := by
  rw [SymmetricGroup.garnirSubmodule_def]
  refine le_antisymm (iSup_le fun d ↦ ?_) (le_iSup _ 0)
  cases d with
  | zero => exact le_rfl
  | succ d =>
    rw [SymmetricGroup.garnirColSubmodule_eq_bot_of_colLen_eq_zero k _ (d + 1)
      (colLen_twoColumnDiagram_add_two a b d)]
    exact bot_le

/-- For a two-column diagram, the maximal Garnir submodule equals its column-`0` component. -/
theorem garnirMaxSubmodule_twoColumnDiagram_eq_garnirMaxColSubmodule_zero
    (k : Type*) [CommRing k] (a b : ℕ) :
    SymmetricGroup.garnirMaxSubmodule k (twoColumnDiagram a b) =
      SymmetricGroup.garnirMaxColSubmodule k (twoColumnDiagram a b) 0 := by
  rw [SymmetricGroup.garnirMaxSubmodule_def]
  refine le_antisymm (iSup_le fun d ↦ ?_) (le_iSup _ 0)
  cases d with
  | zero => exact le_rfl
  | succ d =>
    rw [SymmetricGroup.garnirMaxColSubmodule_eq_bot_of_colLen_eq_zero k _ (d + 1)
      (colLen_twoColumnDiagram_add_two a b d)]
    exact bot_le

section SliceReduction

private def sliceDiagram (μ : YoungDiagram) (c : ℕ) : YoungDiagram :=
  twoColumnDiagram (μ.colLen c) (μ.colLen (c + 1))

private theorem colLen_succ_le_colLen (μ : YoungDiagram) (c : ℕ) :
    μ.colLen (c + 1) ≤ μ.colLen c :=
  YoungDiagram.colLen_anti μ c (c + 1) (Nat.le_succ c)

private theorem mem_sliceDiagram_iff {μ : YoungDiagram} {c r d : ℕ} :
    (r, d) ∈ sliceDiagram μ c ↔
      (r < μ.colLen c ∧ d = 0) ∨ (r < μ.colLen (c + 1) ∧ d = 1) :=
  mem_twoColumnDiagram_iff (colLen_succ_le_colLen μ c)

private def isSliceCell (μ : YoungDiagram) (c : ℕ) (z : ↥μ.cells) : Prop :=
  (z : ℕ × ℕ).2 = c ∨ (z : ℕ × ℕ).2 = c + 1

private instance instDecidableIsSliceCell (μ : YoungDiagram) (c : ℕ) (z : ↥μ.cells) :
    Decidable (isSliceCell μ c z) :=
  inferInstanceAs (Decidable ((z : ℕ × ℕ).2 = c ∨ (z : ℕ × ℕ).2 = c + 1))

private def sliceCell {μ : YoungDiagram} {c : ℕ}
    (x : ↥(sliceDiagram μ c).cells) : ↥μ.cells :=
  ⟨((x : ℕ × ℕ).1, c + (x : ℕ × ℕ).2), by
    rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_colLen]
    rcases mem_sliceDiagram_iff.mp ((YoungDiagram.mem_cells _).mp x.2) with ⟨hr, hd⟩ | ⟨hr, hd⟩
    · simp [hd, hr]
    · simp [hd, hr]⟩

private theorem sliceCell_injective {μ : YoungDiagram} {c : ℕ} :
    Function.Injective (sliceCell (μ := μ) (c := c)) := by
  intro x y h
  have h1 : (x : ℕ × ℕ).1 = (y : ℕ × ℕ).1 := congrArg (fun z : ↥μ.cells ↦ (z : ℕ × ℕ).1) h
  have h2 : c + (x : ℕ × ℕ).2 = c + (y : ℕ × ℕ).2 :=
    congrArg (fun z : ↥μ.cells ↦ (z : ℕ × ℕ).2) h
  exact Subtype.ext (Prod.ext h1 (Nat.add_left_cancel h2))

private theorem isSliceCell_sliceCell {μ : YoungDiagram} {c : ℕ}
    (x : ↥(sliceDiagram μ c).cells) : isSliceCell μ c (sliceCell x) := by
  rcases mem_sliceDiagram_iff.mp ((YoungDiagram.mem_cells _).mp x.2) with ⟨_, hd⟩ | ⟨_, hd⟩
  · left; simp [sliceCell, hd]
  · right; simp [sliceCell, hd]

private def sliceCellInv {μ : YoungDiagram} {c : ℕ}
    (z : ↥μ.cells) (hz : isSliceCell μ c z) : ↥(sliceDiagram μ c).cells :=
  ⟨((z : ℕ × ℕ).1, (z : ℕ × ℕ).2 - c), by
    rw [YoungDiagram.mem_cells, mem_sliceDiagram_iff]
    have hlt : (z : ℕ × ℕ).1 < μ.colLen (z : ℕ × ℕ).2 :=
      YoungDiagram.mem_iff_lt_colLen.mp ((YoungDiagram.mem_cells _).mp z.2)
    rcases hz with h | h
    · left; exact ⟨h ▸ hlt, by omega⟩
    · right; exact ⟨h ▸ hlt, by omega⟩⟩

private theorem sliceCell_sliceCellInv {μ : YoungDiagram} {c : ℕ}
    (z : ↥μ.cells) (hz : isSliceCell μ c z) :
    sliceCell (sliceCellInv z hz) = z := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · rcases hz with h | h <;> simp [sliceCell, sliceCellInv, h]

private theorem sliceCellInv_sliceCell {μ : YoungDiagram} {c : ℕ}
    (x : ↥(sliceDiagram μ c).cells) (hx : isSliceCell μ c (sliceCell x)) :
    sliceCellInv (sliceCell x) hx = x :=
  sliceCell_injective (sliceCell_sliceCellInv (sliceCell x) hx)

private noncomputable def defaultTableau (μ : YoungDiagram) : TauCeti.YoungTableau μ :=
  Fintype.equivFinOfCardEq (Fintype.card_coe μ.cells)

private def liftCellPerm {μ : YoungDiagram} {c : ℕ}
    (s₀ s : TauCeti.YoungTableau (sliceDiagram μ c)) : Equiv.Perm ↥μ.cells where
  toFun z :=
    if hz : isSliceCell μ c z then sliceCell (s₀.symm (s (sliceCellInv z hz))) else z
  invFun z :=
    if hz : isSliceCell μ c z then sliceCell (s.symm (s₀ (sliceCellInv z hz))) else z
  left_inv z := by
    by_cases hz : isSliceCell μ c z
    · simp only [hz, ↓reduceDIte, isSliceCell_sliceCell, sliceCellInv_sliceCell,
        Equiv.apply_symm_apply, Equiv.symm_apply_apply, sliceCell_sliceCellInv]
    · simp [hz]
  right_inv z := by
    by_cases hz : isSliceCell μ c z
    · simp only [hz, ↓reduceDIte, isSliceCell_sliceCell, sliceCellInv_sliceCell,
        Equiv.apply_symm_apply, Equiv.symm_apply_apply, sliceCell_sliceCellInv]
    · simp [hz]

private theorem liftCellPerm_sliceCell {μ : YoungDiagram} {c : ℕ}
    (s₀ s : TauCeti.YoungTableau (sliceDiagram μ c)) (x : ↥(sliceDiagram μ c).cells) :
    liftCellPerm s₀ s (sliceCell x) = sliceCell (s₀.symm (s x)) := by
  simp [liftCellPerm, isSliceCell_sliceCell, sliceCellInv_sliceCell]

private theorem liftCellPerm_other {μ : YoungDiagram} {c : ℕ}
    (s₀ s : TauCeti.YoungTableau (sliceDiagram μ c)) {z : ↥μ.cells}
    (hz : ¬ isSliceCell μ c z) :
    liftCellPerm s₀ s z = z := by
  simp [liftCellPerm, hz]

private theorem liftCellPerm_self {μ : YoungDiagram} {c : ℕ}
    (s₀ : TauCeti.YoungTableau (sliceDiagram μ c)) :
    liftCellPerm s₀ s₀ = 1 := by
  refine Equiv.ext fun z ↦ ?_
  by_cases hz : isSliceCell μ c z
  · simp [liftCellPerm, sliceCell_sliceCellInv]
  · simp [liftCellPerm, hz]

private def liftTableau {μ : YoungDiagram} {c : ℕ}
    (t₀ : TauCeti.YoungTableau μ) (s₀ s : TauCeti.YoungTableau (sliceDiagram μ c)) :
    TauCeti.YoungTableau μ :=
  (liftCellPerm s₀ s).trans t₀

private theorem liftTableau_self {μ : YoungDiagram} {c : ℕ}
    (t₀ : TauCeti.YoungTableau μ) (s₀ : TauCeti.YoungTableau (sliceDiagram μ c)) :
    liftTableau t₀ s₀ s₀ = t₀ := by
  ext z
  simp [liftTableau, liftCellPerm_self]

private theorem liftTableau_relabel_swap {μ : YoungDiagram} {c : ℕ}
    (t₀ : TauCeti.YoungTableau μ) (s₀ s : TauCeti.YoungTableau (sliceDiagram μ c))
    (x y : Fin (sliceDiagram μ c).card) :
    liftTableau t₀ s₀ (TauCeti.YoungTableau.relabel (Equiv.swap x y) s) =
      TauCeti.YoungTableau.relabel
        (Equiv.swap (liftTableau t₀ s₀ s (sliceCell (s.symm x)))
          (liftTableau t₀ s₀ s (sliceCell (s.symm y))))
        (liftTableau t₀ s₀ s) := by
  refine Equiv.ext fun z ↦ ?_
  simp only [liftTableau, Equiv.trans_apply, TauCeti.YoungTableau.relabel_apply]
  by_cases hz : isSliceCell μ c z
  · set u := sliceCellInv z hz
    have hzu : z = sliceCell u := (sliceCell_sliceCellInv z hz).symm
    rw [hzu]
    simp only [liftCellPerm_sliceCell, TauCeti.YoungTableau.relabel_apply, Equiv.apply_symm_apply]
    by_cases hux : s u = x
    · rw [hux, Equiv.swap_apply_left, Equiv.swap_apply_left]
    · by_cases huy : s u = y
      · rw [huy, Equiv.swap_apply_right, Equiv.swap_apply_right]
      · rw [Equiv.swap_apply_of_ne_of_ne hux huy]
        have hne1 : t₀ (sliceCell (s₀.symm (s u))) ≠ t₀ (sliceCell (s₀.symm x)) :=
          fun heq ↦ hux (s₀.symm.injective (sliceCell_injective (t₀.injective heq)))
        have hne2 : t₀ (sliceCell (s₀.symm (s u))) ≠ t₀ (sliceCell (s₀.symm y)) :=
          fun heq ↦ huy (s₀.symm.injective (sliceCell_injective (t₀.injective heq)))
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
  · rw [liftCellPerm_other s₀ _ hz, liftCellPerm_other s₀ _ hz]
    have hne1 : t₀ z ≠ t₀ (liftCellPerm s₀ s (sliceCell (s.symm x))) := by
      intro heq
      have h1 := t₀.injective heq
      rw [liftCellPerm_sliceCell] at h1
      exact hz (h1 ▸ isSliceCell_sliceCell _)
    have hne2 : t₀ z ≠ t₀ (liftCellPerm s₀ s (sliceCell (s.symm y))) := by
      intro heq
      have h1 := t₀.injective heq
      rw [liftCellPerm_sliceCell] at h1
      exact hz (h1 ▸ isSliceCell_sliceCell _)
    rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]

private noncomputable def rawLiftMap (k : Type*) [CommRing k] {μ : YoungDiagram} {c : ℕ}
    (t₀ : TauCeti.YoungTableau μ) (s₀ : TauCeti.YoungTableau (sliceDiagram μ c)) :
    (TauCeti.YoungTableau (sliceDiagram μ c) →₀ k) →ₗ[k] SymmetricGroup.columnTabloidSpace k μ :=
  Finsupp.linearCombination k fun s ↦ SymmetricGroup.columnTabloid k (liftTableau t₀ s₀ s)

private theorem columnRelationSubmodule_le_ker_rawLiftMap (k : Type*) [CommRing k]
    {μ : YoungDiagram} {c : ℕ}
    (t₀ : TauCeti.YoungTableau μ) (s₀ : TauCeti.YoungTableau (sliceDiagram μ c)) :
    SymmetricGroup.columnRelationSubmodule k (sliceDiagram μ c) ≤
      LinearMap.ker (rawLiftMap k t₀ s₀) := by
  rw [SymmetricGroup.columnRelationSubmodule_def, Submodule.span_le]
  rintro _ ⟨s, x, y, hxy, hcol, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, map_add, rawLiftMap,
    Finsupp.linearCombination_single, one_smul, Finsupp.linearCombination_single, one_smul,
    liftTableau_relabel_swap]
  have hne : liftTableau t₀ s₀ s (sliceCell (s.symm x)) ≠
      liftTableau t₀ s₀ s (sliceCell (s.symm y)) := fun h ↦
    hxy (s.symm.injective (sliceCell_injective ((liftTableau t₀ s₀ s).injective h)))
  have hcol' : TauCeti.YoungTableau.colIndex (liftTableau t₀ s₀ s)
        (liftTableau t₀ s₀ s (sliceCell (s.symm x))) =
      TauCeti.YoungTableau.colIndex (liftTableau t₀ s₀ s)
        (liftTableau t₀ s₀ s (sliceCell (s.symm y))) := by
    rw [TauCeti.YoungTableau.colIndex_apply, TauCeti.YoungTableau.colIndex_apply]
    simp only [sliceCell]
    rw [TauCeti.YoungTableau.colIndex_def, TauCeti.YoungTableau.colIndex_def] at hcol
    omega
  rw [SymmetricGroup.columnTabloid_relabel_swap_of_colIndex_eq k hne hcol', add_neg_cancel]

private noncomputable def liftLinearMap (k : Type*) [CommRing k] {μ : YoungDiagram} {c : ℕ}
    (t₀ : TauCeti.YoungTableau μ) (s₀ : TauCeti.YoungTableau (sliceDiagram μ c)) :
    SymmetricGroup.columnTabloidSpace k (sliceDiagram μ c) →ₗ[k]
      SymmetricGroup.columnTabloidSpace k μ :=
  Submodule.liftQ _ (rawLiftMap k t₀ s₀) (columnRelationSubmodule_le_ker_rawLiftMap k t₀ s₀)

private theorem liftLinearMap_columnTabloid (k : Type*) [CommRing k] {μ : YoungDiagram} {c : ℕ}
    (t₀ : TauCeti.YoungTableau μ) (s₀ s : TauCeti.YoungTableau (sliceDiagram μ c)) :
    liftLinearMap k t₀ s₀ (SymmetricGroup.columnTabloid k s) =
      SymmetricGroup.columnTabloid k (liftTableau t₀ s₀ s) := by
  rw [SymmetricGroup.columnTabloid_def, liftLinearMap, Submodule.liftQ_apply, rawLiftMap,
    Finsupp.linearCombination_single, one_smul]

private theorem colLen_sliceDiagram_zero (μ : YoungDiagram) (c : ℕ) :
    (sliceDiagram μ c).colLen 0 = μ.colLen c :=
  colLen_twoColumnDiagram_zero (μ.colLen c) (μ.colLen (c + 1))

private theorem colLen_sliceDiagram_one (μ : YoungDiagram) (c : ℕ) :
    (sliceDiagram μ c).colLen 1 = μ.colLen (c + 1) :=
  colLen_twoColumnDiagram_one (colLen_succ_le_colLen μ c)

private def castColZeroFinset {μ : YoungDiagram} {c : ℕ}
    (I : Finset (Fin ((sliceDiagram μ c).colLen 0))) : Finset (Fin (μ.colLen c)) :=
  I.map (Fin.castOrderIso (colLen_sliceDiagram_zero μ c)).toEmbedding

private theorem card_castColZeroFinset {μ : YoungDiagram} {c : ℕ}
    (I : Finset (Fin ((sliceDiagram μ c).colLen 0))) :
    (castColZeroFinset I).card = I.card :=
  Finset.card_map _

private theorem orderEmbOfFin_castColZeroFinset {μ : YoungDiagram} {c k' : ℕ}
    (I : Finset (Fin ((sliceDiagram μ c).colLen 0))) (hI : I.card = k') (j : Fin k') :
    (((castColZeroFinset I).orderEmbOfFin (by rw [card_castColZeroFinset, hI]) j :
      Fin (μ.colLen c)) : ℕ) =
      ((I.orderEmbOfFin hI j : Fin ((sliceDiagram μ c).colLen 0)) : ℕ) := by
  let e := Fin.castOrderIso (colLen_sliceDiagram_zero μ c)
  have hmem : ∀ i : Fin k', e (I.orderEmbOfFin hI i) ∈ castColZeroFinset I := fun i ↦
    Finset.mem_map_of_mem _ (Finset.orderEmbOfFin_mem I hI i)
  have hmono : StrictMono (fun i : Fin k' ↦ e (I.orderEmbOfFin hI i)) :=
    e.strictMono.comp (I.orderEmbOfFin hI).strictMono
  have hunique := Finset.orderEmbOfFin_unique
    (s := castColZeroFinset I) (by rw [card_castColZeroFinset, hI]) hmem hmono
  have hj := congrFun hunique j
  exact congrArg Fin.val hj.symm

private theorem colExchangeCellPerm_sliceCell {μ : YoungDiagram} {c k' : ℕ}
    (hk : k' ≤ μ.colLen (c + 1)) (hkD : k' ≤ (sliceDiagram μ c).colLen 1)
    (I : Finset (Fin ((sliceDiagram μ c).colLen 0))) (hI : I.card = k')
    (x : ↥(sliceDiagram μ c).cells) :
    SymmetricGroup.colExchangeCellPerm μ c k' hk
        (castColZeroFinset I) (by rw [card_castColZeroFinset, hI]) (sliceCell x) =
      sliceCell (SymmetricGroup.colExchangeCellPerm (sliceDiagram μ c) 0 k' hkD I hI x) := by
  have hI' : (castColZeroFinset I).card = k' := by rw [card_castColZeroFinset, hI]
  rcases x with ⟨⟨r, d⟩, hx⟩
  rcases mem_sliceDiagram_iff.mp ((YoungDiagram.mem_cells _).mp hx) with ⟨hr, rfl⟩ | ⟨hr, rfl⟩
  · have hrD : r < (sliceDiagram μ c).colLen 0 := by rw [colLen_sliceDiagram_zero]; exact hr
    by_cases hmem : (⟨r, hrD⟩ : Fin ((sliceDiagram μ c).colLen 0)) ∈ I
    · have hmem_range : (⟨r, hrD⟩ : Fin ((sliceDiagram μ c).colLen 0)) ∈
          Set.range (I.orderEmbOfFin hI) := by
        rw [Finset.range_orderEmbOfFin]
        exact hmem
      obtain ⟨j, hj⟩ := hmem_range
      have hrj : (I.orderEmbOfFin hI j : ℕ) = r := congrArg Fin.val hj
      have hrj' : ((castColZeroFinset I).orderEmbOfFin hI' j : ℕ) = r := by
        rw [orderEmbOfFin_castColZeroFinset I hI j, hrj]
      have hx1 : (⟨(r, 0), hx⟩ : ↥(sliceDiagram μ c).cells) =
          ⟨((I.orderEmbOfFin hI j : ℕ), 0), (YoungDiagram.mem_cells _).mpr
            (YoungDiagram.mem_iff_lt_colLen.mpr (I.orderEmbOfFin hI j).2)⟩ :=
        Subtype.ext (Prod.ext hrj.symm rfl)
      have hx2 : sliceCell (⟨(r, 0), hx⟩ : ↥(sliceDiagram μ c).cells) =
          ⟨(((castColZeroFinset I).orderEmbOfFin hI' j : ℕ), c), (YoungDiagram.mem_cells _).mpr
            (YoungDiagram.mem_iff_lt_colLen.mpr
              ((castColZeroFinset I).orderEmbOfFin hI' j).2)⟩ :=
        Subtype.ext (Prod.ext hrj'.symm (Nat.add_zero c))
      rw [hx2, hx1, SymmetricGroup.colExchangeCellPerm_apply_orderEmb,
        SymmetricGroup.colExchangeCellPerm_apply_orderEmb]
      rfl
    · have hnotmem : (⟨r, hr⟩ : Fin (μ.colLen c)) ∉ castColZeroFinset I := by
        intro h
        rcases Finset.mem_map.mp h with ⟨r', hr', heq⟩
        have : r' = ⟨r, hrD⟩ := Fin.ext (by simpa using congrArg Fin.val heq)
        exact hmem (this ▸ hr')
      rw [SymmetricGroup.colExchangeCellPerm_apply_other,
        SymmetricGroup.colExchangeCellPerm_apply_other]
      · intro _ hr'; exact hmem
      · intro h0; simp at h0
      · intro _ hr'; exact hnotmem
      · intro h0; simp [sliceCell] at h0
  · by_cases hlt : r < k'
    · set j : Fin k' := ⟨r, hlt⟩
      have hx1 : (⟨(r, 1), hx⟩ : ↥(sliceDiagram μ c).cells) =
          ⟨((j : ℕ), 0 + 1), (YoungDiagram.mem_cells _).mpr
            (YoungDiagram.mem_iff_lt_colLen.mpr (lt_of_lt_of_le j.2 hkD))⟩ := rfl
      have hx2 : sliceCell (⟨(r, 1), hx⟩ : ↥(sliceDiagram μ c).cells) =
          ⟨((j : ℕ), c + 1), (YoungDiagram.mem_cells _).mpr
            (YoungDiagram.mem_iff_lt_colLen.mpr (lt_of_lt_of_le j.2 hk))⟩ := rfl
      rw [hx2, hx1, SymmetricGroup.colExchangeCellPerm_apply_col_succ,
        SymmetricGroup.colExchangeCellPerm_apply_col_succ]
      apply Subtype.ext
      apply Prod.ext
      · exact orderEmbOfFin_castColZeroFinset I hI j
      · simp [sliceCell]
    · rw [SymmetricGroup.colExchangeCellPerm_apply_other,
        SymmetricGroup.colExchangeCellPerm_apply_other]
      · intro h0; simp at h0
      · intro _; exact Nat.not_lt.mp hlt
      · intro h0; simp [sliceCell] at h0
      · intro _; exact Nat.not_lt.mp hlt

private theorem liftTableau_colExchange {μ : YoungDiagram} {c k' : ℕ}
    (t₀ : TauCeti.YoungTableau μ) (s₀ s : TauCeti.YoungTableau (sliceDiagram μ c))
    (hk : k' ≤ μ.colLen (c + 1)) (hkD : k' ≤ (sliceDiagram μ c).colLen 1)
    (I : Finset (Fin ((sliceDiagram μ c).colLen 0))) (hI : I.card = k') :
    liftTableau t₀ s₀ (TauCeti.YoungTableau.colExchange s 0 k' hkD I hI) =
      TauCeti.YoungTableau.colExchange (liftTableau t₀ s₀ s) c k' hk
        (castColZeroFinset I) (by rw [card_castColZeroFinset, hI]) := by
  ext z
  simp only [liftTableau, Equiv.trans_apply, TauCeti.YoungTableau.colExchange_apply]
  congr 1
  by_cases hz : isSliceCell μ c z
  · set u := sliceCellInv z hz
    have hzu : z = sliceCell u := (sliceCell_sliceCellInv z hz).symm
    rw [hzu, colExchangeCellPerm_sliceCell hk hkD I hI u,
      liftCellPerm_sliceCell, liftCellPerm_sliceCell, TauCeti.YoungTableau.colExchange_apply]
  · have hfix : SymmetricGroup.colExchangeCellPerm μ c k' hk (castColZeroFinset I)
        (by rw [card_castColZeroFinset, hI]) z = z := by
      apply SymmetricGroup.colExchangeCellPerm_apply_other
      · intro hc; exact absurd (Or.inl hc) hz
      · intro hc; exact absurd (Or.inr hc) hz
    rw [hfix, liftCellPerm_other s₀ _ hz, liftCellPerm_other s₀ _ hz]

private theorem liftLinearMap_fultonGarnir (k : Type*) [CommRing k] {μ : YoungDiagram} {c k' : ℕ}
    (t₀ : TauCeti.YoungTableau μ) (s₀ s : TauCeti.YoungTableau (sliceDiagram μ c))
    (hk : k' ≤ μ.colLen (c + 1)) (hkD : k' ≤ (sliceDiagram μ c).colLen 1) :
    liftLinearMap k t₀ s₀ (TauCeti.YoungTableau.fultonGarnir k s 0 k' hkD) =
      TauCeti.YoungTableau.fultonGarnir k (liftTableau t₀ s₀ s) c k' hk := by
  rw [TauCeti.YoungTableau.fultonGarnir_def, TauCeti.YoungTableau.fultonGarnir_def,
    map_sub, map_sum, liftLinearMap_columnTabloid]
  congr 1
  let e : {I : Finset (Fin ((sliceDiagram μ c).colLen 0)) // I.card = k'} ≃
      {I : Finset (Fin (μ.colLen c)) // I.card = k'} :=
    Equiv.subtypeEquiv
      ((Fin.castOrderIso (colLen_sliceDiagram_zero μ c)).toEquiv.finsetCongr)
      fun I ↦ by simp [Equiv.finsetCongr_apply]
  refine Finset.sum_equiv e (fun _ ↦ by simp) fun I _ ↦ ?_
  rw [liftLinearMap_columnTabloid, liftTableau_colExchange t₀ s₀ s hk hkD I.1 I.2]
  have heI : (e I).1 = castColZeroFinset I.1 := by
    simp [e, castColZeroFinset, Equiv.finsetCongr_apply]
  simp only [heI]

/-! ### Projection map `π` for the forward implication -/

private def outerMatch {μ : YoungDiagram} {c : ℕ}
    (t₀ t : TauCeti.YoungTableau μ) : Prop :=
  ∀ z : ↥μ.cells, ¬ isSliceCell μ c z → (t₀.symm (t z) : ℕ × ℕ).2 = (z : ℕ × ℕ).2

private instance instDecidableOuterMatch {μ : YoungDiagram} {c : ℕ}
    (t₀ t : TauCeti.YoungTableau μ) : Decidable (outerMatch (c := c) t₀ t) :=
  inferInstanceAs (Decidable (∀ z : ↥μ.cells, ¬ isSliceCell μ c z →
    (t₀.symm (t z) : ℕ × ℕ).2 = (z : ℕ × ℕ).2))

private theorem outerMatch_iff_slice {μ : YoungDiagram} {c : ℕ}
    {t₀ t : TauCeti.YoungTableau μ} (h : outerMatch (c := c) t₀ t) (z : ↥μ.cells) :
    isSliceCell μ c (t₀.symm (t z)) ↔ isSliceCell μ c z := by
  let f : {z : ↥μ.cells // ¬ isSliceCell μ c z} → {z : ↥μ.cells // ¬ isSliceCell μ c z} :=
    fun z ↦ ⟨t₀.symm (t z.1), fun hslice ↦ by
      have hcol := h z.1 z.2
      rcases hslice with h1 | h1
      · exact z.2 (Or.inl (hcol ▸ h1))
      · exact z.2 (Or.inr (hcol ▸ h1))⟩
  have hf_inj : Function.Injective f := fun z₁ z₂ heq ↦
    Subtype.ext (t.injective (t₀.symm.injective (congrArg Subtype.val heq)))
  have hf_surj : Function.Surjective f := Finite.surjective_of_injective hf_inj
  constructor
  · intro hs
    by_contra hns
    have hcol := h z hns
    rcases hs with h1 | h1
    · exact hns (Or.inl (hcol ▸ h1))
    · exact hns (Or.inr (hcol ▸ h1))
  · intro hs
    by_contra hns
    obtain ⟨w, hw⟩ := hf_surj ⟨t₀.symm (t z), hns⟩
    have hwz : w.1 = z := t.injective (t₀.symm.injective (congrArg Subtype.val hw))
    exact w.2 (hwz ▸ hs)

private theorem outerMatch_iff_slice_symm {μ : YoungDiagram} {c : ℕ}
    {t₀ t : TauCeti.YoungTableau μ} (h : outerMatch (c := c) t₀ t) (z : ↥μ.cells) :
    isSliceCell μ c (t.symm (t₀ z)) ↔ isSliceCell μ c z := by
  have h1 := outerMatch_iff_slice h (t.symm (t₀ z))
  simpa using h1.symm

private def outerPerm {μ : YoungDiagram} {c : ℕ}
    (t₀ t : TauCeti.YoungTableau μ) (h : outerMatch (c := c) t₀ t) :
    Equiv.Perm ↥μ.cells where
  toFun z := if isSliceCell μ c z then z else t₀.symm (t z)
  invFun z := if isSliceCell μ c z then z else t.symm (t₀ z)
  left_inv z := by
    by_cases hz : isSliceCell μ c z
    · simp [hz]
    · have h1 : ¬ isSliceCell μ c (t₀.symm (t z)) := mt (outerMatch_iff_slice h z).mp hz
      simp [hz, h1]
  right_inv z := by
    by_cases hz : isSliceCell μ c z
    · simp [hz]
    · have h1 : ¬ isSliceCell μ c (t.symm (t₀ z)) := mt (outerMatch_iff_slice_symm h z).mp hz
      simp [hz, h1]

private def innerPerm {μ : YoungDiagram} {c : ℕ}
    (t₀ t : TauCeti.YoungTableau μ) (h : outerMatch (c := c) t₀ t) :
    Equiv.Perm ↥(sliceDiagram μ c).cells where
  toFun x := sliceCellInv (t₀.symm (t (sliceCell x)))
    ((outerMatch_iff_slice h (sliceCell x)).mpr (isSliceCell_sliceCell x))
  invFun x := sliceCellInv (t.symm (t₀ (sliceCell x)))
    ((outerMatch_iff_slice_symm h (sliceCell x)).mpr (isSliceCell_sliceCell x))
  left_inv x := by
    apply sliceCell_injective
    rw [sliceCell_sliceCellInv, sliceCell_sliceCellInv, Equiv.apply_symm_apply,
      Equiv.symm_apply_apply]
  right_inv x := by
    apply sliceCell_injective
    rw [sliceCell_sliceCellInv, sliceCell_sliceCellInv, Equiv.apply_symm_apply,
      Equiv.symm_apply_apply]

private def projTableau {μ : YoungDiagram} {c : ℕ}
    (t₀ t : TauCeti.YoungTableau μ) (s₀ : TauCeti.YoungTableau (sliceDiagram μ c))
    (h : outerMatch (c := c) t₀ t) : TauCeti.YoungTableau (sliceDiagram μ c) :=
  (innerPerm t₀ t h).trans s₀

private theorem outerMatch_relabel_swap_iff {μ : YoungDiagram} {c : ℕ}
    (t₀ t : TauCeti.YoungTableau μ) {x y : Fin μ.card}
    (hcol : TauCeti.YoungTableau.colIndex t x = TauCeti.YoungTableau.colIndex t y) :
    outerMatch (c := c) t₀ (TauCeti.YoungTableau.relabel (Equiv.swap x y) t) ↔
      outerMatch (c := c) t₀ t := by
  have hcol_uv : (t.symm x : ℕ × ℕ).2 = (t.symm y : ℕ × ℕ).2 := by
    simpa [TauCeti.YoungTableau.colIndex_def] using hcol
  have hswap_eq : ∀ z : ↥μ.cells,
      TauCeti.YoungTableau.relabel (Equiv.swap x y) t z = t (Equiv.swap (t.symm x) (t.symm y) z) :=
    fun z ↦ by
      rw [TauCeti.YoungTableau.relabel_apply]
      by_cases hzx : z = t.symm x
      · subst hzx; simp
      · by_cases hzy : z = t.symm y
        · subst hzy; simp
        · rw [Equiv.swap_apply_of_ne_of_ne hzx hzy,
            Equiv.swap_apply_of_ne_of_ne (fun h ↦ hzx (t.injective (by simpa using h)))
              (fun h ↦ hzy (t.injective (by simpa using h)))]
  have hcol_swap : ∀ z : ↥μ.cells,
      (Equiv.swap (t.symm x) (t.symm y) z : ℕ × ℕ).2 = (z : ℕ × ℕ).2 := fun z ↦ by
    by_cases hzx : z = t.symm x
    · subst hzx; simp [hcol_uv]
    · by_cases hzy : z = t.symm y
      · subst hzy; simp [hcol_uv]
      · rw [Equiv.swap_apply_of_ne_of_ne hzx hzy]
  have hslice_swap : ∀ z : ↥μ.cells,
      isSliceCell μ c (Equiv.swap (t.symm x) (t.symm y) z) ↔ isSliceCell μ c z := fun z ↦ by
    simp [isSliceCell, hcol_swap z]
  constructor
  · intro h' z hz
    have hw := h' (Equiv.swap (t.symm x) (t.symm y) z) (by rwa [hslice_swap])
    rw [hswap_eq, Equiv.swap_apply_self, hcol_swap] at hw
    exact hw
  · intro h z hz
    rw [hswap_eq, h (Equiv.swap (t.symm x) (t.symm y) z) (by rwa [hslice_swap]), hcol_swap]

private noncomputable def rawProjMap (k : Type*) [CommRing k] {μ : YoungDiagram} {c : ℕ}
    (t₀ : TauCeti.YoungTableau μ) (s₀ : TauCeti.YoungTableau (sliceDiagram μ c)) :
    (TauCeti.YoungTableau μ →₀ k) →ₗ[k]
      SymmetricGroup.columnTabloidSpace k (sliceDiagram μ c) :=
  Finsupp.linearCombination k fun t ↦
    if h : outerMatch (c := c) t₀ t then
      ((Equiv.Perm.sign (outerPerm t₀ t h) : ℤ) : k) •
        SymmetricGroup.columnTabloid k (projTableau t₀ t s₀ h)
    else 0

private theorem columnRelationSubmodule_le_ker_rawProjMap (k : Type*) [CommRing k]
    {μ : YoungDiagram} {c : ℕ}
    (t₀ : TauCeti.YoungTableau μ) (s₀ : TauCeti.YoungTableau (sliceDiagram μ c)) :
    SymmetricGroup.columnRelationSubmodule k μ ≤ LinearMap.ker (rawProjMap k t₀ s₀) := by
  rw [SymmetricGroup.columnRelationSubmodule_def, Submodule.span_le]
  rintro _ ⟨t, x, y, hxy, hcol, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, map_add, rawProjMap,
    Finsupp.linearCombination_single, one_smul, Finsupp.linearCombination_single, one_smul]
  set t' := TauCeti.YoungTableau.relabel (Equiv.swap x y) t
  have hiff := outerMatch_relabel_swap_iff (c := c) t₀ t hcol
  by_cases h : outerMatch (c := c) t₀ t
  · have h' : outerMatch (c := c) t₀ t' := hiff.mpr h
    simp only [h, h', ↓reduceDIte]
    set u := t.symm x
    set v := t.symm y
    have huv : u ≠ v := fun heq ↦ hxy (t.symm.injective heq)
    have hcol_uv : (u : ℕ × ℕ).2 = (v : ℕ × ℕ).2 := by
      simpa [u, v, TauCeti.YoungTableau.colIndex_def] using hcol
    have ht'_apply : ∀ z : ↥μ.cells, t' z = t (Equiv.swap u v z) := fun z ↦ by
      rw [TauCeti.YoungTableau.relabel_apply]
      by_cases hzu : z = u
      · subst hzu; simp [u, v]
      · by_cases hzv : z = v
        · subst hzv; simp [u, v]
        · rw [Equiv.swap_apply_of_ne_of_ne hzu hzv,
            Equiv.swap_apply_of_ne_of_ne (fun h1 ↦ hzu (t.injective (by simpa [u] using h1)))
              (fun h1 ↦ hzv (t.injective (by simpa [v] using h1)))]
    by_cases hus : isSliceCell μ c u
    · have hvs : isSliceCell μ c v := by simp only [isSliceCell, ← hcol_uv]; exact hus
      have hop : outerPerm t₀ t' h' = outerPerm t₀ t h := by
        refine Equiv.ext fun z ↦ ?_
        simp only [outerPerm, Equiv.coe_fn_mk]
        split_ifs with hzs
        · rfl
        · have hzu : z ≠ u := fun h1 ↦ hzs (h1 ▸ hus)
          have hzv : z ≠ v := fun h1 ↦ hzs (h1 ▸ hvs)
          rw [ht'_apply, Equiv.swap_apply_of_ne_of_ne hzu hzv]
      set uD := sliceCellInv u hus
      set vD := sliceCellInv v hvs
      have huvD : uD ≠ vD := fun heq ↦ huv (by
        rw [← sliceCell_sliceCellInv u hus, ← sliceCell_sliceCellInv v hvs]
        exact congrArg sliceCell heq)
      have hproj : projTableau t₀ t' s₀ h' =
          TauCeti.YoungTableau.relabel
            (Equiv.swap (projTableau t₀ t s₀ h uD) (projTableau t₀ t s₀ h vD))
            (projTableau t₀ t s₀ h) := by
        ext w
        simp only [projTableau, Equiv.trans_apply, TauCeti.YoungTableau.relabel_apply]
        have hinner : innerPerm t₀ t' h' w = innerPerm t₀ t h (Equiv.swap uD vD w) := by
          apply sliceCell_injective
          simp only [innerPerm, Equiv.coe_fn_mk, sliceCell_sliceCellInv]
          rw [ht'_apply]
          congr 2
          by_cases hwu : w = uD
          · subst hwu
            rw [Equiv.swap_apply_left, sliceCell_sliceCellInv, Equiv.swap_apply_left,
              sliceCell_sliceCellInv]
          · by_cases hwv : w = vD
            · subst hwv
              rw [Equiv.swap_apply_right, sliceCell_sliceCellInv, Equiv.swap_apply_right,
                sliceCell_sliceCellInv]
            · rw [Equiv.swap_apply_of_ne_of_ne hwu hwv,
                Equiv.swap_apply_of_ne_of_ne
                  (fun h1 ↦ hwu (sliceCell_injective (by rw [h1, sliceCell_sliceCellInv])))
                  (fun h1 ↦ hwv (sliceCell_injective (by rw [h1, sliceCell_sliceCellInv])))]
        rw [hinner]
        by_cases hwu : w = uD
        · subst hwu; simp
        · by_cases hwv : w = vD
          · subst hwv; simp
          · rw [Equiv.swap_apply_of_ne_of_ne hwu hwv,
              Equiv.swap_apply_of_ne_of_ne
                (fun h1 ↦ hwu ((innerPerm t₀ t h).injective (s₀.injective h1)))
                (fun h1 ↦ hwv ((innerPerm t₀ t h).injective (s₀.injective h1)))]
      have hneD : projTableau t₀ t s₀ h uD ≠ projTableau t₀ t s₀ h vD := fun heq ↦
        huvD ((projTableau t₀ t s₀ h).injective heq)
      have hcolD : TauCeti.YoungTableau.colIndex (projTableau t₀ t s₀ h)
            (projTableau t₀ t s₀ h uD) =
          TauCeti.YoungTableau.colIndex (projTableau t₀ t s₀ h)
            (projTableau t₀ t s₀ h vD) := by
        rw [TauCeti.YoungTableau.colIndex_apply, TauCeti.YoungTableau.colIndex_apply]
        simp only [uD, vD, sliceCellInv, hcol_uv]
      rw [hop, hproj, SymmetricGroup.columnTabloid_relabel_swap_of_colIndex_eq k hneD hcolD,
        smul_neg, add_neg_cancel]
    · have hvs : ¬ isSliceCell μ c v := by simp only [isSliceCell, ← hcol_uv]; exact hus
      have hop : outerPerm t₀ t' h' = outerPerm t₀ t h * Equiv.swap u v := by
        refine Equiv.ext fun z ↦ ?_
        simp only [outerPerm, Equiv.Perm.mul_apply, Equiv.coe_fn_mk]
        by_cases hzs : isSliceCell μ c z
        · have hzu : z ≠ u := fun h1 ↦ hus (h1 ▸ hzs)
          have hzv : z ≠ v := fun h1 ↦ hvs (h1 ▸ hzs)
          simp only [Equiv.swap_apply_of_ne_of_ne hzu hzv, hzs, ↓reduceIte]
        · have hzs' : ¬ isSliceCell μ c (Equiv.swap u v z) := by
            by_cases hzu : z = u
            · subst hzu; simpa using hvs
            · by_cases hzv : z = v
              · subst hzv; simpa using hus
              · rwa [Equiv.swap_apply_of_ne_of_ne hzu hzv]
          simp only [hzs, hzs', ↓reduceIte, ht'_apply]
      have hproj : projTableau t₀ t' s₀ h' = projTableau t₀ t s₀ h := by
        refine Equiv.ext fun w ↦ ?_
        simp only [projTableau, Equiv.trans_apply]
        congr 1
        apply sliceCell_injective
        simp only [innerPerm, Equiv.coe_fn_mk, sliceCell_sliceCellInv]
        have hwu : sliceCell w ≠ u := fun h1 ↦ hus (h1 ▸ isSliceCell_sliceCell w)
        have hwv : sliceCell w ≠ v := fun h1 ↦ hvs (h1 ▸ isSliceCell_sliceCell w)
        rw [ht'_apply, Equiv.swap_apply_of_ne_of_ne hwu hwv]
      rw [hop, hproj, map_mul, Equiv.Perm.sign_swap huv, Units.val_mul, Units.val_neg,
        Units.val_one, mul_neg_one, Int.cast_neg, neg_smul, add_neg_cancel]
  · have h' : ¬ outerMatch (c := c) t₀ t' := mt hiff.mp h
    simp [h, h']

private noncomputable def projLinearMap (k : Type*) [CommRing k] {μ : YoungDiagram} {c : ℕ}
    (t₀ : TauCeti.YoungTableau μ) (s₀ : TauCeti.YoungTableau (sliceDiagram μ c)) :
    SymmetricGroup.columnTabloidSpace k μ →ₗ[k]
      SymmetricGroup.columnTabloidSpace k (sliceDiagram μ c) :=
  Submodule.liftQ _ (rawProjMap k t₀ s₀) (columnRelationSubmodule_le_ker_rawProjMap k t₀ s₀)

private theorem projLinearMap_columnTabloid (k : Type*) [CommRing k] {μ : YoungDiagram} {c : ℕ}
    (t₀ t : TauCeti.YoungTableau μ) (s₀ : TauCeti.YoungTableau (sliceDiagram μ c)) :
    projLinearMap k t₀ s₀ (SymmetricGroup.columnTabloid k t) =
      if h : outerMatch (c := c) t₀ t then
        ((Equiv.Perm.sign (outerPerm t₀ t h) : ℤ) : k) •
          SymmetricGroup.columnTabloid k (projTableau t₀ t s₀ h)
      else 0 := by
  rw [SymmetricGroup.columnTabloid_def, projLinearMap, Submodule.liftQ_apply, rawProjMap,
    Finsupp.linearCombination_single, one_smul]

private theorem projLinearMap_liftLinearMap (k : Type*) [CommRing k] {μ : YoungDiagram} {c : ℕ}
    (t₀ : TauCeti.YoungTableau μ) (s₀ : TauCeti.YoungTableau (sliceDiagram μ c))
    (v : SymmetricGroup.columnTabloidSpace k (sliceDiagram μ c)) :
    projLinearMap k t₀ s₀ (liftLinearMap k t₀ s₀ v) = v := by
  have hcomp : (projLinearMap k t₀ s₀).comp (liftLinearMap k t₀ s₀) = LinearMap.id := by
    apply SymmetricGroup.columnTabloidSpace_linearMap_ext
    intro s
    rw [LinearMap.comp_apply, LinearMap.id_apply, liftLinearMap_columnTabloid,
      projLinearMap_columnTabloid]
    have hmatch : outerMatch (c := c) t₀ (liftTableau t₀ s₀ s) := by
      intro z hz
      simp [liftTableau, liftCellPerm_other s₀ s hz]
    simp only [hmatch, ↓reduceDIte]
    have hop : outerPerm t₀ (liftTableau t₀ s₀ s) hmatch = 1 := by
      refine Equiv.ext fun z ↦ ?_
      by_cases hz : isSliceCell μ c z
      · simp [outerPerm, hz]
      · simp [outerPerm, hz, liftTableau, liftCellPerm_other s₀ s hz]
    have hproj : projTableau t₀ (liftTableau t₀ s₀ s) s₀ hmatch = s := by
      refine Equiv.ext fun x ↦ ?_
      simp only [projTableau, Equiv.trans_apply, innerPerm, Equiv.coe_fn_mk, liftTableau,
        liftCellPerm_sliceCell, Equiv.symm_apply_apply, sliceCellInv_sliceCell,
        Equiv.apply_symm_apply]
    rw [hop, hproj, map_one, Units.val_one, Int.cast_one, one_smul]
  exact LinearMap.congr_fun hcomp v

private theorem projLinearMap_fultonGarnir (k : Type*) [CommRing k] {μ : YoungDiagram} {c k' : ℕ}
    (t₀ t : TauCeti.YoungTableau μ) (s₀ : TauCeti.YoungTableau (sliceDiagram μ c))
    (hk : k' ≤ μ.colLen (c + 1)) (hkD : k' ≤ (sliceDiagram μ c).colLen 1) :
    projLinearMap k t₀ s₀ (TauCeti.YoungTableau.fultonGarnir k t c k' hk) =
      if h : outerMatch (c := c) t₀ t then
        ((Equiv.Perm.sign (outerPerm t₀ t h) : ℤ) : k) •
          TauCeti.YoungTableau.fultonGarnir k (projTableau t₀ t s₀ h) 0 k' hkD
      else 0 := by
  have hcolEx_other : ∀ (I : Finset (Fin (μ.colLen c))) (hI : I.card = k') (z : ↥μ.cells),
      ¬ isSliceCell μ c z →
        TauCeti.YoungTableau.colExchange t c k' hk I hI z = t z := by
    intro I hI z hz
    rw [TauCeti.YoungTableau.colExchange_apply]
    congr 1
    apply SymmetricGroup.colExchangeCellPerm_apply_other
    · intro hc; exact absurd (Or.inl hc) hz
    · intro hc; exact absurd (Or.inr hc) hz
  have hmatch_iff : ∀ (I : Finset (Fin (μ.colLen c))) (hI : I.card = k'),
      outerMatch (c := c) t₀ (TauCeti.YoungTableau.colExchange t c k' hk I hI) ↔
        outerMatch (c := c) t₀ t := fun I hI ↦ by
    constructor <;> intro hm z hz
    · simpa [hcolEx_other I hI z hz] using hm z hz
    · rw [hcolEx_other I hI z hz]; exact hm z hz
  rw [TauCeti.YoungTableau.fultonGarnir_def, map_sub, map_sum, projLinearMap_columnTabloid]
  by_cases h : outerMatch (c := c) t₀ t
  · simp only [h, ↓reduceDIte]
    rw [TauCeti.YoungTableau.fultonGarnir_def, smul_sub, Finset.smul_sum]
    congr 1
    let e : {I : Finset (Fin ((sliceDiagram μ c).colLen 0)) // I.card = k'} ≃
        {I : Finset (Fin (μ.colLen c)) // I.card = k'} :=
      Equiv.subtypeEquiv
        ((Fin.castOrderIso (colLen_sliceDiagram_zero μ c)).toEquiv.finsetCongr)
        fun I ↦ by simp [Equiv.finsetCongr_apply]
    symm
    refine Finset.sum_equiv e (fun _ ↦ by simp) fun I _ ↦ ?_
    rw [projLinearMap_columnTabloid]
    have hI' :
        outerMatch (c := c) t₀ (TauCeti.YoungTableau.colExchange t c k' hk (e I).1 (e I).2) :=
      (hmatch_iff (e I).1 (e I).2).mpr h
    simp only [hI', ↓reduceDIte]
    have hop : outerPerm t₀ (TauCeti.YoungTableau.colExchange t c k' hk (e I).1 (e I).2) hI' =
        outerPerm t₀ t h := by
      refine Equiv.ext fun z ↦ ?_
      simp only [outerPerm, Equiv.coe_fn_mk]
      split_ifs with hz
      · rfl
      · rw [hcolEx_other (e I).1 (e I).2 z hz]
    have hproj :
        projTableau t₀ (TauCeti.YoungTableau.colExchange t c k' hk (e I).1 (e I).2) s₀ hI' =
        TauCeti.YoungTableau.colExchange (projTableau t₀ t s₀ h) 0 k' hkD I.1 I.2 := by
      refine Equiv.ext fun x ↦ ?_
      simp only [projTableau, Equiv.trans_apply, TauCeti.YoungTableau.colExchange_apply]
      congr 1
      apply sliceCell_injective
      simp only [innerPerm, Equiv.coe_fn_mk, sliceCell_sliceCellInv,
        TauCeti.YoungTableau.colExchange_apply]
      have hcast : (e I).1 = castColZeroFinset I.1 := by
        simp [e, castColZeroFinset, Equiv.finsetCongr_apply]
      simp only [hcast]
      congr 2
      exact colExchangeCellPerm_sliceCell hk hkD I.1 I.2 x
    rw [hop, hproj]
  · simp only [h, ↓reduceDIte, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun I _ ↦ ?_
    have hI' : ¬ outerMatch (c := c) t₀ (TauCeti.YoungTableau.colExchange t c k' hk I.1 I.2) :=
      mt (hmatch_iff I.1 I.2).mp h
    simp only [projLinearMap_columnTabloid, hI', ↓reduceDIte]

end SliceReduction

/-- Columnwise two-column reduction (reverse direction): if maximal Garnir relations generate all
Garnir relations on the two-column slice $2^{\mu'_{c+1}} 1^{\mu'_c - \mu'_{c+1}}$, then
$G^{\mu,\max}_{k,c} = G^\mu_{k,c}$. -/
theorem garnirMaxColSubmodule_eq_garnirColSubmodule_of_twoColumn
    (k : Type*) [CommRing k] (μ : YoungDiagram) (c : ℕ)
    (h : SymmetricGroup.garnirMaxSubmodule k (twoColumnDiagram (μ.colLen c) (μ.colLen (c + 1))) =
      SymmetricGroup.garnirSubmodule k (twoColumnDiagram (μ.colLen c) (μ.colLen (c + 1)))) :
    SymmetricGroup.garnirMaxColSubmodule k μ c = SymmetricGroup.garnirColSubmodule k μ c := by
  refine le_antisymm (SymmetricGroup.garnirMaxColSubmodule_le_garnirColSubmodule k μ c) ?_
  rw [SymmetricGroup.garnirColSubmodule_def, Submodule.span_le]
  rintro _ ⟨t, k', hk1, hk, rfl⟩
  rw [SetLike.mem_coe]
  let s₀ := defaultTableau (sliceDiagram μ c)
  have hkD : k' ≤ (sliceDiagram μ c).colLen 1 := by
    rw [colLen_sliceDiagram_one]; exact hk
  have hmemD : TauCeti.YoungTableau.fultonGarnir k s₀ 0 k' hkD ∈
      SymmetricGroup.garnirMaxColSubmodule k (sliceDiagram μ c) 0 := by
    have hD : SymmetricGroup.garnirMaxColSubmodule k (sliceDiagram μ c) 0 =
        SymmetricGroup.garnirColSubmodule k (sliceDiagram μ c) 0 := by
      dsimp only [sliceDiagram]
      rw [← garnirMaxSubmodule_twoColumnDiagram_eq_garnirMaxColSubmodule_zero, h,
        garnirSubmodule_twoColumnDiagram_eq_garnirColSubmodule_zero]
    rw [hD, SymmetricGroup.garnirColSubmodule_def]
    exact Submodule.subset_span ⟨s₀, k', hk1, hkD, rfl⟩
  have hmap : Submodule.map (liftLinearMap k t s₀)
      (SymmetricGroup.garnirMaxColSubmodule k (sliceDiagram μ c) 0) ≤
      SymmetricGroup.garnirMaxColSubmodule k μ c := by
    rw [Submodule.map_le_iff_le_comap, SymmetricGroup.garnirMaxColSubmodule_def, Submodule.span_le]
    rintro _ ⟨s, h1, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    have h1' : 1 ≤ μ.colLen (c + 1) := by rwa [colLen_sliceDiagram_one] at h1
    have hfg := liftLinearMap_fultonGarnir k t s₀ s
      (le_of_eq (colLen_sliceDiagram_one μ c)) le_rfl
    rw [hfg]
    have hcast : TauCeti.YoungTableau.fultonGarnir k (liftTableau t s₀ s) c
        ((sliceDiagram μ c).colLen 1) (le_of_eq (colLen_sliceDiagram_one μ c)) =
      TauCeti.YoungTableau.fultonGarnir k (liftTableau t s₀ s) c (μ.colLen (c + 1)) le_rfl := by
      congr 1
      exact colLen_sliceDiagram_one μ c
    rw [hcast, SymmetricGroup.garnirMaxColSubmodule_def]
    exact Submodule.subset_span ⟨liftTableau t s₀ s, h1', rfl⟩
  have hres := hmap (Submodule.mem_map_of_mem hmemD)
  rwa [liftLinearMap_fultonGarnir k t s₀ s₀ hk hkD, liftTableau_self] at hres

/-- Columnwise two-column reduction (forward direction): if $G^{\mu,\max}_{k,c} = G^\mu_{k,c}$,
then maximal Garnir relations generate all Garnir relations on the two-column slice
$2^{\mu'_{c+1}} 1^{\mu'_c - \mu'_{c+1}}$. -/
theorem garnirMaxSubmodule_twoColumn_eq_of_garnirMaxColSubmodule_eq
    (k : Type*) [CommRing k] (μ : YoungDiagram) (c : ℕ)
    (h : SymmetricGroup.garnirMaxColSubmodule k μ c = SymmetricGroup.garnirColSubmodule k μ c) :
    SymmetricGroup.garnirMaxSubmodule k (twoColumnDiagram (μ.colLen c) (μ.colLen (c + 1))) =
      SymmetricGroup.garnirSubmodule k (twoColumnDiagram (μ.colLen c) (μ.colLen (c + 1))) := by
  rw [garnirMaxSubmodule_twoColumnDiagram_eq_garnirMaxColSubmodule_zero,
    garnirSubmodule_twoColumnDiagram_eq_garnirColSubmodule_zero]
  refine le_antisymm (SymmetricGroup.garnirMaxColSubmodule_le_garnirColSubmodule k _ 0) ?_
  rw [SymmetricGroup.garnirColSubmodule_def, Submodule.span_le]
  rintro _ ⟨s, k', hk1, hkD, rfl⟩
  rw [SetLike.mem_coe]
  let t₀ := defaultTableau μ
  let s₀ := defaultTableau (sliceDiagram μ c)
  have hk : k' ≤ μ.colLen (c + 1) := by
    have h1 := colLen_sliceDiagram_one μ c
    change k' ≤ (sliceDiagram μ c).colLen 1 at hkD
    omega
  have hmemμ : liftLinearMap k t₀ s₀ (TauCeti.YoungTableau.fultonGarnir k s 0 k' hkD) ∈
      SymmetricGroup.garnirMaxColSubmodule k μ c := by
    rw [liftLinearMap_fultonGarnir k t₀ s₀ s hk hkD, h, SymmetricGroup.garnirColSubmodule_def]
    exact Submodule.subset_span ⟨liftTableau t₀ s₀ s, k', hk1, hk, rfl⟩
  have hmap : Submodule.map (projLinearMap k t₀ s₀)
      (SymmetricGroup.garnirMaxColSubmodule k μ c) ≤
      SymmetricGroup.garnirMaxColSubmodule k (sliceDiagram μ c) 0 := by
    rw [Submodule.map_le_iff_le_comap, SymmetricGroup.garnirMaxColSubmodule_def, Submodule.span_le]
    rintro _ ⟨t, h1, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    have h1D : 1 ≤ (sliceDiagram μ c).colLen 1 := by rw [colLen_sliceDiagram_one]; exact h1
    rw [projLinearMap_fultonGarnir k t₀ t s₀ le_rfl (le_of_eq (colLen_sliceDiagram_one μ c).symm)]
    split_ifs with hm
    · refine Submodule.smul_mem _ _ ?_
      have hcast : TauCeti.YoungTableau.fultonGarnir k (projTableau t₀ t s₀ hm) 0
          (μ.colLen (c + 1)) (le_of_eq (colLen_sliceDiagram_one μ c).symm) =
        TauCeti.YoungTableau.fultonGarnir k (projTableau t₀ t s₀ hm) 0
          ((sliceDiagram μ c).colLen 1) le_rfl := by
        congr 1
        exact (colLen_sliceDiagram_one μ c).symm
      rw [hcast, SymmetricGroup.garnirMaxColSubmodule_def]
      exact Submodule.subset_span ⟨projTableau t₀ t s₀ hm, h1D, rfl⟩
    · exact Submodule.zero_mem _
  have hres := hmap (Submodule.mem_map_of_mem hmemμ)
  rwa [projLinearMap_liftLinearMap] at hres

/-- Columnwise two-column reduction: for any Young diagram `μ`, column `c`, and commutative ring
`k`, $G^{\mu,\max}_{k,c} = G^\mu_{k,c}$ if and only if $G^{D,\max}_k = G^D_k$ on the two-column
slice $D = 2^{\mu'_{c+1}} 1^{\mu'_c - \mu'_{c+1}}$. -/
theorem garnirMaxColSubmodule_eq_garnirColSubmodule_iff
    (k : Type*) [CommRing k] (μ : YoungDiagram) (c : ℕ) :
    SymmetricGroup.garnirMaxColSubmodule k μ c = SymmetricGroup.garnirColSubmodule k μ c ↔
      SymmetricGroup.garnirMaxSubmodule k (twoColumnDiagram (μ.colLen c) (μ.colLen (c + 1))) =
        SymmetricGroup.garnirSubmodule k (twoColumnDiagram (μ.colLen c) (μ.colLen (c + 1))) :=
  ⟨garnirMaxSubmodule_twoColumn_eq_of_garnirMaxColSubmodule_eq k μ c,
    garnirMaxColSubmodule_eq_garnirColSubmodule_of_twoColumn k μ c⟩

/-- Global two-column reduction: if every adjacent column pair of `μ` satisfies maximal Garnir
generation on its two-column slice, then $G^{\mu,\max}_k = G^\mu_k$. -/
theorem garnirMaxSubmodule_eq_garnirSubmodule_of_forall_twoColumn
    (k : Type*) [CommRing k] (μ : YoungDiagram)
    (h : ∀ c : ℕ,
      SymmetricGroup.garnirMaxSubmodule k (twoColumnDiagram (μ.colLen c) (μ.colLen (c + 1))) =
        SymmetricGroup.garnirSubmodule k (twoColumnDiagram (μ.colLen c) (μ.colLen (c + 1)))) :
    SymmetricGroup.garnirMaxSubmodule k μ = SymmetricGroup.garnirSubmodule k μ := by
  rw [SymmetricGroup.garnirMaxSubmodule_def, SymmetricGroup.garnirSubmodule_def]
  congr 1
  funext c
  exact garnirMaxColSubmodule_eq_garnirColSubmodule_of_twoColumn k μ c (h c)

/-- If $G^{\lambda,\max}_k = G^\lambda_k$ over a characteristic-zero field `k`, then the maximal
Garnir quotient module $M^\lambda_k / G^{\lambda,\max}_k$ is isomorphic to the Specht module
$S^\lambda_k$ in `FDRep k S_n`. -/
theorem garnirMaxQuotientModule_iso_spechtModule_of_eq
    (k : Type*) [Field k] [CharZero k] {n : ℕ} (lam : n.Partition)
    (h : SymmetricGroup.garnirMaxSubmodule k (YoungDiagram.ofPartition lam) =
      SymmetricGroup.garnirSubmodule k (YoungDiagram.ofPartition lam)) :
    Nonempty
      (SymmetricGroup.garnirMaxQuotientModule k lam ≅ TauCeti.spechtModule (R := k) lam) := by
  have hrep : SymmetricGroup.garnirMaxSubrepresentation k (YoungDiagram.ofPartition lam) =
      SymmetricGroup.garnirSubrepresentation k (YoungDiagram.ofPartition lam) :=
    Subrepresentation.ext (by
      rw [SymmetricGroup.garnirMaxSubrepresentation_toSubmodule,
        SymmetricGroup.garnirSubrepresentation_toSubmodule, h])
  refine ⟨CategoryTheory.eqToIso ?_ ≪≫ SymmetricGroup.garnirQuotientIsoSpechtModule k lam⟩
  exact congrArg
    (fun S : Subrepresentation (SymmetricGroup.columnTabloidRep k (YoungDiagram.ofPartition lam)) ↦
      FDRep.of (S.quotient.comp
        (finCongr (YoungDiagram.card_ofPartition lam).symm).permCongrHom.toMonoidHom))
    hrep

end Papers.arxiv_2307_00587
