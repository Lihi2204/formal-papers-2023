module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minquan Cheng, Kai Wan, Petros Elia,
   Giuseppe Caire, "Coded Caching Schemes for Multiaccess Topologies via Combinatorial Design",
   arXiv:2310.20239, https://arxiv.org/abs/2310.20239, DOI:
   https://doi.org/10.1109/tit.2025.3567008. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.BlockDesign.OrthogonalArray
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Papers.arxiv_2310_20239.Defs
public import Papers.arxiv_2310_20239.MultiaccessModel

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Group Divisible Three-Array Construction and Candidate PDA (`arXiv:2310.20239`)

Node-placement array, user-retrieve array, candidate placement delivery array, and orthogonal-array
row-agreement formulas from a `t-(m, q, L, 1)` GDD on `col × α` and an `OA_1(m, q, s)` under
standard Lean axioms (`GMACC-10-10.tex`).

## Main declarations

- `Papers.arxiv_2310_20239.TGDDRow`, `card_tGDDRow`, `gddBlockSubset`, `tGDDNodePlacement`,
  `tGDDUserRetrieve`, `gddVec`, `colFiber`, `colOccRank`, `tGDDCandidatePDA`, `tGDDCandidatePDA_c3`,
  `tGDD_isPDA_compressPDA`, `card_usedLabels_tGDDCandidatePDA_eq_sum_sup`,
  `card_colFiber_of_L_eq_t`, `oaAgreeExact`, `sup_colFiber_eq_sup_oaAgreeExact`,
  `oaAgreeExact_eq_of_s_eq_pred`.

## Source correspondence

- Section VI setup, Eqs. (34a)--(34b) (`GMACC-10-10.tex`, lines 1621--1638): `TGDDRow`,
  `card_tGDDRow`, `gddBlockSubset`.
- Section VI.A--VI.C, Eqs. (35)--(42) (lines 1640--1750): `tGDDNodePlacement`,
  `tGDDUserRetrieve`, `gddVec`, `colFiber`, `colOccRank`, `tGDDCandidatePDA`,
  `tGDDCandidatePDA_c3`, `tGDD_isPDA_compressPDA`.
- Section IV.B Corollary 2 exact label-count combinatorics (lines 989--993):
  `card_usedLabels_tGDDCandidatePDA_eq_sum_sup`, `oaAgreeExact_eq_of_s_eq_pred`.

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2310_20239
open Finset

/-! ### 1. Row index and block `t`-subset enumeration -/

/-- Row index `ρ × {T ⊆ Fin L : |T| = t}` pairing an OA row index with a `t`-subset of `Fin L`. -/
@[nolint defsWithUnderscore]
abbrev TGDDRow (ρ : Type*) (L t : ℕ) := ρ × {T : Finset (Fin L) // #T = t}
private theorem card_fin_subsets_eq_choose (L t : ℕ) :
    Fintype.card {T : Finset (Fin L) // #T = t} = L.choose t := by
  let e : {T : Finset (Fin L) // #T = t} ≃ (Finset.univ : Finset (Fin L)).powersetCard t :=
    ⟨fun T ↦ ⟨T.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, T.2⟩⟩,
     fun T ↦ ⟨T.1, (Finset.mem_powersetCard.mp T.2).2⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_fin]
/-- Cardinality of `TGDDRow ρ L t` equals `|ρ| * L.choose t`. -/
theorem card_tGDDRow (ρ : Type*) [Fintype ρ] (L t : ℕ) :
    Fintype.card (TGDDRow ρ L t) = Fintype.card ρ * L.choose t := by
  rw [Fintype.card_prod, card_fin_subsets_eq_choose]
/-- For an `OA_1(m, q, s)` with row index `ρ`, `TGDDRow ρ L t` has size `q ^ s * L.choose t`. -/
theorem card_tGDDRow_of_isOrthogonalArray {ρ col α : Type*} [Fintype ρ] [Fintype col] [Fintype α]
    {m q s : ℕ} {A : Matrix ρ col α} (hA : A.IsOrthogonalArray 1 m q s) (L t : ℕ) :
    Fintype.card (TGDDRow ρ L t) = q ^ s * L.choose t := by
  rw [card_tGDDRow, hA.card_rows, one_mul]
/-- Any `OA_1(m, q, s)` (`lam = 1`) has pairwise distinct rows (`Function.Injective A`). -/
theorem isOrthogonalArray_row_injective {ρ col α : Type*} [Fintype ρ] [Fintype col] [Fintype α]
    {m q s : ℕ} {A : Matrix ρ col α} (hA : A.IsOrthogonalArray 1 m q s) : Function.Injective A := by
  classical
  obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq
    (by simpa [hA.card_cols] using hA.le_cols : s ≤ #(Finset.univ : Finset col))
  exact fun r₁ r₂ hr ↦ Finset.card_le_one.mp (hA.card_filter_eq hS (fun c : S ↦ A r₁ c.1)).le r₁
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ ↦ rfl⟩) r₂
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun c ↦ congrFun hr.symm c.1⟩)

section BlockSubset
variable {col α : Type*} [Fintype col] [Fintype α] {t m q L : ℕ} {B_set : Finset (Finset (col × α))}
/-- Enumerates the `t`-element subset of block `b` indexed by `T ⊆ Fin L` (`|T| = t`). -/
@[nolint defsWithUnderscore]
noncomputable def gddBlockSubset (hB : B_set.IsTGDD t m q L 1 (Prod.fst : col × α → col))
    (b : B_set) (T : {T : Finset (Fin L) // #T = t}) : Finset (col × α) :=
  let e : Fin L ≃ ↥b.1 := (Fintype.equivFinOfCardEq
    ((Fintype.card_coe b.1).trans (BlockDesign.IsTGDD.card_block hB b))).symm
  T.1.map ⟨fun i ↦ (e i).1, fun _ _ h ↦ e.injective (Subtype.ext h)⟩
/-- Every `gddBlockSubset hB b T` is contained in `b.1`. -/
theorem gddBlockSubset_subset (hB : B_set.IsTGDD t m q L 1 (Prod.fst : col × α → col))
    (b : B_set) (T : {T : Finset (Fin L) // #T = t}) : gddBlockSubset hB b T ⊆ b.1 := by
  intro p hp; rcases Finset.mem_map.mp hp with ⟨i, -, rfl⟩
  exact (((Fintype.equivFinOfCardEq
    ((Fintype.card_coe b.1).trans (BlockDesign.IsTGDD.card_block hB b))).symm i)).2
/-- Every `gddBlockSubset hB b T` has cardinality `t`. -/
@[simp] theorem card_gddBlockSubset (hB : B_set.IsTGDD t m q L 1 (Prod.fst : col × α → col))
    (b : B_set) (T : {T : Finset (Fin L) // #T = t}) : #(gddBlockSubset hB b T) = t :=
  (Finset.card_map _).trans T.2
/-- The group projection `Prod.fst` is injective on `gddBlockSubset hB b T`. -/
theorem injOn_fst_gddBlockSubset (hB : B_set.IsTGDD t m q L 1 (Prod.fst : col × α → col))
    (b : B_set) (T : {T : Finset (Fin L) // #T = t}) :
    Set.InjOn Prod.fst (gddBlockSubset hB b T : Set (col × α)) :=
  (BlockDesign.IsTGDD.injOn_block hB b).mono (gddBlockSubset_subset hB b T)
/-- For any fixed block `b`, `T ↦ gddBlockSubset hB b T` is injective. -/
theorem gddBlockSubset_injective (hB : B_set.IsTGDD t m q L 1 (Prod.fst : col × α → col))
    (b : B_set) : Function.Injective (gddBlockSubset hB b) :=
  fun _ _ h ↦ Subtype.ext (Finset.map_inj.mp h)
/-- When `L = t`, `gddBlockSubset hB b T` equals the entire block `b.1`. -/
theorem gddBlockSubset_eq_self_of_eq (hB : B_set.IsTGDD t m q L 1 (Prod.fst : col × α → col))
    (hLt : L = t) (b : B_set) (T : {T : Finset (Fin L) // #T = t}) : gddBlockSubset hB b T = b.1 :=
  Finset.eq_of_subset_of_card_le (gddBlockSubset_subset hB b T)
    (by rw [card_gddBlockSubset, BlockDesign.IsTGDD.card_block hB b, hLt])
end BlockSubset

/-! ### 2. Node-placement array `tGDDNodePlacement` -/

/-- Node-placement array on `TGDDRow ρ L t × (col × α)` placing `true` when `A j.1 uv.1 = uv.2`. -/
@[nolint defsWithUnderscore]
def tGDDNodePlacement {ρ col α : Type*} [DecidableEq α] (A : Matrix ρ col α) (L t : ℕ) :
    NodePlacementArray (TGDDRow ρ L t) (col × α) := Matrix.of fun j uv ↦ decide (A j.1 uv.1 = uv.2)
/-- Definitional unfolding of `tGDDNodePlacement`. -/
theorem tGDDNodePlacement_def {ρ col α : Type*} [DecidableEq α] (A : Matrix ρ col α) (L t : ℕ) :
    tGDDNodePlacement A L t = Matrix.of fun j uv ↦ decide (A j.1 uv.1 = uv.2) := by rfl
/-- Entrywise evaluation of `tGDDNodePlacement`. -/
@[simp, grind =] theorem tGDDNodePlacement_apply {ρ col α : Type*} [DecidableEq α]
    (A : Matrix ρ col α) (L t : ℕ) (j : TGDDRow ρ L t) (uv : col × α) :
    tGDDNodePlacement A L t j uv = decide (A j.1 uv.1 = uv.2) := by rfl
/-- Column star count of `tGDDNodePlacement`: `q ^ (s - 1) * L.choose t` when `1 ≤ s`. -/
theorem tGDDNodePlacement_card_col {ρ col α : Type*} [Fintype ρ] [Fintype col] [Fintype α]
    [DecidableEq α] {m q s : ℕ} {A : Matrix ρ col α} (hA : A.IsOrthogonalArray 1 m q s)
    (hs : 1 ≤ s) (L t : ℕ) (uv : col × α) :
    #(Finset.univ.filter fun j : TGDDRow ρ L t ↦ tGDDNodePlacement A L t j uv = true) =
      q ^ (s - 1) * L.choose t := by
  have hprod : (Finset.univ.filter fun j : TGDDRow ρ L t ↦ tGDDNodePlacement A L t j uv = true) =
      (Finset.univ.filter fun r : ρ ↦ A r uv.1 = uv.2) ×ˢ
        (Finset.univ : Finset {T : Finset (Fin L) // #T = t}) := by ext ⟨r, T⟩; simp
  rw [hprod, Finset.card_product, hA.card_filter_col_eq hs uv.1 uv.2, one_mul, Finset.card_univ,
    card_fin_subsets_eq_choose]
/-- Row star count of `tGDDNodePlacement`: each row `j` contains `m` stars. -/
theorem tGDDNodePlacement_card_row {ρ col α : Type*} [Fintype col] [Fintype α] [DecidableEq α]
    {m : ℕ} (hm : Fintype.card col = m) (A : Matrix ρ col α) (L t : ℕ) (j : TGDDRow ρ L t) :
    #(Finset.univ.filter fun uv : col × α ↦ tGDDNodePlacement A L t j uv = true) = m := by
  rw [show #(Finset.univ.filter fun uv : col × α ↦ tGDDNodePlacement A L t j uv = true) =
    #(Finset.univ : Finset col) from Finset.card_bij (fun uv _ ↦ uv.1) (fun _ _ ↦ Finset.mem_univ _)
      (fun uv₁ h₁ uv₂ h₂ hfst ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, tGDDNodePlacement_apply,
          decide_eq_true_eq] at h₁ h₂
        exact Prod.ext hfst (h₁.symm.trans (by rw [hfst, h₂])))
      (fun u _ ↦ ⟨(u, A j.1 u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, rfl⟩),
    Finset.card_univ, hm]

/-! ### 3. User-retrieve array `tGDDUserRetrieve` and column star count `Z` -/

/-- User-retrieve array on `TGDDRow ρ L t × B_set`, placing `true` when `A j.1` meets `b.1`. -/
@[nolint defsWithUnderscore]
def tGDDUserRetrieve {ρ col α : Type*} [DecidableEq α] (A : Matrix ρ col α) (L t : ℕ)
    (B_set : Finset (Finset (col × α))) : UserRetrieveArray (TGDDRow ρ L t) B_set :=
  Matrix.of fun j b ↦ decide (∃ p ∈ b.1, A j.1 p.1 = p.2)
/-- Definitional unfolding of `tGDDUserRetrieve`. -/
theorem tGDDUserRetrieve_def {ρ col α : Type*} [DecidableEq α]
    (A : Matrix ρ col α) (L t : ℕ) (B_set : Finset (Finset (col × α))) :
    tGDDUserRetrieve A L t B_set = Matrix.of fun j b ↦ decide (∃ p ∈ b.1, A j.1 p.1 = p.2) := by rfl
/-- Entrywise evaluation of `tGDDUserRetrieve`. -/
@[simp, grind =] theorem tGDDUserRetrieve_apply {ρ col α : Type*} [DecidableEq α]
    (A : Matrix ρ col α) (L t : ℕ) (B_set : Finset (Finset (col × α))) (j : TGDDRow ρ L t)
    (b : B_set) : tGDDUserRetrieve A L t B_set j b = decide (∃ p ∈ b.1, A j.1 p.1 = p.2) := by rfl
/-- `tGDDUserRetrieve` coincides with `inducedRetrieveArray` of `tGDDNodePlacement`. -/
theorem tGDDUserRetrieve_eq_inducedRetrieveArray {ρ col α : Type*} [DecidableEq α]
    (A : Matrix ρ col α) (L t : ℕ) (B_set : Finset (Finset (col × α))) :
    tGDDUserRetrieve A L t B_set =
      inducedRetrieveArray (tGDDNodePlacement A L t) (Subtype.val : B_set → Finset (col × α)) := by
  ext j b; exact Bool.eq_iff_iff.mpr (by simp)

private theorem card_avoiding_tuples {S α : Type*} [Fintype S] [Fintype α]
    [DecidableEq S] [DecidableEq α] (v : S → α) :
    #(Finset.univ.filter fun w : S → α ↦ ∀ c : S, w c ≠ v c) =
      (Fintype.card α - 1) ^ Fintype.card S := by
  let e : {w : S → α // ∀ c : S, w c ≠ v c} ≃ ((c : S) → {a : α // a ≠ v c}) :=
    ⟨fun w c ↦ ⟨w.1 c, w.2 c⟩, fun f ↦ ⟨fun c ↦ (f c).1, fun c ↦ (f c).2⟩, fun ⟨_, _⟩ ↦ rfl,
      fun _ ↦ rfl⟩
  rw [(Fintype.card_subtype _).symm, Fintype.card_congr e, Fintype.card_pi]
  have hcard : ∀ c : S, Fintype.card {a : α // a ≠ v c} = Fintype.card α - 1 := fun c ↦ by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  simp_rw [hcard, Finset.prod_const, Finset.card_univ]

private theorem card_oa_rows_missing_block {ρ col α : Type*} [Fintype ρ] [Fintype col] [Fintype α]
    [DecidableEq α] {t m q L s : ℕ} {B_set : Finset (Finset (col × α))}
    (hB : B_set.IsTGDD t m q L 1 (Prod.fst : col × α → col))
    {A : Matrix ρ col α} (hA : A.IsOrthogonalArray 1 m q s) (hLs : L ≤ s) (b : B_set) :
    #(Finset.univ.filter fun r : ρ ↦ ∀ p ∈ b.1, A r p.1 ≠ p.2) = (q - 1) ^ L * q ^ (s - L) := by
  let _ : DecidableEq col := Classical.decEq col
  let Sb : Finset col := b.1.image Prod.fst
  have hSb_card : #Sb = L := (Finset.card_image_of_injOn
    (BlockDesign.IsTGDD.injOn_block hB b)).trans (BlockDesign.IsTGDD.card_block hB b)
  let vb : Sb → α := fun c ↦ (Classical.choose (Finset.mem_image.mp c.2)).2
  have hvb_mem : ∀ c : Sb, (c.1, vb c) ∈ b.1 := fun c ↦ by
    have hs := Classical.choose_spec (Finset.mem_image.mp c.2)
    exact (Prod.ext hs.2.symm rfl : (c.1, vb c) = _) ▸ hs.1
  have hmiss_iff : ∀ r : ρ, (∀ p ∈ b.1, A r p.1 ≠ p.2) ↔ ∀ c : Sb, A r c.1 ≠ vb c := fun r ↦
    ⟨fun hr c ↦ hr (c.1, vb c) (hvb_mem c), fun hr p hp ↦ by
      let c : Sb := ⟨p.1, Finset.mem_image_of_mem Prod.fst hp⟩
      rw [(BlockDesign.IsTGDD.injOn_block hB b) hp (hvb_mem c) rfl]; exact hr c⟩
  let nonStars := Finset.univ.filter fun r : ρ ↦ ∀ c : Sb, A r c.1 ≠ vb c
  refine Eq.trans (b := #nonStars)
    (by congr 1; ext r; simp only [nonStars, Finset.mem_filter, Finset.mem_univ, true_and,
      hmiss_iff r]) ?_
  let Avoid : Finset (Sb → α) := Finset.univ.filter fun w : Sb → α ↦ ∀ c : Sb, w c ≠ vb c
  have hpart := Finset.card_eq_sum_card_fiberwise (s := nonStars) (t := Avoid)
    (f := fun r (c : Sb) ↦ A r c.1)
    (fun r hr ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩)
  have hfib : ∀ w ∈ Avoid,
      #(nonStars.filter fun r ↦ (fun c : Sb ↦ A r c.1) = w) = q ^ (s - L) := fun w hw ↦ by
    rw [show (nonStars.filter fun r ↦ (fun c : Sb ↦ A r c.1) = w) =
      Finset.univ.filter fun r : ρ ↦ ∀ c : Sb, A r c.1 = w c by
        ext r; simp only [nonStars, Finset.mem_filter, Finset.mem_univ, true_and, funext_iff]
        exact ⟨fun ⟨_, hrw⟩ ↦ hrw, fun hrw ↦
          ⟨fun c ↦ by rw [hrw c]; exact (Finset.mem_filter.mp hw).2 c, hrw⟩⟩,
      (hA.of_le hLs).card_filter_eq hSb_card w, one_mul]
  rw [hpart, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul,
    show #Avoid = (q - 1) ^ L by
      simpa [Avoid, hA.card_levels, Fintype.card_coe, hSb_card] using card_avoiding_tuples vb]
/-- Column star count `Z` of `tGDDUserRetrieve`: `(q ^ s - (q - 1) ^ L * q ^ (s - L)) * L.choose t`
when `L ≤ s`. -/
theorem tGDDUserRetrieve_card_col {ρ col α : Type*} [Fintype ρ] [Fintype col] [Fintype α]
    [DecidableEq α] {t m q L s : ℕ} {B_set : Finset (Finset (col × α))}
    (hB : B_set.IsTGDD t m q L 1 (Prod.fst : col × α → col))
    {A : Matrix ρ col α} (hA : A.IsOrthogonalArray 1 m q s) (hLs : L ≤ s) (b : B_set) :
    #(Finset.univ.filter fun j : TGDDRow ρ L t ↦ tGDDUserRetrieve A L t B_set j b = true) =
      (q ^ s - (q - 1) ^ L * q ^ (s - L)) * L.choose t := by
  have hprod : (Finset.univ.filter fun j : TGDDRow ρ L t ↦ tGDDUserRetrieve A L t B_set j b) =
      (Finset.univ.filter fun r : ρ ↦ ∃ p ∈ b.1, A r p.1 = p.2) ×ˢ
        (Finset.univ : Finset {T : Finset (Fin L) // #T = t}) := by ext ⟨r, T⟩; simp
  rw [hprod, Finset.card_product, Finset.card_univ, card_fin_subsets_eq_choose]; congr 1
  have hcompl := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ρ))
    (p := fun r : ρ ↦ ∃ p ∈ b.1, A r p.1 = p.2)
  simp only [not_exists, not_and, Finset.card_univ, hA.card_rows, one_mul] at hcompl
  rw [card_oa_rows_missing_block hB hA hLs b] at hcompl; omega
/-- Strict inequality `(q - 1) ^ L * q ^ (s - L) < q ^ s` whenever `2 ≤ q`, `1 ≤ L`, `L ≤ s`. -/
theorem pow_sub_one_mul_pow_lt {q L s : ℕ} (hq : 2 ≤ q) (hL : 1 ≤ L) (hLs : L ≤ s) :
    (q - 1) ^ L * q ^ (s - L) < q ^ s :=
  (Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left (b := q) (by omega) (by omega))
    (pow_pos (by omega) _)).trans_eq (by rw [← pow_add, Nat.add_sub_cancel' hLs])
/-- Positivity of `(q ^ s - (q - 1) ^ L * q ^ (s - L)) * L.choose t` (`2 ≤ q`, `1 ≤ t ≤ L ≤ s`). -/
theorem tGDD_Z_pos {q t L s : ℕ} (hq : 2 ≤ q) (ht : 1 ≤ t) (htL : t ≤ L) (hLs : L ≤ s) :
    0 < (q ^ s - (q - 1) ^ L * q ^ (s - L)) * L.choose t :=
  mul_pos (Nat.sub_pos_of_lt (pow_sub_one_mul_pow_lt hq (ht.trans htL) hLs)) (Nat.choose_pos htL)
/-- Strict upper bound `Z < F` when `2 ≤ q` and `1 ≤ t ≤ L ≤ s`. -/
theorem tGDD_Z_lt_F {q t L s : ℕ} (hq : 2 ≤ q) (ht : 1 ≤ t) (htL : t ≤ L) (hLs : L ≤ s) :
    (q ^ s - (q - 1) ^ L * q ^ (s - L)) * L.choose t < q ^ s * L.choose t := by
  have hpos : 0 < (q - 1) ^ L * q ^ (s - L) := mul_pos (pow_pos (by omega) _) (pow_pos (by omega) _)
  have hlt := pow_sub_one_mul_pow_lt hq (ht.trans htL) hLs
  exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.choose_pos htL)
/-- Node star factor `q ^ (s - 1)` is at most `q ^ s - (q - 1) ^ L * q ^ (s - L)`. -/
theorem tGDD_node_stars_le_user_stars {q L s : ℕ} (hq : 2 ≤ q) (hL : 1 ≤ L) (hLs : L ≤ s) :
    q ^ (s - 1) ≤ q ^ s - (q - 1) ^ L * q ^ (s - L) := by
  have hbound : (q - 1) ^ L * q ^ (s - L) ≤ (q - 1) * q ^ (s - 1) := by
    have hLp : (q - 1) ^ L = (q - 1) * (q - 1) ^ (L - 1) := by
      conv_lhs => rw [← Nat.add_sub_cancel' hL, pow_add, pow_one]
    have hpow : (q - 1) ^ (L - 1) ≤ q ^ (L - 1) := Nat.pow_le_pow_left (by omega) _
    rw [hLp, mul_assoc]
    exact Nat.mul_le_mul_left (q - 1) ((Nat.mul_le_mul_right _ hpow).trans_eq
      (by rw [← pow_add, show L - 1 + (s - L) = s - 1 by omega]))
  have htot : q ^ (s - 1) + (q - 1) * q ^ (s - 1) = q ^ s := by
    rw [show q ^ (s - 1) + (q - 1) * q ^ (s - 1) = (1 + (q - 1)) * q ^ (s - 1) by ring,
      show 1 + (q - 1) = q by omega]
    conv_rhs => rw [← Nat.add_sub_cancel' (hL.trans hLs), pow_add, pow_one]
  omega

/-! ### 4. User-delivery candidate PDA `tGDDCandidatePDA` and C3 property -/

section GDDVec
variable {ρ col α : Type*} [Fintype col] [Fintype α] {t m q L : ℕ}
  {B_set : Finset (Finset (col × α))}

/-- Delivery vector `e : col → α` equal to `b`'s value on `gddBlockSubset hB b j.2` and `A j.1`
elsewhere. -/
@[nolint defsWithUnderscore]
noncomputable def gddVec (hB : B_set.IsTGDD t m q L 1 (Prod.fst : col × α → col))
    (A : Matrix ρ col α) (j : TGDDRow ρ L t) (b : B_set) (u : col) : α := by
  classical
  exact if hu : ∃ v : α, (u, v) ∈ gddBlockSubset hB b j.2 then Classical.choose hu else A j.1 u

/-- Definitional unfolding of `gddVec`. -/
theorem gddVec_def (hB : B_set.IsTGDD t m q L 1 (Prod.fst : col × α → col))
    (A : Matrix ρ col α) (j : TGDDRow ρ L t) (b : B_set) (u : col) :
    gddVec hB A j b u = (by classical exact
      if hu : ∃ v : α, (u, v) ∈ gddBlockSubset hB b j.2 then Classical.choose hu else A j.1 u) :=
  by rfl

/-- On any point `(u, v) ∈ gddBlockSubset hB b j.2`, `gddVec hB A j b u = v`. -/
theorem gddVec_of_mem (hB : B_set.IsTGDD t m q L 1 (Prod.fst : col × α → col))
    (A : Matrix ρ col α) (j : TGDDRow ρ L t) (b : B_set) {u : col} {v : α}
    (huv : (u, v) ∈ gddBlockSubset hB b j.2) : gddVec hB A j b u = v := by
  classical
  have hex : ∃ v' : α, (u, v') ∈ gddBlockSubset hB b j.2 := ⟨v, huv⟩
  rw [gddVec_def]; split_ifs
  exact congrArg Prod.snd ((injOn_fst_gddBlockSubset hB b j.2) (Classical.choose_spec hex) huv rfl)

/-- Outside `(gddBlockSubset hB b j.2).image Prod.fst`, `gddVec hB A j b u = A j.1 u`. -/
theorem gddVec_of_notMem_image_fst [DecidableEq col]
    (hB : B_set.IsTGDD t m q L 1 (Prod.fst : col × α → col))
    (A : Matrix ρ col α) (j : TGDDRow ρ L t) (b : B_set) {u : col}
    (hu : u ∉ (gddBlockSubset hB b j.2).image Prod.fst) : gddVec hB A j b u = A j.1 u := by
  classical
  rw [gddVec_def]; split_ifs with h
  · rcases h with ⟨v, hv⟩; exact False.elim (hu (Finset.mem_image_of_mem Prod.fst hv))
  · rfl

/-- When `A j.1` misses `b.1`, `{p ∈ b.1 | gddVec hB A j b p.1 = p.2} = gddBlockSubset hB b j.2`. -/
theorem filter_gddVec_eq_gddBlockSubset [DecidableEq α]
    (hB : B_set.IsTGDD t m q L 1 (Prod.fst : col × α → col)) (A : Matrix ρ col α)
    (j : TGDDRow ρ L t) (b : B_set) (hmiss : ∀ p ∈ b.1, A j.1 p.1 ≠ p.2) :
    b.1.filter (fun p ↦ gddVec hB A j b p.1 = p.2) = gddBlockSubset hB b j.2 := by
  classical
  ext p; rw [Finset.mem_filter]
  refine ⟨fun ⟨hpb, heq⟩ ↦ ?_, fun hp ↦ ⟨gddBlockSubset_subset hB b j.2 hp,
    gddVec_of_mem hB A j b hp⟩⟩
  by_cases hfst : p.1 ∈ (gddBlockSubset hB b j.2).image Prod.fst
  · rcases Finset.mem_image.mp hfst with ⟨q_pt, hqP, hqp⟩
    exact ((BlockDesign.IsTGDD.injOn_block hB b) hpb
      (gddBlockSubset_subset hB b j.2 hqP) hqp.symm) ▸ hqP
  · rw [gddVec_of_notMem_image_fst hB A j b hfst] at heq; exact False.elim (hmiss p hpb heq)

/-- Two rows missing `b.1` in `A` with equal `gddVec` on `b` share their subset component. -/
theorem snd_eq_of_gddVec_eq (hB : B_set.IsTGDD t m q L 1 (Prod.fst : col × α → col))
    (A : Matrix ρ col α) {j₁ j₂ : TGDDRow ρ L t} {b : B_set}
    (hmiss₁ : ∀ p ∈ b.1, A j₁.1 p.1 ≠ p.2) (hmiss₂ : ∀ p ∈ b.1, A j₂.1 p.1 ≠ p.2)
    (heq : gddVec hB A j₁ b = gddVec hB A j₂ b) : j₁.2 = j₂.2 := by
  classical
  apply gddBlockSubset_injective hB b
  rw [← filter_gddVec_eq_gddBlockSubset hB A j₁ b hmiss₁,
    ← filter_gddVec_eq_gddBlockSubset hB A j₂ b hmiss₂, heq]
end GDDVec

section CandidatePDA
variable {ρ col α : Type*} [Fintype ρ] [Fintype col] [Fintype α] {t m q L s : ℕ}
  {B_set : Finset (Finset (col × α))}

/-- Column fiber of rows `j : TGDDRow ρ L t` missing `b` in `A` and yielding `e` under `gddVec`. -/
@[nolint defsWithUnderscore]
noncomputable def colFiber (hB : B_set.IsTGDD t m q L 1 (Prod.fst : col × α → col))
    (A : Matrix ρ col α) (b : B_set) (e : col → α) : Finset (TGDDRow ρ L t) := by
  classical
  exact Finset.univ.filter fun j ↦ (∀ p ∈ b.1, A j.1 p.1 ≠ p.2) ∧ gddVec hB A j b = e

/-- Membership characterization for `colFiber`. -/
@[simp, grind =] theorem mem_colFiber {hB : B_set.IsTGDD t m q L 1 (Prod.fst : col × α → col)}
    {A : Matrix ρ col α} {b : B_set} {e : col → α} {j : TGDDRow ρ L t} :
    j ∈ colFiber hB A b e ↔ (∀ p ∈ b.1, A j.1 p.1 ≠ p.2) ∧ gddVec hB A j b = e := by
  classical
  simp [colFiber]

/-- Every column fiber `colFiber hB A b e` has cardinality at most `(q - 1) ^ t`. -/
theorem card_colFiber_le (hB : B_set.IsTGDD t m q L 1 (Prod.fst : col × α → col))
    {A : Matrix ρ col α} (hA : A.IsOrthogonalArray 1 m q s) (b : B_set) (e : col → α) :
    #(colFiber hB A b e) ≤ (q - 1) ^ t := by
  classical
  by_cases hne : (colFiber hB A b e).Nonempty
  · obtain ⟨j₀, hj₀⟩ := hne; rcases mem_colFiber.mp hj₀ with ⟨hmiss₀, hvec₀⟩
    let P₀ := gddBlockSubset hB b j₀.2; let U₀ := P₀.image Prod.fst
    have hU₀_card : #U₀ = t := (Finset.card_image_of_injOn
      (injOn_fst_gddBlockSubset hB b j₀.2)).trans (card_gddBlockSubset hB b j₀.2)
    have hj_snd : ∀ j : colFiber hB A b e, j.1.2 = j₀.2 := fun j ↦
      snd_eq_of_gddVec_eq hB A (mem_colFiber.mp j.2).1 hmiss₀
        ((mem_colFiber.mp j.2).2.trans hvec₀.symm)
    have hj_ne : ∀ (j : colFiber hB A b e) (u : U₀), A j.1.1 u.1 ≠ e u.1 := fun j u ↦ by
      rcases Finset.mem_image.mp u.2 with ⟨p, hpP₀, hp_fst⟩
      rw [show e u.1 = p.2 by rw [← hvec₀, ← hp_fst]; exact gddVec_of_mem hB A j₀ b hpP₀, ← hp_fst]
      exact (mem_colFiber.mp j.2).1 p (gddBlockSubset_subset hB b j₀.2 hpP₀)
    let Φ : colFiber hB A b e → ((u : U₀) → {a : α // a ≠ e u.1}) :=
      fun j u ↦ ⟨A j.1.1 u.1, hj_ne j u⟩
    have hΦ_inj : Function.Injective Φ := fun j₁ j₂ hΦ ↦ Subtype.ext (Prod.ext
      (isOrthogonalArray_row_injective hA (funext fun u ↦ by
        by_cases hu : u ∈ U₀
        · exact congrArg Subtype.val (congrFun hΦ ⟨u, hu⟩)
        · have hu₁ : u ∉ (gddBlockSubset hB b j₁.1.2).image Prod.fst := by
            simpa [U₀, P₀, hj_snd j₁] using hu
          have hu₂ : u ∉ (gddBlockSubset hB b j₂.1.2).image Prod.fst := by
            simpa [U₀, P₀, hj_snd j₂] using hu
          exact (gddVec_of_notMem_image_fst hB A j₁.1 b hu₁).symm.trans
            ((congrFun ((mem_colFiber.mp j₁.2).2.trans (mem_colFiber.mp j₂.2).2.symm) u).trans
              (gddVec_of_notMem_image_fst hB A j₂.1 b hu₂))))
      ((hj_snd j₁).trans (hj_snd j₂).symm))
    have hle := Fintype.card_le_of_injective Φ hΦ_inj; rw [Fintype.card_coe, Fintype.card_pi] at hle
    have hsub_card : ∀ u : U₀, Fintype.card {a : α // a ≠ e u.1} = q - 1 := fun u ↦ by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hA.card_levels]
    simpa [hsub_card, Finset.prod_const, Finset.card_univ, Fintype.card_coe, hU₀_card] using hle
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _

/-- Zero-based occurrence rank of row `j` within `colFiber hB A b e`. -/
@[nolint defsWithUnderscore]
noncomputable def colOccRank (hB : B_set.IsTGDD t m q L 1 (Prod.fst : col × α → col))
    (A : Matrix ρ col α) (b : B_set) (e : col → α) (j : TGDDRow ρ L t) : ℕ :=
  let eRow : TGDDRow ρ L t ≃ Fin (Fintype.card (TGDDRow ρ L t)) := Fintype.equivFinOfCardEq rfl
  #((colFiber hB A b e).filter fun j' ↦ eRow j' < eRow j)

/-- For every `j ∈ colFiber hB A b e`, `colOccRank hB A b e j < #(colFiber hB A b e)`. -/
theorem colOccRank_lt (hB : B_set.IsTGDD t m q L 1 (Prod.fst : col × α → col))
    (A : Matrix ρ col α) {b : B_set} {e : col → α} {j : TGDDRow ρ L t}
    (hj : j ∈ colFiber hB A b e) : colOccRank hB A b e j < #(colFiber hB A b e) := by
  let eRow : TGDDRow ρ L t ≃ Fin (Fintype.card (TGDDRow ρ L t)) := Fintype.equivFinOfCardEq rfl
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _,
    fun heq ↦ ?_⟩)
  have hmem : j ∈ (colFiber hB A b e).filter (fun j' ↦ eRow j' < eRow j) := by rwa [heq]
  exact lt_irrefl _ (Finset.mem_filter.mp hmem).2

/-- On `colFiber hB A b e`, `colOccRank hB A b e` is injective. -/
theorem colOccRank_injOn (hB : B_set.IsTGDD t m q L 1 (Prod.fst : col × α → col))
    (A : Matrix ρ col α) (b : B_set) (e : col → α) {j₁ j₂ : TGDDRow ρ L t}
    (hj₁ : j₁ ∈ colFiber hB A b e) (hj₂ : j₂ ∈ colFiber hB A b e)
    (heq : colOccRank hB A b e j₁ = colOccRank hB A b e j₂) : j₁ = j₂ := by
  let eRow : TGDDRow ρ L t ≃ Fin (Fintype.card (TGDDRow ρ L t)) := Fintype.equivFinOfCardEq rfl
  have hlt_card : ∀ {a b' : TGDDRow ρ L t}, a ∈ colFiber hB A b e → eRow a < eRow b' →
      colOccRank hB A b e a < colOccRank hB A b e b' := fun {a b'} ha hlt ↦
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨fun j' hj' ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj').1,
        (Finset.mem_filter.mp hj').2.trans hlt⟩, fun hset ↦ by
          have hm : a ∈ (colFiber hB A b e).filter (fun j' ↦ eRow j' < eRow a) := by
            rw [hset]; exact Finset.mem_filter.mpr ⟨ha, hlt⟩
          exact lt_irrefl _ (Finset.mem_filter.mp hm).2⟩)
  by_contra hne
  rcases lt_or_gt_of_ne (fun h ↦ hne (eRow.injective h) : eRow j₁ ≠ eRow j₂) with hlt | hgt
  · exact (hlt_card hj₁ hlt).ne heq
  · exact (hlt_card hj₂ hgt).ne heq.symm

/-- Occurrence ranks on `colFiber hB A b e` biject onto `Finset.range #(colFiber hB A b e)`. -/
theorem image_colOccRank_colFiber (hB : B_set.IsTGDD t m q L 1 (Prod.fst : col × α → col))
    (A : Matrix ρ col α) (b : B_set) (e : col → α) :
    (colFiber hB A b e).image (colOccRank hB A b e) = Finset.range #(colFiber hB A b e) := by
  refine Finset.eq_of_subset_of_card_le (fun n hn ↦ ?_) ?_
  · rcases Finset.mem_image.mp hn with ⟨j, hj, rfl⟩
    exact Finset.mem_range.mpr (colOccRank_lt hB A hj)
  · rw [Finset.card_range, Finset.card_image_of_injOn
      (fun j₁ hj₁ j₂ hj₂ h ↦ colOccRank_injOn hB A b e hj₁ hj₂ h)]

/-- Candidate PDA placing `.star` when `A j.1` meets `b.1` and `.msg (e, rank)` otherwise. -/
@[nolint defsWithUnderscore]
noncomputable def tGDDCandidatePDA (hB : B_set.IsTGDD t m q L 1 (Prod.fst : col × α → col))
    {A : Matrix ρ col α} (hA : A.IsOrthogonalArray 1 m q s) :
    Matrix (TGDDRow ρ L t) B_set (PDAEntry ((col → α) × Fin ((q - 1) ^ t))) :=
  Matrix.of fun j b ↦ by
    classical
    exact if h : ∀ p ∈ b.1, A j.1 p.1 ≠ p.2 then
      let e := gddVec hB A j b
      PDAEntry.msg (e, ⟨colOccRank hB A b e j,
        (colOccRank_lt hB A (mem_colFiber.mpr ⟨h, rfl⟩)).trans_le (card_colFiber_le hB hA b e)⟩)
    else PDAEntry.star

/-- Star-entry characterization for `tGDDCandidatePDA`. -/
@[simp, grind =] theorem tGDDCandidatePDA_eq_star_iff
    (hB : B_set.IsTGDD t m q L 1 (Prod.fst : col × α → col)) {A : Matrix ρ col α}
    (hA : A.IsOrthogonalArray 1 m q s) (j : TGDDRow ρ L t) (b : B_set) :
    tGDDCandidatePDA hB hA j b = .star ↔ ∃ p ∈ b.1, A j.1 p.1 = p.2 := by
  classical
  dsimp only [tGDDCandidatePDA, Matrix.of_apply]; split_ifs with h
  · exact ⟨fun hc ↦ (nomatch hc), fun ⟨p, hp, heq⟩ ↦ h p hp heq⟩
  · refine ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩; push Not at h; exact h

/-- Message-entry characterization for `tGDDCandidatePDA`. -/
theorem tGDDCandidatePDA_eq_msg_iff (hB : B_set.IsTGDD t m q L 1 (Prod.fst : col × α → col))
    {A : Matrix ρ col α} (hA : A.IsOrthogonalArray 1 m q s)
    (j : TGDDRow ρ L t) (b : B_set) (er : (col → α) × Fin ((q - 1) ^ t)) :
    tGDDCandidatePDA hB hA j b = .msg er ↔
      j ∈ colFiber hB A b er.1 ∧ colOccRank hB A b er.1 j = er.2.1 := by
  classical
  dsimp only [tGDDCandidatePDA, Matrix.of_apply]; split_ifs with h
  · simp only [PDAEntry.msg.injEq, Prod.ext_iff, Fin.ext_iff, mem_colFiber]
    exact ⟨fun ⟨he, hr⟩ ↦ ⟨⟨h, he⟩, he ▸ hr⟩, fun ⟨⟨_, he⟩, hr⟩ ↦ ⟨he, he ▸ hr⟩⟩
  · exact ⟨fun hc ↦ (nomatch hc), fun ⟨hj, _⟩ ↦ absurd (mem_colFiber.mp hj).1 h⟩

/-- Latin-star PDA condition C3 for `tGDDCandidatePDA`. -/
theorem tGDDCandidatePDA_c3 (hB : B_set.IsTGDD t m q L 1 (Prod.fst : col × α → col))
    {A : Matrix ρ col α} (hA : A.IsOrthogonalArray 1 m q s)
    (j₁ j₂ : TGDDRow ρ L t) (b₁ b₂ : B_set) (er : (col → α) × Fin ((q - 1) ^ t))
    (hne : (j₁, b₁) ≠ (j₂, b₂)) (h1 : tGDDCandidatePDA hB hA j₁ b₁ = .msg er)
    (h2 : tGDDCandidatePDA hB hA j₂ b₂ = .msg er) :
    j₁ ≠ j₂ ∧ b₁ ≠ b₂ ∧
      tGDDCandidatePDA hB hA j₁ b₂ = .star ∧ tGDDCandidatePDA hB hA j₂ b₁ = .star := by
  classical
  obtain ⟨hj₁, hr₁⟩ := (tGDDCandidatePDA_eq_msg_iff hB hA j₁ b₁ er).mp h1
  obtain ⟨hj₂, hr₂⟩ := (tGDDCandidatePDA_eq_msg_iff hB hA j₂ b₂ er).mp h2
  have hb_ne : b₁ ≠ b₂ := fun hb ↦ by
    subst hb; exact hne (Prod.ext (colOccRank_injOn hB A b₁ er.1 hj₁ hj₂ (hr₁.trans hr₂.symm)) rfl)
  let P₁ := gddBlockSubset hB b₁ j₁.2; let P₂ := gddBlockSubset hB b₂ j₂.2
  have hP_ne : P₁ ≠ P₂ := fun hP ↦ hb_ne (Finset.card_le_one.mp
    (BlockDesign.IsTGDD.card_filter_subset_eq hB (card_gddBlockSubset hB b₁ j₁.2)
      (injOn_fst_gddBlockSubset hB b₁ j₁.2)).le b₁
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, gddBlockSubset_subset hB b₁ j₁.2⟩) b₂
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by change P₁ ⊆ b₂.1; rw [hP]; exact gddBlockSubset_subset hB b₂ j₂.2⟩))
  let U₁ := P₁.image Prod.fst; let U₂ := P₂.image Prod.fst
  have hU₁_card : #U₁ = t := (Finset.card_image_of_injOn
    (injOn_fst_gddBlockSubset hB b₁ j₁.2)).trans (card_gddBlockSubset hB b₁ j₁.2)
  have hU₂_card : #U₂ = t := (Finset.card_image_of_injOn
    (injOn_fst_gddBlockSubset hB b₂ j₂.2)).trans (card_gddBlockSubset hB b₂ j₂.2)
  have hU_ne : U₁ ≠ U₂ := fun hU ↦ hP_ne (Finset.eq_of_subset_of_card_le (fun p₁ hp₁ ↦ by
    have hp₁U₂ : p₁.1 ∈ U₂ := by
      rw [← hU]; exact Finset.mem_image_of_mem Prod.fst hp₁
    rcases Finset.mem_image.mp hp₁U₂ with ⟨p₂, hp₂, hfst⟩
    have hv₁ : er.1 p₁.1 = p₁.2 :=
      (congrFun (mem_colFiber.mp hj₁).2.symm p₁.1).trans (gddVec_of_mem hB A j₁ b₁ hp₁)
    have hv₂ : er.1 p₁.1 = p₂.2 := by
      rw [← hfst]; exact (congrFun (mem_colFiber.mp hj₂).2.symm p₂.1).trans
        (gddVec_of_mem hB A j₂ b₂ hp₂)
    rwa [Prod.ext hfst.symm (hv₁.symm.trans hv₂)])
    (by rw [card_gddBlockSubset, card_gddBlockSubset]))
  obtain ⟨u₂, hu₂U₂, hu₂_not⟩ := Finset.not_subset.mp fun hsub ↦
    hU_ne (Finset.eq_of_subset_of_card_le hsub (by rw [hU₁_card, hU₂_card])).symm
  obtain ⟨u₁, hu₁U₁, hu₁_not⟩ := Finset.not_subset.mp fun hsub ↦
    hU_ne (Finset.eq_of_subset_of_card_le hsub (by rw [hU₁_card, hU₂_card]))
  rcases Finset.mem_image.mp hu₂U₂ with ⟨p₂, hp₂P₂, hp₂_fst⟩
  rcases Finset.mem_image.mp hu₁U₁ with ⟨p₁, hp₁P₁, hp₁_fst⟩
  have hAj₁ : A j₁.1 p₂.1 = p₂.2 :=
    (gddVec_of_notMem_image_fst hB A j₁ b₁ (by rwa [hp₂_fst])).symm.trans
      ((congrFun ((mem_colFiber.mp hj₁).2.trans (mem_colFiber.mp hj₂).2.symm) p₂.1).trans
        (gddVec_of_mem hB A j₂ b₂ hp₂P₂))
  have hAj₂ : A j₂.1 p₁.1 = p₁.2 :=
    (gddVec_of_notMem_image_fst hB A j₂ b₂ (by rwa [hp₁_fst])).symm.trans
      ((congrFun ((mem_colFiber.mp hj₂).2.trans (mem_colFiber.mp hj₁).2.symm) p₁.1).trans
        (gddVec_of_mem hB A j₁ b₁ hp₁P₁))
  have hp₂b₂ := gddBlockSubset_subset hB b₂ j₂.2 hp₂P₂
  have hp₁b₁ := gddBlockSubset_subset hB b₁ j₁.2 hp₁P₁
  exact ⟨fun hj ↦ (mem_colFiber.mp hj₂).1 p₂ hp₂b₂ (by rwa [← hj]), hb_ne,
    (tGDDCandidatePDA_eq_star_iff hB hA j₁ b₂).mpr ⟨p₂, hp₂b₂, hAj₁⟩,
    (tGDDCandidatePDA_eq_star_iff hB hA j₂ b₁).mpr ⟨p₁, hp₁b₁, hAj₂⟩⟩

/-- Compressing `tGDDCandidatePDA hB hA` gives a `(K, F, Z, S)` PDA with
`0 < S ≤ (q - 1) ^ t * q ^ m`. -/
theorem tGDD_isPDA_compressPDA [DecidableEq α]
    (hB : B_set.IsTGDD t m q L 1 (Prod.fst : col × α → col))
    {A : Matrix ρ col α} (hA : A.IsOrthogonalArray 1 m q s) (ht : 1 ≤ t) (hLs : L ≤ s) :
    IsPDA (m.choose t * q ^ t / L.choose t) (q ^ s * L.choose t)
        ((q ^ s - (q - 1) ^ L * q ^ (s - L)) * L.choose t)
        #(usedLabels (tGDDCandidatePDA hB hA)) (compressPDA (tGDDCandidatePDA hB hA)) ∧
      0 < #(usedLabels (tGDDCandidatePDA hB hA)) ∧
      #(usedLabels (tGDDCandidatePDA hB hA)) ≤ (q - 1) ^ t * q ^ m := by
  classical
  have htL := BlockDesign.IsTGDD.t_le_L hB; have hLm := BlockDesign.IsTGDD.L_le_m hB
  have hq := hA.two_le_levels
  have hcol : Fintype.card B_set = m.choose t * q ^ t / L.choose t := by
    simpa [one_mul] using BlockDesign.IsTGDD.card_blocks_eq hB
  have hK_pos : 0 < m.choose t * q ^ t / L.choose t := by
    have hmul : #B_set * L.choose t = m.choose t * q ^ t := by simpa using hB.card_mul_choose_eq
    have hB_pos : 0 < #B_set := Nat.pos_of_mul_pos_right
      (hmul ▸ mul_pos (Nat.choose_pos (htL.trans hLm)) (pow_pos (by omega) _))
    rwa [← Fintype.card_coe, hcol] at hB_pos
  have hZ_pos := tGDD_Z_pos hq ht htL hLs; have hZF := tGDD_Z_lt_F hq ht htL hLs
  have hPDA := isPDA_compressPDA hK_pos (lt_trans hZ_pos hZF) hZ_pos hcol
    (card_tGDDRow_of_isOrthogonalArray hA L t)
    (fun b ↦ by rw [← tGDDUserRetrieve_card_col hB hA hLs b]; congr 1; ext j; simp) hZF
    (tGDDCandidatePDA_c3 hB hA)
  exact ⟨hPDA, hPDA.pos_S, (card_usedLabels_le _).trans_eq (by
    rw [Fintype.card_prod, Fintype.card_fun, hA.card_cols, hA.card_levels, Fintype.card_fin,
      mul_comm])⟩

/-! ### 5. Exact label-count and orthogonal-array row-agreement formulas -/

/-- A message pair `(e, r)` occurs in `tGDDCandidatePDA hB hA` iff `r.1 < #(colFiber hB A b e)` for
some `b : B_set`. -/
theorem mem_usedLabels_tGDDCandidatePDA_iff [DecidableEq α]
    (hB : B_set.IsTGDD t m q L 1 (Prod.fst : col × α → col))
    {A : Matrix ρ col α} (hA : A.IsOrthogonalArray 1 m q s)
    (er : (col → α) × Fin ((q - 1) ^ t)) :
    er ∈ usedLabels (tGDDCandidatePDA hB hA) ↔ ∃ b : B_set, er.2.1 < #(colFiber hB A b er.1) := by
  rw [mem_usedLabels]; refine ⟨fun ⟨j, b, hjb⟩ ↦ ?_, fun ⟨b, hlt⟩ ↦ ?_⟩
  · obtain ⟨hj, hr⟩ := (tGDDCandidatePDA_eq_msg_iff hB hA j b er).mp hjb
    exact ⟨b, hr ▸ colOccRank_lt hB A hj⟩
  · rcases Finset.mem_image.mp ((image_colOccRank_colFiber hB A b er.1).symm ▸
      Finset.mem_range.mpr hlt) with ⟨j, hj, hr⟩
    exact ⟨j, b, (tGDDCandidatePDA_eq_msg_iff hB hA j b er).mpr ⟨hj, hr⟩⟩

/-- Exact formula for `#(usedLabels (tGDDCandidatePDA hB hA))` as the sum of fiber suprema. -/
theorem card_usedLabels_tGDDCandidatePDA_eq_sum_sup [DecidableEq col] [DecidableEq α]
    (hB : B_set.IsTGDD t m q L 1 (Prod.fst : col × α → col))
    {A : Matrix ρ col α} (hA : A.IsOrthogonalArray 1 m q s) :
    #(usedLabels (tGDDCandidatePDA hB hA)) =
      ∑ e : col → α, (Finset.univ : Finset B_set).sup (fun b ↦ #(colFiber hB A b e)) := by
  rw [Finset.card_eq_sum_card_fiberwise (s := usedLabels (tGDDCandidatePDA hB hA))
    (t := (Finset.univ : Finset (col → α))) (f := Prod.fst) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  let M := (Finset.univ : Finset B_set).sup (fun b ↦ #(colFiber hB A b e))
  have hM_le : M ≤ (q - 1) ^ t := Finset.sup_le fun b _ ↦ card_colFiber_le hB hA b e
  refine (Finset.card_bij (fun er _ ↦ er.2.1) (fun er her ↦ ?_) (fun _ h₁ _ h₂ heq ↦
    Prod.ext ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm) (Fin.ext heq))
    (fun k hk ↦ ?_)).trans (Finset.card_range M)
  · rw [Finset.mem_filter] at her
    rcases (mem_usedLabels_tGDDCandidatePDA_iff hB hA er).mp her.1 with ⟨b, hb⟩; rw [her.2] at hb
    exact Finset.mem_range.mpr (lt_of_lt_of_le hb
      (Finset.le_sup (f := fun b ↦ #(colFiber hB A b e)) (Finset.mem_univ b)))
  · obtain ⟨b, -, hb⟩ := (Finset.lt_sup_iff (f := fun b : B_set ↦ #(colFiber hB A b e))).mp
      (Finset.mem_range.mp hk)
    let r : Fin ((q - 1) ^ t) := ⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) hM_le⟩
    exact ⟨(e, r), Finset.mem_filter.mpr
      ⟨(mem_usedLabels_tGDDCandidatePDA_iff hB hA (e, r)).mpr ⟨b, hb⟩, rfl⟩, rfl⟩

/-- When `L = t`, `#(colFiber hB A b e)` counts rows `r` agreeing with `e` outside
`b.1.image Prod.fst` if `e` extends `b.1`, and `0` otherwise. -/
theorem card_colFiber_of_L_eq_t [DecidableEq col] [DecidableEq α]
    (hB : B_set.IsTGDD t m q L 1 (Prod.fst : col × α → col)) (hLt : L = t)
    (A : Matrix ρ col α) (b : B_set) (e : col → α) :
    #(colFiber hB A b e) = if ∀ p ∈ b.1, e p.1 = p.2 then
        #(Finset.univ.filter fun r : ρ ↦
          (Finset.univ.filter fun u : col ↦ A r u = e u) = Finset.univ \ b.1.image Prod.fst)
      else 0 := by
  let T₀ : {T : Finset (Fin L) // #T = t} := ⟨Finset.univ, by simp [hLt]⟩
  have hT_uniq : ∀ T : {T : Finset (Fin L) // #T = t}, T = T₀ := fun T ↦
    Subtype.ext (Finset.eq_univ_of_card T.1 (by simp [T.2, hLt]))
  split_ifs with he
  · refine Finset.card_bij (fun j _ ↦ j.1) (fun j hj ↦ ?_)
      (fun j₁ _ j₂ _ hfst ↦ Prod.ext hfst ((hT_uniq j₁.2).trans (hT_uniq j₂.2).symm))
      (fun r hr ↦ ?_)
    · obtain ⟨hmiss, hvec⟩ := mem_colFiber.mp hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.ext fun u ↦ ?_⟩
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
      refine ⟨fun hAu hu ↦ ?_, fun hu ↦ ?_⟩
      · rcases Finset.mem_image.mp hu with ⟨p, hpb, rfl⟩; exact hmiss p hpb (hAu.trans (he p hpb))
      · rw [← hvec, gddVec_of_notMem_image_fst hB A j b
          (by rwa [gddBlockSubset_eq_self_of_eq hB hLt b j.2])]
    · have hset := (Finset.mem_filter.mp hr).2
      refine ⟨(r, T₀), mem_colFiber.mpr ⟨fun p hpb hAp ↦ ?_, funext fun u ↦ ?_⟩, rfl⟩
      · have hp_mem : p.1 ∈ Finset.univ \ b.1.image Prod.fst := by
          rw [← hset]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAp.trans (he p hpb).symm⟩
        exact (Finset.mem_sdiff.mp hp_mem).2 (Finset.mem_image_of_mem Prod.fst hpb)
      · by_cases hu : u ∈ b.1.image Prod.fst
        · rcases Finset.mem_image.mp hu with ⟨p, hpb, rfl⟩
          rw [gddVec_of_mem hB A (r, T₀) b
            (by rwa [gddBlockSubset_eq_self_of_eq hB hLt b T₀]), he p hpb]
        · have hAu : u ∈ Finset.univ.filter (fun u' : col ↦ A r u' = e u') := by
            rw [hset]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩
          rw [gddVec_of_notMem_image_fst hB A (r, T₀) b
            (by rwa [gddBlockSubset_eq_self_of_eq hB hLt b T₀]), (Finset.mem_filter.mp hAu).2]
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro j hj
    refine he fun p hpb ↦ ?_
    rw [← (mem_colFiber.mp hj).2, gddVec_of_mem hB A j b
      (by rwa [gddBlockSubset_eq_self_of_eq hB hLt b j.2])]
end CandidatePDA

/-- Number of rows `r : ρ` of `A` agreeing with `e` on `Finset.univ \ U` and disagreeing on `U`. -/
@[nolint defsWithUnderscore]
def oaAgreeExact {ρ col α : Type*} [Fintype ρ] [Fintype col] [DecidableEq col] [DecidableEq α]
    (A : Matrix ρ col α) (e : col → α) (U : Finset col) : ℕ :=
  #(Finset.univ.filter fun r : ρ ↦ (Finset.univ.filter fun u ↦ A r u = e u) = Finset.univ \ U)

/-- Definitional unfolding of `oaAgreeExact`. -/
theorem oaAgreeExact_def {ρ col α : Type*} [Fintype ρ] [Fintype col] [DecidableEq col]
    [DecidableEq α] (A : Matrix ρ col α) (e : col → α) (U : Finset col) :
    oaAgreeExact A e U = #(Finset.univ.filter fun r : ρ ↦
      (Finset.univ.filter fun u ↦ A r u = e u) = Finset.univ \ U) := by rfl

/-- When `L = t`, the supremum of `#(colFiber hB A b e)` over `b : B_set` equals the supremum of
`oaAgreeExact A e U` over `t`-subsets `U ⊆ col`. -/
theorem sup_colFiber_eq_sup_oaAgreeExact {ρ col α : Type*} [Fintype ρ] [Fintype col] [Fintype α]
    [DecidableEq col] [DecidableEq α] {t m q L : ℕ} {B_set : Finset (Finset (col × α))}
    (hB : B_set.IsTGDD t m q L 1 (Prod.fst : col × α → col)) (hLt : L = t)
    (A : Matrix ρ col α) (e : col → α) :
    (Finset.univ : Finset B_set).sup (fun b ↦ #(colFiber hB A b e)) =
      ((Finset.univ : Finset col).powersetCard t).sup (fun U ↦ oaAgreeExact A e U) := by
  refine le_antisymm (Finset.sup_le fun b _ ↦ ?_) (Finset.sup_le fun U hU ↦ ?_)
  · rw [card_colFiber_of_L_eq_t hB hLt A b e]; split_ifs with he
    · exact Finset.le_sup (f := fun U ↦ oaAgreeExact A e U) (Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, (Finset.card_image_of_injOn (BlockDesign.IsTGDD.injOn_block hB b)
          ).trans ((BlockDesign.IsTGDD.card_block hB b).trans hLt)⟩)
    · exact Nat.zero_le _
  · let P : Finset (col × α) := U.image fun u ↦ (u, e u)
    have hP_card : #P = t := (Finset.card_image_of_injective _ fun _ _ h ↦
      congrArg Prod.fst h).trans (Finset.mem_powersetCard.mp hU).2
    have hP_inj : Set.InjOn Prod.fst (P : Set (col × α)) := fun p₁ hp₁ p₂ hp₂ hfst ↦ by
      rcases Finset.mem_image.mp hp₁ with ⟨u₁, _, rfl⟩
      rcases Finset.mem_image.mp hp₂ with ⟨u₂, _, rfl⟩; dsimp at hfst; subst hfst; rfl
    have hcnt := (Finset.isTGDD_iff.mp hB).2.2.2.2.2.2.2 P hP_card hP_inj
    obtain ⟨b₀, hb₀_filt⟩ := Finset.card_pos.mp (by omega : 0 < #(B_set.filter (P ⊆ ·)))
    obtain ⟨hb₀_mem, hPb₀⟩ := Finset.mem_filter.mp hb₀_filt
    have hb₀_card : #b₀ = L := BlockDesign.IsTGDD.card_block hB ⟨b₀, hb₀_mem⟩
    have hb₀_eq : b₀ = P := (Finset.eq_of_subset_of_card_le hPb₀ (by omega)).symm
    have hb₀_ext : ∀ p ∈ b₀, e p.1 = p.2 := by
      rw [hb₀_eq]; intro p hp; rcases Finset.mem_image.mp hp with ⟨u, _, rfl⟩; rfl
    have hb₀_img : b₀.image Prod.fst = U := by rw [hb₀_eq]; ext u; simp [P]
    have hval : #(colFiber hB A ⟨b₀, hb₀_mem⟩ e) = oaAgreeExact A e U := by
      rw [card_colFiber_of_L_eq_t hB hLt A ⟨b₀, hb₀_mem⟩ e]; split_ifs with he
      · rw [hb₀_img]; rfl
      · exact absurd hb₀_ext he
    rw [← hval]; exact Finset.le_sup (f := fun b : B_set ↦ #(colFiber hB A b e))
      (Finset.mem_univ (⟨b₀, hb₀_mem⟩ : B_set))

/-- Number of vectors `w : col → α` agreeing with `v` outside `U` and disagreeing on `U`. -/
theorem card_vectors_agree_compl {col α : Type*} [Fintype col] [Fintype α]
    [DecidableEq col] [DecidableEq α] (v : col → α) (U : Finset col) :
    #(Finset.univ.filter fun w : col → α ↦
      (Finset.univ.filter fun u : col ↦ w u = v u) = Finset.univ \ U) =
      (Fintype.card α - 1) ^ #U := by
  let Φ : ((u : U) → {a : α // a ≠ v u.1}) → (col → α) :=
    fun f u ↦ if hu : u ∈ U then (f ⟨u, hu⟩).1 else v u
  have hbij : #(Finset.univ : Finset ((u : U) → {a : α // a ≠ v u.1})) =
      #(Finset.univ.filter fun w : col → α ↦
        (Finset.univ.filter fun u : col ↦ w u = v u) = Finset.univ \ U) := by
    refine Finset.card_bij (fun f _ ↦ Φ f) (fun f _ ↦ ?_) (fun _ _ _ _ hf ↦ ?_) (fun w hw ↦ ?_)
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.ext fun u ↦ ?_⟩
      by_cases hu : u ∈ U <;> [simp [Φ, hu, (f ⟨u, hu⟩).2]; simp [Φ, hu]]
    · ext u; simpa [Φ, u.2] using congrFun hf u.1
    · have hset := (Finset.mem_filter.mp hw).2
      have hne_on : ∀ u : U, w u.1 ≠ v u.1 := fun u heq ↦ by
        have hm : u.1 ∈ Finset.univ \ U := by
          rw [← hset]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
        exact (Finset.mem_sdiff.mp hm).2 u.2
      refine ⟨fun u ↦ ⟨w u.1, hne_on u⟩, Finset.mem_univ _, funext fun u ↦ ?_⟩
      by_cases hu : u ∈ U
      · simp [Φ, hu]
      · have hm : u ∈ Finset.univ.filter (fun u' ↦ w u' = v u') := by
          rw [hset]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩
        simp [Φ, hu, (Finset.mem_filter.mp hm).2]
  rw [← hbij, Finset.card_univ, Fintype.card_pi]
  have hsub : ∀ u : U, Fintype.card {a : α // a ≠ v u.1} = Fintype.card α - 1 := fun u ↦ by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  simp_rw [hsub, Finset.prod_const, Finset.card_univ, Fintype.card_coe]

private theorem oaAgreeExact_add_insert {ρ col α : Type*} [Fintype ρ] [Fintype col] [Fintype α]
    [DecidableEq col] [DecidableEq α] {m q s : ℕ} {A : Matrix ρ col α}
    (hA : A.IsOrthogonalArray 1 m q s) (hs : s = m - 1) (e : col → α)
    {W : Finset col} {x : col} (hx : x ∉ W) :
    oaAgreeExact A e W + oaAgreeExact A e (insert x W) = (q - 1) ^ #W := by
  let _ : DecidableEq ρ := Classical.decEq ρ
  let Sx : Finset col := Finset.univ.erase x
  have hSx : #Sx = s := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, hA.card_cols, hs]
  let W' : Finset Sx := Finset.univ.filter fun u : Sx ↦ u.1 ∈ W
  have hW' : #W' = #W := Finset.card_bij (fun u _ ↦ u.1)
    (fun u hu ↦ (Finset.mem_filter.mp hu).2) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun w hw ↦ ⟨⟨w, Finset.mem_erase.mpr ⟨fun h ↦ hx (h ▸ hw), Finset.mem_univ w⟩⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩)
  let F₀ := Finset.univ.filter fun r : ρ ↦
    (Finset.univ.filter fun u ↦ A r u = e u) = Finset.univ \ W
  let F₁ := Finset.univ.filter fun r : ρ ↦
    (Finset.univ.filter fun u ↦ A r u = e u) = Finset.univ \ insert x W
  have hdisj : Disjoint F₀ F₁ := Finset.disjoint_left.mpr fun r hr₀ hr₁ ↦ by
    have heq := (Finset.mem_filter.mp hr₀).2.symm.trans (Finset.mem_filter.mp hr₁).2
    have hx₀ : x ∈ Finset.univ \ W := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
    rw [heq] at hx₀; exact (Finset.mem_sdiff.mp hx₀).2 (Finset.mem_insert_self x W)
  have hunion : F₀ ∪ F₁ = Finset.univ.filter fun r : ρ ↦
      (Finset.univ.filter fun u : Sx ↦ A r u.1 = e u.1) = Finset.univ \ W' := by
    ext r; simp only [F₀, F₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      and_true, Finset.ext_iff, Finset.mem_sdiff, W', Sx, Finset.mem_erase, Subtype.forall]
    refine ⟨fun hr u hux ↦ by rcases hr with hr | hr <;> simp [hr u, hux], fun hr ↦ ?_⟩
    by_cases hrx : A r x = e x
    · left; intro u; by_cases hux : u = x <;> [simp [hux, hrx, hx]; exact hr u hux]
    · right; intro u; by_cases hux : u = x
      · subst hux; simp [hrx]
      · simpa [Finset.mem_insert, hux] using hr u hux
  have hbij_res : #(F₀ ∪ F₁) = #(Finset.univ.filter fun w : Sx → α ↦
      (Finset.univ.filter fun u : Sx ↦ w u = e u.1) = Finset.univ \ W') := by
    rw [hunion]; refine Finset.card_bij (fun r _ u ↦ A r u.1)
      (fun r hr ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩)
      (fun r₁ _ r₂ _ h ↦ Finset.card_le_one.mp (hA.card_filter_eq hSx (fun u ↦ A r₁ u.1)).le r₁
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ ↦ rfl⟩) r₂
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u ↦ (congrFun h u).symm⟩)) fun w hw ↦ ?_
    obtain ⟨r, hr⟩ := Finset.card_pos.mp (by rw [hA.card_filter_eq hSx w]; decide)
    have hrw : (fun u : Sx ↦ A r u.1) = w := funext (Finset.mem_filter.mp hr).2
    have hhw := (Finset.mem_filter.mp hw).2; rw [← hrw] at hhw
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hhw⟩, hrw⟩
  change #F₀ + #F₁ = (q - 1) ^ #W
  rw [← Finset.card_union_of_disjoint hdisj, hbij_res,
    card_vectors_agree_compl (fun u : Sx ↦ e u.1) W', hA.card_levels, hW']

/-- In any `OA_1(m, q, m - 1)`, `oaAgreeExact A e U` depends on `U` only through `#U`. -/
theorem oaAgreeExact_eq_of_s_eq_pred {ρ col α : Type*} [Fintype ρ] [Fintype col]
    [Fintype α] [DecidableEq col] [DecidableEq α] {m q s : ℕ} {A : Matrix ρ col α}
    (hA : A.IsOrthogonalArray 1 m q s) (hs : s = m - 1) (e : col → α) :
    ∀ {k : ℕ} {U₁ U₂ : Finset col}, #U₁ = k → #U₂ = k → oaAgreeExact A e U₁ = oaAgreeExact A e U₂
  | 0, U₁, U₂, h₁, h₂ => by rw [Finset.card_eq_zero.mp h₁, Finset.card_eq_zero.mp h₂]
  | k + 1, U₁, U₂, h₁, h₂ => by
      obtain ⟨x₁, hx₁⟩ := Finset.card_pos.mp (by omega : 0 < #U₁)
      obtain ⟨x₂, hx₂⟩ := Finset.card_pos.mp (by omega : 0 < #U₂)
      have hc₁ : #(U₁.erase x₁) = k := by rw [Finset.card_erase_of_mem hx₁, h₁]; rfl
      have hc₂ : #(U₂.erase x₂) = k := by rw [Finset.card_erase_of_mem hx₂, h₂]; rfl
      have hrec₁ := oaAgreeExact_add_insert hA hs e (Finset.notMem_erase x₁ U₁)
      have hrec₂ := oaAgreeExact_add_insert hA hs e (Finset.notMem_erase x₂ U₂)
      rw [Finset.insert_erase hx₁, hc₁] at hrec₁; rw [Finset.insert_erase hx₂, hc₂] at hrec₂
      have hih := oaAgreeExact_eq_of_s_eq_pred hA hs e hc₁ hc₂; omega

end Papers.arxiv_2310_20239
