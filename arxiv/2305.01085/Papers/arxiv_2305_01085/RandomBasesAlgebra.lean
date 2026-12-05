module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean McGuinness, "Serial Exchanges in
   Random Bases", arXiv:2305.01085 (v1), https://arxiv.org/abs/2305.01085v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Papers.arxiv_2305_01085.Exchange
public import Papers.arxiv_2305_01085.MatrixRank
public import Papers.arxiv_2305_01085.OrderedBases
public import Papers.arxiv_2305_01085.BlockCountingBounds

import Mathlib.Data.Matrix.Block
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.Coset.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Lower-Borel Cosets, Block-Diagonal Symmetry, and Serial Exchange Bounds

This module re-exports the ordered-basis model (`OrderedBases`) and forward/reverse block-exchange
counting bounds (`BlockCountingBounds`), and formalizes the lower-Borel coset and block-diagonal
subgroup counting bounds establishing Lemma 3.9 of Sean McGuinness, *Serial
Exchanges in Random Bases* (`arXiv:2305.01085v1`), together with concrete non-vacuity witnesses
over $\mathbb{F}_3$ ($q = 3, k = 2, n = 4$), under standard Lean axioms.

## Main declarations

- `exists_perm_col_hasSeqFullRank`: every `M ∈ GL(k, 𝔽)` admits a column permutation `π` such
  that `M.1.submatrix id π` has sequential full rank.
- `LowerBorel`, `natCard_lowerBorel_mul_right_hasSeqFullRank_ge`: lower-triangular Borel subgroup
  of `GL(k, 𝔽)` and the $\beta_k = (1 - q^{-1})^k$ fraction bound under right-multiplication on
  any `W₀ ∈ GL(k, 𝔽)`.
- `IsGoodBlock`, `card_good_block_ge_seqFullRankProb`: coset-by-coset lower bound showing at least
  a $\beta_k$ fraction of `g ∈ GL(k, 𝔽)` yield simultaneous sequential full rank for any fixed
  nonsingular blocks `A, B`.
- `blockDiagGL`, `indZ_mul_blockDiagGL`, `natCard_indZPrime_eq_zero_on_finset_le`,
  `natCard_sum_indZPrime_eq_zero_of_sum_indZ_eq_le`: block-diagonal `GL(k, 𝔽)^{n / k}` symmetry
  preserving `indZ` and establishing both assertions of Lemma 3.9.
- `nonvacuous_zmod3_dim4_block2`: explicit non-vacuity witness over `ZMod 3` in dimension $n = 4$
  with block size $k = 2$.

## Source correspondence

In `main.tex`:

- Section 3,  &  (lines 568–589): `exists_perm_col_hasSeqFullRank`,
  `LowerBorel`, `natCard_lowerBorel_mul_right_hasSeqFullRank_ge`,
  `card_good_block_ge_seqFullRankProb`, `blockDiagGL`, `natCard_indZPrime_eq_zero_on_finset_le`,
  `natCard_sum_indZPrime_eq_zero_of_sum_indZ_eq_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_01085

open Set Function
open Matrix (GeneralLinearGroup)
open scoped Matrix

private lemma natCard_sigmaFiber {α β : Type*} [Finite α] [Fintype β] (f : α → β) :
    Nat.card α = ∑ b : β, Nat.card {a : α // f a = b} := by
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]

/-! ### Section 1: Lower-Borel Cosets and Single-Block Serial Exchange Bound -/

section SerialExchangeBounds

/-- Every nonsingular `k × k` matrix `M ∈ GL(k, 𝔽)` admits a column permutation `π` such that
`M.1.submatrix id π` has sequential full rank. -/
theorem exists_perm_col_hasSeqFullRank {𝔽 : Type*} [Field 𝔽] {k : ℕ}
    (M : GeneralLinearGroup (Fin k) 𝔽) :
    ∃ π : Equiv.Perm (Fin k), HasSeqFullRank (M.1.submatrix id π) := by
  let D₁ := orderedBasisSet M
  let D₂ := orderedBasisSet (1 : GeneralLinearGroup (Fin k) 𝔽)
  have hcan : CanExchangeInto (spaceMatroid 𝔽 k) D₁ D₁ D₂ D₂ :=
    (canExchangeInto_def _ _ _ _ _).mpr ⟨orderedBasisSet_isBase M, orderedBasisSet_isBase 1,
      Subset.rfl, Subset.rfl, by rw [sdiff_self, empty_union]; exact orderedBasisSet_isBase M⟩
  have hcard : D₁.ncard = D₂.ncard := by rw [orderedBasisSet_ncard_eq, orderedBasisSet_ncard_eq]
  let x₂ : Fin k ↪ (Fin k → 𝔽) := ⟨(1 : GeneralLinearGroup (Fin k) 𝔽).1.col, col_injective 1⟩
  obtain ⟨x₁, hx₁, hbase⟩ :=
    exists_serial_ordering_of_canExchangeInto hcan hcard x₂ (orderedBasisSet_def 1).symm
  obtain ⟨π, rfl⟩ :=
    exists_perm_of_range_eq (f := ⟨M.1.col, col_injective M⟩)
      ((orderedBasisSet_def M).symm.trans hx₁.symm)
  refine ⟨π, (hasSeqFullRank_def _).mpr fun i ↦ ?_⟩
  have hb := hbase i
  rw [image_le_eq_range_castLE, image_le_eq_range_castLE] at hb
  have hc : Set.range (⇑x₂ ∘ Fin.castLE i.isLt) =
      (1 : GeneralLinearGroup (Fin k) 𝔽).1.col '' Set.range (Fin.castLEEmb i.isLt) := by
    rw [← Set.range_comp]; rfl
  have hd : Set.range (⇑(π.toEmbedding.trans ⟨M.1.col, col_injective M⟩) ∘ Fin.castLE i.isLt) =
      Set.range (M.1.col ∘ (π ∘ Fin.castLE i.isLt)) := rfl
  rw [hc, hd] at hb
  have hu := (isBase_exchange_cols_iff M 1 (Fin.castLEEmb i.isLt) (π ∘ Fin.castLE i.isLt)).mp hb
  simpa using hu

/-- Lower-triangular Borel subgroup of `GL(k, 𝔽)` consisting of invertible matrices `L` with
`L i j = 0` for `i < j`. -/
def LowerBorel (k : ℕ) (𝔽 : Type*) [Field 𝔽] : Subgroup (GeneralLinearGroup (Fin k) 𝔽) where
  carrier := {L | ∀ i j : Fin k, i < j → L.1 i j = 0}
  one_mem' i j hij := Matrix.one_apply_ne (ne_of_lt hij)
  mul_mem' {a b} ha hb i j hij := by
    rw [Units.val_mul, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    by_cases hiu : i < u
    · rw [ha i u hiu, zero_mul]
    · rw [hb u j (lt_of_le_of_lt (not_lt.mp hiu) hij), mul_zero]
  inv_mem' {L} hL i j hij := by
    let S : Submodule 𝔽 (Fin k → 𝔽) :=
      { carrier := {v | ∀ r : Fin k, r < j → v r = 0}
        add_mem' := fun hv hw r hr ↦ by simp [hv r hr, hw r hr]
        zero_mem' := fun _ _ ↦ rfl
        smul_mem' := fun c v hv r hr ↦ by simp [hv r hr] }
    have hmap : ∀ v ∈ S, L.1.mulVecLin v ∈ S := fun v hv r hr ↦ by
      change ∑ u, L.1 r u * v u = 0
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      by_cases huj : u < j
      · rw [hv u huj, mul_zero]
      · rw [hL r u (lt_of_lt_of_le hr (not_lt.mp huj)), zero_mul]
    let f : S →ₗ[𝔽] S := L.1.mulVecLin.restrict hmap
    have hinj : Injective f := fun x y hxy ↦ Subtype.ext <| by
      have hval : L.1.mulVec x.1 = L.1.mulVec y.1 := congr_arg Subtype.val hxy
      have := congr_arg (L⁻¹ : GeneralLinearGroup (Fin k) 𝔽).1.mulVec hval
      simpa [Matrix.mulVec_mulVec] using this
    obtain ⟨w, hw⟩ := LinearMap.surjective_of_injective hinj
      ⟨Pi.single j 1, fun r hr ↦ Pi.single_eq_of_ne (ne_of_lt hr) 1⟩
    have hLw : L.1.mulVec w.1 = Pi.single j 1 := congr_arg Subtype.val hw
    have hw_eq : w.1 = (L⁻¹ : GeneralLinearGroup (Fin k) 𝔽).1.col j := by
      have := congr_arg (L⁻¹ : GeneralLinearGroup (Fin k) 𝔽).1.mulVec hLw
      ext r; simpa [Matrix.mulVec_mulVec, Matrix.mulVec_single_one] using congr_fun this r
    rw [← w.2 i hij, hw_eq]; rfl

private def LBPrefix (k m : ℕ) (hm : m ≤ k) (𝔽 : Type*) [Field 𝔽] : Type _ :=
  {P : Matrix (Fin k) (Fin m) 𝔽 //
    (∀ (j : Fin m) (i : Fin k), i.val < j.val → P i j = 0) ∧
      ∀ j : Fin m, P (Fin.castLE hm j) j ≠ 0}

private noncomputable def lbPrefixFullEquiv {𝔽 : Type*} [Field 𝔽] (k : ℕ) :
    LowerBorel k 𝔽 ≃ LBPrefix k k le_rfl 𝔽 where
  toFun L := ⟨L.1.1, ⟨fun j i hij ↦ L.2 i j hij, fun j h0 ↦ by
    have hdet : IsUnit L.1.1.det := (Matrix.isUnit_iff_isUnit_det _).mp L.1.isUnit
    rw [Matrix.det_of_isLowerTriangular L.1.1 (fun i j hij ↦ L.2 i j hij)] at hdet
    exact hdet.ne_zero (Finset.prod_eq_zero (Finset.mem_univ j) h0)⟩⟩
  invFun P := ⟨Matrix.GeneralLinearGroup.mk'' P.1 (by
    rw [Matrix.det_of_isLowerTriangular P.1 (fun i j hij ↦ P.2.1 j i hij), isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ P.2.2 j), fun i j hij ↦ P.2.1 j i hij⟩
  left_inv L := Subtype.ext (Units.ext rfl)
  right_inv P := Subtype.ext rfl

private def lbColVec {𝔽 : Type*} [Field 𝔽] {k m : ℕ} (_hm1 : m + 1 ≤ k)
    (d : 𝔽ˣ) (u : Fin (k - (m + 1)) → 𝔽) : Fin k → 𝔽 :=
  fun i ↦
    if h1 : i.val < m then 0
    else if h2 : i.val = m then (d : 𝔽)
    else u ⟨i.val - (m + 1), by omega⟩

/-- Right-multiplying any fixed `W₀ ∈ GL(k, 𝔽)` by `L ∈ LowerBorel k 𝔽` produces sequential full
rank for at least a `β_k = seqFullRankProb q k` fraction of `LowerBorel k 𝔽`. -/
theorem natCard_lowerBorel_mul_right_hasSeqFullRank_ge {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] {k : ℕ}
    (W₀ : GeneralLinearGroup (Fin k) 𝔽) :
    seqFullRankProb (Fintype.card 𝔽) k * (Nat.card (LowerBorel k 𝔽) : ℝ) ≤
      (Nat.card {L : LowerBorel k 𝔽 // HasSeqFullRank (W₀.1 * L.1.1)} : ℝ) := by
  classical
  set q := Fintype.card 𝔽
  let GoodPref (m : ℕ) (hm : m ≤ k) :=
    {P : LBPrefix k m hm 𝔽 // ∀ (r : ℕ) (hr : r ≤ m),
      IsUnit ((W₀.1 * P.1).submatrix (Fin.castLE (hr.trans hm)) (Fin.castLE hr)).det}
  suffices hind : ∀ (m : ℕ) (hm : m ≤ k),
      seqFullRankProb q m * (Nat.card (LBPrefix k m hm 𝔽) : ℝ) ≤
        (Nat.card (GoodPref m hm) : ℝ) by
    have hk := hind k le_rfl
    have hcard₁ : Nat.card (LowerBorel k 𝔽) = Nat.card (LBPrefix k k le_rfl 𝔽) :=
      Nat.card_congr (lbPrefixFullEquiv k)
    have hcard₂ : Nat.card {L : LowerBorel k 𝔽 // HasSeqFullRank (W₀.1 * L.1.1)} =
        Nat.card (GoodPref k le_rfl) :=
      Nat.card_congr <| (lbPrefixFullEquiv k).subtypeEquiv fun L ↦ by
        rw [hasSeqFullRank_iff_forall_le]; rfl
    rwa [hcard₁, hcard₂]
  intro m hm
  induction m with
  | zero =>
    have _ : Subsingleton (LBPrefix k 0 hm 𝔽) :=
      ⟨fun a b ↦ Subtype.ext (Matrix.ext fun _ j ↦ j.elim0)⟩
    have hp0 : Nonempty (LBPrefix k 0 hm 𝔽) :=
      ⟨⟨0, ⟨fun j ↦ j.elim0, fun j ↦ j.elim0⟩⟩⟩
    have _ : Subsingleton (GoodPref 0 hm) :=
      ⟨fun a b ↦ Subtype.ext (Subsingleton.elim a.1 b.1)⟩
    have _ : Nonempty (GoodPref 0 hm) := ⟨⟨Classical.arbitrary _, fun r hr ↦ by
      obtain rfl : r = 0 := Nat.eq_zero_of_le_zero hr; simp⟩⟩
    rw [seqFullRankProb_zero, Nat.card_unique, Nat.card_unique]; simp
  | succ m ih =>
    have hm_le : m ≤ k := Nat.le_of_succ_le hm
    let _ : Finite (LBPrefix k m hm_le 𝔽) := Finite.of_injective Subtype.val Subtype.val_injective
    let _ : Fintype (LBPrefix k m hm_le 𝔽) := Fintype.ofFinite _
    let _ : Finite (LBPrefix k (m + 1) hm 𝔽) :=
      Finite.of_injective Subtype.val Subtype.val_injective
    let _ : Finite (GoodPref m hm_le) := Finite.of_injective Subtype.val Subtype.val_injective
    let _ : Fintype (GoodPref m hm_le) := Fintype.ofFinite _
    let _ : Finite (GoodPref (m + 1) hm) := Finite.of_injective Subtype.val Subtype.val_injective
    let ColChoice := 𝔽ˣ × (Fin (k - (m + 1)) → 𝔽)
    let extP (P₀ : LBPrefix k m hm_le 𝔽) (c : ColChoice) : LBPrefix k (m + 1) hm 𝔽 :=
      ⟨Matrix.of fun i j ↦ Fin.snoc (α := fun _ ↦ Fin k → 𝔽) P₀.1.col (lbColVec hm c.1 c.2) j i,
        ⟨fun j i hij ↦ by
          revert hij
          refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j <;> intro hij
          · simp only [Matrix.of_apply, Fin.snoc_last]
            have hi_lt : i.val < m := by simpa using hij
            dsimp [lbColVec]; exact dite_eq_left_iff.mpr fun h ↦ (h hi_lt).elim
          · simp only [Matrix.of_apply, Fin.snoc_castSucc]
            exact P₀.2.1 j₀ i (by simpa using hij),
        fun j ↦ by
          simp only [Matrix.of_apply]
          refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
          · simp only [Fin.snoc_last]
            have hcast : Fin.castLE hm (Fin.last m) = ⟨m, hm⟩ := rfl
            rw [hcast]; dsimp [lbColVec]; simp [c.1.ne_zero]
          · simp only [Fin.snoc_castSucc]; exact P₀.2.2 j₀⟩⟩
    let projLB : LBPrefix k (m + 1) hm 𝔽 → LBPrefix k m hm_le 𝔽 := fun P ↦
      ⟨P.1.submatrix id Fin.castSucc,
        ⟨fun j i hij ↦ P.2.1 j.castSucc i hij, fun j ↦ P.2.2 j.castSucc⟩⟩
    set C_m : ℕ := (q - 1) * q ^ (k - (m + 1))
    have hLB_card : Nat.card (LBPrefix k (m + 1) hm 𝔽) =
        Nat.card (LBPrefix k m hm_le 𝔽) * C_m := by
      rw [natCard_sigmaFiber projLB]
      have hfib : ∀ P₀ : LBPrefix k m hm_le 𝔽,
          Nat.card {P // projLB P = P₀} = C_m := fun P₀ ↦ by
        let eqv : {P // projLB P = P₀} ≃ ColChoice :=
          { toFun := fun ⟨P, _⟩ ↦
              (Units.mk0 (P.1 ⟨m, hm⟩ (Fin.last m)) (P.2.2 (Fin.last m)),
                fun r ↦ P.1 ⟨m + 1 + r.val, by omega⟩ (Fin.last m))
            invFun := fun c ↦ ⟨extP P₀ c, Subtype.ext <| Matrix.ext fun i j ↦ by
              dsimp [projLB, extP]; simp⟩
            left_inv := fun ⟨P, hP⟩ ↦ Subtype.ext <| Subtype.ext <| Matrix.ext fun i j ↦ by
              have hP' : P.1.submatrix id Fin.castSucc = P₀.1 := congr_arg Subtype.val hP
              change Fin.snoc (α := fun _ ↦ Fin k → 𝔽) P₀.1.col _ j i = P.1 i j
              refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
              · simp only [Fin.snoc_last]; dsimp [lbColVec]
                split_ifs with h1 h2
                · exact (P.2.1 (Fin.last m) i h1).symm
                · have hi : i = ⟨m, hm⟩ := Fin.ext h2
                  subst hi; rfl
                · have hidx : (⟨m + 1 + (i.val - (m + 1)), by omega⟩ : Fin k) = i :=
                    Fin.ext (by dsimp; omega)
                  exact congr_fun (congr_arg P.1 hidx) (Fin.last m)
              · simp only [Fin.snoc_castSucc, ← hP']; rfl
            right_inv := fun ⟨d, u⟩ ↦ Prod.ext
              (Units.ext (by
                dsimp only [extP]; simp only [Units.val_mk0, Matrix.of_apply, Fin.snoc_last]
                dsimp [lbColVec]; split_ifs with h1 h2
                · exact (Nat.lt_irrefl m h1).elim
                · rfl
                · exact (h2 rfl).elim))
              (funext fun r ↦ by
                dsimp only [extP]; simp only [Matrix.of_apply, Fin.snoc_last]
                dsimp [lbColVec]; split_ifs with h1 h2
                · omega
                · omega
                · exact congr_arg u (Fin.ext (by dsimp; omega))) }
        rw [Nat.card_congr eqv, Nat.card_prod, Nat.card_units, Nat.card_eq_fintype_card,
          Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]
      simp only [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
        ← Nat.card_eq_fintype_card]
    let projGood : GoodPref (m + 1) hm → GoodPref m hm_le := fun P ↦
      ⟨projLB P.1, fun r hr ↦ by
        have hsub : ((W₀.1 * (projLB P.1).1).submatrix (Fin.castLE (hr.trans hm_le))
            (Fin.castLE hr)) =
            ((W₀.1 * P.1.1).submatrix (Fin.castLE ((Nat.le_succ_of_le hr).trans hm))
              (Fin.castLE (Nat.le_succ_of_le hr))) := by
          ext i t; simp [projLB, Matrix.mul_apply]
        rw [hsub]; exact P.2 r (Nat.le_succ_of_le hr)⟩
    have hGood_fib : ∀ P₀ : GoodPref m hm_le,
        (1 - 1 / (q : ℝ)) * (C_m : ℝ) ≤ (Nat.card {P // projGood P = P₀} : ℝ) := by
      intro P₀
      let T : (Fin k → 𝔽) →ₗ[𝔽] (Fin (m + 1) → 𝔽) :=
        { toFun := fun v i ↦ (W₀.1.mulVec v) (Fin.castLE hm i)
          map_add' := fun x y ↦ by ext i; simp [Matrix.mulVec_add]
          map_smul' := fun a x ↦ by ext i; simp [Matrix.mulVec_smul] }
      let c₀ : Fin m → (Fin (m + 1) → 𝔽) := fun t ↦ T (P₀.1.1.col t)
      have hc₀_li : LinearIndependent 𝔽 c₀ := by
        have hdet_m : IsUnit ((W₀.1 * P₀.1.1).submatrix (Fin.castLE hm_le) id).det := P₀.2 m le_rfl
        have hli_m := linearIndependent_col_iff_isUnit_det.mpr hdet_m
        let res : (Fin (m + 1) → 𝔽) →ₗ[𝔽] (Fin m → 𝔽) :=
          { toFun := fun v i ↦ v i.castSucc, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
        have hcomp : res ∘ c₀ = ((W₀.1 * P₀.1.1).submatrix (Fin.castLE hm_le) id).col := by
          ext t i; simp [res, c₀, T, Matrix.mulVec, dotProduct, Matrix.mul_apply]
        exact LinearIndependent.of_comp res (hcomp.symm ▸ hli_m)
      let S_m := Submodule.span 𝔽 (Set.range c₀)
      have hfin_Sm : Module.finrank 𝔽 S_m = m := by
        rw [finrank_span_eq_card hc₀_li, Fintype.card_fin]
      have hid_m1 : Fin.castLE (le_rfl : m + 1 ≤ m + 1) = id := by ext x; rfl
      let eqvGoodFib : {P // projGood P = P₀} ≃
          {c : ColChoice // T (lbColVec hm c.1 c.2) ∉ S_m} :=
        { toFun := fun ⟨P, hP⟩ ↦
            let d := Units.mk0 (P.1.1 ⟨m, hm⟩ (Fin.last m)) (P.1.2.2 (Fin.last m))
            let u : Fin (k - (m + 1)) → 𝔽 := fun r ↦ P.1.1 ⟨m + 1 + r.val, by omega⟩ (Fin.last m)
            ⟨(d, u), by
              have hP' : (projLB P.1).1 = P₀.1.1 := congr_arg (fun z ↦ z.1.1) hP
              have hcol_last : P.1.1.col (Fin.last m) = lbColVec hm d u := by
                ext i; dsimp [lbColVec]
                split_ifs with h1 h2
                · exact P.1.2.1 (Fin.last m) i h1
                · have hi : i = ⟨m, hm⟩ := Fin.ext h2; subst hi; rfl
                · have hidx : (⟨m + 1 + (i.val - (m + 1)), by omega⟩ : Fin k) = i :=
                    Fin.ext (by dsimp; omega)
                  exact (congr_fun (congr_arg P.1.1 hidx) (Fin.last m)).symm
              have hcols : ((W₀.1 * P.1.1).submatrix (Fin.castLE hm) id).col =
                  Fin.snoc c₀ (T (lbColVec hm d u)) := by
                ext j i; refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
                · rw [Fin.snoc_last]
                  have hl : ∀ a, P.1.1 a (Fin.last m) = lbColVec hm d u a :=
                    congr_fun hcol_last
                  simp [T, Matrix.mulVec, dotProduct, Matrix.mul_apply, hl]
                · rw [Fin.snoc_castSucc]
                  have hj₀ : ∀ x, P.1.1 x j₀.castSucc = P₀.1.1 x j₀ := fun x ↦
                    congr_fun (congr_fun hP' x) j₀
                  simp [c₀, T, Matrix.mulVec, dotProduct, Matrix.mul_apply, hj₀]
              have hli := linearIndependent_col_iff_isUnit_det.mpr (P.2 (m + 1) le_rfl)
              rw [hid_m1, hcols] at hli
              exact (linearIndependent_finSnoc.mp hli).2⟩
          invFun := fun ⟨c, hc⟩ ↦
            ⟨⟨extP P₀.1 c, fun r hr ↦ by
              rcases Nat.eq_or_lt_of_le hr with rfl | hlt
              · have hcols : ((W₀.1 * (extP P₀.1 c).1).submatrix (Fin.castLE hm) id).col =
                    Fin.snoc c₀ (T (lbColVec hm c.1 c.2)) := by
                  ext j i; refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
                  · simp [extP, T, Matrix.mulVec, dotProduct, Matrix.mul_apply]
                  · simp [extP, c₀, T, Matrix.mulVec, dotProduct, Matrix.mul_apply]
                rw [hid_m1, ← linearIndependent_col_iff_isUnit_det, hcols]
                exact linearIndependent_finSnoc.mpr ⟨hc₀_li, hc⟩
              · have hr_le : r ≤ m := Nat.lt_succ_iff.mp hlt
                have hsub : ((W₀.1 * (extP P₀.1 c).1).submatrix (Fin.castLE (hr.trans hm))
                    (Fin.castLE hr)) =
                    ((W₀.1 * P₀.1.1).submatrix (Fin.castLE (hr_le.trans hm_le))
                      (Fin.castLE hr_le)) := by
                  ext i t; simp only [Matrix.submatrix_apply, Matrix.mul_apply]
                  refine Finset.sum_congr rfl fun u _ ↦ congr_arg (W₀.1 _ u * ·) ?_
                  change Fin.snoc (α := fun _ ↦ Fin k → 𝔽) P₀.1.1.col _ (Fin.castLE hr t) u = _
                  have hc_eq : Fin.castLE hr t = (Fin.castLE hr_le t).castSucc := rfl
                  rw [hc_eq, Fin.snoc_castSucc]; rfl
                rw [hsub]; exact P₀.2 r hr_le⟩,
              Subtype.ext <| Subtype.ext <| Matrix.ext fun i j ↦ by
                dsimp [projGood, projLB, extP]; simp⟩
          left_inv := fun ⟨P, hP⟩ ↦ Subtype.ext <| Subtype.ext <| Subtype.ext <|
            Matrix.ext fun i j ↦ by
              have hP' : (projLB P.1).1 = P₀.1.1 := congr_arg (fun z ↦ z.1.1) hP
              change Fin.snoc (α := fun _ ↦ Fin k → 𝔽) P₀.1.1.col _ j i = P.1.1 i j
              refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
              · simp only [Fin.snoc_last]; dsimp [lbColVec]
                split_ifs with h1 h2
                · exact (P.1.2.1 (Fin.last m) i h1).symm
                · have hi : i = ⟨m, hm⟩ := Fin.ext h2; subst hi; rfl
                · have hidx : (⟨m + 1 + (i.val - (m + 1)), by omega⟩ : Fin k) = i :=
                    Fin.ext (by dsimp; omega)
                  exact congr_fun (congr_arg P.1.1 hidx) (Fin.last m)
              · simp only [Fin.snoc_castSucc, ← hP']; rfl
          right_inv := fun ⟨⟨d, u⟩, _⟩ ↦ Subtype.ext <| Prod.ext
            (Units.ext (by
              dsimp only [extP]; simp only [Units.val_mk0, Matrix.of_apply, Fin.snoc_last]
              dsimp [lbColVec]; split_ifs with h1 h2
              · exact (Nat.lt_irrefl m h1).elim
              · rfl
              · exact (h2 rfl).elim))
            (funext fun r ↦ by
              dsimp only [extP]; simp only [Matrix.of_apply, Fin.snoc_last]
              dsimp [lbColVec]; split_ifs with h1 h2
              · omega
              · omega
              · exact congr_arg u (Fin.ext (by dsimp; omega))) }
      rw [Nat.card_congr eqvGoodFib]
      let Q := (Fin (m + 1) → 𝔽) ⧸ S_m
      let barT : (Fin k → 𝔽) →ₗ[𝔽] Q := S_m.mkQ.comp T
      have hQ_fin : Module.finrank 𝔽 Q = 1 := by
        have hqadd := S_m.finrank_quotient_add_finrank
        rw [hfin_Sm, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hqadd
        change Module.finrank 𝔽 Q + m = m + 1 at hqadd; omega
      have hex_Em : ∃ x : Fin k → 𝔽, (∀ i : Fin k, i.val < m → x i = 0) ∧ barT x ≠ 0 := by
        by_contra hall; push Not at hall
        let P_full : Matrix (Fin k) (Fin k) 𝔽 := Matrix.of fun i j ↦
          if hj : j.val < m then P₀.1.1 i ⟨j.val, hj⟩ else if i = j then 1 else 0
        have hPf_tri : ∀ i j : Fin k, i < j → P_full i j = 0 := fun i j hij ↦ by
          dsimp [P_full]; split_ifs with hj heq
          · exact P₀.1.2.1 ⟨j.val, hj⟩ i hij
          · subst heq; exact (lt_irrefl i hij).elim
          · rfl
        have hPf_unit : IsUnit P_full.det := by
          rw [Matrix.det_of_isLowerTriangular P_full hPf_tri, isUnit_iff_ne_zero]
          refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
          dsimp [P_full]; split_ifs with hj hjj
          · exact P₀.1.2.2 ⟨j.val, hj⟩
          · exact one_ne_zero
          · exact (hjj rfl).elim
        have hPf_surj : Surjective P_full.mulVecLin := by
          refine LinearMap.surjective_of_injective fun x y hxy ↦ ?_
          have := congr_arg P_full⁻¹.mulVec hxy
          simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hPf_unit] using this
        have hT_surj : Surjective T := fun y ↦ by
          let y' : Fin k → 𝔽 := fun i ↦ if hi : i.val < m + 1 then y ⟨i.val, hi⟩ else 0
          refine ⟨(W₀⁻¹ : GeneralLinearGroup (Fin k) 𝔽).1.mulVec y', ?_⟩
          ext i; change (W₀.1.mulVec ((W₀⁻¹ : GeneralLinearGroup (Fin k) 𝔽).1.mulVec y'))
            (Fin.castLE hm i) = y i
          rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
          dsimp [y']; simp [i.isLt]
        have hcol_in : ∀ j : Fin k, T (P_full.col j) ∈ S_m := fun j ↦ by
          by_cases hj : j.val < m
          · have hcj : P_full.col j = P₀.1.1.col ⟨j.val, hj⟩ := by ext i; simp [P_full, hj]
            rw [hcj]; exact Submodule.subset_span ⟨⟨j.val, hj⟩, rfl⟩
          · have h0 : ∀ i : Fin k, i.val < m → P_full.col j i = 0 := fun i hi ↦ by
              have hne : i ≠ j := fun h ↦ by subst h; exact hj hi
              simp [P_full, hj, hne]
            exact (Submodule.Quotient.mk_eq_zero S_m).mp (hall (P_full.col j) h0)
        have hall_Sm : ∀ y : Fin (m + 1) → 𝔽, y ∈ S_m := fun y ↦ by
          obtain ⟨x, rfl⟩ := hT_surj y
          obtain ⟨w, rfl⟩ := hPf_surj x
          have hsum : P_full.mulVecLin w = ∑ j, w j • P_full.col j := by
            ext i; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
          rw [hsum, map_sum]
          exact Submodule.sum_mem S_m fun j _ ↦ by rw [map_smul]; exact S_m.smul_mem _ (hcol_in j)
        have htop : S_m = ⊤ := eq_top_iff.mpr fun y _ ↦ hall_Sm y
        rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hfin_Sm
        omega
      let tailLM : (Fin (k - (m + 1)) → 𝔽) →ₗ[𝔽] (Fin k → 𝔽) :=
        { toFun := fun u i ↦ if hi : m + 1 ≤ i.val then u ⟨i.val - (m + 1), by omega⟩ else 0
          map_add' := fun u v ↦ by ext i; dsimp; split_ifs <;> simp
          map_smul' := fun a u ↦ by ext i; dsimp; split_ifs <;> simp }
      let em : Fin k → 𝔽 := Pi.single ⟨m, hm⟩ 1
      have hcol_split : ∀ (d : 𝔽ˣ) (u : Fin (k - (m + 1)) → 𝔽),
          lbColVec hm d u = (d : 𝔽) • em + tailLM u := fun d u ↦ by
        ext i; change lbColVec hm d u i = (d : 𝔽) * em i + tailLM u i
        dsimp [lbColVec, em, tailLM]
        by_cases hi1 : i.val < m
        · have hne : i ≠ ⟨m, hm⟩ := fun h ↦ by subst h; exact Nat.lt_irrefl m hi1
          have hn : ¬ (m + 1 ≤ i.val) := by omega
          simp [hi1, hn, Pi.single_eq_of_ne hne]
        · by_cases hi2 : i.val = m
          · have heq : i = ⟨m, hm⟩ := Fin.ext hi2; subst heq
            have hn1 : ¬ ((⟨m, hm⟩ : Fin k).val < m) := Nat.lt_irrefl m
            have hn2 : ¬ (m + 1 ≤ (⟨m, hm⟩ : Fin k).val) := Nat.not_succ_le_self m
            simp [hn2]
          · have hne : i ≠ ⟨m, hm⟩ := fun h ↦ hi2 (congr_arg Fin.val h)
            have hge : m + 1 ≤ i.val := by omega
            simp [hi1, hi2, hge, Pi.single_eq_of_ne hne]
      let ψ : (Fin (k - (m + 1)) → 𝔽) →ₗ[𝔽] Q := barT.comp tailLM
      have hcond_iff : ∀ c : ColChoice,
          T (lbColVec hm c.1 c.2) ∉ S_m ↔ (c.1 : 𝔽) • barT em + ψ c.2 ≠ 0 := fun c ↦ by
        rw [← Submodule.Quotient.mk_eq_zero S_m]; change barT (lbColVec hm c.1 c.2) ≠ 0 ↔ _
        rw [hcol_split, map_add, map_smul]; rfl
      rw [Nat.card_congr (Equiv.subtypeEquivRight hcond_iff)]
      by_cases hψ : ψ = 0
      · have hbar_em : barT em ≠ 0 := by
          obtain ⟨x, hx0, hbx⟩ := hex_Em
          have hdecomp : x = x ⟨m, hm⟩ • em +
              tailLM (fun r ↦ x ⟨m + 1 + r.val, by omega⟩) := by
            ext i; change x i = x ⟨m, hm⟩ * em i + _
            dsimp [em, tailLM]
            by_cases hi1 : i.val < m
            · have hne : i ≠ ⟨m, hm⟩ := fun h ↦ by subst h; exact Nat.lt_irrefl m hi1
              have hn : ¬ (m + 1 ≤ i.val) := by omega
              simp [hx0 i hi1, Pi.single_eq_of_ne hne, hn]
            · by_cases hi2 : i.val = m
              · have heq : i = ⟨m, hm⟩ := Fin.ext hi2; subst heq
                have hn : ¬ (m + 1 ≤ (⟨m, hm⟩ : Fin k).val) := Nat.not_succ_le_self m
                simp [hn]
              · have hne : i ≠ ⟨m, hm⟩ := fun h ↦ hi2 (congr_arg Fin.val h)
                have hge : m + 1 ≤ i.val := by omega
                simp only [Pi.single_eq_of_ne hne, mul_zero, zero_add, hge, ↓reduceDIte]
                exact congr_arg x (Fin.ext (by dsimp; omega))
          intro hem0
          apply hbx
          rw [hdecomp, map_add, map_smul, hem0, smul_zero, zero_add]
          exact LinearMap.congr_fun hψ _
        have hall_c : ∀ c : ColChoice, (c.1 : 𝔽) • barT em + ψ c.2 ≠ 0 := fun c ↦ by
          rw [hψ, LinearMap.zero_apply, add_zero]
          exact smul_ne_zero c.1.ne_zero hbar_em
        let eqvAll : {c : ColChoice // (c.1 : 𝔽) • barT em + ψ c.2 ≠ 0} ≃ ColChoice :=
          { toFun := Subtype.val, invFun := fun c ↦ ⟨c, hall_c c⟩,
            left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
        rw [Nat.card_congr eqvAll, Nat.card_prod, Nat.card_units, Nat.card_eq_fintype_card,
          Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]
        have hle1 : 1 - 1 / (q : ℝ) ≤ 1 := by
          have : (0 : ℝ) ≤ 1 / (q : ℝ) := by positivity
          linarith
        exact (mul_le_of_le_one_left (Nat.cast_nonneg _) hle1)
      · obtain ⟨u₁, hu₁⟩ : ∃ u₁, ψ u₁ ≠ 0 := by
          by_contra h0; push Not at h0; exact hψ (LinearMap.ext h0)
        let d_len := k - (m + 1)
        have hd_pos : 1 ≤ d_len := by
          by_contra hd0; have hz : k - (m + 1) = 0 := by omega
          have hu0 : u₁ = 0 := funext fun r ↦ (Nat.not_lt_zero r.val (hz ▸ r.isLt)).elim
          rw [hu0, map_zero] at hu₁; exact hu₁ rfl
        have hψ_surj : Surjective ψ := by
          rw [← LinearMap.range_eq_top]
          apply Submodule.eq_top_of_finrank_eq
          have hle_top : Module.finrank 𝔽 (LinearMap.range ψ) ≤ Module.finrank 𝔽 Q :=
            Submodule.finrank_le (LinearMap.range ψ)
          have h1 : Module.finrank 𝔽 (Submodule.span 𝔽 {ψ u₁}) = 1 := finrank_span_singleton hu₁
          have hm_le_r : Module.finrank 𝔽 (Submodule.span 𝔽 {ψ u₁}) ≤
              Module.finrank 𝔽 (LinearMap.range ψ) :=
            Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem _ _).mpr ⟨u₁, rfl⟩)
          omega
        have hker_dim : Module.finrank 𝔽 ↥(LinearMap.ker ψ) = d_len - 1 := by
          have hrn := LinearMap.finrank_range_add_finrank_ker ψ
          rw [LinearMap.range_eq_top.mpr hψ_surj, finrank_top, hQ_fin,
            Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
          omega
        let _ : Finite {c : ColChoice // (c.1 : 𝔽) • barT em + ψ c.2 ≠ 0} :=
          Finite.of_injective Subtype.val Subtype.val_injective
        let projD : {c : ColChoice // (c.1 : 𝔽) • barT em + ψ c.2 ≠ 0} → 𝔽ˣ := fun c ↦ c.1.1
        have hfibD : ∀ d : 𝔽ˣ, Nat.card {z // projD z = d} = q ^ d_len - q ^ (d_len - 1) :=
          fun d ↦ by
            obtain ⟨u₀, hu₀⟩ := hψ_surj (-(d : 𝔽) • barT em)
            let BadU : Set (Fin d_len → 𝔽) := {u | (d : 𝔽) • barT em + ψ u = 0}
            let eqvBad : ↥BadU ≃ ↥(LinearMap.ker ψ) :=
              { toFun := fun u ↦ ⟨u.1 - u₀, LinearMap.mem_ker.mpr (by
                  have hu2 : (d : 𝔽) • barT em + ψ u.1 = 0 := u.2
                  rw [map_sub, hu₀, neg_smul, sub_neg_eq_add, add_comm]; exact hu2)⟩
                invFun := fun w ↦ ⟨w.1 + u₀, by
                  change (d : 𝔽) • barT em + ψ (w.1 + u₀) = 0
                  rw [map_add, LinearMap.mem_ker.mp w.2, zero_add, hu₀, neg_smul, add_neg_cancel]⟩
                left_inv := fun u ↦ Subtype.ext (sub_add_cancel u.1 u₀)
                right_inv := fun w ↦ Subtype.ext (add_sub_cancel_right w.1 u₀) }
            let eqvCompl : {z // projD z = d} ≃ ↥(BadUᶜ) :=
              { toFun := fun ⟨⟨⟨d', u⟩, hc⟩, hd⟩ ↦ ⟨u, by
                  change (d : 𝔽) • barT em + ψ u ≠ 0
                  have hd' : d' = d := hd; subst hd'; exact hc⟩
                invFun := fun u ↦ ⟨⟨(d, u.1), u.2⟩, rfl⟩
                left_inv := fun ⟨⟨⟨d', u⟩, _⟩, hd⟩ ↦ Subtype.ext <| Subtype.ext <| by
                  have hd' : d' = d := hd; subst hd'; rfl
                right_inv := fun _ ↦ rfl }
            have _ : Fintype ↥BadU := Fintype.ofFinite _
            have hBad_card : Fintype.card ↥BadU = q ^ (d_len - 1) := by
              rw [← Nat.card_eq_fintype_card, Nat.card_congr eqvBad, Nat.card_eq_fintype_card,
                Module.card_eq_pow_finrank (K := 𝔽), hker_dim]
            rw [Nat.card_congr eqvCompl, Nat.card_eq_fintype_card, Fintype.card_compl_set,
              hBad_card, Fintype.card_fun, Fintype.card_fin]
        have htotD : Nat.card {c : ColChoice // (c.1 : 𝔽) • barT em + ψ c.2 ≠ 0} =
            (q - 1) * (q ^ d_len - q ^ (d_len - 1)) := by
          rw [natCard_sigmaFiber projD]
          have hsumD : (∑ d : 𝔽ˣ, Nat.card {z // projD z = d}) =
              Fintype.card 𝔽ˣ * (q ^ d_len - q ^ (d_len - 1)) := by
            simp only [hfibD, Finset.sum_const, Finset.card_univ, smul_eq_mul]
          rw [hsumD, ← Nat.card_eq_fintype_card, Nat.card_units, Nat.card_eq_fintype_card]
        rw [htotD]
        have hq_pos : 1 ≤ q := Fintype.card_pos
        have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hq_pos)
        have hpow_le : q ^ (d_len - 1) ≤ q ^ d_len :=
          Nat.pow_le_pow_right hq_pos (Nat.sub_le d_len 1)
        have hpow_split : (q : ℝ) ^ d_len = (q : ℝ) * (q : ℝ) ^ (d_len - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hd_pos, pow_succ']
        have heq_real : (1 - 1 / (q : ℝ)) * (C_m : ℝ) =
            (((q - 1) * (q ^ d_len - q ^ (d_len - 1)) : ℕ) : ℝ) := by
          change (1 - 1 / (q : ℝ)) * (((q - 1) * q ^ d_len : ℕ) : ℝ) = _
          push_cast [Nat.cast_sub hpow_le, Nat.cast_sub hq_pos]
          rw [hpow_split]; field_simp [hq_ne]
        exact heq_real.le
    rw [seqFullRankProb_succ, hLB_card, natCard_sigmaFiber projGood, Nat.cast_mul, Nat.cast_sum]
    calc seqFullRankProb q m * (1 - 1 / (q : ℝ)) *
          ((Nat.card (LBPrefix k m hm_le 𝔽) : ℝ) * (C_m : ℝ))
        = (seqFullRankProb q m * (Nat.card (LBPrefix k m hm_le 𝔽) : ℝ)) *
            ((1 - 1 / (q : ℝ)) * (C_m : ℝ)) := by ring
      _ ≤ (Nat.card (GoodPref m hm_le) : ℝ) * ((1 - 1 / (q : ℝ)) * (C_m : ℝ)) :=
          mul_le_mul_of_nonneg_right (ih hm_le) (by
            have : 0 ≤ 1 - 1 / (q : ℝ) := by
              rw [← seqFullRankProb_one]; exact seqFullRankProb_nonneg Fintype.card_pos 1
            positivity)
      _ = ∑ _P₀ : GoodPref m hm_le, (1 - 1 / (q : ℝ)) * (C_m : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
      _ ≤ ∑ P₀ : GoodPref m hm_le, (Nat.card {P // projGood P = P₀} : ℝ) :=
          Finset.sum_le_sum fun P₀ _ ↦ hGood_fib P₀

/-- Good block-multiplier predicate on `g ∈ GL(k, 𝔽)` for fixed nonsingular blocks `A, B`. -/
def IsGoodBlock {𝔽 : Type*} [Field 𝔽] {k : ℕ}
    (A B g : GeneralLinearGroup (Fin k) 𝔽) : Prop :=
  ∃ π σ : Equiv.Perm (Fin k),
    HasSeqFullRank ((A.1 * g.1).submatrix π σ) ∧
    HasSeqFullRank (((g⁻¹ : GeneralLinearGroup (Fin k) 𝔽).1 * B.1).submatrix σ π)

/-- Single-block serial-exchange lower bound: for any `A, B ∈ GL(k, 𝔽)`, at least a
`β_k = seqFullRankProb q k` fraction of `g ∈ GL(k, 𝔽)` satisfy `IsGoodBlock A B g`. -/
theorem card_good_block_ge_seqFullRankProb {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] {k : ℕ}
    (A B : GeneralLinearGroup (Fin k) 𝔽) :
    seqFullRankProb (Fintype.card 𝔽) k * (Nat.card (GeneralLinearGroup (Fin k) 𝔽) : ℝ) ≤
      (Nat.card {g : GeneralLinearGroup (Fin k) 𝔽 // IsGoodBlock A B g} : ℝ) := by
  classical
  let LB := LowerBorel k 𝔽
  let Q := GeneralLinearGroup (Fin k) 𝔽 ⧸ LB
  let projTot : GeneralLinearGroup (Fin k) 𝔽 → Q := fun g ↦ QuotientGroup.mk (s := LB) (B⁻¹ * g)
  let projGood : {g : GeneralLinearGroup (Fin k) 𝔽 // IsGoodBlock A B g} → Q :=
    fun g ↦ QuotientGroup.mk (s := LB) (B⁻¹ * g.1)
  have hfibTot : ∀ c : Q, Nat.card {g // projTot g = c} = Nat.card LB := fun c ↦ by
    let M₀ : GeneralLinearGroup (Fin k) 𝔽 := Quotient.out c
    have hout : QuotientGroup.mk (s := LB) M₀ = c := Quotient.out_eq c
    let eqv : LB ≃ {g // projTot g = c} :=
      { toFun := fun L ↦ ⟨B * (M₀ * L.1), by
          change QuotientGroup.mk (s := LB) (B⁻¹ * (B * (M₀ * L.1))) = c
          rw [inv_mul_cancel_left]
          have hm : QuotientGroup.mk (s := LB) (M₀ * L.1) = QuotientGroup.mk (s := LB) M₀ :=
            QuotientGroup.eq.mpr (by simp [L.2])
          exact hm.trans hout⟩
        invFun := fun ⟨g, hg⟩ ↦ ⟨M₀⁻¹ * (B⁻¹ * g), by
          have hg' : QuotientGroup.mk (s := LB) (B⁻¹ * g) = c := hg
          exact QuotientGroup.eq.mp (hout.trans hg'.symm)⟩
        left_inv := fun L ↦ Subtype.ext (by group)
        right_inv := fun ⟨g, _⟩ ↦ Subtype.ext (by group) }
    exact (Nat.card_congr eqv).symm
  have hfibGood : ∀ c : Q,
      seqFullRankProb (Fintype.card 𝔽) k * (Nat.card LB : ℝ) ≤
        (Nat.card {g // projGood g = c} : ℝ) := fun c ↦ by
    let M₀ : GeneralLinearGroup (Fin k) 𝔽 := Quotient.out c
    obtain ⟨π, hπ⟩ := exists_perm_col_hasSeqFullRank M₀⁻¹
    have hdetW₀ : IsUnit ((A * B * M₀).1.submatrix π id).det := by
      have hdetM : IsUnit (A * B * M₀).1.det :=
        (Matrix.isUnit_iff_isUnit_det (A * B * M₀).1).mp (A * B * M₀).isUnit
      have hsign : IsUnit ((Equiv.Perm.sign π : ℤ) : 𝔽) := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs <;> simp [hs]
      rw [Matrix.det_permute]; exact hsign.mul hdetM
    let W₀ : GeneralLinearGroup (Fin k) 𝔽 :=
      Matrix.GeneralLinearGroup.mk'' ((A * B * M₀).1.submatrix π id) hdetW₀
    let inj : {L : LB // HasSeqFullRank (W₀.1 * L.1.1)} → {g // projGood g = c} := fun ⟨L, hL⟩ ↦
      ⟨⟨B * (M₀ * L.1), ⟨π, Equiv.refl _, ?_, ?_⟩⟩, by
        change QuotientGroup.mk (s := LB) (B⁻¹ * (B * (M₀ * L.1))) = c
        rw [inv_mul_cancel_left]
        have hm : QuotientGroup.mk (s := LB) (M₀ * L.1) = QuotientGroup.mk (s := LB) M₀ :=
          QuotientGroup.eq.mpr (by simp [L.2])
        exact hm.trans (Quotient.out_eq c)⟩
    · refine (natCard_lowerBorel_mul_right_hasSeqFullRank_ge W₀).trans ?_
      exact_mod_cast Nat.card_le_card_of_injective inj fun ⟨L₁, _⟩ ⟨L₂, _⟩ h ↦ by
        have hval : B * (M₀ * L₁.1) = B * (M₀ * L₂.1) :=
          congr_arg (fun z ↦ z.1.1) h
        exact Subtype.ext (Subtype.ext (mul_left_cancel (mul_left_cancel hval)))
    · have hprod : A.1 * (B * (M₀ * L.1)).1 = (A * B * M₀).1 * L.1.1 := by
        simp only [Units.val_mul, Matrix.mul_assoc]
      have hmat₁ : (A.1 * (B * (M₀ * L.1)).1).submatrix π (Equiv.refl _) = W₀.1 * L.1.1 := by
        rw [hprod]; ext i j; simp [W₀, Matrix.mul_apply]
      rwa [hmat₁]
    · have hmat₂ : (((B * (M₀ * L.1))⁻¹ : GeneralLinearGroup (Fin k) 𝔽).1 * B.1).submatrix
          (Equiv.refl _) π = (L⁻¹ : LB).1.1 * (M₀⁻¹.1.submatrix id π) := by
        have hinv : (B * (M₀ * L.1))⁻¹ * B = L.1⁻¹ * M₀⁻¹ := by group
        change (((B * (M₀ * L.1))⁻¹ * B).1).submatrix id π = _
        rw [hinv]; ext i j; simp [Matrix.mul_apply]
      rw [hmat₂]
      exact hasSeqFullRank_mul_left_of_lowerTriangular (L⁻¹).2
        ((Matrix.isUnit_iff_isUnit_det (L⁻¹ : LB).1.1).mp (L⁻¹ : LB).1.isUnit) hπ
  rw [natCard_sigmaFiber projTot, natCard_sigmaFiber projGood]
  simp only [hfibTot]
  push_cast; rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun c _ ↦ hfibGood c

/-! ### Section 2: Block-Diagonal Subgroup Action and Lemma 3.9 -/

private def blockSplitEquiv (n k : ℕ) : (Fin k × Fin (n / k)) ⊕ Fin (n % k) ≃ Fin n :=
  ((((Equiv.prodComm (Fin k) (Fin (n / k))).trans finProdFinEquiv).sumCongr (Equiv.refl _)).trans
    finSumFinEquiv).trans (finCongr (by rw [mul_comm, Nat.div_add_mod]))

private lemma blockSplitEquiv_inl {n k : ℕ} (r : Fin (n / k)) (t : Fin k) :
    blockSplitEquiv n k (Sum.inl (t, r)) = blockIndex r t := by
  ext; simp [blockSplitEquiv, finProdFinEquiv, mul_comm, add_comm]

private def blockDiagMonoidHom {𝔽 : Type*} [Field 𝔽] (n k : ℕ) :
    (Fin (n / k) → Matrix (Fin k) (Fin k) 𝔽) →* Matrix (Fin n) (Fin n) 𝔽 where
  toFun D := Matrix.reindex (blockSplitEquiv n k) (blockSplitEquiv n k)
    (Matrix.fromBlocks (Matrix.blockDiagonal D) 0 0 1)
  map_one' := by simp [Matrix.blockDiagonal_one, Matrix.fromBlocks_one]
  map_mul' D₁ D₂ := by
    simp only [Matrix.reindex_apply]
    rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
    simp [Matrix.mul_zero, Matrix.zero_mul, ← Matrix.blockDiagonal_mul, Pi.mul_def]

/-- Block-diagonal group homomorphism embedding `(Fin (n / k) → GL(k, 𝔽))` into `GL(n, 𝔽)`
along the `n / k` disjoint `k`-blocks, acting as the identity on the remaining `n % k`
coordinates. -/
def blockDiagGL {𝔽 : Type*} [Field 𝔽] (n k : ℕ) :
    (Fin (n / k) → GeneralLinearGroup (Fin k) 𝔽) →* GeneralLinearGroup (Fin n) 𝔽 where
  toFun D :=
    { val := blockDiagMonoidHom n k (fun r ↦ (D r).1)
      inv := blockDiagMonoidHom n k (fun r ↦ ((D r)⁻¹ : GeneralLinearGroup (Fin k) 𝔽).1)
      val_inv := by
        rw [← map_mul, ← (blockDiagMonoidHom n k).map_one]
        exact congr_arg (blockDiagMonoidHom n k) (funext fun r ↦ Units.mul_inv (D r))
      inv_val := by
        rw [← map_mul, ← (blockDiagMonoidHom n k).map_one]
        exact congr_arg (blockDiagMonoidHom n k) (funext fun r ↦ Units.inv_mul (D r)) }
  map_one' := Units.ext (blockDiagMonoidHom n k).map_one
  map_mul' D₁ D₂ := Units.ext ((blockDiagMonoidHom n k).map_mul _ _)

private lemma blockDiagGL_apply {𝔽 : Type*} [Field 𝔽] {n k : ℕ}
    (D : Fin (n / k) → GeneralLinearGroup (Fin k) 𝔽)
    (x y : (Fin k × Fin (n / k)) ⊕ Fin (n % k)) :
    (blockDiagGL n k D).1 (blockSplitEquiv n k x) (blockSplitEquiv n k y) =
      Matrix.fromBlocks (Matrix.blockDiagonal fun r ↦ (D r).1) 0 0 1 x y := by
  change (Matrix.fromBlocks (Matrix.blockDiagonal fun r ↦ (D r).1) 0 0 1)
    ((blockSplitEquiv n k).symm (blockSplitEquiv n k x))
    ((blockSplitEquiv n k).symm (blockSplitEquiv n k y)) = _
  simp

/-- `blockDiagGL n k` is injective. -/
theorem blockDiagGL_injective {𝔽 : Type*} [Field 𝔽] (n k : ℕ) :
    Injective (blockDiagGL (𝔽 := 𝔽) n k) := by
  intro D₁ D₂ h
  have hmat : (blockDiagGL n k D₁).1 = (blockDiagGL n k D₂).1 := congr_arg Units.val h
  refine funext fun r ↦ Units.ext <| Matrix.ext fun t₁ t₂ ↦ ?_
  have hm := congr_fun (congr_fun hmat
    (blockSplitEquiv n k (Sum.inl (t₁, r)))) (blockSplitEquiv n k (Sum.inl (t₂, r)))
  rw [blockDiagGL_apply, blockDiagGL_apply] at hm
  simpa [Matrix.blockDiagonal_apply] using hm

private lemma submatrix_mul_blockDiagGL {𝔽 : Type*} [Field 𝔽] {n k m : ℕ}
    (M : Matrix (Fin n) (Fin n) 𝔽) (D : Fin (n / k) → GeneralLinearGroup (Fin k) 𝔽)
    (f : Fin m → Fin n) (r : Fin (n / k)) :
    (M * (blockDiagGL n k D).1).submatrix f (blockIndex r) =
      M.submatrix f (blockIndex r) * (D r).1 := by
  ext i t
  simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  rw [← (blockSplitEquiv n k).sum_comp, Fintype.sum_sum_type]
  have hr : ∑ x : Fin (n % k), M (f i) (blockSplitEquiv n k (Sum.inr x)) *
      (blockDiagGL n k D).1 (blockSplitEquiv n k (Sum.inr x)) (blockIndex r t) = 0 := by
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    rw [← blockSplitEquiv_inl r t, blockDiagGL_apply]
    simp
  rw [hr, add_zero, Fintype.sum_prod_type_right, Finset.sum_eq_single r]
  · refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← blockSplitEquiv_inl r t, blockDiagGL_apply, blockSplitEquiv_inl]
    simp [Matrix.blockDiagonal_apply]
  · intro s _ hsr
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    rw [← blockSplitEquiv_inl r t, blockDiagGL_apply]
    simp [Matrix.blockDiagonal_apply, hsr]
  · intro hr_mem; exact (hr_mem (Finset.mem_univ r)).elim

private lemma submatrix_blockDiagGL_mul {𝔽 : Type*} [Field 𝔽] {n k m : ℕ}
    (D : Fin (n / k) → GeneralLinearGroup (Fin k) 𝔽) (M : Matrix (Fin n) (Fin n) 𝔽)
    (r : Fin (n / k)) (f : Fin m → Fin n) :
    ((blockDiagGL n k D).1 * M).submatrix (blockIndex r) f =
      (D r).1 * M.submatrix (blockIndex r) f := by
  ext t j
  simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  rw [← (blockSplitEquiv n k).sum_comp, Fintype.sum_sum_type]
  have hr : ∑ x : Fin (n % k),
      (blockDiagGL n k D).1 (blockIndex r t) (blockSplitEquiv n k (Sum.inr x)) *
        M (blockSplitEquiv n k (Sum.inr x)) (f j) = 0 := by
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    rw [← blockSplitEquiv_inl r t, blockDiagGL_apply]
    simp
  rw [hr, add_zero, Fintype.sum_prod_type_right, Finset.sum_eq_single r]
  · refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← blockSplitEquiv_inl r t, blockDiagGL_apply, blockSplitEquiv_inl]
    simp [Matrix.blockDiagonal_apply]
  · intro s _ hsr
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    rw [← blockSplitEquiv_inl r t, blockDiagGL_apply]
    simp [Matrix.blockDiagonal_apply, hsr.symm]
  · intro hr_mem; exact (hr_mem (Finset.mem_univ r)).elim

/-- Right-multiplying `V` by `blockDiagGL n k D` leaves `indZ hk r (U, V)` invariant for all `r`. -/
@[simp] theorem indZ_mul_blockDiagGL {𝔽 : Type*} [Field 𝔽] {n k : ℕ} (hk : k ≤ n)
    (r : Fin (n / k)) (U V : GeneralLinearGroup (Fin n) 𝔽)
    (D : Fin (n / k) → GeneralLinearGroup (Fin k) 𝔽) :
    indZ hk r (U, V * blockDiagGL n k D) = indZ hk r (U, V) := by
  have hiff : indZ hk r (U, V * blockDiagGL n k D) = 1 ↔ indZ hk r (U, V) = 1 := by
    rw [isSymmExchangeableSet_iff_isUnit_submatrix, isSymmExchangeableSet_iff_isUnit_submatrix]
    have h1 : ((V * blockDiagGL n k D)⁻¹ * U).1.submatrix (blockIndex r) (Fin.castLE hk) =
        ((D⁻¹ r).1) * ((V⁻¹ * U).1.submatrix (blockIndex r) (Fin.castLE hk)) := by
      have hinv : (V * blockDiagGL n k D)⁻¹ * U = blockDiagGL n k D⁻¹ * (V⁻¹ * U) := by
        rw [mul_inv_rev, ← map_inv, mul_assoc]
      rw [hinv]; exact submatrix_blockDiagGL_mul D⁻¹ (V⁻¹ * U).1 r (Fin.castLE hk)
    have h2 : (U⁻¹ * (V * blockDiagGL n k D)).1.submatrix (Fin.castLE hk) (blockIndex r) =
        ((U⁻¹ * V).1.submatrix (Fin.castLE hk) (blockIndex r)) * (D r).1 := by
      rw [← mul_assoc]; exact submatrix_mul_blockDiagGL (U⁻¹ * V).1 D (Fin.castLE hk) r
    rw [h1, h2, Matrix.det_mul, Matrix.det_mul,
      ((Matrix.isUnit_iff_isUnit_det (D⁻¹ r).1).mp (D⁻¹ r).isUnit).mul_left_iff,
      ((Matrix.isUnit_iff_isUnit_det (D r).1).mp (D r).isUnit).mul_right_iff]
  by_cases h : indZ hk r (U, V) = 1
  · rw [h, hiff.mpr h]
  · have h0 : indZ hk r (U, V) = 0 := by have := indZ_le_one hk r (U, V); omega
    have h0' : indZ hk r (U, V * blockDiagGL n k D) = 0 := by
      have := indZ_le_one hk r (U, V * blockDiagGL n k D)
      have hn : indZ hk r (U, V * blockDiagGL n k D) ≠ 1 := fun h1 ↦ h (hiff.mp h1)
      omega
    rw [h0, h0']

private noncomputable def embedBlockGL {𝔽 : Type*} [Field 𝔽] {n k : ℕ}
    (S : Finset (Fin (n / k))) :
    (S → GeneralLinearGroup (Fin k) 𝔽) →* GeneralLinearGroup (Fin n) 𝔽 where
  toFun g := blockDiagGL n k (fun r ↦ if hr : r ∈ S then g ⟨r, hr⟩ else 1)
  map_one' := by convert (blockDiagGL (𝔽 := 𝔽) n k).map_one; ext r; split_ifs <;> rfl
  map_mul' g₁ g₂ := by
    rw [← map_mul]; congr 1; ext r; dsimp; split_ifs <;> simp

private lemma embedBlockGL_injective {𝔽 : Type*} [Field 𝔽] {n k : ℕ}
    (S : Finset (Fin (n / k))) : Injective (embedBlockGL (𝔽 := 𝔽) (n := n) (k := k) S) := by
  intro g₁ g₂ h
  have hd := blockDiagGL_injective n k h
  refine funext fun ⟨r, hr⟩ ↦ ?_
  simpa [hr] using congr_fun hd r

private lemma natCard_blockDiagGL_indZPrime_eq_zero_le {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] {n k : ℕ}
    (hk : k ≤ n) (S : Finset (Fin (n / k)))
    {U V : GeneralLinearGroup (Fin n) 𝔽} (hZ : ∀ r ∈ S, indZ hk r (U, V) = 1) :
    (Nat.card {g : S → GeneralLinearGroup (Fin k) 𝔽 //
        ∀ r ∈ S, indZPrime hk r (U, V * embedBlockGL S g) = 0} : ℝ) ≤
      (1 - seqFullRankProb (Fintype.card 𝔽) k) ^ S.card *
        (Nat.card (S → GeneralLinearGroup (Fin k) 𝔽) : ℝ) := by
  classical
  let A_of : S → GeneralLinearGroup (Fin k) 𝔽 := fun r ↦
    Matrix.GeneralLinearGroup.mk'' ((U⁻¹ * V).1.submatrix (Fin.castLE hk) (blockIndex r.1))
      ((isSymmExchangeableSet_iff_isUnit_submatrix hk r.1 U V).mp (hZ r.1 r.2)).2
  let B_of : S → GeneralLinearGroup (Fin k) 𝔽 := fun r ↦
    Matrix.GeneralLinearGroup.mk'' ((V⁻¹ * U).1.submatrix (blockIndex r.1) (Fin.castLE hk))
      ((isSymmExchangeableSet_iff_isUnit_submatrix hk r.1 U V).mp (hZ r.1 r.2)).1
  let inj : {g : S → GeneralLinearGroup (Fin k) 𝔽 //
      ∀ r ∈ S, indZPrime hk r (U, V * embedBlockGL S g) = 0} →
      (∀ r : S, {h : GeneralLinearGroup (Fin k) 𝔽 // ¬ IsGoodBlock (A_of r) (B_of r) h}) :=
    fun ⟨g, hg0⟩ r ↦ ⟨g r, fun ⟨π, σ, hseq₁, hseq₂⟩ ↦ by
      have hr0 := hg0 r.1 r.2
      have hr1 : indZPrime hk r.1 (U, V * embedBlockGL S g) = 1 := by
        rw [isSeriallyExchangeable_iff_exists_perm_hasSeqFullRank]
        refine ⟨π, σ, ?_, ?_⟩
        · have hsub₁ : (U⁻¹ * (V * embedBlockGL S g)).1.submatrix (Fin.castLE hk)
              (blockIndex r.1) = (A_of r).1 * (g r).1 := by
            dsimp [embedBlockGL]; rw [← mul_assoc, submatrix_mul_blockDiagGL]
            simp [A_of, r.2]
          rwa [hsub₁]
        · have hsub₂ : ((V * embedBlockGL S g)⁻¹ * U).1.submatrix (blockIndex r.1)
              (Fin.castLE hk) = ((g r)⁻¹ : GeneralLinearGroup (Fin k) 𝔽).1 * (B_of r).1 := by
            have hinv : (V * embedBlockGL S g)⁻¹ * U =
                blockDiagGL n k (fun s ↦ if hs : s ∈ S then (g ⟨s, hs⟩)⁻¹ else 1) * (V⁻¹ * U) := by
              dsimp [embedBlockGL]; rw [mul_inv_rev, ← map_inv, mul_assoc]
              congr 2; ext s; dsimp; split_ifs <;> simp
            have hinv_val : ((V * embedBlockGL S g)⁻¹ * U).1 =
                (blockDiagGL n k (fun s ↦ if hs : s ∈ S then (g ⟨s, hs⟩)⁻¹ else 1)).1 *
                  (V⁻¹ * U).1 :=
              congr_arg Units.val hinv
            rw [hinv_val, submatrix_blockDiagGL_mul]; simp [B_of, r.2]
          rwa [hsub₂]
      omega⟩
  have hinj : Injective inj := fun a b h ↦ Subtype.ext <| funext fun r ↦
    congr_arg Subtype.val (congr_fun h r)
  have hle_pi : (Nat.card {g : S → GeneralLinearGroup (Fin k) 𝔽 //
      ∀ r ∈ S, indZPrime hk r (U, V * embedBlockGL S g) = 0} : ℝ) ≤
      ∏ r : S, (Nat.card {h : GeneralLinearGroup (Fin k) 𝔽 //
        ¬ IsGoodBlock (A_of r) (B_of r) h} : ℝ) := by
    have hnat := (Nat.card_le_card_of_injective inj hinj).trans_eq Nat.card_pi
    exact_mod_cast hnat
  have hfac : ∀ r : S,
      (Nat.card {h : GeneralLinearGroup (Fin k) 𝔽 // ¬ IsGoodBlock (A_of r) (B_of r) h} : ℝ) ≤
        (1 - seqFullRankProb (Fintype.card 𝔽) k) *
          (Nat.card (GeneralLinearGroup (Fin k) 𝔽) : ℝ) := fun r ↦ by
    have hgood := card_good_block_ge_seqFullRankProb (A_of r) (B_of r)
    have hsum : Nat.card {h : GeneralLinearGroup (Fin k) 𝔽 // ¬ IsGoodBlock (A_of r) (B_of r) h} +
        Nat.card {h : GeneralLinearGroup (Fin k) 𝔽 // IsGoodBlock (A_of r) (B_of r) h} =
        Nat.card (GeneralLinearGroup (Fin k) 𝔽) := by
      simp only [Nat.card_eq_fintype_card]
      have hc := Fintype.card_subtype_compl
        (fun h : GeneralLinearGroup (Fin k) 𝔽 ↦ IsGoodBlock (A_of r) (B_of r) h)
      have hle := Fintype.card_subtype_le
        (fun h : GeneralLinearGroup (Fin k) 𝔽 ↦ IsGoodBlock (A_of r) (B_of r) h)
      omega
    have hsum_real : (Nat.card {h : GeneralLinearGroup (Fin k) 𝔽 //
          ¬ IsGoodBlock (A_of r) (B_of r) h} : ℝ) +
        (Nat.card {h : GeneralLinearGroup (Fin k) 𝔽 // IsGoodBlock (A_of r) (B_of r) h} : ℝ) =
        (Nat.card (GeneralLinearGroup (Fin k) 𝔽) : ℝ) := by exact_mod_cast hsum
    linarith
  refine hle_pi.trans ?_
  calc (∏ r : S, (Nat.card {h : GeneralLinearGroup (Fin k) 𝔽 //
          ¬ IsGoodBlock (A_of r) (B_of r) h} : ℝ))
      ≤ ∏ _r : S, ((1 - seqFullRankProb (Fintype.card 𝔽) k) *
          (Nat.card (GeneralLinearGroup (Fin k) 𝔽) : ℝ)) := by
        gcongr with r _; exact hfac r
    _ = (1 - seqFullRankProb (Fintype.card 𝔽) k) ^ S.card *
          (Nat.card (S → GeneralLinearGroup (Fin k) 𝔽) : ℝ) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, mul_pow,
          Nat.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_coe, Nat.cast_pow]

private noncomputable def BlockSubgroup {𝔽 : Type*} [Field 𝔽] {n k : ℕ}
    (S : Finset (Fin (n / k))) : Subgroup (GeneralLinearGroup (Fin n) 𝔽) :=
  (embedBlockGL S).range

private lemma natCard_indZPrime_eq_zero_of_invariant_le {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽]
    {n k : ℕ} (hk : k ≤ n) (S : Finset (Fin (n / k)))
    (Pred : GeneralLinearGroup (Fin n) 𝔽 × GeneralLinearGroup (Fin n) 𝔽 → Prop)
    (hinv : ∀ (U V : GeneralLinearGroup (Fin n) 𝔽) (g : S → GeneralLinearGroup (Fin k) 𝔽),
      Pred (U, V * embedBlockGL S g) ↔ Pred (U, V))
    (himp : ∀ p, Pred p → ∀ r ∈ S, indZ hk r p = 1) :
    (Nat.card {p : GeneralLinearGroup (Fin n) 𝔽 × GeneralLinearGroup (Fin n) 𝔽 //
        Pred p ∧ ∀ r ∈ S, indZPrime hk r p = 0} : ℝ) ≤
      (1 - seqFullRankProb (Fintype.card 𝔽) k) ^ S.card *
        (Nat.card {p : GeneralLinearGroup (Fin n) 𝔽 × GeneralLinearGroup (Fin n) 𝔽 //
          Pred p} : ℝ) := by
  classical
  let H_S := BlockSubgroup (𝔽 := 𝔽) (n := n) S
  let Base := GeneralLinearGroup (Fin n) 𝔽 × (GeneralLinearGroup (Fin n) 𝔽 ⧸ H_S)
  let projTot : {p : GeneralLinearGroup (Fin n) 𝔽 × GeneralLinearGroup (Fin n) 𝔽 // Pred p} →
      Base := fun ⟨⟨U, V⟩, _⟩ ↦ (U, QuotientGroup.mk (s := H_S) V)
  let projBad : {p : GeneralLinearGroup (Fin n) 𝔽 × GeneralLinearGroup (Fin n) 𝔽 //
      Pred p ∧ ∀ r ∈ S, indZPrime hk r p = 0} → Base :=
    fun ⟨⟨U, V⟩, _⟩ ↦ (U, QuotientGroup.mk (s := H_S) V)
  rw [natCard_sigmaFiber projBad, natCard_sigmaFiber projTot]
  push_cast; rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun ⟨U, c⟩ _ ↦ ?_
  let V₀ : GeneralLinearGroup (Fin n) 𝔽 := Quotient.out c
  have hout : QuotientGroup.mk (s := H_S) V₀ = c := Quotient.out_eq c
  have hcoset : ∀ g : S → GeneralLinearGroup (Fin k) 𝔽,
      QuotientGroup.mk (s := H_S) (V₀ * embedBlockGL S g) = c := fun g ↦ by
    have hm : QuotientGroup.mk (s := H_S) (V₀ * embedBlockGL S g) =
        QuotientGroup.mk (s := H_S) V₀ := by
      rw [QuotientGroup.eq]
      have h1 : (V₀ * embedBlockGL S g)⁻¹ * V₀ = embedBlockGL S g⁻¹ := by rw [map_inv]; group
      rw [h1]; exact ⟨g⁻¹, rfl⟩
    exact hm.trans hout
  by_cases hP : Pred (U, V₀)
  · let fTot : (S → GeneralLinearGroup (Fin k) 𝔽) → {z // projTot z = (U, c)} :=
      fun g ↦ ⟨⟨(U, V₀ * embedBlockGL S g), (hinv U V₀ g).mpr hP⟩, Prod.ext rfl (hcoset g)⟩
    have hfTot_bij : Bijective fTot := ⟨fun g₁ g₂ h ↦ by
        have hv : V₀ * embedBlockGL S g₁ = V₀ * embedBlockGL S g₂ :=
          congr_arg (fun z ↦ z.1.1.2) h
        exact embedBlockGL_injective S (mul_left_cancel hv),
      fun ⟨⟨⟨U', V⟩, hp⟩, hz⟩ ↦ by
        have hU : U' = U := congr_arg Prod.fst hz
        have hz2 : QuotientGroup.mk (s := H_S) V = c := congr_arg Prod.snd hz
        obtain ⟨g, hg⟩ : V₀⁻¹ * V ∈ H_S := QuotientGroup.eq.mp (hout.trans hz2.symm)
        have hV : V₀ * embedBlockGL S g = V := by rw [hg, mul_inv_cancel_left]
        exact ⟨g, Subtype.ext <| Subtype.ext <| Prod.ext hU.symm hV⟩⟩
    let fBad : {g : S → GeneralLinearGroup (Fin k) 𝔽 //
        ∀ r ∈ S, indZPrime hk r (U, V₀ * embedBlockGL S g) = 0} → {z // projBad z = (U, c)} :=
      fun ⟨g, hg⟩ ↦ ⟨⟨(U, V₀ * embedBlockGL S g), ⟨(hinv U V₀ g).mpr hP, hg⟩⟩,
        Prod.ext rfl (hcoset g)⟩
    have hfBad_bij : Bijective fBad := ⟨fun ⟨g₁, _⟩ ⟨g₂, _⟩ h ↦ Subtype.ext <| by
        have hv : V₀ * embedBlockGL S g₁ = V₀ * embedBlockGL S g₂ :=
          congr_arg (fun z ↦ z.1.1.2) h
        exact embedBlockGL_injective S (mul_left_cancel hv),
      fun ⟨⟨⟨U', V⟩, hp, hbad⟩, hz⟩ ↦ by
        have hU : U' = U := congr_arg Prod.fst hz
        have hz2 : QuotientGroup.mk (s := H_S) V = c := congr_arg Prod.snd hz
        obtain ⟨g, hg⟩ : V₀⁻¹ * V ∈ H_S := QuotientGroup.eq.mp (hout.trans hz2.symm)
        have hV : V₀ * embedBlockGL S g = V := by rw [hg, mul_inv_cancel_left]
        exact ⟨⟨g, by rwa [hV, ← hU]⟩, Subtype.ext <| Subtype.ext <| Prod.ext hU.symm hV⟩⟩
    rw [← Nat.card_congr (Equiv.ofBijective fTot hfTot_bij),
      ← Nat.card_congr (Equiv.ofBijective fBad hfBad_bij)]
    exact natCard_blockDiagGL_indZPrime_eq_zero_le hk S (himp (U, V₀) hP)
  · have hEmptyTot : IsEmpty {z // projTot z = (U, c)} := ⟨fun ⟨⟨⟨U', V⟩, hp⟩, hz⟩ ↦ by
      have hU : U' = U := congr_arg Prod.fst hz
      have hz2 : QuotientGroup.mk (s := H_S) V = c := congr_arg Prod.snd hz
      obtain ⟨g, hg⟩ : V₀⁻¹ * V ∈ H_S := QuotientGroup.eq.mp (hout.trans hz2.symm)
      have hV : V = V₀ * embedBlockGL S g := by rw [hg, mul_inv_cancel_left]
      rw [hU, hV] at hp; exact hP ((hinv U V₀ g).mp hp)⟩
    have hEmptyBad : IsEmpty {z // projBad z = (U, c)} := ⟨fun ⟨⟨p, hp, _⟩, hz⟩ ↦
      hEmptyTot.false ⟨⟨p, hp⟩, hz⟩⟩
    rw [@Nat.card_of_isEmpty _ hEmptyBad, @Nat.card_of_isEmpty _ hEmptyTot]; simp

/-- Subset-conditioned serial-exchange failure bound: for any `S : Finset (Fin (n / k))`, at most
a `(1 - β_k)^{|S|}` fraction of pairs `(U, V)` satisfying `indZ = 1` on `S` have `indZPrime = 0`
for all `r ∈ S`. -/
theorem natCard_indZPrime_eq_zero_on_finset_le {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] {n k : ℕ}
    (hk : k ≤ n) (S : Finset (Fin (n / k))) :
    (Nat.card {p : GeneralLinearGroup (Fin n) 𝔽 × GeneralLinearGroup (Fin n) 𝔽 //
        (∀ r ∈ S, indZ hk r p = 1) ∧ ∀ r ∈ S, indZPrime hk r p = 0} : ℝ) ≤
      (1 - seqFullRankProb (Fintype.card 𝔽) k) ^ S.card *
        (Nat.card {p : GeneralLinearGroup (Fin n) 𝔽 × GeneralLinearGroup (Fin n) 𝔽 //
          ∀ r ∈ S, indZ hk r p = 1} : ℝ) :=
  natCard_indZPrime_eq_zero_of_invariant_le hk S (fun p ↦ ∀ r ∈ S, indZ hk r p = 1)
    (fun U V g ↦ forall₂_congr fun r _ ↦ by
      dsimp [embedBlockGL]; rw [indZ_mul_blockDiagGL])
    (fun _ hp ↦ hp)

/-- Sum-conditioned serial-exchange failure bound: for any `s : ℕ`, at most a `(1 - β_k)^s`
fraction of pairs `(U, V)` with `∑ r, indZ hk r (U, V) = s` satisfy
`∑ r, indZPrime hk r (U, V) = 0`. -/
theorem natCard_sum_indZPrime_eq_zero_of_sum_indZ_eq_le {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽]
    {n k : ℕ} (hk : k ≤ n) (s : ℕ) :
    (Nat.card {p : GeneralLinearGroup (Fin n) 𝔽 × GeneralLinearGroup (Fin n) 𝔽 //
        (∑ r : Fin (n / k), indZ hk r p = s) ∧ ∑ r : Fin (n / k), indZPrime hk r p = 0} : ℝ) ≤
      (1 - seqFullRankProb (Fintype.card 𝔽) k) ^ s *
        (Nat.card {p : GeneralLinearGroup (Fin n) 𝔽 × GeneralLinearGroup (Fin n) 𝔽 //
          ∑ r : Fin (n / k), indZ hk r p = s} : ℝ) := by
  classical
  let suppOf (p : GeneralLinearGroup (Fin n) 𝔽 × GeneralLinearGroup (Fin n) 𝔽) :
      Finset (Fin (n / k)) :=
    Finset.univ.filter fun r ↦ indZ hk r p = 1
  have hsum_eq_card : ∀ p, ∑ r : Fin (n / k), indZ hk r p = (suppOf p).card := fun p ↦ by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases h1 : indZ hk r p = 1
    · simp [h1]
    · have h0 : indZ hk r p = 0 := by have := indZ_le_one hk r p; omega
      simp [h0]
  have hsumZ'_zero_iff : ∀ p,
      ∑ r : Fin (n / k), indZPrime hk r p = 0 ↔
        ∀ r ∈ suppOf p, indZPrime hk r p = 0 := fun p ↦ by
    rw [Finset.sum_eq_zero_iff]
    refine ⟨fun h r _ ↦ h r (Finset.mem_univ r), fun h r _ ↦ ?_⟩
    by_cases hr : r ∈ suppOf p
    · exact h r hr
    · have hz0 : indZ hk r p = 0 := by
        have hnot1 : indZ hk r p ≠ 1 := by simpa [suppOf] using hr
        have := indZ_le_one hk r p; omega
      have hle := indZPrime_le_indZ hk r p
      omega
  let SType := {S : Finset (Fin (n / k)) // S.card = s}
  let projTot : {p // ∑ r : Fin (n / k), indZ hk r p = s} → SType :=
    fun ⟨p, hp⟩ ↦ ⟨suppOf p, (hsum_eq_card p).symm.trans hp⟩
  let projBad : {p // (∑ r : Fin (n / k), indZ hk r p = s) ∧
      ∑ r : Fin (n / k), indZPrime hk r p = 0} → SType :=
    fun ⟨p, hp, _⟩ ↦ ⟨suppOf p, (hsum_eq_card p).symm.trans hp⟩
  rw [natCard_sigmaFiber projBad, natCard_sigmaFiber projTot]
  push_cast; rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun ⟨S, hS⟩ _ ↦ ?_
  let eqvTot : {z // projTot z = ⟨S, hS⟩} ≃ {p // suppOf p = S} :=
    { toFun := fun ⟨⟨p, _⟩, hz⟩ ↦ ⟨p, congr_arg Subtype.val hz⟩
      invFun := fun ⟨p, hp⟩ ↦ ⟨⟨p, by rw [hsum_eq_card, hp, hS]⟩, Subtype.ext hp⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  let eqvBad : {z // projBad z = ⟨S, hS⟩} ≃
      {p // suppOf p = S ∧ ∀ r ∈ S, indZPrime hk r p = 0} :=
    { toFun := fun ⟨⟨p, _, hz'⟩, hz⟩ ↦
        have hpS : suppOf p = S := congr_arg Subtype.val hz
        ⟨p, hpS, hpS ▸ (hsumZ'_zero_iff p).mp hz'⟩
      invFun := fun ⟨p, hpS, hz'⟩ ↦
        ⟨⟨p, by rw [hsum_eq_card, hpS, hS], (hsumZ'_zero_iff p).mpr (hpS.symm ▸ hz')⟩,
          Subtype.ext hpS⟩
      left_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  rw [Nat.card_congr eqvBad, Nat.card_congr eqvTot, ← hS]
  exact natCard_indZPrime_eq_zero_of_invariant_le hk S (fun p ↦ suppOf p = S)
    (fun U V g ↦ by
      have hsupp : suppOf (U, V * embedBlockGL S g) = suppOf (U, V) := by
        ext r; simp only [suppOf, Finset.mem_filter, Finset.mem_univ, true_and, embedBlockGL,
          MonoidHom.coe_mk, OneHom.coe_mk, indZ_mul_blockDiagGL]
      rw [hsupp])
    (fun p hp r hr ↦ by rw [← hp] at hr; exact (Finset.mem_filter.mp hr).2)

end SerialExchangeBounds

/-! ### Section 3: Non-Vacuity Witness over `ZMod 3` ($q = 3, k = 2, n = 4$) -/

section NonVacuity

private instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- Non-vacuity witness over $\mathbb{F}_3$ ($q = 3 > 2$) in dimension $n = 4$ with block size
$k = 2$ ($\ell = 2$ disjoint blocks): there exist ordered bases
$U, V \in \mathrm{GL}(4, \mathbb{F}_3)$ such that $X_r = Y_r = Z_r = Z'_r = 1$ at block $r = 0$,
while `LowerBorel 2 (ZMod 3)` is a nontrivial subgroup of `GL(2, ZMod 3)`. -/
theorem nonvacuous_zmod3_dim4_block2 :
    ∃ (U V : GeneralLinearGroup (Fin 4) (ZMod 3)),
      indX (by decide : 2 ≤ 4) ⟨0, by decide⟩ (U, V) = 1 ∧
      indY (by decide : 2 ≤ 4) ⟨0, by decide⟩ (U, V) = 1 ∧
      indZ (by decide : 2 ≤ 4) ⟨0, by decide⟩ (U, V) = 1 ∧
      indZPrime (by decide : 2 ≤ 4) ⟨0, by decide⟩ (U, V) = 1 ∧
      1 < Nat.card (LowerBorel 2 (ZMod 3)) := by
  refine ⟨1, 1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [canExchangeInto_iff_isUnit_submatrix]
    have h1 : ((1 : GeneralLinearGroup (Fin 4) (ZMod 3))⁻¹ * 1).1.submatrix
        (blockIndex (n := 4) (k := 2) ⟨0, by decide⟩) (Fin.castLE (by decide : 2 ≤ 4)) = 1 := by
      ext i j; simp [Matrix.one_apply, Fin.ext_iff]
    rw [h1, Matrix.det_one]; exact isUnit_one
  · rw [canExchangeFrom_iff_isUnit_submatrix]
    have h1 : ((1 : GeneralLinearGroup (Fin 4) (ZMod 3))⁻¹ * 1).1.submatrix
        (Fin.castLE (by decide : 2 ≤ 4)) (blockIndex (n := 4) (k := 2) ⟨0, by decide⟩) = 1 := by
      ext i j; simp [Matrix.one_apply, Fin.ext_iff]
    rw [h1, Matrix.det_one]; exact isUnit_one
  · rw [indZ_eq_one_iff]
    constructor
    · rw [canExchangeInto_iff_isUnit_submatrix]
      have h1 : ((1 : GeneralLinearGroup (Fin 4) (ZMod 3))⁻¹ * 1).1.submatrix
          (blockIndex (n := 4) (k := 2) ⟨0, by decide⟩) (Fin.castLE (by decide : 2 ≤ 4)) = 1 := by
        ext i j; simp [Matrix.one_apply, Fin.ext_iff]
      rw [h1, Matrix.det_one]; exact isUnit_one
    · rw [canExchangeFrom_iff_isUnit_submatrix]
      have h1 : ((1 : GeneralLinearGroup (Fin 4) (ZMod 3))⁻¹ * 1).1.submatrix
          (Fin.castLE (by decide : 2 ≤ 4)) (blockIndex (n := 4) (k := 2) ⟨0, by decide⟩) = 1 := by
        ext i j; simp [Matrix.one_apply, Fin.ext_iff]
      rw [h1, Matrix.det_one]; exact isUnit_one
  · rw [isSeriallyExchangeable_iff_exists_perm_hasSeqFullRank]
    refine ⟨Equiv.refl _, Equiv.refl _, ?_, ?_⟩
    · have h1 : (((1 : GeneralLinearGroup (Fin 4) (ZMod 3))⁻¹ * 1).1.submatrix
          (Fin.castLE (by decide : 2 ≤ 4)) (blockIndex (n := 4) (k := 2) ⟨0, by decide⟩)).submatrix
          (Equiv.refl _) (Equiv.refl _) = 1 := by
        ext i j; simp [Matrix.one_apply, Fin.ext_iff]
      rw [h1]; exact hasSeqFullRank_one 2
    · have h1 : (((1 : GeneralLinearGroup (Fin 4) (ZMod 3))⁻¹ * 1).1.submatrix
          (blockIndex (n := 4) (k := 2) ⟨0, by decide⟩) (Fin.castLE (by decide : 2 ≤ 4))).submatrix
          (Equiv.refl _) (Equiv.refl _) = 1 := by
        ext i j; simp [Matrix.one_apply, Fin.ext_iff]
      rw [h1]; exact hasSeqFullRank_one 2
  · let M : Matrix (Fin 2) (Fin 2) (ZMod 3) :=
      Matrix.of fun i j ↦ if i.val < j.val then 0 else 1
    have hdet : IsUnit M.det := by
      have hd : M.det = 1 := by simp [M, Matrix.det_fin_two]
      rw [hd]; exact isUnit_one
    let L : LowerBorel 2 (ZMod 3) :=
      ⟨Matrix.GeneralLinearGroup.mk'' M hdet, fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp_all [M]⟩
    have hne : L ≠ 1 := fun h ↦ by
      have h10 : L.1.1 1 0 = (1 : GeneralLinearGroup (Fin 2) (ZMod 3)).1 1 0 :=
        congr_fun (congr_fun (congr_arg (fun z : LowerBorel 2 (ZMod 3) ↦ z.1.1) h) 1) 0
      simp [L, M] at h10
    have _ : Nontrivial (LowerBorel 2 (ZMod 3)) := ⟨⟨L, 1, hne⟩⟩
    exact Finite.one_lt_card

end NonVacuity

end Papers.arxiv_2305_01085
