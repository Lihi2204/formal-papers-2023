module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Meyerovitch, Shrey Sanadhya, Yaar
   Solomon, "Periodicity of joint co-tiles in $\mathbb{Z}^d$", arXiv:2301.11255v4,
   https://arxiv.org/abs/2301.11255 (Discrete Analysis 2024:13, DOI: 10.19086/da.125855).
   Original paper copyright (c) 2023 Tom Meyerovitch, Shrey Sanadhya, and Yaar Solomon,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Papers.arxiv_2301_11255.Defs

import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Logic.Equiv.Fin.Basic
import Papers.arxiv_2301_11255.Mean

/-!
# Constructing Independent Brother Tiles with Property $(\star)$

Formalizes Section 7 and Theorem 1.9 of Tom Meyerovitch, Shrey Sanadhya, and Yaar Solomon,
*Periodicity of joint co-tiles in $\mathbb{Z}^d$* (`arXiv:2301.11255v4`, Discrete Analysis
2024:13): avoiding finitely many lower-dimensional affine subspaces inside a finite-index
subgroup of $\mathbb{Z}^d$, shifting tiles by stabilizer elements, projecting perturbed spans
into $\mathbb{R}^d / W$ with maximal dimension, and constructing $(d - 1)$ brother tiles
sharing a periodic co-tile with both independence and property $(\star)$.

## Main declarations

- `affineSubspace_ne_top_iff_finrank_direction_lt`,
  `infinite_finiteIndex_sdiff_affineSubspaces`,
  `infinite_finiteIndex_sdiff_affineSubspaces_of_finrank_lt`,
  `exists_mem_finiteIndex_notMem_affineSubspaces`.
- `shiftedTile`, `injOn_add_of_isCoTile_stabilizer`, `isCoTile_shiftedTile`,
  `isCoTile_image_add_of_stabilizer`, `card_image_add_of_isCoTile_stabilizer`.
- `projectedSpan`, `finrank_projectedSpan_le`, `exists_forcing_hyperplane_map`.
- `exists_brother_tiles`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2301.11255v4`):
- **Section 1**: Theorem 1.9 (`main.tex:332-340`, `exists_brother_tiles`).
- **Section 7**: Lemma 7.1 (`main.tex:1196-1201`,
  `infinite_finiteIndex_sdiff_affineSubspaces`, `exists_mem_finiteIndex_notMem_affineSubspaces`),
  Lemma 7.2 (`main.tex:1204-1220`, `shiftedTile`, `isCoTile_shiftedTile`,
  `isCoTile_image_add_of_stabilizer`), Definition 7.3 (`main.tex:1225-1227`, `projectedSpan`),
  Lemma 7.4 (`main.tex:1229-1261`, `exists_forcing_hyperplane_map`), and the proof of
  Theorem 1.9 (`main.tex:1263-1316`, `exists_brother_tiles`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_11255

open Set Function
open scoped Pointwise

/-! ### 1. Avoiding finitely many proper affine subspaces (Lemma 7.1) -/

section AffineAvoidance

private theorem direction_ne_top_of_nonempty_ne_top {d : ℕ}
    {U : AffineSubspace ℝ (Fin d → ℝ)} (hU : U ≠ ⊤) (hne : (U : Set (Fin d → ℝ)).Nonempty) :
    U.direction ≠ ⊤ := fun h ↦ hU <| by
  ext x; have : x -ᵥ hne.some ∈ U.direction := h.symm ▸ Submodule.mem_top
  simpa [AffineSubspace.mem_top] using
    (AffineSubspace.vsub_right_mem_direction_iff_mem hne.some_mem x).mp this

/-- For `1 ≤ d`, an affine subspace `U` of `ℝ^d` is proper (`U ≠ ⊤`) if and only if its direction
has dimension strictly smaller than `d`. -/
theorem affineSubspace_ne_top_iff_finrank_direction_lt {d : ℕ} (hd : 1 ≤ d)
    (U : AffineSubspace ℝ (Fin d → ℝ)) : U ≠ ⊤ ↔ Module.finrank ℝ U.direction < d := by
  have htop : Module.finrank ℝ (Fin d → ℝ) = d := Module.finrank_fin_fun ℝ
  refine ⟨fun hne ↦ ?_, fun hlt htopU ↦ by
    subst htopU; rw [AffineSubspace.direction_top, finrank_top, htop] at hlt; omega⟩
  rcases U.eq_bot_or_nonempty with rfl | hnonemp
  · rw [AffineSubspace.direction_bot, finrank_bot]; omega
  · exact (Submodule.finrank_lt (direction_ne_top_of_nonempty_ne_top hne hnonemp)).trans_eq htop

private theorem exists_coord_unique_on_affineSubspace {d : ℕ} (hd : 1 ≤ d)
    {U : AffineSubspace ℝ (Fin d → ℝ)} (hU : U ≠ ⊤) :
    ∃ k₀ : Fin d, ∀ x ∈ U, ∀ y ∈ U, (∀ k : Fin d, k ≠ k₀ → x k = y k) → x = y := by
  by_cases hnonemp : (U : Set (Fin d → ℝ)).Nonempty
  · have hdir := direction_ne_top_of_nonempty_ne_top hU hnonemp
    have : Nontrivial ((Fin d → ℝ) ⧸ U.direction) := Submodule.Quotient.nontrivial_iff.mpr hdir
    obtain ⟨q, hq⟩ := exists_ne (0 : (Fin d → ℝ) ⧸ U.direction)
    let b := Module.Basis.ofVectorSpace ℝ ((Fin d → ℝ) ⧸ U.direction)
    have ⟨i, hi⟩ : ∃ i, b.repr q i ≠ 0 := by
      by_contra hall; push Not at hall; exact hq (b.repr.injective (by ext i; simp [hall i]))
    let φ : (Fin d → ℝ) →ₗ[ℝ] ℝ := (b.coord i).comp U.direction.mkQ
    have hφ_ne : φ ≠ 0 := fun h0 ↦ by
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective U.direction q
      exact hi (by simpa [φ, Module.Basis.coord_apply] using LinearMap.congr_fun h0 v)
    have ⟨k₀, hk₀⟩ : ∃ k₀ : Fin d, φ (Pi.single k₀ 1) ≠ 0 := by
      by_contra hall; push Not at hall; apply hφ_ne; refine LinearMap.ext fun v ↦ ?_
      have hv : v = ∑ k : Fin d, v k • Pi.single k (1 : ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv]
      simp [map_sum, map_smul, hall]
    refine ⟨k₀, fun x hx y hy hagree ↦ ?_⟩
    have hsub_eq : x - y = (x k₀ - y k₀) • Pi.single k₀ (1 : ℝ) := by
      ext k; by_cases hk : k = k₀
      · subst hk; simp
      · simp [hk, hagree k hk]
    have hmk0 : U.direction.mkQ (x - y) = 0 :=
      (Submodule.Quotient.mk_eq_zero U.direction).mpr (AffineSubspace.vsub_mem_direction hx hy)
    have hφ0 : φ (x - y) = 0 := by simp [φ, hmk0]
    rw [hsub_eq, map_smul, smul_eq_mul] at hφ0
    have hkx : x k₀ = y k₀ := sub_eq_zero.mp ((mul_eq_zero.mp hφ0).resolve_right hk₀)
    ext k; by_cases hk : k = k₀ <;> [exact hk ▸ hkx; exact hagree k hk]
  · exact ⟨⟨0, hd⟩, fun x hx ↦ (hnonemp ⟨x, hx⟩).elim⟩

private theorem exists_pos_smul_mem_of_finiteIndex {Γ : Type*} [AddCommGroup Γ]
    {L : AddSubgroup Γ} (hL : L.FiniteIndex) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ x : Γ, (M : ℤ) • x ∈ L := by
  have : L.FiniteIndex := hL
  have : Finite (Γ ⧸ L) := AddSubgroup.finite_quotient_of_finiteIndex
  refine ⟨L.index, Nat.succ_le_of_lt (Nat.pos_of_ne_zero L.index_ne_zero), fun x ↦ ?_⟩
  rw [natCast_zsmul, ← QuotientAddGroup.eq_zero_iff]
  change QuotientAddGroup.mk' L (L.index • x) = 0
  have hcard : Nat.card (Γ ⧸ L) = L.index := rfl
  rw [map_nsmul, ← hcard]; exact card_nsmul_eq_zero'

private theorem card_subset_zdBox_mem_affineSubspace_le {d n M : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M)
    {U : AffineSubspace ℝ (Fin d → ℝ)} (hU : U ≠ ⊤) {S : Finset (Fin d → ℤ)}
    (hSbox : S ⊆ zdBox d n)
    (hSU : ∀ v ∈ S, (fun k : Fin d ↦ ((((M : ℤ) • v) k : ℤ) : ℝ)) ∈ U) :
    S.card ≤ (2 * n + 1) ^ (d - 1) := by
  obtain ⟨k₀, hk₀⟩ := exists_coord_unique_on_affineSubspace hd hU
  let target : Finset ({k : Fin d // k ≠ k₀} → ℤ) :=
    Fintype.piFinset fun _ : {k : Fin d // k ≠ k₀} ↦ Finset.Icc (-(n : ℤ)) (n : ℤ)
  have hcard_target : target.card = (2 * n + 1) ^ (d - 1) := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Int.card_Icc,
      Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
    congr 1; omega
  rw [← hcard_target]
  refine Finset.card_le_card_of_injOn (fun v (k : {k : Fin d // k ≠ k₀}) ↦ v k.1)
    (fun v hv ↦ Fintype.mem_piFinset.mpr fun k ↦
      Finset.mem_Icc.mpr (mem_zdBox_iff.mp (hSbox hv) k.1)) fun v hv w hw hproj ↦ ?_
  have hEq := hk₀ _ (hSU v hv) _ (hSU w hw) fun k hk ↦ by
    have hvk : v k = w k := congrFun hproj ⟨k, hk⟩; simp [hvk]
  ext k; have hk_real := congrFun hEq k
  simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast] at hk_real
  exact Int.cast_injective (mul_left_cancel₀ (Nat.cast_ne_zero.mpr (by omega)) hk_real)

/-- For `1 ≤ d`, if `L ≤ ℤ^d` has finite index and `U_1, …, U_r ⊂ ℝ^d` are proper affine
subspaces, then `L \ ⋃_i U_i` is infinite. -/
theorem infinite_finiteIndex_sdiff_affineSubspaces {d : ℕ} (hd : 1 ≤ d)
    {L : AddSubgroup (Fin d → ℤ)} (hL : L.FiniteIndex) {r : ℕ}
    (U : Fin r → AffineSubspace ℝ (Fin d → ℝ)) (hU : ∀ i : Fin r, U i ≠ ⊤) :
    {v : Fin d → ℤ | v ∈ L ∧ ∀ i : Fin r, (fun k : Fin d ↦ (v k : ℝ)) ∉ U i}.Infinite := by
  classical
  obtain ⟨M, hM, hML⟩ := exists_pos_smul_mem_of_finiteIndex hL
  intro hfin
  let K : ℕ := hfin.toFinset.card; let n : ℕ := K + r
  let good : Finset (Fin d → ℤ) := (zdBox d n).filter fun v : Fin d → ℤ ↦
    ∀ i : Fin r, (fun k : Fin d ↦ ((((M : ℤ) • v) k : ℤ) : ℝ)) ∉ U i
  let bad : Fin r → Finset (Fin d → ℤ) := fun i ↦ (zdBox d n).filter fun v : Fin d → ℤ ↦
    (fun k : Fin d ↦ ((((M : ℤ) • v) k : ℤ) : ℝ)) ∈ U i
  have hcover : zdBox d n ⊆ good ∪ Finset.univ.biUnion bad := fun v hv ↦ by
    by_cases hall : ∀ i : Fin r, (fun k : Fin d ↦ ((((M : ℤ) • v) k : ℤ) : ℝ)) ∉ U i
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv, hall⟩)
    · push Not at hall; obtain ⟨i, hi⟩ := hall
      exact Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨hv, hi⟩⟩)
  have hbad_sum : (Finset.univ.biUnion bad).card ≤ r * (2 * n + 1) ^ (d - 1) := by
    calc (Finset.univ.biUnion bad).card
        ≤ ∑ i : Fin r, (bad i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin r, (2 * n + 1) ^ (d - 1) := Finset.sum_le_sum fun i _ ↦
          card_subset_zdBox_mem_affineSubspace_le hd hM (hU i) (Finset.filter_subset _ _)
            fun v hv ↦ (Finset.mem_filter.mp hv).2
      _ = r * (2 * n + 1) ^ (d - 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hgood_le : good.card ≤ K := by
    have hinj : Set.InjOn (fun v : Fin d → ℤ ↦ (M : ℤ) • v) (good : Set (Fin d → ℤ)) := by
      intro v _ w _ hvw; ext k; have hk := congrFun hvw k
      simp only [Pi.smul_apply, smul_eq_mul] at hk
      exact mul_left_cancel₀ (by positivity : (M : ℤ) ≠ 0) hk
    have hsub : good.image (fun v ↦ (M : ℤ) • v) ⊆ hfin.toFinset := fun x hx ↦ by
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      exact hfin.mem_toFinset.mpr ⟨hML v, (Finset.mem_filter.mp hv).2⟩
    exact (Finset.card_image_of_injOn hinj).symm.trans_le (Finset.card_le_card hsub)
  have hbox_le : (2 * n + 1) ^ d ≤ K + r * (2 * n + 1) ^ (d - 1) := by
    calc (2 * n + 1) ^ d = (zdBox d n).card := (card_zdBox d n).symm
      _ ≤ (good ∪ Finset.univ.biUnion bad).card := Finset.card_le_card hcover
      _ ≤ good.card + (Finset.univ.biUnion bad).card := Finset.card_union_le _ _
      _ ≤ K + r * (2 * n + 1) ^ (d - 1) := Nat.add_le_add hgood_le hbad_sum
  have hpow : (2 * n + 1) ^ d = (2 * n + 1) * (2 * n + 1) ^ (d - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ']
  have hP_pos : 1 ≤ (2 * n + 1) ^ (d - 1) := Nat.one_le_pow _ _ (by omega)
  have hgt : K + r * (2 * n + 1) ^ (d - 1) < (2 * n + 1) * (2 * n + 1) ^ (d - 1) := by
    calc K + r * (2 * n + 1) ^ (d - 1)
        < (K + 1) * 1 + r * (2 * n + 1) ^ (d - 1) := by omega
      _ ≤ (K + 1) * (2 * n + 1) ^ (d - 1) + r * (2 * n + 1) ^ (d - 1) :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ hP_pos) _
      _ = (K + 1 + r) * (2 * n + 1) ^ (d - 1) := (Nat.add_mul _ _ _).symm
      _ ≤ (2 * n + 1) * (2 * n + 1) ^ (d - 1) := Nat.mul_le_mul_right _ (by omega)
  omega

/-- For `1 ≤ d`, if `L ≤ ℤ^d` has finite index and each affine subspace `U i ⊂ ℝ^d` has
direction dimension strictly less than `d`, then `L \ ⋃_i U_i` is infinite. -/
theorem infinite_finiteIndex_sdiff_affineSubspaces_of_finrank_lt {d : ℕ} (hd : 1 ≤ d)
    {L : AddSubgroup (Fin d → ℤ)} (hL : L.FiniteIndex) {r : ℕ}
    (U : Fin r → AffineSubspace ℝ (Fin d → ℝ))
    (hU : ∀ i : Fin r, Module.finrank ℝ (U i).direction < d) :
    {v : Fin d → ℤ | v ∈ L ∧ ∀ i : Fin r, (fun k : Fin d ↦ (v k : ℝ)) ∉ U i}.Infinite :=
  infinite_finiteIndex_sdiff_affineSubspaces hd hL U fun i ↦
    (affineSubspace_ne_top_iff_finrank_direction_lt hd (U i)).mpr (hU i)

/-- For all `d : ℕ` (including `d = 0`), a finite-index subgroup `L ≤ ℤ^d` contains a point
outside any finite union of proper affine subspaces of `ℝ^d`. -/
theorem exists_mem_finiteIndex_notMem_affineSubspaces {d : ℕ}
    {L : AddSubgroup (Fin d → ℤ)} (hL : L.FiniteIndex) {r : ℕ}
    (U : Fin r → AffineSubspace ℝ (Fin d → ℝ)) (hU : ∀ i : Fin r, U i ≠ ⊤) :
    ∃ v : Fin d → ℤ, v ∈ L ∧ ∀ i : Fin r, (fun k : Fin d ↦ (v k : ℝ)) ∉ U i := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨0, L.zero_mem, fun i hmem ↦ hU i ?_⟩
    ext x; simp only [AffineSubspace.mem_top, iff_true]
    exact Subsingleton.elim x (fun k : Fin 0 ↦ ((0 : Fin 0 → ℤ) k : ℝ)) ▸ hmem
  · exact (infinite_finiteIndex_sdiff_affineSubspaces hd hL U hU).nonempty

end AffineAvoidance

/-! ### 2. Shifting a tile by elements of a co-tile stabilizer (Lemma 7.2) -/

section ShiftedTiles

variable {Γ : Type*}

/-- The shifted tile `F_f = {v + f v | v ∈ F}` obtained by perturbing each element `v ∈ F` by
`f v`. -/
def shiftedTile [Add Γ] (F : Set Γ) (f : Γ → Γ) : Set Γ := (fun v ↦ v + f v) '' F
theorem shiftedTile_def [Add Γ] (F : Set Γ) (f : Γ → Γ) :
    shiftedTile F f = (fun v ↦ v + f v) '' F := by rfl
@[simp, grind =]
theorem mem_shiftedTile_iff [Add Γ] {F : Set Γ} {f : Γ → Γ} {u : Γ} :
    u ∈ shiftedTile F f ↔ ∃ v ∈ F, v + f v = u := by exact Iff.rfl

variable [AddCommGroup Γ]

/-- If `F ⊕ A = Γ` and `A + L = A`, then `v ↦ v + f v` is injective on `F` for every
`f : Γ → Γ` mapping `F` into `L`. -/
theorem injOn_add_of_isCoTile_stabilizer {F A : Set Γ} (hFA : IsCoTile F A)
    {L : AddSubgroup Γ} (hAL : A + (L : Set Γ) = A) {f : Γ → Γ} (hf : ∀ v ∈ F, f v ∈ L) :
    Set.InjOn (fun v ↦ v + f v) F := by
  obtain ⟨⟨_, ⟨a, ha⟩⟩, _, _⟩ := isCoTile_iff_existsUnique.mp hFA 0
  have hinv := add_coe_eq_self_iff.mp hAL
  intro v hv w hw hvw; dsimp only at hvw
  have hav : a + f v ∈ A := (hinv a (f v) (hf v hv)).mpr ha
  have haw : a + f w ∈ A := (hinv a (f w) (hf w hw)).mpr ha
  have hsum : v + (a + f v) = w + (a + f w) := by
    calc v + (a + f v) = (v + f v) + a := by abel
      _ = (w + f w) + a := by rw [hvw]
      _ = w + (a + f w) := by abel
  obtain ⟨_, _, huniq⟩ := isCoTile_iff_existsUnique.mp hFA (v + (a + f v))
  exact congrArg (fun p ↦ p.1.1) ((huniq ⟨⟨v, hv⟩, ⟨a + f v, hav⟩⟩ rfl).trans
    (huniq ⟨⟨w, hw⟩, ⟨a + f w, haw⟩⟩ hsum.symm).symm)

/-- If `F ⊕ A = Γ`, `A + L = A`, and `f` maps `F` into `L`, then `shiftedTile F f ⊕ A = Γ`. -/
theorem isCoTile_shiftedTile {F A : Set Γ} (hFA : IsCoTile F A)
    {L : AddSubgroup Γ} (hAL : A + (L : Set Γ) = A) {f : Γ → Γ} (hf : ∀ v ∈ F, f v ∈ L) :
    IsCoTile (shiftedTile F f) A := by
  have hinv := add_coe_eq_self_iff.mp hAL
  rw [isCoTile_iff_existsUnique]; intro x
  obtain ⟨⟨⟨v, hv⟩, ⟨a, ha⟩⟩, hva, huniq⟩ := isCoTile_iff_existsUnique.mp hFA x
  have ha_sub : a - f v ∈ A := by
    rw [sub_eq_add_neg]; exact (hinv a (-(f v)) (L.neg_mem (hf v hv))).mpr ha
  refine ⟨⟨⟨v + f v, ⟨v, hv, rfl⟩⟩, ⟨a - f v, ha_sub⟩⟩, by dsimp; abel_nf; exact hva, ?_⟩
  rintro ⟨⟨_, ⟨w, hw, rfl⟩⟩, ⟨b, hb⟩⟩ hwb; dsimp only at hwb
  have hbf : b + f w ∈ A := (hinv b (f w) (hf w hw)).mpr hb
  have hpair : (⟨⟨w, hw⟩, ⟨b + f w, hbf⟩⟩ : F × A) = ⟨⟨v, hv⟩, ⟨a, ha⟩⟩ :=
    huniq ⟨⟨w, hw⟩, ⟨b + f w, hbf⟩⟩ (by calc w + (b + f w) = (w + f w) + b := by abel
      _ = x := hwb)
  have hwv : w = v := congrArg (fun p ↦ p.1.1) hpair
  have hba : b + f w = a := congrArg (fun p ↦ p.2.1) hpair
  subst hwv; have hb_eq : b = a - f w := eq_sub_of_add_eq hba; subst hb_eq; rfl

/-- Finite-tile specialization of `isCoTile_shiftedTile`: perturbing a finite tile `F` by a map
into a stabilizer subgroup `L` of `A` preserves co-tiling. -/
theorem isCoTile_image_add_of_stabilizer [DecidableEq Γ] {F : Finset Γ} {A : Set Γ}
    (hFA : IsCoTile (F : Set Γ) A) {L : AddSubgroup Γ} (hAL : A + (L : Set Γ) = A)
    {f : Γ → Γ} (hf : ∀ v ∈ F, f v ∈ L) :
    IsCoTile ((F.image fun v ↦ v + f v : Finset Γ) : Set Γ) A := by
  rw [Finset.coe_image]
  exact isCoTile_shiftedTile hFA hAL fun v hv ↦ hf v (Finset.mem_coe.mp hv)

/-- Perturbing a finite tile `F` by a stabilizer-valued map preserves cardinality. -/
theorem card_image_add_of_isCoTile_stabilizer [DecidableEq Γ] {F : Finset Γ} {A : Set Γ}
    (hFA : IsCoTile (F : Set Γ) A) {L : AddSubgroup Γ} (hAL : A + (L : Set Γ) = A)
    {f : Γ → Γ} (hf : ∀ v ∈ F, f v ∈ L) :
    (F.image fun v ↦ v + f v).card = F.card :=
  Finset.card_image_of_injOn <|
    injOn_add_of_isCoTile_stabilizer hFA hAL fun v hv ↦ hf v (Finset.mem_coe.mp hv)

end ShiftedTiles

/-! ### 3. Projected spans and forcing the hyperplane property (Def. 7.3 & Lemma 7.4) -/

section ProjectedSpanAndForcing

/-- The subspace `V_W(T, g, J)` of `ℝ^d / W` obtained by projecting
`span_ℝ {T j + g j | j ∈ J}` along the quotient map `W.mkQ : ℝ^d → ℝ^d / W`. -/
def projectedSpan {d m : ℕ} (T : Fin m → Fin d → ℤ) (g : Fin m → Fin d → ℤ)
    (J : Finset (Fin m)) (W : Submodule ℝ (Fin d → ℝ)) :
    Submodule ℝ ((Fin d → ℝ) ⧸ W) :=
  Submodule.map W.mkQ
    (Submodule.span ℝ ((fun j : Fin m ↦ fun k : Fin d ↦ ((T j k + g j k : ℤ) : ℝ)) ''
      (J : Set (Fin m))))

theorem projectedSpan_def {d m : ℕ} (T : Fin m → Fin d → ℤ) (g : Fin m → Fin d → ℤ)
    (J : Finset (Fin m)) (W : Submodule ℝ (Fin d → ℝ)) :
    projectedSpan T g J W = Submodule.map W.mkQ
      (Submodule.span ℝ ((fun j : Fin m ↦ fun k : Fin d ↦ ((T j k + g j k : ℤ) : ℝ)) ''
        (J : Set (Fin m)))) := by rfl

theorem projectedSpan_eq_span_image {d m : ℕ} (T : Fin m → Fin d → ℤ) (g : Fin m → Fin d → ℤ)
    (J : Finset (Fin m)) (W : Submodule ℝ (Fin d → ℝ)) :
    projectedSpan T g J W = Submodule.span ℝ
      ((fun j : Fin m ↦ W.mkQ (fun k : Fin d ↦ ((T j k + g j k : ℤ) : ℝ))) ''
        (J : Set (Fin m))) := by
  rw [projectedSpan_def, Submodule.map_span, Set.image_image]

@[simp]
theorem projectedSpan_empty {d m : ℕ} (T : Fin m → Fin d → ℤ) (g : Fin m → Fin d → ℤ)
    (W : Submodule ℝ (Fin d → ℝ)) : projectedSpan T g ∅ W = ⊥ := by simp [projectedSpan_def]

theorem projectedSpan_mono {d m : ℕ} (T : Fin m → Fin d → ℤ) (g : Fin m → Fin d → ℤ)
    {J₁ J₂ : Finset (Fin m)} (hJ : J₁ ⊆ J₂) (W : Submodule ℝ (Fin d → ℝ)) :
    projectedSpan T g J₁ W ≤ projectedSpan T g J₂ W :=
  Submodule.map_mono (Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr hJ)))

private theorem finrank_span_image_coe_le {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : ι → E) (J : Finset ι) :
    Module.finrank ℝ (Submodule.span ℝ (f '' (J : Set ι))) ≤ J.card := by
  classical
  rw [← Finset.coe_image]
  exact (finrank_span_le_card _).trans (by simpa using Finset.card_image_le)

theorem finrank_projectedSpan_le_codim {d m : ℕ} (T : Fin m → Fin d → ℤ) (g : Fin m → Fin d → ℤ)
    (J : Finset (Fin m)) (W : Submodule ℝ (Fin d → ℝ)) :
    Module.finrank ℝ (projectedSpan T g J W) ≤ d - Module.finrank ℝ W := by
  have hq := Submodule.finrank_quotient_add_finrank W
  rw [Module.finrank_fin_fun ℝ] at hq
  have := Submodule.finrank_le (projectedSpan T g J W); omega

theorem finrank_projectedSpan_le_card {d m : ℕ} (T : Fin m → Fin d → ℤ) (g : Fin m → Fin d → ℤ)
    (J : Finset (Fin m)) (W : Submodule ℝ (Fin d → ℝ)) :
    Module.finrank ℝ (projectedSpan T g J W) ≤ J.card := by
  rw [projectedSpan_eq_span_image]; exact finrank_span_image_coe_le _ J

/-- Universal upper bound `dim V_W(T, g, J) ≤ min (d - dim W) |J|`. -/
theorem finrank_projectedSpan_le {d m : ℕ} (T : Fin m → Fin d → ℤ) (g : Fin m → Fin d → ℤ)
    (J : Finset (Fin m)) (W : Submodule ℝ (Fin d → ℝ)) :
    Module.finrank ℝ (projectedSpan T g J W) ≤ min (d - Module.finrank ℝ W) J.card :=
  le_min (finrank_projectedSpan_le_codim T g J W) (finrank_projectedSpan_le_card T g J W)

private theorem finrank_sup_span_singleton_of_notMem {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {V : Submodule ℝ E} {x : E} (hx : x ∉ V) :
    Module.finrank ℝ (V ⊔ Submodule.span ℝ {x} : Submodule ℝ E) = Module.finrank ℝ V + 1 := by
  have hx0 : x ≠ 0 := fun h ↦ hx (h ▸ V.zero_mem)
  have hinf : V ⊓ Submodule.span ℝ {x} = ⊥ := by
    rw [eq_bot_iff]; intro y ⟨hyV, hyspan⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hyspan
    by_cases hc : c = 0
    · simp [hc]
    · exfalso; apply hx
      have hsmul := V.smul_mem c⁻¹ hyV
      rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at hsmul
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq V (Submodule.span ℝ {x})
  rwa [hinf, finrank_bot, add_zero, finrank_span_singleton hx0] at hgrass

/-- Given `T : Fin m → ℤ^d`, a finite-index subgroup `L ≤ ℤ^d`, and a finite collection `𝒲` of
proper subspaces of `ℝ^d`, there exists `g : Fin m → L` such that
`dim V_W(T, g, J) = min (d - dim W) |J|` for every `J ⊆ Fin m` and `W ∈ 𝒲`. -/
theorem exists_forcing_hyperplane_map {d m : ℕ} (T : Fin m → Fin d → ℤ)
    {L : AddSubgroup (Fin d → ℤ)} (hL : L.FiniteIndex)
    (𝒲 : Finset (Submodule ℝ (Fin d → ℝ))) (h𝒲 : ∀ W ∈ 𝒲, W ≠ ⊤) :
    ∃ g : Fin m → Fin d → ℤ, (∀ i : Fin m, g i ∈ L) ∧
      ∀ (J : Finset (Fin m)) (W : Submodule ℝ (Fin d → ℝ)), W ∈ 𝒲 →
        Module.finrank ℝ (projectedSpan T g J W) = min (d - Module.finrank ℝ W) J.card := by
  classical
  induction m with
  | zero =>
    refine ⟨Fin.elim0, fun i ↦ i.elim0, fun J W _ ↦ ?_⟩
    rw [Finset.eq_empty_of_isEmpty J]; simp
  | succ m ih =>
    obtain ⟨g₀, hg₀L, hg₀⟩ := ih (T ∘ Fin.castSucc)
    let vLast : Fin d → ℝ := fun k ↦ (T (Fin.last m) k : ℝ)
    let spanOf : Finset (Fin m) → Submodule ℝ (Fin d → ℝ) := fun J ↦ Submodule.span ℝ
      ((fun j : Fin m ↦ fun k : Fin d ↦ ((T j.castSucc k + g₀ j k : ℤ) : ℝ)) '' (J : Set (Fin m)))
    let pairs : Finset (Submodule ℝ (Fin d → ℝ) × Finset (Fin m)) :=
      (𝒲 ×ˢ (Finset.univ : Finset (Fin m)).powerset).filter
        fun p ↦ p.2.card < d - Module.finrank ℝ p.1
    let e := pairs.equivFin
    let U : Fin pairs.card → AffineSubspace ℝ (Fin d → ℝ) := fun idx ↦
      AffineSubspace.mk' (-vLast) (spanOf (e.symm idx).1.2 ⊔ (e.symm idx).1.1)
    have hU : ∀ idx : Fin pairs.card, U idx ≠ ⊤ := fun idx htop ↦ by
      let p := (e.symm idx).1
      have hmem := Finset.mem_filter.mp (e.symm idx).2
      have hW_lt : Module.finrank ℝ p.1 < d :=
        (Submodule.finrank_lt (h𝒲 p.1 (Finset.mem_product.mp hmem.1).1)).trans_eq
          (Module.finrank_fin_fun ℝ)
      have hspan_le : Module.finrank ℝ (spanOf p.2) ≤ p.2.card :=
        finrank_span_image_coe_le _ p.2
      have hcard : p.2.card < d - Module.finrank ℝ p.1 := hmem.2
      have hsup_lt : Module.finrank ℝ (spanOf p.2 ⊔ p.1 : Submodule ℝ (Fin d → ℝ)) < d := by
        have := Submodule.finrank_sup_add_finrank_inf_eq (spanOf p.2) p.1; omega
      have hdir_top : (U idx).direction = ⊤ := by rw [htop, AffineSubspace.direction_top]
      rw [AffineSubspace.direction_mk'] at hdir_top
      rw [hdir_top, finrank_top, Module.finrank_fin_fun ℝ] at hsup_lt; omega
    obtain ⟨xLast, hxLastL, hxLastAvoid⟩ := exists_mem_finiteIndex_notMem_affineSubspaces hL U hU
    let g : Fin (m + 1) → Fin d → ℤ := Fin.snoc g₀ xLast
    refine ⟨g, fun i ↦ Fin.lastCases (by simpa [g] using hxLastL)
      (fun j ↦ by simpa [g] using hg₀L j) i, fun J W hW ↦ ?_⟩
    let J₀ : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ j.castSucc ∈ J
    have hproj₀ : projectedSpan T g (J₀.image Fin.castSucc) W =
        projectedSpan (T ∘ Fin.castSucc) g₀ J₀ W := by
      simp only [projectedSpan_def, Finset.coe_image, Set.image_image, Function.comp_def, g,
        Fin.snoc_castSucc]
    have hcard₀ : (J₀.image Fin.castSucc).card = J₀.card :=
      Finset.card_image_of_injective J₀ (Fin.castSucc_injective m)
    by_cases hlast : Fin.last m ∈ J
    · have hJ_eq : J = insert (Fin.last m) (J₀.image Fin.castSucc) := by
        ext i; refine Fin.lastCases (by simp [hlast]) ?_ i
        intro j; simp [J₀, Fin.castSucc_ne_last]
      have hJ_card : J.card = J₀.card + 1 := by
        rw [hJ_eq, Finset.card_insert_of_notMem (by simp [Fin.castSucc_ne_last]), hcard₀]
      have hih : Module.finrank ℝ (projectedSpan T g (J₀.image Fin.castSucc) W) =
          min (d - Module.finrank ℝ W) J₀.card := hproj₀ ▸ hg₀ J₀ W hW
      by_cases hfull : d - Module.finrank ℝ W ≤ J₀.card
      · have hmin : min (d - Module.finrank ℝ W) J.card = d - Module.finrank ℝ W := by omega
        have hmin₀ : min (d - Module.finrank ℝ W) J₀.card = d - Module.finrank ℝ W := by omega
        rw [hmin]
        refine le_antisymm (finrank_projectedSpan_le_codim T g J W) ?_
        rw [← hmin₀, ← hih]
        exact Submodule.finrank_mono
          (projectedSpan_mono T g (hJ_eq ▸ Finset.subset_insert _ _) W)
      · have hlt : J₀.card < d - Module.finrank ℝ W := by omega
        have hmin : min (d - Module.finrank ℝ W) J.card = J₀.card + 1 := by omega
        have hmin₀ : min (d - Module.finrank ℝ W) J₀.card = J₀.card := by omega
        rw [hmin]
        let uLast : Fin d → ℝ := fun k ↦ ((T (Fin.last m) k + xLast k : ℤ) : ℝ)
        have hu_notMem_sup : uLast ∉ spanOf J₀ ⊔ W := fun hmem_sup ↦ by
          have hp_mem : (W, J₀) ∈ pairs := Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨hW, Finset.mem_powerset.mpr (Finset.subset_univ J₀)⟩, hlt⟩
          apply hxLastAvoid (e ⟨(W, J₀), hp_mem⟩)
          simp only [U, Equiv.symm_apply_apply, AffineSubspace.mem_mk']
          have hveq : (fun k : Fin d ↦ (xLast k : ℝ)) -ᵥ (-vLast) = uLast := by
            ext k; simp [vsub_eq_sub, vLast, uLast, add_comm]
          rwa [hveq]
        have hmk_notMem : W.mkQ uLast ∉ projectedSpan T g (J₀.image Fin.castSucc) W := by
          intro hmem; rw [hproj₀, projectedSpan_def] at hmem
          obtain ⟨s, hs, hsq⟩ := Submodule.mem_map.mp hmem
          have hsubW : uLast - s ∈ W := (Submodule.Quotient.mk_eq_zero W).mp <| by
            change W.mkQ (uLast - s) = 0; rw [map_sub, sub_eq_zero]; exact hsq.symm
          exact hu_notMem_sup ((show uLast = s + (uLast - s) by abel) ▸
            Submodule.add_mem_sup hs hsubW)
        have hspan_ins : projectedSpan T g J W =
            projectedSpan T g (J₀.image Fin.castSucc) W ⊔ Submodule.span ℝ {W.mkQ uLast} := by
          rw [hJ_eq, projectedSpan_eq_span_image, projectedSpan_eq_span_image, Finset.coe_insert,
            Set.image_insert_eq, Submodule.span_insert, sup_comm]
          congr 2; ext k; simp [g, uLast]
        rw [hspan_ins, finrank_sup_span_singleton_of_notMem hmk_notMem, hih, hmin₀]
    · have hJ_eq : J = J₀.image Fin.castSucc := by
        ext i; refine Fin.lastCases (by simp [hlast, Fin.castSucc_ne_last]) ?_ i
        intro j; simp [J₀]
      rw [hJ_eq, hproj₀, hcard₀]; exact hg₀ J₀ W hW

end ProjectedSpanAndForcing

/-! ### 4. Constructing independent brother tiles with property `(⋆)` (Theorem 1.9) -/

section BrotherTiles

private theorem linearIndependent_sum_of_finrank_projectedSpan {d m : ℕ}
    (T g : Fin m → Fin d → ℤ) {S : Finset (Fin m)} {v : Fin d → ℤ} (hv : v ≠ 0)
    (hdim : Module.finrank ℝ
      (projectedSpan T g S (Submodule.span ℝ {(fun r : Fin d ↦ (v r : ℝ))})) = S.card) :
    LinearIndependent ℝ (fun x : S ⊕ Unit ↦ match x with
      | Sum.inl s => (fun r : Fin d ↦ ((T s.1 r + g s.1 r : ℤ) : ℝ))
      | Sum.inr () => (fun r : Fin d ↦ (v r : ℝ))) := by
  let vR : Fin d → ℝ := fun r ↦ (v r : ℝ)
  let W : Submodule ℝ (Fin d → ℝ) := Submodule.span ℝ {vR}
  let u : S → Fin d → ℝ := fun s r ↦ ((T s.1 r + g s.1 r : ℤ) : ℝ)
  let ψ : S → (Fin d → ℝ) ⧸ W := fun s ↦ W.mkQ (u s)
  have hvR : vR ≠ 0 := fun h ↦ hv (funext fun r ↦ by simpa [vR] using congrFun h r)
  have hrange_ψ : Set.range ψ = (fun j : Fin m ↦
      W.mkQ (fun r : Fin d ↦ ((T j r + g j r : ℤ) : ℝ))) '' (S : Set (Fin m)) := by
    ext y; simp only [Set.mem_range, Set.mem_image, Finset.mem_coe, Subtype.exists, exists_prop,
      ψ, u]
  have hψ_li : LinearIndependent ℝ ψ := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, hrange_ψ,
      ← projectedSpan_eq_span_image, hdim, Fintype.card_coe]
  refine Fintype.linearIndependent_iff.mpr fun c hc x ↦ ?_
  rw [Fintype.sum_sum_type] at hc; simp only [Finset.univ_unique, Finset.sum_singleton] at hc
  have hq : ∑ s : S, c (Sum.inl s) • ψ s = 0 := by
    have hmk := congrArg W.mkQ hc; rw [map_add, map_sum, map_smul, map_zero] at hmk
    have hvW : W.mkQ vR = 0 := (Submodule.Quotient.mk_eq_zero W).mpr (Submodule.subset_span rfl)
    simpa [ψ, u, vR, hvW] using hmk
  have hc_inl : ∀ s : S, c (Sum.inl s) = 0 := Fintype.linearIndependent_iff.mp hψ_li _ hq
  have hc_inr : c (Sum.inr ()) = 0 :=
    (smul_eq_zero.mp (by simpa [hc_inl, vR] using hc)).resolve_right hvR
  cases x with
  | inl s => exact hc_inl s
  | inr u => cases u; exact hc_inr

/-- If `{0} ⊂neqq F ⊂ ℤ^d` admits a `d`-periodic co-tile `A ⊆ ℤ^d`, then there exist `d - 1`
finite tiles `B_0, …, B_{d - 2} ⊂ ℤ^d` each containing `0` and satisfying `B_j ⊕ A = ℤ^d` such
that:
- `(B_0, …, B_{d - 2}, F)` is a `d`-tuple of independent tiles;
- `(B_0, …, B_{d - 3}, F)` has property `(⋆)`. -/
theorem exists_brother_tiles {d : ℕ} {F : Finset (Fin d → ℤ)}
    (h0 : (0 : Fin d → ℤ) ∈ F) (hne : (puncturedTile F).Nonempty)
    {A : Set (Fin d → ℤ)} (hFA : IsCoTile (F : Set (Fin d → ℤ)) A)
    (hper : IsKPeriodicSet d A) :
    ∃ B : Fin (d - 1) → Finset (Fin d → ℤ),
      (∀ j : Fin (d - 1), (0 : Fin d → ℤ) ∈ B j) ∧
      (∀ j : Fin (d - 1), IsCoTile (B j : Set (Fin d → ℤ)) A) ∧
      IsIndependentTileTuple
        (fun j : Fin d ↦ if h : j.1 < d - 1 then B ⟨j.1, h⟩ else F) ∧
      HasPropertyStar (d := d)
        (fun j : Fin (d - 1) ↦ if j.1 < d - 2 then B j else F) := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain ⟨v, hv⟩ := hne; exact ((mem_puncturedTile_iff.mp hv).2 (Subsingleton.elim v 0)).elim
  by_cases hd2 : 2 ≤ d
  · obtain ⟨L, hrank, hAL⟩ := hper
    have hL : L.FiniteIndex := (finiteIndex_iff_le_rank L).mpr hrank
    let k : ℕ := (puncturedTile F).card
    let e : Fin k ≃ puncturedTile F := (puncturedTile F).equivFin.symm
    let m : ℕ := (d - 1) * k
    let T : Fin m → Fin d → ℤ := fun t ↦ (e (finProdFinEquiv.symm t).2).1
    let 𝒲 : Finset (Submodule ℝ (Fin d → ℝ)) :=
      F.image fun v ↦ Submodule.span ℝ {(fun r : Fin d ↦ (v r : ℝ))}
    have h𝒲 : ∀ W ∈ 𝒲, W ≠ ⊤ := fun W hW htop ↦ by
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hW
      have hle : Module.finrank ℝ (Submodule.span ℝ {(fun r : Fin d ↦ (v r : ℝ))}) ≤ 1 :=
        (finrank_span_le_card _).trans (by simp)
      rw [htop, finrank_top, Module.finrank_fin_fun ℝ] at hle; omega
    obtain ⟨g, hgL, hg⟩ := exists_forcing_hyperplane_map T hL 𝒲 h𝒲
    let tVec : Fin m → Fin d → ℤ := fun t ↦ T t + g t
    let shiftFn : Fin (d - 1) → (Fin d → ℤ) → (Fin d → ℤ) := fun j u ↦
      if hu : u ∈ puncturedTile F then g (finProdFinEquiv (j, e.symm ⟨u, hu⟩)) else 0
    let B : Fin (d - 1) → Finset (Fin d → ℤ) := fun j ↦ F.image fun u ↦ u + shiftFn j u
    have h0B : ∀ j : Fin (d - 1), (0 : Fin d → ℤ) ∈ B j := fun j ↦
      Finset.mem_image.mpr ⟨0, h0, by simp [shiftFn]⟩
    have hcoB : ∀ j : Fin (d - 1), IsCoTile (B j : Set (Fin d → ℤ)) A := fun j ↦
      isCoTile_image_add_of_stabilizer hFA hAL fun u _ ↦ by
        dsimp only [shiftFn]; split_ifs <;> [exact hgL _; exact L.zero_mem]
    have hpuncB : ∀ (j : Fin (d - 1)) {u : Fin d → ℤ},
        u ∈ puncturedTile (B j) → ∃ i : Fin k, u = tVec (finProdFinEquiv (j, i)) := by
      intro j u hu; obtain ⟨huB, hu0⟩ := mem_puncturedTile_iff.mp hu
      obtain ⟨x, hxF, rfl⟩ := Finset.mem_image.mp huB
      have hx0 : x ≠ 0 := fun hx ↦ by subst hx; exact hu0 (by simp [shiftFn])
      have hxp : x ∈ puncturedTile F := mem_puncturedTile_iff.mpr ⟨hxF, hx0⟩
      exact ⟨e.symm ⟨x, hxp⟩, by
        simp only [shiftFn, hxp, dite_true, tVec, T, Equiv.symm_apply_apply,
          Equiv.apply_symm_apply]⟩
    have hli_from_S : ∀ (S : Finset (Fin m)), S.card ≤ d - 1 →
        ∀ {v : Fin d → ℤ}, v ∈ puncturedTile F →
        LinearIndependent ℝ (fun x : S ⊕ Unit ↦ match x with
          | Sum.inl s => (fun r : Fin d ↦ (tVec s.1 r : ℝ))
          | Sum.inr () => (fun r : Fin d ↦ (v r : ℝ))) := fun S hScard v hv ↦ by
      obtain ⟨hvF, hv0⟩ := mem_puncturedTile_iff.mp hv
      let W : Submodule ℝ (Fin d → ℝ) := Submodule.span ℝ {(fun r : Fin d ↦ (v r : ℝ))}
      have hW_mem : W ∈ 𝒲 := Finset.mem_image.mpr ⟨v, hvF, rfl⟩
      have hvR : (fun r : Fin d ↦ (v r : ℝ)) ≠ 0 :=
        fun h ↦ hv0 (funext fun r ↦ by simpa using congrFun h r)
      have hdim : Module.finrank ℝ (projectedSpan T g S W) = S.card := by
        rw [hg S W hW_mem, finrank_span_singleton hvR]; omega
      simpa [tVec, Pi.add_apply] using linearIndependent_sum_of_finrank_projectedSpan T g hv0 hdim
    have hextract : ∀ (r : ℕ) (hr : r ≤ d - 1) (u : Fin r → Fin d → ℤ),
        (∀ j : Fin r, u j ∈ puncturedTile (B ⟨j.1, by omega⟩)) →
        ∃ idx : Fin r → Fin m, Function.Injective idx ∧
          (∀ j : Fin r, (finProdFinEquiv.symm (idx j)).1.1 = j.1) ∧
          ∀ j : Fin r, u j = tVec (idx j) := fun r hr u hu ↦ by
      have hex : ∀ j : Fin r, ∃ i : Fin k, u j = tVec (finProdFinEquiv (⟨j.1, by omega⟩, i)) :=
        fun j ↦ hpuncB ⟨j.1, by omega⟩ (hu j)
      refine ⟨fun j ↦ finProdFinEquiv (⟨j.1, by omega⟩, (hex j).choose), fun j₁ j₂ h ↦
        Fin.ext (congrArg (fun p : Fin (d - 1) × Fin k ↦ p.1.1) (finProdFinEquiv.injective h)),
        fun j ↦ by simp, fun j ↦ (hex j).choose_spec⟩
    have htuple_indep : ∀ (s r : ℕ) (hr : r = s - 1) (hs1 : 1 ≤ s) (hsd : s ≤ d),
        IsIndependentTileTuple
          (fun j : Fin s ↦ if h : j.1 < r then B ⟨j.1, by omega⟩ else F) := by
      intro s r hr hs1 hsd
      refine ⟨fun j ↦ by dsimp only; split_ifs <;> [exact h0B _; exact h0], fun v hv ↦ ?_⟩
      obtain ⟨idx, hidx_inj, _, hidx_eq⟩ := hextract r (by omega)
        (fun j : Fin r ↦ v ⟨j.1, by omega⟩) fun j ↦ by
          have := hv ⟨j.1, by omega⟩; simpa [j.2] using this
      let S : Finset (Fin m) := Finset.univ.image idx
      have hScard : S.card = r := by
        rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_univ, Fintype.card_fin]
      have hvLast : v ⟨r, by omega⟩ ∈ puncturedTile F := by
        have := hv ⟨r, by omega⟩; simpa using this
      have hli := hli_from_S S (by omega) hvLast
      let α : Fin s → S ⊕ Unit := fun j ↦
        if h : j.1 < r then
          Sum.inl ⟨idx ⟨j.1, h⟩, Finset.mem_image_of_mem idx (Finset.mem_univ _)⟩
        else Sum.inr ()
      have hα_inj : Function.Injective α := fun j₁ j₂ hα ↦ by
        have := j₁.isLt; have := j₂.isLt
        by_cases h₁ : j₁.1 < r <;> by_cases h₂ : j₂.1 < r
        · simp only [α, h₁, h₂, dite_true, Sum.inl.injEq, Subtype.mk.injEq] at hα
          exact Fin.ext (congrArg (fun a : Fin r ↦ a.1) (hidx_inj hα))
        · simp [α, h₁, h₂] at hα
        · simp [α, h₁, h₂] at hα
        · exact Fin.ext (by omega)
      rw [linearIndependent_int_iff_real]
      have hcomp : (fun j q ↦ (v j q : ℝ)) =
          (fun x : S ⊕ Unit ↦ match x with
            | Sum.inl s => (fun q : Fin d ↦ (tVec s.1 q : ℝ))
            | Sum.inr () => (fun q : Fin d ↦ (v ⟨r, by omega⟩ q : ℝ))) ∘ α := by
        ext j q; have := j.isLt
        by_cases hj : j.1 < r
        · simp only [Function.comp_apply, α, hj, dite_true]
          exact congrArg (fun u : Fin d → ℤ ↦ (u q : ℝ)) (hidx_eq ⟨j.1, hj⟩)
        · have hj_eq : j = ⟨r, by omega⟩ := Fin.ext (by dsimp; omega)
          simp [α, hj_eq]
      rw [hcomp]; exact hli.comp α hα_inj
    refine ⟨B, h0B, hcoB, htuple_indep d (d - 1) rfl hd le_rfl,
      ⟨by
        convert htuple_indep (d - 1) (d - 2) (by omega) (by omega) (by omega) using 1
        ext j; by_cases hj : j.1 < d - 2 <;> simp [hj],
        fun v w hv hw hspan i₀ hi₀ ↦ ?_⟩⟩
    by_contra hne_vw
    obtain ⟨idx, hidx_inj, hidx_fst, hidx_eq⟩ := hextract (d - 2) (by omega)
      (fun j : Fin (d - 2) ↦ v ⟨j.1, by omega⟩) fun j ↦ by
        have := hv ⟨j.1, by omega⟩; simpa [j.2] using this
    let S : Finset (Fin m) := Finset.univ.image idx
    have hScard : S.card = d - 2 := by
      rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_univ, Fintype.card_fin]
    have hwi₀ : w i₀ ∈ puncturedTile (B i₀) := by have := hw i₀; simpa [hi₀] using this
    obtain ⟨iw, hiw⟩ := hpuncB i₀ hwi₀
    let tw : Fin m := finProdFinEquiv (i₀, iw)
    have htw_notMem : tw ∉ S := fun hmem ↦ by
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
      have hj_eq : j = ⟨i₀.1, hi₀⟩ := by
        have hf := hidx_fst j; rw [hj] at hf; simp only [tw, Equiv.symm_apply_apply] at hf
        exact Fin.ext hf.symm
      subst hj_eq
      exact hne_vw (((hidx_eq ⟨i₀.1, hi₀⟩).trans (congrArg tVec hj)).trans hiw.symm)
    let S' : Finset (Fin m) := insert tw S
    have hS'card : S'.card = d - 1 := by
      rw [Finset.card_insert_of_notMem htw_notMem, hScard]; omega
    have hvLast : v ⟨d - 2, by omega⟩ ∈ puncturedTile F := by
      have := hv ⟨d - 2, by omega⟩; simpa using this
    let Fvec : S' ⊕ Unit → Fin d → ℝ := fun x ↦ match x with
      | Sum.inl s => (fun r : Fin d ↦ (tVec s.1 r : ℝ))
      | Sum.inr () => (fun r : Fin d ↦ (v ⟨d - 2, by omega⟩ r : ℝ))
    have hli : LinearIndependent ℝ Fvec := hli_from_S S' (by omega) hvLast
    let x₀ : S' ⊕ Unit := Sum.inl ⟨tw, Finset.mem_insert_self tw S⟩
    have hnotSpan : Fvec x₀ ∉ Submodule.span ℝ (Fvec '' (Set.univ \ {x₀})) :=
      hli.notMem_span_image (s := Set.univ \ {x₀}) (fun h ↦ h.2 rfl)
    have hrange_sub : Set.range (fun j : Fin (d - 1) ↦ fun r : Fin d ↦ (v j r : ℝ)) ⊆
        Fvec '' (Set.univ \ {x₀}) := by
      rintro _ ⟨j, rfl⟩; have := j.isLt
      by_cases hj : j.1 < d - 2
      · let s : S' := ⟨idx ⟨j.1, hj⟩,
          Finset.mem_insert_of_mem (Finset.mem_image_of_mem idx (Finset.mem_univ _))⟩
        refine ⟨Sum.inl s, ⟨Set.mem_univ _, fun heq ↦ ?_⟩, ?_⟩
        · have htw_eq : idx ⟨j.1, hj⟩ = tw := by simpa [x₀, s] using heq
          exact htw_notMem (htw_eq ▸ Finset.mem_image_of_mem idx (Finset.mem_univ _))
        · ext r; exact congrArg (fun u : Fin d → ℤ ↦ (u r : ℝ)) (hidx_eq ⟨j.1, hj⟩).symm
      · have hj_eq : j = ⟨d - 2, by omega⟩ := Fin.ext (by dsimp; omega)
        exact ⟨Sum.inr (), ⟨Set.mem_univ _, by simp [x₀]⟩, by simp [Fvec, hj_eq]⟩
    have hw_mem : Fvec x₀ ∈ Submodule.span ℝ (Fvec '' (Set.univ \ {x₀})) := by
      have h1 : Fvec x₀ ∈ Submodule.span ℝ
          (Set.range fun j : Fin (d - 1) ↦ fun r : Fin d ↦ (w j r : ℝ)) :=
        Submodule.subset_span ⟨i₀, by ext r; exact congrArg (fun u : Fin d → ℤ ↦ (u r : ℝ)) hiw⟩
      rw [← hspan] at h1; exact Submodule.span_mono hrange_sub h1
    exact hnotSpan hw_mem
  · have hd1 : d = 1 := by omega
    subst hd1
    refine ⟨Fin.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0, ?_, ?_⟩
    · refine ⟨fun _ ↦ h0, fun v hv ↦ Fintype.linearIndependent_iff.mpr fun c hc j ↦ ?_⟩
      have hj0 : j = 0 := Subsingleton.elim j 0; subst hj0
      rw [Fin.sum_univ_one] at hc
      exact (smul_eq_zero.mp hc).resolve_right (mem_puncturedTile_iff.mp (hv 0)).2
    · refine ⟨⟨fun j ↦ j.elim0, fun _ _ ↦ ?_⟩, fun _ _ _ _ _ i ↦ i.elim0⟩
      have : IsEmpty (Fin (1 - 1)) := inferInstanceAs (IsEmpty (Fin 0))
      exact linearIndependent_empty_type

end BrotherTiles

end Papers.arxiv_2301_11255
