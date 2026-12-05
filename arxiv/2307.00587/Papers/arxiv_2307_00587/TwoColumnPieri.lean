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

public import Papers.arxiv_2307_00587.TwoColumnGarnirCoeff
public import PaperLib.RepresentationTheory.Symmetric.LittlewoodRichardson
public import PaperLib.RepresentationTheory.Symmetric.Branching
public import TauCeti.RepresentationTheory.LinearCharacter.Basic

import PaperLib.RepresentationTheory.Symmetric.Alternating
import TauCeti.RepresentationTheory.CharacterTable.Determined
import TauCeti.RepresentationTheory.Rep.DirectSum.Character
import TauCeti.RepresentationTheory.Symmetric.Specht.AbsoluteIrreducibility
import TauCeti.RepresentationTheory.Symmetric.Specht.Extremes

/-!
# Outer Tensor Induction and Dual Pieri Decomposition for $V_{n,m}$

For integers $m \le n$, this file identifies the two-column column-tabloid representation $V_{n,m}$
with the outer tensor induction $(\mathrm{sgn}_n \times \mathrm{sgn}_m) \uparrow_{S_n \times
S_m}^{S_{n+m}}$ and derives the multiplicity-free dual Pieri decomposition (\ref{freeeq}).

## Main declarations

* `Papers.arxiv_2307_00587.twoColumnIdxDiagram`,
  `Papers.arxiv_2307_00587.twoColumnIdxPartition`: two-column diagram and partition
  $2^i 1^{n+m-2i}$ for $i \le m \le n$.
* `Papers.arxiv_2307_00587.isVerticalStrip_ones_iff`: classification of vertical strips added to
  $(1^n)$ of total size $n + m$.
* `Papers.arxiv_2307_00587.spechtModuleBaseChangeIsoSpechtModule`: isomorphism
  $k \otimes_{\mathbb{Q}} S^\mu_{\mathbb{Q}} \cong S^\mu_k$ over any characteristic-zero field.
* `Papers.arxiv_2307_00587.outerTensorIndSignIsoTwoColumnFDRep`:
  $(\mathrm{sgn}_n \times \mathrm{sgn}_m) \uparrow_{S_n \times S_m}^{S_{n+m}} \cong V_{n,m}$.
* `Papers.arxiv_2307_00587.twoColumnFDRep_nonempty_iso_pieri`,
  `Papers.arxiv_2307_00587.finrank_hom_spechtModule_twoColumnFDRep`: multiplicity-free Pieri
  decomposition `eq:freeeq`.

## Source correspondence

* `Papers.arxiv_2307_00587.outerTensorIndSignIsoTwoColumnFDRep`: outer induction model of
  $V_{n,m}$ in Section 2 of `arXiv:2307.00587`.
* `Papers.arxiv_2307_00587.twoColumnFDRep_nonempty_iso_pieri`: equation `\label{freeeq}` in
  `arXiv:2307.00587`.

## Formalization Notes

* None.
-/

public section

open scoped BigOperators TensorProduct

namespace Papers.arxiv_2307_00587

open CategoryTheory TauCeti

/-! ## Indexed two-column partitions $2^i 1^{n+m-2i}$ and vertical strips -/

/-- The two-column Young diagram $2^i 1^{n+m-2i}$ having column lengths $n + m - i$ and $i$. -/
def twoColumnIdxDiagram (n m i : ℕ) : YoungDiagram :=
  twoColumnDiagram (n + m - i) i

/-- Definitional unfolding of `twoColumnIdxDiagram`. -/
theorem twoColumnIdxDiagram_def (n m i : ℕ) :
    twoColumnIdxDiagram n m i = twoColumnDiagram (n + m - i) i := by rfl

/-- Cardinality of `twoColumnIdxDiagram n m i` when `i ≤ m ≤ n`. -/
theorem card_twoColumnIdxDiagram {n m i : ℕ} (hm : m ≤ n) (hi : i ≤ m) :
    (twoColumnIdxDiagram n m i).card = n + m := by
  have hle : i ≤ n + m - i := by omega
  rw [twoColumnIdxDiagram_def, card_twoColumnDiagram hle]
  omega

/-- The partition $2^i 1^{n+m-2i} \vdash (n + m)$ for $i \le m \le n$. -/
def twoColumnIdxPartition {n m i : ℕ} (hm : m ≤ n) (hi : i ≤ m) : (n + m).Partition :=
  (twoColumnIdxDiagram n m i).toPartition (card_twoColumnIdxDiagram hm hi)

@[simp]
theorem ofPartition_twoColumnIdxPartition {n m i : ℕ} (hm : m ≤ n) (hi : i ≤ m) :
    YoungDiagram.ofPartition (twoColumnIdxPartition hm hi) = twoColumnIdxDiagram n m i :=
  YoungDiagram.ofPartition_toPartition _

/-- At $i = m$, `twoColumnIdxPartition` equals `twoColumnPartition`. -/
theorem twoColumnIdxPartition_eq_twoColumnPartition {n m : ℕ} (hm : m ≤ n) :
    twoColumnIdxPartition hm le_rfl = twoColumnPartition hm := by
  apply YoungDiagram.ofPartition_injective
  simp [twoColumnIdxDiagram]

/-- Distinct indices $i_1, i_2 \le m$ yield distinct partitions `twoColumnIdxPartition`. -/
theorem twoColumnIdxPartition_injective {n m : ℕ} (hm : m ≤ n) {i₁ i₂ : ℕ}
    (h₁ : i₁ ≤ m) (h₂ : i₂ ≤ m)
    (heq : twoColumnIdxPartition hm h₁ = twoColumnIdxPartition hm h₂) : i₁ = i₂ := by
  have hd := congrArg (fun ν : (n + m).Partition ↦ (YoungDiagram.ofPartition ν).colLen 1) heq
  simpa [twoColumnIdxDiagram, colLen_twoColumnDiagram_one (by omega : i₁ ≤ n + m - i₁),
    colLen_twoColumnDiagram_one (by omega : i₂ ≤ n + m - i₂)] using hd

private theorem rowLen_ofPartition_ones {n r : ℕ} :
    (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones n)).rowLen r =
      if r < n then 1 else 0 := by
  set D := YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones n)
  have hle1 : D.rowLen 0 ≤ 1 := YoungDiagram.rowLen_ofPartition_ones_le_one n 0
  have hcol0 : D.colLen 0 = n := by
    rw [YoungDiagram.colLen_zero_ofPartition, TauCeti.Nat.Partition.ones_parts,
      Multiset.card_replicate]
  by_cases hr : r < n
  · rw [ite_eq_left hr]
    apply le_antisymm
    · exact YoungDiagram.rowLen_ofPartition_ones_le_one n r
    · exact Nat.succ_le_of_lt (YoungDiagram.mem_iff_lt_rowLen.mp
        ((YoungDiagram.mem_iff_of_rowLen_le_one hle1).mpr ⟨hcol0 ▸ hr, rfl⟩))
  · rw [ite_eq_right hr]
    exact YoungDiagram.rowLen_eq_zero_of_colLen_le (hcol0 ▸ Nat.le_of_not_lt hr)

private theorem rowLen_twoColumnDiagram {a b r : ℕ} (hb : b ≤ a) :
    (twoColumnDiagram a b).rowLen r = if r < b then 2 else if r < a then 1 else 0 := by
  by_cases hrb : r < b
  · rw [ite_eq_left hrb]
    apply le_antisymm
    · by_contra hlt
      have hmem : (r, 2) ∈ twoColumnDiagram a b :=
        YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.lt_of_not_ge hlt)
      rw [mem_twoColumnDiagram_iff hb] at hmem
      omega
    · exact Nat.succ_le_of_lt (YoungDiagram.mem_iff_lt_rowLen.mp
        ((mem_twoColumnDiagram_iff hb).mpr (Or.inr ⟨hrb, rfl⟩)))
  · rw [ite_eq_right hrb]
    by_cases hra : r < a
    · rw [ite_eq_left hra]
      apply le_antisymm
      · by_contra hlt
        have hmem : (r, 1) ∈ twoColumnDiagram a b :=
          YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.lt_of_not_ge hlt)
        rw [mem_twoColumnDiagram_iff hb] at hmem
        omega
      · exact Nat.succ_le_of_lt (YoungDiagram.mem_iff_lt_rowLen.mp
          ((mem_twoColumnDiagram_iff hb).mpr (Or.inl ⟨hra, rfl⟩)))
    · rw [ite_eq_right hra]
      exact YoungDiagram.rowLen_eq_zero_of_colLen_le
        ((colLen_twoColumnDiagram_zero a b).symm ▸ Nat.le_of_not_lt hra)

/-- The partitions of size `n + m` whose diagram contains `ones n` as a vertical strip are
precisely `twoColumnIdxPartition hm hi` for `i ≤ m`. -/
theorem isVerticalStrip_ones_iff {n m : ℕ} (hm : m ≤ n) (ν : (n + m).Partition) :
    (YoungDiagram.ofPartition ν).IsVerticalStrip
        (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones n)) ↔
      ∃ i, ∃ hi : i ≤ m, ν = twoColumnIdxPartition hm hi := by
  constructor
  · intro hvs
    rw [YoungDiagram.isVerticalStrip_iff] at hvs
    have hrow2 : ∀ r, (YoungDiagram.ofPartition ν).rowLen r ≤ 2 := fun r ↦ by
      have h := (hvs r).2
      rw [rowLen_ofPartition_ones] at h
      split_ifs at h <;> omega
    have hn_le_col0 : n ≤ (YoungDiagram.ofPartition ν).colLen 0 := by
      apply Nat.le_of_not_lt
      intro hlt
      have h1 := (hvs ((YoungDiagram.ofPartition ν).colLen 0)).1
      rw [rowLen_ofPartition_ones, ite_eq_left hlt,
        YoungDiagram.rowLen_eq_zero_of_colLen_le le_rfl] at h1
      omega
    have hcells : (YoungDiagram.ofPartition ν).cells =
        (Finset.range ((YoungDiagram.ofPartition ν).colLen 0) ×ˢ ({0} : Finset ℕ)) ∪
          (Finset.range ((YoungDiagram.ofPartition ν).colLen 1) ×ˢ ({1} : Finset ℕ)) := by
      ext ⟨r, c⟩
      simp only [YoungDiagram.mem_cells, Finset.mem_union, Finset.mem_product, Finset.mem_range,
        Finset.mem_singleton]
      constructor
      · intro hmem
        have hc : c < (YoungDiagram.ofPartition ν).rowLen r :=
          YoungDiagram.mem_iff_lt_rowLen.mp hmem
        have hr2 := hrow2 r
        have hc01 : c = 0 ∨ c = 1 := by omega
        rcases hc01 with rfl | rfl
        · exact Or.inl ⟨YoungDiagram.mem_iff_lt_colLen.mp hmem, rfl⟩
        · exact Or.inr ⟨YoungDiagram.mem_iff_lt_colLen.mp hmem, rfl⟩
      · rintro (⟨hr, rfl⟩ | ⟨hr, rfl⟩)
        · exact YoungDiagram.mem_iff_lt_colLen.mpr hr
        · exact YoungDiagram.mem_iff_lt_colLen.mpr hr
    have hcard_sum : (YoungDiagram.ofPartition ν).card =
        (YoungDiagram.ofPartition ν).colLen 0 + (YoungDiagram.ofPartition ν).colLen 1 := by
      change (YoungDiagram.ofPartition ν).cells.card = _
      rw [hcells, Finset.card_union_of_disjoint]
      · simp
      · rw [Finset.disjoint_left]
        intro x h1 h2
        rcases Finset.mem_product.mp h1 with ⟨_, hx1⟩
        rcases Finset.mem_product.mp h2 with ⟨_, hx2⟩
        simp only [Finset.mem_singleton] at hx1 hx2
        omega
    have hcard_eq : (YoungDiagram.ofPartition ν).card = n + m := YoungDiagram.card_ofPartition ν
    have hi : (YoungDiagram.ofPartition ν).colLen 1 ≤ m := by omega
    have hcol0_eq : (YoungDiagram.ofPartition ν).colLen 0 =
        n + m - (YoungDiagram.ofPartition ν).colLen 1 := by omega
    refine ⟨(YoungDiagram.ofPartition ν).colLen 1, hi, YoungDiagram.ofPartition_injective ?_⟩
    rw [ofPartition_twoColumnIdxPartition hm hi, twoColumnIdxDiagram_def]
    ext ⟨r, c⟩
    rw [hcells, YoungDiagram.mem_cells]
    rw [Finset.mem_union, Finset.mem_product, Finset.mem_product, Finset.mem_range,
      Finset.mem_range, Finset.mem_singleton, Finset.mem_singleton,
      mem_twoColumnDiagram_iff (by omega : (YoungDiagram.ofPartition ν).colLen 1 ≤
        n + m - (YoungDiagram.ofPartition ν).colLen 1), hcol0_eq]
  · rintro ⟨i, hi, rfl⟩
    rw [YoungDiagram.isVerticalStrip_iff]
    intro r
    rw [rowLen_ofPartition_ones, ofPartition_twoColumnIdxPartition, twoColumnIdxDiagram_def,
      rowLen_twoColumnDiagram (by omega : i ≤ n + m - i)]
    by_cases hrn : r < n <;> by_cases hri : r < i <;> by_cases hrnm : r < n + m - i <;>
      simp only [hrn, hri, hrnm, ↓reduceIte] <;> omega

/-! ## Base-change comparison for characteristic-zero Specht modules -/

private noncomputable def spechtBaseChangeEquiv (k : Type*) [Field k] [CharZero k]
    (μ : YoungDiagram) :
    Representation.Equiv
      (Representation.baseChange k (spechtSubrepresentation (R := ℚ) μ).toRepresentation)
      (spechtSubrepresentation (R := k) μ).toRepresentation := by
  let embQ : (spechtSubrepresentation (R := ℚ) μ).toSubmodule →ₗ[ℚ]
      (permutationModule (R := ℚ) (shapePartition μ)).V :=
    (spechtSubrepresentation (R := ℚ) μ).toSubmodule.subtype
  have hembQ_inj : Function.Injective embQ := Submodule.subtype_injective _
  let embK : (k ⊗[ℚ] (spechtSubrepresentation (R := ℚ) μ).toSubmodule) →ₗ[k]
      (k ⊗[ℚ] (permutationModule (R := ℚ) (shapePartition μ)).V) :=
    LinearMap.baseChange k embQ
  have hembK_inj : Function.Injective embK :=
    Module.Flat.lTensor_preserves_injective_linearMap embQ hembQ_inj
  let bQ := permutationModuleBasis (R := ℚ) (shapePartition μ)
  let bK := permutationModuleBasis (R := k) (shapePartition μ)
  let evalK : (k ⊗[ℚ] (permutationModule (R := ℚ) (shapePartition μ)).V) ≃ₗ[k]
      (permutationModule (R := k) (shapePartition μ)).V :=
    (bQ.baseChange k).equiv bK (Equiv.refl _)
  have heval_tmul_single : ∀ (a : k)
      (x : Equiv.Perm (Fin μ.card) ⧸ youngSubgroup (shapePartition μ)),
      evalK (a ⊗ₜ[ℚ] MonoidAlgebra.single x (1 : ℚ)) = a • MonoidAlgebra.single x (1 : k) := by
    intro a x
    have h1 : (a ⊗ₜ[ℚ] MonoidAlgebra.single x (1 : ℚ)) = a • ((bQ.baseChange k) x) := by
      rw [Module.Basis.baseChange_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rfl
    rw [h1, map_smul, Module.Basis.equiv_apply]
    rfl
  have heval_tmul_poly : ∀ (a : k) (t : YoungTableau μ),
      evalK (a ⊗ₜ[ℚ] YoungTableau.polytabloid (R := ℚ) t) =
        a • YoungTableau.polytabloid (R := k) t := by
    intro a t
    simp only [YoungTableau.polytabloid_eq_sum]
    rw [TensorProduct.tmul_sum, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [TensorProduct.tmul_smul, Int.cast_smul_eq_zsmul, map_zsmul, heval_tmul_single,
      ← Int.cast_smul_eq_zsmul (R := k), smul_comm]
  have heval_equiv : ∀ σ : Equiv.Perm (Fin μ.card),
      evalK.toLinearMap ∘ₗ
        (Representation.baseChange k (permutationModule (R := ℚ) (shapePartition μ)).ρ σ) =
        (permutationModule (R := k) (shapePartition μ)).ρ σ ∘ₗ evalK.toLinearMap := by
    intro σ
    apply (bQ.baseChange k).ext
    intro x
    have hL : (bQ.baseChange k) x = 1 ⊗ₜ[ℚ] MonoidAlgebra.single x (1 : ℚ) := by
      rw [Module.Basis.baseChange_apply]; rfl
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hL,
      Representation.baseChange_apply, LinearMap.baseChange_tmul,
      Representation.ofMulAction_single, heval_tmul_single, heval_tmul_single,
      one_smul, one_smul, Representation.ofMulAction_single]
  have hmem_span : ∀ (a : k) (w : (permutationModule (R := ℚ) (shapePartition μ)).V),
      w ∈ (spechtSubrepresentation (R := ℚ) μ).toSubmodule →
      evalK (a ⊗ₜ[ℚ] w) ∈ (spechtSubrepresentation (R := k) μ).toSubmodule := by
    intro a w hw
    rw [spechtSubrepresentation_toSubmodule] at hw ⊢
    induction hw using Submodule.span_induction generalizing a with
    | mem y hy =>
      obtain ⟨t, rfl⟩ := hy
      rw [heval_tmul_poly]
      exact Submodule.smul_mem _ a (by
        rw [← spechtSubrepresentation_toSubmodule]
        exact polytabloid_mem_spechtSubrepresentation t)
    | zero => simp
    | add x y _ _ ihx ihy =>
      rw [TensorProduct.tmul_add, map_add]
      exact Submodule.add_mem _ (ihx a) (ihy a)
    | smul r x _ ihx =>
      rw [← TensorProduct.smul_tmul]
      exact ihx (r • a)
  let mapSpecht : (k ⊗[ℚ] (spechtSubrepresentation (R := ℚ) μ).toSubmodule) →ₗ[k]
      (spechtSubrepresentation (R := k) μ).toSubmodule :=
    (evalK.toLinearMap.comp embK).codRestrict
      (spechtSubrepresentation (R := k) μ).toSubmodule fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul a w => simpa [embK, embQ] using hmem_span a w.1 w.2
      | add z₁ z₂ ih₁ ih₂ => rw [map_add]; exact Submodule.add_mem _ ih₁ ih₂
  have hmap_inj : Function.Injective mapSpecht := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_codRestrict, LinearMap.ker_eq_bot]
    exact evalK.injective.comp hembK_inj
  have hmap_surj : Function.Surjective mapSpecht := by
    intro ⟨w, hw⟩
    rw [spechtSubrepresentation_toSubmodule] at hw
    suffices h : ∃ z : k ⊗[ℚ] (spechtSubrepresentation (R := ℚ) μ).toSubmodule,
        (evalK.toLinearMap.comp embK) z = w by
      obtain ⟨z, hz⟩ := h
      exact ⟨z, Subtype.ext hz⟩
    induction hw using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨t, rfl⟩ := hy
      refine ⟨1 ⊗ₜ[ℚ] ⟨YoungTableau.polytabloid (R := ℚ) t,
        polytabloid_mem_spechtSubrepresentation t⟩, ?_⟩
      change evalK (1 ⊗ₜ[ℚ] YoungTableau.polytabloid (R := ℚ) t) =
        YoungTableau.polytabloid (R := k) t
      rw [heval_tmul_poly, one_smul]
    | zero => exact ⟨0, map_zero _⟩
    | add x y hx hy ihx ihy =>
      obtain ⟨zx, hzx⟩ := ihx (by rwa [spechtSubrepresentation_toSubmodule])
      obtain ⟨zy, hzy⟩ := ihy (by rwa [spechtSubrepresentation_toSubmodule])
      exact ⟨zx + zy, by rw [map_add, hzx, hzy]⟩
    | smul a x hx ihx =>
      obtain ⟨zx, hzx⟩ := ihx (by rwa [spechtSubrepresentation_toSubmodule])
      exact ⟨a • zx, by rw [map_smul, hzx]⟩
  refine { toLinearEquiv := LinearEquiv.ofBijective mapSpecht ⟨hmap_inj, hmap_surj⟩,
           isIntertwining' := fun σ ↦ ?_ }
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul a w =>
    apply Subtype.ext
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      Representation.baseChange_apply, LinearMap.baseChange_tmul]
    have hemb : embK (a ⊗ₜ[ℚ] ((spechtSubrepresentation (R := ℚ) μ).toRepresentation σ w)) =
        (Representation.baseChange k (permutationModule (R := ℚ) (shapePartition μ)).ρ σ)
          (embK (a ⊗ₜ[ℚ] w)) := by
      simp only [embK, embQ, Representation.baseChange_apply, LinearMap.baseChange_tmul]
      rfl
    change evalK (embK (a ⊗ₜ[ℚ]
        ((spechtSubrepresentation (R := ℚ) μ).toRepresentation σ w))) =
      (permutationModule (R := k) (shapePartition μ)).ρ σ
        (evalK (embK (a ⊗ₜ[ℚ] w)))
    rw [hemb]
    exact LinearMap.congr_fun (heval_equiv σ) (embK (a ⊗ₜ[ℚ] w))
  | add z₁ z₂ ih₁ ih₂ =>
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      Representation.baseChange_apply] at ih₁ ih₂ ⊢
    rw [map_add, map_add, map_add, map_add, ih₁, ih₂]

/-- Over any field `k` of characteristic zero, the scalar-extended rational Specht module
`spechtModuleBaseChange k mu` is isomorphic to `spechtModule (R := k) mu` in `FDRep k S_n`. -/
noncomputable def spechtModuleBaseChangeIsoSpechtModule (k : Type*) [Field k] [CharZero k]
    {n : ℕ} (mu : n.Partition) :
    spechtModuleBaseChange k mu ≅ spechtModule (R := k) mu := by
  have heq : spechtModuleBaseChange k mu =
      FDRep.of ((Representation.baseChange k
        (spechtSubrepresentation (R := ℚ) (YoungDiagram.ofPartition mu)).toRepresentation).comp
        (finCongr (YoungDiagram.card_ofPartition mu).symm).permCongrHom.toMonoidHom) := by
    rw [spechtModuleBaseChange_def, FDRep.of_ρ', Representation.baseChange_comp]
  refine eqToIso heq ≪≫ LinearEquiv.toFDRepIso
    (spechtBaseChangeEquiv k (YoungDiagram.ofPartition mu)).toLinearEquiv fun σ x ↦
    LinearMap.congr_fun
      ((spechtBaseChangeEquiv k (YoungDiagram.ofPartition mu)).isIntertwining'
        ((finCongr (YoungDiagram.card_ofPartition mu).symm).permCongr σ)) x

/-- Over any field `k` of characteristic zero, the character of `spechtModule (R := k) mu` equals
`spechtChar mu` cast into `k`. -/
theorem character_spechtModule_charZero (k : Type*) [Field k] [CharZero k] {n : ℕ}
    (mu : n.Partition) (σ : Equiv.Perm (Fin n)) :
    (spechtModule (R := k) mu).character σ = (spechtChar mu σ : k) := by
  have hchar : (spechtModuleBaseChange k mu).character σ =
      (spechtModule (R := k) mu).character σ := by
    rw [← FDRep.character_ρ, ← FDRep.character_ρ]
    exact congrFun
      (Representation.char_iso (FDRep.isoToEquiv (spechtModuleBaseChangeIsoSpechtModule k mu))) σ
  rw [← hchar, character_spechtModuleBaseChange]

/-- Over any characteristic-zero field `k`, `Hom(S^mu_k, S^nu_k)` has dimension `1` if `mu = nu`
and `0` otherwise. -/
theorem finrank_hom_spechtModule_charZero (k : Type*) [Field k] [CharZero k] {n : ℕ}
    (mu nu : n.Partition) :
    Module.finrank k (spechtModule (R := k) mu ⟶ spechtModule (R := k) nu) =
      if mu = nu then 1 else 0 := by
  rw [← (Linear.homCongr k (spechtModuleBaseChangeIsoSpechtModule k mu)
      (spechtModuleBaseChangeIsoSpechtModule k nu)).finrank_eq]
  rw [(FDRep.forget₂HomLinearEquiv (spechtModuleBaseChange k mu)
      (spechtModuleBaseChange k nu)).symm.finrank_eq]
  change Module.finrank k
    ((forget₂ (FDRep k _) (Rep k _)).obj (spechtModuleBaseChange k mu) ⟶
      (forget₂ (FDRep k _) (Rep k _)).obj (spechtModuleBaseChange k nu)) = _
  rw [(Rep.homLinearEquiv _ _).finrank_eq, spechtModuleBaseChange_def, spechtModuleBaseChange_def]
  change Module.finrank k (Representation.IntertwiningMap
      (Representation.baseChange k (spechtModule (R := ℚ) mu).ρ)
      (Representation.baseChange k (spechtModule (R := ℚ) nu).ρ)) = _
  rw [Representation.finrank_intertwiningMap_baseChange]
  have hq : Module.finrank ℚ (Representation.IntertwiningMap
      (spechtModule (R := ℚ) mu).ρ (spechtModule (R := ℚ) nu).ρ) =
      Module.finrank ℚ (spechtModule (R := ℚ) mu ⟶ spechtModule (R := ℚ) nu) := by
    rw [(FDRep.forget₂HomLinearEquiv (spechtModule (R := ℚ) mu)
        (spechtModule (R := ℚ) nu)).symm.finrank_eq, (Rep.homLinearEquiv _ _).finrank_eq]
    rfl
  rw [hq, TauCeti.finrank_hom_spechtModule]

/-- Over any field `k` of characteristic zero, `spechtModule (R := k) mu` is irreducible. -/
theorem isIrreducible_spechtModule (k : Type*) [Field k] [CharZero k] {n : ℕ}
    (mu : n.Partition) :
    Representation.IsIrreducible (spechtModule (R := k) mu).ρ := by
  refine Representation.isIrreducible_of_finrank_intertwiningMap_self_eq_one ?_
  have h1 := finrank_hom_spechtModule_charZero k mu mu
  simp only [↓reduceIte] at h1
  rw [← h1, (FDRep.forget₂HomLinearEquiv (spechtModule (R := k) mu)
      (spechtModule (R := k) mu)).symm.finrank_eq, (Rep.homLinearEquiv _ _).finrank_eq]
  rfl

/-! ## Outer tensor induction model of $V_{n,m}$ and Pieri decomposition -/

/-- The representation $V_{n,m}$ viewed as an `FDRep k (Equiv.Perm (Fin (n + m)))` with
underlying space `twoColumnTabloidSpace k n m`. -/
noncomputable def twoColumnFDRep (k : Type*) [Field k] {n m : ℕ} (hm : m ≤ n) :
    FDRep k (Equiv.Perm (Fin (n + m))) :=
  FDRep.of ((twoColumnTabloidRep k n m).comp
    (twoColumnCardEquiv hm).symm.permCongrHom.toMonoidHom)

/-- Definitional unfolding of `twoColumnFDRep`. -/
theorem twoColumnFDRep_def (k : Type*) [Field k] {n m : ℕ} (hm : m ≤ n) :
    twoColumnFDRep k hm = FDRep.of ((twoColumnTabloidRep k n m).comp
      (twoColumnCardEquiv hm).symm.permCongrHom.toMonoidHom) := by rfl

private theorem twoColumnCardEquiv_eq_finCongr {n m : ℕ} (hm : m ≤ n) :
    twoColumnCardEquiv hm = finCongr (card_twoColumnDiagram hm) := by
  ext x
  simp

private noncomputable def columnTabloidRepCongr (k : Type*) [CommRing k] {N : ℕ}
    {D E : YoungDiagram} (h : D = E) (hD : N = D.card) (hE : N = E.card) :
    Representation.Equiv
      ((SymmetricGroup.columnTabloidRep k D).comp (finCongr hD).permCongrHom.toMonoidHom)
      ((SymmetricGroup.columnTabloidRep k E).comp (finCongr hE).permCongrHom.toMonoidHom) := by
  subst h
  exact .refl _

/-- Isomorphism in `FDRep k (Equiv.Perm (Fin (n + m)))` between `twoColumnFDRep k hm` and the
partition-indexed module `twoColumnTabloidModule k hm`. -/
noncomputable def twoColumnFDRepIsoModule (k : Type*) [Field k] {n m : ℕ} (hm : m ≤ n) :
    twoColumnFDRep k hm ≅ twoColumnTabloidModule k hm := by
  have heq := columnTabloidRepCongr k (ofPartition_twoColumnPartition hm).symm
    (card_twoColumnDiagram hm).symm (YoungDiagram.card_ofPartition (twoColumnPartition hm)).symm
  refine LinearEquiv.toFDRepIso heq.toLinearEquiv fun g x ↦ ?_
  have hsymm : (twoColumnCardEquiv hm).symm = finCongr (card_twoColumnDiagram hm).symm := by
    rw [twoColumnCardEquiv_eq_finCongr hm, finCongr_symm]
  change heq.toLinearEquiv (((twoColumnTabloidRep k n m).comp
    (twoColumnCardEquiv hm).symm.permCongrHom.toMonoidHom) g x) =
    ((twoColumnTabloidModule k hm).ρ g) (heq.toLinearEquiv x)
  rw [hsymm]
  exact LinearMap.congr_fun (heq.isIntertwining' g) x

private noncomputable def outerSignBlockSubgroupRep (k : Type*) [Field k] (n m : ℕ) :
    FDRep k (Equiv.Perm.finBlockSubgroup n m) :=
  FDRep.of ((Representation.externalTensor
    (Representation.ofLinearCharacter (signLinearCharacter k (Fin n)))
    (Representation.ofLinearCharacter (signLinearCharacter k (Fin m)))).comp
      (Equiv.Perm.finSumPermRangeEquiv n m).symm.toMonoidHom)

private theorem exists_perm_image_eq {N n : ℕ} (S₀ S : Finset (Fin N)) (h₀ : S₀.card = n)
    (hS : S.card = n) : ∃ π : Equiv.Perm (Fin N), S₀.image π = S := by
  classical
  have hcard : S₀.card = S.card := h₀.trans hS.symm
  let e₁ : ↥S₀ ≃ ↥S := (S₀.equivFinOfCardEq h₀).trans (S.equivFinOfCardEq hS).symm
  have hcomp_card : Fintype.card ↥(S₀ᶜ : Finset (Fin N)) =
      Fintype.card ↥(Sᶜ : Finset (Fin N)) := by
    simp only [Fintype.card_coe, Finset.card_compl, Fintype.card_fin, hcard]
  let e₂ : ↥(S₀ᶜ : Finset (Fin N)) ≃ ↥(Sᶜ : Finset (Fin N)) :=
    Fintype.equivOfCardEq hcomp_card
  let π : Equiv.Perm (Fin N) :=
    { toFun := fun x ↦ if hx : x ∈ S₀ then (e₁ ⟨x, hx⟩).1 else (e₂ ⟨x, by simp [hx]⟩).1
      invFun := fun y ↦
        if hy : y ∈ S then (e₁.symm ⟨y, hy⟩).1 else (e₂.symm ⟨y, by simp [hy]⟩).1
      left_inv := fun x ↦ by
        by_cases hx : x ∈ S₀
        · have he1 : (e₁ ⟨x, hx⟩).1 ∈ S := (e₁ ⟨x, hx⟩).2
          simp [hx, he1]
        · have he2 : (e₂ ⟨x, by simp [hx]⟩).1 ∈ (Sᶜ : Finset (Fin N)) :=
            (e₂ ⟨x, by simp [hx]⟩).2
          have hnotS : (e₂ ⟨x, by simp [hx]⟩).1 ∉ S := Finset.mem_compl.mp he2
          simp [hx, hnotS]
      right_inv := fun y ↦ by
        by_cases hy : y ∈ S
        · have he1 : (e₁.symm ⟨y, hy⟩).1 ∈ S₀ := (e₁.symm ⟨y, hy⟩).2
          simp [hy, he1]
        · have he2 : (e₂.symm ⟨y, by simp [hy]⟩).1 ∈ (S₀ᶜ : Finset (Fin N)) :=
            (e₂.symm ⟨y, by simp [hy]⟩).2
          have hnotS0 : (e₂.symm ⟨y, by simp [hy]⟩).1 ∉ S₀ := Finset.mem_compl.mp he2
          simp [hy, hnotS0] }
  refine ⟨π, ?_⟩
  ext y
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simp only [π, Equiv.coe_fn_mk, hx, ↓reduceDIte]
    exact (e₁ ⟨x, hx⟩).2
  · intro hy
    refine ⟨(e₁.symm ⟨y, hy⟩).1, (e₁.symm ⟨y, hy⟩).2, ?_⟩
    have hx : (e₁.symm ⟨y, hy⟩).1 ∈ S₀ := (e₁.symm ⟨y, hy⟩).2
    simp [π, hx]

private theorem index_finBlockSubgroup (n m : ℕ) :
    (Equiv.Perm.finBlockSubgroup n m).index = Nat.choose (n + m) n := by
  have hmul := (Equiv.Perm.finBlockSubgroup n m).index_mul_card
  rw [Equiv.Perm.natCard_finBlockSubgroup, Nat.card_eq_fintype_card, Fintype.card_perm,
    Fintype.card_fin] at hmul
  have hch := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right n m)
  rw [Nat.add_sub_cancel_left] at hch
  have hpos : 0 < n.factorial * m.factorial := mul_pos n.factorial_pos m.factorial_pos
  have hmul' : (Equiv.Perm.finBlockSubgroup n m).index * (n.factorial * m.factorial) =
      Nat.choose (n + m) n * (n.factorial * m.factorial) := by
    rw [hmul, ← hch, mul_assoc]
  exact Nat.eq_of_mul_eq_mul_right hpos hmul'

private theorem relabel_colZeroSubset_eq_smul (k : Type*) [CommRing k] {n m : ℕ} (hm : m ≤ n)
    (π : Equiv.Perm (Fin (n + m))) (S₀ S : {S : Finset (Fin (n + m)) // S.card = n})
    (himg : S₀.1.image π = S.1) :
    ((twoColumnTabloidRep k n m).comp (twoColumnCardEquiv hm).symm.permCongrHom.toMonoidHom)
        π (vBasisVec k hm S₀) =
      ((Equiv.Perm.sign
        (YoungTableau.relabel ((twoColumnCardEquiv hm).symm.permCongr π)
          (twoColumnTableau hm S₀.1 S₀.2)).colSortPerm : ℤ) : k) • vBasisVec k hm S := by
  set β := (twoColumnCardEquiv hm).symm.permCongr π
  set u := YoungTableau.relabel β (twoColumnTableau hm S₀.1 S₀.2)
  rw [vBasisVec_def]
  change SymmetricGroup.columnTabloidRep k (twoColumnDiagram n m) β
      (SymmetricGroup.columnTabloid k (twoColumnTableau hm S₀.1 S₀.2)) = _
  rw [SymmetricGroup.columnTabloidRep_apply_columnTabloid]
  have hcol : colZeroSubset hm u = S.1 := by
    rw [← himg]
    ext y
    rw [mem_colZeroSubset_iff, Finset.mem_image]
    constructor
    · intro hc
      have hcu : YoungTableau.colIndex (twoColumnTableau hm S₀.1 S₀.2)
          (β⁻¹ ((twoColumnCardEquiv hm).symm y)) = 0 := by
        simpa [u, YoungTableau.colIndex_relabel] using hc
      have hx0 : π⁻¹ y ∈ S₀.1 := by
        rw [← colZeroSubset_twoColumnTableau hm S₀.1 S₀.2, mem_colZeroSubset_iff]
        convert hcu using 2
        change (twoColumnCardEquiv hm).symm (π⁻¹ y) =
          (((twoColumnCardEquiv hm).symm.permCongr π).symm) ((twoColumnCardEquiv hm).symm y)
        exact (Equiv.eq_symm_apply _).mpr (by simp [Equiv.permCongr_apply])
      exact ⟨π⁻¹ y, hx0, by simp⟩
    · rintro ⟨x, hx, rfl⟩
      rw [← colZeroSubset_twoColumnTableau hm S₀.1 S₀.2, mem_colZeroSubset_iff] at hx
      have hx' : YoungTableau.colIndex (twoColumnTableau hm S₀.1 S₀.2)
          (β⁻¹ ((twoColumnCardEquiv hm).symm (π x))) = 0 := by
        convert hx using 2
        change (((twoColumnCardEquiv hm).symm.permCongr π).symm)
            ((twoColumnCardEquiv hm).symm (π x)) = (twoColumnCardEquiv hm).symm x
        exact (Equiv.symm_apply_eq _).mpr (by simp [Equiv.permCongr_apply])
      simpa [u, YoungTableau.colIndex_relabel] using hx'
  have hsort : YoungTableau.sortCol u = twoColumnTableau hm S.1 S.2 := by
    rw [← twoColumnTableau_colZeroSubset hm (YoungTableau.sortCol_isColumnStrict u)]
    have hs : colZeroSubset hm (YoungTableau.sortCol u) = S.1 :=
      (colZeroSubset_sortCol hm u).trans hcol
    congr 1
  rw [SymmetricGroup.columnTabloid_eq_sign_smul_sortCol k u, hsort, vBasisVec_def]

/-- Over any field `k`, $(\mathrm{sgn}_n \times \mathrm{sgn}_m) \uparrow_{S_n \times
S_m}^{S_{n+m}}$ is isomorphic in `FDRep k (Equiv.Perm (Fin (n + m)))` to `twoColumnFDRep k hm`. -/
noncomputable def outerTensorIndSignIsoTwoColumnFDRep (k : Type*) [Field k] {n m : ℕ}
    (hm : m ≤ n) :
    FDRep.outerTensorInd
        (FDRep.ofLinearCharacter (signLinearCharacter k (Fin n)))
        (FDRep.ofLinearCharacter (signLinearCharacter k (Fin m))) ≅
      twoColumnFDRep k hm := by
  classical
  rw [FDRep.outerTensorInd_def, FDRep.ofLinearCharacter_def, FDRep.ofLinearCharacter_def]
  let A := outerSignBlockSubgroupRep k n m
  let ρA : Representation k (Equiv.Perm.finBlockSubgroup n m) (k ⊗[k] k) :=
    (Representation.externalTensor
      (Representation.ofLinearCharacter (signLinearCharacter k (Fin n)))
      (Representation.ofLinearCharacter (signLinearCharacter k (Fin m)))).comp
        (Equiv.Perm.finSumPermRangeEquiv n m).symm.toMonoidHom
  let ρV : Representation k (Equiv.Perm (Fin (n + m))) (twoColumnTabloidSpace k n m) :=
    (twoColumnTabloidRep k n m).comp (twoColumnCardEquiv hm).symm.permCongrHom.toMonoidHom
  let S₀ : Finset (Fin (n + m)) := Finset.univ.image (Fin.castAdd m)
  have hS₀ : S₀.card = n := by
    rw [Finset.card_image_of_injective _ (Fin.castAdd_injective n m), Finset.card_univ,
      Fintype.card_fin]
  let S₀_sub : {S : Finset (Fin (n + m)) // S.card = n} := ⟨S₀, hS₀⟩
  let v₀ : twoColumnTabloidSpace k n m := vBasisVec k hm S₀_sub
  let fLin : (k ⊗[k] k) →ₗ[k] twoColumnTabloidSpace k n m :=
    (LinearMap.toSpanSingleton k (twoColumnTabloidSpace k n m) v₀).comp
      (TensorProduct.lid k k).toLinearMap
  have hfLin_tmul : ∀ a b : k, fLin (a ⊗ₜ[k] b) = (a * b) • v₀ := fun a b ↦ by
    simp [fLin]
  have hfLin_equiv : ∀ (h : Equiv.Perm.finBlockSubgroup n m) (x : k ⊗[k] k),
      fLin (ρA h x) = ρV (h : Equiv.Perm (Fin (n + m))) (fLin x) := by
    intro h x
    induction x using TensorProduct.inductionOn with
    | add x₁ x₂ ih₁ ih₂ =>
      rw [map_add, map_add, map_add, map_add]
      exact congrArg₂ (· + ·) ih₁ ih₂
    | tmul a b =>
      rcases (Equiv.Perm.mem_finBlockSubgroup_iff).mp h.2 with ⟨⟨σ, τ⟩, hστ⟩
      have hpair : (Equiv.Perm.finSumPermRangeEquiv n m).symm h = (σ, τ) := by
        have hsub : h = ⟨Equiv.Perm.finSumPerm σ τ, hστ ▸ h.2⟩ := Subtype.ext hστ.symm
        rw [hsub]
        exact Equiv.Perm.finSumPermRangeEquiv_symm_apply_finSumPerm n m σ τ _
      have hL : fLin (ρA h (a ⊗ₜ[k] b)) =
          (((Equiv.Perm.sign σ : ℤ) : k) * ((Equiv.Perm.sign τ : ℤ) : k) * (a * b)) • v₀ := by
        change fLin (((Representation.externalTensor
          (Representation.ofLinearCharacter (signLinearCharacter k (Fin n)))
          (Representation.ofLinearCharacter (signLinearCharacter k (Fin m))))
            ((Equiv.Perm.finSumPermRangeEquiv n m).symm h)) (a ⊗ₜ[k] b)) = _
        rw [hpair, Representation.externalTensor_apply, TensorProduct.map_tmul,
          Representation.ofLinearCharacter_apply, Representation.ofLinearCharacter_apply,
          hfLin_tmul, coe_signLinearCharacter_apply, coe_signLinearCharacter_apply]
        congr 1
        ring
      have hβ : ((twoColumnCardEquiv hm).symm.permCongr (h : Equiv.Perm (Fin (n + m)))) ∈
          YoungTableau.colSubgroup (twoColumnTableau hm S₀ hS₀) := by
        rw [YoungTableau.mem_colSubgroup]
        intro z
        set β := (twoColumnCardEquiv hm).symm.permCongr (h : Equiv.Perm (Fin (n + m)))
        have heq_iff : ∀ w : Fin (twoColumnDiagram n m).card,
            YoungTableau.colIndex (twoColumnTableau hm S₀ hS₀) w = 0 ↔
              twoColumnCardEquiv hm w ∈ S₀ := fun w ↦ by
          have hw := mem_colZeroSubset_iff hm (twoColumnTableau hm S₀ hS₀)
            (twoColumnCardEquiv hm w)
          rw [colZeroSubset_twoColumnTableau hm S₀ hS₀, Equiv.symm_apply_apply] at hw
          exact hw.symm
        have htwo : ∀ w, YoungTableau.colIndex (twoColumnTableau hm S₀ hS₀) w = 0 ∨
            YoungTableau.colIndex (twoColumnTableau hm S₀ hS₀) w = 1 := fun w ↦ by
          rcases (mem_twoColumnDiagram_iff hm).mp
              (YoungTableau.rowIndex_colIndex_mem (twoColumnTableau hm S₀ hS₀) w) with hc | hc
          · exact Or.inl hc.2
          · exact Or.inr hc.2
        have hmem_S0 : twoColumnCardEquiv hm (β z) ∈ S₀ ↔ twoColumnCardEquiv hm z ∈ S₀ := by
          have hbx : twoColumnCardEquiv hm (β z) =
              Equiv.Perm.finSumPerm σ τ (twoColumnCardEquiv hm z) := by
            simp [β, Equiv.permCongr_apply, ← hστ]
          rw [hbx]
          obtain ⟨y | y, hy⟩ := finSumFinEquiv.surjective (twoColumnCardEquiv hm z)
          · rw [← hy, finSumFinEquiv_apply_left, Equiv.Perm.finSumPerm_apply_castAdd]
            simp [S₀]
          · rw [← hy, finSumFinEquiv_apply_right, Equiv.Perm.finSumPerm_apply_natAdd]
            simp only [S₀, Finset.mem_image, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨i, hi⟩; exfalso; have := congrArg Fin.val hi; simp at this; omega
            · rintro ⟨i, hi⟩; exfalso; have := congrArg Fin.val hi; simp at this; omega
        rcases htwo z with hz0 | hz1 <;> rcases htwo (β z) with hbz0 | hbz1
        · rw [hz0, hbz0]
        · exfalso
          have h1 : twoColumnCardEquiv hm z ∈ S₀ := (heq_iff z).mp hz0
          have h2 : twoColumnCardEquiv hm (β z) ∉ S₀ := by rw [← heq_iff]; omega
          exact h2 (hmem_S0.mpr h1)
        · exfalso
          have h1 : twoColumnCardEquiv hm z ∉ S₀ := by rw [← heq_iff]; omega
          have h2 : twoColumnCardEquiv hm (β z) ∈ S₀ := (heq_iff (β z)).mp hbz0
          exact h1 (hmem_S0.mp h2)
        · rw [hz1, hbz1]
      have hsign_β : ((Equiv.Perm.sign
          ((twoColumnCardEquiv hm).symm.permCongr (h : Equiv.Perm (Fin (n + m)))) : ℤ) : k) =
          ((Equiv.Perm.sign σ : ℤ) : k) * ((Equiv.Perm.sign τ : ℤ) : k) := by
        rw [Equiv.Perm.sign_permCongr, ← hστ, Equiv.Perm.sign_finSumPerm, Units.val_mul,
          Int.cast_mul]
      have hR : ρV (h : Equiv.Perm (Fin (n + m))) (fLin (a ⊗ₜ[k] b)) =
          (((Equiv.Perm.sign σ : ℤ) : k) * ((Equiv.Perm.sign τ : ℤ) : k) * (a * b)) • v₀ := by
        rw [hfLin_tmul, map_smul]
        have hv : ρV (h : Equiv.Perm (Fin (n + m))) v₀ =
            (((Equiv.Perm.sign σ : ℤ) : k) * ((Equiv.Perm.sign τ : ℤ) : k)) • v₀ := by
          dsimp only [v₀]
          rw [vBasisVec_def]
          change SymmetricGroup.columnTabloidRep k (twoColumnDiagram n m)
              ((twoColumnCardEquiv hm).symm.permCongr (h : Equiv.Perm (Fin (n + m))))
              (SymmetricGroup.columnTabloid k (twoColumnTableau hm S₀ hS₀)) = _
          rw [SymmetricGroup.columnTabloidRep_apply_columnTabloid,
            SymmetricGroup.columnTabloid_relabel_of_mem_colSubgroup k hβ, hsign_β]
        rw [hv, smul_smul, mul_comm (a * b)]
      exact hL.trans hR.symm
  let fResRep : (forget₂ (FDRep k _) (Rep k _)).obj A ⟶
      (Rep.resFunctor (Equiv.Perm.finBlockSubgroup n m).subtype).obj
        ((forget₂ (FDRep k _) (Rep k _)).obj (twoColumnFDRep k hm)) :=
    Rep.ofHom ⟨fLin, fun h ↦ LinearMap.ext fun x ↦ hfLin_equiv h x⟩
  let fIndRep := (Rep.indResHomEquiv.{0, _, 0, 0}
    (Equiv.Perm.finBlockSubgroup n m).subtype _ _).symm fResRep
  let fRep : (forget₂ (FDRep k _) (Rep k _)).obj (indFDRep A) ⟶
      (forget₂ (FDRep k _) (Rep k _)).obj (twoColumnFDRep k hm) :=
    (Rep.mkIso (indFDRepForgetEquiv A)).hom ≫ fIndRep
  let f : indFDRep A ⟶ twoColumnFDRep k hm :=
    FDRep.forget₂HomLinearEquiv _ _ fRep
  let fLinMap : ↑(indFDRep A).V →ₗ[k] twoColumnTabloidSpace k n m := f.hom.hom.hom
  have hv0_mem : v₀ ∈ LinearMap.range fLinMap := by
    let u₀ : ↑((forget₂ (FDRep k (Equiv.Perm.finBlockSubgroup n m))
        (Rep.{_, _, 0} k (Equiv.Perm.finBlockSubgroup n m))).obj A) :=
      show k ⊗[k] k from (1 : k) ⊗ₜ[k] (1 : k)
    refine ⟨(indFDRepForgetEquiv A).symm (Representation.IndV.mk _ _ 1 u₀), ?_⟩
    have hff : fLinMap ((indFDRepForgetEquiv A).symm (Representation.IndV.mk _ _ 1 u₀)) =
        fRep.hom ((indFDRepForgetEquiv A).symm (Representation.IndV.mk _ _ 1 u₀)) :=
      FDRep.forget₂HomLinearEquiv_apply _ _ fRep _
    rw [hff]
    change fIndRep.hom ((indFDRepForgetEquiv A)
      ((indFDRepForgetEquiv A).symm (Representation.IndV.mk _ _ 1 u₀))) = v₀
    rw [Representation.Equiv.apply_symm_apply]
    have heq := congrArg (fun m ↦ m.hom u₀)
      ((Rep.indResHomEquiv.{0, _, 0, 0}
        (Equiv.Perm.finBlockSubgroup n m).subtype _ _).apply_symm_apply fResRep)
    change fIndRep.hom (Representation.IndV.mk _ _ 1 u₀) = fResRep.hom u₀ at heq
    rw [heq]
    change fLin ((1 : k) ⊗ₜ[k] (1 : k)) = v₀
    rw [hfLin_tmul, mul_one, one_smul]
  have hsurj : Function.Surjective f.hom.hom.hom := by
    change Function.Surjective fLinMap
    rw [← LinearMap.range_eq_top, eq_top_iff, ← (vBasis k hm).span_eq, Submodule.span_le]
    rintro _ ⟨S, rfl⟩
    rw [vBasis_apply, SetLike.mem_coe]
    obtain ⟨π, hπ⟩ := exists_perm_image_eq S₀ S.1 hS₀ S.2
    obtain ⟨x₀, hx₀⟩ := hv0_mem
    have hact := relabel_colZeroSubset_eq_smul k hm π S₀_sub S hπ
    set sgn : k := ((Equiv.Perm.sign (YoungTableau.relabel
      ((twoColumnCardEquiv hm).symm.permCongr π)
      (twoColumnTableau hm S₀_sub.1 S₀_sub.2)).colSortPerm : ℤ) : k)
    have hsgn_sq : sgn * sgn = 1 := by
      dsimp only [sgn]
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
    have hcomm := LinearMap.congr_fun (FDRep.hom_hom_hom_comm f π) x₀
    change fLinMap ((indFDRep A).ρ π x₀) = ρV π (fLinMap x₀) at hcomm
    rw [hx₀] at hcomm
    change _ = ((twoColumnTabloidRep k n m).comp
      (twoColumnCardEquiv hm).symm.permCongrHom.toMonoidHom) π v₀ at hcomm
    rw [hact] at hcomm
    have hmem : sgn • vBasisVec k hm S ∈ LinearMap.range fLinMap :=
      ⟨(indFDRep A).ρ π x₀, hcomm⟩
    have hmem2 := (LinearMap.range fLinMap).smul_mem sgn hmem
    rwa [smul_smul, hsgn_sq, one_smul] at hmem2
  have hdim_eq : Module.finrank k (indFDRep A) = Module.finrank k (twoColumnFDRep k hm) := by
    rw [TauCeti.finrank_indFDRep, index_finBlockSubgroup]
    have hA : Module.finrank k A = 1 := by
      change Module.finrank k (k ⊗[k] k) = 1
      rw [Module.finrank_tensorProduct, Module.finrank_self, mul_one]
    rw [hA, mul_one]
    exact (finrank_twoColumnTabloidSpace k hm).symm
  have hbij : Function.Bijective f.hom.hom.hom :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mpr hsurj, hsurj⟩
  exact LinearEquiv.toFDRepIso (LinearEquiv.ofBijective f.hom.hom.hom hbij) fun g x ↦
    LinearMap.congr_fun (FDRep.hom_hom_hom_comm f g) x

/-- Isomorphism in `FDRep k (Equiv.Perm (Fin (n + m)))` between `outerTensorInd sgn_n sgn_m` and
`twoColumnTabloidModule k hm`. -/
noncomputable def outerTensorIndSignIsoTwoColumnModule (k : Type*) [Field k] {n m : ℕ}
    (hm : m ≤ n) :
    FDRep.outerTensorInd
        (FDRep.ofLinearCharacter (signLinearCharacter k (Fin n)))
        (FDRep.ofLinearCharacter (signLinearCharacter k (Fin m))) ≅
      twoColumnTabloidModule k hm :=
  outerTensorIndSignIsoTwoColumnFDRep k hm ≪≫ twoColumnFDRepIsoModule k hm

/-- The multiplicity-free Pieri sum $\bigoplus_{i=0}^m S^{2^i 1^{n+m-2i}}_k$. -/
noncomputable def twoColumnPieriSum (k : Type*) [Field k] {n m : ℕ} (hm : m ≤ n) :
    FDRep k (Equiv.Perm (Fin (n + m))) :=
  FDRep.of (Representation.directSum fun i : Fin (m + 1) ↦
    (spechtModule (R := k) (twoColumnIdxPartition hm (Nat.lt_succ_iff.mp i.2))).ρ)

/-- The character of $V_{n,m}$ equals the sum of the Specht characters $\chi^{2^i 1^{n+m-2i}}$
for $0 \le i \le m$. -/
theorem character_twoColumnFDRep (k : Type*) [Field k] [CharZero k] {n m : ℕ} (hm : m ≤ n)
    (π : Equiv.Perm (Fin (n + m))) :
    (twoColumnFDRep k hm).character π =
      ∑ i : Fin (m + 1),
        (spechtModule (R := k)
          (twoColumnIdxPartition hm (Nat.lt_succ_iff.mp i.2))).character π := by
  have hchar_eq : (FDRep.outerTensorInd
      (FDRep.ofLinearCharacter (signLinearCharacter k (Fin n)))
      (FDRep.ofLinearCharacter (signLinearCharacter k (Fin m)))).character =
      (twoColumnFDRep k hm).character := by
    ext g
    rw [← FDRep.character_ρ, ← FDRep.character_ρ]
    exact congrFun
      (Representation.char_iso (FDRep.isoToEquiv (outerTensorIndSignIsoTwoColumnFDRep k hm))) g
  rw [← congrFun hchar_eq π, FDRep.character_outerTensorInd]
  have hchar_ones : ∀ a : ℕ,
      ClassFunction.ofFDRep (FDRep.ofLinearCharacter (signLinearCharacter k (Fin a))) =
        ClassFunction.map (Int.castRingHom k)
          (FDRep.intClassFunction (spechtModule (R := ℚ) (TauCeti.Nat.Partition.ones a))) := by
    intro a
    ext σ
    rw [ClassFunction.ofFDRep_apply, FDRep.char_ofLinearCharacter,
      coe_signLinearCharacter_apply, ClassFunction.map_apply,
      FDRep.intClassFunction_apply, ← spechtChar_def, spechtChar_ones, eq_intCast]
  rw [hchar_ones n, hchar_ones m, ← ClassFunction.map_outerIndProd, ClassFunction.map_apply,
    eq_intCast, TauCeti.outerIndProd_spechtChar_ones_eq_sum (TauCeti.Nat.Partition.ones n) π,
    Int.cast_sum]
  let e : {nu : (n + m).Partition //
      (YoungDiagram.ofPartition nu).IsVerticalStrip
        (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones n))} ≃ Fin (m + 1) :=
    { toFun := fun ν ↦
        ⟨Classical.choose ((isVerticalStrip_ones_iff hm ν.1).mp ν.2),
         Nat.lt_succ_of_le
           (Classical.choose (Classical.choose_spec ((isVerticalStrip_ones_iff hm ν.1).mp ν.2)))⟩
      invFun := fun i ↦
        ⟨twoColumnIdxPartition hm (Nat.lt_succ_iff.mp i.2),
         (isVerticalStrip_ones_iff hm _).mpr ⟨i.1, Nat.lt_succ_iff.mp i.2, rfl⟩⟩
      left_inv := fun ⟨ν, hν⟩ ↦ Subtype.ext <| by
        exact (Classical.choose_spec (Classical.choose_spec
          ((isVerticalStrip_ones_iff hm ν).mp hν))).symm
      right_inv := fun ⟨i, hi⟩ ↦ Fin.ext <| by
        apply twoColumnIdxPartition_injective hm _ (Nat.lt_succ_iff.mp hi)
        exact (Classical.choose_spec (Classical.choose_spec
          ((isVerticalStrip_ones_iff hm (twoColumnIdxPartition hm (Nat.lt_succ_iff.mp hi))).mp
            ((isVerticalStrip_ones_iff hm _).mpr ⟨i, Nat.lt_succ_iff.mp hi, rfl⟩)))).symm }
  refine Fintype.sum_equiv e _ _ fun ⟨ν, hν⟩ ↦ ?_
  have hν_eq : ν = twoColumnIdxPartition hm (Nat.lt_succ_iff.mp (e ⟨ν, hν⟩).2) :=
    Classical.choose_spec (Classical.choose_spec ((isVerticalStrip_ones_iff hm ν).mp hν))
  change ((spechtChar ν π : ℤ) : k) = _
  conv_lhs => rw [hν_eq]
  rw [character_spechtModule_charZero]

/-- Over any characteristic-zero field `k` and integers $m \le n$, the two-column tabloid
representation decomposes as $V_{n,m} \cong_{S_{n+m}} \bigoplus_{i=0}^m S^{2^i 1^{n+m-2i}}_k$. -/
theorem twoColumnFDRep_nonempty_iso_pieri (k : Type*) [Field k] [CharZero k] {n m : ℕ}
    (hm : m ≤ n) :
    Nonempty (twoColumnFDRep k hm ≅ twoColumnPieriSum k hm) := by
  apply FDRep.nonempty_iso_of_character_eq
  ext π
  rw [character_twoColumnFDRep k hm π, twoColumnPieriSum, FDRep.character_of,
    Representation.char_directSum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [FDRep.character_ρ]

/-- Partition-indexed multiplicity-free Pieri decomposition: over any characteristic-zero field
`k` and $m \le n$, `twoColumnTabloidModule k hm ≅ twoColumnPieriSum k hm`. -/
theorem twoColumnTabloidModule_nonempty_iso_pieri (k : Type*) [Field k] [CharZero k] {n m : ℕ}
    (hm : m ≤ n) :
    Nonempty (twoColumnTabloidModule k hm ≅ twoColumnPieriSum k hm) := by
  obtain ⟨e⟩ := twoColumnFDRep_nonempty_iso_pieri k hm
  exact ⟨(twoColumnFDRepIsoModule k hm).symm ≪≫ e⟩

/-- Multiplicity formula in $V_{n,m}$: $\dim_k \mathrm{Hom}_{S_{n+m}}(S^\nu_k, V_{n,m}) = 1$ if
$\nu = 2^i 1^{n+m-2i}$ for some $i \le m$, and `0` otherwise. -/
theorem finrank_hom_spechtModule_twoColumnFDRep (k : Type*) [Field k] [CharZero k] {n m : ℕ}
    (hm : m ≤ n) (nu : (n + m).Partition) :
    Module.finrank k (spechtModule (R := k) nu ⟶ twoColumnFDRep k hm) =
      if ∃ (i : ℕ) (hi : i ≤ m), nu = twoColumnIdxPartition hm hi then 1 else 0 := by
  have hchar : (twoColumnFDRep k hm).character =
      ∑ i : Fin (m + 1), (1 : ℕ) •
        (spechtModule (R := k) (twoColumnIdxPartition hm (Nat.lt_succ_iff.mp i.2))).character := by
    ext π
    rw [character_twoColumnFDRep k hm π, Finset.sum_apply]
    simp
  rw [FDRep.finrank_hom_eq_sum_of_character_eq (spechtModule (R := k) nu) hchar]
  simp_rw [one_mul, finrank_hom_spechtModule_charZero]
  by_cases h : ∃ (i : ℕ) (hi : i ≤ m), nu = twoColumnIdxPartition hm hi
  · rw [ite_eq_left h]
    obtain ⟨i, hi, rfl⟩ := h
    let i₀ : Fin (m + 1) := ⟨i, Nat.lt_succ_of_le hi⟩
    rw [Finset.sum_eq_single i₀]
    · simp [i₀]
    · rintro j _ hne
      have hpart : twoColumnIdxPartition hm hi ≠
          twoColumnIdxPartition hm (Nat.lt_succ_iff.mp j.2) := fun heq ↦
        hne (Fin.ext (twoColumnIdxPartition_injective hm hi (Nat.lt_succ_iff.mp j.2) heq).symm)
      rw [ite_eq_right hpart]
    · intro habs; exact absurd (Finset.mem_univ i₀) habs
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : nu ≠ twoColumnIdxPartition hm (Nat.lt_succ_iff.mp j.2) :=
      fun heq ↦ h ⟨j.1, Nat.lt_succ_iff.mp j.2, heq⟩
    rw [ite_eq_right hne]

end Papers.arxiv_2307_00587
