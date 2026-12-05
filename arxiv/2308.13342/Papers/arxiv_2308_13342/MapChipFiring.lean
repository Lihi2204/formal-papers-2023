module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Criel Merino, Iain Moffatt, Steven Noble,
   "The critical group of a combinatorial map", arXiv:2308.13342,
   https://arxiv.org/abs/2308.13342, DOI: https://doi.org/10.5070/c65365550. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_13342.ChipFiringGraph
public import Papers.arxiv_2308_13342.MedialGraph
public import Papers.arxiv_2308_13342.QuasiTreeEnumeration

import Mathlib.SetTheory.Cardinal.Finite

/-!
# Directed Medial Laplacian Presentation and Edge Chip-Firing for Combinatorial Maps

Formalizes Sections 7 (`\label{s.Laplace}`) and 8 (`\label{sec:chip}`) of Criel Merino, Iain
Moffatt, and Steven Noble, *The critical group of a combinatorial map* (`arXiv:2308.13342v2`),
under standard Lean axioms:

1. **Isomorphism `K(M) ≃+ K_Δ(M)` (`\label{lem:criticalssamesize}`, `\label{thm:groupssame}`)**:
   - `natCard_mapCriticalGroup_eq_natCard_laplacianCriticalGroup`: `|K(M)| = |K_Δ(M)|` for every
     connected map `M`.
   - `bouquetCokernelEquivLaplacianCriticalGroup`: explicit dart-difference homomorphism `f̂` from
     `rowCokernel (bouquetInterlaceMatrix B ω + 1)` onto `laplacianCriticalGroup B`, proved to be
     an additive isomorphism via telescoping subwords of `B.rot` and equal group orders.
   - `mapCriticalGroupEquivLaplacian` and `mapCriticalGroupEquivReducedMedialLaplacian`:
     `mapCriticalGroup M ≃+ laplacianCriticalGroup M` and
     `mapCriticalGroup M ≃+ rowCokernel (Δ^q(M⃗(M)))` for any connected map `M`.
2. **Edge chip-firing game on maps (`\label{sec:chip}`, `\label{psndf1}`)**:
   - Intrinsic edge chip states `MapEdgeChipState`, legal firing rule `CanFireMapEdge`,
     orientation-independent edge firing `fireMapEdgeVec` / `fireMapEdgeState`, legal firing
     sequences `ValidMapEdgeFiring`, and once-per-edge loop criticality `IsCriticalMapEdgeState`.
   - Exact identification with vertex chip-firing on `directedMedialGraph M`.
   - `existsUnique_criticalMapEdgeState_in_coset`, `CriticalMapEdgeGroup`,
     `criticalMapEdgeGroupEquivLaplacian`, and `criticalMapEdgeGroupEquivMapCriticalGroup`.
-/

public section

namespace Papers.arxiv_2308_13342

open Equiv
open scoped Matrix

universe u

/-! ### 1. Section 7 (`\label{s.Laplace}`): `K(M) ≃+ K_Δ(M)` (`\label{thm:groupssame}`) -/

/-- **Lemma 7.1 (`\label{lem:criticalssamesize}`)**: for any connected combinatorial map `M`,
`Nat.card (mapCriticalGroup M) = Nat.card (laplacianCriticalGroup M)`. -/
theorem natCard_mapCriticalGroup_eq_natCard_laplacianCriticalGroup
    {M : PaperLib.RibbonGraph.{u}} (hM : IsConnectedMap M) :
    Nat.card (mapCriticalGroup M) = Nat.card (laplacianCriticalGroup M) := by
  rw [natCard_mapCriticalGroup_eq_spanningQuasiTreeCount hM,
    natCard_laplacianCriticalGroup_eq_spanningQuasiTreeCount hM]

private def dartDiffVec (B : PaperLib.RibbonGraph.{u}) (d : B.D) :
    B.Edge → ℤ :=
  Pi.single (B.edgeOf (B.rot d)) 1 - Pi.single (B.edgeOf d) 1

private lemma dartDiffVec_mem_zeroSum (B : PaperLib.RibbonGraph.{u})
    (d : B.D) :
    dartDiffVec B d ∈ zeroSumSubmodule B.Edge := by
  rw [mem_zeroSumSubmodule_iff]
  simp [dartDiffVec, Finset.sum_sub_distrib]

private lemma sum_range_dartDiffVec (B : PaperLib.RibbonGraph.{u})
    (x₀ : B.D) (s : ℕ) :
    ∑ k ∈ Finset.range s, dartDiffVec B ((B.rot ^ k) x₀) =
      Pi.single (B.edgeOf ((B.rot ^ s) x₀)) 1 - Pi.single (B.edgeOf x₀) 1 := by
  induction s with
  | zero =>
    simp
  | succ s ih =>
    rw [Finset.sum_range_succ, ih, pow_succ', Equiv.Perm.mul_apply]
    dsimp only [dartDiffVec]
    ext u
    simp only [Pi.add_apply, Pi.sub_apply]
    ring

private lemma outEdges_directedMedialGraph_eq_head_tail (B : PaperLib.RibbonGraph.{u})
    (ω : MapOrientation B) (e : B.Edge) :
    (directedMedialGraph B).outEdges e = {ω.head e, ω.tail e} := by
  ext d
  rw [(directedMedialGraph B).mem_outEdges, directedMedialGraph_src, Finset.mem_insert,
    Finset.mem_singleton]
  conv_lhs => rw [← ω.edgeOf_head e]
  rw [B.edgeOf_eq_edgeOf_iff, MapOrientation.edgeRev_head]

private lemma dartDiffVec_head_add_tail_eq_neg_laplacianRow (B : PaperLib.RibbonGraph.{u})
    (ω : MapOrientation B) (i : B.Edge) :
    dartDiffVec B (ω.head i) + dartDiffVec B (ω.tail i) =
      -(fun u ↦ (directedMedialGraph B).outLaplacianMatrix (fun _ ↦ (1 : ℤ)) i u) := by
  ext u
  have hout := outEdges_directedMedialGraph_eq_head_tail B ω i
  have hne : ω.head i ≠ ω.tail i := ω.head_ne_tail i
  have hcard : digraphAdjMatrix (directedMedialGraph B) i u =
      (if B.edgeOf (B.rot (ω.head i)) = u then 1 else 0) +
        (if B.edgeOf (B.rot (ω.tail i)) = u then 1 else 0) := by
    rw [digraphAdjMatrix_apply, hout, Finset.filter_insert, Finset.filter_singleton]
    simp only [directedMedialGraph_tgt]
    by_cases hh : B.edgeOf (B.rot (ω.head i)) = u <;>
      by_cases ht : B.edgeOf (B.rot (ω.tail i)) = u
    · simp [hh, ht, Finset.card_pair hne]
    · simp [hh, ht]
    · simp [hh, ht]
    · simp [hh, ht]
  rw [Pi.neg_apply, ← digraphLaplacian_def, digraphLaplacian_apply, hcard]
  have h1_symm : (u = B.edgeOf (B.rot (ω.head i))) ↔ B.edgeOf (B.rot (ω.head i)) = u := eq_comm
  have h2_symm : (u = B.edgeOf (B.rot (ω.tail i))) ↔ B.edgeOf (B.rot (ω.tail i)) = u := eq_comm
  by_cases hiu : i = u
  · subst hiu
    rw [ite_eq_left rfl, outdeg_directedMedialGraph, Nat.cast_ofNat]
    by_cases h1 : B.edgeOf (B.rot (ω.head i)) = i <;>
      by_cases h2 : B.edgeOf (B.rot (ω.tail i)) = i <;>
      simp only [Pi.add_apply, dartDiffVec, Pi.sub_apply, Pi.single_apply,
        ω.edgeOf_head i, ω.edgeOf_tail i, h1_symm, h2_symm, h1, h2, ↓reduceIte] <;>
      omega
  · have hui : u ≠ i := Ne.symm hiu
    rw [ite_eq_right hiu]
    by_cases h1 : B.edgeOf (B.rot (ω.head i)) = u <;>
      by_cases h2 : B.edgeOf (B.rot (ω.tail i)) = u <;>
      simp only [Pi.add_apply, dartDiffVec, Pi.sub_apply, Pi.single_apply,
        ω.edgeOf_head i, ω.edgeOf_tail i, h1_symm, h2_symm, hui, h1, h2, ↓reduceIte] <;>
      omega

private lemma dartDiffVec_head_add_tail_mem_rowSpan (B : PaperLib.RibbonGraph.{u})
    (ω : MapOrientation B) (i : B.Edge) :
    dartDiffVec B (ω.head i) + dartDiffVec B (ω.tail i) ∈
      rowSpan ((directedMedialGraph B).outLaplacianMatrix (fun _ ↦ (1 : ℤ))) := by
  rw [dartDiffVec_head_add_tail_eq_neg_laplacianRow B ω i]
  refine mem_rowSpan_iff.mpr ⟨-Pi.single i 1, ?_⟩
  ext u
  simp [Matrix.vecMul, dotProduct, Pi.single_apply]

private lemma sum_dartDiffVec_eq_sum_edges (B : PaperLib.RibbonGraph.{u})
    (ω : MapOrientation B) (D' : Finset B.D) :
    ∑ d ∈ D', dartDiffVec B d =
      ∑ e : B.Edge,
        ((if ω.head e ∈ D' then dartDiffVec B (ω.head e) else 0) +
          (if ω.tail e ∈ D' then dartDiffVec B (ω.tail e) else 0)) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := B.edgeOf) (s := D') (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hsub : D'.filter (fun d ↦ B.edgeOf d = e) =
      ({ω.head e, ω.tail e} : Finset B.D).filter (· ∈ D') := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hd, he⟩ ↦ ⟨?_, hd⟩, fun ⟨hht, hd⟩ ↦ ⟨hd, ?_⟩⟩
    · rcases ω.eq_head_or_eq_tail d with h | h
      · exact Or.inl (h.trans (congrArg ω.head he))
      · exact Or.inr (h.trans (congrArg ω.tail he))
    · rcases hht with rfl | rfl
      · exact ω.edgeOf_head e
      · exact ω.edgeOf_tail e
  rw [hsub, Finset.filter_insert, Finset.filter_singleton]
  have hne : ω.head e ≠ ω.tail e := ω.head_ne_tail e
  by_cases hh : ω.head e ∈ D' <;> by_cases ht : ω.tail e ∈ D' <;> simp [hh, ht, hne]

private lemma fVec_indicator_sub_sum_mem_rowSpan (B : PaperLib.RibbonGraph.{u})
    (ω : MapOrientation B) (D' : Finset B.D) :
    (∑ e : B.Edge,
        ((if ω.head e ∈ D' then (1 : ℤ) else 0) - (if ω.tail e ∈ D' then 1 else 0)) •
          dartDiffVec B (ω.head e)) -
      (∑ d ∈ D', dartDiffVec B d) ∈
      rowSpan ((directedMedialGraph B).outLaplacianMatrix (fun _ ↦ (1 : ℤ))) := by
  rw [sum_dartDiffVec_eq_sum_edges B ω D', ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun e _ ↦ ?_
  by_cases hh : ω.head e ∈ D' <;> by_cases ht : ω.tail e ∈ D'
  · simp only [hh, ht, ↓reduceIte, sub_self, zero_smul, zero_sub]
    exact Submodule.neg_mem _ (dartDiffVec_head_add_tail_mem_rowSpan B ω e)
  · simp [hh, ht]
  · simp only [hh, ht, ↓reduceIte, zero_sub, neg_one_smul, zero_add]
    have heq : -dartDiffVec B (ω.head e) - dartDiffVec B (ω.tail e) =
        -(dartDiffVec B (ω.head e) + dartDiffVec B (ω.tail e)) := by
      ext u; simp; ring
    rw [heq]
    exact Submodule.neg_mem _ (dartDiffVec_head_add_tail_mem_rowSpan B ω e)
  · simp [hh, ht]

/-- Bouquet specialization of Theorem 7.3 (`\label{thm:groupssame}`): for any nonempty directed
bouquet `(B, ω)`, the dart-difference homomorphism induces an explicit additive isomorphism
`rowCokernel (bouquetInterlaceMatrix B ω + 1) ≃+ laplacianCriticalGroup B`. -/
noncomputable def bouquetCokernelEquivLaplacianCriticalGroup {B : PaperLib.RibbonGraph.{u}}
    [Nonempty B.D] (hB : IsBouquet B) (ω : MapOrientation B) :
    rowCokernel (bouquetInterlaceMatrix B ω + 1) ≃+ laplacianCriticalGroup B := by
  let τ : Equiv.Perm B.D := B.rot
  have hτ : IsCyclicPerm τ := (isBouquet_iff_isCyclicPerm_rot B).mp hB
  let L := rowSpan ((directedMedialGraph B).outLaplacianMatrix (fun _ ↦ (1 : ℤ)))
  let fMap : (B.Edge → ℤ) →+ zeroSumSubmodule B.Edge :=
    { toFun := fun x ↦
        ⟨∑ e : B.Edge, x e • dartDiffVec B (ω.head e),
          Submodule.sum_mem _ fun e _ ↦ Submodule.smul_mem _ (x e) (dartDiffVec_mem_zeroSum B _)⟩
      map_zero' := by ext u; simp
      map_add' := fun x y ↦ by
        ext u; simp [add_smul, Finset.sum_add_distrib] }
  let proj : zeroSumSubmodule B.Edge →+ laplacianCriticalGroup B :=
    (L.comap (zeroSumSubmodule B.Edge).subtype).mkQ.toAddMonoidHom
  have hproj_eq_zero (z : zeroSumSubmodule B.Edge) (hz : z.1 ∈ L) : proj z = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr hz
  have hrow_ker : ∀ v ∈ rowSpan (bouquetInterlaceMatrix B ω + 1), proj (fMap v) = 0 := by
    intro v hv
    rcases mem_rowSpan_iff.mp hv with ⟨c, rfl⟩
    have hlin : c ᵥ* (bouquetInterlaceMatrix B ω + 1) =
        ∑ i : B.Edge, c i • fun e ↦ (bouquetInterlaceMatrix B ω + 1) i e := by
      ext e; simp [Matrix.vecMul, dotProduct]
    rw [hlin, map_sum, map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hsmul : c i • (fun e ↦ (bouquetInterlaceMatrix B ω + 1) i e) =
        (c i : ℤ) • (fun e ↦ (bouquetInterlaceMatrix B ω + 1) i e) := rfl
    rw [map_zsmul, map_zsmul]
    suffices h0 : proj (fMap (fun e ↦ (bouquetInterlaceMatrix B ω + 1) i e)) = 0 by
      rw [h0, zsmul_zero]
    apply hproj_eq_zero
    let s := headToTailSteps B ω τ i
    have hs_spec := headToTailSteps_spec B ω τ hτ i
    let D' : Finset B.D := (Finset.range s).image (fun k ↦ (τ ^ k) (ω.head i))
    have hinj : Set.InjOn (fun k ↦ (τ ^ k) (ω.head i)) (Finset.range s) := by
      intro a ha b hb hab
      exact (cyclic_pos_pow_eq_iff hτ (ω.head i)
        (lt_trans (Finset.mem_range.mp ha) hs_spec.2.1)
        (lt_trans (Finset.mem_range.mp hb) hs_spec.2.1)).mp hab
    have hsum0 : ∑ d ∈ D', dartDiffVec B d = 0 := by
      rw [Finset.sum_image hinj, sum_range_dartDiffVec B (ω.head i) s, hs_spec.2.2.1,
        ω.edgeOf_tail, ω.edgeOf_head, sub_self]
    have hmem_D' (d : B.D) : d ∈ D' ↔ d = ω.head i ∨ d ∈ dartInterval B ω τ i := by
      rw [mem_dartInterval_iff_cyclicIdx ω hτ i d]
      simp only [D', Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨k, hk, rfl⟩
        rcases Nat.eq_zero_or_pos k with rfl | hpos
        · exact Or.inl (by simp)
        · right
          rw [cyclicIdx_pow hτ (ω.head i) (lt_trans hk hs_spec.2.1)]
          exact ⟨hpos, hk⟩
      · rintro (rfl | ⟨hpos, hk⟩)
        · exact ⟨0, hs_spec.1, by simp⟩
        · exact ⟨cyclicIdx hτ (ω.head i) d, hk, (cyclicIdx_spec hτ (ω.head i) d).2⟩
    have hw_eq : (fun e ↦ (bouquetInterlaceMatrix B ω + 1) i e) =
        fun e ↦ (if ω.head e ∈ D' then (1 : ℤ) else 0) -
          (if ω.tail e ∈ D' then 1 else 0) := by
      ext e
      by_cases hie : i = e
      · subst hie
        have hh_in : ω.head i ∈ D' := (hmem_D' _).mpr (Or.inl rfl)
        have ht_not : ω.tail i ∉ D' := by
          rw [hmem_D']
          rintro (hEq | hint)
          · exact ω.head_ne_tail i hEq.symm
          · rw [mem_dartInterval_iff_cyclicIdx ω hτ i, headToTailSteps_eq_cyclicIdx ω hτ i] at hint
            exact lt_irrefl _ hint.2
        simp [hh_in, ht_not]
      · have h4 := fourDart_pairwise_ne ω hie
        rw [Matrix.add_apply, Matrix.one_apply_ne hie, add_zero, bouquetInterlaceMatrix_apply,
          interlaceEntry_eq_dartInterval_diff ω hτ i e]
        have hh_iff : ω.head e ∈ D' ↔ ω.head e ∈ dartInterval B ω τ i :=
          (hmem_D' _).trans (or_iff_right h4.2.1.symm)
        have ht_iff : ω.tail e ∈ D' ↔ ω.tail e ∈ dartInterval B ω τ i :=
          (hmem_D' _).trans (or_iff_right h4.2.2.1.symm)
        rw [if_congr hh_iff rfl rfl, if_congr ht_iff rfl rfl]
    have hmem := fVec_indicator_sub_sum_mem_rowSpan B ω D'
    rw [hsum0, sub_zero] at hmem
    have hf_eq : (fMap fun e ↦ (bouquetInterlaceMatrix B ω + 1) i e).1 =
        ∑ e : B.Edge, ((if ω.head e ∈ D' then (1 : ℤ) else 0) -
          (if ω.tail e ∈ D' then 1 else 0)) • dartDiffVec B (ω.head e) :=
      congrArg (fun g : B.Edge → ℤ ↦ ∑ e : B.Edge, g e • dartDiffVec B (ω.head e)) hw_eq
    exact hf_eq.symm ▸ hmem
  let φhat : rowCokernel (bouquetInterlaceMatrix B ω + 1) →+ laplacianCriticalGroup B :=
    QuotientAddGroup.lift _ (proj.comp fMap) hrow_ker
  have hsurj : Function.Surjective φhat := by
    intro y
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨d₀⟩ := ‹Nonempty B.D›
    let i₀ := B.edgeOf d₀
    have hdiff_surj (j : B.Edge) (hj : j ≠ i₀) :
        ∃ x : B.Edge → ℤ,
          φhat (QuotientAddGroup.mk x) =
            proj ⟨Pi.single j 1 - Pi.single i₀ 1, by
              rw [mem_zeroSumSubmodule_iff]; simp [Finset.sum_sub_distrib]⟩ := by
      let s := cyclicIdx hτ (ω.head i₀) (ω.head j)
      have hs_spec := cyclicIdx_spec hτ (ω.head i₀) (ω.head j)
      have hs_pos : 0 < s := Nat.pos_of_ne_zero fun h0 ↦ by
        have hp : (τ ^ s) (ω.head i₀) = ω.head j := hs_spec.2
        rw [h0, pow_zero, Equiv.Perm.one_apply] at hp
        exact hj ((ω.edgeOf_head j).symm.trans ((congrArg B.edgeOf hp.symm).trans
          (ω.edgeOf_head i₀)))
      let D' : Finset B.D := (Finset.range s).image (fun k ↦ (τ ^ k) (ω.head i₀))
      have hinj : Set.InjOn (fun k ↦ (τ ^ k) (ω.head i₀)) (Finset.range s) := by
        intro a ha b hb hab
        exact (cyclic_pos_pow_eq_iff hτ (ω.head i₀)
          (lt_trans (Finset.mem_range.mp ha) hs_spec.1)
          (lt_trans (Finset.mem_range.mp hb) hs_spec.1)).mp hab
      have hsum_ij : ∑ d ∈ D', dartDiffVec B d = Pi.single j 1 - Pi.single i₀ 1 := by
        rw [Finset.sum_image hinj, sum_range_dartDiffVec B (ω.head i₀) s, hs_spec.2,
          ω.edgeOf_head, ω.edgeOf_head]
      let w : B.Edge → ℤ := fun e ↦
        (if ω.head e ∈ D' then (1 : ℤ) else 0) - (if ω.tail e ∈ D' then 1 else 0)
      refine ⟨w, ?_⟩
      change proj (fMap w) = proj _
      rw [← sub_eq_zero, ← map_sub]
      apply hproj_eq_zero
      have hmem := fVec_indicator_sub_sum_mem_rowSpan B ω D'
      rwa [hsum_ij] at hmem
    have hz_decomp : z = ∑ j ∈ Finset.univ.erase i₀,
        z.1 j • (⟨Pi.single j 1 - Pi.single i₀ 1, by
          rw [mem_zeroSumSubmodule_iff]; simp [Finset.sum_sub_distrib]⟩ :
            zeroSumSubmodule B.Edge) := by
      refine Subtype.ext (funext fun u ↦ ?_)
      have hcoe : ∀ s : Finset B.Edge,
          (∑ j ∈ s, z.1 j • (⟨Pi.single j 1 - Pi.single i₀ 1, by
            rw [mem_zeroSumSubmodule_iff]; simp [Finset.sum_sub_distrib]⟩ :
              zeroSumSubmodule B.Edge)).1 u =
          ∑ j ∈ s, z.1 j *
            ((Pi.single j 1 : B.Edge → ℤ) u - (Pi.single i₀ 1 : B.Edge → ℤ) u) := by
        intro s
        refine Finset.induction_on s rfl fun a t hat ih ↦ ?_
        rw [Finset.sum_insert hat, Finset.sum_insert hat, Submodule.coe_add, Pi.add_apply, ih]
        rfl
      rw [hcoe]
      simp only [Pi.single_apply]
      by_cases hui : u = i₀
      · rw [hui]
        have hsum_z : z.1 i₀ + ∑ j ∈ Finset.univ.erase i₀, z.1 j = 0 := by
          rw [Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
          exact mem_zeroSumSubmodule_iff.mp z.2
        have hrhs : ∑ j ∈ Finset.univ.erase i₀,
            z.1 j * ((if i₀ = j then (1 : ℤ) else 0) - 1) =
            -∑ j ∈ Finset.univ.erase i₀, z.1 j := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hne : i₀ ≠ j := (Finset.ne_of_mem_erase hj).symm
          simp [hne]
        simp only [↓reduceIte]
        rw [hrhs]; omega
      · rw [Finset.sum_eq_single u]
        · simp [hui]
        · intro j _ hju; simp [Ne.symm hju, hui]
        · intro hmem
          exact False.elim (hmem (Finset.mem_erase.mpr ⟨hui, Finset.mem_univ u⟩))
    have hex_all : ∀ j : B.Edge, ∃ x : B.Edge → ℤ, j ≠ i₀ →
        φhat (QuotientAddGroup.mk x) =
          proj ⟨Pi.single j 1 - Pi.single i₀ 1, by
            rw [mem_zeroSumSubmodule_iff]; simp [Finset.sum_sub_distrib]⟩ := fun j ↦ by
      by_cases hj : j = i₀
      · exact ⟨0, fun h ↦ absurd hj h⟩
      · obtain ⟨x, hx⟩ := hdiff_surj j hj
        exact ⟨x, fun _ ↦ hx⟩
    choose xOf hxOf using hex_all
    let qMap : (B.Edge → ℤ) →+ rowCokernel (bouquetInterlaceMatrix B ω + 1) :=
      QuotientAddGroup.mk' _
    refine ⟨qMap (∑ j ∈ Finset.univ.erase i₀, z.1 j • xOf j), ?_⟩
    change (φhat.comp qMap) (∑ j ∈ Finset.univ.erase i₀, z.1 j • xOf j) = proj z
    conv_rhs => rw [hz_decomp]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [map_zsmul, map_zsmul]
    exact congrArg (z.1 j • ·) (hxOf j (Finset.ne_of_mem_erase hj))
  have h0 : IsSpanningQuasiTree B ∅ := by
    rw [isSpanningQuasiTree_iff_isBouquet_partialDual, partialDual_empty]; exact hB
  have hdet_eq := det_interlaceMatrix_add_one_eq_spanningQuasiTreeCount h0 ω
  rw [← bouquetInterlaceMatrix_def] at hdet_eq
  have hdet_ne : (bouquetInterlaceMatrix B ω + 1).det ≠ 0 := by
    rw [hdet_eq]; exact_mod_cast (spanningQuasiTreeCount_pos hB.isConnectedMap).ne'
  have _ : Finite (rowCokernel (bouquetInterlaceMatrix B ω + 1)) :=
    finite_rowCokernel_of_det_ne_zero hdet_ne
  let q₀ : B.Edge := B.edgeOf (Classical.arbitrary B.D)
  have _ : Finite (laplacianCriticalGroup B) := by
    have hpos := det_reduced_directedMedialGraph_laplacian_pos hB.isConnectedMap q₀
    have hfin := finite_rowCokernel_of_det_ne_zero (ne_of_gt hpos)
    exact Finite.of_equiv _ (laplacianCriticalGroupReducedEquiv B q₀).symm.toEquiv
  let _ : Fintype (rowCokernel (bouquetInterlaceMatrix B ω + 1)) := Fintype.ofFinite _
  let _ : Fintype (laplacianCriticalGroup B) := Fintype.ofFinite _
  have hcard_eq : Fintype.card (rowCokernel (bouquetInterlaceMatrix B ω + 1)) =
      Fintype.card (laplacianCriticalGroup B) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      natCard_rowCokernel_of_det_ne_zero hdet_ne, hdet_eq, Int.natAbs_natCast,
      natCard_laplacianCriticalGroup_eq_spanningQuasiTreeCount hB.isConnectedMap]
  exact AddEquiv.ofBijective φhat ((Fintype.bijective_iff_surjective_and_card φhat).mpr
    ⟨hsurj, hcard_eq⟩)

/-- **Theorem 7.3 (`\label{thm:groupssame}`)**: for any connected combinatorial map `M`,
`mapCriticalGroup M` is isomorphic to the medial-graph Laplacian critical group
`laplacianCriticalGroup M = (ℤ^m ∩ 1^⊥) / ⟨Δ(M⃗(M))⟩`. -/
noncomputable def mapCriticalGroupEquivLaplacian {M : PaperLib.RibbonGraph.{u}}
    (hM : IsConnectedMap M) :
    mapCriticalGroup M ≃+ laplacianCriticalGroup M := by
  by_cases hD : IsEmpty M.D
  · have hE : IsEmpty M.Edge :=
      ⟨fun e ↦ by obtain ⟨d, _⟩ := M.edgeOf_surjective e; exact hD.false d⟩
    have _ : Subsingleton (mapCriticalGroup M) := by
      have hc : Nat.card (mapCriticalGroup M) = 1 := by
        rw [natCard_mapCriticalGroup_eq_spanningQuasiTreeCount hM, spanningQuasiTreeCount_def]
        have hu : spanningQuasiTreeFinset M = {∅} := by
          ext T; rw [mem_spanningQuasiTreeFinset_iff, Finset.mem_singleton,
            isSpanningQuasiTree_iff_isCyclicPerm]
          rw [Finset.eq_empty_of_isEmpty T]
          exact ⟨fun _ ↦ rfl, fun _ ↦ isCyclicPerm_of_isEmpty _⟩
        rw [hu, Finset.card_singleton]
      exact Finite.card_le_one_iff_subsingleton.mp hc.le
    have _ : Subsingleton (laplacianCriticalGroup M) := by
      refine ⟨fun a b ↦ ?_⟩
      obtain ⟨⟨va, _⟩, rfl⟩ := QuotientAddGroup.mk_surjective a
      obtain ⟨⟨vb, _⟩, rfl⟩ := QuotientAddGroup.mk_surjective b
      have hv : va = vb := funext fun e ↦ hE.elim e
      subst hv; rfl
    exact
      { toFun := fun _ ↦ 0
        invFun := fun _ ↦ 0
        left_inv := fun _ ↦ Subsingleton.elim _ _
        right_inv := fun _ ↦ Subsingleton.elim _ _
        map_add' := fun _ _ ↦ Subsingleton.elim _ _ }
  · rw [not_isEmpty_iff] at hD
    let T := hM.exists_isSpanningQuasiTree.choose
    have hT := hM.exists_isSpanningQuasiTree.choose_spec
    let ω := defaultMapOrientation M
    let B := partialDual M T
    have _ : Nonempty B.D := hD
    have hB : IsBouquet B := (isSpanningQuasiTree_iff_isBouquet_partialDual M T).mp hT
    let φE : M.Edge ≃ B.Edge := ⟨id, id, fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hmat : (bouquetInterlaceMatrix B (ω.toPartialDual T) + 1).submatrix φE φE =
        interlaceMatrix M ω T + 1 := by
      ext i j
      have hij := congrFun (congrFun (bouquetInterlaceMatrix_partialDual M ω T) i) j
      by_cases h : i = j
      · subst h
        rw [Matrix.submatrix_apply, Matrix.add_apply, Matrix.add_apply,
          Matrix.one_apply_eq, Matrix.one_apply_eq]
        exact congrArg (· + 1) hij
      · have hφ : φE i ≠ φE j := fun hc ↦ h (φE.injective hc)
        rw [Matrix.submatrix_apply, Matrix.add_apply, Matrix.add_apply,
          Matrix.one_apply_ne hφ, Matrix.one_apply_ne h, add_zero, add_zero]
        exact hij
    exact (mapCriticalGroupEquivInterlaceCokernel hT ω).trans <|
      (Submodule.quotEquivOfEq _ _ (congrArg rowSpan hmat.symm)).toAddEquiv.trans <|
        (rowCokernelEquivSubmatrix φE (bouquetInterlaceMatrix B (ω.toPartialDual T) + 1)).trans <|
          (bouquetCokernelEquivLaplacianCriticalGroup hB (ω.toPartialDual T)).trans
            (laplacianCriticalGroupPartialDualEquiv M T)

/-- Reduced-Laplacian presentation `K(M) ≃+ ℤ^{m-1} / ⟨Δ^q(M⃗(M))⟩` of `mapCriticalGroup M`
(`\eqref{eq:lapboring}` + `\label{thm:groupssame}`). -/
noncomputable def mapCriticalGroupEquivReducedMedialLaplacian {M : PaperLib.RibbonGraph.{u}}
    (hM : IsConnectedMap M) (q : M.Edge) :
    mapCriticalGroup M ≃+
      rowCokernel (((directedMedialGraph M).outLaplacianMatrix (fun _ ↦ (1 : ℤ))).submatrix
        (Subtype.val : {e : M.Edge // e ≠ q} → M.Edge)
        (Subtype.val : {e : M.Edge // e ≠ q} → M.Edge)) :=
  (mapCriticalGroupEquivLaplacian hM).trans (laplacianCriticalGroupReducedEquiv M q)

/-! ### 2. Section 8 (`\label{sec:chip}`): Edge Chip-Firing Game on Maps (`\label{psndf1}`) -/

/-- Edge chip-firing state on a combinatorial map `M` with distinguished edge `q`: a zero-sum
integer assignment `s : M.Edge → ℤ` with `0 ≤ s(e)` for all `e ≠ q`. -/
abbrev MapEdgeChipState (M : PaperLib.RibbonGraph.{u}) (q : M.Edge) : Type u :=
  DollarGameState M.Edge q

/-- Intrinsic map edge-firing legality rule (§8): an edge `e ≠ q` can fire iff `2 ≤ s(e)`, and `q`
can fire iff `s(f) < 2` for every `f ≠ q` (no other edge can fire). -/
@[expose]
def CanFireMapEdge (M : PaperLib.RibbonGraph.{u}) (q : M.Edge)
    (s : MapEdgeChipState M q) (e : M.Edge) : Prop :=
  if e = q then ∀ f : M.Edge, f ≠ q → s.val f < 2 else 2 ≤ s.val e

/-- Definitional expansion of `CanFireMapEdge`. -/
theorem canFireMapEdge_def (M : PaperLib.RibbonGraph.{u}) (q : M.Edge)
    (s : MapEdgeChipState M q) (e : M.Edge) :
    CanFireMapEdge M q s e = (if e = q then ∀ f : M.Edge, f ≠ q → s.val f < 2 else 2 ≤ s.val e) :=
  rfl

/-- `CanFireMapEdge` agrees with `CanFireDigraphVertex` on `directedMedialGraph M`. -/
theorem canFireMapEdge_iff_digraph (M : PaperLib.RibbonGraph.{u})
    (q : M.Edge) (s : MapEdgeChipState M q) (e : M.Edge) :
    CanFireMapEdge M q s e ↔ CanFireDigraphVertex (directedMedialGraph M) q s e := by
  dsimp only [CanFireMapEdge]
  split_ifs with heq
  · subst heq
    rw [canFireDigraphVertex_self]
    exact forall₂_congr fun f _ ↦ by rw [outdeg_directedMedialGraph]; rfl
  · rw [canFireDigraphVertex_of_ne _ _ _ heq, outdeg_directedMedialGraph]
    rfl

/-- Intrinsic edge-firing transformation on `M.Edge → ℤ`: remove `2` chips from `e` and add one chip
each to the edges containing `M.rot (ω.tail e)` and `M.rot (ω.head e)`. -/
@[expose]
def fireMapEdgeVec (M : PaperLib.RibbonGraph.{u}) (ω : MapOrientation M)
    (s : M.Edge → ℤ) (e : M.Edge) : M.Edge → ℤ :=
  s - Pi.single e 2 + Pi.single (M.edgeOf (M.rot (ω.tail e))) 1 +
    Pi.single (M.edgeOf (M.rot (ω.head e))) 1

/-- Definitional expansion of `fireMapEdgeVec`. -/
theorem fireMapEdgeVec_def (M : PaperLib.RibbonGraph.{u}) (ω : MapOrientation M)
    (s : M.Edge → ℤ) (e : M.Edge) :
    fireMapEdgeVec M ω s e =
      s - Pi.single e 2 + Pi.single (M.edgeOf (M.rot (ω.tail e))) 1 +
        Pi.single (M.edgeOf (M.rot (ω.head e))) 1 :=
  rfl

/-- `fireMapEdgeVec M ω s e` equals `fireDigraphVertex (directedMedialGraph M) s e` (and in
particular is completely independent of the auxiliary map orientation `ω`). -/
theorem fireMapEdgeVec_eq_fireDigraphVertex (M : PaperLib.RibbonGraph.{u})
    (ω : MapOrientation M) (s : M.Edge → ℤ) (e : M.Edge) :
    fireMapEdgeVec M ω s e = fireDigraphVertex (directedMedialGraph M) s e := by
  ext u
  have hout := outEdges_directedMedialGraph_eq_head_tail M ω e
  have hne : ω.head e ≠ ω.tail e := ω.head_ne_tail e
  have hcard : digraphAdjMatrix (directedMedialGraph M) e u =
      (if M.edgeOf (M.rot (ω.head e)) = u then 1 else 0) +
        (if M.edgeOf (M.rot (ω.tail e)) = u then 1 else 0) := by
    rw [digraphAdjMatrix_apply, hout, Finset.filter_insert, Finset.filter_singleton]
    simp only [directedMedialGraph_tgt]
    by_cases hh : M.edgeOf (M.rot (ω.head e)) = u <;>
      by_cases ht : M.edgeOf (M.rot (ω.tail e)) = u
    · simp [hh, ht, Finset.card_pair hne]
    · simp [hh, ht]
    · simp [hh, ht]
    · simp [hh, ht]
  rw [fireDigraphVertex_apply]
  have h1_symm : (u = M.edgeOf (M.rot (ω.head e))) ↔ M.edgeOf (M.rot (ω.head e)) = u := eq_comm
  have h2_symm : (u = M.edgeOf (M.rot (ω.tail e))) ↔ M.edgeOf (M.rot (ω.tail e)) = u := eq_comm
  by_cases hue : u = e
  · subst hue
    rw [ite_eq_left rfl, outdeg_directedMedialGraph, Nat.cast_ofNat, hcard]
    by_cases h1 : M.edgeOf (M.rot (ω.head u)) = u <;>
      by_cases h2 : M.edgeOf (M.rot (ω.tail u)) = u <;>
      simp only [fireMapEdgeVec, Pi.add_apply, Pi.sub_apply, Pi.single_apply,
        h1_symm, h2_symm, h1, h2, ↓reduceIte] <;>
      omega
  · rw [ite_eq_right hue, hcard]
    by_cases h1 : M.edgeOf (M.rot (ω.head e)) = u <;>
      by_cases h2 : M.edgeOf (M.rot (ω.tail e)) = u <;>
      simp only [fireMapEdgeVec, Pi.add_apply, Pi.sub_apply, Pi.single_apply,
        h1_symm, h2_symm, hue, h1, h2, ↓reduceIte] <;>
      omega

/-- Orientation independence of `fireMapEdgeVec`. -/
theorem fireMapEdgeVec_eq_of_orientations (M : PaperLib.RibbonGraph.{u})
    (ω₁ ω₂ : MapOrientation M) (s : M.Edge → ℤ) (e : M.Edge) :
    fireMapEdgeVec M ω₁ s e = fireMapEdgeVec M ω₂ s e := by
  rw [fireMapEdgeVec_eq_fireDigraphVertex M ω₁, fireMapEdgeVec_eq_fireDigraphVertex M ω₂]

/-- Intrinsic edge firing on `MapEdgeChipState M q` (defined canonically without any auxiliary
orientation parameter via `Quotient.out e` and its `edgeRev` mate). -/
def fireMapEdgeState (M : PaperLib.RibbonGraph.{u}) (q : M.Edge)
    (s : MapEdgeChipState M q) (e : M.Edge) (h : CanFireMapEdge M q s e) :
    MapEdgeChipState M q :=
  fireDigraphState (directedMedialGraph M) q s e ((canFireMapEdge_iff_digraph M q s e).mp h)

/-- Underlying vector of `fireMapEdgeState` in terms of `fireMapEdgeVec` for any orientation `ω`.
-/
theorem val_fireMapEdgeState (M : PaperLib.RibbonGraph.{u})
    (ω : MapOrientation M) (q : M.Edge) (s : MapEdgeChipState M q) (e : M.Edge)
    (h : CanFireMapEdge M q s e) :
    (fireMapEdgeState M q s e h).val = fireMapEdgeVec M ω s.val e := by
  rw [fireMapEdgeState, val_fireDigraphState, fireMapEdgeVec_eq_fireDigraphVertex]

/-- Legal sequence of edge firings on a combinatorial map `M` with distinguished edge `q`. -/
inductive ValidMapEdgeFiring (M : PaperLib.RibbonGraph.{u}) (q : M.Edge) :
    MapEdgeChipState M q → List M.Edge → MapEdgeChipState M q → Prop
  | nil (s : MapEdgeChipState M q) : ValidMapEdgeFiring M q s [] s
  | cons {s s' : MapEdgeChipState M q} {e : M.Edge} {es : List M.Edge}
      (he : CanFireMapEdge M q s e)
      (hes : ValidMapEdgeFiring M q (fireMapEdgeState M q s e he) es s') :
      ValidMapEdgeFiring M q s (e :: es) s'

/-- Equivalence of `ValidMapEdgeFiring` on `M` with `ValidDigraphFiring` on
`directedMedialGraph M`. -/
theorem validMapEdgeFiring_iff_digraph (M : PaperLib.RibbonGraph.{u})
    (q : M.Edge) (s s' : MapEdgeChipState M q) (seq : List M.Edge) :
    ValidMapEdgeFiring M q s seq s' ↔
      ValidDigraphFiring (directedMedialGraph M) q s seq s' := by
  induction seq generalizing s with
  | nil =>
    constructor
    · intro h; cases h; exact .nil _
    · intro h; cases h; exact .nil _
  | cons e es ih =>
    constructor
    · intro h
      cases h with
      | cons he hes =>
        exact .cons ((canFireMapEdge_iff_digraph M q s e).mp he) ((ih _).mp hes)
    · intro h
      cases h with
      | cons he hes =>
        exact .cons ((canFireMapEdge_iff_digraph M q s e).mpr he) ((ih _).mpr hes)

/-- Intrinsic criticality predicate for map edge chip-firing (§8): `s(e) < 2` for all `e ≠ q` and
there exists a legal edge-firing sequence returning `s` to itself in which every edge fires once. -/
@[expose]
def IsCriticalMapEdgeState (M : PaperLib.RibbonGraph.{u}) (q : M.Edge)
    (s : MapEdgeChipState M q) : Prop :=
  (∀ e : M.Edge, e ≠ q → s.val e < 2) ∧
    ∃ seq : List M.Edge, (∀ e : M.Edge, seq.count e = 1) ∧ ValidMapEdgeFiring M q s seq s

/-- Equivalence of `IsCriticalMapEdgeState` on a connected map `M` with `IsCriticalDigraphState` on
`directedMedialGraph M`. -/
theorem isCriticalMapEdgeState_iff_digraph {M : PaperLib.RibbonGraph.{u}}
    (hM : IsConnectedMap M) (q : M.Edge) (s : MapEdgeChipState M q) :
    IsCriticalMapEdgeState M q s ↔
      IsCriticalDigraphState (directedMedialGraph M) q s := by
  have hEuler : IsEulerianDigraph (directedMedialGraph M) :=
    (isEulerianDigraph_iff _).mpr
      ((DirectedMultigraph.isBalanced_iff _).mp (isBalanced_directedMedialGraph M))
  have hSC : IsStronglyConnectedDigraph (directedMedialGraph M) :=
    (isStronglyConnectedDigraph_iff _).mpr (isStronglyConnected_directedMedialGraph hM)
  rw [isCriticalDigraphState_iff_onceFiring (directedMedialGraph M) hEuler hSC q s,
    isOnceFiringCriticalDigraphState_iff]
  dsimp only [IsCriticalMapEdgeState]
  refine and_congr ?_ (exists_congr fun seq ↦ and_congr Iff.rfl
    (validMapEdgeFiring_iff_digraph M q s s seq))
  rw [isStableDigraphState_iff]
  exact forall₂_congr fun e _ ↦ by rw [outdeg_directedMedialGraph]; rfl

/-- Every coset modulo `rowSpan (Δ(M⃗(M)))` in `zeroSumSubmodule M.Edge` contains a unique critical
edge state. -/
theorem existsUnique_criticalMapEdgeState_mod_rowSpan {M : PaperLib.RibbonGraph.{u}}
    (hM : IsConnectedMap M) (q : M.Edge) (z : zeroSumSubmodule M.Edge) :
    ∃! s : MapEdgeChipState M q,
      IsCriticalMapEdgeState M q s ∧
        s.val - z.1 ∈ rowSpan ((directedMedialGraph M).outLaplacianMatrix (fun _ ↦ (1 : ℤ))) := by
  have hEuler : IsEulerianDigraph (directedMedialGraph M) :=
    (isEulerianDigraph_iff _).mpr
      ((DirectedMultigraph.isBalanced_iff _).mp (isBalanced_directedMedialGraph M))
  have hSC : IsStronglyConnectedDigraph (directedMedialGraph M) :=
    (isStronglyConnectedDigraph_iff _).mpr (isStronglyConnected_directedMedialGraph hM)
  simpa only [isCriticalMapEdgeState_iff_digraph hM q, ← digraphLaplacian_def]
    using existsUnique_criticalDigraphState_mod_rowSpan (directedMedialGraph M) hEuler hSC q z

/-- **Theorem 8.3 (`\label{psndf1}`, unique critical state per coset)**: for any connected map `M`
with distinguished edge `q`, every coset in `laplacianCriticalGroup M` (`(ℤ^m ∩ 1^⊥) / ⟨Δ(M⃗(M))⟩`)
contains a unique critical edge state. -/
theorem existsUnique_criticalMapEdgeState_in_coset {M : PaperLib.RibbonGraph.{u}}
    (hM : IsConnectedMap M) (q : M.Edge) (c : laplacianCriticalGroup M) :
    ∃! s : MapEdgeChipState M q,
      IsCriticalMapEdgeState M q s ∧ Submodule.Quotient.mk s.toZeroSum = c :=
  existsUnique_coset_of_mod_rowSpan (existsUnique_criticalMapEdgeState_mod_rowSpan hM q) c

/-- **Group of critical edge states of a connected map `M`** (`\label{psndf1}`). -/
abbrev CriticalMapEdgeGroup (M : PaperLib.RibbonGraph.{u})
    (_hM : IsConnectedMap M) (q : M.Edge) : Type u :=
  CriticalCosetGroup
    ((directedMedialGraph M).outLaplacianMatrix (fun _ ↦ (1 : ℤ))) q
    (IsCriticalMapEdgeState M q)

noncomputable instance instAddCommGroupCriticalMapEdgeGroup (M : PaperLib.RibbonGraph.{u})
    (hM : IsConnectedMap M) (q : M.Edge) :
    AddCommGroup (CriticalMapEdgeGroup M hM q) :=
  CriticalCosetGroup.addCommGroup (existsUnique_criticalMapEdgeState_in_coset hM q)

/-- Addition in `CriticalMapEdgeGroup M hM q` represents the coset of `s₁.state + s₂.state`. -/
@[simp]
theorem coset_add_criticalMapEdgeGroup {M : PaperLib.RibbonGraph.{u}}
    {hM : IsConnectedMap M} {q : M.Edge}
    (s₁ s₂ : CriticalMapEdgeGroup M hM q) :
    (Submodule.Quotient.mk (s₁ + s₂).state.toZeroSum : laplacianCriticalGroup M) =
      Submodule.Quotient.mk s₁.state.toZeroSum + Submodule.Quotient.mk s₂.state.toZeroSum :=
  CriticalCosetGroup.mk_add (existsUnique_criticalMapEdgeState_in_coset hM q) s₁ s₂

/-- Canonical isomorphism `CriticalMapEdgeGroup M hM q ≃+ laplacianCriticalGroup M`. -/
noncomputable def criticalMapEdgeGroupEquivLaplacian {M : PaperLib.RibbonGraph.{u}}
    (hM : IsConnectedMap M) (q : M.Edge) :
    CriticalMapEdgeGroup M hM q ≃+ laplacianCriticalGroup M :=
  CriticalCosetGroup.equivZeroSumCokernel (existsUnique_criticalMapEdgeState_in_coset hM q)

/-- **Theorem 8.3 (`\label{psndf1}`, isomorphism with `K(M)`)**: for any connected map `M` with
distinguished edge `q`, the critical-state group `CriticalMapEdgeGroup M hM q` of the map edge
chip-firing game is isomorphic to `mapCriticalGroup M`. -/
noncomputable def criticalMapEdgeGroupEquivMapCriticalGroup {M : PaperLib.RibbonGraph.{u}}
    (hM : IsConnectedMap M) (q : M.Edge) :
    CriticalMapEdgeGroup M hM q ≃+ mapCriticalGroup M :=
  (criticalMapEdgeGroupEquivLaplacian hM q).trans (mapCriticalGroupEquivLaplacian hM).symm

end Papers.arxiv_2308_13342
