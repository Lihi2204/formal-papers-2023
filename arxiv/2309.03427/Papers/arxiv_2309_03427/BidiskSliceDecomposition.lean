module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João Marcos R. do Carmo, Marcos S.
   Ferreira, "On the invariant subspace problem via universal Toeplitz operators on the Hardy
   space $H^{2}(\\mathbb{D}^{2})$", arXiv:2309.03427v1, https://arxiv.org/abs/2309.03427v1, DOI:
   https://doi.org/10.1007/s00574-024-00386-8. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.HardySpace.Beurling
public import Papers.arxiv_2309_03427.PolydiscHardyToeplitz

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Orthogonal Slice Decomposition of $H^2(\mathbb{D}^2)$ and Reducing Subspaces

This module develops under standard Lean axioms the orthogonal decomposition
$H^2(\mathbb{D}^2) = \bigoplus_{n=0}^\infty H_n$ with $H_n = H^2(z) w^n$, the slice projections
$P_n$, the lifting of one-dimensional boundary symbols $\varphi \in L^\infty(\mathbb{T})$ to
two-dimensional symbols $\varphi(z) \in L^\infty(\mathbb{T}^2)$, and the reducing-subspace
identities for $T_\varphi$ and $T_\varphi^*$ from Sections 2.1 and 4 of J. M. R. do Carmo and
M. S. Ferreira, *On the invariant subspace problem via universal Toeplitz operators on the Hardy
space $H^2(\mathbb{D}^2)$* (`arXiv:2309.03427`).

## Main declarations

- `Papers.«arxiv-2309.03427».bidiskSliceSubspace`, `Papers.«arxiv-2309.03427».embedSlice`,
  `Papers.«arxiv-2309.03427».sliceCoord`, `Papers.«arxiv-2309.03427».bidiskSliceProj`,
  `Papers.«arxiv-2309.03427».inner_eq_zero_of_mem_bidiskSliceSubspace`,
  `Papers.«arxiv-2309.03427».hasSum_bidiskSliceProj`,
  `Papers.«arxiv-2309.03427».hasSum_norm_sq_bidiskSliceProj`
- `Papers.«arxiv-2309.03427».liftDiskSymbol`,
  `Papers.«arxiv-2309.03427».mem_polydiscMultiplierAlgebra_two_liftDiskSymbol`
- `Papers.«arxiv-2309.03427».bidiskToeplitz_liftDiskSymbol_embedSlice`,
  `Papers.«arxiv-2309.03427».adjoint_bidiskToeplitz_liftDiskSymbol_embedSlice`,
  `Papers.«arxiv-2309.03427».hasSum_bidiskToeplitz_liftDiskSymbol`,
  `Papers.«arxiv-2309.03427».hasSum_adjoint_bidiskToeplitz_liftDiskSymbol`,
  `Papers.«arxiv-2309.03427».bidiskSliceProj_comp_adjoint_bidiskToeplitz_liftDiskSymbol`,
  `Papers.«arxiv-2309.03427».bidiskSliceProj_comp_bidiskToeplitz_liftDiskSymbol`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2309.03427`):
- Section 2.1 (lines 136–146): `bidiskSliceSubspace`, `embedSlice`, `sliceCoord`,
  `bidiskSliceProj`, `inner_eq_zero_of_mem_bidiskSliceSubspace`, `hasSum_bidiskSliceProj`,
  `hasSum_norm_sq_bidiskSliceProj`.
- Section 4 (Proposition 9, Remark 10, Lemma 11, lines 216–258):
  `bidiskToeplitz_liftDiskSymbol_embedSlice`,
  `adjoint_bidiskToeplitz_liftDiskSymbol_embedSlice`, `hasSum_bidiskToeplitz_liftDiskSymbol`,
  `hasSum_adjoint_bidiskToeplitz_liftDiskSymbol`,
  `bidiskSliceProj_comp_adjoint_bidiskToeplitz_liftDiskSymbol`,
  `bidiskSliceProj_comp_bidiskToeplitz_liftDiskSymbol`.
-/

public section

noncomputable section

open Complex ContinuousLinearMap Filter MeasureTheory Metric Set Submodule
  TopologicalSpace Topology UnitAddTorus
open scoped ComplexConjugate ENNReal InnerProduct InnerProductSpace NNReal

namespace Papers.arxiv_2309_03427

open scoped Papers.arxiv_2309_03427

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)

/-! ### Section 1: Orthogonal Slice Decomposition $H^2(\mathbb{D}^2) = \bigoplus_{n=0}^\infty H_n$
-/

/-- The `n`-th horizontal slice subspace $H_n = H^2(z) w^n \subseteq H^2(\mathbb{D}^2)$, generated
by the Fourier modes `![m, n]` (`m : ℕ`). -/
@[expose] def bidiskSliceSubspace (n : ℕ) : Submodule ℂ BidiskHardySpace :=
  (Submodule.span ℂ (Set.range fun m : ℕ ↦ polydiscHardyBasis 2 ![m, n])).topologicalClosure

/-- Definitional unfolding of `bidiskSliceSubspace`. -/
theorem bidiskSliceSubspace_def (n : ℕ) :
    bidiskSliceSubspace n =
      (Submodule.span ℂ
        (Set.range fun m : ℕ ↦ polydiscHardyBasis 2 ![m, n])).topologicalClosure :=
  rfl

/-- `bidiskSliceSubspace n` is closed in `BidiskHardySpace`. -/
theorem isClosed_bidiskSliceSubspace (n : ℕ) :
    IsClosed (bidiskSliceSubspace n : Set BidiskHardySpace) :=
  Submodule.isClosed_topologicalClosure _

/-- `bidiskSliceSubspace n` is complete. -/
instance instCompleteSpaceBidiskSliceSubspace (n : ℕ) : CompleteSpace (bidiskSliceSubspace n) :=
  (isClosed_bidiskSliceSubspace n).completeSpace_coe

/-- Every mode `polydiscHardyBasis 2 ![m, n]` belongs to `bidiskSliceSubspace n`. -/
theorem polydiscHardyBasis_mem_bidiskSliceSubspace (m n : ℕ) :
    polydiscHardyBasis 2 ![m, n] ∈ bidiskSliceSubspace n :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨m, rfl⟩)

private def sliceModeFun (n : ℕ) (m : ℕ) : Fin 2 → ℕ := ![m, n]

private lemma injective_sliceModeFun (n : ℕ) : Function.Injective (sliceModeFun n) :=
  fun _ _ h ↦ by simpa [sliceModeFun] using congr_fun h 0

private lemma mem_range_sliceModeFun_iff (n : ℕ) (k : Fin 2 → ℕ) :
    k ∈ Set.range (sliceModeFun n) ↔ k 1 = n := by
  refine ⟨?_, fun hk ↦ ⟨k 0, by ext i; fin_cases i <;> simp [sliceModeFun, hk]⟩⟩
  rintro ⟨m, rfl⟩; simp [sliceModeFun]

private lemma memℓp_embedSliceSeq (n : ℕ) (f : TauCeti.HardySpace) :
    Memℓp (fun k : Fin 2 → ℕ ↦ if k 1 = n then TauCeti.hardyBasis.repr f (k 0) else 0) 2 := by
  refine memℓp_gen ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  have hsum_1d : Summable fun m : ℕ ↦ ‖TauCeti.hardyBasis.repr f m‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp (TauCeti.hardyBasis.repr f)).summable (by norm_num)
  refine ((injective_sliceModeFun n).summable_iff (fun k ↦ by
    intro hk
    have hkn : k 1 ≠ n := fun h ↦ hk ((mem_range_sliceModeFun_iff n k).mpr h)
    rw [ite_eq_right hkn, norm_zero, sq, mul_zero])).mp (hsum_1d.congr fun m ↦ ?_)
  simp [sliceModeFun]

private def embedSliceSeq (n : ℕ) (f : TauCeti.HardySpace) : lp (fun _ : Fin 2 → ℕ ↦ ℂ) 2 :=
  ⟨fun k : Fin 2 → ℕ ↦ if k 1 = n then TauCeti.hardyBasis.repr f (k 0) else 0,
    memℓp_embedSliceSeq n f⟩

private lemma norm_embedSliceSeq (n : ℕ) (f : TauCeti.HardySpace) :
    ‖embedSliceSeq n f‖ = ‖f‖ := by
  have h1 := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (embedSliceSeq n f)
  have h2 := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (TauCeti.hardyBasis.repr f)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map] at h1 h2
  have htsum :
      (∑' k : Fin 2 → ℕ, ‖embedSliceSeq n f k‖ ^ 2) =
        ∑' m : ℕ, ‖TauCeti.hardyBasis.repr f m‖ ^ 2 := by
    refine ((injective_sliceModeFun n).tsum_eq fun k hk ↦ ?_).symm.trans ?_
    · rw [mem_range_sliceModeFun_iff]
      by_contra hkn
      apply hk
      change ‖if k 1 = n then TauCeti.hardyBasis.repr f (k 0) else 0‖ ^ 2 = 0
      rw [ite_eq_right hkn, norm_zero, sq, mul_zero]
    · exact tsum_congr fun m ↦ by simp [embedSliceSeq, sliceModeFun]
  have hsq : ‖embedSliceSeq n f‖ ^ 2 = ‖f‖ ^ 2 := h1.trans (htsum.trans h2.symm)
  nlinarith [norm_nonneg (embedSliceSeq n f), norm_nonneg f]

/-- Isometric linear embedding $f(z) \mapsto f(z) w^n$ of $H^2(\mathbb{D})$ onto the $n$-th
horizontal slice $H_n \subseteq H^2(\mathbb{D}^2)$. -/
def embedSlice (n : ℕ) : TauCeti.HardySpace →ₗᵢ[ℂ] BidiskHardySpace where
  toFun f := (polydiscHardyBasis 2).repr.symm (embedSliceSeq n f)
  map_add' f g := by
    apply (polydiscHardyBasis 2).repr.injective
    apply lp.ext; funext k
    simp only [LinearIsometryEquiv.apply_symm_apply, map_add, lp.coeFn_add, Pi.add_apply]
    change (if k 1 = n then TauCeti.hardyBasis.repr (f + g) (k 0) else 0) =
      (if k 1 = n then TauCeti.hardyBasis.repr f (k 0) else 0) +
        (if k 1 = n then TauCeti.hardyBasis.repr g (k 0) else 0)
    split_ifs <;> simp
  map_smul' c f := by
    apply (polydiscHardyBasis 2).repr.injective
    apply lp.ext; funext k
    simp only [LinearIsometryEquiv.apply_symm_apply, map_smul, lp.coeFn_smul, Pi.smul_apply,
      RingHom.id_apply, smul_eq_mul]
    change (if k 1 = n then TauCeti.hardyBasis.repr (c • f) (k 0) else 0) =
      c * (if k 1 = n then TauCeti.hardyBasis.repr f (k 0) else 0)
    split_ifs <;> simp
  norm_map' f := by
    change ‖(polydiscHardyBasis 2).repr.symm (embedSliceSeq n f)‖ = ‖f‖
    rw [LinearIsometryEquiv.norm_map, norm_embedSliceSeq]

@[simp, grind =]
theorem polydiscHardyBasis_repr_embedSlice (n : ℕ) (f : TauCeti.HardySpace) (k : Fin 2 → ℕ) :
    (polydiscHardyBasis 2).repr (embedSlice n f) k =
      if k 1 = n then TauCeti.hardyBasis.repr f (k 0) else 0 := by
  change (polydiscHardyBasis 2).repr ((polydiscHardyBasis 2).repr.symm (embedSliceSeq n f)) k = _
  rw [LinearIsometryEquiv.apply_symm_apply]; rfl

/-- `embedSlice n` sends the `m`-th 1D Hardy basis vector to `polydiscHardyBasis 2 ![m, n]`. -/
@[simp, grind =]
theorem embedSlice_hardyBasis (n m : ℕ) :
    embedSlice n (TauCeti.hardyBasis m) = polydiscHardyBasis 2 ![m, n] := by
  apply (polydiscHardyBasis 2).repr.injective
  apply lp.ext; funext k
  rw [polydiscHardyBasis_repr_embedSlice, HilbertBasis.repr_self, HilbertBasis.repr_self,
    lp.single_apply, lp.single_apply, Pi.single_apply, Pi.single_apply]
  by_cases h1 : k 1 = n
  · rw [ite_eq_left h1]
    by_cases h0 : k 0 = m
    · have hk : k = ![m, n] := by ext i; fin_cases i <;> simp [h0, h1]
      rw [ite_eq_left h0, ite_eq_left hk]
    · have hk : k ≠ ![m, n] := fun h ↦ h0 (by simpa using congr_fun h 0)
      rw [ite_eq_right h0, ite_eq_right hk]
  · have hk : k ≠ ![m, n] := fun h ↦ h1 (by simpa using congr_fun h 1)
    rw [ite_eq_right h1, ite_eq_right hk]

/-- Every embedded slice vector `embedSlice n f` belongs to `bidiskSliceSubspace n`. -/
theorem embedSlice_mem_bidiskSliceSubspace (n : ℕ) (f : TauCeti.HardySpace) :
    embedSlice n f ∈ bidiskSliceSubspace n := by
  have hsum : HasSum (fun m : ℕ ↦ TauCeti.hardyBasis.repr f m • polydiscHardyBasis 2 ![m, n])
      (embedSlice n f) := by
    have hs := (embedSlice n).toContinuousLinearMap.hasSum (TauCeti.hardyBasis.hasSum_repr f)
    refine hs.congr_fun fun m ↦ ?_
    simp only [LinearIsometry.coe_toContinuousLinearMap, map_smul, embedSlice_hardyBasis]
  refine (isClosed_bidiskSliceSubspace n).mem_of_tendsto hsum.tendsto_sum_nat
    (Eventually.of_forall fun s ↦ (bidiskSliceSubspace n).sum_mem fun m _ ↦ ?_)
  exact (bidiskSliceSubspace n).smul_mem _ (polydiscHardyBasis_mem_bidiskSliceSubspace m n)

/-- The range of `embedSlice n` equals `bidiskSliceSubspace n`. -/
theorem range_embedSlice (n : ℕ) :
    LinearMap.range (embedSlice n : TauCeti.HardySpace →ₗ[ℂ] BidiskHardySpace) =
      bidiskSliceSubspace n := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨f, rfl⟩; exact embedSlice_mem_bidiskSliceSubspace n f
  · rw [bidiskSliceSubspace_def]
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨m, rfl⟩
      exact ⟨TauCeti.hardyBasis m, embedSlice_hardyBasis n m⟩
    · rw [LinearMap.coe_range]
      exact (embedSlice n).isometry.isClosedEmbedding.isClosed_range

/-- On `unitPolydisc 2`, `(embedSlice n f).diskFunction z = f.diskFunction (z 0) * z 1 ^ n`. -/
theorem diskFunction_embedSlice (n : ℕ) (f : TauCeti.HardySpace)
    {z : Fin 2 → ℂ} (hz : z ∈ unitPolydisc 2) :
    (embedSlice n f).diskFunction z = f.diskFunction (z 0) * z 1 ^ n := by
  have hz0 : ‖z 0‖ < 1 := mem_unitPolydisc_iff.mp hz 0
  have h1d := (f.hasSum_diskFunction hz0).mul_right (z 1 ^ n)
  have hcomp : HasSum
      ((fun k : Fin 2 → ℕ ↦ (polydiscHardyBasis 2).repr (embedSlice n f) k *
        ∏ i : Fin 2, z i ^ k i) ∘ sliceModeFun n)
      (f.diskFunction (z 0) * z 1 ^ n) := by
    refine h1d.congr_fun fun m ↦ ?_
    simp [sliceModeFun, TauCeti.hardyBasis_repr, Fin.prod_univ_two, mul_assoc]
  have hvanish : ∀ k ∉ Set.range (sliceModeFun n),
      (polydiscHardyBasis 2).repr (embedSlice n f) k * ∏ i : Fin 2, z i ^ k i = 0 := by
    intro k hk
    have hkn : k 1 ≠ n := fun h ↦ hk ((mem_range_sliceModeFun_iff n k).mpr h)
    rw [polydiscHardyBasis_repr_embedSlice, ite_eq_right hkn, zero_mul]
  exact ((embedSlice n f).hasSum_diskFunction hz).unique
    (((injective_sliceModeFun n).hasSum_iff hvanish).mp hcomp)

private lemma memℓp_sliceCoordSeq (n : ℕ) (g : BidiskHardySpace) :
    Memℓp (fun m : ℕ ↦ (polydiscHardyBasis 2).repr g ![m, n]) 2 := by
  refine memℓp_gen ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  have hsum_2d : Summable fun k : Fin 2 → ℕ ↦ ‖(polydiscHardyBasis 2).repr g k‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp ((polydiscHardyBasis 2).repr g)).summable (by norm_num)
  exact hsum_2d.comp_injective (injective_sliceModeFun n)

private def sliceCoordLM (n : ℕ) : BidiskHardySpace →ₗ[ℂ] TauCeti.HardySpace where
  toFun g := TauCeti.hardyBasis.repr.symm
    ⟨fun m : ℕ ↦ (polydiscHardyBasis 2).repr g ![m, n], memℓp_sliceCoordSeq n g⟩
  map_add' f g := by
    apply TauCeti.hardyBasis.repr.injective
    apply lp.ext; funext m
    simp only [LinearIsometryEquiv.apply_symm_apply, map_add, lp.coeFn_add, Pi.add_apply]
  map_smul' c f := by
    apply TauCeti.hardyBasis.repr.injective
    apply lp.ext; funext m
    simp only [LinearIsometryEquiv.apply_symm_apply, map_smul, lp.coeFn_smul, Pi.smul_apply,
      RingHom.id_apply]

/-- Bounded linear slice extraction map `sliceCoord n : BidiskHardySpace →L[ℂ] TauCeti.HardySpace`
sending `g(z, w) = ∑_{n=0}^∞ g_n(z) w^n` to `g_n ∈ H^2(𝕋)`. -/
def sliceCoord (n : ℕ) : BidiskHardySpace →L[ℂ] TauCeti.HardySpace :=
  (sliceCoordLM n).mkContinuous 1 fun g ↦ by
    rw [one_mul]
    have h1 := lp.norm_rpow_eq_tsum (p := 2) (by norm_num)
      (TauCeti.hardyBasis.repr (sliceCoordLM n g))
    have h2 := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) ((polydiscHardyBasis 2).repr g)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map] at h1 h2
    have hsum_2d : Summable fun k : Fin 2 → ℕ ↦ ‖(polydiscHardyBasis 2).repr g k‖ ^ 2 := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
        (lp.memℓp ((polydiscHardyBasis 2).repr g)).summable (by norm_num)
    have hsum_1d : Summable fun m : ℕ ↦ ‖(polydiscHardyBasis 2).repr g (sliceModeFun n m)‖ ^ 2 :=
      hsum_2d.comp_injective (injective_sliceModeFun n)
    have hle : ‖sliceCoordLM n g‖ ^ 2 ≤ ‖g‖ ^ 2 := by
      rw [h1, h2]
      refine le_trans (le_of_eq (tsum_congr fun m ↦ ?_))
        (hsum_1d.tsum_le_tsum_of_inj (sliceModeFun n) (injective_sliceModeFun n)
          (fun _ _ ↦ sq_nonneg _) (fun _ ↦ rfl.le) hsum_2d)
      simp [sliceCoordLM, sliceModeFun]
    nlinarith [norm_nonneg (sliceCoordLM n g), norm_nonneg g]

@[simp, grind =]
theorem hardyBasis_repr_sliceCoord (n : ℕ) (g : BidiskHardySpace) (m : ℕ) :
    TauCeti.hardyBasis.repr (sliceCoord n g) m = (polydiscHardyBasis 2).repr g ![m, n] := by
  change TauCeti.hardyBasis.repr (sliceCoordLM n g) m = _
  simp [sliceCoordLM]

/-- Operator norm bound `‖sliceCoord n g‖ ≤ ‖g‖`. -/
theorem norm_sliceCoord_le (n : ℕ) (g : BidiskHardySpace) : ‖sliceCoord n g‖ ≤ ‖g‖ :=
  ((sliceCoord n).le_opNorm g).trans
    (mul_le_of_le_one_left (norm_nonneg g) (LinearMap.mkContinuous_norm_le _ zero_le_one _))

@[simp, grind =]
theorem sliceCoord_embedSlice (n : ℕ) (f : TauCeti.HardySpace) :
    sliceCoord n (embedSlice n f) = f := by
  apply TauCeti.hardyBasis.repr.injective
  apply lp.ext; funext m
  rw [hardyBasis_repr_sliceCoord, polydiscHardyBasis_repr_embedSlice]
  simp

@[simp, grind =]
theorem sliceCoord_embedSlice_of_ne {m n : ℕ} (hmn : m ≠ n) (f : TauCeti.HardySpace) :
    sliceCoord n (embedSlice m f) = 0 := by
  apply TauCeti.hardyBasis.repr.injective
  apply lp.ext; funext k
  rw [hardyBasis_repr_sliceCoord, polydiscHardyBasis_repr_embedSlice,
    ite_eq_right (by simp [hmn.symm]), map_zero, lp.coeFn_zero, Pi.zero_apply]

/-- `sliceCoord n` is the Hilbert-space adjoint of `embedSlice n`. -/
theorem inner_embedSlice (n : ℕ) (f : TauCeti.HardySpace) (g : BidiskHardySpace) :
    ⟪embedSlice n f, g⟫_ℂ = ⟪f, sliceCoord n g⟫_ℂ := by
  rw [← (polydiscHardyBasis 2).repr.inner_map_map, ← TauCeti.hardyBasis.repr.inner_map_map,
    lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine ((injective_sliceModeFun n).tsum_eq fun k hk ↦ ?_).symm.trans ?_
  · rw [mem_range_sliceModeFun_iff]
    by_contra hkn
    apply hk
    rw [polydiscHardyBasis_repr_embedSlice, ite_eq_right hkn, inner_zero_left]
  · exact tsum_congr fun m ↦ by simp [sliceModeFun, RCLike.inner_apply]

/-- Orthogonal projection $P_n : H^2(\mathbb{D}^2) \to H_n$ onto the $n$-th horizontal slice
$H_n = H^2(z) w^n$. -/
@[expose] def bidiskSliceProj (n : ℕ) : BidiskHardySpace →L[ℂ] BidiskHardySpace :=
  (embedSlice n).toContinuousLinearMap.comp (sliceCoord n)

/-- Definitional unfolding of `bidiskSliceProj`. -/
theorem bidiskSliceProj_def (n : ℕ) (g : BidiskHardySpace) :
    bidiskSliceProj n g = embedSlice n (sliceCoord n g) := rfl

@[simp, grind =]
theorem polydiscHardyBasis_repr_bidiskSliceProj (n : ℕ) (g : BidiskHardySpace) (k : Fin 2 → ℕ) :
    (polydiscHardyBasis 2).repr (bidiskSliceProj n g) k =
      if k 1 = n then (polydiscHardyBasis 2).repr g k else 0 := by
  rw [bidiskSliceProj_def, polydiscHardyBasis_repr_embedSlice, hardyBasis_repr_sliceCoord]
  split_ifs with hk
  · exact congrArg ((polydiscHardyBasis 2).repr g) (by ext i; fin_cases i <;> simp [hk])
  · rfl

@[simp, grind =]
theorem bidiskSliceProj_apply_embedSlice (n : ℕ) (f : TauCeti.HardySpace) :
    bidiskSliceProj n (embedSlice n f) = embedSlice n f := by
  rw [bidiskSliceProj_def, sliceCoord_embedSlice]

@[simp, grind =]
theorem bidiskSliceProj_apply_embedSlice_of_ne {m n : ℕ} (hmn : m ≠ n) (f : TauCeti.HardySpace) :
    bidiskSliceProj n (embedSlice m f) = 0 := by
  rw [bidiskSliceProj_def, sliceCoord_embedSlice_of_ne hmn f, map_zero]

/-- `bidiskSliceProj n g` always lies in `bidiskSliceSubspace n`. -/
theorem bidiskSliceProj_mem_bidiskSliceSubspace (n : ℕ) (g : BidiskHardySpace) :
    bidiskSliceProj n g ∈ bidiskSliceSubspace n :=
  embedSlice_mem_bidiskSliceSubspace n (sliceCoord n g)

/-- The range of `bidiskSliceProj n` equals `bidiskSliceSubspace n`. -/
theorem range_bidiskSliceProj (n : ℕ) :
    LinearMap.range (bidiskSliceProj n : BidiskHardySpace →ₗ[ℂ] BidiskHardySpace) =
      bidiskSliceSubspace n := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨g, hg⟩; rw [← hg]; exact bidiskSliceProj_mem_bidiskSliceSubspace n g
  · rw [← range_embedSlice n]; rintro _ ⟨f, hf⟩
    rw [← hf]
    exact ⟨embedSlice n f, bidiskSliceProj_apply_embedSlice n f⟩

/-- `bidiskSliceProj n` fixes `g` if and only if `g ∈ bidiskSliceSubspace n`. -/
@[simp]
theorem bidiskSliceProj_eq_self_iff_mem (n : ℕ) (g : BidiskHardySpace) :
    bidiskSliceProj n g = g ↔ g ∈ bidiskSliceSubspace n := by
  refine ⟨fun h ↦ h ▸ bidiskSliceProj_mem_bidiskSliceSubspace n g, fun hg ↦ ?_⟩
  rw [← range_embedSlice n] at hg
  rcases hg with ⟨f, hf⟩
  rw [← hf]
  exact bidiskSliceProj_apply_embedSlice n f

/-- `bidiskSliceProj n` is idempotent. -/
@[simp]
theorem bidiskSliceProj_comp_self (n : ℕ) :
    (bidiskSliceProj n).comp (bidiskSliceProj n) = bidiskSliceProj n :=
  ContinuousLinearMap.ext fun g ↦ bidiskSliceProj_apply_embedSlice n (sliceCoord n g)

/-- `bidiskSliceProj n` is self-adjoint. -/
@[simp]
theorem adjoint_bidiskSliceProj (n : ℕ) :
    (bidiskSliceProj n)† = bidiskSliceProj n :=
  ContinuousLinearMap.ext fun g ↦ ext_inner_right ℂ fun f ↦ by
    calc ⟪((bidiskSliceProj n)†) g, f⟫_ℂ
        = ⟪g, embedSlice n (sliceCoord n f)⟫_ℂ := adjoint_inner_left (bidiskSliceProj n) f g
      _ = starRingEnd ℂ ⟪embedSlice n (sliceCoord n f), g⟫_ℂ := (inner_conj_symm _ _).symm
      _ = starRingEnd ℂ ⟪sliceCoord n f, sliceCoord n g⟫_ℂ := by rw [inner_embedSlice]
      _ = ⟪sliceCoord n g, sliceCoord n f⟫_ℂ := inner_conj_symm _ _
      _ = ⟪embedSlice n (sliceCoord n g), f⟫_ℂ := (inner_embedSlice n _ f).symm

/-- Operator norm bound `‖bidiskSliceProj n‖ ≤ 1`. -/
theorem norm_bidiskSliceProj_le (n : ℕ) : ‖bidiskSliceProj n‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun g ↦ by
    rw [one_mul, bidiskSliceProj_def, (embedSlice n).norm_map]
    exact norm_sliceCoord_le n g

/-- Distinct horizontal slices $H_m$ and $H_n$ ($m \neq n$) are mutually orthogonal. -/
theorem inner_eq_zero_of_mem_bidiskSliceSubspace {m n : ℕ} (hmn : m ≠ n)
    {u v : BidiskHardySpace} (hu : u ∈ bidiskSliceSubspace m) (hv : v ∈ bidiskSliceSubspace n) :
    ⟪u, v⟫_ℂ = 0 := by
  rw [← range_embedSlice m] at hu; rw [← range_embedSlice n] at hv
  rcases hu with ⟨f, hf⟩; rcases hv with ⟨g, hg⟩
  rw [← hf, ← hg]
  change ⟪embedSlice m f, embedSlice n g⟫_ℂ = 0
  rw [inner_embedSlice, sliceCoord_embedSlice_of_ne hmn.symm, inner_zero_right]

/-- **Pythagorean norm identity.** $\|g\|^2 = \sum_{n=0}^\infty \|P_n g\|^2$ for every
$g \in H^2(\mathbb{D}^2)$. -/
theorem hasSum_norm_sq_bidiskSliceProj (g : BidiskHardySpace) :
    HasSum (fun n : ℕ ↦ ‖bidiskSliceProj n g‖ ^ 2) (‖g‖ ^ 2) := by
  have h2d := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) ((polydiscHardyBasis 2).repr g)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map] at h2d
  let e : (Σ _ : ℕ, ℕ) ≃ (Fin 2 → ℕ) :=
    { toFun := fun p ↦ ![p.2, p.1]
      invFun := fun k ↦ ⟨k 1, k 0⟩
      left_inv := fun ⟨n, m⟩ ↦ by simp
      right_inv := fun k ↦ by ext i; fin_cases i <;> simp }
  have hsig : HasSum (fun p : Σ _ : ℕ, ℕ ↦ ‖(polydiscHardyBasis 2).repr g ![p.2, p.1]‖ ^ 2)
      (‖g‖ ^ 2) :=
    (e.hasSum_iff.mpr h2d).congr_fun fun _ ↦ rfl
  refine hsig.sigma fun n ↦ ?_
  have hs := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    (TauCeti.hardyBasis.repr (sliceCoord n g))
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map] at hs
  rw [bidiskSliceProj_def, (embedSlice n).norm_map]
  exact hs.congr_fun fun m ↦ by simp

/-- **Orthogonal slice expansion.** Every $g \in H^2(\mathbb{D}^2)$ equals the unconditional sum
$\sum_{n=0}^\infty P_n g$ in `BidiskHardySpace`. -/
theorem hasSum_bidiskSliceProj (g : BidiskHardySpace) :
    HasSum (fun n : ℕ ↦ bidiskSliceProj n g) g := by
  have hinner_self (n : ℕ) :
      ⟪bidiskSliceProj n g, g⟫_ℂ = ((‖bidiskSliceProj n g‖ ^ 2 : ℝ) : ℂ) := by
    rw [bidiskSliceProj_def, inner_embedSlice, inner_self_eq_norm_sq_to_K,
      (embedSlice n).norm_map]
    push_cast; rfl
  have hinner_pair {m n : ℕ} (hmn : m ≠ n) :
      ⟪bidiskSliceProj m g, bidiskSliceProj n g⟫_ℂ = 0 :=
    inner_eq_zero_of_mem_bidiskSliceSubspace hmn (bidiskSliceProj_mem_bidiskSliceSubspace m g)
      (bidiskSliceProj_mem_bidiskSliceSubspace n g)
  have hpyth (s : Finset ℕ) :
      ‖g - ∑ n ∈ s, bidiskSliceProj n g‖ ^ 2 = ‖g‖ ^ 2 - ∑ n ∈ s, ‖bidiskSliceProj n g‖ ^ 2 := by
    rw [norm_sub_sq (𝕜 := ℂ),
      norm_sq_eq_re_inner (𝕜 := ℂ) (∑ n ∈ s, bidiskSliceProj n g), inner_sum, sum_inner]
    have h0 : (∑ i ∈ s, ⟪bidiskSliceProj i g, ∑ n ∈ s, bidiskSliceProj n g⟫_ℂ) =
        ∑ i ∈ s, ∑ n ∈ s, ⟪bidiskSliceProj i g, bidiskSliceProj n g⟫_ℂ :=
      Finset.sum_congr rfl fun i _ ↦ inner_sum _ _ _
    rw [h0]
    have h1 : (∑ n ∈ s, ⟪g, bidiskSliceProj n g⟫_ℂ).re = ∑ n ∈ s, ‖bidiskSliceProj n g‖ ^ 2 := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← inner_conj_symm, hinner_self, Complex.conj_ofReal, Complex.ofReal_re]
    have h2 : (∑ n ∈ s, ⟪bidiskSliceProj n g, g⟫_ℂ).re = ∑ n ∈ s, ‖bidiskSliceProj n g‖ ^ 2 := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [hinner_self, Complex.ofReal_re]
    have h3 : (∑ n ∈ s, ∑ m ∈ s, ⟪bidiskSliceProj n g, bidiskSliceProj m g⟫_ℂ).re =
        ∑ n ∈ s, ‖bidiskSliceProj n g‖ ^ 2 := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [Finset.sum_eq_single n (fun m _ hmn ↦ hinner_pair hmn.symm) (fun h ↦ (h hn).elim),
        inner_self_eq_norm_sq_to_K]
      norm_cast
    simp only [RCLike.re_to_complex]
    linarith
  have hhas : Tendsto (fun s : Finset ℕ ↦ ∑ n ∈ s, ‖bidiskSliceProj n g‖ ^ 2)
      atTop (𝓝 (‖g‖ ^ 2)) :=
    hasSum_norm_sq_bidiskSliceProj g
  have hlim_sq :
      Tendsto (fun s : Finset ℕ ↦ ‖g - ∑ n ∈ s, bidiskSliceProj n g‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [hpyth]
    have hsub := (tendsto_const_nhds (x := ‖g‖ ^ 2)).sub hhas
    rwa [sub_self] at hsub
  have hlim_norm :
      Tendsto (fun s : Finset ℕ ↦ ‖(∑ n ∈ s, bidiskSliceProj n g) - g‖) atTop (𝓝 0) := by
    simpa only [norm_sub_rev, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hlim_sq.sqrt
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hlim_norm

/-- If every slice projection `bidiskSliceProj n g` vanishes, then `g = 0`. -/
theorem eq_zero_of_forall_bidiskSliceProj_eq_zero {g : BidiskHardySpace}
    (hg : ∀ n : ℕ, bidiskSliceProj n g = 0) : g = 0 :=
  (hasSum_bidiskSliceProj g).unique (by simp [hg])

/-! ### Section 2: Lifting 1D Boundary Symbols $\varphi \in L^\infty(\mathbb{T})$ to
$L^\infty(\mathbb{T}^2)$ -/

private lemma measurePreserving_evalZero :
    MeasurePreserving (fun θ : UnitAddTorus (Fin 2) ↦ θ 0) (torusHaar 2) μT :=
  MeasureTheory.measurePreserving_fst.comp (MeasureTheory.measurePreserving_finTwoArrow μT)

/-- Canonical lifting of a 1D essentially bounded symbol `φ ∈ L^∞(𝕋)` to a 2D symbol
`φ(z) ∈ L^\infty(𝕋²)` depending only on the first torus coordinate. -/
def liftDiskSymbol (φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    Lp ℂ ∞ (torusHaar 2) :=
  ((Lp.memLp φ).comp_measurePreserving measurePreserving_evalZero).toLp
    (fun θ : UnitAddTorus (Fin 2) ↦ φ (θ 0))

/-- Almost-everywhere evaluation of `liftDiskSymbol φ` at `(θ 0, θ 1)`. -/
theorem coeFn_liftDiskSymbol (φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    (liftDiskSymbol φ : UnitAddTorus (Fin 2) → ℂ) =ᵐ[torusHaar 2] fun θ ↦ φ (θ 0) :=
  ((Lp.memLp φ).comp_measurePreserving measurePreserving_evalZero).coeFn_toLp

@[simp]
theorem norm_liftDiskSymbol (φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    ‖liftDiskSymbol φ‖ = ‖φ‖ := by
  rw [Lp.norm_def, eLpNorm_congr_ae (coeFn_liftDiskSymbol φ)]
  change (eLpNorm ((φ : UnitAddCircle → ℂ) ∘ fun θ : UnitAddTorus (Fin 2) ↦ θ 0)
    ∞ (torusHaar 2)).toReal = ‖φ‖
  rw [eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable φ) measurePreserving_evalZero,
    ← Lp.norm_def]

@[simp, grind =]
theorem liftDiskSymbol_one :
    liftDiskSymbol (1 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) = 1 :=
  Lp.ext <| by
    filter_upwards [coeFn_liftDiskSymbol (1 : Lp ℂ ∞ μT),
      measurePreserving_evalZero.quasiMeasurePreserving.ae_eq_comp
        (Lp.coeFn_one (E := ℂ) (μ := μT)),
      Lp.coeFn_one (E := ℂ) (μ := torusHaar 2)] with θ h1 h2 h3
    dsimp only [Function.comp_apply] at h2
    rw [h1, h2, h3]; rfl

@[simp, grind =]
theorem liftDiskSymbol_zero :
    liftDiskSymbol (0 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) = 0 :=
  Lp.ext <| by
    filter_upwards [coeFn_liftDiskSymbol (0 : Lp ℂ ∞ μT),
      measurePreserving_evalZero.quasiMeasurePreserving.ae_eq_comp
        (Lp.coeFn_zero ℂ ∞ μT),
      Lp.coeFn_zero ℂ ∞ (torusHaar 2)] with θ h1 h2 h3
    dsimp only [Function.comp_apply] at h2
    rw [h1, h2, h3]; rfl

@[simp, grind =]
theorem liftDiskSymbol_add (φ ψ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    liftDiskSymbol (φ + ψ) = liftDiskSymbol φ + liftDiskSymbol ψ :=
  Lp.ext <| by
    filter_upwards [coeFn_liftDiskSymbol (φ + ψ), coeFn_liftDiskSymbol φ,
      coeFn_liftDiskSymbol ψ,
      measurePreserving_evalZero.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_add φ ψ),
      Lp.coeFn_add (liftDiskSymbol φ) (liftDiskSymbol ψ)] with θ h1 h2 h3 h4 h5
    dsimp only [Function.comp_apply] at h4
    rw [h1, h4, Pi.add_apply, h5, Pi.add_apply, h2, h3]

@[simp, grind =]
theorem liftDiskSymbol_sub (φ ψ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    liftDiskSymbol (φ - ψ) = liftDiskSymbol φ - liftDiskSymbol ψ :=
  Lp.ext <| by
    filter_upwards [coeFn_liftDiskSymbol (φ - ψ), coeFn_liftDiskSymbol φ,
      coeFn_liftDiskSymbol ψ,
      measurePreserving_evalZero.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_sub φ ψ),
      Lp.coeFn_sub (liftDiskSymbol φ) (liftDiskSymbol ψ)] with θ h1 h2 h3 h4 h5
    dsimp only [Function.comp_apply] at h4
    rw [h1, h4, Pi.sub_apply, h5, Pi.sub_apply, h2, h3]

@[simp, grind =]
theorem liftDiskSymbol_mul (φ ψ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    liftDiskSymbol (φ * ψ) = liftDiskSymbol φ * liftDiskSymbol ψ :=
  Lp.ext <| by
    filter_upwards [coeFn_liftDiskSymbol (φ * ψ), coeFn_liftDiskSymbol φ,
      coeFn_liftDiskSymbol ψ,
      measurePreserving_evalZero.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_mul φ ψ),
      Lp.coeFn_mul (liftDiskSymbol φ) (liftDiskSymbol ψ)] with θ h1 h2 h3 h4 h5
    dsimp only [Function.comp_apply] at h4
    rw [h1, h4, Pi.mul_apply, h5, Pi.mul_apply, h2, h3]

@[simp, grind =]
theorem liftDiskSymbol_smul (c : ℂ) (φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    liftDiskSymbol (c • φ) = c • liftDiskSymbol φ :=
  Lp.ext <| by
    filter_upwards [coeFn_liftDiskSymbol (c • φ), coeFn_liftDiskSymbol φ,
      measurePreserving_evalZero.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul c φ),
      Lp.coeFn_smul c (liftDiskSymbol φ)] with θ h1 h2 h3 h4
    dsimp only [Function.comp_apply] at h3
    rw [h1, h3, Pi.smul_apply, h4, Pi.smul_apply, h2]

@[simp, grind =]
theorem liftDiskSymbol_star (φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    liftDiskSymbol (star φ) = star (liftDiskSymbol φ) :=
  Lp.ext <| by
    filter_upwards [coeFn_liftDiskSymbol (star φ), coeFn_liftDiskSymbol φ,
      measurePreserving_evalZero.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_star φ),
      Lp.coeFn_star (liftDiskSymbol φ)] with θ h1 h2 h3 h4
    dsimp only [Function.comp_apply] at h3
    rw [h1, h3, Pi.star_apply, h4, Pi.star_apply, h2]

@[simp, grind =]
theorem liftDiskSymbol_const (c : ℂ) :
    liftDiskSymbol (Lp.const ∞ (AddCircle.haarAddCircle (T := 1)) c) =
      Lp.const ∞ (torusHaar 2) c :=
  Lp.ext <| by
    filter_upwards [coeFn_liftDiskSymbol (Lp.const ∞ μT c),
      measurePreserving_evalZero.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_const ∞ μT c),
      Lp.coeFn_const ∞ (torusHaar 2) c] with θ h1 h2 h3
    dsimp only [Function.comp_apply] at h2
    rw [h1, h2, h3]; rfl

/-- Lifting a 1D analytic multiplier `φ ∈ H^∞(𝕋)` yields a 2D analytic multiplier in
`polydiscMultiplierAlgebra 2`. -/
theorem mem_polydiscMultiplierAlgebra_two_liftDiskSymbol
    {φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hφ : φ ∈ TauCeti.hardyMultiplierAlgebra) :
    liftDiskSymbol φ ∈ polydiscMultiplierAlgebra 2 := by
  rw [mem_polydiscMultiplierAlgebra_iff]
  rintro k ⟨i, hi⟩
  rw [mFourierCoeff_congr_ae (coeFn_liftDiskSymbol φ), mFourierCoeff]
  change ∫ θ : Fin 2 → UnitAddCircle, mFourier (-k) θ • φ (θ 0) ∂(torusHaar 2) = 0
  have hmp := (MeasureTheory.measurePreserving_finTwoArrow μT).symm
  rw [← hmp.integral_comp']
  have hprod :
      ∫ p : UnitAddCircle × UnitAddCircle,
        mFourier (-k) (MeasurableEquiv.finTwoArrow.symm p) •
          φ (MeasurableEquiv.finTwoArrow.symm p 0) ∂(μT.prod μT) =
      (∫ t₀ : UnitAddCircle, fourier (T := 1) (-k 0) t₀ * φ t₀ ∂μT) *
        (∫ t₁ : UnitAddCircle, fourier (T := 1) (-k 1) t₁ ∂μT) := by
    rw [← MeasureTheory.integral_prod_mul]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    simp only [mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two, Pi.neg_apply, smul_eq_mul,
      MeasurableEquiv.finTwoArrow_symm_apply, Fin.cons_zero, Fin.cons_one]
    ring
  rw [hprod]
  fin_cases i
  · have hfc0 : (∫ t₀ : UnitAddCircle, fourier (T := 1) (-k 0) t₀ * φ t₀ ∂μT) = 0 := by
      have h1 := (TauCeti.mem_hardyMultiplierAlgebra_iff φ).mp hφ (k 0) hi
      simpa only [fourierCoeff, μT, smul_eq_mul] using h1
    rw [hfc0, zero_mul]
  · have hne : k 1 ≠ 0 := by dsimp at hi; omega
    have hfc1 : (∫ t₁ : UnitAddCircle, fourier (T := 1) (-k 1) t₁ ∂μT) = 0 := by
      have h0 : fourierCoeff (fun _ : UnitAddCircle ↦ (1 : ℂ)) (k 1) = 0 := by
        rw [fourierCoeff_const, Pi.single_eq_of_ne hne]
      simpa only [fourierCoeff, μT, smul_eq_mul, mul_one] using h0
    rw [hfc1, mul_zero]

/-- If `φ` is a 1D inner multiplier, then `liftDiskSymbol φ` has modulus `1` a.e. on `𝕋²`. -/
theorem ae_norm_liftDiskSymbol_eq_one_of_isInnerMultiplier
    {φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hφ : TauCeti.IsInnerMultiplier φ) :
    ∀ᵐ θ ∂torusHaar 2, ‖liftDiskSymbol φ θ‖ = 1 := by
  filter_upwards [coeFn_liftDiskSymbol φ,
    measurePreserving_evalZero.quasiMeasurePreserving.ae_eq_comp hφ.ae_norm_eq_one] with θ hθ h1
  dsimp only [Function.comp_apply] at h1
  rw [hθ]; exact h1

/-! ### Section 3: Reducing Subspaces $H_n$ for $T_\varphi$ and $T_\varphi^*$ -/

/-- **Proposition 9 (Forward Slice Action).** For every $\varphi \in L^\infty(\mathbb{T})$,
$f \in H^2(\mathbb{D})$, and $n \in \mathbb{N}$, we have $T_\varphi(f w^n) = (t_\varphi f) w^n$. -/
theorem bidiskToeplitz_liftDiskSymbol_embedSlice
    (φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (n : ℕ) (f : TauCeti.HardySpace) :
    polydiscToeplitz 2 (liftDiskSymbol φ) (embedSlice n f) =
      embedSlice n (TauCeti.toeplitz φ f) := by
  let L : TauCeti.HardySpace →L[ℂ] BidiskHardySpace :=
    (polydiscToeplitz 2 (liftDiskSymbol φ)).comp (embedSlice n).toContinuousLinearMap
  let R : TauCeti.HardySpace →L[ℂ] BidiskHardySpace :=
    (embedSlice n).toContinuousLinearMap.comp (TauCeti.toeplitz φ)
  have hLR : L = R := by
    apply ContinuousLinearMap.ext_on (s := Set.range TauCeti.hardyBasis)
      (by rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe,
            TauCeti.hardyBasis.dense_span]; rfl)
    rintro _ ⟨m, rfl⟩
    change polydiscToeplitz 2 (liftDiskSymbol φ) (embedSlice n (TauCeti.hardyBasis m)) =
      embedSlice n (TauCeti.toeplitz φ (TauCeti.hardyBasis m))
    rw [embedSlice_hardyBasis]
    apply (polydiscHardyBasis 2).repr.injective
    apply lp.ext; funext k
    rw [polydiscHardyBasis_repr_polydiscToeplitz_apply, polydiscHardyBasis_repr_embedSlice]
    have hae : ((liftDiskSymbol φ) • (polydiscHardyBasis 2 ![m, n] :
        Lp ℂ 2 (torusHaar 2)) : Lp ℂ 2 (torusHaar 2)) =ᵐ[torusHaar 2]
        fun θ ↦ φ (θ 0) * mFourier (fun i : Fin 2 ↦ (![m, n] i : ℤ)) θ := by
      filter_upwards [Lp.coeFn_lpSMul (r := 2) (liftDiskSymbol φ)
        (polydiscHardyBasis 2 ![m, n] : Lp ℂ 2 (torusHaar 2)),
        coeFn_liftDiskSymbol φ,
        coeFn_mFourierLp 2 (fun i : Fin 2 ↦ (![m, n] i : ℤ))] with θ h1 h2 h3
      rw [h1, Pi.smul_apply', smul_eq_mul, h2, coe_polydiscHardyBasis, coe_mFourierBasis, h3]
    rw [mFourierCoeff_congr_ae hae, mFourierCoeff]
    change ∫ θ : Fin 2 → UnitAddCircle,
      mFourier (-(fun i : Fin 2 ↦ (k i : ℤ))) θ •
        (φ (θ 0) * mFourier (fun i : Fin 2 ↦ (![m, n] i : ℤ)) θ) ∂(torusHaar 2) = _
    have hmp := (MeasureTheory.measurePreserving_finTwoArrow μT).symm
    rw [← hmp.integral_comp']
    have hprod :
        ∫ p : UnitAddCircle × UnitAddCircle,
          mFourier (-(fun i : Fin 2 ↦ (k i : ℤ))) (MeasurableEquiv.finTwoArrow.symm p) •
            (φ (MeasurableEquiv.finTwoArrow.symm p 0) *
              mFourier (fun i : Fin 2 ↦ (![m, n] i : ℤ))
                (MeasurableEquiv.finTwoArrow.symm p)) ∂(μT.prod μT) =
        (∫ t₀ : UnitAddCircle,
          fourier (T := 1) (-(k 0 : ℤ)) t₀ * (φ t₀ * fourier (T := 1) (m : ℤ) t₀) ∂μT) *
          (∫ t₁ : UnitAddCircle,
            fourier (T := 1) (-(k 1 : ℤ)) t₁ * fourier (T := 1) (n : ℤ) t₁ ∂μT) := by
      rw [← MeasureTheory.integral_prod_mul]
      refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
      simp only [mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two, Pi.neg_apply, smul_eq_mul,
        MeasurableEquiv.finTwoArrow_symm_apply, Fin.cons_zero, Fin.cons_one,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [hprod]
    have h1d :
        (∫ t₀ : UnitAddCircle,
          fourier (T := 1) (-(k 0 : ℤ)) t₀ * (φ t₀ * fourier (T := 1) (m : ℤ) t₀) ∂μT) =
        TauCeti.hardyBasis.repr (TauCeti.toeplitz φ (TauCeti.hardyBasis m)) (k 0) := by
      rw [TauCeti.hardyBasis_repr_toeplitz_apply, fourierCoeff]
      simp only [μT, smul_eq_mul]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_lpSMul (r := 2) φ
          (TauCeti.hardyBasis m : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))),
        coeFn_fourierLp (T := 1) 2 (m : ℤ)] with t₀ h1 h2
      rw [h1, Pi.smul_apply', smul_eq_mul, TauCeti.coe_hardyBasis, coe_fourierBasis, h2]
    have h2d :
        (∫ t₁ : UnitAddCircle,
          fourier (T := 1) (-(k 1 : ℤ)) t₁ * fourier (T := 1) (n : ℤ) t₁ ∂μT) =
        if k 1 = n then 1 else 0 := by
      have h0 : fourierCoeff (fun _ : UnitAddCircle ↦ (1 : ℂ)) ((k 1 : ℤ) - (n : ℤ)) =
          if k 1 = n then 1 else 0 := by
        rw [fourierCoeff_const, Pi.single_apply]
        congr 1; exact propext ⟨fun h ↦ by omega, fun h ↦ by omega⟩
      rw [← h0, fourierCoeff]
      simp only [μT, smul_eq_mul, mul_one]
      refine integral_congr_ae (Eventually.of_forall fun t₁ ↦ ?_)
      rw [show -((k 1 : ℤ) - (n : ℤ)) = -(k 1 : ℤ) + (n : ℤ) by ring, fourier_add]
    rw [h1d, h2d]
    split_ifs <;> simp
  exact congrArg (· f) hLR

/-- **Proposition 9 (Adjoint Slice Action).** For every $\varphi \in L^\infty(\mathbb{T})$,
$f \in H^2(\mathbb{D})$, and $n \in \mathbb{N}$, we have $T_\varphi^*(f w^n) = (t_\varphi^* f) w^n$.
-/
theorem adjoint_bidiskToeplitz_liftDiskSymbol_embedSlice
    (φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (n : ℕ) (f : TauCeti.HardySpace) :
    ((polydiscToeplitz 2 (liftDiskSymbol φ))†) (embedSlice n f) =
      embedSlice n (((TauCeti.toeplitz φ)†) f) := by
  rw [adjoint_polydiscToeplitz, ← liftDiskSymbol_star, TauCeti.adjoint_toeplitz]
  exact bidiskToeplitz_liftDiskSymbol_embedSlice (star φ) n f

/-- **Remark 10 (Forward Slice Series).** For every $\varphi \in L^\infty(\mathbb{T})$ and
$g(z, w) = \sum_{n=0}^\infty g_n(z) w^n \in H^2(\mathbb{D}^2)$,
$T_\varphi g = \sum_{n=0}^\infty (t_\varphi g_n) w^n$. -/
theorem hasSum_bidiskToeplitz_liftDiskSymbol
    (φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (g : BidiskHardySpace) :
    HasSum (fun n : ℕ ↦ embedSlice n (TauCeti.toeplitz φ (sliceCoord n g)))
      (polydiscToeplitz 2 (liftDiskSymbol φ) g) := by
  have hs := (polydiscToeplitz 2 (liftDiskSymbol φ)).hasSum (hasSum_bidiskSliceProj g)
  refine hs.congr_fun fun n ↦ ?_
  rw [bidiskSliceProj_def, bidiskToeplitz_liftDiskSymbol_embedSlice]

/-- **Remark 10 (Adjoint Slice Series).** For every $\varphi \in L^\infty(\mathbb{T})$ and
$g(z, w) = \sum_{n=0}^\infty g_n(z) w^n \in H^2(\mathbb{D}^2)$,
$T_\varphi^* g = \sum_{n=0}^\infty (t_\varphi^* g_n) w^n$. -/
theorem hasSum_adjoint_bidiskToeplitz_liftDiskSymbol
    (φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (g : BidiskHardySpace) :
    HasSum (fun n : ℕ ↦ embedSlice n (((TauCeti.toeplitz φ)†) (sliceCoord n g)))
      (((polydiscToeplitz 2 (liftDiskSymbol φ))†) g) := by
  have hs := ((polydiscToeplitz 2 (liftDiskSymbol φ))†).hasSum (hasSum_bidiskSliceProj g)
  refine hs.congr_fun fun n ↦ ?_
  rw [bidiskSliceProj_def, adjoint_bidiskToeplitz_liftDiskSymbol_embedSlice]

/-- **Lemma 11 (Commutation of Slice Projection with $T_\varphi^*$).** For every
$\varphi \in L^\infty(\mathbb{T})$ and $n \in \mathbb{N}$, $P_n T_\varphi^* = T_\varphi^* P_n$. -/
theorem bidiskSliceProj_comp_adjoint_bidiskToeplitz_liftDiskSymbol
    (φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (n : ℕ) :
    (bidiskSliceProj n).comp ((polydiscToeplitz 2 (liftDiskSymbol φ))†) =
      ((polydiscToeplitz 2 (liftDiskSymbol φ))†).comp (bidiskSliceProj n) := by
  refine ContinuousLinearMap.ext fun g ↦ ?_
  simp only [comp_apply]
  have hs1 := (bidiskSliceProj n).hasSum (hasSum_adjoint_bidiskToeplitz_liftDiskSymbol φ g)
  let term : ℕ → BidiskHardySpace :=
    fun m ↦ bidiskSliceProj n (embedSlice m (((TauCeti.toeplitz φ)†) (sliceCoord m g)))
  have hs0 : HasSum term (term n) := hasSum_single n fun m hmn ↦ by
    dsimp only [term]; rw [bidiskSliceProj_apply_embedSlice_of_ne hmn]
  have htn : term n = embedSlice n (((TauCeti.toeplitz φ)†) (sliceCoord n g)) :=
    bidiskSliceProj_apply_embedSlice n _
  rw [htn] at hs0
  rw [hs1.unique hs0, bidiskSliceProj_def, adjoint_bidiskToeplitz_liftDiskSymbol_embedSlice]

/-- Forward commutation $P_n T_\varphi = T_\varphi P_n$ for every $\varphi \in L^\infty(\mathbb{T})$
and $n \in \mathbb{N}$. -/
theorem bidiskSliceProj_comp_bidiskToeplitz_liftDiskSymbol
    (φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (n : ℕ) :
    (bidiskSliceProj n).comp (polydiscToeplitz 2 (liftDiskSymbol φ)) =
      (polydiscToeplitz 2 (liftDiskSymbol φ)).comp (bidiskSliceProj n) := by
  have h := bidiskSliceProj_comp_adjoint_bidiskToeplitz_liftDiskSymbol (star φ) n
  rw [liftDiskSymbol_star, ← adjoint_polydiscToeplitz, ContinuousLinearMap.adjoint_adjoint] at h
  exact h

/-- Slice coordinate intertwining `sliceCoord n (T_\varphi^* g) = t_\varphi^* (sliceCoord n g)`. -/
theorem sliceCoord_adjoint_bidiskToeplitz_liftDiskSymbol
    (φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (n : ℕ) (g : BidiskHardySpace) :
    sliceCoord n (((polydiscToeplitz 2 (liftDiskSymbol φ))†) g) =
      ((TauCeti.toeplitz φ)†) (sliceCoord n g) := by
  have h := congrArg (· g) (bidiskSliceProj_comp_adjoint_bidiskToeplitz_liftDiskSymbol φ n)
  simp only [comp_apply, bidiskSliceProj_def,
    adjoint_bidiskToeplitz_liftDiskSymbol_embedSlice] at h
  exact (embedSlice n).injective h

/-- Iterated slice coordinate intertwining
`sliceCoord n ((T_\varphi^*)^i g) = (t_\varphi^*)^i (sliceCoord n g)`. -/
theorem sliceCoord_adjoint_bidiskToeplitz_liftDiskSymbol_pow
    (φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (n i : ℕ) (g : BidiskHardySpace) :
    sliceCoord n ((((polydiscToeplitz 2 (liftDiskSymbol φ))†) ^ i) g) =
      (((TauCeti.toeplitz φ)†) ^ i) (sliceCoord n g) := by
  induction i with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, sliceCoord_adjoint_bidiskToeplitz_liftDiskSymbol, ih,
      pow_succ', mul_apply_eq_comp]

end Papers.arxiv_2309_03427

end
