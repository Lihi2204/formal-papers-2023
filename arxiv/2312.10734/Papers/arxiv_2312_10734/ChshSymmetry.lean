module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Selman Ipek, Cihan Okay, "The degenerate
   vertices of the $2$-qubit $\Lambda$-polytope and their update rules", arXiv:2312.10734 (v1),
   https://arxiv.org/abs/2312.10734v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_10734.MerminNeighbors
public import Papers.arxiv_2312_10734.MerminPolytopeVertices

import Mathlib.Analysis.Convex.Extreme
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Local Clifford Symmetry on CHSH Polytopes and the DD Cross-Ratio Bound

This module proves that the local Clifford group $G = \mathrm{localCliffordGroup}$ acts by
symmetries on CHSH halfspaces, projected deterministic vertices `detProjVertexFinset`,
$\overline{\mathrm{CL}}$, $\overline{\mathrm{MP}}$, and $\mathrm{ext}(\overline{\mathrm{MP}})$,
acts transitively on the $72$ $\bar T_2$ vertices to map any $\bar T_2$ vertex onto `canonV`, and
satisfies the Double Description non-neighbor cross-ratio condition on $\overline{\mathrm{MP}}$,
under standard Lean axioms.

## Main declarations

- `cliffordActNonLocal_mem_detProjVertexFinset_iff`, `cliffordActNonLocal_image_barCLSet`,
  `cliffordActNonLocal_mem_barCLSet_iff`, `cliffordActNonLocal_mem_barMPSet_iff`,
  `cliffordActNonLocal_image_barMPSet`, `cliffordActNonLocal_mem_extremePoints_barMPSet_iff`,
  `cliffordActNonLocal_mem_merminVertexFinset_iff`:
  $G$-invariance of `detProjVertexFinset`, $\overline{\mathrm{CL}}$, $\overline{\mathrm{MP}}$,
  $\mathrm{ext}(\overline{\mathrm{MP}})$, and `merminVertexFinset`.
- `exists_mem_localCliffordGroup_t2Bar_eq_canonV`:
  word-based local Clifford transitivity from any $\bar T_2$ vertex to `canonV`.
- `canonVInt`, `canonChshParam`, `nlIdx`, `chshIntRow`, `chshSlack2Int`,
  `chshHalfspace_lin_eq_linOfIntRow`, `halfspaceSlack_chshHalfspace_symm_vecOfIntRow`:
  integer row and slack encodings of CHSH halfspaces and `canonV`.
- `t2Bar_neighbor_halfspaceSlack_le_zero`, `t2Bar_nonNeighbor_halfspaceSlack_ge_two`,
  `crossRatio_nonNeighbor_t2Bar`:
  exact CHSH slack bounds (`≤ 0` on $\bar T_2$ neighbors, `≥ 2` on $\bar T_2$ non-neighbors) and
  the DD cross-ratio inequality for non-neighboring $\bar T_2$ vertices.

## Source correspondence

- `ClassInt-v32.tex` (`arXiv:2312.10734v1`):
  - Section 4.1 & Section 4.3 (lines 1093–1147): $G$-symmetry on $\overline{\mathrm{CL}}$,
    $\overline{\mathrm{MP}}$, and CHSH halfspaces, together with the DD Condition (3) slack and
    cross-ratio bounds on $\overline{\mathrm{MP}}$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_10734

@[simp] private lemma zmod2_val_zero : (0 : ZMod 2).val = 0 := rfl
@[simp] private lemma zmod2_val_one : (1 : ZMod 2).val = 1 := rfl

/-! ### 1. Local Clifford Group Action on Vertices, CHSH Halfspaces, and Polytopes -/

private noncomputable def genUnit : Fin 4 → Matrix.unitaryGroup Qubit2Idx ℂ
  | 0 => uHI | 1 => uSI | 2 => uIH | 3 => uIS

private lemma genUnit_mem_localCliffordGroup (k : Fin 4) :
    genUnit k ∈ localCliffordGroup := by
  rw [localCliffordGroup_def]
  fin_cases k <;> exact Subgroup.subset_closure (by simp [genUnit])

private def genPerm : Fin 4 → (PauliIdx ≃+ PauliIdx)
  | 0 => AddEquiv.prodCongr hadamardPerm (AddEquiv.refl _)
  | 1 => AddEquiv.prodCongr phaseSPerm (AddEquiv.refl _)
  | 2 => AddEquiv.prodCongr (AddEquiv.refl _) hadamardPerm
  | 3 => AddEquiv.prodCongr (AddEquiv.refl _) phaseSPerm

private def genPermFun : Fin 4 → PauliIdx → PauliIdx
  | 0, a => ((a.1.2, a.1.1), a.2)
  | 1, a => ((a.1.1 + a.1.2, a.1.2), a.2)
  | 2, a => (a.1, (a.2.2, a.2.1))
  | 3, a => (a.1, (a.2.1 + a.2.2, a.2.2))

private lemma genPerm_eq_fun (k : Fin 4) (a : PauliIdx) :
    genPerm k a = genPermFun k a := by
  fin_cases k
  · exact Prod.ext (hadamardPerm_apply a.1) rfl
  · exact Prod.ext (phaseSPerm_apply a.1) rfl
  · exact Prod.ext rfl (hadamardPerm_apply a.2)
  · exact Prod.ext rfl (phaseSPerm_apply a.2)

private def genSign : Fin 4 → PauliIdx → ZMod 2
  | 0, a => hadamardSign a.1 | 1, a => phaseSSign a.1
  | 2, a => hadamardSign a.2 | 3, a => phaseSSign a.2

private def genSignFun : Fin 4 → PauliIdx → ZMod 2
  | 0, a | 1, a => if a.1 == (1, 1) then 1 else 0
  | 2, a | 3, a => if a.2 == (1, 1) then 1 else 0

private lemma genSign_eq_fun (k : Fin 4) (a : PauliIdx) :
    genSign k a = genSignFun k a := by
  fin_cases k <;> simp [genSign, genSignFun, hadamardSign_apply, phaseSSign_apply]

private lemma isNonLocalPauli_genPerm_iff (k : Fin 4) (a : PauliIdx) :
    IsNonLocalPauli (genPerm k a) ↔ IsNonLocalPauli a := by
  rw [genPerm_eq_fun, isNonLocalPauli_iff, isNonLocalPauli_iff]
  exact (by decide : ∀ (k' : Fin 4) (a' : PauliIdx),
    ((genPermFun k' a').1 ≠ 0 ∧ (genPermFun k' a').2 ≠ 0) ↔ (a'.1 ≠ 0 ∧ a'.2 ≠ 0)) k a

private lemma genUnit_conj (k : Fin 4) (a : PauliIdx) :
    (genUnit k).1 * pauli2Op a * star (genUnit k).1 =
      (-1 : ℂ) ^ (genSign k a).val • pauli2Op (genPerm k a) := by
  rw [pauli2Op_def, pauli2Op_def, Matrix.star_eq_conjTranspose]
  fin_cases k <;>
    simp only [genUnit, uHI_def, uSI_def, uIH_def, uIS_def, genSign, kronecker_conj,
      hadamardMat_conj_singlePauliMat, phaseSMat_conj_singlePauliMat, Matrix.one_mul,
      Matrix.conjTranspose_one, Matrix.mul_one, Matrix.smul_kronecker, Matrix.kronecker_smul] <;>
    rfl

private def genPrevIdx (k : Fin 4) (i : Fin 9) : Fin 9 :=
  ((List.finRange 9).find? fun j => (genPermFun k (nlAt j).1 == (nlAt i).1)).getD 0

private def genPrevSign (k : Fin 4) (i : Fin 9) : ℤ :=
  if genSignFun k (nlAt (genPrevIdx k i)).1 == 1 then -1 else 1

private def genActInt (k : Fin 4) (z : Fin 9 → ℤ) (i : Fin 9) : ℤ :=
  genPrevSign k i * z (genPrevIdx k i)

private def wordActInt : List (Fin 4) → (Fin 9 → ℤ) → (Fin 9 → ℤ)
  | [], z => z
  | k :: ks, z => genActInt k (wordActInt ks z)

private noncomputable def wordUnit : List (Fin 4) → Matrix.unitaryGroup Qubit2Idx ℂ
  | [] => 1
  | k :: ks => genUnit k * wordUnit ks

private lemma wordUnit_mem_localCliffordGroup :
    ∀ w : List (Fin 4), wordUnit w ∈ localCliffordGroup
  | [] => one_mem _
  | k :: ks => Subgroup.mul_mem _ (genUnit_mem_localCliffordGroup k)
      (wordUnit_mem_localCliffordGroup ks)

private lemma genPerm_nlAt_prev (k : Fin 4) (i : Fin 9) :
    genPerm k (nlAt (genPrevIdx k i)).1 = (nlAt i).1 := by
  rw [genPerm_eq_fun]
  exact (by decide : ∀ (k' : Fin 4) (i' : Fin 9),
    genPermFun k' (nlAt (genPrevIdx k' i')).1 = (nlAt i').1) k i

private lemma genSign_nlAt_prev_cast (k : Fin 4) (i : Fin 9) :
    ((-1 : ℝ) ^ (genSign k (nlAt (genPrevIdx k i)).1).val) = (genPrevSign k i : ℝ) := by
  rw [genSign_eq_fun]
  rcases zmod2_cases (genSignFun k (nlAt (genPrevIdx k i)).1) with h0 | h1
  · simp [genPrevSign, h0]
  · simp [genPrevSign, h1]

private lemma cliffordActNonLocal_genUnit_vecOfIntRow (k : Fin 4) (z : Fin 9 → ℤ) :
    cliffordActNonLocal (genUnit k) (vecOfIntRow z) = vecOfIntRow (genActInt k z) := by
  ext a
  obtain ⟨i, rfl⟩ := nlAt_surjective a
  rw [cliffordActNonLocal_of_conj (genUnit k) (isNonLocalPauli_genPerm_iff k) (genUnit_conj k),
    vecOfIntRow_nlAt]
  have hsymm : (genPerm k).symm (nlAt i).1 = (nlAt (genPrevIdx k i)).1 := by
    rw [AddEquiv.symm_apply_eq, genPerm_nlAt_prev]
  have hsub : (⟨(genPerm k).symm (nlAt i).1, (isNonLocalPauli_genPerm_iff k _).mp
      (by rw [AddEquiv.apply_symm_apply]; exact (nlAt i).2)⟩ : NonLocalPauli) =
      nlAt (genPrevIdx k i) := Subtype.ext hsymm
  rw [hsub, hsymm, vecOfIntRow_nlAt, genSign_nlAt_prev_cast, genActInt, Int.cast_mul]

private lemma cliffordActNonLocal_wordUnit_vecOfIntRow (w : List (Fin 4)) (z : Fin 9 → ℤ) :
    cliffordActNonLocal (wordUnit w) (vecOfIntRow z) = vecOfIntRow (wordActInt w z) := by
  induction w with
  | nil => rw [wordUnit, cliffordActNonLocal_one, wordActInt]
  | cons k ks ih =>
    rw [wordUnit, cliffordActNonLocal_mul (genUnit_mem_localCliffordGroup k), ih,
      cliffordActNonLocal_genUnit_vecOfIntRow, wordActInt]

private lemma pauliBeta_eq_zero_of_local_comm {a b : PauliIdx}
    (ha : a ∈ localPauliFinset) (hb : b ∈ localPauliFinset)
    (hne : a ≠ b) (hω : symplecticOmega a b = 0) : pauliBeta a b = 0 :=
  (by decide : ∀ x ∈ localPauliFinset, ∀ y ∈ localPauliFinset,
    x ≠ y → symplecticOmega x y = 0 → pauliBeta x y = 0) a ha b hb hne hω

/-- Local Clifford invariance of the projected deterministic vertex set `detProjVertexFinset`. -/
lemma cliffordActNonLocal_mem_detProjVertexFinset_iff
    {g : Matrix.unitaryGroup Qubit2Idx ℂ} (hg : g ∈ localCliffordGroup) (y : NonLocalVec) :
    cliffordActNonLocal g y ∈ detProjVertexFinset ↔ y ∈ detProjVertexFinset := by
  suffices hfwd : ∀ {g' : Matrix.unitaryGroup Qubit2Idx ℂ},
      g' ∈ localCliffordGroup → ∀ y' ∈ detProjVertexFinset,
        cliffordActNonLocal g' y' ∈ detProjVertexFinset from
    ⟨fun hy => (cliffordActNonLocal_inv_apply hg y) ▸ hfwd (Subgroup.inv_mem _ hg) _ hy,
      fun hy => hfwd hg y hy⟩
  intro g' hg' y' hy'
  obtain ⟨r, s, rfl⟩ := (mem_detProjVertexFinset_iff y').mp hy'
  obtain ⟨σ, ε, hloc, hnl, hω, hβ, hconj⟩ := exists_pauli2Op_conj_of_mem_localCliffordGroup hg'
  let ξ := bitAssignOfBits r s
  let ξ' : PauliIdx → ZMod 2 := fun c => ξ (σ.symm c) + ε (σ.symm c)
  have hmem_loc (a : PauliIdx) : a ∈ localPauliFinset ↔ IsLocalPauli a := by
    simp [mem_localPauliFinset_iff]
  have hξ'_det : detVertex ξ' ∈ detVertexFinset := by
    rw [detVertex_mem_detVertexFinset_iff]
    intro a ha b hb hab hωab
    have ha_loc : σ.symm a ∈ localPauliFinset :=
      (hmem_loc _).mpr ((hloc _).mp (by rw [AddEquiv.apply_symm_apply]; exact (hmem_loc _).mp ha))
    have hb_loc : σ.symm b ∈ localPauliFinset :=
      (hmem_loc _).mpr ((hloc _).mp (by rw [AddEquiv.apply_symm_apply]; exact (hmem_loc _).mp hb))
    have hab_symm : σ.symm a ≠ σ.symm b := fun h => hab (σ.symm.injective h)
    have hω_symm : symplecticOmega (σ.symm a) (σ.symm b) = 0 := by
      have h1 := hω (σ.symm a) (σ.symm b)
      rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, hωab] at h1; exact h1.symm
    have hξ_det : detVertex ξ ∈ detVertexFinset :=
      (mem_detVertexFinset_iff _).mpr ⟨r, s, by rw [detVertexOfBits_def]⟩
    have hξ_add := (detVertex_mem_detVertexFinset_iff ξ).mp hξ_det _ ha_loc _ hb_loc
      hab_symm hω_symm
    have hc := hβ (σ.symm a) (σ.symm b) hω_symm
    rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply,
      pauliBeta_eq_zero_of_local_comm ha_loc hb_loc hab_symm hω_symm,
      pauliBeta_eq_zero_of_local_comm ha hb hab hωab, ← map_add σ.symm] at hc
    have h20 : (2 : ZMod 2) = 0 := rfl
    have hε : ε (σ.symm (a + b)) = ε (σ.symm a) + ε (σ.symm b) := by
      have h := congrArg (· + ε (σ.symm (a + b))) hc
      ring_nf at h; simp only [h20, mul_zero, zero_add] at h; exact h
    simp only [ξ', map_add, hξ_add]; rw [← map_add σ.symm, hε]; ring
  have hpi_eq : cliffordActNonLocal g' (piProj (detVertexOfBits r s)) = piProj (detVertex ξ') := by
    ext c
    rw [detVertexOfBits_def, cliffordActNonLocal_of_conj g' hnl hconj, piProj_apply, piProj_apply]
    change (-1 : ℝ) ^ (ε (σ.symm c.1)).val * detVertex ξ ⟨σ.symm c.1, _⟩ =
      detVertex ξ' c.toNonZeroPauli
    rw [detVertex_apply, detVertex_apply]
    change (-1 : ℝ) ^ (ε (σ.symm c.1)).val * (-1 : ℝ) ^ (ξ (σ.symm c.1)).val =
      (-1 : ℝ) ^ (ξ (σ.symm c.1) + ε (σ.symm c.1)).val
    rw [neg_one_pow_real_zmod2_add, mul_comm]
  obtain ⟨r', s', hrs'⟩ := (mem_detVertexFinset_iff _).mp hξ'_det
  rw [hpi_eq, ← hrs']
  exact (mem_detProjVertexFinset_iff _).mpr ⟨r', s', rfl⟩

private lemma cliffordActNonLocal_image_detProjVertexFinset
    {g : Matrix.unitaryGroup Qubit2Idx ℂ} (hg : g ∈ localCliffordGroup) :
    cliffordActNonLocal g '' (detProjVertexFinset : Set NonLocalVec) =
      (detProjVertexFinset : Set NonLocalVec) := by
  ext x; simp only [Set.mem_image, Finset.mem_coe]
  exact ⟨fun ⟨y', hy', h⟩ => h ▸ (cliffordActNonLocal_mem_detProjVertexFinset_iff hg y').mpr hy',
    fun hx => ⟨cliffordActNonLocal g⁻¹ x,
      (cliffordActNonLocal_mem_detProjVertexFinset_iff (Subgroup.inv_mem _ hg) x).mpr hx,
      cliffordActNonLocal_apply_inv hg x⟩⟩

/-- Setwise invariance of $\overline{\mathrm{CL}}$ under `localCliffordGroup`. -/
lemma cliffordActNonLocal_image_barCLSet
    {g : Matrix.unitaryGroup Qubit2Idx ℂ} (hg : g ∈ localCliffordGroup) :
    cliffordActNonLocal g '' barCLSet = barCLSet := by
  have hlin : ⇑(cliffordNonLocalLinearEquiv hg).toLinearMap = cliffordActNonLocal g :=
    funext (cliffordNonLocalLinearEquiv_apply hg)
  rw [barCLSet_eq_convexHull, ← hlin, LinearMap.image_convexHull]
  exact congrArg (convexHull ℝ)
    (by rw [hlin]; exact cliffordActNonLocal_image_detProjVertexFinset hg)

/-- Membership invariance of $\overline{\mathrm{CL}}$ under `localCliffordGroup`. -/
lemma cliffordActNonLocal_mem_barCLSet_iff
    {g : Matrix.unitaryGroup Qubit2Idx ℂ} (hg : g ∈ localCliffordGroup) (y : NonLocalVec) :
    cliffordActNonLocal g y ∈ barCLSet ↔ y ∈ barCLSet :=
  ⟨fun hy => cliffordActNonLocal_inv_apply hg y ▸
    (cliffordActNonLocal_image_barCLSet (Subgroup.inv_mem _ hg) ▸ ⟨_, hy, rfl⟩),
    fun hy => cliffordActNonLocal_image_barCLSet hg ▸ ⟨y, hy, rfl⟩⟩

/-- Membership invariance of $\overline{\mathrm{MP}}$ under `localCliffordGroup`. -/
lemma cliffordActNonLocal_mem_barMPSet_iff
    {g : Matrix.unitaryGroup Qubit2Idx ℂ} (hg : g ∈ localCliffordGroup) (y : NonLocalVec) :
    cliffordActNonLocal g y ∈ barMPSet ↔ y ∈ barMPSet := by
  rw [mem_barMPSet_iff, mem_barMPSet_iff, cliffordActNonLocal_mem_merminPolytopeSet_iff hg,
    cliffordActNonLocal_mem_barCLSet_iff hg]

/-- Setwise invariance of $\overline{\mathrm{MP}}$ under `localCliffordGroup`. -/
lemma cliffordActNonLocal_image_barMPSet
    {g : Matrix.unitaryGroup Qubit2Idx ℂ} (hg : g ∈ localCliffordGroup) :
    cliffordActNonLocal g '' barMPSet = barMPSet := by
  ext x; simp only [Set.mem_image]
  exact ⟨fun ⟨y, hy, h⟩ => h ▸ (cliffordActNonLocal_mem_barMPSet_iff hg y).mpr hy,
    fun hx => ⟨cliffordActNonLocal g⁻¹ x,
      (cliffordActNonLocal_mem_barMPSet_iff (Subgroup.inv_mem _ hg) x).mpr hx,
      cliffordActNonLocal_apply_inv hg x⟩⟩

private lemma linearEquiv_mem_extremePoints_iff (e : NonLocalVec ≃ₗ[ℝ] NonLocalVec)
    (A : Set NonLocalVec) (x : NonLocalVec) :
    e x ∈ Set.extremePoints ℝ (e '' A) ↔ x ∈ Set.extremePoints ℝ A := by
  simp only [mem_extremePoints, Set.mem_image]
  constructor
  · rintro ⟨⟨y, hy, hyx⟩, hex⟩
    rcases e.injective hyx with rfl
    refine ⟨hy, fun x1 hx1 x2 hx2 ⟨a, b, ha, hb, hab, heq⟩ => ?_⟩
    have h12 := hex (e x1) ⟨x1, hx1, rfl⟩ (e x2) ⟨x2, hx2, rfl⟩
      ⟨a, b, ha, hb, hab, by rw [← map_smul, ← map_smul, ← map_add, heq]⟩
    exact ⟨e.injective h12.1, e.injective h12.2⟩
  · rintro ⟨hx, hex⟩
    refine ⟨⟨x, hx, rfl⟩, fun y1 hy1 y2 hy2 ⟨a, b, ha, hb, hab, heq⟩ => ?_⟩
    obtain ⟨x1, hx1, rfl⟩ := hy1
    obtain ⟨x2, hx2, rfl⟩ := hy2
    have h12 := hex x1 hx1 x2 hx2
      ⟨a, b, ha, hb, hab, e.injective (by rw [map_add, map_smul, map_smul, heq])⟩
    exact ⟨congrArg e h12.1, congrArg e h12.2⟩

/-- Extreme-point invariance of $\overline{\mathrm{MP}}$ under `localCliffordGroup`. -/
lemma cliffordActNonLocal_mem_extremePoints_barMPSet_iff
    {g : Matrix.unitaryGroup Qubit2Idx ℂ} (hg : g ∈ localCliffordGroup) (y : NonLocalVec) :
    cliffordActNonLocal g y ∈ Set.extremePoints ℝ barMPSet ↔ y ∈ Set.extremePoints ℝ barMPSet := by
  have hlin : ⇑(cliffordNonLocalLinearEquiv hg) = cliffordActNonLocal g :=
    funext (cliffordNonLocalLinearEquiv_apply hg)
  have h := linearEquiv_mem_extremePoints_iff (cliffordNonLocalLinearEquiv hg) barMPSet y
  rwa [hlin, cliffordActNonLocal_image_barMPSet hg] at h

/-- Membership invariance of `merminVertexFinset` under `localCliffordGroup`. -/
lemma cliffordActNonLocal_mem_merminVertexFinset_iff
    {g : Matrix.unitaryGroup Qubit2Idx ℂ} (hg : g ∈ localCliffordGroup) (v : NonLocalVec) :
    cliffordActNonLocal g v ∈ merminVertexFinset ↔ v ∈ merminVertexFinset := by
  simp only [merminVertexFinset_eq_union, Finset.mem_union,
    cliffordActNonLocal_mem_merminT1VertexFinset_iff hg,
    cliffordActNonLocal_mem_merminT2VertexFinset_iff hg]

/-- Integer $9$-vector representation of the canonical $\bar T_2$ vertex `canonV`. -/
@[expose] def canonVInt : Fin 9 → ℤ :=
  rawMerminVecInt (Sum.inr (2, 2), (0, 0, 0))

/-- Canonical CHSH parameter $h_v$ dual to the canonical $\bar T_2$ vertex `canonV`. -/
noncomputable def canonChshParam : ChshParam :=
  chshParamEquiv.symm ((2, 2), (1, 1, 1))

/-- Definitional expansion of `canonChshParam`. -/
lemma canonChshParam_def :
    canonChshParam = chshParamEquiv.symm ((2, 2), (1, 1, 1)) := by rfl

/-- Row-major $3 \times 3$ decomposition of `nlAt k`. -/
lemma nlAt_eq_jointNonLocal_div_mod :
    ∀ k : Fin 9, nlAt k = jointNonLocal ⟨k.val / 3, by omega⟩ ⟨k.val % 3, by omega⟩ := by
  decide

/-- Equality between `vecOfIntRow z` and `mkNonLocalVec m` from coordinate-wise equality. -/
lemma vecOfIntRow_eq_mkNonLocalVec (z : Fin 9 → ℤ) (m : Fin 3 → Fin 3 → ℝ)
    (h : ∀ i j : Fin 3, (z ⟨3 * i.val + j.val, by omega⟩ : ℝ) = m i j) :
    vecOfIntRow z = mkNonLocalVec m := by
  ext a; obtain ⟨k, rfl⟩ := nlAt_surjective a
  rw [vecOfIntRow_nlAt, nlAt_eq_jointNonLocal_div_mod k, mkNonLocalVec_jointNonLocal,
    ← h ⟨k.val / 3, by omega⟩ ⟨k.val % 3, by omega⟩]
  congr 2; exact Fin.ext (by dsimp; omega)

private lemma canonVParam_eq :
    canonVParam = merminVertexParamEquiv.symm (Sum.inr (2, 2), (0, 0, 0)) := by
  refine (merminVertex_injective ?_).symm
  rw [merminVertex_canonVParam, canonV_def, merminVertex_eq_vecOfIntRow,
    show rawMerminVecInt (Sum.inr (2, 2), (0, 0, 0)) = ![1, 1, 0, 1, -1, 0, 0, 0, 1] by decide]
  refine vecOfIntRow_eq_mkNonLocalVec _ _ fun i j => ?_
  fin_cases i <;> fin_cases j <;> norm_num

/-- Integer-row representation of `canonV`. -/
lemma canonV_eq_vecOfIntRow : canonV = vecOfIntRow canonVInt := by
  rw [← merminVertex_canonVParam, canonVParam_eq, merminVertex_eq_vecOfIntRow]; rfl

private def alicePosWord : Fin 3 → List (Fin 4) | 0 => [0] | 1 => [0, 1] | 2 => []
private def bobPosWord : Fin 3 → List (Fin 4) | 0 => [2] | 1 => [2, 3] | 2 => []

private def t2SignWord : Bool × Bool × Bool → List (Fin 4)
  | (false, false, false) => []
  | (false, false, true) => [1]
  | (false, true, false) => [1, 1, 1]
  | (false, true, true) => [1, 1]
  | (true, false, false) => [0, 1, 1, 0]
  | (true, false, true) => [2, 3, 3, 2]
  | (true, true, false) => [0, 1, 1, 0, 1]
  | (true, true, true) => [2, 3, 3, 2, 3]

private def t2ToCanonWord (q : Fin 3 × Fin 3) (c : ZMod 2 × ZMod 2 × ZMod 2) : List (Fin 4) :=
  let pos := alicePosWord q.1 ++ bobPosWord q.2
  let m22 := wordActInt pos (rawMerminVecInt (Sum.inr q, c))
  t2SignWord (m22 8 == -1, m22 0 == -1, m22 1 == -1) ++ pos

private lemma wordActInt_t2ToCanonWord (q : Fin 3 × Fin 3) (c : ZMod 2 × ZMod 2 × ZMod 2) :
    wordActInt (t2ToCanonWord q c) (rawMerminVecInt (Sum.inr q, c)) = canonVInt := by
  rcases q with ⟨q1, q2⟩
  fin_cases q1 <;> fin_cases q2 <;>
    exact (by decide : ∀ c' : ZMod 2 × ZMod 2 × ZMod 2,
      wordActInt (t2ToCanonWord _ c') (rawMerminVecInt (Sum.inr _, c')) = canonVInt) c

private lemma exists_t2Bar_param {v : NonLocalVec} (hv : v ∈ merminT2VertexFinset) :
    ∃ (q : Fin 3 × Fin 3) (c : ZMod 2 × ZMod 2 × ZMod 2),
      merminVertexParamEquiv.symm (Sum.inr q, c) =
        Classical.choose ((mem_merminT2VertexFinset_iff v).mp hv) ∧
      v = vecOfIntRow (rawMerminVecInt (Sum.inr q, c)) := by
  have hEx := (mem_merminT2VertexFinset_iff v).mp hv
  let p := Classical.choose hEx
  have hp : p.Ω ∈ t2BarCncFinset ∧ merminVertex p = v := Classical.choose_spec hEx
  rcases hrc : merminVertexParamEquiv p with ⟨k | q, c⟩
  · exfalso
    have hΩ : p.Ω = t1BarCncOf k := by
      have hp_eq : p = merminVertexParamEquiv.symm (Sum.inl k, c) := by
        rw [← hrc, Equiv.symm_apply_apply]
      exact (congrArg MerminVertexParam.Ω hp_eq).trans (merminVertexParamEquiv_symm_inl_Ω k c)
    obtain ⟨i, j, hij⟩ := (mem_t2BarCncFinset_iff_exists p.Ω).mp hp.1
    exact (by decide : ∀ (k' : Fin 6) (i j : Fin 3), t1BarCncOf k' ≠ t2BarCncOf i j)
      k i j (hΩ.symm.trans hij.symm)
  · have hsymm : merminVertexParamEquiv.symm (Sum.inr q, c) = p := by
      rw [← hrc, Equiv.symm_apply_apply]
    exact ⟨q, c, hsymm, by rw [← hp.2, ← hsymm, merminVertex_eq_vecOfIntRow]⟩

/-- Transitivity of `localCliffordGroup` from any $\bar T_2$ vertex onto `canonV`. -/
lemma exists_mem_localCliffordGroup_t2Bar_eq_canonV {v : NonLocalVec}
    (hv : v ∈ merminT2VertexFinset) :
    ∃ g ∈ localCliffordGroup, cliffordActNonLocal g v = canonV := by
  obtain ⟨q, c, _, rfl⟩ := exists_t2Bar_param hv
  refine ⟨wordUnit (t2ToCanonWord q c), wordUnit_mem_localCliffordGroup _, ?_⟩
  rw [cliffordActNonLocal_wordUnit_vecOfIntRow, wordActInt_t2ToCanonWord, ← canonV_eq_vecOfIntRow]

/-! ### 2. Double Description Condition (3) on $\overline{\mathrm{MP}}$ -/

private lemma chshHalfspace_lin_symm_apply (i j : Fin 3) (c : ZMod 2 × ZMod 2 × ZMod 2)
    (y : NonLocalVec) :
    (chshHalfspace (chshParamEquiv.symm ((i, j), c))).lin y =
      (-1 : ℝ) ^ c.1.val * y (jointNonLocal (fin3OtherTwo i).1 (fin3OtherTwo j).1) +
        (-1 : ℝ) ^ c.2.1.val * y (jointNonLocal (fin3OtherTwo i).1 (fin3OtherTwo j).2) +
        (-1 : ℝ) ^ c.2.2.val * y (jointNonLocal (fin3OtherTwo i).2 (fin3OtherTwo j).1) +
        (-1 : ℝ) ^ (c.1 + c.2.1 + c.2.2 + 1).val *
          y (jointNonLocal (fin3OtherTwo i).2 (fin3OtherTwo j).2) := by
  rw [chshHalfspace_lin_apply, chshParamEquiv_symm_Ω, chshParamEquiv_symm_γ,
    ← Equiv.sum_comp nonLocalPauliEquiv.symm]
  have heq_symm : ∀ q : Fin 3 × Fin 3, nonLocalPauliEquiv.symm q = jointNonLocal q.1 q.2 :=
    fun _ => rfl
  simp only [heq_symm]
  have hg :
      mkChshGamma i j c (jointNonLocal (fin3OtherTwo i).1 (fin3OtherTwo j).1).1 = c.1 ∧
      mkChshGamma i j c (jointNonLocal (fin3OtherTwo i).1 (fin3OtherTwo j).2).1 = c.2.1 ∧
      mkChshGamma i j c (jointNonLocal (fin3OtherTwo i).2 (fin3OtherTwo j).1).1 = c.2.2 ∧
      mkChshGamma i j c (jointNonLocal (fin3OtherTwo i).2 (fin3OtherTwo j).2).1 =
        c.1 + c.2.1 + c.2.2 + 1 := by
    rcases c with ⟨c1, c2, c3⟩
    fin_cases i <;> fin_cases j <;> fin_cases c1 <;> fin_cases c2 <;> fin_cases c3 <;> decide
  set r := fin3OtherTwo i
  set col := fin3OtherTwo j
  have hfilter :
      (Finset.univ.filter (fun q : Fin 3 × Fin 3 =>
        (jointNonLocal q.1 q.2).1 ∈ cncBoundary (t2BarCncOf i j))) =
        {(r.1, col.1), (r.1, col.2), (r.2, col.1), (r.2, col.2)} := by
    dsimp only [r, col]; fin_cases i <;> fin_cases j <;> decide +revert
  have hdist :
      (r.1, col.1) ≠ (r.1, col.2) ∧ (r.1, col.1) ≠ (r.2, col.1) ∧
      (r.1, col.1) ≠ (r.2, col.2) ∧ (r.1, col.2) ≠ (r.2, col.1) ∧
      (r.1, col.2) ≠ (r.2, col.2) ∧ (r.2, col.1) ≠ (r.2, col.2) := by
    dsimp only [r, col]; fin_cases i <;> fin_cases j <;> decide +revert
  have hsum_eq :
      (∑ q : Fin 3 × Fin 3,
        (if (jointNonLocal q.1 q.2).1 ∈ cncBoundary (t2BarCncOf i j) then
          (-1 : ℝ) ^ (mkChshGamma i j c (jointNonLocal q.1 q.2).1).val else 0) *
          y (jointNonLocal q.1 q.2)) =
        ∑ q ∈ Finset.univ.filter (fun q : Fin 3 × Fin 3 =>
          (jointNonLocal q.1 q.2).1 ∈ cncBoundary (t2BarCncOf i j)),
          (-1 : ℝ) ^ (mkChshGamma i j c (jointNonLocal q.1 q.2).1).val *
            y (jointNonLocal q.1 q.2) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs <;> simp
  rw [hsum_eq, hfilter, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert,
    Finset.sum_singleton]
  · rw [hg.1, hg.2.1, hg.2.2.1, hg.2.2.2]; ring
  · simp [hdist.2.2.2.2.2]
  · simp [hdist.2.2.2.1, hdist.2.2.2.2.1]
  · simp [hdist.1, hdist.2.1, hdist.2.2.1]

/-- Evaluation of the canonical CHSH slack `(chshHalfspace canonChshParam) · canonV = -2`. -/
lemma chshHalfspace_canonChshParam_slack_canonV :
    halfspaceSlack (chshHalfspace canonChshParam) canonV = -2 := by
  have h2 : fin3OtherTwo 2 = (0, 1) := rfl
  have h4 : (1 + 1 + 1 + 1 : ZMod 2).val = 0 := rfl
  rw [halfspaceSlack_apply, chshHalfspace_rhs, canonChshParam_def, chshHalfspace_lin_symm_apply,
    h2, zmod2_val_one, h4, canonV_def, mkNonLocalVec_jointNonLocal, mkNonLocalVec_jointNonLocal,
    mkNonLocalVec_jointNonLocal, mkNonLocalVec_jointNonLocal]
  norm_num

/-- `canonChshParam` is dual to `canonVParam`. -/
lemma chshDualEquiv_canonChshParam :
    (chshDualEquiv canonChshParam).1 = canonVParam := by
  have hlt : halfspaceSlack (chshHalfspace canonChshParam) (merminVertex canonVParam) < 0 := by
    rw [merminVertex_canonVParam, chshHalfspace_canonChshParam_slack_canonV]
    norm_num
  exact ((halfspaceSlack_chshHalfspace_lt_zero_iff canonChshParam canonVParam).mp hlt).symm

/-- Row-major `Fin 9` index `3 * r + c` corresponding to `jointNonLocal r c`. -/
@[expose] def nlIdx (r c : Fin 3) : Fin 9 := ⟨3 * r.val + c.val, by omega⟩

/-- Identification of `nlAt (nlIdx r c)` with `jointNonLocal r c`. -/
lemma nlAt_nlIdx : ∀ r c : Fin 3, nlAt (nlIdx r c) = jointNonLocal r c := by decide

/-- Integer $9$-vector representing the linear part of `chshHalfspace (chshParamEquiv.symm p)`. -/
@[expose] def chshIntRow (p : (Fin 3 × Fin 3) × (ZMod 2 × ZMod 2 × ZMod 2)) (idx : Fin 9) : ℤ :=
  let a := (nlAt idx).1
  let r := fin3OtherTwo p.1.1
  let col := fin3OtherTwo p.1.2
  if a == (jointNonLocal r.1 col.1).1 then (-1 : ℤ) ^ p.2.1.val
  else if a == (jointNonLocal r.1 col.2).1 then (-1 : ℤ) ^ p.2.2.1.val
  else if a == (jointNonLocal r.2 col.1).1 then (-1 : ℤ) ^ p.2.2.2.val
  else if a == (jointNonLocal r.2 col.2).1 then (-1 : ℤ) ^ (p.2.1 + p.2.2.1 + p.2.2.2 + 1).val
  else 0

/-- Linear part of `chshHalfspace (chshParamEquiv.symm p)` agrees with `linOfIntRow`. -/
lemma chshHalfspace_lin_eq_linOfIntRow
    (p : (Fin 3 × Fin 3) × (ZMod 2 × ZMod 2 × ZMod 2)) :
    (chshHalfspace (chshParamEquiv.symm p)).lin = linOfIntRow (chshIntRow p) := by
  rcases p with ⟨⟨i, j⟩, c⟩
  refine LinearMap.ext fun y => ?_
  rw [chshHalfspace_lin_symm_apply, linOfIntRow_apply]
  let k11 := nlIdx (fin3OtherTwo i).1 (fin3OtherTwo j).1
  let k12 := nlIdx (fin3OtherTwo i).1 (fin3OtherTwo j).2
  let k21 := nlIdx (fin3OtherTwo i).2 (fin3OtherTwo j).1
  let k22 := nlIdx (fin3OtherTwo i).2 (fin3OtherTwo j).2
  have hk_ne : k11 ≠ k12 ∧ k11 ≠ k21 ∧ k11 ≠ k22 ∧ k12 ≠ k21 ∧ k12 ≠ k22 ∧ k21 ≠ k22 := by
    fin_cases i <;> fin_cases j <;> decide
  have hzero : ∀ k : Fin 9, k ∉ ({k11, k12, k21, k22} : Finset (Fin 9)) →
      chshIntRow ((i, j), c) k = 0 := by
    intro k hk
    have hnot : k ≠ k11 ∧ k ≠ k12 ∧ k ≠ k21 ∧ k ≠ k22 := by
      simpa [Finset.mem_insert, Finset.mem_singleton, not_or] using hk
    have hne (r' c' : Fin 3) (hkr : k ≠ nlIdx r' c') :
        (nlAt k).1 ≠ (jointNonLocal r' c').1 :=
      fun h => hkr (nlAt_injective (Subtype.ext (by rw [nlAt_nlIdx]; exact h)))
    simp [chshIntRow, hne _ _ hnot.1, hne _ _ hnot.2.1, hne _ _ hnot.2.2.1, hne _ _ hnot.2.2.2]
  have hsum : ∑ k : Fin 9, (chshIntRow ((i, j), c) k : ℝ) * y (nlAt k) =
      ∑ k ∈ ({k11, k12, k21, k22} : Finset (Fin 9)),
        (chshIntRow ((i, j), c) k : ℝ) * y (nlAt k) := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_).symm
    rw [hzero k hk, Int.cast_zero, zero_mul]
  rw [hsum, Finset.sum_insert (by simp [hk_ne.1, hk_ne.2.1, hk_ne.2.2.1]),
    Finset.sum_insert (by simp [hk_ne.2.2.2.1, hk_ne.2.2.2.2.1]),
    Finset.sum_insert (by simp [hk_ne.2.2.2.2.2]), Finset.sum_singleton]
  have hdec : ∀ (i' j' : Fin 3) (c1 c2 c3 : ZMod 2),
      chshIntRow ((i', j'), (c1, c2, c3)) (nlIdx (fin3OtherTwo i').1 (fin3OtherTwo j').1) =
        (-1 : ℤ) ^ c1.val ∧
      chshIntRow ((i', j'), (c1, c2, c3)) (nlIdx (fin3OtherTwo i').1 (fin3OtherTwo j').2) =
        (-1 : ℤ) ^ c2.val ∧
      chshIntRow ((i', j'), (c1, c2, c3)) (nlIdx (fin3OtherTwo i').2 (fin3OtherTwo j').1) =
        (-1 : ℤ) ^ c3.val ∧
      chshIntRow ((i', j'), (c1, c2, c3)) (nlIdx (fin3OtherTwo i').2 (fin3OtherTwo j').2) =
        (-1 : ℤ) ^ (c1 + c2 + c3 + 1).val := by
    decide
  obtain ⟨hv1, hv2, hv3, hv4⟩ := hdec i j c.1 c.2.1 c.2.2
  rw [hv1, hv2, hv3, hv4, nlAt_nlIdx, nlAt_nlIdx, nlAt_nlIdx, nlAt_nlIdx]
  push_cast
  ring

/-- Integer slack `2 + dotInt9 (chshIntRow p) z` of a CHSH halfspace on `vecOfIntRow z`. -/
@[expose] def chshSlack2Int (p : (Fin 3 × Fin 3) × (ZMod 2 × ZMod 2 × ZMod 2))
    (z : Fin 9 → ℤ) : ℤ :=
  2 + dotInt9 (chshIntRow p) z

/-- Exact CHSH slack on `vecOfIntRow z` via `chshSlack2Int`. -/
lemma halfspaceSlack_chshHalfspace_symm_vecOfIntRow
    (p : (Fin 3 × Fin 3) × (ZMod 2 × ZMod 2 × ZMod 2)) (z : Fin 9 → ℤ) :
    halfspaceSlack (chshHalfspace (chshParamEquiv.symm p)) (vecOfIntRow z) =
      (chshSlack2Int p z : ℝ) := by
  rw [halfspaceSlack_apply, chshHalfspace_rhs, chshHalfspace_lin_eq_linOfIntRow,
    linOfIntRow_vecOfIntRow]
  dsimp only [chshSlack2Int]
  push_cast
  ring

/-- Every $\bar T_2$ neighbor $w$ of the $\bar T_2$ vertex dual to $h$ satisfies
$(h \cdot w) \le 0$. -/
theorem t2Bar_neighbor_halfspaceSlack_le_zero (h : ChshParam) {w : NonLocalVec}
    (hw : w ∈ merminT2VertexFinset)
    (hnbr : IsPolytopeNeighbor merminHalfspaces
      (merminVertex (chshDualEquiv h).1) w) :
    halfspaceSlack (chshHalfspace h) w ≤ 0 := by
  have hw' : w ∈ merminVertexFinset :=
    merminVertexFinset_eq_union ▸ Finset.mem_union_right _ hw
  exact le_of_eq ((halfspaceSlack_chshHalfspace_eq_zero_iff_isPolytopeNeighbor h hw').mpr hnbr)

/-- Every distinct $\bar T_2$ non-neighbor $w$ of the $\bar T_2$ vertex dual to $h$ satisfies
$(h \cdot w) \ge 2$. -/
theorem t2Bar_nonNeighbor_halfspaceSlack_ge_two (h : ChshParam) {w : NonLocalVec}
    (hw : w ∈ merminT2VertexFinset)
    (hne : merminVertex (chshDualEquiv h).1 ≠ w)
    (hnon : ¬ IsPolytopeNeighbor merminHalfspaces
      (merminVertex (chshDualEquiv h).1) w) :
    2 ≤ halfspaceSlack (chshHalfspace h) w := by
  obtain ⟨pw, hpw, rfl⟩ := (mem_merminT2VertexFinset_iff w).mp hw
  have hw' : merminVertex pw ∈ merminVertexFinset :=
    (mem_merminVertexFinset_iff _).mpr ⟨pw, rfl⟩
  have hne_neg : halfspaceSlack (chshHalfspace h) (merminVertex pw) ≠ -2 := by
    intro hneg
    have heq := (halfspaceSlack_chshHalfspace_lt_zero_iff h pw).mp (by linarith)
    exact hne (congrArg merminVertex heq.symm)
  have hne_zero : halfspaceSlack (chshHalfspace h) (merminVertex pw) ≠ 0 := by
    intro hzero
    exact hnon ((halfspaceSlack_chshHalfspace_eq_zero_iff_isPolytopeNeighbor h hw').mp hzero)
  have hmem := halfspaceSlack_chshHalfspace_mem_pos_of_t2Bar hpw h hne_neg hne_zero
  rcases hmem with h2 | h4 | h6
  · linarith
  · linarith
  · simp only [Set.mem_singleton_iff] at h6
    linarith

/-- DD Condition (3) cross-ratio bound for distinct non-neighboring $\bar T_2$ vertices:
$(h_1 \cdot v)(h_2 \cdot w) \le (h_1 \cdot w)(h_2 \cdot v)$. -/
theorem crossRatio_nonNeighbor_t2Bar (h1 h2 : ChshParam) :
    let v := merminVertex (chshDualEquiv h1).1
    let w := merminVertex (chshDualEquiv h2).1
    v ≠ w → ¬ IsPolytopeNeighbor merminHalfspaces v w →
      halfspaceSlack (chshHalfspace h1) v * halfspaceSlack (chshHalfspace h2) w ≤
        halfspaceSlack (chshHalfspace h1) w * halfspaceSlack (chshHalfspace h2) v := by
  intro v w hne hnon
  have hv : v ∈ merminT2VertexFinset :=
    (mem_merminT2VertexFinset_iff _).mpr ⟨_, (chshDualEquiv h1).2, rfl⟩
  have hw : w ∈ merminT2VertexFinset :=
    (mem_merminT2VertexFinset_iff _).mpr ⟨_, (chshDualEquiv h2).2, rfl⟩
  have hnon_wv : ¬ IsPolytopeNeighbor merminHalfspaces w v := by
    intro hnbr
    apply hnon
    rw [isPolytopeNeighbor_iff] at hnbr ⊢
    rw [jointRank_comm]
    exact ⟨hnbr.2.1, hnbr.1, hnbr.2.2⟩
  have hs11 : halfspaceSlack (chshHalfspace h1) v = -2 :=
    halfspaceSlack_chshHalfspace_dual_eq_neg_two h1
  have hs22 : halfspaceSlack (chshHalfspace h2) w = -2 :=
    halfspaceSlack_chshHalfspace_dual_eq_neg_two h2
  have hs12 : 2 ≤ halfspaceSlack (chshHalfspace h1) w :=
    t2Bar_nonNeighbor_halfspaceSlack_ge_two h1 hw hne hnon
  have hs21 : 2 ≤ halfspaceSlack (chshHalfspace h2) v :=
    t2Bar_nonNeighbor_halfspaceSlack_ge_two h2 hv hne.symm hnon_wv
  rw [hs11, hs22]
  nlinarith

end Papers.arxiv_2312_10734
