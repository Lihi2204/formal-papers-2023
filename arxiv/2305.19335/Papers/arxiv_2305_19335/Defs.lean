/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mike Cummings, Sergio Da Silva, Megumi
   Harada, Jenna Rajchgot, "Gröbner geometry for regular nilpotent Hessenberg Schubert cells",
   arXiv:2305.19335, https://arxiv.org/abs/2305.19335, DOI:
   https://doi.org/10.1016/j.jpaa.2024.107648. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.FlagVarieties.AffinePaving
public import PaperLib.AlgebraicGeometry.FlagVarieties.Hessenberg
public import PaperLib.AlgebraicGeometry.FlagVarieties.ParabolicBruhat
public import PaperLib.LinearAlgebra.Matrix.IsospectralStaircase
public import PaperLib.RingTheory.Groebner.GeometricVertexDecomposition

/-!
# Definitions for Regular Nilpotent Hessenberg Schubert Cells

Shared definitions and `@[simp]`/`_def`/`_iff`/`_apply` APIs for regular nilpotent Hessenberg
varieties, opposite-Borel patch ideals, Schubert cell coordinates $\Omega_w$, cell ideals
$J_{w, h}$, specialization $\psi_w$, lex orders $<_n$ and $<_n^w$, and positive torus weights.

## Main declarations

- `IsIndecomposableHessenberg`, `vPerm`: indecomposable Hessenberg functions and $v_w = w_0 w$.
- `regNilpotent`, `regNilpotentHess`: regular nilpotent matrix $\mathsf{N}$ and variety.
- `permFlag`, `sTorusGL`, `sFixedPoints`, `IsHessPerm`: permutation flags, circle action
  $\mathsf{S}$, fixed-point locus, and Hessenberg permutations.
- `patchGenGL`, `patchPoly`, `hessPatchIdeal`: generic patch matrix, $f^w_{k,\ell}$, $I_{w, h}$.
- `CellIdx`, `cellIdxEquivInversions`, `cellIdxRevPermEquivPatchIdx`, `cellToPatch`, `omegaGL`,
  `cellChartZariskiHomeomorph`, `omegaGenGL`, `cellPoly`, `hessCellIdeal`: cell coordinates,
  Zariski homeomorphism, $g^w_{k,\ell}$, and $J_{w, h}$.
- `lambdaPart`, `lambdaSize`, `NonzeroGenIdx`, `cellIdealHeight`: $\lambda_h$ and $\Lambda_{w,h}$.
- `droppedVars`, `psiVar`, `psiMap`: dropped variables $D_w$ and specialization map $\psi_w$.
- `w0OrderKey`, `w0MonomialOrder`, `cellOrderKey`, `cellMonomialOrder`: lex orders $<_n$, $<_n^w$.
- `w0Weight`, `cellWeight`: positive $\mathsf{S}$-weights on $R[\mathbf{x}_{w_0}]$ and
  $R[\mathbf{z}_w]$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2305.19335`, `\eqref{eqn:N}`,
`\eqref{eqn:Omega_ij}`, `\eqref{eqn: def Dw}`).

## Formalization Notes

None in this definitions module.
-/

@[expose] public section

open AlgebraicGeometry Matrix Module Module.CompleteFlag
open scoped MonomialOrder

namespace Papers.arxiv_2305_19335

section PaperLibCompat

export PaperLib.Module (hessenbergVariety mem_hessenbergVariety_iff
  smul_stdCompleteFlag_mem_hessenbergVariety_iff)
export PaperLib.AlgebraicGeometry (IsAffinePaving affineZariskiHomeomorphOfEquiv
  affineZariskiHomeomorphOfEquiv_apply)
export PaperLib.Module.CompleteFlag (oppBorelChart bruhatCell_subset_oppBorelChart
  smul_stdCompleteFlag_mem_oppBorelChart_iff flagZariskiTopology bruhatCellZariskiHomeomorph
  bruhatCellZariskiHomeomorph_apply isClosed_flagZariski_hessenbergVariety
  isClosed_flagZariski_stdSchubertVariety stdSchubertVariety_revPerm_mul_eq_biUnion_bruhatCell
  isAffinePaving_bruhatCell exists_linearExtension_bruhatLE)

/-- Compatibility subtype representation of opposite-Borel patch indices. -/
abbrev PatchIdx {n : ℕ} (w : Equiv.Perm (Fin n)) : Type :=
  {p : Fin n × Fin n // p.2 < w.symm p.1}

def patchIdxEquiv {n : ℕ} (w : Equiv.Perm (Fin n)) :
    PatchIdx w ≃ PaperLib.Module.CompleteFlag.PatchIdx w where
  toFun p := ⟨p.1.1, p.1.2, p.2⟩
  invFun q := ⟨(q.row, q.col), q.col_lt⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem card_patchIdx {n : ℕ} (w : Equiv.Perm (Fin n)) :
    Fintype.card (PatchIdx w) = n.choose 2 := by
  rw [Fintype.card_congr (patchIdxEquiv w), PaperLib.Module.CompleteFlag.card_patchIdx]

section PatchGLCompat
variable {n : ℕ} {R S : Type*} [CommRing R] [CommRing S]

noncomputable def patchLowerGL (w : Equiv.Perm (Fin n)) (x : PatchIdx w → R) : GL (Fin n) R :=
  PaperLib.Module.CompleteFlag.patchLowerGL w (x ∘ (patchIdxEquiv w).symm)

@[simp] theorem coe_patchLowerGL_apply_self (w : Equiv.Perm (Fin n)) (x : PatchIdx w → R)
    (a : Fin n) : (patchLowerGL w x : Matrix (Fin n) (Fin n) R) a a = 1 :=
  PaperLib.Module.CompleteFlag.coe_patchLowerGL_apply_self w _ a

@[simp] theorem coe_patchLowerGL_apply_of_lt (w : Equiv.Perm (Fin n)) (x : PatchIdx w → R)
    {a j : Fin n} (haj : a < j) : (patchLowerGL w x : Matrix (Fin n) (Fin n) R) a j = 0 :=
  PaperLib.Module.CompleteFlag.coe_patchLowerGL_apply_of_lt w _ haj

@[simp] theorem coe_patchLowerGL_apply_of_gt (w : Equiv.Perm (Fin n)) (x : PatchIdx w → R)
    {a j : Fin n} (hja : j < a) :
    (patchLowerGL w x : Matrix (Fin n) (Fin n) R) a j = x ⟨(w a, j), by simpa using hja⟩ :=
  PaperLib.Module.CompleteFlag.coe_patchLowerGL_apply_of_gt w _ hja

noncomputable def patchGL (w : Equiv.Perm (Fin n)) (x : PatchIdx w → R) : GL (Fin n) R :=
  PaperLib.Module.CompleteFlag.patchGL w (x ∘ (patchIdxEquiv w).symm)

theorem patchGL_def (w : Equiv.Perm (Fin n)) (x : PatchIdx w → R) :
    patchGL w x = TauCeti.permutationGL (k := R) w * patchLowerGL w x :=
  PaperLib.Module.CompleteFlag.patchGL_def w _

@[simp] theorem coe_patchGL_apply_eq (w : Equiv.Perm (Fin n)) (x : PatchIdx w → R) (j : Fin n) :
    (patchGL w x : Matrix (Fin n) (Fin n) R) (w j) j = 1 :=
  PaperLib.Module.CompleteFlag.coe_patchGL_apply_eq w _ j

@[simp] theorem coe_patchGL_apply_of_gt (w : Equiv.Perm (Fin n)) (x : PatchIdx w → R)
    {i j : Fin n} (hj : w.symm i < j) : (patchGL w x : Matrix (Fin n) (Fin n) R) i j = 0 :=
  PaperLib.Module.CompleteFlag.coe_patchGL_apply_of_gt w _ hj

@[simp] theorem coe_patchGL_apply_of_lt (w : Equiv.Perm (Fin n)) (x : PatchIdx w → R)
    {i j : Fin n} (hj : j < w.symm i) :
    (patchGL w x : Matrix (Fin n) (Fin n) R) i j = x ⟨(i, j), hj⟩ :=
  PaperLib.Module.CompleteFlag.coe_patchGL_apply_of_lt w _ hj

theorem patchGL_injective (w : Equiv.Perm (Fin n)) :
    Function.Injective (patchGL w : (PatchIdx w → R) → GL (Fin n) R) := by
  intro x y h
  have h' := PaperLib.Module.CompleteFlag.patchGL_injective w h
  funext p
  simpa using congrFun h' (patchIdxEquiv w p)

@[simp] theorem map_patchGL (f : R →+* S) (w : Equiv.Perm (Fin n)) (x : PatchIdx w → R) :
    GeneralLinearGroup.map f (patchGL w x) = patchGL w (f ∘ x) :=
  PaperLib.Module.CompleteFlag.map_patchGL f w (x ∘ (patchIdxEquiv w).symm)

end PatchGLCompat

section PatchChartsCompat
variable {K : Type*} [Field K] {n : ℕ}

theorem mem_oppBorelChart_iff {w : Equiv.Perm (Fin n)} {F : CompleteFlag K n (Fin n → K)} :
    F ∈ oppBorelChart K w ↔ ∃ x : PatchIdx w → K, patchGL w x • stdCompleteFlag K n = F := by
  rw [PaperLib.Module.CompleteFlag.mem_oppBorelChart_iff]
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨y ∘ patchIdxEquiv w, by
      simpa [patchGL, Function.comp_assoc, Equiv.self_comp_symm] using hy⟩,
    fun ⟨x, hx⟩ ↦ ⟨x ∘ (patchIdxEquiv w).symm, hx⟩⟩

theorem patchGL_smul_stdCompleteFlag_injective (w : Equiv.Perm (Fin n)) :
    Function.Injective (fun x : PatchIdx w → K ↦ patchGL w x • stdCompleteFlag K n) := by
  intro x y h
  have h' := PaperLib.Module.CompleteFlag.patchGL_smul_stdCompleteFlag_injective w h
  funext p
  simpa using congrFun h' (patchIdxEquiv w p)

theorem mem_bruhatCell_patchGL_iff (w : Equiv.Perm (Fin n)) (x : PatchIdx w → K) :
    patchGL w x • stdCompleteFlag K n ∈ bruhatCell K w ↔
      ∀ p : PatchIdx w, w p.1.2 < p.1.1 → x p = 0 := by
  rw [patchGL, PaperLib.Module.CompleteFlag.mem_bruhatCell_patchGL_iff]
  exact ⟨fun h p hp ↦ h (patchIdxEquiv w p) hp,
    fun h q hq ↦ h ((patchIdxEquiv w).symm q) hq⟩

theorem continuous_flagZariski_patchGL_smul (w : Equiv.Perm (Fin n)) :
    @Continuous (PatchIdx w → K) (CompleteFlag K n (Fin n → K))
      (affineZariskiTopology K (PatchIdx w)) (flagZariskiTopology K n)
      (fun x ↦ patchGL w x • stdCompleteFlag K n) := by
  let _ := affineZariskiTopology K (PatchIdx w)
  let _ := affineZariskiTopology K (PaperLib.Module.CompleteFlag.PatchIdx w)
  let _ := flagZariskiTopology K n
  have hcomp : (fun x : PatchIdx w → K ↦ patchGL w x • stdCompleteFlag K n) =
      (fun y : PaperLib.Module.CompleteFlag.PatchIdx w → K ↦
        PaperLib.Module.CompleteFlag.patchGL w y • stdCompleteFlag K n) ∘
        (affineZariskiHomeomorphOfEquiv K (patchIdxEquiv w)) := by
    funext x; dsimp [patchGL]; congr 2
    funext q; exact (affineZariskiHomeomorphOfEquiv_apply (patchIdxEquiv w) x q).symm
  rw [hcomp]
  exact (PaperLib.Module.CompleteFlag.continuous_flagZariski_patchGL_smul w).comp
    (affineZariskiHomeomorphOfEquiv K (patchIdxEquiv w)).continuous

end PatchChartsCompat

section PatchTransitionCompat
variable (R : Type*) [CommRing R] {n : ℕ}

noncomputable def patchRenameEquiv (w : Equiv.Perm (Fin n)) :
    MvPolynomial (PatchIdx w) R ≃ₐ[R]
      MvPolynomial (PaperLib.Module.CompleteFlag.PatchIdx w) R :=
  MvPolynomial.renameEquiv R (patchIdxEquiv w)

noncomputable def patchTransitionDelta (v w : Equiv.Perm (Fin n)) :
    MvPolynomial (PatchIdx v) R :=
  (patchRenameEquiv R v).symm (PaperLib.Module.CompleteFlag.patchTransitionDelta R v w)

@[simp] theorem aeval_patchTransitionDelta {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (v w : Equiv.Perm (Fin n)) (y : PatchIdx v → S) :
    MvPolynomial.aeval y (patchTransitionDelta R v w) = Matrix.leadingBlockMinorProduct id
      (((TauCeti.permutationGL (k := S) w)⁻¹ * patchGL v y : GL (Fin n) S) :
        Matrix (Fin n) (Fin n) S) := by
  rw [patchTransitionDelta, patchGL, ← PaperLib.Module.CompleteFlag.aeval_patchTransitionDelta
    (R := R) v w (y ∘ (patchIdxEquiv v).symm)]
  change ((MvPolynomial.aeval y).comp (patchRenameEquiv R v).symm.toAlgHom) _ = _
  congr 1; ext q; simp [patchRenameEquiv]

@[simp] theorem eval_patchTransitionDelta {R : Type*} [CommRing R]
    (v w : Equiv.Perm (Fin n)) (y : PatchIdx v → R) :
    MvPolynomial.eval y (patchTransitionDelta R v w) = Matrix.leadingBlockMinorProduct id
      (((TauCeti.permutationGL (k := R) w)⁻¹ * patchGL v y : GL (Fin n) R) :
        Matrix (Fin n) (Fin n) R) := by
  rw [← MvPolynomial.aeval_eq_eval]; exact aeval_patchTransitionDelta (R := R) (S := R) v w y

noncomputable def patchLocEquiv (v w : Equiv.Perm (Fin n)) :
    Localization.Away (patchTransitionDelta R v w) ≃ₐ[R]
      Localization.Away (PaperLib.Module.CompleteFlag.patchTransitionDelta R v w) :=
  let Δ := patchTransitionDelta R v w
  let Δ' := PaperLib.Module.CompleteFlag.patchTransitionDelta R v w
  let e := patchRenameEquiv R v
  let ι := IsScalarTower.toAlgHom R (MvPolynomial (PatchIdx v) R) (Localization.Away Δ)
  let ι' := IsScalarTower.toAlgHom R (MvPolynomial (PaperLib.Module.CompleteFlag.PatchIdx v) R)
    (Localization.Away Δ')
  have h1 : IsUnit ((ι'.comp e.toAlgHom).toRingHom Δ) := by
    change IsUnit (ι' (e Δ))
    have heΔ : e Δ = Δ' := e.apply_symm_apply Δ'
    rw [heΔ]; exact IsLocalization.Away.algebraMap_isUnit Δ'
  have h2 : IsUnit ((ι.comp e.symm.toAlgHom).toRingHom Δ') := by
    change IsUnit (ι (e.symm Δ'))
    exact IsLocalization.Away.algebraMap_isUnit Δ
  let f : Localization.Away Δ →ₐ[R] Localization.Away Δ' :=
    { IsLocalization.Away.lift Δ (g := (ι'.comp e.toAlgHom).toRingHom) h1 with
      commutes' := fun r ↦ by
        rw [IsScalarTower.algebraMap_apply R (MvPolynomial (PatchIdx v) R) (Localization.Away Δ),
          RingHom.toFun_eq_coe, IsLocalization.Away.lift_eq]
        exact (ι'.comp e.toAlgHom).commutes r }
  let g : Localization.Away Δ' →ₐ[R] Localization.Away Δ :=
    { IsLocalization.Away.lift Δ' (g := (ι.comp e.symm.toAlgHom).toRingHom) h2 with
      commutes' := fun r ↦ by
        rw [IsScalarTower.algebraMap_apply R
            (MvPolynomial (PaperLib.Module.CompleteFlag.PatchIdx v) R) (Localization.Away Δ'),
          RingHom.toFun_eq_coe, IsLocalization.Away.lift_eq]
        exact (ι.comp e.symm.toAlgHom).commutes r }
  AlgEquiv.ofAlgHom f g
    (by
      apply AlgHom.toRingHom_injective
      apply IsLocalization.ringHom_ext (Submonoid.powers Δ')
      apply MvPolynomial.ringHom_ext
      · intro r
        simp only [RingHom.comp_apply, AlgHom.coe_toRingHom, ← MvPolynomial.algebraMap_eq]
        rw [← IsScalarTower.algebraMap_apply R
            (MvPolynomial (PaperLib.Module.CompleteFlag.PatchIdx v) R)
            (Localization.Away (PaperLib.Module.CompleteFlag.patchTransitionDelta R v w)),
          AlgHom.commutes, AlgHom.commutes]
      · intro p
        change f (g (algebraMap _ (Localization.Away Δ') (MvPolynomial.X p))) =
          algebraMap _ (Localization.Away Δ') (MvPolynomial.X p)
        have hg : g (algebraMap _ (Localization.Away Δ') (MvPolynomial.X p)) =
            algebraMap _ (Localization.Away Δ) (e.symm (MvPolynomial.X p)) :=
          IsLocalization.Away.lift_eq Δ' h2 (MvPolynomial.X p)
        have hf : f (algebraMap _ (Localization.Away Δ) (e.symm (MvPolynomial.X p))) =
            algebraMap _ (Localization.Away Δ') (e (e.symm (MvPolynomial.X p))) :=
          IsLocalization.Away.lift_eq Δ h1 (e.symm (MvPolynomial.X p))
        rw [hg, hf, e.apply_symm_apply])
    (by
      apply AlgHom.toRingHom_injective
      apply IsLocalization.ringHom_ext (Submonoid.powers Δ)
      apply MvPolynomial.ringHom_ext
      · intro r
        simp only [RingHom.comp_apply, AlgHom.coe_toRingHom, ← MvPolynomial.algebraMap_eq]
        rw [← IsScalarTower.algebraMap_apply R (MvPolynomial (PatchIdx v) R)
            (Localization.Away (patchTransitionDelta R v w)),
          AlgHom.commutes, AlgHom.commutes]
      · intro p
        change g (f (algebraMap _ (Localization.Away Δ) (MvPolynomial.X p))) =
          algebraMap _ (Localization.Away Δ) (MvPolynomial.X p)
        have hf : f (algebraMap _ (Localization.Away Δ) (MvPolynomial.X p)) =
            algebraMap _ (Localization.Away Δ') (e (MvPolynomial.X p)) :=
          IsLocalization.Away.lift_eq Δ h1 (MvPolynomial.X p)
        have hg : g (algebraMap _ (Localization.Away Δ') (e (MvPolynomial.X p))) =
            algebraMap _ (Localization.Away Δ) (e.symm (e (MvPolynomial.X p))) :=
          IsLocalization.Away.lift_eq Δ' h2 (e (MvPolynomial.X p))
        rw [hf, hg, e.symm_apply_apply])

private lemma patchLocEquiv_algebraMap (v w : Equiv.Perm (Fin n))
    (p : MvPolynomial (PatchIdx v) R) :
    patchLocEquiv R v w
        (algebraMap (MvPolynomial (PatchIdx v) R)
          (Localization.Away (patchTransitionDelta R v w)) p) =
      algebraMap (MvPolynomial (PaperLib.Module.CompleteFlag.PatchIdx v) R)
        (Localization.Away (PaperLib.Module.CompleteFlag.patchTransitionDelta R v w))
        (patchRenameEquiv R v p) :=
  IsLocalization.Away.lift_eq
    (S := Localization.Away (patchTransitionDelta R v w))
    (g := ((IsScalarTower.toAlgHom R (MvPolynomial (PaperLib.Module.CompleteFlag.PatchIdx v) R)
      (Localization.Away (PaperLib.Module.CompleteFlag.patchTransitionDelta R v w))).comp
      (patchRenameEquiv R v).toAlgHom).toRingHom)
    (patchTransitionDelta R v w)
    (by
      change IsUnit (algebraMap _ _ ((patchRenameEquiv R v) (patchTransitionDelta R v w)))
      rw [patchTransitionDelta, AlgEquiv.apply_symm_apply]
      exact IsLocalization.Away.algebraMap_isUnit _) p

private lemma patchLocEquiv_symm_algebraMap (v w : Equiv.Perm (Fin n))
    (p : MvPolynomial (PaperLib.Module.CompleteFlag.PatchIdx v) R) :
    (patchLocEquiv R v w).symm
        (algebraMap (MvPolynomial (PaperLib.Module.CompleteFlag.PatchIdx v) R)
          (Localization.Away (PaperLib.Module.CompleteFlag.patchTransitionDelta R v w)) p) =
      algebraMap (MvPolynomial (PatchIdx v) R)
        (Localization.Away (patchTransitionDelta R v w))
        ((patchRenameEquiv R v).symm p) :=
  IsLocalization.Away.lift_eq
    (S := Localization.Away (PaperLib.Module.CompleteFlag.patchTransitionDelta R v w))
    (g := ((IsScalarTower.toAlgHom R (MvPolynomial (PatchIdx v) R)
      (Localization.Away (patchTransitionDelta R v w))).comp
      (patchRenameEquiv R v).symm.toAlgHom).toRingHom)
    (PaperLib.Module.CompleteFlag.patchTransitionDelta R v w)
    (by exact IsLocalization.Away.algebraMap_isUnit (patchTransitionDelta R v w)) p

noncomputable def patchTransitionCoord (v w : Equiv.Perm (Fin n)) :
    PatchIdx w → Localization.Away (patchTransitionDelta R v w) :=
  fun p ↦ (patchLocEquiv R v w).symm
    (PaperLib.Module.CompleteFlag.patchTransitionCoord R v w (patchIdxEquiv w p))

noncomputable def patchTransitionBorel (v w : Equiv.Perm (Fin n)) :
    GL (Fin n) (Localization.Away (patchTransitionDelta R v w)) :=
  GeneralLinearGroup.map (patchLocEquiv R v w).symm.toRingHom
    (PaperLib.Module.CompleteFlag.patchTransitionBorel R v w)

theorem patchTransitionBorel_mem_upperTriangular (v w : Equiv.Perm (Fin n)) :
    patchTransitionBorel R v w ∈
      TauCeti.upperTriangularGroup (Fin n) (Localization.Away (patchTransitionDelta R v w)) := by
  rw [TauCeti.UpperTriangularGroup.mem_iff, patchTransitionBorel]
  exact (TauCeti.UpperTriangularGroup.mem_iff.mp
    (PaperLib.Module.CompleteFlag.patchTransitionBorel_mem_upperTriangular R v w)).map
    (patchLocEquiv R v w).symm.toRingHom

theorem patchGL_patchTransitionCoord_mul_borel (v w : Equiv.Perm (Fin n)) :
    patchGL w (patchTransitionCoord R v w) * patchTransitionBorel R v w =
      GeneralLinearGroup.map
        (algebraMap (MvPolynomial (PatchIdx v) R)
          (Localization.Away (patchTransitionDelta R v w)))
        (patchGL v (MvPolynomial.X : PatchIdx v → MvPolynomial (PatchIdx v) R)) := by
  have h1 := congrArg (GeneralLinearGroup.map (patchLocEquiv R v w).symm.toRingHom)
    (PaperLib.Module.CompleteFlag.patchGL_patchTransitionCoord_mul_borel R v w)
  rw [map_mul, PaperLib.Module.CompleteFlag.map_patchGL,
    PaperLib.Module.CompleteFlag.map_patchGL, PaperLib.Module.CompleteFlag.map_patchGL] at h1
  rw [patchGL, patchTransitionBorel, show patchTransitionCoord R v w ∘ (patchIdxEquiv w).symm =
    (patchLocEquiv R v w).symm.toRingHom ∘ PaperLib.Module.CompleteFlag.patchTransitionCoord R v w
      by funext q; simp [patchTransitionCoord]]
  rw [h1, patchGL, PaperLib.Module.CompleteFlag.map_patchGL]
  congr 1; funext q
  simp only [Function.comp_apply]
  exact (patchLocEquiv_symm_algebraMap R v w (MvPolynomial.X q)).trans (by simp [patchRenameEquiv])

theorem exists_polynomial_patchTransitionCoord (v w : Equiv.Perm (Fin n)) (p : PatchIdx w) :
    ∃ (m : ℕ) (P : MvPolynomial (PatchIdx v) R),
      patchTransitionCoord R v w p *
          algebraMap (MvPolynomial (PatchIdx v) R)
            (Localization.Away (patchTransitionDelta R v w)) (patchTransitionDelta R v w) ^ m =
        algebraMap (MvPolynomial (PatchIdx v) R)
          (Localization.Away (patchTransitionDelta R v w)) P :=
  IsLocalization.Away.surj (patchTransitionDelta R v w) (patchTransitionCoord R v w p)

noncomputable def patchTransitionAlgEquiv (v w : Equiv.Perm (Fin n)) :
    Localization.Away (patchTransitionDelta R w v) ≃ₐ[R]
      Localization.Away (patchTransitionDelta R v w) :=
  (patchLocEquiv R w v).trans
    ((PaperLib.Module.CompleteFlag.patchTransitionAlgEquiv R v w).trans (patchLocEquiv R v w).symm)

@[simp] theorem patchTransitionAlgEquiv_algebraMap_X (v w : Equiv.Perm (Fin n)) (p : PatchIdx w) :
    patchTransitionAlgEquiv R v w
        (algebraMap (MvPolynomial (PatchIdx w) R)
          (Localization.Away (patchTransitionDelta R w v)) (MvPolynomial.X p)) =
      patchTransitionCoord R v w p := by
  simp only [patchTransitionAlgEquiv, AlgEquiv.trans_apply, patchLocEquiv_algebraMap,
    patchRenameEquiv, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X,
    PaperLib.Module.CompleteFlag.patchTransitionAlgEquiv_algebraMap_X, patchTransitionCoord]

@[simp] theorem patchTransitionAlgEquiv_symm (v w : Equiv.Perm (Fin n)) :
    (patchTransitionAlgEquiv R v w).symm = patchTransitionAlgEquiv R w v := by
  ext z
  simp [patchTransitionAlgEquiv, PaperLib.Module.CompleteFlag.patchTransitionAlgEquiv_symm]

end PatchTransitionCompat

end PaperLibCompat

/-! ### 1. Indecomposable Hessenberg functions and `vPerm` -/

section IndecomposableAndVPerm
variable {n : ℕ}

/-- An **indecomposable Hessenberg function**: Hessenberg and irreducible ($i < h(i)$ for
$i + 1 < n$). -/
def IsIndecomposableHessenberg (h : Fin n → Fin n) : Prop :=
  Matrix.IsHessenbergFunction h ∧ Matrix.IsIrreducibleHessenberg h
theorem isIndecomposableHessenberg_def (h : Fin n → Fin n) : IsIndecomposableHessenberg h =
    (Matrix.IsHessenbergFunction h ∧ Matrix.IsIrreducibleHessenberg h) := rfl
@[grind =] theorem isIndecomposableHessenberg_iff {h : Fin n → Fin n} :
    IsIndecomposableHessenberg h ↔
      Matrix.IsHessenbergFunction h ∧ Matrix.IsIrreducibleHessenberg h := Iff.rfl
/-- Decidability of `IsIndecomposableHessenberg` on `Fin n`. -/
instance instDecidableIsIndecomposableHessenberg (h : Fin n → Fin n) :
    Decidable (IsIndecomposableHessenberg h) :=
  decidable_of_iff _ isIndecomposableHessenberg_iff.symm

namespace IsIndecomposableHessenberg
variable {h : Fin n → Fin n}
theorem isHessenbergFunction (hh : IsIndecomposableHessenberg h) :
    Matrix.IsHessenbergFunction h := hh.1
theorem mono (hh : IsIndecomposableHessenberg h) : Monotone h := hh.1.mono
theorem le_apply (hh : IsIndecomposableHessenberg h) (i : Fin n) : i ≤ h i := hh.1.le_apply i
theorem isIrreducible (hh : IsIndecomposableHessenberg h) :
    Matrix.IsIrreducibleHessenberg h := hh.2
theorem lt_apply_of_lt (hh : IsIndecomposableHessenberg h) {i : Fin n} (hi : i.val + 1 < n) :
    i < h i := (Matrix.isIrreducibleHessenberg_def h).mp hh.2 i hi
theorem succ_le_apply_val (hh : IsIndecomposableHessenberg h) {i : Fin n} (hi : i.val + 1 < n) :
    i.val + 1 ≤ (h i).val := by have := Fin.lt_def.mp (hh.lt_apply_of_lt hi); omega
/-- For an indecomposable Hessenberg function, $h(\ell) < k$ forces $\ell + 1 < k$. -/
theorem lt_of_apply_lt (hh : IsIndecomposableHessenberg h) {k l : Fin n} (hkl : h l < k) :
    l.val + 1 < k.val := by
  have hle : l.val ≤ (h l).val := hh.le_apply l; have hlt : (h l).val < k.val := Fin.lt_def.mp hkl
  have := k.isLt; have := hh.succ_le_apply_val (i := l) (by omega); omega
end IsIndecomposableHessenberg

/-- The reversed permutation $v_w \coloneqq w_0 w \in \mathfrak{S}_n$. -/
def vPerm (w : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) := Fin.revPerm * w
theorem vPerm_def (w : Equiv.Perm (Fin n)) : vPerm w = Fin.revPerm * w := rfl
@[simp, grind =] theorem vPerm_apply (w : Equiv.Perm (Fin n)) (j : Fin n) :
    vPerm w j = (w j).rev := rfl
@[simp, grind =] theorem vPerm_symm_apply (w : Equiv.Perm (Fin n)) (j : Fin n) :
    (vPerm w).symm j = w.symm j.rev := by rw [vPerm_def, Equiv.Perm.mul_def]; rfl
@[simp] theorem vPerm_revPerm (n : ℕ) : vPerm (Fin.revPerm (n := n)) = 1 := by ext j; simp
@[simp] theorem revPerm_mul_vPerm (w : Equiv.Perm (Fin n)) : Fin.revPerm * vPerm w = w := by
  ext j; simp
@[simp] theorem vPerm_vPerm (w : Equiv.Perm (Fin n)) : vPerm (vPerm w) = w := by ext j; simp
theorem vPerm_apply_val (w : Equiv.Perm (Fin n)) (j : Fin n) :
    (vPerm w j).val = n - 1 - (w j).val := by simp [Fin.val_rev]; omega
theorem vPerm_apply_add_w_val (w : Equiv.Perm (Fin n)) (j : Fin n) :
    (vPerm w j).val + (w j).val + 1 = n := by have := (w j).isLt; rw [vPerm_apply_val]; omega
end IndecomposableAndVPerm

/-! ### 2. Regular nilpotent matrix and regular nilpotent Hessenberg variety -/

section RegularNilpotent
/-- Standard **regular nilpotent** Jordan block $\mathsf{N} \in M_n(R)$ ($1$ on $i + 1 = j$). -/
def regNilpotent (n : ℕ) (R : Type*) [Zero R] [One R] : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if i.val + 1 = j.val then 1 else 0
theorem regNilpotent_def (n : ℕ) (R : Type*) [Zero R] [One R] :
    regNilpotent n R = Matrix.of fun i j ↦ if i.val + 1 = j.val then 1 else 0 := rfl
@[simp, grind =] theorem regNilpotent_apply {n : ℕ} {R : Type*} [Zero R] [One R] (i j : Fin n) :
    regNilpotent n R i j = if i.val + 1 = j.val then 1 else 0 := rfl
@[simp] theorem regNilpotent_map {n : ℕ} {R S : Type*} [NonAssocSemiring R] [NonAssocSemiring S]
    (f : R →+* S) : (regNilpotent n R).map f = regNilpotent n S := by
  ext i j; simp only [Matrix.map_apply, regNilpotent_apply]; split_ifs <;> simp

/-- Right multiplication by `regNilpotent n R` shifts columns right and inserts a zero column. -/
theorem mul_regNilpotent_apply {n : ℕ} {R : Type*} [NonAssocSemiring R]
    (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (A * regNilpotent n R) i j = if h : 0 < j.val then A i ⟨j.val - 1, by omega⟩ else 0 := by
  simp only [Matrix.mul_apply, regNilpotent_apply]; split_ifs with hj
  · let j' : Fin n := ⟨j.val - 1, by omega⟩
    rw [Finset.sum_eq_single j' (fun k _ hne ↦ by
      simp [show k.val + 1 ≠ j.val from fun h ↦ hne (Fin.ext (by dsimp [j']; omega))])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [show j'.val + 1 = j.val by dsimp [j']; omega]; rfl
  · exact Finset.sum_eq_zero fun k _ ↦ by simp [show k.val + 1 ≠ j.val by omega]

/-- Left multiplication by `regNilpotent n R` shifts rows up and inserts a zero last row. -/
theorem regNilpotent_mul_apply {n : ℕ} {R : Type*} [NonAssocSemiring R]
    (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (regNilpotent n R * A) i j = if h : i.val + 1 < n then A ⟨i.val + 1, h⟩ j else 0 := by
  simp only [Matrix.mul_apply, regNilpotent_apply]; split_ifs with hi
  · rw [Finset.sum_eq_single (⟨i.val + 1, hi⟩ : Fin n) (fun k _ hne ↦ by
      simp [show i.val + 1 ≠ k.val from fun h ↦ hne (Fin.ext h.symm)])
      (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
  · exact Finset.sum_eq_zero fun k _ ↦ by have := k.isLt; simp [show i.val + 1 ≠ k.val by omega]

/-- The **regular nilpotent Hessenberg variety** $\mathrm{Hess}(\mathsf{N}, h)$. -/
def regNilpotentHess (K : Type*) [Field K] {n : ℕ} (h : Fin n → Fin n) :
    Set (CompleteFlag K n (Fin n → K)) := hessenbergVariety h (regNilpotent n K).mulVecLin
theorem regNilpotentHess_def (K : Type*) [Field K] {n : ℕ} (h : Fin n → Fin n) :
    regNilpotentHess K h = hessenbergVariety h (regNilpotent n K).mulVecLin := rfl
@[simp, grind =] theorem mem_regNilpotentHess_iff {K : Type*} [Field K] {n : ℕ}
    {h : Fin n → Fin n} {F : CompleteFlag K n (Fin n → K)} :
    F ∈ regNilpotentHess K h ↔ F ∈ hessenbergVariety h (regNilpotent n K).mulVecLin := Iff.rfl
/-- For monotone `h`, $g \cdot F^{\mathrm{std}}_\bullet \in \mathrm{Hess}(\mathsf{N}, h)$ iff
$g^{-1} \mathsf{N} g$ is a Hessenberg matrix for $h$. -/
theorem smul_stdCompleteFlag_mem_regNilpotentHess_iff {K : Type*} [Field K] {n : ℕ}
    {h : Fin n → Fin n} (hh : Monotone h) (g : GL (Fin n) K) :
    g • stdCompleteFlag K n ∈ regNilpotentHess K h ↔
      Matrix.IsHessenbergMatrix h (g⁻¹.val * regNilpotent n K * g.val) :=
  smul_stdCompleteFlag_mem_hessenbergVariety_iff hh g (regNilpotent n K)
/-- For monotone `h`, `regNilpotentHess K h` is closed in `flagZariskiTopology K n`. -/
theorem isClosed_flagZariski_regNilpotentHess {K : Type*} [Field K] {n : ℕ}
    {h : Fin n → Fin n} (hh : Monotone h) :
    @IsClosed (CompleteFlag K n (Fin n → K)) (flagZariskiTopology K n) (regNilpotentHess K h) :=
  isClosed_flagZariski_hessenbergVariety hh (regNilpotent n K)
end RegularNilpotent

/-! ### 3. Permutation flags, circle subgroup `S`, fixed points, and `IsHessPerm` -/

section TorusAndFixedPoints
variable {K : Type*} [Field K]

section PermFlag
variable (K)
/-- The **permutation flag** $P_w \cdot F^{\mathrm{std}}_\bullet \in \mathrm{Fl}_n(K^n)$. -/
noncomputable def permFlag {n : ℕ} (w : Equiv.Perm (Fin n)) : CompleteFlag K n (Fin n → K) :=
  TauCeti.permutationGL (k := K) w • stdCompleteFlag K n
theorem permFlag_def {n : ℕ} (w : Equiv.Perm (Fin n)) :
    permFlag K w = TauCeti.permutationGL (k := K) w • stdCompleteFlag K n := rfl
/-- Every permutation flag `permFlag K w` lies in the Bruhat cell $C_w$. -/
theorem permFlag_mem_bruhatCell {n : ℕ} (w : Equiv.Perm (Fin n)) :
    permFlag K w ∈ bruhatCell K w := by
  rw [permFlag_def, mem_bruhatCell_iff, equivQuotientUpperTriangular_symm_smul_stdCompleteFlag]
  exact TauCeti.mem_bruhatCell_iff.mpr ⟨1, one_mem _, by simp⟩
/-- Every permutation flag `permFlag K w` lies in the opposite-Borel chart $\mathcal{N}_w(K)$. -/
theorem permFlag_mem_oppBorelChart {n : ℕ} (w : Equiv.Perm (Fin n)) :
    permFlag K w ∈ oppBorelChart K w :=
  bruhatCell_subset_oppBorelChart w (permFlag_mem_bruhatCell K w)
/-- Distinct permutations define distinct permutation flags in $\mathrm{Fl}_n(K^n)$. -/
theorem permFlag_injective (n : ℕ) : Function.Injective (permFlag K (n := n)) := fun w₁ w₂ h ↦ by
  by_contra hne
  exact Set.disjoint_left.mp (disjoint_bruhatCell_iff.mpr hne)
    (permFlag_mem_bruhatCell K w₁) (h ▸ permFlag_mem_bruhatCell K w₂)
end PermFlag

/-- Diagonal circle subgroup element $\underline{t} = \mathrm{diag}(t, t^2, \dots, t^n)$. -/
def sTorusGL (n : ℕ) (t : Kˣ) : GL (Fin n) K := TauCeti.diagGL (fun i : Fin n ↦ t ^ (i.val + 1))
theorem sTorusGL_def (n : ℕ) (t : Kˣ) :
    sTorusGL n t = TauCeti.diagGL (fun i : Fin n ↦ t ^ (i.val + 1)) := rfl
@[simp] theorem coe_sTorusGL (n : ℕ) (t : Kˣ) :
    (sTorusGL n t).val = Matrix.diagonal (fun i : Fin n ↦ (t : K) ^ (i.val + 1)) := by
  rw [sTorusGL_def, TauCeti.diagGL_coe]; simp
theorem coe_sTorusGL_apply (n : ℕ) (t : Kˣ) (i j : Fin n) :
    (sTorusGL n t).val i j = if i = j then (t : K) ^ (i.val + 1) else 0 := by
  simp [Matrix.diagonal_apply]
@[simp] theorem sTorusGL_one (n : ℕ) : sTorusGL (K := K) n 1 = 1 := by
  rw [sTorusGL_def, show (fun i : Fin n ↦ (1 : Kˣ) ^ (i.val + 1)) = 1 by ext i; simp, map_one]
@[simp] theorem sTorusGL_mul (n : ℕ) (t₁ t₂ : Kˣ) :
    sTorusGL n (t₁ * t₂) = sTorusGL n t₁ * sTorusGL n t₂ := by
  rw [sTorusGL_def, sTorusGL_def, sTorusGL_def, ← map_mul]; congr 1; ext i; simp [mul_pow]
@[simp] theorem sTorusGL_inv (n : ℕ) (t : Kˣ) : (sTorusGL n t)⁻¹ = sTorusGL n t⁻¹ := by
  rw [inv_eq_iff_mul_eq_one, ← sTorusGL_mul, mul_inv_cancel, sTorusGL_one]
theorem coe_sTorusGL_inv (n : ℕ) (t : Kˣ) :
    (sTorusGL n t)⁻¹.val = Matrix.diagonal (fun i : Fin n ↦ (t : K)⁻¹ ^ (i.val + 1)) := by
  rw [sTorusGL_inv, coe_sTorusGL]; simp
theorem coe_sTorusGL_inv_apply (n : ℕ) (t : Kˣ) (i j : Fin n) :
    (sTorusGL n t)⁻¹.val i j = if i = j then (t : K)⁻¹ ^ (i.val + 1) else 0 := by
  rw [coe_sTorusGL_inv, Matrix.diagonal_apply]

/-- Conjugating `regNilpotent n K` by `sTorusGL n t` scales it by `t`. -/
theorem sTorusGL_inv_mul_regNilpotent_mul_sTorusGL (n : ℕ) (t : Kˣ) :
    (sTorusGL n t)⁻¹.val * regNilpotent n K * (sTorusGL n t).val = (t : K) • regNilpotent n K := by
  ext i j
  rw [coe_sTorusGL_inv, coe_sTorusGL, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.smul_apply, smul_eq_mul, regNilpotent_apply]
  split_ifs with hij
  · rw [← hij, mul_one, mul_one, inv_pow, pow_succ (t : K) (i.val + 1), ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ t.ne_zero), one_mul]
  · simp

/-- The circle action `sTorusGL n t` preserves `regNilpotentHess K h` for any `h`. -/
theorem sTorusGL_smul_mem_regNilpotentHess_iff {n : ℕ} {h : Fin n → Fin n} (t : Kˣ)
    (F : CompleteFlag K n (Fin n → K)) :
    sTorusGL n t • F ∈ regNilpotentHess K h ↔ F ∈ regNilpotentHess K h := by
  have hNS : regNilpotent n K * (sTorusGL n t).val =
      (sTorusGL n t).val * ((t : K) • regNilpotent n K) := by
    rw [← sTorusGL_inv_mul_regNilpotent_mul_sTorusGL n t, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      show (sTorusGL n t).val * (sTorusGL n t)⁻¹.val = 1 from Units.mul_inv _, Matrix.one_mul]
  have hinj : Function.Injective (sTorusGL n t).val.mulVecLin :=
    (GeneralLinearGroup.toLin (sTorusGL n t)).toLinearEquiv.injective
  rw [mem_regNilpotentHess_iff, mem_regNilpotentHess_iff, mem_hessenbergVariety_iff,
    mem_hessenbergVariety_iff]
  refine forall_congr' fun i ↦ ?_
  rw [smul_subspace, smul_subspace, ← Submodule.map_comp, ← Matrix.mulVecLin_mul, hNS,
    Matrix.mulVecLin_mul, Submodule.map_comp, Submodule.map_le_map_iff_of_injective hinj]
  have hmap : (F.subspace i.succ).map ((t : K) • regNilpotent n K).mulVecLin =
      (F.subspace i.succ).map (regNilpotent n K).mulVecLin := by
    ext x; simp only [Submodule.mem_map, Matrix.mulVecLin_apply, Matrix.smul_mulVec]
    exact ⟨fun ⟨v, hv, h⟩ ↦ ⟨(t : K) • v, (F.subspace i.succ).smul_mem _ hv,
        by rwa [Matrix.mulVec_smul]⟩,
      fun ⟨v, hv, h⟩ ↦ ⟨(t : K)⁻¹ • v, (F.subspace i.succ).smul_mem _ hv,
        by rw [Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ t.ne_zero, one_smul, h]⟩⟩
  rw [hmap]

/-- Every permutation flag `permFlag K w` is fixed by `sTorusGL`. -/
@[simp] theorem sTorusGL_smul_permFlag {n : ℕ} (t : Kˣ) (w : Equiv.Perm (Fin n)) :
    sTorusGL n t • permFlag K w = permFlag K w := by
  rw [permFlag_def, ← mul_smul, sTorusGL_def, TauCeti.diagGL_mul_permutationGL, mul_smul,
    (smul_stdCompleteFlag_eq_iff _).mpr (by
      rw [TauCeti.diagGL_coe]; exact fun _ _ h ↦ Matrix.diagonal_apply_ne _ (ne_of_gt h))]

variable (K) in
/-- The **$\mathsf{S}$-fixed point locus** $\mathrm{Hess}(\mathsf{N}, h)^{\mathsf{S}}$. -/
def sFixedPoints {n : ℕ} (h : Fin n → Fin n) : Set (CompleteFlag K n (Fin n → K)) :=
  {F ∈ regNilpotentHess K h | ∀ t : Kˣ, sTorusGL n t • F = F}
variable (K) in
theorem sFixedPoints_def {n : ℕ} (h : Fin n → Fin n) :
    sFixedPoints K h = {F ∈ regNilpotentHess K h | ∀ t : Kˣ, sTorusGL n t • F = F} := rfl
@[simp, grind =] theorem mem_sFixedPoints_iff {n : ℕ} {h : Fin n → Fin n}
    {F : CompleteFlag K n (Fin n → K)} :
    F ∈ sFixedPoints K h ↔ F ∈ regNilpotentHess K h ∧ ∀ t : Kˣ, sTorusGL n t • F = F := Iff.rfl

/-- Hessenberg permutation predicate: $w^{-1}(w(j) - 1) \le h(j)$ whenever $w(j) > 0$. -/
def IsHessPerm {n : ℕ} (h : Fin n → Fin n) (w : Equiv.Perm (Fin n)) : Prop :=
  ∀ j : Fin n, (h0 : 0 < (w j).val) → w.symm ⟨(w j).val - 1, by omega⟩ ≤ h j
theorem isHessPerm_def {n : ℕ} (h : Fin n → Fin n) (w : Equiv.Perm (Fin n)) : IsHessPerm h w =
    (∀ j : Fin n, (h0 : 0 < (w j).val) → w.symm ⟨(w j).val - 1, by omega⟩ ≤ h j) := rfl
@[grind =] theorem isHessPerm_iff {n : ℕ} {h : Fin n → Fin n} {w : Equiv.Perm (Fin n)} :
    IsHessPerm h w ↔
      ∀ j : Fin n, (h0 : 0 < (w j).val) → w.symm ⟨(w j).val - 1, by omega⟩ ≤ h j := Iff.rfl
/-- Decidability of `IsHessPerm` on `Fin n`. -/
instance instDecidableIsHessPerm {n : ℕ} (h : Fin n → Fin n) (w : Equiv.Perm (Fin n)) :
    Decidable (IsHessPerm h w) := decidable_of_iff _ isHessPerm_iff.symm

private lemma coe_permutationGL_inv_mul_matrix_mul_permutationGL_apply {R : Type*} [Semiring R]
    {n : ℕ} (w : Equiv.Perm (Fin n)) (A : Matrix (Fin n) (Fin n) R) (k j : Fin n) :
    ((TauCeti.permutationGL (k := R) w)⁻¹.val * A * (TauCeti.permutationGL (k := R) w).val) k j =
      A (w k) (w j) := by
  rw [← map_inv, TauCeti.permutationGL_coe, TauCeti.permutationGL_coe, inv_inv,
    Equiv.Perm.permMatrix, Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul,
    PEquiv.mul_toMatrix_toPEquiv]; simp [Equiv.Perm.inv_def]

/-- For monotone `h`, `permFlag K w ∈ regNilpotentHess K h` iff `IsHessPerm h w`. -/
theorem permFlag_mem_regNilpotentHess_iff {n : ℕ} {h : Fin n → Fin n} (hh : Monotone h)
    (w : Equiv.Perm (Fin n)) : permFlag K w ∈ regNilpotentHess K h ↔ IsHessPerm h w := by
  rw [permFlag_def, smul_stdCompleteFlag_mem_regNilpotentHess_iff hh, Matrix.isHessenbergMatrix_def,
    isHessPerm_iff]
  simp only [coe_permutationGL_inv_mul_matrix_mul_permutationGL_apply, regNilpotent_apply,
    ite_eq_right_iff, one_ne_zero, imp_false]
  refine ⟨fun hM j h0 ↦ by_contra fun hlt ↦ ?_, fun hw j k hjk heq ↦ ?_⟩
  · have hneq := hM j (w.symm ⟨(w j).val - 1, by omega⟩) (not_le.mp hlt)
    simp only [Equiv.apply_symm_apply] at hneq; omega
  · have hk : k = w.symm ⟨(w j).val - 1, by omega⟩ :=
      w.injective (by ext; simp only [Equiv.apply_symm_apply]; omega)
    exact not_le_of_gt hjk (hk ▸ hw j (by omega))

/-- For monotone `h`, `permFlag K w ∈ sFixedPoints K h` iff `IsHessPerm h w`. -/
theorem permFlag_mem_sFixedPoints_iff {n : ℕ} {h : Fin n → Fin n} (hh : Monotone h)
    (w : Equiv.Perm (Fin n)) : permFlag K w ∈ sFixedPoints K h ↔ IsHessPerm h w := by
  simp [permFlag_mem_regNilpotentHess_iff hh w]
/-- The identity permutation satisfies `IsHessPerm h 1` for every Hessenberg function `h`. -/
theorem isHessPerm_one {n : ℕ} {h : Fin n → Fin n} (hh : Matrix.IsHessenbergFunction h) :
    IsHessPerm h 1 := fun j h0 ↦
  (Fin.le_def.mpr (by dsimp; omega) : (⟨j.val - 1, by omega⟩ : Fin n) ≤ j).trans (hh.le_apply j)
/-- `Fin.revPerm` satisfies `IsHessPerm h Fin.revPerm` for every indecomposable `h`. -/
theorem isHessPerm_revPerm {n : ℕ} {h : Fin n → Fin n} (hh : IsIndecomposableHessenberg h) :
    IsHessPerm h Fin.revPerm := fun j h0 ↦ by
  have := j.isLt; have : (Fin.revPerm j).val = n - 1 - j.val := by simp [Fin.val_rev]; omega
  have := hh.succ_le_apply_val (i := j) (by omega)
  refine Fin.le_def.mpr ?_; simp only [Fin.revPerm_symm, Fin.revPerm_apply, Fin.val_rev]; omega
end TorusAndFixedPoints

/-! ### 4. Opposite-Borel patch polynomials and patch ideals -/

section PatchIdeals

private lemma map_conj_regNilpotent_apply {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    {n : ℕ} (g : GL (Fin n) A) (k l : Fin n) :
    f ((g⁻¹.val * regNilpotent n A * g.val) k l) =
      (((GeneralLinearGroup.map f g)⁻¹.val * regNilpotent n B *
        (GeneralLinearGroup.map f g).val) k l) := by
  have hcoe : ∀ h : GL (Fin n) A, (GeneralLinearGroup.map f h).val = h.val.map f := fun h ↦ by
    ext i j; exact GeneralLinearGroup.map_apply f i j h
  have hmat : (g⁻¹.val * regNilpotent n A * g.val).map f =
      (GeneralLinearGroup.map f g)⁻¹.val * regNilpotent n B * (GeneralLinearGroup.map f g).val := by
    rw [Matrix.map_mul, Matrix.map_mul, regNilpotent_map, ← hcoe, ← hcoe, map_inv]
  simpa only [Matrix.map_apply] using congrArg (fun M : Matrix (Fin n) (Fin n) B ↦ M k l) hmat

variable {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}

section PatchExplicitR
variable (R)
/-- Generic opposite-Borel patch matrix $M_w(\mathbf{x}_w) \in \mathrm{GL}_n(R[\mathbf{x}_w])$. -/
noncomputable def patchGenGL (w : Equiv.Perm (Fin n)) :
    GL (Fin n) (MvPolynomial (PatchIdx w) R) := patchGL w MvPolynomial.X
theorem patchGenGL_def (w : Equiv.Perm (Fin n)) :
    patchGenGL R w = patchGL w MvPolynomial.X := rfl
@[simp] theorem coe_patchGenGL_apply_eq (w : Equiv.Perm (Fin n)) (j : Fin n) :
    (patchGenGL R w).val (w j) j = 1 := coe_patchGL_apply_eq w MvPolynomial.X j
@[simp] theorem coe_patchGenGL_apply_of_gt (w : Equiv.Perm (Fin n)) {i j : Fin n}
    (hj : w.symm i < j) : (patchGenGL R w).val i j = 0 :=
  coe_patchGL_apply_of_gt w MvPolynomial.X hj
@[simp] theorem coe_patchGenGL_apply_of_lt (w : Equiv.Perm (Fin n)) {i j : Fin n}
    (hj : j < w.symm i) : (patchGenGL R w).val i j = MvPolynomial.X ⟨(i, j), hj⟩ :=
  coe_patchGL_apply_of_lt w MvPolynomial.X hj

/-- Opposite-Borel patch polynomial
$f^w_{k,\ell} \coloneqq [M_w(\mathbf{x}_w)^{-1} \mathsf{N} M_w(\mathbf{x}_w)]_{k,\ell}$. -/
noncomputable def patchPoly (w : Equiv.Perm (Fin n)) (k l : Fin n) :
    MvPolynomial (PatchIdx w) R :=
  ((patchGenGL R w)⁻¹.val * regNilpotent n (MvPolynomial (PatchIdx w) R) *
    (patchGenGL R w).val) k l
theorem patchPoly_def (w : Equiv.Perm (Fin n)) (k l : Fin n) :
    patchPoly R w k l = ((patchGenGL R w)⁻¹.val * regNilpotent n (MvPolynomial (PatchIdx w) R) *
      (patchGenGL R w).val) k l := rfl

/-- The **Hessenberg patch ideal**
$I_{w, h} \coloneqq \langle f^w_{k,\ell} \mid h(\ell) < k \rangle \subseteq R[\mathbf{x}_w]$. -/
noncomputable def hessPatchIdeal (w : Equiv.Perm (Fin n)) (h : Fin n → Fin n) :
    Ideal (MvPolynomial (PatchIdx w) R) :=
  Ideal.span {p | ∃ k l : Fin n, h l < k ∧ p = patchPoly R w k l}
theorem hessPatchIdeal_def (w : Equiv.Perm (Fin n)) (h : Fin n → Fin n) :
    hessPatchIdeal R w h = Ideal.span {p | ∃ k l : Fin n, h l < k ∧ p = patchPoly R w k l} := rfl
/-- Every generator `patchPoly R w k l` with `h l < k` belongs to `hessPatchIdeal R w h`. -/
theorem patchPoly_mem_hessPatchIdeal (w : Equiv.Perm (Fin n)) {h : Fin n → Fin n} {k l : Fin n}
    (hkl : h l < k) : patchPoly R w k l ∈ hessPatchIdeal R w h :=
  Ideal.subset_span ⟨k, l, hkl, rfl⟩
end PatchExplicitR

@[simp] theorem map_patchGenGL_eval (w : Equiv.Perm (Fin n)) (x : PatchIdx w → R) :
    GeneralLinearGroup.map (MvPolynomial.eval x) (patchGenGL R w) = patchGL w x := by
  rw [patchGenGL_def, map_patchGL]; congr 1; ext p; simp
@[simp] theorem map_patchGenGL_aeval [Algebra R S] (w : Equiv.Perm (Fin n)) (x : PatchIdx w → S) :
    GeneralLinearGroup.map ((MvPolynomial.aeval (R := R) x) : MvPolynomial (PatchIdx w) R →+* S)
      (patchGenGL R w) = patchGL w x := by
  rw [patchGenGL_def, map_patchGL]; congr 1; ext p; simp
@[simp] theorem map_patchGenGL_map (f : R →+* S) (w : Equiv.Perm (Fin n)) :
    GeneralLinearGroup.map (MvPolynomial.map f) (patchGenGL R w) = patchGenGL S w := by
  rw [patchGenGL_def, map_patchGL, patchGenGL_def]; congr 1; ext p; simp
@[simp] theorem eval_patchPoly (w : Equiv.Perm (Fin n)) (x : PatchIdx w → R) (k l : Fin n) :
    MvPolynomial.eval x (patchPoly R w k l) =
      ((patchGL w x)⁻¹.val * regNilpotent n R * (patchGL w x).val) k l := by
  rw [patchPoly_def, map_conj_regNilpotent_apply, map_patchGenGL_eval]
@[simp] theorem aeval_patchPoly [Algebra R S] (w : Equiv.Perm (Fin n)) (x : PatchIdx w → S)
    (k l : Fin n) : MvPolynomial.aeval x (patchPoly R w k l) =
      ((patchGL w x)⁻¹.val * regNilpotent n S * (patchGL w x).val) k l := by
  rw [patchPoly_def]
  change ((MvPolynomial.aeval (R := R) x) : MvPolynomial (PatchIdx w) R →+* S) _ = _
  rw [map_conj_regNilpotent_apply, map_patchGenGL_aeval]
@[simp] theorem map_patchPoly (f : R →+* S) (w : Equiv.Perm (Fin n)) (k l : Fin n) :
    MvPolynomial.map f (patchPoly R w k l) = patchPoly S w k l := by
  rw [patchPoly_def, map_conj_regNilpotent_apply, map_patchGenGL_map, patchPoly_def]

/-- For monotone `h`, `zeroLocus K (hessPatchIdeal K w h)` is the preimage of
`regNilpotentHess K h` in $\mathcal{N}_w(K)$. -/
theorem mem_zeroLocus_hessPatchIdeal_iff {K : Type*} [Field K] (w : Equiv.Perm (Fin n))
    {h : Fin n → Fin n} (hh : Monotone h) (x : PatchIdx w → K) :
    x ∈ MvPolynomial.zeroLocus K (hessPatchIdeal K w h) ↔
      patchGL w x • stdCompleteFlag K n ∈ regNilpotentHess K h := by
  rw [hessPatchIdeal_def, MvPolynomial.zeroLocus_span,
    smul_stdCompleteFlag_mem_regNilpotentHess_iff hh, Matrix.isHessenbergMatrix_def]
  exact ⟨fun hx l k hlk ↦ by simpa [aeval_patchPoly] using hx _ ⟨k, l, hlk, rfl⟩,
    fun hM p ⟨k, l, hlk, hp⟩ ↦ by rw [hp, aeval_patchPoly]; exact hM l k hlk⟩
end PatchIdeals

/-! ### 5. Schubert cell coordinates, matrix `Ω_w`, and cell ideals `J_{w, h}` -/

section CellIdeals
variable {n : ℕ}

/-- **Schubert cell coordinate index set**
$\mathbf{z}_w \coloneqq \{(i, j) : i < w(j) \text{ and } j < w^{-1}(i)\}$. -/
abbrev CellIdx (w : Equiv.Perm (Fin n)) : Type :=
  {p : Fin n × Fin n // p.1 < w p.2 ∧ p.2 < w.symm p.1}

/-- Bijection `CellIdx w ≃ Finset.univ.inversions ⇑w.symm` sending $(i, j)$ to $(i, w(j))$. -/
def cellIdxEquivInversions (w : Equiv.Perm (Fin n)) :
    CellIdx w ≃ Finset.univ.inversions ⇑w.symm where
  toFun p := ⟨(p.1.1, w p.1.2),
    Finset.mem_inversions.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, p.2.1, by simpa using p.2.2⟩⟩
  invFun q := ⟨(q.1.1, w.symm q.1.2), by
    have hq := (Finset.mem_inversions.mp q.2).2.2; exact ⟨by simpa using hq.1, hq.2⟩⟩
  left_inv p := by ext <;> simp
  right_inv q := by ext <;> simp
@[simp] theorem cellIdxEquivInversions_apply (w : Equiv.Perm (Fin n)) (p : CellIdx w) :
    (cellIdxEquivInversions w p : Fin n × Fin n) = (p.1.1, w p.1.2) := rfl
@[simp] theorem cellIdxEquivInversions_symm_apply (w : Equiv.Perm (Fin n))
    (q : Finset.univ.inversions ⇑w.symm) :
    ((cellIdxEquivInversions w).symm q : Fin n × Fin n) = (q.1.1, w.symm q.1.2) := rfl
/-- The cardinality of `CellIdx w` equals the Coxeter length $\ell(w)$. -/
theorem card_cellIdx (w : Equiv.Perm (Fin n)) :
    Fintype.card (CellIdx w) = (TauCeti.permCoxeterSystem n).length w := by
  rw [Fintype.card_congr (cellIdxEquivInversions w), Fintype.card_coe,
    ← (TauCeti.permCoxeterSystem n).length_inv,
    TauCeti.permCoxeterSystem_length_eq_card_inversion, Finset.inversions_univ, Equiv.Perm.coe_inv]

/-- For the longest permutation $w_0$, `CellIdx w₀` coincides with `PatchIdx w₀`. -/
def cellIdxRevPermEquivPatchIdx (n : ℕ) :
    CellIdx (Fin.revPerm (n := n)) ≃ PatchIdx (Fin.revPerm (n := n)) where
  toFun p := ⟨p.1, p.2.2⟩
  invFun p := ⟨p.1, ⟨Fin.lt_def.mpr (by
    have h := Fin.lt_def.mp p.2
    simp only [Fin.revPerm_symm, Fin.revPerm_apply, Fin.val_rev] at h ⊢; omega), p.2⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
@[simp] theorem cellIdxRevPermEquivPatchIdx_apply (n : ℕ) (p : CellIdx (Fin.revPerm (n := n))) :
    (cellIdxRevPermEquivPatchIdx n p).1 = p.1 := rfl
@[simp] theorem cellIdxRevPermEquivPatchIdx_symm_apply (n : ℕ)
    (p : PatchIdx (Fin.revPerm (n := n))) : ((cellIdxRevPermEquivPatchIdx n).symm p).1 = p.1 := rfl

section CellZero
variable {R S : Type*} [Zero R] [Zero S]
/-- Zero-extension of Schubert cell coordinates `z : CellIdx w → R` to `PatchIdx w → R`. -/
def cellToPatch (w : Equiv.Perm (Fin n)) (z : CellIdx w → R) : PatchIdx w → R :=
  fun p ↦ if h : p.1.1 < w p.1.2 then z ⟨p.1, h, p.2⟩ else 0
theorem cellToPatch_def (w : Equiv.Perm (Fin n)) (z : CellIdx w → R) :
    cellToPatch w z = fun p ↦ if h : p.1.1 < w p.1.2 then z ⟨p.1, h, p.2⟩ else 0 := rfl
@[simp] theorem cellToPatch_of_lt (w : Equiv.Perm (Fin n)) (z : CellIdx w → R) (p : PatchIdx w)
    (hp : p.1.1 < w p.1.2) : cellToPatch w z p = z ⟨p.1, hp, p.2⟩ := by simp [cellToPatch_def, hp]
@[simp] theorem cellToPatch_of_gt (w : Equiv.Perm (Fin n)) (z : CellIdx w → R) (p : PatchIdx w)
    (hp : w p.1.2 < p.1.1) : cellToPatch w z p = 0 := by simp [cellToPatch_def, not_lt.mpr hp.le]
theorem cellToPatch_comp {f : R → S} (hf : f 0 = 0) (w : Equiv.Perm (Fin n)) (z : CellIdx w → R) :
    f ∘ cellToPatch w z = cellToPatch w (f ∘ z) := by
  funext p; simp only [Function.comp_apply, cellToPatch_def]; split_ifs <;> simp [hf]
theorem cellToPatch_injective (w : Equiv.Perm (Fin n)) :
    Function.Injective (cellToPatch (R := R) w) := fun _ _ h ↦ funext fun p ↦ by
  simpa [cellToPatch_of_lt w _ ⟨p.1, p.2.2⟩ p.2.1] using congrFun h ⟨p.1, p.2.2⟩
end CellZero

section CellRing
variable {R S : Type*} [CommRing R] [CommRing S]

/-- The **Schubert cell matrix** $\Omega_w(z) \in \mathrm{GL}_n(R)$. -/
noncomputable def omegaGL (w : Equiv.Perm (Fin n)) (z : CellIdx w → R) : GL (Fin n) R :=
  patchGL w (cellToPatch w z)
theorem omegaGL_def (w : Equiv.Perm (Fin n)) (z : CellIdx w → R) :
    omegaGL w z = patchGL w (cellToPatch w z) := rfl
@[simp] theorem coe_omegaGL_apply_eq (w : Equiv.Perm (Fin n)) (z : CellIdx w → R) (j : Fin n) :
    (omegaGL w z).val (w j) j = 1 := coe_patchGL_apply_eq w (cellToPatch w z) j
@[simp] theorem coe_omegaGL_apply_of_gt_row (w : Equiv.Perm (Fin n)) (z : CellIdx w → R)
    {i j : Fin n} (hi : w j < i) : (omegaGL w z).val i j = 0 := by
  rw [omegaGL_def]; rcases lt_trichotomy j (w.symm i) with hj | rfl | hj
  · rw [coe_patchGL_apply_of_lt w _ hj, cellToPatch_of_gt w z ⟨(i, j), hj⟩ hi]
  · simp at hi
  · exact coe_patchGL_apply_of_gt w _ hj
@[simp] theorem coe_omegaGL_apply_of_gt_col (w : Equiv.Perm (Fin n)) (z : CellIdx w → R)
    {i j : Fin n} (hj : w.symm i < j) : (omegaGL w z).val i j = 0 :=
  coe_patchGL_apply_of_gt w (cellToPatch w z) hj
@[simp] theorem coe_omegaGL_apply_of_lt (w : Equiv.Perm (Fin n)) (z : CellIdx w → R)
    {i j : Fin n} (hi : i < w j) (hj : j < w.symm i) :
    (omegaGL w z).val i j = z ⟨(i, j), hi, hj⟩ := by
  rw [omegaGL_def, coe_patchGL_apply_of_lt w _ hj, cellToPatch_of_lt w z ⟨(i, j), hj⟩ hi]
@[simp] theorem omegaGL_zero (w : Equiv.Perm (Fin n)) :
    omegaGL w (0 : CellIdx w → R) = TauCeti.permutationGL (k := R) w := by
  ext i j; rw [TauCeti.permutationGL_coe, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
  rcases lt_trichotomy j (w.symm i) with hj | rfl | hj
  · rcases lt_or_gt_of_ne (fun h : i = w j ↦ hj.ne' (by simp [h])) with hi | hi
    · simp [coe_omegaGL_apply_of_lt w (0 : CellIdx w → R) hi hj, hj.ne']
    · simp [coe_omegaGL_apply_of_gt_row w (0 : CellIdx w → R) hi, hj.ne']
  · have h1 := coe_omegaGL_apply_eq w (0 : CellIdx w → R) (w.symm i)
    rw [w.apply_symm_apply] at h1; simp [h1]
  · simp [coe_omegaGL_apply_of_gt_col w (0 : CellIdx w → R) hj, hj.ne]
@[simp] theorem map_omegaGL (f : R →+* S) (w : Equiv.Perm (Fin n)) (z : CellIdx w → R) :
    GeneralLinearGroup.map f (omegaGL w z) = omegaGL w (f ∘ z) := by
  rw [omegaGL_def, map_patchGL, cellToPatch_comp (map_zero f), omegaGL_def]
/-- `omegaGL w` is injective over any commutative ring. -/
theorem omegaGL_injective (w : Equiv.Perm (Fin n)) : Function.Injective (omegaGL (R := R) w) :=
  (patchGL_injective w).comp (cellToPatch_injective w)

private lemma omegaGL_eq_unitriangularInversionGroup_mul (w : Equiv.Perm (Fin n))
    (z : CellIdx w → R) : omegaGL w z = ((TauCeti.unitriangularInversionGroupEquivFun R w).symm
      (z ∘ (cellIdxEquivInversions w).symm) : GL (Fin n) R) * TauCeti.permutationGL (k := R) w := by
  ext i j; rw [TauCeti.coe_mul_permutationGL_apply]
  rcases lt_trichotomy i (w j) with hi | rfl | hi
  · rcases lt_trichotomy j (w.symm i) with hj | rfl | hj
    · have hm : (i, w j) ∈ Finset.univ.inversions ⇑w.symm :=
        Finset.mem_inversions.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hi, by simpa using hj⟩
      rw [coe_omegaGL_apply_of_lt w z hi hj,
        TauCeti.unitriangularInversionGroupEquivFun_symm_apply_of_mem_inversions w _ hm]
      exact congrArg z (Subtype.ext (Prod.ext rfl (by simp)))
    · simp at hi
    · rw [coe_omegaGL_apply_of_gt_col w z hj,
        TauCeti.unitriangularInversionGroupEquivFun_symm_apply_of_notMem_inversions w _ hi.ne
          fun h ↦ lt_asymm hj (by simpa using (Finset.mem_inversions.mp h).2.2.2)]
  · rw [coe_omegaGL_apply_eq, TauCeti.unitriangularInversionGroupEquivFun_symm_apply_self]
  · rw [coe_omegaGL_apply_of_gt_row w z hi,
      TauCeti.unitriangularInversionGroupEquivFun_symm_apply_of_notMem_inversions w _ hi.ne'
        fun h ↦ lt_asymm hi (Finset.mem_inversions.mp h).2.2.1]

section CellExplicitR
variable (R)
/-- Generic Schubert cell matrix $\Omega_w(\mathbf{z}_w) \in \mathrm{GL}_n(R[\mathbf{z}_w])$. -/
noncomputable def omegaGenGL (w : Equiv.Perm (Fin n)) : GL (Fin n) (MvPolynomial (CellIdx w) R) :=
  omegaGL w MvPolynomial.X
theorem omegaGenGL_def (w : Equiv.Perm (Fin n)) : omegaGenGL R w = omegaGL w MvPolynomial.X := rfl
@[simp] theorem coe_omegaGenGL_apply_eq (w : Equiv.Perm (Fin n)) (j : Fin n) :
    (omegaGenGL R w).val (w j) j = 1 := coe_omegaGL_apply_eq w MvPolynomial.X j
@[simp] theorem coe_omegaGenGL_apply_of_gt_row (w : Equiv.Perm (Fin n)) {i j : Fin n}
    (hi : w j < i) : (omegaGenGL R w).val i j = 0 := coe_omegaGL_apply_of_gt_row w MvPolynomial.X hi
@[simp] theorem coe_omegaGenGL_apply_of_gt_col (w : Equiv.Perm (Fin n)) {i j : Fin n}
    (hj : w.symm i < j) : (omegaGenGL R w).val i j = 0 :=
  coe_omegaGL_apply_of_gt_col w MvPolynomial.X hj
@[simp] theorem coe_omegaGenGL_apply_of_lt (w : Equiv.Perm (Fin n)) {i j : Fin n}
    (hi : i < w j) (hj : j < w.symm i) :
    (omegaGenGL R w).val i j = MvPolynomial.X ⟨(i, j), hi, hj⟩ :=
  coe_omegaGL_apply_of_lt w MvPolynomial.X hi hj
/-- Schubert cell polynomial
$g^w_{k,\ell} \coloneqq [\Omega_w(\mathbf{z}_w)^{-1} \mathsf{N} \Omega_w(\mathbf{z}_w)]_{k,\ell}$.
-/
noncomputable def cellPoly (w : Equiv.Perm (Fin n)) (k l : Fin n) : MvPolynomial (CellIdx w) R :=
  ((omegaGenGL R w)⁻¹.val * regNilpotent n (MvPolynomial (CellIdx w) R) * (omegaGenGL R w).val) k l
theorem cellPoly_def (w : Equiv.Perm (Fin n)) (k l : Fin n) :
    cellPoly R w k l = ((omegaGenGL R w)⁻¹.val * regNilpotent n (MvPolynomial (CellIdx w) R) *
      (omegaGenGL R w).val) k l := rfl
/-- The **regular nilpotent Hessenberg Schubert cell ideal**
$J_{w, h} \coloneqq \langle g^w_{k,\ell} \mid h(\ell) < k \rangle \subseteq R[\mathbf{z}_w]$. -/
noncomputable def hessCellIdeal (w : Equiv.Perm (Fin n)) (h : Fin n → Fin n) :
    Ideal (MvPolynomial (CellIdx w) R) :=
  Ideal.span {p | ∃ k l : Fin n, h l < k ∧ p = cellPoly R w k l}
theorem hessCellIdeal_def (w : Equiv.Perm (Fin n)) (h : Fin n → Fin n) :
    hessCellIdeal R w h = Ideal.span {p | ∃ k l : Fin n, h l < k ∧ p = cellPoly R w k l} := rfl
/-- Every generator `cellPoly R w k l` with `h l < k` belongs to `hessCellIdeal R w h`. -/
theorem cellPoly_mem_hessCellIdeal (w : Equiv.Perm (Fin n)) {h : Fin n → Fin n} {k l : Fin n}
    (hkl : h l < k) : cellPoly R w k l ∈ hessCellIdeal R w h :=
  Ideal.subset_span ⟨k, l, hkl, rfl⟩
end CellExplicitR

@[simp] theorem map_omegaGenGL_eval (w : Equiv.Perm (Fin n)) (z : CellIdx w → R) :
    GeneralLinearGroup.map (MvPolynomial.eval z) (omegaGenGL R w) = omegaGL w z := by
  rw [omegaGenGL_def, map_omegaGL]; congr 1; ext p; simp
@[simp] theorem map_omegaGenGL_aeval [Algebra R S] (w : Equiv.Perm (Fin n)) (z : CellIdx w → S) :
    GeneralLinearGroup.map ((MvPolynomial.aeval (R := R) z) : MvPolynomial (CellIdx w) R →+* S)
      (omegaGenGL R w) = omegaGL w z := by
  rw [omegaGenGL_def, map_omegaGL]; congr 1; ext p; simp
@[simp] theorem map_omegaGenGL_map (f : R →+* S) (w : Equiv.Perm (Fin n)) :
    GeneralLinearGroup.map (MvPolynomial.map f) (omegaGenGL R w) = omegaGenGL S w := by
  rw [omegaGenGL_def, map_omegaGL, omegaGenGL_def]; congr 1; ext p; simp
@[simp] theorem eval_cellPoly (w : Equiv.Perm (Fin n)) (z : CellIdx w → R) (k l : Fin n) :
    MvPolynomial.eval z (cellPoly R w k l) =
      ((omegaGL w z)⁻¹.val * regNilpotent n R * (omegaGL w z).val) k l := by
  rw [cellPoly_def, map_conj_regNilpotent_apply, map_omegaGenGL_eval]
@[simp] theorem aeval_cellPoly [Algebra R S] (w : Equiv.Perm (Fin n)) (z : CellIdx w → S)
    (k l : Fin n) : MvPolynomial.aeval z (cellPoly R w k l) =
      ((omegaGL w z)⁻¹.val * regNilpotent n S * (omegaGL w z).val) k l := by
  rw [cellPoly_def]
  change ((MvPolynomial.aeval (R := R) z) : MvPolynomial (CellIdx w) R →+* S) _ = _
  rw [map_conj_regNilpotent_apply, map_omegaGenGL_aeval]
@[simp] theorem map_cellPoly (f : R →+* S) (w : Equiv.Perm (Fin n)) (k l : Fin n) :
    MvPolynomial.map f (cellPoly R w k l) = cellPoly S w k l := by
  rw [cellPoly_def, map_conj_regNilpotent_apply, map_omegaGenGL_map, cellPoly_def]
end CellRing

section CellField
variable {K : Type*} [Field K]

/-- Every flag `omegaGL w z • stdCompleteFlag K n` lies in the Bruhat cell $C_w$. -/
theorem omegaGL_smul_stdCompleteFlag_mem_bruhatCell (w : Equiv.Perm (Fin n)) (z : CellIdx w → K) :
    omegaGL w z • stdCompleteFlag K n ∈ bruhatCell K w := by
  rw [omegaGL_def, mem_bruhatCell_patchGL_iff]; exact fun p hp ↦ cellToPatch_of_gt w z p hp
/-- `omegaGL` agrees with `(bruhatCellEquivFun K w).symm` under `cellIdxEquivInversions w`. -/
theorem omegaGL_smul_stdCompleteFlag_eq_bruhatCellEquivFun_symm (w : Equiv.Perm (Fin n))
    (z : CellIdx w → K) : (⟨omegaGL w z • stdCompleteFlag K n,
      omegaGL_smul_stdCompleteFlag_mem_bruhatCell w z⟩ : bruhatCell K w) =
      (bruhatCellEquivFun K w).symm (z ∘ (cellIdxEquivInversions w).symm) := by
  apply Subtype.ext; change omegaGL w z • stdCompleteFlag K n = _
  rw [coe_bruhatCellEquivFun_symm_apply, omegaGL_eq_unitriangularInversionGroup_mul]

variable (K) in
/-- **Schubert cell Zariski homeomorphism** $K^{\mathbf{z}_w} \xrightarrow{\sim} C_w$. -/
noncomputable def cellChartZariskiHomeomorph (w : Equiv.Perm (Fin n)) :
    @Homeomorph (CellIdx w → K) (bruhatCell K w) (affineZariskiTopology K (CellIdx w))
      (@instTopologicalSpaceSubtype _ _ (flagZariskiTopology K n)) := by
  let _ := affineZariskiTopology K (CellIdx w)
  let _ := affineZariskiTopology K (Finset.univ.inversions ⇑w.symm)
  let _ := flagZariskiTopology K n
  exact (affineZariskiHomeomorphOfEquiv K (cellIdxEquivInversions w)).trans
    (bruhatCellZariskiHomeomorph K w).symm

@[simp] theorem coe_cellChartZariskiHomeomorph_apply (w : Equiv.Perm (Fin n)) (z : CellIdx w → K) :
    (cellChartZariskiHomeomorph K w z : CompleteFlag K n (Fin n → K)) =
      omegaGL w z • stdCompleteFlag K n := by
  let _ := affineZariskiTopology K (CellIdx w)
  let _ := affineZariskiTopology K (Finset.univ.inversions ⇑w.symm)
  let _ := flagZariskiTopology K n
  have h1 : affineZariskiHomeomorphOfEquiv K (cellIdxEquivInversions w) z =
      z ∘ (cellIdxEquivInversions w).symm :=
    funext fun q ↦ affineZariskiHomeomorphOfEquiv_apply (cellIdxEquivInversions w) z q
  have h2 : (bruhatCellZariskiHomeomorph K w).symm (z ∘ (cellIdxEquivInversions w).symm) =
      (bruhatCellEquivFun K w).symm (z ∘ (cellIdxEquivInversions w).symm) :=
    (bruhatCellZariskiHomeomorph K w).injective <| by
      rw [Homeomorph.apply_symm_apply, bruhatCellZariskiHomeomorph_apply, Equiv.apply_symm_apply]
  have h3 : cellChartZariskiHomeomorph K w z =
      (bruhatCellEquivFun K w).symm (z ∘ (cellIdxEquivInversions w).symm) := by
    change (bruhatCellZariskiHomeomorph K w).symm
      (affineZariskiHomeomorphOfEquiv K (cellIdxEquivInversions w) z) = _; rw [h1, h2]
  rw [h3, ← omegaGL_smul_stdCompleteFlag_eq_bruhatCellEquivFun_symm]

@[simp] theorem cellChartZariskiHomeomorph_symm_omegaGL_smul (w : Equiv.Perm (Fin n))
    (z : CellIdx w → K) (hz : omegaGL w z • stdCompleteFlag K n ∈ bruhatCell K w) :
    (@Homeomorph.symm _ _ (affineZariskiTopology K (CellIdx w))
      (@instTopologicalSpaceSubtype _ _ (flagZariskiTopology K n))
      (cellChartZariskiHomeomorph K w)) ⟨omegaGL w z • stdCompleteFlag K n, hz⟩ = z := by
  let _ := affineZariskiTopology K (CellIdx w); let _ := flagZariskiTopology K n
  have hsub : (⟨omegaGL w z • stdCompleteFlag K n, hz⟩ : bruhatCell K w) =
      cellChartZariskiHomeomorph K w z :=
    Subtype.ext (coe_cellChartZariskiHomeomorph_apply w z).symm
  rw [hsub]; exact (cellChartZariskiHomeomorph K w).symm_apply_apply z

/-- For monotone `h`, `zeroLocus K (hessCellIdeal K w h)` is the preimage of
`regNilpotentHess K h` in $K^{\mathbf{z}_w}$. -/
theorem mem_zeroLocus_hessCellIdeal_iff (w : Equiv.Perm (Fin n)) {h : Fin n → Fin n}
    (hh : Monotone h) (z : CellIdx w → K) :
    z ∈ MvPolynomial.zeroLocus K (hessCellIdeal K w h) ↔
      omegaGL w z • stdCompleteFlag K n ∈ regNilpotentHess K h := by
  rw [hessCellIdeal_def, MvPolynomial.zeroLocus_span,
    smul_stdCompleteFlag_mem_regNilpotentHess_iff hh, Matrix.isHessenbergMatrix_def]
  exact ⟨fun hz l k hlk ↦ by simpa [aeval_cellPoly] using hz _ ⟨k, l, hlk, rfl⟩,
    fun hM p ⟨k, l, hlk, hp⟩ ↦ by rw [hp, aeval_cellPoly]; exact hM l k hlk⟩
end CellField
end CellIdeals

/-! ### 6. Partitions and generator counts -/

section PartitionsAndCounts
variable {n : ℕ}
/-- The $i$-th part $n - 1 - h(i)$ of the partition $\lambda_h$. -/
def lambdaPart (h : Fin n → Fin n) (i : Fin n) : ℕ := n - 1 - (h i).val
theorem lambdaPart_def (h : Fin n → Fin n) (i : Fin n) :
    lambdaPart h i = n - 1 - (h i).val := rfl
/-- The size $|\lambda_h| = \sum_{i} (n - 1 - h(i))$ of the partition $\lambda_h$. -/
def lambdaSize (h : Fin n → Fin n) : ℕ := ∑ i : Fin n, lambdaPart h i
theorem lambdaSize_def (h : Fin n → Fin n) : lambdaSize h = ∑ i : Fin n, lambdaPart h i := rfl
/-- $|\lambda_h|$ equals the number of pairs $(k, \ell)$ satisfying $h(\ell) < k$. -/
theorem lambdaSize_eq_card (h : Fin n → Fin n) :
    lambdaSize h = Fintype.card {p : Fin n × Fin n // h p.2 < p.1} := by
  let e : {p : Fin n × Fin n // h p.2 < p.1} ≃ Σ l : Fin n, {k : Fin n // h l < k} :=
    ⟨fun p ↦ ⟨p.1.2, ⟨p.1.1, p.2⟩⟩, fun q ↦ ⟨(q.2.1, q.1), q.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Fintype.card_congr e, Fintype.card_sigma, lambdaSize_def]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  let eₗ : {k : Fin n // h l < k} ≃ Fin (lambdaPart h l) :=
    ⟨fun k ↦ ⟨k.1.val - (h l).val - 1, by
        have := k.1.isLt; have := Fin.lt_def.mp k.2; rw [lambdaPart_def]; omega⟩,
      fun m ↦ ⟨⟨(h l).val + 1 + m.val, by
        have hm : m.val < n - 1 - (h l).val := m.isLt; have := (h l).isLt; omega⟩,
        Fin.lt_def.mpr (by dsimp; omega)⟩,
      fun k ↦ Subtype.ext (Fin.ext (by have := Fin.lt_def.mp k.2; dsimp; omega)),
      fun m ↦ Fin.ext (by dsimp; omega)⟩
  rw [Fintype.card_congr eₗ, Fintype.card_fin]
/-- Index set of pairs $(k, \ell)$ with $h(\ell) < k$ and $v_w(\ell) + 1 < v_w(k)$. -/
abbrev NonzeroGenIdx (w : Equiv.Perm (Fin n)) (h : Fin n → Fin n) : Type :=
  {p : Fin n × Fin n // h p.2 < p.1 ∧ (vPerm w p.2).val + 1 < (vPerm w p.1).val}
/-- The height $\Lambda_{w, h}$ (count of nonzero generators) of $J_{w, h}$. -/
def cellIdealHeight (w : Equiv.Perm (Fin n)) (h : Fin n → Fin n) : ℕ :=
  Fintype.card (NonzeroGenIdx w h)
theorem cellIdealHeight_def (w : Equiv.Perm (Fin n)) (h : Fin n → Fin n) :
    cellIdealHeight w h = Fintype.card (NonzeroGenIdx w h) := rfl
end PartitionsAndCounts

/-! ### 7. Dropped variables `D_w` and specialization homomorphism `ψ_w` -/

section SpecializationMap
variable {n : ℕ}
/-- The set $D_w \subseteq \mathcal{P}_{w_0}$ of variables set to $0$ by $\psi_w$. -/
def droppedVars (w : Equiv.Perm (Fin n)) : Set (PatchIdx (Fin.revPerm (n := n))) :=
  {p | w.symm p.1.1 < (vPerm w).symm p.1.2}
theorem droppedVars_def (w : Equiv.Perm (Fin n)) :
    droppedVars w = {p | w.symm p.1.1 < (vPerm w).symm p.1.2} := rfl
@[simp, grind =] theorem mem_droppedVars_iff {w : Equiv.Perm (Fin n)}
    {p : PatchIdx (Fin.revPerm (n := n))} :
    p ∈ droppedVars w ↔ w.symm p.1.1 < (vPerm w).symm p.1.2 := Iff.rfl
/-- Decidability of membership in `droppedVars w`. -/
instance instDecidableMemDroppedVars (w : Equiv.Perm (Fin n))
    (p : PatchIdx (Fin.revPerm (n := n))) : Decidable (p ∈ droppedVars w) :=
  decidable_of_iff _ mem_droppedVars_iff.symm

/-- Reindexing map from $\mathcal{P}_{w_0} \setminus D_w$ to `CellIdx w`:
$(i, j) \mapsto (i, v_w^{-1}(j))$. -/
def psiVar (w : Equiv.Perm (Fin n)) (p : PatchIdx (Fin.revPerm (n := n)))
    (hp : p ∉ droppedVars w) : CellIdx w :=
  have h1 : p.1.1 < w ((vPerm w).symm p.1.2) := by
    have hlt := Fin.lt_def.mp p.2
    simp only [vPerm_symm_apply, Equiv.apply_symm_apply, Fin.revPerm_symm, Fin.revPerm_apply,
      Fin.val_rev] at hlt ⊢
    exact Fin.lt_def.mpr (by rw [Fin.val_rev]; omega)
  have h2 : (vPerm w).symm p.1.2 < w.symm p.1.1 :=
    lt_of_le_of_ne (not_lt.mp hp) fun heq ↦ h1.ne (by simp [heq])
  ⟨(p.1.1, (vPerm w).symm p.1.2), h1, h2⟩
@[simp, grind =] theorem psiVar_val_fst (w : Equiv.Perm (Fin n))
    (p : PatchIdx (Fin.revPerm (n := n))) (hp : p ∉ droppedVars w) :
    (psiVar w p hp).1.1 = p.1.1 := rfl
@[simp, grind =] theorem psiVar_val_snd (w : Equiv.Perm (Fin n))
    (p : PatchIdx (Fin.revPerm (n := n))) (hp : p ∉ droppedVars w) :
    (psiVar w p hp).1.2 = (vPerm w).symm p.1.2 := rfl
theorem psiVar_inj (w : Equiv.Perm (Fin n)) {p₁ p₂ : PatchIdx (Fin.revPerm (n := n))}
    (hp₁ : p₁ ∉ droppedVars w) (hp₂ : p₂ ∉ droppedVars w) :
    psiVar w p₁ hp₁ = psiVar w p₂ hp₂ ↔ p₁ = p₂ :=
  ⟨fun h ↦ Subtype.ext (Prod.ext (congrArg (fun q : CellIdx w ↦ q.1.1) h)
    ((vPerm w).symm.injective (congrArg (fun q : CellIdx w ↦ q.1.2) h))),
   fun h ↦ by subst h; rfl⟩

/-- The **specialization homomorphism** $\psi_w : R[\mathbf{x}_{w_0}] \to R[\mathbf{z}_w]$. -/
noncomputable def psiMap (R : Type*) [CommRing R] (w : Equiv.Perm (Fin n)) :
    MvPolynomial (PatchIdx (Fin.revPerm (n := n))) R →ₐ[R] MvPolynomial (CellIdx w) R :=
  MvPolynomial.aeval fun p ↦ if hp : p ∈ droppedVars w then 0 else MvPolynomial.X (psiVar w p hp)
theorem psiMap_def (R : Type*) [CommRing R] (w : Equiv.Perm (Fin n)) : psiMap R w =
    MvPolynomial.aeval fun p ↦ if hp : p ∈ droppedVars w then 0 else MvPolynomial.X (psiVar w p hp)
  := rfl
@[simp] theorem psiMap_X_of_mem (R : Type*) [CommRing R] (w : Equiv.Perm (Fin n))
    {p : PatchIdx (Fin.revPerm (n := n))} (hp : p ∈ droppedVars w) :
    psiMap R w (MvPolynomial.X p) = 0 := by simp only [psiMap_def, MvPolynomial.aeval_X, hp,
      ↓reduceDIte]
@[simp] theorem psiMap_X_of_notMem (R : Type*) [CommRing R] (w : Equiv.Perm (Fin n))
    {p : PatchIdx (Fin.revPerm (n := n))} (hp : p ∉ droppedVars w) :
    psiMap R w (MvPolynomial.X p) = MvPolynomial.X (psiVar w p hp) := by
  simp only [psiMap_def, MvPolynomial.aeval_X, hp, ↓reduceDIte]
theorem psiMap_C (R : Type*) [CommRing R] (w : Equiv.Perm (Fin n)) (r : R) :
    psiMap R w (MvPolynomial.C r) = MvPolynomial.C r := MvPolynomial.aeval_C _ r
end SpecializationMap

/-! ### 8. Lexicographic monomial orders `<_n` and `<_n^w` -/

section MonomialOrders

private lemma lex_single_lt_single_iff {σ : Type*} [LinearOrder σ] [WellFoundedGT σ] (x y : σ) :
    Finsupp.single x 1 ≺[MonomialOrder.lex] Finsupp.single y 1 ↔ y < x := by
  rw [MonomialOrder.lex_lt_iff, Finsupp.Lex.lt_iff]
  refine ⟨fun ⟨k, hk_eq, hk_lt⟩ ↦ ?_, fun hyx ↦ ⟨y, fun j hj ↦ ?_, ?_⟩⟩
  · have hky : k = y := by by_contra hne; simp [Finsupp.single_eq_of_ne hne] at hk_lt
    subst hky
    rcases lt_or_gt_of_ne (fun h : x = k ↦ lt_irrefl _ (h ▸ hk_lt)) with hxk | hkx
    · have h0 := hk_eq x hxk; simp [Finsupp.single_eq_of_ne hxk.ne] at h0
    · exact hkx
  · simp [Finsupp.single_eq_of_ne hj.ne, Finsupp.single_eq_of_ne (hj.trans hyx).ne]
  · simp [Finsupp.single_eq_of_ne hyx.ne]

variable {n : ℕ}
/-- Lexicographic key `toLex (i, j)` ordering variables on the $w_0$-patch. -/
def w0OrderKey (p : PatchIdx (Fin.revPerm (n := n))) : Fin n ×ₗ Fin n := toLex p.1
theorem w0OrderKey_def (p : PatchIdx (Fin.revPerm (n := n))) : w0OrderKey p = toLex p.1 := rfl
theorem w0OrderKey_injective (n : ℕ) : Function.Injective (w0OrderKey (n := n)) :=
  fun _ _ h ↦ Subtype.ext (toLex.injective h)
/-- **Lexicographic monomial order $<_n$** on $R[\mathbf{x}_{w_0}]$. -/
noncomputable def w0MonomialOrder (n : ℕ) : MonomialOrder (PatchIdx (Fin.revPerm (n := n))) :=
  (MonomialOrder.lex (σ := Fin n ×ₗ Fin n)).comap w0OrderKey (w0OrderKey_injective n)
theorem w0MonomialOrder_def (n : ℕ) : w0MonomialOrder n =
    (MonomialOrder.lex (σ := Fin n ×ₗ Fin n)).comap w0OrderKey (w0OrderKey_injective n) := rfl
theorem w0MonomialOrder_le_iff (a b : PatchIdx (Fin.revPerm (n := n)) →₀ ℕ) :
    a ≼[w0MonomialOrder n] b ↔
      a.mapDomain w0OrderKey ≼[MonomialOrder.lex] b.mapDomain w0OrderKey :=
  MonomialOrder.comap_le_iff _ (w0OrderKey_injective n)
theorem w0MonomialOrder_lt_iff (a b : PatchIdx (Fin.revPerm (n := n)) →₀ ℕ) :
    a ≺[w0MonomialOrder n] b ↔
      a.mapDomain w0OrderKey ≺[MonomialOrder.lex] b.mapDomain w0OrderKey :=
  MonomialOrder.comap_lt_iff _ (w0OrderKey_injective n)
/-- `w0MonomialOrder n` is a lexicographic monomial order. -/
theorem isLexMonomialOrder_w0MonomialOrder (n : ℕ) : (w0MonomialOrder n).IsLexMonomialOrder :=
  (MonomialOrder.isLexMonomialOrder_lex (σ := Fin n ×ₗ Fin n)).comap (w0OrderKey_injective n)
/-- Variable comparison in `<_n`: $x_p <_n x_q$ iff $q_1 < p_1$ or ($q_1 = p_1$ and $q_2 < p_2$). -/
theorem w0MonomialOrder_single_lt_iff (p q : PatchIdx (Fin.revPerm (n := n))) :
    Finsupp.single p 1 ≺[w0MonomialOrder n] Finsupp.single q 1 ↔
      q.1.1 < p.1.1 ∨ (q.1.1 = p.1.1 ∧ q.1.2 < p.1.2) := by
  rw [w0MonomialOrder_lt_iff, Finsupp.mapDomain_single, Finsupp.mapDomain_single,
    lex_single_lt_single_iff, w0OrderKey_def, w0OrderKey_def, Prod.Lex.toLex_lt_toLex]

/-- Lexicographic key `toLex (i, vPerm w j)` ordering variables on $C_w$. -/
def cellOrderKey (w : Equiv.Perm (Fin n)) (p : CellIdx w) : Fin n ×ₗ Fin n :=
  toLex (p.1.1, vPerm w p.1.2)
theorem cellOrderKey_def (w : Equiv.Perm (Fin n)) (p : CellIdx w) :
    cellOrderKey w p = toLex (p.1.1, vPerm w p.1.2) := rfl
theorem cellOrderKey_injective (w : Equiv.Perm (Fin n)) :
    Function.Injective (cellOrderKey w) := fun _ _ h ↦ by
  have hp := Prod.ext_iff.mp (toLex.injective h)
  exact Subtype.ext (Prod.ext hp.1 ((vPerm w).injective hp.2))
/-- **Lexicographic monomial order $<_n^w$** on $R[\mathbf{z}_w]$. -/
noncomputable def cellMonomialOrder (w : Equiv.Perm (Fin n)) : MonomialOrder (CellIdx w) :=
  (MonomialOrder.lex (σ := Fin n ×ₗ Fin n)).comap (cellOrderKey w) (cellOrderKey_injective w)
theorem cellMonomialOrder_def (w : Equiv.Perm (Fin n)) : cellMonomialOrder w =
    (MonomialOrder.lex (σ := Fin n ×ₗ Fin n)).comap (cellOrderKey w) (cellOrderKey_injective w) :=
  rfl
theorem cellMonomialOrder_le_iff (w : Equiv.Perm (Fin n)) (a b : CellIdx w →₀ ℕ) :
    a ≼[cellMonomialOrder w] b ↔
      a.mapDomain (cellOrderKey w) ≼[MonomialOrder.lex] b.mapDomain (cellOrderKey w) :=
  MonomialOrder.comap_le_iff _ (cellOrderKey_injective w)
theorem cellMonomialOrder_lt_iff (w : Equiv.Perm (Fin n)) (a b : CellIdx w →₀ ℕ) :
    a ≺[cellMonomialOrder w] b ↔
      a.mapDomain (cellOrderKey w) ≺[MonomialOrder.lex] b.mapDomain (cellOrderKey w) :=
  MonomialOrder.comap_lt_iff _ (cellOrderKey_injective w)
/-- `cellMonomialOrder w` is a lexicographic monomial order. -/
theorem isLexMonomialOrder_cellMonomialOrder (w : Equiv.Perm (Fin n)) :
    (cellMonomialOrder w).IsLexMonomialOrder :=
  (MonomialOrder.isLexMonomialOrder_lex (σ := Fin n ×ₗ Fin n)).comap (cellOrderKey_injective w)
/-- Variable comparison in `<_n^w`: $z_p <_n^w z_q$ iff $q_1 < p_1$ or
($q_1 = p_1$ and $v_w(q_2) < v_w(p_2)$). -/
theorem cellMonomialOrder_single_lt_iff (w : Equiv.Perm (Fin n)) (p q : CellIdx w) :
    Finsupp.single p 1 ≺[cellMonomialOrder w] Finsupp.single q 1 ↔
      q.1.1 < p.1.1 ∨ (q.1.1 = p.1.1 ∧ vPerm w q.1.2 < vPerm w p.1.2) := by
  rw [cellMonomialOrder_lt_iff, Finsupp.mapDomain_single, Finsupp.mapDomain_single,
    lex_single_lt_single_iff, cellOrderKey_def, cellOrderKey_def, Prod.Lex.toLex_lt_toLex]
@[simp] theorem cellOrderKey_psiVar (w : Equiv.Perm (Fin n)) (p : PatchIdx (Fin.revPerm (n := n)))
    (hp : p ∉ droppedVars w) : cellOrderKey w (psiVar w p hp) = w0OrderKey p := by
  rw [cellOrderKey_def, w0OrderKey_def, psiVar_val_fst, psiVar_val_snd, Equiv.apply_symm_apply]
/-- For $w = w_0$, `cellMonomialOrder Fin.revPerm` coincides with `w0MonomialOrder n`. -/
theorem cellMonomialOrder_revPerm_iff (a b : CellIdx (Fin.revPerm (n := n)) →₀ ℕ) :
    a ≼[cellMonomialOrder (Fin.revPerm (n := n))] b ↔
      a.mapDomain (cellIdxRevPermEquivPatchIdx n) ≼[w0MonomialOrder n]
        b.mapDomain (cellIdxRevPermEquivPatchIdx n) := by
  rw [cellMonomialOrder_le_iff, w0MonomialOrder_le_iff, ← Finsupp.mapDomain_comp,
    ← Finsupp.mapDomain_comp]
  have hcomp : w0OrderKey ∘ cellIdxRevPermEquivPatchIdx n =
      cellOrderKey (Fin.revPerm (n := n)) := by funext p; simp [w0OrderKey_def, cellOrderKey_def]
  rw [hcomp]
end MonomialOrders

/-! ### 9. Positive torus weights -/

section Weights
variable {n : ℕ}
/-- Positive torus weight $\deg(x_{i, j}) = w_0(j) - i$ on the $w_0$-patch coordinate ring. -/
def w0Weight (p : PatchIdx (Fin.revPerm (n := n))) : ℕ := (Fin.revPerm p.1.2).val - p.1.1.val
theorem w0Weight_def (p : PatchIdx (Fin.revPerm (n := n))) :
    w0Weight p = (Fin.revPerm p.1.2).val - p.1.1.val := rfl
/-- Every coordinate weight `w0Weight p` on the $w_0$-patch is strictly positive. -/
theorem w0Weight_pos (p : PatchIdx (Fin.revPerm (n := n))) : 0 < w0Weight p := by
  rw [w0Weight_def]; have hp := Fin.lt_def.mp p.2
  simp only [Fin.revPerm_symm, Fin.revPerm_apply, Fin.val_rev] at hp ⊢; omega
/-- Positive torus weight $\deg(z_{i, j}) = w(j) - i$ on the Schubert cell coordinate ring. -/
def cellWeight (w : Equiv.Perm (Fin n)) (p : CellIdx w) : ℕ := (w p.1.2).val - p.1.1.val
theorem cellWeight_def (w : Equiv.Perm (Fin n)) (p : CellIdx w) :
    cellWeight w p = (w p.1.2).val - p.1.1.val := rfl
/-- Every coordinate weight `cellWeight w p` on $C_w$ is strictly positive. -/
theorem cellWeight_pos (w : Equiv.Perm (Fin n)) (p : CellIdx w) : 0 < cellWeight w p := by
  rw [cellWeight_def]; have := Fin.lt_def.mp p.2.1; omega
/-- Torus and $\psi_w$-pullback weights agree on every surviving variable $p \notin D_w$. -/
@[simp] theorem cellWeight_psiVar (w : Equiv.Perm (Fin n)) (p : PatchIdx (Fin.revPerm (n := n)))
    (hp : p ∉ droppedVars w) : cellWeight w (psiVar w p hp) = w0Weight p := by
  rw [cellWeight_def, w0Weight_def, psiVar_val_fst, psiVar_val_snd, vPerm_symm_apply,
    Equiv.apply_symm_apply, Fin.revPerm_apply]
end Weights

end Papers.arxiv_2305_19335
