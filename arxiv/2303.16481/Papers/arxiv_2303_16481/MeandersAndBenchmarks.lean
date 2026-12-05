module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lavinia Corina Ciungu, "Quantum-Wajsberg
   algebras", arXiv:2303.16481v5, https://arxiv.org/abs/2303.16481. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2303_16481/README.md.
-/

public import Papers.arxiv_2303_16481.Defs

/-!
# Ideals, Filters, First Meanders, and Intended-Domain Benchmarks (`arXiv:2303.16481v5`)

This module formalizes Section 6 (*Concluding remarks*, lines 1270–1283) and the Section 5/6
intended-domain benchmarks of Lavinia Corina Ciungu, *Quantum-Wajsberg algebras*
(`arXiv:2303.16481v5`, `Quantum-Wajsberg_algebras.tex`) strictly inside
`namespace Papers.arxiv_2303_16481` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2303_16481`:

- `qmv_isIdeal_of_isPIdeal`, `qmv_mem_mCap_of_mem_isPIdeal`, `qmv_isPIdeal_of_isIdeal_leftMV`:
  basic structural properties of p-ideals in left-quantum-MV and left-MV algebras.
- `qmv_firstMeander_eq_univ_of_isIdeal`, `qmv_isFilter_firstMeander_of_isIdeal`,
  `qmv_isIdeal_firstMeander_of_isFilter`: the first meander of any ideal in a left-quantum-MV
  algebra is `Set.univ` (hence a filter), and the first meander of any filter is an ideal.
- `qw_isIdeal_of_isPIdeal`, `qw_mem_cap_of_mem_isPIdeal`, `qw_firstMeander_eq_univ_of_isIdeal`,
  `qw_isFilter_firstMeander_of_isIdeal`, `qw_isIdeal_firstMeander_of_isFilter`: corresponding
  p-ideal and first-meander theorems for quantum-Wajsberg algebras.
- `icc_two_int_mCap_mCup_and_mCup_mOdot`, `icc_two_int_isMCapComm`,
  `icc_two_int_not_mOdot_distrib`: non-Boolean three-element Łukasiewicz chain
  $\text{Ł}_3 = \mathrm{Icc}\,(0 : \mathbb{Z})\,2$ satisfying the equational hypotheses of
  Theorem 5.14 (`isMCapComm_iff_mCap_mCup_and_mCup_mOdot`) while failing the Boolean
  self-distributivity law of Theorem 5.15.
- `closedSubmodule_euclideanFin2_firstMeander_and_pIdeal`,
  `closedSubmodule_euclideanFin2_isFilter_and_isPIdeal`,
  `closedSubmodule_euclideanFin2_qw_firstMeander_and_pIdeal`: non-vacuity and properness witnesses
  on the infinite orthomodular lattice `ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2))`, showing
  that `{⊤}` is a proper filter with first meander `{⊥}` and `{⊥}` is a proper p-ideal (hence
  an ideal).

## Source correspondence

Corresponds to `Quantum-Wajsberg_algebras.tex` (`arXiv:2303.16481v5`), Section 5 and
Section 6 (lines 1270–1283):

- Section 6 (lines 1270–1281): `qmv_isIdeal_of_isPIdeal`, `qmv_mem_mCap_of_mem_isPIdeal`,
  `qmv_isPIdeal_of_isIdeal_leftMV`, `qmv_firstMeander_eq_univ_of_isIdeal`,
  `qmv_isFilter_firstMeander_of_isIdeal`, `qmv_isIdeal_firstMeander_of_isFilter`.
- Section 6 (lines 1282–1283): `qw_isIdeal_of_isPIdeal`, `qw_mem_cap_of_mem_isPIdeal`,
  `qw_firstMeander_eq_univ_of_isIdeal`, `qw_isFilter_firstMeander_of_isIdeal`,
  `qw_isIdeal_firstMeander_of_isFilter`.
- Section 5/6 benchmarks: `icc_two_int_mCap_mCup_and_mCup_mOdot`, `icc_two_int_isMCapComm`,
  `icc_two_int_not_mOdot_distrib`, `closedSubmodule_euclideanFin2_firstMeander_and_pIdeal`,
  `closedSubmodule_euclideanFin2_isFilter_and_isPIdeal`,
  `closedSubmodule_euclideanFin2_qw_firstMeander_and_pIdeal`.
-/

public section

namespace Papers.arxiv_2303_16481

/-! ### Section 6: Ideals, p-Ideals, Filters, and First Meanders -/

section MeanderTheory

open LeftMBEAlgebra InvolutiveLeftMBEAlgebra BEAlgebra BoundedBEAlgebra InvolutiveBEAlgebra

private lemma leMM_mOplus_left {X : Type*} [A : LeftQuantumMVAlgebra X] (x y : X) :
    leMM x (mOplus x y) := by
  let Q : QuantumWajsbergAlgebra X := A.toQuantumWajsbergAlgebra
  have h := @QuantumWajsbergAlgebra.leQ_bCompl_imp X Q x y
  rwa [← @oplus_def X Q.toInvolutiveBEAlgebra, toInvolutiveBEAlgebra_leQ_iff,
    toInvolutiveBEAlgebra_oplus] at h

private lemma mCap_mOplus_self {X : Type*} [A : LeftQuantumMVAlgebra X] (x y : X) :
    mCap x (mOplus x y) = x :=
  (leMM_iff.mp (leMM_mOplus_left x y)).symm

private lemma mOdot_leMM_left {X : Type*} [A : LeftQuantumMVAlgebra X] (x y : X) :
    leMM (mOdot x y) x := by
  let Q : QuantumWajsbergAlgebra X := A.toQuantumWajsbergAlgebra
  have h := @QuantumWajsbergAlgebra.bCompl_imp_cap_left X Q x (mCompl y)
  rw [toInvolutiveBEAlgebra_cap, toInvolutiveBEAlgebra_bCompl, toInvolutiveBEAlgebra_imp,
    mCompl_mCompl, mCompl_mCompl] at h
  exact leMM_iff.mpr h.symm

private lemma mOplus_leMM_mOplus_right {X : Type*} [A : LeftQuantumMVAlgebra X]
    {x y : X} (h : leMM x y) (z : X) : leMM (mOplus x z) (mOplus y z) := by
  let Q : QuantumWajsbergAlgebra X := A.toQuantumWajsbergAlgebra
  have hc := @QuantumWajsbergAlgebra.bCompl_leQ_bCompl X Q _ _
    ((toInvolutiveBEAlgebra_leQ_iff A.toInvolutiveLeftMBEAlgebra x y).mpr h)
  have hi := @QuantumWajsbergAlgebra.imp_leQ_imp_of_leQ_left X Q _ _ hc z
  rwa [← @oplus_def X Q.toInvolutiveBEAlgebra, ← @oplus_def X Q.toInvolutiveBEAlgebra,
    toInvolutiveBEAlgebra_leQ_iff, toInvolutiveBEAlgebra_oplus, toInvolutiveBEAlgebra_oplus] at hi

/-- Every p-ideal in a left-quantum-MV algebra is an ideal. -/
theorem qmv_isIdeal_of_isPIdeal {X : Type*} [LeftQuantumMVAlgebra X]
    {I : Set X} (hI : QMV.IsPIdeal I) : QMV.IsIdeal I :=
  (QMV.isPIdeal_iff.mp hI).1

/-- Any element of a p-ideal in a left-quantum-MV algebra absorbs `mCap` on the right. -/
theorem qmv_mem_mCap_of_mem_isPIdeal {X : Type*} [LeftQuantumMVAlgebra X]
    {I : Set X} (hI : QMV.IsPIdeal I) {x : X} (hx : x ∈ I) (y : X) : mCap x y ∈ I :=
  (QMV.isPIdeal_iff.mp hI).2 hx y

/-- In a left-MV algebra (where `mCap` is commutative), every ideal is a p-ideal. -/
theorem qmv_isPIdeal_of_isIdeal_leftMV {X : Type*} [A : LeftMVAlgebra X]
    {I : Set X} (hI : QMV.IsIdeal I) : QMV.IsPIdeal I := by
  refine QMV.isPIdeal_iff.mpr ⟨hI, fun {x} hx y ↦ ?_⟩
  rw [mCap_def, A.mCap_comm x y, mOdot_comm]
  exact (QMV.isIdeal_iff.mp hI).2.1 hx _

/-- The first meander of any ideal in a left-quantum-MV algebra equals `Set.univ`. -/
theorem qmv_firstMeander_eq_univ_of_isIdeal {X : Type*} [LeftQuantumMVAlgebra X]
    {I : Set X} (hI : QMV.IsIdeal I) : QMV.firstMeander I = Set.univ := by
  ext x
  simp only [QMV.mem_firstMeander_iff, Set.mem_univ, iff_true]
  intro y hxy
  have hyx : mOplus y x ∈ I := mOplus_comm x y ▸ hxy
  have hy : y = mOdot (mOplus y x) (mCompl (mOdot (mCompl y) (mOplus y x))) := by
    rw [mOdot_comm, ← mCap_def, mCap_mOplus_self]
  rw [hy]
  exact (QMV.isIdeal_iff.mp hI).2.1 hyx _

/-- The first meander of any ideal in a left-quantum-MV algebra is a filter. -/
theorem qmv_isFilter_firstMeander_of_isIdeal {X : Type*} [LeftQuantumMVAlgebra X]
    {I : Set X} (hI : QMV.IsIdeal I) : QMV.IsFilter (QMV.firstMeander I) := by
  rw [qmv_firstMeander_eq_univ_of_isIdeal hI, QMV.isFilter_iff]
  exact ⟨fun _ _ _ _ ↦ trivial, fun _ _ _ _ ↦ trivial⟩

/-- The first meander of any filter in a left-quantum-MV algebra is an ideal. -/
theorem qmv_isIdeal_firstMeander_of_isFilter {X : Type*} [LeftQuantumMVAlgebra X]
    {F : Set X} (hF : QMV.IsFilter F) : QMV.IsIdeal (QMV.firstMeander F) := by
  rw [QMV.isIdeal_iff]
  refine ⟨⟨0, ?_⟩, fun {x} hx z ↦ ?_, fun {x z} hx hz ↦ ?_⟩
  · rw [QMV.mem_firstMeander_iff]
    intro y hy
    rwa [zero_mOplus] at hy
  · rw [QMV.mem_firstMeander_iff]
    intro y hy
    have hle : leMM (mOplus (mOdot x z) y) (mOplus x y) :=
      mOplus_leMM_mOplus_right (mOdot_leMM_left x z) y
    exact QMV.mem_firstMeander_iff.mp hx y ((QMV.isFilter_iff.mp hF).2 hy hle)
  · rw [QMV.mem_firstMeander_iff]
    intro y hy
    rw [mOplus_assoc] at hy
    exact QMV.mem_firstMeander_iff.mp hz y (QMV.mem_firstMeander_iff.mp hx (mOplus z y) hy)

private lemma qw_isIdeal_iff_qmv {X : Type*} [A : QuantumWajsbergAlgebra X] {I : Set X} :
    QW.IsIdeal I ↔ @QMV.IsIdeal X A.toLeftQuantumMVAlgebra I := by
  rw [QW.isIdeal_iff, @QMV.isIdeal_iff X A.toLeftQuantumMVAlgebra]
  refine and_congr_right' (and_congr (forall₂_congr fun x _ ↦ forall_congr' fun y ↦ ?_)
    (forall₂_congr fun x y ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_))
  · rw [← toInvolutiveLeftMBEAlgebra_mOdot A.toInvolutiveBEAlgebra]
  · rw [← toInvolutiveLeftMBEAlgebra_mOplus A.toInvolutiveBEAlgebra]

private lemma qw_isPIdeal_iff_qmv {X : Type*} [A : QuantumWajsbergAlgebra X] {I : Set X} :
    QW.IsPIdeal I ↔ @QMV.IsPIdeal X A.toLeftQuantumMVAlgebra I := by
  rw [QW.isPIdeal_iff, @QMV.isPIdeal_iff X A.toLeftQuantumMVAlgebra, qw_isIdeal_iff_qmv]
  refine and_congr_right' (forall₂_congr fun x _ ↦ forall_congr' fun y ↦ ?_)
  rw [← toInvolutiveLeftMBEAlgebra_mCap A.toInvolutiveBEAlgebra]

private lemma qw_isFilter_iff_qmv {X : Type*} [A : QuantumWajsbergAlgebra X] {F : Set X} :
    QW.IsFilter F ↔ @QMV.IsFilter X A.toLeftQuantumMVAlgebra F := by
  rw [QW.isFilter_iff, @QMV.isFilter_iff X A.toLeftQuantumMVAlgebra]
  refine and_congr
    (forall₂_congr fun x y ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_)
    (forall₂_congr fun x y ↦ imp_congr_right fun _ ↦ imp_congr_left ?_)
  · rw [← toInvolutiveLeftMBEAlgebra_mOdot A.toInvolutiveBEAlgebra]
  · exact (toInvolutiveLeftMBEAlgebra_leMM_iff A.toInvolutiveBEAlgebra x y).symm

private lemma qw_firstMeander_eq_qmv {X : Type*} [A : QuantumWajsbergAlgebra X] (F : Set X) :
    QW.firstMeander F = @QMV.firstMeander X A.toLeftQuantumMVAlgebra F := by
  ext x
  simp only [QW.mem_firstMeander_iff,
    @QMV.mem_firstMeander_iff X A.toLeftQuantumMVAlgebra]
  refine forall_congr' fun y ↦ ?_
  rw [← toInvolutiveLeftMBEAlgebra_mOplus A.toInvolutiveBEAlgebra]

/-- Every p-ideal in a quantum-Wajsberg algebra is an ideal. -/
theorem qw_isIdeal_of_isPIdeal {X : Type*} [QuantumWajsbergAlgebra X]
    {I : Set X} (hI : QW.IsPIdeal I) : QW.IsIdeal I :=
  (QW.isPIdeal_iff.mp hI).1

/-- Any element of a p-ideal in a quantum-Wajsberg algebra absorbs `cap` on the right. -/
theorem qw_mem_cap_of_mem_isPIdeal {X : Type*} [QuantumWajsbergAlgebra X]
    {I : Set X} (hI : QW.IsPIdeal I) {x : X} (hx : x ∈ I) (y : X) : cap x y ∈ I :=
  (QW.isPIdeal_iff.mp hI).2 hx y

/-- The first meander of any ideal in a quantum-Wajsberg algebra equals `Set.univ`. -/
theorem qw_firstMeander_eq_univ_of_isIdeal {X : Type*} [A : QuantumWajsbergAlgebra X]
    {I : Set X} (hI : QW.IsIdeal I) : QW.firstMeander I = Set.univ := by
  rw [qw_firstMeander_eq_qmv]
  exact @qmv_firstMeander_eq_univ_of_isIdeal X A.toLeftQuantumMVAlgebra I
    (qw_isIdeal_iff_qmv.mp hI)

/-- The first meander of any ideal in a quantum-Wajsberg algebra is a filter. -/
theorem qw_isFilter_firstMeander_of_isIdeal {X : Type*} [A : QuantumWajsbergAlgebra X]
    {I : Set X} (hI : QW.IsIdeal I) : QW.IsFilter (QW.firstMeander I) := by
  rw [qw_firstMeander_eq_qmv, qw_isFilter_iff_qmv]
  exact @qmv_isFilter_firstMeander_of_isIdeal X A.toLeftQuantumMVAlgebra I
    (qw_isIdeal_iff_qmv.mp hI)

/-- The first meander of any filter in a quantum-Wajsberg algebra is an ideal. -/
theorem qw_isIdeal_firstMeander_of_isFilter {X : Type*} [A : QuantumWajsbergAlgebra X]
    {F : Set X} (hF : QW.IsFilter F) : QW.IsIdeal (QW.firstMeander F) := by
  rw [qw_firstMeander_eq_qmv, qw_isIdeal_iff_qmv]
  exact @qmv_isIdeal_firstMeander_of_isFilter X A.toLeftQuantumMVAlgebra F
    (qw_isFilter_iff_qmv.mp hF)

end MeanderTheory

/-! ### Intended-Domain Benchmarks (`Ł₃` and Hilbert Subspaces) -/

section DomainBenchmarks

section LukasiewiczThree

open LeftMBEAlgebra InvolutiveLeftMBEAlgebra
open scoped MVAlgebra

/-- Canonical three-element Łukasiewicz left-MV algebra structure on `Set.Icc (0 : ℤ) 2` (`Ł₃`),
transferred from Mundici's unit-interval `MVAlgebra`. -/
@[instance_reducible] def iccTwoIntLeftMVAlgebra : LeftMVAlgebra (Set.Icc (0 : ℤ) 2) :=
  (LeftMVAlgebra.equivMVAlgebra (Set.Icc (0 : ℤ) 2)).symm inferInstance

/-- On the three-element Łukasiewicz algebra `Set.Icc (0 : ℤ) 2` (`Ł₃`), both equational
hypotheses $x \sqcap_m (x \sqcup_m y) = x$ and $(y^* \sqcup_m x) \odot y = x \odot y$ of
Theorem 5.14 hold. -/
theorem icc_two_int_mCap_mCup_and_mCup_mOdot :
    let _ : LeftMVAlgebra (Set.Icc (0 : ℤ) 2) := iccTwoIntLeftMVAlgebra
    (∀ x y : Set.Icc (0 : ℤ) 2, mCap x (mCup x y) = x) ∧
      (∀ x y : Set.Icc (0 : ℤ) 2, mOdot (mCup (mCompl y) x) y = mOdot x y) := by
  let _ : LeftMVAlgebra (Set.Icc (0 : ℤ) 2) := iccTwoIntLeftMVAlgebra
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩ <;>
  · rcases x with ⟨x, hx0, hx2⟩
    rcases y with ⟨y, hy0, hy2⟩
    simp only [mCap_def, mCup_eq_mOplus_mOdot, LeftMVAlgebra.equivMVAlgebra_symm_mOdot,
      LeftMVAlgebra.equivMVAlgebra_symm_mOplus, LeftMVAlgebra.equivMVAlgebra_symm_mCompl,
      Subtype.ext_iff, coe_mvMul_icc, coe_mvAdd_icc, coe_mvNeg_icc]
    omega

/-- On the three-element Łukasiewicz algebra `Set.Icc (0 : ℤ) 2` (`Ł₃`), `mCap` is commutative. -/
theorem icc_two_int_isMCapComm :
    @IsMCapComm (Set.Icc (0 : ℤ) 2) iccTwoIntLeftMVAlgebra.toInvolutiveLeftMBEAlgebra := by
  let _ : LeftMVAlgebra (Set.Icc (0 : ℤ) 2) := iccTwoIntLeftMVAlgebra
  rw [isMCapComm_iff]
  intro x y
  rw [mCap_def, mCap_def]
  exact iccTwoIntLeftMVAlgebra.mCap_comm x y

/-- On the three-element Łukasiewicz algebra `Set.Icc (0 : ℤ) 2` (`Ł₃`), the Boolean
self-distributivity equation $x \odot (y \odot z) = (x \odot y^*)^* \odot (x \odot z)$ of
Theorem 5.15 fails. -/
theorem icc_two_int_not_mOdot_distrib :
    let _ : LeftMVAlgebra (Set.Icc (0 : ℤ) 2) := iccTwoIntLeftMVAlgebra
    ¬ ∀ x y z : Set.Icc (0 : ℤ) 2,
      mOdot x (mOdot y z) = mOdot (mCompl (mOdot x (mCompl y))) (mOdot x z) := by
  let _ : LeftMVAlgebra (Set.Icc (0 : ℤ) 2) := iccTwoIntLeftMVAlgebra
  intro _ h
  let u : Set.Icc (0 : ℤ) 2 := ⟨1, by decide, by decide⟩
  let topElem : Set.Icc (0 : ℤ) 2 := ⟨2, by decide, by decide⟩
  have heval : mOdot u (mOdot u topElem) = ⟨0, by decide, by decide⟩ := by
    simp only [LeftMVAlgebra.equivMVAlgebra_symm_mOdot, MVAlgebra.mvMul_def, Subtype.ext_iff,
      coe_mvNeg_icc, coe_mvAdd_icc]
    decide
  have hrhs : mOdot (mCompl (mOdot u (mCompl u))) (mOdot u topElem) = u := by
    simp only [LeftMVAlgebra.equivMVAlgebra_symm_mOdot, LeftMVAlgebra.equivMVAlgebra_symm_mCompl,
      MVAlgebra.mvMul_def, MVAlgebra.mvNeg_neg, Subtype.ext_iff, coe_mvNeg_icc, coe_mvAdd_icc]
    decide
  have h01 := h u u topElem
  rw [heval, hrhs] at h01
  exact absurd (congrArg Subtype.val h01) (by decide)

end LukasiewiczThree

section HilbertSubspaceBenchmarks

open InvolutiveLeftMBEAlgebra

/-- On `ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2))` equipped with its orthomodular
left-quantum-MV algebra structure, `{⊤}` is a proper filter whose first meander is `{⊥}`, and
`{⊥}` is a proper p-ideal (and therefore an ideal). -/
theorem closedSubmodule_euclideanFin2_firstMeander_and_pIdeal :
    @QMV.IsFilter _ (ComplOrthomodularLattice.toLeftQuantumMVAlgebra _)
        ({⊤} : Set (ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2)))) ∧
      ({⊤} : Set (ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2)))) ≠ Set.univ ∧
      @QMV.firstMeander _ (ComplOrthomodularLattice.toLeftQuantumMVAlgebra _)
        ({⊤} : Set (ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2)))) = {⊥} ∧
      @QMV.IsPIdeal _ (ComplOrthomodularLattice.toLeftQuantumMVAlgebra _)
        ({⊥} : Set (ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2)))) ∧
      @QMV.IsIdeal _ (ComplOrthomodularLattice.toLeftQuantumMVAlgebra _)
        ({⊥} : Set (ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2)))) ∧
      ({⊥} : Set (ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2)))) ≠ Set.univ := by
  let _ : LeftQuantumMVAlgebra (ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2))) :=
    ComplOrthomodularLattice.toLeftQuantumMVAlgebra _
  have hne : (⊥ : ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2))) ≠ ⊤ := by
    intro hbt
    obtain ⟨X, Y, Z, hnd⟩ := ClosedSubmodule.not_distrib_closedSubmodule_euclideanFin2
    have hall (W : ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2))) : W = ⊥ :=
      le_bot_iff.mp (hbt ▸ le_top)
    simp [hall] at hnd
  have hpideal :
      QMV.IsPIdeal ({⊥} : Set (ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2)))) := by
    rw [QMV.isPIdeal_iff, QMV.isIdeal_iff]
    refine ⟨⟨⟨⊥, rfl⟩, ?_, ?_⟩, ?_⟩
    · rintro x rfl y; simp [ComplOrthomodularLattice.toLeftQuantumMVAlgebra_mOdot]
    · rintro x y rfl rfl; simp [ComplOrthomodularLattice.toLeftQuantumMVAlgebra_mOplus]
    · rintro x rfl y
      rw [Set.mem_singleton_iff, ComplOrthomodularLattice.toLeftQuantumMVAlgebra_mCap,
        bot_sup_eq, Ortholattice.compl_inf_eq_bot]
  refine ⟨?_, fun huniv ↦ hne (Set.eq_univ_iff_forall.mp huniv ⊥), ?_, hpideal,
    qmv_isIdeal_of_isPIdeal hpideal,
    fun huniv ↦ hne.symm (Set.eq_univ_iff_forall.mp huniv ⊤)⟩
  · rw [QMV.isFilter_iff]
    refine ⟨?_, ?_⟩
    · rintro x y rfl rfl; simp [ComplOrthomodularLattice.toLeftQuantumMVAlgebra_mOdot]
    · rintro x y rfl hle
      rw [leMM_iff, ComplOrthomodularLattice.toLeftQuantumMVAlgebra_mCap, top_sup_eq,
        top_inf_eq] at hle
      exact hle.symm
  · ext U
    simp only [QMV.mem_firstMeander_iff,
      ComplOrthomodularLattice.toLeftQuantumMVAlgebra_mOplus, Set.mem_singleton_iff]
    refine ⟨fun h ↦ Ortholattice.compl_eq_top.mp (h Uᶜ (Ortholattice.sup_compl_eq_top U)),
      fun h V hUV ↦ by rwa [h, bot_sup_eq] at hUV⟩

/-- On `ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2))` equipped with its orthomodular
left-quantum-MV algebra structure, `{⊤}` is a filter and `{⊥}` is a p-ideal. -/
theorem closedSubmodule_euclideanFin2_isFilter_and_isPIdeal :
    @QMV.IsFilter _ (ComplOrthomodularLattice.toLeftQuantumMVAlgebra _)
        ({⊤} : Set (ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2)))) ∧
      @QMV.IsPIdeal _ (ComplOrthomodularLattice.toLeftQuantumMVAlgebra _)
        ({⊥} : Set (ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2)))) :=
  let h := closedSubmodule_euclideanFin2_firstMeander_and_pIdeal
  ⟨h.1, h.2.2.2.1⟩

/-- On `ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2))` equipped with its orthomodular
quantum-Wajsberg algebra structure, `{⊤}` is a proper filter whose first meander is `{⊥}`, and
`{⊥}` is a proper p-ideal (and therefore an ideal). -/
theorem closedSubmodule_euclideanFin2_qw_firstMeander_and_pIdeal :
    @QW.IsFilter _ (ComplOrthomodularLattice.toQuantumWajsbergAlgebra _)
        ({⊤} : Set (ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2)))) ∧
      ({⊤} : Set (ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2)))) ≠ Set.univ ∧
      @QW.firstMeander _ (ComplOrthomodularLattice.toQuantumWajsbergAlgebra _)
        ({⊤} : Set (ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2)))) = {⊥} ∧
      @QW.IsPIdeal _ (ComplOrthomodularLattice.toQuantumWajsbergAlgebra _)
        ({⊥} : Set (ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2)))) ∧
      @QW.IsIdeal _ (ComplOrthomodularLattice.toQuantumWajsbergAlgebra _)
        ({⊥} : Set (ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2)))) ∧
      ({⊥} : Set (ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2)))) ≠ Set.univ := by
  let _ : QuantumWajsbergAlgebra (ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2))) :=
    ComplOrthomodularLattice.toQuantumWajsbergAlgebra _
  have h := closedSubmodule_euclideanFin2_firstMeander_and_pIdeal
  have hL :
      (ComplOrthomodularLattice.toQuantumWajsbergAlgebra
        (ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2)))).toLeftQuantumMVAlgebra =
        ComplOrthomodularLattice.toLeftQuantumMVAlgebra _ :=
    (QuantumWajsbergAlgebra.equivLeftQuantumMVAlgebra _).right_inv _
  rw [qw_isFilter_iff_qmv, qw_firstMeander_eq_qmv, qw_isPIdeal_iff_qmv, qw_isIdeal_iff_qmv, hL]
  exact h

end HilbertSubspaceBenchmarks

end DomainBenchmarks

end Papers.arxiv_2303_16481

end
