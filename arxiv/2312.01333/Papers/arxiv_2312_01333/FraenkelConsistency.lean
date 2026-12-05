module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Palagorn Phansamdaeng and Pimpen Vejjajiva,
   "The finite sequences and the partitions whose members are finite of a set",
   arXiv:2312.01333 (v1), https://arxiv.org/abs/2312.01333v1. Original paper copyright (c) 2023
   Palagorn Phansamdaeng and Pimpen Vejjajiva, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/
public import PaperLib.SetTheory.InnerModel.BasicFraenkel
public import Papers.arxiv_2312_01333.ArrangementBell

/-!
# Consistency Result and Independence in the Basic Fraenkel Permutation Model

Consistency and independence results in Zermelo–Fraenkel set theory with atoms (proved under
standard Lean axioms) for Palagorn Phansamdaeng and Pimpen Vejjajiva, *"The finite sequences and
the partitions whose members are finite of a set"* (`arXiv:2312.01333v1`), Section 3:

1. **Internal ZFA sequences, partitions, and relativized cardinals (`SetTheory.ZFASet`)**:
   singleton families `zfaSingletons`, finite sequences `zfaSeqOfLen`, `zfaSeq`, `zfaBddSeq`, and
   `zfaInjSeq`, internal partitions `IsZFASetPartition` and blocks `zfaPartBlock`, relativized
   partition sets `zfaPartIn` and `zfaPartFinIn`, and relativized cardinals `ZFACardLEIn`,
   `ZFACardEqIn`, and `ZFACardLTIn`, with equivariance, `permModel` closure, and pure/finite
   bridges (`ofPure_injSeq`, `ofPure_partSet_eq_zfaPartIn_permModel`,
   `zfaCardLTIn_partIn_injSeq_of_isZFAFinite`).
2. **Section 3 slice restriction, transpositions, and Theorem 3.1 in $\mathcal{V}_{F_0}$**:
   slice restriction `restrict_supportedSlice_injSeq_partFin`, slice inclusion
   `zfaInjSeq_atomsSubset_subset_supportedSlice`, singleton blocks outside $E$ via $(a; b)$
   (`zfaPartBlock_eq_singleton_of_mem_supportedSlice`), unique decomposition
   `eq_union_zfaSingletons_of_mem_supportedSlice` and slice injection
   `exists_isZFAInjection_supportedSlice_partFin_atomsSubset`, Theorem 3.1
   `basicFraenkel_not_zfaCardLEIn_injSeq_partFin`, `seq` corollaries, the denumerable witness
   `basicFraenkel_denumerable_independence_witness` on `ULift.{u} ℕ`, and finite/empty sharpness.

## Main declarations

* `Papers.arxiv_2312_01333.zfaSingletons`, `Papers.arxiv_2312_01333.zfaSeqOfLen`,
  `Papers.arxiv_2312_01333.zfaSeq`, `Papers.arxiv_2312_01333.zfaBddSeq`,
  `Papers.arxiv_2312_01333.zfaInjSeq`, `Papers.arxiv_2312_01333.IsZFASetPartition`,
  `Papers.arxiv_2312_01333.zfaPartBlock`, `Papers.arxiv_2312_01333.zfaPartIn`,
  `Papers.arxiv_2312_01333.zfaPartFinIn`, `Papers.arxiv_2312_01333.ZFACardLEIn`,
  `Papers.arxiv_2312_01333.ZFACardEqIn`, `Papers.arxiv_2312_01333.ZFACardLTIn`.
* `Papers.arxiv_2312_01333.zfaSeq_mem_permModel`,
  `Papers.arxiv_2312_01333.zfaBddSeq_mem_permModel`,
  `Papers.arxiv_2312_01333.zfaInjSeq_mem_permModel`,
  `Papers.arxiv_2312_01333.zfaPartIn_mem_permModel`,
  `Papers.arxiv_2312_01333.zfaPartFinIn_mem_permModel`,
  `Papers.arxiv_2312_01333.zfaPartIn_permModel_eq_zfaPartFinIn_of_isZFAFinite`,
  `Papers.arxiv_2312_01333.zfaCardLTIn_partIn_injSeq_of_isZFAFinite`.
* `Papers.arxiv_2312_01333.restrict_supportedSlice_injSeq_partFin`,
  `Papers.arxiv_2312_01333.zfaInjSeq_atomsSubset_subset_supportedSlice`,
  `Papers.arxiv_2312_01333.zfaPartBlock_eq_singleton_of_mem_supportedSlice`,
  `Papers.arxiv_2312_01333.eq_union_zfaSingletons_of_mem_supportedSlice`,
  `Papers.arxiv_2312_01333.exists_isZFAInjection_supportedSlice_partFin_atomsSubset`.
* `Papers.arxiv_2312_01333.basicFraenkel_not_zfaCardLEIn_injSeq_partFin`,
  `Papers.arxiv_2312_01333.basicFraenkel_not_zfaCardLEIn_seq_partFin`,
  `Papers.arxiv_2312_01333.basicFraenkel_not_zfaCardLTIn_seq_partFin`,
  `Papers.arxiv_2312_01333.basicFraenkel_denumerable_independence_witness`,
  `Papers.arxiv_2312_01333.basicFraenkel_zfaCardLTIn_partFin_injSeq_of_finite`,
  `Papers.arxiv_2312_01333.basicFraenkel_zfaCardEqIn_partFin_injSeq_of_isEmpty`.

## Source correspondence

* `main.tex`, Section 3 overview (lines 232–245) & Notation
  (lines 246–251): `SetTheory.ZFASet.permModel`, `SetTheory.ZFASet.basicFraenkelModel`,
  `SetTheory.ZFASet.supportedSlice`, `Equiv.swap`, `zfaSingletons`, `zfaSeq`, `zfaBddSeq`,
  `zfaInjSeq`, `zfaPartBlock`, `zfaPartIn`, `zfaPartFinIn`, `ZFACardLEIn`, `ZFACardEqIn`,
  `ZFACardLTIn`.
* `main.tex`, Theorem 3.1 (lines 255–270):
  `restrict_supportedSlice_injSeq_partFin` (lines 261–263),
  `zfaInjSeq_atomsSubset_subset_supportedSlice` (line 264),
  `zfaCardLTIn_partIn_injSeq_of_isZFAFinite` (line 265, Corollary 2.2 `\ref{A>B}`),
  `zfaPartBlock_eq_singleton_of_mem_supportedSlice` (line 268),
  `eq_union_zfaSingletons_of_mem_supportedSlice` (line 268),
  `exists_isZFAInjection_supportedSlice_partFin_atomsSubset` (line 268),
  `basicFraenkel_not_zfaCardLEIn_injSeq_partFin` (lines 255–270).
* `main.tex`, independence summary (lines 274–281):
  `basicFraenkel_not_zfaCardLEIn_seq_partFin`, `basicFraenkel_not_zfaCardLTIn_seq_partFin`,
  `basicFraenkel_denumerable_independence_witness` (lines 244, 256, 274–280).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_01333

universe u

open PaperLib.SetTheory PaperLib.SetTheory.ZFASet

/-! ### 1. Internal ZFA Sequence, Partition, and Model Cardinal Constructors -/

section ZFAConstructors

variable {U : Type u}

/-- Agreement between `ZFASet.ofNat n` and `ofPure (zfOfNat n)`. -/
theorem ofNat_eq_ofPure_zfOfNat (n : ℕ) : ofNat (U := U) n = ofPure (zfOfNat.{u} n) := by
  rw [ofNat_def, zfOfNat_eq_toZFSet]

/-- The ZFA set $[X]^1 = \{\{x\} \mid x \in X\}$ of all singleton subsets of `X`. -/
def zfaSingletons (X : ZFASet.{u} U) : ZFASet.{u} U :=
  sep (powerset X) fun s ↦ ∃ x ∈ X, s = {x}

theorem zfaSingletons_def (X : ZFASet.{u} U) :
    zfaSingletons X = sep (powerset X) fun s ↦ ∃ x ∈ X, s = {x} := by rfl
@[simp] theorem isSet_zfaSingletons (X : ZFASet.{u} U) : (zfaSingletons X).IsSet := isSet_sep _ _

@[simp, grind =] theorem mem_zfaSingletons_iff {X s : ZFASet.{u} U} :
    s ∈ zfaSingletons X ↔ ∃ x ∈ X, s = {x} := by
  rw [zfaSingletons_def, mem_sep_iff, mem_powerset_iff, and_iff_right_iff_imp]
  rintro ⟨x, hx, rfl⟩
  exact ⟨isSet_singleton x, fun w hw ↦ mem_singleton_iff.mp hw ▸ hx⟩

@[grind =] theorem singleton_mem_zfaSingletons_iff {X x : ZFASet.{u} U} :
    {x} ∈ zfaSingletons X ↔ x ∈ X := by simp
@[simp] theorem zfaSingletons_empty : zfaSingletons (∅ : ZFASet.{u} U) = ∅ :=
  eq_empty_of_isSet_of_forall_notMem (isSet_zfaSingletons ∅) (by simp)

/-- Equivariance of `zfaSingletons` under atom permutations. -/
@[simp, grind =] theorem smul_zfaSingletons (π : Equiv.Perm U) (X : ZFASet.{u} U) :
    π • zfaSingletons X = zfaSingletons (π • X) :=
  ext_of_isSet ((isSet_zfaSingletons X).smul π) (isSet_zfaSingletons _) fun s ↦ by
    rw [mem_smul_iff, mem_zfaSingletons_iff, mem_zfaSingletons_iff]
    refine ⟨fun ⟨x, hx, hs⟩ ↦ ⟨π • x, smul_mem_smul_iff.mpr hx,
        by rw [← smul_singleton, ← hs, smul_inv_smul]⟩, ?_⟩
    rintro ⟨x, hx, rfl⟩
    exact ⟨π⁻¹ • x, mem_smul_iff.mp hx, by rw [smul_singleton]⟩

/-- `permModel G I` is closed under `zfaSingletons`. -/
theorem zfaSingletons_mem_permModel {G : Subgroup (Equiv.Perm U)} {I : Set (Set U)}
    (hI : IsNormalIdeal G I) {X : ZFASet.{u} U} (hX : X ∈ permModel G I) :
    zfaSingletons X ∈ permModel G I := by
  obtain ⟨E, hE, hXE⟩ := isSymmetric_iff.mp (mem_permModel_iff.mp hX).1
  refine mem_permModel_iff.mpr ⟨isSymmetric_iff.mpr ⟨E, hE, isSupportedBy_iff.mpr fun π hπ ↦ ?_⟩,
    fun s hs ↦ ?_⟩
  · rw [smul_zfaSingletons, hXE.smul_eq hπ]
  · obtain ⟨x, hx, rfl⟩ := mem_zfaSingletons_iff.mp hs
    exact singleton_mem_permModel hI (mem_permModel_of_mem hX hx)

/-- The ZFA set $X^k$ of internal sequences of length `k` in `X`. -/
noncomputable def zfaSeqOfLen (k : ℕ) (X : ZFASet.{u} U) : ZFASet.{u} U :=
  sep (powerset (prod (ofNat k) X)) (IsZFAFunc (ofNat k) X)

theorem zfaSeqOfLen_def (k : ℕ) (X : ZFASet.{u} U) :
    zfaSeqOfLen k X = sep (powerset (prod (ofNat k) X)) (IsZFAFunc (ofNat k) X) := by rfl
@[simp] theorem isSet_zfaSeqOfLen (k : ℕ) (X : ZFASet.{u} U) : (zfaSeqOfLen k X).IsSet :=
  isSet_sep _ _

@[simp, grind =] theorem mem_zfaSeqOfLen_iff {k : ℕ} {X s : ZFASet.{u} U} :
    s ∈ zfaSeqOfLen k X ↔ IsZFAFunc (ofNat k) X s := by
  rw [zfaSeqOfLen_def, mem_sep_iff, mem_powerset_iff, and_iff_right_iff_imp]
  exact fun h ↦ ⟨(isZFAFunc_iff.mp h).1, (isZFAFunc_iff.mp h).2.1⟩

@[simp, grind =] theorem smul_zfaSeqOfLen (π : Equiv.Perm U) (k : ℕ) (X : ZFASet.{u} U) :
    π • zfaSeqOfLen k X = zfaSeqOfLen k (π • X) :=
  ext_of_isSet ((isSet_zfaSeqOfLen k X).smul π) (isSet_zfaSeqOfLen k _) fun s ↦ by
    rw [mem_smul_iff, mem_zfaSeqOfLen_iff, mem_zfaSeqOfLen_iff]
    exact ⟨fun h ↦ by simpa [smul_ofNat] using h.smul π,
      fun h ↦ by simpa [smul_ofNat] using h.smul π⁻¹⟩

/-- The ZFA set $\mathrm{seq}(X) = \bigcup_{k < \omega} X^k$ of all finite sequences in `X`. -/
noncomputable def zfaSeq (X : ZFASet.{u} U) : ZFASet.{u} U :=
  sUnion (ZFASet.range fun k : ULift.{u} ℕ ↦ zfaSeqOfLen k.down X)

theorem zfaSeq_def (X : ZFASet.{u} U) :
    zfaSeq X = sUnion (ZFASet.range fun k : ULift.{u} ℕ ↦ zfaSeqOfLen k.down X) := by rfl
@[simp] theorem isSet_zfaSeq (X : ZFASet.{u} U) : (zfaSeq X).IsSet := isSet_sUnion _

@[simp, grind =] theorem mem_zfaSeq_iff {X s : ZFASet.{u} U} :
    s ∈ zfaSeq X ↔ ∃ k : ℕ, IsZFAFunc (ofNat k) X s := by
  rw [zfaSeq_def, mem_sUnion_iff]
  refine ⟨fun ⟨y, hy, hs⟩ ↦ ?_, fun ⟨k, hk⟩ ↦
    ⟨zfaSeqOfLen k X, mem_range_iff.mpr ⟨ULift.up k, rfl⟩, mem_zfaSeqOfLen_iff.mpr hk⟩⟩
  obtain ⟨k, rfl⟩ := mem_range_iff.mp hy
  exact ⟨k.down, mem_zfaSeqOfLen_iff.mp hs⟩

@[simp, grind =] theorem smul_zfaSeq (π : Equiv.Perm U) (X : ZFASet.{u} U) :
    π • zfaSeq X = zfaSeq (π • X) := by
  rw [zfaSeq_def, zfaSeq_def, smul_sUnion, smul_range]; simp only [smul_zfaSeqOfLen]

/-- The ZFA set $\mathrm{seq}_{\le n}(X)$ of finite sequences in `X` of length at most `n`. -/
noncomputable def zfaBddSeq (n : ℕ) (X : ZFASet.{u} U) : ZFASet.{u} U :=
  sep (zfaSeq X) fun s ↦ ∃ k ≤ n, IsZFAFunc (ofNat k) X s

theorem zfaBddSeq_def (n : ℕ) (X : ZFASet.{u} U) :
    zfaBddSeq n X = sep (zfaSeq X) fun s ↦ ∃ k ≤ n, IsZFAFunc (ofNat k) X s := by rfl
@[simp] theorem isSet_zfaBddSeq (n : ℕ) (X : ZFASet.{u} U) : (zfaBddSeq n X).IsSet :=
  isSet_sep _ _

@[simp, grind =] theorem mem_zfaBddSeq_iff {n : ℕ} {X s : ZFASet.{u} U} :
    s ∈ zfaBddSeq n X ↔ ∃ k ≤ n, IsZFAFunc (ofNat k) X s := by
  rw [zfaBddSeq_def, mem_sep_iff, mem_zfaSeq_iff, and_iff_right_iff_imp]
  exact fun ⟨k, _, hk⟩ ↦ ⟨k, hk⟩

theorem mem_zfaSeq_of_mem_zfaBddSeq {n : ℕ} {X s : ZFASet.{u} U} (hs : s ∈ zfaBddSeq n X) :
    s ∈ zfaSeq X := by rw [zfaBddSeq_def] at hs; exact (mem_sep_iff.mp hs).1

@[simp, grind =] theorem smul_zfaBddSeq (π : Equiv.Perm U) (n : ℕ) (X : ZFASet.{u} U) :
    π • zfaBddSeq n X = zfaBddSeq n (π • X) :=
  ext_of_isSet ((isSet_zfaBddSeq n X).smul π) (isSet_zfaBddSeq n _) fun s ↦ by
    rw [mem_smul_iff, mem_zfaBddSeq_iff, mem_zfaBddSeq_iff]
    exact ⟨fun ⟨k, hkn, hk⟩ ↦ ⟨k, hkn, by simpa [smul_ofNat] using hk.smul π⟩,
      fun ⟨k, hkn, hk⟩ ↦ ⟨k, hkn, by simpa [smul_ofNat] using hk.smul π⁻¹⟩⟩

/-- The ZFA set $\mathrm{seq}^{1\text{-}1}(X)$ of all injective finite sequences in `X`. -/
noncomputable def zfaInjSeq (X : ZFASet.{u} U) : ZFASet.{u} U :=
  sep (zfaSeq X) fun s ↦ ∃ k : ℕ, IsZFAInjection (ofNat k) X s

theorem zfaInjSeq_def (X : ZFASet.{u} U) :
    zfaInjSeq X = sep (zfaSeq X) fun s ↦ ∃ k : ℕ, IsZFAInjection (ofNat k) X s := by rfl
@[simp] theorem isSet_zfaInjSeq (X : ZFASet.{u} U) : (zfaInjSeq X).IsSet := isSet_sep _ _

@[simp, grind =] theorem mem_zfaInjSeq_iff {X s : ZFASet.{u} U} :
    s ∈ zfaInjSeq X ↔ ∃ k : ℕ, IsZFAInjection (ofNat k) X s := by
  rw [zfaInjSeq_def, mem_sep_iff, mem_zfaSeq_iff, and_iff_right_iff_imp]
  exact fun ⟨k, hk⟩ ↦ ⟨k, hk.isZFAFunc⟩

theorem mem_zfaSeq_of_mem_zfaInjSeq {X s : ZFASet.{u} U} (hs : s ∈ zfaInjSeq X) :
    s ∈ zfaSeq X := by rw [zfaInjSeq_def] at hs; exact (mem_sep_iff.mp hs).1

@[simp, grind =] theorem smul_zfaInjSeq (π : Equiv.Perm U) (X : ZFASet.{u} U) :
    π • zfaInjSeq X = zfaInjSeq (π • X) :=
  ext_of_isSet ((isSet_zfaInjSeq X).smul π) (isSet_zfaInjSeq _) fun s ↦ by
    rw [mem_smul_iff, mem_zfaInjSeq_iff, mem_zfaInjSeq_iff]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, by simpa [smul_ofNat] using hk.smul π⟩,
      fun ⟨k, hk⟩ ↦ ⟨k, by simpa [smul_ofNat] using hk.smul π⁻¹⟩⟩

/-- `permModel G I` is closed under `zfaSeqOfLen k`. -/
theorem zfaSeqOfLen_mem_permModel {G : Subgroup (Equiv.Perm U)} {I : Set (Set U)}
    (hI : IsNormalIdeal G I) (k : ℕ) {X : ZFASet.{u} U} (hX : X ∈ permModel G I) :
    zfaSeqOfLen k X ∈ permModel G I := by
  obtain ⟨E, hE, hXE⟩ := isSymmetric_iff.mp (mem_permModel_iff.mp hX).1
  refine mem_permModel_iff.mpr ⟨isSymmetric_iff.mpr ⟨E, hE, isSupportedBy_iff.mpr fun π hπ ↦ ?_⟩,
    fun _ hs ↦ (mem_zfaSeqOfLen_iff.mp hs).mem_permModel_of_nat hI hX⟩
  rw [smul_zfaSeqOfLen, hXE.smul_eq hπ]

/-- `permModel G I` is closed under `zfaSeq`; by `IsZFAFunc.mem_permModel_of_nat`, `zfaSeq X` is
absolute between `permModel G I` and `ZFASet.{u} U`. -/
theorem zfaSeq_mem_permModel {G : Subgroup (Equiv.Perm U)} {I : Set (Set U)}
    (hI : IsNormalIdeal G I) {X : ZFASet.{u} U} (hX : X ∈ permModel G I) :
    zfaSeq X ∈ permModel G I := by
  obtain ⟨E, hE, hXE⟩ := isSymmetric_iff.mp (mem_permModel_iff.mp hX).1
  refine mem_permModel_iff.mpr ⟨isSymmetric_iff.mpr ⟨E, hE, isSupportedBy_iff.mpr fun π hπ ↦ ?_⟩,
    fun _ hs ↦ let ⟨_, hk⟩ := mem_zfaSeq_iff.mp hs; hk.mem_permModel_of_nat hI hX⟩
  rw [smul_zfaSeq, hXE.smul_eq hπ]

/-- `permModel G I` is closed under `zfaBddSeq n`. -/
theorem zfaBddSeq_mem_permModel {G : Subgroup (Equiv.Perm U)} {I : Set (Set U)}
    (hI : IsNormalIdeal G I) (n : ℕ) {X : ZFASet.{u} U} (hX : X ∈ permModel G I) :
    zfaBddSeq n X ∈ permModel G I := by
  obtain ⟨E, hE, hXE⟩ := isSymmetric_iff.mp (mem_permModel_iff.mp hX).1
  refine mem_permModel_iff.mpr ⟨isSymmetric_iff.mpr ⟨E, hE, isSupportedBy_iff.mpr fun π hπ ↦ ?_⟩,
    fun _ hs ↦ mem_permModel_of_mem (zfaSeq_mem_permModel hI hX) (mem_zfaSeq_of_mem_zfaBddSeq hs)⟩
  rw [smul_zfaBddSeq, hXE.smul_eq hπ]

/-- `permModel G I` is closed under `zfaInjSeq`; `zfaInjSeq X` is absolute between
`permModel G I` and `ZFASet.{u} U`. -/
theorem zfaInjSeq_mem_permModel {G : Subgroup (Equiv.Perm U)} {I : Set (Set U)}
    (hI : IsNormalIdeal G I) {X : ZFASet.{u} U} (hX : X ∈ permModel G I) :
    zfaInjSeq X ∈ permModel G I := by
  obtain ⟨E, hE, hXE⟩ := isSymmetric_iff.mp (mem_permModel_iff.mp hX).1
  refine mem_permModel_iff.mpr ⟨isSymmetric_iff.mpr ⟨E, hE, isSupportedBy_iff.mpr fun π hπ ↦ ?_⟩,
    fun _ hs ↦ mem_permModel_of_mem (zfaSeq_mem_permModel hI hX) (mem_zfaSeq_of_mem_zfaInjSeq hs)⟩
  rw [smul_zfaInjSeq, hXE.smul_eq hπ]

/-- Absoluteness of internal finite sequences in `permModel G I` for `X ∈ permModel G I`. -/
theorem mem_zfaSeq_permModel_iff {G : Subgroup (Equiv.Perm U)} {I : Set (Set U)}
    (hI : IsNormalIdeal G I) {X s : ZFASet.{u} U} (hX : X ∈ permModel G I) :
    (s ∈ permModel G I ∧ ∃ k : ℕ, IsZFAFunc (ofNat k) X s) ↔ s ∈ zfaSeq X :=
  ⟨fun ⟨_, h⟩ ↦ mem_zfaSeq_iff.mpr h,
    fun hs ↦ ⟨mem_permModel_of_mem (zfaSeq_mem_permModel hI hX) hs, mem_zfaSeq_iff.mp hs⟩⟩

/-- Absoluteness of internal injective finite sequences in `permModel G I` for
`X ∈ permModel G I`. -/
theorem mem_zfaInjSeq_permModel_iff {G : Subgroup (Equiv.Perm U)} {I : Set (Set U)}
    (hI : IsNormalIdeal G I) {X s : ZFASet.{u} U} (hX : X ∈ permModel G I) :
    (s ∈ permModel G I ∧ ∃ k : ℕ, IsZFAInjection (ofNat k) X s) ↔ s ∈ zfaInjSeq X :=
  ⟨fun ⟨_, h⟩ ↦ mem_zfaInjSeq_iff.mpr h,
    fun hs ↦ ⟨mem_permModel_of_mem (zfaInjSeq_mem_permModel hI hX) hs, mem_zfaInjSeq_iff.mp hs⟩⟩

/-- Internal ZFA set partition of `X`: `Φ` is a set of nonempty pairwise-disjoint ZFA subsets of
`X` whose union equals `X`. -/
def IsZFASetPartition (X Φ : ZFASet.{u} U) : Prop :=
  Φ.IsSet ∧ (∀ P ∈ Φ, P.IsSet ∧ P ≠ ∅ ∧ ∀ z ∈ P, z ∈ X) ∧ sUnion Φ = X ∧
    ∀ P₁ ∈ Φ, ∀ P₂ ∈ Φ, ∀ z, z ∈ P₁ → z ∈ P₂ → P₁ = P₂

theorem isZFASetPartition_def (X Φ : ZFASet.{u} U) :
    IsZFASetPartition X Φ =
      (Φ.IsSet ∧ (∀ P ∈ Φ, P.IsSet ∧ P ≠ ∅ ∧ ∀ z ∈ P, z ∈ X) ∧ sUnion Φ = X ∧
        ∀ P₁ ∈ Φ, ∀ P₂ ∈ Φ, ∀ z, z ∈ P₁ → z ∈ P₂ → P₁ = P₂) := by rfl

@[grind =] theorem isZFASetPartition_iff {X Φ : ZFASet.{u} U} :
    IsZFASetPartition X Φ ↔
      Φ.IsSet ∧ (∀ P ∈ Φ, P.IsSet ∧ P ≠ ∅ ∧ ∀ z ∈ P, z ∈ X) ∧ sUnion Φ = X ∧
        ∀ P₁ ∈ Φ, ∀ P₂ ∈ Φ, ∀ z, z ∈ P₁ → z ∈ P₂ → P₁ = P₂ := by rfl

theorem IsZFASetPartition.isSet {X Φ : ZFASet.{u} U} (h : IsZFASetPartition X Φ) : Φ.IsSet := h.1
theorem IsZFASetPartition.block_isSet {X Φ P : ZFASet.{u} U} (h : IsZFASetPartition X Φ)
    (hP : P ∈ Φ) : P.IsSet := (h.2.1 P hP).1
theorem IsZFASetPartition.ne_empty {X Φ P : ZFASet.{u} U} (h : IsZFASetPartition X Φ)
    (hP : P ∈ Φ) : P ≠ ∅ := (h.2.1 P hP).2.1
theorem IsZFASetPartition.subset {X Φ P : ZFASet.{u} U} (h : IsZFASetPartition X Φ)
    (hP : P ∈ Φ) : ∀ z ∈ P, z ∈ X := (h.2.1 P hP).2.2
theorem IsZFASetPartition.sUnion_eq {X Φ : ZFASet.{u} U} (h : IsZFASetPartition X Φ) :
    sUnion Φ = X := h.2.2.1
theorem IsZFASetPartition.eq_of_mem {X Φ P₁ P₂ z : ZFASet.{u} U} (h : IsZFASetPartition X Φ)
    (h₁ : P₁ ∈ Φ) (h₂ : P₂ ∈ Φ) (hz₁ : z ∈ P₁) (hz₂ : z ∈ P₂) : P₁ = P₂ :=
  h.2.2.2 P₁ h₁ P₂ h₂ z hz₁ hz₂
theorem IsZFASetPartition.exists_mem {X Φ a : ZFASet.{u} U} (h : IsZFASetPartition X Φ)
    (ha : a ∈ X) : ∃ P ∈ Φ, a ∈ P := mem_sUnion_iff.mp (h.sUnion_eq.symm ▸ ha)

private theorem isZFASetPartition_smul_aux {X Φ : ZFASet.{u} U} (h : IsZFASetPartition X Φ)
    (π : Equiv.Perm U) : IsZFASetPartition (π • X) (π • Φ) := by
  refine ⟨h.isSet.smul π, fun P hP ↦ ?_, by rw [← smul_sUnion, h.sUnion_eq],
    fun P₁ h₁ P₂ h₂ z hz₁ hz₂ ↦ smul_injective π⁻¹ (h.eq_of_mem (mem_smul_iff.mp h₁)
      (mem_smul_iff.mp h₂) (smul_mem_smul_iff.mpr hz₁) (smul_mem_smul_iff.mpr hz₂))⟩
  have hP' : π⁻¹ • P ∈ Φ := mem_smul_iff.mp hP
  exact ⟨by simpa using (h.block_isSet hP').smul π,
    fun h0 ↦ h.ne_empty hP' (by simpa using congrArg (π⁻¹ • ·) h0),
    fun z hz ↦ mem_smul_iff.mpr (h.subset hP' (π⁻¹ • z) (smul_mem_smul_iff.mpr hz))⟩

/-- Equivariance of `IsZFASetPartition` under atom permutations. -/
@[simp, grind =] theorem isZFASetPartition_smul_iff {π : Equiv.Perm U} {X Φ : ZFASet.{u} U} :
    IsZFASetPartition (π • X) (π • Φ) ↔ IsZFASetPartition X Φ :=
  ⟨fun h ↦ by simpa using isZFASetPartition_smul_aux h π⁻¹,
    fun h ↦ isZFASetPartition_smul_aux h π⟩

/-- The block $[a]_\Phi = \bigcup \{P \in \Phi \mid a \in P\}$ of `Φ` containing `a`. -/
def zfaPartBlock (Φ a : ZFASet.{u} U) : ZFASet.{u} U := sUnion (sep Φ fun P ↦ a ∈ P)

theorem zfaPartBlock_def (Φ a : ZFASet.{u} U) :
    zfaPartBlock Φ a = sUnion (sep Φ fun P ↦ a ∈ P) := by rfl
@[simp] theorem isSet_zfaPartBlock (Φ a : ZFASet.{u} U) : (zfaPartBlock Φ a).IsSet :=
  isSet_sUnion _

@[simp, grind =] theorem mem_zfaPartBlock_iff {Φ a z : ZFASet.{u} U} :
    z ∈ zfaPartBlock Φ a ↔ ∃ P ∈ Φ, a ∈ P ∧ z ∈ P := by
  rw [zfaPartBlock_def, mem_sUnion_iff]; simp only [mem_sep_iff]
  exact ⟨fun ⟨P, ⟨hP, ha⟩, hz⟩ ↦ ⟨P, hP, ha, hz⟩, fun ⟨P, hP, ha, hz⟩ ↦ ⟨P, ⟨hP, ha⟩, hz⟩⟩

/-- When `P ∈ Φ` contains `a` for a ZFA partition `Φ` of `X`, `zfaPartBlock Φ a = P`. -/
theorem IsZFASetPartition.partBlock_eq_of_mem {X Φ P a : ZFASet.{u} U}
    (h : IsZFASetPartition X Φ) (hP : P ∈ Φ) (ha : a ∈ P) : zfaPartBlock Φ a = P :=
  ext_of_isSet (isSet_zfaPartBlock Φ a) (h.block_isSet hP) fun z ↦ by
    rw [mem_zfaPartBlock_iff]
    exact ⟨fun ⟨Q, hQ, haQ, hzQ⟩ ↦ h.eq_of_mem hQ hP haQ ha ▸ hzQ, fun hz ↦ ⟨P, hP, ha, hz⟩⟩

/-- Every `a ∈ X` has block `zfaPartBlock Φ a ∈ Φ`. -/
theorem IsZFASetPartition.partBlock_mem {X Φ a : ZFASet.{u} U} (h : IsZFASetPartition X Φ)
    (ha : a ∈ X) : zfaPartBlock Φ a ∈ Φ :=
  let ⟨_, hP, haP⟩ := h.exists_mem ha; h.partBlock_eq_of_mem hP haP ▸ hP

/-- Every `a ∈ X` belongs to its block `zfaPartBlock Φ a`. -/
theorem IsZFASetPartition.mem_partBlock {X Φ a : ZFASet.{u} U} (h : IsZFASetPartition X Φ)
    (ha : a ∈ X) : a ∈ zfaPartBlock Φ a :=
  let ⟨_, hP, haP⟩ := h.exists_mem ha; mem_zfaPartBlock_iff.mpr ⟨_, hP, haP, haP⟩

/-- Equivariance of `zfaPartBlock` under atom permutations. -/
@[simp, grind =] theorem smul_zfaPartBlock (π : Equiv.Perm U) (Φ a : ZFASet.{u} U) :
    π • zfaPartBlock Φ a = zfaPartBlock (π • Φ) (π • a) :=
  ext_of_isSet ((isSet_zfaPartBlock Φ a).smul π) (isSet_zfaPartBlock _ _) fun z ↦ by
    rw [mem_smul_iff, mem_zfaPartBlock_iff, mem_zfaPartBlock_iff]
    exact ⟨fun ⟨P, hP, haP, hzP⟩ ↦ ⟨π • P, smul_mem_smul_iff.mpr hP, smul_mem_smul_iff.mpr haP,
        mem_smul_iff.mpr hzP⟩,
      fun ⟨P, hP, haP, hzP⟩ ↦ ⟨π⁻¹ • P, mem_smul_iff.mp hP,
        by simpa using (smul_mem_smul_iff (π := π⁻¹)).mpr haP,
        (smul_mem_smul_iff (π := π⁻¹)).mpr hzP⟩⟩

/-- Relativized set $\mathrm{Part}^M(X)$ of partitions of `X` inside a class `M`. -/
def zfaPartIn (M : Set (ZFASet.{u} U)) (X : ZFASet.{u} U) : ZFASet.{u} U :=
  sep (powersetIn M (powersetIn M X)) (IsZFASetPartition X)

theorem zfaPartIn_def (M : Set (ZFASet.{u} U)) (X : ZFASet.{u} U) :
    zfaPartIn M X = sep (powersetIn M (powersetIn M X)) (IsZFASetPartition X) := by rfl
@[simp] theorem isSet_zfaPartIn (M : Set (ZFASet.{u} U)) (X : ZFASet.{u} U) :
    (zfaPartIn M X).IsSet := isSet_sep _ _

@[simp, grind =] theorem mem_zfaPartIn_iff {M : Set (ZFASet.{u} U)} {X Φ : ZFASet.{u} U} :
    Φ ∈ zfaPartIn M X ↔ Φ ∈ M ∧ (∀ P ∈ Φ, P ∈ M) ∧ IsZFASetPartition X Φ := by
  rw [zfaPartIn_def, mem_sep_iff, mem_powersetIn_iff]
  exact ⟨fun ⟨⟨⟨_, hsub⟩, hΦM⟩, hpart⟩ ↦
      ⟨hΦM, fun P hP ↦ (mem_powersetIn_iff.mp (hsub P hP)).2, hpart⟩,
    fun ⟨hΦM, hPM, hpart⟩ ↦ ⟨⟨⟨hpart.isSet, fun P hP ↦ mem_powersetIn_iff.mpr
      ⟨⟨hpart.block_isSet hP, hpart.subset hP⟩, hPM P hP⟩⟩, hΦM⟩, hpart⟩⟩

@[grind =] theorem mem_zfaPartIn_permModel_iff {G : Subgroup (Equiv.Perm U)}
    {I : Set (Set U)} {X Φ : ZFASet.{u} U} :
    Φ ∈ zfaPartIn (permModel G I) X ↔ Φ ∈ permModel G I ∧ IsZFASetPartition X Φ := by
  rw [mem_zfaPartIn_iff]
  exact ⟨fun ⟨hΦM, _, hpart⟩ ↦ ⟨hΦM, hpart⟩,
    fun ⟨hΦM, hpart⟩ ↦ ⟨hΦM, fun _ hP ↦ mem_permModel_of_mem hΦM hP, hpart⟩⟩

/-- Relativized set $\mathrm{Part}_{\mathrm{fin}}^M(X)$ of partitions of `X` in `M` whose blocks
are internally finite in `M`. -/
def zfaPartFinIn (M : Set (ZFASet.{u} U)) (X : ZFASet.{u} U) : ZFASet.{u} U :=
  sep (zfaPartIn M X) fun Φ ↦ ∀ P ∈ Φ, IsZFAFiniteIn M P

theorem zfaPartFinIn_def (M : Set (ZFASet.{u} U)) (X : ZFASet.{u} U) :
    zfaPartFinIn M X = sep (zfaPartIn M X) fun Φ ↦ ∀ P ∈ Φ, IsZFAFiniteIn M P := by rfl
@[simp] theorem isSet_zfaPartFinIn (M : Set (ZFASet.{u} U)) (X : ZFASet.{u} U) :
    (zfaPartFinIn M X).IsSet := isSet_sep _ _

@[simp, grind =] theorem mem_zfaPartFinIn_iff {M : Set (ZFASet.{u} U)} {X Φ : ZFASet.{u} U} :
    Φ ∈ zfaPartFinIn M X ↔ Φ ∈ zfaPartIn M X ∧ ∀ P ∈ Φ, IsZFAFiniteIn M P := by
  rw [zfaPartFinIn_def, mem_sep_iff]

theorem mem_zfaPartFinIn_permModel_iff {G : Subgroup (Equiv.Perm U)} {I : Set (Set U)}
    (hI : IsNormalIdeal G I) {X Φ : ZFASet.{u} U} :
    Φ ∈ zfaPartFinIn (permModel G I) X ↔
      Φ ∈ permModel G I ∧ IsZFASetPartition X Φ ∧ ∀ P ∈ Φ, IsZFAFinite P := by
  rw [mem_zfaPartFinIn_iff, mem_zfaPartIn_permModel_iff]
  exact ⟨fun ⟨⟨hΦM, hpart⟩, hfin⟩ ↦ ⟨hΦM, hpart, fun P hP ↦
      (isZFAFiniteIn_permModel_iff hI (mem_permModel_of_mem hΦM hP)).mp (hfin P hP)⟩,
    fun ⟨hΦM, hpart, hfin⟩ ↦ ⟨⟨hΦM, hpart⟩, fun P hP ↦
      (isZFAFiniteIn_permModel_iff hI (mem_permModel_of_mem hΦM hP)).mpr (hfin P hP)⟩⟩

/-- Equivariance of `zfaPartIn (permModel G I)` under `π ∈ G`. -/
theorem smul_zfaPartIn_permModel {G : Subgroup (Equiv.Perm U)} {I : Set (Set U)}
    (hI : IsNormalIdeal G I) {π : Equiv.Perm U} (hπ : π ∈ G) (X : ZFASet.{u} U) :
    π • zfaPartIn (permModel G I) X = zfaPartIn (permModel G I) (π • X) :=
  ext_of_isSet ((isSet_zfaPartIn _ X).smul π) (isSet_zfaPartIn _ _) fun Φ ↦ by
    rw [mem_smul_iff, mem_zfaPartIn_permModel_iff, mem_zfaPartIn_permModel_iff,
      smul_mem_permModel_iff hI (G.inv_mem hπ)]
    exact and_congr_right fun _ ↦ ⟨fun h ↦ by simpa using isZFASetPartition_smul_aux h π,
      fun h ↦ by simpa using isZFASetPartition_smul_aux h π⁻¹⟩

/-- Equivariance of `zfaPartFinIn (permModel G I)` under `π ∈ G`. -/
theorem smul_zfaPartFinIn_permModel {G : Subgroup (Equiv.Perm U)} {I : Set (Set U)}
    (hI : IsNormalIdeal G I) {π : Equiv.Perm U} (hπ : π ∈ G) (X : ZFASet.{u} U) :
    π • zfaPartFinIn (permModel G I) X = zfaPartFinIn (permModel G I) (π • X) :=
  ext_of_isSet ((isSet_zfaPartFinIn _ X).smul π) (isSet_zfaPartFinIn _ _) fun Φ ↦ by
    rw [mem_smul_iff, mem_zfaPartFinIn_permModel_iff hI, mem_zfaPartFinIn_permModel_iff hI,
      smul_mem_permModel_iff hI (G.inv_mem hπ)]
    exact and_congr_right fun _ ↦ ⟨fun ⟨hpart, hfin⟩ ↦
        ⟨by simpa using isZFASetPartition_smul_aux hpart π,
          fun P hP ↦ isZFAFinite_smul_iff.mp (hfin (π⁻¹ • P) (smul_mem_smul_iff.mpr hP))⟩,
      fun ⟨hpart, hfin⟩ ↦
        ⟨by simpa using isZFASetPartition_smul_aux hpart π⁻¹,
          fun P hP ↦ isZFAFinite_smul_iff.mp (hfin (π • P) (by simpa using mem_smul_iff.mp hP))⟩⟩

/-- `permModel G I` is closed under `zfaPartIn (permModel G I)`. -/
theorem zfaPartIn_mem_permModel {G : Subgroup (Equiv.Perm U)} {I : Set (Set U)}
    (hI : IsNormalIdeal G I) {X : ZFASet.{u} U} (hX : X ∈ permModel G I) :
    zfaPartIn (permModel G I) X ∈ permModel G I := by
  obtain ⟨E, hE, hXE⟩ := isSymmetric_iff.mp (mem_permModel_iff.mp hX).1
  refine mem_permModel_iff.mpr ⟨isSymmetric_iff.mpr ⟨E, hE, isSupportedBy_iff.mpr fun π hπ ↦ ?_⟩,
    fun _ hΦ ↦ (mem_zfaPartIn_permModel_iff.mp hΦ).1⟩
  rw [smul_zfaPartIn_permModel hI (mem_fixSubgroup_iff.mp hπ).1, hXE.smul_eq hπ]

/-- `permModel G I` is closed under `zfaPartFinIn (permModel G I)`. -/
theorem zfaPartFinIn_mem_permModel {G : Subgroup (Equiv.Perm U)} {I : Set (Set U)}
    (hI : IsNormalIdeal G I) {X : ZFASet.{u} U} (hX : X ∈ permModel G I) :
    zfaPartFinIn (permModel G I) X ∈ permModel G I := by
  obtain ⟨E, hE, hXE⟩ := isSymmetric_iff.mp (mem_permModel_iff.mp hX).1
  refine mem_permModel_iff.mpr ⟨isSymmetric_iff.mpr ⟨E, hE, isSupportedBy_iff.mpr fun π hπ ↦ ?_⟩,
    fun _ hΦ ↦ (mem_zfaPartFinIn_permModel_iff hI |>.mp hΦ).1⟩
  rw [smul_zfaPartFinIn_permModel hI (mem_fixSubgroup_iff.mp hπ).1, hXE.smul_eq hπ]

private theorem isZFAFinite_powerset {A : ZFASet.{u} U} (hA : IsZFAFinite A) :
    IsZFAFinite (powerset A) := by
  have : Finite {z : ZFASet.{u} U // z ∈ A} := (isZFAFinite_iff_finite.mp hA).2.to_subtype
  have hinj : Function.Injective (fun S : {S : ZFASet.{u} U // S ∈ powerset A} ↦
      ({w : {z : ZFASet.{u} U // z ∈ A} | w.1 ∈ S.1} : Set _)) :=
    fun S₁ S₂ hEq ↦ Subtype.ext <|
      ext_of_isSet (mem_powerset_iff.mp S₁.2).1 (mem_powerset_iff.mp S₂.2).1 fun z ↦
        ⟨fun hz ↦ Set.ext_iff.mp hEq ⟨z, (mem_powerset_iff.mp S₁.2).2 z hz⟩ |>.mp hz,
          fun hz ↦ Set.ext_iff.mp hEq ⟨z, (mem_powerset_iff.mp S₂.2).2 z hz⟩ |>.mpr hz⟩
  have : Finite {S : ZFASet.{u} U // S ∈ powerset A} := Finite.of_injective _ hinj
  exact isZFAFinite_iff_finite.mpr ⟨isSet_powerset A, Set.toFinite {S | S ∈ powerset A}⟩

/-- Every ambient ZFA set partition of an internally finite set `Y ∈ permModel G I` belongs to
`zfaPartIn (permModel G I) Y`. -/
theorem mem_zfaPartIn_permModel_iff_of_isZFAFinite {G : Subgroup (Equiv.Perm U)}
    {I : Set (Set U)} (hI : IsNormalIdeal G I) {Y Φ : ZFASet.{u} U}
    (hY : Y ∈ permModel G I) (hYfin : IsZFAFinite Y) :
    Φ ∈ zfaPartIn (permModel G I) Y ↔ IsZFASetPartition Y Φ := by
  rw [mem_zfaPartIn_permModel_iff]
  refine ⟨And.right, fun hΦ ↦ ⟨?_, hΦ⟩⟩
  have hΦfin : IsZFAFinite Φ := (isZFAFinite_powerset hYfin).subset hΦ.isSet fun P hP ↦
    mem_powerset_iff.mpr ⟨hΦ.block_isSet hP, hΦ.subset hP⟩
  refine hΦfin.mem_permModel hI fun P hP ↦ ?_
  exact (hYfin.subset (hΦ.block_isSet hP) (hΦ.subset hP)).mem_permModel hI fun z hz ↦
    mem_permModel_of_mem hY (hΦ.subset hP z hz)

/-- On an internally finite ZFA set `Y`, `zfaPartIn (permModel G I) Y` and
`zfaPartFinIn (permModel G I) Y` coincide. -/
theorem zfaPartIn_permModel_eq_zfaPartFinIn_of_isZFAFinite {G : Subgroup (Equiv.Perm U)}
    {I : Set (Set U)} (hI : IsNormalIdeal G I) {Y : ZFASet.{u} U} (hYfin : IsZFAFinite Y) :
    zfaPartIn (permModel G I) Y = zfaPartFinIn (permModel G I) Y :=
  ext_of_isSet (isSet_zfaPartIn _ Y) (isSet_zfaPartFinIn _ Y) fun Φ ↦ by
    rw [mem_zfaPartFinIn_permModel_iff hI, mem_zfaPartIn_permModel_iff]
    exact ⟨fun ⟨hΦM, hΦ⟩ ↦ ⟨hΦM, hΦ, fun P hP ↦ hYfin.subset (hΦ.block_isSet hP) (hΦ.subset hP)⟩,
      fun ⟨hΦM, hΦ, _⟩ ↦ ⟨hΦM, hΦ⟩⟩

/-- Relativized cardinal inequality `|X| ≤ |Y|` inside `M`. -/
def ZFACardLEIn (M : Set (ZFASet.{u} U)) (X Y : ZFASet.{u} U) : Prop :=
  ∃ f ∈ M, IsZFAInjection X Y f

theorem zfaCardLEIn_def (M : Set (ZFASet.{u} U)) (X Y : ZFASet.{u} U) :
    ZFACardLEIn M X Y = (∃ f ∈ M, IsZFAInjection X Y f) := by rfl
@[grind =] theorem zfaCardLEIn_iff {M : Set (ZFASet.{u} U)} {X Y : ZFASet.{u} U} :
    ZFACardLEIn M X Y ↔ ∃ f ∈ M, IsZFAInjection X Y f := by rfl

/-- Relativized equinumerosity `|X| = |Y|` inside `M`. -/
def ZFACardEqIn (M : Set (ZFASet.{u} U)) (X Y : ZFASet.{u} U) : Prop :=
  ∃ f ∈ M, IsZFABijection X Y f

theorem zfaCardEqIn_def (M : Set (ZFASet.{u} U)) (X Y : ZFASet.{u} U) :
    ZFACardEqIn M X Y = (∃ f ∈ M, IsZFABijection X Y f) := by rfl
@[grind =] theorem zfaCardEqIn_iff {M : Set (ZFASet.{u} U)} {X Y : ZFASet.{u} U} :
    ZFACardEqIn M X Y ↔ ∃ f ∈ M, IsZFABijection X Y f := by rfl

/-- Relativized strict cardinal inequality `|X| < |Y|` inside `M`. -/
def ZFACardLTIn (M : Set (ZFASet.{u} U)) (X Y : ZFASet.{u} U) : Prop :=
  ZFACardLEIn M X Y ∧ ¬ ZFACardEqIn M X Y

theorem zfaCardLTIn_def (M : Set (ZFASet.{u} U)) (X Y : ZFASet.{u} U) :
    ZFACardLTIn M X Y = (ZFACardLEIn M X Y ∧ ¬ ZFACardEqIn M X Y) := by rfl
@[grind =] theorem zfaCardLTIn_iff {M : Set (ZFASet.{u} U)} {X Y : ZFASet.{u} U} :
    ZFACardLTIn M X Y ↔ ZFACardLEIn M X Y ∧ ¬ ZFACardEqIn M X Y := by rfl

theorem ZFACardEqIn.zfaCardLEIn {M : Set (ZFASet.{u} U)} {X Y : ZFASet.{u} U}
    (h : ZFACardEqIn M X Y) : ZFACardLEIn M X Y :=
  let ⟨f, hfM, hf⟩ := h; ⟨f, hfM, hf.isZFAInjection⟩
theorem ZFACardLTIn.zfaCardLEIn {M : Set (ZFASet.{u} U)} {X Y : ZFASet.{u} U}
    (h : ZFACardLTIn M X Y) : ZFACardLEIn M X Y := h.1
theorem ZFACardLTIn.not_zfaCardEqIn {M : Set (ZFASet.{u} U)} {X Y : ZFASet.{u} U}
    (h : ZFACardLTIn M X Y) : ¬ ZFACardEqIn M X Y := h.2

theorem ZFACardEqIn.refl_permModel {G : Subgroup (Equiv.Perm U)} {I : Set (Set U)}
    (hI : IsNormalIdeal G I) {X : ZFASet.{u} U} (hX : X ∈ permModel G I) :
    ZFACardEqIn (permModel G I) X X :=
  ⟨zfaId X, zfaId_mem_permModel hI hX, isZFABijection_zfaId X⟩

theorem ZFACardEqIn.symm_permModel {G : Subgroup (Equiv.Perm U)} {I : Set (Set U)}
    (hI : IsNormalIdeal G I) {X Y : ZFASet.{u} U} (h : ZFACardEqIn (permModel G I) X Y) :
    ZFACardEqIn (permModel G I) Y X :=
  let ⟨f, hfM, hf⟩ := h; ⟨zfaInv f, zfaInv_mem_permModel hI hfM, hf.zfaInv⟩

theorem ZFACardEqIn.trans_permModel {G : Subgroup (Equiv.Perm U)} {I : Set (Set U)}
    (hI : IsNormalIdeal G I) {X Y Z : ZFASet.{u} U}
    (h₁ : ZFACardEqIn (permModel G I) X Y) (h₂ : ZFACardEqIn (permModel G I) Y Z) :
    ZFACardEqIn (permModel G I) X Z :=
  let ⟨f, hfM, hf⟩ := h₁; let ⟨g, hgM, hg⟩ := h₂
  ⟨zfaComp g f, zfaComp_mem_permModel hI hgM hfM, hg.zfaComp hf⟩

theorem ZFACardLEIn.trans_permModel {G : Subgroup (Equiv.Perm U)} {I : Set (Set U)}
    (hI : IsNormalIdeal G I) {X Y Z : ZFASet.{u} U}
    (h₁ : ZFACardLEIn (permModel G I) X Y) (h₂ : ZFACardLEIn (permModel G I) Y Z) :
    ZFACardLEIn (permModel G I) X Z :=
  let ⟨f, hfM, hf⟩ := h₁; let ⟨g, hgM, hg⟩ := h₂
  ⟨zfaComp g f, zfaComp_mem_permModel hI hgM hfM, hg.zfaComp hf⟩

theorem isZFAInjection_zfaId_of_subset {X Y : ZFASet.{u} U} (hsub : ∀ z ∈ X, z ∈ Y) :
    IsZFAInjection X Y (zfaId X) := by
  rw [zfaId_def]; exact isZFAInjection_zfaFunGraph hsub fun _ _ _ _ h ↦ h

theorem zfaCardLEIn_permModel_of_subset {G : Subgroup (Equiv.Perm U)} {I : Set (Set U)}
    (hI : IsNormalIdeal G I) {X Y : ZFASet.{u} U} (hX : X ∈ permModel G I)
    (hsub : ∀ z ∈ X, z ∈ Y) : ZFACardLEIn (permModel G I) X Y :=
  ⟨zfaId X, zfaId_mem_permModel hI hX, isZFAInjection_zfaId_of_subset hsub⟩

end ZFAConstructors

/-! ### 2. Pure-Set Bridges and Corollary 2.2 on Finite Sets in Permutation Models -/

section PureAndFiniteBridges

variable {U : Type u}

/-- `ofPure` commutes with `injSeq`: `ofPure (injSeq A) = zfaInjSeq (ofPure A)`. -/
theorem ofPure_injSeq (A : ZFSet.{u}) :
    ofPure (U := U) (injSeq A) = zfaInjSeq (ofPure (U := U) A) := by
  refine ext_of_isSet (isSet_ofPure _) (isSet_zfaInjSeq _) fun s ↦ ?_
  rw [mem_ofPure_iff, mem_zfaInjSeq_iff]
  refine ⟨fun ⟨w, hw, hEq⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · obtain ⟨k, hk⟩ := mem_injSeq_iff.mp hw
    exact hEq ▸ ⟨k, by rw [ofNat_eq_ofPure_zfOfNat, isZFAInjection_ofPure_iff]; exact hk⟩
  · have hsPure : s.IsPure := isPure_iff.mpr ⟨hk.isZFAFunc.isSet, fun p hp ↦
      ((isPure_ofNat k).prod (isPure_ofPure A)).mem ((isZFAFunc_iff.mp hk.isZFAFunc).2.1 p hp)⟩
    rw [← ofPure_toPure hsPure] at hk ⊢
    rw [ofNat_eq_ofPure_zfOfNat, isZFAInjection_ofPure_iff] at hk
    exact ⟨toPure s, mem_injSeq_iff.mpr ⟨k, hk⟩, rfl⟩

@[simp] theorem zfaInjSeq_empty : zfaInjSeq (∅ : ZFASet.{u} U) = {∅} := by
  rw [← ofPure_empty, ← ofPure_injSeq, injSeq_empty, ofPure_singleton, ofPure_empty]

private theorem isZFASetPartition_ofPure_iff {A π : ZFSet.{u}} :
    IsZFASetPartition (ofPure (U := U) A) (ofPure π) ↔ IsSetPartition A π := by
  rw [isZFASetPartition_iff, isSetPartition_iff]
  refine ⟨fun ⟨_, hblk, hu, hdisj⟩ ↦ ⟨fun P hP ↦ ?_,
      ofPure_injective (U := U) ((ofPure_sUnion π).trans hu), fun P₁ h₁ P₂ h₂ x hx₁ hx₂ ↦
        ofPure_injective (U := U) (hdisj (ofPure P₁) (ofPure_mem_ofPure_iff.mpr h₁)
          (ofPure P₂) (ofPure_mem_ofPure_iff.mpr h₂) (ofPure x)
          (ofPure_mem_ofPure_iff.mpr hx₁) (ofPure_mem_ofPure_iff.mpr hx₂))⟩,
    fun ⟨hblk, hu, hdisj⟩ ↦ ⟨isSet_ofPure π, fun P hP ↦ ?_, by rw [← ofPure_sUnion, hu],
      fun P₁ h₁ P₂ h₂ z hz₁ hz₂ ↦ ?_⟩⟩
  · obtain ⟨_, hne, hsub⟩ := hblk (ofPure P) (ofPure_mem_ofPure_iff.mpr hP)
    exact ⟨fun h0 ↦ hne (h0 ▸ ofPure_empty),
      fun z hz ↦ ofPure_mem_ofPure_iff.mp (hsub (ofPure z) (ofPure_mem_ofPure_iff.mpr hz))⟩
  · obtain ⟨Q, hQ, rfl⟩ := mem_ofPure_iff.mp hP
    obtain ⟨hne, hsub⟩ := hblk Q hQ
    refine ⟨isSet_ofPure Q, fun h0 ↦ hne (ofPure_injective (h0.trans ofPure_empty.symm)),
      fun z hz ↦ let ⟨_, hw, hEq⟩ := mem_ofPure_iff.mp hz
        hEq ▸ ofPure_mem_ofPure_iff.mpr (hsub hw)⟩
  · obtain ⟨Q₁, hQ₁, rfl⟩ := mem_ofPure_iff.mp h₁
    obtain ⟨Q₂, hQ₂, rfl⟩ := mem_ofPure_iff.mp h₂
    obtain ⟨w, hw₁, rfl⟩ := mem_ofPure_iff.mp hz₁
    exact congrArg ofPure (hdisj Q₁ hQ₁ Q₂ hQ₂ w hw₁ (ofPure_mem_ofPure_iff.mp hz₂))

/-- `ofPure (partSet A)` coincides with `zfaPartIn (permModel G I) (ofPure A)` for any normal
ideal `(G, I)`. -/
theorem ofPure_partSet_eq_zfaPartIn_permModel {G : Subgroup (Equiv.Perm U)} {I : Set (Set U)}
    (hI : IsNormalIdeal G I) (A : ZFSet.{u}) :
    ofPure (U := U) (partSet A) = zfaPartIn (permModel G I) (ofPure (U := U) A) := by
  refine ext_of_isSet (isSet_ofPure _) (isSet_zfaPartIn _ _) fun Φ ↦ ?_
  rw [mem_ofPure_iff, mem_zfaPartIn_permModel_iff]
  refine ⟨fun ⟨π, hπ, hEq⟩ ↦ hEq ▸
      ⟨ofPure_mem_permModel hI π, isZFASetPartition_ofPure_iff.mpr (mem_partSet_iff.mp hπ)⟩,
    fun ⟨_, hΦ⟩ ↦ ?_⟩
  have hΦPure : Φ.IsPure := isPure_iff.mpr ⟨hΦ.isSet, fun P hP ↦
    isPure_iff.mpr ⟨hΦ.block_isSet hP, fun z hz ↦ (isPure_ofPure A).mem (hΦ.subset hP z hz)⟩⟩
  rw [← ofPure_toPure hΦPure] at hΦ ⊢
  exact ⟨toPure Φ, mem_partSet_iff.mpr (isZFASetPartition_ofPure_iff.mp hΦ), rfl⟩

private theorem exists_isZFAInjection_ofPure_iff {A B : ZFSet.{u}} :
    (∃ f : ZFASet.{u} U, IsZFAInjection (ofPure (U := U) A) (ofPure B) f) ↔ CardLE A B := by
  rw [cardLE_iff]
  refine ⟨fun ⟨f, hf⟩ ↦ ?_, fun ⟨g, hg⟩ ↦ ⟨ofPure g, isZFAInjection_ofPure_iff.mpr hg⟩⟩
  have hfPure : f.IsPure := isPure_iff.mpr ⟨hf.isZFAFunc.isSet, fun p hp ↦
    ((isPure_ofPure A).prod (isPure_ofPure B)).mem ((isZFAFunc_iff.mp hf.isZFAFunc).2.1 p hp)⟩
  rw [← ofPure_toPure hfPure] at hf
  exact ⟨toPure f, isZFAInjection_ofPure_iff.mp hf⟩

private theorem zfaCardEqIn_permModel_ofPure_iff {G : Subgroup (Equiv.Perm U)} {I : Set (Set U)}
    (hI : IsNormalIdeal G I) {A B : ZFSet.{u}} :
    ZFACardEqIn (permModel G I) (ofPure (U := U) A) (ofPure B) ↔ CardEq A B := by
  rw [zfaCardEqIn_iff, cardEq_iff]
  refine ⟨fun ⟨f, _, hf⟩ ↦ ?_,
    fun ⟨g, hg⟩ ↦ ⟨ofPure g, ofPure_mem_permModel hI g, isZFABijection_ofPure_iff.mpr hg⟩⟩
  have hfPure : f.IsPure := isPure_iff.mpr ⟨hf.isZFAFunc.isSet, fun p hp ↦
    ((isPure_ofPure A).prod (isPure_ofPure B)).mem ((isZFAFunc_iff.mp hf.isZFAFunc).2.1 p hp)⟩
  rw [← ofPure_toPure hfPure] at hf
  exact ⟨toPure f, isZFABijection_ofPure_iff.mp hf⟩

private theorem zfaComp_cancel_of_app {A X Y g h s : ZFASet.{u} U} (hg : IsZFAFunc X Y g)
    (hh : IsZFAFunc Y X h) (hcan : ∀ x ∈ X, zfaApp h (zfaApp g x) = x) (hs : IsZFAFunc A X s) :
    zfaComp h (zfaComp g s) = s := by
  have hcomp := hh.zfaComp (hg.zfaComp hs)
  refine ext_of_isSet hcomp.isSet hs.isSet fun p ↦ ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
  · obtain ⟨a, ha, _, _, rfl⟩ := mem_prod_iff.mp ((isZFAFunc_iff.mp hcomp).2.1 p hp)
    have hEq := (hcomp.pair_mem_iff ha).mp hp
    rw [zfaApp_zfaComp hh (hg.zfaComp hs) ha, zfaApp_zfaComp hg hs ha,
      hcan _ (hs.zfaApp_mem ha)] at hEq
    exact (hs.pair_mem_iff ha).mpr hEq
  · obtain ⟨a, ha, _, _, rfl⟩ := mem_prod_iff.mp ((isZFAFunc_iff.mp hs).2.1 p hp)
    refine (hcomp.pair_mem_iff ha).mpr ?_
    rw [zfaApp_zfaComp hh (hg.zfaComp hs) ha, zfaApp_zfaComp hg hs ha, hcan _ (hs.zfaApp_mem ha)]
    exact (hs.pair_mem_iff ha).mp hp

/-- Internal equinumerosity `ZFACardEqIn (permModel G I) X Y` transports `zfaInjSeq X` to
`zfaInjSeq Y` inside `permModel G I`. -/
theorem ZFACardEqIn.zfaInjSeq_permModel {G : Subgroup (Equiv.Perm U)} {I : Set (Set U)}
    (hI : IsNormalIdeal G I) {X Y : ZFASet.{u} U} (hX : X ∈ permModel G I)
    (hY : Y ∈ permModel G I) (hXY : ZFACardEqIn (permModel G I) X Y) :
    ZFACardEqIn (permModel G I) (zfaInjSeq X) (zfaInjSeq Y) := by
  obtain ⟨g, hgM, hg⟩ := hXY
  obtain ⟨Eg, hEg, hgE⟩ := isSymmetric_iff.mp (mem_permModel_iff.mp hgM).1
  have hmap : ∀ s ∈ zfaInjSeq X, zfaComp g s ∈ zfaInjSeq Y := fun s hs ↦
    let ⟨k, hk⟩ := mem_zfaInjSeq_iff.mp hs
    mem_zfaInjSeq_iff.mpr ⟨k, hg.isZFAInjection.zfaComp hk⟩
  refine ⟨zfaFunGraph (zfaInjSeq X) (zfaComp g),
    zfaFunGraph_mem_permModel_of_supported hI (zfaInjSeq_mem_permModel hI hX)
      (fun s hs ↦ mem_permModel_of_mem (zfaInjSeq_mem_permModel hI hY) (hmap s hs)) hEg
      (fun π hπ s _ ↦ by rw [smul_zfaComp, hgE.smul_eq hπ]),
    isZFABijection_zfaFunGraph hmap (fun s₁ hs₁ s₂ hs₂ hEq ↦ ?_) fun t ht ↦ ?_⟩
  · obtain ⟨_, hk₁⟩ := mem_zfaInjSeq_iff.mp hs₁; obtain ⟨_, hk₂⟩ := mem_zfaInjSeq_iff.mp hs₂
    have hc := congrArg (zfaComp (zfaInv g)) hEq
    rwa [zfaComp_cancel_of_app hg.isZFAFunc hg.zfaInv.isZFAFunc
        (fun _ hx ↦ zfaApp_zfaInv hg.isZFAInjection hx) hk₁.isZFAFunc,
      zfaComp_cancel_of_app hg.isZFAFunc hg.zfaInv.isZFAFunc
        (fun _ hx ↦ zfaApp_zfaInv hg.isZFAInjection hx) hk₂.isZFAFunc] at hc
  · obtain ⟨k, hkt⟩ := mem_zfaInjSeq_iff.mp ht
    exact ⟨zfaComp (zfaInv g) t, mem_zfaInjSeq_iff.mpr ⟨k, hg.zfaInv.isZFAInjection.zfaComp hkt⟩,
      zfaComp_cancel_of_app hg.zfaInv.isZFAFunc hg.isZFAFunc
        (fun _ hy ↦ hg.zfaApp_zfaInv hy) hkt.isZFAFunc⟩

private theorem image_zfaApp_isZFASetPartition {X Y g Φ : ZFASet.{u} U} (hY : Y.IsSet)
    (hg : IsZFABijection X Y g) (hΦ : IsZFASetPartition X Φ) :
    IsZFASetPartition Y (image (image (zfaApp g)) Φ) := by
  refine ⟨isSet_image _ Φ, fun Q hQ ↦ ?_, ext_of_isSet (isSet_sUnion _) hY fun y ↦ ?_,
    fun Q₁ h₁ Q₂ h₂ y hy₁ hy₂ ↦ ?_⟩
  · obtain ⟨P, hP, rfl⟩ := mem_image_iff.mp hQ
    refine ⟨isSet_image _ P, fun h0 ↦ hΦ.ne_empty hP
      (eq_empty_of_isSet_of_forall_notMem (hΦ.block_isSet hP) fun x hx ↦
        notMem_empty (zfaApp g x) (h0 ▸ mem_image_of_mem hx)), fun y hy ↦ ?_⟩
    obtain ⟨x, hx, rfl⟩ := mem_image_iff.mp hy
    exact hg.isZFAFunc.zfaApp_mem (hΦ.subset hP x hx)
  · rw [mem_sUnion_iff]
    refine ⟨fun ⟨_, hQ, hyQ⟩ ↦ ?_, fun hyY ↦ ?_⟩
    · obtain ⟨P, hP, rfl⟩ := mem_image_iff.mp hQ
      obtain ⟨x, hx, rfl⟩ := mem_image_iff.mp hyQ
      exact hg.isZFAFunc.zfaApp_mem (hΦ.subset hP x hx)
    · obtain ⟨x, hxX, hxg⟩ := (isZFABijection_iff.mp hg).2 y hyY
      obtain ⟨P, hP, hxP⟩ := hΦ.exists_mem hxX
      exact ⟨image (zfaApp g) P, mem_image_of_mem hP,
        zfaApp_eq_of_pair_mem hg.isZFAFunc.isZFAPartialFunc hxg ▸ mem_image_of_mem hxP⟩
  · obtain ⟨P₁, hP₁, rfl⟩ := mem_image_iff.mp h₁; obtain ⟨P₂, hP₂, rfl⟩ := mem_image_iff.mp h₂
    obtain ⟨x₁, hx₁, rfl⟩ := mem_image_iff.mp hy₁; obtain ⟨x₂, hx₂, hApp⟩ := mem_image_iff.mp hy₂
    rw [hΦ.eq_of_mem hP₁ hP₂ hx₁ (((hg.isZFAInjection.zfaApp_inj_iff
      (hΦ.subset hP₂ x₂ hx₂) (hΦ.subset hP₁ x₁ hx₁)).mp hApp) ▸ hx₂)]

private theorem image_zfaApp_cancel {X g Φ : ZFASet.{u} U} (h : ZFASet.{u} U)
    (hcan : ∀ x ∈ X, zfaApp h (zfaApp g x) = x) (hΦ : IsZFASetPartition X Φ) :
    image (image (zfaApp h)) (image (image (zfaApp g)) Φ) = Φ := by
  have hid : ∀ {S : ZFASet.{u} U}, S.IsSet → image id S = S :=
    fun hS ↦ ext_of_isSet (isSet_image id _) hS (fun _ ↦ by simp [mem_image_iff])
  rw [image_image]
  refine (image_congr fun P hP ↦ ?_).trans (hid hΦ.isSet)
  rw [image_image]
  exact (image_congr fun x hx ↦ hcan x (hΦ.subset hP x hx)).trans (hid (hΦ.block_isSet hP))

private theorem isZFAFunc_mem_permModel_of_finite {G : Subgroup (Equiv.Perm U)} {I : Set (Set U)}
    (hI : IsNormalIdeal G I) {A B f : ZFASet.{u} U} (hA : A ∈ permModel G I)
    (hB : B ∈ permModel G I) (hAfin : IsZFAFinite A) (hf : IsZFAFunc A B f) :
    f ∈ permModel G I := by
  have hImg := (isZFAFinite_iff_finite.mp hAfin).2.image fun a ↦ pair a (zfaApp f a)
  have hfFin : IsZFAFinite f := isZFAFinite_iff_finite.mpr ⟨hf.isSet, hImg.subset fun p hp ↦ by
    obtain ⟨a, ha, _, _, rfl⟩ := mem_prod_iff.mp ((isZFAFunc_iff.mp hf).2.1 p hp)
    exact ⟨a, ha, congrArg (pair a) ((hf.pair_mem_iff ha).mp hp)⟩⟩
  refine hfFin.mem_permModel hI fun p hp ↦ ?_
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod_iff.mp ((isZFAFunc_iff.mp hf).2.1 p hp)
  exact pair_mem_permModel hI (mem_permModel_of_mem hA ha) (mem_permModel_of_mem hB hb)

/-- For any nonempty internally finite set `Y ∈ permModel G I`,
$|\mathrm{Part}(Y)| < |\mathrm{seq}^{1\text{-}1}(Y)|$ holds inside `permModel G I`
(`ZFACardLTIn (permModel G I) (zfaPartIn (permModel G I) Y) (zfaInjSeq Y)`), and there is not even
an ambient ZFA injection from `zfaInjSeq Y` into `zfaPartIn (permModel G I) Y`. -/
theorem zfaCardLTIn_partIn_injSeq_of_isZFAFinite {G : Subgroup (Equiv.Perm U)} {I : Set (Set U)}
    (hI : IsNormalIdeal G I) {Y : ZFASet.{u} U} (hY : Y ∈ permModel G I)
    (hYfin : IsZFAFinite Y) (hne : Y ≠ ∅) :
    ZFACardLTIn (permModel G I) (zfaPartIn (permModel G I) Y) (zfaInjSeq Y) ∧
      ¬ ∃ h : ZFASet.{u} U, IsZFAInjection (zfaInjSeq Y) (zfaPartIn (permModel G I) Y) h := by
  obtain ⟨hYSet, n, b, hb⟩ := isZFAFinite_iff.mp hYfin
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hne (eq_empty_of_isSet_of_forall_notMem hYSet fun y hy ↦ by
      obtain ⟨k, hk, _⟩ := (isZFABijection_iff.mp hb).2 y hy
      rw [ofNat_zero] at hk; exact notMem_empty k hk)
  have hNatM : ofNat (U := U) n ∈ permModel G I := (isPure_ofNat n).mem_permModel hI
  have hNatFin : IsZFAFinite (ofNat (U := U) n) :=
    isZFAFinite_iff.mpr ⟨isSet_ofNat n, n, zfaId _, isZFABijection_zfaId _⟩
  obtain ⟨fSeq, hfSeqM, hfSeq⟩ := ZFACardEqIn.zfaInjSeq_permModel hI hNatM hY
    ⟨b, hb.isZFAFunc.mem_permModel_of_nat hI hY, hb⟩
  let fPart := zfaFunGraph (zfaPartIn (permModel G I) (ofNat n)) (image (image (zfaApp b)))
  have hfPart : IsZFABijection (zfaPartIn (permModel G I) (ofNat n))
      (zfaPartIn (permModel G I) Y) fPart :=
    isZFABijection_zfaFunGraph
      (fun Φ hΦ ↦ (mem_zfaPartIn_permModel_iff_of_isZFAFinite hI hY hYfin).mpr
        (image_zfaApp_isZFASetPartition hYSet hb (mem_zfaPartIn_permModel_iff.mp hΦ).2))
      (fun Φ₁ h₁ Φ₂ h₂ hEq ↦ by
        have hc := congrArg (image (image (zfaApp (zfaInv b)))) hEq
        rwa [image_zfaApp_cancel (zfaInv b) (fun _ hx ↦ zfaApp_zfaInv hb.isZFAInjection hx)
            (mem_zfaPartIn_permModel_iff.mp h₁).2,
          image_zfaApp_cancel (zfaInv b) (fun _ hx ↦ zfaApp_zfaInv hb.isZFAInjection hx)
            (mem_zfaPartIn_permModel_iff.mp h₂).2] at hc)
      fun Ψ hΨ ↦ by
        have hΨp := (mem_zfaPartIn_permModel_iff.mp hΨ).2
        exact ⟨image (image (zfaApp (zfaInv b))) Ψ,
          (mem_zfaPartIn_permModel_iff_of_isZFAFinite hI hNatM hNatFin).mpr
            (image_zfaApp_isZFASetPartition (isSet_ofNat n) hb.zfaInv hΨp),
          image_zfaApp_cancel b (fun _ hy ↦ hb.zfaApp_zfaInv hy) hΨp⟩
  have hPowFin := isZFAFinite_powerset (isZFAFinite_powerset hNatFin)
  have hPartNatFin : IsZFAFinite (zfaPartIn (permModel G I) (ofNat n)) :=
    hPowFin.subset (isSet_zfaPartIn _ _) fun Φ hΦ ↦ by
      have hp := (mem_zfaPartIn_permModel_iff.mp hΦ).2
      exact mem_powerset_iff.mpr ⟨hp.isSet, fun P hP ↦
        mem_powerset_iff.mpr ⟨hp.block_isSet hP, hp.subset hP⟩⟩
  have hfPartM : fPart ∈ permModel G I :=
    isZFAFunc_mem_permModel_of_finite hI (zfaPartIn_mem_permModel hI hNatM)
      (zfaPartIn_mem_permModel hI hY) hPartNatFin hfPart.isZFAFunc
  have hPureLT : CardLT (partSet (zfOfNat.{u} n)) (injSeq (zfOfNat.{u} n)) :=
    cardLT_partSet_injSeq_of_isFiniteSet (isFiniteSet_zfOfNat n)
      (zfOfNat_eq_empty_iff.not.mpr hn0)
  obtain ⟨gLE, hgLE⟩ := cardLE_iff.mp hPureLT.cardLE
  have hNatLE : ZFACardLEIn (permModel G I)
      (zfaPartIn (permModel G I) (ofNat n)) (zfaInjSeq (ofNat n)) := by
    rw [ofNat_eq_ofPure_zfOfNat, ← ofPure_partSet_eq_zfaPartIn_permModel hI, ← ofPure_injSeq]
    exact ⟨ofPure gLE, ofPure_mem_permModel hI gLE, isZFAInjection_ofPure_iff.mpr hgLE⟩
  refine ⟨⟨((ZFACardEqIn.symm_permModel hI ⟨fPart, hfPartM, hfPart⟩).zfaCardLEIn.trans_permModel
      hI hNatLE).trans_permModel hI (ZFACardEqIn.zfaCardLEIn ⟨fSeq, hfSeqM, hfSeq⟩),
      fun hCardEq ↦ ?_⟩, fun ⟨h, hh⟩ ↦ ?_⟩
  · have hNatEq := (ZFACardEqIn.trans_permModel hI ⟨fPart, hfPartM, hfPart⟩
      hCardEq).trans_permModel hI (ZFACardEqIn.symm_permModel hI ⟨fSeq, hfSeqM, hfSeq⟩)
    rw [ofNat_eq_ofPure_zfOfNat, ← ofPure_partSet_eq_zfaPartIn_permModel hI, ← ofPure_injSeq,
      zfaCardEqIn_permModel_ofPure_iff hI] at hNatEq
    exact hPureLT.not_cardEq hNatEq
  · have hComp : IsZFAInjection (ofPure (U := U) (injSeq (zfOfNat.{u} n)))
        (ofPure (partSet (zfOfNat.{u} n))) (zfaComp (zfaInv fPart) (zfaComp h fSeq)) := by
      rw [ofPure_injSeq, ofPure_partSet_eq_zfaPartIn_permModel hI, ← ofNat_eq_ofPure_zfOfNat]
      exact hfPart.zfaInv.isZFAInjection.zfaComp (hh.zfaComp hfSeq.isZFAInjection)
    exact hPureLT.not_cardLE (exists_isZFAInjection_ofPure_iff.mp ⟨_, hComp⟩)

end PureAndFiniteBridges

/-! ### 3. Slice Analysis and Transposition Argument in $\mathcal{V}_{F_0}$ -/

section FraenkelSliceProof

variable {U : Type u}

/-- For any `E`-supported internal ZFA injection
$f : \mathrm{seq}^{1\text{-}1}(A) \to \mathrm{Part}_{\mathrm{fin}}(A)$ and any
$x \in \mathrm{seq}^{1\text{-}1}(A)$, $x$ is `E`-supported iff $f(x)$ is `E`-supported. -/
theorem supportedSlice_injSeq_iff_zfaApp_mem_supportedSlice {E : Set U} {f x : ZFASet.{u} U}
    (hf : IsZFAInjection (zfaInjSeq (atomsSet U))
      (zfaPartFinIn (basicFraenkelModel U) (atomsSet U)) f)
    (hfE : IsSupportedBy (⊤ : Subgroup (Equiv.Perm U)) E f)
    (hx : x ∈ zfaInjSeq (atomsSet U)) :
    x ∈ supportedSlice (⊤ : Subgroup (Equiv.Perm U)) E (zfaInjSeq (atomsSet U)) ↔
      zfaApp f x ∈ supportedSlice (⊤ : Subgroup (Equiv.Perm U)) E
        (zfaPartFinIn (basicFraenkelModel U) (atomsSet U)) :=
  mem_supportedSlice_iff_zfaApp_mem_supportedSlice hf hfE hx

/-- Any `E`-supported internal ZFA injection
$f : \mathrm{seq}^{1\text{-}1}(A) \to \mathrm{Part}_{\mathrm{fin}}(A)$ restricts to an internal
ZFA injection $\mathrm{seq}^{1\text{-}1}(A)_E \hookrightarrow \mathrm{Part}_{\mathrm{fin}}(A)_E$.
-/
theorem restrict_supportedSlice_injSeq_partFin {E : Set U} {f : ZFASet.{u} U}
    (hf : IsZFAInjection (zfaInjSeq (atomsSet U))
      (zfaPartFinIn (basicFraenkelModel U) (atomsSet U)) f)
    (hfE : IsSupportedBy (⊤ : Subgroup (Equiv.Perm U)) E f) :
    ∃ fE : ZFASet.{u} U,
      IsZFAInjection (supportedSlice (⊤ : Subgroup (Equiv.Perm U)) E (zfaInjSeq (atomsSet U)))
        (supportedSlice (⊤ : Subgroup (Equiv.Perm U)) E
          (zfaPartFinIn (basicFraenkelModel U) (atomsSet U))) fE :=
  ⟨_, restrict_supportedSlice_isZFAInjection hf hfE⟩

/-- Every injective finite sequence of elements in `atomsSubset E` belongs to the `E`-supported
slice of `zfaInjSeq (atomsSet U)`
($\mathrm{seq}^{1\text{-}1}(E) \subseteq \mathrm{seq}^{1\text{-}1}(A)_E$). -/
theorem zfaInjSeq_atomsSubset_subset_supportedSlice (E : Set U) {s : ZFASet.{u} U}
    (hs : s ∈ zfaInjSeq (atomsSubset E)) :
    s ∈ supportedSlice (⊤ : Subgroup (Equiv.Perm U)) E (zfaInjSeq (atomsSet U)) := by
  obtain ⟨k, hsinj⟩ := mem_zfaInjSeq_iff.mp hs
  have hsinj' := isZFAInjection_iff.mp hsinj
  have hsf' := isZFAFunc_iff.mp hsinj'.1
  have hsA : IsZFAInjection (ofNat k) (atomsSet U) s :=
    isZFAInjection_iff.mpr ⟨isZFAFunc_iff.mpr ⟨hsf'.1, fun p hp ↦ by
        obtain ⟨i, hi, a, ha, rfl⟩ := mem_prod_iff.mp (hsf'.2.1 p hp)
        obtain ⟨u, _, rfl⟩ := mem_atomsSubset_iff.mp ha
        exact pair_mem_prod_iff.mpr ⟨hi, atom_mem_atomsSet u⟩,
      hsf'.2.2⟩, hsinj'.2⟩
  have hpFix : ∀ ⦃σ⦄, σ ∈ fixSubgroup (⊤ : Subgroup (Equiv.Perm U)) E → ∀ p ∈ s, σ • p = p :=
    fun σ hσ p hp ↦ by
      obtain ⟨i, hi, a, ha, rfl⟩ := mem_prod_iff.mp (hsf'.2.1 p hp)
      rw [smul_pair, ((isPure_ofNat k).mem hi).smul_eq σ,
        (mem_fixSubgroup_iff_atomsSubset.mp hσ).2 a ha]
  refine mem_supportedSlice_iff.mpr ⟨mem_zfaInjSeq_iff.mpr ⟨k, hsA⟩,
    isSupportedBy_iff.mpr fun π hπ ↦ ext_of_isSet (hsf'.1.smul π) hsf'.1 fun q ↦ ?_⟩
  rw [mem_smul_iff]
  exact ⟨fun hq ↦ by have hEq := hpFix hπ (π⁻¹ • q) hq; rw [smul_inv_smul] at hEq; rwa [hEq],
    fun hq ↦ by rw [hpFix ((fixSubgroup _ E).inv_mem hπ) q hq]; exact hq⟩

/-- In `basicFraenkelModel U` for infinite `U` and finite `E`, every partition
$\Phi \in \mathrm{Part}_{\mathrm{fin}}(A)_E$ has singleton block $[a]_\Phi = \{a\}$ at every atom
$a \notin E$, proved via the atom transposition $\pi = (a; b)$ for
$b \in U \setminus (E \cup [a]_\Phi)$. -/
theorem zfaPartBlock_eq_singleton_of_mem_supportedSlice [Infinite U] {E : Set U} (hE : E.Finite)
    {Φ : ZFASet.{u} U}
    (hΦ : Φ ∈ supportedSlice (⊤ : Subgroup (Equiv.Perm U)) E
      (zfaPartFinIn (basicFraenkelModel U) (atomsSet U)))
    {a : U} (ha : a ∉ E) :
    zfaPartBlock Φ (atom a) = {atom a} := by
  classical
  obtain ⟨hΦFin, hΦSupp⟩ := mem_supportedSlice_iff.mp hΦ
  rw [basicFraenkelModel_def, mem_zfaPartFinIn_permModel_iff (isNormalIdeal_finIdeal U)] at hΦFin
  obtain ⟨_, hΦPart, hBlkFin⟩ := hΦFin
  set P := zfaPartBlock Φ (atom a)
  have hPMem : P ∈ Φ := hΦPart.partBlock_mem (atom_mem_atomsSet a)
  have haP : atom a ∈ P := hΦPart.mem_partBlock (atom_mem_atomsSet a)
  by_contra hne
  have hexOther : ∃ z ∈ P, z ≠ atom a := by
    by_contra hall; push Not at hall
    exact hne (ext_of_isSet (hΦPart.block_isSet hPMem) (isSet_singleton _) fun z ↦
      ⟨fun hz ↦ mem_singleton_iff.mpr (hall z hz), fun hz ↦ mem_singleton_iff.mp hz ▸ haP⟩)
  obtain ⟨z, hzP, hza⟩ := hexOther
  obtain ⟨c, rfl⟩ := mem_atomsSet_iff.mp (hΦPart.subset hPMem z hzP)
  have hca : c ≠ a := fun hEq ↦ hza (congrArg atom hEq)
  have hUFin : (E ∪ {u : U | atom u ∈ P}).Finite :=
    hE.union ((isZFAFinite_iff_finite.mp (hBlkFin P hPMem)).2.preimage atom_injective.injOn)
  obtain ⟨b, ⟨_, hbNot⟩⟩ := (Set.infinite_univ.sdiff hUFin).nonempty
  have hbE : b ∉ E := fun h ↦ hbNot (Or.inl h)
  have hbP : atom b ∉ P := fun h ↦ hbNot (Or.inr h)
  let π : Equiv.Perm U := Equiv.swap a b
  have hπFix : π ∈ fixSubgroup (⊤ : Subgroup (Equiv.Perm U)) E :=
    mem_fixSubgroup_iff.mpr ⟨Subgroup.mem_top _, fun u huE ↦
      Equiv.swap_apply_of_ne_of_ne (fun h ↦ ha (h ▸ huE)) (fun h ↦ hbE (h ▸ huE))⟩
  have hπPMem : π • P ∈ Φ := (hΦSupp.smul_eq hπFix) ▸ smul_mem_smul_iff.mpr hPMem
  have hcFix : π • atom c = atom c := by
    rw [smul_atom]
    exact congrArg atom (Equiv.swap_apply_of_ne_of_ne hca (fun hEq ↦ hbP (hEq ▸ hzP)))
  have hPEq : π • P = P :=
    hΦPart.eq_of_mem hπPMem hPMem (hcFix ▸ smul_mem_smul_iff.mpr hzP) hzP
  have hm : π • atom a ∈ π • P := smul_mem_smul_iff.mpr haP
  rw [hPEq, smul_atom, Equiv.swap_apply_left] at hm
  exact hbP hm

/-- For infinite `U`, finite `E : Set U`, and $\Phi \in \mathrm{Part}_{\mathrm{fin}}(A)_E$, every
singleton outside `atomsSubset E` belongs to $\Phi$ (`[A \setminus E]^1 \subseteq \Phi`). -/
theorem zfaSingletons_sdiff_subset_of_mem_supportedSlice [Infinite U] {E : Set U} (hE : E.Finite)
    {Φ : ZFASet.{u} U}
    (hΦ : Φ ∈ supportedSlice (⊤ : Subgroup (Equiv.Perm U)) E
      (zfaPartFinIn (basicFraenkelModel U) (atomsSet U)))
    {s : ZFASet.{u} U} (hs : s ∈ zfaSingletons (atomsSet U \ atomsSubset E)) :
    s ∈ Φ := by
  obtain ⟨x, hx, rfl⟩ := mem_zfaSingletons_iff.mp hs
  obtain ⟨hxA, hxE⟩ := mem_sdiff_iff.mp hx
  obtain ⟨a, rfl⟩ := mem_atomsSet_iff.mp hxA
  have hΦFin := (mem_supportedSlice_iff.mp hΦ).1
  rw [basicFraenkelModel_def, mem_zfaPartFinIn_permModel_iff (isNormalIdeal_finIdeal U)] at hΦFin
  rw [← zfaPartBlock_eq_singleton_of_mem_supportedSlice hE hΦ
    (fun h ↦ hxE (atom_mem_atomsSubset_iff.mpr h))]
  exact hΦFin.2.1.partBlock_mem (atom_mem_atomsSet a)

/-- Every $\Phi \in \mathrm{Part}_{\mathrm{fin}}(A)_E$ restricts to
$Y_\Phi = \{P \in \Phi \mid P \subseteq E\} \in \mathrm{Part}(E)$ and decomposes as
$\Phi = Y_\Phi \cup [A \setminus E]^1$. -/
theorem eq_union_zfaSingletons_of_mem_supportedSlice [Infinite U] {E : Set U} (hE : E.Finite)
    {Φ : ZFASet.{u} U}
    (hΦ : Φ ∈ supportedSlice (⊤ : Subgroup (Equiv.Perm U)) E
      (zfaPartFinIn (basicFraenkelModel U) (atomsSet U))) :
    sep Φ (fun P ↦ ∀ z ∈ P, z ∈ atomsSubset E) ∈
        zfaPartIn (basicFraenkelModel U) (atomsSubset E) ∧
      Φ = sep Φ (fun P ↦ ∀ z ∈ P, z ∈ atomsSubset E) ∪
        zfaSingletons (atomsSet U \ atomsSubset E) := by
  have hΦFin := (mem_supportedSlice_iff.mp hΦ).1
  rw [basicFraenkelModel_def, mem_zfaPartFinIn_permModel_iff (isNormalIdeal_finIdeal U)] at hΦFin
  obtain ⟨_, hΦPart, _⟩ := hΦFin
  set Y := sep Φ fun P ↦ ∀ z ∈ P, z ∈ atomsSubset E
  have hOutSingleton : ∀ {P a}, P ∈ Φ → atom a ∈ P → a ∉ E → P = {atom a} :=
    fun hPMem haP haE ↦ (hΦPart.partBlock_eq_of_mem hPMem haP).symm.trans
      (zfaPartBlock_eq_singleton_of_mem_supportedSlice hE hΦ haE)
  have hYPart : IsZFASetPartition (atomsSubset E) Y := by
    refine ⟨isSet_sep _ _, fun P hP ↦ ?_,
      ext_of_isSet (isSet_sUnion Y) (isSet_atomsSubset E) fun z ↦ ?_,
      fun P₁ h₁ P₂ h₂ z hz₁ hz₂ ↦
        hΦPart.eq_of_mem (mem_sep_iff.mp h₁).1 (mem_sep_iff.mp h₂).1 hz₁ hz₂⟩
    · obtain ⟨hPΦ, hPE⟩ := mem_sep_iff.mp hP
      exact ⟨hΦPart.block_isSet hPΦ, hΦPart.ne_empty hPΦ, hPE⟩
    · rw [mem_sUnion_iff]
      refine ⟨fun ⟨P, hPY, hzP⟩ ↦ (mem_sep_iff.mp hPY).2 z hzP, fun hzE ↦ ?_⟩
      obtain ⟨e, heE, rfl⟩ := mem_atomsSubset_iff.mp hzE
      obtain ⟨P, hPΦ, heP⟩ := hΦPart.exists_mem (atom_mem_atomsSet e)
      refine ⟨P, mem_sep_iff.mpr ⟨hPΦ, fun w hwP ↦ ?_⟩, heP⟩
      obtain ⟨u, rfl⟩ := mem_atomsSet_iff.mp (hΦPart.subset hPΦ w hwP)
      by_contra huNot
      have huE : u ∉ E := fun h ↦ huNot (atom_mem_atomsSubset_iff.mpr h)
      rw [hOutSingleton hPΦ hwP huE, mem_singleton_iff, atom_inj] at heP
      exact huE (heP ▸ heE)
  have hYMem : Y ∈ zfaPartIn (basicFraenkelModel U) (atomsSubset E) := by
    rw [basicFraenkelModel_def, mem_zfaPartIn_permModel_iff_of_isZFAFinite
      (isNormalIdeal_finIdeal U)
      (atomsSubset_mem_permModel (isNormalIdeal_finIdeal U) (mem_finIdeal_iff.mpr hE))
      (atomsSubset_isZFAFinite_of_finite hE)]
    exact hYPart
  refine ⟨hYMem, ext_of_isSet hΦPart.isSet (isSet_union _ _) fun P ↦ ?_⟩
  rw [mem_union_iff]
  refine ⟨fun hPΦ ↦ ?_, fun h ↦ h.elim (fun hPY ↦ (mem_sep_iff.mp hPY).1)
    (zfaSingletons_sdiff_subset_of_mem_supportedSlice hE hΦ)⟩
  by_cases hSub : ∀ z ∈ P, z ∈ atomsSubset E
  · exact Or.inl (mem_sep_iff.mpr ⟨hPΦ, hSub⟩)
  · push Not at hSub
    obtain ⟨z, hzP, hzNot⟩ := hSub
    obtain ⟨a, rfl⟩ := mem_atomsSet_iff.mp (hΦPart.subset hPΦ z hzP)
    refine Or.inr (mem_zfaSingletons_iff.mpr ⟨atom a,
      mem_sdiff_iff.mpr ⟨atom_mem_atomsSet a, hzNot⟩,
      hOutSingleton hPΦ hzP (fun h ↦ hzNot (atom_mem_atomsSubset_iff.mpr h))⟩)

/-- For infinite `U` and finite `E : Set U`, there is an explicit internal ZFA injection from
$\mathrm{Part}_{\mathrm{fin}}(A)_E$ into $\mathrm{Part}(E)$
($|\mathrm{Part}_{\mathrm{fin}}(A)_E| \le |\mathrm{Part}(E)|$). -/
theorem exists_isZFAInjection_supportedSlice_partFin_atomsSubset [Infinite U] {E : Set U}
    (hE : E.Finite) :
    ∃ g : ZFASet.{u} U,
      IsZFAInjection
        (supportedSlice (⊤ : Subgroup (Equiv.Perm U)) E
          (zfaPartFinIn (basicFraenkelModel U) (atomsSet U)))
        (zfaPartIn (basicFraenkelModel U) (atomsSubset E)) g := by
  refine ⟨zfaFunGraph
    (supportedSlice (⊤ : Subgroup (Equiv.Perm U)) E
      (zfaPartFinIn (basicFraenkelModel U) (atomsSet U)))
    (fun Φ ↦ sep Φ fun P ↦ ∀ z ∈ P, z ∈ atomsSubset E),
    isZFAInjection_zfaFunGraph
      (fun _ hΦ ↦ (eq_union_zfaSingletons_of_mem_supportedSlice hE hΦ).1)
      fun Φ₁ h₁ Φ₂ h₂ hEq ↦ ?_⟩
  rw [(eq_union_zfaSingletons_of_mem_supportedSlice hE h₁).2,
    (eq_union_zfaSingletons_of_mem_supportedSlice hE h₂).2, hEq]

end FraenkelSliceProof

/-! ### 4. Consistency Result, Independence Corollaries, Witness, and Sharpness -/

section MainResults

/-- In the basic Fraenkel model $\mathcal{V}_{F_0}$ over any infinite atom carrier `U`,
$\mathcal{V}_{F_0} \vDash |\mathrm{seq}^{1\text{-}1}(A)| \not\le |\mathrm{Part}_{\mathrm{fin}}(A)|$.
-/
theorem basicFraenkel_not_zfaCardLEIn_injSeq_partFin {U : Type u} [Infinite U] :
    ¬ ZFACardLEIn (basicFraenkelModel U) (zfaInjSeq (atomsSet U))
        (zfaPartFinIn (basicFraenkelModel U) (atomsSet U)) := by
  rintro ⟨f, hfM, hf⟩
  obtain ⟨E₀, hE₀Mem, hfE₀⟩ := isSymmetric_iff.mp (mem_basicFraenkelModel_iff.mp hfM).1
  let u₀ : U := Classical.arbitrary U
  let E : Set U := Insert.insert u₀ E₀
  have hE : E.Finite := (mem_finIdeal_iff.mp hE₀Mem).insert u₀
  obtain ⟨fE, hfEInj⟩ :=
    restrict_supportedSlice_injSeq_partFin hf (hfE₀.mono (Set.subset_insert u₀ E₀))
  have hIncl : IsZFAInjection (zfaInjSeq (atomsSubset E))
      (supportedSlice (⊤ : Subgroup (Equiv.Perm U)) E (zfaInjSeq (atomsSet U)))
      (zfaId (zfaInjSeq (atomsSubset E))) :=
    isZFAInjection_zfaId_of_subset fun _ hs ↦ zfaInjSeq_atomsSubset_subset_supportedSlice E hs
  obtain ⟨gE, hgEInj⟩ := exists_isZFAInjection_supportedSlice_partFin_atomsSubset hE
  have hComp : IsZFAInjection (zfaInjSeq (atomsSubset E))
      (zfaPartIn (basicFraenkelModel U) (atomsSubset E)) (zfaComp gE (zfaComp fE (zfaId _))) :=
    hgEInj.zfaComp (hfEInj.zfaComp hIncl)
  have hENe : atomsSubset E ≠ ∅ := fun h0 ↦
    notMem_empty (atom u₀) (h0 ▸ atom_mem_atomsSubset_iff.mpr (Set.mem_insert u₀ E₀))
  have hNoInj := (zfaCardLTIn_partIn_injSeq_of_isZFAFinite (isNormalIdeal_finIdeal U)
    (atomsSubset_mem_permModel (isNormalIdeal_finIdeal U) (mem_finIdeal_iff.mpr hE))
    (atomsSubset_isZFAFinite_of_finite hE) hENe).2
  exact hNoInj ⟨_, by rwa [← basicFraenkelModel_def]⟩

/-- In the basic Fraenkel model $\mathcal{V}_{F_0}$ over any infinite atom carrier `U`,
$\mathcal{V}_{F_0} \vDash |\mathrm{seq}^{1\text{-}1}(A)| \not< |\mathrm{Part}_{\mathrm{fin}}(A)|$.
-/
theorem basicFraenkel_not_zfaCardLTIn_injSeq_partFin {U : Type u} [Infinite U] :
    ¬ ZFACardLTIn (basicFraenkelModel U) (zfaInjSeq (atomsSet U))
        (zfaPartFinIn (basicFraenkelModel U) (atomsSet U)) :=
  fun h ↦ basicFraenkel_not_zfaCardLEIn_injSeq_partFin h.zfaCardLEIn

/-- In the basic Fraenkel model $\mathcal{V}_{F_0}$ over any infinite atom carrier `U`,
$\mathcal{V}_{F_0} \vDash |\mathrm{seq}(A)| \not\le |\mathrm{Part}_{\mathrm{fin}}(A)|$. -/
theorem basicFraenkel_not_zfaCardLEIn_seq_partFin {U : Type u} [Infinite U] :
    ¬ ZFACardLEIn (basicFraenkelModel U) (zfaSeq (atomsSet U))
        (zfaPartFinIn (basicFraenkelModel U) (atomsSet U)) := by
  intro hSeqLE
  rw [basicFraenkelModel_def] at hSeqLE
  have hInjLE : ZFACardLEIn (permModel (⊤ : Subgroup (Equiv.Perm U)) (finIdeal U))
      (zfaInjSeq (atomsSet U)) (zfaSeq (atomsSet U)) :=
    zfaCardLEIn_permModel_of_subset (isNormalIdeal_finIdeal U)
      (zfaInjSeq_mem_permModel (isNormalIdeal_finIdeal U)
        (atomsSet_mem_permModel (isNormalIdeal_finIdeal U)))
      fun _ hs ↦ mem_zfaSeq_of_mem_zfaInjSeq hs
  apply basicFraenkel_not_zfaCardLEIn_injSeq_partFin (U := U)
  rw [basicFraenkelModel_def]
  exact hInjLE.trans_permModel (isNormalIdeal_finIdeal U) hSeqLE

/-- In the basic Fraenkel model $\mathcal{V}_{F_0}$ over any infinite atom carrier `U`,
$\mathcal{V}_{F_0} \vDash |\mathrm{seq}(A)| \not< |\mathrm{Part}_{\mathrm{fin}}(A)|$. -/
theorem basicFraenkel_not_zfaCardLTIn_seq_partFin {U : Type u} [Infinite U] :
    ¬ ZFACardLTIn (basicFraenkelModel U) (zfaSeq (atomsSet U))
        (zfaPartFinIn (basicFraenkelModel U) (atomsSet U)) :=
  fun h ↦ basicFraenkel_not_zfaCardLEIn_seq_partFin h.zfaCardLEIn

/-- On the universe-polymorphic denumerable atom set `U = ULift.{u} ℕ` (`Countable` and `Infinite`),
`atomsSet (ULift.{u} ℕ)` lies in `M := basicFraenkelModel (ULift.{u} ℕ)`, is internally infinite
(`IsInfiniteIn M`) yet Dedekind-finite (`IsDedekindFiniteIn M`), has `zfaInjSeq`, `zfaSeq`, and
`zfaPartFinIn M` inside `M`, and violates both `ZFACardLEIn M (zfaInjSeq A) (zfaPartFinIn M A)`
and `ZFACardLTIn M (zfaSeq A) (zfaPartFinIn M A)`. -/
theorem basicFraenkel_denumerable_independence_witness :
    Countable (ULift.{u} ℕ) ∧
      Infinite (ULift.{u} ℕ) ∧
      atomsSet (ULift.{u} ℕ) ∈ basicFraenkelModel (ULift.{u} ℕ) ∧
      IsInfiniteIn (basicFraenkelModel (ULift.{u} ℕ)) (atomsSet (ULift.{u} ℕ)) ∧
      IsDedekindFiniteIn (basicFraenkelModel (ULift.{u} ℕ)) (atomsSet (ULift.{u} ℕ)) ∧
      zfaInjSeq (atomsSet (ULift.{u} ℕ)) ∈ basicFraenkelModel (ULift.{u} ℕ) ∧
      zfaSeq (atomsSet (ULift.{u} ℕ)) ∈ basicFraenkelModel (ULift.{u} ℕ) ∧
      zfaPartFinIn (basicFraenkelModel (ULift.{u} ℕ)) (atomsSet (ULift.{u} ℕ)) ∈
        basicFraenkelModel (ULift.{u} ℕ) ∧
      ¬ ZFACardLEIn (basicFraenkelModel (ULift.{u} ℕ)) (zfaInjSeq (atomsSet (ULift.{u} ℕ)))
          (zfaPartFinIn (basicFraenkelModel (ULift.{u} ℕ)) (atomsSet (ULift.{u} ℕ))) ∧
      ¬ ZFACardLTIn (basicFraenkelModel (ULift.{u} ℕ)) (zfaSeq (atomsSet (ULift.{u} ℕ)))
          (zfaPartFinIn (basicFraenkelModel (ULift.{u} ℕ)) (atomsSet (ULift.{u} ℕ))) := by
  have hA := atomsSet_mem_permModel (isNormalIdeal_finIdeal (ULift.{u} ℕ))
  refine ⟨inferInstance, inferInstance, atomsSet_mem_basicFraenkelModel (ULift.{u} ℕ),
    basicFraenkel_atomsSet_isInfiniteIn, basicFraenkel_atomsSet_isDedekindFiniteIn, ?_, ?_, ?_,
    basicFraenkel_not_zfaCardLEIn_injSeq_partFin, basicFraenkel_not_zfaCardLTIn_seq_partFin⟩
  · rw [basicFraenkelModel_def]; exact zfaInjSeq_mem_permModel (isNormalIdeal_finIdeal _) hA
  · rw [basicFraenkelModel_def]; exact zfaSeq_mem_permModel (isNormalIdeal_finIdeal _) hA
  · rw [basicFraenkelModel_def]; exact zfaPartFinIn_mem_permModel (isNormalIdeal_finIdeal _) hA

/-- When `U` is nonempty and finite, `atomsSet U` is internally finite in `basicFraenkelModel U`
and satisfies the strict inequality $|\mathrm{Part}_{\mathrm{fin}}(A)| <
|\mathrm{seq}^{1\text{-}1}(A)|$ inside `basicFraenkelModel U`. -/
theorem basicFraenkel_zfaCardLTIn_partFin_injSeq_of_finite {U : Type u} [Finite U] [Nonempty U] :
    IsZFAFiniteIn (basicFraenkelModel U) (atomsSet U) ∧
      ZFACardLTIn (basicFraenkelModel U)
        (zfaPartFinIn (basicFraenkelModel U) (atomsSet U)) (zfaInjSeq (atomsSet U)) := by
  have hFinIn : IsZFAFiniteIn (basicFraenkelModel U) (atomsSet U) :=
    basicFraenkel_atomsSet_isZFAFiniteIn_of_finite
  have hFin : IsZFAFinite (atomsSet U) :=
    (isZFAFiniteIn_basicFraenkelModel_iff (atomsSet_mem_basicFraenkelModel U)).mp hFinIn
  obtain ⟨u₀⟩ := ‹Nonempty U›
  have hNe : atomsSet U ≠ ∅ := fun h0 ↦ notMem_empty (atom u₀) (h0 ▸ atom_mem_atomsSet u₀)
  have hA := atomsSet_mem_permModel (isNormalIdeal_finIdeal U)
  refine ⟨hFinIn, ?_⟩
  rw [basicFraenkelModel_def,
    ← zfaPartIn_permModel_eq_zfaPartFinIn_of_isZFAFinite (isNormalIdeal_finIdeal U) hFin]
  exact (zfaCardLTIn_partIn_injSeq_of_isZFAFinite (isNormalIdeal_finIdeal U) hA hFin hNe).1

/-- When `U` is empty, `atomsSet U = ∅` and both `zfaPartFinIn (basicFraenkelModel U) (atomsSet U)`
and `zfaInjSeq (atomsSet U)` equal `{∅}`, so `ZFACardEqIn` holds in `basicFraenkelModel U`,
confirming `[Infinite U]` cannot be omitted when refuting `ZFACardLEIn`. -/
theorem basicFraenkel_zfaCardEqIn_partFin_injSeq_of_isEmpty {U : Type u} [IsEmpty U] :
    ZFACardEqIn (basicFraenkelModel U) (zfaInjSeq (atomsSet U))
      (zfaPartFinIn (basicFraenkelModel U) (atomsSet U)) := by
  have hA0 : atomsSet U = ∅ := eq_empty_of_isSet_of_forall_notMem isSet_atomsSet fun x hx ↦ by
    obtain ⟨u, _⟩ := mem_atomsSet_iff.mp hx; exact IsEmpty.false u
  rw [hA0, zfaInjSeq_empty, basicFraenkelModel_def,
    ← zfaPartIn_permModel_eq_zfaPartFinIn_of_isZFAFinite (isNormalIdeal_finIdeal U)
      isZFAFinite_empty,
    ← ofPure_empty, ← ofPure_partSet_eq_zfaPartIn_permModel (isNormalIdeal_finIdeal U),
    partSet_empty, ofPure_singleton]
  exact ZFACardEqIn.refl_permModel (isNormalIdeal_finIdeal U)
    (singleton_mem_permModel (isNormalIdeal_finIdeal U)
      (ofPure_mem_permModel (isNormalIdeal_finIdeal U) ∅))

end MainResults

end Papers.arxiv_2312_01333
