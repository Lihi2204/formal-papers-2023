module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Anina Gruica, Benjamin Jany, and Alberto Ravagnani, "LRCs: Duality, LP Bounds, and Field Size",
arXiv:2309.03676 (v1), https://arxiv.org/abs/2309.03676. Original paper copyright (c) 2023 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.InformationTheory.LocallyRepairableCode.CadambeMazumdar
public import PaperLib.InformationTheory.LocallyRepairableCode.DualCheckLocality
public import PaperLib.InformationTheory.LocallyRepairableCode.InfoLocality

/-!
# Locally Recoverable Codes: Definitions, Recovery Functions, and Classical Bounds

This module formalizes Section 2 of Gruica, Jany, and Ravagnani,
*"LRCs: Duality, LP Bounds, and Field Size"* (`arXiv:2309.03676v1`), covering:

* Non-degenerate and trivial linear codes, and the dual minimum-distance characterization of
  non-degeneracy.
* Coordinate recovery sets (`IsRecoverySet`, Definition 2.3), monotonicity
  of recovery sets, and equivalence with block/linear code locality (`TauCeti.HasLocality`).
* The `[7, 3, 4]` binary simplex code (`simplexCode`, Example 2.4), its
  dimension, constant nonzero Hamming weight `4`, minimum distance `4`, explicit recovery sets for
  coordinate `0`, minimum locality `2`, and Singleton-optimality (`TauCeti.IsOptimalLRC`).
* Coordinate recovery functions (`IsRecoveryFunction`) and their automatic
  linearity over the base field (Proposition 2.5).
* The Generalized Singleton Bound (Theorem 2.6) and its reduction to the
  classical Singleton bound when `k = r`.
* The optimal dimension function `InformationTheory.optimalCodeDim` and the Cadambe--Mazumdar
  Shortening Bound (Theorem 2.7), together with the derivation of Theorem 2.6
  from Theorem 2.7 and the classical Singleton bound (Remark 2.8(i)).
* Coordinate `(r, δ)`-recovery sets (`IsRDeltaRecoverySet`, Definition 2.9), local recovery of
  `δ - 1` erasures, equivalence with `r`-locality at `δ = 2` for non-degenerate codes, the
  `(r, δ)` Generalized Singleton Bound (Equation (2.3)), and the `(r, δ)` Shortening Bound
  (Equation (2.4)).

## Main declarations

* `Papers.arxiv_2309_03676.IsNondegenerate`, `Papers.arxiv_2309_03676.IsTrivialCode`,
  `Papers.arxiv_2309_03676.isNondegenerate_iff_subcodeSupport_eq_univ`,
  `Papers.arxiv_2309_03676.isNondegenerate_iff_two_le_hammingMinDist_euclideanDual`:
  non-degenerate and trivial linear codes.
* `Papers.arxiv_2309_03676.IsRecoverySet`, `Papers.arxiv_2309_03676.isRecoverySet_mono`,
  `Papers.arxiv_2309_03676.isRecoverySet_iff_forall_eq_zero`,
  `Papers.arxiv_2309_03676.hasLocality_iff_exists_isRecoverySet`: Definition 2.3 recovery sets and
  characterization of `TauCeti.HasLocality`.
* `Papers.arxiv_2309_03676.simplexGeneratorMatrix`, `Papers.arxiv_2309_03676.simplexCode`,
  `Papers.arxiv_2309_03676.finrank_simplexCode`,
  `Papers.arxiv_2309_03676.hammingNorm_eq_four_of_mem_simplexCode`,
  `Papers.arxiv_2309_03676.hammingMinDist_simplexCode`,
  `Papers.arxiv_2309_03676.isNondegenerate_simplexCode`,
  `Papers.arxiv_2309_03676.simplexCode_recoverySets_coord_zero`,
  `Papers.arxiv_2309_03676.hasLocality_simplexCode`,
  `Papers.arxiv_2309_03676.not_hasLocality_simplexCode_one`,
  `Papers.arxiv_2309_03676.isOptimalLRC_simplexCode`: Example 2.4 binary simplex LRC.
* `Papers.arxiv_2309_03676.IsRecoveryFunction`,
  `Papers.arxiv_2309_03676.isLinearMap_of_isRecoveryFunction`,
  `Papers.arxiv_2309_03676.recoveryLinearMap`: Proposition 2.5 linearity of recovery functions.
* `Papers.arxiv_2309_03676.generalized_singleton_bound`,
  `Papers.arxiv_2309_03676.generalized_singleton_bound_add`,
  `Papers.arxiv_2309_03676.generalized_singleton_bound_of_finrank_eq`: Theorem 2.6 Generalized
  Singleton Bound and its `k = r` classical Singleton specialization.
* `Papers.arxiv_2309_03676.optimalCodeDim_le_singleton`,
  `Papers.arxiv_2309_03676.finrank_le_shortening_bound`,
  `Papers.arxiv_2309_03676.finrank_le_iInf_shortening_bound`,
  `Papers.arxiv_2309_03676.generalized_singleton_bound_of_shortening_bound`,
  `Papers.arxiv_2309_03676.rem28_literal_t_fails_simplexCode`: Theorem 2.7 Shortening Bound on
  canonical `InformationTheory.optimalCodeDim` and Remark 2.8(i).
* `Papers.arxiv_2309_03676.IsRDeltaRecoverySet`,
  `Papers.arxiv_2309_03676.hasCoordLocality_iff_exists_isRDeltaRecoverySet`,
  `Papers.arxiv_2309_03676.hasAllSymbolLocality_iff_forall_exists_isRDeltaRecoverySet`,
  `Papers.arxiv_2309_03676.eq_on_of_isRDeltaRecoverySet`,
  `Papers.arxiv_2309_03676.hasAllSymbolLocality_two_iff_hasLocality`,
  `Papers.arxiv_2309_03676.hammingMinDist_le_r_delta_singleton_bound`,
  `Papers.arxiv_2309_03676.finrank_le_r_delta_shortening_bound`,
  `Papers.arxiv_2309_03676.finrank_le_iInf_r_delta_shortening_bound`,
  `Papers.arxiv_2309_03676.singleParityCheckCode3_counterexample_literal_r_delta`: Definition 2.9
  and Equations (2.3)--(2.4).

## Source correspondence

* `GJR.tex`:
  * Section 2 unlabelled definitions (lines 267--283): `IsNondegenerate`, `IsTrivialCode`.
  * Definition 2.3 (`\label{def:locality}`, lines 293--302): `IsRecoverySet`,
    `hasLocality_iff_exists_isRecoverySet`.
  * Example 2.4 (`\label{ex:simplex}`, lines 304--322, 347): `simplexGeneratorMatrix`,
    `simplexCode`, `simplexCode_recoverySets_coord_zero`, `hasLocality_simplexCode`,
    `not_hasLocality_simplexCode_one`, `isOptimalLRC_simplexCode`.
  * Proposition 2.5 (`\label{thm:linearfct}`, lines 324--332): `IsRecoveryFunction`,
    `isLinearMap_of_isRecoveryFunction`, `recoveryLinearMap`.
  * Theorem 2.6 (`\label{thm:single}`, lines 339--347): `generalized_singleton_bound`,
    `generalized_singleton_bound_add`, `generalized_singleton_bound_of_finrank_eq`.
  * Theorem 2.7 (`\label{thm:kopt}`, lines 356--362) and Remark 2.8(i) (`\label{rem:compdraw}`,
    lines 366--370): `optimalCodeDim_le_singleton`, `finrank_le_shortening_bound`,
    `finrank_le_iInf_shortening_bound`, `generalized_singleton_bound_of_shortening_bound`,
    `rem28_literal_t_fails_simplexCode`.
  * Definition 2.9 (`\label{def:rdeltaloc}`, lines 386--399): `IsRDeltaRecoverySet`,
    `eq_on_of_isRDeltaRecoverySet`, `hasAllSymbolLocality_two_iff_hasLocality`,
    `singleParityCheckCode3_counterexample_literal_r_delta`.
  * Equation (2.3) (`\label{eqt:Singlrdelta}`, line 404):
    `hammingMinDist_le_r_delta_singleton_bound`.
  * Equation (2.4) (`\label{eq:rdeltakopt}`, line 409): `finrank_le_r_delta_shortening_bound`,
    `finrank_le_iInf_r_delta_shortening_bound`.

## Formalization Notes

* In Remark 2.8(i) (`\label{rem:compdraw}`, line 369), the text states that setting
  $t = \lceil k / r \rceil$ in Theorem 2.7 and applying the classical Singleton bound to
  $k_{\mathrm{opt}}^{(q)}(n - t(r + 1), d)$ recovers Theorem 2.6. Since
  $r \lceil k / r \rceil \ge k$, the substitution that leaves a positive residual dimension
  $k - r t \ge 1$ and yields
  $k \le r t + (n - t(r + 1) - d + 1) = n - t - d + 1 = n - \lceil k / r \rceil - d + 2$ is
  $t = \lceil k / r \rceil - 1$; see `generalized_singleton_bound_of_shortening_bound` and the
  witness `rem28_literal_t_fails_simplexCode`.
* In Definition 2.9 (`\label{def:rdeltaloc}`, line 390), item 2) writes $|S_i| \le r + \delta$ for
  the punctured recovery set $S_i$ excluding $i$ ($i \notin S_i$), whereas the standard definition
  of $(r, \delta)$-locality (Prakash et al., cited on line 382) bounds the punctured block
  containing $i$ by $|S_i \cup \{i\}| \le r + \delta - 1$, i.e., $|S_i| \le r + \delta - 2$. Only
  with $|S_i| \le r + \delta - 2$ do the paper's subsequent statements hold: that
  $(r, \delta)$-locality coincides with $r$-locality when $\delta = 2$ (line 398) and that the
  $(r, \delta)$ shortening bound (Equation (2.4), line 409) deletes $t(r + \delta - 1)$
  coordinates; see `singleParityCheckCode3_counterexample_literal_r_delta`. We formalize
  `IsRDeltaRecoverySet` with `S.card + 2 ≤ r + δ` (guarding `r + δ < 2`), matching
  `TauCeti.HasCoordLocality`.
-/

public section

open TauCeti InformationTheory
open PaperLib.InformationTheory.Coding (wordSupport mem_wordSupport card_wordSupport)
open scoped Matrix

namespace Papers.arxiv_2309_03676

/-! ### 1. Non-degenerate and Trivial Linear Codes (Section 2, lines 267–283) -/

section BasicDefs

/-- A linear code `C : LinearCode F ι` is **non-degenerate** if for every coordinate `i : ι` there
exists a codeword `x ∈ C` with `x i ≠ 0` (Definition 2.1, line 269). -/
def IsNondegenerate {F ι : Type*} [Semiring F] (C : LinearCode F ι) : Prop :=
  ∀ i : ι, ∃ x ∈ C, x i ≠ 0

/-- Definitional expansion of `IsNondegenerate`. -/
theorem isNondegenerate_def {F ι : Type*} [Semiring F] (C : LinearCode F ι) :
    IsNondegenerate C = ∀ i : ι, ∃ x ∈ C, x i ≠ 0 := by
  rfl

/-- Simp characterization of `IsNondegenerate`. -/
@[simp, grind =]
theorem isNondegenerate_iff {F ι : Type*} [Semiring F] {C : LinearCode F ι} :
    IsNondegenerate C ↔ ∀ i : ι, ∃ x ∈ C, x i ≠ 0 := by
  rfl

/-- A linear code `C` is non-degenerate if and only if its coordinate support `subcodeSupport C` is
the entire index set `Set.univ`. -/
theorem isNondegenerate_iff_subcodeSupport_eq_univ {F ι : Type*} [Semiring F]
    {C : LinearCode F ι} :
    IsNondegenerate C ↔ subcodeSupport C = Set.univ := by
  rw [isNondegenerate_iff, Set.eq_univ_iff_forall]
  simp [mem_subcodeSupport]

/-- If `C` is non-degenerate, then its Euclidean dual `Submodule.euclideanDual C` contains no
codeword of Hamming weight `1`. -/
theorem hammingNorm_ne_one_of_mem_euclideanDual {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]
    {C : LinearCode F ι} (hC : IsNondegenerate C) :
    ∀ x ∈ Submodule.euclideanDual C, hammingNorm x ≠ 1 := by
  classical
  intro x hx hnorm
  rw [← card_wordSupport, Finset.card_eq_one] at hnorm
  obtain ⟨i, hi_supp⟩ := hnorm
  have hxi : x i ≠ 0 := mem_wordSupport.mp (by simp [hi_supp])
  obtain ⟨y, hyC, hyi⟩ := hC i
  have hdot : y ⬝ᵥ x = 0 := (Submodule.mem_euclideanDual.mp hx) y hyC
  have hsum : y ⬝ᵥ x = y i * x i := by
    change ∑ j : ι, y j * x j = y i * x i
    refine Finset.sum_eq_single i (fun j _ hji ↦ ?_) (fun hi ↦ absurd (Finset.mem_univ i) hi)
    have hxj : x j = 0 := by
      by_contra hne
      have hj_mem : j ∈ wordSupport x := mem_wordSupport.mpr hne
      rw [hi_supp, Finset.mem_singleton] at hj_mem
      exact hji hj_mem
    simp [hxj]
  rw [hsum] at hdot
  exact mul_ne_zero hyi hxi hdot

/-- A proper linear code `C ≠ ⊤` is non-degenerate if and only if its Euclidean dual has minimum
Hamming distance at least `2`. -/
theorem isNondegenerate_iff_two_le_hammingMinDist_euclideanDual {F ι : Type*} [Field F]
    [Fintype ι] [DecidableEq F] {C : LinearCode F ι} (hC_top : C ≠ ⊤) :
    IsNondegenerate C ↔ 2 ≤ (Submodule.euclideanDual C : Set (ι → F)).hammingMinDist := by
  classical
  have hdual_ne : (Submodule.euclideanDual C).toAddSubgroup ≠ ⊥ := by
    intro hbot
    apply hC_top
    have hdual_bot : Submodule.euclideanDual C = ⊥ := Submodule.toAddSubgroup_injective hbot
    simpa only [Submodule.euclideanDual_euclideanDual, Submodule.euclideanDual_bot_eq_top] using
      congrArg Submodule.euclideanDual hdual_bot
  have hdist_iff : 2 ≤ (Submodule.euclideanDual C : Set (ι → F)).hammingMinDist ↔
      ∀ x ∈ Submodule.euclideanDual C, x ≠ 0 → 2 ≤ hammingNorm x := by
    simpa only [Submodule.coe_toAddSubgroup, Submodule.mem_toAddSubgroup] using
      Set.le_hammingMinDist_iff_hammingNorm (E := (Submodule.euclideanDual C).toAddSubgroup)
        hdual_ne (d := 2)
  rw [hdist_iff]
  constructor
  · intro hC x hx hx0
    have hne1 := hammingNorm_ne_one_of_mem_euclideanDual hC x hx
    have hpos : 0 < hammingNorm x := hammingNorm_pos_iff.mpr hx0
    omega
  · intro hdist i
    by_contra hnone
    push Not at hnone
    let e_i : ι → F := Pi.single i 1
    have he_mem : e_i ∈ Submodule.euclideanDual C := by
      rw [Submodule.mem_euclideanDual]
      intro y hy
      simp [e_i, hnone y hy]
    have he_ne : e_i ≠ 0 :=
      fun h0 ↦ (one_ne_zero : (1 : F) ≠ 0) (by simpa [e_i] using congrFun h0 i)
    have he_norm : hammingNorm e_i = 1 := by
      rw [← card_wordSupport]
      have hsupp : wordSupport e_i = {i} := by
        ext j
        simp [e_i, Pi.single_apply, eq_comm]
      rw [hsupp, Finset.card_singleton]
    have h2 : 2 ≤ hammingNorm e_i := hdist e_i he_mem he_ne
    omega

/-- A linear code `C : LinearCode F ι` is **trivial** if `C = ⊥` or `C = ⊤`
(Definition 2.1, lines 270–271). -/
def IsTrivialCode {F ι : Type*} [Semiring F] (C : LinearCode F ι) : Prop :=
  C = ⊥ ∨ C = ⊤

/-- Definitional expansion of `IsTrivialCode`. -/
theorem isTrivialCode_def {F ι : Type*} [Semiring F] (C : LinearCode F ι) :
    IsTrivialCode C = (C = ⊥ ∨ C = ⊤) := by
  rfl

/-- Simp characterization of `IsTrivialCode`. -/
@[simp, grind =]
theorem isTrivialCode_iff {F ι : Type*} [Semiring F] {C : LinearCode F ι} :
    IsTrivialCode C ↔ C = ⊥ ∨ C = ⊤ := by
  rfl

/-- A linear code is non-trivial if and only if it is neither `⊥` nor `⊤`. -/
theorem not_isTrivialCode_iff {F ι : Type*} [Semiring F] {C : LinearCode F ι} :
    ¬ IsTrivialCode C ↔ C ≠ ⊥ ∧ C ≠ ⊤ := by
  rw [isTrivialCode_iff, not_or]

end BasicDefs

/-! ### 2. Recovery Sets and Locality (Definition 2.3) -/

section RecoverySet

/-- A finite coordinate set `S : Finset ι` is a **recovery set** for coordinate `i : ι` of a linear
code `C : LinearCode F ι` if `i ∉ S` and any two codewords `x, y ∈ C` agreeing on `S` also agree at
`i` (Definition 2.3, lines 293–300). -/
def IsRecoverySet {F ι : Type*} [Semiring F] (C : LinearCode F ι) (i : ι) (S : Finset ι) : Prop :=
  i ∉ S ∧ ∀ ⦃x y : ι → F⦄, x ∈ C → y ∈ C → (∀ j ∈ S, x j = y j) → x i = y i

/-- Definitional expansion of `IsRecoverySet`. -/
theorem isRecoverySet_def {F ι : Type*} [Semiring F] (C : LinearCode F ι) (i : ι) (S : Finset ι) :
    IsRecoverySet C i S =
      (i ∉ S ∧ ∀ ⦃x y : ι → F⦄, x ∈ C → y ∈ C → (∀ j ∈ S, x j = y j) → x i = y i) := by
  rfl

/-- Simp characterization of `IsRecoverySet`. -/
@[simp, grind =]
theorem isRecoverySet_iff {F ι : Type*} [Semiring F] {C : LinearCode F ι} {i : ι}
    {S : Finset ι} :
    IsRecoverySet C i S ↔
      i ∉ S ∧ ∀ ⦃x y : ι → F⦄, x ∈ C → y ∈ C → (∀ j ∈ S, x j = y j) → x i = y i := by
  rfl

/-- Any superset `S' ⊇ S` avoiding `i` of a recovery set `S` for `i` is also a recovery set for `i`
(Example 2.4, line 320). -/
theorem isRecoverySet_mono {F ι : Type*} [Semiring F] {C : LinearCode F ι} {i : ι}
    {S S' : Finset ι} (hS : IsRecoverySet C i S) (hsub : S ⊆ S') (hi : i ∉ S') :
    IsRecoverySet C i S' := by
  rw [isRecoverySet_iff] at hS ⊢
  exact ⟨hi, fun _ _ hx hy hxy ↦ hS.2 hx hy fun j hj ↦ hxy j (hsub hj)⟩

/-- Over a ring, `S` is a recovery set for `i` in `C` if and only if `i ∉ S` and every codeword
`x ∈ C` vanishing on `S` vanishes at `i`. -/
theorem isRecoverySet_iff_forall_eq_zero {F ι : Type*} [Ring F] {C : LinearCode F ι} {i : ι}
    {S : Finset ι} :
    IsRecoverySet C i S ↔ i ∉ S ∧ ∀ x ∈ C, (∀ j ∈ S, x j = 0) → x i = 0 := by
  rw [isRecoverySet_iff]
  refine and_congr_right fun _ ↦ ⟨fun h x hx hx0 ↦ ?_, fun h x y hx hy hxy ↦ ?_⟩
  · simpa using h hx C.zero_mem fun j hj ↦ by simp [hx0 j hj]
  · have hz := h (x - y) (C.sub_mem hx hy) fun j hj ↦ sub_eq_zero.mpr (hxy j hj)
    exact sub_eq_zero.mp hz

/-- A linear code `C` has locality `r` (`HasLocality (C : Set (ι → F)) r`) if and only if every
coordinate `i : ι` admits a recovery set `S` of cardinality at most `r` (Definition 2.3). -/
theorem hasLocality_iff_exists_isRecoverySet {F ι : Type*} [Semiring F] (C : LinearCode F ι)
    (r : ℕ) :
    HasLocality (C : Set (ι → F)) r ↔
      ∀ i : ι, ∃ S : Finset ι, S.card ≤ r ∧ IsRecoverySet C i S := by
  rw [hasLocality_iff_forall_eq_of_eq_on]
  refine forall_congr' fun i ↦ exists_congr fun S ↦ ?_
  simp only [isRecoverySet_iff, SetLike.mem_coe, and_left_comm]

end RecoverySet

/-! ### 3. The Binary `[7, 3, 4]` Simplex Code (Example 2.4) -/

section SimplexCode

/-- The `3 × 7` generator matrix of the binary simplex code of dimension `3` (Example 2.4,
lines 307–311). -/
def simplexGeneratorMatrix : Matrix (Fin 3) (Fin 7) (ZMod 2) :=
  Matrix.of ![![1, 0, 0, 1, 0, 1, 1], ![0, 1, 0, 1, 1, 0, 1], ![0, 0, 1, 0, 1, 1, 1]]

/-- Definitional expansion of `simplexGeneratorMatrix`. -/
theorem simplexGeneratorMatrix_def :
    simplexGeneratorMatrix =
      Matrix.of ![![1, 0, 0, 1, 0, 1, 1], ![0, 1, 0, 1, 1, 0, 1], ![0, 0, 1, 0, 1, 1, 1]] := by
  rfl

/-- The binary `[7, 3, 4]` simplex code generated by `simplexGeneratorMatrix` (Example 2.4,
lines 305–314). -/
noncomputable def simplexCode : LinearCode (ZMod 2) (Fin 7) :=
  simplexGeneratorMatrix.generatedBy

/-- Definitional expansion of `simplexCode`. -/
theorem simplexCode_def :
    simplexCode = simplexGeneratorMatrix.generatedBy := by
  rfl

/-- Membership in `simplexCode` via message vectors `u : Fin 3 → ZMod 2`. -/
theorem mem_simplexCode_iff {x : Fin 7 → ZMod 2} :
    x ∈ simplexCode ↔ ∃ u : Fin 3 → ZMod 2, u ᵥ* simplexGeneratorMatrix = x := by
  rw [simplexCode_def, Matrix.mem_generatedBy_iff]

/-- Encoding by `simplexGeneratorMatrix` is injective on `Fin 3 → ZMod 2`. -/
theorem vecMul_simplexGeneratorMatrix_injective :
    Function.Injective (fun u : Fin 3 → ZMod 2 ↦ u ᵥ* simplexGeneratorMatrix) := by
  decide

/-- The binary simplex code `simplexCode` has dimension `3`. -/
theorem finrank_simplexCode :
    Module.finrank (ZMod 2) simplexCode = 3 := by
  rw [simplexCode_def, Matrix.generatedBy_def,
    LinearMap.finrank_range_of_inj vecMul_simplexGeneratorMatrix_injective,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- Every nonzero codeword of `simplexCode` has Hamming weight `4`. -/
theorem hammingNorm_eq_four_of_mem_simplexCode :
    ∀ x ∈ simplexCode, x ≠ 0 → hammingNorm x = 4 := by
  intro x hx hx0
  rcases mem_simplexCode_iff.mp hx with ⟨u, rfl⟩
  have hu0 : u ≠ 0 := fun h ↦ hx0 (by simp [h])
  clear hx hx0
  revert u hu0
  decide

/-- The binary simplex code `simplexCode` is nonzero. -/
theorem simplexCode_ne_bot :
    simplexCode ≠ ⊥ := by
  intro hbot
  have hdim := finrank_simplexCode
  rw [hbot, finrank_bot] at hdim
  omega

/-- The binary simplex code `simplexCode` has minimum Hamming distance `4`. -/
theorem hammingMinDist_simplexCode :
    (simplexCode : Set (Fin 7 → ZMod 2)).hammingMinDist = 4 := by
  have hadd_ne : simplexCode.toAddSubgroup ≠ ⊥ := fun h ↦
    simplexCode_ne_bot (Submodule.toAddSubgroup_injective h)
  obtain ⟨x, hx, hx0, hxd⟩ := Set.exists_hammingNorm_eq_hammingMinDist hadd_ne
  exact hxd.symm.trans (hammingNorm_eq_four_of_mem_simplexCode x hx hx0)

/-- The binary simplex code `simplexCode` is non-degenerate. -/
theorem isNondegenerate_simplexCode :
    IsNondegenerate simplexCode := by
  rw [isNondegenerate_iff]
  intro i
  simp only [mem_simplexCode_iff, exists_exists_eq_and]
  revert i
  decide

private lemma isRecoverySet_simplexCode_of_decide (i : Fin 7) (S : Finset (Fin 7))
    (h : i ∉ S ∧ ∀ u : Fin 3 → ZMod 2,
      (∀ j ∈ S, (u ᵥ* simplexGeneratorMatrix) j = 0) →
        (u ᵥ* simplexGeneratorMatrix) i = 0) :
    IsRecoverySet simplexCode i S := by
  rw [isRecoverySet_iff_forall_eq_zero]
  refine ⟨h.1, fun x hx hxS ↦ ?_⟩
  rcases mem_simplexCode_iff.mp hx with ⟨u, rfl⟩
  exact h.2 u hxS

/-- The seven recovery sets `{1, 3}, {2, 5}, {4, 6}, {1, 2, 6}, {3, 5, 6}, {2, 3, 4}, {1, 4, 5}`
(0-indexed in `Fin 7`, corresponding to 1-indexed
`{2, 4}, {3, 6}, {5, 7}, {2, 3, 7}, {4, 6, 7}, {3, 4, 5}, {2, 5, 6}` in `{1, …, 7}`) are all
recovery sets for coordinate `0 : Fin 7` in `simplexCode` (Example 2.4, lines 316–319). -/
theorem simplexCode_recoverySets_coord_zero :
    IsRecoverySet simplexCode 0 ({1, 3} : Finset (Fin 7)) ∧
    IsRecoverySet simplexCode 0 ({2, 5} : Finset (Fin 7)) ∧
    IsRecoverySet simplexCode 0 ({4, 6} : Finset (Fin 7)) ∧
    IsRecoverySet simplexCode 0 ({1, 2, 6} : Finset (Fin 7)) ∧
    IsRecoverySet simplexCode 0 ({3, 5, 6} : Finset (Fin 7)) ∧
    IsRecoverySet simplexCode 0 ({2, 3, 4} : Finset (Fin 7)) ∧
    IsRecoverySet simplexCode 0 ({1, 4, 5} : Finset (Fin 7)) :=
  ⟨isRecoverySet_simplexCode_of_decide 0 {1, 3} (by decide),
   isRecoverySet_simplexCode_of_decide 0 {2, 5} (by decide),
   isRecoverySet_simplexCode_of_decide 0 {4, 6} (by decide),
   isRecoverySet_simplexCode_of_decide 0 {1, 2, 6} (by decide),
   isRecoverySet_simplexCode_of_decide 0 {3, 5, 6} (by decide),
   isRecoverySet_simplexCode_of_decide 0 {2, 3, 4} (by decide),
   isRecoverySet_simplexCode_of_decide 0 {1, 4, 5} (by decide)⟩

/-- The binary simplex code `simplexCode` has locality `2` (Example 2.4, line 321). -/
theorem hasLocality_simplexCode :
    HasLocality (simplexCode : Set (Fin 7 → ZMod 2)) 2 := by
  rw [LinearCode.hasLocality_iff_forall_eq_zero]
  intro i
  refine ⟨![{1, 3}, {0, 3}, {1, 4}, {0, 1}, {1, 2}, {0, 2}, {2, 3}] i, ?_⟩
  simp only [mem_simplexCode_iff, forall_exists_index, forall_apply_eq_imp_iff]
  revert i
  decide

/-- The binary simplex code `simplexCode` does not have locality `1`, so its minimum locality is `2`
(Example 2.4, line 321). -/
theorem not_hasLocality_simplexCode_one :
    ¬ HasLocality (simplexCode : Set (Fin 7 → ZMod 2)) 1 := by
  rw [LinearCode.hasLocality_iff_forall_eq_zero]
  intro h
  obtain ⟨I, h0I, hIcard, hzero⟩ := h 0
  have hex : ∃ k : Fin 7, k ≠ 0 ∧ I ⊆ {k} := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hIcard with h0 | h1
    · rw [Finset.card_eq_zero.mp h0]
      exact ⟨1, by decide, Finset.empty_subset _⟩
    · obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp h1
      exact ⟨k, fun hk ↦ h0I (hk ▸ Finset.mem_singleton_self k), Finset.Subset.refl _⟩
  obtain ⟨k, hk0, hIk⟩ := hex
  have hu : ∀ j : Fin 7, j ≠ 0 → ∃ u : Fin 3 → ZMod 2,
      (u ᵥ* simplexGeneratorMatrix) j = 0 ∧ (u ᵥ* simplexGeneratorMatrix) 0 ≠ 0 := by
    decide
  obtain ⟨u, huk, hu0⟩ := hu k hk0
  refine hu0 (hzero (u ᵥ* simplexGeneratorMatrix) (mem_simplexCode_iff.mpr ⟨u, rfl⟩) fun j hj ↦ ?_)
  rw [Finset.mem_singleton.mp (hIk hj)]
  exact huk

/-- The binary `[7, 3, 4]` simplex code `simplexCode` is an optimal LRC with locality `2`
(Section 2, line 347: `k + d + ⌈k / r⌉ = 3 + 4 + ⌈3 / 2⌉ = 9 = 7 + 2`). -/
theorem isOptimalLRC_simplexCode :
    IsOptimalLRC simplexCode 2 := by
  rw [isOptimalLRC_def]
  refine ⟨simplexCode_ne_bot, by decide, hasLocality_simplexCode, ?_⟩
  rw [finrank_simplexCode, hammingMinDist_simplexCode, Fintype.card_fin,
    ceil_rat_div_eq 3 (by decide : 1 ≤ 2)]

end SimplexCode

/-! ### 4. Recovery Functions and Their Linearity (Proposition 2.5) -/

section RecoveryFunction

variable {F ι : Type*} [Field F]

/-- A map `f : puncture C S → F` is a **recovery function** for coordinate `i : ι` from coordinate
subset `S : Set ι` on a linear code `C : LinearCode F ι` if `f (x|_S) = x i` for every codeword
`x ∈ C` (lines 324–326). -/
def IsRecoveryFunction (C : LinearCode F ι) (i : ι) (S : Set ι) (f : puncture C S → F) : Prop :=
  ∀ x ∈ C, ∀ hx : S.domRestrict x ∈ puncture C S, f ⟨S.domRestrict x, hx⟩ = x i

/-- Definitional expansion of `IsRecoveryFunction`. -/
theorem isRecoveryFunction_def (C : LinearCode F ι) (i : ι) (S : Set ι)
    (f : puncture C S → F) :
    IsRecoveryFunction C i S f =
      ∀ x ∈ C, ∀ hx : S.domRestrict x ∈ puncture C S, f ⟨S.domRestrict x, hx⟩ = x i := by
  rfl

/-- Simp characterization of `IsRecoveryFunction`. -/
@[simp, grind =]
theorem isRecoveryFunction_iff {C : LinearCode F ι} {i : ι} {S : Set ι}
    {f : puncture C S → F} :
    IsRecoveryFunction C i S f ↔
      ∀ x ∈ C, ∀ hx : S.domRestrict x ∈ puncture C S, f ⟨S.domRestrict x, hx⟩ = x i := by
  rfl

/-- **Proposition 2.5**: Every recovery function
`f : puncture C S → F` for a coordinate `i` of a linear code `C : LinearCode F ι` is an `F`-linear
map. -/
theorem isLinearMap_of_isRecoveryFunction {C : LinearCode F ι} {i : ι} {S : Set ι}
    {f : puncture C S → F} (hf : IsRecoveryFunction C i S f) :
    IsLinearMap F f := by
  rw [isRecoveryFunction_iff] at hf
  refine ⟨fun u v ↦ ?_, fun c u ↦ ?_⟩
  · obtain ⟨x, hxC, hxu⟩ := mem_puncture.mp u.2
    obtain ⟨y, hyC, hyv⟩ := mem_puncture.mp v.2
    have hxu' : S.domRestrict x = u.1 := funext hxu
    have hyv' : S.domRestrict y = v.1 := funext hyv
    have hxymem : S.domRestrict (x + y) ∈ puncture C S := by
      convert (u + v).2 using 1
      ext j
      exact congrArg₂ (· + ·) (hxu j) (hyv j)
    have h1 := hf (x + y) (C.add_mem hxC hyC) hxymem
    have h2 := hf x hxC (hxu' ▸ u.2)
    have h3 := hf y hyC (hyv' ▸ v.2)
    have heq_uv : (⟨S.domRestrict (x + y), hxymem⟩ : puncture C S) = u + v := by
      ext j
      exact congrArg₂ (· + ·) (hxu j) (hyv j)
    have heq_u : (⟨S.domRestrict x, hxu' ▸ u.2⟩ : puncture C S) = u :=
      Subtype.ext hxu'
    have heq_v : (⟨S.domRestrict y, hyv' ▸ v.2⟩ : puncture C S) = v :=
      Subtype.ext hyv'
    rw [heq_uv] at h1
    rw [heq_u] at h2
    rw [heq_v] at h3
    rw [h1, Pi.add_apply, h2, h3]
  · obtain ⟨x, hxC, hxu⟩ := mem_puncture.mp u.2
    have hxu' : S.domRestrict x = u.1 := funext hxu
    have hcxmem : S.domRestrict (c • x) ∈ puncture C S := by
      convert (c • u).2 using 1
      ext j
      exact congrArg (c • ·) (hxu j)
    have h1 := hf (c • x) (C.smul_mem c hxC) hcxmem
    have h2 := hf x hxC (hxu' ▸ u.2)
    have heq_cu : (⟨S.domRestrict (c • x), hcxmem⟩ : puncture C S) = c • u := by
      ext j
      exact congrArg (c • ·) (hxu j)
    have heq_u : (⟨S.domRestrict x, hxu' ▸ u.2⟩ : puncture C S) = u :=
      Subtype.ext hxu'
    rw [heq_cu] at h1
    rw [heq_u] at h2
    rw [h1, Pi.smul_apply, h2]

/-- Bundled `F`-linear recovery map `puncture C (S : Set ι) →ₗ[F] F` associated to a recovery set
`S : Finset ι` for coordinate `i` of `C`. -/
noncomputable def recoveryLinearMap {C : LinearCode F ι} {i : ι} {S : Finset ι}
    (hS : IsRecoverySet C i S) :
    puncture C (S : Set ι) →ₗ[F] F where
  toFun u := (Classical.choose (mem_puncture.mp u.2)) i
  map_add' u v := by
    rw [isRecoverySet_iff] at hS
    let x := Classical.choose (mem_puncture.mp u.2)
    have hx : x ∈ C ∧ ∀ j : ↥(S : Set ι), x j = u.1 j :=
      Classical.choose_spec (mem_puncture.mp u.2)
    let y := Classical.choose (mem_puncture.mp v.2)
    have hy : y ∈ C ∧ ∀ j : ↥(S : Set ι), y j = v.1 j :=
      Classical.choose_spec (mem_puncture.mp v.2)
    let z := Classical.choose (mem_puncture.mp (u + v).2)
    have hz : z ∈ C ∧ ∀ j : ↥(S : Set ι), z j = (u + v).1 j :=
      Classical.choose_spec (mem_puncture.mp (u + v).2)
    change z i = x i + y i
    exact hS.2 hz.1 (C.add_mem hx.1 hy.1) fun j hj ↦ by
      have h1 := hz.2 ⟨j, hj⟩
      have h2 := hx.2 ⟨j, hj⟩
      have h3 := hy.2 ⟨j, hj⟩
      exact h1.trans (congrArg₂ (· + ·) h2.symm h3.symm)
  map_smul' c u := by
    rw [isRecoverySet_iff] at hS
    let x := Classical.choose (mem_puncture.mp u.2)
    have hx : x ∈ C ∧ ∀ j : ↥(S : Set ι), x j = u.1 j :=
      Classical.choose_spec (mem_puncture.mp u.2)
    let z := Classical.choose (mem_puncture.mp (c • u).2)
    have hz : z ∈ C ∧ ∀ j : ↥(S : Set ι), z j = (c • u).1 j :=
      Classical.choose_spec (mem_puncture.mp (c • u).2)
    change z i = c • x i
    exact hS.2 hz.1 (C.smul_mem c hx.1) fun j hj ↦ by
      have h1 := hz.2 ⟨j, hj⟩
      have h2 := hx.2 ⟨j, hj⟩
      exact h1.trans (congrArg (c • ·) h2.symm)

/-- Evaluating `recoveryLinearMap hS` on the projection of any codeword `x ∈ C` recovers `x i`. -/
@[grind =]
theorem recoveryLinearMap_apply {C : LinearCode F ι} {i : ι} {S : Finset ι}
    (hS : IsRecoverySet C i S) (x : ι → F) (hx : x ∈ C)
    (hxS : (S : Set ι).domRestrict x ∈ puncture C (S : Set ι)) :
    recoveryLinearMap hS ⟨(S : Set ι).domRestrict x, hxS⟩ = x i := by
  rw [isRecoverySet_iff] at hS
  let y := Classical.choose (mem_puncture.mp hxS)
  have hy : y ∈ C ∧ ∀ j : ↥(S : Set ι), y j = ((S : Set ι).domRestrict x) j :=
    Classical.choose_spec (mem_puncture.mp hxS)
  exact hS.2 hy.1 hx fun j hj ↦ hy.2 ⟨j, hj⟩

/-- `recoveryLinearMap hS` satisfies `IsRecoveryFunction C i (S : Set ι)`. -/
theorem isRecoveryFunction_recoveryLinearMap {C : LinearCode F ι} {i : ι} {S : Finset ι}
    (hS : IsRecoverySet C i S) :
    IsRecoveryFunction C i (S : Set ι) (recoveryLinearMap hS) := by
  rw [isRecoveryFunction_iff]
  exact fun x hx hxS ↦ recoveryLinearMap_apply hS x hx hxS

end RecoveryFunction

/-! ### 5. The Generalized Singleton Bound (Theorem 2.6) -/

section GeneralizedSingletonBound

variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]

/-- **Theorem 2.6 (`\label{thm:single}`, Generalized Singleton Bound)**: For any nonzero linear code
`C : LinearCode F ι` with locality `r ≥ 1`, dimension `k = Module.finrank F C`, and minimum distance
`d = (C : Set (ι → F)).hammingMinDist`,
$$k + \left\lceil \frac{k}{r} \right\rceil \le n - d + 2.$$ -/
theorem generalized_singleton_bound {C : LinearCode F ι} (hC : C ≠ ⊥) {r : ℕ} (hr : 1 ≤ r)
    (hloc : HasLocality (C : Set (ι → F)) r) :
    Module.finrank F C + ⌈(Module.finrank F C : ℚ) / (r : ℚ)⌉₊ ≤
      Fintype.card ι - (C : Set (ι → F)).hammingMinDist + 2 := by
  have hmain := hammingMinDist_add_finrank_add_ceil_le hC hr hloc
  have hd_le : (C : Set (ι → F)).hammingMinDist ≤ Fintype.card ι := Set.hammingMinDist_le_card
  omega

/-- Additive form of **Theorem 2.6**:
`k + ⌈k / r⌉₊ + d ≤ n + 2`. -/
theorem generalized_singleton_bound_add {C : LinearCode F ι} (hC : C ≠ ⊥) {r : ℕ} (hr : 1 ≤ r)
    (hloc : HasLocality (C : Set (ι → F)) r) :
    Module.finrank F C + ⌈(Module.finrank F C : ℚ) / (r : ℚ)⌉₊ +
      (C : Set (ι → F)).hammingMinDist ≤ Fintype.card ι + 2 := by
  have hmain := hammingMinDist_add_finrank_add_ceil_le hC hr hloc
  omega

/-- When `Module.finrank F C = r` and `1 ≤ r`, the ceiling term `⌈k / r⌉₊` equals `1` and the
Generalized Singleton Bound of Theorem 2.6 reduces to the classical Singleton bound
`d(C) ≤ n - k + 1` (line 347). -/
theorem generalized_singleton_bound_of_finrank_eq {C : LinearCode F ι} {r : ℕ} (hr : 1 ≤ r)
    (hkr : Module.finrank F C = r) (hloc : HasLocality (C : Set (ι → F)) r) :
    ⌈(Module.finrank F C : ℚ) / (r : ℚ)⌉₊ = 1 ∧
      (C : Set (ι → F)).hammingMinDist ≤ Fintype.card ι - Module.finrank F C + 1 := by
  have hC : C ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hkr
    omega
  have hceil : ⌈(Module.finrank F C : ℚ) / (r : ℚ)⌉₊ = 1 := by
    rw [hkr, ceil_rat_div_eq r hr]
    have h1 : r + r - 1 = (r - 1) + r := by omega
    rw [h1, Nat.add_div_right _ (by omega : 0 < r), Nat.div_eq_of_lt (by omega : r - 1 < r)]
  have hbound := generalized_singleton_bound_add hC hr hloc
  have hk_le : Module.finrank F C ≤ Fintype.card ι := by
    simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
  refine ⟨hceil, ?_⟩
  omega

end GeneralizedSingletonBound

/-! ### 6. The Shortening Bound and `(r, δ)`-LRCs (Theorem 2.7, Definition 2.9, Eqs. (2.3)–(2.4)) -/

section ShorteningAndRDelta

/-- Classical Singleton upper bound on `InformationTheory.optimalCodeDim`: for any `m, d : ℕ`,
`optimalCodeDim F m d ≤ m - d + 1`. -/
theorem optimalCodeDim_le_singleton (F : Type*) [Field F] [DecidableEq F] (m d : ℕ) :
    optimalCodeDim F m d ≤ m - d + 1 := by
  refine optimalCodeDim_le_of_forall fun D hD ↦ ?_
  by_cases hbot : D = ⊥
  · subst hbot
    simp
  · have hsing := finrank_add_hammingMinDist_le_card_add_one hbot
    rw [Fintype.card_fin] at hsing
    omega

variable {F ι : Type*} [Field F]

/-- Key rank-drop lemma for shortening: if `U ⊆ W ⊆ U'` and every codeword in `C` vanishing on `W`
also vanishes on `U'`, then shortening to `(U : Set ι)ᶜ` exceeds shortening to `(U' : Set ι)ᶜ` in
dimension by at most `(W \ U).card`. -/
private lemma finrank_shorten_compl_le_of_vanish [Finite ι] [DecidableEq ι]
    {C : LinearCode F ι} {U W U' : Finset ι} (_hUW : U ⊆ W)
    (hvan : ∀ x ∈ C, (∀ j ∈ W, x j = 0) → ∀ i ∈ U', x i = 0) :
    Module.finrank F (shorten C (U : Set ι)ᶜ) ≤
      Module.finrank F (shorten C (U' : Set ι)ᶜ) + (W \ U).card := by
  let _ := Fintype.ofFinite ι
  let KU : LinearCode F ι := C ⊓ Submodule.pi (U : Set ι) fun _ ↦ (⊥ : Submodule F F)
  let KW : LinearCode F ι := C ⊓ Submodule.pi (W : Set ι) fun _ ↦ (⊥ : Submodule F F)
  let KU' : LinearCode F ι := C ⊓ Submodule.pi (U' : Set ι) fun _ ↦ (⊥ : Submodule F F)
  have hdimU : Module.finrank F (shorten C (U : Set ι)ᶜ) = Module.finrank F KU := by
    rw [finrank_shorten_eq, compl_compl]
  have hdimU' : Module.finrank F (shorten C (U' : Set ι)ᶜ) = Module.finrank F KU' := by
    rw [finrank_shorten_eq, compl_compl]
  have hKW_le_KU' : KW ≤ KU' := by
    intro x hx
    refine ⟨hx.1, Submodule.mem_pi.mpr fun i hiU' ↦ ?_⟩
    rw [Submodule.mem_bot]
    exact hvan x hx.1
      (fun j hjW ↦ (Submodule.mem_bot F).mp (Submodule.mem_pi.mp hx.2 j hjW)) i hiU'
  let φ : KU →ₗ[F] (↥(W \ U : Finset ι) → F) :=
    (LinearMap.funLeft F F (Subtype.val : ↥(W \ U : Finset ι) → ι)).comp KU.subtype
  have hker_le : (LinearMap.ker φ).map KU.subtype ≤ KW := by
    rintro _ ⟨x, hx_ker, rfl⟩
    refine ⟨x.2.1, Submodule.mem_pi.mpr fun j hjW ↦ ?_⟩
    rw [Submodule.mem_bot]
    by_cases hjU : j ∈ U
    · exact (Submodule.mem_bot F).mp (Submodule.mem_pi.mp x.2.2 j hjU)
    · have hjWU : j ∈ W \ U := Finset.mem_sdiff.mpr ⟨hjW, hjU⟩
      exact congrFun (LinearMap.mem_ker.mp hx_ker) ⟨j, hjWU⟩
  have hker_dim : Module.finrank F (LinearMap.ker φ) ≤ Module.finrank F KU' := by
    rw [← Submodule.finrank_map_subtype_eq KU (LinearMap.ker φ)]
    exact Submodule.finrank_mono (hker_le.trans hKW_le_KU')
  have hrn := φ.finrank_range_add_finrank_ker
  have hrange_dim : Module.finrank F (LinearMap.range φ) ≤ (W \ U).card := by
    refine (Submodule.finrank_le (LinearMap.range φ)).trans ?_
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  rw [hdimU, hdimU']
  omega

/-- **Theorem 2.7 (`\label{thm:kopt}`, Shortening Bound, pointwise form)**: For any linear code
`C : LinearCode F ι` with locality `r`, dimension `k = Module.finrank F C`, and minimum distance
`d = (C : Set (ι → F)).hammingMinDist`, and for every `t : ℕ`,
$$k \le r t + k_{\mathrm{opt}}^{(q)}(n - t(r + 1), d).$$ -/
theorem finrank_le_shortening_bound [Fintype ι] [DecidableEq F]
    {C : LinearCode F ι} {r : ℕ} (hloc : HasLocality (C : Set (ι → F)) r) (t : ℕ) :
    Module.finrank F C ≤
      r * t +
        optimalCodeDim F (Fintype.card ι - t * (r + 1)) (C : Set (ι → F)).hammingMinDist := by
  classical
  have hloc0 := (LinearCode.hasLocality_iff_forall_eq_zero C r).mp hloc
  have hstep : ∀ m : ℕ, ∃ U : Finset ι,
      U.card = min (Fintype.card ι) (m * (r + 1)) ∧
        Module.finrank F C ≤ r * m + Module.finrank F (shorten C (U : Set ι)ᶜ) := by
    intro m
    induction m with
    | zero =>
      refine ⟨∅, by simp, ?_⟩
      have hdim := finrank_shorten_add_finrank_puncture_compl C (↑(∅ : Finset ι) : Set ι)ᶜ
      have hp0 : Module.finrank F (puncture C (↑(∅ : Finset ι) : Set ι)ᶜᶜ) = 0 := by
        have : IsEmpty ↥((↑(∅ : Finset ι) : Set ι)ᶜᶜ) := by simp
        exact Module.finrank_zero_of_subsingleton
      omega
    | succ m ih =>
      obtain ⟨U, hUcard, hUdim⟩ := ih
      by_cases hfull : U.card = Fintype.card ι
      · refine ⟨U, ?_, ?_⟩
        · have hle : Fintype.card ι ≤ m * (r + 1) := by omega
          have hle' : Fintype.card ι ≤ (m + 1) * (r + 1) :=
            hle.trans (Nat.mul_le_mul_right (r + 1) (Nat.le_succ m))
          rw [hfull, Nat.min_eq_left hle']
        · have hrm : r * m ≤ r * (m + 1) := Nat.mul_le_mul_left r (Nat.le_succ m)
          omega
      · have hU_eq : U.card = m * (r + 1) := by omega
        have hU_ne : U ≠ Finset.univ := fun h ↦ hfull (by rw [h, Finset.card_univ])
        obtain ⟨i, -, hiU⟩ : ∃ i ∈ (Finset.univ : Finset ι), i ∉ U :=
          Finset.not_subset.mp fun h ↦
            hU_ne (Finset.eq_univ_of_forall fun x ↦ h (Finset.mem_univ x))
        obtain ⟨S, hiS, hScard, hrep⟩ := hloc0 i
        let U₁ : Finset ι := insert i (U ∪ S)
        have hiUS : i ∉ U ∪ S := Finset.notMem_union.mpr ⟨hiU, hiS⟩
        have hU₁_le : U₁.card ≤ (m + 1) * (r + 1) := by
          rw [Finset.card_insert_of_notMem hiUS]
          have hunion : (U ∪ S).card ≤ U.card + S.card := Finset.card_union_le U S
          have hmul : (m + 1) * (r + 1) = m * (r + 1) + r + 1 := by ring
          omega
        have hU₁_univ : U₁.card ≤ Fintype.card ι := Finset.card_le_univ U₁
        let target := min (Fintype.card ι) ((m + 1) * (r + 1))
        obtain ⟨U', hU₁U', hU'card_eq⟩ :=
          Finset.exists_superset_card_eq (le_min hU₁_univ hU₁_le) (Nat.min_le_left _ _)
        let W : Finset ι := U'.erase i
        have hiU' : i ∈ U' := hU₁U' (Finset.mem_insert_self i (U ∪ S))
        have hUW : U ⊆ W := by
          intro j hjU
          refine Finset.mem_erase.mpr ⟨fun hji ↦ hiU (hji ▸ hjU), ?_⟩
          exact hU₁U' (Finset.mem_insert_of_mem (Finset.mem_union_left S hjU))
        have hSW : S ⊆ W := by
          intro j hjS
          refine Finset.mem_erase.mpr ⟨fun hji ↦ hiS (hji ▸ hjS), ?_⟩
          exact hU₁U' (Finset.mem_insert_of_mem (Finset.mem_union_right U hjS))
        have hvan : ∀ x ∈ C, (∀ j ∈ W, x j = 0) → ∀ j ∈ U', x j = 0 := by
          intro x hxC hxW j hjU'
          by_cases hji : j = i
          · subst hji
            exact hrep x hxC fun k hkS ↦ hxW k (hSW hkS)
          · exact hxW j (Finset.mem_erase.mpr ⟨hji, hjU'⟩)
        have hWU_card : (W \ U).card ≤ r := by
          rw [Finset.card_sdiff_of_subset hUW, Finset.card_erase_of_mem hiU', hU'card_eq, hU_eq]
          have hle_t : target ≤ (m + 1) * (r + 1) := Nat.min_le_right _ _
          have hmul : (m + 1) * (r + 1) = m * (r + 1) + r + 1 := by ring
          omega
        have hdrop := finrank_shorten_compl_le_of_vanish hUW hvan
        refine ⟨U', hU'card_eq, ?_⟩
        have hmul : r * (m + 1) = r * m + r := by ring
        omega
  obtain ⟨U, hUcard, hUdim⟩ := hstep t
  by_cases hle : Fintype.card ι ≤ t * (r + 1)
  · have hU_full : U.card = Fintype.card ι := by omega
    have hU_univ : U = Finset.univ := Finset.eq_univ_of_card U hU_full
    have hsh_bot : Module.finrank F (shorten C (U : Set ι)ᶜ) = 0 := by
      have : IsEmpty ↥((U : Set ι)ᶜ) := by simp [hU_univ]
      exact Module.finrank_zero_of_subsingleton
    omega
  · push Not at hle
    have hU_eq : U.card = t * (r + 1) := by omega
    let s : Set ι := (U : Set ι)ᶜ
    have hcard_s : Fintype.card s = Fintype.card ι - t * (r + 1) := by
      dsimp only [s]
      rw [Set.fintypeCard_eq_ncard, ← Finset.coe_compl, Set.ncard_coe_finset,
        Finset.card_compl, hU_eq]
    by_cases hsh_bot : shorten C s = ⊥
    · have hdim0 : Module.finrank F (shorten C s) = 0 := by rw [hsh_bot, finrank_bot]
      dsimp only [s] at hdim0
      omega
    · have hadd_ne : (shorten C s).toAddSubgroup ≠ ⊥ := fun h ↦
        hsh_bot (Submodule.toAddSubgroup_injective h)
      have hdist_s :
          (C : Set (ι → F)).hammingMinDist ≤ (shorten C s : Set (↥s → F)).hammingMinDist := by
        rw [← Submodule.coe_toAddSubgroup (shorten C s)]
        rw [Set.le_hammingMinDist_iff_hammingNorm hadd_ne]
        intro y hy hy0
        rcases mem_shorten.mp hy with ⟨x, hxC, hx0, hxy⟩
        have hx_ne : x ≠ 0 := fun h0 ↦ hy0 (funext fun j ↦ (hxy j).symm.trans (by simp [h0]))
        have hxs : s.domRestrict x = y := funext hxy
        have hxsc : sᶜ.domRestrict x = 0 := funext fun j ↦
          hx0 j.1 (by simpa [s] using j.2)
        have hnorm : hammingNorm x = hammingNorm y := by
          rw [hammingNorm_eq_domRestrict_add_domRestrict_compl s x, hxs, hxsc,
            hammingNorm_zero, add_zero]
        rw [← hnorm]
        exact Set.hammingMinDist_le_hammingNorm C.zero_mem hxC hx_ne
      have hkopt := finrank_le_optimalCodeDim hdist_s
      rw [hcard_s] at hkopt
      dsimp only [s] at hkopt
      omega

/-- **Theorem 2.7 (`\label{thm:kopt}`, Shortening Bound, infimum form)**:
$$k \le \inf_{t \in \mathbb{N}} \left(r t + k_{\mathrm{opt}}^{(q)}(n - t(r + 1), d)\right).$$ -/
theorem finrank_le_iInf_shortening_bound [Fintype ι] [DecidableEq F]
    {C : LinearCode F ι} {r : ℕ} (hloc : HasLocality (C : Set (ι → F)) r) :
    Module.finrank F C ≤
      ⨅ t : ℕ, (r * t +
        optimalCodeDim F (Fintype.card ι - t * (r + 1)) (C : Set (ι → F)).hammingMinDist) :=
  le_ciInf (finrank_le_shortening_bound hloc)

/-- **Remark 2.8(i)**: Substituting $t = \lceil k / r \rceil - 1$ into the
Shortening Bound of Theorem 2.7 (`finrank_le_shortening_bound`) and bounding
$k_{\mathrm{opt}}^{(q)}(n - t(r + 1), d)$ by the classical Singleton bound
(`optimalCodeDim_le_singleton`) recovers the Generalized Singleton Bound of Theorem 2.6. -/
theorem generalized_singleton_bound_of_shortening_bound [Fintype ι] [DecidableEq F]
    {C : LinearCode F ι} (hC : C ≠ ⊥) {r : ℕ} (hr : 1 ≤ r)
    (hloc : HasLocality (C : Set (ι → F)) r) :
    let t := ⌈(Module.finrank F C : ℚ) / (r : ℚ)⌉₊ - 1
    Module.finrank F C ≤
        r * t +
          optimalCodeDim F (Fintype.card ι - t * (r + 1)) (C : Set (ι → F)).hammingMinDist ∧
      Module.finrank F C + ⌈(Module.finrank F C : ℚ) / (r : ℚ)⌉₊ ≤
        Fintype.card ι - (C : Set (ι → F)).hammingMinDist + 2 := by
  dsimp only
  let t := ⌈(Module.finrank F C : ℚ) / (r : ℚ)⌉₊ - 1
  have hshort := finrank_le_shortening_bound hloc t
  refine ⟨hshort, ?_⟩
  have _ : Nontrivial C := Submodule.nontrivial_iff_ne_bot.mpr hC
  have hk_pos : 1 ≤ Module.finrank F C := Module.finrank_pos
  have hd_pos : 1 ≤ (C : Set (ι → F)).hammingMinDist := by
    obtain ⟨x, hxC, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
    exact Nat.pos_of_ne_zero (ne_of_gt (Set.hammingMinDist_pos_iff.mpr
      ⟨0, C.zero_mem, x, hxC, hx0.symm⟩))
  have hceil_eq : ⌈(Module.finrank F C : ℚ) / (r : ℚ)⌉₊ = (Module.finrank F C + r - 1) / r :=
    ceil_rat_div_eq (Module.finrank F C) hr
  have hceil_pos : 1 ≤ ⌈(Module.finrank F C : ℚ) / (r : ℚ)⌉₊ := by
    rw [hceil_eq]
    exact Nat.div_pos (by omega) (by omega)
  have ht_add : t + 1 = ⌈(Module.finrank F C : ℚ) / (r : ℚ)⌉₊ := Nat.sub_add_cancel hceil_pos
  have hrt_lt : r * t < Module.finrank F C := by
    have hdiv_mod := Nat.div_add_mod (Module.finrank F C + r - 1) r
    have hmod_lt : (Module.finrank F C + r - 1) % r < r := Nat.mod_lt _ (by omega)
    have hstep : r * t + r = r * ((Module.finrank F C + r - 1) / r) := by
      calc
        r * t + r = r * (t + 1) := by ring
        _ = r * ((Module.finrank F C + r - 1) / r) := by rw [ht_add, hceil_eq]
    omega
  have hkopt_pos :
      1 ≤ optimalCodeDim F (Fintype.card ι - t * (r + 1)) (C : Set (ι → F)).hammingMinDist := by
    omega
  have hd_le_m : (C : Set (ι → F)).hammingMinDist ≤ Fintype.card ι - t * (r + 1) := by
    by_contra hlt
    push Not at hlt
    have hk0 := optimalCodeDim_eq_zero_of_lt (F := F) hlt
    omega
  have hsing := optimalCodeDim_le_singleton F (Fintype.card ι - t * (r + 1))
    (C : Set (ι → F)).hammingMinDist
  have hmul : t * (r + 1) = r * t + t := by ring
  omega

/-- Witness for **Remark 2.8(i) (`\label{rem:compdraw}`, line 369)**: for the binary `[7, 3, 4]`
simplex code (`simplexCode`, $r = 2$), substituting the literal value $t = \lceil k / r \rceil = 2$
into Theorem 2.7 leaves block length $n - t(r + 1) = 1 < d = 4$, so
$k_{\mathrm{opt}}^{(2)}(1, 4) = 0$ and the signed Singleton formula
$r t + (n - t(r + 1) - d + 1)$ evaluates to $2 < 3 = k$, whereas $t' = \lceil k / r \rceil - 1 = 1$
gives $n - t'(r + 1) = 4 \ge d$ and recovers $k = 3$. -/
theorem rem28_literal_t_fails_simplexCode :
    let t := ⌈(Module.finrank (ZMod 2) simplexCode : ℚ) / (2 : ℚ)⌉₊
    t = 2 ∧
      Fintype.card (Fin 7) - t * (2 + 1) <
        (simplexCode : Set (Fin 7 → ZMod 2)).hammingMinDist ∧
      optimalCodeDim (ZMod 2) (Fintype.card (Fin 7) - t * (2 + 1))
        (simplexCode : Set (Fin 7 → ZMod 2)).hammingMinDist = 0 ∧
      (2 : ℤ) * (t : ℤ) +
          (((Fintype.card (Fin 7) : ℤ) - (t : ℤ) * (2 + 1)) -
            ((simplexCode : Set (Fin 7 → ZMod 2)).hammingMinDist : ℤ) + 1) <
        (Module.finrank (ZMod 2) simplexCode : ℤ) ∧
      (2 : ℤ) * ((t - 1 : ℕ) : ℤ) +
          (((Fintype.card (Fin 7) : ℤ) - ((t - 1 : ℕ) : ℤ) * (2 + 1)) -
            ((simplexCode : Set (Fin 7 → ZMod 2)).hammingMinDist : ℤ) + 1) =
        (Module.finrank (ZMod 2) simplexCode : ℤ) := by
  have ht : ⌈(Module.finrank (ZMod 2) simplexCode : ℚ) / (2 : ℚ)⌉₊ = 2 := by
    rw [finrank_simplexCode]
    change ⌈((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)⌉₊ = 2
    rw [ceil_rat_div_eq 3 (by decide : 1 ≤ 2)]
  refine ⟨ht, ?_, ?_, ?_, ?_⟩
  · rw [ht, Fintype.card_fin, hammingMinDist_simplexCode]
    decide
  · rw [ht, Fintype.card_fin, hammingMinDist_simplexCode]
    exact optimalCodeDim_eq_zero_of_lt (by decide)
  · rw [ht, Fintype.card_fin, finrank_simplexCode, hammingMinDist_simplexCode]
    decide
  · rw [ht, Fintype.card_fin, finrank_simplexCode, hammingMinDist_simplexCode]
    decide

/-! ### 7. `(r, δ)`-Locally Recoverable Codes (Definition 2.9 and Equations (2.3)–(2.4)) -/

/-- A finite subset `S : Finset ι` is an **`(r, δ)`-recovery set** for coordinate `i : ι` of a
linear code `C : LinearCode F ι` if `i ∉ S`, `S.card + 2 ≤ r + δ` (guarding `r + δ < 2`), and
the punctured code `puncture C (insert i S)` has minimum Hamming distance at least `δ`
(Definition 2.9, lines 386–394). -/
def IsRDeltaRecoverySet [DecidableEq F] [DecidableEq ι] (C : LinearCode F ι) (i : ι) (r δ : ℕ)
    (S : Finset ι) : Prop :=
  i ∉ S ∧ S.card + 2 ≤ r + δ ∧
    δ ≤ (puncture C ((insert i S : Finset ι) : Set ι) :
      Set (↥((insert i S : Finset ι) : Set ι) → F)).hammingMinDist

/-- Definitional expansion of `IsRDeltaRecoverySet`. -/
theorem isRDeltaRecoverySet_def [DecidableEq F] [DecidableEq ι] (C : LinearCode F ι) (i : ι)
    (r δ : ℕ) (S : Finset ι) :
    IsRDeltaRecoverySet C i r δ S =
      (i ∉ S ∧ S.card + 2 ≤ r + δ ∧
        δ ≤ (puncture C ((insert i S : Finset ι) : Set ι) :
          Set (↥((insert i S : Finset ι) : Set ι) → F)).hammingMinDist) := by
  rfl

/-- Simp characterization of `IsRDeltaRecoverySet`. -/
@[simp, grind =]
theorem isRDeltaRecoverySet_iff [DecidableEq F] [DecidableEq ι] {C : LinearCode F ι} {i : ι}
    {r δ : ℕ} {S : Finset ι} :
    IsRDeltaRecoverySet C i r δ S ↔
      i ∉ S ∧ S.card + 2 ≤ r + δ ∧
        δ ≤ (puncture C ((insert i S : Finset ι) : Set ι) :
          Set (↥((insert i S : Finset ι) : Set ι) → F)).hammingMinDist := by
  rfl

/-- Coordinate `i` has `(r, δ)`-locality (`HasCoordLocality C i r δ`) if and only if there exists
an `(r, δ)`-recovery set `S` for `i` (`IsRDeltaRecoverySet C i r δ S`). -/
theorem hasCoordLocality_iff_exists_isRDeltaRecoverySet [DecidableEq F] [DecidableEq ι]
    {C : LinearCode F ι} {i : ι} {r δ : ℕ} :
    HasCoordLocality C i r δ ↔ ∃ S : Finset ι, IsRDeltaRecoverySet C i r δ S := by
  rw [hasCoordLocality_iff]
  constructor
  · rintro ⟨S', hiS', hS'card, hdist⟩
    refine ⟨S'.erase i, Finset.notMem_erase i S', ?_, ?_⟩
    · have hc := Finset.card_erase_add_one hiS'
      omega
    · rwa [Finset.insert_erase hiS']
  · rintro ⟨S, hS⟩
    rcases isRDeltaRecoverySet_iff.mp hS with ⟨hiS, hScard, hdist⟩
    refine ⟨insert i S, Finset.mem_insert_self i S, ?_, hdist⟩
    rw [Finset.card_insert_of_notMem hiS]
    omega

/-- A linear code `C` has all-symbol `(r, δ)`-locality (`HasAllSymbolLocality C r δ`) if and
only if every coordinate `i : ι` admits an `(r, δ)`-recovery set (Definition 2.9). -/
theorem hasAllSymbolLocality_iff_forall_exists_isRDeltaRecoverySet [DecidableEq F] [DecidableEq ι]
    {C : LinearCode F ι} {r δ : ℕ} :
    HasAllSymbolLocality C r δ ↔ ∀ i : ι, ∃ S : Finset ι, IsRDeltaRecoverySet C i r δ S := by
  rw [hasAllSymbolLocality_iff]
  exact forall_congr' fun _ ↦ hasCoordLocality_iff_exists_isRDeltaRecoverySet

/-- Local erasure recovery on a punctured block `S' : Finset ι` of minimum distance at least `δ`:
if `T ⊆ S'` has `T.card ≤ δ - 1`, then any two codewords `x, y ∈ C` agreeing on `S' \ T` agree on
all of `S'`. -/
theorem eq_on_of_le_hammingMinDist_puncture [DecidableEq F] [DecidableEq ι]
    {C : LinearCode F ι} {S' T : Finset ι} {δ : ℕ}
    (hdist : δ ≤ (puncture C (S' : Set ι) : Set (↥(S' : Set ι) → F)).hammingMinDist)
    (_hTS : T ⊆ S') (hTcard : T.card ≤ δ - 1)
    {x y : ι → F} (hx : x ∈ C) (hy : y ∈ C)
    (heq : ∀ j ∈ S' \ T, x j = y j) :
    ∀ j ∈ S', x j = y j := by
  rcases Nat.eq_zero_or_pos δ with rfl | hδ_pos
  · have hT0 : T = ∅ := Finset.card_eq_zero.mp (by omega)
    simpa [hT0] using heq
  · intro j hjS'
    by_contra hne
    let z : ↥(S' : Set ι) → F := (S' : Set ι).domRestrict (x - y)
    have hz_mem : z ∈ puncture C (S' : Set ι) :=
      mem_puncture.mpr ⟨x - y, C.sub_mem hx hy, fun _ ↦ rfl⟩
    have hz_ne : z ≠ 0 := fun h0 ↦
      hne (sub_eq_zero.mp (congrFun h0 ⟨j, hjS'⟩))
    have hmin : δ ≤ hammingNorm z :=
      hdist.trans
        (Set.hammingMinDist_le_hammingNorm (puncture C (S' : Set ι)).zero_mem hz_mem hz_ne)
    have hnorm_le : hammingNorm z ≤ T.card := by
      rw [← card_wordSupport]
      have himg : (wordSupport z).map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ T := by
        intro k hk
        rcases Finset.mem_map.mp hk with ⟨⟨u, huS'⟩, hu_supp, rfl⟩
        have hzu : x u ≠ y u := fun h ↦ (mem_wordSupport.mp hu_supp) (sub_eq_zero.mpr h)
        by_contra huT
        exact hzu (heq u (Finset.mem_sdiff.mpr ⟨huS', huT⟩))
      simpa using Finset.card_le_card himg
    omega

/-- **Local erasure recovery for `(r, δ)`-recovery sets** (Section 2, line 398): For an
`(r, δ)`-recovery set `S` for coordinate `i` of `C` and any `T ⊆ insert i S` with
`T.card = δ - 1` (or `T.card ≤ δ - 1`), the coordinates of any codeword `x ∈ C` indexed by
`insert i S` (and in particular by `T`) are uniquely determined by its coordinates on
`(insert i S) \ T`. -/
theorem eq_on_of_isRDeltaRecoverySet [DecidableEq F] [DecidableEq ι]
    {C : LinearCode F ι} {i : ι} {r δ : ℕ} {S T : Finset ι}
    (hS : IsRDeltaRecoverySet C i r δ S) (hTS : T ⊆ insert i S) (hTcard : T.card ≤ δ - 1)
    {x y : ι → F} (hx : x ∈ C) (hy : y ∈ C)
    (heq : ∀ j ∈ insert i S \ T, x j = y j) :
    (∀ j ∈ T, x j = y j) ∧ ∀ j ∈ insert i S, x j = y j := by
  rcases isRDeltaRecoverySet_iff.mp hS with ⟨_, _, hdist⟩
  have hall := eq_on_of_le_hammingMinDist_puncture hdist hTS hTcard hx hy heq
  exact ⟨fun j hjT ↦ hall j (hTS hjT), hall⟩

/-- **Equivalence of `(r, 2)`-locality and `r`-locality for non-degenerate codes** (Section 2,
line 398): A non-degenerate linear code `C : LinearCode F ι` has all-symbol `(r, 2)`-locality
(`HasAllSymbolLocality C r 2`) if and only if it has locality `r`
(`HasLocality (C : Set (ι → F)) r`). -/
theorem hasAllSymbolLocality_two_iff_hasLocality [Finite ι] [DecidableEq F]
    {C : LinearCode F ι} (hnd : IsNondegenerate C) (r : ℕ) :
    HasAllSymbolLocality C r 2 ↔ HasLocality (C : Set (ι → F)) r := by
  let _ := Fintype.ofFinite ι
  classical
  rw [hasAllSymbolLocality_iff]
  constructor
  · intro hall
    rw [hasLocality_iff_exists_isRecoverySet]
    intro i
    obtain ⟨S, hS⟩ := hasCoordLocality_iff_exists_isRDeltaRecoverySet.mp (hall i)
    rcases isRDeltaRecoverySet_iff.mp hS with ⟨hiS, hScard, _⟩
    refine ⟨S, by omega, isRecoverySet_iff.mpr ⟨hiS, fun x y hx hy hxy ↦ ?_⟩⟩
    have hrec := (eq_on_of_isRDeltaRecoverySet hS
      (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self i S)) (by simp) hx hy
      (fun j hj ↦ by
        rcases Finset.mem_sdiff.mp hj with ⟨hj_ins, hj_ne⟩
        rcases Finset.mem_insert.mp hj_ins with rfl | hjS
        · exact absurd (Finset.mem_singleton_self j) hj_ne
        · exact hxy j hjS)).2
    exact hrec i (Finset.mem_insert_self i S)
  · intro hloc i
    rw [hasCoordLocality_iff]
    have hbound := (C.hasBoundedLocality_iff_hasLocality r).mpr hloc
    obtain ⟨h, hhC, hwt, hhi⟩ := hbound i
    let S' : Finset ι := wordSupport h
    have hiS' : i ∈ S' := mem_wordSupport.mpr hhi
    have hS'card : S'.card ≤ r + 2 - 1 := by
      simpa [S', card_wordSupport] using hwt
    refine ⟨S', hiS', hS'card, ?_⟩
    have hpunc_ne : (puncture C (S' : Set ι)).toAddSubgroup ≠ ⊥ := by
      rw [isNondegenerate_iff] at hnd
      obtain ⟨x, hxC, hxi⟩ := hnd i
      intro hbot
      have hx_mem : (S' : Set ι).domRestrict x ∈ (puncture C (S' : Set ι)).toAddSubgroup :=
        mem_puncture.mpr ⟨x, hxC, fun _ ↦ rfl⟩
      have hx_zero : (S' : Set ι).domRestrict x = 0 :=
        AddSubgroup.mem_bot.mp (hbot ▸ hx_mem)
      exact hxi (congrFun hx_zero ⟨i, hiS'⟩)
    have hdist_iff : 2 ≤ (puncture C (S' : Set ι) : Set (↥(S' : Set ι) → F)).hammingMinDist ↔
        ∀ y ∈ puncture C (S' : Set ι), y ≠ 0 → 2 ≤ hammingNorm y := by
      simpa only [Submodule.coe_toAddSubgroup, Submodule.mem_toAddSubgroup] using
        Set.le_hammingMinDist_iff_hammingNorm (E := (puncture C (S' : Set ι)).toAddSubgroup)
          hpunc_ne (d := 2)
    rw [hdist_iff]
    intro y hy hy0
    have hy_pos : 0 < hammingNorm y := hammingNorm_pos_iff.mpr hy0
    by_contra hlt2
    have hy1 : hammingNorm y = 1 := by omega
    rw [← card_wordSupport, Finset.card_eq_one] at hy1
    obtain ⟨j₀, hj₀_supp⟩ := hy1
    have hyj₀ : y j₀ ≠ 0 := mem_wordSupport.mp (by simp [hj₀_supp])
    obtain ⟨x, hxC, hxy⟩ := mem_puncture.mp hy
    have hdot : x ⬝ᵥ h = 0 := (Submodule.mem_euclideanDual.mp hhC) x hxC
    have hdot_S' : x ⬝ᵥ h = ∑ j : ↥(S' : Set ι), y j * h j.1 := by
      change ∑ k : ι, x k * h k = ∑ j : ↥(S' : Set ι), y j * h j.1
      have hsub : ∑ k : ι, x k * h k = ∑ k ∈ S', x k * h k := by
        refine (Finset.sum_subset (Finset.subset_univ S') fun k _ hkS' ↦ ?_).symm
        have hhk : h k = 0 := by
          by_contra hne
          exact hkS' (mem_wordSupport.mpr hne)
        simp [hhk]
      rw [hsub, ← Finset.sum_coe_sort S']
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hxy j]
    have hsum_single : (∑ j : ↥(S' : Set ι), y j * h j.1) = y j₀ * h j₀.1 := by
      refine Finset.sum_eq_single j₀ (fun j _ hjj₀ ↦ ?_)
        (fun hj₀ ↦ absurd (Finset.mem_univ j₀) hj₀)
      have hyj : y j = 0 := by
        by_contra hne
        have hj_mem : j ∈ wordSupport y := mem_wordSupport.mpr hne
        rw [hj₀_supp, Finset.mem_singleton] at hj_mem
        exact hjj₀ hj_mem
      simp [hyj]
    rw [hdot_S', hsum_single] at hdot
    have hhj₀ : h j₀.1 ≠ 0 := mem_wordSupport.mp j₀.2
    exact mul_ne_zero hyj₀ hhj₀ hdot

/-- **Equation (2.3) (`\label{eqt:Singlrdelta}`, `(r, δ)` Generalized Singleton Bound)**: For any
nonzero linear code `C : LinearCode F ι` with `(r, δ)`-locality (`HasAllSymbolLocality C r δ`,
`1 ≤ r`, `1 ≤ δ`),
$$d(\mathcal{C}) \le
  n - k + 1 - \left(\left\lceil \frac{k}{r} \right\rceil - 1\right)(\delta - 1).$$ -/
theorem hammingMinDist_le_r_delta_singleton_bound [Fintype ι] [DecidableEq F]
    {C : LinearCode F ι} (hC : C ≠ ⊥) {r δ : ℕ} (hr : 1 ≤ r) (hδ : 1 ≤ δ)
    (hloc : HasAllSymbolLocality C r δ) :
    (C : Set (ι → F)).hammingMinDist ≤
      Fintype.card ι - Module.finrank F C + 1 -
        (⌈(Module.finrank F C : ℚ) / (r : ℚ)⌉₊ - 1) * (δ - 1) := by
  rw [← localityBound_def]
  exact hammingMinDist_le_localityBound_of_hasAllSymbolLocality hC hr hδ hloc

/-- **Equation (2.4) (`\label{eq:rdeltakopt}`, `(r, δ)` Shortening Bound, pointwise form)**: For any
linear code `C : LinearCode F ι` with `(r, δ)`-locality (`HasAllSymbolLocality C r δ`) where
`2 ≤ δ`, and for every `t : ℕ`,
$$k \le t r + k_{\mathrm{opt}}^{(q)}(n - t(r + \delta - 1), d).$$ -/
theorem finrank_le_r_delta_shortening_bound [Fintype ι] [DecidableEq F]
    {C : LinearCode F ι} {r δ : ℕ} (hδ : 2 ≤ δ) (hloc : HasAllSymbolLocality C r δ) (t : ℕ) :
    Module.finrank F C ≤
      t * r +
        optimalCodeDim F (Fintype.card ι - t * (r + δ - 1)) (C : Set (ι → F)).hammingMinDist := by
  by_cases hmain : C ≠ ⊥ ∧ 1 ≤ r ∧ 1 ≤ t ∧ t * (r + δ - 1) ≤ Fintype.card ι
  · rcases hmain with ⟨hC, hr, ht, hlen⟩
    have hcm := finrank_le_generalizedCMBoundTerm hC hr hδ ht hlen hloc
    rwa [generalizedCMBoundTerm_def] at hcm
  · classical
    have hloc' := hasAllSymbolLocality_iff.mp hloc
    have hstep : ∀ m : ℕ, ∃ U : Finset ι,
        U.card = min (Fintype.card ι) (m * (r + δ - 1)) ∧
          Module.finrank F C ≤ m * r + Module.finrank F (shorten C (U : Set ι)ᶜ) := by
      intro m
      induction m with
      | zero =>
        refine ⟨∅, by simp, ?_⟩
        have hdim := finrank_shorten_add_finrank_puncture_compl C (↑(∅ : Finset ι) : Set ι)ᶜ
        have hp0 : Module.finrank F (puncture C (↑(∅ : Finset ι) : Set ι)ᶜᶜ) = 0 := by
          have : IsEmpty ↥((↑(∅ : Finset ι) : Set ι)ᶜᶜ) := by simp
          exact Module.finrank_zero_of_subsingleton
        omega
      | succ m ih =>
        obtain ⟨U, hUcard, hUdim⟩ := ih
        by_cases hfull : U.card = Fintype.card ι
        · refine ⟨U, ?_, ?_⟩
          · have hle : Fintype.card ι ≤ m * (r + δ - 1) := by omega
            have hle' : Fintype.card ι ≤ (m + 1) * (r + δ - 1) :=
              hle.trans (Nat.mul_le_mul_right (r + δ - 1) (Nat.le_succ m))
            rw [hfull, Nat.min_eq_left hle']
          · have hmr : m * r ≤ (m + 1) * r := Nat.mul_le_mul_right r (Nat.le_succ m)
            omega
        · have hU_eq : U.card = m * (r + δ - 1) := by omega
          let clU : Finset ι :=
            Finset.univ.filter fun j ↦ ∀ x ∈ C, (∀ u ∈ U, x u = 0) → x j = 0
          have hU_clU : U ⊆ clU := fun j hjU ↦
            Finset.mem_filter.mpr ⟨Finset.mem_univ j, fun x _ hxU ↦ hxU j hjU⟩
          let target := min (Fintype.card ι) ((m + 1) * (r + δ - 1))
          by_cases hcl_univ : clU = Finset.univ
          · have hU_target : U.card ≤ target := by
              refine le_min (Finset.card_le_univ U) ?_
              rw [hU_eq]
              exact Nat.mul_le_mul_right (r + δ - 1) (Nat.le_succ m)
            obtain ⟨U', hUU', hU'card_eq⟩ :=
              Finset.exists_superset_card_eq hU_target (Nat.min_le_left _ _)
            have hvan : ∀ x ∈ C, (∀ j ∈ U, x j = 0) → ∀ i ∈ U', x i = 0 := by
              intro x hxC hxU i _
              have hi_cl : i ∈ clU := hcl_univ ▸ Finset.mem_univ i
              exact (Finset.mem_filter.mp hi_cl).2 x hxC hxU
            have hdrop := finrank_shorten_compl_le_of_vanish (Finset.Subset.refl U) hvan
            rw [Finset.sdiff_self, Finset.card_empty, add_zero] at hdrop
            refine ⟨U', hU'card_eq, ?_⟩
            have hmr : m * r ≤ (m + 1) * r := Nat.mul_le_mul_right r (Nat.le_succ m)
            omega
          · obtain ⟨i, -, hi_cl⟩ : ∃ i ∈ (Finset.univ : Finset ι), i ∉ clU :=
              Finset.not_subset.mp fun h ↦
                hcl_univ (Finset.eq_univ_of_forall fun x ↦ h (Finset.mem_univ x))
            obtain ⟨S, hiS, hScard, hdist⟩ := hasCoordLocality_iff.mp (hloc' i)
            have hS_diff_card : δ - 1 ≤ (S \ clU).card := by
              by_contra hlt
              push Not at hlt
              apply hi_cl
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun x hxC hxU ↦ ?_⟩
              have hrec := eq_on_of_le_hammingMinDist_puncture hdist Finset.sdiff_subset
                (by omega : (S \ clU).card ≤ δ - 1) hxC C.zero_mem fun j hj ↦ by
                  have hj_cl : j ∈ clU := by
                    rcases Finset.mem_sdiff.mp hj with ⟨hjS, hj_not⟩
                    by_contra hnot_cl
                    exact hj_not (Finset.mem_sdiff.mpr ⟨hjS, hnot_cl⟩)
                  exact (Finset.mem_filter.mp hj_cl).2 x hxC hxU
              exact hrec i hiS
            obtain ⟨T, hTS_diff, hTcard⟩ := Finset.exists_subset_card_eq hS_diff_card
            have hUS_le : (U ∪ S).card ≤ (m + 1) * (r + δ - 1) := by
              have hunion : (U ∪ S).card ≤ U.card + S.card := Finset.card_union_le U S
              calc
                (U ∪ S).card ≤ U.card + S.card := hunion
                _ ≤ m * (r + δ - 1) + (r + δ - 1) := Nat.add_le_add hU_eq.le hScard
                _ = (m + 1) * (r + δ - 1) := by ring
            have hUS_target : (U ∪ S).card ≤ target :=
              le_min (Finset.card_le_univ (U ∪ S)) hUS_le
            obtain ⟨U', hUSU', hU'card_eq⟩ :=
              Finset.exists_superset_card_eq hUS_target (Nat.min_le_left _ _)
            let W : Finset ι := U' \ T
            have hTS : T ⊆ S := hTS_diff.trans Finset.sdiff_subset
            have hTU' : T ⊆ U' := hTS.trans ((Finset.subset_union_right).trans hUSU')
            have hUW : U ⊆ W := by
              intro j hjU
              refine Finset.mem_sdiff.mpr ⟨hUSU' (Finset.mem_union_left S hjU), fun hjT ↦ ?_⟩
              exact (Finset.mem_sdiff.mp (hTS_diff hjT)).2 (hU_clU hjU)
            have hvan : ∀ x ∈ C, (∀ j ∈ W, x j = 0) → ∀ j ∈ U', x j = 0 := by
              intro x hxC hxW j hjU'
              by_cases hjT : j ∈ T
              · have hrec := eq_on_of_le_hammingMinDist_puncture hdist hTS hTcard.le hxC C.zero_mem
                  fun k hk ↦ by
                    rcases Finset.mem_sdiff.mp hk with ⟨hkS, hkT⟩
                    exact hxW k (Finset.mem_sdiff.mpr
                      ⟨hUSU' (Finset.mem_union_right U hkS), hkT⟩)
                exact hrec j (hTS hjT)
              · exact hxW j (Finset.mem_sdiff.mpr ⟨hjU', hjT⟩)
            have hWU_card : (W \ U).card ≤ r := by
              rw [Finset.card_sdiff_of_subset hUW, Finset.card_sdiff_of_subset hTU',
                hU'card_eq, hTcard, hU_eq]
              have hle_t : target ≤ m * (r + δ - 1) + (r + δ - 1) := by
                have hmul : (m + 1) * (r + δ - 1) = m * (r + δ - 1) + (r + δ - 1) := by ring
                rw [← hmul]
                exact Nat.min_le_right _ _
              omega
            have hdrop := finrank_shorten_compl_le_of_vanish hUW hvan
            refine ⟨U', hU'card_eq, ?_⟩
            have hmul : (m + 1) * r = m * r + r := by ring
            omega
    obtain ⟨U, hUcard, hUdim⟩ := hstep t
    by_cases hle : Fintype.card ι ≤ t * (r + δ - 1)
    · have hU_full : U.card = Fintype.card ι := by omega
      have hU_univ : U = Finset.univ := Finset.eq_univ_of_card U hU_full
      have hsh_bot : Module.finrank F (shorten C (U : Set ι)ᶜ) = 0 := by
        have : IsEmpty ↥((U : Set ι)ᶜ) := by simp [hU_univ]
        exact Module.finrank_zero_of_subsingleton
      omega
    · push Not at hle
      have hU_eq : U.card = t * (r + δ - 1) := by omega
      let s : Set ι := (U : Set ι)ᶜ
      have hcard_s : Fintype.card s = Fintype.card ι - t * (r + δ - 1) := by
        dsimp only [s]
        rw [Set.fintypeCard_eq_ncard, ← Finset.coe_compl, Set.ncard_coe_finset,
          Finset.card_compl, hU_eq]
      by_cases hsh_bot : shorten C s = ⊥
      · have hdim0 : Module.finrank F (shorten C s) = 0 := by rw [hsh_bot, finrank_bot]
        dsimp only [s] at hdim0
        omega
      · have hadd_ne : (shorten C s).toAddSubgroup ≠ ⊥ := fun h ↦
          hsh_bot (Submodule.toAddSubgroup_injective h)
        have hdist_s :
            (C : Set (ι → F)).hammingMinDist ≤ (shorten C s : Set (↥s → F)).hammingMinDist := by
          rw [← Submodule.coe_toAddSubgroup (shorten C s)]
          rw [Set.le_hammingMinDist_iff_hammingNorm hadd_ne]
          intro y hy hy0
          rcases mem_shorten.mp hy with ⟨x, hxC, hx0, hxy⟩
          have hx_ne : x ≠ 0 := fun h0 ↦ hy0 (funext fun j ↦ (hxy j).symm.trans (by simp [h0]))
          have hxs : s.domRestrict x = y := funext hxy
          have hxsc : sᶜ.domRestrict x = 0 := funext fun j ↦
            hx0 j.1 (by simpa [s] using j.2)
          have hnorm : hammingNorm x = hammingNorm y := by
            rw [hammingNorm_eq_domRestrict_add_domRestrict_compl s x, hxs, hxsc,
              hammingNorm_zero, add_zero]
          rw [← hnorm]
          exact Set.hammingMinDist_le_hammingNorm C.zero_mem hxC hx_ne
        have hkopt := finrank_le_optimalCodeDim hdist_s
        rw [hcard_s] at hkopt
        dsimp only [s] at hkopt
        omega

/-- **Equation (2.4) (`\label{eq:rdeltakopt}`, `(r, δ)` Shortening Bound, infimum form)**:
$$k \le \inf_{t \in \mathbb{N}}
  \left(t r + k_{\mathrm{opt}}^{(q)}(n - t(r + \delta - 1), d)\right).$$ -/
theorem finrank_le_iInf_r_delta_shortening_bound [Fintype ι] [DecidableEq F]
    {C : LinearCode F ι} {r δ : ℕ} (hδ : 2 ≤ δ) (hloc : HasAllSymbolLocality C r δ) :
    Module.finrank F C ≤
      ⨅ t : ℕ,
        (t * r +
          optimalCodeDim F (Fintype.card ι - t * (r + δ - 1)) (C : Set (ι → F)).hammingMinDist) :=
  le_ciInf (finrank_le_r_delta_shortening_bound hδ hloc)

/-- Witness for the typo in **Definition 2.9 (`\label{def:rdeltaloc}`, line 390)**: under the
literal condition $|S_i| \le r + \delta$ instead of $|S_i| \le r + \delta - 2$, the non-degenerate,
non-trivial $[3, 2, 2]$ binary single-parity-check code `singleParityCheckCode (ZMod 2) (Fin 3)`
would satisfy Definition 2.9 with $r = 1, \delta = 2$, yet it does not have $1$-locality (violating
line 398), violates Equation (2.3) ($1 < 2 = d(\mathcal{C})$), and violates Equation (2.4) at
$t = 1$ ($1 + k_{\mathrm{opt}}^{(2)}(1, 2) = 1 < 2 = k$). -/
theorem singleParityCheckCode3_counterexample_literal_r_delta :
    let C : LinearCode (ZMod 2) (Fin 3) := singleParityCheckCode (ZMod 2) (Fin 3)
    IsNondegenerate C ∧
      ¬ IsTrivialCode C ∧
      (∀ i : Fin 3, ∃ S : Finset (Fin 3), i ∉ S ∧ S.card ≤ 1 + 2 ∧
        2 ≤ (puncture C ((insert i S : Finset (Fin 3)) : Set (Fin 3)) :
          Set (↥((insert i S : Finset (Fin 3)) : Set (Fin 3)) → ZMod 2)).hammingMinDist) ∧
      ¬ HasLocality (C : Set (Fin 3 → ZMod 2)) 1 ∧
      localityBound (Fintype.card (Fin 3)) (Module.finrank (ZMod 2) C) 1 2 <
        (C : Set (Fin 3 → ZMod 2)).hammingMinDist ∧
      1 * 1 +
          optimalCodeDim (ZMod 2) (Fintype.card (Fin 3) - 1 * (1 + 2 - 1))
            (C : Set (Fin 3 → ZMod 2)).hammingMinDist <
        Module.finrank (ZMod 2) C := by
  let C : LinearCode (ZMod 2) (Fin 3) := singleParityCheckCode (ZMod 2) (Fin 3)
  have hdim : Module.finrank (ZMod 2) C = 2 := by
    simp [C, finrank_singleParityCheckCode]
  have hdC : (C : Set (Fin 3 → ZMod 2)).hammingMinDist = 2 :=
    hammingMinDist_singleParityCheckCode (by decide)
  have hbot : C ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hdim; omega
  have htop : C ≠ ⊤ := fun h ↦ by
    rw [h, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdim; omega
  have hnd : IsNondegenerate C := by
    rw [isNondegenerate_iff_two_le_hammingMinDist_euclideanDual htop]
    have hdual : Submodule.euclideanDual C = repetitionCode (ZMod 2) (Fin 3) := by
      dsimp only [C]
      rw [← euclideanDual_repetitionCode (ZMod 2) (Fin 3), Submodule.euclideanDual_euclideanDual]
    rw [hdual, hammingMinDist_repetitionCode, Fintype.card_fin]
    omega
  refine ⟨hnd, not_isTrivialCode_iff.mpr ⟨hbot, htop⟩, ?_, ?_, ?_, ?_⟩
  · intro i
    refine ⟨Finset.univ.erase i, Finset.notMem_erase i _, ?_, ?_⟩
    · rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      decide
    · rw [Finset.insert_erase (Finset.mem_univ i)]
      let eUniv : ↥((Finset.univ : Finset (Fin 3)) : Set (Fin 3)) ≃ Fin 3 :=
        { toFun := Subtype.val
          invFun := fun j ↦ ⟨j, Finset.mem_coe.mpr (Finset.mem_univ j)⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      have hpunc : puncture C ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)) =
          TauCeti.reindex C eUniv := by
        ext y
        simp only [mem_puncture, mem_reindex, eUniv]
        rfl
      rw [hpunc, hammingMinDist_reindex, hdC]
  · rw [LinearCode.hasLocality_iff_forall_eq_zero]
    intro h
    obtain ⟨S, h0S, hScard, hzero⟩ := h 0
    have hsub : ∃ k : Fin 3, k ≠ 0 ∧ S ⊆ {k} := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hScard with h0 | h1
      · rw [Finset.card_eq_zero.mp h0]
        exact ⟨1, by decide, Finset.empty_subset _⟩
      · obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp h1
        exact ⟨k, fun hk ↦ h0S (hk ▸ Finset.mem_singleton_self k), Finset.Subset.refl _⟩
    obtain ⟨k, hk0, hSk⟩ := hsub
    have hex : ∀ j : Fin 3, j ≠ 0 → ∃ x : Fin 3 → ZMod 2,
        x ∈ C ∧ x j = 0 ∧ x 0 ≠ 0 := by
      intro j hj
      simp only [C, mem_singleParityCheckCode]
      fin_cases j
      · exact absurd rfl hj
      · exact ⟨![1, 0, 1], by decide, rfl, by decide⟩
      · exact ⟨![1, 1, 0], by decide, rfl, by decide⟩
    obtain ⟨x, hxC, hxk, hx0⟩ := hex k hk0
    exact hx0 (hzero x hxC fun j hj ↦ (Finset.mem_singleton.mp (hSk hj)) ▸ hxk)
  · rw [localityBound_def, hdim, hdC, Fintype.card_fin, ceil_rat_div_eq 2 le_rfl]
    decide
  · rw [hdim, hdC, Fintype.card_fin]
    rw [optimalCodeDim_eq_zero_of_lt (by decide : 3 - 1 * (1 + 2 - 1) < 2)]
    decide

end ShorteningAndRDelta

end Papers.arxiv_2309_03676

