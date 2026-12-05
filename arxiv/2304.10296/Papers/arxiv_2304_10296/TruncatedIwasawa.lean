module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Aleksandar Milivojevic, "On the behavior of Massey products under field extension",
arXiv:2304.10296, https://arxiv.org/abs/2304.10296 (J. Pure Appl. Algebra 2024,
DOI: https://doi.org/10.1016/j.jpaa.2024.107645). Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import PaperLib.Algebra.DifferentialGraded.Ideal
public import Papers.arxiv_2304_10296.IwasawaModel
public import Papers.arxiv_2304_10296.OneFormality

/-!
# Truncated Iwasawa Model `B = A / A^{\ge 3}` (Section 2)

This module formalizes the truncated Iwasawa model results in Section 2 of Milivojevic
(`arXiv:2304.10296`):

1. **Truncated Iwasawa model (`iwasawaTruncIdeal`, `truncatedIwasawaCDGA`)**:
   The quotient $B = A / A^{\ge 3}$ of the real minimal model $A$ of the Iwasawa manifold by the
   differential graded ideal $A^{\ge 3}$ of elements of degree $\ge 3$.
2. **Corollary 2.4 (`truncatedIwasawa_masseyTrivial`)**:
   All real $n$-fold Massey products ($n \ge 3$) on $B$ vanish.
3. **Remark 2.6 (`truncatedIwasawa_uniform_massey_vanishing`)**:
   There exists a cocycle-choosing section $s : H^*(B) \to B$ sending $[\overline{\eta_i}] \mapsto
   \overline{\eta_i}$ such that every well-defined real Massey product on $B$ admits a defining
   system with $a_{i,i} = s(z_i)$ and $a_{i,j} = 0$ for $i < j$.
4. **Proposition 2.5 (`truncatedIwasawa_not_isOneFormal`, `truncatedIwasawa_not_isFormal`)**:
   $B$ is neither $1$-formal nor formal, and descends to a rational model $B'$ over $\mathbb{Q}$
   satisfying $B' \otimes_{\mathbb{Q}} \mathbb{R} \simeq B$.

## Formalization Notes

None.
-/

@[expose] public section

open scoped DirectSum TensorProduct Finset

namespace Papers.arxiv_2304_10296

/-! ### Truncated Iwasawa model `B = A / A^{\ge 3}`, Corollary 2.4, Remark 2.6, and Proposition 2.5
-/

section TruncatedIwasawa

/-- Submodule of elements of `ExteriorAlgebra K (Fin m → K)` whose homogeneous components in
degrees `< k` all vanish. -/
noncomputable def degAtLeastSubmodule (K : Type*) [CommRing K] (m : ℕ) (k : ℤ) :
    Submodule K (ExteriorAlgebra K (Fin m → K)) where
  carrier := {x | ∀ p < k, DirectSum.decompose (degOneGrading K m) x p = 0}
  zero_mem' p _ := by simp
  add_mem' hx hy p hp := by simp [hx p hp, hy p hp]
  smul_mem' c x hx p hp := by
    simp only [DirectSum.decompose_smul, DirectSum.smul_apply, hx p hp, smul_zero]

private lemma mem_degAtLeastSubmodule_iff {K : Type*} [CommRing K] {m : ℕ} {k : ℤ}
    {x : ExteriorAlgebra K (Fin m → K)} :
    x ∈ degAtLeastSubmodule K m k ↔
      ∀ p < k, DirectSum.decompose (degOneGrading K m) x p = 0 :=
  Iff.rfl

private lemma decompose_finset_sum {ι : Type*} {K : Type*} [CommRing K]
    (m : ℕ) (s : Finset ι) (f : ι → ExteriorAlgebra K (Fin m → K)) (p : ℤ) :
    DirectSum.decompose (degOneGrading K m) (∑ i ∈ s, f i) p =
      ∑ i ∈ s, DirectSum.decompose (degOneGrading K m) (f i) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, DirectSum.decompose_add, DFinsupp.add_apply,
      Finset.sum_insert ha, ih]

/-- `degAtLeastSubmodule K m k` is closed under left multiplication. -/
lemma degAtLeastSubmodule_mul_left {K : Type*} [CommRing K] (m : ℕ) (k : ℤ)
    (y x : ExteriorAlgebra K (Fin m → K)) (hx : x ∈ degAtLeastSubmodule K m k) :
    y * x ∈ degAtLeastSubmodule K m k := by
  classical
  intro p hp
  conv_lhs =>
    rw [← DirectSum.sum_support_decompose (degOneGrading K m) y,
      ← DirectSum.sum_support_decompose (degOneGrading K m) x]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [decompose_finset_sum]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  rw [decompose_finset_sum]
  refine Finset.sum_eq_zero fun q _ ↦ ?_
  by_cases hq : q < 0
  · have hbot := degOneGrading_of_neg K m hq
    have h0 : (DirectSum.decompose (degOneGrading K m) y q : ExteriorAlgebra K (Fin m → K)) = 0 :=
      (Submodule.mem_bot K).mp (hbot ▸ (DirectSum.decompose (degOneGrading K m) y q).2)
    have hq0 : DirectSum.decompose (degOneGrading K m) y q = 0 := Subtype.ext h0
    rw [hq0]; simp
  · by_cases hr : r < k
    · rw [hx r hr]; simp
    · have hmem := SetLike.mul_mem_graded
        (DirectSum.decompose (degOneGrading K m) y q).2
        (DirectSum.decompose (degOneGrading K m) x r).2
      have hne : p ≠ q + r := by omega
      exact Subtype.ext (by
        rw [DirectSum.decompose_of_mem_ne (degOneGrading K m) hmem (Ne.symm hne)]
        rfl)

/-- `degAtLeastSubmodule K m k` is closed under right multiplication. -/
lemma degAtLeastSubmodule_mul_right {K : Type*} [CommRing K] (m : ℕ) (k : ℤ)
    (x y : ExteriorAlgebra K (Fin m → K)) (hx : x ∈ degAtLeastSubmodule K m k) :
    x * y ∈ degAtLeastSubmodule K m k := by
  classical
  intro p hp
  conv_lhs =>
    rw [← DirectSum.sum_support_decompose (degOneGrading K m) x,
      ← DirectSum.sum_support_decompose (degOneGrading K m) y]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [decompose_finset_sum]
  refine Finset.sum_eq_zero fun q _ ↦ ?_
  rw [decompose_finset_sum]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  by_cases hr : r < k
  · rw [hx r hr]; simp
  · by_cases hq : q < 0
    · have hbot := degOneGrading_of_neg K m hq
      have h0 : (DirectSum.decompose (degOneGrading K m) y q : ExteriorAlgebra K (Fin m → K)) = 0 :=
        (Submodule.mem_bot K).mp (hbot ▸ (DirectSum.decompose (degOneGrading K m) y q).2)
      have hq0 : DirectSum.decompose (degOneGrading K m) y q = 0 := Subtype.ext h0
      rw [hq0]; simp
    · have hmem := SetLike.mul_mem_graded
        (DirectSum.decompose (degOneGrading K m) x r).2
        (DirectSum.decompose (degOneGrading K m) y q).2
      have hne : p ≠ r + q := by omega
      exact Subtype.ext (by
        rw [DirectSum.decompose_of_mem_ne (degOneGrading K m) hmem (Ne.symm hne)]
        rfl)

/-- Two-sided ideal of elements of `ExteriorAlgebra K (Fin m → K)` concentrated in degrees `≥ k`.
-/
noncomputable def degAtLeastIdeal (K : Type*) [CommRing K] (m : ℕ) (k : ℤ) :
    TwoSidedIdeal (ExteriorAlgebra K (Fin m → K)) :=
  TwoSidedIdeal.mk' (degAtLeastSubmodule K m k)
    (zero_mem _)
    (fun hx hy ↦ add_mem hx hy)
    (fun hx ↦ neg_mem hx)
    (fun {y x} hx ↦ degAtLeastSubmodule_mul_left m k y x hx)
    (fun {x y} hx ↦ degAtLeastSubmodule_mul_right m k x y hx)

/-- Membership equivalence for `degAtLeastIdeal`. -/
lemma mem_degAtLeastIdeal_iff {K : Type*} [CommRing K] {m : ℕ} {k : ℤ}
    {x : ExteriorAlgebra K (Fin m → K)} :
    x ∈ degAtLeastIdeal K m k ↔ x ∈ degAtLeastSubmodule K m k := by
  dsimp only [degAtLeastIdeal]
  exact TwoSidedIdeal.mem_mk' (degAtLeastSubmodule K m k)
    (zero_mem _)
    (fun hx hy ↦ add_mem hx hy)
    (fun hx ↦ neg_mem hx)
    (fun {y x} hx ↦ degAtLeastSubmodule_mul_left m k y x hx)
    (fun {x y} hx ↦ degAtLeastSubmodule_mul_right m k x y hx)
    x

private lemma isDGIdeal_degAtLeastIdeal {K : Type*} [CommRing K] {m : ℕ} {k : ℤ}
    {d : ExteriorAlgebra K (Fin m → K) →ₗ[K] ExteriorAlgebra K (Fin m → K)}
    (hA : TauCeti.IsDGAlgebra (degOneGrading K m) d) :
    TauCeti.IsDGIdeal (degOneGrading K m) d (degAtLeastIdeal K m k) where
  isHomogeneous q x hx := by
    rw [TwoSidedIdeal.mem_asIdeal, mem_degAtLeastIdeal_iff] at hx ⊢
    intro p hp
    by_cases hpq : p = q
    · subst hpq
      have hsame := DirectSum.decompose_of_mem_same (degOneGrading K m)
        (DirectSum.decompose (degOneGrading K m) x p).2
      exact Subtype.ext (hsame.trans (congrArg Subtype.val (hx p hp)))
    · exact Subtype.ext (by
        rw [DirectSum.decompose_of_mem_ne (degOneGrading K m)
          (DirectSum.decompose (degOneGrading K m) x q).2 (Ne.symm hpq)]
        rfl)
  map_mem {x} hx := by
    classical
    rw [mem_degAtLeastIdeal_iff] at hx ⊢
    intro p hp
    conv_lhs =>
      rw [← DirectSum.sum_support_decompose (degOneGrading K m) x, map_sum,
        decompose_finset_sum]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases hr : r < k
    · simp [hx r hr, ZeroMemClass.coe_zero]
    · have hmem := hA.map_mem (DirectSum.decompose (degOneGrading K m) x r).2
      have hne : p ≠ r + 1 := by omega
      exact Subtype.ext (by
        rw [DirectSum.decompose_of_mem_ne (degOneGrading K m) hmem (Ne.symm hne)]
        rfl)

/-- The differential graded ideal `A^{\ge 3}` of elements of degree `≥ 3` in the real minimal
model `A` of the Iwasawa manifold (`arXiv:2304.10296`, Section 2). -/
noncomputable def iwasawaTruncIdeal : TwoSidedIdeal (ExteriorAlgebra ℝ (Fin 6 → ℝ)) :=
  degAtLeastIdeal ℝ 6 3

instance instIsDGIdealIwasawaTruncIdeal :
    TauCeti.IsDGIdeal (degOneGrading ℝ 6) iwasawaDiff iwasawaTruncIdeal :=
  isDGIdeal_degAtLeastIdeal iwasawaCDGA.1

/-- Carrier type of the truncated Iwasawa CDGA `B = A / A^{\ge 3}` (`arXiv:2304.10296`, Section 2).
-/
noncomputable def TruncatedIwasawaAlg : Type :=
  ExteriorAlgebra ℝ (Fin 6 → ℝ) ⧸ iwasawaTruncIdeal.asIdeal

noncomputable instance instRingTruncatedIwasawaAlg : Ring TruncatedIwasawaAlg :=
  Ideal.Quotient.ring iwasawaTruncIdeal.asIdeal

noncomputable instance instAlgebraTruncatedIwasawaAlg : Algebra ℝ TruncatedIwasawaAlg :=
  Ideal.Quotient.algebra ℝ

/-- Canonical `ℤ`-grading on `B = A / A^{\ge 3}`. -/
noncomputable def truncatedIwasawaGrading : ℤ → Submodule ℝ TruncatedIwasawaAlg :=
  TauCeti.GradedAlgebra.quotientPiece (degOneGrading ℝ 6) iwasawaTruncIdeal.asIdeal

noncomputable instance instGradedAlgebraTruncatedIwasawa : GradedAlgebra truncatedIwasawaGrading :=
  show GradedAlgebra
      (TauCeti.GradedAlgebra.quotientPiece (degOneGrading ℝ 6) iwasawaTruncIdeal.asIdeal) from
    TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece (degOneGrading ℝ 6) iwasawaTruncIdeal.asIdeal
      instIsDGIdealIwasawaTruncIdeal.isHomogeneous

instance instIsGradedCommutativeTruncatedIwasawa :
    TauCeti.IsGradedCommutative truncatedIwasawaGrading :=
  have := iwasawaCDGA.2
  TauCeti.IsGradedCommutative.of_surjective_mem
    (Ideal.Quotient.mkₐ ℝ iwasawaTruncIdeal.asIdeal)
    (fun _ _ hy ↦ (TauCeti.GradedAlgebra.mem_quotientPiece_iff
      (degOneGrading ℝ 6) iwasawaTruncIdeal.asIdeal).mp hy)

/-- Descended differential `d_B` on `B = A / A^{\ge 3}`. -/
noncomputable def truncatedIwasawaDiff : TruncatedIwasawaAlg →ₗ[ℝ] TruncatedIwasawaAlg :=
  TauCeti.IsDGIdeal.quotientDifferential (𝒜 := degOneGrading ℝ 6) (d := iwasawaDiff)
    iwasawaTruncIdeal

/-- The truncated Iwasawa differential graded `ℝ`-algebra structure on `B = A / A^{\ge 3}`. -/
theorem truncatedIwasawaDGAlg :
    TauCeti.IsDGAlgebra truncatedIwasawaGrading truncatedIwasawaDiff :=
  TauCeti.IsDGIdeal.isDGAlgebra_quotient iwasawaCDGA.1 iwasawaTruncIdeal

/-- The truncated Iwasawa commutative differential graded `ℝ`-algebra `B = A / A^{\ge 3}`
(`arXiv:2304.10296`, Section 2). -/
theorem truncatedIwasawaCDGA :
    TauCeti.IsCommDGAlgebra truncatedIwasawaGrading truncatedIwasawaDiff :=
  truncatedIwasawaDGAlg.isCommDGAlgebra

/-- Canonical quotient morphism `f : A → B = A / A^{\ge 3}` (`arXiv:2304.10296`, Section 2). -/
noncomputable def truncatedIwasawaQuotientHom :
    TauCeti.DGAlgHom iwasawaCDGA.1 truncatedIwasawaCDGA.1 :=
  TauCeti.IsDGIdeal.quotientDGAlgHom iwasawaCDGA.1 iwasawaTruncIdeal

private lemma quotientPiece_degAtLeast_eq_bot {K : Type*} [CommRing K] (m : ℕ) (k p : ℤ)
    (hp : k ≤ p) :
    TauCeti.GradedAlgebra.quotientPiece (degOneGrading K m) (degAtLeastIdeal K m k).asIdeal p =
      ⊥ := by
  rw [eq_bot_iff]
  intro y hy
  obtain ⟨a, ha, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hy
  rw [Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem, TwoSidedIdeal.mem_asIdeal,
    mem_degAtLeastIdeal_iff]
  intro q hq
  have hne : q ≠ p := by omega
  exact Subtype.ext
    (by rw [DirectSum.decompose_of_mem_ne (degOneGrading K m) ha (Ne.symm hne)]; rfl)

private lemma quotientPiece_degAtLeast_injective_of_lt {K : Type*} [CommRing K] (m : ℕ) (k p : ℤ)
    (hp : p < k) {a : ExteriorAlgebra K (Fin m → K)} (ha : a ∈ degOneGrading K m p)
    (hmk : Ideal.Quotient.mk (degAtLeastIdeal K m k).asIdeal a = 0) :
    a = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem, TwoSidedIdeal.mem_asIdeal, mem_degAtLeastIdeal_iff] at hmk
  have hsame := DirectSum.decompose_of_mem_same (degOneGrading K m) ha
  have h0 := hmk p hp
  rw [← hsame, h0, ZeroMemClass.coe_zero]

/-- `B^p = 0` for all `p ≥ 3` (`arXiv:2304.10296`, Section 2). -/
theorem truncatedIwasawaGrading_eq_bot_of_three_le {p : ℤ} (hp : 3 ≤ p) :
    truncatedIwasawaGrading p = ⊥ :=
  quotientPiece_degAtLeast_eq_bot 6 3 p hp

private lemma gradedProj_d_succ_eq_of_mem {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} (hA : TauCeti.IsDGAlgebra 𝒜 d)
    (p : ℤ) (b_raw : A) {y : A} (hy : y ∈ 𝒜 (p + 1)) (hdb : d b_raw = y) :
    d (GradedRing.proj 𝒜 p b_raw) = y := by
  have hcomm := proj_d_succ hA p b_raw
  rw [← hcomm, hdb, GradedRing.proj_apply, DirectSum.decompose_of_mem_same 𝒜 hy]

private lemma mem_truncatedIwasawaGrading_iff (p : ℤ) (x : TruncatedIwasawaAlg) :
    x ∈ truncatedIwasawaGrading p ↔
      ∃ a ∈ degOneGrading ℝ 6 p, Ideal.Quotient.mk iwasawaTruncIdeal.asIdeal a = x :=
  TauCeti.GradedAlgebra.mem_quotientPiece_iff (degOneGrading ℝ 6) iwasawaTruncIdeal.asIdeal

private lemma truncatedIwasawaQuotientHom_h1_inj :
    ∀ z ∈ iwasawaCDGA.1.cohomologyGrading 1,
      truncatedIwasawaQuotientHom.cohomologyMap z = 0 → z = 0 := by
  classical
  let hB : TauCeti.IsDGAlgebra truncatedIwasawaGrading truncatedIwasawaDiff :=
    truncatedIwasawaCDGA.1
  intro z hz hfz
  obtain ⟨a, ha_mem, da, cla⟩ := exists_homog_cocycle_rep iwasawaCDGA.1 hz
  have hfa_bdry : truncatedIwasawaQuotientHom a ∈ LinearMap.range truncatedIwasawaDiff := by
    have hd_fa : truncatedIwasawaDiff (truncatedIwasawaQuotientHom a) = 0 := by
      have hmd := truncatedIwasawaQuotientHom.map_d a
      rw [da, map_zero] at hmd
      exact hmd
    have hcy : truncatedIwasawaQuotientHom.cyclesMap
        ⟨a, iwasawaCDGA.1.mem_cycles.mpr da⟩ =
        ⟨truncatedIwasawaQuotientHom a, hB.mem_cycles.mpr hd_fa⟩ :=
      Subtype.ext (by simp)
    have hmap : truncatedIwasawaQuotientHom.cohomologyMap z =
        Ideal.Quotient.mk hB.boundaries.asIdeal
          ⟨truncatedIwasawaQuotientHom a, hB.mem_cycles.mpr hd_fa⟩ := by
      rw [← cla, truncatedIwasawaQuotientHom.cohomologyMap_mk, hcy]
    have h0 : Ideal.Quotient.mk hB.boundaries.asIdeal
        ⟨truncatedIwasawaQuotientHom a, hB.mem_cycles.mpr hd_fa⟩ = 0 := by
      rw [← hmap]
      exact hfz
    exact hB.mem_boundaries.mp (hB.quotientMk_eq_zero_iff.mp h0)
  obtain ⟨b_raw, hb_raw⟩ := hfa_bdry
  let b : TruncatedIwasawaAlg := GradedRing.proj truncatedIwasawaGrading 0 b_raw
  have hb_mem : b ∈ truncatedIwasawaGrading 0 :=
    (DirectSum.decompose truncatedIwasawaGrading b_raw 0).2
  have hdb : truncatedIwasawaDiff b = truncatedIwasawaQuotientHom a := by
    have hfa_mem : truncatedIwasawaQuotientHom a ∈ truncatedIwasawaGrading ((0 : ℤ) + 1) := by
      have h1 : (0 : ℤ) + 1 = 1 := by decide
      rw [h1]
      exact GradedFunLike.map_mem truncatedIwasawaQuotientHom ha_mem
    exact gradedProj_d_succ_eq_of_mem hB 0 b_raw hfa_mem hb_raw
  obtain ⟨s, hs_mem, hs_eq⟩ := (mem_truncatedIwasawaGrading_iff 0 b).mp hb_mem
  have hdb0 : truncatedIwasawaDiff (Ideal.Quotient.mk iwasawaTruncIdeal.asIdeal s) = 0 := by
    change Ideal.Quotient.mk iwasawaTruncIdeal.asIdeal (iwasawaDiff s) = 0
    rw [iwasawaDiff_eq_zero_on_zero hs_mem, map_zero]
  rw [← hs_eq, hdb0] at hdb
  have ha0 : a = 0 := quotientPiece_degAtLeast_injective_of_lt 6 3 1 (by decide) ha_mem hdb.symm
  rw [← cla]
  simp only [ha0]
  rfl

private lemma truncatedIwasawaQuotientHom_h1_surj :
    ∀ w ∈ truncatedIwasawaCDGA.1.cohomologyGrading 1,
      ∃ z ∈ iwasawaCDGA.1.cohomologyGrading 1,
        truncatedIwasawaQuotientHom.cohomologyMap z = w := by
  let hB : TauCeti.IsDGAlgebra truncatedIwasawaGrading truncatedIwasawaDiff :=
    truncatedIwasawaCDGA.1
  intro w hw
  obtain ⟨y, hy_mem, dy, cly⟩ := exists_homog_cocycle_rep hB hw
  obtain ⟨a, ha_mem, ha_eq⟩ := (mem_truncatedIwasawaGrading_iff 1 y).mp hy_mem
  simp only [← ha_eq] at dy cly
  have hda_mem : iwasawaDiff a ∈ degOneGrading ℝ 6 2 := by
    have h2 : (1 : ℤ) + 1 = 2 := by decide
    rw [← h2]
    exact iwasawaCDGA.1.map_mem ha_mem
  have da : iwasawaDiff a = 0 :=
    quotientPiece_degAtLeast_injective_of_lt 6 3 2 (by decide) hda_mem dy
  refine ⟨Ideal.Quotient.mk iwasawaCDGA.1.boundaries.asIdeal
      ⟨a, iwasawaCDGA.1.mem_cycles.mpr da⟩,
    iwasawaCDGA.1.mem_cohomologyGrading.mpr
      ⟨⟨a, iwasawaCDGA.1.mem_cycles.mpr da⟩, ha_mem, rfl⟩, ?_⟩
  rw [← cly, truncatedIwasawaQuotientHom.cohomologyMap_mk]
  have hcyc : (truncatedIwasawaQuotientHom.cyclesMap
      ⟨a, iwasawaCDGA.1.mem_cycles.mpr da⟩ : hB.cycles) =
      ⟨Ideal.Quotient.mk iwasawaTruncIdeal.asIdeal a, hB.mem_cycles.mpr dy⟩ :=
    Subtype.ext (by
      simp only [TauCeti.DGAlgHom.cyclesMap_apply_coe]
      exact TauCeti.IsDGIdeal.quotientDGAlgHom_apply iwasawaCDGA.1 iwasawaTruncIdeal a)
  exact congrArg (Ideal.Quotient.mk hB.boundaries.asIdeal) hcyc

private lemma truncatedIwasawaQuotientHom_h2_inj :
    ∀ z ∈ iwasawaCDGA.1.cohomologyGrading 2,
      truncatedIwasawaQuotientHom.cohomologyMap z = 0 → z = 0 := by
  classical
  let hB : TauCeti.IsDGAlgebra truncatedIwasawaGrading truncatedIwasawaDiff :=
    truncatedIwasawaCDGA.1
  intro z hz hfz
  obtain ⟨a, ha_mem, da, cla⟩ := exists_homog_cocycle_rep iwasawaCDGA.1 hz
  have hfa_bdry : truncatedIwasawaQuotientHom a ∈ LinearMap.range truncatedIwasawaDiff := by
    have hd_fa : truncatedIwasawaDiff (truncatedIwasawaQuotientHom a) = 0 := by
      have hmd := truncatedIwasawaQuotientHom.map_d a
      rw [da, map_zero] at hmd
      exact hmd
    have hcy : truncatedIwasawaQuotientHom.cyclesMap
        ⟨a, iwasawaCDGA.1.mem_cycles.mpr da⟩ =
        ⟨truncatedIwasawaQuotientHom a, hB.mem_cycles.mpr hd_fa⟩ :=
      Subtype.ext (by simp)
    have h0 : Ideal.Quotient.mk hB.boundaries.asIdeal
        ⟨truncatedIwasawaQuotientHom a, hB.mem_cycles.mpr hd_fa⟩ = 0 := by
      rw [← cla, truncatedIwasawaQuotientHom.cohomologyMap_mk, hcy] at hfz
      exact hfz
    exact hB.mem_boundaries.mp (hB.quotientMk_eq_zero_iff.mp h0)
  obtain ⟨b_raw, hb_raw⟩ := hfa_bdry
  let b : TruncatedIwasawaAlg := GradedRing.proj truncatedIwasawaGrading 1 b_raw
  have hb_mem : b ∈ truncatedIwasawaGrading 1 :=
    (DirectSum.decompose truncatedIwasawaGrading b_raw 1).2
  have hdb : truncatedIwasawaDiff b = truncatedIwasawaQuotientHom a := by
    have hfa_mem : truncatedIwasawaQuotientHom a ∈ truncatedIwasawaGrading ((1 : ℤ) + 1) := by
      have h2 : (1 : ℤ) + 1 = 2 := by decide
      rw [h2]
      exact GradedFunLike.map_mem truncatedIwasawaQuotientHom ha_mem
    exact gradedProj_d_succ_eq_of_mem hB 1 b_raw hfa_mem hb_raw
  obtain ⟨u, hu_mem, hu_eq⟩ := (mem_truncatedIwasawaGrading_iff 1 b).mp hb_mem
  rw [← hu_eq] at hdb
  have hdu_mem : iwasawaDiff u ∈ degOneGrading ℝ 6 2 := by
    have h2 : (1 : ℤ) + 1 = 2 := by decide
    rw [← h2]
    exact iwasawaCDGA.1.map_mem hu_mem
  have hdu_eq : iwasawaDiff u = a :=
    sub_eq_zero.mp
      (quotientPiece_degAtLeast_injective_of_lt 6 3 2 (by decide) (sub_mem hdu_mem ha_mem)
        (by rw [map_sub]; exact sub_eq_zero.mpr hdb))
  rw [← cla, iwasawaCDGA.1.quotientMk_eq_zero_iff,
    iwasawaCDGA.1.mem_boundaries]
  exact ⟨u, hdu_eq⟩

/-- The quotient map `f : A → B = A / A^{\ge 3}` is a 1-quasi-isomorphism
(`arXiv:2304.10296`, Section 2). -/
theorem truncatedIwasawaQuotientHom_isOneQuasiIso :
    IsOneQuasiIso truncatedIwasawaQuotientHom := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨z, hz⟩ ⟨z', hz'⟩ h
    apply Subtype.ext
    apply sub_eq_zero.mp
    refine truncatedIwasawaQuotientHom_h1_inj (z - z') (sub_mem hz hz') ?_
    rw [map_sub, sub_eq_zero]
    exact congrArg Subtype.val h
  · rintro ⟨w, hw⟩
    obtain ⟨z, hz, hzw⟩ := truncatedIwasawaQuotientHom_h1_surj w hw
    exact ⟨⟨z, hz⟩, Subtype.ext hzw⟩
  · rintro ⟨z, hz⟩ ⟨z', hz'⟩ h
    apply Subtype.ext
    apply sub_eq_zero.mp
    refine truncatedIwasawaQuotientHom_h2_inj (z - z') (sub_mem hz hz') ?_
    rw [map_sub, sub_eq_zero]
    exact congrArg Subtype.val h

private lemma truncatedIwasawa_H1_cup_zero_imp_smul
    {z₁ z₂ : truncatedIwasawaCDGA.1.Cohomology}
    (hz₁ : z₁ ∈ truncatedIwasawaCDGA.1.cohomologyGrading 1)
    (hz₂ : z₂ ∈ truncatedIwasawaCDGA.1.cohomologyGrading 1)
    (hz₁_ne : z₁ ≠ 0) (hz₂_ne : z₂ ≠ 0)
    (hcup : z₁ * z₂ = 0) :
    ∃ c : ℝ, z₂ = c • z₁ := by
  obtain ⟨zA₁, hzA₁, hfzA₁'⟩ := truncatedIwasawaQuotientHom_h1_surj z₁ hz₁
  obtain ⟨zA₂, hzA₂, hfzA₂'⟩ := truncatedIwasawaQuotientHom_h1_surj z₂ hz₂
  have hzA₁_ne : zA₁ ≠ 0 := fun h0 ↦ hz₁_ne (by rw [← hfzA₁', h0, map_zero])
  have hzA₂_ne : zA₂ ≠ 0 := fun h0 ↦ hz₂_ne (by rw [← hfzA₂', h0, map_zero])
  have hcupA : zA₁ * zA₂ = 0 := by
    have hmem2 : zA₁ * zA₂ ∈ iwasawaCDGA.1.cohomologyGrading 2 := by
      have h2 : (1 : ℤ) + 1 = 2 := by decide
      rw [← h2]
      exact SetLike.mul_mem_graded hzA₁ hzA₂
    refine truncatedIwasawaQuotientHom_h2_inj (zA₁ * zA₂) hmem2 ?_
    rw [map_mul, hfzA₁', hfzA₂', hcup]
  obtain ⟨c, hc⟩ := iwasawa_H1_cup_eq_zero_imp_smul hzA₁ hzA₂ hzA₁_ne hzA₂_ne hcupA
  refine ⟨c, ?_⟩
  rw [← hfzA₂', ← hfzA₁', hc, map_smul]

/-! ### Remark 2.6 and Corollary 2.4: Uniform and global vanishing of real Massey products on `B` -/

/-- **Remark 2.6 (`arXiv:2304.10296`)**:
On `B = A / A^{\ge 3}`, there exists a cocycle-choosing section `s : H^*(B) →ₗ[ℝ] B` of the
projection `ker(d_B) → H^*(B)` satisfying `s [η̄_i] = η̄_i` (`0 ≤ i < 6`) such that for every
well-defined real `n`-fold Massey product `⟨z_1, ..., z_n⟩` (`n ≥ 3`) of homogeneous classes,
choosing `a_{i,i} = s(z_i)` and `a_{i,j} = 0` for all `i < j` yields a valid defining system
whose Massey cocycle is `0`. -/
theorem truncatedIwasawa_uniform_massey_vanishing :
    ∃ s : truncatedIwasawaCDGA.1.Cohomology →ₗ[ℝ] TruncatedIwasawaAlg,
      (∀ z : truncatedIwasawaCDGA.1.Cohomology,
        truncatedIwasawaDiff (s z) = 0) ∧
      (∀ (z : truncatedIwasawaCDGA.1.Cohomology)
        (hz : truncatedIwasawaDiff (s z) = 0),
        Ideal.Quotient.mk truncatedIwasawaCDGA.1.boundaries.asIdeal
          ⟨s z, truncatedIwasawaCDGA.1.mem_cycles.mpr hz⟩ = z) ∧
      (∀ {p : ℤ} {z : truncatedIwasawaCDGA.1.Cohomology},
        z ∈ truncatedIwasawaCDGA.1.cohomologyGrading p →
        s z ∈ truncatedIwasawaGrading p) ∧
      (∀ i : Fin 6,
        ∀ hi : truncatedIwasawaDiff (truncatedIwasawaQuotientHom (iwasawaGen i)) = 0,
        s (Ideal.Quotient.mk truncatedIwasawaCDGA.1.boundaries.asIdeal
          ⟨truncatedIwasawaQuotientHom (iwasawaGen i),
            truncatedIwasawaCDGA.1.mem_cycles.mpr hi⟩) =
          truncatedIwasawaQuotientHom (iwasawaGen i)) ∧
      (∀ {n : ℕ} (hn : 3 ≤ n) (deg : Fin n → ℤ)
        (z : Fin n → truncatedIwasawaCDGA.1.Cohomology),
        (∀ i : Fin n, z i ∈ truncatedIwasawaCDGA.1.cohomologyGrading (deg i)) →
        truncatedIwasawaCDGA.1.IsMasseyDefined (by omega : 2 ≤ n) deg z →
        let a : Fin n → Fin n → TruncatedIwasawaAlg :=
          fun i j ↦ if i = j then s (z i) else 0
        truncatedIwasawaCDGA.1.IsMasseyDefiningSystem (by omega : 2 ≤ n) deg z a ∧
          truncatedIwasawaCDGA.1.masseyCocycle (by omega : 2 ≤ n) deg a = 0) := by
  classical
  have hB : TauCeti.IsDGAlgebra truncatedIwasawaGrading truncatedIwasawaDiff :=
    truncatedIwasawaCDGA.1
  -- Construct degreewise cocycle sections `s_p : H^p(B) →ₗ[ℝ] B^p`
  have hex_sec (p : ℤ) : ∃ sp : ↥(hB.cohomologyGrading p) →ₗ[ℝ] ↥(truncatedIwasawaGrading p),
      (∀ z, truncatedIwasawaDiff (sp z).1 = 0) ∧
      (∀ (z : ↥(hB.cohomologyGrading p)) (hz : truncatedIwasawaDiff (sp z).1 = 0),
        Ideal.Quotient.mk hB.boundaries.asIdeal ⟨(sp z).1, hB.mem_cycles.mpr hz⟩ = z.1) := by
    let Zp : Submodule ℝ ↥(truncatedIwasawaGrading p) :=
      LinearMap.ker (truncatedIwasawaDiff.domRestrict (truncatedIwasawaGrading p))
    let q : Zp →ₗ[ℝ] ↥(hB.cohomologyGrading p) :=
      { toFun := fun x ↦ ⟨Ideal.Quotient.mk hB.boundaries.asIdeal
          ⟨x.1.1, hB.mem_cycles.mpr x.2⟩,
          hB.mem_cohomologyGrading.mpr
            ⟨⟨x.1.1, hB.mem_cycles.mpr x.2⟩, x.1.2, rfl⟩⟩
        map_add' := fun _ _ ↦ Subtype.ext rfl
        map_smul' := fun _ _ ↦ Subtype.ext rfl }
    have hq_surj : Function.Surjective q := by
      rintro ⟨z, hz⟩
      obtain ⟨b, hb_mem, db, clb⟩ := exists_homog_cocycle_rep hB hz
      exact ⟨⟨⟨b, hb_mem⟩, db⟩, Subtype.ext clb⟩
    obtain ⟨sec, hsec⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hq_surj)
    refine ⟨(Zp.subtype.comp sec), fun z ↦ (sec z).2, fun z _ ↦ ?_⟩
    exact congrArg Subtype.val (LinearMap.congr_fun hsec z)
  choose sp hsp_d hsp_cl using hex_sec
  let s : hB.Cohomology →ₗ[ℝ] TruncatedIwasawaAlg :=
    (DirectSum.toModule ℝ ℤ TruncatedIwasawaAlg
      (fun p ↦ Submodule.subtype (truncatedIwasawaGrading p) |>.comp (sp p))).comp
      (DirectSum.decomposeLinearEquiv hB.cohomologyGrading).toLinearMap
  have hs_homog : ∀ {p : ℤ} {z : hB.Cohomology} (hz : z ∈ hB.cohomologyGrading p),
      s z = (sp p ⟨z, hz⟩).1 := by
    intro p z hz
    simp only [s, LinearMap.comp_apply, LinearEquiv.coe_coe,
      DirectSum.decomposeLinearEquiv_apply]
    have hdec : DirectSum.decompose hB.cohomologyGrading z =
        DirectSum.lof ℝ ℤ (fun i ↦ ↥(hB.cohomologyGrading i)) p ⟨z, hz⟩ := by
      ext q
      by_cases hpq : p = q
      · subst hpq
        simp [DirectSum.decompose_of_mem_same hB.cohomologyGrading hz, DirectSum.lof_eq_of]
      · rw [DirectSum.decompose_of_mem_ne hB.cohomologyGrading hz hpq, DirectSum.lof_eq_of,
          DirectSum.of_eq_of_ne p q _ (Ne.symm hpq)]
        rfl
    rw [hdec, DirectSum.toModule_lof]
    rfl
  have hs_d : ∀ z : hB.Cohomology, truncatedIwasawaDiff (s z) = 0 := by
    intro z
    conv_lhs => rw [← DirectSum.sum_support_decompose hB.cohomologyGrading z]
    rw [map_sum, map_sum]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    rw [hs_homog (DirectSum.decompose hB.cohomologyGrading z p).2]
    exact hsp_d p _
  have hs_cl : ∀ (z : hB.Cohomology) (hz : truncatedIwasawaDiff (s z) = 0),
      Ideal.Quotient.mk hB.boundaries.asIdeal ⟨s z, hB.mem_cycles.mpr hz⟩ = z := by
    intro z _
    conv_rhs => rw [← DirectSum.sum_support_decompose hB.cohomologyGrading z]
    have hs_sum : s z = ∑ p ∈ (DirectSum.decompose hB.cohomologyGrading z).support,
        (sp p ⟨(DirectSum.decompose hB.cohomologyGrading z p : hB.Cohomology),
          (DirectSum.decompose hB.cohomologyGrading z p).2⟩).1 := by
      conv_lhs => rw [← DirectSum.sum_support_decompose hB.cohomologyGrading z]
      rw [map_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      exact hs_homog (DirectSum.decompose hB.cohomologyGrading z p).2
    have hcoe_sum (S : Finset ℤ) (f : ℤ → hB.cycles) :
        ((∑ p ∈ S, f p : hB.cycles) : TruncatedIwasawaAlg) =
          ∑ p ∈ S, (f p : TruncatedIwasawaAlg) := by
      induction S using Finset.induction_on with
      | empty => rfl
      | @insert a S ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact congrArg₂ (· + ·) rfl ih
    have hcy_sum :
        (⟨s z, hB.mem_cycles.mpr (hs_d z)⟩ : hB.cycles) =
        ∑ p ∈ (DirectSum.decompose hB.cohomologyGrading z).support,
          ⟨(sp p ⟨(DirectSum.decompose hB.cohomologyGrading z p : hB.Cohomology),
            (DirectSum.decompose hB.cohomologyGrading z p).2⟩).1,
            hB.mem_cycles.mpr (hsp_d p _)⟩ :=
      Subtype.ext (by rw [hcoe_sum]; exact hs_sum)
    rw [hcy_sum, map_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    exact hsp_cl p _ (hsp_d p _)
  have hs_mem : ∀ {p : ℤ} {z : hB.Cohomology},
      z ∈ hB.cohomologyGrading p → s z ∈ truncatedIwasawaGrading p := fun hz ↦ by
    rw [hs_homog hz]; exact (sp _ ⟨_, hz⟩).2
  have hs_eta : ∀ (i : Fin 6)
      (hi : truncatedIwasawaDiff (truncatedIwasawaQuotientHom (iwasawaGen i)) = 0),
      s (Ideal.Quotient.mk hB.boundaries.asIdeal
        ⟨truncatedIwasawaQuotientHom (iwasawaGen i), hB.mem_cycles.mpr hi⟩) =
        truncatedIwasawaQuotientHom (iwasawaGen i) := by
    intro i hi
    let zη : hB.Cohomology := Ideal.Quotient.mk hB.boundaries.asIdeal
      ⟨truncatedIwasawaQuotientHom (iwasawaGen i), hB.mem_cycles.mpr hi⟩
    have hzη_mem : zη ∈ hB.cohomologyGrading 1 :=
      hB.mem_cohomologyGrading.mpr
        ⟨⟨truncatedIwasawaQuotientHom (iwasawaGen i), hB.mem_cycles.mpr hi⟩,
          GradedFunLike.map_mem truncatedIwasawaQuotientHom (extGen_mem_one ℝ 6 i), rfl⟩
    have hdiff_mem : s zη - truncatedIwasawaQuotientHom (iwasawaGen i) ∈
        truncatedIwasawaGrading 1 :=
      (truncatedIwasawaGrading 1).sub_mem (hs_mem hzη_mem)
        (GradedFunLike.map_mem truncatedIwasawaQuotientHom (extGen_mem_one ℝ 6 i))
    have hdiff_bdry : s zη - truncatedIwasawaQuotientHom (iwasawaGen i) ∈
        LinearMap.range truncatedIwasawaDiff := by
      have hcy_eq : (⟨s zη - truncatedIwasawaQuotientHom (iwasawaGen i),
          hB.mem_cycles.mpr (by rw [map_sub, hs_d, hi, sub_zero])⟩ : hB.cycles) =
        ⟨s zη, hB.mem_cycles.mpr (hs_d zη)⟩ -
          ⟨truncatedIwasawaQuotientHom (iwasawaGen i), hB.mem_cycles.mpr hi⟩ := rfl
      have h0 : Ideal.Quotient.mk hB.boundaries.asIdeal
          ⟨s zη - truncatedIwasawaQuotientHom (iwasawaGen i),
            hB.mem_cycles.mpr (by rw [map_sub, hs_d, hi, sub_zero])⟩ = 0 := by
        rw [hcy_eq, map_sub, hs_cl zη (hs_d zη), sub_self]
      exact hB.mem_boundaries.mp (hB.quotientMk_eq_zero_iff.mp h0)
    obtain ⟨b0_raw, hb0_raw⟩ := hdiff_bdry
    let b0 : TruncatedIwasawaAlg := GradedRing.proj truncatedIwasawaGrading 0 b0_raw
    have hb0_mem : b0 ∈ truncatedIwasawaGrading 0 :=
      (DirectSum.decompose truncatedIwasawaGrading b0_raw 0).2
    have hdb0 : truncatedIwasawaDiff b0 = s zη - truncatedIwasawaQuotientHom (iwasawaGen i) := by
      have hdiff_mem' : s zη - truncatedIwasawaQuotientHom (iwasawaGen i) ∈
          truncatedIwasawaGrading ((0 : ℤ) + 1) := by
        simpa only [zero_add] using hdiff_mem
      exact gradedProj_d_succ_eq_of_mem hB 0 b0_raw hdiff_mem' hb0_raw
    obtain ⟨u0, hu0_mem, hu0_eq⟩ := (mem_truncatedIwasawaGrading_iff 0 b0).mp hb0_mem
    have hdu0 : iwasawaDiff u0 = 0 := by
      change u0 ∈ (LinearMap.range (ExteriorAlgebra.ι ℝ)) ^ (0 : ℤ).toNat at hu0_mem
      rw [Int.toNat_zero, pow_zero, Submodule.one_eq_range] at hu0_mem
      obtain ⟨c, rfl⟩ := hu0_mem
      exact iwasawaCDGA.1.map_algebraMap c
    have hdb0_zero : truncatedIwasawaDiff (Ideal.Quotient.mk iwasawaTruncIdeal.asIdeal u0) = 0 := by
      change Ideal.Quotient.mk iwasawaTruncIdeal.asIdeal (iwasawaDiff u0) = 0
      rw [hdu0, map_zero]
    rw [← hu0_eq, hdb0_zero] at hdb0
    exact sub_eq_zero.mp hdb0.symm
  refine ⟨s, hs_d, hs_cl, @hs_mem, hs_eta, ?_⟩
  intro n hn deg z hz hdef
  dsimp only
  -- Key pairwise vanishing `s(z_k) * s(z_{k+1}) = 0` for every consecutive pair `(k, k+1)`
  have hpair_zero : ∀ k : Fin n, (hk : k.val + 1 < n) →
      s (z k) * s (z ⟨k.val + 1, hk⟩) = 0 := by
    intro k hk
    let k1 : Fin n := ⟨k.val + 1, hk⟩
    by_cases hzk0 : z k = 0
    · rw [hzk0, map_zero, zero_mul]
    by_cases hzk10 : z k1 = 0
    · rw [hzk10, map_zero, mul_zero]
    have hdeg_nonneg : ∀ r : Fin n, z r ≠ 0 → 0 ≤ deg r := by
      intro r hzr
      by_contra hneg
      push Not at hneg
      have hbot : truncatedIwasawaGrading (deg r) = ⊥ := by
        rw [eq_bot_iff]
        intro y hy
        obtain ⟨a, ha, ha_eq⟩ := (mem_truncatedIwasawaGrading_iff (deg r) y).mp hy
        rw [degOneGrading_of_neg ℝ 6 hneg, Submodule.mem_bot] at ha
        rw [← ha_eq, ha, map_zero]; rfl
      have hsr0 : s (z r) = 0 := by
        have hm := hs_mem (hz r)
        rw [hbot, Submodule.mem_bot] at hm
        exact hm
      apply hzr
      rw [← hs_cl (z r) (hs_d (z r))]
      have h0 : (⟨s (z r), hB.mem_cycles.mpr (hs_d (z r))⟩ : hB.cycles) = 0 := Subtype.ext hsr0
      rw [h0, map_zero]
    have hdeg_lt3 : ∀ r : Fin n, z r ≠ 0 → deg r < 3 := by
      intro r hzr
      by_contra hge
      push Not at hge
      have hsr0 : s (z r) = 0 := by
        have hm := hs_mem (hz r)
        rw [truncatedIwasawaGrading_eq_bot_of_three_le hge, Submodule.mem_bot] at hm
        exact hm
      apply hzr
      rw [← hs_cl (z r) (hs_d (z r))]
      have h0 : (⟨s (z r), hB.mem_cycles.mpr (hs_d (z r))⟩ : hB.cycles) = 0 := Subtype.ext hsr0
      rw [h0, map_zero]
    have hcup0 : z k * z k1 = 0 := by
      rw [hB.isMasseyDefined_iff] at hdef
      obtain ⟨b, hSB⟩ := hdef
      have hk_lt : k < k1 := Fin.mk_lt_mk.mpr (by omega)
      have hnot_top : ¬(k.val = 0 ∧ k1.val + 1 = n) := by
        intro ⟨h0, h1⟩; dsimp [k1] at h1; omega
      have hd_pair := hSB.d_val hk_lt hnot_top
      have hIco : Finset.Ico k k1 = {k} := by
        ext r; simp only [Finset.mem_Ico, Finset.mem_singleton, Fin.le_iff_val_le_val,
          Fin.lt_def, Fin.ext_iff, k1]; omega
      rw [hIco, Finset.sum_singleton, TauCeti.IsDGAlgebra.masseyDegree_self] at hd_pair
      have hmin : (⟨min (k.val + 1) (n - 1), by omega⟩ : Fin n) = k1 := by
        ext; dsimp [k1]; omega
      rw [hmin] at hd_pair
      have hcl_k := hSB.diag_class k
      have hcl_k1 := hSB.diag_class k1
      rw [← hcl_k, ← hcl_k1]
      change Ideal.Quotient.mk hB.boundaries.asIdeal
        ⟨b k k * b k1 k1, mul_mem (hSB.diag_mem_cycles k) (hSB.diag_mem_cycles k1)⟩ = 0
      rw [hB.quotientMk_eq_zero_iff, hB.mem_boundaries]
      refine ⟨(deg k).negOnePow • b k k1, ?_⟩
      rw [Units.smul_def, map_zsmul, hd_pair, zsmul_eq_mul, Algebra.smul_def, ← mul_assoc]
      change (algebraMap ℝ TruncatedIwasawaAlg ↑↑(deg k).negOnePow *
          algebraMap ℝ TruncatedIwasawaAlg ↑↑(deg k).negOnePow) *
        (b k k * b k1 k1) = _
      rw [← map_mul, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
        Int.cast_one, map_one, one_mul]
    have hdeg_ne0 : ∀ r : Fin n, z r ≠ 0 →
        (∃ w : hB.Cohomology, w ≠ 0 ∧ (z r * w = 0 ∨ w * z r = 0)) → deg r ≠ 0 := by
      rintro r hzr ⟨w, hw, hzero⟩ hdr0
      have hmem0 : s (z r) ∈ truncatedIwasawaGrading 0 := hdr0 ▸ hs_mem (hz r)
      obtain ⟨u0, hu0_mem, hsu0⟩ := (mem_truncatedIwasawaGrading_iff 0 (s (z r))).mp hmem0
      change u0 ∈ (LinearMap.range (ExteriorAlgebra.ι ℝ)) ^ (0 : ℤ).toNat at hu0_mem
      rw [Int.toNat_zero, pow_zero, Submodule.one_eq_range] at hu0_mem
      obtain ⟨c, rfl⟩ := hu0_mem
      have hc_ne : c ≠ 0 := fun hc0 ↦ hzr (by
        have hcy0 : (⟨s (z r), hB.mem_cycles.mpr (hs_d (z r))⟩ : hB.cycles) = 0 := by
          apply Subtype.ext
          simp only [← hsu0, hc0, map_zero]
          rfl
        rw [← hs_cl (z r) (hs_d (z r)), hcy0, map_zero])
      have hzr_eq : z r = c • (1 : hB.Cohomology) := by
        have hcy_c : (⟨s (z r), hB.mem_cycles.mpr (hs_d (z r))⟩ : hB.cycles) =
            c • (1 : hB.cycles) := by
          apply Subtype.ext
          simp only [← hsu0]
          rw [Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one]
          change truncatedIwasawaQuotientHom (c • (1 : ExteriorAlgebra ℝ (Fin 6 → ℝ))) =
            c • (1 : TruncatedIwasawaAlg)
          rw [map_smul, map_one]
        have hmk_c :
            Ideal.Quotient.mk hB.boundaries.asIdeal (c • (1 : hB.cycles)) =
              c • (1 : hB.Cohomology) := rfl
        rw [← hs_cl (z r) (hs_d (z r)), hcy_c, hmk_c]
      apply hw
      have hcw : c • w = 0 := by
        rcases hzero with h1 | h2
        · simpa [hzr_eq, smul_mul_assoc] using h1
        · simpa [hzr_eq, mul_smul_comm] using h2
      calc w = c⁻¹ • (c • w) := by rw [smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
        _ = 0 := by rw [hcw, smul_zero]
    have hdeg_k_ne0 : deg k ≠ 0 := hdeg_ne0 k hzk0 ⟨z k1, hzk10, Or.inl hcup0⟩
    have hdeg_k1_ne0 : deg k1 ≠ 0 := hdeg_ne0 k1 hzk10 ⟨z k, hzk0, Or.inr hcup0⟩
    have hdk_0 := hdeg_nonneg k hzk0
    have hdk_3 := hdeg_lt3 k hzk0
    have hdk1_0 := hdeg_nonneg k1 hzk10
    have hdk1_3 := hdeg_lt3 k1 hzk10
    by_cases hsum3 : 3 ≤ deg k + deg k1
    · have hprod_mem : s (z k) * s (z k1) ∈ truncatedIwasawaGrading (deg k + deg k1) :=
        SetLike.mul_mem_graded (hs_mem (hz k)) (hs_mem (hz k1))
      rw [truncatedIwasawaGrading_eq_bot_of_three_le hsum3, Submodule.mem_bot] at hprod_mem
      exact hprod_mem
    · have hdk_eq1 : deg k = 1 := by omega
      have hdk1_eq1 : deg k1 = 1 := by omega
      obtain ⟨c, hc⟩ := truncatedIwasawa_H1_cup_zero_imp_smul
        (hdk_eq1 ▸ hz k) (hdk1_eq1 ▸ hz k1) hzk0 hzk10 hcup0
      rw [hc, map_smul, mul_smul_comm]
      have hsq : s (z k) * s (z k) = 0 := by
        have hcomm := TauCeti.IsGradedCommutative.mul_comm_of_mem_one_left
          (hdk_eq1 ▸ hs_mem (hz k)) (hdk_eq1 ▸ hs_mem (hz k))
        rw [show (1 : ℤ).negOnePow = -1 by decide, Units.neg_smul, one_smul] at hcomm
        have h2 : (2 : ℝ) • (s (z k) * s (z k)) = 0 := by
          rw [two_smul]
          exact eq_neg_iff_add_eq_zero.mp hcomm
        exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
      rw [hsq, smul_zero]
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro i j hij hnot
      by_cases heq : i = j
      · subst heq; simpa [TauCeti.IsDGAlgebra.masseyDegree_self] using hs_mem (hz i)
      · simp [heq]
    · intro i
      simp only [↓reduceIte]
      exact ⟨hB.mem_cycles.mpr (hs_d (z i)), hs_cl (z i) (hs_d (z i))⟩
    · intro i j hij hnot
      have hne : i ≠ j := ne_of_lt hij
      simp only [hne, ↓reduceIte, map_zero]
      symm
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      rw [Finset.mem_Ico] at hr
      by_cases hir : i = r
      · subst hir
        have hij_val : i.val < j.val := hij
        have hj_lt : j.val < n := j.isLt
        have hi1 : i.val + 1 < n := by omega
        have hmin : (⟨min (i.val + 1) (n - 1), by omega⟩ : Fin n) = ⟨i.val + 1, hi1⟩ := by
          ext; exact Nat.min_eq_left (by omega)
        rw [hmin]
        by_cases hr1 : (⟨i.val + 1, hi1⟩ : Fin n) = j
        · simp only [↓reduceIte, hr1]
          rw [← hr1, hpair_zero i hi1, smul_zero]
        · simp only [↓reduceIte, ite_eq_right (fun h ↦ absurd h hr1), mul_zero, smul_zero]
      · simp [hir]
  · rw [hB.masseyCocycle_def]
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    rw [Finset.mem_Ico] at hr
    by_cases h0r : (⟨0, by omega⟩ : Fin n) = r
    · have hr1_ne : (⟨min (r.val + 1) (n - 1), by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := by
        intro heq
        have hv := congrArg Fin.val heq
        have hv0 := congrArg Fin.val h0r
        simp at hv hv0
        omega
      simp [h0r, hr1_ne]
    · simp [h0r]

/-- **Corollary 2.4 (`arXiv:2304.10296`)**:
Every real `n`-fold Massey product (`n ≥ 3`) of homogeneous cohomology classes on the truncated
Iwasawa model `B = A / A^{\ge 3}` vanishes. -/
theorem truncatedIwasawa_masseyTrivial {n : ℕ} (hn : 3 ≤ n) (deg : Fin n → ℤ)
    (z : Fin n → truncatedIwasawaCDGA.1.Cohomology)
    (hz : ∀ i : Fin n, z i ∈ truncatedIwasawaCDGA.1.cohomologyGrading (deg i))
    (hdef : truncatedIwasawaCDGA.1.IsMasseyDefined (by omega : 2 ≤ n) deg z) :
    truncatedIwasawaCDGA.1.IsMasseyTrivial (by omega : 2 ≤ n) deg z := by
  obtain ⟨s, _, _, _, _, hunif⟩ := truncatedIwasawa_uniform_massey_vanishing
  obtain ⟨hS, hcoc⟩ := hunif hn deg z hz hdef
  rw [truncatedIwasawaCDGA.1.isMasseyTrivial_iff]
  exact ⟨_, hS, ⟨0, by rw [map_zero, hcoc]⟩⟩

/-! ### Proposition 2.5: Non-formality and non-1-formality of `B` -/

/-- **Proposition 2.5 (`arXiv:2304.10296`, 1-formality)**:
The truncated Iwasawa model `B = A / A^{\ge 3}` is not 1-formal over `ℝ`. -/
theorem truncatedIwasawa_not_isOneFormal :
    ¬ IsOneFormal truncatedIwasawaCDGA.1 := by
  intro h1f
  let fC := truncatedIwasawaQuotientHom.baseChangeRight ℂ
  have hfC : IsOneQuasiIso fC := truncatedIwasawaQuotientHom_isOneQuasiIso.baseChangeRight ℂ
  obtain ⟨hdef, hnot_triv⟩ := iwasawaComplex_tripleMassey_not_trivial
  apply hnot_triv
  have h1 : (Ideal.Quotient.mk (iwasawaCDGA.1.baseChange ℂ).boundaries.asIdeal
      ⟨iwasawaHolForm 0, (iwasawaCDGA.1.baseChange ℂ).mem_cycles.mpr
        iwasawaHolForm_d_zero⟩) ∈
      (iwasawaCDGA.1.baseChange ℂ).cohomologyGrading 1 :=
    (iwasawaCDGA.1.baseChange ℂ).mem_cohomologyGrading.mpr
      ⟨⟨iwasawaHolForm 0, (iwasawaCDGA.1.baseChange ℂ).mem_cycles.mpr
        iwasawaHolForm_d_zero⟩, iwasawaHolForm_mem_one 0, rfl⟩
  have h2 : (Ideal.Quotient.mk (iwasawaCDGA.1.baseChange ℂ).boundaries.asIdeal
      ⟨iwasawaHolForm 1, (iwasawaCDGA.1.baseChange ℂ).mem_cycles.mpr
        iwasawaHolForm_d_one⟩) ∈
      (iwasawaCDGA.1.baseChange ℂ).cohomologyGrading 1 :=
    (iwasawaCDGA.1.baseChange ℂ).mem_cohomologyGrading.mpr
      ⟨⟨iwasawaHolForm 1, (iwasawaCDGA.1.baseChange ℂ).mem_cycles.mpr
        iwasawaHolForm_d_one⟩, iwasawaHolForm_mem_one 1, rfl⟩
  rw [isTripleMasseyTrivial_iff_of_isOneQuasiIso_deg_one fC hfC h1 h1 h2]
  apply h1f.baseChange_allTripleMasseyTrivial_deg_one
    (GradedFunLike.map_mem fC.cohomologyMap h1)
    (GradedFunLike.map_mem fC.cohomologyMap h1)
    (GradedFunLike.map_mem fC.cohomologyMap h2)
  exact (isTripleMasseyDefined_iff_of_isOneQuasiIso_deg_one fC hfC h1 h1 h2).mp hdef

/-- **Proposition 2.5 (`arXiv:2304.10296`)**:
The truncated Iwasawa model `B = A / A^{\ge 3}` is not formal over `ℝ`. -/
theorem truncatedIwasawa_not_isFormal :
    ¬ truncatedIwasawaCDGA.1.IsFormal :=
  fun hform ↦ truncatedIwasawa_not_isOneFormal (isOneFormal_of_isFormal hform)

/-- **Section 2 (`arXiv:2304.10296`, Theorem 1.1(1))**:
Upon complexification `B ⊗_ℝ ℂ` of the truncated Iwasawa model `B = A / A^{\ge 3}`, there exist
degree-`1` cohomology classes whose triple Massey product is well-defined and non-trivial. -/
theorem truncatedIwasawaComplex_exists_nonTrivial_tripleMassey :
    ∃ z₁ z₂ z₃ : (truncatedIwasawaCDGA.1.baseChange ℂ).Cohomology,
      z₁ ∈ (truncatedIwasawaCDGA.1.baseChange ℂ).cohomologyGrading 1 ∧
      z₂ ∈ (truncatedIwasawaCDGA.1.baseChange ℂ).cohomologyGrading 1 ∧
      z₃ ∈ (truncatedIwasawaCDGA.1.baseChange ℂ).cohomologyGrading 1 ∧
      (truncatedIwasawaCDGA.1.baseChange ℂ).IsMasseyDefined (by omega : 2 ≤ 3) ![1, 1, 1]
        ![z₁, z₂, z₃] ∧
      ¬ (truncatedIwasawaCDGA.1.baseChange ℂ).IsMasseyTrivial (by omega : 2 ≤ 3) ![1, 1, 1]
        ![z₁, z₂, z₃] := by
  let fC := truncatedIwasawaQuotientHom.baseChangeRight ℂ
  have hfC : IsOneQuasiIso fC := truncatedIwasawaQuotientHom_isOneQuasiIso.baseChangeRight ℂ
  obtain ⟨hdef, hnot_triv⟩ := iwasawaComplex_tripleMassey_not_trivial
  let φ₁ : (iwasawaCDGA.1.baseChange ℂ).Cohomology :=
    Ideal.Quotient.mk (iwasawaCDGA.1.baseChange ℂ).boundaries.asIdeal
      ⟨iwasawaHolForm 0, (iwasawaCDGA.1.baseChange ℂ).mem_cycles.mpr iwasawaHolForm_d_zero⟩
  let φ₂ : (iwasawaCDGA.1.baseChange ℂ).Cohomology :=
    Ideal.Quotient.mk (iwasawaCDGA.1.baseChange ℂ).boundaries.asIdeal
      ⟨iwasawaHolForm 1, (iwasawaCDGA.1.baseChange ℂ).mem_cycles.mpr iwasawaHolForm_d_one⟩
  have h1 : φ₁ ∈ (iwasawaCDGA.1.baseChange ℂ).cohomologyGrading 1 :=
    (iwasawaCDGA.1.baseChange ℂ).mem_cohomologyGrading.mpr
      ⟨⟨iwasawaHolForm 0, (iwasawaCDGA.1.baseChange ℂ).mem_cycles.mpr iwasawaHolForm_d_zero⟩,
        iwasawaHolForm_mem_one 0, rfl⟩
  have h2 : φ₂ ∈ (iwasawaCDGA.1.baseChange ℂ).cohomologyGrading 1 :=
    (iwasawaCDGA.1.baseChange ℂ).mem_cohomologyGrading.mpr
      ⟨⟨iwasawaHolForm 1, (iwasawaCDGA.1.baseChange ℂ).mem_cycles.mpr iwasawaHolForm_d_one⟩,
        iwasawaHolForm_mem_one 1, rfl⟩
  refine ⟨fC.cohomologyMap φ₁, fC.cohomologyMap φ₁, fC.cohomologyMap φ₂,
    GradedFunLike.map_mem fC.cohomologyMap h1,
    GradedFunLike.map_mem fC.cohomologyMap h1,
    GradedFunLike.map_mem fC.cohomologyMap h2,
    (isTripleMasseyDefined_iff_of_isOneQuasiIso_deg_one fC hfC h1 h1 h2).mp hdef,
    ?_⟩
  rw [← isTripleMasseyTrivial_iff_of_isOneQuasiIso_deg_one fC hfC h1 h1 h2]
  exact hnot_triv

end TruncatedIwasawa

end Papers.arxiv_2304_10296
