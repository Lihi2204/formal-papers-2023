module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Aleksandar Milivojevic, "On the behavior of Massey products under field extension",
arXiv:2304.10296, https://arxiv.org/abs/2304.10296 (J. Pure Appl. Algebra 2024,
DOI: https://doi.org/10.1016/j.jpaa.2024.107645). Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2304_10296.TruncatedIwasawa

/-!
# Rational Descent of the Truncated Iwasawa Model and `H × H` (Section 2, Example 2.7)

This module formalizes:

1. **Rational descent of `B` (`rationalTruncatedIwasawaCDGA`,
   `rationalTruncatedIwasawa_baseChange_equiv`)**:
   The rational CDGA $B' = A' / (A')^{\ge 3}$ over $\mathbb{Q}$ satisfying
   $B' \otimes_{\mathbb{Q}} \mathbb{R} \simeq B$ (`arXiv:2304.10296`, Section 2).
2. **Example 2.7 (`heisenbergProdCDGA`, `heisenbergProd_complex_equiv_iwasawa`,
   `heisenbergProd_tripleMassey_not_trivial`, `heisenbergProd_not_hasDGQuasiIsoZigZag_iwasawa`)**:
   The real minimal model $C = (\Lambda(x_1, x_2, x_3, y_1, y_2, y_3), dx_3 = x_1x_2,
   dy_3 = y_1y_2)$ of the product $H \times H$ of two Heisenberg manifolds satisfies
   $C \otimes_{\mathbb{R}} \mathbb{C} \simeq A \otimes_{\mathbb{R}} \mathbb{C}$, while $C$
   carries the non-trivial real triple Massey product $\langle [x_1], [x_1], [x_2] \rangle$ and
   hence is not connected to $A$ by any zig-zag of real CDGA quasi-isomorphisms.

## Formalization Notes

None.
-/

public section

open scoped DirectSum TensorProduct Finset

namespace Papers.arxiv_2304_10296

/-! ### Rational model `B'` over `ℚ` with `B' ⊗[ℚ] ℝ ≃ B` -/

section RationalModel

private lemma extGen_mul_mem_two' (K : Type*) [CommRing K] (m : ℕ) (i j : Fin m) :
    extGen K m i * extGen K m j ∈ degOneGrading K m 2 := by
  have h := SetLike.mul_mem_graded (extGen_mem_one K m i) (extGen_mem_one K m j)
  simpa only [show (1 : ℤ) + 1 = 2 by decide] using h

private lemma mem_degAtLeastIdeal_iff' {K : Type*} [CommRing K] {m : ℕ} {k : ℤ}
    {x : ExteriorAlgebra K (Fin m → K)} :
    x ∈ degAtLeastIdeal K m k ↔ x ∈ degAtLeastSubmodule K m k :=
  mem_degAtLeastIdeal_iff

private lemma degOneGrading_zero_eq_range_algebraMap' (K : Type*) [CommRing K] (m : ℕ) :
    degOneGrading K m 0 =
      LinearMap.range (Algebra.linearMap K (ExteriorAlgebra K (Fin m → K))) := by
  rw [degOneGrading_of_nonneg K m le_rfl]
  simp [Submodule.one_eq_range]

private lemma mem_degOneGrading_one_iff_sum' (K : Type*) [CommRing K] (m : ℕ)
    (x : ExteriorAlgebra K (Fin m → K)) :
    x ∈ degOneGrading K m 1 ↔ ∃ c : Fin m → K, x = ∑ i : Fin m, c i • extGen K m i := by
  have hspan : degOneGrading K m 1 = Submodule.span K (Set.range (extGen K m)) := by
    simp only [degOneGrading_of_nonneg K m (by decide : (0 : ℤ) ≤ 1),
      show (1 : ℤ).toNat = 1 by decide, pow_one,
      LinearMap.range_eq_map, ← (Pi.basisFun K (Fin m)).span_eq, Submodule.map_span]
    congr 1; ext y; simp [extGen_def]
  rw [hspan, Finsupp.mem_span_range_iff_exists_finsupp]
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨fun i ↦ f i, by simp [Finsupp.sum_fintype]⟩
  · rintro ⟨c, rfl⟩
    exact ⟨Finsupp.equivFunOnFinite.symm c, by simp [Finsupp.sum_fintype]⟩

/-- Generator differentials over `ℚ` for the rational minimal model `A'` of the Iwasawa
manifold. -/
noncomputable def rationalIwasawaDGen : Fin 6 → ExteriorAlgebra ℚ (Fin 6 → ℚ)
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 0
  | ⟨4, _⟩ => extGen ℚ 6 0 * extGen ℚ 6 2 - extGen ℚ 6 1 * extGen ℚ 6 3
  | ⟨5, _⟩ => extGen ℚ 6 1 * extGen ℚ 6 2 + extGen ℚ 6 0 * extGen ℚ 6 3

theorem rationalIwasawaDGen_mem (i : Fin 6) :
    rationalIwasawaDGen i ∈ degOneGrading ℚ 6 2 := by
  fin_cases i
  · exact zero_mem _
  · exact zero_mem _
  · exact zero_mem _
  · exact zero_mem _
  · exact sub_mem (extGen_mul_mem_two' ℚ 6 0 2) (extGen_mul_mem_two' ℚ 6 1 3)
  · exact add_mem (extGen_mul_mem_two' ℚ 6 1 2) (extGen_mul_mem_two' ℚ 6 0 3)

/-- Rational differential `d_{A'}` on `ExteriorAlgebra ℚ (Fin 6 → ℚ)`. -/
noncomputable def rationalIwasawaDiff :
    ExteriorAlgebra ℚ (Fin 6 → ℚ) →ₗ[ℚ] ExteriorAlgebra ℚ (Fin 6 → ℚ) :=
  degOneExteriorDiff ℚ 6 rationalIwasawaDGen rationalIwasawaDGen_mem

theorem rationalIwasawaDGen_sq (i : Fin 6) :
    rationalIwasawaDiff (rationalIwasawaDGen i) = 0 := by
  have h0123 : ∀ r : Fin 6, r.val < 4 → rationalIwasawaDiff (extGen ℚ 6 r) = 0 := by
    intro r hr
    fin_cases r <;> simp at hr <;>
      simp [rationalIwasawaDiff, degOneExteriorDiff_extGen, rationalIwasawaDGen]
  have hprod : ∀ r s : Fin 6, r.val < 4 → s.val < 4 →
      rationalIwasawaDiff (extGen ℚ 6 r * extGen ℚ 6 s) = 0 := by
    intro r s hr hs
    rw [rationalIwasawaDiff, degOneExteriorDiff_leibniz ℚ 6 rationalIwasawaDGen
      rationalIwasawaDGen_mem (extGen_mem_one ℚ 6 r)]
    change rationalIwasawaDiff (extGen ℚ 6 r) * extGen ℚ 6 s +
      (1 : ℤ).negOnePow • (extGen ℚ 6 r * rationalIwasawaDiff (extGen ℚ 6 s)) = 0
    rw [h0123 r hr, h0123 s hs, zero_mul, mul_zero, smul_zero, add_zero]
  fin_cases i
  · simp [rationalIwasawaDGen]
  · simp [rationalIwasawaDGen]
  · simp [rationalIwasawaDGen]
  · simp [rationalIwasawaDGen]
  · simp [rationalIwasawaDGen, map_sub, hprod]
  · simp [rationalIwasawaDGen, map_add, hprod]

/-- The rational minimal model `A'` of the Iwasawa manifold over `ℚ`. -/
theorem rationalIwasawaCDGA :
    TauCeti.IsCommDGAlgebra (degOneGrading ℚ 6) rationalIwasawaDiff :=
  isCommDGAlgebra_degOneExterior ℚ 6 rationalIwasawaDGen rationalIwasawaDGen_mem
    rationalIwasawaDGen_sq

/-- Differential graded ideal `(A')^{\ge 3}` over `ℚ`. -/
noncomputable abbrev rationalTruncIdeal : TwoSidedIdeal (ExteriorAlgebra ℚ (Fin 6 → ℚ)) :=
  degAtLeastIdeal ℚ 6 3

private lemma decompose_finset_sum' {ι : Type*} {K : Type*} [CommRing K]
    (m : ℕ) (s : Finset ι) (f : ι → ExteriorAlgebra K (Fin m → K)) (p : ℤ) :
    DirectSum.decompose (degOneGrading K m) (∑ i ∈ s, f i) p =
      ∑ i ∈ s, DirectSum.decompose (degOneGrading K m) (f i) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, DirectSum.decompose_add, DFinsupp.add_apply,
      Finset.sum_insert ha, ih]

instance instIsDGIdealRationalTruncIdeal :
    TauCeti.IsDGIdeal (degOneGrading ℚ 6) rationalIwasawaDiff rationalTruncIdeal where
  isHomogeneous q x hx := by
    rw [TwoSidedIdeal.mem_asIdeal, mem_degAtLeastIdeal_iff'] at hx ⊢
    intro p hp
    by_cases hpq : p = q
    · subst hpq
      have hsame := DirectSum.decompose_of_mem_same (degOneGrading ℚ 6)
        (DirectSum.decompose (degOneGrading ℚ 6) x p).2
      exact Subtype.ext (hsame.trans (congrArg Subtype.val (hx p hp)))
    · exact Subtype.ext (by
        rw [DirectSum.decompose_of_mem_ne (degOneGrading ℚ 6)
          (DirectSum.decompose (degOneGrading ℚ 6) x q).2 (Ne.symm hpq)]
        rfl)
  map_mem {x} hx := by
    classical
    rw [mem_degAtLeastIdeal_iff'] at hx ⊢
    intro p hp
    conv_lhs =>
      rw [← DirectSum.sum_support_decompose (degOneGrading ℚ 6) x, map_sum,
        decompose_finset_sum']
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases hr : r < 3
    · simp [hx r hr, ZeroMemClass.coe_zero]
    · have hmem := rationalIwasawaCDGA.1.map_mem
        (DirectSum.decompose (degOneGrading ℚ 6) x r).2
      have hne : p ≠ r + 1 := by omega
      exact Subtype.ext (by
        rw [DirectSum.decompose_of_mem_ne (degOneGrading ℚ 6) hmem (Ne.symm hne)]
        rfl)

/-- Carrier type of the rational truncated Iwasawa CDGA `B' = A' / (A')^{\ge 3}` over `ℚ`. -/
abbrev RationalTruncatedIwasawaAlg :=
  ExteriorAlgebra ℚ (Fin 6 → ℚ) ⧸ rationalTruncIdeal.asIdeal

/-- Canonical `ℤ`-grading on `B' = A' / (A')^{\ge 3}`. -/
noncomputable abbrev rationalTruncatedIwasawaGrading :
    ℤ → Submodule ℚ RationalTruncatedIwasawaAlg :=
  TauCeti.GradedAlgebra.quotientPiece (degOneGrading ℚ 6) rationalTruncIdeal.asIdeal

noncomputable instance instGradedAlgebraRationalTruncatedIwasawa :
    GradedAlgebra rationalTruncatedIwasawaGrading :=
  TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece (degOneGrading ℚ 6) rationalTruncIdeal.asIdeal
    instIsDGIdealRationalTruncIdeal.isHomogeneous

/-- Descended differential on `B' = A' / (A')^{\ge 3}`. -/
noncomputable def rationalTruncatedIwasawaDiff :
    RationalTruncatedIwasawaAlg →ₗ[ℚ] RationalTruncatedIwasawaAlg :=
  TauCeti.IsDGIdeal.quotientDifferential (𝒜 := degOneGrading ℚ 6) (d := rationalIwasawaDiff)
    rationalTruncIdeal

/-- The rational truncated Iwasawa CDGA `B' = A' / (A')^{\ge 3}` over `ℚ`
(`arXiv:2304.10296`, Section 2). -/
theorem rationalTruncatedIwasawaCDGA :
    TauCeti.IsCommDGAlgebra rationalTruncatedIwasawaGrading rationalTruncatedIwasawaDiff :=
  have hdg : TauCeti.IsDGAlgebra rationalTruncatedIwasawaGrading rationalTruncatedIwasawaDiff :=
    TauCeti.IsDGIdeal.isDGAlgebra_quotient rationalIwasawaCDGA.1 rationalTruncIdeal
  have : TauCeti.IsGradedCommutative rationalTruncatedIwasawaGrading :=
    have := rationalIwasawaCDGA.2
    TauCeti.IsGradedCommutative.of_surjective_mem
      (Ideal.Quotient.mkₐ ℚ rationalTruncIdeal.asIdeal)
      (fun _ _ hy ↦ (TauCeti.GradedAlgebra.mem_quotientPiece_iff
        (degOneGrading ℚ 6) rationalTruncIdeal.asIdeal).mp hy)
  hdg.isCommDGAlgebra

private lemma isGradedCommutative_baseChange {K F A : Type*} [CommRing K] [CommRing F]
    [Algebra K F] [Ring A] [Algebra K A] {𝒜 : ℤ → Submodule K A}
    [TauCeti.IsGradedCommutative 𝒜] :
    TauCeti.IsGradedCommutative (fun p ↦ (𝒜 p).baseChange F) where
  mul_comm_koszul {p q x y} hx hy := by
    obtain ⟨ux, rfl⟩ := Submodule.toBaseChange_surjective' F (𝒜 p) hx
    obtain ⟨uy, rfl⟩ := Submodule.toBaseChange_surjective' F (𝒜 q) hy
    induction ux with
    | tmul s₁ a₁ =>
      induction uy with
      | tmul s₂ a₂ =>
        rw [Submodule.coe_toBaseChange_tmul, Submodule.coe_toBaseChange_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          mul_comm s₁ s₂, TauCeti.IsGradedCommutative.mul_comm_koszul a₁.2 a₂.2]
        exact TensorProduct.tmul_smul (p * q).negOnePow (s₂ * s₁) (a₂.1 * a₁.1)
      | add y₁ y₂ hy₁ hy₂ =>
        have hadd :
            (⟨↑(Submodule.toBaseChange F (𝒜 q) (y₁ + y₂)), hy⟩ : (𝒜 q).baseChange F) =
              Submodule.toBaseChange F (𝒜 q) y₁ + Submodule.toBaseChange F (𝒜 q) y₂ :=
          Subtype.ext (map_add _ y₁ y₂)
        have hcoe : (↑(Submodule.toBaseChange F (𝒜 q) (y₁ + y₂)) : F ⊗[K] A) =
            (Submodule.toBaseChange F (𝒜 q) y₁ : F ⊗[K] A) +
              (Submodule.toBaseChange F (𝒜 q) y₂ : F ⊗[K] A) :=
          congrArg Subtype.val hadd
        rw [hcoe, mul_add, add_mul, smul_add, hy₁ (Submodule.toBaseChange F (𝒜 q) y₁).2,
          hy₂ (Submodule.toBaseChange F (𝒜 q) y₂).2]
    | add x₁ x₂ hx₁ hx₂ =>
      have hadd :
          (⟨↑(Submodule.toBaseChange F (𝒜 p) (x₁ + x₂)), hx⟩ : (𝒜 p).baseChange F) =
            Submodule.toBaseChange F (𝒜 p) x₁ + Submodule.toBaseChange F (𝒜 p) x₂ :=
          Subtype.ext (map_add _ x₁ x₂)
      have hcoe : (↑(Submodule.toBaseChange F (𝒜 p) (x₁ + x₂)) : F ⊗[K] A) =
          (Submodule.toBaseChange F (𝒜 p) x₁ : F ⊗[K] A) +
            (Submodule.toBaseChange F (𝒜 p) x₂ : F ⊗[K] A) :=
        congrArg Subtype.val hadd
      rw [hcoe, add_mul, mul_add, smul_add, hx₁ (Submodule.toBaseChange F (𝒜 p) x₁).2,
        hx₂ (Submodule.toBaseChange F (𝒜 p) x₂).2]

private lemma toRealExt_mem_degOneGrading
    (toRealExt : ExteriorAlgebra ℚ (Fin 6 → ℚ) →ₐ[ℚ] ExteriorAlgebra ℝ (Fin 6 → ℝ))
    (htoRealExt_gen : ∀ i : Fin 6, toRealExt (extGen ℚ 6 i) = iwasawaGen i)
    {p : ℤ} {a : ExteriorAlgebra ℚ (Fin 6 → ℚ)} (ha : a ∈ degOneGrading ℚ 6 p) :
    toRealExt a ∈ degOneGrading ℝ 6 p := by
  by_cases hp : 0 ≤ p
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, (n : ℤ) = p := ⟨p.toNat, Int.toNat_of_nonneg hp⟩
    rw [degOneGrading_of_nonneg ℚ 6 (Nat.cast_nonneg n), Int.toNat_natCast] at ha
    clear hp
    induction ha using Submodule.pow_induction_on_left' with
    | algebraMap c =>
      simp only [Nat.cast_zero, Algebra.algebraMap_eq_smul_one]
      rw [map_smul, map_one]
      exact Submodule.smul_mem _ _ (SetLike.one_mem_graded (degOneGrading ℝ 6))
    | add u₁ u₂ _ _ _ ih₁ ih₂ =>
      rw [map_add]; exact add_mem ih₁ ih₂
    | mem_mul u hu k y' _ ih =>
      obtain ⟨v, rfl⟩ := hu
      have hv : ExteriorAlgebra.ι ℚ v = ∑ i : Fin 6, v i • extGen ℚ 6 i := by
        simp only [extGen_def, ← map_smul, ← map_sum]
        exact congrArg (ExteriorAlgebra.ι ℚ) (funext fun j ↦ by simp [Pi.single_apply])
      have hv_mem : toRealExt (ExteriorAlgebra.ι ℚ v) ∈ degOneGrading ℝ 6 1 := by
        rw [hv, map_sum]
        refine Submodule.sum_mem _ fun i _ ↦ ?_
        rw [map_smul, ← IsScalarTower.algebraMap_smul ℝ (v i), htoRealExt_gen]
        exact Submodule.smul_mem _ _ (extGen_mem_one ℝ 6 i)
      rw [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, add_comm, map_mul]
      exact SetLike.mul_mem_graded hv_mem ih
  · push Not at hp
    rw [degOneGrading_of_neg ℚ 6 hp, Submodule.mem_bot] at ha
    subst ha; simp

private lemma fromRealExt_sq_zero_aux
    (v : Fin 6 → ℝ) :
    (∑ i : Fin 6, v i ⊗ₜ[ℚ] Ideal.Quotient.mk rationalTruncIdeal.asIdeal (extGen ℚ 6 i)) *
      (∑ i : Fin 6, v i ⊗ₜ[ℚ] Ideal.Quotient.mk rationalTruncIdeal.asIdeal (extGen ℚ 6 i)) = 0 := by
  have : TauCeti.IsGradedCommutative rationalTruncatedIwasawaGrading :=
    rationalTruncatedIwasawaCDGA.2
  have : TauCeti.IsGradedCommutative
      (fun p ↦ (rationalTruncatedIwasawaGrading p).baseChange ℝ) :=
    isGradedCommutative_baseChange
  have hmem1 : (∑ i : Fin 6, v i ⊗ₜ[ℚ]
      Ideal.Quotient.mk rationalTruncIdeal.asIdeal (extGen ℚ 6 i)) ∈
      (rationalTruncatedIwasawaGrading 1).baseChange ℝ :=
    Submodule.sum_mem _ fun i _ ↦ Submodule.tmul_mem_baseChange_of_mem (v i)
      (TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ (extGen_mem_one ℚ 6 i))
  rw [← sq]
  exact TauCeti.sq_eq_zero_of_odd_of_invertible_two
    (𝒜 := fun p ↦ (rationalTruncatedIwasawaGrading p).baseChange ℝ) (R := ℝ) odd_one hmem1

private lemma fromRealExt_mem_aux
    (fromRealExt : ExteriorAlgebra ℝ (Fin 6 → ℝ) →ₐ[ℝ] ℝ ⊗[ℚ] RationalTruncatedIwasawaAlg)
    (hfromRealExt_gen : ∀ i : Fin 6, fromRealExt (iwasawaGen i) =
      (1 : ℝ) ⊗ₜ[ℚ] Ideal.Quotient.mk rationalTruncIdeal.asIdeal (extGen ℚ 6 i))
    {p : ℤ} {a : ExteriorAlgebra ℝ (Fin 6 → ℝ)} (ha : a ∈ degOneGrading ℝ 6 p) :
    fromRealExt a ∈ (rationalTruncatedIwasawaGrading p).baseChange ℝ := by
  let ℬ : ℤ → Submodule ℝ (ℝ ⊗[ℚ] RationalTruncatedIwasawaAlg) :=
    fun q ↦ (rationalTruncatedIwasawaGrading q).baseChange ℝ
  have : GradedAlgebra ℬ := inferInstance
  change fromRealExt a ∈ ℬ p
  by_cases hp : 0 ≤ p
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, (n : ℤ) = p := ⟨p.toNat, Int.toNat_of_nonneg hp⟩
    rw [degOneGrading_of_nonneg ℝ 6 (Nat.cast_nonneg n), Int.toNat_natCast] at ha
    clear hp
    induction ha using Submodule.pow_induction_on_left' with
    | algebraMap c =>
      rw [Nat.cast_zero, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ c (SetLike.one_mem_graded ℬ)
    | add u₁ u₂ _ _ _ ih₁ ih₂ =>
      rw [map_add]; exact add_mem ih₁ ih₂
    | mem_mul u hu k y' _ ih =>
      obtain ⟨v, rfl⟩ := hu
      have hv : ExteriorAlgebra.ι ℝ v = ∑ i : Fin 6, v i • iwasawaGen i := by
        simp only [iwasawaGen_def, extGen_def, ← map_smul, ← map_sum]
        exact congrArg (ExteriorAlgebra.ι ℝ) (funext fun j ↦ by simp [Pi.single_apply])
      have hv_mem : fromRealExt (ExteriorAlgebra.ι ℝ v) ∈ ℬ 1 := by
        rw [hv, map_sum]
        refine Submodule.sum_mem _ fun i _ ↦ ?_
        rw [map_smul, hfromRealExt_gen]
        exact Submodule.smul_mem _ _
          (Submodule.tmul_mem_baseChange_of_mem (1 : ℝ)
            (TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ (extGen_mem_one ℚ 6 i)))
      have hmul : fromRealExt (ExteriorAlgebra.ι ℝ v * y') ∈ ℬ (1 + (k : ℤ)) := by
        rw [map_mul]
        exact SetLike.mul_mem_graded hv_mem ih
      have hdeg : (1 : ℤ) + (k : ℤ) = ((k.succ : ℕ) : ℤ) := by
        rw [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, add_comm]
      rwa [hdeg] at hmul
  · push Not at hp
    rw [degOneGrading_of_neg ℝ 6 hp, Submodule.mem_bot] at ha
    subst ha; simp

private noncomputable def truncToRealExt :
    ExteriorAlgebra ℚ (Fin 6 → ℚ) →ₐ[ℚ] ExteriorAlgebra ℝ (Fin 6 → ℝ) :=
  ExteriorAlgebra.lift ℚ
    ⟨{ toFun := fun v ↦ ExteriorAlgebra.ι ℝ (fun i ↦ (v i : ℝ))
       map_add' := fun u v ↦ by
         rw [← map_add]; congr 1; ext i; simp
       map_smul' := fun c v ↦ by
         rw [RingHom.id_apply]
         have hcv : (fun i : Fin 6 ↦ ((c • v) i : ℝ)) =
             (c : ℝ) • (fun i : Fin 6 ↦ (v i : ℝ)) := by
           ext i; simp
         rw [hcv, map_smul]; rfl },
     fun v ↦ ExteriorAlgebra.ι_sq_zero _⟩

private lemma truncToRealExt_gen (i : Fin 6) :
    truncToRealExt (extGen ℚ 6 i) = iwasawaGen i := by
  dsimp [truncToRealExt]; simp only [extGen_def, iwasawaGen_def]
  rw [ExteriorAlgebra.lift_ι_apply]
  refine congrArg (ExteriorAlgebra.ι ℝ) (funext fun j ↦ ?_)
  by_cases hji : j = i
  · subst hji; simp
  · simp [hji]

private lemma truncToRealExt_mem {p : ℤ} {a : ExteriorAlgebra ℚ (Fin 6 → ℚ)}
    (ha : a ∈ degOneGrading ℚ 6 p) : truncToRealExt a ∈ degOneGrading ℝ 6 p :=
  toRealExt_mem_degOneGrading truncToRealExt truncToRealExt_gen ha

private lemma truncToRealExt_smul (c : ℚ) (x : ExteriorAlgebra ℚ (Fin 6 → ℚ)) :
    truncToRealExt (c • x) = (c : ℝ) • truncToRealExt x := by
  rw [map_smul, ← IsScalarTower.algebraMap_smul ℝ c]
  rfl

private lemma truncToRealExt_d (a : ExteriorAlgebra ℚ (Fin 6 → ℚ)) :
    iwasawaDiff (truncToRealExt a) = truncToRealExt (rationalIwasawaDiff a) := by
  induction a using CliffordAlgebra.left_induction with
  | algebraMap c =>
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply ℚ ℝ (ExteriorAlgebra ℝ (Fin 6 → ℝ))]
    have h0 : rationalIwasawaDiff (algebraMap ℚ _ c) = 0 := by
      dsimp [rationalIwasawaDiff]
      exact degOneExteriorDiff_algebraMap ℚ 6 rationalIwasawaDGen rationalIwasawaDGen_mem c
    have h0R : iwasawaDiff (algebraMap ℝ _ (algebraMap ℚ ℝ c)) = 0 := by
      dsimp [iwasawaDiff_def]
      exact degOneExteriorDiff_algebraMap ℝ 6 iwasawaDGen iwasawaDGen_mem (algebraMap ℚ ℝ c)
    rw [h0, h0R, map_zero]
  | add u v ihu ihv =>
    rw [map_add, map_add, ihu, ihv, map_add, map_add]
  | ι_mul y v ihy =>
    have hv : ExteriorAlgebra.ι ℚ v = ∑ i : Fin 6, v i • extGen ℚ 6 i := by
      simp only [extGen_def, ← map_smul, ← map_sum]
      exact congrArg (ExteriorAlgebra.ι ℚ) (funext fun j ↦ by simp [Pi.single_apply])
    have hv1 : ExteriorAlgebra.ι ℚ v ∈ degOneGrading ℚ 6 1 := ι_mem_degOneGrading_one ℚ 6 v
    have htv1 : truncToRealExt (ExteriorAlgebra.ι ℚ v) ∈ degOneGrading ℝ 6 1 :=
      truncToRealExt_mem hv1
    rw [map_mul, iwasawaDiff_def, degOneExteriorDiff_leibniz ℝ 6 iwasawaDGen iwasawaDGen_mem htv1,
      rationalIwasawaDiff, degOneExteriorDiff_leibniz ℚ 6 rationalIwasawaDGen
        rationalIwasawaDGen_mem hv1]
    change iwasawaDiff (truncToRealExt (ExteriorAlgebra.ι ℚ v)) * truncToRealExt y +
      (1 : ℤ).negOnePow •
        (truncToRealExt (ExteriorAlgebra.ι ℚ v) * iwasawaDiff (truncToRealExt y)) =
      truncToRealExt (rationalIwasawaDiff (ExteriorAlgebra.ι ℚ v) * y +
        (1 : ℤ).negOnePow • (ExteriorAlgebra.ι ℚ v * rationalIwasawaDiff y))
    have hd_v : iwasawaDiff (truncToRealExt (ExteriorAlgebra.ι ℚ v)) =
        truncToRealExt (rationalIwasawaDiff (ExteriorAlgebra.ι ℚ v)) := by
      rw [hv, map_sum, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [truncToRealExt_smul, map_smul, map_smul, truncToRealExt_smul, truncToRealExt_gen,
        iwasawaDiff_gen, rationalIwasawaDiff, degOneExteriorDiff_extGen]
      congr 1
      fin_cases i <;>
        simp [rationalIwasawaDGen, truncToRealExt_gen, iwasawaGen_def]
    rw [map_add, map_mul, Units.smul_def, Units.smul_def, map_zsmul, map_mul, hd_v, ihy]

private noncomputable def truncMkReal :
    ExteriorAlgebra ℝ (Fin 6 → ℝ) →ₐ[ℝ] TruncatedIwasawaAlg :=
  Ideal.Quotient.mkₐ ℝ iwasawaTruncIdeal.asIdeal

private noncomputable def truncBaseChangeFwd :
    ℝ ⊗[ℚ] RationalTruncatedIwasawaAlg →ₐ[ℝ] TruncatedIwasawaAlg :=
  let instAlgQ : Algebra ℚ TruncatedIwasawaAlg :=
    Algebra.compHom TruncatedIwasawaAlg (algebraMap ℚ ℝ)
  let toBRing : RationalTruncatedIwasawaAlg →+* TruncatedIwasawaAlg :=
    Ideal.Quotient.lift rationalTruncIdeal.asIdeal
      (truncMkReal.toRingHom.comp truncToRealExt.toRingHom)
      (fun a ha ↦ by
        classical
        rw [TwoSidedIdeal.mem_asIdeal, mem_degAtLeastIdeal_iff'] at ha
        change (Ideal.Quotient.mk iwasawaTruncIdeal.asIdeal) (truncToRealExt a) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]
        have hmem_at : truncToRealExt a ∈ degAtLeastIdeal ℝ 6 3 := by
          rw [mem_degAtLeastIdeal_iff']
          intro p hp
          conv_lhs =>
            rw [← DirectSum.sum_support_decompose (degOneGrading ℚ 6) a, map_sum,
              decompose_finset_sum']
          refine Finset.sum_eq_zero fun r _ ↦ ?_
          by_cases hr : r < 3
          · simp [ha r hr, ZeroMemClass.coe_zero]
          · have hmem := truncToRealExt_mem (DirectSum.decompose (degOneGrading ℚ 6) a r).2
            have hne : p ≠ r := by omega
            exact Subtype.ext (by
              rw [DirectSum.decompose_of_mem_ne (degOneGrading ℝ 6) hmem (Ne.symm hne)]
              rfl)
        exact TwoSidedIdeal.mem_asIdeal.mpr hmem_at)
  let toB : @AlgHom ℚ RationalTruncatedIwasawaAlg TruncatedIwasawaAlg _ _ _ _ instAlgQ :=
    { toBRing with
      commutes' := fun r ↦ by
        change truncMkReal (truncToRealExt (algebraMap ℚ _ r)) =
          algebraMap ℝ TruncatedIwasawaAlg (algebraMap ℚ ℝ r)
        rw [AlgHom.commutes, IsScalarTower.algebraMap_apply ℚ ℝ (ExteriorAlgebra ℝ (Fin 6 → ℝ)),
          AlgHom.commutes] }
  let instTower : IsScalarTower ℚ ℝ TruncatedIwasawaAlg :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  Algebra.TensorProduct.lift
    (Algebra.ofId ℝ TruncatedIwasawaAlg) toB (fun r x ↦ Algebra.commutes r (toB x))

private lemma truncBaseChangeFwd_tmul (r : ℝ) (a : ExteriorAlgebra ℚ (Fin 6 → ℚ)) :
    truncBaseChangeFwd (r ⊗ₜ[ℚ] Ideal.Quotient.mk rationalTruncIdeal.asIdeal a) =
      r • truncMkReal (truncToRealExt a) :=
  (Algebra.smul_def r (truncMkReal (truncToRealExt a))).symm

private noncomputable def truncFromRealExt :
    ExteriorAlgebra ℝ (Fin 6 → ℝ) →ₐ[ℝ] ℝ ⊗[ℚ] RationalTruncatedIwasawaAlg :=
  ExteriorAlgebra.lift ℝ
    ⟨{ toFun := fun v ↦ ∑ i : Fin 6, v i ⊗ₜ[ℚ]
          Ideal.Quotient.mk rationalTruncIdeal.asIdeal (extGen ℚ 6 i)
       map_add' := fun u v ↦ by
         simp only [Pi.add_apply, TensorProduct.add_tmul, Finset.sum_add_distrib]
       map_smul' := fun c v ↦ by
         simp only [Pi.smul_apply, TensorProduct.smul_tmul',
           Finset.smul_sum, RingHom.id_apply, smul_eq_mul] },
     fromRealExt_sq_zero_aux⟩

private lemma truncFromRealExt_gen (i : Fin 6) :
    truncFromRealExt (iwasawaGen i) =
      (1 : ℝ) ⊗ₜ[ℚ] Ideal.Quotient.mk rationalTruncIdeal.asIdeal (extGen ℚ 6 i) := by
  rw [iwasawaGen_def, extGen_def]
  unfold truncFromRealExt
  rw [ExteriorAlgebra.lift_ι_apply]
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single i (fun b _ hb ↦ by simp [hb])
    (fun h ↦ absurd (Finset.mem_univ i) h)]
  simp

private lemma truncFromRealExt_mem {p : ℤ} {a : ExteriorAlgebra ℝ (Fin 6 → ℝ)}
    (ha : a ∈ degOneGrading ℝ 6 p) :
    truncFromRealExt a ∈ (rationalTruncatedIwasawaGrading p).baseChange ℝ :=
  fromRealExt_mem_aux truncFromRealExt truncFromRealExt_gen ha

private noncomputable def truncBaseChangeBwd :
    TruncatedIwasawaAlg →ₐ[ℝ] ℝ ⊗[ℚ] RationalTruncatedIwasawaAlg :=
  Ideal.Quotient.liftₐ iwasawaTruncIdeal.asIdeal truncFromRealExt
    (fun a ha ↦ by
      classical
      rw [TwoSidedIdeal.mem_asIdeal] at ha
      have ha' : a ∈ degAtLeastSubmodule ℝ 6 3 := mem_degAtLeastIdeal_iff'.mp ha
      rw [← DirectSum.sum_support_decompose (degOneGrading ℝ 6) a, map_sum]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      by_cases hp : p < 3
      · simp [ha' p hp, ZeroMemClass.coe_zero]
      · push Not at hp
        have hm := truncFromRealExt_mem (DirectSum.decompose (degOneGrading ℝ 6) a p).2
        have hbot : rationalTruncatedIwasawaGrading p = ⊥ := by
          rw [rationalTruncatedIwasawaGrading, TauCeti.GradedAlgebra.quotientPiece_eq_bot_iff]
          intro y hy
          rw [TwoSidedIdeal.mem_asIdeal, mem_degAtLeastIdeal_iff']
          intro q hq
          have hne : q ≠ p := by omega
          exact Subtype.ext (by
            rw [DirectSum.decompose_of_mem_ne (degOneGrading ℚ 6) hy (Ne.symm hne)]
            rfl)
        rw [hbot, Submodule.baseChange_bot, Submodule.mem_bot] at hm
        exact hm)

private lemma truncBaseChangeFwd_bwd (y : TruncatedIwasawaAlg) :
    truncBaseChangeFwd (truncBaseChangeBwd y) = y := by
  obtain ⟨a, rfl⟩ := (Ideal.Quotient.mk_surjective : Function.Surjective truncMkReal) y
  change truncBaseChangeFwd (truncFromRealExt a) = truncMkReal a
  induction a using CliffordAlgebra.left_induction with
  | algebraMap c =>
    rw [AlgHom.commutes, AlgHom.commutes]
    rfl
  | add u v ihu ihv =>
    rw [map_add, map_add, map_add, ihu, ihv]
  | ι_mul z v ihz =>
    have hv : ExteriorAlgebra.ι ℝ v = ∑ i : Fin 6, v i • iwasawaGen i := by
      simp only [iwasawaGen_def, extGen_def, ← map_smul, ← map_sum]
      exact congrArg (ExteriorAlgebra.ι ℝ) (funext fun j ↦ by simp [Pi.single_apply])
    rw [map_mul, map_mul, map_mul, ihz, hv, map_sum, map_sum, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, map_smul, map_smul, truncFromRealExt_gen, truncBaseChangeFwd_tmul,
      one_smul, truncToRealExt_gen]

private lemma truncBaseChangeBwd_fwd (x : ℝ ⊗[ℚ] RationalTruncatedIwasawaAlg) :
    truncBaseChangeBwd (truncBaseChangeFwd x) = x := by
  induction x with
  | tmul r y =>
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [truncBaseChangeFwd_tmul, map_smul]
    have h1 : truncBaseChangeBwd (truncMkReal (truncToRealExt a)) =
        (1 : ℝ) ⊗ₜ[ℚ] Ideal.Quotient.mk rationalTruncIdeal.asIdeal a := by
      change truncFromRealExt (truncToRealExt a) = _
      induction a using CliffordAlgebra.left_induction with
      | algebraMap c =>
        rw [AlgHom.commutes, IsScalarTower.algebraMap_apply ℚ ℝ (ExteriorAlgebra ℝ (Fin 6 → ℝ)),
          AlgHom.commutes,
          show Ideal.Quotient.mk rationalTruncIdeal.asIdeal (algebraMap ℚ _ c) =
            c • (1 : RationalTruncatedIwasawaAlg) by
              simp [Algebra.algebraMap_eq_smul_one]; rfl,
          TensorProduct.tmul_smul, ← IsScalarTower.algebraMap_smul ℝ c,
          TensorProduct.smul_tmul', smul_eq_mul, mul_one, Algebra.TensorProduct.algebraMap_apply]
        rfl
      | add u v ihu ihv =>
        rw [map_add, map_add, map_add, TensorProduct.tmul_add, ihu, ihv]
      | ι_mul z v ihz =>
        have hv : ExteriorAlgebra.ι ℚ v = ∑ i : Fin 6, v i • extGen ℚ 6 i := by
          simp only [extGen_def, ← map_smul, ← map_sum]
          exact congrArg (ExteriorAlgebra.ι ℚ) (funext fun j ↦ by simp [Pi.single_apply])
        rw [map_mul, map_mul, map_mul, ihz, hv, map_sum, map_sum, map_sum, Finset.sum_mul,
          Finset.sum_mul]
        have hsum_tmul : ∀ s : Finset (Fin 6),
            (1 : ℝ) ⊗ₜ[ℚ] ∑ i ∈ s,
              (Ideal.Quotient.mk rationalTruncIdeal.asIdeal (v i • extGen ℚ 6 i) *
                Ideal.Quotient.mk rationalTruncIdeal.asIdeal z) =
            ∑ i ∈ s, (1 : ℝ) ⊗ₜ[ℚ]
              (Ideal.Quotient.mk rationalTruncIdeal.asIdeal (v i • extGen ℚ 6 i) *
                Ideal.Quotient.mk rationalTruncIdeal.asIdeal z) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih => simp [ha, TensorProduct.tmul_add, ih]
        rw [hsum_tmul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, ← IsScalarTower.algebraMap_smul ℝ (v i), map_smul]
        change (v i : ℝ) • truncFromRealExt (truncToRealExt (extGen ℚ 6 i)) *
            ((1 : ℝ) ⊗ₜ[ℚ] Ideal.Quotient.mk rationalTruncIdeal.asIdeal z) =
          (1 : ℝ) ⊗ₜ[ℚ]
            ((v i • Ideal.Quotient.mk rationalTruncIdeal.asIdeal (extGen ℚ 6 i)) *
              Ideal.Quotient.mk rationalTruncIdeal.asIdeal z)
        rw [truncToRealExt_gen, truncFromRealExt_gen,
          smul_mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
          smul_mul_assoc, TensorProduct.smul_tmul', ← TensorProduct.smul_tmul]
        congr 1
    rw [h1, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

private lemma truncBaseChangeFwd_mem {p : ℤ} {x : ℝ ⊗[ℚ] RationalTruncatedIwasawaAlg}
    (hx : x ∈ (rationalTruncatedIwasawaGrading p).baseChange ℝ) :
    truncBaseChangeFwd x ∈ truncatedIwasawaGrading p := by
  obtain ⟨y, rfl⟩ := Submodule.toBaseChange_surjective' ℝ (rationalTruncatedIwasawaGrading p) hx
  clear hx
  induction y with
  | tmul r a =>
    obtain ⟨a, ha⟩ := a
    obtain ⟨u, hu_mem, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp ha
    rw [Submodule.coe_toBaseChange_tmul]
    change truncBaseChangeFwd (r ⊗ₜ[ℚ] Ideal.Quotient.mk rationalTruncIdeal.asIdeal u) ∈
      truncatedIwasawaGrading p
    rw [truncBaseChangeFwd_tmul]
    exact Submodule.smul_mem _ r
      (TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ (truncToRealExt_mem hu_mem))
  | add y₁ y₂ hy₁ hy₂ =>
    simp only [Submodule.coe_add, map_add]
    exact add_mem hy₁ hy₂

private lemma truncBaseChangeFwd_map_d (x : ℝ ⊗[ℚ] RationalTruncatedIwasawaAlg) :
    truncatedIwasawaDiff (truncBaseChangeFwd x) =
      truncBaseChangeFwd (rationalTruncatedIwasawaDiff.baseChange ℝ x) := by
  induction x with
  | tmul r y =>
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [LinearMap.baseChange_tmul]
    change truncatedIwasawaDiff
      (truncBaseChangeFwd (r ⊗ₜ[ℚ] Ideal.Quotient.mk rationalTruncIdeal.asIdeal a)) =
      truncBaseChangeFwd (r ⊗ₜ[ℚ] Ideal.Quotient.mk rationalTruncIdeal.asIdeal
        (rationalIwasawaDiff a))
    rw [truncBaseChangeFwd_tmul, truncBaseChangeFwd_tmul, map_smul]
    congr 1
    change truncMkReal (iwasawaDiff (truncToRealExt a)) =
      truncMkReal (truncToRealExt (rationalIwasawaDiff a))
    rw [truncToRealExt_d]
  | add x y hx hy =>
    simp only [map_add] at hx hy ⊢
    rw [hx, hy]

/-- Base change of `B'` from `ℚ` to `ℝ` recovers `B`: `B' ⊗[ℚ] ℝ ≃ B` as DG `ℝ`-algebras
(`arXiv:2304.10296`, Section 2). -/
noncomputable def rationalTruncatedIwasawa_baseChange_equiv :
    TauCeti.DGAlgEquiv
      (rationalTruncatedIwasawaCDGA.1.baseChange ℝ)
      truncatedIwasawaCDGA.1 where
  toAlgEquiv := AlgEquiv.ofAlgHom truncBaseChangeFwd truncBaseChangeBwd
    (AlgHom.ext truncBaseChangeFwd_bwd) (AlgHom.ext truncBaseChangeBwd_fwd)
  map_mem' hx := truncBaseChangeFwd_mem hx
  map_d' x := truncBaseChangeFwd_map_d x

end RationalModel

/-! ### Example 2.7: Product of two Heisenberg manifolds `H × H` -/

section ExampleHeisenbergProd

/-- Generator differentials for the real minimal model
`C = (Λ(x₁, x₂, x₃, y₁, y₂, y₃), dx₃ = x₁x₂, dy₃ = y₁y₂)` of `H × H`
(`arXiv:2304.10296`, Example 2.7). Here `0, 1, 2` correspond to `x₁, x₂, x₃` and
`3, 4, 5` correspond to `y₁, y₂, y₃`. -/
noncomputable def heisenbergProdDGen : Fin 6 → ExteriorAlgebra ℝ (Fin 6 → ℝ)
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => extGen ℝ 6 0 * extGen ℝ 6 1
  | ⟨3, _⟩ => 0
  | ⟨4, _⟩ => 0
  | ⟨5, _⟩ => extGen ℝ 6 3 * extGen ℝ 6 4

theorem heisenbergProdDGen_mem (i : Fin 6) :
    heisenbergProdDGen i ∈ degOneGrading ℝ 6 2 := by
  fin_cases i
  · exact zero_mem _
  · exact zero_mem _
  · exact extGen_mul_mem_two' ℝ 6 0 1
  · exact zero_mem _
  · exact zero_mem _
  · exact extGen_mul_mem_two' ℝ 6 3 4

/-- Differential `d_C` on the real minimal model `C` of `H × H`. -/
noncomputable def heisenbergProdDiff :
    ExteriorAlgebra ℝ (Fin 6 → ℝ) →ₗ[ℝ] ExteriorAlgebra ℝ (Fin 6 → ℝ) :=
  degOneExteriorDiff ℝ 6 heisenbergProdDGen heisenbergProdDGen_mem

@[simp]
theorem heisenbergProdDiff_gen (i : Fin 6) :
    heisenbergProdDiff (extGen ℝ 6 i) = heisenbergProdDGen i :=
  degOneExteriorDiff_extGen ℝ 6 heisenbergProdDGen heisenbergProdDGen_mem i

theorem heisenbergProdDGen_sq (i : Fin 6) :
    heisenbergProdDiff (heisenbergProdDGen i) = 0 := by
  have hclosed : ∀ r : Fin 6, r ≠ 2 → r ≠ 5 → heisenbergProdDiff (extGen ℝ 6 r) = 0 := by
    intro r hr2 hr5
    fin_cases r <;> simp at hr2 hr5 <;> simp [heisenbergProdDGen]
  have hprod : ∀ r s : Fin 6, r ≠ 2 → r ≠ 5 → s ≠ 2 → s ≠ 5 →
      heisenbergProdDiff (extGen ℝ 6 r * extGen ℝ 6 s) = 0 := by
    intro r s hr2 hr5 hs2 hs5
    rw [heisenbergProdDiff, degOneExteriorDiff_leibniz ℝ 6 heisenbergProdDGen
      heisenbergProdDGen_mem (extGen_mem_one ℝ 6 r)]
    change heisenbergProdDiff (extGen ℝ 6 r) * extGen ℝ 6 s +
      (1 : ℤ).negOnePow • (extGen ℝ 6 r * heisenbergProdDiff (extGen ℝ 6 s)) = 0
    rw [hclosed r hr2 hr5, hclosed s hs2 hs5, zero_mul, mul_zero, smul_zero, add_zero]
  fin_cases i
  · simp [heisenbergProdDGen]
  · simp [heisenbergProdDGen]
  · simp [heisenbergProdDGen, hprod]
  · simp [heisenbergProdDGen]
  · simp [heisenbergProdDGen]
  · simp [heisenbergProdDGen, hprod]

/-- The real minimal CDGA model `C = (Λ(x₁,x₂,x₃,y₁,y₂,y₃), dx₃ = x₁x₂, dy₃ = y₁y₂)` of the
product `H × H` of two Heisenberg manifolds (`arXiv:2304.10296`, Example 2.7). -/
theorem heisenbergProdCDGA :
    TauCeti.IsCommDGAlgebra (degOneGrading ℝ 6) heisenbergProdDiff :=
  isCommDGAlgebra_degOneExterior ℝ 6 heisenbergProdDGen heisenbergProdDGen_mem
    heisenbergProdDGen_sq

private lemma liftHeisenbergProdC_sq_zero
    (g : Fin 6 → ℂ ⊗[ℝ] ExteriorAlgebra ℝ (Fin 6 → ℝ))
    (hg : ∀ i : Fin 6, g i ∈ (degOneGrading ℝ 6 1).baseChange ℂ) (v : Fin 6 → ℝ) :
    (∑ i : Fin 6, (v i : ℂ) • g i) * (∑ i : Fin 6, (v i : ℂ) • g i) = 0 := by
  let _ := heisenbergProdCDGA.2
  let _ : TauCeti.IsGradedCommutative (fun p ↦ (degOneGrading ℝ 6 p).baseChange ℂ) :=
    isGradedCommutative_baseChange
  have hx : (∑ i : Fin 6, (v i : ℂ) • g i) ∈ (degOneGrading ℝ 6 1).baseChange ℂ :=
    Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hg i)
  rw [← sq]
  exact TauCeti.sq_eq_zero_of_odd_of_invertible_two
    (𝒜 := fun p ↦ (degOneGrading ℝ 6 p).baseChange ℂ) (R := ℂ) odd_one hx

/-- Universal algebra endomorphism of `ℂ ⊗[ℝ] Λ(ℝ⁶)` lifting a choice of `6` degree-`1` images. -/
noncomputable def liftHeisenbergProdC
    (g : Fin 6 → ℂ ⊗[ℝ] ExteriorAlgebra ℝ (Fin 6 → ℝ))
    (hg : ∀ i : Fin 6, g i ∈ (degOneGrading ℝ 6 1).baseChange ℂ) :
    ℂ ⊗[ℝ] ExteriorAlgebra ℝ (Fin 6 → ℝ) →ₐ[ℂ] ℂ ⊗[ℝ] ExteriorAlgebra ℝ (Fin 6 → ℝ) :=
  let toLin : (Fin 6 → ℝ) →ₗ[ℝ] ℂ ⊗[ℝ] ExteriorAlgebra ℝ (Fin 6 → ℝ) :=
    { toFun := fun v ↦ ∑ i : Fin 6, (v i : ℂ) • g i
      map_add' := fun u v ↦ by
        simp only [Pi.add_apply, Complex.ofReal_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r v ↦ by
        simp only [RingHom.id_apply, Finset.smul_sum, Pi.smul_apply, smul_eq_mul,
          Complex.ofReal_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [mul_smul]
        rfl }
  let toExt : ExteriorAlgebra ℝ (Fin 6 → ℝ) →ₐ[ℝ] ℂ ⊗[ℝ] ExteriorAlgebra ℝ (Fin 6 → ℝ) :=
    ExteriorAlgebra.lift ℝ ⟨toLin, liftHeisenbergProdC_sq_zero g hg⟩
  Algebra.TensorProduct.lift (Algebra.ofId ℂ _) toExt
    (fun _ _ ↦ Algebra.commutes _ _)

private lemma liftHeisenbergProdC_gen
    (g : Fin 6 → ℂ ⊗[ℝ] ExteriorAlgebra ℝ (Fin 6 → ℝ))
    (hg : ∀ i : Fin 6, g i ∈ (degOneGrading ℝ 6 1).baseChange ℂ) (i : Fin 6) :
    liftHeisenbergProdC g hg ((1 : ℂ) ⊗ₜ[ℝ] extGen ℝ 6 i) = g i :=
  (Algebra.TensorProduct.lift_tmul (Algebra.ofId ℂ _) _
    (fun _ _ ↦ Algebra.commutes _ _) (1 : ℂ) (extGen ℝ 6 i)).trans (by
    simp only [extGen_def, ExteriorAlgebra.lift_ι_apply, map_one, one_mul,
      LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single i (fun b _ hb ↦ by simp [hb])
      (fun h ↦ absurd (Finset.mem_univ i) h)]
    simp)

private lemma heisenberg_1_alg (r : ℝ) :
    (1 : ℂ) ⊗ₜ[ℝ] (algebraMap ℝ (ExteriorAlgebra ℝ (Fin 6 → ℝ)) r) =
      algebraMap ℂ (ℂ ⊗[ℝ] ExteriorAlgebra ℝ (Fin 6 → ℝ)) (r : ℂ) := by
  rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul,
    ← IsScalarTower.algebraMap_smul ℂ r, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rfl

private lemma liftHeisenbergProdC_mem
    (g : Fin 6 → ℂ ⊗[ℝ] ExteriorAlgebra ℝ (Fin 6 → ℝ))
    (hg : ∀ i, g i ∈ (degOneGrading ℝ 6 1).baseChange ℂ) {p : ℤ}
    {x : ℂ ⊗[ℝ] ExteriorAlgebra ℝ (Fin 6 → ℝ)} (hx : x ∈ (degOneGrading ℝ 6 p).baseChange ℂ) :
    liftHeisenbergProdC g hg x ∈ (degOneGrading ℝ 6 p).baseChange ℂ := by
  let ℬ : ℤ → Submodule ℂ (ℂ ⊗[ℝ] ExteriorAlgebra ℝ (Fin 6 → ℝ)) :=
    fun q ↦ (degOneGrading ℝ 6 q).baseChange ℂ
  change liftHeisenbergProdC g hg x ∈ ℬ p
  obtain ⟨y, rfl⟩ := Submodule.toBaseChange_surjective' ℂ (degOneGrading ℝ 6 p) hx
  clear hx
  induction y with
  | tmul c a =>
    obtain ⟨a, ha⟩ := a
    rw [Submodule.coe_toBaseChange_tmul]
    have hca : c ⊗ₜ[ℝ] a = c • ((1 : ℂ) ⊗ₜ[ℝ] a) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hca, map_smul]
    refine Submodule.smul_mem _ c ?_
    clear hca c
    by_cases hp : 0 ≤ p
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, (n : ℤ) = p := ⟨p.toNat, Int.toNat_of_nonneg hp⟩
      rw [degOneGrading_of_nonneg ℝ 6 (Nat.cast_nonneg n), Int.toNat_natCast] at ha
      clear hp
      induction ha using Submodule.pow_induction_on_left' with
      | algebraMap r =>
        rw [Nat.cast_zero, heisenberg_1_alg r, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem _ _
          (Submodule.tmul_mem_baseChange_of_mem (1 : ℂ)
            (SetLike.one_mem_graded (degOneGrading ℝ 6)))
      | add u₁ u₂ _ _ _ ih₁ ih₂ =>
        rw [TensorProduct.tmul_add, map_add]
        exact add_mem ih₁ ih₂
      | mem_mul u hu k y' _ ih =>
        obtain ⟨v, rfl⟩ := hu
        have hv : ExteriorAlgebra.ι ℝ v = ∑ i : Fin 6, v i • extGen ℝ 6 i := by
          simp only [extGen_def, ← map_smul, ← map_sum]
          exact congrArg (ExteriorAlgebra.ι ℝ) (funext fun j ↦ by simp [Pi.single_apply])
        have hv_mem : liftHeisenbergProdC g hg ((1 : ℂ) ⊗ₜ[ℝ] ExteriorAlgebra.ι ℝ v) ∈
            ℬ 1 := by
          rw [hv, TensorProduct.tmul_sum, map_sum]
          refine Submodule.sum_mem _ fun i _ ↦ ?_
          rw [TensorProduct.tmul_smul, ← IsScalarTower.algebraMap_smul ℂ (v i),
            map_smul, liftHeisenbergProdC_gen g hg]
          exact Submodule.smul_mem _ _ (hg i)
        have hmul : liftHeisenbergProdC g hg ((1 : ℂ) ⊗ₜ[ℝ] (ExteriorAlgebra.ι ℝ v * y')) ∈
            ℬ (1 + (k : ℤ)) := by
          rw [show (1 : ℂ) ⊗ₜ[ℝ] (ExteriorAlgebra.ι ℝ v * y') =
              ((1 : ℂ) ⊗ₜ[ℝ] ExteriorAlgebra.ι ℝ v) * ((1 : ℂ) ⊗ₜ[ℝ] y') by
              rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul],
            map_mul]
          exact SetLike.mul_mem_graded hv_mem ih
        have hdeg : (1 : ℤ) + (k : ℤ) = ((k.succ : ℕ) : ℤ) := by
          rw [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, add_comm]
        rwa [hdeg] at hmul
    · push Not at hp
      rw [degOneGrading_of_neg ℝ 6 hp, Submodule.mem_bot] at ha
      rw [ha, TensorProduct.tmul_zero, map_zero]
      exact zero_mem _
  | add y₁ y₂ ihy₁ ihy₂ =>
    simp only [Submodule.coe_add, map_add]
    exact add_mem ihy₁ ihy₂

/-- **Example 2.7 (`arXiv:2304.10296`, complex isomorphism)**:
The complexified model `C ⊗[ℝ] ℂ` of `H × H` is isomorphic as a complex CDGA to the complexified
Iwasawa model `A ⊗[ℝ] ℂ` via `x_j ↦ φ_j = η_{2j-1} + i η_{2j}` and
`y_j ↦ φ̄_j = η_{2j-1} - i η_{2j}` (`j = 1, 2, 3`). -/
noncomputable def heisenbergProd_complex_equiv_iwasawa :
    TauCeti.DGAlgEquiv
      (heisenbergProdCDGA.1.baseChange ℂ)
      (iwasawaCDGA.1.baseChange ℂ) := by
  let fwdGen : Fin 6 → ℂ ⊗[ℝ] ExteriorAlgebra ℝ (Fin 6 → ℝ)
    | ⟨0, _⟩ => (1 : ℂ) ⊗ₜ[ℝ] iwasawaGen 0 + Complex.I ⊗ₜ[ℝ] iwasawaGen 1
    | ⟨1, _⟩ => (1 : ℂ) ⊗ₜ[ℝ] iwasawaGen 2 + Complex.I ⊗ₜ[ℝ] iwasawaGen 3
    | ⟨2, _⟩ => (1 : ℂ) ⊗ₜ[ℝ] iwasawaGen 4 + Complex.I ⊗ₜ[ℝ] iwasawaGen 5
    | ⟨3, _⟩ => (1 : ℂ) ⊗ₜ[ℝ] iwasawaGen 0 - Complex.I ⊗ₜ[ℝ] iwasawaGen 1
    | ⟨4, _⟩ => (1 : ℂ) ⊗ₜ[ℝ] iwasawaGen 2 - Complex.I ⊗ₜ[ℝ] iwasawaGen 3
    | ⟨5, _⟩ => (1 : ℂ) ⊗ₜ[ℝ] iwasawaGen 4 - Complex.I ⊗ₜ[ℝ] iwasawaGen 5
  have hfwdGen_mem (i : Fin 6) : fwdGen i ∈ (degOneGrading ℝ 6 1).baseChange ℂ := by
    fin_cases i <;>
      dsimp [fwdGen] <;>
      exact add_mem (Submodule.tmul_mem_baseChange_of_mem _ (extGen_mem_one ℝ 6 _))
        (Submodule.tmul_mem_baseChange_of_mem _ (extGen_mem_one ℝ 6 _))
  let bwdGen : Fin 6 → ℂ ⊗[ℝ] ExteriorAlgebra ℝ (Fin 6 → ℝ)
    | ⟨0, _⟩ => (1 / 2 : ℂ) ⊗ₜ[ℝ] extGen ℝ 6 0 + (1 / 2 : ℂ) ⊗ₜ[ℝ] extGen ℝ 6 3
    | ⟨1, _⟩ => (-(Complex.I / 2)) ⊗ₜ[ℝ] extGen ℝ 6 0 + (Complex.I / 2) ⊗ₜ[ℝ] extGen ℝ 6 3
    | ⟨2, _⟩ => (1 / 2 : ℂ) ⊗ₜ[ℝ] extGen ℝ 6 1 + (1 / 2 : ℂ) ⊗ₜ[ℝ] extGen ℝ 6 4
    | ⟨3, _⟩ => (-(Complex.I / 2)) ⊗ₜ[ℝ] extGen ℝ 6 1 + (Complex.I / 2) ⊗ₜ[ℝ] extGen ℝ 6 4
    | ⟨4, _⟩ => (1 / 2 : ℂ) ⊗ₜ[ℝ] extGen ℝ 6 2 + (1 / 2 : ℂ) ⊗ₜ[ℝ] extGen ℝ 6 5
    | ⟨5, _⟩ => (-(Complex.I / 2)) ⊗ₜ[ℝ] extGen ℝ 6 2 + (Complex.I / 2) ⊗ₜ[ℝ] extGen ℝ 6 5
  have hbwdGen_mem (i : Fin 6) : bwdGen i ∈ (degOneGrading ℝ 6 1).baseChange ℂ := by
    fin_cases i <;>
      dsimp [bwdGen] <;>
      exact add_mem (Submodule.tmul_mem_baseChange_of_mem _ (extGen_mem_one ℝ 6 _))
        (Submodule.tmul_mem_baseChange_of_mem _ (extGen_mem_one ℝ 6 _))
  let fwd := liftHeisenbergProdC fwdGen hfwdGen_mem
  let bwd := liftHeisenbergProdC bwdGen hbwdGen_mem
  have hcomp_ext (φ ψ : ℂ ⊗[ℝ] ExteriorAlgebra ℝ (Fin 6 → ℝ) →ₐ[ℂ]
      ℂ ⊗[ℝ] ExteriorAlgebra ℝ (Fin 6 → ℝ))
      (hgen : ∀ i : Fin 6, φ ((1 : ℂ) ⊗ₜ[ℝ] extGen ℝ 6 i) = ψ ((1 : ℂ) ⊗ₜ[ℝ] extGen ℝ 6 i)) :
      φ = ψ := by
    apply Algebra.TensorProduct.ext'
    intro c a
    have h1 : ∀ a : ExteriorAlgebra ℝ (Fin 6 → ℝ),
        φ ((1 : ℂ) ⊗ₜ[ℝ] a) = ψ ((1 : ℂ) ⊗ₜ[ℝ] a) := by
      let φR : ExteriorAlgebra ℝ (Fin 6 → ℝ) →ₐ[ℝ] ℂ ⊗[ℝ] ExteriorAlgebra ℝ (Fin 6 → ℝ) :=
        (φ.restrictScalars ℝ).comp (Algebra.TensorProduct.includeRight :
          ExteriorAlgebra ℝ (Fin 6 → ℝ) →ₐ[ℝ] ℂ ⊗[ℝ] ExteriorAlgebra ℝ (Fin 6 → ℝ))
      let ψR : ExteriorAlgebra ℝ (Fin 6 → ℝ) →ₐ[ℝ] ℂ ⊗[ℝ] ExteriorAlgebra ℝ (Fin 6 → ℝ) :=
        (ψ.restrictScalars ℝ).comp (Algebra.TensorProduct.includeRight :
          ExteriorAlgebra ℝ (Fin 6 → ℝ) →ₐ[ℝ] ℂ ⊗[ℝ] ExteriorAlgebra ℝ (Fin 6 → ℝ))
      have hAlg : φR = ψR := by
        apply ExteriorAlgebra.hom_ext
        refine LinearMap.ext fun v ↦ ?_
        have hv : v = ∑ i : Fin 6, v i • Pi.single i (1 : ℝ) := by
          ext j; simp [Finset.sum_apply, Pi.single_apply]
        change φ ((1 : ℂ) ⊗ₜ[ℝ] ExteriorAlgebra.ι ℝ v) =
          ψ ((1 : ℂ) ⊗ₜ[ℝ] ExteriorAlgebra.ι ℝ v)
        rw [hv, map_sum, TensorProduct.tmul_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, TensorProduct.tmul_smul,
          ← IsScalarTower.algebraMap_smul ℂ (v i), map_smul, map_smul]
        exact congrArg ((v i : ℂ) • ·) (hgen i)
      intro a
      exact AlgHom.congr_fun hAlg a
    have hca : c ⊗ₜ[ℝ] a = c • ((1 : ℂ) ⊗ₜ[ℝ] a) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hca, map_smul, map_smul, h1 a]
  have hfwd_tmul (r : ℂ) (k : Fin 6) : fwd (r ⊗ₜ[ℝ] extGen ℝ 6 k) = r • fwdGen k := by
    rw [show r ⊗ₜ[ℝ] extGen ℝ 6 k = r • ((1 : ℂ) ⊗ₜ[ℝ] extGen ℝ 6 k) by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_smul,
      liftHeisenbergProdC_gen]
  have hbwd_tmul (r : ℂ) (k : Fin 6) : bwd (r ⊗ₜ[ℝ] extGen ℝ 6 k) = r • bwdGen k := by
    rw [show r ⊗ₜ[ℝ] extGen ℝ 6 k = r • ((1 : ℂ) ⊗ₜ[ℝ] extGen ℝ 6 k) by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_smul,
      liftHeisenbergProdC_gen]
  have hinv1 : fwd.comp bwd = AlgHom.id ℂ _ := by
    refine hcomp_ext _ _ fun i ↦ ?_
    rw [AlgHom.comp_apply, AlgHom.id_apply, liftHeisenbergProdC_gen]
    fin_cases i <;>
      (dsimp [bwdGen]
       rw [map_add, hfwd_tmul, hfwd_tmul]
       dsimp [fwdGen]
       simp only [iwasawaGen_def, smul_add, smul_sub, TensorProduct.smul_tmul', smul_eq_mul]
       first
       | (have h1 : (1 / 2 : ℂ) * 1 + (1 / 2 : ℂ) * 1 = 1 := by ring
          have h2 : (1 / 2 : ℂ) * Complex.I - (1 / 2 : ℂ) * Complex.I = 0 := by ring
          rw [sub_eq_add_neg, add_add_add_comm, ← sub_eq_add_neg]
          rw [← TensorProduct.add_tmul, ← TensorProduct.sub_tmul,
            h1, h2, TensorProduct.zero_tmul, add_zero])
       | (have hzero : (-(Complex.I / 2)) * (1 : ℂ) + (Complex.I / 2) * (1 : ℂ) = 0 := by ring
          have hone : (-(Complex.I / 2)) * Complex.I - (Complex.I / 2) * Complex.I = 1 := by
            linear_combination -Complex.I_sq
          rw [sub_eq_add_neg, add_add_add_comm, ← sub_eq_add_neg]
          rw [← TensorProduct.add_tmul, ← TensorProduct.sub_tmul,
            hzero, hone, TensorProduct.zero_tmul, zero_add]))
  have hinv2 : bwd.comp fwd = AlgHom.id ℂ _ := by
    refine hcomp_ext _ _ fun i ↦ ?_
    rw [AlgHom.comp_apply, AlgHom.id_apply, liftHeisenbergProdC_gen]
    fin_cases i <;>
      (dsimp [fwdGen]
       simp only [iwasawaGen_def]
       first
       | (rw [map_add, hbwd_tmul, hbwd_tmul]
          dsimp [bwdGen]
          simp only [smul_add, TensorProduct.smul_tmul', smul_eq_mul]
          have h1 : (1 : ℂ) * (1 / 2) + Complex.I * -(Complex.I / 2) = 1 := by
            linear_combination -(1 / 2 : ℂ) * Complex.I_sq
          have h2 : (1 : ℂ) * (1 / 2) + Complex.I * (Complex.I / 2) = 0 := by
            linear_combination (1 / 2 : ℂ) * Complex.I_sq
          rw [add_add_add_comm, ← TensorProduct.add_tmul, ← TensorProduct.add_tmul,
            h1, h2, TensorProduct.zero_tmul, add_zero])
       | (rw [map_sub, hbwd_tmul, hbwd_tmul]
          dsimp [bwdGen]
          simp only [smul_add, TensorProduct.smul_tmul', smul_eq_mul]
          have h1 : (1 : ℂ) * (1 / 2) - Complex.I * -(Complex.I / 2) = 0 := by
            linear_combination (1 / 2 : ℂ) * Complex.I_sq
          have h2 : (1 : ℂ) * (1 / 2) - Complex.I * (Complex.I / 2) = 1 := by
            linear_combination -(1 / 2 : ℂ) * Complex.I_sq
          rw [add_sub_add_comm, ← TensorProduct.sub_tmul, ← TensorProduct.sub_tmul,
            h1, h2, TensorProduct.zero_tmul, zero_add]))
  refine
    { toAlgEquiv := AlgEquiv.ofAlgHom fwd bwd hinv1 hinv2
      map_mem' := fun {p x} hx ↦ liftHeisenbergProdC_mem fwdGen hfwdGen_mem hx
      map_d' := fun x ↦ ?_ }
  induction x with
  | tmul c a =>
    have hca : c ⊗ₜ[ℝ] a = c • ((1 : ℂ) ⊗ₜ[ℝ] a) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [LinearMap.baseChange_tmul, hca,
      show c ⊗ₜ[ℝ] heisenbergProdDiff a = c • ((1 : ℂ) ⊗ₜ[ℝ] heisenbergProdDiff a) by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one],
      map_smul, map_smul, map_smul]
    congr 1
    clear hca c
    induction a using CliffordAlgebra.left_induction with
    | algebraMap r =>
      rw [AlgEquiv.ofAlgHom_apply, heisenberg_1_alg r, AlgHom.commutes]
      have h0C : heisenbergProdDiff (algebraMap ℝ _ r) = 0 := by
        dsimp [heisenbergProdDiff]
        exact degOneExteriorDiff_algebraMap ℝ 6 heisenbergProdDGen heisenbergProdDGen_mem r
      have h0A : (iwasawaDiff.baseChange ℂ) (algebraMap ℂ _ (r : ℂ)) = 0 :=
        (iwasawaCDGA.1.baseChange ℂ).map_algebraMap (r : ℂ)
      rw [h0C, h0A, TensorProduct.tmul_zero, map_zero]
    | add u v ihu ihv =>
      rw [TensorProduct.tmul_add, map_add, map_add, map_add, TensorProduct.tmul_add,
        map_add, ihu, ihv]
    | ι_mul y v ihy =>
      have hv : ExteriorAlgebra.ι ℝ v = ∑ i : Fin 6, v i • extGen ℝ 6 i := by
        simp only [extGen_def, ← map_smul, ← map_sum]
        exact congrArg (ExteriorAlgebra.ι ℝ) (funext fun j ↦ by simp [Pi.single_apply])
      have hv1 : ExteriorAlgebra.ι ℝ v ∈ degOneGrading ℝ 6 1 := ι_mem_degOneGrading_one ℝ 6 v
      have hfv1 : fwd ((1 : ℂ) ⊗ₜ[ℝ] ExteriorAlgebra.ι ℝ v) ∈
          (degOneGrading ℝ 6 1).baseChange ℂ :=
        liftHeisenbergProdC_mem fwdGen hfwdGen_mem
          (Submodule.tmul_mem_baseChange_of_mem (1 : ℂ) hv1)
      rw [show (1 : ℂ) ⊗ₜ[ℝ] (ExteriorAlgebra.ι ℝ v * y) =
            ((1 : ℂ) ⊗ₜ[ℝ] ExteriorAlgebra.ι ℝ v) * ((1 : ℂ) ⊗ₜ[ℝ] y) by
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul],
        map_mul]
      have hleibA := (iwasawaCDGA.1.baseChange ℂ).leibniz hfv1 (fwd ((1 : ℂ) ⊗ₜ[ℝ] y))
      have hleibC := heisenbergProdCDGA.1.leibniz hv1 y
      have hd_v : iwasawaDiff.baseChange ℂ (fwd ((1 : ℂ) ⊗ₜ[ℝ] ExteriorAlgebra.ι ℝ v)) =
          fwd ((1 : ℂ) ⊗ₜ[ℝ] heisenbergProdDiff (ExteriorAlgebra.ι ℝ v)) := by
        rw [hv, TensorProduct.tmul_sum, map_sum, map_sum, map_sum, TensorProduct.tmul_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [TensorProduct.tmul_smul, ← IsScalarTower.algebraMap_smul ℂ (v i),
          map_smul, map_smul, map_smul, TensorProduct.tmul_smul,
          ← IsScalarTower.algebraMap_smul ℂ (v i), map_smul]
        congr 1
        rw [liftHeisenbergProdC_gen fwdGen hfwdGen_mem]
        fin_cases i <;>
          (dsimp only [fwdGen]
           first
           | (simp [heisenbergProdDiff_gen, heisenbergProdDGen, iwasawaDiff_gen]; done)
           | (simp only [heisenbergProdDiff_gen, heisenbergProdDGen, map_add, map_sub,
                LinearMap.baseChange_tmul,
                show (1 : ℂ) ⊗ₜ[ℝ] (extGen ℝ 6 0 * extGen ℝ 6 1) =
                  ((1 : ℂ) ⊗ₜ[ℝ] extGen ℝ 6 0) * ((1 : ℂ) ⊗ₜ[ℝ] extGen ℝ 6 1) by
                  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul],
                show (1 : ℂ) ⊗ₜ[ℝ] (extGen ℝ 6 3 * extGen ℝ 6 4) =
                  ((1 : ℂ) ⊗ₜ[ℝ] extGen ℝ 6 3) * ((1 : ℂ) ⊗ₜ[ℝ] extGen ℝ 6 4) by
                  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul],
                map_mul]
              rw [iwasawaDiff_gen, iwasawaDiff_gen, iwasawaDGen_four, iwasawaDGen_five]
              rw [liftHeisenbergProdC_gen fwdGen hfwdGen_mem,
                liftHeisenbergProdC_gen fwdGen hfwdGen_mem]
              simp only [fwdGen, iwasawaGen_def, add_mul, mul_add, sub_mul, mul_sub,
                Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, Complex.I_mul_I,
                TensorProduct.neg_tmul, TensorProduct.tmul_add, TensorProduct.tmul_sub]
              module))
      simp only [AlgEquiv.ofAlgHom_apply] at ihy ⊢
      rw [hleibA, hleibC, TensorProduct.tmul_add, map_add,
        show (1 : ℂ) ⊗ₜ[ℝ] (heisenbergProdDiff (ExteriorAlgebra.ι ℝ v) * y) =
          ((1 : ℂ) ⊗ₜ[ℝ] heisenbergProdDiff (ExteriorAlgebra.ι ℝ v)) * ((1 : ℂ) ⊗ₜ[ℝ] y) by
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul],
        map_mul, Units.smul_def, Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ,
        TensorProduct.tmul_smul, Int.cast_smul_eq_zsmul ℝ, map_zsmul,
        show (1 : ℂ) ⊗ₜ[ℝ] (ExteriorAlgebra.ι ℝ v * heisenbergProdDiff y) =
          ((1 : ℂ) ⊗ₜ[ℝ] ExteriorAlgebra.ι ℝ v) * ((1 : ℂ) ⊗ₜ[ℝ] heisenbergProdDiff y) by
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul],
        map_mul, hd_v, ihy]
  | add x y hx hy =>
    simp only [map_add] at hx hy ⊢
    rw [hx, hy]

/-- **Example 2.7 (`arXiv:2304.10296`, non-trivial real triple Massey product on `H × H`)**:
On the real minimal model `C` of `H × H`, the triple Massey product `⟨[x₁], [x₁], [x₂]⟩` is
well-defined and non-trivial. -/
theorem heisenbergProd_tripleMassey_not_trivial :
    let x₁ : heisenbergProdCDGA.1.Cohomology :=
      Ideal.Quotient.mk heisenbergProdCDGA.1.boundaries.asIdeal
        ⟨extGen ℝ 6 0, heisenbergProdCDGA.1.mem_cycles.mpr
          (by simp [heisenbergProdDiff_gen, heisenbergProdDGen])⟩
    let x₂ : heisenbergProdCDGA.1.Cohomology :=
      Ideal.Quotient.mk heisenbergProdCDGA.1.boundaries.asIdeal
        ⟨extGen ℝ 6 1, heisenbergProdCDGA.1.mem_cycles.mpr
          (by simp [heisenbergProdDiff_gen, heisenbergProdDGen])⟩
    heisenbergProdCDGA.1.IsMasseyDefined (by omega : 2 ≤ 3) ![1, 1, 1] ![x₁, x₁, x₂] ∧
      ¬ heisenbergProdCDGA.1.IsMasseyTrivial
          (by omega : 2 ≤ 3) ![1, 1, 1] ![x₁, x₁, x₂] := by
  dsimp only
  constructor
  · rw [heisenbergProdCDGA.1.isMasseyDefined_iff]
    refine ⟨fun i j ↦ match i.val, j.val with
      | 0, 0 => extGen ℝ 6 0
      | 1, 1 => extGen ℝ 6 0
      | 2, 2 => extGen ℝ 6 1
      | 0, 1 => 0
      | 1, 2 => -extGen ℝ 6 2
      | _, _ => 0, ?_⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij hnot
      fin_cases i <;> fin_cases j <;>
        first
        | exact absurd hij (by decide)
        | exact absurd hnot (by decide)
        | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
            TauCeti.IsDGAlgebra.masseyDegree_self,
            TauCeti.IsDGAlgebra.masseyDegree_three_zero_one,
            TauCeti.IsDGAlgebra.masseyDegree_three_one_two, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val]
           first
           | exact extGen_mem_one ℝ 6 0
           | exact zero_mem _
           | exact neg_mem (extGen_mem_one ℝ 6 2)
           | exact extGen_mem_one ℝ 6 1)
    · intro i
      fin_cases i <;> exact ⟨_, rfl⟩
    · intro i j hij hnot
      have hIco01 : Finset.Ico (0 : Fin 3) 1 = {0} := by decide
      have hIco12 : Finset.Ico (1 : Fin 3) 2 = {1} := by decide
      fin_cases i <;> fin_cases j <;>
        first
        | exact absurd hij (by decide)
        | exact absurd hnot (by decide)
        | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero, Fin.val_one,
            show min (0 + 1) (3 - 1) = 1 by decide, show min (1 + 1) (3 - 1) = 2 by decide,
            hIco01, hIco12, Finset.sum_singleton, TauCeti.IsDGAlgebra.masseyDegree_self,
            Matrix.cons_val_zero, Matrix.cons_val_one]
           first
            | (rw [map_zero, extGen_mul_self, smul_zero])
            | (simp only [map_neg, heisenbergProdDiff_gen, heisenbergProdDGen,
                show (1 : ℤ).negOnePow = -1 by decide,
                Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_smul, one_smul]))
  · rw [heisenbergProdCDGA.1.isTripleMasseyTrivial_iff_exists]
    rintro ⟨a₁, a₂, a₃, u, v, ⟨ha₁_mem, ha₂_mem, ha₃_mem, hu_mem, hv_mem,
      ⟨da₁, cla₁⟩, ⟨da₂, cla₂⟩, ⟨da₃, cla₃⟩, hdu, hdv⟩, ⟨Ψ, hΨ⟩⟩
    have h0_zero : ∀ s ∈ degOneGrading ℝ 6 0, heisenbergProdDiff s = 0 := by
      intro s hs
      rw [degOneGrading_zero_eq_range_algebraMap'] at hs
      obtain ⟨c, rfl⟩ := hs
      exact heisenbergProdCDGA.1.map_algebraMap c
    have uniq_deg1 {a b : ExteriorAlgebra ℝ (Fin 6 → ℝ)}
        (ha : a ∈ degOneGrading ℝ 6 1) (hb : b ∈ degOneGrading ℝ 6 1)
        (da : heisenbergProdDiff a = 0) (db : heisenbergProdDiff b = 0)
        (hcl : Ideal.Quotient.mk heisenbergProdCDGA.1.boundaries.asIdeal
          ⟨a, heisenbergProdCDGA.1.mem_cycles.mpr da⟩ =
          Ideal.Quotient.mk heisenbergProdCDGA.1.boundaries.asIdeal
          ⟨b, heisenbergProdCDGA.1.mem_cycles.mpr db⟩) : a = b := by
      have hsub_bdry : a - b ∈ LinearMap.range heisenbergProdDiff := by
        have hmem_bdry : (⟨a, heisenbergProdCDGA.1.mem_cycles.mpr da⟩ :
            heisenbergProdCDGA.1.cycles) -
            ⟨b, heisenbergProdCDGA.1.mem_cycles.mpr db⟩ ∈
            heisenbergProdCDGA.1.boundaries.asIdeal :=
          Ideal.Quotient.eq.mp hcl
        exact heisenbergProdCDGA.1.mem_boundaries.mp hmem_bdry
      obtain ⟨y_raw, hy_raw⟩ := hsub_bdry
      let s : ExteriorAlgebra ℝ (Fin 6 → ℝ) := GradedRing.proj (degOneGrading ℝ 6) 0 y_raw
      have hs_mem : s ∈ degOneGrading ℝ 6 0 := (DirectSum.decompose (degOneGrading ℝ 6) y_raw 0).2
      have hds : heisenbergProdDiff s = a - b := by
        have hcomm := proj_d_succ heisenbergProdCDGA.1 0 y_raw
        rw [show (0 : ℤ) + 1 = 1 by decide] at hcomm
        rw [← hcomm, hy_raw, GradedRing.proj_apply,
          DirectSum.decompose_of_mem_same (degOneGrading ℝ 6) (sub_mem ha hb)]
      rw [h0_zero s hs_mem] at hds
      exact sub_eq_zero.mp hds.symm
    have ha₁_eq : a₁ = extGen ℝ 6 0 := uniq_deg1 ha₁_mem (extGen_mem_one ℝ 6 0) da₁
      (by simp [heisenbergProdDiff_gen, heisenbergProdDGen]) cla₁
    have ha₂_eq : a₂ = extGen ℝ 6 0 := uniq_deg1 ha₂_mem (extGen_mem_one ℝ 6 0) da₂
      (by simp [heisenbergProdDiff_gen, heisenbergProdDGen]) cla₂
    have ha₃_eq : a₃ = extGen ℝ 6 1 := uniq_deg1 ha₃_mem (extGen_mem_one ℝ 6 1) da₃
      (by simp [heisenbergProdDiff_gen, heisenbergProdDGen]) cla₃
    subst ha₁_eq ha₂_eq ha₃_eq
    have hdeg1_sum : ∀ w ∈ degOneGrading ℝ 6 1,
        ∃ c : Fin 6 → ℝ, w = ∑ i : Fin 6, c i • extGen ℝ 6 i :=
      fun w hw ↦ (mem_degOneGrading_one_iff_sum' ℝ 6 w).mp hw
    have hdiff_sum : ∀ c : Fin 6 → ℝ,
        heisenbergProdDiff (∑ i : Fin 6, c i • extGen ℝ 6 i) =
          c 2 • stdExteriorBasis ℝ 6 {0, 1} + c 5 • stdExteriorBasis ℝ 6 {3, 4} := by
      intro c
      rw [Fin.sum_univ_six]
      simp only [map_add, map_smul, heisenbergProdDiff_gen, heisenbergProdDGen,
        extGen_mul_extGen_of_lt ℝ 6 (by decide : (0 : Fin 6) < 1),
        extGen_mul_extGen_of_lt ℝ 6 (by decide : (3 : Fin 6) < 4),
        smul_zero, zero_add, add_zero]
    have hcoord_deg_ne : ∀ {s : Finset (Fin 6)} {p : ℤ} {x : ExteriorAlgebra ℝ (Fin 6 → ℝ)},
        x ∈ degOneGrading ℝ 6 p → (#s : ℤ) ≠ p → (stdExteriorBasis ℝ 6).coord s x = 0 := by
      intro s p x hx hne
      by_cases hp : 0 ≤ p
      · obtain ⟨n, rfl⟩ : ∃ n : ℕ, (n : ℤ) = p := ⟨p.toNat, Int.toNat_of_nonneg hp⟩
        rw [degOneGrading_of_nonneg ℝ 6 (Nat.cast_nonneg n), Int.toNat_natCast] at hx
        have hcard_ne : #s ≠ n := by exact_mod_cast hne
        clear hp hne
        induction hx using Submodule.pow_induction_on_left' generalizing s with
        | algebraMap c =>
          rw [show algebraMap ℝ _ c = c • stdExteriorBasis ℝ 6 ∅ by
            simp [Algebra.algebraMap_eq_smul_one]]
          have hs0 : (∅ : Finset (Fin 6)) ≠ s := by
            intro h; subst h; exact hcard_ne Finset.card_empty
          rw [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
            Finsupp.single_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hs0), smul_zero]
        | add u₁ u₂ _ _ _ ih₁ ih₂ =>
          rw [map_add, ih₁ hcard_ne, ih₂ hcard_ne, add_zero]
        | mem_mul u hu k y' _ ih =>
          obtain ⟨v, rfl⟩ := hu
          have hv : ExteriorAlgebra.ι ℝ v = ∑ i : Fin 6, v i • extGen ℝ 6 i := by
            simp only [extGen_def, ← map_smul, ← map_sum]
            exact congrArg (ExteriorAlgebra.ι ℝ) (funext fun j ↦ by simp [Pi.single_apply])
          rw [hv, ← (stdExteriorBasis ℝ 6).sum_repr y', Finset.sum_mul, map_sum]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          rw [Finset.mul_sum, map_sum]
          refine Finset.sum_eq_zero fun t _ ↦ ?_
          rw [smul_mul_assoc, mul_smul_comm, map_smul, map_smul]
          by_cases htk : #t = k
          · by_cases hdisj : Disjoint ({i} : Finset (Fin 6)) t
            · obtain ⟨ε, hε⟩ := stdExteriorBasis_mul_exists_smul ℝ 6 {i} t
              rw [← stdExteriorBasis_singleton ℝ 6 i, hε, ← Int.cast_smul_eq_zsmul ℝ ε, map_smul]
              have hunion_ne : {i} ∪ t ≠ s := by
                intro h
                have hcard_eq : #({i} ∪ t) = #{i} + #t := Finset.card_union_of_disjoint hdisj
                rw [h, Finset.card_singleton, htk] at hcard_eq
                rw [Nat.succ_eq_add_one] at hcard_ne
                exact hcard_ne (by omega)
              rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
                ite_eq_right_iff.mpr (fun h ↦ absurd h hunion_ne)]
              ring
            · have hmul0 : stdExteriorBasis ℝ 6 {i} * stdExteriorBasis ℝ 6 t = 0 :=
                ExteriorAlgebra.basis_mul_of_not_disjoint (Pi.basisFun ℝ (Fin 6))
                  (Set.powersetCard.ofCard (rfl : #({i} : Finset (Fin 6)) = #{i}))
                  (Set.powersetCard.ofCard (rfl : #t = #t)) hdisj
              rw [← stdExteriorBasis_singleton ℝ 6 i, hmul0, map_zero, smul_zero, smul_zero]
          · have hzero : (stdExteriorBasis ℝ 6).repr y' t = 0 := ih htk
            rw [hzero, zero_smul, smul_zero]
      · push Not at hp
        rw [degOneGrading_of_neg ℝ 6 hp, Submodule.mem_bot] at hx
        simp [hx]
    have hbdry_02 : ∀ y : ExteriorAlgebra ℝ (Fin 6 → ℝ),
        (stdExteriorBasis ℝ 6).coord {0, 2} (heisenbergProdDiff y) = 0 := by
      intro y
      rw [← (stdExteriorBasis ℝ 6).sum_repr y, map_sum, map_sum]
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      rw [map_smul, map_smul, smul_eq_mul]
      by_cases hs : #s = 1
      · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hs
        have hgen : stdExteriorBasis ℝ 6 {i} = extGen ℝ 6 i := by simp
        rw [hgen, heisenbergProdDiff_gen]
        fin_cases i <;>
          (dsimp only
           first
           | (simp only [heisenbergProdDGen, map_zero, mul_zero]; done)
           | (simp only [heisenbergProdDGen]
              (first
               | rw [extGen_mul_extGen_of_lt ℝ 6 (by decide : (0 : Fin 6) < 1)]
               | rw [extGen_mul_extGen_of_lt ℝ 6 (by decide : (3 : Fin 6) < 4)])
              simp only [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
              rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)), mul_zero]))
      · have hmem : heisenbergProdDiff (stdExteriorBasis ℝ 6 s) ∈
            degOneGrading ℝ 6 ((#s : ℤ) + 1) :=
          heisenbergProdCDGA.1.map_mem (stdExteriorBasis_mem_grading ℝ 6 s)
        have hne_card : (#({0, 2} : Finset (Fin 6)) : ℤ) ≠ (#s : ℤ) + 1 := by
          intro h
          have h2 : (#({0, 2} : Finset (Fin 6)) : ℤ) = 2 := by decide
          omega
        rw [hcoord_deg_ne hmem hne_card, mul_zero]
    obtain ⟨cu, rfl⟩ :=
      hdeg1_sum u (by simpa only [show (1 : ℤ) + 1 - 1 = 1 by decide] using hu_mem)
    obtain ⟨cv, rfl⟩ :=
      hdeg1_sum v (by simpa only [show (1 : ℤ) + 1 - 1 = 1 by decide] using hv_mem)
    have hdu_01 : cu 2 = 0 := by
      simp only [show (1 : ℤ).negOnePow = -1 by decide, extGen_mul_self] at hdu
      rw [hdiff_sum] at hdu
      have h01 := congrArg ((stdExteriorBasis ℝ 6).coord {0, 1}) hdu
      simp only [map_add, map_smul, map_zero, Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_apply, smul_eq_mul] at h01
      have hneq : ({3, 4} : Finset (Fin 6)) ≠ {0, 1} := by decide
      simp only [↓reduceIte, mul_one, hneq, mul_zero, add_zero] at h01
      exact h01
    have hdv_01 : cv 2 = -1 := by
      simp only [show (1 : ℤ).negOnePow = -1 by decide, Units.val_neg, Units.val_one,
        Int.cast_neg, Int.cast_one, neg_smul, one_smul,
        extGen_mul_extGen_of_lt ℝ 6 (by decide : (0 : Fin 6) < 1)] at hdv
      rw [hdiff_sum] at hdv
      have h01 := congrArg ((stdExteriorBasis ℝ 6).coord {0, 1}) hdv
      simp only [map_add, map_smul, map_neg, Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_apply, smul_eq_mul] at h01
      have hneq : ({3, 4} : Finset (Fin 6)) ≠ {0, 1} := by decide
      simp only [↓reduceIte, mul_one, hneq, mul_zero, add_zero] at h01
      exact h01
    have hne02 : ∀ s : Finset (Fin 6), s ≠ {0, 2} →
        (stdExteriorBasis ℝ 6).coord {0, 2} (stdExteriorBasis ℝ 6 s) = 0 := by
      intro s hs
      rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hs)]
    have heq02 : (stdExteriorBasis ℝ 6).coord {0, 2} (stdExteriorBasis ℝ 6 {0, 2}) = 1 := by
      simp
    have h0v : (stdExteriorBasis ℝ 6).coord {0, 2}
        (extGen ℝ 6 0 * ∑ i : Fin 6, cv i • extGen ℝ 6 i) = -1 := by
      rw [Finset.mul_sum, map_sum, Fin.sum_univ_six]
      simp only [mul_smul_comm, map_smul, smul_eq_mul, hdv_01, extGen_mul_self,
        extGen_mul_extGen_of_lt ℝ 6 (by decide : (0 : Fin 6) < 1),
        extGen_mul_extGen_of_lt ℝ 6 (by decide : (0 : Fin 6) < 2),
        extGen_mul_extGen_of_lt ℝ 6 (by decide : (0 : Fin 6) < 3),
        extGen_mul_extGen_of_lt ℝ 6 (by decide : (0 : Fin 6) < 4),
        extGen_mul_extGen_of_lt ℝ 6 (by decide : (0 : Fin 6) < 5),
        map_zero, heq02,
        hne02 {0, 1} (by decide), hne02 {0, 3} (by decide),
        hne02 {0, 4} (by decide), hne02 {0, 5} (by decide)]
      ring
    have hu1 : (stdExteriorBasis ℝ 6).coord {0, 2}
        ((∑ i : Fin 6, cu i • extGen ℝ 6 i) * extGen ℝ 6 1) = 0 := by
      rw [Finset.sum_mul, map_sum, Fin.sum_univ_six]
      simp only [smul_mul_assoc, map_smul, smul_eq_mul, hdu_01, extGen_mul_self,
        extGen_mul_swap ℝ 6 3 1, extGen_mul_swap ℝ 6 4 1, extGen_mul_swap ℝ 6 5 1,
        extGen_mul_extGen_of_lt ℝ 6 (by decide : (0 : Fin 6) < 1),
        extGen_mul_extGen_of_lt ℝ 6 (by decide : (1 : Fin 6) < 3),
        extGen_mul_extGen_of_lt ℝ 6 (by decide : (1 : Fin 6) < 4),
        extGen_mul_extGen_of_lt ℝ 6 (by decide : (1 : Fin 6) < 5),
        map_zero, map_neg, zero_smul, zero_mul,
        hne02 {0, 1} (by decide), hne02 {1, 3} (by decide),
        hne02 {1, 4} (by decide), hne02 {1, 5} (by decide)]
      ring
    have hcoc_02 : (stdExteriorBasis ℝ 6).coord {0, 2}
        (heisenbergProdCDGA.1.tripleMasseyCocycle 1 1
          (extGen ℝ 6 0) (extGen ℝ 6 1)
          (∑ i : Fin 6, cu i • extGen ℝ 6 i) (∑ i : Fin 6, cv i • extGen ℝ 6 i)) = 1 := by
      rw [TauCeti.IsDGAlgebra.tripleMasseyCocycle_def,
        show (1 : ℤ).negOnePow = -1 by decide,
        show ((1 : ℤ) + 1 - 1).negOnePow = -1 by decide,
        Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
        neg_smul, one_smul, map_add, map_neg, map_smul, smul_eq_mul, h0v, hu1]
      norm_num
    have h0 := hbdry_02 Ψ
    rw [hΨ, hcoc_02] at h0
    exact one_ne_zero h0

/-- **Example 2.7 (`arXiv:2304.10296`, distinct real homotopy types)**:
The real minimal model `C` of `H × H` and the real minimal model `A` of the Iwasawa manifold are
not connected by any zig-zag of real CDGA quasi-isomorphisms. -/
theorem heisenbergProd_not_hasDGQuasiIsoZigZag_iwasawa :
    ¬ TauCeti.HasDGQuasiIsoZigZag heisenbergProdCDGA.1 iwasawaCDGA.1 := by
  intro hz
  obtain ⟨hdef, hnot_triv⟩ := heisenbergProd_tripleMassey_not_trivial
  apply hnot_triv
  let x₁ : heisenbergProdCDGA.1.Cohomology :=
    Ideal.Quotient.mk heisenbergProdCDGA.1.boundaries.asIdeal
      ⟨extGen ℝ 6 0, heisenbergProdCDGA.1.mem_cycles.mpr
        (by simp [heisenbergProdDiff_gen, heisenbergProdDGen])⟩
  let x₂ : heisenbergProdCDGA.1.Cohomology :=
    Ideal.Quotient.mk heisenbergProdCDGA.1.boundaries.asIdeal
      ⟨extGen ℝ 6 1, heisenbergProdCDGA.1.mem_cycles.mpr
        (by simp [heisenbergProdDiff_gen, heisenbergProdDGen])⟩
  have h1 : x₁ ∈ heisenbergProdCDGA.1.cohomologyGrading 1 :=
    heisenbergProdCDGA.1.mem_cohomologyGrading.mpr
      ⟨⟨extGen ℝ 6 0, heisenbergProdCDGA.1.mem_cycles.mpr
        (by simp [heisenbergProdDiff_gen, heisenbergProdDGen])⟩, extGen_mem_one ℝ 6 0, rfl⟩
  have h2 : x₂ ∈ heisenbergProdCDGA.1.cohomologyGrading 1 :=
    heisenbergProdCDGA.1.mem_cohomologyGrading.mpr
      ⟨⟨extGen ℝ 6 1, heisenbergProdCDGA.1.mem_cycles.mpr
        (by simp [heisenbergProdDiff_gen, heisenbergProdDGen])⟩, extGen_mem_one ℝ 6 1, rfl⟩
  have hgen : ∀ {A B : Type} [Ring A] [Ring B] [Algebra ℝ A] [Algebra ℝ B]
      {𝒜 : ℤ → Submodule ℝ A} {ℬ : ℤ → Submodule ℝ B}
      [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
      {dA : A →ₗ[ℝ] A} {dB : B →ₗ[ℝ] B}
      {hA : TauCeti.IsDGAlgebra 𝒜 dA} {hB : TauCeti.IsDGAlgebra ℬ dB},
      TauCeti.HasDGQuasiIsoZigZag hA hB → HasOneQuasiIsoZigZag hA hB := by
    intro A B _ _ _ _ 𝒜 ℬ _ _ dA dB hA hB hz'
    induction hz' with
    | refl _ => exact HasOneQuasiIsoZigZag.refl _
    | of_hom f hf => exact HasOneQuasiIsoZigZag.of_hom f (IsOneQuasiIso.of_isQuasiIso hf)
    | symm _ ih => exact HasOneQuasiIsoZigZag.symm ih
    | trans _ _ ih₁ ih₂ => exact HasOneQuasiIsoZigZag.trans ih₁ ih₂
  exact (allTripleMasseyTrivial_deg_one_iff_of_hasOneQuasiIsoZigZag (hgen hz)).mpr
    (fun z₁ z₂ z₃ hz₁ hz₂ hz₃ hdefA ↦ by
      have hdeg_eq : (fun _ : Fin 3 ↦ (1 : ℤ)) = ![1, 1, 1] :=
        funext fun i ↦ by fin_cases i <;> rfl
      have hdefA' : iwasawaCDGA.1.IsMasseyDefined (by omega : 2 ≤ 3)
          (fun _ ↦ 1) ![z₁, z₂, z₃] := by
        rw [hdeg_eq]
        exact hdefA
      have htrivA' := iwasawa_masseyTrivial_of_deg_one (by omega : 3 ≤ 3) ![z₁, z₂, z₃]
        (fun i ↦ by fin_cases i <;> assumption) hdefA'
      rw [← hdeg_eq]
      exact htrivA')
    x₁ x₁ x₂ h1 h1 h2 hdef

end ExampleHeisenbergProd

end Papers.arxiv_2304_10296
