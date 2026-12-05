module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqi Chen, Saiyu Wang, Hui Zhang, "The
   moment map for the variety of Leibniz algebras", arXiv:2301.13203,
   https://arxiv.org/abs/2301.13203, DOI: https://doi.org/10.1142/s0219199723500438. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_13203.TwoAndThreeDimClassification
import Mathlib.Algebra.Lie.Engel
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Trace

/-!
# Classification of Three-Dimensional Complex Symmetric Leibniz Algebras

Formalization of the complete isomorphism classification of nonzero three-dimensional complex
symmetric Leibniz algebras supporting Section 5.2 (Table I) and Erratum 2 of Zhiqi Chen,
Saiyu Wang, and Hui Zhang, *The moment map for the variety of Leibniz algebras*
(`arXiv:2301.13203v1`), proved using standard Lean axioms.

## Main declarations

- `classification_threeDim_lie`: every nonzero 3D complex Lie algebra is isomorphic to one of
  `algL1`, `algL2`, `algL3 α` ($\alpha \neq 0$), `algL4`, or `algL5`.
- `classification_threeDim_nonLie_symLeibniz`: every 3D complex non-Lie symmetric Leibniz algebra
  is isomorphic to one of `algS1`, `algS2`, `algS3 β`, or `algS6`.
- `classification_threeDim_symLeibniz`: complete classification of nonzero 3D complex symmetric
  Leibniz algebras into the 9 genuine Table I families.

## Source correspondence

- `main.tex`:
  - Section 5.2 (lines 778--845, Table I): `classification_threeDim_lie`,
    `classification_threeDim_nonLie_symLeibniz`, `classification_threeDim_symLeibniz`.
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_2301_13203

noncomputable section

section Helpers

private theorem stdBasis_ofLp (i j : Fin 3) :
    (stdBasis 3 i).ofLp j = if j = i then 1 else 0 := by
  change (EuclideanSpace.basisFun (Fin 3) ℂ i).ofLp j = _
  simp [EuclideanSpace.basisFun_apply]

private theorem linearIndependent_fin3 {v₀ v₁ v₂ : Cn 3}
    (h : ∀ a b c : ℂ, a • v₀ + b • v₁ + c • v₂ = 0 → a = 0 ∧ b = 0 ∧ c = 0) :
    LinearIndependent ℂ ![v₀, v₁, v₂] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_three] at hg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hg
  obtain ⟨h0, h1, h2⟩ := h (g 0) (g 1) (g 2) hg
  intro i; fin_cases i <;> assumption

private theorem areIsomorphic_of_basis_table3 {μ ν : AlgSpace 3}
    (v : Fin 3 → Cn 3) (hli : LinearIndependent ℂ v)
    (h : ∀ (ψ : Cn 3 ≃ₗ[ℂ] Cn 3), (∀ k : Fin 3, ψ (stdBasis 3 k) = v k) →
      ∀ i j : Fin 3, ψ (ν (stdBasis 3 i) (stdBasis 3 j)) = μ (v i) (v j)) :
    AreIsomorphic μ ν := by
  have hspan : ⊤ ≤ Submodule.span ℂ (Set.range v) :=
    le_of_eq (Submodule.eq_top_of_finrank_eq <| by
      rw [finrank_span_eq_card hli, Fintype.card_fin, finrank_euclideanSpace_fin]).symm
  let b : Module.Basis (Fin 3) ℂ (Cn 3) := Module.Basis.mk hli hspan
  let ψ : Cn 3 ≃ₗ[ℂ] Cn 3 := (stdBasis 3).toBasis.equiv b (Equiv.refl _)
  have hψ (i : Fin 3) : ψ (stdBasis 3 i) = v i := by
    change ((stdBasis 3).toBasis.equiv b (Equiv.refl _)) ((stdBasis 3).toBasis i) = v i
    rw [Module.Basis.equiv_apply]; simp [b]
  refine (AreIsomorphic.symm ⟨ψ, fun x y ↦ ?_⟩)
  conv_lhs => rw [← (stdBasis 3).sum_repr' x, ← (stdBasis 3).sum_repr' y]
  conv_rhs => rw [← (stdBasis 3).sum_repr' x, ← (stdBasis 3).sum_repr' y]
  simp only [AlgSpace.coe_apply, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg _ <|
    Finset.sum_congr rfl fun i _ ↦ congrArg _ ?_
  rw [hψ i, hψ j]
  exact h ψ hψ i j

private theorem areIsomorphic_of_lie_table {μ ν : AlgSpace 3}
    (hμ : IsLieAlg μ) (hν : IsLieAlg ν)
    (v : Fin 3 → Cn 3) (hli : LinearIndependent ℂ v)
    (h : ∀ (ψ : Cn 3 ≃ₗ[ℂ] Cn 3), (∀ k : Fin 3, ψ (stdBasis 3 k) = v k) →
      ψ (ν (stdBasis 3 0) (stdBasis 3 1)) = μ (v 0) (v 1) ∧
      ψ (ν (stdBasis 3 2) (stdBasis 3 0)) = μ (v 2) (v 0) ∧
      ψ (ν (stdBasis 3 2) (stdBasis 3 1)) = μ (v 2) (v 1)) :
    AreIsomorphic μ ν := by
  refine areIsomorphic_of_basis_table3 v hli fun ψ hψ i j ↦ ?_
  obtain ⟨h01, h20, h21⟩ := h ψ hψ
  fin_cases i <;> fin_cases j
  · simp [hμ.mul_self, hν.mul_self]
  · exact h01
  · change ψ (ν (stdBasis 3 0) (stdBasis 3 2)) = μ (v 0) (v 2)
    rw [hν.skew (stdBasis 3 2) (stdBasis 3 0), map_neg, h20, hμ.skew (v 2) (v 0)]
  · change ψ (ν (stdBasis 3 1) (stdBasis 3 0)) = μ (v 1) (v 0)
    rw [hν.skew (stdBasis 3 0) (stdBasis 3 1), map_neg, h01, hμ.skew (v 0) (v 1)]
  · simp [hμ.mul_self, hν.mul_self]
  · change ψ (ν (stdBasis 3 1) (stdBasis 3 2)) = μ (v 1) (v 2)
    rw [hν.skew (stdBasis 3 2) (stdBasis 3 1), map_neg, h21, hμ.skew (v 2) (v 1)]
  · exact h20
  · exact h21
  · simp [hμ.mul_self, hν.mul_self]

private theorem areIsomorphic_of_central0_table {μ ν : AlgSpace 3}
    (v : Fin 3 → Cn 3) (hli : LinearIndependent ℂ v)
    (hμ0 : ∀ x, μ (v 0) x = 0 ∧ μ x (v 0) = 0)
    (hν0 : ∀ x, ν (stdBasis 3 0) x = 0 ∧ ν x (stdBasis 3 0) = 0)
    (h : ∀ (ψ : Cn 3 ≃ₗ[ℂ] Cn 3), (∀ k : Fin 3, ψ (stdBasis 3 k) = v k) →
      ψ (ν (stdBasis 3 1) (stdBasis 3 1)) = μ (v 1) (v 1) ∧
      ψ (ν (stdBasis 3 1) (stdBasis 3 2)) = μ (v 1) (v 2) ∧
      ψ (ν (stdBasis 3 2) (stdBasis 3 1)) = μ (v 2) (v 1) ∧
      ψ (ν (stdBasis 3 2) (stdBasis 3 2)) = μ (v 2) (v 2)) :
    AreIsomorphic μ ν := by
  refine areIsomorphic_of_basis_table3 v hli fun ψ hψ i j ↦ ?_
  obtain ⟨h11, h12, h21, h22⟩ := h ψ hψ
  fin_cases i <;> fin_cases j
  · simp [(hμ0 _).1, (hν0 _).1]
  · simp [(hμ0 _).1, (hν0 _).1]
  · simp [(hμ0 _).1, (hν0 _).1]
  · simp [(hμ0 _).2, (hν0 _).2]
  · exact h11
  · exact h12
  · simp [(hμ0 _).2, (hν0 _).2]
  · exact h21
  · exact h22

/-- Coordinate linear functional along a nonzero vector `z : Cn 3`. -/
private def coordFunc (z : Cn 3) : Cn 3 →ₗ[ℂ] ℂ :=
  (⟪z, z⟫_ℂ)⁻¹ • (innerSL ℂ z).toLinearMap

private theorem coordFunc_self {z : Cn 3} (hz : z ≠ 0) : coordFunc z z = 1 := by
  simp only [coordFunc, LinearMap.smul_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
    smul_eq_mul]
  exact inv_mul_cancel₀ (inner_self_ne_zero.mpr hz)

private theorem eq_coordFunc_smul_of_mem_span {z v : Cn 3} (hz : z ≠ 0)
    (hv : v ∈ Submodule.span ℂ ({z} : Set (Cn 3))) :
    v = coordFunc z v • z := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
  rw [map_smul, coordFunc_self hz, smul_eq_mul, mul_one]

/-- Extract a nonzero generator for a 1-dimensional submodule of `Cn 3`. -/
private theorem exists_span_singleton_of_finrank_eq_one {S : Submodule ℂ (Cn 3)}
    (hS : Module.finrank ℂ S = 1) :
    ∃ z : Cn 3, z ≠ 0 ∧ S = Submodule.span ℂ ({z} : Set (Cn 3)) := by
  have hne : S ≠ ⊥ := fun hb ↦ by rw [hb, finrank_bot] at hS; omega
  obtain ⟨z, hzS, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨z, hz0, (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm⟩
  · rwa [Submodule.span_singleton_le_iff_mem]
  · rw [finrank_span_singleton hz0, hS]

/-- Given a 2-dimensional submodule `S` of `Cn 3` and a nonzero `u ∈ S`, find `w ∈ S` not in
`span {u}` so that `{u, w}` spans `S`. -/
private theorem exists_compl_in_finrank_two {S : Submodule ℂ (Cn 3)}
    (hS : Module.finrank ℂ S = 2) {u : Cn 3} (huS : u ∈ S) (hu0 : u ≠ 0) :
    ∃ w : Cn 3, w ∈ S ∧ w ∉ Submodule.span ℂ ({u} : Set (Cn 3)) ∧
      (∀ x ∈ S, ∃ a b : ℂ, x = a • u + b • w) := by
  let U : Submodule ℂ S := Submodule.span ℂ ({(⟨u, huS⟩ : S)} : Set S)
  obtain ⟨V, hUV⟩ := Submodule.exists_isCompl U
  have huS0 : (⟨u, huS⟩ : S) ≠ 0 := fun h ↦ hu0 (congrArg Subtype.val h)
  have hfinU : Module.finrank ℂ U = 1 := finrank_span_singleton huS0
  have hfinV : Module.finrank ℂ V = 1 := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hUV
    rw [hfinU, hS] at hsum; omega
  have hVne : V ≠ ⊥ := fun hb ↦ by rw [hb, finrank_bot] at hfinV; omega
  obtain ⟨w, hwV, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hVne
  have hnotin : w.1 ∉ Submodule.span ℂ ({u} : Set (Cn 3)) := by
    intro hmem
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have hwU : w ∈ U := by
      refine Submodule.mem_span_singleton.mpr ⟨c, Subtype.ext hc⟩
    have hbot : w ∈ U ⊓ V := ⟨hwU, hwV⟩
    rw [hUV.disjoint.eq_bot, Submodule.mem_bot] at hbot
    exact hw0 hbot
  refine ⟨w.1, w.2, hnotin, fun x hxS ↦ ?_⟩
  have htop : (⟨x, hxS⟩ : S) ∈ U ⊔ V := by rw [hUV.sup_eq_top]; trivial
  obtain ⟨u', hu', v', hv', huv'⟩ := Submodule.mem_sup.mp htop
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hu'
  have hVspan : V = Submodule.span ℂ ({w} : Set S) := by
    refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
    · rwa [Submodule.span_singleton_le_iff_mem]
    · rw [finrank_span_singleton hw0, hfinV]
  rw [hVspan] at hv'
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hv'
  refine ⟨a, b, ?_⟩
  have := congrArg Subtype.val huv'
  simpa [← ha, ← hb] using this.symm

/-- Given a 2-dimensional submodule `S` of `Cn 3`, find a vector `e ∉ S` so every `x : Cn 3`
decomposes as `i + c • e` with `i ∈ S`. -/
private theorem exists_outside_finrank_two {S : Submodule ℂ (Cn 3)}
    (hS : Module.finrank ℂ S = 2) :
    ∃ e : Cn 3, e ∉ S ∧ ∀ x : Cn 3, ∃ i ∈ S, ∃ c : ℂ, x = i + c • e := by
  obtain ⟨W, hSW⟩ := Submodule.exists_isCompl S
  have hfinW : Module.finrank ℂ W = 1 := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hSW
    rw [hS, finrank_euclideanSpace_fin] at hsum; omega
  obtain ⟨e, he0, hWspan⟩ := exists_span_singleton_of_finrank_eq_one hfinW
  have heS : e ∉ S := fun h ↦ by
    have hmem : e ∈ S ⊓ W := ⟨h, hWspan ▸ Submodule.subset_span rfl⟩
    rw [hSW.disjoint.eq_bot, Submodule.mem_bot] at hmem
    exact he0 hmem
  refine ⟨e, heS, fun x ↦ ?_⟩
  have htop : x ∈ S ⊔ W := by rw [hSW.sup_eq_top]; trivial
  obtain ⟨i, hiS, w, hwW, rfl⟩ := Submodule.mem_sup.mp htop
  rw [hWspan] at hwW
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hwW
  exact ⟨i, hiS, c, rfl⟩

/-- Derived submodule `[μ, μ]` of an algebra `μ : AlgSpace 3`. -/
private def derivedSubmodule (μ : AlgSpace 3) : Submodule ℂ (Cn 3) :=
  Submodule.span ℂ {z : Cn 3 | ∃ x y : Cn 3, μ x y = z}

private theorem mul_mem_derivedSubmodule (μ : AlgSpace 3) (x y : Cn 3) :
    μ x y ∈ derivedSubmodule μ :=
  Submodule.subset_span ⟨x, y, rfl⟩

private theorem derivedSubmodule_ne_bot {μ : AlgSpace 3} (hμ : μ ≠ 0) :
    derivedSubmodule μ ≠ ⊥ := by
  intro hbot
  apply hμ
  refine AlgSpace.ext fun x y ↦ ?_
  have hm := mul_mem_derivedSubmodule μ x y
  rw [hbot, Submodule.mem_bot] at hm
  simpa using hm

private theorem exists_sq_eq_complex (z : ℂ) : ∃ s : ℂ, s * s = z := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq z zero_lt_two
  exact ⟨s, by simpa [sq] using hs⟩

end Helpers

/-! ### Part 1: Three-Dimensional Complex Lie Algebras -/

section ThreeDimLie

private theorem lie_case_finrank_one {μ : AlgSpace 3} (hμ : μ ≠ 0) (hlie : IsLieAlg μ)
    (h1 : Module.finrank ℂ (derivedSubmodule μ) = 1) :
    AreIsomorphic μ algL1 ∨ AreIsomorphic μ algL2 := by
  obtain ⟨z, hz0, hI⟩ := exists_span_singleton_of_finrank_eq_one h1
  let ℓ : Cn 3 →ₗ[ℂ] ℂ := coordFunc z
  have hmul (x y : Cn 3) : μ x y = ℓ (μ x y) • z :=
    eq_coordFunc_smul_of_mem_span hz0 (hI ▸ mul_mem_derivedSubmodule μ x y)
  by_cases hcent : ∀ x : Cn 3, μ x z = 0
  · left
    have hex : ∃ u v : Cn 3, μ u v ≠ 0 := by
      by_contra h0; push Not at h0
      exact hμ (AlgSpace.ext fun x y ↦ by simp [h0 x y])
    obtain ⟨u, v, huv⟩ := hex
    have hc : ℓ (μ u v) ≠ 0 := fun h0 ↦ huv (by rw [hmul u v, h0, zero_smul])
    let c₀ : ℂ := ℓ (μ u v)
    let v₀ : Cn 3 := c₀⁻¹ • u
    have hv₀v : μ v₀ v = z := by
      change μ (c₀⁻¹ • u) v = z
      rw [AlgSpace.map_smul_left, hmul u v, smul_smul, inv_mul_cancel₀ hc, one_smul]
    have hli : LinearIndependent ℂ ![v₀, v, z] := linearIndependent_fin3 fun a b c habc ↦ by
      have ha : a = 0 := by
        have h := congrArg (fun t ↦ μ t v) habc
        simp only [AlgSpace.map_add_left, AlgSpace.map_smul_left, hv₀v, hlie.mul_self,
          hlie.skew v z, hcent v, neg_zero, smul_zero, add_zero, AlgSpace.map_zero_left] at h
        exact (smul_eq_zero.mp h).resolve_right hz0
      have hb : b = 0 := by
        have h := congrArg (fun t ↦ μ v₀ t) habc
        simp only [AlgSpace.map_add_right, AlgSpace.map_smul_right, hv₀v, hlie.mul_self,
          hcent v₀, smul_zero, zero_add, add_zero, AlgSpace.map_zero_right] at h
        exact (smul_eq_zero.mp h).resolve_right hz0
      rw [ha, hb, zero_smul, zero_smul, zero_add, zero_add] at habc
      exact ⟨ha, hb, (smul_eq_zero.mp habc).resolve_right hz0⟩
    refine areIsomorphic_of_lie_table hlie isLieAlg_algL1 ![v₀, v, z] hli fun ψ hψ ↦ ?_
    refine ⟨?_, ?_, ?_⟩
    · have : algL1 (stdBasis 3 0) (stdBasis 3 1) = stdBasis 3 2 := by simp [stdBasis_ofLp]
      simp [this, hψ 2, hv₀v]
    · have : algL1 (stdBasis 3 2) (stdBasis 3 0) = 0 := by simp [stdBasis_ofLp]
      simp [this, hlie.skew v₀ z, hcent v₀]
    · have : algL1 (stdBasis 3 2) (stdBasis 3 1) = 0 := by simp [stdBasis_ofLp]
      simp [this, hlie.skew v z, hcent v]
  · right
    push Not at hcent
    obtain ⟨x, hxz⟩ := hcent
    have hc : ℓ (μ x z) ≠ 0 := fun h0 ↦ hxz (by
      have := hmul x z; rw [h0, zero_smul] at this; exact this)
    let c₀ : ℂ := ℓ (μ x z)
    let v₀ : Cn 3 := c₀⁻¹ • x
    have hv₀z : μ v₀ z = z := by
      change μ (c₀⁻¹ • x) z = z
      rw [AlgSpace.map_smul_left, hmul x z, smul_smul, inv_mul_cancel₀ hc, one_smul]
    have hv₀0 : v₀ ≠ 0 := fun h0 ↦ hz0 (by rw [← hv₀z, h0, AlgSpace.map_zero_left])
    let f : Cn 3 →ₗ[ℂ] ℂ := ℓ.comp (leftMulOp μ v₀)
    have hker_ge : 2 ≤ Module.finrank ℂ (LinearMap.ker f) := by
      have h := LinearMap.finrank_range_add_finrank_ker f
      have hle : Module.finrank ℂ (LinearMap.range f) ≤ 1 := by
        simpa using Submodule.finrank_le (LinearMap.range f)
      rw [finrank_euclideanSpace_fin] at h; omega
    have hnotle : ¬ LinearMap.ker f ≤ Submodule.span ℂ ({v₀} : Set (Cn 3)) := by
      intro hle
      have hfin := Submodule.finrank_mono hle
      rw [finrank_span_singleton hv₀0] at hfin; omega
    obtain ⟨w, hwker, hwnot⟩ := IsConcreteLE.not_le_iff_exists.mp hnotle
    have hv₀w : μ v₀ w = 0 := by
      have hf : ℓ (μ v₀ w) = 0 := hwker
      rw [hmul v₀ w, hf, zero_smul]
    let r : ℂ := ℓ (μ w z)
    let v₂ : Cn 3 := w - r • v₀
    have hv₀v₂ : μ v₀ v₂ = 0 := by
      simp [v₂, hv₀w, hlie.mul_self]
    have hv₂z : μ v₂ z = 0 := by
      have hwz : μ w z = r • z := hmul w z
      simp [v₂, hwz, hv₀z]
    have hli : LinearIndependent ℂ ![v₀, z, v₂] := linearIndependent_fin3 fun a b c habc ↦ by
      have hb : b = 0 := by
        have h := congrArg (fun t ↦ μ v₀ t) habc
        simp only [AlgSpace.map_add_right, AlgSpace.map_smul_right, hlie.mul_self, hv₀z, hv₀v₂,
          smul_zero, zero_add, add_zero, AlgSpace.map_zero_right] at h
        exact (smul_eq_zero.mp h).resolve_right hz0
      rw [hb, zero_smul, add_zero] at habc
      have hc0 : c = 0 := by
        by_contra hcn
        apply hwnot
        refine Submodule.mem_span_singleton.mpr ⟨c⁻¹ * (c * r - a), ?_⟩
        have hcw : c • w = (c * r - a) • v₀ := by
          have : a • v₀ + c • (w - r • v₀) = 0 := habc
          linear_combination (norm := module) this
        calc (c⁻¹ * (c * r - a)) • v₀ = c⁻¹ • ((c * r - a) • v₀) := by rw [mul_smul]
          _ = c⁻¹ • (c • w) := by rw [hcw]
          _ = w := by rw [smul_smul, inv_mul_cancel₀ hcn, one_smul]
      rw [hc0, zero_smul, add_zero] at habc
      exact ⟨(smul_eq_zero.mp habc).resolve_right hv₀0, hb, hc0⟩
    refine areIsomorphic_of_lie_table hlie isLieAlg_algL2 ![v₀, z, v₂] hli fun ψ hψ ↦ ?_
    refine ⟨?_, ?_, ?_⟩
    · have : algL2 (stdBasis 3 0) (stdBasis 3 1) = stdBasis 3 1 := by simp [stdBasis_ofLp]
      simp [this, hψ 1, hv₀z]
    · have : algL2 (stdBasis 3 2) (stdBasis 3 0) = 0 := by simp [stdBasis_ofLp]
      simp [this, hlie.skew v₀ v₂, hv₀v₂]
    · have : algL2 (stdBasis 3 2) (stdBasis 3 1) = 0 := by simp [stdBasis_ofLp]
      simp [this, hv₂z]

/-- If `finrank (derivedSubmodule μ) = 2` for a 3D Lie algebra, then `derivedSubmodule μ` is
abelian. -/
private theorem derivedSubmodule_abelian_of_finrank_two {μ : AlgSpace 3} (hlie : IsLieAlg μ)
    (h2 : Module.finrank ℂ (derivedSubmodule μ) = 2) :
    ∀ x ∈ derivedSubmodule μ, ∀ y ∈ derivedSubmodule μ, μ x y = 0 := by
  by_contra hnot
  push Not at hnot
  obtain ⟨u, huI, v, hvI, huv⟩ := hnot
  let I := derivedSubmodule μ
  let b : Cn 3 := μ u v
  have hbI : b ∈ I := mul_mem_derivedSubmodule μ u v
  have hb0 : b ≠ 0 := huv
  obtain ⟨a', ha'I, ha'not, hspanI⟩ := exists_compl_in_finrank_two h2 hbI hb0
  have ha'b : μ a' b ≠ 0 := by
    intro h0
    obtain ⟨p₁, q₁, hu_eq⟩ := hspanI u huI
    obtain ⟨p₂, q₂, hv_eq⟩ := hspanI v hvI
    apply huv
    change μ u v = 0
    rw [hu_eq, hv_eq]
    simp only [AlgSpace.map_add_left, AlgSpace.map_add_right, AlgSpace.map_smul_left,
      AlgSpace.map_smul_right, hlie.mul_self, h0, hlie.skew a' b, neg_zero, smul_zero, add_zero]
  have hmulI_span (x y : Cn 3) (hx : x ∈ I) (hy : y ∈ I) :
      μ x y ∈ Submodule.span ℂ ({b} : Set (Cn 3)) := by
    have hUVspan : Submodule.span ℂ ({u, v} : Set (Cn 3)) = I := by
      refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
      · rw [Submodule.span_le]; rintro t (rfl | rfl) <;> assumption
      · have hli : LinearIndependent ℂ ![u, v] := by
          rw [linearIndependent_fin2]
          refine ⟨fun h0 ↦ huv ?_, fun c hc ↦ huv ?_⟩
          · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0
            change μ u v = 0; rw [h0, AlgSpace.map_zero_right]
          · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hc
            change μ u v = 0; rw [← hc, AlgSpace.map_smul_left, hlie.mul_self, smul_zero]
        have hr : Set.range ![u, v] = ({u, v} : Set (Cn 3)) := by
          ext t
          simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.exists_fin_two,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, eq_comm]
        rw [← hr, finrank_span_eq_card hli, Fintype.card_fin, h2]
    have hx' : x ∈ Submodule.span ℂ ({u, v} : Set (Cn 3)) := hUVspan.symm ▸ hx
    have hy' : y ∈ Submodule.span ℂ ({u, v} : Set (Cn 3)) := hUVspan.symm ▸ hy
    rw [Submodule.mem_span_pair] at hx' hy'
    obtain ⟨c₁, d₁, rfl⟩ := hx'
    obtain ⟨c₂, d₂, rfl⟩ := hy'
    refine Submodule.mem_span_singleton.mpr ⟨c₁ * d₂ - d₁ * c₂, ?_⟩
    simp only [AlgSpace.map_add_left, AlgSpace.map_add_right, AlgSpace.map_smul_left,
      AlgSpace.map_smul_right, hlie.mul_self, hlie.skew u v, smul_neg, smul_smul, zero_add,
      add_zero, smul_zero, b]
    rw [sub_smul]; module
  obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp (hmulI_span a' b ha'I hbI)
  have hk0 : k ≠ 0 := fun h0 ↦ ha'b (by rw [← hk, h0, zero_smul])
  let a : Cn 3 := k⁻¹ • a'
  have haI : a ∈ I := Submodule.smul_mem I _ ha'I
  have hab : μ a b = b := by
    rw [AlgSpace.map_smul_left, ← hk, smul_smul, inv_mul_cancel₀ hk0, one_smul]
  have hanot : a ∉ Submodule.span ℂ ({b} : Set (Cn 3)) := by
    intro hmem
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    apply ha'not
    refine Submodule.mem_span_singleton.mpr ⟨k * c, ?_⟩
    have := congrArg (k • ·) hc
    simpa [a, smul_smul, mul_inv_cancel₀ hk0] using this
  have hspan_ab (x : Cn 3) (hx : x ∈ I) : ∃ p q : ℂ, x = p • a + q • b := by
    obtain ⟨q, p', rfl⟩ := hspanI x hx
    exact ⟨p' * k, q, by simp [a, smul_smul, mul_assoc, mul_inv_cancel₀ hk0]; abel⟩
  obtain ⟨c, hcI, hdecomp⟩ := exists_outside_finrank_two h2
  obtain ⟨p, q, hca⟩ := hspan_ab (μ c a) (mul_mem_derivedSubmodule μ c a)
  obtain ⟨r, s, hcb⟩ := hspan_ab (μ c b) (mul_mem_derivedSubmodule μ c b)
  have hjac := hlie.isLeibnizAlg.left_leibniz c a b
  rw [hab, hca, hcb] at hjac
  simp only [AlgSpace.map_add_left, AlgSpace.map_add_right, AlgSpace.map_smul_left,
    AlgSpace.map_smul_right, hlie.mul_self, hab, smul_zero, add_zero, zero_add] at hjac
  have hcomb : r • a + (s - (p + s)) • b = 0 := by
    rw [sub_smul, add_smul]
    calc r • a + (s • b - (p • b + s • b)) = (r • a + s • b) - (p • b + s • b) := by abel
      _ = 0 := sub_eq_zero.mpr hjac
  have hr : r = 0 := by
    by_contra hr0
    apply hanot
    refine Submodule.mem_span_singleton.mpr ⟨-(r⁻¹ * (s - (p + s))), ?_⟩
    have h1 : r • a = -(s - (p + s)) • b := by
      rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hcomb
    calc (-(r⁻¹ * (s - (p + s)))) • b = r⁻¹ • (-(s - (p + s)) • b) := by
          rw [smul_smul]; ring_nf
      _ = r⁻¹ • (r • a) := by rw [← h1]
      _ = a := by rw [smul_smul, inv_mul_cancel₀ hr0, one_smul]
  rw [hr, zero_smul, zero_add] at hcomb
  have hp : p = 0 := by
    have h0 := (smul_eq_zero.mp hcomb).resolve_right hb0
    linear_combination -h0
  have hI_le : I ≤ Submodule.span ℂ ({b} : Set (Cn 3)) := by
    rw [show I = derivedSubmodule μ from rfl, derivedSubmodule, Submodule.span_le]
    rintro _ ⟨x, y, rfl⟩
    obtain ⟨ix, hix, cx, rfl⟩ := hdecomp x
    obtain ⟨iy, hiy, cy, rfl⟩ := hdecomp y
    obtain ⟨px, qx, rfl⟩ := hspan_ab ix hix
    obtain ⟨py, qy, rfl⟩ := hspan_ab iy hiy
    rw [SetLike.mem_coe, Submodule.mem_span_singleton]
    refine ⟨px * qy - qx * py + cx * (py * q + qy * s) - cy * (px * q + qx * s), ?_⟩
    simp only [AlgSpace.map_add_left, AlgSpace.map_add_right, AlgSpace.map_smul_left,
      AlgSpace.map_smul_right, hlie.mul_self, hab, hlie.skew a b, hca, hcb, hp, hr, zero_smul,
      zero_add, hlie.skew c a, hlie.skew c b, smul_zero, add_zero, smul_neg, smul_smul]
    module
  have hle := Submodule.finrank_mono hI_le
  rw [h2, finrank_span_singleton hb0] at hle
  omega

private theorem lie_case_finrank_two {μ : AlgSpace 3} (hlie : IsLieAlg μ)
    (h2 : Module.finrank ℂ (derivedSubmodule μ) = 2) :
    (∃ α : ℂ, α ≠ 0 ∧ AreIsomorphic μ (algL3 α)) ∨ AreIsomorphic μ algL4 := by
  let I := derivedSubmodule μ
  have hab : ∀ x ∈ I, ∀ y ∈ I, μ x y = 0 := derivedSubmodule_abelian_of_finrank_two hlie h2
  obtain ⟨e₃, he₃I, hdecomp⟩ := exists_outside_finrank_two h2
  have hI_inv : ∀ x ∈ I, leftMulOp μ e₃ x ∈ I := fun x _ ↦ mul_mem_derivedSubmodule μ e₃ x
  let T : Module.End ℂ I := (leftMulOp μ e₃).restrict hI_inv
  have hT_surj : Function.Surjective T := by
    rw [← LinearMap.range_eq_top]
    have hle : I ≤ (LinearMap.range T).map I.subtype := by
      change derivedSubmodule μ ≤ (LinearMap.range T).map I.subtype
      rw [derivedSubmodule, Submodule.span_le]
      rintro _ ⟨x, y, rfl⟩
      obtain ⟨ix, hix, cx, rfl⟩ := hdecomp x
      obtain ⟨iy, hiy, cy, rfl⟩ := hdecomp y
      refine ⟨T ⟨cx • iy - cy • ix, Submodule.sub_mem I (Submodule.smul_mem I _ hiy)
        (Submodule.smul_mem I _ hix)⟩, ⟨_, rfl⟩, ?_⟩
      change μ e₃ (cx • iy - cy • ix) = μ (ix + cx • e₃) (iy + cy • e₃)
      simp only [AlgSpace.map_add_left, AlgSpace.map_add_right, AlgSpace.map_sub_right,
        AlgSpace.map_smul_left, AlgSpace.map_smul_right, hab ix hix iy hiy, hlie.mul_self,
        hlie.skew e₃ ix, smul_zero, zero_add, add_zero, smul_neg]
      module
    rw [eq_top_iff]
    intro v _
    obtain ⟨w, hw, hweq⟩ := hle v.2
    have hvw : w = v := Subtype.ext hweq
    exact hvw ▸ hw
  have hT_inj : Function.Injective T := (LinearMap.injective_iff_surjective (K := ℂ)).mpr hT_surj
  have hNontriv : Nontrivial I :=
    (Module.finrank_pos_iff (R := ℂ)).mp (by rw [show Module.finrank ℂ I = 2 from h2]; omega)
  obtain ⟨lam₁, hlam₁⟩ := Module.End.exists_eigenvalue T
  obtain ⟨u₁, hu₁_eig, hu₁0⟩ := hlam₁.exists_hasEigenvector
  rw [Module.End.mem_eigenspace_iff] at hu₁_eig
  have hlam₁0 : lam₁ ≠ 0 := fun h0 ↦ hu₁0 (hT_inj (by rw [hu₁_eig, h0, zero_smul, map_zero]))
  have hu₁_val0 : (u₁ : Cn 3) ≠ 0 := fun h0 ↦ hu₁0 (Subtype.ext h0)
  obtain ⟨w, hwI, hwnot, hspanI⟩ := exists_compl_in_finrank_two h2 u₁.2 hu₁_val0
  obtain ⟨c, lam₂, hTw⟩ := hspanI (μ e₃ w) (mul_mem_derivedSubmodule μ e₃ w)
  have hlam₂0 : lam₂ ≠ 0 := by
    intro h0
    rw [h0, zero_smul, add_zero] at hTw
    have hker : T ⟨lam₁ • w - c • u₁.1, Submodule.sub_mem I (Submodule.smul_mem I _ hwI)
        (Submodule.smul_mem I _ u₁.2)⟩ = 0 := by
      apply Subtype.ext
      change μ e₃ (lam₁ • w - c • u₁.1) = 0
      have hTu₁ : μ e₃ u₁.1 = lam₁ • u₁.1 := congrArg Subtype.val hu₁_eig
      rw [AlgSpace.map_sub_right, AlgSpace.map_smul_right, AlgSpace.map_smul_right, hTw, hTu₁,
        smul_smul, smul_smul, mul_comm, sub_self]
    have hzero : lam₁ • w - c • u₁.1 = 0 :=
      congrArg Subtype.val (hT_inj (hker.trans (map_zero T).symm))
    apply hwnot
    refine Submodule.mem_span_singleton.mpr ⟨lam₁⁻¹ * c, ?_⟩
    have h1 : lam₁ • w = c • u₁.1 := sub_eq_zero.mp hzero
    calc (lam₁⁻¹ * c) • u₁.1 = lam₁⁻¹ • (c • u₁.1) := by rw [mul_smul]
      _ = lam₁⁻¹ • (lam₁ • w) := by rw [← h1]
      _ = w := by rw [smul_smul, inv_mul_cancel₀ hlam₁0, one_smul]
  have hTu₁ : μ e₃ u₁.1 = lam₁ • u₁.1 := congrArg Subtype.val hu₁_eig
  have hli_I (x y : Cn 3) (hxI : x ∈ I) (hyI : y ∈ I) (hx0 : x ≠ 0)
      (hynot : y ∉ Submodule.span ℂ ({x} : Set (Cn 3))) :
      LinearIndependent ℂ ![x, y, lam₁⁻¹ • e₃] :=
    linearIndependent_fin3 fun a b d habd ↦ by
      have hd : d = 0 := by
        by_contra hd0
        apply he₃I
        have h1 : (d * lam₁⁻¹) • e₃ = -(a • x + b • y) := by
          rw [mul_smul]; exact eq_neg_of_add_eq_zero_right habd
        have hdl0 : d * lam₁⁻¹ ≠ 0 := mul_ne_zero hd0 (inv_ne_zero hlam₁0)
        have heq : e₃ = (d * lam₁⁻¹)⁻¹ • (-(a • x + b • y)) := by
          rw [← h1, smul_smul, inv_mul_cancel₀ hdl0, one_smul]
        rw [heq]
        exact Submodule.smul_mem I _ (Submodule.neg_mem I
          (Submodule.add_mem I (Submodule.smul_mem I _ hxI) (Submodule.smul_mem I _ hyI)))
      rw [hd, zero_smul, add_zero] at habd
      have hb : b = 0 := by
        by_contra hb0
        apply hynot
        refine Submodule.mem_span_singleton.mpr ⟨-(b⁻¹ * a), ?_⟩
        have h1 : b • y = -(a • x) := eq_neg_of_add_eq_zero_right habd
        calc (-(b⁻¹ * a)) • x = b⁻¹ • (-(a • x)) := by rw [smul_neg, smul_smul, neg_smul]
          _ = b⁻¹ • (b • y) := by rw [← h1]
          _ = y := by rw [smul_smul, inv_mul_cancel₀ hb0, one_smul]
      rw [hb, zero_smul, add_zero] at habd
      exact ⟨(smul_eq_zero.mp habd).resolve_right hx0, hb, hd⟩
  by_cases hJ : lam₂ = lam₁ ∧ c ≠ 0
  · right
    obtain ⟨hlam_eq, hc0⟩ := hJ
    rw [hlam_eq] at hTw
    let v₀ : Cn 3 := w
    let v₁ : Cn 3 := (c / lam₁) • u₁.1
    let v₂ : Cn 3 := lam₁⁻¹ • e₃
    have hv₁I : v₁ ∈ I := Submodule.smul_mem I _ u₁.2
    have hv₀0 : v₀ ≠ 0 := fun h0 ↦ hwnot (by rw [show w = 0 from h0]; exact Submodule.zero_mem _)
    have hv₁not : v₁ ∉ Submodule.span ℂ ({v₀} : Set (Cn 3)) := by
      intro hmem
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hmem
      have hcl0 : c / lam₁ ≠ 0 := div_ne_zero hc0 hlam₁0
      have ht0 : t ≠ 0 := fun h0 ↦ by
        rw [h0, zero_smul] at ht
        exact (smul_eq_zero.mp ht.symm).elim hcl0 hu₁_val0
      apply hwnot
      refine Submodule.mem_span_singleton.mpr ⟨t⁻¹ * (c / lam₁), ?_⟩
      calc (t⁻¹ * (c / lam₁)) • u₁.1 = t⁻¹ • v₁ := by rw [mul_smul]
        _ = t⁻¹ • (t • v₀) := by rw [← ht]
        _ = w := by rw [smul_smul, inv_mul_cancel₀ ht0, one_smul]
    have hli : LinearIndependent ℂ ![v₀, v₁, v₂] := hli_I v₀ v₁ hwI hv₁I hv₀0 hv₁not
    refine areIsomorphic_of_lie_table hlie isLieAlg_algL4 ![v₀, v₁, v₂] hli fun ψ hψ ↦ ?_
    refine ⟨?_, ?_, ?_⟩
    · have : algL4 (stdBasis 3 0) (stdBasis 3 1) = 0 := by simp [stdBasis_ofLp]
      simp [this, hab v₀ hwI v₁ hv₁I]
    · have : algL4 (stdBasis 3 2) (stdBasis 3 0) = stdBasis 3 0 + stdBasis 3 1 := by
        simp [stdBasis_ofLp]
      rw [this, map_add, hψ 0, hψ 1]
      change v₀ + v₁ = μ v₂ v₀
      simp only [v₀, v₁, v₂, AlgSpace.map_smul_left, hTw, smul_add, smul_smul,
        inv_mul_cancel₀ hlam₁0, one_smul, div_eq_inv_mul, mul_comm lam₁⁻¹ c, add_comm]
    · have : algL4 (stdBasis 3 2) (stdBasis 3 1) = stdBasis 3 1 := by simp [stdBasis_ofLp]
      rw [this, hψ 1]
      change v₁ = μ v₂ v₁
      simp only [v₁, v₂, AlgSpace.map_smul_left, AlgSpace.map_smul_right, hTu₁, smul_smul]
      congr 1; field_simp [hlam₁0]
  · left
    have hdiag : ∃ w' : Cn 3, w' ∈ I ∧ w' ∉ Submodule.span ℂ ({u₁.1} : Set (Cn 3)) ∧
        μ e₃ w' = lam₂ • w' := by
      by_cases hc0 : c = 0
      · exact ⟨w, hwI, hwnot, by rw [hTw, hc0, zero_smul, zero_add]⟩
      · have hne : lam₂ - lam₁ ≠ 0 := sub_ne_zero.mpr fun heq ↦ hJ ⟨heq, hc0⟩
        let t : ℂ := c / (lam₂ - lam₁)
        let w' : Cn 3 := w + t • u₁.1
        refine ⟨w', Submodule.add_mem I hwI (Submodule.smul_mem I _ u₁.2), ?_, ?_⟩
        · intro hmem
          obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hmem
          apply hwnot
          refine Submodule.mem_span_singleton.mpr ⟨s - t, ?_⟩
          rw [sub_smul]; exact (eq_sub_of_add_eq hs.symm).symm
        · simp only [w', AlgSpace.map_add_right, AlgSpace.map_smul_right, hTw, hTu₁, smul_add,
            smul_smul]
          have hcoeff : c + t * lam₁ = lam₂ * t := by
            simp only [t]; field_simp [hne]; ring
          rw [add_right_comm, ← add_smul, hcoeff, add_comm]
    obtain ⟨w', hw'I, hw'not, hTw'⟩ := hdiag
    refine ⟨lam₂ / lam₁, div_ne_zero hlam₂0 hlam₁0, ?_⟩
    let v₂ : Cn 3 := lam₁⁻¹ • e₃
    have hli : LinearIndependent ℂ ![u₁.1, w', v₂] := hli_I u₁.1 w' u₁.2 hw'I hu₁_val0 hw'not
    refine areIsomorphic_of_lie_table hlie (isLieAlg_algL3 _) ![u₁.1, w', v₂] hli fun ψ hψ ↦ ?_
    refine ⟨?_, ?_, ?_⟩
    · have : algL3 (lam₂ / lam₁) (stdBasis 3 0) (stdBasis 3 1) = 0 := by simp [stdBasis_ofLp]
      simp [this, hab u₁.1 u₁.2 w' hw'I]
    · have : algL3 (lam₂ / lam₁) (stdBasis 3 2) (stdBasis 3 0) = stdBasis 3 0 := by
        simp [stdBasis_ofLp]
      rw [this, hψ 0]
      change u₁.1 = μ v₂ u₁.1
      simp only [v₂, AlgSpace.map_smul_left, hTu₁, smul_smul, inv_mul_cancel₀ hlam₁0, one_smul]
    · have : algL3 (lam₂ / lam₁) (stdBasis 3 2) (stdBasis 3 1) = (lam₂ / lam₁) • stdBasis 3 1 := by
        simp [stdBasis_ofLp]
      rw [this, map_smul, hψ 1]
      change (lam₂ / lam₁) • w' = μ v₂ w'
      simp only [v₂, AlgSpace.map_smul_left, hTw', smul_smul, div_eq_inv_mul]

/-- An endomorphism of a finite-dimensional complex vector space with no nonzero eigenvalue is
nilpotent. -/
private theorem isNilpotent_of_no_nonzero_eigenvalue {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {f : Module.End ℂ V}
    (h : ∀ lam : ℂ, lam ≠ 0 → ¬ f.HasEigenvalue lam) :
    IsNilpotent f := by
  have hgen0 : f.maxGenEigenspace 0 = ⊤ := by
    rw [← Module.End.iSup_maxGenEigenspace_eq_top f]
    refine le_antisymm (le_iSup f.maxGenEigenspace 0) (iSup_le fun lam ↦ ?_)
    by_cases hlam : lam = 0
    · rw [hlam]
    · have hbot : f.maxGenEigenspace lam = ⊥ := by
        by_contra hne
        have hunif : f.HasUnifEigenvalue lam ⊤ := hne
        have heig : f.HasEigenvalue lam :=
          (Module.End.hasUnifEigenvalue_iff_hasUnifEigenvalue_one
            (by exact WithTop.coe_lt_top 0)).mp hunif
        exact h lam hlam heig
      rw [hbot]; exact bot_le
  refine ((LinearMap.charpoly_nilpotent_tfae f).out 1 3).mpr fun m ↦ ?_
  have hm : m ∈ f.maxGenEigenspace 0 := hgen0 ▸ trivial
  rw [Module.End.mem_maxGenEigenspace] at hm
  simpa using hm

private theorem lie_case_finrank_three {μ : AlgSpace 3} (hlie : IsLieAlg μ)
    (h3 : Module.finrank ℂ (derivedSubmodule μ) = 3) :
    AreIsomorphic μ algL5 := by
  have htop : derivedSubmodule μ = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [h3, finrank_euclideanSpace_fin])
  have htrace : ∀ x : Cn 3, LinearMap.trace ℂ (Cn 3) (leftMulOp μ x) = 0 := by
    have hlin : ∀ x ∈ derivedSubmodule μ, LinearMap.trace ℂ (Cn 3) (leftMulOp μ x) = 0 := by
      intro x hx
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨a, b, rfl⟩
        have hcomm : leftMulOp μ (μ a b) =
            leftMulOp μ a * leftMulOp μ b - leftMulOp μ b * leftMulOp μ a := by
          refine LinearMap.ext fun z ↦ ?_
          simp only [LinearMap.sub_apply, mul_apply_eq_comp, leftMulOp_apply]
          exact eq_sub_of_add_eq (hlie.isLeibnizAlg.left_leibniz a b z).symm
        rw [hcomm, map_sub, LinearMap.trace_mul_comm, sub_self]
      · simp
      · intro x y _ _ hx hy
        have hadd : leftMulOp μ (x + y) = leftMulOp μ x + leftMulOp μ y :=
          map_add (leftMulBilin μ) x y
        rw [hadd, map_add, hx, hy, add_zero]
      · intro c x _ hx
        have hsmul : leftMulOp μ (c • x) = c • leftMulOp μ x :=
          map_smul (leftMulBilin μ) c x
        rw [hsmul, map_smul, hx, smul_zero]
    exact fun x ↦ hlin x (htop ▸ trivial)
  have hex_ev : ∃ x : Cn 3, ∃ lam : ℂ, lam ≠ 0 ∧ (leftMulOp μ x).HasEigenvalue lam := by
    by_contra hnone
    push Not at hnone
    have hnilp_ad : ∀ x : Cn 3, IsNilpotent (leftMulOp μ x) := fun x ↦
      isNilpotent_of_no_nonzero_eigenvalue (hnone x)
    let _ := BracketAlg.toLieRing hlie
    let _ := BracketAlg.toLieAlgebra hlie
    have hnilp_lie : LieRing.IsNilpotent (BracketAlg μ) := by
      rw [LieAlgebra.isNilpotent_iff_forall (R := ℂ)]
      intro x
      obtain ⟨k, hk⟩ := hnilp_ad x.val
      refine ⟨k, LinearMap.ext fun y ↦ ?_⟩
      have hpow : ∀ m : ℕ, ∀ z : BracketAlg μ,
          (((LieAlgebra.ad ℂ (BracketAlg μ) x) ^ m) z).val = ((leftMulOp μ x.val) ^ m) z.val := by
        intro m
        induction m with
        | zero => intro z; rfl
        | succ m ih =>
          intro z
          rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
          change μ x.val ((((LieAlgebra.ad ℂ (BracketAlg μ) x) ^ m) z).val) =
            μ x.val (((leftMulOp μ x.val) ^ m) z.val)
          rw [ih z]
      apply BracketAlg.ext
      rw [hpow k y, hk, LinearMap.zero_apply]; rfl
    have hlcs_top : ∀ k : ℕ,
        LieModule.lowerCentralSeries ℂ (BracketAlg μ) (BracketAlg μ) k = ⊤ := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [LieModule.lowerCentralSeries_succ, ih, eq_top_iff]
        intro z _
        have hz : z.val ∈ derivedSubmodule μ := htop ▸ trivial
        have hmap : ∀ w ∈ derivedSubmodule μ,
            (⟨w⟩ : BracketAlg μ) ∈ (⁅(⊤ : LieIdeal ℂ (BracketAlg μ)),
              (⊤ : LieSubmodule ℂ (BracketAlg μ) (BracketAlg μ))⁆ :
              LieSubmodule ℂ (BracketAlg μ) (BracketAlg μ)) := by
          intro w hw
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
          · rintro _ ⟨a, b, rfl⟩
            exact LieSubmodule.lie_mem_lie (x := (⟨a⟩ : BracketAlg μ))
              (m := (⟨b⟩ : BracketAlg μ)) trivial trivial
          · exact zero_mem _
          · intro x y _ _ hx hy; exact add_mem hx hy
          · intro c x _ hx; exact SMulMemClass.smul_mem c hx
        exact hmap z.val hz
    obtain ⟨k, hk⟩ := (LieModule.isNilpotent_iff ℂ (BracketAlg μ) (BracketAlg μ)).mp hnilp_lie
    rw [hlcs_top k] at hk
    have hnt : Nontrivial (BracketAlg μ) :=
      Module.finrank_pos_iff.mp (by rw [BracketAlg.finrank_eq]; omega)
    exact top_ne_bot hk
  obtain ⟨x, lam, hlam0, hev⟩ := hex_ev
  obtain ⟨u, hu_eig, hu0⟩ := hev.exists_hasEigenvector
  rw [Module.End.mem_eigenspace_iff] at hu_eig
  let h : Cn 3 := (2 / lam) • x
  have hhu : μ h u = (2 : ℂ) • u := by
    change μ ((2 / lam) • x) u = (2 : ℂ) • u
    rw [AlgSpace.map_smul_left, show μ x u = lam • u from hu_eig, smul_smul]
    congr 1; field_simp [hlam0]
  have hh0 : h ≠ 0 := fun h0 ↦ by
    have : (2 : ℂ) • u = 0 := by rw [← hhu, h0, AlgSpace.map_zero_left]
    exact (smul_eq_zero.mp this).elim (by norm_num) hu0
  have hli_uh : LinearIndependent ℂ ![u, h] := by
    rw [linearIndependent_fin2]
    refine ⟨hh0, fun c hc ↦ ?_⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hc
    have h1 := congrArg (fun t ↦ μ h t) hc
    rw [AlgSpace.map_smul_right, hlie.mul_self, smul_zero, hhu] at h1
    exact (smul_eq_zero.mp h1.symm).elim (by norm_num) hu0
  have hfin_uh : Module.finrank ℂ (Submodule.span ℂ ({u, h} : Set (Cn 3))) = 2 := by
    have hr : Set.range ![u, h] = ({u, h} : Set (Cn 3)) := by
      ext t
      simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.exists_fin_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, eq_comm]
    rw [← hr, finrank_span_eq_card hli_uh, Fintype.card_fin]
  obtain ⟨w, hw_not, hdecomp_w⟩ := exists_outside_finrank_two hfin_uh
  have hli_uhw : LinearIndependent ℂ ![u, h, w] := linearIndependent_fin3 fun a b c habc ↦ by
    have hc : c = 0 := by
      by_contra hc0
      apply hw_not
      have h1 : c • w = -(a • u + b • h) := eq_neg_of_add_eq_zero_right habc
      have hw_eq : w = c⁻¹ • (-(a • u + b • h)) := by
        rw [← h1, smul_smul, inv_mul_cancel₀ hc0, one_smul]
      rw [hw_eq]
      exact Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr rfl)))))
    rw [hc, zero_smul, add_zero] at habc
    have h0 : a = 0 ∧ b = 0 := by
      rw [Fintype.linearIndependent_iff] at hli_uh
      have hsum : ∑ i : Fin 2, ![a, b] i • ![u, h] i = 0 := by
        simpa [Fin.sum_univ_two] using habc
      exact ⟨hli_uh ![a, b] hsum 0, hli_uh ![a, b] hsum 1⟩
    exact ⟨h0.1, h0.2, hc⟩
  let B : Module.Basis (Fin 3) ℂ (Cn 3) := basisOfLinearIndependentOfCardEqFinrank hli_uhw (by simp)
  have hB0 : B 0 = u := by simp [B]
  have hB1 : B 1 = h := by simp [B]
  have hB2 : B 2 = w := by simp [B]
  let p : ℂ := B.repr (μ h w) 0
  let q : ℂ := B.repr (μ h w) 1
  let r : ℂ := B.repr (μ h w) 2
  have hhw : μ h w = p • u + q • h + r • w := by
    have hs := (B.sum_repr (μ h w)).symm
    rw [Fin.sum_univ_three, hB0, hB1, hB2] at hs
    exact hs
  have hr : r = -2 := by
    have htr := htrace h
    rw [LinearMap.trace_eq_matrix_trace ℂ B (leftMulOp μ h), Matrix.trace,
      Fin.sum_univ_three] at htr
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, leftMulOp_apply, hB0, hB1, hB2,
      hhu, hlie.mul_self, map_zero, Finsupp.zero_apply, add_zero] at htr
    have h00 : B.repr ((2 : ℂ) • u) 0 = 2 := by
      rw [map_smul, ← hB0, B.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul,
        mul_one]
    rw [h00] at htr
    linear_combination htr
  let v : Cn 3 := w - (p / 4) • u - (q / 2) • h
  have hhv : μ h v = (-2 : ℂ) • v := by
    simp only [v, AlgSpace.map_sub_right, AlgSpace.map_smul_right, hhw, hhu, hlie.mul_self,
      hr, smul_zero, sub_zero, smul_sub, smul_smul]
    module
  have hli_uvh : LinearIndependent ℂ ![u, v, h] := linearIndependent_fin3 fun a b c habc ↦ by
    have h1 : (a - b * (p / 4)) • u + (c - b * (q / 2)) • h + b • w = 0 := by
      simp only [v, smul_sub, smul_smul] at habc
      linear_combination (norm := module) habc
    rw [Fintype.linearIndependent_iff] at hli_uhw
    have hsum : ∑ i : Fin 3, ![a - b * (p / 4), c - b * (q / 2), b] i • ![u, h, w] i = 0 := by
      simpa [Fin.sum_univ_three] using h1
    have hb : b = 0 := hli_uhw _ hsum 2
    have ha : a - b * (p / 4) = 0 := hli_uhw _ hsum 0
    have hc : c - b * (q / 2) = 0 := hli_uhw _ hsum 1
    rw [hb, zero_mul, sub_zero] at ha hc
    exact ⟨ha, hb, hc⟩
  let B' : Module.Basis (Fin 3) ℂ (Cn 3) :=
    basisOfLinearIndependentOfCardEqFinrank hli_uvh (by simp)
  have hB'0 : B' 0 = u := by simp [B']
  have hB'1 : B' 1 = v := by simp [B']
  have hB'2 : B' 2 = h := by simp [B']
  let a₀ : ℂ := B'.repr (μ u v) 0
  let a₁ : ℂ := B'.repr (μ u v) 1
  let a₂ : ℂ := B'.repr (μ u v) 2
  have huv_eq : μ u v = a₀ • u + a₁ • v + a₂ • h := by
    have hs := (B'.sum_repr (μ u v)).symm
    rw [Fin.sum_univ_three, hB'0, hB'1, hB'2] at hs
    exact hs
  have hjac : μ h (μ u v) = 0 := by
    rw [hlie.isLeibnizAlg.left_leibniz h u v, hhu, hhv, AlgSpace.map_smul_left,
      AlgSpace.map_smul_right, ← add_smul]
    norm_num
  rw [huv_eq, AlgSpace.map_add_right, AlgSpace.map_add_right, AlgSpace.map_smul_right,
    AlgSpace.map_smul_right, AlgSpace.map_smul_right, hhu, hhv, hlie.mul_self, smul_zero,
    add_zero, smul_smul, smul_smul] at hjac
  have ha01 : a₀ = 0 ∧ a₁ = 0 := by
    rw [Fintype.linearIndependent_iff] at hli_uvh
    have hsum : ∑ i : Fin 3, ![a₀ * 2, a₁ * (-2), 0] i • ![u, v, h] i = 0 := by
      simpa [Fin.sum_univ_three] using hjac
    have h0 : a₀ * 2 = 0 := hli_uvh _ hsum 0
    have h1 : a₁ * (-2) = 0 := hli_uvh _ hsum 1
    exact ⟨(mul_eq_zero.mp h0).resolve_right (by norm_num),
      (mul_eq_zero.mp h1).resolve_right (by norm_num)⟩
  rw [ha01.1, ha01.2, zero_smul, zero_smul, zero_add, zero_add] at huv_eq
  have ha₂0 : a₂ ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at huv_eq
    have hle : derivedSubmodule μ ≤ Submodule.span ℂ ({u, v} : Set (Cn 3)) := by
      rw [derivedSubmodule, Submodule.span_le]
      rintro _ ⟨x, y, rfl⟩
      have hx : x = B'.repr x 0 • u + B'.repr x 1 • v + B'.repr x 2 • h := by
        have hs := (B'.sum_repr x).symm
        rw [Fin.sum_univ_three, hB'0, hB'1, hB'2] at hs; exact hs
      have hy : y = B'.repr y 0 • u + B'.repr y 1 • v + B'.repr y 2 • h := by
        have hs := (B'.sum_repr y).symm
        rw [Fin.sum_univ_three, hB'0, hB'1, hB'2] at hs; exact hs
      rw [hx, hy]
      simp only [AlgSpace.map_add_left, AlgSpace.map_add_right, AlgSpace.map_smul_left,
        AlgSpace.map_smul_right, hlie.mul_self, huv_eq, hlie.skew u v, hhu, hhv, hlie.skew h u,
        hlie.skew h v, neg_zero, smul_zero, add_zero, zero_add, smul_neg, smul_smul]
      have huM : u ∈ Submodule.span ℂ ({u, v} : Set (Cn 3)) := Submodule.subset_span (Or.inl rfl)
      have hvM : v ∈ Submodule.span ℂ ({u, v} : Set (Cn 3)) := Submodule.subset_span (Or.inr rfl)
      exact Submodule.add_mem _
        (Submodule.add_mem _ (Submodule.smul_mem _ _ huM) (Submodule.smul_mem _ _ hvM))
        (Submodule.smul_mem _ _ (Submodule.add_mem _
          (Submodule.neg_mem _ (Submodule.smul_mem _ _ huM))
          (Submodule.neg_mem _ (Submodule.smul_mem _ _ hvM))))
    have hfin := Submodule.finrank_mono hle
    have hle2 : Module.finrank ℂ (Submodule.span ℂ ({u, v} : Set (Cn 3))) ≤ 2 := by
      calc Module.finrank ℂ (Submodule.span ℂ ({u, v} : Set (Cn 3)))
          ≤ ({u, v} : Finset (Cn 3)).card := by
            simpa using finrank_span_le_card ({u, v} : Set (Cn 3))
        _ ≤ 2 := Finset.card_le_two
    omega
  let v₀ : Cn 3 := a₂⁻¹ • u
  have hli : LinearIndependent ℂ ![v₀, v, h] := linearIndependent_fin3 fun a b c habc ↦ by
    rw [Fintype.linearIndependent_iff] at hli_uvh
    have hsum : ∑ i : Fin 3, ![a * a₂⁻¹, b, c] i • ![u, v, h] i = 0 := by
      simpa [Fin.sum_univ_three, v₀, mul_smul] using habc
    exact ⟨(mul_eq_zero.mp (hli_uvh _ hsum 0)).resolve_right (inv_ne_zero ha₂0),
      hli_uvh _ hsum 1, hli_uvh _ hsum 2⟩
  refine areIsomorphic_of_lie_table hlie isLieAlg_algL5 ![v₀, v, h] hli fun ψ hψ ↦ ?_
  refine ⟨?_, ?_, ?_⟩
  · have : algL5 (stdBasis 3 0) (stdBasis 3 1) = stdBasis 3 2 := by simp [stdBasis_ofLp]
    rw [this, hψ 2]
    change h = μ v₀ v
    rw [AlgSpace.map_smul_left, huv_eq, smul_smul, inv_mul_cancel₀ ha₂0, one_smul]
  · have : algL5 (stdBasis 3 2) (stdBasis 3 0) = (2 : ℂ) • stdBasis 3 0 := by
      simp [stdBasis_ofLp]
    rw [this, map_smul, hψ 0]
    change (2 : ℂ) • v₀ = μ h v₀
    rw [AlgSpace.map_smul_right, hhu, smul_smul, smul_smul, mul_comm]
  · have : algL5 (stdBasis 3 2) (stdBasis 3 1) = (-2 : ℂ) • stdBasis 3 1 := by
      simp [stdBasis_ofLp]
    rw [this, map_smul, hψ 1]
    exact hhv.symm

/-- Classification of nonzero three-dimensional complex Lie algebras: every nonzero 3D complex
Lie algebra is isomorphic to one of $\mathrm{L}_1$, $\mathrm{L}_2$, $\mathrm{L}_3(\alpha)$
($\alpha \neq 0$), $\mathrm{L}_4$, or $\mathrm{L}_5$. -/
theorem classification_threeDim_lie {μ : AlgSpace 3} (hμ : μ ≠ 0) (hlie : IsLieAlg μ) :
    AreIsomorphic μ algL1 ∨ AreIsomorphic μ algL2 ∨
      (∃ α : ℂ, α ≠ 0 ∧ AreIsomorphic μ (algL3 α)) ∨
      AreIsomorphic μ algL4 ∨ AreIsomorphic μ algL5 := by
  have hpos : 1 ≤ Module.finrank ℂ (derivedSubmodule μ) :=
    Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr (derivedSubmodule_ne_bot hμ))
  have hle : Module.finrank ℂ (derivedSubmodule μ) ≤ 3 := by
    simpa [finrank_euclideanSpace_fin] using Submodule.finrank_le (derivedSubmodule μ)
  have hcases : Module.finrank ℂ (derivedSubmodule μ) = 1 ∨
      Module.finrank ℂ (derivedSubmodule μ) = 2 ∨
      Module.finrank ℂ (derivedSubmodule μ) = 3 := by omega
  rcases hcases with h1 | h2 | h3
  · rcases lie_case_finrank_one hμ hlie h1 with hL1 | hL2
    · exact Or.inl hL1
    · exact Or.inr (Or.inl hL2)
  · rcases lie_case_finrank_two hlie h2 with hL3 | hL4
    · exact Or.inr (Or.inr (Or.inl hL3))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hL4)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (lie_case_finrank_three hlie h3))))

end ThreeDimLie

/-! ### Part 2: Three-Dimensional Complex Non-Lie Symmetric Leibniz Algebras -/

section ThreeDimNonLie

private theorem mul_self_mem_center_of_isSymLeibnizAlg {μ : AlgSpace 3}
    (hsym : IsSymLeibnizAlg μ) (x y : Cn 3) :
    μ (μ x x) y = 0 ∧ μ y (μ x x) = 0 := by
  have hl := hsym.isLeibnizAlg.left_leibniz x x y
  have hr := hsym.right_leibniz y x x
  exact ⟨by rw [← add_sub_cancel_right (μ (μ x x) y) (μ x (μ x y)), ← hl, sub_self],
    by rw [← add_sub_cancel_left (μ (μ y x) x) (μ y (μ x x)), ← hr, sub_self]⟩

/-- The Leibniz kernel `span {μ x x | x : Cn 3}` of a 3D algebra. -/
private def squareSpan (μ : AlgSpace 3) : Submodule ℂ (Cn 3) :=
  Submodule.span ℂ (Set.range fun x : Cn 3 ↦ μ x x)

private theorem mem_squareSpan_self (μ : AlgSpace 3) (x : Cn 3) :
    μ x x ∈ squareSpan μ :=
  Submodule.subset_span ⟨x, rfl⟩

private theorem add_swap_mem_squareSpan (μ : AlgSpace 3) (x y : Cn 3) :
    μ x y + μ y x ∈ squareSpan μ := by
  have h : μ x y + μ y x = μ (x + y) (x + y) - μ x x - μ y y := by
    simp only [AlgSpace.map_add_left, AlgSpace.map_add_right]; abel
  rw [h]
  exact Submodule.sub_mem _ (Submodule.sub_mem _ (mem_squareSpan_self μ (x + y))
    (mem_squareSpan_self μ x)) (mem_squareSpan_self μ y)

private theorem squareSpan_central {μ : AlgSpace 3} (hsym : IsSymLeibnizAlg μ)
    {z : Cn 3} (hz : z ∈ squareSpan μ) (y : Cn 3) :
    μ z y = 0 ∧ μ y z = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨x, rfl⟩
    exact mul_self_mem_center_of_isSymLeibnizAlg hsym x y
  · exact ⟨AlgSpace.map_zero_left μ y, AlgSpace.map_zero_right μ y⟩
  · intro a b _ _ ha hb
    exact ⟨by rw [AlgSpace.map_add_left, ha.1, hb.1, add_zero],
      by rw [AlgSpace.map_add_right, ha.2, hb.2, add_zero]⟩
  · intro c a _ ha
    exact ⟨by rw [AlgSpace.map_smul_left, ha.1, smul_zero],
      by rw [AlgSpace.map_smul_right, ha.2, smul_zero]⟩

/-- In a 3D non-Lie symmetric Leibniz algebra, `squareSpan μ` is necessarily 1-dimensional. -/
private theorem finrank_squareSpan_eq_one {μ : AlgSpace 3}
    (hsym : IsSymLeibnizAlg μ) (hnlie : ¬ IsLieAlg μ) :
    Module.finrank ℂ (squareSpan μ) = 1 := by
  have hne : squareSpan μ ≠ ⊥ := by
    intro hbot
    apply hnlie
    refine (isLieAlg_def μ).mpr ⟨fun x ↦ ?_, hsym.isLeibnizAlg⟩
    have hm := mem_squareSpan_self μ x
    rwa [hbot, Submodule.mem_bot] at hm
  have hpos : 1 ≤ Module.finrank ℂ (squareSpan μ) :=
    Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hne)
  have hle : Module.finrank ℂ (squareSpan μ) ≤ 3 := by
    simpa [finrank_euclideanSpace_fin] using Submodule.finrank_le (squareSpan μ)
  have hne3 : Module.finrank ℂ (squareSpan μ) ≠ 3 := by
    intro h3
    have htop : squareSpan μ = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [h3, finrank_euclideanSpace_fin])
    apply hne
    rw [Submodule.eq_bot_iff]
    intro z hz
    refine Submodule.span_induction ?_ rfl (fun _ _ _ _ ha hb ↦ by simp [ha, hb])
      (fun _ _ _ ha ↦ by simp [ha]) hz
    rintro _ ⟨x, rfl⟩
    exact (squareSpan_central hsym (htop ▸ trivial) x).1
  have hne2 : Module.finrank ℂ (squareSpan μ) ≠ 2 := by
    intro h2
    obtain ⟨e, _, hdecomp⟩ := exists_outside_finrank_two h2
    have hsub : squareSpan μ ≤ Submodule.span ℂ ({μ e e} : Set (Cn 3)) := by
      rw [squareSpan, Submodule.span_le]
      rintro _ ⟨x, rfl⟩
      obtain ⟨i, hi, c, rfl⟩ := hdecomp x
      rw [SetLike.mem_coe, Submodule.mem_span_singleton]
      refine ⟨c * c, ?_⟩
      simp only [AlgSpace.map_add_left, AlgSpace.map_add_right, AlgSpace.map_smul_left,
        AlgSpace.map_smul_right, (squareSpan_central hsym hi _).1,
        (squareSpan_central hsym hi _).2, zero_add, smul_smul]
    have hfin := Submodule.finrank_mono hsub
    have hle1 : Module.finrank ℂ (Submodule.span ℂ ({μ e e} : Set (Cn 3))) ≤ 1 := by
      by_cases h0 : μ e e = 0
      · rw [h0, Submodule.span_zero_singleton, finrank_bot]; exact Nat.zero_le 1
      · rw [finrank_span_singleton h0]
    omega
  omega

/-- Subcase A of 3D non-Lie symmetric Leibniz classification: all products lie in `span {e₀}`. -/
private theorem nonLie_subcase_A {μ : AlgSpace 3}
    {e₀ : Cn 3} (he₀0 : e₀ ≠ 0) (hcent : ∀ y, μ e₀ y = 0 ∧ μ y e₀ = 0)
    {W : Submodule ℂ (Cn 3)} (hcompl : IsCompl (Submodule.span ℂ ({e₀} : Set (Cn 3))) W)
    (hfinW : Module.finrank ℂ W = 2)
    (hmul_in : ∀ x y : Cn 3, μ x y ∈ Submodule.span ℂ ({e₀} : Set (Cn 3)))
    (hex_sq : ∃ u ∈ W, μ u u ≠ 0) :
    AreIsomorphic μ algS1 ∨ AreIsomorphic μ algS2 ∨ ∃ β : ℂ, AreIsomorphic μ (algS3 β) := by
  let ℓ : Cn 3 →ₗ[ℂ] ℂ := coordFunc e₀
  let B : Cn 3 → Cn 3 → ℂ := fun x y ↦ ℓ (μ x y)
  have hB (x y : Cn 3) : μ x y = B x y • e₀ := eq_coordFunc_smul_of_mem_span he₀0 (hmul_in x y)
  have hB_smul_l (c : ℂ) (x y : Cn 3) : B (c • x) y = c * B x y := by simp [B]
  have hB_smul_r (c : ℂ) (x y : Cn 3) : B x (c • y) = c * B x y := by simp [B]
  obtain ⟨u₀, hu₀W, hu₀sq⟩ := hex_sq
  have hBu₀ : B u₀ u₀ ≠ 0 := fun h0 ↦ hu₀sq (by rw [hB u₀ u₀, h0, zero_smul])
  obtain ⟨s, hs⟩ := exists_sq_eq_complex (B u₀ u₀)
  have hs0 : s ≠ 0 := fun h0 ↦ hBu₀ (by rw [← hs, h0, mul_zero])
  let u : Cn 3 := s⁻¹ • u₀
  have huW : u ∈ W := Submodule.smul_mem W _ hu₀W
  have hBuu : B u u = 1 := by
    rw [hB_smul_l, hB_smul_r, ← hs]; field_simp [hs0]
  have hu0 : u ≠ 0 := fun h0 ↦ by
    have : B u u = 0 := by simp [B, h0]
    rw [hBuu] at this; exact one_ne_zero this
  obtain ⟨w, hwW, hwnot, hspanW⟩ := exists_compl_in_finrank_two hfinW huW hu0
  have hli_W (x y : Cn 3) (hxW : x ∈ W) (hyW : y ∈ W) (hy0 : y ≠ 0)
      (hxnot : x ∉ Submodule.span ℂ ({y} : Set (Cn 3))) :
      LinearIndependent ℂ ![e₀, x, y] := linearIndependent_fin3 fun a b c habc ↦ by
    have ha : a = 0 := by
      have hmem : a • e₀ ∈ Submodule.span ℂ ({e₀} : Set (Cn 3)) ⊓ W := by
        refine ⟨Submodule.smul_mem _ a (Submodule.subset_span rfl), ?_⟩
        have heq : a • e₀ = -(b • x + c • y) := by
          rw [add_assoc] at habc; exact eq_neg_of_add_eq_zero_left habc
        rw [heq]
        exact Submodule.neg_mem W (Submodule.add_mem W
          (Submodule.smul_mem W _ hxW) (Submodule.smul_mem W _ hyW))
      rw [hcompl.disjoint.eq_bot, Submodule.mem_bot] at hmem
      exact (smul_eq_zero.mp hmem).resolve_right he₀0
    rw [ha, zero_smul, zero_add] at habc
    have hb : b = 0 := by
      by_contra hb0
      apply hxnot
      refine Submodule.mem_span_singleton.mpr ⟨-(b⁻¹ * c), ?_⟩
      have h1 : b • x = -(c • y) := eq_neg_of_add_eq_zero_left habc
      calc (-(b⁻¹ * c)) • y = b⁻¹ • (-(c • y)) := by rw [smul_neg, smul_smul, neg_smul]
        _ = b⁻¹ • (b • x) := by rw [← h1]
        _ = x := by rw [smul_smul, inv_mul_cancel₀ hb0, one_smul]
    rw [hb, zero_smul, zero_add] at habc
    exact ⟨ha, hb, (smul_eq_zero.mp habc).resolve_right hy0⟩
  let v : Cn 3 := w - B w u • u
  have hvW : v ∈ W := Submodule.sub_mem W hwW (Submodule.smul_mem W _ huW)
  have hvnot : v ∉ Submodule.span ℂ ({u} : Set (Cn 3)) := by
    intro hmem
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    apply hwnot
    refine Submodule.mem_span_singleton.mpr ⟨c + B w u, ?_⟩
    rw [add_smul]; exact (eq_add_of_sub_eq hc.symm).symm
  have hBvu : B v u = 0 := by
    change ℓ (μ (w - B w u • u) u) = 0
    rw [AlgSpace.map_sub_left, AlgSpace.map_smul_left, map_sub, map_smul, smul_eq_mul,
      show ℓ (μ u u) = 1 from hBuu, mul_one, sub_self]
  by_cases hBuv : B u v = 0
  · by_cases hBvv : B v v = 0
    · left
      have hli := hli_W v u hvW huW hu0 hvnot
      refine areIsomorphic_of_central0_table ![e₀, v, u] hli hcent
        (fun x ↦ ⟨by simp [stdBasis_ofLp], by simp [stdBasis_ofLp]⟩) fun ψ hψ ↦ ?_
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [stdBasis_ofLp, hB v v, hBvv]
      · simp [stdBasis_ofLp, hB v u, hBvu]
      · simp [stdBasis_ofLp, hB u v, hBuv]
      · have : algS1 (stdBasis 3 2) (stdBasis 3 2) = stdBasis 3 0 := by simp [stdBasis_ofLp]
        rw [this, hψ 0]; change e₀ = μ u u; rw [hB u u, hBuu, one_smul]
    · right; left
      obtain ⟨t, ht⟩ := exists_sq_eq_complex (B v v)
      have ht0 : t ≠ 0 := fun h0 ↦ hBvv (by rw [← ht, h0, mul_zero])
      let v' : Cn 3 := t⁻¹ • v
      have hv'W : v' ∈ W := Submodule.smul_mem W _ hvW
      have hv'not : v' ∉ Submodule.span ℂ ({u} : Set (Cn 3)) := by
        intro hmem
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
        apply hvnot
        refine Submodule.mem_span_singleton.mpr ⟨t * c, ?_⟩
        have := congrArg (t • ·) hc
        simpa [v', smul_smul, mul_inv_cancel₀ ht0] using this
      have hli := hli_W v' u hv'W huW hu0 hv'not
      refine areIsomorphic_of_central0_table ![e₀, v', u] hli hcent
        (fun x ↦ ⟨by simp [stdBasis_ofLp], by simp [stdBasis_ofLp]⟩) fun ψ hψ ↦ ?_
      refine ⟨?_, ?_, ?_, ?_⟩
      · have : algS2 (stdBasis 3 1) (stdBasis 3 1) = stdBasis 3 0 := by simp [stdBasis_ofLp]
        rw [this, hψ 0]; change e₀ = μ v' v'
        rw [hB v' v', hB_smul_l, hB_smul_r, ← ht]
        have : t⁻¹ * (t⁻¹ * (t * t)) = 1 := by field_simp [ht0]
        rw [this, one_smul]
      · have : algS2 (stdBasis 3 1) (stdBasis 3 2) = 0 := by simp [stdBasis_ofLp]
        rw [this, map_zero]; change 0 = μ v' u
        rw [hB v' u, show B v' u = 0 by simp [v', hB_smul_l, hBvu], zero_smul]
      · have : algS2 (stdBasis 3 2) (stdBasis 3 1) = 0 := by simp [stdBasis_ofLp]
        rw [this, map_zero]; change 0 = μ u v'
        rw [hB u v', show B u v' = 0 by simp [v', hB_smul_r, hBuv], zero_smul]
      · have : algS2 (stdBasis 3 2) (stdBasis 3 2) = stdBasis 3 0 := by simp [stdBasis_ofLp]
        rw [this, hψ 0]; change e₀ = μ u u; rw [hB u u, hBuu, one_smul]
  · right; right
    let v₁ : Cn 3 := (B u v)⁻¹ • v
    let β : ℂ := B v₁ v₁
    have hv₁W : v₁ ∈ W := Submodule.smul_mem W _ hvW
    have hv₁not : v₁ ∉ Submodule.span ℂ ({u} : Set (Cn 3)) := by
      intro hmem
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
      apply hvnot
      refine Submodule.mem_span_singleton.mpr ⟨B u v * c, ?_⟩
      have := congrArg (B u v • ·) hc
      simpa [v₁, smul_smul, mul_inv_cancel₀ hBuv] using this
    have hli := hli_W v₁ u hv₁W huW hu0 hv₁not
    refine ⟨β, areIsomorphic_of_central0_table ![e₀, v₁, u] hli hcent
      (fun x ↦ ⟨by simp [stdBasis_ofLp], by simp [stdBasis_ofLp]⟩) fun ψ hψ ↦ ?_⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · have : algS3 β (stdBasis 3 1) (stdBasis 3 1) = β • stdBasis 3 0 := by simp [stdBasis_ofLp]
      rw [this, map_smul, hψ 0]; change β • e₀ = μ v₁ v₁; rw [hB v₁ v₁]
    · have : algS3 β (stdBasis 3 1) (stdBasis 3 2) = 0 := by simp [stdBasis_ofLp]
      rw [this, map_zero]; change 0 = μ v₁ u
      rw [hB v₁ u, show B v₁ u = 0 by simp [v₁, hB_smul_l, hBvu], zero_smul]
    · have : algS3 β (stdBasis 3 2) (stdBasis 3 1) = stdBasis 3 0 := by simp [stdBasis_ofLp]
      rw [this, hψ 0]; change e₀ = μ u v₁
      rw [hB u v₁, hB_smul_r, inv_mul_cancel₀ hBuv, one_smul]
    · have : algS3 β (stdBasis 3 2) (stdBasis 3 2) = stdBasis 3 0 := by simp [stdBasis_ofLp]
      rw [this, hψ 0]; change e₀ = μ u u; rw [hB u u, hBuu, one_smul]

/-- Subcase B of 3D non-Lie symmetric Leibniz classification: `μ(W, W) ⊄ span {e₀}` gives
`algS6`. -/
private theorem nonLie_subcase_B {μ : AlgSpace 3}
    (hsym : IsSymLeibnizAlg μ) (hnlie : ¬ IsLieAlg μ)
    {e₀ : Cn 3} (he₀0 : e₀ ≠ 0) (hI : squareSpan μ = Submodule.span ℂ ({e₀} : Set (Cn 3)))
    {W : Submodule ℂ (Cn 3)} (hcompl : IsCompl (Submodule.span ℂ ({e₀} : Set (Cn 3))) W)
    (hfinW : Module.finrank ℂ W = 2)
    {w₁ w₂ : Cn 3} (hw₁W : w₁ ∈ W) (hw₂W : w₂ ∈ W)
    (hnot : μ w₁ w₂ ∉ Submodule.span ℂ ({e₀} : Set (Cn 3))) :
    AreIsomorphic μ algS6 := by
  have hcent (y : Cn 3) : μ e₀ y = 0 ∧ μ y e₀ = 0 :=
    squareSpan_central hsym (hI ▸ Submodule.subset_span rfl) y
  have htop : μ w₁ w₂ ∈ Submodule.span ℂ ({e₀} : Set (Cn 3)) ⊔ W := by
    rw [hcompl.sup_eq_top]; trivial
  obtain ⟨z₀, hz₀I, u, huW, hmuw⟩ := Submodule.mem_sup.mp htop
  have hu0 : u ≠ 0 := fun h0 ↦ hnot (by rw [← hmuw, h0, add_zero]; exact hz₀I)
  obtain ⟨v, hvW, hvnot, hspanW⟩ := exists_compl_in_finrank_two hfinW huW hu0
  obtain ⟨a₁, b₁, hw₁_eq⟩ := hspanW w₁ hw₁W
  obtain ⟨a₂, b₂, hw₂_eq⟩ := hspanW w₂ hw₂W
  let δ : ℂ := a₁ * b₂ - b₁ * a₂
  have hmemI (x : Cn 3) : μ x x ∈ Submodule.span ℂ ({e₀} : Set (Cn 3)) :=
    hI ▸ mem_squareSpan_self μ x
  have hswapI (x y : Cn 3) : μ x y + μ y x ∈ Submodule.span ℂ ({e₀} : Set (Cn 3)) :=
    hI ▸ add_swap_mem_squareSpan μ x y
  have hdiff : μ w₁ w₂ - δ • μ u v ∈ Submodule.span ℂ ({e₀} : Set (Cn 3)) := by
    have heq : μ w₁ w₂ - δ • μ u v =
        (a₁ * a₂) • μ u u + (b₁ * a₂) • (μ v u + μ u v) + (b₁ * b₂) • μ v v := by
      rw [hw₁_eq, hw₂_eq]
      simp only [δ, AlgSpace.map_add_left, AlgSpace.map_add_right, AlgSpace.map_smul_left,
        AlgSpace.map_smul_right, smul_add, smul_smul, sub_smul]
      module
    rw [heq]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (hmemI u))
      (Submodule.smul_mem _ _ (hswapI v u))) (Submodule.smul_mem _ _ (hmemI v))
  have hδ0 : δ ≠ 0 := by
    intro h0
    rw [h0, zero_smul, sub_zero] at hdiff
    exact hnot hdiff
  have huv_sub : δ • μ u v - u ∈ Submodule.span ℂ ({e₀} : Set (Cn 3)) := by
    have heq : δ • μ u v - u = z₀ - (μ w₁ w₂ - δ • μ u v) := by
      rw [← hmuw]; abel
    rw [heq]; exact Submodule.sub_mem _ hz₀I hdiff
  let v' : Cn 3 := δ • v
  have hv'W : v' ∈ W := Submodule.smul_mem W _ hvW
  have hv'not : v' ∉ Submodule.span ℂ ({u} : Set (Cn 3)) := by
    intro hmem
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    apply hvnot
    refine Submodule.mem_span_singleton.mpr ⟨δ⁻¹ * c, ?_⟩
    have := congrArg (δ⁻¹ • ·) hc
    simpa [v', smul_smul, inv_mul_cancel₀ hδ0] using this
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp huv_sub
  have huv' : μ u v' = u + b • e₀ := by
    have : δ • μ u v = u + b • e₀ := eq_add_of_sub_eq' hb.symm
    simpa [v', AlgSpace.map_smul_right] using this
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp (hswapI u v')
  let c : ℂ := s - b
  have hv'u : μ v' u = -u + c • e₀ := by
    have h1 : μ u v' + μ v' u = s • e₀ := hs.symm
    rw [huv'] at h1
    have h2 : μ v' u = s • e₀ - (u + b • e₀) := eq_sub_of_add_eq' h1
    rw [h2]; simp only [c, sub_smul]; abel
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hmemI u)
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp (hmemI v')
  have huu : μ u u = a • e₀ := ha.symm
  have hv'v' : μ v' v' = d • e₀ := hd.symm
  have ha0 : a = 0 := by
    have hl := hsym.isLeibnizAlg.left_leibniz v' u u
    rw [huu, hv'u, AlgSpace.map_smul_right, (hcent v').2, smul_zero,
      AlgSpace.map_add_left, AlgSpace.map_add_right, AlgSpace.map_neg_left,
      AlgSpace.map_neg_right, AlgSpace.map_smul_left, AlgSpace.map_smul_right,
      (hcent u).1, (hcent u).2, smul_zero, add_zero, huu] at hl
    have h2a : ((-2 : ℂ) * a) • e₀ = 0 := by
      calc ((-2 : ℂ) * a) • e₀ = -(a • e₀) + -(a • e₀) := by module
        _ = 0 := hl.symm
    exact (mul_eq_zero.mp ((smul_eq_zero.mp h2a).resolve_right he₀0)).resolve_left (by norm_num)
  have hcb : c = -b := by
    have hl := hsym.isLeibnizAlg.left_leibniz v' u v'
    rw [huv', hv'u, hv'v'] at hl
    simp only [AlgSpace.map_add_right, AlgSpace.map_add_left, AlgSpace.map_smul_right,
      AlgSpace.map_smul_left, AlgSpace.map_neg_left, (hcent _).1, (hcent _).2,
      smul_zero, add_zero, huv', hv'u] at hl
    have hbc0 : (c + b) • e₀ = 0 := by
      rw [add_smul]
      calc c • e₀ + b • e₀ = (-u + c • e₀) - (-(u + b • e₀)) := by abel
        _ = 0 := sub_eq_zero.mpr hl
    have := (smul_eq_zero.mp hbc0).resolve_right he₀0
    linear_combination this
  let e₁ : Cn 3 := u + b • e₀
  have he₁e₁ : μ e₁ e₁ = 0 := by
    simp [e₁, huu, ha0, (hcent _).1, (hcent _).2]
  have he₁v' : μ e₁ v' = e₁ := by
    simp [e₁, huv', (hcent _).1]
  have hv'e₁ : μ v' e₁ = -e₁ := by
    simp only [e₁, AlgSpace.map_add_right, AlgSpace.map_smul_right, hv'u, hcb, (hcent _).2,
      smul_zero, add_zero, neg_add, neg_smul]
  have hd0 : d ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hv'v'
    apply hnlie
    refine (isLieAlg_def μ).mpr ⟨fun x ↦ ?_, hsym.isLeibnizAlg⟩
    have htx : x ∈ Submodule.span ℂ ({e₀} : Set (Cn 3)) ⊔ W := by
      rw [hcompl.sup_eq_top]; trivial
    obtain ⟨z, hz, wx, hwxW, rfl⟩ := Submodule.mem_sup.mp htx
    obtain ⟨p₀, rfl⟩ := Submodule.mem_span_singleton.mp hz
    obtain ⟨p₁, p₂, rfl⟩ := hspanW wx hwxW
    have hx_eq : p₀ • e₀ + (p₁ • u + p₂ • v) =
        (p₀ - p₁ * b) • e₀ + p₁ • e₁ + (p₂ * δ⁻¹) • v' := by
      simp only [e₁, v', smul_add, smul_smul, sub_smul]
      rw [mul_assoc, inv_mul_cancel₀ hδ0, mul_one]; abel
    rw [hx_eq]
    simp only [AlgSpace.map_add_left, AlgSpace.map_add_right, AlgSpace.map_smul_left,
      AlgSpace.map_smul_right, (hcent _).1, (hcent _).2, he₁e₁, he₁v', hv'e₁, hv'v',
      smul_zero, add_zero, zero_add, smul_neg, smul_smul]
    module
  let v₀ : Cn 3 := d • e₀
  have hv₀cent (y : Cn 3) : μ v₀ y = 0 ∧ μ y v₀ = 0 :=
    ⟨by rw [AlgSpace.map_smul_left, (hcent y).1, smul_zero],
     by rw [AlgSpace.map_smul_right, (hcent y).2, smul_zero]⟩
  have hli : LinearIndependent ℂ ![v₀, e₁, v'] := linearIndependent_fin3 fun p q r hpqr ↦ by
    have hmem : (p * d + q * b) • e₀ ∈ Submodule.span ℂ ({e₀} : Set (Cn 3)) ⊓ W := by
      refine ⟨Submodule.smul_mem _ _ (Submodule.subset_span rfl), ?_⟩
      have heq : (p * d + q * b) • e₀ = -(q • u + r • v') := by
        simp only [v₀, e₁, smul_add, smul_smul] at hpqr
        rw [add_smul]
        exact eq_neg_of_add_eq_zero_left (by
          calc (p * d) • e₀ + (q * b) • e₀ + (q • u + r • v') =
              (p * d) • e₀ + (q • u + (q * b) • e₀) + r • v' := by abel
            _ = 0 := hpqr)
      rw [heq]
      exact Submodule.neg_mem W (Submodule.add_mem W
        (Submodule.smul_mem W _ huW) (Submodule.smul_mem W _ hv'W))
    rw [hcompl.disjoint.eq_bot, Submodule.mem_bot] at hmem
    have hpqb : p * d + q * b = 0 := (smul_eq_zero.mp hmem).resolve_right he₀0
    have hqr : q • u + r • v' = 0 := by
      simp only [v₀, e₁, smul_add, smul_smul] at hpqr
      have : (p * d + q * b) • e₀ + (q • u + r • v') = 0 := by
        rw [add_smul]; calc _ = (p * d) • e₀ + (q • u + (q * b) • e₀) + r • v' := by abel
          _ = 0 := hpqr
      rwa [hpqb, zero_smul, zero_add] at this
    have hr0 : r = 0 := by
      by_contra hrn
      apply hv'not
      refine Submodule.mem_span_singleton.mpr ⟨-(r⁻¹ * q), ?_⟩
      have h1 : r • v' = -(q • u) := eq_neg_of_add_eq_zero_right hqr
      calc (-(r⁻¹ * q)) • u = r⁻¹ • (-(q • u)) := by rw [smul_neg, smul_smul, neg_smul]
        _ = r⁻¹ • (r • v') := by rw [← h1]
        _ = v' := by rw [smul_smul, inv_mul_cancel₀ hrn, one_smul]
    rw [hr0, zero_smul, add_zero] at hqr
    have hq0 : q = 0 := (smul_eq_zero.mp hqr).resolve_right hu0
    rw [hq0, zero_mul, add_zero] at hpqb
    exact ⟨(mul_eq_zero.mp hpqb).resolve_right hd0, hq0, hr0⟩
  refine areIsomorphic_of_central0_table ![v₀, e₁, v'] hli hv₀cent
    (fun x ↦ ⟨by simp [stdBasis_ofLp], by simp [stdBasis_ofLp]⟩) fun ψ hψ ↦ ?_
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [stdBasis_ofLp, he₁e₁]
  · have : algS6 (stdBasis 3 1) (stdBasis 3 2) = stdBasis 3 1 := by simp [stdBasis_ofLp]
    rw [this, hψ 1]; exact he₁v'.symm
  · have : algS6 (stdBasis 3 2) (stdBasis 3 1) = -stdBasis 3 1 := by simp [stdBasis_ofLp]
    rw [this, map_neg, hψ 1]; exact hv'e₁.symm
  · have : algS6 (stdBasis 3 2) (stdBasis 3 2) = stdBasis 3 0 := by simp [stdBasis_ofLp]
    rw [this, hψ 0]; exact hv'v'.symm

/-- Classification of three-dimensional complex non-Lie symmetric Leibniz algebras: every 3D
non-Lie symmetric Leibniz algebra is isomorphic to one of $\mathrm{S}_1$, $\mathrm{S}_2$,
$\mathrm{S}_3(\beta)$, or $\mathrm{S}_6$. -/
theorem classification_threeDim_nonLie_symLeibniz {μ : AlgSpace 3}
    (hsym : IsSymLeibnizAlg μ) (hnlie : ¬ IsLieAlg μ) :
    AreIsomorphic μ algS1 ∨ AreIsomorphic μ algS2 ∨
      (∃ β : ℂ, AreIsomorphic μ (algS3 β)) ∨ AreIsomorphic μ algS6 := by
  have h1 : Module.finrank ℂ (squareSpan μ) = 1 := finrank_squareSpan_eq_one hsym hnlie
  obtain ⟨e₀, he₀0, hI⟩ := exists_span_singleton_of_finrank_eq_one h1
  have hcent (y : Cn 3) : μ e₀ y = 0 ∧ μ y e₀ = 0 :=
    squareSpan_central hsym (hI ▸ Submodule.subset_span rfl) y
  obtain ⟨W, hcompl⟩ := Submodule.exists_isCompl (Submodule.span ℂ ({e₀} : Set (Cn 3)))
  have hfinW : Module.finrank ℂ W = 2 := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hcompl
    rw [finrank_span_singleton he₀0, finrank_euclideanSpace_fin] at hsum; omega
  have hWne : W ≠ ⊥ := fun hb ↦ by rw [hb, finrank_bot] at hfinW; omega
  obtain ⟨w₁, hw₁W, hw₁0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWne
  obtain ⟨w₂, hw₂W, hw₂not, hspanW⟩ := exists_compl_in_finrank_two hfinW hw₁W hw₁0
  by_cases hA : μ w₁ w₂ ∈ Submodule.span ℂ ({e₀} : Set (Cn 3))
  · have hmul_in : ∀ x y : Cn 3, μ x y ∈ Submodule.span ℂ ({e₀} : Set (Cn 3)) := by
      intro x y
      have htx : x ∈ Submodule.span ℂ ({e₀} : Set (Cn 3)) ⊔ W := by
        rw [hcompl.sup_eq_top]; trivial
      have hty : y ∈ Submodule.span ℂ ({e₀} : Set (Cn 3)) ⊔ W := by
        rw [hcompl.sup_eq_top]; trivial
      obtain ⟨zx, hzx, wx, hwxW, rfl⟩ := Submodule.mem_sup.mp htx
      obtain ⟨zy, hzy, wy, hwyW, rfl⟩ := Submodule.mem_sup.mp hty
      obtain ⟨ax, rfl⟩ := Submodule.mem_span_singleton.mp hzx
      obtain ⟨ay, rfl⟩ := Submodule.mem_span_singleton.mp hzy
      obtain ⟨p₁, q₁, rfl⟩ := hspanW wx hwxW
      obtain ⟨p₂, q₂, rfl⟩ := hspanW wy hwyW
      simp only [AlgSpace.map_add_left, AlgSpace.map_add_right, AlgSpace.map_smul_left,
        AlgSpace.map_smul_right, (hcent _).1, (hcent _).2, smul_zero, zero_add]
      have h11 : μ w₁ w₁ ∈ Submodule.span ℂ ({e₀} : Set (Cn 3)) := hI ▸ mem_squareSpan_self μ w₁
      have h22 : μ w₂ w₂ ∈ Submodule.span ℂ ({e₀} : Set (Cn 3)) := hI ▸ mem_squareSpan_self μ w₂
      have h21 : μ w₂ w₁ ∈ Submodule.span ℂ ({e₀} : Set (Cn 3)) := by
        have hs : μ w₁ w₂ + μ w₂ w₁ ∈ Submodule.span ℂ ({e₀} : Set (Cn 3)) :=
          hI ▸ add_swap_mem_squareSpan μ w₁ w₂
        simpa using Submodule.sub_mem _ hs hA
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.smul_mem _ _ h11)
          (Submodule.smul_mem _ _ h21)))
        (Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hA)
          (Submodule.smul_mem _ _ h22)))
    have hex_sq : ∃ u ∈ W, μ u u ≠ 0 := by
      have hex : ∃ x : Cn 3, μ x x ≠ 0 := by
        by_contra h0; push Not at h0
        exact hnlie ((isLieAlg_def μ).mpr ⟨h0, hsym.isLeibnizAlg⟩)
      obtain ⟨x, hxx⟩ := hex
      have htx : x ∈ Submodule.span ℂ ({e₀} : Set (Cn 3)) ⊔ W := by
        rw [hcompl.sup_eq_top]; trivial
      obtain ⟨zx, hzx, wx, hwxW, rfl⟩ := Submodule.mem_sup.mp htx
      obtain ⟨ax, rfl⟩ := Submodule.mem_span_singleton.mp hzx
      refine ⟨wx, hwxW, ?_⟩
      simpa [(hcent _).1, (hcent _).2] using hxx
    rcases nonLie_subcase_A he₀0 hcent hcompl hfinW hmul_in hex_sq with hS1 | hS2 | hS3
    · exact Or.inl hS1
    · exact Or.inr (Or.inl hS2)
    · exact Or.inr (Or.inr (Or.inl hS3))
  · exact Or.inr (Or.inr (Or.inr
      (nonLie_subcase_B hsym hnlie he₀0 hI hcompl hfinW hw₁W hw₂W hA)))

end ThreeDimNonLie

/-! ### Part 3: Combined Classification of 3D Complex Symmetric Leibniz Algebras -/

section MainTheorem

/-- Complete classification of nonzero three-dimensional complex symmetric Leibniz algebras: every
nonzero 3D complex symmetric Leibniz algebra is isomorphic to one of the five Lie families
$\mathrm{L}_1, \mathrm{L}_2, \mathrm{L}_3(\alpha)$ ($\alpha \neq 0$), $\mathrm{L}_4, \mathrm{L}_5$
or the four non-Lie symmetric Leibniz families
$\mathrm{S}_1, \mathrm{S}_2, \mathrm{S}_3(\beta), \mathrm{S}_6$. -/
theorem classification_threeDim_symLeibniz {μ : AlgSpace 3} (hμ : μ ≠ 0)
    (hsym : IsSymLeibnizAlg μ) :
    AreIsomorphic μ algL1 ∨ AreIsomorphic μ algL2 ∨
      (∃ α : ℂ, α ≠ 0 ∧ AreIsomorphic μ (algL3 α)) ∨
      AreIsomorphic μ algL4 ∨ AreIsomorphic μ algL5 ∨
      AreIsomorphic μ algS1 ∨ AreIsomorphic μ algS2 ∨
      (∃ β : ℂ, AreIsomorphic μ (algS3 β)) ∨ AreIsomorphic μ algS6 := by
  by_cases hlie : IsLieAlg μ
  · rcases classification_threeDim_lie hμ hlie with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · rcases classification_threeDim_nonLie_symLeibniz hsym hlie with h | h | h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))

end MainTheorem

end

end Papers.arxiv_2301_13203
