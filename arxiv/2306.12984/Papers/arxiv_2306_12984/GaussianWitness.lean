module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Marrelec, A. Giron, "Inferring the
   finest pattern of mutual independence from data", arXiv:2306.12984 (v1),
   https://arxiv.org/abs/2306.12984v1, DOI: https://doi.org/10.1007/s00362-023-01455-8. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.BlockGaussian
public import Papers.arxiv_2306_12984.Defs
public import Papers.arxiv_2306_12984.Examples
public import Papers.arxiv_2306_12984.GaussianMDI
public import Papers.arxiv_2306_12984.MutualIndependence

/-!
# Joint Multivariate Gaussian Non-Vacuity Witness and Test-Power Limit Erratum

This module formalizes the joint multivariate Gaussian non-vacuity witness on `Fin 4` and the
Appendix D test-power limit erratum from G. Marrelec and A. Giron, *Inferring the finest pattern of
mutual independence from data*, `arXiv:2306.12984v1` (DOI `10.1007/s00362-023-01455-8`,
*Statistical Papers* 65, 1677–1702 (2024)), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Joint multivariate Gaussian non-vacuity witness (`witnessGaussCov4`,
   `finDichotomicIndepSet_witnessGaussCov4`, `finFinestMutualIndep_witnessGaussCov4`)**:
   a positive-definite $4 \times 4$ correlation matrix with correlation $1/2$ between coordinates
   `0` and `1` and zero elsewhere, realizing `finDichotomicIndepSet = {δ₁₂₃_₄, δ₁₂₄_₃, δ₁₂_₃₄}`,
   `finFinestMutualIndep = fig1TopFinest`, `mdiStat k witnessGaussCov4 {0, 1} = 0`, and
   `0 < mdiStat k witnessGaussCov4 {0}` for `1 < k`.
2. **Test-power limit erratum (`erratum2_power_tendsto_one`,
   `tendsto_power_mdiPValue_gaussianSampleCov_one`, `manuscript.tex:664`)**:
   the opening sentence of Appendix D states that test power $1 - \beta_k$ "tends to 0" rather
   than "tends to 1" as type-II error $\beta_k \to 0$.

## Main declarations

- `Papers.arxiv_2306_12984.witnessGaussCov4`,
  `Papers.arxiv_2306_12984.witnessGaussCov4_posDef`,
  `Papers.arxiv_2306_12984.finDichotomicIndepSet_witnessGaussCov4`,
  `Papers.arxiv_2306_12984.finFinestMutualIndep_witnessGaussCov4`,
  `Papers.arxiv_2306_12984.mdiStat_witnessGaussCov4_pair_eq_zero`,
  `Papers.arxiv_2306_12984.mdiStat_witnessGaussCov4_singleton_pos`: Gaussian witness.
- `Papers.arxiv_2306_12984.erratum2_power_tendsto_one`,
  `Papers.arxiv_2306_12984.tendsto_power_mdiPValue_gaussianSampleCov_one`: Erratum 2.

## Source correspondence

- `manuscript.tex` (`arXiv:2306.12984v1`):
  - Figure 1 (`\label{fig:Pi:ex}`, lines 124–241), line 329, and Section 3.3.1:
    `witnessGaussCov4`, `witnessGaussCov4_posDef`, `finDichotomicIndepSet_witnessGaussCov4`,
    `finFinestMutualIndep_witnessGaussCov4`, `mdiStat_witnessGaussCov4_pair_eq_zero`,
    `mdiStat_witnessGaussCov4_singleton_pos`.
  - Erratum 2 (`manuscript.tex:664`): `erratum2_power_tendsto_one`,
    `tendsto_power_mdiPValue_gaussianSampleCov_one`.

## Formalization Notes

- `manuscript.tex:664`: states in Appendix D that test power (one minus type-II error probability)
  tends to `0` as sample size $k \to \infty$, whereas it tends to `1`.
-/

public section

namespace Papers.arxiv_2306_12984

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Matrix MatrixOrder Finset

/-! ### 1. Joint Multivariate Gaussian Non-Vacuity Witness on `Fin 4` -/

section GaussianWitness

/-- Concrete $4 \times 4$ real correlation matrix with `1` on the diagonal, `1 / 2` at `(0, 1)` and
`(1, 0)`, and `0` elsewhere. -/
@[expose] noncomputable def witnessGaussCov4 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j : Fin 4 ↦
    if i = j then 1 else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 / 2 else 0

/-- Definitional unfolding of `witnessGaussCov4`. -/
theorem witnessGaussCov4_def :
    witnessGaussCov4 = Matrix.of fun i j : Fin 4 ↦
      if i = j then 1 else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 / 2 else 0 :=
  rfl

@[simp, grind =]
theorem witnessGaussCov4_apply (i j : Fin 4) :
    witnessGaussCov4 i j =
      if i = j then 1 else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 / 2 else 0 :=
  rfl

/-- `witnessGaussCov4` is symmetric (Hermitian). -/
theorem witnessGaussCov4_isHermitian : witnessGaussCov4.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [witnessGaussCov4_apply]

/-- `witnessGaussCov4` is strictly positive definite. -/
theorem witnessGaussCov4_posDef : witnessGaussCov4.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos witnessGaussCov4_isHermitian fun v hv ↦ ?_
  have hquad : star v ⬝ᵥ witnessGaussCov4 *ᵥ v =
      (v 0 + v 1 / 2) ^ 2 + (3 / 4 : ℝ) * v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, witnessGaussCov4_apply, Pi.star_apply, star_trivial,
      Fin.sum_univ_four]
    norm_num
    ring
  rw [hquad]
  have h0 : 0 ≤ (v 0 + v 1 / 2) ^ 2 := sq_nonneg _
  have h1 : 0 ≤ (3 / 4 : ℝ) * v 1 ^ 2 := by positivity
  have h2 : 0 ≤ v 2 ^ 2 := sq_nonneg _
  have h3 : 0 ≤ v 3 ^ 2 := sq_nonneg _
  by_contra hle
  push Not at hle
  have hsq1 : v 1 ^ 2 = 0 := by linarith
  have hsq2 : v 2 ^ 2 = 0 := by linarith
  have hsq3 : v 3 ^ 2 = 0 := by linarith
  have hsq0 : (v 0 + v 1 / 2) ^ 2 = 0 := by linarith
  have hv1 : v 1 = 0 := sq_eq_zero_iff.mp hsq1
  have hv2 : v 2 = 0 := sq_eq_zero_iff.mp hsq2
  have hv3 : v 3 = 0 := sq_eq_zero_iff.mp hsq3
  have hv0 : v 0 = 0 := by
    have hsum : v 0 + v 1 / 2 = 0 := sq_eq_zero_iff.mp hsq0
    linarith
  apply hv
  ext i
  fin_cases i <;> simp [hv0, hv1, hv2, hv3]

/-- The principal submatrix of `witnessGaussCov4` indexed by `↥(Finset.univ : Finset (Fin 4))` is
strictly positive definite. -/
theorem witnessGaussCov4_submatrix_univ_posDef :
    (witnessGaussCov4.submatrix (Subtype.val : ↥(Finset.univ : Finset (Fin 4)) → Fin 4)
      Subtype.val).PosDef :=
  witnessGaussCov4_posDef.submatrix Subtype.val_injective

private lemma iIndepFun_bool_sum_iff {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [Nonempty α] [Nonempty β]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → α} {g : Ω → β} :
    iIndepFun (fun b : Bool ↦ if b then (Sum.inl ∘ f : Ω → α ⊕ β) else (Sum.inr ∘ g)) P ↔
      IndepFun f g P := by
  constructor
  · intro hind
    have h12 := hind.indepFun (by decide : true ≠ false)
    have hfst : f = Sum.elim (β := β) id (fun _ ↦ Classical.arbitrary α) ∘
        (Sum.inl ∘ f : Ω → α ⊕ β) := rfl
    have hsnd : g = Sum.elim (α := α) (fun _ ↦ Classical.arbitrary β) id ∘
        (Sum.inr ∘ g : Ω → α ⊕ β) := rfl
    have hm1 : Measurable (Sum.elim (β := β) id (fun _ ↦ Classical.arbitrary α) : α ⊕ β → α) :=
      measurable_id.sumElim measurable_const
    have hm2 : Measurable (Sum.elim (α := α) (fun _ ↦ Classical.arbitrary β) id : α ⊕ β → β) :=
      measurable_const.sumElim measurable_id
    rw [hfst, hsnd]
    exact h12.comp hm1 hm2
  · intro hfg
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    by_cases ht : true ∈ S <;> by_cases hfS : false ∈ S
    · have hS : S = {true, false} := by
        ext b; cases b <;> simp [ht, hfS]
      rw [hS, Finset.set_biInter_insert, Finset.set_biInter_singleton, Finset.prod_pair (by decide)]
      have hmt : MeasurableSet (Sum.inl ⁻¹' sets true : Set α) :=
        measurable_inl (hsets true ht)
      have hmf : MeasurableSet (Sum.inr ⁻¹' sets false : Set β) :=
        measurable_inr (hsets false hfS)
      exact hfg.measure_inter_preimage_eq_mul _ _ hmt hmf
    · have hS : S = {true} := by
        ext b; cases b <;> simp [ht, hfS]
      rw [hS, Finset.set_biInter_singleton, Finset.prod_singleton]
    · have hS : S = {false} := by
        ext b; cases b <;> simp [ht, hfS]
      rw [hS, Finset.set_biInter_singleton, Finset.prod_singleton]
    · have hS : S = ∅ := by
        ext b; cases b <;> simp [ht, hfS]
      rw [hS]
      simp

private lemma isFinMutualIndep_twoBlockOfSubset_witness_iff (s : Finset (Fin 4))
    (ha : s ≠ ∅) (hac : s ≠ Finset.univ) :
    let X : Fin 4 → EuclideanSpace ℝ ↥(Finset.univ : Finset (Fin 4)) → ℝ :=
      fun i x ↦ x ⟨i, Finset.mem_univ i⟩
    let P : Measure (EuclideanSpace ℝ ↥(Finset.univ : Finset (Fin 4))) :=
      ProbabilityTheory.multivariateGaussian 0 (witnessGaussCov4.submatrix Subtype.val Subtype.val)
    IsFinMutualIndep X P (twoBlockOfSubset s ha hac) ↔
      ∀ i ∈ s, ∀ j ∉ s, witnessGaussCov4 i j = 0 := by
  dsimp only
  let X : Fin 4 → EuclideanSpace ℝ ↥(Finset.univ : Finset (Fin 4)) → ℝ :=
    fun i x ↦ x ⟨i, Finset.mem_univ i⟩
  let P : Measure (EuclideanSpace ℝ ↥(Finset.univ : Finset (Fin 4))) :=
    ProbabilityTheory.multivariateGaussian 0 (witnessGaussCov4.submatrix Subtype.val Subtype.val)
  let δ := twoBlockOfSubset s ha hac
  have hne_s : s ≠ Finset.univ \ s := by
    intro heq
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr ha
    exact (Finset.mem_sdiff.mp (heq ▸ hx)).2 hx
  have hparts_δ : δ.parts = {s, Finset.univ \ s} := parts_twoBlockOfSubset s ha hac
  have hs_mem : s ∈ δ.parts := hparts_δ ▸ Finset.mem_insert_self _ _
  have hsc_mem : Finset.univ \ s ∈ δ.parts :=
    hparts_δ ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  let e : Bool ≃ δ.parts :=
    { toFun := fun b ↦ if b then ⟨s, hs_mem⟩ else ⟨Finset.univ \ s, hsc_mem⟩
      invFun := fun B ↦ decide (B.1 = s)
      left_inv := fun b ↦ by
        cases b
        · simp [hne_s.symm]
        · simp
      right_inv := fun B ↦ by
        have hB : B.1 ∈ ({s, Finset.univ \ s} : Finset (Finset (Fin 4))) := hparts_δ ▸ B.2
        rw [Finset.mem_insert, Finset.mem_singleton] at hB
        rcases hB with hB1 | hB2
        · ext
          simp [hB1]
        · ext
          simp [hB2, hne_s.symm] }
  rw [isFinMutualIndep_iff, ← iIndepFun_precomp_of_bijective e.bijective]
  let g : (b : Bool) → ((i : (e b).1) → ℝ) → (∀ i : s, ℝ) ⊕ (∀ i : ↥(Finset.univ \ s), ℝ) :=
    fun b ↦ match b with
      | true => Sum.inl
      | false => Sum.inr
  have hg_meas : ∀ b : Bool, Measurable (g b) := fun b ↦ by
    cases b
    · exact measurable_inr
    · exact measurable_inl
  have hiff_sum :
      iIndepFun (fun b : Bool ↦ finSubvariable X (e b).1) P ↔
        iIndepFun (fun b : Bool ↦ g b ∘ finSubvariable X (e b).1) P := by
    refine ⟨fun h ↦ h.comp g hg_meas, fun h ↦ ?_⟩
    let p : (b : Bool) → ((∀ i : s, ℝ) ⊕ (∀ i : ↥(Finset.univ \ s), ℝ)) → ((i : (e b).1) → ℝ) :=
      fun b ↦ match b with
        | true => Sum.elim id (fun _ ↦ 0)
        | false => Sum.elim (fun _ ↦ 0) id
    have hp_meas : ∀ b : Bool, Measurable (p b) := fun b ↦ by
      cases b
      · exact measurable_const.sumElim measurable_id
      · exact measurable_id.sumElim measurable_const
    have hcomp_id : (fun b : Bool ↦ p b ∘ (g b ∘ finSubvariable X (e b).1)) =
        fun b : Bool ↦ finSubvariable X (e b).1 := by
      ext b ω _i
      cases b <;> rfl
    rw [← hcomp_id]
    exact h.comp p hp_meas
  have hcomp_eq : (fun b : Bool ↦ g b ∘ finSubvariable X (e b).1) =
      fun b : Bool ↦ if b then (Sum.inl ∘ finSubvariable X s)
        else (Sum.inr ∘ finSubvariable X (Finset.univ \ s)) := by
    ext b ω : 2
    cases b <;> rfl
  rw [hiff_sum, hcomp_eq, iIndepFun_bool_sum_iff]
  let φ₁ : (∀ i : s, ℝ) ≃ᵐ EuclideanSpace ℝ s :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : s ↦ ℝ)).symm.toHomeomorph.toMeasurableEquiv
  let eCompl : ↥(Finset.univ \ s) ≃ ↥sᶜ :=
    { toFun := fun i ↦ ⟨i.1, Finset.mem_compl.mpr (Finset.mem_sdiff.mp i.2).2⟩
      invFun := fun i ↦ ⟨i.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.mem_compl.mp i.2⟩⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  let φ₂₀ : (∀ i : ↥(Finset.univ \ s), ℝ) ≃ᵐ (∀ i : ↥sᶜ, ℝ) :=
    { toEquiv := Equiv.piCongrLeft' (fun _ ↦ ℝ) eCompl
      measurable_toFun := Measurable.of_eval fun i ↦ measurable_pi_apply (eCompl.symm i)
      measurable_invFun := Measurable.of_eval fun i ↦ measurable_pi_apply (eCompl i) }
  let φ₂ : (∀ i : ↥(Finset.univ \ s), ℝ) ≃ᵐ EuclideanSpace ℝ ↥sᶜ :=
    φ₂₀.trans
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ↥sᶜ ↦ ℝ)).symm.toHomeomorph.toMeasurableEquiv
  have hφ₁_comp : φ₁ ∘ finSubvariable X s =
      fun x : EuclideanSpace ℝ ↥(Finset.univ : Finset (Fin 4)) ↦
        EuclideanSpace.restrict₂ (Finset.subset_univ s) x := by
    ext x i
    simp [φ₁, PiLp.coe_symm_continuousLinearEquiv, EuclideanSpace.restrict₂_apply, X]
  have hφ₂_comp : φ₂ ∘ finSubvariable X (Finset.univ \ s) =
      fun x : EuclideanSpace ℝ ↥(Finset.univ : Finset (Fin 4)) ↦
        EuclideanSpace.restrict₂ (Finset.subset_univ sᶜ) x := by
    ext x i
    simp [φ₂, φ₂₀, eCompl, EuclideanSpace.restrict₂_apply, X, Equiv.piCongrLeft']
  have hind_iff : IndepFun (finSubvariable X s) (finSubvariable X (Finset.univ \ s)) P ↔
      IndepFun (fun x : EuclideanSpace ℝ ↥(Finset.univ : Finset (Fin 4)) ↦
          EuclideanSpace.restrict₂ (Finset.subset_univ s) x)
        (fun x : EuclideanSpace ℝ ↥(Finset.univ : Finset (Fin 4)) ↦
          EuclideanSpace.restrict₂ (Finset.subset_univ sᶜ) x) P := by
    constructor
    · intro h
      rw [← hφ₁_comp, ← hφ₂_comp]
      exact h.comp φ₁.measurable φ₂.measurable
    · intro h
      have h1 : finSubvariable X s = φ₁.symm ∘ (φ₁ ∘ finSubvariable X s) := by
        ext ω i; simp
      have h2 : finSubvariable X (Finset.univ \ s) =
          φ₂.symm ∘ (φ₂ ∘ finSubvariable X (Finset.univ \ s)) := by
        ext ω i; simp
      rw [h1, h2, hφ₁_comp, hφ₂_comp]
      exact h.comp φ₁.symm.measurable φ₂.symm.measurable
  rw [hind_iff, InformationTheory.mutualInfoRV_block_multivariateGaussian_eq_zero_iff_indepFun
    0 witnessGaussCov4_submatrix_univ_posDef s]
  exact ⟨fun h i hi j hj ↦ h ⟨i, Finset.mem_univ i⟩ hi ⟨j, Finset.mem_univ j⟩ hj,
    fun h i hi j hj ↦ h i.1 hi j.1 hj⟩

/-- **Gaussian non-vacuity witness for dichotomic independence**: under
`ProbabilityTheory.multivariateGaussian 0 (witnessGaussCov4.submatrix Subtype.val Subtype.val)`,
`finDichotomicIndepSet` equals `{δ₁₂₃_₄, δ₁₂₄_₃, δ₁₂_₃₄}` and has cardinality `3`. -/
theorem finDichotomicIndepSet_witnessGaussCov4 :
    let X : Fin 4 → EuclideanSpace ℝ ↥(Finset.univ : Finset (Fin 4)) → ℝ :=
      fun i x ↦ x ⟨i, Finset.mem_univ i⟩
    let P : Measure (EuclideanSpace ℝ ↥(Finset.univ : Finset (Fin 4))) :=
      ProbabilityTheory.multivariateGaussian 0 (witnessGaussCov4.submatrix Subtype.val Subtype.val)
    finDichotomicIndepSet X P = {δ₁₂₃_₄, δ₁₂₄_₃, δ₁₂_₃₄} ∧
      #(finDichotomicIndepSet X P) = 3 := by
  dsimp only
  let X : Fin 4 → EuclideanSpace ℝ ↥(Finset.univ : Finset (Fin 4)) → ℝ :=
    fun i x ↦ x ⟨i, Finset.mem_univ i⟩
  let P : Measure (EuclideanSpace ℝ ↥(Finset.univ : Finset (Fin 4))) :=
    ProbabilityTheory.multivariateGaussian 0 (witnessGaussCov4.submatrix Subtype.val Subtype.val)
  have hmem_iff : ∀ δ : Finpartition (Finset.univ : Finset (Fin 4)),
      δ ∈ finDichotomicIndepSet X P ↔ δ ∈ ({δ₁₂₃_₄, δ₁₂₄_₃, δ₁₂_₃₄} :
        Finset (Finpartition (Finset.univ : Finset (Fin 4)))) := by
    intro δ
    rw [mem_finDichotomicIndepSet_iff]
    constructor
    · rintro ⟨h2b, hind⟩
      have hcard2 : #δ.parts = 2 :=
        (Finpartition.isCoatom_iff_card_parts_eq_two.mp
          (Finpartition.isCoatom_iff_mem_twoBlockPartitions.mpr h2b))
      obtain ⟨A, B, hAB, hparts⟩ := Finset.card_eq_two.mp hcard2
      have hA_mem : A ∈ δ.parts := hparts ▸ Finset.mem_insert_self A {B}
      have hB_mem : B ∈ δ.parts := hparts ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self B)
      have hA_ne : A ≠ ∅ := (δ.nonempty_of_mem_parts hA_mem).ne_empty
      have hB_ne : B.Nonempty := δ.nonempty_of_mem_parts hB_mem
      have hB_eq : B = Finset.univ \ A := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
        constructor
        · intro hxB hxA
          exact Finset.disjoint_left.mp (δ.disjoint hA_mem hB_mem hAB) hxA hxB
        · intro hxA
          have hx_sup : x ∈ δ.parts.sup id := by rw [δ.sup_parts]; exact Finset.mem_univ x
          rw [Finset.sup_eq_biUnion, Finset.mem_biUnion] at hx_sup
          obtain ⟨C, hC, hxC⟩ := hx_sup
          rw [hparts, Finset.mem_insert, Finset.mem_singleton] at hC
          rcases hC with rfl | rfl
          · exact absurd hxC hxA
          · exact hxC
      have hA_ne_univ : A ≠ Finset.univ := fun hAu ↦ by
        rw [hAu, Finset.sdiff_self] at hB_eq
        exact hB_ne.ne_empty hB_eq
      have hδ_eq : δ = twoBlockOfSubset A hA_ne hA_ne_univ := by
        apply Finpartition.ext
        rw [hparts, hB_eq, parts_twoBlockOfSubset]
      rw [hδ_eq] at hind ⊢
      have hzero := (isFinMutualIndep_twoBlockOfSubset_witness_iff A hA_ne hA_ne_univ).mp hind
      have hsame01 : (0 ∈ A ↔ 1 ∈ A) := by
        constructor
        · intro h0
          by_contra h1
          have h01 := hzero 0 h0 1 h1
          norm_num [witnessGaussCov4_apply] at h01
        · intro h1
          by_contra h0
          have h10 := hzero 1 h1 0 h0
          norm_num [witnessGaussCov4_apply] at h10
      have hall_A : ∀ S : Finset (Fin 4), S ≠ ∅ → S ≠ Finset.univ →
          (0 ∈ S ↔ 1 ∈ S) →
          S ∈ ({ {0, 1}, {0, 1, 2}, {0, 1, 3}, {2}, {3}, {2, 3} } :
            Finset (Finset (Fin 4))) := by decide
      have hA_cases := hall_A A hA_ne hA_ne_univ hsame01
      simp only [Finset.mem_insert, Finset.mem_singleton] at hA_cases ⊢
      rcases hA_cases with rfl | rfl | rfl | rfl | rfl | rfl
      · right; right
        apply Finpartition.ext
        ext C
        simp only [parts_twoBlockOfSubset, δ₁₂_₃₄_parts, Finset.mem_insert,
          Finset.mem_singleton]
        revert C; decide
      · left
        apply Finpartition.ext
        ext C
        simp only [parts_twoBlockOfSubset, δ₁₂₃_₄_parts, Finset.mem_insert,
          Finset.mem_singleton]
        revert C; decide
      · right; left
        apply Finpartition.ext
        ext C
        simp only [parts_twoBlockOfSubset, δ₁₂₄_₃_parts, Finset.mem_insert,
          Finset.mem_singleton]
        revert C; decide
      · right; left
        apply Finpartition.ext
        ext C
        simp only [parts_twoBlockOfSubset, δ₁₂₄_₃_parts, Finset.mem_insert,
          Finset.mem_singleton]
        revert C; decide
      · left
        apply Finpartition.ext
        ext C
        simp only [parts_twoBlockOfSubset, δ₁₂₃_₄_parts, Finset.mem_insert,
          Finset.mem_singleton]
        revert C; decide
      · right; right
        apply Finpartition.ext
        ext C
        simp only [parts_twoBlockOfSubset, δ₁₂_₃₄_parts, Finset.mem_insert,
          Finset.mem_singleton]
        revert C; decide
    · intro hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl
      · refine ⟨fig1TopCoatoms_mem_twoBlockPartitions.1, ?_⟩
        refine (isFinMutualIndep_twoBlockOfSubset_witness_iff
          {0, 1, 2} (by decide) (by decide)).mpr fun i hi j hj ↦ ?_
        have hj3 : j = 3 := by fin_cases j <;> simp at hj ⊢
        subst hj3
        rw [witnessGaussCov4_apply]
        fin_cases i <;> simp at hi ⊢
      · refine ⟨fig1TopCoatoms_mem_twoBlockPartitions.2.1, ?_⟩
        refine (isFinMutualIndep_twoBlockOfSubset_witness_iff
          {0, 1, 3} (by decide) (by decide)).mpr fun i hi j hj ↦ ?_
        have hj2 : j = 2 := by fin_cases j <;> simp at hj ⊢
        subst hj2
        rw [witnessGaussCov4_apply]
        fin_cases i <;> simp at hi ⊢
      · refine ⟨fig1TopCoatoms_mem_twoBlockPartitions.2.2, ?_⟩
        refine (isFinMutualIndep_twoBlockOfSubset_witness_iff
          {0, 1} (by decide) (by decide)).mpr fun i hi j hj ↦ ?_
        rw [witnessGaussCov4_apply]
        fin_cases i <;> fin_cases j <;> simp at hi hj ⊢
  have hset : finDichotomicIndepSet X P = {δ₁₂₃_₄, δ₁₂₄_₃, δ₁₂_₃₄} := Finset.ext hmem_iff
  refine ⟨hset, ?_⟩
  have hne_1_2 : δ₁₂₃_₄ ≠ δ₁₂₄_₃ := fun h ↦ by
    have := congrArg Finpartition.parts h; rw [δ₁₂₃_₄_parts, δ₁₂₄_₃_parts] at this
    revert this; decide
  have hne_1_3 : δ₁₂₃_₄ ≠ δ₁₂_₃₄ := fun h ↦ by
    have := congrArg Finpartition.parts h; rw [δ₁₂₃_₄_parts, δ₁₂_₃₄_parts] at this
    revert this; decide
  have hne_2_3 : δ₁₂₄_₃ ≠ δ₁₂_₃₄ := fun h ↦ by
    have := congrArg Finpartition.parts h; rw [δ₁₂₄_₃_parts, δ₁₂_₃₄_parts] at this
    revert this; decide
  rw [hset, Finset.card_insert_of_notMem (by simp [hne_1_2, hne_1_3]),
    Finset.card_pair hne_2_3]

/-- **Gaussian non-vacuity witness for finest mutual independence**: under
`ProbabilityTheory.multivariateGaussian 0 (witnessGaussCov4.submatrix Subtype.val Subtype.val)`,
`finFinestMutualIndep` equals `fig1TopFinest` (`12 | 3 | 4`). -/
theorem finFinestMutualIndep_witnessGaussCov4 :
    let X : Fin 4 → EuclideanSpace ℝ ↥(Finset.univ : Finset (Fin 4)) → ℝ :=
      fun i x ↦ x ⟨i, Finset.mem_univ i⟩
    let P : Measure (EuclideanSpace ℝ ↥(Finset.univ : Finset (Fin 4))) :=
      ProbabilityTheory.multivariateGaussian 0 (witnessGaussCov4.submatrix Subtype.val Subtype.val)
    finFinestMutualIndep X P = fig1TopFinest := by
  dsimp only
  let X : Fin 4 → EuclideanSpace ℝ ↥(Finset.univ : Finset (Fin 4)) → ℝ :=
    fun i x ↦ x ⟨i, Finset.mem_univ i⟩
  let P : Measure (EuclideanSpace ℝ ↥(Finset.univ : Finset (Fin 4))) :=
    ProbabilityTheory.multivariateGaussian 0 (witnessGaussCov4.submatrix Subtype.val Subtype.val)
  have hX_meas : ∀ i : Fin 4, Measurable (X i) := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ)
      (⟨i, Finset.mem_univ i⟩ : ↥(Finset.univ : Finset (Fin 4)))).continuous.measurable
  have hΔ : finDichotomicIndepSet X P = {δ₁₂₃_₄, δ₁₂₄_₃, δ₁₂_₃₄} :=
    finDichotomicIndepSet_witnessGaussCov4.1
  have hmem_mutual : ∀ δ ∈ ({δ₁₂₃_₄, δ₁₂₄_₃, δ₁₂_₃₄} :
      Finset (Finpartition (Finset.univ : Finset (Fin 4)))),
      δ ∈ finMutualIndepSet X P := by
    intro δ hδ
    rw [← hΔ, mem_finDichotomicIndepSet_iff] at hδ
    exact (mem_finMutualIndepSet_iff X P δ).mpr hδ.2
  have htop_mem : fig1TopFinest ∈ finMutualIndepSet X P := by
    rw [← inf_fig1TopCoatoms_eq]
    exact inf_mem_finMutualIndepSet hX_meas
      (inf_mem_finMutualIndepSet hX_meas
        (hmem_mutual δ₁₂₃_₄ (by simp)) (hmem_mutual δ₁₂₄_₃ (by simp)))
      (hmem_mutual δ₁₂_₃₄ (by simp))
  set μ := finFinestMutualIndep X P
  have hμ_mem : μ ∈ finMutualIndepSet X P :=
    finFinestMutualIndep_mem_finMutualIndepSet X hX_meas P
  have hμ_indep : IsFinMutualIndep X P μ := (mem_finMutualIndepSet_iff X P μ).mp hμ_mem
  apply le_antisymm
  · exact finFinestMutualIndep_le_of_mem htop_mem
  · rw [Finpartition.le_iff_forall_part_subset]
    have h1_mem_0 : (1 : Fin 4) ∈ μ.part 0 := by
      by_contra h1_not
      set A := μ.part 0
      have h0_mem : (0 : Fin 4) ∈ A := μ.mem_part (Finset.mem_univ 0)
      have hA_ne : A ≠ ∅ := Finset.ne_empty_of_mem h0_mem
      have hA_ne_univ : A ≠ Finset.univ := fun hAu ↦ h1_not (hAu ▸ Finset.mem_univ 1)
      have hle_A : μ ≤ twoBlockOfSubset A hA_ne hA_ne_univ := by
        refine le_twoBlockOfSubset_of_forall hA_ne hA_ne_univ fun B hB ↦ ?_
        by_cases hBA : B = A
        · exact Or.inl (hBA ▸ Finset.Subset.refl A)
        · right
          intro z hzB
          rw [Finset.mem_sdiff]
          refine ⟨Finset.mem_univ z, fun hzA ↦ ?_⟩
          exact Finset.disjoint_left.mp
            (μ.disjoint hB (μ.part_mem.mpr (Finset.mem_univ 0)) hBA) hzB hzA
      have hA_indep : IsFinMutualIndep X P (twoBlockOfSubset A hA_ne hA_ne_univ) :=
        hμ_indep.mono hX_meas hle_A
      have hzero := (isFinMutualIndep_twoBlockOfSubset_witness_iff A hA_ne hA_ne_univ).mp hA_indep
      have h01 := hzero 0 h0_mem 1 h1_not
      norm_num [witnessGaussCov4_apply] at h01
    have hp0 : fig1TopFinest.part 0 = {0, 1} :=
      fig1TopFinest.part_eq_of_mem (a := 0) (by simp) (by decide)
    have hp1 : fig1TopFinest.part 1 = {0, 1} :=
      fig1TopFinest.part_eq_of_mem (a := 1) (by simp) (by decide)
    have hp2 : fig1TopFinest.part 2 = {2} :=
      fig1TopFinest.part_eq_of_mem (a := 2) (by simp) (by decide)
    have hp3 : fig1TopFinest.part 3 = {3} :=
      fig1TopFinest.part_eq_of_mem (a := 3) (by simp) (by decide)
    intro x y hy
    have hx_cases : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by fin_cases x <;> simp
    rcases hx_cases with rfl | rfl | rfl | rfl
    · rw [hp0, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact μ.mem_part (Finset.mem_univ 0)
      · exact h1_mem_0
    · rw [hp1, Finset.mem_insert, Finset.mem_singleton] at hy
      have hpart10 : μ.part 1 = μ.part 0 :=
        μ.part_eq_of_mem (μ.part_mem.mpr (Finset.mem_univ 0)) h1_mem_0
      rw [hpart10]
      rcases hy with rfl | rfl
      · exact μ.mem_part (Finset.mem_univ 0)
      · exact h1_mem_0
    · rw [hp2, Finset.mem_singleton] at hy
      subst hy
      exact μ.mem_part (Finset.mem_univ 2)
    · rw [hp3, Finset.mem_singleton] at hy
      subst hy
      exact μ.mem_part (Finset.mem_univ 3)

/-- For `1 < k`, the MDI statistic of `witnessGaussCov4` across the true independence bipartition
`{0, 1} | {2, 3}` vanishes identically. -/
theorem mdiStat_witnessGaussCov4_pair_eq_zero {k : ℕ} (hk : 1 < k) :
    mdiStat k witnessGaussCov4 ({0, 1} : Finset (Fin 4)) = 0 := by
  rw [mdiStat_eq_zero_iff hk witnessGaussCov4_posDef]
  have hmem01 : ∀ x : Fin 4, x ∈ ({0, 1} : Finset (Fin 4)) ↔ x = 0 ∨ x = 1 := by
    intro x; fin_cases x <;> decide
  intro i hi j hj
  rw [hmem01] at hi hj
  rw [witnessGaussCov4_apply]
  split_ifs with h1 h2
  · subst h1
    exact absurd hi hj
  · rcases hi with rfl | rfl <;> rcases h2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ <;>
      simp [h2a, h2b] at hj
  · rfl

/-- For `1 < k`, the MDI statistic of `witnessGaussCov4` across the false independence bipartition
`{0} | {1, 2, 3}` is strictly positive. -/
theorem mdiStat_witnessGaussCov4_singleton_pos {k : ℕ} (hk : 1 < k) :
    0 < mdiStat k witnessGaussCov4 ({0} : Finset (Fin 4)) := by
  refine lt_of_le_of_ne (mdiStat_nonneg (Nat.le_of_lt hk) witnessGaussCov4_posDef _) fun heq ↦ ?_
  have hzero := (mdiStat_eq_zero_iff hk witnessGaussCov4_posDef _).mp heq.symm
  have h01 := hzero 0 (by decide) 1 (by decide)
  norm_num [witnessGaussCov4_apply] at h01

end GaussianWitness

/-! ### 2. Test-Power Limit Erratum in Appendix D (`manuscript.tex:664`) -/

section PowerLimitErratum

/-- **Test-power limit**: if the type-II error probability sequence `typeIIError : ℕ → ℝ`
converges to `0`, then the statistical power `fun k ↦ 1 - typeIIError k` converges to `1` and
does not converge to `0`. -/
theorem erratum2_power_tendsto_one {typeIIError : ℕ → ℝ}
    (hβ : Filter.Tendsto typeIIError Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun k ↦ 1 - typeIIError k) Filter.atTop (nhds 1) ∧
      ¬ Filter.Tendsto (fun k ↦ 1 - typeIIError k) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun k ↦ 1 - typeIIError k) Filter.atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub hβ
  rw [sub_zero] at h1
  exact ⟨h1, fun h0 ↦ zero_ne_one (tendsto_nhds_unique h0 h1)⟩

/-- **Consistency of individual Gaussian MDI test power**: for i.i.d. centered multivariate
Gaussian observations `Y t ~ N(0, S)` with `S.PosDef` and nonzero cross-block covariance
`S i j ≠ 0` (`i ∈ a`, `j ∉ a`), the test power
`fun k ↦ 1 - P.real {ω | τ < mdiPValue k (gaussianSampleCov Y k ω) a}` converges to `1` as
$k \to \infty$ (and not to `0`). -/
theorem tendsto_power_mdiPValue_gaussianSampleCov_one {Ω n : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype n] [DecidableEq n]
    {Y : ℕ → Ω → (n → ℝ)} (hY : ∀ t, Measurable (Y t))
    {S : Matrix n n ℝ} (hS : S.PosDef) (a : Finset n)
    (hindep : ProbabilityTheory.iIndepFun Y P)
    (hlaw : ∀ t : ℕ, ProbabilityTheory.HasLaw (fun ω ↦ WithLp.toLp 2 (Y t ω))
      (ProbabilityTheory.multivariateGaussian 0 S) P)
    (hoff : ∃ i ∈ a, ∃ j ∉ a, S i j ≠ 0) {τ : ℝ} (hτ : 0 < τ) :
    Filter.Tendsto (fun k ↦ 1 - P.real {ω | τ < mdiPValue k (gaussianSampleCov Y k ω) a})
        Filter.atTop (nhds 1) ∧
      ¬ Filter.Tendsto (fun k ↦ 1 - P.real {ω | τ < mdiPValue k (gaussianSampleCov Y k ω) a})
        Filter.atTop (nhds 0) :=
  erratum2_power_tendsto_one
    (tendsto_prob_mdiPValue_gaussianSampleCov_gt_zero hY hS a hindep hlaw hoff hτ)

end PowerLimitErratum

end Papers.arxiv_2306_12984
