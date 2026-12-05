module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Legat, Julien M. Hendrickx,
   "Combinatorial Characterization for Global Identifiability of Separable Networks with Partial
   Excitation and Measurement", arXiv:2309.14892 (v1), https://arxiv.org/abs/2309.14892v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_14892.Decoupled

import PaperLib.Geometry.Complex.Analytic.AnalyticSet
import PaperLib.Geometry.ComplexAnalytic.IsolatedFiber
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Identifiability Dichotomies, Non-Identifiability, and Decoupled Equivalence

This module proves the rank-minor equivalence for sensitivity matrices, holomorphicity of
sensitivity minors on the stable parameter domain, the local non-identifiability theorem via
non-injective Fréchet derivatives, the full local identifiability dichotomy (Theorem 2.1), the
`m_∘ > n_B n_C` non-identifiability corollary, the equivalence between generic decoupled
identifiability and generic global identifiability of the decoupled network (Proposition 2.1),
the necessity of generic decoupled identifiability for generic local and global identifiability
(Proposition 2.2), and concrete non-vacuity witnesses under standard Lean axioms.

## Main declarations

* `DynamicalNetwork.rank_lt_numUnknown_of_numExcited_mul_numMeasured_lt`,
  `DynamicalNetwork.rank_eq_numUnknown_iff_exists_submatrix_det_ne_zero`: rank-minor equivalence
  for sensitivity matrices and strict rank drop when `n_B n_C < m_∘`.
* `DynamicalNetwork.analyticOnNhd_det_submatrix_sensitivityMatrix`,
  `DynamicalNetwork.analyticOnNhd_det_submatrix_decoupledSensitivityMatrix`: holomorphicity of
  `m_∘ × m_∘` minors of `K(G)` and `K_bili(G, G')` on the stable parameter domain and its square.
* `DynamicalNetwork.not_isLocallyIdentifiableAt_of_forall_fiber_rank_lt`,
  `DynamicalNetwork.not_isLocallyIdentifiableAt_of_forall_rank_lt`: local non-identifiability
  everywhere from global or fiberwise rank drop.
* `DynamicalNetwork.network_local_identifiability_dichotomy`,
  `DynamicalNetwork.isGenericallyLocallyIdentifiable_iff_ae_rank_eq`,
  `DynamicalNetwork.isGenericallyLocallyIdentifiable_iff_exists_rank_eq`,
  `DynamicalNetwork.not_identifiable_of_numExcited_mul_numMeasured_lt`: Theorem 2.1 dichotomy and
  `m_∘ > n_B n_C` non-identifiability.
* `DynamicalNetwork.decoupledNetwork_isGloballyIdentifiableAt_iff`,
  `DynamicalNetwork.decoupledParamMeasurableEquiv`,
  `DynamicalNetwork.measurePreserving_decoupledParamMeasurableEquiv`,
  `DynamicalNetwork.isGenericallyDecoupledIdentifiable_iff_decoupledNetwork`: Proposition 2.1
  and the volume-preserving parameter decomposition for the `2n`-node decoupled network.
* `DynamicalNetwork.decoupled_identifiability_dichotomy`,
  `DynamicalNetwork.IsGenericallyLocallyIdentifiable.isGenericallyDecoupledIdentifiable`,
  `DynamicalNetwork.IsGenericallyGloballyIdentifiable.isGenericallyDecoupledIdentifiable`:
  Proposition 2.2 and the decoupled identifiability dichotomy.

## Source correspondence

From `arXiv:2309.14892v1`:

* Section I (`1-intro.tex`), Subsection "Framework" (`m_∘ > n_B n_C` non-identifiability):
  `DynamicalNetwork.not_identifiable_of_numExcited_mul_numMeasured_lt`,
  `DynamicalNetwork.not_genericallyIdentifiable_of_numExcited_mul_numMeasured_lt`.
* Section II (`2-identif.tex`), Theorem 2.1 (`thm:network_local_identif`):
  `DynamicalNetwork.network_local_identifiability_dichotomy`,
  `DynamicalNetwork.isGenericallyLocallyIdentifiable_iff_ae_rank_eq`,
  `DynamicalNetwork.isGenericallyLocallyIdentifiable_iff_exists_rank_eq`.
* Section II (`2-identif.tex`), Proposition 2.1 (`prop:equivalence_bili_decoupled`):
  `DynamicalNetwork.decoupledNetwork_isGloballyIdentifiableAt_iff`,
  `DynamicalNetwork.isGenericallyDecoupledIdentifiable_iff_decoupledNetwork`.
* Section II (`2-identif.tex`), Proposition 2.2 (`prop:bili_necessary`):
  `DynamicalNetwork.IsGenericallyLocallyIdentifiable.isGenericallyDecoupledIdentifiable`,
  `DynamicalNetwork.IsGenericallyGloballyIdentifiable.isGenericallyDecoupledIdentifiable`,
  `DynamicalNetwork.decoupled_identifiability_dichotomy`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix MeasureTheory Metric Set Topology
open scoped Kronecker Matrix.Norms.Operator NNReal Topology

namespace Papers.arxiv_2309_14892

/-! ### 1. Rank-Minor Equivalence -/

section RankMinor

private theorem matrix_rank_eq_card_iff_exists_submatrix_det_ne_zero
    {α β 𝕜 : Type*} [Field 𝕜] [Finite α] [Fintype β] [DecidableEq β] (K : Matrix α β 𝕜) :
    K.rank = Fintype.card β ↔ ∃ row : β ↪ α, (K.submatrix row id).det ≠ 0 := by
  classical
  constructor
  · intro hrank
    rw [Matrix.rank_eq_finrank_span_row, ← Module.finrank_fintype_fun_eq_card 𝕜 (η := β)] at hrank
    have htop : Submodule.span 𝕜 (Set.range K.row) = ⊤ :=
      Submodule.eq_top_of_finrank_eq hrank
    let B := Module.Basis.ofSpan htop.ge
    let I := (linearIndepOn_empty 𝕜 (id : (β → 𝕜) → (β → 𝕜))).extend
      (Set.empty_subset (Set.range K.row))
    have hfinI : Finite I :=
      B.finite_index_of_rank_lt_aleph0 (Module.rank_lt_aleph0 𝕜 (β → 𝕜))
    let _ : Fintype I := Fintype.ofFinite I
    have hcard : Fintype.card β = Fintype.card I := by
      rw [← Module.finrank_fintype_fun_eq_card 𝕜 (η := β), Module.finrank_eq_card_basis B]
    let e : β ≃ I := Fintype.equivOfCardEq hcard
    have hmem : ∀ b : β, B (e b) ∈ Set.range K.row := fun b ↦
      Module.Basis.ofSpan_subset htop.ge ⟨e b, rfl⟩
    let rowFun : β → α := fun b ↦ Classical.choose (hmem b)
    have hrow_eq : ∀ b : β, K.row (rowFun b) = B (e b) := fun b ↦
      Classical.choose_spec (hmem b)
    have hrow_inj : Function.Injective rowFun := fun b₁ b₂ hb ↦ by
      have hB : B (e b₁) = B (e b₂) := by rw [← hrow_eq b₁, ← hrow_eq b₂, hb]
      exact e.injective (B.injective hB)
    let row : β ↪ α := ⟨rowFun, hrow_inj⟩
    refine ⟨row, ?_⟩
    have hsub_row : (K.submatrix row id).row = fun b ↦ B (e b) := by
      ext b j
      exact congrFun (hrow_eq b) j
    have hli : LinearIndependent 𝕜 (K.submatrix row id).row := by
      rw [hsub_row]
      exact B.linearIndependent.comp e e.injective
    have hsub_rank : (K.submatrix row id).rank = Fintype.card β := hli.rank_matrix
    have hinj : Function.Injective (K.submatrix row id).mulVecLin := by
      have hbal := (K.submatrix row id).mulVecLin.finrank_range_add_finrank_ker
      rw [← Matrix.rank, hsub_rank, Module.finrank_fintype_fun_eq_card] at hbal
      rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
      omega
    have hunit : IsUnit (K.submatrix row id) :=
      (Matrix.mulVec_injective_iff_isUnit (A := K.submatrix row id)).mp hinj
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero
  · rintro ⟨row, hdet⟩
    have hinj_sub : Function.Injective (K.submatrix row id).mulVec :=
      Matrix.mulVec_injective_of_det_ne_zero hdet
    have hinj : Function.Injective K.mulVecLin := by
      intro x y hxy
      apply hinj_sub
      ext b
      have hx : ((K.submatrix row id) *ᵥ x) b = (K *ᵥ x) (row b) := by
        simp [Matrix.mulVec, dotProduct]
      have hy : ((K.submatrix row id) *ᵥ y) b = (K *ᵥ y) (row b) := by
        simp [Matrix.mulVec, dotProduct]
      rw [hx, hy]
      exact congrFun hxy (row b)
    have hbal := K.mulVecLin.finrank_range_add_finrank_ker
    rw [← Matrix.rank, Module.finrank_fintype_fun_eq_card, LinearMap.ker_eq_bot.mpr hinj,
      finrank_bot, add_zero] at hbal
    exact hbal

end RankMinor

namespace DynamicalNetwork

section RankMinorNetwork

variable {V : Type*} [Fintype V] [DecidableEq V] (net : DynamicalNetwork V)

/-- If `n_B * n_C < m_∘`, then every sensitivity-shaped matrix `K` has rank strictly less
than `m_∘`. -/
theorem rank_lt_numUnknown_of_numExcited_mul_numMeasured_lt
    (hlt : net.numExcited * net.numMeasured < net.numUnknown)
    (K : Matrix (net.excitedNodes × net.measuredNodes) net.unknownEdges ℂ) :
    K.rank < net.numUnknown := by
  have hle : K.rank ≤ Fintype.card (net.excitedNodes × net.measuredNodes) :=
    Matrix.rank_le_card_height K
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe,
    ← numExcited_def, ← numMeasured_def] at hle
  exact lt_of_le_of_lt hle hlt

/-- Full column rank `K.rank = m_∘` holds if and only if `K` admits a nonsingular `m_∘ × m_∘`
row minor indexed by an embedding `net.unknownEdges ↪ net.excitedNodes × net.measuredNodes`. -/
theorem rank_eq_numUnknown_iff_exists_submatrix_det_ne_zero
    (K : Matrix (net.excitedNodes × net.measuredNodes) net.unknownEdges ℂ) :
    K.rank = net.numUnknown ↔
      ∃ row : net.unknownEdges ↪ net.excitedNodes × net.measuredNodes,
        (K.submatrix row id).det ≠ 0 := by
  rw [numUnknown_def, ← Fintype.card_coe net.unknownEdges]
  exact matrix_rank_eq_card_iff_exists_submatrix_det_ne_zero K

/-- Sensitivity matrix rank `K(G).rank = m_∘` in terms of `m_∘ × m_∘` row minors. -/
theorem rank_sensitivityMatrix_eq_iff_exists_submatrix_det_ne_zero (G : Matrix V V ℂ) :
    (net.sensitivityMatrix G).rank = net.numUnknown ↔
      ∃ row : net.unknownEdges ↪ net.excitedNodes × net.measuredNodes,
        ((net.sensitivityMatrix G).submatrix row id).det ≠ 0 :=
  net.rank_eq_numUnknown_iff_exists_submatrix_det_ne_zero (net.sensitivityMatrix G)

end RankMinorNetwork

/-! ### 2. Holomorphicity of Sensitivity Minors -/

section AnalyticMinors

private lemma analyticAt_det_of_entries {E m : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype m] [DecidableEq m]
    {A : E → Matrix m m ℂ} {x : E} (hA : ∀ i j, AnalyticAt ℂ (fun z ↦ A z i j) x) :
    AnalyticAt ℂ (fun z ↦ (A z).det) x := by
  have hdet : (fun z ↦ (A z).det) =
      ∑ σ : Equiv.Perm m, fun z ↦ ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : m, A z (σ i) i := by
    ext z
    simp [Matrix.det_apply']
  rw [hdet]
  exact Finset.analyticAt_sum Finset.univ fun σ _ ↦
    analyticAt_const.mul (Finset.analyticAt_fun_prod Finset.univ fun i _ ↦ hA (σ i) i)

variable {V : Type*} [Fintype V] [DecidableEq V] (net : DynamicalNetwork V)

/-- The closed-loop transfer matrix `p ↦ (I - matrixOfParam p)⁻¹` is complex-analytic on
`net.stableParamSet`. -/
theorem analyticOnNhd_closedLoopMatrix_matrixOfParam :
    AnalyticOnNhd ℂ (fun p ↦ closedLoopMatrix (net.matrixOfParam p)) net.stableParamSet := by
  intro p hp
  have hunit : IsUnit (1 - net.matrixOfParam p) :=
    (net.mem_stableParamSet_iff.mp hp).isUnit_one_sub
  let L : (net.allEdges → ℂ) →L[ℂ] Matrix V V ℂ := net.matrixOfParam.toContinuousLinearMap
  exact (analyticOnNhd_closedLoopMatrix (net.matrixOfParam p) hunit).comp (L.analyticAt p)

/-- Each `m_∘ × m_∘` row minor of `K(matrixOfParam p)` is complex-analytic on
`net.stableParamSet`. -/
theorem analyticOnNhd_det_submatrix_sensitivityMatrix
    (row : net.unknownEdges ↪ net.excitedNodes × net.measuredNodes) :
    AnalyticOnNhd ℂ
      (fun p ↦ ((net.sensitivityMatrix (net.matrixOfParam p)).submatrix row id).det)
      net.stableParamSet := by
  intro p hp
  have hcl : AnalyticAt ℂ (fun q ↦ closedLoopMatrix (net.matrixOfParam q)) p :=
    net.analyticOnNhd_closedLoopMatrix_matrixOfParam p hp
  have hentry : ∀ i j : V,
      AnalyticAt ℂ (fun q ↦ closedLoopMatrix (net.matrixOfParam q) i j) p := fun i j ↦
    ((Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap.analyticAt _).comp hcl
  refine analyticAt_det_of_entries fun α₁ α₂ ↦ ?_
  have hsub : (fun q ↦ ((net.sensitivityMatrix (net.matrixOfParam q)).submatrix row id) α₁ α₂) =
      fun q ↦ closedLoopMatrix (net.matrixOfParam q) α₂.1.1 (row α₁).1.1 *
        closedLoopMatrix (net.matrixOfParam q) (row α₁).2.1 α₂.1.2 := by
    ext q
    simp [Matrix.submatrix_apply, net.sensitivityMatrix_apply]
  rw [hsub]
  exact (hentry α₂.1.1 (row α₁).1.1).mul (hentry (row α₁).2.1 α₂.1.2)

/-- Each `m_∘ × m_∘` row minor of `K_bili(matrixOfParam p, matrixOfParam q)` is complex-analytic
on `net.stableParamSet ×ˢ net.stableParamSet`. -/
theorem analyticOnNhd_det_submatrix_decoupledSensitivityMatrix
    (row : net.unknownEdges ↪ net.excitedNodes × net.measuredNodes) :
    AnalyticOnNhd ℂ
      (fun pq : (net.allEdges → ℂ) × (net.allEdges → ℂ) ↦
        ((net.decoupledSensitivityMatrix (net.matrixOfParam pq.1)
          (net.matrixOfParam pq.2)).submatrix row id).det)
      (net.stableParamSet ×ˢ net.stableParamSet) := by
  intro pq hpq
  have hcl₁ : AnalyticAt ℂ (fun z : (net.allEdges → ℂ) × (net.allEdges → ℂ) ↦
      closedLoopMatrix (net.matrixOfParam z.1)) pq :=
    (net.analyticOnNhd_closedLoopMatrix_matrixOfParam pq.1 hpq.1).comp analyticAt_fst
  have hcl₂ : AnalyticAt ℂ (fun z : (net.allEdges → ℂ) × (net.allEdges → ℂ) ↦
      closedLoopMatrix (net.matrixOfParam z.2)) pq :=
    (net.analyticOnNhd_closedLoopMatrix_matrixOfParam pq.2 hpq.2).comp analyticAt_snd
  have hentry₁ : ∀ i j : V, AnalyticAt ℂ (fun z : (net.allEdges → ℂ) × (net.allEdges → ℂ) ↦
      closedLoopMatrix (net.matrixOfParam z.1) i j) pq := fun i j ↦
    ((Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap.analyticAt _).comp hcl₁
  have hentry₂ : ∀ i j : V, AnalyticAt ℂ (fun z : (net.allEdges → ℂ) × (net.allEdges → ℂ) ↦
      closedLoopMatrix (net.matrixOfParam z.2) i j) pq := fun i j ↦
    ((Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap.analyticAt _).comp hcl₂
  refine analyticAt_det_of_entries fun α₁ α₂ ↦ ?_
  have hsub : (fun z : (net.allEdges → ℂ) × (net.allEdges → ℂ) ↦
      ((net.decoupledSensitivityMatrix (net.matrixOfParam z.1)
        (net.matrixOfParam z.2)).submatrix row id) α₁ α₂) =
      fun z ↦ closedLoopMatrix (net.matrixOfParam z.2) α₂.1.1 (row α₁).1.1 *
        closedLoopMatrix (net.matrixOfParam z.1) (row α₁).2.1 α₂.1.2 := by
    ext z
    simp [Matrix.submatrix_apply, net.decoupledSensitivityMatrix_apply]
  rw [hsub]
  exact (hentry₂ α₂.1.1 (row α₁).1.1).mul (hentry₁ (row α₁).2.1 α₂.1.2)

end AnalyticMinors

/-! ### 3. Local Non-Identifiability from Rank Drop -/

section NonIdentifiability

variable {V : Type*} [Fintype V] [DecidableEq V] (net : DynamicalNetwork V)

@[simp]
private theorem unknownExtract_knownPart_add_unknownEmbed
    (G : Matrix V V ℂ) (x : net.unknownEdges → ℂ) :
    net.unknownExtract (net.knownPart G + net.unknownEmbed x) = x := by
  ext α
  have hdisj : α.1 ∉ net.knownEdges := Finset.disjoint_right.mp net.disjoint_edges α.2
  simp [hdisj, α.2]

private theorem injective_linear_of_isolated_fiber
    {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {f : E → F} {z₀ : E} (hf : AnalyticAt ℂ f z₀)
    (hiso : ∀ᶠ z in 𝓝 z₀, f z = f z₀ → z = z₀) {V : Set E} (hV : V ∈ 𝓝 z₀)
    {L : E → E →ₗ[ℂ] F} (g : ι → F →ₗ[ℂ] ℂ)
    (hsep : ∀ y : F, (∀ k : ι, g k y = 0) → y = 0)
    (hlim : ∀ z ∈ V, ∀ v : E, ∀ k : ι,
      Tendsto (fun n : ℕ ↦ g k (((n + 1 : ℕ) : ℂ) • (f (z + (((n + 1 : ℕ) : ℂ))⁻¹ • v) - f z)))
        atTop (𝓝 (g k (L z v)))) :
    ∃ z ∈ V, Function.Injective (L z) := by
  obtain ⟨z, hzV, hfz_an, hinj⟩ := hf.exists_injective_fderiv_of_isolated_fiber hiso hV
  refine ⟨z, hzV, ?_⟩
  have heq : ∀ v : E, fderiv ℂ f z v = L z v := by
    intro v
    let c : ℕ → ℂ := fun n ↦ ((n + 1 : ℕ) : ℂ)
    have hc : Tendsto (fun n : ℕ ↦ ‖c n‖) atTop atTop := by
      have heq_norm : (fun n : ℕ ↦ ‖c n‖) = fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) := by
        ext n
        exact Complex.norm_natCast (n + 1)
      rw [heq_norm]
      exact (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
    have hlimF := hfz_an.differentiableAt.hasFDerivAt.lim v hc
    apply sub_eq_zero.mp
    apply hsep
    intro k
    have hcont : Continuous (g k) := (g k).continuous_of_finiteDimensional
    have ht₁ : Tendsto (fun n : ℕ ↦ g k (c n • (f (z + (c n)⁻¹ • v) - f z)))
        atTop (𝓝 (g k (fderiv ℂ f z v))) := (hcont.tendsto _).comp hlimF
    have heq_k := tendsto_nhds_unique ht₁ (hlim z hzV v k)
    rw [map_sub, heq_k, sub_self]
  intro v₁ v₂ hv
  apply hinj
  rw [heq v₁, heq v₂, hv]

/-- Fiberwise local non-identifiability: if every stable perturbation along the unknown fiber of
`G` drops sensitivity rank below `m_∘`, then `net` is not locally identifiable at `G`. -/
theorem not_isLocallyIdentifiableAt_of_forall_fiber_rank_lt {G : Matrix V V ℂ}
    (hG : net.IsSupported G) (hstab : IsStableMatrix G)
    (hrank : ∀ x : net.unknownEdges → ℂ,
      IsStableMatrix (net.knownPart G + net.unknownEmbed x) →
      (net.sensitivityMatrix (net.knownPart G + net.unknownEmbed x)).rank < net.numUnknown) :
    ¬ net.IsLocallyIdentifiableAt G := by
  intro hloc
  obtain ⟨ε, hε, hloc_eps⟩ := hloc
  let φ : (net.unknownEdges → ℂ) → Matrix V V ℂ := fun x ↦ net.knownPart G + net.unknownEmbed x
  let f : (net.unknownEdges → ℂ) → Matrix net.measuredNodes net.excitedNodes ℂ :=
    fun x ↦ net.globalTransferMatrix (φ x)
  let x₀ : net.unknownEdges → ℂ := net.unknownExtract G
  have hφx₀ : φ x₀ = G := by
    dsimp [φ, x₀]
    rw [net.unknownEmbed_unknownExtract_eq_unknownPart, hG.knownPart_add_unknownPart]
  have hφ_cont : Continuous φ :=
    continuous_const.add net.unknownEmbed.continuous_of_finiteDimensional
  have hV_stab : {x : net.unknownEdges → ℂ | IsStableMatrix (φ x)} ∈ 𝓝 x₀ := by
    refine (isOpen_setOf_isStableMatrix.preimage hφ_cont).mem_nhds ?_
    simpa [hφx₀] using hstab
  have hV_eps : {x : net.unknownEdges → ℂ | ‖φ x - G‖ < ε} ∈ 𝓝 x₀ := by
    have hcont_norm : Continuous (fun x : net.unknownEdges → ℂ ↦ ‖φ x - G‖) :=
      (hφ_cont.sub continuous_const).norm
    refine (isOpen_lt hcont_norm continuous_const).mem_nhds ?_
    simpa [hφx₀] using hε
  have hiso : ∀ᶠ x in 𝓝 x₀, f x = f x₀ → x = x₀ := by
    filter_upwards [hV_stab, hV_eps] with x hx_stab hx_eps hfx
    have hunk_eq : net.unknownPart (φ x) = net.unknownPart G :=
      hloc_eps (φ x) (net.isSupported_knownPart_add_unknownEmbed G x) hx_stab
        (net.knownPart_knownPart_add_unknownEmbed G x) hx_eps (by simpa [f, hφx₀] using hfx)
    rw [net.unknownPart_knownPart_add_unknownEmbed,
      ← net.unknownEmbed_unknownExtract_eq_unknownPart G] at hunk_eq
    exact net.unknownEmbed_injective hunk_eq
  have hf_an : AnalyticAt ℂ f x₀ := by
    let φL : (net.unknownEdges → ℂ) →L[ℂ] Matrix V V ℂ := net.unknownEmbed.toContinuousLinearMap
    have hφ_an : AnalyticAt ℂ φ x₀ := analyticAt_const.add (φL.analyticAt x₀)
    have hcl_an : AnalyticAt ℂ (fun x ↦ closedLoopMatrix (φ x)) x₀ := by
      have hunit : IsUnit (1 - φ x₀) := by
        rw [hφx₀]
        exact hstab.isUnit_one_sub
      exact (analyticOnNhd_closedLoopMatrix (φ x₀) hunit).comp hφ_an
    let outLin : Matrix V V ℂ →L[ℂ] Matrix net.measuredNodes net.excitedNodes ℂ :=
      ({ toFun := fun M ↦ net.measurementMatrix * M * net.excitationMatrix
         map_add' := fun M₁ M₂ ↦ by simp [Matrix.mul_add, Matrix.add_mul]
         map_smul' := fun c M ↦ by simp [Matrix.mul_smul, Matrix.smul_mul] } :
        Matrix V V ℂ →ₗ[ℂ] Matrix net.measuredNodes net.excitedNodes ℂ).toContinuousLinearMap
    exact (outLin.analyticAt _).comp hcl_an
  let L : (net.unknownEdges → ℂ) → (net.unknownEdges → ℂ) →ₗ[ℂ]
      Matrix net.measuredNodes net.excitedNodes ℂ := fun x ↦
    { toFun := fun h ↦ net.measurementMatrix * closedLoopMatrix (φ x) * net.unknownEmbed h *
        closedLoopMatrix (φ x) * net.excitationMatrix
      map_add' := fun h₁ h₂ ↦ by simp [map_add, Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c h ↦ by simp [map_smul, Matrix.mul_smul, Matrix.smul_mul] }
  let g : net.measuredNodes × net.excitedNodes →
      Matrix net.measuredNodes net.excitedNodes ℂ →ₗ[ℂ] ℂ :=
    fun p ↦ Matrix.entryLinearMap ℂ ℂ p.1 p.2
  have hsep : ∀ y : Matrix net.measuredNodes net.excitedNodes ℂ,
      (∀ p, g p y = 0) → y = 0 := by
    intro y hy
    ext i j
    exact hy (i, j)
  have hlim : ∀ x ∈ {x : net.unknownEdges → ℂ | IsStableMatrix (φ x)}, ∀ v : net.unknownEdges → ℂ,
      ∀ p : net.measuredNodes × net.excitedNodes,
        Tendsto (fun n : ℕ ↦ g p (((n + 1 : ℕ) : ℂ) • (f (x + (((n + 1 : ℕ) : ℂ))⁻¹ • v) - f x)))
          atTop (𝓝 (g p (L x v))) := by
    intro x hx_stab v ⟨i, j⟩
    have hGx_supp : net.IsSupported (φ x) := net.isSupported_knownPart_add_unknownEmbed G x
    have hGx_unit : IsUnit (1 - φ x) := hx_stab.isUnit_one_sub
    have hf_eq : f = fun y ↦ net.globalTransferMatrix (net.knownPart (φ x) +
        net.unknownEmbed y) := by
      ext y c b
      dsimp [f, φ]
      rw [net.knownPart_knownPart_add_unknownEmbed]
    have hfd := net.hasFDerivAt_globalTransfer_unknown hGx_supp hGx_unit
    dsimp only at hfd
    rw [net.unknownExtract_knownPart_add_unknownEmbed, ← hf_eq] at hfd
    let c : ℕ → ℂ := fun n ↦ ((n + 1 : ℕ) : ℂ)
    have hc : Tendsto (fun n : ℕ ↦ ‖c n‖) atTop atTop := by
      have heq_norm : (fun n : ℕ ↦ ‖c n‖) = fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) := by
        ext n
        exact Complex.norm_natCast (n + 1)
      rw [heq_norm]
      exact (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
    have hlim_top := hfd.lim v hc
    exact ((Continuous.comp (continuous_apply j) (continuous_apply i)).tendsto _).comp hlim_top
  obtain ⟨x, hx_stab, hinj⟩ := injective_linear_of_isolated_fiber hf_an hiso hV_stab g hsep hlim
  have hrank_eq : (net.sensitivityMatrix (φ x)).rank = net.numUnknown := by
    rw [net.rank_sensitivityMatrix_eq_iff (φ x)]
    intro Δ hΔ hmul
    have h0 : net.unknownExtract Δ = 0 := by
      apply hinj
      rw [map_zero]
      change net.measurementMatrix * closedLoopMatrix (φ x) *
          net.unknownEmbed (net.unknownExtract Δ) * closedLoopMatrix (φ x) *
          net.excitationMatrix = 0
      rw [net.unknownEmbed_unknownExtract hΔ, hmul]
    rw [← net.unknownEmbed_unknownExtract hΔ, h0, map_zero]
  exact (hrank x hx_stab).ne hrank_eq

/-- Global local non-identifiability: if every stable supported matrix `G'` has sensitivity rank
strictly less than `m_∘`, then `net` is not locally identifiable at any stable supported `G`. -/
theorem not_isLocallyIdentifiableAt_of_forall_rank_lt
    (hrank : ∀ G', net.IsSupported G' → IsStableMatrix G' →
      (net.sensitivityMatrix G').rank < net.numUnknown)
    {G : Matrix V V ℂ} (hG : net.IsSupported G) (hstab : IsStableMatrix G) :
    ¬ net.IsLocallyIdentifiableAt G :=
  net.not_isLocallyIdentifiableAt_of_forall_fiber_rank_lt hG hstab fun x hx_stab ↦
    hrank (net.knownPart G + net.unknownEmbed x)
      (net.isSupported_knownPart_add_unknownEmbed G x) hx_stab

end NonIdentifiability

/-! ### 4. Local Identifiability Dichotomy and `m_∘ > n_B n_C` Non-Identifiability -/

section LocalDichotomy

variable {V : Type*} [Fintype V] [DecidableEq V] (net : DynamicalNetwork V)

/-- **Local identifiability dichotomy**: either `K(G)` has full column rank `m_∘` and `net` is
locally identifiable at almost all stable parameter matrices, or `K(G)` has rank `< m_∘` and
`net` is neither locally nor globally identifiable at any stable supported matrix. -/
theorem network_local_identifiability_dichotomy :
    Xor
      (net.HoldsForAlmostAll (fun G ↦ (net.sensitivityMatrix G).rank = net.numUnknown) ∧
        net.IsGenericallyLocallyIdentifiable)
      ((∀ G, net.IsSupported G → IsStableMatrix G →
          (net.sensitivityMatrix G).rank < net.numUnknown) ∧
        (∀ G, net.IsSupported G → IsStableMatrix G → ¬ net.IsLocallyIdentifiableAt G) ∧
        (∀ G, net.IsSupported G → IsStableMatrix G → ¬ net.IsGloballyIdentifiableAt G)) := by
  by_cases hpos :
      ∃ (p₀ : net.allEdges → ℂ) (row : net.unknownEdges ↪ net.excitedNodes × net.measuredNodes),
        p₀ ∈ net.stableParamSet ∧
          ((net.sensitivityMatrix (net.matrixOfParam p₀)).submatrix row id).det ≠ 0
  · obtain ⟨p₀, row, hp₀, hdet₀⟩ := hpos
    have hdic := net.analytic_genericity_dichotomy
      (net.analyticOnNhd_det_submatrix_sensitivityMatrix row)
    have hae_det : ∀ᵐ p ∂(volume.restrict net.stableParamSet),
        ((net.sensitivityMatrix (net.matrixOfParam p)).submatrix row id).det ≠ 0 := by
      rcases hdic with ⟨⟨_, _, hae⟩, _⟩ | ⟨hall, _⟩
      · exact hae
      · exact (hdet₀ (hall p₀ hp₀)).elim
    have hae_rank : net.HoldsForAlmostAll
        (fun G ↦ (net.sensitivityMatrix G).rank = net.numUnknown) := by
      refine hae_det.mono fun p hp ↦ ?_
      exact (net.rank_sensitivityMatrix_eq_iff_exists_submatrix_det_ne_zero
        (net.matrixOfParam p)).mpr ⟨row, hp⟩
    have hae_loc : net.IsGenericallyLocallyIdentifiable := by
      filter_upwards [ae_restrict_mem net.isOpen_stableParamSet.measurableSet, hae_rank]
        with p hp_mem hp_rank
      exact net.isLocallyIdentifiableAt_of_rank_eq (net.isSupported_matrixOfParam p)
        (net.mem_stableParamSet_iff.mp hp_mem) hp_rank
    refine Or.inl ⟨⟨hae_rank, hae_loc⟩, ?_⟩
    rintro ⟨hrank_lt, _⟩
    have hlt := hrank_lt (net.matrixOfParam p₀) (net.isSupported_matrixOfParam p₀)
      (net.mem_stableParamSet_iff.mp hp₀)
    have heq := (net.rank_sensitivityMatrix_eq_iff_exists_submatrix_det_ne_zero
      (net.matrixOfParam p₀)).mpr ⟨row, hdet₀⟩
    omega
  · push Not at hpos
    have hrank_lt : ∀ G, net.IsSupported G → IsStableMatrix G →
        (net.sensitivityMatrix G).rank < net.numUnknown := by
      intro G hG hstab
      let p := net.paramOfMatrix G
      have hpG : net.matrixOfParam p = G := net.matrixOfParam_paramOfMatrix hG
      have hp_mem : p ∈ net.stableParamSet := by simpa [hpG] using hstab
      have hne_eq : (net.sensitivityMatrix G).rank ≠ net.numUnknown := by
        rw [ne_eq, net.rank_sensitivityMatrix_eq_iff_exists_submatrix_det_ne_zero]
        rintro ⟨row, hdet⟩
        exact hdet (hpG ▸ hpos p row hp_mem)
      have hle : (net.sensitivityMatrix G).rank ≤ net.numUnknown := by
        simpa [numUnknown_def] using Matrix.rank_le_card_width (net.sensitivityMatrix G)
      exact lt_of_le_of_ne hle hne_eq
    have hnot_loc : ∀ G, net.IsSupported G → IsStableMatrix G →
        ¬ net.IsLocallyIdentifiableAt G :=
      fun G hG hstab ↦ net.not_isLocallyIdentifiableAt_of_forall_rank_lt hrank_lt hG hstab
    have hnot_glob : ∀ G, net.IsSupported G → IsStableMatrix G →
        ¬ net.IsGloballyIdentifiableAt G :=
      fun G hG hstab hglob ↦ hnot_loc G hG hstab hglob.isLocallyIdentifiableAt
    refine Or.inr ⟨⟨hrank_lt, hnot_loc, hnot_glob⟩, ?_⟩
    rintro ⟨hrank_ae, _⟩
    have hae_lt : ∀ᵐ p ∂(volume.restrict net.stableParamSet),
        (net.sensitivityMatrix (net.matrixOfParam p)).rank < net.numUnknown := by
      refine ae_restrict_of_forall_mem net.isOpen_stableParamSet.measurableSet fun p hp ↦ ?_
      exact hrank_lt (net.matrixOfParam p) (net.isSupported_matrixOfParam p)
        (net.mem_stableParamSet_iff.mp hp)
    have hfalse : ∀ᵐ p ∂(volume.restrict net.stableParamSet), False := by
      filter_upwards [hrank_ae, hae_lt] with p hp_eq hp_lt
      omega
    have hvol0 : volume net.stableParamSet = 0 := by
      simpa [ae_iff, Measure.restrict_apply_univ] using hfalse
    exact net.stableParamSet_volume_pos.ne' hvol0

/-- A network is generically locally identifiable if and only if `K(G).rank = m_∘` for almost
all stable parameters. -/
theorem isGenericallyLocallyIdentifiable_iff_ae_rank_eq :
    net.IsGenericallyLocallyIdentifiable ↔
      net.HoldsForAlmostAll (fun G ↦ (net.sensitivityMatrix G).rank = net.numUnknown) := by
  rcases net.network_local_identifiability_dichotomy with
    ⟨⟨hae_rank, hloc⟩, _⟩ | ⟨⟨hrank_lt, hnot_loc, _⟩, _⟩
  · exact iff_of_true hloc hae_rank
  · refine iff_of_false (fun hloc ↦ ?_) (fun hae_rank ↦ ?_)
    · have hae_not : ∀ᵐ p ∂(volume.restrict net.stableParamSet),
          ¬ net.IsLocallyIdentifiableAt (net.matrixOfParam p) :=
        ae_restrict_of_forall_mem net.isOpen_stableParamSet.measurableSet fun p hp ↦
          hnot_loc (net.matrixOfParam p) (net.isSupported_matrixOfParam p)
            (net.mem_stableParamSet_iff.mp hp)
      have hfalse : ∀ᵐ p ∂(volume.restrict net.stableParamSet), False := by
        filter_upwards [hloc, hae_not] with p hp hnp
        exact hnp hp
      have hvol0 : volume net.stableParamSet = 0 := by
        simpa [ae_iff, Measure.restrict_apply_univ] using hfalse
      exact net.stableParamSet_volume_pos.ne' hvol0
    · have hae_lt : ∀ᵐ p ∂(volume.restrict net.stableParamSet),
          (net.sensitivityMatrix (net.matrixOfParam p)).rank < net.numUnknown :=
        ae_restrict_of_forall_mem net.isOpen_stableParamSet.measurableSet fun p hp ↦
          hrank_lt (net.matrixOfParam p) (net.isSupported_matrixOfParam p)
            (net.mem_stableParamSet_iff.mp hp)
      have hfalse : ∀ᵐ p ∂(volume.restrict net.stableParamSet), False := by
        filter_upwards [hae_rank, hae_lt] with p hp_eq hp_lt
        omega
      have hvol0 : volume net.stableParamSet = 0 := by
        simpa [ae_iff, Measure.restrict_apply_univ] using hfalse
      exact net.stableParamSet_volume_pos.ne' hvol0

/-- A network is generically locally identifiable if and only if there exists at least one stable
supported matrix `G` with `K(G).rank = m_∘`. -/
theorem isGenericallyLocallyIdentifiable_iff_exists_rank_eq :
    net.IsGenericallyLocallyIdentifiable ↔
      ∃ G, net.IsSupported G ∧ IsStableMatrix G ∧
        (net.sensitivityMatrix G).rank = net.numUnknown := by
  rcases net.network_local_identifiability_dichotomy with
    ⟨⟨hae_rank, hloc⟩, _⟩ | ⟨⟨hrank_lt, _, _⟩, _⟩
  · refine iff_of_true hloc ?_
    have hae_mem : ∀ᵐ p ∂(volume.restrict net.stableParamSet), p ∈ net.stableParamSet :=
      ae_restrict_mem net.isOpen_stableParamSet.measurableSet
    have hae_both : ∀ᵐ p ∂(volume.restrict net.stableParamSet),
        p ∈ net.stableParamSet ∧ (net.sensitivityMatrix (net.matrixOfParam p)).rank =
          net.numUnknown := hae_mem.and hae_rank
    have hex : ∃ p, p ∈ net.stableParamSet ∧
        (net.sensitivityMatrix (net.matrixOfParam p)).rank = net.numUnknown := by
      by_contra! hno
      have hfalse : ∀ᵐ p ∂(volume.restrict net.stableParamSet), False := by
        filter_upwards [hae_both] with p ⟨hp, hrank⟩
        exact hno p hp hrank
      have hvol0 : volume net.stableParamSet = 0 := by
        simpa [ae_iff, Measure.restrict_apply_univ] using hfalse
      exact net.stableParamSet_volume_pos.ne' hvol0
    obtain ⟨p, hp, hrank⟩ := hex
    exact ⟨net.matrixOfParam p, net.isSupported_matrixOfParam p,
      net.mem_stableParamSet_iff.mp hp, hrank⟩
  · refine iff_of_false ?_ ?_
    · rw [net.isGenericallyLocallyIdentifiable_iff_ae_rank_eq]
      intro hae_rank
      have hae_lt : ∀ᵐ p ∂(volume.restrict net.stableParamSet),
          (net.sensitivityMatrix (net.matrixOfParam p)).rank < net.numUnknown :=
        ae_restrict_of_forall_mem net.isOpen_stableParamSet.measurableSet fun p hp ↦
          hrank_lt (net.matrixOfParam p) (net.isSupported_matrixOfParam p)
            (net.mem_stableParamSet_iff.mp hp)
      have hfalse : ∀ᵐ p ∂(volume.restrict net.stableParamSet), False := by
        filter_upwards [hae_rank, hae_lt] with p hp_eq hp_lt
        omega
      have hvol0 : volume net.stableParamSet = 0 := by
        simpa [ae_iff, Measure.restrict_apply_univ] using hfalse
      exact net.stableParamSet_volume_pos.ne' hvol0
    · rintro ⟨G, hG, hstab, hrank⟩
      exact (hrank_lt G hG hstab).ne hrank

/-- If `n_B * n_C < m_∘`, then no stable supported matrix is locally or globally identifiable. -/
theorem not_identifiable_of_numExcited_mul_numMeasured_lt
    (hlt : net.numExcited * net.numMeasured < net.numUnknown)
    {G : Matrix V V ℂ} (hG : net.IsSupported G) (hstab : IsStableMatrix G) :
    ¬ net.IsLocallyIdentifiableAt G ∧ ¬ net.IsGloballyIdentifiableAt G := by
  have hnot_loc : ¬ net.IsLocallyIdentifiableAt G :=
    net.not_isLocallyIdentifiableAt_of_forall_rank_lt
      (fun G' _ _ ↦ net.rank_lt_numUnknown_of_numExcited_mul_numMeasured_lt hlt
        (net.sensitivityMatrix G')) hG hstab
  exact ⟨hnot_loc, fun hglob ↦ hnot_loc hglob.isLocallyIdentifiableAt⟩

/-- If `n_B * n_C < m_∘`, then `net` is neither generically locally identifiable nor generically
globally identifiable. -/
theorem not_genericallyIdentifiable_of_numExcited_mul_numMeasured_lt
    (hlt : net.numExcited * net.numMeasured < net.numUnknown) :
    ¬ net.IsGenericallyLocallyIdentifiable ∧ ¬ net.IsGenericallyGloballyIdentifiable := by
  have hnot_loc : ¬ net.IsGenericallyLocallyIdentifiable := by
    rw [net.isGenericallyLocallyIdentifiable_iff_exists_rank_eq]
    rintro ⟨G, _, _, hrank⟩
    exact (net.rank_lt_numUnknown_of_numExcited_mul_numMeasured_lt hlt
      (net.sensitivityMatrix G)).ne hrank
  exact ⟨hnot_loc, fun hglob ↦ hnot_loc hglob.isGenericallyLocallyIdentifiable⟩

end LocalDichotomy

/-! ### 5. Equivalence of Decoupled Identifiability and the Decoupled Network -/

section DecoupledEquivalence

variable {V : Type*} [Fintype V] [DecidableEq V] (net : DynamicalNetwork V)

private theorem mem_decoupled_knownEdges_iff {e : (V ⊕ V) × (V ⊕ V)} :
    e ∈ net.decoupledNetwork.knownEdges ↔
      (∃ a ∈ net.allEdges, ((Sum.inl a.1 : V ⊕ V), (Sum.inl a.2 : V ⊕ V)) = e) ∨
      (∃ a ∈ net.allEdges, ((Sum.inr a.1 : V ⊕ V), (Sum.inr a.2 : V ⊕ V)) = e) := by
  have heq : net.decoupledNetwork.knownEdges =
      net.allEdges.map ⟨fun x : V × V ↦ (Sum.inl x.1, Sum.inl x.2), by
        rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
        simp only [Prod.mk.injEq, Sum.inl.injEq] at h
        exact Prod.ext h.1 h.2⟩ ∪
      net.allEdges.map ⟨fun x : V × V ↦ (Sum.inr x.1, Sum.inr x.2), by
        rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
        simp only [Prod.mk.injEq, Sum.inr.injEq] at h
        exact Prod.ext h.1 h.2⟩ := rfl
  rw [heq]
  simp
  rfl

private theorem mem_decoupled_unknownEdges_iff {e : (V ⊕ V) × (V ⊕ V)} :
    e ∈ net.decoupledNetwork.unknownEdges ↔
      ∃ a ∈ net.unknownEdges, ((Sum.inr a.1 : V ⊕ V), (Sum.inl a.2 : V ⊕ V)) = e := by
  have heq : net.decoupledNetwork.unknownEdges =
      net.unknownEdges.map ⟨fun x : V × V ↦ (Sum.inr x.1, Sum.inl x.2), by
        rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
        simp only [Prod.mk.injEq, Sum.inr.injEq, Sum.inl.injEq] at h
        exact Prod.ext h.1 h.2⟩ := rfl
  rw [heq]
  simp
  rfl

private theorem mem_decoupled_knownEdges_inl_inl {i j : V} :
    (Sum.inl j, Sum.inl i) ∈ net.decoupledNetwork.knownEdges ↔ (j, i) ∈ net.allEdges := by
  simp [net.mem_decoupled_knownEdges_iff]

private theorem mem_decoupled_knownEdges_inr_inr {i j : V} :
    (Sum.inr j, Sum.inr i) ∈ net.decoupledNetwork.knownEdges ↔ (j, i) ∈ net.allEdges := by
  simp [net.mem_decoupled_knownEdges_iff]

private theorem notMem_decoupled_knownEdges_inr_inl (i j : V) :
    (Sum.inr j, Sum.inl i) ∉ net.decoupledNetwork.knownEdges := by
  simp [net.mem_decoupled_knownEdges_iff]

private theorem notMem_decoupled_knownEdges_inl_inr (i j : V) :
    (Sum.inl j, Sum.inr i) ∉ net.decoupledNetwork.knownEdges := by
  simp [net.mem_decoupled_knownEdges_iff]

private theorem mem_decoupled_unknownEdges_inr_inl {i j : V} :
    (Sum.inr j, Sum.inl i) ∈ net.decoupledNetwork.unknownEdges ↔
      (j, i) ∈ net.unknownEdges := by
  simp [net.mem_decoupled_unknownEdges_iff]

private theorem notMem_decoupled_unknownEdges_inl_inl (i j : V) :
    (Sum.inl j, Sum.inl i) ∉ net.decoupledNetwork.unknownEdges := by
  simp [net.mem_decoupled_unknownEdges_iff]

private theorem notMem_decoupled_unknownEdges_inr_inr (i j : V) :
    (Sum.inr j, Sum.inr i) ∉ net.decoupledNetwork.unknownEdges := by
  simp [net.mem_decoupled_unknownEdges_iff]

private theorem notMem_decoupled_unknownEdges_inl_inr (i j : V) :
    (Sum.inl j, Sum.inr i) ∉ net.decoupledNetwork.unknownEdges := by
  simp [net.mem_decoupled_unknownEdges_iff]

private theorem notMem_decoupled_allEdges_inl_inr (i j : V) :
    (Sum.inl j, Sum.inr i) ∉ net.decoupledNetwork.allEdges := by
  rw [allEdges_def, Finset.mem_union]
  rintro (h | h)
  · exact net.notMem_decoupled_knownEdges_inl_inr i j h
  · exact net.notMem_decoupled_unknownEdges_inl_inr i j h

private theorem eq_decoupledMatrix_of_knownPart_eq {G G' G_unk : Matrix V V ℂ}
    (hG : net.IsSupported G) (hG' : net.IsSupported G') {M : Matrix (V ⊕ V) (V ⊕ V) ℂ}
    (hMsupp : net.decoupledNetwork.IsSupported M)
    (hMk : net.decoupledNetwork.knownPart M =
      net.decoupledNetwork.knownPart (decoupledMatrix G G' G_unk)) :
    let G_unk' : Matrix V V ℂ := Matrix.of fun i j ↦ M (Sum.inl i) (Sum.inr j)
    net.IsUnknownSupported G_unk' ∧ M = decoupledMatrix G G' G_unk' := by
  intro G_unk'
  refine ⟨fun i j hij ↦ ?_, ?_⟩
  · apply hMsupp (Sum.inl i) (Sum.inr j)
    rw [allEdges_def, Finset.mem_union]
    rintro (h | h)
    · exact net.notMem_decoupled_knownEdges_inr_inl i j h
    · exact hij (net.mem_decoupled_unknownEdges_inr_inl.mp h)
  · ext (i | i) (j | j)
    · have hk := congrFun (congrFun hMk (Sum.inl i)) (Sum.inl j)
      by_cases hall : (j, i) ∈ net.allEdges
      · have hmem := net.mem_decoupled_knownEdges_inl_inl.mpr hall
        simpa [knownPart_apply, decoupledMatrix_def, hmem] using hk
      · have hnot : (Sum.inl j, Sum.inl i) ∉ net.decoupledNetwork.allEdges := by
          rw [allEdges_def, Finset.mem_union]
          rintro (h | h)
          · exact hall (net.mem_decoupled_knownEdges_inl_inl.mp h)
          · exact net.notMem_decoupled_unknownEdges_inl_inl i j h
        rw [hMsupp (Sum.inl i) (Sum.inl j) hnot, decoupledMatrix_def]
        simpa using (hG i j hall).symm
    · rfl
    · have hnot := net.notMem_decoupled_allEdges_inl_inr i j
      rw [hMsupp (Sum.inr i) (Sum.inl j) hnot]
      simp [decoupledMatrix_def]
    · have hk := congrFun (congrFun hMk (Sum.inr i)) (Sum.inr j)
      by_cases hall : (j, i) ∈ net.allEdges
      · have hmem := net.mem_decoupled_knownEdges_inr_inr.mpr hall
        simpa [knownPart_apply, decoupledMatrix_def, hmem] using hk
      · have hnot : (Sum.inr j, Sum.inr i) ∉ net.decoupledNetwork.allEdges := by
          rw [allEdges_def, Finset.mem_union]
          rintro (h | h)
          · exact hall (net.mem_decoupled_knownEdges_inr_inr.mp h)
          · exact net.notMem_decoupled_unknownEdges_inr_inr i j h
        rw [hMsupp (Sum.inr i) (Sum.inr j) hnot, decoupledMatrix_def]
        simpa using (hG' i j hall).symm

private theorem knownPart_decoupledMatrix_eq {G G' G₁ G₂ : Matrix V V ℂ} :
    net.decoupledNetwork.knownPart (decoupledMatrix G G' G₁) =
      net.decoupledNetwork.knownPart (decoupledMatrix G G' G₂) := by
  ext (i | i) (j | j)
  · by_cases h : (Sum.inl j, Sum.inl i) ∈ net.decoupledNetwork.knownEdges <;>
      simp [knownPart_apply, decoupledMatrix_def, h]
  · simp [knownPart_apply, net.notMem_decoupled_knownEdges_inr_inl]
  · simp [knownPart_apply, net.notMem_decoupled_knownEdges_inl_inr]
  · by_cases h : (Sum.inr j, Sum.inr i) ∈ net.decoupledNetwork.knownEdges <;>
      simp [knownPart_apply, decoupledMatrix_def, h]

private theorem unknownPart_decoupledMatrix_eq_iff {G G' G₁ G₂ : Matrix V V ℂ}
    (h₁ : net.IsUnknownSupported G₁) (h₂ : net.IsUnknownSupported G₂) :
    net.decoupledNetwork.unknownPart (decoupledMatrix G G' G₁) =
      net.decoupledNetwork.unknownPart (decoupledMatrix G G' G₂) ↔ G₁ = G₂ := by
  constructor
  · intro heq
    ext i j
    by_cases hij : (j, i) ∈ net.unknownEdges
    · have hmem := net.mem_decoupled_unknownEdges_inr_inl.mpr hij
      have hpt := congrFun (congrFun heq (Sum.inl i)) (Sum.inr j)
      simpa [unknownPart_apply, decoupledMatrix_def, hmem] using hpt
    · rw [h₁ i j hij, h₂ i j hij]
  · rintro rfl; rfl

private theorem globalTransferMatrix_decoupledMatrix_eq_iff {G G' G₁ G₂ : Matrix V V ℂ}
    (hG : IsUnit (1 - G)) (hG' : IsUnit (1 - G')) :
    net.decoupledNetwork.globalTransferMatrix (decoupledMatrix G G' G₁) =
        net.decoupledNetwork.globalTransferMatrix (decoupledMatrix G G' G₂) ↔
      net.measurementMatrix * closedLoopMatrix G * G₁ * closedLoopMatrix G' *
          net.excitationMatrix =
        net.measurementMatrix * closedLoopMatrix G * G₂ * closedLoopMatrix G' *
          net.excitationMatrix := by
  constructor
  · intro heq
    ext c b
    have hpt := congrFun (congrFun heq ⟨Sum.inl c.1, Finset.mem_image_of_mem Sum.inl c.2⟩)
      ⟨Sum.inr b.1, Finset.mem_image_of_mem Sum.inr b.2⟩
    rwa [net.globalTransferMatrix_decoupledNetwork_apply hG hG' c b,
      net.globalTransferMatrix_decoupledNetwork_apply hG hG' c b] at hpt
  · intro heq
    ext c' b'
    have hc : ∃ c ∈ net.measuredNodes, Sum.inl c = c'.1 := by
      have hmem : c'.1 ∈ net.measuredNodes.image Sum.inl := c'.2
      simpa using hmem
    have hb : ∃ b ∈ net.excitedNodes, Sum.inr b = b'.1 := by
      have hmem : b'.1 ∈ net.excitedNodes.image Sum.inr := b'.2
      simpa using hmem
    obtain ⟨c, hc_mem, hc_eq⟩ := hc
    obtain ⟨b, hb_mem, hb_eq⟩ := hb
    have hc_sub : c' = ⟨Sum.inl c, Finset.mem_image_of_mem Sum.inl hc_mem⟩ :=
      Subtype.ext hc_eq.symm
    have hb_sub : b' = ⟨Sum.inr b, Finset.mem_image_of_mem Sum.inr hb_mem⟩ :=
      Subtype.ext hb_eq.symm
    rw [hc_sub, hb_sub, net.globalTransferMatrix_decoupledNetwork_apply hG hG' ⟨c, hc_mem⟩
      ⟨b, hb_mem⟩, net.globalTransferMatrix_decoupledNetwork_apply hG hG' ⟨c, hc_mem⟩
      ⟨b, hb_mem⟩]
    exact congrFun (congrFun heq ⟨c, hc_mem⟩) ⟨b, hb_mem⟩

/-- Pointwise equivalence between global identifiability of the `2n`-node decoupled network at
`decoupledMatrix G G' G_unk` and decoupled identifiability of `net` at `(G, G')`. -/
theorem decoupledNetwork_isGloballyIdentifiableAt_iff {G G' G_unk : Matrix V V ℂ}
    (hG : net.IsSupported G) (hG' : net.IsSupported G') (hunk : net.IsUnknownSupported G_unk)
    (hstab : IsStableMatrix G) (hstab' : IsStableMatrix G') :
    net.decoupledNetwork.IsGloballyIdentifiableAt (decoupledMatrix G G' G_unk) ↔
      net.IsDecoupledIdentifiableAt G G' := by
  have hunit : IsUnit (1 - G) := hstab.isUnit_one_sub
  have hunit' : IsUnit (1 - G') := hstab'.isUnit_one_sub
  constructor
  · intro hglob Δ hΔ hmul
    have hM_supp := net.isSupported_decoupledMatrix hG hG' (hunk.add hΔ)
    have hM_stab : IsStableMatrix (decoupledMatrix G G' (G_unk + Δ)) :=
      (isStableMatrix_decoupledMatrix_iff G G' (G_unk + Δ)).mpr ⟨hstab, hstab'⟩
    have hM_T : net.decoupledNetwork.globalTransferMatrix (decoupledMatrix G G' (G_unk + Δ)) =
        net.decoupledNetwork.globalTransferMatrix (decoupledMatrix G G' G_unk) := by
      rw [net.globalTransferMatrix_decoupledMatrix_eq_iff hunit hunit']
      simp only [Matrix.mul_add, Matrix.add_mul, hmul, add_zero]
    have hunk_eq := hglob (decoupledMatrix G G' (G_unk + Δ)) hM_supp hM_stab
      net.knownPart_decoupledMatrix_eq hM_T
    rw [net.unknownPart_decoupledMatrix_eq_iff (hunk.add hΔ) hunk] at hunk_eq
    simpa using hunk_eq
  · intro hdec M hM_supp hM_stab hMk hMT
    obtain ⟨hunk', hMeq⟩ := net.eq_decoupledMatrix_of_knownPart_eq hG hG' hM_supp hMk
    rw [hMeq] at hMT ⊢
    rw [net.globalTransferMatrix_decoupledMatrix_eq_iff hunit hunit'] at hMT
    have hΔ_supp : net.IsUnknownSupported
        ((Matrix.of fun i j ↦ M (Sum.inl i) (Sum.inr j)) - G_unk) := hunk'.sub hunk
    have hΔ_mul : net.measurementMatrix * closedLoopMatrix G *
        ((Matrix.of fun i j ↦ M (Sum.inl i) (Sum.inr j)) - G_unk) * closedLoopMatrix G' *
        net.excitationMatrix = 0 := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, hMT, sub_self]
    have hΔ_zero := hdec _ hΔ_supp hΔ_mul
    rw [net.unknownPart_decoupledMatrix_eq_iff hunk' hunk]
    exact sub_eq_zero.mp hΔ_zero

private def decoupledAllEdgesEquiv :
    (net.allEdges ⊕ net.allEdges) ⊕ net.unknownEdges ≃ net.decoupledNetwork.allEdges where
  toFun
    | Sum.inl (Sum.inl a) => ⟨(Sum.inl a.1.1, Sum.inl a.1.2),
        Finset.mem_union_left _ (net.mem_decoupled_knownEdges_inl_inl.mpr a.2)⟩
    | Sum.inl (Sum.inr a) => ⟨(Sum.inr a.1.1, Sum.inr a.1.2),
        Finset.mem_union_left _ (net.mem_decoupled_knownEdges_inr_inr.mpr a.2)⟩
    | Sum.inr u => ⟨(Sum.inr u.1.1, Sum.inl u.1.2),
        Finset.mem_union_right _ (net.mem_decoupled_unknownEdges_inr_inl.mpr u.2)⟩
  invFun b :=
    match h : b.1 with
    | (Sum.inl j, Sum.inl i) => Sum.inl (Sum.inl ⟨(j, i), by
        have hb := b.2
        rw [h, allEdges_def, Finset.mem_union] at hb
        rcases hb with hk | hu
        · exact net.mem_decoupled_knownEdges_inl_inl.mp hk
        · exact False.elim (net.notMem_decoupled_unknownEdges_inl_inl i j hu)⟩)
    | (Sum.inr j, Sum.inr i) => Sum.inl (Sum.inr ⟨(j, i), by
        have hb := b.2
        rw [h, allEdges_def, Finset.mem_union] at hb
        rcases hb with hk | hu
        · exact net.mem_decoupled_knownEdges_inr_inr.mp hk
        · exact False.elim (net.notMem_decoupled_unknownEdges_inr_inr i j hu)⟩)
    | (Sum.inr j, Sum.inl i) => Sum.inr ⟨(j, i), by
        have hb := b.2
        rw [h, allEdges_def, Finset.mem_union] at hb
        rcases hb with hk | hu
        · exact False.elim (net.notMem_decoupled_knownEdges_inr_inl i j hk)
        · exact net.mem_decoupled_unknownEdges_inr_inl.mp hu⟩
    | (Sum.inl j, Sum.inr i) => False.elim (by
        have hb := b.2
        rw [h] at hb
        exact net.notMem_decoupled_allEdges_inl_inr i j hb)
  left_inv := by
    rintro ((⟨⟨j, i⟩, ha⟩ | ⟨⟨j, i⟩, ha⟩) | ⟨⟨j, i⟩, hu⟩) <;> rfl
  right_inv := by
    rintro ⟨⟨j | j, i | i⟩, hb⟩
    · rfl
    · exact False.elim (net.notMem_decoupled_allEdges_inl_inr i j hb)
    · rfl
    · rfl

/-- Measurable equivalence splitting the edge parameters of `net.decoupledNetwork` into the
parameter triples `(p₁, p₂, x)` for the measured block, excited block, and unknown bridge edges. -/
@[no_expose] noncomputable def decoupledParamMeasurableEquiv :
    (net.allEdges → ℂ) × (net.allEdges → ℂ) × (net.unknownEdges → ℂ) ≃ᵐ
      (net.decoupledNetwork.allEdges → ℂ) :=
  let m1 : (net.allEdges → ℂ) × (net.allEdges → ℂ) ≃ᵐ
      ((net.allEdges ⊕ net.allEdges) → ℂ) :=
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : net.allEdges ⊕ net.allEdges ↦ ℂ)).symm
  let m2 : ((net.allEdges ⊕ net.allEdges) → ℂ) × (net.unknownEdges → ℂ) ≃ᵐ
      (((net.allEdges ⊕ net.allEdges) ⊕ net.unknownEdges) → ℂ) :=
    (MeasurableEquiv.sumPiEquivProdPi
      (fun _ : (net.allEdges ⊕ net.allEdges) ⊕ net.unknownEdges ↦ ℂ)).symm
  let m3 : (((net.allEdges ⊕ net.allEdges) ⊕ net.unknownEdges) → ℂ) ≃ᵐ
      (net.decoupledNetwork.allEdges → ℂ) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ ℂ) net.decoupledAllEdgesEquiv
  (MeasurableEquiv.prodAssoc.symm.trans (m1.prodCongr (MeasurableEquiv.refl _))).trans
    (m2.trans m3)

/-- The parameter decomposition `decoupledParamMeasurableEquiv` preserves Lebesgue volume on both
empty and nonempty edge sets. -/
theorem measurePreserving_decoupledParamMeasurableEquiv :
    MeasurePreserving net.decoupledParamMeasurableEquiv volume volume := by
  have hm1 : MeasurePreserving
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : net.allEdges ⊕ net.allEdges ↦ ℂ)).symm
      volume volume :=
    volume_measurePreserving_sumPiEquivProdPi_symm _
  have hm2 : MeasurePreserving
      (MeasurableEquiv.sumPiEquivProdPi
        (fun _ : (net.allEdges ⊕ net.allEdges) ⊕ net.unknownEdges ↦ ℂ)).symm
      volume volume :=
    volume_measurePreserving_sumPiEquivProdPi_symm _
  have hm3 : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ ↦ ℂ) net.decoupledAllEdgesEquiv) volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ ↦ ℂ) net.decoupledAllEdgesEquiv
  have hAssoc : MeasurePreserving (MeasurableEquiv.prodAssoc
      (α := net.allEdges → ℂ) (β := net.allEdges → ℂ) (γ := net.unknownEdges → ℂ)).symm
      volume volume := by
    refine ⟨MeasurableEquiv.prodAssoc.symm.measurable, ?_⟩
    have h := Measure.prodAssoc_prod (μ := (volume : Measure (net.allEdges → ℂ)))
      (ν := (volume : Measure (net.allEdges → ℂ)))
      (τ := (volume : Measure (net.unknownEdges → ℂ)))
    rw [show (volume : Measure ((net.allEdges → ℂ) × (net.allEdges → ℂ) ×
        (net.unknownEdges → ℂ))) = volume.prod (volume.prod volume) from rfl, ← h,
      MeasurableEquiv.map_symm_map]
    rfl
  have hm1_prod : MeasurePreserving
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ : net.allEdges ⊕ net.allEdges ↦ ℂ)).symm.prodCongr
        (MeasurableEquiv.refl (net.unknownEdges → ℂ))) volume volume :=
    hm1.prod (MeasurePreserving.id _)
  exact (hm3.comp hm2).comp (hm1_prod.comp hAssoc)

/-- Under `decoupledParamMeasurableEquiv`, `net.decoupledNetwork.matrixOfParam` matches
`decoupledMatrix (net.matrixOfParam p₁) (net.matrixOfParam p₂) (net.unknownEmbed x)`. -/
theorem matrixOfParam_decoupledParamMeasurableEquiv
    (p₁ p₂ : net.allEdges → ℂ) (x : net.unknownEdges → ℂ) :
    net.decoupledNetwork.matrixOfParam (net.decoupledParamMeasurableEquiv (p₁, p₂, x)) =
      decoupledMatrix (net.matrixOfParam p₁) (net.matrixOfParam p₂) (net.unknownEmbed x) := by
  ext (i | i) (j | j)
  · simp only [matrixOfParam_apply, decoupledMatrix_def, Matrix.fromBlocks_apply₁₁]
    by_cases h : (j, i) ∈ net.allEdges
    · have hk : (Sum.inl j, Sum.inl i) ∈ net.decoupledNetwork.knownEdges :=
        net.mem_decoupled_knownEdges_inl_inl.mpr h
      have hall : (Sum.inl j, Sum.inl i) ∈ net.decoupledNetwork.allEdges :=
        Finset.mem_union_left _ hk
      simp only [h, hall, ↓reduceDIte]
      have he : net.decoupledAllEdgesEquiv (Sum.inl (Sum.inl ⟨(j, i), h⟩)) =
          ⟨(Sum.inl j, Sum.inl i), hall⟩ := rfl
      rw [← he]
      dsimp only [decoupledParamMeasurableEquiv]
      simp only [MeasurableEquiv.coe_trans, Function.comp_apply]
      rw [MeasurableEquiv.piCongrLeft_apply_apply]
      rfl
    · have hall : (Sum.inl j, Sum.inl i) ∉ net.decoupledNetwork.allEdges := by
        rw [allEdges_def, Finset.mem_union]
        rintro (hm | hm)
        · exact h (net.mem_decoupled_knownEdges_inl_inl.mp hm)
        · exact net.notMem_decoupled_unknownEdges_inl_inl i j hm
      simp [h, hall]
  · simp only [matrixOfParam_apply, decoupledMatrix_def, Matrix.fromBlocks_apply₁₂,
      unknownEmbed_apply]
    by_cases h : (j, i) ∈ net.unknownEdges
    · have hu : (Sum.inr j, Sum.inl i) ∈ net.decoupledNetwork.unknownEdges :=
        net.mem_decoupled_unknownEdges_inr_inl.mpr h
      have hall : (Sum.inr j, Sum.inl i) ∈ net.decoupledNetwork.allEdges :=
        Finset.mem_union_right _ hu
      simp only [h, hall, ↓reduceDIte]
      have he : net.decoupledAllEdgesEquiv (Sum.inr ⟨(j, i), h⟩) =
          ⟨(Sum.inr j, Sum.inl i), hall⟩ := rfl
      rw [← he]
      dsimp only [decoupledParamMeasurableEquiv]
      simp only [MeasurableEquiv.coe_trans, Function.comp_apply]
      rw [MeasurableEquiv.piCongrLeft_apply_apply]
      rfl
    · have hall : (Sum.inr j, Sum.inl i) ∉ net.decoupledNetwork.allEdges := by
        rw [allEdges_def, Finset.mem_union]
        rintro (hm | hm)
        · exact net.notMem_decoupled_knownEdges_inr_inl i j hm
        · exact h (net.mem_decoupled_unknownEdges_inr_inl.mp hm)
      simp [h, hall]
  · simp [matrixOfParam_apply, decoupledMatrix_def, net.notMem_decoupled_allEdges_inl_inr i j]
  · simp only [matrixOfParam_apply, decoupledMatrix_def, Matrix.fromBlocks_apply₂₂]
    by_cases h : (j, i) ∈ net.allEdges
    · have hk : (Sum.inr j, Sum.inr i) ∈ net.decoupledNetwork.knownEdges :=
        net.mem_decoupled_knownEdges_inr_inr.mpr h
      have hall : (Sum.inr j, Sum.inr i) ∈ net.decoupledNetwork.allEdges :=
        Finset.mem_union_left _ hk
      simp only [h, hall, ↓reduceDIte]
      have he : net.decoupledAllEdgesEquiv (Sum.inl (Sum.inr ⟨(j, i), h⟩)) =
          ⟨(Sum.inr j, Sum.inr i), hall⟩ := rfl
      rw [← he]
      dsimp only [decoupledParamMeasurableEquiv]
      simp only [MeasurableEquiv.coe_trans, Function.comp_apply]
      rw [MeasurableEquiv.piCongrLeft_apply_apply]
      rfl
    · have hall : (Sum.inr j, Sum.inr i) ∉ net.decoupledNetwork.allEdges := by
        rw [allEdges_def, Finset.mem_union]
        rintro (hm | hm)
        · exact h (net.mem_decoupled_knownEdges_inr_inr.mp hm)
        · exact net.notMem_decoupled_unknownEdges_inr_inr i j hm
      simp [h, hall]

private theorem volume_pi_complex_univ_pos (ι : Type*) [Fintype ι] :
    (0 : ENNReal) < (volume : Measure (ι → ℂ)) Set.univ := by
  have hpi : (volume : Measure (ι → ℂ)) Set.univ = ∏ _ : ι, (volume : Measure ℂ) Set.univ := by
    rw [← Set.pi_univ (Set.univ : Set ι), volume_pi_pi]
  have hc : (volume : Measure ℂ) Set.univ ≠ 0 :=
    (isOpen_univ.measure_pos volume ⟨0, Set.mem_univ _⟩).ne'
  exact pos_iff_ne_zero.mpr (by rw [hpi, Finset.prod_ne_zero_iff]; exact fun _ _ ↦ hc)

/-- A network `net` is generically decoupled-identifiable if and only if its `2n`-node decoupled
network `net.decoupledNetwork` is generically globally identifiable. -/
theorem isGenericallyDecoupledIdentifiable_iff_decoupledNetwork :
    net.IsGenericallyDecoupledIdentifiable ↔
      net.decoupledNetwork.IsGenericallyGloballyIdentifiable := by
  rw [isGenericallyDecoupledIdentifiable_def, isGenericallyGloballyIdentifiable_def,
    holdsForAlmostAll_def,
    ae_restrict_iff' (net.isOpen_stableParamSet.prod net.isOpen_stableParamSet).measurableSet,
    ae_restrict_iff' net.decoupledNetwork.isOpen_stableParamSet.measurableSet]
  let Φ := net.decoupledParamMeasurableEquiv
  have hmp : MeasurePreserving Φ volume volume :=
    net.measurePreserving_decoupledParamMeasurableEquiv
  have hpull :
      (∀ᵐ q ∂volume, q ∈ net.decoupledNetwork.stableParamSet →
        net.decoupledNetwork.IsGloballyIdentifiableAt (net.decoupledNetwork.matrixOfParam q)) ↔
      (∀ᵐ z ∂volume, Φ z ∈ net.decoupledNetwork.stableParamSet →
        net.decoupledNetwork.IsGloballyIdentifiableAt
          (net.decoupledNetwork.matrixOfParam (Φ z))) := by
    simp only [ae_iff]
    have hpre : Φ ⁻¹' {q | ¬ (q ∈ net.decoupledNetwork.stableParamSet →
        net.decoupledNetwork.IsGloballyIdentifiableAt
          (net.decoupledNetwork.matrixOfParam q))} =
        {z | ¬ (Φ z ∈ net.decoupledNetwork.stableParamSet →
          net.decoupledNetwork.IsGloballyIdentifiableAt
            (net.decoupledNetwork.matrixOfParam (Φ z)))} := rfl
    rw [← hpre, ← Φ.map_apply, hmp.map_eq]
  rw [hpull]
  have hpoint :
      (∀ᵐ z : (net.allEdges → ℂ) × (net.allEdges → ℂ) × (net.unknownEdges → ℂ) ∂volume,
        Φ z ∈ net.decoupledNetwork.stableParamSet →
        net.decoupledNetwork.IsGloballyIdentifiableAt (net.decoupledNetwork.matrixOfParam (Φ z))) ↔
      ∀ᵐ z : (net.allEdges → ℂ) × (net.allEdges → ℂ) × (net.unknownEdges → ℂ) ∂volume,
        (z.1, z.2.1) ∈ net.stableParamSet ×ˢ net.stableParamSet →
        net.IsDecoupledIdentifiableAt (net.matrixOfParam z.1) (net.matrixOfParam z.2.1) := by
    refine eventually_congr (Eventually.of_forall ?_)
    rintro ⟨p₁, p₂, x⟩
    have hmat : net.decoupledNetwork.matrixOfParam (Φ (p₁, p₂, x)) =
        decoupledMatrix (net.matrixOfParam p₁) (net.matrixOfParam p₂) (net.unknownEmbed x) :=
      net.matrixOfParam_decoupledParamMeasurableEquiv p₁ p₂ x
    have hmem : Φ (p₁, p₂, x) ∈ net.decoupledNetwork.stableParamSet ↔
        (p₁, p₂) ∈ net.stableParamSet ×ˢ net.stableParamSet := by
      simp only [mem_stableParamSet_iff, hmat, isStableMatrix_decoupledMatrix_iff, mem_prod]
    rw [hmem]
    refine imp_congr_right fun ⟨hp₁, hp₂⟩ ↦ ?_
    rw [hmat]
    exact net.decoupledNetwork_isGloballyIdentifiableAt_iff
      (net.isSupported_matrixOfParam p₁) (net.isSupported_matrixOfParam p₂)
      (net.isUnknownSupported_unknownEmbed x)
      (net.mem_stableParamSet_iff.mp hp₁) (net.mem_stableParamSet_iff.mp hp₂)
  rw [hpoint]
  let A := MeasurableEquiv.prodAssoc
    (α := net.allEdges → ℂ) (β := net.allEdges → ℂ) (γ := net.unknownEdges → ℂ)
  have hA_map : Measure.map A volume = volume := Measure.prodAssoc_prod
  have hassoc :
      (∀ᵐ z : (net.allEdges → ℂ) × (net.allEdges → ℂ) × (net.unknownEdges → ℂ) ∂volume,
        (z.1, z.2.1) ∈ net.stableParamSet ×ˢ net.stableParamSet →
        net.IsDecoupledIdentifiableAt (net.matrixOfParam z.1) (net.matrixOfParam z.2.1)) ↔
      (∀ᵐ w : ((net.allEdges → ℂ) × (net.allEdges → ℂ)) × (net.unknownEdges → ℂ) ∂volume,
        w.1 ∈ net.stableParamSet ×ˢ net.stableParamSet →
        net.IsDecoupledIdentifiableAt (net.matrixOfParam w.1.1) (net.matrixOfParam w.1.2)) := by
    simp only [ae_iff]
    have hpre : A ⁻¹' {z | ¬ ((z.1, z.2.1) ∈ net.stableParamSet ×ˢ net.stableParamSet →
        net.IsDecoupledIdentifiableAt (net.matrixOfParam z.1) (net.matrixOfParam z.2.1))} =
        {w | ¬ (w.1 ∈ net.stableParamSet ×ˢ net.stableParamSet →
          net.IsDecoupledIdentifiableAt (net.matrixOfParam w.1.1) (net.matrixOfParam w.1.2))} :=
      rfl
    rw [← hpre, ← A.map_apply, hA_map]
  rw [hassoc]
  symm
  simp only [ae_iff]
  let S : Set ((net.allEdges → ℂ) × (net.allEdges → ℂ)) :=
    {pq | ¬ (pq ∈ net.stableParamSet ×ˢ net.stableParamSet →
      net.IsDecoupledIdentifiableAt (net.matrixOfParam pq.1) (net.matrixOfParam pq.2))}
  have hset : {w : ((net.allEdges → ℂ) × (net.allEdges → ℂ)) × (net.unknownEdges → ℂ) |
      ¬ (w.1 ∈ net.stableParamSet ×ˢ net.stableParamSet →
        net.IsDecoupledIdentifiableAt (net.matrixOfParam w.1.1) (net.matrixOfParam w.1.2))} =
      S ×ˢ Set.univ := by
    ext ⟨pq, x⟩
    simp [S]
  rw [hset, Measure.volume_eq_prod, Measure.prod_prod]
  have hpos : (volume : Measure (net.unknownEdges → ℂ)) Set.univ ≠ 0 :=
    (volume_pi_complex_univ_pos net.unknownEdges).ne'
  rw [mul_eq_zero, or_iff_left hpos]

end DecoupledEquivalence

/-! ### 6. Product Analytic Genericity, Decoupled Dichotomy, and Proposition 2.2 -/

section DecoupledNecessity

variable {V : Type*} [Fintype V] [DecidableEq V] (net : DynamicalNetwork V)

private theorem volume_zero_locus_eq_zero_of_analyticOnNhd_prod
    {f : (net.allEdges → ℂ) × (net.allEdges → ℂ) → ℂ}
    (hf : AnalyticOnNhd ℂ f (net.stableParamSet ×ˢ net.stableParamSet))
    (hne : ∃ pq₀ ∈ net.stableParamSet ×ˢ net.stableParamSet, f pq₀ ≠ 0) :
    volume {pq ∈ net.stableParamSet ×ˢ net.stableParamSet | f pq = 0} = 0 := by
  let k := Fintype.card net.allEdges
  let e₀ : Fin k ≃ net.allEdges := (Fintype.equivFin net.allEdges).symm
  let e : Fin (k + k) ≃ net.allEdges ⊕ net.allEdges :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr e₀ e₀)
  let Φm : (net.allEdges → ℂ) × (net.allEdges → ℂ) ≃ᵐ (Fin (k + k) → ℂ) :=
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : net.allEdges ⊕ net.allEdges ↦ ℂ)).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ ↦ ℂ) e).symm
  let ΦL : (Fin (k + k) → ℂ) ≃ₗ[ℂ] (net.allEdges → ℂ) × (net.allEdges → ℂ) :=
    { toFun := fun z ↦ (fun a ↦ z (e.symm (Sum.inl a)), fun b ↦ z (e.symm (Sum.inr b)))
      invFun := fun pq i ↦ Sum.elim pq.1 pq.2 (e i)
      left_inv := fun z ↦ by
        ext i
        cases h : e i with
        | inl a =>
          have h' : e.symm (Sum.inl a) = i := e.symm_apply_eq.mpr h.symm
          simp [h, h']
        | inr b =>
          have h' : e.symm (Sum.inr b) = i := e.symm_apply_eq.mpr h.symm
          simp [h, h']
      right_inv := fun ⟨p, q⟩ ↦ by ext a <;> simp
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let Φ : (Fin (k + k) → ℂ) ≃L[ℂ] (net.allEdges → ℂ) × (net.allEdges → ℂ) :=
    ΦL.toContinuousLinearEquiv
  have hΦ_eq : ∀ pq, Φm pq = Φ.symm pq := by
    rintro ⟨p, q⟩
    ext i
    change (Equiv.piCongrLeft (fun _ ↦ ℂ) e).symm
      ((MeasurableEquiv.sumPiEquivProdPi _).symm (p, q)) i = Sum.elim p q (e i)
    rw [Equiv.piCongrLeft_symm_apply]
    cases e i <;> rfl
  have hmp1 : MeasurePreserving
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : net.allEdges ⊕ net.allEdges ↦ ℂ)).symm
      volume volume :=
    volume_measurePreserving_sumPiEquivProdPi_symm _
  have hmp2 : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : net.allEdges ⊕ net.allEdges ↦ ℂ) e).symm
      volume volume :=
    (volume_measurePreserving_piCongrLeft (fun _ ↦ ℂ) e).symm
  have hmp : MeasurePreserving Φm volume volume := hmp2.comp hmp1
  let U' : Set (Fin (k + k) → ℂ) := Φ ⁻¹' (net.stableParamSet ×ˢ net.stableParamSet)
  have hU'o : IsOpen U' :=
    (net.isOpen_stableParamSet.prod net.isOpen_stableParamSet).preimage Φ.continuous
  have hU'conn : IsPreconnected U' :=
    Φ.toHomeomorph.isPreconnected_preimage.mpr
      (net.isPreconnected_stableParamSet.prod net.isPreconnected_stableParamSet)
  have hf' : AnalyticOnNhd ℂ (f ∘ Φ) U' := fun z hz ↦ (hf (Φ z) hz).comp (Φ.analyticAt z)
  obtain ⟨pq₀, hpq₀, hfpq₀⟩ := hne
  have hne' : ∃ z₀ ∈ U', (f ∘ Φ) z₀ ≠ 0 :=
    ⟨Φ.symm pq₀, by simpa [U'] using hpq₀, by simpa using hfpq₀⟩
  have hvol' : volume {z ∈ U' | (f ∘ Φ) z = 0} = 0 :=
    PaperLib.Geometry.Complex.Analytic.AnalyticOnNhd.volume_setOf_eq_zero hU'o hU'conn hf' hne'
  have himg : Φm ⁻¹' {z ∈ U' | (f ∘ Φ) z = 0} =
      {pq ∈ net.stableParamSet ×ˢ net.stableParamSet | f pq = 0} := by
    ext pq
    simp [U', hΦ_eq pq]
  rw [← himg, hmp.measure_preimage_emb Φm.measurableEmbedding, hvol']

/-- **Product analytic genericity dichotomy**: any holomorphic function on
`net.stableParamSet ×ˢ net.stableParamSet` either vanishes on a set of Lebesgue measure zero or
vanishes identically on `net.stableParamSet ×ˢ net.stableParamSet`, and never both. -/
theorem analytic_genericity_dichotomy_prod
    {f : (net.allEdges → ℂ) × (net.allEdges → ℂ) → ℂ}
    (hf : AnalyticOnNhd ℂ f (net.stableParamSet ×ˢ net.stableParamSet)) :
    Xor
      ((∃ pq ∈ net.stableParamSet ×ˢ net.stableParamSet, f pq ≠ 0) ∧
        volume {pq ∈ net.stableParamSet ×ˢ net.stableParamSet | f pq = 0} = 0 ∧
        ∀ᵐ pq ∂(volume.restrict (net.stableParamSet ×ˢ net.stableParamSet)), f pq ≠ 0)
      (∀ pq ∈ net.stableParamSet ×ˢ net.stableParamSet, f pq = 0) := by
  by_cases hne : ∃ pq ∈ net.stableParamSet ×ˢ net.stableParamSet, f pq ≠ 0
  · have hnull := net.volume_zero_locus_eq_zero_of_analyticOnNhd_prod hf hne
    refine Or.inl ⟨⟨hne, hnull, ?_⟩, ?_⟩
    · rw [ae_restrict_iff' (net.isOpen_stableParamSet.prod net.isOpen_stableParamSet).measurableSet]
      filter_upwards [compl_mem_ae_iff.mpr hnull] with pq hpq hmem hfpq
      exact hpq ⟨hmem, hfpq⟩
    · intro hall
      obtain ⟨pq, hpq, hfpq⟩ := hne
      exact hfpq (hall pq hpq)
  · push Not at hne
    refine Or.inr ⟨hne, ?_⟩
    rintro ⟨⟨pq, hpq, hfpq⟩, _⟩
    exact hfpq (hne pq hpq)

private theorem stableParamSet_prod_volume_pos :
    (0 : ENNReal) < volume (net.stableParamSet ×ˢ net.stableParamSet) := by
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  exact pos_iff_ne_zero.mpr
    (mul_ne_zero net.stableParamSet_volume_pos.ne' net.stableParamSet_volume_pos.ne')

/-- **Decoupled identifiability dichotomy**: either `K_bili(G, G')` has full column rank `m_∘`
and `net` is decoupled-identifiable for almost all pairs `(G, G')` of stable parameter matrices,
or `K_bili(G, G')` has rank `< m_∘` and `net` is not decoupled-identifiable at any stable
supported pair `(G, G')`. -/
theorem decoupled_identifiability_dichotomy :
    Xor
      ((∀ᵐ pq ∂(volume.restrict (net.stableParamSet ×ˢ net.stableParamSet)),
          (net.decoupledSensitivityMatrix (net.matrixOfParam pq.1)
            (net.matrixOfParam pq.2)).rank = net.numUnknown) ∧
        net.IsGenericallyDecoupledIdentifiable)
      ((∀ G G', net.IsSupported G → net.IsSupported G' →
          IsStableMatrix G → IsStableMatrix G' →
          (net.decoupledSensitivityMatrix G G').rank < net.numUnknown) ∧
        (∀ G G', net.IsSupported G → net.IsSupported G' →
          IsStableMatrix G → IsStableMatrix G' →
          ¬ net.IsDecoupledIdentifiableAt G G')) := by
  by_cases hpos :
      ∃ (pq₀ : (net.allEdges → ℂ) × (net.allEdges → ℂ))
        (row : net.unknownEdges ↪ net.excitedNodes × net.measuredNodes),
        pq₀ ∈ net.stableParamSet ×ˢ net.stableParamSet ∧
          ((net.decoupledSensitivityMatrix (net.matrixOfParam pq₀.1)
            (net.matrixOfParam pq₀.2)).submatrix row id).det ≠ 0
  · obtain ⟨pq₀, row, hpq₀, hdet₀⟩ := hpos
    have hdic := net.analytic_genericity_dichotomy_prod
      (net.analyticOnNhd_det_submatrix_decoupledSensitivityMatrix row)
    have hae_det : ∀ᵐ pq ∂(volume.restrict (net.stableParamSet ×ˢ net.stableParamSet)),
        ((net.decoupledSensitivityMatrix (net.matrixOfParam pq.1)
          (net.matrixOfParam pq.2)).submatrix row id).det ≠ 0 := by
      rcases hdic with ⟨⟨_, _, hae⟩, _⟩ | ⟨hall, _⟩
      · exact hae
      · exact (hdet₀ (hall pq₀ hpq₀)).elim
    have hae_rank : ∀ᵐ pq ∂(volume.restrict (net.stableParamSet ×ˢ net.stableParamSet)),
        (net.decoupledSensitivityMatrix (net.matrixOfParam pq.1)
          (net.matrixOfParam pq.2)).rank = net.numUnknown :=
      hae_det.mono fun pq hpq ↦
        (net.rank_eq_numUnknown_iff_exists_submatrix_det_ne_zero _).mpr ⟨row, hpq⟩
    have hae_dec : net.IsGenericallyDecoupledIdentifiable :=
      hae_rank.mono fun pq hpq ↦ (net.isDecoupledIdentifiableAt_iff_rank_eq _ _).mpr hpq
    refine Or.inl ⟨⟨hae_rank, hae_dec⟩, ?_⟩
    rintro ⟨hrank_lt, _⟩
    have hlt := hrank_lt (net.matrixOfParam pq₀.1) (net.matrixOfParam pq₀.2)
      (net.isSupported_matrixOfParam pq₀.1) (net.isSupported_matrixOfParam pq₀.2)
      (net.mem_stableParamSet_iff.mp hpq₀.1) (net.mem_stableParamSet_iff.mp hpq₀.2)
    have heq := (net.rank_eq_numUnknown_iff_exists_submatrix_det_ne_zero
      (net.decoupledSensitivityMatrix (net.matrixOfParam pq₀.1)
        (net.matrixOfParam pq₀.2))).mpr ⟨row, hdet₀⟩
    omega
  · push Not at hpos
    have hrank_lt : ∀ G G', net.IsSupported G → net.IsSupported G' →
        IsStableMatrix G → IsStableMatrix G' →
        (net.decoupledSensitivityMatrix G G').rank < net.numUnknown := by
      intro G G' hG hG' hstab hstab'
      let p := net.paramOfMatrix G
      let q := net.paramOfMatrix G'
      have hpG : net.matrixOfParam p = G := net.matrixOfParam_paramOfMatrix hG
      have hqG : net.matrixOfParam q = G' := net.matrixOfParam_paramOfMatrix hG'
      have hpq : (p, q) ∈ net.stableParamSet ×ˢ net.stableParamSet :=
        ⟨by simpa [hpG] using hstab, by simpa [hqG] using hstab'⟩
      have hne_eq : (net.decoupledSensitivityMatrix G G').rank ≠ net.numUnknown := by
        rw [ne_eq, net.rank_eq_numUnknown_iff_exists_submatrix_det_ne_zero]
        rintro ⟨row, hdet⟩
        exact hdet (hpG ▸ hqG ▸ hpos (p, q) row hpq)
      have hle : (net.decoupledSensitivityMatrix G G').rank ≤ net.numUnknown := by
        simpa [numUnknown_def] using
          Matrix.rank_le_card_width (net.decoupledSensitivityMatrix G G')
      exact lt_of_le_of_ne hle hne_eq
    have hnot_dec : ∀ G G', net.IsSupported G → net.IsSupported G' →
        IsStableMatrix G → IsStableMatrix G' →
        ¬ net.IsDecoupledIdentifiableAt G G' := by
      intro G G' hG hG' hstab hstab' hdec
      rw [net.isDecoupledIdentifiableAt_iff_rank_eq] at hdec
      exact (hrank_lt G G' hG hG' hstab hstab').ne hdec
    refine Or.inr ⟨⟨hrank_lt, hnot_dec⟩, ?_⟩
    rintro ⟨hae_rank, _⟩
    have hae_lt : ∀ᵐ pq ∂(volume.restrict (net.stableParamSet ×ˢ net.stableParamSet)),
        (net.decoupledSensitivityMatrix (net.matrixOfParam pq.1)
          (net.matrixOfParam pq.2)).rank < net.numUnknown :=
      ae_restrict_of_forall_mem
        (net.isOpen_stableParamSet.prod net.isOpen_stableParamSet).measurableSet
        fun pq hpq ↦ hrank_lt (net.matrixOfParam pq.1) (net.matrixOfParam pq.2)
          (net.isSupported_matrixOfParam pq.1) (net.isSupported_matrixOfParam pq.2)
          (net.mem_stableParamSet_iff.mp hpq.1) (net.mem_stableParamSet_iff.mp hpq.2)
    have hfalse : ∀ᵐ pq ∂(volume.restrict (net.stableParamSet ×ˢ net.stableParamSet)), False := by
      filter_upwards [hae_rank, hae_lt] with pq hp_eq hp_lt
      omega
    have hvol0 : volume (net.stableParamSet ×ˢ net.stableParamSet) = 0 := by
      simpa [ae_iff, Measure.restrict_apply_univ] using hfalse
    exact net.stableParamSet_prod_volume_pos.ne' hvol0

/-- A network is generically decoupled-identifiable if and only if `K_bili(G, G').rank = m_∘`
for almost all stable parameter pairs `(G, G')`. -/
theorem isGenericallyDecoupledIdentifiable_iff_ae_rank_eq :
    net.IsGenericallyDecoupledIdentifiable ↔
      ∀ᵐ pq ∂(volume.restrict (net.stableParamSet ×ˢ net.stableParamSet)),
        (net.decoupledSensitivityMatrix (net.matrixOfParam pq.1)
          (net.matrixOfParam pq.2)).rank = net.numUnknown := by
  refine ⟨fun hdec ↦ hdec.mono fun pq hpq ↦ ?_, fun hae ↦ hae.mono fun pq hpq ↦ ?_⟩
  · exact (net.isDecoupledIdentifiableAt_iff_rank_eq _ _).mp hpq
  · exact (net.isDecoupledIdentifiableAt_iff_rank_eq _ _).mpr hpq

/-- A network is generically decoupled-identifiable if and only if there exists at least one pair
`(G, G')` of stable supported matrices with `K_bili(G, G').rank = m_∘`. -/
theorem isGenericallyDecoupledIdentifiable_iff_exists_rank_eq :
    net.IsGenericallyDecoupledIdentifiable ↔
      ∃ G G', net.IsSupported G ∧ net.IsSupported G' ∧ IsStableMatrix G ∧ IsStableMatrix G' ∧
        (net.decoupledSensitivityMatrix G G').rank = net.numUnknown := by
  rcases net.decoupled_identifiability_dichotomy with
    ⟨⟨hae_rank, hdec⟩, _⟩ | ⟨⟨hrank_lt, _⟩, _⟩
  · refine iff_of_true hdec ?_
    have hae_mem :
        ∀ᵐ pq ∂(volume.restrict (net.stableParamSet ×ˢ net.stableParamSet)),
          pq ∈ net.stableParamSet ×ˢ net.stableParamSet :=
      ae_restrict_mem (net.isOpen_stableParamSet.prod net.isOpen_stableParamSet).measurableSet
    have hae_both : ∀ᵐ pq ∂(volume.restrict (net.stableParamSet ×ˢ net.stableParamSet)),
        pq ∈ net.stableParamSet ×ˢ net.stableParamSet ∧
          (net.decoupledSensitivityMatrix (net.matrixOfParam pq.1)
            (net.matrixOfParam pq.2)).rank = net.numUnknown := hae_mem.and hae_rank
    have hex : ∃ pq, pq ∈ net.stableParamSet ×ˢ net.stableParamSet ∧
        (net.decoupledSensitivityMatrix (net.matrixOfParam pq.1)
          (net.matrixOfParam pq.2)).rank = net.numUnknown := by
      by_contra! hno
      have hfalse : ∀ᵐ pq ∂(volume.restrict (net.stableParamSet ×ˢ net.stableParamSet)),
          False := by
        filter_upwards [hae_both] with pq ⟨hpq, hrank⟩
        exact hno pq hpq hrank
      have hvol0 : volume (net.stableParamSet ×ˢ net.stableParamSet) = 0 := by
        simpa [ae_iff, Measure.restrict_apply_univ] using hfalse
      exact net.stableParamSet_prod_volume_pos.ne' hvol0
    obtain ⟨⟨p, q⟩, ⟨hp, hq⟩, hrank⟩ := hex
    exact ⟨net.matrixOfParam p, net.matrixOfParam q,
      net.isSupported_matrixOfParam p, net.isSupported_matrixOfParam q,
      net.mem_stableParamSet_iff.mp hp, net.mem_stableParamSet_iff.mp hq, hrank⟩
  · refine iff_of_false ?_ ?_
    · rw [net.isGenericallyDecoupledIdentifiable_iff_ae_rank_eq]
      intro hae_rank
      have hae_lt : ∀ᵐ pq ∂(volume.restrict (net.stableParamSet ×ˢ net.stableParamSet)),
          (net.decoupledSensitivityMatrix (net.matrixOfParam pq.1)
            (net.matrixOfParam pq.2)).rank < net.numUnknown :=
        ae_restrict_of_forall_mem
          (net.isOpen_stableParamSet.prod net.isOpen_stableParamSet).measurableSet
          fun pq hpq ↦ hrank_lt (net.matrixOfParam pq.1) (net.matrixOfParam pq.2)
            (net.isSupported_matrixOfParam pq.1) (net.isSupported_matrixOfParam pq.2)
            (net.mem_stableParamSet_iff.mp hpq.1) (net.mem_stableParamSet_iff.mp hpq.2)
      have hfalse : ∀ᵐ pq ∂(volume.restrict (net.stableParamSet ×ˢ net.stableParamSet)),
          False := by
        filter_upwards [hae_rank, hae_lt] with pq hp_eq hp_lt
        omega
      have hvol0 : volume (net.stableParamSet ×ˢ net.stableParamSet) = 0 := by
        simpa [ae_iff, Measure.restrict_apply_univ] using hfalse
      exact net.stableParamSet_prod_volume_pos.ne' hvol0
    · rintro ⟨G, G', hG, hG', hstab, hstab', hrank⟩
      exact (hrank_lt G G' hG hG' hstab hstab').ne hrank

/-- Generic local identifiability implies generic decoupled identifiability. -/
theorem IsGenericallyLocallyIdentifiable.isGenericallyDecoupledIdentifiable
    {net : DynamicalNetwork V} (h : net.IsGenericallyLocallyIdentifiable) :
    net.IsGenericallyDecoupledIdentifiable := by
  obtain ⟨G, hG, hstab, hrank⟩ :=
    net.isGenericallyLocallyIdentifiable_iff_exists_rank_eq.mp h
  rw [net.isGenericallyDecoupledIdentifiable_iff_exists_rank_eq]
  exact ⟨G, G, hG, hG, hstab, hstab, by simpa using hrank⟩

/-- Generic global identifiability implies generic decoupled identifiability. -/
theorem IsGenericallyGloballyIdentifiable.isGenericallyDecoupledIdentifiable
    {net : DynamicalNetwork V} (h : net.IsGenericallyGloballyIdentifiable) :
    net.IsGenericallyDecoupledIdentifiable :=
  h.isGenericallyLocallyIdentifiable.isGenericallyDecoupledIdentifiable

end DecoupledNecessity

end DynamicalNetwork

/-! ### 7. Non-Vacuity Witnesses -/

section NonVacuity

/-- Minimal 2-node identifiable network `0 → 1` with `B = {0}`, `C = {1}`, `E^• = ∅`, and
`E^∘ = {(0, 1)}`. -/
def minimalIdentifiableNetwork : DynamicalNetwork (Fin 2) where
  knownEdges := ∅
  unknownEdges := {(0, 1)}
  disjoint_edges := Finset.disjoint_empty_left _
  excitedNodes := {0}
  measuredNodes := {1}

/-- The minimal 2-node network `0 → 1` is globally identifiable at the zero matrix. -/
theorem minimalIdentifiableNetwork_isGloballyIdentifiableAt_zero :
    minimalIdentifiableNetwork.IsGloballyIdentifiableAt 0 := by
  intro G' hG' _ _ hT
  have h00 : G' 0 0 = 0 :=
    hG' 0 0 (by simp [minimalIdentifiableNetwork, DynamicalNetwork.allEdges_def])
  have h01 : G' 0 1 = 0 :=
    hG' 0 1 (by simp [minimalIdentifiableNetwork, DynamicalNetwork.allEdges_def])
  have h11 : G' 1 1 = 0 :=
    hG' 1 1 (by simp [minimalIdentifiableNetwork, DynamicalNetwork.allEdges_def])
  let invM : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j : Fin 2 ↦
      if i = j then (1 : ℂ) else if i = 1 ∧ j = 0 then G' 1 0 else 0
  have hinv' : closedLoopMatrix G' = invM := by
    rw [closedLoopMatrix_def]
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [invM, Matrix.mul_apply, Fin.sum_univ_two, h00, h01, h11]
  have hTpt := congrFun (congrFun hT ⟨1, by simp [minimalIdentifiableNetwork]⟩)
    ⟨0, by simp [minimalIdentifiableNetwork]⟩
  have hG10 : G' 1 0 = 0 := by
    simpa [DynamicalNetwork.globalTransferMatrix_def, Matrix.mul_apply, Fin.sum_univ_two,
      DynamicalNetwork.measurementMatrix_apply, DynamicalNetwork.excitationMatrix_apply,
      hinv', invM, closedLoopMatrix_zero] using hTpt
  ext i j
  fin_cases i <;> fin_cases j <;> simp [DynamicalNetwork.unknownPart_apply, h00, h01, h11, hG10]

/-- The minimal 2-node network `0 → 1` is generically locally identifiable, generically
decoupled-identifiable, and its decoupled network is generically globally identifiable. -/
theorem minimalIdentifiableNetwork_identifiable :
    minimalIdentifiableNetwork.IsGenericallyLocallyIdentifiable ∧
      minimalIdentifiableNetwork.IsGenericallyDecoupledIdentifiable ∧
      minimalIdentifiableNetwork.decoupledNetwork.IsGenericallyGloballyIdentifiable := by
  have hloc : minimalIdentifiableNetwork.IsGenericallyLocallyIdentifiable := by
    rw [minimalIdentifiableNetwork.isGenericallyLocallyIdentifiable_iff_exists_rank_eq]
    refine ⟨0, DynamicalNetwork.IsSupported.zero _, isStableMatrix_zero, ?_⟩
    rw [minimalIdentifiableNetwork.rank_sensitivityMatrix_eq_iff_exists_submatrix_det_ne_zero]
    let e : minimalIdentifiableNetwork.unknownEdges ↪
        minimalIdentifiableNetwork.excitedNodes × minimalIdentifiableNetwork.measuredNodes :=
      ⟨fun _ ↦ (⟨0, by simp [minimalIdentifiableNetwork]⟩,
          ⟨1, by simp [minimalIdentifiableNetwork]⟩),
        fun a b _ ↦ by
          ext : 1
          have ha : a.1 = (0, 1) := by simpa [minimalIdentifiableNetwork] using a.2
          have hb : b.1 = (0, 1) := by simpa [minimalIdentifiableNetwork] using b.2
          exact ha.trans hb.symm⟩
    refine ⟨e, ?_⟩
    have _ : Unique minimalIdentifiableNetwork.unknownEdges :=
      ⟨⟨⟨(0, 1), by simp [minimalIdentifiableNetwork]⟩⟩, fun a ↦ by
        ext : 1
        simpa [minimalIdentifiableNetwork] using a.2⟩
    rw [Matrix.det_unique, Matrix.submatrix_apply, id_eq,
      DynamicalNetwork.sensitivityMatrix_apply]
    have hdef : (default : minimalIdentifiableNetwork.unknownEdges).1 = (0, 1) :=
      Finset.mem_singleton.mp (default : minimalIdentifiableNetwork.unknownEdges).2
    have he1 : (e default).1.1 = 0 := rfl
    have he2 : (e default).2.1 = 1 := rfl
    rw [hdef, closedLoopMatrix_zero, he1, he2]
    norm_num
  have hdec := hloc.isGenericallyDecoupledIdentifiable
  exact ⟨hloc, hdec,
    minimalIdentifiableNetwork.isGenericallyDecoupledIdentifiable_iff_decoupledNetwork.mp hdec⟩

/-- Minimal non-identifiable 2-node network with `m_∘ = 2 > 1 = n_B * n_C`. -/
def minimalOverUnknownNetwork : DynamicalNetwork (Fin 2) where
  knownEdges := ∅
  unknownEdges := {(0, 1), (1, 0)}
  disjoint_edges := Finset.disjoint_empty_left _
  excitedNodes := {0}
  measuredNodes := {1}

/-- The over-unknown 2-node network with `n_B * n_C < m_∘` is nowhere locally or globally
identifiable, and neither generically locally nor generically globally identifiable. -/
theorem minimalOverUnknownNetwork_not_identifiable :
    ¬ minimalOverUnknownNetwork.IsLocallyIdentifiableAt 0 ∧
      ¬ minimalOverUnknownNetwork.IsGloballyIdentifiableAt 0 ∧
      ¬ minimalOverUnknownNetwork.IsGenericallyLocallyIdentifiable ∧
      ¬ minimalOverUnknownNetwork.IsGenericallyGloballyIdentifiable := by
  have hlt : minimalOverUnknownNetwork.numExcited * minimalOverUnknownNetwork.numMeasured <
      minimalOverUnknownNetwork.numUnknown := by
    simp [minimalOverUnknownNetwork, DynamicalNetwork.numExcited_def,
      DynamicalNetwork.numMeasured_def, DynamicalNetwork.numUnknown_def]
  have h0 := minimalOverUnknownNetwork.not_identifiable_of_numExcited_mul_numMeasured_lt hlt
    (DynamicalNetwork.IsSupported.zero _) isStableMatrix_zero
  have hgen :=
    minimalOverUnknownNetwork.not_genericallyIdentifiable_of_numExcited_mul_numMeasured_lt hlt
  exact ⟨h0.1, h0.2, hgen.1, hgen.2⟩

end NonVacuity

end Papers.arxiv_2309_14892
