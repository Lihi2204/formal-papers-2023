module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laszlo E. Szabo, Marton Gomori, Zalan
   Gyenis, "Questionable and Unquestionable in Quantum Mechanics", arXiv:2309.01928 (v1),
   https://arxiv.org/abs/2309.01928v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_01928.MaxEntropyDynamics
public import Papers.arxiv_2309_01928.QuantumRepresentation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Quantum Dynamics on the Positive Unit-Sphere Orthant (`arXiv:2309.01928v1`)

This module formalizes Section 7 (*Representation of Dynamics*) of László E. Szabó, Márton Gömöri,
and Zalán Gyenis, *Questionable and Unquestionable in Quantum Mechanics* (`arXiv:2309.01928v1`):

1. **Positive unit-sphere orthant and coordinate homeomorphism $O : \Lambda \to \mathcal{O}$**:
   `positiveUnitOrthant`, `orthantMap`, `orthantMapInv`, `orthantMap_bijOn` (backed by
   `probSimplex`), `continuous_orthantMap`, `continuous_orthantMapInv`.
2. **Operational choice-basis bridge**:
   `choiceBasisVec`, `norm_choiceBasisVec`, `inner_choiceBasisVec_of_ne`,
   `orthantMap_eq_sum_choiceBasisVec`, `quantumTrace_choiceBasisVec_outcomeSubspace`,
   `quantumTrace_orthantMap_outcomeSubspace`, `quantumTrace_orthantMap_biInf_outcomeSubspace`.
3. **Orthant state manifold $\mathcal{O}_\sigma = O(\Lambda_\sigma)$ and lifted dynamics $G_t$**:
   `orthantManifold`, `orthantManifold_subset_positiveUnitOrthant`,
   `orthantMap_maxEntropySection_eq_unitVec_quantumTrace`, `orthantFlow`, and
   `orthantOneParamGroup` ($G_t = O \circ \sigma \circ F_t \circ D \circ O^{-1}$), plus the
   Moving Disk specialization `movingDiskOrthantManifold`, `movingDiskOrthantFlow`, and
   `movingDiskOrthantOneParamGroup`.

## Formalization Notes

None in Section 7; note that `orthantMap_maxEntropySection_eq_unitVec_quantumTrace` operates on
$\nu^*(M, S) = D(\Lambda)$, which coincides with all of $\varphi(M, S)$ whenever
$\mathfrak{P} = \emptyset$ (including `biasedCoinSetup` and `incompatTwoMeasSetup`).
-/

@[expose] public section

namespace Papers.arxiv_2309_01928

open scoped RealInnerProductSpace

/-- The positive unit-sphere orthant
$\mathcal{O} = \{ \psi \in \mathbb{R}^\Theta \mid \forall \vartheta,\, 0 \le \psi_\vartheta
\text{ and } \sum_\vartheta \psi_\vartheta^2 = 1 \}$ (Section 7). -/
def positiveUnitOrthant (Θ : Type*) [Fintype Θ] : Set (EuclideanSpace ℝ Θ) :=
  { ψ | (∀ ϑ : Θ, 0 ≤ ψ ϑ) ∧ ∑ ϑ : Θ, (ψ ϑ) ^ 2 = 1 }

lemma positiveUnitOrthant_def (Θ : Type*) [Fintype Θ] :
    positiveUnitOrthant Θ = { ψ | (∀ ϑ : Θ, 0 ≤ ψ ϑ) ∧ ∑ ϑ : Θ, (ψ ϑ) ^ 2 = 1 } := rfl

@[simp, grind =]
lemma mem_positiveUnitOrthant_iff {Θ : Type*} [Fintype Θ] {ψ : EuclideanSpace ℝ Θ} :
    ψ ∈ positiveUnitOrthant Θ ↔ (∀ ϑ : Θ, 0 ≤ ψ ϑ) ∧ ∑ ϑ : Θ, (ψ ϑ) ^ 2 = 1 := Iff.rfl

/-- The square-root coordinate map $O : \Lambda \to \mathcal{O}$ sending
$\lambda \mapsto (\sqrt{\lambda_\vartheta})_{\vartheta \in \Theta}$ (Section 7). -/
noncomputable def orthantMap {Θ : Type*} (lam : Θ → ℝ) : EuclideanSpace ℝ Θ :=
  WithLp.toLp 2 (fun ϑ ↦ Real.sqrt (lam ϑ))

lemma orthantMap_def {Θ : Type*} (lam : Θ → ℝ) :
    orthantMap lam = WithLp.toLp 2 (fun ϑ ↦ Real.sqrt (lam ϑ)) := rfl

@[simp, grind =]
lemma orthantMap_apply {Θ : Type*} (lam : Θ → ℝ) (ϑ : Θ) :
    orthantMap lam ϑ = Real.sqrt (lam ϑ) := rfl

/-- The inverse coordinate map $O^{-1} : \mathcal{O} \to \Lambda$ sending
$\psi \mapsto (\psi_\vartheta^2)_{\vartheta \in \Theta}$ (Section 7). -/
def orthantMapInv {Θ : Type*} (ψ : EuclideanSpace ℝ Θ) : Θ → ℝ :=
  fun ϑ ↦ (ψ ϑ) ^ 2

lemma orthantMapInv_def {Θ : Type*} (ψ : EuclideanSpace ℝ Θ) :
    orthantMapInv ψ = fun ϑ ↦ (ψ ϑ) ^ 2 := rfl

@[simp, grind =]
lemma orthantMapInv_apply {Θ : Type*} (ψ : EuclideanSpace ℝ Θ) (ϑ : Θ) :
    orthantMapInv ψ ϑ = (ψ ϑ) ^ 2 := rfl

/-- `orthantMap` maps `probSimplex Θ` ($\Lambda$) into `positiveUnitOrthant Θ` ($\mathcal{O}$). -/
theorem orthantMap_mem_positiveUnitOrthant {Θ : Type*} [Fintype Θ] {lam : Θ → ℝ}
    (hlam : lam ∈ probSimplex Θ) : orthantMap lam ∈ positiveUnitOrthant Θ := by
  rw [mem_probSimplex_iff] at hlam
  refine ⟨fun ϑ ↦ Real.sqrt_nonneg (lam ϑ), ?_⟩
  simp_rw [orthantMap_apply, Real.sq_sqrt (hlam.1 _)]
  exact hlam.2

/-- `orthantMapInv` maps `positiveUnitOrthant Θ` ($\mathcal{O}$) into `probSimplex Θ`
($\Lambda$). -/
theorem orthantMapInv_mem_probSimplex {Θ : Type*} [Fintype Θ] {ψ : EuclideanSpace ℝ Θ}
    (hψ : ψ ∈ positiveUnitOrthant Θ) : orthantMapInv ψ ∈ probSimplex Θ :=
  mem_probSimplex_iff.2 ⟨fun ϑ ↦ sq_nonneg (ψ ϑ), hψ.2⟩

/-- `orthantMapInv` is a left inverse to `orthantMap` on `probSimplex Θ`. -/
theorem orthantMapInv_orthantMap {Θ : Type*} {lam : Θ → ℝ}
    (hlam : lam ∈ probSimplex Θ) : orthantMapInv (orthantMap lam) = lam := by
  rcases hlam with ⟨t, rfl⟩
  ext ϑ; exact Real.sq_sqrt (t.nonneg ϑ)

/-- `orthantMap` is a right inverse to `orthantMapInv` on `positiveUnitOrthant Θ`. -/
theorem orthantMap_orthantMapInv {Θ : Type*} [Fintype Θ] {ψ : EuclideanSpace ℝ Θ}
    (hψ : ψ ∈ positiveUnitOrthant Θ) : orthantMap (orthantMapInv ψ) = ψ := by
  ext ϑ; exact Real.sqrt_sq (hψ.1 ϑ)

/-- `orthantMap` restricts to a bijection between the canonical probability simplex
`probSimplex Θ` and `positiveUnitOrthant Θ` (Section 7). -/
theorem orthantMap_bijOn (Θ : Type*) [Fintype Θ] :
    Set.BijOn (orthantMap (Θ := Θ)) (probSimplex Θ) (positiveUnitOrthant Θ) := by
  refine ⟨fun _ hlam ↦ orthantMap_mem_positiveUnitOrthant hlam, ?_, ?_⟩
  · intro lam₁ hlam₁ lam₂ hlam₂ heq
    rw [← orthantMapInv_orthantMap hlam₁, ← orthantMapInv_orthantMap hlam₂, heq]
  · intro ψ hψ
    exact ⟨orthantMapInv ψ, orthantMapInv_mem_probSimplex hψ, orthantMap_orthantMapInv hψ⟩

/-- The coordinate map `orthantMap` ($O : \Lambda \to \mathcal{O}$) is continuous. -/
theorem continuous_orthantMap (Θ : Type*) : Continuous (orthantMap (Θ := Θ)) := by
  unfold orthantMap; fun_prop

/-- The inverse coordinate map `orthantMapInv` ($O^{-1} : \mathcal{O} \to \Lambda$) is
continuous. -/
theorem continuous_orthantMapInv (Θ : Type*) :
    Continuous (orthantMapInv (Θ := Θ)) := by
  unfold orthantMapInv; fun_prop

/-- The orthonormal basis vector $\Psi_c = e_c \in \mathbb{R}^{\mathrm{ChoiceIdx}(S)}$
associated with deterministic choice function $c \in \mathrm{ChoiceIdx}(S)$ (Section 7). -/
noncomputable def choiceBasisVec (S : OperationalSetup) (c : S.ChoiceIdx) :
    EuclideanSpace ℝ S.ChoiceIdx :=
  EuclideanSpace.single c 1

lemma choiceBasisVec_apply (S : OperationalSetup) (c c' : S.ChoiceIdx) :
    choiceBasisVec S c c' = if c' = c then 1 else 0 := by
  simp [choiceBasisVec, eq_comm]

lemma norm_choiceBasisVec (S : OperationalSetup) (c : S.ChoiceIdx) :
    ‖choiceBasisVec S c‖ = 1 := by
  have hsq : ‖choiceBasisVec S c‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp [choiceBasisVec]
  nlinarith [norm_nonneg (choiceBasisVec S c)]

lemma inner_choiceBasisVec_of_ne (S : OperationalSetup) {c₁ c₂ : S.ChoiceIdx} (hne : c₁ ≠ c₂) :
    ⟪choiceBasisVec S c₁, choiceBasisVec S c₂⟫ = 0 := by
  rw [euclidean_inner_eq]
  refine Finset.sum_eq_zero (fun c _ ↦ ?_)
  by_cases hc : c = c₁
  · subst hc; simp [choiceBasisVec_apply, hne]
  · simp [choiceBasisVec_apply, hc]

lemma orthantMap_eq_sum_choiceBasisVec (S : OperationalSetup) (lam : S.ChoiceIdx → ℝ) :
    orthantMap lam = ∑ c : S.ChoiceIdx, Real.sqrt (lam c) • choiceBasisVec S c := by
  ext c'; rw [euclidean_sum_apply]; simp [orthantMap_apply, choiceBasisVec_apply]

/-- For every choice $c \in \mathrm{ChoiceIdx}(S)$, the pure basis state `choiceBasisVec S c`
reproduces the binary vertex `S.binaryVertexOfChoice c` under `quantumTrace`. -/
theorem quantumTrace_choiceBasisVec_outcomeSubspace (S : OperationalSetup) (c : S.ChoiceIdx)
    (x : S.OutcomeIdx) :
    quantumTrace (choiceBasisVec S c) (subspaceProjOp (S.outcomeSubspace x)) =
      S.binaryVertexOfChoice c (Sum.inl x) := by
  rw [OperationalSetup.quantumTrace_outcomeSubspace]
  rcases x with ⟨r, i⟩
  rw [OperationalSetup.binaryVertexOfChoice_inl]
  rw [Finset.sum_filter, Finset.sum_eq_single c]
  · simp [choiceBasisVec_apply]
  · intro c' _ hc'
    have h0 : choiceBasisVec S c c' = 0 := by rw [choiceBasisVec_apply]; simp [hc']
    rw [h0]; simp
  · intro hnot; exact (hnot (Finset.mem_univ c)).elim

/-- On `probSimplex S.ChoiceIdx`, `orthantMap lam` reproduces the bundle projection
`vertexProj S.binaryVertexOfChoice lam` on single outcomes. -/
theorem quantumTrace_orthantMap_outcomeSubspace (S : OperationalSetup)
    {lam : S.ChoiceIdx → ℝ} (hlam : lam ∈ probSimplex S.ChoiceIdx) (x : S.OutcomeIdx) :
    quantumTrace (orthantMap lam) (subspaceProjOp (S.outcomeSubspace x)) =
      vertexProj S.binaryVertexOfChoice lam (Sum.inl x) := by
  rw [mem_probSimplex_iff] at hlam
  rcases x with ⟨r, i⟩
  rw [OperationalSetup.quantumTrace_outcomeSubspace, vertexProj_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [orthantMap_apply, Real.sq_sqrt (hlam.1 c), OperationalSetup.binaryVertexOfChoice_inl]
  split_ifs <;> ring

/-- On `probSimplex S.ChoiceIdx`, `orthantMap lam` reproduces the bundle projection
`vertexProj S.binaryVertexOfChoice lam` on possible outcome conjunctions. -/
theorem quantumTrace_orthantMap_biInf_outcomeSubspace (S : OperationalSetup)
    {lam : S.ChoiceIdx → ℝ} (hlam : lam ∈ probSimplex S.ChoiceIdx)
    (s : S.possibleOutcomeConj) :
    quantumTrace (orthantMap lam) (subspaceProjOp (⨅ x ∈ s.1, S.outcomeSubspace x)) =
      vertexProj S.binaryVertexOfChoice lam (Sum.inr s) := by
  rw [mem_probSimplex_iff] at hlam
  rw [OperationalSetup.quantumTrace_biInf_outcomeSubspace, vertexProj_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [orthantMap_apply, Real.sq_sqrt (hlam.1 c), OperationalSetup.binaryVertexOfChoice_inr]
  split_ifs <;> ring

/-- The quantum state manifold $\mathcal{O}_\sigma = O(\Lambda_\sigma) \subseteq \mathcal{O}$
(Section 7). -/
noncomputable def orthantManifold {Θ ι : Type*} [Fintype Θ] (w : Θ → (ι → ℝ)) :
    Set (EuclideanSpace ℝ Θ) :=
  orthantMap '' liftedStateManifold w

lemma orthantManifold_def {Θ ι : Type*} [Fintype Θ] (w : Θ → (ι → ℝ)) :
    orthantManifold w = orthantMap '' liftedStateManifold w := rfl

/-- Every vector in $\mathcal{O}_\sigma$ belongs to the positive unit-sphere orthant
$\mathcal{O}$. -/
theorem orthantManifold_subset_positiveUnitOrthant {Θ ι : Type*} [Fintype Θ]
    (w : Θ → (ι → ℝ)) :
    orthantManifold w ⊆ positiveUnitOrthant Θ := by
  rintro _ ⟨lam, hlam, rfl⟩
  exact orthantMap_mem_positiveUnitOrthant (liftedStateManifold_subset_probSimplex w hlam)

/-- Applying `orthantMapInv` to a vector in $\mathcal{O}_\sigma$ yields a vector in
$\Lambda_\sigma$. -/
theorem orthantMapInv_mem_liftedStateManifold {Θ ι : Type*} [Fintype Θ]
    {w : Θ → (ι → ℝ)} {ψ : EuclideanSpace ℝ Θ} (hψ : ψ ∈ orthantManifold w) :
    orthantMapInv ψ ∈ liftedStateManifold w := by
  rcases hψ with ⟨lam, hlam, rfl⟩
  rwa [orthantMapInv_orthantMap (liftedStateManifold_subset_probSimplex w hlam)]

/-- Applying `orthantMapInv` followed by `vertexProj w` to a vector in $\mathcal{O}_\sigma$ yields
a state in $D(\Lambda)$. -/
theorem vertexProj_orthantMapInv_mem_image {Θ ι : Type*} [Fintype Θ]
    {w : Θ → (ι → ℝ)} {ψ : EuclideanSpace ℝ Θ} (hψ : ψ ∈ orthantManifold w) :
    vertexProj w (orthantMapInv ψ) ∈ vertexProj w '' probSimplex Θ :=
  vertexProj_mem_image_of_mem_liftedStateManifold w (orthantMapInv_mem_liftedStateManifold hψ)

/-- For every $\vec{Z} \in \nu^*(M, S)$, $\Psi_{\vec{Z}} = O(\sigma(\vec{Z})) \in
\mathcal{O}_\sigma$ satisfies exact quantum trace representation. -/
theorem orthantMap_maxEntropySection_eq_unitVec_quantumTrace (S : OperationalSetup)
    {Z : S.StateVec} (hZ : Z ∈ S.vertexHullPolytope) :
    let Ψ := orthantMap (maxEntropySection S.binaryVertexOfChoice Z)
    Ψ ∈ orthantManifold S.binaryVertexOfChoice ∧
      ‖Ψ‖ = 1 ∧
      (∀ x : S.OutcomeIdx,
        quantumTrace Ψ (subspaceProjOp (S.outcomeSubspace x)) = Z (Sum.inl x)) ∧
      (∀ s : S.possibleOutcomeConj,
        quantumTrace Ψ (subspaceProjOp (⨅ x ∈ s.1, S.outcomeSubspace x)) = Z (Sum.inr s)) := by
  have hZ_img : Z ∈ vertexProj S.binaryVertexOfChoice '' probSimplex S.ChoiceIdx := by
    rwa [image_probSimplex_vertexProj_binaryVertexOfChoice]
  have hlam : maxEntropySection S.binaryVertexOfChoice Z ∈ probSimplex S.ChoiceIdx :=
    maxEntropySection_mem_probSimplex S.binaryVertexOfChoice hZ_img
  have hproj : vertexProj S.binaryVertexOfChoice (maxEntropySection S.binaryVertexOfChoice Z) = Z :=
    vertexProj_maxEntropySection S.binaryVertexOfChoice hZ_img
  refine ⟨⟨_, ⟨Z, hZ_img, rfl⟩, rfl⟩, ?_, ?_, ?_⟩
  · have horth := orthantMap_mem_positiveUnitOrthant hlam
    have hsq : ‖orthantMap (maxEntropySection S.binaryVertexOfChoice Z)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]; exact horth.2
    nlinarith [norm_nonneg (orthantMap (maxEntropySection S.binaryVertexOfChoice Z))]
  · intro x
    rw [quantumTrace_orthantMap_outcomeSubspace S hlam x, hproj]
  · intro s
    rw [quantumTrace_orthantMap_biInf_outcomeSubspace S hlam s, hproj]

/-- The induced quantum flow $G_t(\Psi) = O(\sigma(F_t(D(O^{-1}(\Psi)))))$ on
$\mathcal{O}_\sigma$ (Section 7). -/
noncomputable def orthantFlow {Θ ι : Type*} [Fintype Θ] (w : Θ → (ι → ℝ))
    (F : OneParamGroup (vertexProj w '' probSimplex Θ))
    (t : ℝ) (ψ : EuclideanSpace ℝ Θ) : EuclideanSpace ℝ Θ :=
  orthantMap (liftedSimplexFlow w F t (orthantMapInv ψ))

lemma orthantFlow_def {Θ ι : Type*} [Fintype Θ] (w : Θ → (ι → ℝ))
    (F : OneParamGroup (vertexProj w '' probSimplex Θ))
    (t : ℝ) (ψ : EuclideanSpace ℝ Θ) :
    orthantFlow w F t ψ =
      orthantMap (maxEntropySection w (F.flow t (vertexProj w (orthantMapInv ψ)))) := rfl

theorem orthantFlow_mapsTo {Θ ι : Type*} [Fintype Θ] (w : Θ → (ι → ℝ))
    (F : OneParamGroup (vertexProj w '' probSimplex Θ)) (t : ℝ) :
    Set.MapsTo (orthantFlow w F t) (orthantManifold w) (orthantManifold w) :=
  fun _ hψ ↦ ⟨_, liftedSimplexFlow_mapsTo w F t (orthantMapInv_mem_liftedStateManifold hψ), rfl⟩

theorem orthantFlow_zero {Θ ι : Type*} [Fintype Θ] (w : Θ → (ι → ℝ))
    (F : OneParamGroup (vertexProj w '' probSimplex Θ))
    {ψ : EuclideanSpace ℝ Θ} (hψ : ψ ∈ orthantManifold w) :
    orthantFlow w F 0 ψ = ψ := by
  rw [orthantFlow, liftedSimplexFlow_zero w F (orthantMapInv_mem_liftedStateManifold hψ)]
  exact orthantMap_orthantMapInv (orthantManifold_subset_positiveUnitOrthant w hψ)

theorem orthantFlow_add {Θ ι : Type*} [Fintype Θ] (w : Θ → (ι → ℝ))
    (F : OneParamGroup (vertexProj w '' probSimplex Θ)) (s t : ℝ)
    {ψ : EuclideanSpace ℝ Θ} (hψ : ψ ∈ orthantManifold w) :
    orthantFlow w F (t + s) ψ = orthantFlow w F s (orthantFlow w F t ψ) := by
  have hlam : orthantMapInv ψ ∈ liftedStateManifold w :=
    orthantMapInv_mem_liftedStateManifold hψ
  have hK : liftedSimplexFlow w F t (orthantMapInv ψ) ∈ probSimplex Θ :=
    liftedStateManifold_subset_probSimplex w (liftedSimplexFlow_mapsTo w F t hlam)
  rw [orthantFlow, orthantFlow, orthantFlow, orthantMapInv_orthantMap hK,
    liftedSimplexFlow_add w F s t hlam]

/-- **Section 7**: When **(E4)** holds via a one-parameter group $F_t$ on $D(\Lambda)$, the
conjugated flow $G_t = O \circ \sigma \circ F_t \circ D \circ O^{-1}$ forms a `OneParamGroup`
on the orthant state manifold $\mathcal{O}_\sigma$. -/
noncomputable def orthantOneParamGroup {Θ ι : Type*} [Fintype Θ] [Finite ι]
    (w : Θ → (ι → ℝ)) (F : OneParamGroup (vertexProj w '' probSimplex Θ)) :
    OneParamGroup (orthantManifold w) where
  flow := orthantFlow w F
  mapsTo := orthantFlow_mapsTo w F
  injOn t ψ₁ h₁ ψ₂ h₂ heq := by
    have h := congrArg (orthantFlow w F (-t)) heq
    rwa [← orthantFlow_add w F (-t) t h₁, add_neg_cancel, orthantFlow_zero w F h₁,
      ← orthantFlow_add w F (-t) t h₂, add_neg_cancel, orthantFlow_zero w F h₂] at h
  surjOn t ψ hψ := by
    refine ⟨orthantFlow w F (-t) ψ, orthantFlow_mapsTo w F (-t) hψ, ?_⟩
    rw [← orthantFlow_add w F t (-t) hψ, neg_add_cancel, orthantFlow_zero w F hψ]
  continuousOn := by
    have hK := (liftedOneParamGroup w F).continuousOn
    have h_inv_cont : Continuous (fun p : ℝ × EuclideanSpace ℝ Θ ↦ (p.1, orthantMapInv p.2)) :=
      continuous_fst.prodMk ((continuous_orthantMapInv Θ).comp continuous_snd)
    have h_inv_maps : Set.MapsTo (fun p : ℝ × EuclideanSpace ℝ Θ ↦ (p.1, orthantMapInv p.2))
        (Set.univ ×ˢ orthantManifold w) (Set.univ ×ˢ liftedStateManifold w) :=
      fun ⟨_, _⟩ ⟨_, hψ⟩ ↦ ⟨trivial, orthantMapInv_mem_liftedStateManifold hψ⟩
    exact (continuous_orthantMap Θ).comp_continuousOn (hK.comp h_inv_cont.continuousOn h_inv_maps)
  flow_zero _ hψ := orthantFlow_zero w F hψ
  flow_add s t _ hψ := orthantFlow_add w F s t hψ

/-- The biased-coin simplex vector `(zH, 1 - zH)` indexed by `biasedCoinSetup.ChoiceIdx`. -/
noncomputable def coinLam (zH : ℝ) : biasedCoinSetup.ChoiceIdx → ℝ :=
  fun c ↦ if c 0 = 0 then zH else 1 - zH

lemma coinLam_def (zH : ℝ) :
    coinLam zH = fun c ↦ if c 0 = 0 then zH else 1 - zH := rfl

@[simp, grind =]
lemma coinLam_apply (zH : ℝ) (c : biasedCoinSetup.ChoiceIdx) :
    coinLam zH c = if c 0 = 0 then zH else 1 - zH := rfl

private lemma biasedCoinSetup_choice_univ :
    (Finset.univ : Finset biasedCoinSetup.ChoiceIdx) = {fun _ ↦ 0, fun _ ↦ 1} := by
  ext c; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  have h01 : c 0 = 0 ∨ c 0 = 1 := by
    match hc : c 0 with
    | ⟨0, _⟩ => left; rfl
    | ⟨1, _⟩ => right; rfl
  rcases h01 with h0 | h1
  · left; funext r; fin_cases r; exact h0
  · right; funext r; fin_cases r; exact h1

lemma coinLam_mem_probSimplex {zH : ℝ} (hzH : zH ∈ Set.Icc (0 : ℝ) 1) :
    coinLam zH ∈ probSimplex biasedCoinSetup.ChoiceIdx := by
  refine mem_probSimplex_iff.2 ⟨fun c ↦ ?_, ?_⟩
  · rw [coinLam_apply]; split_ifs <;> linarith [hzH.1, hzH.2]
  · have hne : (fun _ : Fin 1 ↦ (0 : Fin 2)) ≠ (fun _ ↦ 1) := fun h ↦ by
      have : (0 : Fin 2) = 1 := congr_fun h 0; revert this; decide
    rw [biasedCoinSetup_choice_univ, Finset.sum_pair hne]; simp [coinLam_apply]

lemma vertexProj_coinLam (zH : ℝ) :
    vertexProj biasedCoinSetup.binaryVertexOfChoice (coinLam zH) = coinVec zH (1 - zH) := by
  have hne : (fun _ : Fin 1 ↦ (0 : Fin 2)) ≠ (fun _ ↦ 1) := fun h ↦ by
    have : (0 : Fin 2) = 1 := congr_fun h 0; revert this; decide
  ext (⟨r, i⟩ | s)
  · rw [vertexProj_apply, biasedCoinSetup_choice_univ, Finset.sum_pair hne, coinVec_inl,
      biasedCoinSetup.binaryVertexOfChoice_inl (fun _ ↦ 0) r i,
      biasedCoinSetup.binaryVertexOfChoice_inl (fun _ ↦ 1) r i]
    have hr : r = 0 := Subsingleton.elim r 0
    subst hr
    fin_cases i <;> simp
  · have hconf := biasedCoinSetup.mem_conflictConj_of_possibleMeas_empty
      biasedCoinSetup_possibleMeas_eq_empty s
    have hws : ∀ c, biasedCoinSetup.binaryVertexOfChoice c (Sum.inr s) = 0 := fun c ↦
      (OperationalSetup.mem_phiPolytope_iff.1
        (OperationalSetup.mem_binaryVertices_iff.1
          (biasedCoinSetup.binaryVertexOfChoice_mem_binaryVertices c)).1).2.2.2 s hconf
    simp [vertexProj_apply, hws, coinVec_inr]

lemma maxEntropySection_coinVec {zH : ℝ} (hzH : zH ∈ Set.Icc (0 : ℝ) 1) :
    maxEntropySection biasedCoinSetup.binaryVertexOfChoice (coinVec zH (1 - zH)) = coinLam zH := by
  let w := biasedCoinSetup.binaryVertexOfChoice
  have hphi : coinVec zH (1 - zH) ∈ biasedCoinSetup.phiPolytope :=
    (coinVec_mem_phiPolytope_iff zH (1 - zH)).2 ⟨hzH.1, by linarith [hzH.2], by ring⟩
  have hZ_img : coinVec zH (1 - zH) ∈ vertexProj w '' probSimplex biasedCoinSetup.ChoiceIdx := by
    rwa [image_probSimplex_vertexProj_binaryVertexOfChoice_eq_phiPolytope
      biasedCoinSetup biasedCoinSetup_possibleMeas_eq_empty]
  refine maxEntropySection_eq_of_isMax w hZ_img ⟨coinLam_mem_probSimplex hzH, vertexProj_coinLam zH⟩
    (fun lam hlam ↦ ?_)
  have hfib_eq : lam = coinLam zH := by
    have hlam_s := mem_probSimplex_iff.1 hlam.1
    have hne : (fun _ : Fin 1 ↦ (0 : Fin 2)) ≠ (fun _ ↦ 1) := fun h ↦ by
      have : (0 : Fin 2) = 1 := congr_fun h 0; revert this; decide
    have hxH := congr_fun hlam.2 (Sum.inl coinHeadsIdx)
    rw [vertexProj_apply, biasedCoinSetup_choice_univ, Finset.sum_pair hne] at hxH
    simp only [w, OperationalSetup.binaryVertexOfChoice_inl] at hxH
    have h0 : lam (fun _ ↦ 0) = zH := by simpa [coinVec_heads] using hxH
    have hsum : lam (fun _ ↦ 0) + lam (fun _ ↦ 1) = 1 := by
      simpa [biasedCoinSetup_choice_univ, Finset.sum_pair hne] using hlam_s.2
    have h1 : lam (fun _ ↦ 1) = 1 - zH := by linarith
    ext c
    have h01 : c 0 = 0 ∨ c 0 = 1 := by
      match hc : c 0 with
      | ⟨0, _⟩ => left; rfl
      | ⟨1, _⟩ => right; rfl
    rcases h01 with hc0 | hc1
    · have hcf : c = fun _ ↦ 0 := by funext r; fin_cases r; exact hc0
      rw [hcf, h0]; simp [coinLam_apply]
    · have hcf : c = fun _ ↦ 1 := by funext r; fin_cases r; exact hc1
      rw [hcf, h1]; simp [coinLam_apply]
  rw [hfib_eq]

/-- The Moving Disk orthant state manifold
$\mathcal{O}_{\mathrm{disk}} = O(\sigma([\vec{Z}_H, \vec{Z}_T]))$ for `biasedCoinSetup`. -/
noncomputable def movingDiskOrthantManifold :
    Set (EuclideanSpace ℝ biasedCoinSetup.ChoiceIdx) :=
  orthantMap '' (maxEntropySection biasedCoinSetup.binaryVertexOfChoice '' continuousCoinStates)

lemma orthantMap_coinLam_mem_movingDiskOrthantManifold {zH : ℝ}
    (hz : zH ∈ Set.Icc (1 / 5 : ℝ) (4 / 5 : ℝ)) :
    orthantMap (coinLam zH) ∈ movingDiskOrthantManifold := by
  have hz01 : zH ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hseg : coinVec zH (1 - zH) ∈ continuousCoinStates := by
    refine ⟨(zH - 1 / 5) / (3 / 5), (4 / 5 - zH) / (3 / 5),
      by linarith [hz.1], by linarith [hz.2], by linarith, ?_⟩
    rw [coinStateH_def, coinStateT_def, coinVec_smul, coinVec_smul, coinVec_add]
    congr 1 <;> linarith
  refine ⟨maxEntropySection biasedCoinSetup.binaryVertexOfChoice (coinVec zH (1 - zH)),
    ⟨coinVec zH (1 - zH), hseg, rfl⟩, ?_⟩
  rw [maxEntropySection_coinVec hz01]

/-- The Moving Disk quantum time-evolution flow $G_t = O \circ \sigma \circ F_t \circ D \circ
O^{-1}$ on $\mathcal{O}_{\mathrm{disk}}$. -/
noncomputable def movingDiskOrthantFlow (t : ℝ)
    (ψ : EuclideanSpace ℝ biasedCoinSetup.ChoiceIdx) :
    EuclideanSpace ℝ biasedCoinSetup.ChoiceIdx :=
  orthantMap (maxEntropySection biasedCoinSetup.binaryVertexOfChoice
    (movingDiskStateFlow t (vertexProj biasedCoinSetup.binaryVertexOfChoice (orthantMapInv ψ))))

lemma movingDiskOrthantFlow_coinLam (t : ℝ) {zH : ℝ}
    (hz : zH ∈ Set.Icc (1 / 5 : ℝ) (4 / 5 : ℝ)) :
    movingDiskOrthantFlow t (orthantMap (coinLam zH)) =
      orthantMap (coinLam (movingDiskHeadFlow t zH)) := by
  have hz01 : zH ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hmaps := movingDiskHeadFlow_mapsTo t hz
  have hmaps01 : movingDiskHeadFlow t zH ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith [hmaps.1], by linarith [hmaps.2]⟩
  rw [movingDiskOrthantFlow, orthantMapInv_orthantMap (coinLam_mem_probSimplex hz01),
    vertexProj_coinLam, movingDiskStateFlow_coinVec, maxEntropySection_coinVec hmaps01]

/-- `movingDiskOrthantFlow` forms a `OneParamGroup` on `movingDiskOrthantManifold`. -/
noncomputable def movingDiskOrthantOneParamGroup :
    OneParamGroup movingDiskOrthantManifold where
  flow := movingDiskOrthantFlow
  mapsTo t ψ hψ := by
    rcases hψ with ⟨_, ⟨Z, hZ, rfl⟩, rfl⟩
    have hZ_img : Z ∈ vertexProj biasedCoinSetup.binaryVertexOfChoice ''
        probSimplex biasedCoinSetup.ChoiceIdx := by
      rw [image_probSimplex_vertexProj_binaryVertexOfChoice_eq_phiPolytope
        biasedCoinSetup biasedCoinSetup_possibleMeas_eq_empty]
      exact continuousCoinStates_subset_phiPolytope hZ
    have hZ' : movingDiskStateFlow t Z ∈ continuousCoinStates :=
      movingDiskCoinOneParamGroup.mapsTo t hZ
    have hlam : maxEntropySection biasedCoinSetup.binaryVertexOfChoice Z ∈
        probSimplex biasedCoinSetup.ChoiceIdx :=
      maxEntropySection_mem_probSimplex biasedCoinSetup.binaryVertexOfChoice hZ_img
    have hproj : vertexProj biasedCoinSetup.binaryVertexOfChoice
        (maxEntropySection biasedCoinSetup.binaryVertexOfChoice Z) = Z :=
      vertexProj_maxEntropySection biasedCoinSetup.binaryVertexOfChoice hZ_img
    refine ⟨_, ⟨movingDiskStateFlow t Z, hZ', rfl⟩, ?_⟩
    rw [movingDiskOrthantFlow, orthantMapInv_orthantMap hlam, hproj]
  injOn t ψ₁ h₁ ψ₂ h₂ heq := by
    have hneg : ∀ ψ ∈ movingDiskOrthantManifold,
        movingDiskOrthantFlow (-t) (movingDiskOrthantFlow t ψ) = ψ := fun ψ hψ ↦ by
      rcases hψ with ⟨_, ⟨Z, hZ, rfl⟩, rfl⟩
      rcases (show ∃ zH ∈ Set.Icc (1 / 5 : ℝ) (4 / 5 : ℝ), Z = coinVec zH (1 - zH) by
        rcases hZ with ⟨a, b, ha, hb, hab, rfl⟩
        refine ⟨a * (4 / 5) + b * (1 / 5), ⟨by nlinarith, by nlinarith⟩, ?_⟩
        rw [coinStateH_def, coinStateT_def, coinVec_smul, coinVec_smul, coinVec_add]
        congr 1; linarith) with ⟨zH, hz, rfl⟩
      have hz01 : zH ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hz.1], by linarith [hz.2]⟩
      rw [maxEntropySection_coinVec hz01, movingDiskOrthantFlow_coinLam t hz,
        movingDiskOrthantFlow_coinLam (-t) (movingDiskHeadFlow_mapsTo t hz),
        movingDiskHeadFlow_neg_apply t hz]
    have h := congrArg (movingDiskOrthantFlow (-t)) heq
    rwa [hneg ψ₁ h₁, hneg ψ₂ h₂] at h
  surjOn t ψ hψ := by
    rcases hψ with ⟨_, ⟨Z, hZ, rfl⟩, rfl⟩
    rcases (show ∃ zH ∈ Set.Icc (1 / 5 : ℝ) (4 / 5 : ℝ), Z = coinVec zH (1 - zH) by
      rcases hZ with ⟨a, b, ha, hb, hab, rfl⟩
      refine ⟨a * (4 / 5) + b * (1 / 5), ⟨by nlinarith, by nlinarith⟩, ?_⟩
      rw [coinStateH_def, coinStateT_def, coinVec_smul, coinVec_smul, coinVec_add]
      congr 1; linarith) with ⟨zH, hz, rfl⟩
    have hz01 : zH ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hz.1], by linarith [hz.2]⟩
    refine ⟨orthantMap (coinLam (movingDiskHeadFlow (-t) zH)),
      orthantMap_coinLam_mem_movingDiskOrthantManifold (movingDiskHeadFlow_mapsTo (-t) hz), ?_⟩
    rw [movingDiskOrthantFlow_coinLam t (movingDiskHeadFlow_mapsTo (-t) hz),
      movingDiskHeadFlow_apply_neg t hz, maxEntropySection_coinVec hz01]
  continuousOn := by
    have h_img_eq : continuousCoinStates ⊆ vertexProj biasedCoinSetup.binaryVertexOfChoice ''
        probSimplex biasedCoinSetup.ChoiceIdx := by
      rw [image_probSimplex_vertexProj_binaryVertexOfChoice_eq_phiPolytope
        biasedCoinSetup biasedCoinSetup_possibleMeas_eq_empty]
      exact continuousCoinStates_subset_phiPolytope
    have h_inv_maps : Set.MapsTo (fun p : ℝ × EuclideanSpace ℝ biasedCoinSetup.ChoiceIdx ↦
        (p.1, vertexProj biasedCoinSetup.binaryVertexOfChoice (orthantMapInv p.2)))
        (Set.univ ×ˢ movingDiskOrthantManifold) (Set.univ ×ˢ continuousCoinStates) := by
      rintro ⟨t, _⟩ ⟨_, _, ⟨Z, hZ, rfl⟩, rfl⟩
      have hlam : maxEntropySection biasedCoinSetup.binaryVertexOfChoice Z ∈
          probSimplex biasedCoinSetup.ChoiceIdx :=
        maxEntropySection_mem_probSimplex biasedCoinSetup.binaryVertexOfChoice (h_img_eq hZ)
      have hproj : vertexProj biasedCoinSetup.binaryVertexOfChoice
          (maxEntropySection biasedCoinSetup.binaryVertexOfChoice Z) = Z :=
        vertexProj_maxEntropySection biasedCoinSetup.binaryVertexOfChoice (h_img_eq hZ)
      dsimp only
      rw [orthantMapInv_orthantMap hlam, hproj]
      exact ⟨trivial, hZ⟩
    have h_proj_cont : Continuous (fun p : ℝ × EuclideanSpace ℝ biasedCoinSetup.ChoiceIdx ↦
        (p.1, vertexProj biasedCoinSetup.binaryVertexOfChoice (orthantMapInv p.2))) :=
      continuous_fst.prodMk ((continuous_vertexProj _).comp
        ((continuous_orthantMapInv _).comp continuous_snd))
    have h_flow_cont := movingDiskCoinOneParamGroup.continuousOn.comp
      h_proj_cont.continuousOn h_inv_maps
    have h_flow_maps : Set.MapsTo (fun p : ℝ × EuclideanSpace ℝ biasedCoinSetup.ChoiceIdx ↦
        movingDiskStateFlow p.1
          (vertexProj biasedCoinSetup.binaryVertexOfChoice (orthantMapInv p.2)))
        (Set.univ ×ˢ movingDiskOrthantManifold)
        (vertexProj biasedCoinSetup.binaryVertexOfChoice ''
          probSimplex biasedCoinSetup.ChoiceIdx) :=
      fun p hp ↦ h_img_eq (movingDiskCoinOneParamGroup.mapsTo p.1 (h_inv_maps hp).2)
    exact (continuous_orthantMap _).comp_continuousOn
      ((continuousOn_maxEntropySection _).comp h_flow_cont h_flow_maps)
  flow_zero ψ hψ := by
    rcases hψ with ⟨_, ⟨Z, hZ, rfl⟩, rfl⟩
    rcases (show ∃ zH ∈ Set.Icc (1 / 5 : ℝ) (4 / 5 : ℝ), Z = coinVec zH (1 - zH) by
      rcases hZ with ⟨a, b, ha, hb, hab, rfl⟩
      refine ⟨a * (4 / 5) + b * (1 / 5), ⟨by nlinarith, by nlinarith⟩, ?_⟩
      rw [coinStateH_def, coinStateT_def, coinVec_smul, coinVec_smul, coinVec_add]
      congr 1; linarith) with ⟨zH, hz, rfl⟩
    have hz01 : zH ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hz.1], by linarith [hz.2]⟩
    rw [maxEntropySection_coinVec hz01, movingDiskOrthantFlow_coinLam 0 hz, movingDiskHeadFlow_zero]
  flow_add s t ψ hψ := by
    rcases hψ with ⟨_, ⟨Z, hZ, rfl⟩, rfl⟩
    rcases (show ∃ zH ∈ Set.Icc (1 / 5 : ℝ) (4 / 5 : ℝ), Z = coinVec zH (1 - zH) by
      rcases hZ with ⟨a, b, ha, hb, hab, rfl⟩
      refine ⟨a * (4 / 5) + b * (1 / 5), ⟨by nlinarith, by nlinarith⟩, ?_⟩
      rw [coinStateH_def, coinStateT_def, coinVec_smul, coinVec_smul, coinVec_add]
      congr 1; linarith) with ⟨zH, hz, rfl⟩
    have hz01 : zH ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hz.1], by linarith [hz.2]⟩
    rw [maxEntropySection_coinVec hz01, movingDiskOrthantFlow_coinLam (t + s) hz,
      movingDiskOrthantFlow_coinLam t hz,
      movingDiskOrthantFlow_coinLam s (movingDiskHeadFlow_mapsTo t hz),
      movingDiskHeadFlow_add s t hz]

end Papers.arxiv_2309_01928
