module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. V. Talalov, "The turbulence development
   at its initial stage: a scenario based on the idea of vortices decay", arXiv:2303.05908 (v3),
   https://arxiv.org/abs/2303.05908, DOI: https://doi.org/10.1063/5.0145537. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_05908.CoveringFockSpace

/-!
# Many-Vortex Tensor-Power and Symmetric-Product Sector Embeddings

Formalization of completed tensor-product rearrangement equivalences, isometric sector embeddings
between the bosonic $N$-vortex sectors $\boldsymbol{H}_N = \mathrm{Sym}^N(\boldsymbol{H}_1)$ and
the covering Fock space $\mathfrak{H}' = \mathfrak{H}_{pq} \widehat{\otimes} \mathfrak{H}_{int}$,
unitary identifications for $N = 0, 1$, and the $N = 2$ Young-symmetry counterexample from
Section 3 of S. V. Talalov, *The turbulence development at its initial stage: a scenario based on
the idea of vortices decay* (`arXiv:2303.05908v3`, https://arxiv.org/abs/2303.05908), verified
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2303_05908.completionTensorCompletionEquiv`,
  `Papers.arxiv_2303_05908.vortexTensorPowEquiv`,
  `Papers.arxiv_2303_05908.vortexSectorToTensorCovering`: completed tensor rearrangement,
  $N$-fold tensor power equivalence, and embedding into `TensorCoveringSector N`.
* `Papers.arxiv_2303_05908.symProdSectorToVortexSector`,
  `Papers.arxiv_2303_05908.symProdSectorToCovering`,
  `Papers.arxiv_2303_05908.vortexSectorToSymProdProj`: embeddings of `SymProdSector N` into
  `VortexSector N` and `CoveringFockSpace`, and orthogonal projection contraction.
* `Papers.arxiv_2303_05908.vortexSectorZeroEquivSymProd`,
  `Papers.arxiv_2303_05908.vortexSectorOneEquivSymProd`,
  `Papers.arxiv_2303_05908.not_exists_isometry_vortexSector_two_to_symCovering`: unitary
  identifications for $N = 0, 1$ and nonexistence of an isometric embedding for $N = 2$.

## Source correspondence

Corresponds to `Talalov_2023_revised2.tex` (`arXiv:2303.05908v3`),
Section 3 (Eq. (9) at line 253 and $\mathfrak{H} \subset \mathfrak{H}_{pq} \otimes
\mathfrak{H}_{int} = \mathfrak{H}'$ at lines 242–261).

## Formalization Notes

In `arXiv:2303.05908v3`, Section 3 (lines 242–261), $\boldsymbol{H}_N$ is identified with
$\mathfrak{H}_{pq}^N \otimes \mathfrak{H}_b^N \subset \mathfrak{H}'$. For $N = 2$,
$\mathrm{Sym}^2(\boldsymbol{H}_{pq} \widehat{\otimes} \boldsymbol{H}_b)$ contains $\bigwedge^2
\boldsymbol{H}_{pq} \widehat{\otimes} \bigwedge^2 \boldsymbol{H}_b$, so no linear isometry maps
`VortexSector 2` into `SymProdSector 2` extending $\mathrm{symPow}\,2\,(\varphi \otimes \chi)
\mapsto \mathrm{symPow}\,2\,\varphi \otimes \mathrm{symPow}\,2\,\chi$
(`not_exists_isometry_vortexSector_two_to_symCovering`). Instead, `VortexSector N` embeds into
`TensorCoveringSector N` while `SymProdSector N` embeds into `VortexSector N` and
`CoveringFockSpace`, with unitary equivalences for $N = 0, 1$.
-/

public section

noncomputable section

open Complex Filter MeasureTheory PaperLib Set Submodule
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap NNReal TensorProduct Topology

namespace Papers.arxiv_2303_05908

section CoveringEmbeddings

/-- Completed $N$-fold tensor-power covering sector
$\overline{\boldsymbol{H}_{pq}^{\widehat{\otimes} N} \otimes
\boldsymbol{H}_b^{\widehat{\otimes} N}}$. -/
abbrev TensorCoveringSector (N : ℕ) : Type :=
  UniformSpace.Completion
    (SymmetricFock.TensorPow MomentumHilbert N ⊗[ℂ] SymmetricFock.TensorPow OscillatorHilbert N)

/-- Completed $N$-particle symmetric-product sector
$\overline{\mathrm{Sym}^N(\boldsymbol{H}_{pq}) \otimes \mathrm{Sym}^N(\boldsymbol{H}_b)}$. -/
abbrev SymProdSector (N : ℕ) : Type :=
  UniformSpace.Completion
    (SymmetricFock.SymSector MomentumHilbert N ⊗[ℂ] SymmetricFock.SymSector OscillatorHilbert N)

private theorem surjective_of_complete_denseRange
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    (f : X →ₗᵢ[ℂ] Y) (hf : DenseRange f) : Function.Surjective f := fun y ↦
  f.isometry.isUniformInducing.isComplete_range.isClosed.closure_subset_iff.mpr Subset.rfl (hf y)

private theorem surjective_completion_of_denseRange
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    (f : X →ₗᵢ[ℂ] Y) (hf : DenseRange f) : Function.Surjective f.completion := fun z ↦ by
  have hcl : IsClosed (Set.range f.completion) :=
    f.completion.isometry.isUniformInducing.isComplete_range.isClosed
  refine UniformSpace.Completion.induction_on z hcl fun y ↦ hcl.closure_subset_iff.mpr ?_
    (image_closure_subset_closure_image (UniformSpace.Completion.continuous_coe Y) ⟨y, hf y, rfl⟩)
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨(x : UniformSpace.Completion X), f.completion_apply_coe x⟩

private theorem denseRange_mapIsometry_of_denseRange
    {E₁ E₂ F₁ F₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    [NormedAddCommGroup F₁] [InnerProductSpace ℂ F₁]
    [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂]
    {f : E₁ →ₗᵢ[ℂ] F₁} {g : E₂ →ₗᵢ[ℂ] F₂} (hf : DenseRange f) (hg : DenseRange g) :
    DenseRange (TensorProduct.mapIsometry f g) := by
  let K := (LinearMap.range (TensorProduct.mapIsometry f g).toLinearMap).topologicalClosure
  rw [DenseRange, ← LinearIsometry.coe_toLinearMap, ← LinearMap.coe_range,
    Submodule.dense_iff_topologicalClosure_eq_top, eq_top_iff]
  suffices h : ∀ z : F₁ ⊗[ℂ] F₂, z ∈ K from fun z _ ↦ h z
  intro z; induction z using TensorProduct.inductionOn with
  | tmul y₁ y₂ =>
    have hu_ex : ∀ k : ℕ, ∃ x₁ : E₁, dist (f x₁) y₁ < 1 / (k + 1 : ℝ) := fun k ↦ by
      obtain ⟨_, ⟨x₁, rfl⟩, hd⟩ :=
        Metric.mem_closure_iff.mp (hf y₁) (1 / (k + 1 : ℝ)) (by positivity)
      exact ⟨x₁, by simpa [dist_comm] using hd⟩
    have hv_ex : ∀ k : ℕ, ∃ x₂ : E₂, dist (g x₂) y₂ < 1 / (k + 1 : ℝ) := fun k ↦ by
      obtain ⟨_, ⟨x₂, rfl⟩, hd⟩ :=
        Metric.mem_closure_iff.mp (hg y₂) (1 / (k + 1 : ℝ)) (by positivity)
      exact ⟨x₂, by simpa [dist_comm] using hd⟩
    choose x₁ hx₁ using hu_ex; choose x₂ hx₂ using hv_ex
    have hx₁_lim : Tendsto (fun k ↦ f (x₁ k)) atTop (𝓝 y₁) :=
      tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ dist_nonneg)
        (fun k ↦ (hx₁ k).le) tendsto_one_div_add_atTop_nhds_zero_nat
    have hx₂_lim : Tendsto (fun k ↦ g (x₂ k)) atTop (𝓝 y₂) :=
      tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ dist_nonneg)
        (fun k ↦ (hx₂ k).le) tendsto_one_div_add_atTop_nhds_zero_nat
    have hlim : Tendsto (fun k : ℕ ↦ TensorProduct.mapIsometry f g (x₁ k ⊗ₜ[ℂ] x₂ k))
        atTop (𝓝 (y₁ ⊗ₜ[ℂ] y₂)) := by
      simpa only [Function.comp_def, TensorProduct.mapIsometry_apply, TensorProduct.map_tmul,
        LinearIsometry.coe_toLinearMap] using
        (TensorProduct.continuous_tmul.tendsto (y₁, y₂)).comp (hx₁_lim.prodMk_nhds hx₂_lim)
    exact (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hlim
      (Filter.Eventually.of_forall fun k ↦ Submodule.le_topologicalClosure _ ⟨x₁ k ⊗ₜ[ℂ] x₂ k, rfl⟩)
  | add z₁ z₂ hz₁ hz₂ => exact K.add_mem hz₁ hz₂

section CompletionTensor

variable (A B : Type*) [NormedAddCommGroup A] [InnerProductSpace ℂ A]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B]

private def completionTensorRowCLM (a : A) : B →L[ℂ] UniformSpace.Completion (A ⊗[ℂ] B) :=
  LinearMap.mkContinuous
    { toFun := fun b ↦ ((a ⊗ₜ[ℂ] b : A ⊗[ℂ] B) : UniformSpace.Completion (A ⊗[ℂ] B))
      map_add' := fun b₁ b₂ ↦ by rw [TensorProduct.tmul_add, UniformSpace.Completion.coe_add]
      map_smul' := fun c b ↦ by
        rw [TensorProduct.tmul_smul, RingHom.id_apply, UniformSpace.Completion.coe_smul] }
    ‖a‖ fun b ↦ by
      change ‖((a ⊗ₜ[ℂ] b : A ⊗[ℂ] B) : UniformSpace.Completion (A ⊗[ℂ] B))‖ ≤ ‖a‖ * ‖b‖
      rw [UniformSpace.Completion.norm_coe, TensorProduct.norm_tmul]

@[simp] private lemma completionTensorRowCLM_apply (a : A) (b : B) :
    completionTensorRowCLM A B a b =
      ((a ⊗ₜ[ℂ] b : A ⊗[ℂ] B) : UniformSpace.Completion (A ⊗[ℂ] B)) := rfl

private def completionTensorBilinAux :
    A →L[ℂ] (UniformSpace.Completion B →L[ℂ] UniformSpace.Completion (A ⊗[ℂ] B)) :=
  LinearMap.mkContinuous
    { toFun := fun a ↦ (completionTensorRowCLM A B a).fromCompletion
      map_add' := fun a₁ a₂ ↦
        ContinuousLinearMap.fromCompletion_unique (completionTensorRowCLM A B (a₁ + a₂))
          ((completionTensorRowCLM A B a₁).fromCompletion +
            (completionTensorRowCLM A B a₂).fromCompletion) fun b ↦ by
          simp [TensorProduct.add_tmul, UniformSpace.Completion.coe_add]
      map_smul' := fun c a ↦ by
        rw [RingHom.id_apply]
        exact ContinuousLinearMap.fromCompletion_unique (completionTensorRowCLM A B (c • a))
          (c • (completionTensorRowCLM A B a).fromCompletion) fun b ↦ by
          simp [← TensorProduct.smul_tmul', UniformSpace.Completion.coe_smul] }
    1 fun a ↦ by
      rw [one_mul]; refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun y ↦ ?_
      refine UniformSpace.Completion.induction_on y
        (isClosed_le ((completionTensorRowCLM A B a).fromCompletion.continuous.norm)
          (continuous_const.mul continuous_norm)) fun b ↦ ?_
      change ‖(completionTensorRowCLM A B a).fromCompletion (b : UniformSpace.Completion B)‖ ≤
        ‖a‖ * ‖(b : UniformSpace.Completion B)‖
      simp [TensorProduct.norm_tmul]

@[simp] private lemma completionTensorBilinAux_apply_coe (a : A) (b : B) :
    completionTensorBilinAux A B a (b : UniformSpace.Completion B) =
      ((a ⊗ₜ[ℂ] b : A ⊗[ℂ] B) : UniformSpace.Completion (A ⊗[ℂ] B)) := by
  change (completionTensorRowCLM A B a).fromCompletion (b : UniformSpace.Completion B) = _; simp

private def completionTensorMap :
    UniformSpace.Completion A ⊗[ℂ] UniformSpace.Completion B →ₗᵢ[ℂ]
      UniformSpace.Completion (A ⊗[ℂ] B) :=
  let F := (completionTensorBilinAux A B).fromCompletion
  (TensorProduct.lift
    { toFun := fun x ↦ (F x).toLinearMap
      map_add' := fun x₁ x₂ ↦ by rw [map_add]; rfl
      map_smul' := fun c x ↦ by rw [map_smul]; rfl }).isometryOfInner fun u v ↦ by
    induction u using TensorProduct.inductionOn with
    | tmul x₁ y₁ =>
      induction v using TensorProduct.inductionOn with
      | tmul x₂ y₂ =>
        change ⟪F x₁ y₁, F x₂ y₂⟫_ℂ = ⟪x₁ ⊗ₜ[ℂ] y₁, x₂ ⊗ₜ[ℂ] y₂⟫_ℂ; rw [TensorProduct.inner_tmul]
        refine UniformSpace.Completion.induction_on₂ x₁ x₂ (isClosed_eq
          (((F.continuous.comp continuous_fst).clm_apply continuous_const).inner
            ((F.continuous.comp continuous_snd).clm_apply continuous_const))
          (continuous_inner.mul continuous_const)) fun a₁ a₂ ↦ ?_
        refine UniformSpace.Completion.induction_on₂ y₁ y₂ (isClosed_eq
          (((F (a₁ : UniformSpace.Completion A)).continuous.comp continuous_fst).inner
            ((F (a₂ : UniformSpace.Completion A)).continuous.comp continuous_snd))
          (continuous_const.mul continuous_inner)) fun b₁ b₂ ↦ by simp [F]
      | add v₁ v₂ hv₁ hv₂ => simp only [map_add, inner_add_right, hv₁, hv₂]
    | add u₁ u₂ hu₁ hu₂ => simp only [map_add, inner_add_left, hu₁, hu₂]

@[simp] private lemma completionTensorMap_coe_tmul (a : A) (b : B) :
    completionTensorMap A B
        ((a : UniformSpace.Completion A) ⊗ₜ[ℂ] (b : UniformSpace.Completion B)) =
      ((a ⊗ₜ[ℂ] b : A ⊗[ℂ] B) : UniformSpace.Completion (A ⊗[ℂ] B)) := by
  change (completionTensorBilinAux A B).fromCompletion (a : _) (b : _) = _; simp

/-- Canonical unitary equivalence identifying $\overline{\overline{A} \otimes \overline{B}}$
with $\overline{A \otimes B}$ for inner product spaces $A$ and $B$. -/
def completionTensorCompletionEquiv :
    UniformSpace.Completion (UniformSpace.Completion A ⊗[ℂ] UniformSpace.Completion B) ≃ₗᵢ[ℂ]
      UniformSpace.Completion (A ⊗[ℂ] B) :=
  LinearIsometryEquiv.ofSurjective (completionTensorMap A B).fromCompletion <| by
    have hd : Dense (Set.range (completionTensorMap A B)) :=
      (UniformSpace.Completion.denseRange_coe (α := A ⊗[ℂ] B)).mono <| by
        rintro _ ⟨w, rfl⟩
        refine ⟨TensorProduct.mapIsometry
          (UniformSpace.Completion.toComplₗᵢ : A →ₗᵢ[ℂ] UniformSpace.Completion A)
          (UniformSpace.Completion.toComplₗᵢ : B →ₗᵢ[ℂ] UniformSpace.Completion B) w, ?_⟩
        induction w using TensorProduct.inductionOn with
        | tmul a b => exact completionTensorMap_coe_tmul A B a b
        | add w₁ w₂ hw₁ hw₂ => rw [map_add, map_add, hw₁, hw₂, ← UniformSpace.Completion.coe_add]
    intro z
    have hcl : IsClosed (Set.range (completionTensorMap A B).fromCompletion) :=
      (completionTensorMap A B).fromCompletion.isometry.isUniformInducing.isComplete_range.isClosed
    refine hcl.closure_subset_iff.mpr ?_ (hd z)
    rintro _ ⟨u, rfl⟩
    exact ⟨(u : UniformSpace.Completion _), (completionTensorMap A B).fromCompletion_apply_coe u⟩

/-- Action of `completionTensorCompletionEquiv` on embedded pure tensors. -/
@[simp] theorem completionTensorCompletionEquiv_coe_tmul (a : A) (b : B) :
    completionTensorCompletionEquiv A B
        ((((a : UniformSpace.Completion A) ⊗ₜ[ℂ] (b : UniformSpace.Completion B) :
            UniformSpace.Completion A ⊗[ℂ] UniformSpace.Completion B) :
          UniformSpace.Completion (UniformSpace.Completion A ⊗[ℂ] UniformSpace.Completion B))) =
      ((a ⊗ₜ[ℂ] b : A ⊗[ℂ] B) : UniformSpace.Completion (A ⊗[ℂ] B)) := by
  change (completionTensorMap A B).fromCompletion
    (((a : UniformSpace.Completion A) ⊗ₜ[ℂ] (b : UniformSpace.Completion B) : _) : _) = _
  rw [LinearIsometry.fromCompletion_apply_coe, completionTensorMap_coe_tmul]

end CompletionTensor

private def tensorFourSwapEquiv
    (A B C D : Type*) [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup C] [InnerProductSpace ℂ C]
    [NormedAddCommGroup D] [InnerProductSpace ℂ D] :
    (A ⊗[ℂ] B) ⊗[ℂ] (C ⊗[ℂ] D) ≃ₗᵢ[ℂ] (A ⊗[ℂ] C) ⊗[ℂ] (B ⊗[ℂ] D) :=
  (TensorProduct.assocIsometry ℂ A B (C ⊗[ℂ] D)).trans <|
    ((TensorProduct.assocIsometry ℂ B C D).symm.lTensor A).trans <|
      (((TensorProduct.commIsometry ℂ B C).rTensor D).lTensor A).trans <|
        ((TensorProduct.assocIsometry ℂ C B D).lTensor A).trans
          (TensorProduct.assocIsometry ℂ A C (B ⊗[ℂ] D)).symm

@[simp] private lemma tensorFourSwapEquiv_tmul
    (A B C D : Type*) [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup C] [InnerProductSpace ℂ C]
    [NormedAddCommGroup D] [InnerProductSpace ℂ D] (a : A) (b : B) (c : C) (d : D) :
    tensorFourSwapEquiv A B C D ((a ⊗ₜ[ℂ] b) ⊗ₜ[ℂ] (c ⊗ₜ[ℂ] d)) =
      (a ⊗ₜ[ℂ] c) ⊗ₜ[ℂ] (b ⊗ₜ[ℂ] d) := by simp [tensorFourSwapEquiv]

private abbrev TensorPowProd (N : ℕ) : Type :=
  SymmetricFock.TensorPow MomentumHilbert N ⊗[ℂ] SymmetricFock.TensorPow OscillatorHilbert N

private def vortexTensorPowZeroEquiv : TensorPowProd 0 ≃ₗᵢ[ℂ] ℂ :=
  (TensorProduct.congrIsometry
    SymmetricFock.TensorPow.zeroEquiv SymmetricFock.TensorPow.zeroEquiv).trans
    (TensorProduct.lidIsometry ℂ ℂ)

private def vortexTensorPowStep₂ (N : ℕ) :
    UniformSpace.Completion (SingleVortexHilbert ⊗[ℂ] TensorCoveringSector N) →ₗᵢ[ℂ]
      UniformSpace.Completion ((MomentumHilbert ⊗[ℂ] OscillatorHilbert) ⊗[ℂ] TensorPowProd N) :=
  (completionTensorCompletionEquiv (MomentumHilbert ⊗[ℂ] OscillatorHilbert)
    (TensorPowProd N)).toLinearIsometry

private def vortexTensorPowStep₃ (N : ℕ) :
    UniformSpace.Completion ((MomentumHilbert ⊗[ℂ] OscillatorHilbert) ⊗[ℂ] TensorPowProd N) →ₗᵢ[ℂ]
      UniformSpace.Completion
        ((MomentumHilbert ⊗[ℂ] SymmetricFock.TensorPow MomentumHilbert N) ⊗[ℂ]
          (OscillatorHilbert ⊗[ℂ] SymmetricFock.TensorPow OscillatorHilbert N)) :=
  (tensorFourSwapEquiv MomentumHilbert OscillatorHilbert
    (SymmetricFock.TensorPow MomentumHilbert N)
    (SymmetricFock.TensorPow OscillatorHilbert N)).toLinearIsometry.completion

private def vortexTensorPowStep₄ (N : ℕ) :
    UniformSpace.Completion
        ((MomentumHilbert ⊗[ℂ] SymmetricFock.TensorPow MomentumHilbert N) ⊗[ℂ]
          (OscillatorHilbert ⊗[ℂ] SymmetricFock.TensorPow OscillatorHilbert N)) →ₗᵢ[ℂ]
      TensorCoveringSector (N + 1) :=
  (TensorProduct.mapIsometry
    (SymmetricFock.TensorPow.succIncl (H := MomentumHilbert) N)
    (SymmetricFock.TensorPow.succIncl (H := OscillatorHilbert) N)).completion

private def vortexTensorPowIsometry :
    ∀ N : ℕ, SymmetricFock.TensorPow SingleVortexHilbert N →ₗᵢ[ℂ] TensorCoveringSector N
  | 0 =>
    (UniformSpace.Completion.toComplₗᵢ : TensorPowProd 0 →ₗᵢ[ℂ] TensorCoveringSector 0).comp
      (vortexTensorPowZeroEquiv.symm.toLinearIsometry.comp
        SymmetricFock.TensorPow.zeroEquiv.toLinearIsometry)
  | N + 1 =>
    (vortexTensorPowStep₄ N).comp <| (vortexTensorPowStep₃ N).comp <|
      (vortexTensorPowStep₂ N).comp
        (TensorProduct.mapIsometry
          (LinearIsometry.id : SingleVortexHilbert →ₗᵢ[ℂ] SingleVortexHilbert)
          (vortexTensorPowIsometry N)).completion

private theorem vortexTensorPowIsometry_purePow :
    ∀ (N : ℕ) (φ : MomentumHilbert) (χ : OscillatorHilbert),
      vortexTensorPowIsometry N (SymmetricFock.TensorPow.purePow N (singleVortexKet φ χ)) =
        (((SymmetricFock.TensorPow.purePow N φ ⊗ₜ[ℂ]
            SymmetricFock.TensorPow.purePow N χ : TensorPowProd N) : TensorCoveringSector N))
  | 0, _, _ => rfl
  | N + 1, φ, χ => by
    let IH := vortexTensorPowIsometry N
    let S₁ := (TensorProduct.mapIsometry
      (LinearIsometry.id : SingleVortexHilbert →ₗᵢ[ℂ] SingleVortexHilbert) IH).completion
    let t₀ : TensorPowProd N :=
      SymmetricFock.TensorPow.purePow N φ ⊗ₜ[ℂ] SymmetricFock.TensorPow.purePow N χ
    let u₀ := SymmetricFock.TensorPow.succIncl N
      (singleVortexKet φ χ ⊗ₜ[ℂ] SymmetricFock.TensorPow.purePow N (singleVortexKet φ χ))
    have h0 : TensorProduct.mapIsometry
        (LinearIsometry.id : SingleVortexHilbert →ₗᵢ[ℂ] SingleVortexHilbert) IH
        (singleVortexKet φ χ ⊗ₜ[ℂ] SymmetricFock.TensorPow.purePow N (singleVortexKet φ χ)) =
        (((φ ⊗ₜ[ℂ] χ : MomentumHilbert ⊗[ℂ] OscillatorHilbert) : SingleVortexHilbert) ⊗ₜ[ℂ]
          (t₀ : TensorCoveringSector N)) := by
      change singleVortexKet φ χ ⊗ₜ[ℂ] IH _ = _
      rw [vortexTensorPowIsometry_purePow N φ χ, singleVortexKet_def]
    have h1 := ((TensorProduct.mapIsometry
      (LinearIsometry.id : SingleVortexHilbert →ₗᵢ[ℂ] SingleVortexHilbert)
      IH).completion_apply_coe _).trans (congrArg
        (UniformSpace.Completion.toComplₗᵢ :
          SingleVortexHilbert ⊗[ℂ] TensorCoveringSector N →ₗᵢ[ℂ] UniformSpace.Completion _) h0)
    have h2 := (congrArg (vortexTensorPowStep₂ N) (show S₁ u₀ = _ from h1)).trans
      (completionTensorCompletionEquiv_coe_tmul _ _ (φ ⊗ₜ[ℂ] χ) t₀)
    have h3 := (congrArg (vortexTensorPowStep₃ N) h2).trans <|
      ((tensorFourSwapEquiv MomentumHilbert OscillatorHilbert
        (SymmetricFock.TensorPow MomentumHilbert N)
        (SymmetricFock.TensorPow OscillatorHilbert N)).toLinearIsometry.completion_apply_coe
        ((φ ⊗ₜ[ℂ] χ) ⊗ₜ[ℂ] t₀)).trans
        (congrArg (UniformSpace.Completion.toComplₗᵢ :
          ((MomentumHilbert ⊗[ℂ] SymmetricFock.TensorPow MomentumHilbert N) ⊗[ℂ]
            (OscillatorHilbert ⊗[ℂ] SymmetricFock.TensorPow OscillatorHilbert N)) →ₗᵢ[ℂ]
            UniformSpace.Completion _)
          (tensorFourSwapEquiv_tmul _ _ _ _ φ χ _ _))
    exact (congrArg (vortexTensorPowStep₄ N) h3).trans <|
      (TensorProduct.mapIsometry
        (SymmetricFock.TensorPow.succIncl (H := MomentumHilbert) N)
        (SymmetricFock.TensorPow.succIncl (H := OscillatorHilbert) N)).completion_apply_coe _

private theorem surjective_vortexTensorPowIsometry (N : ℕ) :
    Function.Surjective (vortexTensorPowIsometry N) := by
  induction N with
  | zero =>
    refine surjective_of_complete_denseRange (vortexTensorPowIsometry 0) fun z ↦
      UniformSpace.Completion.induction_on z isClosed_closure fun y ↦
        subset_closure ⟨SymmetricFock.TensorPow.zeroEquiv.symm (vortexTensorPowZeroEquiv y), ?_⟩
    change ((vortexTensorPowZeroEquiv.symm (SymmetricFock.TensorPow.zeroEquiv
      (SymmetricFock.TensorPow.zeroEquiv.symm (vortexTensorPowZeroEquiv y))) :
        TensorPowProd 0) : TensorCoveringSector 0) = (y : TensorCoveringSector 0)
    simp
  | succ N hIH =>
    have hS₁ := surjective_completion_of_denseRange
      (TensorProduct.mapIsometry
        (LinearIsometry.id : SingleVortexHilbert →ₗᵢ[ℂ] SingleVortexHilbert)
        (vortexTensorPowIsometry N))
      (denseRange_mapIsometry_of_denseRange Function.surjective_id.denseRange hIH.denseRange)
    have hS₂ : Function.Surjective (vortexTensorPowStep₂ N) :=
      (completionTensorCompletionEquiv _ _).surjective
    have hS₃ : Function.Surjective (vortexTensorPowStep₃ N) :=
      surjective_completion_of_denseRange _ (tensorFourSwapEquiv _ _ _ _).surjective.denseRange
    have hS₄ : Function.Surjective (vortexTensorPowStep₄ N) :=
      surjective_completion_of_denseRange _
        (denseRange_mapIsometry_of_denseRange (SymmetricFock.TensorPow.denseRange_succIncl N)
          (SymmetricFock.TensorPow.denseRange_succIncl N))
    exact hS₄.comp (hS₃.comp (hS₂.comp hS₁))

/-- Unitary equivalence between `SymmetricFock.TensorPow SingleVortexHilbert N` and
`TensorCoveringSector N`. -/
def vortexTensorPowEquiv (N : ℕ) :
    SymmetricFock.TensorPow SingleVortexHilbert N ≃ₗᵢ[ℂ] TensorCoveringSector N :=
  LinearIsometryEquiv.ofSurjective (vortexTensorPowIsometry N)
    (surjective_vortexTensorPowIsometry N)

/-- Action of `vortexTensorPowEquiv N` on pure tensor powers of product kets. -/
@[simp] theorem vortexTensorPowEquiv_purePow (N : ℕ) (φ : MomentumHilbert)
    (χ : OscillatorHilbert) :
    vortexTensorPowEquiv N (SymmetricFock.TensorPow.purePow N (singleVortexKet φ χ)) =
      (((SymmetricFock.TensorPow.purePow N φ ⊗ₜ[ℂ] SymmetricFock.TensorPow.purePow N χ :
          SymmetricFock.TensorPow MomentumHilbert N ⊗[ℂ]
            SymmetricFock.TensorPow OscillatorHilbert N) : TensorCoveringSector N)) :=
  vortexTensorPowIsometry_purePow N φ χ

/-- Isometric embedding of `VortexSector N` into `TensorCoveringSector N` extending
$\mathrm{symPow}\,N\,(\varphi \otimes \chi) \mapsto
\mathrm{purePow}\,N\,\varphi \otimes \mathrm{purePow}\,N\,\chi$. -/
def vortexSectorToTensorCovering (N : ℕ) : VortexSector N →ₗᵢ[ℂ] TensorCoveringSector N :=
  (vortexTensorPowEquiv N).toLinearIsometry.comp
    (SymmetricFock.symSubmodule SingleVortexHilbert N).subtypeₗᵢ

/-- Unfolding lemma for `vortexSectorToTensorCovering`. -/
theorem vortexSectorToTensorCovering_def (N : ℕ) :
    vortexSectorToTensorCovering N =
      (vortexTensorPowEquiv N).toLinearIsometry.comp
        (SymmetricFock.symSubmodule SingleVortexHilbert N).subtypeₗᵢ := by rfl

/-- Action of `vortexSectorToTensorCovering N` on symmetric powers of product kets. -/
@[simp] theorem vortexSectorToTensorCovering_symPow (N : ℕ) (φ : MomentumHilbert)
    (χ : OscillatorHilbert) :
    vortexSectorToTensorCovering N (SymmetricFock.symPow N (singleVortexKet φ χ)) =
      (((SymmetricFock.TensorPow.purePow N φ ⊗ₜ[ℂ] SymmetricFock.TensorPow.purePow N χ :
          SymmetricFock.TensorPow MomentumHilbert N ⊗[ℂ]
            SymmetricFock.TensorPow OscillatorHilbert N) : TensorCoveringSector N)) := by
  change vortexTensorPowEquiv N ((SymmetricFock.symPow N (singleVortexKet φ χ) : VortexSector N) :
    SymmetricFock.TensorPow SingleVortexHilbert N) = _
  rw [SymmetricFock.coe_symPow, vortexTensorPowEquiv_purePow]

private abbrev SymProdAlg (N : ℕ) : Type :=
  SymmetricFock.SymSector MomentumHilbert N ⊗[ℂ] SymmetricFock.SymSector OscillatorHilbert N

private lemma mem_closedSubmodule_symProd_of_symPow {N : ℕ}
    (K : Submodule ℂ (SymProdSector N)) (hK : IsClosed (K : Set (SymProdSector N)))
    (hgen : ∀ (φ : MomentumHilbert) (χ : OscillatorHilbert),
      (((SymmetricFock.symPow N φ ⊗ₜ[ℂ] SymmetricFock.symPow N χ : SymProdAlg N) :
        SymProdSector N)) ∈ K)
    (x : SymProdSector N) : x ∈ K := by
  refine UniformSpace.Completion.induction_on x hK fun z ↦ ?_
  induction z using TensorProduct.inductionOn with
  | tmul u v =>
    let L₁ : SymmetricFock.SymSector MomentumHilbert N →ₗ[ℂ] SymProdSector N :=
      (UniformSpace.Completion.toComplₗᵢ : SymProdAlg N →ₗᵢ[ℂ] SymProdSector N).toLinearMap.comp
        ((TensorProduct.mk ℂ _ _).flip v)
    have hc₁ : Continuous L₁ :=
      (UniformSpace.Completion.continuous_coe (SymProdAlg N)).comp
        (TensorProduct.continuous_tmul.comp (continuous_id.prodMk continuous_const))
    have hs₁ : Submodule.span ℂ (Set.range (SymmetricFock.symPow N)) ≤ K.comap L₁ :=
      Submodule.span_le.mpr <| by
        rintro _ ⟨φ, rfl⟩
        let L₂ : SymmetricFock.SymSector OscillatorHilbert N →ₗ[ℂ] SymProdSector N :=
          (UniformSpace.Completion.toComplₗᵢ : SymProdAlg N →ₗᵢ[ℂ] SymProdSector N).toLinearMap.comp
            (TensorProduct.mk ℂ _ _ (SymmetricFock.symPow N φ))
        have hc₂ : Continuous L₂ :=
          (UniformSpace.Completion.continuous_coe (SymProdAlg N)).comp
            (TensorProduct.continuous_tmul.comp (continuous_const.prodMk continuous_id))
        have hs₂ : Submodule.span ℂ (Set.range (SymmetricFock.symPow N)) ≤ K.comap L₂ :=
          Submodule.span_le.mpr (by rintro _ ⟨χ, rfl⟩; exact hgen φ χ)
        exact (hK.preimage hc₂).closure_subset_iff.mpr (SetLike.coe_subset_coe.mpr hs₂)
          (SymmetricFock.dense_span_range_symPow N v)
    exact (hK.preimage hc₁).closure_subset_iff.mpr (SetLike.coe_subset_coe.mpr hs₁)
      (SymmetricFock.dense_span_range_symPow N u)
  | add z₁ z₂ hz₁ hz₂ =>
    rw [UniformSpace.Completion.coe_add]; exact K.add_mem hz₁ hz₂

private def symProdRawToTensorPow (N : ℕ) :
    SymProdSector N →ₗᵢ[ℂ] SymmetricFock.TensorPow SingleVortexHilbert N :=
  (vortexTensorPowEquiv N).symm.toLinearIsometry.comp
    (TensorProduct.mapInclIsometry (SymmetricFock.symSubmodule MomentumHilbert N)
      (SymmetricFock.symSubmodule OscillatorHilbert N)).completion

private lemma symProdRawToTensorPow_symPow (N : ℕ) (φ : MomentumHilbert) (χ : OscillatorHilbert) :
    symProdRawToTensorPow N (((SymmetricFock.symPow N φ ⊗ₜ[ℂ] SymmetricFock.symPow N χ :
      SymProdAlg N) : SymProdSector N)) =
      SymmetricFock.TensorPow.purePow N (singleVortexKet φ χ) := by
  change (vortexTensorPowEquiv N).symm ((TensorProduct.mapInclIsometry _ _).completion
    (((SymmetricFock.symPow N φ ⊗ₜ[ℂ] SymmetricFock.symPow N χ : SymProdAlg N) :
      SymProdSector N))) = _
  rw [LinearIsometry.completion_apply_coe, TensorProduct.mapInclIsometry_apply]
  change (vortexTensorPowEquiv N).symm
    (((((SymmetricFock.symPow N φ : SymmetricFock.SymSector MomentumHilbert N) :
        SymmetricFock.TensorPow MomentumHilbert N) ⊗ₜ[ℂ]
      ((SymmetricFock.symPow N χ : SymmetricFock.SymSector OscillatorHilbert N) :
        SymmetricFock.TensorPow OscillatorHilbert N) : TensorPowProd N) :
      TensorCoveringSector N)) = _
  rw [SymmetricFock.coe_symPow, SymmetricFock.coe_symPow, ← vortexTensorPowEquiv_purePow,
    LinearIsometryEquiv.symm_apply_apply]

private lemma symProdRawToTensorPow_mem_symSubmodule (N : ℕ) (x : SymProdSector N) :
    symProdRawToTensorPow N x ∈ SymmetricFock.symSubmodule SingleVortexHilbert N :=
  mem_closedSubmodule_symProd_of_symPow
    ((SymmetricFock.symSubmodule SingleVortexHilbert N).comap (symProdRawToTensorPow N).toLinearMap)
    ((SymmetricFock.instIsClosedSymSubmodule N).preimage (symProdRawToTensorPow N).continuous)
    (fun φ χ ↦ by
      change symProdRawToTensorPow N _ ∈ SymmetricFock.symSubmodule SingleVortexHilbert N
      rw [symProdRawToTensorPow_symPow]
      exact SymmetricFock.purePow_mem_symSubmodule N (singleVortexKet φ χ)) x

/-- Isometric embedding of `SymProdSector N` into `VortexSector N` extending
$\mathrm{symPow}\,N\,\varphi \otimes \mathrm{symPow}\,N\,\chi \mapsto
\mathrm{symPow}\,N\,(\varphi \otimes \chi)$. -/
def symProdSectorToVortexSector (N : ℕ) : SymProdSector N →ₗᵢ[ℂ] VortexSector N where
  toLinearMap := (symProdRawToTensorPow N).toLinearMap.codRestrict
    (SymmetricFock.symSubmodule SingleVortexHilbert N) (symProdRawToTensorPow_mem_symSubmodule N)
  norm_map' x := (symProdRawToTensorPow N).norm_map x

/-- Coercion formula for `symProdSectorToVortexSector N` in `SymmetricFock.TensorPow`. -/
theorem coe_symProdSectorToVortexSector (N : ℕ) (x : SymProdSector N) :
    (symProdSectorToVortexSector N x : SymmetricFock.TensorPow SingleVortexHilbert N) =
      (vortexTensorPowEquiv N).symm ((TensorProduct.mapInclIsometry
        (SymmetricFock.symSubmodule MomentumHilbert N)
        (SymmetricFock.symSubmodule OscillatorHilbert N)).completion x) := by rfl

/-- Action of `symProdSectorToVortexSector N` on pure tensors of symmetric powers. -/
@[simp] theorem symProdSectorToVortexSector_symPow (N : ℕ) (φ : MomentumHilbert)
    (χ : OscillatorHilbert) :
    symProdSectorToVortexSector N (((SymmetricFock.symPow N φ ⊗ₜ[ℂ] SymmetricFock.symPow N χ :
      SymmetricFock.SymSector MomentumHilbert N ⊗[ℂ]
        SymmetricFock.SymSector OscillatorHilbert N) : SymProdSector N)) =
      SymmetricFock.symPow N (singleVortexKet φ χ) := by
  ext; change symProdRawToTensorPow N _ = _
  rw [symProdRawToTensorPow_symPow, SymmetricFock.coe_symPow]

/-- Isometric embedding of `SymProdSector N` into `CoveringFockSpace`. -/
def symProdSectorToCovering (N : ℕ) : SymProdSector N →ₗᵢ[ℂ] CoveringFockSpace :=
  (TensorProduct.mapIsometry (SymmetricFock.sectorIncl (H := MomentumHilbert) N)
    (SymmetricFock.sectorIncl (H := OscillatorHilbert) N)).completion

/-- Unfolding lemma for `symProdSectorToCovering`. -/
theorem symProdSectorToCovering_def (N : ℕ) :
    symProdSectorToCovering N = (TensorProduct.mapIsometry
      (SymmetricFock.sectorIncl (H := MomentumHilbert) N)
      (SymmetricFock.sectorIncl (H := OscillatorHilbert) N)).completion := by rfl

/-- Action of `symProdSectorToCovering N` on embedded pure sector tensors. -/
@[simp] theorem symProdSectorToCovering_coe_tmul (N : ℕ)
    (u : SymmetricFock.SymSector MomentumHilbert N)
    (v : SymmetricFock.SymSector OscillatorHilbert N) :
    symProdSectorToCovering N (((u ⊗ₜ[ℂ] v : SymmetricFock.SymSector MomentumHilbert N ⊗[ℂ]
      SymmetricFock.SymSector OscillatorHilbert N) : SymProdSector N)) =
      (((SymmetricFock.sectorIncl N u ⊗ₜ[ℂ] SymmetricFock.sectorIncl N v :
          SymmetricFock.SymFock MomentumHilbert ⊗[ℂ] SymmetricFock.SymFock OscillatorHilbert) :
        CoveringFockSpace)) := by
  rw [symProdSectorToCovering_def, LinearIsometry.completion_apply_coe]; rfl

/-- Orthogonal symmetrization projection from `VortexSector N` onto `SymProdSector N`. -/
def vortexSectorToSymProdProj (N : ℕ) : VortexSector N →L[ℂ] SymProdSector N :=
  (symProdSectorToVortexSector N).toContinuousLinearMap.adjoint

/-- Unfolding lemma for `vortexSectorToSymProdProj`. -/
theorem vortexSectorToSymProdProj_def (N : ℕ) :
    vortexSectorToSymProdProj N =
      (symProdSectorToVortexSector N).toContinuousLinearMap.adjoint := by rfl

/-- `vortexSectorToSymProdProj N` is a contraction of operator norm at most $1$. -/
theorem norm_vortexSectorToSymProdProj_le (N : ℕ) : ‖vortexSectorToSymProdProj N‖ ≤ 1 := by
  rw [vortexSectorToSymProdProj_def, ContinuousLinearMap.adjoint.norm_map]
  exact (symProdSectorToVortexSector N).norm_toContinuousLinearMap_le

/-- Action of `vortexSectorToSymProdProj N` on symmetric powers of product kets. -/
@[simp] theorem vortexSectorToSymProdProj_symPow (N : ℕ) (φ : MomentumHilbert)
    (χ : OscillatorHilbert) :
    vortexSectorToSymProdProj N (SymmetricFock.symPow N (singleVortexKet φ χ)) =
      (((SymmetricFock.symPow N φ ⊗ₜ[ℂ] SymmetricFock.symPow N χ :
          SymmetricFock.SymSector MomentumHilbert N ⊗[ℂ]
            SymmetricFock.SymSector OscillatorHilbert N) : SymProdSector N)) := by
  rw [← symProdSectorToVortexSector_symPow N φ χ]; refine ext_inner_left ℂ fun y ↦ ?_
  rw [vortexSectorToSymProdProj_def, ContinuousLinearMap.adjoint_inner_right]
  exact (symProdSectorToVortexSector N).inner_map_map y _

private theorem surjective_symProdSectorToVortexSector_zero :
    Function.Surjective (symProdSectorToVortexSector 0) := fun ψ ↦ by
  have h0 : ψ = SymmetricFock.symSectorZeroEquiv ψ •
      SymmetricFock.symPow 0 (singleVortexKet 0 0) :=
    SymmetricFock.symSectorZeroEquiv.injective (by simp)
  rw [h0, ← symProdSectorToVortexSector_symPow 0 0 0, ← map_smul]; exact ⟨_, rfl⟩

/-- Unitary equivalence in the vacuum sector `VortexSector 0 ≃ₗᵢ[ℂ] SymProdSector 0`. -/
def vortexSectorZeroEquivSymProd : VortexSector 0 ≃ₗᵢ[ℂ] SymProdSector 0 :=
  (LinearIsometryEquiv.ofSurjective (symProdSectorToVortexSector 0)
    surjective_symProdSectorToVortexSector_zero).symm

/-- Inverse evaluation of `vortexSectorZeroEquivSymProd`. -/
@[simp] theorem vortexSectorZeroEquivSymProd_symm_apply (x : SymProdSector 0) :
    vortexSectorZeroEquivSymProd.symm x = symProdSectorToVortexSector 0 x := by rfl

/-- Action of `vortexSectorZeroEquivSymProd` on vacuum symmetric powers. -/
@[simp] theorem vortexSectorZeroEquivSymProd_symPow (φ : MomentumHilbert)
    (χ : OscillatorHilbert) :
    vortexSectorZeroEquivSymProd (SymmetricFock.symPow 0 (singleVortexKet φ χ)) =
      (((SymmetricFock.symPow 0 φ ⊗ₜ[ℂ] SymmetricFock.symPow 0 χ :
          SymmetricFock.SymSector MomentumHilbert 0 ⊗[ℂ]
            SymmetricFock.SymSector OscillatorHilbert 0) : SymProdSector 0)) := by
  apply vortexSectorZeroEquivSymProd.symm.injective
  rw [LinearIsometryEquiv.symm_apply_apply, vortexSectorZeroEquivSymProd_symm_apply,
    symProdSectorToVortexSector_symPow]

private theorem surjective_symProdSectorToVortexSector_one :
    Function.Surjective (symProdSectorToVortexSector 1) := fun ψ ↦ by
  let R := LinearMap.range (symProdSectorToVortexSector 1).toLinearMap
  have hcl : IsClosed (R : Set (VortexSector 1)) :=
    (symProdSectorToVortexSector 1).isometry.isUniformInducing.isComplete_range.isClosed
  suffices ψ ∈ R from this
  refine hcl.closure_subset_iff.mpr (SetLike.coe_subset_coe.mpr (Submodule.span_le.mpr ?_))
    (SymmetricFock.dense_span_range_symPow 1 ψ)
  rintro _ ⟨f, rfl⟩
  let S : SingleVortexHilbert →L[ℂ] VortexSector 1 := LinearMap.mkContinuous
    { toFun := fun g ↦ SymmetricFock.symPow 1 g
      map_add' := fun g₁ g₂ ↦ by
        ext; simp [SymmetricFock.coe_symPow, SymmetricFock.TensorPow.purePow_succ,
          SymmetricFock.TensorPow.purePow_zero, TensorProduct.add_tmul]
      map_smul' := fun c g ↦ by rw [RingHom.id_apply, SymmetricFock.symPow_smul, pow_one] }
    1 fun g ↦ by
      change ‖SymmetricFock.symPow 1 g‖ ≤ 1 * ‖g‖; rw [SymmetricFock.norm_symPow, pow_one, one_mul]
  change S f ∈ (R : Set (VortexSector 1))
  refine (hcl.preimage S.continuous).closure_subset_iff.mpr ?_
    (UniformSpace.Completion.denseRange_coe f)
  rintro _ ⟨w, rfl⟩; induction w using TensorProduct.inductionOn with
  | tmul φ χ =>
    change SymmetricFock.symPow 1
      (((φ ⊗ₜ[ℂ] χ : MomentumHilbert ⊗[ℂ] OscillatorHilbert) : SingleVortexHilbert)) ∈ R
    rw [coe_tmul_eq_singleVortexKet]; exact ⟨_, symProdSectorToVortexSector_symPow 1 φ χ⟩
  | add w₁ w₂ hw₁ hw₂ =>
    change S (((w₁ + w₂ : MomentumHilbert ⊗[ℂ] OscillatorHilbert) : SingleVortexHilbert)) ∈ R
    rw [UniformSpace.Completion.coe_add, map_add]; exact R.add_mem hw₁ hw₂

/-- Unitary equivalence in the $1$-vortex sector `VortexSector 1 ≃ₗᵢ[ℂ] SymProdSector 1`. -/
def vortexSectorOneEquivSymProd : VortexSector 1 ≃ₗᵢ[ℂ] SymProdSector 1 :=
  (LinearIsometryEquiv.ofSurjective (symProdSectorToVortexSector 1)
    surjective_symProdSectorToVortexSector_one).symm

/-- Inverse evaluation of `vortexSectorOneEquivSymProd`. -/
@[simp] theorem vortexSectorOneEquivSymProd_symm_apply (x : SymProdSector 1) :
    vortexSectorOneEquivSymProd.symm x = symProdSectorToVortexSector 1 x := by rfl

/-- Action of `vortexSectorOneEquivSymProd` on $1$-particle symmetric powers of product kets. -/
@[simp] theorem vortexSectorOneEquivSymProd_symPow (φ : MomentumHilbert)
    (χ : OscillatorHilbert) :
    vortexSectorOneEquivSymProd (SymmetricFock.symPow 1 (singleVortexKet φ χ)) =
      (((SymmetricFock.symPow 1 φ ⊗ₜ[ℂ] SymmetricFock.symPow 1 χ :
          SymmetricFock.SymSector MomentumHilbert 1 ⊗[ℂ]
            SymmetricFock.SymSector OscillatorHilbert 1) : SymProdSector 1)) := by
  apply vortexSectorOneEquivSymProd.symm.injective
  rw [LinearIsometryEquiv.symm_apply_apply, vortexSectorOneEquivSymProd_symm_apply,
    symProdSectorToVortexSector_symPow]

private lemma inner_symPow_two_diff_self (x y : SingleVortexHilbert)
    (hxx : ⟪x, x⟫_ℂ = 1) (hyy : ⟪y, y⟫_ℂ = 1) (hxy : ⟪x, y⟫_ℂ = 0) (hyx : ⟪y, x⟫_ℂ = 0) :
    ⟪SymmetricFock.symPow 2 (x + y) - SymmetricFock.symPow 2 (x - y),
      SymmetricFock.symPow 2 (x + y) - SymmetricFock.symPow 2 (x - y)⟫_ℂ = 8 := by
  rw [inner_sub_left, inner_sub_right, inner_sub_right]
  simp only [SymmetricFock.inner_symPow, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, hxx, hyy, hxy, hyx]; norm_num

private lemma inner_symPow_two_diff_orth (x₁ y₁ x₂ y₂ : SingleVortexHilbert)
    (h11 : ⟪x₁, x₂⟫_ℂ = 0) (h12 : ⟪x₁, y₂⟫_ℂ = 0) (h21 : ⟪y₁, x₂⟫_ℂ = 0) (h22 : ⟪y₁, y₂⟫_ℂ = 0) :
    ⟪SymmetricFock.symPow 2 (x₁ + y₁) - SymmetricFock.symPow 2 (x₁ - y₁),
      SymmetricFock.symPow 2 (x₂ + y₂) - SymmetricFock.symPow 2 (x₂ - y₂)⟫_ℂ = 0 := by
  rw [inner_sub_left, inner_sub_right, inner_sub_right]
  simp only [SymmetricFock.inner_symPow, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, h11, h12, h21, h22]; norm_num

private lemma eq_zero_of_inner_symPow_tmul_zero {N : ℕ} {w : SymProdSector N}
    (hw : ∀ (φ : MomentumHilbert) (χ : OscillatorHilbert),
      ⟪(((SymmetricFock.symPow N φ ⊗ₜ[ℂ] SymmetricFock.symPow N χ : SymProdAlg N) :
        SymProdSector N)), w⟫_ℂ = 0) : w = 0 := by
  refine ext_inner_right ℂ fun y ↦ ?_; rw [inner_zero_left]
  exact mem_closedSubmodule_symProd_of_symPow (LinearMap.ker (innerSL ℂ w).toLinearMap)
    (isClosed_eq (innerSL ℂ w).continuous continuous_const)
    (fun φ χ ↦ inner_eq_zero_symm.mp (hw φ χ)) y

private def normOneBallLp (x : EuclideanSpace ℝ (Fin 3)) : MomentumHilbert :=
  MeasureTheory.indicatorConstLp 2 measurableSet_ball
    (MeasureTheory.measure_ball_lt_top (x := x) (r := 1)).ne
    (((Real.sqrt ((volume : Measure (EuclideanSpace ℝ (Fin 3))).real
      (Metric.ball x 1)))⁻¹ : ℝ) : ℂ)

private lemma norm_normOneBallLp (x : EuclideanSpace ℝ (Fin 3)) : ‖normOneBallLp x‖ = 1 := by
  have hpos : 0 < Real.sqrt ((volume : Measure (EuclideanSpace ℝ (Fin 3))).real
      (Metric.ball x 1)) :=
    Real.sqrt_pos.mpr (ENNReal.toReal_pos
      (Metric.isOpen_ball.measure_pos volume ⟨x, Metric.mem_ball_self zero_lt_one⟩).ne'
      MeasureTheory.measure_ball_lt_top.ne)
  rw [normOneBallLp, MeasureTheory.norm_indicatorConstLp (by norm_num) (by norm_num),
    Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), ENNReal.toReal_ofNat,
    ← Real.sqrt_eq_rpow]
  exact inv_mul_cancel₀ hpos.ne'

private lemma normOneBallLp_coeFn (x : EuclideanSpace ℝ (Fin 3)) :
    (normOneBallLp x : EuclideanSpace ℝ (Fin 3) → ℂ) =ᵐ[volume]
      (Metric.ball x 1).indicator (fun _ ↦
        (((Real.sqrt ((volume : Measure (EuclideanSpace ℝ (Fin 3))).real
          (Metric.ball x 1)))⁻¹ : ℝ) : ℂ)) :=
  MeasureTheory.indicatorConstLp_coeFn

/-- Nonexistence of a linear isometry from `VortexSector 2` into `SymProdSector 2` extending
$\mathrm{symPow}\,2\,(\varphi \otimes \chi) \mapsto
\mathrm{symPow}\,2\,\varphi \otimes \mathrm{symPow}\,2\,\chi$: the antisymmetric-times-antisymmetric
$2$-vortex state $(\varphi_1 \otimes \chi_1) \vee (\varphi_2 \otimes \chi_2) -
(\varphi_1 \otimes \chi_2) \vee (\varphi_2 \otimes \chi_1) \in \mathrm{Sym}^2(\boldsymbol{H}_1)$
has strictly positive norm while being orthogonal to all product symmetric powers. -/
theorem not_exists_isometry_vortexSector_two_to_symCovering :
    ¬ ∃ T : VortexSector 2 →ₗᵢ[ℂ] SymProdSector 2,
      ∀ (φ : MomentumHilbert) (χ : OscillatorHilbert),
        T (SymmetricFock.symPow 2 (singleVortexKet φ χ)) =
          (((SymmetricFock.symPow 2 φ ⊗ₜ[ℂ] SymmetricFock.symPow 2 χ :
              SymmetricFock.SymSector MomentumHilbert 2 ⊗[ℂ]
                SymmetricFock.SymSector OscillatorHilbert 2) : SymProdSector 2)) := by
  rintro ⟨T, hT⟩
  let x₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![3, 0, 0]
  have hdisj : Disjoint (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) (Metric.ball x₀ 1) := by
    rw [Set.disjoint_left]; intro p hp₁ hp₂
    rw [Metric.mem_ball, dist_zero_right] at hp₁; rw [Metric.mem_ball] at hp₂
    have hnorm3 : ‖x₀‖ = 3 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.real_norm_sq_eq]
      simp [x₀, Fin.sum_univ_three]
    have htri : ‖x₀‖ ≤ dist p x₀ + ‖p‖ := by
      calc ‖x₀‖ = dist x₀ 0 := (dist_zero_right x₀).symm
        _ ≤ dist x₀ p + dist p 0 := dist_triangle x₀ p 0
        _ = dist p x₀ + ‖p‖ := by rw [dist_comm x₀ p, dist_zero_right]
    linarith
  let φ₁ : MomentumHilbert := normOneBallLp 0; let φ₂ : MomentumHilbert := normOneBallLp x₀
  have hφ₁_norm : ‖φ₁‖ = 1 := norm_normOneBallLp 0
  have hφ₂_norm : ‖φ₂‖ = 1 := norm_normOneBallLp x₀
  have hφ₁₂_inner : ⟪φ₁, φ₂⟫_ℂ = 0 := by
    rw [MeasureTheory.L2.inner_def]; refine integral_eq_zero_of_ae ?_
    filter_upwards [normOneBallLp_coeFn 0, normOneBallLp_coeFn x₀] with p hp₁ hp₂
    change ⟪(normOneBallLp 0 : EuclideanSpace ℝ (Fin 3) → ℂ) p,
      (normOneBallLp x₀ : EuclideanSpace ℝ (Fin 3) → ℂ) p⟫_ℂ = 0
    rw [hp₁, hp₂]
    by_cases hp : p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1
    · simp [Set.indicator_of_notMem (Set.disjoint_left.mp hdisj hp)]
    · simp [Set.indicator_of_notMem hp]
  have hφ₂₁_inner : ⟪φ₂, φ₁⟫_ℂ = 0 := by rw [← inner_conj_symm, hφ₁₂_inner, map_zero]
  let u₁ := singleVortexKet φ₁ (oscKet 0); let u₂ := singleVortexKet φ₂ (oscKet 1)
  let a := singleVortexKet φ₁ (oscKet 1); let b := singleVortexKet φ₂ (oscKet 0)
  let d₁ : VortexSector 2 := SymmetricFock.symPow 2 (u₁ + u₂) - SymmetricFock.symPow 2 (u₁ - u₂)
  let d₂ : VortexSector 2 := SymmetricFock.symPow 2 (a + b) - SymmetricFock.symPow 2 (a - b)
  let z : VortexSector 2 := d₁ - d₂
  have hz_orth : ∀ (φ : MomentumHilbert) (χ : OscillatorHilbert),
      ⟪SymmetricFock.symPow 2 (singleVortexKet φ χ), z⟫_ℂ = 0 := fun φ χ ↦ by
    simp only [z, d₁, d₂, inner_sub_right, SymmetricFock.inner_symPow, inner_add_right,
      u₁, u₂, a, b, inner_singleVortexKet]; ring
  have hz_norm_sq : ⟪z, z⟫_ℂ = 16 := by
    have hd₁ : ⟪d₁, d₁⟫_ℂ = 8 := inner_symPow_two_diff_self u₁ u₂ (by simp [u₁, hφ₁_norm])
      (by simp [u₂, hφ₂_norm]) (by simp [u₁, u₂, hφ₁₂_inner]) (by simp [u₁, u₂, hφ₂₁_inner])
    have hd₂ : ⟪d₂, d₂⟫_ℂ = 8 := inner_symPow_two_diff_self a b (by simp [a, hφ₁_norm])
      (by simp [b, hφ₂_norm]) (by simp [a, b, hφ₁₂_inner]) (by simp [a, b, hφ₂₁_inner])
    have hd₁₂ : ⟪d₁, d₂⟫_ℂ = 0 := inner_symPow_two_diff_orth u₁ u₂ a b (by simp [u₁, a])
      (by simp [u₁, b, hφ₁₂_inner]) (by simp [u₂, a, hφ₂₁_inner]) (by simp [u₂, b])
    have hd₂₁ : ⟪d₂, d₁⟫_ℂ = 0 := by rw [← inner_conj_symm, hd₁₂, map_zero]
    have hsub : ∀ p q : VortexSector 2,
        ⟪p - q, p - q⟫_ℂ = ⟪p, p⟫_ℂ - ⟪p, q⟫_ℂ - (⟪q, p⟫_ℂ - ⟪q, q⟫_ℂ) :=
      fun p q ↦ by rw [inner_sub_left, inner_sub_right, inner_sub_right]
    change ⟪d₁ - d₂, d₁ - d₂⟫_ℂ = 16; rw [hsub d₁ d₂, hd₁, hd₂, hd₁₂, hd₂₁]; norm_num
  have hTz_zero : T z = 0 := eq_zero_of_inner_symPow_tmul_zero fun φ χ ↦ by
    rw [← hT φ χ]; exact (T.inner_map_map _ z).trans (hz_orth φ χ)
  have h16 : (16 : ℂ) = 0 := hz_norm_sq.symm.trans ((T.inner_map_map z z).symm.trans
    (by rw [hTz_zero, inner_zero_left]))
  norm_num at h16

end CoveringEmbeddings

end Papers.arxiv_2303_05908

end
