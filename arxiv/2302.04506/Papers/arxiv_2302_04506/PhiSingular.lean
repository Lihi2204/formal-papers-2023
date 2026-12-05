module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel González, Margot Salas-Brown, "Two
   classes of operators related to the perturbation classes problem", arXiv:2302.04506,
   https://arxiv.org/abs/2302.04506v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04506.Defs
public import PaperLib.Analysis.BanachUniversality.SeparableUniversal

import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.Analysis.Normed.Operator.ClosedRange

/-!
# $\Phi$-Singular Operators and the Perturbation Class $P\Phi_+$

Formalizes Section 3 of Manuel González and Margot Salas-Brown, *"Two classes of operators related
to the perturbation classes problem"* (`arXiv:2302.04506v1`), establishing the basic inclusion,
closedness, equality, injectivity, and counterexample results for $\Phi$-singular operators
$\Phi\mathcal{S}(X, Y)$ and the upper semi-Fredholm perturbation class $P\Phi_+(X, Y)$.

## Main declarations

* `isStrictlySingular_subset_phiSingular`, `phiSingular_subset_pPhiPos`, `proposition_3_2`:
  the chain of inclusions $\mathcal{SS}(X, Y) \subseteq \Phi\mathcal{S}(X, Y) \subseteq
  P\Phi_+(X, Y)$ between Banach spaces.
* `proposition_3_3`: norm-closedness of $\Phi\mathcal{S}(X, Y)$ in $\mathcal{L}(X, Y)$.
* `theorem_3_4_part1`, `theorem_3_4_part2`, `theorem_3_4`: equality
  $\Phi\mathcal{S}(X, Y) = P\Phi_+(X, Y)$ when $Y \times Y \simeq_L Y$, and
  $\Phi\mathcal{S}(X, Y) = \mathcal{SS}(X, Y)$ when every closed infinite-dimensional subspace of
  $X$ contains a closed infinite-dimensional subspace $N$ such that $X / N$ embeds into $Y$.
* `corollary_3_5`: $\Phi\mathcal{S}(X, Y) = \mathcal{SS}(X, Y)$ when $X$ is subprojective and
  $\Phi_+(X, Y) \neq \emptyset$.
* `theorem_3_6`: $\mathcal{SS}(X, Y) = P\Phi_+(X, Y)$ when $Y \times Y$ embeds into $Y$ and
  every closed infinite-dimensional subspace of $X$ contains a closed infinite-dimensional subspace
  $N$ such that $X / N$ embeds into $Y$.
* `corollary_3_7_counterexample`, `corollary_3_7_repaired`: refutation of the literal
  printed conclusion $\mathcal{SS}(X, Y) = \Phi_+(X, Y)$ on $X = Y = C([0, 1], \mathbb{R})$
  and proof of the repaired identity $P\Phi_+(X, Y) = \mathcal{SS}(X, Y)$ for separable $X$ when
  $Y \times Y$ and $C([0, 1], \mathbb{K})$ embed into $Y$.
* `proposition_3_8`: left-injectivity of $\Phi\mathcal{S}$ under topological embeddings
  $L \colon Y \to Y_0$.
* `nonvacuity_phiSingular_lp_two`: explicit non-vacuity witness on $\ell^2(\mathbb{N}, \mathbb{R})$.

## Source correspondence

* `isStrictlySingular_subset_phiSingular`, `phiSingular_subset_pPhiPos`, `proposition_3_2`:
  Proposition 3.2.
* `proposition_3_3`: Proposition 3.3 (unlabelled Proposition in Section 3, norm-closedness of
  $\Phi\mathcal{S}(X, Y)$).
* `theorem_3_4_part1`, `theorem_3_4_part2`, `theorem_3_4`: Theorem 3.4.
* `corollary_3_5`: Corollary 3.5 (first unlabelled Corollary in Section 3, subprojective domain).
* `theorem_3_6`: Theorem 3.6.
* `corollary_3_7_counterexample`, `corollary_3_7_repaired`: Corollary 3.7 (second unlabelled
  Corollary in Section 3, separable domain case).
* `proposition_3_8`: Proposition 3.8 (third unlabelled Proposition in Section 3, left-injectivity
  of $\Phi\mathcal{S}$).

## Formalization Notes

* In Corollary 3.7 (`arXiv:2302.04506v1`, `main.tex` L299–304), the conclusion is printed as
  $\mathcal{SS}(X, Y) = \Phi_+(X, Y)$ instead of $\mathcal{SS}(X, Y) = P\Phi_+(X, Y)$; see
  `corollary_3_7_counterexample` and `corollary_3_7_repaired`.
-/

open Filter Function Set TopologicalSpace Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2302_04506

@[expose] public noncomputable section

section EmbeddingAndFredholmHelpers

private lemma exists_pos_mul_norm_le_of_isEmbedding {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {L : E →L[𝕜] F} (hL : Topology.IsEmbedding L) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : E, c * ‖x‖ ≤ ‖L x‖ := by
  have hnhds : Metric.ball (0 : E) 1 ∈ Filter.comap L (𝓝 (0 : F)) := by
    rw [← map_zero L, ← hL.nhds_eq_comap]
    exact Metric.ball_mem_nhds 0 zero_lt_one
  obtain ⟨U, hU, hsub⟩ := Filter.mem_comap.mp hnhds
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨δ / 2, half_pos hδ, fun x ↦ ?_⟩
  by_cases hx : x = 0
  · simp [hx]
  have hLx_pos : 0 < ‖L x‖ := norm_pos_iff.mpr fun hLx ↦
    hx (hL.injective (hLx.trans (map_zero L).symm))
  let r : ℝ := (δ / 2) / ‖L x‖
  have hr_pos : 0 < r := div_pos (half_pos hδ) hLx_pos
  let w : E := (r : 𝕜) • x
  have hw_norm_L : ‖L w‖ < δ := by
    rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos hr_pos]
    dsimp [r]
    rw [div_mul_cancel₀ _ hLx_pos.ne']
    exact half_lt_self hδ
  have hw_ball : w ∈ Metric.ball (0 : E) 1 :=
    hsub (hball (by simpa [Metric.mem_ball, dist_zero_right] using hw_norm_L))
  rw [Metric.mem_ball, dist_zero_right, norm_smul, RCLike.norm_ofReal, abs_of_pos hr_pos] at hw_ball
  dsimp [r] at hw_ball
  rw [div_mul_eq_mul_div, div_lt_one hLx_pos] at hw_ball
  exact hw_ball.le

private lemma isClosedEmbedding_of_isEmbedding {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {L : E →L[𝕜] F} (hL : Topology.IsEmbedding L) :
    Topology.IsClosedEmbedding L := by
  obtain ⟨c, hc, hbd⟩ := exists_pos_mul_norm_le_of_isEmbedding hL
  have hanti : AntilipschitzWith (Real.toNNReal c⁻¹) L :=
    AntilipschitzWith.of_le_mul_dist fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub, Real.coe_toNNReal _ (inv_nonneg.mpr hc.le)]
      calc ‖x - y‖ = c⁻¹ * (c * ‖x - y‖) := by rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
        _ ≤ c⁻¹ * ‖L (x - y)‖ := mul_le_mul_of_nonneg_left (hbd (x - y)) (inv_nonneg.mpr hc.le)
  exact hanti.isClosedEmbedding L.uniformContinuous

private lemma isClosedEmbedding_of_injective_of_isClosed_range {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    {A : E →L[𝕜] F} (hinj : Function.Injective A) (hclosed : IsClosed (A.range : Set F)) :
    Topology.IsClosedEmbedding A := by
  have hrange : IsClosed (Set.range A) := by
    simpa only [LinearMap.coe_range, ContinuousLinearMap.coe_coe] using hclosed
  obtain ⟨K, hK⟩ := A.antilipschitz_of_injective_of_isClosed_range hinj hrange
  exact hK.isClosedEmbedding A.uniformContinuous

private lemma isUpperSemiFredholm_of_isEmbedding {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    {L : E →L[𝕜] F} (hL : Topology.IsEmbedding L) :
    L.IsUpperSemiFredholm := by
  have hce := isClosedEmbedding_of_isEmbedding hL
  have hclosed : IsClosed (L.range : Set F) := by
    simpa only [LinearMap.coe_range, ContinuousLinearMap.coe_coe] using hce.isClosed_range
  have hker : FiniteDimensional 𝕜 L.ker := by
    rw [LinearMap.ker_eq_bot.mpr hL.injective]
    infer_instance
  exact ContinuousLinearMap.IsUpperSemiFredholm.of_isClosed_range_of_finite_ker L hclosed hker

private lemma isClosedEmbedding_subtypeL {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    {M : Submodule 𝕜 E} (hM : IsClosed (M : Set E)) :
    Topology.IsClosedEmbedding M.subtypeL :=
  have : CompleteSpace M := hM.completeSpace_coe
  (AddMonoidHomClass.isometry_of_norm M.subtypeL fun _ ↦ rfl).isClosedEmbedding

private lemma isUpperSemiFredholm_subtypeL {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    {M : Submodule 𝕜 E} (hM : IsClosed (M : Set E)) :
    M.subtypeL.IsUpperSemiFredholm :=
  isUpperSemiFredholm_of_isEmbedding (isClosedEmbedding_subtypeL hM).isEmbedding

private lemma isUpperSemiFredholm_of_comp_injective {𝕜 E F G : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {L : F →L[𝕜] G} {S : E →L[𝕜] F}
    (hL : Function.Injective L) (hLS : (L.comp S).IsUpperSemiFredholm) :
    S.IsUpperSemiFredholm := by
  have hker_eq : S.ker = (L.comp S).ker := by
    ext x
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
    exact ⟨fun hx ↦ hx.symm ▸ map_zero L, fun hx ↦ hL (hx.trans (map_zero L).symm)⟩
  have : FiniteDimensional 𝕜 (L.comp S).ker := hLS.finite_ker
  have hker : FiniteDimensional 𝕜 S.ker := hker_eq ▸ ‹_›
  have hclosed : IsClosed (S.range : Set F) := by
    rw [← closure_subset_iff_isClosed]
    intro y hy
    have himg : L y ∈ closure (L '' (S.range : Set F)) :=
      image_closure_subset_closure_image L.continuous ⟨y, hy, rfl⟩
    have hr_eq : L '' (S.range : Set F) = ((L.comp S).range : Set G) := by
      ext z
      refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
        exact ⟨x, rfl⟩
      · rintro ⟨x, rfl⟩
        exact ⟨S x, ⟨x, rfl⟩, rfl⟩
    rw [hr_eq, hLS.isClosed_range.closure_eq] at himg
    obtain ⟨x, hx⟩ := himg
    exact ⟨x, hL hx⟩
  exact ContinuousLinearMap.IsUpperSemiFredholm.of_isClosed_range_of_finite_ker S hclosed hker

private lemma exists_pos_mul_norm_le_of_not_unit {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {N : Submodule 𝕜 E} {A : E →L[𝕜] F} {δ : ℝ}
    (h : ¬ ∃ u ∈ N, ‖u‖ = 1 ∧ ‖A u‖ < δ) :
    ∀ x : N, δ * ‖x‖ ≤ ‖A x‖ := by
  intro x
  by_cases hx : x = 0
  · simp [hx]
  have hx_pos : 0 < ‖(x : E)‖ := norm_pos_iff.mpr fun h0 ↦ hx (Subtype.ext h0)
  let u : E := ((‖(x : E)‖⁻¹ : ℝ) : 𝕜) • (x : E)
  have hu_mem : u ∈ N := N.smul_mem _ x.2
  have hu_norm : ‖u‖ = 1 := by
    simp [u, norm_smul, inv_mul_cancel₀ hx_pos.ne']
  have hu_le : δ ≤ ‖A u‖ := by
    by_contra! hlt
    exact h ⟨u, hu_mem, hu_norm, hlt⟩
  have hAu : ‖A u‖ = ‖(x : E)‖⁻¹ * ‖A x‖ := by
    simp [u, map_smul, norm_smul]
  rw [hAu] at hu_le
  calc δ * ‖x‖ ≤ (‖(x : E)‖⁻¹ * ‖A x‖) * ‖(x : E)‖ :=
        mul_le_mul_of_nonneg_right hu_le hx_pos.le
    _ = ‖A x‖ := by field_simp [hx_pos.ne']

private lemma exists_injective_linearMap_fin_of_not_finite (𝕜 V : Type*) [Field 𝕜]
    [AddCommGroup V] [Module 𝕜 V] (hV : ¬ Module.Finite 𝕜 V) (n : ℕ) :
    ∃ f : (Fin n → 𝕜) →ₗ[𝕜] V, Function.Injective f := by
  induction n with
  | zero =>
    exact ⟨0, fun a b _ ↦ Subsingleton.elim a b⟩
  | succ n ih =>
    obtain ⟨f, hf⟩ := ih
    have hnot_top : LinearMap.range f ≠ ⊤ := by
      intro htop
      exact hV (Module.Finite.equiv
        (LinearEquiv.ofBijective f ⟨hf, LinearMap.range_eq_top.mp htop⟩))
    have hex : ∃ w : V, w ∉ LinearMap.range f := by
      by_contra! hall
      exact hnot_top (eq_top_iff.mpr fun w _ ↦ hall w)
    obtain ⟨w, hw⟩ := hex
    let f' : (Fin (n + 1) → 𝕜) →ₗ[𝕜] V :=
      { toFun := fun c ↦ f (fun i : Fin n ↦ c i.castSucc) + c (Fin.last n) • w
        map_add' := fun a b ↦ by
          simp only [Pi.add_apply, add_smul]
          rw [show (fun i : Fin n ↦ a i.castSucc + b i.castSucc) =
              (fun i : Fin n ↦ a i.castSucc) + (fun i : Fin n ↦ b i.castSucc) from rfl, map_add]
          abel
        map_smul' := fun r a ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul]
          rw [show (fun i : Fin n ↦ r * a i.castSucc) =
              r • (fun i : Fin n ↦ a i.castSucc) from rfl, map_smul] }
    refine ⟨f', ?_⟩
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hlast : c (Fin.last n) = 0 := by
      by_contra hne
      have hw_mem : w ∈ LinearMap.range f := by
        refine ⟨(-(c (Fin.last n))⁻¹) • (fun i : Fin n ↦ c i.castSucc), ?_⟩
        have hcw : c (Fin.last n) • w = -f (fun i : Fin n ↦ c i.castSucc) :=
          eq_neg_of_add_eq_zero_right hc
        calc f ((-(c (Fin.last n))⁻¹) • (fun i : Fin n ↦ c i.castSucc))
            = (-(c (Fin.last n))⁻¹) • f (fun i : Fin n ↦ c i.castSucc) := map_smul _ _ _
          _ = (c (Fin.last n))⁻¹ • (-f (fun i : Fin n ↦ c i.castSucc)) := by
              rw [neg_smul, smul_neg]
          _ = (c (Fin.last n))⁻¹ • (c (Fin.last n) • w) := by rw [hcw]
          _ = w := inv_smul_smul₀ hne w
      exact hw hw_mem
    have hinit : (fun i : Fin n ↦ c i.castSucc) = 0 := by
      apply (injective_iff_map_eq_zero f).mp hf
      simpa [f', hlast] using hc
    ext i
    exact Fin.lastCases hlast (fun j ↦ congrFun hinit j) i

private lemma exists_isEmbedding_of_finiteDimensional_of_not_finite (𝕜 E F : Type*) [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    (hF : ¬ Module.Finite 𝕜 F) :
    ∃ ι : E →L[𝕜] F, Topology.IsEmbedding ι := by
  have : CompleteSpace E := FiniteDimensional.completeSpace 𝕜 E
  obtain ⟨g, hg⟩ := exists_injective_linearMap_fin_of_not_finite 𝕜 F hF (Module.finrank 𝕜 E)
  let b := Module.finBasis 𝕜 E
  let φ : E →ₗ[𝕜] F := g.comp b.equivFun.toLinearMap
  have hφ_inj : Function.Injective φ := hg.comp b.equivFun.injective
  let ι : E →L[𝕜] F := ⟨φ, LinearMap.continuous_of_finiteDimensional φ⟩
  have : FiniteDimensional 𝕜 ι.range := FiniteDimensional.of_injective
    (LinearEquiv.ofInjective φ hφ_inj).symm.toLinearMap
    (LinearEquiv.ofInjective φ hφ_inj).symm.injective
  have hclosed : IsClosed (ι.range : Set F) := Submodule.isClosed_of_finiteDimensional ι.range
  exact ⟨ι, (isClosedEmbedding_of_injective_of_isClosed_range hφ_inj hclosed).isEmbedding⟩

end EmbeddingAndFredholmHelpers

section Section3Main

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

private lemma finiteDimensional_ker_of_strictlySingular_pairOp
    [CompleteSpace X] [CompleteSpace Y]
    {S K : X →L[𝕜] Y} (hK : K.IsStrictlySingular) (hSK : (pairOp S K).IsUpperSemiFredholm) :
    FiniteDimensional 𝕜 S.ker := by
  have : FiniteDimensional 𝕜 (pairOp S K).ker := hSK.finite_ker
  obtain ⟨W, hW⟩ := hSK.closedComplemented_ker.exists_isTopCompl
  obtain ⟨C, hC, hbound⟩ := (pairOp S K).exists_norm_le_mul_norm_of_mem hSK.isClosed_range hW
  let M₀ : Submodule 𝕜 X := S.ker ⊓ W
  have hM₀_closed : IsClosed (M₀ : Set X) := S.isClosed_ker.inter hW.isClosed'
  have hM₀_fin : FiniteDimensional 𝕜 M₀ := by
    by_contra hinf
    refine (ContinuousLinearMap.isStrictlySingular_iff K).mp hK M₀ hM₀_closed hinf
      ⟨C⁻¹, inv_pos.mpr hC, fun ⟨x, hxS, hxW⟩ ↦ ?_⟩
    have h1 : ‖x‖ ≤ C * ‖pairOp S K x‖ := hbound x hxW
    have hSx : S x = 0 := hxS
    rw [norm_pairOp_apply, hSx, norm_zero, zero_add] at h1
    exact (inv_mul_le_iff₀ hC).mpr h1
  let p₁ := (pairOp S K).ker.projectionOnto W hW.isCompl
  let p₂ := W.projectionOnto (pairOp S K).ker hW.isCompl.symm
  have hsum : ∀ x : X, (p₁ x : X) + (p₂ x : X) = x :=
    Submodule.projection_add_projection_eq_self hW.isCompl
  have hker_le : (pairOp S K).ker ≤ S.ker := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    simpa using congrArg WithLp.fst hx
  let ψ : S.ker →ₗ[𝕜] (pairOp S K).ker × M₀ :=
    { toFun := fun x ↦
        (p₁ x, ⟨(p₂ x : X),
          (eq_sub_of_add_eq' (hsum x)).symm ▸ S.ker.sub_mem x.2 (hker_le (p₁ x).2), (p₂ x).2⟩)
      map_add' := fun x y ↦ by
        ext <;> simp [p₁, p₂, map_add]
      map_smul' := fun c x ↦ by
        ext <;> simp [p₁, p₂, map_smul] }
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h1 : p₁ x = 0 := congrArg Prod.fst hx
    have h2 : (p₂ x : X) = 0 := congrArg (Subtype.val ∘ Prod.snd) hx
    have hx_sum := hsum x
    rw [h1, ZeroMemClass.coe_zero, h2, add_zero] at hx_sum
    exact Subtype.ext hx_sum.symm
  exact FiniteDimensional.of_injective ψ hψ_inj

private lemma isClosed_range_of_strictlySingular_pairOp
    [CompleteSpace X] [CompleteSpace Y]
    {S K : X →L[𝕜] Y} (hK : K.IsStrictlySingular) (hSK : (pairOp S K).IsUpperSemiFredholm)
    (hSker : FiniteDimensional 𝕜 S.ker) :
    IsClosed (S.range : Set Y) := by
  by_contra hnot
  obtain ⟨M, hM⟩ := (Submodule.ClosedComplemented.of_finiteDimensional S.ker).exists_isTopCompl
  have : CompleteSpace M := hM.isClosed'.completeSpace_coe
  let A : M →L[𝕜] WithLp 1 (Y × Y) := (pairOp S K).comp M.subtypeL
  have hA_usf : A.IsUpperSemiFredholm := hSK.comp (isUpperSemiFredholm_subtypeL hM.isClosed')
  have hA_ker : A.ker = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro ⟨x, hxM⟩ hxA
    have hxSK : pairOp S K x = 0 := hxA
    have hxS : x ∈ S.ker := by
      rw [LinearMap.mem_ker]
      simpa using congrArg WithLp.fst hxSK
    have hx_bot : x ∈ S.ker ⊓ M := ⟨hxS, hxM⟩
    rw [hM.isCompl.inf_eq_bot, Submodule.mem_bot] at hx_bot
    exact Subtype.ext hx_bot
  have htop : Submodule.IsTopCompl A.ker (⊤ : Submodule 𝕜 M) :=
    hA_ker ▸ Submodule.isTopCompl_bot_top
  obtain ⟨C, hC, hbound⟩ := A.exists_norm_le_mul_norm_of_mem hA_usf.isClosed_range htop
  let c : ℝ := C⁻¹
  have hc : 0 < c := inv_pos.mpr hC
  have hM_bd : ∀ x ∈ M, c * ‖x‖ ≤ ‖S x‖ + ‖K x‖ := fun x hxM ↦ by
    have h1 : ‖(⟨x, hxM⟩ : M)‖ ≤ C * ‖A ⟨x, hxM⟩‖ := hbound ⟨x, hxM⟩ trivial
    change ‖x‖ ≤ C * ‖pairOp S K x‖ at h1
    rw [norm_pairOp_apply] at h1
    exact (inv_mul_le_iff₀ hC).mpr h1
  have hsmall : ∀ N : Submodule 𝕜 X, N ≤ M → IsClosed (N : Set X) →
      (N.comap M.subtype).CoFG → ∀ δ : ℝ, 0 < δ → ∃ u ∈ N, ‖u‖ = 1 ∧ ‖S u‖ < δ := by
    intro N _ hN_closed hN_cofg δ hδ
    have : CompleteSpace N := hN_closed.completeSpace_coe
    have : FiniteDimensional 𝕜 (M ⧸ N.comap M.subtype) := hN_cofg
    have hN_cofg_X : FiniteDimensional 𝕜 (X ⧸ N) := by
      let π : S.ker × (M ⧸ N.comap M.subtype) →ₗ[𝕜] X ⧸ N :=
        { toFun := fun p ↦
            N.mkQ p.1 + (N.comap M.subtype).liftQ (N.mkQ.comp M.subtype)
              (fun m hm ↦ (Submodule.Quotient.mk_eq_zero N).mpr hm) p.2
          map_add' := fun p q ↦ by
            simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, map_add]
            abel
          map_smul' := fun r p ↦ by
            simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, map_smul,
              RingHom.id_apply, smul_add] }
      have hπ_surj : Function.Surjective π := by
        intro q
        obtain ⟨x, rfl⟩ := N.mkQ_surjective q
        have hx_top : x ∈ S.ker ⊔ M := hM.isCompl.sup_eq_top ▸ trivial
        obtain ⟨k, hk, m, hm, rfl⟩ := Submodule.mem_sup.mp hx_top
        refine ⟨(⟨k, hk⟩, (N.comap M.subtype).mkQ ⟨m, hm⟩), ?_⟩
        rw [show π (⟨k, hk⟩, (N.comap M.subtype).mkQ ⟨m, hm⟩) = N.mkQ k + N.mkQ m from rfl,
          ← map_add]
      exact Module.Finite.of_surjective π hπ_surj
    by_contra hno
    have hN_bd := exists_pos_mul_norm_le_of_not_unit hno
    have hSN_anti : AntilipschitzWith (Real.toNNReal δ⁻¹) (S.comp N.subtypeL) :=
      AntilipschitzWith.of_le_mul_dist fun x y ↦ by
        rw [dist_eq_norm, dist_eq_norm, ← map_sub, Real.coe_toNNReal _ (inv_nonneg.mpr hδ.le)]
        calc ‖x - y‖ = δ⁻¹ * (δ * ‖x - y‖) := by rw [← mul_assoc, inv_mul_cancel₀ hδ.ne', one_mul]
          _ ≤ δ⁻¹ * ‖(S.comp N.subtypeL) (x - y)‖ :=
            mul_le_mul_of_nonneg_left (hN_bd (x - y)) (inv_nonneg.mpr hδ.le)
    have hSN_closed : IsClosed ((Submodule.map (S : X →ₗ[𝕜] Y) N) : Set Y) := by
      convert (hSN_anti.isClosedEmbedding (S.comp N.subtypeL).uniformContinuous).isClosed_range
        using 1
      ext z
      simp
    obtain ⟨F, hF⟩ := N.exists_isCompl
    have : FiniteDimensional 𝕜 F := (Submodule.quotientEquivOfIsCompl N F hF).finiteDimensional
    have : FiniteDimensional 𝕜 (Submodule.map (S : X →ₗ[𝕜] Y) F) :=
      Module.Finite.of_surjective ((S : X →ₗ[𝕜] Y).submoduleMap F)
        (LinearMap.submoduleMap_surjective _ _)
    have hSrange_eq : S.range =
        Submodule.map (S : X →ₗ[𝕜] Y) N ⊔ Submodule.map (S : X →ₗ[𝕜] Y) F := by
      rw [← Submodule.map_top (S : X →ₗ[𝕜] Y), ← hF.sup_eq_top, Submodule.map_sup]
    exact hnot (hSrange_eq ▸ Submodule.isClosed_sup_finiteDimensional _ _ hSN_closed)
  obtain ⟨M', hM'M, hM'_closed, hM'_inf, hM'_le⟩ :=
    ContinuousLinearMap.exists_closed_inf_norm_le_of_small_on_cofg
      hM.isClosed' hsmall (ε := c / 2) (half_pos hc)
  refine (ContinuousLinearMap.isStrictlySingular_iff K).mp hK M' hM'_closed hM'_inf
    ⟨c / 2, half_pos hc, fun ⟨x, hxM'⟩ ↦ ?_⟩
  have h1 := hM_bd x (hM'M hxM')
  have h2 := hM'_le x hxM'
  dsimp only
  change c / 2 * ‖x‖ ≤ ‖K x‖
  linarith

/-- Every strictly singular operator between Banach spaces is $\Phi$-singular. -/
theorem isStrictlySingular_subset_phiSingular [CompleteSpace X] [CompleteSpace Y] :
    {K : X →L[𝕜] Y | K.IsStrictlySingular} ⊆ phiSingular 𝕜 X Y := by
  intro K hK
  rw [mem_phiSingular_iff]
  intro S hSK
  have hker := finiteDimensional_ker_of_strictlySingular_pairOp hK hSK
  have hclosed := isClosed_range_of_strictlySingular_pairOp hK hSK hker
  exact ContinuousLinearMap.IsUpperSemiFredholm.of_isClosed_range_of_finite_ker S hclosed hker

/-- Every $\Phi$-singular operator between Banach spaces belongs to the upper semi-Fredholm
perturbation class $P\Phi_+(X, Y)$. -/
theorem phiSingular_subset_pPhiPos [CompleteSpace X] [CompleteSpace Y] :
    phiSingular 𝕜 X Y ⊆ pPhiPos 𝕜 X Y := by
  intro K hK
  rw [mem_pPhiPos_iff]
  intro T hT
  have hTK : (pairOp T K).IsUpperSemiFredholm := pairOp_isUpperSemiFredholm_of_left hT
  let E₀ : (Y × Y) ≃L[𝕜] (Y × Y) :=
    { toFun := fun p ↦ (p.1 + p.2, p.2)
      invFun := fun p ↦ (p.1 - p.2, p.2)
      map_add' := fun p q ↦ by
        ext <;> simp
        abel
      map_smul' := fun c p ↦ by ext <;> simp [smul_add]
      left_inv := fun p ↦ by ext <;> simp
      right_inv := fun p ↦ by ext <;> simp
      continuous_toFun := (continuous_fst.add continuous_snd).prodMk continuous_snd
      continuous_invFun := (continuous_fst.sub continuous_snd).prodMk continuous_snd }
  let E : WithLp 1 (Y × Y) ≃L[𝕜] WithLp 1 (Y × Y) :=
    ((WithLp.prodContinuousLinearEquiv 1 𝕜 Y Y).trans E₀).trans
      (WithLp.prodContinuousLinearEquiv 1 𝕜 Y Y).symm
  have hE_usf : (E : WithLp 1 (Y × Y) →L[𝕜] WithLp 1 (Y × Y)).IsUpperSemiFredholm :=
    isUpperSemiFredholm_of_bijective E.bijective
  have heq : (E : WithLp 1 (Y × Y) →L[𝕜] WithLp 1 (Y × Y)).comp (pairOp T K) =
      pairOp (T + K) K := by
    ext x
    exact withLp_prod_ext (by simp [E, E₀]) (by simp [E, E₀])
  have hcomp : (pairOp (T + K) K).IsUpperSemiFredholm := heq ▸ hE_usf.comp hTK
  exact (mem_phiSingular_iff 𝕜 X Y K).mp hK (T + K) hcomp

/-- Between Banach spaces $X$ and $Y$, $\mathcal{SS}(X, Y) \subseteq \Phi\mathcal{S}(X, Y)
\subseteq P\Phi_+(X, Y)$. -/
theorem proposition_3_2 [CompleteSpace X] [CompleteSpace Y] :
    {K : X →L[𝕜] Y | K.IsStrictlySingular} ⊆ phiSingular 𝕜 X Y ∧
      phiSingular 𝕜 X Y ⊆ pPhiPos 𝕜 X Y :=
  ⟨isStrictlySingular_subset_phiSingular, phiSingular_subset_pPhiPos⟩

/-- For Banach spaces $X$ and $Y$, $\Phi\mathcal{S}(X, Y)$ is norm-closed in $\mathcal{L}(X, Y)$. -/
theorem proposition_3_3 [CompleteSpace X] [CompleteSpace Y] :
    IsClosed (phiSingular 𝕜 X Y) := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro K hK
  simp only [Set.mem_compl_iff, mem_phiSingular_iff] at hK
  push Not at hK
  obtain ⟨S, hSK, hS_not⟩ := hK
  obtain ⟨ε, hε, hball⟩ := hSK.exists_pos_norm_sub_lt
  refine ⟨ε, hε, fun K' hK' hK'_mem ↦ hS_not ((mem_phiSingular_iff 𝕜 X Y K').mp hK'_mem S ?_)⟩
  rw [Metric.mem_ball, dist_eq_norm] at hK'
  exact (hball (pairOp S K') ((norm_pairOp_sub_pairOp_le S K' K).trans_lt hK')).1

/-- If $Y \times Y \simeq_L Y$ for Banach spaces $X$ and $Y$, then
$\Phi\mathcal{S}(X, Y) = P\Phi_+(X, Y)$. -/
theorem theorem_3_4_part1 [CompleteSpace X] [CompleteSpace Y]
    (hiso : Nonempty ((Y × Y) ≃L[𝕜] Y)) :
    phiSingular 𝕜 X Y = pPhiPos 𝕜 X Y := by
  apply subset_antisymm phiSingular_subset_pPhiPos
  intro K hK
  rw [mem_phiSingular_iff]
  intro S hSK
  obtain ⟨e⟩ := hiso
  let U : WithLp 1 (Y × Y) ≃L[𝕜] Y := (WithLp.prodContinuousLinearEquiv 1 𝕜 Y Y).trans e
  let V : Y →L[𝕜] Y := U.toContinuousLinearMap.comp (inlLpL 1 𝕜 Y Y)
  let W : Y →L[𝕜] Y := U.toContinuousLinearMap.comp (inrLpL 1 𝕜 Y Y)
  have heq : U.toContinuousLinearMap.comp (pairOp S K) = V.comp S + W.comp K := by
    ext x
    have hp : pairOp S K x = inlLpL 1 𝕜 Y Y (S x) + inrLpL 1 𝕜 Y Y (K x) :=
      withLp_prod_ext (by simp) (by simp)
    simp only [ContinuousLinearMap.comp_apply, add_apply, V, W, hp, map_add]
  have hU_usf : U.toContinuousLinearMap.IsUpperSemiFredholm :=
    isUpperSemiFredholm_of_bijective U.bijective
  have hsum_usf : (V.comp S + W.comp K).IsUpperSemiFredholm := heq ▸ hU_usf.comp hSK
  have h0_neg : (0 : X →L[𝕜] Y) ∈ pPhiNeg 𝕜 X Y := by
    rw [mem_pPhiNeg_iff]
    intro T hT
    simpa using hT
  have hWK_neg : -(W.comp K) ∈ pPhiPos 𝕜 X Y := by
    rw [← ContinuousLinearMap.neg_comp]
    exact (proposition_2_2 hK h0_neg (-W) 1).1
  have hVS_usf : (V.comp S).IsUpperSemiFredholm := by
    have h1 := (mem_pPhiPos_iff 𝕜 X Y (-(W.comp K))).mp hWK_neg (V.comp S + W.comp K) hsum_usf
    simpa using h1
  have hV_inj : Function.Injective V :=
    U.injective.comp fun y₁ y₂ hy ↦ by simpa using congrArg WithLp.fst hy
  exact isUpperSemiFredholm_of_comp_injective hV_inj hVS_usf

/-- If $K \in \mathcal{L}(X, Y)$ is not strictly singular between Banach spaces and every closed
infinite-dimensional subspace of $X$ contains a closed infinite-dimensional subspace $N$ with
$X / N$ topologically embedding into $Y$, then there exists $S \notin \Phi_+(X, Y)$ with
$(S, K) \in \Phi_+(X, Y \times Y)$. -/
theorem exists_not_isUpperSemiFredholm_pairOp_isUpperSemiFredholm
    [CompleteSpace X] [CompleteSpace Y]
    (hemb : ∀ M : Submodule 𝕜 X, IsClosed (M : Set X) → ¬ Module.Finite 𝕜 M →
      ∃ N : Submodule 𝕜 X, N ≤ M ∧ IsClosed (N : Set X) ∧ ¬ Module.Finite 𝕜 N ∧
        ∃ U : (X ⧸ N) →L[𝕜] Y, Topology.IsEmbedding U)
    {K : X →L[𝕜] Y} (hK : ¬ K.IsStrictlySingular) :
    ∃ S : X →L[𝕜] Y, ¬ S.IsUpperSemiFredholm ∧ (pairOp S K).IsUpperSemiFredholm := by
  rw [ContinuousLinearMap.isStrictlySingular_iff] at hK
  push Not at hK
  obtain ⟨M, hM_closed, hM_inf, c, hc_pos, hK_bd⟩ := hK
  obtain ⟨N, hNM, _, hN_inf, U, hU_emb⟩ := hemb M hM_closed hM_inf
  obtain ⟨d, hd_pos, hU_bd⟩ := exists_pos_mul_norm_le_of_isEmbedding hU_emb
  let U₁ : (X ⧸ N) →L[𝕜] Y := ((d⁻¹ : ℝ) : 𝕜) • U
  let S : X →L[𝕜] Y := U₁.comp N.mkQL
  have hS_ker : ¬ FiniteDimensional 𝕜 S.ker := by
    have hle : N ≤ S.ker := fun n hn ↦ by
      rw [LinearMap.mem_ker]
      change U₁ (Submodule.Quotient.mk n) = 0
      rw [(Submodule.Quotient.mk_eq_zero N).mpr hn, map_zero]
    exact fun hfin ↦ hN_inf (FiniteDimensional.of_injective
      (Submodule.inclusion hle) (Submodule.inclusion_injective hle))
  have hS_not : ¬ S.IsUpperSemiFredholm := fun hS ↦ hS_ker hS.finite_ker
  have hS_ge : ∀ x : X, ‖(Submodule.Quotient.mk x : X ⧸ N)‖ ≤ ‖S x‖ := fun x ↦ by
    change ‖((d⁻¹ : ℝ) : 𝕜) • U (N.mkQL x)‖ ≥ _
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hd_pos), Submodule.mkQL_apply]
    calc ‖(Submodule.Quotient.mk x : X ⧸ N)‖
        = d⁻¹ * (d * ‖(Submodule.Quotient.mk x : X ⧸ N)‖) := by
            rw [← mul_assoc, inv_mul_cancel₀ hd_pos.ne', one_mul]
      _ ≤ d⁻¹ * ‖U (Submodule.Quotient.mk x)‖ :=
            mul_le_mul_of_nonneg_left (hU_bd _) (inv_nonneg.mpr hd_pos.le)
  have hK_pos : 0 < ‖K‖ := by
    obtain ⟨n₀, hn₀_mem, hn₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := N) fun hbot ↦
      hN_inf (by rw [hbot]; infer_instance)
    have hn₀_pos : 0 < ‖n₀‖ := norm_pos_iff.mpr hn₀_ne
    have h1 : c * ‖n₀‖ ≤ ‖K n₀‖ := hK_bd ⟨n₀, hNM hn₀_mem⟩
    have h2 : ‖K n₀‖ ≤ ‖K‖ * ‖n₀‖ := K.le_opNorm n₀
    nlinarith
  let α : ℝ := c / (c + 2 * ‖K‖)
  have hdenom_pos : 0 < c + 2 * ‖K‖ := by positivity
  have hα_pos : 0 < α := div_pos hc_pos hdenom_pos
  have hα_eq : c * (1 - α) = 2 * ‖K‖ * α := by
    dsimp [α]
    field_simp
    ring
  let β : ℝ := min (‖K‖ * α) α
  have hβ_pos : 0 < β := lt_min (mul_pos hK_pos hα_pos) hα_pos
  have hunit_bd : ∀ u : X, ‖u‖ = 1 → β ≤ ‖pairOp S K u‖ := by
    intro u hu_norm
    rw [norm_pairOp_apply]
    by_cases hq : α ≤ ‖(Submodule.Quotient.mk u : X ⧸ N)‖
    · exact (min_le_right _ _).trans (hq.trans (le_add_of_le_of_nonneg (hS_ge u) (norm_nonneg _)))
    · push Not at hq
      obtain ⟨x', hx'_eq, hx'_norm⟩ :=
        Submodule.Quotient.norm_mk_lt (Submodule.Quotient.mk u : X ⧸ N) (sub_pos.mpr hq)
      have hx'_lt : ‖x'‖ < α := by linarith
      let y : X := u - x'
      have hy_mem : y ∈ N := by
        rw [← Submodule.Quotient.mk_eq_zero N, Submodule.Quotient.mk_sub, hx'_eq, sub_self]
      have hy_norm : 1 - α < ‖y‖ := by
        have htri := norm_sub_norm_le u x'
        rw [hu_norm] at htri
        change 1 - ‖x'‖ ≤ ‖y‖ at htri
        linarith
      have hKy_ge : c * (1 - α) ≤ ‖K y‖ := by
        have h1 : c * ‖y‖ ≤ ‖K y‖ := hK_bd ⟨y, hNM hy_mem⟩
        exact (mul_le_mul_of_nonneg_left hy_norm.le hc_pos.le).trans h1
      have hKx'_le : ‖K x'‖ ≤ ‖K‖ * α :=
        (K.le_opNorm x').trans (mul_le_mul_of_nonneg_left hx'_lt.le (norm_nonneg K))
      have hKu_ge : ‖K‖ * α ≤ ‖K u‖ := by
        have htri : ‖K y‖ ≤ ‖K u‖ + ‖K x'‖ := by
          have hy_eq : y = u - x' := rfl
          rw [hy_eq, map_sub]
          exact norm_sub_le (K u) (K x')
        linarith
      exact (min_le_left _ _).trans (le_add_of_nonneg_of_le (norm_nonneg (S u)) hKu_ge)
  have hall_bd : ∀ x : X, β * ‖x‖ ≤ ‖pairOp S K x‖ := by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let u : X := ((‖x‖⁻¹ : ℝ) : 𝕜) • x
    have hu_norm : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hx_pos.ne']
    have h1 := hunit_bd u hu_norm
    have h2 : ‖pairOp S K u‖ = ‖x‖⁻¹ * ‖pairOp S K x‖ := by
      simp [u, map_smul, norm_smul]
    rw [h2] at h1
    calc β * ‖x‖ ≤ (‖x‖⁻¹ * ‖pairOp S K x‖) * ‖x‖ :=
          mul_le_mul_of_nonneg_right h1 hx_pos.le
      _ = ‖pairOp S K x‖ := by field_simp [hx_pos.ne']
  have hSK_anti : AntilipschitzWith (Real.toNNReal β⁻¹) (pairOp S K) :=
    AntilipschitzWith.of_le_mul_dist fun x₁ x₂ ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub, Real.coe_toNNReal _ (inv_nonneg.mpr hβ_pos.le)]
      calc ‖x₁ - x₂‖ = β⁻¹ * (β * ‖x₁ - x₂‖) := by
            rw [← mul_assoc, inv_mul_cancel₀ hβ_pos.ne', one_mul]
        _ ≤ β⁻¹ * ‖pairOp S K (x₁ - x₂)‖ :=
          mul_le_mul_of_nonneg_left (hall_bd (x₁ - x₂)) (inv_nonneg.mpr hβ_pos.le)
  have hSK_ce := hSK_anti.isClosedEmbedding (pairOp S K).uniformContinuous
  have hSK_closed : IsClosed ((pairOp S K).range : Set (WithLp 1 (Y × Y))) := by
    simpa only [LinearMap.coe_range, ContinuousLinearMap.coe_coe] using hSK_ce.isClosed_range
  have hSK_ker : FiniteDimensional 𝕜 (pairOp S K).ker := by
    rw [LinearMap.ker_eq_bot.mpr hSK_ce.injective]
    infer_instance
  exact ⟨S, hS_not, ContinuousLinearMap.IsUpperSemiFredholm.of_isClosed_range_of_finite_ker
    (pairOp S K) hSK_closed hSK_ker⟩

/-- If every closed infinite-dimensional subspace of $X$ contains a closed infinite-dimensional
subspace $N$ such that $X / N$ embeds into $Y$ for Banach spaces $X$ and $Y$, then
$\Phi\mathcal{S}(X, Y) = \mathcal{SS}(X, Y)$. -/
theorem theorem_3_4_part2 [CompleteSpace X] [CompleteSpace Y]
    (hemb : ∀ M : Submodule 𝕜 X, IsClosed (M : Set X) → ¬ Module.Finite 𝕜 M →
      ∃ N : Submodule 𝕜 X, N ≤ M ∧ IsClosed (N : Set X) ∧ ¬ Module.Finite 𝕜 N ∧
        ∃ U : (X ⧸ N) →L[𝕜] Y, Topology.IsEmbedding U) :
    phiSingular 𝕜 X Y = {K : X →L[𝕜] Y | K.IsStrictlySingular} := by
  refine subset_antisymm (fun K hK ↦ ?_) isStrictlySingular_subset_phiSingular
  by_contra hK_not
  obtain ⟨S, hS_not, hSK⟩ := exists_not_isUpperSemiFredholm_pairOp_isUpperSemiFredholm hemb hK_not
  exact hS_not ((mem_phiSingular_iff 𝕜 X Y K).mp hK S hSK)

/-- Combined equality criteria for $\Phi\mathcal{S}(X, Y) = P\Phi_+(X, Y)$ and
$\Phi\mathcal{S}(X, Y) = \mathcal{SS}(X, Y)$ between Banach spaces $X$ and $Y$. -/
theorem theorem_3_4 [CompleteSpace X] [CompleteSpace Y] :
    (Nonempty ((Y × Y) ≃L[𝕜] Y) → phiSingular 𝕜 X Y = pPhiPos 𝕜 X Y) ∧
    ((∀ M : Submodule 𝕜 X, IsClosed (M : Set X) → ¬ Module.Finite 𝕜 M →
      ∃ N : Submodule 𝕜 X, N ≤ M ∧ IsClosed (N : Set X) ∧ ¬ Module.Finite 𝕜 N ∧
        ∃ U : (X ⧸ N) →L[𝕜] Y, Topology.IsEmbedding U) →
      phiSingular 𝕜 X Y = {K : X →L[𝕜] Y | K.IsStrictlySingular}) :=
  ⟨theorem_3_4_part1, theorem_3_4_part2⟩

/-- If $\Phi_+(X, Y) \neq \emptyset$ and the Banach space $X$ is subprojective, then
$\Phi\mathcal{S}(X, Y) = \mathcal{SS}(X, Y)$. -/
theorem corollary_3_5 [CompleteSpace X] [CompleteSpace Y]
    (hphi : (phiPosSet 𝕜 X Y).Nonempty) (hX : NormedSpace.IsSubprojective 𝕜 X) :
    phiSingular 𝕜 X Y = {K : X →L[𝕜] Y | K.IsStrictlySingular} := by
  refine theorem_3_4_part2 fun M hM_closed hM_inf ↦ ?_
  obtain ⟨T, hT_mem⟩ := hphi
  have hT : T.IsUpperSemiFredholm := (mem_phiPosSet_iff 𝕜 X Y T).mp hT_mem
  have : FiniteDimensional 𝕜 T.ker := hT.finite_ker
  obtain ⟨N, hNM, hN_closed, hN_inf, hN_compl⟩ :=
    NormedSpace.isSubprojective_iff.mp hX M hM_closed hM_inf
  obtain ⟨Q, hQ⟩ := hN_compl.exists_isTopCompl
  have hQ_closed : IsClosed (Q : Set X) := hQ.isClosed'
  let eQN : (X ⧸ N) ≃L[𝕜] Q := N.quotientEquivOfIsTopCompl Q hQ
  let eNQ : (N × Q) ≃L[𝕜] X := Submodule.prodEquivOfIsTopCompl N Q hQ
  have : CompleteSpace N := hN_closed.completeSpace_coe
  let K_N : Submodule 𝕜 N := (N ⊓ T.ker).comap N.subtype
  have : FiniteDimensional 𝕜 K_N := by
    let incl : K_N →ₗ[𝕜] T.ker :=
      { toFun := fun x ↦ ⟨(x : X), x.2.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact FiniteDimensional.of_injective incl fun a b hab ↦
      Subtype.ext (Subtype.ext (congrArg (Subtype.val : T.ker → X) hab))
  obtain ⟨N₁_sub, hN₁_sub⟩ :=
    (Submodule.ClosedComplemented.of_finiteDimensional K_N).exists_isTopCompl
  let N₁ : Submodule 𝕜 X := N₁_sub.map N.subtype
  have hN₁N : N₁ ≤ N := fun _ ⟨n, _, hn⟩ ↦ hn ▸ n.2
  have hN₁_closed : IsClosed (N₁ : Set X) :=
    (isClosedEmbedding_subtypeL hN_closed).isClosedMap _ hN₁_sub.isClosed'
  have : CompleteSpace N₁ := hN₁_closed.completeSpace_coe
  have hN₁_inf : ¬ Module.Finite 𝕜 N₁ := by
    intro hfin
    have : Module.Finite 𝕜 N₁_sub :=
      Module.Finite.equiv (N₁_sub.equivMapOfInjective N.subtype N.subtype_injective).symm
    exact hN_inf (Module.Finite.equiv
      (Submodule.prodEquivOfIsTopCompl K_N N₁_sub hN₁_sub).toLinearEquiv)
  have hN₁_disj : Disjoint N₁ T.ker := by
    rw [Submodule.disjoint_def]
    rintro x ⟨n, hn, rfl⟩ hxT
    have hn_bot : n ∈ K_N ⊓ N₁_sub := ⟨⟨n.2, hxT⟩, hn⟩
    rw [hN₁_sub.isCompl.inf_eq_bot, Submodule.mem_bot] at hn_bot
    exact congrArg (Subtype.val : N → X) hn_bot
  have : CompleteSpace Q := hQ_closed.completeSpace_coe
  let K_Q : Submodule 𝕜 Q := (Q ⊓ T.ker).comap Q.subtype
  have hK_Q_closed : IsClosed (K_Q : Set Q) :=
    (hQ_closed.inter T.isClosed_ker).preimage Q.subtypeL.continuous
  have : CompleteSpace K_Q := hK_Q_closed.completeSpace_coe
  have : FiniteDimensional 𝕜 K_Q := by
    let incl : K_Q →ₗ[𝕜] T.ker :=
      { toFun := fun x ↦ ⟨(x : X), x.2.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact FiniteDimensional.of_injective incl fun a b hab ↦
      Subtype.ext (Subtype.ext (congrArg (Subtype.val : T.ker → X) hab))
  obtain ⟨Q₁_sub, hQ₁_sub⟩ :=
    (Submodule.ClosedComplemented.of_finiteDimensional K_Q).exists_isTopCompl
  have : CompleteSpace Q₁_sub := hQ₁_sub.isClosed'.completeSpace_coe
  let Q₁ : Submodule 𝕜 X := Q₁_sub.map Q.subtype
  have hQ₁Q : Q₁ ≤ Q := fun _ ⟨q, _, hq⟩ ↦ hq ▸ q.2
  have hQ₁_closed : IsClosed (Q₁ : Set X) :=
    (isClosedEmbedding_subtypeL hQ_closed).isClosedMap _ hQ₁_sub.isClosed'
  have : CompleteSpace Q₁ := hQ₁_closed.completeSpace_coe
  have hQ₁_disj : Disjoint Q₁ T.ker := by
    rw [Submodule.disjoint_def]
    rintro x ⟨q, hq, rfl⟩ hxT
    have hq_bot : q ∈ K_Q ⊓ Q₁_sub := ⟨⟨q.2, hxT⟩, hq⟩
    rw [hQ₁_sub.isCompl.inf_eq_bot, Submodule.mem_bot] at hq_bot
    exact congrArg (Subtype.val : Q → X) hq_bot
  let TN₁_op : N₁ →L[𝕜] Y := T.comp N₁.subtypeL
  have hTN₁_inj : Function.Injective TN₁_op := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    exact Subtype.ext (Submodule.disjoint_def.mp hN₁_disj x x.2 hx)
  have hTN₁_usf : TN₁_op.IsUpperSemiFredholm := hT.comp (isUpperSemiFredholm_subtypeL hN₁_closed)
  let TN₁ : Submodule 𝕜 Y := TN₁_op.range
  have hTN₁_closed : IsClosed (TN₁ : Set Y) := hTN₁_usf.isClosed_range
  have : CompleteSpace TN₁ := hTN₁_closed.completeSpace_coe
  let eTN₁ : N₁ ≃L[𝕜] TN₁ :=
    ContinuousLinearEquiv.ofBijective
      (TN₁_op.codRestrict TN₁ fun x ↦ ⟨x, rfl⟩)
      (LinearMap.ker_eq_bot.mpr fun a b hab ↦ hTN₁_inj (congrArg Subtype.val hab))
      (LinearMap.range_eq_top.mpr fun ⟨_, a, rfl⟩ ↦ ⟨a, rfl⟩)
  have hTN₁_inf : ¬ Module.Finite 𝕜 TN₁ := fun _ ↦
    hN₁_inf (Module.Finite.equiv eTN₁.symm.toLinearEquiv)
  let TQ₁_op : Q₁ →L[𝕜] Y := T.comp Q₁.subtypeL
  have hTQ₁_inj : Function.Injective TQ₁_op := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    exact Subtype.ext (Submodule.disjoint_def.mp hQ₁_disj x x.2 hx)
  let TQ₁ : Submodule 𝕜 Y := TQ₁_op.range
  let linTQ₁ : Q₁ ≃ₗ[𝕜] TQ₁ := LinearEquiv.ofInjective (TQ₁_op : Q₁ →ₗ[𝕜] Y) hTQ₁_inj
  let I_Y : Submodule 𝕜 TN₁ := (TN₁ ⊓ TQ₁).comap TN₁.subtype
  have : FiniteDimensional 𝕜 I_Y := by
    let g : I_Y →ₗ[𝕜] Q₁ :=
      { toFun := fun z ↦ linTQ₁.symm ⟨(z.1 : Y), z.2.2⟩
        map_add' := fun a b ↦ by
          apply linTQ₁.injective
          ext
          simp [linTQ₁]
        map_smul' := fun r a ↦ by
          apply linTQ₁.injective
          ext
          simp [linTQ₁] }
    let ψ : I_Y →ₗ[𝕜] T.ker :=
      { toFun := fun z ↦
          ⟨(eTN₁.symm z.1 : X) - (g z : X), by
            rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, sub_eq_zero]
            have h1 : T (eTN₁.symm z.1 : X) = (z.1 : Y) :=
              congrArg Subtype.val (eTN₁.apply_symm_apply z.1)
            have h2 : T (g z : X) = (z.1 : Y) :=
              congrArg Subtype.val (linTQ₁.apply_symm_apply ⟨(z.1 : Y), z.2.2⟩)
            exact h1.trans h2.symm⟩
        map_add' := fun a b ↦ Subtype.ext <| by
          dsimp only
          simp only [Submodule.coe_add, map_add]
          abel
        map_smul' := fun r a ↦ Subtype.ext <| by
          dsimp only
          simp only [Submodule.coe_smul, map_smul, RingHom.id_apply, smul_sub] }
    have hψ_inj : Function.Injective ψ := by
      rw [injective_iff_map_eq_zero]
      intro z hz
      have heq : (eTN₁.symm z.1 : X) = (g z : X) :=
        sub_eq_zero.mp (congrArg Subtype.val hz)
      have hmemN : (eTN₁.symm z.1 : X) ∈ N := hN₁N (eTN₁.symm z.1).2
      have hmemQ : (eTN₁.symm z.1 : X) ∈ Q := heq ▸ hQ₁Q (g z).2
      have hx0 : (eTN₁.symm z.1 : X) = 0 :=
        Submodule.disjoint_def.mp hQ.isCompl.disjoint _ hmemN hmemQ
      have hz0 : (z.1 : Y) = 0 := by
        have h1 : T (eTN₁.symm z.1 : X) = (z.1 : Y) :=
          congrArg Subtype.val (eTN₁.apply_symm_apply z.1)
        rw [← h1, hx0, map_zero]
      exact Subtype.ext (Subtype.ext hz0)
    exact FiniteDimensional.of_injective ψ hψ_inj
  obtain ⟨W₁_sub, hW₁_sub⟩ :=
    (Submodule.ClosedComplemented.of_finiteDimensional I_Y).exists_isTopCompl
  have hW₁_inf : ¬ Module.Finite 𝕜 W₁_sub := fun _ ↦
    hTN₁_inf (Module.Finite.equiv
      (Submodule.prodEquivOfIsTopCompl I_Y W₁_sub hW₁_sub).toLinearEquiv)
  let N₂_sub : Submodule 𝕜 N₁ := W₁_sub.comap eTN₁.toLinearMap
  have hN₂_closed : IsClosed (N₂_sub : Set N₁) := hW₁_sub.isClosed'.preimage eTN₁.continuous
  have hN₂_inf : ¬ Module.Finite 𝕜 N₂_sub := by
    intro hfin
    let eW : N₂_sub ≃ₗ[𝕜] W₁_sub :=
      { toFun := fun x ↦ ⟨eTN₁ x.1, x.2⟩
        map_add' := fun x y ↦ Subtype.ext (eTN₁.map_add x.1 y.1)
        map_smul' := fun r x ↦ Subtype.ext (eTN₁.map_smul r x.1)
        invFun := fun y ↦ ⟨eTN₁.symm y.1, by simp [N₂_sub]⟩
        left_inv := fun x ↦ Subtype.ext (eTN₁.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (eTN₁.apply_symm_apply y.1) }
    exact hW₁_inf (Module.Finite.equiv eW)
  let N₂ : Submodule 𝕜 X := N₂_sub.map N₁.subtype
  have hN₂N₁ : N₂ ≤ N₁ := fun _ ⟨n, _, hn⟩ ↦ hn ▸ n.2
  have hN₂_closed_X : IsClosed (N₂ : Set X) :=
    (isClosedEmbedding_subtypeL hN₁_closed).isClosedMap _ hN₂_closed
  have : CompleteSpace N₂ := hN₂_closed_X.completeSpace_coe
  have hN₂_inf_X : ¬ Module.Finite 𝕜 N₂ := fun _ ↦
    hN₂_inf (Module.Finite.equiv (N₂_sub.equivMapOfInjective N₁.subtype N₁.subtype_injective).symm)
  obtain ⟨ι, hι_emb⟩ := exists_isEmbedding_of_finiteDimensional_of_not_finite 𝕜 K_Q N₂ hN₂_inf_X
  let ι_X : K_Q →L[𝕜] X := N₂.subtypeL.comp ι
  have hι_X_emb : Topology.IsEmbedding ι_X :=
    (isClosedEmbedding_subtypeL hN₂_closed_X).isEmbedding.comp hι_emb
  let j_X : Q₁_sub →L[𝕜] X := Q.subtypeL.comp Q₁_sub.subtypeL
  have hj_X_emb : Topology.IsEmbedding j_X :=
    (isClosedEmbedding_subtypeL hQ_closed).isEmbedding.comp
      (isClosedEmbedding_subtypeL hQ₁_sub.isClosed').isEmbedding
  let f₁ : K_Q →L[𝕜] N :=
    { toLinearMap :=
        { toFun := fun k ↦ ⟨ι_X k, hN₁N (hN₂N₁ (ι k).2)⟩
          map_add' := fun a b ↦ Subtype.ext (map_add ι_X a b)
          map_smul' := fun r a ↦ Subtype.ext (map_smul ι_X r a) }
      cont := ι_X.continuous.subtype_mk _ }
  have hf₁_emb : Topology.IsEmbedding f₁ :=
    Topology.IsEmbedding.of_comp f₁.continuous N.subtypeL.continuous hι_X_emb
  let Φ : K_Q × Q₁_sub →L[𝕜] X := eNQ.toContinuousLinearMap.comp (f₁.prodMap Q₁_sub.subtypeL)
  have hΦ_emb : Topology.IsEmbedding Φ :=
    eNQ.toHomeomorph.isEmbedding.comp
      (hf₁_emb.prodMap (isClosedEmbedding_subtypeL hQ₁_sub.isClosed').isEmbedding)
  have hΦ_closed : IsClosed (Φ.range : Set X) := by
    simpa only [LinearMap.coe_range, ContinuousLinearMap.coe_coe] using
      (isClosedEmbedding_of_isEmbedding hΦ_emb).isClosed_range
  have hTΦ_closed : IsClosed ((T.comp Φ).range : Set Y) := by
    have hrange_eq : (T.comp Φ).range = (T.comp Φ.range.subtypeL).range := by
      ext y
      simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
        Submodule.coe_subtypeL, Submodule.coe_subtype]
      exact ⟨fun ⟨p, hp⟩ ↦ ⟨⟨Φ p, ⟨p, rfl⟩⟩, hp⟩, fun ⟨⟨_, ⟨p, rfl⟩⟩, hp⟩ ↦ ⟨p, hp⟩⟩
    rw [hrange_eq]
    exact (hT.comp (isUpperSemiFredholm_subtypeL hΦ_closed)).isClosed_range
  have hTΦ_inj : Function.Injective (T.comp Φ) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨k, q₁⟩ hkq
    have hΦ_eq : Φ (k, q₁) = ι_X k + j_X q₁ := rfl
    rw [ContinuousLinearMap.comp_apply, hΦ_eq, map_add, add_eq_zero_iff_eq_neg, ← map_neg] at hkq
    have hι_mem_N₁ : ι_X k ∈ N₁ := hN₂N₁ (ι k).2
    have hj_mem_Q₁ : -j_X q₁ ∈ Q₁ := Q₁.neg_mem ⟨q₁, q₁.2, rfl⟩
    have hW₁_mem : (⟨T (ι_X k), ⟨⟨ι_X k, hι_mem_N₁⟩, rfl⟩⟩ : TN₁) ∈ W₁_sub := by
      obtain ⟨n₂, hn₂, hn₂_eq⟩ := (ι k).2
      have heq_N₁ : (⟨ι_X k, hι_mem_N₁⟩ : N₁) = n₂ := Subtype.ext hn₂_eq.symm
      have heq_TN₁ : (⟨T (ι_X k), ⟨⟨ι_X k, hι_mem_N₁⟩, rfl⟩⟩ : TN₁) = eTN₁ n₂ :=
        Subtype.ext (congrArg (fun x : N₁ ↦ T (x : X)) heq_N₁)
      rw [heq_TN₁]
      exact hn₂
    have hI_mem : (⟨T (ι_X k), ⟨⟨ι_X k, hι_mem_N₁⟩, rfl⟩⟩ : TN₁) ∈ I_Y :=
      ⟨⟨⟨ι_X k, hι_mem_N₁⟩, rfl⟩, ⟨⟨-j_X q₁, hj_mem_Q₁⟩, hkq.symm⟩⟩
    have hbot : (⟨T (ι_X k), ⟨⟨ι_X k, hι_mem_N₁⟩, rfl⟩⟩ : TN₁) ∈ I_Y ⊓ W₁_sub := ⟨hI_mem, hW₁_mem⟩
    rw [hW₁_sub.isCompl.inf_eq_bot, Submodule.mem_bot] at hbot
    have hTι0 : T (ι_X k) = 0 := congrArg Subtype.val hbot
    have hTj0 : T (j_X q₁) = 0 := by
      have hneg0 : T (-j_X q₁) = 0 := hkq ▸ hTι0
      simpa using hneg0
    have hk0 : k = 0 := hι_X_emb.injective
      ((Submodule.disjoint_def.mp hN₁_disj _ hι_mem_N₁ hTι0).trans (map_zero ι_X).symm)
    have hq0 : q₁ = 0 := hj_X_emb.injective
      ((Submodule.disjoint_def.mp hQ₁_disj _ ⟨q₁, q₁.2, rfl⟩ hTj0).trans (map_zero j_X).symm)
    exact Prod.ext hk0 hq0
  have hTΦ_emb : Topology.IsEmbedding (T.comp Φ) :=
    (isClosedEmbedding_of_injective_of_isClosed_range hTΦ_inj hTΦ_closed).isEmbedding
  let U : (X ⧸ N) →L[𝕜] Y :=
    (T.comp Φ).comp
      ((Submodule.prodEquivOfIsTopCompl K_Q Q₁_sub hQ₁_sub).symm.toContinuousLinearMap.comp
        eQN.toContinuousLinearMap)
  have hU_emb : Topology.IsEmbedding U :=
    hTΦ_emb.comp
      ((Submodule.prodEquivOfIsTopCompl K_Q Q₁_sub hQ₁_sub).symm.toHomeomorph.isEmbedding.comp
        eQN.toHomeomorph.isEmbedding)
  exact ⟨N, hNM, hN_closed, hN_inf, U, hU_emb⟩

/-- If $Y \times Y$ topologically embeds into $Y$ and every closed infinite-dimensional
subspace of $X$ contains a closed infinite-dimensional subspace $N$ such that $X / N$
topologically embeds into $Y$ for Banach spaces $X$ and $Y$, then
$P\Phi_+(X, Y) = \mathcal{SS}(X, Y)$. -/
theorem theorem_3_6 [CompleteSpace X] [CompleteSpace Y]
    (hYY : ∃ E : (Y × Y) →L[𝕜] Y, Topology.IsEmbedding E)
    (hemb : ∀ M : Submodule 𝕜 X, IsClosed (M : Set X) → ¬ Module.Finite 𝕜 M →
      ∃ N : Submodule 𝕜 X, N ≤ M ∧ IsClosed (N : Set X) ∧ ¬ Module.Finite 𝕜 N ∧
        ∃ U : (X ⧸ N) →L[𝕜] Y, Topology.IsEmbedding U) :
    pPhiPos 𝕜 X Y = {K : X →L[𝕜] Y | K.IsStrictlySingular} := by
  refine subset_antisymm (fun K hK ↦ ?_)
    (isStrictlySingular_subset_phiSingular.trans phiSingular_subset_pPhiPos)
  by_contra hK_not
  obtain ⟨S₀, hS₀_not, hS₀K⟩ :=
    exists_not_isUpperSemiFredholm_pairOp_isUpperSemiFredholm hemb hK_not
  obtain ⟨E, hE_emb⟩ := hYY
  let E₁ : WithLp 1 (Y × Y) →L[𝕜] Y :=
    E.comp (WithLp.prodContinuousLinearEquiv 1 𝕜 Y Y).toContinuousLinearMap
  have hE₁_emb : Topology.IsEmbedding E₁ :=
    hE_emb.comp (WithLp.prodContinuousLinearEquiv 1 𝕜 Y Y).toHomeomorph.isEmbedding
  have hE₁_usf : E₁.IsUpperSemiFredholm := isUpperSemiFredholm_of_isEmbedding hE₁_emb
  let V : Y →L[𝕜] Y := E₁.comp (inlLpL 1 𝕜 Y Y)
  let W : Y →L[𝕜] Y := E₁.comp (inrLpL 1 𝕜 Y Y)
  have heq : E₁.comp (pairOp S₀ K) = V.comp S₀ + W.comp K := by
    ext x
    have hp : pairOp S₀ K x = inlLpL 1 𝕜 Y Y (S₀ x) + inrLpL 1 𝕜 Y Y (K x) :=
      withLp_prod_ext (by simp) (by simp)
    simp only [ContinuousLinearMap.comp_apply, add_apply, V, W, hp, map_add]
  have hsum_usf : (V.comp S₀ + W.comp K).IsUpperSemiFredholm := heq ▸ hE₁_usf.comp hS₀K
  have h0_neg : (0 : X →L[𝕜] Y) ∈ pPhiNeg 𝕜 X Y := by
    rw [mem_pPhiNeg_iff]
    intro T hT
    simpa using hT
  have hWK_neg : -(W.comp K) ∈ pPhiPos 𝕜 X Y := by
    rw [← ContinuousLinearMap.neg_comp]
    exact (proposition_2_2 hK h0_neg (-W) 1).1
  have hVS₀_usf : (V.comp S₀).IsUpperSemiFredholm := by
    have h1 := (mem_pPhiPos_iff 𝕜 X Y (-(W.comp K))).mp hWK_neg (V.comp S₀ + W.comp K) hsum_usf
    simpa using h1
  have hV_inj : Function.Injective V :=
    hE₁_emb.injective.comp fun y₁ y₂ hy ↦ by simpa using congrArg WithLp.fst hy
  exact hS₀_not (isUpperSemiFredholm_of_comp_injective hV_inj hVS₀_usf)

/-- If $X$ is separable, $Y \times Y$ topologically embeds into $Y$, and
$C([0, 1], \mathbb{K})$ topologically embeds into $Y$ for Banach spaces $X$ and $Y$, then
$P\Phi_+(X, Y) = \mathcal{SS}(X, Y)$. -/
theorem corollary_3_7_repaired [CompleteSpace X] [CompleteSpace Y]
    (hX : SeparableSpace X)
    (hYY : ∃ E : (Y × Y) →L[𝕜] Y, Topology.IsEmbedding E)
    (hC : ∃ J : C(Set.Icc (0 : ℝ) 1, 𝕜) →L[𝕜] Y, Topology.IsEmbedding J) :
    pPhiPos 𝕜 X Y = {K : X →L[𝕜] Y | K.IsStrictlySingular} := by
  obtain ⟨J, hJ_emb⟩ := hC
  refine theorem_3_6 hYY fun M hM_closed hM_inf ↦ ?_
  have : IsClosed (M.toAddSubgroup : Set X) := hM_closed
  have : SeparableSpace (X ⧸ M) :=
    (Submodule.mkQ_surjective M).denseRange.separableSpace M.mkQL.continuous
  obtain ⟨T_Q, hT_Q_emb, _⟩ :=
    ContinuousLinearMap.exists_isClosedEmbedding_Icc_of_separableSpace (𝕜 := 𝕜) (E := X ⧸ M)
  exact ⟨M, le_rfl, hM_closed, hM_inf, J.comp T_Q, hJ_emb.comp hT_Q_emb.isEmbedding⟩

/-- If $K \in \mathcal{L}(X, Y)$ and $L \in \mathcal{L}(Y, Y_0)$ is a topological embedding
between Banach spaces with $LK \in \Phi\mathcal{S}(X, Y_0)$, then
$K \in \Phi\mathcal{S}(X, Y)$. -/
theorem proposition_3_8 {Y₀ : Type*} [NormedAddCommGroup Y₀] [NormedSpace 𝕜 Y₀]
    [CompleteSpace X] [CompleteSpace Y] [CompleteSpace Y₀]
    {K : X →L[𝕜] Y} {L : Y →L[𝕜] Y₀}
    (hL : Topology.IsEmbedding L) (hLK : L.comp K ∈ phiSingular 𝕜 X Y₀) :
    K ∈ phiSingular 𝕜 X Y := by
  rw [mem_phiSingular_iff]
  intro S hSK
  obtain ⟨c, hc, hL_bd⟩ := exists_pos_mul_norm_le_of_isEmbedding hL
  let LL : WithLp 1 (Y × Y) →L[𝕜] WithLp 1 (Y₀ × Y₀) := L.withLpProdMap 1 L
  have hLL_anti : AntilipschitzWith (Real.toNNReal c⁻¹) LL :=
    AntilipschitzWith.of_le_mul_dist fun p₁ p₂ ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub, Real.coe_toNNReal _ (inv_nonneg.mpr hc.le)]
      set q := p₁ - p₂
      have hq_norm : ‖q‖ = ‖q.fst‖ + ‖q.snd‖ := by
        rw [WithLp.prod_norm_eq_add (by norm_num)]
        simp
      have hLLq_norm : ‖LL q‖ = ‖L q.fst‖ + ‖L q.snd‖ := by
        simp only [LL, ContinuousLinearMap.withLpProdMap_apply]
        rw [WithLp.prod_norm_eq_add (by norm_num)]
        simp
      have hle : c * ‖q‖ ≤ ‖LL q‖ := by
        rw [hq_norm, hLLq_norm, mul_add]
        exact add_le_add (hL_bd q.fst) (hL_bd q.snd)
      calc ‖q‖ = c⁻¹ * (c * ‖q‖) := by rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
        _ ≤ c⁻¹ * ‖LL q‖ := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hc.le)
  have hLL_usf : LL.IsUpperSemiFredholm :=
    isUpperSemiFredholm_of_isEmbedding
      (hLL_anti.isClosedEmbedding LL.uniformContinuous).isEmbedding
  have hpair : (pairOp (L.comp S) (L.comp K)).IsUpperSemiFredholm := by
    rw [← withLpProdMap_comp_pairOp L S K]
    exact hLL_usf.comp hSK
  have hLS : (L.comp S).IsUpperSemiFredholm :=
    (mem_phiSingular_iff 𝕜 X Y₀ (L.comp K)).mp hLK (L.comp S) hpair
  exact isUpperSemiFredholm_of_comp_injective hL.injective hLS

end Section3Main

section FixedSpaceWitnesses

private def c01Left (t : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  Set.projIcc 0 1 zero_le_one (3 * (t : ℝ))

private def c01Right (t : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  Set.projIcc 0 1 zero_le_one (3 * (t : ℝ) - 2)

private def c01Weight (t : Set.Icc (0 : ℝ) 1) : ℝ :=
  (Set.projIcc 0 1 zero_le_one (3 * (t : ℝ) - 1) : ℝ)

private lemma continuous_c01Left : Continuous c01Left :=
  continuous_projIcc.comp (continuous_const.mul continuous_subtype_val)

private lemma continuous_c01Right : Continuous c01Right :=
  continuous_projIcc.comp ((continuous_const.mul continuous_subtype_val).sub continuous_const)

private lemma continuous_c01Weight : Continuous c01Weight :=
  continuous_subtype_val.comp
    (continuous_projIcc.comp ((continuous_const.mul continuous_subtype_val).sub continuous_const))

private def c01ProdEmbed :
    (C(Set.Icc (0 : ℝ) 1, ℝ) × C(Set.Icc (0 : ℝ) 1, ℝ)) →L[ℝ] C(Set.Icc (0 : ℝ) 1, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun p ↦
        { toFun := fun t ↦
            p.1 (c01Left t) + p.2 (c01Right t) -
              (c01Weight t * p.1 1 + (1 - c01Weight t) * p.2 0)
          continuous_toFun := by
            have h1 := continuous_c01Left
            have h2 := continuous_c01Right
            have h3 := continuous_c01Weight
            fun_prop }
      map_add' := fun p q ↦ by
        ext t
        simp only [Prod.fst_add, Prod.snd_add, ContinuousMap.add_apply, ContinuousMap.coe_mk]
        ring
      map_smul' := fun r p ↦ by
        ext t
        simp only [Prod.smul_fst, Prod.smul_snd, ContinuousMap.smul_apply, smul_eq_mul,
          RingHom.id_apply, ContinuousMap.coe_mk]
        ring }
    4
    fun p ↦ by
      rw [ContinuousMap.norm_le _ (mul_nonneg (by norm_num) (norm_nonneg p))]
      intro t
      have h1 : ‖p.1 (c01Left t)‖ ≤ ‖p‖ :=
        (p.1.norm_coe_le_norm (c01Left t)).trans (norm_fst_le p)
      have h2 : ‖p.2 (c01Right t)‖ ≤ ‖p‖ :=
        (p.2.norm_coe_le_norm (c01Right t)).trans (norm_snd_le p)
      have h3 : ‖p.1 1‖ ≤ ‖p‖ := (p.1.norm_coe_le_norm 1).trans (norm_fst_le p)
      have h4 : ‖p.2 0‖ ≤ ‖p‖ := (p.2.norm_coe_le_norm 0).trans (norm_snd_le p)
      have hw0 : 0 ≤ c01Weight t := (Set.projIcc 0 1 zero_le_one (3 * (t : ℝ) - 1)).2.1
      have hw1 : c01Weight t ≤ 1 := (Set.projIcc 0 1 zero_le_one (3 * (t : ℝ) - 1)).2.2
      rw [Real.norm_eq_abs] at h1 h2 h3 h4 ⊢
      have hlin : |c01Weight t * p.1 1 + (1 - c01Weight t) * p.2 0| ≤ ‖p‖ := by
        calc |c01Weight t * p.1 1 + (1 - c01Weight t) * p.2 0|
            ≤ |c01Weight t * p.1 1| + |(1 - c01Weight t) * p.2 0| := abs_add_le _ _
          _ = c01Weight t * |p.1 1| + (1 - c01Weight t) * |p.2 0| := by
              rw [abs_mul, abs_mul, abs_of_nonneg hw0, abs_of_nonneg (sub_nonneg.mpr hw1)]
          _ ≤ c01Weight t * ‖p‖ + (1 - c01Weight t) * ‖p‖ := by gcongr
          _ = ‖p‖ := by ring
      calc |p.1 (c01Left t) + p.2 (c01Right t) -
              (c01Weight t * p.1 1 + (1 - c01Weight t) * p.2 0)|
          ≤ |p.1 (c01Left t) + p.2 (c01Right t)| +
              |c01Weight t * p.1 1 + (1 - c01Weight t) * p.2 0| := abs_sub _ _
        _ ≤ (|p.1 (c01Left t)| + |p.2 (c01Right t)|) +
              |c01Weight t * p.1 1 + (1 - c01Weight t) * p.2 0| := by
            gcongr; exact abs_add_le _ _
        _ ≤ (‖p‖ + ‖p‖) + ‖p‖ := by gcongr
        _ ≤ 4 * ‖p‖ := by linarith [norm_nonneg p]

private lemma c01ProdEmbed_apply
    (p : C(Set.Icc (0 : ℝ) 1, ℝ) × C(Set.Icc (0 : ℝ) 1, ℝ)) (t : Set.Icc (0 : ℝ) 1) :
    c01ProdEmbed p t =
      p.1 (c01Left t) + p.2 (c01Right t) - (c01Weight t * p.1 1 + (1 - c01Weight t) * p.2 0) :=
  rfl

private lemma isEmbedding_c01ProdEmbed : Topology.IsEmbedding c01ProdEmbed := by
  have hanti : AntilipschitzWith 1 c01ProdEmbed :=
    AntilipschitzWith.of_le_mul_dist fun p q ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub, NNReal.coe_one, one_mul]
      set r := p - q
      have hfst : ‖r.1‖ ≤ ‖c01ProdEmbed r‖ := by
        rw [ContinuousMap.norm_le _ (norm_nonneg _)]
        intro s
        let t : Set.Icc (0 : ℝ) 1 :=
          ⟨(s : ℝ) / 3, by linarith [s.2.1], by linarith [s.2.2]⟩
        have hφ₁ : c01Left t = s := by
          dsimp [c01Left]
          rw [show 3 * (t : ℝ) = (s : ℝ) by dsimp [t]; ring,
            Set.projIcc_of_mem zero_le_one s.2]
        have hφ₂ : c01Right t = 0 :=
          Set.projIcc_of_le_left zero_le_one (by dsimp [t]; linarith [s.2.2])
        have hw : c01Weight t = 0 := by
          dsimp [c01Weight]
          rw [Set.projIcc_of_le_left zero_le_one (by dsimp [t]; linarith [s.2.2])]
        have heval : c01ProdEmbed r t = r.1 s := by
          rw [c01ProdEmbed_apply, hφ₁, hφ₂, hw]
          ring
        rw [← heval]
        exact (c01ProdEmbed r).norm_coe_le_norm t
      have hsnd : ‖r.2‖ ≤ ‖c01ProdEmbed r‖ := by
        rw [ContinuousMap.norm_le _ (norm_nonneg _)]
        intro s
        let t : Set.Icc (0 : ℝ) 1 :=
          ⟨((s : ℝ) + 2) / 3, by linarith [s.2.1], by linarith [s.2.2]⟩
        have hφ₁ : c01Left t = 1 :=
          Set.projIcc_of_right_le zero_le_one (by dsimp [t]; linarith [s.2.1])
        have hφ₂ : c01Right t = s := by
          dsimp [c01Right]
          rw [show 3 * (t : ℝ) - 2 = (s : ℝ) by dsimp [t]; ring,
            Set.projIcc_of_mem zero_le_one s.2]
        have hw : c01Weight t = 1 := by
          dsimp [c01Weight]
          rw [Set.projIcc_of_right_le zero_le_one (by dsimp [t]; linarith [s.2.1])]
        have heval : c01ProdEmbed r t = r.2 s := by
          rw [c01ProdEmbed_apply, hφ₁, hφ₂, hw]
          ring
        rw [← heval]
        exact (c01ProdEmbed r).norm_coe_le_norm t
      rw [Prod.norm_def]
      exact max_le hfst hsnd
  exact hanti.isEmbedding c01ProdEmbed.continuous

/-- On $X = C([0, 1], \mathbb{R})$, $X$ is separable, $X \times X$ topologically embeds into
$X$, and $C([0, 1], \mathbb{R})$ topologically embeds into $X$, yet
$\mathcal{SS}(X, X) \neq \Phi_+(X, X)$ (witnessed by $\mathrm{id}_X$). -/
theorem corollary_3_7_counterexample :
    let X := C(Set.Icc (0 : ℝ) 1, ℝ)
    SeparableSpace X ∧
      (∃ E : (X × X) →L[ℝ] X, Topology.IsEmbedding E) ∧
      (∃ J : C(Set.Icc (0 : ℝ) 1, ℝ) →L[ℝ] X, Topology.IsEmbedding J) ∧
      {K : X →L[ℝ] X | K.IsStrictlySingular} ≠ phiPosSet ℝ X X := by
  dsimp only
  refine ⟨inferInstance, ⟨c01ProdEmbed, isEmbedding_c01ProdEmbed⟩,
    ⟨ContinuousLinearMap.id ℝ _, Topology.IsEmbedding.id⟩, fun heq ↦ ?_⟩
  have hid_pos : ContinuousLinearMap.id ℝ C(Set.Icc (0 : ℝ) 1, ℝ) ∈
      phiPosSet ℝ C(Set.Icc (0 : ℝ) 1, ℝ) C(Set.Icc (0 : ℝ) 1, ℝ) :=
    (mem_phiPosSet_iff ℝ _ _ _).mpr (isUpperSemiFredholm_of_bijective Function.bijective_id)
  rw [← heq] at hid_pos
  exact ContinuousLinearMap.not_isStrictlySingular_id_continuousMap_Icc ℝ hid_pos

private def natSumNatEquiv : ℕ ⊕ ℕ ≃ ℕ where
  toFun
    | Sum.inl n => 2 * n
    | Sum.inr n => 2 * n + 1
  invFun k := if k % 2 = 0 then Sum.inl (k / 2) else Sum.inr (k / 2)
  left_inv
    | Sum.inl n => by simp
    | Sum.inr n => by simp [Nat.add_mod]; omega
  right_inv k := by
    by_cases hk : k % 2 = 0
    · simp [hk]; omega
    · simp [hk]; omega

private def lpTwoProdEquiv :
    (lp (fun _ : ℕ ↦ ℝ) 2 × lp (fun _ : ℕ ↦ ℝ) 2) ≃L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 := by
  let X := lp (fun _ : ℕ ↦ ℝ) 2
  have hp2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hmem_fwd : ∀ p : WithLp 2 (X × X),
      Memℓp (Sum.elim (⇑p.fst) (⇑p.snd) ∘ natSumNatEquiv.symm) 2 := fun p ↦ by
    rw [memℓp_gen_iff hp2]
    exact (Summable.sum (fun s : ℕ ⊕ ℕ ↦ ‖Sum.elim (⇑p.fst) (⇑p.snd) s‖ ^ (2 : ℝ))
      ((lp.memℓp p.fst).summable hp2) ((lp.memℓp p.snd).summable hp2)).comp_injective
      natSumNatEquiv.symm.injective
  have hmem_inl : ∀ z : X, Memℓp (fun n ↦ z (natSumNatEquiv (Sum.inl n))) 2 := fun z ↦ by
    rw [memℓp_gen_iff hp2]
    exact ((lp.memℓp z).summable hp2).comp_injective
      (natSumNatEquiv.injective.comp Sum.inl_injective)
  have hmem_inr : ∀ z : X, Memℓp (fun n ↦ z (natSumNatEquiv (Sum.inr n))) 2 := fun z ↦ by
    rw [memℓp_gen_iff hp2]
    exact ((lp.memℓp z).summable hp2).comp_injective
      (natSumNatEquiv.injective.comp Sum.inr_injective)
  let equivLI : WithLp 2 (X × X) ≃ₗᵢ[ℝ] X :=
    { toFun := fun p ↦ ⟨Sum.elim (⇑p.fst) (⇑p.snd) ∘ natSumNatEquiv.symm, hmem_fwd p⟩
      map_add' := fun p q ↦ by
        ext k
        obtain ⟨s, rfl⟩ := natSumNatEquiv.surjective k
        change Sum.elim (⇑(p.fst + q.fst)) (⇑(p.snd + q.snd))
            (natSumNatEquiv.symm (natSumNatEquiv s)) =
          Sum.elim (⇑p.fst) (⇑p.snd) (natSumNatEquiv.symm (natSumNatEquiv s)) +
            Sum.elim (⇑q.fst) (⇑q.snd) (natSumNatEquiv.symm (natSumNatEquiv s))
        rw [Equiv.symm_apply_apply]
        rcases s with n | n <;> rfl
      map_smul' := fun r p ↦ by
        ext k
        obtain ⟨s, rfl⟩ := natSumNatEquiv.surjective k
        change Sum.elim (⇑(r • p.fst)) (⇑(r • p.snd))
            (natSumNatEquiv.symm (natSumNatEquiv s)) =
          r * Sum.elim (⇑p.fst) (⇑p.snd) (natSumNatEquiv.symm (natSumNatEquiv s))
        rw [Equiv.symm_apply_apply]
        rcases s with n | n <;> rfl
      invFun := fun z ↦ WithLp.toLp 2
        (⟨fun n ↦ z (natSumNatEquiv (Sum.inl n)), hmem_inl z⟩,
         ⟨fun n ↦ z (natSumNatEquiv (Sum.inr n)), hmem_inr z⟩)
      left_inv := fun p ↦ by
        apply withLp_prod_ext <;> ext n <;> simp
      right_inv := fun z ↦ by
        ext k
        obtain ⟨s, rfl⟩ := natSumNatEquiv.surjective k
        rcases s with n | n <;> simp
      norm_map' := fun p ↦ by
        have hsq_z :
            ‖(⟨Sum.elim (⇑p.fst) (⇑p.snd) ∘ natSumNatEquiv.symm, hmem_fwd p⟩ : X)‖ ^ 2 =
              ‖p.fst‖ ^ 2 + ‖p.snd‖ ^ 2 := by
          have hz := lp.norm_eq_tsum_rpow hp2
            (⟨Sum.elim (⇑p.fst) (⇑p.snd) ∘ natSumNatEquiv.symm, hmem_fwd p⟩ : X)
          have hfst := lp.norm_eq_tsum_rpow hp2 p.fst
          have hsnd := lp.norm_eq_tsum_rpow hp2 p.snd
          simp only [ENNReal.toReal_ofNat, one_div, Real.rpow_two] at hz hfst hsnd
          have hsum_z : ∑' k : ℕ, ‖(Sum.elim (⇑p.fst) (⇑p.snd) ∘ natSumNatEquiv.symm) k‖ ^ 2 =
              (∑' n : ℕ, ‖p.fst n‖ ^ 2) + (∑' n : ℕ, ‖p.snd n‖ ^ 2) := by
            rw [← Equiv.tsum_eq natSumNatEquiv]
            have hf1 : Summable (fun n : ℕ ↦ ‖p.fst n‖ ^ 2) := by
              simpa [Real.rpow_two] using (lp.memℓp p.fst).summable hp2
            have hf2 : Summable (fun n : ℕ ↦ ‖p.snd n‖ ^ 2) := by
              simpa [Real.rpow_two] using (lp.memℓp p.snd).summable hp2
            simpa using Summable.tsum_sum
              (f := fun s : ℕ ⊕ ℕ ↦ ‖Sum.elim (⇑p.fst) (⇑p.snd) s‖ ^ 2) hf1 hf2
          have hsq1 :
              ‖(⟨Sum.elim (⇑p.fst) (⇑p.snd) ∘ natSumNatEquiv.symm, hmem_fwd p⟩ : X)‖ ^ 2 =
                ∑' k : ℕ, ‖(Sum.elim (⇑p.fst) (⇑p.snd) ∘ natSumNatEquiv.symm) k‖ ^ 2 := by
            rw [hz, ← Real.rpow_natCast, ← Real.rpow_mul (tsum_nonneg fun _ ↦ sq_nonneg _)]
            norm_num
          have hsq2 : ‖p.fst‖ ^ 2 = ∑' n : ℕ, ‖p.fst n‖ ^ 2 := by
            rw [hfst, ← Real.rpow_natCast, ← Real.rpow_mul (tsum_nonneg fun _ ↦ sq_nonneg _)]
            norm_num
          have hsq3 : ‖p.snd‖ ^ 2 = ∑' n : ℕ, ‖p.snd n‖ ^ 2 := by
            rw [hsnd, ← Real.rpow_natCast, ← Real.rpow_mul (tsum_nonneg fun _ ↦ sq_nonneg _)]
            norm_num
          rw [hsq1, hsq2, hsq3, hsum_z]
        have hsq_p : ‖p‖ ^ 2 = ‖p.fst‖ ^ 2 + ‖p.snd‖ ^ 2 :=
          WithLp.prod_norm_sq_eq_of_L2 p
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hsq_z.trans hsq_p.symm) }
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm.trans equivLI.toContinuousLinearEquiv

/-- Non-vacuity witness on $X = \ell^2(\mathbb{N}, \mathbb{R})$: $\Phi_+(X, X)$ is nonempty,
$X \times X \simeq_L X$, $X$ is subprojective, $\mathrm{id}_X \in \Phi_+(X, X) \setminus
\Phi\mathcal{S}(X, X)$, and $0 \in \Phi\mathcal{S}(X, X)$. -/
theorem nonvacuity_phiSingular_lp_two :
    let X := lp (fun _ : ℕ ↦ ℝ) 2
    (phiPosSet ℝ X X).Nonempty ∧
      Nonempty ((X × X) ≃L[ℝ] X) ∧
      NormedSpace.IsSubprojective ℝ X ∧
      ContinuousLinearMap.id ℝ X ∈ phiPosSet ℝ X X \ phiSingular ℝ X X ∧
      (0 : X →L[ℝ] X) ∈ phiSingular ℝ X X := by
  dsimp only
  let X := lp (fun _ : ℕ ↦ ℝ) 2
  have hid_pos : ContinuousLinearMap.id ℝ X ∈ phiPosSet ℝ X X :=
    (mem_phiPosSet_iff ℝ X X _).mpr (isUpperSemiFredholm_of_bijective Function.bijective_id)
  have hid_not_phi : ContinuousLinearMap.id ℝ X ∉ phiSingular ℝ X X := by
    intro hid_mem
    have hpair_usf : (pairOp (0 : X →L[ℝ] X) (ContinuousLinearMap.id ℝ X)).IsUpperSemiFredholm := by
      have hiso : Isometry (pairOp (0 : X →L[ℝ] X) (ContinuousLinearMap.id ℝ X)) :=
        AddMonoidHomClass.isometry_of_norm _ fun x ↦ by simp
      exact isUpperSemiFredholm_of_isEmbedding hiso.isEmbedding
    have h0_usf : (0 : X →L[ℝ] X).IsUpperSemiFredholm :=
      (mem_phiSingular_iff ℝ X X _).mp hid_mem (0 : X →L[ℝ] X) hpair_usf
    have hX_fin : FiniteDimensional ℝ X := by
      have hker : FiniteDimensional ℝ (0 : X →L[ℝ] X).ker := h0_usf.finite_ker
      have htop : (0 : X →L[ℝ] X).ker = ⊤ := by ext x; simp
      rw [htop] at hker
      exact Module.Finite.equiv (Submodule.topEquiv (R := ℝ) (M := X))
    have hli : LinearIndependent ℝ (fun n : ℕ ↦ lp.single 2 n (1 : ℝ)) := by
      rw [linearIndependent_iff']
      intro s c hc i hi
      have h : (∑ j ∈ s, c j • lp.single 2 j (1 : ℝ)) i = 0 := by
        rw [hc]
        rfl
      rw [lp.coeFn_sum, Finset.sum_apply] at h
      simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply, Pi.single_apply,
        mul_ite, mul_one, mul_zero] at h
      have hsum : (∑ j ∈ s, if i = j then c j else 0) = c i := by
        rw [Finset.sum_ite_eq]
        split_ifs
        rfl
      exact hsum.symm.trans h
    exact Infinite.not_finite hli.finite
  exact ⟨⟨ContinuousLinearMap.id ℝ X, hid_pos⟩, ⟨lpTwoProdEquiv⟩,
    lp.isSubprojective_two, ⟨hid_pos, hid_not_phi⟩,
    isStrictlySingular_subset_phiSingular ContinuousLinearMap.isStrictlySingular_zero⟩

end FixedSpaceWitnesses

end

end Papers.arxiv_2302_04506
