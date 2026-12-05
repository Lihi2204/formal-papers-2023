module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Hajłasz, Armin Schikorra, "On the
   Gromov non-embedding theorem", arXiv:2303.12960, https://arxiv.org/abs/2303.12960, DOI:
   https://doi.org/10.1090/proc/17688. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.SubRiemannian.CayleyHeisenberg.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.Analysis.Holder.Little

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Papers.arxiv_2303_12960.AlexanderDualityForm
import Papers.arxiv_2303_12960.Defs
import Papers.arxiv_2303_12960.FormDecomposition
import Papers.arxiv_2303_12960.MetricComparison
import Papers.arxiv_2303_12960.MollifierEstimates
import TauCeti.Analysis.Calculus.DifferentialForm.Integral
import TauCeti.Analysis.Calculus.DifferentialForm.Regularity
import TauCeti.Analysis.Calculus.DifferentialForm.Wedge

/-!
# Main Non-Embedding Theorems (Hajłasz–Schikorra, Section 1 and Section 3)

This module proves the main results of Hajłasz–Schikorra (`arXiv:2303.12960`):
* **Theorem 1.2 (`T2`)** (`not_exists_holder_sphere_embedding`): for `n ≥ 1`, `m ≥ n + 1`,
  `1/2 ≤ γ ≤ (n + 1)/(n + 2)`, and `θ = (n + 1)/n - 2γ/n`, there is no map
  `f ∈ C^{0,γ+}(𝔹^m, ℍ^n) ∩ C^{0,θ}(𝔹^m, ℝ^{2n+1})` or
  `f ∈ C^{0,γ}(𝔹^m, ℍ^n) ∩ C^{0,θ+}(𝔹^m, ℝ^{2n+1})` whose restriction to `𝕊^{m-1}` is a
  topological embedding.
* **Corollary 1.3 (`T3`)** (`not_exists_littleHolder_sphere_embedding`): for `m ≥ n + 1`, there is
  no `f ∈ C^{0,(n+1)/(n+2)+}(𝔹^m, ℍ^n)` whose restriction to `𝕊^{m-1}` is a topological embedding.
* **Corollary 1.4 (`T4`)** (`not_exists_littleHalf_lipschitz_embedding`): for `m ≥ n + 1`, there is
  no topological embedding `f ∈ C^{0,1/2+}(𝔹^m, ℍ^n) ∩ C^{0,1}(𝔹^m, ℝ^{2n+1})`.
* **Theorem 1.1 (`T1`)** (`gromov_non_embedding`): every `γ`-Hölder embedding `f : ℝ^m → ℍ^n`
  with `m ≥ n + 1` satisfies `γ ≤ (n + 1)/(n + 2)`.
* **Sharpness / Non-vacuity** (`exists_halfHolder_lipschitz_embedding_heisenberg`): for `n ≥ 1`,
  the horizontal embedding `𝔹^{n+1} ↪ ℍ^n` belongs to
  `C^{0,1/2}(𝔹^{n+1}, ℍ^n) ∩ C^{0,1}(𝔹^{n+1}, ℝ^{2n+1})`, showing that the little-Hölder
  condition in Corollary 1.4 and Theorem 1.2 is non-vacuous and sharp.

All proofs use only standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory Metric Set Topology Filter
open scoped ContDiff NNReal

namespace Papers.arxiv_2303_12960

/-! ### Little Hölder Regularity Helpers -/

section LittleHolderHelpers

/-- A little `γ`-Hölder map with `γ > 0` is continuous. -/
private theorem continuous_of_memLittleHolder {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {γ : ℝ≥0} (hγ : 0 < γ) {f : X → Y}
    (hf : TauCeti.MemLittleHolder γ f) : Continuous f := by
  rw [Metric.continuous_iff]
  intro x ε hε
  obtain ⟨δ₁, hδ₁, h1⟩ := (TauCeti.memLittleHolder_iff.1 hf) 1 one_pos
  have hγ_pos : (0 : ℝ) < (γ : ℝ) := NNReal.coe_pos.2 hγ
  refine ⟨min δ₁ ((ε / 2) ^ ((γ : ℝ)⁻¹)), lt_min hδ₁ (Real.rpow_pos_of_pos (half_pos hε) _),
    fun y hy ↦ ?_⟩
  have hy1 : dist y x < δ₁ := lt_of_lt_of_le hy (min_le_left _ _)
  have hy2 : dist y x ≤ (ε / 2) ^ ((γ : ℝ)⁻¹) := (lt_of_lt_of_le hy (min_le_right _ _)).le
  calc dist (f y) (f x) ≤ 1 * dist y x ^ (γ : ℝ) := h1 y x hy1
    _ = dist y x ^ (γ : ℝ) := one_mul _
    _ ≤ ((ε / 2) ^ ((γ : ℝ)⁻¹)) ^ (γ : ℝ) :=
        Real.rpow_le_rpow dist_nonneg hy2 hγ_pos.le
    _ = ε / 2 := by
        rw [← Real.rpow_mul (half_pos hε).le, inv_mul_cancel₀ hγ_pos.ne', Real.rpow_one]
    _ < ε := half_lt_self hε

/-- On a compact space, every little `γ`-Hölder map (`γ > 0`) is globally `γ`-Hölder. -/
private theorem exists_holderWith_of_memLittleHolder {X Y : Type*} [PseudoMetricSpace X]
    [CompactSpace X] [PseudoMetricSpace Y] {γ : ℝ≥0} (hγ : 0 < γ) {f : X → Y}
    (hf : TauCeti.MemLittleHolder γ f) : ∃ C : ℝ≥0, HolderWith C γ f := by
  have hf_cont : Continuous f := continuous_of_memLittleHolder hγ hf
  obtain ⟨D, hD⟩ := Metric.isBounded_iff.1 (isCompact_range hf_cont).isBounded
  obtain ⟨δ, hδ, hδf⟩ := (TauCeti.memLittleHolder_iff.1 hf) 1 one_pos
  let M : ℝ := max D 0
  have hM : 0 ≤ M := le_max_right D 0
  have hγ_pos : (0 : ℝ) < (γ : ℝ) := NNReal.coe_pos.2 hγ
  have hδγ : 0 < δ ^ (γ : ℝ) := Real.rpow_pos_of_pos hδ _
  let C : ℝ≥0 := ⟨max 1 (M / δ ^ (γ : ℝ)), by positivity⟩
  refine ⟨C, fun x y ↦ ?_⟩
  rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hγ_pos.le]
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg]
  refine ENNReal.ofReal_le_ofReal ?_
  by_cases hxy : dist x y < δ
  · calc dist (f x) (f y) ≤ 1 * dist x y ^ (γ : ℝ) := hδf x y hxy
      _ ≤ (C : ℝ) * dist x y ^ (γ : ℝ) := by
          gcongr
          exact le_max_left 1 _
  · push Not at hxy
    have hdist : dist (f x) (f y) ≤ M :=
      (hD (mem_range_self x) (mem_range_self y)).trans (le_max_left D 0)
    calc dist (f x) (f y) ≤ M := hdist
      _ = M / δ ^ (γ : ℝ) * δ ^ (γ : ℝ) := (div_mul_cancel₀ M hδγ.ne').symm
      _ ≤ (C : ℝ) * dist x y ^ (γ : ℝ) := by
          gcongr
          exact le_max_right 1 _

/-- Continuous linear map induced by `ContinuousAlternatingMap.domDomCongr (finCongr h)`. -/
private def domDomCongrCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℕ} (h : a = b) : (E [⋀^Fin a]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin b]→L[ℝ] ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f.domDomCongr (finCongr h)
      map_add' := fun f g ↦ ContinuousAlternatingMap.domDomCongr_add _ f g
      map_smul' := fun c f ↦ ContinuousAlternatingMap.domDomCongr_smul _ c f } 1 fun f ↦ by
    rw [one_mul]
    refine ContinuousAlternatingMap.opNorm_le_bound _ (norm_nonneg f) fun v ↦ ?_
    change ‖f (v ∘ Fin.cast h)‖ ≤ ‖f‖ * ∏ i : Fin b, ‖v i‖
    exact (f.le_opNorm _).trans_eq (congrArg (‖f‖ * ·)
      (Fintype.prod_equiv (finCongr h) _ _ fun _ ↦ rfl))

/-- Reindexing the second factor of a wedge product commutes with reindexing the wedge. -/
private theorem wedge_domDomCongr_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b b' : ℕ} (h : b = b') (f : E [⋀^Fin a]→L[ℝ] ℝ) (g : E [⋀^Fin b]→L[ℝ] ℝ) :
    (f.wedge g).domDomCongr (finCongr (by omega)) =
      f.wedge (g.domDomCongr (finCongr h)) := by
  subst h; ext v; rfl

/-- Isometric coordinate inclusion `ℝ^{n+1} ↪ ℝ^m` for `n + 1 ≤ m`. -/
private def subspaceIncl {n m : ℕ} (hmn : n + 1 ≤ m) :
    EuclideanSpace ℝ (Fin (n + 1)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) :=
  { toFun := fun x ↦ WithLp.toLp 2 (fun i : Fin m ↦ if h : i.val < n + 1 then x ⟨i.val, h⟩ else 0)
    map_add' := fun x y ↦ by
      ext i; simp only [PiLp.add_apply]; split_ifs <;> simp
    map_smul' := fun c x ↦ by
      ext i; simp only [PiLp.smul_apply, RingHom.id_apply]; split_ifs <;> simp
    norm_map' := fun x ↦ by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq]
      have hsub : Finset.univ.image (Fin.castLE hmn) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub (fun i _ hi ↦ by
        have hlt : ¬ i.val < n + 1 := fun h ↦ hi (Finset.mem_image.2
          ⟨⟨i.val, h⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        change ‖(if h : i.val < n + 1 then x ⟨i.val, h⟩ else 0)‖ ^ 2 = 0
        simp [hlt])]
      rw [Finset.sum_image (fun a _ b _ hab ↦ Fin.castLE_injective hmn hab)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change ‖(if h : (Fin.castLE hmn j).val < n + 1
          then x ⟨(Fin.castLE hmn j).val, h⟩ else 0)‖ ^ 2 = ‖x j‖ ^ 2
      rw [dite_eq_left (show (Fin.castLE hmn j).val < n + 1 from j.isLt)]
      rfl }

/-- Integration by parts on `B(0, 1) ⊆ ℝ^{n+1}`: when `g : ℝ^{n+1} → ℝ^{2n+1}` is smooth and
`g(S^n)` is disjoint from `tsupport δ`, we have
`∫_{B(0,1)} g^*(dα ∧ δ) = ∫_{B(0,1)} g^*(α ∧ dδ)`. -/
private theorem formIntegralOn_ball_extDeriv_contactForm_wedge {n : ℕ} (hn : 1 ≤ n)
    {g : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (2 * n + 1))}
    (hg : ContDiff ℝ ∞ g)
    {δ : EuclideanSpace ℝ (Fin (2 * n + 1)) →
      EuclideanSpace ℝ (Fin (2 * n + 1)) [⋀^Fin (n - 1)]→L[ℝ] ℝ}
    (hδ : ContDiff ℝ ∞ δ)
    (hdisj : Disjoint (g '' Metric.sphere 0 1) (tsupport δ)) :
    formIntegralOn (Metric.ball 0 1)
      (formPullback g fun p ↦
        ((extDeriv (contactForm n) p).wedge (δ p)).domDomCongr (finCongr (by omega))) =
    formIntegralOn (Metric.ball 0 1)
      (formPullback g fun p ↦
        ((contactForm n p).wedge (extDeriv δ p)).domDomCongr (finCongr (by omega))) := by
  let ψ : EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (n - 1)]→L[ℝ] ℝ :=
    Set.indicator (Metric.ball 0 1) (formPullback g δ)
  have hpb_δ : ContDiff ℝ ∞ (formPullback g δ) := contDiff_formPullback hg hδ
  have hpb_α : ContDiff ℝ ∞ (formPullback g (contactForm n)) :=
    contDiff_formPullback hg (contDiff_contactForm n)
  have hψ_in : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      ψ =ᶠ[𝓝 x] formPullback g δ := fun x hx ↦ by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact Set.indicator_of_mem hy _
  have hψ_out_closed : ∀ x, 1 < ‖x‖ → ψ =ᶠ[𝓝 x] 0 := fun x hx ↦ by
    have hopen : IsOpen {y : EuclideanSpace ℝ (Fin (n + 1)) | 1 < ‖y‖} :=
      isOpen_lt continuous_const continuous_norm
    filter_upwards [hopen.mem_nhds hx] with y hy
    have hnot : y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := by
      rw [mem_ball_zero_iff]; linarith [Set.mem_ofPred.1 hy]
    exact Set.indicator_of_notMem hnot _
  have hψ_sphere : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      ψ =ᶠ[𝓝 x] 0 := fun x hx ↦ by
    have hnot : g x ∉ tsupport δ := Set.disjoint_left.1 hdisj ⟨x, hx, rfl⟩
    have hopen : IsOpen (g ⁻¹' (tsupport δ)ᶜ) :=
      (isClosed_tsupport δ).isOpen_compl.preimage hg.continuous
    filter_upwards [hopen.mem_nhds hnot] with y hy
    by_cases hyb : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
    · dsimp only [ψ]; rw [Set.indicator_of_mem hyb]
      have hδ0 : δ (g y) = 0 := image_eq_zero_of_notMem_tsupport hy
      ext v; simp [hδ0]
    · exact Set.indicator_of_notMem hyb _
  have hψ_cd : ContDiff ℝ 1 ψ := by
    rw [contDiff_iff_contDiffAt]
    intro x
    rcases lt_trichotomy ‖x‖ 1 with hlt | heq | hgt
    · exact ((hpb_δ.of_le (by simp)).contDiffAt).congr_of_eventuallyEq
        (hψ_in x (mem_ball_zero_iff.2 hlt))
    · exact (contDiffAt_const (c := 0)).congr_of_eventuallyEq
        (hψ_sphere x (mem_sphere_zero_iff_norm.2 heq))
    · exact (contDiffAt_const (c := 0)).congr_of_eventuallyEq (hψ_out_closed x hgt)
  have hψ_cs : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1) fun x hx ↦ by
      by_contra hnot
      have hnotb : x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
        fun hb ↦ hnot (ball_subset_closedBall hb)
      exact hx (Set.indicator_of_notMem hnotb _)
  have hψ_extDeriv_in : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      extDeriv ψ x = formPullback g (extDeriv δ) x := fun x hx ↦ by
    have h1 : extDeriv ψ x = extDeriv (formPullback g δ) x := by
      simp only [extDeriv, (hψ_in x hx).fderiv_eq]
    rw [h1, extDeriv_formPullback ((hg.of_le (by simp)).contDiffAt)
      (hδ.differentiable (by simp) (g x))]
  have hψ_extDeriv_out : ∀ x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      extDeriv ψ x = 0 := fun x hx ↦ by
    rw [mem_ball_zero_iff, not_lt] at hx
    have hev : ψ =ᶠ[𝓝 x] 0 := by
      rcases eq_or_lt_of_le hx with heq | hgt
      · exact hψ_sphere x (mem_sphere_zero_iff_norm.2 heq.symm)
      · exact hψ_out_closed x hgt
    have h1 : extDeriv ψ x = extDeriv (0 : EuclideanSpace ℝ (Fin (n + 1)) →
        EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (n - 1)]→L[ℝ] ℝ) x := by
      simp only [extDeriv, hev.fderiv_eq]
    rw [h1]; ext v; simp [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  have hibp := (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis
    |>.integral_extDeriv_wedge_eq_integral_wedge_extDeriv (k := 1) (l := n - 1) (by omega)
    (hpb_α.of_le (by simp)) hψ_cd hψ_cs
  rw [(EuclideanSpace.basisFun (Fin (n + 1)) ℝ).addHaar_eq_volume] at hibp
  have hsign : -(-1 : ℝ) ^ (1 : ℕ) = 1 := by norm_num
  rw [hsign, one_mul] at hibp
  have hLHS : formIntegralOn (Metric.ball 0 1)
      (formPullback g fun p ↦
        ((extDeriv (contactForm n) p).wedge (δ p)).domDomCongr (finCongr (by omega))) =
      ∫ x, (extDeriv (formPullback g (contactForm n)) x).wedge (ψ x)
        ((EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis ∘ Fin.cast (by omega)) := by
    rw [formIntegralOn_def]
    symm
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.ball 0 1) (fun x hx ↦ by
      simp [ψ, Set.indicator_of_notMem hx, ContinuousAlternatingMap.wedge_def])]
    refine setIntegral_congr_fun isOpen_ball.measurableSet fun x hx ↦ ?_
    rw [formPullback_domDomCongr, formPullback_wedge,
      extDeriv_formPullback ((hg.of_le (by simp)).contDiffAt)
        ((contDiff_contactForm n).differentiable (by simp) (g x))]
    simp only [ψ, Set.indicator_of_mem hx, ContinuousAlternatingMap.domDomCongr_apply]
    rfl
  have hRHS : formIntegralOn (Metric.ball 0 1)
      (formPullback g fun p ↦
        ((contactForm n p).wedge (extDeriv δ p)).domDomCongr (finCongr (by omega))) =
      ∫ x, (formPullback g (contactForm n) x).wedge (extDeriv ψ x)
        ((EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis ∘ Fin.cast (by omega)) := by
    rw [formIntegralOn_def]
    symm
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.ball 0 1) (fun x hx ↦ by
      simp [hψ_extDeriv_out x hx, ContinuousAlternatingMap.wedge_def])]
    refine setIntegral_congr_fun isOpen_ball.measurableSet fun x hx ↦ ?_
    rw [formPullback_domDomCongr, formPullback_wedge, hψ_extDeriv_in x hx]
    simp only [ContinuousAlternatingMap.domDomCongr_apply]
    rfl
  rw [hLHS, hRHS, hibp]

/-- Every compactly supported continuous function on a normed space is uniformly bounded by a
nonnegative constant. -/
private theorem exists_norm_le_of_hasCompactSupport {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {f : E → F}
    (hf_cont : Continuous f) (hf_cs : HasCompactSupport f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖f x‖ ≤ M := by
  obtain ⟨M, hM⟩ := hf_cont.bounded_above_of_compact_support hf_cs
  exact ⟨max M 0, le_max_right M 0, fun x ↦ (hM x).trans (le_max_left M 0)⟩

end LittleHolderHelpers

/-! ### Theorem 1.2 (`T2`): General Non-Embedding Theorem -/

section MainTheorems

/-- Core case `m = n + 1` of Theorem 1.2 (`T2`, `main.tex:530-585`). -/
private theorem not_exists_holder_sphere_embedding_eq {n : ℕ} (hn : 1 ≤ n)
    {γ θ : ℝ≥0}
    (hγ_lo : (1 / 2 : ℝ) ≤ γ)
    (hγ_hi : (γ : ℝ) ≤ (n + 1 : ℝ) / (n + 2 : ℝ))
    (hθ : (θ : ℝ) = (n + 1 : ℝ) / (n : ℝ) - 2 * (γ : ℝ) / (n : ℝ)) :
    ¬ ∃ f : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → CRHeisenberg n,
      ((TauCeti.MemLittleHolder γ f ∧
          ∃ Cθ : ℝ≥0, HolderWith Cθ θ (CRHeisenberg.euclidCoords n ∘ f)) ∨
        ((∃ Cγ : ℝ≥0, HolderWith Cγ γ f) ∧
          TauCeti.MemLittleHolder θ (CRHeisenberg.euclidCoords n ∘ f))) ∧
      Topology.IsEmbedding (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
        f ⟨x.1, Metric.sphere_subset_closedBall x.2⟩) := by
  rintro ⟨f, hreg, hf_emb⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  have hγ_pos : 0 < γ := NNReal.coe_pos.1 (by linarith)
  have hθ_pos : 0 < θ := by
    rw [← NNReal.coe_pos, hθ]
    have h1 : 2 * (γ : ℝ) ≤ 2 * ((n + 1 : ℝ) / (n + 2 : ℝ)) := by linarith
    have h2 : 2 * ((n + 1 : ℝ) / (n + 2 : ℝ)) < (n + 1 : ℝ) := by
      have hn2 : (0 : ℝ) < n + 2 := by positivity
      rw [mul_div_assoc', div_lt_iff₀ hn2]
      nlinarith
    have : 2 * (γ : ℝ) / (n : ℝ) < (n + 1 : ℝ) / (n : ℝ) :=
      div_lt_div_of_pos_right (lt_of_le_of_lt h1 h2) hn_pos
    linarith
  have hCγ : ∃ Cγ : ℝ≥0, HolderWith Cγ γ f := by
    rcases hreg with ⟨hml, _⟩ | ⟨hC, _⟩
    · exact exists_holderWith_of_memLittleHolder hγ_pos hml
    · exact hC
  have hCθ : ∃ Cθ : ℝ≥0, HolderWith Cθ θ (CRHeisenberg.euclidCoords n ∘ f) := by
    rcases hreg with ⟨_, hC⟩ | ⟨_, hml⟩
    · exact hC
    · exact exists_holderWith_of_memLittleHolder hθ_pos hml
  obtain ⟨Cγ, hf_γ⟩ := hCγ
  obtain ⟨Cθ, hf_θ⟩ := hCθ
  have hf_cont : Continuous f := hf_γ.continuous hγ_pos
  -- Extend `f` to `ℝ^{n+1}` by radial retraction.
  let F : EuclideanSpace ℝ (Fin (n + 1)) → CRHeisenberg n := f ∘ radialRetract (n + 1)
  let FE : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (2 * n + 1)) :=
    CRHeisenberg.euclidCoords n ∘ F
  have hF_cont : Continuous F := continuous_comp_radialRetract hf_cont
  have hFE_cont : Continuous FE := (CRHeisenberg.euclidCoords n).continuous.comp hF_cont
  have hF_γ : HolderWith Cγ γ F := holderWith_comp_radialRetract hf_γ
  have hFE_θ : HolderWith Cθ θ FE :=
    holderWith_comp_radialRetract (f := CRHeisenberg.euclidCoords n ∘ f) hf_θ
  have hml_or : TauCeti.MemLittleHolder γ F ∨ TauCeti.MemLittleHolder θ FE := by
    rcases hreg with ⟨hml, _⟩ | ⟨_, hml⟩
    · exact Or.inl (memLittleHolder_comp_radialRetract hml)
    · exact Or.inr (memLittleHolder_comp_radialRetract (f := CRHeisenberg.euclidCoords n ∘ f) hml)
  -- Choose a standard mollifier and sequence of scales `s_i = 1 / (i + 2) ∈ (0, 1)`.
  obtain ⟨φ, hφ⟩ := exists_isStandardMollifier (n + 1)
  let s : ℕ → ℝ := fun i ↦ ((i : ℝ) + 2)⁻¹
  have hs_pos : ∀ i, 0 < s i := fun i ↦ inv_pos.2 (by positivity)
  have hs_lt_one : ∀ i, s i < 1 := fun i ↦
    inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) i])
  have hs_lim : Tendsto s atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let f_seq : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (2 * n + 1)) :=
    fun i ↦ mollify φ (s i) FE
  have hf_seq_cd : ∀ i, ContDiff ℝ ∞ (f_seq i) := fun i ↦ contDiff_mollify hφ (hs_pos i) hFE_cont
  -- Apply Lemma 2.6 (`T10`) to `euclidCoords n ∘ f|_{S^n}`.
  let fS : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
      EuclideanSpace ℝ (Fin (2 * n + 1)) :=
    fun x ↦ CRHeisenberg.euclidCoords n (f ⟨x.1, Metric.sphere_subset_closedBall x.2⟩)
  have hfS_emb : Topology.IsEmbedding fS := (CRHeisenberg.euclidCoords n).isEmbedding.comp hf_emb
  have hFE_sphere : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, FE x.1 = fS x :=
    fun x ↦ by
      change CRHeisenberg.euclidCoords n (f (radialRetract (n + 1) x.1)) =
        CRHeisenberg.euclidCoords n (f ⟨x.1, Metric.sphere_subset_closedBall x.2⟩)
      rw [radialRetract_of_mem_closedBall (n + 1) ⟨x.1, Metric.sphere_subset_closedBall x.2⟩]
  have htend_unif : TendstoUniformly
      (fun i (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ↦ f_seq i x.1)
      fS atTop := by
    have hunif := tendstoUniformlyOn_mollify hφ hFE_cont (isCompact_sphere 0 1) hs_pos hs_lim
    rw [Metric.tendstoUniformlyOn_iff] at hunif
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [hunif ε hε] with i hi x
    rw [← hFE_sphere x]
    exact hi x.1 x.2
  obtain ⟨κ, hκ_cd, hκ_cs, hκ_disj, _hκ_closed, hκ_int⟩ :=
    exists_closedForm_of_sphere_embedding (show n < 2 * n + 1 by omega) fS hfS_emb
  obtain ⟨i₁, hi₁⟩ := hκ_int f_seq hf_seq_cd htend_unif
  -- Apply Lemma 2.5 (`T9`) to decompose `κ = α ∧ β + dα ∧ δ`.
  obtain ⟨β, δ, ⟨hβ_cd, hδ_cd⟩, _, hκ_decomp, _, hsupp_eq⟩ := contactForm_decomposition hn hκ_cd
  have hβ_sub : tsupport β ⊆ tsupport κ := hsupp_eq ▸ Set.subset_union_left
  have hδ_sub : tsupport δ ⊆ tsupport κ := hsupp_eq ▸ Set.subset_union_right
  have hβ_cs : HasCompactSupport β := hκ_cs.of_isClosed_subset (isClosed_tsupport β) hβ_sub
  have hδ_cs : HasCompactSupport δ := hκ_cs.of_isClosed_subset (isClosed_tsupport δ) hδ_sub
  have hδ_disj : Disjoint (tsupport δ) (Set.range fS) := hκ_disj.mono_left hδ_sub
  -- For sufficiently large `i`, `f_seq i (S^n)` is disjoint from `tsupport δ`.
  obtain ⟨ρ, hρ, hthick⟩ := (isCompact_range hfS_emb.continuous).exists_thickening_subset_open
    (isClosed_tsupport δ).isOpen_compl (Set.disjoint_right.1 hδ_disj)
  obtain ⟨i₂, hi₂⟩ := Filter.eventually_atTop.1 (Metric.tendstoUniformly_iff.1 htend_unif ρ hρ)
  -- Build the bounded smooth `n`-form `η = β + dδ` on `ℝ^{2n+1}`.
  let η : EuclideanSpace ℝ (Fin (2 * n + 1)) →
      EuclideanSpace ℝ (Fin (2 * n + 1)) [⋀^Fin n]→L[ℝ] ℝ :=
    fun p ↦ β p + (extDeriv δ p).domDomCongr (finCongr (by omega))
  have hη_cont : Continuous η := by
    have hed_cont : Continuous (extDeriv δ) :=
      (TauCeti.contDiff_extDeriv (r := (∞ : WithTop ℕ∞)) (p := (∞ : WithTop ℕ∞)) hδ_cd
        (by simp)).continuous
    exact hβ_cd.continuous.add
      ((domDomCongrCLM (show n - 1 + 1 = n by omega)).continuous.comp hed_cont)
  have hη_cs : HasCompactSupport η := by
    have hcomp : HasCompactSupport (fun p ↦ (extDeriv δ p).domDomCongr
        (finCongr (show n - 1 + 1 = n by omega))) :=
      hδ_cs.extDeriv.comp_left
        (g := domDomCongrCLM (show n - 1 + 1 = n by omega))
        (map_zero _)
    exact hβ_cs.add hcomp
  obtain ⟨Mη, hMη_nonneg, hMη⟩ := exists_norm_le_of_hasCompactSupport hη_cont hη_cs
  -- Uniform bound constant `K ≥ 0` so that for `i ≥ max i₁ i₂`,
  -- `1 ≤ K * [F]^2_{γ, 2 s_i, B(0, 2)} * [FE]^n_{θ, s_i, B(0, 2)}`.
  have hIφ_nonneg : 0 ≤ ∫ z, ‖fderiv ℝ φ z‖ := integral_nonneg fun _ ↦ norm_nonneg _
  have hvol_fin : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ≠ ⊤ :=
    measure_ball_lt_top.ne
  let K : ℝ := (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) *
    ((1 + n).choose 1 : ℝ) *
    ((4 : ℝ) ^ (γ : ℝ) * (∫ z, ‖fderiv ℝ φ z‖)) *
    (Mη * (∫ z, ‖fderiv ℝ φ z‖) ^ n)
  have hK_nonneg : 0 ≤ K := by positivity
  have hbound : ∀ i ≥ max i₁ i₂,
      (1 : ℝ) ≤ K *
        localHolderSeminorm (γ : ℝ) (2 * s i) (Metric.ball 0 2) F ^ 2 *
        localHolderSeminorm (θ : ℝ) (s i) (Metric.ball 0 2) FE ^ n := by
    intro i hi
    have hdisj_i : Disjoint (f_seq i '' Metric.sphere 0 1) (tsupport δ) :=
      Set.disjoint_left.2 fun _ ⟨x, hxs, hfx⟩ ↦ hthick (hfx ▸ Metric.mem_thickening_iff.2
        ⟨fS ⟨x, hxs⟩, mem_range_self _,
          by rw [dist_comm]; exact hi₂ i (le_of_max_le_right hi) ⟨x, hxs⟩⟩)
    -- Step 1: `1 = ∫_{B(0, 1)} f_i^* κ = ∫_{B(0, 1)} f_i^* α ∧ f_i^* η`.
    have h1 : formIntegralOn (Metric.ball 0 1) (formPullback (f_seq i) κ) = 1 :=
      hi₁ i (le_of_max_le_left hi)
    have hsplit : formIntegralOn (Metric.ball 0 1) (formPullback (f_seq i) κ) =
        formIntegralOn (Metric.ball 0 1)
          (formPullback (f_seq i) fun p ↦
            ((contactForm n p).wedge (β p)).domDomCongr (finCongr (by omega))) +
        formIntegralOn (Metric.ball 0 1)
          (formPullback (f_seq i) fun p ↦
            ((extDeriv (contactForm n) p).wedge (δ p)).domDomCongr (finCongr (by omega))) := by
      have hint_pb : ∀ (ζ : EuclideanSpace ℝ (Fin (2 * n + 1)) →
          EuclideanSpace ℝ (Fin (2 * n + 1)) [⋀^Fin (n + 1)]→L[ℝ] ℝ),
          ContDiff ℝ ∞ ζ →
          IntegrableOn (fun x ↦ formPullback (f_seq i) ζ x
            (EuclideanSpace.basisFun (Fin (n + 1)) ℝ)) (Metric.ball 0 1) := fun ζ hζ ↦
        (((ContinuousAlternatingMap.apply ℝ _ ℝ _).continuous.comp
          (contDiff_formPullback (r := (⊤ : ℕ∞)) (hf_seq_cd i) hζ).continuous).continuousOn
            |>.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
      have hcd1 : ContDiff ℝ ∞ (fun p ↦
          ((contactForm n p).wedge (β p)).domDomCongr
            (finCongr (show 1 + n = n + 1 by omega))) := by
        change ContDiff ℝ ∞ ((domDomCongrCLM (show 1 + n = n + 1 by omega)) ∘
          fun p ↦ (contactForm n p).wedge (β p))
        exact (domDomCongrCLM (show 1 + n = n + 1 by omega)).contDiff.comp
          ((contDiff_contactForm n).wedge hβ_cd)
      have hcd2 : ContDiff ℝ ∞ (fun p ↦
          ((extDeriv (contactForm n) p).wedge (δ p)).domDomCongr
            (finCongr (show 1 + 1 + (n - 1) = n + 1 by omega))) := by
        change ContDiff ℝ ∞ ((domDomCongrCLM (show 1 + 1 + (n - 1) = n + 1 by omega)) ∘
          fun p ↦ (extDeriv (contactForm n) p).wedge (δ p))
        exact (domDomCongrCLM (show 1 + 1 + (n - 1) = n + 1 by omega)).contDiff.comp
          ((TauCeti.contDiff_extDeriv (r := (∞ : WithTop ℕ∞))
            (p := (∞ : WithTop ℕ∞)) (contDiff_contactForm n) (by simp)).wedge hδ_cd)
      rw [formIntegralOn_def, formIntegralOn_def, formIntegralOn_def,
        ← integral_add (hint_pb _ hcd1) (hint_pb _ hcd2)]
      refine setIntegral_congr_fun isOpen_ball.measurableSet fun x _ ↦ ?_
      have hkx := hκ_decomp (f_seq i x)
      simp only [formPullback_apply_vec, hkx, ContinuousAlternatingMap.add_apply]
    have hibp_i := formIntegralOn_ball_extDeriv_contactForm_wedge hn (hf_seq_cd i) hδ_cd hdisj_i
    have hcombine : formIntegralOn (Metric.ball 0 1)
        (formPullback (f_seq i) fun p ↦
          ((contactForm n p).wedge (β p)).domDomCongr (finCongr (by omega))) +
        formIntegralOn (Metric.ball 0 1)
          (formPullback (f_seq i) fun p ↦
            ((contactForm n p).wedge (extDeriv δ p)).domDomCongr (finCongr (by omega))) =
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
          ((formPullback (f_seq i) (contactForm n) x).wedge (formPullback (f_seq i) η x))
            (EuclideanSpace.basisFun (Fin (n + 1)) ℝ ∘ Fin.cast (by omega)) := by
      have hint1 : IntegrableOn (fun x ↦
          formPullback (f_seq i) (fun p ↦ ((contactForm n p).wedge (β p)).domDomCongr
            (finCongr (by omega))) x (EuclideanSpace.basisFun (Fin (n + 1)) ℝ))
          (Metric.ball 0 1) := by
        have hcont : Continuous (fun x ↦
            ((formPullback (f_seq i) (contactForm n) x).wedge
              (formPullback (f_seq i) β x)).domDomCongr (finCongr (show 1 + n = n + 1 by omega))
              (EuclideanSpace.basisFun (Fin (n + 1)) ℝ)) :=
          ((ContinuousAlternatingMap.apply ℝ _ ℝ _).continuous.comp
            ((contDiff_formPullback (r := (⊤ : ℕ∞)) (hf_seq_cd i)
              (contDiff_contactForm n)).wedge
              (contDiff_formPullback (r := (⊤ : ℕ∞)) (hf_seq_cd i) hβ_cd)).continuous)
        refine (hcont.continuousOn.integrableOn_compact
          (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall |>.congr_fun
          (fun x _ ↦ ?_) isOpen_ball.measurableSet
        rw [formPullback_domDomCongr, formPullback_wedge]
      have hint2 : IntegrableOn (fun x ↦
          formPullback (f_seq i) (fun p ↦ ((contactForm n p).wedge (extDeriv δ p)).domDomCongr
            (finCongr (by omega))) x (EuclideanSpace.basisFun (Fin (n + 1)) ℝ))
          (Metric.ball 0 1) := by
        have hcont : Continuous (fun x ↦
            ((formPullback (f_seq i) (contactForm n) x).wedge
              (formPullback (f_seq i) (extDeriv δ) x)).domDomCongr
              (finCongr (show 1 + (n - 1 + 1) = n + 1 by omega))
              (EuclideanSpace.basisFun (Fin (n + 1)) ℝ)) :=
          ((ContinuousAlternatingMap.apply ℝ _ ℝ _).continuous.comp
            ((contDiff_formPullback (r := (⊤ : ℕ∞)) (hf_seq_cd i)
              (contDiff_contactForm n)).wedge
              (contDiff_formPullback (r := (⊤ : ℕ∞)) (hf_seq_cd i)
                (TauCeti.contDiff_extDeriv (r := (∞ : WithTop ℕ∞)) (p := (∞ : WithTop ℕ∞)) hδ_cd
                  (by simp)))).continuous)
        refine (hcont.continuousOn.integrableOn_compact
          (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall |>.congr_fun
          (fun x _ ↦ ?_) isOpen_ball.measurableSet
        rw [formPullback_domDomCongr, formPullback_wedge]
      rw [formIntegralOn_def, formIntegralOn_def, ← integral_add hint1 hint2]
      refine setIntegral_congr_fun isOpen_ball.measurableSet fun x _ ↦ ?_
      rw [formPullback_domDomCongr, formPullback_domDomCongr, formPullback_wedge,
        formPullback_wedge]
      have hη_pb : formPullback (f_seq i) η x =
          formPullback (f_seq i) β x +
            (formPullback (f_seq i) (extDeriv δ) x).domDomCongr (finCongr (by omega)) := by
        ext v; simp [η]; rfl
      rw [hη_pb, ContinuousAlternatingMap.wedge_add_right]
      simp only [ContinuousAlternatingMap.domDomCongr_apply,
        ContinuousAlternatingMap.add_apply]
      congr 1
      have hw := congrArg (fun (ζ : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (1 + n)]→L[ℝ] ℝ) ↦
          ζ (EuclideanSpace.basisFun (Fin (n + 1)) ℝ ∘ Fin.cast (by omega)))
        (wedge_domDomCongr_right (show n - 1 + 1 = n by omega)
          (formPullback (f_seq i) (contactForm n) x)
          (formPullback (f_seq i) (extDeriv δ) x))
      simp only [ContinuousAlternatingMap.domDomCongr_apply] at hw
      convert hw using 2; ext j; rfl
    have heq_one : (1 : ℝ) =
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
          ((formPullback (f_seq i) (contactForm n) x).wedge (formPullback (f_seq i) η x))
            (EuclideanSpace.basisFun (Fin (n + 1)) ℝ ∘ Fin.cast (by omega)) :=
      calc (1 : ℝ)
          = formIntegralOn (Metric.ball 0 1) (formPullback (f_seq i) κ) := h1.symm
        _ = _ := by rw [hsplit, hibp_i, hcombine]
    -- Step 2: Pointwise estimate using Lemmas 2.2 (`T7`) and 2.1 (`T5`).
    have hA : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        ‖formPullback (f_seq i) (contactForm n) x‖ ≤
          (4 : ℝ) ^ (γ : ℝ) * (∫ z, ‖fderiv ℝ φ z‖) *
            localHolderSeminorm (γ : ℝ) (2 * s i) (Metric.ball 0 2) F ^ 2 *
            s i ^ (2 * (γ : ℝ) - 1) := fun x hx ↦ by
      have h := norm_contactForm_pullback_mollify_le hφ hγ_pos (hF_γ.holderOnWith Set.univ)
        (x₀ := 0) (r := 1) (ε := s i) (Set.subset_univ _) (hs_pos i) (hs_lt_one i) hx
      simpa only [mul_one] using h
    have hB : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        ‖formPullback (f_seq i) η x‖ ≤
          Mη * (∫ z, ‖fderiv ℝ φ z‖) ^ n *
            localHolderSeminorm (θ : ℝ) (s i) (Metric.ball 0 2) FE ^ n *
            s i ^ ((n : ℝ) * ((θ : ℝ) - 1)) := fun x hx ↦ by
      have h := norm_formPullback_mollify_le hφ hθ_pos (hFE_θ.holderOnWith Set.univ)
        (x₀ := 0) (r := 1) (ε := s i) (Set.subset_univ _) (hs_pos i) (hs_lt_one i) hMη hx
      simpa only [mul_one] using h
    have hexp_zero : (2 * (γ : ℝ) - 1) + (n : ℝ) * ((θ : ℝ) - 1) = 0 := by
      rw [hθ]; field_simp [hn_pos.ne']; ring
    have hpow_one : s i ^ (2 * (γ : ℝ) - 1) * s i ^ ((n : ℝ) * ((θ : ℝ) - 1)) = 1 := by
      rw [← Real.rpow_add (hs_pos i), hexp_zero, Real.rpow_zero]
    let M_i : ℝ := ((1 + n).choose 1 : ℝ) *
      ((4 : ℝ) ^ (γ : ℝ) * (∫ z, ‖fderiv ℝ φ z‖) *
        localHolderSeminorm (γ : ℝ) (2 * s i) (Metric.ball 0 2) F ^ 2) *
      (Mη * (∫ z, ‖fderiv ℝ φ z‖) ^ n *
        localHolderSeminorm (θ : ℝ) (s i) (Metric.ball 0 2) FE ^ n)
    have hpt : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        ‖((formPullback (f_seq i) (contactForm n) x).wedge (formPullback (f_seq i) η x))
          (EuclideanSpace.basisFun (Fin (n + 1)) ℝ ∘ Fin.cast (by omega))‖ ≤ M_i := by
      intro x hx
      have hbasis : ∏ j : Fin (1 + n),
          ‖(EuclideanSpace.basisFun (Fin (n + 1)) ℝ ∘ Fin.cast (by omega)) j‖ = 1 := by
        refine Finset.prod_eq_one fun j _ ↦ ?_
        exact (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).orthonormal.1 _
      calc ‖((formPullback (f_seq i) (contactForm n) x).wedge (formPullback (f_seq i) η x))
              (EuclideanSpace.basisFun (Fin (n + 1)) ℝ ∘ Fin.cast (by omega))‖
          ≤ ‖(formPullback (f_seq i) (contactForm n) x).wedge (formPullback (f_seq i) η x)‖ *
              ∏ j : Fin (1 + n),
                ‖(EuclideanSpace.basisFun (Fin (n + 1)) ℝ ∘ Fin.cast (by omega)) j‖ :=
            ContinuousAlternatingMap.le_opNorm _ _
        _ = ‖(formPullback (f_seq i) (contactForm n) x).wedge (formPullback (f_seq i) η x)‖ := by
            rw [hbasis, mul_one]
        _ ≤ ((1 + n).choose 1 : ℝ) * ‖formPullback (f_seq i) (contactForm n) x‖ *
              ‖formPullback (f_seq i) η x‖ :=
            ContinuousAlternatingMap.norm_wedge_le _ _
        _ ≤ ((1 + n).choose 1 : ℝ) *
              ((4 : ℝ) ^ (γ : ℝ) * (∫ z, ‖fderiv ℝ φ z‖) *
                localHolderSeminorm (γ : ℝ) (2 * s i) (Metric.ball 0 2) F ^ 2 *
                s i ^ (2 * (γ : ℝ) - 1)) *
              (Mη * (∫ z, ‖fderiv ℝ φ z‖) ^ n *
                localHolderSeminorm (θ : ℝ) (s i) (Metric.ball 0 2) FE ^ n *
                s i ^ ((n : ℝ) * ((θ : ℝ) - 1))) := by
            gcongr
            · exact hA x hx
            · exact hB x hx
        _ = M_i * (s i ^ (2 * (γ : ℝ) - 1) * s i ^ ((n : ℝ) * ((θ : ℝ) - 1))) := by
            dsimp only [M_i]; ring
        _ = M_i := by rw [hpow_one, mul_one]
    have hnorm_le : ‖∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        ((formPullback (f_seq i) (contactForm n) x).wedge (formPullback (f_seq i) η x))
          (EuclideanSpace.basisFun (Fin (n + 1)) ℝ ∘ Fin.cast (by omega))‖ ≤
        M_i * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
      norm_setIntegral_le_of_norm_le_const measure_ball_lt_top hpt
    have h1_le : (1 : ℝ) ≤
        M_i * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
      calc (1 : ℝ) = ‖(1 : ℝ)‖ := by norm_num
        _ = ‖∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
              ((formPullback (f_seq i) (contactForm n) x).wedge (formPullback (f_seq i) η x))
                (EuclideanSpace.basisFun (Fin (n + 1)) ℝ ∘ Fin.cast (by omega))‖ := by
            rw [← heq_one]
        _ ≤ M_i * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := hnorm_le
    calc (1 : ℝ) ≤ M_i * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := h1_le
      _ = K * localHolderSeminorm (γ : ℝ) (2 * s i) (Metric.ball 0 2) F ^ 2 *
            localHolderSeminorm (θ : ℝ) (s i) (Metric.ball 0 2) FE ^ n := by
          dsimp only [K, M_i]; ring
  -- Step 3: Take `i → ∞`; the RHS tends to `0`, contradicting `1 ≤ RHS`.
  have hRHS_lim : Tendsto
      (fun i ↦ K * localHolderSeminorm (γ : ℝ) (2 * s i) (Metric.ball 0 2) F ^ 2 *
        localHolderSeminorm (θ : ℝ) (s i) (Metric.ball 0 2) FE ^ n)
      atTop (𝓝 0) := by
    rcases hml_or with hmlF | hmlFE
    · have h0F : Tendsto
          (fun i ↦ localHolderSeminorm (γ : ℝ) (2 * s i) (Metric.ball 0 2) F) atTop (𝓝 0) :=
        tendsto_localHolderSeminorm_zero_of_memLittleHolder hmlF
          (by simpa using hs_lim.const_mul 2)
      have hdom : Tendsto (fun i ↦
          K * localHolderSeminorm (γ : ℝ) (2 * s i) (Metric.ball 0 2) F ^ 2 *
          (Cθ : ℝ) ^ n) atTop (𝓝 0) := by
        simpa using ((h0F.pow 2).const_mul K).mul_const ((Cθ : ℝ) ^ n)
      refine squeeze_zero (fun i ↦ by
        have := localHolderSeminorm_nonneg (γ : ℝ) (2 * s i) (Metric.ball 0 2) F
        have := localHolderSeminorm_nonneg (θ : ℝ) (s i) (Metric.ball 0 2) FE
        positivity) (fun i ↦ by
        have := localHolderSeminorm_nonneg (γ : ℝ) (2 * s i) (Metric.ball 0 2) F
        have := localHolderSeminorm_nonneg (θ : ℝ) (s i) (Metric.ball 0 2) FE
        gcongr
        exact localHolderSeminorm_le_of_holderOnWith (hFE_θ.holderOnWith (Metric.ball 0 2))) hdom
    · have h0FE : Tendsto
          (fun i ↦ localHolderSeminorm (θ : ℝ) (s i) (Metric.ball 0 2) FE) atTop (𝓝 0) :=
        tendsto_localHolderSeminorm_zero_of_memLittleHolder hmlFE hs_lim
      have h0FE_pow : Tendsto
          (fun i ↦ localHolderSeminorm (θ : ℝ) (s i) (Metric.ball 0 2) FE ^ n) atTop (𝓝 0) := by
        simpa [zero_pow (by omega : n ≠ 0)] using h0FE.pow n
      have hdom : Tendsto (fun i ↦ K * (Cγ : ℝ) ^ 2 *
          localHolderSeminorm (θ : ℝ) (s i) (Metric.ball 0 2) FE ^ n) atTop (𝓝 0) := by
        simpa using h0FE_pow.const_mul (K * (Cγ : ℝ) ^ 2)
      refine squeeze_zero (fun i ↦ by
        have := localHolderSeminorm_nonneg (γ : ℝ) (2 * s i) (Metric.ball 0 2) F
        have := localHolderSeminorm_nonneg (θ : ℝ) (s i) (Metric.ball 0 2) FE
        positivity) (fun i ↦ by
        have := localHolderSeminorm_nonneg (γ : ℝ) (2 * s i) (Metric.ball 0 2) F
        have := localHolderSeminorm_nonneg (θ : ℝ) (s i) (Metric.ball 0 2) FE
        gcongr
        exact localHolderSeminorm_le_of_holderOnWith (hF_γ.holderOnWith (Metric.ball 0 2))) hdom
  have h1_le_0 : (1 : ℝ) ≤ 0 :=
    ge_of_tendsto hRHS_lim (Filter.eventually_atTop.2 ⟨max i₁ i₂, hbound⟩)
  linarith

/-- **Theorem 1.2 (`T2`)**: Suppose `n ≥ 1`, `m ≥ n + 1`, `1/2 ≤ γ ≤ (n + 1)/(n + 2)`, and
`θ = (n + 1)/n - 2γ/n`. Then there does not exist a map
`f ∈ C^{0,γ+}(𝔹^m, ℍ^n) ∩ C^{0,θ}(𝔹^m, ℝ^{2n+1})` or
`f ∈ C^{0,γ}(𝔹^m, ℍ^n) ∩ C^{0,θ+}(𝔹^m, ℝ^{2n+1})` whose restriction to `𝕊^{m-1}` is a
topological embedding. -/
theorem not_exists_holder_sphere_embedding {m n : ℕ} (hn : 1 ≤ n) (hmn : n + 1 ≤ m)
    {γ θ : ℝ≥0}
    (hγ_lo : (1 / 2 : ℝ) ≤ γ)
    (hγ_hi : (γ : ℝ) ≤ (n + 1 : ℝ) / (n + 2 : ℝ))
    (hθ : (θ : ℝ) = (n + 1 : ℝ) / (n : ℝ) - 2 * (γ : ℝ) / (n : ℝ)) :
    ¬ ∃ f : Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 → CRHeisenberg n,
      ((TauCeti.MemLittleHolder γ f ∧
          ∃ Cθ : ℝ≥0, HolderWith Cθ θ (CRHeisenberg.euclidCoords n ∘ f)) ∨
        ((∃ Cγ : ℝ≥0, HolderWith Cγ γ f) ∧
          TauCeti.MemLittleHolder θ (CRHeisenberg.euclidCoords n ∘ f))) ∧
      Topology.IsEmbedding (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 ↦
        f ⟨x.1, Metric.sphere_subset_closedBall x.2⟩) := by
  rintro ⟨f, hreg, hf_emb⟩
  let ι := subspaceIncl hmn
  let ιB : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 :=
    fun x ↦ ⟨ι x.1, by
      rw [mem_closedBall_zero_iff, ι.norm_map, ← mem_closedBall_zero_iff]; exact x.2⟩
  let ιS : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 :=
    fun x ↦ ⟨ι x.1, by
      rw [mem_sphere_zero_iff_norm, ι.norm_map, ← mem_sphere_zero_iff_norm]; exact x.2⟩
  have hιB_iso : Isometry ιB := fun x y ↦ ι.isometry x.1 y.1
  have hιS_iso : Isometry ιS := fun x y ↦ ι.isometry x.1 y.1
  refine not_exists_holder_sphere_embedding_eq hn hγ_lo hγ_hi hθ
    ⟨f ∘ ιB, ?_, hf_emb.comp hιS_iso.isEmbedding⟩
  rcases hreg with ⟨hml, ⟨Cθ, hCθ⟩⟩ | ⟨⟨Cγ, hCγ⟩, hml⟩
  · refine Or.inl ⟨?_, Cθ, fun x y ↦ by simpa [hιB_iso x y] using hCθ (ιB x) (ιB y)⟩
    rw [TauCeti.memLittleHolder_iff] at hml ⊢
    intro ε hε
    obtain ⟨δ, hδ, hδf⟩ := hml ε hε
    exact ⟨δ, hδ, fun x y hxy ↦ by
      simpa [hιB_iso.dist_eq x y] using hδf (ιB x) (ιB y) (by simpa [hιB_iso.dist_eq] using hxy)⟩
  · refine Or.inr ⟨⟨Cγ, fun x y ↦ by simpa [hιB_iso x y] using hCγ (ιB x) (ιB y)⟩, ?_⟩
    rw [TauCeti.memLittleHolder_iff] at hml ⊢
    intro ε hε
    obtain ⟨δ, hδ, hδf⟩ := hml ε hε
    exact ⟨δ, hδ, fun x y hxy ↦ by
      simpa [hιB_iso.dist_eq x y] using hδf (ιB x) (ιB y) (by simpa [hιB_iso.dist_eq] using hxy)⟩

/-- Base case `n = 0`: every little `(1/2)`-Hölder map from `𝔹^m` (`m ≥ 1`) to `ℍ^0` is constant,
hence cannot embed `𝕊^{m-1}`. -/
private theorem not_exists_littleHalf_sphere_embedding_zero {m : ℕ} (hm : 1 ≤ m) :
    ¬ ∃ f : Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 → CRHeisenberg 0,
      TauCeti.MemLittleHolder ⟨1 / 2, by positivity⟩ f ∧
      Topology.IsEmbedding (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 ↦
        f ⟨x.1, Metric.sphere_subset_closedBall x.2⟩) := by
  rintro ⟨f, hml, hf_emb⟩
  let i0 : Fin m := ⟨0, hm⟩
  let x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 :=
    ⟨EuclideanSpace.single i0 1, by simp⟩
  let x₁ : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 :=
    ⟨EuclideanSpace.single i0 (-1), by simp⟩
  have hx_ne : x₀ ≠ x₁ := by
    intro h
    have h0 := congrArg (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 ↦ p.1 i0) h
    simp [x₀, x₁] at h0; norm_num at h0
  let a : Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 :=
    ⟨x₀.1, Metric.sphere_subset_closedBall x₀.2⟩
  let b : Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 :=
    ⟨x₁.1, Metric.sphere_subset_closedBall x₁.2⟩
  -- Show `(euclidCoords 0 (f b)) 0 = (euclidCoords 0 (f a)) 0` by subdividing `[a, b]`.
  have hcoord_eq : CRHeisenberg.euclidCoords 0 (f b) (heisTIdx 0) =
      CRHeisenberg.euclidCoords 0 (f a) (heisTIdx 0) := by
    have habs : ∀ η > 0, |CRHeisenberg.euclidCoords 0 (f b) (heisTIdx 0) -
        CRHeisenberg.euclidCoords 0 (f a) (heisTIdx 0)| ≤ η ^ 2 * ‖b.1 - a.1‖ := by
      intro η hη
      obtain ⟨δ, hδ, hδf⟩ := (TauCeti.memLittleHolder_iff.1 hml) η hη
      obtain ⟨N, hN⟩ := exists_nat_gt (‖b.1 - a.1‖ / δ)
      have hNpos : 0 < N := by
        by_contra h0
        have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
        subst hN0
        have : (0 : ℝ) ≤ ‖b.1 - a.1‖ / δ := div_nonneg (norm_nonneg _) hδ.le
        simp at hN; linarith
      have hNreal : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hNpos
      have hstep_lt : ‖b.1 - a.1‖ / (N : ℝ) < δ := (div_lt_iff₀ hNreal).2
        (by rw [mul_comm]; exact (div_lt_iff₀ hδ).1 hN)
      let p : ℕ → Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 := fun k ↦
        if hk : k ≤ N then
          ⟨(1 - (k : ℝ) / (N : ℝ)) • a.1 + ((k : ℝ) / (N : ℝ)) • b.1, by
            have ht0 : 0 ≤ (k : ℝ) / (N : ℝ) := by positivity
            have ht1 : (k : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hNreal).2 (Nat.cast_le.2 hk)
            exact (convex_closedBall (0 : EuclideanSpace ℝ (Fin m)) 1) a.2 b.2
              (sub_nonneg.2 ht1) ht0 (by ring)⟩
        else b
      have hp0 : p 0 = a := by ext i; simp [p]
      have hpN : p N = b := by
        ext i; simp [p, div_self hNreal.ne']
      let g : ℕ → ℝ := fun k ↦ CRHeisenberg.euclidCoords 0 (f (p k)) (heisTIdx 0)
      have htele : g N - g 0 = ∑ k ∈ Finset.range N, (g (k + 1) - g k) :=
        (Finset.sum_range_sub g N).symm
      have hstep_bound : ∀ k ∈ Finset.range N,
          |g (k + 1) - g k| ≤ η ^ 2 * (‖b.1 - a.1‖ / (N : ℝ)) := by
        intro k hk
        have hkN : k < N := Finset.mem_range.1 hk
        have hdiff : (p (k + 1)).1 - (p k).1 = (1 / (N : ℝ)) • (b.1 - a.1) := by
          simp only [p, hkN.le, Nat.succ_le_of_lt hkN, ↓reduceDIte]
          ext i
          simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Nat.cast_add,
            Nat.cast_one]
          field_simp [hNreal.ne']; ring
        have hdist : dist (p (k + 1)) (p k) = ‖b.1 - a.1‖ / (N : ℝ) := by
          rw [Subtype.dist_eq, dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs,
            abs_of_pos (one_div_pos.2 hNreal), one_div_mul_eq_div]
        have hphase : g (k + 1) - g k = heisPhase (f (p (k + 1))) (f (p k)) := by
          rw [heisPhase_eq_sum]; simp [g]
        calc |g (k + 1) - g k| = |heisPhase (f (p (k + 1))) (f (p k))| := by rw [hphase]
          _ ≤ dist (f (p (k + 1))) (f (p k)) ^ 2 := abs_heisPhase_le_dist_sq _ _
          _ ≤ (η * dist (p (k + 1)) (p k) ^ (1 / 2 : ℝ)) ^ 2 := by
              have hle : dist (f (p (k + 1))) (f (p k)) ≤
                  η * dist (p (k + 1)) (p k) ^ (1 / 2 : ℝ) :=
                hδf (p (k + 1)) (p k) (hdist.symm ▸ hstep_lt)
              exact pow_le_pow_left₀ dist_nonneg hle 2
          _ = η ^ 2 * (dist (p (k + 1)) (p k) ^ (1 / 2 : ℝ)) ^ 2 := by ring
          _ = η ^ 2 * (‖b.1 - a.1‖ / (N : ℝ)) := by
              rw [hdist, ← Real.rpow_natCast ((‖b.1 - a.1‖ / (N : ℝ)) ^ (1 / 2 : ℝ)) 2,
                ← Real.rpow_mul (div_nonneg (norm_nonneg _) hNreal.le)]
              norm_num
      calc |CRHeisenberg.euclidCoords 0 (f b) (heisTIdx 0) -
              CRHeisenberg.euclidCoords 0 (f a) (heisTIdx 0)|
          = |g N - g 0| := by simp [g, hp0, hpN]
        _ = |∑ k ∈ Finset.range N, (g (k + 1) - g k)| := by rw [htele]
        _ ≤ ∑ k ∈ Finset.range N, |g (k + 1) - g k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ Finset.range N, (η ^ 2 * (‖b.1 - a.1‖ / (N : ℝ))) :=
            Finset.sum_le_sum hstep_bound
        _ = η ^ 2 * ‖b.1 - a.1‖ := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            field_simp [hNreal.ne']
    by_contra hne
    have hpos : 0 < |CRHeisenberg.euclidCoords 0 (f b) (heisTIdx 0) -
        CRHeisenberg.euclidCoords 0 (f a) (heisTIdx 0)| := abs_pos.2 (sub_ne_zero.2 hne)
    let D : ℝ := ‖b.1 - a.1‖ + 1
    have hD : 0 < D := by positivity
    let η : ℝ := Real.sqrt (|CRHeisenberg.euclidCoords 0 (f b) (heisTIdx 0) -
        CRHeisenberg.euclidCoords 0 (f a) (heisTIdx 0)| / (2 * D))
    have hη_pos : 0 < η := Real.sqrt_pos.2 (by positivity)
    have h1 := habs η hη_pos
    have hηsq : η ^ 2 = |CRHeisenberg.euclidCoords 0 (f b) (heisTIdx 0) -
        CRHeisenberg.euclidCoords 0 (f a) (heisTIdx 0)| / (2 * D) :=
      Real.sq_sqrt (by positivity)
    rw [hηsq] at h1
    have h2 : |CRHeisenberg.euclidCoords 0 (f b) (heisTIdx 0) -
        CRHeisenberg.euclidCoords 0 (f a) (heisTIdx 0)| / (2 * D) * ‖b.1 - a.1‖ <
        |CRHeisenberg.euclidCoords 0 (f b) (heisTIdx 0) -
        CRHeisenberg.euclidCoords 0 (f a) (heisTIdx 0)| := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      dsimp only [D]; nlinarith
    linarith
  have hfeq : f b = f a := by
    apply (CRHeisenberg.euclidCoords 0).injective
    ext j
    have hj : j = heisTIdx 0 := by rw [heisTIdx_eq_last]; fin_cases j; rfl
    rw [hj, hcoord_eq]
  exact hx_ne (hf_emb.injective hfeq.symm)

/-- **Corollary 1.3 (`T3`)**: If `m ≥ n + 1`, then there is no map
`f ∈ C^{0,(n+1)/(n+2)+}(𝔹^m, ℍ^n)` such that `f|_{𝕊^{m-1}}` is a topological embedding. -/
theorem not_exists_littleHolder_sphere_embedding {m n : ℕ} (hmn : n + 1 ≤ m) :
    ¬ ∃ f : Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 → CRHeisenberg n,
      TauCeti.MemLittleHolder ⟨(n + 1 : ℝ) / (n + 2 : ℝ), by positivity⟩ f ∧
      Topology.IsEmbedding (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 ↦
        f ⟨x.1, Metric.sphere_subset_closedBall x.2⟩) := by
  by_cases hn0 : n = 0
  · subst hn0
    have h12 : (⟨((0 : ℕ) + 1 : ℝ) / ((0 : ℕ) + 2 : ℝ), by positivity⟩ : ℝ≥0) =
        ⟨1 / 2, by positivity⟩ := by ext; norm_num
    rw [h12]
    exact not_exists_littleHalf_sphere_embedding_zero hmn
  · have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
    rintro ⟨f, hml, hf_emb⟩
    let γ : ℝ≥0 := ⟨(n + 1 : ℝ) / (n + 2 : ℝ), by positivity⟩
    have hγ_coe : (γ : ℝ) = (n + 1 : ℝ) / (n + 2 : ℝ) := rfl
    have hγ_pos : 0 < γ := NNReal.coe_pos.1 (by rw [hγ_coe]; positivity)
    have hγ_lo : (1 / 2 : ℝ) ≤ (γ : ℝ) := by
      rw [hγ_coe, div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hθ : (γ : ℝ) = (n + 1 : ℝ) / (n : ℝ) - 2 * (γ : ℝ) / (n : ℝ) := by
      rw [hγ_coe]
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn0
      have hn2_ne : (n : ℝ) + 2 ≠ 0 := by positivity
      field_simp [hn_ne, hn2_ne]; ring
    obtain ⟨Cγ, hCγ⟩ := exists_holderWith_of_memLittleHolder hγ_pos hml
    obtain ⟨Cθ, hCθ⟩ :=
      holderWith_euclidCoords_comp_of_compact (hCγ.continuous hγ_pos) hCγ
    exact not_exists_holder_sphere_embedding hn hmn hγ_lo (by rw [hγ_coe]) hθ
      ⟨f, Or.inl ⟨hml, Cθ, hCθ⟩, hf_emb⟩

/-- **Corollary 1.4 (`T4`)**: If `m ≥ n + 1`, then there is no topological embedding
`f ∈ C^{0,1/2+}(𝔹^m, ℍ^n) ∩ C^{0,1}(𝔹^m, ℝ^{2n+1})`. -/
theorem not_exists_littleHalf_lipschitz_embedding {m n : ℕ} (hmn : n + 1 ≤ m) :
    ¬ ∃ f : Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 → CRHeisenberg n,
      TauCeti.MemLittleHolder ⟨1 / 2, by positivity⟩ f ∧
      (∃ L : ℝ≥0, HolderWith L 1 (CRHeisenberg.euclidCoords n ∘ f)) ∧
      Topology.IsEmbedding f := by
  rintro ⟨f, hml, hLip, hf_emb⟩
  let ιS : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 →
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 :=
    fun x ↦ ⟨x.1, Metric.sphere_subset_closedBall x.2⟩
  have hιS_emb : Topology.IsEmbedding ιS := Isometry.isEmbedding fun _ _ ↦ rfl
  have hfS_emb : Topology.IsEmbedding (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 ↦
      f ⟨x.1, Metric.sphere_subset_closedBall x.2⟩) := hf_emb.comp hιS_emb
  by_cases hn0 : n = 0
  · subst hn0
    exact not_exists_littleHalf_sphere_embedding_zero hmn ⟨f, hml, hfS_emb⟩
  · have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn0
    have hγ_hi : ((⟨1 / 2, by positivity⟩ : ℝ≥0) : ℝ) ≤ (n + 1 : ℝ) / (n + 2 : ℝ) := by
      change (1 / 2 : ℝ) ≤ (n + 1 : ℝ) / (n + 2 : ℝ)
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hθ : ((1 : ℝ≥0) : ℝ) = (n + 1 : ℝ) / (n : ℝ) -
        2 * ((⟨1 / 2, by positivity⟩ : ℝ≥0) : ℝ) / (n : ℝ) := by
      change (1 : ℝ) = (n + 1 : ℝ) / (n : ℝ) - 2 * (1 / 2 : ℝ) / (n : ℝ)
      field_simp [hn_ne]; ring
    exact not_exists_holder_sphere_embedding hn hmn le_rfl hγ_hi hθ
      ⟨f, Or.inl ⟨hml, hLip⟩, hfS_emb⟩

/-- **Theorem 1.1 (`T1`, Gromov's Non-Embedding Theorem)**: Every `γ`-Hölder continuous
topological embedding `f : ℝ^m → ℍ^n` with `m ≥ n + 1` satisfies `γ ≤ (n + 1)/(n + 2)`. -/
theorem gromov_non_embedding {m n : ℕ} (hmn : n + 1 ≤ m) {C γ : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin m) → CRHeisenberg n}
    (hf_holder : HolderWith C γ f) (hf_emb : Topology.IsEmbedding f) :
    (γ : ℝ) ≤ (n + 1 : ℝ) / (n + 2 : ℝ) := by
  by_contra hgt
  push Not at hgt
  let γ₀ : ℝ≥0 := ⟨(n + 1 : ℝ) / (n + 2 : ℝ), by positivity⟩
  have hγ₀_lt : γ₀ < γ := NNReal.coe_lt_coe.1 hgt
  have hml : TauCeti.MemLittleHolder γ₀ f := hf_holder.memLittleHolder hγ₀_lt
  let fB : Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 → CRHeisenberg n :=
    fun x ↦ f x.1
  have hmlB : TauCeti.MemLittleHolder γ₀ fB := by
    rw [TauCeti.memLittleHolder_iff] at hml ⊢
    intro ε hε
    obtain ⟨δ, hδ, hδf⟩ := hml ε hε
    exact ⟨δ, hδ, fun x y hxy ↦ hδf x.1 y.1 hxy⟩
  have hfS_emb : Topology.IsEmbedding (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 ↦
      fB ⟨x.1, Metric.sphere_subset_closedBall x.2⟩) :=
    hf_emb.comp Topology.IsEmbedding.subtypeVal
  exact not_exists_littleHolder_sphere_embedding hmn ⟨fB, hmlB, hfS_emb⟩

/-- **Non-vacuity and sharpness witness**: For every `n ≥ 1`, there exists a topological embedding
`f : 𝔹^{n+1} ↪ ℍ^n` belonging to `C^{0,1/2}(𝔹^{n+1}, ℍ^n) ∩ C^{0,1}(𝔹^{n+1}, ℝ^{2n+1})`. Thus the
little-Hölder requirement in Theorem 1.2 and Corollary 1.4 is sharp and the carrier setup is
non-vacuous. -/
theorem exists_halfHolder_lipschitz_embedding_heisenberg {n : ℕ} (hn : 1 ≤ n) :
    ∃ f : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → CRHeisenberg n,
      (∃ C : ℝ≥0, HolderWith C ⟨1 / 2, by positivity⟩ f) ∧
      (∃ L : ℝ≥0, HolderWith L 1 (CRHeisenberg.euclidCoords n ∘ f)) ∧
      Topology.IsEmbedding f := by
  let ι : EuclideanSpace ℝ (Fin (n + 1)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 * n + 1)) :=
    subspaceIncl (by omega)
  let f : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → CRHeisenberg n :=
    fun x ↦ (CRHeisenberg.euclidCoords n).symm (ι x.1)
  have hcomp : CRHeisenberg.euclidCoords n ∘ f = fun x ↦ ι x.1 := by
    ext x i; simp [f]
  have hf_cont : Continuous f :=
    (CRHeisenberg.euclidCoords n).symm.continuous.comp (ι.continuous.comp continuous_subtype_val)
  have hf_emb : Topology.IsEmbedding f :=
    (CRHeisenberg.euclidCoords n).symm.isEmbedding.comp
      (ι.isometry.isEmbedding.comp Topology.IsEmbedding.subtypeVal)
  have hf_lip : HolderWith 1 1 (CRHeisenberg.euclidCoords n ∘ f) := by
    rw [hcomp]
    intro x y
    simp only [NNReal.coe_one, ENNReal.coe_one, one_mul, ENNReal.rpow_one]
    exact (ι.isometry x.1 y.1).le
  obtain ⟨C, hC1, hC⟩ := exists_koranyi_euclid_comparison (isCompact_range hf_cont)
  let C_nn : ℝ≥0 := ⟨C, by linarith⟩
  have hf_half : HolderWith C_nn ⟨1 / 2, by positivity⟩ f := by
    intro x y
    change edist (f x) (f y) ≤ (C_nn : ENNReal) * edist x y ^ (1 / 2 : ℝ)
    rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by positivity),
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C_nn.coe_nonneg]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 := (hC (f x) (mem_range_self x) (f y) (mem_range_self y)).2
    have hd : dist (CRHeisenberg.euclidCoords n (f x)) (CRHeisenberg.euclidCoords n (f y)) =
        dist x y := by
      change dist ((CRHeisenberg.euclidCoords n ∘ f) x) ((CRHeisenberg.euclidCoords n ∘ f) y) = _
      rw [hcomp]
      exact ι.isometry.dist_eq x.1 y.1
    rw [hd] at h2
    exact h2
  exact ⟨f, ⟨C_nn, hf_half⟩, ⟨1, hf_lip⟩, hf_emb⟩

end MainTheorems

end Papers.arxiv_2303_12960
