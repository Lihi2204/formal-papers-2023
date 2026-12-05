module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Arathoon, Matthew D. Kvalheim,
   "Koopman Embedding and Super-Linearization Counterexamples with Isolated Equilibria",
   arXiv:2306.15126, https://arxiv.org/abs/2306.15126. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Flow.KoopmanLinearization
public import Papers.arxiv_2306_15126.PlanarBridgeEmbedding

import PaperLib.Analysis.Calculus.HyperbolicTransition
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Flow Invariance of Stacked Bridge Surfaces and Smooth Pullbacks

Proves that any `C^∞` embedding `f : ℝ^2 ↪ ℝ^3` whose image is invariant under `linearFlow A`
induces a `C^∞` pullback flow on `ℝ^2` (`isSmoothFlow_pullback_of_embedding`), and proves that
for every `l ≥ 2`, the stacked bridge surface `Σ^l = range (bridgeEmbed l)` is invariant under
`linearFlow saddleCenterGen3` (`range_bridgeEmbed_invariant`).

## Main declarations

- `Papers.«arxiv-2306.15126».pullbackLinearFlow`
- `Papers.«arxiv-2306.15126».pullbackLinearFlow_equivariant`
- `Papers.«arxiv-2306.15126».isSmoothFlow_pullback_of_embedding`
- `Papers.«arxiv-2306.15126».bridgeHeight_eq_top_of_le_neg_one`
- `Papers.«arxiv-2306.15126».bridgeHeight_eq_zero_of_ge_top`
- `Papers.«arxiv-2306.15126».range_bridgeEmbed_invariant`
-/

@[expose] public section

open Filter Set Topology
open scoped Manifold ContDiff BigOperators

namespace Papers.arxiv_2306_15126

open Dynamics.Flow

/-! ### 1. Smooth pullback of an invariant linear flow along a `C^∞` embedding -/

section SmoothFlowPullback

private lemma exists_not_mem_range_fderiv_fin2_fin3 {u : Fin 2 → ℝ}
    {f : (Fin 2 → ℝ) → (Fin 3 → ℝ)} :
    ∃ e : Fin 3 → ℝ,
      e ∉ LinearMap.range (fderiv ℝ f u : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) := by
  by_contra hall
  push Not at hall
  have htop : LinearMap.range (fderiv ℝ f u : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) = ⊤ :=
    Submodule.eq_top_iff'.mpr hall
  have hfin : Module.finrank ℝ
      (LinearMap.range (fderiv ℝ f u : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))) ≤
      Module.finrank ℝ (Fin 2 → ℝ) :=
    LinearMap.finrank_range_le _
  rw [htop, finrank_top, Module.finrank_pi, Module.finrank_pi, Fintype.card_fin,
    Fintype.card_fin] at hfin
  omega

/-- Construct the pulled-back `_root_.Flow ℝ (Fin 2 → ℝ)` along a continuous embedding `f` whose
image is invariant under `linearFlow A`. -/
noncomputable def pullbackLinearFlow {f : (Fin 2 → ℝ) → (Fin 3 → ℝ)}
    (hemb : Topology.IsEmbedding f) (A : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ))
    (hinv : ∀ (t : ℝ) (u : Fin 2 → ℝ), ∃ u' : Fin 2 → ℝ, linearFlow A t (f u) = f u') :
    _root_.Flow ℝ (Fin 2 → ℝ) where
  toFun t u := Classical.choose (hinv t u)
  cont' := by
    rw [hemb.continuous_iff]
    have hfn : (f ∘ Function.uncurry fun t u ↦ Classical.choose (hinv t u)) =
        fun p : ℝ × (Fin 2 → ℝ) ↦ linearFlow A p.1 (f p.2) := by
      funext p
      exact (Classical.choose_spec (hinv p.1 p.2)).symm
    rw [hfn]
    have hA_sm := isSmoothFlow_linearFlow A
    rw [isSmoothFlow_iff] at hA_sm
    exact hA_sm.continuous.comp (continuous_fst.prodMk (hemb.continuous.comp continuous_snd))
  map_zero' u := hemb.injective ((Classical.choose_spec (hinv 0 u)).symm.trans (by simp))
  map_add' t s u := by
    apply hemb.injective
    have h1 : f (Classical.choose (hinv (t + s) u)) = linearFlow A (t + s) (f u) :=
      (Classical.choose_spec (hinv (t + s) u)).symm
    have h2 : f (Classical.choose (hinv s u)) = linearFlow A s (f u) :=
      (Classical.choose_spec (hinv s u)).symm
    have h3 : f (Classical.choose (hinv t (Classical.choose (hinv s u)))) =
        linearFlow A t (f (Classical.choose (hinv s u))) :=
      (Classical.choose_spec (hinv t (Classical.choose (hinv s u)))).symm
    rw [h1, h3, h2]
    exact (linearFlow A).map_add t s (f u)

lemma pullbackLinearFlow_equivariant {f : (Fin 2 → ℝ) → (Fin 3 → ℝ)}
    (hemb : Topology.IsEmbedding f) (A : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ))
    (hinv : ∀ (t : ℝ) (u : Fin 2 → ℝ), ∃ u' : Fin 2 → ℝ, linearFlow A t (f u) = f u')
    (t : ℝ) (u : Fin 2 → ℝ) :
    linearFlow A t (f u) = f (pullbackLinearFlow hemb A hinv t u) :=
  Classical.choose_spec (hinv t u)

/-- If `f : (Fin 2 → ℝ) → (Fin 3 → ℝ)` is a `C^∞` embedding whose image is invariant under
`linearFlow A`, then `pullbackLinearFlow` is a `C^∞` flow on `Fin 2 → ℝ`. -/
theorem isSmoothFlow_pullback_of_embedding {f : (Fin 2 → ℝ) → (Fin 3 → ℝ)}
    (hf : IsSmoothEmbedding 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) f)
    (A : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ))
    (hinv : ∀ (t : ℝ) (u : Fin 2 → ℝ), ∃ u' : Fin 2 → ℝ, linearFlow A t (f u) = f u') :
    IsSmoothFlow 𝓘(ℝ, Fin 2 → ℝ) (pullbackLinearFlow hf.2.2 A hinv) := by
  let Φ := pullbackLinearFlow hf.2.2 A hinv
  have hf_cd : ContDiff ℝ ∞ f := contMDiff_iff_contDiff.mp hf.1
  have hΦ_cont : Continuous (fun p : ℝ × (Fin 2 → ℝ) ↦ Φ p.1 p.2) := Φ.cont'
  refine isSmoothFlow_of_contDiff (contDiff_iff_contDiffAt.mpr fun ⟨t, u⟩ ↦ ?_)
  let u₁ := Φ t u
  have hfinj_u₁ : Function.Injective (fderiv ℝ f u₁) := by
    have hmf := (hf.2.1 u₁).mfderiv_injective
    rw [mfderiv_eq_fderiv] at hmf
    intro w₁ w₂ hw
    have harg : (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f u₁)).symm
        (fderiv ℝ f u₁ (NormedSpace.fromTangentSpace (𝕜 := ℝ) u₁
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) u₁).symm w₁))) =
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f u₁)).symm
        (fderiv ℝ f u₁ (NormedSpace.fromTangentSpace (𝕜 := ℝ) u₁
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) u₁).symm w₂))) := by
      simp only [ContinuousLinearEquiv.apply_symm_apply, hw]
    exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) u₁).symm.injective (hmf harg)
  obtain ⟨e, he_not_mem⟩ := exists_not_mem_range_fderiv_fin2_fin3 (u := u₁) (f := f)
  let p₁ : (Fin 3 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (Fin.castSucc i)
  let p₂ : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 2
  let G : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun z ↦ f (p₁ z) + z 2 • e
  have hG_cd : ContDiff ℝ ∞ G :=
    (hf_cd.comp p₁.contDiff).add (p₂.contDiff.smul contDiff_const)
  let z₁ : Fin 3 → ℝ := ![u₁ 0, u₁ 1, 0]
  have hp₁_z₁ : p₁ z₁ = u₁ := by
    ext i; fin_cases i <;> simp [p₁, z₁]
  have hGz₁ : G z₁ = f u₁ := by
    simp [G, hp₁_z₁, z₁]
  let DG : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
    (fderiv ℝ f u₁).comp p₁ + p₂.smulRight e
  have hG_fderiv : HasFDerivAt G DG z₁ := by
    have hf_at : HasFDerivAt f (fderiv ℝ f (p₁ z₁)) (p₁ z₁) :=
      ((hf_cd.differentiable (by decide) (p₁ z₁))).hasFDerivAt
    have h1 := hf_at.comp z₁ p₁.hasFDerivAt
    rw [hp₁_z₁] at h1
    have h2 : HasFDerivAt (fun z : Fin 3 → ℝ ↦ z 2 • e) (p₂.smulRight e) z₁ :=
      p₂.hasFDerivAt.smul_const e
    exact h1.add h2
  have hDG_inj : Function.Injective (DG : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have hw_eq : fderiv ℝ f u₁ (p₁ w) + w 2 • e = 0 := hw
    have hw2 : w 2 = 0 := by
      by_contra hne
      have he_mem : e ∈ LinearMap.range (fderiv ℝ f u₁ : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) := by
        refine ⟨(-(w 2)⁻¹) • p₁ w, ?_⟩
        change fderiv ℝ f u₁ ((-(w 2)⁻¹) • p₁ w) = e
        rw [map_smul, show fderiv ℝ f u₁ (p₁ w) = -(w 2 • e) from eq_neg_of_add_eq_zero_left hw_eq,
          smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ hne, one_smul]
      exact he_not_mem he_mem
    have hp1_zero : p₁ w = 0 := by
      apply hfinj_u₁
      rw [map_zero]
      simpa [hw2] using hw_eq
    ext i
    fin_cases i
    · exact congr_fun hp1_zero 0
    · exact congr_fun hp1_zero 1
    · exact hw2
  have hDG_bij : Function.Bijective (DG : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) :=
    ⟨hDG_inj, LinearMap.injective_iff_surjective.mp hDG_inj⟩
  let eDG : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) :=
    (LinearEquiv.ofBijective (DG : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))
      hDG_bij).toContinuousLinearEquiv
  have hG_fderiv' : HasFDerivAt G (eDG : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) z₁ := hG_fderiv
  let ψ := (hG_cd.contDiffAt (x := z₁)).toOpenPartialHomeomorph G hG_fderiv' (by decide)
  have hz₁_src : z₁ ∈ ψ.source :=
    (hG_cd.contDiffAt (x := z₁)).mem_toOpenPartialHomeomorph_source hG_fderiv' (by decide)
  let lift : (Fin 2 → ℝ) → (Fin 3 → ℝ) := fun w ↦ ![w 0, w 1, 0]
  have hlift_cont : Continuous lift := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact continuous_apply 0
    · exact continuous_apply 1
    · exact continuous_const
  have hlift_z₁ : lift (Φ t u) = z₁ := rfl
  have hev : (fun p : ℝ × (Fin 2 → ℝ) ↦ Φ p.1 p.2) =ᶠ[𝓝 (t, u)]
      fun p : ℝ × (Fin 2 → ℝ) ↦ p₁ (ψ.symm (linearFlow A p.1 (f p.2))) := by
    have hmem_z : (lift ∘ fun p : ℝ × (Fin 2 → ℝ) ↦ Φ p.1 p.2) (t, u) ∈ ψ.source := by
      change lift (Φ t u) ∈ ψ.source
      rw [hlift_z₁]
      exact hz₁_src
    have hnhds : {p : ℝ × (Fin 2 → ℝ) | lift (Φ p.1 p.2) ∈ ψ.source} ∈ 𝓝 (t, u) :=
      (hlift_cont.comp hΦ_cont).continuousAt.preimage_mem_nhds (ψ.open_source.mem_nhds hmem_z)
    filter_upwards [hnhds] with p hp
    have hGlift : G (lift (Φ p.1 p.2)) = linearFlow A p.1 (f p.2) := by
      have hp1 : p₁ (lift (Φ p.1 p.2)) = Φ p.1 p.2 := by
        ext i; fin_cases i <;> simp [p₁, lift]
      have heqv : linearFlow A p.1 (f p.2) = f (Φ p.1 p.2) :=
        pullbackLinearFlow_equivariant hf.2.2 A hinv p.1 p.2
      change f (p₁ (lift (Φ p.1 p.2))) + lift (Φ p.1 p.2) 2 • e = linearFlow A p.1 (f p.2)
      rw [hp1, heqv]
      simp [lift]
    have hleft : ψ.symm (G (lift (Φ p.1 p.2))) = lift (Φ p.1 p.2) := ψ.left_inv hp
    rw [← hGlift, hleft]
    ext i; fin_cases i <;> simp [p₁, lift]
  have hlin_cd : ContDiff ℝ ∞ (fun p : ℝ × (Fin 2 → ℝ) ↦ linearFlow A p.1 (f p.2)) := by
    have hexp_cd : ContDiff ℝ ∞ (NormedSpace.exp :
        ((Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) → ((Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ))) :=
      contDiff_iff_contDiffAt.mpr fun B ↦ (NormedSpace.exp_analytic B).contDiffAt
    have h1 : ContDiff ℝ ∞ (fun t' : ℝ ↦ NormedSpace.exp (t' • A)) :=
      hexp_cd.comp (contDiff_id.smul contDiff_const)
    have h2 : ContDiff ℝ ∞ (fun p : ℝ × (Fin 2 → ℝ) ↦ NormedSpace.exp (p.1 • A) (f p.2)) :=
      (h1.comp contDiff_fst).clm_apply (hf_cd.comp contDiff_snd)
    have hfn : (fun p : ℝ × (Fin 2 → ℝ) ↦ linearFlow A p.1 (f p.2)) =
        fun p : ℝ × (Fin 2 → ℝ) ↦ NormedSpace.exp (p.1 • A) (f p.2) := by
      funext p
      exact linearFlow_apply A p.1 (f p.2)
    rwa [hfn]
  have hval_eq : linearFlow A t (f u) = G z₁ := by
    rw [hGz₁]
    exact pullbackLinearFlow_equivariant hf.2.2 A hinv t u
  have hinv_cd' : ContDiffAt ℝ ∞ ψ.symm (G z₁) :=
    (hG_cd.contDiffAt (x := z₁)).to_localInverse hG_fderiv' (by decide)
  have hinv_cd : ContDiffAt ℝ ∞ ψ.symm (linearFlow A t (f u)) := by
    rwa [hval_eq]
  have hrhs_cd : ContDiffAt ℝ ∞
      (fun p : ℝ × (Fin 2 → ℝ) ↦ p₁ (ψ.symm (linearFlow A p.1 (f p.2)))) (t, u) :=
    p₁.contDiff.contDiffAt.comp (t, u) (hinv_cd.comp (t, u) hlin_cd.contDiffAt)
  exact hrhs_cd.congr_of_eventuallyEq hev

end SmoothFlowPullback

/-! ### 2. Flow invariance of `Σ^l = range (bridgeEmbed l)` under `linearFlow saddleCenterGen3` -/

section BridgeSurfaceInvariance

private lemma abs_sinh_le_cosh (t : ℝ) : |Real.sinh t| ≤ Real.cosh t := by
  have hsq : Real.sinh t ^ 2 < Real.cosh t ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq t]
  have h1 : |Real.sinh t| < |Real.cosh t| := sq_lt_sq.mp hsq
  rw [abs_of_pos (Real.cosh_pos t)] at h1
  exact h1.le

private lemma cos_nat_mul_pi_add (m : ℕ) (θ : ℝ) :
    Real.cos ((m : ℝ) * Real.pi + θ) = (-1 : ℝ) ^ m * Real.cos θ := by
  rw [Real.cos_add, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi, zero_mul, sub_zero]

private lemma saddleCenter_same_sign_of_hyp_pos {x₀ y₀ x₁ : ℝ}
    (hhyp : 0 < x₀ ^ 2 - y₀ ^ 2) (hx₀ : 0 < x₀) (t : ℝ)
    (hx₁ : x₁ = Real.cosh t * x₀ + Real.sinh t * y₀) :
    0 < x₁ := by
  have hy_lt : |y₀| < x₀ := by
    have hsq : y₀ ^ 2 < x₀ ^ 2 := by linarith
    have habs : |y₀| < |x₀| := sq_lt_sq.mp hsq
    rwa [abs_of_pos hx₀] at habs
  have hsinh_le : |Real.sinh t| ≤ Real.cosh t := abs_sinh_le_cosh t
  have hcosh_pos : 0 < Real.cosh t := Real.cosh_pos t
  have hprod : |Real.sinh t * y₀| < Real.cosh t * x₀ := by
    rw [abs_mul]
    calc |Real.sinh t| * |y₀|
        ≤ Real.cosh t * |y₀| := mul_le_mul_of_nonneg_right hsinh_le (abs_nonneg _)
      _ < Real.cosh t * x₀ := mul_lt_mul_of_pos_left hy_lt hcosh_pos
  have hneg_lt : -(Real.cosh t * x₀) < Real.sinh t * y₀ := (abs_lt.mp hprod).1
  linarith

lemma bridgeHeight_eq_top_of_le_neg_one {l : ℕ} {u v : ℝ} (hu : u ≤ -1) :
    bridgeHeight l u v = (l : ℝ) - 1 := by
  rw [bridgeHeight_def]
  have hzero : ∑ m ∈ Finset.range (l - 1), cellDrop m u v = 0 := by
    refine Finset.sum_eq_zero fun m _ ↦ cellDrop_of_le ?_
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  rw [hzero, sub_zero]

lemma bridgeHeight_eq_zero_of_ge_top {l : ℕ} (hl : 2 ≤ l) {u v : ℝ}
    (hu : 2 * (l : ℝ) - 3 ≤ u) :
    bridgeHeight l u v = 0 := by
  rw [bridgeHeight_def]
  have hone : ∑ m ∈ Finset.range (l - 1), cellDrop m u v = (l : ℝ) - 1 := by
    have hterm : ∀ m ∈ Finset.range (l - 1), cellDrop m u v = 1 := by
      intro m hm
      have hm_lt : m < l - 1 := Finset.mem_range.mp hm
      have hm_le : (m : ℝ) + 2 ≤ (l : ℝ) := by
        have : m + 2 ≤ l := by omega
        exact_mod_cast this
      exact cellDrop_of_ge (by linarith)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      Nat.cast_sub (by omega : 1 ≤ l), Nat.cast_one]
  rw [hone, sub_self]

private lemma bridgeEmbed_pair_eq {l : ℕ} {x₁ v₁ z₁ u₁ : ℝ}
    (hx : x₁ = bridgeWave l u₁ * Real.sqrt (v₁ ^ 2 + 1 / 2))
    (hz : z₁ = bridgeHeight l u₁ v₁) :
    ![x₁, v₁, z₁] = bridgeEmbed l ![u₁, v₁] := by
  have hu1_0 : (![u₁, v₁] : Fin 2 → ℝ) 0 = u₁ := rfl
  have hu1_1 : (![u₁, v₁] : Fin 2 → ℝ) 1 = v₁ := rfl
  ext i
  fin_cases i
  · change x₁ = bridgeEmbed l ![u₁, v₁] 0
    rw [bridgeEmbed_apply_zero, hu1_0, hu1_1]
    exact hx
  · simp [bridgeEmbed_apply_one]
  · change z₁ = bridgeEmbed l ![u₁, v₁] 2
    rw [bridgeEmbed_apply_two, hu1_0, hu1_1]
    exact hz

private lemma bridgeEmbed_in_cell_match {l m : ℕ} (hl : 2 ≤ l) (hm : m < l - 1)
    {x₁ v₁ z₁ : ℝ} (s₀_sign : ℝ)
    (hz₁ : z₁ = (l : ℝ) - 1 - (m : ℝ) -
      Real.smoothTransition (Real.sqrt 2 * ((if 0 ≤ s₀_sign then (1 : ℝ) else -1) *
        Real.sqrt (1 - (x₁ / Real.sqrt (v₁ ^ 2 + 1 / 2)) ^ 2)) *
        Real.sqrt (v₁ ^ 2 + 1 / 2) + 1 / 2))
    (hdiff_nonneg : 0 ≤ (v₁ ^ 2 + 1 / 2) - x₁ ^ 2)
    (hsign_w₁ : 0 ≤ ((-1 : ℝ) ^ m) * (-(x₁ / Real.sqrt (v₁ ^ 2 + 1 / 2)))) :
    ∃ u' : Fin 2 → ℝ, ![x₁, v₁, z₁] = bridgeEmbed l u' := by
  let w₁ : ℝ := x₁ / Real.sqrt (v₁ ^ 2 + 1 / 2)
  have hsqrt_v_pos : 0 < Real.sqrt (v₁ ^ 2 + 1 / 2) := by positivity
  have hw₁_sq_le : w₁ ^ 2 ≤ 1 := by
    dsimp only [w₁]
    rw [div_pow, Real.sq_sqrt (by positivity), div_le_one (by positivity)]
    linarith
  let sg : ℝ := if 0 ≤ s₀_sign then 1 else -1
  have hsg_sq : sg ^ 2 = 1 := by dsimp only [sg]; split_ifs <;> norm_num
  let s₁ : ℝ := sg * Real.sqrt (1 - w₁ ^ 2)
  have hs₁_le1 : |s₁| ≤ 1 := by
    dsimp only [s₁, sg]
    have hsqrt_le : Real.sqrt (1 - w₁ ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (by linarith [sq_nonneg w₁])
    split_ifs <;> simp [abs_of_nonneg (Real.sqrt_nonneg _), hsqrt_le]
  have hs₁_mem : s₁ ∈ Icc (-1 : ℝ) 1 := abs_le.mp hs₁_le1
  let u₁ : ℝ := 2 * (m : ℝ) + (2 / Real.pi) * Real.arcsin s₁
  have harc_bounds : -(Real.pi / 2) ≤ Real.arcsin s₁ ∧ Real.arcsin s₁ ≤ Real.pi / 2 :=
    ⟨Real.neg_pi_div_two_le_arcsin s₁, Real.arcsin_le_pi_div_two s₁⟩
  have hu₁_lo : 2 * (m : ℝ) - 1 ≤ u₁ := by
    dsimp only [u₁]
    have hmul : -1 ≤ (2 / Real.pi) * Real.arcsin s₁ := by
      have h1 : (2 / Real.pi) * (-(Real.pi / 2)) ≤ (2 / Real.pi) * Real.arcsin s₁ :=
        mul_le_mul_of_nonneg_left harc_bounds.1 (by positivity)
      have h2 : (2 / Real.pi) * (-(Real.pi / 2)) = -1 := by field_simp [Real.pi_ne_zero]
      linarith
    linarith
  have hu₁_hi : u₁ ≤ 2 * (m : ℝ) + 1 := by
    dsimp only [u₁]
    have hmul : (2 / Real.pi) * Real.arcsin s₁ ≤ 1 := by
      have h1 : (2 / Real.pi) * Real.arcsin s₁ ≤ (2 / Real.pi) * (Real.pi / 2) :=
        mul_le_mul_of_nonneg_left harc_bounds.2 (by positivity)
      have h2 : (2 / Real.pi) * (Real.pi / 2) = 1 := by field_simp [Real.pi_ne_zero]
      linarith
    linarith
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hm_hi : (m : ℝ) + 2 ≤ (l : ℝ) := by
    have : m + 2 ≤ l := by omega
    exact_mod_cast this
  have harg_eq : (Real.pi / 2) * (u₁ - 2 * (m : ℝ)) = Real.arcsin s₁ := by
    dsimp only [u₁]
    field_simp [Real.pi_ne_zero]
    ring
  have hwave_u₁ : bridgeWave l u₁ = w₁ := by
    rw [bridgeWave_eq_neg_cos hl (by linarith) (by linarith)]
    have hshift : (Real.pi / 2) * u₁ = (m : ℝ) * Real.pi + Real.arcsin s₁ := by
      calc (Real.pi / 2) * u₁
          = (m : ℝ) * Real.pi + (Real.pi / 2) * (u₁ - 2 * (m : ℝ)) := by ring
        _ = (m : ℝ) * Real.pi + Real.arcsin s₁ := by rw [harg_eq]
    rw [hshift, cos_nat_mul_pi_add, Real.cos_arcsin]
    have h1_s₁ : 1 - s₁ ^ 2 = w₁ ^ 2 := by
      dsimp only [s₁]
      rw [mul_pow, hsg_sq, one_mul, Real.sq_sqrt (by linarith)]
      ring
    rw [h1_s₁, Real.sqrt_sq_eq_abs]
    have habs_w₁ : |w₁| = ((-1 : ℝ) ^ m) * (-w₁) := by
      have hsign_w₁' : 0 ≤ ((-1 : ℝ) ^ m) * (-w₁) := hsign_w₁
      calc |w₁| = |-w₁| := (abs_neg w₁).symm
        _ = 1 * |-w₁| := (one_mul _).symm
        _ = |(-1 : ℝ) ^ m| * |-w₁| := by simp
        _ = |((-1 : ℝ) ^ m) * (-w₁)| := (abs_mul _ _).symm
        _ = ((-1 : ℝ) ^ m) * (-w₁) := abs_of_nonneg hsign_w₁'
    rw [habs_w₁, ← mul_assoc]
    have hpow_sq : ((-1 : ℝ) ^ m) * ((-1 : ℝ) ^ m) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    calc -(((-1 : ℝ) ^ m) * ((-1 : ℝ) ^ m) * -w₁) = -(1 * -w₁) := by rw [hpow_sq]
      _ = w₁ := by ring
  have hcell_u₁ : cellDrop m u₁ v₁ =
      Real.smoothTransition (Real.sqrt 2 * s₁ * Real.sqrt (v₁ ^ 2 + 1 / 2) + 1 / 2) := by
    rw [cellDrop_eq_cellDropAux_of_mem_Ioo (by linarith) (by linarith), cellDropAux_def,
      cellBridgeCoord_def, harg_eq, Real.sin_arcsin hs₁_mem.1 hs₁_mem.2]
  refine ⟨![u₁, v₁], bridgeEmbed_pair_eq ?_ ?_⟩
  · rw [hwave_u₁]
    exact (div_mul_cancel₀ x₁ hsqrt_v_pos.ne').symm
  · rw [bridgeHeight_eq_sub_sumCellDrop, sumCellDrop_eq_of_mem_Icc hm hu₁_lo hu₁_hi,
      hcell_u₁, hz₁]
    dsimp only [s₁, sg, w₁]
    ring_nf

private lemma range_bridgeEmbed_invariant_left {l : ℕ} (hl : 2 ≤ l) (t : ℝ) (u : Fin 2 → ℝ)
    (hu0 : u 0 ≤ -1) :
    ∃ u' : Fin 2 → ℝ, linearFlow saddleCenterGen3 t (bridgeEmbed l u) = bridgeEmbed l u' := by
  let x₀ := bridgeEmbed l u 0
  let y₀ := bridgeEmbed l u 1
  let z₀ := bridgeEmbed l u 2
  let x₁ := Real.cosh t * x₀ + Real.sinh t * y₀
  let v₁ := Real.sinh t * x₀ + Real.cosh t * y₀
  have hflow_eq : linearFlow saddleCenterGen3 t (bridgeEmbed l u) = ![x₁, v₁, z₀] :=
    linearFlow_saddleCenterGen3 t (bridgeEmbed l u)
  rw [hflow_eq]
  have hz₀ : z₀ = (l : ℝ) - 1 := bridgeHeight_eq_top_of_le_neg_one hu0
  have hcons : x₁ ^ 2 - v₁ ^ 2 = x₀ ^ 2 - y₀ ^ 2 := by
    have hfi := saddleCenter_firstIntegral t (bridgeEmbed l u)
    rw [hflow_eq] at hfi
    simpa [x₀, y₀, z₀] using hfi
  have hw₀_nonneg : 0 ≤ bridgeWave l (u 0) := by
    rw [← bridgeWave_neg_one hl]
    exact (bridgeWave_strictAnti_on_Iic_zero hl).antitoneOn
      (by rw [mem_Iic]; linarith) (by rw [mem_Iic]; norm_num) hu0
  have hx₀_nonneg : 0 ≤ x₀ := by
    dsimp only [x₀]
    rw [bridgeEmbed_apply_zero]
    exact mul_nonneg hw₀_nonneg (Real.sqrt_nonneg _)
  have hsqrt_v_pos : 0 < Real.sqrt (v₁ ^ 2 + 1 / 2) := by positivity
  let w₁ : ℝ := x₁ / Real.sqrt (v₁ ^ 2 + 1 / 2)
  rcases le_or_gt 0 x₁ with hx₁_nonneg | hx₁_neg
  · have hw₁_nonneg : 0 ≤ w₁ := div_nonneg hx₁_nonneg hsqrt_v_pos.le
    obtain ⟨u₁, _, hwave_u₁, hu₁_le, _⟩ :=
      bridgeWave_exists_of_gt_neg_one hl (by linarith : -1 < w₁)
    refine ⟨![u₁, v₁], bridgeEmbed_pair_eq ?_ ?_⟩
    · rw [hwave_u₁]
      exact (div_mul_cancel₀ x₁ hsqrt_v_pos.ne').symm
    · rw [hz₀, bridgeHeight_eq_top_of_le_neg_one (hu₁_le hw₁_nonneg)]
  · have hhyp_nonpos : x₀ ^ 2 - y₀ ^ 2 ≤ 0 := by
      by_contra hhyp_pos
      push Not at hhyp_pos
      have hx₀_pos : 0 < x₀ := by
        rcases eq_or_lt_of_le hx₀_nonneg with h0 | hpos
        · exfalso; rw [← h0] at hhyp_pos; nlinarith [sq_nonneg y₀]
        · exact hpos
      have hx₁_pos := saddleCenter_same_sign_of_hyp_pos hhyp_pos hx₀_pos t rfl
      linarith
    have hdiff_ge : 1 / 2 ≤ (v₁ ^ 2 + 1 / 2) - x₁ ^ 2 := by linarith
    have hw₁_sq_lt : w₁ ^ 2 < 1 := by
      dsimp only [w₁]
      rw [div_pow, Real.sq_sqrt (by positivity), div_lt_one (by positivity)]
      linarith
    have hw₁_neg : w₁ < 0 := div_neg_of_neg_of_pos hx₁_neg hsqrt_v_pos
    have hneg_w₁_mem : -w₁ ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨by linarith, ?_⟩
      have habs : |-w₁| < 1 := by
        have hsq : (-w₁) ^ 2 < (1 : ℝ) ^ 2 := by rw [neg_sq, one_pow]; exact hw₁_sq_lt
        have := sq_lt_sq.mp hsq
        rwa [abs_one] at this
      exact (abs_lt.mp habs).2
    let u₁ : ℝ := -(2 / Real.pi) * Real.arccos (-w₁)
    have harc_pos : 0 < Real.arccos (-w₁) := Real.arccos_pos.mpr hneg_w₁_mem.2
    have harc_lt : Real.arccos (-w₁) < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr hneg_w₁_mem.1
    have hu₁_gt : -1 < u₁ := by
      dsimp only [u₁]
      have h1 : (2 / Real.pi) * Real.arccos (-w₁) < (2 / Real.pi) * (Real.pi / 2) :=
        mul_lt_mul_of_pos_left harc_lt (by positivity)
      have h2 : (2 / Real.pi) * (Real.pi / 2) = 1 := by field_simp [Real.pi_ne_zero]
      linarith
    have hu₁_lt : u₁ < 0 := by
      dsimp only [u₁]
      have h1 : 0 < (2 / Real.pi) * Real.arccos (-w₁) := mul_pos (by positivity) harc_pos
      linarith
    have hl2 : (2 : ℝ) ≤ (l : ℝ) := Nat.ofNat_le_cast.mpr hl
    have harg_eq : (Real.pi / 2) * u₁ = -Real.arccos (-w₁) := by
      dsimp only [u₁]
      field_simp [Real.pi_ne_zero]
    have hwave_u₁ : bridgeWave l u₁ = w₁ := by
      rw [bridgeWave_eq_neg_cos hl (by linarith) (by linarith), harg_eq, Real.cos_neg,
        Real.cos_arccos (by linarith [hneg_w₁_mem.1]) (by linarith [hneg_w₁_mem.2])]
      ring
    have hcell0 : cellDrop 0 u₁ v₁ = 0 := by
      rw [cellDrop_eq_cellDropAux_of_mem_Ioo (by norm_num; linarith) (by norm_num; linarith),
        cellDropAux_def, cellBridgeCoord_def]
      rw [Nat.cast_zero, mul_zero, sub_zero, harg_eq, Real.sin_neg, Real.sin_arccos]
      have h1_w₁ : 1 - (-w₁) ^ 2 = 1 - w₁ ^ 2 := by ring
      rw [h1_w₁]
      have hprod : Real.sqrt (1 - w₁ ^ 2) * Real.sqrt (v₁ ^ 2 + 1 / 2) =
          Real.sqrt ((v₁ ^ 2 + 1 / 2) - x₁ ^ 2) := by
        rw [← Real.sqrt_mul (by linarith [hw₁_sq_lt])]
        congr 1
        dsimp only [w₁]
        rw [div_pow, Real.sq_sqrt (by positivity)]
        field_simp [show 0 < v₁ ^ 2 + 1 / 2 by positivity]
      have hge1 : 1 ≤ Real.sqrt 2 * Real.sqrt ((v₁ ^ 2 + 1 / 2) - x₁ ^ 2) := by
        calc (1 : ℝ) = Real.sqrt 2 * Real.sqrt (1 / 2) := by
              rw [← Real.sqrt_mul zero_le_two]
              norm_num
          _ ≤ Real.sqrt 2 * Real.sqrt ((v₁ ^ 2 + 1 / 2) - x₁ ^ 2) :=
              mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdiff_ge) (Real.sqrt_nonneg _)
      have hle_neg_half : Real.sqrt 2 * -Real.sqrt (1 - w₁ ^ 2) *
          Real.sqrt (v₁ ^ 2 + 1 / 2) + 1 / 2 ≤ 0 := by
        have heq : Real.sqrt 2 * -Real.sqrt (1 - w₁ ^ 2) * Real.sqrt (v₁ ^ 2 + 1 / 2) =
            -(Real.sqrt 2 * (Real.sqrt (1 - w₁ ^ 2) * Real.sqrt (v₁ ^ 2 + 1 / 2))) := by ring
        rw [heq, hprod]
        linarith
      exact Real.smoothTransition.zero_of_nonpos hle_neg_half
    have hheight_u₁ : bridgeHeight l u₁ v₁ = (l : ℝ) - 1 := by
      rw [bridgeHeight_eq_sub_sumCellDrop, sumCellDrop_eq_of_mem_Icc (by omega : 0 < l - 1)
        (by norm_num; linarith) (by norm_num; linarith), hcell0]
      simp
    refine ⟨![u₁, v₁], bridgeEmbed_pair_eq ?_ ?_⟩
    · rw [hwave_u₁]
      exact (div_mul_cancel₀ x₁ hsqrt_v_pos.ne').symm
    · rw [hz₀, hheight_u₁]

private lemma sqrt_one_sub_div_sq_mul_sqrt {x₁ v₁ : ℝ}
    (hdiff_nonneg : 0 ≤ (v₁ ^ 2 + 1 / 2) - x₁ ^ 2) :
    Real.sqrt (1 - (x₁ / Real.sqrt (v₁ ^ 2 + 1 / 2)) ^ 2) * Real.sqrt (v₁ ^ 2 + 1 / 2) =
      Real.sqrt ((v₁ ^ 2 + 1 / 2) - x₁ ^ 2) := by
  have hsqrt_v_pos : 0 < Real.sqrt (v₁ ^ 2 + 1 / 2) := by positivity
  have h1 : 1 - (x₁ / Real.sqrt (v₁ ^ 2 + 1 / 2)) ^ 2 =
      ((v₁ ^ 2 + 1 / 2) - x₁ ^ 2) / (v₁ ^ 2 + 1 / 2) := by
    rw [div_pow, Real.sq_sqrt (by positivity)]
    field_simp [show 0 < v₁ ^ 2 + 1 / 2 by positivity]
  rw [h1, Real.sqrt_div hdiff_nonneg, div_mul_cancel₀ _ hsqrt_v_pos.ne']

private lemma bridgeEmbed_step_left {l m : ℕ} (hl : 2 ≤ l) (hm_lt : m < l - 1) (hm_pos : m ≠ 0)
    {x₁ v₁ z₀ : ℝ} (hz₀_val : z₀ = (l : ℝ) - 1 - (m : ℝ))
    (hdiff_ge : 1 / 2 ≤ (v₁ ^ 2 + 1 / 2) - x₁ ^ 2)
    (hsign : ¬ 0 ≤ ((-1 : ℝ) ^ m) * (-(x₁ / Real.sqrt (v₁ ^ 2 + 1 / 2)))) :
    ∃ u' : Fin 2 → ℝ, ![x₁, v₁, z₀] = bridgeEmbed l u' := by
  let w₁ : ℝ := x₁ / Real.sqrt (v₁ ^ 2 + 1 / 2)
  have hdiff_nonneg : 0 ≤ (v₁ ^ 2 + 1 / 2) - x₁ ^ 2 := by linarith
  have hsqrt_prod : Real.sqrt (1 - w₁ ^ 2) * Real.sqrt (v₁ ^ 2 + 1 / 2) =
      Real.sqrt ((v₁ ^ 2 + 1 / 2) - x₁ ^ 2) :=
    sqrt_one_sub_div_sq_mul_sqrt hdiff_nonneg
  let m' : ℕ := m - 1
  have hm'_lt : m' < l - 1 := by omega
  have hsign' : 0 ≤ ((-1 : ℝ) ^ m') * (-w₁) := by
    have hm_eq : m = m' + 1 := by omega
    rw [hm_eq, pow_succ] at hsign
    push Not at hsign
    linarith
  have hge1 : 1 ≤ Real.sqrt 2 * Real.sqrt ((v₁ ^ 2 + 1 / 2) - x₁ ^ 2) := by
    calc (1 : ℝ) = Real.sqrt 2 * Real.sqrt (1 / 2) := by
          rw [← Real.sqrt_mul zero_le_two]; norm_num
      _ ≤ Real.sqrt 2 * Real.sqrt ((v₁ ^ 2 + 1 / 2) - x₁ ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdiff_ge) (Real.sqrt_nonneg _)
  have hz₀' : z₀ = (l : ℝ) - 1 - (m' : ℝ) -
      Real.smoothTransition (Real.sqrt 2 * ((if 0 ≤ (1 : ℝ) then (1 : ℝ) else -1) *
        Real.sqrt (1 - w₁ ^ 2)) * Real.sqrt (v₁ ^ 2 + 1 / 2) + 1 / 2) := by
    have hm_cast : (m : ℝ) = (m' : ℝ) + 1 := by
      have : m = m' + 1 := by omega
      exact_mod_cast this
    have hst1 : Real.smoothTransition (Real.sqrt 2 * ((if 0 ≤ (1 : ℝ) then (1 : ℝ) else -1) *
        Real.sqrt (1 - w₁ ^ 2)) * Real.sqrt (v₁ ^ 2 + 1 / 2) + 1 / 2) = 1 := by
      simp only [zero_le_one, ↓reduceIte, one_mul, mul_assoc, hsqrt_prod]
      exact Real.smoothTransition.one_of_one_le (by linarith)
    rw [hz₀_val, hm_cast, hst1]
    ring
  exact bridgeEmbed_in_cell_match hl hm'_lt (1 : ℝ) hz₀' hdiff_nonneg hsign'

private lemma bridgeEmbed_step_right {l m : ℕ} (hl : 2 ≤ l) (hm_lt : m + 1 < l - 1)
    {x₁ v₁ z₀ : ℝ} (hz₀_val : z₀ = (l : ℝ) - 1 - ((m : ℝ) + 1))
    (hdiff_ge : 1 / 2 ≤ (v₁ ^ 2 + 1 / 2) - x₁ ^ 2)
    (hsign : ¬ 0 ≤ ((-1 : ℝ) ^ m) * (-(x₁ / Real.sqrt (v₁ ^ 2 + 1 / 2)))) :
    ∃ u' : Fin 2 → ℝ, ![x₁, v₁, z₀] = bridgeEmbed l u' := by
  let w₁ : ℝ := x₁ / Real.sqrt (v₁ ^ 2 + 1 / 2)
  have hdiff_nonneg : 0 ≤ (v₁ ^ 2 + 1 / 2) - x₁ ^ 2 := by linarith
  have hsqrt_prod : Real.sqrt (1 - w₁ ^ 2) * Real.sqrt (v₁ ^ 2 + 1 / 2) =
      Real.sqrt ((v₁ ^ 2 + 1 / 2) - x₁ ^ 2) :=
    sqrt_one_sub_div_sq_mul_sqrt hdiff_nonneg
  let m' : ℕ := m + 1
  have hsign' : 0 ≤ ((-1 : ℝ) ^ m') * (-w₁) := by
    dsimp only [m']
    rw [pow_succ]
    push Not at hsign
    linarith
  have hge1 : 1 ≤ Real.sqrt 2 * Real.sqrt ((v₁ ^ 2 + 1 / 2) - x₁ ^ 2) := by
    calc (1 : ℝ) = Real.sqrt 2 * Real.sqrt (1 / 2) := by
          rw [← Real.sqrt_mul zero_le_two]; norm_num
      _ ≤ Real.sqrt 2 * Real.sqrt ((v₁ ^ 2 + 1 / 2) - x₁ ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdiff_ge) (Real.sqrt_nonneg _)
  have hz₀' : z₀ = (l : ℝ) - 1 - (m' : ℝ) -
      Real.smoothTransition (Real.sqrt 2 * ((if 0 ≤ (-1 : ℝ) then (1 : ℝ) else -1) *
        Real.sqrt (1 - w₁ ^ 2)) * Real.sqrt (v₁ ^ 2 + 1 / 2) + 1 / 2) := by
    have hm_cast : (m' : ℝ) = (m : ℝ) + 1 := by
      dsimp only [m']; exact_mod_cast rfl
    have hst0 : Real.smoothTransition (Real.sqrt 2 * ((if 0 ≤ (-1 : ℝ) then (1 : ℝ) else -1) *
        Real.sqrt (1 - w₁ ^ 2)) * Real.sqrt (v₁ ^ 2 + 1 / 2) + 1 / 2) = 0 := by
      have hnot : ¬ (0 : ℝ) ≤ (-1 : ℝ) := by norm_num
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]
      have heq1 : Real.sqrt 2 * (-1 * Real.sqrt (1 - w₁ ^ 2)) *
          Real.sqrt (v₁ ^ 2 + 1 / 2) =
          -(Real.sqrt 2 * (Real.sqrt (1 - w₁ ^ 2) * Real.sqrt (v₁ ^ 2 + 1 / 2))) := by ring
      rw [heq1, hsqrt_prod]
      exact Real.smoothTransition.zero_of_nonpos (by linarith)
    rw [hz₀_val, hm_cast, hst0]
    ring
  exact bridgeEmbed_in_cell_match hl hm_lt (-1 : ℝ) hz₀' hdiff_nonneg hsign'

private lemma range_bridgeEmbed_invariant_middle {l : ℕ} (hl : 2 ≤ l) (t : ℝ) (u : Fin 2 → ℝ)
    (hu_lo : -1 < u 0) (hu_hi : u 0 < 2 * (l : ℝ) - 3) :
    ∃ u' : Fin 2 → ℝ, linearFlow saddleCenterGen3 t (bridgeEmbed l u) = bridgeEmbed l u' := by
  have hl2 : (2 : ℝ) ≤ (l : ℝ) := Nat.ofNat_le_cast.mpr hl
  let x₀ := bridgeEmbed l u 0
  let y₀ := bridgeEmbed l u 1
  let z₀ := bridgeEmbed l u 2
  let x₁ := Real.cosh t * x₀ + Real.sinh t * y₀
  let v₁ := Real.sinh t * x₀ + Real.cosh t * y₀
  have hflow_eq : linearFlow saddleCenterGen3 t (bridgeEmbed l u) = ![x₁, v₁, z₀] :=
    linearFlow_saddleCenterGen3 t (bridgeEmbed l u)
  rw [hflow_eq]
  have hcons : x₁ ^ 2 - v₁ ^ 2 = x₀ ^ 2 - y₀ ^ 2 := by
    have hfi := saddleCenter_firstIntegral t (bridgeEmbed l u)
    rw [hflow_eq] at hfi
    simpa [x₀, y₀, z₀] using hfi
  let w₀ : ℝ := bridgeWave l (u 0)
  have hw₀_eq : w₀ = -Real.cos ((Real.pi / 2) * (u 0)) :=
    bridgeWave_eq_neg_cos hl hu_lo.le hu_hi.le
  have hw₀_sq_le : w₀ ^ 2 ≤ 1 := by
    rw [hw₀_eq, neg_sq]
    exact Real.cos_sq_le_one _
  have hx₀_eq : x₀ = w₀ * Real.sqrt (y₀ ^ 2 + 1 / 2) := rfl
  have hdiff_id : (v₁ ^ 2 + 1 / 2) - x₁ ^ 2 = (1 - w₀ ^ 2) * (y₀ ^ 2 + 1 / 2) := by
    have hx₀_sq : x₀ ^ 2 = w₀ ^ 2 * (y₀ ^ 2 + 1 / 2) := by
      rw [hx₀_eq, mul_pow, Real.sq_sqrt (by positivity)]
    linarith
  have hdiff_nonneg : 0 ≤ (v₁ ^ 2 + 1 / 2) - x₁ ^ 2 := by
    rw [hdiff_id]
    exact mul_nonneg (by linarith) (by positivity)
  let w₁ : ℝ := x₁ / Real.sqrt (v₁ ^ 2 + 1 / 2)
  have hsqrt_v_pos : 0 < Real.sqrt (v₁ ^ 2 + 1 / 2) := by positivity
  let m : ℕ := Nat.floor ((u 0 + 1) / 2)
  have hm_nonneg_arg : 0 ≤ (u 0 + 1) / 2 := by linarith
  have hm_le : 2 * (m : ℝ) - 1 ≤ u 0 := by
    have h1 : (m : ℝ) ≤ (u 0 + 1) / 2 := Nat.floor_le hm_nonneg_arg
    linarith
  have hm_gt : u 0 < 2 * (m : ℝ) + 1 := by
    have h1 : (u 0 + 1) / 2 < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have hm_lt : m < l - 1 := by
    have h1 : (m : ℝ) ≤ (u 0 + 1) / 2 := Nat.floor_le hm_nonneg_arg
    have h2 : (m : ℝ) < (l : ℝ) - 1 := by linarith
    rw [← Nat.cast_one, ← Nat.cast_sub (by omega : 1 ≤ l)] at h2
    exact Nat.cast_lt.mp h2
  let s₀ : ℝ := Real.sin ((Real.pi / 2) * (u 0 - 2 * (m : ℝ)))
  let c₀ : ℝ := Real.cos ((Real.pi / 2) * (u 0 - 2 * (m : ℝ)))
  have hc₀_nonneg : 0 ≤ c₀ := by
    apply Real.cos_nonneg_of_mem_Icc
    refine ⟨?_, ?_⟩
    · nlinarith [Real.pi_pos]
    · nlinarith [Real.pi_pos]
  have hw₀_cell : w₀ = -((-1 : ℝ) ^ m * c₀) := by
    rw [hw₀_eq]
    have harg : (Real.pi / 2) * (u 0) =
        (m : ℝ) * Real.pi + (Real.pi / 2) * (u 0 - 2 * (m : ℝ)) := by ring
    rw [harg, cos_nat_mul_pi_add]
  have hsqrt_prod : Real.sqrt (1 - w₁ ^ 2) * Real.sqrt (v₁ ^ 2 + 1 / 2) =
      Real.sqrt ((v₁ ^ 2 + 1 / 2) - x₁ ^ 2) :=
    sqrt_one_sub_div_sq_mul_sqrt hdiff_nonneg
  have hs₀_prod : ((if 0 ≤ s₀ then (1 : ℝ) else -1) * Real.sqrt (1 - w₁ ^ 2)) *
      Real.sqrt (v₁ ^ 2 + 1 / 2) = s₀ * Real.sqrt (y₀ ^ 2 + 1 / 2) := by
    have hs₀_sq : 1 - w₀ ^ 2 = s₀ ^ 2 := by
      have hpow_sq : ((-1 : ℝ) ^ m) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm m 2, pow_mul]; norm_num
      rw [hw₀_cell, neg_sq, mul_pow, hpow_sq, one_mul]
      have hsc := Real.sin_sq_add_cos_sq ((Real.pi / 2) * (u 0 - 2 * (m : ℝ)))
      dsimp only [s₀, c₀] at *
      linarith
    have hsqrt_rhs : Real.sqrt ((v₁ ^ 2 + 1 / 2) - x₁ ^ 2) = |s₀| * Real.sqrt (y₀ ^ 2 + 1 / 2) := by
      rw [hdiff_id, hs₀_sq, Real.sqrt_mul (sq_nonneg s₀), Real.sqrt_sq_eq_abs]
    rw [mul_assoc, hsqrt_prod, hsqrt_rhs, ← mul_assoc]
    congr 1
    split_ifs with hs
    · rw [abs_of_nonneg hs, one_mul]
    · push Not at hs
      rw [abs_of_neg hs]
      ring
  have hz₀_cell : z₀ = (l : ℝ) - 1 - (m : ℝ) -
      Real.smoothTransition (Real.sqrt 2 * ((if 0 ≤ s₀ then (1 : ℝ) else -1) *
        Real.sqrt (1 - w₁ ^ 2)) * Real.sqrt (v₁ ^ 2 + 1 / 2) + 1 / 2) := by
    dsimp only [z₀]
    rw [bridgeEmbed_apply_two, bridgeHeight_eq_sub_sumCellDrop,
      sumCellDrop_eq_of_mem_Icc hm_lt hm_le hm_gt.le,
      cellDrop_eq_cellDropAux_of_mem_Ioo (by linarith) (by linarith),
      cellDropAux_def, cellBridgeCoord_def]
    have hy₀_eq : y₀ = u 1 := rfl
    have hs₀_eq : s₀ = Real.sin ((Real.pi / 2) * (u 0 - 2 * (m : ℝ))) := rfl
    have harg : Real.sqrt 2 * Real.sin ((Real.pi / 2) * (u 0 - 2 * (m : ℝ))) *
        Real.sqrt (u 1 ^ 2 + 1 / 2) =
        Real.sqrt 2 * ((if 0 ≤ s₀ then (1 : ℝ) else -1) * Real.sqrt (1 - w₁ ^ 2)) *
          Real.sqrt (v₁ ^ 2 + 1 / 2) := by
      rw [← hs₀_eq, ← hy₀_eq, mul_assoc (Real.sqrt 2), ← hs₀_prod, ← mul_assoc]
    rw [harg]
    ring
  by_cases hsign : 0 ≤ ((-1 : ℝ) ^ m) * (-w₁)
  · exact bridgeEmbed_in_cell_match hl hm_lt s₀ hz₀_cell hdiff_nonneg hsign
  · have hsign_not : ¬ 0 ≤ ((-1 : ℝ) ^ m) * (-w₁) := hsign
    push Not at hsign
    have hhyp_nonpos : x₀ ^ 2 - y₀ ^ 2 ≤ 0 := by
      by_contra hhyp_pos
      push Not at hhyp_pos
      have hx₀_ne : x₀ ≠ 0 := by
        intro h0; rw [h0] at hhyp_pos; nlinarith [sq_nonneg y₀]
      have hw₀_ne : w₀ ≠ 0 := by
        intro h0; apply hx₀_ne; rw [hx₀_eq, h0, zero_mul]
      have hc₀_pos : 0 < c₀ := by
        rcases eq_or_lt_of_le hc₀_nonneg with h0 | hpos
        · exfalso; apply hw₀_ne; rw [hw₀_cell, ← h0]; simp
        · exact hpos
      have hprod_pos : 0 < ((-1 : ℝ) ^ m) * (-w₁) := by
        rcases lt_or_gt_of_ne hx₀_ne with hx₀_neg | hx₀_pos
        · have hx₁_neg : x₁ < 0 := by
            have hneg_pos : 0 < (-x₀) ^ 2 - (-y₀) ^ 2 := by
              have hsq : (-x₀) ^ 2 - (-y₀) ^ 2 = x₀ ^ 2 - y₀ ^ 2 := by ring
              linarith
            have hneg_x₁_eq : -x₁ = Real.cosh t * (-x₀) + Real.sinh t * (-y₀) := by
              dsimp only [x₁]; ring
            have hneg_pos' := saddleCenter_same_sign_of_hyp_pos hneg_pos
              (by linarith : 0 < -x₀) t hneg_x₁_eq
            linarith
          have hw₁_neg : w₁ < 0 := div_neg_of_neg_of_pos hx₁_neg hsqrt_v_pos
          have hw₀_neg : w₀ < 0 := by
            by_contra hge
            push Not at hge
            have : 0 ≤ x₀ := by rw [hx₀_eq]; exact mul_nonneg hge (Real.sqrt_nonneg _)
            linarith
          have hpow_pos : 0 < (-1 : ℝ) ^ m := by
            have : 0 < ((-1 : ℝ) ^ m) * c₀ := by rw [hw₀_cell] at hw₀_neg; linarith
            exact pos_of_mul_pos_left this hc₀_nonneg
          exact mul_pos hpow_pos (by linarith)
        · have hx₁_pos : 0 < x₁ := saddleCenter_same_sign_of_hyp_pos hhyp_pos hx₀_pos t rfl
          have hw₁_pos : 0 < w₁ := div_pos hx₁_pos hsqrt_v_pos
          have hw₀_pos : 0 < w₀ := by
            by_contra hle
            push Not at hle
            have : x₀ ≤ 0 := by
              rw [hx₀_eq]
              exact mul_nonpos_of_nonpos_of_nonneg hle (Real.sqrt_nonneg _)
            linarith
          have hpow_neg : (-1 : ℝ) ^ m < 0 := by
            have : ((-1 : ℝ) ^ m) * c₀ < 0 := by rw [hw₀_cell] at hw₀_pos; linarith
            exact neg_of_mul_neg_left this hc₀_nonneg
          exact mul_pos_of_neg_of_neg hpow_neg (by linarith)
      linarith
    have hdiff_ge : 1 / 2 ≤ (v₁ ^ 2 + 1 / 2) - x₁ ^ 2 := by linarith
    have hs₀_ne : s₀ ≠ 0 := by
      intro hs0
      have hc₀_sq : c₀ ^ 2 = 1 := by
        have hsc := Real.sin_sq_add_cos_sq ((Real.pi / 2) * (u 0 - 2 * (m : ℝ)))
        dsimp only [s₀, c₀] at *
        rw [hs0] at hsc
        linarith
      have hw₀_sq : w₀ ^ 2 = 1 := by
        have h1 : ((-1 : ℝ) ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm m 2, pow_mul]; norm_num
        rw [hw₀_cell, neg_sq, mul_pow, h1, one_mul, hc₀_sq]
      have hx₀_sq : x₀ ^ 2 = y₀ ^ 2 + 1 / 2 := by
        rw [hx₀_eq, mul_pow, Real.sq_sqrt (by positivity), hw₀_sq, one_mul]
      linarith
    have harg_mem : (Real.pi / 2) * (u 0 - 2 * (m : ℝ)) ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      have h1 : -(1 : ℝ) ≤ u 0 - 2 * (m : ℝ) := by linarith
      have h2 : u 0 - 2 * (m : ℝ) ≤ 1 := by linarith
      exact ⟨by calc -(Real.pi / 2) = (Real.pi / 2) * (-1) := by ring
          _ ≤ (Real.pi / 2) * (u 0 - 2 * (m : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity),
        by calc (Real.pi / 2) * (u 0 - 2 * (m : ℝ)) ≤ (Real.pi / 2) * 1 :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = Real.pi / 2 := mul_one _⟩
    have hcos_sq_hyp : Real.cos ((Real.pi / 2) * u 0) ^ 2 * (y₀ ^ 2 + 1 / 2) - y₀ ^ 2 ≤ 0 := by
      have hw₀_sq_eq : Real.cos ((Real.pi / 2) * u 0) ^ 2 * (y₀ ^ 2 + 1 / 2) - y₀ ^ 2 =
          x₀ ^ 2 - y₀ ^ 2 := by
        rw [hx₀_eq, hw₀_eq]
        have hsq_cos : (-Real.cos ((Real.pi / 2) * u 0) * Real.sqrt (y₀ ^ 2 + 1 / 2)) ^ 2 =
            Real.cos ((Real.pi / 2) * u 0) ^ 2 * (y₀ ^ 2 + 1 / 2) := by
          rw [mul_pow, neg_sq, Real.sq_sqrt (by positivity)]
        rw [hsq_cos]
      rw [hw₀_sq_eq]
      exact hhyp_nonpos
    rcases lt_or_gt_of_ne hs₀_ne with hs₀_neg | hs₀_pos
    · have hu_lt_2m : u 0 < 2 * (m : ℝ) := by
        by_contra hge
        push Not at hge
        have h1 : 0 ≤ (Real.pi / 2) * (u 0 - 2 * (m : ℝ)) :=
          mul_nonneg (by positivity) (sub_nonneg.mpr hge)
        have h2 : (Real.pi / 2) * (u 0 - 2 * (m : ℝ)) ≤ Real.pi := by
          linarith [harg_mem.2, Real.pi_pos]
        have hsin_nonneg : 0 ≤ s₀ := Real.sin_nonneg_of_mem_Icc ⟨h1, h2⟩
        linarith
      have hy₀_eq : y₀ = u 1 := rfl
      have hcell_m : cellDrop m (u 0) (u 1) = 0 := by
        rw [← hy₀_eq]
        exact cellDrop_of_c_nonpos_left hu_lt_2m hcos_sq_hyp
      have hz₀_val : z₀ = (l : ℝ) - 1 - (m : ℝ) := by
        dsimp only [z₀]
        rw [bridgeEmbed_apply_two, bridgeHeight_eq_sub_sumCellDrop,
          sumCellDrop_eq_of_mem_Icc hm_lt hm_le hm_gt.le, hcell_m]
        ring
      by_cases hm0 : m = 0
      · have hsign0 : 0 < w₁ := by
          rw [hm0] at hsign
          simp only [pow_zero, one_mul, mul_neg, neg_lt_zero] at hsign
          exact hsign
        obtain ⟨u₁, _, hwave_u₁, hu₁_le, _⟩ :=
          bridgeWave_exists_of_gt_neg_one hl (by linarith : -1 < w₁)
        refine ⟨![u₁, v₁], bridgeEmbed_pair_eq ?_ ?_⟩
        · rw [hwave_u₁]
          exact (div_mul_cancel₀ x₁ hsqrt_v_pos.ne').symm
        · rw [hz₀_val, hm0, Nat.cast_zero, sub_zero,
            bridgeHeight_eq_top_of_le_neg_one (hu₁_le hsign0.le)]
      · exact bridgeEmbed_step_left hl hm_lt hm0 hz₀_val hdiff_ge hsign_not
    · have hu_gt_2m : 2 * (m : ℝ) < u 0 := by
        by_contra hle
        push Not at hle
        have hsin_nonpos : s₀ ≤ 0 := by
          rw [← neg_nonneg, ← Real.sin_neg]
          have h1 : 0 ≤ -((Real.pi / 2) * (u 0 - 2 * (m : ℝ))) := by
            rw [← mul_neg]
            exact mul_nonneg (by positivity) (by linarith)
          have h2 : -((Real.pi / 2) * (u 0 - 2 * (m : ℝ))) ≤ Real.pi := by
            have hle1 : -(u 0 - 2 * (m : ℝ)) ≤ 1 := by linarith
            calc -((Real.pi / 2) * (u 0 - 2 * (m : ℝ)))
                = (Real.pi / 2) * (-(u 0 - 2 * (m : ℝ))) := by ring
              _ ≤ (Real.pi / 2) * 1 := mul_le_mul_of_nonneg_left hle1 (by positivity)
              _ ≤ Real.pi := by linarith [Real.pi_pos]
          exact Real.sin_nonneg_of_mem_Icc ⟨h1, h2⟩
        linarith
      have hy₀_eq : y₀ = u 1 := rfl
      have hcell_m : cellDrop m (u 0) (u 1) = 1 := by
        rw [← hy₀_eq]
        exact cellDrop_of_c_nonpos_right hu_gt_2m hcos_sq_hyp
      have hz₀_val : z₀ = (l : ℝ) - 1 - ((m : ℝ) + 1) := by
        dsimp only [z₀]
        rw [bridgeEmbed_apply_two, bridgeHeight_eq_sub_sumCellDrop,
          sumCellDrop_eq_of_mem_Icc hm_lt hm_le hm_gt.le, hcell_m]
      by_cases hm_last : m + 1 = l - 1
      · let sg : ℝ := (-1 : ℝ) ^ l
        have hsg_sq : sg * sg = 1 := by
          dsimp only [sg]; rw [← pow_add, ← two_mul, pow_mul]; norm_num
        have hsign_sg : 0 < sg * w₁ := by
          have hl_eq : l = (m + 1) + 1 := by omega
          have hpow : (-1 : ℝ) ^ l = (-1 : ℝ) ^ m := by
            rw [hl_eq, pow_add, pow_add]
            norm_num
          have hsg_eq : sg = (-1 : ℝ) ^ m := hpow
          rw [hsg_eq]
          linarith
        obtain ⟨u₁_pre, _, hwave_u₁_pre, hu₁_pre_le, _⟩ :=
          bridgeWave_exists_of_gt_neg_one hl (by linarith : -1 < sg * w₁)
        have hu₁_pre_le' : u₁_pre ≤ -1 := hu₁_pre_le hsign_sg.le
        let u₁ : ℝ := 2 * (l : ℝ) - 4 - u₁_pre
        have hu₁_ge : 2 * (l : ℝ) - 3 ≤ u₁ := by dsimp [u₁]; linarith
        refine ⟨![u₁, v₁], bridgeEmbed_pair_eq ?_ ?_⟩
        · simp only [u₁, bridgeWave_reflect hl u₁_pre, hwave_u₁_pre]
          change x₁ = (sg * (sg * w₁)) * Real.sqrt (v₁ ^ 2 + 1 / 2)
          rw [← mul_assoc, hsg_sq, one_mul]
          exact (div_mul_cancel₀ x₁ hsqrt_v_pos.ne').symm
        · have hm_cast : (m : ℝ) + 1 = (l : ℝ) - 1 := by
            have h1 : ((m + 1 : ℕ) : ℝ) = ((l - 1 : ℕ) : ℝ) := by exact_mod_cast hm_last
            rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : 1 ≤ l), Nat.cast_one] at h1
            exact h1
          have hz₀_zero : z₀ = 0 := by rw [hz₀_val, hm_cast, sub_self]
          rw [hz₀_zero, bridgeHeight_eq_zero_of_ge_top hl hu₁_ge]
      · exact bridgeEmbed_step_right hl (by omega : m + 1 < l - 1) hz₀_val hdiff_ge hsign_not

private lemma cellDrop_reflect_eq {l m : ℕ} (hm : m < l - 1) (u v : ℝ) :
    cellDrop (l - 2 - m) (2 * (l : ℝ) - 4 - u) v = 1 - cellDrop m u v := by
  have hm_cast : ((l - 2 - m : ℕ) : ℝ) = (l : ℝ) - 2 - (m : ℝ) := by
    rw [Nat.cast_sub (by omega : m ≤ l - 2), Nat.cast_sub (by omega : 2 ≤ l)]
    norm_num
  have h2_cast : 2 * ((l - 2 - m : ℕ) : ℝ) = 2 * (l : ℝ) - 4 - 2 * (m : ℝ) := by
    rw [hm_cast]; ring
  rcases le_or_gt (2 * (m : ℝ) + 1) u with hhi | hlt_hi
  · have hle : 2 * (l : ℝ) - 4 - u ≤ 2 * ((l - 2 - m : ℕ) : ℝ) - 1 := by
      rw [h2_cast]; linarith
    rw [cellDrop_of_ge hhi, cellDrop_of_le hle, sub_self]
  · rcases le_or_gt u (2 * (m : ℝ) - 1) with hlo | hgt_lo
    · have hge : 2 * ((l - 2 - m : ℕ) : ℝ) + 1 ≤ 2 * (l : ℝ) - 4 - u := by
        rw [h2_cast]; linarith
      rw [cellDrop_of_le hlo, cellDrop_of_ge hge, sub_zero]
    · have hu1 : 2 * (m : ℝ) - 3 / 2 < u := by linarith
      have hu2 : u < 2 * (m : ℝ) + 3 / 2 := by linarith
      have hu1' : 2 * ((l - 2 - m : ℕ) : ℝ) - 3 / 2 < 2 * (l : ℝ) - 4 - u := by
        rw [h2_cast]; linarith
      have hu2' : 2 * (l : ℝ) - 4 - u < 2 * ((l - 2 - m : ℕ) : ℝ) + 3 / 2 := by
        rw [h2_cast]; linarith
      rw [cellDrop_eq_cellDropAux_of_mem_Ioo hu1 hu2,
        cellDrop_eq_cellDropAux_of_mem_Ioo hu1' hu2', cellDropAux_def, cellDropAux_def,
        cellBridgeCoord_def, cellBridgeCoord_def]
      have harg : (Real.pi / 2) * (2 * (l : ℝ) - 4 - u - 2 * ((l - 2 - m : ℕ) : ℝ)) =
          -((Real.pi / 2) * (u - 2 * (m : ℝ))) := by
        rw [h2_cast]; ring
      have hsub1 : (Real.sqrt 2 * Real.sin (-((Real.pi / 2) * (u - 2 * (m : ℝ)))) *
          Real.sqrt (v ^ 2 + 1 / 2) + 1 / 2) =
          1 - (Real.sqrt 2 * Real.sin ((Real.pi / 2) * (u - 2 * (m : ℝ))) *
            Real.sqrt (v ^ 2 + 1 / 2) + 1 / 2) := by
        rw [Real.sin_neg]
        ring
      rw [harg, hsub1, Real.smoothTransition_symm]

private lemma bridgeHeight_reflect_eq {l : ℕ} (hl : 2 ≤ l) (u v : ℝ) :
    bridgeHeight l (2 * (l : ℝ) - 4 - u) v = ((l : ℝ) - 1) - bridgeHeight l u v := by
  rw [bridgeHeight_def, bridgeHeight_def]
  have hsum : ∑ m ∈ Finset.range (l - 1), cellDrop m (2 * (l : ℝ) - 4 - u) v =
      ((l : ℝ) - 1) - ∑ m ∈ Finset.range (l - 1), cellDrop m u v := by
    let e : Fin (l - 1) ≃ Fin (l - 1) :=
      { toFun := fun i ↦ ⟨l - 2 - i.1, by omega⟩
        invFun := fun i ↦ ⟨l - 2 - i.1, by omega⟩
        left_inv := fun i ↦ Fin.ext (by
          have hi := i.2
          dsimp only
          omega)
        right_inv := fun i ↦ Fin.ext (by
          have hi := i.2
          dsimp only
          omega) }
    rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
    calc ∑ i : Fin (l - 1), cellDrop i.1 (2 * (l : ℝ) - 4 - u) v
        = ∑ i : Fin (l - 1), cellDrop (e i).1 (2 * (l : ℝ) - 4 - u) v :=
            (Equiv.sum_comp e _).symm
      _ = ∑ i : Fin (l - 1), (1 - cellDrop i.1 u v) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            exact cellDrop_reflect_eq i.2 u v
      _ = (∑ _i : Fin (l - 1), (1 : ℝ)) - ∑ i : Fin (l - 1), cellDrop i.1 u v :=
            Finset.sum_sub_distrib (f := fun _ : Fin (l - 1) ↦ (1 : ℝ))
              (g := fun i : Fin (l - 1) ↦ cellDrop i.1 u v)
      _ = ((l : ℝ) - 1) - ∑ i : Fin (l - 1), cellDrop i.1 u v := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
              Nat.cast_sub (by omega : 1 ≤ l), Nat.cast_one]
  rw [hsum]

/-- For every `l ≥ 2`, `Set.range (bridgeEmbed l)` is invariant under
`linearFlow saddleCenterGen3`. -/
theorem range_bridgeEmbed_invariant {l : ℕ} (hl : 2 ≤ l) (t : ℝ) (u : Fin 2 → ℝ) :
    ∃ u' : Fin 2 → ℝ, linearFlow saddleCenterGen3 t (bridgeEmbed l u) = bridgeEmbed l u' := by
  have hl2 : (2 : ℝ) ≤ (l : ℝ) := Nat.ofNat_le_cast.mpr hl
  rcases le_or_gt (u 0) (-1) with hu_lo | hu_gt_neg1
  · exact range_bridgeEmbed_invariant_left hl t u hu_lo
  · rcases le_or_gt (2 * (l : ℝ) - 3) (u 0) with hu_hi | hu_lt_top
    · let sg : ℝ := (-1 : ℝ) ^ l
      have hsg_sq : sg * sg = 1 := by
        dsimp only [sg]; rw [← pow_add, ← two_mul, pow_mul]; norm_num
      have hsg_v : (sg * u 1) ^ 2 + 1 / 2 = u 1 ^ 2 + 1 / 2 := by
        calc (sg * u 1) ^ 2 + 1 / 2 = (sg * sg) * u 1 ^ 2 + 1 / 2 := by ring
          _ = u 1 ^ 2 + 1 / 2 := by rw [hsg_sq, one_mul]
      let u_refl : Fin 2 → ℝ := ![2 * (l : ℝ) - 4 - u 0, sg * u 1]
      have hu_refl_le : u_refl 0 ≤ -1 := by
        simp only [u_refl, Matrix.cons_val_zero]; linarith
      obtain ⟨u'_refl, hu'_refl⟩ := range_bridgeEmbed_invariant_left hl t u_refl hu_refl_le
      have hbridge_refl : bridgeEmbed l u_refl =
          ![sg * bridgeEmbed l u 0, sg * bridgeEmbed l u 1, (l : ℝ) - 1] := by
        ext i
        fin_cases i
        · change bridgeEmbed l u_refl 0 = sg * bridgeEmbed l u 0
          rw [bridgeEmbed_apply_zero, bridgeEmbed_apply_zero]
          have h0 : u_refl 0 = 2 * (l : ℝ) - 4 - u 0 := rfl
          have h1 : u_refl 1 = sg * u 1 := rfl
          rw [h0, h1, bridgeWave_reflect hl (u 0), hsg_v]
          dsimp only [sg]; ring
        · simp [bridgeEmbed_apply_one, u_refl]
        · change bridgeEmbed l u_refl 2 = (l : ℝ) - 1
          rw [bridgeEmbed_apply_two]
          exact bridgeHeight_eq_top_of_le_neg_one hu_refl_le
      have hflow_refl : linearFlow saddleCenterGen3 t (bridgeEmbed l u_refl) =
          ![sg * (Real.cosh t * bridgeEmbed l u 0 + Real.sinh t * bridgeEmbed l u 1),
            sg * (Real.sinh t * bridgeEmbed l u 0 + Real.cosh t * bridgeEmbed l u 1),
            (l : ℝ) - 1] := by
        rw [hbridge_refl, linearFlow_saddleCenterGen3]
        ext i
        fin_cases i
        · change Real.cosh t * (sg * bridgeEmbed l u 0) + Real.sinh t * (sg * bridgeEmbed l u 1) =
            sg * (Real.cosh t * bridgeEmbed l u 0 + Real.sinh t * bridgeEmbed l u 1)
          ring
        · change Real.sinh t * (sg * bridgeEmbed l u 0) + Real.cosh t * (sg * bridgeEmbed l u 1) =
            sg * (Real.sinh t * bridgeEmbed l u 0 + Real.cosh t * bridgeEmbed l u 1)
          ring
        · simp
      have hheight_refl : bridgeHeight l (u'_refl 0) (u'_refl 1) = (l : ℝ) - 1 := by
        have h2 := (congr_fun (hflow_refl.symm.trans hu'_refl) 2).symm
        simpa [bridgeEmbed_apply_two] using h2
      let u' : Fin 2 → ℝ := ![2 * (l : ℝ) - 4 - u'_refl 0, sg * u'_refl 1]
      have hsg_u' : (sg * u'_refl 1) ^ 2 + 1 / 2 = u'_refl 1 ^ 2 + 1 / 2 := by
        calc (sg * u'_refl 1) ^ 2 + 1 / 2 = (sg * sg) * u'_refl 1 ^ 2 + 1 / 2 := by ring
          _ = u'_refl 1 ^ 2 + 1 / 2 := by rw [hsg_sq, one_mul]
      refine ⟨u', ?_⟩
      rw [linearFlow_saddleCenterGen3]
      ext i
      fin_cases i
      · change Real.cosh t * bridgeEmbed l u 0 + Real.sinh t * bridgeEmbed l u 1 =
          bridgeWave l (u' 0) * Real.sqrt (u' 1 ^ 2 + 1 / 2)
        have h0 : sg * (Real.cosh t * bridgeEmbed l u 0 + Real.sinh t * bridgeEmbed l u 1) =
            bridgeWave l (u'_refl 0) * Real.sqrt (u'_refl 1 ^ 2 + 1 / 2) := by
          have h0' := congr_fun (hflow_refl.symm.trans hu'_refl) 0
          rw [bridgeEmbed_apply_zero] at h0'
          exact h0'
        have hu'0 : u' 0 = 2 * (l : ℝ) - 4 - u'_refl 0 := rfl
        have hu'1 : u' 1 = sg * u'_refl 1 := rfl
        rw [hu'0, hu'1, bridgeWave_reflect hl (u'_refl 0), hsg_u']
        calc Real.cosh t * bridgeEmbed l u 0 + Real.sinh t * bridgeEmbed l u 1
            = (sg * sg) * (Real.cosh t * bridgeEmbed l u 0 + Real.sinh t * bridgeEmbed l u 1) := by
                rw [hsg_sq, one_mul]
          _ = sg * (sg * (Real.cosh t * bridgeEmbed l u 0 + Real.sinh t * bridgeEmbed l u 1)) := by
                ring
          _ = sg * (bridgeWave l (u'_refl 0) * Real.sqrt (u'_refl 1 ^ 2 + 1 / 2)) := by
                rw [h0]
          _ = ((-1 : ℝ) ^ l * bridgeWave l (u'_refl 0)) * Real.sqrt (u'_refl 1 ^ 2 + 1 / 2) := by
                dsimp only [sg]; ring
      · change Real.sinh t * bridgeEmbed l u 0 + Real.cosh t * bridgeEmbed l u 1 = u' 1
        have h1 : sg * (Real.sinh t * bridgeEmbed l u 0 + Real.cosh t * bridgeEmbed l u 1) =
            u'_refl 1 := by
          have h1' := congr_fun (hflow_refl.symm.trans hu'_refl) 1
          rw [bridgeEmbed_apply_one] at h1'
          exact h1'
        have hu'1 : u' 1 = sg * u'_refl 1 := rfl
        rw [hu'1]
        calc Real.sinh t * bridgeEmbed l u 0 + Real.cosh t * bridgeEmbed l u 1
            = (sg * sg) * (Real.sinh t * bridgeEmbed l u 0 + Real.cosh t * bridgeEmbed l u 1) := by
                rw [hsg_sq, one_mul]
          _ = sg * (sg * (Real.sinh t * bridgeEmbed l u 0 + Real.cosh t * bridgeEmbed l u 1)) := by
                ring
          _ = sg * u'_refl 1 := by rw [h1]
      · change bridgeEmbed l u 2 = bridgeEmbed l u' 2
        simp only [bridgeEmbed_apply_two]
        have hleft_0 : bridgeHeight l (u 0) (u 1) = 0 := bridgeHeight_eq_zero_of_ge_top hl hu_hi
        have hright_0 : bridgeHeight l (u' 0) (u' 1) = 0 := by
          have hu'0 : u' 0 = 2 * (l : ℝ) - 4 - u'_refl 0 := rfl
          have hu'1 : u' 1 = sg * u'_refl 1 := rfl
          rw [hu'0, hu'1]
          have hrefl_height :
              bridgeHeight l (2 * (l : ℝ) - 4 - u'_refl 0) (sg * u'_refl 1) =
                bridgeHeight l (2 * (l : ℝ) - 4 - u'_refl 0) (u'_refl 1) := by
            rw [bridgeHeight_def, bridgeHeight_def]
            congr 1
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            have hcell_sq : ∀ x : ℝ, cellDrop m x (sg * u'_refl 1) = cellDrop m x (u'_refl 1) := by
              intro x
              by_cases h1 : x ≤ 2 * (m : ℝ) - 1
              · simp [cellDrop_of_le h1]
              by_cases h2 : 2 * (m : ℝ) + 1 ≤ x
              · simp [cellDrop_of_ge h2]
              simp only [cellDrop_def, h1, h2, ↓reduceIte, cellDropAux_def, cellBridgeCoord_def]
              rw [hsg_u']
            exact hcell_sq _
          rw [hrefl_height, bridgeHeight_reflect_eq hl (u'_refl 0) (u'_refl 1), hheight_refl,
            sub_self]
        rw [hleft_0, hright_0]
    · exact range_bridgeEmbed_invariant_middle hl t u hu_gt_neg1 hu_lt_top

end BridgeSurfaceInvariance

end Papers.arxiv_2306_15126
