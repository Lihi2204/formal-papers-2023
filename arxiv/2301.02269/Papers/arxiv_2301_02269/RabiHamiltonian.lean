module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Burgarth, Paolo Facchi, Robin
   Hillier, Marilena Ligabò, "Taming the Rotating Wave Approximation", arXiv:2301.02269 (v1),
   https://arxiv.org/abs/2301.02269v1, DOI: https://doi.org/10.22331/q-2024-02-21-1262. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnboundedOperator.RealMultiplication
public import Papers.arxiv_2301_02269.CoreOperators
public import TauCeti.Analysis.Normed.Operator.LinearPMap.ProdLp
public import TauCeti.Analysis.Normed.Operator.LinearPMap.RelativeBound

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Distribution.SchwartzSpace.LaplacianResolvent
import TauCeti.Analysis.InnerProductSpace.LinearPMap.KatoRellich
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Self-Adjoint Quantum Rabi Hamiltonian and Unitary Propagator

Constructs the self-adjoint realization `HOp lam ω Ω` of the quantum Rabi Hamiltonian
`H = (Ω / 2) σ_z ⊗ I + ω (I ⊗ N) + λ σ_x ⊗ (a + a†)` on `SpinBosonH` (`ℂ² ⊗ L²(ℝ; ℂ)`) for all
`λ, ω, Ω ∈ ℝ`, proves `(liftCorePMap (HCore lam ω Ω)).closure = HOp lam ω Ω`, defines the unitary
propagator `evolH lam ω Ω t = e^{-i t H}` via Stone's theorem, and establishes the Duhamel
bounded-perturbation estimate `‖(e^{-i t H(Ω)} - e^{-i t H(0)}) Ψ‖ ≤ |t| * |Ω / 2| * ‖Ψ‖`,
under standard Lean axioms.

## Main declarations

- **Product & multiplication operator closures**:
  - `Papers.arxiv_2301_02269.prodLinearPMap`,
    `Papers.arxiv_2301_02269.isClosed_prodLinearPMap`,
    `Papers.arxiv_2301_02269.closure_prodLinearPMap`,
    `Papers.arxiv_2301_02269.isSelfAdjoint_prodLinearPMap`
  - `Papers.arxiv_2301_02269.coreLinearMulL2`,
    `Papers.arxiv_2301_02269.closure_coreLinearMulL2`,
    `Papers.arxiv_2301_02269.sigmaXBasisEquiv`,
    `Papers.arxiv_2301_02269.lamSigmaXMultOp`,
    `Papers.arxiv_2301_02269.isSelfAdjoint_lamSigmaXMultOp`,
    `Papers.arxiv_2301_02269.closure_coreSigmaX`
- **Self-adjoint Rabi Hamiltonian & unitary propagator**:
  - `Papers.arxiv_2301_02269.HOp`,
    `Papers.arxiv_2301_02269.lamSigmaXMultOp_isRelativelyBounded_H0Op`,
    `Papers.arxiv_2301_02269.isSelfAdjoint_HOp`,
    `Papers.arxiv_2301_02269.HOp_domain_of_ne_zero`,
    `Papers.arxiv_2301_02269.core_le_HOp`,
    `Papers.arxiv_2301_02269.closure_liftCorePMap_HCore`,
    `Papers.arxiv_2301_02269.HOp_eq_addBounded`
  - `Papers.arxiv_2301_02269.unitaryGroupH`, `Papers.arxiv_2301_02269.evolH`,
    `Papers.arxiv_2301_02269.evolH_mem_domain`, `Papers.arxiv_2301_02269.HOp_evolH`,
    `Papers.arxiv_2301_02269.hasDerivAt_evolH`,
    `Papers.arxiv_2301_02269.evolH_coreToHilbert_hasDerivAt`,
    `Papers.arxiv_2301_02269.norm_evolH_sub_evolH_zero_le`

## Source correspondence

Formalizes `RWA_22_12_31_arXiv7.tex` (`arXiv:2301.02269v1`):
- Appendix, `lines 344–360`: self-adjoint realization of the quantum Rabi Hamiltonian `H` as the
  closure of its restriction to `ℂ² ⊗ 𝓢(ℝ, ℂ)`.
- Appendix, `lines 366–373`: unitary propagator `e^{-i t H}` and strong differentiability on `D(H)`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_02269

open Filter MeasureTheory SchwartzMap ContinuousLinearMap
open scoped InnerProductSpace TensorProduct Topology

/-! ### 1. Product Self-Adjoint Operators on `WithLp 2 (L2C × L2C)` -/

/-- Orthogonal direct sum of two partial linear operators on `WithLp 2 (L2C × L2C)`. -/
noncomputable def prodLinearPMap (A B : L2C →ₗ.[ℂ] L2C) :
    WithLp 2 (L2C × L2C) →ₗ.[ℂ] WithLp 2 (L2C × L2C) :=
  LinearPMap.withLpProdMap 2 A B

theorem prodLinearPMap_def (A B : L2C →ₗ.[ℂ] L2C) :
    prodLinearPMap A B = LinearPMap.withLpProdMap 2 A B := by rfl

@[simp] theorem mem_prodLinearPMap_domain_iff (A B : L2C →ₗ.[ℂ] L2C) (p : WithLp 2 (L2C × L2C)) :
    p ∈ (prodLinearPMap A B).domain ↔ p.fst ∈ A.domain ∧ p.snd ∈ B.domain := by
  rw [prodLinearPMap_def, LinearPMap.mem_withLpProdMap_domain]

@[simp] theorem prodLinearPMap_apply_fst (A B : L2C →ₗ.[ℂ] L2C) (p : (prodLinearPMap A B).domain) :
    (prodLinearPMap A B p).fst =
      A ⟨(p : WithLp 2 (L2C × L2C)).fst, (mem_prodLinearPMap_domain_iff A B p).mp p.2 |>.1⟩ :=
  (LinearPMap.withLpProdMap_apply_fst p).trans (congrArg A (Subtype.ext rfl))

@[simp] theorem prodLinearPMap_apply_snd (A B : L2C →ₗ.[ℂ] L2C) (p : (prodLinearPMap A B).domain) :
    (prodLinearPMap A B p).snd =
      B ⟨(p : WithLp 2 (L2C × L2C)).snd, (mem_prodLinearPMap_domain_iff A B p).mp p.2 |>.2⟩ :=
  (LinearPMap.withLpProdMap_apply_snd p).trans (congrArg B (Subtype.ext rfl))

theorem prodLinearPMap_apply (A B : L2C →ₗ.[ℂ] L2C) (p : (prodLinearPMap A B).domain) :
    prodLinearPMap A B p = WithLp.toLp 2
      (A ⟨(p : WithLp 2 (L2C × L2C)).fst, (mem_prodLinearPMap_domain_iff A B p).mp p.2 |>.1⟩,
        B ⟨(p : WithLp 2 (L2C × L2C)).snd,
          (mem_prodLinearPMap_domain_iff A B p).mp p.2 |>.2⟩) := by
  apply WithLp.ofLp_injective 2
  refine Prod.ext ?_ ?_
  · exact prodLinearPMap_apply_fst A B p
  · exact prodLinearPMap_apply_snd A B p

theorem prodLinearPMap_apply_toLp {A B : L2C →ₗ.[ℂ] L2C} (x : A.domain) (y : B.domain) :
    prodLinearPMap A B
      ⟨WithLp.toLp 2 ((x : L2C), (y : L2C)),
        (mem_prodLinearPMap_domain_iff A B _).mpr ⟨x.2, y.2⟩⟩ =
      WithLp.toLp 2 (A x, B y) := by
  rw [prodLinearPMap_apply]
  congr 2

theorem prodLinearPMap_mono {A₁ A₂ B₁ B₂ : L2C →ₗ.[ℂ] L2C} (hA : A₁ ≤ A₂) (hB : B₁ ≤ B₂) :
    prodLinearPMap A₁ B₁ ≤ prodLinearPMap A₂ B₂ := by
  have hdom : (prodLinearPMap A₁ B₁).domain ≤ (prodLinearPMap A₂ B₂).domain := fun p hp ↦ by
    rw [mem_prodLinearPMap_domain_iff] at hp ⊢
    exact ⟨hA.1 hp.1, hB.1 hp.2⟩
  refine ⟨hdom, fun p q hpq ↦ ?_⟩
  apply WithLp.ofLp_injective 2
  refine Prod.ext ?_ ?_
  · change (prodLinearPMap A₁ B₁ p).fst = (prodLinearPMap A₂ B₂ q).fst
    rw [prodLinearPMap_apply_fst, prodLinearPMap_apply_fst]
    exact hA.2 (x := ⟨p.1.fst, (mem_prodLinearPMap_domain_iff A₁ B₁ p).mp p.2 |>.1⟩)
      (y := ⟨q.1.fst, (mem_prodLinearPMap_domain_iff A₂ B₂ q).mp q.2 |>.1⟩)
      (congrArg WithLp.fst hpq)
  · change (prodLinearPMap A₁ B₁ p).snd = (prodLinearPMap A₂ B₂ q).snd
    rw [prodLinearPMap_apply_snd, prodLinearPMap_apply_snd]
    exact hB.2 (x := ⟨p.1.snd, (mem_prodLinearPMap_domain_iff A₁ B₁ p).mp p.2 |>.2⟩)
      (y := ⟨q.1.snd, (mem_prodLinearPMap_domain_iff A₂ B₂ q).mp q.2 |>.2⟩)
      (congrArg WithLp.snd hpq)

theorem isClosed_prodLinearPMap {A B : L2C →ₗ.[ℂ] L2C} (hA : A.IsClosed) (hB : B.IsClosed) :
    (prodLinearPMap A B).IsClosed :=
  LinearPMap.IsClosed.withLpProdMap hA hB

theorem closure_prodLinearPMap {A B : L2C →ₗ.[ℂ] L2C} (hA : A.IsClosable) (hB : B.IsClosable) :
    (prodLinearPMap A B).closure = prodLinearPMap A.closure B.closure := by
  let P := prodLinearPMap A B
  let Q := prodLinearPMap A.closure B.closure
  have hQcl : Q.IsClosed := isClosed_prodLinearPMap hA.closure_isClosed hB.closure_isClosed
  have hPQ : P ≤ Q := prodLinearPMap_mono A.le_closure B.le_closure
  have hPcl : P.IsClosable :=
    LinearPMap.isClosable_iff_exists_closed_extension.mpr ⟨Q, hQcl, hPQ⟩
  let Φ : WithLp 2 (L2C × L2C) × WithLp 2 (L2C × L2C) ≃ₜ (L2C × L2C) × (L2C × L2C) :=
    ((WithLp.homeomorphProd 2 L2C L2C).prodCongr (WithLp.homeomorphProd 2 L2C L2C)).trans
      (Homeomorph.prodProdProdComm L2C L2C L2C L2C)
  have hgraphP : (P.graph : Set (WithLp 2 (L2C × L2C) × WithLp 2 (L2C × L2C))) =
      Φ ⁻¹' ((A.graph : Set (L2C × L2C)) ×ˢ (B.graph : Set (L2C × L2C))) := by
    ext z
    rw [SetLike.mem_coe, show P = LinearPMap.withLpProdMap 2 A B from rfl,
      LinearPMap.mem_graph_withLpProdMap_iff, Set.mem_preimage, Set.mem_prod,
      SetLike.mem_coe, SetLike.mem_coe]
    simp only [Φ, Homeomorph.trans_apply, Homeomorph.coe_prodCongr]
    simp [← Homeomorph.coe_toEquiv, Homeomorph.prodProdProdComm]
  have hgraphQ : (Q.graph : Set (WithLp 2 (L2C × L2C) × WithLp 2 (L2C × L2C))) =
      Φ ⁻¹' ((A.closure.graph : Set (L2C × L2C)) ×ˢ (B.closure.graph : Set (L2C × L2C))) := by
    ext z
    rw [SetLike.mem_coe, show Q = LinearPMap.withLpProdMap 2 A.closure B.closure from rfl,
      LinearPMap.mem_graph_withLpProdMap_iff, Set.mem_preimage, Set.mem_prod,
      SetLike.mem_coe, SetLike.mem_coe]
    simp only [Φ, Homeomorph.trans_apply, Homeomorph.coe_prodCongr]
    simp [← Homeomorph.coe_toEquiv, Homeomorph.prodProdProdComm]
  apply LinearPMap.eq_of_eq_graph
  apply SetLike.coe_injective
  rw [← hPcl.graph_closure_eq_closure_graph, Submodule.topologicalClosure_coe, hgraphP,
    ← Φ.preimage_closure, closure_prod_eq, ← Submodule.topologicalClosure_coe,
    ← Submodule.topologicalClosure_coe, hA.graph_closure_eq_closure_graph,
    hB.graph_closure_eq_closure_graph, ← hgraphQ]

theorem isFormalAdjoint_prodLinearPMap {A A' B B' : L2C →ₗ.[ℂ] L2C}
    (hA : A.IsFormalAdjoint A') (hB : B.IsFormalAdjoint B') :
    (prodLinearPMap A B).IsFormalAdjoint (prodLinearPMap A' B') := by
  intro p q
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  change ⟪(prodLinearPMap A B p).fst, (q : WithLp 2 (L2C × L2C)).fst⟫_ℂ +
      ⟪(prodLinearPMap A B p).snd, (q : WithLp 2 (L2C × L2C)).snd⟫_ℂ =
    ⟪(p : WithLp 2 (L2C × L2C)).fst, (prodLinearPMap A' B' q).fst⟫_ℂ +
      ⟪(p : WithLp 2 (L2C × L2C)).snd, (prodLinearPMap A' B' q).snd⟫_ℂ
  rw [prodLinearPMap_apply_fst, prodLinearPMap_apply_snd,
    prodLinearPMap_apply_fst, prodLinearPMap_apply_snd,
    hA ⟨p.1.fst, (mem_prodLinearPMap_domain_iff A B p).mp p.2 |>.1⟩
      ⟨q.1.fst, (mem_prodLinearPMap_domain_iff A' B' q).mp q.2 |>.1⟩,
    hB ⟨p.1.snd, (mem_prodLinearPMap_domain_iff A B p).mp p.2 |>.2⟩
      ⟨q.1.snd, (mem_prodLinearPMap_domain_iff A' B' q).mp q.2 |>.2⟩]

theorem isSelfAdjoint_prodLinearPMap {A B : L2C →ₗ.[ℂ] L2C}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    IsSelfAdjoint (prodLinearPMap A B) := by
  have hsurj (c : ℂ) (hc : c.im ≠ 0) (φ : WithLp 2 (L2C × L2C)) :
      ∃ p : (prodLinearPMap A B).domain,
        c • (p : WithLp 2 (L2C × L2C)) - prodLinearPMap A B p = φ := by
    obtain ⟨x, hx⟩ := hA.smul_sub_surjective hc φ.fst
    obtain ⟨y, hy⟩ := hB.smul_sub_surjective hc φ.snd
    refine ⟨⟨WithLp.toLp 2 ((x : L2C), (y : L2C)),
      (mem_prodLinearPMap_domain_iff A B _).mpr ⟨x.2, y.2⟩⟩, ?_⟩
    apply WithLp.ofLp_injective 2
    refine Prod.ext ?_ ?_
    · change c • (x : L2C) - (prodLinearPMap A B _).fst = φ.fst
      rw [prodLinearPMap_apply_fst]; exact hx
    · change c • (y : L2C) - (prodLinearPMap A B _).snd = φ.snd
      rw [prodLinearPMap_apply_snd]; exact hy
  refine LinearPMap.isSelfAdjoint_of_surjective_addSub (prodLinearPMap A B)
    (isFormalAdjoint_prodLinearPMap hA.isFormalAdjoint hB.isFormalAdjoint) ?_ ?_
  · intro φ
    obtain ⟨p, hp⟩ := hsurj (-Complex.I) (by simp) (-φ)
    refine ⟨p, ?_⟩
    rw [show prodLinearPMap A B p + Complex.I • (p : WithLp 2 (L2C × L2C)) =
        -((-Complex.I) • (p : WithLp 2 (L2C × L2C)) - prodLinearPMap A B p) by module,
      hp, neg_neg]
  · intro φ
    obtain ⟨p, hp⟩ := hsurj Complex.I (by simp) (-φ)
    refine ⟨p, ?_⟩
    rw [show prodLinearPMap A B p - Complex.I • (p : WithLp 2 (L2C × L2C)) =
        -(Complex.I • (p : WithLp 2 (L2C × L2C)) - prodLinearPMap A B p) by module,
      hp, neg_neg]

/-! ### 2. Closure of Multiplication by `c * x` on Schwartz Space -/

private theorem hasTemperateGrowth_ofReal_mul (c : ℝ) :
    Function.HasTemperateGrowth (fun x : ℝ ↦ ((c * x : ℝ) : ℂ)) := by
  have h : (fun x : ℝ ↦ ((c * x : ℝ) : ℂ)) =
      (fun _ : ℝ ↦ (c : ℂ)) * (fun x : ℝ ↦ (x : ℂ)) := by
    ext x; simp [Complex.ofReal_mul]
  rw [h]
  exact (Function.HasTemperateGrowth.const (c : ℂ)).mul Complex.hasTemperateGrowth_ofReal

/-- The Schwartz-resolvent symbol `x ↦ (c * x + d * i)⁻¹` has temperate growth for `d ∈ {1, -1}`.
-/
theorem hasTemperateGrowth_inv_mul_add_I (c : ℝ) {d : ℝ} (hd : d ∈ ({1, -1} : Set ℝ)) :
    Function.HasTemperateGrowth (fun x : ℝ ↦ (((c * x : ℝ) : ℂ) + (d : ℂ) * Complex.I)⁻¹) := by
  have hd2 : d ^ 2 = 1 := by
    rcases hd with rfl | rfl <;> norm_num
  have hd2C : (d : ℂ) ^ 2 = 1 := by exact_mod_cast hd2
  have hlin : Function.HasTemperateGrowth (fun x : ℝ ↦ ((c * x : ℝ) : ℂ) - (d : ℂ) * Complex.I) :=
    (hasTemperateGrowth_ofReal_mul c).sub (Function.HasTemperateGrowth.const _)
  have hden : Function.HasTemperateGrowth
      (fun x : ℝ ↦ (((c ^ 2 * ‖x‖ ^ 2 + 1)⁻¹ : ℝ) : ℂ)) :=
    Complex.hasTemperateGrowth_ofReal.comp
      (TauCeti.hasTemperateGrowth_inv_mul_norm_sq_add (sq_nonneg c) zero_lt_one)
  convert hlin.mul hden using 1
  ext x
  have hden_ne : ((c ^ 2 * ‖x‖ ^ 2 + 1 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : c ^ 2 * ‖x‖ ^ 2 + 1 ≠ 0)
  rw [Pi.mul_apply, Complex.ofReal_inv]
  apply inv_eq_of_mul_eq_one_left
  have hprod : (((c * x : ℝ) : ℂ) - (d : ℂ) * Complex.I) *
      (((c * x : ℝ) : ℂ) + (d : ℂ) * Complex.I) = ((c ^ 2 * ‖x‖ ^ 2 + 1 : ℝ) : ℂ) := by
    calc (((c * x : ℝ) : ℂ) - (d : ℂ) * Complex.I) *
          (((c * x : ℝ) : ℂ) + (d : ℂ) * Complex.I)
        = ((c * x : ℝ) : ℂ) ^ 2 - (d : ℂ) ^ 2 * Complex.I ^ 2 := by ring
      _ = ((c * x : ℝ) : ℂ) ^ 2 + 1 := by rw [Complex.I_sq, hd2C]; ring
      _ = ((c ^ 2 * ‖x‖ ^ 2 + 1 : ℝ) : ℂ) := by
          rw [Real.norm_eq_abs, sq_abs]; push_cast; ring
  calc (((c * x : ℝ) : ℂ) - (d : ℂ) * Complex.I) * ((c ^ 2 * ‖x‖ ^ 2 + 1 : ℝ) : ℂ)⁻¹ *
        (((c * x : ℝ) : ℂ) + (d : ℂ) * Complex.I)
      = ((((c * x : ℝ) : ℂ) - (d : ℂ) * Complex.I) * (((c * x : ℝ) : ℂ) + (d : ℂ) * Complex.I)) *
          ((c ^ 2 * ‖x‖ ^ 2 + 1 : ℝ) : ℂ)⁻¹ := by ring
    _ = ((c ^ 2 * ‖x‖ ^ 2 + 1 : ℝ) : ℂ) * ((c ^ 2 * ‖x‖ ^ 2 + 1 : ℝ) : ℂ)⁻¹ := by rw [hprod]
    _ = 1 := mul_inv_cancel₀ hden_ne

/-- Multiplication by `c * x` on the Schwartz subspace `toL2CLM (𝓢(ℝ, ℂ)) ⊆ L²(ℝ; ℂ)`. -/
noncomputable def coreLinearMulL2 (c : ℝ) : L2C →ₗ.[ℂ] L2C where
  domain := LinearMap.range toL2CLM.toLinearMap
  toFun :=
    let eqv := LinearEquiv.ofInjective toL2CLM.toLinearMap toL2CLM_injective
    (toL2CLM.toLinearMap.comp
      (SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ ((c * x : ℝ) : ℂ))).toLinearMap).comp
      eqv.symm.toLinearMap

theorem coreLinearMulL2_def (c : ℝ) :
    coreLinearMulL2 c =
      { domain := LinearMap.range toL2CLM.toLinearMap
        toFun :=
          let eqv := LinearEquiv.ofInjective toL2CLM.toLinearMap toL2CLM_injective
          (toL2CLM.toLinearMap.comp
            (SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ ((c * x : ℝ) : ℂ))).toLinearMap).comp
            eqv.symm.toLinearMap } := by rfl

@[simp] theorem mem_coreLinearMulL2_domain_iff (c : ℝ) (g : L2C) :
    g ∈ (coreLinearMulL2 c).domain ↔ ∃ ψ : 𝓢(ℝ, ℂ), toL2CLM ψ = g := Iff.rfl

theorem toL2CLM_mem_coreLinearMulL2_domain (c : ℝ) (ψ : 𝓢(ℝ, ℂ)) :
    toL2CLM ψ ∈ (coreLinearMulL2 c).domain := ⟨ψ, rfl⟩

@[simp] theorem coreLinearMulL2_toL2CLM (c : ℝ) (ψ : 𝓢(ℝ, ℂ)) :
    coreLinearMulL2 c ⟨toL2CLM ψ, toL2CLM_mem_coreLinearMulL2_domain c ψ⟩ =
      toL2CLM (SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ ((c * x : ℝ) : ℂ)) ψ) := by
  change toL2CLM (SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ ((c * x : ℝ) : ℂ))
    ((LinearEquiv.ofInjective toL2CLM.toLinearMap toL2CLM_injective).symm
      ⟨toL2CLM ψ, toL2CLM_mem_coreLinearMulL2_domain c ψ⟩)) = _
  congr 2
  exact (LinearEquiv.ofInjective toL2CLM.toLinearMap toL2CLM_injective).symm_apply_apply ψ

theorem coreLinearMulL2_le_mulRealLp (c : ℝ) :
    coreLinearMulL2 c ≤ MeasureTheory.mulRealLp volume (fun x : ℝ ↦ c * x) := by
  have hmul_ae : ∀ ψ : 𝓢(ℝ, ℂ),
      (fun x : ℝ ↦ ((c * x : ℝ) : ℂ) * (toL2CLM ψ : ℝ → ℂ) x) =ᵐ[volume]
        ⇑(toL2CLM (SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ ((c * x : ℝ) : ℂ)) ψ)) := by
    intro ψ
    let φ := SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ ((c * x : ℝ) : ℂ)) ψ
    filter_upwards [ψ.coeFn_toLp 2 volume, φ.coeFn_toLp 2 volume] with x hψ hφ
    rw [toL2CLM_apply, toL2CLM_apply, hψ, hφ]
    rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_ofReal_mul c), smul_eq_mul]
  have hdom : (coreLinearMulL2 c).domain ≤
      (MeasureTheory.mulRealLp volume (fun x : ℝ ↦ c * x)).domain := by
    rintro _ ⟨ψ, rfl⟩
    rw [MeasureTheory.mem_mulRealLp_domain_iff]
    exact (Lp.memLp _).ae_eq (hmul_ae ψ).symm
  refine ⟨hdom, fun x y hxy ↦ ?_⟩
  obtain ⟨ψ, hψ⟩ := x.2
  have hx : x = ⟨toL2CLM ψ, toL2CLM_mem_coreLinearMulL2_domain c ψ⟩ := Subtype.ext hψ.symm
  have hy : y = ⟨toL2CLM ψ, hdom ⟨ψ, rfl⟩⟩ := Subtype.ext (hxy.symm.trans hψ.symm)
  rw [hx, hy, coreLinearMulL2_toL2CLM]
  apply Lp.ext
  filter_upwards [MeasureTheory.coeFn_mulRealLp_apply volume (fun x : ℝ ↦ c * x)
    ⟨toL2CLM ψ, hdom ⟨ψ, rfl⟩⟩, hmul_ae ψ] with t ht1 ht2
  exact (ht1.trans ht2).symm

theorem closure_coreLinearMulL2 (c : ℝ) :
    (coreLinearMulL2 c).closure = MeasureTheory.mulRealLp volume (fun x : ℝ ↦ c * x) := by
  let T := coreLinearMulL2 c
  let M := MeasureTheory.mulRealLp volume (fun x : ℝ ↦ c * x)
  have hTM : T ≤ M := coreLinearMulL2_le_mulRealLp c
  have hM_sa : IsSelfAdjoint M :=
    MeasureTheory.isSelfAdjoint_mulRealLp volume _
      (continuous_const.mul continuous_id).measurable.aemeasurable
  have hT_sym : T.IsFormalAdjoint T :=
    (MeasureTheory.isFormalAdjoint_mulRealLp volume _).mono hTM hTM
  have hTc_sym : T.closure.IsFormalAdjoint T.closure := hT_sym.closure
  have hT_cl : T.IsClosable :=
    LinearPMap.isClosable_iff_exists_closed_extension.mpr ⟨M, hM_sa.isClosed, hTM⟩
  have hTc_cl : T.closure.IsClosed := hT_cl.closure_isClosed
  have hsurj : ∀ d ∈ ({1, -1} : Set ℝ),
      Function.Surjective (fun x : T.closure.domain ↦
        ((d : ℂ) * Complex.I) • (x : L2C) - T.closure x) := by
    intro d hd
    have him : ((d : ℂ) * Complex.I).im ≠ 0 := by
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
        Complex.I_re, mul_zero, add_zero]
      rcases hd with rfl | rfl <;> norm_num
    have hclosed : IsClosed (Set.range (fun x : T.closure.domain ↦
        ((d : ℂ) * Complex.I) • (x : L2C) - T.closure x)) :=
      hTc_sym.isClosed_range_smul_sub hTc_cl him
    have hnegd : -d ∈ ({1, -1} : Set ℝ) := by
      rcases hd with rfl | rfl <;> simp
    have hsub : Set.range ⇑toL2CLM ⊆ Set.range (fun x : T.closure.domain ↦
        ((d : ℂ) * Complex.I) • (x : L2C) - T.closure x) := by
      rintro _ ⟨ψ, rfl⟩
      let g : ℝ → ℂ := fun x ↦ (((c * x : ℝ) : ℂ) + ((-d : ℝ) : ℂ) * Complex.I)⁻¹
      have hg : Function.HasTemperateGrowth g := hasTemperateGrowth_inv_mul_add_I c hnegd
      let η : 𝓢(ℝ, ℂ) := -(SchwartzMap.smulLeftCLM ℂ g ψ)
      have hη_mem : toL2CLM η ∈ T.closure.domain :=
        T.le_closure.1 (toL2CLM_mem_coreLinearMulL2_domain c η)
      refine ⟨⟨toL2CLM η, hη_mem⟩, ?_⟩
      dsimp only
      have hTeq : T.closure ⟨toL2CLM η, hη_mem⟩ =
          T ⟨toL2CLM η, toL2CLM_mem_coreLinearMulL2_domain c η⟩ :=
        (T.le_closure.2 rfl).symm
      rw [hTeq, coreLinearMulL2_toL2CLM, ← map_smul, ← map_sub]
      congr 1
      ext x
      have hne : ((c * x : ℝ) : ℂ) + ((-d : ℝ) : ℂ) * Complex.I ≠ 0 := by
        intro h0
        have hi := congrArg Complex.im h0
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im, mul_one,
          Complex.I_re, mul_zero, add_zero, Complex.zero_im, zero_add] at hi
        rcases hd with rfl | rfl <;> norm_num at hi
      simp only [sub_apply, smul_apply, smul_eq_mul,
        SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_ofReal_mul c), η,
        neg_apply, SchwartzMap.smulLeftCLM_apply_apply hg, g]
      calc ((d : ℂ) * Complex.I * -((((c * x : ℝ) : ℂ) + ((-d : ℝ) : ℂ) * Complex.I)⁻¹ * ψ x) -
            ((c * x : ℝ) : ℂ) * -((((c * x : ℝ) : ℂ) + ((-d : ℝ) : ℂ) * Complex.I)⁻¹ * ψ x))
          = ((((c * x : ℝ) : ℂ) + ((-d : ℝ) : ℂ) * Complex.I) *
              (((c * x : ℝ) : ℂ) + ((-d : ℝ) : ℂ) * Complex.I)⁻¹) * ψ x := by
            push_cast; ring
        _ = ψ x := by rw [mul_inv_cancel₀ hne, one_mul]
    have hdense : DenseRange (fun x : T.closure.domain ↦
        ((d : ℂ) * Complex.I) • (x : L2C) - T.closure x) :=
      denseRange_toL2CLM.mono hsub
    rw [← Set.range_eq_univ, ← hclosed.closure_eq, hdense.closure_range]
  have hTc_sa : IsSelfAdjoint T.closure := by
    refine LinearPMap.isSelfAdjoint_of_surjective_addSub T.closure hTc_sym ?_ ?_
    · intro φ
      obtain ⟨x, hx⟩ := hsurj (-1) (by simp) (-φ)
      refine ⟨x, ?_⟩
      simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul] at hx
      have hcalc : T.closure x + Complex.I • (x : L2C) =
          -((-Complex.I) • (x : L2C) - T.closure x) := by module
      rw [hcalc, hx, neg_neg]
    · intro φ
      obtain ⟨x, hx⟩ := hsurj 1 (by simp) (-φ)
      refine ⟨x, ?_⟩
      simp only [Complex.ofReal_one, one_mul] at hx
      have hcalc : T.closure x - Complex.I • (x : L2C) =
          -(Complex.I • (x : L2C) - T.closure x) := by module
      rw [hcalc, hx, neg_neg]
  have hTc_le : T.closure ≤ M := by
    simpa only [hM_sa.isClosed.closure_eq] using hM_sa.isClosed.isClosable.closure_mono hTM
  exact hTc_sa.eq_of_le hM_sa hTc_le

/-! ### 3. `σ_x`-Eigenbasis Diagonalization of `λ σ_x ⊗ (a + a†)` -/

/-- Normalized `+1` eigenvector `(e₁ + e₂) / √2` of `σ_x` in `ℂ²`. -/
noncomputable def vPlus : EuclideanSpace ℂ (Fin 2) :=
  ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (e₁ + e₂)

/-- Normalized `-1` eigenvector `(e₁ - e₂) / √2` of `σ_x` in `ℂ²`. -/
noncomputable def vMinus : EuclideanSpace ℂ (Fin 2) :=
  ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (e₁ - e₂)

theorem vPlus_def : vPlus = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (e₁ + e₂) := by rfl

theorem vMinus_def : vMinus = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (e₁ - e₂) := by rfl

@[simp] theorem sigmaX_vPlus : sigmaX vPlus = vPlus := by
  rw [vPlus_def, map_smul, map_add, sigmaX_e₁, sigmaX_e₂, add_comm]

@[simp] theorem sigmaX_vMinus : sigmaX vMinus = -vMinus := by
  rw [vMinus_def, map_smul, map_sub, sigmaX_e₁, sigmaX_e₂, ← neg_sub, smul_neg]

private theorem inv_sqrt_two_sq :
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (1 / 2 : ℂ) := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
  push_cast; norm_num

private theorem inner_e₁_e₁_sb : ⟪e₁, e₁⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ) e₁, norm_e₁]; norm_num

private theorem inner_e₂_e₂_sb : ⟪e₂, e₂⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ) e₂, norm_e₂]; norm_num

theorem inner_vPlus_vPlus : ⟪vPlus, vPlus⟫_ℂ = 1 := by
  rw [vPlus_def, inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofReal, ← mul_assoc,
    inv_sqrt_two_sq, inner_add_left, inner_add_right, inner_add_right, inner_e₁_e₁_sb,
    inner_e₁_e₂, inner_e₂_e₁, inner_e₂_e₂_sb]
  norm_num

theorem inner_vMinus_vMinus : ⟪vMinus, vMinus⟫_ℂ = 1 := by
  rw [vMinus_def, inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofReal, ← mul_assoc,
    inv_sqrt_two_sq, inner_sub_left, inner_sub_right, inner_sub_right, inner_e₁_e₁_sb,
    inner_e₁_e₂, inner_e₂_e₁, inner_e₂_e₂_sb]
  norm_num

@[simp] theorem inner_vPlus_vMinus : ⟪vPlus, vMinus⟫_ℂ = 0 := by
  rw [vPlus_def, vMinus_def, inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofReal,
    inner_add_left, inner_sub_right, inner_sub_right, inner_e₁_e₁_sb, inner_e₁_e₂,
    inner_e₂_e₁, inner_e₂_e₂_sb]
  ring

@[simp] theorem inner_vMinus_vPlus : ⟪vMinus, vPlus⟫_ℂ = 0 := by
  rw [← inner_conj_symm, inner_vPlus_vMinus, map_zero]

@[simp] theorem norm_vPlus : ‖vPlus‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) vPlus
  rw [inner_vPlus_vPlus] at h
  have h' : ((‖vPlus‖ ^ 2 : ℝ) : ℂ) = ((1 ^ 2 : ℝ) : ℂ) := by simpa using h.symm
  exact Complex.ofReal_injective h'

@[simp] theorem norm_vMinus : ‖vMinus‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) vMinus
  rw [inner_vMinus_vMinus] at h
  have h' : ((‖vMinus‖ ^ 2 : ℝ) : ℂ) = ((1 ^ 2 : ℝ) : ℂ) := by simpa using h.symm
  exact Complex.ofReal_injective h'

private noncomputable def hadamardProdEquiv :
    WithLp 2 (L2C × L2C) ≃ₗᵢ[ℂ] WithLp 2 (L2C × L2C) :=
  let c : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  let f : WithLp 2 (L2C × L2C) → WithLp 2 (L2C × L2C) := fun p ↦
    WithLp.toLp 2 (c • (p.fst + p.snd), c • (p.fst - p.snd))
  have hinv : Function.LeftInverse f f := fun p ↦ by
    apply WithLp.ofLp_injective 2
    refine Prod.ext ?_ ?_
    · change c • (c • (p.fst + p.snd) + c • (p.fst - p.snd)) = p.fst
      rw [← smul_add, smul_smul, inv_sqrt_two_sq]; module
    · change c • (c • (p.fst + p.snd) - c • (p.fst - p.snd)) = p.snd
      rw [← smul_sub, smul_smul, inv_sqrt_two_sq]; module
  { toFun := f
    invFun := f
    left_inv := hinv
    right_inv := hinv
    map_add' := fun p q ↦ by
      apply WithLp.ofLp_injective 2
      refine Prod.ext ?_ ?_
      · change c • ((p + q).fst + (p + q).snd) = c • (p.fst + p.snd) + c • (q.fst + q.snd)
        simp only [WithLp.add_fst, WithLp.add_snd]; module
      · change c • ((p + q).fst - (p + q).snd) = c • (p.fst - p.snd) + c • (q.fst - q.snd)
        simp only [WithLp.add_fst, WithLp.add_snd]; module
    map_smul' := fun r p ↦ by
      apply WithLp.ofLp_injective 2
      refine Prod.ext ?_ ?_
      · change c • ((r • p).fst + (r • p).snd) = r • (c • (p.fst + p.snd))
        simp only [WithLp.smul_fst, WithLp.smul_snd]; module
      · change c • ((r • p).fst - (r • p).snd) = r • (c • (p.fst - p.snd))
        simp only [WithLp.smul_fst, WithLp.smul_snd]; module
    norm_map' := fun p ↦ by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      apply Complex.ofReal_injective
      have hf : ⟪f p, f p⟫_ℂ = ⟪p, p⟫_ℂ := by
        rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
        change ⟪c • (p.fst + p.snd), c • (p.fst + p.snd)⟫_ℂ +
            ⟪c • (p.fst - p.snd), c • (p.fst - p.snd)⟫_ℂ =
          ⟪p.fst, p.fst⟫_ℂ + ⟪p.snd, p.snd⟫_ℂ
        simp only [inner_smul_left, inner_smul_right, c, map_inv₀, Complex.conj_ofReal,
          inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
        simp only [mul_add, mul_sub, ← mul_assoc, inv_sqrt_two_sq]; ring
      simpa [inner_self_eq_norm_sq_to_K] using hf }

private theorem withLp_toLp_fst (a b : L2C) : (WithLp.toLp 2 (a, b)).fst = a := rfl
private theorem withLp_toLp_snd (a b : L2C) : (WithLp.toLp 2 (a, b)).snd = b := rfl

private theorem hadamardProdEquiv_apply (p : WithLp 2 (L2C × L2C)) :
    hadamardProdEquiv p = WithLp.toLp 2
      (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (p.fst + p.snd),
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (p.fst - p.snd)) := rfl

/-- Unitary `σ_x`-eigenbasis equivalence `SpinBosonH ≃ₗᵢ[ℂ] WithLp 2 (L2C × L2C)`, mapping
`vPlus ⊗ f + vMinus ⊗ g` to `(f, g)`. -/
noncomputable def sigmaXBasisEquiv : SpinBosonH ≃ₗᵢ[ℂ] WithLp 2 (L2C × L2C) :=
  spinBosonProdEquiv.trans hadamardProdEquiv

@[simp] theorem sigmaXBasisEquiv_tmul_vPlus (f : L2C) :
    sigmaXBasisEquiv (vPlus ⊗ₜ[ℂ] f) = WithLp.toLp 2 (f, 0) := by
  have hv0 : vPlus 0 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by rw [vPlus_def]; simp
  have hv1 : vPlus 1 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by rw [vPlus_def]; simp
  rw [sigmaXBasisEquiv, LinearIsometryEquiv.trans_apply, spinBosonProdEquiv_tmul, hv0, hv1,
    hadamardProdEquiv_apply]
  apply WithLp.ofLp_injective 2
  rw [WithLp.ofLp_toLp, WithLp.ofLp_toLp, withLp_toLp_fst, withLp_toLp_snd]
  refine Prod.ext ?_ ?_
  · rw [← smul_add, smul_smul, inv_sqrt_two_sq]; module
  · rw [sub_self, smul_zero]

@[simp] theorem sigmaXBasisEquiv_tmul_vMinus (g : L2C) :
    sigmaXBasisEquiv (vMinus ⊗ₜ[ℂ] g) = WithLp.toLp 2 (0, g) := by
  have hv0 : vMinus 0 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by rw [vMinus_def]; simp
  have hv1 : vMinus 1 = -((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by rw [vMinus_def]; simp
  rw [sigmaXBasisEquiv, LinearIsometryEquiv.trans_apply, spinBosonProdEquiv_tmul, hv0, hv1,
    hadamardProdEquiv_apply]
  apply WithLp.ofLp_injective 2
  rw [WithLp.ofLp_toLp, WithLp.ofLp_toLp, withLp_toLp_fst, withLp_toLp_snd]
  refine Prod.ext ?_ ?_
  · rw [neg_smul, add_neg_cancel, smul_zero]
  · rw [neg_smul, sub_neg_eq_add, ← smul_add, smul_smul, inv_sqrt_two_sq]; module

@[simp] theorem sigmaXBasisEquiv_symm_apply (p : WithLp 2 (L2C × L2C)) :
    sigmaXBasisEquiv.symm p = vPlus ⊗ₜ[ℂ] p.fst + vMinus ⊗ₜ[ℂ] p.snd := by
  apply sigmaXBasisEquiv.injective
  rw [sigmaXBasisEquiv.apply_symm_apply, map_add, sigmaXBasisEquiv_tmul_vPlus,
    sigmaXBasisEquiv_tmul_vMinus]
  apply WithLp.ofLp_injective 2
  exact Prod.ext (by simp) (by simp)

/-- Self-adjoint realization of `λ σ_x ⊗ (a + a†)` via the `σ_x`-eigenbasis. -/
noncomputable def lamSigmaXMultOp (lam : ℝ) : SpinBosonH →ₗ.[ℂ] SpinBosonH :=
  LinearPMap.unitaryConj sigmaXBasisEquiv.symm
    (prodLinearPMap (MeasureTheory.mulRealLp volume fun x : ℝ ↦ lam * Real.sqrt 2 * x)
      (MeasureTheory.mulRealLp volume fun x : ℝ ↦ -(lam * Real.sqrt 2) * x))

theorem lamSigmaXMultOp_def (lam : ℝ) :
    lamSigmaXMultOp lam = LinearPMap.unitaryConj sigmaXBasisEquiv.symm
      (prodLinearPMap (MeasureTheory.mulRealLp volume fun x : ℝ ↦ lam * Real.sqrt 2 * x)
        (MeasureTheory.mulRealLp volume fun x : ℝ ↦ -(lam * Real.sqrt 2) * x)) := by rfl

theorem isSelfAdjoint_lamSigmaXMultOp (lam : ℝ) : IsSelfAdjoint (lamSigmaXMultOp lam) := by
  rw [lamSigmaXMultOp_def, LinearPMap.isSelfAdjoint_unitaryConj_iff]
  refine isSelfAdjoint_prodLinearPMap ?_ ?_ <;>
    exact MeasureTheory.isSelfAdjoint_mulRealLp volume _
      (continuous_const.mul continuous_id).measurable.aemeasurable

/-- On `𝓢(ℝ, ℂ)`, `a + a† = √2 * x`. -/
theorem annihilCLM_add_createCLM_apply (ψ : 𝓢(ℝ, ℂ)) :
    annihilCLM ψ + createCLM ψ =
      SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ ((Real.sqrt 2 * x : ℝ) : ℂ)) ψ := by
  ext x
  simp only [add_apply, annihilCLM_apply_apply, createCLM_apply_apply,
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_ofReal_mul (Real.sqrt 2)), smul_eq_mul]
  have h2 : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (2 : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) := by
    have hs : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num)
    field_simp [hs]
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]; norm_num
  calc ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((x : ℂ) * ψ x + deriv ψ x) +
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((x : ℂ) * ψ x - deriv ψ x)
      = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * 2) * (x : ℂ) * ψ x := by ring
    _ = ((Real.sqrt 2 * x : ℝ) : ℂ) * ψ x := by rw [h2, Complex.ofReal_mul]

private theorem coreProdEquiv_eq_hadamard (Φ : SpinBosonCore) :
    ∃ φ₁ φ₂ : 𝓢(ℝ, ℂ),
      Φ = vPlus ⊗ₜ[ℂ] φ₁ + vMinus ⊗ₜ[ℂ] φ₂ ∧
        sigmaXBasisEquiv (coreToHilbert Φ) = WithLp.toLp 2 (toL2CLM φ₁, toL2CLM φ₂) := by
  let c : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  let ψ₁ := (coreProdEquiv Φ).1
  let ψ₂ := (coreProdEquiv Φ).2
  have hdecomp : Φ = vPlus ⊗ₜ[ℂ] (c • (ψ₁ + ψ₂)) + vMinus ⊗ₜ[ℂ] (c • (ψ₁ - ψ₂)) := by
    conv_lhs => rw [spinBosonCore_decomp Φ]
    rw [vPlus_def, vMinus_def, TensorProduct.smul_tmul, TensorProduct.smul_tmul,
      smul_smul, smul_smul]
    dsimp only [c]
    rw [inv_sqrt_two_sq, TensorProduct.add_tmul, TensorProduct.sub_tmul]
    simp only [TensorProduct.tmul_smul, TensorProduct.tmul_add, TensorProduct.tmul_sub]
    module
  refine ⟨c • (ψ₁ + ψ₂), c • (ψ₁ - ψ₂), hdecomp, ?_⟩
  conv_lhs => rw [hdecomp, map_add, coreToHilbert_tmul, coreToHilbert_tmul, map_add,
    sigmaXBasisEquiv_tmul_vPlus, sigmaXBasisEquiv_tmul_vMinus]
  apply WithLp.ofLp_injective 2
  refine Prod.ext ?_ ?_ <;> simp

private theorem smulLeftCLM_mul_real (a b : ℝ) (ψ : 𝓢(ℝ, ℂ)) :
    (a : ℂ) • SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ ((b * x : ℝ) : ℂ)) ψ =
      SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ ((a * b * x : ℝ) : ℂ)) ψ := by
  ext x
  simp only [smul_apply, smul_eq_mul,
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_ofReal_mul b),
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_ofReal_mul (a * b))]
  push_cast; ring

theorem closure_coreSigmaX (lam : ℝ) :
    (liftCorePMap ((lam : ℂ) • coreTensorOp sigmaX (annihilCLM + createCLM))).closure =
      lamSigmaXMultOp lam := by
  let T₀ := liftCorePMap ((lam : ℂ) • coreTensorOp sigmaX (annihilCLM + createCLM))
  let P₀ := prodLinearPMap (coreLinearMulL2 (lam * Real.sqrt 2))
    (coreLinearMulL2 (-(lam * Real.sqrt 2)))
  have hconj : LinearPMap.unitaryConj sigmaXBasisEquiv T₀ = P₀ := by
    have hdom : (LinearPMap.unitaryConj sigmaXBasisEquiv T₀).domain = P₀.domain := by
      ext p
      rw [LinearPMap.mem_unitaryConj_domain_iff]
      dsimp only [T₀, P₀]
      rw [mem_prodLinearPMap_domain_iff]
      change sigmaXBasisEquiv.symm p ∈ schwartzCore ↔
        p.fst ∈ LinearMap.range toL2CLM.toLinearMap ∧
          p.snd ∈ LinearMap.range toL2CLM.toLinearMap
      constructor
      · rintro ⟨Φ, hΦ⟩
        obtain ⟨φ₁, φ₂, _, hsig⟩ := coreProdEquiv_eq_hadamard Φ
        have hp : p = WithLp.toLp 2 (toL2CLM φ₁, toL2CLM φ₂) := by
          rw [← hsig, hΦ, sigmaXBasisEquiv.apply_symm_apply]
        rw [hp]
        exact ⟨⟨φ₁, rfl⟩, ⟨φ₂, rfl⟩⟩
      · rintro ⟨⟨φ₁, h1⟩, ⟨φ₂, h2⟩⟩
        have h1' : toL2CLM φ₁ = p.fst := h1
        have h2' : toL2CLM φ₂ = p.snd := h2
        refine ⟨vPlus ⊗ₜ[ℂ] φ₁ + vMinus ⊗ₜ[ℂ] φ₂, ?_⟩
        rw [sigmaXBasisEquiv_symm_apply, map_add, coreToHilbert_tmul, coreToHilbert_tmul, h1', h2']
    refine LinearPMap.eq_of_le_of_domain_eq ⟨hdom.le, fun p q hpq ↦ ?_⟩ hdom
    have hp_mem : p.1.fst ∈ (coreLinearMulL2 (lam * Real.sqrt 2)).domain ∧
        p.1.snd ∈ (coreLinearMulL2 (-(lam * Real.sqrt 2))).domain := by
      rw [← mem_prodLinearPMap_domain_iff]; exact hdom ▸ p.2
    obtain ⟨φ₁, h1⟩ := hp_mem.1
    obtain ⟨φ₂, h2⟩ := hp_mem.2
    have h1' : toL2CLM φ₁ = p.1.fst := h1
    have h2' : toL2CLM φ₂ = p.1.snd := h2
    let Φ : SpinBosonCore := vPlus ⊗ₜ[ℂ] φ₁ + vMinus ⊗ₜ[ℂ] φ₂
    have hΦ_eq : coreToHilbert Φ = sigmaXBasisEquiv.symm p := by
      rw [sigmaXBasisEquiv_symm_apply, map_add, coreToHilbert_tmul, coreToHilbert_tmul, h1', h2']
    have hq_mem : WithLp.toLp 2 (toL2CLM φ₁, toL2CLM φ₂) ∈ P₀.domain :=
      (mem_prodLinearPMap_domain_iff _ _ _).mpr ⟨⟨φ₁, rfl⟩, ⟨φ₂, rfl⟩⟩
    have hq_eq : q = ⟨WithLp.toLp 2 (toL2CLM φ₁, toL2CLM φ₂), hq_mem⟩ := by
      apply Subtype.ext
      apply WithLp.ofLp_injective 2
      refine Prod.ext ?_ ?_
      · change (q : WithLp 2 (L2C × L2C)).fst = toL2CLM φ₁
        rw [← hpq, h1']
      · change (q : WithLp 2 (L2C × L2C)).snd = toL2CLM φ₂
        rw [← hpq, h2']
    have hT₀ : T₀ ⟨sigmaXBasisEquiv.symm (p : WithLp 2 (L2C × L2C)),
        (LinearPMap.mem_unitaryConj_domain_iff).mp p.2⟩ =
        coreToHilbert (((lam : ℂ) • coreTensorOp sigmaX (annihilCLM + createCLM)) Φ) := by
      have hsub : (⟨sigmaXBasisEquiv.symm (p : WithLp 2 (L2C × L2C)),
            (LinearPMap.mem_unitaryConj_domain_iff).mp p.2⟩ : T₀.domain) =
          ⟨coreToHilbert Φ, coreToHilbert_mem_schwartzCore Φ⟩ := Subtype.ext hΦ_eq.symm
      rw [hsub]
      exact liftCorePMap_coreToHilbert _ Φ
    have hact : ((lam : ℂ) • coreTensorOp sigmaX (annihilCLM + createCLM)) Φ =
        vPlus ⊗ₜ[ℂ] (SchwartzMap.smulLeftCLM ℂ
          (fun x : ℝ ↦ ((lam * Real.sqrt 2 * x : ℝ) : ℂ)) φ₁) +
          vMinus ⊗ₜ[ℂ] (SchwartzMap.smulLeftCLM ℂ
            (fun x : ℝ ↦ ((-(lam * Real.sqrt 2) * x : ℝ) : ℂ)) φ₂) := by
      simp only [Φ, LinearMap.smul_apply, map_add, coreTensorOp_tmul, sigmaX_vPlus, sigmaX_vMinus,
        TensorProduct.neg_tmul, add_apply, annihilCLM_add_createCLM_apply]
      rw [smul_neg, ← neg_smul, ← Complex.ofReal_neg, ← TensorProduct.tmul_smul,
        ← TensorProduct.tmul_smul, smulLeftCLM_mul_real, smulLeftCLM_mul_real]
      simp only [neg_mul]
    rw [LinearPMap.unitaryConj_apply, hT₀, hact, map_add, map_add, coreToHilbert_tmul,
      coreToHilbert_tmul, sigmaXBasisEquiv_tmul_vPlus, sigmaXBasisEquiv_tmul_vMinus, hq_eq]
    dsimp only [P₀]
    let d1 : (coreLinearMulL2 (lam * Real.sqrt 2)).domain := ⟨toL2CLM φ₁, ⟨φ₁, rfl⟩⟩
    let d2 : (coreLinearMulL2 (-(lam * Real.sqrt 2))).domain := ⟨toL2CLM φ₂, ⟨φ₂, rfl⟩⟩
    rw [prodLinearPMap_apply_toLp d1 d2, coreLinearMulL2_toL2CLM, coreLinearMulL2_toL2CLM]
    apply WithLp.ofLp_injective 2
    refine Prod.ext ?_ ?_ <;> simp
  have hP₀_cl : P₀.closure =
      prodLinearPMap (MeasureTheory.mulRealLp volume fun x : ℝ ↦ lam * Real.sqrt 2 * x)
        (MeasureTheory.mulRealLp volume fun x : ℝ ↦ -(lam * Real.sqrt 2) * x) := by
    have hcl1 : (coreLinearMulL2 (lam * Real.sqrt 2)).IsClosable := by
      refine LinearPMap.isClosable_iff_exists_closed_extension.mpr
        ⟨_, ?_, coreLinearMulL2_le_mulRealLp _⟩
      exact (MeasureTheory.isSelfAdjoint_mulRealLp volume _
        (continuous_const.mul continuous_id).measurable.aemeasurable).isClosed
    have hcl2 : (coreLinearMulL2 (-(lam * Real.sqrt 2))).IsClosable := by
      refine LinearPMap.isClosable_iff_exists_closed_extension.mpr
        ⟨_, ?_, coreLinearMulL2_le_mulRealLp _⟩
      exact (MeasureTheory.isSelfAdjoint_mulRealLp volume _
        (continuous_const.mul continuous_id).measurable.aemeasurable).isClosed
    rw [closure_prodLinearPMap hcl1 hcl2, closure_coreLinearMulL2, closure_coreLinearMulL2]
  have hcl_conj := congrArg (LinearPMap.unitaryConj sigmaXBasisEquiv.symm)
    ((LinearPMap.closure_unitaryConj sigmaXBasisEquiv T₀).symm.trans
      (by rw [hconj, hP₀_cl]))
  simpa only [LinearPMap.unitaryConj_symm_unitaryConj, ← lamSigmaXMultOp_def] using hcl_conj

theorem coreSigmaX_le_lamSigmaXMultOp (lam : ℝ) :
    liftCorePMap ((lam : ℂ) • coreTensorOp sigmaX (annihilCLM + createCLM)) ≤
      lamSigmaXMultOp lam := by
  rw [← closure_coreSigmaX lam]
  exact LinearPMap.le_closure _

/-! ### 4. Self-Adjoint Quantum Rabi Hamiltonian `HOp` and Unitary Propagator `evolH` -/

theorem norm_boundedSpinOp_sigmaZ (Ψ : SpinBosonH) : ‖boundedSpinOp sigmaZ Ψ‖ = ‖Ψ‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hperp (f g : L2C) : ⟪e₁ ⊗ₜ[ℂ] f, e₂ ⊗ₜ[ℂ] g⟫_ℂ = 0 := by
    rw [TensorProduct.inner_tmul, inner_e₁_e₂, zero_mul]
  set f₁ := (spinBosonProdEquiv Ψ).fst
  set f₂ := (spinBosonProdEquiv Ψ).snd
  conv_lhs => rw [spinBosonH_decomp Ψ]
  conv_rhs => rw [spinBosonH_decomp Ψ]
  simp only [map_add, boundedSpinOp_tmul, sigmaZ_e₁, sigmaZ_e₂, TensorProduct.neg_tmul,
    ← TensorProduct.tmul_neg]
  rw [norm_add_sq (𝕜 := ℂ), norm_add_sq (𝕜 := ℂ), hperp f₁ (-f₂), hperp f₁ f₂]
  simp [TensorProduct.norm_tmul, norm_e₁, norm_e₂]

theorem norm_boundedSpinOp_sigmaZ_le_one : ‖boundedSpinOp sigmaZ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun Ψ ↦ by
    rw [one_mul, norm_boundedSpinOp_sigmaZ]

theorem isSelfAdjoint_boundedSpinOp_sigmaZ : IsSelfAdjoint (boundedSpinOp sigmaZ) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', adjoint_boundedSpinOp, adjoint_sigmaZ]

private theorem isSelfAdjoint_smul_boundedSpinOp_sigmaZ (r : ℝ) :
    IsSelfAdjoint (((r : ℝ) : ℂ) • boundedSpinOp sigmaZ) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  ext Ψ
  apply ext_inner_left ℂ
  intro Ξ
  rw [ContinuousLinearMap.adjoint_inner_right, smul_apply, smul_apply, spinBoson_inner_smul_left,
    spinBoson_inner_smul_right, Complex.conj_ofReal, ← ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.isSelfAdjoint_iff'.mp isSelfAdjoint_boundedSpinOp_sigmaZ]

/-- Self-adjoint realization of the quantum Rabi Hamiltonian `H` on `SpinBosonH`. -/
noncomputable def HOp (lam ω Ω : ℝ) : SpinBosonH →ₗ.[ℂ] SpinBosonH :=
  if ω = 0 then
    (lamSigmaXMultOp lam).addBounded (((Ω / 2 : ℝ) : ℂ) • boundedSpinOp sigmaZ)
  else
    (H0Op ω).addBounded ((((Ω - ω) / 2 : ℝ) : ℂ) • boundedSpinOp sigmaZ) + lamSigmaXMultOp lam

theorem HOp_def (lam ω Ω : ℝ) :
    HOp lam ω Ω = if ω = 0 then
      (lamSigmaXMultOp lam).addBounded (((Ω / 2 : ℝ) : ℂ) • boundedSpinOp sigmaZ)
    else
      (H0Op ω).addBounded ((((Ω - ω) / 2 : ℝ) : ℂ) • boundedSpinOp sigmaZ) +
        lamSigmaXMultOp lam := by rfl

theorem HOp_zero_freq (lam Ω : ℝ) :
    HOp lam 0 Ω =
      (lamSigmaXMultOp lam).addBounded (((Ω / 2 : ℝ) : ℂ) • boundedSpinOp sigmaZ) := by
  rw [HOp_def]; exact ite_eq_left_iff.mpr fun h ↦ (h rfl).elim

theorem HOp_of_ne_zero {lam ω Ω : ℝ} (hω : ω ≠ 0) :
    HOp lam ω Ω =
      (H0Op ω).addBounded ((((Ω - ω) / 2 : ℝ) : ℂ) • boundedSpinOp sigmaZ) +
        lamSigmaXMultOp lam := by
  rw [HOp_def]; exact ite_eq_right_iff.mpr fun h ↦ (hω h).elim

/-- Kato–Rellich relative boundedness of `λ σ_x ⊗ (a + a†)` with respect to `H₀` (`ω ≠ 0`),
with relative bound `1 / 2 < 1`. -/
theorem lamSigmaXMultOp_isRelativelyBounded_H0Op (lam : ℝ) {ω : ℝ} (hω : ω ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ (lamSigmaXMultOp lam).IsRelativelyBounded (H0Op ω) C (1 / 2) := by
  obtain ⟨C, hC, hcore⟩ := core_posSpin_relative_bound lam ω hω
  refine ⟨C, hC, ?_⟩
  let T₀ := liftCorePMap (H0Core ω)
  let V₀ := liftCorePMap ((lam : ℂ) • coreTensorOp sigmaX (annihilCLM + createCLM))
  let V := lamSigmaXMultOp lam
  have hVcl : V.IsClosed := (isSelfAdjoint_lamSigmaXMultOp lam).isClosed
  have hV₀V : V₀ ≤ V := coreSigmaX_le_lamSigmaXMultOp lam
  have hT₀cl : T₀.IsClosable :=
    LinearPMap.isClosable_iff_exists_closed_extension.mpr
      ⟨H0Op ω, (isSelfAdjoint_H0Op ω).isClosed, core_le_H0Op ω⟩
  have hkey : ∀ Ψ : (H0Op ω).domain, ∃ hΨ : (Ψ : SpinBosonH) ∈ V.domain,
      ‖V ⟨(Ψ : SpinBosonH), hΨ⟩‖ ≤ C * ‖(Ψ : SpinBosonH)‖ + (1 / 2 : ℝ) * ‖H0Op ω Ψ‖ := by
    intro Ψ
    have hmem : ((Ψ : SpinBosonH), H0Op ω Ψ) ∈ _root_.closure (T₀.graph : Set _) := by
      rw [← Submodule.topologicalClosure_coe, hT₀cl.graph_closure_eq_closure_graph,
        show T₀.closure = H0Op ω from closure_liftCorePMap_H0Core ω, SetLike.mem_coe]
      exact (H0Op ω).mem_graph Ψ
    obtain ⟨p, hp_mem, hp_tend⟩ := mem_closure_iff_seq_limit.mp hmem
    have hΦ : ∀ n : ℕ, ∃ Φ : SpinBosonCore,
        p n = (coreToHilbert Φ, coreToHilbert (H0Core ω Φ)) := fun n ↦ by
      obtain ⟨x, hx1, hx2⟩ := T₀.mem_graph_iff.mp (hp_mem n)
      obtain ⟨Φ, hΦ⟩ := (mem_schwartzCore_iff (x : SpinBosonH)).mp x.2
      have hx : x = ⟨coreToHilbert Φ, coreToHilbert_mem_schwartzCore Φ⟩ := Subtype.ext hΦ.symm
      refine ⟨Φ, Prod.ext (hx1.symm.trans hΦ.symm) ?_⟩
      rw [← hx2, hx, liftCorePMap_coreToHilbert]
    choose Φ hΦ using hΦ
    let x : ℕ → SpinBosonH := fun n ↦ coreToHilbert (Φ n)
    let y : ℕ → SpinBosonH := fun n ↦ coreToHilbert (H0Core ω (Φ n))
    let v : ℕ → SpinBosonH := fun n ↦
      (lam : ℂ) • coreToHilbert (coreTensorOp sigmaX (annihilCLM + createCLM) (Φ n))
    have hx_tend : Tendsto x atTop (𝓝 (Ψ : SpinBosonH)) :=
      (continuous_fst.continuousAt.tendsto.comp hp_tend).congr fun n ↦ by simp [x, hΦ]
    have hy_tend : Tendsto y atTop (𝓝 (H0Op ω Ψ)) :=
      (continuous_snd.continuousAt.tendsto.comp hp_tend).congr fun n ↦ by simp [y, hΦ]
    have hv_diff : ∀ m n : ℕ, ‖v m - v n‖ ≤ C * ‖x m - x n‖ + (1 / 2 : ℝ) * ‖y m - y n‖ := by
      intro m n
      have hdiff := hcore (Φ m - Φ n)
      have hv_eq : v m - v n =
          (lam : ℂ) • coreToHilbert (coreTensorOp sigmaX (annihilCLM + createCLM) (Φ m - Φ n)) := by
        simp only [v, map_sub, smul_sub]
      have hx_eq : x m - x n = coreToHilbert (Φ m - Φ n) := by simp only [x, map_sub]
      have hy_eq : y m - y n = coreToHilbert (H0Core ω (Φ m - Φ n)) := by
        simp only [y, map_sub]
      simpa only [← hv_eq, ← hx_eq, ← hy_eq] using hdiff
    have hv_cauchy : CauchySeq v := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have hC1 : 0 < C + 1 := by linarith
      obtain ⟨N₁, hN₁⟩ :=
        Metric.cauchySeq_iff.mp hx_tend.cauchySeq (ε / (2 * (C + 1))) (by positivity)
      obtain ⟨N₂, hN₂⟩ := Metric.cauchySeq_iff.mp hy_tend.cauchySeq ε hε
      refine ⟨max N₁ N₂, fun m hm n hn ↦ ?_⟩
      have hm1 := hN₁ m (le_trans (le_max_left _ _) hm) n (le_trans (le_max_left _ _) hn)
      have hm2 := hN₂ m (le_trans (le_max_right _ _) hm) n (le_trans (le_max_right _ _) hn)
      rw [dist_eq_norm] at hm1 hm2 ⊢
      have h1 : C * ‖x m - x n‖ < ε / 2 := by
        calc C * ‖x m - x n‖ ≤ C * (ε / (2 * (C + 1))) := mul_le_mul_of_nonneg_left hm1.le hC
          _ < (C + 1) * (ε / (2 * (C + 1))) := by
              nlinarith [show 0 < ε / (2 * (C + 1)) by positivity]
          _ = ε / 2 := by field_simp [hC1.ne']
      calc ‖v m - v n‖ ≤ C * ‖x m - x n‖ + (1 / 2 : ℝ) * ‖y m - y n‖ := hv_diff m n
        _ < ε / 2 + (1 / 2 : ℝ) * ε := by linarith [h1, hm2]
        _ = ε := by ring
    obtain ⟨w, hw_tend⟩ := cauchySeq_tendsto_of_complete hv_cauchy
    have hmem_V : ((Ψ : SpinBosonH), w) ∈ (V.graph : Set (SpinBosonH × SpinBosonH)) := by
      refine hVcl.mem_of_tendsto (hx_tend.prodMk_nhds hw_tend) (Eventually.of_forall fun n ↦ ?_)
      rw [SetLike.mem_coe, V.mem_graph_iff]
      have hV_eq : V ⟨x n, hV₀V.1 (coreToHilbert_mem_schwartzCore (Φ n))⟩ = v n := by
        have h1 : V ⟨x n, hV₀V.1 (coreToHilbert_mem_schwartzCore (Φ n))⟩ =
            V₀ ⟨x n, coreToHilbert_mem_schwartzCore (Φ n)⟩ :=
          (hV₀V.2 (x := ⟨x n, coreToHilbert_mem_schwartzCore (Φ n)⟩)
            (y := ⟨x n, hV₀V.1 (coreToHilbert_mem_schwartzCore (Φ n))⟩) rfl).symm
        rw [h1]
        change V₀ ⟨coreToHilbert (Φ n), coreToHilbert_mem_schwartzCore (Φ n)⟩ = _
        rw [liftCorePMap_coreToHilbert]
        simp only [v, LinearMap.smul_apply, map_smul]
      exact ⟨⟨x n, hV₀V.1 (coreToHilbert_mem_schwartzCore (Φ n))⟩, rfl, hV_eq⟩
    obtain ⟨u, hu1, hu2⟩ := V.mem_graph_iff.mp hmem_V
    have hu1' : (u : SpinBosonH) = (Ψ : SpinBosonH) := hu1
    have hΨ_mem : (Ψ : SpinBosonH) ∈ V.domain := by rw [← hu1']; exact u.2
    have hu_eq : V ⟨(Ψ : SpinBosonH), hΨ_mem⟩ = w := by
      calc V ⟨(Ψ : SpinBosonH), hΨ_mem⟩ = V u := congrArg V (Subtype.ext hu1'.symm)
        _ = w := hu2
    refine ⟨hΨ_mem, ?_⟩
    rw [hu_eq]
    have hnorm_v : ∀ n : ℕ, ‖v n‖ ≤ C * ‖x n‖ + (1 / 2 : ℝ) * ‖y n‖ := fun n ↦ by
      simpa only [v, x, y] using hcore (Φ n)
    exact le_of_tendsto_of_tendsto' hw_tend.norm
      ((hx_tend.norm.const_mul C).add (hy_tend.norm.const_mul (1 / 2 : ℝ))) hnorm_v
  exact ⟨fun Ψ hΨ ↦ (hkey ⟨Ψ, hΨ⟩).1, fun Ψ ↦ (hkey Ψ).2⟩

/-- Self-adjointness of the quantum Rabi Hamiltonian `HOp lam ω Ω` for all `λ, ω, Ω ∈ ℝ`. -/
theorem isSelfAdjoint_HOp (lam ω Ω : ℝ) : IsSelfAdjoint (HOp lam ω Ω) := by
  by_cases hω : ω = 0
  · subst hω
    rw [HOp_zero_freq]
    exact LinearPMap.isSelfAdjoint_addBounded (isSelfAdjoint_lamSigmaXMultOp lam)
      (isSelfAdjoint_smul_boundedSpinOp_sigmaZ (Ω / 2))
  · rw [HOp_of_ne_zero hω]
    let Z : SpinBosonH →L[ℂ] SpinBosonH := (((Ω - ω) / 2 : ℝ) : ℂ) • boundedSpinOp sigmaZ
    let A := (H0Op ω).addBounded Z
    have hA_sa : IsSelfAdjoint A :=
      LinearPMap.isSelfAdjoint_addBounded (isSelfAdjoint_H0Op ω)
        (isSelfAdjoint_smul_boundedSpinOp_sigmaZ ((Ω - ω) / 2))
    obtain ⟨C, -, hrel⟩ := lamSigmaXMultOp_isRelativelyBounded_H0Op lam hω
    have hVA : (lamSigmaXMultOp lam).IsRelativelyBounded A (C + (1 / 2 : ℝ) * ‖Z‖) (1 / 2) := by
      have hdom : A.domain ≤ (lamSigmaXMultOp lam).domain := fun x hx ↦
        hrel.1 ((LinearPMap.addBounded_domain (H0Op ω) Z) ▸ hx)
      refine ⟨hdom, fun x ↦ ?_⟩
      have hx0 : (x : SpinBosonH) ∈ (H0Op ω).domain :=
        (LinearPMap.addBounded_domain (H0Op ω) Z) ▸ x.2
      have hH0 : H0Op ω ⟨(x : SpinBosonH), hx0⟩ = A x - Z (x : SpinBosonH) := by
        have hAeq : A x = H0Op ω ⟨(x : SpinBosonH), hx0⟩ + Z (x : SpinBosonH) :=
          LinearPMap.addBounded_apply (H0Op ω) Z x
        rw [hAeq]; abel
      have hZ_norm : ‖Z (x : SpinBosonH)‖ ≤ ‖Z‖ * ‖(x : SpinBosonH)‖ := Z.le_opNorm _
      have hsub := norm_sub_le (A x) (Z (x : SpinBosonH))
      have hH0_norm : ‖H0Op ω ⟨(x : SpinBosonH), hx0⟩‖ ≤ ‖A x‖ + ‖Z‖ * ‖(x : SpinBosonH)‖ := by
        rw [hH0]; linarith only [hsub, hZ_norm]
      have hV_eq : lamSigmaXMultOp lam ⟨(x : SpinBosonH), hdom x.2⟩ =
          lamSigmaXMultOp lam ⟨(x : SpinBosonH), hrel.1 hx0⟩ := rfl
      have hV_norm : ‖lamSigmaXMultOp lam ⟨(x : SpinBosonH), hdom x.2⟩‖ ≤
          C * ‖(x : SpinBosonH)‖ + (1 / 2 : ℝ) * ‖H0Op ω ⟨(x : SpinBosonH), hx0⟩‖ := by
        rw [hV_eq]; exact hrel.2 ⟨(x : SpinBosonH), hx0⟩
      calc ‖lamSigmaXMultOp lam ⟨(x : SpinBosonH), hdom x.2⟩‖
          ≤ C * ‖(x : SpinBosonH)‖ + (1 / 2 : ℝ) * ‖H0Op ω ⟨(x : SpinBosonH), hx0⟩‖ := hV_norm
        _ ≤ C * ‖(x : SpinBosonH)‖ + (1 / 2 : ℝ) * (‖A x‖ + ‖Z‖ * ‖(x : SpinBosonH)‖) := by
            gcongr
        _ = (C + (1 / 2 : ℝ) * ‖Z‖) * ‖(x : SpinBosonH)‖ + (1 / 2 : ℝ) * ‖A x‖ := by ring
    exact hA_sa.add_of_isRelativelyBounded (isSelfAdjoint_lamSigmaXMultOp lam).isFormalAdjoint hVA
      (by norm_num)

/-- For `ω ≠ 0`, the domain of `HOp lam ω Ω` equals `numberOp.domain`. -/
theorem HOp_domain_of_ne_zero {lam ω Ω : ℝ} (hω : ω ≠ 0) :
    (HOp lam ω Ω).domain = numberOp.domain := by
  rw [HOp_of_ne_zero hω, LinearPMap.add_domain, LinearPMap.addBounded_domain]
  obtain ⟨_, _, hrel⟩ := lamSigmaXMultOp_isRelativelyBounded_H0Op lam hω
  rw [inf_eq_left.mpr hrel.1, H0Op_domain_of_ne_zero hω]

/-- `liftCorePMap (HCore lam ω Ω) ≤ HOp lam ω Ω` for all `λ, ω, Ω ∈ ℝ`. -/
theorem core_le_HOp (lam ω Ω : ℝ) : liftCorePMap (HCore lam ω Ω) ≤ HOp lam ω Ω := by
  have hmem : ∀ Φ : SpinBosonCore, coreToHilbert Φ ∈ (HOp lam ω Ω).domain := by
    intro Φ
    by_cases hω : ω = 0
    · rw [hω, HOp_zero_freq, LinearPMap.addBounded_domain]
      exact (coreSigmaX_le_lamSigmaXMultOp lam).1 (coreToHilbert_mem_schwartzCore Φ)
    · rw [HOp_domain_of_ne_zero hω, ← H0Op_domain_of_ne_zero hω]
      exact (core_le_H0Op ω).1 (coreToHilbert_mem_schwartzCore Φ)
  have hdom : (liftCorePMap (HCore lam ω Ω)).domain ≤ (HOp lam ω Ω).domain := by
    rintro _ ⟨Φ, rfl⟩; exact hmem Φ
  refine ⟨hdom, fun x y hxy ↦ ?_⟩
  obtain ⟨Φ, hΦ⟩ := (mem_schwartzCore_iff (x : SpinBosonH)).mp x.2
  have hx : x = ⟨coreToHilbert Φ, coreToHilbert_mem_schwartzCore Φ⟩ := Subtype.ext hΦ.symm
  have hy : y = ⟨coreToHilbert Φ, hmem Φ⟩ := Subtype.ext (hxy.symm.trans hΦ.symm)
  rw [hx, hy, liftCorePMap_coreToHilbert]
  have hZ : ∀ r : ℝ,
      (((r : ℝ) : ℂ) • boundedSpinOp sigmaZ) (coreToHilbert Φ) =
        coreToHilbert (((r : ℝ) : ℂ) • coreTensorOp sigmaZ (.id ℂ _) Φ) := fun r ↦ by
    rw [smul_apply, boundedSpinOp_coreToHilbert, map_smul]
  have hV_mem : coreToHilbert Φ ∈ (lamSigmaXMultOp lam).domain :=
    (coreSigmaX_le_lamSigmaXMultOp lam).1 (coreToHilbert_mem_schwartzCore Φ)
  have hV : lamSigmaXMultOp lam ⟨coreToHilbert Φ, hV_mem⟩ =
      coreToHilbert ((lam : ℂ) • coreTensorOp sigmaX (annihilCLM + createCLM) Φ) := by
    have h1 := (coreSigmaX_le_lamSigmaXMultOp lam).2
      (x := ⟨coreToHilbert Φ, coreToHilbert_mem_schwartzCore Φ⟩)
      (y := ⟨coreToHilbert Φ, hV_mem⟩) rfl
    rw [← h1, liftCorePMap_coreToHilbert, LinearMap.smul_apply]
  by_cases hω : ω = 0
  · subst hω
    have hmem0 : coreToHilbert Φ ∈
        ((lamSigmaXMultOp lam).addBounded (((Ω / 2 : ℝ) : ℂ) • boundedSpinOp sigmaZ)).domain := by
      rw [LinearPMap.addBounded_domain]; exact hV_mem
    have hcongr := LinearPMap.congr_fun (HOp_zero_freq lam Ω) (hmem Φ) hmem0
    rw [LinearPMap.addBounded_apply] at hcongr
    have hV' : lamSigmaXMultOp lam ⟨coreToHilbert Φ, _⟩ =
        lamSigmaXMultOp lam ⟨coreToHilbert Φ, hV_mem⟩ := rfl
    rw [hcongr, hV', hV, hZ, ← map_add, HCore_def]
    congr 1; simp only [LinearMap.add_apply, LinearMap.smul_apply]; push_cast; module
  · have hH0_mem : coreToHilbert Φ ∈ (H0Op ω).domain :=
      (core_le_H0Op ω).1 (coreToHilbert_mem_schwartzCore Φ)
    have hmemω : coreToHilbert Φ ∈
        ((H0Op ω).addBounded ((((Ω - ω) / 2 : ℝ) : ℂ) • boundedSpinOp sigmaZ) +
          lamSigmaXMultOp lam).domain := by
      rw [LinearPMap.add_domain, LinearPMap.addBounded_domain]; exact ⟨hH0_mem, hV_mem⟩
    have hcongr := LinearPMap.congr_fun (HOp_of_ne_zero hω) (hmem Φ) hmemω
    rw [LinearPMap.add_apply, LinearPMap.addBounded_apply] at hcongr
    have hH0 : H0Op ω ⟨coreToHilbert Φ, hH0_mem⟩ = coreToHilbert (H0Core ω Φ) := by
      have h1 := (core_le_H0Op ω).2
        (x := ⟨coreToHilbert Φ, coreToHilbert_mem_schwartzCore Φ⟩)
        (y := ⟨coreToHilbert Φ, hH0_mem⟩) rfl
      rw [← h1, liftCorePMap_coreToHilbert]
    have hH0' : H0Op ω ⟨coreToHilbert Φ, _⟩ = H0Op ω ⟨coreToHilbert Φ, hH0_mem⟩ := rfl
    have hV' : lamSigmaXMultOp lam ⟨coreToHilbert Φ, _⟩ =
        lamSigmaXMultOp lam ⟨coreToHilbert Φ, hV_mem⟩ := rfl
    rw [hcongr, hH0', hH0, hV', hV, hZ, ← map_add, ← map_add, HCore_def, H0Core_def]
    congr 1; simp only [LinearMap.add_apply, LinearMap.smul_apply]; push_cast; module

/-- Essential self-adjointness of `H` on `SpinBosonCore`: `(liftCorePMap (HCore lam ω Ω)).closure
= HOp lam ω Ω` for all `λ, ω, Ω ∈ ℝ`. -/
theorem closure_liftCorePMap_HCore (lam ω Ω : ℝ) :
    (liftCorePMap (HCore lam ω Ω)).closure = HOp lam ω Ω := by
  let T := liftCorePMap (HCore lam ω Ω)
  have hle : T ≤ HOp lam ω Ω := core_le_HOp lam ω Ω
  have hsa : IsSelfAdjoint (HOp lam ω Ω) := isSelfAdjoint_HOp lam ω Ω
  have hTcl : T.IsClosable :=
    LinearPMap.isClosable_iff_exists_closed_extension.mpr ⟨HOp lam ω Ω, hsa.isClosed, hle⟩
  have hTc_le : T.closure ≤ HOp lam ω Ω := by
    simpa only [hsa.isClosed.closure_eq] using hsa.isClosed.isClosable.closure_mono hle
  by_cases hω : ω = 0
  · subst hω
    let V₀ := liftCorePMap ((lam : ℂ) • coreTensorOp sigmaX (annihilCLM + createCLM))
    let Z : SpinBosonH →L[ℂ] SpinBosonH := ((Ω / 2 : ℝ) : ℂ) • boundedSpinOp sigmaZ
    have hT_eq : T = V₀ + Z.toPMap ⊤ := by
      have hdom : T.domain = (V₀ + Z.toPMap ⊤).domain := by
        rw [LinearPMap.add_domain, LinearMap.toPMap_domain, inf_top_eq]; rfl
      refine LinearPMap.eq_of_le_of_domain_eq ⟨hdom.le, fun x y hxy ↦ ?_⟩ hdom
      obtain ⟨Φ, hΦ⟩ := (mem_schwartzCore_iff (x : SpinBosonH)).mp x.2
      have hx : x = ⟨coreToHilbert Φ, coreToHilbert_mem_schwartzCore Φ⟩ := Subtype.ext hΦ.symm
      have hy : y = ⟨coreToHilbert Φ, hdom ▸ coreToHilbert_mem_schwartzCore Φ⟩ :=
        Subtype.ext (hxy.symm.trans hΦ.symm)
      rw [hx, hy, liftCorePMap_coreToHilbert, LinearPMap.add_apply]
      change coreToHilbert (HCore lam 0 Ω Φ) =
        V₀ ⟨coreToHilbert Φ, coreToHilbert_mem_schwartzCore Φ⟩ + Z (coreToHilbert Φ)
      rw [liftCorePMap_coreToHilbert]
      have hZ : Z (coreToHilbert Φ) =
          coreToHilbert (((Ω / 2 : ℝ) : ℂ) • coreTensorOp sigmaZ (.id ℂ _) Φ) := by
        dsimp only [Z]; rw [smul_apply, boundedSpinOp_coreToHilbert, map_smul]
      rw [hZ, ← map_add, HCore_def]; simp [add_comm]
    change T.closure = _
    rw [hT_eq, LinearPMap.closure_add_toPMap_top, closure_coreSigmaX,
      LinearPMap.add_toPMap_top_eq_vadd, ← LinearPMap.addBounded_eq_vadd, ← HOp_zero_freq]
  · refine le_antisymm hTc_le ?_
    let T₀ := liftCorePMap (H0Core ω)
    let Z : SpinBosonH →L[ℂ] SpinBosonH := (((Ω - ω) / 2 : ℝ) : ℂ) • boundedSpinOp sigmaZ
    obtain ⟨C, _, hrel⟩ := lamSigmaXMultOp_isRelativelyBounded_H0Op lam hω
    have hT₀cl : T₀.IsClosable :=
      LinearPMap.isClosable_iff_exists_closed_extension.mpr
        ⟨H0Op ω, (isSelfAdjoint_H0Op ω).isClosed, core_le_H0Op ω⟩
    have hgraph_sub : ∀ Ψ : (HOp lam ω Ω).domain,
        ((Ψ : SpinBosonH), HOp lam ω Ω Ψ) ∈ (T.closure.graph : Set _) := by
      intro Ψ
      have hΨ0 : (Ψ : SpinBosonH) ∈ (H0Op ω).domain := by
        rw [H0Op_domain_of_ne_zero hω, ← HOp_domain_of_ne_zero hω]; exact Ψ.2
      have hmem : ((Ψ : SpinBosonH), H0Op ω ⟨(Ψ : SpinBosonH), hΨ0⟩) ∈
          _root_.closure (T₀.graph : Set _) := by
        rw [← Submodule.topologicalClosure_coe, hT₀cl.graph_closure_eq_closure_graph,
          show T₀.closure = H0Op ω from closure_liftCorePMap_H0Core ω, SetLike.mem_coe]
        exact (H0Op ω).mem_graph ⟨(Ψ : SpinBosonH), hΨ0⟩
      obtain ⟨p, hp_mem, hp_tend⟩ := mem_closure_iff_seq_limit.mp hmem
      have hΦ : ∀ n : ℕ, ∃ Φ : SpinBosonCore,
          p n = (coreToHilbert Φ, coreToHilbert (H0Core ω Φ)) := fun n ↦ by
        obtain ⟨x, hx1, hx2⟩ := T₀.mem_graph_iff.mp (hp_mem n)
        obtain ⟨Φ, hΦ⟩ := (mem_schwartzCore_iff (x : SpinBosonH)).mp x.2
        have hx : x = ⟨coreToHilbert Φ, coreToHilbert_mem_schwartzCore Φ⟩ := Subtype.ext hΦ.symm
        refine ⟨Φ, Prod.ext (hx1.symm.trans hΦ.symm) ?_⟩
        rw [← hx2, hx, liftCorePMap_coreToHilbert]
      choose Φ hΦ using hΦ
      let x : ℕ → SpinBosonH := fun n ↦ coreToHilbert (Φ n)
      let y₀ : ℕ → SpinBosonH := fun n ↦ coreToHilbert (H0Core ω (Φ n))
      have hx_tend : Tendsto x atTop (𝓝 (Ψ : SpinBosonH)) :=
        (continuous_fst.continuousAt.tendsto.comp hp_tend).congr fun n ↦ by simp [x, hΦ]
      have hy₀_tend : Tendsto y₀ atTop (𝓝 (H0Op ω ⟨(Ψ : SpinBosonH), hΨ0⟩)) :=
        (continuous_snd.continuousAt.tendsto.comp hp_tend).congr fun n ↦ by simp [y₀, hΦ]
      have hx_mem_H : ∀ n : ℕ, x n ∈ (HOp lam ω Ω).domain := fun n ↦
        hle.1 (coreToHilbert_mem_schwartzCore (Φ n))
      have hx_mem_H0 : ∀ n : ℕ, x n ∈ (H0Op ω).domain := fun n ↦
        (core_le_H0Op ω).1 (coreToHilbert_mem_schwartzCore (Φ n))
      have hx_mem_V : ∀ n : ℕ, x n ∈ (lamSigmaXMultOp lam).domain := fun n ↦
        (coreSigmaX_le_lamSigmaXMultOp lam).1 (coreToHilbert_mem_schwartzCore (Φ n))
      have hΨ_mem_V : (Ψ : SpinBosonH) ∈ (lamSigmaXMultOp lam).domain := hrel.1 hΨ0
      have hH_tend : Tendsto (fun n : ℕ ↦ HOp lam ω Ω ⟨x n, hx_mem_H n⟩) atTop
          (𝓝 (HOp lam ω Ω Ψ)) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        have h1 : Tendsto (fun n ↦ ‖x n - (Ψ : SpinBosonH)‖) atTop (𝓝 0) := by
          simpa [sub_self, norm_zero] using
            (hx_tend.sub (tendsto_const_nhds (x := (Ψ : SpinBosonH)))).norm
        have h2 : Tendsto (fun n ↦ ‖y₀ n - H0Op ω ⟨(Ψ : SpinBosonH), hΨ0⟩‖) atTop (𝓝 0) := by
          simpa [sub_self, norm_zero] using
            (hy₀_tend.sub (tendsto_const_nhds (x := H0Op ω ⟨(Ψ : SpinBosonH), hΨ0⟩))).norm
        have hcomb : Tendsto (fun n ↦ (C + ‖Z‖) * ‖x n - (Ψ : SpinBosonH)‖ +
            (3 / 2 : ℝ) * ‖y₀ n - H0Op ω ⟨(Ψ : SpinBosonH), hΨ0⟩‖) atTop (𝓝 0) := by
          simpa using (h1.const_mul (C + ‖Z‖)).add (h2.const_mul (3 / 2 : ℝ))
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hcomb ε hε
        refine ⟨N, fun n hn ↦ ?_⟩
        rw [dist_eq_norm]
        have hs1 : HOp lam ω Ω ⟨x n, hx_mem_H n⟩ =
            H0Op ω ⟨x n, hx_mem_H0 n⟩ + Z (x n) + lamSigmaXMultOp lam ⟨x n, hx_mem_V n⟩ := by
          have hmemn : x n ∈ ((H0Op ω).addBounded Z + lamSigmaXMultOp lam).domain := by
            rw [LinearPMap.add_domain, LinearPMap.addBounded_domain]
            exact ⟨hx_mem_H0 n, hx_mem_V n⟩
          have hc := LinearPMap.congr_fun (HOp_of_ne_zero hω) (hx_mem_H n) hmemn
          rwa [LinearPMap.add_apply, LinearPMap.addBounded_apply] at hc
        have hs2 : HOp lam ω Ω Ψ =
            H0Op ω ⟨(Ψ : SpinBosonH), hΨ0⟩ + Z (Ψ : SpinBosonH) +
              lamSigmaXMultOp lam ⟨(Ψ : SpinBosonH), hΨ_mem_V⟩ := by
          have hmemp : (Ψ : SpinBosonH) ∈
              ((H0Op ω).addBounded Z + lamSigmaXMultOp lam).domain := by
            rw [LinearPMap.add_domain, LinearPMap.addBounded_domain]; exact ⟨hΨ0, hΨ_mem_V⟩
          have hc := LinearPMap.congr_fun (HOp_of_ne_zero hω) Ψ.2 hmemp
          rwa [LinearPMap.add_apply, LinearPMap.addBounded_apply] at hc
        have hy₀_eq : y₀ n = H0Op ω ⟨x n, hx_mem_H0 n⟩ := by
          have h1 := (core_le_H0Op ω).2
            (x := ⟨x n, coreToHilbert_mem_schwartzCore (Φ n)⟩)
            (y := ⟨x n, hx_mem_H0 n⟩) rfl
          rw [← h1, liftCorePMap_coreToHilbert]
        have hsub_H : HOp lam ω Ω ⟨x n, hx_mem_H n⟩ - HOp lam ω Ω Ψ =
            (y₀ n - H0Op ω ⟨(Ψ : SpinBosonH), hΨ0⟩) + Z (x n - (Ψ : SpinBosonH)) +
              (lamSigmaXMultOp lam ⟨x n, hx_mem_V n⟩ -
                lamSigmaXMultOp lam ⟨(Ψ : SpinBosonH), hΨ_mem_V⟩) := by
          rw [hs1, hs2, hy₀_eq, map_sub]; abel
        have hV_diff : ‖lamSigmaXMultOp lam ⟨x n, hx_mem_V n⟩ -
            lamSigmaXMultOp lam ⟨(Ψ : SpinBosonH), hΨ_mem_V⟩‖ ≤
            C * ‖x n - (Ψ : SpinBosonH)‖ +
              (1 / 2 : ℝ) * ‖y₀ n - H0Op ω ⟨(Ψ : SpinBosonH), hΨ0⟩‖ := by
          let d₀ : (H0Op ω).domain := ⟨x n, hx_mem_H0 n⟩ - ⟨(Ψ : SpinBosonH), hΨ0⟩
          have hVeq : (⟨x n, hx_mem_V n⟩ - ⟨(Ψ : SpinBosonH), hΨ_mem_V⟩ :
              (lamSigmaXMultOp lam).domain) = ⟨(d₀ : SpinBosonH), hrel.1 d₀.2⟩ :=
            Subtype.ext rfl
          have hVsub : lamSigmaXMultOp lam ⟨x n, hx_mem_V n⟩ -
              lamSigmaXMultOp lam ⟨(Ψ : SpinBosonH), hΨ_mem_V⟩ =
              lamSigmaXMultOp lam ⟨(d₀ : SpinBosonH), hrel.1 d₀.2⟩ := by
            rw [← (lamSigmaXMultOp lam).map_sub, hVeq]
          have hH0sub : y₀ n - H0Op ω ⟨(Ψ : SpinBosonH), hΨ0⟩ = H0Op ω d₀ := by
            rw [hy₀_eq, ← (H0Op ω).map_sub]
          rw [hVsub, hH0sub]
          exact hrel.2 d₀
        have hZ_norm : ‖Z (x n - (Ψ : SpinBosonH))‖ ≤ ‖Z‖ * ‖x n - (Ψ : SpinBosonH)‖ :=
          Z.le_opNorm _
        have hbound : ‖HOp lam ω Ω ⟨x n, hx_mem_H n⟩ - HOp lam ω Ω Ψ‖ ≤
            (C + ‖Z‖) * ‖x n - (Ψ : SpinBosonH)‖ +
              (3 / 2 : ℝ) * ‖y₀ n - H0Op ω ⟨(Ψ : SpinBosonH), hΨ0⟩‖ := by
          calc ‖HOp lam ω Ω ⟨x n, hx_mem_H n⟩ - HOp lam ω Ω Ψ‖
              ≤ ‖y₀ n - H0Op ω ⟨(Ψ : SpinBosonH), hΨ0⟩ + Z (x n - (Ψ : SpinBosonH))‖ +
                  ‖lamSigmaXMultOp lam ⟨x n, hx_mem_V n⟩ -
                    lamSigmaXMultOp lam ⟨(Ψ : SpinBosonH), hΨ_mem_V⟩‖ := by
                  rw [hsub_H]; exact norm_add_le _ _
            _ ≤ (‖y₀ n - H0Op ω ⟨(Ψ : SpinBosonH), hΨ0⟩‖ + ‖Z (x n - (Ψ : SpinBosonH))‖) +
                  ‖lamSigmaXMultOp lam ⟨x n, hx_mem_V n⟩ -
                    lamSigmaXMultOp lam ⟨(Ψ : SpinBosonH), hΨ_mem_V⟩‖ := by
                  gcongr; exact norm_add_le _ _
            _ ≤ ‖y₀ n - H0Op ω ⟨(Ψ : SpinBosonH), hΨ0⟩‖ + ‖Z‖ * ‖x n - (Ψ : SpinBosonH)‖ +
                  (C * ‖x n - (Ψ : SpinBosonH)‖ +
                    (1 / 2 : ℝ) * ‖y₀ n - H0Op ω ⟨(Ψ : SpinBosonH), hΨ0⟩‖) := by gcongr
            _ = (C + ‖Z‖) * ‖x n - (Ψ : SpinBosonH)‖ +
                  (3 / 2 : ℝ) * ‖y₀ n - H0Op ω ⟨(Ψ : SpinBosonH), hΨ0⟩‖ := by ring
        refine hbound.trans_lt ?_
        have hNn := hN n hn
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hNn
        exact hNn
      have hsub_cl : ((Ψ : SpinBosonH), HOp lam ω Ω Ψ) ∈ _root_.closure (T.graph : Set _) := by
        refine mem_closure_of_tendsto (hx_tend.prodMk_nhds hH_tend)
          (Eventually.of_forall fun n ↦ ?_)
        rw [SetLike.mem_coe, T.mem_graph_iff]
        refine ⟨⟨x n, coreToHilbert_mem_schwartzCore (Φ n)⟩, rfl, ?_⟩
        exact hle.2 (x := ⟨x n, coreToHilbert_mem_schwartzCore (Φ n)⟩)
          (y := ⟨x n, hx_mem_H n⟩) rfl
      rw [← hTcl.graph_closure_eq_closure_graph, Submodule.topologicalClosure_coe]
      exact hsub_cl
    have hdom : (HOp lam ω Ω).domain ≤ T.closure.domain := fun x hx ↦ by
      obtain ⟨y, hy1, _⟩ := T.closure.mem_graph_iff.mp (hgraph_sub ⟨x, hx⟩)
      dsimp only at hy1; exact hy1 ▸ y.2
    refine ⟨hdom, fun x y hxy ↦ ?_⟩
    obtain ⟨z, hz1, hz2⟩ := T.closure.mem_graph_iff.mp (hgraph_sub x)
    dsimp only at hz1 hz2; rw [← hz2, Subtype.ext (hz1.trans hxy)]

/-- Bounded-perturbation decomposition `H(Ω) = H(0) + (Ω / 2) σ_z ⊗ I` for all `λ, ω, Ω ∈ ℝ`. -/
theorem HOp_eq_addBounded (lam ω Ω : ℝ) :
    HOp lam ω Ω = (HOp lam ω 0).addBounded (((Ω / 2 : ℝ) : ℂ) • boundedSpinOp sigmaZ) := by
  let Z : SpinBosonH →L[ℂ] SpinBosonH := ((Ω / 2 : ℝ) : ℂ) • boundedSpinOp sigmaZ
  change HOp lam ω Ω = (HOp lam ω 0).addBounded Z
  by_cases hω : ω = 0
  · subst hω
    have hdom : (HOp lam 0 Ω).domain = ((HOp lam 0 0).addBounded Z).domain := by
      simp only [Z, HOp_zero_freq, LinearPMap.addBounded_domain]
    refine LinearPMap.eq_of_le_of_domain_eq ⟨hdom.le, fun x y hxy ↦ ?_⟩ hdom
    have hxy' : (x : SpinBosonH) = (y : SpinBosonH) := hxy
    have hxV : (x : SpinBosonH) ∈ (lamSigmaXMultOp lam).domain := by
      simpa only [HOp_zero_freq, LinearPMap.addBounded_domain] using x.2
    have hx0' : (x : SpinBosonH) ∈ (HOp lam 0 0).domain := by
      rw [← LinearPMap.addBounded_domain (HOp lam 0 0) Z]; exact hdom ▸ x.2
    have hy0_mem : (y : SpinBosonH) ∈ (HOp lam 0 0).domain := by
      simpa only [LinearPMap.addBounded_domain] using y.2
    have hL := LinearPMap.congr_fun (HOp_zero_freq lam Ω) x.2
      (by rw [LinearPMap.addBounded_domain]; exact hxV)
    rw [LinearPMap.addBounded_apply] at hL
    have hy0_eq : (⟨(y : SpinBosonH), hy0_mem⟩ : (HOp lam 0 0).domain) =
        ⟨(x : SpinBosonH), hx0'⟩ := Subtype.ext hxy'.symm
    have hR0 := LinearPMap.congr_fun (HOp_zero_freq lam 0) hx0'
      (by rw [LinearPMap.addBounded_domain]; exact hxV)
    rw [LinearPMap.addBounded_apply] at hR0
    rw [LinearPMap.addBounded_apply, hy0_eq, hR0, hL, ← hxy']
    simp only [Z, zero_div, Complex.ofReal_zero, zero_smul, zero_apply, add_zero]
  · have hdom : (HOp lam ω Ω).domain = ((HOp lam ω 0).addBounded Z).domain := by
      rw [LinearPMap.addBounded_domain, HOp_domain_of_ne_zero hω, HOp_domain_of_ne_zero hω]
    refine LinearPMap.eq_of_le_of_domain_eq ⟨hdom.le, fun x y hxy ↦ ?_⟩ hdom
    have hxy' : (x : SpinBosonH) = (y : SpinBosonH) := hxy
    have hx0 : (x : SpinBosonH) ∈ (H0Op ω).domain := by
      rw [H0Op_domain_of_ne_zero hω, ← HOp_domain_of_ne_zero hω]; exact x.2
    obtain ⟨_, _, hrel⟩ := lamSigmaXMultOp_isRelativelyBounded_H0Op lam hω
    have hxV : (x : SpinBosonH) ∈ (lamSigmaXMultOp lam).domain := hrel.1 hx0
    have hmem_add : (x : SpinBosonH) ∈
        ((H0Op ω).addBounded ((((Ω - ω) / 2 : ℝ) : ℂ) • boundedSpinOp sigmaZ) +
          lamSigmaXMultOp lam).domain := by
      rw [LinearPMap.add_domain, LinearPMap.addBounded_domain]; exact ⟨hx0, hxV⟩
    have hmem_add0 : (x : SpinBosonH) ∈
        ((H0Op ω).addBounded ((((0 - ω) / 2 : ℝ) : ℂ) • boundedSpinOp sigmaZ) +
          lamSigmaXMultOp lam).domain := by
      rw [LinearPMap.add_domain, LinearPMap.addBounded_domain]; exact ⟨hx0, hxV⟩
    have hL := LinearPMap.congr_fun (HOp_of_ne_zero hω) x.2 hmem_add
    rw [LinearPMap.add_apply, LinearPMap.addBounded_apply] at hL
    have hx0' : (x : SpinBosonH) ∈ (HOp lam ω 0).domain := by
      rw [← LinearPMap.addBounded_domain (HOp lam ω 0) Z]; exact hdom ▸ x.2
    have hy0_mem : (y : SpinBosonH) ∈ (HOp lam ω 0).domain := by
      simpa only [LinearPMap.addBounded_domain] using y.2
    have hy_eq : (⟨(y : SpinBosonH), hy0_mem⟩ : (HOp lam ω 0).domain) =
        ⟨(x : SpinBosonH), hx0'⟩ := Subtype.ext hxy'.symm
    have hR0 := LinearPMap.congr_fun (HOp_of_ne_zero hω) hx0' hmem_add0
    rw [LinearPMap.add_apply, LinearPMap.addBounded_apply] at hR0
    rw [LinearPMap.addBounded_apply, hy_eq, hR0, hL, ← hxy']
    simp only [Z, smul_apply]; push_cast; module

/-- Strongly continuous unitary group generated by `HOp lam ω Ω` via Stone's theorem. -/
noncomputable def unitaryGroupH (lam ω Ω : ℝ) :
    TauCeti.Semigroups.StronglyContinuousGroup SpinBosonH :=
  TauCeti.ProjValMeasure.pvmUnitaryGroup
    ((HOp lam ω Ω).realSpectralPVM (isSelfAdjoint_HOp lam ω Ω))

theorem unitaryGroupH_def (lam ω Ω : ℝ) :
    unitaryGroupH lam ω Ω =
      TauCeti.ProjValMeasure.pvmUnitaryGroup
        ((HOp lam ω Ω).realSpectralPVM (isSelfAdjoint_HOp lam ω Ω)) := by rfl

theorem isUnitary_unitaryGroupH (lam ω Ω : ℝ) : (unitaryGroupH lam ω Ω).IsUnitary :=
  TauCeti.ProjValMeasure.isUnitary_pvmUnitaryGroup _

/-- Unitary quantum Rabi propagator `e^{-i t H}` on `SpinBosonH`. -/
noncomputable def evolH (lam ω Ω t : ℝ) : SpinBosonH →L[ℂ] SpinBosonH :=
  toUnitaryCLM (unitaryGroupH lam ω Ω) (isUnitary_unitaryGroupH lam ω Ω) (-t)

theorem evolH_def (lam ω Ω t : ℝ) :
    evolH lam ω Ω t =
      toUnitaryCLM (unitaryGroupH lam ω Ω) (isUnitary_unitaryGroupH lam ω Ω) (-t) := by rfl

@[simp] theorem evolH_zero (lam ω Ω : ℝ) :
    evolH lam ω Ω 0 = ContinuousLinearMap.id ℂ SpinBosonH := by
  rw [evolH_def, neg_zero, toUnitaryCLM_zero]

theorem evolH_add (lam ω Ω t₁ t₂ : ℝ) :
    evolH lam ω Ω (t₁ + t₂) = (evolH lam ω Ω t₁).comp (evolH lam ω Ω t₂) := by
  rw [evolH_def, evolH_def, evolH_def, neg_add, toUnitaryCLM_add]

@[simp] theorem evolH_adjoint (lam ω Ω t : ℝ) :
    ContinuousLinearMap.adjoint (evolH lam ω Ω t) = evolH lam ω Ω (-t) := by
  rw [evolH_def, evolH_def, adjoint_toUnitaryCLM]

@[simp] theorem norm_evolH (lam ω Ω t : ℝ) (Ψ : SpinBosonH) : ‖evolH lam ω Ω t Ψ‖ = ‖Ψ‖ :=
  norm_toUnitaryCLM _ _ _ _

@[simp] theorem inner_evolH (lam ω Ω t : ℝ) (Ψ Ξ : SpinBosonH) :
    ⟪evolH lam ω Ω t Ψ, evolH lam ω Ω t Ξ⟫_ℂ = ⟪Ψ, Ξ⟫_ℂ :=
  inner_toUnitaryCLM _ _ _ _ _

private theorem mem_unitaryGroupH_domain_iff (lam ω Ω : ℝ) (Ψ : SpinBosonH) :
    Ψ ∈ (unitaryGroupH lam ω Ω).domain ↔ Ψ ∈ (HOp lam ω Ω).domain := by
  let U := unitaryGroupH lam ω Ω
  have hU := isUnitary_unitaryGroupH lam ω Ω
  have hst : U.stoneGenerator hU = HOp lam ω Ω := by
    simpa only [U, unitaryGroupH_def] using
      LinearPMap.stoneGenerator_pvmUnitaryGroup_realSpectralPVM (isSelfAdjoint_HOp lam ω Ω)
  rw [← hst, U.stoneGenerator_domain hU, U.mem_complexDomain_iff hU]

/-- `evolH lam ω Ω t` preserves the domain of `HOp lam ω Ω`. -/
theorem evolH_mem_domain (lam ω Ω t : ℝ) {Ψ : SpinBosonH} (hΨ : Ψ ∈ (HOp lam ω Ω).domain) :
    evolH lam ω Ω t Ψ ∈ (HOp lam ω Ω).domain := by
  rw [← mem_unitaryGroupH_domain_iff] at hΨ ⊢
  rw [evolH_def, toUnitaryCLM_apply]
  exact (unitaryGroupH lam ω Ω).map_mem_domain ⟨Ψ, hΨ⟩ (-t)

/-- `HOp` commutes with `evolH` on `(HOp lam ω Ω).domain`. -/
theorem HOp_evolH (lam ω Ω t : ℝ) {Ψ : SpinBosonH} (hΨ : Ψ ∈ (HOp lam ω Ω).domain) :
    HOp lam ω Ω ⟨evolH lam ω Ω t Ψ, evolH_mem_domain lam ω Ω t hΨ⟩ =
      evolH lam ω Ω t (HOp lam ω Ω ⟨Ψ, hΨ⟩) := by
  let U := unitaryGroupH lam ω Ω
  have hU := isUnitary_unitaryGroupH lam ω Ω
  have hgen : U.complexGenerator hU = Complex.I • HOp lam ω Ω := by
    simpa only [U, unitaryGroupH_def] using
      LinearPMap.complexGenerator_pvmUnitaryGroup_realSpectralPVM (isSelfAdjoint_HOp lam ω Ω)
  have hΨU : Ψ ∈ U.domain := (mem_unitaryGroupH_domain_iff lam ω Ω Ψ).mpr hΨ
  have hmap := U.generator_map ⟨Ψ, hΨU⟩ (-t)
  have hact (x : (HOp lam ω Ω).domain) (hx : (x : SpinBosonH) ∈ U.domain) :
      U.generator ⟨(x : SpinBosonH), by rw [U.generator_domain]; exact hx⟩ =
        Complex.I • HOp lam ω Ω x := by
    have hcx : (x : SpinBosonH) ∈ (U.complexGenerator hU).domain := by
      rw [U.complexGenerator_domain, U.mem_complexDomain_iff]; exact hx
    have h1 := LinearPMap.congr_fun hgen hcx (by rw [LinearPMap.smul_domain]; exact x.2)
    rw [U.complexGenerator_apply hU ⟨(x : SpinBosonH), hcx⟩] at h1
    rw [h1, LinearPMap.smul_apply]
    congr 2
  have hLHS : Complex.I • HOp lam ω Ω ⟨evolH lam ω Ω t Ψ, evolH_mem_domain lam ω Ω t hΨ⟩ =
      U.generator ⟨U (-t) Ψ, by
        rw [U.generator_domain]; exact U.map_mem_domain ⟨Ψ, hΨU⟩ (-t)⟩ := by
    let x₁ : (HOp lam ω Ω).domain := ⟨evolH lam ω Ω t Ψ, evolH_mem_domain lam ω Ω t hΨ⟩
    have hx₁U : (x₁ : SpinBosonH) ∈ U.domain := by
      change evolH lam ω Ω t Ψ ∈ U.domain
      rw [evolH_def, toUnitaryCLM_apply]
      exact U.map_mem_domain ⟨Ψ, hΨU⟩ (-t)
    have hsub : (⟨(x₁ : SpinBosonH), by rw [U.generator_domain]; exact hx₁U⟩ :
          U.generator.domain) =
        ⟨U (-t) Ψ, by rw [U.generator_domain]; exact U.map_mem_domain ⟨Ψ, hΨU⟩ (-t)⟩ := by
      apply Subtype.ext; change evolH lam ω Ω t Ψ = U (-t) Ψ; rw [evolH_def, toUnitaryCLM_apply]
    rw [← hsub]
    exact (hact x₁ hx₁U).symm
  have hRHS : Complex.I • evolH lam ω Ω t (HOp lam ω Ω ⟨Ψ, hΨ⟩) =
      U (-t) (U.generator ⟨Ψ, by rw [U.generator_domain]; exact hΨU⟩) := by
    rw [hact ⟨Ψ, hΨ⟩ hΨU, evolH_def, toUnitaryCLM_apply, hU.map_smul]
  have hI : Complex.I • HOp lam ω Ω ⟨evolH lam ω Ω t Ψ, evolH_mem_domain lam ω Ω t hΨ⟩ =
      Complex.I • evolH lam ω Ω t (HOp lam ω Ω ⟨Ψ, hΨ⟩) :=
    hLHS.trans (hmap.trans hRHS.symm)
  have h2 := congrArg ((-Complex.I) • ·) hI
  simpa only [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul] using h2

private theorem hasDerivAt_comp_real {f : ℝ → SpinBosonH} {g : ℝ → ℝ} {f' : SpinBosonH}
    {g' t : ℝ} (hf : HasDerivAt f f' (g t)) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s : ℝ ↦ f (g s)) (g' • f') t := by
  simpa [Function.comp_def, ContinuousLinearMap.smulRight_apply] using
    (hf.hasFDerivAt.comp t hg.hasFDerivAt).hasDerivAt

/-- Strong differentiability of the Rabi unitary evolution `t ↦ evolH lam ω Ω t Ψ` on
`(HOp lam ω Ω).domain`. -/
theorem hasDerivAt_evolH (lam ω Ω : ℝ) {Ψ : SpinBosonH} (hΨ : Ψ ∈ (HOp lam ω Ω).domain)
    (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ evolH lam ω Ω s Ψ)
      (-(Complex.I) • HOp lam ω Ω ⟨evolH lam ω Ω t Ψ, evolH_mem_domain lam ω Ω t hΨ⟩) t := by
  let U := unitaryGroupH lam ω Ω
  have hU := isUnitary_unitaryGroupH lam ω Ω
  have hgen : U.complexGenerator hU = Complex.I • HOp lam ω Ω := by
    simpa only [U, unitaryGroupH_def] using
      LinearPMap.complexGenerator_pvmUnitaryGroup_realSpectralPVM (isSelfAdjoint_HOp lam ω Ω)
  have hΨU : Ψ ∈ U.domain := (mem_unitaryGroupH_domain_iff lam ω Ω Ψ).mpr hΨ
  have hdU := hasDerivAt_comp_real (U.hasDerivAt ⟨Ψ, hΨU⟩ (-t)) (hasDerivAt_neg t)
  have hcx : Ψ ∈ (U.complexGenerator hU).domain := by
    rw [U.complexGenerator_domain, U.mem_complexDomain_iff]; exact hΨU
  have h1 := LinearPMap.congr_fun hgen hcx (by rw [LinearPMap.smul_domain]; exact hΨ)
  rw [U.complexGenerator_apply hU ⟨Ψ, hcx⟩, LinearPMap.smul_apply] at h1
  have hval : (-1 : ℝ) • U (-t) (U.generator ⟨Ψ, by rw [U.generator_domain]; exact hΨU⟩) =
      -(Complex.I) • HOp lam ω Ω ⟨evolH lam ω Ω t Ψ, evolH_mem_domain lam ω Ω t hΨ⟩ := by
    rw [h1, hU.map_smul, ← toUnitaryCLM_apply U hU (-t), ← evolH_def,
      ← HOp_evolH lam ω Ω t hΨ, neg_one_smul, neg_smul]
  rw [hval] at hdU
  simpa only [evolH_def, toUnitaryCLM_apply] using hdU

/-- Strong differentiability of `t ↦ evolH lam ω Ω t (coreToHilbert Φ)` for `Φ ∈ SpinBosonCore`.
-/
theorem evolH_coreToHilbert_hasDerivAt (lam ω Ω : ℝ) (Φ : SpinBosonCore) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ evolH lam ω Ω s (coreToHilbert Φ))
      (-(Complex.I) • evolH lam ω Ω t (coreToHilbert (HCore lam ω Ω Φ))) t := by
  have hΨ : coreToHilbert Φ ∈ (HOp lam ω Ω).domain :=
    (core_le_HOp lam ω Ω).1 (coreToHilbert_mem_schwartzCore Φ)
  have hd := hasDerivAt_evolH lam ω Ω hΨ t
  have hact : HOp lam ω Ω ⟨coreToHilbert Φ, hΨ⟩ = coreToHilbert (HCore lam ω Ω Φ) := by
    have h1 := (core_le_HOp lam ω Ω).2
      (x := ⟨coreToHilbert Φ, coreToHilbert_mem_schwartzCore Φ⟩)
      (y := ⟨coreToHilbert Φ, hΨ⟩) rfl
    rw [← h1, liftCorePMap_coreToHilbert]
  rwa [HOp_evolH lam ω Ω t hΨ, hact] at hd

private theorem hasDerivAt_inner_spinBoson
    {u v : ℝ → SpinBosonH} {u' v' : SpinBosonH} {s : ℝ}
    (hu : HasDerivAt u u' s) (hv : HasDerivAt v v' s) :
    HasDerivAt (fun r : ℝ ↦ ⟪u r, v r⟫_ℂ) (⟪u s, v'⟫_ℂ + ⟪u', v s⟫_ℂ) s := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hslope : slope (fun r : ℝ ↦ ⟪u r, v r⟫_ℂ) s =
      fun r : ℝ ↦ ⟪u r, slope v s r⟫_ℂ + ⟪slope u s r, v s⟫_ℂ := by
    ext r
    simp only [slope_def_module, ← algebraMap_smul ℂ ((r - s)⁻¹ : ℝ), Complex.coe_algebraMap,
      smul_eq_mul, spinBoson_inner_smul_right, spinBoson_inner_smul_left, Complex.conj_ofReal,
      inner_sub_right, inner_sub_left]
    ring
  rw [hslope]
  have h1 := Tendsto.inner (𝕜 := ℂ) (hu.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (hasDerivAt_iff_tendsto_slope.mp hv)
  have h2 := Tendsto.inner (𝕜 := ℂ) (hasDerivAt_iff_tendsto_slope.mp hu)
    (tendsto_const_nhds (x := v s))
  exact h1.add h2

private theorem hOp_addBounded_apply (lam ω Ω : ℝ) (x : SpinBosonH)
    (hx : x ∈ (HOp lam ω Ω).domain) (hx0 : x ∈ (HOp lam ω 0).domain) :
    HOp lam ω Ω ⟨x, hx⟩ =
      HOp lam ω 0 ⟨x, hx0⟩ + (((Ω / 2 : ℝ) : ℂ) • boundedSpinOp sigmaZ) x := by
  have hx_add : x ∈ ((HOp lam ω 0).addBounded (((Ω / 2 : ℝ) : ℂ) • boundedSpinOp sigmaZ)).domain :=
    by rw [LinearPMap.addBounded_domain]; exact hx0
  have hc := LinearPMap.congr_fun (HOp_eq_addBounded lam ω Ω) hx hx_add
  rwa [LinearPMap.addBounded_apply] at hc

private theorem hasDerivAt_evolH_shift (lam ω Ω t s : ℝ) {Ξ : SpinBosonH}
    (hΞ : Ξ ∈ (HOp lam ω Ω).domain) :
    HasDerivAt (fun r : ℝ ↦ evolH lam ω Ω (r - t) Ξ)
      (-(Complex.I) • HOp lam ω Ω
        ⟨evolH lam ω Ω (s - t) Ξ, evolH_mem_domain lam ω Ω (s - t) hΞ⟩) s := by
  have hd := hasDerivAt_comp_real (f := fun r : ℝ ↦ evolH lam ω Ω r Ξ) (g := fun x : ℝ ↦ x - t)
    (hasDerivAt_evolH lam ω Ω hΞ (s - t)) ((hasDerivAt_id' s).sub_const t)
  rwa [one_smul] at hd

private theorem hasDerivAt_inner_evolH_zero (lam ω Ω t s : ℝ) {Ξ Φ : SpinBosonH}
    (hΞ0 : Ξ ∈ (HOp lam ω 0).domain) (hΦ0 : Φ ∈ (HOp lam ω 0).domain) :
    HasDerivAt (fun r : ℝ ↦ ⟪evolH lam ω Ω (r - t) Ξ, evolH lam ω 0 r Φ⟫_ℂ)
      (Complex.I * ⟪(((Ω / 2 : ℝ) : ℂ) • boundedSpinOp sigmaZ) (evolH lam ω Ω (s - t) Ξ),
        evolH lam ω 0 s Φ⟫_ℂ) s := by
  have hdom_eq : (HOp lam ω Ω).domain = (HOp lam ω 0).domain := by
    rw [HOp_eq_addBounded lam ω Ω, LinearPMap.addBounded_domain]
  have hΞ : Ξ ∈ (HOp lam ω Ω).domain := hdom_eq.symm ▸ hΞ0
  have hinner := hasDerivAt_inner_spinBoson (hasDerivAt_evolH_shift lam ω Ω t s hΞ)
    (hasDerivAt_evolH lam ω 0 hΦ0 s)
  have hus0 : evolH lam ω Ω (s - t) Ξ ∈ (HOp lam ω 0).domain :=
    hdom_eq ▸ evolH_mem_domain lam ω Ω (s - t) hΞ
  have hH_split := hOp_addBounded_apply lam ω Ω (evolH lam ω Ω (s - t) Ξ)
    (evolH_mem_domain lam ω Ω (s - t) hΞ) hus0
  have hsym := (isSelfAdjoint_HOp lam ω 0).isFormalAdjoint
    ⟨evolH lam ω Ω (s - t) Ξ, hus0⟩ ⟨evolH lam ω 0 s Φ, evolH_mem_domain lam ω 0 s hΦ0⟩
  have hderiv_eq :
      ⟪evolH lam ω Ω (s - t) Ξ,
          -(Complex.I) • HOp lam ω 0 ⟨evolH lam ω 0 s Φ, evolH_mem_domain lam ω 0 s hΦ0⟩⟫_ℂ +
        ⟪-(Complex.I) • HOp lam ω Ω
            ⟨evolH lam ω Ω (s - t) Ξ, evolH_mem_domain lam ω Ω (s - t) hΞ⟩,
          evolH lam ω 0 s Φ⟫_ℂ =
        Complex.I * ⟪(((Ω / 2 : ℝ) : ℂ) • boundedSpinOp sigmaZ) (evolH lam ω Ω (s - t) Ξ),
          evolH lam ω 0 s Φ⟫_ℂ := by
    rw [spinBoson_inner_smul_right, spinBoson_inner_smul_left, map_neg, Complex.conj_I,
      neg_neg, hH_split, inner_add_left, hsym]
    ring
  rwa [hderiv_eq] at hinner

private theorem norm_inner_evolH_sub_evolH_zero_le (lam ω Ω t : ℝ) {Ξ Φ : SpinBosonH}
    (hΞ0 : Ξ ∈ (HOp lam ω 0).domain) (hΦ0 : Φ ∈ (HOp lam ω 0).domain) :
    ‖⟪Ξ, evolH lam ω Ω t Φ - evolH lam ω 0 t Φ⟫_ℂ‖ ≤ |t| * |Ω / 2| * ‖Ξ‖ * ‖Φ‖ := by
  let Z : SpinBosonH →L[ℂ] SpinBosonH := ((Ω / 2 : ℝ) : ℂ) • boundedSpinOp sigmaZ
  have hcont_u : Continuous (fun s : ℝ ↦ evolH lam ω Ω (s - t) Ξ) := by
    simp_rw [evolH_def, toUnitaryCLM_apply]
    exact ((unitaryGroupH lam ω Ω).continuous_orbit Ξ).comp (continuous_id.sub continuous_const).neg
  have hcont_v : Continuous (fun s : ℝ ↦ evolH lam ω 0 s Φ) := by
    simp_rw [evolH_def, toUnitaryCLM_apply]
    exact ((unitaryGroupH lam ω 0).continuous_orbit Φ).comp continuous_neg
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hasDerivAt_inner_evolH_zero lam ω Ω t s hΞ0 hΦ0)
    ((continuous_const.mul ((Z.continuous.comp hcont_u).inner hcont_v)).intervalIntegrable 0 t)
  have hsub_eq : ⟪evolH lam ω Ω (t - t) Ξ, evolH lam ω 0 t Φ⟫_ℂ -
      ⟪evolH lam ω Ω (0 - t) Ξ, evolH lam ω 0 0 Φ⟫_ℂ =
      -⟪Ξ, evolH lam ω Ω t Φ - evolH lam ω 0 t Φ⟫_ℂ := by
    have hf0 : ⟪evolH lam ω Ω (0 - t) Ξ, evolH lam ω 0 0 Φ⟫_ℂ = ⟪Ξ, evolH lam ω Ω t Φ⟫_ℂ := by
      simp only [zero_sub, evolH_zero, id_apply]
      rw [← evolH_adjoint lam ω Ω t, ContinuousLinearMap.adjoint_inner_left]
    rw [hf0]; simp only [sub_self, evolH_zero, id_apply, inner_sub_right]; ring
  have hbound : ∀ s ∈ Set.uIoc 0 t,
      ‖Complex.I * ⟪Z (evolH lam ω Ω (s - t) Ξ), evolH lam ω 0 s Φ⟫_ℂ‖ ≤
        |Ω / 2| * ‖Ξ‖ * ‖Φ‖ := fun s _ ↦ by
    rw [norm_mul, Complex.norm_I, one_mul]
    calc ‖⟪Z (evolH lam ω Ω (s - t) Ξ), evolH lam ω 0 s Φ⟫_ℂ‖
        ≤ ‖Z (evolH lam ω Ω (s - t) Ξ)‖ * ‖evolH lam ω 0 s Φ‖ := norm_inner_le_norm _ _
      _ = |Ω / 2| * ‖Ξ‖ * ‖Φ‖ := by
          simp only [Z, smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs,
            norm_boundedSpinOp_sigmaZ, norm_evolH]
  have hint_norm := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [hint, hsub_eq, norm_neg, sub_zero] at hint_norm
  nlinarith only [hint_norm]

/-- Duhamel bounded-perturbation estimate:
`‖(e^{-i t H(Ω)} - e^{-i t H(0)}) Ψ‖ ≤ |t| * |Ω / 2| * ‖Ψ‖`. -/
theorem norm_evolH_sub_evolH_zero_le (lam ω Ω t : ℝ) (Ψ : SpinBosonH) :
    ‖evolH lam ω Ω t Ψ - evolH lam ω 0 t Ψ‖ ≤ |t| * |Ω / 2| * ‖Ψ‖ := by
  have hdense : Dense ((HOp lam ω 0).domain : Set SpinBosonH) :=
    (isSelfAdjoint_HOp lam ω 0).dense_domain
  have hstep1 : ∀ (Φ : SpinBosonH), Φ ∈ (HOp lam ω 0).domain →
      ‖evolH lam ω Ω t Φ - evolH lam ω 0 t Φ‖ ≤ |t| * |Ω / 2| * ‖Φ‖ := by
    intro Φ hΦ0
    let w := evolH lam ω Ω t Φ - evolH lam ω 0 t Φ
    have hclosed : IsClosed {Ξ : SpinBosonH | ‖⟪Ξ, w⟫_ℂ‖ ≤ |t| * |Ω / 2| * ‖Ξ‖ * ‖Φ‖} :=
      isClosed_le ((continuous_id.inner continuous_const).norm)
        ((continuous_const.mul continuous_norm).mul continuous_const)
    have hall : ∀ Ξ : SpinBosonH, ‖⟪Ξ, w⟫_ℂ‖ ≤ |t| * |Ω / 2| * ‖Ξ‖ * ‖Φ‖ := by
      have hcl := closure_minimal (fun Ξ (hΞ : Ξ ∈ (HOp lam ω 0).domain) ↦
        norm_inner_evolH_sub_evolH_zero_le lam ω Ω t hΞ hΦ0) hclosed
      rw [hdense.closure_eq] at hcl
      exact fun Ξ ↦ hcl (Set.mem_univ Ξ)
    have hw := hall w
    have hw_sq : ‖w‖ ^ 2 = ‖⟪w, w⟫_ℂ‖ := by
      have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) w
      rw [h, norm_pow, norm_algebraMap', Real.norm_of_nonneg (norm_nonneg w)]
    rw [← hw_sq] at hw
    rcases eq_or_lt_of_le (norm_nonneg w) with hw0 | hwpos
    · rw [← hw0]; positivity
    · exact le_of_mul_le_mul_right (by calc ‖w‖ * ‖w‖ = ‖w‖ ^ 2 := by ring
          _ ≤ |t| * |Ω / 2| * ‖w‖ * ‖Φ‖ := hw
          _ = (|t| * |Ω / 2| * ‖Φ‖) * ‖w‖ := by ring) hwpos
  have hclosed2 : IsClosed
      {Φ : SpinBosonH | ‖evolH lam ω Ω t Φ - evolH lam ω 0 t Φ‖ ≤ |t| * |Ω / 2| * ‖Φ‖} :=
    isClosed_le ((evolH lam ω Ω t - evolH lam ω 0 t).continuous.norm)
      (continuous_const.mul continuous_norm)
  exact (hdense.closure_eq ▸ closure_minimal (fun Φ hΦ ↦ hstep1 Φ hΦ) hclosed2) (Set.mem_univ Ψ)

end Papers.arxiv_2301_02269
