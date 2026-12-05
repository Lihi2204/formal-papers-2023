/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Bui, Zichao Di, "A Stochastic ADMM
   Algorithm for Large-Scale Ptychography with Weighted Difference of Anisotropic and Isotropic
   Total Variation", arXiv:2301.02386 (v1), https://arxiv.org/abs/2301.02386, DOI:
   https://doi.org/10.1088/1361-6420/ad2cfa. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Papers.arxiv_2301_02386.Estimators

/-!
# Stochastic ADMM Iteration, Filtration Adaptedness, and IPM Domain Preservation

Complete primal-dual stochastic ADMM recurrence (`ADMMPoint`, `admmInit`, `admmStep`, `admmRun`)
for AITV-regularized blind and non-blind phase retrieval (`arXiv:2301.02386v1`,
`main.tex`, Section 2.2):

1. **Primal-dual state space (`ADMMPoint`)**: product topology, Borel measurable space,
   homeomorphism and measurable equivalence with the 6-factor Euclidean product `ADMMProdType`,
   and component continuity/measurability API.
2. **Stochastic ADMM recurrence (`admmInit`, `admmStep`, `admmRun`)**: blind (`blind = true`) and
   non-blind (`blind = false`) mini-batch primal-dual updates, Borel measurability of `vUpdate`
   and `admmStep`, and filtration adaptedness `measurable_admmRun_batchFiltration`.
3. **IPM domain preservation and finite non-vacuity**: uniform positive lower bound
   `norm_admmRun_u_ge_of_ipm`, non-vanishing `admmRun_u_ne_zero_of_ipm`, and concrete ptychographic
   scan-mask witness `exists_nonempty_admmRun_witness`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2301.02386v1`):
- Stochastic ADMM `Algorithm \ref{alg:stochastic_ADMM_blind}` (`lines 477–511`) and non-blind
  specialization (`lines 513–523`): `ADMMPoint`, `admmInit`, `admmStep`, `admmRun`,
  `measurable_admmRun_batchFiltration`, `norm_admmRun_u_ge_of_ipm`, `admmRun_u_ne_zero_of_ipm`.
-/

@[expose] public section

open Filter Set Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators InnerProductSpace Real Topology ENNReal NNReal

namespace Papers.arxiv_2301_02386

section ADMMIteration

/-- Primal-dual iterate `(u, ω, v, z, Λ, y)` of the stochastic ADMM algorithm for blind and
non-blind phase retrieval. -/
@[ext]
structure ADMMPoint (m n N : ℕ) where
  /-- Auxiliary scan-wise Fourier-domain variable `u = (u_1, ..., u_N) ∈ (ℂ^{m²})^N`. -/
  u : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m)))
  /-- Localized 2D probe vector `ω ∈ ℂ^{m²}`. -/
  ω : EuclideanSpace ℂ (Fin (m * m))
  /-- Auxiliary image-gradient variable `v = (v_x, v_y) ∈ (ℂ^{n²})²`. -/
  v : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))
  /-- Reconstructed 2D object vector `z ∈ ℂ^{n²}`. -/
  z : EuclideanSpace ℂ (Fin (n * n))
  /-- Dual Lagrange multiplier `Λ = (Λ_1, ..., Λ_N) ∈ (ℂ^{m²})^N` for `u_j = ℱ(ω ∘ S_j z)`. -/
  Λ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m)))
  /-- Dual Lagrange multiplier `y = (y_x, y_y) ∈ (ℂ^{n²})²` for `v = ∇z`. -/
  y : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))

/-- 6-component Euclidean product representation of `ADMMPoint m n N`. -/
abbrev ADMMProdType (m n N : ℕ) :=
  PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m))) ×
    EuclideanSpace ℂ (Fin (m * m)) ×
    PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n))) ×
    EuclideanSpace ℂ (Fin (n * n)) ×
    PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m))) ×
    PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))

/-- Equivalence of `ADMMPoint m n N` with `ADMMProdType m n N`. -/
def admmPointEquivProd (m n N : ℕ) : ADMMPoint m n N ≃ ADMMProdType m n N where
  toFun p := (p.u, p.ω, p.v, p.z, p.Λ, p.y)
  invFun q := ⟨q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2⟩
  left_inv p := by cases p; rfl
  right_inv q := by rcases q with ⟨_, _, _, _, _, _⟩; rfl

/-- Product topological space structure on `ADMMPoint m n N`. -/
noncomputable instance instTopologicalSpaceADMMPoint (m n N : ℕ) :
    TopologicalSpace (ADMMPoint m n N) :=
  TopologicalSpace.induced (admmPointEquivProd m n N) inferInstance

/-- Product measurable space structure on `ADMMPoint m n N` induced by `admmPointEquivProd`. -/
noncomputable instance instMeasurableSpaceADMMPoint (m n N : ℕ) :
    MeasurableSpace (ADMMPoint m n N) :=
  MeasurableSpace.comap (admmPointEquivProd m n N) inferInstance

/-- `admmPointEquivProd` is a homeomorphism with respect to `instTopologicalSpaceADMMPoint`. -/
noncomputable def admmPointHomeomorphProd (m n N : ℕ) : ADMMPoint m n N ≃ₜ ADMMProdType m n N where
  toEquiv := admmPointEquivProd m n N
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

/-- `admmPointEquivProd` is a measurable equivalence. -/
noncomputable def admmPointMeasurableEquivProd (m n N : ℕ) :
    ADMMPoint m n N ≃ᵐ ADMMProdType m n N where
  toEquiv := admmPointEquivProd m n N
  measurable_toFun := fun _ hs ↦ ⟨_, hs, rfl⟩
  measurable_invFun := fun s ⟨t, ht, hpre⟩ ↦ by
    have heq : (admmPointEquivProd m n N).symm ⁻¹' s = t := by rw [← hpre]; ext q; simp
    rwa [heq]

private lemma secondCountable_complex : SecondCountableTopology ℂ :=
  Complex.equivRealProdCLM.toHomeomorph.secondCountableTopology

/-- `ADMMPoint m n N` carries a `BorelSpace` structure matching its product topology. -/
instance instBorelSpaceADMMPoint (m n N : ℕ) : BorelSpace (ADMMPoint m n N) := by
  have : SecondCountableTopology ℂ := secondCountable_complex
  have : BorelSpace (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m)))) := inferInstance
  have : BorelSpace (EuclideanSpace ℂ (Fin (m * m))) := inferInstance
  have : BorelSpace (PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))) := inferInstance
  have : BorelSpace (EuclideanSpace ℂ (Fin (n * n))) := inferInstance
  have : SecondCountableTopology (PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m)))) :=
    inferInstance
  have : SecondCountableTopology (EuclideanSpace ℂ (Fin (m * m))) := inferInstance
  have : SecondCountableTopology (PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))) :=
    inferInstance
  have : SecondCountableTopology (EuclideanSpace ℂ (Fin (n * n))) := inferInstance
  exact (admmPointMeasurableEquivProd m n N).measurableEmbedding.borelSpace
    (admmPointHomeomorphProd m n N).isInducing

/-- Continuity of the `u`-projection on `ADMMPoint`. -/
theorem continuous_admmPoint_u {m n N : ℕ} : Continuous (ADMMPoint.u : ADMMPoint m n N → _) :=
  continuous_fst.comp (admmPointHomeomorphProd m n N).continuous

/-- Continuity of the `ω`-projection on `ADMMPoint`. -/
theorem continuous_admmPoint_ω {m n N : ℕ} : Continuous (ADMMPoint.ω : ADMMPoint m n N → _) :=
  continuous_fst.comp (continuous_snd.comp (admmPointHomeomorphProd m n N).continuous)

/-- Continuity of the `v`-projection on `ADMMPoint`. -/
theorem continuous_admmPoint_v {m n N : ℕ} : Continuous (ADMMPoint.v : ADMMPoint m n N → _) :=
  continuous_fst.comp (continuous_snd.comp
    (continuous_snd.comp (admmPointHomeomorphProd m n N).continuous))

/-- Continuity of the `z`-projection on `ADMMPoint`. -/
theorem continuous_admmPoint_z {m n N : ℕ} : Continuous (ADMMPoint.z : ADMMPoint m n N → _) :=
  continuous_fst.comp (continuous_snd.comp
    (continuous_snd.comp (continuous_snd.comp (admmPointHomeomorphProd m n N).continuous)))

/-- Continuity of the `Λ`-projection on `ADMMPoint`. -/
theorem continuous_admmPoint_Λ {m n N : ℕ} : Continuous (ADMMPoint.Λ : ADMMPoint m n N → _) :=
  continuous_fst.comp (continuous_snd.comp (continuous_snd.comp
    (continuous_snd.comp (continuous_snd.comp (admmPointHomeomorphProd m n N).continuous))))

/-- Continuity of the `y`-projection on `ADMMPoint`. -/
theorem continuous_admmPoint_y {m n N : ℕ} : Continuous (ADMMPoint.y : ADMMPoint m n N → _) :=
  continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
    (continuous_snd.comp (continuous_snd.comp (admmPointHomeomorphProd m n N).continuous))))

/-- Measurability of the `u`-projection on `ADMMPoint`. -/
theorem measurable_admmPoint_u {m n N : ℕ} : Measurable (ADMMPoint.u : ADMMPoint m n N → _) :=
  measurable_fst.comp (admmPointMeasurableEquivProd m n N).measurable

/-- Measurability of the `ω`-projection on `ADMMPoint`. -/
theorem measurable_admmPoint_ω {m n N : ℕ} : Measurable (ADMMPoint.ω : ADMMPoint m n N → _) :=
  measurable_fst.comp (measurable_snd.comp (admmPointMeasurableEquivProd m n N).measurable)

/-- Measurability of the `v`-projection on `ADMMPoint`. -/
theorem measurable_admmPoint_v {m n N : ℕ} : Measurable (ADMMPoint.v : ADMMPoint m n N → _) :=
  measurable_fst.comp (measurable_snd.comp
    (measurable_snd.comp (admmPointMeasurableEquivProd m n N).measurable))

/-- Measurability of the `z`-projection on `ADMMPoint`. -/
theorem measurable_admmPoint_z {m n N : ℕ} : Measurable (ADMMPoint.z : ADMMPoint m n N → _) :=
  measurable_fst.comp (measurable_snd.comp
    (measurable_snd.comp (measurable_snd.comp (admmPointMeasurableEquivProd m n N).measurable)))

/-- Measurability of the `Λ`-projection on `ADMMPoint`. -/
theorem measurable_admmPoint_Λ {m n N : ℕ} : Measurable (ADMMPoint.Λ : ADMMPoint m n N → _) :=
  measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
    (measurable_snd.comp (measurable_snd.comp (admmPointMeasurableEquivProd m n N).measurable))))

/-- Measurability of the `y`-projection on `ADMMPoint`. -/
theorem measurable_admmPoint_y {m n N : ℕ} : Measurable (ADMMPoint.y : ADMMPoint m n N → _) :=
  measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
    (measurable_snd.comp (measurable_snd.comp (admmPointMeasurableEquivProd m n N).measurable))))

/-- Measurability of constructing an `ADMMPoint` from six measurable component maps. -/
theorem measurable_admmPoint_mk {α : Type*} [MeasurableSpace α] {m n N : ℕ}
    {fu : α → PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m)))}
    {fω : α → EuclideanSpace ℂ (Fin (m * m))}
    {fv : α → PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))}
    {fz : α → EuclideanSpace ℂ (Fin (n * n))}
    {fΛ : α → PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m)))}
    {fy : α → PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))}
    (hu : Measurable fu) (hω : Measurable fω) (hv : Measurable fv)
    (hz : Measurable fz) (hΛ : Measurable fΛ) (hy : Measurable fy) :
    Measurable (fun a ↦ ADMMPoint.mk (fu a) (fω a) (fv a) (fz a) (fΛ a) (fy a)) :=
  (admmPointMeasurableEquivProd m n N).symm.measurable.comp
    (hu.prodMk (hω.prodMk (hv.prodMk (hz.prodMk (hΛ.prodMk hy)))))

/-- Initialization `(u⁰, ω⁰, v⁰, z⁰, Λ⁰, y⁰)` satisfying `u⁰ = Λ⁰` and `v⁰ = y⁰ = ∇ z⁰`. -/
noncomputable def admmInit (m n N : ℕ) [NeZero n] (ω₀ : EuclideanSpace ℂ (Fin (m * m)))
    (z₀ : EuclideanSpace ℂ (Fin (n * n)))
    (Λ₀ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m)))) : ADMMPoint m n N :=
  ⟨Λ₀, ω₀, grad2D n z₀, z₀, Λ₀, grad2D n z₀⟩

@[simp, grind =]
theorem admmInit_u (m n N : ℕ) [NeZero n] (ω₀ : EuclideanSpace ℂ (Fin (m * m)))
    (z₀ : EuclideanSpace ℂ (Fin (n * n)))
    (Λ₀ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m)))) :
    (admmInit m n N ω₀ z₀ Λ₀).u = Λ₀ := rfl

@[simp, grind =]
theorem admmInit_ω (m n N : ℕ) [NeZero n] (ω₀ : EuclideanSpace ℂ (Fin (m * m)))
    (z₀ : EuclideanSpace ℂ (Fin (n * n)))
    (Λ₀ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m)))) :
    (admmInit m n N ω₀ z₀ Λ₀).ω = ω₀ := rfl

@[simp, grind =]
theorem admmInit_v (m n N : ℕ) [NeZero n] (ω₀ : EuclideanSpace ℂ (Fin (m * m)))
    (z₀ : EuclideanSpace ℂ (Fin (n * n)))
    (Λ₀ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m)))) :
    (admmInit m n N ω₀ z₀ Λ₀).v = grad2D n z₀ := rfl

@[simp, grind =]
theorem admmInit_z (m n N : ℕ) [NeZero n] (ω₀ : EuclideanSpace ℂ (Fin (m * m)))
    (z₀ : EuclideanSpace ℂ (Fin (n * n)))
    (Λ₀ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m)))) :
    (admmInit m n N ω₀ z₀ Λ₀).z = z₀ := rfl

@[simp, grind =]
theorem admmInit_Λ (m n N : ℕ) [NeZero n] (ω₀ : EuclideanSpace ℂ (Fin (m * m)))
    (z₀ : EuclideanSpace ℂ (Fin (n * n)))
    (Λ₀ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m)))) :
    (admmInit m n N ω₀ z₀ Λ₀).Λ = Λ₀ := rfl

@[simp, grind =]
theorem admmInit_y (m n N : ℕ) [NeZero n] (ω₀ : EuclideanSpace ℂ (Fin (m * m)))
    (z₀ : EuclideanSpace ℂ (Fin (n * n)))
    (Λ₀ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m)))) :
    (admmInit m n N ω₀ z₀ Λ₀).y = grad2D n z₀ := rfl

/-- Type of stochastic `ω`-gradient estimators taking `(B, u, ω, v, z, Λ, y)`. -/
abbrev OmegaEstimator (m n N : ℕ) :=
  Finset (Fin N) → PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m))) →
    EuclideanSpace ℂ (Fin (m * m)) → PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n))) →
    EuclideanSpace ℂ (Fin (n * n)) → PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m))) →
    PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n))) → EuclideanSpace ℂ (Fin (m * m))

/-- Type of stochastic `z`-gradient estimators taking `(B, u, ω, v, z, Λ, y)`. -/
abbrev ZEstimator (m n N : ℕ) :=
  Finset (Fin N) → PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m))) →
    EuclideanSpace ℂ (Fin (m * m)) → PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n))) →
    EuclideanSpace ℂ (Fin (n * n)) → PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m))) →
    PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n))) → EuclideanSpace ℂ (Fin (n * n))

private noncomputable def stepStageU (m n N : ℕ) [NeZero m] (c₀ : ℂ) (metric : FidelityMetric)
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ) (d : Fin N → Fin (m * m) → ℝ) (β₁ : ℝ)
    (B : Finset (Fin N)) (pt : ADMMPoint m n N) : ADMMPoint m n N :=
  ADMMPoint.mk
    (WithLp.toLp 2 fun j : Fin N ↦
      if j ∈ B then
        uUpdateVec c₀ metric β₁ (d j) (dftEquiv m (probeMaskMul (S j) pt.ω pt.z) - β₁⁻¹ • pt.Λ j)
      else pt.u j)
    pt.ω pt.v pt.z pt.Λ pt.y

private noncomputable def stepStageOmegaV (m n N : ℕ) [NeZero n] (blind : Bool) (lam α β₂ δω : ℝ)
    (gOmega : OmegaEstimator m n N) (B : Finset (Fin N)) (pt : ADMMPoint m n N) :
    ADMMPoint m n N :=
  ADMMPoint.mk pt.u
    (if blind then pt.ω - δω • gOmega B pt.u pt.ω pt.v pt.z pt.Λ pt.y else pt.ω)
    (vUpdate lam α β₂ pt.z pt.y) pt.z pt.Λ pt.y

private noncomputable def stepStageZ (m n N : ℕ) (δz : ℝ) (gZ : ZEstimator m n N)
    (B : Finset (Fin N)) (pt : ADMMPoint m n N) : ADMMPoint m n N :=
  ADMMPoint.mk pt.u pt.ω pt.v (pt.z - δz • gZ B pt.u pt.ω pt.v pt.z pt.Λ pt.y) pt.Λ pt.y

private noncomputable def stepStageDual (m n N : ℕ) [NeZero m] [NeZero n]
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ) (β₁ β₂ : ℝ)
    (B : Finset (Fin N)) (pt : ADMMPoint m n N) : ADMMPoint m n N :=
  ADMMPoint.mk pt.u pt.ω pt.v pt.z
    (WithLp.toLp 2 fun j : Fin N ↦
      if j ∈ B then pt.Λ j + β₁ • (pt.u j - dftEquiv m (probeMaskMul (S j) pt.ω pt.z)) else pt.Λ j)
    (pt.y + β₂ • (pt.v - grad2D n pt.z))

/-- Single iteration step of the stochastic ADMM algorithm (`blind = true` updates `ω`,
`blind = false` keeps `ω` fixed). -/
noncomputable def admmStep (m n N : ℕ) [NeZero m] [NeZero n] (blind : Bool) (c₀ : ℂ)
    (metric : FidelityMetric) (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    (d : Fin N → Fin (m * m) → ℝ) (lam α β₁ β₂ δω δz : ℝ)
    (gOmega : OmegaEstimator m n N) (gZ : ZEstimator m n N)
    (B : Finset (Fin N)) (pt : ADMMPoint m n N) : ADMMPoint m n N :=
  let uNext : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m))) :=
    WithLp.toLp 2 fun j : Fin N ↦
      if j ∈ B then
        uUpdateVec c₀ metric β₁ (d j) (dftEquiv m (probeMaskMul (S j) pt.ω pt.z) - β₁⁻¹ • pt.Λ j)
      else pt.u j
  let ωNext : EuclideanSpace ℂ (Fin (m * m)) :=
    if blind then pt.ω - δω • gOmega B uNext pt.ω pt.v pt.z pt.Λ pt.y else pt.ω
  let vNext : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n))) :=
    vUpdate lam α β₂ pt.z pt.y
  let zNext : EuclideanSpace ℂ (Fin (n * n)) :=
    pt.z - δz • gZ B uNext ωNext vNext pt.z pt.Λ pt.y
  let ΛNext : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m))) :=
    WithLp.toLp 2 fun j : Fin N ↦
      if j ∈ B then pt.Λ j + β₁ • (uNext j - dftEquiv m (probeMaskMul (S j) ωNext zNext))
      else pt.Λ j
  let yNext : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n))) :=
    pt.y + β₂ • (vNext - grad2D n zNext)
  ⟨uNext, ωNext, vNext, zNext, ΛNext, yNext⟩

private lemma admmStep_eq_stages (m n N : ℕ) [NeZero m] [NeZero n] (blind : Bool) (c₀ : ℂ)
    (metric : FidelityMetric) (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    (d : Fin N → Fin (m * m) → ℝ) (lam α β₁ β₂ δω δz : ℝ)
    (gOmega : OmegaEstimator m n N) (gZ : ZEstimator m n N)
    (B : Finset (Fin N)) :
    admmStep m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ B =
      fun pt ↦ stepStageDual m n N S β₁ β₂ B
        (stepStageZ m n N δz gZ B
          (stepStageOmegaV m n N blind lam α β₂ δω gOmega B
            (stepStageU m n N c₀ metric S d β₁ B pt))) := rfl

/-- Coordinatewise `u`-component update of `admmStep`. -/
theorem admmStep_u_apply (m n N : ℕ) [NeZero m] [NeZero n] (blind : Bool) (c₀ : ℂ)
    (metric : FidelityMetric) (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    (d : Fin N → Fin (m * m) → ℝ) (lam α β₁ β₂ δω δz : ℝ)
    (gOmega : OmegaEstimator m n N) (gZ : ZEstimator m n N)
    (B : Finset (Fin N)) (pt : ADMMPoint m n N) (j : Fin N) :
    (admmStep m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ B pt).u j =
      if j ∈ B then
        uUpdateVec c₀ metric β₁ (d j) (dftEquiv m (probeMaskMul (S j) pt.ω pt.z) - β₁⁻¹ • pt.Λ j)
      else pt.u j := rfl

/-- `ω`-component update of `admmStep`. -/
theorem admmStep_ω (m n N : ℕ) [NeZero m] [NeZero n] (blind : Bool) (c₀ : ℂ)
    (metric : FidelityMetric) (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    (d : Fin N → Fin (m * m) → ℝ) (lam α β₁ β₂ δω δz : ℝ)
    (gOmega : OmegaEstimator m n N) (gZ : ZEstimator m n N)
    (B : Finset (Fin N)) (pt : ADMMPoint m n N) :
    (admmStep m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ B pt).ω =
      if blind then
        pt.ω - δω • gOmega B
          (admmStep m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ B pt).u
          pt.ω pt.v pt.z pt.Λ pt.y
      else pt.ω := by
  cases blind <;> rfl

/-- `v`-component update of `admmStep`. -/
theorem admmStep_v (m n N : ℕ) [NeZero m] [NeZero n] (blind : Bool) (c₀ : ℂ)
    (metric : FidelityMetric) (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    (d : Fin N → Fin (m * m) → ℝ) (lam α β₁ β₂ δω δz : ℝ)
    (gOmega : OmegaEstimator m n N) (gZ : ZEstimator m n N)
    (B : Finset (Fin N)) (pt : ADMMPoint m n N) :
    (admmStep m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ B pt).v =
      vUpdate lam α β₂ pt.z pt.y := rfl

/-- `z`-component update of `admmStep`. -/
theorem admmStep_z (m n N : ℕ) [NeZero m] [NeZero n] (blind : Bool) (c₀ : ℂ)
    (metric : FidelityMetric) (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    (d : Fin N → Fin (m * m) → ℝ) (lam α β₁ β₂ δω δz : ℝ)
    (gOmega : OmegaEstimator m n N) (gZ : ZEstimator m n N)
    (B : Finset (Fin N)) (pt : ADMMPoint m n N) :
    (admmStep m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ B pt).z =
      let pt1 := admmStep m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ B pt
      pt.z - δz • gZ B pt1.u pt1.ω pt1.v pt.z pt.Λ pt.y := rfl

/-- Coordinatewise `Λ`-component update of `admmStep`. -/
theorem admmStep_Λ_apply (m n N : ℕ) [NeZero m] [NeZero n] (blind : Bool) (c₀ : ℂ)
    (metric : FidelityMetric) (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    (d : Fin N → Fin (m * m) → ℝ) (lam α β₁ β₂ δω δz : ℝ)
    (gOmega : OmegaEstimator m n N) (gZ : ZEstimator m n N)
    (B : Finset (Fin N)) (pt : ADMMPoint m n N) (j : Fin N) :
    (admmStep m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ B pt).Λ j =
      let pt1 := admmStep m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ B pt
      if j ∈ B then pt.Λ j + β₁ • (pt1.u j - dftEquiv m (probeMaskMul (S j) pt1.ω pt1.z))
      else pt.Λ j := rfl

/-- `y`-component update of `admmStep`. -/
theorem admmStep_y (m n N : ℕ) [NeZero m] [NeZero n] (blind : Bool) (c₀ : ℂ)
    (metric : FidelityMetric) (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    (d : Fin N → Fin (m * m) → ℝ) (lam α β₁ β₂ δω δz : ℝ)
    (gOmega : OmegaEstimator m n N) (gZ : ZEstimator m n N)
    (B : Finset (Fin N)) (pt : ADMMPoint m n N) :
    (admmStep m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ B pt).y =
      let pt1 := admmStep m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ B pt
      pt.y + β₂ • (pt1.v - grad2D n pt1.z) := rfl

/-- Complete stochastic ADMM iterate sequence `(Z^t, Ω^t)_{t ∈ ℕ}` driven by a random mini-batch
process `batch : ℕ → Ω₀ → Finset (Fin N)`. -/
noncomputable def admmRun {Ω₀ : Type*} (m n N : ℕ) [NeZero m] [NeZero n] (blind : Bool) (c₀ : ℂ)
    (metric : FidelityMetric) (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    (d : Fin N → Fin (m * m) → ℝ) (lam α β₁ β₂ : ℝ) (δω δz : ℕ → ℝ)
    (gOmega : ℕ → OmegaEstimator m n N) (gZ : ℕ → ZEstimator m n N)
    (batch : ℕ → Ω₀ → Finset (Fin N)) (pt₀ : ADMMPoint m n N) : ℕ → Ω₀ → ADMMPoint m n N
  | 0 => fun _ ↦ pt₀
  | t + 1 => fun ω₀ ↦
      admmStep m n N blind c₀ metric S d lam α β₁ β₂ (δω t) (δz t) (gOmega t) (gZ t) (batch t ω₀)
        (admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀)

@[simp]
theorem admmRun_zero {Ω₀ : Type*} (m n N : ℕ) [NeZero m] [NeZero n] (blind : Bool) (c₀ : ℂ)
    (metric : FidelityMetric) (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    (d : Fin N → Fin (m * m) → ℝ) (lam α β₁ β₂ : ℝ) (δω δz : ℕ → ℝ)
    (gOmega : ℕ → OmegaEstimator m n N) (gZ : ℕ → ZEstimator m n N)
    (batch : ℕ → Ω₀ → Finset (Fin N)) (pt₀ : ADMMPoint m n N) (ω₀ : Ω₀) :
    admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ 0 ω₀ = pt₀ := rfl

@[simp]
theorem admmRun_succ {Ω₀ : Type*} (m n N : ℕ) [NeZero m] [NeZero n] (blind : Bool) (c₀ : ℂ)
    (metric : FidelityMetric) (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    (d : Fin N → Fin (m * m) → ℝ) (lam α β₁ β₂ : ℝ) (δω δz : ℕ → ℝ)
    (gOmega : ℕ → OmegaEstimator m n N) (gZ : ℕ → ZEstimator m n N)
    (batch : ℕ → Ω₀ → Finset (Fin N)) (pt₀ : ADMMPoint m n N) (t : ℕ) (ω₀ : Ω₀) :
    admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (t + 1) ω₀ =
      admmStep m n N blind c₀ metric S d lam α β₁ β₂ (δω t) (δz t) (gOmega t) (gZ t) (batch t ω₀)
        (admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀) := rfl

private lemma measurable_sgnWith (c₀ : ℂ) : Measurable (sgnWith c₀) := by
  have hm : MeasurableSet {(0 : ℂ)} := measurableSet_singleton 0
  have hfn : sgnWith c₀ = fun z : ℂ ↦ if z ∈ ({(0 : ℂ)} : Set ℂ) then c₀ else z / (‖z‖ : ℂ) := by
    ext z; simp [sgnWith_def]
  rw [hfn]
  exact Measurable.ite hm measurable_const
    (measurable_id.div (Complex.continuous_ofReal.measurable.comp continuous_norm.measurable))

private lemma measurable_uUpdateScalar (c₀ : ℂ) (metric : FidelityMetric) (β₁ d : ℝ) :
    Measurable (uUpdateScalar c₀ metric β₁ d) := by
  have hrad : Continuous (fun r : ℝ ↦ uUpdateRadius metric β₁ d r) := by
    cases metric with
    | agm =>
      simp only [uUpdateRadius_def]
      exact (continuous_const.add (continuous_const.mul continuous_id)).div_const _
    | ipm =>
      simp only [uUpdateRadius_def]
      exact ((continuous_const.mul continuous_id).add
        (Real.continuous_sqrt.comp
          (((continuous_const.mul continuous_id).pow 2).add continuous_const))).div_const _
  have hfn : uUpdateScalar c₀ metric β₁ d =
      fun w : ℂ ↦ ((uUpdateRadius metric β₁ d ‖w‖ : ℝ) : ℂ) * sgnWith c₀ w :=
    funext (uUpdateScalar_def c₀ metric β₁ d)
  rw [hfn]
  exact (Complex.continuous_ofReal.measurable.comp
    (hrad.measurable.comp continuous_norm.measurable)).mul (measurable_sgnWith c₀)

private lemma measurable_uUpdateVec (c₀ : ℂ) (metric : FidelityMetric) {m : ℕ} (β₁ : ℝ)
    (d : Fin (m * m) → ℝ) :
    Measurable (uUpdateVec c₀ metric β₁ d) := by
  have hfn : uUpdateVec c₀ metric β₁ d =
      fun w : EuclideanSpace ℂ (Fin (m * m)) ↦
        WithLp.toLp 2 (fun k ↦ uUpdateScalar c₀ metric β₁ (d k) (w k)) :=
    funext (uUpdateVec_def c₀ metric β₁ d)
  rw [hfn]
  refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun k ↦ ?_)
  exact (measurable_uUpdateScalar c₀ metric β₁ (d k)).comp
    (PiLp.continuous_apply 2 (fun _ : Fin (m * m) ↦ ℂ) k).measurable

private lemma measurable_linfNorm {d : ℕ} :
    Measurable (linfNorm : EuclideanSpace ℂ (Fin d) → ℝ) := by
  have hcont : Continuous (linfNorm : EuclideanSpace ℂ (Fin d) → ℝ) := by
    refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun y hy ↦ ?_⟩
    rw [Real.dist_eq, abs_lt]
    have hxy : ‖y - x‖ ≤ dist y x := (dist_eq_norm y x).symm.le
    have h1 : linfNorm y ≤ linfNorm x + dist y x := by
      rw [linfNorm_le_iff _ (add_nonneg (linfNorm_nonneg x) dist_nonneg)]
      intro i
      calc ‖y i‖ ≤ ‖x i‖ + ‖y i - x i‖ := norm_le_insert' (y i) (x i)
        _ ≤ linfNorm x + ‖y - x‖ :=
          add_le_add (norm_apply_le_linfNorm x i) (PiLp.norm_apply_le (y - x) i)
        _ ≤ linfNorm x + dist y x := add_le_add_right hxy _
    have h2 : linfNorm x ≤ linfNorm y + dist y x := by
      rw [linfNorm_le_iff _ (add_nonneg (linfNorm_nonneg y) dist_nonneg)]
      intro i
      calc ‖x i‖ ≤ ‖y i‖ + ‖x i - y i‖ := norm_le_insert' (x i) (y i)
        _ = ‖y i‖ + ‖y i - x i‖ := by rw [norm_sub_rev]
        _ ≤ linfNorm y + ‖y - x‖ :=
          add_le_add (norm_apply_le_linfNorm y i) (PiLp.norm_apply_le (y - x) i)
        _ ≤ linfNorm y + dist y x := add_le_add_right hxy _
    exact ⟨by linarith, by linarith⟩
  exact hcont.measurable

private lemma measurable_l1L2Shrink (lam : ℝ) (c₀ : ℂ) {d : ℕ} :
    Measurable (l1L2Shrink lam c₀ : EuclideanSpace ℂ (Fin d) → EuclideanSpace ℂ (Fin d)) := by
  have hfn : (l1L2Shrink lam c₀ : EuclideanSpace ℂ (Fin d) → _) =
      fun x' ↦ WithLp.toLp 2 (fun j ↦ sgnWith c₀ (x' j) * ((max (‖x' j‖ - lam) 0 : ℝ) : ℂ)) :=
    funext (l1L2Shrink_def lam c₀)
  rw [hfn]
  refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun j ↦ ?_)
  have hj := (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℂ) j).measurable
  exact ((measurable_sgnWith c₀).comp hj).mul
    (Complex.continuous_ofReal.measurable.comp
      (((continuous_norm.measurable.comp hj).sub measurable_const).max measurable_const))

private lemma measurable_l1L2Prox (c₀ : ℂ) (lam α : ℝ) {d : ℕ} (i : Fin d) :
    Measurable (l1L2Prox c₀ lam α i : EuclideanSpace ℂ (Fin d) → EuclideanSpace ℂ (Fin d)) := by
  have hfn : (l1L2Prox c₀ lam α i : EuclideanSpace ℂ (Fin d) → _) = fun x' ↦
      if lam < linfNorm x' then
        ((‖l1L2Shrink lam c₀ x'‖ + α * lam) / ‖l1L2Shrink lam c₀ x'‖) • l1L2Shrink lam c₀ x'
      else if (1 - α) * lam < linfNorm x' then
        WithLp.toLp 2 (fun j ↦
          if j = i then ((‖x' i‖ + (α - 1) * lam : ℝ) : ℂ) * sgnWith c₀ (x' i) else 0)
      else 0 := funext (l1L2Prox_def c₀ lam α i)
  rw [hfn]
  have hs := measurable_l1L2Shrink (d := d) lam c₀
  have hns := continuous_norm.measurable.comp hs
  have hbranch1 : Measurable (fun x' : EuclideanSpace ℂ (Fin d) ↦
      ((‖l1L2Shrink lam c₀ x'‖ + α * lam) / ‖l1L2Shrink lam c₀ x'‖) • l1L2Shrink lam c₀ x') :=
    ((hns.add measurable_const).div hns).smul hs
  have hbranch2 : Measurable (fun x' : EuclideanSpace ℂ (Fin d) ↦
      WithLp.toLp 2 (fun j : Fin d ↦
        if j = i then ((‖x' i‖ + (α - 1) * lam : ℝ) : ℂ) * sgnWith c₀ (x' i) else 0)) := by
    refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun j ↦ ?_)
    by_cases hji : j = i
    · simp only [hji, ↓reduceIte]
      have hi := (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℂ) i).measurable
      exact (Complex.continuous_ofReal.measurable.comp
        ((continuous_norm.measurable.comp hi).add measurable_const)).mul
        ((measurable_sgnWith c₀).comp hi)
    · simp only [hji, ↓reduceIte]; exact measurable_const
  exact Measurable.ite (measurableSet_lt measurable_const measurable_linfNorm) hbranch1
    (Measurable.ite (measurableSet_lt measurable_const measurable_linfNorm) hbranch2
      measurable_const)

/-- Borel measurability of the deterministic `v`-subproblem solver `vUpdate`. -/
theorem measurable_vUpdate {α₀ : Type*} [MeasurableSpace α₀] (lam α β₂ : ℝ) {n : ℕ} [NeZero n]
    {fz : α₀ → EuclideanSpace ℂ (Fin (n * n))}
    {fy : α₀ → PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))}
    (hz : Measurable fz) (hy : Measurable fy) :
    Measurable (fun a ↦ vUpdate lam α β₂ (fz a) (fy a)) := by
  have hfn : (fun a ↦ vUpdate lam α β₂ (fz a) (fy a)) =
      fun a ↦ (gradSplitEquiv n).symm (WithLp.toLp 2 fun i : Fin (n * n) ↦
        let w := gradEntry (grad2D n (fz a) - β₂⁻¹ • fy a) i
        l1L2Prox 0 (lam / β₂) α (maxNormIdx2 w) w) :=
    funext fun a ↦ vUpdate_def lam α β₂ (fz a) (fy a)
  rw [hfn]
  refine (gradSplitEquiv n).symm.continuous.measurable.comp
    ((PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun i ↦ ?_))
  have hw_meas : Measurable (fun a ↦ gradEntry (grad2D n (fz a) - β₂⁻¹ • fy a) i) := by
    have hfn_w : (fun a ↦ gradEntry (grad2D n (fz a) - β₂⁻¹ • fy a) i) =
        fun a ↦ WithLp.toLp 2 fun c : Fin 2 ↦
          grad2D n (fz a) c i - ((β₂⁻¹ : ℝ) : ℂ) * fy a c i := by
      ext a c; fin_cases c <;> simp [Complex.real_smul]
    rw [hfn_w]
    refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun c ↦ ?_)
    have hg := ((PiLp.continuous_apply 2 (fun _ : Fin (n * n) ↦ ℂ) i).comp
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n))) c)).measurable.comp
      ((grad2D n).continuous.measurable.comp hz)
    have hyc := ((PiLp.continuous_apply 2 (fun _ : Fin (n * n) ↦ ℂ) i).comp
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n))) c)).measurable.comp
      hy
    exact hg.sub (measurable_const.mul hyc)
  have hstep : (fun a ↦
        let w := gradEntry (grad2D n (fz a) - β₂⁻¹ • fy a) i
        l1L2Prox 0 (lam / β₂) α (maxNormIdx2 w) w) =
      fun a ↦
        let w := gradEntry (grad2D n (fz a) - β₂⁻¹ • fy a) i
        if ‖w 1‖ ≤ ‖w 0‖ then l1L2Prox 0 (lam / β₂) α 0 w
        else l1L2Prox 0 (lam / β₂) α 1 w := by
    ext a; dsimp only; rw [maxNormIdx2_def]; split_ifs <;> rfl
  rw [hstep]
  have hw0 := continuous_norm.measurable.comp
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℂ) 0).measurable.comp hw_meas)
  have hw1 := continuous_norm.measurable.comp
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℂ) 1).measurable.comp hw_meas)
  exact Measurable.ite (measurableSet_le hw1 hw0)
    ((measurable_l1L2Prox 0 (lam / β₂) α 0).comp hw_meas)
    ((measurable_l1L2Prox 0 (lam / β₂) α 1).comp hw_meas)

private lemma measurable_probeMaskMul_comp {α₀ : Type*} [MeasurableSpace α₀] {m n : ℕ}
    (S : Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    {fω : α₀ → EuclideanSpace ℂ (Fin (m * m))} {fz : α₀ → EuclideanSpace ℂ (Fin (n * n))}
    (hω : Measurable fω) (hz : Measurable fz) :
    Measurable (fun a ↦ probeMaskMul S (fω a) (fz a)) := by
  have hfn : (fun a ↦ probeMaskMul S (fω a) (fz a)) =
      fun a ↦ WithLp.toLp 2 (fun k ↦ fω a k * maskMul S (fz a) k) := by ext a k; rfl
  rw [hfn]
  refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun k ↦ ?_)
  exact ((PiLp.continuous_apply 2 (fun _ : Fin (m * m) ↦ ℂ) k).measurable.comp hω).mul
    ((PiLp.continuous_apply 2 (fun _ : Fin (m * m) ↦ ℂ) k).measurable.comp
      ((maskMul S).continuous.measurable.comp hz))

private lemma measurable_sub_smul_comp {α₀ : Type*} [MeasurableSpace α₀] {d : ℕ} (c : ℝ)
    {f g : α₀ → EuclideanSpace ℂ (Fin d)} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a ↦ f a - c • g a) := by
  have hfn : (fun a ↦ f a - c • g a) =
      fun a ↦ WithLp.toLp 2 (fun k : Fin d ↦ f a k - (c : ℂ) * g a k) := by
    ext a k; simp [Complex.real_smul]
  rw [hfn]
  refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun k ↦ ?_)
  exact ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℂ) k).measurable.comp hf).sub
    (measurable_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℂ) k).measurable.comp hg))

private lemma measurable_add_smul_sub_comp {α₀ : Type*} [MeasurableSpace α₀] {d : ℕ} (c : ℝ)
    {f g h : α₀ → EuclideanSpace ℂ (Fin d)}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
    Measurable (fun a ↦ f a + c • (g a - h a)) := by
  have hfn : (fun a ↦ f a + c • (g a - h a)) =
      fun a ↦ WithLp.toLp 2 (fun k : Fin d ↦ f a k + (c : ℂ) * (g a k - h a k)) := by
    ext a k; simp [Complex.real_smul]
  rw [hfn]
  refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun k ↦ ?_)
  have fk := (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℂ) k).measurable.comp hf
  have gk := (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℂ) k).measurable.comp hg
  have hk := (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℂ) k).measurable.comp hh
  exact fk.add (measurable_const.mul (gk.sub hk))

private lemma measurable_stepStageU (m n N : ℕ) [NeZero m] (c₀ : ℂ) (metric : FidelityMetric)
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ) (d : Fin N → Fin (m * m) → ℝ) (β₁ : ℝ)
    (B : Finset (Fin N)) : Measurable (stepStageU m n N c₀ metric S d β₁ B) := by
  refine measurable_admmPoint_mk ?_ measurable_admmPoint_ω measurable_admmPoint_v
    measurable_admmPoint_z measurable_admmPoint_Λ measurable_admmPoint_y
  refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun j ↦ ?_)
  let fam := fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m))
  by_cases hj : j ∈ B
  · simp only [hj, ↓reduceIte]
    have hpm := (dftEquiv m).continuous.measurable.comp
      (measurable_probeMaskMul_comp (S j)
        (measurable_admmPoint_ω (N := N)) (measurable_admmPoint_z (N := N)))
    have hΛj := (PiLp.continuous_apply 2 fam j).measurable.comp (measurable_admmPoint_Λ (n := n))
    exact (measurable_uUpdateVec c₀ metric β₁ (d j)).comp
      (measurable_sub_smul_comp β₁⁻¹ hpm hΛj)
  · simp only [hj, ↓reduceIte]
    exact (PiLp.continuous_apply 2 fam j).measurable.comp (measurable_admmPoint_u (n := n))

private lemma measurable_stepStageOmegaV (m n N : ℕ) [NeZero n] (blind : Bool) (lam α β₂ δω : ℝ)
    {gOmega : OmegaEstimator m n N} {B : Finset (Fin N)}
    (hgOmega : Measurable (fun pt : ADMMPoint m n N ↦ gOmega B pt.u pt.ω pt.v pt.z pt.Λ pt.y)) :
    Measurable (stepStageOmegaV m n N blind lam α β₂ δω gOmega B) := by
  cases blind with
  | false =>
    exact measurable_admmPoint_mk measurable_admmPoint_u measurable_admmPoint_ω
      (measurable_vUpdate lam α β₂ measurable_admmPoint_z measurable_admmPoint_y)
      measurable_admmPoint_z measurable_admmPoint_Λ measurable_admmPoint_y
  | true =>
    exact measurable_admmPoint_mk measurable_admmPoint_u
      (measurable_sub_smul_comp δω measurable_admmPoint_ω hgOmega)
      (measurable_vUpdate lam α β₂ measurable_admmPoint_z measurable_admmPoint_y)
      measurable_admmPoint_z measurable_admmPoint_Λ measurable_admmPoint_y

private lemma measurable_stepStageZ (m n N : ℕ) (δz : ℝ) {gZ : ZEstimator m n N}
    {B : Finset (Fin N)}
    (hgZ : Measurable (fun pt : ADMMPoint m n N ↦ gZ B pt.u pt.ω pt.v pt.z pt.Λ pt.y)) :
    Measurable (stepStageZ m n N δz gZ B) :=
  measurable_admmPoint_mk measurable_admmPoint_u measurable_admmPoint_ω
    measurable_admmPoint_v
    (measurable_sub_smul_comp δz measurable_admmPoint_z hgZ)
    measurable_admmPoint_Λ measurable_admmPoint_y

private lemma measurable_stepStageDual (m n N : ℕ) [NeZero m] [NeZero n]
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ) (β₁ β₂ : ℝ)
    (B : Finset (Fin N)) : Measurable (stepStageDual m n N S β₁ β₂ B) := by
  let famU := fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m))
  let famV := fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n))
  have hfy : Measurable (fun pt : ADMMPoint m n N ↦ pt.y + β₂ • (pt.v - grad2D n pt.z)) := by
    have hfn : (fun pt : ADMMPoint m n N ↦ pt.y + β₂ • (pt.v - grad2D n pt.z)) =
        fun pt ↦ WithLp.toLp 2 fun c : Fin 2 ↦
          pt.y c + β₂ • (pt.v c - grad2D n pt.z c) := by ext pt c i; rfl
    rw [hfn]
    refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun c ↦ ?_)
    exact measurable_add_smul_sub_comp β₂
      ((PiLp.continuous_apply 2 famV c).measurable.comp measurable_admmPoint_y)
      ((PiLp.continuous_apply 2 famV c).measurable.comp measurable_admmPoint_v)
      ((PiLp.continuous_apply 2 famV c).measurable.comp
        ((grad2D n).continuous.measurable.comp measurable_admmPoint_z))
  refine measurable_admmPoint_mk measurable_admmPoint_u measurable_admmPoint_ω
    measurable_admmPoint_v measurable_admmPoint_z ?_ hfy
  refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun j ↦ ?_)
  by_cases hj : j ∈ B
  · simp only [hj, ↓reduceIte]
    have hΛj := (PiLp.continuous_apply 2 famU j).measurable.comp (measurable_admmPoint_Λ (n := n))
    have huj := (PiLp.continuous_apply 2 famU j).measurable.comp (measurable_admmPoint_u (n := n))
    have hpm := (dftEquiv m).continuous.measurable.comp
      (measurable_probeMaskMul_comp (S j)
        (measurable_admmPoint_ω (N := N)) (measurable_admmPoint_z (N := N)))
    exact measurable_add_smul_sub_comp β₁ hΛj huj hpm
  · simp only [hj, ↓reduceIte]
    exact (PiLp.continuous_apply 2 famU j).measurable.comp (measurable_admmPoint_Λ (n := n))

/-- Joint Borel measurability of `admmStep` when `gOmega` and `gZ` are measurable on `ADMMPoint`
for each fixed mini-batch `B : Finset (Fin N)`. -/
theorem measurable_admmStep (m n N : ℕ) [NeZero m] [NeZero n] (blind : Bool) (c₀ : ℂ)
    (metric : FidelityMetric) (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    (d : Fin N → Fin (m * m) → ℝ) (lam α β₁ β₂ δω δz : ℝ)
    {gOmega : OmegaEstimator m n N} {gZ : ZEstimator m n N}
    (hgOmega : ∀ B, Measurable (fun pt : ADMMPoint m n N ↦ gOmega B pt.u pt.ω pt.v pt.z pt.Λ pt.y))
    (hgZ : ∀ B, Measurable (fun pt : ADMMPoint m n N ↦ gZ B pt.u pt.ω pt.v pt.z pt.Λ pt.y)) :
    Measurable (fun p : Finset (Fin N) × ADMMPoint m n N ↦
      admmStep m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ p.1 p.2) := by
  refine measurable_from_prod_countable_right fun B ↦ ?_
  change Measurable (admmStep m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ B)
  rw [admmStep_eq_stages]
  exact (measurable_stepStageDual m n N S β₁ β₂ B).comp
    ((measurable_stepStageZ m n N δz (hgZ B)).comp
      ((measurable_stepStageOmegaV m n N blind lam α β₂ δω (hgOmega B)).comp
        (measurable_stepStageU m n N c₀ metric S d β₁ B)))

/-- Adaptedness of the stochastic ADMM iterate sequence: at step `t`, `admmRun ... t` is measurable
with respect to `batchFiltration batch hbatch t = σ(batch 0, ..., batch (t - 1))`. -/
theorem measurable_admmRun_batchFiltration {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (m n N : ℕ) [NeZero m] [NeZero n] (blind : Bool) (c₀ : ℂ) (metric : FidelityMetric)
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    (d : Fin N → Fin (m * m) → ℝ) (lam α β₁ β₂ : ℝ) (δω δz : ℕ → ℝ)
    {gOmega : ℕ → OmegaEstimator m n N} {gZ : ℕ → ZEstimator m n N}
    (hgOmega : ∀ t B,
      Measurable (fun pt : ADMMPoint m n N ↦ gOmega t B pt.u pt.ω pt.v pt.z pt.Λ pt.y))
    (hgZ : ∀ t B,
      Measurable (fun pt : ADMMPoint m n N ↦ gZ t B pt.u pt.ω pt.v pt.z pt.Λ pt.y))
    (batch : ℕ → Ω₀ → Finset (Fin N)) (hbatch : ∀ t, Measurable (batch t))
    (pt₀ : ADMMPoint m n N) (t : ℕ) :
    Measurable[batchFiltration batch hbatch t]
      (admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    have hstep := measurable_admmStep m n N blind c₀ metric S d lam α β₁ β₂ (δω t) (δz t)
      (hgOmega t) (hgZ t)
    have hb := measurable_batch_batchFiltration_succ batch hbatch t
    have hpt := ih.mono ((batchFiltration batch hbatch).mono (Nat.le_succ t)) le_rfl
    exact hstep.comp (hb.prodMk hpt)

/-- Uniform positive lower bound along IPM `u`-iterates: for every `t`, `j`, `k`, if `0 ≤ d j k`,
`‖c₀‖ = 1`, and `0 < β₁`, then
`min ‖pt₀.u j k‖ √(d j k / (1 + β₁)) ≤ ‖(admmRun ... t ω₀).u j k‖`. -/
theorem norm_admmRun_u_ge_of_ipm {Ω₀ : Type*} (m n N : ℕ) [NeZero m] [NeZero n]
    (blind : Bool) {c₀ : ℂ} (hc₀ : ‖c₀‖ = 1) (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    {d : Fin N → Fin (m * m) → ℝ} (hd : ∀ j k, 0 ≤ d j k) (lam α : ℝ) {β₁ : ℝ} (hβ₁ : 0 < β₁)
    (β₂ : ℝ) (δω δz : ℕ → ℝ) (gOmega : ℕ → OmegaEstimator m n N) (gZ : ℕ → ZEstimator m n N)
    (batch : ℕ → Ω₀ → Finset (Fin N)) (pt₀ : ADMMPoint m n N)
    (t : ℕ) (ω₀ : Ω₀) (j : Fin N) (k : Fin (m * m)) :
    min ‖pt₀.u j k‖ (Real.sqrt (d j k / (1 + β₁))) ≤
      ‖(admmRun m n N blind c₀ .ipm S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).u j k‖ := by
  induction t with
  | zero => exact min_le_left _ _
  | succ t ih =>
    rw [admmRun_succ]; dsimp only [admmStep]; rw [PiLp.toLp_apply]
    by_cases hj : j ∈ batch t ω₀
    · simp only [hj, ↓reduceIte, uUpdateVec_apply, uUpdateScalar_def]
      set pt := admmRun m n N blind c₀ .ipm S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀
      set w := (dftEquiv m (probeMaskMul (S j) pt.ω pt.z) - β₁⁻¹ • pt.Λ j) k
      have hsgn : ‖sgnWith c₀ w‖ = 1 := by
        by_cases hw0 : w = 0
        · simp [hw0, hc₀]
        · exact norm_sgnWith_of_ne_zero c₀ hw0
      rw [norm_mul, Complex.norm_real, hsgn, mul_one,
        Real.norm_of_nonneg (uUpdateRadius_nonneg .ipm hβ₁ (hd j k) (norm_nonneg _))]
      exact (min_le_right _ _).trans (uUpdateRadius_ipm_ge_sqrt_div hβ₁ (hd j k) (norm_nonneg _))
    · simp only [hj, ↓reduceIte]; exact ih

/-- Domain preservation for IPM: if `pt₀.u j k ≠ 0` whenever `0 < d j k`, then every iterate
`(admmRun ... t ω₀).u j k` remains nonzero whenever `0 < d j k`. -/
theorem admmRun_u_ne_zero_of_ipm {Ω₀ : Type*} (m n N : ℕ) [NeZero m] [NeZero n]
    (blind : Bool) {c₀ : ℂ} (hc₀ : ‖c₀‖ = 1) (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    {d : Fin N → Fin (m * m) → ℝ} (hd : ∀ j k, 0 ≤ d j k) (lam α : ℝ) {β₁ : ℝ} (hβ₁ : 0 < β₁)
    (β₂ : ℝ) (δω δz : ℕ → ℝ) (gOmega : ℕ → OmegaEstimator m n N) (gZ : ℕ → ZEstimator m n N)
    (batch : ℕ → Ω₀ → Finset (Fin N)) (pt₀ : ADMMPoint m n N)
    (hinit : ∀ j k, 0 < d j k → pt₀.u j k ≠ 0) (t : ℕ) (ω₀ : Ω₀)
    {j : Fin N} {k : Fin (m * m)} (hd_pos : 0 < d j k) :
    (admmRun m n N blind c₀ .ipm S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).u j k ≠ 0 := by
  have hle := norm_admmRun_u_ge_of_ipm m n N blind hc₀ S hd lam α hβ₁ β₂ δω δz
    gOmega gZ batch pt₀ t ω₀ j k
  have hpos : 0 < min ‖pt₀.u j k‖ (Real.sqrt (d j k / (1 + β₁))) :=
    lt_min (norm_pos_iff.mpr (hinit j k hd_pos)) (Real.sqrt_pos.mpr (div_pos hd_pos (by linarith)))
  exact norm_pos_iff.mp (hpos.trans_le hle)

/-- Concrete non-vacuity check on `m = 1, n = 2, N = 4` verifying joint satisfiability of
`IsBinarySubwindowMask`, `FullScanCoverage`, and well-definedness of `admmInit`. -/
theorem exists_nonempty_admmRun_witness :
    ∃ (S : Fin 4 → Matrix (Fin (1 * 1)) (Fin (2 * 2)) ℝ) (pt₀ : ADMMPoint 1 2 4),
      (∀ j : Fin 4, IsBinarySubwindowMask (S j)) ∧ FullScanCoverage S ∧
      (∀ i : Fin (2 * 2), (scanIndicesAtPixel S i).Nonempty) ∧
      pt₀.u = pt₀.Λ ∧ pt₀.y = grad2D 2 pt₀.z := by
  let S : Fin 4 → Matrix (Fin (1 * 1)) (Fin (2 * 2)) ℝ :=
    fun j ↦ Matrix.of fun _ q ↦ if q.val = j.val then 1 else 0
  have hcov : FullScanCoverage S := fun i ↦ ⟨⟨i.val, i.isLt⟩, by
    dsimp [S]; rw [Fintype.sum_unique]; simp⟩
  refine ⟨S, admmInit 1 2 4 0 0 0, fun j ↦ ⟨fun p q ↦ ?_, fun p ↦ ?_, fun q ↦ ?_⟩, hcov,
    fun i ↦ nonempty_scanIndicesAtPixel_of_fullScanCoverage hcov i, rfl, rfl⟩
  · dsimp [S]; split_ifs <;> simp
  · dsimp [S]
    rw [Finset.sum_eq_single ⟨j.val, j.isLt⟩
      (fun q _ hne ↦ ite_eq_right_iff.mpr fun hv ↦ (hne (Fin.ext hv)).elim)
      (fun hnot ↦ (hnot (Finset.mem_univ _)).elim)]
    simp
  · dsimp [S]; rw [Fintype.sum_unique]; split_ifs <;> norm_num

end ADMMIteration

end Papers.arxiv_2301_02386
