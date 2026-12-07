module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sören von der Gracht, Eddie Nijholt, Bob
   Rink, "Higher order interactions lead to "reluctant" synchrony breaking", arXiv:2311.17186,
   https://arxiv.org/abs/2311.17186, DOI: https://doi.org/10.1098/rspa.2023.0945. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2311_17186.CascadeStability
public import Papers.arxiv_2311_17186.FirstExampleNet
public import Papers.arxiv_2311_17186.PuiseuxAsymptotics

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Uniform-Slot Dyadic Cores and Trigonometric Auxiliary Realizations

Formalizes the reusable uniform-slot dyadic core hypernetwork API, the shared trigonometric
auxiliary nonlinearity and its universal cubic Vandermonde splitting law, and the exact locally
asymptotically stable synchronous and reluctant branches of the five-node trigonometric-quadratic
system from Section 2 of Sören von der Gracht, Eddie Nijholt, and Bob Rink, *Higher order
interactions lead to "reluctant" synchrony breaking* (`arXiv:2311.17186v3`), under standard Lean
axioms.

## Main declarations

- **Uniform-slot dyadic hypernetwork API**: `Hypernetwork.slotDyadicNet`, `Hypernetwork.slotHRel`,
  `Hypernetwork.slotIncomingEquiv`, `Hypernetwork.isTypeConsistent_slotDyadicNet`,
  `Hypernetwork.slotCoreExtract`, `Hypernetwork.slotCoreResponse`,
  `Hypernetwork.slotCoreParamResponse`, `Hypernetwork.slotDyadicNet_paramScalarField_apply`,
  `Hypernetwork.slotDyadicNet_scalarField_apply`,
  `Hypernetwork.isAdmissibleParamScalarField_slotCoreParamResponse`,
  `Hypernetwork.exists_slotCoreResponse_of_isAdmissibleScalarField`.
- **Trigonometric auxiliary nonlinearity and Vandermonde splitting**: `Hypernetwork.trigKernel`,
  `Hypernetwork.contDiff_trigKernel`, `Hypernetwork.trigKernel_eq_sqrt_two_mul_sin`,
  `Hypernetwork.trigKernel_sub_cubic_isBigO`, `Hypernetwork.trigKernel_sub_quad_isBigO`,
  `Hypernetwork.trigPairAuxResponse`, `Hypernetwork.trigSliceAuxResponse`,
  `Hypernetwork.trigEquilY0`, `Hypernetwork.trigEquilY1`, `Hypernetwork.trigEquilY`,
  `Hypernetwork.isAsympStableEquilibrium_augParamScalarField_trigSliceAuxResponse_iff`,
  `Hypernetwork.trigEquilY_diff_sub_vandermonde_isBigO_reluctant`,
  `Hypernetwork.trigEquilY_diff_sub_vandermonde_isBigO`.
- **Trigonometric-quadratic five-node realization**: `Hypernetwork.firstExPlotG`,
  `Hypernetwork.firstExPlotField`, `Hypernetwork.firstExPlotSyncBranch`,
  `Hypernetwork.firstExPlotReluctantCore`, `Hypernetwork.firstExPlotReluctantBranch`,
  `Hypernetwork.isAsympStableEquilibrium_firstExPlotSyncBranch`,
  `Hypernetwork.isAsympStableEquilibrium_firstExPlotReluctantBranch`,
  `Hypernetwork.firstExPlotReluctantBranch_asymptotics`.

## Source correspondence

- Section 2 trigonometric-quadratic five-node realization (`arXiv:2311.17186v3`, `main.tex`
  lines 301–336): `Hypernetwork.firstExPlotG`, `Hypernetwork.trigKernel`,
  `Hypernetwork.trigPairAuxResponse`, `Hypernetwork.firstExPlotField`,
  `Hypernetwork.isAsympStableEquilibrium_firstExPlotSyncBranch`,
  `Hypernetwork.isAsympStableEquilibrium_firstExPlotReluctantBranch`,
  `Hypernetwork.firstExPlotReluctantBranch_asymptotics`.
- Section 5 shared trigonometric auxiliary nonlinearity (`arXiv:2311.17186v3`, `main.tex` lines
  818–825):
  `Hypernetwork.trigKernel_eq_sqrt_two_mul_sin`, `Hypernetwork.trigSliceAuxResponse`,
  `Hypernetwork.isAsympStableEquilibrium_augParamScalarField_trigSliceAuxResponse_iff`,
  `Hypernetwork.trigEquilY_diff_sub_vandermonde_isBigO_reluctant`.

## Formalization Notes

None.
-/

public section

open Filter Finset Asymptotics
open scoped ContDiff Topology BigOperators

namespace Papers.arxiv_2311_17186.Hypernetwork

private lemma fin2_cases {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i, P i
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1

private lemma fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i, P i
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2

/-! ### 1. Uniform-Slot Dyadic Core Hypernetworks -/

section SlotDyadic

/-- Uniform-slot dyadic hypernetwork on `Fin n` with `m` typed incoming arrow slots at each
vertex: pair `(v, c) : Fin n × Fin m` is the order-1 edge of slot color `c` targeting `v` with
source `src v c`. -/
@[expose]
def slotDyadicNet {n m : ℕ} (src : Fin n → Fin m → Fin n) :
    Hypernetwork (Fin n) (Fin n × Fin m) where
  order _ := 1
  order_pos _ := Nat.zero_lt_one
  source e _ := src e.1 e.2
  target e := e.1

theorem slotDyadicNet_def {n m : ℕ} (src : Fin n → Fin m → Fin n) :
    slotDyadicNet src =
      { order := fun _ ↦ 1, order_pos := fun _ ↦ Nat.zero_lt_one,
        source := fun e _ ↦ src e.1 e.2, target := Prod.fst } := by rfl
@[simp, grind =] theorem slotDyadicNet_order {n m : ℕ} (src : Fin n → Fin m → Fin n)
    (e : Fin n × Fin m) : (slotDyadicNet src).order e = 1 := by rfl
@[simp] theorem slotDyadicNet_source {n m : ℕ} (src : Fin n → Fin m → Fin n) (e : Fin n × Fin m)
    (i : Fin 1) : (slotDyadicNet src).source e i = src e.1 e.2 := by rfl
@[simp, grind =] theorem slotDyadicNet_target {n m : ℕ} (src : Fin n → Fin m → Fin n)
    (e : Fin n × Fin m) : (slotDyadicNet src).target e = e.1 := by rfl

/-- Slot-color equivalence relation on `Fin n × Fin m`: two dyadic edges share a type iff they
occupy the same slot index `e₁.2 = e₂.2`. -/
def slotHRel (n m : ℕ) : Setoid (Fin n × Fin m) where
  r e₁ e₂ := e₁.2 = e₂.2
  iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
theorem slotHRel_def (n m : ℕ) (e₁ e₂ : Fin n × Fin m) :
    slotHRel n m e₁ e₂ = (e₁.2 = e₂.2) := by rfl
@[simp, grind =] theorem slotHRel_iff {n m : ℕ} {e₁ e₂ : Fin n × Fin m} :
    slotHRel n m e₁ e₂ ↔ e₁.2 = e₂.2 := by rfl

/-- Canonical bijection identifying `Fin m` with incoming edges at vertex `v` in
`slotDyadicNet src`. -/
def slotIncomingEquiv {n m : ℕ} (src : Fin n → Fin m → Fin n) (v : Fin n) :
    Fin m ≃ (slotDyadicNet src).IncomingEdge v where
  toFun c := ⟨(v, c), rfl⟩
  invFun h := h.1.2
  left_inv _ := rfl
  right_inv h := Subtype.ext (Prod.ext h.2.symm rfl)
@[simp, grind =] theorem slotIncomingEquiv_apply {n m : ℕ} (src : Fin n → Fin m → Fin n)
    (v : Fin n) (c : Fin m) : (slotIncomingEquiv src v c).1 = (v, c) := by rfl

/-- Type consistency of `(slotDyadicNet src, ⊤, slotHRel n m)`. -/
theorem isTypeConsistent_slotDyadicNet {n m : ℕ} (src : Fin n → Fin m → Fin n) :
    (slotDyadicNet src).IsTypeConsistent ⊤ (slotHRel n m) where
  incoming_equiv {_ _} _ :=
    ⟨(slotIncomingEquiv src _).symm.trans (slotIncomingEquiv src _), fun _ ↦ slotHRel_iff.mpr rfl⟩
  order_eq {_ _} _ := rfl
  source_rel {_ _} _ _ := trivial

/-- Extraction of the `m`-slot scalar input tuple at vertex `v` in `slotDyadicNet src`. -/
def slotCoreExtract {n m : ℕ} (src : Fin n → Fin m → Fin n) (v : Fin n)
    (U : (slotDyadicNet src).ScalarInput v) : Fin m → ℝ :=
  fun c ↦ U (slotIncomingEquiv src v c) ⟨0, Nat.zero_lt_one⟩
theorem slotCoreExtract_def {n m : ℕ} (src : Fin n → Fin m → Fin n) (v : Fin n)
    (U : (slotDyadicNet src).ScalarInput v) :
    slotCoreExtract src v U = fun c ↦ U (slotIncomingEquiv src v c) ⟨0, Nat.zero_lt_one⟩ := by rfl
@[simp, grind =] theorem slotCoreExtract_apply {n m : ℕ} (src : Fin n → Fin m → Fin n) (v : Fin n)
    (U : (slotDyadicNet src).ScalarInput v) (c : Fin m) :
    slotCoreExtract src v U c = U (slotIncomingEquiv src v c) ⟨0, Nat.zero_lt_one⟩ := by rfl

/-- Non-parametric scalar response family on `slotDyadicNet src` induced by
`g : (Fin m → ℝ) → ℝ`. -/
def slotCoreResponse {n m : ℕ} (src : Fin n → Fin m → Fin n) (g : (Fin m → ℝ) → ℝ) :
    (slotDyadicNet src).ScalarResponseFamily := fun v U ↦ g (slotCoreExtract src v U)
theorem slotCoreResponse_def {n m : ℕ} (src : Fin n → Fin m → Fin n) (g : (Fin m → ℝ) → ℝ) :
    slotCoreResponse src g = fun v U ↦ g (slotCoreExtract src v U) := by rfl
@[simp, grind =] theorem slotCoreResponse_apply {n m : ℕ} (src : Fin n → Fin m → Fin n)
    (g : (Fin m → ℝ) → ℝ) (v : Fin n) (U : (slotDyadicNet src).ScalarInput v) :
    slotCoreResponse src g v U = g (slotCoreExtract src v U) := by rfl

/-- Parametric scalar response family on `slotDyadicNet src` induced by
`G : (Fin m → ℝ) × ℝ → ℝ`. -/
def slotCoreParamResponse {n m : ℕ} (src : Fin n → Fin m → Fin n) (G : (Fin m → ℝ) × ℝ → ℝ) :
    (slotDyadicNet src).ScalarParamResponseFamily := fun v p ↦ G (slotCoreExtract src v p.1, p.2)
theorem slotCoreParamResponse_def {n m : ℕ} (src : Fin n → Fin m → Fin n)
    (G : (Fin m → ℝ) × ℝ → ℝ) :
    slotCoreParamResponse src G = fun v p ↦ G (slotCoreExtract src v p.1, p.2) := by rfl
@[simp, grind =] theorem slotCoreParamResponse_apply {n m : ℕ} (src : Fin n → Fin m → Fin n)
    (G : (Fin m → ℝ) × ℝ → ℝ) (v : Fin n) (p : (slotDyadicNet src).ScalarInput v × ℝ) :
    slotCoreParamResponse src G v p = G (slotCoreExtract src v p.1, p.2) := by rfl

private theorem slotIncoming_unique {n m : ℕ} {src : Fin n → Fin m → Fin n} {v w : Fin n}
    (α : (slotDyadicNet src).IncomingEdge v ≃ (slotDyadicNet src).IncomingEdge w)
    (hα : ∀ h, slotHRel n m h.1 (α h).1) (c : Fin m) :
    α (slotIncomingEquiv src v c) = slotIncomingEquiv src w c := by
  have hc : (α (slotIncomingEquiv src v c)).1.2 = c :=
    (slotHRel_iff.mp (hα (slotIncomingEquiv src v c))).symm
  exact Subtype.ext (Prod.ext (α (slotIncomingEquiv src v c)).2 hc)

/-- Bijection symmetry of `slotCoreResponse src g` on `slotDyadicNet src`. -/
theorem isScalarSymmetricResponse_slotCoreResponse {n m : ℕ} (src : Fin n → Fin m → Fin n)
    (g : (Fin m → ℝ) → ℝ) :
    (slotDyadicNet src).IsScalarSymmetricResponse ⊤ (slotHRel n m)
      (isTypeConsistent_slotDyadicNet src) (slotCoreResponse src g) := by
  rw [isScalarSymmetricResponse_iff]; intro v w _ α hα U
  simp only [slotCoreResponse_apply]; congr 1; ext c
  simp only [slotCoreExtract_apply, pullbackScalarInput_apply]
  have hcast : ∀ (e₁ e₂ : (slotDyadicNet src).IncomingEdge w) (_ : e₁ = e₂)
      (hm : 1 = (slotDyadicNet src).order e₁.1),
      U e₁ (Fin.cast hm ⟨0, Nat.zero_lt_one⟩) = U e₂ ⟨0, Nat.zero_lt_one⟩ := by
    rintro _ _ rfl _; rfl
  exact (hcast _ _ (slotIncoming_unique α hα c) _).symm

/-- Bijection symmetry of `slotCoreParamResponse src G` on `slotDyadicNet src`. -/
theorem isParamScalarSymmetricResponse_slotCoreParamResponse {n m : ℕ}
    (src : Fin n → Fin m → Fin n) (G : (Fin m → ℝ) × ℝ → ℝ) :
    (slotDyadicNet src).IsParamScalarSymmetricResponse ⊤ (slotHRel n m)
      (isTypeConsistent_slotDyadicNet src) (slotCoreParamResponse src G) := by
  rw [isParamScalarSymmetricResponse_iff]; intro v w hvw α hα U lam
  exact isScalarSymmetricResponse_iff.mp
    (isScalarSymmetricResponse_slotCoreResponse src (fun u ↦ G (u, lam))) hvw α hα U

/-- Smoothness of `slotCoreResponse src g` from `ContDiff ℝ ∞ g`. -/
theorem isSmoothScalarResponse_slotCoreResponse {n m : ℕ} (src : Fin n → Fin m → Fin n)
    {g : (Fin m → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g) :
    (slotDyadicNet src).IsSmoothScalarResponse (slotCoreResponse src g) := by
  classical
  rw [isSmoothScalarResponse_iff]; intro v
  refine hg.comp (contDiff_pi.mpr fun c ↦ ?_)
  exact (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) ⟨0, Nat.zero_lt_one⟩).comp
    (contDiff_apply ℝ (fun e : (slotDyadicNet src).IncomingEdge v ↦
      Fin ((slotDyadicNet src).order e.1) → ℝ) (slotIncomingEquiv src v c))

/-- Joint smoothness of `slotCoreParamResponse src G` from `ContDiff ℝ ∞ G`. -/
theorem isSmoothParamScalarResponse_slotCoreParamResponse {n m : ℕ} (src : Fin n → Fin m → Fin n)
    {G : (Fin m → ℝ) × ℝ → ℝ} (hG : ContDiff ℝ ∞ G) :
    (slotDyadicNet src).IsSmoothParamScalarResponse (slotCoreParamResponse src G) := by
  classical
  rw [isSmoothParamScalarResponse_iff]; intro v
  refine hG.comp (ContDiff.prodMk (contDiff_pi.mpr fun c ↦ ?_) contDiff_snd)
  exact (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) ⟨0, Nat.zero_lt_one⟩).comp
    ((contDiff_apply ℝ (fun e : (slotDyadicNet src).IncomingEdge v ↦
      Fin ((slotDyadicNet src).order e.1) → ℝ) (slotIncomingEquiv src v c)).comp contDiff_fst)

/-- Coordinate evaluation of `(slotDyadicNet src).paramScalarField` for `slotCoreParamResponse`. -/
theorem slotDyadicNet_paramScalarField_apply {n m : ℕ}
    (src : Fin n → Fin m → Fin n) (G : (Fin m → ℝ) × ℝ → ℝ) (x : Fin n → ℝ) (lam : ℝ)
    (v : Fin n) :
    (slotDyadicNet src).paramScalarField (slotCoreParamResponse src G) x lam v =
      G (fun c ↦ x (src v c), lam) := by
  rw [paramScalarField_apply, slotCoreParamResponse_apply]; rfl

/-- Coordinate evaluation of `(slotDyadicNet src).scalarField` for `slotCoreResponse`. -/
theorem slotDyadicNet_scalarField_apply {n m : ℕ} (src : Fin n → Fin m → Fin n)
    (g : (Fin m → ℝ) → ℝ) (x : Fin n → ℝ) (v : Fin n) :
    (slotDyadicNet src).scalarField (slotCoreResponse src g) x v =
      g (fun c ↦ x (src v c)) := by
  rw [scalarField_apply, slotCoreResponse_apply]; rfl

/-- Admissibility of `(slotDyadicNet src).paramScalarField (slotCoreParamResponse src G)` for any
smooth `G : (Fin m → ℝ) × ℝ → ℝ`. -/
theorem isAdmissibleParamScalarField_slotCoreParamResponse {n m : ℕ} (src : Fin n → Fin m → Fin n)
    {G : (Fin m → ℝ) × ℝ → ℝ} (hG : ContDiff ℝ ∞ G) :
    (slotDyadicNet src).IsAdmissibleParamScalarField ⊤ (slotHRel n m)
      (isTypeConsistent_slotDyadicNet src)
      ((slotDyadicNet src).paramScalarField (slotCoreParamResponse src G)) :=
  ⟨slotCoreParamResponse src G, isParamScalarSymmetricResponse_slotCoreParamResponse src G,
    isSmoothParamScalarResponse_slotCoreParamResponse src hG, rfl⟩

/-- Converse representation of admissible non-parametric scalar vector fields on a nonempty
`slotDyadicNet src`: every admissible `f` arises from a smooth `g : (Fin m → ℝ) → ℝ`. -/
theorem exists_slotCoreResponse_of_isAdmissibleScalarField {n m : ℕ} (hn : 0 < n)
    (src : Fin n → Fin m → Fin n) {f : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : (slotDyadicNet src).IsAdmissibleScalarField ⊤ (slotHRel n m)
      (isTypeConsistent_slotDyadicNet src) f) :
    ∃ g : (Fin m → ℝ) → ℝ, ContDiff ℝ ∞ g ∧
      f = (slotDyadicNet src).scalarField (slotCoreResponse src g) := by
  classical
  rcases hf with ⟨F, hsym, hsmooth, rfl⟩
  let v₀ : Fin n := ⟨0, hn⟩
  let g : (Fin m → ℝ) → ℝ := fun u ↦ F v₀ (fun e _ ↦ u e.1.2)
  have hg_smooth : ContDiff ℝ ∞ g :=
    (hsmooth.contDiff v₀).comp (contDiff_pi.mpr fun e ↦ contDiff_pi.mpr fun _ ↦
      contDiff_apply ℝ (fun _ : Fin m ↦ ℝ) e.1.2)
  refine ⟨g, hg_smooth, ?_⟩
  ext x v
  let α : (slotDyadicNet src).IncomingEdge v₀ ≃ (slotDyadicNet src).IncomingEdge v :=
    (slotIncomingEquiv src v₀).symm.trans (slotIncomingEquiv src v)
  have hα : ∀ e, slotHRel n m e.1 (α e).1 := fun _ ↦ slotHRel_iff.mpr rfl
  rw [scalarField_apply, slotDyadicNet_scalarField_apply,
    isScalarSymmetricResponse_iff.mp hsym (show (⊤ : Setoid (Fin n)) v₀ v from trivial) α hα]
  rfl

end SlotDyadic

/-! ### 2. Shared Trigonometric Auxiliary Nonlinearity and Universal Vandermonde Splitting -/

section TrigAux

private lemma eventually_pos_nhdsGT : ∀ᶠ lam : ℝ in 𝓝[>] (0 : ℝ), 0 < lam :=
  eventually_mem_nhdsWithin

private lemma tendsto_rpow_nhdsGT {r : ℝ} (hr : 0 < r) :
    Tendsto (fun lam : ℝ ↦ lam ^ r) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  simpa [Real.zero_rpow hr.ne'] using
    (Real.continuousAt_rpow_const 0 r (Or.inr hr.le)).tendsto.mono_left nhdsWithin_le_nhds

private lemma isLittleO_rpow_lt {p q : ℝ} (hpq : p < q) :
    (fun lam : ℝ ↦ lam ^ q) =o[𝓝[>] (0 : ℝ)] (fun lam : ℝ ↦ lam ^ p) :=
  isLittleO_of_tendsto'
    (eventually_pos_nhdsGT.mono fun _ hlam h0 ↦ absurd h0 (Real.rpow_pos_of_pos hlam p).ne')
    ((tendsto_rpow_nhdsGT (sub_pos.mpr hpq)).congr' <|
      eventually_pos_nhdsGT.mono fun _ hlam ↦ Real.rpow_sub hlam q p)

/-- Trigonometric scalar kernel $h(x) = \sin x + \cos x - 1$ used in the auxiliary response. -/
noncomputable def trigKernel (x : ℝ) : ℝ := Real.sin x + Real.cos x - 1

theorem trigKernel_def (x : ℝ) : trigKernel x = Real.sin x + Real.cos x - 1 := by rfl
@[simp, grind =] theorem trigKernel_zero : trigKernel 0 = 0 := by simp [trigKernel_def]

/-- Smoothness (`ContDiff ℝ ∞`) of `trigKernel`. -/
theorem contDiff_trigKernel : ContDiff ℝ ∞ trigKernel :=
  (Real.contDiff_sin.add Real.contDiff_cos).sub contDiff_const

/-- Phase-shifted sine identity $\sin x + \cos x - 1 = \sqrt{2}\sin(x + \pi / 4) - 1$. -/
theorem trigKernel_eq_sqrt_two_mul_sin (x : ℝ) :
    trigKernel x = Real.sqrt 2 * Real.sin (x + Real.pi / 4) - 1 := by
  rw [trigKernel_def, Real.sin_add, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  calc Real.sin x + Real.cos x - 1
      = (Real.sqrt 2 * Real.sqrt 2) / 2 * Real.sin x +
          (Real.sqrt 2 * Real.sqrt 2) / 2 * Real.cos x - 1 := by rw [hsq]; ring
    _ = Real.sqrt 2 * (Real.sin x * (Real.sqrt 2 / 2) +
          Real.cos x * (Real.sqrt 2 / 2)) - 1 := by ring

private noncomputable def trigRem (w : ℝ) : ℝ := trigKernel w - (w - w ^ 2 / 2 - w ^ 3 / 6)
private noncomputable def trigRem1 (w : ℝ) : ℝ := Real.cos w - Real.sin w - 1 + w + w ^ 2 / 2
private noncomputable def trigRem2 (w : ℝ) : ℝ := -Real.sin w - Real.cos w + 1 + w
private noncomputable def trigRem3 (w : ℝ) : ℝ := -Real.cos w + Real.sin w + 1

private lemma hasDerivAt_trigRem (w : ℝ) : HasDerivAt trigRem (trigRem1 w) w := by
  unfold trigRem trigKernel trigRem1
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.sin t + Real.cos t - 1) (Real.cos w - Real.sin w) w := by
    simpa [sub_eq_add_neg] using (Real.hasDerivAt_sin w).add (Real.hasDerivAt_cos w) |>.sub_const 1
  have h2 : HasDerivAt (fun t : ℝ ↦ t - t ^ 2 / 2 - t ^ 3 / 6) (1 - w - w ^ 2 / 2) w :=
    (((hasDerivAt_id w).sub ((hasDerivAt_pow 2 w).div_const 2)).sub
      ((hasDerivAt_pow 3 w).div_const 6)).congr_deriv (by ring)
  exact (h1.sub h2).congr_deriv (by ring)

private lemma hasDerivAt_trigRem1 (w : ℝ) : HasDerivAt trigRem1 (trigRem2 w) w := by
  unfold trigRem1 trigRem2
  exact ((((Real.hasDerivAt_cos w).sub (Real.hasDerivAt_sin w)).sub_const 1).add
    (hasDerivAt_id w)).add ((hasDerivAt_pow 2 w).div_const 2) |>.congr_deriv (by ring)

private lemma hasDerivAt_trigRem2 (w : ℝ) : HasDerivAt trigRem2 (trigRem3 w) w := by
  unfold trigRem2 trigRem3
  exact (((Real.hasDerivAt_sin w).neg.sub (Real.hasDerivAt_cos w)).add_const 1).add
    (hasDerivAt_id w) |>.congr_deriv (by ring)

private lemma hasDerivAt_trigRem3 (w : ℝ) : HasDerivAt trigRem3 (Real.sin w + Real.cos w) w := by
  unfold trigRem3
  exact ((Real.hasDerivAt_cos w).neg.add (Real.hasDerivAt_sin w)).add_const 1 |>.congr_deriv
    (by ring)

private lemma abs_trigRem1_le (w : ℝ) : |trigRem1 w| ≤ 2 * |w| ^ 3 := by
  let B : Set ℝ := Metric.closedBall (0 : ℝ) |w|
  have hwB : w ∈ B := by simp [B]
  have hb3 : ∀ z : ℝ, |trigRem3 z| ≤ 2 * |z| := fun z ↦ by
    have hbd : ∀ u ∈ (Set.univ : Set ℝ), ‖Real.sin u + Real.cos u‖ ≤ 2 := fun u _ ↦ by
      rw [Real.norm_eq_abs]
      linarith [abs_add_le (Real.sin u) (Real.cos u), Real.abs_sin_le_one u, Real.abs_cos_le_one u]
    have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 2)
      (fun u _ ↦ (hasDerivAt_trigRem3 u).hasDerivWithinAt) hbd convex_univ
      (Set.mem_univ (0 : ℝ)) (Set.mem_univ z)
    have h0 : trigRem3 0 = 0 := by simp [trigRem3]
    simpa [Real.norm_eq_abs, h0] using hm
  have hb2 : ∀ z ∈ B, |trigRem2 z| ≤ 2 * |w| ^ 2 := fun z hz ↦ by
    have hz_mem : z ∈ Metric.closedBall (0 : ℝ) |z| := by simp
    have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 2 * |z|)
      (fun u _ ↦ (hasDerivAt_trigRem2 u).hasDerivWithinAt)
      (fun u (hu : u ∈ Metric.closedBall (0 : ℝ) |z|) ↦ by
        rw [Real.norm_eq_abs]
        have hu_le : |u| ≤ |z| := by simpa [Real.dist_eq] using hu
        linarith [hb3 u])
      (convex_closedBall 0 |z|) (Metric.mem_closedBall_self (abs_nonneg z)) hz_mem
    have h0 : trigRem2 0 = 0 := by simp [trigRem2]
    have h1 : |trigRem2 z| ≤ 2 * |z| * |z| := by simpa [Real.norm_eq_abs, h0] using hm
    have hz_le : |z| ≤ |w| := by simpa [B, Real.dist_eq] using hz
    nlinarith [abs_nonneg z, abs_nonneg w]
  have hm1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 2 * |w| ^ 2)
    (fun u _ ↦ (hasDerivAt_trigRem1 u).hasDerivWithinAt)
    (fun u hu ↦ by rw [Real.norm_eq_abs]; exact hb2 u hu) (convex_closedBall 0 |w|)
    (Metric.mem_closedBall_self (abs_nonneg w)) hwB
  have h0 : trigRem1 0 = 0 := by simp [trigRem1]
  have h1 : |trigRem1 w| ≤ 2 * |w| ^ 2 * |w| := by simpa [Real.norm_eq_abs, h0] using hm1
  linarith [show 2 * |w| ^ 2 * |w| = 2 * |w| ^ 3 by ring]

private lemma abs_trigRem_sub_le (a b : ℝ) :
    |trigRem a - trigRem b| ≤ 2 * (|a| + |b|) ^ 3 * |a - b| := by
  let R : ℝ := |a| + |b|; let B : Set ℝ := Metric.closedBall (0 : ℝ) R
  have haB : a ∈ B := by
    simp only [B, Metric.mem_closedBall, Real.dist_eq, sub_zero]; linarith [abs_nonneg b]
  have hbB : b ∈ B := by
    simp only [B, Metric.mem_closedBall, Real.dist_eq, sub_zero]; linarith [abs_nonneg a]
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 2 * R ^ 3)
    (fun u _ ↦ (hasDerivAt_trigRem u).hasDerivWithinAt)
    (fun u hu ↦ by
      rw [Real.norm_eq_abs]
      have huR : |u| ≤ R := by simpa [B, Real.dist_eq] using hu
      exact (abs_trigRem1_le u).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg u) huR 3) two_pos.le))
    (convex_closedBall 0 R) hbB haB
  simpa [Real.norm_eq_abs, R] using hm

private lemma abs_trigRem_le (u : ℝ) : |trigRem u| ≤ 2 * |u| ^ 4 := by
  have h := abs_trigRem_sub_le u 0; have h0 : trigRem 0 = 0 := by simp [trigRem]
  simp only [h0, sub_zero, abs_zero, add_zero] at h
  linarith [show 2 * |u| ^ 3 * |u| = 2 * |u| ^ 4 by ring]

/-- Cubic Taylor asymptotic of `trigKernel` at the origin:
$h(u) - (u - u^2 / 2 - u^3 / 6) = O(u^4)$ as $u \to 0$. -/
theorem trigKernel_sub_cubic_isBigO :
    (fun u : ℝ ↦ trigKernel u - (u - u ^ 2 / 2 - u ^ 3 / 6)) =O[𝓝 0] (fun u : ℝ ↦ u ^ 4) := by
  refine IsBigO.of_bound 2 (Filter.Eventually.of_forall fun u ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]; exact abs_trigRem_le u

private lemma abs_trigKernel_sub_quad_le {u : ℝ} (hu : |u| ≤ 1) :
    |trigKernel u - (u - u ^ 2 / 2)| ≤ 3 * |u| ^ 3 := by
  have heq : trigKernel u - (u - u ^ 2 / 2) = -u ^ 3 / 6 + trigRem u := by dsimp [trigRem]; ring
  have h0 : 0 ≤ |u| ^ 3 := by positivity
  have h1 : |-u ^ 3 / 6| = |u| ^ 3 / 6 := by
    rw [abs_div, abs_neg, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
  have h2 : |trigRem u| ≤ 2 * |u| ^ 3 := (abs_trigRem_le u).trans (by nlinarith)
  rw [heq]; linarith [abs_add_le (-u ^ 3 / 6) (trigRem u)]

/-- Quadratic Taylor asymptotic of `trigKernel` along any curve $v(\lambda) = O(\lambda^s)$
($s > 0$): $h(v(\lambda)) - (v(\lambda) - v(\lambda)^2 / 2) = O(\lambda^{3s})$ as
$\lambda \to 0^+$. -/
theorem trigKernel_sub_quad_isBigO {v : ℝ → ℝ} {s : ℝ} (hs : 0 < s)
    (hv : v =O[𝓝[>] (0 : ℝ)] (fun lam ↦ lam ^ s)) :
    (fun lam ↦ trigKernel (v lam) - (v lam - (v lam) ^ 2 / 2)) =O[𝓝[>] (0 : ℝ)]
      (fun lam ↦ lam ^ (3 * s)) := by
  have hlim : Tendsto v (𝓝[>] (0 : ℝ)) (𝓝 0) := hv.trans_tendsto (tendsto_rpow_nhdsGT hs)
  have hv1 : ∀ᶠ lam in 𝓝[>] (0 : ℝ), |v lam| ≤ 1 := by
    filter_upwards [hlim.eventually (Metric.ball_mem_nhds 0 one_pos)] with lam hlam
    simpa [Real.dist_eq] using hlam.le
  have hv_abs : (fun lam ↦ |v lam|) =O[𝓝[>] (0 : ℝ)] (fun lam ↦ lam ^ s) :=
    hv.norm_left.congr_left fun _ ↦ Real.norm_eq_abs _
  have hv3 : (fun lam ↦ |v lam| ^ 3) =O[𝓝[>] (0 : ℝ)] (fun lam ↦ lam ^ (3 * s)) := by
    refine ((hv_abs.mul hv_abs).mul hv_abs).congr' (Filter.Eventually.of_forall fun _ ↦ by ring)
      (eventually_pos_nhdsGT.mono fun lam hlam ↦ ?_)
    dsimp only; rw [← Real.rpow_add hlam, ← Real.rpow_add hlam]; exact congrArg (lam ^ ·) (by ring)
  exact (IsBigO.of_bound 3 (hv1.mono fun lam hlam ↦ by
    simp only [Real.norm_eq_abs, abs_pow, abs_abs]
    exact abs_trigKernel_sub_quad_le hlam)).trans hv3

/-- Pair-tuple trigonometric auxiliary response
$F(Y, ((X_0, X_1), (X_2, X_3), (X_4, X_5)), \lambda) = -5Y + 14\lambda -
h(10X_0 - 12X_1) - h(10X_2 - 12X_3) - h(10X_4 - 12X_5)$. -/
noncomputable def trigPairAuxResponse (q : ℝ × ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) × ℝ) : ℝ :=
  -5 * q.1 + 14 * q.2.2 - trigKernel (10 * q.2.1.1.1 - 12 * q.2.1.1.2) -
    trigKernel (10 * q.2.1.2.1.1 - 12 * q.2.1.2.1.2) -
    trigKernel (10 * q.2.1.2.2.1 - 12 * q.2.1.2.2.2)

theorem trigPairAuxResponse_def (q : ℝ × ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) × ℝ) :
    trigPairAuxResponse q = -5 * q.1 + 14 * q.2.2 -
      trigKernel (10 * q.2.1.1.1 - 12 * q.2.1.1.2) -
      trigKernel (10 * q.2.1.2.1.1 - 12 * q.2.1.2.1.2) -
      trigKernel (10 * q.2.1.2.2.1 - 12 * q.2.1.2.2.2) := by rfl
@[simp, grind =] theorem trigPairAuxResponse_apply (Y : ℝ) (p₀ p₁ p₂ : ℝ × ℝ) (lam : ℝ) :
    trigPairAuxResponse (Y, (p₀, p₁, p₂), lam) =
      -5 * Y + 14 * lam - trigKernel (10 * p₀.1 - 12 * p₀.2) -
        trigKernel (10 * p₁.1 - 12 * p₁.2) - trigKernel (10 * p₂.1 - 12 * p₂.2) := by rfl

/-- Joint `ContDiff ℝ ∞` smoothness of `trigPairAuxResponse`. -/
theorem contDiff_trigPairAuxResponse : ContDiff ℝ ∞ trigPairAuxResponse := by
  unfold trigPairAuxResponse trigKernel; fun_prop

/-- Pair-permutation symmetry of `trigPairAuxResponse` at every parameter `lam`. -/
theorem isFirstExPairSymmetric_trigPairAuxResponse (lam : ℝ) :
    IsFirstExPairSymmetric (fun p ↦ trigPairAuxResponse (p.1, p.2, lam)) := by
  rw [isFirstExPairSymmetric_iff]; intro Y p₀ p₁ p₂
  simp only [trigPairAuxResponse_apply]; exact ⟨by ring, by ring⟩
/-- `trigPairAuxResponse` vanishes at the origin. -/
theorem trigPairAuxResponse_zero :
    trigPairAuxResponse (0, ((0, 0), (0, 0), (0, 0)), 0) = 0 := by simp

/-- Vertical derivative $\partial_Y F(0, 0, 0) = -5 < 0$ of `trigPairAuxResponse`. -/
theorem deriv_trigPairAuxResponse_zero :
    deriv (fun Y : ℝ ↦ trigPairAuxResponse (Y, ((0, 0), (0, 0), (0, 0)), 0)) 0 = -5 :=
  (((hasDerivAt_id (0 : ℝ)).const_mul (-5 : ℝ)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun Y ↦ by simp)).deriv |>.trans (by ring)

/-- Slice-indexed trigonometric auxiliary response on `EvenPerm 3 → Fin 2 → ℝ`:
$F(Y, X, \lambda) = -5Y + 14\lambda -
\sum_{\sigma \in S^0_3} h(10 X_{\sigma, 0} - 12 X_{\sigma, 1})$. -/
noncomputable def trigSliceAuxResponse (q : ℝ × (EvenPerm 3 → Fin 2 → ℝ) × ℝ) : ℝ :=
  -5 * q.1 + 14 * q.2.2 - ∑ σ : EvenPerm 3, trigKernel (10 * q.2.1 σ 0 - 12 * q.2.1 σ 1)
theorem trigSliceAuxResponse_def (q : ℝ × (EvenPerm 3 → Fin 2 → ℝ) × ℝ) :
    trigSliceAuxResponse q = -5 * q.1 + 14 * q.2.2 -
      ∑ σ : EvenPerm 3, trigKernel (10 * q.2.1 σ 0 - 12 * q.2.1 σ 1) := by rfl
@[simp, grind =] theorem trigSliceAuxResponse_apply (Y : ℝ) (X : EvenPerm 3 → Fin 2 → ℝ)
    (lam : ℝ) : trigSliceAuxResponse (Y, X, lam) =
      -5 * Y + 14 * lam - ∑ σ : EvenPerm 3, trigKernel (10 * X σ 0 - 12 * X σ 1) := by rfl

/-- Agreement between `firstExAuxParamResponse trigPairAuxResponse` and `trigSliceAuxResponse`. -/
theorem firstExAuxParamResponse_trigPairAuxResponse :
    firstExAuxParamResponse trigPairAuxResponse = trigSliceAuxResponse := by
  ext ⟨Y, X, lam⟩
  rw [firstExAuxParamResponse_apply, trigSliceAuxResponse_apply,
    ← Equiv.sum_comp firstExEvenPerm (fun σ ↦ trigKernel (10 * X σ 0 - 12 * X σ 1)),
    Fin.sum_univ_three]
  simp only [firstExSliceToPairs_def, trigPairAuxResponse_apply]; ring

/-- Joint `ContDiff ℝ ∞` smoothness of `trigSliceAuxResponse`. -/
theorem contDiff_trigSliceAuxResponse : ContDiff ℝ ∞ trigSliceAuxResponse := by
  unfold trigSliceAuxResponse trigKernel; fun_prop

/-- Half-permutation invariance of `trigSliceAuxResponse` at every `(y, lam)`. -/
theorem isHalfPermInvariant_trigSliceAuxResponse (y lam : ℝ) :
    IsHalfPermInvariant (fun X ↦ trigSliceAuxResponse (y, X, lam)) := by
  rw [← firstExAuxParamResponse_trigPairAuxResponse]
  simpa only [firstExAuxParamResponse_apply, firstExAuxResponse_apply] using
    (isFirstExPairSymmetric_trigPairAuxResponse lam).isHalfPermInvariant y
/-- `trigSliceAuxResponse` vanishes at the origin. -/
theorem trigSliceAuxResponse_zero : trigSliceAuxResponse (0, 0, 0) = 0 := by simp

/-- Vertical derivative $\partial_Y F(0, 0, 0) = -5 < 0$ of `trigSliceAuxResponse`. -/
theorem deriv_trigSliceAuxResponse_zero :
    deriv (fun Y : ℝ ↦ trigSliceAuxResponse (Y, 0, 0)) 0 = -5 :=
  (((hasDerivAt_id (0 : ℝ)).const_mul (-5 : ℝ)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun Y ↦ by simp)).deriv |>.trans (by ring)

/-- Explicit auxiliary equilibrium coordinate $y_0(\lambda)$ solving
`trigSliceAuxResponse (y_0, evenSlice x, lam) = 0`. -/
noncomputable def trigEquilY0 (x : Fin 3 → ℝ) (lam : ℝ) : ℝ :=
  (14 * lam - trigKernel (10 * x 0 - 12 * x 1) - trigKernel (10 * x 1 - 12 * x 2) -
    trigKernel (10 * x 2 - 12 * x 0)) / 5
theorem trigEquilY0_def (x : Fin 3 → ℝ) (lam : ℝ) :
    trigEquilY0 x lam = (14 * lam - trigKernel (10 * x 0 - 12 * x 1) -
      trigKernel (10 * x 1 - 12 * x 2) - trigKernel (10 * x 2 - 12 * x 0)) / 5 := by rfl

/-- Explicit auxiliary equilibrium coordinate $y_1(\lambda)$ solving
`evalOdd (by decide) (fun X ↦ trigSliceAuxResponse (y_1, X, lam)) (oddSlice x) = 0`. -/
noncomputable def trigEquilY1 (x : Fin 3 → ℝ) (lam : ℝ) : ℝ :=
  (14 * lam - trigKernel (10 * x 0 - 12 * x 2) - trigKernel (10 * x 1 - 12 * x 0) -
    trigKernel (10 * x 2 - 12 * x 1)) / 5
theorem trigEquilY1_def (x : Fin 3 → ℝ) (lam : ℝ) :
    trigEquilY1 x lam = (14 * lam - trigKernel (10 * x 0 - 12 * x 2) -
      trigKernel (10 * x 1 - 12 * x 0) - trigKernel (10 * x 2 - 12 * x 1)) / 5 := by rfl

/-- Auxiliary equilibrium pair `(trigEquilY0 x lam, trigEquilY1 x lam) : Fin 2 → ℝ`. -/
noncomputable def trigEquilY (x : Fin 3 → ℝ) (lam : ℝ) : Fin 2 → ℝ :=
  ![trigEquilY0 x lam, trigEquilY1 x lam]
theorem trigEquilY_def (x : Fin 3 → ℝ) (lam : ℝ) :
    trigEquilY x lam = ![trigEquilY0 x lam, trigEquilY1 x lam] := by rfl
@[simp, grind =] theorem trigEquilY_zero_apply (x : Fin 3 → ℝ) (lam : ℝ) :
    trigEquilY x lam 0 = trigEquilY0 x lam := by rfl
@[simp, grind =] theorem trigEquilY_one_apply (x : Fin 3 → ℝ) (lam : ℝ) :
    trigEquilY x lam 1 = trigEquilY1 x lam := by rfl

/-- Evaluation of `trigSliceAuxResponse` on `evenSlice x`. -/
theorem trigSliceAuxResponse_evenSlice (Y : ℝ) (x : Fin 3 → ℝ) (lam : ℝ) :
    trigSliceAuxResponse (Y, evenSlice x, lam) = -5 * Y + 14 * lam -
      trigKernel (10 * x 0 - 12 * x 1) - trigKernel (10 * x 1 - 12 * x 2) -
      trigKernel (10 * x 2 - 12 * x 0) := by
  rw [← firstExAuxParamResponse_trigPairAuxResponse, firstExAuxParamResponse_apply,
    firstExSliceToPairs_evenSlice, trigPairAuxResponse_apply]

/-- Evaluation of `evalOdd` on `trigSliceAuxResponse` along `oddSlice x`. -/
theorem evalOdd_trigSliceAuxResponse_oddSlice {hk : 1 ≤ 2} (Y : ℝ) (x : Fin 3 → ℝ) (lam : ℝ) :
    evalOdd hk (fun X ↦ trigSliceAuxResponse (Y, X, lam)) (oddSlice x) = -5 * Y + 14 * lam -
      trigKernel (10 * x 0 - 12 * x 2) - trigKernel (10 * x 1 - 12 * x 0) -
      trigKernel (10 * x 2 - 12 * x 1) := by
  rw [← firstExAuxParamResponse_trigPairAuxResponse]
  simpa [firstExAuxParamResponse_def, firstExAuxResponse_def] using
    evalOdd_firstExAuxResponse (k_pf := hk) (isFirstExPairSymmetric_trigPairAuxResponse lam) Y x
/-- Zero locus of `trigSliceAuxResponse` on `evenSlice x` solves uniquely for `trigEquilY0`. -/
theorem trigSliceAuxResponse_evenSlice_eq_zero_iff {Y : ℝ} {x : Fin 3 → ℝ}
    {lam : ℝ} : trigSliceAuxResponse (Y, evenSlice x, lam) = 0 ↔ Y = trigEquilY0 x lam := by
  rw [trigSliceAuxResponse_evenSlice, trigEquilY0_def]; constructor <;> intro h <;> linarith

/-- Zero locus of `evalOdd` on `trigSliceAuxResponse` along `oddSlice x` solves uniquely for
`trigEquilY1`. -/
theorem evalOdd_trigSliceAuxResponse_oddSlice_eq_zero_iff {hk : 1 ≤ 2} {Y : ℝ}
    {x : Fin 3 → ℝ} {lam : ℝ} :
    evalOdd hk (fun X ↦ trigSliceAuxResponse (Y, X, lam)) (oddSlice x) = 0 ↔
      Y = trigEquilY1 x lam := by
  rw [evalOdd_trigSliceAuxResponse_oddSlice, trigEquilY1_def]; constructor <;> intro h <;> linarith

/-- Exact augmented equilibrium and local asymptotic stability transfer for any three-node core `N`
augmented with `trigSliceAuxResponse`: `Sum.elim xStar (trigEquilY xStar lam)` is an equilibrium
iff `xStar` is a core equilibrium, and is locally asymptotically stable iff `xStar` is locally
asymptotically stable for the core vector field. -/
theorem isAsympStableEquilibrium_augParamScalarField_trigSliceAuxResponse_iff {H : Type*}
    [Fintype H] {N : Hypernetwork (Fin 3) H} {G : N.ScalarParamResponseFamily}
    (hG : N.IsSmoothParamScalarResponse G) {xStar : Fin 3 → ℝ} {lam : ℝ}
    (hx0 : N.paramScalarField G xStar lam = 0) :
    augParamScalarField N (Nat.le_succ 1) id G trigSliceAuxResponse
        (Sum.elim xStar (trigEquilY xStar lam)) lam = 0 ∧
      (ODE.IsAsympStableEquilibrium
        (fun z ↦ augParamScalarField N (Nat.le_succ 1) id G trigSliceAuxResponse z lam)
        (Sum.elim xStar (trigEquilY xStar lam)) ↔
        ODE.IsAsympStableEquilibrium (fun x ↦ N.paramScalarField G x lam) xStar) := by
  let g : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun x ↦ N.paramScalarField G x lam
  let h : Fin 2 → (Fin 3 → ℝ) × ℝ → ℝ
    | ⟨0, _⟩ => fun p ↦ trigSliceAuxResponse (p.2, evenSlice p.1, lam)
    | ⟨1, _⟩ => fun p ↦
        evalOdd (Nat.le_succ 1) (fun X ↦ trigSliceAuxResponse (p.2, X, lam)) (oddSlice p.1)
  have heq_aug : augParamScalarField N (Nat.le_succ 1) id G trigSliceAuxResponse
      (Sum.elim xStar (trigEquilY xStar lam)) lam = 0 := by
    ext (v | s)
    · rw [augParamScalarField_inl]; exact congrFun hx0 v
    · simp only [Pi.zero_apply]
      refine fin2_cases (P := fun s ↦ augParamScalarField N (Nat.le_succ 1) id G
        trigSliceAuxResponse (Sum.elim xStar (trigEquilY xStar lam)) lam (Sum.inr s) = 0)
        (by rw [augParamScalarField_inr_zero, trigSliceAuxResponse_evenSlice_eq_zero_iff]; rfl)
        (by rw [augParamScalarField_inr_one,
              evalOdd_trigSliceAuxResponse_oddSlice_eq_zero_iff]; rfl) s
  refine ⟨heq_aug, ?_⟩
  have hconj : (fun p ↦ augStateEquiv (Fin 3) (augParamScalarField N (Nat.le_succ 1) id G
      trigSliceAuxResponse ((augStateEquiv (Fin 3)).symm p) lam)) = ODE.decoupledCascade g h := by
    ext ⟨x, y⟩ : 1
    rcases augStateEquiv_augParamScalarField_augmented N (Nat.le_succ 1) G trigSliceAuxResponse
      x y lam with ⟨h1, h20, h21⟩
    exact Prod.ext h1 (funext (fin2_cases h20 h21))
  have hg_cd : ContDiff ℝ 1 g := ((hG.slice lam).contDiff_scalarField).of_le (by decide)
  have hh_cd : ∀ s : Fin 2, ContDiff ℝ 1 (h s) := fin2_cases
    ((contDiff_trigSliceAuxResponse.comp (contDiff_snd.prodMk (ContDiff.prodMk
      (contDiff_pi.mpr fun σ ↦ contDiff_pi.mpr fun j ↦ by
        simp_rw [evenSlice_apply, permSlice_apply]
        exact (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) _).comp contDiff_fst)
      contDiff_const))).of_le (by decide))
    ((by
      simp_rw [h, evalOdd_def]
      refine contDiff_trigSliceAuxResponse.comp (contDiff_snd.prodMk (ContDiff.prodMk
        (contDiff_pi.mpr fun σ ↦ contDiff_pi.mpr fun j ↦ ?_) contDiff_const))
      simp_rw [Function.comp_apply, oddSlice_apply, permSlice_apply]
      exact (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) _).comp contDiff_fst : ContDiff ℝ ∞ _).of_le
      (by decide))
  have hh0 : ∀ s : Fin 2, h s (xStar, trigEquilY xStar lam s) = 0 :=
    fin2_cases (trigSliceAuxResponse_evenSlice_eq_zero_iff.mpr rfl)
      (evalOdd_trigSliceAuxResponse_oddSlice_eq_zero_iff.mpr rfl)
  have hh_deriv : ∀ s : Fin 2, deriv (fun y ↦ h s (xStar, y)) (trigEquilY xStar lam s) = -5 :=
    fin2_cases
      (((((hasDerivAt_id (trigEquilY xStar lam 0)).const_mul (-5 : ℝ)).add_const
        (14 * lam - trigKernel (10 * xStar 0 - 12 * xStar 1) -
          trigKernel (10 * xStar 1 - 12 * xStar 2) -
          trigKernel (10 * xStar 2 - 12 * xStar 0))).congr_deriv (by ring) |>.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ by
          dsimp [h]; rw [trigSliceAuxResponse_evenSlice]; ring)).deriv)
      (((((hasDerivAt_id (trigEquilY xStar lam 1)).const_mul (-5 : ℝ)).add_const
        (14 * lam - trigKernel (10 * xStar 0 - 12 * xStar 2) -
          trigKernel (10 * xStar 1 - 12 * xStar 0) -
          trigKernel (10 * xStar 2 - 12 * xStar 1))).congr_deriv (by ring) |>.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ by
          dsimp [h]; rw [evalOdd_trigSliceAuxResponse_oddSlice]; ring)).deriv)
  rw [← ODE.isAsympStableEquilibrium_conj_iff (augStateEquiv (Fin 3)), hconj,
    augStateEquiv_sumElim xStar (trigEquilY xStar lam),
    ODE.isAsympStableEquilibrium_decoupledCascade_iff hg_cd hh_cd hx0 hh0
      (fun s ↦ by rw [hh_deriv s]; norm_num)]
  exact ⟨fun hp ↦ hp.1, fun hs ↦ ⟨hs, fun s ↦ by rw [hh_deriv s]; norm_num⟩⟩

private lemma abs_trigEquilY_diff_sub_vandermonde_le (x : Fin 3 → ℝ) (lam : ℝ) :
    |(trigEquilY0 x lam - trigEquilY1 x lam) -
        264 * ((x 1 - x 0) * (x 2 - x 0) * (x 2 - x 1))| ≤
      1500000 * (|x 0| + |x 1| + |x 2|) ^ 3 * |x 2 - x 1| := by
  have htrig : ∀ u : ℝ, trigKernel u = (u - u ^ 2 / 2 - u ^ 3 / 6) + trigRem u :=
    fun u ↦ by dsimp [trigRem]; ring
  have hid : (trigEquilY0 x lam - trigEquilY1 x lam) -
      264 * ((x 1 - x 0) * (x 2 - x 0) * (x 2 - x 1)) =
      -((trigRem (10 * x 0 - 12 * x 1) - trigRem (10 * x 0 - 12 * x 2)) +
        (trigRem (10 * x 2 - 12 * x 0) - trigRem (10 * x 1 - 12 * x 0)) +
        (trigRem (10 * x 1 - 12 * x 2) - trigRem (10 * x 2 - 12 * x 1))) / 5 := by
    rw [trigEquilY0_def, trigEquilY1_def]; simp only [htrig]; ring
  let M : ℝ := |x 0| + |x 1| + |x 2|
  have habs_x : ∀ i : Fin 3, |x i| ≤ M :=
    fin3_cases (by dsimp [M]; linarith [abs_nonneg (x 1), abs_nonneg (x 2)])
      (by dsimp [M]; linarith [abs_nonneg (x 0), abs_nonneg (x 2)])
      (by dsimp [M]; linarith [abs_nonneg (x 0), abs_nonneg (x 1)])
  have habs_lin : ∀ i j : Fin 3, |10 * x i - 12 * x j| ≤ 22 * M := fun i j ↦ by
    have hsub := abs_sub_le (10 * x i) 0 (12 * x j)
    rw [sub_zero, zero_sub, abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10),
      abs_of_pos (by norm_num : (0 : ℝ) < 12)] at hsub
    linarith [habs_x i, habs_x j]
  have hpair : ∀ (i₁ j₁ i₂ j₂ : Fin 3) (c : ℝ), 0 ≤ c →
      (10 * x i₁ - 12 * x j₁) - (10 * x i₂ - 12 * x j₂) = c * (x 2 - x 1) ∨
        (10 * x i₁ - 12 * x j₁) - (10 * x i₂ - 12 * x j₂) = -c * (x 2 - x 1) →
      |trigRem (10 * x i₁ - 12 * x j₁) - trigRem (10 * x i₂ - 12 * x j₂)| ≤
        2 * (44 * M) ^ 3 * (c * |x 2 - x 1|) := by
    intro i₁ j₁ i₂ j₂ c hc hdiff
    have hsum : |10 * x i₁ - 12 * x j₁| + |10 * x i₂ - 12 * x j₂| ≤ 44 * M := by
      linarith [habs_lin i₁ j₁, habs_lin i₂ j₂]
    have hd_abs : |(10 * x i₁ - 12 * x j₁) - (10 * x i₂ - 12 * x j₂)| = c * |x 2 - x 1| := by
      rcases hdiff with h | h <;> rw [h, abs_mul] <;> simp [abs_of_nonneg hc]
    exact (abs_trigRem_sub_le _ _).trans (by
      rw [hd_abs]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsum 3) two_pos.le)
        (by positivity))
  have hb1 := hpair 0 1 0 2 12 (by norm_num) (Or.inl (by ring))
  have hb2 := hpair 2 0 1 0 10 (by norm_num) (Or.inl (by ring))
  have hb3 := hpair 1 2 2 1 22 (by norm_num) (Or.inr (by ring))
  rw [hid, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
  have htri := abs_add_three (trigRem (10 * x 0 - 12 * x 1) - trigRem (10 * x 0 - 12 * x 2))
    (trigRem (10 * x 2 - 12 * x 0) - trigRem (10 * x 1 - 12 * x 0))
    (trigRem (10 * x 1 - 12 * x 2) - trigRem (10 * x 2 - 12 * x 1))
  have hM3 : 0 ≤ M ^ 3 * |x 2 - x 1| := by dsimp [M]; positivity
  dsimp only [M] at hb1 hb2 hb3 htri hM3; linarith

/-- Refined Vandermonde splitting asymptotic for `trigEquilY0 - trigEquilY1` along any core curve
with component bound $x_i(\lambda) = O(\lambda^s)$ and pair bound
$x_2(\lambda) - x_1(\lambda) = O(\lambda^q)$:
$(y_0(\lambda) - y_1(\lambda)) - 264 (x_1 - x_0)(x_2 - x_0)(x_2 - x_1) = O(\lambda^{3s + q})$. -/
theorem trigEquilY_diff_sub_vandermonde_isBigO_reluctant {x : ℝ → Fin 3 → ℝ} {s q : ℝ}
    (hx : ∀ i : Fin 3, (fun lam ↦ x lam i) =O[𝓝[>] (0 : ℝ)] (fun lam ↦ lam ^ s))
    (h21 : (fun lam ↦ x lam 2 - x lam 1) =O[𝓝[>] (0 : ℝ)] (fun lam ↦ lam ^ q)) :
    (fun lam ↦ (trigEquilY0 (x lam) lam - trigEquilY1 (x lam) lam) -
        264 * ((x lam 1 - x lam 0) * (x lam 2 - x lam 0) * (x lam 2 - x lam 1))) =O[𝓝[>] (0 : ℝ)]
      (fun lam ↦ lam ^ (3 * s + q)) := by
  let M : ℝ → ℝ := fun lam ↦ |x lam 0| + |x lam 1| + |x lam 2|
  have hM : M =O[𝓝[>] (0 : ℝ)] (fun lam ↦ lam ^ s) :=
    (((hx 0).norm_left.add (hx 1).norm_left).add (hx 2).norm_left).congr_left fun lam ↦ by simp [M]
  have hM3 : (fun lam ↦ M lam ^ 3) =O[𝓝[>] (0 : ℝ)] (fun lam ↦ lam ^ (3 * s)) := by
    refine ((hM.mul hM).mul hM).congr' (Filter.Eventually.of_forall fun _ ↦ by ring)
      (eventually_pos_nhdsGT.mono fun lam hlam ↦ ?_)
    dsimp only; rw [← Real.rpow_add hlam, ← Real.rpow_add hlam]; exact congrArg (lam ^ ·) (by ring)
  have hprod : (fun lam ↦ M lam ^ 3 * |x lam 2 - x lam 1|) =O[𝓝[>] (0 : ℝ)]
      (fun lam ↦ lam ^ (3 * s + q)) :=
    (hM3.mul (h21.norm_left.congr_left fun _ ↦ Real.norm_eq_abs _)).congr' EventuallyEq.rfl
      (eventually_pos_nhdsGT.mono fun lam hlam ↦ (Real.rpow_add hlam (3 * s) q).symm)
  refine (IsBigO.of_bound 1500000 (Filter.Eventually.of_forall fun lam ↦ ?_)).trans hprod
  have hbd := abs_trigEquilY_diff_sub_vandermonde_le (x lam) lam
  have hnn : 0 ≤ M lam ^ 3 * |x lam 2 - x lam 1| := by dsimp [M]; positivity
  simp only [Real.norm_eq_abs, abs_of_nonneg hnn]; linarith

/-- Universal Vandermonde splitting lemma for `trigEquilY0 - trigEquilY1`: along any core curve
with $x_i(\lambda) = O(\lambda^s)$,
$(y_0(\lambda) - y_1(\lambda)) - 264 (x_1 - x_0)(x_2 - x_0)(x_2 - x_1) = O(\lambda^{4s})$. -/
theorem trigEquilY_diff_sub_vandermonde_isBigO {x : ℝ → Fin 3 → ℝ} {s : ℝ}
    (hx : ∀ i : Fin 3, (fun lam ↦ x lam i) =O[𝓝[>] (0 : ℝ)] (fun lam ↦ lam ^ s)) :
    (fun lam ↦ (trigEquilY0 (x lam) lam - trigEquilY1 (x lam) lam) -
        264 * ((x lam 1 - x lam 0) * (x lam 2 - x lam 0) * (x lam 2 - x lam 1))) =O[𝓝[>] (0 : ℝ)]
      (fun lam ↦ lam ^ (4 * s)) := by
  simpa [show 3 * s + s = 4 * s by ring] using
    trigEquilY_diff_sub_vandermonde_isBigO_reluctant hx ((hx 2).sub (hx 1))

end TrigAux

/-! ### 3. Trigonometric-Quadratic Realization on the Five-Node Hypernetwork -/

section FirstExPlot

/-- Quadratic core response $G(X_0, X_1, X_2; \lambda) = -X_0 + X_1 - X_2 + 8\lambda X_0 + 4 X_0^2$
realizing locally asymptotically stable synchronous and reluctant branches on `firstExNet`. -/
def firstExPlotG (p : (Fin 3 → ℝ) × ℝ) : ℝ :=
  -p.1 0 + p.1 1 - p.1 2 + 8 * p.2 * p.1 0 + 4 * (p.1 0) ^ 2
theorem firstExPlotG_def (p : (Fin 3 → ℝ) × ℝ) :
    firstExPlotG p = -p.1 0 + p.1 1 - p.1 2 + 8 * p.2 * p.1 0 + 4 * (p.1 0) ^ 2 := by rfl
@[simp, grind =] theorem firstExPlotG_apply (u : Fin 3 → ℝ) (lam : ℝ) :
    firstExPlotG (u, lam) = -u 0 + u 1 - u 2 + 8 * lam * u 0 + 4 * (u 0) ^ 2 := by rfl

/-- Joint `ContDiff ℝ ∞` smoothness of `firstExPlotG`. -/
theorem contDiff_firstExPlotG : ContDiff ℝ ∞ firstExPlotG := by unfold firstExPlotG; fun_prop

/-- Admissible parametric scalar vector field on `firstExNet` built from `firstExPlotG` and
`trigPairAuxResponse`. -/
noncomputable def firstExPlotField : (AugNode (Fin 3) → ℝ) → ℝ → (AugNode (Fin 3) → ℝ) :=
  firstExParamScalarField firstExPlotG trigPairAuxResponse
theorem firstExPlotField_def :
    firstExPlotField = firstExParamScalarField firstExPlotG trigPairAuxResponse := by rfl

/-- Admissibility of `firstExPlotField` on `firstExNet`. -/
theorem isAdmissibleParamScalarField_firstExPlotField :
    firstExNet.IsAdmissibleParamScalarField (augVRel ⊤) (augHRel firstExHRel)
      isTypeConsistent_firstExNet firstExPlotField :=
  isAdmissibleParamScalarField_firstExNet contDiff_firstExPlotG
    isFirstExPairSymmetric_trigPairAuxResponse contDiff_trigPairAuxResponse

/-- Exact synchronous steady-state branch $x = 0$, $y_0 = y_1 = 14\lambda / 5$ of
`firstExPlotField`. -/
noncomputable def firstExPlotSyncBranch (lam : ℝ) : AugNode (Fin 3) → ℝ :=
  Sum.elim (0 : Fin 3 → ℝ) ![14 * lam / 5, 14 * lam / 5]
theorem firstExPlotSyncBranch_def (lam : ℝ) :
    firstExPlotSyncBranch lam = Sum.elim (0 : Fin 3 → ℝ) ![14 * lam / 5, 14 * lam / 5] := by rfl

/-- Exact reluctant core steady-state branch
$(0, -2\lambda, (2 - 8\lambda - \sqrt{4 + 64\lambda^2}) / 8)$ of `firstExPlotG`. -/
noncomputable def firstExPlotReluctantCore (lam : ℝ) : Fin 3 → ℝ :=
  ![0, -2 * lam, (2 - 8 * lam - Real.sqrt (4 + 64 * lam ^ 2)) / 8]
theorem firstExPlotReluctantCore_def (lam : ℝ) : firstExPlotReluctantCore lam =
    ![0, -2 * lam, (2 - 8 * lam - Real.sqrt (4 + 64 * lam ^ 2)) / 8] := by rfl
@[simp, grind =] theorem firstExPlotReluctantCore_zero (lam : ℝ) :
    firstExPlotReluctantCore lam 0 = 0 := by rfl
@[simp, grind =] theorem firstExPlotReluctantCore_one (lam : ℝ) :
    firstExPlotReluctantCore lam 1 = -2 * lam := by rfl
@[simp, grind =] theorem firstExPlotReluctantCore_two (lam : ℝ) :
    firstExPlotReluctantCore lam 2 = (2 - 8 * lam - Real.sqrt (4 + 64 * lam ^ 2)) / 8 := by rfl

/-- Exact reluctant augmented steady-state branch on `firstExNet` for `firstExPlotField`. -/
noncomputable def firstExPlotReluctantBranch (lam : ℝ) : AugNode (Fin 3) → ℝ :=
  Sum.elim (firstExPlotReluctantCore lam) (trigEquilY (firstExPlotReluctantCore lam) lam)
theorem firstExPlotReluctantBranch_def (lam : ℝ) : firstExPlotReluctantBranch lam =
    Sum.elim (firstExPlotReluctantCore lam) (trigEquilY (firstExPlotReluctantCore lam) lam) := by
  rfl

private lemma hasFDerivAt_firstExPlotCore (lam : ℝ) (xStar : Fin 3 → ℝ) :
    let v := fun x ↦ firstExCore.paramScalarField (firstExCoreParamResponse firstExPlotG) x lam
    let p : Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ := fun k ↦ ContinuousLinearMap.proj k
    HasFDerivAt (fun x ↦ v x 0) ((-1 + 8 * lam + 8 * xStar 0) • p 0) xStar ∧
      HasFDerivAt (fun x ↦ v x 1) (-p 0 + (8 * lam + 8 * xStar 1) • p 1) xStar ∧
      HasFDerivAt (fun x ↦ v x 2) (p 1 + (-2 + 8 * lam + 8 * xStar 2) • p 2) xStar := by
  intro v p
  have hsq : ∀ k : Fin 3, HasFDerivAt (fun x : Fin 3 → ℝ ↦ 4 * (x k) ^ 2)
      ((8 * xStar k) • p k) xStar := fun k ↦ by
    have hd1 : HasDerivAt (fun y : ℝ ↦ 4 * y ^ 2) (8 * xStar k) (p k xStar) := by
      simpa [p] using ((hasDerivAt_pow 2 (xStar k)).const_mul 4).congr_deriv (by ring)
    exact hd1.comp_hasFDerivAt xStar (p k).hasFDerivAt
  exact ⟨(((p 0).hasFDerivAt.const_mul (-1 + 8 * lam)).add (hsq 0)).congr_fderiv
      (by ext u; simp [p]; ring) |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by
        dsimp [v, p]; rw [firstExCore_paramScalarField_zero]; simp; ring),
    (((p 0).hasFDerivAt.neg.add ((p 1).hasFDerivAt.const_mul (8 * lam))).add (hsq 1)).congr_fderiv
      (by ext u; simp [p]; ring) |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by
        dsimp [v, p]; rw [firstExCore_paramScalarField_one]; simp),
    (((p 1).hasFDerivAt.add ((p 2).hasFDerivAt.const_mul (-2 + 8 * lam))).add (hsq 2)).congr_fderiv
      (by ext u; simp [p]; ring) |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by
        dsimp [v, p]; rw [firstExCore_paramScalarField_two]; simp; ring)⟩

private lemma isAsympStable_firstExPlotCore {lam : ℝ} {xStar : Fin 3 → ℝ}
    (hx0 : firstExCore.paramScalarField (firstExCoreParamResponse firstExPlotG) xStar lam = 0)
    (h0 : -1 + 8 * lam + 8 * xStar 0 < 0) (h1 : 8 * lam + 8 * xStar 1 < 0)
    (h2 : -2 + 8 * lam + 8 * xStar 2 < 0) :
    firstExPlotField (Sum.elim xStar (trigEquilY xStar lam)) lam = 0 ∧
      ODE.IsAsympStableEquilibrium (fun z ↦ firstExPlotField z lam)
        (Sum.elim xStar (trigEquilY xStar lam)) := by
  have hf_eq : firstExPlotField = augParamScalarField firstExCore (Nat.le_succ 1) id
      (firstExCoreParamResponse firstExPlotG) trigSliceAuxResponse := by
    rw [firstExPlotField_def, firstExParamScalarField_def,
      firstExAuxParamResponse_trigPairAuxResponse]
  have htr := isAsympStableEquilibrium_augParamScalarField_trigSliceAuxResponse_iff
    (isSmoothParamScalarResponse_firstExCoreParamResponse contDiff_firstExPlotG) hx0
  rw [hf_eq]; refine ⟨htr.1, htr.2.mpr ?_⟩
  have hv_cd : ContDiff ℝ 1 (fun x ↦
      firstExCore.paramScalarField (firstExCoreParamResponse firstExPlotG) x lam) :=
    (((isSmoothParamScalarResponse_firstExCoreParamResponse contDiff_firstExPlotG).slice
      lam).contDiff_scalarField).of_le (by decide)
  rcases hasFDerivAt_firstExPlotCore lam xStar with ⟨hd0, hd1, hd2⟩
  refine ODE.isAsympStableEquilibrium_of_lowerTriangular_neg hv_cd hx0
    (fin3_cases
      (fin3_cases (fun h ↦ by omega) (fun _ ↦ by rw [hd0.fderiv]; simp)
        (fun _ ↦ by rw [hd0.fderiv]; simp))
      (fin3_cases (fun h ↦ by omega) (fun h ↦ by omega) (fun _ ↦ by rw [hd1.fderiv]; simp))
      (fin3_cases (fun h ↦ by omega) (fun h ↦ by omega) (fun h ↦ by omega)))
    (fin3_cases (by rw [hd0.fderiv]; simpa using h0) (by rw [hd1.fderiv]; simpa using h1) ?_)
  rw [hd2.fderiv]
  simpa [ContinuousLinearMap.proj_apply, Pi.single_apply, show (1 : Fin 3) ≠ 2 by decide] using h2

/-- For $\lambda \in (-1/8, 0)$, the synchronous branch `firstExPlotSyncBranch lam` lies in the
maximal polysynchrony subspace `firstExPart012Aux` and is an exact, locally asymptotically stable
equilibrium of `firstExPlotField`. -/
theorem isAsympStableEquilibrium_firstExPlotSyncBranch {lam : ℝ}
    (hlam : lam ∈ Set.Ioo (-1 / 8 : ℝ) 0) :
    firstExPlotField (firstExPlotSyncBranch lam) lam = 0 ∧
      firstExPlotSyncBranch lam ∈ polysynchronySubspace (AugNode (Fin 3)) firstExPart012Aux ∧
      ODE.IsAsympStableEquilibrium (fun z ↦ firstExPlotField z lam)
        (firstExPlotSyncBranch lam) := by
  have hbr : firstExPlotSyncBranch lam = Sum.elim (0 : Fin 3 → ℝ) (trigEquilY 0 lam) := by
    rw [firstExPlotSyncBranch_def]; congr 1
    exact (funext (fin2_cases (by simp [trigEquilY0_def]) (by simp [trigEquilY1_def]))).symm
  have hx0 : firstExCore.paramScalarField (firstExCoreParamResponse firstExPlotG) 0 lam = 0 :=
    funext (fin3_cases (by rw [firstExCore_paramScalarField_zero]; simp)
      (by rw [firstExCore_paramScalarField_one]; simp)
      (by rw [firstExCore_paramScalarField_two]; simp))
  rcases isAsympStable_firstExPlotCore hx0 (by simp; linarith [hlam.2])
    (by simp; linarith [hlam.2]) (by simp; linarith [hlam.2]) with ⟨heq, hst⟩
  refine ⟨hbr ▸ heq, ?_, hbr ▸ hst⟩
  rw [firstExPlotSyncBranch_def, mem_polysynchronySubspace_firstExPart012Aux_iff]
  exact ⟨rfl, rfl, rfl⟩

/-- For $\lambda \in (0, 1/8)$, `firstExPlotReluctantBranch lam` is an exact, locally
asymptotically stable equilibrium of `firstExPlotField`. -/
theorem isAsympStableEquilibrium_firstExPlotReluctantBranch {lam : ℝ}
    (hlam : lam ∈ Set.Ioo 0 (1 / 8 : ℝ)) :
    firstExPlotField (firstExPlotReluctantBranch lam) lam = 0 ∧
      ODE.IsAsympStableEquilibrium (fun z ↦ firstExPlotField z lam)
        (firstExPlotReluctantBranch lam) := by
  let xStar := firstExPlotReluctantCore lam
  have hS_sq : Real.sqrt (4 + 64 * lam ^ 2) ^ 2 = 4 + 64 * lam ^ 2 := Real.sq_sqrt (by positivity)
  have hx0 : firstExCore.paramScalarField (firstExCoreParamResponse firstExPlotG) xStar lam = 0 :=
    funext (fin3_cases (by rw [firstExCore_paramScalarField_zero]; simp [xStar])
      (by rw [firstExCore_paramScalarField_one]; simp [xStar]; ring)
      (by
        rw [firstExCore_paramScalarField_two]
        simp only [Pi.zero_apply, firstExPlotG_apply, xStar, firstExPlotReluctantCore_one,
          firstExPlotReluctantCore_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
        have hcalc : -(2 - 8 * lam - Real.sqrt (4 + 64 * lam ^ 2)) / 8 + -2 * lam -
            (2 - 8 * lam - Real.sqrt (4 + 64 * lam ^ 2)) / 8 +
            8 * lam * ((2 - 8 * lam - Real.sqrt (4 + 64 * lam ^ 2)) / 8) +
            4 * ((2 - 8 * lam - Real.sqrt (4 + 64 * lam ^ 2)) / 8) ^ 2 =
            (Real.sqrt (4 + 64 * lam ^ 2) ^ 2 - (4 + 64 * lam ^ 2)) / 16 := by ring
        linear_combination hcalc + (1 / 16) * hS_sq))
  exact isAsympStable_firstExPlotCore hx0 (by simp; linarith [hlam.2])
    (by simp; linarith [hlam.1])
    (by simp only [firstExPlotReluctantCore_two]
        linarith [Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 4 + 64 * lam ^ 2)])

/-- Full synchrony-breaking, order of asynchrony $\bar{p} = 3$, linear $y_0, y_1 \sim \lambda^1$
growth, and exact cubic reluctant splitting $y_0(\lambda) - y_1(\lambda) \sim \lambda^3$ along
`firstExPlotReluctantBranch`. -/
theorem firstExPlotReluctantBranch_asymptotics :
    IsFullySyncBreaking firstExPlotReluctantCore ∧
      asynchronyOrder firstExPlotReluctantCore = 3 ∧
      HasAsymptoticPower (fun lam ↦ firstExPlotReluctantBranch lam (Sum.inr 0)) 1 ∧
      HasAsymptoticPower (fun lam ↦ firstExPlotReluctantBranch lam (Sum.inr 1)) 1 ∧
      HasAsymptoticPower (fun lam ↦
        firstExPlotReluctantBranch lam (Sum.inr 0) -
          firstExPlotReluctantBranch lam (Sum.inr 1)) 3 := by
  have hx2_rem : (fun lam : ℝ ↦ firstExPlotReluctantCore lam 2 - (-1) * lam) =O[𝓝[>] (0 : ℝ)]
      (fun lam ↦ lam ^ (2 : ℝ)) := by
    refine IsBigO.of_bound 4 (eventually_pos_nhdsGT.mono fun lam hlam ↦ ?_)
    have hS_pos : 2 ≤ 2 + Real.sqrt (4 + 64 * lam ^ 2) := by
      linarith [Real.sqrt_nonneg (4 + 64 * lam ^ 2)]
    have hsq : Real.sqrt (4 + 64 * lam ^ 2) ^ 2 = 4 + 64 * lam ^ 2 := Real.sq_sqrt (by positivity)
    have hident : firstExPlotReluctantCore lam 2 - (-1) * lam =
        -8 * lam ^ 2 / (2 + Real.sqrt (4 + 64 * lam ^ 2)) := by
      rw [firstExPlotReluctantCore_two, eq_div_iff (by linarith)]
      linear_combination -(1 / 8) * hsq
    rw [hident, Real.norm_eq_abs, Real.norm_eq_abs, Real.rpow_two, abs_div, abs_mul,
      abs_of_pos (by linarith : (0 : ℝ) < 2 + Real.sqrt (4 + 64 * lam ^ 2)),
      show |-8| = (8 : ℝ) by norm_num, abs_of_nonneg (sq_nonneg lam), div_le_iff₀ (by linarith)]
    nlinarith [sq_nonneg lam]
  have hx2_o1 : (fun lam : ℝ ↦ firstExPlotReluctantCore lam 2 - (-1) * lam) =o[𝓝[>] (0 : ℝ)]
      (fun lam ↦ lam ^ (1 : ℝ)) :=
    hx2_rem.trans_isLittleO (isLittleO_rpow_lt (by norm_num : (1 : ℝ) < 2))
  have hp10 : HasAsymptoticPower
      (fun lam ↦ firstExPlotReluctantCore lam 1 - firstExPlotReluctantCore lam 0) 1 :=
    (hasAsymptoticPower_const_mul_rpow (by norm_num : (-2 : ℝ) ≠ 0) 1).congr_eventuallyEq
      (eventually_pos_nhdsGT.mono fun lam _ ↦ by simp [Real.rpow_one])
  have hp20 : HasAsymptoticPower
      (fun lam ↦ firstExPlotReluctantCore lam 2 - firstExPlotReluctantCore lam 0) 1 :=
    ⟨-1, by norm_num, hx2_o1.congr' (eventually_pos_nhdsGT.mono fun lam _ ↦ by
      simp [Real.rpow_one]) EventuallyEq.rfl⟩
  have hp21 : HasAsymptoticPower
      (fun lam ↦ firstExPlotReluctantCore lam 2 - firstExPlotReluctantCore lam 1) 1 :=
    ⟨1, one_ne_zero, hx2_o1.congr' (eventually_pos_nhdsGT.mono fun lam _ ↦ by
      simp only [firstExPlotReluctantCore_one, Real.rpow_one]; ring) EventuallyEq.rfl⟩
  have hfsb : IsFullySyncBreaking firstExPlotReluctantCore := by
    refine fin3_cases ?_ ?_ ?_ <;> refine fin3_cases ?_ ?_ ?_ <;> intro hji
    all_goals first | omega | exact ⟨1, one_pos, hp10⟩ | exact ⟨1, one_pos, hp20⟩ |
      exact ⟨1, one_pos, hp21⟩
  have hasync : asynchronyOrder firstExPlotReluctantCore = 3 := by
    rw [asynchronyOrder_def, Fin.sum_univ_three, show Finset.Iio (0 : Fin 3) = ∅ by decide,
      show Finset.Iio (1 : Fin 3) = {0} by decide, show Finset.Iio (2 : Fin 3) = {0, 1} by decide,
      Finset.sum_empty, Finset.sum_singleton, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1),
      pairOrder_eq_of_hasAsymptoticPower one_pos hp10,
      pairOrder_eq_of_hasAsymptoticPower one_pos hp20,
      pairOrder_eq_of_hasAsymptoticPower one_pos hp21]
    norm_num
  have hx_O1 : ∀ i : Fin 3, (fun lam ↦ firstExPlotReluctantCore lam i) =O[𝓝[>] (0 : ℝ)]
      (fun lam ↦ lam ^ (1 : ℝ)) :=
    fin3_cases (by simpa using isBigO_zero (fun lam : ℝ ↦ lam ^ (1 : ℝ)) _)
      ((hp10.congr_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by simp)).isBigO)
      ((hp20.congr_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by simp)).isBigO)
  have huv_o1 : ∀ i j : Fin 3,
      (fun lam ↦ trigKernel (10 * firstExPlotReluctantCore lam i -
          12 * firstExPlotReluctantCore lam j) -
        (10 * firstExPlotReluctantCore lam i - 12 * firstExPlotReluctantCore lam j)) =o[𝓝[>] 0]
      (fun lam ↦ lam ^ (1 : ℝ)) := fun i j ↦ by
    let v : ℝ → ℝ := fun lam ↦
      10 * firstExPlotReluctantCore lam i - 12 * firstExPlotReluctantCore lam j
    have hv : v =O[𝓝[>] (0 : ℝ)] (fun lam ↦ lam ^ (1 : ℝ)) :=
      ((hx_O1 i).const_mul_left 10).sub ((hx_O1 j).const_mul_left 12)
    have hq : (fun lam ↦ (v lam) ^ 2 / 2) =O[𝓝[>] (0 : ℝ)] (fun lam ↦ lam ^ (2 : ℝ)) := by
      refine ((hv.mul hv).const_mul_left (1 / 2)).congr'
        (Filter.Eventually.of_forall fun _ ↦ by ring)
        (eventually_pos_nhdsGT.mono fun lam hlam ↦ ?_)
      dsimp only; rw [← Real.rpow_add hlam]; norm_num
    have hcub := (trigKernel_sub_quad_isBigO one_pos hv).trans_isLittleO
      (isLittleO_rpow_lt (by norm_num : (1 : ℝ) < 3 * 1))
    exact (hcub.sub (hq.trans_isLittleO (isLittleO_rpow_lt (by norm_num : (1 : ℝ) < 2))))
      |>.congr_left fun lam ↦ by dsimp [v]; ring
  have hsum_o1 : (fun lam ↦ (firstExPlotReluctantCore lam 0 + firstExPlotReluctantCore lam 1 +
      firstExPlotReluctantCore lam 2) - (-3) * lam ^ (1 : ℝ)) =o[𝓝[>] (0 : ℝ)]
      (fun lam ↦ lam ^ (1 : ℝ)) :=
    hx2_o1.congr' (eventually_pos_nhdsGT.mono fun lam _ ↦ by
      simp only [firstExPlotReluctantCore_zero, firstExPlotReluctantCore_one, Real.rpow_one]; ring)
      EventuallyEq.rfl
  have hy0_pow : HasAsymptoticPower (fun lam ↦ firstExPlotReluctantBranch lam (Sum.inr 0)) 1 :=
    ⟨8 / 5, by norm_num, (((((huv_o1 0 1).add (huv_o1 1 2)).add (huv_o1 2 0)).const_mul_left
      (-1 / 5)).add (hsum_o1.const_mul_left (2 / 5))).congr'
      (eventually_pos_nhdsGT.mono fun lam _ ↦ by
        simp only [firstExPlotReluctantBranch_def, Sum.elim_inr, trigEquilY_zero_apply,
          trigEquilY0_def, Real.rpow_one]; ring) EventuallyEq.rfl⟩
  have hy1_pow : HasAsymptoticPower (fun lam ↦ firstExPlotReluctantBranch lam (Sum.inr 1)) 1 :=
    ⟨8 / 5, by norm_num, (((((huv_o1 0 2).add (huv_o1 1 0)).add (huv_o1 2 1)).const_mul_left
      (-1 / 5)).add (hsum_o1.const_mul_left (2 / 5))).congr'
      (eventually_pos_nhdsGT.mono fun lam _ ↦ by
        simp only [firstExPlotReluctantBranch_def, Sum.elim_inr, trigEquilY_one_apply,
          trigEquilY1_def, Real.rpow_one]; ring) EventuallyEq.rfl⟩
  have hdiff_pow : HasAsymptoticPower (fun lam ↦
      firstExPlotReluctantBranch lam (Sum.inr 0) -
        firstExPlotReluctantBranch lam (Sum.inr 1)) 3 := by
    have hvand : HasAsymptoticPower (fun lam ↦
        264 * ((firstExPlotReluctantCore lam 1 - firstExPlotReluctantCore lam 0) *
          (firstExPlotReluctantCore lam 2 - firstExPlotReluctantCore lam 0) *
          (firstExPlotReluctantCore lam 2 - firstExPlotReluctantCore lam 1))) 3 := by
      simpa [show (1 : ℝ) + 1 + 1 = 3 by norm_num] using
        ((hp10.mul hp20).mul hp21).const_mul (by norm_num : (264 : ℝ) ≠ 0)
    have hrem_o3 := (trigEquilY_diff_sub_vandermonde_isBigO hx_O1).trans_isLittleO
      (isLittleO_rpow_lt (by norm_num : (3 : ℝ) < 4 * 1))
    exact ((HasAsymptoticPower.congr_add_isLittleO hrem_o3).mpr hvand).congr_eventuallyEq
      (Filter.Eventually.of_forall fun lam ↦ by simp [firstExPlotReluctantBranch_def])
  exact ⟨hfsb, hasync, hy0_pow, hy1_pow, hdiff_pow⟩

end FirstExPlot

end Papers.arxiv_2311_17186.Hypernetwork
