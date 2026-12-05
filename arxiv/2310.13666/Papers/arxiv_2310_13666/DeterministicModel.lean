module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Anna C Nelson, Melissa M Rolls,
Maria-Veronica Ciocanel, and Scott A McKinley, "Minimal Mechanisms of Microtubule Length
Regulation in Living Cells", arXiv:2310.13666 (v3), https://arxiv.org/abs/2310.13666v3.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2310_13666.ActiveMicrotubules
public import Papers.arxiv_2310_13666.CatastropheRate
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import TauCeti.Topology.EMetricSpace.Lipschitz

/-!
# Deterministic Mean-Field ODE System and Nondimensionalization

Formalizes the reduced deterministic mean-field ODE system and its nondimensionalization from
Sections 3.1–3.2 of `arXiv:2310.13666v3` (Definition `defn:ode`, Eqs. `(4)`–`(5)`, Table
`tab:nondim`, Eq. `(12)`, and the domain/regularity setup of Proposition `prop:ode-well-posed`).

## Main declarations

- `Papers.arxiv_2310_13666.stateVec`: canonical state vector `(ℓ, gP, gM)` in
  `EuclideanSpace ℝ (Fin 3)`.
- `Papers.arxiv_2310_13666.DimParams`, `Papers.arxiv_2310_13666.DimParams.IsValid`,
  `Papers.arxiv_2310_13666.dimVectorFieldM`, `Papers.arxiv_2310_13666.dimVectorField`,
  `Papers.arxiv_2310_13666.dimVectorFieldM_sol_equiv`: dimensional mean-field ODE vector fields
  and trajectory equivalence between polymer mass `M` and per-microtubule mean length `L`.
- `Papers.arxiv_2310_13666.NondimParams`, `Papers.arxiv_2310_13666.NondimParams.IsValid`,
  `Papers.arxiv_2310_13666.DimParams.nondim`, `Papers.arxiv_2310_13666.nondimVectorField`,
  `Papers.arxiv_2310_13666.odeDomain`, `Papers.arxiv_2310_13666.odeDomainClosure`,
  `Papers.arxiv_2310_13666.dim_nondim_ode_bridge`,
  `Papers.arxiv_2310_13666.dim_nondim_sol_equiv`: nondimensional parameters, vector field, open
  domain, and rescaling bridges.
- `Papers.arxiv_2310_13666.continuousOn_nondimVectorField`,
  `Papers.arxiv_2310_13666.locallyLipschitzOn_nondimVectorField`,
  `Papers.arxiv_2310_13666.locallyLipschitzOn_nondimVectorField_linear`,
  `Papers.arxiv_2310_13666.exists_isCatastropheShape_not_locallyLipschitzOn`: continuity, local
  Lipschitz regularity on `odeDomain`, and cusp counterexample.

## Source correspondence

- Definition 3.2, Eq. `(4)`, Eq. `(5)`, and Eq. `(6)` (`\label{eq:tubulin-flux}`,
  `arXiv:2310.13666v3`,
  Section 3.1): `DimParams`, `dimVectorFieldM`, `dimVectorField`, `dimVectorFieldM_sol_equiv`.
- Table 2, Eq. `(12)`, and Proposition 3.3
  domain/regularity (`\label{prop:ode-well-posed}`, `arXiv:2310.13666v3`, Section 3.2):
  `NondimParams`, `DimParams.nondim`, `nondimVectorField`, `odeDomain`, `dim_nondim_ode_bridge`,
  `dim_nondim_sol_equiv`, `locallyLipschitzOn_nondimVectorField`.

## Formalization Notes

1. In Eq. `(12)` (`\label{eq:defn-ode-nondim}`, `arXiv:2310.13666v3` line 527), `(g^-)'` uses
   `\ndlambdamin` inside `max` instead of `\lambdasg \cdot \ndlambdamin`;
   `exists_dimParams_nondim_minus_mismatch` witnesses this discrepancy inside `odeDomain`. Both
   forms coincide when `\lambda_{s\to g}^+ = \lambda_{s\to g}^-`.
2. In the proof of Proposition 3.3 (`arXiv:2310.13666v3` line 539), `IsCatastropheShape φ` alone
   does not yield local Lipschitzness on `odeDomain`
   (`exists_isCatastropheShape_not_locallyLipschitzOn`), though local Lipschitzness holds whenever
   `φ` is locally Lipschitz on `(0, ∞)` (including `linearCatastropheShape`).
-/

public section

noncomputable section

namespace Papers.arxiv_2310_13666

open Filter Set
open scoped NNReal Topology

/-! ### Canonical Euclidean state vectors -/

/-- Canonical three-dimensional state vector `(ℓ, gP, gM)` in `EuclideanSpace ℝ (Fin 3)`. -/
def stateVec (ℓ gP gM : ℝ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![ℓ, gP, gM]

/-- Definitional unfolding of `stateVec`. -/
theorem stateVec_def (ℓ gP gM : ℝ) : stateVec ℓ gP gM = WithLp.toLp 2 ![ℓ, gP, gM] := by rfl

/-- Zeroth coordinate evaluation of `stateVec`. -/
@[simp, grind =] theorem stateVec_apply_zero (ℓ gP gM : ℝ) : stateVec ℓ gP gM 0 = ℓ := by rfl
/-- First coordinate evaluation of `stateVec`. -/
@[simp, grind =] theorem stateVec_apply_one (ℓ gP gM : ℝ) : stateVec ℓ gP gM 1 = gP := by rfl
/-- Second coordinate evaluation of `stateVec`. -/
@[simp, grind =] theorem stateVec_apply_two (ℓ gP gM : ℝ) : stateVec ℓ gP gM 2 = gM := by rfl

/-- Eta reconstruction for `EuclideanSpace ℝ (Fin 3)` via `stateVec`. -/
theorem stateVec_eta (x : EuclideanSpace ℝ (Fin 3)) : stateVec (x 0) (x 1) (x 2) = x := by
  ext i; fin_cases i <;> simp

/-- Injectivity equivalence for `stateVec`. -/
theorem stateVec_inj {ℓ₁ gP₁ gM₁ ℓ₂ gP₂ gM₂ : ℝ} :
    stateVec ℓ₁ gP₁ gM₁ = stateVec ℓ₂ gP₂ gM₂ ↔ ℓ₁ = ℓ₂ ∧ gP₁ = gP₂ ∧ gM₁ = gM₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_, ?_⟩, fun ⟨h0, h1, h2⟩ ↦ by subst h0 h1 h2; rfl⟩ <;>
    [simpa using congrArg (· 0) h; simpa using congrArg (· 1) h; simpa using congrArg (· 2) h]

/-- Scalar multiplication distributes across `stateVec` coordinates. -/
@[simp] theorem stateVec_smul (c ℓ gP gM : ℝ) :
    c • stateVec ℓ gP gM = stateVec (c * ℓ) (c * gP) (c * gM) := by
  ext i; fin_cases i <;> simp [PiLp.smul_apply]

private lemma stateVec_eq_basis (a b c : ℝ) : stateVec a b c =
    a • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) + b • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
      c • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  ext i; fin_cases i <;> simp [PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single]

/-- Continuity of `stateVec` on `ℝ × ℝ × ℝ`. -/
theorem continuous_stateVec : Continuous (fun p : ℝ × ℝ × ℝ ↦ stateVec p.1 p.2.1 p.2.2) := by
  rw [show (fun p : ℝ × ℝ × ℝ ↦ stateVec p.1 p.2.1 p.2.2) =
      (fun p ↦ WithLp.toLp 2 ![p.1, p.2.1, p.2.2]) from funext fun _ ↦ stateVec_def _ _ _]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i <;> [exact continuous_fst; exact continuous_fst.comp continuous_snd;
    exact continuous_snd.comp continuous_snd]

/-- Continuity of a `stateVec`-valued map from coordinate continuity. -/
theorem Continuous.stateVec {α : Type*} [TopologicalSpace α] {f g h : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous (fun t ↦ stateVec (f t) (g t) (h t)) :=
  continuous_stateVec.comp (hf.prodMk (hg.prodMk hh))

/-- Continuity on a set of a `stateVec`-valued map from coordinate continuity on that set. -/
theorem ContinuousOn.stateVec {α : Type*} [TopologicalSpace α] {s : Set α} {f g h : α → ℝ}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) (hh : ContinuousOn h s) :
    ContinuousOn (fun t ↦ stateVec (f t) (g t) (h t)) s :=
  continuous_stateVec.comp_continuousOn (hf.prodMk (hg.prodMk hh))

/-- Equivalence between `HasDerivWithinAt` for a `stateVec`-valued curve and its coordinates. -/
theorem hasDerivWithinAt_stateVec_iff {f g h : ℝ → ℝ} {f' g' h' : ℝ} {s : Set ℝ} {t : ℝ} :
    HasDerivWithinAt (fun τ ↦ stateVec (f τ) (g τ) (h τ)) (stateVec f' g' h') s t ↔
      HasDerivWithinAt f f' s t ∧ HasDerivWithinAt g g' s t ∧ HasDerivWithinAt h h' s t := by
  refine ⟨fun hv ↦ ⟨?_, ?_, ?_⟩, fun ⟨hf, hg, hh⟩ ↦ ?_⟩
  · simpa only [Function.comp_def, ContinuousLinearMap.coe_coe, EuclideanSpace.coe_proj,
      stateVec_apply_zero] using
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivWithinAt t hv
  · simpa only [Function.comp_def, ContinuousLinearMap.coe_coe, EuclideanSpace.coe_proj,
      stateVec_apply_one] using
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivWithinAt t hv
  · simpa only [Function.comp_def, ContinuousLinearMap.coe_coe, EuclideanSpace.coe_proj,
      stateVec_apply_two] using
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivWithinAt t hv
  · simp_rw [stateVec_eq_basis]
    exact ((hf.smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).add
      (hg.smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)))).add
        (hh.smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))

/-- Equivalence between `HasDerivAt` for a `stateVec`-valued curve and its three coordinates. -/
theorem hasDerivAt_stateVec_iff {f g h : ℝ → ℝ} {f' g' h' t : ℝ} :
    HasDerivAt (fun τ ↦ stateVec (f τ) (g τ) (h τ)) (stateVec f' g' h') t ↔
      HasDerivAt f f' t ∧ HasDerivAt g g' t ∧ HasDerivAt h h' t := by
  simpa only [← hasDerivWithinAt_univ] using
    (hasDerivWithinAt_stateVec_iff (s := univ) (f := f) (g := g) (h := h))

private lemma hasDerivWithinAt_stateVec_vec_iff {f g h : ℝ → ℝ}
    {v : EuclideanSpace ℝ (Fin 3)} {s : Set ℝ} {t : ℝ} :
    HasDerivWithinAt (fun τ ↦ stateVec (f τ) (g τ) (h τ)) v s t ↔
      HasDerivWithinAt f (v 0) s t ∧ HasDerivWithinAt g (v 1) s t ∧ HasDerivWithinAt h (v 2) s t :=
  by simpa only [stateVec_eta] using (hasDerivWithinAt_stateVec_iff (f := f) (g := g) (h := h)
    (f' := v 0) (g' := v 1) (h' := v 2) (s := s) (t := t))

/-! ### Dimensional and nondimensional parameter bundles -/

/-- Dimensional parameter bundle for the microtubule length-regulation ODE system. -/
@[ext] structure DimParams where
  /-- Maximum polymerization speed at the plus end. -/ vgPlus : ℝ
  /-- Maximum polymerization speed at the minus end. -/ vgMinus : ℝ
  /-- Depolymerization speed at the plus end. -/ vsPlus : ℝ
  /-- Depolymerization speed at the minus end. -/ vsMinus : ℝ
  /-- Baseline catastrophe rate at `L0` for the plus end. -/ lamGsPlus : ℝ
  /-- Baseline catastrophe rate at `L0` for the minus end. -/ lamGsMinus : ℝ
  /-- Rescue switch rate at the plus end. -/ lamSgPlus : ℝ
  /-- Rescue switch rate at the minus end. -/ lamSgMinus : ℝ
  /-- Minimum catastrophe rate floor for short microtubules. -/ lamMin : ℝ
  /-- Characteristic microtubule length scale. -/ L0 : ℝ
  /-- Critical near-zero length scale used in `ψ`. -/ Lcrit : ℝ
  /-- Total tubulin content in the system. -/ Ttot : ℝ
  /-- Michaelis--Menten half-saturation constant for free tubulin. -/ Fhalf : ℝ
  /-- Length-dependence slope parameter for the catastrophe rate. -/ γ : ℝ
  /-- Shape parameter of the active microtubule proportion function. -/ α : ℝ
  /-- Fixed number of microtubules sharing the tubulin pool. -/ N : ℕ

namespace DimParams

/-- Admissibility conditions on `DimParams` matching the physical parameter regime. -/
def IsValid (d : DimParams) : Prop :=
  0 < d.vgPlus ∧ 0 < d.vgMinus ∧ 0 < d.vsPlus ∧ 0 < d.vsMinus ∧ 0 < d.lamGsPlus ∧
    0 < d.lamGsMinus ∧ 0 < d.lamSgPlus ∧ 0 < d.lamSgMinus ∧ 0 < d.lamMin ∧ 0 < d.L0 ∧
    0 < d.Lcrit ∧ 0 < d.Ttot ∧ 0 < d.Fhalf ∧ d.lamMin < d.lamGsPlus ∧ d.lamMin < d.lamGsMinus ∧
    0 ≤ d.γ ∧ 1 ≤ d.α ∧ 0 < d.N ∧ (d.N : ℝ) * d.L0 < d.Ttot

/-- Definitional unfolding of `DimParams.IsValid`. -/
theorem isValid_def (d : DimParams) : d.IsValid =
    (0 < d.vgPlus ∧ 0 < d.vgMinus ∧ 0 < d.vsPlus ∧ 0 < d.vsMinus ∧ 0 < d.lamGsPlus ∧
      0 < d.lamGsMinus ∧ 0 < d.lamSgPlus ∧ 0 < d.lamSgMinus ∧ 0 < d.lamMin ∧ 0 < d.L0 ∧
      0 < d.Lcrit ∧ 0 < d.Ttot ∧ 0 < d.Fhalf ∧ d.lamMin < d.lamGsPlus ∧ d.lamMin < d.lamGsMinus ∧
      0 ≤ d.γ ∧ 1 ≤ d.α ∧ 0 < d.N ∧ (d.N : ℝ) * d.L0 < d.Ttot) := by rfl

/-- Characterization of `DimParams.IsValid`. -/
@[simp, grind =] theorem isValid_iff {d : DimParams} : d.IsValid ↔
    0 < d.vgPlus ∧ 0 < d.vgMinus ∧ 0 < d.vsPlus ∧ 0 < d.vsMinus ∧ 0 < d.lamGsPlus ∧
      0 < d.lamGsMinus ∧ 0 < d.lamSgPlus ∧ 0 < d.lamSgMinus ∧ 0 < d.lamMin ∧ 0 < d.L0 ∧
      0 < d.Lcrit ∧ 0 < d.Ttot ∧ 0 < d.Fhalf ∧ d.lamMin < d.lamGsPlus ∧ d.lamMin < d.lamGsMinus ∧
      0 ≤ d.γ ∧ 1 ≤ d.α ∧ 0 < d.N ∧ (d.N : ℝ) * d.L0 < d.Ttot := by rfl

namespace IsValid
variable {d : DimParams}
/-- `0 < vgPlus`. -/ theorem vgPlus_pos (h : d.IsValid) : 0 < d.vgPlus := h.1
/-- `0 < vgMinus`. -/ theorem vgMinus_pos (h : d.IsValid) : 0 < d.vgMinus := h.2.1
/-- `0 < vsPlus`. -/ theorem vsPlus_pos (h : d.IsValid) : 0 < d.vsPlus := h.2.2.1
/-- `0 < vsMinus`. -/ theorem vsMinus_pos (h : d.IsValid) : 0 < d.vsMinus := h.2.2.2.1
/-- `0 < lamGsPlus`. -/ theorem lamGsPlus_pos (h : d.IsValid) : 0 < d.lamGsPlus := h.2.2.2.2.1
/-- `0 < lamGsMinus`. -/ theorem lamGsMinus_pos (h : d.IsValid) : 0 < d.lamGsMinus := h.2.2.2.2.2.1
/-- `0 < lamSgPlus`. -/ theorem lamSgPlus_pos (h : d.IsValid) : 0 < d.lamSgPlus := h.2.2.2.2.2.2.1
/-- `0 < lamSgMinus`. -/
theorem lamSgMinus_pos (h : d.IsValid) : 0 < d.lamSgMinus := h.2.2.2.2.2.2.2.1
/-- `0 < lamMin`. -/ theorem lamMin_pos (h : d.IsValid) : 0 < d.lamMin := h.2.2.2.2.2.2.2.2.1
/-- `0 < L0`. -/ theorem L0_pos (h : d.IsValid) : 0 < d.L0 := h.2.2.2.2.2.2.2.2.2.1
/-- `0 < Lcrit`. -/ theorem Lcrit_pos (h : d.IsValid) : 0 < d.Lcrit := h.2.2.2.2.2.2.2.2.2.2.1
/-- `0 < Ttot`. -/ theorem Ttot_pos (h : d.IsValid) : 0 < d.Ttot := h.2.2.2.2.2.2.2.2.2.2.2.1
/-- `0 < Fhalf`. -/ theorem Fhalf_pos (h : d.IsValid) : 0 < d.Fhalf := h.2.2.2.2.2.2.2.2.2.2.2.2.1
/-- `lamMin < lamGsPlus`. -/
theorem lamMin_lt_lamGsPlus (h : d.IsValid) : d.lamMin < d.lamGsPlus :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
/-- `lamMin < lamGsMinus`. -/
theorem lamMin_lt_lamGsMinus (h : d.IsValid) : d.lamMin < d.lamGsMinus :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
/-- `0 ≤ γ`. -/ theorem gamma_nonneg (h : d.IsValid) : 0 ≤ d.γ := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
/-- `1 ≤ α`. -/
theorem one_le_alpha (h : d.IsValid) : 1 ≤ d.α := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
/-- `0 < α`. -/ theorem alpha_pos (h : d.IsValid) : 0 < d.α := zero_lt_one.trans_le h.one_le_alpha
/-- `0 < N`. -/ theorem N_pos (h : d.IsValid) : 0 < d.N := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
/-- `0 < (N : ℝ)`. -/ theorem N_cast_pos (h : d.IsValid) : (0 : ℝ) < d.N := Nat.cast_pos.mpr h.N_pos
/-- `N ≠ 0`. -/ theorem N_ne_zero (h : d.IsValid) : d.N ≠ 0 := h.N_pos.ne'
/-- `N * L0 < Ttot`. -/ theorem N_mul_L0_lt_Ttot (h : d.IsValid) : (d.N : ℝ) * d.L0 < d.Ttot :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
/-- `L0 < Ttot / N`. -/ theorem L0_lt_Ttot_div_N (h : d.IsValid) : d.L0 < d.Ttot / d.N :=
  (lt_div_iff₀' h.N_cast_pos).mpr h.N_mul_L0_lt_Ttot
/-- `0 < Ttot / N`. -/ theorem Ttot_div_N_pos (h : d.IsValid) : 0 < d.Ttot / d.N :=
  div_pos h.Ttot_pos h.N_cast_pos
end IsValid

end DimParams

/-- Nondimensional parameter bundle for the rescaled microtubule ODE system. -/
@[ext] structure NondimParams where
  /-- Ratio `vgPlus / vsPlus`. -/ vPlus : ℝ
  /-- Ratio `vgMinus / vsMinus`. -/ vMinus : ℝ
  /-- Ratio `vgPlus / vgMinus`. -/ vg : ℝ
  /-- Ratio `vsPlus / vsMinus`. -/ vs : ℝ
  /-- Ratio `lamGsPlus / lamSgPlus`. -/ lamPlus : ℝ
  /-- Ratio `lamGsMinus / lamSgMinus`. -/ lamMinus : ℝ
  /-- Ratio `lamGsPlus / lamGsMinus`. -/ lamGs : ℝ
  /-- Ratio `lamSgPlus / lamSgMinus`. -/ lamSg : ℝ
  /-- Normalized minimum catastrophe rate `lamMin / lamSgPlus`. -/ ndLamMin : ℝ
  /-- Dimensionless total tubulin `Ttot / Lchar`. -/ Tnd : ℝ
  /-- Dimensionless plus-end length-dependence magnitude `γ * L0 / lamGsPlus`. -/ etaPlus : ℝ
  /-- Dimensionless minus-end length-dependence magnitude `γ * L0 / lamGsMinus`. -/ etaMinus : ℝ
  /-- Shape parameter `1 + etaPlus` for `ψ`. -/ alpha : ℝ
  /-- Dimensionless plus-end growth run length `(vgPlus / lamGsPlus) / Lchar`. -/ deltaGPlus : ℝ
  /-- Dimensionless minus-end growth run length. -/ deltaGMinus : ℝ
  /-- Dimensionless plus-end shrinking run length. -/ deltaSPlus : ℝ
  /-- Dimensionless minus-end shrinking run length. -/ deltaSMinus : ℝ
  /-- Dimensionless Michaelis--Menten half-saturation constant `Fhalf / Lchar`. -/ fHalf : ℝ
  /-- Dimensionless critical length `Lcrit / Lchar`. -/ ellCrit : ℝ
  /-- Dimensionless characteristic length `L0 / Lchar`. -/ ell0 : ℝ
  /-- Fixed number of microtubules sharing the tubulin pool. -/ N : ℕ

namespace NondimParams

/-- Admissibility conditions on `NondimParams`: `etaPlus, etaMinus ≥ 0`, `N * ell0 < Tnd`,
and all remaining nondimensional parameters strictly positive. -/
def IsValid (p : NondimParams) : Prop :=
  0 ≤ p.etaPlus ∧ 0 ≤ p.etaMinus ∧ (p.N : ℝ) * p.ell0 < p.Tnd ∧ 0 < p.vPlus ∧ 0 < p.vMinus ∧
    0 < p.vg ∧ 0 < p.vs ∧ 0 < p.lamPlus ∧ 0 < p.lamMinus ∧ 0 < p.lamGs ∧ 0 < p.lamSg ∧
    0 < p.ndLamMin ∧ 0 < p.alpha ∧ 0 < p.deltaGPlus ∧ 0 < p.deltaGMinus ∧ 0 < p.deltaSPlus ∧
    0 < p.deltaSMinus ∧ 0 < p.fHalf ∧ 0 < p.ellCrit ∧ 0 < p.ell0 ∧ 0 < p.N

/-- Definitional unfolding of `NondimParams.IsValid`. -/
theorem isValid_def (p : NondimParams) : p.IsValid =
    (0 ≤ p.etaPlus ∧ 0 ≤ p.etaMinus ∧ (p.N : ℝ) * p.ell0 < p.Tnd ∧ 0 < p.vPlus ∧ 0 < p.vMinus ∧
      0 < p.vg ∧ 0 < p.vs ∧ 0 < p.lamPlus ∧ 0 < p.lamMinus ∧ 0 < p.lamGs ∧ 0 < p.lamSg ∧
      0 < p.ndLamMin ∧ 0 < p.alpha ∧ 0 < p.deltaGPlus ∧ 0 < p.deltaGMinus ∧ 0 < p.deltaSPlus ∧
      0 < p.deltaSMinus ∧ 0 < p.fHalf ∧ 0 < p.ellCrit ∧ 0 < p.ell0 ∧ 0 < p.N) := by rfl

/-- Characterization of `NondimParams.IsValid`. -/
@[simp, grind =] theorem isValid_iff {p : NondimParams} : p.IsValid ↔
    0 ≤ p.etaPlus ∧ 0 ≤ p.etaMinus ∧ (p.N : ℝ) * p.ell0 < p.Tnd ∧ 0 < p.vPlus ∧ 0 < p.vMinus ∧
      0 < p.vg ∧ 0 < p.vs ∧ 0 < p.lamPlus ∧ 0 < p.lamMinus ∧ 0 < p.lamGs ∧ 0 < p.lamSg ∧
      0 < p.ndLamMin ∧ 0 < p.alpha ∧ 0 < p.deltaGPlus ∧ 0 < p.deltaGMinus ∧ 0 < p.deltaSPlus ∧
      0 < p.deltaSMinus ∧ 0 < p.fHalf ∧ 0 < p.ellCrit ∧ 0 < p.ell0 ∧ 0 < p.N := by rfl

namespace IsValid
variable {p : NondimParams}
/-- `0 ≤ etaPlus`. -/ theorem etaPlus_nonneg (h : p.IsValid) : 0 ≤ p.etaPlus := h.1
/-- `0 ≤ etaMinus`. -/ theorem etaMinus_nonneg (h : p.IsValid) : 0 ≤ p.etaMinus := h.2.1
/-- `N * ell0 < Tnd`. -/
theorem N_mul_ell0_lt_Tnd (h : p.IsValid) : (p.N : ℝ) * p.ell0 < p.Tnd := h.2.2.1
/-- `0 < vPlus`. -/ theorem vPlus_pos (h : p.IsValid) : 0 < p.vPlus := h.2.2.2.1
/-- `0 < vMinus`. -/ theorem vMinus_pos (h : p.IsValid) : 0 < p.vMinus := h.2.2.2.2.1
/-- `0 < vg`. -/ theorem vg_pos (h : p.IsValid) : 0 < p.vg := h.2.2.2.2.2.1
/-- `0 < vs`. -/ theorem vs_pos (h : p.IsValid) : 0 < p.vs := h.2.2.2.2.2.2.1
/-- `0 < lamPlus`. -/ theorem lamPlus_pos (h : p.IsValid) : 0 < p.lamPlus := h.2.2.2.2.2.2.2.1
/-- `0 < lamMinus`. -/ theorem lamMinus_pos (h : p.IsValid) : 0 < p.lamMinus := h.2.2.2.2.2.2.2.2.1
/-- `0 < lamGs`. -/ theorem lamGs_pos (h : p.IsValid) : 0 < p.lamGs := h.2.2.2.2.2.2.2.2.2.1
/-- `0 < lamSg`. -/ theorem lamSg_pos (h : p.IsValid) : 0 < p.lamSg := h.2.2.2.2.2.2.2.2.2.2.1
/-- `0 < ndLamMin`. -/
theorem ndLamMin_pos (h : p.IsValid) : 0 < p.ndLamMin := h.2.2.2.2.2.2.2.2.2.2.2.1
/-- `0 < alpha`. -/ theorem alpha_pos (h : p.IsValid) : 0 < p.alpha := h.2.2.2.2.2.2.2.2.2.2.2.2.1
/-- `0 < deltaGPlus`. -/
theorem deltaGPlus_pos (h : p.IsValid) : 0 < p.deltaGPlus := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
/-- `0 < deltaGMinus`. -/
theorem deltaGMinus_pos (h : p.IsValid) : 0 < p.deltaGMinus := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
/-- `0 < deltaSPlus`. -/
theorem deltaSPlus_pos (h : p.IsValid) : 0 < p.deltaSPlus := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
/-- `0 < deltaSMinus`. -/
theorem deltaSMinus_pos (h : p.IsValid) : 0 < p.deltaSMinus := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
/-- `0 < fHalf`. -/
theorem fHalf_pos (h : p.IsValid) : 0 < p.fHalf := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
/-- `0 < ellCrit`. -/
theorem ellCrit_pos (h : p.IsValid) : 0 < p.ellCrit := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
/-- `0 < ell0`. -/
theorem ell0_pos (h : p.IsValid) : 0 < p.ell0 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
/-- `0 < N`. -/ theorem N_pos (h : p.IsValid) : 0 < p.N := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
/-- `0 < (N : ℝ)`. -/ theorem N_cast_pos (h : p.IsValid) : (0 : ℝ) < p.N := Nat.cast_pos.mpr h.N_pos
/-- `N ≠ 0`. -/ theorem N_ne_zero (h : p.IsValid) : p.N ≠ 0 := h.N_pos.ne'
/-- `0 < Tnd`. -/ theorem Tnd_pos (h : p.IsValid) : 0 < p.Tnd :=
  (mul_pos h.N_cast_pos h.ell0_pos).trans h.N_mul_ell0_lt_Tnd
/-- `0 < Tnd / N`. -/ theorem Tnd_div_N_pos (h : p.IsValid) : 0 < p.Tnd / p.N :=
  div_pos h.Tnd_pos h.N_cast_pos
/-- `ell0 < Tnd / N`. -/ theorem ell0_lt_Tnd_div_N (h : p.IsValid) : p.ell0 < p.Tnd / p.N :=
  (lt_div_iff₀' h.N_cast_pos).mpr h.N_mul_ell0_lt_Tnd
end IsValid

end NondimParams

namespace DimParams

/-- Nondimensionalization map sending dimensional parameters `d` (with `tchar = 1 / d.lamSgPlus`
and `Lchar = d.L0`) to `NondimParams`. -/
def nondim (d : DimParams) : NondimParams :=
  { vPlus := d.vgPlus / d.vsPlus, vMinus := d.vgMinus / d.vsMinus, vg := d.vgPlus / d.vgMinus,
    vs := d.vsPlus / d.vsMinus, lamPlus := d.lamGsPlus / d.lamSgPlus,
    lamMinus := d.lamGsMinus / d.lamSgMinus, lamGs := d.lamGsPlus / d.lamGsMinus,
    lamSg := d.lamSgPlus / d.lamSgMinus, ndLamMin := d.lamMin / d.lamSgPlus, Tnd := d.Ttot / d.L0,
    etaPlus := d.γ * d.L0 / d.lamGsPlus, etaMinus := d.γ * d.L0 / d.lamGsMinus,
    alpha := 1 + d.γ * d.L0 / d.lamGsPlus, deltaGPlus := (d.vgPlus / d.lamGsPlus) / d.L0,
    deltaGMinus := (d.vgMinus / d.lamGsMinus) / d.L0,
    deltaSPlus := (d.vsPlus / d.lamSgPlus) / d.L0, deltaSMinus := (d.vsMinus / d.lamSgMinus) / d.L0,
    fHalf := d.Fhalf / d.L0, ellCrit := d.Lcrit / d.L0, ell0 := 1, N := d.N }

/-- Definitional unfolding of `DimParams.nondim`. -/
theorem nondim_def (d : DimParams) : d.nondim =
    { vPlus := d.vgPlus / d.vsPlus, vMinus := d.vgMinus / d.vsMinus, vg := d.vgPlus / d.vgMinus,
      vs := d.vsPlus / d.vsMinus, lamPlus := d.lamGsPlus / d.lamSgPlus,
      lamMinus := d.lamGsMinus / d.lamSgMinus, lamGs := d.lamGsPlus / d.lamGsMinus,
      lamSg := d.lamSgPlus / d.lamSgMinus, ndLamMin := d.lamMin / d.lamSgPlus,
      Tnd := d.Ttot / d.L0, etaPlus := d.γ * d.L0 / d.lamGsPlus,
      etaMinus := d.γ * d.L0 / d.lamGsMinus, alpha := 1 + d.γ * d.L0 / d.lamGsPlus,
      deltaGPlus := (d.vgPlus / d.lamGsPlus) / d.L0,
      deltaGMinus := (d.vgMinus / d.lamGsMinus) / d.L0,
      deltaSPlus := (d.vsPlus / d.lamSgPlus) / d.L0,
      deltaSMinus := (d.vsMinus / d.lamSgMinus) / d.L0,
      fHalf := d.Fhalf / d.L0, ellCrit := d.Lcrit / d.L0, ell0 := 1, N := d.N } := by rfl

section NondimSimp
variable (d : DimParams)
/-- `vPlus` of `nondim`. -/ @[simp] theorem nondim_vPlus : d.nondim.vPlus = d.vgPlus / d.vsPlus :=
  by rfl
/-- `vMinus` of `nondim`. -/
@[simp] theorem nondim_vMinus : d.nondim.vMinus = d.vgMinus / d.vsMinus := by rfl
/-- `vg` of `nondim`. -/ @[simp] theorem nondim_vg : d.nondim.vg = d.vgPlus / d.vgMinus := by rfl
/-- `vs` of `nondim`. -/ @[simp] theorem nondim_vs : d.nondim.vs = d.vsPlus / d.vsMinus := by rfl
/-- `lamPlus` of `nondim`. -/
@[simp] theorem nondim_lamPlus : d.nondim.lamPlus = d.lamGsPlus / d.lamSgPlus := by rfl
/-- `lamMinus` of `nondim`. -/
@[simp] theorem nondim_lamMinus : d.nondim.lamMinus = d.lamGsMinus / d.lamSgMinus := by rfl
/-- `lamGs` of `nondim`. -/
@[simp] theorem nondim_lamGs : d.nondim.lamGs = d.lamGsPlus / d.lamGsMinus := by rfl
/-- `lamSg` of `nondim`. -/
@[simp] theorem nondim_lamSg : d.nondim.lamSg = d.lamSgPlus / d.lamSgMinus := by rfl
/-- `ndLamMin` of `nondim`. -/
@[simp] theorem nondim_ndLamMin : d.nondim.ndLamMin = d.lamMin / d.lamSgPlus := by rfl
/-- `Tnd` of `nondim`. -/ @[simp] theorem nondim_Tnd : d.nondim.Tnd = d.Ttot / d.L0 := by rfl
/-- `etaPlus` of `nondim`. -/
@[simp] theorem nondim_etaPlus : d.nondim.etaPlus = d.γ * d.L0 / d.lamGsPlus := by rfl
/-- `etaMinus` of `nondim`. -/
@[simp] theorem nondim_etaMinus : d.nondim.etaMinus = d.γ * d.L0 / d.lamGsMinus := by rfl
/-- `alpha` of `nondim`. -/
@[simp] theorem nondim_alpha : d.nondim.alpha = 1 + d.γ * d.L0 / d.lamGsPlus := by rfl
/-- `deltaGPlus` of `nondim`. -/
@[simp] theorem nondim_deltaGPlus : d.nondim.deltaGPlus = (d.vgPlus / d.lamGsPlus) / d.L0 := by rfl
/-- `deltaGMinus` of `nondim`. -/
@[simp] theorem nondim_deltaGMinus : d.nondim.deltaGMinus = (d.vgMinus / d.lamGsMinus) / d.L0 := by
  rfl
/-- `deltaSPlus` of `nondim`. -/
@[simp] theorem nondim_deltaSPlus : d.nondim.deltaSPlus = (d.vsPlus / d.lamSgPlus) / d.L0 := by rfl
/-- `deltaSMinus` of `nondim`. -/
@[simp] theorem nondim_deltaSMinus : d.nondim.deltaSMinus = (d.vsMinus / d.lamSgMinus) / d.L0 := by
  rfl
/-- `fHalf` of `nondim`. -/ @[simp] theorem nondim_fHalf : d.nondim.fHalf = d.Fhalf / d.L0 := by rfl
/-- `ellCrit` of `nondim`. -/
@[simp] theorem nondim_ellCrit : d.nondim.ellCrit = d.Lcrit / d.L0 := by rfl
/-- `ell0` of `nondim`. -/ @[simp] theorem nondim_ell0 : d.nondim.ell0 = 1 := by rfl
/-- `N` of `nondim`. -/ @[simp] theorem nondim_N : d.nondim.N = d.N := by rfl
end NondimSimp

/-- Valid dimensional parameters induce valid nondimensional parameters. -/
theorem nondim_isValid {d : DimParams} (hd : d.IsValid) : d.nondim.IsValid := by
  rcases hd with ⟨hvgP, hvgM, hvsP, hvsM, hgsP, hgsM, hsgP, hsgM, hmin, hL0, hLc, _, hF,
    _, _, hγ, _, hN, hNL⟩
  simp only [NondimParams.isValid_iff, nondim_etaPlus, nondim_etaMinus, nondim_N, nondim_ell0,
    nondim_Tnd, nondim_vPlus, nondim_vMinus, nondim_vg, nondim_vs, nondim_lamPlus,
    nondim_lamMinus, nondim_lamGs, nondim_lamSg, nondim_ndLamMin, nondim_alpha,
    nondim_deltaGPlus, nondim_deltaGMinus, nondim_deltaSPlus, nondim_deltaSMinus,
    nondim_fHalf, nondim_ellCrit]
  refine ⟨by positivity, by positivity, ?_, by positivity, by positivity, by positivity,
    by positivity, by positivity, by positivity, by positivity, by positivity, by positivity,
    by positivity, by positivity, by positivity, by positivity, by positivity, by positivity,
    by positivity, one_pos, hN⟩
  rw [mul_one]; exact (lt_div_iff₀ hL0).mpr hNL

/-- The induced nondimensional shape parameter `d.nondim.alpha` satisfies `1 ≤ d.nondim.alpha`. -/
theorem one_le_nondim_alpha {d : DimParams} (hd : d.IsValid) : 1 ≤ d.nondim.alpha := by
  have hL0 := hd.L0_pos; have hgsP := hd.lamGsPlus_pos; have hγ := hd.gamma_nonneg
  rw [nondim_alpha]; linarith [show 0 ≤ d.γ * d.L0 / d.lamGsPlus by positivity]

end DimParams

/-! ### Dimensional and nondimensional ODE vector fields and invariant domain -/

/-- Dimensional mean-field ODE vector field for `(M, G^+, G^-) = (x 0, x 1, x 2)` with mean
microtubule length `L = M / N`. -/
def dimVectorFieldM (d : DimParams) (φ ψ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  let L := x 0 / (d.N : ℝ)
  stateVec ((d.vgPlus * x 1 + d.vgMinus * x 2) *
      ((d.Ttot - (d.N : ℝ) * L) / (d.Fhalf + d.Ttot - (d.N : ℝ) * L)) -
      (d.vsPlus * ((d.N : ℝ) - x 1) + d.vsMinus * ((d.N : ℝ) - x 2)) * ψ (L / d.Lcrit))
    (((d.N : ℝ) - x 1) * d.lamSgPlus - x 1 * catastropheRate d.lamMin d.lamGsPlus d.γ d.L0 φ L)
    (((d.N : ℝ) - x 2) * d.lamSgMinus - x 2 * catastropheRate d.lamMin d.lamGsMinus d.γ d.L0 φ L)

/-- Definitional unfolding of `dimVectorFieldM`. -/
theorem dimVectorFieldM_def (d : DimParams) (φ ψ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    dimVectorFieldM d φ ψ x = let L := x 0 / (d.N : ℝ)
      stateVec ((d.vgPlus * x 1 + d.vgMinus * x 2) *
          ((d.Ttot - (d.N : ℝ) * L) / (d.Fhalf + d.Ttot - (d.N : ℝ) * L)) -
          (d.vsPlus * ((d.N : ℝ) - x 1) + d.vsMinus * ((d.N : ℝ) - x 2)) * ψ (L / d.Lcrit))
        (((d.N : ℝ) - x 1) * d.lamSgPlus - x 1 * catastropheRate d.lamMin d.lamGsPlus d.γ d.L0 φ L)
        (((d.N : ℝ) - x 2) * d.lamSgMinus -
          x 2 * catastropheRate d.lamMin d.lamGsMinus d.γ d.L0 φ L) := by rfl

/-- Zeroth coordinate (`M'`) of `dimVectorFieldM`. -/
@[simp, grind =] theorem dimVectorFieldM_apply_zero (d : DimParams) (φ ψ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : dimVectorFieldM d φ ψ x 0 =
    (d.vgPlus * x 1 + d.vgMinus * x 2) *
        ((d.Ttot - (d.N : ℝ) * (x 0 / d.N)) / (d.Fhalf + d.Ttot - (d.N : ℝ) * (x 0 / d.N))) -
      (d.vsPlus * ((d.N : ℝ) - x 1) + d.vsMinus * ((d.N : ℝ) - x 2)) *
        ψ ((x 0 / d.N) / d.Lcrit) := by rfl

/-- First coordinate (`(G^+)'`) of `dimVectorFieldM`. -/
@[simp, grind =] theorem dimVectorFieldM_apply_one (d : DimParams) (φ ψ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : dimVectorFieldM d φ ψ x 1 =
    ((d.N : ℝ) - x 1) * d.lamSgPlus -
      x 1 * catastropheRate d.lamMin d.lamGsPlus d.γ d.L0 φ (x 0 / d.N) := by rfl

/-- Second coordinate (`(G^-)'`) of `dimVectorFieldM`. -/
@[simp, grind =] theorem dimVectorFieldM_apply_two (d : DimParams) (φ ψ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : dimVectorFieldM d φ ψ x 2 =
    ((d.N : ℝ) - x 2) * d.lamSgMinus -
      x 2 * catastropheRate d.lamMin d.lamGsMinus d.γ d.L0 φ (x 0 / d.N) := by rfl

/-- Dimensional per-microtubule ODE vector field for `(L, g^+, g^-) = (x 0, x 1, x 2)`. -/
def dimVectorField (d : DimParams) (φ ψ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  stateVec ((d.vgPlus * x 1 + d.vgMinus * x 2) *
      ((d.Ttot - (d.N : ℝ) * x 0) / (d.Fhalf + d.Ttot - (d.N : ℝ) * x 0)) -
      (d.vsPlus * (1 - x 1) + d.vsMinus * (1 - x 2)) * ψ (x 0 / d.Lcrit))
    ((1 - x 1) * d.lamSgPlus - x 1 * catastropheRate d.lamMin d.lamGsPlus d.γ d.L0 φ (x 0))
    ((1 - x 2) * d.lamSgMinus - x 2 * catastropheRate d.lamMin d.lamGsMinus d.γ d.L0 φ (x 0))

/-- Definitional unfolding of `dimVectorField`. -/
theorem dimVectorField_def (d : DimParams) (φ ψ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    dimVectorField d φ ψ x = stateVec ((d.vgPlus * x 1 + d.vgMinus * x 2) *
        ((d.Ttot - (d.N : ℝ) * x 0) / (d.Fhalf + d.Ttot - (d.N : ℝ) * x 0)) -
        (d.vsPlus * (1 - x 1) + d.vsMinus * (1 - x 2)) * ψ (x 0 / d.Lcrit))
      ((1 - x 1) * d.lamSgPlus - x 1 * catastropheRate d.lamMin d.lamGsPlus d.γ d.L0 φ (x 0))
      ((1 - x 2) * d.lamSgMinus -
        x 2 * catastropheRate d.lamMin d.lamGsMinus d.γ d.L0 φ (x 0)) := by rfl

/-- Zeroth coordinate (`L'`) of `dimVectorField`. -/
@[simp, grind =] theorem dimVectorField_apply_zero (d : DimParams) (φ ψ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : dimVectorField d φ ψ x 0 =
    (d.vgPlus * x 1 + d.vgMinus * x 2) *
        ((d.Ttot - (d.N : ℝ) * x 0) / (d.Fhalf + d.Ttot - (d.N : ℝ) * x 0)) -
      (d.vsPlus * (1 - x 1) + d.vsMinus * (1 - x 2)) * ψ (x 0 / d.Lcrit) := by rfl

/-- First coordinate (`(g^+)'`) of `dimVectorField`. -/
@[simp, grind =] theorem dimVectorField_apply_one (d : DimParams) (φ ψ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : dimVectorField d φ ψ x 1 =
    (1 - x 1) * d.lamSgPlus - x 1 * catastropheRate d.lamMin d.lamGsPlus d.γ d.L0 φ (x 0) := by rfl

/-- Second coordinate (`(g^-)'`) of `dimVectorField`. -/
@[simp, grind =] theorem dimVectorField_apply_two (d : DimParams) (φ ψ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : dimVectorField d φ ψ x 2 =
    (1 - x 2) * d.lamSgMinus -
      x 2 * catastropheRate d.lamMin d.lamGsMinus d.γ d.L0 φ (x 0) := by rfl

/-- Scaling relation between `dimVectorFieldM` and `dimVectorField`. -/
theorem dimVectorFieldM_eq_smul_dimVectorField {d : DimParams} (hN : d.N ≠ 0)
    (φ ψ : ℝ → ℝ) (L gP gM : ℝ) :
    dimVectorFieldM d φ ψ (stateVec ((d.N : ℝ) * L) ((d.N : ℝ) * gP) ((d.N : ℝ) * gM)) =
      (d.N : ℝ) • dimVectorField d φ ψ (stateVec L gP gM) := by
  have hNr : (d.N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  ext i; fin_cases i <;> simp [PiLp.smul_apply, mul_div_cancel_left₀ _ hNr] <;> ring

/-- Equivalence of ODE solutions between `(M, G^+, G^-) = (N * L, N * g^+, N * g^-)` under
`dimVectorFieldM` and `(L, g^+, g^-)` under `dimVectorField`. -/
theorem dimVectorFieldM_sol_equiv {d : DimParams} (hN : d.N ≠ 0) {φ ψ : ℝ → ℝ}
    {L gP gM : ℝ → ℝ} {s : Set ℝ} {t : ℝ} :
    HasDerivWithinAt (fun τ ↦ stateVec ((d.N : ℝ) * L τ) ((d.N : ℝ) * gP τ) ((d.N : ℝ) * gM τ))
        (dimVectorFieldM d φ ψ (stateVec ((d.N : ℝ) * L t) ((d.N : ℝ) * gP t) ((d.N : ℝ) * gM t)))
        s t ↔
      HasDerivWithinAt (fun τ ↦ stateVec (L τ) (gP τ) (gM τ))
        (dimVectorField d φ ψ (stateVec (L t) (gP t) (gM t))) s t := by
  have hNr : (d.N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [dimVectorFieldM_eq_smul_dimVectorField hN,
    show (fun τ ↦ stateVec ((d.N : ℝ) * L τ) ((d.N : ℝ) * gP τ) ((d.N : ℝ) * gM τ)) =
      fun τ ↦ (d.N : ℝ) • stateVec (L τ) (gP τ) (gM τ) from
      funext fun τ ↦ (stateVec_smul (d.N : ℝ) (L τ) (gP τ) (gM τ)).symm]
  refine ⟨fun h ↦ ?_, fun h ↦ h.const_smul (d.N : ℝ)⟩
  convert h.const_smul (d.N : ℝ)⁻¹ using 1
  · ext τ i; simp [Pi.smul_apply, inv_mul_cancel_left₀ hNr]
  · ext i; simp [PiLp.smul_apply, inv_mul_cancel_left₀ hNr]

/-- Nondimensional mean-field ODE vector field in `EuclideanSpace ℝ (Fin 3)` for
`(ℓ, g^+, g^-) = (x 0, x 1, x 2)`. -/
def nondimVectorField (p : NondimParams) (φ ψ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  stateVec (p.deltaSPlus *
      (p.vPlus * (x 1 + x 2 / p.vg) * ((p.Tnd - p.N * x 0) / (p.fHalf + p.Tnd - p.N * x 0)) -
        ((1 - x 1) + (1 / p.vs) * (1 - x 2)) * ψ (x 0 / p.ellCrit)))
    ((1 - x 1) - x 1 * max p.ndLamMin ((1 + p.etaPlus * φ (x 0 / p.ell0)) * p.lamPlus))
    ((1 / p.lamSg) * ((1 - x 2) -
      x 2 * max p.ndLamMin ((1 + p.etaMinus * φ (x 0 / p.ell0)) * p.lamMinus)))

/-- Definitional unfolding of `nondimVectorField`. -/
theorem nondimVectorField_def (p : NondimParams) (φ ψ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    nondimVectorField p φ ψ x = stateVec (p.deltaSPlus *
        (p.vPlus * (x 1 + x 2 / p.vg) * ((p.Tnd - p.N * x 0) / (p.fHalf + p.Tnd - p.N * x 0)) -
          ((1 - x 1) + (1 / p.vs) * (1 - x 2)) * ψ (x 0 / p.ellCrit)))
      ((1 - x 1) - x 1 * max p.ndLamMin ((1 + p.etaPlus * φ (x 0 / p.ell0)) * p.lamPlus))
      ((1 / p.lamSg) * ((1 - x 2) -
        x 2 * max p.ndLamMin ((1 + p.etaMinus * φ (x 0 / p.ell0)) * p.lamMinus))) := by rfl

/-- Zeroth coordinate (`ℓ'`) of `nondimVectorField`. -/
@[simp, grind =] theorem nondimVectorField_apply_zero (p : NondimParams) (φ ψ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : nondimVectorField p φ ψ x 0 = p.deltaSPlus *
      (p.vPlus * (x 1 + x 2 / p.vg) * ((p.Tnd - p.N * x 0) / (p.fHalf + p.Tnd - p.N * x 0)) -
        ((1 - x 1) + (1 / p.vs) * (1 - x 2)) * ψ (x 0 / p.ellCrit)) := by rfl

/-- First coordinate (`(g^+)'`) of `nondimVectorField`. -/
@[simp, grind =] theorem nondimVectorField_apply_one (p : NondimParams) (φ ψ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : nondimVectorField p φ ψ x 1 =
    (1 - x 1) - x 1 * max p.ndLamMin ((1 + p.etaPlus * φ (x 0 / p.ell0)) * p.lamPlus) := by rfl

/-- Second coordinate (`(g^-)'`) of `nondimVectorField`. -/
@[simp, grind =] theorem nondimVectorField_apply_two (p : NondimParams) (φ ψ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : nondimVectorField p φ ψ x 2 =
    (1 / p.lamSg) * ((1 - x 2) -
      x 2 * max p.ndLamMin ((1 + p.etaMinus * φ (x 0 / p.ell0)) * p.lamMinus)) := by rfl

/-- Open parallelepiped phase-space domain `(0, Tnd / N) × (0, 1) × (0, 1)`. -/
def odeDomain (p : NondimParams) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x 0 ∈ Ioo 0 (p.Tnd / p.N) ∧ x 1 ∈ Ioo 0 1 ∧ x 2 ∈ Ioo 0 1}

/-- Closed parallelepiped box `[0, Tnd / N] × [0, 1] × [0, 1]`. -/
def odeDomainClosure (p : NondimParams) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x 0 ∈ Icc 0 (p.Tnd / p.N) ∧ x 1 ∈ Icc 0 1 ∧ x 2 ∈ Icc 0 1}

/-- Definitional unfolding of `odeDomain`. -/
theorem odeDomain_def (p : NondimParams) :
    odeDomain p = {x | x 0 ∈ Ioo 0 (p.Tnd / p.N) ∧ x 1 ∈ Ioo 0 1 ∧ x 2 ∈ Ioo 0 1} := by rfl

/-- Definitional unfolding of `odeDomainClosure`. -/
theorem odeDomainClosure_def (p : NondimParams) :
    odeDomainClosure p = {x | x 0 ∈ Icc 0 (p.Tnd / p.N) ∧ x 1 ∈ Icc 0 1 ∧ x 2 ∈ Icc 0 1} := by rfl

/-- Membership characterization for `odeDomain`. -/
@[simp, grind =] theorem mem_odeDomain_iff {p : NondimParams} {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ odeDomain p ↔ x 0 ∈ Ioo 0 (p.Tnd / p.N) ∧ x 1 ∈ Ioo 0 1 ∧ x 2 ∈ Ioo 0 1 := by rfl

/-- Membership characterization for `odeDomainClosure`. -/
@[simp, grind =] theorem mem_odeDomainClosure_iff {p : NondimParams}
    {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ odeDomainClosure p ↔ x 0 ∈ Icc 0 (p.Tnd / p.N) ∧ x 1 ∈ Icc 0 1 ∧ x 2 ∈ Icc 0 1 := by rfl

private def domainOpenBox (p : NondimParams) : Fin 3 → Set ℝ
  | 0 => Ioo 0 (p.Tnd / p.N) | 1 => Ioo 0 1 | 2 => Ioo 0 1

private def domainClosedBox (p : NondimParams) : Fin 3 → Set ℝ
  | 0 => Icc 0 (p.Tnd / p.N) | 1 => Icc 0 1 | 2 => Icc 0 1

private lemma preimage_domainOpenBox (p : NondimParams) : odeDomain p =
    (PiLp.homeomorph 2 (fun _ : Fin 3 ↦ ℝ)) ⁻¹' (Set.univ.pi (domainOpenBox p)) := by
  ext x; simp [mem_odeDomain_iff, Fin.forall_fin_succ]; rfl

private lemma preimage_domainClosedBox (p : NondimParams) : odeDomainClosure p =
    (PiLp.homeomorph 2 (fun _ : Fin 3 ↦ ℝ)) ⁻¹' (Set.univ.pi (domainClosedBox p)) := by
  ext x; simp [mem_odeDomainClosure_iff, Fin.forall_fin_succ]; rfl

/-- The open phase-space domain `odeDomain p` is open in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isOpen_odeDomain (p : NondimParams) : IsOpen (odeDomain p) := by
  rw [preimage_domainOpenBox]
  exact (isOpen_set_pi finite_univ fun i _ ↦ by fin_cases i <;> exact isOpen_Ioo).preimage
    (PiLp.homeomorph 2 (fun _ : Fin 3 ↦ ℝ)).continuous

/-- The open phase-space domain `odeDomain p` is convex. -/
theorem convex_odeDomain (p : NondimParams) : Convex ℝ (odeDomain p) := by
  rw [show odeDomain p = ((EuclideanSpace.projₗ (𝕜 := ℝ) (0 : Fin 3)) ⁻¹' Ioo 0 (p.Tnd / p.N)) ∩
      (((EuclideanSpace.projₗ (𝕜 := ℝ) (1 : Fin 3)) ⁻¹' Ioo 0 1) ∩
      ((EuclideanSpace.projₗ (𝕜 := ℝ) (2 : Fin 3)) ⁻¹' Ioo 0 1)) by
    ext x; simp [mem_odeDomain_iff, and_assoc]]
  exact ((convex_Ioo 0 (p.Tnd / p.N)).linear_preimage _).inter
    (((convex_Ioo 0 1).linear_preimage _).inter ((convex_Ioo 0 1).linear_preimage _))

/-- The open domain `odeDomain p` is contained in `odeDomainClosure p`. -/
theorem odeDomain_subset_odeDomainClosure (p : NondimParams) :
    odeDomain p ⊆ odeDomainClosure p := fun _ hx ↦
  ⟨Ioo_subset_Icc_self hx.1, Ioo_subset_Icc_self hx.2.1, Ioo_subset_Icc_self hx.2.2⟩

/-- The closed box `odeDomainClosure p` is closed in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isClosed_odeDomainClosure (p : NondimParams) : IsClosed (odeDomainClosure p) := by
  rw [preimage_domainClosedBox]
  exact (isClosed_set_pi fun i _ ↦ by fin_cases i <;> exact isClosed_Icc).preimage
    (PiLp.homeomorph 2 (fun _ : Fin 3 ↦ ℝ)).continuous

/-- The closed box `odeDomainClosure p` is compact in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isCompact_odeDomainClosure (p : NondimParams) : IsCompact (odeDomainClosure p) := by
  rw [preimage_domainClosedBox, (PiLp.homeomorph 2 (fun _ : Fin 3 ↦ ℝ)).isCompact_preimage]
  exact isCompact_univ_pi fun i ↦ by fin_cases i <;> exact isCompact_Icc

/-- For valid nondimensional parameters `p`, `closure (odeDomain p) = odeDomainClosure p`. -/
theorem closure_odeDomain_eq {p : NondimParams} (hp : p.IsValid) :
    closure (odeDomain p) = odeDomainClosure p := by
  have hbox : (fun i ↦ closure (domainOpenBox p i)) = domainClosedBox p := by
    ext i x; fin_cases i <;> simp [domainOpenBox, domainClosedBox, closure_Ioo, hp.Tnd_div_N_pos.ne]
  rw [preimage_domainOpenBox, preimage_domainClosedBox, ← Homeomorph.preimage_closure,
    closure_pi_set, hbox]

/-- For valid `p`, `odeDomain p` is nonempty (witnessed by `stateVec p.ell0 (1 / 2) (1 / 2)`). -/
theorem nonempty_odeDomain {p : NondimParams} (hp : p.IsValid) : (odeDomain p).Nonempty :=
  ⟨stateVec p.ell0 (1 / 2) (1 / 2), ⟨⟨hp.ell0_pos, hp.ell0_lt_Tnd_div_N⟩, by norm_num, by norm_num⟩⟩

/-! ### Nondimensionalization bridge and floor-scaling discrepancy witness -/

/-- Exact rescaling identity for coordinate `0` (`ℓ'`) between `dimVectorField` and
`nondimVectorField`. -/
theorem dimVectorField_rescaled_apply_zero {d : DimParams} (hd : d.IsValid)
    (φ ψ : ℝ → ℝ) (ℓ gP gM : ℝ) :
    (1 / (d.L0 * d.lamSgPlus)) * dimVectorField d φ ψ (stateVec (d.L0 * ℓ) gP gM) 0 =
      nondimVectorField d.nondim φ ψ (stateVec ℓ gP gM) 0 := by
  have hvgP := hd.vgPlus_pos.ne'; have hvgM := hd.vgMinus_pos.ne'
  have hvsP := hd.vsPlus_pos.ne'; have hvsM := hd.vsMinus_pos.ne'
  have hsgP := hd.lamSgPlus_pos.ne'; have hL0 := hd.L0_pos.ne'; have hLc := hd.Lcrit_pos.ne'
  have hmm : (d.Ttot - (d.N : ℝ) * (d.L0 * ℓ)) / (d.Fhalf + d.Ttot - (d.N : ℝ) * (d.L0 * ℓ)) =
      (d.Ttot / d.L0 - (d.N : ℝ) * ℓ) / (d.Fhalf / d.L0 + d.Ttot / d.L0 - (d.N : ℝ) * ℓ) := by
    rw [show d.Ttot / d.L0 - (d.N : ℝ) * ℓ = (d.Ttot - (d.N : ℝ) * (d.L0 * ℓ)) / d.L0 by
        field_simp,
      show d.Fhalf / d.L0 + d.Ttot / d.L0 - (d.N : ℝ) * ℓ =
        (d.Fhalf + d.Ttot - (d.N : ℝ) * (d.L0 * ℓ)) / d.L0 by field_simp,
      div_div_eq_mul_div, div_mul_cancel₀ _ hL0]
  simp only [dimVectorField_apply_zero, nondimVectorField_apply_zero, stateVec_apply_zero,
    stateVec_apply_one, stateVec_apply_two, DimParams.nondim_deltaSPlus, DimParams.nondim_vPlus,
    DimParams.nondim_vg, DimParams.nondim_Tnd, DimParams.nondim_fHalf, DimParams.nondim_N,
    DimParams.nondim_vs, DimParams.nondim_ellCrit]
  rw [hmm, show (d.L0 * ℓ) / d.Lcrit = ℓ / (d.Lcrit / d.L0) by field_simp]; field_simp

/-- Exact rescaling identity for coordinate `1` (`(g^+)'`) between `dimVectorField` and
`nondimVectorField`. -/
theorem dimVectorField_rescaled_apply_one {d : DimParams} (hd : d.IsValid)
    (φ ψ : ℝ → ℝ) (ℓ gP gM : ℝ) :
    (1 / d.lamSgPlus) * dimVectorField d φ ψ (stateVec (d.L0 * ℓ) gP gM) 1 =
      nondimVectorField d.nondim φ ψ (stateVec ℓ gP gM) 1 := by
  have hsgP := hd.lamSgPlus_pos; have hgsP := hd.lamGsPlus_pos.ne'; have hL0 := hd.L0_pos.ne'
  simp only [dimVectorField_apply_one, nondimVectorField_apply_one, catastropheRate_def,
    stateVec_apply_zero, stateVec_apply_one, DimParams.nondim_ndLamMin, DimParams.nondim_etaPlus,
    DimParams.nondim_ell0, DimParams.nondim_lamPlus, div_one, mul_div_cancel_left₀ _ hL0]
  rw [mul_sub, mul_comm (1 / d.lamSgPlus) ((1 - gP) * d.lamSgPlus), mul_assoc,
    mul_div_cancel₀ _ hsgP.ne', mul_one, mul_left_comm (1 / d.lamSgPlus) gP,
    mul_max_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 1 / d.lamSgPlus)]
  congr 3 <;> [rw [one_div_mul_eq_div]; field_simp]

/-- Exact rescaling identity for coordinate `2` (`(g^-)'`), carrying `d.nondim.lamSg *
d.nondim.ndLamMin` inside `max`. -/
theorem dimVectorField_rescaled_apply_two {d : DimParams} (hd : d.IsValid)
    (φ ψ : ℝ → ℝ) (ℓ gP gM : ℝ) :
    (1 / d.lamSgPlus) * dimVectorField d φ ψ (stateVec (d.L0 * ℓ) gP gM) 2 =
      (1 / d.nondim.lamSg) * ((1 - gM) - gM * max (d.nondim.lamSg * d.nondim.ndLamMin)
        ((1 + d.nondim.etaMinus * φ (ℓ / d.nondim.ell0)) * d.nondim.lamMinus)) := by
  have hsgP := hd.lamSgPlus_pos; have hsgM := hd.lamSgMinus_pos
  have hgsM := hd.lamGsMinus_pos.ne'; have hL0 := hd.L0_pos.ne'
  simp only [dimVectorField_apply_two, catastropheRate_def, stateVec_apply_zero, stateVec_apply_two,
    DimParams.nondim_lamSg, DimParams.nondim_ndLamMin, DimParams.nondim_etaMinus,
    DimParams.nondim_ell0, DimParams.nondim_lamMinus, div_one, mul_div_cancel_left₀ _ hL0]
  rw [show (1 / d.lamSgPlus) = (1 / (d.lamSgPlus / d.lamSgMinus)) * (1 / d.lamSgMinus) by
      field_simp,
    mul_assoc, mul_sub, mul_comm (1 / d.lamSgMinus) ((1 - gM) * d.lamSgMinus),
    mul_assoc, mul_div_cancel₀ _ hsgM.ne', mul_one, mul_left_comm (1 / d.lamSgMinus) gM,
    mul_max_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 1 / d.lamSgMinus)]
  congr 4 <;> field_simp

/-- When `d.lamSgPlus = d.lamSgMinus` (so `d.nondim.lamSg = 1`), the rescaled dimensional vector
field agrees identically with `nondimVectorField d.nondim`. -/
theorem dim_nondim_vectorField_eq {d : DimParams} (hd : d.IsValid)
    (hsg : d.lamSgPlus = d.lamSgMinus) (φ ψ : ℝ → ℝ) (ℓ gP gM : ℝ) :
    stateVec ((1 / (d.L0 * d.lamSgPlus)) * dimVectorField d φ ψ (stateVec (d.L0 * ℓ) gP gM) 0)
        ((1 / d.lamSgPlus) * dimVectorField d φ ψ (stateVec (d.L0 * ℓ) gP gM) 1)
        ((1 / d.lamSgPlus) * dimVectorField d φ ψ (stateVec (d.L0 * ℓ) gP gM) 2) =
      nondimVectorField d.nondim φ ψ (stateVec ℓ gP gM) := by
  have hlam : d.nondim.lamSg = 1 := by
    rw [DimParams.nondim_lamSg, hsg, div_self hd.lamSgMinus_pos.ne']
  rw [nondimVectorField_def, hlam, stateVec_inj]
  simp only [stateVec_apply_zero, stateVec_apply_one, stateVec_apply_two]
  refine ⟨dimVectorField_rescaled_apply_zero hd φ ψ ℓ gP gM,
    dimVectorField_rescaled_apply_one hd φ ψ ℓ gP gM, ?_⟩
  simpa only [hlam, one_mul] using dimVectorField_rescaled_apply_two hd φ ψ ℓ gP gM

private lemma hasDerivWithinAt_rescaled_iff {c : ℝ} (hc : 0 < c) (F : ℝ → ℝ) (F' s : ℝ) :
    HasDerivWithinAt (fun σ ↦ F (σ / c)) ((1 / c) * F') (Ici 0) s ↔
      HasDerivWithinAt F F' (Ici 0) (s / c) := by
  have hdiv : HasDerivWithinAt (fun σ : ℝ ↦ σ / c) (1 / c) (Ici 0) s := by
    simpa [one_div] using (hasDerivWithinAt_id s (Ici 0)).div_const c
  have hmul : HasDerivWithinAt (fun τ : ℝ ↦ c * τ) c (Ici 0) (s / c) := by
    simpa using (hasDerivWithinAt_id (s / c) (Ici 0)).const_mul c
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' : HasDerivWithinAt (fun σ ↦ F (σ / c)) ((1 / c) * F') (Ici 0) (c * (s / c)) :=
      (mul_div_cancel₀ s hc.ne').symm ▸ h
    have hcomp := h'.comp (s / c) hmul fun τ (hτ : 0 ≤ τ) ↦ mem_Ici.mpr (mul_nonneg hc.le hτ)
    have hfn : (fun τ ↦ F ((c * τ) / c)) = F :=
      funext fun τ ↦ by rw [mul_div_cancel_left₀ _ hc.ne']
    have hder : (1 / c) * F' * c = F' := by field_simp [hc.ne']
    simpa only [Function.comp_def, hfn, hder] using hcomp
  · simpa [Function.comp_def, one_div, mul_comm F' c⁻¹] using
      h.comp s hdiv fun σ (hσ : 0 ≤ σ) ↦ mem_Ici.mpr (div_nonneg hσ hc.le)

/-- General time- and length-rescaled ODE bridge valid for all `d.IsValid`: `σ ↦ stateVec
(L (σ / d.lamSgPlus) / d.L0) (gP (σ / d.lamSgPlus)) (gM (σ / d.lamSgPlus))` solves the
rescaled system (with floor `d.nondim.lamSg * d.nondim.ndLamMin` in `(g^-)'`) iff
`τ ↦ stateVec (L τ) (gP τ) (gM τ)` solves `dimVectorField d φ ψ`. -/
theorem dim_nondim_ode_bridge {d : DimParams} (hd : d.IsValid) {φ ψ : ℝ → ℝ}
    {L gP gM : ℝ → ℝ} {s : ℝ} :
    HasDerivWithinAt
        (fun σ ↦ stateVec (L (σ / d.lamSgPlus) / d.L0) (gP (σ / d.lamSgPlus))
          (gM (σ / d.lamSgPlus)))
        (stateVec
          (nondimVectorField d.nondim φ ψ
            (stateVec (L (s / d.lamSgPlus) / d.L0) (gP (s / d.lamSgPlus)) (gM (s / d.lamSgPlus))) 0)
          (nondimVectorField d.nondim φ ψ
            (stateVec (L (s / d.lamSgPlus) / d.L0) (gP (s / d.lamSgPlus)) (gM (s / d.lamSgPlus))) 1)
          ((1 / d.nondim.lamSg) * ((1 - gM (s / d.lamSgPlus)) - gM (s / d.lamSgPlus) *
            max (d.nondim.lamSg * d.nondim.ndLamMin)
              ((1 + d.nondim.etaMinus * φ ((L (s / d.lamSgPlus) / d.L0) / d.nondim.ell0)) *
                d.nondim.lamMinus)))) (Ici 0) s ↔
      HasDerivWithinAt (fun τ ↦ stateVec (L τ) (gP τ) (gM τ))
        (dimVectorField d φ ψ
          (stateVec (L (s / d.lamSgPlus)) (gP (s / d.lamSgPlus)) (gM (s / d.lamSgPlus))))
        (Ici 0) (s / d.lamSgPlus) := by
  have hL0 := hd.L0_pos; have hsgP := hd.lamSgPlus_pos
  set τ := s / d.lamSgPlus; set v := dimVectorField d φ ψ (stateVec (L τ) (gP τ) (gM τ))
  have h0 := dimVectorField_rescaled_apply_zero hd φ ψ (L τ / d.L0) (gP τ) (gM τ)
  have h1 := dimVectorField_rescaled_apply_one hd φ ψ (L τ / d.L0) (gP τ) (gM τ)
  have h2 := dimVectorField_rescaled_apply_two hd φ ψ (L τ / d.L0) (gP τ) (gM τ)
  rw [mul_div_cancel₀ _ hL0.ne'] at h0 h1 h2
  rw [← h0, ← h1, ← h2, hasDerivWithinAt_stateVec_iff, hasDerivWithinAt_stateVec_vec_iff]
  have hres0 : HasDerivWithinAt (fun σ ↦ L (σ / d.lamSgPlus) / d.L0)
      ((1 / (d.L0 * d.lamSgPlus)) * v 0) (Ici 0) s ↔ HasDerivWithinAt L (v 0) (Ici 0) τ := by
    have heq := hasDerivWithinAt_rescaled_iff hsgP (fun r ↦ L r / d.L0) (v 0 / d.L0) s
    rw [show (1 / d.lamSgPlus) * (v 0 / d.L0) = (1 / (d.L0 * d.lamSgPlus)) * v 0 by
      field_simp [hL0.ne', hsgP.ne']] at heq
    exact heq.trans ⟨fun h ↦ by simpa [mul_div_cancel₀ _ hL0.ne'] using h.const_mul d.L0,
      fun h ↦ h.div_const d.L0⟩
  rw [hres0, hasDerivWithinAt_rescaled_iff hsgP gP (v 1) s,
    hasDerivWithinAt_rescaled_iff hsgP gM (v 2) s]

/-- When `d.lamSgPlus = d.lamSgMinus`, forward ODE solutions of `dimVectorField d φ ψ` correspond
equivalently under rescaling to forward ODE solutions of `nondimVectorField d.nondim φ ψ`. -/
theorem dim_nondim_sol_equiv {d : DimParams} (hd : d.IsValid)
    (hsg : d.lamSgPlus = d.lamSgMinus) {φ ψ : ℝ → ℝ} {L gP gM : ℝ → ℝ} {s : ℝ} :
    HasDerivWithinAt
        (fun σ ↦ stateVec (L (σ / d.lamSgPlus) / d.L0) (gP (σ / d.lamSgPlus))
          (gM (σ / d.lamSgPlus)))
        (nondimVectorField d.nondim φ ψ
          (stateVec (L (s / d.lamSgPlus) / d.L0) (gP (s / d.lamSgPlus)) (gM (s / d.lamSgPlus))))
        (Ici 0) s ↔
      HasDerivWithinAt (fun τ ↦ stateVec (L τ) (gP τ) (gM τ))
        (dimVectorField d φ ψ
          (stateVec (L (s / d.lamSgPlus)) (gP (s / d.lamSgPlus)) (gM (s / d.lamSgPlus))))
        (Ici 0) (s / d.lamSgPlus) := by
  have hlam : d.nondim.lamSg = 1 := by
    rw [DimParams.nondim_lamSg, hsg, div_self hd.lamSgMinus_pos.ne']
  set u := stateVec (L (s / d.lamSgPlus) / d.L0) (gP (s / d.lamSgPlus)) (gM (s / d.lamSgPlus))
  have hvec : stateVec (nondimVectorField d.nondim φ ψ u 0) (nondimVectorField d.nondim φ ψ u 1)
      ((1 / d.nondim.lamSg) * ((1 - gM (s / d.lamSgPlus)) - gM (s / d.lamSgPlus) *
        max (d.nondim.lamSg * d.nondim.ndLamMin)
          ((1 + d.nondim.etaMinus * φ ((L (s / d.lamSgPlus) / d.L0) / d.nondim.ell0)) *
            d.nondim.lamMinus))) = nondimVectorField d.nondim φ ψ u := by
    rw [nondimVectorField_def, hlam, stateVec_inj]
    simp only [u, stateVec_apply_zero, stateVec_apply_one, stateVec_apply_two, one_mul, and_self]
  rw [← hvec]; exact dim_nondim_ode_bridge hd

/-- Explicit valid `DimParams` witness demonstrating that the `(g^-)'` floor in
`nondimVectorField` (`ndLamMin` instead of `lamSg * ndLamMin`) disagrees with the rescaled
dimensional `(g^-)'` derivative (`-2 ≠ -6`) inside `odeDomain d.nondim`. -/
theorem exists_dimParams_nondim_minus_mismatch :
    ∃ d : DimParams, d.IsValid ∧ stateVec (1 : ℝ) (1 / 2) (1 / 2) ∈ odeDomain d.nondim ∧
      ∀ φ ψ : ℝ → ℝ, (1 / d.lamSgPlus) * dimVectorField d φ ψ (stateVec d.L0 (1 / 2) (1 / 2)) 2 ≠
        nondimVectorField d.nondim φ ψ (stateVec 1 (1 / 2) (1 / 2)) 2 := by
  let d : DimParams :=
    { vgPlus := 1, vgMinus := 1, vsPlus := 1, vsMinus := 1, lamGsPlus := 2, lamGsMinus := 2,
      lamSgPlus := 1 / 4, lamSgMinus := 1, lamMin := 1, L0 := 1, Lcrit := 1, Ttot := 2,
      Fhalf := 1, γ := 0, α := 1, N := 1 }
  refine ⟨d, by rw [DimParams.isValid_iff]; norm_num [d], ?_, fun φ ψ ↦ ?_⟩
  · simp only [mem_odeDomain_iff, stateVec_apply_zero, stateVec_apply_one, stateVec_apply_two,
      DimParams.nondim_Tnd, DimParams.nondim_N, mem_Ioo]; norm_num [d]
  · simp only [dimVectorField_apply_two, nondimVectorField_apply_two, catastropheRate_def,
      stateVec_apply_zero, stateVec_apply_two, DimParams.nondim_lamSg, DimParams.nondim_ndLamMin,
      DimParams.nondim_etaMinus, DimParams.nondim_lamMinus, DimParams.nondim_ell0]; norm_num [d]

/-! ### Continuity, local Lipschitz regularity, and cusp counterexample -/

/-- Continuity of `nondimVectorField p φ ψ` on `odeDomainClosure p` whenever `p` is valid and
`φ, ψ` are continuous on `[0, ∞)`. -/
theorem continuousOn_nondimVectorField {p : NondimParams} (hp : p.IsValid)
    {φ ψ : ℝ → ℝ} (hφ : ContinuousOn φ (Ici 0)) (hψ : ContinuousOn ψ (Ici 0)) :
    ContinuousOn (nondimVectorField p φ ψ) (odeDomainClosure p) := by
  have hcoord : ∀ i : Fin 3, ContinuousOn (fun x : EuclideanSpace ℝ (Fin 3) ↦ x i)
      (odeDomainClosure p) := fun i ↦ (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i).continuousOn
  have hφ_comp : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 3) ↦ φ (x 0 / p.ell0))
      (odeDomainClosure p) :=
    hφ.comp ((hcoord 0).div_const p.ell0) fun x hx ↦ div_nonneg hx.1.1 hp.ell0_pos.le
  have hψ_comp : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 3) ↦ ψ (x 0 / p.ellCrit))
      (odeDomainClosure p) :=
    hψ.comp ((hcoord 0).div_const p.ellCrit) fun x hx ↦ div_nonneg hx.1.1 hp.ellCrit_pos.le
  have hmm : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 3) ↦
      (p.Tnd - p.N * x 0) / (p.fHalf + p.Tnd - p.N * x 0)) (odeDomainClosure p) :=
    (continuousOn_const.sub (continuousOn_const.mul (hcoord 0))).div
      ((continuousOn_const.add continuousOn_const).sub (continuousOn_const.mul (hcoord 0)))
      fun x hx ↦ by linarith [hp.fHalf_pos, (le_div_iff₀' hp.N_cast_pos).mp hx.1.2]
  have hc0 : ContinuousOn (fun x ↦ nondimVectorField p φ ψ x 0) (odeDomainClosure p) :=
    continuousOn_const.mul
      (((continuousOn_const.mul ((hcoord 1).add ((hcoord 2).div_const p.vg))).mul hmm).sub
        (((continuousOn_const.sub (hcoord 1)).add
          (continuousOn_const.mul (continuousOn_const.sub (hcoord 2)))).mul hψ_comp))
  have hrate : ∀ (i : Fin 3) (η lam : ℝ), ContinuousOn
      (fun x ↦ (1 - x i) - x i * max p.ndLamMin ((1 + η * φ (x 0 / p.ell0)) * lam))
      (odeDomainClosure p) := fun i _ _ ↦
    (continuousOn_const.sub (hcoord i)).sub ((hcoord i).mul (continuousOn_const.sup
      ((continuousOn_const.add (continuousOn_const.mul hφ_comp)).mul continuousOn_const)))
  rw [show nondimVectorField p φ ψ = fun x ↦ stateVec (nondimVectorField p φ ψ x 0)
      (nondimVectorField p φ ψ x 1) (nondimVectorField p φ ψ x 2) from
      funext fun _ ↦ (stateVec_eta _).symm]
  exact ContinuousOn.stateVec hc0 (hrate 1 p.etaPlus p.lamPlus)
    (continuousOn_const.mul (hrate 2 p.etaMinus p.lamMinus))

private lemma locallyLipschitzOn_prodMk {α β γ : Type*} [PseudoEMetricSpace α]
    [PseudoEMetricSpace β] [PseudoEMetricSpace γ] {s : Set α} {f : α → β} {g : α → γ}
    (hf : LocallyLipschitzOn s f) (hg : LocallyLipschitzOn s g) :
    LocallyLipschitzOn s (fun x ↦ (f x, g x)) := fun x hx ↦ by
  obtain ⟨Kf, tf, htf, hLf⟩ := hf hx; obtain ⟨Kg, tg, htg, hLg⟩ := hg hx
  exact ⟨max Kf Kg, tf ∩ tg, Filter.inter_mem htf htg,
    (hLf.mono inter_subset_left).prodMk (hLg.mono inter_subset_right)⟩

private lemma locallyLipschitz_stateVec :
    LocallyLipschitz (fun q : ℝ × ℝ × ℝ ↦ stateVec q.1 q.2.1 q.2.2) := by
  refine (LipschitzWith.of_dist_le_mul (K := 3) fun p q ↦ ?_).locallyLipschitz
  have hd1 : |p.1 - q.1| ≤ dist p q := le_max_left _ _
  have hd2 : |p.2.1 - q.2.1| ≤ dist p q := (le_max_left _ _).trans (le_max_right _ _)
  have hd3 : |p.2.2 - q.2.2| ≤ dist p q := (le_max_right _ _).trans (le_max_right _ _)
  have hsq : dist (stateVec p.1 p.2.1 p.2.2) (stateVec q.1 q.2.1 q.2.2) ^ 2 ≤
      (|p.1 - q.1| + |p.2.1 - q.2.1| + |p.2.2 - q.2.2|) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
    simp only [stateVec_apply_zero, stateVec_apply_one, stateVec_apply_two, Real.dist_eq]
    nlinarith [abs_nonneg (p.1 - q.1), abs_nonneg (p.2.1 - q.2.1), abs_nonneg (p.2.2 - q.2.2)]
  have hle := le_of_sq_le_sq hsq (by positivity); push_cast; linarith

private lemma locallyLipschitz_rateExpr (a c η lam : ℝ) :
    LocallyLipschitz (fun q : ℝ × ℝ ↦ a * ((1 - q.1) - q.1 * max c ((1 + η * q.2) * lam))) := by
  have hcd1 : ContDiff ℝ 1 (fun y : ℝ ↦ (1 + η * y) * lam) :=
    (contDiff_const.add (contDiff_const.mul contDiff_id)).mul contDiff_const
  have hlin : LocallyLipschitz (fun q : ℝ × ℝ ↦ max c ((1 + η * q.2) * lam)) :=
    ((LipschitzWith.id.const_max c).locallyLipschitz.comp hcd1.locallyLipschitz).comp
      LipschitzWith.prod_snd.locallyLipschitz
  have hcd2 : ContDiff ℝ 1 (fun r : ℝ × ℝ ↦ a * ((1 - r.1) - r.1 * r.2)) :=
    contDiff_const.mul ((contDiff_const.sub contDiff_fst).sub (contDiff_fst.mul contDiff_snd))
  exact hcd2.locallyLipschitz.comp (LipschitzWith.prod_fst.locallyLipschitz.prodMk hlin)

/-- When `p` is valid, `ψ` satisfies `IsActiveMTProp`, and `φ` is locally Lipschitz on `(0, ∞)`,
`nondimVectorField p φ ψ` is locally Lipschitz continuous on `odeDomain p`. -/
theorem locallyLipschitzOn_nondimVectorField {p : NondimParams} (hp : p.IsValid)
    {φ ψ : ℝ → ℝ} (hφ : LocallyLipschitzOn (Ioi 0) φ) (hψ : IsActiveMTProp ψ) :
    LocallyLipschitzOn (odeDomain p) (nondimVectorField p φ ψ) := by
  have hproj : ∀ i : Fin 3, ContDiffOn ℝ 1 (fun x : EuclideanSpace ℝ (Fin 3) ↦ x i)
      (odeDomain p) := fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffOn
  have hmm_cd : ContDiffOn ℝ 1 (fun x : EuclideanSpace ℝ (Fin 3) ↦
      (p.Tnd - p.N * x 0) / (p.fHalf + p.Tnd - p.N * x 0)) (odeDomain p) :=
    (contDiffOn_const.sub (contDiffOn_const.mul (hproj 0))).div
      ((contDiffOn_const.add contDiffOn_const).sub (contDiffOn_const.mul (hproj 0)))
      fun x hx ↦ by linarith [hp.fHalf_pos, (lt_div_iff₀' hp.N_cast_pos).mp hx.1.2]
  have hψ_cd : ContDiffOn ℝ 1 (fun x : EuclideanSpace ℝ (Fin 3) ↦ ψ (x 0 / p.ellCrit))
      (odeDomain p) :=
    hψ.contDiffOn.comp ((hproj 0).div_const p.ellCrit) fun x hx ↦
      div_nonneg hx.1.1.le hp.ellCrit_pos.le
  have hc0 : LocallyLipschitzOn (odeDomain p) (fun x ↦ nondimVectorField p φ ψ x 0) :=
    (contDiffOn_const.mul
      (((contDiffOn_const.mul ((hproj 1).add ((hproj 2).div_const p.vg))).mul hmm_cd).sub
        (((contDiffOn_const.sub (hproj 1)).add
          (contDiffOn_const.mul (contDiffOn_const.sub (hproj 2)))).mul hψ_cd))).locallyLipschitzOn
      (convex_odeDomain p)
  have hφ_comp : LocallyLipschitzOn (odeDomain p) (fun x ↦ φ (x 0 / p.ell0)) := fun x₀ hx₀ ↦ by
    have hx₀_pos : x₀ 0 / p.ell0 ∈ Ioi 0 := div_pos hx₀.1.1 hp.ell0_pos
    obtain ⟨K, u, hu, hLu⟩ := hφ hx₀_pos
    have hu_nhds : u ∈ 𝓝 (x₀ 0 / p.ell0) := (nhdsWithin_eq_nhds.mpr (Ioi_mem_nhds hx₀_pos)) ▸ hu
    have hpre : (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0 / p.ell0) ⁻¹' u ∈ 𝓝[odeDomain p] x₀ :=
      nhdsWithin_le_nhds (((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).div_const
        p.ell0).continuousAt.preimage_mem_nhds hu_nhds)
    refine ⟨K * Real.toNNReal (1 / p.ell0), _, hpre,
      LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
    have hcoord_d : dist (x 0 / p.ell0) (y 0 / p.ell0) ≤ (1 / p.ell0) * dist x y := by
      have h0 := PiLp.dist_apply_le x y 0; rw [Real.dist_eq] at h0
      rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hp.ell0_pos, one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right h0 hp.ell0_pos.le
    have hell0 := hp.ell0_pos
    calc dist (φ (x 0 / p.ell0)) (φ (y 0 / p.ell0))
        ≤ (K : ℝ) * dist (x 0 / p.ell0) (y 0 / p.ell0) := hLu.dist_le_mul _ hx _ hy
      _ ≤ (K : ℝ) * ((1 / p.ell0) * dist x y) := by gcongr
      _ = ↑(K * Real.toNNReal (1 / p.ell0)) * dist x y := by
          rw [NNReal.coe_mul, Real.coe_toNNReal _ (by positivity), mul_assoc]
  have hll_coord : ∀ i : Fin 3, LocallyLipschitzOn (odeDomain p)
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ x i) :=
    fun i ↦ (hproj i).locallyLipschitzOn (convex_odeDomain p)
  have hc1 : LocallyLipschitzOn (odeDomain p) (fun x ↦ nondimVectorField p φ ψ x 1) := by
    simpa only [Function.comp_def, one_mul, nondimVectorField_apply_one] using
      (locallyLipschitz_rateExpr 1 p.ndLamMin p.etaPlus p.lamPlus).comp_locallyLipschitzOn
        (locallyLipschitzOn_prodMk (hll_coord 1) hφ_comp)
  have hc2 : LocallyLipschitzOn (odeDomain p) (fun x ↦ nondimVectorField p φ ψ x 2) := by
    simpa only [Function.comp_def, nondimVectorField_apply_two] using
      (locallyLipschitz_rateExpr (1 / p.lamSg) p.ndLamMin p.etaMinus
        p.lamMinus).comp_locallyLipschitzOn (locallyLipschitzOn_prodMk (hll_coord 2) hφ_comp)
  simpa only [Function.comp_def, stateVec_eta] using
    locallyLipschitz_stateVec.comp_locallyLipschitzOn
      (locallyLipschitzOn_prodMk hc0 (locallyLipschitzOn_prodMk hc1 hc2))

/-- Specialization of `locallyLipschitzOn_nondimVectorField` to `linearCatastropheShape`. -/
theorem locallyLipschitzOn_nondimVectorField_linear {p : NondimParams} (hp : p.IsValid)
    {ψ : ℝ → ℝ} (hψ : IsActiveMTProp ψ) :
    LocallyLipschitzOn (odeDomain p) (nondimVectorField p linearCatastropheShape ψ) :=
  locallyLipschitzOn_nondimVectorField hp
    lipschitzWith_one_linearCatastropheShape.locallyLipschitz.locallyLipschitzOn hψ

private def cuspCatastropheShape (x : ℝ) : ℝ :=
  if x ≤ 1 / 2 then -1 + (1 - Real.sqrt (1 - 2 * max x 0)) / 2 else x - 1

private lemma cusp_of_le {x : ℝ} (hx : x ≤ 1 / 2) :
    cuspCatastropheShape x = -1 + (1 - Real.sqrt (1 - 2 * max x 0)) / 2 := by
  rw [cuspCatastropheShape, ite_eq_left_iff.mpr fun h ↦ absurd hx h]

private lemma cusp_of_gt {x : ℝ} (hx : 1 / 2 < x) : cuspCatastropheShape x = x - 1 := by
  rw [cuspCatastropheShape, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx)]

private lemma cuspCatastropheShape_isCatastropheShape :
    IsCatastropheShape cuspCatastropheShape := by
  have hcont_Iic : ContinuousOn cuspCatastropheShape (Iic (1 / 2)) :=
    ((continuous_const.add ((continuous_const.sub (Real.continuous_sqrt.comp (continuous_const.sub
      (continuous_const.mul (continuous_id.max continuous_const))))).div_const 2)).continuousOn
        ).congr fun _ hx ↦ cusp_of_le hx
  have hcont_Ici : ContinuousOn cuspCatastropheShape (Ici (1 / 2)) :=
    ((continuous_id.sub continuous_const).continuousOn).congr fun x hx ↦ (eq_or_lt_of_le hx).elim
      (fun h ↦ by subst h; rw [cusp_of_le le_rfl]; norm_num) cusp_of_gt
  have hcont : ContinuousOn cuspCatastropheShape (Ici 0) :=
    (continuousOn_univ.mp <| Iic_union_Ici (a := (1 / 2 : ℝ)) ▸
      hcont_Iic.union_of_isClosed hcont_Ici isClosed_Iic isClosed_Ici).continuousOn
  have hmono : MonotoneOn cuspCatastropheShape (Ici 0) := fun x hx y hy hxy ↦ by
    rcases le_or_gt y (1 / 2) with hy1 | hy1
    · rw [cusp_of_le (hxy.trans hy1), cusp_of_le hy1, max_eq_left hx, max_eq_left hy]
      linarith [Real.sqrt_le_sqrt (by linarith : 1 - 2 * y ≤ 1 - 2 * x)]
    · rw [cusp_of_gt hy1]
      rcases le_or_gt x (1 / 2) with hx1 | hx1
      · rw [cusp_of_le hx1]; linarith [Real.sqrt_nonneg (1 - 2 * max x 0)]
      · rw [cusp_of_gt hx1]; linarith
  have hd1 : HasDerivAt cuspCatastropheShape 1 1 :=
    ((hasDerivAt_id (1 : ℝ)).sub_const 1).congr_of_eventuallyEq <| by
      filter_upwards [Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)] with z hz using cusp_of_gt hz
  exact isCatastropheShape_iff.mpr ⟨hcont, hmono, by rw [cusp_of_le (by norm_num)]; norm_num,
    by rw [cusp_of_gt (by norm_num)]; norm_num, hd1⟩

/-- `IsCatastropheShape φ` alone does not guarantee that `nondimVectorField p φ ψ` is locally
Lipschitz continuous on `odeDomain p`: a square-root cusp `φ` at `1 / 2` fails local Lipschitz
continuity for every `ψ`. -/
theorem exists_isCatastropheShape_not_locallyLipschitzOn :
    ∃ φ : ℝ → ℝ, IsCatastropheShape φ ∧ ∃ p : NondimParams, p.IsValid ∧
      ∀ ψ : ℝ → ℝ, ¬ LocallyLipschitzOn (odeDomain p) (nondimVectorField p φ ψ) := by
  let p : NondimParams :=
    { vPlus := 1, vMinus := 1, vg := 1, vs := 1, lamPlus := 1, lamMinus := 1, lamGs := 1,
      lamSg := 1, ndLamMin := 1 / 4, Tnd := 2, etaPlus := 1, etaMinus := 1, alpha := 1,
      deltaGPlus := 1, deltaGMinus := 1, deltaSPlus := 1, deltaSMinus := 1, fHalf := 1,
      ellCrit := 1, ell0 := 1, N := 1 }
  refine ⟨cuspCatastropheShape, cuspCatastropheShape_isCatastropheShape, p,
    by rw [NondimParams.isValid_iff]; norm_num [p], fun ψ hloc ↦ ?_⟩
  let x₀ : EuclideanSpace ℝ (Fin 3) := stateVec (1 / 2) (1 / 2) (1 / 2)
  have hx₀ : x₀ ∈ odeDomain p := by
    simp only [x₀, mem_odeDomain_iff, stateVec_apply_zero, stateVec_apply_one,
      stateVec_apply_two, mem_Ioo]; norm_num [p]
  obtain ⟨K, t, ht, hLt⟩ := hloc hx₀
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp
    ((nhdsWithin_eq_nhds.mpr ((isOpen_odeDomain p).mem_nhds hx₀)) ▸ ht)
  let δ : ℝ := min (r / 2) (min (1 / 8) (1 / (64 * ((K : ℝ) + 1) ^ 2)))
  have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (lt_min (by norm_num) (by positivity))
  have hδ_lt_r : δ < r := (min_le_left _ _).trans_lt (half_lt_self hr_pos)
  have hδ_le_eighth : δ ≤ 1 / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_le_K : δ ≤ 1 / (64 * ((K : ℝ) + 1) ^ 2) := (min_le_right _ _).trans (min_le_right _ _)
  let xδ : EuclideanSpace ℝ (Fin 3) := stateVec (1 / 2 - δ) (1 / 2) (1 / 2)
  have hdist_x : dist x₀ xδ = δ := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]
    simp only [x₀, xδ, stateVec_apply_zero, stateVec_apply_one, stateVec_apply_two, dist_self,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.dist_eq]
    rw [show (1 / 2 : ℝ) - (1 / 2 - δ) = δ by ring, abs_of_pos hδ_pos, Real.sqrt_sq hδ_pos.le]
  have hx₀_val : nondimVectorField p cuspCatastropheShape ψ x₀ 1 = 1 / 4 := by
    simp only [x₀, nondimVectorField_apply_one, stateVec_apply_zero, stateVec_apply_one, p,
      div_one, mul_one, cusp_of_le (le_refl _)]; norm_num
  have hsqrt_le : Real.sqrt (2 * δ) ≤ 1 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have hxδ_val : nondimVectorField p cuspCatastropheShape ψ xδ 1 = (1 + Real.sqrt (2 * δ)) / 4 := by
    simp only [xδ, nondimVectorField_apply_one, stateVec_apply_zero, stateVec_apply_one, p,
      div_one, mul_one, cusp_of_le (by linarith : 1 / 2 - δ ≤ 1 / 2),
      max_eq_left (by linarith : (0 : ℝ) ≤ 1 / 2 - δ), show 1 - 2 * (1 / 2 - δ) = 2 * δ by ring]
    rw [max_eq_right (by linarith)]; ring
  have hLip_bd : Real.sqrt (2 * δ) / 4 ≤ (K : ℝ) * δ := by
    have hle := PiLp.dist_apply_le (nondimVectorField p cuspCatastropheShape ψ x₀)
      (nondimVectorField p cuspCatastropheShape ψ xδ) 1
    rw [hx₀_val, hxδ_val, Real.dist_eq,
      show (1 / 4 : ℝ) - (1 + Real.sqrt (2 * δ)) / 4 = -(Real.sqrt (2 * δ) / 4) by ring,
      abs_neg, abs_of_nonneg (by positivity)] at hle
    exact hle.trans (by
      simpa [hdist_x] using hLt.dist_le_mul x₀ (hr_ball (Metric.mem_ball_self hr_pos)) xδ
        (hr_ball (by rw [Metric.mem_ball, dist_comm, hdist_x]; exact hδ_lt_r)))
  have hsq_bd : 2 * δ ≤ (4 * (K : ℝ) * δ) ^ 2 := by
    have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) (by linarith : Real.sqrt (2 * δ) ≤
      4 * K * δ)
    rw [Real.mul_self_sqrt (by positivity)] at hsq; linarith
  have hdiv : 2 ≤ 16 * (K : ℝ) ^ 2 * δ :=
    le_of_mul_le_mul_right (by linarith : 2 * δ ≤ (16 * (K : ℝ) ^ 2 * δ) * δ) hδ_pos
  have hupper : 16 * (K : ℝ) ^ 2 * δ ≤ 1 / 4 := by
    have hKsq : (K : ℝ) ^ 2 ≤ ((K : ℝ) + 1) ^ 2 := by nlinarith [K.coe_nonneg]
    calc 16 * (K : ℝ) ^ 2 * δ
        ≤ 16 * ((K : ℝ) + 1) ^ 2 * (1 / (64 * ((K : ℝ) + 1) ^ 2)) := by gcongr
      _ = 1 / 4 := by field_simp; ring
  linarith

end Papers.arxiv_2310_13666
