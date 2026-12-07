module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kieran Ricardo, Kenneth Duru, David Lee,
   "An Entropy Stable Discontinuous Galerkin Method for the Spherical Thermal Shallow Water
   Equations", arXiv:2310.16237, https://arxiv.org/abs/2310.16237, DOI:
   https://doi.org/10.1137/24m1638938. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_16237.DiscreteOperators

import PaperLib.Analysis.ODE.AutonomousFlow
import PaperLib.Analysis.ODE.PeanoDissipative
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Strong-Form Semi-Discrete Curvilinear DG-SEM Scheme for the TRSW Equations

Formalization of conforming single-valued interface traces, numerical fluxes (centered conservative
fluxes, Rusanov potential penalty, and upwind buoyancy flux), weak discrete absolute vorticity,
strong-form collocated discontinuous Galerkin spectral element method (DG-SEM) variational
equations, diagonal mass-matrix Riesz evolution operators, and local autonomous $C^1$ trajectory
existence for `arXiv:2310.16237v3`, proved under standard Lean axioms.

## Source correspondence

- Section 3.4 (Eqs. (56)–(65)): `IsSemiDiscreteTimeDeriv`, `numFluxG`, `numFluxF`, `numFluxB`,
  `numFluxBuoyancy`, `IsDiscreteVorticity`, `discreteVorticity`, `existsUnique_isDiscreteVorticity`,
  `existsUnique_isSemiDiscreteTimeDeriv`, `conservativeAlpha`, `conservativeBeta`,
  `rusanovWaveSpeed`, `rusanovAlpha`, `rusanovAlpha_zero_const`, `upwindBeta`,
  `numFluxBuoyancy_upwindBeta_eq_ite`, `exists_local_semiDiscreteTRSWSolution`,
  `exists_local_semiDiscreteTRSWSolution_of_continuous`.
- Note on Section 3.4, Eq. (64): the printed formula writes $\beta = \frac{1}{2}\mathrm{sign}(
  \{\!\{\mathbf{F}\!\}\}\cdot\mathbf{n}^-)$ under $\hat{b} = \{\!\{b\}\!\} + \beta [\![b]\!]$
  ($[\![b]\!] = b^+ - b^-$), selecting downwind $b^+$ when $\{\!\{\mathbf{F}\!\}\}\cdot
  \mathbf{n}^- > 0$. `upwindBeta` uses $-\frac{1}{2}$ for $\{\!\{\mathbf{F}\!\}\}\cdot
  \mathbf{n}^- \ge 0$ and $+\frac{1}{2}$ otherwise, matching Eq. (65); `rawPrintedBeta` records
  the literal sign expression.
-/

public section

namespace Papers.arxiv_2310_16237

open scoped Matrix Topology
open NumericalAnalysis.DiscontinuousGalerkin NumericalAnalysis.SummationByParts

/-- Global element-indexed GLL nodal scalar array on `M`. -/
abbrev NodalScalarArray {p : ℕ} (M : CurvilinearDGMesh p) := M.Elem → Fin (p + 1) → Fin (p + 1) → ℝ
/-- Global element-indexed GLL nodal $\mathbb{R}^3$-vector array on `M`. -/
abbrev NodalVecArray {p : ℕ} (M : CurvilinearDGMesh p) :=
  M.Elem → Fin (p + 1) → Fin (p + 1) → (Fin 3 → ℝ)
/-- Interface-indexed GLL boundary scalar array on `M`. -/
abbrev IfaceScalarArray {p : ℕ} (M : CurvilinearDGMesh p) := M.Elem × Fin 4 → Fin (p + 1) → ℝ

private theorem bdryTrace_eq {α : Type*} {p : ℕ} {Elem : Type*}
    (f : Elem → Fin (p + 1) → Fin (p + 1) → α) (e : Elem × Fin 4) (j : Fin (p + 1)) :
    bdryTrace f e j = f e.1 (bdryRefIdx p e.2 j).1 (bdryRefIdx p e.2 j).2 := rfl
private theorem elemBdryTrace_eq {α : Type*} {p : ℕ}
    (f : Fin (p + 1) → Fin (p + 1) → α) (s : Fin 4) (j : Fin (p + 1)) :
    elemBdryTrace f s j = f (bdryRefIdx p s j).1 (bdryRefIdx p s j).2 := rfl
private theorem contraComp1_eq {p : ℕ} (M : CurvilinearDGMesh p) (w : NodalVecArray M) (m : M.Elem)
    (i j : Fin (p + 1)) : contraComp1 M w m i j = w m i j ⬝ᵥ nodalContra1 M m i j := rfl
private theorem contraComp2_eq {p : ℕ} (M : CurvilinearDGMesh p) (w : NodalVecArray M) (m : M.Elem)
    (i j : Fin (p + 1)) : contraComp2 M w m i j = w m i j ⬝ᵥ nodalContra2 M m i j := rfl
private theorem rieszScalarNodal_eq {p : ℕ} (M : CurvilinearDGMesh p)
    (L : NodalScalarArray M →ₗ[ℝ] ℝ) (m : M.Elem) (i j : Fin (p + 1)) :
    rieszScalarNodal M L m i j = (gllRefWeights p i * gllRefWeights p j *
      nodalJacobian M m i j)⁻¹ * L (Pi.single m (Pi.single i (Pi.single j 1))) := rfl

section InterfaceTraces
variable {p : ℕ} (M : CurvilinearDGMesh p)

/-- Seam-invariant `+`-side boundary GLL trace $a^+$ selected via `M.isPlusSide`. -/
def plusTrace {α : Type*} (f : M.Elem → Fin (p + 1) → Fin (p + 1) → α) (e : M.Elem × Fin 4)
    (j : Fin (p + 1)) : α :=
  if M.isPlusSide e then bdryTrace f e j else bdryTrace f (M.seam e) (M.nodeMap e j)
/-- Definitional expansion of `plusTrace`. -/
theorem plusTrace_def {α : Type*} (f : M.Elem → Fin (p + 1) → Fin (p + 1) → α)
    (e : M.Elem × Fin 4) (j : Fin (p + 1)) : plusTrace M f e j =
      if M.isPlusSide e then bdryTrace f e j else bdryTrace f (M.seam e) (M.nodeMap e j) := by
  rfl
/-- Seam-invariant `-`-side boundary GLL trace $a^-$ selected via `M.isPlusSide`. -/
def minusTrace {α : Type*} (f : M.Elem → Fin (p + 1) → Fin (p + 1) → α) (e : M.Elem × Fin 4)
    (j : Fin (p + 1)) : α :=
  if M.isPlusSide e then bdryTrace f (M.seam e) (M.nodeMap e j) else bdryTrace f e j
/-- Definitional expansion of `minusTrace`. -/
theorem minusTrace_def {α : Type*} (f : M.Elem → Fin (p + 1) → Fin (p + 1) → α)
    (e : M.Elem × Fin 4) (j : Fin (p + 1)) : minusTrace M f e j =
      if M.isPlusSide e then bdryTrace f (M.seam e) (M.nodeMap e j) else bdryTrace f e j := by
  rfl
/-- Seam invariance of `plusTrace` across paired conforming edges. -/
@[simp] theorem plusTrace_seam {α : Type*} (f : M.Elem → Fin (p + 1) → Fin (p + 1) → α)
    (e : M.Elem × Fin 4) (j : Fin (p + 1)) :
    plusTrace M f (M.seam e) (M.nodeMap e j) = plusTrace M f e j := by
  simp only [plusTrace_def, M.isPlusSide_seam, M.seam_involutive, M.nodeMap_involutive]
  cases M.isPlusSide e <;> rfl
/-- Seam invariance of `minusTrace` across paired conforming edges. -/
@[simp] theorem minusTrace_seam {α : Type*} (f : M.Elem → Fin (p + 1) → Fin (p + 1) → α)
    (e : M.Elem × Fin 4) (j : Fin (p + 1)) :
    minusTrace M f (M.seam e) (M.nodeMap e j) = minusTrace M f e j := by
  simp only [minusTrace_def, M.isPlusSide_seam, M.seam_involutive, M.nodeMap_involutive]
  cases M.isPlusSide e <;> rfl
/-- On a `+`-tagged edge, `plusTrace` equals `bdryTrace f e j`. -/
theorem plusTrace_of_isPlusSide {α : Type*} (f : M.Elem → Fin (p + 1) → Fin (p + 1) → α)
    {e : M.Elem × Fin 4} (he : M.isPlusSide e = true) (j : Fin (p + 1)) :
    plusTrace M f e j = bdryTrace f e j := by simp [plusTrace_def, he]
/-- On a `+`-tagged edge, `minusTrace` equals the neighbor trace across `M.seam`. -/
theorem minusTrace_of_isPlusSide {α : Type*} (f : M.Elem → Fin (p + 1) → Fin (p + 1) → α)
    {e : M.Elem × Fin 4} (he : M.isPlusSide e = true) (j : Fin (p + 1)) :
    minusTrace M f e j = bdryTrace f (M.seam e) (M.nodeMap e j) := by simp [minusTrace_def, he]
/-- Seam-invariant `+`-side outward unit conormal $\mathbf{n}^+$. -/
noncomputable def plusConormal (e : M.Elem × Fin 4) (j : Fin (p + 1)) : Fin 3 → ℝ :=
  if M.isPlusSide e then bdryConormal M e j else bdryConormal M (M.seam e) (M.nodeMap e j)
/-- Definitional expansion of `plusConormal`. -/
theorem plusConormal_def (e : M.Elem × Fin 4) (j : Fin (p + 1)) : plusConormal M e j =
    if M.isPlusSide e then bdryConormal M e j else bdryConormal M (M.seam e) (M.nodeMap e j) := by
  rfl
/-- Seam-invariant `-`-side outward unit conormal $\mathbf{n}^-$. -/
noncomputable def minusConormal (e : M.Elem × Fin 4) (j : Fin (p + 1)) : Fin 3 → ℝ :=
  if M.isPlusSide e then bdryConormal M (M.seam e) (M.nodeMap e j) else bdryConormal M e j
/-- Definitional expansion of `minusConormal`. -/
theorem minusConormal_def (e : M.Elem × Fin 4) (j : Fin (p + 1)) : minusConormal M e j =
    if M.isPlusSide e then bdryConormal M (M.seam e) (M.nodeMap e j) else bdryConormal M e j := by
  rfl
/-- Seam invariance of `plusConormal`. -/
@[simp] theorem plusConormal_seam (e : M.Elem × Fin 4) (j : Fin (p + 1)) :
    plusConormal M (M.seam e) (M.nodeMap e j) = plusConormal M e j := by
  simp only [plusConormal_def, M.isPlusSide_seam, M.seam_involutive, M.nodeMap_involutive]
  cases M.isPlusSide e <;> rfl
/-- Seam invariance of `minusConormal`. -/
theorem minusConormal_seam (e : M.Elem × Fin 4) (j : Fin (p + 1)) :
    minusConormal M (M.seam e) (M.nodeMap e j) = minusConormal M e j := by
  simp only [minusConormal_def, M.isPlusSide_seam, M.seam_involutive, M.nodeMap_involutive]
  cases M.isPlusSide e <;> rfl
/-- On a `+`-tagged edge, `plusConormal` equals `bdryConormal M e j`. -/
theorem plusConormal_of_isPlusSide {e : M.Elem × Fin 4} (he : M.isPlusSide e = true)
    (j : Fin (p + 1)) : plusConormal M e j = bdryConormal M e j := by simp [plusConormal_def, he]
/-- Opposite orientation $\mathbf{n}^- = -\mathbf{n}^+$ of `minusConormal` and `plusConormal`. -/
@[simp] theorem minusConormal_eq_neg_plusConormal (e : M.Elem × Fin 4) (j : Fin (p + 1)) :
    minusConormal M e j = -plusConormal M e j := by
  simp only [minusConormal_def, plusConormal_def]
  cases M.isPlusSide e <;> simp [M.seam_conormal_neg]
/-- Single-valued interface average $\{\!\{f\}\!\} = \frac{1}{2}(f^+ + f^-)$ on `M`. -/
noncomputable def ifaceAvg {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : M.Elem → Fin (p + 1) → Fin (p + 1) → V) (e : M.Elem × Fin 4) (j : Fin (p + 1)) : V :=
  avg (plusTrace M f e j) (minusTrace M f e j)
/-- Definitional expansion of `ifaceAvg`. -/
theorem ifaceAvg_def {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : M.Elem → Fin (p + 1) → Fin (p + 1) → V) (e : M.Elem × Fin 4) (j : Fin (p + 1)) :
    ifaceAvg M f e j = avg (plusTrace M f e j) (minusTrace M f e j) := by rfl
/-- Seam invariance of `ifaceAvg`. -/
@[simp] theorem ifaceAvg_seam {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : M.Elem → Fin (p + 1) → Fin (p + 1) → V) (e : M.Elem × Fin 4) (j : Fin (p + 1)) :
    ifaceAvg M f (M.seam e) (M.nodeMap e j) = ifaceAvg M f e j := by simp [ifaceAvg_def]
/-- `ifaceAvg` of a globally constant nodal scalar field equals that constant. -/
@[simp] theorem ifaceAvg_const (c : ℝ) (e : M.Elem × Fin 4) (j : Fin (p + 1)) :
    ifaceAvg M (fun _ _ _ ↦ c) e j = c := by
  simp only [ifaceAvg_def, avg_def, plusTrace_def, minusTrace_def, bdryTrace_eq, smul_eq_mul]
  cases M.isPlusSide e <;> simp <;> ring
/-- Single-valued interface jump $[\![f]\!] = f^+ - f^-$ on `M`. -/
def ifaceJump {V : Type*} [AddCommGroup V]
    (f : M.Elem → Fin (p + 1) → Fin (p + 1) → V) (e : M.Elem × Fin 4) (j : Fin (p + 1)) : V :=
  jump (plusTrace M f e j) (minusTrace M f e j)
/-- Definitional expansion of `ifaceJump`. -/
theorem ifaceJump_def {V : Type*} [AddCommGroup V]
    (f : M.Elem → Fin (p + 1) → Fin (p + 1) → V) (e : M.Elem × Fin 4) (j : Fin (p + 1)) :
    ifaceJump M f e j = jump (plusTrace M f e j) (minusTrace M f e j) := by rfl
/-- Seam invariance of `ifaceJump`. -/
@[simp] theorem ifaceJump_seam {V : Type*} [AddCommGroup V]
    (f : M.Elem → Fin (p + 1) → Fin (p + 1) → V) (e : M.Elem × Fin 4) (j : Fin (p + 1)) :
    ifaceJump M f (M.seam e) (M.nodeMap e j) = ifaceJump M f e j := by simp [ifaceJump_def]
/-- `ifaceJump` of a globally constant nodal field vanishes. -/
@[simp] theorem ifaceJump_const {V : Type*} [AddCommGroup V] (c : V) (e : M.Elem × Fin 4)
    (j : Fin (p + 1)) : ifaceJump M (fun _ _ _ ↦ c) e j = 0 := by
  simp only [ifaceJump_def, jump_def, plusTrace_def, minusTrace_def, bdryTrace_eq]
  cases M.isPlusSide e <;> simp

end InterfaceTraces

section NodalDiagnostics
variable {p : ℕ} {Elem : Type*}

/-- Nodal buoyancy diagnostic $b_{ijm} = (hb)_{ijm} / h_{ijm}$. -/
noncomputable def nodalBuoyancy (h hb : Elem → Fin (p + 1) → Fin (p + 1) → ℝ)
    (m : Elem) (i j : Fin (p + 1)) : ℝ := hb m i j / h m i j
/-- Definitional expansion of `nodalBuoyancy`. -/
theorem nodalBuoyancy_def (h hb : Elem → Fin (p + 1) → Fin (p + 1) → ℝ)
    (m : Elem) (i j : Fin (p + 1)) : nodalBuoyancy h hb m i j = hb m i j / h m i j := by rfl
/-- Nodal mass flux $\mathbf{F}_{ijm} = h_{ijm} \mathbf{u}_{ijm}$. -/
@[expose] noncomputable def nodalMassFlux
    (u : Elem → Fin (p + 1) → Fin (p + 1) → (Fin 3 → ℝ))
    (h : Elem → Fin (p + 1) → Fin (p + 1) → ℝ) (m : Elem) (i j : Fin (p + 1)) : Fin 3 → ℝ :=
  h m i j • u m i j
/-- Definitional expansion of `nodalMassFlux`. -/
theorem nodalMassFlux_def (u : Elem → Fin (p + 1) → Fin (p + 1) → (Fin 3 → ℝ))
    (h : Elem → Fin (p + 1) → Fin (p + 1) → ℝ) (m : Elem) (i j : Fin (p + 1)) :
    nodalMassFlux u h m i j = h m i j • u m i j := by rfl
/-- Nodal mass-weighted buoyancy flux $\mathbf{B}_{ijm} = (hb)_{ijm} \mathbf{u}_{ijm}$. -/
noncomputable def nodalBuoyancyFlux (u : Elem → Fin (p + 1) → Fin (p + 1) → (Fin 3 → ℝ))
    (hb : Elem → Fin (p + 1) → Fin (p + 1) → ℝ) (m : Elem) (i j : Fin (p + 1)) : Fin 3 → ℝ :=
  hb m i j • u m i j
/-- Definitional expansion of `nodalBuoyancyFlux`. -/
theorem nodalBuoyancyFlux_def (u : Elem → Fin (p + 1) → Fin (p + 1) → (Fin 3 → ℝ))
    (hb : Elem → Fin (p + 1) → Fin (p + 1) → ℝ) (m : Elem) (i j : Fin (p + 1)) :
    nodalBuoyancyFlux u hb m i j = hb m i j • u m i j := by rfl
/-- Nodal Bernoulli potential $G = \frac{1}{2}|\mathbf{u}|^2 + \frac{1}{2}(hb)$. -/
noncomputable def nodalPotential (u : Elem → Fin (p + 1) → Fin (p + 1) → (Fin 3 → ℝ))
    (hb : Elem → Fin (p + 1) → Fin (p + 1) → ℝ) (m : Elem) (i j : Fin (p + 1)) : ℝ :=
  (1 / 2 : ℝ) * (u m i j ⬝ᵥ u m i j) + (1 / 2 : ℝ) * hb m i j
/-- Definitional expansion of `nodalPotential`. -/
theorem nodalPotential_def (u : Elem → Fin (p + 1) → Fin (p + 1) → (Fin 3 → ℝ))
    (hb : Elem → Fin (p + 1) → Fin (p + 1) → ℝ) (m : Elem) (i j : Fin (p + 1)) :
    nodalPotential u hb m i j = (1 / 2 : ℝ) * (u m i j ⬝ᵥ u m i j) + (1 / 2 : ℝ) * hb m i j := by
  rfl

end NodalDiagnostics

section NumericalFluxes
variable {p : ℕ} (M : CurvilinearDGMesh p)

/-- Numerical potential flux $\hat{G} = \{\!\{G\}\!\} + \alpha\,[\![\mathbf{F}]\!]\cdot
\mathbf{n}^+$. -/
noncomputable def numFluxG (αFlux : IfaceScalarArray M) (G : NodalScalarArray M)
    (F : NodalVecArray M) (e : M.Elem × Fin 4) (j : Fin (p + 1)) : ℝ :=
  ifaceAvg M G e j + αFlux e j * (ifaceJump M F e j ⬝ᵥ plusConormal M e j)
/-- Definitional expansion of `numFluxG`. -/
theorem numFluxG_def (αFlux : IfaceScalarArray M) (G : NodalScalarArray M) (F : NodalVecArray M)
    (e : M.Elem × Fin 4) (j : Fin (p + 1)) : numFluxG M αFlux G F e j =
      ifaceAvg M G e j + αFlux e j * (ifaceJump M F e j ⬝ᵥ plusConormal M e j) := by rfl
/-- Centered numerical mass flux $\hat{\mathbf{F}} = \{\!\{\mathbf{F}\!\}\}$. -/
noncomputable def numFluxF (F : NodalVecArray M) (e : M.Elem × Fin 4) (j : Fin (p + 1)) :
    Fin 3 → ℝ := ifaceAvg M F e j
/-- Definitional expansion of `numFluxF`. -/
theorem numFluxF_def (F : NodalVecArray M) (e : M.Elem × Fin 4) (j : Fin (p + 1)) :
    numFluxF M F e j = ifaceAvg M F e j := by rfl
/-- Numerical interface buoyancy $\hat{b} = \{\!\{b\}\!\} + \beta\,[\![b]\!]$. -/
noncomputable def numFluxBuoyancy (βFlux : IfaceScalarArray M) (b : NodalScalarArray M)
    (e : M.Elem × Fin 4) (j : Fin (p + 1)) : ℝ :=
  ifaceAvg M b e j + βFlux e j * ifaceJump M b e j
/-- Definitional expansion of `numFluxBuoyancy`. -/
theorem numFluxBuoyancy_def (βFlux : IfaceScalarArray M) (b : NodalScalarArray M)
    (e : M.Elem × Fin 4) (j : Fin (p + 1)) :
    numFluxBuoyancy M βFlux b e j = ifaceAvg M b e j + βFlux e j * ifaceJump M b e j := by rfl
/-- Numerical mass-weighted buoyancy flux $\hat{\mathbf{B}} = \hat{b}\,\{\!\{\mathbf{F}\!\}\}$. -/
noncomputable def numFluxB (βFlux : IfaceScalarArray M) (b : NodalScalarArray M)
    (F : NodalVecArray M) (e : M.Elem × Fin 4) (j : Fin (p + 1)) : Fin 3 → ℝ :=
  numFluxBuoyancy M βFlux b e j • ifaceAvg M F e j
/-- Definitional expansion of `numFluxB`. -/
theorem numFluxB_def (βFlux : IfaceScalarArray M) (b : NodalScalarArray M) (F : NodalVecArray M)
    (e : M.Elem × Fin 4) (j : Fin (p + 1)) :
    numFluxB M βFlux b F e j = numFluxBuoyancy M βFlux b e j • ifaceAvg M F e j := by rfl
/-- Seam invariance of `numFluxF`. -/
@[simp] theorem numFluxF_seam (F : NodalVecArray M) (e : M.Elem × Fin 4) (j : Fin (p + 1)) :
    numFluxF M F (M.seam e) (M.nodeMap e j) = numFluxF M F e j := ifaceAvg_seam M F e j
/-- Seam invariance of `numFluxG` when `αFlux` is seam-invariant. -/
theorem numFluxG_seam {αFlux : IfaceScalarArray M}
    (hα : ∀ e j, αFlux (M.seam e) (M.nodeMap e j) = αFlux e j) (G : NodalScalarArray M)
    (F : NodalVecArray M) (e : M.Elem × Fin 4) (j : Fin (p + 1)) :
    numFluxG M αFlux G F (M.seam e) (M.nodeMap e j) = numFluxG M αFlux G F e j := by
  simp [numFluxG_def, hα e j]
/-- Seam invariance of `numFluxBuoyancy` when `βFlux` is seam-invariant. -/
theorem numFluxBuoyancy_seam {βFlux : IfaceScalarArray M}
    (hβ : ∀ e j, βFlux (M.seam e) (M.nodeMap e j) = βFlux e j) (b : NodalScalarArray M)
    (e : M.Elem × Fin 4) (j : Fin (p + 1)) :
    numFluxBuoyancy M βFlux b (M.seam e) (M.nodeMap e j) = numFluxBuoyancy M βFlux b e j := by
  simp [numFluxBuoyancy_def, hβ e j]
/-- Seam invariance of `numFluxB` when `βFlux` is seam-invariant. -/
theorem numFluxB_seam {βFlux : IfaceScalarArray M}
    (hβ : ∀ e j, βFlux (M.seam e) (M.nodeMap e j) = βFlux e j) (b : NodalScalarArray M)
    (F : NodalVecArray M) (e : M.Elem × Fin 4) (j : Fin (p + 1)) :
    numFluxB M βFlux b F (M.seam e) (M.nodeMap e j) = numFluxB M βFlux b F e j := by
  simp [numFluxB_def, numFluxBuoyancy_seam M hβ b e j]
/-- Centered energy-conserving penalty parameter $\alpha = 0$. -/
@[expose] def conservativeAlpha : IfaceScalarArray M := fun _ _ ↦ 0
/-- Evaluation of `conservativeAlpha`. -/
@[simp] theorem conservativeAlpha_apply (e : M.Elem × Fin 4) (j : Fin (p + 1)) :
    conservativeAlpha M e j = 0 := by rfl
/-- Centered entropy-conserving buoyancy parameter $\beta = 0$. -/
@[expose] def conservativeBeta : IfaceScalarArray M := fun _ _ ↦ 0
/-- Evaluation of `conservativeBeta`. -/
@[simp] theorem conservativeBeta_apply (e : M.Elem × Fin 4) (j : Fin (p + 1)) :
    conservativeBeta M e j = 0 := by rfl
/-- Fastest wave speed $c = |\mathbf{u}| + \sqrt{g h}$ at a node or trace state (Section 3.4,
Eq. (64)). -/
noncomputable def rusanovWaveSpeed (g : ℝ) (u : Fin 3 → ℝ) (h : ℝ) : ℝ :=
  Real.sqrt (u ⬝ᵥ u) + Real.sqrt (g * h)
/-- Definitional expansion of `rusanovWaveSpeed`. -/
theorem rusanovWaveSpeed_def (g : ℝ) (u : Fin 3 → ℝ) (h : ℝ) :
    rusanovWaveSpeed g u h = Real.sqrt (u ⬝ᵥ u) + Real.sqrt (g * h) := by rfl
/-- Nonnegativity of `rusanovWaveSpeed`. -/
theorem rusanovWaveSpeed_nonneg (g : ℝ) (u : Fin 3 → ℝ) (h : ℝ) :
    0 ≤ rusanovWaveSpeed g u h :=
  add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
/-- Strict positivity of `rusanovWaveSpeed` when $0 < g$ and $0 < h$. -/
theorem rusanovWaveSpeed_pos {g : ℝ} (hg : 0 < g) (u : Fin 3 → ℝ) {h : ℝ} (hh : 0 < h) :
    0 < rusanovWaveSpeed g u h :=
  add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr (mul_pos hg hh))

/-- Nonlinear state-dependent Rusanov potential penalty parameter
$\alpha = \frac{1}{2}\max(c^+ / h^+, c^- / h^-)$ where $c^\pm = |\mathbf{u}^\pm| + \sqrt{g h^\pm}$
(Section 3.4, Eq. (64)). -/
noncomputable def rusanovAlpha (g : ℝ) (u : NodalVecArray M) (h : NodalScalarArray M) :
    IfaceScalarArray M := fun e j ↦
  (1 / 2 : ℝ) * max
    (rusanovWaveSpeed g (plusTrace M u e j) (plusTrace M h e j) / plusTrace M h e j)
    (rusanovWaveSpeed g (minusTrace M u e j) (minusTrace M h e j) / minusTrace M h e j)
/-- Evaluation of `rusanovAlpha`. -/
theorem rusanovAlpha_apply (g : ℝ) (u : NodalVecArray M) (h : NodalScalarArray M)
    (e : M.Elem × Fin 4) (j : Fin (p + 1)) :
    rusanovAlpha M g u h e j =
      (1 / 2 : ℝ) * max
        (rusanovWaveSpeed g (plusTrace M u e j) (plusTrace M h e j) / plusTrace M h e j)
        (rusanovWaveSpeed g (minusTrace M u e j) (minusTrace M h e j) / minusTrace M h e j) := by
  rfl
/-- Seam invariance of `rusanovAlpha`. -/
@[simp] theorem rusanovAlpha_seam (g : ℝ) (u : NodalVecArray M) (h : NodalScalarArray M)
    (e : M.Elem × Fin 4) (j : Fin (p + 1)) :
    rusanovAlpha M g u h (M.seam e) (M.nodeMap e j) = rusanovAlpha M g u h e j := by
  simp [rusanovAlpha_apply]
/-- Nonnegativity of `rusanovAlpha` on positive-depth states. -/
theorem rusanovAlpha_nonneg (g : ℝ) (u : NodalVecArray M) {h : NodalScalarArray M}
    (hh : ∀ m i j, 0 < h m i j) (e : M.Elem × Fin 4) (j : Fin (p + 1)) :
    0 ≤ rusanovAlpha M g u h e j := by
  rw [rusanovAlpha_apply]
  have hp_pos : 0 < plusTrace M h e j := by
    rw [plusTrace_def, bdryTrace_eq, bdryTrace_eq]; cases M.isPlusSide e <;> exact hh _ _ _
  exact mul_nonneg (by norm_num)
    (le_max_of_le_left (div_nonneg (rusanovWaveSpeed_nonneg _ _ _) hp_pos.le))
/-- Strict positivity of `rusanovAlpha` when $0 < g$ and $h > 0$. -/
theorem rusanovAlpha_pos {g : ℝ} (hg : 0 < g) (u : NodalVecArray M) {h : NodalScalarArray M}
    (hh : ∀ m i j, 0 < h m i j) (e : M.Elem × Fin 4) (j : Fin (p + 1)) :
    0 < rusanovAlpha M g u h e j := by
  rw [rusanovAlpha_apply]
  have hp_pos : 0 < plusTrace M h e j := by
    rw [plusTrace_def, bdryTrace_eq, bdryTrace_eq]; cases M.isPlusSide e <;> exact hh _ _ _
  exact mul_pos (by norm_num)
    (lt_max_of_lt_left (div_pos (rusanovWaveSpeed_pos hg _ hp_pos) hp_pos))
/-- Linearized specialization (Section 3.4): at a rest state $\mathbf{u} = 0$ with constant
depth $H > 0$, `rusanovAlpha` reduces to $g / (2 c)$ with $c = \sqrt{g H}$ ($g > 0$). -/
theorem rusanovAlpha_zero_const {g H : ℝ} (hg : 0 < g) (hH : 0 < H)
    (e : M.Elem × Fin 4) (j : Fin (p + 1)) :
    rusanovAlpha M g (fun _ _ _ ↦ 0) (fun _ _ _ ↦ H) e j = g / (2 * Real.sqrt (g * H)) := by
  have htr : plusTrace M (fun _ _ _ ↦ H) e j = H ∧
      minusTrace M (fun _ _ _ ↦ H) e j = H := by
    simp only [plusTrace_def, minusTrace_def, bdryTrace_eq]; cases M.isPlusSide e <;> simp
  have hutr : plusTrace M (fun _ _ _ ↦ (0 : Fin 3 → ℝ)) e j = 0 ∧
      minusTrace M (fun _ _ _ ↦ (0 : Fin 3 → ℝ)) e j = 0 := by
    simp only [plusTrace_def, minusTrace_def, bdryTrace_eq]; cases M.isPlusSide e <;> simp
  rw [rusanovAlpha_apply, htr.1, htr.2, hutr.1, hutr.2, rusanovWaveSpeed_def]
  simp only [zero_dotProduct, Real.sqrt_zero, zero_add, max_self]
  have hsq : Real.sqrt (g * H) * Real.sqrt (g * H) = g * H :=
    Real.mul_self_sqrt (mul_pos hg hH).le
  have hs_ne : Real.sqrt (g * H) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hg hH)).ne'
  field_simp [hH.ne', hs_ne]; linarith
/-- Upwind buoyancy flux parameter $\beta = -\frac{1}{2}$ if
$\{\!\{\mathbf{F}\!\}\}\cdot\mathbf{n}^- \ge 0$ and $+\frac{1}{2}$ otherwise. -/
noncomputable def upwindBeta (F : NodalVecArray M) (e : M.Elem × Fin 4) (j : Fin (p + 1)) : ℝ :=
  if 0 ≤ ifaceAvg M F e j ⬝ᵥ minusConormal M e j then -(1 / 2 : ℝ) else (1 / 2 : ℝ)
/-- Definitional expansion of `upwindBeta`. -/
theorem upwindBeta_def (F : NodalVecArray M) (e : M.Elem × Fin 4) (j : Fin (p + 1)) :
    upwindBeta M F e j =
      if 0 ≤ ifaceAvg M F e j ⬝ᵥ minusConormal M e j then -(1 / 2 : ℝ) else (1 / 2 : ℝ) := by
  rfl
/-- Seam invariance of `upwindBeta`. -/
@[simp] theorem upwindBeta_seam (F : NodalVecArray M) (e : M.Elem × Fin 4) (j : Fin (p + 1)) :
    upwindBeta M F (M.seam e) (M.nodeMap e j) = upwindBeta M F e j := by simp [upwindBeta_def]
/-- **Exact upwind characterization**: `numFluxBuoyancy` with `upwindBeta` selects $b^-$ when
$\{\!\{\mathbf{F}\!\}\}\cdot\mathbf{n}^- \ge 0$ and $b^+$ otherwise. -/
theorem numFluxBuoyancy_upwindBeta_eq_ite (F : NodalVecArray M) (b : NodalScalarArray M)
    (e : M.Elem × Fin 4) (j : Fin (p + 1)) :
    numFluxBuoyancy M (upwindBeta M F) b e j =
      if 0 ≤ ifaceAvg M F e j ⬝ᵥ minusConormal M e j then minusTrace M b e j
      else plusTrace M b e j := by
  rw [numFluxBuoyancy_def, upwindBeta_def, ifaceAvg_def, ifaceJump_def, avg_def, jump_def,
    smul_eq_mul]; split_ifs <;> ring
/-- Product identity $\beta_{\mathrm{upwind}} (\{\!\{\mathbf{F}\!\}\}\cdot\mathbf{n}^+) =
\frac{1}{2}|\{\!\{\mathbf{F}\!\}\}\cdot\mathbf{n}^-| \ge 0$. -/
theorem upwindBeta_mul_plusConormal (F : NodalVecArray M) (e : M.Elem × Fin 4)
    (j : Fin (p + 1)) : upwindBeta M F e j * (ifaceAvg M F e j ⬝ᵥ plusConormal M e j) =
      (1 / 2 : ℝ) * |ifaceAvg M F e j ⬝ᵥ minusConormal M e j| := by
  set x := ifaceAvg M F e j ⬝ᵥ minusConormal M e j
  have hneg : ifaceAvg M F e j ⬝ᵥ plusConormal M e j = -x := by
    simp only [x, minusConormal_eq_neg_plusConormal, dotProduct_neg, neg_neg]
  rw [upwindBeta_def, hneg]; by_cases h0 : 0 ≤ x
  · rw [ite_eq_left_iff.mpr fun hc ↦ absurd h0 hc, abs_of_nonneg h0]; ring
  · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h0, abs_of_neg (not_le.mp h0)]

end NumericalFluxes

/-- Real sign function returning $1$ for $x > 0$, $-1$ for $x < 0$, and $0$ for $x = 0$. -/
noncomputable def realSign (x : ℝ) : ℝ := if 0 < x then 1 else if x < 0 then -1 else 0
/-- Definitional expansion of `realSign`. -/
theorem realSign_def (x : ℝ) : realSign x = if 0 < x then 1 else if x < 0 then -1 else 0 := by rfl
/-- Literal printed parameter $\beta = +\frac{1}{2}\mathrm{sign}(\{\!\{\mathbf{F}\!\}\}\cdot
\mathbf{n}^-)$, selecting downwind buoyancy when $\{\!\{\mathbf{F}\!\}\}\cdot\mathbf{n}^- > 0$. -/
noncomputable def rawPrintedBeta {p : ℕ} (M : CurvilinearDGMesh p) (F : NodalVecArray M)
    (e : M.Elem × Fin 4) (j : Fin (p + 1)) : ℝ :=
  (1 / 2 : ℝ) * realSign (ifaceAvg M F e j ⬝ᵥ minusConormal M e j)
/-- Definitional expansion of `rawPrintedBeta`. -/
theorem rawPrintedBeta_def {p : ℕ} (M : CurvilinearDGMesh p) (F : NodalVecArray M)
    (e : M.Elem × Fin 4) (j : Fin (p + 1)) : rawPrintedBeta M F e j =
      (1 / 2 : ℝ) * realSign (ifaceAvg M F e j ⬝ᵥ minusConormal M e j) := by rfl
/-- Seam invariance of `rawPrintedBeta`. -/
@[simp] theorem rawPrintedBeta_seam {p : ℕ} (M : CurvilinearDGMesh p) (F : NodalVecArray M)
    (e : M.Elem × Fin 4) (j : Fin (p + 1)) :
    rawPrintedBeta M F (M.seam e) (M.nodeMap e j) = rawPrintedBeta M F e j := by
  rw [rawPrintedBeta_def, ifaceAvg_seam, minusConormal_seam M e j, ← rawPrintedBeta_def]

section RieszAndVorticity
variable {p : ℕ} (M : CurvilinearDGMesh p)

private theorem elemBdryScalar_trace_add (m : M.Elem)
    (ϕ₁ ϕ₂ : Fin (p + 1) → Fin (p + 1) → ℝ) (c : Fin 4 → Fin (p + 1) → ℝ) :
    elemBdryScalar M m (fun s j ↦ elemBdryTrace (ϕ₁ + ϕ₂) s j * c s j) =
      elemBdryScalar M m (fun s j ↦ elemBdryTrace ϕ₁ s j * c s j) +
      elemBdryScalar M m (fun s j ↦ elemBdryTrace ϕ₂ s j * c s j) := by
  simp only [elemBdryScalar_def, elemBdryTrace_eq, Pi.add_apply, add_mul, mul_add,
    Finset.sum_add_distrib]
private theorem elemBdryScalar_trace_smul (m : M.Elem) (a : ℝ)
    (ϕ : Fin (p + 1) → Fin (p + 1) → ℝ) (c : Fin 4 → Fin (p + 1) → ℝ) :
    elemBdryScalar M m (fun s j ↦ elemBdryTrace (a • ϕ) s j * c s j) =
      a * elemBdryScalar M m (fun s j ↦ elemBdryTrace ϕ s j * c s j) := by
  simp only [elemBdryScalar_def, elemBdryTrace_eq, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Nodal orthogonal projection onto `nodalTangentSubmodule M` along `nodalSurfNormal`. -/
noncomputable def nodalTangentProj (W : NodalVecArray M) : nodalTangentSubmodule M :=
  ⟨fun m i j ↦ W m i j - (W m i j ⬝ᵥ nodalSurfNormal M m i j) • nodalSurfNormal M m i j,
    fun m i j ↦ by
      have hk := elemUnitNormal_dot_self (M.cross_ne_zero m (gllPoint2D_mem_refSquare p i j))
      rw [sub_dotProduct, smul_dotProduct, nodalSurfNormal_def, hk, smul_eq_mul, mul_one, sub_self]⟩
private theorem nodalTangentProj_eq_self_of_mem {W : NodalVecArray M}
    (hW : W ∈ nodalTangentSubmodule M) : (nodalTangentProj M W).1 = W := by
  ext m i j k; simp [nodalTangentProj, hW m i j]
/-- Element-wise diagonal GLL mass-matrix Riesz inverse for scalar functionals. -/
noncomputable def elemRieszScalar (m : M.Elem)
    (L : (Fin (p + 1) → Fin (p + 1) → ℝ) →ₗ[ℝ] ℝ) (i j : Fin (p + 1)) : ℝ :=
  rieszScalarNodal M (L.comp (LinearMap.proj m)) m i j
private theorem elemScalarInner_elemRieszScalar (hp : 1 ≤ p) (m : M.Elem)
    (L : (Fin (p + 1) → Fin (p + 1) → ℝ) →ₗ[ℝ] ℝ) (ϕ : Fin (p + 1) → Fin (p + 1) → ℝ) :
    elemScalarInner M m ϕ (elemRieszScalar M m L) = L ϕ := by
  have hg := globalScalarInner_rieszScalarNodal hp M (L.comp (LinearMap.proj m)) (Pi.single m ϕ)
  have hlhs : globalScalarInner M (Pi.single m ϕ) (rieszScalarNodal M (L.comp (LinearMap.proj m))) =
      elemScalarInner M m ϕ (elemRieszScalar M m L) := by
    rw [globalScalarInner_def, Finset.sum_eq_single m (fun m' _ hm' ↦ by
      simp [Pi.single_eq_of_ne hm', elemScalarInner_def]) (fun hm ↦ absurd (Finset.mem_univ m) hm)]
    simp only [Pi.single_eq_same]; rfl
  simpa [hlhs] using hg
/-- Ambient nodal vector Riesz inverse on element `m` before tangent-plane projection. -/
noncomputable def elemRieszVecRaw (m : M.Elem)
    (L : (Fin (p + 1) → Fin (p + 1) → (Fin 3 → ℝ)) →ₗ[ℝ] ℝ) (i j : Fin (p + 1)) (k : Fin 3) : ℝ :=
  (gllRefWeights p i * gllRefWeights p j * nodalJacobian M m i j)⁻¹ *
    L (Pi.single i (Pi.single j (Pi.single k 1)))
/-- Tangent-projected nodal vector Riesz representative in `nodalTangentSubmodule M`. -/
noncomputable def rieszVecTangent
    (L : ∀ _ : M.Elem, (Fin (p + 1) → Fin (p + 1) → (Fin 3 → ℝ)) →ₗ[ℝ] ℝ) :
    nodalTangentSubmodule M := nodalTangentProj M (fun m ↦ elemRieszVecRaw M m (L m))
private theorem elemVecInner_rieszVecTangent (hp : 1 ≤ p)
    (L : ∀ _ : M.Elem, (Fin (p + 1) → Fin (p + 1) → (Fin 3 → ℝ)) →ₗ[ℝ] ℝ)
    (m : M.Elem) (w : dgVectorSpace M) :
    elemVecInner M m (nodalVec M w m) ((rieszVecTangent M L).1 m) = L m (nodalVec M w m) := by
  have htan : elemVecInner M m (nodalVec M w m) ((rieszVecTangent M L).1 m) =
      elemVecInner M m (nodalVec M w m) (elemRieszVecRaw M m (L m)) := by
    simp only [elemVecInner_def, rieszVecTangent, nodalTangentProj]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [dotProduct_sub, dotProduct_smul, nodalVec_dot_nodalSurfNormal M w m i j, smul_zero,
      sub_zero]
  have hw : nodalVec M w m = ∑ i : Fin (p + 1), ∑ j : Fin (p + 1), ∑ k : Fin 3,
      nodalVec M w m i j k • Pi.single i (Pi.single j (Pi.single k (1 : ℝ))) := by
    ext i' j' k'; simp [Finset.sum_apply, Pi.single_apply, ite_apply]
  rw [htan]; conv_rhs => rw [hw]
  simp only [map_sum, map_smul, smul_eq_mul, elemVecInner_def, dotProduct, elemRieszVecRaw]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 := (gllRefWeights_pos hp i).ne'; have h2 := (gllRefWeights_pos hp j).ne'
  have h3 := (nodalJacobian_pos M m i j).ne'; field_simp [h1, h2, h3]

/-- Variational weak-curl characterization of discrete absolute vorticity $\omega \in S$. -/
@[expose] def IsDiscreteVorticity (f : NodalScalarArray M) (u : dgVectorSpace M)
    (ω : dgScalarSpace M) : Prop :=
  ∀ (m : M.Elem) (ϕ : dgScalarSpace M),
    elemScalarInner M m (nodalScalar M ϕ m) (nodalScalar M ω m) =
      elemVecInner M m (-discreteCurlNormal M (nodalScalar M ϕ) m) (nodalVec M u m) +
        elemScalarInner M m (nodalScalar M ϕ m) (f m) +
        elemBdryScalar M m (fun s j ↦ elemBdryTrace (nodalScalar M ϕ m) s j *
          (ifaceAvg M (nodalVec M u) (m, s) j ⬝ᵥ bdryTangent M (m, s) j))
/-- Definitional expansion of `IsDiscreteVorticity`. -/
theorem isDiscreteVorticity_def (f : NodalScalarArray M) (u : dgVectorSpace M)
    (ω : dgScalarSpace M) : IsDiscreteVorticity M f u ω ↔
      ∀ (m : M.Elem) (ϕ : dgScalarSpace M),
        elemScalarInner M m (nodalScalar M ϕ m) (nodalScalar M ω m) =
          elemVecInner M m (-discreteCurlNormal M (nodalScalar M ϕ) m) (nodalVec M u m) +
            elemScalarInner M m (nodalScalar M ϕ m) (f m) +
            elemBdryScalar M m (fun s j ↦ elemBdryTrace (nodalScalar M ϕ m) s j *
              (ifaceAvg M (nodalVec M u) (m, s) j ⬝ᵥ bdryTangent M (m, s) j))  := by rfl
/-- Element-wise linear functional representing the weak-curl discrete vorticity right-hand side. -/
noncomputable def vorticityElemForm (f : NodalScalarArray M) (uN : NodalVecArray M)
    (m : M.Elem) : (Fin (p + 1) → Fin (p + 1) → ℝ) →ₗ[ℝ] ℝ where
  toFun ϕm := elemVecInner M m (-discreteCurlNormal M (fun _ ↦ ϕm) m) (uN m) +
    elemScalarInner M m ϕm (f m) + elemBdryScalar M m (fun s j ↦ elemBdryTrace ϕm s j *
      (ifaceAvg M uN (m, s) j ⬝ᵥ bdryTangent M (m, s) j))
  map_add' ϕ₁ ϕ₂ := by
    have hc : (-discreteCurlNormal M (fun _ ↦ ϕ₁ + ϕ₂) m) =
        (-discreteCurlNormal M (fun _ ↦ ϕ₁) m) + (-discreteCurlNormal M (fun _ ↦ ϕ₂) m) := by
      ext i j k; simp only [Pi.neg_apply, Pi.add_apply, discreteCurlNormal_def, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]; ring
    rw [hc, elemVecInner_add_left, elemScalarInner_add_left, elemBdryScalar_trace_add]; ring
  map_smul' c ϕm := by
    have hc : (-discreteCurlNormal M (fun _ ↦ c • ϕm) m) =
        c • (-discreteCurlNormal M (fun _ ↦ ϕm) m) := by
      ext i j k
      have hs : ∀ (a : Fin (p + 1) → ℝ) (b : Fin (p + 1) → ℝ),
          (∑ l, a l * (c * b l)) = c * ∑ l, a l * b l := fun a b ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      simp only [Pi.neg_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, discreteCurlNormal_def,
        hs]; ring
    rw [hc, elemVecInner_smul_left, elemScalarInner_smul_left, elemBdryScalar_trace_smul,
      RingHom.id_apply]; ring
/-- Closed-form unique discrete absolute vorticity $\omega \in S$ via `rieszScalarNodal`. -/
noncomputable def discreteVorticity (f : NodalScalarArray M) (u : dgVectorSpace M) :
    dgScalarSpace M :=
  (dgScalarNodalEquiv M).symm (fun m ↦ elemRieszScalar M m (vorticityElemForm M f (nodalVec M u) m))
/-- For $p \ge 1$, `discreteVorticity M f u` satisfies `IsDiscreteVorticity M f u`. -/
theorem isDiscreteVorticity_discreteVorticity (hp : 1 ≤ p) (f : NodalScalarArray M)
    (u : dgVectorSpace M) : IsDiscreteVorticity M f u (discreteVorticity M f u) := fun m ϕ ↦ by
  rw [discreteVorticity, nodalScalar_dgScalarNodalEquiv_symm]
  exact elemScalarInner_elemRieszScalar M hp m (vorticityElemForm M f (nodalVec M u) m)
    (nodalScalar M ϕ m)
/-- **Existence and uniqueness of discrete absolute vorticity**: for $p \ge 1$, there exists a
unique $\omega \in S$ satisfying `IsDiscreteVorticity M f u ω`. -/
theorem existsUnique_isDiscreteVorticity (hp : 1 ≤ p) (f : NodalScalarArray M)
    (u : dgVectorSpace M) : ∃! ω : dgScalarSpace M, IsDiscreteVorticity M f u ω := by
  refine ⟨discreteVorticity M f u, isDiscreteVorticity_discreteVorticity M hp f u, fun ω hω ↦ ?_⟩
  refine dgScalar_eq_of_forall_globalScalarInner_eq hp M fun ϕ ↦ ?_
  simp only [globalScalarInner_def]; exact Finset.sum_congr rfl fun m _ ↦
    (hω m ϕ).trans (isDiscreteVorticity_discreteVorticity M hp f u m ϕ).symm

end RieszAndVorticity

section SemiDiscreteEvolution
variable {p : ℕ} (M : CurvilinearDGMesh p)

/-- Strong-form collocated DG-SEM instantaneous variational time-derivative relation on
$V \times S \times S$. -/
@[expose] def IsSemiDiscreteTimeDeriv (αFlux βFlux : IfaceScalarArray M) (f : NodalScalarArray M)
    (u : dgVectorSpace M) (h hb : dgScalarSpace M)
    (uDot : dgVectorSpace M) (hDot hbDot : dgScalarSpace M) : Prop :=
  let uN := nodalVec M u; let hN := nodalScalar M h; let hbN := nodalScalar M hb
  let bN := nodalBuoyancy hN hbN; let FN := nodalMassFlux uN hN
  let BN := nodalBuoyancyFlux uN hbN; let GN := nodalPotential uN hbN
  (∃ ω : dgScalarSpace M, IsDiscreteVorticity M f u ω ∧
    ∀ (m : M.Elem) (w : dgVectorSpace M),
      elemVecInner M m (nodalVec M w m) (nodalVec M uDot m) +
        elemVecInner M m (nodalVec M w m) (fun i j ↦
          nodalScalar M ω m i j • crossProduct (nodalSurfNormal M m i j) (uN m i j) +
            discreteGrad M GN m i j + (1 / 4 : ℝ) • (bN m i j • discreteGrad M hN m i j +
              discreteGrad M hbN m i j - hN m i j • discreteGrad M bN m i j)) +
        elemBdryScalar M m (fun s j ↦
          (elemBdryTrace (nodalVec M w m) s j ⬝ᵥ bdryConormal M (m, s) j) *
            ((1 / 2 : ℝ) * numFluxBuoyancy M βFlux bN (m, s) j *
              (ifaceAvg M hN (m, s) j - elemBdryTrace (hN m) s j) +
              (numFluxG M αFlux GN FN (m, s) j - elemBdryTrace (GN m) s j))) = 0) ∧
  (∀ (m : M.Elem) (ϕ : dgScalarSpace M),
    elemScalarInner M m (nodalScalar M ϕ m) (nodalScalar M hDot m) +
      elemScalarInner M m (nodalScalar M ϕ m) (discreteDiv M FN m) +
      elemBdryScalar M m (fun s j ↦ elemBdryTrace (nodalScalar M ϕ m) s j *
        ((numFluxF M FN (m, s) j - elemBdryTrace (FN m) s j) ⬝ᵥ bdryConormal M (m, s) j)) = 0) ∧
  (∀ (m : M.Elem) (ψ : dgScalarSpace M),
    elemScalarInner M m (nodalScalar M ψ m) (nodalScalar M hbDot m) +
      elemScalarInner M m (nodalScalar M ψ m) (fun i j ↦
        (1 / 2 : ℝ) * (bN m i j * discreteDiv M FN m i j +
          (FN m i j ⬝ᵥ discreteGrad M bN m i j) + discreteDiv M BN m i j)) +
      elemBdryScalar M m (fun s j ↦ elemBdryTrace (nodalScalar M ψ m) s j *
        ((numFluxB M βFlux bN FN (m, s) j - elemBdryTrace (BN m) s j) ⬝ᵥ
          bdryConormal M (m, s) j)) = 0)
/-- Element-wise linear functional for the DG-SEM momentum variational right-hand side. -/
noncomputable def velocityElemForm (αFlux βFlux : IfaceScalarArray M)
    (ωN : NodalScalarArray M) (uN : NodalVecArray M) (hN hbN : NodalScalarArray M)
    (m : M.Elem) : (Fin (p + 1) → Fin (p + 1) → (Fin 3 → ℝ)) →ₗ[ℝ] ℝ :=
  let bN := nodalBuoyancy hN hbN; let FN := nodalMassFlux uN hN; let GN := nodalPotential uN hbN
  { toFun := fun wm ↦ -(elemVecInner M m wm (fun i j ↦
      ωN m i j • crossProduct (nodalSurfNormal M m i j) (uN m i j) + discreteGrad M GN m i j +
        (1 / 4 : ℝ) • (bN m i j • discreteGrad M hN m i j +
          discreteGrad M hbN m i j - hN m i j • discreteGrad M bN m i j)) +
      elemBdryScalar M m (fun s j ↦
        (elemBdryTrace wm s j ⬝ᵥ bdryConormal M (m, s) j) *
          ((1 / 2 : ℝ) * numFluxBuoyancy M βFlux bN (m, s) j *
            (ifaceAvg M hN (m, s) j - elemBdryTrace (hN m) s j) +
            (numFluxG M αFlux GN FN (m, s) j - elemBdryTrace (GN m) s j))))
    map_add' := fun w₁ w₂ ↦ by
      rw [elemVecInner_add_left]
      simp only [elemBdryScalar_def, elemBdryTrace_eq, Pi.add_apply, add_dotProduct, add_mul,
        mul_add, Finset.sum_add_distrib]; ring
    map_smul' := fun a wm ↦ by
      have hb : ∀ c : Fin 4 → Fin (p + 1) → ℝ,
          elemBdryScalar M m (fun s j ↦
            (elemBdryTrace (a • wm) s j ⬝ᵥ bdryConormal M (m, s) j) * c s j) =
          a * elemBdryScalar M m (fun s j ↦
            (elemBdryTrace wm s j ⬝ᵥ bdryConormal M (m, s) j) * c s j) := fun c ↦ by
        simp only [elemBdryScalar_def, elemBdryTrace_eq, Pi.smul_apply, smul_dotProduct,
          smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [elemVecInner_smul_left, hb, RingHom.id_apply]; ring }
/-- Element-wise linear functional for the DG-SEM depth variational right-hand side. -/
noncomputable def depthElemForm (uN : NodalVecArray M) (hN : NodalScalarArray M)
    (m : M.Elem) : (Fin (p + 1) → Fin (p + 1) → ℝ) →ₗ[ℝ] ℝ :=
  let FN := nodalMassFlux uN hN
  { toFun := fun ϕm ↦ -(elemScalarInner M m ϕm (discreteDiv M FN m) +
      elemBdryScalar M m (fun s j ↦ elemBdryTrace ϕm s j *
        ((numFluxF M FN (m, s) j - elemBdryTrace (FN m) s j) ⬝ᵥ bdryConormal M (m, s) j)))
    map_add' := fun _ _ ↦ by rw [elemScalarInner_add_left, elemBdryScalar_trace_add]; ring
    map_smul' := fun _ _ ↦ by
      rw [elemScalarInner_smul_left, elemBdryScalar_trace_smul, RingHom.id_apply]; ring }
/-- Element-wise linear functional for the DG-SEM mass-weighted buoyancy right-hand side. -/
noncomputable def buoyancyElemForm (βFlux : IfaceScalarArray M) (uN : NodalVecArray M)
    (hN hbN : NodalScalarArray M) (m : M.Elem) : (Fin (p + 1) → Fin (p + 1) → ℝ) →ₗ[ℝ] ℝ :=
  let bN := nodalBuoyancy hN hbN; let FN := nodalMassFlux uN hN; let BN := nodalBuoyancyFlux uN hbN
  { toFun := fun ψm ↦ -(elemScalarInner M m ψm (fun i j ↦
      (1 / 2 : ℝ) * (bN m i j * discreteDiv M FN m i j +
        (FN m i j ⬝ᵥ discreteGrad M bN m i j) + discreteDiv M BN m i j)) +
      elemBdryScalar M m (fun s j ↦ elemBdryTrace ψm s j *
        ((numFluxB M βFlux bN FN (m, s) j - elemBdryTrace (BN m) s j) ⬝ᵥ
          bdryConormal M (m, s) j)))
    map_add' := fun _ _ ↦ by rw [elemScalarInner_add_left, elemBdryScalar_trace_add]; ring
    map_smul' := fun _ _ ↦ by
      rw [elemScalarInner_smul_left, elemBdryScalar_trace_smul, RingHom.id_apply]; ring }
/-- Explicit Riesz velocity evolution operator $\mathbf{u}_t \in V$. -/
noncomputable def dgVelocityRHS (αFlux βFlux : IfaceScalarArray M) (f : NodalScalarArray M)
    (u : dgVectorSpace M) (h hb : dgScalarSpace M) : dgVectorSpace M :=
  (dgVectorNodalEquiv M).symm (rieszVecTangent M (velocityElemForm M αFlux βFlux
    (fun m ↦ elemRieszScalar M m (vorticityElemForm M f (nodalVec M u) m))
    (nodalVec M u) (nodalScalar M h) (nodalScalar M hb)))
/-- Explicit Riesz depth evolution operator $h_t \in S$. -/
noncomputable def dgDepthRHS (u : dgVectorSpace M) (h : dgScalarSpace M) : dgScalarSpace M :=
  (dgScalarNodalEquiv M).symm
    (fun m ↦ elemRieszScalar M m (depthElemForm M (nodalVec M u) (nodalScalar M h) m))
/-- Explicit Riesz mass-weighted buoyancy evolution operator $(hb)_t \in S$. -/
noncomputable def dgBuoyancyRHS (βFlux : IfaceScalarArray M) (u : dgVectorSpace M)
    (h hb : dgScalarSpace M) : dgScalarSpace M :=
  (dgScalarNodalEquiv M).symm (fun m ↦ elemRieszScalar M m
    (buoyancyElemForm M βFlux (nodalVec M u) (nodalScalar M h) (nodalScalar M hb) m))
/-- For $p \ge 1$, `(dgVelocityRHS, dgDepthRHS, dgBuoyancyRHS)` satisfies `IsSemiDiscreteTimeDeriv`.
-/
theorem isSemiDiscreteTimeDeriv_dgRHS (hp : 1 ≤ p) (αFlux βFlux : IfaceScalarArray M)
    (f : NodalScalarArray M) (u : dgVectorSpace M) (h hb : dgScalarSpace M) :
    IsSemiDiscreteTimeDeriv M αFlux βFlux f u h hb (dgVelocityRHS M αFlux βFlux f u h hb)
      (dgDepthRHS M u h) (dgBuoyancyRHS M βFlux u h hb) := by
  refine ⟨⟨discreteVorticity M f u, isDiscreteVorticity_discreteVorticity M hp f u, fun m w ↦ ?_⟩,
    fun m ϕ ↦ ?_, fun m ψ ↦ ?_⟩
  · have hu := elemVecInner_rieszVecTangent M hp (velocityElemForm M αFlux βFlux
      (fun m' ↦ elemRieszScalar M m' (vorticityElemForm M f (nodalVec M u) m'))
      (nodalVec M u) (nodalScalar M h) (nodalScalar M hb)) m w
    rw [dgVelocityRHS, nodalVec_dgVectorNodalEquiv_symm, hu, discreteVorticity,
      nodalScalar_dgScalarNodalEquiv_symm]
    dsimp only [velocityElemForm, LinearMap.coe_mk, AddHom.coe_mk]; ring
  · have hh := elemScalarInner_elemRieszScalar M hp m
      (depthElemForm M (nodalVec M u) (nodalScalar M h) m) (nodalScalar M ϕ m)
    rw [dgDepthRHS, nodalScalar_dgScalarNodalEquiv_symm, hh]
    dsimp only [depthElemForm, LinearMap.coe_mk, AddHom.coe_mk]; ring
  · have hhb := elemScalarInner_elemRieszScalar M hp m
      (buoyancyElemForm M βFlux (nodalVec M u) (nodalScalar M h) (nodalScalar M hb) m)
      (nodalScalar M ψ m)
    rw [dgBuoyancyRHS, nodalScalar_dgScalarNodalEquiv_symm, hhb]
    dsimp only [buoyancyElemForm, LinearMap.coe_mk, AddHom.coe_mk]; ring
/-- Any `(uDot, hDot, hbDot)` satisfying `IsSemiDiscreteTimeDeriv` equals the Riesz RHS triple. -/
theorem eq_dgRHS_of_isSemiDiscreteTimeDeriv (hp : 1 ≤ p)
    {αFlux βFlux : IfaceScalarArray M} {f : NodalScalarArray M} {u : dgVectorSpace M}
    {h hb : dgScalarSpace M} {uDot : dgVectorSpace M} {hDot hbDot : dgScalarSpace M}
    (hderiv : IsSemiDiscreteTimeDeriv M αFlux βFlux f u h hb uDot hDot hbDot) :
    uDot = dgVelocityRHS M αFlux βFlux f u h hb ∧
      hDot = dgDepthRHS M u h ∧ hbDot = dgBuoyancyRHS M βFlux u h hb := by
  have hRHS := isSemiDiscreteTimeDeriv_dgRHS M hp αFlux βFlux f u h hb
  rcases hderiv with ⟨⟨ω₁, hω₁, hu₁⟩, hh₁, hhb₁⟩; rcases hRHS with ⟨⟨ω₂, hω₂, hu₂⟩, hh₂, hhb₂⟩
  have hω_eq : ω₁ = ω₂ := (existsUnique_isDiscreteVorticity M hp f u).unique hω₁ hω₂; subst hω_eq
  refine ⟨dgVector_eq_of_forall_globalVecInner_eq hp M fun w ↦ ?_,
    dgScalar_eq_of_forall_globalScalarInner_eq hp M fun ϕ ↦ ?_,
    dgScalar_eq_of_forall_globalScalarInner_eq hp M fun ψ ↦ ?_⟩
  · simp only [globalVecInner_def]
    exact Finset.sum_congr rfl fun m _ ↦ by linarith [hu₁ m w, hu₂ m w]
  · simp only [globalScalarInner_def]
    exact Finset.sum_congr rfl fun m _ ↦ by linarith [hh₁ m ϕ, hh₂ m ϕ]
  · simp only [globalScalarInner_def]
    exact Finset.sum_congr rfl fun m _ ↦ by linarith [hhb₁ m ψ, hhb₂ m ψ]
/-- **Existence and uniqueness of semi-discrete DG-SEM time derivatives**: for $p \ge 1$ and any
state $(u, h, hb) \in V \times S \times S$ and interface parameters $\alpha, \beta$ (including
state-dependent `upwindBeta`), there exists a unique `(uDot, hDot, hbDot) ∈ V × S × S` satisfying
`IsSemiDiscreteTimeDeriv`. -/
theorem existsUnique_isSemiDiscreteTimeDeriv (hp : 1 ≤ p) (αFlux βFlux : IfaceScalarArray M)
    (f : NodalScalarArray M) (u : dgVectorSpace M) (h hb : dgScalarSpace M) :
    ∃! d : dgVectorSpace M × dgScalarSpace M × dgScalarSpace M,
      IsSemiDiscreteTimeDeriv M αFlux βFlux f u h hb d.1 d.2.1 d.2.2 := by
  refine ⟨(dgVelocityRHS M αFlux βFlux f u h hb, dgDepthRHS M u h, dgBuoyancyRHS M βFlux u h hb),
    isSemiDiscreteTimeDeriv_dgRHS M hp αFlux βFlux f u h hb, fun ⟨_, _, _⟩ hd ↦ ?_⟩
  obtain ⟨rfl, rfl, rfl⟩ := eq_dgRHS_of_isSemiDiscreteTimeDeriv M hp hd; rfl

end SemiDiscreteEvolution

/-- Classical semi-discrete DG-SEM trajectory solution predicate on a time domain $J \subseteq
\mathbb{R}$, requiring strictly positive nodal fluid depth and nodal time derivatives in
$V \times S \times S$ satisfying `IsSemiDiscreteTimeDeriv` at every $t \in J$. -/
@[expose] def IsSemiDiscreteTRSWSolution {p : ℕ} (M : CurvilinearDGMesh p)
    (αFlux βFlux : ℝ → IfaceScalarArray M) (f : ℝ → NodalScalarArray M)
    (J : Set ℝ) (u : ℝ → dgVectorSpace M) (h hb : ℝ → dgScalarSpace M) : Prop :=
  ∀ t ∈ J, (∀ m i j, 0 < nodalScalar M (h t) m i j) ∧
    ∃ (uDot : dgVectorSpace M) (hDot hbDot : dgScalarSpace M),
      (∀ m i j, HasDerivAt (fun s ↦ nodalVec M (u s) m i j) (nodalVec M uDot m i j) t) ∧
      (∀ m i j, HasDerivAt (fun s ↦ nodalScalar M (h s) m i j) (nodalScalar M hDot m i j) t) ∧
      (∀ m i j, HasDerivAt (fun s ↦ nodalScalar M (hb s) m i j) (nodalScalar M hbDot m i j) t) ∧
      IsSemiDiscreteTimeDeriv M (αFlux t) (βFlux t) (f t) (u t) (h t) (hb t) uDot hDot hbDot
/-- Definitional characterization of `IsSemiDiscreteTRSWSolution`. -/
@[simp, grind =] theorem isSemiDiscreteTRSWSolution_iff {p : ℕ} (M : CurvilinearDGMesh p)
    (αFlux βFlux : ℝ → IfaceScalarArray M) (f : ℝ → NodalScalarArray M)
    (J : Set ℝ) (u : ℝ → dgVectorSpace M) (h hb : ℝ → dgScalarSpace M) :
    IsSemiDiscreteTRSWSolution M αFlux βFlux f J u h hb ↔
      ∀ t ∈ J, (∀ m i j, 0 < nodalScalar M (h t) m i j) ∧
        ∃ (uDot : dgVectorSpace M) (hDot hbDot : dgScalarSpace M),
          (∀ m i j, HasDerivAt (fun s ↦ nodalVec M (u s) m i j) (nodalVec M uDot m i j) t) ∧
          (∀ m i j, HasDerivAt (fun s ↦ nodalScalar M (h s) m i j) (nodalScalar M hDot m i j) t) ∧
          (∀ m i j, HasDerivAt (fun s ↦ nodalScalar M (hb s) m i j) (nodalScalar M hbDot m i j) t) ∧
          IsSemiDiscreteTimeDeriv M (αFlux t) (βFlux t) (f t) (u t) (h t) (hb t)
            uDot hDot hbDot  := by rfl

section AutonomousExistence
variable {p : ℕ} (M : CurvilinearDGMesh p)

private abbrev NodalStateSpace := NodalVecArray M × NodalScalarArray M × NodalScalarArray M

private noncomputable def projStateVec (m : M.Elem) (i j : Fin (p + 1)) :
    NodalStateSpace M →L[ℝ] (Fin 3 → ℝ) :=
  (ContinuousLinearMap.proj (R := ℝ) (ι := Fin (p + 1)) (φ := fun _ ↦ Fin 3 → ℝ) j).comp
    ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin (p + 1))
      (φ := fun _ ↦ Fin (p + 1) → (Fin 3 → ℝ)) i).comp
      ((ContinuousLinearMap.proj (R := ℝ) (ι := M.Elem)
        (φ := fun _ ↦ Fin (p + 1) → Fin (p + 1) → (Fin 3 → ℝ)) m).comp
        (ContinuousLinearMap.fst ℝ (NodalVecArray M) (NodalScalarArray M × NodalScalarArray M))))
private noncomputable def projScalArr (m : M.Elem) (i j : Fin (p + 1)) :
    NodalScalarArray M →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (ι := Fin (p + 1)) (φ := fun _ ↦ ℝ) j).comp
    ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin (p + 1))
      (φ := fun _ ↦ Fin (p + 1) → ℝ) i).comp (ContinuousLinearMap.proj (R := ℝ) (ι := M.Elem)
        (φ := fun _ ↦ Fin (p + 1) → Fin (p + 1) → ℝ) m))
private noncomputable def projStateH (m : M.Elem) (i j : Fin (p + 1)) :
    NodalStateSpace M →L[ℝ] ℝ :=
  (projScalArr M m i j).comp ((ContinuousLinearMap.fst ℝ (NodalScalarArray M) _).comp
    (ContinuousLinearMap.snd ℝ (NodalVecArray M) _))
private noncomputable def projStateHb (m : M.Elem) (i j : Fin (p + 1)) :
    NodalStateSpace M →L[ℝ] ℝ :=
  (projScalArr M m i j).comp ((ContinuousLinearMap.snd ℝ (NodalScalarArray M) _).comp
    (ContinuousLinearMap.snd ℝ (NodalVecArray M) _))
private def posDepthSet : Set (NodalStateSpace M) := {q | ∀ m i j, 0 < q.2.1 m i j}
private theorem isOpen_posDepthSet : IsOpen (posDepthSet M) := by
  have heq : posDepthSet M = ⋂ m, ⋂ i, ⋂ j, {q : NodalStateSpace M | 0 < projStateH M m i j q} := by
    ext q; simp [posDepthSet, projStateH, projScalArr]
  rw [heq]; exact isOpen_iInter_of_finite fun m ↦ isOpen_iInter_of_finite fun i ↦
    isOpen_iInter_of_finite fun j ↦ isOpen_lt continuous_const (projStateH M m i j).continuous
private noncomputable def nodalODEVectorField (α₀ β₀ : IfaceScalarArray M)
    (f₀ : NodalScalarArray M) (q : NodalStateSpace M) : NodalStateSpace M :=
  ((rieszVecTangent M (velocityElemForm M α₀ β₀
      (fun m ↦ elemRieszScalar M m (vorticityElemForm M f₀ q.1 m)) q.1 q.2.1 q.2.2)).1,
    fun m ↦ elemRieszScalar M m (depthElemForm M q.1 q.2.1 m),
    fun m ↦ elemRieszScalar M m (buoyancyElemForm M β₀ q.1 q.2.1 q.2.2 m))
private theorem contDiffOn_ifaceAvg_scalar {g : NodalStateSpace M → NodalScalarArray M}
    {U : Set (NodalStateSpace M)} (hg : ∀ m i j, ContDiffOn ℝ 1 (fun q ↦ g q m i j) U)
    (e : M.Elem × Fin 4) (j : Fin (p + 1)) : ContDiffOn ℝ 1 (fun q ↦ ifaceAvg M (g q) e j) U := by
  simp only [ifaceAvg_def, avg_def, plusTrace_def, minusTrace_def, bdryTrace_eq, smul_eq_mul]
  cases M.isPlusSide e <;> exact contDiffOn_const.mul ((hg _ _ _).add (hg _ _ _))
private theorem contDiffOn_ifaceJump_scalar {g : NodalStateSpace M → NodalScalarArray M}
    {U : Set (NodalStateSpace M)} (hg : ∀ m i j, ContDiffOn ℝ 1 (fun q ↦ g q m i j) U)
    (e : M.Elem × Fin 4) (j : Fin (p + 1)) : ContDiffOn ℝ 1 (fun q ↦ ifaceJump M (g q) e j) U := by
  simp only [ifaceJump_def, jump_def, plusTrace_def, minusTrace_def, bdryTrace_eq]
  cases M.isPlusSide e <;> exact (hg _ _ _).sub (hg _ _ _)
private theorem contDiffOn_ifaceAvg_vec {g : NodalStateSpace M → NodalVecArray M}
    {U : Set (NodalStateSpace M)} (hg : ∀ m i j k, ContDiffOn ℝ 1 (fun q ↦ g q m i j k) U)
    (e : M.Elem × Fin 4) (j : Fin (p + 1)) (k : Fin 3) :
    ContDiffOn ℝ 1 (fun q ↦ ifaceAvg M (g q) e j k) U := by
  simp only [ifaceAvg_def, avg_def, plusTrace_def, minusTrace_def, bdryTrace_eq, Pi.smul_apply,
    Pi.add_apply, smul_eq_mul]
  cases M.isPlusSide e <;> exact contDiffOn_const.mul ((hg _ _ _ k).add (hg _ _ _ k))
private theorem contDiffOn_ifaceJump_vec {g : NodalStateSpace M → NodalVecArray M}
    {U : Set (NodalStateSpace M)} (hg : ∀ m i j k, ContDiffOn ℝ 1 (fun q ↦ g q m i j k) U)
    (e : M.Elem × Fin 4) (j : Fin (p + 1)) (k : Fin 3) :
    ContDiffOn ℝ 1 (fun q ↦ ifaceJump M (g q) e j k) U := by
  simp only [ifaceJump_def, jump_def, plusTrace_def, minusTrace_def, bdryTrace_eq, Pi.sub_apply]
  cases M.isPlusSide e <;> exact (hg _ _ _ k).sub (hg _ _ _ k)
private theorem contDiffOn_discreteDiv {g : NodalStateSpace M → NodalVecArray M}
    {U : Set (NodalStateSpace M)} (hg : ∀ m i j k, ContDiffOn ℝ 1 (fun q ↦ g q m i j k) U)
    (m : M.Elem) (i j : Fin (p + 1)) : ContDiffOn ℝ 1 (fun q ↦ discreteDiv M (g q) m i j) U := by
  simp only [discreteDiv_def, contraComp1_eq, contraComp2_eq, dotProduct]
  exact contDiffOn_const.mul ((ContDiffOn.sum fun r _ ↦ contDiffOn_const.mul
    (contDiffOn_const.mul (ContDiffOn.sum fun k _ ↦ (hg m r j k).mul contDiffOn_const))).add
    (ContDiffOn.sum fun l _ ↦ contDiffOn_const.mul
      (contDiffOn_const.mul (ContDiffOn.sum fun k _ ↦ (hg m i l k).mul contDiffOn_const))))
private theorem contDiffOn_discreteGrad {g : NodalStateSpace M → NodalScalarArray M}
    {U : Set (NodalStateSpace M)} (hg : ∀ m i j, ContDiffOn ℝ 1 (fun q ↦ g q m i j) U)
    (m : M.Elem) (i j : Fin (p + 1)) (k : Fin 3) :
    ContDiffOn ℝ 1 (fun q ↦ discreteGrad M (g q) m i j k) U := by
  simp only [discreteGrad_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact ((ContDiffOn.sum fun r _ ↦ contDiffOn_const.mul (hg m r j)).mul contDiffOn_const).add
    ((ContDiffOn.sum fun l _ ↦ contDiffOn_const.mul (hg m i l)).mul contDiffOn_const)
private theorem contDiffOn_nodalODEVectorField (α₀ β₀ : IfaceScalarArray M)
    (f₀ : NodalScalarArray M) :
    ContDiffOn ℝ 1 (nodalODEVectorField M α₀ β₀ f₀) (posDepthSet M) := by
  let U := posDepthSet M
  have hu : ∀ m i j k, ContDiffOn ℝ 1 (fun q : NodalStateSpace M ↦ q.1 m i j k) U := fun m i j k ↦
    ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) k).comp
      (projStateVec M m i j)).contDiff.contDiffOn
  have hh : ∀ m i j, ContDiffOn ℝ 1 (fun q : NodalStateSpace M ↦ q.2.1 m i j) U :=
    fun m i j ↦ (projStateH M m i j).contDiff.contDiffOn
  have hhb : ∀ m i j, ContDiffOn ℝ 1 (fun q : NodalStateSpace M ↦ q.2.2 m i j) U :=
    fun m i j ↦ (projStateHb M m i j).contDiff.contDiffOn
  have hb : ∀ m i j, ContDiffOn ℝ 1 (fun q : NodalStateSpace M ↦ nodalBuoyancy q.2.1 q.2.2 m i j)
      U := fun m i j ↦ (hhb m i j).div (hh m i j) fun q hq ↦ (hq m i j).ne'
  have hF : ∀ m i j k, ContDiffOn ℝ 1 (fun q : NodalStateSpace M ↦ nodalMassFlux q.1 q.2.1 m i j k)
      U := fun m i j k ↦ (hh m i j).mul (hu m i j k)
  have hB : ∀ m i j k,
      ContDiffOn ℝ 1 (fun q : NodalStateSpace M ↦ nodalBuoyancyFlux q.1 q.2.2 m i j k) U :=
    fun m i j k ↦ (hhb m i j).mul (hu m i j k)
  have hG : ∀ m i j, ContDiffOn ℝ 1 (fun q : NodalStateSpace M ↦ nodalPotential q.1 q.2.2 m i j)
      U := fun m i j ↦ by
    simp only [nodalPotential_def, dotProduct]
    exact (contDiffOn_const.mul (ContDiffOn.sum fun k _ ↦ (hu m i j k).mul (hu m i j k))).add
      (contDiffOn_const.mul (hhb m i j))
  have hω : ∀ m i j, ContDiffOn ℝ 1
      (fun q : NodalStateSpace M ↦ elemRieszScalar M m (vorticityElemForm M f₀ q.1 m) i j) U :=
    fun m i j ↦ by
      dsimp only [elemRieszScalar, vorticityElemForm]
      simp only [rieszScalarNodal_eq, LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_same,
        LinearMap.coe_mk, AddHom.coe_mk, elemVecInner_def, elemBdryScalar_def, dotProduct]
      exact contDiffOn_const.mul (((ContDiffOn.sum fun i' _ ↦ ContDiffOn.sum fun j' _ ↦
        contDiffOn_const.mul (ContDiffOn.sum fun k _ ↦ contDiffOn_const.mul (hu m i' j' k))).add
        contDiffOn_const).add (ContDiffOn.sum fun s _ ↦ ContDiffOn.sum fun j' _ ↦
        contDiffOn_const.mul (contDiffOn_const.mul (ContDiffOn.sum fun k _ ↦
          (contDiffOn_ifaceAvg_vec M hu (m, s) j' k).mul contDiffOn_const))))
  have hrawV : ∀ m i j k, ContDiffOn ℝ 1 (fun q : NodalStateSpace M ↦ elemRieszVecRaw M m
      (velocityElemForm M α₀ β₀ (fun m' ↦ elemRieszScalar M m' (vorticityElemForm M f₀ q.1 m'))
        q.1 q.2.1 q.2.2 m) i j k) U := fun m i j k ↦ by
    dsimp only [elemRieszVecRaw, velocityElemForm]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, elemVecInner_def, elemBdryScalar_def,
      numFluxBuoyancy_def, numFluxG_def]
    refine contDiffOn_const.mul (((ContDiffOn.sum fun i' _ ↦ ContDiffOn.sum fun j' _ ↦
      contDiffOn_const.mul ?_).add (ContDiffOn.sum fun s _ ↦ ContDiffOn.sum fun j' _ ↦
      contDiffOn_const.mul ?_)).neg)
    · simp only [dotProduct, cross_apply, Fin.sum_univ_three, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul]
      refine ContDiffOn.add (ContDiffOn.add ?_ ?_) ?_ <;>
        exact contDiffOn_const.mul ((((hω m i' j').mul ((contDiffOn_const.mul (hu m i' j' _)).sub
          (contDiffOn_const.mul (hu m i' j' _)))).add
          (contDiffOn_discreteGrad M hG m i' j' _)).add
          (contDiffOn_const.mul ((((hb m i' j').mul (contDiffOn_discreteGrad M hh m i' j' _)).add
            (contDiffOn_discreteGrad M hhb m i' j' _)).sub
            ((hh m i' j').mul (contDiffOn_discreteGrad M hb m i' j' _)))))
    · simp only [dotProduct, elemBdryTrace_eq]
      exact contDiffOn_const.mul (((contDiffOn_const.mul
        ((contDiffOn_ifaceAvg_scalar M hb (m, s) j').add
          (contDiffOn_const.mul (contDiffOn_ifaceJump_scalar M hb (m, s) j')))).mul
        ((contDiffOn_ifaceAvg_scalar M hh (m, s) j').sub (hh m _ _))).add
        (((contDiffOn_ifaceAvg_scalar M hG (m, s) j').add (contDiffOn_const.mul
          (ContDiffOn.sum fun r _ ↦ (contDiffOn_ifaceJump_vec M hF (m, s) j' r).mul
            contDiffOn_const))).sub (hG m _ _)))
  have huDot : ContDiffOn ℝ 1 (fun q : NodalStateSpace M ↦ (nodalODEVectorField M α₀ β₀ f₀ q).1)
      U := by
    rw [contDiffOn_pi]; intro m; rw [contDiffOn_pi]; intro i; rw [contDiffOn_pi]; intro j
    rw [contDiffOn_pi]; intro k
    simp only [nodalODEVectorField, rieszVecTangent, nodalTangentProj, dotProduct, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    exact (hrawV m i j k).sub
      ((ContDiffOn.sum fun r _ ↦ (hrawV m i j r).mul contDiffOn_const).mul contDiffOn_const)
  have hhDot : ContDiffOn ℝ 1 (fun q : NodalStateSpace M ↦ (nodalODEVectorField M α₀ β₀ f₀ q).2.1)
      U := by
    rw [contDiffOn_pi]; intro m; rw [contDiffOn_pi]; intro i; rw [contDiffOn_pi]; intro j
    dsimp only [nodalODEVectorField, elemRieszScalar, depthElemForm]
    simp only [rieszScalarNodal_eq, LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_same,
      LinearMap.coe_mk, AddHom.coe_mk, elemScalarInner_def, elemBdryScalar_def, numFluxF_def,
      elemBdryTrace_eq, dotProduct, Pi.sub_apply]
    exact contDiffOn_const.mul (((ContDiffOn.sum fun i' _ ↦ ContDiffOn.sum fun j' _ ↦
      contDiffOn_const.mul (contDiffOn_const.mul (contDiffOn_discreteDiv M hF m i' j'))).add
      (ContDiffOn.sum fun s _ ↦ ContDiffOn.sum fun j' _ ↦ contDiffOn_const.mul
        (contDiffOn_const.mul (ContDiffOn.sum fun r _ ↦
          ((contDiffOn_ifaceAvg_vec M hF (m, s) j' r).sub (hF m _ _ r)).mul
            contDiffOn_const)))).neg)
  have hhbDot : ContDiffOn ℝ 1 (fun q : NodalStateSpace M ↦ (nodalODEVectorField M α₀ β₀ f₀ q).2.2)
      U := by
    rw [contDiffOn_pi]; intro m; rw [contDiffOn_pi]; intro i; rw [contDiffOn_pi]; intro j
    dsimp only [nodalODEVectorField, elemRieszScalar, buoyancyElemForm]
    simp only [rieszScalarNodal_eq, LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_same,
      LinearMap.coe_mk, AddHom.coe_mk, elemScalarInner_def, elemBdryScalar_def, numFluxB_def,
      numFluxBuoyancy_def, elemBdryTrace_eq, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    refine contDiffOn_const.mul (((ContDiffOn.sum fun i' _ ↦ ContDiffOn.sum fun j' _ ↦
      contDiffOn_const.mul (contDiffOn_const.mul (contDiffOn_const.mul ?_))).add
      (ContDiffOn.sum fun s _ ↦ ContDiffOn.sum fun j' _ ↦ contDiffOn_const.mul
        (contDiffOn_const.mul ?_))).neg)
    · exact (((hb m i' j').mul (contDiffOn_discreteDiv M hF m i' j')).add
        (ContDiffOn.sum fun r _ ↦ (hF m i' j' r).mul
          (contDiffOn_discreteGrad M hb m i' j' r))).add (contDiffOn_discreteDiv M hB m i' j')
    · exact ContDiffOn.sum fun r _ ↦ (((((contDiffOn_ifaceAvg_scalar M hb (m, s) j').add
        (contDiffOn_const.mul (contDiffOn_ifaceJump_scalar M hb (m, s) j'))).mul
        (contDiffOn_ifaceAvg_vec M hF (m, s) j' r)).sub (hB m _ _ r)).mul contDiffOn_const)
  exact huDot.prodMk (hhDot.prodMk hhbDot)

private theorem eq_zero_on_ordConnected_of_hasDerivAt_zero {J : Set ℝ} (hJ_ord : J.OrdConnected)
    (h0J : (0 : ℝ) ∈ J) (φ : ℝ → ℝ) (hφ0 : φ 0 = 0)
    (hderiv : ∀ s ∈ J, HasDerivAt φ 0 s) {t : ℝ} (ht : t ∈ J) : φ t = 0 := by
  have hstep : ∀ {a b : ℝ}, a < b → Set.Icc a b ⊆ J → φ b = φ a := fun {a b} hab hsub ↦ by
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope φ hab
      (fun s hs ↦ (hderiv s (hsub hs)).continuousAt.continuousWithinAt)
      (fun s hs ↦
        (hderiv s (hsub (Set.Ioo_subset_Icc_self hs))).differentiableAt.differentiableWithinAt)
    rw [(hderiv c (hsub (Set.Ioo_subset_Icc_self hc))).deriv] at hslope
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr hab.ne'))
  rcases lt_trichotomy 0 t with ht_pos | rfl | ht_neg
  · exact (hstep ht_pos (hJ_ord.out h0J ht)).trans hφ0
  · exact hφ0
  · exact (hstep ht_neg (hJ_ord.out ht h0J)).symm.trans hφ0

/-- **Local $C^1$ autonomous ODE existence for the semi-discrete DG-SEM system**: for $p \ge 1$,
fixed interface parameters $\alpha_0, \beta_0$ (including the conservative choice $\alpha = \beta
= 0$), time-independent Coriolis parameter $f_0$,
and arbitrary initial data $(u_0, h_0, (hb)_0) \in V \times S \times S$ with strictly positive
nodal depth, there exist an open interval $J \ni 0$ and a trajectory $(u, h, hb)$ starting at
$(u_0, h_0, (hb)_0)$ that satisfies `IsSemiDiscreteTRSWSolution` on $J$. -/
theorem exists_local_semiDiscreteTRSWSolution (hp : 1 ≤ p)
    (α₀ β₀ : IfaceScalarArray M) (f₀ : NodalScalarArray M)
    (u₀ : dgVectorSpace M) (h₀ hb₀ : dgScalarSpace M)
    (hh₀ : ∀ m i j, 0 < nodalScalar M h₀ m i j) :
    ∃ (J : Set ℝ) (u : ℝ → dgVectorSpace M) (h hb : ℝ → dgScalarSpace M),
      IsOpen J ∧ J.OrdConnected ∧ (0 : ℝ) ∈ J ∧ u 0 = u₀ ∧ h 0 = h₀ ∧ hb 0 = hb₀ ∧
      IsSemiDiscreteTRSWSolution M (fun _ ↦ α₀) (fun _ ↦ β₀) (fun _ ↦ f₀) J u h hb := by
  obtain ⟨J, γ, hJ_open, hJ_ord, h0J, hγ0, hγ_sol, -, -, -⟩ :=
    ODE.exists_maximalSolutionOn_open (isOpen_posDepthSet M)
      (contDiffOn_nodalODEVectorField M α₀ β₀ f₀)
      (show (nodalVec M u₀, nodalScalar M h₀, nodalScalar M hb₀) ∈ posDepthSet M from hh₀)
  have hγ_u : ∀ (t : ℝ) (_ : t ∈ J) (m : M.Elem) (i j : Fin (p + 1)),
      HasDerivAt (fun s ↦ (γ s).1 m i j) ((nodalODEVectorField M α₀ β₀ f₀ (γ t)).1 m i j) t :=
    fun t ht m i j ↦ (projStateVec M m i j).hasFDerivAt.comp_hasDerivAt t (hγ_sol t ht).2
  have hγ_h : ∀ (t : ℝ) (_ : t ∈ J) (m : M.Elem) (i j : Fin (p + 1)),
      HasDerivAt (fun s ↦ (γ s).2.1 m i j) ((nodalODEVectorField M α₀ β₀ f₀ (γ t)).2.1 m i j) t :=
    fun t ht m i j ↦ (projStateH M m i j).hasFDerivAt.comp_hasDerivAt t (hγ_sol t ht).2
  have hγ_hb : ∀ (t : ℝ) (_ : t ∈ J) (m : M.Elem) (i j : Fin (p + 1)),
      HasDerivAt (fun s ↦ (γ s).2.2 m i j) ((nodalODEVectorField M α₀ β₀ f₀ (γ t)).2.2 m i j) t :=
    fun t ht m i j ↦ (projStateHb M m i j).hasFDerivAt.comp_hasDerivAt t (hγ_sol t ht).2
  have hγ_tan : ∀ t ∈ J, (γ t).1 ∈ nodalTangentSubmodule M := fun t ht m i j ↦ by
    refine eq_zero_on_ordConnected_of_hasDerivAt_zero hJ_ord h0J
      (fun s ↦ (γ s).1 m i j ⬝ᵥ nodalSurfNormal M m i j)
      (by rw [hγ0]; exact nodalVec_dot_nodalSurfNormal M u₀ m i j) (fun s hs ↦ ?_) ht
    have hd_k : ∀ k : Fin 3, HasDerivAt (fun r ↦ (γ r).1 m i j k * nodalSurfNormal M m i j k)
        ((nodalODEVectorField M α₀ β₀ f₀ (γ s)).1 m i j k * nodalSurfNormal M m i j k) s := fun k ↦
      ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) k).hasFDerivAt
        |>.comp_hasDerivAt s (hγ_u s hs m i j)).mul_const (nodalSurfNormal M m i j k)
    have hsum := HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦ hd_k k
    have hzero : (nodalODEVectorField M α₀ β₀ f₀ (γ s)).1 m i j ⬝ᵥ nodalSurfNormal M m i j = 0 :=
      (rieszVecTangent M (velocityElemForm M α₀ β₀
        (fun m' ↦ elemRieszScalar M m' (vorticityElemForm M f₀ (γ s).1 m'))
        (γ s).1 (γ s).2.1 (γ s).2.2)).2 m i j
    rwa [← dotProduct, hzero] at hsum
  let u : ℝ → dgVectorSpace M := fun s ↦ (dgVectorNodalEquiv M).symm (nodalTangentProj M (γ s).1)
  let h : ℝ → dgScalarSpace M := fun s ↦ (dgScalarNodalEquiv M).symm (γ s).2.1
  let hb : ℝ → dgScalarSpace M := fun s ↦ (dgScalarNodalEquiv M).symm (γ s).2.2
  have hu_eq : ∀ s ∈ J, nodalVec M (u s) = (γ s).1 := fun s hs ↦
    (nodalVec_dgVectorNodalEquiv_symm M _).trans (nodalTangentProj_eq_self_of_mem M (hγ_tan s hs))
  have hh_eq : ∀ s, nodalScalar M (h s) = (γ s).2.1 :=
    fun s ↦ nodalScalar_dgScalarNodalEquiv_symm M _
  have hhb_eq : ∀ s, nodalScalar M (hb s) = (γ s).2.2 :=
    fun s ↦ nodalScalar_dgScalarNodalEquiv_symm M _
  refine ⟨J, u, h, hb, hJ_open, hJ_ord, h0J,
    (dgVectorNodalEquiv M).injective (Subtype.ext (by
      change nodalVec M (u 0) = nodalVec M u₀; rw [hu_eq 0 h0J, hγ0])),
    (dgScalarNodalEquiv M).injective (by simp [dgScalarNodalEquiv_apply, hh_eq, hγ0]),
    (dgScalarNodalEquiv M).injective (by simp [dgScalarNodalEquiv_apply, hhb_eq, hγ0]),
    fun t ht ↦ ⟨fun m i j ↦ by rw [hh_eq]; exact (hγ_sol t ht).1 m i j,
      dgVelocityRHS M α₀ β₀ f₀ (u t) (h t) (hb t), dgDepthRHS M (u t) (h t),
      dgBuoyancyRHS M β₀ (u t) (h t) (hb t), fun m i j ↦ ?_, fun m i j ↦ ?_, fun m i j ↦ ?_,
      isSemiDiscreteTimeDeriv_dgRHS M hp α₀ β₀ f₀ (u t) (h t) (hb t)⟩⟩
  · have hev : (fun s ↦ nodalVec M (u s) m i j) =ᶠ[𝓝 t] fun s ↦ (γ s).1 m i j := by
      filter_upwards [hJ_open.mem_nhds ht] with s hs; rw [hu_eq s hs]
    have hd := (hγ_u t ht m i j).congr_of_eventuallyEq hev
    have hrhs : nodalVec M (dgVelocityRHS M α₀ β₀ f₀ (u t) (h t) (hb t)) m i j =
        (nodalODEVectorField M α₀ β₀ f₀ (γ t)).1 m i j := by
      rw [dgVelocityRHS, nodalVec_dgVectorNodalEquiv_symm, hu_eq t ht, hh_eq t, hhb_eq t]; rfl
    rwa [← hrhs] at hd
  · have hrhs : nodalScalar M (dgDepthRHS M (u t) (h t)) m i j =
        (nodalODEVectorField M α₀ β₀ f₀ (γ t)).2.1 m i j := by
      rw [dgDepthRHS, nodalScalar_dgScalarNodalEquiv_symm, hu_eq t ht, hh_eq t]; rfl
    simpa only [hh_eq, hrhs] using hγ_h t ht m i j
  · have hrhs : nodalScalar M (dgBuoyancyRHS M β₀ (u t) (h t) (hb t)) m i j =
        (nodalODEVectorField M α₀ β₀ f₀ (γ t)).2.2 m i j := by
      rw [dgBuoyancyRHS, nodalScalar_dgScalarNodalEquiv_symm, hu_eq t ht, hh_eq t, hhb_eq t]; rfl
    simpa only [hhb_eq, hrhs] using hγ_hb t ht m i j

private theorem continuousOn_sum {X ι : Type*} [TopologicalSpace X] {s : Finset ι}
    {f : ι → X → ℝ} {U : Set X} (hf : ∀ i ∈ s, ContinuousOn (f i) U) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem continuousOn_max_real {X : Type*} [TopologicalSpace X] {f g : X → ℝ} {U : Set X}
    (hf : ContinuousOn f U) (hg : ContinuousOn g U) :
    ContinuousOn (fun x ↦ max (f x) (g x)) U := by
  have heq : (fun x ↦ max (f x) (g x)) = fun x ↦ (f x + g x + |f x - g x|) / 2 := by
    ext x; rcases le_total (f x) (g x) with h | h
    · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  rw [heq]; exact ((hf.add hg).add (hf.sub hg).abs).div_const 2

/-- Continuity of the nonlinear state-dependent Rusanov penalty parameter `rusanovAlpha` on the
positive-depth open set `posDepthSet M`. -/
theorem continuousOn_rusanovAlpha (g : ℝ) (e : M.Elem × Fin 4) (j : Fin (p + 1)) :
    ContinuousOn (fun q : NodalVecArray M × NodalScalarArray M × NodalScalarArray M ↦
      rusanovAlpha M g q.1 q.2.1 e j) {q | ∀ m i j', 0 < q.2.1 m i j'} := by
  let U : Set (NodalStateSpace M) := posDepthSet M
  change ContinuousOn (fun q : NodalStateSpace M ↦ rusanovAlpha M g q.1 q.2.1 e j) U
  have hu : ∀ m i j' k, Continuous (fun q : NodalStateSpace M ↦ q.1 m i j' k) := fun m i j' k ↦
    ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) k).comp
      (projStateVec M m i j')).continuous
  have hh : ∀ m i j', Continuous (fun q : NodalStateSpace M ↦ q.2.1 m i j') :=
    fun m i j' ↦ (projStateH M m i j').continuous
  have hp_u : ∀ k, Continuous (fun q : NodalStateSpace M ↦ plusTrace M q.1 e j k) := fun k ↦ by
    simp only [plusTrace_def, bdryTrace_eq]; cases M.isPlusSide e <;> exact hu _ _ _ k
  have hm_u : ∀ k, Continuous (fun q : NodalStateSpace M ↦ minusTrace M q.1 e j k) := fun k ↦ by
    simp only [minusTrace_def, bdryTrace_eq]; cases M.isPlusSide e <;> exact hu _ _ _ k
  have hp_h : Continuous (fun q : NodalStateSpace M ↦ plusTrace M q.2.1 e j) := by
    simp only [plusTrace_def, bdryTrace_eq]; cases M.isPlusSide e <;> exact hh _ _ _
  have hm_h : Continuous (fun q : NodalStateSpace M ↦ minusTrace M q.2.1 e j) := by
    simp only [minusTrace_def, bdryTrace_eq]; cases M.isPlusSide e <;> exact hh _ _ _
  have hp_ne : ∀ q ∈ U, plusTrace M q.2.1 e j ≠ 0 := fun q hq ↦ by
    simp only [plusTrace_def, bdryTrace_eq]; cases M.isPlusSide e <;> exact (hq _ _ _).ne'
  have hm_ne : ∀ q ∈ U, minusTrace M q.2.1 e j ≠ 0 := fun q hq ↦ by
    simp only [minusTrace_def, bdryTrace_eq]; cases M.isPlusSide e <;> exact (hq _ _ _).ne'
  have hp_sp : ContinuousOn (fun q : NodalStateSpace M ↦
      rusanovWaveSpeed g (plusTrace M q.1 e j) (plusTrace M q.2.1 e j) /
        plusTrace M q.2.1 e j) U := by
    have hdot : Continuous (fun q : NodalStateSpace M ↦
        plusTrace M q.1 e j ⬝ᵥ plusTrace M q.1 e j) := by
      simp only [dotProduct, Fin.sum_univ_three]
      exact (((hp_u 0).mul (hp_u 0)).add ((hp_u 1).mul (hp_u 1))).add ((hp_u 2).mul (hp_u 2))
    exact (hdot.sqrt.add (continuous_const.mul hp_h).sqrt).continuousOn.div
      hp_h.continuousOn hp_ne
  have hm_sp : ContinuousOn (fun q : NodalStateSpace M ↦
      rusanovWaveSpeed g (minusTrace M q.1 e j) (minusTrace M q.2.1 e j) /
        minusTrace M q.2.1 e j) U := by
    have hdot : Continuous (fun q : NodalStateSpace M ↦
        minusTrace M q.1 e j ⬝ᵥ minusTrace M q.1 e j) := by
      simp only [dotProduct, Fin.sum_univ_three]
      exact (((hm_u 0).mul (hm_u 0)).add ((hm_u 1).mul (hm_u 1))).add ((hm_u 2).mul (hm_u 2))
    exact (hdot.sqrt.add (continuous_const.mul hm_h).sqrt).continuousOn.div
      hm_h.continuousOn hm_ne
  simp only [rusanovAlpha_apply]
  exact continuousOn_const.mul (continuousOn_max_real hp_sp hm_sp)

private theorem continuousOn_nodalODEVectorFieldState
    (αFn βFn : NodalVecArray M → NodalScalarArray M → NodalScalarArray M → IfaceScalarArray M)
    (f₀ : NodalScalarArray M) (U : Set (NodalStateSpace M)) (hU_pos : U ⊆ posDepthSet M)
    (hα : ∀ e j, ContinuousOn (fun q : NodalStateSpace M ↦ αFn q.1 q.2.1 q.2.2 e j) U)
    (hβ : ∀ e j, ContinuousOn (fun q : NodalStateSpace M ↦ βFn q.1 q.2.1 q.2.2 e j) U) :
    ContinuousOn (fun q : NodalStateSpace M ↦
      nodalODEVectorField M (αFn q.1 q.2.1 q.2.2) (βFn q.1 q.2.1 q.2.2) f₀ q) U := by
  have hbase : ContinuousOn (nodalODEVectorField M 0 0 f₀) U :=
    (contDiffOn_nodalODEVectorField M 0 0 f₀).continuousOn.mono hU_pos
  have hu : ∀ m i j k, ContinuousOn (fun q : NodalStateSpace M ↦ q.1 m i j k) U := fun m i j k ↦
    ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) k).comp
      (projStateVec M m i j)).continuous.continuousOn
  have hh : ∀ m i j, ContinuousOn (fun q : NodalStateSpace M ↦ q.2.1 m i j) U :=
    fun m i j ↦ (projStateH M m i j).continuous.continuousOn
  have hhb : ∀ m i j, ContinuousOn (fun q : NodalStateSpace M ↦ q.2.2 m i j) U :=
    fun m i j ↦ (projStateHb M m i j).continuous.continuousOn
  have hb : ∀ m i j, ContinuousOn (fun q : NodalStateSpace M ↦
      nodalBuoyancy q.2.1 q.2.2 m i j) U :=
    fun m i j ↦ (hhb m i j).div (hh m i j) fun q hq ↦ (hU_pos hq m i j).ne'
  have hF : ∀ m i j k, ContinuousOn (fun q : NodalStateSpace M ↦
      nodalMassFlux q.1 q.2.1 m i j k) U :=
    fun m i j k ↦ (hh m i j).mul (hu m i j k)
  have htr_avg_h : ∀ e j, ContinuousOn (fun q : NodalStateSpace M ↦ ifaceAvg M q.2.1 e j) U :=
    fun e j ↦ by
      simp only [ifaceAvg_def, avg_def, plusTrace_def, minusTrace_def, bdryTrace_eq, smul_eq_mul]
      cases M.isPlusSide e <;> exact continuousOn_const.mul ((hh _ _ _).add (hh _ _ _))
  have htr_jmp_b : ∀ e j, ContinuousOn (fun q : NodalStateSpace M ↦
      ifaceJump M (nodalBuoyancy q.2.1 q.2.2) e j) U := fun e j ↦ by
    simp only [ifaceJump_def, jump_def, plusTrace_def, minusTrace_def, bdryTrace_eq]
    cases M.isPlusSide e <;> exact (hb _ _ _).sub (hb _ _ _)
  have htr_avg_F : ∀ e j k, ContinuousOn (fun q : NodalStateSpace M ↦
      ifaceAvg M (nodalMassFlux q.1 q.2.1) e j k) U := fun e j k ↦ by
    simp only [ifaceAvg_def, avg_def, plusTrace_def, minusTrace_def, bdryTrace_eq, Pi.smul_apply,
      Pi.add_apply, smul_eq_mul]
    cases M.isPlusSide e <;> exact continuousOn_const.mul ((hF _ _ _ k).add (hF _ _ _ k))
  have htr_jmp_F : ∀ e j k, ContinuousOn (fun q : NodalStateSpace M ↦
      ifaceJump M (nodalMassFlux q.1 q.2.1) e j k) U := fun e j k ↦ by
    simp only [ifaceJump_def, jump_def, plusTrace_def, minusTrace_def, bdryTrace_eq, Pi.sub_apply]
    cases M.isPlusSide e <;> exact (hF _ _ _ k).sub (hF _ _ _ k)
  have hdiffV : ∀ m i j k, ContinuousOn (fun q : NodalStateSpace M ↦
      elemRieszVecRaw M m (velocityElemForm M (αFn q.1 q.2.1 q.2.2) (βFn q.1 q.2.1 q.2.2)
        (fun m' ↦ elemRieszScalar M m' (vorticityElemForm M f₀ q.1 m')) q.1 q.2.1 q.2.2 m) i j k -
      elemRieszVecRaw M m (velocityElemForm M 0 0
        (fun m' ↦ elemRieszScalar M m' (vorticityElemForm M f₀ q.1 m')) q.1 q.2.1 q.2.2 m)
        i j k) U := fun m i j k ↦ by
    have heq : (fun q : NodalStateSpace M ↦
        elemRieszVecRaw M m (velocityElemForm M (αFn q.1 q.2.1 q.2.2) (βFn q.1 q.2.1 q.2.2)
          (fun m' ↦ elemRieszScalar M m' (vorticityElemForm M f₀ q.1 m')) q.1 q.2.1 q.2.2 m)
          i j k -
        elemRieszVecRaw M m (velocityElemForm M 0 0
          (fun m' ↦ elemRieszScalar M m' (vorticityElemForm M f₀ q.1 m')) q.1 q.2.1 q.2.2 m)
          i j k) = fun q : NodalStateSpace M ↦
        -((gllRefWeights p i * gllRefWeights p j * nodalJacobian M m i j)⁻¹ *
          elemBdryScalar M m (fun s j' ↦
            (elemBdryTrace (Pi.single i (Pi.single j (Pi.single k (1 : ℝ)))) s j' ⬝ᵥ
              bdryConormal M (m, s) j') *
            ((1 / 2 : ℝ) * (βFn q.1 q.2.1 q.2.2 (m, s) j' *
              ifaceJump M (nodalBuoyancy q.2.1 q.2.2) (m, s) j') *
              (ifaceAvg M q.2.1 (m, s) j' - elemBdryTrace (q.2.1 m) s j') +
              αFn q.1 q.2.1 q.2.2 (m, s) j' *
              (ifaceJump M (nodalMassFlux q.1 q.2.1) (m, s) j' ⬝ᵥ plusConormal M (m, s) j')))) := by
      ext q
      simp only [elemRieszVecRaw, velocityElemForm, LinearMap.coe_mk, AddHom.coe_mk,
        numFluxBuoyancy_def, numFluxG_def, Pi.zero_apply, zero_mul, add_zero, elemBdryScalar_def,
        elemBdryTrace_eq]
      have hsum_sub : ∀ (A B : Fin 4 → Fin (p + 1) → ℝ),
          (∑ s, ∑ j', A s j') - (∑ s, ∑ j', B s j') = ∑ s, ∑ j', (A s j' - B s j') := by
        intro A B; simp_rw [← Finset.sum_sub_distrib]
      rw [← mul_sub, show ∀ v s₁ s₂ : ℝ, -(v + s₁) - -(v + s₂) = -(s₁ - s₂) from
        fun _ _ _ ↦ by ring]
      rw [hsum_sub, ← mul_neg]
      congr 2; refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun j' _ ↦ by ring
    rw [heq]
    refine (continuousOn_const.mul (continuousOn_sum fun s _ ↦
      continuousOn_sum fun j' _ ↦ continuousOn_const.mul (continuousOn_const.mul ?_))).neg
    refine ((continuousOn_const.mul ((hβ (m, s) j').mul (htr_jmp_b (m, s) j'))).mul
      ((htr_avg_h (m, s) j').sub (hh m _ _))).add
      ((hα (m, s) j').mul ?_)
    simp only [dotProduct]
    exact continuousOn_sum fun r _ ↦ (htr_jmp_F (m, s) j' r).mul continuousOn_const
  have h1 : ContinuousOn (fun q : NodalStateSpace M ↦
      (nodalODEVectorField M (αFn q.1 q.2.1 q.2.2) (βFn q.1 q.2.1 q.2.2) f₀ q).1) U := by
    rw [continuousOn_pi]; intro m; rw [continuousOn_pi]; intro i; rw [continuousOn_pi]; intro j
    rw [continuousOn_pi]; intro k
    have hsub : ContinuousOn (fun q : NodalStateSpace M ↦
        (nodalODEVectorField M (αFn q.1 q.2.1 q.2.2) (βFn q.1 q.2.1 q.2.2) f₀ q).1 m i j k -
        (nodalODEVectorField M 0 0 f₀ q).1 m i j k) U := by
      have heq : (fun q : NodalStateSpace M ↦
          (nodalODEVectorField M (αFn q.1 q.2.1 q.2.2) (βFn q.1 q.2.1 q.2.2) f₀ q).1 m i j k -
          (nodalODEVectorField M 0 0 f₀ q).1 m i j k) = fun q : NodalStateSpace M ↦
          let d := fun r ↦
            elemRieszVecRaw M m (velocityElemForm M (αFn q.1 q.2.1 q.2.2) (βFn q.1 q.2.1 q.2.2)
              (fun m' ↦ elemRieszScalar M m' (vorticityElemForm M f₀ q.1 m')) q.1 q.2.1 q.2.2 m)
              i j r -
            elemRieszVecRaw M m (velocityElemForm M 0 0
              (fun m' ↦ elemRieszScalar M m' (vorticityElemForm M f₀ q.1 m')) q.1 q.2.1 q.2.2 m)
              i j r
          d k - (∑ r : Fin 3, d r * nodalSurfNormal M m i j r) * nodalSurfNormal M m i j k := by
        ext q
        simp only [nodalODEVectorField, rieszVecTangent, nodalTangentProj, dotProduct, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
        ring
      rw [heq]
      exact (hdiffV m i j k).sub
        ((continuousOn_sum fun r _ ↦ (hdiffV m i j r).mul continuousOn_const).mul
          continuousOn_const)
    have hbase1 : ContinuousOn (fun q : NodalStateSpace M ↦
        (nodalODEVectorField M 0 0 f₀ q).1 m i j k) U :=
      continuousOn_pi.mp (continuousOn_pi.mp (continuousOn_pi.mp
        (continuousOn_pi.mp (continuous_fst.comp_continuousOn hbase) m) i) j) k
    exact (hbase1.add hsub).congr fun q _ ↦ by dsimp only [Pi.add_apply]; ring
  have h21 : ContinuousOn (fun q : NodalStateSpace M ↦
      (nodalODEVectorField M (αFn q.1 q.2.1 q.2.2) (βFn q.1 q.2.1 q.2.2) f₀ q).2.1) U := by
    change ContinuousOn (fun q : NodalStateSpace M ↦ (nodalODEVectorField M 0 0 f₀ q).2.1) U
    exact continuous_fst.comp_continuousOn (continuous_snd.comp_continuousOn hbase)
  have h22 : ContinuousOn (fun q : NodalStateSpace M ↦
      (nodalODEVectorField M (αFn q.1 q.2.1 q.2.2) (βFn q.1 q.2.1 q.2.2) f₀ q).2.2) U := by
    rw [continuousOn_pi]; intro m; rw [continuousOn_pi]; intro i; rw [continuousOn_pi]; intro j
    have hsub : ContinuousOn (fun q : NodalStateSpace M ↦
        (nodalODEVectorField M (αFn q.1 q.2.1 q.2.2) (βFn q.1 q.2.1 q.2.2) f₀ q).2.2 m i j -
        (nodalODEVectorField M 0 0 f₀ q).2.2 m i j) U := by
      have heq : (fun q : NodalStateSpace M ↦
          (nodalODEVectorField M (αFn q.1 q.2.1 q.2.2) (βFn q.1 q.2.1 q.2.2) f₀ q).2.2 m i j -
          (nodalODEVectorField M 0 0 f₀ q).2.2 m i j) = fun q : NodalStateSpace M ↦
          -((gllRefWeights p i * gllRefWeights p j * nodalJacobian M m i j)⁻¹ *
            elemBdryScalar M m (fun s j' ↦
              elemBdryTrace (Pi.single i (Pi.single j (1 : ℝ))) s j' *
              (((βFn q.1 q.2.1 q.2.2 (m, s) j' *
                ifaceJump M (nodalBuoyancy q.2.1 q.2.2) (m, s) j') •
                ifaceAvg M (nodalMassFlux q.1 q.2.1) (m, s) j') ⬝ᵥ
                bdryConormal M (m, s) j'))) := by
        ext q
        simp only [nodalODEVectorField, elemRieszScalar, rieszScalarNodal_eq, LinearMap.comp_apply,
          LinearMap.proj_apply, Pi.single_eq_same, buoyancyElemForm, LinearMap.coe_mk,
          AddHom.coe_mk, numFluxB_def, numFluxBuoyancy_def, Pi.zero_apply, zero_mul, add_zero,
          elemBdryScalar_def, elemBdryTrace_eq, dotProduct, Pi.sub_apply, Pi.smul_apply,
          smul_eq_mul]
        have hsum_sub : ∀ (A B : Fin 4 → Fin (p + 1) → ℝ),
            (∑ s, ∑ j', A s j') - (∑ s, ∑ j', B s j') = ∑ s, ∑ j', (A s j' - B s j') := by
          intro A B; simp_rw [← Finset.sum_sub_distrib]
        rw [← mul_sub, show ∀ v s₁ s₂ : ℝ, -(v + s₁) - -(v + s₂) = -(s₁ - s₂) from
          fun _ _ _ ↦ by ring]
        rw [hsum_sub, ← mul_neg]
        congr 2; refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
        simp_rw [← mul_sub, ← Finset.sum_sub_distrib]
        exact congr_arg _ (congr_arg _ (Finset.sum_congr rfl fun r _ ↦ by ring))
      rw [heq]
      refine (continuousOn_const.mul (continuousOn_sum fun s _ ↦
        continuousOn_sum fun j' _ ↦ continuousOn_const.mul
        (continuousOn_const.mul ?_))).neg
      simp only [dotProduct, Pi.smul_apply, smul_eq_mul]
      exact continuousOn_sum fun r _ ↦
        (((hβ (m, s) j').mul (htr_jmp_b (m, s) j')).mul (htr_avg_F (m, s) j' r)).mul
          continuousOn_const
    have hbase22 : ContinuousOn (fun q : NodalStateSpace M ↦
        (nodalODEVectorField M 0 0 f₀ q).2.2 m i j) U :=
      continuousOn_pi.mp (continuousOn_pi.mp (continuousOn_pi.mp
        (continuous_snd.comp_continuousOn (continuous_snd.comp_continuousOn hbase)) m) i) j
    exact (hbase22.add hsub).congr fun q _ ↦ by dsimp only [Pi.add_apply]; ring
  exact h1.prodMk (h21.prodMk h22)

/-- **Local $C^1$ autonomous ODE existence for continuous state-dependent fluxes**: for $p \ge 1$,
any open positive-depth region $U$, state-dependent flux parameter maps `αFn`, `βFn` that are
continuous on $U$, time-independent Coriolis parameter $f_0$, and initial data
$(u_0, h_0, (hb)_0)$ in $U$, there exist an open interval $J \ni 0$ and a classical trajectory
$(u, h, hb)$ staying in $U$ and satisfying `IsSemiDiscreteTRSWSolution` with `αFn`, `βFn`. -/
theorem exists_local_semiDiscreteTRSWSolution_of_continuous (hp : 1 ≤ p)
    (αFn βFn : NodalVecArray M → NodalScalarArray M → NodalScalarArray M → IfaceScalarArray M)
    (U : Set (NodalVecArray M × NodalScalarArray M × NodalScalarArray M))
    (hU_open : IsOpen U) (hU_pos : U ⊆ {q | ∀ m i j, 0 < q.2.1 m i j})
    (hα : ∀ e j, ContinuousOn
      (fun q : NodalVecArray M × NodalScalarArray M × NodalScalarArray M ↦
        αFn q.1 q.2.1 q.2.2 e j) U)
    (hβ : ∀ e j, ContinuousOn
      (fun q : NodalVecArray M × NodalScalarArray M × NodalScalarArray M ↦
        βFn q.1 q.2.1 q.2.2 e j) U)
    (f₀ : NodalScalarArray M) (u₀ : dgVectorSpace M) (h₀ hb₀ : dgScalarSpace M)
    (hx₀ : (nodalVec M u₀, nodalScalar M h₀, nodalScalar M hb₀) ∈ U) :
    ∃ (J : Set ℝ) (u : ℝ → dgVectorSpace M) (h hb : ℝ → dgScalarSpace M),
      IsOpen J ∧ J.OrdConnected ∧ (0 : ℝ) ∈ J ∧ u 0 = u₀ ∧ h 0 = h₀ ∧ hb 0 = hb₀ ∧
      (∀ t ∈ J, (nodalVec M (u t), nodalScalar M (h t), nodalScalar M (hb t)) ∈ U) ∧
      IsSemiDiscreteTRSWSolution M
        (fun t ↦ αFn (nodalVec M (u t)) (nodalScalar M (h t)) (nodalScalar M (hb t)))
        (fun t ↦ βFn (nodalVec M (u t)) (nodalScalar M (h t)) (nodalScalar M (hb t)))
        (fun _ ↦ f₀) J u h hb := by
  let x₀ : NodalStateSpace M := (nodalVec M u₀, nodalScalar M h₀, nodalScalar M hb₀)
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hU_open x₀ hx₀
  let r : ℝ := δ / 2
  have hr_pos : 0 < r := half_pos hδ_pos
  have hcb_sub : Metric.closedBall x₀ r ⊆ U :=
    Metric.closedBall_subset_ball (half_lt_self hδ_pos) |>.trans hball
  let v : NodalStateSpace M → NodalStateSpace M :=
    fun q ↦ nodalODEVectorField M (αFn q.1 q.2.1 q.2.2) (βFn q.1 q.2.1 q.2.2) f₀ q
  have hv_cont : ContinuousOn v (Metric.closedBall x₀ r) :=
    (continuousOn_nodalODEVectorFieldState M αFn βFn f₀ U hU_pos hα hβ).mono hcb_sub
  have hcomp : IsCompact (Metric.closedBall x₀ r) := isCompact_closedBall x₀ r
  have hbdd : BddAbove ((fun q ↦ ‖v q‖) '' Metric.closedBall x₀ r) :=
    (hcomp.image_of_continuousOn hv_cont.norm).bddAbove
  obtain ⟨L₀, hL₀⟩ := hbdd
  let L : ℝ := max L₀ 1
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right L₀ 1)
  have hbound : ∀ q ∈ Metric.closedBall x₀ r, ‖v q‖ ≤ L := fun q hq ↦
    (hL₀ (Set.mem_image_of_mem _ hq)).trans (le_max_left L₀ 1)
  let ε : ℝ := r / (2 * L)
  have hε_pos : 0 < ε := div_pos hr_pos (mul_pos zero_lt_two hL_pos)
  have hmul : L * max (ε - 0) (0 - -ε) ≤ r := by
    rw [sub_zero, zero_sub, neg_neg, max_self]
    change L * (r / (2 * L)) ≤ r
    have heq : L * (r / (2 * L)) = r / 2 := by field_simp [hL_pos.ne']
    rw [heq]; linarith
  obtain ⟨γ, _, hγ0, hγ_cb, hγ_deriv⟩ :=
    ODE.exists_eq_forall_mem_Ioo_hasDerivAt_of_continuousOn (E := NodalStateSpace M)
      (f := fun _ q ↦ v q) (tmin := -ε) (tmax := ε) (t₀ := 0) (a := r) (L := L)
      ⟨neg_nonpos.mpr hε_pos.le, hε_pos.le⟩ hr_pos.le hL_pos.le hmul
      (hv_cont.comp continuousOn_snd fun _ hp' ↦ hp'.2) (fun _ _ q hq ↦ hbound q hq)
  let J : Set ℝ := Set.Ioo (-ε) ε
  have hJ_open : IsOpen J := isOpen_Ioo
  have hJ_ord : J.OrdConnected := Set.ordConnected_Ioo
  have h0J : (0 : ℝ) ∈ J := ⟨neg_lt_zero.mpr hε_pos, hε_pos⟩
  have hγ_U : ∀ t ∈ J, γ t ∈ U := fun t ht ↦ hcb_sub (hγ_cb t (Set.Ioo_subset_Icc_self ht))
  have hγ_u : ∀ (t : ℝ) (_ : t ∈ J) (m : M.Elem) (i j : Fin (p + 1)),
      HasDerivAt (fun s ↦ (γ s).1 m i j) ((v (γ t)).1 m i j) t :=
    fun t ht m i j ↦ (projStateVec M m i j).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t ht)
  have hγ_h : ∀ (t : ℝ) (_ : t ∈ J) (m : M.Elem) (i j : Fin (p + 1)),
      HasDerivAt (fun s ↦ (γ s).2.1 m i j) ((v (γ t)).2.1 m i j) t :=
    fun t ht m i j ↦ (projStateH M m i j).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t ht)
  have hγ_hb : ∀ (t : ℝ) (_ : t ∈ J) (m : M.Elem) (i j : Fin (p + 1)),
      HasDerivAt (fun s ↦ (γ s).2.2 m i j) ((v (γ t)).2.2 m i j) t :=
    fun t ht m i j ↦ (projStateHb M m i j).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t ht)
  have hγ_tan : ∀ t ∈ J, (γ t).1 ∈ nodalTangentSubmodule M := fun t ht m i j ↦ by
    refine eq_zero_on_ordConnected_of_hasDerivAt_zero hJ_ord h0J
      (fun s ↦ (γ s).1 m i j ⬝ᵥ nodalSurfNormal M m i j)
      (by rw [hγ0]; exact nodalVec_dot_nodalSurfNormal M u₀ m i j) (fun s hs ↦ ?_) ht
    have hd_k : ∀ k : Fin 3, HasDerivAt (fun r' ↦ (γ r').1 m i j k * nodalSurfNormal M m i j k)
        ((v (γ s)).1 m i j k * nodalSurfNormal M m i j k) s := fun k ↦
      ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) k).hasFDerivAt
        |>.comp_hasDerivAt s (hγ_u s hs m i j)).mul_const (nodalSurfNormal M m i j k)
    have hsum := HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦ hd_k k
    have hzero : (v (γ s)).1 m i j ⬝ᵥ nodalSurfNormal M m i j = 0 :=
      (rieszVecTangent M (velocityElemForm M
        (αFn (γ s).1 (γ s).2.1 (γ s).2.2) (βFn (γ s).1 (γ s).2.1 (γ s).2.2)
        (fun m' ↦ elemRieszScalar M m' (vorticityElemForm M f₀ (γ s).1 m'))
        (γ s).1 (γ s).2.1 (γ s).2.2)).2 m i j
    rwa [← dotProduct, hzero] at hsum
  let u : ℝ → dgVectorSpace M := fun s ↦ (dgVectorNodalEquiv M).symm (nodalTangentProj M (γ s).1)
  let h : ℝ → dgScalarSpace M := fun s ↦ (dgScalarNodalEquiv M).symm (γ s).2.1
  let hb : ℝ → dgScalarSpace M := fun s ↦ (dgScalarNodalEquiv M).symm (γ s).2.2
  have hu_eq : ∀ s ∈ J, nodalVec M (u s) = (γ s).1 := fun s hs ↦
    (nodalVec_dgVectorNodalEquiv_symm M _).trans (nodalTangentProj_eq_self_of_mem M (hγ_tan s hs))
  have hh_eq : ∀ s, nodalScalar M (h s) = (γ s).2.1 :=
    fun s ↦ nodalScalar_dgScalarNodalEquiv_symm M _
  have hhb_eq : ∀ s, nodalScalar M (hb s) = (γ s).2.2 :=
    fun s ↦ nodalScalar_dgScalarNodalEquiv_symm M _
  refine ⟨J, u, h, hb, hJ_open, hJ_ord, h0J,
    (dgVectorNodalEquiv M).injective (Subtype.ext (by
      change nodalVec M (u 0) = nodalVec M u₀; rw [hu_eq 0 h0J, hγ0])),
    (dgScalarNodalEquiv M).injective (by simp [dgScalarNodalEquiv_apply, hh_eq, hγ0, x₀]),
    (dgScalarNodalEquiv M).injective (by simp [dgScalarNodalEquiv_apply, hhb_eq, hγ0, x₀]),
    fun t ht ↦ by rw [hu_eq t ht, hh_eq t, hhb_eq t]; exact hγ_U t ht,
    fun t ht ↦ ⟨fun m i j ↦ by rw [hh_eq]; exact hU_pos (hγ_U t ht) m i j,
      dgVelocityRHS M (αFn (nodalVec M (u t)) (nodalScalar M (h t)) (nodalScalar M (hb t)))
        (βFn (nodalVec M (u t)) (nodalScalar M (h t)) (nodalScalar M (hb t)))
        f₀ (u t) (h t) (hb t),
      dgDepthRHS M (u t) (h t),
      dgBuoyancyRHS M (βFn (nodalVec M (u t)) (nodalScalar M (h t)) (nodalScalar M (hb t)))
        (u t) (h t) (hb t),
      fun m i j ↦ ?_, fun m i j ↦ ?_, fun m i j ↦ ?_,
      isSemiDiscreteTimeDeriv_dgRHS M hp _ _ f₀ (u t) (h t) (hb t)⟩⟩
  · have hev : (fun s ↦ nodalVec M (u s) m i j) =ᶠ[𝓝 t] fun s ↦ (γ s).1 m i j := by
      filter_upwards [hJ_open.mem_nhds ht] with s hs; rw [hu_eq s hs]
    have hd := (hγ_u t ht m i j).congr_of_eventuallyEq hev
    have hrhs : nodalVec M (dgVelocityRHS M
          (αFn (nodalVec M (u t)) (nodalScalar M (h t)) (nodalScalar M (hb t)))
          (βFn (nodalVec M (u t)) (nodalScalar M (h t)) (nodalScalar M (hb t)))
          f₀ (u t) (h t) (hb t)) m i j = (v (γ t)).1 m i j := by
      rw [dgVelocityRHS, nodalVec_dgVectorNodalEquiv_symm, hu_eq t ht, hh_eq t, hhb_eq t]; rfl
    rwa [← hrhs] at hd
  · have hrhs : nodalScalar M (dgDepthRHS M (u t) (h t)) m i j = (v (γ t)).2.1 m i j := by
      rw [dgDepthRHS, nodalScalar_dgScalarNodalEquiv_symm, hu_eq t ht, hh_eq t]; rfl
    rw [hrhs]; simpa only [hh_eq] using hγ_h t ht m i j
  · have hrhs : nodalScalar M (dgBuoyancyRHS M
          (βFn (nodalVec M (u t)) (nodalScalar M (h t)) (nodalScalar M (hb t)))
          (u t) (h t) (hb t)) m i j = (v (γ t)).2.2 m i j := by
      rw [dgBuoyancyRHS, nodalScalar_dgScalarNodalEquiv_symm, hu_eq t ht, hh_eq t, hhb_eq t]; rfl
    rw [hrhs]; simpa only [hhb_eq] using hγ_hb t ht m i j

end AutonomousExistence

end Papers.arxiv_2310_16237
