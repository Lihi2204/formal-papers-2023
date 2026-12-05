module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Cherniha, "Comments on the paper
   \"Solutions of Multitime Reaction-Diffusion PDE\"", arXiv:2302.12608,
   https://arxiv.org/abs/2302.12608v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_12608/README.md.
-/

public import Papers.arxiv_2302_12608.Predicates

import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Characteristic Coordinates and Moving-Frame Spatial-Shift Chain Rules

This module constructs the characteristic coordinate invariants $\omega_j = \tau^m - \tau^j$
($j = 1, \dots, m - 1$), the final-time coordinate projection $\tau^m$, and the hyperplane section
`charLift`, characterizes the general classical solutions of the linear transport constraints
(`\label{5}` and `\label{4}`/`\label{8}`), and establishes the joint spacetime moving-frame
chain rules for $u(\tau, x) = \phi(\tau, x + c(\tau))$.

## Main declarations

* `Papers.arxiv_2302_12608.onesTimeVec`: diagonal direction $(1, \dots, 1) \in \mathbb{R}^m$.
* `Papers.arxiv_2302_12608.charLift`, `Papers.arxiv_2302_12608.charLiftCLM`: hyperplane section
  $(-\omega_1, \dots, -\omega_{m-1}, 0) \in \mathbb{R}^m$.
* `Papers.arxiv_2302_12608.lastTime`, `Papers.arxiv_2302_12608.lastTimeCLM`: coordinate
  projection $\tau^m$.
* `Papers.arxiv_2302_12608.charCoords`, `Papers.arxiv_2302_12608.charCoordsCLM`: characteristic
  invariants $\omega_j = \tau^m - \tau^j$.
* `Papers.arxiv_2302_12608.charLift_charCoords`: characteristic decomposition
  `charLift (charCoords τ) = τ - lastTime τ • onesTimeVec m`.
* `Papers.arxiv_2302_12608.isUnitTransportSol_lastTime`,
  `Papers.arxiv_2302_12608.isHomogTransportSol_comp_charCoords`,
  `Papers.arxiv_2302_12608.eq_comp_charLift_charCoords_of_isHomogTransportSol`,
  `Papers.arxiv_2302_12608.isHomogTransportSol_iff_exists_charCoords`,
  `Papers.arxiv_2302_12608.isUnitTransportSol_iff_exists_charCoords`: general exact solutions of
  the linear differential constraints.
* `Papers.arxiv_2302_12608.multitimeTransportOp_comp_spatialShift`,
  `Papers.arxiv_2302_12608.canonicalMultitimeOp_comp_spatialShift`: moving-frame chain rule for
  $u(\tau, x) = \phi(\tau, x + c(\tau))$.

## Source correspondence

* Source file: `main.tex`.
* `\label{4}`, `\label{8}`: `isHomogTransportSol_comp_charCoords`,
  `eq_comp_charLift_charCoords_of_isHomogTransportSol`, `isHomogTransportSol_iff_exists_charCoords`.
* `\label{5}`: `lastTime`, `isUnitTransportSol_lastTime`,
  `isUnitTransportSol_iff_exists_charCoords`.
* `\label{9}`: `charCoords`, `charLift`, `charLift_charCoords`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_12608

open Set Filter Topology TauCeti

section CharacteristicLiftAndShift

/-- The diagonal unit-speed direction $(1, \dots, 1) \in \mathbb{R}^m$ of the canonical multitime
transport operator. -/
def onesTimeVec (m : ℕ) : CoordinateSpace m := WithLp.toLp 2 fun _ ↦ 1

theorem onesTimeVec_def (m : ℕ) : onesTimeVec m = WithLp.toLp 2 fun _ ↦ 1 := (rfl)

@[simp, grind =]
theorem onesTimeVec_apply (m : ℕ) (i : Fin m) : onesTimeVec m i = 1 := (rfl)

/-- Directional derivative along the characteristic line $r \mapsto \tau + r\,\mathbf{1}_m$ equals
`canonicalMultitimeOp`. -/
theorem hasDerivAt_comp_add_smul_onesTimeVec {m : ℕ} {w : CoordinateSpace m → ℝ}
    {τ : CoordinateSpace m} {s : ℝ} (hw : DifferentiableAt ℝ w (τ + s • onesTimeVec m)) :
    HasDerivAt (fun r : ℝ ↦ w (τ + r • onesTimeVec m))
      (canonicalMultitimeOp w (τ + s • onesTimeVec m)) s := by
  have hline : HasDerivAt (fun r : ℝ ↦ τ + r • onesTimeVec m) (onesTimeVec m) s := by
    simpa using ((hasDerivAt_id s).smul_const (onesTimeVec m)).const_add τ
  rw [canonicalMultitimeOp_eq_fderiv hw, ← onesTimeVec_def]
  exact hw.hasFDerivAt.comp_hasDerivAt s hline

/-- Right-inverse embedding $(-\omega_1, \dots, -\omega_{m-1}, 0) \in \mathbb{R}^m$ lifting
characteristic coordinates $\omega \in \mathbb{R}^{m-1}$ into the hyperplane $\tau^m = 0$. -/
def charLift {m : ℕ} (ω : CoordinateSpace (m - 1)) : CoordinateSpace m :=
  WithLp.toLp 2 fun i : Fin m ↦ if h : i.1 < m - 1 then -ω ⟨i.1, h⟩ else 0

theorem charLift_def {m : ℕ} (ω : CoordinateSpace (m - 1)) :
    charLift ω = WithLp.toLp 2 fun i : Fin m ↦ if h : i.1 < m - 1 then -ω ⟨i.1, h⟩ else 0 := (rfl)

@[simp, grind =]
theorem charLift_apply {m : ℕ} (ω : CoordinateSpace (m - 1)) (i : Fin m) :
    charLift ω i = if h : i.1 < m - 1 then -ω ⟨i.1, h⟩ else 0 := (rfl)

/-- Bundled continuous linear map computing the characteristic hyperplane section `charLift`. -/
def charLiftCLM (m : ℕ) : CoordinateSpace (m - 1) →L[ℝ] CoordinateSpace m :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin m ↦
      if h : i.1 < m - 1 then -EuclideanSpace.proj ⟨i.1, h⟩ else 0)

@[simp, grind =]
theorem charLiftCLM_apply (m : ℕ) (ω : CoordinateSpace (m - 1)) :
    charLiftCLM m ω = charLift ω := by
  ext i; by_cases h : i.1 < m - 1 <;> simp [charLiftCLM, h]

/-- Global differentiability of `charLift`. -/
theorem differentiable_charLift {m : ℕ} : Differentiable ℝ (charLift (m := m)) := by
  have heq : (charLift (m := m)) = ⇑(charLiftCLM m) := funext fun ω ↦ (charLiftCLM_apply m ω).symm
  rw [heq]; exact (charLiftCLM m).differentiable

/-- Smoothness of `charLift` of arbitrary order `k`. -/
theorem contDiff_charLift {m : ℕ} {k : WithTop ℕ∞} : ContDiff ℝ k (charLift (m := m)) := by
  have heq : (charLift (m := m)) = ⇑(charLiftCLM m) := funext fun ω ↦ (charLiftCLM_apply m ω).symm
  rw [heq]; exact (charLiftCLM m).contDiff

/-- Joint spacetime differentiability and weighted multitime chain rule for a spatially shifted
profile $u(t, x) = \phi(t, x + c(t))$. -/
theorem multitimeTransportOp_comp_spatialShift {m : ℕ} (h : Fin m → CoordinateSpace m → ℝ)
    {φ : CoordinateSpace m → ℝ → ℝ} {c : CoordinateSpace m → ℝ}
    {t : CoordinateSpace m} {x : ℝ}
    (hφ : DifferentiableAt ℝ (Function.uncurry φ) (t, x + c t))
    (hc : DifferentiableAt ℝ c t) :
    DifferentiableAt ℝ (Function.uncurry fun t' x' ↦ φ t' (x' + c t')) (t, x) ∧
      multitimeTransportOp h (fun t' ↦ φ t' (x + c t')) t =
        multitimeTransportOp h (fun t' ↦ φ t' (x + c t)) t +
          multitimeTransportOp h c t * deriv (φ t) (x + c t) := by
  have hshift_map : DifferentiableAt ℝ (fun p : CoordinateSpace m × ℝ ↦ (p.1, p.2 + c p.1))
      (t, x) :=
    differentiableAt_fst.prodMk (differentiableAt_snd.add (hc.comp (t, x) differentiableAt_fst))
  have hjoint : DifferentiableAt ℝ (Function.uncurry fun t' x' ↦ φ t' (x' + c t')) (t, x) := by
    change DifferentiableAt ℝ
      (Function.uncurry φ ∘ fun p : CoordinateSpace m × ℝ ↦ (p.1, p.2 + c p.1)) (t, x)
    exact hφ.comp (t, x) hshift_map
  refine ⟨hjoint, ?_⟩
  set y : ℝ := x + c t
  set v : CoordinateSpace m := WithLp.toLp 2 fun i ↦ h i t
  have hγ : HasFDerivAt (fun t' : CoordinateSpace m ↦ (t', x + c t'))
      ((ContinuousLinearMap.id ℝ (CoordinateSpace m)).prod (fderiv ℝ c t)) t :=
    (hasFDerivAt_id t).prodMk (hc.hasFDerivAt.const_add x)
  have hg : HasFDerivAt (fun t' ↦ φ t' (x + c t'))
      ((fderiv ℝ (Function.uncurry φ) (t, y)).comp
        ((ContinuousLinearMap.id ℝ (CoordinateSpace m)).prod (fderiv ℝ c t))) t := by
    change HasFDerivAt (Function.uncurry φ ∘ fun t' : CoordinateSpace m ↦ (t', x + c t')) _ t
    exact hφ.hasFDerivAt.comp t hγ
  have hg₀ : HasFDerivAt (fun t' ↦ φ t' y)
      ((fderiv ℝ (Function.uncurry φ) (t, y)).comp
        (ContinuousLinearMap.inl ℝ (CoordinateSpace m) ℝ)) t := by
    change HasFDerivAt (Function.uncurry φ ∘ fun t' : CoordinateSpace m ↦ (t', y)) _ t
    exact hφ.hasFDerivAt.comp t (hasFDerivAt_prodMk_left t y)
  have hφx : HasDerivAt (φ t) (fderiv ℝ (Function.uncurry φ) (t, y) (0, 1)) y := by
    have hfx : HasFDerivAt (φ t)
        ((fderiv ℝ (Function.uncurry φ) (t, y)).comp
          (ContinuousLinearMap.inr ℝ (CoordinateSpace m) ℝ)) y := by
      change HasFDerivAt (Function.uncurry φ ∘ fun z : ℝ ↦ (t, z)) _ y
      exact hφ.hasFDerivAt.comp y (hasFDerivAt_prodMk_right t y)
    simpa using hfx.hasDerivAt
  rw [multitimeTransportOp_eq_fderiv hg.differentiableAt, hg.fderiv,
    multitimeTransportOp_eq_fderiv hg₀.differentiableAt, hg₀.fderiv,
    multitimeTransportOp_eq_fderiv hc, hφx.deriv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.inl_apply]
  have hsplit : (v, fderiv ℝ c t v) = (v, (0 : ℝ)) + (fderiv ℝ c t v) • ((0 : CoordinateSpace m),
      (1 : ℝ)) := by ext <;> simp
  rw [hsplit, map_add, map_smul, smul_eq_mul]

/-- Joint spacetime differentiability and canonical multitime chain rule for a spatially shifted
profile $u(\tau, x) = \phi(\tau, x + c(\tau))$:
$\sum_{i=1}^m \partial_{\tau^i}[\phi(\tau, x + c(\tau))] =
(\sum_{i=1}^m \partial_{\tau^i} \phi)(\tau, x + c(\tau)) +
(\sum_{i=1}^m \partial_{\tau^i} c(\tau))\,\partial_x \phi(\tau, x + c(\tau))$. -/
theorem canonicalMultitimeOp_comp_spatialShift {m : ℕ}
    {φ : CoordinateSpace m → ℝ → ℝ} {c : CoordinateSpace m → ℝ}
    {τ : CoordinateSpace m} {x : ℝ}
    (hφ : DifferentiableAt ℝ (Function.uncurry φ) (τ, x + c τ))
    (hc : DifferentiableAt ℝ c τ) :
    DifferentiableAt ℝ (Function.uncurry fun τ' x' ↦ φ τ' (x' + c τ')) (τ, x) ∧
      canonicalMultitimeOp (fun τ' ↦ φ τ' (x + c τ')) τ =
        canonicalMultitimeOp (fun τ' ↦ φ τ' (x + c τ)) τ +
          canonicalMultitimeOp c τ * deriv (φ τ) (x + c τ) := by
  simpa only [multitimeTransportOp_const_one] using
    multitimeTransportOp_comp_spatialShift (fun _ _ ↦ 1) hφ hc

end CharacteristicLiftAndShift

section CharacteristicProjection

/-- The final time coordinate $\tau^m = \tau_{m-1}$ on `CoordinateSpace m` for $m \ge 1$. -/
def lastTime {m : ℕ} [NeZero m] (τ : CoordinateSpace m) : ℝ :=
  τ ⟨m - 1, Nat.sub_lt (NeZero.pos m) zero_lt_one⟩

theorem lastTime_def {m : ℕ} [NeZero m] (τ : CoordinateSpace m) :
    lastTime τ = τ ⟨m - 1, Nat.sub_lt (NeZero.pos m) zero_lt_one⟩ := (rfl)

/-- Continuous linear map projecting `CoordinateSpace m` onto its final coordinate `lastTime`. -/
def lastTimeCLM (m : ℕ) [NeZero m] : CoordinateSpace m →L[ℝ] ℝ :=
  EuclideanSpace.proj ⟨m - 1, Nat.sub_lt (NeZero.pos m) zero_lt_one⟩

@[simp, grind =]
theorem lastTimeCLM_apply (m : ℕ) [NeZero m] (τ : CoordinateSpace m) :
    lastTimeCLM m τ = lastTime τ := (rfl)

/-- Characteristic invariants $\omega_j = \tau^m - \tau^j$ ($j = 1, \dots, m - 1$) annihilated by
the canonical multitime operator $\sum_{i=1}^m \partial_{\tau^i}$. -/
def charCoords {m : ℕ} [NeZero m] (τ : CoordinateSpace m) : CoordinateSpace (m - 1) :=
  WithLp.toLp 2 fun j : Fin (m - 1) ↦ lastTime τ - τ ⟨j.1, by omega⟩

theorem charCoords_def {m : ℕ} [NeZero m] (τ : CoordinateSpace m) :
    charCoords τ = WithLp.toLp 2 fun j : Fin (m - 1) ↦ lastTime τ - τ ⟨j.1, by omega⟩ := (rfl)

@[simp, grind =]
theorem charCoords_apply {m : ℕ} [NeZero m] (τ : CoordinateSpace m) (j : Fin (m - 1)) :
    charCoords τ j = lastTime τ - τ ⟨j.1, by omega⟩ := (rfl)

/-- Bundled continuous linear map computing the characteristic coordinates `charCoords`. -/
def charCoordsCLM (m : ℕ) [NeZero m] : CoordinateSpace m →L[ℝ] CoordinateSpace (m - 1) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m - 1) ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j : Fin (m - 1) ↦
      lastTimeCLM m - EuclideanSpace.proj ⟨j.1, by omega⟩)

@[simp, grind =]
theorem charCoordsCLM_apply (m : ℕ) [NeZero m] (τ : CoordinateSpace m) :
    charCoordsCLM m τ = charCoords τ := (rfl)

@[simp, grind =]
theorem lastTime_onesTimeVec (m : ℕ) [NeZero m] :
    lastTime (onesTimeVec m) = 1 := by simp [lastTime_def]

@[simp, grind =]
theorem charCoords_onesTimeVec (m : ℕ) [NeZero m] :
    charCoords (onesTimeVec m) = 0 := by ext j; simp [charCoords_apply]

variable {m : ℕ} [NeZero m]

/-- Global differentiability of `lastTime`. -/
theorem differentiable_lastTime : Differentiable ℝ (lastTime (m := m)) :=
  (lastTimeCLM m).differentiable

/-- Smoothness of `lastTime` of arbitrary order `k`. -/
theorem contDiff_lastTime {k : WithTop ℕ∞} : ContDiff ℝ k (lastTime (m := m)) :=
  (lastTimeCLM m).contDiff

/-- Global differentiability of `charCoords`. -/
theorem differentiable_charCoords : Differentiable ℝ (charCoords (m := m)) :=
  (charCoordsCLM m).differentiable

/-- Smoothness of `charCoords` of arbitrary order `k`. -/
theorem contDiff_charCoords {k : WithTop ℕ∞} : ContDiff ℝ k (charCoords (m := m)) :=
  (charCoordsCLM m).contDiff

@[simp, grind =]
theorem lastTime_charLift (ω : CoordinateSpace (m - 1)) :
    lastTime (charLift ω) = 0 := by simp [lastTime_def]

@[simp, grind =]
theorem lastTime_add_smul_onesTimeVec (τ : CoordinateSpace m) (s : ℝ) :
    lastTime (τ + s • onesTimeVec m) = lastTime τ + s := by simp [lastTime_def]

@[simp, grind =]
theorem charCoords_charLift (ω : CoordinateSpace (m - 1)) :
    charCoords (charLift ω) = ω := by ext j; simp [charCoords_apply, j.2]

@[simp, grind =]
theorem charCoords_add_smul_onesTimeVec (τ : CoordinateSpace m) (s : ℝ) :
    charCoords (τ + s • onesTimeVec m) = charCoords τ := by
  ext j
  simp only [charCoords_apply, lastTime_add_smul_onesTimeVec, PiLp.add_apply, PiLp.smul_apply,
    onesTimeVec_apply, smul_eq_mul, mul_one]
  ring

/-- Characteristic decomposition identity: lifting `charCoords τ` recovers the projection of `τ`
along `onesTimeVec m` onto the hyperplane $\tau^m = 0$. -/
theorem charLift_charCoords (τ : CoordinateSpace m) :
    charLift (charCoords τ) = τ - lastTime τ • onesTimeVec m := by
  ext i
  by_cases hi : i.1 < m - 1
  · simp only [charLift_apply, hi, ↓reduceDIte, charCoords_apply, PiLp.sub_apply, PiLp.smul_apply,
      onesTimeVec_apply, smul_eq_mul, mul_one]
    ring
  · have hi_fin : i = ⟨m - 1, Nat.sub_lt (NeZero.pos m) zero_lt_one⟩ := Fin.ext (by dsimp; omega)
    simp [charLift_apply, hi, lastTime_def, ← hi_fin]

@[simp, grind =]
theorem canonicalMultitimeOp_lastTime (τ : CoordinateSpace m) :
    canonicalMultitimeOp lastTime τ = 1 := by
  rw [canonicalMultitimeOp_eq_fderiv (differentiable_lastTime τ)]
  change fderiv ℝ ⇑(lastTimeCLM m) τ (onesTimeVec m) = 1
  rw [(lastTimeCLM m).fderiv, lastTimeCLM_apply, lastTime_onesTimeVec]

/-- For $m \ge 1$, `lastTime` is a global classical solution of the canonical unit-rhs transport
constraint $\sum_{i=1}^m \partial_{\tau^i} v = 1$. -/
theorem isUnitTransportSol_lastTime : IsUnitTransportSol (lastTime (m := m)) :=
  isUnitTransportSol_iff.mpr fun τ ↦ ⟨differentiable_lastTime τ, canonicalMultitimeOp_lastTime τ⟩

/-- Any function of `charCoords τ` differentiable at `charCoords τ` is annihilated at `τ` by
`canonicalMultitimeOp`. -/
theorem canonicalMultitimeOp_comp_charCoords {ψ : CoordinateSpace (m - 1) → ℝ}
    {τ : CoordinateSpace m} (hψ : DifferentiableAt ℝ ψ (charCoords τ)) :
    canonicalMultitimeOp (fun τ' ↦ ψ (charCoords τ')) τ = 0 := by
  have hcomp : HasFDerivAt (fun τ' ↦ ψ (charCoords τ'))
      ((fderiv ℝ ψ (charCoords τ)).comp (charCoordsCLM m)) τ :=
    hψ.hasFDerivAt.comp τ (charCoordsCLM m).hasFDerivAt
  rw [canonicalMultitimeOp_eq_fderiv hcomp.differentiableAt, hcomp.fderiv,
    ContinuousLinearMap.comp_apply, ← onesTimeVec_def, charCoordsCLM_apply,
    charCoords_onesTimeVec, map_zero]

/-- Any differentiable function $\psi(\omega_1, \dots, \omega_{m-1})$ of the characteristic
coordinates `charCoords` is a global classical solution of the homogeneous transport equation
$\sum_{i=1}^m \partial_{\tau^i} w = 0$. -/
theorem isHomogTransportSol_comp_charCoords {ψ : CoordinateSpace (m - 1) → ℝ}
    (hψ : Differentiable ℝ ψ) : IsHomogTransportSol (fun τ ↦ ψ (charCoords τ)) :=
  isHomogTransportSol_iff.mpr fun τ ↦
    ⟨(hψ (charCoords τ)).comp τ (differentiable_charCoords τ),
      canonicalMultitimeOp_comp_charCoords (hψ (charCoords τ))⟩

/-- Every global classical solution `w` of the homogeneous transport equation
$\sum_{i=1}^m \partial_{\tau^i} w = 0$ is constant along characteristic lines
$r \mapsto \tau + r\,\mathbf{1}_m$ and therefore satisfies
$w(\tau) = w(\mathrm{charLift}(\mathrm{charCoords}(\tau)))$. -/
theorem eq_comp_charLift_charCoords_of_isHomogTransportSol {w : CoordinateSpace m → ℝ}
    (hw : IsHomogTransportSol w) (τ : CoordinateSpace m) :
    w τ = w (charLift (charCoords τ)) := by
  let g : ℝ → ℝ := fun r ↦ w (charLift (charCoords τ) + r • onesTimeVec m)
  have hg : ∀ r : ℝ, HasDerivAt g 0 r := fun r ↦ by
    have hpt := isHomogTransportSol_iff.mp hw (charLift (charCoords τ) + r • onesTimeVec m)
    simpa [g, hpt.2] using hasDerivAt_comp_add_smul_onesTimeVec hpt.1
  have hconst : g (lastTime τ) = g 0 :=
    is_const_of_deriv_eq_zero (fun r ↦ (hg r).differentiableAt) (fun r ↦ (hg r).deriv)
      (lastTime τ) 0
  simpa [g, charLift_charCoords] using hconst

/-- General classical solution of the homogeneous linear transport constraint
$\sum_{i=1}^m \partial_{\tau^i} w = 0$: for $m \ge 1$,
`w` is a global classical solution if and only if $w(\tau) = \psi(\omega_1, \dots, \omega_{m-1})$
for some globally differentiable $\psi : \mathbb{R}^{m-1} \to \mathbb{R}$. -/
theorem isHomogTransportSol_iff_exists_charCoords {w : CoordinateSpace m → ℝ} :
    IsHomogTransportSol w ↔
      ∃ ψ : CoordinateSpace (m - 1) → ℝ, Differentiable ℝ ψ ∧ w = fun τ ↦ ψ (charCoords τ) := by
  refine ⟨fun hw ↦ ⟨fun ω ↦ w (charLift ω), ?_, ?_⟩, ?_⟩
  · exact Differentiable.comp (fun τ ↦ (isHomogTransportSol_iff.mp hw τ).1) differentiable_charLift
  · ext τ
    exact eq_comp_charLift_charCoords_of_isHomogTransportSol hw τ
  · rintro ⟨ψ, hψ, rfl⟩
    exact isHomogTransportSol_comp_charCoords hψ

private theorem isUnitTransportSol_iff_isHomogTransportSol_sub_lastTime
    {v : CoordinateSpace m → ℝ} :
    IsUnitTransportSol v ↔ IsHomogTransportSol (fun τ ↦ v τ - lastTime τ) := by
  refine ⟨fun hv ↦ isHomogTransportSol_iff.mpr fun τ ↦ ?_,
    fun hw ↦ isUnitTransportSol_iff.mpr fun τ ↦ ?_⟩
  · obtain ⟨hv_diff, hv_op⟩ := isUnitTransportSol_iff.mp hv τ
    refine ⟨hv_diff.sub (differentiable_lastTime τ), ?_⟩
    have hsub : (fun τ' ↦ v τ' - lastTime τ') = fun τ' ↦ v τ' + (-1 : ℝ) * lastTime τ' := by
      ext τ'; ring
    rw [hsub, canonicalMultitimeOp_add hv_diff ((differentiable_lastTime τ).const_mul (-1)),
      canonicalMultitimeOp_const_mul, hv_op, canonicalMultitimeOp_lastTime]
    ring
  · obtain ⟨hw_diff, hw_op⟩ := isHomogTransportSol_iff.mp hw τ
    have hv_eq : v = fun τ' ↦ (v τ' - lastTime τ') + lastTime τ' := by
      ext τ'; ring
    refine ⟨by rw [hv_eq]; exact hw_diff.add (differentiable_lastTime τ), ?_⟩
    rw [hv_eq, canonicalMultitimeOp_add hw_diff (differentiable_lastTime τ), hw_op,
      canonicalMultitimeOp_lastTime, zero_add]

/-- General classical solution of the unit-rhs linear transport constraint
$\sum_{i=1}^m \partial_{\tau^i} v = 1$: for $m \ge 1$, `v` is a global
classical solution if and only if $v(\tau) = \tau^m + \psi(\omega_1, \dots, \omega_{m-1})$ for some
globally differentiable $\psi : \mathbb{R}^{m-1} \to \mathbb{R}$. -/
theorem isUnitTransportSol_iff_exists_charCoords {v : CoordinateSpace m → ℝ} :
    IsUnitTransportSol v ↔
      ∃ ψ : CoordinateSpace (m - 1) → ℝ, Differentiable ℝ ψ ∧
        v = fun τ ↦ lastTime τ + ψ (charCoords τ) := by
  rw [isUnitTransportSol_iff_isHomogTransportSol_sub_lastTime,
    isHomogTransportSol_iff_exists_charCoords]
  refine ⟨?_, ?_⟩
  · rintro ⟨ψ, hψ, hsub⟩
    refine ⟨ψ, hψ, funext fun τ ↦ ?_⟩
    have hτ := congrFun hsub τ
    linarith
  · rintro ⟨ψ, hψ, hv⟩
    refine ⟨ψ, hψ, funext fun τ ↦ ?_⟩
    have hτ := congrFun hv τ
    linarith

end CharacteristicProjection

end Papers.arxiv_2302_12608
