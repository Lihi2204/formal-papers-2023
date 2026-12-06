module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamas G. Molnar, Gabor Orosz, Aaron D.
   Ames, "On the Safety of Connected Cruise Control: Analysis and Synthesis with Control Barrier
   Functions", arXiv:2309.00074 (v1), https://arxiv.org/abs/2309.00074. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.Analysis.ODE.ExtendedClassK
public import PaperLib.Analysis.ODE.NagumoViability
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Section III (Part 1): Control Barrier Functions and Safety Filters

Formalization of Section III (control-affine systems, Nagumo's theorem, Control Barrier
Functions, and quadratic-program safety filters) of Molnar, Orosz, and Ames, *"On the Safety
of Connected Cruise Control: Analysis and Synthesis with Control Barrier Functions"*
(`arXiv:2309.00074v1`), proved under standard Lean axioms using canonical
`ODE.IsExtendedClassKInf` and `ODE.IsForwardInvariant`. Extended CBFs and Corollaries 1–2 live
in `Papers.arxiv_2309_00074.ExtendedCBF`.

## Source correspondence

- Compiled source: `2023_cdc.tex` (Section III,
  `arXiv:2309.00074v1`):
  - Eqs. (7)–(10): `controlSystemField`, `closedLoopField`, `scalarInputMap`, `safeSet`,
    `safeBoundary`, `IsSafeClosedLoop`, `IsSafeClosedLoopOn`, `IsSafeTimeClosedLoop`,
    `IsSafeTimeClosedLoopOn`, `lieDerivF`, `lieDerivG`, `scalarLieDerivG`, `barrierDeriv`,
    `locallyLipschitz_closedLoopField`.
  - Theorem 1: `nagumo_safety_sufficiency`,
    `nagumo_safety_necessity`, `nagumo_safety_iff`.
  - Definition 1:
    `IsControlBarrierFunctionWith`, `IsControlBarrierFunction`, `iSup_barrierDeriv_ereal`,
    `cbf_condition_iff_lieDerivG_zero`.
  - Theorem 2: `cbf_safety_theorem`,
    `nagumo_condition_of_cbf_safety_condition`.
  - Eqs. (15)–(20):
    `cbfFilterDefect`, `cbfSafetyFilter`, `scalarSafeInput`, `scalarSafetyFilter`.
-/

public section

open Filter Metric Set Topology
open scoped NNReal RealInnerProductSpace

namespace Papers.arxiv_2309_00074

/-! ## 1. Control-Affine Systems, Safe Sets, and Lie Derivatives -/

section SafeSets
variable {E : Type*}

/-- Superlevel safe set `{x | 0 ≤ h x}` defined by a barrier function `h : E → ℝ`. -/
def safeSet (h : E → ℝ) : Set E := {x : E | 0 ≤ h x}
theorem safeSet_def (h : E → ℝ) : safeSet h = {x : E | 0 ≤ h x} := by rw [safeSet]
@[simp, grind =] theorem mem_safeSet_iff {h : E → ℝ} {x : E} : x ∈ safeSet h ↔ 0 ≤ h x := Iff.rfl

/-- Zero level set `{x | h x = 0}` associated with `h : E → ℝ`. -/
def safeBoundary (h : E → ℝ) : Set E := {x : E | h x = 0}
theorem safeBoundary_def (h : E → ℝ) : safeBoundary h = {x : E | h x = 0} := by rw [safeBoundary]
@[simp, grind =] theorem mem_safeBoundary_iff {h : E → ℝ} {x : E} :
    x ∈ safeBoundary h ↔ h x = 0 := Iff.rfl

theorem safeBoundary_subset_safeSet (h : E → ℝ) : safeBoundary h ⊆ safeSet h :=
  fun _ hx ↦ (mem_safeBoundary_iff.mp hx).ge

variable [TopologicalSpace E]
theorem isClosed_safeSet {h : E → ℝ} (hh : Continuous h) : IsClosed (safeSet h) :=
  isClosed_Ici.preimage hh
theorem isClosed_safeBoundary {h : E → ℝ} (hh : Continuous h) : IsClosed (safeBoundary h) :=
  isClosed_singleton.preimage hh

/-- Any point where a continuous barrier `h` is strictly positive lies in `interior (safeSet h)`.
-/
theorem safeSet_mem_nhds_of_pos {h : E → ℝ} (hh : Continuous h) {x : E} (hpos : 0 < h x) :
    safeSet h ∈ 𝓝 x :=
  Filter.mem_of_superset ((isOpen_lt continuous_const hh).mem_nhds hpos) fun _ hy ↦
    mem_safeSet_iff.mpr (le_of_lt hy)
end SafeSets

section ControlAffine
variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Control-affine open-loop vector field `f x + g x u`. -/
def controlSystemField (f : E → E) (g : E → (U →L[ℝ] E)) (x : E) (u : U) : E := f x + g x u
theorem controlSystemField_def (f : E → E) (g : E → (U →L[ℝ] E)) (x : E) (u : U) :
    controlSystemField f g x u = f x + g x u := by rw [controlSystemField]
@[simp, grind =] theorem controlSystemField_apply (f : E → E) (g : E → (U →L[ℝ] E)) (x : E)
    (u : U) : controlSystemField f g x u = f x + g x u := by rw [controlSystemField]

/-- Closed-loop vector field `f x + g x (k x)` under state-feedback controller `k`. -/
def closedLoopField (f : E → E) (g : E → (U →L[ℝ] E)) (k : E → U) (x : E) : E := f x + g x (k x)
theorem closedLoopField_def (f : E → E) (g : E → (U →L[ℝ] E)) (k : E → U) (x : E) :
    closedLoopField f g k x = f x + g x (k x) := by rw [closedLoopField]
@[simp, grind =] theorem closedLoopField_apply (f : E → E) (g : E → (U →L[ℝ] E)) (k : E → U)
    (x : E) : closedLoopField f g k x = f x + g x (k x) := by rw [closedLoopField]
theorem closedLoopField_eq_controlSystemField (f : E → E) (g : E → (U →L[ℝ] E)) (k : E → U)
    (x : E) : closedLoopField f g k x = controlSystemField f g x (k x) := by
  rw [closedLoopField_apply, controlSystemField_apply]

/-- Single-input actuator map `u ↦ u • gVec x` from `ℝ` to `E`. -/
noncomputable def scalarInputMap (gVec : E → E) (x : E) : ℝ →L[ℝ] E :=
  ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (gVec x)
theorem scalarInputMap_def (gVec : E → E) (x : E) :
    scalarInputMap gVec x = ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (gVec x) := by
  rw [scalarInputMap]
@[simp, grind =] theorem scalarInputMap_apply (gVec : E → E) (x : E) (u : ℝ) :
    scalarInputMap gVec x u = u • gVec x := by rw [scalarInputMap]; rfl
theorem controlSystemField_scalarInputMap (f gVec : E → E) (x : E) (u : ℝ) :
    controlSystemField f (scalarInputMap gVec) x u = f x + u • gVec x := by
  rw [controlSystemField_apply, scalarInputMap_apply]
theorem closedLoopField_scalarInputMap (f gVec : E → E) (k : E → ℝ) (x : E) :
    closedLoopField f (scalarInputMap gVec) k x = f x + k x • gVec x := by
  rw [closedLoopField_apply, scalarInputMap_apply]

/-- Closed-loop safety of `S` for `f + g ∘ k` on the whole space `E`. -/
def IsSafeClosedLoop (f : E → E) (g : E → (U →L[ℝ] E)) (k : E → U) (S : Set E) : Prop :=
  ODE.IsForwardInvariant (closedLoopField f g k) S
theorem isSafeClosedLoop_def (f : E → E) (g : E → (U →L[ℝ] E)) (k : E → U) (S : Set E) :
    IsSafeClosedLoop f g k S = ODE.IsForwardInvariant (closedLoopField f g k) S := by
  rw [IsSafeClosedLoop]
@[grind =] theorem isSafeClosedLoop_iff {f : E → E} {g : E → (U →L[ℝ] E)} {k : E → U} {S : Set E} :
    IsSafeClosedLoop f g k S ↔ ∀ x₀ ∈ S, ∀ x : ℝ → E,
      ODE.IsGlobalForwardODESol (closedLoopField f g k) Set.univ x₀ x → ∀ t, 0 ≤ t → x t ∈ S :=
  Iff.rfl

/-- Domain-relative closed-loop safety of `S` inside domain `Ω` for `f + g ∘ k`. -/
def IsSafeClosedLoopOn (f : E → E) (g : E → (U →L[ℝ] E)) (k : E → U) (Ω S : Set E) : Prop :=
  ODE.IsForwardInvariantOn (closedLoopField f g k) Ω S
theorem isSafeClosedLoopOn_def (f : E → E) (g : E → (U →L[ℝ] E)) (k : E → U) (Ω S : Set E) :
    IsSafeClosedLoopOn f g k Ω S = ODE.IsForwardInvariantOn (closedLoopField f g k) Ω S := by
  rw [IsSafeClosedLoopOn]
@[grind =] theorem isSafeClosedLoopOn_iff {f : E → E} {g : E → (U →L[ℝ] E)} {k : E → U}
    {Ω S : Set E} : IsSafeClosedLoopOn f g k Ω S ↔ ∀ x₀ ∈ S, ∀ x : ℝ → E,
      ODE.IsGlobalForwardODESol (closedLoopField f g k) Ω x₀ x → ∀ t, 0 ≤ t → x t ∈ S :=
  Iff.rfl

/-- Domain-relative closed-loop safety of `S` inside `Ω` for a time-varying control-affine
system `x'(t) = f t (x t) + g (x t) (k t (x t))`. -/
def IsSafeTimeClosedLoopOn (f : ℝ → E → E) (g : E → (U →L[ℝ] E)) (k : ℝ → E → U)
    (Ω S : Set E) : Prop :=
  ∀ x₀ ∈ S, ∀ x : ℝ → E,
    ODE.IsGlobalODESolutionIci (fun t z ↦ f t z + g z (k t z)) x₀ x →
    (∀ t ∈ Ici (0 : ℝ), x t ∈ Ω) → ∀ t, 0 ≤ t → x t ∈ S
theorem isSafeTimeClosedLoopOn_def (f : ℝ → E → E) (g : E → (U →L[ℝ] E)) (k : ℝ → E → U)
    (Ω S : Set E) : IsSafeTimeClosedLoopOn f g k Ω S = (∀ x₀ ∈ S, ∀ x : ℝ → E,
      ODE.IsGlobalODESolutionIci (fun t z ↦ f t z + g z (k t z)) x₀ x →
      (∀ t ∈ Ici (0 : ℝ), x t ∈ Ω) → ∀ t, 0 ≤ t → x t ∈ S) := by
  rw [IsSafeTimeClosedLoopOn]
@[grind =] theorem isSafeTimeClosedLoopOn_iff {f : ℝ → E → E} {g : E → (U →L[ℝ] E)}
    {k : ℝ → E → U} {Ω S : Set E} : IsSafeTimeClosedLoopOn f g k Ω S ↔
      ∀ x₀ ∈ S, ∀ x : ℝ → E,
        ODE.IsGlobalODESolutionIci (fun t z ↦ f t z + g z (k t z)) x₀ x →
        (∀ t ∈ Ici (0 : ℝ), x t ∈ Ω) → ∀ t, 0 ≤ t → x t ∈ S := by
  rw [IsSafeTimeClosedLoopOn]

/-- Global closed-loop safety of `S` for a time-varying control-affine system on `Set.univ`. -/
def IsSafeTimeClosedLoop (f : ℝ → E → E) (g : E → (U →L[ℝ] E)) (k : ℝ → E → U) (S : Set E) :
    Prop := IsSafeTimeClosedLoopOn f g k Set.univ S
theorem isSafeTimeClosedLoop_def (f : ℝ → E → E) (g : E → (U →L[ℝ] E)) (k : ℝ → E → U)
    (S : Set E) : IsSafeTimeClosedLoop f g k S = IsSafeTimeClosedLoopOn f g k Set.univ S := by
  rw [IsSafeTimeClosedLoop]
@[grind =] theorem isSafeTimeClosedLoop_iff {f : ℝ → E → E} {g : E → (U →L[ℝ] E)}
    {k : ℝ → E → U} {S : Set E} : IsSafeTimeClosedLoop f g k S ↔ ∀ x₀ ∈ S, ∀ x : ℝ → E,
      ODE.IsGlobalODESolutionIci (fun t z ↦ f t z + g z (k t z)) x₀ x → ∀ t, 0 ≤ t → x t ∈ S := by
  simp [IsSafeTimeClosedLoop, isSafeTimeClosedLoopOn_iff]

theorem isSafeClosedLoopOn_iff_isSafeTimeClosedLoopOn {f : E → E} {g : E → (U →L[ℝ] E)}
    {k : E → U} {Ω S : Set E} :
    IsSafeClosedLoopOn f g k Ω S ↔ IsSafeTimeClosedLoopOn (fun _ ↦ f) g (fun _ ↦ k) Ω S := by
  simp only [isSafeClosedLoopOn_iff, isSafeTimeClosedLoopOn_iff,
    ODE.isGlobalForwardODESol_iff_isGlobalODESolutionIci]
  constructor <;> intro h x₀ hx₀ x hsol
  · intro hΩ t ht; exact h x₀ hx₀ x ⟨hsol, hΩ⟩ t ht
  · exact h x₀ hx₀ x hsol.1 hsol.2

theorem isSafeClosedLoop_iff_isSafeTimeClosedLoop {f : E → E} {g : E → (U →L[ℝ] E)}
    {k : E → U} {S : Set E} :
    IsSafeClosedLoop f g k S ↔ IsSafeTimeClosedLoop (fun _ ↦ f) g (fun _ ↦ k) S := by
  rw [IsSafeClosedLoop, ODE.IsForwardInvariant, ← isSafeClosedLoopOn_def,
    isSafeClosedLoopOn_iff_isSafeTimeClosedLoopOn, isSafeTimeClosedLoop_def]

/-- Drift Lie derivative $L_f h(x) = \nabla h(x) f(x)$. -/
noncomputable def lieDerivF (h : E → ℝ) (f : E → E) (x : E) : ℝ := fderiv ℝ h x (f x)
theorem lieDerivF_def (h : E → ℝ) (f : E → E) (x : E) : lieDerivF h f x = fderiv ℝ h x (f x) := by
  rw [lieDerivF]
@[simp, grind =] theorem lieDerivF_apply (h : E → ℝ) (f : E → E) (x : E) :
    lieDerivF h f x = fderiv ℝ h x (f x) := by rw [lieDerivF]

/-- Control Lie derivative $L_g h(x) = \nabla h(x) \circ g(x)$ as a bounded linear functional. -/
noncomputable def lieDerivG (h : E → ℝ) (g : E → (U →L[ℝ] E)) (x : E) : U →L[ℝ] ℝ :=
  (fderiv ℝ h x).comp (g x)
theorem lieDerivG_def (h : E → ℝ) (g : E → (U →L[ℝ] E)) (x : E) :
    lieDerivG h g x = (fderiv ℝ h x).comp (g x) := by rw [lieDerivG]
@[simp, grind =] theorem lieDerivG_apply (h : E → ℝ) (g : E → (U →L[ℝ] E)) (x : E) (u : U) :
    lieDerivG h g x u = fderiv ℝ h x (g x u) := by rw [lieDerivG]; rfl

/-- Single-input scalar control Lie derivative $L_g h(x) = \nabla h(x) g(x) \in \mathbb{R}$. -/
noncomputable def scalarLieDerivG (h : E → ℝ) (gVec : E → E) (x : E) : ℝ := fderiv ℝ h x (gVec x)
theorem scalarLieDerivG_def (h : E → ℝ) (gVec : E → E) (x : E) :
    scalarLieDerivG h gVec x = fderiv ℝ h x (gVec x) := by rw [scalarLieDerivG]
@[simp, grind =] theorem scalarLieDerivG_apply (h : E → ℝ) (gVec : E → E) (x : E) :
    scalarLieDerivG h gVec x = fderiv ℝ h x (gVec x) := by rw [scalarLieDerivG]

@[grind =] theorem lieDerivG_scalarInputMap (h : E → ℝ) (gVec : E → E) (x : E) (u : ℝ) :
    lieDerivG h (scalarInputMap gVec) x u = scalarLieDerivG h gVec x * u := by
  simp only [lieDerivG_apply, scalarInputMap_apply, map_smul, smul_eq_mul,
    scalarLieDerivG_apply, mul_comm]

theorem lieDerivG_scalarInputMap_eq_zero_iff (h : E → ℝ) (gVec : E → E) (x : E) :
    lieDerivG h (scalarInputMap gVec) x = 0 ↔ scalarLieDerivG h gVec x = 0 :=
  ⟨fun hz ↦ by simpa only [lieDerivG_scalarInputMap, mul_one, zero_apply] using
    DFunLike.congr_fun hz 1,
   fun hz ↦ ContinuousLinearMap.ext fun u ↦ by
    simp only [lieDerivG_scalarInputMap, hz, zero_mul, zero_apply]⟩

/-- Time derivative $\dot{h}(x, u) = L_f h(x) + L_g h(x) u$ along the control-affine system. -/
noncomputable def barrierDeriv (h : E → ℝ) (f : E → E) (g : E → (U →L[ℝ] E)) (x : E) (u : U) : ℝ :=
  lieDerivF h f x + lieDerivG h g x u
theorem barrierDeriv_def (h : E → ℝ) (f : E → E) (g : E → (U →L[ℝ] E)) (x : E) (u : U) :
    barrierDeriv h f g x u = lieDerivF h f x + lieDerivG h g x u := by rw [barrierDeriv]
@[simp, grind =] theorem barrierDeriv_apply (h : E → ℝ) (f : E → E) (g : E → (U →L[ℝ] E)) (x : E)
    (u : U) : barrierDeriv h f g x u = lieDerivF h f x + lieDerivG h g x u := by rw [barrierDeriv]

theorem barrierDeriv_eq_fderiv (h : E → ℝ) (f : E → E) (g : E → (U →L[ℝ] E)) (x : E) (u : U) :
    barrierDeriv h f g x u = fderiv ℝ h x (controlSystemField f g x u) := by
  simp only [barrierDeriv_apply, lieDerivF_apply, lieDerivG_apply,
    controlSystemField_apply, map_add]

theorem barrierDeriv_closedLoop (h : E → ℝ) (f : E → E) (g : E → (U →L[ℝ] E)) (k : E → U)
    (x : E) : barrierDeriv h f g x (k x) = fderiv ℝ h x (closedLoopField f g k x) :=
  barrierDeriv_eq_fderiv h f g x (k x)

theorem hasDerivWithinAt_barrier_comp {h : E → ℝ} {f : E → E} {g : E → (U →L[ℝ] E)}
    {k : E → U} {γ : ℝ → E} {s : Set ℝ} {t : ℝ} (hh : DifferentiableAt ℝ h (γ t))
    (hγ : HasDerivWithinAt γ (closedLoopField f g k (γ t)) s t) :
    HasDerivWithinAt (h ∘ γ) (barrierDeriv h f g (γ t) (k (γ t))) s t := by
  rw [barrierDeriv_closedLoop]; exact hh.hasFDerivAt.comp_hasDerivWithinAt t hγ

/-- If the drift `f`, actuator map `g`, and state-feedback law `k` are locally Lipschitz, then
the closed-loop vector field `closedLoopField f g k` is locally Lipschitz. -/
theorem locallyLipschitz_closedLoopField
    {f : E → E} {g : E → (U →L[ℝ] E)} {k : E → U}
    (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) (hk : LocallyLipschitz k) :
    LocallyLipschitz (closedLoopField f g k) := by
  intro x₀
  obtain ⟨Kf, sf, hsf, hLf⟩ := hf x₀
  obtain ⟨Kg, sg, hsg, hLg⟩ := hg x₀
  obtain ⟨Kk, sk, hsk, hLk⟩ := hk x₀
  refine ⟨Kf + Kg * (Kk + ‖k x₀‖₊) + (Kg + ‖g x₀‖₊) * Kk, sf ∩ sg ∩ sk ∩ ball x₀ 1,
    inter_mem (inter_mem (inter_mem hsf hsg) hsk) (ball_mem_nhds x₀ zero_lt_one),
    lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy ↦ ?_⟩
  have hkx : ‖k x‖ ≤ (Kk : ℝ) + ‖k x₀‖ := by
    have h2 : ‖k x - k x₀‖ ≤ (Kk : ℝ) * dist x x₀ := by
      simpa only [dist_eq_norm] using hLk.dist_le_mul x hx.1.2 x₀ (mem_of_mem_nhds hsk)
    have h3 : (Kk : ℝ) * dist x x₀ ≤ (Kk : ℝ) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (mem_ball.mp hx.2).le Kk.coe_nonneg
    linarith [norm_le_norm_sub_add (k x) (k x₀)]
  have hgy : ‖g y‖ ≤ (Kg : ℝ) + ‖g x₀‖ := by
    have h2 : ‖g y - g x₀‖ ≤ (Kg : ℝ) * dist y x₀ := by
      simpa only [dist_eq_norm] using hLg.dist_le_mul y hy.1.1.2 x₀ (mem_of_mem_nhds hsg)
    have h3 : (Kg : ℝ) * dist y x₀ ≤ (Kg : ℝ) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (mem_ball.mp hy.2).le Kg.coe_nonneg
    linarith [norm_le_norm_sub_add (g y) (g x₀)]
  have hdiff : closedLoopField f g k x - closedLoopField f g k y =
      (f x - f y) + ((g x - g y) (k x) + g y (k x - k y)) := by
    simp only [closedLoopField_apply, sub_apply, map_sub]; abel
  have hnorm_le : ‖closedLoopField f g k x - closedLoopField f g k y‖ ≤
      ‖f x - f y‖ + ‖g x - g y‖ * ‖k x‖ + ‖g y‖ * ‖k x - k y‖ := by
    rw [hdiff]
    linarith [norm_add_le (f x - f y) ((g x - g y) (k x) + g y (k x - k y)),
      norm_add_le ((g x - g y) (k x)) (g y (k x - k y)),
      (g x - g y).le_opNorm (k x), (g y).le_opNorm (k x - k y)]
  have hf_lip : ‖f x - f y‖ ≤ (Kf : ℝ) * dist x y := by
    simpa only [dist_eq_norm] using hLf.dist_le_mul x hx.1.1.1 y hy.1.1.1
  have hg_lip : ‖g x - g y‖ ≤ (Kg : ℝ) * dist x y := by
    simpa only [dist_eq_norm] using hLg.dist_le_mul x hx.1.1.2 y hy.1.1.2
  have hk_lip : ‖k x - k y‖ ≤ (Kk : ℝ) * dist x y := by
    simpa only [dist_eq_norm] using hLk.dist_le_mul x hx.1.2 y hy.1.2
  have hg_t := mul_le_mul hg_lip hkx (norm_nonneg (k x)) (mul_nonneg Kg.coe_nonneg dist_nonneg)
  have hk_t := mul_le_mul hgy hk_lip (norm_nonneg (k x - k y))
    (add_nonneg Kg.coe_nonneg (norm_nonneg (g x₀)))
  rw [dist_eq_norm]; push_cast; nlinarith
end ControlAffine

/-! ## 2. Nagumo's Viability Theorem for Locally Lipschitz Fields and $C^1$ Superlevel Sets -/

section NagumoSection
variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- **Locally Lipschitz Nagumo viability theorem**: on `[ProperSpace E]`, if `S` is closed, `v` is
locally Lipschitz, and `v x ∈ tangentConeAt ℝ≥0 S x` for every `x ∈ S`, then every trajectory `γ`
on `[0, T]` starting at `γ 0 ∈ S` stays in `S` on `[0, T]`. -/
theorem nagumo_viability_of_locallyLipschitz [ProperSpace E]
    {S : Set E} (hS : IsClosed S) {v : E → E} (hv : LocallyLipschitz v)
    (htan : ∀ x ∈ S, v x ∈ tangentConeAt ℝ≥0 S x)
    {T : ℝ} {γ : ℝ → E} (hγ0 : γ 0 ∈ S) (hγ_cont : ContinuousOn γ (Icc 0 T))
    (hγ : ∀ t ∈ Ico 0 T, HasDerivWithinAt γ (v (γ t)) (Ici t) t) :
    ∀ t ∈ Icc 0 T, γ t ∈ S := by
  intro t₀ ht₀
  obtain ⟨R, hR⟩ :=
    (isCompact_Icc.image_of_continuousOn hγ_cont).isBounded.subset_closedBall (γ 0)
  have hR_nn : 0 ≤ R := by
    simpa only [mem_closedBall, dist_self] using hR ⟨0, ⟨le_rfl, ht₀.1.trans ht₀.2⟩, rfl⟩
  let K : Set E := closedBall (γ 0) (2 * R + 1)
  obtain ⟨L, hL⟩ :=
    hv.locallyLipschitzOn.exists_lipschitzOnWith_of_compact (isCompact_closedBall (γ 0) _)
  have hSne : S.Nonempty := ⟨γ 0, hγ0⟩
  let φ : ℝ → ℝ := fun t ↦ Metric.infDist (γ t) S
  let gFun : ℝ → ℝ := fun t ↦ Real.exp (-(L : ℝ) * t) * φ t
  have hg_cont : ContinuousOn gFun (Icc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      ((Metric.continuous_infDist_pt S).comp_continuousOn hγ_cont)
  have hdini : ∀ t ∈ Ico 0 T, ∀ ε > 0, ∀ δ > 0,
      ∃ h ∈ Ioo 0 δ, gFun (t + h) ≤ gFun t + ε * h := by
    intro t ht ε hε δ hδ
    have hγt_ball : dist (γ t) (γ 0) ≤ R := by
      simpa only [mem_closedBall] using hR ⟨t, Ico_subset_Icc_self ht, rfl⟩
    have hγt_K : γ t ∈ K := by rw [mem_closedBall]; linarith
    rcases hS.exists_infDist_eq_dist hSne (γ t) with ⟨p, hpS, hp_dist⟩
    have hp_K : p ∈ K := by
      rw [mem_closedBall]
      have htri := dist_triangle p (γ t) (γ 0)
      rw [dist_comm p (γ t), ← hp_dist] at htri
      linarith [Metric.infDist_le_dist_of_mem (x := γ t) hγ0]
    rcases ODE.mem_tangentConeAt_nnreal_iff_seq.mp (htan p hpS) with
      ⟨h, q, hh_pos, hh0, hqS, hq_lim⟩
    have hγ_slope : Tendsto (fun k ↦ (h k)⁻¹ • (γ (t + h k) - γ t)) atTop (𝓝 (v (γ t))) := by
      have h1 := hasDerivWithinAt_iff_tendsto_slope.mp ((hγ t ht).mono Ioi_subset_Ici_self)
      rw [sdiff_singleton_eq_self (lt_irrefl t)] at h1
      have hadd : Tendsto (fun k ↦ t + h k) atTop (𝓝[>] t) :=
        tendsto_nhdsWithin_iff.mpr ⟨by simpa using tendsto_const_nhds.add hh0,
          Eventually.of_forall fun k ↦ by simpa [mem_Ioi] using hh_pos k⟩
      exact (h1.comp hadd).congr fun k ↦ by
        simp only [Function.comp_def, slope_def_module, add_sub_cancel_left]
    let r : ℕ → ℝ := fun k ↦
      ‖(h k)⁻¹ • (γ (t + h k) - γ t) - v (γ t)‖ + ‖(h k)⁻¹ • (q k - p) - v p‖
    have hr0 : Tendsto r atTop (𝓝 0) := by
      simpa only [add_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp hγ_slope).add
        (tendsto_iff_norm_sub_tendsto_zero.mp hq_lim)
    rcases ((hh0.eventually (gt_mem_nhds hδ)).and (hr0.eventually (gt_mem_nhds hε))).exists with
      ⟨k, hhk_lt, hrk_lt⟩
    refine ⟨h k, ⟨hh_pos k, hhk_lt⟩, ?_⟩
    have hhk : 0 < h k := hh_pos k
    have hsplit : γ (t + h k) - q k = (γ t - p) + h k • (v (γ t) - v p) +
        h k • (((h k)⁻¹ • (γ (t + h k) - γ t) - v (γ t)) -
          ((h k)⁻¹ • (q k - p) - v p)) := by
      simp only [smul_sub, smul_smul, mul_inv_cancel₀ hhk.ne', one_smul]; abel
    have hφ_le : φ (t + h k) ≤ (1 + (L : ℝ) * h k) * φ t + h k * r k := by
      have h1 : φ (t + h k) ≤ ‖γ (t + h k) - q k‖ := by
        simpa only [dist_eq_norm] using Metric.infDist_le_dist_of_mem (hqS k)
      have htri2 : ‖h k • (((h k)⁻¹ • (γ (t + h k) - γ t) - v (γ t)) -
          ((h k)⁻¹ • (q k - p) - v p))‖ ≤ h k * r k := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hhk]
        exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) hhk.le
      have htri1 := (norm_add_le _ _).trans
        (add_le_add (norm_add_le (γ t - p) (h k • (v (γ t) - v p))) htri2)
      rw [← hsplit, norm_smul, Real.norm_eq_abs, abs_of_pos hhk] at htri1
      have hnorm_p : ‖γ t - p‖ = φ t := by rw [← dist_eq_norm, ← hp_dist]
      have hlip : ‖v (γ t) - v p‖ ≤ (L : ℝ) * φ t := by
        simpa only [dist_eq_norm, φ, hp_dist] using hL.dist_le_mul (γ t) hγt_K p hp_K
      linarith [mul_le_mul_of_nonneg_left hlip hhk.le]
    have hexp_fac : Real.exp (-(L : ℝ) * h k) * (1 + (L : ℝ) * h k) ≤ 1 := by
      have h1 := mul_le_mul_of_nonneg_left
        (show 1 + (L : ℝ) * h k ≤ Real.exp ((L : ℝ) * h k) by
          linarith [Real.add_one_le_exp ((L : ℝ) * h k)])
        (Real.exp_pos (-(L : ℝ) * h k)).le
      rwa [← Real.exp_add, show -(L : ℝ) * h k + (L : ℝ) * h k = 0 by ring, Real.exp_zero] at h1
    have hterm1 : Real.exp (-(L : ℝ) * (t + h k)) * ((1 + (L : ℝ) * h k) * φ t) ≤ gFun t := by
      have heq : Real.exp (-(L : ℝ) * (t + h k)) * ((1 + (L : ℝ) * h k) * φ t) =
          (Real.exp (-(L : ℝ) * h k) * (1 + (L : ℝ) * h k)) * gFun t := by
        have hsp : Real.exp (-(L : ℝ) * (t + h k)) =
            Real.exp (-(L : ℝ) * t) * Real.exp (-(L : ℝ) * h k) := by rw [← Real.exp_add]; ring_nf
        rw [hsp]; dsimp only [gFun]; ring
      rw [heq]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hexp_fac
        (mul_nonneg (Real.exp_pos _).le Metric.infDist_nonneg)
    have hterm2 : Real.exp (-(L : ℝ) * (t + h k)) * (h k * r k) ≤ ε * h k := by
      have hexp1 : Real.exp (-(L : ℝ) * (t + h k)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [L.coe_nonneg, ht.1, hhk])
      have hrk_nn : 0 ≤ r k := add_nonneg (norm_nonneg _) (norm_nonneg _)
      have h1 := mul_le_mul_of_nonneg_right hexp1 (mul_nonneg hhk.le hrk_nn)
      have h2 := mul_le_mul_of_nonneg_left hrk_lt.le hhk.le
      linarith
    have hmul_φ := mul_le_mul_of_nonneg_left hφ_le (Real.exp_pos (-(L : ℝ) * (t + h k))).le
    dsimp only [gFun] at hterm1 ⊢
    linarith [mul_add (Real.exp (-(L : ℝ) * (t + h k))) ((1 + (L : ℝ) * h k) * φ t) (h k * r k)]
  have hg0 : gFun 0 = 0 := by
    simp only [gFun, φ, mul_zero, Real.exp_zero, Metric.infDist_zero_of_mem hγ0]
  exact (hS.mem_iff_infDist_zero hSne).mpr (le_antisymm
    (nonpos_of_mul_nonpos_right
      (hg0 ▸ ODE.le_of_lower_dini_nonpos hg_cont hdini t₀ ht₀) (Real.exp_pos _))
    Metric.infDist_nonneg)

/-- **Global forward viability from locally Lipschitz field and tangent-cone condition**. -/
theorem isForwardInvariant_of_locallyLipschitz_tangentCone [ProperSpace E]
    {S : Set E} (hS : IsClosed S) {v : E → E} (hv : LocallyLipschitz v)
    (htan : ∀ x ∈ S, v x ∈ tangentConeAt ℝ≥0 S x) : ODE.IsForwardInvariant v S :=
  fun _ hx₀ _ hγ t ht ↦
    nagumo_viability_of_locallyLipschitz hS hv htan (hγ.apply_zero.symm ▸ hx₀)
      (hγ.continuousOn.mono Icc_subset_Ici_self)
      (fun _ hs ↦ hγ.hasDerivWithinAt_Ici hs.1) t ⟨ht, le_rfl⟩

/-- A nonzero Fréchet derivative admits a direction on which it is strictly positive. -/
theorem exists_pos_fderiv_of_fderiv_ne_zero {h : E → ℝ} {x : E}
    (hne : fderiv ℝ h x ≠ 0) : ∃ u : E, 0 < fderiv ℝ h x u := by
  have ⟨u, hu⟩ : ∃ u : E, fderiv ℝ h x u ≠ 0 := by
    by_contra hnot; push Not at hnot; exact hne (ContinuousLinearMap.ext hnot)
  rcases lt_or_gt_of_ne hu with hneg | hpos
  · exact ⟨-u, by simpa only [map_neg, neg_pos] using hneg⟩
  · exact ⟨u, hpos⟩

/-- Moving from `h x = 0` in a strict ascent direction `0 < fderiv ℝ h x d` eventually stays in
`safeSet h` for small positive times. -/
theorem add_smul_mem_safeSet_eventually_of_pos_fderiv {h : E → ℝ} {x d : E}
    (hx : h x = 0) (hd : DifferentiableAt ℝ h x) (hpos : 0 < fderiv ℝ h x d) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), x + t • d ∈ safeSet h := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • d) d 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const d).const_add x
  have hcomp : HasDerivAt (fun t : ℝ ↦ h (x + t • d)) (fderiv ℝ h x d) 0 :=
    (by simpa only [zero_smul, add_zero] using hd.hasFDerivAt :
      HasFDerivAt h (fderiv ℝ h x) (x + (0 : ℝ) • d)).comp_hasDerivAt 0 hline
  have hgt : ∀ᶠ t in 𝓝[>] (0 : ℝ), (0 : ℝ) < t⁻¹ * (h (x + t • d) - h x) := by
    filter_upwards [hcomp.tendsto_slope_zero_right (Ioi_mem_nhds hpos)] with t ht
    simpa only [Function.comp_def, mem_preimage, mem_Ioi, zero_add, zero_smul,
      add_zero, smul_eq_mul] using ht
  filter_upwards [hgt, self_mem_nhdsWithin] with t ht (htpos : (0 : ℝ) < t)
  rw [mem_safeSet_iff]; have hmul := mul_pos htpos ht
  rw [mul_inv_cancel_left₀ htpos.ne', hx, sub_zero] at hmul; exact hmul.le

/-- Any ray direction `v` whose small positive steps remain in `S` lies in `tangentConeAt`. -/
theorem mem_tangentConeAt_nnreal_of_eventually_add_smul_mem
    {S : Set E} {x v : E} (hmem : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), x + t • v ∈ S) :
    v ∈ tangentConeAt ℝ≥0 S x := by
  refine mem_tangentConeAt_of_seq (𝓝[>] (0 : ℝ)) (fun t : ℝ ↦ Real.toNNReal t⁻¹)
    (fun t : ℝ ↦ t • v)
    (by simpa only [id_eq, zero_smul] using ((continuous_id.tendsto (0 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).smul_const v) hmem
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [NNReal.smul_def, Real.coe_toNNReal _ (inv_nonneg.mpr ht.le),
    smul_smul, inv_mul_cancel₀ ht.ne', one_smul]

/-- **Bouligand tangent-cone lemma for $C^1$ superlevel sets**: at `x ∈ safeSet h`, if `0 < h x`
or `h` is differentiable at `x` with `fderiv ℝ h x ≠ 0` and `0 ≤ fderiv ℝ h x w`, then
`w ∈ tangentConeAt ℝ≥0 (safeSet h) x`. -/
theorem mem_tangentConeAt_safeSet_of_fderiv_nonneg {h : E → ℝ} (hh : Continuous h)
    {x w : E} (hx : x ∈ safeSet h)
    (hd : h x = 0 → DifferentiableAt ℝ h x ∧ fderiv ℝ h x ≠ 0 ∧ 0 ≤ fderiv ℝ h x w) :
    w ∈ tangentConeAt ℝ≥0 (safeSet h) x := by
  rcases (mem_safeSet_iff.mp hx).eq_or_lt with hzero | hpos
  · obtain ⟨hdiff, hne, hnonneg⟩ := hd hzero.symm
    obtain ⟨u, hu⟩ := exists_pos_fderiv_of_fderiv_ne_zero hne
    have hlim : Tendsto (fun ε : ℝ ↦ w + ε • u) (𝓝[>] (0 : ℝ)) (𝓝 w) := by
      simpa only [id_eq, zero_smul, add_zero] using tendsto_const_nhds.add
        (((continuous_id.tendsto (0 : ℝ)).mono_left
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).smul_const u)
    refine (ODE.isClosed_tangentConeAt (safeSet h) x).mem_of_tendsto hlim
      (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦
        mem_tangentConeAt_nnreal_of_eventually_add_smul_mem
          (add_smul_mem_safeSet_eventually_of_pos_fderiv hzero.symm hdiff (by
            rw [map_add, map_smul, smul_eq_mul]; nlinarith)))
  · rw [ODE.tangentConeAt_eq_univ_of_mem_interior
      (mem_interior_iff_mem_nhds.mpr (safeSet_mem_nhds_of_pos hh hpos))]; trivial

/-- **Nagumo sufficiency**: `0 ≤ barrierDeriv h f g x (k x)` on `safeBoundary h` implies safety
of `safeSet h` for locally Lipschitz closed-loop fields on `[ProperSpace E]`. -/
theorem nagumo_safety_sufficiency [ProperSpace E]
    {f : E → E} {g : E → (U →L[ℝ] E)} {k : E → U} {h : E → ℝ} (hh_cont : Continuous h)
    (hh_diff : ∀ x ∈ safeBoundary h, DifferentiableAt ℝ h x)
    (hh_grad : ∀ x ∈ safeBoundary h, fderiv ℝ h x ≠ 0)
    (hklip : LocallyLipschitz (closedLoopField f g k))
    (hnag : ∀ x ∈ safeBoundary h, 0 ≤ barrierDeriv h f g x (k x)) :
    IsSafeClosedLoop f g k (safeSet h) :=
  isForwardInvariant_of_locallyLipschitz_tangentCone (isClosed_safeSet hh_cont) hklip fun x hx ↦
    mem_tangentConeAt_safeSet_of_fderiv_nonneg hh_cont hx fun h0 ↦
      ⟨hh_diff x h0, hh_grad x h0, by rw [← barrierDeriv_closedLoop]; exact hnag x h0⟩

/-- **Nagumo necessity**: closed-loop safety of `safeSet h` implies
`0 ≤ barrierDeriv h f g x (k x)` at any boundary point admitting a global forward solution. -/
theorem nagumo_safety_necessity
    {f : E → E} {g : E → (U →L[ℝ] E)} {k : E → U} {h : E → ℝ}
    (hsafe : IsSafeClosedLoop f g k (safeSet h)) {x : E} (hx : x ∈ safeBoundary h)
    (hh_diff : DifferentiableAt ℝ h x)
    (hex : ∃ γ : ℝ → E, ODE.IsGlobalForwardODESol (closedLoopField f g k) Set.univ x γ) :
    0 ≤ barrierDeriv h f g x (k x) := by
  obtain ⟨γ, hγ⟩ := hex
  have hderiv : HasDerivWithinAt (h ∘ γ) (barrierDeriv h f g x (k x)) (Ici 0) 0 := by
    simpa only [hγ.apply_zero] using hasDerivWithinAt_barrier_comp (k := k) (γ := γ) (s := Ici 0)
      (t := 0) (by rwa [hγ.apply_zero])
      (by simpa only [hγ.apply_zero] using hγ.hasDerivWithinAt le_rfl)
  have hzero : (h ∘ γ) 0 = 0 := by
    rw [Function.comp_apply, hγ.apply_zero]; exact mem_safeBoundary_iff.mp hx
  have hslope := hasDerivWithinAt_iff_tendsto_slope.mp hderiv
  rw [show Ici (0 : ℝ) \ {0} = Ioi (0 : ℝ) by ext t; simp [lt_iff_le_and_ne, ne_comm]] at hslope
  refine ge_of_tendsto hslope (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ ?_)
  rw [slope_def_field, sub_zero, hzero, sub_zero]
  exact div_nonneg (hsafe x (safeBoundary_subset_safeSet h hx) γ hγ t ht.le) ht.le

/-- **Nagumo safety equivalence**: on `[ProperSpace E]`, closed-loop safety of `safeSet h` is
equivalent to `0 ≤ barrierDeriv h f g x (k x)` on `safeBoundary h`. -/
theorem nagumo_safety_iff [ProperSpace E]
    {f : E → E} {g : E → (U →L[ℝ] E)} {k : E → U} {h : E → ℝ}
    (hh_diff : Differentiable ℝ h) (hh_grad : ∀ x ∈ safeBoundary h, fderiv ℝ h x ≠ 0)
    (hklip : LocallyLipschitz (closedLoopField f g k))
    (hex : ∀ x ∈ safeBoundary h,
      ∃ γ : ℝ → E, ODE.IsGlobalForwardODESol (closedLoopField f g k) Set.univ x γ) :
    IsSafeClosedLoop f g k (safeSet h) ↔
      ∀ x ∈ safeBoundary h, 0 ≤ barrierDeriv h f g x (k x) :=
  ⟨fun hsafe x hx ↦ nagumo_safety_necessity hsafe hx (hh_diff x) (hex x hx),
   fun hnag ↦ nagumo_safety_sufficiency hh_diff.continuous (fun x _ ↦ hh_diff x) hh_grad hklip
     hnag⟩
end NagumoSection

/-! ## 3. Control Barrier Functions and CBF Safety Theorem -/

section CBFDefinition
variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- **Control Barrier Function with extended class-$\mathcal{K}_\infty$ function `α`**. -/
def IsControlBarrierFunctionWith (f : E → E) (g : E → (U →L[ℝ] E)) (h : E → ℝ) (α : ℝ → ℝ) :
    Prop :=
  Differentiable ℝ h ∧ ODE.IsExtendedClassKInf α ∧
    ∀ x ∈ safeSet h, ((-α (h x) : ℝ) : EReal) < ⨆ u : U, ((barrierDeriv h f g x u : ℝ) : EReal)
theorem isControlBarrierFunctionWith_def (f : E → E) (g : E → (U →L[ℝ] E)) (h : E → ℝ)
    (α : ℝ → ℝ) : IsControlBarrierFunctionWith f g h α = (Differentiable ℝ h ∧
      ODE.IsExtendedClassKInf α ∧ ∀ x ∈ safeSet h,
        ((-α (h x) : ℝ) : EReal) < ⨆ u : U, ((barrierDeriv h f g x u : ℝ) : EReal)) := by
  rw [IsControlBarrierFunctionWith]
@[grind =] theorem isControlBarrierFunctionWith_iff {f : E → E} {g : E → (U →L[ℝ] E)} {h : E → ℝ}
    {α : ℝ → ℝ} : IsControlBarrierFunctionWith f g h α ↔ Differentiable ℝ h ∧
      ODE.IsExtendedClassKInf α ∧ ∀ x ∈ safeSet h,
        ((-α (h x) : ℝ) : EReal) < ⨆ u : U, ((barrierDeriv h f g x u : ℝ) : EReal) := Iff.rfl

/-- **Control Barrier Function**: there exists `α` satisfying `IsControlBarrierFunctionWith`. -/
def IsControlBarrierFunction (f : E → E) (g : E → (U →L[ℝ] E)) (h : E → ℝ) : Prop :=
  ∃ α : ℝ → ℝ, IsControlBarrierFunctionWith f g h α
theorem isControlBarrierFunction_def (f : E → E) (g : E → (U →L[ℝ] E)) (h : E → ℝ) :
    IsControlBarrierFunction f g h = ∃ α : ℝ → ℝ, IsControlBarrierFunctionWith f g h α := by
  rw [IsControlBarrierFunction]
@[grind =] theorem isControlBarrierFunction_iff {f : E → E} {g : E → (U →L[ℝ] E)} {h : E → ℝ} :
    IsControlBarrierFunction f g h ↔ ∃ α : ℝ → ℝ, IsControlBarrierFunctionWith f g h α := Iff.rfl

/-- Exact evaluation of `⨆ u : U, ((barrierDeriv h f g x u : ℝ) : EReal)`. -/
theorem iSup_barrierDeriv_ereal (h : E → ℝ) (f : E → E) (g : E → (U →L[ℝ] E)) (x : E)
    [Decidable (lieDerivG h g x = 0)] :
    (⨆ u : U, ((barrierDeriv h f g x u : ℝ) : EReal)) =
      if lieDerivG h g x = 0 then ((lieDerivF h f x : ℝ) : EReal) else ⊤ := by
  split_ifs with hz
  · rw [show (fun u : U ↦ ((barrierDeriv h f g x u : ℝ) : EReal)) =
        fun _ ↦ ((lieDerivF h f x : ℝ) : EReal) from
      funext fun u ↦ by simp only [barrierDeriv_apply, hz, zero_apply, add_zero], iSup_const]
  · rw [iSup_eq_top]; intro b hb
    have ⟨u₀, hu₀⟩ : ∃ u₀ : U, lieDerivG h g x u₀ ≠ 0 := by
      by_contra hnot; push Not at hnot; exact hz (ContinuousLinearMap.ext hnot)
    cases b using EReal.rec with
    | bot => exact ⟨0, EReal.bot_lt_coe _⟩
    | top => exact absurd hb (lt_irrefl ⊤)
    | coe r =>
        refine ⟨((r + 1 - lieDerivF h f x) / lieDerivG h g x u₀) • u₀, ?_⟩
        rw [EReal.coe_lt_coe_iff, barrierDeriv_apply, map_smul, smul_eq_mul,
          div_mul_cancel₀ _ hu₀]; linarith

/-- Equivalence between the supremum CBF condition and the `lieDerivG h g x = 0` implication. -/
theorem cbf_condition_iff_lieDerivG_zero (h : E → ℝ) (f : E → E) (g : E → (U →L[ℝ] E))
    (α : ℝ → ℝ) (x : E) :
    (((-α (h x) : ℝ) : EReal) < ⨆ u : U, ((barrierDeriv h f g x u : ℝ) : EReal)) ↔
      (lieDerivG h g x = 0 → -α (h x) < lieDerivF h f x) := by
  classical rw [iSup_barrierDeriv_ereal]; split_ifs with hz
  · rw [EReal.coe_lt_coe_iff]; exact ⟨fun h _ ↦ h, fun h ↦ h hz⟩
  · exact ⟨fun _ h0 ↦ False.elim (hz h0), fun _ ↦ EReal.coe_lt_top _⟩

/-- The supremum CBF condition is equivalent to the existence of a strict-inequality input `u`. -/
theorem cbf_condition_iff_exists (h : E → ℝ) (f : E → E) (g : E → (U →L[ℝ] E))
    (α : ℝ → ℝ) (x : E) :
    (((-α (h x) : ℝ) : EReal) < ⨆ u : U, ((barrierDeriv h f g x u : ℝ) : EReal)) ↔
      ∃ u : U, -α (h x) < barrierDeriv h f g x u := by
  simp only [lt_iSup_iff, EReal.coe_lt_coe_iff]

/-- Along `safeBoundary h`, any CBF satisfies `fderiv ℝ h x ≠ 0`. -/
theorem IsControlBarrierFunctionWith.fderiv_ne_zero_on_safeBoundary
    {f : E → E} {g : E → (U →L[ℝ] E)} {h : E → ℝ} {α : ℝ → ℝ}
    (hcbf : IsControlBarrierFunctionWith f g h α) :
    ∀ x ∈ safeBoundary h, fderiv ℝ h x ≠ 0 := fun x hx hgrad ↦ by
  have hlt := ((cbf_condition_iff_lieDerivG_zero h f g α x).mp
    (hcbf.2.2 x (safeBoundary_subset_safeSet h hx)))
    (ContinuousLinearMap.ext fun u ↦ by simp only [lieDerivG_apply, hgrad, zero_apply])
  have hlf : lieDerivF h f x = 0 := by simp only [lieDerivF_apply, hgrad, zero_apply]
  have ha0 : α (h x) = 0 := by rw [mem_safeBoundary_iff.mp hx, hcbf.2.1.map_zero]
  linarith

/-- The CBF inequality on `safeSet h` implies Nagumo's boundary condition on `safeBoundary h`. -/
theorem nagumo_condition_of_cbf_safety_condition
    {f : E → E} {g : E → (U →L[ℝ] E)} {k : E → U} {h : E → ℝ} {α : ℝ → ℝ} (hα0 : α 0 = 0)
    (hcbf : ∀ x ∈ safeSet h, -α (h x) ≤ barrierDeriv h f g x (k x)) :
    ∀ x ∈ safeBoundary h, 0 ≤ barrierDeriv h f g x (k x) := fun x hx ↦ by
  have h1 := hcbf x (safeBoundary_subset_safeSet h hx)
  rwa [mem_safeBoundary_iff.mp hx, hα0, neg_zero] at h1

/-- **CBF safety theorem**: on `[ProperSpace E]`, if `h` is a CBF with
`ODE.IsExtendedClassKInf α`, `closedLoopField f g k` is locally Lipschitz, and
`-α (h x) ≤ barrierDeriv h f g x (k x)` on `safeSet h`, then `safeSet h` is closed-loop safe. -/
theorem cbf_safety_theorem [ProperSpace E]
    {f : E → E} {g : E → (U →L[ℝ] E)} {k : E → U} {h : E → ℝ} {α : ℝ → ℝ}
    (hcbf : IsControlBarrierFunctionWith f g h α)
    (hklip : LocallyLipschitz (closedLoopField f g k))
    (hsafe_cond : ∀ x ∈ safeSet h, -α (h x) ≤ barrierDeriv h f g x (k x)) :
    IsSafeClosedLoop f g k (safeSet h) :=
  nagumo_safety_sufficiency hcbf.1.continuous (fun x _ ↦ hcbf.1 x)
    hcbf.fderiv_ne_zero_on_safeBoundary hklip
    (nagumo_condition_of_cbf_safety_condition hcbf.2.1.map_zero hsafe_cond)
end CBFDefinition

/-! ## 4. Safety Filter Quadratic Program (Vector and Scalar Forms) -/

section SafetyFilterDefect
variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Safety-filter constraint violation defect
$\eta(x) = -L_f h(x) - L_g h(x) k_{\rm d}(x) - \alpha(h(x))$. -/
noncomputable def cbfFilterDefect (h : E → ℝ) (f : E → E) (g : E → (U →L[ℝ] E))
    (α : ℝ → ℝ) (kd : E → U) (x : E) : ℝ :=
  -lieDerivF h f x - lieDerivG h g x (kd x) - α (h x)
theorem cbfFilterDefect_def (h : E → ℝ) (f : E → E) (g : E → (U →L[ℝ] E))
    (α : ℝ → ℝ) (kd : E → U) (x : E) :
    cbfFilterDefect h f g α kd x = -lieDerivF h f x - lieDerivG h g x (kd x) - α (h x) := by
  rw [cbfFilterDefect]
@[simp, grind =] theorem cbfFilterDefect_apply (h : E → ℝ) (f : E → E) (g : E → (U →L[ℝ] E))
    (α : ℝ → ℝ) (kd : E → U) (x : E) :
    cbfFilterDefect h f g α kd x = -lieDerivF h f x - lieDerivG h g x (kd x) - α (h x) := by
  rw [cbfFilterDefect]
theorem cbfFilterDefect_eq_neg_barrierDeriv_sub (h : E → ℝ) (f : E → E) (g : E → (U →L[ℝ] E))
    (α : ℝ → ℝ) (kd : E → U) (x : E) :
    cbfFilterDefect h f g α kd x = -α (h x) - barrierDeriv h f g x (kd x) := by
  simp only [cbfFilterDefect_apply, barrierDeriv_apply]; ring
end SafetyFilterDefect

section SafetyFilterQP
variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- Riesz representative vector in `U` of `lieDerivG h g x : U →L[ℝ] ℝ`. -/
noncomputable def lieDerivGVec (h : E → ℝ) (g : E → (U →L[ℝ] E)) (x : E) : U :=
  (InnerProductSpace.toDual ℝ U).symm (lieDerivG h g x)
theorem lieDerivGVec_def (h : E → ℝ) (g : E → (U →L[ℝ] E)) (x : E) :
    lieDerivGVec h g x = (InnerProductSpace.toDual ℝ U).symm (lieDerivG h g x) := by
  rw [lieDerivGVec]
@[simp, grind =] theorem inner_lieDerivGVec (h : E → ℝ) (g : E → (U →L[ℝ] E)) (x : E) (u : U) :
    ⟪lieDerivGVec h g x, u⟫ = lieDerivG h g x u := InnerProductSpace.toDual_symm_apply
theorem lieDerivGVec_eq_zero_iff (h : E → ℝ) (g : E → (U →L[ℝ] E)) (x : E) :
    lieDerivGVec h g x = 0 ↔ lieDerivG h g x = 0 := by
  simp only [lieDerivGVec_def, LinearIsometryEquiv.map_eq_zero_iff]
theorem norm_lieDerivGVec (h : E → ℝ) (g : E → (U →L[ℝ] E)) (x : E) :
    ‖lieDerivGVec h g x‖ = ‖lieDerivG h g x‖ := by
  rw [lieDerivGVec_def, LinearIsometryEquiv.norm_map]

/-- Closed-form CBF-QP safety filter projecting `kd x` onto `barrierDeriv h f g x u ≥ -α (h x)`. -/
noncomputable def cbfSafetyFilter (h : E → ℝ) (f : E → E) (g : E → (U →L[ℝ] E))
    (α : ℝ → ℝ) (kd : E → U) (x : E) : U := by
  classical
  exact if lieDerivG h g x = 0 then kd x
    else kd x + (max 0 (cbfFilterDefect h f g α kd x) / ‖lieDerivGVec h g x‖ ^ 2) •
      lieDerivGVec h g x
theorem cbfSafetyFilter_def (h : E → ℝ) (f : E → E) (g : E → (U →L[ℝ] E))
    (α : ℝ → ℝ) (kd : E → U) (x : E) [Decidable (lieDerivG h g x = 0)] :
    cbfSafetyFilter h f g α kd x =
      if lieDerivG h g x = 0 then kd x
      else kd x + (max 0 (cbfFilterDefect h f g α kd x) / ‖lieDerivGVec h g x‖ ^ 2) •
        lieDerivGVec h g x := by unfold cbfSafetyFilter; split_ifs <;> rfl

@[simp, grind =] theorem cbfSafetyFilter_of_lieDerivG_eq_zero {h : E → ℝ} {f : E → E}
    {g : E → (U →L[ℝ] E)} {α : ℝ → ℝ} {kd : E → U} {x : E} (hz : lieDerivG h g x = 0) :
    cbfSafetyFilter h f g α kd x = kd x := by
  classical simp only [cbfSafetyFilter_def, hz, ↓reduceIte]
@[simp, grind =] theorem cbfSafetyFilter_of_lieDerivG_ne_zero {h : E → ℝ} {f : E → E}
    {g : E → (U →L[ℝ] E)} {α : ℝ → ℝ} {kd : E → U} {x : E} (hne : lieDerivG h g x ≠ 0) :
    cbfSafetyFilter h f g α kd x =
      kd x + (max 0 (cbfFilterDefect h f g α kd x) / ‖lieDerivGVec h g x‖ ^ 2) •
        lieDerivGVec h g x := by
  classical simp only [cbfSafetyFilter_def, hne, ↓reduceIte]

/-- Feasibility of `cbfSafetyFilter` whenever `lieDerivG h g x = 0 → -α (h x) ≤ lieDerivF h f x`. -/
theorem cbfSafetyFilter_satisfies_safety_condition
    {h : E → ℝ} {f : E → E} {g : E → (U →L[ℝ] E)} {α : ℝ → ℝ} {kd : E → U} {x : E}
    (hfeas : lieDerivG h g x = 0 → -α (h x) ≤ lieDerivF h f x) :
    -α (h x) ≤ barrierDeriv h f g x (cbfSafetyFilter h f g α kd x) := by
  by_cases hz : lieDerivG h g x = 0
  · rw [cbfSafetyFilter_of_lieDerivG_eq_zero hz, barrierDeriv_apply, hz, zero_apply, add_zero]
    exact hfeas hz
  · have hns : ‖lieDerivGVec h g x‖ ^ 2 ≠ 0 :=
      pow_ne_zero 2 (norm_ne_zero_iff.mpr (mt (lieDerivGVec_eq_zero_iff h g x).mp hz))
    rw [cbfSafetyFilter_of_lieDerivG_ne_zero hz, barrierDeriv_apply, map_add, map_smul,
      smul_eq_mul, ← inner_lieDerivGVec h g x (lieDerivGVec h g x), real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ hns, cbfFilterDefect_apply]
    linarith [le_max_right (0 : ℝ) (-lieDerivF h f x - lieDerivG h g x (kd x) - α (h x))]

/-- Orthogonal-projection Pythagorean inequality for `cbfSafetyFilter`. -/
theorem norm_sub_cbfSafetyFilter_sq_le
    {h : E → ℝ} {f : E → E} {g : E → (U →L[ℝ] E)} {α : ℝ → ℝ} {kd : E → U} {x : E} {u : U}
    (hfeas : -α (h x) ≤ barrierDeriv h f g x u) :
    ‖cbfSafetyFilter h f g α kd x - kd x‖ ^ 2 + ‖u - cbfSafetyFilter h f g α kd x‖ ^ 2 ≤
      ‖u - kd x‖ ^ 2 := by
  set uStar := cbfSafetyFilter h f g α kd x
  have hid : ‖u - kd x‖ ^ 2 =
      ‖uStar - kd x‖ ^ 2 + ‖u - uStar‖ ^ 2 + 2 * ⟪uStar - kd x, u - uStar⟫ := by
    rw [show u - kd x = (uStar - kd x) + (u - uStar) by abel, norm_add_sq_real]
    linarith [real_inner_comm (uStar - kd x) (u - uStar)]
  have hinner_nn : 0 ≤ ⟪uStar - kd x, u - uStar⟫ := by
    by_cases hz : lieDerivG h g x = 0
    · simp [uStar, hz]
    · set η := cbfFilterDefect h f g α kd x
      rw [show uStar - kd x = (max 0 η / ‖lieDerivGVec h g x‖ ^ 2) • lieDerivGVec h g x by
          simp [uStar, η, hz],
        real_inner_smul_left, inner_lieDerivGVec, map_sub]
      rcases le_total η 0 with hη_le | hη_gt
      · simp [max_eq_left hη_le]
      · have hns : ‖lieDerivGVec h g x‖ ^ 2 ≠ 0 :=
          pow_ne_zero 2 (norm_ne_zero_iff.mpr (mt (lieDerivGVec_eq_zero_iff h g x).mp hz))
        have huStar_eq : lieDerivG h g x uStar = -lieDerivF h f x - α (h x) := by
          dsimp only [uStar]
          rw [cbfSafetyFilter_of_lieDerivG_ne_zero hz, map_add, map_smul, smul_eq_mul,
            ← inner_lieDerivGVec h g x (lieDerivGVec h g x), real_inner_self_eq_norm_sq,
            div_mul_cancel₀ _ hns]
          change lieDerivG h g x (kd x) + max 0 η = -lieDerivF h f x - α (h x)
          rw [max_eq_right hη_gt]; dsimp only [η]; rw [cbfFilterDefect_apply]; ring
        rw [barrierDeriv_apply] at hfeas
        exact mul_nonneg (div_nonneg (le_max_left 0 η) (sq_nonneg _)) (by linarith)
  linarith

/-- Optimality of `cbfSafetyFilter`: any feasible `u` has at least the squared distance to `kd x`.
-/
theorem norm_cbfSafetyFilter_sub_le
    {h : E → ℝ} {f : E → E} {g : E → (U →L[ℝ] E)} {α : ℝ → ℝ} {kd : E → U} {x : E} {u : U}
    (hfeas : -α (h x) ≤ barrierDeriv h f g x u) :
    ‖cbfSafetyFilter h f g α kd x - kd x‖ ^ 2 ≤ ‖u - kd x‖ ^ 2 := by
  linarith [norm_sub_cbfSafetyFilter_sq_le (h := h) (f := f) (g := g) (α := α) (kd := kd)
    (x := x) hfeas, sq_nonneg ‖u - cbfSafetyFilter h f g α kd x‖]

/-- Uniqueness of the global QP minimizer `cbfSafetyFilter`. -/
theorem eq_cbfSafetyFilter_of_norm_sub_sq_le
    {h : E → ℝ} {f : E → E} {g : E → (U →L[ℝ] E)} {α : ℝ → ℝ} {kd : E → U} {x : E} {u : U}
    (hfeas : -α (h x) ≤ barrierDeriv h f g x u)
    (hle : ‖u - kd x‖ ^ 2 ≤ ‖cbfSafetyFilter h f g α kd x - kd x‖ ^ 2) :
    u = cbfSafetyFilter h f g α kd x := by
  have hpy := norm_sub_cbfSafetyFilter_sq_le (h := h) (f := f) (g := g) (α := α) (kd := kd)
    (x := x) hfeas
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
    (by nlinarith [norm_nonneg (u - cbfSafetyFilter h f g α kd x)]) (norm_nonneg _)))
end SafetyFilterQP

section ScalarSafetyFilter
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Safe scalar threshold input $k_{\rm s}(x) = -(L_f h(x) + \alpha(h(x))) / L_g h(x)$. -/
noncomputable def scalarSafeInput (h : E → ℝ) (f gVec : E → E) (α : ℝ → ℝ) (x : E) : ℝ :=
  -(lieDerivF h f x + α (h x)) / scalarLieDerivG h gVec x
theorem scalarSafeInput_def (h : E → ℝ) (f gVec : E → E) (α : ℝ → ℝ) (x : E) :
    scalarSafeInput h f gVec α x = -(lieDerivF h f x + α (h x)) / scalarLieDerivG h gVec x := by
  rw [scalarSafeInput]
@[simp, grind =] theorem scalarSafeInput_apply (h : E → ℝ) (f gVec : E → E) (α : ℝ → ℝ) (x : E) :
    scalarSafeInput h f gVec α x = -(lieDerivF h f x + α (h x)) / scalarLieDerivG h gVec x := by
  rw [scalarSafeInput]

/-- When `scalarLieDerivG h gVec x < 0`, the scalar CBF safety inequality holds iff
`u ≤ scalarSafeInput h f gVec α x`. -/
theorem scalar_safety_condition_iff_le_of_neg {h : E → ℝ} {f gVec : E → E} {α : ℝ → ℝ}
    {x : E} (hneg : scalarLieDerivG h gVec x < 0) (u : ℝ) :
    -α (h x) ≤ barrierDeriv h f (scalarInputMap gVec) x u ↔
      u ≤ scalarSafeInput h f gVec α x := by
  rw [barrierDeriv_apply, lieDerivG_scalarInputMap, scalarSafeInput_apply, le_div_iff_of_neg hneg]
  constructor <;> intro h1 <;> linarith

/-- When `0 < scalarLieDerivG h gVec x`, the scalar CBF safety inequality holds iff
`scalarSafeInput h f gVec α x ≤ u`. -/
theorem scalar_safety_condition_iff_ge_of_pos {h : E → ℝ} {f gVec : E → E} {α : ℝ → ℝ}
    {x : E} (hpos : 0 < scalarLieDerivG h gVec x) (u : ℝ) :
    -α (h x) ≤ barrierDeriv h f (scalarInputMap gVec) x u ↔
      scalarSafeInput h f gVec α x ≤ u := by
  rw [barrierDeriv_apply, lieDerivG_scalarInputMap, scalarSafeInput_apply, div_le_iff₀ hpos]
  constructor <;> intro h1 <;> linarith

/-- Closed-form single-input scalar safety filter. -/
noncomputable def scalarSafetyFilter (h : E → ℝ) (f gVec : E → E) (α : ℝ → ℝ) (kd : E → ℝ)
    (x : E) : ℝ :=
  if scalarLieDerivG h gVec x < 0 then min (kd x) (scalarSafeInput h f gVec α x)
  else if 0 < scalarLieDerivG h gVec x then max (kd x) (scalarSafeInput h f gVec α x)
  else kd x
theorem scalarSafetyFilter_def (h : E → ℝ) (f gVec : E → E) (α : ℝ → ℝ) (kd : E → ℝ)
    (x : E) : scalarSafetyFilter h f gVec α kd x =
      if scalarLieDerivG h gVec x < 0 then min (kd x) (scalarSafeInput h f gVec α x)
      else if 0 < scalarLieDerivG h gVec x then max (kd x) (scalarSafeInput h f gVec α x)
      else kd x := by rw [scalarSafetyFilter]

@[grind =] theorem scalarSafetyFilter_eq_min_of_neg {h : E → ℝ} {f gVec : E → E} {α : ℝ → ℝ}
    {kd : E → ℝ} {x : E} (hneg : scalarLieDerivG h gVec x < 0) :
    scalarSafetyFilter h f gVec α kd x = min (kd x) (scalarSafeInput h f gVec α x) := by
  simp only [scalarSafetyFilter_def, hneg, ↓reduceIte]
@[grind =] theorem scalarSafetyFilter_eq_max_of_pos {h : E → ℝ} {f gVec : E → E} {α : ℝ → ℝ}
    {kd : E → ℝ} {x : E} (hpos : 0 < scalarLieDerivG h gVec x) :
    scalarSafetyFilter h f gVec α kd x = max (kd x) (scalarSafeInput h f gVec α x) := by
  simp only [scalarSafetyFilter_def, not_lt.mpr hpos.le, hpos, ↓reduceIte]
@[grind =] theorem scalarSafetyFilter_eq_kd_of_zero {h : E → ℝ} {f gVec : E → E} {α : ℝ → ℝ}
    {kd : E → ℝ} {x : E} (hz : scalarLieDerivG h gVec x = 0) :
    scalarSafetyFilter h f gVec α kd x = kd x := by
  simp only [scalarSafetyFilter_def, hz, lt_irrefl, ↓reduceIte]

/-- Coincidence between `cbfSafetyFilter` on `U = ℝ` and `scalarSafetyFilter`. -/
theorem cbfSafetyFilter_scalarInputMap_eq (h : E → ℝ) (f gVec : E → E) (α : ℝ → ℝ) (kd : E → ℝ)
    (x : E) :
    cbfSafetyFilter h f (scalarInputMap gVec) α kd x = scalarSafetyFilter h f gVec α kd x := by
  set lg := scalarLieDerivG h gVec x
  have hvec_eq : lieDerivGVec h (scalarInputMap gVec) x = lg := by
    simpa only [RCLike.inner_apply, conj_trivial, mul_one, one_mul, lieDerivG_scalarInputMap]
      using inner_lieDerivGVec h (scalarInputMap gVec) x (1 : ℝ)
  rcases lt_trichotomy lg 0 with hneg | hz | hpos
  · rw [cbfSafetyFilter_of_lieDerivG_ne_zero (mt (lieDerivG_scalarInputMap_eq_zero_iff h gVec x).mp
        hneg.ne), scalarSafetyFilter_eq_min_of_neg hneg, hvec_eq, Real.norm_eq_abs, sq_abs,
      smul_eq_mul, cbfFilterDefect_apply, lieDerivG_scalarInputMap, scalarSafeInput_apply]
    change kd x + (max 0 (-lieDerivF h f x - lg * kd x - α (h x)) / lg ^ 2) * lg =
      min (kd x) (-(lieDerivF h f x + α (h x)) / lg)
    rcases le_total (-lieDerivF h f x - lg * kd x - α (h x)) 0 with hle | hge
    · rw [max_eq_left hle, zero_div, zero_mul, add_zero,
        min_eq_left (by rw [le_div_iff_of_neg hneg]; linarith)]
    · rw [max_eq_right hge, min_eq_right (by rw [div_le_iff_of_neg hneg]; linarith)]
      have hlg_ne : lg ≠ 0 := hneg.ne; field_simp [hlg_ne]; ring
  · rw [cbfSafetyFilter_of_lieDerivG_eq_zero ((lieDerivG_scalarInputMap_eq_zero_iff h gVec x).mpr
      hz), scalarSafetyFilter_eq_kd_of_zero hz]
  · rw [cbfSafetyFilter_of_lieDerivG_ne_zero (mt (lieDerivG_scalarInputMap_eq_zero_iff h gVec x).mp
        hpos.ne'), scalarSafetyFilter_eq_max_of_pos hpos, hvec_eq, Real.norm_eq_abs, sq_abs,
      smul_eq_mul, cbfFilterDefect_apply, lieDerivG_scalarInputMap, scalarSafeInput_apply]
    change kd x + (max 0 (-lieDerivF h f x - lg * kd x - α (h x)) / lg ^ 2) * lg =
      max (kd x) (-(lieDerivF h f x + α (h x)) / lg)
    rcases le_total (-lieDerivF h f x - lg * kd x - α (h x)) 0 with hle | hge
    · rw [max_eq_left hle, zero_div, zero_mul, add_zero,
        max_eq_left (by rw [div_le_iff₀ hpos]; linarith)]
    · rw [max_eq_right hge, max_eq_right (by rw [le_div_iff₀ hpos]; linarith)]
      have hlg_ne : lg ≠ 0 := hpos.ne'; field_simp [hlg_ne]; ring

theorem scalarSafetyFilter_satisfies_safety_condition
    {h : E → ℝ} {f gVec : E → E} {α : ℝ → ℝ} {kd : E → ℝ} {x : E}
    (hfeas : scalarLieDerivG h gVec x = 0 → -α (h x) ≤ lieDerivF h f x) :
    -α (h x) ≤ barrierDeriv h f (scalarInputMap gVec) x (scalarSafetyFilter h f gVec α kd x) := by
  rw [← cbfSafetyFilter_scalarInputMap_eq]
  exact cbfSafetyFilter_satisfies_safety_condition fun hz ↦
    hfeas ((lieDerivG_scalarInputMap_eq_zero_iff h gVec x).mp hz)

theorem scalarSafetyFilter_sq_le
    {h : E → ℝ} {f gVec : E → E} {α : ℝ → ℝ} {kd : E → ℝ} {x : E} {u : ℝ}
    (hfeas : -α (h x) ≤ barrierDeriv h f (scalarInputMap gVec) x u) :
    (scalarSafetyFilter h f gVec α kd x - kd x) ^ 2 +
        (u - scalarSafetyFilter h f gVec α kd x) ^ 2 ≤ (u - kd x) ^ 2 := by
  rw [← cbfSafetyFilter_scalarInputMap_eq]
  simpa only [Real.norm_eq_abs, sq_abs] using
    norm_sub_cbfSafetyFilter_sq_le (h := h) (f := f) (g := scalarInputMap gVec)
      (α := α) (kd := kd) (x := x) hfeas
end ScalarSafetyFilter

end Papers.arxiv_2309_00074
