module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchao He, Yongli Song, Yonghui Xia,
   "Constant vorticity two-layer water flows in the \beta-plane approximation with centripetal
   forces", arXiv:2307.08522 (v2), https://arxiv.org/abs/2307.08522. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.IncompressibleVorticity.Basic

import Mathlib.Analysis.Normed.Group.Basic

/-!
# $\beta$-Plane Constant-Vorticity Multi-Layer Fluid Definitions

Domain geometry, vector-field notation, governing equations for 3D incompressible Euler flows in
the $\beta$-plane approximation with Coriolis and centripetal forces, modified pressure
transformation, constant vorticity, linear PDE reduction, and single-, two-, and $n$-layer
stratified fluid predicates.

## Main declarations

* `Papers.«arxiv-2307.08522».spatialPos`, `Papers.«arxiv-2307.08522».vecFieldOf`,
  `Papers.«arxiv-2307.08522».coriolisVec`
* `Papers.«arxiv-2307.08522».layerDomain`, `Papers.«arxiv-2307.08522».layerClosure`,
  `Papers.«arxiv-2307.08522».layerSpacetime`, `Papers.«arxiv-2307.08522».isOpen_layerDomain`,
  `Papers.«arxiv-2307.08522».isOpen_layerSpacetime`,
  `Papers.«arxiv-2307.08522».isConnected_layerDomain`,
  `Papers.«arxiv-2307.08522».layerClosure_subset_closure_layerDomain`
* `Papers.«arxiv-2307.08522».IsBetaPlaneEulerOn`,
  `Papers.«arxiv-2307.08522».IsTransformedBetaPlaneEulerOn`,
  `Papers.«arxiv-2307.08522».HasConstantVorticityOn`,
  `Papers.«arxiv-2307.08522».IsLinearizedVorticityPDEOn`
* `Papers.«arxiv-2307.08522».modifiedPressure`,
  `Papers.«arxiv-2307.08522».modifiedPressurePaperLiteral`,
  `Papers.«arxiv-2307.08522».pressureCoeffK`
* `Papers.«arxiv-2307.08522».HasFlatBedKinematicBC`,
  `Papers.«arxiv-2307.08522».HasInterfaceKinematicBC`,
  `Papers.«arxiv-2307.08522».HasBoundedYDeriv`,
  `Papers.«arxiv-2307.08522».HasBoundedSurfacePressureYDeriv`,
  `Papers.«arxiv-2307.08522».HasBoundedInteriorPressureYDeriv`
* `Papers.«arxiv-2307.08522».IsLowerLayerBetaPlaneFlow`,
  `Papers.«arxiv-2307.08522».IsTwoLayerBetaPlaneFlow`,
  `Papers.«arxiv-2307.08522».IsMultiLayerBetaPlaneFlow`

## Source correspondence

* Section 2 (Eqs. (2.1)–(2.5), `arXiv:2307.08522v2`):
  `Papers.«arxiv-2307.08522».spatialPos`, `Papers.«arxiv-2307.08522».vecFieldOf`,
  `Papers.«arxiv-2307.08522».coriolisVec`, `Papers.«arxiv-2307.08522».IsBetaPlaneEulerOn`,
  `Papers.«arxiv-2307.08522».modifiedPressure`,
  `Papers.«arxiv-2307.08522».IsTransformedBetaPlaneEulerOn`,
  `Papers.«arxiv-2307.08522».HasConstantVorticityOn`,
  `Papers.«arxiv-2307.08522».IsLinearizedVorticityPDEOn`.
* Section 3 (Theorem 3.1, Theorem 3.3, Remark 3.5, `arXiv:2307.08522v2`):
  `Papers.«arxiv-2307.08522».layerDomain`, `Papers.«arxiv-2307.08522».pressureCoeffK`,
  `Papers.«arxiv-2307.08522».HasFlatBedKinematicBC`,
  `Papers.«arxiv-2307.08522».HasInterfaceKinematicBC`,
  `Papers.«arxiv-2307.08522».HasBoundedYDeriv`,
  `Papers.«arxiv-2307.08522».HasBoundedSurfacePressureYDeriv`,
  `Papers.«arxiv-2307.08522».IsLowerLayerBetaPlaneFlow`,
  `Papers.«arxiv-2307.08522».IsTwoLayerBetaPlaneFlow`,
  `Papers.«arxiv-2307.08522».IsMultiLayerBetaPlaneFlow`.

## Formalization notes

* The unnumbered modified-pressure display preceding Eq. (2.3) (`arXiv:2307.08522v2`)
  writes $\widetilde{P}/\rho = P/\rho - \frac{\Omega^2}{2} y^2 + (\Omega^2 R - g) z$ with
  opposite signs on the centripetal and gravitational terms;
  `Papers.«arxiv-2307.08522».modifiedPressure` uses the corrected sign
  $P / \rho + \frac{\Omega^2}{2} y^2 - (\Omega^2 R - g) z$. Disproved in `Errata.lean`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2307_08522

open EuclideanSpace IncompressibleNavierStokes Metric Set TauCeti.PDE
open scoped ContDiff Gradient RealInnerProductSpace Topology

/-! ### 1. Spatial coordinates, vector fields, and Coriolis vector -/

section Coordinates

/-- Embedding $(x, y, z) \in \mathbb{R}^3$ into `IncompressibleNavierStokes.Vec3`. -/
def spatialPos (x y z : ℝ) : Vec3 := WithLp.toLp 2 ![x, y, z]

lemma spatialPos_def (x y z : ℝ) : spatialPos x y z = WithLp.toLp 2 ![x, y, z] := rfl

@[simp, grind =] lemma spatialPos_apply_zero (x y z : ℝ) : spatialPos x y z 0 = x := rfl

@[simp, grind =] lemma spatialPos_apply_one (x y z : ℝ) : spatialPos x y z 1 = y := rfl

@[simp, grind =] lemma spatialPos_apply_two (x y z : ℝ) : spatialPos x y z 2 = z := rfl

@[simp, grind =] lemma spatialPos_coords (p : Vec3) : spatialPos (p 0) (p 1) (p 2) = p := by
  ext i; fin_cases i <;> rfl

/-- Three-component velocity field on `Vec3 × ℝ` formed from scalar components $(u, v, w)$. -/
def vecFieldOf (u v w : Vec3 → ℝ → ℝ) (p : Vec3) (t : ℝ) : Vec3 :=
  WithLp.toLp 2 ![u p t, v p t, w p t]

lemma vecFieldOf_def (u v w : Vec3 → ℝ → ℝ) (p : Vec3) (t : ℝ) :
    vecFieldOf u v w p t = WithLp.toLp 2 ![u p t, v p t, w p t] := rfl

@[simp, grind =] lemma vecFieldOf_apply_zero (u v w : Vec3 → ℝ → ℝ) (p : Vec3) (t : ℝ) :
    vecFieldOf u v w p t 0 = u p t := rfl

@[simp, grind =] lemma vecFieldOf_apply_one (u v w : Vec3 → ℝ → ℝ) (p : Vec3) (t : ℝ) :
    vecFieldOf u v w p t 1 = v p t := rfl

@[simp, grind =] lemma vecFieldOf_apply_two (u v w : Vec3 → ℝ → ℝ) (p : Vec3) (t : ℝ) :
    vecFieldOf u v w p t 2 = w p t := rfl

/-- Standard 3D cross product on `IncompressibleNavierStokes.Vec3`. -/
def crossProduct3D (u v : Vec3) : Vec3 :=
  WithLp.toLp 2 ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

lemma crossProduct3D_def (u v : Vec3) :
    crossProduct3D u v =
      WithLp.toLp 2 ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0] := rfl

@[simp, grind =] lemma crossProduct3D_apply_zero (u v : Vec3) :
    crossProduct3D u v 0 = u 1 * v 2 - u 2 * v 1 := rfl

@[simp, grind =] lemma crossProduct3D_apply_one (u v : Vec3) :
    crossProduct3D u v 1 = u 2 * v 0 - u 0 * v 2 := rfl

@[simp, grind =] lemma crossProduct3D_apply_two (u v : Vec3) :
    crossProduct3D u v 2 = u 0 * v 1 - u 1 * v 0 := rfl

/-- $\beta$-plane rotation vector $(0, 2\Omega, \beta y)$ at position $p = (x, y, z)$, so that
`crossProduct3D (coriolisVec Ω β p) (u, v, w) = (2Ω w - β y v, β y u, -2Ω u)`. -/
def coriolisVec (Ω β : ℝ) (p : Vec3) : Vec3 := WithLp.toLp 2 ![0, 2 * Ω, β * p 1]

lemma coriolisVec_def (Ω β : ℝ) (p : Vec3) :
    coriolisVec Ω β p = WithLp.toLp 2 ![0, 2 * Ω, β * p 1] := rfl

@[simp, grind =] lemma coriolisVec_apply_zero (Ω β : ℝ) (p : Vec3) :
    coriolisVec Ω β p 0 = 0 := rfl

@[simp, grind =] lemma coriolisVec_apply_one (Ω β : ℝ) (p : Vec3) :
    coriolisVec Ω β p 1 = 2 * Ω := rfl

@[simp, grind =] lemma coriolisVec_apply_two (Ω β : ℝ) (p : Vec3) :
    coriolisVec Ω β p 2 = β * p 1 := rfl

/-- Coordinate expansion of the Coriolis acceleration `coriolisVec Ω β p × vel`. -/
@[simp, grind =] lemma crossProduct3D_coriolisVec (Ω β : ℝ) (p vel : Vec3) :
    crossProduct3D (coriolisVec Ω β p) vel =
      WithLp.toLp 2 ![2 * Ω * vel 2 - β * p 1 * vel 1,
        β * p 1 * vel 0, -2 * Ω * vel 0] := by
  ext i; fin_cases i <;> simp

/-- Centripetal and gravitational body-force vector $(0, -\Omega^2 y, \Omega^2 R - g)$. -/
def centripetalGravityForce (Ω R g : ℝ) (p : Vec3) : Vec3 :=
  WithLp.toLp 2 ![0, -(Ω ^ 2 * p 1), Ω ^ 2 * R - g]

lemma centripetalGravityForce_def (Ω R g : ℝ) (p : Vec3) :
    centripetalGravityForce Ω R g p = WithLp.toLp 2 ![0, -(Ω ^ 2 * p 1), Ω ^ 2 * R - g] := rfl

@[simp, grind =] lemma centripetalGravityForce_apply_zero (Ω R g : ℝ) (p : Vec3) :
    centripetalGravityForce Ω R g p 0 = 0 := rfl

@[simp, grind =] lemma centripetalGravityForce_apply_one (Ω R g : ℝ) (p : Vec3) :
    centripetalGravityForce Ω R g p 1 = -(Ω ^ 2 * p 1) := rfl

@[simp, grind =] lemma centripetalGravityForce_apply_two (Ω R g : ℝ) (p : Vec3) :
    centripetalGravityForce Ω R g p 2 = Ω ^ 2 * R - g := rfl

/-- Constant hydrostatic-rotational vertical pressure gradient coefficient
$k = \frac{2\Omega^3}{\beta} - \Omega^2 R + g$. -/
def pressureCoeffK (Ω β R g : ℝ) : ℝ := 2 * Ω ^ 3 / β - Ω ^ 2 * R + g

lemma pressureCoeffK_def (Ω β R g : ℝ) :
    pressureCoeffK Ω β R g = 2 * Ω ^ 3 / β - Ω ^ 2 * R + g := rfl

/-- Corrected modified pressure field
$\widetilde{P}(p, t) = P(p, t) + \rho \left(\frac{\Omega^2}{2} y^2 - (\Omega^2 R - g) z\right)$.
Dividing by $\rho > 0$ yields
$\widetilde{P}/\rho = P/\rho + \frac{\Omega^2}{2}y^2 - (\Omega^2 R - g)z$. -/
def modifiedPressure (Ω R g ρ : ℝ) (P : Vec3 → ℝ → ℝ) (p : Vec3) (t : ℝ) : ℝ :=
  P p t + ρ * (Ω ^ 2 / 2 * (p 1) ^ 2 - (Ω ^ 2 * R - g) * p 2)

lemma modifiedPressure_def (Ω R g ρ : ℝ) (P : Vec3 → ℝ → ℝ) (p : Vec3) (t : ℝ) :
    modifiedPressure Ω R g ρ P p t =
      P p t + ρ * (Ω ^ 2 / 2 * (p 1) ^ 2 - (Ω ^ 2 * R - g) * p 2) := rfl

/-- Literal modified pressure formula written in the unnumbered display preceding
Eq. (2.3):
$\widetilde{P}_{\mathrm{lit}}(p, t) =
P(p, t) - \rho \left(\frac{\Omega^2}{2} y^2 - (\Omega^2 R - g) z\right)$. -/
def modifiedPressurePaperLiteral (Ω R g ρ : ℝ) (P : Vec3 → ℝ → ℝ) (p : Vec3) (t : ℝ) : ℝ :=
  P p t - ρ * (Ω ^ 2 / 2 * (p 1) ^ 2 - (Ω ^ 2 * R - g) * p 2)

lemma modifiedPressurePaperLiteral_def (Ω R g ρ : ℝ) (P : Vec3 → ℝ → ℝ) (p : Vec3) (t : ℝ) :
    modifiedPressurePaperLiteral Ω R g ρ P p t =
      P p t - ρ * (Ω ^ 2 / 2 * (p 1) ^ 2 - (Ω ^ 2 * R - g) * p 2) := rfl

end Coordinates

/-! ### 2. Open layer domains, closures, and topological connectedness -/

section LayerDomains

/-- Open fluid layer domain
$D(t) = \{p = (x, y, z) \in \mathbb{R}^3 \mid \eta_-(x, y, t) < z < \eta_+(x, y, t)\}$
between lower surface $\eta_-$ and upper surface $\eta_+$ at time $t$. -/
def layerDomain (η_low η_high : ℝ → ℝ → ℝ → ℝ) (t : ℝ) : Set Vec3 :=
  {p : Vec3 | η_low (p 0) (p 1) t < p 2 ∧ p 2 < η_high (p 0) (p 1) t}

lemma layerDomain_def (η_low η_high : ℝ → ℝ → ℝ → ℝ) (t : ℝ) :
    layerDomain η_low η_high t =
      {p : Vec3 | η_low (p 0) (p 1) t < p 2 ∧ p 2 < η_high (p 0) (p 1) t} := rfl

@[simp, grind =] lemma mem_layerDomain_iff {η_low η_high : ℝ → ℝ → ℝ → ℝ} {t : ℝ} {p : Vec3} :
    p ∈ layerDomain η_low η_high t ↔
      η_low (p 0) (p 1) t < p 2 ∧ p 2 < η_high (p 0) (p 1) t := Iff.rfl

/-- Closed fluid layer strip
$\overline{D}(t) = \{p = (x, y, z) \in \mathbb{R}^3 \mid
\eta_-(x, y, t) \le z \le \eta_+(x, y, t)\}$ at time $t$. -/
def layerClosure (η_low η_high : ℝ → ℝ → ℝ → ℝ) (t : ℝ) : Set Vec3 :=
  {p : Vec3 | η_low (p 0) (p 1) t ≤ p 2 ∧ p 2 ≤ η_high (p 0) (p 1) t}

lemma layerClosure_def (η_low η_high : ℝ → ℝ → ℝ → ℝ) (t : ℝ) :
    layerClosure η_low η_high t =
      {p : Vec3 | η_low (p 0) (p 1) t ≤ p 2 ∧ p 2 ≤ η_high (p 0) (p 1) t} := rfl

@[simp, grind =] lemma mem_layerClosure_iff {η_low η_high : ℝ → ℝ → ℝ → ℝ}
    {t : ℝ} {p : Vec3} :
    p ∈ layerClosure η_low η_high t ↔
      η_low (p 0) (p 1) t ≤ p 2 ∧ p 2 ≤ η_high (p 0) (p 1) t := Iff.rfl

/-- Spacetime fluid region
$\{(p, t) \in \mathbb{R}^3 \times \mathbb{R} \mid t \in I \land p \in D(t)\}$. -/
def layerSpacetime (I : Set ℝ) (D : ℝ → Set Vec3) : Set (Vec3 × ℝ) :=
  {q : Vec3 × ℝ | q.2 ∈ I ∧ q.1 ∈ D q.2}

lemma layerSpacetime_def (I : Set ℝ) (D : ℝ → Set Vec3) :
    layerSpacetime I D = {q : Vec3 × ℝ | q.2 ∈ I ∧ q.1 ∈ D q.2} := rfl

@[simp, grind =] lemma mem_layerSpacetime_iff {I : Set ℝ} {D : ℝ → Set Vec3}
    {q : Vec3 × ℝ} :
    q ∈ layerSpacetime I D ↔ q.2 ∈ I ∧ q.1 ∈ D q.2 := Iff.rfl

/-- Horizontal slice of `layerDomain` over $(x, y) \in \mathbb{R}^2$ is open when $\eta_-$ and
$\eta_+$ are continuous in $(x, y)$. -/
theorem isOpen_layerDomain {η_low η_high : ℝ → ℝ → ℝ → ℝ} {t : ℝ}
    (h_low : Continuous fun q : ℝ × ℝ ↦ η_low q.1 q.2 t)
    (h_high : Continuous fun q : ℝ × ℝ ↦ η_high q.1 q.2 t) :
    IsOpen (layerDomain η_low η_high t) := by
  have hp0 : Continuous fun p : Vec3 ↦ p 0 := (proj (𝕜 := ℝ) (0 : Fin 3)).continuous
  have hp1 : Continuous fun p : Vec3 ↦ p 1 := (proj (𝕜 := ℝ) (1 : Fin 3)).continuous
  have hp2 : Continuous fun p : Vec3 ↦ p 2 := (proj (𝕜 := ℝ) (2 : Fin 3)).continuous
  have h1 : Continuous fun p : Vec3 ↦ η_low (p 0) (p 1) t := h_low.comp (hp0.prodMk hp1)
  have h2 : Continuous fun p : Vec3 ↦ η_high (p 0) (p 1) t := h_high.comp (hp0.prodMk hp1)
  exact (isOpen_lt h1 hp2).inter (isOpen_lt hp2 h2)

/-- Openness of the spacetime layer region `layerSpacetime I (layerDomain η_low η_high)` when $I$
is open and $\eta_-, \eta_+$ are jointly continuous in $(x, y, t)$. -/
theorem isOpen_layerSpacetime {I : Set ℝ} (hI : IsOpen I) {η_low η_high : ℝ → ℝ → ℝ → ℝ}
    (h_low : Continuous fun q : ℝ × ℝ × ℝ ↦ η_low q.1 q.2.1 q.2.2)
    (h_high : Continuous fun q : ℝ × ℝ × ℝ ↦ η_high q.1 q.2.1 q.2.2) :
    IsOpen (layerSpacetime I (layerDomain η_low η_high)) := by
  have hp0 : Continuous fun q : Vec3 × ℝ ↦ q.1 0 :=
    ((proj (𝕜 := ℝ) (0 : Fin 3)).continuous).comp continuous_fst
  have hp1 : Continuous fun q : Vec3 × ℝ ↦ q.1 1 :=
    ((proj (𝕜 := ℝ) (1 : Fin 3)).continuous).comp continuous_fst
  have hp2 : Continuous fun q : Vec3 × ℝ ↦ q.1 2 :=
    ((proj (𝕜 := ℝ) (2 : Fin 3)).continuous).comp continuous_fst
  have h1 : Continuous fun q : Vec3 × ℝ ↦ η_low (q.1 0) (q.1 1) q.2 :=
    h_low.comp (hp0.prodMk (hp1.prodMk continuous_snd))
  have h2 : Continuous fun q : Vec3 × ℝ ↦ η_high (q.1 0) (q.1 1) q.2 :=
    h_high.comp (hp0.prodMk (hp1.prodMk continuous_snd))
  exact (hI.preimage continuous_snd).inter ((isOpen_lt h1 hp2).inter (isOpen_lt hp2 h2))

/-- Each point of `layerClosure η_low η_high t` lies in the closure of `layerDomain η_low η_high t`
whenever $\eta_-(x, y, t) < \eta_+(x, y, t)$ everywhere. -/
theorem layerClosure_subset_closure_layerDomain {η_low η_high : ℝ → ℝ → ℝ → ℝ} {t : ℝ}
    (hlt : ∀ x y, η_low x y t < η_high x y t) :
    layerClosure η_low η_high t ⊆ closure (layerDomain η_low η_high t) := by
  intro p hp
  rw [mem_layerClosure_iff] at hp
  let m : ℝ := (η_low (p 0) (p 1) t + η_high (p 0) (p 1) t) / 2
  have hm_lt : η_low (p 0) (p 1) t < m := by
    have h := hlt (p 0) (p 1); simp only [m]; linarith
  have hm_gt : m < η_high (p 0) (p 1) t := by
    have h := hlt (p 0) (p 1); simp only [m]; linarith
  let seq : ℕ → Vec3 := fun n ↦
    spatialPos (p 0) (p 1) ((1 - ((n : ℝ) + 2)⁻¹) * p 2 + ((n : ℝ) + 2)⁻¹ * m)
  refine mem_closure_of_tendsto (b := Filter.atTop) (f := seq) ?_ ?_
  · have hinv : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_add_const_right Filter.atTop 2 tendsto_natCast_atTop_atTop
      exact tendsto_inv_atTop_zero.comp h1
    have hz : Filter.Tendsto
        (fun n : ℕ ↦ (1 - ((n : ℝ) + 2)⁻¹) * p 2 + ((n : ℝ) + 2)⁻¹ * m)
        Filter.atTop (nhds (p 2)) := by
      have h_sub : Filter.Tendsto (fun n : ℕ ↦ 1 - ((n : ℝ) + 2)⁻¹) Filter.atTop (nhds (1 - 0)) :=
        tendsto_const_nhds.sub hinv
      have h_left : Filter.Tendsto (fun n : ℕ ↦ (1 - ((n : ℝ) + 2)⁻¹) * p 2)
          Filter.atTop (nhds ((1 - 0) * p 2)) := h_sub.mul tendsto_const_nhds
      have h_right : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹ * m)
          Filter.atTop (nhds (0 * m)) := hinv.mul tendsto_const_nhds
      simpa using h_left.add h_right
    have hvec : Filter.Tendsto (fun n : ℕ ↦ fun i : Fin 3 ↦ seq n i)
        Filter.atTop (nhds (fun i : Fin 3 ↦ p i)) := by
      refine tendsto_pi_nhds.mpr fun i ↦ ?_
      fin_cases i
      · exact tendsto_const_nhds
      · exact tendsto_const_nhds
      · exact hz
    have hcont : Continuous (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm :=
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.continuous
    have heq : ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm ∘
        fun n i ↦ seq n i) = seq := by
      ext n i; rfl
    have heqp : (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm (fun i ↦ p i) = p := by
      ext i; rfl
    simpa only [heq, heqp] using (hcont.tendsto (fun i : Fin 3 ↦ p i)).comp hvec
  · refine Filter.Eventually.of_forall fun n ↦ ?_
    have hr0 : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := by positivity
    have hr1 : ((n : ℝ) + 2)⁻¹ < 1 := by
      rw [inv_lt_one_iff₀]; right; linarith
    have h1r0 : 0 < 1 - ((n : ℝ) + 2)⁻¹ := sub_pos.mpr hr1
    rw [mem_layerDomain_iff, spatialPos_apply_zero, spatialPos_apply_one, spatialPos_apply_two]
    constructor
    · nlinarith [hp.1, hm_lt]
    · nlinarith [hp.2, hm_gt]

/-- Each open layer domain `layerDomain η_low η_high t` is path-connected whenever
$\eta_-(x, y, t) < \eta_+(x, y, t)$ everywhere and $\eta_-, \eta_+$ are continuous in $(x, y)$. -/
theorem isPathConnected_layerDomain {η_low η_high : ℝ → ℝ → ℝ → ℝ} {t : ℝ}
    (h_low : Continuous fun q : ℝ × ℝ ↦ η_low q.1 q.2 t)
    (h_high : Continuous fun q : ℝ × ℝ ↦ η_high q.1 q.2 t)
    (hlt : ∀ x y, η_low x y t < η_high x y t) :
    IsPathConnected (layerDomain η_low η_high t) := by
  let mid : ℝ → ℝ → ℝ := fun x y ↦ (η_low x y t + η_high x y t) / 2
  let p₀ : Vec3 := spatialPos 0 0 (mid 0 0)
  have hmid_mem : ∀ x y, spatialPos x y (mid x y) ∈ layerDomain η_low η_high t := fun x y ↦ by
    have hxy := hlt x y
    simp only [mem_layerDomain_iff, spatialPos_apply_zero, spatialPos_apply_one,
      spatialPos_apply_two, mid]
    constructor <;> linarith
  refine ⟨p₀, hmid_mem 0 0, fun {q} hq ↦ ?_⟩
  have hmid_cont : Continuous fun r : ℝ × ℝ ↦ mid r.1 r.2 := (h_low.add h_high).div_const 2
  let q_mid : Vec3 := spatialPos (q 0) (q 1) (mid (q 0) (q 1))
  have h_vert : JoinedIn (layerDomain η_low η_high t) q_mid q := by
    refine JoinedIn.of_segment_subset ?_
    rintro _ ⟨a, b, ha, hb, hab, rfl⟩
    have hqm := hmid_mem (q 0) (q 1)
    rw [mem_layerDomain_iff] at hqm hq ⊢
    have h0 : (a • q_mid + b • q) 0 = q 0 := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, q_mid, spatialPos_apply_zero]
      rw [← add_mul, hab, one_mul]
    have h1 : (a • q_mid + b • q) 1 = q 1 := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, q_mid, spatialPos_apply_one]
      rw [← add_mul, hab, one_mul]
    have h2 : (a • q_mid + b • q) 2 = a * mid (q 0) (q 1) + b * q 2 := by
      simp [q_mid]
    rw [h0, h1, h2]
    have hm1 : η_low (q 0) (q 1) t < mid (q 0) (q 1) := by simpa [q_mid] using hqm.1
    have hm2 : mid (q 0) (q 1) < η_high (q 0) (q 1) t := by simpa [q_mid] using hqm.2
    have hlow_lt : a * η_low (q 0) (q 1) t + b * η_low (q 0) (q 1) t =
        η_low (q 0) (q 1) t := by rw [← add_mul, hab, one_mul]
    have hhigh_lt : a * η_high (q 0) (q 1) t + b * η_high (q 0) (q 1) t =
        η_high (q 0) (q 1) t := by rw [← add_mul, hab, one_mul]
    rcases eq_or_lt_of_le ha with ha0 | ha_pos
    · have hb1 : b = 1 := by linarith
      rw [← ha0, zero_mul, zero_add, hb1, one_mul]; exact hq
    · constructor
      · rw [← hlow_lt]; exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hm1 ha_pos)
          (mul_le_mul_of_nonneg_left hq.1.le hb)
      · rw [← hhigh_lt]; exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hm2 ha_pos)
          (mul_le_mul_of_nonneg_left hq.2.le hb)
  have h_horiz : JoinedIn (layerDomain η_low η_high t) p₀ q_mid := by
    refine ⟨⟨⟨fun s ↦ spatialPos (s * q 0) (s * q 1) (mid (s * q 0) (s * q 1)), ?_⟩,
      by ext i; fin_cases i <;> simp [p₀, mid], by ext i; fin_cases i <;> simp [q_mid]⟩, ?_⟩
    · have hxy : Continuous fun s : unitInterval ↦ ((s : ℝ) * q 0, (s : ℝ) * q 1) :=
        (continuous_subtype_val.mul continuous_const).prodMk
          (continuous_subtype_val.mul continuous_const)
      have hz : Continuous fun s : unitInterval ↦ mid ((s : ℝ) * q 0) ((s : ℝ) * q 1) :=
        hmid_cont.comp hxy
      exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.continuous.comp
        (continuous_pi fun i ↦ by
          fin_cases i
          · exact continuous_subtype_val.mul continuous_const
          · exact continuous_subtype_val.mul continuous_const
          · exact hz)
    · intro s; exact hmid_mem ((s : ℝ) * q 0) ((s : ℝ) * q 1)
  exact h_horiz.trans h_vert

/-- Connectedness of `layerDomain η_low η_high t` under continuous strictly ordered bounds. -/
theorem isConnected_layerDomain {η_low η_high : ℝ → ℝ → ℝ → ℝ} {t : ℝ}
    (h_low : Continuous fun q : ℝ × ℝ ↦ η_low q.1 q.2 t)
    (h_high : Continuous fun q : ℝ × ℝ ↦ η_high q.1 q.2 t)
    (hlt : ∀ x y, η_low x y t < η_high x y t) :
    IsConnected (layerDomain η_low η_high t) :=
  (isPathConnected_layerDomain h_low h_high hlt).isConnected

end LayerDomains

/-! ### 3. Governing PDEs, vorticity, and linear reduction predicates -/

section GoverningEquations

/-- Incompressible 3D Euler equations in the $\beta$-plane approximation with Coriolis and
centripetal forces (Eq. (2.1) and Eq. (2.2)) on `layerSpacetime I D`:
$u_t + (u \cdot \nabla) u + (0, 2\Omega, \beta y) \times u - (0, -\Omega^2 y, \Omega^2 R - g) =
-\rho^{-1} \nabla P$, $\mathrm{div}\, u = 0$, with $\rho > 0$, open spacetime domain
`layerSpacetime I D`, joint $C^2$ velocity regularity on `layerSpacetime I D`, and $C^2$ spatial
pressure regularity on each open slice `D t`. -/
def IsBetaPlaneEulerOn (Ω β R g ρ : ℝ) (I : Set ℝ) (D : ℝ → Set Vec3)
    (vel : Vec3 → ℝ → Vec3) (P : Vec3 → ℝ → ℝ) : Prop :=
  0 < ρ ∧
  IsOpen (layerSpacetime I D) ∧
  ContDiffOn ℝ 2 (Function.uncurry vel) (layerSpacetime I D) ∧
  (∀ t ∈ I, IsOpen (D t) ∧
    (∀ p ∈ D t, spatialDiv (fun q ↦ vel q t) p = 0) ∧
    ContDiffOn ℝ 2 (fun p ↦ P p t) (D t)) ∧
  ∀ t ∈ I, ∀ p ∈ D t,
    DifferentiableAt ℝ (fun s ↦ vel p s) t ∧
    deriv (fun s ↦ vel p s) t +
      spatialConvection (fun q ↦ vel q t) (fun q ↦ vel q t) p +
      crossProduct3D (coriolisVec Ω β p) (vel p t) -
      centripetalGravityForce Ω R g p = -(ρ⁻¹ • ∇ (fun q ↦ P q t) p)

lemma isBetaPlaneEulerOn_def (Ω β R g ρ : ℝ) (I : Set ℝ) (D : ℝ → Set Vec3)
    (vel : Vec3 → ℝ → Vec3) (P : Vec3 → ℝ → ℝ) :
    IsBetaPlaneEulerOn Ω β R g ρ I D vel P =
      (0 < ρ ∧
      IsOpen (layerSpacetime I D) ∧
      ContDiffOn ℝ 2 (Function.uncurry vel) (layerSpacetime I D) ∧
      (∀ t ∈ I, IsOpen (D t) ∧
        (∀ p ∈ D t, spatialDiv (fun q ↦ vel q t) p = 0) ∧
        ContDiffOn ℝ 2 (fun p ↦ P p t) (D t)) ∧
      ∀ t ∈ I, ∀ p ∈ D t,
        DifferentiableAt ℝ (fun s ↦ vel p s) t ∧
        deriv (fun s ↦ vel p s) t +
          spatialConvection (fun q ↦ vel q t) (fun q ↦ vel q t) p +
          crossProduct3D (coriolisVec Ω β p) (vel p t) -
          centripetalGravityForce Ω R g p = -(ρ⁻¹ • ∇ (fun q ↦ P q t) p)) := rfl

@[grind =] lemma isBetaPlaneEulerOn_iff {Ω β R g ρ : ℝ} {I : Set ℝ} {D : ℝ → Set Vec3}
    {vel : Vec3 → ℝ → Vec3} {P : Vec3 → ℝ → ℝ} :
    IsBetaPlaneEulerOn Ω β R g ρ I D vel P ↔
      0 < ρ ∧
      IsOpen (layerSpacetime I D) ∧
      ContDiffOn ℝ 2 (Function.uncurry vel) (layerSpacetime I D) ∧
      (∀ t ∈ I, IsOpen (D t) ∧
        (∀ p ∈ D t, spatialDiv (fun q ↦ vel q t) p = 0) ∧
        ContDiffOn ℝ 2 (fun p ↦ P p t) (D t)) ∧
      ∀ t ∈ I, ∀ p ∈ D t,
        DifferentiableAt ℝ (fun s ↦ vel p s) t ∧
        deriv (fun s ↦ vel p s) t +
          spatialConvection (fun q ↦ vel q t) (fun q ↦ vel q t) p +
          crossProduct3D (coriolisVec Ω β p) (vel p t) -
          centripetalGravityForce Ω R g p = -(ρ⁻¹ • ∇ (fun q ↦ P q t) p) := Iff.rfl

/-- Transformed $\beta$-plane Euler equations (Eq. (2.3)) in terms of the modified
pressure `Ptilde`, without explicit centripetal or gravity terms. -/
def IsTransformedBetaPlaneEulerOn (Ω β ρ : ℝ) (I : Set ℝ) (D : ℝ → Set Vec3)
    (vel : Vec3 → ℝ → Vec3) (Ptilde : Vec3 → ℝ → ℝ) : Prop :=
  0 < ρ ∧
  IsOpen (layerSpacetime I D) ∧
  ContDiffOn ℝ 2 (Function.uncurry vel) (layerSpacetime I D) ∧
  (∀ t ∈ I, IsOpen (D t) ∧
    (∀ p ∈ D t, spatialDiv (fun q ↦ vel q t) p = 0) ∧
    ContDiffOn ℝ 2 (fun p ↦ Ptilde p t) (D t)) ∧
  ∀ t ∈ I, ∀ p ∈ D t,
    DifferentiableAt ℝ (fun s ↦ vel p s) t ∧
    deriv (fun s ↦ vel p s) t +
      spatialConvection (fun q ↦ vel q t) (fun q ↦ vel q t) p +
      crossProduct3D (coriolisVec Ω β p) (vel p t) = -(ρ⁻¹ • ∇ (fun q ↦ Ptilde q t) p)

lemma isTransformedBetaPlaneEulerOn_def (Ω β ρ : ℝ) (I : Set ℝ) (D : ℝ → Set Vec3)
    (vel : Vec3 → ℝ → Vec3) (Ptilde : Vec3 → ℝ → ℝ) :
    IsTransformedBetaPlaneEulerOn Ω β ρ I D vel Ptilde =
      (0 < ρ ∧
      IsOpen (layerSpacetime I D) ∧
      ContDiffOn ℝ 2 (Function.uncurry vel) (layerSpacetime I D) ∧
      (∀ t ∈ I, IsOpen (D t) ∧
        (∀ p ∈ D t, spatialDiv (fun q ↦ vel q t) p = 0) ∧
        ContDiffOn ℝ 2 (fun p ↦ Ptilde p t) (D t)) ∧
      ∀ t ∈ I, ∀ p ∈ D t,
        DifferentiableAt ℝ (fun s ↦ vel p s) t ∧
        deriv (fun s ↦ vel p s) t +
          spatialConvection (fun q ↦ vel q t) (fun q ↦ vel q t) p +
          crossProduct3D (coriolisVec Ω β p) (vel p t) =
            -(ρ⁻¹ • ∇ (fun q ↦ Ptilde q t) p)) := rfl

@[grind =] lemma isTransformedBetaPlaneEulerOn_iff {Ω β ρ : ℝ} {I : Set ℝ} {D : ℝ → Set Vec3}
    {vel : Vec3 → ℝ → Vec3} {Ptilde : Vec3 → ℝ → ℝ} :
    IsTransformedBetaPlaneEulerOn Ω β ρ I D vel Ptilde ↔
      0 < ρ ∧
      IsOpen (layerSpacetime I D) ∧
      ContDiffOn ℝ 2 (Function.uncurry vel) (layerSpacetime I D) ∧
      (∀ t ∈ I, IsOpen (D t) ∧
        (∀ p ∈ D t, spatialDiv (fun q ↦ vel q t) p = 0) ∧
        ContDiffOn ℝ 2 (fun p ↦ Ptilde p t) (D t)) ∧
      ∀ t ∈ I, ∀ p ∈ D t,
        DifferentiableAt ℝ (fun s ↦ vel p s) t ∧
        deriv (fun s ↦ vel p s) t +
          spatialConvection (fun q ↦ vel q t) (fun q ↦ vel q t) p +
          crossProduct3D (coriolisVec Ω β p) (vel p t) =
            -(ρ⁻¹ • ∇ (fun q ↦ Ptilde q t) p) := Iff.rfl

/-- Constant vorticity predicate Eq. (2.4):
$\nabla \times u(p, t) = \Lambda = (\Lambda_1, \Lambda_2, \Lambda_3)$ for all $t \in I$ and
$p \in D(t)$. -/
def HasConstantVorticityOn (Λ : Vec3) (I : Set ℝ) (D : ℝ → Set Vec3)
    (vel : Vec3 → ℝ → Vec3) : Prop :=
  ∀ t ∈ I, ∀ p ∈ D t, vecCurl (fun q ↦ vel q t) p = Λ

lemma hasConstantVorticityOn_def (Λ : Vec3) (I : Set ℝ) (D : ℝ → Set Vec3)
    (vel : Vec3 → ℝ → Vec3) :
    HasConstantVorticityOn Λ I D vel =
      ∀ t ∈ I, ∀ p ∈ D t, vecCurl (fun q ↦ vel q t) p = Λ := rfl

@[simp, grind =] lemma hasConstantVorticityOn_iff {Λ : Vec3} {I : Set ℝ} {D : ℝ → Set Vec3}
    {vel : Vec3 → ℝ → Vec3} :
    HasConstantVorticityOn Λ I D vel ↔
      ∀ t ∈ I, ∀ p ∈ D t, vecCurl (fun q ↦ vel q t) p = Λ := Iff.rfl

/-- Linear first-order vorticity transport PDE Eq. (2.5):
$L u = 0$, $L v = 0$, $L w - \beta v = 0$, where
$L = \Lambda_1 \partial_x + (2\Omega + \Lambda_2) \partial_y + (\Lambda_3 + \beta y) \partial_z$. -/
def IsLinearizedVorticityPDEOn (Ω β : ℝ) (Λ : Vec3) (I : Set ℝ) (D : ℝ → Set Vec3)
    (vel : Vec3 → ℝ → Vec3) : Prop :=
  ∀ t ∈ I, ∀ p ∈ D t,
    (Λ 0 * fderiv ℝ (fun q ↦ vel q t 0) p (single 0 1) +
      (2 * Ω + Λ 1) * fderiv ℝ (fun q ↦ vel q t 0) p (single 1 1) +
      (Λ 2 + β * p 1) * fderiv ℝ (fun q ↦ vel q t 0) p (single 2 1) = 0) ∧
    (Λ 0 * fderiv ℝ (fun q ↦ vel q t 1) p (single 0 1) +
      (2 * Ω + Λ 1) * fderiv ℝ (fun q ↦ vel q t 1) p (single 1 1) +
      (Λ 2 + β * p 1) * fderiv ℝ (fun q ↦ vel q t 1) p (single 2 1) = 0) ∧
    (Λ 0 * fderiv ℝ (fun q ↦ vel q t 2) p (single 0 1) +
      (2 * Ω + Λ 1) * fderiv ℝ (fun q ↦ vel q t 2) p (single 1 1) +
      (Λ 2 + β * p 1) * fderiv ℝ (fun q ↦ vel q t 2) p (single 2 1) - β * vel p t 1 = 0)

lemma isLinearizedVorticityPDEOn_def (Ω β : ℝ) (Λ : Vec3) (I : Set ℝ) (D : ℝ → Set Vec3)
    (vel : Vec3 → ℝ → Vec3) :
    IsLinearizedVorticityPDEOn Ω β Λ I D vel =
      ∀ t ∈ I, ∀ p ∈ D t,
        (Λ 0 * fderiv ℝ (fun q ↦ vel q t 0) p (single 0 1) +
          (2 * Ω + Λ 1) * fderiv ℝ (fun q ↦ vel q t 0) p (single 1 1) +
          (Λ 2 + β * p 1) * fderiv ℝ (fun q ↦ vel q t 0) p (single 2 1) = 0) ∧
        (Λ 0 * fderiv ℝ (fun q ↦ vel q t 1) p (single 0 1) +
          (2 * Ω + Λ 1) * fderiv ℝ (fun q ↦ vel q t 1) p (single 1 1) +
          (Λ 2 + β * p 1) * fderiv ℝ (fun q ↦ vel q t 1) p (single 2 1) = 0) ∧
        (Λ 0 * fderiv ℝ (fun q ↦ vel q t 2) p (single 0 1) +
          (2 * Ω + Λ 1) * fderiv ℝ (fun q ↦ vel q t 2) p (single 1 1) +
          (Λ 2 + β * p 1) * fderiv ℝ (fun q ↦ vel q t 2) p (single 2 1) -
            β * vel p t 1 = 0) := rfl

@[grind =] lemma isLinearizedVorticityPDEOn_iff {Ω β : ℝ} {Λ : Vec3} {I : Set ℝ}
    {D : ℝ → Set Vec3} {vel : Vec3 → ℝ → Vec3} :
    IsLinearizedVorticityPDEOn Ω β Λ I D vel ↔
      ∀ t ∈ I, ∀ p ∈ D t,
        (Λ 0 * fderiv ℝ (fun q ↦ vel q t 0) p (single 0 1) +
          (2 * Ω + Λ 1) * fderiv ℝ (fun q ↦ vel q t 0) p (single 1 1) +
          (Λ 2 + β * p 1) * fderiv ℝ (fun q ↦ vel q t 0) p (single 2 1) = 0) ∧
        (Λ 0 * fderiv ℝ (fun q ↦ vel q t 1) p (single 0 1) +
          (2 * Ω + Λ 1) * fderiv ℝ (fun q ↦ vel q t 1) p (single 1 1) +
          (Λ 2 + β * p 1) * fderiv ℝ (fun q ↦ vel q t 1) p (single 2 1) = 0) ∧
        (Λ 0 * fderiv ℝ (fun q ↦ vel q t 2) p (single 0 1) +
          (2 * Ω + Λ 1) * fderiv ℝ (fun q ↦ vel q t 2) p (single 1 1) +
          (Λ 2 + β * p 1) * fderiv ℝ (fun q ↦ vel q t 2) p (single 2 1) -
            β * vel p t 1 = 0) := Iff.rfl

/-- Domain monotonicity for `IsBetaPlaneEulerOn`: restricting to smaller open spacetime
subdomains preserves the governing equations. -/
theorem IsBetaPlaneEulerOn.mono {Ω β R g ρ : ℝ} {I : Set ℝ} {D₁ D₂ : ℝ → Set Vec3}
    {vel : Vec3 → ℝ → Vec3} {P : Vec3 → ℝ → ℝ}
    (h : IsBetaPlaneEulerOn Ω β R g ρ I D₂ vel P)
    (hopen_st : IsOpen (layerSpacetime I D₁))
    (hopen : ∀ t ∈ I, IsOpen (D₁ t)) (hsub : ∀ t ∈ I, D₁ t ⊆ D₂ t) :
    IsBetaPlaneEulerOn Ω β R g ρ I D₁ vel P :=
  ⟨h.1, hopen_st, h.2.2.1.mono fun _ ⟨ht, hp⟩ ↦ ⟨ht, hsub _ ht hp⟩,
    fun t ht ↦ ⟨hopen t ht, fun p hp ↦ (h.2.2.2.1 t ht).2.1 p (hsub t ht hp),
      (h.2.2.2.1 t ht).2.2.mono (hsub t ht)⟩,
    fun t ht p hp ↦ h.2.2.2.2 t ht p (hsub t ht hp)⟩

end GoverningEquations

/-! ### 4. Boundary conditions, boundedness predicates, and layered flow systems -/

section LayeredFlows

/-- Flat-bed impermeability kinematic boundary condition $w(x, y, -d, t) = 0$. -/
def HasFlatBedKinematicBC (d : ℝ) (I : Set ℝ) (vel : Vec3 → ℝ → Vec3) : Prop :=
  ∀ t ∈ I, ∀ x y : ℝ, vel (spatialPos x y (-d)) t 2 = 0

lemma hasFlatBedKinematicBC_def (d : ℝ) (I : Set ℝ) (vel : Vec3 → ℝ → Vec3) :
    HasFlatBedKinematicBC d I vel =
      ∀ t ∈ I, ∀ x y : ℝ, vel (spatialPos x y (-d)) t 2 = 0 := rfl

@[simp, grind =] lemma hasFlatBedKinematicBC_iff {d : ℝ} {I : Set ℝ} {vel : Vec3 → ℝ → Vec3} :
    HasFlatBedKinematicBC d I vel ↔
      ∀ t ∈ I, ∀ x y : ℝ, vel (spatialPos x y (-d)) t 2 = 0 := Iff.rfl

/-- Kinematic boundary condition on a surface $z = \eta(x, y, t)$:
$\eta_t + u \eta_x + v \eta_y = w$ evaluated at $p = (x, y, \eta(x, y, t))$. -/
def HasInterfaceKinematicBC (η : ℝ → ℝ → ℝ → ℝ) (I : Set ℝ) (vel : Vec3 → ℝ → Vec3) : Prop :=
  ∀ t ∈ I, ∀ x y : ℝ,
    DifferentiableAt ℝ (fun s ↦ η x y s) t ∧
    DifferentiableAt ℝ (fun s ↦ η s y t) x ∧
    DifferentiableAt ℝ (fun s ↦ η x s t) y ∧
    deriv (fun s ↦ η x y s) t +
      vel (spatialPos x y (η x y t)) t 0 * deriv (fun s ↦ η s y t) x +
      vel (spatialPos x y (η x y t)) t 1 * deriv (fun s ↦ η x s t) y =
      vel (spatialPos x y (η x y t)) t 2

lemma hasInterfaceKinematicBC_def (η : ℝ → ℝ → ℝ → ℝ) (I : Set ℝ) (vel : Vec3 → ℝ → Vec3) :
    HasInterfaceKinematicBC η I vel =
      ∀ t ∈ I, ∀ x y : ℝ,
        DifferentiableAt ℝ (fun s ↦ η x y s) t ∧
        DifferentiableAt ℝ (fun s ↦ η s y t) x ∧
        DifferentiableAt ℝ (fun s ↦ η x s t) y ∧
        deriv (fun s ↦ η x y s) t +
          vel (spatialPos x y (η x y t)) t 0 * deriv (fun s ↦ η s y t) x +
          vel (spatialPos x y (η x y t)) t 1 * deriv (fun s ↦ η x s t) y =
          vel (spatialPos x y (η x y t)) t 2 := rfl

@[grind =] lemma hasInterfaceKinematicBC_iff {η : ℝ → ℝ → ℝ → ℝ} {I : Set ℝ}
    {vel : Vec3 → ℝ → Vec3} :
    HasInterfaceKinematicBC η I vel ↔
      ∀ t ∈ I, ∀ x y : ℝ,
        DifferentiableAt ℝ (fun s ↦ η x y s) t ∧
        DifferentiableAt ℝ (fun s ↦ η s y t) x ∧
        DifferentiableAt ℝ (fun s ↦ η x s t) y ∧
        deriv (fun s ↦ η x y s) t +
          vel (spatialPos x y (η x y t)) t 0 * deriv (fun s ↦ η s y t) x +
          vel (spatialPos x y (η x y t)) t 1 * deriv (fun s ↦ η x s t) y =
          vel (spatialPos x y (η x y t)) t 2 := Iff.rfl

/-- Bounded $y$-derivative of a scalar field $f(x, y, t)$ across $(x, y) \in \mathbb{R}^2$ at
each time $t \in I$, with differentiability in $y$ so `deriv` never vanishes artificially. -/
def HasBoundedYDeriv (f : ℝ → ℝ → ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, (∀ x y : ℝ, DifferentiableAt ℝ (fun s ↦ f x s t) y) ∧
    ∃ M : ℝ, 0 < M ∧ ∀ x y : ℝ, |deriv (fun s ↦ f x s t) y| < M

lemma hasBoundedYDeriv_def (f : ℝ → ℝ → ℝ → ℝ) (I : Set ℝ) :
    HasBoundedYDeriv f I =
      (∀ t ∈ I, (∀ x y : ℝ, DifferentiableAt ℝ (fun s ↦ f x s t) y) ∧
        ∃ M : ℝ, 0 < M ∧ ∀ x y : ℝ, |deriv (fun s ↦ f x s t) y| < M) := rfl

@[grind =] lemma hasBoundedYDeriv_iff {f : ℝ → ℝ → ℝ → ℝ} {I : Set ℝ} :
    HasBoundedYDeriv f I ↔
      ∀ t ∈ I, (∀ x y : ℝ, DifferentiableAt ℝ (fun s ↦ f x s t) y) ∧
        ∃ M : ℝ, 0 < M ∧ ∀ x y : ℝ, |deriv (fun s ↦ f x s t) y| < M := Iff.rfl

/-- Bounded variation in the $y$-direction of the surface pressure trace
$y \mapsto P(x, y, \eta(x, y, t), t)$, matching $-M < [P_y + P_z \eta_y]|_{z=\eta} < M$. -/
def HasBoundedSurfacePressureYDeriv (P : Vec3 → ℝ → ℝ) (η : ℝ → ℝ → ℝ → ℝ) (I : Set ℝ) : Prop :=
  HasBoundedYDeriv (fun x y t ↦ P (spatialPos x y (η x y t)) t) I

lemma hasBoundedSurfacePressureYDeriv_def (P : Vec3 → ℝ → ℝ) (η : ℝ → ℝ → ℝ → ℝ) (I : Set ℝ) :
    HasBoundedSurfacePressureYDeriv P η I =
      HasBoundedYDeriv (fun x y t ↦ P (spatialPos x y (η x y t)) t) I := rfl

@[grind =] lemma hasBoundedSurfacePressureYDeriv_iff {P : Vec3 → ℝ → ℝ} {η : ℝ → ℝ → ℝ → ℝ}
    {I : Set ℝ} :
    HasBoundedSurfacePressureYDeriv P η I ↔
      HasBoundedYDeriv (fun x y t ↦ P (spatialPos x y (η x y t)) t) I := Iff.rfl

/-- Bounded interior $y$-partial derivative $\partial_y P(p, t)$ on the open fluid domain `D t`. -/
def HasBoundedInteriorPressureYDeriv (P : Vec3 → ℝ → ℝ) (I : Set ℝ) (D : ℝ → Set Vec3) : Prop :=
  ∀ t ∈ I, ∃ M : ℝ, 0 < M ∧ ∀ p ∈ D t, |fderiv ℝ (fun q ↦ P q t) p (single 1 1)| < M

lemma hasBoundedInteriorPressureYDeriv_def (P : Vec3 → ℝ → ℝ) (I : Set ℝ) (D : ℝ → Set Vec3) :
    HasBoundedInteriorPressureYDeriv P I D =
      ∀ t ∈ I, ∃ M : ℝ, 0 < M ∧
        ∀ p ∈ D t, |fderiv ℝ (fun q ↦ P q t) p (single 1 1)| < M := rfl

@[grind =] lemma hasBoundedInteriorPressureYDeriv_iff {P : Vec3 → ℝ → ℝ} {I : Set ℝ}
    {D : ℝ → Set Vec3} :
    HasBoundedInteriorPressureYDeriv P I D ↔
      ∀ t ∈ I, ∃ M : ℝ, 0 < M ∧
        ∀ p ∈ D t, |fderiv ℝ (fun q ↦ P q t) p (single 1 1)| < M := Iff.rfl

/-- Lower-layer $\beta$-plane constant-vorticity water wave flow on
$\{ (x, y, z) \mid -d < z < \eta_1(x, y, t) \}$ over a nonempty open time set $I$, with
$\beta \ne 0$, $\Lambda_2 + 2\Omega \ne 0$, continuous upper surface $\eta_1$ strictly above $-d$,
continuous extensions of `vel` and $P$ to the closed strip, and flat-bed impermeability
$w_1(x, y, -d, t) = 0$. -/
def IsLowerLayerBetaPlaneFlow (Ω β R g ρ d : ℝ) (Λ : Vec3) (I : Set ℝ)
    (η₁ : ℝ → ℝ → ℝ → ℝ) (vel : Vec3 → ℝ → Vec3) (P : Vec3 → ℝ → ℝ) : Prop :=
  IsOpen I ∧ I.Nonempty ∧ β ≠ 0 ∧ Λ 1 + 2 * Ω ≠ 0 ∧
  Continuous (fun q : ℝ × ℝ × ℝ ↦ η₁ q.1 q.2.1 q.2.2) ∧
  (∀ t ∈ I, ∀ x y : ℝ, -d < η₁ x y t) ∧
  IsBetaPlaneEulerOn Ω β R g ρ I (layerDomain (fun _ _ _ ↦ -d) η₁) vel P ∧
  HasConstantVorticityOn Λ I (layerDomain (fun _ _ _ ↦ -d) η₁) vel ∧
  (∀ t ∈ I, ContinuousOn (fun p ↦ vel p t) (layerClosure (fun _ _ _ ↦ -d) η₁ t)) ∧
  (∀ t ∈ I, ContinuousOn (fun p ↦ P p t) (layerClosure (fun _ _ _ ↦ -d) η₁ t)) ∧
  HasFlatBedKinematicBC d I vel

lemma isLowerLayerBetaPlaneFlow_def (Ω β R g ρ d : ℝ) (Λ : Vec3) (I : Set ℝ)
    (η₁ : ℝ → ℝ → ℝ → ℝ) (vel : Vec3 → ℝ → Vec3) (P : Vec3 → ℝ → ℝ) :
    IsLowerLayerBetaPlaneFlow Ω β R g ρ d Λ I η₁ vel P =
      (IsOpen I ∧ I.Nonempty ∧ β ≠ 0 ∧ Λ 1 + 2 * Ω ≠ 0 ∧
      Continuous (fun q : ℝ × ℝ × ℝ ↦ η₁ q.1 q.2.1 q.2.2) ∧
      (∀ t ∈ I, ∀ x y : ℝ, -d < η₁ x y t) ∧
      IsBetaPlaneEulerOn Ω β R g ρ I (layerDomain (fun _ _ _ ↦ -d) η₁) vel P ∧
      HasConstantVorticityOn Λ I (layerDomain (fun _ _ _ ↦ -d) η₁) vel ∧
      (∀ t ∈ I, ContinuousOn (fun p ↦ vel p t) (layerClosure (fun _ _ _ ↦ -d) η₁ t)) ∧
      (∀ t ∈ I, ContinuousOn (fun p ↦ P p t) (layerClosure (fun _ _ _ ↦ -d) η₁ t)) ∧
      HasFlatBedKinematicBC d I vel) := rfl

@[grind =] lemma isLowerLayerBetaPlaneFlow_iff {Ω β R g ρ d : ℝ} {Λ : Vec3} {I : Set ℝ}
    {η₁ : ℝ → ℝ → ℝ → ℝ} {vel : Vec3 → ℝ → Vec3} {P : Vec3 → ℝ → ℝ} :
    IsLowerLayerBetaPlaneFlow Ω β R g ρ d Λ I η₁ vel P ↔
      IsOpen I ∧ I.Nonempty ∧ β ≠ 0 ∧ Λ 1 + 2 * Ω ≠ 0 ∧
      Continuous (fun q : ℝ × ℝ × ℝ ↦ η₁ q.1 q.2.1 q.2.2) ∧
      (∀ t ∈ I, ∀ x y : ℝ, -d < η₁ x y t) ∧
      IsBetaPlaneEulerOn Ω β R g ρ I (layerDomain (fun _ _ _ ↦ -d) η₁) vel P ∧
      HasConstantVorticityOn Λ I (layerDomain (fun _ _ _ ↦ -d) η₁) vel ∧
      (∀ t ∈ I, ContinuousOn (fun p ↦ vel p t) (layerClosure (fun _ _ _ ↦ -d) η₁ t)) ∧
      (∀ t ∈ I, ContinuousOn (fun p ↦ P p t) (layerClosure (fun _ _ _ ↦ -d) η₁ t)) ∧
      HasFlatBedKinematicBC d I vel := Iff.rfl

/-- Two-layer $\beta$-plane constant-vorticity water wave flow over a flat bed $z = -d$,
separated by an internal wave interface $z = \eta_1(x, y, t)$ and topped by a free surface
$z = \eta_2(x, y, t)$, with kinematic boundary conditions at the interface from both layers,
interfacial pressure matching $P_1 = P_2$ on $z = \eta_1$, and atmospheric pressure
$P_2 = P_{\mathrm{atm}}$ on $z = \eta_2$. -/
def IsTwoLayerBetaPlaneFlow (Ω β R g ρ₁ ρ₂ d P_atm : ℝ) (Λ₁ Λ₂ : Vec3) (I : Set ℝ)
    (η₁ η₂ : ℝ → ℝ → ℝ → ℝ) (vel₁ vel₂ : Vec3 → ℝ → Vec3)
    (P₁ P₂ : Vec3 → ℝ → ℝ) : Prop :=
  IsLowerLayerBetaPlaneFlow Ω β R g ρ₁ d Λ₁ I η₁ vel₁ P₁ ∧
  Λ₂ 1 + 2 * Ω ≠ 0 ∧
  Continuous (fun q : ℝ × ℝ × ℝ ↦ η₂ q.1 q.2.1 q.2.2) ∧
  (∀ t ∈ I, ∀ x y : ℝ, η₁ x y t < η₂ x y t) ∧
  IsBetaPlaneEulerOn Ω β R g ρ₂ I (layerDomain η₁ η₂) vel₂ P₂ ∧
  HasConstantVorticityOn Λ₂ I (layerDomain η₁ η₂) vel₂ ∧
  (∀ t ∈ I, ContinuousOn (fun p ↦ vel₂ p t) (layerClosure η₁ η₂ t)) ∧
  (∀ t ∈ I, ContinuousOn (fun p ↦ P₂ p t) (layerClosure η₁ η₂ t)) ∧
  HasInterfaceKinematicBC η₁ I vel₁ ∧
  HasInterfaceKinematicBC η₁ I vel₂ ∧
  (∀ t ∈ I, ∀ x y : ℝ,
    P₁ (spatialPos x y (η₁ x y t)) t = P₂ (spatialPos x y (η₁ x y t)) t) ∧
  (∀ t ∈ I, ∀ x y : ℝ, P₂ (spatialPos x y (η₂ x y t)) t = P_atm)

lemma isTwoLayerBetaPlaneFlow_def (Ω β R g ρ₁ ρ₂ d P_atm : ℝ) (Λ₁ Λ₂ : Vec3) (I : Set ℝ)
    (η₁ η₂ : ℝ → ℝ → ℝ → ℝ) (vel₁ vel₂ : Vec3 → ℝ → Vec3) (P₁ P₂ : Vec3 → ℝ → ℝ) :
    IsTwoLayerBetaPlaneFlow Ω β R g ρ₁ ρ₂ d P_atm Λ₁ Λ₂ I η₁ η₂ vel₁ vel₂ P₁ P₂ =
      (IsLowerLayerBetaPlaneFlow Ω β R g ρ₁ d Λ₁ I η₁ vel₁ P₁ ∧
      Λ₂ 1 + 2 * Ω ≠ 0 ∧
      Continuous (fun q : ℝ × ℝ × ℝ ↦ η₂ q.1 q.2.1 q.2.2) ∧
      (∀ t ∈ I, ∀ x y : ℝ, η₁ x y t < η₂ x y t) ∧
      IsBetaPlaneEulerOn Ω β R g ρ₂ I (layerDomain η₁ η₂) vel₂ P₂ ∧
      HasConstantVorticityOn Λ₂ I (layerDomain η₁ η₂) vel₂ ∧
      (∀ t ∈ I, ContinuousOn (fun p ↦ vel₂ p t) (layerClosure η₁ η₂ t)) ∧
      (∀ t ∈ I, ContinuousOn (fun p ↦ P₂ p t) (layerClosure η₁ η₂ t)) ∧
      HasInterfaceKinematicBC η₁ I vel₁ ∧
      HasInterfaceKinematicBC η₁ I vel₂ ∧
      (∀ t ∈ I, ∀ x y : ℝ,
        P₁ (spatialPos x y (η₁ x y t)) t = P₂ (spatialPos x y (η₁ x y t)) t) ∧
      (∀ t ∈ I, ∀ x y : ℝ, P₂ (spatialPos x y (η₂ x y t)) t = P_atm)) := rfl

@[grind =] lemma isTwoLayerBetaPlaneFlow_iff {Ω β R g ρ₁ ρ₂ d P_atm : ℝ} {Λ₁ Λ₂ : Vec3}
    {I : Set ℝ} {η₁ η₂ : ℝ → ℝ → ℝ → ℝ} {vel₁ vel₂ : Vec3 → ℝ → Vec3}
    {P₁ P₂ : Vec3 → ℝ → ℝ} :
    IsTwoLayerBetaPlaneFlow Ω β R g ρ₁ ρ₂ d P_atm Λ₁ Λ₂ I η₁ η₂ vel₁ vel₂ P₁ P₂ ↔
      IsLowerLayerBetaPlaneFlow Ω β R g ρ₁ d Λ₁ I η₁ vel₁ P₁ ∧
      Λ₂ 1 + 2 * Ω ≠ 0 ∧
      Continuous (fun q : ℝ × ℝ × ℝ ↦ η₂ q.1 q.2.1 q.2.2) ∧
      (∀ t ∈ I, ∀ x y : ℝ, η₁ x y t < η₂ x y t) ∧
      IsBetaPlaneEulerOn Ω β R g ρ₂ I (layerDomain η₁ η₂) vel₂ P₂ ∧
      HasConstantVorticityOn Λ₂ I (layerDomain η₁ η₂) vel₂ ∧
      (∀ t ∈ I, ContinuousOn (fun p ↦ vel₂ p t) (layerClosure η₁ η₂ t)) ∧
      (∀ t ∈ I, ContinuousOn (fun p ↦ P₂ p t) (layerClosure η₁ η₂ t)) ∧
      HasInterfaceKinematicBC η₁ I vel₁ ∧
      HasInterfaceKinematicBC η₁ I vel₂ ∧
      (∀ t ∈ I, ∀ x y : ℝ,
        P₁ (spatialPos x y (η₁ x y t)) t = P₂ (spatialPos x y (η₁ x y t)) t) ∧
      (∀ t ∈ I, ∀ x y : ℝ, P₂ (spatialPos x y (η₂ x y t)) t = P_atm) := Iff.rfl

/-- Stratified $n$-layer ($n \ge 1$) $\beta$-plane constant-vorticity water wave system
(Remark 3.5), indexed by `Fin n` from bottom layer `0` (over flat bed `surfaces 0 = -d`) up to
top layer `n - 1` (bounded by free surface `surfaces ⟨n, _⟩`), with strict layer ordering, Euler
equations and constant vorticity in every layer, interfacial kinematic and pressure continuity,
and atmospheric pressure at the top free surface. -/
def IsMultiLayerBetaPlaneFlow (n : ℕ) (hn : 1 ≤ n) (Ω β R g d P_atm : ℝ)
    (ρ : Fin n → ℝ) (Λ : Fin n → Vec3) (I : Set ℝ)
    (surfaces : Fin (n + 1) → ℝ → ℝ → ℝ → ℝ)
    (vel : Fin n → Vec3 → ℝ → Vec3) (P : Fin n → Vec3 → ℝ → ℝ) : Prop :=
  IsOpen I ∧ I.Nonempty ∧ β ≠ 0 ∧
  (∀ x y t, surfaces 0 x y t = -d) ∧
  (∀ j : Fin (n + 1), Continuous (fun q : ℝ × ℝ × ℝ ↦ surfaces j q.1 q.2.1 q.2.2)) ∧
  (∀ j : Fin n, ∀ t ∈ I, ∀ x y : ℝ,
    surfaces j.castSucc x y t < surfaces j.succ x y t) ∧
  (∀ i : Fin n, Λ i 1 + 2 * Ω ≠ 0 ∧
    IsBetaPlaneEulerOn Ω β R g (ρ i) I
      (layerDomain (surfaces i.castSucc) (surfaces i.succ)) (vel i) (P i) ∧
    HasConstantVorticityOn (Λ i) I
      (layerDomain (surfaces i.castSucc) (surfaces i.succ)) (vel i) ∧
    (∀ t ∈ I, ContinuousOn (fun p ↦ vel i p t)
      (layerClosure (surfaces i.castSucc) (surfaces i.succ) t)) ∧
    (∀ t ∈ I, ContinuousOn (fun p ↦ P i p t)
      (layerClosure (surfaces i.castSucc) (surfaces i.succ) t))) ∧
  HasFlatBedKinematicBC d I (vel ⟨0, hn⟩) ∧
  (∀ i : Fin n, ∀ hi : i.1 + 1 < n,
    HasInterfaceKinematicBC (surfaces i.succ) I (vel i) ∧
    HasInterfaceKinematicBC (surfaces i.succ) I (vel ⟨i.1 + 1, hi⟩)) ∧
  (∀ i : Fin n, ∀ hi : i.1 + 1 < n, ∀ t ∈ I, ∀ x y : ℝ,
    P i (spatialPos x y (surfaces i.succ x y t)) t =
      P ⟨i.1 + 1, hi⟩ (spatialPos x y (surfaces i.succ x y t)) t) ∧
  (∀ t ∈ I, ∀ x y : ℝ,
    P ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
      (spatialPos x y (surfaces ⟨n, Nat.lt_succ_self n⟩ x y t)) t = P_atm)

lemma isMultiLayerBetaPlaneFlow_def (n : ℕ) (hn : 1 ≤ n) (Ω β R g d P_atm : ℝ)
    (ρ : Fin n → ℝ) (Λ : Fin n → Vec3) (I : Set ℝ)
    (surfaces : Fin (n + 1) → ℝ → ℝ → ℝ → ℝ)
    (vel : Fin n → Vec3 → ℝ → Vec3) (P : Fin n → Vec3 → ℝ → ℝ) :
    IsMultiLayerBetaPlaneFlow n hn Ω β R g d P_atm ρ Λ I surfaces vel P =
      (IsOpen I ∧ I.Nonempty ∧ β ≠ 0 ∧
      (∀ x y t, surfaces 0 x y t = -d) ∧
      (∀ j : Fin (n + 1), Continuous (fun q : ℝ × ℝ × ℝ ↦ surfaces j q.1 q.2.1 q.2.2)) ∧
      (∀ j : Fin n, ∀ t ∈ I, ∀ x y : ℝ,
        surfaces j.castSucc x y t < surfaces j.succ x y t) ∧
      (∀ i : Fin n, Λ i 1 + 2 * Ω ≠ 0 ∧
        IsBetaPlaneEulerOn Ω β R g (ρ i) I
          (layerDomain (surfaces i.castSucc) (surfaces i.succ)) (vel i) (P i) ∧
        HasConstantVorticityOn (Λ i) I
          (layerDomain (surfaces i.castSucc) (surfaces i.succ)) (vel i) ∧
        (∀ t ∈ I, ContinuousOn (fun p ↦ vel i p t)
          (layerClosure (surfaces i.castSucc) (surfaces i.succ) t)) ∧
        (∀ t ∈ I, ContinuousOn (fun p ↦ P i p t)
          (layerClosure (surfaces i.castSucc) (surfaces i.succ) t))) ∧
      HasFlatBedKinematicBC d I (vel ⟨0, hn⟩) ∧
      (∀ i : Fin n, ∀ hi : i.1 + 1 < n,
        HasInterfaceKinematicBC (surfaces i.succ) I (vel i) ∧
        HasInterfaceKinematicBC (surfaces i.succ) I (vel ⟨i.1 + 1, hi⟩)) ∧
      (∀ i : Fin n, ∀ hi : i.1 + 1 < n, ∀ t ∈ I, ∀ x y : ℝ,
        P i (spatialPos x y (surfaces i.succ x y t)) t =
          P ⟨i.1 + 1, hi⟩ (spatialPos x y (surfaces i.succ x y t)) t) ∧
      (∀ t ∈ I, ∀ x y : ℝ,
        P ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
          (spatialPos x y (surfaces ⟨n, Nat.lt_succ_self n⟩ x y t)) t = P_atm)) := rfl

@[grind =] lemma isMultiLayerBetaPlaneFlow_iff {n : ℕ} {hn : 1 ≤ n} {Ω β R g d P_atm : ℝ}
    {ρ : Fin n → ℝ} {Λ : Fin n → Vec3} {I : Set ℝ}
    {surfaces : Fin (n + 1) → ℝ → ℝ → ℝ → ℝ}
    {vel : Fin n → Vec3 → ℝ → Vec3} {P : Fin n → Vec3 → ℝ → ℝ} :
    IsMultiLayerBetaPlaneFlow n hn Ω β R g d P_atm ρ Λ I surfaces vel P ↔
      IsOpen I ∧ I.Nonempty ∧ β ≠ 0 ∧
      (∀ x y t, surfaces 0 x y t = -d) ∧
      (∀ j : Fin (n + 1), Continuous (fun q : ℝ × ℝ × ℝ ↦ surfaces j q.1 q.2.1 q.2.2)) ∧
      (∀ j : Fin n, ∀ t ∈ I, ∀ x y : ℝ,
        surfaces j.castSucc x y t < surfaces j.succ x y t) ∧
      (∀ i : Fin n, Λ i 1 + 2 * Ω ≠ 0 ∧
        IsBetaPlaneEulerOn Ω β R g (ρ i) I
          (layerDomain (surfaces i.castSucc) (surfaces i.succ)) (vel i) (P i) ∧
        HasConstantVorticityOn (Λ i) I
          (layerDomain (surfaces i.castSucc) (surfaces i.succ)) (vel i) ∧
        (∀ t ∈ I, ContinuousOn (fun p ↦ vel i p t)
          (layerClosure (surfaces i.castSucc) (surfaces i.succ) t)) ∧
        (∀ t ∈ I, ContinuousOn (fun p ↦ P i p t)
          (layerClosure (surfaces i.castSucc) (surfaces i.succ) t))) ∧
      HasFlatBedKinematicBC d I (vel ⟨0, hn⟩) ∧
      (∀ i : Fin n, ∀ hi : i.1 + 1 < n,
        HasInterfaceKinematicBC (surfaces i.succ) I (vel i) ∧
        HasInterfaceKinematicBC (surfaces i.succ) I (vel ⟨i.1 + 1, hi⟩)) ∧
      (∀ i : Fin n, ∀ hi : i.1 + 1 < n, ∀ t ∈ I, ∀ x y : ℝ,
        P i (spatialPos x y (surfaces i.succ x y t)) t =
          P ⟨i.1 + 1, hi⟩ (spatialPos x y (surfaces i.succ x y t)) t) ∧
      (∀ t ∈ I, ∀ x y : ℝ,
        P ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
          (spatialPos x y (surfaces ⟨n, Nat.lt_succ_self n⟩ x y t)) t = P_atm) := Iff.rfl

end LayeredFlows

end Papers.arxiv_2307_08522

end
