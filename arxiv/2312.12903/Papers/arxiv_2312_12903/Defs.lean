module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifei Duan, Yongqiang Cai, "A Minimal
   Control Family of Dynamical Systems for Universal Approximation", arXiv:2312.12903 (v1),
   https://arxiv.org/abs/2312.12903. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.BarronRidge
public import PaperLib.Geometry.Diffeomorphism.Orientation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import TauCeti.Dynamics.Flow.OfLipschitz
public import TauCeti.Geometry.Diffeomorphism.Group

import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.MetricSpace.UniformConvergence

/-!
# Core Definitions and Composition Approximation for Control-Family UAP

Foundational definitions and preliminary propositions for Yifei Duan and Yongqiang Cai,
*A Minimal Control Family of Dynamical Systems for Universal Approximation* (`arXiv:2312.12903v1`,
Section 2 `\label{sec:main}` and Section 3.1 `\label{sec:proof}`):
the $C(\Omega)$- and $L^p(\Omega)$-universal approximation properties (`HasCUAP`, `HasLpUAP`),
autonomous Lipschitz ODE flow maps (`flowMap`) and their semigroup composition laws,
orientation-preserving diffeomorphisms (`DiffZero`), control families (`ControlFamily`),
flow-map hypothesis spaces (`flowHypothesisSpace`), nonlinearity predicates (`IsNonlinear`,
`IsCoordNonlinear`, `IsFullyCoordNonlinear`), leaky-ReLU activations, and the minimal control
families $\mathcal{F}_0$, $\mathcal{F}_1$, and $\mathcal{F}_2$.

## Main declarations

* `Vec`, `supVecNorm`: Euclidean state space $\mathbb{R}^d$ and its $\ell^\infty$ coordinate norm.
* `HasCUAP`, `HasLpUAP`: $C(\Omega)$- and $L^p(\Omega)$-universal approximation properties
  (`root.tex`, Definition 1).
* `composeList`, `composition_approximation`: stability of uniform approximation under finite
  function composition (`root.tex`, Proposition 1).
* `IsGloballyLipschitz`, `flowMap`: autonomous ODE flow maps and semigroup law
  (`root.tex`, Proposition 2 and Eq. (8)).
* `DiffZero`: orientation-preserving diffeomorphisms $\mathrm{Diff}_0(\mathbb{R}^d)$ with
  positive Jacobian determinant (`root.tex`, Section 2.2).
* `ControlFamily`, `flowHypothesisSpace`: parameterized Lipschitz control families and their
  deduced flow-map hypothesis spaces $\mathcal{H}(\mathcal{F})$ (`root.tex`, Definition 2).
* `IsNonlinear`, `IsCoordNonlinear`, `IsFullyCoordNonlinear`, `affineControlFamily`,
  `diagAffineControlFamily`, `restAffineControlFamily`: nonlinearity classes and invariant control
  families (`root.tex`, Definition 3).
* `leakyRelu`, `vecLeakyRelu`, `reluVec`, `linearControlFamily`, `reluControlFamily`,
  `symmReluControlFamily`: leaky-ReLU activation and the control families $\mathcal{F}_0$,
  $\mathcal{F}_1$, and $\mathcal{F}_2$ (`root.tex`, Eqs. (11)–(12) and (15)–(16)).

## Source correspondence

* `root.tex` (`arXiv:2312.12903v1`):
  - Definition 1 (`root.tex:101-112`): `HasCUAP`, `HasLpUAP`.
  - Proposition 1 (`root.tex:127-131`):
    `composition_approximation`.
  - Proposition 2 (`root.tex:144-146`): `flowMap_zero`, `flowMap_add`, `flowMap_comp`.
  - Section 2.2 (`root.tex:158`): `DiffZero`, `diffZeroFunSet`.
  - Definition 2 (`root.tex:161-170`): `ControlFamily`, `ControlFamily.IsSymmetric`,
    `ControlFamily.IsAffineInvariant`, `ControlFamily.IsDiagAffineInvariant`,
    `ControlFamily.IsRestrictedAffineInvariant`, `flowHypothesisSpace`.
  - Definition 3 (`root.tex:222-229`): `IsNonlinear`, `IsCoordNonlinear`,
    `IsFullyCoordNonlinear`, `affineControlFamily`, `diagAffineControlFamily`,
    `restAffineControlFamily`.
  - Eqs. (11)–(12) (`root.tex:244-250`): `linearControlFamily`, `reluControlFamily`,
    `symmReluControlFamily`.
  - Eqs. (15)–(16) (`root.tex:272-281`): `leakyRelu`, `vecLeakyRelu`,
    `reluVec`.

## Formalization Notes

None in this module.
-/

public section

open Set Filter Topology Metric MeasureTheory TauCeti
open scoped Manifold ContDiff NNReal ENNReal

namespace Papers.arxiv_2312_12903

/-- Ambient $d$-dimensional Euclidean space $\mathbb{R}^d$. -/
abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Pointwise $\ell^\infty$ norm $\|x\|_\infty = \max_i |x_i|$ on $\mathbb{R}^d$. -/
def supVecNorm {d : ℕ} (x : Vec d) : ℝ :=
  ‖WithLp.ofLp x‖

theorem supVecNorm_def {d : ℕ} (x : Vec d) :
    supVecNorm x = ‖WithLp.ofLp x‖ := by
  rfl

@[simp]
theorem supVecNorm_zero (d : ℕ) : supVecNorm (0 : Vec d) = 0 := by
  simp [supVecNorm]

@[simp]
theorem supVecNorm_neg {d : ℕ} (x : Vec d) : supVecNorm (-x) = supVecNorm x := by
  simp [supVecNorm]

theorem supVecNorm_nonneg {d : ℕ} (x : Vec d) : 0 ≤ supVecNorm x :=
  norm_nonneg _

theorem abs_apply_le_supVecNorm {d : ℕ} (x : Vec d) (i : Fin d) :
    |x i| ≤ supVecNorm x :=
  norm_le_pi_norm (WithLp.ofLp x) i

theorem supVecNorm_le_iff {d : ℕ} (x : Vec d) {r : ℝ} (hr : 0 ≤ r) :
    supVecNorm x ≤ r ↔ ∀ i : Fin d, |x i| ≤ r := by
  rw [supVecNorm_def, pi_norm_le_iff_of_nonneg hr]
  rfl

theorem supVecNorm_le_norm {d : ℕ} (x : Vec d) :
    supVecNorm x ≤ ‖x‖ := by
  rw [supVecNorm_le_iff _ (norm_nonneg x)]
  intro i
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i

theorem norm_le_sqrt_mul_supVecNorm {d : ℕ} (x : Vec d) :
    ‖x‖ ≤ Real.sqrt d * supVecNorm x := by
  have hsq : ‖x‖ ^ 2 ≤ (Real.sqrt d * supVecNorm x) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    calc ∑ i : Fin d, ‖x i‖ ^ 2
        ≤ ∑ _i : Fin d, supVecNorm x ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [Real.norm_eq_abs]
          exact sq_le_sq' (by linarith [abs_nonneg (x i), supVecNorm_nonneg x])
            (abs_apply_le_supVecNorm x i)
      _ = (d : ℝ) * supVecNorm x ^ 2 := by simp
  have hsqrt_nonneg : 0 ≤ Real.sqrt d * supVecNorm x :=
    mul_nonneg (Real.sqrt_nonneg d) (supVecNorm_nonneg x)
  nlinarith [norm_nonneg x, hsqrt_nonneg]

/-- A hypothesis space $\mathcal{H}$ has the $C(\Omega)$-universal approximation property
(`C(\Omega)`-UAP) for a target class $\mathcal{T}$ on $\Omega \subset \mathbb{R}^d$ if every
$g \in \mathcal{T}$ can be uniformly approximated on $\Omega$ in the $\ell^\infty$ norm by
elements of $\mathcal{H}$ (`root.tex`, Definition 1(1)). -/
def HasCUAP {d : ℕ} (Ω : Set (Vec d)) (T H : Set (Vec d → Vec d)) : Prop :=
  ∀ g ∈ T, ∀ ε > 0, ∃ h ∈ H, ∀ x ∈ Ω, supVecNorm (g x - h x) ≤ ε

theorem hasCUAP_def {d : ℕ} (Ω : Set (Vec d)) (T H : Set (Vec d → Vec d)) :
    HasCUAP Ω T H = ∀ g ∈ T, ∀ ε > 0, ∃ h ∈ H, ∀ x ∈ Ω, supVecNorm (g x - h x) ≤ ε := by
  rfl

@[simp]
theorem hasCUAP_iff {d : ℕ} {Ω : Set (Vec d)} {T H : Set (Vec d → Vec d)} :
    HasCUAP Ω T H ↔ ∀ g ∈ T, ∀ ε > 0, ∃ h ∈ H, ∀ x ∈ Ω, supVecNorm (g x - h x) ≤ ε := by
  rfl

/-- Equivalence between $C(\Omega)$-UAP in the coordinate $\ell^\infty$ norm and in the
Euclidean $\ell^2$ norm. -/
theorem hasCUAP_iff_euclid {d : ℕ} {Ω : Set (Vec d)} {T H : Set (Vec d → Vec d)} :
    HasCUAP Ω T H ↔ ∀ g ∈ T, ∀ ε > 0, ∃ h ∈ H, ∀ x ∈ Ω, ‖g x - h x‖ ≤ ε := by
  constructor
  · intro hUAP g hg ε hε
    have hpos : 0 < ε / (Real.sqrt d + 1) := div_pos hε (by positivity)
    obtain ⟨h, hhH, hh⟩ := hUAP g hg _ hpos
    refine ⟨h, hhH, fun x hx ↦ ?_⟩
    have h1 := norm_le_sqrt_mul_supVecNorm (g x - h x)
    have h2 : Real.sqrt d * supVecNorm (g x - h x) ≤ Real.sqrt d * (ε / (Real.sqrt d + 1)) :=
      mul_le_mul_of_nonneg_left (hh x hx) (Real.sqrt_nonneg d)
    have h3 : Real.sqrt d * (ε / (Real.sqrt d + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [Real.sqrt_nonneg d]
    linarith
  · intro hUAP g hg ε hε
    obtain ⟨h, hhH, hh⟩ := hUAP g hg ε hε
    exact ⟨h, hhH, fun x hx ↦ (supVecNorm_le_norm _).trans (hh x hx)⟩

/-- A hypothesis space $\mathcal{H}$ has the $L^p(\Omega)$-universal approximation property
(`L^p(\Omega)`-UAP) for a target class $\mathcal{T}$ on $\Omega \subset \mathbb{R}^d$
($1 \le p < \infty$) if every $g \in \mathcal{T}$ is approximated in $L^p(\Omega)$ by
elements of $\mathcal{H}$ (`root.tex`, Definition 1(2)). -/
def HasLpUAP {d : ℕ} (Ω : Set (Vec d)) (p : ℝ) (T H : Set (Vec d → Vec d)) : Prop :=
  ∀ g ∈ T, ∀ ε > 0, ∃ h ∈ H,
    (∫ x in Ω, (supVecNorm (g x - h x)) ^ p) ^ (1 / p) ≤ ε

theorem hasLpUAP_def {d : ℕ} (Ω : Set (Vec d)) (p : ℝ) (T H : Set (Vec d → Vec d)) :
    HasLpUAP Ω p T H = ∀ g ∈ T, ∀ ε > 0, ∃ h ∈ H,
      (∫ x in Ω, (supVecNorm (g x - h x)) ^ p) ^ (1 / p) ≤ ε := by
  rfl

@[simp]
theorem hasLpUAP_iff {d : ℕ} {Ω : Set (Vec d)} {p : ℝ} {T H : Set (Vec d → Vec d)} :
    HasLpUAP Ω p T H ↔ ∀ g ∈ T, ∀ ε > 0, ∃ h ∈ H,
      (∫ x in Ω, (supVecNorm (g x - h x)) ^ p) ^ (1 / p) ≤ ε := by
  rfl

/-- Right-to-left composition `f_n ∘ ... ∘ f_1` of a list `[f_n, ..., f_1]`. -/
def composeList {α : Type*} : List (α → α) → α → α
  | [], x => x
  | f :: fs, x => f (composeList fs x)

@[simp]
theorem composeList_nil {α : Type*} (x : α) : composeList [] x = x := by
  rfl

@[simp]
theorem composeList_cons {α : Type*} (f : α → α) (fs : List (α → α)) (x : α) :
    composeList (f :: fs) x = f (composeList fs x) := by
  rfl

private lemma continuousOn_composeList {E : Type*} [TopologicalSpace E] :
    ∀ (steps : List ((E → E) × Set E)) (K : Set E),
      (∀ p ∈ steps, ContinuousOn p.1 p.2) →
      (∀ (pre suf : List ((E → E) × Set E)) (p : (E → E) × Set E),
        steps = pre ++ p :: suf → MapsTo (composeList (suf.map Prod.fst)) K p.2) →
      ContinuousOn (composeList (steps.map Prod.fst)) K
  | [], _, _, _ => continuousOn_id
  | p :: tl, K, hcont, hmaps => by
    simp only [List.map_cons]
    have htl_cont : ContinuousOn (composeList (tl.map Prod.fst)) K :=
      continuousOn_composeList tl K (fun q hq ↦ hcont q (List.mem_cons_of_mem p hq))
        (fun pre suf q hsplit ↦ hmaps (p :: pre) suf q (by simp [hsplit]))
    have hK_to_p : MapsTo (composeList (tl.map Prod.fst)) K p.2 :=
      hmaps [] tl p rfl
    exact (hcont p List.mem_cons_self).comp htl_cont hK_to_p

/-- Uniform approximation of a finite composition of continuous maps on open domains
(`root.tex`, Proposition 1). -/
theorem composition_approximation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] (Fset : Set (E → E)) :
    ∀ (steps : List ((E → E) × Set E)),
      (∀ p ∈ steps, IsOpen p.2 ∧ ContinuousOn p.1 p.2 ∧
        ∀ K' : Set E, IsCompact K' → K' ⊆ p.2 →
          ∀ δ > 0, ∃ g ∈ Fset, ∀ x ∈ K', ‖p.1 x - g x‖ ≤ δ) →
      ∀ (K : Set E), IsCompact K →
      (∀ (pre suf : List ((E → E) × Set E)) (p : (E → E) × Set E),
        steps = pre ++ p :: suf → MapsTo (composeList (suf.map Prod.fst)) K p.2) →
      ∀ ε > 0, ∃ (approx : List (E → E)),
        approx.length = steps.length ∧
        (∀ g ∈ approx, g ∈ Fset) ∧
        ∀ x ∈ K, ‖composeList (steps.map Prod.fst) x - composeList approx x‖ ≤ ε
  | [], _, K, _, _, ε, hε =>
    ⟨[], rfl, by simp, fun x _ ↦ by simp [le_of_lt hε]⟩
  | p :: tl, hsteps, K, hK, hmaps, ε, hε => by
    have hp := hsteps p List.mem_cons_self
    have htl := fun q hq ↦ hsteps q (List.mem_cons_of_mem p hq)
    have htl_maps : ∀ (pre suf : List ((E → E) × Set E)) (q : (E → E) × Set E),
        tl = pre ++ q :: suf → MapsTo (composeList (suf.map Prod.fst)) K q.2 :=
      fun pre suf q hsplit ↦ hmaps (p :: pre) suf q (by simp [hsplit])
    have htl_cont : ContinuousOn (composeList (tl.map Prod.fst)) K :=
      continuousOn_composeList tl K (fun q hq ↦ (htl q hq).2.1) htl_maps
    have hK_to_p : MapsTo (composeList (tl.map Prod.fst)) K p.2 := hmaps [] tl p rfl
    have himg_comp : IsCompact ((composeList (tl.map Prod.fst)) '' K) :=
      hK.image_of_continuousOn htl_cont
    have himg_sub : (composeList (tl.map Prod.fst)) '' K ⊆ p.2 := image_subset_iff.mpr hK_to_p
    obtain ⟨r, hr_pos, hr_sub⟩ := himg_comp.exists_cthickening_subset_open hp.1 himg_sub
    let K' := Metric.cthickening r ((composeList (tl.map Prod.fst)) '' K)
    have hK'_comp : IsCompact K' := himg_comp.cthickening
    have huc : UniformContinuousOn p.1 K' :=
      hK'_comp.uniformContinuousOn_of_continuous (hp.2.1.mono hr_sub)
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
    let δ := min r (min (δ₁ / 2) (ε / 2))
    have hδ_pos : 0 < δ := lt_min hr_pos (lt_min (half_pos hδ₁_pos) (half_pos hε))
    obtain ⟨g_hd, hg_hd_mem, hg_hd⟩ := hp.2.2 K' hK'_comp hr_sub (ε / 2) (half_pos hε)
    obtain ⟨g_tl, hg_tl_len, hg_tl_mem, hg_tl⟩ :=
      composition_approximation Fset tl htl K hK htl_maps δ hδ_pos
    refine ⟨g_hd :: g_tl, by simp [hg_tl_len], ?_, fun x hx ↦ ?_⟩
    · intro g hg
      rcases List.mem_cons.mp hg with rfl | hg
      · exact hg_hd_mem
      · exact hg_tl_mem g hg
    · simp only [List.map_cons, composeList_cons]
      have hy_mem : composeList (tl.map Prod.fst) x ∈
          (composeList (tl.map Prod.fst)) '' K := mem_image_of_mem _ hx
      have hz_dist : dist (composeList g_tl x) (composeList (tl.map Prod.fst) x) ≤ δ := by
        rw [dist_comm, dist_eq_norm]
        exact hg_tl x hx
      have hz_K' : composeList g_tl x ∈ K' :=
        Metric.mem_cthickening_of_dist_le _ _ _ _ hy_mem (hz_dist.trans (min_le_left _ _))
      have hy_K' : composeList (tl.map Prod.fst) x ∈ K' :=
        Metric.self_subset_cthickening _ hy_mem
      have hdist_lt : dist (composeList (tl.map Prod.fst) x) (composeList g_tl x) < δ₁ := by
        rw [dist_comm]
        exact lt_of_le_of_lt (hz_dist.trans (min_le_right _ _))
          (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₁_pos))
      have h1 : ‖p.1 (composeList (tl.map Prod.fst) x) - p.1 (composeList g_tl x)‖ ≤ ε / 2 :=
        le_of_lt (by simpa [dist_eq_norm] using hδ₁ _ hy_K' _ hz_K' hdist_lt)
      have h2 : ‖p.1 (composeList g_tl x) - g_hd (composeList g_tl x)‖ ≤ ε / 2 :=
        hg_hd _ hz_K'
      rw [← sub_add_sub_cancel (p.1 (composeList (tl.map Prod.fst) x))
        (p.1 (composeList g_tl x)) (g_hd (composeList g_tl x))]
      exact (norm_add_le _ _).trans (add_le_add h1 h2 |>.trans_eq (add_halves ε))

/-- Global Lipschitz continuity `∃ K, LipschitzWith K f`. -/
def IsGloballyLipschitz {E : Type*} [PseudoMetricSpace E] (f : E → E) : Prop :=
  ∃ K : ℝ≥0, LipschitzWith K f

theorem isGloballyLipschitz_def {E : Type*} [PseudoMetricSpace E] (f : E → E) :
    IsGloballyLipschitz f = ∃ K : ℝ≥0, LipschitzWith K f := by
  rfl

@[simp]
theorem isGloballyLipschitz_iff {E : Type*} [PseudoMetricSpace E] {f : E → E} :
    IsGloballyLipschitz f ↔ ∃ K : ℝ≥0, LipschitzWith K f := by
  rfl

theorem IsGloballyLipschitz.continuous {E : Type*} [PseudoMetricSpace E] {f : E → E}
    (hf : IsGloballyLipschitz f) : Continuous f :=
  let ⟨_, hK⟩ := hf
  hK.continuous

/-- Autonomous flow map $\phi_f^t$ of $\dot x(t) = f(x(t))$ for a globally Lipschitz vector field
$f$ on a Banach space (`root.tex`, Section 2.2), constructed via `TauCeti.flowOfLipschitz`. -/
noncomputable def flowMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : E → E) (hf : IsGloballyLipschitz f) (t : ℝ) (x : E) : E :=
  TauCeti.flowOfLipschitz f hf.choose_spec t x

theorem flowMap_eq_flowOfLipschitz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : E → E} (hf : IsGloballyLipschitz f) {K : ℝ≥0}
    (hK : LipschitzWith K f) (t : ℝ) (x : E) :
    flowMap f hf t x = TauCeti.flowOfLipschitz f hK t x := by
  unfold flowMap
  rw [TauCeti.flowOfLipschitz_congr hf.choose_spec hK]

@[simp]
theorem flowMap_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : E → E) (hf : IsGloballyLipschitz f) (x : E) :
    flowMap f hf 0 x = x := by
  simp [flowMap]

/-- Semigroup/group composition law $\phi_f^{t_1} \circ \phi_f^{t_2} = \phi_f^{t_1 + t_2}$
(`root.tex`, Proposition 2). -/
theorem flowMap_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : E → E) (hf : IsGloballyLipschitz f) (t₁ t₂ : ℝ) (x : E) :
    flowMap f hf t₁ (flowMap f hf t₂ x) = flowMap f hf (t₁ + t₂) x := by
  unfold flowMap
  exact ((TauCeti.flowOfLipschitz f hf.choose_spec).map_add t₁ t₂ x).symm

theorem flowMap_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : E → E) (hf : IsGloballyLipschitz f) (t₁ t₂ : ℝ) :
    flowMap f hf t₁ ∘ flowMap f hf t₂ = flowMap f hf (t₁ + t₂) := by
  ext x
  exact flowMap_add f hf t₁ t₂ x

theorem hasDerivAt_flowMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : E → E) (hf : IsGloballyLipschitz f) (x : E) (t : ℝ) :
    HasDerivAt (fun s ↦ flowMap f hf s x) (f (flowMap f hf t x)) t :=
  TauCeti.hasDerivAt_flowOfLipschitz hf.choose_spec x t

theorem eq_flowMap_of_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : E → E} (hf : IsGloballyLipschitz f) {γ : ℝ → E}
    (hγ : ∀ t, HasDerivAt γ (f (γ t)) t) (t : ℝ) :
    γ t = flowMap f hf t (γ 0) :=
  TauCeti.eq_flowOfLipschitz hf.choose_spec hγ t

theorem flowMap_eq_add_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : E → E) (hf : IsGloballyLipschitz f) (x : E) (t : ℝ) :
    flowMap f hf t x = x + ∫ τ in (0 : ℝ)..t, f (flowMap f hf τ x) :=
  TauCeti.flowOfLipschitz_eq_add_integral hf.choose_spec x t

theorem lipschitzWith_flowMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : E → E} {K : ℝ≥0} (hf : IsGloballyLipschitz f)
    (hK : LipschitzWith K f) (t : ℝ) :
    LipschitzWith (Real.exp (K * |t|)).toNNReal (flowMap f hf t) := by
  have h := TauCeti.lipschitzWith_flowOfLipschitz hK t
  rwa [← TauCeti.flowOfLipschitz_congr hf.choose_spec hK] at h

/-- Smoothness-`n` orientation-preserving diffeomorphisms $\mathrm{Diff}_0(\mathbb{R}^d)$ with
positive Jacobian determinant $\det(\nabla \Phi(x)) > 0$ (`root.tex`, Section 2.2). -/
def DiffZero (d : ℕ) (n : ℕ∞ω) :
    Set (Vec d ≃ₘ^n⟮𝓘(ℝ, Vec d), 𝓘(ℝ, Vec d)⟯ Vec d) :=
  { Φ | ∀ x : Vec d, 0 < (fderiv ℝ Φ x).det }

theorem mem_diffZero_iff {d : ℕ} {n : ℕ∞ω}
    {Φ : Vec d ≃ₘ^n⟮𝓘(ℝ, Vec d), 𝓘(ℝ, Vec d)⟯ Vec d} :
    Φ ∈ DiffZero d n ↔ ∀ x : Vec d, 0 < (fderiv ℝ Φ x).det := Iff.rfl

/-- Coercion of $\mathrm{Diff}_0(\mathbb{R}^d)$ to plain maps `Vec d → Vec d`. -/
def diffZeroFunSet (d : ℕ) (n : ℕ∞ω) : Set (Vec d → Vec d) :=
  (fun Φ : Vec d ≃ₘ^n⟮𝓘(ℝ, Vec d), 𝓘(ℝ, Vec d)⟯ Vec d ↦ (Φ : Vec d → Vec d)) '' DiffZero d n

theorem mem_diffZeroFunSet_iff {d : ℕ} {n : ℕ∞ω} {g : Vec d → Vec d} :
    g ∈ diffZeroFunSet d n ↔
      ∃ Φ ∈ DiffZero d n, (Φ : Vec d → Vec d) = g := Iff.rfl

/-- A control family $\mathcal{F} \subseteq (\mathbb{R}^d \to \mathbb{R}^d)$
(`root.tex`, Definition 2). -/
abbrev ControlFamily (d : ℕ) := Set (Vec d → Vec d)

/-- Every vector field in $\mathcal{F}$ is globally Lipschitz continuous
(`root.tex`, Section 2.2). -/
def ControlFamily.IsLipschitz {d : ℕ} (F : ControlFamily d) : Prop :=
  ∀ f ∈ F, IsGloballyLipschitz f

@[simp]
theorem ControlFamily.isLipschitz_iff {d : ℕ} {F : ControlFamily d} :
    F.IsLipschitz ↔ ∀ f ∈ F, IsGloballyLipschitz f := Iff.rfl

/-- Symmetry condition $f \in \mathcal{F} \implies -f \in \mathcal{F}$
(`root.tex`, Definition 2(1)). -/
def ControlFamily.IsSymmetric {d : ℕ} (F : ControlFamily d) : Prop :=
  ∀ f ∈ F, -f ∈ F

@[simp]
theorem ControlFamily.isSymmetric_iff {d : ℕ} {F : ControlFamily d} :
    F.IsSymmetric ↔ ∀ f ∈ F, -f ∈ F := Iff.rfl

/-- Affine transformation $x \mapsto D f(A x + b)$ used in affine-invariant control families. -/
noncomputable def affineTransform {d : ℕ} (D A : Matrix (Fin d) (Fin d) ℝ) (b : Vec d)
    (f : Vec d → Vec d) (x : Vec d) : Vec d :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm
    (D.mulVec (WithLp.ofLp (f ((EuclideanSpace.equiv (Fin d) ℝ).symm
      (A.mulVec (WithLp.ofLp x)) + b))))

@[simp]
theorem affineTransform_apply {d : ℕ} (D A : Matrix (Fin d) (Fin d) ℝ) (b : Vec d)
    (f : Vec d → Vec d) (x : Vec d) (i : Fin d) :
    affineTransform D A b f x i =
      ∑ j : Fin d, D i j * f ((EuclideanSpace.equiv (Fin d) ℝ).symm
        (A.mulVec (WithLp.ofLp x)) + b) j := by
  simp [affineTransform, Matrix.mulVec, dotProduct]

/-- Affine invariance $f \in \mathcal{F} \implies D f(A \cdot + b) \in \mathcal{F}$
(`root.tex`, Definition 2(2)). -/
def ControlFamily.IsAffineInvariant {d : ℕ} (F : ControlFamily d) : Prop :=
  ∀ f ∈ F, ∀ (D A : Matrix (Fin d) (Fin d) ℝ) (b : Vec d),
    affineTransform D A b f ∈ F

@[simp]
theorem ControlFamily.isAffineInvariant_iff {d : ℕ} {F : ControlFamily d} :
    F.IsAffineInvariant ↔
      ∀ f ∈ F, ∀ (D A : Matrix (Fin d) (Fin d) ℝ) (b : Vec d),
        affineTransform D A b f ∈ F := Iff.rfl

/-- Diagonal affine invariance (`root.tex`, Definition 2(3)). -/
def ControlFamily.IsDiagAffineInvariant {d : ℕ} (F : ControlFamily d) : Prop :=
  ∀ f ∈ F, ∀ (u v : Fin d → ℝ) (b : Vec d),
    affineTransform (Matrix.diagonal u) (Matrix.diagonal v) b f ∈ F

@[simp]
theorem ControlFamily.isDiagAffineInvariant_iff {d : ℕ} {F : ControlFamily d} :
    F.IsDiagAffineInvariant ↔
      ∀ f ∈ F, ∀ (u v : Fin d → ℝ) (b : Vec d),
        affineTransform (Matrix.diagonal u) (Matrix.diagonal v) b f ∈ F := Iff.rfl

/-- Restricted affine invariance (`root.tex`, Definition 2(4)): diagonal $D$ with entries in
$\{-1, 0, 1\}$ and diagonal $A$ with $|A_{ii}| \le 1$. -/
def ControlFamily.IsRestrictedAffineInvariant {d : ℕ} (F : ControlFamily d) : Prop :=
  ∀ f ∈ F, ∀ (u v : Fin d → ℝ) (b : Vec d),
    (∀ i, u i = -1 ∨ u i = 0 ∨ u i = 1) →
    (∀ i, |v i| ≤ 1) →
    affineTransform (Matrix.diagonal u) (Matrix.diagonal v) b f ∈ F

@[simp]
theorem ControlFamily.isRestrictedAffineInvariant_iff {d : ℕ} {F : ControlFamily d} :
    F.IsRestrictedAffineInvariant ↔
      ∀ f ∈ F, ∀ (u v : Fin d → ℝ) (b : Vec d),
        (∀ i, u i = -1 ∨ u i = 0 ∨ u i = 1) →
        (∀ i, |v i| ≤ 1) →
        affineTransform (Matrix.diagonal u) (Matrix.diagonal v) b f ∈ F := Iff.rfl

/-- Deduced flow-map hypothesis space $\mathcal{H}(\mathcal{F})$ consisting of all finite
compositions $\phi_{f_n}^{\tau_n} \circ \dots \circ \phi_{f_1}^{\tau_1}$ with $f_i \in \mathcal{F}$
globally Lipschitz and $\tau_i \ge 0$ (`root.tex`, Eq. (7)). -/
inductive MemFlowHypothesisSpace {d : ℕ} (F : ControlFamily d) : (Vec d → Vec d) → Prop
  | id : MemFlowHypothesisSpace F id
  | step {f g : Vec d → Vec d} (hfF : f ∈ F) (hfLip : IsGloballyLipschitz f)
      {τ : ℝ} (hτ : 0 ≤ τ) (hg : MemFlowHypothesisSpace F g) :
      MemFlowHypothesisSpace F (flowMap f hfLip τ ∘ g)

/-- The set $\mathcal{H}(\mathcal{F})$ of flow-map compositions generated by $\mathcal{F}$. -/
def flowHypothesisSpace {d : ℕ} (F : ControlFamily d) : Set (Vec d → Vec d) :=
  { h | MemFlowHypothesisSpace F h }

@[simp]
theorem mem_flowHypothesisSpace_iff {d : ℕ} {F : ControlFamily d} {h : Vec d → Vec d} :
    h ∈ flowHypothesisSpace F ↔ MemFlowHypothesisSpace F h := Iff.rfl

theorem id_mem_flowHypothesisSpace {d : ℕ} (F : ControlFamily d) :
    id ∈ flowHypothesisSpace F :=
  MemFlowHypothesisSpace.id

theorem flowMap_mem_flowHypothesisSpace {d : ℕ} {F : ControlFamily d} {f : Vec d → Vec d}
    (hfF : f ∈ F) (hfLip : IsGloballyLipschitz f) {τ : ℝ} (hτ : 0 ≤ τ) :
    flowMap f hfLip τ ∈ flowHypothesisSpace F := by
  simpa using MemFlowHypothesisSpace.step hfF hfLip hτ MemFlowHypothesisSpace.id

theorem comp_mem_flowHypothesisSpace {d : ℕ} {F : ControlFamily d} {h₁ h₂ : Vec d → Vec d}
    (hh₁ : h₁ ∈ flowHypothesisSpace F) (hh₂ : h₂ ∈ flowHypothesisSpace F) :
    h₁ ∘ h₂ ∈ flowHypothesisSpace F := by
  induction hh₁ with
  | id => simpa using hh₂
  | step hfF hfLip hτ _ ih =>
    rw [Function.comp_assoc]
    exact MemFlowHypothesisSpace.step hfF hfLip hτ ih

theorem flowHypothesisSpace_mono {d : ℕ} {F₁ F₂ : ControlFamily d} (hsub : F₁ ⊆ F₂) :
    flowHypothesisSpace F₁ ⊆ flowHypothesisSpace F₂ := by
  intro h hh
  induction hh with
  | id => exact MemFlowHypothesisSpace.id
  | step hfF hfLip hτ _ ih => exact MemFlowHypothesisSpace.step (hsub hfF) hfLip hτ ih

/-- A scalar function $g : \mathbb{R} \to \mathbb{R}$ is affine (`x ↦ a * x + b`). -/
def IsAffine1D (g : ℝ → ℝ) : Prop :=
  ∃ a b : ℝ, ∀ x : ℝ, g x = a * x + b

@[simp]
theorem isAffine1D_iff {g : ℝ → ℝ} :
    IsAffine1D g ↔ ∃ a b : ℝ, ∀ x : ℝ, g x = a * x + b := Iff.rfl

/-- A scalar function $g : \mathbb{R}^d \to \mathbb{R}$ is affine (`x ↦ ⟪w, x⟫ + b`). -/
def IsAffineScalar {d : ℕ} (g : Vec d → ℝ) : Prop :=
  ∃ (w : Vec d) (b : ℝ), ∀ x : Vec d, g x = inner ℝ w x + b

@[simp]
theorem isAffineScalar_iff {d : ℕ} {g : Vec d → ℝ} :
    IsAffineScalar g ↔ ∃ (w : Vec d) (b : ℝ), ∀ x : Vec d, g x = inner ℝ w x + b := Iff.rfl

/-- A vector-valued function $f : \mathbb{R}^d \to \mathbb{R}^{d'}$ is nonlinear if at least one
component $f_i$ is non-affine (`root.tex`, Definition 3(1)). -/
def IsNonlinear {d d' : ℕ} (f : Vec d → Vec d') : Prop :=
  ∃ i : Fin d', ¬ IsAffineScalar (fun x ↦ f x i)

@[simp]
theorem isNonlinear_iff {d d' : ℕ} {f : Vec d → Vec d'} :
    IsNonlinear f ↔ ∃ i : Fin d', ¬ IsAffineScalar (fun x ↦ f x i) := Iff.rfl

/-- A scalar function $f_i : \mathbb{R}^d \to \mathbb{R}$ is coordinate nonlinear if for every
coordinate basis vector $e_j$ there exists $b_{ij} \in \mathbb{R}^d$ such that
$t \mapsto f_i(t e_j + b_{ij})$ is non-affine (`root.tex`, Definition 3(2)). -/
def IsCoordNonlinear {d : ℕ} (g : Vec d → ℝ) : Prop :=
  ∀ j : Fin d, ∃ b : Vec d, ¬ IsAffine1D (fun t : ℝ ↦ g (t • EuclideanSpace.single j 1 + b))

@[simp]
theorem isCoordNonlinear_iff {d : ℕ} {g : Vec d → ℝ} :
    IsCoordNonlinear g ↔
      ∀ j : Fin d, ∃ b : Vec d,
        ¬ IsAffine1D (fun t : ℝ ↦ g (t • EuclideanSpace.single j 1 + b)) := Iff.rfl

/-- A vector-valued function $f : \mathbb{R}^d \to \mathbb{R}^{d'}$ is fully coordinate nonlinear
if every component $f_i$ is coordinate nonlinear (`root.tex`, Definition 3(3)). -/
def IsFullyCoordNonlinear {d d' : ℕ} (f : Vec d → Vec d') : Prop :=
  ∀ i : Fin d', IsCoordNonlinear (fun x ↦ f x i)

@[simp]
theorem isFullyCoordNonlinear_iff {d d' : ℕ} {f : Vec d → Vec d'} :
    IsFullyCoordNonlinear f ↔ ∀ i : Fin d', IsCoordNonlinear (fun x ↦ f x i) := Iff.rfl

/-- Smallest affine-invariant control family $\mathcal{F}_{\mathrm{aff}}(f)$ containing $f$
(`root.tex`, Section 2.3). -/
def affineControlFamily {d : ℕ} (f : Vec d → Vec d) : ControlFamily d :=
  { g | ∃ (D A : Matrix (Fin d) (Fin d) ℝ) (b : Vec d), g = affineTransform D A b f }

@[simp]
theorem mem_affineControlFamily_iff {d : ℕ} {f g : Vec d → Vec d} :
    g ∈ affineControlFamily f ↔
      ∃ (D A : Matrix (Fin d) (Fin d) ℝ) (b : Vec d), g = affineTransform D A b f := Iff.rfl

/-- Smallest diagonal-affine-invariant control family $\mathcal{F}_{\mathrm{diag}}(f)$
containing $f$ (`root.tex`, Section 2.3). -/
def diagAffineControlFamily {d : ℕ} (f : Vec d → Vec d) : ControlFamily d :=
  { g | ∃ (u v : Fin d → ℝ) (b : Vec d),
    g = affineTransform (Matrix.diagonal u) (Matrix.diagonal v) b f }

@[simp]
theorem mem_diagAffineControlFamily_iff {d : ℕ} {f g : Vec d → Vec d} :
    g ∈ diagAffineControlFamily f ↔
      ∃ (u v : Fin d → ℝ) (b : Vec d),
        g = affineTransform (Matrix.diagonal u) (Matrix.diagonal v) b f := Iff.rfl

/-- Restricted affine-invariant control family $\mathcal{F}_{\mathrm{rest}}(f)$ containing $f$
(`root.tex`, Section 2.3). -/
def restAffineControlFamily {d : ℕ} (f : Vec d → Vec d) : ControlFamily d :=
  { g | ∃ (u v : Fin d → ℝ) (b : Vec d),
    (∀ i, u i = -1 ∨ u i = 0 ∨ u i = 1) ∧
    (∀ i, |v i| ≤ 1) ∧
    g = affineTransform (Matrix.diagonal u) (Matrix.diagonal v) b f }

@[simp]
theorem mem_restAffineControlFamily_iff {d : ℕ} {f g : Vec d → Vec d} :
    g ∈ restAffineControlFamily f ↔
      ∃ (u v : Fin d → ℝ) (b : Vec d),
        (∀ i, u i = -1 ∨ u i = 0 ∨ u i = 1) ∧
        (∀ i, |v i| ≤ 1) ∧
        g = affineTransform (Matrix.diagonal u) (Matrix.diagonal v) b f := Iff.rfl

/-- Scalar leaky-ReLU activation $\sigma_\alpha(t)$ (`root.tex`, Eq. (16)). -/
noncomputable def leakyRelu (α t : ℝ) : ℝ :=
  if 0 ≤ t then t else α * t

@[simp]
theorem leakyRelu_of_nonneg (α : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    leakyRelu α t = t :=
  ite_eq_left_iff.mpr fun h ↦ (h ht).elim

@[simp]
theorem leakyRelu_of_neg (α : ℝ) {t : ℝ} (ht : t < 0) :
    leakyRelu α t = α * t :=
  ite_eq_right_iff.mpr fun h ↦ (not_le.mpr ht h).elim

theorem leakyRelu_zero_eq_relu (t : ℝ) :
    leakyRelu 0 t = Real.relu t := by
  rw [Real.relu_def]
  unfold leakyRelu
  split_ifs with ht
  · exact (max_eq_right ht).symm
  · exact (by simp [max_eq_left (le_of_not_ge ht)])

theorem leakyRelu_one (t : ℝ) :
    leakyRelu 1 t = t := by
  unfold leakyRelu
  split_ifs <;> ring

theorem leakyRelu_neg_identity {α : ℝ} (hα : α ≠ 0) (t : ℝ) :
    leakyRelu α (-t) = -α * leakyRelu (1 / α) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hnt : 0 ≤ -t := by linarith
    rw [leakyRelu_of_nonneg α hnt, leakyRelu_of_neg (1 / α) ht]
    field_simp [hα]
  · simp [leakyRelu]
  · have hnt : -t < 0 := by linarith
    rw [leakyRelu_of_neg α hnt, leakyRelu_of_nonneg (1 / α) (le_of_lt ht)]
    ring

theorem lipschitzWith_leakyRelu {α : ℝ} (hα : 0 ≤ α) :
    LipschitzWith (max 1 α).toNNReal (leakyRelu α) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
  have h1 : (1 : ℝ) ≤ max 1 α := le_max_left 1 α
  have h2 : α ≤ max 1 α := le_max_right 1 α
  unfold leakyRelu
  split_ifs with hx hy hy
  · simpa using mul_le_mul_of_nonneg_right h1 (abs_nonneg (x - y))
  · have hy' : y < 0 := lt_of_not_ge hy
    have hxy : |x - y| = x - y := abs_of_nonneg (by linarith)
    rw [hxy]
    have hdiff : x - α * y ≤ max 1 α * (x - y) := by
      have : x - α * y = x - y + (1 - α) * y := by ring
      have : (1 - α) * y ≤ (max 1 α - 1) * (x - y) := by nlinarith
      linarith
    have hdiff2 : -(max 1 α * (x - y)) ≤ x - α * y := by nlinarith
    exact abs_le.mpr ⟨hdiff2, hdiff⟩
  · have hx' : x < 0 := lt_of_not_ge hx
    have hyx : |x - y| = y - x := by rw [abs_sub_comm]; exact abs_of_nonneg (by linarith)
    rw [hyx]
    have hdiff : α * x - y ≤ max 1 α * (y - x) := by nlinarith
    have hdiff2 : -(max 1 α * (y - x)) ≤ α * x - y := by nlinarith
    exact abs_le.mpr ⟨hdiff2, hdiff⟩
  · have heq : α * x - α * y = α * (x - y) := by ring
    rw [heq, abs_mul, abs_of_nonneg hα]
    exact mul_le_mul_of_nonneg_right h2 (abs_nonneg (x - y))

/-- Coordinatewise leaky-ReLU map $\sigma_{\boldsymbol{\alpha}}(x)$ (`root.tex`, Eq. (15)). -/
noncomputable def vecLeakyRelu {d : ℕ} (α : Fin d → ℝ) (x : Vec d) : Vec d :=
  WithLp.toLp 2 (fun i ↦ leakyRelu (α i) (x i))

@[simp]
theorem vecLeakyRelu_apply {d : ℕ} (α : Fin d → ℝ) (x : Vec d) (i : Fin d) :
    vecLeakyRelu α x i = leakyRelu (α i) (x i) := by
  rfl

/-- Coordinatewise ReLU map $\mathrm{ReLU}(x) = \sigma_0(x)$ (`root.tex`, Eq. (12)). -/
noncomputable def reluVec (d : ℕ) (x : Vec d) : Vec d :=
  vecLeakyRelu (fun _ ↦ 0) x

@[simp]
theorem reluVec_apply {d : ℕ} (x : Vec d) (i : Fin d) :
    reluVec d x i = Real.relu (x i) :=
  leakyRelu_zero_eq_relu (x i)

theorem isGloballyLipschitz_vecLeakyRelu {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, 0 ≤ α i) :
    IsGloballyLipschitz (vecLeakyRelu α) := by
  let L : ℝ≥0 := Finset.univ.sup fun i ↦ (max 1 (α i)).toNNReal
  refine ⟨L, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  have hsq : ‖vecLeakyRelu α x - vecLeakyRelu α y‖ ^ 2 ≤ ((L : ℝ) * ‖x - y‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [PiLp.sub_apply, vecLeakyRelu_apply, Real.norm_eq_abs]
    have hli : |leakyRelu (α i) (x i) - leakyRelu (α i) (y i)| ≤ (L : ℝ) * |x i - y i| := by
      have h1 := (lipschitzWith_leakyRelu (hα i)).dist_le_mul (x i) (y i)
      rw [Real.dist_eq, Real.dist_eq] at h1
      have h2 : ((max 1 (α i)).toNNReal : ℝ) ≤ (L : ℝ) :=
        NNReal.coe_le_coe.mpr
          (Finset.le_sup (f := fun j ↦ (max 1 (α j)).toNNReal) (Finset.mem_univ i))
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))
    calc |leakyRelu (α i) (x i) - leakyRelu (α i) (y i)| ^ 2
        ≤ ((L : ℝ) * |x i - y i|) ^ 2 := by
          have hnn : 0 ≤ (L : ℝ) * |x i - y i| :=
            mul_nonneg (NNReal.coe_nonneg L) (abs_nonneg (x i - y i))
          exact sq_le_sq' (by linarith [abs_nonneg (leakyRelu (α i) (x i) - leakyRelu (α i) (y i))])
            hli
      _ = (L : ℝ) ^ 2 * |x i - y i| ^ 2 := by ring
  have hnonneg : 0 ≤ (L : ℝ) * ‖x - y‖ :=
    mul_nonneg (NNReal.coe_nonneg L) (norm_nonneg (x - y))
  nlinarith [norm_nonneg (vecLeakyRelu α x - vecLeakyRelu α y), hnonneg]

theorem isGloballyLipschitz_reluVec (d : ℕ) :
    IsGloballyLipschitz (reluVec d) :=
  isGloballyLipschitz_vecLeakyRelu (fun _ ↦ le_rfl)

/-- Affine map $x \mapsto A x + b$ on $\mathbb{R}^d$. -/
noncomputable def affineVecMap {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (b : Vec d) (x : Vec d) :
    Vec d :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm (A.mulVec (WithLp.ofLp x)) + b

@[simp]
theorem affineVecMap_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (b x : Vec d) (i : Fin d) :
    affineVecMap A b x i = (∑ j : Fin d, A i j * x j) + b i := by
  simp [affineVecMap, Matrix.mulVec, dotProduct]

theorem isGloballyLipschitz_affineVecMap {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (b : Vec d) :
    IsGloballyLipschitz (affineVecMap A b) := by
  let L : Vec d →L[ℝ] Vec d :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.comp
      ((Matrix.toLin' A).toContinuousLinearMap.comp
        (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap)
  refine ⟨‖L‖₊, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  have heq : affineVecMap A b x - affineVecMap A b y = L (x - y) := by
    ext i
    simp [L, affineVecMap, Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
  rw [dist_eq_norm, dist_eq_norm, heq]
  exact L.le_opNorm (x - y)

/-- Linear/affine control family $\mathcal{F}_0 = \{x \mapsto A x + b\}$ (`root.tex`, Eq. (11)). -/
def linearControlFamily (d : ℕ) : ControlFamily d :=
  { f | ∃ (A : Matrix (Fin d) (Fin d) ℝ) (b : Vec d), f = affineVecMap A b }

@[simp]
theorem mem_linearControlFamily_iff {d : ℕ} {f : Vec d → Vec d} :
    f ∈ linearControlFamily d ↔
      ∃ (A : Matrix (Fin d) (Fin d) ℝ) (b : Vec d), f = affineVecMap A b := Iff.rfl

/-- Minimal control family $\mathcal{F}_1 = \mathcal{F}_0 \cup \{\mathrm{ReLU}\}$
(`root.tex`, Eq. (12)). -/
noncomputable def reluControlFamily (d : ℕ) : ControlFamily d :=
  linearControlFamily d ∪ {reluVec d}

@[simp]
theorem mem_reluControlFamily_iff {d : ℕ} {f : Vec d → Vec d} :
    f ∈ reluControlFamily d ↔ f ∈ linearControlFamily d ∨ f = reluVec d := Iff.rfl

/-- Symmetric ReLU control family $\mathcal{F}_2 = \mathcal{F}_0 \cup \{\pm \mathrm{ReLU}\}$
(`root.tex`, Eq. (12)). -/
noncomputable def symmReluControlFamily (d : ℕ) : ControlFamily d :=
  linearControlFamily d ∪ {reluVec d, -reluVec d}

@[simp]
theorem mem_symmReluControlFamily_iff {d : ℕ} {f : Vec d → Vec d} :
    f ∈ symmReluControlFamily d ↔
      f ∈ linearControlFamily d ∨ f = reluVec d ∨ f = -reluVec d := by
  unfold symmReluControlFamily
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]

theorem linearControlFamily_subset_reluControlFamily (d : ℕ) :
    linearControlFamily d ⊆ reluControlFamily d :=
  subset_union_left

theorem reluControlFamily_subset_symmReluControlFamily (d : ℕ) :
    reluControlFamily d ⊆ symmReluControlFamily d := by
  intro f hf
  rcases hf with hf0 | hfr
  · exact Or.inl hf0
  · exact Or.inr (Or.inl hfr)

theorem isLipschitz_linearControlFamily (d : ℕ) :
    (linearControlFamily d).IsLipschitz := by
  rintro f ⟨A, b, rfl⟩
  exact isGloballyLipschitz_affineVecMap A b

theorem isLipschitz_reluControlFamily (d : ℕ) :
    (reluControlFamily d).IsLipschitz := by
  rintro f (hf0 | hfr)
  · exact isLipschitz_linearControlFamily d f hf0
  · rw [mem_singleton_iff.mp hfr]
    exact isGloballyLipschitz_reluVec d

theorem isLipschitz_symmReluControlFamily (d : ℕ) :
    (symmReluControlFamily d).IsLipschitz := by
  rintro f (hf0 | hfr | hfnr)
  · exact isLipschitz_linearControlFamily d f hf0
  · rw [mem_singleton_iff.mp hfr]
    exact isGloballyLipschitz_reluVec d
  · rw [mem_singleton_iff.mp hfnr]
    obtain ⟨K, hK⟩ := isGloballyLipschitz_reluVec d
    exact ⟨K, hK.neg⟩

end Papers.arxiv_2312_12903
