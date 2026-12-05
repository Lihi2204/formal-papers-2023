module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Frachon, Erik Nilsson, Sara Zahedi,
   "Divergence-free cut finite element methods for Stokes flow", arXiv:2304.14230 (v1),
   https://arxiv.org/abs/2304.14230, DOI: https://doi.org/10.1007/s10543-024-01040-x. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_14230.PolynomialVanishing

/-!
# Standard Ghost-Penalty Stabilization Forms and Coercivity

This module formalizes the interior-edge jump operators and standard edge ghost-penalty
stabilization forms (`eqs. (30), (33), (105), (111), (140), (180)`) of Frachon, Nilsson,
and Zahedi (`arXiv:2304.14230v1`), together with bilinearity, constant annihilation, and
ghost-penalty coercivity:

1. **Edge jumps**: `edgeJumpPoly` and `edgeJumpVecPoly`, with continuity and linearity.
2. **Standard edge ghost-penalty stabilization (`Section 3`, `Section 4`, `Section 5`)**:
   * `stabA` (`s_a`, `eq. (30)`), `stabB` (`s_b`, `eq. (33)`), `stabM` (`s_m`, `eq. (105)`),
     `stabC` (`s_c`, `eq. (111)`), `stabLagrange` (`s`, `eq. (140)`), and `stabP` (`s_p`,
     `eq. (180)`), with `_def`, `@[simp]` zero, and bilinearity APIs.
   * `stabB_eq_stabP_discreteDiv`: `s_b(\mathbf{u}_h, q_h) = s_p(\mathrm{div}\,\mathbf{u}_h, q_h)`.
   * `stabP_const_right`, `stabB_const_right`, `stabLagrange_const_right`: annihilation of global
     constants (`NumericalMethods.tex:235, 243`).
   * `brokenPoly_eq_zero_on_active_of_norm_add_stabP_le_zero`: ghost-penalty coercivity
     `\|q_h\|_\Omega^2 + s_p(q_h, q_h) \le 0 \implies q_h = 0` on `\mathcal{T}_h`
     (`NumericalMethods.tex:210`).

## Main declarations

* `edgeJumpPoly`, `edgeJumpVecPoly`.
* `stabA`, `stabB`, `stabM`, `stabC`, `stabLagrange`, `stabP`.
* `stabB_eq_stabP_discreteDiv`, `brokenPoly_eq_zero_on_active_of_norm_add_stabP_le_zero`.

## Source correspondence

* `NumericalMethods.tex` (`eqs. (30), (33), (105), (111), (140), (180)`):
  `stabA`, `stabB`, `stabM`, `stabC`, `stabLagrange`, `stabP`.
* `NumericalMethods.tex` (`\label{thm:divfree}` proof, lines `201-210`):
  `stabB_eq_stabP_discreteDiv`, `brokenPoly_eq_zero_on_active_of_norm_add_stabP_le_zero`.
-/

public section

namespace Papers.arxiv_2304_14230

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

/-! ### 1. Interior-Edge Jump Operators -/

/-- Jump `\llbracket D_{\mathbf{n}_F}^j q_h \rrbracket` of a piecewise scalar polynomial across
an interior edge `F = e`. -/
noncomputable def edgeJumpPoly (e : MeshEdge2D)
    (q : Affine.Triangle ℝ Vec2 → MvPolynomial (Fin 2) ℝ) (j : ℕ) (x : Vec2) : ℝ :=
  evalPoly2 (polyIterDirDeriv e.normal j (q e.posElem)) x -
    evalPoly2 (polyIterDirDeriv e.normal j (q e.negElem)) x

/-- Componentwise jump `\llbracket D_{\mathbf{n}_F}^j \mathbf{v}_h \rrbracket` of a piecewise
vector polynomial across an interior edge `F = e`. -/
noncomputable def edgeJumpVecPoly (e : MeshEdge2D)
    (v : Affine.Triangle ℝ Vec2 → Fin 2 → MvPolynomial (Fin 2) ℝ) (j : ℕ) (x : Vec2) : Vec2 :=
  WithLp.toLp 2 (fun i ↦ edgeJumpPoly e (fun T ↦ v T i) j x)

lemma edgeJumpPoly_apply (e : MeshEdge2D)
    (q : Affine.Triangle ℝ Vec2 → MvPolynomial (Fin 2) ℝ) (j : ℕ) (x : Vec2) :
    edgeJumpPoly e q j x =
      evalPoly2 (polyIterDirDeriv e.normal j (q e.posElem)) x -
        evalPoly2 (polyIterDirDeriv e.normal j (q e.negElem)) x := by
  rw [edgeJumpPoly]

lemma edgeJumpVecPoly_apply (e : MeshEdge2D)
    (v : Affine.Triangle ℝ Vec2 → Fin 2 → MvPolynomial (Fin 2) ℝ) (j : ℕ) (x : Vec2)
    (i : Fin 2) :
    edgeJumpVecPoly e v j x i = edgeJumpPoly e (fun T ↦ v T i) j x := by
  rw [edgeJumpVecPoly]

lemma edgeJumpPoly_continuous (e : MeshEdge2D)
    (q : Affine.Triangle ℝ Vec2 → MvPolynomial (Fin 2) ℝ) (j : ℕ) :
    Continuous (edgeJumpPoly e q j) :=
  (evalPoly2_continuous _).sub (evalPoly2_continuous _)

@[simp] lemma edgeJumpPoly_zero (e : MeshEdge2D) (j : ℕ) (x : Vec2) :
    edgeJumpPoly e 0 j x = 0 := by
  simp [edgeJumpPoly]

@[simp] lemma edgeJumpPoly_zero_fun (e : MeshEdge2D) (j : ℕ) :
    edgeJumpPoly e (0 : Affine.Triangle ℝ Vec2 → MvPolynomial (Fin 2) ℝ) j = 0 := by
  ext x; exact edgeJumpPoly_zero e j x

@[simp] lemma edgeJumpPoly_fun_zero (e : MeshEdge2D) (j : ℕ) :
    edgeJumpPoly e (fun _ ↦ (0 : MvPolynomial (Fin 2) ℝ)) j = 0 := by
  ext x; simp [edgeJumpPoly]

lemma edgeJumpPoly_neg (e : MeshEdge2D)
    (q : Affine.Triangle ℝ Vec2 → MvPolynomial (Fin 2) ℝ) (j : ℕ) (x : Vec2) :
    edgeJumpPoly e (fun T ↦ -q T) j x = -edgeJumpPoly e q j x := by
  simp only [edgeJumpPoly, map_neg, evalPoly2_neg]
  ring

lemma edgeJumpPoly_add (e : MeshEdge2D)
    (q₁ q₂ : Affine.Triangle ℝ Vec2 → MvPolynomial (Fin 2) ℝ) (j : ℕ) (x : Vec2) :
    edgeJumpPoly e (fun T ↦ q₁ T + q₂ T) j x =
      edgeJumpPoly e q₁ j x + edgeJumpPoly e q₂ j x := by
  simp only [edgeJumpPoly, map_add, evalPoly2_add]
  ring

lemma edgeJumpPoly_add_fun (e : MeshEdge2D)
    (q₁ q₂ : Affine.Triangle ℝ Vec2 → MvPolynomial (Fin 2) ℝ) (j : ℕ) :
    edgeJumpPoly e (q₁ + q₂) j =
      fun x ↦ edgeJumpPoly e q₁ j x + edgeJumpPoly e q₂ j x := by
  ext x; exact edgeJumpPoly_add e q₁ q₂ j x

lemma edgeJumpPoly_sub (e : MeshEdge2D)
    (q₁ q₂ : Affine.Triangle ℝ Vec2 → MvPolynomial (Fin 2) ℝ) (j : ℕ) (x : Vec2) :
    edgeJumpPoly e (fun T ↦ q₁ T - q₂ T) j x =
      edgeJumpPoly e q₁ j x - edgeJumpPoly e q₂ j x := by
  simp only [edgeJumpPoly, map_sub, evalPoly2_sub]
  ring

lemma edgeJumpPoly_smul (e : MeshEdge2D) (c : ℝ)
    (q : Affine.Triangle ℝ Vec2 → MvPolynomial (Fin 2) ℝ) (j : ℕ) (x : Vec2) :
    edgeJumpPoly e (fun T ↦ c • q T) j x = c * edgeJumpPoly e q j x := by
  simp only [edgeJumpPoly, map_smul, evalPoly2_smul]
  ring

lemma edgeJumpPoly_smul_fun (e : MeshEdge2D) (c : ℝ)
    (q : Affine.Triangle ℝ Vec2 → MvPolynomial (Fin 2) ℝ) (j : ℕ) :
    edgeJumpPoly e (c • q) j = fun x ↦ c * edgeJumpPoly e q j x := by
  ext x; exact edgeJumpPoly_smul e c q j x

/-! ### 2. Standard Edge Ghost-Penalty Stabilization Forms -/

/-- Velocity ghost-penalty form `s_a(\mathbf{u}_h, \mathbf{v}_h)` (`eq. (30)`, `\label{eq:stab-u}`):
`s_a(\mathbf{u}_h, \mathbf{v}_h) := \sum_{F \in \mathcal{F}_h} \sum_{j=0}^{k+1} \tau_a
h^{2j+\gamma_a} (\llbracket D_{\mathbf{n}_F}^j \mathbf{u}_h \rrbracket,
\llbracket D_{\mathbf{n}_F}^j \mathbf{v}_h \rrbracket)_F`. -/
noncomputable def stabA (M : CutMesh2D) (h tauA : ℝ) (gammaA : ℤ)
    {k : ℕ} {fam : HDivFamily} (u v : VelocitySpace M k fam) : ℝ :=
  ∑ e ∈ M.ghostEdges, ∑ j ∈ Finset.range (k + 2),
    tauA * h ^ ((2 * (j : ℤ) + gammaA) : ℤ) *
      ∑ i : Fin 2, edgeInner e
        (edgeJumpPoly e (fun T ↦ u.1 T i) j)
        (edgeJumpPoly e (fun T ↦ v.1 T i) j)

/-- Mixed velocity-pressure ghost-penalty form `s_b(\mathbf{u}_h, q_h)` (`eq. (33)`,
`\label{eq:stab-b}`):
`s_b(\mathbf{u}_h, q_h) := \sum_{F \in \mathcal{F}_h} \sum_{j=0}^{\hat{k}} \tau_b h^{2j+1}
(\llbracket D^j(\mathrm{div}\,\mathbf{u}_h) \rrbracket, \llbracket D^j q_h \rrbracket)_F`. -/
noncomputable def stabB (M : CutMesh2D) (h tauB : ℝ)
    {k : ℕ} {fam : HDivFamily} (u : VelocitySpace M k fam)
    {deg : ℕ} (q : BrokenPolySpace M deg) : ℝ :=
  ∑ e ∈ M.ghostEdges, ∑ j ∈ Finset.range (deg + 1),
    tauB * h ^ (2 * j + 1) *
      edgeInner e
        (edgeJumpPoly e (discreteDiv u).1 j)
        (edgeJumpPoly e q.1 j)

/-- Vorticity ghost-penalty form `s_m(\omega_h, \phi_h)` (`eq. (105)`, `\label{eq:stab-w}`):
`s_m(\omega_h, \phi_h) := \sum_{F \in \mathcal{F}_h} \sum_{j=1}^k \tau_m h^{2j+1}
(\llbracket D_{\mathbf{n}_F}^j \omega_h \rrbracket,
\llbracket D_{\mathbf{n}_F}^j \phi_h \rrbracket)_F`. -/
noncomputable def stabM (M : CutMesh2D) (h tauM : ℝ) {k : ℕ}
    (w phi : VorticitySpace M k) : ℝ :=
  ∑ e ∈ M.ghostEdges, ∑ j ∈ Finset.Icc 1 k,
    tauM * h ^ (2 * j + 1) *
      edgeInner e
        (edgeJumpPoly e w.1 j)
        (edgeJumpPoly e phi.1 j)

/-- Mixed vorticity-velocity ghost-penalty form `s_c(\phi_h, \mathbf{u}_h)` (`eq. (111)`,
`\label{eq:stab-m}`):
`s_c(\phi_h, \mathbf{u}_h) := \sum_{F \in \mathcal{F}_h} \sum_{j=0}^k \tau_c h^{2j+1}
(\llbracket D_{\mathbf{n}_F}^j(\mathrm{curl}\,\phi_h) \rrbracket,
\llbracket D_{\mathbf{n}_F}^j \mathbf{u}_h \rrbracket)_F`. -/
noncomputable def stabC (M : CutMesh2D) (h tauC : ℝ) {k : ℕ} {fam : HDivFamily}
    (phi : VorticitySpace M k) (u : VelocitySpace M k fam) : ℝ :=
  ∑ e ∈ M.ghostEdges, ∑ j ∈ Finset.range (k + 1),
    tauC * h ^ (2 * j + 1) *
      ∑ i : Fin 2, edgeInner e
        (edgeJumpPoly e (fun T ↦ (discreteCurl (fam := fam) phi).1 T i) j)
        (edgeJumpPoly e (fun T ↦ u.1 T i) j)

/-- Boundary Lagrange-multiplier ghost-penalty form `s(\xi_h, \chi_h)` (`eq. (140)`,
`\label{eq:stablag}`):
`s(\xi_h, \chi_h) := \sum_{F \in \mathcal{F}_{h,\partial\Omega}} \sum_{j=0}^{\tilde{k}}
\tau_\xi h^{2j} (\llbracket D_{\mathbf{n}_F}^j \xi_h \rrbracket,
\llbracket D_{\mathbf{n}_F}^j \chi_h \rrbracket)_F`. -/
noncomputable def stabLagrange (M : CutMesh2D) (h tauXi : ℝ) {tildeK : ℕ}
    (xi chi : BoundaryLagrangeSpace M tildeK) : ℝ :=
  ∑ e ∈ M.bdryGhostEdges, ∑ j ∈ Finset.range (tildeK + 1),
    tauXi * h ^ (2 * j) *
      edgeInner e
        (edgeJumpPoly e xi.1 j)
        (edgeJumpPoly e chi.1 j)

/-- Standard pressure ghost-penalty form `s_p(p_h, q_h)` (`eq. (180)`, `\label{eq:stab-p}`):
`s_p(p_h, q_h) := \sum_{F \in \mathcal{F}_h} \sum_{j=0}^{\hat{k}} \tau_b h^{2j+1}
(\llbracket D^j p_h \rrbracket, \llbracket D^j q_h \rrbracket)_F`. -/
noncomputable def stabP (M : CutMesh2D) (h tauB : ℝ) {deg : ℕ}
    (p q : BrokenPolySpace M deg) : ℝ :=
  ∑ e ∈ M.ghostEdges, ∑ j ∈ Finset.range (deg + 1),
    tauB * h ^ (2 * j + 1) *
      edgeInner e
        (edgeJumpPoly e p.1 j)
        (edgeJumpPoly e q.1 j)

lemma stabA_def (M : CutMesh2D) (h tauA : ℝ) (gammaA : ℤ) {k : ℕ} {fam : HDivFamily}
    (u v : VelocitySpace M k fam) :
    stabA M h tauA gammaA u v =
      ∑ e ∈ M.ghostEdges, ∑ j ∈ Finset.range (k + 2),
        tauA * h ^ ((2 * (j : ℤ) + gammaA) : ℤ) *
          ∑ i : Fin 2, edgeInner e
            (edgeJumpPoly e (fun T ↦ u.1 T i) j)
            (edgeJumpPoly e (fun T ↦ v.1 T i) j) := by
  rw [stabA]

lemma stabB_def (M : CutMesh2D) (h tauB : ℝ) {k : ℕ} {fam : HDivFamily}
    (u : VelocitySpace M k fam) {deg : ℕ} (q : BrokenPolySpace M deg) :
    stabB M h tauB u q =
      ∑ e ∈ M.ghostEdges, ∑ j ∈ Finset.range (deg + 1),
        tauB * h ^ (2 * j + 1) *
          edgeInner e (edgeJumpPoly e (discreteDiv u).1 j) (edgeJumpPoly e q.1 j) := by
  rw [stabB]

lemma stabM_def (M : CutMesh2D) (h tauM : ℝ) {k : ℕ} (w phi : VorticitySpace M k) :
    stabM M h tauM w phi =
      ∑ e ∈ M.ghostEdges, ∑ j ∈ Finset.Icc 1 k,
        tauM * h ^ (2 * j + 1) *
          edgeInner e (edgeJumpPoly e w.1 j) (edgeJumpPoly e phi.1 j) := by
  rw [stabM]

lemma stabC_def (M : CutMesh2D) (h tauC : ℝ) {k : ℕ} {fam : HDivFamily}
    (phi : VorticitySpace M k) (u : VelocitySpace M k fam) :
    stabC M h tauC phi u =
      ∑ e ∈ M.ghostEdges, ∑ j ∈ Finset.range (k + 1),
        tauC * h ^ (2 * j + 1) *
          ∑ i : Fin 2, edgeInner e
            (edgeJumpPoly e (fun T ↦ (discreteCurl (fam := fam) phi).1 T i) j)
            (edgeJumpPoly e (fun T ↦ u.1 T i) j) := by
  rw [stabC]

lemma stabLagrange_def (M : CutMesh2D) (h tauXi : ℝ) {tildeK : ℕ}
    (xi chi : BoundaryLagrangeSpace M tildeK) :
    stabLagrange M h tauXi xi chi =
      ∑ e ∈ M.bdryGhostEdges, ∑ j ∈ Finset.range (tildeK + 1),
        tauXi * h ^ (2 * j) *
          edgeInner e (edgeJumpPoly e xi.1 j) (edgeJumpPoly e chi.1 j) := by
  rw [stabLagrange]

lemma stabP_def (M : CutMesh2D) (h tauB : ℝ) {deg : ℕ} (p q : BrokenPolySpace M deg) :
    stabP M h tauB p q =
      ∑ e ∈ M.ghostEdges, ∑ j ∈ Finset.range (deg + 1),
        tauB * h ^ (2 * j + 1) *
          edgeInner e (edgeJumpPoly e p.1 j) (edgeJumpPoly e q.1 j) := by
  rw [stabP]

lemma stabA_symm (M : CutMesh2D) (h tauA : ℝ) (gammaA : ℤ) {k : ℕ} {fam : HDivFamily}
    (u v : VelocitySpace M k fam) :
    stabA M h tauA gammaA u v = stabA M h tauA gammaA v u := by
  rw [stabA_def, stabA_def]
  refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ edgeInner_symm e _ _

lemma stabM_symm (M : CutMesh2D) (h tauM : ℝ) {k : ℕ} (w phi : VorticitySpace M k) :
    stabM M h tauM w phi = stabM M h tauM phi w := by
  rw [stabM_def, stabM_def]
  refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [edgeInner_symm]

lemma stabLagrange_symm (M : CutMesh2D) (h tauXi : ℝ) {tildeK : ℕ}
    (xi chi : BoundaryLagrangeSpace M tildeK) :
    stabLagrange M h tauXi xi chi = stabLagrange M h tauXi chi xi := by
  rw [stabLagrange_def, stabLagrange_def]
  refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [edgeInner_symm]

lemma stabP_symm (M : CutMesh2D) (h tauB : ℝ) {deg : ℕ} (p q : BrokenPolySpace M deg) :
    stabP M h tauB p q = stabP M h tauB q p := by
  rw [stabP_def, stabP_def]
  refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [edgeInner_symm]

@[simp] lemma stabA_zero_left (M : CutMesh2D) (h tauA : ℝ) (gammaA : ℤ)
    {k : ℕ} {fam : HDivFamily} (v : VelocitySpace M k fam) :
    stabA M h tauA gammaA 0 v = 0 := by
  rw [stabA_def]
  simp [edgeJumpPoly_fun_zero]

@[simp] lemma stabA_zero_right (M : CutMesh2D) (h tauA : ℝ) (gammaA : ℤ)
    {k : ℕ} {fam : HDivFamily} (u : VelocitySpace M k fam) :
    stabA M h tauA gammaA u 0 = 0 := by
  rw [stabA_symm, stabA_zero_left]

@[simp] lemma stabB_zero_left (M : CutMesh2D) (h tauB : ℝ) {k : ℕ} {fam : HDivFamily}
    {deg : ℕ} (q : BrokenPolySpace M deg) :
    stabB M h tauB (0 : VelocitySpace M k fam) q = 0 := by
  rw [stabB_def]
  simp [edgeJumpPoly_zero_fun]

@[simp] lemma stabB_zero_right (M : CutMesh2D) (h tauB : ℝ) {k : ℕ} {fam : HDivFamily}
    (u : VelocitySpace M k fam) {deg : ℕ} :
    stabB M h tauB u (0 : BrokenPolySpace M deg) = 0 := by
  rw [stabB_def]
  simp [edgeJumpPoly_zero_fun]

@[simp] lemma stabM_zero_left (M : CutMesh2D) (h tauM : ℝ) {k : ℕ}
    (phi : VorticitySpace M k) :
    stabM M h tauM 0 phi = 0 := by
  rw [stabM_def]
  simp [edgeJumpPoly_zero_fun]

@[simp] lemma stabM_zero_right (M : CutMesh2D) (h tauM : ℝ) {k : ℕ}
    (w : VorticitySpace M k) :
    stabM M h tauM w 0 = 0 := by
  rw [stabM_symm, stabM_zero_left]

@[simp] lemma stabC_zero_left (M : CutMesh2D) (h tauC : ℝ) {k : ℕ} {fam : HDivFamily}
    (u : VelocitySpace M k fam) :
    stabC M h tauC 0 u = 0 := by
  rw [stabC_def]
  simp [edgeJumpPoly_fun_zero]

@[simp] lemma stabC_zero_right (M : CutMesh2D) (h tauC : ℝ) {k : ℕ} {fam : HDivFamily}
    (phi : VorticitySpace M k) :
    stabC M h tauC phi (0 : VelocitySpace M k fam) = 0 := by
  rw [stabC_def]
  simp [edgeJumpPoly_fun_zero]

@[simp] lemma stabLagrange_zero_left (M : CutMesh2D) (h tauXi : ℝ) {tildeK : ℕ}
    (chi : BoundaryLagrangeSpace M tildeK) :
    stabLagrange M h tauXi 0 chi = 0 := by
  rw [stabLagrange_def]
  simp [edgeJumpPoly_zero_fun]

@[simp] lemma stabLagrange_zero_right (M : CutMesh2D) (h tauXi : ℝ) {tildeK : ℕ}
    (xi : BoundaryLagrangeSpace M tildeK) :
    stabLagrange M h tauXi xi 0 = 0 := by
  rw [stabLagrange_symm, stabLagrange_zero_left]

@[simp] lemma stabP_zero_left (M : CutMesh2D) (h tauB : ℝ) {deg : ℕ}
    (q : BrokenPolySpace M deg) :
    stabP M h tauB 0 q = 0 := by
  rw [stabP_def]
  simp [edgeJumpPoly_zero_fun]

@[simp] lemma stabP_zero_right (M : CutMesh2D) (h tauB : ℝ) {deg : ℕ}
    (p : BrokenPolySpace M deg) :
    stabP M h tauB p 0 = 0 := by
  rw [stabP_symm, stabP_zero_left]

private lemma stab_add_left (s : Finset MeshEdge2D) (t : Finset ℕ) (w : ℕ → ℝ)
    (a₁ a₂ b : Affine.Triangle ℝ Vec2 → MvPolynomial (Fin 2) ℝ) :
    (∑ e ∈ s, ∑ j ∈ t, w j *
      edgeInner e (edgeJumpPoly e (a₁ + a₂) j) (edgeJumpPoly e b j)) =
      (∑ e ∈ s, ∑ j ∈ t, w j * edgeInner e (edgeJumpPoly e a₁ j) (edgeJumpPoly e b j)) +
        ∑ e ∈ s, ∑ j ∈ t, w j * edgeInner e (edgeJumpPoly e a₂ j) (edgeJumpPoly e b j) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [edgeJumpPoly_add_fun, edgeInner_add_left e
    (edgeJumpPoly_continuous _ _ _) (edgeJumpPoly_continuous _ _ _) (edgeJumpPoly_continuous _ _ _)]
  ring

private lemma stab_swap_args (s : Finset MeshEdge2D) (t : Finset ℕ) (w : ℕ → ℝ)
    (a b : MeshEdge2D → ℕ → Vec2 → ℝ) :
    (∑ e ∈ s, ∑ j ∈ t, w j * edgeInner e (a e j) (b e j)) =
      ∑ e ∈ s, ∑ j ∈ t, w j * edgeInner e (b e j) (a e j) :=
  Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [edgeInner_symm]

private lemma stab_add_right (s : Finset MeshEdge2D) (t : Finset ℕ) (w : ℕ → ℝ)
    (a b₁ b₂ : Affine.Triangle ℝ Vec2 → MvPolynomial (Fin 2) ℝ) :
    (∑ e ∈ s, ∑ j ∈ t, w j *
      edgeInner e (edgeJumpPoly e a j) (edgeJumpPoly e (b₁ + b₂) j)) =
      (∑ e ∈ s, ∑ j ∈ t, w j * edgeInner e (edgeJumpPoly e a j) (edgeJumpPoly e b₁ j)) +
        ∑ e ∈ s, ∑ j ∈ t, w j * edgeInner e (edgeJumpPoly e a j) (edgeJumpPoly e b₂ j) := by
  rw [stab_swap_args s t w (fun e j ↦ edgeJumpPoly e a j) (fun e j ↦ edgeJumpPoly e (b₁ + b₂) j),
    stab_swap_args s t w (fun e j ↦ edgeJumpPoly e a j) (fun e j ↦ edgeJumpPoly e b₁ j),
    stab_swap_args s t w (fun e j ↦ edgeJumpPoly e a j) (fun e j ↦ edgeJumpPoly e b₂ j)]
  exact stab_add_left s t w b₁ b₂ a

private lemma stab_smul_left (s : Finset MeshEdge2D) (t : Finset ℕ) (w : ℕ → ℝ) (c : ℝ)
    (a b : Affine.Triangle ℝ Vec2 → MvPolynomial (Fin 2) ℝ) :
    (∑ e ∈ s, ∑ j ∈ t, w j *
      edgeInner e (edgeJumpPoly e (c • a) j) (edgeJumpPoly e b j)) =
      c * ∑ e ∈ s, ∑ j ∈ t, w j * edgeInner e (edgeJumpPoly e a j) (edgeJumpPoly e b j) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [edgeJumpPoly_smul_fun, edgeInner_smul_left]
  ring

private lemma stab_smul_right (s : Finset MeshEdge2D) (t : Finset ℕ) (w : ℕ → ℝ) (c : ℝ)
    (a b : Affine.Triangle ℝ Vec2 → MvPolynomial (Fin 2) ℝ) :
    (∑ e ∈ s, ∑ j ∈ t, w j *
      edgeInner e (edgeJumpPoly e a j) (edgeJumpPoly e (c • b) j)) =
      c * ∑ e ∈ s, ∑ j ∈ t, w j * edgeInner e (edgeJumpPoly e a j) (edgeJumpPoly e b j) := by
  rw [stab_swap_args s t w (fun e j ↦ edgeJumpPoly e a j) (fun e j ↦ edgeJumpPoly e (c • b) j),
    stab_swap_args s t w (fun e j ↦ edgeJumpPoly e a j) (fun e j ↦ edgeJumpPoly e b j)]
  exact stab_smul_left s t w c b a

private lemma stab_fin2_swap_args (s : Finset MeshEdge2D) (t : Finset ℕ) (w : ℕ → ℝ)
    (a b : MeshEdge2D → ℕ → Fin 2 → Vec2 → ℝ) :
    (∑ e ∈ s, ∑ j ∈ t, w j * ∑ i : Fin 2, edgeInner e (a e j i) (b e j i)) =
      ∑ e ∈ s, ∑ j ∈ t, w j * ∑ i : Fin 2, edgeInner e (b e j i) (a e j i) :=
  Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ edgeInner_symm e _ _

private lemma stab_fin2_add_left (s : Finset MeshEdge2D) (t : Finset ℕ) (w : ℕ → ℝ)
    (a₁ a₂ b : MeshEdge2D → ℕ → Fin 2 → Vec2 → ℝ)
    (hc : ∀ e ∈ s, ∀ j ∈ t, ∀ i : Fin 2,
      Continuous (a₁ e j i) ∧ Continuous (a₂ e j i) ∧ Continuous (b e j i)) :
    (∑ e ∈ s, ∑ j ∈ t, w j * ∑ i : Fin 2, edgeInner e (fun x ↦ a₁ e j i x + a₂ e j i x) (b e j i)) =
      (∑ e ∈ s, ∑ j ∈ t, w j * ∑ i : Fin 2, edgeInner e (a₁ e j i) (b e j i)) +
        ∑ e ∈ s, ∑ j ∈ t, w j * ∑ i : Fin 2, edgeInner e (a₂ e j i) (b e j i) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  obtain ⟨h1, h2, h3⟩ := hc e he j hj i
  exact edgeInner_add_left e h1 h2 h3

private lemma stab_fin2_add_right (s : Finset MeshEdge2D) (t : Finset ℕ) (w : ℕ → ℝ)
    (a b₁ b₂ : MeshEdge2D → ℕ → Fin 2 → Vec2 → ℝ)
    (hc : ∀ e ∈ s, ∀ j ∈ t, ∀ i : Fin 2,
      Continuous (a e j i) ∧ Continuous (b₁ e j i) ∧ Continuous (b₂ e j i)) :
    (∑ e ∈ s, ∑ j ∈ t, w j *
      ∑ i : Fin 2, edgeInner e (a e j i) (fun x ↦ b₁ e j i x + b₂ e j i x)) =
      (∑ e ∈ s, ∑ j ∈ t, w j * ∑ i : Fin 2, edgeInner e (a e j i) (b₁ e j i)) +
        ∑ e ∈ s, ∑ j ∈ t, w j * ∑ i : Fin 2, edgeInner e (a e j i) (b₂ e j i) := by
  rw [stab_fin2_swap_args s t w a (fun e j i x ↦ b₁ e j i x + b₂ e j i x),
    stab_fin2_swap_args s t w a b₁, stab_fin2_swap_args s t w a b₂]
  exact stab_fin2_add_left s t w b₁ b₂ a fun e he j hj i ↦
    let ⟨ha, hb1, hb2⟩ := hc e he j hj i
    ⟨hb1, hb2, ha⟩

lemma stabA_add_left (M : CutMesh2D) (h tauA : ℝ) (gammaA : ℤ) {k : ℕ} {fam : HDivFamily}
    (u₁ u₂ v : VelocitySpace M k fam) :
    stabA M h tauA gammaA (u₁ + u₂) v =
      stabA M h tauA gammaA u₁ v + stabA M h tauA gammaA u₂ v := by
  rw [stabA_def, stabA_def, stabA_def]
  have hsum : (∑ e ∈ M.ghostEdges, ∑ j ∈ Finset.range (k + 2),
      tauA * h ^ ((2 * (j : ℤ) + gammaA) : ℤ) *
        ∑ i : Fin 2, edgeInner e (edgeJumpPoly e (fun T ↦ (u₁ + u₂).1 T i) j)
          (edgeJumpPoly e (fun T ↦ v.1 T i) j)) =
      ∑ e ∈ M.ghostEdges, ∑ j ∈ Finset.range (k + 2),
        tauA * h ^ ((2 * (j : ℤ) + gammaA) : ℤ) *
          ∑ i : Fin 2, edgeInner e
            (fun x ↦ edgeJumpPoly e (fun T ↦ u₁.1 T i) j x +
              edgeJumpPoly e (fun T ↦ u₂.1 T i) j x)
            (edgeJumpPoly e (fun T ↦ v.1 T i) j) := by
    refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hjump : edgeJumpPoly e (fun T ↦ (u₁ + u₂).1 T i) j =
        fun x ↦ edgeJumpPoly e (fun T ↦ u₁.1 T i) j x +
          edgeJumpPoly e (fun T ↦ u₂.1 T i) j x := by
      ext x; simp only [velocitySpace_add_apply, Pi.add_apply]; rw [edgeJumpPoly_add]
    rw [hjump]
  rw [hsum]
  exact stab_fin2_add_left M.ghostEdges (Finset.range (k + 2))
    (fun j ↦ tauA * h ^ ((2 * (j : ℤ) + gammaA) : ℤ)) _ _ _
    fun _ _ _ _ _ ↦ ⟨edgeJumpPoly_continuous _ _ _, edgeJumpPoly_continuous _ _ _,
      edgeJumpPoly_continuous _ _ _⟩

lemma stabA_add_right (M : CutMesh2D) (h tauA : ℝ) (gammaA : ℤ) {k : ℕ} {fam : HDivFamily}
    (u v₁ v₂ : VelocitySpace M k fam) :
    stabA M h tauA gammaA u (v₁ + v₂) =
      stabA M h tauA gammaA u v₁ + stabA M h tauA gammaA u v₂ := by
  rw [stabA_symm, stabA_add_left, stabA_symm M h tauA gammaA v₁ u,
    stabA_symm M h tauA gammaA v₂ u]

lemma stabA_smul_left (M : CutMesh2D) (h tauA : ℝ) (gammaA : ℤ) (c : ℝ)
    {k : ℕ} {fam : HDivFamily} (u v : VelocitySpace M k fam) :
    stabA M h tauA gammaA (c • u) v = c * stabA M h tauA gammaA u v := by
  rw [stabA_def, stabA_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsum : (∑ i : Fin 2, edgeInner e
      (edgeJumpPoly e (fun T ↦ (c • u).1 T i) j) (edgeJumpPoly e (fun T ↦ v.1 T i) j)) =
      c * ∑ i : Fin 2, edgeInner e
        (edgeJumpPoly e (fun T ↦ u.1 T i) j) (edgeJumpPoly e (fun T ↦ v.1 T i) j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hjump : edgeJumpPoly e (fun T ↦ (c • u).1 T i) j =
        fun x ↦ c * edgeJumpPoly e (fun T ↦ u.1 T i) j x := by
      ext x
      simp only [velocitySpace_smul_apply, Pi.smul_apply]
      rw [edgeJumpPoly_smul]
    rw [hjump, edgeInner_smul_left]
  rw [hsum]; ring

lemma stabA_smul_right (M : CutMesh2D) (h tauA : ℝ) (gammaA : ℤ) (c : ℝ)
    {k : ℕ} {fam : HDivFamily} (u v : VelocitySpace M k fam) :
    stabA M h tauA gammaA u (c • v) = c * stabA M h tauA gammaA u v := by
  rw [stabA_symm, stabA_smul_left, stabA_symm]

lemma stabB_add_left (M : CutMesh2D) (h tauB : ℝ) {k : ℕ} {fam : HDivFamily}
    (u₁ u₂ : VelocitySpace M k fam) {deg : ℕ} (q : BrokenPolySpace M deg) :
    stabB M h tauB (u₁ + u₂) q = stabB M h tauB u₁ q + stabB M h tauB u₂ q := by
  rw [stabB_def, stabB_def, stabB_def, map_add, Submodule.coe_add]
  exact stab_add_left M.ghostEdges (Finset.range (deg + 1)) (fun j ↦ tauB * h ^ (2 * j + 1)) _ _ _

lemma stabB_add_right (M : CutMesh2D) (h tauB : ℝ) {k : ℕ} {fam : HDivFamily}
    (u : VelocitySpace M k fam) {deg : ℕ} (q₁ q₂ : BrokenPolySpace M deg) :
    stabB M h tauB u (q₁ + q₂) = stabB M h tauB u q₁ + stabB M h tauB u q₂ := by
  rw [stabB_def, stabB_def, stabB_def, Submodule.coe_add]
  exact stab_add_right M.ghostEdges (Finset.range (deg + 1)) (fun j ↦ tauB * h ^ (2 * j + 1)) _ _ _

lemma stabB_smul_left (M : CutMesh2D) (h tauB : ℝ) (c : ℝ) {k : ℕ} {fam : HDivFamily}
    (u : VelocitySpace M k fam) {deg : ℕ} (q : BrokenPolySpace M deg) :
    stabB M h tauB (c • u) q = c * stabB M h tauB u q := by
  rw [stabB_def, stabB_def, map_smul, SetLike.val_smul]
  exact stab_smul_left M.ghostEdges (Finset.range (deg + 1)) (fun j ↦ tauB * h ^ (2 * j + 1)) c _ _

lemma stabB_smul_right (M : CutMesh2D) (h tauB : ℝ) (c : ℝ) {k : ℕ} {fam : HDivFamily}
    (u : VelocitySpace M k fam) {deg : ℕ} (q : BrokenPolySpace M deg) :
    stabB M h tauB u (c • q) = c * stabB M h tauB u q := by
  rw [stabB_def, stabB_def, SetLike.val_smul]
  exact stab_smul_right M.ghostEdges (Finset.range (deg + 1)) (fun j ↦ tauB * h ^ (2 * j + 1)) c _ _

lemma stabM_add_left (M : CutMesh2D) (h tauM : ℝ) {k : ℕ}
    (w₁ w₂ phi : VorticitySpace M k) :
    stabM M h tauM (w₁ + w₂) phi = stabM M h tauM w₁ phi + stabM M h tauM w₂ phi := by
  rw [stabM_def, stabM_def, stabM_def, Submodule.coe_add]
  exact stab_add_left M.ghostEdges (Finset.Icc 1 k) (fun j ↦ tauM * h ^ (2 * j + 1)) _ _ _

lemma stabM_add_right (M : CutMesh2D) (h tauM : ℝ) {k : ℕ}
    (w phi₁ phi₂ : VorticitySpace M k) :
    stabM M h tauM w (phi₁ + phi₂) = stabM M h tauM w phi₁ + stabM M h tauM w phi₂ := by
  rw [stabM_symm, stabM_add_left, stabM_symm M h tauM phi₁ w, stabM_symm M h tauM phi₂ w]

lemma stabM_smul_left (M : CutMesh2D) (h tauM c : ℝ) {k : ℕ}
    (w phi : VorticitySpace M k) :
    stabM M h tauM (c • w) phi = c * stabM M h tauM w phi := by
  rw [stabM_def, stabM_def, SetLike.val_smul]
  exact stab_smul_left M.ghostEdges (Finset.Icc 1 k) (fun j ↦ tauM * h ^ (2 * j + 1)) c _ _

lemma stabM_smul_right (M : CutMesh2D) (h tauM c : ℝ) {k : ℕ}
    (w phi : VorticitySpace M k) :
    stabM M h tauM w (c • phi) = c * stabM M h tauM w phi := by
  rw [stabM_symm, stabM_smul_left, stabM_symm]

lemma stabC_add_left (M : CutMesh2D) (h tauC : ℝ) {k : ℕ} {fam : HDivFamily}
    (phi₁ phi₂ : VorticitySpace M k) (u : VelocitySpace M k fam) :
    stabC M h tauC (phi₁ + phi₂) u = stabC M h tauC phi₁ u + stabC M h tauC phi₂ u := by
  rw [stabC_def, stabC_def, stabC_def]
  have hsum : (∑ e ∈ M.ghostEdges, ∑ j ∈ Finset.range (k + 1), tauC * h ^ (2 * j + 1) *
      ∑ i : Fin 2, edgeInner e
        (edgeJumpPoly e (fun T ↦ (discreteCurl (fam := fam) (phi₁ + phi₂)).1 T i) j)
        (edgeJumpPoly e (fun T ↦ u.1 T i) j)) =
      ∑ e ∈ M.ghostEdges, ∑ j ∈ Finset.range (k + 1), tauC * h ^ (2 * j + 1) *
        ∑ i : Fin 2, edgeInner e
          (fun x ↦ edgeJumpPoly e (fun T ↦ (discreteCurl (fam := fam) phi₁).1 T i) j x +
            edgeJumpPoly e (fun T ↦ (discreteCurl (fam := fam) phi₂).1 T i) j x)
          (edgeJumpPoly e (fun T ↦ u.1 T i) j) := by
    refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hjump : edgeJumpPoly e (fun T ↦ (discreteCurl (fam := fam) (phi₁ + phi₂)).1 T i) j =
        fun x ↦ edgeJumpPoly e (fun T ↦ (discreteCurl (fam := fam) phi₁).1 T i) j x +
          edgeJumpPoly e (fun T ↦ (discreteCurl (fam := fam) phi₂).1 T i) j x := by
      ext x; simp only [map_add, velocitySpace_add_apply, Pi.add_apply]; rw [edgeJumpPoly_add]
    rw [hjump]
  rw [hsum]
  exact stab_fin2_add_left M.ghostEdges (Finset.range (k + 1)) (fun j ↦ tauC * h ^ (2 * j + 1))
    _ _ _ fun _ _ _ _ _ ↦ ⟨edgeJumpPoly_continuous _ _ _, edgeJumpPoly_continuous _ _ _,
      edgeJumpPoly_continuous _ _ _⟩

lemma stabC_add_right (M : CutMesh2D) (h tauC : ℝ) {k : ℕ} {fam : HDivFamily}
    (phi : VorticitySpace M k) (u₁ u₂ : VelocitySpace M k fam) :
    stabC M h tauC phi (u₁ + u₂) = stabC M h tauC phi u₁ + stabC M h tauC phi u₂ := by
  rw [stabC_def, stabC_def, stabC_def]
  have hjump : ∀ e (j : ℕ) (i : Fin 2),
      edgeJumpPoly e (fun T ↦ (u₁ + u₂).1 T i) j =
        fun x ↦ edgeJumpPoly e (fun T ↦ u₁.1 T i) j x +
          edgeJumpPoly e (fun T ↦ u₂.1 T i) j x := fun e j i ↦ by
    ext x; simp only [velocitySpace_add_apply, Pi.add_apply]; rw [edgeJumpPoly_add]
  simp_rw [hjump]
  exact stab_fin2_add_right M.ghostEdges (Finset.range (k + 1)) (fun j ↦ tauC * h ^ (2 * j + 1))
    _ _ _ fun _ _ _ _ _ ↦ ⟨edgeJumpPoly_continuous _ _ _, edgeJumpPoly_continuous _ _ _,
      edgeJumpPoly_continuous _ _ _⟩

lemma stabC_smul_left (M : CutMesh2D) (h tauC c : ℝ) {k : ℕ} {fam : HDivFamily}
    (phi : VorticitySpace M k) (u : VelocitySpace M k fam) :
    stabC M h tauC (c • phi) u = c * stabC M h tauC phi u := by
  rw [stabC_def, stabC_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsum : (∑ i : Fin 2, edgeInner e
      (edgeJumpPoly e (fun T ↦ (discreteCurl (fam := fam) (c • phi)).1 T i) j)
      (edgeJumpPoly e (fun T ↦ u.1 T i) j)) =
      c * ∑ i : Fin 2, edgeInner e
        (edgeJumpPoly e (fun T ↦ (discreteCurl (fam := fam) phi).1 T i) j)
        (edgeJumpPoly e (fun T ↦ u.1 T i) j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hjump : edgeJumpPoly e (fun T ↦ (discreteCurl (fam := fam) (c • phi)).1 T i) j =
        fun x ↦ c * edgeJumpPoly e (fun T ↦ (discreteCurl (fam := fam) phi).1 T i) j x := by
      ext x
      simp only [map_smul, velocitySpace_smul_apply, Pi.smul_apply]
      rw [edgeJumpPoly_smul]
    rw [hjump, edgeInner_smul_left]
  rw [hsum]; ring

lemma stabC_smul_right (M : CutMesh2D) (h tauC c : ℝ) {k : ℕ} {fam : HDivFamily}
    (phi : VorticitySpace M k) (u : VelocitySpace M k fam) :
    stabC M h tauC phi (c • u) = c * stabC M h tauC phi u := by
  rw [stabC_def, stabC_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsum : (∑ i : Fin 2, edgeInner e
      (edgeJumpPoly e (fun T ↦ (discreteCurl (fam := fam) phi).1 T i) j)
      (edgeJumpPoly e (fun T ↦ (c • u).1 T i) j)) =
      c * ∑ i : Fin 2, edgeInner e
        (edgeJumpPoly e (fun T ↦ (discreteCurl (fam := fam) phi).1 T i) j)
        (edgeJumpPoly e (fun T ↦ u.1 T i) j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hjump : edgeJumpPoly e (fun T ↦ (c • u).1 T i) j =
        fun x ↦ c * edgeJumpPoly e (fun T ↦ u.1 T i) j x := by
      ext x
      simp only [velocitySpace_smul_apply, Pi.smul_apply]
      rw [edgeJumpPoly_smul]
    rw [hjump, edgeInner_smul_right]
  rw [hsum]; ring

lemma stabLagrange_add_left (M : CutMesh2D) (h tauXi : ℝ) {tildeK : ℕ}
    (xi₁ xi₂ chi : BoundaryLagrangeSpace M tildeK) :
    stabLagrange M h tauXi (xi₁ + xi₂) chi =
      stabLagrange M h tauXi xi₁ chi + stabLagrange M h tauXi xi₂ chi := by
  rw [stabLagrange_def, stabLagrange_def, stabLagrange_def, Submodule.coe_add]
  exact stab_add_left M.bdryGhostEdges (Finset.range (tildeK + 1)) (fun j ↦ tauXi * h ^ (2 * j))
    _ _ _

lemma stabLagrange_add_right (M : CutMesh2D) (h tauXi : ℝ) {tildeK : ℕ}
    (xi chi₁ chi₂ : BoundaryLagrangeSpace M tildeK) :
    stabLagrange M h tauXi xi (chi₁ + chi₂) =
      stabLagrange M h tauXi xi chi₁ + stabLagrange M h tauXi xi chi₂ := by
  rw [stabLagrange_symm, stabLagrange_add_left, stabLagrange_symm M h tauXi chi₁ xi,
    stabLagrange_symm M h tauXi chi₂ xi]

lemma stabLagrange_smul_left (M : CutMesh2D) (h tauXi c : ℝ) {tildeK : ℕ}
    (xi chi : BoundaryLagrangeSpace M tildeK) :
    stabLagrange M h tauXi (c • xi) chi = c * stabLagrange M h tauXi xi chi := by
  rw [stabLagrange_def, stabLagrange_def, SetLike.val_smul]
  exact stab_smul_left M.bdryGhostEdges (Finset.range (tildeK + 1)) (fun j ↦ tauXi * h ^ (2 * j))
    c _ _

lemma stabLagrange_smul_right (M : CutMesh2D) (h tauXi c : ℝ) {tildeK : ℕ}
    (xi chi : BoundaryLagrangeSpace M tildeK) :
    stabLagrange M h tauXi xi (c • chi) = c * stabLagrange M h tauXi xi chi := by
  rw [stabLagrange_symm, stabLagrange_smul_left, stabLagrange_symm]

lemma stabP_add_left (M : CutMesh2D) (h tauB : ℝ) {deg : ℕ}
    (p₁ p₂ q : BrokenPolySpace M deg) :
    stabP M h tauB (p₁ + p₂) q = stabP M h tauB p₁ q + stabP M h tauB p₂ q := by
  rw [stabP_def, stabP_def, stabP_def, Submodule.coe_add]
  exact stab_add_left M.ghostEdges (Finset.range (deg + 1)) (fun j ↦ tauB * h ^ (2 * j + 1))
    _ _ _

lemma stabP_add_right (M : CutMesh2D) (h tauB : ℝ) {deg : ℕ}
    (p q₁ q₂ : BrokenPolySpace M deg) :
    stabP M h tauB p (q₁ + q₂) = stabP M h tauB p q₁ + stabP M h tauB p q₂ := by
  rw [stabP_symm, stabP_add_left, stabP_symm M h tauB q₁ p, stabP_symm M h tauB q₂ p]

lemma stabP_smul_left (M : CutMesh2D) (h tauB c : ℝ) {deg : ℕ}
    (p q : BrokenPolySpace M deg) :
    stabP M h tauB (c • p) q = c * stabP M h tauB p q := by
  rw [stabP_def, stabP_def, SetLike.val_smul]
  exact stab_smul_left M.ghostEdges (Finset.range (deg + 1)) (fun j ↦ tauB * h ^ (2 * j + 1))
    c _ _

lemma stabP_smul_right (M : CutMesh2D) (h tauB c : ℝ) {deg : ℕ}
    (p q : BrokenPolySpace M deg) :
    stabP M h tauB p (c • q) = c * stabP M h tauB p q := by
  rw [stabP_symm, stabP_smul_left, stabP_symm]

/-- Fundamental compatibility between the mixed velocity-pressure stabilization `s_b` and the
standard pressure stabilization `s_p` (`NumericalMethods.tex:204`):
`s_b(\mathbf{u}_h, q_h) = s_p(\mathrm{div}\,\mathbf{u}_h, q_h)`. -/
theorem stabB_eq_stabP_discreteDiv (M : CutMesh2D) (h tauB : ℝ)
    {k : ℕ} {fam : HDivFamily} (u : VelocitySpace M k fam)
    (q : BrokenPolySpace M (pressureDegree fam k)) :
    stabB M h tauB u q = stabP M h tauB (discreteDiv u) q := by
  rw [stabB_def, stabP_def]

lemma stabP_congr_left (M : CutMesh2D) (h tauB : ℝ) {deg : ℕ}
    {p₁ p₂ : BrokenPolySpace M deg} (q : BrokenPolySpace M deg)
    (heq : ∀ e ∈ M.ghostEdges, ∀ j ∈ Finset.range (deg + 1),
      edgeJumpPoly e p₁.1 j = edgeJumpPoly e p₂.1 j) :
    stabP M h tauB p₁ q = stabP M h tauB p₂ q := by
  rw [stabP_def, stabP_def]
  refine Finset.sum_congr rfl fun e he ↦ Finset.sum_congr rfl fun j hj ↦ ?_
  rw [heq e he j hj]

lemma stabP_nonneg (M : CutMesh2D) {h tauB : ℝ} (hh : 0 ≤ h) (htau : 0 ≤ tauB)
    {deg : ℕ} (q : BrokenPolySpace M deg) :
    0 ≤ stabP M h tauB q q := by
  rw [stabP_def]
  refine Finset.sum_nonneg fun e _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  exact mul_nonneg (mul_nonneg htau (pow_nonneg hh _)) (edgeInner_nonneg e _)

lemma stabP_const_right (M : CutMesh2D) (h tauB : ℝ) {deg : ℕ}
    (p : BrokenPolySpace M deg) (c : ℝ) :
    stabP M h tauB p (brokenConstPoly M deg c) = 0 := by
  rw [stabP_def]
  refine Finset.sum_eq_zero fun e he ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  obtain ⟨hint, _⟩ := (M.mem_ghostEdges_iff e).mp he
  obtain ⟨hpos, hneg⟩ := M.intEdges_mem_active e hint
  rw [← M.activeElems_def] at hpos hneg
  have hjump : edgeJumpPoly e (brokenConstPoly M deg c).1 j = 0 := by
    ext x
    simp only [edgeJumpPoly_apply, brokenConstPoly_apply_of_mem c hpos,
      brokenConstPoly_apply_of_mem c hneg, Pi.zero_apply]
    cases j with
    | zero => simp [polyIterDirDeriv_zero]
    | succ j => simp [polyIterDirDeriv_C_succ]
  rw [hjump, edgeInner_zero_right, mul_zero]

lemma stabB_const_right (M : CutMesh2D) (h tauB : ℝ) {k : ℕ} {fam : HDivFamily}
    (u : VelocitySpace M k fam) {deg : ℕ} (c : ℝ) :
    stabB M h tauB u (brokenConstPoly M deg c) = 0 := by
  rw [stabB_def]
  refine Finset.sum_eq_zero fun e he ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  obtain ⟨hint, _⟩ := (M.mem_ghostEdges_iff e).mp he
  obtain ⟨hpos, hneg⟩ := M.intEdges_mem_active e hint
  rw [← M.activeElems_def] at hpos hneg
  have hjump : edgeJumpPoly e (brokenConstPoly M deg c).1 j = 0 := by
    ext x
    simp only [edgeJumpPoly_apply, brokenConstPoly_apply_of_mem c hpos,
      brokenConstPoly_apply_of_mem c hneg, Pi.zero_apply]
    cases j with
    | zero => simp [polyIterDirDeriv_zero]
    | succ j => simp [polyIterDirDeriv_C_succ]
  rw [hjump, edgeInner_zero_right, mul_zero]

lemma stabLagrange_const_right (M : CutMesh2D) (h tauXi : ℝ) {tildeK : ℕ}
    (xi : BoundaryLagrangeSpace M tildeK) (c : ℝ) :
    stabLagrange M h tauXi xi (bdryConstLagrange M tildeK c) = 0 := by
  rw [stabLagrange_def]
  refine Finset.sum_eq_zero fun e he ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  obtain ⟨_, hpos, hneg⟩ := (M.mem_bdryGhostEdges_iff e).mp he
  have hjump : edgeJumpPoly e (bdryConstLagrange M tildeK c).1 j = 0 := by
    ext x
    simp only [edgeJumpPoly_apply, bdryConstLagrange_apply_of_mem c hpos,
      bdryConstLagrange_apply_of_mem c hneg, Pi.zero_apply]
    cases j with
    | zero => simp [polyIterDirDeriv_zero]
    | succ j => simp [polyIterDirDeriv_C_succ]
  rw [hjump, edgeInner_zero_right, mul_zero]

/-! ### 3. Ghost-Penalty Coercivity on Macroelement Partitions -/

lemma activeElem_eq_zero_of_l2NormSq_eq_zero {M : CutMesh2D} {deg : ℕ}
    (q : BrokenPolySpace M deg) {T : Affine.Triangle ℝ Vec2} (hT : T ∈ M.activeElems)
    (hint0 : ∫ x in T.closedInterior ∩ M.omega, evalPoly2 (q.1 T) x * evalPoly2 (q.1 T) x = 0) :
    q.1 T = 0 := by
  have hcont : Continuous (fun x ↦ evalPoly2 (q.1 T) x * evalPoly2 (q.1 T) x) :=
    (evalPoly2_continuous (q.1 T)).mul (evalPoly2_continuous (q.1 T))
  have hae : ∀ᵐ x ∂(volume.restrict (T.closedInterior ∩ M.omega)),
      evalPoly2 (q.1 T) x * evalPoly2 (q.1 T) x = 0 := by
    have h0 := (integral_eq_zero_iff_of_nonneg (fun x ↦ mul_self_nonneg _)
      ((hcont.continuousOn.integrableOn_compact
        (FiniteElement.isCompact_closedInterior T)).mono_set Set.inter_subset_left)).mp hint0
    exact h0.mono fun _ hx ↦ hx
  have hU_open : IsOpen (interior T.closedInterior ∩ M.omega) :=
    isOpen_interior.inter M.omega_open
  have hU_ne : (interior T.closedInterior ∩ M.omega).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsub : T.closedInterior ∩ M.omega ⊆ frontier T.closedInterior := by
      intro x ⟨hxT, hx_om⟩
      rw [(FiniteElement.isCompact_closedInterior T).isClosed.frontier_eq]
      refine ⟨hxT, fun hx_int ↦ ?_⟩
      have : x ∈ (∅ : Set Vec2) := hemp ▸ ⟨hx_int, hx_om⟩
      exact this
    have hvol0 : volume (T.closedInterior ∩ M.omega) = 0 :=
      measure_mono_null hsub (FiniteElement.volume_frontier_closedInterior_eq_zero T)
    have hpos := M.activeElem_inter_pos hT
    rw [Measure.real, hvol0, ENNReal.toReal_zero] at hpos
    exact lt_irrefl 0 hpos
  have heq_open : Set.EqOn (evalPoly2 (q.1 T)) 0 (interior T.closedInterior ∩ M.omega) := by
    intro x hx
    by_contra hqx
    have hpos_x : 0 < evalPoly2 (q.1 T) x * evalPoly2 (q.1 T) x := mul_self_pos.mpr hqx
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
      (hcont.continuousAt (x := x)) ((evalPoly2 (q.1 T) x * evalPoly2 (q.1 T) x) / 2)
      (half_pos hpos_x)
    let V := Metric.ball x δ ∩ (interior T.closedInterior ∩ M.omega)
    have hV_open : IsOpen V := Metric.isOpen_ball.inter hU_open
    have hV_sub : V ⊆ T.closedInterior ∩ M.omega :=
      Set.inter_subset_right.trans (Set.inter_subset_inter_left _ interior_subset)
    have hae_V := ae_restrict_of_ae_restrict_of_subset hV_sub hae
    have hvol_zero : volume.restrict V {y | evalPoly2 (q.1 T) y * evalPoly2 (q.1 T) y ≠ 0} = 0 :=
      MeasureTheory.ae_iff.mp hae_V
    have hmeas : MeasurableSet {y | evalPoly2 (q.1 T) y * evalPoly2 (q.1 T) y ≠ 0} :=
      (isOpen_ne.preimage hcont).measurableSet
    rw [Measure.restrict_apply hmeas] at hvol_zero
    let W := {y | evalPoly2 (q.1 T) y * evalPoly2 (q.1 T) y ≠ 0} ∩ V
    have hW_open : IsOpen W := (isOpen_ne.preimage hcont).inter hV_open
    have hxW : x ∈ W := ⟨mul_self_ne_zero.mpr hqx, Metric.mem_ball_self hδ_pos, hx⟩
    have hW_pos : 0 < volume W := hW_open.measure_pos volume ⟨x, hxW⟩
    exact hW_pos.ne' hvol_zero
  exact eq_zero_of_evalPoly2_eqOn_nonempty_open hU_open hU_ne heq_open

private lemma elem_eq_of_edgeJumpPoly_eq_zero {M : CutMesh2D} {deg : ℕ}
    (q : BrokenPolySpace M deg) {e : MeshEdge2D} (he : e ∈ M.intEdges)
    (hjump : ∀ j ∈ Finset.range (deg + 1),
      edgeInner e (edgeJumpPoly e q.1 j) (edgeJumpPoly e q.1 j) = 0) :
    q.1 e.posElem = q.1 e.negElem := by
  obtain ⟨hpos, hneg⟩ := M.intEdges_mem_active e he
  rw [← M.activeElems_def] at hpos hneg
  have hmem := mem_brokenPolySpace_iff.mp q.2
  have hdeg_diff : q.1 e.posElem - q.1 e.negElem ∈
      MvPolynomial.restrictTotalDegree (Fin 2) ℝ deg :=
    Submodule.sub_mem _ (hmem e.posElem hpos) (hmem e.negElem hneg)
  rw [← sub_eq_zero]
  refine eq_zero_of_iterDirDeriv_eqOn_segment e hdeg_diff fun j hj x hx ↦ ?_
  have hseg := (edgeInner_self_eq_zero_iff_eqOn e
    (edgeJumpPoly_continuous e q.1 j)).mp (hjump j hj) hx
  simp only [edgeJumpPoly_apply, map_sub, evalPoly2_sub, Pi.zero_apply] at hseg ⊢
  exact hseg

/-- Ghost-penalty coercivity (`NumericalMethods.tex:210`, Lemma 3.8 of Hansbo–Larson–Zahedi 2014):
on any macroelement partition `\mathcal{M}_h`, if `h > 0`, `\tau_b > 0`, and
`q_h \in Q_{\hat{k},h}` satisfies `\|q_h\|_\Omega^2 + s_p(q_h, q_h) \le 0`, then
`q_h = 0` on every active element `T \in \mathcal{T}_h` (and across every macro-interior
edge `F \in \mathcal{F}_h(M)`). -/
theorem brokenPoly_eq_zero_on_active_of_norm_add_stabP_le_zero {M : CutMesh2D}
    (part : MacroElementPartition2D M) {h tauB : ℝ} (hh : 0 < h) (htau : 0 < tauB)
    {deg : ℕ} (q : BrokenPolySpace M deg)
    (hle : (∑ T ∈ M.activeElems,
        ∫ x in T.closedInterior ∩ M.omega, evalPoly2 (q.1 T) x * evalPoly2 (q.1 T) x) +
      stabP M h tauB q q ≤ 0) :
    ∀ T ∈ M.activeElems, q.1 T = 0 := by
  have hsum_nonneg : 0 ≤ ∑ T ∈ M.activeElems,
      ∫ x in T.closedInterior ∩ M.omega, evalPoly2 (q.1 T) x * evalPoly2 (q.1 T) x := by
    refine Finset.sum_nonneg fun T _ ↦ ?_
    exact setIntegral_nonneg
      ((FiniteElement.isCompact_closedInterior T).measurableSet.inter M.omega_open.measurableSet)
      fun x _ ↦ mul_self_nonneg _
  have hstab_nonneg : 0 ≤ stabP M h tauB q q := stabP_nonneg M hh.le htau.le q
  have hsum_zero : ∑ T ∈ M.activeElems,
      ∫ x in T.closedInterior ∩ M.omega, evalPoly2 (q.1 T) x * evalPoly2 (q.1 T) x = 0 := by
    linarith
  have hstab_zero : stabP M h tauB q q = 0 := by linarith
  have hT_zero : ∀ T ∈ M.activeElems, q.1 T = 0 := by
    intro T hT
    have hint_T :
        ∫ x in T.closedInterior ∩ M.omega, evalPoly2 (q.1 T) x * evalPoly2 (q.1 T) x = 0 := by
      exact (Finset.sum_eq_zero_iff_of_nonneg fun T' _ ↦
        setIntegral_nonneg
          ((FiniteElement.isCompact_closedInterior T').measurableSet.inter
            M.omega_open.measurableSet)
          fun x _ ↦ mul_self_nonneg _).mp hsum_zero T hT
    exact activeElem_eq_zero_of_l2NormSq_eq_zero q hT hint_T
  intro T hT
  obtain ⟨mac, hmac, hT_mac⟩ := part.cover_active T hT
  refine part.reachable_from_root mac hmac (fun T' ↦ q.1 T' = 0)
    (hT_zero mac.rootElem (mac.elems_subset_active mac.rootElem_mem)) (fun e he ↦ ?_) T hT_mac
  have he_ghost : e ∈ M.ghostEdges := mac.intEdges_subset_ghostEdges he
  have he_int : e ∈ M.intEdges := ((M.mem_ghostEdges_iff e).mp he_ghost).1
  have hjump_zero : ∀ j ∈ Finset.range (deg + 1),
      edgeInner e (edgeJumpPoly e q.1 j) (edgeJumpPoly e q.1 j) = 0 := by
    intro j hj
    rw [stabP_def] at hstab_zero
    have hterm_e := (Finset.sum_eq_zero_iff_of_nonneg fun e' _ ↦
      Finset.sum_nonneg fun j' _ ↦
        mul_nonneg (mul_nonneg htau.le (pow_nonneg hh.le _)) (edgeInner_nonneg e' _)).mp
      hstab_zero e he_ghost
    have hterm_j := (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦
      mul_nonneg (mul_nonneg htau.le (pow_nonneg hh.le _)) (edgeInner_nonneg e _)).mp
      hterm_e j hj
    have hc_ne : tauB * h ^ (2 * j + 1) ≠ 0 :=
      mul_ne_zero htau.ne' (pow_ne_zero _ hh.ne')
    exact (mul_eq_zero.mp hterm_j).resolve_left hc_ne
  have heq_elem := elem_eq_of_edgeJumpPoly_eq_zero q he_int hjump_zero
  exact ⟨fun hp ↦ heq_elem.symm.trans hp, fun hn ↦ heq_elem.trans hn⟩

end Papers.arxiv_2304_14230
