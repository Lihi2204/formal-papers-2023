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

public import Papers.arxiv_2304_14230.GhostPenalty

/-!
# Macro-Patch Ghost-Penalty Stabilization Forms and Coercivity

This module formalizes the macro-patch ghost-penalty stabilization forms of Section 6.2
(`eqs. (360)-(364)`, `\label{sec:equivalent_stab}`) of Frachon, Nilsson, and Zahedi
(`arXiv:2304.14230v1`), together with symmetry, bilinearity, constant annihilation, and
macro-patch ghost-penalty coercivity:

* `patchInner` (`L^2(\mathcal{P}_F)` inner product on `\mathcal{P}_F = T^+ \cup T^-`).
* `macroPatchStabA` (`s_a`, `eq. (360)`), `macroPatchStabB` (`s_b`, `eq. (361)`),
  `macroPatchStabC` (`s_c`, `eq. (362)`), `macroPatchStabM` (`s_m`, `eq. (363)`), and
  `macroPatchStabP` (`s_p`, `eq. (364)`).
* `macroPatchStabB_eq_macroPatchStabP_discreteDiv`:
  `s_b^{\mathrm{macro}}(\mathbf{u}_h, q_h) = s_p^{\mathrm{macro}}(\mathrm{div}\,\mathbf{u}_h, q_h)`.
* `brokenPoly_eq_zero_on_active_of_norm_add_macroPatchStabP_le_zero`.

## Source correspondence

* `NumericalMethods.tex` (`\label{sec:equivalent_stab}`, `eqs. (360)-(364)`):
  `patchInner`, `macroPatchStabA`..`macroPatchStabP`,
  `brokenPoly_eq_zero_on_active_of_norm_add_macroPatchStabP_le_zero`.
-/

public section

namespace Papers.arxiv_2304_14230

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

/-! ### 1. Patch Inner Products on `T^+ ∪ T^-` (`eq. (369)`) -/

/-- Patch `L^2(\mathcal{P}_F)` inner product `(f, g)_{\mathcal{P}_F}` on
`\mathcal{P}_F = T^+ \cup T^-` (`eq. (369)`). -/
noncomputable def patchInner (e : MeshEdge2D) (f g : Vec2 → ℝ) : ℝ :=
  (∫ x in e.posElem.closedInterior, f x * g x) +
    (∫ x in e.negElem.closedInterior, f x * g x)

lemma patchInner_def (e : MeshEdge2D) (f g : Vec2 → ℝ) :
    patchInner e f g =
      (∫ x in e.posElem.closedInterior, f x * g x) +
        (∫ x in e.negElem.closedInterior, f x * g x) := by
  rw [patchInner]

lemma patchInner_symm (e : MeshEdge2D) (f g : Vec2 → ℝ) :
    patchInner e f g = patchInner e g f := by
  rw [patchInner_def, patchInner_def]
  have heq : (fun x ↦ f x * g x) = fun x ↦ g x * f x := by ext x; ring
  rw [heq]

@[simp] lemma patchInner_zero_left (e : MeshEdge2D) (g : Vec2 → ℝ) :
    patchInner e 0 g = 0 := by
  rw [patchInner_def]; simp

@[simp] lemma patchInner_zero_right (e : MeshEdge2D) (f : Vec2 → ℝ) :
    patchInner e f 0 = 0 := by
  rw [patchInner_def]; simp

lemma patchInner_smul_left (e : MeshEdge2D) (c : ℝ) (f g : Vec2 → ℝ) :
    patchInner e (fun x ↦ c * f x) g = c * patchInner e f g := by
  rw [patchInner_def, patchInner_def]
  have heq : (fun x ↦ c * f x * g x) = fun x ↦ c * (f x * g x) := by ext x; ring
  rw [heq, integral_const_mul, integral_const_mul]; ring

lemma patchInner_smul_right (e : MeshEdge2D) (c : ℝ) (f g : Vec2 → ℝ) :
    patchInner e f (fun x ↦ c * g x) = c * patchInner e f g := by
  rw [patchInner_symm, patchInner_smul_left, patchInner_symm]

lemma patchInner_add_left (e : MeshEdge2D) {f₁ f₂ g : Vec2 → ℝ}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) (hg : Continuous g) :
    patchInner e (fun x ↦ f₁ x + f₂ x) g = patchInner e f₁ g + patchInner e f₂ g := by
  rw [patchInner_def, patchInner_def, patchInner_def]
  have heq : (fun x ↦ (f₁ x + f₂ x) * g x) = fun x ↦ f₁ x * g x + f₂ x * g x := by ext x; ring
  have hint_pos := integral_add
    ((hf₁.mul hg).continuousOn.integrableOn_compact (μ := volume)
      (FiniteElement.isCompact_closedInterior e.posElem))
    ((hf₂.mul hg).continuousOn.integrableOn_compact (μ := volume)
      (FiniteElement.isCompact_closedInterior e.posElem))
  have hint_neg := integral_add
    ((hf₁.mul hg).continuousOn.integrableOn_compact (μ := volume)
      (FiniteElement.isCompact_closedInterior e.negElem))
    ((hf₂.mul hg).continuousOn.integrableOn_compact (μ := volume)
      (FiniteElement.isCompact_closedInterior e.negElem))
  simp only [Pi.mul_apply] at hint_pos hint_neg
  rw [heq, hint_pos, hint_neg]
  ring

lemma patchInner_add_right (e : MeshEdge2D) {f g₁ g₂ : Vec2 → ℝ}
    (hf : Continuous f) (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) :
    patchInner e f (fun x ↦ g₁ x + g₂ x) = patchInner e f g₁ + patchInner e f g₂ := by
  rw [patchInner_symm, patchInner_add_left e hg₁ hg₂ hf, patchInner_symm e g₁ f,
    patchInner_symm e g₂ f]

lemma patchInner_nonneg (e : MeshEdge2D) (f : Vec2 → ℝ) :
    0 ≤ patchInner e f f := by
  rw [patchInner_def]
  exact add_nonneg
    (setIntegral_nonneg (FiniteElement.isCompact_closedInterior e.posElem).measurableSet
      fun x _ ↦ mul_self_nonneg _)
    (setIntegral_nonneg (FiniteElement.isCompact_closedInterior e.negElem).measurableSet
      fun x _ ↦ mul_self_nonneg _)

/-! ### 2. Macro-Patch Ghost-Penalty Forms (`eqs. (360)-(364)`) -/

/-- Macro-patch velocity stabilization `s_a(\mathbf{u}_h, \mathbf{v}_h)` (`eq. (360)`,
`\label{eq:mstab-a}`):
`s_a(\mathbf{u}_h, \mathbf{v}_h) = \sum_{M \in \mathcal{M}_h} \sum_{F \in \mathcal{F}_h(M)}
\sum_{j=0}^k \tau_a h^{1-\gamma_a} ([D_{\mathbf{n}_F}^j \mathbf{u}_h],
[D_{\mathbf{n}_F}^j \mathbf{v}_h])_{\mathcal{P}_F}`. -/
noncomputable def macroPatchStabA (M : CutMesh2D)
    (part : MacroElementPartition2D M) (h tauA : ℝ) (gammaA : ℤ)
    {k : ℕ} {fam : HDivFamily} (u v : VelocitySpace M k fam) : ℝ :=
  ∑ mac ∈ part.macros, ∑ e ∈ mac.intEdges, ∑ j ∈ Finset.range (k + 1),
    tauA * h ^ ((1 - gammaA) : ℤ) *
      ∑ i : Fin 2, patchInner e
        (edgeJumpPoly e (fun T ↦ u.1 T i) j)
        (edgeJumpPoly e (fun T ↦ v.1 T i) j)

/-- Macro-patch mixed velocity-pressure stabilization `s_b(\mathbf{u}_h, q_h)` (`eq. (361)`,
`\label{eq:mstab-b}`):
`s_b(\mathbf{u}_h, q_h) = \sum_{M \in \mathcal{M}_h} \sum_{F \in \mathcal{F}_h(M)}
\sum_{j=0}^k \tau_b ([D^j(\mathrm{div}\,\mathbf{u}_h)], [D^j q_h])_{\mathcal{P}_F}`. -/
noncomputable def macroPatchStabB (M : CutMesh2D)
    (part : MacroElementPartition2D M) (tauB : ℝ)
    {k : ℕ} {fam : HDivFamily} (u : VelocitySpace M k fam)
    (q : BrokenPolySpace M (pressureDegree fam k)) : ℝ :=
  ∑ mac ∈ part.macros, ∑ e ∈ mac.intEdges, ∑ j ∈ Finset.range (k + 1),
    tauB * patchInner e
      (edgeJumpPoly e (discreteDiv u).1 j)
      (edgeJumpPoly e q.1 j)

/-- Macro-patch mixed vorticity-velocity stabilization `s_c(\phi_h, \mathbf{u}_h)` (`eq. (362)`,
`\label{eq:mstab-c}`). -/
noncomputable def macroPatchStabC (M : CutMesh2D)
    (part : MacroElementPartition2D M) (tauC : ℝ)
    {k : ℕ} {fam : HDivFamily} (phi : VorticitySpace M k)
    (u : VelocitySpace M k fam) : ℝ :=
  ∑ mac ∈ part.macros, ∑ e ∈ mac.intEdges, ∑ j ∈ Finset.range (k + 1),
    tauC * ∑ i : Fin 2, patchInner e
      (edgeJumpPoly e (fun T ↦ (discreteCurl (fam := fam) phi).1 T i) j)
      (edgeJumpPoly e (fun T ↦ u.1 T i) j)

/-- Macro-patch vorticity stabilization `s_m(\omega_h, \phi_h)` (`eq. (363)`,
`\label{eq:mstab-m}`). -/
noncomputable def macroPatchStabM (M : CutMesh2D)
    (part : MacroElementPartition2D M) (tauM : ℝ)
    {k : ℕ} (w phi : VorticitySpace M k) : ℝ :=
  ∑ mac ∈ part.macros, ∑ e ∈ mac.intEdges, ∑ j ∈ Finset.Icc 1 k,
    tauM * patchInner e
      (edgeJumpPoly e w.1 j)
      (edgeJumpPoly e phi.1 j)

/-- Macro-patch standard pressure stabilization `s_p(p_h, q_h)` (`eq. (364)`,
`\label{eq:mstab-p}`). -/
noncomputable def macroPatchStabP (M : CutMesh2D)
    (part : MacroElementPartition2D M) (tauB : ℝ) (k : ℕ)
    {deg : ℕ} (p q : BrokenPolySpace M deg) : ℝ :=
  ∑ mac ∈ part.macros, ∑ e ∈ mac.intEdges, ∑ j ∈ Finset.range (k + 1),
    tauB * patchInner e
      (edgeJumpPoly e p.1 j)
      (edgeJumpPoly e q.1 j)

lemma macroPatchStabA_def (M : CutMesh2D) (part : MacroElementPartition2D M)
    (h tauA : ℝ) (gammaA : ℤ) {k : ℕ} {fam : HDivFamily} (u v : VelocitySpace M k fam) :
    macroPatchStabA M part h tauA gammaA u v =
      ∑ mac ∈ part.macros, ∑ e ∈ mac.intEdges, ∑ j ∈ Finset.range (k + 1),
        tauA * h ^ ((1 - gammaA) : ℤ) *
          ∑ i : Fin 2, patchInner e
            (edgeJumpPoly e (fun T ↦ u.1 T i) j)
            (edgeJumpPoly e (fun T ↦ v.1 T i) j) := by
  rw [macroPatchStabA]

lemma macroPatchStabB_def (M : CutMesh2D) (part : MacroElementPartition2D M) (tauB : ℝ)
    {k : ℕ} {fam : HDivFamily} (u : VelocitySpace M k fam)
    (q : BrokenPolySpace M (pressureDegree fam k)) :
    macroPatchStabB M part tauB u q =
      ∑ mac ∈ part.macros, ∑ e ∈ mac.intEdges, ∑ j ∈ Finset.range (k + 1),
        tauB * patchInner e (edgeJumpPoly e (discreteDiv u).1 j) (edgeJumpPoly e q.1 j) := by
  rw [macroPatchStabB]

lemma macroPatchStabC_def (M : CutMesh2D) (part : MacroElementPartition2D M) (tauC : ℝ)
    {k : ℕ} {fam : HDivFamily} (phi : VorticitySpace M k) (u : VelocitySpace M k fam) :
    macroPatchStabC M part tauC phi u =
      ∑ mac ∈ part.macros, ∑ e ∈ mac.intEdges, ∑ j ∈ Finset.range (k + 1),
        tauC * ∑ i : Fin 2, patchInner e
          (edgeJumpPoly e (fun T ↦ (discreteCurl (fam := fam) phi).1 T i) j)
          (edgeJumpPoly e (fun T ↦ u.1 T i) j) := by
  rw [macroPatchStabC]

lemma macroPatchStabM_def (M : CutMesh2D) (part : MacroElementPartition2D M) (tauM : ℝ)
    {k : ℕ} (w phi : VorticitySpace M k) :
    macroPatchStabM M part tauM w phi =
      ∑ mac ∈ part.macros, ∑ e ∈ mac.intEdges, ∑ j ∈ Finset.Icc 1 k,
        tauM * patchInner e (edgeJumpPoly e w.1 j) (edgeJumpPoly e phi.1 j) := by
  rw [macroPatchStabM]

lemma macroPatchStabP_def (M : CutMesh2D) (part : MacroElementPartition2D M) (tauB : ℝ) (k : ℕ)
    {deg : ℕ} (p q : BrokenPolySpace M deg) :
    macroPatchStabP M part tauB k p q =
      ∑ mac ∈ part.macros, ∑ e ∈ mac.intEdges, ∑ j ∈ Finset.range (k + 1),
        tauB * patchInner e (edgeJumpPoly e p.1 j) (edgeJumpPoly e q.1 j) := by
  rw [macroPatchStabP]

lemma macroPatchStabA_symm (M : CutMesh2D) (part : MacroElementPartition2D M)
    (h tauA : ℝ) (gammaA : ℤ) {k : ℕ} {fam : HDivFamily} (u v : VelocitySpace M k fam) :
    macroPatchStabA M part h tauA gammaA u v = macroPatchStabA M part h tauA gammaA v u := by
  rw [macroPatchStabA_def, macroPatchStabA_def]
  refine Finset.sum_congr rfl fun mac _ ↦ Finset.sum_congr rfl fun e _ ↦
    Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ patchInner_symm e _ _

lemma macroPatchStabM_symm (M : CutMesh2D) (part : MacroElementPartition2D M) (tauM : ℝ)
    {k : ℕ} (w phi : VorticitySpace M k) :
    macroPatchStabM M part tauM w phi = macroPatchStabM M part tauM phi w := by
  rw [macroPatchStabM_def, macroPatchStabM_def]
  refine Finset.sum_congr rfl fun mac _ ↦ Finset.sum_congr rfl fun e _ ↦
    Finset.sum_congr rfl fun j _ ↦ ?_
  rw [patchInner_symm]

lemma macroPatchStabP_symm (M : CutMesh2D) (part : MacroElementPartition2D M) (tauB : ℝ) (k : ℕ)
    {deg : ℕ} (p q : BrokenPolySpace M deg) :
    macroPatchStabP M part tauB k p q = macroPatchStabP M part tauB k q p := by
  rw [macroPatchStabP_def, macroPatchStabP_def]
  refine Finset.sum_congr rfl fun mac _ ↦ Finset.sum_congr rfl fun e _ ↦
    Finset.sum_congr rfl fun j _ ↦ ?_
  rw [patchInner_symm]

@[simp] lemma macroPatchStabA_zero_left (M : CutMesh2D) (part : MacroElementPartition2D M)
    (h tauA : ℝ) (gammaA : ℤ) {k : ℕ} {fam : HDivFamily} (v : VelocitySpace M k fam) :
    macroPatchStabA M part h tauA gammaA 0 v = 0 := by
  rw [macroPatchStabA_def]
  simp [edgeJumpPoly_fun_zero]

@[simp] lemma macroPatchStabA_zero_right (M : CutMesh2D) (part : MacroElementPartition2D M)
    (h tauA : ℝ) (gammaA : ℤ) {k : ℕ} {fam : HDivFamily} (u : VelocitySpace M k fam) :
    macroPatchStabA M part h tauA gammaA u 0 = 0 := by
  rw [macroPatchStabA_symm, macroPatchStabA_zero_left]

@[simp] lemma macroPatchStabB_zero_left (M : CutMesh2D) (part : MacroElementPartition2D M)
    (tauB : ℝ) {k : ℕ} {fam : HDivFamily} (q : BrokenPolySpace M (pressureDegree fam k)) :
    macroPatchStabB M part tauB (0 : VelocitySpace M k fam) q = 0 := by
  rw [macroPatchStabB_def]
  simp [edgeJumpPoly_zero_fun]

@[simp] lemma macroPatchStabB_zero_right (M : CutMesh2D) (part : MacroElementPartition2D M)
    (tauB : ℝ) {k : ℕ} {fam : HDivFamily} (u : VelocitySpace M k fam) :
    macroPatchStabB M part tauB u 0 = 0 := by
  rw [macroPatchStabB_def]
  simp [edgeJumpPoly_zero_fun]

@[simp] lemma macroPatchStabC_zero_left (M : CutMesh2D) (part : MacroElementPartition2D M)
    (tauC : ℝ) {k : ℕ} {fam : HDivFamily} (u : VelocitySpace M k fam) :
    macroPatchStabC M part tauC 0 u = 0 := by
  rw [macroPatchStabC_def]
  simp [edgeJumpPoly_fun_zero]

@[simp] lemma macroPatchStabC_zero_right (M : CutMesh2D) (part : MacroElementPartition2D M)
    (tauC : ℝ) {k : ℕ} {fam : HDivFamily} (phi : VorticitySpace M k) :
    macroPatchStabC M part tauC phi (0 : VelocitySpace M k fam) = 0 := by
  rw [macroPatchStabC_def]
  simp [edgeJumpPoly_fun_zero]

@[simp] lemma macroPatchStabM_zero_left (M : CutMesh2D) (part : MacroElementPartition2D M)
    (tauM : ℝ) {k : ℕ} (phi : VorticitySpace M k) :
    macroPatchStabM M part tauM 0 phi = 0 := by
  rw [macroPatchStabM_def]
  simp [edgeJumpPoly_zero_fun]

@[simp] lemma macroPatchStabM_zero_right (M : CutMesh2D) (part : MacroElementPartition2D M)
    (tauM : ℝ) {k : ℕ} (w : VorticitySpace M k) :
    macroPatchStabM M part tauM w 0 = 0 := by
  rw [macroPatchStabM_symm, macroPatchStabM_zero_left]

@[simp] lemma macroPatchStabP_zero_left (M : CutMesh2D) (part : MacroElementPartition2D M)
    (tauB : ℝ) (k : ℕ) {deg : ℕ} (q : BrokenPolySpace M deg) :
    macroPatchStabP M part tauB k 0 q = 0 := by
  rw [macroPatchStabP_def]
  simp [edgeJumpPoly_zero_fun]

@[simp] lemma macroPatchStabP_zero_right (M : CutMesh2D) (part : MacroElementPartition2D M)
    (tauB : ℝ) (k : ℕ) {deg : ℕ} (p : BrokenPolySpace M deg) :
    macroPatchStabP M part tauB k p 0 = 0 := by
  rw [macroPatchStabP_symm, macroPatchStabP_zero_left]

private lemma macroPatch_add_left {M : CutMesh2D} (part : MacroElementPartition2D M)
    (t : Finset ℕ) (w : ℝ) (a₁ a₂ b : Affine.Triangle ℝ Vec2 → MvPolynomial (Fin 2) ℝ) :
    (∑ mac ∈ part.macros, ∑ e ∈ mac.intEdges, ∑ j ∈ t,
      w * patchInner e (edgeJumpPoly e (a₁ + a₂) j) (edgeJumpPoly e b j)) =
      (∑ mac ∈ part.macros, ∑ e ∈ mac.intEdges, ∑ j ∈ t,
        w * patchInner e (edgeJumpPoly e a₁ j) (edgeJumpPoly e b j)) +
      ∑ mac ∈ part.macros, ∑ e ∈ mac.intEdges, ∑ j ∈ t,
        w * patchInner e (edgeJumpPoly e a₂ j) (edgeJumpPoly e b j) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun mac _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [edgeJumpPoly_add_fun, patchInner_add_left e
    (edgeJumpPoly_continuous _ _ _) (edgeJumpPoly_continuous _ _ _) (edgeJumpPoly_continuous _ _ _)]
  ring

private lemma macroPatch_swap_args {M : CutMesh2D} (part : MacroElementPartition2D M)
    (t : Finset ℕ) (w : ℝ) (a b : MeshEdge2D → ℕ → Vec2 → ℝ) :
    (∑ mac ∈ part.macros, ∑ e ∈ mac.intEdges, ∑ j ∈ t, w * patchInner e (a e j) (b e j)) =
      ∑ mac ∈ part.macros, ∑ e ∈ mac.intEdges, ∑ j ∈ t, w * patchInner e (b e j) (a e j) :=
  Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun e _ ↦
    Finset.sum_congr rfl fun j _ ↦ by rw [patchInner_symm]

private lemma macroPatch_add_right {M : CutMesh2D} (part : MacroElementPartition2D M)
    (t : Finset ℕ) (w : ℝ) (a b₁ b₂ : Affine.Triangle ℝ Vec2 → MvPolynomial (Fin 2) ℝ) :
    (∑ mac ∈ part.macros, ∑ e ∈ mac.intEdges, ∑ j ∈ t,
      w * patchInner e (edgeJumpPoly e a j) (edgeJumpPoly e (b₁ + b₂) j)) =
      (∑ mac ∈ part.macros, ∑ e ∈ mac.intEdges, ∑ j ∈ t,
        w * patchInner e (edgeJumpPoly e a j) (edgeJumpPoly e b₁ j)) +
      ∑ mac ∈ part.macros, ∑ e ∈ mac.intEdges, ∑ j ∈ t,
        w * patchInner e (edgeJumpPoly e a j) (edgeJumpPoly e b₂ j) := by
  rw [macroPatch_swap_args part t w (fun e j ↦ edgeJumpPoly e a j)
      (fun e j ↦ edgeJumpPoly e (b₁ + b₂) j),
    macroPatch_swap_args part t w (fun e j ↦ edgeJumpPoly e a j) (fun e j ↦ edgeJumpPoly e b₁ j),
    macroPatch_swap_args part t w (fun e j ↦ edgeJumpPoly e a j) (fun e j ↦ edgeJumpPoly e b₂ j)]
  exact macroPatch_add_left part t w b₁ b₂ a

private lemma macroPatch_smul_left {M : CutMesh2D} (part : MacroElementPartition2D M)
    (t : Finset ℕ) (w c : ℝ) (a b : Affine.Triangle ℝ Vec2 → MvPolynomial (Fin 2) ℝ) :
    (∑ mac ∈ part.macros, ∑ e ∈ mac.intEdges, ∑ j ∈ t,
      w * patchInner e (edgeJumpPoly e (c • a) j) (edgeJumpPoly e b j)) =
      c * ∑ mac ∈ part.macros, ∑ e ∈ mac.intEdges, ∑ j ∈ t,
        w * patchInner e (edgeJumpPoly e a j) (edgeJumpPoly e b j) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun mac _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [edgeJumpPoly_smul_fun, patchInner_smul_left]
  ring

private lemma macroPatch_smul_right {M : CutMesh2D} (part : MacroElementPartition2D M)
    (t : Finset ℕ) (w c : ℝ) (a b : Affine.Triangle ℝ Vec2 → MvPolynomial (Fin 2) ℝ) :
    (∑ mac ∈ part.macros, ∑ e ∈ mac.intEdges, ∑ j ∈ t,
      w * patchInner e (edgeJumpPoly e a j) (edgeJumpPoly e (c • b) j)) =
      c * ∑ mac ∈ part.macros, ∑ e ∈ mac.intEdges, ∑ j ∈ t,
        w * patchInner e (edgeJumpPoly e a j) (edgeJumpPoly e b j) := by
  rw [macroPatch_swap_args part t w (fun e j ↦ edgeJumpPoly e a j)
      (fun e j ↦ edgeJumpPoly e (c • b) j),
    macroPatch_swap_args part t w (fun e j ↦ edgeJumpPoly e a j) (fun e j ↦ edgeJumpPoly e b j)]
  exact macroPatch_smul_left part t w c b a

private lemma macroPatch_fin2_swap_args {M : CutMesh2D} (part : MacroElementPartition2D M)
    (t : Finset ℕ) (w : ℝ) (a b : MeshEdge2D → ℕ → Fin 2 → Vec2 → ℝ) :
    (∑ mac ∈ part.macros, ∑ e ∈ mac.intEdges, ∑ j ∈ t,
      w * ∑ i : Fin 2, patchInner e (a e j i) (b e j i)) =
      ∑ mac ∈ part.macros, ∑ e ∈ mac.intEdges, ∑ j ∈ t,
        w * ∑ i : Fin 2, patchInner e (b e j i) (a e j i) :=
  Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun e _ ↦
    Finset.sum_congr rfl fun j _ ↦ by
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ patchInner_symm e _ _

private lemma macroPatch_fin2_add_left {M : CutMesh2D} (part : MacroElementPartition2D M)
    (t : Finset ℕ) (w : ℝ) (a₁ a₂ b : MeshEdge2D → ℕ → Fin 2 → Vec2 → ℝ)
    (hc : ∀ mac ∈ part.macros, ∀ e ∈ mac.intEdges, ∀ j ∈ t, ∀ i : Fin 2,
      Continuous (a₁ e j i) ∧ Continuous (a₂ e j i) ∧ Continuous (b e j i)) :
    (∑ mac ∈ part.macros, ∑ e ∈ mac.intEdges, ∑ j ∈ t,
      w * ∑ i : Fin 2, patchInner e (fun x ↦ a₁ e j i x + a₂ e j i x) (b e j i)) =
      (∑ mac ∈ part.macros, ∑ e ∈ mac.intEdges, ∑ j ∈ t,
        w * ∑ i : Fin 2, patchInner e (a₁ e j i) (b e j i)) +
      ∑ mac ∈ part.macros, ∑ e ∈ mac.intEdges, ∑ j ∈ t,
        w * ∑ i : Fin 2, patchInner e (a₂ e j i) (b e j i) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun mac hmac ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  obtain ⟨h1, h2, h3⟩ := hc mac hmac e he j hj i
  exact patchInner_add_left e h1 h2 h3

private lemma macroPatch_fin2_add_right {M : CutMesh2D} (part : MacroElementPartition2D M)
    (t : Finset ℕ) (w : ℝ) (a b₁ b₂ : MeshEdge2D → ℕ → Fin 2 → Vec2 → ℝ)
    (hc : ∀ mac ∈ part.macros, ∀ e ∈ mac.intEdges, ∀ j ∈ t, ∀ i : Fin 2,
      Continuous (a e j i) ∧ Continuous (b₁ e j i) ∧ Continuous (b₂ e j i)) :
    (∑ mac ∈ part.macros, ∑ e ∈ mac.intEdges, ∑ j ∈ t,
      w * ∑ i : Fin 2, patchInner e (a e j i) (fun x ↦ b₁ e j i x + b₂ e j i x)) =
      (∑ mac ∈ part.macros, ∑ e ∈ mac.intEdges, ∑ j ∈ t,
        w * ∑ i : Fin 2, patchInner e (a e j i) (b₁ e j i)) +
      ∑ mac ∈ part.macros, ∑ e ∈ mac.intEdges, ∑ j ∈ t,
        w * ∑ i : Fin 2, patchInner e (a e j i) (b₂ e j i) := by
  rw [macroPatch_fin2_swap_args part t w a (fun e j i x ↦ b₁ e j i x + b₂ e j i x),
    macroPatch_fin2_swap_args part t w a b₁, macroPatch_fin2_swap_args part t w a b₂]
  exact macroPatch_fin2_add_left part t w b₁ b₂ a fun mac hmac e he j hj i ↦
    let ⟨ha, hb1, hb2⟩ := hc mac hmac e he j hj i
    ⟨hb1, hb2, ha⟩

private lemma macroPatch_fin2_smul_left {M : CutMesh2D} (part : MacroElementPartition2D M)
    (t : Finset ℕ) (w c : ℝ) (a b : MeshEdge2D → ℕ → Fin 2 → Vec2 → ℝ) :
    (∑ mac ∈ part.macros, ∑ e ∈ mac.intEdges, ∑ j ∈ t,
      w * ∑ i : Fin 2, patchInner e (fun x ↦ c * a e j i x) (b e j i)) =
      c * ∑ mac ∈ part.macros, ∑ e ∈ mac.intEdges, ∑ j ∈ t,
        w * ∑ i : Fin 2, patchInner e (a e j i) (b e j i) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun mac _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsum : (∑ i : Fin 2, patchInner e (fun x ↦ c * a e j i x) (b e j i)) =
      c * ∑ i : Fin 2, patchInner e (a e j i) (b e j i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ patchInner_smul_left e c _ _
  rw [hsum]; ring

private lemma macroPatch_fin2_smul_right {M : CutMesh2D} (part : MacroElementPartition2D M)
    (t : Finset ℕ) (w c : ℝ) (a b : MeshEdge2D → ℕ → Fin 2 → Vec2 → ℝ) :
    (∑ mac ∈ part.macros, ∑ e ∈ mac.intEdges, ∑ j ∈ t,
      w * ∑ i : Fin 2, patchInner e (a e j i) (fun x ↦ c * b e j i x)) =
      c * ∑ mac ∈ part.macros, ∑ e ∈ mac.intEdges, ∑ j ∈ t,
        w * ∑ i : Fin 2, patchInner e (a e j i) (b e j i) := by
  rw [macroPatch_fin2_swap_args part t w a (fun e j i x ↦ c * b e j i x),
    macroPatch_fin2_swap_args part t w a b]
  exact macroPatch_fin2_smul_left part t w c b a

lemma macroPatchStabA_add_left (M : CutMesh2D) (part : MacroElementPartition2D M)
    (h tauA : ℝ) (gammaA : ℤ) {k : ℕ} {fam : HDivFamily} (u₁ u₂ v : VelocitySpace M k fam) :
    macroPatchStabA M part h tauA gammaA (u₁ + u₂) v =
      macroPatchStabA M part h tauA gammaA u₁ v +
        macroPatchStabA M part h tauA gammaA u₂ v := by
  rw [macroPatchStabA_def, macroPatchStabA_def, macroPatchStabA_def]
  have hjump : ∀ e (j : ℕ) (i : Fin 2),
      edgeJumpPoly e (fun T ↦ (u₁ + u₂).1 T i) j =
        fun x ↦ edgeJumpPoly e (fun T ↦ u₁.1 T i) j x +
          edgeJumpPoly e (fun T ↦ u₂.1 T i) j x := fun e j i ↦ by
    ext x; simp only [velocitySpace_add_apply, Pi.add_apply]; rw [edgeJumpPoly_add]
  simp_rw [hjump]
  exact macroPatch_fin2_add_left part (Finset.range (k + 1)) (tauA * h ^ ((1 - gammaA) : ℤ)) _ _ _
    fun _ _ _ _ _ _ _ ↦ ⟨edgeJumpPoly_continuous _ _ _, edgeJumpPoly_continuous _ _ _,
      edgeJumpPoly_continuous _ _ _⟩

lemma macroPatchStabA_add_right (M : CutMesh2D) (part : MacroElementPartition2D M)
    (h tauA : ℝ) (gammaA : ℤ) {k : ℕ} {fam : HDivFamily} (u v₁ v₂ : VelocitySpace M k fam) :
    macroPatchStabA M part h tauA gammaA u (v₁ + v₂) =
      macroPatchStabA M part h tauA gammaA u v₁ +
        macroPatchStabA M part h tauA gammaA u v₂ := by
  rw [macroPatchStabA_symm, macroPatchStabA_add_left,
    macroPatchStabA_symm M part h tauA gammaA v₁ u,
    macroPatchStabA_symm M part h tauA gammaA v₂ u]

lemma macroPatchStabA_smul_left (M : CutMesh2D) (part : MacroElementPartition2D M)
    (h tauA : ℝ) (gammaA : ℤ) (c : ℝ) {k : ℕ} {fam : HDivFamily}
    (u v : VelocitySpace M k fam) :
    macroPatchStabA M part h tauA gammaA (c • u) v =
      c * macroPatchStabA M part h tauA gammaA u v := by
  rw [macroPatchStabA_def, macroPatchStabA_def]
  have hjump : ∀ e (j : ℕ) (i : Fin 2),
      edgeJumpPoly e (fun T ↦ (c • u).1 T i) j =
        fun x ↦ c * edgeJumpPoly e (fun T ↦ u.1 T i) j x := fun e j i ↦ by
    ext x; simp only [velocitySpace_smul_apply, Pi.smul_apply]; rw [edgeJumpPoly_smul]
  simp_rw [hjump]
  exact macroPatch_fin2_smul_left part (Finset.range (k + 1)) (tauA * h ^ ((1 - gammaA) : ℤ)) c _ _

lemma macroPatchStabA_smul_right (M : CutMesh2D) (part : MacroElementPartition2D M)
    (h tauA : ℝ) (gammaA : ℤ) (c : ℝ) {k : ℕ} {fam : HDivFamily}
    (u v : VelocitySpace M k fam) :
    macroPatchStabA M part h tauA gammaA u (c • v) =
      c * macroPatchStabA M part h tauA gammaA u v := by
  rw [macroPatchStabA_symm, macroPatchStabA_smul_left, macroPatchStabA_symm]

lemma macroPatchStabB_add_left (M : CutMesh2D) (part : MacroElementPartition2D M)
    (tauB : ℝ) {k : ℕ} {fam : HDivFamily} (u₁ u₂ : VelocitySpace M k fam)
    (q : BrokenPolySpace M (pressureDegree fam k)) :
    macroPatchStabB M part tauB (u₁ + u₂) q =
      macroPatchStabB M part tauB u₁ q + macroPatchStabB M part tauB u₂ q := by
  rw [macroPatchStabB_def, macroPatchStabB_def, macroPatchStabB_def, map_add, Submodule.coe_add]
  exact macroPatch_add_left part (Finset.range (k + 1)) tauB _ _ _

lemma macroPatchStabB_add_right (M : CutMesh2D) (part : MacroElementPartition2D M)
    (tauB : ℝ) {k : ℕ} {fam : HDivFamily} (u : VelocitySpace M k fam)
    (q₁ q₂ : BrokenPolySpace M (pressureDegree fam k)) :
    macroPatchStabB M part tauB u (q₁ + q₂) =
      macroPatchStabB M part tauB u q₁ + macroPatchStabB M part tauB u q₂ := by
  rw [macroPatchStabB_def, macroPatchStabB_def, macroPatchStabB_def, Submodule.coe_add]
  exact macroPatch_add_right part (Finset.range (k + 1)) tauB _ _ _

lemma macroPatchStabB_smul_left (M : CutMesh2D) (part : MacroElementPartition2D M)
    (tauB c : ℝ) {k : ℕ} {fam : HDivFamily} (u : VelocitySpace M k fam)
    (q : BrokenPolySpace M (pressureDegree fam k)) :
    macroPatchStabB M part tauB (c • u) q = c * macroPatchStabB M part tauB u q := by
  rw [macroPatchStabB_def, macroPatchStabB_def, map_smul, SetLike.val_smul]
  exact macroPatch_smul_left part (Finset.range (k + 1)) tauB c _ _

lemma macroPatchStabB_smul_right (M : CutMesh2D) (part : MacroElementPartition2D M)
    (tauB c : ℝ) {k : ℕ} {fam : HDivFamily} (u : VelocitySpace M k fam)
    (q : BrokenPolySpace M (pressureDegree fam k)) :
    macroPatchStabB M part tauB u (c • q) = c * macroPatchStabB M part tauB u q := by
  rw [macroPatchStabB_def, macroPatchStabB_def, SetLike.val_smul]
  exact macroPatch_smul_right part (Finset.range (k + 1)) tauB c _ _

lemma macroPatchStabC_add_left (M : CutMesh2D) (part : MacroElementPartition2D M)
    (tauC : ℝ) {k : ℕ} {fam : HDivFamily} (phi₁ phi₂ : VorticitySpace M k)
    (u : VelocitySpace M k fam) :
    macroPatchStabC M part tauC (phi₁ + phi₂) u =
      macroPatchStabC M part tauC phi₁ u + macroPatchStabC M part tauC phi₂ u := by
  rw [macroPatchStabC_def, macroPatchStabC_def, macroPatchStabC_def]
  have hjump : ∀ e (j : ℕ) (i : Fin 2),
      edgeJumpPoly e (fun T ↦ (discreteCurl (fam := fam) (phi₁ + phi₂)).1 T i) j =
        fun x ↦ edgeJumpPoly e (fun T ↦ (discreteCurl (fam := fam) phi₁).1 T i) j x +
          edgeJumpPoly e (fun T ↦ (discreteCurl (fam := fam) phi₂).1 T i) j x := fun e j i ↦ by
    ext x; simp only [map_add, velocitySpace_add_apply, Pi.add_apply]; rw [edgeJumpPoly_add]
  simp_rw [hjump]
  exact macroPatch_fin2_add_left part (Finset.range (k + 1)) tauC _ _ _
    fun _ _ _ _ _ _ _ ↦ ⟨edgeJumpPoly_continuous _ _ _, edgeJumpPoly_continuous _ _ _,
      edgeJumpPoly_continuous _ _ _⟩

lemma macroPatchStabC_add_right (M : CutMesh2D) (part : MacroElementPartition2D M)
    (tauC : ℝ) {k : ℕ} {fam : HDivFamily} (phi : VorticitySpace M k)
    (u₁ u₂ : VelocitySpace M k fam) :
    macroPatchStabC M part tauC phi (u₁ + u₂) =
      macroPatchStabC M part tauC phi u₁ + macroPatchStabC M part tauC phi u₂ := by
  rw [macroPatchStabC_def, macroPatchStabC_def, macroPatchStabC_def]
  have hjump : ∀ e (j : ℕ) (i : Fin 2),
      edgeJumpPoly e (fun T ↦ (u₁ + u₂).1 T i) j =
        fun x ↦ edgeJumpPoly e (fun T ↦ u₁.1 T i) j x +
          edgeJumpPoly e (fun T ↦ u₂.1 T i) j x := fun e j i ↦ by
    ext x; simp only [velocitySpace_add_apply, Pi.add_apply]; rw [edgeJumpPoly_add]
  simp_rw [hjump]
  exact macroPatch_fin2_add_right part (Finset.range (k + 1)) tauC _ _ _
    fun _ _ _ _ _ _ _ ↦ ⟨edgeJumpPoly_continuous _ _ _, edgeJumpPoly_continuous _ _ _,
      edgeJumpPoly_continuous _ _ _⟩

lemma macroPatchStabC_smul_left (M : CutMesh2D) (part : MacroElementPartition2D M)
    (tauC c : ℝ) {k : ℕ} {fam : HDivFamily} (phi : VorticitySpace M k)
    (u : VelocitySpace M k fam) :
    macroPatchStabC M part tauC (c • phi) u = c * macroPatchStabC M part tauC phi u := by
  rw [macroPatchStabC_def, macroPatchStabC_def]
  have hjump : ∀ e (j : ℕ) (i : Fin 2),
      edgeJumpPoly e (fun T ↦ (discreteCurl (fam := fam) (c • phi)).1 T i) j =
        fun x ↦ c * edgeJumpPoly e (fun T ↦ (discreteCurl (fam := fam) phi).1 T i) j x :=
      fun e j i ↦ by
    ext x; simp only [map_smul, velocitySpace_smul_apply, Pi.smul_apply]; rw [edgeJumpPoly_smul]
  simp_rw [hjump]
  exact macroPatch_fin2_smul_left part (Finset.range (k + 1)) tauC c _ _

lemma macroPatchStabC_smul_right (M : CutMesh2D) (part : MacroElementPartition2D M)
    (tauC c : ℝ) {k : ℕ} {fam : HDivFamily} (phi : VorticitySpace M k)
    (u : VelocitySpace M k fam) :
    macroPatchStabC M part tauC phi (c • u) = c * macroPatchStabC M part tauC phi u := by
  rw [macroPatchStabC_def, macroPatchStabC_def]
  have hjump : ∀ e (j : ℕ) (i : Fin 2),
      edgeJumpPoly e (fun T ↦ (c • u).1 T i) j =
        fun x ↦ c * edgeJumpPoly e (fun T ↦ u.1 T i) j x := fun e j i ↦ by
    ext x; simp only [velocitySpace_smul_apply, Pi.smul_apply]; rw [edgeJumpPoly_smul]
  simp_rw [hjump]
  exact macroPatch_fin2_smul_right part (Finset.range (k + 1)) tauC c _ _

lemma macroPatchStabM_add_left (M : CutMesh2D) (part : MacroElementPartition2D M)
    (tauM : ℝ) {k : ℕ} (w₁ w₂ phi : VorticitySpace M k) :
    macroPatchStabM M part tauM (w₁ + w₂) phi =
      macroPatchStabM M part tauM w₁ phi + macroPatchStabM M part tauM w₂ phi := by
  rw [macroPatchStabM_def, macroPatchStabM_def, macroPatchStabM_def, Submodule.coe_add]
  exact macroPatch_add_left part (Finset.Icc 1 k) tauM _ _ _

lemma macroPatchStabM_add_right (M : CutMesh2D) (part : MacroElementPartition2D M)
    (tauM : ℝ) {k : ℕ} (w phi₁ phi₂ : VorticitySpace M k) :
    macroPatchStabM M part tauM w (phi₁ + phi₂) =
      macroPatchStabM M part tauM w phi₁ + macroPatchStabM M part tauM w phi₂ := by
  rw [macroPatchStabM_symm, macroPatchStabM_add_left,
    macroPatchStabM_symm M part tauM phi₁ w, macroPatchStabM_symm M part tauM phi₂ w]

lemma macroPatchStabM_smul_left (M : CutMesh2D) (part : MacroElementPartition2D M)
    (tauM c : ℝ) {k : ℕ} (w phi : VorticitySpace M k) :
    macroPatchStabM M part tauM (c • w) phi = c * macroPatchStabM M part tauM w phi := by
  rw [macroPatchStabM_def, macroPatchStabM_def, SetLike.val_smul]
  exact macroPatch_smul_left part (Finset.Icc 1 k) tauM c _ _

lemma macroPatchStabM_smul_right (M : CutMesh2D) (part : MacroElementPartition2D M)
    (tauM c : ℝ) {k : ℕ} (w phi : VorticitySpace M k) :
    macroPatchStabM M part tauM w (c • phi) = c * macroPatchStabM M part tauM w phi := by
  rw [macroPatchStabM_symm, macroPatchStabM_smul_left, macroPatchStabM_symm]

lemma macroPatchStabP_add_left (M : CutMesh2D) (part : MacroElementPartition2D M)
    (tauB : ℝ) (k : ℕ) {deg : ℕ} (p₁ p₂ q : BrokenPolySpace M deg) :
    macroPatchStabP M part tauB k (p₁ + p₂) q =
      macroPatchStabP M part tauB k p₁ q + macroPatchStabP M part tauB k p₂ q := by
  rw [macroPatchStabP_def, macroPatchStabP_def, macroPatchStabP_def, Submodule.coe_add]
  exact macroPatch_add_left part (Finset.range (k + 1)) tauB _ _ _

lemma macroPatchStabP_add_right (M : CutMesh2D) (part : MacroElementPartition2D M)
    (tauB : ℝ) (k : ℕ) {deg : ℕ} (p q₁ q₂ : BrokenPolySpace M deg) :
    macroPatchStabP M part tauB k p (q₁ + q₂) =
      macroPatchStabP M part tauB k p q₁ + macroPatchStabP M part tauB k p q₂ := by
  rw [macroPatchStabP_symm, macroPatchStabP_add_left,
    macroPatchStabP_symm M part tauB k q₁ p, macroPatchStabP_symm M part tauB k q₂ p]

lemma macroPatchStabP_smul_left (M : CutMesh2D) (part : MacroElementPartition2D M)
    (tauB : ℝ) (k : ℕ) (c : ℝ) {deg : ℕ} (p q : BrokenPolySpace M deg) :
    macroPatchStabP M part tauB k (c • p) q = c * macroPatchStabP M part tauB k p q := by
  rw [macroPatchStabP_def, macroPatchStabP_def, SetLike.val_smul]
  exact macroPatch_smul_left part (Finset.range (k + 1)) tauB c _ _

lemma macroPatchStabP_smul_right (M : CutMesh2D) (part : MacroElementPartition2D M)
    (tauB : ℝ) (k : ℕ) (c : ℝ) {deg : ℕ} (p q : BrokenPolySpace M deg) :
    macroPatchStabP M part tauB k p (c • q) = c * macroPatchStabP M part tauB k p q := by
  rw [macroPatchStabP_symm, macroPatchStabP_smul_left, macroPatchStabP_symm]

/-! ### 3. Macro-Patch Ghost-Penalty Coercivity (`Section 6.2`) -/

/-- Exact identity between macro-patch `s_b` and macro-patch `s_p` evaluated at
`\mathrm{div}\,\mathbf{u}_h`. -/
theorem macroPatchStabB_eq_macroPatchStabP_discreteDiv (M : CutMesh2D)
    (part : MacroElementPartition2D M) (tauB : ℝ)
    {k : ℕ} {fam : HDivFamily} (u : VelocitySpace M k fam)
    (q : BrokenPolySpace M (pressureDegree fam k)) :
    macroPatchStabB M part tauB u q = macroPatchStabP M part tauB k (discreteDiv u) q := by
  rw [macroPatchStabB_def, macroPatchStabP_def]

lemma macroPatchStabP_nonneg (M : CutMesh2D)
    (part : MacroElementPartition2D M) {tauB : ℝ} (htau : 0 ≤ tauB) (k : ℕ)
    {deg : ℕ} (q : BrokenPolySpace M deg) :
    0 ≤ macroPatchStabP M part tauB k q q := by
  rw [macroPatchStabP_def]
  refine Finset.sum_nonneg fun mac _ ↦ Finset.sum_nonneg fun e _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  exact mul_nonneg htau (patchInner_nonneg e _)

lemma macroPatchStabP_const_right (M : CutMesh2D)
    (part : MacroElementPartition2D M) (tauB : ℝ) (k : ℕ)
    {deg : ℕ} (p : BrokenPolySpace M deg) (c : ℝ) :
    macroPatchStabP M part tauB k p (brokenConstPoly M deg c) = 0 := by
  rw [macroPatchStabP_def]
  refine Finset.sum_eq_zero fun mac _ ↦ Finset.sum_eq_zero fun e he ↦
    Finset.sum_eq_zero fun j _ ↦ ?_
  obtain ⟨_, hpos_mac, hneg_mac⟩ := (mac.mem_intEdges_iff e).mp he
  have hpos := mac.elems_subset_active hpos_mac
  have hneg := mac.elems_subset_active hneg_mac
  have hjump : edgeJumpPoly e (brokenConstPoly M deg c).1 j = 0 := by
    ext x
    simp only [edgeJumpPoly_apply, brokenConstPoly_apply_of_mem c hpos,
      brokenConstPoly_apply_of_mem c hneg, Pi.zero_apply]
    cases j with
    | zero => simp [polyIterDirDeriv_zero]
    | succ j => simp [polyIterDirDeriv_C_succ]
  rw [hjump, patchInner_zero_right, mul_zero]

lemma macroPatchStabB_const_right (M : CutMesh2D)
    (part : MacroElementPartition2D M) (tauB : ℝ)
    {k : ℕ} {fam : HDivFamily} (u : VelocitySpace M k fam) (c : ℝ) :
    macroPatchStabB M part tauB u (brokenConstPoly M (pressureDegree fam k) c) = 0 := by
  rw [macroPatchStabB_eq_macroPatchStabP_discreteDiv]
  exact macroPatchStabP_const_right M part tauB k (discreteDiv u) c

/-- Macro-patch ghost-penalty coercivity (`Section 6.2`): if `\tau_b > 0` and
`q_h \in Q_{\hat{k},h}` satisfies `\|q_h\|_\Omega^2 + s_p^{\mathrm{macro}}(q_h, q_h) \le 0`,
then `q_h = 0` on every active element `T \in \mathcal{T}_h`. -/
theorem brokenPoly_eq_zero_on_active_of_norm_add_macroPatchStabP_le_zero {M : CutMesh2D}
    (part : MacroElementPartition2D M) {tauB : ℝ} (htau : 0 < tauB) (k : ℕ)
    {deg : ℕ} (q : BrokenPolySpace M deg)
    (hle : (∑ T ∈ M.activeElems,
        ∫ x in T.closedInterior ∩ M.omega, evalPoly2 (q.1 T) x * evalPoly2 (q.1 T) x) +
      macroPatchStabP M part tauB k q q ≤ 0) :
    ∀ T ∈ M.activeElems, q.1 T = 0 := by
  have hsum_nonneg : 0 ≤ ∑ T ∈ M.activeElems,
      ∫ x in T.closedInterior ∩ M.omega, evalPoly2 (q.1 T) x * evalPoly2 (q.1 T) x := by
    refine Finset.sum_nonneg fun T _ ↦ ?_
    exact setIntegral_nonneg
      ((FiniteElement.isCompact_closedInterior T).measurableSet.inter M.omega_open.measurableSet)
      fun x _ ↦ mul_self_nonneg _
  have hstab_nonneg : 0 ≤ macroPatchStabP M part tauB k q q :=
    macroPatchStabP_nonneg M part htau.le k q
  have hsum_zero : ∑ T ∈ M.activeElems,
      ∫ x in T.closedInterior ∩ M.omega, evalPoly2 (q.1 T) x * evalPoly2 (q.1 T) x = 0 := by
    linarith
  intro T hT
  have hint_T :
      ∫ x in T.closedInterior ∩ M.omega, evalPoly2 (q.1 T) x * evalPoly2 (q.1 T) x = 0 := by
    exact (Finset.sum_eq_zero_iff_of_nonneg fun T' _ ↦
      setIntegral_nonneg
        ((FiniteElement.isCompact_closedInterior T').measurableSet.inter
          M.omega_open.measurableSet)
        fun x _ ↦ mul_self_nonneg _).mp hsum_zero T hT
  exact activeElem_eq_zero_of_l2NormSq_eq_zero q hT hint_T

end Papers.arxiv_2304_14230
