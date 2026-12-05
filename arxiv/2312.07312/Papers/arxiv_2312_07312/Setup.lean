module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar Castillo-Felisola, Bastian Grez, Jose
   Perdiguero, Aureliano Skirzewski, "Inflationary scenarios in an effective polynomial affine
   model of gravity", arXiv:2312.07312 (v1), https://arxiv.org/abs/2312.07312. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import PaperLib.Geometry.Riemannian.HarmonicCurvature
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion

import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Simplified Polynomial Affine Gravity Setup, Codazzi Reduction, and Solution Hierarchy

Mathematical setup from Section 2 (`sec:setup`) and Section 4 (`eq:solution-spaces`) of
*Inflationary scenarios in an effective polynomial affine model of gravity* (`arXiv:2312.07312v1`).

## Main declarations

- **Connection decomposition (`eq:conn`)**: `symmPartBilin`, `antisymmPartBilin`, `traceFormBilin`,
  `tracePartBilin`, `traceFreeAntisymmBilin`, `bilin_eq_irreducible_decomp`,
  `irreducible_decomp_unique`, `symmPartConn`, `covariantDerivative_eq_symm_add_torsion`.
- **4D Levi-Civita symbols & field equations (`eq:epsilon-to-delta`, `eq:simple_model_feqs`,
  `eq:feqs-codazzi-form`, `eq:our-codazzi`)**: `eps4`, `eps4_zero_one_two_three`,
  `eps4_contract_two`, `eps4_mul_eps4`, `codazziTensorS`,
  `simpleModelFieldEq_iff_codazzi`.
- **Codazzi bilinear forms & solution hierarchy (`eq:solution-spaces`)**: `IsCodazziBilin`,
  `isParallelBilin_of_eq_zero`, `isCodazziBilin_of_isParallelBilin`,
  `hasCodazziRicci_iff_isCodazziBilin`, `hasHarmonicCurvature_iff_isCodazziBilin_ricci`.

## Source correspondence

- `aff_inflation.tex`:
  - `eq:conn` (`aff_inflation.tex:148`): irreducible decomposition of an affine connection.
  - `eq:simple_model_feqs` (`aff_inflation.tex:216`), `eq:scaled-volume` (`:226`),
    `eq:epsilon-to-delta` (`:233`), `eq:feqs-codazzi-form` (`:238`), `eq:our-codazzi` (`:243`).
  - `sec:setup` (`aff_inflation.tex:247`) & `eq:solution-spaces` (`:689`): Codazzi/harmonic
    curvature equivalence and inclusion $\mathcal{M}_{(i)}(T) \subseteq \mathcal{M}_{(ii)}(T)
    \subseteq \mathcal{M}_{(iii)}(T)$.

## Formalization Notes

None.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold TauCeti.Manifold VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2312_07312

/-! ### 1. Irreducible Decomposition of Affine Connections (`eq:conn`) -/

section ConnectionDecomposition

section LinearAlgebra

section BasicBilin

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Symmetric part $\frac{1}{2}(D(u, v) + D(v, u))$ of a bilinear endomorphism `D`. -/
def symmPartBilin (D : V →L[ℝ] V →L[ℝ] V) : V →L[ℝ] V →L[ℝ] V :=
  (1 / 2 : ℝ) • (D + D.flip)

theorem symmPartBilin_def (D : V →L[ℝ] V →L[ℝ] V) :
    symmPartBilin D = (1 / 2 : ℝ) • (D + D.flip) := by rfl

@[simp, grind =]
theorem symmPartBilin_apply (D : V →L[ℝ] V →L[ℝ] V) (u v : V) :
    symmPartBilin D u v = (1 / 2 : ℝ) • (D u v + D v u) := by rfl

theorem symmPartBilin_comm (D : V →L[ℝ] V →L[ℝ] V) (u v : V) :
    symmPartBilin D u v = symmPartBilin D v u := by
  simp [add_comm]

/-- Antisymmetric part $\frac{1}{2}(D(u, v) - D(v, u))$ of a bilinear endomorphism `D`. -/
def antisymmPartBilin (D : V →L[ℝ] V →L[ℝ] V) : V →L[ℝ] V →L[ℝ] V :=
  (1 / 2 : ℝ) • (D - D.flip)

theorem antisymmPartBilin_def (D : V →L[ℝ] V →L[ℝ] V) :
    antisymmPartBilin D = (1 / 2 : ℝ) • (D - D.flip) := by rfl

@[simp, grind =]
theorem antisymmPartBilin_apply (D : V →L[ℝ] V →L[ℝ] V) (u v : V) :
    antisymmPartBilin D u v = (1 / 2 : ℝ) • (D u v - D v u) := by rfl

theorem antisymmPartBilin_antisymm (D : V →L[ℝ] V →L[ℝ] V) (u v : V) :
    antisymmPartBilin D u v = -antisymmPartBilin D v u := by
  simp only [antisymmPartBilin_apply, ← smul_neg, neg_sub]

/-- Pure-trace antisymmetric $(1,2)$-tensor induced by a covector $\alpha$:
$(u, v) \mapsto \alpha(u)\, v - \alpha(v)\, u$. -/
def pureTraceAntisymm (α : V →L[ℝ] ℝ) : V →L[ℝ] V →L[ℝ] V :=
  ContinuousLinearMap.smulRight α (ContinuousLinearMap.id ℝ V) -
    (ContinuousLinearMap.smulRight α (ContinuousLinearMap.id ℝ V)).flip

@[simp, grind =]
theorem pureTraceAntisymm_apply (α : V →L[ℝ] ℝ) (u v : V) :
    pureTraceAntisymm α u v = α u • v - α v • u := by rfl

end BasicBilin

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

private def torsionTraceLinear (T : V →L[ℝ] V →L[ℝ] V) : V →ₗ[ℝ] ℝ where
  toFun v := LinearMap.trace ℝ V (T v).toLinearMap
  map_add' v₁ v₂ := by
    have : (T (v₁ + v₂)).toLinearMap = (T v₁).toLinearMap + (T v₂).toLinearMap := by
      ext w; simp
    rw [this, map_add]
  map_smul' c v := by
    have : (T (c • v)).toLinearMap = c • (T v).toLinearMap := by
      ext w; simp
    rw [this, map_smul, RingHom.id_apply]

/-- Contraction covector $v \mapsto \mathrm{tr}(w \mapsto T(v, w))$ of a bilinear
endomorphism `T`. -/
def torsionTraceCovector (T : V →L[ℝ] V →L[ℝ] V) : V →L[ℝ] ℝ :=
  (torsionTraceLinear T).toContinuousLinearMap

@[simp, grind =]
theorem torsionTraceCovector_apply (T : V →L[ℝ] V →L[ℝ] V) (v : V) :
    torsionTraceCovector T v = LinearMap.trace ℝ V (T v).toLinearMap := by rfl

private theorem trace_pureTraceAntisymm (α : V →L[ℝ] ℝ) (v : V) :
    LinearMap.trace ℝ V (pureTraceAntisymm α v).toLinearMap =
      ((Module.finrank ℝ V : ℝ) - 1) * α v := by
  have hL : (pureTraceAntisymm α v).toLinearMap =
      α v • LinearMap.id - (α : V →ₗ[ℝ] ℝ).smulRight v := by
    ext w
    simp [pureTraceAntisymm_apply]
  rw [hL, map_sub, map_smul, LinearMap.trace_id, LinearMap.trace_smulRight, smul_eq_mul]
  change α v * (Module.finrank ℝ V : ℝ) - α v = ((Module.finrank ℝ V : ℝ) - 1) * α v
  ring

/-- Normalized trace 1-form $\mathcal{A}$ in the irreducible decomposition (`eq:conn`):
$\mathcal{A}(v) = \frac{1}{n - 1} \mathrm{tr}(w \mapsto T_{\mathrm{asym}}(v, w))$. -/
def traceFormBilin (D : V →L[ℝ] V →L[ℝ] V) : V →L[ℝ] ℝ :=
  (1 / ((Module.finrank ℝ V : ℝ) - 1)) • torsionTraceCovector (antisymmPartBilin D)

/-- Pure-trace part `pureTraceAntisymm (traceFormBilin D)` of `D`. -/
def tracePartBilin (D : V →L[ℝ] V →L[ℝ] V) : V →L[ℝ] V →L[ℝ] V :=
  pureTraceAntisymm (traceFormBilin D)

/-- Trace-free antisymmetric torsion part $\mathcal{B}$ of `D` (`eq:conn`). -/
def traceFreeAntisymmBilin (D : V →L[ℝ] V →L[ℝ] V) : V →L[ℝ] V →L[ℝ] V :=
  antisymmPartBilin D - tracePartBilin D

theorem traceFreeAntisymmBilin_antisymm (D : V →L[ℝ] V →L[ℝ] V) (u v : V) :
    traceFreeAntisymmBilin D u v = -traceFreeAntisymmBilin D v u := by
  simp only [traceFreeAntisymmBilin, tracePartBilin, sub_apply,
    antisymmPartBilin_apply, pureTraceAntisymm_apply]
  module

theorem trace_traceFreeAntisymmBilin (hdim : 2 ≤ Module.finrank ℝ V)
    (D : V →L[ℝ] V →L[ℝ] V) (v : V) :
    LinearMap.trace ℝ V (traceFreeAntisymmBilin D v).toLinearMap = 0 := by
  have hne : (Module.finrank ℝ V : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ Module.finrank ℝ V := by exact_mod_cast hdim
    linarith
  have hsub : (traceFreeAntisymmBilin D v).toLinearMap =
      (antisymmPartBilin D v).toLinearMap - (tracePartBilin D v).toLinearMap := by
    ext w; rfl
  rw [hsub, map_sub, tracePartBilin, trace_pureTraceAntisymm, traceFormBilin]
  simp only [smul_apply, smul_eq_mul, torsionTraceCovector_apply]
  field_simp [hne]
  ring

/-- **Irreducible decomposition of a $(1,2)$-tensor** (`eq:conn`):
$D = D_{\mathrm{sym}} + \mathcal{A}_{[\mu}\delta^\lambda_{\rho]} + \mathcal{B}$,
where $D_{\mathrm{sym}}$ is symmetric, the middle term is pure trace, and $\mathcal{B}$ is
antisymmetric and trace-free. -/
theorem bilin_eq_irreducible_decomp (D : V →L[ℝ] V →L[ℝ] V) :
    D = symmPartBilin D + tracePartBilin D + traceFreeAntisymmBilin D := by
  ext u v
  simp only [add_apply, symmPartBilin_apply, traceFreeAntisymmBilin,
    sub_apply, antisymmPartBilin_apply]
  module

/-- **Uniqueness of the irreducible decomposition** (`eq:conn`): if $D = S + \Pi_\alpha + B$
with $S$ symmetric, $\Pi_\alpha$ pure-trace antisymmetric, and $B$ antisymmetric and trace-free,
then $S = \mathrm{symmPartBilin}\,D$, $\alpha = \mathrm{traceFormBilin}\,D$, and
$B = \mathrm{traceFreeAntisymmBilin}\,D$ (assuming $\dim V \ge 2$). -/
theorem irreducible_decomp_unique (hdim : 2 ≤ Module.finrank ℝ V)
    {D S B : V →L[ℝ] V →L[ℝ] V} {α : V →L[ℝ] ℝ}
    (hD : D = S + pureTraceAntisymm α + B)
    (hS : ∀ u v, S u v = S v u)
    (hB : ∀ u v, B u v = -B v u)
    (hBtr : ∀ v, LinearMap.trace ℝ V (B v).toLinearMap = 0) :
    S = symmPartBilin D ∧ α = traceFormBilin D ∧ B = traceFreeAntisymmBilin D := by
  have hS_eq : S = symmPartBilin D := by
    ext u v
    have h1 := congr($hD u v)
    have h2 := congr($hD v u)
    simp only [add_apply, pureTraceAntisymm_apply] at h1 h2
    rw [hS v u, hB v u] at h2
    simp only [symmPartBilin_apply, h1, h2]
    module
  have hasym : antisymmPartBilin D = pureTraceAntisymm α + B := by
    ext u v
    have h1 := congr($hD u v)
    have h2 := congr($hD v u)
    simp only [add_apply, pureTraceAntisymm_apply] at h1 h2
    rw [hS v u, hB v u] at h2
    simp only [antisymmPartBilin_apply, add_apply, pureTraceAntisymm_apply, h1, h2]
    module
  have hne : (Module.finrank ℝ V : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ Module.finrank ℝ V := by exact_mod_cast hdim
    linarith
  have hα_eq : α = traceFormBilin D := by
    ext v
    have htr : LinearMap.trace ℝ V (antisymmPartBilin D v).toLinearMap =
        LinearMap.trace ℝ V ((pureTraceAntisymm α v).toLinearMap + (B v).toLinearMap) := by
      congr 1; ext w; exact congr($(hasym) v w)
    rw [map_add, trace_pureTraceAntisymm, hBtr v, add_zero] at htr
    simp only [traceFormBilin, smul_apply, torsionTraceCovector_apply, smul_eq_mul, htr]
    field_simp [hne]
  have hB_eq : B = traceFreeAntisymmBilin D := by
    rw [traceFreeAntisymmBilin, hasym, tracePartBilin, ← hα_eq]
    abel
  exact ⟨hS_eq, hα_eq, hB_eq⟩

end LinearAlgebra

section ManifoldConn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]

/-- Symmetric (torsion-free) part $\Gamma = \tilde{\Gamma}_{(\cdot)}$ of any covariant derivative
on $TM$, obtained by adding $\frac{1}{2} T_{\tilde{\Gamma}}$ (`eq:conn`). -/
def symmPartConn (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) :
    CovariantDerivative I E (TangentSpace I : M → Type _) :=
  cov.addOneForm (fun x ↦ (1 / 2 : ℝ) • cov.torsion x)

/-- The symmetric part `symmPartConn cov` is torsion-free. -/
theorem torsion_symmPartConn (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) :
    (symmPartConn cov).torsion = 0 := by
  rw [CovariantDerivative.torsion_eq_zero_iff]
  intro X Y x hX hY
  have htor := cov.torsion_apply hX hY
  have hasym := cov.torsion_antisymm (X x) (Y x)
  simp only [symmPartConn, CovariantDerivative.addOneForm_apply, add_apply, smul_apply]
  calc (cov Y x (X x) + (1 / 2 : ℝ) • cov.torsion x (Y x) (X x)) -
        (cov X x (Y x) + (1 / 2 : ℝ) • cov.torsion x (X x) (Y x))
      = (cov Y x (X x) - cov X x (Y x)) - cov.torsion x (X x) (Y x) := by
          rw [hasym]; module
    _ = mlieBracket I X Y x := by rw [htor]; abel

/-- Pull back a bilinear endomorphism on `TangentSpace I x` to the model space `E`. -/
def toModelBilin (x : M)
    (T : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x) :
    E →L[ℝ] E →L[ℝ] E :=
  let e := tangentSpaceCastModel I x
  { toFun u := e.toContinuousLinearMap ∘L T (e.symm u) ∘L e.symm.toContinuousLinearMap
    map_add' u₁ u₂ := by ext v; simp
    map_smul' c u := by ext v; simp
    cont := LinearMap.continuous_of_finiteDimensional
      ({ toFun u := e.toContinuousLinearMap ∘L T (e.symm u) ∘L e.symm.toContinuousLinearMap
         map_add' u₁ u₂ := by ext v; simp
         map_smul' c u := by ext v; simp } : E →ₗ[ℝ] E →L[ℝ] E) }

omit [IsManifold I 2 M] in
@[simp, grind =]
theorem toModelBilin_apply (x : M)
    (T : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x) (u v : E) :
    toModelBilin x T u v =
      tangentSpaceCastModel I x (T ((tangentSpaceCastModel I x).symm u)
        ((tangentSpaceCastModel I x).symm v)) := by rfl

/-- Push forward a bilinear endomorphism on the model space `E` to `TangentSpace I x`. -/
def ofModelBilin (x : M) (T : E →L[ℝ] E →L[ℝ] E) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x :=
  let e := tangentSpaceCastModel I x
  let _ : FiniteDimensional ℝ (TangentSpace I x) := e.symm.toLinearEquiv.finiteDimensional
  { toFun u := e.symm.toContinuousLinearMap ∘L T (e u) ∘L e.toContinuousLinearMap
    map_add' u₁ u₂ := by ext v; simp
    map_smul' c u := by ext v; simp
    cont := LinearMap.continuous_of_finiteDimensional
      ({ toFun u := e.symm.toContinuousLinearMap ∘L T (e u) ∘L e.toContinuousLinearMap
         map_add' u₁ u₂ := by ext v; simp
         map_smul' c u := by ext v; simp } : TangentSpace I x →ₗ[ℝ]
           TangentSpace I x →L[ℝ] TangentSpace I x) }

omit [IsManifold I 2 M] in
@[simp, grind =]
theorem ofModelBilin_apply (x : M) (T : E →L[ℝ] E →L[ℝ] E) (u v : TangentSpace I x) :
    ofModelBilin x T u v =
      (tangentSpaceCastModel I x).symm (T (tangentSpaceCastModel I x u)
        (tangentSpaceCastModel I x v)) := by rfl

omit [IsManifold I 2 M] in
private lemma ofModelBilin_toModelBilin (x : M)
    (T : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x) :
    ofModelBilin x (toModelBilin x T) = T := by
  ext u v
  simp

/-- **Affine connection decomposition (`eq:conn`)**: every covariant derivative `cov` on `TM`
decomposes into its torsion-free symmetric part `symmPartConn cov` plus a trace torsion term and
a trace-free antisymmetric torsion tensor $\mathcal{B}$ (computed on the model fiber `E` via
`tangentSpaceCastModel I x`). -/
theorem covariantDerivative_eq_symm_add_torsion
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (x : M) :
    let T := toModelBilin x (-(1 / 2 : ℝ) • cov.torsion x)
    cov = (symmPartConn cov).addOneForm
        (fun y ↦ ofModelBilin y
          (tracePartBilin (toModelBilin y (-(1 / 2 : ℝ) • cov.torsion y)) +
            traceFreeAntisymmBilin (toModelBilin y (-(1 / 2 : ℝ) • cov.torsion y)))) ∧
      (symmPartConn cov).IsTorsionFree ∧
      (∀ u v, traceFreeAntisymmBilin T u v = -traceFreeAntisymmBilin T v u) ∧
      (∀ v, LinearMap.trace ℝ E (traceFreeAntisymmBilin T v).toLinearMap = 0) := by
  refine ⟨?_, ?_, traceFreeAntisymmBilin_antisymm _, trace_traceFreeAntisymmBilin hdim _⟩
  · ext σ y v
    simp only [symmPartConn, CovariantDerivative.addOneForm_apply, add_apply, smul_apply]
    have hT := bilin_eq_irreducible_decomp (toModelBilin y (-(1 / 2 : ℝ) • cov.torsion y))
    have hsymm : symmPartBilin (toModelBilin y (-(1 / 2 : ℝ) • cov.torsion y)) = 0 := by
      ext u w
      simp only [symmPartBilin_apply, toModelBilin_apply, smul_apply, zero_apply]
      rw [cov.torsion_antisymm]
      simp only [map_neg, smul_neg, neg_add_cancel, smul_zero]
    rw [hsymm, zero_add] at hT
    have hback := congrArg (ofModelBilin (I := I) y) hT
    rw [ofModelBilin_toModelBilin (I := I)] at hback
    have hval := congr($hback (σ y) v)
    simp only [smul_apply] at hval
    rw [← hval]
    module
  · exact (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero _).mpr
      (torsion_symmPartConn cov)

end ManifoldConn

end ConnectionDecomposition

/-! ### 2. 4D Levi-Civita Symbols (`eq:epsilon-to-delta`) and Field Equation Reduction -/

section EpsilonDeltaAndFieldEq

private def signDiff4 (x y : Fin 4) : ℤ :=
  if x < y then 1 else if y < x then -1 else 0

private lemma signDiff4_swap (x y : Fin 4) : signDiff4 y x = -signDiff4 x y := by
  fin_cases x <;> fin_cases y <;> rfl

/-- Integer 4D Levi-Civita symbol $\mathfrak{E}^{ijkl} \in \{-1, 0, 1\}$, defined via the
inversion-sign product $\prod_{p < q} \mathrm{sgn}(i_q - i_p)$. -/
def eps4Int (a b c d : Fin 4) : ℤ :=
  signDiff4 a b * signDiff4 a c * signDiff4 a d * signDiff4 b c * signDiff4 b d * signDiff4 c d

/-- Real 4D Levi-Civita tensor density symbol $\mathfrak{E}^{ijkl} = \mathfrak{e}_{ijkl}$. -/
def eps4 (a b c d : Fin 4) : ℝ := (eps4Int a b c d : ℝ)

theorem eps4_def (a b c d : Fin 4) : eps4 a b c d = (eps4Int a b c d : ℝ) := by rfl

@[simp, grind =]
theorem eps4_zero_one_two_three : eps4 0 1 2 3 = 1 := by
  rw [eps4_def]
  norm_num [eps4Int, signDiff4]

private lemma eps4Int_swap_01 (a b c d : Fin 4) : eps4Int b a c d = -eps4Int a b c d := by
  simp only [eps4Int, signDiff4_swap b a]
  ring

private lemma eps4Int_swap_12 (a b c d : Fin 4) : eps4Int a c b d = -eps4Int a b c d := by
  simp only [eps4Int, signDiff4_swap c b]
  ring

private lemma eps4Int_swap_23 (a b c d : Fin 4) : eps4Int a b d c = -eps4Int a b c d := by
  simp only [eps4Int, signDiff4_swap d c]
  ring

theorem eps4_swap_01 (a b c d : Fin 4) : eps4 b a c d = -eps4 a b c d := by
  rw [eps4_def, eps4Int_swap_01, Int.cast_neg, ← eps4_def]

theorem eps4_swap_12 (a b c d : Fin 4) : eps4 a c b d = -eps4 a b c d := by
  rw [eps4_def, eps4Int_swap_12, Int.cast_neg, ← eps4_def]

theorem eps4_swap_23 (a b c d : Fin 4) : eps4 a b d c = -eps4 a b c d := by
  rw [eps4_def, eps4Int_swap_23, Int.cast_neg, ← eps4_def]

private lemma eps4Int_contract_two (μ α β γ : Fin 4) :
    ∑ ν : Fin 4, ∑ ρ : Fin 4, eps4Int μ ν ρ α * eps4Int β γ ν ρ =
      2 * ((if μ = β then (1 : ℤ) else 0) * (if α = γ then 1 else 0) -
        (if μ = γ then 1 else 0) * (if α = β then 1 else 0)) := by
  fin_cases μ <;> fin_cases α <;> (revert β γ; decide)

/-- Two-index contraction of 4D Levi-Civita symbols (`eq:epsilon-to-delta` reduced form):
$\mathfrak{E}^{\mu\nu\rho\alpha}\mathfrak{e}_{\beta\gamma\nu\rho} =
2(\delta^\mu_\beta \delta^\alpha_\gamma - \delta^\mu_\gamma \delta^\alpha_\beta)$. -/
theorem eps4_contract_two (μ α β γ : Fin 4) :
    ∑ ν : Fin 4, ∑ ρ : Fin 4, eps4 μ ν ρ α * eps4 β γ ν ρ =
      2 * ((if μ = β then (1 : ℝ) else 0) * (if α = γ then 1 else 0) -
        (if μ = γ then 1 else 0) * (if α = β then 1 else 0)) := by
  have h := congrArg (Int.cast : ℤ → ℝ) (eps4Int_contract_two μ α β γ)
  push_cast [eps4_def] at h ⊢
  simpa only [apply_ite (Int.cast : ℤ → ℝ), Int.cast_one, Int.cast_zero] using h

private lemma eps4Int_eq_det (a b c d : Fin 4) :
    eps4Int a b c d =
      (Matrix.of fun i j : Fin 4 ↦ if ![a, b, c, d] i = j then (1 : ℤ) else 0).det := by
  fin_cases a <;> fin_cases b <;> (revert c d; decide)

private lemma eps4Int_mul_eps4Int (α β γ δ μ ν l ρ : Fin 4) :
    eps4Int α β γ δ * eps4Int μ ν l ρ =
      (Matrix.of fun i j : Fin 4 ↦
        if ![α, β, γ, δ] i = ![μ, ν, l, ρ] j then (1 : ℤ) else 0).det := by
  rw [eps4Int_eq_det α β γ δ, eps4Int_eq_det μ ν l ρ]
  conv_lhs => rhs; rw [← Matrix.det_transpose]
  rw [← Matrix.det_mul]
  congr 1
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- **Full 4D epsilon-delta identity** (`eq:epsilon-to-delta`):
$\mathfrak{E}^{\alpha\beta\gamma\delta}\mathfrak{e}_{\mu\nu\lambda\rho}
= \det(\delta^{[\alpha}_\mu \cdots \delta^{\delta]}_\rho)
= 4!\,\delta^\alpha_{[\mu}\delta^\beta_\nu\delta^\gamma_\lambda\delta^\delta_{\rho]}$. -/
theorem eps4_mul_eps4 (α β γ δ μ ν l ρ : Fin 4) :
    eps4 α β γ δ * eps4 μ ν l ρ =
      (Matrix.of fun i j : Fin 4 ↦
        if ![α, β, γ, δ] i = ![μ, ν, l, ρ] j then (1 : ℝ) else 0).det := by
  have h := congrArg (Int.cast : ℤ → ℝ) (eps4Int_mul_eps4Int α β γ δ μ ν l ρ)
  rw [Int.cast_mul, ← eps4_def, ← eps4_def] at h
  rw [h, Int.cast_det]
  congr 1
  ext i j
  simp [apply_ite]

/-- The effective tensor $\mathcal{S}_{\nu\gamma}$ (`eq:our-codazzi`, `aff_inflation.tex:243`):
$\mathcal{S}_{\nu\gamma} = (\mathcal{R}_{\nu\gamma} - C \partial_\nu \phi \partial_\gamma \phi)
/ \mathcal{V}(\phi)$. -/
def codazziTensorS (ricci : Fin 4 → Fin 4 → ℝ) (dphi : Fin 4 → ℝ)
    (C V : ℝ) (ν γ : Fin 4) : ℝ :=
  (ricci ν γ - C * dphi ν * dphi γ) / V

theorem codazziTensorS_def (ricci : Fin 4 → Fin 4 → ℝ) (dphi : Fin 4 → ℝ)
    (C V : ℝ) (ν γ : Fin 4) :
    codazziTensorS ricci dphi C V ν γ = (ricci ν γ - C * dphi ν * dphi γ) / V := by rfl

@[simp, grind =]
theorem codazziTensorS_apply (ricci : Fin 4 → Fin 4 → ℝ) (dphi : Fin 4 → ℝ)
    (C V : ℝ) (ν γ : Fin 4) :
    codazziTensorS ricci dphi C V ν γ = (ricci ν γ - C * dphi ν * dphi γ) / V := by rfl

private lemma eps4_swap24 (c α μ θ : Fin 4) : eps4 c θ μ α = -eps4 c α μ θ := by
  have h1 := eps4_swap_23 c θ μ α
  have h2 := eps4_swap_12 c θ α μ
  have h3 := eps4_swap_23 c α θ μ
  linarith

private lemma eps4_perm_shift (α ν ρ μ : Fin 4) : eps4 α ν ρ μ = -eps4 μ ν ρ α := by
  have h1 := eps4_swap_01 α ν ρ μ
  have h2 := eps4_swap_12 ν α ρ μ
  have h3 := eps4_swap_23 ν ρ α μ
  have h4 := eps4_swap_12 ν ρ μ α
  have h5 := eps4_swap_01 ν μ ρ α
  linarith

/-- **Field-equation equivalence (`eq:simple_model_feqs` ↔ `eq:feqs-codazzi-form`)**:
When the symmetric Ricci tensor satisfies $\mathcal{R}_{\alpha\theta} = \mathcal{R}_{\theta\alpha}$
and $\mathrm{d}V = \mathfrak{E} / \mathcal{V}(\phi)$ is parallel modulo the $\mathcal{V}(\phi)$
scaling (`∇ E = 0`), the simplified-model field equation (`eq:simple_model_feqs`) holds if and
only if $\mathcal{S}$ satisfies the Codazzi condition $\nabla_{[\beta} \mathcal{S}_{\gamma]\lambda}
= 0$ (`eq:feqs-codazzi-form`). Here `nablaS μ α λ` represents
$\nabla_\mu \mathcal{S}_{\alpha\lambda}$ and `nablaR μ α θ` represents
$\nabla_\mu (\mathcal{R}_{\alpha\theta} / \mathcal{V}(\phi))$. -/
theorem simpleModelFieldEq_iff_codazzi
    (nablaS : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (nablaR : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hRsym : ∀ μ α θ, nablaR μ α θ = nablaR μ θ α) :
    (∀ ν ρ l : Fin 4,
      ∑ μ : Fin 4, ∑ α : Fin 4,
        (-(nablaS μ α l) * eps4 μ ν ρ α +
          (2 / 3 : ℝ) * ∑ θ : Fin 4, nablaR μ α θ *
            ((1 / 2 : ℝ) * ((if ν = l then 1 else 0) * eps4 ρ α μ θ -
              (if ρ = l then 1 else 0) * eps4 ν α μ θ))) = 0) ↔
      (∀ β γ l : Fin 4, nablaS β γ l = nablaS γ β l) := by
  have hvan : ∀ μ ν ρ l : Fin 4,
      ∑ α : Fin 4, ∑ θ : Fin 4, nablaR μ α θ *
        ((1 / 2 : ℝ) * ((if ν = l then 1 else 0) * eps4 ρ α μ θ -
          (if ρ = l then 1 else 0) * eps4 ν α μ θ)) = 0 := by
    intro μ ν ρ l
    have h1 : ∀ c : Fin 4, ∑ α : Fin 4, ∑ θ : Fin 4, nablaR μ α θ * eps4 c α μ θ = 0 := by
      intro c
      have hswap :
          ∑ α : Fin 4, ∑ θ : Fin 4, nablaR μ α θ * eps4 c α μ θ =
            -(∑ α : Fin 4, ∑ θ : Fin 4, nablaR μ α θ * eps4 c α μ θ) := by
        calc ∑ α : Fin 4, ∑ θ : Fin 4, nablaR μ α θ * eps4 c α μ θ
            = ∑ θ : Fin 4, ∑ α : Fin 4, nablaR μ α θ * eps4 c α μ θ := Finset.sum_comm
          _ = ∑ α : Fin 4, ∑ θ : Fin 4, nablaR μ θ α * eps4 c θ μ α := rfl
          _ = ∑ α : Fin 4, ∑ θ : Fin 4, nablaR μ α θ * (-eps4 c α μ θ) := by
              refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun θ _ ↦ ?_
              rw [hRsym μ θ α, eps4_swap24 c α μ θ]
          _ = -(∑ α : Fin 4, ∑ θ : Fin 4, nablaR μ α θ * eps4 c α μ θ) := by
              simp [mul_neg, Finset.sum_neg_distrib]
      linarith
    have hexp :
        ∑ α : Fin 4, ∑ θ : Fin 4, nablaR μ α θ *
          ((1 / 2 : ℝ) * ((if ν = l then 1 else 0) * eps4 ρ α μ θ -
            (if ρ = l then 1 else 0) * eps4 ν α μ θ)) =
          ((1 / 2 : ℝ) * (if ν = l then 1 else 0)) *
            (∑ α : Fin 4, ∑ θ : Fin 4, nablaR μ α θ * eps4 ρ α μ θ) -
          ((1 / 2 : ℝ) * (if ρ = l then 1 else 0)) *
            (∑ α : Fin 4, ∑ θ : Fin 4, nablaR μ α θ * eps4 ν α μ θ) := by
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun θ _ ↦ by ring
    rw [hexp, h1 ρ, h1 ν]
    ring
  have hsimp :
      (∀ ν ρ l : Fin 4,
        ∑ μ : Fin 4, ∑ α : Fin 4,
          (-(nablaS μ α l) * eps4 μ ν ρ α +
            (2 / 3 : ℝ) * ∑ θ : Fin 4, nablaR μ α θ *
              ((1 / 2 : ℝ) * ((if ν = l then 1 else 0) * eps4 ρ α μ θ -
                (if ρ = l then 1 else 0) * eps4 ν α μ θ))) = 0) ↔
        (∀ ν ρ l : Fin 4, ∑ μ : Fin 4, ∑ α : Fin 4, nablaS μ α l * eps4 μ ν ρ α = 0) := by
    refine forall₃_congr fun ν ρ l ↦ ?_
    have hsplit :
        ∑ μ : Fin 4, ∑ α : Fin 4,
          (-(nablaS μ α l) * eps4 μ ν ρ α +
            (2 / 3 : ℝ) * ∑ θ : Fin 4, nablaR μ α θ *
              ((1 / 2 : ℝ) * ((if ν = l then 1 else 0) * eps4 ρ α μ θ -
                (if ρ = l then 1 else 0) * eps4 ν α μ θ))) =
          -(∑ μ : Fin 4, ∑ α : Fin 4, nablaS μ α l * eps4 μ ν ρ α) +
            (2 / 3 : ℝ) * ∑ μ : Fin 4, ∑ α : Fin 4, ∑ θ : Fin 4, nablaR μ α θ *
              ((1 / 2 : ℝ) * ((if ν = l then 1 else 0) * eps4 ρ α μ θ -
                (if ρ = l then 1 else 0) * eps4 ν α μ θ)) := by
      simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, neg_mul, Finset.mul_sum]
    rw [hsplit]
    have h0 : ∑ μ : Fin 4, ∑ α : Fin 4, ∑ θ : Fin 4, nablaR μ α θ *
        ((1 / 2 : ℝ) * ((if ν = l then 1 else 0) * eps4 ρ α μ θ -
          (if ρ = l then 1 else 0) * eps4 ν α μ θ)) = 0 :=
      Finset.sum_eq_zero fun μ _ ↦ hvan μ ν ρ l
    rw [h0, mul_zero, add_zero, neg_eq_zero]
  rw [hsimp]
  constructor
  · intro h β γ l
    have hcon := calc
      ∑ ν : Fin 4, ∑ ρ : Fin 4,
          (∑ μ : Fin 4, ∑ α : Fin 4, nablaS μ α l * eps4 μ ν ρ α) * eps4 β γ ν ρ
          = ∑ ν : Fin 4, ∑ ρ : Fin 4, 0 * eps4 β γ ν ρ := by
              refine Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun ρ _ ↦ ?_
              rw [h ν ρ l]
        _ = 0 := by simp
    have hrearrange :
        ∑ ν : Fin 4, ∑ ρ : Fin 4,
          (∑ μ : Fin 4, ∑ α : Fin 4, nablaS μ α l * eps4 μ ν ρ α) * eps4 β γ ν ρ =
          ∑ μ : Fin 4, ∑ α : Fin 4, nablaS μ α l *
            (∑ ν : Fin 4, ∑ ρ : Fin 4, eps4 μ ν ρ α * eps4 β γ ν ρ) := by
      simp_rw [Finset.sum_mul, mul_assoc]
      calc ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ α : Fin 4,
              nablaS μ α l * (eps4 μ ν ρ α * eps4 β γ ν ρ)
          = ∑ ν : Fin 4, ∑ μ : Fin 4, ∑ ρ : Fin 4, ∑ α : Fin 4,
              nablaS μ α l * (eps4 μ ν ρ α * eps4 β γ ν ρ) := by
                refine Finset.sum_congr rfl fun ν _ ↦ Finset.sum_comm
        _ = ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ α : Fin 4,
              nablaS μ α l * (eps4 μ ν ρ α * eps4 β γ ν ρ) := Finset.sum_comm
        _ = ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ ρ : Fin 4,
              nablaS μ α l * (eps4 μ ν ρ α * eps4 β γ ν ρ) := by
                refine Finset.sum_congr rfl fun μ _ ↦
                  Finset.sum_congr rfl fun ν _ ↦ Finset.sum_comm
        _ = ∑ μ : Fin 4, ∑ α : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4,
              nablaS μ α l * (eps4 μ ν ρ α * eps4 β γ ν ρ) := by
                refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_comm
        _ = ∑ μ : Fin 4, ∑ α : Fin 4, nablaS μ α l *
              (∑ ν : Fin 4, ∑ ρ : Fin 4, eps4 μ ν ρ α * eps4 β γ ν ρ) := by
                refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
                simp_rw [← Finset.mul_sum]
    rw [hrearrange] at hcon
    simp_rw [eps4_contract_two] at hcon
    have hterm (u v : Fin 4) :
        ∑ μ : Fin 4, ∑ α : Fin 4,
          nablaS μ α l * ((if μ = u then (1 : ℝ) else 0) * (if α = v then 1 else 0)) =
            nablaS u v l := by
      have hinner (μ : Fin 4) :
          ∑ α : Fin 4, nablaS μ α l *
              ((if μ = u then (1 : ℝ) else 0) * (if α = v then 1 else 0)) =
            (if μ = u then (1 : ℝ) else 0) * nablaS μ v l := by
        calc ∑ α : Fin 4, nablaS μ α l *
                ((if μ = u then (1 : ℝ) else 0) * (if α = v then 1 else 0))
            = (if μ = u then (1 : ℝ) else 0) *
                ∑ α : Fin 4, nablaS μ α l * (if α = v then 1 else 0) := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun α _ ↦ by ring
          _ = (if μ = u then (1 : ℝ) else 0) * nablaS μ v l := by
                simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
                  ↓reduceIte]
      simp_rw [hinner]
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have h2 :
        ∑ μ : Fin 4, ∑ α : Fin 4,
          nablaS μ α l * (2 * ((if μ = β then (1 : ℝ) else 0) * (if α = γ then 1 else 0) -
            (if μ = γ then 1 else 0) * (if α = β then 1 else 0))) =
          2 * (nablaS β γ l - nablaS γ β l) := by
      calc ∑ μ : Fin 4, ∑ α : Fin 4,
              nablaS μ α l * (2 * ((if μ = β then (1 : ℝ) else 0) * (if α = γ then 1 else 0) -
                (if μ = γ then 1 else 0) * (if α = β then 1 else 0)))
          = 2 * ((∑ μ : Fin 4, ∑ α : Fin 4,
              nablaS μ α l * ((if μ = β then (1 : ℝ) else 0) * (if α = γ then 1 else 0))) -
              (∑ μ : Fin 4, ∑ α : Fin 4,
              nablaS μ α l * ((if μ = γ then (1 : ℝ) else 0) * (if α = β then 1 else 0)))) := by
                simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
                congr 1 <;> refine Finset.sum_congr rfl fun μ _ ↦
                  Finset.sum_congr rfl fun α _ ↦ by ring
        _ = 2 * (nablaS β γ l - nablaS γ β l) := by rw [hterm β γ, hterm γ β]
    rw [h2] at hcon
    linarith
  · intro h ν ρ l
    have hswap :
        ∑ μ : Fin 4, ∑ α : Fin 4, nablaS μ α l * eps4 μ ν ρ α =
          -(∑ μ : Fin 4, ∑ α : Fin 4, nablaS μ α l * eps4 μ ν ρ α) := by
      calc ∑ μ : Fin 4, ∑ α : Fin 4, nablaS μ α l * eps4 μ ν ρ α
          = ∑ α : Fin 4, ∑ μ : Fin 4, nablaS μ α l * eps4 μ ν ρ α := Finset.sum_comm
        _ = ∑ μ : Fin 4, ∑ α : Fin 4, nablaS α μ l * eps4 α ν ρ μ := rfl
        _ = ∑ μ : Fin 4, ∑ α : Fin 4, nablaS μ α l * (-eps4 μ ν ρ α) := by
            refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
            rw [h α μ l, eps4_perm_shift α ν ρ μ]
        _ = -(∑ μ : Fin 4, ∑ α : Fin 4, nablaS μ α l * eps4 μ ν ρ α) := by
            simp [mul_neg, Finset.sum_neg_distrib]
    linarith

end EpsilonDeltaAndFieldEq

/-! ### 3. Codazzi Bilinear Tensors and Solution-Space Hierarchy (`eq:solution-spaces`) -/

section CodazziAndHierarchy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
  (B : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)

/-- A field of continuous bilinear forms `B` is a **Codazzi tensor** (`eq:feqs-codazzi-form`)
with respect to `cov` if `∇_{[u} B_{v]w} = 0`, i.e.
`(∇_u B)(v, w) = (∇_v B)(u, w)` (written in TauCeti's argument order
`derivBilinearTensor B x v w u = derivBilinearTensor B x v u w`). -/
def IsCodazziBilin : Prop :=
  ∀ (x : M) (u v w : TangentSpace I x),
    cov.derivBilinearTensor B x v w u = cov.derivBilinearTensor B x v u w

theorem isCodazziBilin_def :
    IsCodazziBilin cov B ↔
      ∀ (x : M) (u v w : TangentSpace I x),
        cov.derivBilinearTensor B x v w u = cov.derivBilinearTensor B x v u w := by rfl

@[simp, grind =]
theorem isCodazziBilin_iff :
    IsCodazziBilin cov B ↔
      ∀ (x : M) (u v w : TangentSpace I x),
        cov.derivBilinearTensor B x v w u = cov.derivBilinearTensor B x v u w := by rfl

/-- For symmetric `B`, `IsCodazziBilin cov B` is equivalent to symmetry in the differentiation
direction and the first tensor argument: `(∇_u B)(v, w) = (∇_v B)(u, w)`. -/
theorem isCodazziBilin_iff_swap_first_last
    (hsymm : ∀ (x : M) (u v : TangentSpace I x), B x u v = B x v u) :
    IsCodazziBilin cov B ↔
      ∀ (x : M) (u v w : TangentSpace I x),
        cov.derivBilinearTensor B x v w u = cov.derivBilinearTensor B x u w v := by
  simp only [isCodazziBilin_iff]
  constructor
  · intro h x u v w
    rw [cov.derivBilinearTensor_apply_comm hsymm v w, h x u w v,
      cov.derivBilinearTensor_apply_comm hsymm w u]
  · intro h x u v w
    rw [cov.derivBilinearTensor_apply_comm hsymm v w, h x u w v,
      cov.derivBilinearTensor_apply_comm hsymm u v]

variable {cov B}

/-- **Solution-space inclusion (i) $\subseteq$ (ii)** (`eq:solution-spaces`):
any vanishing bilinear tensor field is parallel. -/
theorem isParallelBilin_of_eq_zero (hB : B = 0) : IsParallelBilin cov B := by
  subst hB
  rw [isParallelBilin_iff_derivBilinearTensor_eq_zero]
  intro x
  by_cases hb : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄,
      MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ (0 : (z : M) → TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ)
        y (σ y) (τ y)) x
  · ext u v w
    rw [cov.derivBilinearTensor_apply_eq_extend hb]
    simp [mvfderiv_const]
  · exact cov.derivBilinearTensor_eq_zero_of_not hb

/-- **Solution-space inclusion (ii) $\subseteq$ (iii)** (`eq:solution-spaces`):
every parallel bilinear tensor field is a Codazzi tensor. -/
theorem isCodazziBilin_of_isParallelBilin (hpar : IsParallelBilin cov B) :
    IsCodazziBilin cov B := by
  rw [isCodazziBilin_iff]
  have hpar' := (isParallelBilin_iff cov B).mp hpar
  intro x u v w
  rw [hpar' x u v w, hpar' x w v u]

/-- **Solution-space inclusion (i) $\subseteq$ (iii)** (`eq:solution-spaces`):
every vanishing bilinear tensor field is Codazzi. -/
theorem isCodazziBilin_of_eq_zero (hB : B = 0) : IsCodazziBilin cov B :=
  isCodazziBilin_of_isParallelBilin (isParallelBilin_of_eq_zero hB)

/-- On any smooth Riemannian manifold, `HasCodazziRicci` agrees with `IsCodazziBilin` applied to
the Ricci tensor (`sec:setup`, line 247). -/
theorem hasCodazziRicci_iff_isCodazziBilin [T2Space M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] :
    HasCodazziRicci I M ↔
      IsCodazziBilin (leviCivitaConnection I M)
        (fun x ↦ ((leviCivitaConnection I M).ricciTensor x).toContinuousBilinearMap) := by
  simp only [hasCodazziRicci_iff, isCodazziBilin_iff, CovariantDerivative.derivRicciTensor_def]
  exact ⟨fun h x u v w ↦ h x v w u, fun h x u v w ↦ h x w u v⟩

/-- **Harmonic curvature equivalence** (`sec:setup`, line 247): a smooth Riemannian manifold has
harmonic curvature ($\delta\mathrm{Rm} = 0$) if and only if its Ricci tensor is Codazzi. -/
theorem hasHarmonicCurvature_iff_isCodazziBilin_ricci [T2Space M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] :
    HasHarmonicCurvature I M ↔
      IsCodazziBilin (leviCivitaConnection I M)
        (fun x ↦ ((leviCivitaConnection I M).ricciTensor x).toContinuousBilinearMap) :=
  hasHarmonicCurvature_iff_hasCodazziRicci.trans hasCodazziRicci_iff_isCodazziBilin

end CodazziAndHierarchy

end Papers.arxiv_2312_07312
