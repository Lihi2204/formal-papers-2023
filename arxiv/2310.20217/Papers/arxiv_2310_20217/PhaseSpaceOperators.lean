module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Supriyo Ghosh, Pijush K. Ghosh, "Quantum
   Integrability and Chaos in periodic Toda Lattice with Balanced Loss-Gain", arXiv:2310.20217
   (v1), https://arxiv.org/abs/2310.20217. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2310_20217.OscillatorSpectrum

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Operator-Level Orthogonal Block Diagonalization and Canonical Rescaling

Direct differential-operator formalization of Section III.A (`toda.tex:546-608`, Eqs. (23)–(27))
of Ghosh and Ghosh (`arXiv:2310.20217v1`):
- Transformed phase-space differential operators $V = O^T U$ and canonical rescaled operators
  $W = D V = (x_{\mathrm{op}}, p_{x,\mathrm{op}}, y_{\mathrm{op}}, p_{y,\mathrm{op}})$ acting on
  $C^2(\mathbb{R}^2, \mathbb{C})$ wavefunctions.
- Canonical operator commutation relations $[V_i, V_j]\varphi = i (O^T M O)_{ij}\varphi$ and
  $[W_i, W_j]\varphi = i (J_4)_{ij}\varphi$ (Eq. 25: $[x, p_x] = i$, $[y, p_y] = i$,
  $[x, y] = 0 = [p_x, p_y]$).
- Exact quadratic energy reduction $\tilde{H}\varphi = \frac{1}{2}\sum_i V_i(V_i\varphi) =
  \frac{\Omega_+}{2}(W_0^2 + W_1^2)\varphi + \frac{\Omega_-}{2}(W_2^2 + W_3^2)\varphi$ (Eq. 26)
  directly on `harmonicLimitHam` in the rotated coordinates $(X, Y)$.
- Transformed bosonic ladder operators $A_\pm, A_\pm^\dagger$ satisfying
  $[A_\pm, A_\pm^\dagger] = 1$ and the exact ladder factorization of `harmonicLimitHam` (Eq. 27).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2310_20217

open scoped Matrix

/-! ### 1. Transformed and Rescaled Phase-Space Differential Operators -/

/-- Orthogonally transformed phase-space operator vector $V = O^T U$ acting on 2D wavefunctions
(`toda.tex:546`): $V_i \varphi = \sum_{j=0}^3 O_{ji} U_j \varphi$. -/
@[expose] def transformedPhaseSpaceVecOp (ω₁ ω₂ γ : ℝ) (O : Matrix (Fin 4) (Fin 4) ℝ)
    (i : Fin 4) (φ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  ∑ j : Fin 4, (O j i : ℂ) * phaseSpaceVecOp ω₁ ω₂ γ j φ p

@[simp]
theorem transformedPhaseSpaceVecOp_apply (ω₁ ω₂ γ : ℝ) (O : Matrix (Fin 4) (Fin 4) ℝ)
    (i : Fin 4) (φ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    transformedPhaseSpaceVecOp ω₁ ω₂ γ O i φ p =
      ∑ j : Fin 4, (O j i : ℂ) * phaseSpaceVecOp ω₁ ω₂ γ j φ p := rfl

/-- Canonically rescaled phase-space differential operators
$W = (x_{\mathrm{op}}, p_{x,\mathrm{op}}, y_{\mathrm{op}}, p_{y,\mathrm{op}}) = D V = D O^T U$
acting on 2D wavefunctions (`toda.tex:591-592`). -/
@[expose] def rescaledPhaseSpaceVecOp (ω₁ ω₂ γ : ℝ) (O : Matrix (Fin 4) (Fin 4) ℝ)
    (Ωp Ωm : ℝ) (i : Fin 4) (φ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  (canonicalRescaleMatrix Ωp Ωm i i : ℂ) *
    transformedPhaseSpaceVecOp ω₁ ω₂ γ O i φ p

@[simp]
theorem rescaledPhaseSpaceVecOp_apply (ω₁ ω₂ γ : ℝ) (O : Matrix (Fin 4) (Fin 4) ℝ)
    (Ωp Ωm : ℝ) (i : Fin 4) (φ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    rescaledPhaseSpaceVecOp ω₁ ω₂ γ O Ωp Ωm i φ p =
      (canonicalRescaleMatrix Ωp Ωm i i : ℂ) *
        transformedPhaseSpaceVecOp ω₁ ω₂ γ O i φ p := rfl

private lemma hasDerivAt_pairX {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ 1 f) (p : ℝ × ℝ) :
    HasDerivAt (fun u ↦ f (u, p.2)) (oscPartialX f p) p.1 := by
  rw [oscPartialX_apply]
  have hd : DifferentiableAt ℝ (fun u : ℝ ↦ f (u, p.2)) p.1 :=
    (hf.differentiable one_ne_zero p).comp p.1
      (differentiableAt_id.prodMk (differentiableAt_const p.2))
  exact hd.hasDerivAt

private lemma hasDerivAt_pairY {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ 1 f) (p : ℝ × ℝ) :
    HasDerivAt (fun v ↦ f (p.1, v)) (oscPartialY f p) p.2 := by
  rw [oscPartialY_apply]
  have hd : DifferentiableAt ℝ (fun v : ℝ ↦ f (p.1, v)) p.2 :=
    (hf.differentiable one_ne_zero p).comp p.2
      ((differentiableAt_const p.1).prodMk differentiableAt_id)
  exact hd.hasDerivAt

private lemma contDiff_phaseSpaceVecOp (ω₁ ω₂ γ : ℝ) {m : ℕ} {φ : ℝ × ℝ → ℂ}
    (hφ : ContDiff ℝ (m + 1) φ) (i : Fin 4) :
    ContDiff ℝ m (phaseSpaceVecOp ω₁ ω₂ γ i φ) := by
  have hφm : ContDiff ℝ m φ := hφ.of_le (Nat.cast_le.mpr (Nat.le_succ m))
  have hf_diff : ∀ q : ℝ × ℝ, DifferentiableAt ℝ φ q := fun q ↦ hφ.differentiable (by simp) q
  have hpx : ContDiff ℝ m (oscPartialX φ) := by
    have hfun : oscPartialX φ = fun q : ℝ × ℝ ↦ fderiv ℝ φ q (1, 0) := by
      ext q
      have hd := ((hf_diff q).hasFDerivAt.comp q.1
        ((hasFDerivAt_id q.1).prodMk (hasFDerivAt_const q.2 q.1))).hasDerivAt
      rw [oscPartialX_apply]
      exact hd.deriv
    rw [hfun]
    exact (hφ.fderiv_right le_rfl).clm_apply contDiff_const
  have hpy : ContDiff ℝ m (oscPartialY φ) := by
    have hfun : oscPartialY φ = fun q : ℝ × ℝ ↦ fderiv ℝ φ q (0, 1) := by
      ext q
      have hd := ((hf_diff q).hasFDerivAt.comp q.2
        ((hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2))).hasDerivAt
      rw [oscPartialY_apply]
      exact hd.deriv
    rw [hfun]
    exact (hφ.fderiv_right le_rfl).clm_apply contDiff_const
  fin_cases i
  · change ContDiff ℝ m (fun q : ℝ × ℝ ↦ (ω₁ : ℂ) * (q.1 : ℂ) * φ q)
    exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_fst)).mul hφm
  · have hfun : phaseSpaceVecOp ω₁ ω₂ γ 1 φ =
        fun q : ℝ × ℝ ↦ -Complex.I * oscPartialX φ q +
          ((γ / (4 * Real.sqrt 3) : ℝ) : ℂ) * ((q.2 : ℂ) * φ q) := by
      ext q
      rw [phaseSpaceVecOp_apply]
      simp [rotMagMomX_def, rotPartialX_def, oscPartialX_apply]
      ring
    change ContDiff ℝ m (phaseSpaceVecOp ω₁ ω₂ γ 1 φ)
    rw [hfun]
    exact (contDiff_const.mul hpx).add
      (contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul hφm))
  · change ContDiff ℝ m (fun q : ℝ × ℝ ↦ (ω₂ : ℂ) * (q.2 : ℂ) * φ q)
    exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd)).mul hφm
  · have hfun : phaseSpaceVecOp ω₁ ω₂ γ 3 φ =
        fun q : ℝ × ℝ ↦ -Complex.I * oscPartialY φ q -
          ((γ / (4 * Real.sqrt 3) : ℝ) : ℂ) * ((q.1 : ℂ) * φ q) := by
      ext q
      rw [phaseSpaceVecOp_apply]
      simp [rotMagMomY_def, rotPartialY_def, oscPartialY_apply]
      ring
    change ContDiff ℝ m (phaseSpaceVecOp ω₁ ω₂ γ 3 φ)
    rw [hfun]
    exact (contDiff_const.mul hpy).sub
      (contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul hφm))

private lemma phaseSpaceVecOp_add (ω₁ ω₂ γ : ℝ) {f g : ℝ × ℝ → ℂ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (i : Fin 4) (p : ℝ × ℝ) :
    phaseSpaceVecOp ω₁ ω₂ γ i (fun q ↦ f q + g q) p =
      phaseSpaceVecOp ω₁ ω₂ γ i f p + phaseSpaceVecOp ω₁ ω₂ γ i g p := by
  fin_cases i
  · rw [phaseSpaceVecOp_apply, phaseSpaceVecOp_apply, phaseSpaceVecOp_apply]
    simp; ring
  · have hdx : deriv (fun u ↦ f (u, p.2) + g (u, p.2)) p.1 =
        oscPartialX f p + oscPartialX g p :=
      ((hasDerivAt_pairX hf p).add (hasDerivAt_pairX hg p)).deriv
    rw [phaseSpaceVecOp_apply, phaseSpaceVecOp_apply, phaseSpaceVecOp_apply]
    simp only [rotMagMomX_def, rotPartialX_def, hdx, oscPartialX_apply]
    ring
  · rw [phaseSpaceVecOp_apply, phaseSpaceVecOp_apply, phaseSpaceVecOp_apply]
    simp; ring
  · have hdy : deriv (fun v ↦ f (p.1, v) + g (p.1, v)) p.2 =
        oscPartialY f p + oscPartialY g p :=
      ((hasDerivAt_pairY hf p).add (hasDerivAt_pairY hg p)).deriv
    rw [phaseSpaceVecOp_apply, phaseSpaceVecOp_apply, phaseSpaceVecOp_apply]
    simp only [rotMagMomY_def, rotPartialY_def, hdy, oscPartialY_apply]
    ring

private lemma phaseSpaceVecOp_const_mul (ω₁ ω₂ γ : ℝ) (c : ℂ) {f : ℝ × ℝ → ℂ}
    (hf : ContDiff ℝ 1 f) (i : Fin 4) (p : ℝ × ℝ) :
    phaseSpaceVecOp ω₁ ω₂ γ i (fun q ↦ c * f q) p =
      c * phaseSpaceVecOp ω₁ ω₂ γ i f p := by
  fin_cases i
  · rw [phaseSpaceVecOp_apply, phaseSpaceVecOp_apply]; simp; ring
  · have hdx : deriv (fun u ↦ c * f (u, p.2)) p.1 = c * oscPartialX f p :=
      ((hasDerivAt_pairX hf p).const_mul c).deriv
    rw [phaseSpaceVecOp_apply, phaseSpaceVecOp_apply]
    simp only [rotMagMomX_def, rotPartialX_def, hdx, oscPartialX_apply]
    ring
  · rw [phaseSpaceVecOp_apply, phaseSpaceVecOp_apply]; simp; ring
  · have hdy : deriv (fun v ↦ c * f (p.1, v)) p.2 = c * oscPartialY f p :=
      ((hasDerivAt_pairY hf p).const_mul c).deriv
    rw [phaseSpaceVecOp_apply, phaseSpaceVecOp_apply]
    simp only [rotMagMomY_def, rotPartialY_def, hdy, oscPartialY_apply]
    ring

private lemma phaseSpaceVecOp_linear_comb (ω₁ ω₂ γ : ℝ) (c : Fin 4 → ℂ)
    (g : Fin 4 → ℝ × ℝ → ℂ) (hg : ∀ j, ContDiff ℝ 1 (g j)) (k : Fin 4) (p : ℝ × ℝ) :
    phaseSpaceVecOp ω₁ ω₂ γ k (fun q ↦ ∑ j : Fin 4, c j * g j q) p =
      ∑ j : Fin 4, c j * phaseSpaceVecOp ω₁ ω₂ γ k (g j) p := by
  have h01 : ContDiff ℝ 1 (fun q ↦ c 0 * g 0 q + c 1 * g 1 q) :=
    (contDiff_const.mul (hg 0)).add (contDiff_const.mul (hg 1))
  have h23 : ContDiff ℝ 1 (fun q ↦ c 2 * g 2 q + c 3 * g 3 q) :=
    (contDiff_const.mul (hg 2)).add (contDiff_const.mul (hg 3))
  have hfun : (fun q ↦ ∑ j : Fin 4, c j * g j q) =
      fun q ↦ (c 0 * g 0 q + c 1 * g 1 q) + (c 2 * g 2 q + c 3 * g 3 q) := by
    ext q; simp only [Fin.sum_univ_four]; ring
  rw [hfun, phaseSpaceVecOp_add ω₁ ω₂ γ h01 h23,
    phaseSpaceVecOp_add ω₁ ω₂ γ (contDiff_const.mul (hg 0)) (contDiff_const.mul (hg 1)),
    phaseSpaceVecOp_add ω₁ ω₂ γ (contDiff_const.mul (hg 2)) (contDiff_const.mul (hg 3)),
    phaseSpaceVecOp_const_mul ω₁ ω₂ γ (c 0) (hg 0),
    phaseSpaceVecOp_const_mul ω₁ ω₂ γ (c 1) (hg 1),
    phaseSpaceVecOp_const_mul ω₁ ω₂ γ (c 2) (hg 2),
    phaseSpaceVecOp_const_mul ω₁ ω₂ γ (c 3) (hg 3),
    Fin.sum_univ_four]
  ring

private lemma contDiff_transformedPhaseSpaceVecOp (ω₁ ω₂ γ : ℝ) (O : Matrix (Fin 4) (Fin 4) ℝ)
    {m : ℕ} {φ : ℝ × ℝ → ℂ} (hφ : ContDiff ℝ (m + 1) φ) (i : Fin 4) :
    ContDiff ℝ m (transformedPhaseSpaceVecOp ω₁ ω₂ γ O i φ) := by
  have hfun : transformedPhaseSpaceVecOp ω₁ ω₂ γ O i φ =
      fun q ↦ ((O 0 i : ℝ) : ℂ) * phaseSpaceVecOp ω₁ ω₂ γ 0 φ q +
        ((O 1 i : ℝ) : ℂ) * phaseSpaceVecOp ω₁ ω₂ γ 1 φ q +
        (((O 2 i : ℝ) : ℂ) * phaseSpaceVecOp ω₁ ω₂ γ 2 φ q +
        ((O 3 i : ℝ) : ℂ) * phaseSpaceVecOp ω₁ ω₂ γ 3 φ q) := by
    ext q; simp only [transformedPhaseSpaceVecOp_apply, Fin.sum_univ_four]; ring
  rw [hfun]
  have hc := fun j ↦ contDiff_phaseSpaceVecOp ω₁ ω₂ γ hφ j
  exact ((contDiff_const.mul (hc 0)).add (contDiff_const.mul (hc 1))).add
    ((contDiff_const.mul (hc 2)).add (contDiff_const.mul (hc 3)))

private lemma contDiff_rescaledPhaseSpaceVecOp (ω₁ ω₂ γ : ℝ) (O : Matrix (Fin 4) (Fin 4) ℝ)
    (Ωp Ωm : ℝ) {m : ℕ} {φ : ℝ × ℝ → ℂ} (hφ : ContDiff ℝ (m + 1) φ) (i : Fin 4) :
    ContDiff ℝ m (rescaledPhaseSpaceVecOp ω₁ ω₂ γ O Ωp Ωm i φ) := by
  have hfun : rescaledPhaseSpaceVecOp ω₁ ω₂ γ O Ωp Ωm i φ =
      fun q ↦ (canonicalRescaleMatrix Ωp Ωm i i : ℂ) *
        transformedPhaseSpaceVecOp ω₁ ω₂ γ O i φ q := rfl
  rw [hfun]
  exact contDiff_const.mul (contDiff_transformedPhaseSpaceVecOp ω₁ ω₂ γ O hφ i)

private lemma transformedPhaseSpaceVecOp_add (ω₁ ω₂ γ : ℝ) (O : Matrix (Fin 4) (Fin 4) ℝ)
    {f g : ℝ × ℝ → ℂ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (i : Fin 4) (p : ℝ × ℝ) :
    transformedPhaseSpaceVecOp ω₁ ω₂ γ O i (fun q ↦ f q + g q) p =
      transformedPhaseSpaceVecOp ω₁ ω₂ γ O i f p +
        transformedPhaseSpaceVecOp ω₁ ω₂ γ O i g p := by
  simp only [transformedPhaseSpaceVecOp_apply, phaseSpaceVecOp_add ω₁ ω₂ γ hf hg, mul_add,
    Finset.sum_add_distrib]

private lemma transformedPhaseSpaceVecOp_const_mul (ω₁ ω₂ γ : ℝ) (O : Matrix (Fin 4) (Fin 4) ℝ)
    (c : ℂ) {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ 1 f) (i : Fin 4) (p : ℝ × ℝ) :
    transformedPhaseSpaceVecOp ω₁ ω₂ γ O i (fun q ↦ c * f q) p =
      c * transformedPhaseSpaceVecOp ω₁ ω₂ γ O i f p := by
  simp only [transformedPhaseSpaceVecOp_apply, phaseSpaceVecOp_const_mul ω₁ ω₂ γ c hf,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma rescaledPhaseSpaceVecOp_add (ω₁ ω₂ γ : ℝ) (O : Matrix (Fin 4) (Fin 4) ℝ)
    (Ωp Ωm : ℝ) {f g : ℝ × ℝ → ℂ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (i : Fin 4) (p : ℝ × ℝ) :
    rescaledPhaseSpaceVecOp ω₁ ω₂ γ O Ωp Ωm i (fun q ↦ f q + g q) p =
      rescaledPhaseSpaceVecOp ω₁ ω₂ γ O Ωp Ωm i f p +
        rescaledPhaseSpaceVecOp ω₁ ω₂ γ O Ωp Ωm i g p := by
  simp only [rescaledPhaseSpaceVecOp_apply, transformedPhaseSpaceVecOp_add ω₁ ω₂ γ O hf hg]
  ring

private lemma rescaledPhaseSpaceVecOp_const_mul (ω₁ ω₂ γ : ℝ) (O : Matrix (Fin 4) (Fin 4) ℝ)
    (Ωp Ωm : ℝ) (c : ℂ) {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ 1 f) (i : Fin 4) (p : ℝ × ℝ) :
    rescaledPhaseSpaceVecOp ω₁ ω₂ γ O Ωp Ωm i (fun q ↦ c * f q) p =
      c * rescaledPhaseSpaceVecOp ω₁ ω₂ γ O Ωp Ωm i f p := by
  simp only [rescaledPhaseSpaceVecOp_apply, transformedPhaseSpaceVecOp_const_mul ω₁ ω₂ γ O c hf]
  ring

/-! ### 2. Operator-Level Energy Reduction & Canonical Commutation Relations (Eqs. 25–26) -/

/-- Orthogonal invariance of the quadratic differential operator $\sum_{i=0}^3 V_i^2 =
\sum_{k=0}^3 U_k^2$ on $C^2(\mathbb{R}^2, \mathbb{C})$ under $V = O^T U$ for $O \in O(4)$. -/
theorem transformedPhaseSpaceVecOp_sum_sq (ω₁ ω₂ γ : ℝ) (O : Matrix (Fin 4) (Fin 4) ℝ)
    (hO : Oᵀ * O = 1) {φ : ℝ × ℝ → ℂ} (hφ : ContDiff ℝ 2 φ) (p : ℝ × ℝ) :
    ∑ i : Fin 4,
        transformedPhaseSpaceVecOp ω₁ ω₂ γ O i
          (transformedPhaseSpaceVecOp ω₁ ω₂ γ O i φ) p =
      ∑ k : Fin 4,
        phaseSpaceVecOp ω₁ ω₂ γ k (phaseSpaceVecOp ω₁ ω₂ γ k φ) p := by
  have hO' : O * Oᵀ = 1 := mul_eq_one_comm.mp hO
  have hU1 : ∀ l : Fin 4, ContDiff ℝ 1 (phaseSpaceVecOp ω₁ ω₂ γ l φ) := fun l ↦
    contDiff_phaseSpaceVecOp ω₁ ω₂ γ hφ l
  have hterm : ∀ i : Fin 4,
      transformedPhaseSpaceVecOp ω₁ ω₂ γ O i
        (transformedPhaseSpaceVecOp ω₁ ω₂ γ O i φ) p =
      ∑ k : Fin 4, ∑ l : Fin 4,
        ((O k i * O l i : ℝ) : ℂ) *
          phaseSpaceVecOp ω₁ ω₂ γ k (phaseSpaceVecOp ω₁ ω₂ γ l φ) p := by
    intro i
    rw [transformedPhaseSpaceVecOp_apply]
    have hinner : ∀ k : Fin 4,
        phaseSpaceVecOp ω₁ ω₂ γ k (transformedPhaseSpaceVecOp ω₁ ω₂ γ O i φ) p =
          ∑ l : Fin 4, ((O l i : ℝ) : ℂ) *
            phaseSpaceVecOp ω₁ ω₂ γ k (phaseSpaceVecOp ω₁ ω₂ γ l φ) p := by
      intro k
      have hfun : transformedPhaseSpaceVecOp ω₁ ω₂ γ O i φ =
          fun q ↦ ∑ l : Fin 4, ((O l i : ℝ) : ℂ) * phaseSpaceVecOp ω₁ ω₂ γ l φ q :=
        funext fun q ↦ transformedPhaseSpaceVecOp_apply ω₁ ω₂ γ O i φ q
      rw [hfun]
      exact phaseSpaceVecOp_linear_comb ω₁ ω₂ γ (fun l ↦ (O l i : ℂ))
        (fun l ↦ phaseSpaceVecOp ω₁ ω₂ γ l φ) hU1 k p
    simp only [hinner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    push_cast; ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hswap : ∀ k : Fin 4,
      (∑ i : Fin 4, ∑ l : Fin 4,
        ((O k i * O l i : ℝ) : ℂ) *
          phaseSpaceVecOp ω₁ ω₂ γ k (phaseSpaceVecOp ω₁ ω₂ γ l φ) p) =
      ∑ l : Fin 4, ((∑ i : Fin 4, O k i * O l i : ℝ) : ℂ) *
        phaseSpaceVecOp ω₁ ω₂ γ k (phaseSpaceVecOp ω₁ ω₂ γ l φ) p := by
    intro k
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Finset.sum_mul, ← Complex.ofReal_sum]
  simp_rw [hswap]
  have hentry : ∀ k l : Fin 4, ∑ i : Fin 4, O k i * O l i = if k = l then 1 else 0 := by
    intro k l
    have h := congr_fun (congr_fun hO' k) l
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [hentry, apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Operator-level orthogonal decomposition
$\tilde{H}\varphi = \frac{1}{2} \sum_{i=0}^3 V_i(V_i\varphi)$ on $C^2(\mathbb{R}^2, \mathbb{C})$
for any $O \in O(4)$ (`toda.tex:530, 546`). -/
theorem harmonicLimitHam_eq_transformed_half_sum_sq (ω γ : ℝ) (h2 : 0 ≤ omega2Sq ω γ)
    (O : Matrix (Fin 4) (Fin 4) ℝ) (hO : Oᵀ * O = 1) {φ : ℝ × ℝ → ℂ} (hφ : ContDiff ℝ 2 φ)
    (p : ℝ × ℝ) :
    harmonicLimitHam ω γ φ p =
      (1 / 2 : ℂ) *
        ∑ i : Fin 4,
          transformedPhaseSpaceVecOp (Real.sqrt (omega1Sq ω)) (Real.sqrt (omega2Sq ω γ)) γ O i
            (transformedPhaseSpaceVecOp (Real.sqrt (omega1Sq ω)) (Real.sqrt (omega2Sq ω γ)) γ O i φ)
            p := by
  rw [harmonicLimitHam_eq_half_sum_sq ω γ h2 φ p,
    transformedPhaseSpaceVecOp_sum_sq _ _ γ O hO hφ p]

/-- Operator-level canonical decoupling
$\tilde{H}\varphi = \frac{\Omega_+}{2}(x_{\mathrm{op}}^2 + p_{x,\mathrm{op}}^2)\varphi +
\frac{\Omega_-}{2}(y_{\mathrm{op}}^2 + p_{y,\mathrm{op}}^2)\varphi$ (Eq. 26) on
$C^2(\mathbb{R}^2, \mathbb{C})$ for any $O \in O(4)$ and $\Omega_+, \Omega_- > 0$. -/
theorem harmonicLimitHam_eq_rescaled_oscillator_of_orth (ω γ : ℝ) (h2 : 0 ≤ omega2Sq ω γ)
    (O : Matrix (Fin 4) (Fin 4) ℝ) (hO : Oᵀ * O = 1) (Ωp Ωm : ℝ) (hΩp : 0 < Ωp) (hΩm : 0 < Ωm)
    {φ : ℝ × ℝ → ℂ} (hφ : ContDiff ℝ 2 φ) (p : ℝ × ℝ) :
    let ω₁ := Real.sqrt (omega1Sq ω)
    let ω₂ := Real.sqrt (omega2Sq ω γ)
    let W := rescaledPhaseSpaceVecOp ω₁ ω₂ γ O Ωp Ωm
    harmonicLimitHam ω γ φ p =
      ((Ωp / 2 : ℝ) : ℂ) * (W 0 (W 0 φ) p + W 1 (W 1 φ) p) +
        ((Ωm / 2 : ℝ) : ℂ) * (W 2 (W 2 φ) p + W 3 (W 3 φ) p) := by
  dsimp only
  set ω₁ := Real.sqrt (omega1Sq ω)
  set ω₂ := Real.sqrt (omega2Sq ω γ)
  set V := transformedPhaseSpaceVecOp ω₁ ω₂ γ O
  have hV1 : ∀ i : Fin 4, ContDiff ℝ 1 (V i φ) := fun i ↦
    contDiff_transformedPhaseSpaceVecOp ω₁ ω₂ γ O hφ i
  have hW_sq : ∀ i : Fin 4,
      rescaledPhaseSpaceVecOp ω₁ ω₂ γ O Ωp Ωm i
          (rescaledPhaseSpaceVecOp ω₁ ω₂ γ O Ωp Ωm i φ) p =
        ((canonicalRescaleMatrix Ωp Ωm i i ^ 2 : ℝ) : ℂ) * V i (V i φ) p := by
    intro i
    have hfun : rescaledPhaseSpaceVecOp ω₁ ω₂ γ O Ωp Ωm i φ =
        fun q ↦ (canonicalRescaleMatrix Ωp Ωm i i : ℂ) * V i φ q := rfl
    rw [rescaledPhaseSpaceVecOp_apply, hfun,
      transformedPhaseSpaceVecOp_const_mul ω₁ ω₂ γ O _ (hV1 i) i p]
    push_cast; ring
  have hc0 : canonicalRescaleMatrix Ωp Ωm 0 0 = 1 / Real.sqrt Ωp := by
    rw [canonicalRescaleMatrix_def]; simp
  have hc1 : canonicalRescaleMatrix Ωp Ωm 1 1 = 1 / Real.sqrt Ωp := by
    rw [canonicalRescaleMatrix_def]; simp
  have hc2 : canonicalRescaleMatrix Ωp Ωm 2 2 = 1 / Real.sqrt Ωm := by
    rw [canonicalRescaleMatrix_def]; simp
  have hc3 : canonicalRescaleMatrix Ωp Ωm 3 3 = 1 / Real.sqrt Ωm := by
    rw [canonicalRescaleMatrix_def]; simp
  have hp_sq : Real.sqrt Ωp ^ 2 = Ωp := Real.sq_sqrt hΩp.le
  have hm_sq : Real.sqrt Ωm ^ 2 = Ωm := Real.sq_sqrt hΩm.le
  have hp_ne : Ωp ≠ 0 := ne_of_gt hΩp
  have hm_ne : Ωm ≠ 0 := ne_of_gt hΩm
  rw [harmonicLimitHam_eq_transformed_half_sum_sq ω γ h2 O hO hφ p, Fin.sum_univ_four,
    hW_sq 0, hW_sq 1, hW_sq 2, hW_sq 3, hc0, hc1, hc2, hc3]
  have hd0 : ((1 / Real.sqrt Ωp) ^ 2 : ℝ) = Ωp⁻¹ := by rw [div_pow, one_pow, hp_sq, one_div]
  have hd1 : ((1 / Real.sqrt Ωm) ^ 2 : ℝ) = Ωm⁻¹ := by rw [div_pow, one_pow, hm_sq, one_div]
  rw [hd0, hd1]
  dsimp only [ω₁, ω₂, V]
  push_cast
  field_simp [hp_ne, hm_ne]
  ring

/-- Transformed commutator identity $[V_i, V_j]\varphi = i (O^T M O)_{ij}\varphi$ on
$C^2(\mathbb{R}^2, \mathbb{C})$ (`toda.tex:546-551`). -/
theorem transformedPhaseSpaceVecOp_comm_eq_matrix (ω₁ ω₂ γ : ℝ) (O : Matrix (Fin 4) (Fin 4) ℝ)
    {φ : ℝ × ℝ → ℂ} (hφ : ContDiff ℝ 2 φ) (i j : Fin 4) (p : ℝ × ℝ) :
    transformedPhaseSpaceVecOp ω₁ ω₂ γ O i
        (transformedPhaseSpaceVecOp ω₁ ω₂ γ O j φ) p -
      transformedPhaseSpaceVecOp ω₁ ω₂ γ O j
        (transformedPhaseSpaceVecOp ω₁ ω₂ γ O i φ) p =
      Complex.I * (((Oᵀ * phaseSpaceCommMatrix ω₁ ω₂ γ * O) i j : ℝ) : ℂ) * φ p := by
  have hU1 : ∀ l : Fin 4, ContDiff ℝ 1 (phaseSpaceVecOp ω₁ ω₂ γ l φ) := fun l ↦
    contDiff_phaseSpaceVecOp ω₁ ω₂ γ hφ l
  have hmul : ∀ a b : Fin 4,
      transformedPhaseSpaceVecOp ω₁ ω₂ γ O a (transformedPhaseSpaceVecOp ω₁ ω₂ γ O b φ) p =
        ∑ k : Fin 4, ∑ l : Fin 4, ((O k a * O l b : ℝ) : ℂ) *
          phaseSpaceVecOp ω₁ ω₂ γ k (phaseSpaceVecOp ω₁ ω₂ γ l φ) p := by
    intro a b
    rw [transformedPhaseSpaceVecOp_apply]
    have hinner : ∀ k : Fin 4,
        phaseSpaceVecOp ω₁ ω₂ γ k (transformedPhaseSpaceVecOp ω₁ ω₂ γ O b φ) p =
          ∑ l : Fin 4, ((O l b : ℝ) : ℂ) *
            phaseSpaceVecOp ω₁ ω₂ γ k (phaseSpaceVecOp ω₁ ω₂ γ l φ) p := by
      intro k
      have hfun : transformedPhaseSpaceVecOp ω₁ ω₂ γ O b φ =
          fun q ↦ ∑ l : Fin 4, ((O l b : ℝ) : ℂ) * phaseSpaceVecOp ω₁ ω₂ γ l φ q :=
        funext fun q ↦ transformedPhaseSpaceVecOp_apply ω₁ ω₂ γ O b φ q
      rw [hfun]
      exact phaseSpaceVecOp_linear_comb ω₁ ω₂ γ (fun l ↦ (O l b : ℂ))
        (fun l ↦ phaseSpaceVecOp ω₁ ω₂ γ l φ) hU1 k p
    simp only [hinner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    push_cast; ring
  rw [hmul i j, hmul j i]
  have hswap :
      (∑ k : Fin 4, ∑ l : Fin 4, ((O k j * O l i : ℝ) : ℂ) *
          phaseSpaceVecOp ω₁ ω₂ γ k (phaseSpaceVecOp ω₁ ω₂ γ l φ) p) =
        ∑ k : Fin 4, ∑ l : Fin 4, ((O k i * O l j : ℝ) : ℂ) *
          phaseSpaceVecOp ω₁ ω₂ γ l (phaseSpaceVecOp ω₁ ω₂ γ k φ) p := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    push_cast; ring
  rw [hswap, ← Finset.sum_sub_distrib]
  have hcomm : ∀ k : Fin 4,
      (∑ l : Fin 4, ((O k i * O l j : ℝ) : ℂ) *
          phaseSpaceVecOp ω₁ ω₂ γ k (phaseSpaceVecOp ω₁ ω₂ γ l φ) p) -
        (∑ l : Fin 4, ((O k i * O l j : ℝ) : ℂ) *
          phaseSpaceVecOp ω₁ ω₂ γ l (phaseSpaceVecOp ω₁ ω₂ γ k φ) p) =
      ∑ l : Fin 4, ((O k i * O l j : ℝ) : ℂ) *
        (Complex.I * ((phaseSpaceCommMatrix ω₁ ω₂ γ k l : ℝ) : ℂ) * φ p) := by
    intro k
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← mul_sub, phaseSpaceVecOp_comm_eq_matrix ω₁ ω₂ γ hφ k l p]
  simp_rw [hcomm]
  have hmat :
      ((Oᵀ * phaseSpaceCommMatrix ω₁ ω₂ γ * O) i j : ℝ) =
        ∑ k : Fin 4, ∑ l : Fin 4, O k i * O l j * phaseSpaceCommMatrix ω₁ ω₂ γ k l := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hmat, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  push_cast; ring

/-- Canonical operator commutation relations $[W_i, W_j]\varphi = i (J_4)_{ij}\varphi$ (Eq. 25:
$[x, p_x] = i$, $[y, p_y] = i$, $[x, y] = 0 = [p_x, p_y]$) on $C^2(\mathbb{R}^2, \mathbb{C})$. -/
theorem rescaledPhaseSpaceVecOp_comm_eq_stdSymplectic (ω₁ ω₂ γ : ℝ)
    (O : Matrix (Fin 4) (Fin 4) ℝ) (Ωp Ωm : ℝ) (hΩp : 0 < Ωp) (hΩm : 0 < Ωm)
    (hM : Oᵀ * phaseSpaceCommMatrix ω₁ ω₂ γ * O = blockDiagCommMatrix Ωp Ωm)
    {φ : ℝ × ℝ → ℂ} (hφ : ContDiff ℝ 2 φ) (i j : Fin 4) (p : ℝ × ℝ) :
    rescaledPhaseSpaceVecOp ω₁ ω₂ γ O Ωp Ωm i
        (rescaledPhaseSpaceVecOp ω₁ ω₂ γ O Ωp Ωm j φ) p -
      rescaledPhaseSpaceVecOp ω₁ ω₂ γ O Ωp Ωm j
        (rescaledPhaseSpaceVecOp ω₁ ω₂ γ O Ωp Ωm i φ) p =
      Complex.I * ((stdSymplecticMatrix4 i j : ℝ) : ℂ) * φ p := by
  have hVj : ContDiff ℝ 1 (transformedPhaseSpaceVecOp ω₁ ω₂ γ O j φ) :=
    contDiff_transformedPhaseSpaceVecOp ω₁ ω₂ γ O hφ j
  have hVi : ContDiff ℝ 1 (transformedPhaseSpaceVecOp ω₁ ω₂ γ O i φ) :=
    contDiff_transformedPhaseSpaceVecOp ω₁ ω₂ γ O hφ i
  have h1 : rescaledPhaseSpaceVecOp ω₁ ω₂ γ O Ωp Ωm i
      (rescaledPhaseSpaceVecOp ω₁ ω₂ γ O Ωp Ωm j φ) p =
      (canonicalRescaleMatrix Ωp Ωm i i : ℂ) * (canonicalRescaleMatrix Ωp Ωm j j : ℂ) *
        transformedPhaseSpaceVecOp ω₁ ω₂ γ O i
          (transformedPhaseSpaceVecOp ω₁ ω₂ γ O j φ) p := by
    have hfun : rescaledPhaseSpaceVecOp ω₁ ω₂ γ O Ωp Ωm j φ =
        fun q ↦ (canonicalRescaleMatrix Ωp Ωm j j : ℂ) *
          transformedPhaseSpaceVecOp ω₁ ω₂ γ O j φ q := rfl
    rw [rescaledPhaseSpaceVecOp_apply, hfun,
      transformedPhaseSpaceVecOp_const_mul ω₁ ω₂ γ O _ hVj i p]
    ring
  have h2 : rescaledPhaseSpaceVecOp ω₁ ω₂ γ O Ωp Ωm j
      (rescaledPhaseSpaceVecOp ω₁ ω₂ γ O Ωp Ωm i φ) p =
      (canonicalRescaleMatrix Ωp Ωm i i : ℂ) * (canonicalRescaleMatrix Ωp Ωm j j : ℂ) *
        transformedPhaseSpaceVecOp ω₁ ω₂ γ O j
          (transformedPhaseSpaceVecOp ω₁ ω₂ γ O i φ) p := by
    have hfun : rescaledPhaseSpaceVecOp ω₁ ω₂ γ O Ωp Ωm i φ =
        fun q ↦ (canonicalRescaleMatrix Ωp Ωm i i : ℂ) *
          transformedPhaseSpaceVecOp ω₁ ω₂ γ O i φ q := rfl
    rw [rescaledPhaseSpaceVecOp_apply, hfun,
      transformedPhaseSpaceVecOp_const_mul ω₁ ω₂ γ O _ hVi j p]
    ring
  rw [h1, h2, ← mul_sub, transformedPhaseSpaceVecOp_comm_eq_matrix ω₁ ω₂ γ O hφ i j p, hM]
  have hconj := congr_fun (congr_fun (canonicalRescaleMatrix_conj Ωp Ωm hΩp hΩm) i) j
  have hdiag : (canonicalRescaleMatrix Ωp Ωm * blockDiagCommMatrix Ωp Ωm *
      canonicalRescaleMatrix Ωp Ωm) i j =
      canonicalRescaleMatrix Ωp Ωm i i * blockDiagCommMatrix Ωp Ωm i j *
        canonicalRescaleMatrix Ωp Ωm j j := by
    rw [canonicalRescaleMatrix_def]
    simp [Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [hdiag] at hconj
  have hc : ((canonicalRescaleMatrix Ωp Ωm i i * canonicalRescaleMatrix Ωp Ωm j j *
      blockDiagCommMatrix Ωp Ωm i j : ℝ) : ℂ) =
      ((stdSymplecticMatrix4 i j : ℝ) : ℂ) := by
    exact_mod_cast (by linarith [hconj] :
      canonicalRescaleMatrix Ωp Ωm i i * canonicalRescaleMatrix Ωp Ωm j j *
        blockDiagCommMatrix Ωp Ωm i j = stdSymplecticMatrix4 i j)
  calc (canonicalRescaleMatrix Ωp Ωm i i : ℂ) * (canonicalRescaleMatrix Ωp Ωm j j : ℂ) *
        (Complex.I * ((blockDiagCommMatrix Ωp Ωm i j : ℝ) : ℂ) * φ p)
      = Complex.I * ((canonicalRescaleMatrix Ωp Ωm i i * canonicalRescaleMatrix Ωp Ωm j j *
          blockDiagCommMatrix Ωp Ωm i j : ℝ) : ℂ) * φ p := by push_cast; ring
    _ = Complex.I * ((stdSymplecticMatrix4 i j : ℝ) : ℂ) * φ p := by rw [hc]

/-- **Unbroken-Phase Operator Reduction (Eqs. 24–26, `toda.tex:546-601`)**: For any
$\omega, \gamma \in \mathbb{R}$ with $\omega^2 > \frac{4}{9}\gamma^2$, there exists
$O \in O(4)$ such that the transformed and rescaled differential operators
$W = D O^T U = (x_{\mathrm{op}}, p_{x,\mathrm{op}}, y_{\mathrm{op}}, p_{y,\mathrm{op}})$
satisfy both the canonical commutation relations $[W_i, W_j]\varphi = i (J_4)_{ij}\varphi$
and the exact operator decomposition
$\tilde{H}\varphi = \frac{\Omega_+}{2}(x_{\mathrm{op}}^2 + p_{x,\mathrm{op}}^2)\varphi +
\frac{\Omega_-}{2}(y_{\mathrm{op}}^2 + p_{y,\mathrm{op}}^2)\varphi$ on
$C^2(\mathbb{R}^2, \mathbb{C})$. -/
theorem exists_rescaledPhaseSpaceVecOp_reduction (ω γ : ℝ) (h : (4 / 9) * γ ^ 2 < ω ^ 2) :
    let ω₁ := Real.sqrt (omega1Sq ω)
    let ω₂ := Real.sqrt (omega2Sq ω γ)
    let Ωp := eigenFreqPlus ω γ
    let Ωm := eigenFreqMinus ω γ
    ∃ O : Matrix (Fin 4) (Fin 4) ℝ,
      O ∈ Matrix.orthogonalGroup (Fin 4) ℝ ∧
      (∀ {φ : ℝ × ℝ → ℂ}, ContDiff ℝ 2 φ → ∀ i j : Fin 4, ∀ p : ℝ × ℝ,
        rescaledPhaseSpaceVecOp ω₁ ω₂ γ O Ωp Ωm i
            (rescaledPhaseSpaceVecOp ω₁ ω₂ γ O Ωp Ωm j φ) p -
          rescaledPhaseSpaceVecOp ω₁ ω₂ γ O Ωp Ωm j
            (rescaledPhaseSpaceVecOp ω₁ ω₂ γ O Ωp Ωm i φ) p =
          Complex.I * ((stdSymplecticMatrix4 i j : ℝ) : ℂ) * φ p) ∧
      (∀ {φ : ℝ × ℝ → ℂ}, ContDiff ℝ 2 φ → ∀ p : ℝ × ℝ,
        harmonicLimitHam ω γ φ p =
          ((Ωp / 2 : ℝ) : ℂ) *
            (rescaledPhaseSpaceVecOp ω₁ ω₂ γ O Ωp Ωm 0
                (rescaledPhaseSpaceVecOp ω₁ ω₂ γ O Ωp Ωm 0 φ) p +
              rescaledPhaseSpaceVecOp ω₁ ω₂ γ O Ωp Ωm 1
                (rescaledPhaseSpaceVecOp ω₁ ω₂ γ O Ωp Ωm 1 φ) p) +
          ((Ωm / 2 : ℝ) : ℂ) *
            (rescaledPhaseSpaceVecOp ω₁ ω₂ γ O Ωp Ωm 2
                (rescaledPhaseSpaceVecOp ω₁ ω₂ γ O Ωp Ωm 2 φ) p +
              rescaledPhaseSpaceVecOp ω₁ ω₂ γ O Ωp Ωm 3
                (rescaledPhaseSpaceVecOp ω₁ ω₂ γ O Ωp Ωm 3 φ) p)) := by
  dsimp only
  obtain ⟨O, hO, hM⟩ := exists_orthogonal_blockDiag ω γ h
  obtain ⟨hΩm, hΩp⟩ := unbroken_phase_eigenFreq_pos ω γ h
  have hγ2 : 0 ≤ γ ^ 2 := sq_nonneg γ
  have h2 : 0 ≤ omega2Sq ω γ := by rw [omega2Sq_def]; linarith
  refine ⟨O, hO, fun hφ i j p ↦ ?_, fun hφ p ↦ ?_⟩
  · exact rescaledPhaseSpaceVecOp_comm_eq_stdSymplectic _ _ γ O _ _ hΩp hΩm hM hφ i j p
  · exact harmonicLimitHam_eq_rescaled_oscillator_of_orth ω γ h2 O hO.1 _ _ hΩp hΩm hφ p

/-! ### 3. Transformed Bosonic Ladder Operators & Factorization of `harmonicLimitHam` (Eq. 27) -/

/-- Transformed annihilation operator
$a = \frac{1}{\sqrt{2}}(p_{x,\mathrm{op}} - i x_{\mathrm{op}})$ for the $\Omega_+$ mode
acting directly in the $(X, Y)$ representation (`toda.tex:606-607`). -/
@[expose] def transformedAnnihilatePlus (ω₁ ω₂ γ : ℝ) (O : Matrix (Fin 4) (Fin 4) ℝ)
    (Ωp Ωm : ℝ) (φ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) *
    (rescaledPhaseSpaceVecOp ω₁ ω₂ γ O Ωp Ωm 1 φ p -
      Complex.I * rescaledPhaseSpaceVecOp ω₁ ω₂ γ O Ωp Ωm 0 φ p)

/-- Transformed creation operator
$a^\dagger = \frac{1}{\sqrt{2}}(p_{x,\mathrm{op}} + i x_{\mathrm{op}})$ for the $\Omega_+$ mode
acting directly in the $(X, Y)$ representation (`toda.tex:604-607`). -/
@[expose] def transformedCreatePlus (ω₁ ω₂ γ : ℝ) (O : Matrix (Fin 4) (Fin 4) ℝ)
    (Ωp Ωm : ℝ) (φ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) *
    (rescaledPhaseSpaceVecOp ω₁ ω₂ γ O Ωp Ωm 1 φ p +
      Complex.I * rescaledPhaseSpaceVecOp ω₁ ω₂ γ O Ωp Ωm 0 φ p)

/-- Transformed annihilation operator
$b = \frac{1}{\sqrt{2}}(p_{y,\mathrm{op}} - i y_{\mathrm{op}})$ for the $\Omega_-$ mode
acting directly in the $(X, Y)$ representation (`toda.tex:606-607`). -/
@[expose] def transformedAnnihilateMinus (ω₁ ω₂ γ : ℝ) (O : Matrix (Fin 4) (Fin 4) ℝ)
    (Ωp Ωm : ℝ) (φ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) *
    (rescaledPhaseSpaceVecOp ω₁ ω₂ γ O Ωp Ωm 3 φ p -
      Complex.I * rescaledPhaseSpaceVecOp ω₁ ω₂ γ O Ωp Ωm 2 φ p)

/-- Transformed creation operator
$b^\dagger = \frac{1}{\sqrt{2}}(p_{y,\mathrm{op}} + i y_{\mathrm{op}})$ for the $\Omega_-$ mode
acting directly in the $(X, Y)$ representation (`toda.tex:604-607`). -/
@[expose] def transformedCreateMinus (ω₁ ω₂ γ : ℝ) (O : Matrix (Fin 4) (Fin 4) ℝ)
    (Ωp Ωm : ℝ) (φ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) *
    (rescaledPhaseSpaceVecOp ω₁ ω₂ γ O Ωp Ωm 3 φ p +
      Complex.I * rescaledPhaseSpaceVecOp ω₁ ω₂ γ O Ωp Ωm 2 φ p)

private lemma rescaled_lin_comb (ω₁ ω₂ γ : ℝ) (O : Matrix (Fin 4) (Fin 4) ℝ) (Ωp Ωm : ℝ)
    (c b : ℂ) (i j k : Fin 4) {φ : ℝ × ℝ → ℂ} (hφ : ContDiff ℝ 2 φ) (p : ℝ × ℝ) :
    rescaledPhaseSpaceVecOp ω₁ ω₂ γ O Ωp Ωm i
        (fun q ↦ c * (rescaledPhaseSpaceVecOp ω₁ ω₂ γ O Ωp Ωm j φ q +
          b * rescaledPhaseSpaceVecOp ω₁ ω₂ γ O Ωp Ωm k φ q)) p =
      c * (rescaledPhaseSpaceVecOp ω₁ ω₂ γ O Ωp Ωm i
          (rescaledPhaseSpaceVecOp ω₁ ω₂ γ O Ωp Ωm j φ) p +
        b * rescaledPhaseSpaceVecOp ω₁ ω₂ γ O Ωp Ωm i
          (rescaledPhaseSpaceVecOp ω₁ ω₂ γ O Ωp Ωm k φ) p) := by
  have hj := contDiff_rescaledPhaseSpaceVecOp ω₁ ω₂ γ O Ωp Ωm hφ j
  have hk := contDiff_rescaledPhaseSpaceVecOp ω₁ ω₂ γ O Ωp Ωm hφ k
  rw [rescaledPhaseSpaceVecOp_const_mul ω₁ ω₂ γ O Ωp Ωm c (hj.add (contDiff_const.mul hk)),
    rescaledPhaseSpaceVecOp_add ω₁ ω₂ γ O Ωp Ωm hj (contDiff_const.mul hk),
    rescaledPhaseSpaceVecOp_const_mul ω₁ ω₂ γ O Ωp Ωm b hk]

private lemma transformed_ladder_factor_mode (ω₁ ω₂ γ : ℝ) (O : Matrix (Fin 4) (Fin 4) ℝ)
    (Ωp Ωm : ℝ) (hΩp : 0 < Ωp) (hΩm : 0 < Ωm)
    (hM : Oᵀ * phaseSpaceCommMatrix ω₁ ω₂ γ * O = blockDiagCommMatrix Ωp Ωm)
    {φ : ℝ × ℝ → ℂ} (hφ : ContDiff ℝ 2 φ) (i₀ i₁ : Fin 4)
    (h01 : stdSymplecticMatrix4 i₀ i₁ = 1) (p : ℝ × ℝ) :
    let W := rescaledPhaseSpaceVecOp ω₁ ω₂ γ O Ωp Ωm
    let A := fun ψ q ↦ ((1 / Real.sqrt 2 : ℝ) : ℂ) * (W i₁ ψ q - Complex.I * W i₀ ψ q)
    let Ad := fun ψ q ↦ ((1 / Real.sqrt 2 : ℝ) : ℂ) * (W i₁ ψ q + Complex.I * W i₀ ψ q)
    (Ad (A φ) p + (1 / 2 : ℂ) * φ p =
        (1 / 2 : ℂ) * (W i₀ (W i₀ φ) p + W i₁ (W i₁ φ) p)) ∧
      (A (Ad φ) p - Ad (A φ) p = φ p) := by
  dsimp only
  set W := rescaledPhaseSpaceVecOp ω₁ ω₂ γ O Ωp Ωm
  have hcomm01 :=
    rescaledPhaseSpaceVecOp_comm_eq_stdSymplectic ω₁ ω₂ γ O Ωp Ωm hΩp hΩm hM hφ i₀ i₁ p
  rw [h01, Complex.ofReal_one, mul_one] at hcomm01
  have hW_add_sub :
      (fun q ↦ ((1 / Real.sqrt 2 : ℝ) : ℂ) * (W i₁ φ q + (-Complex.I) * W i₀ φ q)) =
        fun q ↦ ((1 / Real.sqrt 2 : ℝ) : ℂ) * (W i₁ φ q - Complex.I * W i₀ φ q) := by
    ext q; ring
  have hAdA :
      ((1 / Real.sqrt 2 : ℝ) : ℂ) *
          (W i₁ (fun q ↦ ((1 / Real.sqrt 2 : ℝ) : ℂ) * (W i₁ φ q - Complex.I * W i₀ φ q)) p +
            Complex.I *
              W i₀ (fun q ↦
                ((1 / Real.sqrt 2 : ℝ) : ℂ) * (W i₁ φ q - Complex.I * W i₀ φ q)) p) =
        (1 / 2 : ℂ) *
          (W i₀ (W i₀ φ) p + W i₁ (W i₁ φ) p +
            Complex.I * (W i₀ (W i₁ φ) p - W i₁ (W i₀ φ) p)) := by
    rw [← hW_add_sub]
    dsimp only [W]
    rw [rescaled_lin_comb ω₁ ω₂ γ O Ωp Ωm _ (-Complex.I) i₁ i₁ i₀ hφ p,
      rescaled_lin_comb ω₁ ω₂ γ O Ωp Ωm _ (-Complex.I) i₀ i₁ i₀ hφ p]
    have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hs2_ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : Real.sqrt 2 ≠ 0)
    push_cast
    field_simp [hs2_ne]
    rw [hs2]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hAAd :
      ((1 / Real.sqrt 2 : ℝ) : ℂ) *
          (W i₁ (fun q ↦ ((1 / Real.sqrt 2 : ℝ) : ℂ) * (W i₁ φ q + Complex.I * W i₀ φ q)) p -
            Complex.I *
              W i₀ (fun q ↦
                ((1 / Real.sqrt 2 : ℝ) : ℂ) * (W i₁ φ q + Complex.I * W i₀ φ q)) p) =
        (1 / 2 : ℂ) *
          (W i₀ (W i₀ φ) p + W i₁ (W i₁ φ) p -
            Complex.I * (W i₀ (W i₁ φ) p - W i₁ (W i₀ φ) p)) := by
    dsimp only [W]
    rw [rescaled_lin_comb ω₁ ω₂ γ O Ωp Ωm _ Complex.I i₁ i₁ i₀ hφ p,
      rescaled_lin_comb ω₁ ω₂ γ O Ωp Ωm _ Complex.I i₀ i₁ i₀ hφ p]
    have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hs2_ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : Real.sqrt 2 ≠ 0)
    push_cast
    field_simp [hs2_ne]
    rw [hs2]
    ring_nf
    rw [Complex.I_sq]
    ring
  change _ ∧ _
  rw [hAdA, hAAd]
  have hcomm01' : W i₀ (W i₁ φ) p - W i₁ (W i₀ φ) p = Complex.I * φ p := hcomm01
  rw [hcomm01']
  constructor
  · ring_nf; rw [Complex.I_sq]; ring
  · ring_nf; rw [Complex.I_sq]; ring

/-- Transformed bosonic commutation relation $[A_+, A_+^\dagger]\varphi = \varphi$ on
$C^2(\mathbb{R}^2, \mathbb{C})$. -/
theorem transformedAnnihilatePlus_createPlus_comm (ω₁ ω₂ γ : ℝ) (O : Matrix (Fin 4) (Fin 4) ℝ)
    (Ωp Ωm : ℝ) (hΩp : 0 < Ωp) (hΩm : 0 < Ωm)
    (hM : Oᵀ * phaseSpaceCommMatrix ω₁ ω₂ γ * O = blockDiagCommMatrix Ωp Ωm)
    {φ : ℝ × ℝ → ℂ} (hφ : ContDiff ℝ 2 φ) (p : ℝ × ℝ) :
    transformedAnnihilatePlus ω₁ ω₂ γ O Ωp Ωm
        (transformedCreatePlus ω₁ ω₂ γ O Ωp Ωm φ) p -
      transformedCreatePlus ω₁ ω₂ γ O Ωp Ωm
        (transformedAnnihilatePlus ω₁ ω₂ γ O Ωp Ωm φ) p = φ p :=
  (transformed_ladder_factor_mode ω₁ ω₂ γ O Ωp Ωm hΩp hΩm hM hφ 0 1
    (by rw [stdSymplecticMatrix4_def]; simp) p).2

/-- Transformed bosonic commutation relation $[A_-, A_-^\dagger]\varphi = \varphi$ on
$C^2(\mathbb{R}^2, \mathbb{C})$. -/
theorem transformedAnnihilateMinus_createMinus_comm (ω₁ ω₂ γ : ℝ) (O : Matrix (Fin 4) (Fin 4) ℝ)
    (Ωp Ωm : ℝ) (hΩp : 0 < Ωp) (hΩm : 0 < Ωm)
    (hM : Oᵀ * phaseSpaceCommMatrix ω₁ ω₂ γ * O = blockDiagCommMatrix Ωp Ωm)
    {φ : ℝ × ℝ → ℂ} (hφ : ContDiff ℝ 2 φ) (p : ℝ × ℝ) :
    transformedAnnihilateMinus ω₁ ω₂ γ O Ωp Ωm
        (transformedCreateMinus ω₁ ω₂ γ O Ωp Ωm φ) p -
      transformedCreateMinus ω₁ ω₂ γ O Ωp Ωm
        (transformedAnnihilateMinus ω₁ ω₂ γ O Ωp Ωm φ) p = φ p :=
  (transformed_ladder_factor_mode ω₁ ω₂ γ O Ωp Ωm hΩp hΩm hM hφ 2 3
    (by rw [stdSymplecticMatrix4_def]; simp) p).2

private lemma transformed_ladder_cross_comm (ω₁ ω₂ γ : ℝ) (O : Matrix (Fin 4) (Fin 4) ℝ)
    (Ωp Ωm : ℝ) (hΩp : 0 < Ωp) (hΩm : 0 < Ωm)
    (hM : Oᵀ * phaseSpaceCommMatrix ω₁ ω₂ γ * O = blockDiagCommMatrix Ωp Ωm)
    {φ : ℝ × ℝ → ℂ} (hφ : ContDiff ℝ 2 φ) (s₁ s₂ : ℂ) (p : ℝ × ℝ) :
    let W := rescaledPhaseSpaceVecOp ω₁ ω₂ γ O Ωp Ωm
    let Ap := fun ψ q ↦ ((1 / Real.sqrt 2 : ℝ) : ℂ) * (W 1 ψ q + s₁ * W 0 ψ q)
    let Am := fun ψ q ↦ ((1 / Real.sqrt 2 : ℝ) : ℂ) * (W 3 ψ q + s₂ * W 2 ψ q)
    Ap (Am φ) p - Am (Ap φ) p = 0 := by
  dsimp only
  have hcomm := fun i j ↦
    rescaledPhaseSpaceVecOp_comm_eq_stdSymplectic ω₁ ω₂ γ O Ωp Ωm hΩp hΩm hM hφ i j p
  have hJ13 : stdSymplecticMatrix4 1 3 = 0 := by rw [stdSymplecticMatrix4_def]; rfl
  have hJ12 : stdSymplecticMatrix4 1 2 = 0 := by rw [stdSymplecticMatrix4_def]; rfl
  have hJ03 : stdSymplecticMatrix4 0 3 = 0 := by rw [stdSymplecticMatrix4_def]; rfl
  have hJ02 : stdSymplecticMatrix4 0 2 = 0 := by rw [stdSymplecticMatrix4_def]; rfl
  have h13 := hcomm 1 3
  rw [hJ13, Complex.ofReal_zero, mul_zero, zero_mul] at h13
  have h12 := hcomm 1 2
  rw [hJ12, Complex.ofReal_zero, mul_zero, zero_mul] at h12
  have h03 := hcomm 0 3
  rw [hJ03, Complex.ofReal_zero, mul_zero, zero_mul] at h03
  have h02 := hcomm 0 2
  rw [hJ02, Complex.ofReal_zero, mul_zero, zero_mul] at h02
  rw [rescaled_lin_comb ω₁ ω₂ γ O Ωp Ωm _ s₂ 1 3 2 hφ p,
    rescaled_lin_comb ω₁ ω₂ γ O Ωp Ωm _ s₂ 0 3 2 hφ p,
    rescaled_lin_comb ω₁ ω₂ γ O Ωp Ωm _ s₁ 3 1 0 hφ p,
    rescaled_lin_comb ω₁ ω₂ γ O Ωp Ωm _ s₁ 2 1 0 hφ p]
  linear_combination ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ 2 *
    (h13 + s₂ * h12 + s₁ * h03 + s₁ * s₂ * h02)

/-- Cross-mode bosonic commutation relation $[A_+, A_-]\varphi = 0$ on
$C^2(\mathbb{R}^2, \mathbb{C})$. -/
theorem transformedAnnihilatePlus_annihilateMinus_comm (ω₁ ω₂ γ : ℝ) (O : Matrix (Fin 4) (Fin 4) ℝ)
    (Ωp Ωm : ℝ) (hΩp : 0 < Ωp) (hΩm : 0 < Ωm)
    (hM : Oᵀ * phaseSpaceCommMatrix ω₁ ω₂ γ * O = blockDiagCommMatrix Ωp Ωm)
    {φ : ℝ × ℝ → ℂ} (hφ : ContDiff ℝ 2 φ) (p : ℝ × ℝ) :
    transformedAnnihilatePlus ω₁ ω₂ γ O Ωp Ωm
        (transformedAnnihilateMinus ω₁ ω₂ γ O Ωp Ωm φ) p -
      transformedAnnihilateMinus ω₁ ω₂ γ O Ωp Ωm
        (transformedAnnihilatePlus ω₁ ω₂ γ O Ωp Ωm φ) p = 0 := by
  have hc := transformed_ladder_cross_comm ω₁ ω₂ γ O Ωp Ωm hΩp hΩm hM hφ
    (-Complex.I) (-Complex.I) p
  simpa [transformedAnnihilatePlus, transformedAnnihilateMinus, sub_eq_add_neg, neg_mul] using hc

/-- Cross-mode bosonic commutation relation $[A_+, A_-^\dagger]\varphi = 0$ on
$C^2(\mathbb{R}^2, \mathbb{C})$. -/
theorem transformedAnnihilatePlus_createMinus_comm (ω₁ ω₂ γ : ℝ) (O : Matrix (Fin 4) (Fin 4) ℝ)
    (Ωp Ωm : ℝ) (hΩp : 0 < Ωp) (hΩm : 0 < Ωm)
    (hM : Oᵀ * phaseSpaceCommMatrix ω₁ ω₂ γ * O = blockDiagCommMatrix Ωp Ωm)
    {φ : ℝ × ℝ → ℂ} (hφ : ContDiff ℝ 2 φ) (p : ℝ × ℝ) :
    transformedAnnihilatePlus ω₁ ω₂ γ O Ωp Ωm
        (transformedCreateMinus ω₁ ω₂ γ O Ωp Ωm φ) p -
      transformedCreateMinus ω₁ ω₂ γ O Ωp Ωm
        (transformedAnnihilatePlus ω₁ ω₂ γ O Ωp Ωm φ) p = 0 := by
  have hc := transformed_ladder_cross_comm ω₁ ω₂ γ O Ωp Ωm hΩp hΩm hM hφ
    (-Complex.I) Complex.I p
  simpa [transformedAnnihilatePlus, transformedCreateMinus, sub_eq_add_neg, neg_mul] using hc

/-- Exact operator-level ladder factorization
$\tilde{H}\varphi = \Omega_+(A_+^\dagger A_+ + \frac{1}{2})\varphi +
\Omega_-(A_-^\dagger A_- + \frac{1}{2})\varphi$ (Eq. 27) directly on `harmonicLimitHam` in
rotated coordinates $(X, Y)$ throughout the unbroken $\mathcal{PT}$-symmetric phase
($\omega^2 > \frac{4}{9}\gamma^2$), bundled with the $O(4)$ block-diagonalization witness and the
bosonic ladder commutation relations for the same orthogonal matrix $O$. -/
theorem harmonicLimitHam_eq_transformed_ladder (ω γ : ℝ) (h : (4 / 9) * γ ^ 2 < ω ^ 2) :
    let ω₁ := Real.sqrt (omega1Sq ω)
    let ω₂ := Real.sqrt (omega2Sq ω γ)
    let Ωp := eigenFreqPlus ω γ
    let Ωm := eigenFreqMinus ω γ
    ∃ O : Matrix (Fin 4) (Fin 4) ℝ,
      O ∈ Matrix.orthogonalGroup (Fin 4) ℝ ∧
      Oᵀ * phaseSpaceCommMatrix ω₁ ω₂ γ * O = blockDiagCommMatrix Ωp Ωm ∧
      (∀ {φ : ℝ × ℝ → ℂ}, ContDiff ℝ 2 φ → ∀ p : ℝ × ℝ,
        (transformedAnnihilatePlus ω₁ ω₂ γ O Ωp Ωm
            (transformedCreatePlus ω₁ ω₂ γ O Ωp Ωm φ) p -
          transformedCreatePlus ω₁ ω₂ γ O Ωp Ωm
            (transformedAnnihilatePlus ω₁ ω₂ γ O Ωp Ωm φ) p = φ p) ∧
        (transformedAnnihilateMinus ω₁ ω₂ γ O Ωp Ωm
            (transformedCreateMinus ω₁ ω₂ γ O Ωp Ωm φ) p -
          transformedCreateMinus ω₁ ω₂ γ O Ωp Ωm
            (transformedAnnihilateMinus ω₁ ω₂ γ O Ωp Ωm φ) p = φ p) ∧
        (transformedAnnihilatePlus ω₁ ω₂ γ O Ωp Ωm
            (transformedAnnihilateMinus ω₁ ω₂ γ O Ωp Ωm φ) p -
          transformedAnnihilateMinus ω₁ ω₂ γ O Ωp Ωm
            (transformedAnnihilatePlus ω₁ ω₂ γ O Ωp Ωm φ) p = 0) ∧
        (transformedAnnihilatePlus ω₁ ω₂ γ O Ωp Ωm
            (transformedCreateMinus ω₁ ω₂ γ O Ωp Ωm φ) p -
          transformedCreateMinus ω₁ ω₂ γ O Ωp Ωm
            (transformedAnnihilatePlus ω₁ ω₂ γ O Ωp Ωm φ) p = 0)) ∧
      (∀ {φ : ℝ × ℝ → ℂ}, ContDiff ℝ 2 φ → ∀ p : ℝ × ℝ,
        harmonicLimitHam ω γ φ p =
          (Ωp : ℂ) *
              (transformedCreatePlus ω₁ ω₂ γ O Ωp Ωm
                  (transformedAnnihilatePlus ω₁ ω₂ γ O Ωp Ωm φ) p +
                (1 / 2 : ℂ) * φ p) +
            (Ωm : ℂ) *
              (transformedCreateMinus ω₁ ω₂ γ O Ωp Ωm
                  (transformedAnnihilateMinus ω₁ ω₂ γ O Ωp Ωm φ) p +
                (1 / 2 : ℂ) * φ p)) := by
  dsimp only
  obtain ⟨O, hO, hM⟩ := exists_orthogonal_blockDiag ω γ h
  obtain ⟨hΩm, hΩp⟩ := unbroken_phase_eigenFreq_pos ω γ h
  have hγ2 : 0 ≤ γ ^ 2 := sq_nonneg γ
  have h2 : 0 ≤ omega2Sq ω γ := by rw [omega2Sq_def]; linarith
  refine ⟨O, hO, hM, fun {φ} hφ p ↦
    ⟨transformedAnnihilatePlus_createPlus_comm _ _ γ O _ _ hΩp hΩm hM hφ p,
     transformedAnnihilateMinus_createMinus_comm _ _ γ O _ _ hΩp hΩm hM hφ p,
     transformedAnnihilatePlus_annihilateMinus_comm _ _ γ O _ _ hΩp hΩm hM hφ p,
     transformedAnnihilatePlus_createMinus_comm _ _ γ O _ _ hΩp hΩm hM hφ p⟩,
    fun {φ} hφ p ↦ ?_⟩
  have hplus := (transformed_ladder_factor_mode _ _ γ O _ _ hΩp hΩm hM hφ 0 1
    (by rw [stdSymplecticMatrix4_def]; simp) p).1
  have hminus := (transformed_ladder_factor_mode _ _ γ O _ _ hΩp hΩm hM hφ 2 3
    (by rw [stdSymplecticMatrix4_def]; simp) p).1
  rw [harmonicLimitHam_eq_rescaled_oscillator_of_orth ω γ h2 O hO.1 _ _ hΩp hΩm hφ p]
  have hp1 : ((eigenFreqPlus ω γ / 2 : ℝ) : ℂ) *
      (rescaledPhaseSpaceVecOp (Real.sqrt (omega1Sq ω)) (Real.sqrt (omega2Sq ω γ)) γ O
          (eigenFreqPlus ω γ) (eigenFreqMinus ω γ) 0
          (rescaledPhaseSpaceVecOp (Real.sqrt (omega1Sq ω)) (Real.sqrt (omega2Sq ω γ)) γ O
            (eigenFreqPlus ω γ) (eigenFreqMinus ω γ) 0 φ) p +
        rescaledPhaseSpaceVecOp (Real.sqrt (omega1Sq ω)) (Real.sqrt (omega2Sq ω γ)) γ O
          (eigenFreqPlus ω γ) (eigenFreqMinus ω γ) 1
          (rescaledPhaseSpaceVecOp (Real.sqrt (omega1Sq ω)) (Real.sqrt (omega2Sq ω γ)) γ O
            (eigenFreqPlus ω γ) (eigenFreqMinus ω γ) 1 φ) p) =
      (eigenFreqPlus ω γ : ℂ) *
        (transformedCreatePlus (Real.sqrt (omega1Sq ω)) (Real.sqrt (omega2Sq ω γ)) γ O
            (eigenFreqPlus ω γ) (eigenFreqMinus ω γ)
            (transformedAnnihilatePlus (Real.sqrt (omega1Sq ω)) (Real.sqrt (omega2Sq ω γ)) γ O
              (eigenFreqPlus ω γ) (eigenFreqMinus ω γ) φ) p +
          (1 / 2 : ℂ) * φ p) := by
    rw [show transformedCreatePlus (Real.sqrt (omega1Sq ω)) (Real.sqrt (omega2Sq ω γ)) γ O
          (eigenFreqPlus ω γ) (eigenFreqMinus ω γ)
          (transformedAnnihilatePlus (Real.sqrt (omega1Sq ω)) (Real.sqrt (omega2Sq ω γ)) γ O
            (eigenFreqPlus ω γ) (eigenFreqMinus ω γ) φ) p +
        (1 / 2 : ℂ) * φ p =
        (1 / 2 : ℂ) * _ from hplus]
    push_cast; ring
  have hm1 : ((eigenFreqMinus ω γ / 2 : ℝ) : ℂ) *
      (rescaledPhaseSpaceVecOp (Real.sqrt (omega1Sq ω)) (Real.sqrt (omega2Sq ω γ)) γ O
          (eigenFreqPlus ω γ) (eigenFreqMinus ω γ) 2
          (rescaledPhaseSpaceVecOp (Real.sqrt (omega1Sq ω)) (Real.sqrt (omega2Sq ω γ)) γ O
            (eigenFreqPlus ω γ) (eigenFreqMinus ω γ) 2 φ) p +
        rescaledPhaseSpaceVecOp (Real.sqrt (omega1Sq ω)) (Real.sqrt (omega2Sq ω γ)) γ O
          (eigenFreqPlus ω γ) (eigenFreqMinus ω γ) 3
          (rescaledPhaseSpaceVecOp (Real.sqrt (omega1Sq ω)) (Real.sqrt (omega2Sq ω γ)) γ O
            (eigenFreqPlus ω γ) (eigenFreqMinus ω γ) 3 φ) p) =
      (eigenFreqMinus ω γ : ℂ) *
        (transformedCreateMinus (Real.sqrt (omega1Sq ω)) (Real.sqrt (omega2Sq ω γ)) γ O
            (eigenFreqPlus ω γ) (eigenFreqMinus ω γ)
            (transformedAnnihilateMinus (Real.sqrt (omega1Sq ω)) (Real.sqrt (omega2Sq ω γ)) γ O
              (eigenFreqPlus ω γ) (eigenFreqMinus ω γ) φ) p +
          (1 / 2 : ℂ) * φ p) := by
    rw [show transformedCreateMinus (Real.sqrt (omega1Sq ω)) (Real.sqrt (omega2Sq ω γ)) γ O
          (eigenFreqPlus ω γ) (eigenFreqMinus ω γ)
          (transformedAnnihilateMinus (Real.sqrt (omega1Sq ω)) (Real.sqrt (omega2Sq ω γ)) γ O
            (eigenFreqPlus ω γ) (eigenFreqMinus ω γ) φ) p +
        (1 / 2 : ℂ) * φ p =
        (1 / 2 : ℂ) * _ from hminus]
    push_cast; ring
  rw [hp1, hm1]

end Papers.arxiv_2310_20217

end
