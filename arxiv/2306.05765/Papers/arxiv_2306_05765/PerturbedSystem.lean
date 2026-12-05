module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anatoly Neishtadt, "On change of slow
   variables at crossing the separatrices", arXiv:2306.05765, https://arxiv.org/abs/2306.05765.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Perturbed Hamiltonian Systems, Energy Evolution, and Near-Separatrix Expansions

Formalization of Sections 1 and 2 of Anatoly Neishtadt, "On change of slow variables at crossing
the separatrices" (`arXiv:2306.05765`).

## Main declarations

- `Papers.arxiv_2306_05765.PerturbedHamSystem`: perturbed one-degree-of-freedom Hamiltonian
  system on `(p, q, z) : ℝ × ℝ × EuclideanSpace ℝ (Fin d)` with saddle curve `(p_C(z), q_C(z))`.
- `Papers.arxiv_2306_05765.partialP`, `partialQ`, `partialZ`, `partialPP`, `partialPQ`,
  `partialQP`, `partialQQ`, and `PerturbedHamSystem.IsSaddleAt`: Fréchet partial derivatives,
  mixed-partial symmetry, and hyperbolic saddle condition ($C^2$, vanishing fast gradient, and
  negative $2 \times 2$ Hessian determinant).
- `Papers.arxiv_2306_05765.PerturbedHamSystem.perturbedField`,
  `PerturbedHamSystem.IsPerturbedTrajectory`: perturbed vector field and ODE trajectory predicate.
- `PerturbedHamSystem.saddleEnergy`, `PerturbedHamSystem.relEnergy`,
  `PerturbedHamSystem.fzSaddle`, `PerturbedHamSystem.Fz`, `PerturbedHamSystem.fh`: saddle energy
  $h_C$, relative energy $E = H - h_C$, and the averaging quantities $f_{z,C}$, $F_z$, and $f_h$.
- `PerturbedHamSystem.hasDerivAt_relEnergy_zero`,
  `PerturbedHamSystem.relEnergy_eq_of_isPerturbedTrajectory_zero`,
  `PerturbedHamSystem.hasDerivAt_relEnergy`, `PerturbedHamSystem.hasDerivAt_relEnergy_of_indep`:
  exact unperturbed energy conservation and perturbed ODE energy-evolution chain rules.
- `Papers.arxiv_2306_05765.approxPeriod`, `outerAvgUh1`, `outerAvgUz1`, `innerAvgUh1`,
  `innerAvgUz1`, `avgVarChange`: near-separatrix period approximation, first-order averaging
  integrals with their $h \to 0^+$ and $h \to 0^-$ limits, and the second-order averaging change
  of variables.
- `Papers.arxiv_2306_05765.stdSaddleSystem`: concrete nontrivial saddle witness with
  $z$-dependent saddle curve, perturbation, and trajectory verification.

## Source correspondence

From `slow_jump.tex`:
- Section 1 (`\label{ss2.1}`, eq. `\eqref{perturbed}`): `PerturbedHamSystem`,
  `PerturbedHamSystem.perturbedField`, `PerturbedHamSystem.IsPerturbedTrajectory`, and the
  unperturbed (`ε = 0`, `z = const`) conservation theorems.
- Section 2: `PerturbedHamSystem.saddleEnergy`, `PerturbedHamSystem.relEnergy`,
  `PerturbedHamSystem.fzSaddle`, `PerturbedHamSystem.Fz`, `PerturbedHamSystem.fh`,
  `approxPeriod`, `outerAvgUh1`, `outerAvgUz1`, `innerAvgUh1`, `innerAvgUz1`, `avgVarChange`,
  and the near-separatrix limits `tendsto_outerAvgUh1_nhdsGT`, `tendsto_outerAvgUz1_nhdsGT`,
  `tendsto_innerAvgUh1_nhdsLT`, and `tendsto_innerAvgUz1_nhdsLT` (justifying the outer and inner
  asymptotic steps for $U_{z,N}$ in Section 3).

## Formalization Notes

- Section 2 (`F_z`): typographical omission of subscript $z$ in $f(p, q, z, 0)$, corrected in
  `PerturbedHamSystem.Fz`.
- Section 2 (inner $u_{h,1}$ asymptotic): denominator misprint $b_1$ for $b_i$ when $i = 2$,
  corrected in `innerAvgUh1` (see `README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2306_05765

open Filter Topology

/-! ### Perturbed Hamiltonian systems and saddle points -/

/-- A perturbed one-degree-of-freedom Hamiltonian system with $d$-dimensional slow variable
$z \in \mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,d)$ and phase coordinates $(p, q, z) \in
\mathbb{R} \times \mathbb{R} \times \mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,d)$,
equipped with a distinguished saddle point curve $z \mapsto (p_C(z), q_C(z))$. -/
@[ext]
structure PerturbedHamSystem (d : ℕ) where
  /-- Unperturbed Hamiltonian $H(p, q, z)$. -/
  H : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ
  /-- Fast momentum perturbation $f_p(p, q, z, \varepsilon)$. -/
  fp : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ → ℝ
  /-- Fast coordinate perturbation $f_q(p, q, z, \varepsilon)$. -/
  fq : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ → ℝ
  /-- Slow perturbation $f_z(p, q, z, \varepsilon)$. -/
  fz : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)
  /-- Momentum coordinate $p_C(z)$ of the unperturbed saddle point. -/
  saddleP : EuclideanSpace ℝ (Fin d) → ℝ
  /-- Position coordinate $q_C(z)$ of the unperturbed saddle point. -/
  saddleQ : EuclideanSpace ℝ (Fin d) → ℝ

/-- Definitional equality for the extensionality characterization of `PerturbedHamSystem`. -/
lemma PerturbedHamSystem.ext_def {d : ℕ} (S₁ S₂ : PerturbedHamSystem d) :
    (S₁ = S₂) =
      (S₁.H = S₂.H ∧ S₁.fp = S₂.fp ∧ S₁.fq = S₂.fq ∧ S₁.fz = S₂.fz ∧
        S₁.saddleP = S₂.saddleP ∧ S₁.saddleQ = S₂.saddleQ) := by
  exact propext PerturbedHamSystem.ext_iff

/-- The saddle point $C(z) = (p_C(z), q_C(z), z)$ in the full phase space. -/
def PerturbedHamSystem.saddlePt {d : ℕ} (S : PerturbedHamSystem d)
    (z : EuclideanSpace ℝ (Fin d)) : ℝ × ℝ × EuclideanSpace ℝ (Fin d) :=
  (S.saddleP z, S.saddleQ z, z)

/-- Definitional equality for `PerturbedHamSystem.saddlePt`. -/
lemma PerturbedHamSystem.saddlePt_def {d : ℕ} (S : PerturbedHamSystem d) :
    S.saddlePt = fun z ↦ (S.saddleP z, S.saddleQ z, z) := rfl

/-- First coordinate of `PerturbedHamSystem.saddlePt`. -/
@[simp, grind =]
lemma PerturbedHamSystem.saddlePt_fst {d : ℕ} (S : PerturbedHamSystem d)
    (z : EuclideanSpace ℝ (Fin d)) : (S.saddlePt z).1 = S.saddleP z := rfl

/-- Second coordinate of `PerturbedHamSystem.saddlePt`. -/
@[simp, grind =]
lemma PerturbedHamSystem.saddlePt_snd_fst {d : ℕ} (S : PerturbedHamSystem d)
    (z : EuclideanSpace ℝ (Fin d)) : (S.saddlePt z).2.1 = S.saddleQ z := rfl

/-- Slow coordinate of `PerturbedHamSystem.saddlePt`. -/
@[simp, grind =]
lemma PerturbedHamSystem.saddlePt_snd_snd {d : ℕ} (S : PerturbedHamSystem d)
    (z : EuclideanSpace ℝ (Fin d)) : (S.saddlePt z).2.2 = z := rfl

section Partials

variable {d : ℕ}

/-- Partial derivative $\partial_p G(p, q, z)$ defined via the Fréchet derivative of $G$ along
$(1, 0, 0)$. -/
noncomputable def partialP (G : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ℝ × ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  fderiv ℝ G x (1, 0, 0)

/-- Definitional equality for `partialP`. -/
lemma partialP_def (G : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ) :
    partialP G = fun x ↦ fderiv ℝ G x (1, 0, 0) := rfl

/-- Evaluation of `partialP` from an explicit `HasFDerivAt` witness. -/
lemma partialP_eq_of_hasFDerivAt {G : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℝ × ℝ × EuclideanSpace ℝ (Fin d)}
    {L : ℝ × ℝ × EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    (hG : HasFDerivAt G L x) :
    partialP G x = L (1, 0, 0) := by
  rw [partialP, hG.fderiv]

/-- Partial derivative $\partial_q G(p, q, z)$ defined via the Fréchet derivative of $G$ along
$(0, 1, 0)$. -/
noncomputable def partialQ (G : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ℝ × ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  fderiv ℝ G x (0, 1, 0)

/-- Definitional equality for `partialQ`. -/
lemma partialQ_def (G : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ) :
    partialQ G = fun x ↦ fderiv ℝ G x (0, 1, 0) := rfl

/-- Evaluation of `partialQ` from an explicit `HasFDerivAt` witness. -/
lemma partialQ_eq_of_hasFDerivAt {G : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℝ × ℝ × EuclideanSpace ℝ (Fin d)}
    {L : ℝ × ℝ × EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    (hG : HasFDerivAt G L x) :
    partialQ G x = L (0, 1, 0) := by
  rw [partialQ, hG.fderiv]

/-- Slow partial derivative $\partial_z G(p, q, z)$ as a continuous linear functional on
$\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,d)$ acting by $v \mapsto D G(x)(0, 0, v)$. -/
noncomputable def partialZ (G : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ℝ × ℝ × EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  (fderiv ℝ G x).comp
    ((0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).prod
      (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))))

/-- Definitional equality for `partialZ`. -/
lemma partialZ_def (G : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ℝ × ℝ × EuclideanSpace ℝ (Fin d)) :
    partialZ G x =
      (fderiv ℝ G x).comp
        ((0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).prod
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) := rfl

/-- Pointwise evaluation of `partialZ` on a slow tangent vector $v$. -/
@[simp, grind =]
lemma partialZ_apply (G : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ℝ × ℝ × EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    partialZ G x v = fderiv ℝ G x (0, 0, v) := rfl

/-- Evaluation of `partialZ` from an explicit `HasFDerivAt` witness. -/
lemma partialZ_eq_of_hasFDerivAt {G : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℝ × ℝ × EuclideanSpace ℝ (Fin d)}
    {L : ℝ × ℝ × EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    (hG : HasFDerivAt G L x) (v : EuclideanSpace ℝ (Fin d)) :
    partialZ G x v = L (0, 0, v) := by
  rw [partialZ_apply, hG.fderiv]

/-- Decomposition of the full Fréchet derivative of $G$ into `partialP`, `partialQ`, and
`partialZ`. -/
lemma fderiv_apply_eq_partials (G : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ℝ × ℝ × EuclideanSpace ℝ (Fin d))
    (δ : ℝ × ℝ × EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ G x δ =
      δ.1 * partialP G x + δ.2.1 * partialQ G x + partialZ G x δ.2.2 := by
  rcases δ with ⟨δp, δq, δz⟩
  have hsplit : (δp, δq, δz) =
      δp • (1, (0 : ℝ), (0 : EuclideanSpace ℝ (Fin d))) +
        δq • ((0 : ℝ), 1, (0 : EuclideanSpace ℝ (Fin d))) +
        ((0 : ℝ), (0 : ℝ), δz) := by
    ext <;> simp
  rw [hsplit, map_add, map_add, map_smul, map_smul]
  simp [partialP, partialQ, partialZ_apply, smul_eq_mul]

/-- Second-order partial derivative $\partial_{pp} G(p, q, z)$. -/
noncomputable def partialPP (G : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ℝ × ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  partialP (partialP G) x

/-- Definitional equality for `partialPP`. -/
lemma partialPP_def (G : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ) :
    partialPP G = fun x ↦ partialP (partialP G) x := rfl

/-- Second-order mixed partial derivative $\partial_{pq} G(p, q, z) = \partial_q(\partial_p G)$. -/
noncomputable def partialPQ (G : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ℝ × ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  partialQ (partialP G) x

/-- Definitional equality for `partialPQ`. -/
lemma partialPQ_def (G : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ) :
    partialPQ G = fun x ↦ partialQ (partialP G) x := rfl

/-- Second-order mixed partial derivative $\partial_{qp} G(p, q, z) = \partial_p(\partial_q G)$. -/
noncomputable def partialQP (G : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ℝ × ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  partialP (partialQ G) x

/-- Definitional equality for `partialQP`. -/
lemma partialQP_def (G : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ) :
    partialQP G = fun x ↦ partialP (partialQ G) x := rfl

/-- Second-order partial derivative $\partial_{qq} G(p, q, z)$. -/
noncomputable def partialQQ (G : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ℝ × ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  partialQ (partialQ G) x

/-- Definitional equality for `partialQQ`. -/
lemma partialQQ_def (G : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ) :
    partialQQ G = fun x ↦ partialQ (partialQ G) x := rfl

private lemma partialDir_eq_fderiv_snd {G : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℝ × ℝ × EuclideanSpace ℝ (Fin d)}
    (hG : ContDiffAt ℝ 2 G x) (v w : ℝ × ℝ × EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun y ↦ fderiv ℝ G y v) x w = fderiv ℝ (fderiv ℝ G) x w v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ G) x :=
    (hG.fderiv_right (le_refl 2)).differentiableAt one_ne_zero
  have heval : HasFDerivAt (fun y ↦ fderiv ℝ G y v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ G) x)) x :=
    ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt).comp x hd.hasFDerivAt
  rw [heval.fderiv]
  rfl

/-- Symmetry of mixed fast partial derivatives $\partial_{pq} G = \partial_{qp} G$ at any $C^2$
point. -/
lemma partialPQ_eq_partialQP {G : ℝ × ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℝ × ℝ × EuclideanSpace ℝ (Fin d)} (hG : ContDiffAt ℝ 2 G x) :
    partialPQ G x = partialQP G x := by
  have hsymm := hG.isSymmSndFDerivAt (by simp)
  change partialQ (fun y ↦ fderiv ℝ G y (1, 0, 0)) x =
    partialP (fun y ↦ fderiv ℝ G y (0, 1, 0)) x
  rw [partialQ, partialP, partialDir_eq_fderiv_snd hG, partialDir_eq_fderiv_snd hG]
  exact hsymm.eq (0, 1, 0) (1, 0, 0)

/-- Predicate asserting that $(p_C(z), q_C(z))$ is a non-degenerate saddle point of
$(p, q) \mapsto H(p, q, z)$: $H$ is $C^2$ at $C(z)$, $\partial_p H(C(z)) = \partial_q H(C(z)) = 0$,
and the fast Hessian determinant satisfies $H_{pp} H_{qq} - H_{pq}^2 < 0$. -/
def PerturbedHamSystem.IsSaddleAt (S : PerturbedHamSystem d)
    (z : EuclideanSpace ℝ (Fin d)) : Prop :=
  ContDiffAt ℝ 2 S.H (S.saddlePt z) ∧
    partialP S.H (S.saddlePt z) = 0 ∧
    partialQ S.H (S.saddlePt z) = 0 ∧
    partialPP S.H (S.saddlePt z) * partialQQ S.H (S.saddlePt z) -
      (partialPQ S.H (S.saddlePt z)) ^ 2 < 0

/-- Definitional equality for `PerturbedHamSystem.IsSaddleAt`. -/
lemma PerturbedHamSystem.isSaddleAt_def (S : PerturbedHamSystem d)
    (z : EuclideanSpace ℝ (Fin d)) :
    S.IsSaddleAt z =
      (ContDiffAt ℝ 2 S.H (S.saddlePt z) ∧
        partialP S.H (S.saddlePt z) = 0 ∧
        partialQ S.H (S.saddlePt z) = 0 ∧
        partialPP S.H (S.saddlePt z) * partialQQ S.H (S.saddlePt z) -
          (partialPQ S.H (S.saddlePt z)) ^ 2 < 0) := rfl

/-- Characterization of `PerturbedHamSystem.IsSaddleAt`. -/
@[simp, grind =]
lemma PerturbedHamSystem.isSaddleAt_iff {S : PerturbedHamSystem d}
    {z : EuclideanSpace ℝ (Fin d)} :
    S.IsSaddleAt z ↔
      ContDiffAt ℝ 2 S.H (S.saddlePt z) ∧
        partialP S.H (S.saddlePt z) = 0 ∧
        partialQ S.H (S.saddlePt z) = 0 ∧
        partialPP S.H (S.saddlePt z) * partialQQ S.H (S.saddlePt z) -
          (partialPQ S.H (S.saddlePt z)) ^ 2 < 0 := Iff.rfl

/-- At a saddle point $C(z)$, the Hamiltonian $H$ is Fréchet differentiable. -/
lemma PerturbedHamSystem.IsSaddleAt.differentiableAt {S : PerturbedHamSystem d}
    {z : EuclideanSpace ℝ (Fin d)} (hS : S.IsSaddleAt z) :
    DifferentiableAt ℝ S.H (S.saddlePt z) :=
  hS.1.differentiableAt two_ne_zero

/-- At a saddle point $C(z)$, $\partial_p H(C(z)) = 0$. -/
lemma PerturbedHamSystem.IsSaddleAt.partialP_eq_zero {S : PerturbedHamSystem d}
    {z : EuclideanSpace ℝ (Fin d)} (hS : S.IsSaddleAt z) :
    partialP S.H (S.saddlePt z) = 0 := hS.2.1

/-- At a saddle point $C(z)$, $\partial_q H(C(z)) = 0$. -/
lemma PerturbedHamSystem.IsSaddleAt.partialQ_eq_zero {S : PerturbedHamSystem d}
    {z : EuclideanSpace ℝ (Fin d)} (hS : S.IsSaddleAt z) :
    partialQ S.H (S.saddlePt z) = 0 := hS.2.2.1

end Partials

/-! ### Perturbed vector field and ODE trajectories -/

section Dynamics

variable {d : ℕ}

/-- The perturbed vector field
$(\dot p, \dot q, \dot z) = (-\partial_q H + \varepsilon f_p, \partial_p H + \varepsilon f_q,
\varepsilon f_z)$ in the phase coordinates $(p, q, z)$. -/
noncomputable def PerturbedHamSystem.perturbedField (S : PerturbedHamSystem d) (ε : ℝ)
    (x : ℝ × ℝ × EuclideanSpace ℝ (Fin d)) : ℝ × ℝ × EuclideanSpace ℝ (Fin d) :=
  (-partialQ S.H x + ε * S.fp x ε, partialP S.H x + ε * S.fq x ε, ε • S.fz x ε)

/-- Definitional equality for `PerturbedHamSystem.perturbedField`. -/
lemma PerturbedHamSystem.perturbedField_def (S : PerturbedHamSystem d) (ε : ℝ) :
    S.perturbedField ε = fun x ↦
      (-partialQ S.H x + ε * S.fp x ε, partialP S.H x + ε * S.fq x ε, ε • S.fz x ε) := rfl

/-- First ($\dot p$) component of `PerturbedHamSystem.perturbedField`. -/
@[simp, grind =]
lemma PerturbedHamSystem.perturbedField_fst (S : PerturbedHamSystem d) (ε : ℝ)
    (x : ℝ × ℝ × EuclideanSpace ℝ (Fin d)) :
    (S.perturbedField ε x).1 = -partialQ S.H x + ε * S.fp x ε := rfl

/-- Second ($\dot q$) component of `PerturbedHamSystem.perturbedField`. -/
@[simp, grind =]
lemma PerturbedHamSystem.perturbedField_snd_fst (S : PerturbedHamSystem d) (ε : ℝ)
    (x : ℝ × ℝ × EuclideanSpace ℝ (Fin d)) :
    (S.perturbedField ε x).2.1 = partialP S.H x + ε * S.fq x ε := rfl

/-- Slow ($\dot z$) component of `PerturbedHamSystem.perturbedField`. -/
@[simp, grind =]
lemma PerturbedHamSystem.perturbedField_snd_snd (S : PerturbedHamSystem d) (ε : ℝ)
    (x : ℝ × ℝ × EuclideanSpace ℝ (Fin d)) :
    (S.perturbedField ε x).2.2 = ε • S.fz x ε := rfl

/-- At $\varepsilon = 0$, the perturbed vector field reduces to the unperturbed planar Hamiltonian
vector field $(-\partial_q H, \partial_p H, 0)$. -/
@[simp, grind =]
lemma PerturbedHamSystem.perturbedField_zero (S : PerturbedHamSystem d)
    (x : ℝ × ℝ × EuclideanSpace ℝ (Fin d)) :
    S.perturbedField 0 x = (-partialQ S.H x, partialP S.H x, 0) := by
  simp [PerturbedHamSystem.perturbedField]

/-- Predicate asserting that $\gamma : \mathbb{R} \to \mathbb{R} \times \mathbb{R} \times
\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,d)$ is a trajectory of the perturbed
system on a time set $I \subseteq \mathbb{R}$: $\gamma$ satisfies the ODE within $I$ at every
$t \in I$ and has the full derivative at every interior point of $I$. -/
def PerturbedHamSystem.IsPerturbedTrajectory (S : PerturbedHamSystem d) (ε : ℝ)
    (I : Set ℝ) (γ : ℝ → ℝ × ℝ × EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ t ∈ I, HasDerivWithinAt γ (S.perturbedField ε (γ t)) I t) ∧
    (∀ t ∈ interior I, HasDerivAt γ (S.perturbedField ε (γ t)) t)

/-- Definitional equality for `PerturbedHamSystem.IsPerturbedTrajectory`. -/
lemma PerturbedHamSystem.isPerturbedTrajectory_def (S : PerturbedHamSystem d) (ε : ℝ)
    (I : Set ℝ) (γ : ℝ → ℝ × ℝ × EuclideanSpace ℝ (Fin d)) :
    S.IsPerturbedTrajectory ε I γ =
      ((∀ t ∈ I, HasDerivWithinAt γ (S.perturbedField ε (γ t)) I t) ∧
        (∀ t ∈ interior I, HasDerivAt γ (S.perturbedField ε (γ t)) t)) := rfl

/-- Characterization of `PerturbedHamSystem.IsPerturbedTrajectory`. -/
@[simp, grind =]
lemma PerturbedHamSystem.isPerturbedTrajectory_iff {S : PerturbedHamSystem d} {ε : ℝ}
    {I : Set ℝ} {γ : ℝ → ℝ × ℝ × EuclideanSpace ℝ (Fin d)} :
    S.IsPerturbedTrajectory ε I γ ↔
      (∀ t ∈ I, HasDerivWithinAt γ (S.perturbedField ε (γ t)) I t) ∧
        (∀ t ∈ interior I, HasDerivAt γ (S.perturbedField ε (γ t)) t) := Iff.rfl

/-- An unperturbed or perturbed trajectory has the within-set derivative at every $t \in I$. -/
lemma PerturbedHamSystem.IsPerturbedTrajectory.hasDerivWithinAt {S : PerturbedHamSystem d}
    {ε : ℝ} {I : Set ℝ} {γ : ℝ → ℝ × ℝ × EuclideanSpace ℝ (Fin d)}
    (hγ : S.IsPerturbedTrajectory ε I γ) {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt γ (S.perturbedField ε (γ t)) I t :=
  hγ.1 t ht

/-- On an open time set $I$, a perturbed trajectory has the unrestricted derivative at every
$t \in I$. -/
lemma PerturbedHamSystem.IsPerturbedTrajectory.hasDerivAt_of_isOpen {S : PerturbedHamSystem d}
    {ε : ℝ} {I : Set ℝ} {γ : ℝ → ℝ × ℝ × EuclideanSpace ℝ (Fin d)}
    (hγ : S.IsPerturbedTrajectory ε I γ) (hI : IsOpen I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt γ (S.perturbedField ε (γ t)) t :=
  hγ.2 t (by simpa [hI.interior_eq] using ht)

private lemma isConst_of_hasDerivWithinAt_zero_vec {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {f : ℝ → V} {I : Set ℝ} (hI : IsPreconnected I)
    (hf : ∀ s ∈ I, HasDerivWithinAt f 0 I s) {t t₀ : ℝ} (ht : t ∈ I) (ht₀ : t₀ ∈ I) :
    f t = f t₀ := by
  have hconv : Convex ℝ I := hI.convex
  have hbound : ‖f t - f t₀‖ ≤ 0 * ‖t - t₀‖ :=
    hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun s hs ↦ (hf s hs).hasFDerivWithinAt) (fun _ _ ↦ by simp) ht₀ ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hbound
  exact hbound

/-- On any preconnected time set $I$, the slow variable $z(t)$ of an unperturbed ($\varepsilon = 0$)
trajectory is constant. -/
theorem PerturbedHamSystem.IsPerturbedTrajectory.snd_snd_eq_of_zero {S : PerturbedHamSystem d}
    {I : Set ℝ} {γ : ℝ → ℝ × ℝ × EuclideanSpace ℝ (Fin d)}
    (hγ : S.IsPerturbedTrajectory 0 I γ) (hI : IsPreconnected I) {t t₀ : ℝ}
    (ht : t ∈ I) (ht₀ : t₀ ∈ I) :
    (γ t).2.2 = (γ t₀).2.2 := by
  have hz : ∀ s ∈ I, HasDerivWithinAt (fun u ↦ (γ u).2.2) 0 I s := fun s hs ↦ by
    let hproj :=
      (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d))).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × EuclideanSpace ℝ (Fin d)))
    have hcomp := hproj.hasFDerivAt.comp_hasDerivWithinAt s (hγ.1 s hs)
    have hval : hproj (S.perturbedField 0 (γ s)) = 0 := by
      simp [hproj, PerturbedHamSystem.perturbedField_zero]
    rw [hval] at hcomp
    exact hcomp
  exact isConst_of_hasDerivWithinAt_zero_vec hI hz ht ht₀

end Dynamics

/-! ### Saddle energy, relative energy, and Section 2 averaging functions -/

section EnergyQuantities

variable {d : ℕ}

/-- Saddle-point Hamiltonian energy $h_C(z) = H(p_C(z), q_C(z), z)$. -/
def PerturbedHamSystem.saddleEnergy (S : PerturbedHamSystem d)
    (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  S.H (S.saddlePt z)

/-- Definitional equality for `PerturbedHamSystem.saddleEnergy`. -/
lemma PerturbedHamSystem.saddleEnergy_def (S : PerturbedHamSystem d) :
    S.saddleEnergy = fun z ↦ S.H (S.saddlePt z) := rfl

/-- Pointwise evaluation of `PerturbedHamSystem.saddleEnergy`. -/
@[simp, grind =]
lemma PerturbedHamSystem.saddleEnergy_apply (S : PerturbedHamSystem d)
    (z : EuclideanSpace ℝ (Fin d)) :
    S.saddleEnergy z = S.H (S.saddleP z, S.saddleQ z, z) := rfl

/-- Relative energy $E(p, q, z) = H(p, q, z) - h_C(z)$ measured from the saddle level. -/
def PerturbedHamSystem.relEnergy (S : PerturbedHamSystem d)
    (x : ℝ × ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  S.H x - S.saddleEnergy x.2.2

/-- Definitional equality for `PerturbedHamSystem.relEnergy`. -/
lemma PerturbedHamSystem.relEnergy_def (S : PerturbedHamSystem d) :
    S.relEnergy = fun x ↦ S.H x - S.saddleEnergy x.2.2 := rfl

/-- Pointwise evaluation of `PerturbedHamSystem.relEnergy`. -/
@[simp, grind =]
lemma PerturbedHamSystem.relEnergy_apply (S : PerturbedHamSystem d)
    (x : ℝ × ℝ × EuclideanSpace ℝ (Fin d)) :
    S.relEnergy x = S.H x - S.H (S.saddleP x.2.2, S.saddleQ x.2.2, x.2.2) := rfl

/-- Relative energy vanishes identically on the saddle curve $C(z)$. -/
@[grind =]
lemma PerturbedHamSystem.relEnergy_saddlePt (S : PerturbedHamSystem d)
    (z : EuclideanSpace ℝ (Fin d)) :
    S.relEnergy (S.saddlePt z) = 0 := by
  simp [PerturbedHamSystem.relEnergy, PerturbedHamSystem.saddlePt]

/-- Slow perturbation evaluated at the unperturbed saddle point:
$f_{z,C}(z) = f_z(p_C(z), q_C(z), z, 0)$. -/
def PerturbedHamSystem.fzSaddle (S : PerturbedHamSystem d)
    (z : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  S.fz (S.saddlePt z) 0

/-- Definitional equality for `PerturbedHamSystem.fzSaddle`. -/
lemma PerturbedHamSystem.fzSaddle_def (S : PerturbedHamSystem d) :
    S.fzSaddle = fun z ↦ S.fz (S.saddlePt z) 0 := rfl

/-- Pointwise evaluation of `PerturbedHamSystem.fzSaddle`. -/
@[simp, grind =]
lemma PerturbedHamSystem.fzSaddle_apply (S : PerturbedHamSystem d)
    (z : EuclideanSpace ℝ (Fin d)) :
    S.fzSaddle z = S.fz (S.saddleP z, S.saddleQ z, z) 0 := rfl

/-- Centered slow perturbation $F_z(p, q, z) = f_z(p, q, z, 0) - f_{z,C}(z)$ (correcting the
source typographical omission of the subscript $z$ on $f$). -/
def PerturbedHamSystem.Fz (S : PerturbedHamSystem d)
    (x : ℝ × ℝ × EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  S.fz x 0 - S.fzSaddle x.2.2

/-- Definitional equality for `PerturbedHamSystem.Fz`. -/
lemma PerturbedHamSystem.Fz_def (S : PerturbedHamSystem d) :
    S.Fz = fun x ↦ S.fz x 0 - S.fzSaddle x.2.2 := rfl

/-- Pointwise evaluation of `PerturbedHamSystem.Fz`. -/
@[simp, grind =]
lemma PerturbedHamSystem.Fz_apply (S : PerturbedHamSystem d)
    (x : ℝ × ℝ × EuclideanSpace ℝ (Fin d)) :
    S.Fz x = S.fz x 0 - S.fz (S.saddlePt x.2.2) 0 := rfl

/-- `PerturbedHamSystem.Fz` vanishes on the saddle curve $C(z)$. -/
@[grind =]
lemma PerturbedHamSystem.Fz_saddlePt (S : PerturbedHamSystem d)
    (z : EuclideanSpace ℝ (Fin d)) :
    S.Fz (S.saddlePt z) = 0 := by
  simp [PerturbedHamSystem.Fz, PerturbedHamSystem.fzSaddle]

/-- First-order rate of change $f_h(p, q, z) = \partial_p E \cdot f_p(x, 0) +
\partial_q E \cdot f_q(x, 0) + \partial_z E(f_z(x, 0))$ of the relative energy $E$ along
perturbations. -/
noncomputable def PerturbedHamSystem.fh (S : PerturbedHamSystem d)
    (x : ℝ × ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  partialP S.relEnergy x * S.fp x 0 +
    partialQ S.relEnergy x * S.fq x 0 +
    partialZ S.relEnergy x (S.fz x 0)

/-- Definitional equality for `PerturbedHamSystem.fh`. -/
lemma PerturbedHamSystem.fh_def (S : PerturbedHamSystem d) :
    S.fh = fun x ↦
      partialP S.relEnergy x * S.fp x 0 +
        partialQ S.relEnergy x * S.fq x 0 +
        partialZ S.relEnergy x (S.fz x 0) := rfl

/-- Pointwise evaluation of `PerturbedHamSystem.fh`. -/
@[simp, grind =]
lemma PerturbedHamSystem.fh_apply (S : PerturbedHamSystem d)
    (x : ℝ × ℝ × EuclideanSpace ℝ (Fin d)) :
    S.fh x =
      partialP S.relEnergy x * S.fp x 0 +
        partialQ S.relEnergy x * S.fq x 0 +
        partialZ S.relEnergy x (S.fz x 0) := rfl

end EnergyQuantities

/-! ### Unperturbed energy conservation and perturbed energy evolution -/

section EnergyEvolution

variable {d : ℕ}

/-- Along an unperturbed ($\varepsilon = 0$) trajectory on a preconnected time set $I$, the relative
energy $E(\gamma(t))$ has within-set derivative $0$ at every $t \in I$ where $H$ is differentiable
along $\gamma$ on $I$. -/
theorem PerturbedHamSystem.hasDerivWithinAt_relEnergy_zero {S : PerturbedHamSystem d}
    {I : Set ℝ} {γ : ℝ → ℝ × ℝ × EuclideanSpace ℝ (Fin d)}
    (hγ : S.IsPerturbedTrajectory 0 I γ) (hI : IsPreconnected I)
    (hH : ∀ t ∈ I, DifferentiableAt ℝ S.H (γ t)) {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt (fun s ↦ S.relEnergy (γ s)) 0 I t := by
  have hzconst : ∀ s ∈ I, (γ s).2.2 = (γ t).2.2 :=
    fun s hs ↦ hγ.snd_snd_eq_of_zero hI hs ht
  have hHderiv : HasDerivWithinAt (fun s ↦ S.H (γ s))
      (fderiv ℝ S.H (γ t) (S.perturbedField 0 (γ t))) I t :=
    (hH t ht).hasFDerivAt.comp_hasDerivWithinAt t (hγ.1 t ht)
  have hbracket : fderiv ℝ S.H (γ t) (S.perturbedField 0 (γ t)) = 0 := by
    rw [PerturbedHamSystem.perturbedField_zero, fderiv_apply_eq_partials]
    simp only [map_zero, add_zero]
    ring
  rw [hbracket] at hHderiv
  have heq : Set.EqOn (fun s ↦ S.relEnergy (γ s))
      (fun s ↦ S.H (γ s) - S.saddleEnergy (γ t).2.2) I := by
    intro s hs
    simp [PerturbedHamSystem.relEnergy, hzconst s hs]
  exact (hHderiv.sub_const (S.saddleEnergy (γ t).2.2)).congr heq (heq ht)

/-- Along an unperturbed ($\varepsilon = 0$) trajectory on a preconnected time set $I$, the relative
energy has unrestricted derivative $0$ at every interior point $t \in \mathrm{interior}(I)$. -/
theorem PerturbedHamSystem.hasDerivAt_relEnergy_zero {S : PerturbedHamSystem d}
    {I : Set ℝ} {γ : ℝ → ℝ × ℝ × EuclideanSpace ℝ (Fin d)}
    (hγ : S.IsPerturbedTrajectory 0 I γ) (hI : IsPreconnected I)
    (hH : ∀ t ∈ I, DifferentiableAt ℝ S.H (γ t)) {t : ℝ} (ht : t ∈ interior I) :
    HasDerivAt (fun s ↦ S.relEnergy (γ s)) 0 t :=
  ((S.hasDerivWithinAt_relEnergy_zero hγ hI hH (interior_subset ht)).mono
    interior_subset).hasDerivAt (isOpen_interior.mem_nhds ht)

/-- **Unperturbed energy conservation**: on any preconnected time set $I$, the relative energy
$E(\gamma(t))$ is constant along an unperturbed ($\varepsilon = 0$) trajectory whenever $H$ is
differentiable along $\gamma$. -/
theorem PerturbedHamSystem.relEnergy_eq_of_isPerturbedTrajectory_zero {S : PerturbedHamSystem d}
    {I : Set ℝ} {γ : ℝ → ℝ × ℝ × EuclideanSpace ℝ (Fin d)}
    (hγ : S.IsPerturbedTrajectory 0 I γ) (hI : IsPreconnected I)
    (hH : ∀ t ∈ I, DifferentiableAt ℝ S.H (γ t)) {t t₀ : ℝ}
    (ht : t ∈ I) (ht₀ : t₀ ∈ I) :
    S.relEnergy (γ t) = S.relEnergy (γ t₀) :=
  isConst_of_hasDerivWithinAt_zero_vec hI
    (fun _ hs ↦ S.hasDerivWithinAt_relEnergy_zero hγ hI hH hs) ht ht₀

/-- Fréchet derivative of $h_C(z) = H(p_C(z), q_C(z), z)$ at a point $z$ where $\partial_p H(C(z))
= \partial_q H(C(z)) = 0$, showing that the contributions of $D p_C(z)$ and $D q_C(z)$ vanish
and $D h_C(z) = \partial_z H(C(z))$. -/
lemma PerturbedHamSystem.hasFDerivAt_saddleEnergy {S : PerturbedHamSystem d}
    {z : EuclideanSpace ℝ (Fin d)}
    (hHC : DifferentiableAt ℝ S.H (S.saddlePt z))
    (hp0 : partialP S.H (S.saddlePt z) = 0)
    (hq0 : partialQ S.H (S.saddlePt z) = 0)
    (hp : DifferentiableAt ℝ S.saddleP z)
    (hq : DifferentiableAt ℝ S.saddleQ z) :
    HasFDerivAt S.saddleEnergy (partialZ S.H (S.saddlePt z)) z := by
  have hsaddle : HasFDerivAt S.saddlePt
      ((fderiv ℝ S.saddleP z).prod
        ((fderiv ℝ S.saddleQ z).prod (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))))) z :=
    hp.hasFDerivAt.prodMk (hq.hasFDerivAt.prodMk (hasFDerivAt_id z))
  have hcomp := hHC.hasFDerivAt.comp z hsaddle
  refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
    fderiv_apply_eq_partials, hp0, hq0]
  simp [partialZ_apply]

/-- Fréchet derivative of the relative energy $E(p, q, z) = H(p, q, z) - h_C(z)$ at $x = (p, q, z)$
under differentiability of $H$ at $x$, the saddle hypothesis `S.IsSaddleAt z`, and
differentiability of $p_C, q_C$ at $z$. -/
lemma PerturbedHamSystem.hasFDerivAt_relEnergy {S : PerturbedHamSystem d}
    {x : ℝ × ℝ × EuclideanSpace ℝ (Fin d)}
    (hHx : DifferentiableAt ℝ S.H x)
    (hS : S.IsSaddleAt x.2.2)
    (hp : DifferentiableAt ℝ S.saddleP x.2.2)
    (hq : DifferentiableAt ℝ S.saddleQ x.2.2) :
    HasFDerivAt S.relEnergy
      (fderiv ℝ S.H x -
        (partialZ S.H (S.saddlePt x.2.2)).comp
          ((ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d))).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × EuclideanSpace ℝ (Fin d))))) x := by
  have hhC := S.hasFDerivAt_saddleEnergy hS.differentiableAt hS.partialP_eq_zero
    hS.partialQ_eq_zero hp hq
  have hsnd2 : HasFDerivAt (fun y : ℝ × ℝ × EuclideanSpace ℝ (Fin d) ↦ y.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d))).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × EuclideanSpace ℝ (Fin d)))) x :=
    HasFDerivAt.comp x hasFDerivAt_snd hasFDerivAt_snd
  have hproj : HasFDerivAt (fun y : ℝ × ℝ × EuclideanSpace ℝ (Fin d) ↦ S.saddleEnergy y.2.2)
      ((partialZ S.H (S.saddlePt x.2.2)).comp
        ((ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d))).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × EuclideanSpace ℝ (Fin d))))) x :=
    hhC.comp (g := S.saddleEnergy) x hsnd2
  exact hHx.hasFDerivAt.sub hproj

/-- At any point $x = (p, q, z)$ satisfying `S.IsSaddleAt z` and differentiability of $H, p_C, q_C$,
the fast partial derivatives of $E$ agree with those of $H$ ($\partial_p E = \partial_p H$,
$\partial_q E = \partial_q H$), while $\partial_z E(x)(v) = \partial_z H(x)(v) -
\partial_z H(C(z))(v)$. -/
lemma PerturbedHamSystem.partial_relEnergy {S : PerturbedHamSystem d}
    {x : ℝ × ℝ × EuclideanSpace ℝ (Fin d)}
    (hHx : DifferentiableAt ℝ S.H x)
    (hS : S.IsSaddleAt x.2.2)
    (hp : DifferentiableAt ℝ S.saddleP x.2.2)
    (hq : DifferentiableAt ℝ S.saddleQ x.2.2) :
    partialP S.relEnergy x = partialP S.H x ∧
      partialQ S.relEnergy x = partialQ S.H x ∧
      ∀ v, partialZ S.relEnergy x v = partialZ S.H x v - partialZ S.H (S.saddlePt x.2.2) v := by
  have hE := S.hasFDerivAt_relEnergy hHx hS hp hq
  refine ⟨?_, ?_, ?_⟩
  · rw [partialP_eq_of_hasFDerivAt hE]
    simp [partialP, map_zero]
  · rw [partialQ_eq_of_hasFDerivAt hE]
    simp [partialQ, map_zero]
  · intro v
    rw [partialZ_eq_of_hasFDerivAt hE]
    simp [partialZ_apply]

/-- **Perturbed energy evolution theorem**: along a trajectory $\gamma$ of the
$\varepsilon$-perturbed system at an interior point $t$, if $H$ is differentiable at $\gamma(t)$,
$C(z(t))$ is a saddle (`S.IsSaddleAt (γ t).2.2`), and $p_C, q_C$ are differentiable at $z(t)$,
then the Hamiltonian bracket and the $(\dot p_C, \dot q_C)$ terms cancel identically, yielding
$$\frac{d}{dt} E(\gamma(t)) = \varepsilon f_h(\gamma(t)) + \varepsilon \big(\partial_p E \cdot
(f_p(\gamma(t), \varepsilon) - f_p(\gamma(t), 0)) + \partial_q E \cdot
(f_q(\gamma(t), \varepsilon) - f_q(\gamma(t), 0)) + \partial_z E(f_z(\gamma(t), \varepsilon) -
f_z(\gamma(t), 0))\big).$$ -/
theorem PerturbedHamSystem.hasDerivAt_relEnergy {S : PerturbedHamSystem d} {ε : ℝ}
    {I : Set ℝ} {γ : ℝ → ℝ × ℝ × EuclideanSpace ℝ (Fin d)}
    (hγ : S.IsPerturbedTrajectory ε I γ) {t : ℝ} (ht : t ∈ interior I)
    (hH : DifferentiableAt ℝ S.H (γ t))
    (hS : S.IsSaddleAt (γ t).2.2)
    (hp : DifferentiableAt ℝ S.saddleP (γ t).2.2)
    (hq : DifferentiableAt ℝ S.saddleQ (γ t).2.2) :
    HasDerivAt (fun s ↦ S.relEnergy (γ s))
      (ε * S.fh (γ t) +
        ε * (partialP S.relEnergy (γ t) * (S.fp (γ t) ε - S.fp (γ t) 0) +
          partialQ S.relEnergy (γ t) * (S.fq (γ t) ε - S.fq (γ t) 0) +
          partialZ S.relEnergy (γ t) (S.fz (γ t) ε - S.fz (γ t) 0))) t := by
  have hE := S.hasFDerivAt_relEnergy hH hS hp hq
  have hcomp := hE.comp_hasDerivAt t (hγ.2 t ht)
  obtain ⟨hpE, hqE, _⟩ := S.partial_relEnergy hH hS hp hq
  have hval : ε * S.fh (γ t) +
      ε * (partialP S.relEnergy (γ t) * (S.fp (γ t) ε - S.fp (γ t) 0) +
        partialQ S.relEnergy (γ t) * (S.fq (γ t) ε - S.fq (γ t) 0) +
        partialZ S.relEnergy (γ t) (S.fz (γ t) ε - S.fz (γ t) 0)) =
      (fderiv ℝ S.H (γ t) -
        (partialZ S.H (S.saddlePt (γ t).2.2)).comp
          ((ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d))).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × EuclideanSpace ℝ (Fin d)))))
        (S.perturbedField ε (γ t)) := by
    have hLHS_E : (fderiv ℝ S.H (γ t) -
        (partialZ S.H (S.saddlePt (γ t).2.2)).comp
          ((ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d))).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × EuclideanSpace ℝ (Fin d)))))
        (S.perturbedField ε (γ t)) =
      fderiv ℝ S.relEnergy (γ t) (S.perturbedField ε (γ t)) := by
      rw [hE.fderiv]
    rw [hLHS_E, fderiv_apply_eq_partials]
    simp only [PerturbedHamSystem.perturbedField_fst, PerturbedHamSystem.perturbedField_snd_fst,
      PerturbedHamSystem.perturbedField_snd_snd, map_smul, smul_eq_mul,
      PerturbedHamSystem.fh_apply]
    rw [hpE, hqE]
    have hzdiff : partialZ S.relEnergy (γ t) (S.fz (γ t) ε - S.fz (γ t) 0) =
        partialZ S.relEnergy (γ t) (S.fz (γ t) ε) -
          partialZ S.relEnergy (γ t) (S.fz (γ t) 0) :=
      map_sub _ _ _
    rw [hzdiff, ← hpE, ← hqE]
    ring
  rw [hval]
  exact hcomp

/-- When the perturbations $f_p, f_q, f_z$ do not depend on $\varepsilon$ at
$(\gamma(t), \varepsilon)$ (i.e. agree with their values at $\varepsilon = 0$), the perturbed
energy evolution simplifies to $\frac{d}{dt} E(\gamma(t)) = \varepsilon f_h(\gamma(t))$. -/
theorem PerturbedHamSystem.hasDerivAt_relEnergy_of_indep {S : PerturbedHamSystem d} {ε : ℝ}
    {I : Set ℝ} {γ : ℝ → ℝ × ℝ × EuclideanSpace ℝ (Fin d)}
    (hγ : S.IsPerturbedTrajectory ε I γ) {t : ℝ} (ht : t ∈ interior I)
    (hH : DifferentiableAt ℝ S.H (γ t))
    (hS : S.IsSaddleAt (γ t).2.2)
    (hp : DifferentiableAt ℝ S.saddleP (γ t).2.2)
    (hq : DifferentiableAt ℝ S.saddleQ (γ t).2.2)
    (hfp : S.fp (γ t) ε = S.fp (γ t) 0)
    (hfq : S.fq (γ t) ε = S.fq (γ t) 0)
    (hfz : S.fz (γ t) ε = S.fz (γ t) 0) :
    HasDerivAt (fun s ↦ S.relEnergy (γ s)) (ε * S.fh (γ t)) t := by
  have h := S.hasDerivAt_relEnergy hγ ht hH hS hp hq
  simpa [hfp, hfq, hfz, sub_self, map_zero, mul_zero, add_zero] using h

end EnergyEvolution

/-! ### Section 2 near-separatrix period, averaging integrals, and change of variables -/

section AveragingExpansions

/-- Principal near-separatrix period approximation $T(h) \approx -a \ln |h| + b$. -/
noncomputable def approxPeriod (a b h : ℝ) : ℝ :=
  -a * Real.log |h| + b

/-- Definitional equality for `approxPeriod`. -/
lemma approxPeriod_def (a b h : ℝ) :
    approxPeriod a b h = -a * Real.log |h| + b := rfl

/-- On $h > 0$, `approxPeriod a b h = -a * Real.log h + b`. -/
lemma approxPeriod_of_pos (a b : ℝ) {h : ℝ} (hh : 0 < h) :
    approxPeriod a b h = -a * Real.log h + b := by
  simp [approxPeriod, abs_of_pos hh]

/-- On $h < 0$, `approxPeriod a b h = -a * Real.log (-h) + b`. -/
lemma approxPeriod_of_neg (a b : ℝ) {h : ℝ} (hh : h < 0) :
    approxPeriod a b h = -a * Real.log (-h) + b := by
  simp [approxPeriod, abs_of_neg hh]

/-- Leading asymptotic formula for the outer ($G_3$, $h > 0$) first-order averaging correction
$u_{h,1}(h)$ without the $O(\sqrt{h})$ remainder:
$$-\frac{a \ln h \cdot (\Theta_2 - \Theta_1)/2 + (\Theta_1 b_2 - \Theta_2 b_1)/2 + d_3}
{-2a \ln h + b_3}.$$ -/
noncomputable def outerAvgUh1 (a b1 b2 b3 Θ1 Θ2 d3 h : ℝ) : ℝ :=
  -(a * Real.log h * (Θ2 - Θ1) / 2 + (Θ1 * b2 - Θ2 * b1) / 2 + d3) /
    (-2 * a * Real.log h + b3)

/-- Definitional equality for `outerAvgUh1`. -/
lemma outerAvgUh1_def (a b1 b2 b3 Θ1 Θ2 d3 h : ℝ) :
    outerAvgUh1 a b1 b2 b3 Θ1 Θ2 d3 h =
      -(a * Real.log h * (Θ2 - Θ1) / 2 + (Θ1 * b2 - Θ2 * b1) / 2 + d3) /
        (-2 * a * Real.log h + b3) := rfl

/-- Exact algebraic rewriting of `outerAvgUh1` highlighting its limit $(\Theta_2 - \Theta_1)/4$ as
$h \to 0^+$ when $b_3 = b_1 + b_2$. -/
lemma outerAvgUh1_eq_limit_sub (a b1 b2 b3 Θ1 Θ2 d3 h : ℝ)
    (hden : -2 * a * Real.log h + b3 ≠ 0) :
    outerAvgUh1 a b1 b2 b3 Θ1 Θ2 d3 h =
      (Θ2 - Θ1) / 4 -
        ((Θ2 - Θ1) * b3 / 4 + (Θ1 * b2 - Θ2 * b1) / 2 + d3) /
          (-2 * a * Real.log h + b3) := by
  rw [outerAvgUh1_def]
  have hdiff : -(a * Real.log h * (Θ2 - Θ1) / 2 + (Θ1 * b2 - Θ2 * b1) / 2 + d3) /
      (-2 * a * Real.log h + b3) =
      ((Θ2 - Θ1) / 4 * (-2 * a * Real.log h + b3) -
        ((Θ2 - Θ1) * b3 / 4 + (Θ1 * b2 - Θ2 * b1) / 2 + d3)) /
        (-2 * a * Real.log h + b3) := by
    congr 1
    ring
  rw [hdiff, sub_div, mul_div_cancel_right₀ _ hden]

private lemma tendsto_outer_den {a : ℝ} (ha : a ≠ 0) (b3 : ℝ) :
    Tendsto (fun h : ℝ ↦ -2 * a * Real.log h + b3) (𝓝[>] 0) atTop ∨
      Tendsto (fun h : ℝ ↦ -2 * a * Real.log h + b3) (𝓝[>] 0) atBot := by
  rcases lt_or_gt_of_ne ha with ha_neg | ha_pos
  · right
    have hc : -2 * a > 0 := by linarith
    have h1 := (Real.tendsto_log_nhdsGT_zero.const_mul_atBot hc).atBot_add
      (tendsto_const_nhds (x := b3))
    simpa [mul_assoc] using h1
  · left
    have hc : -2 * a < 0 := by linarith
    have h1 := (Real.tendsto_log_nhdsGT_zero.const_mul_atBot_of_neg hc).atTop_add
      (tendsto_const_nhds (x := b3))
    simpa [mul_assoc] using h1

/-- Limit of `outerAvgUh1` as $h \to 0^+$ for any $a \neq 0$:
$$\lim_{h \to 0^+} u_{h,1}(h) = \frac{\Theta_2 - \Theta_1}{4}.$$ -/
theorem tendsto_outerAvgUh1_nhdsGT {a : ℝ} (ha : a ≠ 0) (b1 b2 b3 Θ1 Θ2 d3 : ℝ) :
    Tendsto (fun h ↦ outerAvgUh1 a b1 b2 b3 Θ1 Θ2 d3 h) (𝓝[>] 0) (𝓝 ((Θ2 - Θ1) / 4)) := by
  have hlog := tendsto_outer_den ha b3
  have hden_ne : ∀ᶠ h in 𝓝[>] (0 : ℝ), -2 * a * Real.log h + b3 ≠ 0 := by
    rcases hlog with htop | hbot
    · exact (htop.eventually_ne_atTop 0).mono fun h hh ↦ hh
    · exact (hbot.eventually_ne_atBot 0).mono fun h hh ↦ hh
  have hinv : Tendsto (fun h : ℝ ↦ (-2 * a * Real.log h + b3)⁻¹) (𝓝[>] 0) (𝓝 0) := by
    rcases hlog with htop | hbot
    · exact tendsto_inv_atTop_zero.comp htop
    · exact tendsto_inv_atBot_zero.comp hbot
  have hrem : Tendsto (fun h : ℝ ↦
      ((Θ2 - Θ1) * b3 / 4 + (Θ1 * b2 - Θ2 * b1) / 2 + d3) /
        (-2 * a * Real.log h + b3)) (𝓝[>] 0) (𝓝 0) := by
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul hinv
  have hmain : Tendsto (fun h : ℝ ↦
      (Θ2 - Θ1) / 4 -
        ((Θ2 - Θ1) * b3 / 4 + (Θ1 * b2 - Θ2 * b1) / 2 + d3) /
          (-2 * a * Real.log h + b3)) (𝓝[>] 0) (𝓝 ((Θ2 - Θ1) / 4)) := by
    simpa using tendsto_const_nhds.sub hrem
  refine hmain.congr' ?_
  filter_upwards [hden_ne] with h hh
  exact (outerAvgUh1_eq_limit_sub a b1 b2 b3 Θ1 Θ2 d3 h hh).symm

/-- Leading asymptotic formula for the outer ($G_3$, $h > 0$) vector-valued averaging
correction $u_{z,1}(h) \in \mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,d)$ without the
$O(\sqrt{h})$ remainder:
$$-\frac{a \ln h \cdot (A_1 - A_2)/2 - (A_1 b_2 - A_2 b_1)/2 + g_3}{-2a \ln h + b_3}.$$ -/
noncomputable def outerAvgUz1 {d : ℕ} (a b1 b2 b3 : ℝ)
    (A1 A2 g3 : EuclideanSpace ℝ (Fin d)) (h : ℝ) : EuclideanSpace ℝ (Fin d) :=
  (-1 / (-2 * a * Real.log h + b3)) •
    ((a * Real.log h / 2) • (A1 - A2) - ((1 / 2 : ℝ) • (b2 • A1 - b1 • A2)) + g3)

/-- Definitional equality for `outerAvgUz1`. -/
lemma outerAvgUz1_def {d : ℕ} (a b1 b2 b3 : ℝ)
    (A1 A2 g3 : EuclideanSpace ℝ (Fin d)) (h : ℝ) :
    outerAvgUz1 a b1 b2 b3 A1 A2 g3 h =
      (-1 / (-2 * a * Real.log h + b3)) •
        ((a * Real.log h / 2) • (A1 - A2) - ((1 / 2 : ℝ) • (b2 • A1 - b1 • A2)) + g3) := rfl

/-- Exact vector algebraic rewriting of `outerAvgUz1` separating its limit $(A_1 - A_2)/4$ from
the $O(1 / \ln h)$ remainder. -/
lemma outerAvgUz1_eq_limit_sub {d : ℕ} (a b1 b2 b3 : ℝ)
    (A1 A2 g3 : EuclideanSpace ℝ (Fin d)) (h : ℝ)
    (hden : -2 * a * Real.log h + b3 ≠ 0) :
    outerAvgUz1 a b1 b2 b3 A1 A2 g3 h =
      (1 / 4 : ℝ) • (A1 - A2) -
        (1 / (-2 * a * Real.log h + b3)) •
          ((b3 / 4) • (A1 - A2) - (1 / 2 : ℝ) • (b2 • A1 - b1 • A2) + g3) := by
  ext i
  simp only [outerAvgUz1_def, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.add_apply]
  have hden' : -(2 * a * Real.log h) + b3 ≠ 0 := by
    convert hden using 1; ring
  field_simp [hden']
  ring

/-- Limit of `outerAvgUz1` as $h \to 0^+$ for any $a \neq 0$, justifying the Section 3.1 outer
asymptotic $U_{z,N} \simeq (A_1 - A_2)/4$:
$$\lim_{h \to 0^+} u_{z,1}(h) = \frac{1}{4}(A_1 - A_2).$$ -/
theorem tendsto_outerAvgUz1_nhdsGT {d : ℕ} {a : ℝ} (ha : a ≠ 0) (b1 b2 b3 : ℝ)
    (A1 A2 g3 : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun h ↦ outerAvgUz1 a b1 b2 b3 A1 A2 g3 h) (𝓝[>] 0)
      (𝓝 ((1 / 4 : ℝ) • (A1 - A2))) := by
  have hlog := tendsto_outer_den ha b3
  have hden_ne : ∀ᶠ h in 𝓝[>] (0 : ℝ), -2 * a * Real.log h + b3 ≠ 0 := by
    rcases hlog with htop | hbot
    · exact (htop.eventually_ne_atTop 0).mono fun h hh ↦ hh
    · exact (hbot.eventually_ne_atBot 0).mono fun h hh ↦ hh
  have hinv : Tendsto (fun h : ℝ ↦ 1 / (-2 * a * Real.log h + b3)) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun h : ℝ ↦ (-2 * a * Real.log h + b3)⁻¹) (𝓝[>] 0) (𝓝 0) := by
      rcases hlog with htop | hbot
      · exact tendsto_inv_atTop_zero.comp htop
      · exact tendsto_inv_atBot_zero.comp hbot
    simpa [one_div] using h0
  let R : EuclideanSpace ℝ (Fin d) :=
    (b3 / 4) • (A1 - A2) - (1 / 2 : ℝ) • (b2 • A1 - b1 • A2) + g3
  have hrem : Tendsto (fun h : ℝ ↦ (1 / (-2 * a * Real.log h + b3)) • R) (𝓝[>] 0) (𝓝 0) := by
    simpa using hinv.smul_const R
  have hmain : Tendsto (fun h : ℝ ↦ (1 / 4 : ℝ) • (A1 - A2) -
      (1 / (-2 * a * Real.log h + b3)) • R) (𝓝[>] 0) (𝓝 ((1 / 4 : ℝ) • (A1 - A2))) := by
    simpa using tendsto_const_nhds.sub hrem
  refine hmain.congr' ?_
  filter_upwards [hden_ne] with h hh
  exact (outerAvgUz1_eq_limit_sub a b1 b2 b3 A1 A2 g3 h hh).symm

/-- Leading asymptotic formula for the inner ($G_i$, $i = 1, 2$, $h < 0$) scalar averaging
correction $u_{h,1}(h)$ without the $O(\sqrt{|h|})$ remainder (using the repaired domain
coefficient $b_i$ in place of the source misprint $b_1$):
$$-\frac{d_i}{-a \ln |h| + b_i}.$$ -/
noncomputable def innerAvgUh1 (a bᵢ dᵢ h : ℝ) : ℝ :=
  -dᵢ / (-a * Real.log |h| + bᵢ)

/-- Definitional equality for `innerAvgUh1`. -/
lemma innerAvgUh1_def (a bᵢ dᵢ h : ℝ) :
    innerAvgUh1 a bᵢ dᵢ h = -dᵢ / (-a * Real.log |h| + bᵢ) := rfl

/-- Expression of `innerAvgUh1` in terms of `approxPeriod`. -/
lemma innerAvgUh1_eq_div_approxPeriod (a bᵢ dᵢ h : ℝ) :
    innerAvgUh1 a bᵢ dᵢ h = -dᵢ / approxPeriod a bᵢ h := rfl

private lemma tendsto_log_abs_nhdsLT_zero :
    Tendsto (fun h : ℝ ↦ Real.log |h|) (𝓝[<] 0) atBot := by
  have hlt : 𝓝[<] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono _ fun _ hh ↦ ne_of_lt hh
  exact Real.tendsto_log_nhdsGT_zero.comp (tendsto_abs_nhdsNE_zero.mono_left hlt)

private lemma tendsto_inner_den {a : ℝ} (ha : a ≠ 0) (bᵢ : ℝ) :
    Tendsto (fun h : ℝ ↦ -a * Real.log |h| + bᵢ) (𝓝[<] 0) atTop ∨
      Tendsto (fun h : ℝ ↦ -a * Real.log |h| + bᵢ) (𝓝[<] 0) atBot := by
  rcases lt_or_gt_of_ne ha with ha_neg | ha_pos
  · right
    have hc : -a > 0 := by linarith
    exact (tendsto_log_abs_nhdsLT_zero.const_mul_atBot hc).atBot_add tendsto_const_nhds
  · left
    have hc : -a < 0 := by linarith
    exact (tendsto_log_abs_nhdsLT_zero.const_mul_atBot_of_neg hc).atTop_add tendsto_const_nhds

/-- Limit of `innerAvgUh1` as $h \to 0^-$ for any $a \neq 0$:
$$\lim_{h \to 0^-} u_{h,1}(h) = 0.$$ -/
theorem tendsto_innerAvgUh1_nhdsLT {a : ℝ} (ha : a ≠ 0) (bᵢ dᵢ : ℝ) :
    Tendsto (fun h ↦ innerAvgUh1 a bᵢ dᵢ h) (𝓝[<] 0) (𝓝 0) := by
  have hden := tendsto_inner_den ha bᵢ
  have hinv : Tendsto (fun h : ℝ ↦ (-a * Real.log |h| + bᵢ)⁻¹) (𝓝[<] 0) (𝓝 0) := by
    rcases hden with htop | hbot
    · exact tendsto_inv_atTop_zero.comp htop
    · exact tendsto_inv_atBot_zero.comp hbot
  simpa [innerAvgUh1, div_eq_mul_inv] using (tendsto_const_nhds (x := -dᵢ)).mul hinv

/-- Leading asymptotic formula for the inner ($G_i$, $i = 1, 2$, $h < 0$) vector-valued averaging
correction $u_{z,1}(h) \in \mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,d)$ without the
$O(\sqrt{|h|})$ remainder:
$$-\frac{g_i}{-a \ln |h| + b_i}.$$ -/
noncomputable def innerAvgUz1 {d : ℕ} (a bᵢ : ℝ) (gᵢ : EuclideanSpace ℝ (Fin d))
    (h : ℝ) : EuclideanSpace ℝ (Fin d) :=
  (-1 / (-a * Real.log |h| + bᵢ)) • gᵢ

/-- Definitional equality for `innerAvgUz1`. -/
lemma innerAvgUz1_def {d : ℕ} (a bᵢ : ℝ) (gᵢ : EuclideanSpace ℝ (Fin d)) (h : ℝ) :
    innerAvgUz1 a bᵢ gᵢ h = (-1 / (-a * Real.log |h| + bᵢ)) • gᵢ := rfl

/-- Expression of `innerAvgUz1` in terms of `approxPeriod`. -/
lemma innerAvgUz1_eq_smul_approxPeriod {d : ℕ} (a bᵢ : ℝ)
    (gᵢ : EuclideanSpace ℝ (Fin d)) (h : ℝ) :
    innerAvgUz1 a bᵢ gᵢ h = (-1 / approxPeriod a bᵢ h) • gᵢ := rfl

/-- Limit of `innerAvgUz1` as $h \to 0^-$ for any $a \neq 0$, justifying the Section 3.3 inner
asymptotic $U_{z,N} \simeq 0$:
$$\lim_{h \to 0^-} u_{z,1}(h) = 0.$$ -/
theorem tendsto_innerAvgUz1_nhdsLT {d : ℕ} {a : ℝ} (ha : a ≠ 0) (bᵢ : ℝ)
    (gᵢ : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun h ↦ innerAvgUz1 a bᵢ gᵢ h) (𝓝[<] 0) (𝓝 0) := by
  have hden := tendsto_inner_den ha bᵢ
  have hinv : Tendsto (fun h : ℝ ↦ -1 / (-a * Real.log |h| + bᵢ)) (𝓝[<] 0) (𝓝 0) := by
    have h0 : Tendsto (fun h : ℝ ↦ (-a * Real.log |h| + bᵢ)⁻¹) (𝓝[<] 0) (𝓝 0) := by
      rcases hden with htop | hbot
      · exact tendsto_inv_atTop_zero.comp htop
      · exact tendsto_inv_atBot_zero.comp hbot
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (-1 : ℝ))).mul h0
  simpa [innerAvgUz1] using hinv.smul_const gᵢ

/-- Second-order averaging near-identity change of variables transforming averaged coordinates
$(\bar h, \bar z, \bar \varphi)$ to $(h, z, \varphi)$:
$$(h, z, \varphi) = (\bar h + \varepsilon u_{h,1} + \varepsilon^2 u_{h,2},\;
\bar z + \varepsilon u_{z,1} + \varepsilon^2 u_{z,2},\;
\bar \varphi + \varepsilon u_{\varphi,1}).$$ -/
def avgVarChange {d : ℕ}
    (uh1 uh2 : ℝ × EuclideanSpace ℝ (Fin d) × ℝ → ℝ)
    (uz1 uz2 : ℝ × EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d))
    (uφ1 : ℝ × EuclideanSpace ℝ (Fin d) × ℝ → ℝ)
    (ε : ℝ) (w : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    ℝ × EuclideanSpace ℝ (Fin d) × ℝ :=
  (w.1 + ε * uh1 w + ε ^ 2 * uh2 w,
    w.2.1 + ε • uz1 w + ε ^ 2 • uz2 w,
    w.2.2 + ε * uφ1 w)

/-- Definitional equality for `avgVarChange`. -/
lemma avgVarChange_def {d : ℕ}
    (uh1 uh2 : ℝ × EuclideanSpace ℝ (Fin d) × ℝ → ℝ)
    (uz1 uz2 : ℝ × EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d))
    (uφ1 : ℝ × EuclideanSpace ℝ (Fin d) × ℝ → ℝ) (ε : ℝ) :
    avgVarChange uh1 uh2 uz1 uz2 uφ1 ε = fun w ↦
      (w.1 + ε * uh1 w + ε ^ 2 * uh2 w,
        w.2.1 + ε • uz1 w + ε ^ 2 • uz2 w,
        w.2.2 + ε * uφ1 w) := rfl

/-- At $\varepsilon = 0$, `avgVarChange` reduces to the identity map. -/
@[simp, grind =]
lemma avgVarChange_zero {d : ℕ}
    (uh1 uh2 : ℝ × EuclideanSpace ℝ (Fin d) × ℝ → ℝ)
    (uz1 uz2 : ℝ × EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d))
    (uφ1 : ℝ × EuclideanSpace ℝ (Fin d) × ℝ → ℝ)
    (w : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    avgVarChange uh1 uh2 uz1 uz2 uφ1 0 w = w := by
  simp [avgVarChange]

end AveragingExpansions

/-! ### Concrete nontrivial saddle witness -/

section ConcreteWitness

/-- A concrete perturbed Hamiltonian system in $d = 1$ with $z$-dependent saddle curve
$(p_C(z), q_C(z)) = (z_0, 0)$, Hamiltonian $H(p, q, z) = \frac{1}{2}(p - z_0)^2 -
\frac{1}{2} q^2 + z_0$, and nontrivial perturbation $(f_p, f_q, f_z) = (-p, 0, 1)$. -/
noncomputable def stdSaddleSystem : PerturbedHamSystem 1 where
  H := fun x ↦ (x.1 - x.2.2.ofLp 0) ^ 2 / 2 - x.2.1 ^ 2 / 2 + x.2.2.ofLp 0
  fp := fun x _ ↦ -x.1
  fq := fun _ _ ↦ 0
  fz := fun _ _ ↦ WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  saddleP := fun z ↦ z.ofLp 0
  saddleQ := fun _ ↦ 0

/-- Definitional equality for `stdSaddleSystem`. -/
lemma stdSaddleSystem_def : stdSaddleSystem =
    { H := fun x ↦ (x.1 - x.2.2.ofLp 0) ^ 2 / 2 - x.2.1 ^ 2 / 2 + x.2.2.ofLp 0
      fp := fun x _ ↦ -x.1
      fq := fun _ _ ↦ 0
      fz := fun _ _ ↦ WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
      saddleP := fun z ↦ z.ofLp 0
      saddleQ := fun _ ↦ 0 } := rfl

/-- Hamiltonian evaluation of `stdSaddleSystem`. -/
@[simp, grind =]
lemma stdSaddleSystem_H (x : ℝ × ℝ × EuclideanSpace ℝ (Fin 1)) :
    stdSaddleSystem.H x = (x.1 - x.2.2.ofLp 0) ^ 2 / 2 - x.2.1 ^ 2 / 2 + x.2.2.ofLp 0 := rfl

/-- Fast momentum perturbation of `stdSaddleSystem`. -/
@[simp, grind =]
lemma stdSaddleSystem_fp (x : ℝ × ℝ × EuclideanSpace ℝ (Fin 1)) (ε : ℝ) :
    stdSaddleSystem.fp x ε = -x.1 := rfl

/-- Fast position perturbation of `stdSaddleSystem`. -/
@[simp, grind =]
lemma stdSaddleSystem_fq (x : ℝ × ℝ × EuclideanSpace ℝ (Fin 1)) (ε : ℝ) :
    stdSaddleSystem.fq x ε = 0 := rfl

/-- Slow perturbation of `stdSaddleSystem`. -/
@[simp, grind =]
lemma stdSaddleSystem_fz (x : ℝ × ℝ × EuclideanSpace ℝ (Fin 1)) (ε : ℝ) :
    stdSaddleSystem.fz x ε = WithLp.toLp 2 (fun _ ↦ (1 : ℝ)) := rfl

/-- Saddle momentum coordinate of `stdSaddleSystem`. -/
@[simp, grind =]
lemma stdSaddleSystem_saddleP (z : EuclideanSpace ℝ (Fin 1)) :
    stdSaddleSystem.saddleP z = z.ofLp 0 := rfl

/-- Saddle position coordinate of `stdSaddleSystem`. -/
@[simp, grind =]
lemma stdSaddleSystem_saddleQ (z : EuclideanSpace ℝ (Fin 1)) :
    stdSaddleSystem.saddleQ z = 0 := rfl

private lemma contDiffAt_stdSaddleSystem_H (x : ℝ × ℝ × EuclideanSpace ℝ (Fin 1)) :
    ContDiffAt ℝ 2 stdSaddleSystem.H x := by
  have hp : ContDiffAt ℝ 2 (fun y : ℝ × ℝ × EuclideanSpace ℝ (Fin 1) ↦ y.1) x :=
    contDiffAt_fst
  have hq : ContDiffAt ℝ 2 (fun y : ℝ × ℝ × EuclideanSpace ℝ (Fin 1) ↦ y.2.1) x :=
    contDiffAt_fst.comp x contDiffAt_snd
  have hz0 : ContDiffAt ℝ 2 (fun y : ℝ × ℝ × EuclideanSpace ℝ (Fin 1) ↦ y.2.2.ofLp 0) x :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.contDiffAt).comp x
      (contDiffAt_snd.comp x contDiffAt_snd)
  exact ((((hp.sub hz0).pow 2).div_const 2).sub ((hq.pow 2).div_const 2)).add hz0

private lemma hasFDerivAt_stdSaddleSystem_H (x : ℝ × ℝ × EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt stdSaddleSystem.H
      (((x.1 - x.2.2.ofLp 0) • ContinuousLinearMap.fst ℝ ℝ (ℝ × EuclideanSpace ℝ (Fin 1))) -
        (x.2.1 • ((ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 1))).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × EuclideanSpace ℝ (Fin 1))))) +
        ((1 - (x.1 - x.2.2.ofLp 0)) •
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp
            ((ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 1))).comp
              (ContinuousLinearMap.snd ℝ ℝ (ℝ × EuclideanSpace ℝ (Fin 1))))))) x := by
  have hp : HasFDerivAt (fun y : ℝ × ℝ × EuclideanSpace ℝ (Fin 1) ↦ y.1)
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × EuclideanSpace ℝ (Fin 1))) x := hasFDerivAt_fst
  have hq : HasFDerivAt (fun y : ℝ × ℝ × EuclideanSpace ℝ (Fin 1) ↦ y.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 1))).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × EuclideanSpace ℝ (Fin 1)))) x :=
    hasFDerivAt_fst.comp x hasFDerivAt_snd
  have hz : HasFDerivAt (fun y : ℝ × ℝ × EuclideanSpace ℝ (Fin 1) ↦ y.2.2.ofLp 0)
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp
        ((ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 1))).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × EuclideanSpace ℝ (Fin 1))))) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt.comp x
      (hasFDerivAt_snd.comp x hasFDerivAt_snd)
  have h1 : HasFDerivAt (fun y : ℝ × ℝ × EuclideanSpace ℝ (Fin 1) ↦
      (y.1 - y.2.2.ofLp 0) ^ 2 / 2)
      ((x.1 - x.2.2.ofLp 0) •
        (ContinuousLinearMap.fst ℝ ℝ (ℝ × EuclideanSpace ℝ (Fin 1)) -
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp
            ((ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 1))).comp
              (ContinuousLinearMap.snd ℝ ℝ (ℝ × EuclideanSpace ℝ (Fin 1))))))) x := by
    have hdiff := hp.sub hz
    have hmul := (hdiff.mul hdiff).mul_const (1 / 2 : ℝ)
    refine (hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)).congr_fderiv
      ?_
    · change (y.1 - y.2.2.ofLp 0) ^ 2 / 2 =
        ((y.1 - y.2.2.ofLp 0) * (y.1 - y.2.2.ofLp 0)) * (1 / 2)
      ring
    · refine ContinuousLinearMap.ext fun v ↦ ?_
      simp [smul_eq_mul]
      ring
  have h2 : HasFDerivAt (fun y : ℝ × ℝ × EuclideanSpace ℝ (Fin 1) ↦ y.2.1 ^ 2 / 2)
      (x.2.1 •
        ((ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 1))).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × EuclideanSpace ℝ (Fin 1))))) x := by
    have hmul := (hq.mul hq).mul_const (1 / 2 : ℝ)
    refine (hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)).congr_fderiv
      ?_
    · change y.2.1 ^ 2 / 2 = (y.2.1 * y.2.1) * (1 / 2)
      ring
    · refine ContinuousLinearMap.ext fun v ↦ ?_
      simp [smul_eq_mul]
      ring
  refine ((h1.sub h2).add hz).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp [smul_eq_mul]
  ring

private lemma partialP_stdSaddleSystem_H (x : ℝ × ℝ × EuclideanSpace ℝ (Fin 1)) :
    partialP stdSaddleSystem.H x = x.1 - x.2.2.ofLp 0 := by
  rw [partialP_eq_of_hasFDerivAt (hasFDerivAt_stdSaddleSystem_H x)]
  simp

private lemma partialQ_stdSaddleSystem_H (x : ℝ × ℝ × EuclideanSpace ℝ (Fin 1)) :
    partialQ stdSaddleSystem.H x = -x.2.1 := by
  rw [partialQ_eq_of_hasFDerivAt (hasFDerivAt_stdSaddleSystem_H x)]
  simp

/-- Every $z \in \mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,1)$ yields a genuine
hyperbolic saddle point $(z_0, 0)$ of `stdSaddleSystem` with $H_{pp} = 1$, $H_{qq} = -1$, and
$H_{pq} = 0$. -/
theorem stdSaddleSystem_isSaddleAt (z : EuclideanSpace ℝ (Fin 1)) :
    stdSaddleSystem.IsSaddleAt z := by
  have hpp : partialPP stdSaddleSystem.H (stdSaddleSystem.saddlePt z) = 1 := by
    have hp_fun : partialP stdSaddleSystem.H =
        fun y : ℝ × ℝ × EuclideanSpace ℝ (Fin 1) ↦ y.1 - y.2.2.ofLp 0 :=
      funext partialP_stdSaddleSystem_H
    have hd : HasFDerivAt (partialP stdSaddleSystem.H)
        (ContinuousLinearMap.fst ℝ ℝ (ℝ × EuclideanSpace ℝ (Fin 1)) -
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp
            ((ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 1))).comp
              (ContinuousLinearMap.snd ℝ ℝ (ℝ × EuclideanSpace ℝ (Fin 1))))))
        (stdSaddleSystem.saddlePt z) := by
      rw [hp_fun]
      exact hasFDerivAt_fst.sub ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt.comp _
        (hasFDerivAt_snd.comp _ hasFDerivAt_snd))
    change partialP (partialP stdSaddleSystem.H) (stdSaddleSystem.saddlePt z) = 1
    rw [partialP_eq_of_hasFDerivAt hd]
    simp
  have hpq : partialPQ stdSaddleSystem.H (stdSaddleSystem.saddlePt z) = 0 := by
    have hp_fun : partialP stdSaddleSystem.H =
        fun y : ℝ × ℝ × EuclideanSpace ℝ (Fin 1) ↦ y.1 - y.2.2.ofLp 0 :=
      funext partialP_stdSaddleSystem_H
    have hd : HasFDerivAt (partialP stdSaddleSystem.H)
        (ContinuousLinearMap.fst ℝ ℝ (ℝ × EuclideanSpace ℝ (Fin 1)) -
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp
            ((ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 1))).comp
              (ContinuousLinearMap.snd ℝ ℝ (ℝ × EuclideanSpace ℝ (Fin 1))))))
        (stdSaddleSystem.saddlePt z) := by
      rw [hp_fun]
      exact hasFDerivAt_fst.sub ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt.comp _
        (hasFDerivAt_snd.comp _ hasFDerivAt_snd))
    change partialQ (partialP stdSaddleSystem.H) (stdSaddleSystem.saddlePt z) = 0
    rw [partialQ_eq_of_hasFDerivAt hd]
    simp
  have hqq : partialQQ stdSaddleSystem.H (stdSaddleSystem.saddlePt z) = -1 := by
    have hq_fun : partialQ stdSaddleSystem.H =
        fun y : ℝ × ℝ × EuclideanSpace ℝ (Fin 1) ↦ -y.2.1 :=
      funext partialQ_stdSaddleSystem_H
    have hd : HasFDerivAt (partialQ stdSaddleSystem.H)
        (-((ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 1))).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × EuclideanSpace ℝ (Fin 1)))))
        (stdSaddleSystem.saddlePt z) := by
      rw [hq_fun]
      exact (hasFDerivAt_fst.comp _ hasFDerivAt_snd).neg
    change partialQ (partialQ stdSaddleSystem.H) (stdSaddleSystem.saddlePt z) = -1
    rw [partialQ_eq_of_hasFDerivAt hd]
    simp
  refine ⟨contDiffAt_stdSaddleSystem_H _, ?_, ?_, ?_⟩
  · rw [partialP_stdSaddleSystem_H]
    simp [stdSaddleSystem]
  · rw [partialQ_stdSaddleSystem_H]
    simp [stdSaddleSystem]
  · rw [hpp, hqq, hpq]
    norm_num

/-- Explicit unperturbed separatrix trajectory $\gamma(t) = (z_0 + e^t, e^t, z)$ of
`stdSaddleSystem` at relative energy $E = 0$. -/
theorem stdSaddleSystem_separatrix_trajectory (z : EuclideanSpace ℝ (Fin 1)) :
    stdSaddleSystem.IsPerturbedTrajectory 0 Set.univ
      (fun t ↦ (z.ofLp 0 + Real.exp t, Real.exp t, z)) := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s ↦ (z.ofLp 0 + Real.exp s, Real.exp s, z))
      (stdSaddleSystem.perturbedField 0 (z.ofLp 0 + Real.exp t, Real.exp t, z)) t := by
    intro t
    have hexp := Real.hasDerivAt_exp t
    have h1 : HasDerivAt (fun s ↦ z.ofLp 0 + Real.exp s) (Real.exp t) t := by
      convert (hasDerivAt_const t (z.ofLp 0)).add hexp using 1
      simp
    have h2 :
        HasDerivAt (fun s ↦ (Real.exp s, z)) (Real.exp t, (0 : EuclideanSpace ℝ (Fin 1))) t :=
      hexp.prodMk (hasDerivAt_const t z)
    have hpair := h1.prodMk h2
    have heq : (Real.exp t, Real.exp t, (0 : EuclideanSpace ℝ (Fin 1))) =
        stdSaddleSystem.perturbedField 0 (z.ofLp 0 + Real.exp t, Real.exp t, z) := by
      simp [PerturbedHamSystem.perturbedField_zero, partialP_stdSaddleSystem_H,
        partialQ_stdSaddleSystem_H]
    rw [← heq]
    exact hpair
  exact ⟨fun t _ ↦ (hderiv t).hasDerivWithinAt, fun t _ ↦ hderiv t⟩

/-- Off-separatrix witness verifying that `stdSaddleSystem.relEnergy` and `stdSaddleSystem.fh`
take nonzero values at $(1, 0, 0)$ (so the energy-evolution theorem is non-vacuous). -/
theorem stdSaddleSystem_witness_nondegenerate :
    stdSaddleSystem.relEnergy (1, 0, 0) = 1 / 2 ∧
      stdSaddleSystem.fh (1, 0, 0) = -2 := by
  refine ⟨by simp [stdSaddleSystem], ?_⟩
  have hz : partialZ stdSaddleSystem.H (1, 0, 0) (WithLp.toLp 2 (fun _ ↦ (1 : ℝ))) = 0 := by
    rw [partialZ_eq_of_hasFDerivAt (hasFDerivAt_stdSaddleSystem_H (1, 0, 0))]
    simp
  have hzC : partialZ stdSaddleSystem.H (stdSaddleSystem.saddlePt 0)
      (WithLp.toLp 2 (fun _ ↦ (1 : ℝ))) = 1 := by
    rw [partialZ_eq_of_hasFDerivAt (hasFDerivAt_stdSaddleSystem_H (stdSaddleSystem.saddlePt 0))]
    simp [stdSaddleSystem]
  have hp : DifferentiableAt ℝ stdSaddleSystem.saddleP 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).differentiableAt
  have hq : DifferentiableAt ℝ stdSaddleSystem.saddleQ 0 := differentiableAt_const 0
  have hH : DifferentiableAt ℝ stdSaddleSystem.H (1, 0, 0) :=
    (hasFDerivAt_stdSaddleSystem_H (1, 0, 0)).differentiableAt
  obtain ⟨hpE, hqE, hzE⟩ :=
    stdSaddleSystem.partial_relEnergy hH (stdSaddleSystem_isSaddleAt 0) hp hq
  simp only [PerturbedHamSystem.fh_apply]
  rw [hpE, hqE, hzE]
  simp only [partialP_stdSaddleSystem_H, partialQ_stdSaddleSystem_H]
  have hfz : stdSaddleSystem.fz (1, 0, 0) 0 = WithLp.toLp 2 (fun _ ↦ (1 : ℝ)) := rfl
  rw [hfz, hz, hzC]
  norm_num [stdSaddleSystem]

end ConcreteWitness

end Papers.arxiv_2306_05765
