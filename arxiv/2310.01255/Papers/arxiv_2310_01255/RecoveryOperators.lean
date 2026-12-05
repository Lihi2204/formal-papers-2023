module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Brown, Thomas M. Bendall, Ian Boutle,
   Thomas Melvin, Ben Shipway, "Physics-Dynamics-Chemistry Coupling Across Different Meshes in
   LFRic-Atmosphere: Formulation and Idealised Tests", arXiv:2310.01255,
   https://arxiv.org/abs/2310.01255. Original paper copyright (c) 2023 the author(s) and Crown
   Copyright, Met Office, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Inter-Mesh Recovery Prolongation and Tendency Mapping Operators

This module formalizes the abstract linear operator framework for coupling atmospheric model
components across nested meshes of different horizontal resolutions in Section 3 and Section 4
of Brown, Bendall, Boutle, Melvin, and Shipway (`arXiv:2310.01255`).

## Main declarations

- `Papers.arxiv_2310_01255.recoveryProlongation`: Recovery-type prolongation operator
  $\mathcal{B}[\bm{X}] = \mathcal{R}[\bm{X}] - \mathcal{I}[\mathcal{A}[\mathcal{R}[\bm{X}]]] +
  \mathcal{I}[\bm{X}]$.
- `Papers.arxiv_2310_01255.recoveryProlongation_reversibility`: Reversibility
  $\mathcal{A}[\mathcal{B}[\bm{X}]] = \bm{X}$ under $\mathcal{A} \circ \mathcal{I} = \mathrm{id}$.
- `Papers.arxiv_2310_01255.recoveryProlongation_exact_of_reproduction`: Exact reproduction on
  the accuracy subspace of $\mathcal{R}$.
- `Papers.arxiv_2310_01255.paramIncrement`, `Papers.arxiv_2310_01255.finePhysicsStep`,
  `Papers.arxiv_2310_01255.coarsePhysicsStep`: Inter-mesh tendency-mapping updates.
- `Papers.arxiv_2310_01255.finePhysicsStep_steady_state`,
  `Papers.arxiv_2310_01255.coarsePhysicsStep_steady_state`: Steady-state preservation when
  physical parametrisations produce zero increment on their native mesh.
- `Papers.arxiv_2310_01255.min_le_mean`, `Papers.arxiv_2310_01255.mean_le_max`: Cell-average
  extrema containment for reversible prolongation operators.

## Source correspondence

- Section 3, Properties 1, 2, 9 (`\ref{prop:reversibility}`,
  `\ref{prop:steady-state}`, `\ref{prop:accuracy}`).
- Section 4, Requirements 1–2 (`\ref{req:simple reversibility}`,
  `\ref{req:zero preservation}`), Eqs. (`\ref{def:B}`), (`\ref{eqn:general reversibility proof}`),
  and (`\ref{eqn:map_tendencies}`).

## Formalization Notes

None in this section.
-/

public section

namespace Papers.arxiv_2310_01255

section AbstractOperators

variable {R Vc Vf : Type*} [Ring R] [AddCommGroup Vc] [Module R Vc]
  [AddCommGroup Vf] [Module R Vf]

/-- Recovery-type prolongation operator
$\mathcal{B}[\bm{X}] = \mathcal{R}[\bm{X}] - \mathcal{I}[\mathcal{A}[\mathcal{R}[\bm{X}]]] +
\mathcal{I}[\bm{X}]$ mapping coarse-mesh fields in `Vc` to fine-mesh fields in `Vf`, combining a
high-order reconstruction `R` with an identification-restriction correction using `I` and `A`. -/
@[expose]
def recoveryProlongation (A : Vf →ₗ[R] Vc) (I R_op : Vc →ₗ[R] Vf) : Vc →ₗ[R] Vf :=
  R_op - I.comp (A.comp R_op) + I

theorem recoveryProlongation_def (A : Vf →ₗ[R] Vc) (I R_op : Vc →ₗ[R] Vf) :
    recoveryProlongation A I R_op = R_op - I.comp (A.comp R_op) + I :=
  rfl

@[simp]
theorem recoveryProlongation_apply (A : Vf →ₗ[R] Vc) (I R_op : Vc →ₗ[R] Vf) (x : Vc) :
    recoveryProlongation A I R_op x = R_op x - I (A (R_op x)) + I x :=
  rfl

/-- Zero preservation (`\ref{req:zero preservation}`): a linear restriction operator maps the zero
field to zero. -/
theorem restriction_zero (A : Vf →ₗ[R] Vc) : A 0 = 0 :=
  map_zero A

/-- Zero preservation (`\ref{req:zero preservation}`): the recovery prolongation operator maps the
zero field to zero. -/
theorem recoveryProlongation_zero (A : Vf →ₗ[R] Vc) (I R_op : Vc →ₗ[R] Vf) :
    recoveryProlongation A I R_op 0 = 0 :=
  map_zero _

/-- Reversibility (`\ref{prop:reversibility}`, Eq. `\ref{eqn:general reversibility proof}`): if
the restriction operator `A` is a left inverse to the identification operator `I`
(`\ref{req:simple reversibility}`, $\mathcal{A}[\mathcal{I}[\bm{X}]] = \bm{X}$), then `A` is
also a left inverse to `recoveryProlongation A I R_op`. -/
theorem recoveryProlongation_reversibility {A : Vf →ₗ[R] Vc} {I : Vc →ₗ[R] Vf}
    (hAI : ∀ y : Vc, A (I y) = y) (R_op : Vc →ₗ[R] Vf) (x : Vc) :
    A (recoveryProlongation A I R_op x) = x := by
  rw [recoveryProlongation_apply, map_add, map_sub, hAI (A (R_op x)), hAI x, sub_self, zero_add]

/-- Bundled left-inverse form of `recoveryProlongation_reversibility`. -/
theorem comp_recoveryProlongation_eq_id {A : Vf →ₗ[R] Vc} {I : Vc →ₗ[R] Vf}
    (hAI : A.comp I = LinearMap.id) (R_op : Vc →ₗ[R] Vf) :
    A.comp (recoveryProlongation A I R_op) = LinearMap.id := by
  ext x
  exact recoveryProlongation_reversibility (fun y => LinearMap.congr_fun hAI y) R_op x

/-- Accuracy preservation (`\ref{prop:accuracy}`): whenever `R_op x` reproduces a target fine
field `xExact` whose restriction `A xExact` equals `x`, the recovery correction vanishes and
`recoveryProlongation A I R_op x` equals `xExact`. -/
theorem recoveryProlongation_exact_of_reproduction {A : Vf →ₗ[R] Vc} {I R_op : Vc →ₗ[R] Vf}
    {x : Vc} {xExact : Vf} (hR : R_op x = xExact) (hA : A xExact = x) :
    recoveryProlongation A I R_op x = xExact := by
  rw [recoveryProlongation_apply, hR, hA, sub_add_cancel]

/-- When `R_op x = I x` and `A (I x) = x`, the recovery prolongation reduces directly to `I x`. -/
theorem recoveryProlongation_eq_identification_of_eq {A : Vf →ₗ[R] Vc} {I R_op : Vc →ₗ[R] Vf}
    {x : Vc} (hAI : A (I x) = x) (hRI : R_op x = I x) :
    recoveryProlongation A I R_op x = I x := by
  rw [recoveryProlongation_apply, hRI, hAI, sub_add_cancel]

end AbstractOperators

section TendencyMapping

variable {Vd Vf Vbar : Type*} [AddCommGroup Vd] [AddCommGroup Vf] [AddCommGroup Vbar]

/-- Increment $\Delta \mathcal{P}[\bm{X}^n] = \mathcal{P}[\bm{X}^n] - \bm{X}^n$ produced by a
physical parametrisation operator `P` over a time step. -/
@[expose]
def paramIncrement (P : Vd → Vd) (x : Vd) : Vd :=
  P x - x

theorem paramIncrement_def (P : Vd → Vd) (x : Vd) :
    paramIncrement P x = P x - x :=
  rfl

/-- Increment vanishes at any fixed point $\mathcal{P}[\bm{X}] = \bm{X}$ of the parametrisation. -/
@[simp]
theorem paramIncrement_eq_zero_of_fixed {P : Vd → Vd} {x : Vd} (hP : P x = x) :
    paramIncrement P x = 0 := by
  rw [paramIncrement_def, hP, sub_self]

/-- Tendency-mapping update for a physical parametrisation $\widehat{\mathcal{P}}$ computed on a
finer mesh `Vf` than the dynamical core `Vd` (Eq. `\ref{eqn:map_tendencies}`, left):
$\bm{X}^{n+1} = \bm{X}^n + \mathcal{A}[\Delta\widehat{\mathcal{P}}[\mathcal{B}[\bm{X}^n]]]$. -/
@[expose]
def finePhysicsStep (A : Vf → Vd) (B : Vd → Vf) (Pf : Vf → Vf) (x : Vd) : Vd :=
  x + A (paramIncrement Pf (B x))

theorem finePhysicsStep_def (A : Vf → Vd) (B : Vd → Vf) (Pf : Vf → Vf) (x : Vd) :
    finePhysicsStep A B Pf x = x + A (paramIncrement Pf (B x)) :=
  rfl

/-- Tendency-mapping update for a physical parametrisation $\overline{\mathcal{P}}$ computed on a
coarser mesh `Vbar` than the dynamical core `Vd` (Eq. `\ref{eqn:map_tendencies}`, right):
$\bm{X}^{n+1} = \bm{X}^n + \mathcal{B}[\Delta\overline{\mathcal{P}}[\mathcal{A}[\bm{X}^n]]]$. -/
@[expose]
def coarsePhysicsStep (A : Vd → Vbar) (B : Vbar → Vd) (Pc : Vbar → Vbar) (x : Vd) : Vd :=
  x + B (paramIncrement Pc (A x))

theorem coarsePhysicsStep_def (A : Vd → Vbar) (B : Vbar → Vd) (Pc : Vbar → Vbar) (x : Vd) :
    coarsePhysicsStep A B Pc x = x + B (paramIncrement Pc (A x)) :=
  rfl

/-- Steady-state preservation (`\ref{prop:steady-state}`) for fine-mesh physics: if
$\widehat{\mathcal{P}}[\mathcal{B}[\bm{X}^n]] = \mathcal{B}[\bm{X}^n]$ and
$\mathcal{A}[\bm{0}] = \bm{0}$, then $\bm{X}^{n+1} = \bm{X}^n$. -/
theorem finePhysicsStep_steady_state {A : Vf → Vd} {B : Vd → Vf} {Pf : Vf → Vf} {x : Vd}
    (hPf : Pf (B x) = B x) (hA0 : A 0 = 0) :
    finePhysicsStep A B Pf x = x := by
  rw [finePhysicsStep_def, paramIncrement_eq_zero_of_fixed hPf, hA0, add_zero]

/-- Steady-state preservation (`\ref{prop:steady-state}`) for coarse-mesh physics: if
$\overline{\mathcal{P}}[\mathcal{A}[\bm{X}^n]] = \mathcal{A}[\bm{X}^n]$ and
$\mathcal{B}[\bm{0}] = \bm{0}$, then $\bm{X}^{n+1} = \bm{X}^n$. -/
theorem coarsePhysicsStep_steady_state {A : Vd → Vbar} {B : Vbar → Vd} {Pc : Vbar → Vbar} {x : Vd}
    (hPc : Pc (A x) = A x) (hB0 : B 0 = 0) :
    coarsePhysicsStep A B Pc x = x := by
  rw [coarsePhysicsStep_def, paramIncrement_eq_zero_of_fixed hPc, hB0, add_zero]

end TendencyMapping

section ExtremaContainment

/-- Arithmetic mean over a nonempty finite index set `s` lies above the minimum value on `s`,
supporting the extrema-containment property noted in Section 4 (`main.tex:440`) for reversible
prolongation operators whose restriction is a cell average. -/
theorem min_le_mean {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ) :
    s.inf' hs f ≤ (∑ j ∈ s, f j) / (s.card : ℝ) := by
  have hcard_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hs)
  rw [le_div_iff₀ hcard_pos]
  have hsum : ∑ j ∈ s, s.inf' hs f ≤ ∑ j ∈ s, f j :=
    Finset.sum_le_sum (fun j hj => Finset.inf'_le f hj)
  simpa [Finset.sum_const, nsmul_eq_mul, mul_comm] using hsum

/-- Arithmetic mean over a nonempty finite index set `s` lies below the maximum value on `s`,
supporting the extrema-containment property noted in Section 4 (`main.tex:440`). -/
theorem mean_le_max {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ) :
    (∑ j ∈ s, f j) / (s.card : ℝ) ≤ s.sup' hs f := by
  have hcard_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hs)
  rw [div_le_iff₀ hcard_pos]
  have hsum : ∑ j ∈ s, f j ≤ ∑ j ∈ s, s.sup' hs f :=
    Finset.sum_le_sum (fun j hj => Finset.le_sup' f hj)
  simpa [Finset.sum_const, nsmul_eq_mul, mul_comm] using hsum

end ExtremaContainment

end Papers.arxiv_2310_01255
