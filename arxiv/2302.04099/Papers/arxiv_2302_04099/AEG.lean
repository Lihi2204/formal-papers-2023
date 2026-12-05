module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quoc Tran-Dinh,
   "Extragradient-Type Methods with O(1/k) Last-Iterate Convergence Rates for Co-Hypomonotone
   Inclusions", arXiv:2302.04099 (v2), https://arxiv.org/abs/2302.04099v2. Original paper
   copyright (c) 2023 Quoc Tran-Dinh, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.Cohypomonotone

/-!
# Nesterov's Accelerated Extragradient (AEG) Method for Co-Hypomonotone Inclusions

Formalization of Nesterov's accelerated forward-backward-forward splitting (AEG) algorithm for
co-hypomonotone inclusions $0 \in F(x) + T(x)$ over arbitrary real inner product spaces $H$,
establishing the $O(1/k^2)$ squared-residual last-iterate convergence rate (corresponding to
$O(1/k)$ residual norm decay) for both inclusion residuals and the forward-backward residual
operator.

## Main declarations

- **Algorithm parameters & sequence predicates**:
  `Papers.arxiv_2302_04099.aegT`, `Papers.arxiv_2302_04099.aegEta`,
  `Papers.arxiv_2302_04099.aegEtaHat`, `Papers.arxiv_2302_04099.aegTheta`,
  `Papers.arxiv_2302_04099.aegNu`, `Papers.arxiv_2302_04099.aegWPrev`,
  `Papers.arxiv_2302_04099.IsAEGSeq`, `Papers.arxiv_2302_04099.IsAEGImplicitSeq`,
  `Papers.arxiv_2302_04099.isAEGSeq_iff_exists_isAEGImplicitSeq`,
  `Papers.arxiv_2302_04099.IsAEGSeq.y_succ_eq_elim_z`.
- **Explicit iterator**: `Papers.arxiv_2302_04099.aegSeq`,
  `Papers.arxiv_2302_04099.aegX`, `Papers.arxiv_2302_04099.aegY`,
  `Papers.arxiv_2302_04099.aegZ`, `Papers.arxiv_2302_04099.aegW`,
  `Papers.arxiv_2302_04099.isAEGSeq_aegSeq`,
  `Papers.arxiv_2302_04099.aegX_zero_eq_resolvent`.
- **Lyapunov potential & lower-bound lemma**:
  `Papers.arxiv_2302_04099.aegPotential`, `Papers.arxiv_2302_04099.IsAEGSeq.w_mem`,
  `Papers.arxiv_2302_04099.IsAEGSeq.exists_mem_T_w_eq`,
  `Papers.arxiv_2302_04099.IsAEGSeq.norm_fbResidual_le`,
  `Papers.arxiv_2302_04099.IsAEGSeq.potential_lower_bound`,
  `Papers.arxiv_2302_04099.IsAEGSeq.potential_lower_bound_fbResidual`.
- **Convergence theorems & parameter existence**:
  `Papers.arxiv_2302_04099.aeg_convergence`,
  `Papers.arxiv_2302_04099.aeg_convergence_of_nonneg_rho`,
  `Papers.arxiv_2302_04099.aeg_convergence_aegSeq`,
  `Papers.arxiv_2302_04099.aeg_convergence_fbResidual`,
  `Papers.arxiv_2302_04099.aeg_convergence_fbResidual_of_nonneg_rho`,
  `Papers.arxiv_2302_04099.exists_aeg_stepsize`.
- **Concrete witness & remark counterexample**:
  `Papers.arxiv_2302_04099.exists_nontrivial_aeg_convergence_witness`,
  `Papers.arxiv_2302_04099.aeg_neg_eta_remark_counterexample`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2302.04099v2`, Sections 2–3):
- `\eqref{eq:AcEG_v0}` (implicit formulation): `IsAEGImplicitSeq`.
- `\eqref{eq:AcEG}`, `\label{re:general_resolvent}` (AEG scheme with possibly multivalued
  resolvent): `IsAEGSeq`, `isAEGSeq_iff_exists_isAEGImplicitSeq`, `aegSeq`, `isAEGSeq_aegSeq`.
- `\eqref{eq:AcEG_v3}` (eliminated-$z$ form): `IsAEGSeq.y_succ_eq_elim_z`.
- `\eqref{eq:AcEG_potential_func}` (Lyapunov potential): `aegPotential`.
- `\label{le:P_lowerbound}`, `\eqref{eq:G_vs_w}`, `\eqref{eq:P_lowerbound}`,
  `\eqref{eq:P_lowerbound2}`: `IsAEGSeq.w_mem`, `IsAEGSeq.norm_fbResidual_le`,
  `IsAEGSeq.potential_lower_bound`, `IsAEGSeq.potential_lower_bound_fbResidual`.
- `\label{th:AcEG_convergence}`, `\eqref{eq:AcEG_para_choice}`, `\eqref{eq:AcEG_convergence}`,
  `\eqref{eq:AcEG_convergence_b}`: `aegT`, `aegEta`, `aegEtaHat`, `aegTheta`, `aegNu`,
  `aeg_convergence`, `aeg_convergence_of_nonneg_rho`, `aeg_convergence_fbResidual`,
  `aeg_convergence_fbResidual_of_nonneg_rho`, `exists_aeg_stepsize`.

## Formalization Notes

- Remark following `\label{th:AcEG_convergence}` states that for $\rho < 0$, the convergence bounds
  remain valid as long as $-1 < L(\gamma + 2\rho) \le 1$; when $\eta = \gamma + 2\rho < 0$, the
  bound `\eqref{eq:AcEG_convergence}` can fail (formalized in
  `Papers.arxiv_2302_04099.aeg_neg_eta_remark_counterexample`). Requiring $0 < \gamma + 2\rho$
  makes the theorem hold for negative $\rho$ as well.
- Minor display typos in `\label{le:P_lowerbound}` ($\mathcal{G}_\eta x^k$ written in place of
  $\mathcal{G}_\eta x^{k-1}$) and in the proof of `\label{th:AcEG_convergence}` (a spurious
  factor of $1/2$ in the intermediate line for $\mathcal{P}_0$, and $\mathcal{P}_k$/$\|w^{k-1}\|^2$
  written where $\mathcal{P}_{k+1}$/$\|w^k\|^2$ is bounded) do not affect the theorem statements.
-/

public section

namespace Papers.arxiv_2302_04099

open MonotoneOperator Set
open scoped InnerProductSpace NNReal

/-! ### AEG Parameters and Iterate Specification -/

section Parameters

/-- The Nesterov acceleration sequence $t_k := k + 2$ used in AEG. -/
noncomputable def aegT (k : ℕ) : ℝ := (k : ℝ) + 2

/-- Definitional unfolding of `Papers.arxiv_2302_04099.aegT`. -/
theorem aegT_def (k : ℕ) : aegT k = (k : ℝ) + 2 := by rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2302_04099.aegT`. -/
@[simp, grind =] theorem aegT_apply (k : ℕ) : aegT k = (k : ℝ) + 2 := by rfl

/-- Positivity of $t_k = k + 2$. -/
theorem aegT_pos (k : ℕ) : 0 < aegT k := by rw [aegT_apply]; positivity

/-- Nonzeroness of $t_k = k + 2$. -/
theorem aegT_ne_zero (k : ℕ) : aegT k ≠ 0 := (aegT_pos k).ne'

/-- Positivity of $t_k - 1 = k + 1$. -/
theorem aegT_sub_one_pos (k : ℕ) : 0 < aegT k - 1 := by rw [aegT_apply]; linarith

/-- Nonzeroness of $t_k - 1 = k + 1$. -/
theorem aegT_sub_one_ne_zero (k : ℕ) : aegT k - 1 ≠ 0 := (aegT_sub_one_pos k).ne'

/-- Recurrence $t_{k+1} = t_k + 1$. -/
theorem aegT_succ (k : ℕ) : aegT (k + 1) = aegT k + 1 := by
  simp only [aegT_apply, Nat.cast_add, Nat.cast_one]; ring

/-- The resolvent stepsize $\eta := \gamma + 2\rho$ in AEG. -/
noncomputable def aegEta (γ ρ : ℝ) : ℝ := γ + 2 * ρ

/-- Definitional unfolding of `Papers.arxiv_2302_04099.aegEta`. -/
theorem aegEta_def (γ ρ : ℝ) : aegEta γ ρ = γ + 2 * ρ := by rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2302_04099.aegEta`. -/
@[simp, grind =] theorem aegEta_apply (γ ρ : ℝ) : aegEta γ ρ = γ + 2 * ρ := by rfl

/-- The auxiliary correction stepsize $\hat{\eta}_k := \frac{(t_k - 1)\eta}{t_k}$ in AEG. -/
noncomputable def aegEtaHat (η : ℝ) (k : ℕ) : ℝ := (aegT k - 1) * η / aegT k

/-- Definitional unfolding of `Papers.arxiv_2302_04099.aegEtaHat`. -/
theorem aegEtaHat_def (η : ℝ) (k : ℕ) : aegEtaHat η k = (aegT k - 1) * η / aegT k := by rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2302_04099.aegEtaHat`. -/
@[simp, grind =] theorem aegEtaHat_apply (η : ℝ) (k : ℕ) :
    aegEtaHat η k = (aegT k - 1) * η / aegT k := by rfl

/-- Initial value $\hat{\eta}_0 = \eta / 2$. -/
theorem aegEtaHat_zero (η : ℝ) : aegEtaHat η 0 = η / 2 := by
  rw [aegEtaHat_apply, aegT_apply]; norm_num

/-- Nonzeroness of $\hat{\eta}_k$ whenever $\eta \ne 0$. -/
theorem aegEtaHat_ne_zero {η : ℝ} (hη : η ≠ 0) (k : ℕ) : aegEtaHat η k ≠ 0 := by
  rw [aegEtaHat_apply]
  exact div_ne_zero (mul_ne_zero (aegT_sub_one_ne_zero k) hη) (aegT_ne_zero k)

/-- Initial ratio $\eta / \hat{\eta}_0 = 2$ whenever $\eta \ne 0$. -/
theorem div_aegEtaHat_zero {η : ℝ} (hη : η ≠ 0) : η / aegEtaHat η 0 = 2 := by
  rw [aegEtaHat_zero]
  field_simp [hη]

/-- The momentum parameter $\theta_k := \frac{t_k - 1}{t_{k+1}}$ in AEG. -/
noncomputable def aegTheta (k : ℕ) : ℝ := (aegT k - 1) / aegT (k + 1)

/-- Definitional unfolding of `Papers.arxiv_2302_04099.aegTheta`. -/
theorem aegTheta_def (k : ℕ) : aegTheta k = (aegT k - 1) / aegT (k + 1) := by rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2302_04099.aegTheta`. -/
@[simp, grind =] theorem aegTheta_apply (k : ℕ) :
    aegTheta k = (aegT k - 1) / aegT (k + 1) := by rfl

/-- Positivity of $\theta_k$. -/
theorem aegTheta_pos (k : ℕ) : 0 < aegTheta k :=
  div_pos (aegT_sub_one_pos k) (aegT_pos (k + 1))

/-- Nonzeroness of $\theta_k$. -/
theorem aegTheta_ne_zero (k : ℕ) : aegTheta k ≠ 0 := (aegTheta_pos k).ne'

/-- The mixing parameter $\nu_k := \frac{t_k}{t_{k+1}}$ in AEG. -/
noncomputable def aegNu (k : ℕ) : ℝ := aegT k / aegT (k + 1)

/-- Definitional unfolding of `Papers.arxiv_2302_04099.aegNu`. -/
theorem aegNu_def (k : ℕ) : aegNu k = aegT k / aegT (k + 1) := by rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2302_04099.aegNu`. -/
@[simp, grind =] theorem aegNu_apply (k : ℕ) : aegNu k = aegT k / aegT (k + 1) := by rfl

/-- Positivity of $\nu_k$. -/
theorem aegNu_pos (k : ℕ) : 0 < aegNu k := div_pos (aegT_pos k) (aegT_pos (k + 1))

end Parameters

section WPrev

variable {H : Type*}

/-- Shifted sequence representing $w^{k-1}$: `aegWPrev w wPrev0 0 = wPrev0` and
`aegWPrev w wPrev0 (k + 1) = w k`. -/
def aegWPrev (w : ℕ → H) (wPrev0 : H) : ℕ → H
  | 0 => wPrev0
  | k + 1 => w k

/-- Definitional unfolding of `Papers.arxiv_2302_04099.aegWPrev`. -/
theorem aegWPrev_def (w : ℕ → H) (wPrev0 : H) :
    ∀ k : ℕ, aegWPrev w wPrev0 k = match k with | 0 => wPrev0 | m + 1 => w m
  | 0 => rfl
  | _ + 1 => rfl

/-- Evaluation of `Papers.arxiv_2302_04099.aegWPrev` at `0`. -/
@[simp, grind =] theorem aegWPrev_zero (w : ℕ → H) (wPrev0 : H) :
    aegWPrev w wPrev0 0 = wPrev0 := by rfl

/-- Evaluation of `Papers.arxiv_2302_04099.aegWPrev` at `k + 1`. -/
@[simp, grind =] theorem aegWPrev_succ (w : ℕ → H) (wPrev0 : H) (k : ℕ) :
    aegWPrev w wPrev0 (k + 1) = w k := by rfl

end WPrev

section Sequences

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Relational specification of a trajectory $(x^k, y^k, z^k, w^k)$ generated by the accelerated
FBFS (`AEG`) method, allowing a possibly multivalued resolvent $J_{\eta T}$. -/
def IsAEGSeq (F : H → H) (T : H → Set H) (γ η : ℝ) (ηHat θ ν : ℕ → ℝ)
    (x y z w : ℕ → H) (wPrev0 : H) : Prop :=
  y 0 = x 0 ∧
  z 0 = x 0 ∧
  wPrev0 = (η / ηHat 0) • w 0 ∧
  (∀ k : ℕ, x k ∈ setResolvent T η (y k - η • F (y k) + ηHat k • aegWPrev w wPrev0 k)) ∧
  (∀ k : ℕ, w k = η⁻¹ • (y k - x k + ηHat k • aegWPrev w wPrev0 k) + F (x k) - F (y k)) ∧
  (∀ k : ℕ, z (k + 1) = x k - γ • w k) ∧
  (∀ k : ℕ, y (k + 1) = z (k + 1) + θ k • (z (k + 1) - z k) + ν k • (y k - z (k + 1)))

/-- Definitional unfolding of `Papers.arxiv_2302_04099.IsAEGSeq`. -/
theorem isAEGSeq_def (F : H → H) (T : H → Set H) (γ η : ℝ) (ηHat θ ν : ℕ → ℝ)
    (x y z w : ℕ → H) (wPrev0 : H) :
    IsAEGSeq F T γ η ηHat θ ν x y z w wPrev0 ↔
      y 0 = x 0 ∧
      z 0 = x 0 ∧
      wPrev0 = (η / ηHat 0) • w 0 ∧
      (∀ k : ℕ, x k ∈ setResolvent T η (y k - η • F (y k) + ηHat k • aegWPrev w wPrev0 k)) ∧
      (∀ k : ℕ, w k = η⁻¹ • (y k - x k + ηHat k • aegWPrev w wPrev0 k) + F (x k) - F (y k)) ∧
      (∀ k : ℕ, z (k + 1) = x k - γ • w k) ∧
      (∀ k : ℕ, y (k + 1) = z (k + 1) + θ k • (z (k + 1) - z k) + ν k • (y k - z (k + 1))) :=
  Iff.rfl

/-- Unfolding characterization of `Papers.arxiv_2302_04099.IsAEGSeq`. -/
@[simp, grind =] theorem isAEGSeq_iff {F : H → H} {T : H → Set H} {γ η : ℝ}
    {ηHat θ ν : ℕ → ℝ} {x y z w : ℕ → H} {wPrev0 : H} :
    IsAEGSeq F T γ η ηHat θ ν x y z w wPrev0 ↔
      y 0 = x 0 ∧
      z 0 = x 0 ∧
      wPrev0 = (η / ηHat 0) • w 0 ∧
      (∀ k : ℕ, x k ∈ setResolvent T η (y k - η • F (y k) + ηHat k • aegWPrev w wPrev0 k)) ∧
      (∀ k : ℕ, w k = η⁻¹ • (y k - x k + ηHat k • aegWPrev w wPrev0 k) + F (x k) - F (y k)) ∧
      (∀ k : ℕ, z (k + 1) = x k - γ • w k) ∧
      (∀ k : ℕ, y (k + 1) = z (k + 1) + θ k • (z (k + 1) - z k) + ν k • (y k - z (k + 1))) :=
  Iff.rfl

section IsAEGSeqAccessors

variable {F : H → H} {T : H → Set H} {γ η : ℝ} {ηHat θ ν : ℕ → ℝ}
  {x y z w : ℕ → H} {wPrev0 : H}

/-- Initial condition $y^0 = x^0$ for an AEG sequence. -/
theorem IsAEGSeq.y_zero (h : IsAEGSeq F T γ η ηHat θ ν x y z w wPrev0) : y 0 = x 0 := h.1

/-- Initial condition $z^0 = x^0$ for an AEG sequence. -/
theorem IsAEGSeq.z_zero (h : IsAEGSeq F T γ η ηHat θ ν x y z w wPrev0) : z 0 = x 0 := h.2.1

/-- Initial condition $w^{-1} = (\eta / \hat{\eta}_0) w^0$ for an AEG sequence. -/
theorem IsAEGSeq.wPrev_zero (h : IsAEGSeq F T γ η ηHat θ ν x y z w wPrev0) :
    wPrev0 = (η / ηHat 0) • w 0 := h.2.2.1

/-- Resolvent inclusion at step $k$ for an AEG sequence. -/
theorem IsAEGSeq.x_mem_resolvent (h : IsAEGSeq F T γ η ηHat θ ν x y z w wPrev0) (k : ℕ) :
    x k ∈ setResolvent T η (y k - η • F (y k) + ηHat k • aegWPrev w wPrev0 k) :=
  h.2.2.2.1 k

/-- Residual formula for $w^k$ in an AEG sequence. -/
theorem IsAEGSeq.w_eq (h : IsAEGSeq F T γ η ηHat θ ν x y z w wPrev0) (k : ℕ) :
    w k = η⁻¹ • (y k - x k + ηHat k • aegWPrev w wPrev0 k) + F (x k) - F (y k) :=
  h.2.2.2.2.1 k

/-- Update $z^{k+1} = x^k - \gamma w^k$ in an AEG sequence. -/
theorem IsAEGSeq.z_succ (h : IsAEGSeq F T γ η ηHat θ ν x y z w wPrev0) (k : ℕ) :
    z (k + 1) = x k - γ • w k :=
  h.2.2.2.2.2.1 k

/-- Extrapolation update for $y^{k+1}$ in an AEG sequence. -/
theorem IsAEGSeq.y_succ (h : IsAEGSeq F T γ η ηHat θ ν x y z w wPrev0) (k : ℕ) :
    y (k + 1) = z (k + 1) + θ k • (z (k + 1) - z k) + ν k • (y k - z (k + 1)) :=
  h.2.2.2.2.2.2 k

end IsAEGSeqAccessors

/-- Implicit formulation of the accelerated FBFS scheme with explicit selections
$\xi^k \in T(x^k)$. -/
def IsAEGImplicitSeq (F : H → H) (T : H → Set H) (γ η : ℝ) (ηHat θ ν : ℕ → ℝ)
    (x y z ξ : ℕ → H) : Prop :=
  y 0 = x 0 ∧
  z 0 = x 0 ∧
  (∀ k : ℕ, ξ k ∈ T (x k)) ∧
  (∀ k : ℕ, z (k + 1) = x k - γ • (F (x k) + ξ k)) ∧
  (∀ k : ℕ, y (k + 1) = z (k + 1) + θ k • (z (k + 1) - z k) + ν k • (y k - z (k + 1))) ∧
  (∀ k : ℕ, x (k + 1) =
    y (k + 1) - η • (F (y (k + 1)) + ξ (k + 1)) + ηHat (k + 1) • (F (x k) + ξ k))

/-- Definitional unfolding of `Papers.arxiv_2302_04099.IsAEGImplicitSeq`. -/
theorem isAEGImplicitSeq_def (F : H → H) (T : H → Set H) (γ η : ℝ) (ηHat θ ν : ℕ → ℝ)
    (x y z ξ : ℕ → H) :
    IsAEGImplicitSeq F T γ η ηHat θ ν x y z ξ ↔
      y 0 = x 0 ∧
      z 0 = x 0 ∧
      (∀ k : ℕ, ξ k ∈ T (x k)) ∧
      (∀ k : ℕ, z (k + 1) = x k - γ • (F (x k) + ξ k)) ∧
      (∀ k : ℕ, y (k + 1) = z (k + 1) + θ k • (z (k + 1) - z k) + ν k • (y k - z (k + 1))) ∧
      (∀ k : ℕ, x (k + 1) =
        y (k + 1) - η • (F (y (k + 1)) + ξ (k + 1)) + ηHat (k + 1) • (F (x k) + ξ k)) :=
  Iff.rfl

/-- Unfolding characterization of `Papers.arxiv_2302_04099.IsAEGImplicitSeq`. -/
@[simp, grind =] theorem isAEGImplicitSeq_iff {F : H → H} {T : H → Set H} {γ η : ℝ}
    {ηHat θ ν : ℕ → ℝ} {x y z ξ : ℕ → H} :
    IsAEGImplicitSeq F T γ η ηHat θ ν x y z ξ ↔
      y 0 = x 0 ∧
      z 0 = x 0 ∧
      (∀ k : ℕ, ξ k ∈ T (x k)) ∧
      (∀ k : ℕ, z (k + 1) = x k - γ • (F (x k) + ξ k)) ∧
      (∀ k : ℕ, y (k + 1) = z (k + 1) + θ k • (z (k + 1) - z k) + ν k • (y k - z (k + 1))) ∧
      (∀ k : ℕ, x (k + 1) =
        y (k + 1) - η • (F (y (k + 1)) + ξ (k + 1)) + ηHat (k + 1) • (F (x k) + ξ k)) :=
  Iff.rfl

/-- From an AEG sequence with $\eta \ne 0$, one extracts explicit selections $\xi^k \in T(x^k)$
satisfying $w^k = F(x^k) + \xi^k$ and the implicit AEG system. -/
theorem IsAEGSeq.exists_isAEGImplicitSeq {F : H → H} {T : H → Set H} {γ η : ℝ}
    {ηHat θ ν : ℕ → ℝ} {x y z w : ℕ → H} {wPrev0 : H}
    (h : IsAEGSeq F T γ η ηHat θ ν x y z w wPrev0) (hη : η ≠ 0) :
    ∃ ξ : ℕ → H, IsAEGImplicitSeq F T γ η ηHat θ ν x y z ξ ∧ ∀ k : ℕ, w k = F (x k) + ξ k := by
  let ξ : ℕ → H := fun k ↦ η⁻¹ • ((y k - η • F (y k) + ηHat k • aegWPrev w wPrev0 k) - x k)
  have hw_eq : ∀ k : ℕ, w k = F (x k) + ξ k := fun k ↦ by
    dsimp only [ξ]
    rw [h.w_eq k]
    have hrew : (y k - η • F (y k) + ηHat k • aegWPrev w wPrev0 k) - x k =
        (y k - x k + ηHat k • aegWPrev w wPrev0 k) - η • F (y k) := by abel
    rw [hrew, smul_sub, inv_smul_smul₀ hη]
    abel
  refine ⟨ξ, ⟨h.y_zero, h.z_zero, fun k ↦ ?_, fun k ↦ ?_, h.y_succ, fun k ↦ ?_⟩, hw_eq⟩
  · exact (mem_setResolvent_iff_mem hη).mp (h.x_mem_resolvent k)
  · rw [h.z_succ k, hw_eq k]
  · have hwk := h.w_eq (k + 1)
    rw [aegWPrev_succ, hw_eq k] at hwk
    have hmul := congrArg (η • ·) hwk
    rw [smul_sub, smul_add] at hmul
    rw [smul_inv_smul₀ hη] at hmul
    have hξ_eq : η • ξ (k + 1) = η • w (k + 1) - η • F (x (k + 1)) := by
      rw [hw_eq (k + 1), smul_add]; abel
    rw [smul_add]
    apply eq_of_sub_eq_zero
    calc x (k + 1) - (y (k + 1) - (η • F (y (k + 1)) + η • ξ (k + 1)) +
          ηHat (k + 1) • (F (x k) + ξ k))
        = x (k + 1) - y (k + 1) + η • F (y (k + 1)) + η • ξ (k + 1) -
            ηHat (k + 1) • (F (x k) + ξ k) := by abel
      _ = x (k + 1) - y (k + 1) + η • F (y (k + 1)) + η • w (k + 1) -
            η • F (x (k + 1)) - ηHat (k + 1) • (F (x k) + ξ k) := by rw [hξ_eq]; abel
      _ = 0 := by rw [hmul]; abel

/-- Any implicit AEG trajectory with $\eta \ne 0$ and $\hat{\eta}_0 \ne 0$ yields an AEG
sequence with $w^k = F(x^k) + \xi^k$. -/
theorem IsAEGImplicitSeq.isAEGSeq {F : H → H} {T : H → Set H} {γ η : ℝ}
    {ηHat θ ν : ℕ → ℝ} {x y z ξ : ℕ → H}
    (h : IsAEGImplicitSeq F T γ η ηHat θ ν x y z ξ) (hη : η ≠ 0) (hηHat0 : ηHat 0 ≠ 0) :
    IsAEGSeq F T γ η ηHat θ ν x y z (fun k ↦ F (x k) + ξ k)
      ((η / ηHat 0) • (F (x 0) + ξ 0)) := by
  let w : ℕ → H := fun k ↦ F (x k) + ξ k
  refine ⟨h.1, h.2.1, rfl, fun k ↦ ?_, fun k ↦ ?_, h.2.2.2.1, h.2.2.2.2.1⟩
  · cases k with
    | zero =>
      refine mem_setResolvent_iff.mpr ⟨ξ 0, h.2.2.1 0, ?_⟩
      rw [aegWPrev_zero, h.1, smul_smul, mul_div_cancel₀ _ hηHat0, smul_add]
      abel
    | succ k =>
      refine mem_setResolvent_iff.mpr ⟨ξ (k + 1), h.2.2.1 (k + 1), ?_⟩
      rw [aegWPrev_succ, h.2.2.2.2.2 k, smul_add]
      abel
  · cases k with
    | zero =>
      dsimp only
      have hcoef : (η⁻¹ * ηHat 0) * (η / ηHat 0) = 1 := by field_simp [hη, hηHat0]
      rw [aegWPrev_zero, h.1, sub_self, zero_add, smul_smul, smul_smul, hcoef, one_smul]
      abel
    | succ k =>
      dsimp only
      have harg : y (k + 1) - x (k + 1) + ηHat (k + 1) • (F (x k) + ξ k) =
          η • (F (y (k + 1)) + ξ (k + 1)) := by
        rw [h.2.2.2.2.2 k, smul_add]
        abel
      rw [aegWPrev_succ, harg, inv_smul_smul₀ hη]
      abel

/-- Equivalence between the resolvent AEG specification and the implicit selection form when
$\eta \ne 0$ and $\hat{\eta}_0 \ne 0$. -/
theorem isAEGSeq_iff_exists_isAEGImplicitSeq {F : H → H} {T : H → Set H} {γ η : ℝ}
    {ηHat θ ν : ℕ → ℝ} {x y z : ℕ → H} (hη : η ≠ 0) (hηHat0 : ηHat 0 ≠ 0) :
    (∃ (w : ℕ → H) (wPrev0 : H), IsAEGSeq F T γ η ηHat θ ν x y z w wPrev0) ↔
      (∃ ξ : ℕ → H, IsAEGImplicitSeq F T γ η ηHat θ ν x y z ξ) :=
  ⟨fun ⟨_, _, h⟩ ↦ let ⟨ξ, hξ, _⟩ := h.exists_isAEGImplicitSeq hη; ⟨ξ, hξ⟩,
    fun ⟨ξ, hξ⟩ ↦ ⟨fun k ↦ F (x k) + ξ k, (η / ηHat 0) • (F (x 0) + ξ 0),
      hξ.isAEGSeq hη hηHat0⟩⟩

/-- Eliminated-$z$ update formula for an AEG sequence at step $k \ge 1$. -/
theorem IsAEGSeq.y_succ_eq_elim_z {F : H → H} {T : H → Set H} {γ η : ℝ}
    {ηHat θ ν : ℕ → ℝ} {x y z w : ℕ → H} {wPrev0 : H}
    (h : IsAEGSeq F T γ η ηHat θ ν x y z w wPrev0) (hη : η ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    y (k + 1) = x k + θ k • (x k - x (k - 1)) -
        (γ * (1 + θ k - ν k) - η * ν k) • w k +
        (γ * θ k - ν k * ηHat k) • w (k - 1) -
        (η * ν k) • (F (x k) - F (y k)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel]
  have hwk := h.w_eq (m + 1)
  rw [aegWPrev_succ] at hwk
  have hmul := congrArg (η • ·) hwk
  rw [smul_sub, smul_add, smul_inv_smul₀ hη] at hmul
  have hy_sub : y (m + 1) - z (m + 2) =
      γ • w (m + 1) + η • w (m + 1) - η • (F (x (m + 1)) - F (y (m + 1))) -
        ηHat (m + 1) • w m := by
    rw [h.z_succ (m + 1)]
    apply eq_of_sub_eq_zero
    have h1 :
        (y (m + 1) - (x (m + 1) - γ • w (m + 1))) -
            (γ • w (m + 1) + η • w (m + 1) - η • (F (x (m + 1)) - F (y (m + 1))) -
              ηHat (m + 1) • w m) =
          (y (m + 1) - x (m + 1) + ηHat (m + 1) • w m + η • F (x (m + 1)) - η • F (y (m + 1))) -
            η • w (m + 1) := by
      rw [smul_sub]; abel
    rw [h1, ← hmul, sub_self]
  have hscal : γ * (1 + θ (m + 1) - ν (m + 1)) - η * ν (m + 1) =
      γ + γ * θ (m + 1) - γ * ν (m + 1) - η * ν (m + 1) := by ring
  rw [h.y_succ (m + 1), hy_sub, h.z_succ (m + 1), h.z_succ m, hscal]
  simp only [smul_sub, smul_add, smul_smul, sub_smul, add_smul]
  rw [mul_comm (ν (m + 1)) γ, mul_comm (ν (m + 1)) η, mul_comm (θ (m + 1)) γ]
  abel

/-- Explicit Markovian AEG iteration step starting from $x_0$ and $\xi_0 \in T(x_0)$ with a
single-valued resolvent or resolvent selection $J : H \to H$. -/
noncomputable def aegSeq (F J : H → H) (γ η : ℝ) (ηHat θ ν : ℕ → ℝ) (x₀ ξ₀ : H) :
    ℕ → H × H × H × H
  | 0 => (x₀, x₀, x₀, F x₀ + ξ₀)
  | k + 1 =>
    let cur := aegSeq F J γ η ηHat θ ν x₀ ξ₀ k
    let xk := cur.1
    let yk := cur.2.1
    let zk := cur.2.2.1
    let wk := cur.2.2.2
    let zNext := xk - γ • wk
    let yNext := zNext + θ k • (zNext - zk) + ν k • (yk - zNext)
    let xNext := J (yNext - η • F yNext + ηHat (k + 1) • wk)
    let wNext := η⁻¹ • (yNext - xNext + ηHat (k + 1) • wk) + F xNext - F yNext
    (xNext, yNext, zNext, wNext)

/-- Sequence of $x^k$ iterates from `Papers.arxiv_2302_04099.aegSeq`. -/
noncomputable def aegX (F J : H → H) (γ η : ℝ) (ηHat θ ν : ℕ → ℝ) (x₀ ξ₀ : H) (k : ℕ) : H :=
  (aegSeq F J γ η ηHat θ ν x₀ ξ₀ k).1

/-- Sequence of $y^k$ iterates from `Papers.arxiv_2302_04099.aegSeq`. -/
noncomputable def aegY (F J : H → H) (γ η : ℝ) (ηHat θ ν : ℕ → ℝ) (x₀ ξ₀ : H) (k : ℕ) : H :=
  (aegSeq F J γ η ηHat θ ν x₀ ξ₀ k).2.1

/-- Sequence of $z^k$ iterates from `Papers.arxiv_2302_04099.aegSeq`. -/
noncomputable def aegZ (F J : H → H) (γ η : ℝ) (ηHat θ ν : ℕ → ℝ) (x₀ ξ₀ : H) (k : ℕ) : H :=
  (aegSeq F J γ η ηHat θ ν x₀ ξ₀ k).2.2.1

/-- Sequence of $w^k$ residuals from `Papers.arxiv_2302_04099.aegSeq`. -/
noncomputable def aegW (F J : H → H) (γ η : ℝ) (ηHat θ ν : ℕ → ℝ) (x₀ ξ₀ : H) (k : ℕ) : H :=
  (aegSeq F J γ η ηHat θ ν x₀ ξ₀ k).2.2.2

/-- Definitional unfolding of `Papers.arxiv_2302_04099.aegSeq`. -/
theorem aegSeq_def (F J : H → H) (γ η : ℝ) (ηHat θ ν : ℕ → ℝ) (x₀ ξ₀ : H) :
    ∀ k : ℕ, aegSeq F J γ η ηHat θ ν x₀ ξ₀ k =
      match k with
      | 0 => (x₀, x₀, x₀, F x₀ + ξ₀)
      | m + 1 =>
        let cur := aegSeq F J γ η ηHat θ ν x₀ ξ₀ m
        let zNext := cur.1 - γ • cur.2.2.2
        let yNext := zNext + θ m • (zNext - cur.2.2.1) + ν m • (cur.2.1 - zNext)
        let xNext := J (yNext - η • F yNext + ηHat (m + 1) • cur.2.2.2)
        let wNext := η⁻¹ • (yNext - xNext + ηHat (m + 1) • cur.2.2.2) + F xNext - F yNext
        (xNext, yNext, zNext, wNext)
  | 0 => rfl
  | _ + 1 => rfl

/-- Initial value of `Papers.arxiv_2302_04099.aegX`. -/
@[simp, grind =] theorem aegX_zero (F J : H → H) (γ η : ℝ) (ηHat θ ν : ℕ → ℝ) (x₀ ξ₀ : H) :
    aegX F J γ η ηHat θ ν x₀ ξ₀ 0 = x₀ := by rfl

/-- Initial value of `Papers.arxiv_2302_04099.aegY`. -/
@[simp, grind =] theorem aegY_zero (F J : H → H) (γ η : ℝ) (ηHat θ ν : ℕ → ℝ) (x₀ ξ₀ : H) :
    aegY F J γ η ηHat θ ν x₀ ξ₀ 0 = x₀ := by rfl

/-- Initial value of `Papers.arxiv_2302_04099.aegZ`. -/
@[simp, grind =] theorem aegZ_zero (F J : H → H) (γ η : ℝ) (ηHat θ ν : ℕ → ℝ) (x₀ ξ₀ : H) :
    aegZ F J γ η ηHat θ ν x₀ ξ₀ 0 = x₀ := by rfl

/-- Initial value of `Papers.arxiv_2302_04099.aegW`. -/
@[simp, grind =] theorem aegW_zero (F J : H → H) (γ η : ℝ) (ηHat θ ν : ℕ → ℝ) (x₀ ξ₀ : H) :
    aegW F J γ η ηHat θ ν x₀ ξ₀ 0 = F x₀ + ξ₀ := by rfl

/-- Recurrence step for `Papers.arxiv_2302_04099.aegZ`. -/
@[simp, grind =] theorem aegZ_succ (F J : H → H) (γ η : ℝ) (ηHat θ ν : ℕ → ℝ)
    (x₀ ξ₀ : H) (k : ℕ) :
    aegZ F J γ η ηHat θ ν x₀ ξ₀ (k + 1) =
      aegX F J γ η ηHat θ ν x₀ ξ₀ k - γ • aegW F J γ η ηHat θ ν x₀ ξ₀ k := by rfl

/-- Recurrence step for `Papers.arxiv_2302_04099.aegY`. -/
@[simp, grind =] theorem aegY_succ (F J : H → H) (γ η : ℝ) (ηHat θ ν : ℕ → ℝ)
    (x₀ ξ₀ : H) (k : ℕ) :
    aegY F J γ η ηHat θ ν x₀ ξ₀ (k + 1) =
      aegZ F J γ η ηHat θ ν x₀ ξ₀ (k + 1) +
        θ k • (aegZ F J γ η ηHat θ ν x₀ ξ₀ (k + 1) - aegZ F J γ η ηHat θ ν x₀ ξ₀ k) +
        ν k • (aegY F J γ η ηHat θ ν x₀ ξ₀ k - aegZ F J γ η ηHat θ ν x₀ ξ₀ (k + 1)) := by rfl

/-- Recurrence step for `Papers.arxiv_2302_04099.aegX`. -/
@[simp, grind =] theorem aegX_succ (F J : H → H) (γ η : ℝ) (ηHat θ ν : ℕ → ℝ)
    (x₀ ξ₀ : H) (k : ℕ) :
    aegX F J γ η ηHat θ ν x₀ ξ₀ (k + 1) =
      J (aegY F J γ η ηHat θ ν x₀ ξ₀ (k + 1) -
        η • F (aegY F J γ η ηHat θ ν x₀ ξ₀ (k + 1)) +
        ηHat (k + 1) • aegW F J γ η ηHat θ ν x₀ ξ₀ k) := by rfl

/-- Recurrence step for `Papers.arxiv_2302_04099.aegW`. -/
@[simp, grind =] theorem aegW_succ (F J : H → H) (γ η : ℝ) (ηHat θ ν : ℕ → ℝ)
    (x₀ ξ₀ : H) (k : ℕ) :
    aegW F J γ η ηHat θ ν x₀ ξ₀ (k + 1) =
      η⁻¹ • (aegY F J γ η ηHat θ ν x₀ ξ₀ (k + 1) - aegX F J γ η ηHat θ ν x₀ ξ₀ (k + 1) +
          ηHat (k + 1) • aegW F J γ η ηHat θ ν x₀ ξ₀ k) +
        F (aegX F J γ η ηHat θ ν x₀ ξ₀ (k + 1)) -
        F (aegY F J γ η ηHat θ ν x₀ ξ₀ (k + 1)) := by rfl

/-- Any resolvent selection $J(u) \in J_{\eta T}(u)$ produces a genuine `IsAEGSeq` trajectory
via `aegSeq` whenever $\eta \ne 0$, $\hat{\eta}_0 \ne 0$, and $\xi_0 \in T(x_0)$. -/
theorem isAEGSeq_aegSeq {F J : H → H} {T : H → Set H} {γ η : ℝ} {ηHat θ ν : ℕ → ℝ}
    {x₀ ξ₀ : H} (hJ : ∀ u : H, J u ∈ setResolvent T η u) (hη : η ≠ 0) (hηHat0 : ηHat 0 ≠ 0)
    (hξ₀ : ξ₀ ∈ T x₀) :
    IsAEGSeq F T γ η ηHat θ ν
      (aegX F J γ η ηHat θ ν x₀ ξ₀) (aegY F J γ η ηHat θ ν x₀ ξ₀)
      (aegZ F J γ η ηHat θ ν x₀ ξ₀) (aegW F J γ η ηHat θ ν x₀ ξ₀)
      ((η / ηHat 0) • (F x₀ + ξ₀)) := by
  refine ⟨rfl, rfl, rfl, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ rfl, fun k ↦ rfl⟩
  · cases k with
    | zero =>
      refine mem_setResolvent_iff.mpr ⟨ξ₀, hξ₀, ?_⟩
      simp only [aegX_zero, aegY_zero, aegWPrev_zero, smul_smul, mul_div_cancel₀ _ hηHat0,
        smul_add]
      abel
    | succ k =>
      rw [aegX_succ, aegWPrev_succ]
      exact hJ _
  · cases k with
    | zero =>
      simp only [aegW_zero, aegY_zero, aegX_zero, aegWPrev_zero, sub_self, zero_add, smul_smul,
        mul_div_cancel₀ _ hηHat0, inv_smul_smul₀ hη, add_sub_cancel_right]
    | succ k =>
      rw [aegW_succ, aegWPrev_succ]

/-- When $J$ is a single-valued resolvent of $T$ at $\eta$, the initial iterate $x^0$ of `aegSeq`
also satisfies $x^0 = J(y^0 - \eta F(y^0) + \hat{\eta}_0 w^{-1})$. -/
theorem aegX_zero_eq_resolvent {F J : H → H} {T : H → Set H} {γ η : ℝ} {ηHat θ ν : ℕ → ℝ}
    {x₀ ξ₀ : H} (hJ : HasSingleValuedResolvent T η J) (hηHat0 : ηHat 0 ≠ 0)
    (hξ₀ : ξ₀ ∈ T x₀) :
    aegX F J γ η ηHat θ ν x₀ ξ₀ 0 =
      J (aegY F J γ η ηHat θ ν x₀ ξ₀ 0 - η • F (aegY F J γ η ηHat θ ν x₀ ξ₀ 0) +
        ηHat 0 • ((η / ηHat 0) • (F x₀ + ξ₀))) := by
  refine (hJ.eq_of_mem_setResolvent (mem_setResolvent_iff.mpr ⟨ξ₀, hξ₀, ?_⟩))
  simp only [aegX_zero, aegY_zero, smul_smul, mul_div_cancel₀ _ hηHat0, smul_add]
  abel

end Sequences

/-! ### AEG Lyapunov Potential and Lower-Bound Lemma -/

section Potential

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma norm_sub_smul_sq_real (u v : H) (c : ℝ) :
    ‖u - c • v‖ ^ 2 = ‖u‖ ^ 2 - 2 * c * ⟪v, u⟫_ℝ + c ^ 2 * ‖v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm u v]
  ring

/-- The AEG Lyapunov potential function
$\mathcal{P}_k := a_k \|w^{k-1}\|^2 + b_k \langle w^{k-1}, z^k - y^k \rangle +
\|z^k + t_k (y^k - z^k) - x^\star\|^2$. -/
noncomputable def aegPotential (a b t : ℕ → ℝ) (y z w : ℕ → H) (wPrev0 xStar : H) (k : ℕ) : ℝ :=
  a k * ‖aegWPrev w wPrev0 k‖ ^ 2 + b k * ⟪aegWPrev w wPrev0 k, z k - y k⟫_ℝ +
    ‖z k + t k • (y k - z k) - xStar‖ ^ 2

/-- Definitional unfolding of `Papers.arxiv_2302_04099.aegPotential`. -/
theorem aegPotential_def (a b t : ℕ → ℝ) (y z w : ℕ → H) (wPrev0 xStar : H) (k : ℕ) :
    aegPotential a b t y z w wPrev0 xStar k =
      a k * ‖aegWPrev w wPrev0 k‖ ^ 2 + b k * ⟪aegWPrev w wPrev0 k, z k - y k⟫_ℝ +
        ‖z k + t k • (y k - z k) - xStar‖ ^ 2 := by rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2302_04099.aegPotential`. -/
@[simp, grind =] theorem aegPotential_apply (a b t : ℕ → ℝ) (y z w : ℕ → H) (wPrev0 xStar : H)
    (k : ℕ) :
    aegPotential a b t y z w wPrev0 xStar k =
      a k * ‖aegWPrev w wPrev0 k‖ ^ 2 + b k * ⟪aegWPrev w wPrev0 k, z k - y k⟫_ℝ +
        ‖z k + t k • (y k - z k) - xStar‖ ^ 2 := by rfl

/-- Every residual $w^k$ in an AEG sequence with $\eta \ne 0$ satisfies
$w^k \in (F + T)(x^k)$. -/
theorem IsAEGSeq.w_mem {F : H → H} {T : H → Set H} {γ η : ℝ} {ηHat θ ν : ℕ → ℝ}
    {x y z w : ℕ → H} {wPrev0 : H}
    (h : IsAEGSeq F T γ η ηHat θ ν x y z w wPrev0) (hη : η ≠ 0) (k : ℕ) :
    w k ∈ opAdd (ofFun F) T (x k) := by
  have hmem := (mem_setResolvent_iff_mem hη).mp (h.x_mem_resolvent k)
  refine mem_opAdd_iff.mpr ⟨F (x k), mem_ofFun_iff.mpr rfl,
    η⁻¹ • ((y k - η • F (y k) + ηHat k • aegWPrev w wPrev0 k) - x k), hmem, ?_⟩
  rw [h.w_eq k]
  have hrew : (y k - η • F (y k) + ηHat k • aegWPrev w wPrev0 k) - x k =
      (y k - x k + ηHat k • aegWPrev w wPrev0 k) - η • F (y k) := by abel
  rw [hrew, smul_sub, inv_smul_smul₀ hη]
  abel

/-- Explicit selection form of `IsAEGSeq.w_mem`: for $\eta \ne 0$, there exists
$\xi^k \in T(x^k)$ with $w^k = F(x^k) + \xi^k$. -/
theorem IsAEGSeq.exists_mem_T_w_eq {F : H → H} {T : H → Set H} {γ η : ℝ} {ηHat θ ν : ℕ → ℝ}
    {x y z w : ℕ → H} {wPrev0 : H}
    (h : IsAEGSeq F T γ η ηHat θ ν x y z w wPrev0) (hη : η ≠ 0) (k : ℕ) :
    ∃ ξ ∈ T (x k), w k = F (x k) + ξ := by
  rcases mem_opAdd_iff.mp (h.w_mem hη k) with ⟨_, hFx, ξ, hξ, heq⟩
  rw [mem_ofFun_iff] at hFx
  exact ⟨ξ, hξ, by rw [← heq, hFx]⟩

/-- Forward-backward residual bound $\|\mathcal{G}_\eta(x^k)\| \le \|w^k\|$ when $J_{\eta T}$ is
single-valued and nonexpansive ($\eta > 0$). -/
theorem IsAEGSeq.norm_fbResidual_le {F J : H → H} {T : H → Set H} {γ η : ℝ} {ηHat θ ν : ℕ → ℝ}
    {x y z w : ℕ → H} {wPrev0 : H}
    (h : IsAEGSeq F T γ η ηHat θ ν x y z w wPrev0) (hη : 0 < η)
    (hJ : HasSingleValuedResolvent T η J) (hJ_lip : LipschitzWith 1 J) (k : ℕ) :
    ‖fbResidual F J η (x k)‖ ≤ ‖w k‖ :=
  norm_fbResidual_le_norm_of_mem hη hJ hJ_lip (h.w_mem hη.ne' k)

/-- Lower bound on the Lyapunov potential $\mathcal{P}_k$ at step $k \ge 1$ under
$\rho$-co-hypomonotonicity of $F + T$. -/
theorem IsAEGSeq.potential_lower_bound {F : H → H} {T : H → Set H} {γ η ρ : ℝ}
    {ηHat θ ν a b t : ℕ → ℝ} {x y z w : ℕ → H} {wPrev0 xStar : H}
    (h : IsAEGSeq F T γ η ηHat θ ν x y z w wPrev0) (hη : η ≠ 0)
    (hCohypo : IsSetCohypomonotone ρ (opAdd (ofFun F) T))
    (hxStar : xStar ∈ zeroSet (opAdd (ofFun F) T))
    {k : ℕ} (ht : 0 < t k) (hb : 0 ≤ b k) (hk : 1 ≤ k) :
    ‖z k + t k • (y k - z k) - (b k / (2 * t k)) • w (k - 1) - xStar‖ ^ 2 +
        (a k - b k ^ 2 / (4 * t k ^ 2) - (γ + ρ) * b k / t k) * ‖w (k - 1)‖ ^ 2 ≤
      aegPotential a b t y z w wPrev0 xStar k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel]
  set tk := t (m + 1)
  set bk := b (m + 1)
  set ak := a (m + 1)
  let u : H := z (m + 1) + tk • (y (m + 1) - z (m + 1)) - xStar
  have ht_ne : tk ≠ 0 := ht.ne'
  have hwm : -ρ * ‖w m‖ ^ 2 ≤ ⟪w m, x m - xStar⟫_ℝ :=
    hCohypo.isWeakMintyAt hxStar (h.w_mem hη m)
  have hmul_wm : -(ρ * bk / tk) * ‖w m‖ ^ 2 ≤ (bk / tk) * ⟪w m, x m - xStar⟫_ℝ := by
    have hcoeff_nn : 0 ≤ bk / tk := div_nonneg hb ht.le
    calc -(ρ * bk / tk) * ‖w m‖ ^ 2 = (bk / tk) * (-ρ * ‖w m‖ ^ 2) := by ring
      _ ≤ (bk / tk) * ⟪w m, x m - xStar⟫_ℝ := mul_le_mul_of_nonneg_left hwm hcoeff_nn
  have hu_diff : (x m - xStar) - u = γ • w m + tk • (z (m + 1) - y (m + 1)) := by
    dsimp only [u]
    rw [h.z_succ m]
    simp only [smul_sub]
    abel
  have hnorm_u : ‖u - (bk / (2 * tk)) • w m‖ ^ 2 =
      ‖u‖ ^ 2 - (bk / tk) * ⟪w m, u⟫_ℝ + (bk ^ 2 / (4 * tk ^ 2)) * ‖w m‖ ^ 2 := by
    rw [norm_sub_smul_sq_real]
    field_simp [ht_ne]
    ring
  have hinner_diff : (bk / tk) * ⟪w m, (x m - xStar) - u⟫_ℝ =
      (γ * bk / tk) * ‖w m‖ ^ 2 + bk * ⟪w m, z (m + 1) - y (m + 1)⟫_ℝ := by
    rw [hu_diff, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    field_simp [ht_ne]
  have hid : aegPotential a b t y z w wPrev0 xStar (m + 1) =
      ‖z (m + 1) + tk • (y (m + 1) - z (m + 1)) - (bk / (2 * tk)) • w m - xStar‖ ^ 2 +
        (ak - bk ^ 2 / (4 * tk ^ 2) - γ * bk / tk) * ‖w m‖ ^ 2 +
        (bk / tk) * ⟪w m, x m - xStar⟫_ℝ := by
    rw [aegPotential_apply, aegWPrev_succ]
    have hrew : z (m + 1) + tk • (y (m + 1) - z (m + 1)) - (bk / (2 * tk)) • w m - xStar =
        u - (bk / (2 * tk)) • w m := by
      dsimp only [u]; abel
    rw [hrew, hnorm_u]
    have hin : (bk / tk) * ⟪w m, x m - xStar⟫_ℝ - (bk / tk) * ⟪w m, u⟫_ℝ =
        (bk / tk) * ⟪w m, (x m - xStar) - u⟫_ℝ := by
      rw [← mul_sub, ← inner_sub_right]
    linarith [hinner_diff, hin]
  rw [hid]
  have hlin : (ak - bk ^ 2 / (4 * tk ^ 2) - (γ + ρ) * bk / tk) * ‖w m‖ ^ 2 =
      (ak - bk ^ 2 / (4 * tk ^ 2) - γ * bk / tk) * ‖w m‖ ^ 2 + -(ρ * bk / tk) * ‖w m‖ ^ 2 := by
    ring
  linarith

/-- Forward-backward residual lower bound on the Lyapunov potential $\mathcal{P}_k$ at step
$k \ge 1$ when $J_{\eta T}$ is single-valued and nonexpansive ($\eta > 0$). -/
theorem IsAEGSeq.potential_lower_bound_fbResidual {F J : H → H} {T : H → Set H} {γ η ρ : ℝ}
    {ηHat θ ν a b t : ℕ → ℝ} {x y z w : ℕ → H} {wPrev0 xStar : H}
    (h : IsAEGSeq F T γ η ηHat θ ν x y z w wPrev0) (hη : 0 < η)
    (hJ : HasSingleValuedResolvent T η J) (hJ_lip : LipschitzWith 1 J)
    (hCohypo : IsSetCohypomonotone ρ (opAdd (ofFun F) T))
    (hxStar : xStar ∈ zeroSet (opAdd (ofFun F) T))
    {k : ℕ} (ht : 0 < t k) (hb : 0 ≤ b k)
    (hcoeff : 0 ≤ a k - b k ^ 2 / (4 * t k ^ 2) - (γ + ρ) * b k / t k) (hk : 1 ≤ k) :
    (a k - b k ^ 2 / (4 * t k ^ 2) - (γ + ρ) * b k / t k) *
        ‖fbResidual F J η (x (k - 1))‖ ^ 2 ≤
      aegPotential a b t y z w wPrev0 xStar k := by
  have hpot := h.potential_lower_bound (a := a) (b := b) (t := t)
    hη.ne' hCohypo hxStar ht hb hk
  have hfb := h.norm_fbResidual_le hη hJ hJ_lip (k - 1)
  have hfb_sq : ‖fbResidual F J η (x (k - 1))‖ ^ 2 ≤ ‖w (k - 1)‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hfb
  have hmul := mul_le_mul_of_nonneg_left hfb_sq hcoeff
  linarith [sq_nonneg ‖z k + t k • (y k - z k) - (b k / (2 * t k)) • w (k - 1) - xStar‖]

end Potential

/-! ### Convergence Analysis of AEG (Theorem 3.1) -/

section Convergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private noncomputable def aegLyapB (γ : ℝ) (k : ℕ) : ℝ :=
  γ * ((k : ℝ) + 1) * ((k : ℝ) + 2)

private noncomputable def aegLyapA (γ ρ : ℝ) (k : ℕ) : ℝ :=
  γ * ((k : ℝ) + 1) * (γ * (k : ℝ) + 3 * γ + 2 * ρ) / 2

private lemma aegLyapB_nonneg {γ : ℝ} (hγ : 0 ≤ γ) (k : ℕ) : 0 ≤ aegLyapB γ k := by
  dsimp only [aegLyapB]; positivity

private lemma aegLyapB_pos {γ : ℝ} (hγ : 0 < γ) (k : ℕ) : 0 < aegLyapB γ k := by
  dsimp only [aegLyapB]; positivity

private lemma aegPotential_zero_eq {F : H → H} {T : H → Set H} {γ ρ : ℝ}
    {x y z w : ℕ → H} {wPrev0 : H} (xStar : H)
    (h : IsAEGSeq F T γ (aegEta γ ρ) (aegEtaHat (aegEta γ ρ)) aegTheta aegNu x y z w wPrev0)
    (hη : aegEta γ ρ ≠ 0) :
    aegPotential (aegLyapA γ ρ) (aegLyapB γ) aegT y z w wPrev0 xStar 0 =
      ‖x 0 - xStar‖ ^ 2 + 2 * γ * (3 * γ + 2 * ρ) * ‖w 0‖ ^ 2 := by
  rw [aegPotential_apply, aegWPrev_zero, h.y_zero, h.z_zero, h.wPrev_zero,
    div_aegEtaHat_zero hη, sub_self, inner_zero_right, mul_zero, smul_zero, add_zero, add_zero,
    norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  dsimp only [aegLyapA]
  simp only [Nat.cast_zero, zero_add, mul_zero]
  ring

private lemma quad_step_diff_expand (wm wk wHat : H) (η ηHat : ℝ) :
    ‖ηHat • wm - η • wHat‖ ^ 2 - η ^ 2 * ‖wHat - wk‖ ^ 2 =
      ηHat ^ 2 * ‖wm‖ ^ 2 - 2 * η * ηHat * ⟪wm, wHat⟫_ℝ - η ^ 2 * ‖wk‖ ^ 2 +
        2 * η ^ 2 * ⟪wk, wHat⟫_ℝ := by
  have h1 : ‖ηHat • wm - η • wHat‖ ^ 2 =
      ηHat ^ 2 * ‖wm‖ ^ 2 - 2 * η * ηHat * ⟪wm, wHat⟫_ℝ + η ^ 2 * ‖wHat‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm wHat wm]
    ring
  have h2 : ‖wHat - wk‖ ^ 2 = ‖wHat‖ ^ 2 - 2 * ⟪wk, wHat⟫_ℝ + ‖wk‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm wHat wk]
    ring
  rw [h1, h2]
  ring

private lemma aegPotential_succ_le_step {F : H → H} {T : H → Set H} {γ ρ : ℝ} {L : ℝ≥0}
    {x y z w : ℕ → H} {wPrev0 : H} (xStar : H)
    (hF : LipschitzWith L F)
    (hCohypo : IsSetCohypomonotone ρ (opAdd (ofFun F) T))
    (hγ : 0 < γ) (hη : 0 < γ + 2 * ρ) (hstep : (L : ℝ) * (2 * ρ + γ) ≤ 1)
    (h : IsAEGSeq F T γ (aegEta γ ρ) (aegEtaHat (aegEta γ ρ)) aegTheta aegNu x y z w wPrev0)
    (k : ℕ) :
    aegPotential (aegLyapA γ ρ) (aegLyapB γ) aegT y z w wPrev0 xStar (k + 1) ≤
      aegPotential (aegLyapA γ ρ) (aegLyapB γ) aegT y z w wPrev0 xStar k := by
  set η : ℝ := aegEta γ ρ
  have hη_pos : 0 < η := hη
  have hη_ne : η ≠ 0 := hη_pos.ne'
  set t0 : ℝ := aegT k
  set t1 : ℝ := aegT (k + 1)
  set θ : ℝ := aegTheta k
  set ν : ℝ := aegNu k
  set ηHat : ℝ := aegEtaHat η k
  set b0 : ℝ := aegLyapB γ k
  set b1 : ℝ := aegLyapB γ (k + 1)
  set a0 : ℝ := aegLyapA γ ρ k
  set a1 : ℝ := aegLyapA γ ρ (k + 1)
  set wm : H := aegWPrev w wPrev0 k
  set wk : H := w k
  set wHat : H := wk + F (y k) - F (x k)
  have ht1_ne : t1 ≠ 0 := aegT_ne_zero (k + 1)
  have ht0_sub_pos : 0 < t0 - 1 := aegT_sub_one_pos k
  have hb0_pos : 0 < b0 := aegLyapB_pos hγ k
  -- Step 1: exact invariance of the anchor vector `z k + t k • (y k - z k) - xStar`.
  have hvec_inv : z (k + 1) + t1 • (y (k + 1) - z (k + 1)) - xStar =
      z k + t0 • (y k - z k) - xStar := by
    have hy_diff : y (k + 1) - z (k + 1) = θ • (z (k + 1) - z k) + ν • (y k - z (k + 1)) := by
      rw [h.y_succ k]; abel
    have hmul_θ : t1 * θ = t0 - 1 := by
      dsimp only [t1, t0, θ]; rw [aegTheta_apply]; exact mul_div_cancel₀ _ ht1_ne
    have hmul_ν : t1 * ν = t0 := by
      dsimp only [t1, t0, ν]; rw [aegNu_apply]; exact mul_div_cancel₀ _ ht1_ne
    rw [hy_diff, smul_add, smul_smul, smul_smul, hmul_θ, hmul_ν, sub_smul, one_smul, smul_sub,
      smul_sub, smul_sub]
    abel
  -- Step 2: reduce `P_k - P_{k+1}` via `b1 * θ = b0` and `hvec_inv`.
  have hb_rel : b1 * θ = b0 := by
    dsimp only [b1, b0, θ, aegLyapB]
    rw [aegTheta_apply, aegT_apply, aegT_apply]
    simp only [Nat.cast_add, Nat.cast_one]
    have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
    have hk3 : (k : ℝ) + 3 ≠ 0 := by positivity
    field_simp [hk2, hk3]
    ring
  have hP_diff : aegPotential (aegLyapA γ ρ) (aegLyapB γ) aegT y z w wPrev0 xStar k -
      aegPotential (aegLyapA γ ρ) (aegLyapB γ) aegT y z w wPrev0 xStar (k + 1) =
      a0 * ‖wm‖ ^ 2 - a1 * ‖wk‖ ^ 2 + b0 * ⟪wk - wm, z (k + 1) - z k⟫_ℝ +
        b1 * ⟪ν • wk - θ • wm, y k - z (k + 1)⟫_ℝ := by
    rw [aegPotential_apply, aegPotential_apply, aegWPrev_succ, hvec_inv]
    have hzy : z (k + 1) - y (k + 1) = -(θ • (z (k + 1) - z k)) - ν • (y k - z (k + 1)) := by
      rw [h.y_succ k]; abel
    have hzy_k : z k - y k = -(z (k + 1) - z k) - (y k - z (k + 1)) := by abel
    have hin_k : ⟪wm, z k - y k⟫_ℝ = -⟪wm, z (k + 1) - z k⟫_ℝ - ⟪wm, y k - z (k + 1)⟫_ℝ := by
      rw [hzy_k, inner_sub_right, inner_neg_right]
    have hin_succ : ⟪wk, z (k + 1) - y (k + 1)⟫_ℝ =
        -(θ * ⟪wk, z (k + 1) - z k⟫_ℝ) - ν * ⟪wk, y k - z (k + 1)⟫_ℝ := by
      rw [hzy, inner_sub_right, inner_neg_right, real_inner_smul_right, real_inner_smul_right]
    have hrew1 : b0 * (-⟪wm, z (k + 1) - z k⟫_ℝ - ⟪wm, y k - z (k + 1)⟫_ℝ) =
        -b0 * ⟪wm, z (k + 1) - z k⟫_ℝ - (b1 * θ) * ⟪wm, y k - z (k + 1)⟫_ℝ := by
      rw [hb_rel]; ring
    have hrew2 : b1 * (-(θ * ⟪wk, z (k + 1) - z k⟫_ℝ) - ν * ⟪wk, y k - z (k + 1)⟫_ℝ) =
        -b0 * ⟪wk, z (k + 1) - z k⟫_ℝ - (b1 * ν) * ⟪wk, y k - z (k + 1)⟫_ℝ := by
      calc b1 * (-(θ * ⟪wk, z (k + 1) - z k⟫_ℝ) - ν * ⟪wk, y k - z (k + 1)⟫_ℝ)
          = -(b1 * θ) * ⟪wk, z (k + 1) - z k⟫_ℝ - (b1 * ν) * ⟪wk, y k - z (k + 1)⟫_ℝ := by ring
        _ = -b0 * ⟪wk, z (k + 1) - z k⟫_ℝ - (b1 * ν) * ⟪wk, y k - z (k + 1)⟫_ℝ := by rw [hb_rel]
    rw [hin_k, hin_succ, hrew1, hrew2, inner_sub_left, inner_sub_left, real_inner_smul_left,
      real_inner_smul_left]
    ring
  -- Step 3: co-hypomonotonicity / `k = 0` bound on `⟪wk - wm, z (k + 1) - z k⟫`.
  have hcohypo_step : -(γ + ρ) * ‖wk - wm‖ ^ 2 ≤ ⟪wk - wm, z (k + 1) - z k⟫_ℝ := by
    cases k with
    | zero =>
      have hwm0 : wm = (2 : ℝ) • wk := by
        dsimp only [wm, wk]
        rw [aegWPrev_zero, h.wPrev_zero, div_aegEtaHat_zero hη_ne]
      have hzd : z 1 - z 0 = (-γ) • wk := by
        dsimp only [wk]
        rw [h.z_succ 0, h.z_zero, neg_smul]; abel
      have hwd : wk - wm = -wk := by rw [hwm0, two_smul]; abel
      rw [hwd, hzd, inner_neg_left, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_neg]
      simp only [neg_mul, neg_neg]
      have h2γρ : -(γ + ρ) ≤ γ := by linarith
      linarith [mul_le_mul_of_nonneg_right h2γρ (sq_nonneg ‖wk‖)]
    | succ m =>
      have hzd : z (m + 2) - z (m + 1) = (x (m + 1) - x m) - γ • (wk - wm) := by
        dsimp only [wk, wm]
        rw [aegWPrev_succ, h.z_succ (m + 1), h.z_succ m, smul_sub]
        abel
      have hcm : -ρ * ‖wk - wm‖ ^ 2 ≤ ⟪wk - wm, x (m + 1) - x m⟫_ℝ := by
        dsimp only [wk, wm]
        rw [aegWPrev_succ]
        exact hCohypo (h.w_mem hη_ne (m + 1)) (h.w_mem hη_ne m)
      rw [hzd, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      linarith
  have hcohypo_mul : -b0 * (γ + ρ) * (‖wk‖ ^ 2 - 2 * ⟪wm, wk⟫_ℝ + ‖wm‖ ^ 2) ≤
      b0 * ⟪wk - wm, z (k + 1) - z k⟫_ℝ := by
    have hnorm_sub : ‖wk - wm‖ ^ 2 = ‖wk‖ ^ 2 - 2 * ⟪wm, wk⟫_ℝ + ‖wm‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm wm wk]
      ring
    have hmul := mul_le_mul_of_nonneg_left hcohypo_step hb0_pos.le
    rw [hnorm_sub] at hmul
    linarith
  -- Step 4: express `x k - y k` and `y k - z (k + 1)` in terms of `wm, wk, wHat`.
  have hxmy : x k - y k = ηHat • wm - η • wHat := by
    have hwk_eq := h.w_eq k
    have hmul : η • wHat = y k - x k + ηHat • wm := by
      dsimp only [wHat, wk, ηHat, wm]
      have h1 : w k + F (y k) - F (x k) = η⁻¹ • (y k - x k + aegEtaHat η k • aegWPrev w wPrev0 k) :=
        by rw [hwk_eq]; abel
      rw [h1, smul_inv_smul₀ hη_ne]
    apply eq_of_sub_eq_zero
    have hdiff : (x k - y k) - (ηHat • wm - η • wHat) = η • wHat - (y k - x k + ηHat • wm) := by
      abel
    rw [hdiff, hmul, sub_self]
  have hyz1 : y k - z (k + 1) = γ • wk + η • wHat - ηHat • wm := by
    rw [h.z_succ k]
    calc y k - (x k - γ • wk) = γ • wk - (x k - y k) := by abel
      _ = γ • wk + η • wHat - ηHat • wm := by rw [hxmy]; abel
  -- Step 5: exact inner-product polynomial identity!
  have hinner_id :
      a0 * ‖wm‖ ^ 2 - a1 * ‖wk‖ ^ 2 - b0 * (γ + ρ) * (‖wk‖ ^ 2 - 2 * ⟪wm, wk⟫_ℝ + ‖wm‖ ^ 2) +
          b1 * ⟪ν • wk - θ • wm, y k - z (k + 1)⟫_ℝ =
        (b0 * t0 / (2 * η * (t0 - 1))) * (‖x k - y k‖ ^ 2 - η ^ 2 * ‖F (y k) - F (x k)‖ ^ 2) := by
    have hLHS_exp :
        ⟪ν • wk - θ • wm, y k - z (k + 1)⟫_ℝ =
          ν * γ * ‖wk‖ ^ 2 + θ * ηHat * ‖wm‖ ^ 2 + ν * η * ⟪wk, wHat⟫_ℝ -
            η * θ * ⟪wm, wHat⟫_ℝ - (ν * ηHat + γ * θ) * ⟪wm, wk⟫_ℝ := by
      rw [hyz1, inner_sub_left, inner_sub_right, inner_sub_right, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
        real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm wk wm]
      ring
    have hRHS_exp :
        ‖x k - y k‖ ^ 2 - η ^ 2 * ‖F (y k) - F (x k)‖ ^ 2 =
          ηHat ^ 2 * ‖wm‖ ^ 2 - 2 * η * ηHat * ⟪wm, wHat⟫_ℝ - η ^ 2 * ‖wk‖ ^ 2 +
            2 * η ^ 2 * ⟪wk, wHat⟫_ℝ := by
      have hFyFx : F (y k) - F (x k) = wHat - wk := by dsimp only [wHat]; abel
      rw [hxmy, hFyFx, quad_step_diff_expand]
    rw [hLHS_exp, hRHS_exp]
    dsimp only [a0, a1, b0, b1, θ, ν, ηHat, t0, t1, η, aegLyapA, aegLyapB]
    rw [aegTheta_apply, aegNu_apply, aegEtaHat_apply, aegEta_apply, aegT_apply, aegT_apply]
    simp only [Nat.cast_add, Nat.cast_one]
    have hsub : (k : ℝ) + 2 - 1 = (k : ℝ) + 1 := by ring
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
    have hk3 : (k : ℝ) + 3 ≠ 0 := by positivity
    rw [hsub]
    field_simp [hk1, hk2, hk3, hη_ne]
    ring
  -- Step 6: conclude nonnegativity from Lipschitz continuity of `F` and `L * η ≤ 1`.
  have hlip : ‖F (y k) - F (x k)‖ ^ 2 ≤ (L : ℝ) ^ 2 * ‖x k - y k‖ ^ 2 := by
    have hd : ‖F (y k) - F (x k)‖ ≤ (L : ℝ) * ‖x k - y k‖ := by
      simpa [dist_eq_norm, norm_sub_rev] using hF.dist_le_mul (y k) (x k)
    calc ‖F (y k) - F (x k)‖ ^ 2 ≤ ((L : ℝ) * ‖x k - y k‖) ^ 2 :=
          (sq_le_sq₀ (norm_nonneg _) (mul_nonneg L.2 (norm_nonneg _))).mpr hd
      _ = (L : ℝ) ^ 2 * ‖x k - y k‖ ^ 2 := by ring
  have hstep_sq : (L : ℝ) ^ 2 * η ^ 2 ≤ 1 := by
    have hLη : (L : ℝ) * η ≤ 1 := by simpa [η, aegEta_apply, add_comm] using hstep
    have hLη_nn : 0 ≤ (L : ℝ) * η := mul_nonneg L.2 hη_pos.le
    have := (sq_le_sq₀ hLη_nn zero_le_one).mpr hLη
    linarith [show ((L : ℝ) * η) ^ 2 = (L : ℝ) ^ 2 * η ^ 2 by ring]
  have hquad_nn : 0 ≤ ‖x k - y k‖ ^ 2 - η ^ 2 * ‖F (y k) - F (x k)‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hlip (sq_nonneg η)
    have hmul2 := mul_le_mul_of_nonneg_right hstep_sq (sq_nonneg ‖x k - y k‖)
    nlinarith
  have hpref_nn : 0 ≤ b0 * t0 / (2 * η * (t0 - 1)) :=
    div_nonneg (mul_nonneg hb0_pos.le (aegT_pos k).le)
      (mul_nonneg (mul_nonneg zero_le_two hη_pos.le) ht0_sub_pos.le)
  have hRHS_nn : 0 ≤ (b0 * t0 / (2 * η * (t0 - 1))) *
      (‖x k - y k‖ ^ 2 - η ^ 2 * ‖F (y k) - F (x k)‖ ^ 2) :=
    mul_nonneg hpref_nn hquad_nn
  linarith [hP_diff, hcohypo_mul, hinner_id, hRHS_nn]

/-- **Main convergence theorem for AEG**: if $F + T$ is $\rho$-co-hypomonotone, $F$ is
$L$-Lipschitz, $x^\star \in \mathrm{zer}(F + T)$, $\gamma > 0$, $\gamma + 2\rho > 0$, and
$L(2\rho + \gamma) \le 1$, then every AEG sequence with parameters `\eqref{eq:AcEG_para_choice}`
satisfies $w^k \in F(x^k) + T(x^k)$ and the $\mathcal{O}(1/k^2)$ squared-residual rate. -/
theorem aeg_convergence {F : H → H} {T : H → Set H} {L : ℝ≥0} {ρ γ : ℝ} {xStar : H}
    {x y z w : ℕ → H} {wPrev0 : H}
    (hF : LipschitzWith L F) (hCohypo : IsSetCohypomonotone ρ (opAdd (ofFun F) T))
    (hxStar : xStar ∈ zeroSet (opAdd (ofFun F) T))
    (hγ : 0 < γ) (hη : 0 < γ + 2 * ρ) (hstep : (L : ℝ) * (2 * ρ + γ) ≤ 1)
    (hseq : IsAEGSeq F T γ (aegEta γ ρ) (aegEtaHat (aegEta γ ρ)) aegTheta aegNu x y z w wPrev0) :
    ∀ k : ℕ, (∃ ξ ∈ T (x k), w k = F (x k) + ξ) ∧
      ‖w k‖ ^ 2 ≤
        (4 * ‖x 0 - xStar‖ ^ 2 + 8 * γ * (3 * γ + 2 * ρ) * ‖w 0‖ ^ 2) /
          (γ ^ 2 * ((k : ℝ) + 2) ^ 2) := by
  intro k
  refine ⟨hseq.exists_mem_T_w_eq hη.ne' k, ?_⟩
  have hmono : ∀ n : ℕ,
      aegPotential (aegLyapA γ ρ) (aegLyapB γ) aegT y z w wPrev0 xStar n ≤
        aegPotential (aegLyapA γ ρ) (aegLyapB γ) aegT y z w wPrev0 xStar 0 := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ m ih =>
      exact (aegPotential_succ_le_step xStar hF hCohypo hγ hη hstep hseq m).trans ih
  have hP0 := aegPotential_zero_eq xStar hseq hη.ne'
  have hlow := hseq.potential_lower_bound (a := aegLyapA γ ρ) (b := aegLyapB γ) (t := aegT)
    (xStar := xStar) hη.ne' hCohypo hxStar (aegT_pos (k + 1))
    (aegLyapB_nonneg hγ.le (k + 1)) (Nat.le_add_left 1 k)
  simp only [Nat.add_sub_cancel] at hlow
  have hcoeff : aegLyapA γ ρ (k + 1) - aegLyapB γ (k + 1) ^ 2 / (4 * aegT (k + 1) ^ 2) -
      (γ + ρ) * aegLyapB γ (k + 1) / aegT (k + 1) =
      γ ^ 2 * ((k : ℝ) + 2) ^ 2 / 4 := by
    dsimp only [aegLyapA, aegLyapB]
    rw [aegT_apply]
    simp only [Nat.cast_add, Nat.cast_one]
    have hk3 : (k : ℝ) + 3 ≠ 0 := by positivity
    field_simp [hk3]
    ring
  rw [hcoeff] at hlow
  have hP_le : (γ ^ 2 * ((k : ℝ) + 2) ^ 2 / 4) * ‖w k‖ ^ 2 ≤
      ‖x 0 - xStar‖ ^ 2 + 2 * γ * (3 * γ + 2 * ρ) * ‖w 0‖ ^ 2 := by
    have hsq_nn : 0 ≤ ‖z (k + 1) + aegT (k + 1) • (y (k + 1) - z (k + 1)) -
        (aegLyapB γ (k + 1) / (2 * aegT (k + 1))) • w k - xStar‖ ^ 2 := sq_nonneg _
    linarith [hlow, hmono (k + 1), hP0]
  have hden_pos : 0 < γ ^ 2 * ((k : ℝ) + 2) ^ 2 := by positivity
  rw [le_div_iff₀ hden_pos]
  linarith

/-- Specialization of `Papers.arxiv_2302_04099.aeg_convergence` for $\rho \ge 0$, where
$\gamma > 0$ automatically guarantees $\gamma + 2\rho > 0$. -/
theorem aeg_convergence_of_nonneg_rho {F : H → H} {T : H → Set H} {L : ℝ≥0} {ρ γ : ℝ}
    {xStar : H} {x y z w : ℕ → H} {wPrev0 : H}
    (hF : LipschitzWith L F) (hCohypo : IsSetCohypomonotone ρ (opAdd (ofFun F) T))
    (hxStar : xStar ∈ zeroSet (opAdd (ofFun F) T))
    (hρ : 0 ≤ ρ) (hγ : 0 < γ) (hstep : (L : ℝ) * (2 * ρ + γ) ≤ 1)
    (hseq : IsAEGSeq F T γ (aegEta γ ρ) (aegEtaHat (aegEta γ ρ)) aegTheta aegNu x y z w wPrev0) :
    ∀ k : ℕ, (∃ ξ ∈ T (x k), w k = F (x k) + ξ) ∧
      ‖w k‖ ^ 2 ≤
        (4 * ‖x 0 - xStar‖ ^ 2 + 8 * γ * (3 * γ + 2 * ρ) * ‖w 0‖ ^ 2) /
          (γ ^ 2 * ((k : ℝ) + 2) ^ 2) :=
  aeg_convergence hF hCohypo hxStar hγ (by linarith) hstep hseq

/-- Explicit-sequence convergence rate for `Papers.arxiv_2302_04099.aegSeq` starting from
$(x_0, \xi_0)$ with $\xi_0 \in T(x_0)$ and any resolvent selection $J(u) \in J_{\eta T}(u)$. -/
theorem aeg_convergence_aegSeq {F J : H → H} {T : H → Set H} {L : ℝ≥0} {ρ γ : ℝ}
    {xStar x₀ ξ₀ : H}
    (hF : LipschitzWith L F) (hCohypo : IsSetCohypomonotone ρ (opAdd (ofFun F) T))
    (hxStar : xStar ∈ zeroSet (opAdd (ofFun F) T)) (hξ₀ : ξ₀ ∈ T x₀)
    (hγ : 0 < γ) (hη : 0 < γ + 2 * ρ) (hstep : (L : ℝ) * (2 * ρ + γ) ≤ 1)
    (hJ : ∀ u : H, J u ∈ setResolvent T (aegEta γ ρ) u) :
    ∀ k : ℕ, ∃ ξ ∈ T (aegX F J γ (aegEta γ ρ) (aegEtaHat (aegEta γ ρ)) aegTheta aegNu x₀ ξ₀ k),
      ‖F (aegX F J γ (aegEta γ ρ) (aegEtaHat (aegEta γ ρ)) aegTheta aegNu x₀ ξ₀ k) + ξ‖ ^ 2 ≤
        (4 * ‖x₀ - xStar‖ ^ 2 + 8 * γ * (3 * γ + 2 * ρ) * ‖F x₀ + ξ₀‖ ^ 2) /
          (γ ^ 2 * ((k : ℝ) + 2) ^ 2) := by
  have hseq := isAEGSeq_aegSeq (F := F) (J := J) (T := T) (γ := γ) (η := aegEta γ ρ)
    (ηHat := aegEtaHat (aegEta γ ρ)) (θ := aegTheta) (ν := aegNu) (x₀ := x₀) (ξ₀ := ξ₀)
    hJ hη.ne' (aegEtaHat_ne_zero hη.ne' 0) hξ₀
  have hconv := aeg_convergence hF hCohypo hxStar hγ hη hstep hseq
  intro k
  obtain ⟨ξ, hξ, hw⟩ := (hconv k).1
  refine ⟨ξ, hξ, ?_⟩
  rw [← hw]
  simpa [aegX_zero, aegW_zero] using (hconv k).2

/-- Forward-backward residual convergence rate for AEG when $J_{\eta T}$ is single-valued and
nonexpansive. -/
theorem aeg_convergence_fbResidual {F J : H → H} {T : H → Set H} {L : ℝ≥0} {ρ γ : ℝ}
    {xStar : H} {x y z w : ℕ → H} {wPrev0 : H}
    (hF : LipschitzWith L F) (hCohypo : IsSetCohypomonotone ρ (opAdd (ofFun F) T))
    (hxStar : xStar ∈ zeroSet (opAdd (ofFun F) T))
    (hγ : 0 < γ) (hη : 0 < γ + 2 * ρ) (hstep : (L : ℝ) * (2 * ρ + γ) ≤ 1)
    (hJ : HasSingleValuedResolvent T (aegEta γ ρ) J) (hJ_lip : LipschitzWith 1 J)
    (hseq : IsAEGSeq F T γ (aegEta γ ρ) (aegEtaHat (aegEta γ ρ)) aegTheta aegNu x y z w wPrev0) :
    ∀ k : ℕ, ‖fbResidual F J (aegEta γ ρ) (x k)‖ ^ 2 ≤
      (4 * ‖x 0 - xStar‖ ^ 2 + 8 * γ * (3 * γ + 2 * ρ) * ‖w 0‖ ^ 2) /
        (γ ^ 2 * ((k : ℝ) + 2) ^ 2) := by
  intro k
  have hfb := hseq.norm_fbResidual_le hη hJ hJ_lip k
  have hfb_sq : ‖fbResidual F J (aegEta γ ρ) (x k)‖ ^ 2 ≤ ‖w k‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hfb
  exact hfb_sq.trans (aeg_convergence hF hCohypo hxStar hγ hη hstep hseq k).2

/-- Specialization of `Papers.arxiv_2302_04099.aeg_convergence_fbResidual` for $\rho \ge 0$. -/
theorem aeg_convergence_fbResidual_of_nonneg_rho {F J : H → H} {T : H → Set H} {L : ℝ≥0}
    {ρ γ : ℝ} {xStar : H} {x y z w : ℕ → H} {wPrev0 : H}
    (hF : LipschitzWith L F) (hCohypo : IsSetCohypomonotone ρ (opAdd (ofFun F) T))
    (hxStar : xStar ∈ zeroSet (opAdd (ofFun F) T))
    (hρ : 0 ≤ ρ) (hγ : 0 < γ) (hstep : (L : ℝ) * (2 * ρ + γ) ≤ 1)
    (hJ : HasSingleValuedResolvent T (aegEta γ ρ) J) (hJ_lip : LipschitzWith 1 J)
    (hseq : IsAEGSeq F T γ (aegEta γ ρ) (aegEtaHat (aegEta γ ρ)) aegTheta aegNu x y z w wPrev0) :
    ∀ k : ℕ, ‖fbResidual F J (aegEta γ ρ) (x k)‖ ^ 2 ≤
      (4 * ‖x 0 - xStar‖ ^ 2 + 8 * γ * (3 * γ + 2 * ρ) * ‖w 0‖ ^ 2) /
        (γ ^ 2 * ((k : ℝ) + 2) ^ 2) :=
  aeg_convergence_fbResidual hF hCohypo hxStar hγ (by linarith) hstep hJ hJ_lip hseq

/-- Under $L > 0$ and $2 L \rho < 1$, a valid stepsize $\gamma > 0$ satisfying
$\gamma + 2\rho > 0$ and $L(2\rho + \gamma) \le 1$ exists (namely $\gamma = L^{-1} - 2\rho$). -/
theorem exists_aeg_stepsize {L : ℝ≥0} {ρ : ℝ} (hL : 0 < (L : ℝ)) (hLρ : 2 * (L : ℝ) * ρ < 1) :
    ∃ γ : ℝ, 0 < γ ∧ 0 < γ + 2 * ρ ∧ (L : ℝ) * (2 * ρ + γ) ≤ 1 := by
  refine ⟨(L : ℝ)⁻¹ - 2 * ρ, ?_, ?_, ?_⟩
  · have h1 : 2 * ρ < (L : ℝ)⁻¹ := by
      calc 2 * ρ = (2 * (L : ℝ) * ρ) * (L : ℝ)⁻¹ := by field_simp [hL.ne']
        _ < 1 * (L : ℝ)⁻¹ := mul_lt_mul_of_pos_right hLρ (inv_pos.mpr hL)
        _ = (L : ℝ)⁻¹ := one_mul _
    linarith
  · rw [sub_add_cancel]
    exact inv_pos.mpr hL
  · rw [add_sub_cancel, mul_inv_cancel₀ hL.ne']

end Convergence

/-! ### Non-Degenerate Witness and Negative-$\eta$ Remark Counterexample -/

section Witnesses

/-- Non-degenerate intended-domain witness for `aeg_convergence` and `aeg_convergence_fbResidual`
on `EuclideanSpace ℝ (Fin 2)` with $F = S_{-5/13, 12/13}$ ($1$-Lipschitz),
$T(u) = \{\tfrac{1}{13} u\}$ (nonzero), $\rho = \tfrac{13}{40} > 0$, $\gamma = \tfrac{7}{20}$,
$\eta = 1$, non-monotone $F + T$, non-constant iterates, and nonzero initial residual. -/
theorem exists_nontrivial_aeg_convergence_witness :
    ∃ (F T : EuclideanSpace ℝ (Fin 2) → _) (J : EuclideanSpace ℝ (Fin 2) → _)
      (L : ℝ≥0) (ρ γ : ℝ) (x y z w : ℕ → EuclideanSpace ℝ (Fin 2))
      (wPrev0 xStar : EuclideanSpace ℝ (Fin 2)),
      0 < ρ ∧ 0 < γ ∧ (L : ℝ) * (2 * ρ + γ) ≤ 1 ∧
      LipschitzWith L F ∧
      IsSetCohypomonotone ρ (opAdd (ofFun F) T) ∧
      ¬ IsSetMonotone (opAdd (ofFun F) T) ∧
      xStar ∈ zeroSet (opAdd (ofFun F) T) ∧
      HasSingleValuedResolvent T (aegEta γ ρ) J ∧
      LipschitzWith 1 J ∧
      IsAEGSeq F T γ (aegEta γ ρ) (aegEtaHat (aegEta γ ρ)) aegTheta aegNu x y z w wPrev0 ∧
      x 1 ≠ x 0 ∧
      w 0 ≠ 0 ∧
      fbResidual F J (aegEta γ ρ) (x 0) ≠ 0 ∧
      (∀ k : ℕ, (∃ ξ ∈ T (x k), w k = F (x k) + ξ) ∧
        ‖w k‖ ^ 2 ≤
          (4 * ‖x 0 - xStar‖ ^ 2 + 8 * γ * (3 * γ + 2 * ρ) * ‖w 0‖ ^ 2) /
            (γ ^ 2 * ((k : ℝ) + 2) ^ 2)) ∧
      (∀ k : ℕ, ‖fbResidual F J (aegEta γ ρ) (x k)‖ ^ 2 ≤
        (4 * ‖x 0 - xStar‖ ^ 2 + 8 * γ * (3 * γ + 2 * ρ) * ‖w 0‖ ^ 2) /
          (γ ^ 2 * ((k : ℝ) + 2) ^ 2)) := by
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    planarSpiralOp (-5 / 13) (12 / 13)
  let T : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) :=
    ofFun (fun u ↦ (1 / 13 : ℝ) • u)
  let J : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun u ↦ (13 / 14 : ℝ) • u
  let ρ : ℝ := 13 / 40
  let γ : ℝ := 7 / 20
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let ξ₀ : EuclideanSpace ℝ (Fin 2) := (1 / 13 : ℝ) • x₀
  have hη_eq : aegEta γ ρ = 1 := by dsimp only [γ, ρ]; rw [aegEta_apply]; norm_num
  have hF_lip : LipschitzWith 1 F := by
    have h0 := lipschitzWith_planarSpiralOp (-5 / 13) (12 / 13)
    have hsq : Real.sqrt ((-5 / 13 : ℝ) ^ 2 + (12 / 13 : ℝ) ^ 2) = 1 := by norm_num
    have hcoe : (⟨Real.sqrt ((-5 / 13 : ℝ) ^ 2 + (12 / 13 : ℝ) ^ 2),
        Real.sqrt_nonneg _⟩ : ℝ≥0) = 1 := by
      ext; exact hsq
    rwa [hcoe] at h0
  have hFT_eq : opAdd (ofFun F) T = ofFun (planarSpiralOp (-4 / 13) (12 / 13)) := by
    funext u; ext v
    simp only [mem_opAdd_iff, mem_ofFun_iff]
    constructor
    · rintro ⟨_, rfl, _, rfl, rfl⟩
      ext i; fin_cases i <;> simp [F] <;> ring
    · rintro rfl
      refine ⟨F u, rfl, (1 / 13 : ℝ) • u, rfl, ?_⟩
      ext i; fin_cases i <;> simp [F] <;> ring
  have hCohypo : IsSetCohypomonotone ρ (opAdd (ofFun F) T) := by
    rw [hFT_eq]
    have h0 := isSetCohypomonotone_planarSpiralOp (a := -4 / 13) (b := 12 / 13) (by norm_num)
    have hρ_eq : -(-4 / 13 : ℝ) / ((-4 / 13 : ℝ) ^ 2 + (12 / 13 : ℝ) ^ 2) = ρ := by
      dsimp only [ρ]; norm_num
    rwa [hρ_eq] at h0
  have hNotMono : ¬ IsSetMonotone (opAdd (ofFun F) T) := by
    rw [hFT_eq]
    exact not_isSetMonotone_planarSpiralOp (by norm_num)
  have hxStar : (0 : EuclideanSpace ℝ (Fin 2)) ∈ zeroSet (opAdd (ofFun F) T) := by
    rw [hFT_eq, zeroSet_ofFun]
    exact planarSpiralOp_zero (-4 / 13) (12 / 13)
  have hJ_res : HasSingleValuedResolvent T (aegEta γ ρ) J := by
    rw [hη_eq]
    intro u
    ext v
    rw [mem_setResolvent_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨w', hw', hsum⟩
      rw [mem_ofFun_iff] at hw'
      rw [hw', one_smul] at hsum
      have h14 : (14 / 13 : ℝ) • v = u := by
        calc (14 / 13 : ℝ) • v = ((1 : ℝ) + 1 / 13) • v := by norm_num
          _ = v + (1 / 13 : ℝ) • v := by rw [add_smul, one_smul]
          _ = u := hsum
      calc v = (13 / 14 : ℝ) • ((14 / 13 : ℝ) • v) := by rw [smul_smul]; norm_num
        _ = J u := by rw [h14]
    · rintro rfl
      refine ⟨(1 / 13 : ℝ) • J u, rfl, ?_⟩
      dsimp only [J]
      rw [one_smul, smul_smul, ← add_smul]
      norm_num
  have hJ_lip : LipschitzWith 1 J := by
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    dsimp only [J]
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 13 / 14)]
    linarith [norm_nonneg (u - v)]
  let x := aegX F J γ (aegEta γ ρ) (aegEtaHat (aegEta γ ρ)) aegTheta aegNu x₀ ξ₀
  let y := aegY F J γ (aegEta γ ρ) (aegEtaHat (aegEta γ ρ)) aegTheta aegNu x₀ ξ₀
  let z := aegZ F J γ (aegEta γ ρ) (aegEtaHat (aegEta γ ρ)) aegTheta aegNu x₀ ξ₀
  let w := aegW F J γ (aegEta γ ρ) (aegEtaHat (aegEta γ ρ)) aegTheta aegNu x₀ ξ₀
  let wPrev0 : EuclideanSpace ℝ (Fin 2) :=
    ((aegEta γ ρ) / aegEtaHat (aegEta γ ρ) 0) • (F x₀ + ξ₀)
  have hseq : IsAEGSeq F T γ (aegEta γ ρ) (aegEtaHat (aegEta γ ρ)) aegTheta aegNu
      x y z w wPrev0 :=
    isAEGSeq_aegSeq hJ_res.mem_setResolvent (by rw [hη_eq]; exact one_ne_zero)
      (aegEtaHat_ne_zero (by rw [hη_eq]; exact one_ne_zero) 0) rfl
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; norm_num
  have hγ_pos : 0 < γ := by dsimp only [γ]; norm_num
  have hstep : ((1 : ℝ≥0) : ℝ) * (2 * ρ + γ) ≤ 1 := by
    dsimp only [ρ, γ]; norm_num
  have hx0_1 : x₀ 0 = 1 := rfl
  have hx0_0 : x₀ 1 = 0 := rfl
  have hw0_ne : w 0 ≠ 0 := by
    intro hw0
    have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) hw0
    simp only [w, aegW_zero, PiLp.add_apply, PiLp.smul_apply, F, ξ₀, smul_eq_mul,
      planarSpiralOp_apply_one, hx0_1, hx0_0, PiLp.zero_apply] at h0
    norm_num at h0
  have hx_ne : x 1 ≠ x 0 := by
    intro hx10
    have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) hx10
    simp only [x, aegX_succ, aegX_zero, aegY_succ, aegY_zero, aegZ_succ, aegZ_zero, aegW_zero,
      hη_eq, aegEtaHat_apply, aegTheta_apply, aegNu_apply, aegT_apply, J, F, ξ₀,
      PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, planarSpiralOp_apply_zero,
      planarSpiralOp_apply_one, hx0_1, hx0_0] at h1
    norm_num at h1
  have hfb0_ne : fbResidual F J (aegEta γ ρ) (x 0) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) h0
    simp only [x, aegX_zero, fbResidual_apply, hη_eq, inv_one, one_smul, J, F,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, planarSpiralOp_apply_one, hx0_1, hx0_0,
      PiLp.zero_apply] at h1
    norm_num at h1
  refine ⟨F, T, J, 1, ρ, γ, x, y, z, w, wPrev0, 0, hρ_pos, hγ_pos, hstep, hF_lip,
    hCohypo, hNotMono, hxStar, hJ_res, hJ_lip, hseq, hx_ne, hw0_ne, hfb0_ne, ?_, ?_⟩
  · exact aeg_convergence_of_nonneg_rho hF_lip hCohypo hxStar hρ_pos.le hγ_pos hstep hseq
  · exact aeg_convergence_fbResidual_of_nonneg_rho hF_lip hCohypo hxStar hρ_pos.le hγ_pos hstep
      hJ_res hJ_lip hseq

/-- Counterexample showing that when $\rho < 0$ and $-1 < L(\gamma + 2\rho) \le 1$ is satisfied
with $\eta = \gamma + 2\rho < 0$, the AEG convergence bound fails (here on $H = \mathbb{R}$ with
$F = \mathrm{id}$, $T(x) = \{0\}$, $L = 1$, $\rho = -1$, $\gamma = 3/2$, $\eta = -1/2$, at
$k = 4$). -/
theorem aeg_neg_eta_remark_counterexample :
    ∃ (F T : ℝ → _) (J : ℝ → ℝ) (L : ℝ≥0) (ρ γ : ℝ) (x y z w : ℕ → ℝ) (wPrev0 xStar : ℝ),
      ρ < 0 ∧ 0 < γ ∧ -1 < (L : ℝ) * (γ + 2 * ρ) ∧ (L : ℝ) * (γ + 2 * ρ) ≤ 1 ∧
      LipschitzWith L F ∧
      IsSetCohypomonotone ρ (opAdd (ofFun F) T) ∧
      xStar ∈ zeroSet (opAdd (ofFun F) T) ∧
      HasSingleValuedResolvent T (aegEta γ ρ) J ∧
      LipschitzWith 1 J ∧
      IsAEGSeq F T γ (aegEta γ ρ) (aegEtaHat (aegEta γ ρ)) aegTheta aegNu x y z w wPrev0 ∧
      (4 * ‖x 0 - xStar‖ ^ 2 + 8 * γ * (3 * γ + 2 * ρ) * ‖w 0‖ ^ 2) /
          (γ ^ 2 * ((4 : ℝ) + 2) ^ 2) < ‖w 4‖ ^ 2 := by
  let F : ℝ → ℝ := id
  let T : ℝ → Set ℝ := fun _ ↦ {0}
  let J : ℝ → ℝ := id
  let ρ : ℝ := -1
  let γ : ℝ := 3 / 2
  have hη_eq : aegEta γ ρ = -1 / 2 := by dsimp only [γ, ρ]; rw [aegEta_apply]; norm_num
  have hF_lip : LipschitzWith 1 F := LipschitzWith.id
  have hFT_eq : opAdd (ofFun F) T = ofFun id := by
    funext u; ext v
    simp only [mem_opAdd_iff, mem_ofFun_iff, F, id_eq]
    exact ⟨fun ⟨_, rfl, _, rfl, h⟩ ↦ by simpa using h.symm,
      fun h ↦ ⟨u, rfl, 0, rfl, by simpa using h.symm⟩⟩
  have hCohypo : IsSetCohypomonotone ρ (opAdd (ofFun F) T) := by
    rw [hFT_eq]
    refine isSetCohypomonotone_neg_ofFun_iff.mpr ?_
    rw [isCocoercive_iff]
    intro u v
    simp only [id_eq, one_mul, real_inner_self_eq_norm_sq, le_refl]
  have hxStar : (0 : ℝ) ∈ zeroSet (opAdd (ofFun F) T) := by
    rw [hFT_eq, zeroSet_ofFun]; rfl
  have hJ_res : HasSingleValuedResolvent T (aegEta γ ρ) J := by
    intro u; ext v
    simp only [mem_setResolvent_iff, T, Set.mem_singleton_iff, exists_eq_left, smul_zero,
      add_zero, eq_comm, J, id_eq]
  have hJ_lip : LipschitzWith 1 J := LipschitzWith.id
  let x := aegX F J γ (aegEta γ ρ) (aegEtaHat (aegEta γ ρ)) aegTheta aegNu 1 0
  let y := aegY F J γ (aegEta γ ρ) (aegEtaHat (aegEta γ ρ)) aegTheta aegNu 1 0
  let z := aegZ F J γ (aegEta γ ρ) (aegEtaHat (aegEta γ ρ)) aegTheta aegNu 1 0
  let w := aegW F J γ (aegEta γ ρ) (aegEtaHat (aegEta γ ρ)) aegTheta aegNu 1 0
  let wPrev0 : ℝ := ((aegEta γ ρ) / aegEtaHat (aegEta γ ρ) 0) • (F 1 + 0)
  have hseq : IsAEGSeq F T γ (aegEta γ ρ) (aegEtaHat (aegEta γ ρ)) aegTheta aegNu
      x y z w wPrev0 :=
    isAEGSeq_aegSeq hJ_res.mem_setResolvent (by rw [hη_eq]; norm_num)
      (aegEtaHat_ne_zero (by rw [hη_eq]; norm_num) 0) rfl
  refine ⟨F, T, J, 1, ρ, γ, x, y, z, w, wPrev0, 0,
    by dsimp only [ρ]; norm_num, by dsimp only [γ]; norm_num,
    by dsimp only [ρ, γ]; norm_num, by dsimp only [ρ, γ]; norm_num,
    hF_lip, hCohypo, hxStar, hJ_res, hJ_lip, hseq, ?_⟩
  have hw0 : w 0 = 1 := by simp [w, aegW_zero, F]
  have hx0 : x 0 = 1 := rfl
  have hy0 : y 0 = 1 := rfl
  have hz0 : z 0 = 1 := rfl
  have hz_step : ∀ k : ℕ, z (k + 1) = x k - γ * w k := fun k ↦ by
    simp [z, x, w, smul_eq_mul]
  have hy_step : ∀ k : ℕ, y (k + 1) =
      z (k + 1) + aegTheta k * (z (k + 1) - z k) + aegNu k * (y k - z (k + 1)) := fun k ↦ by
    simp [y, z, smul_eq_mul]
  have hw_step : ∀ k : ℕ, w (k + 1) =
      (1 - aegEta γ ρ) * y (k + 1) + aegEtaHat (aegEta γ ρ) (k + 1) * w k := by
    intro k
    have hw_k : w (k + 1) = (aegEta γ ρ)⁻¹ * (y (k + 1) - x (k + 1) +
        aegEtaHat (aegEta γ ρ) (k + 1) * w k) + x (k + 1) - y (k + 1) := by
      simp [w, x, y, F, smul_eq_mul]
    have hx_k : x (k + 1) = y (k + 1) - aegEta γ ρ * y (k + 1) +
        aegEtaHat (aegEta γ ρ) (k + 1) * w k := by
      simp [x, y, w, J, F, smul_eq_mul]
    rw [hw_k, hx_k, hη_eq]
    ring
  have hx_step : ∀ k : ℕ, x k = w k := by
    intro k
    cases k with
    | zero => simp [x, w, F]
    | succ m =>
      have hx_k : x (m + 1) = y (m + 1) - aegEta γ ρ * y (m + 1) +
          aegEtaHat (aegEta γ ρ) (m + 1) * w m := by
        simp [x, y, w, J, F, smul_eq_mul]
      rw [hx_k, hw_step m]
      ring
  have hz1 : z 1 = -1 / 2 := by rw [hz_step 0, hx0, hw0]; dsimp only [γ]; norm_num
  have hy1 : y 1 = 0 := by
    rw [hy_step 0, hz1, hz0, hy0, aegTheta_apply, aegNu_apply, aegT_apply]; norm_num
  have hw1 : w 1 = -1 / 3 := by
    rw [hw_step 0, hy1, hw0, hη_eq, aegEtaHat_apply, aegT_apply]; norm_num
  have hx1 : x 1 = -1 / 3 := (hx_step 1).trans hw1
  have hz2 : z 2 = 1 / 6 := by rw [hz_step 1, hx1, hw1]; dsimp only [γ]; norm_num
  have hy2 : y 2 = 3 / 8 := by
    rw [hy_step 1, hz2, hz1, hy1, aegTheta_apply, aegNu_apply, aegT_apply]; norm_num
  have hw2 : w 2 = 11 / 16 := by
    rw [hw_step 1, hy2, hw1, hη_eq, aegEtaHat_apply, aegT_apply]; norm_num
  have hx2 : x 2 = 11 / 16 := (hx_step 2).trans hw2
  have hz3 : z 3 = -11 / 32 := by rw [hz_step 2, hx2, hw2]; dsimp only [γ]; norm_num
  have hy3 : y 3 = -3 / 40 := by
    rw [hy_step 2, hz3, hz2, hy2, aegTheta_apply, aegNu_apply, aegT_apply]; norm_num
  have hw3 : w 3 = -31 / 80 := by
    rw [hw_step 2, hy3, hw2, hη_eq, aegEtaHat_apply, aegT_apply]; norm_num
  have hx3 : x 3 = -31 / 80 := (hx_step 3).trans hw3
  have hz4 : z 4 = 31 / 160 := by rw [hz_step 3, hx3, hw3]; dsimp only [γ]; norm_num
  have hy4 : y 4 = 21 / 64 := by
    rw [hy_step 3, hz4, hz3, hy3, aegTheta_apply, aegNu_apply, aegT_apply]; norm_num
  have hw4 : w 4 = 251 / 384 := by
    rw [hw_step 3, hy4, hw3, hη_eq, aegEtaHat_apply, aegT_apply]; norm_num
  rw [hx0, hw0, hw4]
  dsimp only [γ, ρ]
  norm_num

end Witnesses

end Papers.arxiv_2302_04099
