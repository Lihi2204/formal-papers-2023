module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masako Kishida, "A Risk-Aware Control:
   Integrating Worst-Case CVaR with Control Barrier Function", arXiv:2308.14265 (v1),
   https://arxiv.org/abs/2308.14265v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_14265.SafeSetConstraints

/-!
# Risk-Aware Minimal-Modification Controller Design

This module formalizes under standard Lean axioms Section V (Controller Design) of Masako
Kishida, *"A Risk-Aware Control: Integrating Worst-Case CVaR with Control Barrier Function"*
(`arXiv:2308.14265v1`), developing minimal-modification optimization-based controllers that track
a nominal feedback law while enforcing risk-aware control barrier safety constraints:

1. **General minimal-modification risk-aware controller**: pointwise quadratic optimality
   `IsRiskAwareOptimalControl`, safety inheritance when the feasible set lies inside the
   risk-aware CBF admissible set, nominal-control preservation upon feasibility, and uniqueness
   on convex admissible control sets via strict convexity of the squared Euclidean norm.
2. **Half-space safe set quadratic program**: the admissible control half-space
   `halfspaceControlSet`, exact equivalence with risk-aware CBF admissibility, closed-form
   orthogonal projection formula `halfspaceOptimalControl` together with feasibility, optimality,
   and closed-form deviation norm `max 0 (-⟪a, uNom x⟫ - b) / ‖a‖`, and monotonicity of the
   safety margin `halfspacePhi` and feasible set with respect to the risk tolerance `ε ∈ (0, 1)`.
3. **Polytopic safe set quadratic programs (hard-constrained and slack-relaxed)**: the polytopic
   feasible set `polytopeControlSet`, its intersection decomposition into facet half-spaces, and
   the slack-relaxed feasible set `polytopeSlackFeasibleSet` with unconditional nonemptiness,
   convexity, convexity of the regularized objective `qpSlackObj`, and zero-slack recovery.
4. **Ellipsoidal safe set QCQPs and semidefinite programming reformulation**: the QCQP feasible
   set `ellipsoidControlSet`, slack-relaxed QCQP feasible set `ellipsoidSlackFeasibleSet` with
   unconditional nonemptiness and convexity for `E.PosSemidef`, the arrowhead linear matrix
   inequality `arrowLMI` with exact Schur-complement equivalence `(arrowLMI y s).PosSemidef ↔
   ‖y‖ ^ 2 ≤ s`, and full SDP reformulations `ellipsoidQCQP_sdp_iff` and
   `ellipsoidSlackQCQP_sdp_iff` combining the objective epigraph LMI, the `CFC.sqrt E` constraint
   LMI, and the worst-case $\mathrm{CVaR}$ SDP representation of `ellipsoidRBar`.

## Main declarations

- **General minimal-modification controller**: `IsRiskAwareOptimalControl`,
  `isRiskAwareOptimalControl_def`, `isRiskAwareOptimalControl_iff`,
  `isRiskAwareOptimalControl_iff_isLeast`, `isRiskCBFAdmissible_of_isRiskAwareOptimalControl`,
  `isRiskAwareOptimalControl_self_of_mem`, `eq_of_isRiskAwareOptimalControl_of_convex`,
  `eq_uNom_of_isRiskAwareOptimalControl_of_mem`.
- **Half-space safe set QP**: `halfspaceControlSet`, `halfspaceControlSet_def`,
  `mem_halfspaceControlSet_iff`, `halfspaceControlSet_eq_admissible`, `convex_halfspaceControlSet`,
  `halfspaceOptimalControl`, `halfspaceOptimalControl_def`,
  `halfspaceOptimalControl_mem_of_ne_zero`, `isRiskAwareOptimalControl_halfspaceOptimalControl`,
  `halfspaceOptimalControl_eq_uNom_of_mem`, `norm_halfspaceOptimalControl_sub_uNom`,
  `halfspacePhi_mono_eps`, `halfspaceControlSet_mono_eps`, `halfspaceControlSet_subset_det`.
- **Polytopic safe set QPs**: `polytopeControlSet`, `polytopeControlSet_def`,
  `mem_polytopeControlSet_iff`, `polytopeControlSet_eq_admissible`, `convex_polytopeControlSet`,
  `polytopeControlSet_eq_iInter_halfspaceControlSet`, `polytopeSlackFeasibleSet`,
  `polytopeSlackFeasibleSet_def`, `mem_polytopeSlackFeasibleSet_iff`,
  `nonempty_polytopeSlackFeasibleSet`, `convex_polytopeSlackFeasibleSet`, `qpSlackObj`,
  `qpSlackObj_def`, `qpSlackObj_apply`, `convexOn_qpSlackObj`,
  `mem_polytopeSlackFeasibleSet_zero_iff`.
- **Ellipsoidal safe set QCQPs and SDP reformulation**: `ellipsoidQCQPLhs`,
  `ellipsoidQCQPLhs_def`, `ellipsoidQCQPLhs_apply`, `ellipsoidControlSet`,
  `ellipsoidControlSet_def`, `mem_ellipsoidControlSet_iff`, `ellipsoidControlSet_imp_admissible`,
  `convex_ellipsoidControlSet`, `ellipsoidSlackFeasibleSet`, `ellipsoidSlackFeasibleSet_def`,
  `mem_ellipsoidSlackFeasibleSet_iff`, `nonempty_ellipsoidSlackFeasibleSet`,
  `convex_ellipsoidSlackFeasibleSet`, `mem_ellipsoidSlackFeasibleSet_zero_iff`, `arrowLMI`,
  `arrowLMI_def`, `arrowLMI_posSemidef_iff`, `arrowLMI_controlObj_posSemidef_iff`,
  `arrowLMI_ellipsoidQCQP_posSemidef_iff`, `ellipsoidQCQP_sdp_iff`, `ellipsoidSlackQCQP_sdp_iff`.

## Source correspondence

Corresponding passages in `2023arxiv.tex`:
- Section V (`\label{sec:cont}`, `\eqref{eq:controller}`, lines 559–572):
  `IsRiskAwareOptimalControl`, `isRiskAwareOptimalControl_iff_isLeast`,
  `isRiskCBFAdmissible_of_isRiskAwareOptimalControl`, `isRiskAwareOptimalControl_self_of_mem`,
  `eq_of_isRiskAwareOptimalControl_of_convex`, `eq_uNom_of_isRiskAwareOptimalControl_of_mem`.
- Section V-A (`\label{sec:hs_c}`, `\eqref{eq:hs_c}`, lines 575–591):
  `halfspaceControlSet`, `halfspaceControlSet_eq_admissible`, `convex_halfspaceControlSet`,
  `halfspaceOptimalControl`, `halfspaceOptimalControl_mem_of_ne_zero`,
  `isRiskAwareOptimalControl_halfspaceOptimalControl`, `halfspaceOptimalControl_eq_uNom_of_mem`,
  `norm_halfspaceOptimalControl_sub_uNom`, `halfspacePhi_mono_eps`, `halfspaceControlSet_mono_eps`,
  `halfspaceControlSet_subset_det`.
- Section V-B (`\label{sec:poly_c}`, `\eqref{eq:poly_c}`, `\eqref{eq:poly_c_rev}`, lines 593–617):
  `polytopeControlSet`, `polytopeControlSet_eq_admissible`, `convex_polytopeControlSet`,
  `polytopeControlSet_eq_iInter_halfspaceControlSet`, `polytopeSlackFeasibleSet`,
  `nonempty_polytopeSlackFeasibleSet`, `convex_polytopeSlackFeasibleSet`, `qpSlackObj`,
  `convexOn_qpSlackObj`, `mem_polytopeSlackFeasibleSet_zero_iff`.
- Section V-C (`\label{sec:ell_c}`, `\eqref{eq:ell_c}`, `\eqref{eq:ell_c_rev}`, lines 618–644):
  `ellipsoidQCQPLhs`, `ellipsoidControlSet`, `ellipsoidControlSet_imp_admissible`,
  `convex_ellipsoidControlSet`, `ellipsoidSlackFeasibleSet`, `nonempty_ellipsoidSlackFeasibleSet`,
  `convex_ellipsoidSlackFeasibleSet`, `mem_ellipsoidSlackFeasibleSet_zero_iff`, `arrowLMI`,
  `arrowLMI_posSemidef_iff`, `arrowLMI_controlObj_posSemidef_iff`,
  `arrowLMI_ellipsoidQCQP_posSemidef_iff`, `ellipsoidQCQP_sdp_iff`, `ellipsoidSlackQCQP_sdp_iff`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory PaperLib ProbabilityTheory Set
open scoped ENNReal Matrix MatrixOrder NNReal ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2308_14265

/-! ### Private Euclidean and convexity helpers -/

private lemma inner_transpose_toEuclideanLin {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ)
    (y : EuclideanSpace ℝ (Fin a)) (u : EuclideanSpace ℝ (Fin b)) :
    ⟪Aᵀ.toEuclideanLin y, u⟫ = ⟪y, A.toEuclideanLin u⟫ := by
  have hadj : Aᵀ.toEuclideanLin = LinearMap.adjoint A.toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [hadj, LinearMap.adjoint_inner_left]

private lemma norm_sq_add_sub_parallelogram {m : ℕ} (a b : EuclideanSpace ℝ (Fin m)) :
    ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  rw [← real_inner_self_eq_norm_sq (a + b), ← real_inner_self_eq_norm_sq (a - b),
    ← real_inner_self_eq_norm_sq a, ← real_inner_self_eq_norm_sq b,
    inner_add_left, inner_add_right, inner_add_right,
    inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm b a]
  ring

private lemma norm_sub_sq_convex_comb {m : ℕ} (u₁ u₂ u₀ : EuclideanSpace ℝ (Fin m))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ‖(a • u₁ + b • u₂) - u₀‖ ^ 2 ≤ a * ‖u₁ - u₀‖ ^ 2 + b * ‖u₂ - u₀‖ ^ 2 := by
  have hdecomp : (a • u₁ + b • u₂) - u₀ = a • (u₁ - u₀) + b • (u₂ - u₀) := by
    rw [smul_sub, smul_sub]
    have h1 : (a + b) • u₀ = u₀ := by rw [hab, one_smul]
    calc a • u₁ + b • u₂ - u₀
        = a • u₁ + b • u₂ - (a + b) • u₀ := by rw [h1]
      _ = a • u₁ - a • u₀ + (b • u₂ - b • u₀) := by rw [add_smul]; abel
  have htri : ‖(a • u₁ + b • u₂) - u₀‖ ≤ a * ‖u₁ - u₀‖ + b * ‖u₂ - u₀‖ := by
    rw [hdecomp]
    exact (norm_add_le _ _).trans
      (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  have hsq : ‖(a • u₁ + b • u₂) - u₀‖ ^ 2 ≤ (a * ‖u₁ - u₀‖ + b * ‖u₂ - u₀‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have halg : a * ‖u₁ - u₀‖ ^ 2 + b * ‖u₂ - u₀‖ ^ 2 - (a * ‖u₁ - u₀‖ + b * ‖u₂ - u₀‖) ^ 2 =
      a * b * (‖u₁ - u₀‖ - ‖u₂ - u₀‖) ^ 2 := by
    calc a * ‖u₁ - u₀‖ ^ 2 + b * ‖u₂ - u₀‖ ^ 2 - (a * ‖u₁ - u₀‖ + b * ‖u₂ - u₀‖) ^ 2
        = (a + b) * (a * ‖u₁ - u₀‖ ^ 2 + b * ‖u₂ - u₀‖ ^ 2) -
            (a * ‖u₁ - u₀‖ + b * ‖u₂ - u₀‖) ^ 2 := by rw [hab, one_mul]
      _ = a * b * (‖u₁ - u₀‖ - ‖u₂ - u₀‖) ^ 2 := by ring
  have hnonneg : 0 ≤ a * b * (‖u₁ - u₀‖ - ‖u₂ - u₀‖) ^ 2 :=
    mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  linarith

/-! ### General minimal-modification risk-aware controller -/

section GeneralController

/-- Pointwise minimal-modification optimality of a control input `uStar` at state `x` with respect
to a nominal controller `uNom` and admissible control set `C x`. -/
def IsRiskAwareOptimalControl {n m : ℕ}
    (uNom : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (C : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m)))
    (x : EuclideanSpace ℝ (Fin n)) (uStar : EuclideanSpace ℝ (Fin m)) : Prop :=
  uStar ∈ C x ∧ ∀ u ∈ C x, ‖uStar - uNom x‖ ^ 2 ≤ ‖u - uNom x‖ ^ 2

/-- Definitional identity for `IsRiskAwareOptimalControl`. -/
theorem isRiskAwareOptimalControl_def {n m : ℕ}
    (uNom : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (C : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m)))
    (x : EuclideanSpace ℝ (Fin n)) (uStar : EuclideanSpace ℝ (Fin m)) :
    IsRiskAwareOptimalControl uNom C x uStar =
      (uStar ∈ C x ∧ ∀ u ∈ C x, ‖uStar - uNom x‖ ^ 2 ≤ ‖u - uNom x‖ ^ 2) := rfl

/-- Equivalence characterization of `IsRiskAwareOptimalControl`. -/
@[simp, grind =]
lemma isRiskAwareOptimalControl_iff {n m : ℕ}
    {uNom : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {C : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m))}
    {x : EuclideanSpace ℝ (Fin n)} {uStar : EuclideanSpace ℝ (Fin m)} :
    IsRiskAwareOptimalControl uNom C x uStar ↔
      uStar ∈ C x ∧ ∀ u ∈ C x, ‖uStar - uNom x‖ ^ 2 ≤ ‖u - uNom x‖ ^ 2 := Iff.rfl

/-- Reformulation of `IsRiskAwareOptimalControl` as a least-element condition in the image of
`C x` under the squared deviation objective `u ↦ ‖u - uNom x‖ ^ 2`. -/
theorem isRiskAwareOptimalControl_iff_isLeast {n m : ℕ}
    {uNom : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {C : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m))}
    {x : EuclideanSpace ℝ (Fin n)} {uStar : EuclideanSpace ℝ (Fin m)} :
    IsRiskAwareOptimalControl uNom C x uStar ↔
      uStar ∈ C x ∧
        IsLeast ((fun u ↦ ‖u - uNom x‖ ^ 2) '' C x) (‖uStar - uNom x‖ ^ 2) := by
  rw [isRiskAwareOptimalControl_iff]
  refine and_congr_right fun hmem ↦ ?_
  refine ⟨fun hmin ↦ ⟨⟨uStar, hmem, rfl⟩, ?_⟩, fun hleast u hu ↦ hleast.2 ⟨u, hu, rfl⟩⟩
  rintro _ ⟨u, hu, rfl⟩
  exact hmin u hu

/-- Any optimal control `uStar` for a feasible set `C x` contained in the risk-aware CBF
admissible set is itself risk-aware CBF admissible. -/
theorem isRiskCBFAdmissible_of_isRiskAwareOptimalControl {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {S_w : Matrix (Fin n) (Fin n) ℝ} {ε α : ℝ}
    {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {uNom : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {C : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m))}
    {x : EuclideanSpace ℝ (Fin n)} {uStar : EuclideanSpace ℝ (Fin m)}
    (hsub : C x ⊆ {u | IsRiskCBFAdmissible f g S_w ε α h x u})
    (hopt : IsRiskAwareOptimalControl uNom C x uStar) :
    IsRiskCBFAdmissible f g S_w ε α h x uStar :=
  hsub hopt.1

/-- Whenever the nominal control `uNom x` is already feasible in `C x`, it is a minimal-modification
optimal control. -/
theorem isRiskAwareOptimalControl_self_of_mem {n m : ℕ}
    {uNom : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {C : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m))}
    {x : EuclideanSpace ℝ (Fin n)} (hmem : uNom x ∈ C x) :
    IsRiskAwareOptimalControl uNom C x (uNom x) :=
  ⟨hmem, fun _ _ ↦ by simp⟩

/-- Whenever the nominal control `uNom x` is feasible in `C x`, every minimal-modification optimal
control `uStar` coincides with `uNom x`. -/
theorem eq_uNom_of_isRiskAwareOptimalControl_of_mem {n m : ℕ}
    {uNom : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {C : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m))}
    {x : EuclideanSpace ℝ (Fin n)} {uStar : EuclideanSpace ℝ (Fin m)}
    (hmem : uNom x ∈ C x) (hopt : IsRiskAwareOptimalControl uNom C x uStar) :
    uStar = uNom x := by
  have hle := hopt.2 (uNom x) hmem
  rw [sub_self, norm_zero] at hle
  have hsq : ‖uStar - uNom x‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

/-- **Uniqueness of minimal-modification optimal control**: whenever `C x` is convex, at most one
control input satisfies `IsRiskAwareOptimalControl uNom C x`. -/
theorem eq_of_isRiskAwareOptimalControl_of_convex {n m : ℕ}
    {uNom : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {C : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m))}
    {x : EuclideanSpace ℝ (Fin n)} (hconv : Convex ℝ (C x))
    {u₁ u₂ : EuclideanSpace ℝ (Fin m)}
    (h₁ : IsRiskAwareOptimalControl uNom C x u₁)
    (h₂ : IsRiskAwareOptimalControl uNom C x u₂) :
    u₁ = u₂ := by
  have heq_norm : ‖u₁ - uNom x‖ ^ 2 = ‖u₂ - uNom x‖ ^ 2 :=
    le_antisymm (h₁.2 u₂ h₂.1) (h₂.2 u₁ h₁.1)
  have hmid_mem : (2⁻¹ : ℝ) • u₁ + (2⁻¹ : ℝ) • u₂ ∈ C x :=
    hconv h₁.1 h₂.1 (by norm_num) (by norm_num) (by norm_num)
  have hmid_opt := h₁.2 ((2⁻¹ : ℝ) • u₁ + (2⁻¹ : ℝ) • u₂) hmid_mem
  have hmid_vec : (2⁻¹ : ℝ) • u₁ + (2⁻¹ : ℝ) • u₂ - uNom x =
      (2⁻¹ : ℝ) • ((u₁ - uNom x) + (u₂ - uNom x)) := by
    rw [smul_add, smul_sub, smul_sub]
    have h2 : (2⁻¹ : ℝ) • uNom x + (2⁻¹ : ℝ) • uNom x = uNom x := by
      rw [← add_smul]; norm_num
    calc (2⁻¹ : ℝ) • u₁ + (2⁻¹ : ℝ) • u₂ - uNom x
        = (2⁻¹ : ℝ) • u₁ + (2⁻¹ : ℝ) • u₂ - ((2⁻¹ : ℝ) • uNom x + (2⁻¹ : ℝ) • uNom x) := by
          rw [h2]
      _ = (2⁻¹ : ℝ) • u₁ - (2⁻¹ : ℝ) • uNom x + ((2⁻¹ : ℝ) • u₂ - (2⁻¹ : ℝ) • uNom x) := by
          abel
  have hmid_norm : ‖(2⁻¹ : ℝ) • u₁ + (2⁻¹ : ℝ) • u₂ - uNom x‖ ^ 2 =
      (4 : ℝ)⁻¹ * ‖(u₁ - uNom x) + (u₂ - uNom x)‖ ^ 2 := by
    rw [hmid_vec, norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow]
    ring
  have hdiff : (u₁ - uNom x) - (u₂ - uNom x) = u₁ - u₂ := by abel
  have hpar := norm_sq_add_sub_parallelogram (u₁ - uNom x) (u₂ - uNom x)
  rw [hdiff, ← heq_norm] at hpar
  rw [hmid_norm] at hmid_opt
  have hsq : ‖u₁ - u₂‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

end GeneralController

/-! ### Half-space safe set quadratic program -/

section HalfspaceController

/-- Admissible control half-space `{u | -⟪q, g(x) u⟫ ≤ halfspacePhi f S_w ε α q r x}` for the
half-space risk-aware quadratic program. -/
noncomputable def halfspaceControlSet {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (S_w : Matrix (Fin n) (Fin n) ℝ) (ε α : ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin m)) :=
  {u | -⟪q, (g x).toEuclideanLin u⟫ ≤ halfspacePhi f S_w ε α q r x}

/-- Definitional identity for `halfspaceControlSet`. -/
theorem halfspaceControlSet_def {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (S_w : Matrix (Fin n) (Fin n) ℝ) (ε α : ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    halfspaceControlSet f g S_w ε α q r x =
      {u | -⟪q, (g x).toEuclideanLin u⟫ ≤ halfspacePhi f S_w ε α q r x} := rfl

/-- Membership characterization for `halfspaceControlSet`. -/
@[simp, grind =]
lemma mem_halfspaceControlSet_iff {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {S_w : Matrix (Fin n) (Fin n) ℝ} {ε α : ℝ}
    {q : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {u : EuclideanSpace ℝ (Fin m)} :
    u ∈ halfspaceControlSet f g S_w ε α q r x ↔
      -⟪q, (g x).toEuclideanLin u⟫ ≤ halfspacePhi f S_w ε α q r x := Iff.rfl

/-- Exact equality between `halfspaceControlSet` and the risk-aware CBF admissible control set for
`halfspaceBarrier q r`. -/
theorem halfspaceControlSet_eq_admissible {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    {S_w : Matrix (Fin n) (Fin n) ℝ} (hS : S_w.PosSemidef) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1)
    (α : ℝ) (q : EuclideanSpace ℝ (Fin n)) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    halfspaceControlSet f g S_w ε α q r x =
      {u | IsRiskCBFAdmissible f g S_w ε α (halfspaceBarrier q r) x u} := by
  ext u
  rw [mem_halfspaceControlSet_iff, mem_ofPred_eq,
    isRiskCBFAdmissible_halfspace_iff hS hε α q r x u]

/-- Convexity of the half-space admissible control set `halfspaceControlSet`. -/
theorem convex_halfspaceControlSet {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (S_w : Matrix (Fin n) (Fin n) ℝ) (ε α : ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    Convex ℝ (halfspaceControlSet f g S_w ε α q r x) := by
  intro u₁ hu₁ u₂ hu₂ a b ha hb hab
  rw [mem_halfspaceControlSet_iff] at hu₁ hu₂ ⊢
  rw [map_add, map_smul, map_smul, inner_add_right, inner_smul_right, inner_smul_right]
  calc -(a * ⟪q, (g x).toEuclideanLin u₁⟫ + b * ⟪q, (g x).toEuclideanLin u₂⟫)
      = a * (-⟪q, (g x).toEuclideanLin u₁⟫) + b * (-⟪q, (g x).toEuclideanLin u₂⟫) := by ring
    _ ≤ a * halfspacePhi f S_w ε α q r x + b * halfspacePhi f S_w ε α q r x :=
      add_le_add (mul_le_mul_of_nonneg_left hu₁ ha) (mul_le_mul_of_nonneg_left hu₂ hb)
    _ = (a + b) * halfspacePhi f S_w ε α q r x := by ring
    _ = halfspacePhi f S_w ε α q r x := by rw [hab, one_mul]

/-- Closed-form orthogonal projection controller for the half-space risk-aware quadratic program. -/
noncomputable def halfspaceOptimalControl {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (S_w : Matrix (Fin n) (Fin n) ℝ) (ε α : ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (r : ℝ)
    (uNom : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  let a : EuclideanSpace ℝ (Fin m) := (g x)ᵀ.toEuclideanLin q
  let b : ℝ := halfspacePhi f S_w ε α q r x
  if -⟪a, uNom x⟫ ≤ b then uNom x
  else uNom x + ((-b - ⟪a, uNom x⟫) / ‖a‖ ^ 2) • a

/-- Definitional identity for `halfspaceOptimalControl`. -/
theorem halfspaceOptimalControl_def {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (S_w : Matrix (Fin n) (Fin n) ℝ) (ε α : ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (r : ℝ)
    (uNom : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    halfspaceOptimalControl f g S_w ε α q r uNom x =
      let a : EuclideanSpace ℝ (Fin m) := (g x)ᵀ.toEuclideanLin q
      let b : ℝ := halfspacePhi f S_w ε α q r x
      if -⟪a, uNom x⟫ ≤ b then uNom x
      else uNom x + ((-b - ⟪a, uNom x⟫) / ‖a‖ ^ 2) • a := rfl

/-- When `uNom x` already belongs to `halfspaceControlSet`, `halfspaceOptimalControl` returns
`uNom x` unmodified. -/
theorem halfspaceOptimalControl_eq_uNom_of_mem {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {S_w : Matrix (Fin n) (Fin n) ℝ} {ε α : ℝ}
    {q : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    {uNom : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)}
    (hmem : uNom x ∈ halfspaceControlSet f g S_w ε α q r x) :
    halfspaceOptimalControl f g S_w ε α q r uNom x = uNom x := by
  rw [halfspaceOptimalControl_def]
  dsimp only
  rw [mem_halfspaceControlSet_iff, ← inner_transpose_toEuclideanLin] at hmem
  exact ite_eq_left_iff.mpr fun hnot ↦ absurd hmem hnot

/-- Feasibility of `halfspaceOptimalControl` whenever `(g x)ᵀ q ≠ 0`. -/
theorem halfspaceOptimalControl_mem_of_ne_zero {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (S_w : Matrix (Fin n) (Fin n) ℝ) (ε α : ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (r : ℝ)
    (uNom : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n))
    (ha : (g x)ᵀ.toEuclideanLin q ≠ 0) :
    halfspaceOptimalControl f g S_w ε α q r uNom x ∈
      halfspaceControlSet f g S_w ε α q r x := by
  rw [halfspaceOptimalControl_def, mem_halfspaceControlSet_iff, ← inner_transpose_toEuclideanLin]
  dsimp only
  split_ifs with hfeas
  · exact hfeas
  · have hnorm_sq : ‖(g x)ᵀ.toEuclideanLin q‖ ^ 2 ≠ 0 :=
      pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
    rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ hnorm_sq]
    linarith

/-- **Closed-form optimality of `halfspaceOptimalControl`**: whenever `(g x)ᵀ q ≠ 0`, the explicit
projection formula `halfspaceOptimalControl` solves the half-space minimal-modification QP. -/
theorem isRiskAwareOptimalControl_halfspaceOptimalControl {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (S_w : Matrix (Fin n) (Fin n) ℝ) (ε α : ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (r : ℝ)
    (uNom : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n))
    (ha : (g x)ᵀ.toEuclideanLin q ≠ 0) :
    IsRiskAwareOptimalControl uNom (halfspaceControlSet f g S_w ε α q r) x
      (halfspaceOptimalControl f g S_w ε α q r uNom x) := by
  refine ⟨halfspaceOptimalControl_mem_of_ne_zero f g S_w ε α q r uNom x ha, fun u hu ↦ ?_⟩
  rw [halfspaceOptimalControl_def]
  dsimp only
  split_ifs with hfeas
  · simp
  · push Not at hfeas
    rw [mem_halfspaceControlSet_iff, ← inner_transpose_toEuclideanLin] at hu
    set a : EuclideanSpace ℝ (Fin m) := (g x)ᵀ.toEuclideanLin q
    set b : ℝ := halfspacePhi f S_w ε α q r x
    set t : ℝ := (-b - ⟪a, uNom x⟫) / ‖a‖ ^ 2
    set uStar : EuclideanSpace ℝ (Fin m) := uNom x + t • a
    have ht_nonneg : 0 ≤ t :=
      div_nonneg (by linarith) (sq_nonneg _)
    have ha_uStar : ⟪a, uStar⟫ = -b := by
      have hnorm_sq : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
      dsimp only [uStar, t]
      rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
        div_mul_cancel₀ _ hnorm_sq]
      ring
    have horth : 0 ≤ ⟪u - uStar, uStar - uNom x⟫ := by
      have hdiff : uStar - uNom x = t • a := by dsimp only [uStar]; abel
      rw [hdiff, inner_smul_right, inner_sub_left, real_inner_comm (x := a) (y := u),
        real_inner_comm (x := a) (y := uStar), ha_uStar]
      exact mul_nonneg ht_nonneg (by linarith)
    have hsplit : u - uNom x = (u - uStar) + (uStar - uNom x) := by abel
    have hexp : ‖u - uNom x‖ ^ 2 =
        ‖u - uStar‖ ^ 2 + 2 * ⟪u - uStar, uStar - uNom x⟫ + ‖uStar - uNom x‖ ^ 2 := by
      rw [hsplit, ← real_inner_self_eq_norm_sq ((u - uStar) + (uStar - uNom x)),
        ← real_inner_self_eq_norm_sq (u - uStar),
        ← real_inner_self_eq_norm_sq (uStar - uNom x),
        inner_add_left, inner_add_right, inner_add_right,
        real_inner_comm (uStar - uNom x) (u - uStar)]
      ring
    linarith [sq_nonneg ‖u - uStar‖]

/-- Exact Euclidean deviation `‖u*(x) - uNom x‖` of the closed-form half-space controller. -/
theorem norm_halfspaceOptimalControl_sub_uNom {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (S_w : Matrix (Fin n) (Fin n) ℝ) (ε α : ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (r : ℝ)
    (uNom : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖halfspaceOptimalControl f g S_w ε α q r uNom x - uNom x‖ =
      max 0 (-⟪(g x)ᵀ.toEuclideanLin q, uNom x⟫ - halfspacePhi f S_w ε α q r x) /
        ‖(g x)ᵀ.toEuclideanLin q‖ := by
  rw [halfspaceOptimalControl_def]
  dsimp only
  set a : EuclideanSpace ℝ (Fin m) := (g x)ᵀ.toEuclideanLin q
  set b : ℝ := halfspacePhi f S_w ε α q r x
  split_ifs with hfeas
  · rw [sub_self, norm_zero, max_eq_left (by linarith), zero_div]
  · push Not at hfeas
    have hnum_pos : 0 < -⟪a, uNom x⟫ - b := by linarith
    have hnum_eq : -b - ⟪a, uNom x⟫ = -⟪a, uNom x⟫ - b := by ring
    by_cases ha : a = 0
    · simp [ha]
    · rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg
        (div_nonneg (by linarith) (sq_nonneg _)), max_eq_right hnum_pos.le, hnum_eq, sq,
        div_mul_eq_mul_div, mul_div_mul_right _ _ (norm_ne_zero_iff.mpr ha)]

/-- Monotonicity of `halfspacePhi` in the risk tolerance `ε ∈ (0, 1)`: smaller `ε` produces a
smaller right-hand-side threshold (i.e., a larger safety margin). -/
theorem halfspacePhi_mono_eps {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {S_w : Matrix (Fin n) (Fin n) ℝ} (hS : S_w.PosSemidef)
    {ε₁ ε₂ : ℝ} (hε₁ : ε₁ ∈ Set.Ioo 0 1) (hε₂ : ε₂ ∈ Set.Ioo 0 1) (hle : ε₁ ≤ ε₂)
    (α : ℝ) (q : EuclideanSpace ℝ (Fin n)) (r : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    halfspacePhi f S_w ε₁ α q r x ≤ halfspacePhi f S_w ε₂ α q r x := by
  rw [halfspacePhi_eq_cantelli f hS hε₁ α q r x, halfspacePhi_eq_cantelli f hS hε₂ α q r x]
  rcases hle.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have hkappa :=
      (ChanceConstrained.cantelliReliabilityIndex_lt_cantelliReliabilityIndex hε₁ hε₂ hlt).le
    have hmul := mul_le_mul_of_nonneg_right hkappa
      (norm_nonneg ((CFC.sqrt S_w).toEuclideanLin q))
    linarith

/-- Monotonicity of `halfspaceControlSet` in `ε ∈ (0, 1)`: smaller `ε` yields a tighter admissible
control set. -/
theorem halfspaceControlSet_mono_eps {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    {S_w : Matrix (Fin n) (Fin n) ℝ} (hS : S_w.PosSemidef)
    {ε₁ ε₂ : ℝ} (hε₁ : ε₁ ∈ Set.Ioo 0 1) (hε₂ : ε₂ ∈ Set.Ioo 0 1) (hle : ε₁ ≤ ε₂)
    (α : ℝ) (q : EuclideanSpace ℝ (Fin n)) (r : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    halfspaceControlSet f g S_w ε₁ α q r x ⊆ halfspaceControlSet f g S_w ε₂ α q r x :=
  fun _ hu ↦ hu.trans (halfspacePhi_mono_eps f hS hε₁ hε₂ hle α q r x)

/-- Every risk-aware admissible control in `halfspaceControlSet` satisfies the deterministic
risk-neutral barrier constraint `-⟪q, g(x) u⟫ ≤ ⟪q, f x - α • x⟫ + (1 - α) * r`. -/
theorem halfspaceControlSet_subset_det {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    {S_w : Matrix (Fin n) (Fin n) ℝ} (hS : S_w.PosSemidef) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1)
    (α : ℝ) (q : EuclideanSpace ℝ (Fin n)) (r : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    halfspaceControlSet f g S_w ε α q r x ⊆
      {u | -⟪q, (g x).toEuclideanLin u⟫ ≤ ⟪q, f x - α • x⟫ + (1 - α) * r} := by
  intro u hu
  rw [mem_halfspaceControlSet_iff, halfspacePhi_eq_cantelli f hS hε α q r x] at hu
  have hnonneg :
      0 ≤ ChanceConstrained.cantelliReliabilityIndex ε * ‖(CFC.sqrt S_w).toEuclideanLin q‖ :=
    mul_nonneg (ChanceConstrained.cantelliReliabilityIndex_nonneg ε) (norm_nonneg _)
  rw [mem_ofPred_eq]
  linarith

end HalfspaceController

/-! ### Polytopic safe set quadratic programs -/

section PolytopeController

/-- Admissible control polytope `{u | VecLe (-(Qᵀ (g(x) u))) (polytopePhi f S_w ε α Q r x)}` for
the hard-constrained polytopic risk-aware quadratic program. -/
noncomputable def polytopeControlSet {n m p : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (S_w : Matrix (Fin n) (Fin n) ℝ) (ε α : ℝ)
    (Q : Matrix (Fin n) (Fin p) ℝ) (r : EuclideanSpace ℝ (Fin p))
    (x : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin m)) :=
  {u | VecLe (-(Qᵀ.toEuclideanLin ((g x).toEuclideanLin u))) (polytopePhi f S_w ε α Q r x)}

/-- Definitional identity for `polytopeControlSet`. -/
theorem polytopeControlSet_def {n m p : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (S_w : Matrix (Fin n) (Fin n) ℝ) (ε α : ℝ)
    (Q : Matrix (Fin n) (Fin p) ℝ) (r : EuclideanSpace ℝ (Fin p))
    (x : EuclideanSpace ℝ (Fin n)) :
    polytopeControlSet f g S_w ε α Q r x =
      {u | VecLe (-(Qᵀ.toEuclideanLin ((g x).toEuclideanLin u)))
        (polytopePhi f S_w ε α Q r x)} := rfl

/-- Membership characterization for `polytopeControlSet`. -/
@[simp, grind =]
lemma mem_polytopeControlSet_iff {n m p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {S_w : Matrix (Fin n) (Fin n) ℝ} {ε α : ℝ}
    {Q : Matrix (Fin n) (Fin p) ℝ} {r : EuclideanSpace ℝ (Fin p)}
    {x : EuclideanSpace ℝ (Fin n)} {u : EuclideanSpace ℝ (Fin m)} :
    u ∈ polytopeControlSet f g S_w ε α Q r x ↔
      VecLe (-(Qᵀ.toEuclideanLin ((g x).toEuclideanLin u))) (polytopePhi f S_w ε α Q r x) :=
  Iff.rfl

/-- Exact equality between `polytopeControlSet` and componentwise risk-aware CBF admissibility
for `polytopeBarrier Q r`. -/
theorem polytopeControlSet_eq_admissible {n m p : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    {S_w : Matrix (Fin n) (Fin n) ℝ} (hS : S_w.PosSemidef) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1)
    (α : ℝ) (Q : Matrix (Fin n) (Fin p) ℝ) (r : EuclideanSpace ℝ (Fin p))
    (x : EuclideanSpace ℝ (Fin n)) :
    polytopeControlSet f g S_w ε α Q r x =
      {u | IsPolyRiskCBFAdmissible f g S_w ε α (polytopeBarrier Q r) x u} := by
  ext u
  rw [mem_polytopeControlSet_iff, mem_ofPred_eq,
    isPolyRiskCBFAdmissible_polytope_iff hS hε α Q r x u]

/-- Decomposition of `polytopeControlSet` as the finite intersection of its `p` facet half-space
control sets. -/
theorem polytopeControlSet_eq_iInter_halfspaceControlSet {n m p : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (S_w : Matrix (Fin n) (Fin n) ℝ) (ε α : ℝ)
    (Q : Matrix (Fin n) (Fin p) ℝ) (r : EuclideanSpace ℝ (Fin p))
    (x : EuclideanSpace ℝ (Fin n)) :
    polytopeControlSet f g S_w ε α Q r x =
      ⋂ i : Fin p,
        halfspaceControlSet f g S_w ε α (WithLp.toLp 2 fun j ↦ Q j i) (r.ofLp i) x := by
  ext u
  rw [mem_polytopeControlSet_iff, vecLe_iff, mem_iInter]
  refine forall_congr' fun i ↦ ?_
  rw [PiLp.neg_apply, polytopePhi_apply_eq_halfspacePhi, mem_halfspaceControlSet_iff]
  have hcol : (Qᵀ.toEuclideanLin ((g x).toEuclideanLin u)).ofLp i =
      ⟪WithLp.toLp 2 fun j ↦ Q j i, (g x).toEuclideanLin u⟫ := by
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, Matrix.transpose_apply, dotProduct,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [hcol]

/-- Convexity of the polytopic admissible control set `polytopeControlSet`. -/
theorem convex_polytopeControlSet {n m p : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (S_w : Matrix (Fin n) (Fin n) ℝ) (ε α : ℝ)
    (Q : Matrix (Fin n) (Fin p) ℝ) (r : EuclideanSpace ℝ (Fin p))
    (x : EuclideanSpace ℝ (Fin n)) :
    Convex ℝ (polytopeControlSet f g S_w ε α Q r x) := by
  rw [polytopeControlSet_eq_iInter_halfspaceControlSet]
  exact convex_iInter fun i ↦
    convex_halfspaceControlSet f g S_w ε α (WithLp.toLp 2 fun j ↦ Q j i) (r.ofLp i) x

/-- Feasible set of `(u, δ)` pairs for the slack-relaxed polytopic quadratic program. -/
noncomputable def polytopeSlackFeasibleSet {n m p : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (S_w : Matrix (Fin n) (Fin n) ℝ) (ε α : ℝ)
    (Q : Matrix (Fin n) (Fin p) ℝ) (r : EuclideanSpace ℝ (Fin p))
    (x : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin m) × ℝ) :=
  {pair | (∀ i : Fin p,
      -((Qᵀ.toEuclideanLin ((g x).toEuclideanLin pair.1)).ofLp i) ≤
        (polytopePhi f S_w ε α Q r x).ofLp i + pair.2) ∧ 0 ≤ pair.2}

/-- Definitional identity for `polytopeSlackFeasibleSet`. -/
theorem polytopeSlackFeasibleSet_def {n m p : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (S_w : Matrix (Fin n) (Fin n) ℝ) (ε α : ℝ)
    (Q : Matrix (Fin n) (Fin p) ℝ) (r : EuclideanSpace ℝ (Fin p))
    (x : EuclideanSpace ℝ (Fin n)) :
    polytopeSlackFeasibleSet f g S_w ε α Q r x =
      {pair | (∀ i : Fin p,
          -((Qᵀ.toEuclideanLin ((g x).toEuclideanLin pair.1)).ofLp i) ≤
            (polytopePhi f S_w ε α Q r x).ofLp i + pair.2) ∧ 0 ≤ pair.2} := rfl

/-- Membership characterization for `polytopeSlackFeasibleSet`. -/
@[simp, grind =]
lemma mem_polytopeSlackFeasibleSet_iff {n m p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {S_w : Matrix (Fin n) (Fin n) ℝ} {ε α : ℝ}
    {Q : Matrix (Fin n) (Fin p) ℝ} {r : EuclideanSpace ℝ (Fin p)}
    {x : EuclideanSpace ℝ (Fin n)} {pair : EuclideanSpace ℝ (Fin m) × ℝ} :
    pair ∈ polytopeSlackFeasibleSet f g S_w ε α Q r x ↔
      (∀ i : Fin p,
        -((Qᵀ.toEuclideanLin ((g x).toEuclideanLin pair.1)).ofLp i) ≤
          (polytopePhi f S_w ε α Q r x).ofLp i + pair.2) ∧ 0 ≤ pair.2 := Iff.rfl

/-- **Unconditional feasibility of the slack-relaxed polytopic QP**: for every state `x` and
every candidate control `u₀`, choosing an explicit nonnegative slack `δ` yields a feasible pair
`(u₀, δ) ∈ polytopeSlackFeasibleSet`. -/
theorem nonempty_polytopeSlackFeasibleSet {n m p : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (S_w : Matrix (Fin n) (Fin n) ℝ) (ε α : ℝ)
    (Q : Matrix (Fin n) (Fin p) ℝ) (r : EuclideanSpace ℝ (Fin p))
    (x : EuclideanSpace ℝ (Fin n)) (u₀ : EuclideanSpace ℝ (Fin m)) :
    ∃ δ : ℝ, (u₀, δ) ∈ polytopeSlackFeasibleSet f g S_w ε α Q r x := by
  let term : Fin p → ℝ := fun i ↦
    max 0 (-((Qᵀ.toEuclideanLin ((g x).toEuclideanLin u₀)).ofLp i) -
      (polytopePhi f S_w ε α Q r x).ofLp i)
  refine ⟨∑ i : Fin p, term i, ?_⟩
  rw [mem_polytopeSlackFeasibleSet_iff]
  dsimp only
  refine ⟨fun i ↦ ?_, Finset.sum_nonneg fun i _ ↦ le_max_left _ _⟩
  have hi : term i ≤ ∑ j : Fin p, term j :=
    Finset.single_le_sum (f := term) (fun j _ ↦ le_max_left _ _) (Finset.mem_univ i)
  have hmax := le_max_right (0 : ℝ) (-((Qᵀ.toEuclideanLin ((g x).toEuclideanLin u₀)).ofLp i) -
    (polytopePhi f S_w ε α Q r x).ofLp i)
  dsimp only [term] at hi
  linarith

/-- Convexity of the slack-relaxed polytopic feasible set `polytopeSlackFeasibleSet`. -/
theorem convex_polytopeSlackFeasibleSet {n m p : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (S_w : Matrix (Fin n) (Fin n) ℝ) (ε α : ℝ)
    (Q : Matrix (Fin n) (Fin p) ℝ) (r : EuclideanSpace ℝ (Fin p))
    (x : EuclideanSpace ℝ (Fin n)) :
    Convex ℝ (polytopeSlackFeasibleSet f g S_w ε α Q r x) := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  rw [mem_polytopeSlackFeasibleSet_iff] at hp₁ hp₂ ⊢
  refine ⟨fun i ↦ ?_, add_nonneg (mul_nonneg ha hp₁.2) (mul_nonneg hb hp₂.2)⟩
  dsimp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add]
  rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul,
    PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
  have h1 := hp₁.1 i
  have h2 := hp₂.1 i
  calc -(a * ((Qᵀ.toEuclideanLin ((g x).toEuclideanLin p₁.1)).ofLp i) +
          b * ((Qᵀ.toEuclideanLin ((g x).toEuclideanLin p₂.1)).ofLp i))
      = a * (-((Qᵀ.toEuclideanLin ((g x).toEuclideanLin p₁.1)).ofLp i)) +
          b * (-((Qᵀ.toEuclideanLin ((g x).toEuclideanLin p₂.1)).ofLp i)) := by ring
    _ ≤ a * ((polytopePhi f S_w ε α Q r x).ofLp i + p₁.2) +
          b * ((polytopePhi f S_w ε α Q r x).ofLp i + p₂.2) :=
      add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
    _ = (a + b) * (polytopePhi f S_w ε α Q r x).ofLp i + (a * p₁.2 + b * p₂.2) := by ring
    _ = (polytopePhi f S_w ε α Q r x).ofLp i + (a * p₁.2 + b * p₂.2) := by rw [hab, one_mul]

/-- Slack-regularized quadratic objective `‖u - uNom x‖ ^ 2 + ρ * δ` for relaxed controller
synthesis. -/
noncomputable def qpSlackObj {n m : ℕ}
    (uNom : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (pair : EuclideanSpace ℝ (Fin m) × ℝ) : ℝ :=
  ‖pair.1 - uNom x‖ ^ 2 + ρ * pair.2

/-- Definitional identity for `qpSlackObj`. -/
theorem qpSlackObj_def {n m : ℕ}
    (uNom : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    qpSlackObj uNom ρ x = fun pair ↦ ‖pair.1 - uNom x‖ ^ 2 + ρ * pair.2 := rfl

/-- Pointwise evaluation of `qpSlackObj`. -/
@[simp, grind =]
lemma qpSlackObj_apply {n m : ℕ}
    (uNom : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (pair : EuclideanSpace ℝ (Fin m) × ℝ) :
    qpSlackObj uNom ρ x pair = ‖pair.1 - uNom x‖ ^ 2 + ρ * pair.2 := rfl

/-- Convexity of the slack-regularized quadratic objective `qpSlackObj uNom ρ x` on `Set.univ`
for every `ρ : ℝ`. -/
theorem convexOn_qpSlackObj {n m : ℕ}
    (uNom : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ConvexOn ℝ Set.univ (qpSlackObj uNom ρ x) := by
  refine ⟨convex_univ, fun p₁ _ p₂ _ a b ha hb hab ↦ ?_⟩
  simp only [qpSlackObj_apply, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul]
  have hnorm := norm_sub_sq_convex_comb p₁.1 p₂.1 (uNom x) ha hb hab
  linarith [show ρ * (a * p₁.2 + b * p₂.2) = a * (ρ * p₁.2) + b * (ρ * p₂.2) by ring]

/-- Zero-slack equivalence: `(u, 0)` is feasible in `polytopeSlackFeasibleSet` if and only if
`u` is feasible in the hard-constrained `polytopeControlSet`. -/
theorem mem_polytopeSlackFeasibleSet_zero_iff {n m p : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (S_w : Matrix (Fin n) (Fin n) ℝ) (ε α : ℝ)
    (Q : Matrix (Fin n) (Fin p) ℝ) (r : EuclideanSpace ℝ (Fin p))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    (u, 0) ∈ polytopeSlackFeasibleSet f g S_w ε α Q r x ↔
      u ∈ polytopeControlSet f g S_w ε α Q r x := by
  rw [mem_polytopeSlackFeasibleSet_iff, mem_polytopeControlSet_iff, vecLe_iff]
  simp only [add_zero, le_refl, and_true, PiLp.neg_apply]

end PolytopeController

/-! ### Ellipsoidal safe set QCQPs and semidefinite programming reformulation -/

section EllipsoidController

/-- Quadratic left-hand side `ūᵀ H̄(x) ū + q̄(x)ᵀ ū + r̄(x)` of the ellipsoidal risk-aware barrier
constraint. -/
noncomputable def ellipsoidQCQPLhs {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (S_w : Matrix (Fin n) (Fin n) ℝ) (ε α : ℝ)
    (E : Matrix (Fin n) (Fin n) ℝ) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    (v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪ellipsoidAugControl u v, (ellipsoidHBar g E x).toEuclideanLin (ellipsoidAugControl u v)⟫ +
    ⟪ellipsoidQBar f g S_w ε E x, ellipsoidAugControl u v⟫ +
    ellipsoidRBar f S_w ε α E r x

/-- Definitional identity for `ellipsoidQCQPLhs`. -/
theorem ellipsoidQCQPLhs_def {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (S_w : Matrix (Fin n) (Fin n) ℝ) (ε α : ℝ)
    (E : Matrix (Fin n) (Fin n) ℝ) (r : ℝ) :
    ellipsoidQCQPLhs f g S_w ε α E r = fun x u v ↦
      ⟪ellipsoidAugControl u v, (ellipsoidHBar g E x).toEuclideanLin (ellipsoidAugControl u v)⟫ +
        ⟪ellipsoidQBar f g S_w ε E x, ellipsoidAugControl u v⟫ +
        ellipsoidRBar f S_w ε α E r x := rfl

/-- Pointwise evaluation of `ellipsoidQCQPLhs`. -/
@[simp, grind =]
lemma ellipsoidQCQPLhs_apply {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (S_w : Matrix (Fin n) (Fin n) ℝ) (ε α : ℝ)
    (E : Matrix (Fin n) (Fin n) ℝ) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    (v : EuclideanSpace ℝ (Fin n)) :
    ellipsoidQCQPLhs f g S_w ε α E r x u v =
      ⟪ellipsoidAugControl u v, (ellipsoidHBar g E x).toEuclideanLin (ellipsoidAugControl u v)⟫ +
        ⟪ellipsoidQBar f g S_w ε E x, ellipsoidAugControl u v⟫ +
        ellipsoidRBar f S_w ε α E r x := rfl

private lemma ellipsoidAugControl_add {m n : ℕ}
    (u₁ u₂ : EuclideanSpace ℝ (Fin m)) (v₁ v₂ : EuclideanSpace ℝ (Fin n)) :
    ellipsoidAugControl (u₁ + u₂) (v₁ + v₂) =
      ellipsoidAugControl u₁ v₁ + ellipsoidAugControl u₂ v₂ := by
  ext (i | j) <;> simp

private lemma ellipsoidAugControl_smul {m n : ℕ} (a : ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin n)) :
    ellipsoidAugControl (a • u) (a • v) = a • ellipsoidAugControl u v := by
  ext (i | j) <;> simp

private lemma ellipsoidQCQPLhs_convex_comb {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (S_w : Matrix (Fin n) (Fin n) ℝ) (ε α : ℝ)
    {E : Matrix (Fin n) (Fin n) ℝ} (hE : E.PosSemidef) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin n))
    (u₁ u₂ : EuclideanSpace ℝ (Fin m)) (v₁ v₂ : EuclideanSpace ℝ (Fin n))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ellipsoidQCQPLhs f g S_w ε α E r x (a • u₁ + b • u₂) (a • v₁ + b • v₂) ≤
      a * ellipsoidQCQPLhs f g S_w ε α E r x u₁ v₁ +
        b * ellipsoidQCQPLhs f g S_w ε α E r x u₂ v₂ := by
  rw [ellipsoidQCQPLhs_apply, ellipsoidQCQPLhs_apply, ellipsoidQCQPLhs_apply,
    inner_ellipsoidAugControl_ellipsoidHBar, inner_ellipsoidAugControl_ellipsoidHBar,
    inner_ellipsoidAugControl_ellipsoidHBar,
    ← ChanceConstrained.norm_sqrt_toEuclideanLin_sq hE,
    ← ChanceConstrained.norm_sqrt_toEuclideanLin_sq hE,
    ← ChanceConstrained.norm_sqrt_toEuclideanLin_sq hE]
  have hlin_sqrt :
      (CFC.sqrt E).toEuclideanLin ((g x).toEuclideanLin (a • u₁ + b • u₂)) =
        a • (CFC.sqrt E).toEuclideanLin ((g x).toEuclideanLin u₁) +
          b • (CFC.sqrt E).toEuclideanLin ((g x).toEuclideanLin u₂) := by
    rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul]
  have hquad :
      ‖(CFC.sqrt E).toEuclideanLin ((g x).toEuclideanLin (a • u₁ + b • u₂))‖ ^ 2 ≤
        a * ‖(CFC.sqrt E).toEuclideanLin ((g x).toEuclideanLin u₁)‖ ^ 2 +
          b * ‖(CFC.sqrt E).toEuclideanLin ((g x).toEuclideanLin u₂)‖ ^ 2 := by
    have h0 := norm_sub_sq_convex_comb
      ((CFC.sqrt E).toEuclideanLin ((g x).toEuclideanLin u₁))
      ((CFC.sqrt E).toEuclideanLin ((g x).toEuclideanLin u₂)) 0 ha hb hab
    simpa only [sub_zero, ← hlin_sqrt] using h0
  have hqbar :
      ⟪ellipsoidQBar f g S_w ε E x, ellipsoidAugControl (a • u₁ + b • u₂) (a • v₁ + b • v₂)⟫ =
        a * ⟪ellipsoidQBar f g S_w ε E x, ellipsoidAugControl u₁ v₁⟫ +
          b * ⟪ellipsoidQBar f g S_w ε E x, ellipsoidAugControl u₂ v₂⟫ := by
    rw [ellipsoidAugControl_add, ellipsoidAugControl_smul, ellipsoidAugControl_smul,
      inner_add_right, inner_smul_right, inner_smul_right]
  have hrbar :
      ellipsoidRBar f S_w ε α E r x =
        a * ellipsoidRBar f S_w ε α E r x + b * ellipsoidRBar f S_w ε α E r x := by
    calc ellipsoidRBar f S_w ε α E r x
        = (a + b) * ellipsoidRBar f S_w ε α E r x := by rw [hab, one_mul]
      _ = a * ellipsoidRBar f S_w ε α E r x + b * ellipsoidRBar f S_w ε α E r x := by ring
  linarith

/-- Feasible set of `(u, v)` pairs for the hard-constrained ellipsoidal QCQP. -/
noncomputable def ellipsoidControlSet {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (S_w : Matrix (Fin n) (Fin n) ℝ) (ε α : ℝ)
    (E : Matrix (Fin n) (Fin n) ℝ) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :=
  {pair | ellipsoidQCQPLhs f g S_w ε α E r x pair.1 pair.2 ≤ 0 ∧
    ∀ k : Fin n ⊕ Fin n,
      (ellipsoidABar g E x *ᵥ (ellipsoidAugControl pair.1 pair.2).ofLp) k ≤ 0}

/-- Definitional identity for `ellipsoidControlSet`. -/
theorem ellipsoidControlSet_def {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (S_w : Matrix (Fin n) (Fin n) ℝ) (ε α : ℝ)
    (E : Matrix (Fin n) (Fin n) ℝ) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ellipsoidControlSet f g S_w ε α E r x =
      {pair | ellipsoidQCQPLhs f g S_w ε α E r x pair.1 pair.2 ≤ 0 ∧
        ∀ k : Fin n ⊕ Fin n,
          (ellipsoidABar g E x *ᵥ (ellipsoidAugControl pair.1 pair.2).ofLp) k ≤ 0} := rfl

/-- Membership characterization for `ellipsoidControlSet`. -/
@[simp, grind =]
lemma mem_ellipsoidControlSet_iff {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {S_w : Matrix (Fin n) (Fin n) ℝ} {ε α : ℝ}
    {E : Matrix (Fin n) (Fin n) ℝ} {r : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {pair : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)} :
    pair ∈ ellipsoidControlSet f g S_w ε α E r x ↔
      ellipsoidQCQPLhs f g S_w ε α E r x pair.1 pair.2 ≤ 0 ∧
        ∀ k : Fin n ⊕ Fin n,
          (ellipsoidABar g E x *ᵥ (ellipsoidAugControl pair.1 pair.2).ofLp) k ≤ 0 := Iff.rfl

/-- Every feasible pair `(u, v) ∈ ellipsoidControlSet` yields a risk-aware CBF admissible control
input `u` for the ellipsoidal barrier `ellipsoidBarrier E r`. -/
theorem ellipsoidControlSet_imp_admissible {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {S_w : Matrix (Fin n) (Fin n) ℝ} (hS : S_w.PosSemidef) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1)
    (α : ℝ) {E : Matrix (Fin n) (Fin n) ℝ} (hE : E.IsSymm) (r : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} {pair : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)}
    (hmem : pair ∈ ellipsoidControlSet f g S_w ε α E r x) :
    IsRiskCBFAdmissible f g S_w ε α (ellipsoidBarrier E r) x pair.1 :=
  isRiskCBFAdmissible_ellipsoid_of_qcqp hS hε α hE r x pair.1 pair.2 hmem.1 hmem.2

/-- Convexity of the ellipsoidal QCQP feasible set `ellipsoidControlSet` whenever `E` is positive
semidefinite. -/
theorem convex_ellipsoidControlSet {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (S_w : Matrix (Fin n) (Fin n) ℝ) (ε α : ℝ)
    {E : Matrix (Fin n) (Fin n) ℝ} (hE : E.PosSemidef) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    Convex ℝ (ellipsoidControlSet f g S_w ε α E r x) := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  rw [mem_ellipsoidControlSet_iff] at hp₁ hp₂ ⊢
  dsimp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add]
  refine ⟨?_, fun k ↦ ?_⟩
  · have hconv := ellipsoidQCQPLhs_convex_comb f g S_w ε α hE r x p₁.1 p₂.1 p₁.2 p₂.2 ha hb hab
    linarith [mul_nonpos_of_nonneg_of_nonpos ha hp₁.1, mul_nonpos_of_nonneg_of_nonpos hb hp₂.1]
  · have haug : (ellipsoidAugControl (a • p₁.1 + b • p₂.1) (a • p₁.2 + b • p₂.2)).ofLp =
        a • (ellipsoidAugControl p₁.1 p₁.2).ofLp + b • (ellipsoidAugControl p₂.1 p₂.2).ofLp := by
      rw [ellipsoidAugControl_add, ellipsoidAugControl_smul, ellipsoidAugControl_smul]; rfl
    rw [haug, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    linarith [mul_nonpos_of_nonneg_of_nonpos ha (hp₁.2 k),
      mul_nonpos_of_nonneg_of_nonpos hb (hp₂.2 k)]

/-- Feasible set of `(u, v, δ)` triples for the slack-relaxed ellipsoidal QCQP. -/
noncomputable def ellipsoidSlackFeasibleSet {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (S_w : Matrix (Fin n) (Fin n) ℝ) (ε α : ℝ)
    (E : Matrix (Fin n) (Fin n) ℝ) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) × ℝ) :=
  {triple | ellipsoidQCQPLhs f g S_w ε α E r x triple.1 triple.2.1 ≤ triple.2.2 ∧
    (∀ k : Fin n ⊕ Fin n,
      (ellipsoidABar g E x *ᵥ (ellipsoidAugControl triple.1 triple.2.1).ofLp) k ≤ 0) ∧
    0 ≤ triple.2.2}

/-- Definitional identity for `ellipsoidSlackFeasibleSet`. -/
theorem ellipsoidSlackFeasibleSet_def {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (S_w : Matrix (Fin n) (Fin n) ℝ) (ε α : ℝ)
    (E : Matrix (Fin n) (Fin n) ℝ) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ellipsoidSlackFeasibleSet f g S_w ε α E r x =
      {triple | ellipsoidQCQPLhs f g S_w ε α E r x triple.1 triple.2.1 ≤ triple.2.2 ∧
        (∀ k : Fin n ⊕ Fin n,
          (ellipsoidABar g E x *ᵥ (ellipsoidAugControl triple.1 triple.2.1).ofLp) k ≤ 0) ∧
        0 ≤ triple.2.2} := rfl

/-- Membership characterization for `ellipsoidSlackFeasibleSet`. -/
@[simp, grind =]
lemma mem_ellipsoidSlackFeasibleSet_iff {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {S_w : Matrix (Fin n) (Fin n) ℝ} {ε α : ℝ}
    {E : Matrix (Fin n) (Fin n) ℝ} {r : ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    {triple : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) × ℝ} :
    triple ∈ ellipsoidSlackFeasibleSet f g S_w ε α E r x ↔
      ellipsoidQCQPLhs f g S_w ε α E r x triple.1 triple.2.1 ≤ triple.2.2 ∧
        (∀ k : Fin n ⊕ Fin n,
          (ellipsoidABar g E x *ᵥ (ellipsoidAugControl triple.1 triple.2.1).ofLp) k ≤ 0) ∧
        0 ≤ triple.2.2 := Iff.rfl

/-- **Unconditional feasibility of the slack-relaxed ellipsoidal QCQP**: for every state `x`,
`(0, 0, max 0 (ellipsoidRBar f S_w ε α E r x))` belongs to `ellipsoidSlackFeasibleSet`. -/
theorem nonempty_ellipsoidSlackFeasibleSet {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (S_w : Matrix (Fin n) (Fin n) ℝ) (ε α : ℝ)
    (E : Matrix (Fin n) (Fin n) ℝ) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (ellipsoidSlackFeasibleSet f g S_w ε α E r x).Nonempty := by
  refine ⟨(0, 0, max 0 (ellipsoidRBar f S_w ε α E r x)), ?_⟩
  rw [mem_ellipsoidSlackFeasibleSet_iff]
  have haug : ellipsoidAugControl (0 : EuclideanSpace ℝ (Fin m)) (0 : EuclideanSpace ℝ (Fin n)) =
      0 := by
    ext (i | j) <;> simp
  refine ⟨?_, fun k ↦ ?_, le_max_left _ _⟩
  · rw [ellipsoidQCQPLhs_apply, haug, map_zero, inner_zero_left, inner_zero_right,
      zero_add, zero_add]
    exact le_max_right _ _
  · rw [haug, WithLp.ofLp_zero, Matrix.mulVec_zero, Pi.zero_apply]

/-- Convexity of the slack-relaxed ellipsoidal feasible set `ellipsoidSlackFeasibleSet` whenever
`E` is positive semidefinite. -/
theorem convex_ellipsoidSlackFeasibleSet {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (S_w : Matrix (Fin n) (Fin n) ℝ) (ε α : ℝ)
    {E : Matrix (Fin n) (Fin n) ℝ} (hE : E.PosSemidef) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    Convex ℝ (ellipsoidSlackFeasibleSet f g S_w ε α E r x) := by
  intro t₁ ht₁ t₂ ht₂ a b ha hb hab
  rw [mem_ellipsoidSlackFeasibleSet_iff] at ht₁ ht₂ ⊢
  dsimp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
  refine ⟨?_, fun k ↦ ?_, add_nonneg (mul_nonneg ha ht₁.2.2) (mul_nonneg hb ht₂.2.2)⟩
  · have hconv := ellipsoidQCQPLhs_convex_comb f g S_w ε α hE r x t₁.1 t₂.1 t₁.2.1 t₂.2.1 ha hb hab
    linarith [mul_le_mul_of_nonneg_left ht₁.1 ha, mul_le_mul_of_nonneg_left ht₂.1 hb]
  · have haug :
        (ellipsoidAugControl (a • t₁.1 + b • t₂.1) (a • t₁.2.1 + b • t₂.2.1)).ofLp =
          a • (ellipsoidAugControl t₁.1 t₁.2.1).ofLp +
            b • (ellipsoidAugControl t₂.1 t₂.2.1).ofLp := by
      rw [ellipsoidAugControl_add, ellipsoidAugControl_smul, ellipsoidAugControl_smul]; rfl
    rw [haug, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    linarith [mul_nonpos_of_nonneg_of_nonpos ha (ht₁.2.1 k),
      mul_nonpos_of_nonneg_of_nonpos hb (ht₂.2.1 k)]

/-- Zero-slack equivalence: `(u, v, 0)` belongs to `ellipsoidSlackFeasibleSet` if and only if
`(u, v)` belongs to the hard-constrained `ellipsoidControlSet`. -/
theorem mem_ellipsoidSlackFeasibleSet_zero_iff {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (S_w : Matrix (Fin n) (Fin n) ℝ) (ε α : ℝ)
    (E : Matrix (Fin n) (Fin n) ℝ) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    (v : EuclideanSpace ℝ (Fin n)) :
    (u, v, 0) ∈ ellipsoidSlackFeasibleSet f g S_w ε α E r x ↔
      (u, v) ∈ ellipsoidControlSet f g S_w ε α E r x := by
  rw [mem_ellipsoidSlackFeasibleSet_iff, mem_ellipsoidControlSet_iff]
  simp only [le_refl, and_true]

/-- Arrowhead block matrix `[[I_d, y], [yᵀ, s]]` representing the second-order cone constraint
`‖y‖ ^ 2 ≤ s` as a linear matrix inequality. -/
def arrowLMI {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℝ :=
  Matrix.fromBlocks 1 (Matrix.of fun i _ ↦ y.ofLp i) (Matrix.of fun _ j ↦ y.ofLp j)
    (Matrix.of fun _ _ ↦ s)

/-- Definitional identity for `arrowLMI`. -/
theorem arrowLMI_def {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    arrowLMI y s =
      Matrix.fromBlocks 1 (Matrix.of fun i _ ↦ y.ofLp i) (Matrix.of fun _ j ↦ y.ofLp j)
        (Matrix.of fun _ _ ↦ s) := rfl

/-- Top-left block entry of `arrowLMI`. -/
@[simp, grind =]
lemma arrowLMI_inl_inl {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) (s : ℝ) (i j : Fin d) :
    arrowLMI y s (.inl i) (.inl j) = (1 : Matrix (Fin d) (Fin d) ℝ) i j := rfl

/-- Top-right block entry of `arrowLMI`. -/
@[simp, grind =]
lemma arrowLMI_inl_inr {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) (s : ℝ) (i : Fin d) (u : Unit) :
    arrowLMI y s (.inl i) (.inr u) = y.ofLp i := rfl

/-- Bottom-left block entry of `arrowLMI`. -/
@[simp, grind =]
lemma arrowLMI_inr_inl {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) (s : ℝ) (u : Unit) (j : Fin d) :
    arrowLMI y s (.inr u) (.inl j) = y.ofLp j := rfl

/-- Bottom-right block entry of `arrowLMI`. -/
@[simp, grind =]
lemma arrowLMI_inr_inr {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) (s : ℝ) (u v : Unit) :
    arrowLMI y s (.inr u) (.inr v) = s := rfl

private lemma unit_matrix_posSemidef_iff (M : Matrix Unit Unit ℝ) :
    M.PosSemidef ↔ 0 ≤ M () () := by
  refine ⟨fun hM ↦ ?_, fun h0 ↦ ?_⟩
  · have h := hM.dotProduct_mulVec_nonneg (fun _ ↦ 1)
    simpa [dotProduct, Matrix.mulVec] using h
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun z ↦ ?_
    · ext i j
      cases i; cases j
      simp
    · have hprod : star z ⬝ᵥ M *ᵥ z = M () () * z () ^ 2 := by
        simp [dotProduct, Matrix.mulVec]; ring
      rw [hprod]
      exact mul_nonneg h0 (sq_nonneg _)

/-- **Schur-complement arrowhead LMI equivalence**: the `(d + 1) × (d + 1)` symmetric block
matrix `arrowLMI y s` is positive semidefinite if and only if `‖y‖ ^ 2 ≤ s`. -/
theorem arrowLMI_posSemidef_iff {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    (arrowLMI y s).PosSemidef ↔ ‖y‖ ^ 2 ≤ s := by
  let B : Matrix (Fin d) Unit ℝ := Matrix.of fun i _ ↦ y.ofLp i
  let D : Matrix Unit Unit ℝ := Matrix.of fun _ _ ↦ s
  have : Invertible (1 : Matrix (Fin d) (Fin d) ℝ) := invertibleOne
  have hblocks : arrowLMI y s = Matrix.fromBlocks 1 B Bᴴ D := by
    ext (i | i) (j | j) <;> simp [B, D]
  rw [hblocks, Matrix.PosDef.fromBlocks₁₁ B D Matrix.PosDef.one, inv_one, Matrix.mul_one,
    unit_matrix_posSemidef_iff]
  have hentry : (D - Bᴴ * B) () () = s - ‖y‖ ^ 2 := by
    rw [Matrix.sub_apply, Matrix.mul_apply, ← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    simp [B, D, sq]
  rw [hentry]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Epigraph LMI reformulation of the slack-regularized quadratic control objective
`‖u - uNom x‖ ^ 2 + ρ * δ ≤ t`. -/
theorem arrowLMI_controlObj_posSemidef_iff {n m : ℕ}
    (uNom : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) (δ t : ℝ) :
    qpSlackObj uNom ρ x (u, δ) ≤ t ↔
      (arrowLMI (u - uNom x) (t - ρ * δ)).PosSemidef := by
  rw [qpSlackObj_apply, arrowLMI_posSemidef_iff]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Schur-complement LMI reformulation of the quadratic ellipsoidal barrier constraint
`ellipsoidQCQPLhs f g S_w ε α E r x u v ≤ δ` when `E` is positive semidefinite. -/
theorem arrowLMI_ellipsoidQCQP_posSemidef_iff {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (S_w : Matrix (Fin n) (Fin n) ℝ) (ε α : ℝ)
    {E : Matrix (Fin n) (Fin n) ℝ} (hE : E.PosSemidef) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    (v : EuclideanSpace ℝ (Fin n)) (δ : ℝ) :
    ellipsoidQCQPLhs f g S_w ε α E r x u v ≤ δ ↔
      (arrowLMI ((CFC.sqrt E).toEuclideanLin ((g x).toEuclideanLin u))
        (δ - ⟪ellipsoidQBar f g S_w ε E x, ellipsoidAugControl u v⟫ -
          ellipsoidRBar f S_w ε α E r x)).PosSemidef := by
  rw [ellipsoidQCQPLhs_apply, inner_ellipsoidAugControl_ellipsoidHBar,
    ← ChanceConstrained.norm_sqrt_toEuclideanLin_sq hE, arrowLMI_posSemidef_iff]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- **SDP reformulation of the hard-constrained ellipsoidal QCQP**: feasibility of `(u, v)` in
`ellipsoidControlSet` is equivalent to the `CFC.sqrt E` arrowhead LMI together with the linear
epigraph constraint `Ā(x) ū ≤ 0` and the quadratic worst-case $\mathrm{CVaR}$ SDP value of
`ellipsoidRBar`. -/
theorem ellipsoidQCQP_sdp_iff {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    {S_w : Matrix (Fin n) (Fin n) ℝ} (hS : S_w.PosSemidef) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1)
    (α : ℝ) {E : Matrix (Fin n) (Fin n) ℝ} (hE : E.PosSemidef) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    (v : EuclideanSpace ℝ (Fin n)) :
    (u, v) ∈ ellipsoidControlSet f g S_w ε α E r x ↔
      ((arrowLMI ((CFC.sqrt E).toEuclideanLin ((g x).toEuclideanLin u))
        (-⟪ellipsoidQBar f g S_w ε E x, ellipsoidAugControl u v⟫ -
          (sInf {val : ℝ | ∃ (β : ℝ) (N : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ),
            IsQuadCVaRSDPFeasible E (E.toEuclideanLin (f x)) 0 β N ∧
              β + ε⁻¹ * (secondMomentMatrix 0 S_w * N).trace = val} +
            ⟪f x, E.toEuclideanLin (f x)⟫ - r -
            α * (⟪x, E.toEuclideanLin x⟫ - r)))).PosSemidef ∧
        ∀ k : Fin n ⊕ Fin n,
          (ellipsoidABar g E x *ᵥ (ellipsoidAugControl u v).ofLp) k ≤ 0) := by
  have hEsymm : E.IsSymm := Matrix.isHermitian_iff_isSymm.mp hE.isHermitian
  rw [mem_ellipsoidControlSet_iff,
    arrowLMI_ellipsoidQCQP_posSemidef_iff f g S_w ε α hE r x u v 0,
    ellipsoidRBar_eq_sInf_sdp f hS hε α hEsymm r x, zero_sub]

/-- **SDP reformulation of the slack-relaxed ellipsoidal QCQP**: epigraph feasibility
`qpSlackObj uNom ρ x (u, δ) ≤ t` together with `(u, v, δ) ∈ ellipsoidSlackFeasibleSet` is
equivalent to the objective arrowhead LMI, the `CFC.sqrt E` constraint arrowhead LMI with
SDP-represented `ellipsoidRBar`, the linear epigraph inequality `Ā(x) ū ≤ 0`, and `0 ≤ δ`. -/
theorem ellipsoidSlackQCQP_sdp_iff {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    {S_w : Matrix (Fin n) (Fin n) ℝ} (hS : S_w.PosSemidef) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1)
    (α : ℝ) {E : Matrix (Fin n) (Fin n) ℝ} (hE : E.PosSemidef) (r : ℝ)
    (uNom : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    (v : EuclideanSpace ℝ (Fin n)) (δ t : ℝ) :
    (qpSlackObj uNom ρ x (u, δ) ≤ t ∧
      (u, v, δ) ∈ ellipsoidSlackFeasibleSet f g S_w ε α E r x) ↔
    ((arrowLMI (u - uNom x) (t - ρ * δ)).PosSemidef ∧
      (arrowLMI ((CFC.sqrt E).toEuclideanLin ((g x).toEuclideanLin u))
        (δ - ⟪ellipsoidQBar f g S_w ε E x, ellipsoidAugControl u v⟫ -
          (sInf {val : ℝ | ∃ (β : ℝ) (N : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ),
            IsQuadCVaRSDPFeasible E (E.toEuclideanLin (f x)) 0 β N ∧
              β + ε⁻¹ * (secondMomentMatrix 0 S_w * N).trace = val} +
            ⟪f x, E.toEuclideanLin (f x)⟫ - r -
            α * (⟪x, E.toEuclideanLin x⟫ - r)))).PosSemidef ∧
      (∀ k : Fin n ⊕ Fin n,
        (ellipsoidABar g E x *ᵥ (ellipsoidAugControl u v).ofLp) k ≤ 0) ∧
      0 ≤ δ) := by
  have hEsymm : E.IsSymm := Matrix.isHermitian_iff_isSymm.mp hE.isHermitian
  rw [arrowLMI_controlObj_posSemidef_iff uNom ρ x u δ t,
    mem_ellipsoidSlackFeasibleSet_iff,
    arrowLMI_ellipsoidQCQP_posSemidef_iff f g S_w ε α hE r x u v δ,
    ellipsoidRBar_eq_sInf_sdp f hS hε α hEsymm r x]

end EllipsoidController

end Papers.arxiv_2308_14265
