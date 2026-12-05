module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurii Nesterov, "Primal subgradient methods
   with predefined stepsizes", arXiv:2311.13838 (v1), https://arxiv.org/abs/2311.13838v1. Original
   paper copyright (c) 2023 Yurii Nesterov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import Papers.arxiv_2311_13838.DualStep
public import Papers.arxiv_2311_13838.DivergenceDelay
public import PaperLib.Optimization.Minimax.SionMinimax

/-!
# Approximating Lagrange Multipliers

Sections 6 and 7 of Yurii Nesterov, *Primal subgradient methods with predefined stepsizes*
(`arXiv:2311.13838v1`), formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2311_13838.nonnegOrthant`, `Papers.arxiv_2311_13838.feasibleSet`,
  `Papers.arxiv_2311_13838.lagrangian`, `Papers.arxiv_2311_13838.dualFunc`,
  `Papers.arxiv_2311_13838.sSup_dualFunc_eq_sInf_feasibleSet`: functionally constrained problem
  `(6.1)`, Lagrangian, dual objective, weak duality, and Sion
  zero-duality-gap theorem `(6.4)`.
- `Papers.arxiv_2311_13838.linHalfspace`, `Papers.arxiv_2311_13838.singleConstProj`,
  `Papers.arxiv_2311_13838.IsSingleConstKKT`, `Papers.arxiv_2311_13838.IsMethodSGM3Traj`,
  `methodSGM3_main`: linearized-constraint Bregman projection `(6.7)`, KKT characterization
  `(6.8)`, switching method
  `(6.9)`, and Theorem 4.
- `Papers.arxiv_2311_13838.eq_zero_and_nonneg_of_isSingleConstKKT_of_ne`,
  `Papers.arxiv_2311_13838.dualStep_mul_norm_ge_step`,
  `Papers.arxiv_2311_13838.IsMethodSGM4Traj`, `Papers.arxiv_2311_13838.methodSGM4_main`:
  infeasibility motivation, dual-step lower bound `(7.2)`, fixed-step
  switching subgradient method `(7.1)`, and Theorem 5.

## Source correspondence

- `main.tex`, Sections 6 and 7 (lines 991–1334).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_13838

open Filter Finset Optimization Set
open scoped InnerProductSpace Topology

/-! ### Constrained optimization problem `(6.1)`, Lagrangian, and Sion zero duality gap `(6.4)` -/

section DualConeDefs

/-- Nonnegative dual orthant `{λ : Fin m → ℝ | ∀ i, 0 ≤ λ_i}`. -/
def nonnegOrthant (m : ℕ) : Set (Fin m → ℝ) := {lam : Fin m → ℝ | ∀ i : Fin m, 0 ≤ lam i}

/-- Definitional unfolding of `nonnegOrthant`. -/
theorem nonnegOrthant_def (m : ℕ) :
    nonnegOrthant m = {lam : Fin m → ℝ | ∀ i : Fin m, 0 ≤ lam i} := by rfl

/-- Membership characterization for `nonnegOrthant`. -/
@[simp, grind =]
theorem mem_nonnegOrthant_iff {m : ℕ} {lam : Fin m → ℝ} :
    lam ∈ nonnegOrthant m ↔ ∀ i : Fin m, 0 ≤ lam i := by rfl

private lemma convex_nonnegOrthant (m : ℕ) : Convex ℝ (nonnegOrthant m) :=
  fun _ h₁ _ h₂ _ _ ha hb _ i ↦ add_nonneg (mul_nonneg ha (h₁ i)) (mul_nonneg hb (h₂ i))

end DualConeDefs

section ConstrainedDefs

variable {E : Type*}

/-- Functionally constrained feasible set `{x ∈ Q | ∀ i, f_i(x) ≤ 0}`. -/
def feasibleSet {m : ℕ} (Q : Set E) (f : Fin m → E → ℝ) : Set E :=
  {x ∈ Q | ∀ i : Fin m, f i x ≤ 0}

/-- Definitional unfolding of `feasibleSet`. -/
theorem feasibleSet_def {m : ℕ} (Q : Set E) (f : Fin m → E → ℝ) :
    feasibleSet Q f = {x ∈ Q | ∀ i : Fin m, f i x ≤ 0} := by rfl

/-- Membership characterization for `feasibleSet`. -/
@[simp, grind =]
theorem mem_feasibleSet_iff {m : ℕ} {Q : Set E} {f : Fin m → E → ℝ} {x : E} :
    x ∈ feasibleSet Q f ↔ x ∈ Q ∧ ∀ i : Fin m, f i x ≤ 0 := by rfl

/-- Lagrangian function `f_0(x) + ∑_{i=1}^m λ_i f_i(x)`. -/
def lagrangian {m : ℕ} (f0 : E → ℝ) (f : Fin m → E → ℝ) (x : E) (lam : Fin m → ℝ) : ℝ :=
  f0 x + ∑ i : Fin m, lam i * f i x

/-- Pointwise evaluation of `lagrangian`. -/
@[simp, grind =]
theorem lagrangian_def {m : ℕ} (f0 : E → ℝ) (f : Fin m → E → ℝ) (x : E) (lam : Fin m → ℝ) :
    lagrangian f0 f x lam = f0 x + ∑ i : Fin m, lam i * f i x := by rfl

/-- Lagrangian dual objective `φ(λ) = inf_{x ∈ Q} L(x, λ)`. -/
noncomputable def dualFunc {m : ℕ} (Q : Set E) (f0 : E → ℝ) (f : Fin m → E → ℝ)
    (lam : Fin m → ℝ) : ℝ :=
  sInf ((fun x ↦ lagrangian f0 f x lam) '' Q)

/-- Pointwise evaluation of `dualFunc`. -/
theorem dualFunc_def {m : ℕ} (Q : Set E) (f0 : E → ℝ) (f : Fin m → E → ℝ) (lam : Fin m → ℝ) :
    dualFunc Q f0 f lam = sInf ((fun x ↦ lagrangian f0 f x lam) '' Q) := by rfl

/-- Lower-bound property `dualFunc Q f0 f lam ≤ lagrangian f0 f x lam` for `x ∈ Q`. -/
theorem dualFunc_le_lagrangian {m : ℕ} {Q : Set E} {f0 : E → ℝ} {f : Fin m → E → ℝ} {x : E}
    {lam : Fin m → ℝ} (hx : x ∈ Q) (hbdd : BddBelow ((fun z ↦ lagrangian f0 f z lam) '' Q)) :
    dualFunc Q f0 f lam ≤ lagrangian f0 f x lam := csInf_le hbdd ⟨x, hx, rfl⟩

/-- Weak duality `dualFunc Q f0 f lam ≤ f0 x` for feasible `x` and nonnegative `lam`. -/
theorem dualFunc_le_of_mem_feasibleSet {m : ℕ} {Q : Set E} {f0 : E → ℝ} {f : Fin m → E → ℝ}
    {x : E} {lam : Fin m → ℝ} (hx : x ∈ feasibleSet Q f) (hlam : lam ∈ nonnegOrthant m)
    (hbdd : BddBelow ((fun z ↦ lagrangian f0 f z lam) '' Q)) :
    dualFunc Q f0 f lam ≤ f0 x := by
  have hnp : ∑ i : Fin m, lam i * f i x ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hlam i) (hx.2 i)
  have hle := dualFunc_le_lagrangian hx.1 hbdd
  rw [lagrangian_def] at hle; linarith

end ConstrainedDefs

section ConstrainedTopology

variable {E : Type*} [TopologicalSpace E]

private lemma continuousOn_lagrangian {m : ℕ} {Q : Set E} {f0 : E → ℝ} {f : Fin m → E → ℝ}
    (hf0 : ContinuousOn f0 Q) (hf : ∀ i : Fin m, ContinuousOn (f i) Q) (lam : Fin m → ℝ) :
    ContinuousOn (fun x ↦ lagrangian f0 f x lam) Q := by
  classical
  refine hf0.add (Finset.induction_on (Finset.univ : Finset (Fin m))
    (by simp only [Finset.sum_empty]; exact continuousOn_const) fun i s hi ih ↦ ?_)
  simp_rw [Finset.sum_insert hi]
  exact (continuousOn_const.mul (hf i)).add ih

/-- Boundedness below of `x ↦ lagrangian f0 f x lam` on a compact domain `Q`. -/
theorem bddBelow_lagrangian_of_isCompact {m : ℕ} {Q : Set E} {f0 : E → ℝ} {f : Fin m → E → ℝ}
    (hQ_comp : IsCompact Q) (hf0 : ContinuousOn f0 Q) (hf : ∀ i : Fin m, ContinuousOn (f i) Q)
    (lam : Fin m → ℝ) :
    BddBelow ((fun x ↦ lagrangian f0 f x lam) '' Q) :=
  (hQ_comp.image_of_continuousOn (continuousOn_lagrangian hf0 hf lam)).bddBelow

end ConstrainedTopology

section ConstrainedNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Boundedness below of `x ↦ lagrangian f0 f x lam` for `lam ∈ nonnegOrthant m` on any domain `Q`
with bounded Bregman diameter and subgradients at an anchor `x0 ∈ Q`. -/
theorem bddBelow_lagrangian_of_subgrad_bregman {m : ℕ} {Q : Set E} {d f0 : E → ℝ}
    {f : Fin m → E → ℝ} {df0 : StrongDual ℝ E} {df : Fin m → StrongDual ℝ E} {x0 : E} {D : ℝ}
    {lam : Fin m → ℝ} (hx0 : x0 ∈ Q) (hd_sc : StrongConvexOn Q 1 d)
    (hd_diff : DifferentiableAt ℝ d x0) (hD : ∀ y ∈ Q, nesterovBregman d x0 y < D)
    (hsub0 : IsSubgradOn Q f0 df0 x0) (hsub : ∀ i : Fin m, IsSubgradOn Q (f i) (df i) x0)
    (hlam : lam ∈ nonnegOrthant m) :
    BddBelow ((fun x ↦ lagrangian f0 f x lam) '' Q) := by
  have hD_pos : 0 < D := by simpa using hD x0 hx0
  let R : ℝ := Real.sqrt (2 * D)
  refine ⟨lagrangian f0 f x0 lam - (‖df0‖ + ∑ i : Fin m, lam i * ‖df i‖) * R, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hbreg := (nesterovBregman_ge_half_norm_sq hd_sc hx0 hx hd_diff).trans (hD x hx).le
  have hnorm : ‖x - x0‖ ≤ R := by
    rw [norm_sub_rev]
    exact (abs_le_of_sq_le_sq' (by dsimp only [R]; rw [Real.sq_sqrt (by positivity)]; linarith)
      (by positivity)).2
  have hsub_low : ∀ (g : E → ℝ) (dg : StrongDual ℝ E), IsSubgradOn Q g dg x0 →
      g x0 - ‖dg‖ * R ≤ g x := fun g dg hsg ↦ by
    have hop : -dg (x - x0) ≤ ‖dg‖ * ‖x - x0‖ :=
      (neg_le_abs _).trans (Real.norm_eq_abs _ ▸ dg.le_opNorm _)
    linarith [isSubgradOn_iff.mp hsg x hx, mul_le_mul_of_nonneg_left hnorm (norm_nonneg dg)]
  have h0_low := hsub_low f0 df0 hsub0
  have hsum : ∑ i : Fin m, (lam i * f i x0 - lam i * ‖df i‖ * R) ≤
      ∑ i : Fin m, lam i * f i x := Finset.sum_le_sum fun i _ ↦ by
    linarith [mul_le_mul_of_nonneg_left (hsub_low (f i) (df i) (hsub i)) (hlam i)]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at hsum
  simp only [lagrangian_def]; linarith

/-- Zero Lagrangian duality gap via Sion's minimax theorem: on a nonempty compact convex set `Q`,
if `f0` and each `f i` are continuous and convex on `Q` and `feasibleSet Q f` is nonempty, then
`sSup (dualFunc Q f0 f '' nonnegOrthant m) = sInf (f0 '' feasibleSet Q f)`. -/
theorem sSup_dualFunc_eq_sInf_feasibleSet {m : ℕ} {Q : Set E} {f0 : E → ℝ} {f : Fin m → E → ℝ}
    (hQ_ne : Q.Nonempty) (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q)
    (hf0_cont : ContinuousOn f0 Q) (hf0_conv : ConvexOn ℝ Q f0)
    (hf_cont : ∀ i : Fin m, ContinuousOn (f i) Q) (hf_conv : ∀ i : Fin m, ConvexOn ℝ Q (f i))
    (hfeas : (feasibleSet Q f).Nonempty) :
    sSup (dualFunc Q f0 f '' nonnegOrthant m) = sInf (f0 '' feasibleSet Q f) := by
  obtain ⟨xFeas, hxFeas⟩ := hfeas
  have h0_nn : (0 : Fin m → ℝ) ∈ nonnegOrthant m := fun _ ↦ le_rfl
  have hweak : ∀ lam ∈ nonnegOrthant m, ∀ x ∈ feasibleSet Q f, dualFunc Q f0 f lam ≤ f0 x :=
    fun lam hlam x hx ↦ dualFunc_le_of_mem_feasibleSet hx hlam
      (bddBelow_lagrangian_of_isCompact hQ_comp hf0_cont hf_cont lam)
  have hdual_bdd : BddAbove (dualFunc Q f0 f '' nonnegOrthant m) :=
    ⟨f0 xFeas, by rintro _ ⟨lam, hlam, rfl⟩; exact hweak lam hlam xFeas hxFeas⟩
  have hfeas_bdd : BddBelow (f0 '' feasibleSet Q f) :=
    ⟨dualFunc Q f0 f 0, by rintro _ ⟨x, hx, rfl⟩; exact hweak 0 h0_nn x hx⟩
  refine le_antisymm
    (csSup_le ⟨dualFunc Q f0 f 0, 0, h0_nn, rfl⟩ fun _ ⟨lam, hlam, hEq⟩ ↦
      hEq ▸ le_csInf ⟨f0 xFeas, xFeas, hxFeas, rfl⟩
        fun _ ⟨x, hx, hxEq⟩ ↦ hxEq ▸ hweak lam hlam x hx)
    (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  let u : ℝ := sSup (dualFunc Q f0 f '' nonnegOrthant m)
  let K : (Fin m → ℝ) → E → ℝ := fun lam x ↦ -lagrangian f0 f x lam
  have hK_cont_lam : ∀ x ∈ Q, ContinuousOn (fun lam ↦ K lam x) (nonnegOrthant m) := fun x _ ↦ by
    classical
    have hsum : Continuous (fun lam : Fin m → ℝ ↦ ∑ i : Fin m, lam i * f i x) :=
      Finset.induction_on (Finset.univ : Finset (Fin m))
        (by simp only [Finset.sum_empty]; exact continuous_const) fun i s hi ih ↦ by
          simp_rw [Finset.sum_insert hi]; exact ((continuous_apply i).mul continuous_const).add ih
    exact (continuous_const.add hsum).neg.continuousOn
  have hK_conv_lam : ∀ x ∈ Q, ConvexOn ℝ (nonnegOrthant m) (fun lam ↦ K lam x) := fun x _ ↦
    ⟨convex_nonnegOrthant m, fun lam₁ _ lam₂ _ a b _ _ hab ↦ by
      simp only [K, lagrangian_def, smul_eq_mul, Pi.add_apply, Pi.smul_apply]
      have hlin : ∑ i : Fin m, (a * lam₁ i + b * lam₂ i) * f i x =
          a * ∑ i : Fin m, lam₁ i * f i x + b * ∑ i : Fin m, lam₂ i * f i x := by
        simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      have h1 : (a + b) * f0 x = f0 x := by rw [hab, one_mul]
      linarith⟩
  have hK_cont_x : ∀ lam ∈ nonnegOrthant m, ContinuousOn (fun x ↦ K lam x) Q :=
    fun lam _ ↦ (continuousOn_lagrangian hf0_cont hf_cont lam).neg
  have hK_conc_x : ∀ lam ∈ nonnegOrthant m, ConcaveOn ℝ Q (fun x ↦ K lam x) := fun lam hlam ↦
    (hf0_conv.add ⟨hQ_conv, fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ by
      simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ ↦ by
        have hci := (hf_conv i).2 hx₁ hx₂ ha hb hab; simp only [smul_eq_mul] at hci
        nlinarith [hlam i]⟩).neg
  have hall : ∀ lam ∈ nonnegOrthant m, ∃ x ∈ Q, -(u + ε) ≤ K lam x := fun lam hlam ↦ by
    have hlt : dualFunc Q f0 f lam < u + ε :=
      (le_csSup hdual_bdd ⟨lam, hlam, rfl⟩).trans_lt (lt_add_of_pos_right u hε)
    obtain ⟨_, ⟨x, hx, rfl⟩, hxl⟩ := exists_lt_of_csInf_lt (hQ_ne.image _) hlt
    exact ⟨x, hx, by dsimp only [K]; linarith⟩
  obtain ⟨x0, hx0_Q, hx0_le⟩ := (forall_exists_le_iff_exists_forall_le_of_convexOn_concaveOn
    hQ_ne hQ_conv hQ_comp hK_cont_lam hK_conv_lam hK_cont_x hK_conc_x).mp hall
  have hx0_feas : x0 ∈ feasibleSet Q f := ⟨hx0_Q, fun i ↦ by
    by_contra! hpos
    let t : ℝ := max 0 ((u + ε - f0 x0 + 1) / f i x0)
    let lam : Fin m → ℝ := fun j ↦ if j = i then t else 0
    have hlam : lam ∈ nonnegOrthant m := fun j ↦ by
      dsimp only [lam]; split_ifs
      · exact le_max_left 0 _
      · exact le_rfl
    have hval := hx0_le lam hlam
    have hsum : ∑ j : Fin m, lam j * f j x0 = t * f i x0 := by
      rw [Fintype.sum_eq_single i (fun j hj ↦ by simp [lam, hj])]; simp [lam]
    dsimp only [K] at hval; rw [lagrangian_def, hsum] at hval
    have hmul := mul_le_mul_of_nonneg_right
      (le_max_right 0 ((u + ε - f0 x0 + 1) / f i x0)) hpos.le
    rw [div_mul_cancel₀ _ hpos.ne'] at hmul; linarith⟩
  have h0 := hx0_le 0 h0_nn
  dsimp only [K] at h0
  simp only [lagrangian_def, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] at h0
  exact (csInf_le hfeas_bdd ⟨x0, hx0_feas, rfl⟩).trans (by linarith)

end ConstrainedNormed

/-! ### Section 6: Single-constraint Bregman projection `(6.7)`–`(6.8)` and KKT theory -/

section SingleConstProj

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Linearized single-constraint half-space `{T : E | fi xk + gi (T - xk) ≤ 0}`. -/
def linHalfspace (fi : E → ℝ) (gi : StrongDual ℝ E) (xk : E) : Set E :=
  {T : E | fi xk + gi (T - xk) ≤ 0}

/-- Definitional unfolding of `linHalfspace`. -/
theorem linHalfspace_def (fi : E → ℝ) (gi : StrongDual ℝ E) (xk : E) :
    linHalfspace fi gi xk = {T : E | fi xk + gi (T - xk) ≤ 0} := by rfl

/-- Membership characterization for `linHalfspace`. -/
@[simp, grind =]
theorem mem_linHalfspace_iff {fi : E → ℝ} {gi : StrongDual ℝ E} {xk T : E} :
    T ∈ linHalfspace fi gi xk ↔ fi xk + gi (T - xk) ≤ 0 := by rfl

private lemma isClosed_linHalfspace (fi : E → ℝ) (gi : StrongDual ℝ E) (xk : E) :
    IsClosed (linHalfspace fi gi xk) :=
  isClosed_le (continuous_const.add (gi.continuous.comp (continuous_id.sub continuous_const)))
    continuous_const

private lemma linHalfspace_affine_eq (fi : E → ℝ) (gi : StrongDual ℝ E) (xk x₁ x₂ : E)
    {a b : ℝ} (hab : a + b = 1) :
    fi xk + gi (a • x₁ + b • x₂ - xk) =
      a * (fi xk + gi (x₁ - xk)) + b * (fi xk + gi (x₂ - xk)) := by
  have hsub : a • x₁ + b • x₂ - xk = a • (x₁ - xk) + b • (x₂ - xk) := by
    calc
      a • x₁ + b • x₂ - xk = a • x₁ + b • x₂ - (a + b) • xk := by rw [hab, one_smul]
      _ = a • (x₁ - xk) + b • (x₂ - xk) := by module
  rw [hsub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have h1 : (a + b) * fi xk = fi xk := by rw [hab, one_mul]
  linarith

/-- Single-constraint Bregman projection onto `Q ∩ linHalfspace fi gi xk`. -/
noncomputable def singleConstProj (Q : Set E) (d fi : E → ℝ) (gi : StrongDual ℝ E) (xk : E) : E :=
  bregmanProx (Q ∩ linHalfspace fi gi xk) d 0 1 xk

/-- Definitional unfolding of `singleConstProj`. -/
theorem singleConstProj_def (Q : Set E) (d fi : E → ℝ) (gi : StrongDual ℝ E) (xk : E) :
    singleConstProj Q d fi gi xk = bregmanProx (Q ∩ linHalfspace fi gi xk) d 0 1 xk := by rfl

/-- Compact-domain membership and optimality of `singleConstProj`. -/
theorem singleConstProj_mem_and_isMinOn_of_isCompact {Q : Set E} {d fi : E → ℝ}
    (gi : StrongDual ℝ E) (xk : E) (hQ_comp : IsCompact Q) (hd_cont : ContinuousOn d Q)
    (hne : (Q ∩ linHalfspace fi gi xk).Nonempty) :
    singleConstProj Q d fi gi xk ∈ Q ∩ linHalfspace fi gi xk ∧
      IsMinOn (fun T ↦ nesterovBregman d xk T) (Q ∩ linHalfspace fi gi xk)
        (singleConstProj Q d fi gi xk) := by
  have hcomp := hQ_comp.inter_right (isClosed_linHalfspace fi gi xk)
  have hdc : ContinuousOn d (Q ∩ linHalfspace fi gi xk) := hd_cont.mono Set.inter_subset_left
  refine ⟨bregmanProx_mem 0 1 xk hcomp hne hdc, fun T hT ↦ ?_⟩
  have hmin := isMinOn_bregmanProx (X := Q ∩ linHalfspace fi gi xk) 0 1 xk hcomp hne hdc hT
  change bregmanProxObj d 0 1 xk (singleConstProj Q d fi gi xk) ≤ bregmanProxObj d 0 1 xk T
    at hmin
  change nesterovBregman d xk (singleConstProj Q d fi gi xk) ≤ nesterovBregman d xk T
  simpa only [bregmanProxObj_zero_left, one_mul, ← nesterovBregman_eq_bregmanDivergence] using hmin

/-- First-order KKT optimality condition with complementary slackness for the linearized
single-constraint Bregman projection. -/
def IsSingleConstKKT (Q : Set E) (d fi : E → ℝ) (gi : StrongDual ℝ E) (xk T : E)
    (lam : ℝ) : Prop :=
  T ∈ Q ∧ fi xk + gi (T - xk) ≤ 0 ∧ 0 ≤ lam ∧ lam * (fi xk + gi (T - xk)) = 0 ∧
    ∀ x ∈ Q, 0 ≤ (fderiv ℝ d T - fderiv ℝ d xk + lam • gi) (x - T)

/-- Definitional unfolding of `IsSingleConstKKT`. -/
theorem isSingleConstKKT_def (Q : Set E) (d fi : E → ℝ) (gi : StrongDual ℝ E) (xk T : E)
    (lam : ℝ) :
    IsSingleConstKKT Q d fi gi xk T lam =
      (T ∈ Q ∧ fi xk + gi (T - xk) ≤ 0 ∧ 0 ≤ lam ∧ lam * (fi xk + gi (T - xk)) = 0 ∧
        ∀ x ∈ Q, 0 ≤ (fderiv ℝ d T - fderiv ℝ d xk + lam • gi) (x - T)) := by rfl

/-- Pointwise equivalence for `IsSingleConstKKT`. -/
@[simp, grind =]
theorem isSingleConstKKT_iff {Q : Set E} {d fi : E → ℝ} {gi : StrongDual ℝ E} {xk T : E}
    {lam : ℝ} :
    IsSingleConstKKT Q d fi gi xk T lam ↔
      T ∈ Q ∧ fi xk + gi (T - xk) ≤ 0 ∧ 0 ≤ lam ∧ lam * (fi xk + gi (T - xk)) = 0 ∧
        ∀ x ∈ Q, 0 ≤ (fderiv ℝ d T - fderiv ℝ d xk + lam • gi) (x - T) := by rfl

/-- KKT sufficiency and uniqueness `T = singleConstProj Q d fi gi xk` under `1`-strong convexity
of `d`. -/
theorem eq_singleConstProj_of_isSingleConstKKT {Q : Set E} {d fi : E → ℝ} {gi : StrongDual ℝ E}
    {xk T : E} {lam : ℝ} (hd_sc : StrongConvexOn Q 1 d) (hd_diff : DifferentiableAt ℝ d T)
    (hkkt : IsSingleConstKKT Q d fi gi xk T lam) :
    T = singleConstProj Q d fi gi xk := by
  rcases isSingleConstKKT_iff.mp hkkt with ⟨hT_Q, hT_lin, hlam_nn, hcomp, hvi⟩
  have hT_mem : T ∈ Q ∩ linHalfspace fi gi xk := ⟨hT_Q, mem_linHalfspace_iff.mpr hT_lin⟩
  have hd_conv : ConvexOn ℝ Q d := strongConvexOn_zero.mp (hd_sc.mono zero_le_one)
  have hmin : IsMinOn (bregmanProxObj d 0 1 xk) (Q ∩ linHalfspace fi gi xk) T :=
    fun x ⟨hx, hl⟩ ↦ by
      rw [mem_linHalfspace_iff] at hl
      change bregmanProxObj d 0 1 xk T ≤ bregmanProxObj d 0 1 xk x
      simp only [bregmanProxObj_zero_left, one_mul, ← nesterovBregman_eq_bregmanDivergence]
      have h3 := nesterovBregman_three_point d xk T x
      have hnn := nesterovBregman_nonneg hd_conv hT_Q hx hd_diff
      have hvx := hvi x hx; simp only [add_apply, smul_apply, smul_eq_mul] at hvx
      have hgi : gi (x - T) = (fi xk + gi (x - xk)) - (fi xk + gi (T - xk)) := by
        rw [show x - T = (x - xk) - (T - xk) by abel, map_sub]; ring
      have hmul_np : lam * (fi xk + gi (x - xk)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hlam_nn hl
      linarith [show lam * gi (x - T) ≤ 0 by rw [hgi, mul_sub, hcomp]; linarith]
  have hconv_lin : Convex ℝ (linHalfspace fi gi xk) := fun T₁ h₁ T₂ h₂ a b ha hb hab ↦ by
    rw [mem_linHalfspace_iff] at h₁ h₂ ⊢
    rw [linHalfspace_affine_eq fi gi xk T₁ T₂ hab]; nlinarith
  have hd_sc_inter : StrongConvexOn (Q ∩ linHalfspace fi gi xk) 1 d :=
    ⟨hd_sc.1.inter hconv_lin, fun x hx y hy a b ha hb hab ↦ hd_sc.2 hx.1 hy.1 ha hb hab⟩
  exact (bregmanProx_eq_of_isMinOn hd_sc_inter zero_lt_one zero_lt_one hT_mem hmin).symm

/-- Quadratic step bound `‖xk - T‖ ^ 2 ≤ lam * gi (xk - T)` from single-constraint KKT
optimality. -/
theorem norm_sub_sq_le_of_isSingleConstKKT {Q : Set E} {d fi : E → ℝ} {gi : StrongDual ℝ E}
    {xk T : E} {lam : ℝ} (hxk : xk ∈ Q) (hd_sc : StrongConvexOn Q 1 d)
    (hd_diff_xk : DifferentiableAt ℝ d xk) (hd_diff_T : DifferentiableAt ℝ d T)
    (hkkt : IsSingleConstKKT Q d fi gi xk T lam) :
    ‖xk - T‖ ^ 2 ≤ lam * gi (xk - T) := by
  rcases isSingleConstKKT_iff.mp hkkt with ⟨hT_Q, -, -, -, hvi⟩
  have hv := hvi xk hxk; simp only [add_apply, smul_apply, smul_eq_mul] at hv
  have hsym := nesterovBregman_add_symm d xk T
  have hanti : (fderiv ℝ d T - fderiv ℝ d xk) (xk - T) =
      -(fderiv ℝ d xk - fderiv ℝ d T) (xk - T) := by simp only [sub_apply]; ring
  have hb1 := nesterovBregman_ge_half_norm_sq hd_sc hxk hT_Q hd_diff_xk
  have hb2 := nesterovBregman_ge_half_norm_sq hd_sc hT_Q hxk hd_diff_T
  rw [norm_sub_rev T xk] at hb2; linarith

/-- Strict multiplier positivity `0 < lam` whenever `T ≠ xk` in `IsSingleConstKKT`. -/
theorem pos_of_isSingleConstKKT_of_ne {Q : Set E} {d fi : E → ℝ} {gi : StrongDual ℝ E}
    {xk T : E} {lam : ℝ} (hxk : xk ∈ Q) (hd_sc : StrongConvexOn Q 1 d)
    (hd_diff_xk : DifferentiableAt ℝ d xk) (hd_diff_T : DifferentiableAt ℝ d T)
    (hkkt : IsSingleConstKKT Q d fi gi xk T lam) (hne : T ≠ xk) :
    0 < lam := by
  have hsq := norm_sub_sq_le_of_isSingleConstKKT hxk hd_sc hd_diff_xk hd_diff_T hkkt
  have hpos : 0 < ‖xk - T‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm))
  rcases eq_or_lt_of_le (isSingleConstKKT_iff.mp hkkt).2.2.1 with rfl | hlt
  · rw [zero_mul] at hsq; linarith
  · exact hlt

/-- Existence of an optimal KKT multiplier under Slater's condition: on a compact convex set `Q`,
if `∃ xHat ∈ Q, fi xHat < 0` and `IsSubgradOn Q fi gi xk`, there exists `lam : ℝ` satisfying
`IsSingleConstKKT Q d fi gi xk (singleConstProj Q d fi gi xk) lam`. -/
theorem exists_isSingleConstKKT_of_slater {Q : Set E} {d fi : E → ℝ} {gi : StrongDual ℝ E}
    {xk : E} (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q) (hd_cont : ContinuousOn d Q)
    (hd_sc : StrongConvexOn Q 1 d) (hd_diff : ∀ z ∈ Q, DifferentiableAt ℝ d z)
    (hsub : IsSubgradOn Q fi gi xk) (hslater : ∃ xHat ∈ Q, fi xHat < 0) :
    ∃ lam : ℝ, IsSingleConstKKT Q d fi gi xk (singleConstProj Q d fi gi xk) lam := by
  obtain ⟨xHat, hxHat_Q, hxHat_neg⟩ := hslater
  let gLin : E → ℝ := fun x ↦ fi xk + gi (x - xk)
  have hgLin_hat : gLin xHat < 0 := (isSubgradOn_iff.mp hsub xHat hxHat_Q).trans_lt hxHat_neg
  have hne : (Q ∩ linHalfspace fi gi xk).Nonempty :=
    ⟨xHat, hxHat_Q, mem_linHalfspace_iff.mpr hgLin_hat.le⟩
  obtain ⟨⟨hT_Q, hT_lin⟩, hT_min⟩ :=
    singleConstProj_mem_and_isMinOn_of_isCompact gi xk hQ_comp hd_cont hne
  rw [mem_linHalfspace_iff] at hT_lin
  let T := singleConstProj Q d fi gi xk
  let f0_sub : E → ℝ := fun x ↦ nesterovBregman d xk x
  have hd_conv : ConvexOn ℝ Q d := strongConvexOn_zero.mp (hd_sc.mono zero_le_one)
  have hf0_cont : ContinuousOn f0_sub Q :=
    (continuousOn_bregmanProxObj (0 : StrongDual ℝ E) 1 xk hd_cont).congr fun x _ ↦ by
      simp [f0_sub, bregmanProxObj_zero_left, ← nesterovBregman_eq_bregmanDivergence]
  have hf0_conv : ConvexOn ℝ Q f0_sub :=
    (convexOn_bregmanProxObj (0 : StrongDual ℝ E) xk hd_conv zero_le_one).congr fun x _ ↦ by
      simp [f0_sub, bregmanProxObj_zero_left, ← nesterovBregman_eq_bregmanDivergence]
  have hgLin_cont : Continuous gLin :=
    continuous_const.add (gi.continuous.comp (continuous_id.sub continuous_const))
  let M : ℝ := (f0_sub xHat - f0_sub T) / (-gLin xHat)
  have hM_nn : 0 ≤ M := div_nonneg
    (sub_nonneg.mpr (hT_min ⟨hxHat_Q, mem_linHalfspace_iff.mpr hgLin_hat.le⟩))
    (neg_pos.mpr hgLin_hat).le
  let L : E → ℝ → ℝ := fun x μ ↦ f0_sub x + μ * gLin x
  have hL_cont_x : ∀ μ ∈ Set.Icc 0 M, ContinuousOn (fun x ↦ L x μ) Q :=
    fun _ _ ↦ hf0_cont.add (continuousOn_const.mul hgLin_cont.continuousOn)
  have hL_conv_x : ∀ μ ∈ Set.Icc 0 M, ConvexOn ℝ Q (fun x ↦ L x μ) := fun μ hμ ↦
    ⟨hQ_conv, fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ by
      simp only [L, gLin, smul_eq_mul, linHalfspace_affine_eq fi gi xk x₁ x₂ hab]
      have hf0_in := hf0_conv.2 hx₁ hx₂ ha hb hab; simp only [smul_eq_mul] at hf0_in
      linarith [hμ.1]⟩
  have hL_cont_μ : ∀ x ∈ Q, ContinuousOn (fun μ ↦ L x μ) (Set.Icc 0 M) :=
    fun _ _ ↦ (continuous_const.add (continuous_id.mul continuous_const)).continuousOn
  have hL_conc_μ : ∀ x ∈ Q, ConcaveOn ℝ (Set.Icc 0 M) (fun μ ↦ L x μ) := fun x _ ↦
    ⟨convex_Icc 0 M, fun _ _ _ _ a b _ _ hab ↦ by
      simp only [L, smul_eq_mul]
      have h1 : (a + b) * f0_sub x = f0_sub x := by rw [hab, one_mul]
      linarith⟩
  have hall : ∀ x ∈ Q, ∃ μ ∈ Set.Icc 0 M, f0_sub T ≤ L x μ := fun x hx ↦ by
    by_cases hgx : gLin x ≤ 0
    · exact ⟨0, ⟨le_rfl, hM_nn⟩, by
        simp only [L, zero_mul, add_zero]; exact hT_min ⟨hx, mem_linHalfspace_iff.mpr hgx⟩⟩
    · push Not at hgx; refine ⟨M, ⟨hM_nn, le_rfl⟩, ?_⟩
      let denom : ℝ := gLin x - gLin xHat
      have hden_pos : 0 < denom := by dsimp only [denom]; linarith
      let a : ℝ := (-gLin xHat) / denom; let b : ℝ := gLin x / denom
      have ha : 0 ≤ a := div_nonneg (neg_pos.mpr hgLin_hat).le hden_pos.le
      have hb : 0 ≤ b := div_nonneg hgx.le hden_pos.le
      have hab : a + b = 1 := by
        dsimp only [a, b]; rw [← add_div, div_eq_one_iff_eq hden_pos.ne']
        dsimp only [denom]; ring
      have hz_lin : gLin (a • x + b • xHat) ≤ 0 := by
        dsimp only [gLin]; rw [linHalfspace_affine_eq fi gi xk x xHat hab]
        change a * gLin x + b * gLin xHat ≤ 0
        dsimp only [a, b]; rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_nonpos_iff]
        right; exact ⟨by linarith, hden_pos.le⟩
      have hTz : f0_sub T ≤ a * f0_sub x + b * f0_sub xHat :=
        (hT_min ⟨hQ_conv hx hxHat_Q ha hb hab, mem_linHalfspace_iff.mpr hz_lin⟩).trans
          (by simpa only [smul_eq_mul] using hf0_conv.2 hx hxHat_Q ha hb hab)
      have hmul := mul_le_mul_of_nonneg_left hTz hden_pos.le
      have hexp : denom * (a * f0_sub x + b * f0_sub xHat) =
          (-gLin xHat) * f0_sub x + gLin x * f0_sub xHat := by
        linear_combination f0_sub x * (mul_div_cancel₀ (-gLin xHat) hden_pos.ne') +
          f0_sub xHat * (mul_div_cancel₀ (gLin x) hden_pos.ne')
      have hM_mul : (-gLin xHat) * (M * gLin x) = gLin x * (f0_sub xHat - f0_sub T) := by
        dsimp only [M]; rw [← mul_assoc, mul_div_cancel₀ _ (neg_pos.mpr hgLin_hat).ne']; ring
      exact le_of_mul_le_mul_left (by dsimp only [denom] at hmul; linarith) (neg_pos.mpr hgLin_hat)
  obtain ⟨lam, hlam_Icc, hlam_le⟩ :=
    (forall_exists_le_iff_exists_forall_le_of_convexOn_concaveOn
      (⟨0, le_rfl, hM_nn⟩ : (Set.Icc (0 : ℝ) M).Nonempty) (convex_Icc 0 M) isCompact_Icc
      hL_cont_x hL_conv_x hL_cont_μ hL_conc_μ).mp hall
  have hcomp_eq : lam * gLin T = 0 := by
    have h1 := hlam_le T hT_Q; dsimp only [L] at h1
    linarith [mul_nonpos_of_nonneg_of_nonpos hlam_Icc.1 hT_lin]
  have hmin_prox : IsMinOn (bregmanProxObj d (lam • gi) 1 xk) Q T := fun x hx ↦ by
    have hx_le := hlam_le x hx
    change bregmanProxObj d (lam • gi) 1 xk T ≤ bregmanProxObj d (lam • gi) 1 xk x
    simp only [bregmanProxObj_def, smul_apply, smul_eq_mul, one_mul,
      ← nesterovBregman_eq_bregmanDivergence]
    dsimp only [L, f0_sub, gLin] at hx_le hcomp_eq; rw [map_sub] at hx_le hcomp_eq; linarith
  refine ⟨lam, isSingleConstKKT_iff.mpr ⟨hT_Q, hT_lin, hlam_Icc.1, hcomp_eq, fun x hx ↦ ?_⟩⟩
  have hvi := (isMinOn_bregmanProxObj_iff_variational hd_conv zero_le_one hT_Q
    (hd_diff T hT_Q).hasFDerivAt.hasFDerivWithinAt).mp hmin_prox x hx
  simp only [add_apply, sub_apply] at hvi ⊢; linarith

end SingleConstProj

/-! ### Active index sets, multiplier estimates `(6.11)`, Method `(6.9)`, and Theorem 4 -/

section SwitchingMethods

/-- Predefined step-bound sequence `h_k = √(2 D) * τ_k`. -/
noncomputable def stepBoundSeq (D : ℝ) (τ : ℕ → ℝ) (k : ℕ) : ℝ := Real.sqrt (2 * D) * τ k

/-- Pointwise evaluation of `stepBoundSeq`. -/
@[simp, grind =]
theorem stepBoundSeq_def (D : ℝ) (τ : ℕ → ℝ) (k : ℕ) :
    stepBoundSeq D τ k = Real.sqrt (2 * D) * τ k := by rfl

/-- Active index set `{k : windowStart τ N ≤ k < N ∧ idx k = j}` on the terminal window. -/
noncomputable def activeIdxSet {m : ℕ} (idx : ℕ → Fin (m + 1)) (τ : ℕ → ℝ) (N : ℕ)
    (j : Fin (m + 1)) : Finset ℕ :=
  (Finset.Ico (windowStart τ N) N).filter fun k ↦ idx k = j

/-- Definitional unfolding of `activeIdxSet`. -/
theorem activeIdxSet_def {m : ℕ} (idx : ℕ → Fin (m + 1)) (τ : ℕ → ℝ) (N : ℕ)
    (j : Fin (m + 1)) :
    activeIdxSet idx τ N j = (Finset.Ico (windowStart τ N) N).filter fun k ↦ idx k = j := by rfl

/-- Membership characterization for `activeIdxSet`. -/
@[simp, grind =]
theorem mem_activeIdxSet_iff {m : ℕ} {idx : ℕ → Fin (m + 1)} {τ : ℕ → ℝ} {N : ℕ}
    {j : Fin (m + 1)} {k : ℕ} :
    k ∈ activeIdxSet idx τ N j ↔ windowStart τ N ≤ k ∧ k < N ∧ idx k = j := by
  simp [activeIdxSet_def, and_assoc]

/-- Active objective step set `activeIdxSet idx τ N 0`. -/
noncomputable def activeObjSet {m : ℕ} (idx : ℕ → Fin (m + 1)) (τ : ℕ → ℝ) (N : ℕ) : Finset ℕ :=
  activeIdxSet idx τ N 0

/-- Definitional unfolding of `activeObjSet`. -/
theorem activeObjSet_def {m : ℕ} (idx : ℕ → Fin (m + 1)) (τ : ℕ → ℝ) (N : ℕ) :
    activeObjSet idx τ N = activeIdxSet idx τ N 0 := by rfl

/-- Membership characterization for `activeObjSet`. -/
@[simp, grind =]
theorem mem_activeObjSet_iff {m : ℕ} {idx : ℕ → Fin (m + 1)} {τ : ℕ → ℝ} {N k : ℕ} :
    k ∈ activeObjSet idx τ N ↔ windowStart τ N ≤ k ∧ k < N ∧ idx k = 0 := mem_activeIdxSet_iff

/-- Accumulated step weight `σ_j(N) = ∑_{k ∈ activeIdxSet idx τ N j} lam k`. -/
noncomputable def accumWeight {m : ℕ} (idx : ℕ → Fin (m + 1)) (lam : ℕ → ℝ) (τ : ℕ → ℝ) (N : ℕ)
    (j : Fin (m + 1)) : ℝ :=
  ∑ k ∈ activeIdxSet idx τ N j, lam k

/-- Definitional unfolding of `accumWeight`. -/
theorem accumWeight_def {m : ℕ} (idx : ℕ → Fin (m + 1)) (lam : ℕ → ℝ) (τ : ℕ → ℝ) (N : ℕ)
    (j : Fin (m + 1)) :
    accumWeight idx lam τ N j = ∑ k ∈ activeIdxSet idx τ N j, lam k := by rfl

/-- Approximate Lagrange multiplier vector `λ^*_i(N) = σ_{i+1}(N) / σ_0(N)`. -/
noncomputable def approxDualMult {m : ℕ} (idx : ℕ → Fin (m + 1)) (lam : ℕ → ℝ) (τ : ℕ → ℝ)
    (N : ℕ) (i : Fin m) : ℝ :=
  accumWeight idx lam τ N i.succ / accumWeight idx lam τ N 0

/-- Pointwise evaluation of `approxDualMult`. -/
@[simp, grind =]
theorem approxDualMult_def {m : ℕ} (idx : ℕ → Fin (m + 1)) (lam : ℕ → ℝ) (τ : ℕ → ℝ) (N : ℕ)
    (i : Fin m) :
    approxDualMult idx lam τ N i =
      accumWeight idx lam τ N i.succ / accumWeight idx lam τ N 0 := by rfl

/-- Nonnegativity `approxDualMult idx lam τ N ∈ nonnegOrthant m` when step multipliers on the
active window are nonnegative. -/
theorem approxDualMult_mem_nonnegOrthant {m : ℕ} {idx : ℕ → Fin (m + 1)} {lam : ℕ → ℝ}
    {τ : ℕ → ℝ} {N : ℕ} (hlam : ∀ k ∈ Finset.Ico (windowStart τ N) N, 0 ≤ lam k) :
    approxDualMult idx lam τ N ∈ nonnegOrthant m := fun _ ↦
  div_nonneg (Finset.sum_nonneg fun k hk ↦ hlam k (Finset.mem_of_mem_filter k hk))
    (Finset.sum_nonneg fun k hk ↦ hlam k (Finset.mem_of_mem_filter k hk))

private lemma sum_Ico_sub_succ (g : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (g k - g (k + 1)) = g a - g b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ n hn ih => rw [Finset.sum_Ico_succ_top hn, ih]; ring

section CoreAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma window_primal_dual_core {m : ℕ} {Q : Set E} {d f0 : E → ℝ} {f : Fin m → E → ℝ}
    {D M0 : ℝ} {τ : ℕ → ℝ} {x : ℕ → E} {idx : ℕ → Fin (m + 1)} {lam : ℕ → ℝ} {N : ℕ}
    (hτ : IsSecondOrderDivergent τ) (hN : 1 + divDelay τ 0 ≤ N)
    (hd_sc : StrongConvexOn Q 1 d) (hd_diff : ∀ z ∈ Q, DifferentiableAt ℝ d z)
    (hD : ∀ y ∈ Q, ∀ z ∈ Q, nesterovBregman d y z < D)
    (hfeas : (feasibleSet Q f).Nonempty) (hx : ∀ k : ℕ, x k ∈ Q)
    (hObj : ∀ k ∈ Finset.Ico (windowStart τ N) N, idx k = 0 →
      0 < lam k ∧ stepBoundSeq D τ k ≤ lam k * M0 ∧
        ∀ xRef ∈ Q, lam k * (f0 (x k) - f0 xRef) ≤
          nesterovBregman d (x k) xRef - nesterovBregman d (x (k + 1)) xRef +
            (1 / 2 : ℝ) * (stepBoundSeq D τ k) ^ 2)
    (hCon : ∀ k ∈ Finset.Ico (windowStart τ N) N, ∀ i : Fin m, idx k = i.succ →
      0 ≤ lam k ∧
        ∀ xRef ∈ Q, -lam k * f i xRef ≤
          nesterovBregman d (x k) xRef - nesterovBregman d (x (k + 1)) xRef -
            (1 / 2 : ℝ) * (stepBoundSeq D τ k) ^ 2) :
    (activeObjSet idx τ N).Nonempty ∧
      0 < accumWeight idx lam τ N 0 ∧
      (1 / accumWeight idx lam τ N 0) * ∑ k ∈ activeObjSet idx τ N, lam k * f0 (x k) ≤
        dualFunc Q f0 f (approxDualMult idx lam τ N) + M0 * stepBoundSeq D τ (windowStart τ N) := by
  obtain ⟨xFeas, hxFeas_Q, hxFeas_f⟩ := hfeas
  have hD_pos : 0 < D := by simpa using hD xFeas hxFeas_Q xFeas hxFeas_Q
  have hd_conv : ConvexOn ℝ Q d := strongConvexOn_zero.mp (hd_sc.mono zero_le_one)
  let W := Finset.Ico (windowStart τ N) N
  let A0 := activeObjSet idx τ N
  let h := stepBoundSeq D τ
  have hB_lt : ∀ xRef ∈ Q,
      (∑ k ∈ A0, lam k * f0 (x k)) - accumWeight idx lam τ N 0 * f0 xRef -
          ∑ i : Fin m, accumWeight idx lam τ N i.succ * f i xRef < ∑ k ∈ A0, (h k) ^ 2 := by
    intro xRef hxRef
    let term : ℕ → ℝ := fun k ↦
      Fin.cases (lam k * (f0 (x k) - f0 xRef)) (fun i ↦ -lam k * f i xRef) (idx k)
    let stepSign : ℕ → ℝ := fun k ↦
      if idx k = 0 then (1 / 2 : ℝ) * (h k) ^ 2 else -(1 / 2 : ℝ) * (h k) ^ 2
    have hsum_le : ∑ k ∈ W, term k ≤ ∑ k ∈ W,
        (nesterovBregman d (x k) xRef - nesterovBregman d (x (k + 1)) xRef + stepSign k) :=
      Finset.sum_le_sum fun k hk ↦ by
        cases hidx : idx k using Fin.cases with
        | zero =>
            dsimp only [term, stepSign]
            rw [hidx, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
            exact (hObj k hk hidx).2.2 xRef hxRef
        | succ i =>
            dsimp only [term, stepSign, h]
            rw [hidx, Fin.cases_succ, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (Fin.succ_ne_zero i)]
            linarith [(hCon k hk i hidx).2 xRef hxRef]
    rw [Finset.sum_add_distrib,
      sum_Ico_sub_succ (fun k ↦ nesterovBregman d (x k) xRef) (windowStart_lt τ hN).le] at hsum_le
    have hsign_eq : ∑ k ∈ W, stepSign k =
        -(1 / 2 : ℝ) * ∑ k ∈ W, (h k) ^ 2 + ∑ k ∈ A0, (h k) ^ 2 := by
      have hp : ∀ k : ℕ, stepSign k =
          -(1 / 2 : ℝ) * (h k) ^ 2 + if idx k = 0 then (h k) ^ 2 else 0 := fun k ↦ by
        dsimp only [stepSign]; split_ifs <;> ring
      simp_rw [hp, Finset.sum_add_distrib, ← Finset.mul_sum]; congr 1; rw [← Finset.sum_filter]; rfl
    have hfib : ∑ k ∈ W, term k =
        (∑ k ∈ A0, lam k * f0 (x k)) - accumWeight idx lam τ N 0 * f0 xRef -
          ∑ i : Fin m, accumWeight idx lam τ N i.succ * f i xRef := by
      rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ)
        (g := idx) (fun _ _ ↦ Finset.mem_univ _), Fin.sum_univ_succ]
      have h0_eq : ∑ k ∈ W.filter (fun k ↦ idx k = 0), term k =
          (∑ k ∈ A0, lam k * f0 (x k)) - accumWeight idx lam τ N 0 * f0 xRef := by
        have hc : ∑ k ∈ W.filter (fun k ↦ idx k = 0), term k =
            ∑ k ∈ A0, (lam k * f0 (x k) - lam k * f0 xRef) := Finset.sum_congr rfl fun k hk ↦ by
          dsimp only [term]; rw [(Finset.mem_filter.mp hk).2, Fin.cases_zero]; ring
        have hA0_w : ∑ k ∈ A0, lam k = accumWeight idx lam τ N 0 := rfl
        rw [hc, Finset.sum_sub_distrib, ← Finset.sum_mul, hA0_w]
      have hi_eq : ∑ i : Fin m, ∑ k ∈ W.filter (fun k ↦ idx k = i.succ), term k =
          -∑ i : Fin m, accumWeight idx lam τ N i.succ * f i xRef := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hc : ∑ k ∈ W.filter (fun k ↦ idx k = i.succ), term k =
            ∑ k ∈ activeIdxSet idx τ N i.succ, (-lam k * f i xRef) :=
          Finset.sum_congr rfl fun k hk ↦ by
            dsimp only [term]; rw [(Finset.mem_filter.mp hk).2]; rfl
        rw [hc]; simp_rw [neg_mul]
        rw [Finset.sum_neg_distrib, ← Finset.sum_mul, ← accumWeight_def]
      rw [h0_eq, hi_eq]; ring
    have hr_lt := hD (x (windowStart τ N)) (hx _) xRef hxRef
    have hrN_nn := nesterovBregman_nonneg hd_conv (hx N) hxRef (hd_diff _ (hx N))
    have hD_le : D ≤ (1 / 2 : ℝ) * ∑ k ∈ W, (h k) ^ 2 :=
      le_sum_half_step_sq_Ico_windowStart hτ hD_pos.le hN
    rw [hfib, hsign_eq] at hsum_le; linarith
  have hA0_ne : A0.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have htest := hB_lt xFeas hxFeas_Q
    have hσ0 : accumWeight idx lam τ N 0 = 0 := by change ∑ k ∈ A0, lam k = 0; simp [hemp]
    have hsum_np : ∑ i : Fin m, accumWeight idx lam τ N i.succ * f i xFeas ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos
        (Finset.sum_nonneg fun k hk ↦
          (hCon k (Finset.mem_of_mem_filter k hk) i (Finset.mem_filter.mp hk).2).1)
        (hxFeas_f i)
    rw [hemp, Finset.sum_empty, Finset.sum_empty, hσ0, zero_mul, sub_zero] at htest; linarith
  have hσ0_pos : 0 < accumWeight idx lam τ N 0 := Finset.sum_pos
    (fun k hk ↦ (hObj k (Finset.mem_of_mem_filter k hk) (Finset.mem_filter.mp hk).2).1) hA0_ne
  refine ⟨hA0_ne, hσ0_pos, ?_⟩
  have hsum_hsq : ∑ k ∈ A0, (h k) ^ 2 ≤
      M0 * h (windowStart τ N) * accumWeight idx lam τ N 0 := by
    have hterm : ∀ k ∈ A0, (h k) ^ 2 ≤ h (windowStart τ N) * (lam k * M0) := fun k hk ↦ by
      have hkW := Finset.mem_of_mem_filter k hk
      have hh_nn : 0 ≤ h k := by dsimp only [h, stepBoundSeq]; positivity [hτ.pos k]
      have hh_le : h k ≤ h (windowStart τ N) :=
        mul_le_mul_of_nonneg_left (hτ.antitone (Finset.mem_Ico.mp hkW).1) (Real.sqrt_nonneg _)
      exact (sq (h k) ▸ mul_le_mul_of_nonneg_right hh_le hh_nn).trans
        (mul_le_mul_of_nonneg_left (hObj k hkW (Finset.mem_filter.mp hk).2).2.1 (hh_nn.trans hh_le))
    refine (Finset.sum_le_sum hterm).trans_eq ?_
    change _ = M0 * h (windowStart τ N) * ∑ k ∈ A0, lam k
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  suffices hlow : (1 / accumWeight idx lam τ N 0) * ∑ k ∈ A0, lam k * f0 (x k) -
      M0 * h (windowStart τ N) ≤ dualFunc Q f0 f (approxDualMult idx lam τ N) by linarith
  refine le_csInf ⟨_, xFeas, hxFeas_Q, rfl⟩ ?_
  rintro _ ⟨xRef, hxRef, rfl⟩
  have hdiv := div_le_div_of_nonneg_right ((hB_lt xRef hxRef).le.trans hsum_hsq) hσ0_pos.le
  have hσ0_ne : accumWeight idx lam τ N 0 ≠ 0 := hσ0_pos.ne'
  have hsum_eq : (∑ i : Fin m, accumWeight idx lam τ N i.succ * f i xRef) /
      accumWeight idx lam τ N 0 = ∑ i : Fin m, approxDualMult idx lam τ N i * f i xRef := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [approxDualMult_def, div_mul_eq_mul_div]
  have hlhs : ((∑ k ∈ A0, lam k * f0 (x k)) - accumWeight idx lam τ N 0 * f0 xRef -
        ∑ i : Fin m, accumWeight idx lam τ N i.succ * f i xRef) / accumWeight idx lam τ N 0 =
      (1 / accumWeight idx lam τ N 0) * (∑ k ∈ A0, lam k * f0 (x k)) -
        lagrangian f0 f xRef (approxDualMult idx lam τ N) := by
    rw [lagrangian_def, sub_div, sub_div, mul_comm (accumWeight idx lam τ N 0) (f0 xRef),
      mul_div_cancel_right₀ _ hσ0_ne, hsum_eq, ← one_div_mul_eq_div]
    ring
  rw [hlhs, mul_div_cancel_right₀ _ hσ0_ne] at hdiv; linarith

/-- Trajectory predicate for the switching subgradient method using single-constraint Bregman
projections for constraint steps and fixed-step proximal updates for objective steps. -/
def IsMethodSGM3Traj {m : ℕ} (Q : Set E) (d : E → ℝ) (f : Fin m → E → ℝ)
    (df0 : E → StrongDual ℝ E) (df : Fin m → E → StrongDual ℝ E) (h : ℕ → ℝ) (x : ℕ → E)
    (idx : ℕ → Fin (m + 1)) (lam : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, x k ∈ Q ∧
    Fin.cases
      ((∀ i : Fin m,
          singleConstProj Q d (f i) (df i (x k)) (x k) ∈
              Q ∩ linHalfspace (f i) (df i (x k)) (x k) ∧
            nesterovBregman d (x k) (singleConstProj Q d (f i) (df i (x k)) (x k)) <
              (1 / 2 : ℝ) * (h k) ^ 2) ∧
        0 ≤ lam k ∧
        (∃ z ∈ Q, IsMinOn (bregmanProxObj d (lam k • df0 (x k)) 1 (x k)) Q z) ∧
        dualStepVal Q d (df0 (x k)) (x k) (lam k) = (1 / 2 : ℝ) * (h k) ^ 2 ∧
        x (k + 1) = dualStepPoint Q d (df0 (x k)) (x k) (lam k))
      (fun i ↦
        (1 / 2 : ℝ) * (h k) ^ 2 ≤
            nesterovBregman d (x k) (singleConstProj Q d (f i) (df i (x k)) (x k)) ∧
          IsSingleConstKKT Q d (f i) (df i (x k)) (x k)
            (singleConstProj Q d (f i) (df i (x k)) (x k)) (lam k) ∧
          x (k + 1) = singleConstProj Q d (f i) (df i (x k)) (x k))
      (idx k)

/-- Definitional unfolding of `IsMethodSGM3Traj`. -/
theorem isMethodSGM3Traj_def {m : ℕ} (Q : Set E) (d : E → ℝ) (f : Fin m → E → ℝ)
    (df0 : E → StrongDual ℝ E) (df : Fin m → E → StrongDual ℝ E) (h : ℕ → ℝ) (x : ℕ → E)
    (idx : ℕ → Fin (m + 1)) (lam : ℕ → ℝ) :
    IsMethodSGM3Traj Q d f df0 df h x idx lam =
      ∀ k : ℕ, x k ∈ Q ∧
        Fin.cases
          ((∀ i : Fin m,
              singleConstProj Q d (f i) (df i (x k)) (x k) ∈
                  Q ∩ linHalfspace (f i) (df i (x k)) (x k) ∧
                nesterovBregman d (x k) (singleConstProj Q d (f i) (df i (x k)) (x k)) <
                  (1 / 2 : ℝ) * (h k) ^ 2) ∧
            0 ≤ lam k ∧
            (∃ z ∈ Q, IsMinOn (bregmanProxObj d (lam k • df0 (x k)) 1 (x k)) Q z) ∧
            dualStepVal Q d (df0 (x k)) (x k) (lam k) = (1 / 2 : ℝ) * (h k) ^ 2 ∧
            x (k + 1) = dualStepPoint Q d (df0 (x k)) (x k) (lam k))
          (fun i ↦
            (1 / 2 : ℝ) * (h k) ^ 2 ≤
                nesterovBregman d (x k) (singleConstProj Q d (f i) (df i (x k)) (x k)) ∧
              IsSingleConstKKT Q d (f i) (df i (x k)) (x k)
                (singleConstProj Q d (f i) (df i (x k)) (x k)) (lam k) ∧
              x (k + 1) = singleConstProj Q d (f i) (df i (x k)) (x k))
          (idx k) := by rfl

/-- Pointwise equivalence for `IsMethodSGM3Traj`. -/
@[simp]
theorem isMethodSGM3Traj_iff {m : ℕ} {Q : Set E} {d : E → ℝ} {f : Fin m → E → ℝ}
    {df0 : E → StrongDual ℝ E} {df : Fin m → E → StrongDual ℝ E} {h : ℕ → ℝ} {x : ℕ → E}
    {idx : ℕ → Fin (m + 1)} {lam : ℕ → ℝ} :
    IsMethodSGM3Traj Q d f df0 df h x idx lam ↔
      ∀ k : ℕ, x k ∈ Q ∧
        Fin.cases
          ((∀ i : Fin m,
              singleConstProj Q d (f i) (df i (x k)) (x k) ∈
                  Q ∩ linHalfspace (f i) (df i (x k)) (x k) ∧
                nesterovBregman d (x k) (singleConstProj Q d (f i) (df i (x k)) (x k)) <
                  (1 / 2 : ℝ) * (h k) ^ 2) ∧
            0 ≤ lam k ∧
            (∃ z ∈ Q, IsMinOn (bregmanProxObj d (lam k • df0 (x k)) 1 (x k)) Q z) ∧
            dualStepVal Q d (df0 (x k)) (x k) (lam k) = (1 / 2 : ℝ) * (h k) ^ 2 ∧
            x (k + 1) = dualStepPoint Q d (df0 (x k)) (x k) (lam k))
          (fun i ↦
            (1 / 2 : ℝ) * (h k) ^ 2 ≤
                nesterovBregman d (x k) (singleConstProj Q d (f i) (df i (x k)) (x k)) ∧
              IsSingleConstKKT Q d (f i) (df i (x k)) (x k)
                (singleConstProj Q d (f i) (df i (x k)) (x k)) (lam k) ∧
              x (k + 1) = singleConstProj Q d (f i) (df i (x k)) (x k))
          (idx k) := by rfl

section MethodTheorems

variable {m : ℕ} {Q : Set E} {d f0 : E → ℝ} {f : Fin m → E → ℝ}
  {df0 : E → StrongDual ℝ E} {df : Fin m → E → StrongDual ℝ E} {D M0 : ℝ} {M : Fin m → ℝ}
  {τ : ℕ → ℝ} {x : ℕ → E} {idx : ℕ → Fin (m + 1)} {lam : ℕ → ℝ} {N : ℕ}

private lemma obj_step_core (hτ : IsSecondOrderDivergent τ) (hD_pos : 0 < D)
    (hd_sc : StrongConvexOn Q 1 d) (hd_diff : ∀ z ∈ Q, DifferentiableAt ℝ d z)
    (hsub0 : ∀ z ∈ Q, IsSubgradOn Q f0 (df0 z) z) (hM0 : ∀ z ∈ Q, ‖df0 z‖ ≤ M0)
    (hx : ∀ k : ℕ, x k ∈ Q) {k : ℕ} (hlam_nn : 0 ≤ lam k)
    (hex : ∃ z ∈ Q, IsMinOn (bregmanProxObj d (lam k • df0 (x k)) 1 (x k)) Q z)
    (hval : dualStepVal Q d (df0 (x k)) (x k) (lam k) = (1 / 2 : ℝ) * (stepBoundSeq D τ k) ^ 2)
    (hx1 : x (k + 1) = dualStepPoint Q d (df0 (x k)) (x k) (lam k)) :
    0 < lam k ∧ stepBoundSeq D τ k ≤ lam k * M0 ∧
      ∀ xRef ∈ Q, lam k * (f0 (x k) - f0 xRef) ≤
        nesterovBregman d (x k) xRef - nesterovBregman d (x (k + 1)) xRef +
          (1 / 2 : ℝ) * (stepBoundSeq D τ k) ^ 2 := by
  have hd_conv : ConvexOn ℝ Q d := strongConvexOn_zero.mp (hd_sc.mono zero_le_one)
  have hh_pos : 0 < stepBoundSeq D τ k := mul_pos (Real.sqrt_pos.mpr (by positivity)) (hτ.pos k)
  refine ⟨pos_of_dualStepVal_eq_pos hd_sc (hx k) (hd_diff _ (hx k)) hlam_nn (by positivity) hval,
    (le_mul_norm_of_dualStepVal_eq_half_sq hd_sc (hx k) (hd_diff _ (hx k)) hex hlam_nn hh_pos.le
      hval).trans (mul_le_mul_of_nonneg_left (hM0 (x k) (hx k)) hlam_nn),
    fun xRef hxRef ↦ ?_⟩
  have hrec := nesterovBregman_dualStepPoint_le_of_exists hd_conv hex
    (hd_diff _ (dualStepPoint_mem_of_exists hex)) hxRef
  rw [← hx1, hval] at hrec
  have hsg := isSubgradOn_iff.mp (hsub0 (x k) (hx k)) xRef hxRef
  rw [show df0 (x k) (xRef - x k) = -df0 (x k) (x k - xRef) by rw [← map_neg, neg_sub]] at hsg
  linarith [mul_le_mul_of_nonneg_left (by linarith : f0 (x k) - f0 xRef ≤
    df0 (x k) (x k - xRef)) hlam_nn]

/-- Nonemptiness of the active objective set, constraint violation bounds, and weighted primal-dual
inequality for trajectories of `IsMethodSGM3Traj`. -/
theorem methodSGM3_main (hτ : IsSecondOrderDivergent τ) (hN : 1 + divDelay τ 0 ≤ N)
    (hd_sc : StrongConvexOn Q 1 d) (hd_diff : ∀ z ∈ Q, DifferentiableAt ℝ d z)
    (hD : ∀ y ∈ Q, ∀ z ∈ Q, nesterovBregman d y z < D) (hfeas : (feasibleSet Q f).Nonempty)
    (hsub0 : ∀ z ∈ Q, IsSubgradOn Q f0 (df0 z) z)
    (hsub : ∀ i : Fin m, ∀ z ∈ Q, IsSubgradOn Q (f i) (df i z) z)
    (hM0 : ∀ z ∈ Q, ‖df0 z‖ ≤ M0) (hM : ∀ i : Fin m, ∀ z ∈ Q, ‖df i z‖ ≤ M i)
    (htraj : IsMethodSGM3Traj Q d f df0 df (stepBoundSeq D τ) x idx lam) :
    (activeObjSet idx τ N).Nonempty ∧
      0 < accumWeight idx lam τ N 0 ∧
      (∀ k ∈ activeObjSet idx τ N, ∀ i : Fin m,
        f i (x k) ≤ M i * stepBoundSeq D τ (windowStart τ N) ∧
          (0 < M i → f i (x k) / M i ≤ stepBoundSeq D τ (windowStart τ N))) ∧
      (1 / accumWeight idx lam τ N 0) * ∑ k ∈ activeObjSet idx τ N, lam k * f0 (x k) ≤
        dualFunc Q f0 f (approxDualMult idx lam τ N) + M0 * stepBoundSeq D τ (windowStart τ N) := by
  obtain ⟨xFeas, hxFeas_Q, hxFeas_f⟩ := hfeas
  have hD_pos : 0 < D := by simpa using hD xFeas hxFeas_Q xFeas hxFeas_Q
  have htr := isMethodSGM3Traj_iff.mp htraj
  have hx : ∀ k : ℕ, x k ∈ Q := fun k ↦ (htr k).1
  have hcore := window_primal_dual_core (f0 := f0) (f := f) (M0 := M0) (idx := idx) (lam := lam)
    hτ hN hd_sc hd_diff hD ⟨xFeas, hxFeas_Q, hxFeas_f⟩ hx
    (fun k _ hk0 ↦ by
      have hk := (htr k).2; rw [hk0] at hk
      rcases hk with ⟨_, hlam_nn, hex, hval, hx1⟩
      exact obj_step_core hτ hD_pos hd_sc hd_diff hsub0 hM0 hx hlam_nn hex hval hx1)
    (fun k _ i hki ↦ by
      have hk := (htr k).2; rw [hki] at hk
      rcases hk with ⟨hbreg_ge, hkkt, hx1⟩
      rw [← hx1] at hbreg_ge hkkt
      rcases isSingleConstKKT_iff.mp hkkt with ⟨_, _, hlam_nn, hcomp, hvi⟩
      refine ⟨hlam_nn, fun xRef hxRef ↦ ?_⟩
      have hmul_sg := mul_le_mul_of_nonneg_left
        (isSubgradOn_iff.mp (hsub i (x k) (hx k)) xRef hxRef) hlam_nn
      have hsplit : df i (x k) (xRef - x k) =
          df i (x k) (x (k + 1) - x k) + df i (x k) (xRef - x (k + 1)) := by
        rw [← map_add]; congr 1; abel
      have hv := hvi xRef hxRef; simp only [add_apply, smul_apply, smul_eq_mul] at hv
      have h3 := nesterovBregman_three_point d (x k) (x (k + 1)) xRef
      rw [hsplit] at hmul_sg; nlinarith)
  refine ⟨hcore.1, hcore.2.1, fun k hk i ↦ ?_, hcore.2.2⟩
  obtain ⟨hk_ge, _, hk0⟩ := mem_activeObjSet_iff.mp hk
  have hk_step := (htr k).2; rw [hk0] at hk_step
  obtain ⟨hTi_mem, hTi_breg⟩ := hk_step.1 i
  let Ti := singleConstProj Q d (f i) (df i (x k)) (x k)
  have hTi_lin : f i (x k) + df i (x k) (Ti - x k) ≤ 0 := mem_linHalfspace_iff.mp hTi_mem.2
  have hsq : (1 / 2 : ℝ) * ‖x k - Ti‖ ^ 2 ≤ (1 / 2 : ℝ) * (stepBoundSeq D τ k) ^ 2 :=
    (nesterovBregman_ge_half_norm_sq hd_sc (hx k) hTi_mem.1
      (hd_diff _ (hx k))).trans hTi_breg.le
  have hnorm_le : ‖x k - Ti‖ ≤ stepBoundSeq D τ k :=
    (abs_le_of_sq_le_sq' (by linarith)
      (by rw [stepBoundSeq_def]; exact mul_nonneg (Real.sqrt_nonneg _) (hτ.pos k).le :
        0 ≤ stepBoundSeq D τ k)).2
  have hfi_le : f i (x k) ≤ ‖df i (x k)‖ * ‖x k - Ti‖ := by
    have hrev : df i (x k) (Ti - x k) = -df i (x k) (x k - Ti) := by rw [← map_neg, neg_sub]
    have hop : df i (x k) (x k - Ti) ≤ ‖df i (x k)‖ * ‖x k - Ti‖ :=
      (le_abs_self _).trans (Real.norm_eq_abs _ ▸ (df i (x k)).le_opNorm _)
    linarith
  have hh_mono : stepBoundSeq D τ k ≤ stepBoundSeq D τ (windowStart τ N) :=
    mul_le_mul_of_nonneg_left (hτ.antitone hk_ge) (Real.sqrt_nonneg _)
  have hMi_nn : 0 ≤ M i := (norm_nonneg (df i (x k))).trans (hM i (x k) (hx k))
  have hprod : f i (x k) ≤ M i * stepBoundSeq D τ (windowStart τ N) :=
    hfi_le.trans ((mul_le_mul (hM i (x k) (hx k)) hnorm_le (norm_nonneg _) hMi_nn).trans
      (mul_le_mul_of_nonneg_left hh_mono hMi_nn))
  exact ⟨hprod, fun hMi_pos ↦ (div_le_iff₀ hMi_pos).mpr (by linarith)⟩

/-- Maximum normalized constraint violation bound over `[NeZero m]` for active objective iterates
of `IsMethodSGM3Traj`. -/
theorem methodSGM3_max_feasibility_bound [NeZero m] {k : ℕ}
    (hτ : IsSecondOrderDivergent τ) (hN : 1 + divDelay τ 0 ≤ N)
    (hd_sc : StrongConvexOn Q 1 d) (hd_diff : ∀ z ∈ Q, DifferentiableAt ℝ d z)
    (hD : ∀ y ∈ Q, ∀ z ∈ Q, nesterovBregman d y z < D) (hfeas : (feasibleSet Q f).Nonempty)
    (hsub0 : ∀ z ∈ Q, IsSubgradOn Q f0 (df0 z) z)
    (hsub : ∀ i : Fin m, ∀ z ∈ Q, IsSubgradOn Q (f i) (df i z) z)
    (hM0 : ∀ z ∈ Q, ‖df0 z‖ ≤ M0) (hM : ∀ i : Fin m, ∀ z ∈ Q, ‖df i z‖ ≤ M i)
    (hM_pos : ∀ i : Fin m, 0 < M i)
    (htraj : IsMethodSGM3Traj Q d f df0 df (stepBoundSeq D τ) x idx lam)
    (hk : k ∈ activeObjSet idx τ N) :
    Finset.univ.sup' Finset.univ_nonempty (fun i : Fin m ↦ f i (x k) / M i) ≤
      stepBoundSeq D τ (windowStart τ N) :=
  Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦
    ((methodSGM3_main hτ hN hd_sc hd_diff hD hfeas hsub0 hsub hM0 hM htraj).2.2.1 k hk i).2
      (hM_pos i)

end MethodTheorems

/-! ### Section 7: Fixed-step switching method `(7.1)` and Theorem 5 -/

/-- Boundary activity and nonnegativity `0 = fi xk + gi (T - xk) ≤ fi T` at any nontrivial
single-constraint Bregman projection step `T ≠ xk`. -/
theorem eq_zero_and_nonneg_of_isSingleConstKKT_of_ne {Q : Set E} {d fi : E → ℝ}
    {gi : StrongDual ℝ E} {xk T : E} {lam : ℝ} (hxk : xk ∈ Q) (hd_sc : StrongConvexOn Q 1 d)
    (hd_diff_xk : DifferentiableAt ℝ d xk) (hd_diff_T : DifferentiableAt ℝ d T)
    (hsub : IsSubgradOn Q fi gi xk) (hkkt : IsSingleConstKKT Q d fi gi xk T lam)
    (hne : T ≠ xk) :
    fi xk + gi (T - xk) = 0 ∧ 0 ≤ fi T := by
  have hlam_pos := pos_of_isSingleConstKKT_of_ne hxk hd_sc hd_diff_xk hd_diff_T hkkt hne
  rcases isSingleConstKKT_iff.mp hkkt with ⟨hT_Q, -, -, hcomp, -⟩
  have heq : fi xk + gi (T - xk) = 0 :=
    (mul_eq_zero.mp hcomp).resolve_left hlam_pos.ne'
  exact ⟨heq, heq ▸ isSubgradOn_iff.mp hsub T hT_Q⟩

/-- Dual-step multiplier lower bound `hk ≤ lam * ‖g‖` when `dualStepVal Q d g xk lam = hk ^ 2 / 2`.
-/
theorem dualStep_mul_norm_ge_step {Q : Set E} {d : E → ℝ} {g : StrongDual ℝ E} {xk : E}
    {lam hk : ℝ} (hd_sc : StrongConvexOn Q 1 d) (hxk : xk ∈ Q)
    (hd_diff : DifferentiableAt ℝ d xk)
    (hex : ∃ z ∈ Q, IsMinOn (bregmanProxObj d (lam • g) 1 xk) Q z)
    (hlam : 0 ≤ lam) (hhk : 0 ≤ hk)
    (hval : dualStepVal Q d g xk lam = (1 / 2 : ℝ) * hk ^ 2) :
    hk ≤ lam * ‖g‖ :=
  le_mul_norm_of_dualStepVal_eq_half_sq hd_sc hxk hd_diff hex hlam hhk hval

/-- Trajectory predicate for the fixed-step switching subgradient method using equalized dual-step
values `(1 / 2) * (h k) ^ 2` for both constraint and objective steps. -/
def IsMethodSGM4Traj {m : ℕ} (Q : Set E) (d : E → ℝ) (f : Fin m → E → ℝ)
    (df0 : E → StrongDual ℝ E) (df : Fin m → E → StrongDual ℝ E) (h : ℕ → ℝ) (x : ℕ → E)
    (idx : ℕ → Fin (m + 1)) (lamCon : ℕ → Fin m → ℝ) (lam : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, x k ∈ Q ∧
    (∀ i : Fin m, 0 ≤ lamCon k i ∧
      (∃ z ∈ Q, IsMinOn (bregmanProxObj d (lamCon k i • df i (x k)) 1 (x k)) Q z) ∧
      dualStepVal Q d (df i (x k)) (x k) (lamCon k i) = (1 / 2 : ℝ) * (h k) ^ 2) ∧
    Fin.cases
      ((∀ i : Fin m, lamCon k i * f i (x k) < (h k) ^ 2) ∧ 0 ≤ lam k ∧
        (∃ z ∈ Q, IsMinOn (bregmanProxObj d (lam k • df0 (x k)) 1 (x k)) Q z) ∧
        dualStepVal Q d (df0 (x k)) (x k) (lam k) = (1 / 2 : ℝ) * (h k) ^ 2 ∧
        x (k + 1) = dualStepPoint Q d (df0 (x k)) (x k) (lam k))
      (fun i ↦ (h k) ^ 2 ≤ lamCon k i * f i (x k) ∧ lam k = lamCon k i ∧
        x (k + 1) = dualStepPoint Q d (df i (x k)) (x k) (lamCon k i))
      (idx k)

/-- Definitional unfolding of `IsMethodSGM4Traj`. -/
theorem isMethodSGM4Traj_def {m : ℕ} (Q : Set E) (d : E → ℝ) (f : Fin m → E → ℝ)
    (df0 : E → StrongDual ℝ E) (df : Fin m → E → StrongDual ℝ E) (h : ℕ → ℝ) (x : ℕ → E)
    (idx : ℕ → Fin (m + 1)) (lamCon : ℕ → Fin m → ℝ) (lam : ℕ → ℝ) :
    IsMethodSGM4Traj Q d f df0 df h x idx lamCon lam =
      ∀ k : ℕ, x k ∈ Q ∧
        (∀ i : Fin m, 0 ≤ lamCon k i ∧
          (∃ z ∈ Q, IsMinOn (bregmanProxObj d (lamCon k i • df i (x k)) 1 (x k)) Q z) ∧
          dualStepVal Q d (df i (x k)) (x k) (lamCon k i) = (1 / 2 : ℝ) * (h k) ^ 2) ∧
        Fin.cases
          ((∀ i : Fin m, lamCon k i * f i (x k) < (h k) ^ 2) ∧ 0 ≤ lam k ∧
            (∃ z ∈ Q, IsMinOn (bregmanProxObj d (lam k • df0 (x k)) 1 (x k)) Q z) ∧
            dualStepVal Q d (df0 (x k)) (x k) (lam k) = (1 / 2 : ℝ) * (h k) ^ 2 ∧
            x (k + 1) = dualStepPoint Q d (df0 (x k)) (x k) (lam k))
          (fun i ↦ (h k) ^ 2 ≤ lamCon k i * f i (x k) ∧ lam k = lamCon k i ∧
            x (k + 1) = dualStepPoint Q d (df i (x k)) (x k) (lamCon k i))
          (idx k) := by rfl

/-- Pointwise equivalence for `IsMethodSGM4Traj`. -/
@[simp]
theorem isMethodSGM4Traj_iff {m : ℕ} {Q : Set E} {d : E → ℝ} {f : Fin m → E → ℝ}
    {df0 : E → StrongDual ℝ E} {df : Fin m → E → StrongDual ℝ E} {h : ℕ → ℝ} {x : ℕ → E}
    {idx : ℕ → Fin (m + 1)} {lamCon : ℕ → Fin m → ℝ} {lam : ℕ → ℝ} :
    IsMethodSGM4Traj Q d f df0 df h x idx lamCon lam ↔
      ∀ k : ℕ, x k ∈ Q ∧
        (∀ i : Fin m, 0 ≤ lamCon k i ∧
          (∃ z ∈ Q, IsMinOn (bregmanProxObj d (lamCon k i • df i (x k)) 1 (x k)) Q z) ∧
          dualStepVal Q d (df i (x k)) (x k) (lamCon k i) = (1 / 2 : ℝ) * (h k) ^ 2) ∧
        Fin.cases
          ((∀ i : Fin m, lamCon k i * f i (x k) < (h k) ^ 2) ∧ 0 ≤ lam k ∧
            (∃ z ∈ Q, IsMinOn (bregmanProxObj d (lam k • df0 (x k)) 1 (x k)) Q z) ∧
            dualStepVal Q d (df0 (x k)) (x k) (lam k) = (1 / 2 : ℝ) * (h k) ^ 2 ∧
            x (k + 1) = dualStepPoint Q d (df0 (x k)) (x k) (lam k))
          (fun i ↦ (h k) ^ 2 ≤ lamCon k i * f i (x k) ∧ lam k = lamCon k i ∧
            x (k + 1) = dualStepPoint Q d (df i (x k)) (x k) (lamCon k i))
          (idx k) := by rfl

section Method4Theorems

variable {m : ℕ} {Q : Set E} {d f0 : E → ℝ} {f : Fin m → E → ℝ}
  {df0 : E → StrongDual ℝ E} {df : Fin m → E → StrongDual ℝ E} {D M0 : ℝ} {M : Fin m → ℝ}
  {τ : ℕ → ℝ} {x : ℕ → E} {idx : ℕ → Fin (m + 1)} {lamCon : ℕ → Fin m → ℝ} {lam : ℕ → ℝ}
  {N : ℕ}

/-- Nonemptiness of the active objective set, local and uniform constraint violation bounds, and
weighted primal-dual inequality for trajectories of `IsMethodSGM4Traj`. -/
theorem methodSGM4_main (hτ : IsSecondOrderDivergent τ) (hN : 1 + divDelay τ 0 ≤ N)
    (hd_sc : StrongConvexOn Q 1 d) (hd_diff : ∀ z ∈ Q, DifferentiableAt ℝ d z)
    (hD : ∀ y ∈ Q, ∀ z ∈ Q, nesterovBregman d y z < D) (hfeas : (feasibleSet Q f).Nonempty)
    (hsub0 : ∀ z ∈ Q, IsSubgradOn Q f0 (df0 z) z)
    (hsub : ∀ i : Fin m, ∀ z ∈ Q, IsSubgradOn Q (f i) (df i z) z)
    (hM0 : ∀ z ∈ Q, ‖df0 z‖ ≤ M0) (hM : ∀ i : Fin m, ∀ z ∈ Q, ‖df i z‖ ≤ M i)
    (htraj : IsMethodSGM4Traj Q d f df0 df (stepBoundSeq D τ) x idx lamCon lam) :
    (activeObjSet idx τ N).Nonempty ∧
      0 < accumWeight idx lam τ N 0 ∧
      (∀ k ∈ activeObjSet idx τ N, ∀ i : Fin m,
        f i (x k) ≤ ‖df i (x k)‖ * stepBoundSeq D τ k ∧
          f i (x k) ≤ M i * stepBoundSeq D τ (windowStart τ N)) ∧
      (1 / accumWeight idx lam τ N 0) * ∑ k ∈ activeObjSet idx τ N, lam k * f0 (x k) ≤
        dualFunc Q f0 f (approxDualMult idx lam τ N) + M0 * stepBoundSeq D τ (windowStart τ N) := by
  obtain ⟨xFeas, hxFeas_Q, hxFeas_f⟩ := hfeas
  have hD_pos : 0 < D := by simpa using hD xFeas hxFeas_Q xFeas hxFeas_Q
  have hd_conv : ConvexOn ℝ Q d := strongConvexOn_zero.mp (hd_sc.mono zero_le_one)
  have htr := isMethodSGM4Traj_iff.mp htraj
  have hx : ∀ k : ℕ, x k ∈ Q := fun k ↦ (htr k).1
  have hcore := window_primal_dual_core (f0 := f0) (f := f) (M0 := M0) (idx := idx) (lam := lam)
    hτ hN hd_sc hd_diff hD ⟨xFeas, hxFeas_Q, hxFeas_f⟩ hx
    (fun k _ hk0 ↦ by
      have hk := (htr k).2.2; rw [hk0] at hk
      rcases hk with ⟨_, hlam_nn, hex, hval, hx1⟩
      exact obj_step_core hτ hD_pos hd_sc hd_diff hsub0 hM0 hx hlam_nn hex hval hx1)
    (fun k _ i hki ↦ by
      obtain ⟨hlam_i, hex_i, hval_i⟩ := (htr k).2.1 i
      have hk := (htr k).2.2; rw [hki] at hk
      rcases hk with ⟨hviol, hlam_eq, hx1⟩
      rw [← hlam_eq] at hlam_i hex_i hval_i hviol hx1
      refine ⟨hlam_i, fun xRef hxRef ↦ ?_⟩
      have hrec := nesterovBregman_dualStepPoint_le_of_exists hd_conv hex_i
        (hd_diff _ (dualStepPoint_mem_of_exists hex_i)) hxRef
      rw [← hx1, hval_i] at hrec
      have hsg := isSubgradOn_iff.mp (hsub i (x k) (hx k)) xRef hxRef
      rw [show df i (x k) (xRef - x k) = -df i (x k) (x k - xRef) by rw [← map_neg, neg_sub]] at hsg
      nlinarith [mul_le_mul_of_nonneg_left hsg hlam_i])
  refine ⟨hcore.1, hcore.2.1, fun k hk i ↦ ?_, hcore.2.2⟩
  obtain ⟨hk_ge, _, hk0⟩ := mem_activeObjSet_iff.mp hk
  obtain ⟨hlam_i, hex_i, hval_i⟩ := (htr k).2.1 i
  have hk_step := (htr k).2.2; rw [hk0] at hk_step
  have hh_pos : 0 < stepBoundSeq D τ k := mul_pos (Real.sqrt_pos.mpr (by positivity)) (hτ.pos k)
  have hlam_i_pos := pos_of_dualStepVal_eq_pos hd_sc (hx k) (hd_diff _ (hx k)) hlam_i
    (by positivity) hval_i
  have hlow_i := dualStep_mul_norm_ge_step hd_sc (hx k) (hd_diff _ (hx k)) hex_i hlam_i hh_pos.le
    hval_i
  have hfi_le1 : f i (x k) ≤ ‖df i (x k)‖ * stepBoundSeq D τ k :=
    le_of_mul_le_mul_left (by nlinarith [hk_step.1 i]) hlam_i_pos
  have hh_mono : stepBoundSeq D τ k ≤ stepBoundSeq D τ (windowStart τ N) :=
    mul_le_mul_of_nonneg_left (hτ.antitone hk_ge) (Real.sqrt_nonneg _)
  have hMi_nn : 0 ≤ M i := (norm_nonneg (df i (x k))).trans (hM i (x k) (hx k))
  exact ⟨hfi_le1, hfi_le1.trans ((mul_le_mul_of_nonneg_right (hM i (x k) (hx k)) hh_pos.le).trans
    (mul_le_mul_of_nonneg_left hh_mono hMi_nn))⟩

/-- Maximum normalized constraint violation bound over `[NeZero m]` for active objective iterates
of `IsMethodSGM4Traj`. -/
theorem methodSGM4_max_feasibility_bound [NeZero m] {k : ℕ}
    (hτ : IsSecondOrderDivergent τ) (hN : 1 + divDelay τ 0 ≤ N)
    (hd_sc : StrongConvexOn Q 1 d) (hd_diff : ∀ z ∈ Q, DifferentiableAt ℝ d z)
    (hD : ∀ y ∈ Q, ∀ z ∈ Q, nesterovBregman d y z < D) (hfeas : (feasibleSet Q f).Nonempty)
    (hsub0 : ∀ z ∈ Q, IsSubgradOn Q f0 (df0 z) z)
    (hsub : ∀ i : Fin m, ∀ z ∈ Q, IsSubgradOn Q (f i) (df i z) z)
    (hM0 : ∀ z ∈ Q, ‖df0 z‖ ≤ M0) (hM : ∀ i : Fin m, ∀ z ∈ Q, ‖df i z‖ ≤ M i)
    (hM_pos : ∀ i : Fin m, 0 < M i)
    (htraj : IsMethodSGM4Traj Q d f df0 df (stepBoundSeq D τ) x idx lamCon lam)
    (hk : k ∈ activeObjSet idx τ N) :
    Finset.univ.sup' Finset.univ_nonempty (fun i : Fin m ↦ f i (x k) / M i) ≤
      stepBoundSeq D τ (windowStart τ N) :=
  Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ (div_le_iff₀ (hM_pos i)).mpr <| by
    have h := ((methodSGM4_main hτ hN hd_sc hd_diff hD hfeas hsub0 hsub hM0 hM htraj).2.2.1
      k hk i).2
    linarith

end Method4Theorems

end CoreAnalysis

end SwitchingMethods

end Papers.arxiv_2311_13838
