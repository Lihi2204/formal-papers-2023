module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yongcun Song, Xiaoming Yuan, Hangrui Yue,
"Accelerated primal-dual methods with enlarged step sizes and operator learning for nonsmooth
optimal control problems", arXiv:2307.00296 (v2), https://arxiv.org/abs/2307.00296v2.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2307_00296.MoreauAndSchemes
public import Papers.arxiv_2307_00296.SaddleOptimality

/-!
# Primal-Dual / Linearized ADMM Trajectory Equivalence and Subproblem VIs

All-iterate trajectory bijection between the Chambolle–Pock primal-dual scheme (`pdIter`) and
linearized ADMM (`ladmmIter`) via Moreau's identity, together with the per-iteration subproblem
variational inequalities under standard Lean axioms:

- **Trajectory equivalence via Moreau's identity**: `pdInitToLadmmLam`, `ladmmInitToPdP`,
  `moreau_section22_identity`, `pdIter_eq_ladmm_step`, `pdIter_to_ladmmIter`, and
  `ladmmIter_to_pdIter`.
- **Subproblem VIs and source typo resolution**: `ladmmIter_yNext_sub_eq_zero`,
  `ladmmIter_vi_org1_repaired`, `exists_not_ladmmIter_vi_org1_literal`, `ladmmIter_vi_org2`,
  `ladmmIter_vi_org3`, `ladmmIter_vi_1`–`ladmmIter_vi_3`, and `ladmmIter_p_eq_lamNext_sub`.

## Main declarations

- `Papers.arxiv_2307_00296.pdInitToLadmmLam`, `Papers.arxiv_2307_00296.ladmmInitToPdP`,
  `Papers.arxiv_2307_00296.moreau_section22_identity`,
  `Papers.arxiv_2307_00296.pdIter_to_ladmmIter`,
  `Papers.arxiv_2307_00296.ladmmIter_to_pdIter`.
- `Papers.arxiv_2307_00296.ladmmIter_vi_org1_repaired`,
  `Papers.arxiv_2307_00296.exists_not_ladmmIter_vi_org1_literal`,
  `Papers.arxiv_2307_00296.ladmmIter_vi_org2`,
  `Papers.arxiv_2307_00296.ladmmIter_vi_org3`,
  `Papers.arxiv_2307_00296.ladmmIter_vi_1`, `Papers.arxiv_2307_00296.ladmmIter_vi_2`,
  `Papers.arxiv_2307_00296.ladmmIter_vi_3`,
  `Papers.arxiv_2307_00296.ladmmIter_p_eq_lamNext_sub`.

## Source correspondence

Anchored to `PDOL_final_1.tex` (`arXiv:2307.00296v2`, lines
324–397): `\label{pdn1}`–`\label{b3}`, `\label{VIorg1}`–`\label{VIkplus1}`,
`\label{defpk}`.

## Formalization Notes

- In `arXiv:2307.00296v2` (`PDOL_final_1.tex`, line 377), the first subproblem
  variational inequality writes $y^k - y_d - s(Su^k - y^{k+1}) - \lambda^k$ in the second slot.
  For $y^0 \neq y^1$ at $k = 0$ this equals $y^0 - y^1 \neq 0$, so the literal inequality fails
  (`exists_not_ladmmIter_vi_org1_literal`, and also on $L^2(\Omega)$ in `EllipticPDEControl`).
  Replacing $y^k$ by $y^{k+1}$ gives `ladmmIter_vi_org1_repaired`, matching `\label{VIkplus1}` via
  $p^k = \lambda^k + s(Su^k - y^{k+1})$.
-/

public section

namespace Papers.arxiv_2307_00296

open Filter Set Topology
open scoped NNReal InnerProductSpace

private lemma ereal_add_coe_le_iff {a b : EReal} {c : ℝ} :
    a + (c : EReal) ≤ b + (c : EReal) ↔ a ≤ b := by
  induction a <;> induction b <;> simp [← EReal.coe_add, EReal.bot_add]

/-! ### Trajectory Equivalence Between Primal-Dual and Linearized ADMM -/

section Section22Equivalence

section InitMaps
variable {U Y : Type*} [NormedAddCommGroup U] [NormedAddCommGroup Y] [NormedSpace ℝ U]
  [InnerProductSpace ℝ Y] (S : U →L[ℝ] Y) (y_d : Y)

/-- Initial dual-to-multiplier map $\lambda^0 = (1 + s) p^0 - s(S u^0 - y_d)$. -/
noncomputable def pdInitToLadmmLam (s : ℝ) (u0 : U) (p0 : Y) : Y :=
  (1 + s) • p0 - s • (S u0 - y_d)
theorem pdInitToLadmmLam_def (s : ℝ) (u0 : U) (p0 : Y) :
    pdInitToLadmmLam S y_d s u0 p0 = (1 + s) • p0 - s • (S u0 - y_d) := by rfl
@[simp, grind =] theorem pdInitToLadmmLam_apply (s : ℝ) (u0 : U) (p0 : Y) :
    pdInitToLadmmLam S y_d s u0 p0 = (1 + s) • p0 - s • (S u0 - y_d) := by rfl

/-- Initial multiplier-to-dual map $p^0 = \lambda^0 + s(S u^0 - y^1)$. -/
noncomputable def ladmmInitToPdP (s : ℝ) (u0 : U) (lam0 : Y) : Y :=
  lam0 + s • (S u0 - ladmmYStep S y_d s u0 lam0)
theorem ladmmInitToPdP_def (s : ℝ) (u0 : U) (lam0 : Y) :
    ladmmInitToPdP S y_d s u0 lam0 = lam0 + s • (S u0 - ladmmYStep S y_d s u0 lam0) := by rfl
@[simp, grind =] theorem ladmmInitToPdP_apply (s : ℝ) (u0 : U) (lam0 : Y) :
    ladmmInitToPdP S y_d s u0 lam0 = lam0 + s • (S u0 - ladmmYStep S y_d s u0 lam0) := by rfl

/-- Right-inverse property of the initial correspondence between `pdIter` and `ladmmIter`. -/
theorem ladmmInitToPdP_pdInitToLadmmLam {s : ℝ} (hs : 0 < s) (u0 : U) (p0 : Y) :
    ladmmInitToPdP S y_d s u0 (pdInitToLadmmLam S y_d s u0 p0) = p0 := by
  have hd : (1 + s) ≠ 0 := by positivity
  have hy1 : ladmmYStep S y_d s u0 (pdInitToLadmmLam S y_d s u0 p0) = p0 + y_d := by
    rw [ladmmYStep_def, pdInitToLadmmLam_def,
      show y_d + s • S u0 + ((1 + s) • p0 - s • (S u0 - y_d)) = (1 + s) • (p0 + y_d) by module,
      smul_smul, one_div_mul_cancel hd, one_smul]
  rw [ladmmInitToPdP_def, hy1, pdInitToLadmmLam_def]; module

/-- Left-inverse property of the initial correspondence between `pdIter` and `ladmmIter`. -/
theorem pdInitToLadmmLam_ladmmInitToPdP {s : ℝ} (hs : 0 < s) (u0 : U) (lam0 : Y) :
    pdInitToLadmmLam S y_d s u0 (ladmmInitToPdP S y_d s u0 lam0) = lam0 := by
  have hd : (1 + s) ≠ 0 := by positivity
  have h1 : (1 + s) • ladmmYStep S y_d s u0 lam0 = y_d + s • S u0 + lam0 := by
    rw [ladmmYStep_def, smul_smul, mul_one_div, div_self hd, one_smul]
  rw [pdInitToLadmmLam_def, ladmmInitToPdP_def]
  calc (1 + s) • (lam0 + s • (S u0 - ladmmYStep S y_d s u0 lam0)) - s • (S u0 - y_d)
      = (1 + s) • lam0 + s • ((1 + s) • S u0 - (1 + s) • ladmmYStep S y_d s u0 lam0) -
          s • (S u0 - y_d) := by module
    _ = (1 + s) • lam0 + s • ((1 + s) • S u0 - (y_d + s • S u0 + lam0)) -
          s • (S u0 - y_d) := by rw [h1]
    _ = lam0 := by module

end InitMaps

section MoreauBridge

variable {U Y : Type*} [NormedAddCommGroup U] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [NormedSpace ℝ U] [CompleteSpace Y] (S : U →L[ℝ] Y) (y_d : Y)

/-- Closed-form proximal evaluation of $f^*$ at $\lambda + s S u$ with step size $s > 0$. -/
theorem proximalOp_fenchelConjugate_trackingCostEReal {s : ℝ} (hs : 0 < s) (u : U) (lam : Y) :
    VariationalAnalysis.proximalOp (TauCeti.fenchelConjugate (innerₗ Y) (trackingCostEReal y_d))
        (Real.toNNReal s) (lam + s • S u) =
      (1 / (1 + 1 / s)) • (S u + (1 / s) • lam - y_d) := by
  symm; rw [← isMinOn_proximal_iff (isProperPotential_fenchelConjugate_trackingCostEReal y_d)
    (TauCeti.convex_epigraph_fenchelConjugate (innerₗ Y) (trackingCostEReal y_d))
    (TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ (trackingCostEReal y_d)) hs
    (lam + s • S u)]
  have hmax := (isMaxOn_pdDualStep_rewritten_iff S y_d hs u lam
    (pdDualStep S y_d s u lam)).2 rfl
  rw [pdDualStep_def] at hmax; rw [isMinOn_univ_iff]; intro q; rw [isMaxOn_iff] at hmax
  have hsign : ∀ z : Y, TauCeti.fenchelConjugate (innerₗ Y) (trackingCostEReal y_d) z +
      (((1 / (2 * s)) * ‖z - (lam + s • S u)‖ ^ 2 : ℝ) : EReal) =
      -(-TauCeti.fenchelConjugate (innerₗ Y) (trackingCostEReal y_d) z -
        (((1 / (2 * s)) * ‖z - (lam + s • S u)‖ ^ 2 : ℝ) : EReal)) := fun z ↦ by
    rw [fenchelConjugate_trackingCostEReal, ← EReal.coe_neg, ← EReal.coe_sub, ← EReal.coe_neg,
      ← EReal.coe_add, EReal.coe_eq_coe_iff]; ring
  rw [hsign, hsign]; exact EReal.neg_le_neg_iff.2 (hmax q (mem_univ q))

/-- Closed-form dual proximal evaluation of $f^{**}$ at $s^{-1}(\lambda + s S u)$, recovering
`ladmmYStep`. -/
theorem proximalOp_biconjugate_trackingCostEReal {s : ℝ} (hs : 0 < s) (u : U) (lam : Y) :
    VariationalAnalysis.proximalOp (TauCeti.fenchelConjugate (innerₗ Y)
          (TauCeti.fenchelConjugate (innerₗ Y) (trackingCostEReal y_d)))
        (Real.toNNReal s⁻¹) (s⁻¹ • (lam + s • S u)) = ladmmYStep S y_d s u lam := by
  symm; rw [← isMinOn_fenchelConjugate_proximal_iff
    (isProperPotential_fenchelConjugate_trackingCostEReal y_d)
    (TauCeti.convex_epigraph_fenchelConjugate (innerₗ Y) (trackingCostEReal y_d))
    (TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ (trackingCostEReal y_d)) hs
    (lam + s • S u)]
  simp_rw [biconjugate_trackingCostEReal]
  have hmin := (isMinOn_ladmmYStep_iff S y_d hs u lam (ladmmYStep S y_d s u lam)).2 rfl
  set C : ℝ := ⟪lam, S u⟫_ℝ + (s / 2) * ‖S u‖ ^ 2
  have hshift : ∀ z : Y, trackingCostEReal y_d z +
        (((s / 2) * ‖z - s⁻¹ • (lam + s • S u)‖ ^ 2 : ℝ) : EReal) =
      (trackingCostEReal y_d z +
        ((-⟪z, s • S u⟫_ℝ + (s / 2) * ‖z - (1 / s) • lam‖ ^ 2 : ℝ) : EReal)) + (C : EReal) :=
    fun z ↦ by
      rw [trackingCostEReal_def, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add,
        EReal.coe_eq_coe_iff, show z - s⁻¹ • (lam + s • S u) = (z - (1 / s) • lam) - S u by
          rw [smul_add, smul_smul, inv_mul_cancel₀ hs.ne', one_smul, one_div]; abel,
        norm_sub_sq_real, inner_sub_left, real_inner_smul_left, real_inner_smul_right, one_div]
      have hid : s * (s⁻¹ * ⟪lam, S u⟫_ℝ) = ⟪lam, S u⟫_ℝ := by field_simp [hs.ne']
      dsimp only [C]; linarith
  rw [isMinOn_univ_iff] at hmin ⊢; intro z
  rw [hshift, hshift, ereal_add_coe_le_iff]; exact hmin z

/-- Scaled Moreau decomposition identity splitting $\lambda + s S u$ into the dual update and
$s$ times `ladmmYStep`. -/
theorem moreau_section22_identity {s : ℝ} (hs : 0 < s) (u : U) (lam : Y) : lam + s • S u =
      (1 / (1 + 1 / s)) • (S u + (1 / s) • lam - y_d) + s • ladmmYStep S y_d s u lam := by
  have hmor := moreau_identity_scaled (isProperPotential_fenchelConjugate_trackingCostEReal y_d)
    (TauCeti.convex_epigraph_fenchelConjugate (innerₗ Y) (trackingCostEReal y_d))
    (TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ (trackingCostEReal y_d)) hs
    (lam + s • S u)
  rwa [proximalOp_fenchelConjugate_trackingCostEReal S y_d hs u lam,
    proximalOp_biconjugate_trackingCostEReal S y_d hs u lam] at hmor

/-- One-step algebraic equivalence between the primal-dual dual update and the linearized ADMM
$y$- and $\lambda$-updates via Moreau's identity. -/
theorem pdIter_eq_ladmm_step {s : ℝ} (hs : 0 < s) {u uNext : U} {p lamNext : Y}
    (hlam : lamNext = p + s • S (uNext - u)) :
    let pNext := pdDualStep S y_d s (pdExtrapolate u uNext) p
    let yNext2 := ladmmYStep S y_d s uNext lamNext
    lamNext + s • S uNext = pNext + s • yNext2 ∧ pNext = lamNext + s • (S uNext - yNext2) := by
  intro pNext yNext2
  have hp_eq : pNext = (1 / (1 + 1 / s)) • (S uNext + (1 / s) • lamNext - y_d) := by
    dsimp only [pNext]; rw [pdDualStep_def, pdExtrapolate_def]; congr 1
    rw [hlam, map_sub, map_smul, map_sub, smul_add, smul_smul, one_div_mul_cancel hs.ne',
      one_smul]; module
  have hmor := moreau_section22_identity S y_d hs uNext lamNext; rw [← hp_eq] at hmor
  exact ⟨hmor, by rw [show lamNext + s • (S uNext - yNext2) = (lamNext + s • S uNext) -
    s • yNext2 by module, hmor, add_sub_cancel_right]⟩

end MoreauBridge

section TrajectoryBijection

variable {U Y : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] (S : U →L[ℝ] Y) (y_d : Y)

/-- Forward all-iterate trajectory bijection from `pdIter` to `ladmmIter` under
$\lambda^0 = (1 + s) p^0 - s(S u^0 - y_d)$. -/
theorem pdIter_to_ladmmIter (α : ℝ) (θ : U → EReal) (r : ℝ) {s : ℝ} (hs : 0 < s)
    (u0 : U) (p0 y0 : Y) (k : ℕ) :
    let lam0 := pdInitToLadmmLam S y_d s u0 p0
    let pd := pdIter S y_d α θ r s u0 p0; let ad := ladmmIter S y_d α θ r s u0 y0 lam0
    (ad k).1 = (pd k).1 ∧
      (pd k).2 = (ad k).2.2 + s • (S (ad k).1 - ladmmYStep S y_d s (ad k).1 (ad k).2.2) ∧
      (ad (k + 1)).2.1 = (pd k).2 + y_d ∧
      (ad (k + 1)).2.2 = (pd k).2 + s • S ((pd (k + 1)).1 - (pd k).1) := by
  intro lam0 pd ad
  have hmain : ∀ n : ℕ, (ad n).1 = (pd n).1 ∧
      (pd n).2 = (ad n).2.2 + s • (S (ad n).1 - ladmmYStep S y_d s (ad n).1 (ad n).2.2) := by
    intro n; induction n with
    | zero => refine ⟨by simp [ad, pd], ?_⟩
              simpa only [ad, pd, ladmmIter_zero, pdIter_zero, ladmmInitToPdP_def] using
                (ladmmInitToPdP_pdInitToLadmmLam S y_d hs u0 p0).symm
    | succ n ihn =>
      obtain ⟨hu_eq, hp_eq⟩ := ihn
      have hu_next : (ad (n + 1)).1 = (pd (n + 1)).1 := by
        dsimp only [ad, pd]; rw [ladmmIter_succ, pdIter_succ, ladmmUStep_def, hu_eq]
        have hp' : (pd n).2 =
            (ad n).2.2 + s • (S (pd n).1 - ladmmYStep S y_d s (pd n).1 (ad n).2.2) := by
          simpa only [hu_eq] using hp_eq
        rw [← hp']
      have hlam_next : (ad (n + 1)).2.2 = (pd n).2 + s • S ((pd (n + 1)).1 - (pd n).1) := by
        have h1 : (ad (n + 1)).2.2 = ladmmLamStep S s (ad (n + 1)).1
            (ladmmYStep S y_d s (ad n).1 (ad n).2.2) (ad n).2.2 := by
          dsimp only [ad]; rw [ladmmIter_succ]
        rw [h1, ladmmLamStep_def, hu_next, hu_eq, hp_eq, hu_eq, map_sub]; module
      have hstep := pdIter_eq_ladmm_step S y_d hs hlam_next
      refine ⟨hu_next, ?_⟩; simpa only [pd, pdIter_succ, hu_eq, hu_next] using hstep.2
  obtain ⟨hu_eq, hp_eq⟩ := hmain k
  have hy_next : (ad (k + 1)).2.1 = (pd k).2 + y_d := by
    have hd : 1 + s ≠ 0 := by positivity
    have hlin : (1 + s) • ladmmYStep S y_d s (ad k).1 (ad k).2.2 =
        y_d + s • S (ad k).1 + (ad k).2.2 := by
      rw [ladmmYStep_def, smul_smul, mul_one_div, div_self hd, one_smul]
    have had_y : (ad (k + 1)).2.1 = ladmmYStep S y_d s (ad k).1 (ad k).2.2 := by
      dsimp only [ad]; rw [ladmmIter_succ]
    rw [had_y, hp_eq]
    exact eq_of_sub_eq_zero (by
      rw [show ladmmYStep S y_d s (ad k).1 (ad k).2.2 -
          ((ad k).2.2 + s • (S (ad k).1 - ladmmYStep S y_d s (ad k).1 (ad k).2.2) + y_d) =
          (1 + s) • ladmmYStep S y_d s (ad k).1 (ad k).2.2 -
            (y_d + s • S (ad k).1 + (ad k).2.2) by module, hlin, sub_self])
  have hlam_next : (ad (k + 1)).2.2 = (pd k).2 + s • S ((pd (k + 1)).1 - (pd k).1) := by
    have h1 : (ad (k + 1)).2.2 = ladmmLamStep S s (ad (k + 1)).1
        (ladmmYStep S y_d s (ad k).1 (ad k).2.2) (ad k).2.2 := by
      dsimp only [ad]; rw [ladmmIter_succ]
    rw [h1, ladmmLamStep_def, (hmain (k + 1)).1, hp_eq, hu_eq, map_sub]; module
  exact ⟨hu_eq, hp_eq, hy_next, hlam_next⟩

/-- Inverse all-iterate trajectory bijection from `ladmmIter` to `pdIter` under
$p^0 = \lambda^0 + s(S u^0 - y^1)$. -/
theorem ladmmIter_to_pdIter (α : ℝ) (θ : U → EReal) (r : ℝ) {s : ℝ} (hs : 0 < s)
    (u0 : U) (y0 lam0 : Y) (k : ℕ) :
    let p0 := ladmmInitToPdP S y_d s u0 lam0
    let pd := pdIter S y_d α θ r s u0 p0; let ad := ladmmIter S y_d α θ r s u0 y0 lam0
    (pd k).1 = (ad k).1 ∧
      (pd k).2 = (ad k).2.2 + s • (S (ad k).1 - ladmmYStep S y_d s (ad k).1 (ad k).2.2) ∧
      (ad (k + 1)).2.1 = (pd k).2 + y_d ∧
      (ad (k + 1)).2.2 = (pd k).2 + s • S ((pd (k + 1)).1 - (pd k).1) := by
  intro p0 pd ad
  have h := pdIter_to_ladmmIter S y_d α θ r hs u0 p0 y0 k; dsimp only at h
  rw [pdInitToLadmmLam_ladmmInitToPdP S y_d hs u0 lam0] at h
  exact ⟨h.1.symm, h.2.1, h.2.2.1, h.2.2.2⟩

end TrajectoryBijection

end Section22Equivalence

/-! ### Subproblem Variational Inequalities -/

section SubproblemVIs

/-- Counterexample showing that the literal first variational inequality with $y^k$ fails whenever
$y^0 \neq y^1$. -/
theorem exists_not_ladmmIter_vi_org1_literal :
    ∃ (y_d u0 y0 lam0 y : ℝ),
      let cur := ladmmIter (ContinuousLinearMap.id ℝ ℝ) y_d 1 (fun _ ↦ (0 : EReal)) 1 1
        u0 y0 lam0 0
      let next := ladmmIter (ContinuousLinearMap.id ℝ ℝ) y_d 1 (fun _ ↦ (0 : EReal)) 1 1
        u0 y0 lam0 1
      ⟪y - next.2.1, cur.2.1 - y_d - (1 : ℝ) • (ContinuousLinearMap.id ℝ ℝ cur.1 - next.2.1) -
        cur.2.2⟫_ℝ < 0 := by
  refine ⟨0, 0, 1, 0, -1, ?_⟩; simp [ladmmIter_zero, ladmmIter_succ]

variable {U Y : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] (S : U →L[ℝ] Y) (y_d : Y)

/-- Exact vanishing of the $y$-subproblem optimality residual for `ladmmIter`. -/
theorem ladmmIter_yNext_sub_eq_zero (α : ℝ) (θ : U → EReal) (r : ℝ) {s : ℝ} (hs : 0 < s)
    (u0 : U) (y0 lam0 : Y) (k : ℕ) :
    let cur := ladmmIter S y_d α θ r s u0 y0 lam0 k
    let next := ladmmIter S y_d α θ r s u0 y0 lam0 (k + 1)
    next.2.1 - y_d - s • (S cur.1 - next.2.1) - cur.2.2 = 0 := by
  intro cur next; have hd : 1 + s ≠ 0 := by positivity
  have hnext_y : next.2.1 = ladmmYStep S y_d s cur.1 cur.2.2 := by
    dsimp only [next, cur]; rw [ladmmIter_succ]
  have hlin : (1 + s) • next.2.1 = y_d + s • S cur.1 + cur.2.2 := by
    rw [hnext_y, ladmmYStep_def, smul_smul, mul_one_div, div_self hd, one_smul]
  rw [show next.2.1 - y_d - s • (S cur.1 - next.2.1) - cur.2.2 =
    (1 + s) • next.2.1 - (y_d + s • S cur.1 + cur.2.2) by module, hlin, sub_self]

/-- Repaired first subproblem variational inequality for `ladmmIter` (with $y^{k+1}$). -/
theorem ladmmIter_vi_org1_repaired (α : ℝ) (θ : U → EReal) (r : ℝ) {s : ℝ} (hs : 0 < s)
    (u0 : U) (y0 lam0 : Y) (k : ℕ) (y : Y) :
    let cur := ladmmIter S y_d α θ r s u0 y0 lam0 k
    let next := ladmmIter S y_d α θ r s u0 y0 lam0 (k + 1)
    0 ≤ ⟪y - next.2.1, next.2.1 - y_d - s • (S cur.1 - next.2.1) - cur.2.2⟫_ℝ := by
  intro cur next; rw [ladmmIter_yNext_sub_eq_zero S y_d α θ r hs u0 y0 lam0 k, inner_zero_right]

/-- Finiteness of $\theta(u^{k+1})$ along `ladmmIter`. -/
theorem ladmmIter_theta_ne_top {α : ℝ} (hα : 0 ≤ α) {θ : U → EReal}
    (hθ_prop : VariationalAnalysis.IsProperPotential θ)
    (hθ_conv : Convex ℝ {p : U × ℝ | θ p.1 ≤ p.2}) (hθ_lsc : LowerSemicontinuous θ)
    {r : ℝ} (hr : 0 < r) (s : ℝ) (u0 : U) (y0 lam0 : Y) (k : ℕ) :
    θ (ladmmIter S y_d α θ r s u0 y0 lam0 (k + 1)).1 ≠ ⊤ := by
  rw [← controlRegFunctional_ne_top_iff α, ladmmIter_succ, ladmmUStep_def, pdPrimalStep_def]
  exact VariationalAnalysis.apply_proximalOp_ne_top
    (isProperPotential_controlRegFunctional α hθ_prop)
    (convex_epigraph_controlRegFunctional hα hθ_prop.ne_bot hθ_conv)
    (lowerSemicontinuous_controlRegFunctional α hθ_prop.ne_bot hθ_lsc)
    (Real.toNNReal_pos.2 hr) _

/-- Second subproblem variational inequality (real-valued) for `ladmmIter`. -/
theorem ladmmIter_vi_org2 {α : ℝ} (hα : 0 ≤ α) {θ : U → EReal}
    (hθ_prop : VariationalAnalysis.IsProperPotential θ)
    (hθ_conv : Convex ℝ {p : U × ℝ | θ p.1 ≤ p.2}) (hθ_lsc : LowerSemicontinuous θ)
    {r : ℝ} (hr : 0 < r) (s : ℝ) (u0 : U) (y0 lam0 : Y) (k : ℕ) {u : U} (hu : θ u ≠ ⊤) :
    let cur := ladmmIter S y_d α θ r s u0 y0 lam0 k
    let next := ladmmIter S y_d α θ r s u0 y0 lam0 (k + 1)
    0 ≤ (θ u).toReal - (θ next.1).toReal +
      ⟪u - next.1, α • next.1 +
        ContinuousLinearMap.adjoint S (cur.2.2 + s • (S cur.1 - next.2.1)) +
        (1 / r) • (next.1 - cur.1)⟫_ℝ := by
  intro cur next
  have huNext_top := ladmmIter_theta_ne_top S y_d hα hθ_prop hθ_conv hθ_lsc hr s u0 y0 lam0 k
  have hnext_u : next.1 = ladmmUStep S α θ r s cur.1 next.2.1 cur.2.2 := by
    dsimp only [next, cur]; rw [ladmmIter_succ]
  have hmin := (isMinOn_ladmmUStep_iff S hα hθ_prop hθ_conv hθ_lsc hr s cur.1 next.2.1 cur.2.2
    next.1).2 hnext_u
  rw [isMinOn_univ_iff] at hmin; let p := cur.2.2 + s • (S cur.1 - next.2.1)
  refine vi_of_isMinOn_add_quad
    (Q := fun u' : U ↦ (α / 2) * ‖u'‖ ^ 2 + ⟪p, S u'⟫_ℝ + (1 / (2 * r)) * ‖u' - cur.1‖ ^ 2)
    hθ_conv hθ_prop.ne_bot huNext_top hu (fun w ↦ ?_) ?_
  · have hw := hmin w
    rw [controlRegFunctional_def, controlRegFunctional_def] at hw
    induction htw : θ w with
    | bot => exact absurd htw (hθ_prop.ne_bot w)
    | top => rw [EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top
    | coe rw' =>
      rw [← EReal.coe_toReal huNext_top (hθ_prop.ne_bot next.1)] at hw ⊢
      simp only [htw, ← EReal.coe_add, EReal.coe_le_coe_iff] at hw ⊢; linarith
  · refine ⟨(α / 2) * ‖u - next.1‖ ^ 2 + (1 / (2 * r)) * ‖u - next.1‖ ^ 2, fun t ↦ ?_⟩
    rw [show next.1 + t • (u - next.1) - cur.1 = (next.1 - cur.1) + t • (u - next.1) by abel,
      norm_add_sq_real, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      map_add, map_smul, inner_add_right]
    simp only [inner_add_right, real_inner_smul_right]
    rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm (S (u - next.1)) p,
      real_inner_comm (u - next.1) next.1, real_inner_comm (u - next.1) (next.1 - cur.1)]
    field_simp [hr.ne']; ring

/-- Second subproblem variational inequality (extended-real) for `ladmmIter`. -/
theorem ladmmIter_vi_org2_ereal {α : ℝ} (hα : 0 ≤ α) {θ : U → EReal}
    (hθ_prop : VariationalAnalysis.IsProperPotential θ)
    (hθ_conv : Convex ℝ {p : U × ℝ | θ p.1 ≤ p.2}) (hθ_lsc : LowerSemicontinuous θ)
    {r : ℝ} (hr : 0 < r) (s : ℝ) (u0 : U) (y0 lam0 : Y) (k : ℕ) (u : U) :
    let cur := ladmmIter S y_d α θ r s u0 y0 lam0 k
    let next := ladmmIter S y_d α θ r s u0 y0 lam0 (k + 1)
    0 ≤ θ u - θ next.1 +
      ((⟪u - next.1, α • next.1 +
        ContinuousLinearMap.adjoint S (cur.2.2 + s • (S cur.1 - next.2.1)) +
        (1 / r) • (next.1 - cur.1)⟫_ℝ : ℝ) : EReal) := by
  intro cur next
  have huNext_top := ladmmIter_theta_ne_top S y_d hα hθ_prop hθ_conv hθ_lsc hr s u0 y0 lam0 k
  have huNext_eq : θ next.1 = ((θ next.1).toReal : EReal) :=
    (EReal.coe_toReal huNext_top (hθ_prop.ne_bot next.1)).symm
  rcases eq_or_ne (θ u) ⊤ with hut | hut
  · rw [hut, huNext_eq, EReal.top_sub_coe, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    exact le_top
  · have hreal := ladmmIter_vi_org2 S y_d hα hθ_prop hθ_conv hθ_lsc hr s u0 y0 lam0 k hut
    rw [← EReal.coe_toReal hut (hθ_prop.ne_bot u), huNext_eq, ← EReal.coe_sub, ← EReal.coe_add,
      ← EReal.coe_zero, EReal.coe_le_coe_iff]; exact hreal

/-- Third subproblem identity for `ladmmIter`. -/
theorem ladmmIter_vi_org3 (α : ℝ) (θ : U → EReal) (r : ℝ) {s : ℝ} (hs : 0 < s) (u0 : U)
    (y0 lam0 : Y) (k : ℕ) :
    let cur := ladmmIter S y_d α θ r s u0 y0 lam0 k
    let next := ladmmIter S y_d α θ r s u0 y0 lam0 (k + 1)
    (1 / s) • (next.2.2 - cur.2.2) - (S next.1 - next.2.1) = 0 := by
  intro cur next
  have hnext_lam : next.2.2 = ladmmLamStep S s next.1 next.2.1 cur.2.2 := by
    dsimp only [next, cur]; rw [ladmmIter_succ]
  rw [hnext_lam, ladmmLamStep_def, add_sub_cancel_left, smul_smul, one_div_mul_cancel hs.ne',
    one_smul, sub_self]

/-- First reformulated subproblem VI with $p^k = \lambda^k + s(Su^k - y^{k+1})$. -/
theorem ladmmIter_vi_1 (α : ℝ) (θ : U → EReal) (r : ℝ) {s : ℝ} (hs : 0 < s) (u0 : U)
    (y0 lam0 : Y) (k : ℕ) (y : Y) :
    let cur := ladmmIter S y_d α θ r s u0 y0 lam0 k
    let next := ladmmIter S y_d α θ r s u0 y0 lam0 (k + 1)
    let pk := cur.2.2 + s • (S cur.1 - next.2.1)
    0 ≤ ⟪y - next.2.1, next.2.1 - y_d - pk⟫_ℝ := by
  intro cur next pk
  have h := ladmmIter_vi_org1_repaired S y_d α θ r hs u0 y0 lam0 k y; dsimp only at h
  rwa [show next.2.1 - y_d - s • (S cur.1 - next.2.1) - cur.2.2 =
    next.2.1 - y_d - pk by dsimp only [pk]; abel] at h

/-- Second reformulated subproblem VI (real-valued) with $p^k = \lambda^k + s(Su^k - y^{k+1})$. -/
theorem ladmmIter_vi_2 {α : ℝ} (hα : 0 ≤ α) {θ : U → EReal}
    (hθ_prop : VariationalAnalysis.IsProperPotential θ)
    (hθ_conv : Convex ℝ {p : U × ℝ | θ p.1 ≤ p.2}) (hθ_lsc : LowerSemicontinuous θ)
    {r : ℝ} (hr : 0 < r) (s : ℝ) (u0 : U) (y0 lam0 : Y) (k : ℕ) {u : U} (hu : θ u ≠ ⊤) :
    let cur := ladmmIter S y_d α θ r s u0 y0 lam0 k
    let next := ladmmIter S y_d α θ r s u0 y0 lam0 (k + 1)
    let pk := cur.2.2 + s • (S cur.1 - next.2.1)
    0 ≤ (θ u).toReal - (θ next.1).toReal +
      ⟪u - next.1, α • next.1 + ContinuousLinearMap.adjoint S pk + (1 / r) • (next.1 - cur.1)⟫_ℝ :=
  ladmmIter_vi_org2 S y_d hα hθ_prop hθ_conv hθ_lsc hr s u0 y0 lam0 k hu

/-- Second reformulated subproblem VI (extended-real) with $p^k = \lambda^k + s(Su^k - y^{k+1})$.
-/
theorem ladmmIter_vi_2_ereal {α : ℝ} (hα : 0 ≤ α) {θ : U → EReal}
    (hθ_prop : VariationalAnalysis.IsProperPotential θ)
    (hθ_conv : Convex ℝ {p : U × ℝ | θ p.1 ≤ p.2}) (hθ_lsc : LowerSemicontinuous θ)
    {r : ℝ} (hr : 0 < r) (s : ℝ) (u0 : U) (y0 lam0 : Y) (k : ℕ) (u : U) :
    let cur := ladmmIter S y_d α θ r s u0 y0 lam0 k
    let next := ladmmIter S y_d α θ r s u0 y0 lam0 (k + 1)
    let pk := cur.2.2 + s • (S cur.1 - next.2.1)
    0 ≤ θ u - θ next.1 +
      ((⟪u - next.1, α • next.1 + ContinuousLinearMap.adjoint S pk +
        (1 / r) • (next.1 - cur.1)⟫_ℝ : ℝ) : EReal) :=
  ladmmIter_vi_org2_ereal S y_d hα hθ_prop hθ_conv hθ_lsc hr s u0 y0 lam0 k u

/-- Third reformulated subproblem VI with $p^k = \lambda^k + s(Su^k - y^{k+1})$. -/
theorem ladmmIter_vi_3 (α : ℝ) (θ : U → EReal) (r : ℝ) {s : ℝ} (hs : 0 < s) (u0 : U)
    (y0 lam0 : Y) (k : ℕ) (lam : Y) :
    let cur := ladmmIter S y_d α θ r s u0 y0 lam0 k
    let next := ladmmIter S y_d α θ r s u0 y0 lam0 (k + 1)
    let pk := cur.2.2 + s • (S cur.1 - next.2.1)
    0 ≤ ⟪lam - pk, (1 / s) • (next.2.2 - cur.2.2) - (S next.1 - next.2.1)⟫_ℝ := by
  intro cur next pk; rw [ladmmIter_vi_org3 S y_d α θ r hs u0 y0 lam0 k, inner_zero_right]

/-- Relation $p^k = \lambda^{k+1} - s S(u^{k+1} - u^k)$. -/
theorem ladmmIter_p_eq_lamNext_sub (α : ℝ) (θ : U → EReal) (r s : ℝ) (u0 : U)
    (y0 lam0 : Y) (k : ℕ) :
    let cur := ladmmIter S y_d α θ r s u0 y0 lam0 k
    let next := ladmmIter S y_d α θ r s u0 y0 lam0 (k + 1)
    cur.2.2 + s • (S cur.1 - next.2.1) = next.2.2 - s • S (next.1 - cur.1) := by
  intro cur next
  have hnext_lam : next.2.2 = ladmmLamStep S s next.1 next.2.1 cur.2.2 := by
    dsimp only [next, cur]; rw [ladmmIter_succ]
  rw [hnext_lam, ladmmLamStep_def, map_sub]; module

end SubproblemVIs

end Papers.arxiv_2307_00296
