module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chuan He, Le Peng, Ju Sun, "Federated
   Learning with Convex Global and Local Constraints", arXiv:2310.10117 (v3),
   https://arxiv.org/abs/2310.10117. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_10117.LocalLipschitz

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Inexact ADMM Subproblem Solver: Consensus Formulation and Output Optimality

Consensus reformulation, augmented Lagrangian equivalences, subproblem differential calculus, and
first-order stationarity output guarantee (`thm:output-alg1`) for Algorithm 2 of
`arXiv:2310.10117v3` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `FiniteSumComposite.consensusObj`, `FiniteSumComposite.consensusAugLag`,
  `FiniteSumComposite.isMinOn_totalObj_iff_consensus`,
  `FiniteSumComposite.isMinOn_consensusAugLag_w_iff_admmServerSub`,
  `FiniteSumComposite.isMinOn_consensusAugLag_u_iff_admmClientSub`:
  consensus reformulation and augmented Lagrangian equivalences (`pb:consens`, `AL-consensus-F`,
  `w-admm`, `u-admm`).
- `FiniteSumComposite.strongConvexOn_totalSmooth`,
  `FiniteSumComposite.existsUnique_isMinOn_totalObj`,
  `FiniteSumComposite.exists_subgradient_h_of_isMinOn_totalObj`:
  strong convexity, unique minimizer, and first-order optimality (`opt-starF`).
- `FiniteSumComposite.linfEDist_subdifferential_totalObj_le_of_innerStopCond`:
  stationarity guarantee upon termination of the inexact ADMM inner loop (`thm:output-alg1`).

## Source correspondence

- `main.tex:390-404`: `consensusObj`, `consensusAugLag`, `isMinOn_totalObj_iff_consensus`,
  `isMinOn_consensusAugLag_w_iff_admmServerSub`,
  `isMinOn_consensusAugLag_u_iff_admmClientSub`.
- `main.tex:426-428, 821-846`:
  `linfEDist_subdifferential_totalObj_le_of_innerStopCond`.
- `main.tex:857-869`:
  `server_subgradient_eq`, `exists_subgradient_h_of_isMinOn_totalObj`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2310_10117

open Filter PaperLib.Optimization.FirstOrder Set Topology
open scoped ENNReal NNReal InnerProductSpace

section Helpers

private lemma convexOn_of_strongConvexOn_univ {d : ℕ} {m : ℝ} {u : PrimalSpace d → ℝ}
    (hm : 0 ≤ m) (hu : StrongConvexOn Set.univ m u) : ConvexOn ℝ Set.univ u := by
  have hq : ConvexOn ℝ Set.univ (fun z : PrimalSpace d ↦ (m / 2) * ‖z‖ ^ 2) := by
    simpa only [zero_add, sub_zero] using
      (PaperLib.Optimization.isWeaklyConvexOn_of_convexOn (convexOn_const 0 convex_univ) :
        PaperLib.Optimization.IsWeaklyConvexOn 0 (fun _ : PrimalSpace d ↦ (0 : ℝ))
          Set.univ).convexOn_add_mul_norm_sub_sq (μ := m / 2) (by linarith) 0
  exact ((strongConvexOn_iff_convex.mp hu).add hq).congr
    fun _ _ ↦ by simp only [Pi.add_apply]; ring

private lemma isClosed_subdifferential_primal {d : ℕ} (f : PrimalSpace d → EReal)
    (w : PrimalSpace d) : IsClosed (TauCeti.subdifferential (innerₗ (PrimalSpace d)) f w) :=
  TauCeti.isClosed_subdifferential (B := innerₗ (PrimalSpace d)) (fun x ↦ by
    rw [show ⇑(innerₗ (PrimalSpace d) x) = ⇑(innerSL ℝ x) by ext y; simp]
    exact (innerSL ℝ x).continuous) f w

private lemma ereal_add_coe_le_iff {a b : EReal} (c : ℝ) :
    a + (c : EReal) ≤ b + (c : EReal) ↔ a ≤ b := by
  refine ⟨fun h ↦ ?_, fun h ↦ add_le_add h le_rfl⟩
  have h' := add_le_add h (le_refl ((-c : ℝ) : EReal))
  rwa [add_assoc, add_assoc, ← EReal.coe_add, add_neg_cancel,
    EReal.coe_zero, add_zero, add_zero] at h'

private lemma hasGradientAt_half_mul_norm_sub_sq {d : ℕ} (c : ℝ) (u w : PrimalSpace d) :
    HasGradientAt (fun z : PrimalSpace d ↦ (c / 2) * ‖u - z‖ ^ 2) (c • (w - u)) w := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL,
    show (fun z : PrimalSpace d ↦ (c / 2) * ‖u - z‖ ^ 2) = fun z ↦ c * (‖z - u‖ ^ 2 / 2) from
      funext fun z ↦ by rw [norm_sub_rev]; ring]
  refine (((TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt (E := PrimalSpace d)
    (w - u)).comp w ((hasFDerivAt_id w).sub_const u)).const_mul c).congr_fderiv ?_
  ext v; simp

end Helpers

namespace FiniteSumComposite

section ConsensusAndOptimality

variable {d n : ℕ} (F : FiniteSumComposite d n)

/-- Consensus objective $\sum_{i=1}^n P_i(u_i) + P_0(w) + h(w)$ (`pb:consens`). -/
noncomputable def consensusObj (w : PrimalSpace d) (u : Fin n → PrimalSpace d) : EReal :=
  ((∑ i : Fin n, F.P i.succ (u i) + F.P 0 w : ℝ) : EReal) + F.h w

/-- Definitional unfolding of `consensusObj`. -/
theorem consensusObj_def (w : PrimalSpace d) (u : Fin n → PrimalSpace d) :
    F.consensusObj w u = ((∑ i : Fin n, F.P i.succ (u i) + F.P 0 w : ℝ) : EReal) + F.h w :=
  (rfl)

/-- Evaluating `consensusObj` on the consensus diagonal `u_i = w` recovers `totalObj w`. -/
theorem consensusObj_diag (w : PrimalSpace d) :
    F.consensusObj w (fun _ ↦ w) = F.totalObj w := by
  rw [consensusObj_def, totalObj_def, totalSmooth_def, Fin.sum_univ_succ, add_comm (F.P 0 w)]

/-- Augmented Lagrangian $\mathcal{L}_P(w, u, \lambda)$ for the consensus problem
(`AL-consensus-F`). -/
noncomputable def consensusAugLag (ρ : Fin n → ℝ) (w : PrimalSpace d)
    (u lam : Fin n → PrimalSpace d) : EReal :=
  ((∑ i : Fin n, (F.P i.succ (u i) + ⟪lam i, u i - w⟫_ℝ + (ρ i / 2) * ‖u i - w‖ ^ 2) +
    F.P 0 w : ℝ) : EReal) + F.h w

/-- Definitional unfolding of `consensusAugLag`. -/
theorem consensusAugLag_def (ρ : Fin n → ℝ) (w : PrimalSpace d)
    (u lam : Fin n → PrimalSpace d) :
    F.consensusAugLag ρ w u lam =
      ((∑ i : Fin n, (F.P i.succ (u i) + ⟪lam i, u i - w⟫_ℝ + (ρ i / 2) * ‖u i - w‖ ^ 2) +
        F.P 0 w : ℝ) : EReal) + F.h w := (rfl)

/-- Equivalence between global minimization of `F.totalObj` and consensus-constrained
minimization of `F.consensusObj` (`pb:consens`). -/
theorem isMinOn_totalObj_iff_consensus (wStar : PrimalSpace d) :
    IsMinOn F.totalObj Set.univ wStar ↔
      IsMinOn (fun p : PrimalSpace d × (Fin n → PrimalSpace d) ↦ F.consensusObj p.1 p.2)
        {p | ∀ i : Fin n, p.2 i = p.1} (wStar, fun _ ↦ wStar) := by
  refine ⟨fun hmin p hp ↦ ?_, fun hmin w _ ↦ ?_⟩
  · have hp2 : p.2 = fun _ ↦ p.1 := funext hp
    change F.consensusObj wStar (fun _ ↦ wStar) ≤ F.consensusObj p.1 p.2
    rw [hp2, F.consensusObj_diag, F.consensusObj_diag]; exact hmin (mem_univ p.1)
  · have hle := hmin (show (w, fun _ : Fin n ↦ w) ∈ {p : PrimalSpace d × (Fin n → PrimalSpace d) |
        ∀ i : Fin n, p.2 i = p.1} from fun _ ↦ rfl)
    change F.consensusObj wStar (fun _ ↦ wStar) ≤ F.consensusObj w (fun _ ↦ w) at hle
    rwa [F.consensusObj_diag, F.consensusObj_diag] at hle

/-- Completing the square relates `consensusAugLag` to `admmServerSub` up to a `w`-independent
real shift. -/
theorem consensusAugLag_eq_admmServerSub_add {ρ : Fin n → ℝ} (hρ : ∀ i, ρ i ≠ 0)
    (w : PrimalSpace d) (u lam : Fin n → PrimalSpace d) :
    F.consensusAugLag ρ w u lam =
      F.admmServerSub ρ (admmUTilde ρ u lam) w +
        ((∑ i : Fin n, (F.P i.succ (u i) - (1 / (2 * ρ i)) * ‖lam i‖ ^ 2) : ℝ) : EReal) := by
  have hsq : ∀ i : Fin n, (ρ i / 2) * ‖admmUTilde ρ u lam i - w‖ ^ 2 =
      ⟪lam i, u i - w⟫_ℝ + (ρ i / 2) * ‖u i - w‖ ^ 2 + (1 / (2 * ρ i)) * ‖lam i‖ ^ 2 := fun i ↦ by
    rw [admmUTilde_def, add_sub_right_comm, norm_add_sq_real, real_inner_smul_right,
      real_inner_comm (u i - w), norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hri := hρ i; field_simp [hri]; ring
  have hsum : ∑ i : Fin n, (F.P i.succ (u i) + ⟪lam i, u i - w⟫_ℝ +
        (ρ i / 2) * ‖u i - w‖ ^ 2) + F.P 0 w =
      (F.P 0 w + ∑ i : Fin n, (ρ i / 2) * ‖admmUTilde ρ u lam i - w‖ ^ 2) +
        ∑ i : Fin n, (F.P i.succ (u i) - (1 / (2 * ρ i)) * ‖lam i‖ ^ 2) := by
    simp_rw [hsq]; rw [add_assoc (F.P 0 w), ← Finset.sum_add_distrib]
    have hmatch : ∀ i ∈ Finset.univ, (⟪lam i, u i - w⟫_ℝ + (ρ i / 2) * ‖u i - w‖ ^ 2 +
          (1 / (2 * ρ i)) * ‖lam i‖ ^ 2) + (F.P i.succ (u i) - (1 / (2 * ρ i)) * ‖lam i‖ ^ 2) =
        F.P i.succ (u i) + ⟪lam i, u i - w⟫_ℝ + (ρ i / 2) * ‖u i - w‖ ^ 2 := fun i _ ↦ by ring
    rw [Finset.sum_congr rfl hmatch, add_comm]
  rw [consensusAugLag_def, admmServerSub_def, hsum, EReal.coe_add]; ac_rfl

/-- Equivalence between the server augmented-Lagrangian update `(w-admm)` and minimizing
`admmServerSub` `(sbpb:phi-gt)`. -/
theorem isMinOn_consensusAugLag_w_iff_admmServerSub {ρ : Fin n → ℝ} (hρ : ∀ i, ρ i ≠ 0)
    (wNext : PrimalSpace d) (u lam : Fin n → PrimalSpace d) :
    IsMinOn (fun w ↦ F.consensusAugLag ρ w u lam) Set.univ wNext ↔
      IsMinOn (F.admmServerSub ρ (admmUTilde ρ u lam)) Set.univ wNext := by
  refine ⟨fun h w hw ↦ ?_, fun h w hw ↦ ?_⟩
  · have hw' := h hw
    change F.consensusAugLag ρ wNext u lam ≤ F.consensusAugLag ρ w u lam at hw'
    rw [F.consensusAugLag_eq_admmServerSub_add hρ, F.consensusAugLag_eq_admmServerSub_add hρ,
      ereal_add_coe_le_iff] at hw'
    exact hw'
  · change F.consensusAugLag ρ wNext u lam ≤ F.consensusAugLag ρ w u lam
    rw [F.consensusAugLag_eq_admmServerSub_add hρ, F.consensusAugLag_eq_admmServerSub_add hρ,
      ereal_add_coe_le_iff]
    exact h hw

/-- Decomposition of `consensusAugLag` as the separable sum of `admmClientSub` plus server
terms. -/
theorem consensusAugLag_eq_sum_admmClientSub (ρ : Fin n → ℝ) (w : PrimalSpace d)
    (u lam : Fin n → PrimalSpace d) :
    F.consensusAugLag ρ w u lam =
      ((∑ i : Fin n, F.admmClientSub ρ w lam i (u i) + F.P 0 w : ℝ) : EReal) + F.h w := by
  rw [consensusAugLag_def]; simp_rw [admmClientSub_def]

/-- Separable equivalence between the client augmented-Lagrangian update `(u-admm)` and
componentwise minimization of `admmClientSub` `(sbpb:phi-it)` for `w ∈ dom h`. -/
theorem isMinOn_consensusAugLag_u_iff_admmClientSub (ρ : Fin n → ℝ) {w : PrimalSpace d}
    (hw_bot : F.h w ≠ ⊥) (hw_top : F.h w ≠ ⊤) (uNext lam : Fin n → PrimalSpace d) :
    IsMinOn (fun u ↦ F.consensusAugLag ρ w u lam) Set.univ uNext ↔
      ∀ i : Fin n, IsMinOn (F.admmClientSub ρ w lam i) Set.univ (uNext i) := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, F.h w = (r : EReal) :=
    ⟨(F.h w).toReal, (EReal.coe_toReal hw_top hw_bot).symm⟩
  have hiff : ∀ u₁ u₂ : Fin n → PrimalSpace d,
      F.consensusAugLag ρ w u₁ lam ≤ F.consensusAugLag ρ w u₂ lam ↔
        ∑ i : Fin n, F.admmClientSub ρ w lam i (u₁ i) ≤
          ∑ i : Fin n, F.admmClientSub ρ w lam i (u₂ i) := fun u₁ u₂ ↦ by
    simp only [F.consensusAugLag_eq_sum_admmClientSub, hr, ← EReal.coe_add,
      EReal.coe_le_coe_iff, add_le_add_iff_right]
  refine ⟨fun h i z _ ↦ ?_, fun h u _ ↦ (hiff uNext u).mpr
    (Finset.sum_le_sum fun i _ ↦ h i (mem_univ (u i)))⟩
  have hz := (hiff uNext (Function.update uNext i z)).mp (h (mem_univ _))
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Function.update_self] at hz
  have hrest : ∑ j ∈ Finset.univ.erase i,
      F.admmClientSub ρ w lam j (Function.update uNext i z j) =
      ∑ j ∈ Finset.univ.erase i, F.admmClientSub ρ w lam j (uNext j) :=
    Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  change F.admmClientSub ρ w lam i (uNext i) ≤ F.admmClientSub ρ w lam i z
  linarith

/-- Differentiability of each component `F.P i` under `F.IsRegular σ`. -/
theorem differentiable_P {σ : ℝ} (hF : F.IsRegular σ) (i : Fin (n + 1)) :
    Differentiable ℝ (F.P i) :=
  ((F.isRegular_iff σ).mp hF).2.1 i |>.1.differentiable one_ne_zero

/-- `HasGradientAt` for each component `F.P i` under `F.IsRegular σ`. -/
theorem hasGradientAt_P {σ : ℝ} (hF : F.IsRegular σ) (i : Fin (n + 1)) (w : PrimalSpace d) :
    HasGradientAt (F.P i) (gradient (F.P i) w) w :=
  (F.differentiable_P hF i w).hasGradientAt

/-- Differentiability of `F.totalSmooth` under `F.IsRegular σ`. -/
theorem differentiable_totalSmooth {σ : ℝ} (hF : F.IsRegular σ) :
    Differentiable ℝ F.totalSmooth := by
  rw [show F.totalSmooth = fun z ↦ ∑ i : Fin (n + 1), F.P i z from funext F.totalSmooth_def]
  exact fun w ↦ DifferentiableAt.fun_sum fun i _ ↦ F.differentiable_P hF i w

/-- `HasGradientAt` and explicit sum formula for `gradient F.totalSmooth`. -/
theorem hasGradientAt_totalSmooth {σ : ℝ} (hF : F.IsRegular σ) (w : PrimalSpace d) :
    HasGradientAt F.totalSmooth (∑ i : Fin (n + 1), gradient (F.P i) w) w := by
  rw [show F.totalSmooth = fun z ↦ ∑ i : Fin (n + 1), F.P i z from funext F.totalSmooth_def,
    hasGradientAt_iff_hasFDerivAt_innerSL]
  refine (HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
    hasGradientAt_iff_hasFDerivAt_innerSL.mp (F.hasGradientAt_P hF i w)).congr_fderiv ?_
  ext v; simp

/-- Sum identity for `gradient F.totalSmooth`. -/
theorem gradient_totalSmooth {σ : ℝ} (hF : F.IsRegular σ) (w : PrimalSpace d) :
    gradient F.totalSmooth w = ∑ i : Fin (n + 1), gradient (F.P i) w :=
  (F.hasGradientAt_totalSmooth hF w).gradient

/-- Strong convexity of `F.totalSmooth` with modulus `(n + 1) * σ`. -/
theorem strongConvexOn_totalSmooth {σ : ℝ} (hF : F.IsRegular σ) :
    StrongConvexOn Set.univ ((n + 1 : ℝ) * σ) F.totalSmooth := by
  obtain ⟨_, hP, _, _, _⟩ := (F.isRegular_iff σ).mp hF
  rw [strongConvexOn_iff_convex]; refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [totalSmooth_def, smul_eq_mul]
  have hsum : ∑ i : Fin (n + 1), (F.P i (a • x + b • y) - σ / 2 * ‖a • x + b • y‖ ^ 2) ≤
      a * ∑ i : Fin (n + 1), (F.P i x - σ / 2 * ‖x‖ ^ 2) +
        b * ∑ i : Fin (n + 1), (F.P i y - σ / 2 * ‖y‖ ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ by
      simpa only [smul_eq_mul] using
        (strongConvexOn_iff_convex.mp (hP i).2.2).2 (mem_univ x) (mem_univ y) ha hb hab
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one] at hsum; linarith

/-- Existence and uniqueness of the global minimizer `wTildeStar` of `F.totalObj`. -/
theorem existsUnique_isMinOn_totalObj {σ : ℝ} (hF : F.IsRegular σ) :
    ∃! wTildeStar : PrimalSpace d, IsMinOn F.totalObj Set.univ wTildeStar := by
  obtain ⟨hσ, _, hh_prop, hh_lsc, hh_conv⟩ := (F.isRegular_iff σ).mp hF
  rw [show F.totalObj = fun z ↦ (F.totalSmooth z : EReal) + F.h z from funext F.totalObj_def]
  exact existsUnique_isMinOn_add_strongConvexOn (by positivity) (F.strongConvexOn_totalSmooth hF)
    (fun z ↦ (F.differentiable_totalSmooth hF z).hasGradientAt) hh_prop hh_lsc hh_conv

/-- First-order optimality condition `(opt-starF)` at a minimizer `wTildeStar` of `F.totalObj`. -/
theorem exists_subgradient_h_of_isMinOn_totalObj {σ : ℝ} (hF : F.IsRegular σ)
    {wTildeStar : PrimalSpace d} (hwStar : IsMinOn F.totalObj Set.univ wTildeStar) :
    ∃ hStar ∈ TauCeti.subdifferential (innerₗ (PrimalSpace d)) F.h wTildeStar,
      gradient (F.P 0) wTildeStar + hStar -
        ∑ i : Fin n, (-gradient (F.P i.succ) wTildeStar) = 0 := by
  obtain ⟨hσ, _, hh_prop, _, hh_conv⟩ := (F.isRegular_iff σ).mp hF
  rw [show F.totalObj = fun z ↦ (F.totalSmooth z : EReal) + F.h z from funext F.totalObj_def]
    at hwStar
  have h0 := (isMinOn_add_coe_iff_zero_mem_subdifferential hh_prop wTildeStar).mp hwStar
  have hconv := convexOn_of_strongConvexOn_univ (by positivity) (F.strongConvexOn_totalSmooth hF)
  rw [mem_subdifferential_add_coe_iff hconv
    (fun z ↦ (F.differentiable_totalSmooth hF z).hasGradientAt)
    hh_prop.ne_bot hh_prop.exists_ne_top hh_conv] at h0
  refine ⟨0 - gradient F.totalSmooth wTildeStar, h0, ?_⟩
  rw [zero_sub, F.gradient_totalSmooth hF wTildeStar, Fin.sum_univ_succ, Finset.sum_neg_distrib]
  abel

/-- Decomposition of `admmServerSub` as its smooth quadratic objective plus `F.h`. -/
theorem admmServerSub_eq_smooth_add (ρ : Fin n → ℝ) (uTilde : Fin n → PrimalSpace d) :
    F.admmServerSub ρ uTilde = fun z ↦ (F.admmServerSmooth ρ uTilde z : EReal) + F.h z :=
  funext fun z ↦ by rw [admmServerSub_def, admmServerSmooth_def]

/-- `HasGradientAt` for the smooth part `admmServerSmooth` of the server ADMM subproblem. -/
theorem hasGradientAt_admmServerSmooth {σ : ℝ} (hF : F.IsRegular σ)
    (ρ : Fin n → ℝ) (uTilde : Fin n → PrimalSpace d) (w : PrimalSpace d) :
    HasGradientAt (F.admmServerSmooth ρ uTilde)
      (gradient (F.P 0) w + ∑ i : Fin n, ρ i • (w - uTilde i)) w := by
  rw [show F.admmServerSmooth ρ uTilde = fun z ↦ F.P 0 z + ∑ i : Fin n,
      (ρ i / 2) * ‖uTilde i - z‖ ^ 2 from funext (F.admmServerSmooth_def ρ uTilde),
    hasGradientAt_iff_hasFDerivAt_innerSL]
  refine ((hasGradientAt_iff_hasFDerivAt_innerSL.mp (F.hasGradientAt_P hF 0 w)).add
    (HasFDerivAt.fun_sum fun i _ ↦ hasGradientAt_iff_hasFDerivAt_innerSL.mp
      (hasGradientAt_half_mul_norm_sub_sq (ρ i) (uTilde i) w))).congr_fderiv ?_
  ext v; simp

/-- Global convexity of `admmServerSmooth` when all penalty weights `ρ i` are nonnegative. -/
theorem convexOn_admmServerSmooth {σ : ℝ} (hF : F.IsRegular σ) {ρ : Fin n → ℝ}
    (hρ : ∀ i, 0 ≤ ρ i) (uTilde : Fin n → PrimalSpace d) :
    ConvexOn ℝ Set.univ (F.admmServerSmooth ρ uTilde) := by
  obtain ⟨hσ, hP, _, _, _⟩ := (F.isRegular_iff σ).mp hF
  have hP0_conv := convexOn_of_strongConvexOn_univ hσ.le (hP 0).2.2
  have hq_conv : ∀ i : Fin n, ConvexOn ℝ Set.univ (fun z : PrimalSpace d ↦
      (ρ i / 2) * ‖uTilde i - z‖ ^ 2) := fun i ↦
    ((PaperLib.Optimization.isWeaklyConvexOn_of_convexOn (convexOn_const 0 convex_univ) :
      PaperLib.Optimization.IsWeaklyConvexOn 0 (fun _ : PrimalSpace d ↦ (0 : ℝ))
        Set.univ).convexOn_add_mul_norm_sub_sq (μ := ρ i / 2) (by linarith [hρ i])
      (uTilde i)).congr fun z _ ↦ by dsimp only; rw [zero_add, norm_sub_rev]
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [admmServerSmooth_def, smul_eq_mul]
  have hp0 := hP0_conv.2 (mem_univ x) (mem_univ y) ha hb hab
  have hsum : ∑ i : Fin n, (ρ i / 2) * ‖uTilde i - (a • x + b • y)‖ ^ 2 ≤
      a * ∑ i : Fin n, (ρ i / 2) * ‖uTilde i - x‖ ^ 2 +
        b * ∑ i : Fin n, (ρ i / 2) * ‖uTilde i - y‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ by
      simpa only [smul_eq_mul] using (hq_conv i).2 (mem_univ x) (mem_univ y) ha hb hab
  simp only [smul_eq_mul] at hp0; linarith

/-- `HasGradientAt` for each client ADMM subproblem `admmClientSub`. -/
theorem hasGradientAt_admmClientSub {σ : ℝ} (hF : F.IsRegular σ) (ρ : Fin n → ℝ)
    (wNext : PrimalSpace d) (lam : Fin n → PrimalSpace d) (i : Fin n) (u : PrimalSpace d) :
    HasGradientAt (F.admmClientSub ρ wNext lam i)
      (gradient (F.P i.succ) u + lam i + ρ i • (u - wNext)) u := by
  rw [show F.admmClientSub ρ wNext lam i = fun z ↦
      (F.P i.succ z + ⟪lam i, z - wNext⟫_ℝ) + (ρ i / 2) * ‖z - wNext‖ ^ 2 from
      funext (F.admmClientSub_def ρ wNext lam i),
    hasGradientAt_iff_hasFDerivAt_innerSL]
  have hlin : HasFDerivAt (fun z : PrimalSpace d ↦ ⟪lam i, z - wNext⟫_ℝ)
      (innerSL ℝ (lam i)) u := by
    rw [show (fun z : PrimalSpace d ↦ ⟪lam i, z - wNext⟫_ℝ) =
      fun z ↦ innerSL ℝ (lam i) z - ⟪lam i, wNext⟫_ℝ from funext fun z ↦ by
        rw [inner_sub_right, innerSL_apply_apply]]
    exact (innerSL ℝ (lam i)).hasFDerivAt.sub_const _
  have hq : HasFDerivAt (fun z : PrimalSpace d ↦ (ρ i / 2) * ‖z - wNext‖ ^ 2)
      (innerSL ℝ (ρ i • (u - wNext))) u := by
    rw [show (fun z : PrimalSpace d ↦ (ρ i / 2) * ‖z - wNext‖ ^ 2) =
      fun z ↦ (ρ i / 2) * ‖wNext - z‖ ^ 2 from funext fun z ↦ by rw [norm_sub_rev]]
    exact hasGradientAt_iff_hasFDerivAt_innerSL.mp
      (hasGradientAt_half_mul_norm_sub_sq (ρ i) wNext u)
  refine (((hasGradientAt_iff_hasFDerivAt_innerSL.mp
    (F.hasGradientAt_P hF i.succ u)).add hlin).add hq).congr_fderiv ?_
  ext v; simp

/-- Explicit gradient formula for each client ADMM subproblem `admmClientSub`. -/
theorem gradient_admmClientSub {σ : ℝ} (hF : F.IsRegular σ) (ρ : Fin n → ℝ)
    (wNext : PrimalSpace d) (lam : Fin n → PrimalSpace d) (i : Fin n) (u : PrimalSpace d) :
    gradient (F.admmClientSub ρ wNext lam i) u =
      gradient (F.P i.succ) u + lam i + ρ i • (u - wNext) :=
  (F.hasGradientAt_admmClientSub hF ρ wNext lam i u).gradient

/-- At `u = wNext`, the quadratic term vanishes and `gradient (F.admmClientSub ...)` reduces to
`gradient (F.P i.succ) wNext + lam i`. -/
theorem gradient_admmClientSub_self {σ : ℝ} (hF : F.IsRegular σ) (ρ : Fin n → ℝ)
    (wNext : PrimalSpace d) (lam : Fin n → PrimalSpace d) (i : Fin n) :
    gradient (F.admmClientSub ρ wNext lam i) wNext = gradient (F.P i.succ) wNext + lam i := by
  rw [F.gradient_admmClientSub hF ρ wNext lam i wNext, sub_self, smul_zero, add_zero]

end ConsensusAndOptimality

/-! ### Output Optimality of Algorithm 2 (`thm:output-alg1`) -/

section OutputOptimality

variable {d n : ℕ} (F : FiniteSumComposite d n)

/-- First-order server subgradient identity `(opt-Fg)` decomposing any `e0 ∈ ∂φ_{0,t}(wNext)`. -/
theorem server_subgradient_eq {σ : ℝ} (hF : F.IsRegular σ) {ρ : Fin n → ℝ}
    (hρ : ∀ i, 0 < ρ i) (uPrev lamPrev : Fin n → PrimalSpace d) (wNext e0 : PrimalSpace d)
    (he0 : e0 ∈ TauCeti.subdifferential (innerₗ (PrimalSpace d))
      (F.admmServerSub ρ (admmUTilde ρ uPrev lamPrev)) wNext) :
    ∃ hNext ∈ TauCeti.subdifferential (innerₗ (PrimalSpace d)) F.h wNext,
      e0 = gradient (F.P 0) wNext + hNext +
        ∑ i : Fin n, (ρ i • (wNext - uPrev i) - lamPrev i) := by
  obtain ⟨_, _, hh_prop, _, hh_conv⟩ := (F.isRegular_iff σ).mp hF
  have he0' := he0
  rw [F.admmServerSub_eq_smooth_add ρ _,
    mem_subdifferential_add_coe_iff (F.convexOn_admmServerSmooth hF (fun i ↦ (hρ i).le) _)
      (fun z ↦ F.hasGradientAt_admmServerSmooth hF ρ _ z)
      hh_prop.ne_bot hh_prop.exists_ne_top hh_conv] at he0'
  refine ⟨_, he0', ?_⟩
  have hterm : ∀ i : Fin n,
      ρ i • (wNext - admmUTilde ρ uPrev lamPrev i) = ρ i • (wNext - uPrev i) - lamPrev i :=
    fun i ↦ by
      rw [admmUTilde_def, show wNext - (uPrev i + (ρ i)⁻¹ • lamPrev i) =
        (wNext - uPrev i) - (ρ i)⁻¹ • lamPrev i by abel,
        smul_sub, smul_smul, mul_inv_cancel₀ (hρ i).ne', one_smul]
  simp_rw [hterm]; abel

/-- If Algorithm 2 satisfies its inner stopping criterion `(sbpb:stop)` at iteration `T`, then
the iterate `w (T + 1)` is an approximate first-order stationary point of `F.totalObj` with
`dist_∞(0, ∂ℓ(w^{T+1})) ≤ τ` (`thm:output-alg1`). -/
theorem linfEDist_subdifferential_totalObj_le_of_innerStopCond {σ q τ : ℝ} {ρ : Fin n → ℝ}
    (hF : F.IsRegular σ) (hρ : ∀ i, 0 < ρ i) (hq : 0 ≤ q)
    {wTilde0 : PrimalSpace d} {w : ℕ → PrimalSpace d} {u lam : ℕ → Fin n → PrimalSpace d}
    (horb : F.IsInexactADMMOrbit wTilde0 q ρ w u lam) {T : ℕ}
    (hstop : F.innerStopCond q ρ w u lam τ T) :
    linfEDist 0 (TauCeti.subdifferential (innerₗ (PrimalSpace d)) F.totalObj (w (T + 1))) ≤
      ENNReal.ofReal τ := by
  obtain ⟨hσ, _, hh_prop, _, hh_conv⟩ := (F.isRegular_iff σ).mp hF
  obtain ⟨_, _, _, hstep⟩ := (F.isInexactADMMOrbit_iff wTilde0 q ρ w u lam).mp horb
  obtain ⟨hserv, _, _⟩ := hstep T
  rw [linfEDist_le_iff_exists_of_isClosed (isClosed_subdifferential_primal _ _)
    (by rw [innerStepTol_def]; positivity)] at hserv
  obtain ⟨e0, he0_mem, he0_norm⟩ := hserv; rw [zero_sub, linfNorm_neg] at he0_norm
  obtain ⟨hT, hhT_mem, he0_eq⟩ := F.server_subgradient_eq hF hρ (u T) (lam T) (w (T + 1)) e0 he0_mem
  let e : Fin n → PrimalSpace d := fun i ↦
    gradient (F.admmClientSub ρ (w (T + 1)) (lam T) i) (w (T + 1)) - ρ i • (w (T + 1) - u T i)
  let v : PrimalSpace d := e0 + ∑ i : Fin n, e i
  have hv_mem : v ∈ TauCeti.subdifferential (innerₗ (PrimalSpace d)) F.totalObj (w (T + 1)) := by
    have hconv := convexOn_of_strongConvexOn_univ (by positivity) (F.strongConvexOn_totalSmooth hF)
    rw [show F.totalObj = fun z ↦ (F.totalSmooth z : EReal) + F.h z from funext F.totalObj_def,
      mem_subdifferential_add_coe_iff hconv
        (fun z ↦ (F.differentiable_totalSmooth hF z).hasGradientAt)
        hh_prop.ne_bot hh_prop.exists_ne_top hh_conv]
    have hv_calc : v = gradient F.totalSmooth (w (T + 1)) + hT := calc
      v = gradient (F.P 0) (w (T + 1)) +
            (∑ i : Fin n, (ρ i • (w (T + 1) - u T i) - lam T i) + ∑ i : Fin n, e i) + hT := by
        dsimp [v]; rw [he0_eq]; abel
      _ = gradient (F.P 0) (w (T + 1)) + ∑ i : Fin n, gradient (F.P i.succ) (w (T + 1)) + hT := by
        rw [← Finset.sum_add_distrib]; congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp [e]; rw [F.gradient_admmClientSub_self hF]; abel
      _ = gradient F.totalSmooth (w (T + 1)) + hT := by
        rw [F.gradient_totalSmooth hF (w (T + 1)), Fin.sum_univ_succ]
    rwa [hv_calc, add_sub_cancel_left]
  have hle_norm : linfNorm (0 - v) ≤ τ := by
    rw [zero_sub, linfNorm_neg]
    have hsum_le : ∀ s : Finset (Fin n), linfNorm (∑ i ∈ s, e i) ≤ ∑ i ∈ s, linfNorm (e i) := by
      intro s; classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi]
        exact (linfNorm_add_le _ _).trans (add_le_add le_rfl ih)
    have htri := (linfNorm_add_le e0 (∑ i : Fin n, e i)).trans
      (add_le_add le_rfl (hsum_le Finset.univ))
    dsimp only [e] at htri; simp_rw [← F.admmLocalErr_def] at htri
    rw [F.innerStopCond_iff] at hstop; linarith
  exact linfEDist_le_of_mem hv_mem hle_norm

end OutputOptimality

end FiniteSumComposite

end Papers.arxiv_2310_10117
