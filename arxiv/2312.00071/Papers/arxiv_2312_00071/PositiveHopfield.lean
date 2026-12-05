module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihailo Stojnic, "Studying Hopfield models
   via fully lifted random duality theory", arXiv:2312.00071v1,
   https://arxiv.org/abs/2312.00071. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_00071.BinaryOverlapBounds
public import Papers.arxiv_2312_00071.DualDerivatives

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Positive Square-Root Hopfield Models (`s = 1`, Sections 3.1.1 and 3.1.3)

Under standard Lean axioms, this module formalizes Sections 3.1.1 and 3.1.3 of Stojnic
(*Studying Hopfield models via fully lifted random duality theory*, `arXiv:2312.00071v1`):

- **Theorem 2 (`thme:thmprac1`, `eq:prac11`–`eq:prac18`, `eq:thmprac1eq1`)**:
  `thm_prac1_pos_p_stationary`, `thm_prac1_pos_q_stationary`, `thm_prac1_pos_c_stationary`,
  `thm_prac1_pos_finite_d`, `thm_prac1_pos`, `thm_prac1_pos_d_zero`, and
  `cor1_pos_singleton_nonvacuity` establishing the finite-`d` upper bound, full-lifting
  ground-state energy limit `f_{sq}^+(∞) = sInf_d (-barψ_{rd}) = -sSup_d barψ_{rd}`, the exact
  `(p, q, c)` stationarity equations, and the unconditional `r = 1` (`d = 0`) upper bound
  `√(2/π) + √α`;
- **Analytical and numerical evaluations (`r = 1, 2, 3`, general `r`)**:
  `neg_barPsiRd_d_zero_eq`, `neg_barPsiRd_r1_eq`, `tendsto_neg_barPsiRd_r1_nhdsGT_zero`,
  `r1_pos_stationary_gammaSq`, `r1_pos_square_numeric_bounds`, `neg_barPsiRd_r2_partial_eq`,
  `neg_barPsiRd_r2_full_eq`, `neg_barPsiRd_r3_full_eq`, and `neg_barPsiRd_eq_prac29`;
- **Modulo-`m` Theorem (`thme:thmprac2`, `eq:thmprac2eq1`–`eq:thmprac2eq3`)**:
  `thm_prac2_pos`, `thm_prac2_pos_d_zero`, and `thm_prac2_pos_multipoint_nonvacuity` (with
  strictly interior `(p, q, γ)` solutions at `c₁ = 5` and `c₂ = 10^9` separated across
  `1 - 10^{-8}`).

## Main declarations

- `Papers.«arxiv-2312.00071».thm_prac1_pos_p_stationary`,
  `Papers.«arxiv-2312.00071».thm_prac1_pos_q_stationary`,
  `Papers.«arxiv-2312.00071».thm_prac1_pos_c_stationary`,
  `Papers.«arxiv-2312.00071».thm_prac1_pos_finite_d`,
  `Papers.«arxiv-2312.00071».thm_prac1_pos`,
  `Papers.«arxiv-2312.00071».thm_prac1_pos_d_zero`,
  `Papers.«arxiv-2312.00071».cor1_pos_singleton_nonvacuity`.
- `Papers.«arxiv-2312.00071».neg_barPsiRd_d_zero_eq`,
  `Papers.«arxiv-2312.00071».neg_barPsiRd_r1_eq`,
  `Papers.«arxiv-2312.00071».tendsto_neg_barPsiRd_r1_nhdsGT_zero`,
  `Papers.«arxiv-2312.00071».r1_pos_stationary_gammaSq`,
  `Papers.«arxiv-2312.00071».r1_pos_square_numeric_bounds`,
  `Papers.«arxiv-2312.00071».neg_barPsiRd_r2_partial_eq`,
  `Papers.«arxiv-2312.00071».neg_barPsiRd_r2_full_eq`,
  `Papers.«arxiv-2312.00071».neg_barPsiRd_r3_full_eq`,
  `Papers.«arxiv-2312.00071».neg_barPsiRd_eq_prac29`.
- `Papers.«arxiv-2312.00071».thm_prac2_pos`,
  `Papers.«arxiv-2312.00071».thm_prac2_pos_d_zero`,
  `Papers.«arxiv-2312.00071».thm_prac2_pos_multipoint_nonvacuity`.

## Source correspondence

- `hopflrdt.tex` (`arXiv:2312.00071v1`, `\label{sec:pos}`,
  `\label{sec:nuemrical}`, `\label{sec:posmodm}`):
  `\label{thme:thmprac1}`, `\label{eq:prac11}`–`\label{eq:prac30}`, `\label{thme:thmprac2}`,
  `\label{eq:thmprac2eq1}`–`\label{eq:thmprac2eq3}`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators NNReal Pointwise Topology

namespace Papers.arxiv_2312_00071

/-! ### 1. Positive square-root Hopfield Theorem 2 (`thme:thmprac1`) -/

private lemma hopfield_shells_eventually {m : ℕ → ℕ} (hm_pos : ∀ᶠ n in atTop, 0 < m n) :
    ∀ᶠ n in atTop,
      (hopfieldHypercubeSet n).Nonempty ∧ IsCompact (hopfieldHypercubeSet n) ∧
      (∀ x ∈ hopfieldHypercubeSet n, ‖x‖ = 1) ∧
      (hopfieldSphere (m n)).Nonempty ∧ IsCompact (hopfieldSphere (m n)) ∧
      (∀ y ∈ hopfieldSphere (m n), ‖y‖ = 1) := by
  filter_upwards [hm_pos, eventually_gt_atTop (0 : ℕ)] with n hmn hn
  exact ⟨hopfieldHypercubeSet_nonempty n, hopfieldHypercubeSet_isCompact n,
    fun x hx ↦ hopfieldHypercubeSet_norm_eq_one hn hx,
    hopfieldSphere_nonempty hmn, hopfieldSphere_isCompact (m n),
    fun y hy ↦ hopfieldSphere_norm_eq_one hy⟩

private lemma sflRdtInnerB_succ_eq {d : ℕ} (p : Fin (d + 3) → ℝ) :
    (fun i : Fin d ↦ sflRdtInnerB p i.succ) = sflRdtInnerB (fun j ↦ p j.castSucc) := by
  ext i
  change ProbabilityTheory.sflRdtB p (Fin.rev i.succ).castSucc =
    ProbabilityTheory.sflRdtB (fun j ↦ p j.castSucc) (Fin.rev i).castSucc
  rw [Fin.rev_succ, ProbabilityTheory.sflRdtB_def, ProbabilityTheory.sflRdtB_def]
  rfl

private lemma sflRdtInnerExp_succ_eq {d : ℕ} (c : Fin (d + 3) → ℝ) :
    (fun i : Fin d ↦ sflRdtInnerExp c i.succ) = sflRdtInnerExp (fun j ↦ c j.castSucc) := by
  ext i
  change c (Fin.rev i.succ).castSucc.succ = c ((Fin.rev i).castSucc.succ).castSucc
  rw [Fin.rev_succ]
  rfl

private lemma thetaSeq_last_eq_parisiThetaSeq :
    ∀ {d : ℕ} (θ₁ : ℝ) {p c : Fin (d + 2) → ℝ},
      Antitone p →
      thetaSeq θ₁ p c (Fin.last d) =
        parisiThetaSeq θ₁ (sflRdtInnerB p) (sflRdtInnerExp c)
  | 0, θ₁, _, _, _ => by simp [thetaSeq_zero_level, parisiThetaSeq_zero]
  | d + 1, θ₁, p, c, hp => by
      let p' : Fin (d + 2) → ℝ := fun i ↦ p i.castSucc
      let c' : Fin (d + 2) → ℝ := fun i ↦ c i.castSucc
      have hp' : Antitone p' := fun i j hij ↦ hp (Fin.castSucc_le_castSucc_iff.mpr hij)
      have hc0 : sflRdtInnerExp c 0 = c (Fin.last d).castSucc.succ := by
        change c (Fin.rev (0 : Fin (d + 1))).castSucc.succ = c (Fin.last d).castSucc.succ
        rw [Fin.rev_zero]
      have hb0_sq : sflRdtInnerB p 0 ^ 2 =
          p (Fin.last d).castSucc.castSucc - p (Fin.last d).castSucc.succ := by
        change ProbabilityTheory.sflRdtB p (Fin.rev (0 : Fin (d + 1))).castSucc ^ 2 = _
        rw [Fin.rev_zero, ProbabilityTheory.sflRdtB_def]
        exact Real.sq_sqrt (sub_nonneg.mpr (hp (Fin.castSucc_le_succ _)))
      have ih := thetaSeq_last_eq_parisiThetaSeq θ₁ (p := p') (c := c') hp'
      rw [parisiThetaSeq_succ, sflRdtInnerB_succ_eq p, sflRdtInnerExp_succ_eq c, ← ih, hc0,
        hb0_sq, show (Fin.last (d + 1) : Fin (d + 2)) = (Fin.last d).succ from rfl,
        thetaSeq_step, thetaSeq_succ]

private lemma thetaSeq_ne_zero_of_admissible :
    ∀ {d : ℕ} {θ₁ : ℝ} {p c : Fin (d + 2) → ℝ},
      Antitone p →
      ParisiThetaAdmissible θ₁ (sflRdtInnerB p) (sflRdtInnerExp c) →
      ∀ k : Fin (d + 1), thetaSeq θ₁ p c k ≠ 0
  | 0, θ₁, p, c, _, hadm, k => by
      rw [thetaSeq_zero_level]
      exact (parisiThetaAdmissible_zero θ₁ (sflRdtInnerB p) (sflRdtInnerExp c)).mp hadm
  | d + 1, θ₁, p, c, hp, hadm, k => by
      let p' : Fin (d + 2) → ℝ := fun i ↦ p i.castSucc
      let c' : Fin (d + 2) → ℝ := fun i ↦ c i.castSucc
      have hp' : Antitone p' := fun i j hij ↦ hp (Fin.castSucc_le_castSucc_iff.mpr hij)
      have hadm_sub :=
        ((parisiThetaAdmissible_succ θ₁ (sflRdtInnerB p) (sflRdtInnerExp c)).mp hadm).1
      rw [sflRdtInnerB_succ_eq p, sflRdtInnerExp_succ_eq c] at hadm_sub
      refine Fin.lastCases ?_ (fun j ↦ ?_) k
      · rw [thetaSeq_last_eq_parisiThetaSeq θ₁ hp]
        exact parisiThetaSeq_ne_zero_of_admissible hadm
      · rw [thetaSeq_succ]
        exact thetaSeq_ne_zero_of_admissible hp' hadm_sub j

/-- Stationarity equation for `p` (`eq:prac16`): on any non-degenerate admissible monotone
interval `p j.succ.succ < p j.castSucc.castSucc` where `thetaSeq` is everywhere nonzero,
`HasSflRdtStationarityPQ` forces `barPsiRdPDeriv α p q c γSq 1 j = 0`. -/
theorem thm_prac1_pos_p_stationary {d : ℕ} (α : ℝ) {p q c : Fin (d + 2) → ℝ}
    (h : HasSflRdtAdmissibleParams d p q c) (γSq : ℝ)
    (htheta : ∀ k : Fin (d + 1), thetaSeq (2 * γSq) p c k ≠ 0)
    (hstat : HasSflRdtStationarityPQ (fun p' q' c' ↦ barPsiRd α d p' q' c' γSq 1) p q c)
    (j : Fin d) (hlt : p j.succ.succ < p j.castSucc.castSucc) :
    barPsiRdPDeriv α p q c γSq 1 j = 0 := by
  have htheta1 : ∀ k : Fin (d + 1), thetaSeq (1 * (2 * γSq)) p c k ≠ 0 := by
    simpa only [one_mul] using htheta
  have hd := hasDerivWithinAt_barPsiRd_p α h γSq 1 j htheta1
  have hmem : p j.castSucc.succ ∈ Icc (p j.succ.succ) (p j.castSucc.castSucc) :=
    ⟨h.2.2.1 (Fin.succ_le_succ_iff.mpr (Fin.castSucc_le_succ j)),
      h.2.2.1 (Fin.castSucc_le_succ j.castSucc)⟩
  exact (uniqueDiffOn_Icc hlt _ hmem).eq_deriv _ hd (hstat j).1

/-- Stationarity equation for `q`: on any non-degenerate admissible monotone interval
`q j.succ.succ < q j.castSucc.castSucc`, `HasSflRdtStationarityPQ` forces
`barPsiRdQDeriv p q c j = 0`. -/
theorem thm_prac1_pos_q_stationary {d : ℕ} (α : ℝ) {p q c : Fin (d + 2) → ℝ}
    (h : HasSflRdtAdmissibleParams d p q c) (γSq : ℝ)
    (hstat : HasSflRdtStationarityPQ (fun p' q' c' ↦ barPsiRd α d p' q' c' γSq 1) p q c)
    (j : Fin d) (hlt : q j.succ.succ < q j.castSucc.castSucc) :
    barPsiRdQDeriv p q c j = 0 := by
  have hd := hasDerivWithinAt_barPsiRd_q α h γSq 1 j
  have hmem : q j.castSucc.succ ∈ Icc (q j.succ.succ) (q j.castSucc.castSucc) :=
    ⟨h.2.2.2.2.2.1 (Fin.succ_le_succ_iff.mpr (Fin.castSucc_le_succ j)),
      h.2.2.2.2.2.1 (Fin.castSucc_le_succ j.castSucc)⟩
  exact (uniqueDiffOn_Icc hlt _ hmem).eq_deriv _ hd (hstat j).2

/-- Stationarity equation for `c`: at any admissible `(p, q, c)` where `thetaSeq` is everywhere
nonzero, `HasSflRdtStationarity` forces `barPsiRdCDeriv α p q c γSq 1 j = 0`. -/
theorem thm_prac1_pos_c_stationary {d : ℕ} (α : ℝ) {p q c : Fin (d + 2) → ℝ}
    (h : HasSflRdtAdmissibleParams d p q c) (γSq : ℝ)
    (htheta : ∀ k : Fin (d + 1), thetaSeq (2 * γSq) p c k ≠ 0)
    (hstat : HasSflRdtStationarity (fun p' q' c' ↦ barPsiRd α d p' q' c' γSq 1) p q c)
    (j : Fin d) :
    barPsiRdCDeriv α p q c γSq 1 j = 0 := by
  have htheta1 : ∀ k : Fin (d + 1), thetaSeq (1 * (2 * γSq)) p c k ≠ 0 := by
    simpa only [one_mul] using htheta
  exact (hasDerivAt_barPsiRd_c α h γSq 1 j htheta1).unique (hstat.2 j)

/-- **Finite-`d` positive Hopfield upper bound (`thme:thmprac1`)**: under `CompleteSflRdtFrame`,
for any lifting depth `d : ℕ`, any primal limit `L_primal` of `hopfieldSqGroundEnergyN ... 1`
is upper-bounded by `-barPsiRd α d pHat qHat cHat γSq 1`, and stationarity of `barPsiRd` yields
the explicit `(p, q, c)` stationarity equations. -/
theorem thm_prac1_pos_finite_d (d : ℕ) (m : ℕ → ℕ) (α : ℝ)
    (hα_pos : 0 < α) (hα : Tendsto (fun n : ℕ ↦ (m n : ℝ) / n) atTop (𝓝 α))
    (hm_pos : ∀ᶠ n in atTop, 0 < m n)
    (hsfl : CompleteSflRdtFrame m (fun n ↦ hopfieldHypercubeSet n)
      (fun n ↦ hopfieldSphere (m n)) (fun _ _ ↦ 0) {1} {1} 1 α)
    (pHat qHat cHat : Fin (d + 2) → ℝ)
    (hHat : HasSflRdtAdmissibleParams d pHat qHat cHat)
    {γSq : ℝ} (hγ : 0 < γSq)
    (hadm : ParisiThetaAdmissible (2 * γSq) (sflRdtInnerB pHat) (sflRdtInnerExp cHat))
    (hderiv : HasDerivAt (fun γ ↦ barPsiRd α d pHat qHat cHat γ 1) 0 γSq)
    (hstat : HasSflRdtStationarity
      (fun p q c ↦ barPsiRd α d p q c γSq 1) pHat qHat cHat)
    (p_n q_n c_n : ℕ → Fin (d + 2) → ℝ)
    (h_n : ∀ᶠ n in atTop, HasSflRdtAdmissibleParams d (p_n n) (q_n n) (c_n n) ∧
      HasSflRdtStationarity (fun p q c ↦ sflPsiRd d (m n) n (fun _ ↦ 0)
        (hopfieldHypercubeSet n) (hopfieldSphere (m n)) p q c 1 1 1)
        (p_n n) (q_n n) (c_n n))
    (hp : Tendsto p_n atTop (𝓝 pHat)) (hq : Tendsto q_n atTop (𝓝 qHat))
    (hc : Tendsto c_n atTop (𝓝 cHat))
    {L_primal : ℝ}
    (hL_primal : Tendsto (fun n : ℕ ↦ hopfieldSqGroundEnergyN (m := m n) (hopfieldHypercube n)
      (hopfieldHypercube_nonempty n) 1) atTop (𝓝 L_primal)) :
    L_primal ≤ -barPsiRd α d pHat qHat cHat γSq 1 ∧
      (∀ j : Fin d, pHat j.succ.succ < pHat j.castSucc.castSucc →
        barPsiRdPDeriv α pHat qHat cHat γSq 1 j = 0) ∧
      (∀ j : Fin d, qHat j.succ.succ < qHat j.castSucc.castSucc →
        barPsiRdQDeriv pHat qHat cHat j = 0) ∧
      (∀ j : Fin d, barPsiRdCDeriv α pHat qHat cHat γSq 1 j = 0) := by
  have hadm1 : ParisiThetaAdmissible (1 * (2 * γSq))
      (sflRdtInnerB pHat) (sflRdtInnerExp cHat) := by simpa only [one_mul] using hadm
  have hderiv1 := (hasDerivAt_barPsiRd_gammaSq_iff α d pHat qHat cHat γSq 1).mp hderiv
  have hLrd := tendsto_sflRdtDual_hopfield_of_tendsto hα_pos hα hm_pos d hHat hγ (Or.inl rfl)
    hadm1 hderiv1 (h_n.mono fun _ hn ↦ hn.1) hp hq hc
  have hdual : IsSflRdtDualLimit d m (fun n ↦ hopfieldHypercubeSet n)
      (fun n ↦ hopfieldSphere (m n)) (fun _ _ ↦ 0) 1 1 1
      (barPsiRd α d pHat qHat cHat γSq 1) :=
    ⟨p_n, q_n, c_n, by simpa only [mul_zero] using h_n, by simpa only [mul_zero] using hLrd⟩
  have hprimal : Tendsto (fun n ↦ (∫ G, sflPsiRp (m n) n (fun _ ↦ 0)
        (hopfieldHypercubeSet n) (hopfieldSphere (m n)) 1 G
        ∂(TauCeti.Probability.stdGaussianMatrix (m n) n)) / √(n : ℝ))
      atTop (𝓝 (-L_primal)) := by
    refine hL_primal.neg.congr' ?_
    filter_upwards [hm_pos] with n hmn
    rw [hopfieldSqGroundEnergyN_eq_neg_primal hmn (hopfieldHypercube n)
      (hopfieldHypercube_nonempty n) 1]
    simp_rw [hopfieldHypercubeSet_def, hopfieldSphere_def]
    ring
  have hle_neg := cor1_unit_norm_finite_d (Or.inl rfl) hα_pos hα
    (hopfield_shells_eventually hm_pos) hsfl d (-L_primal) hprimal _ hdual
  have htheta := thetaSeq_ne_zero_of_admissible hHat.2.2.1 hadm
  refine ⟨by linarith,
    fun j hlt ↦ thm_prac1_pos_p_stationary α hHat γSq htheta hstat.1 j hlt,
    fun j hlt ↦ thm_prac1_pos_q_stationary α hHat γSq hstat.1 j hlt,
    fun j ↦ thm_prac1_pos_c_stationary α hHat γSq htheta hstat j⟩

/-- **Theorem 2 (`thme:thmprac1`, `eq:prac11`–`eq:prac18`, `eq:thmprac1eq1`)**:
under the complete sfl RDT frame quantified across all lifting depths `d : ℕ`,
`f_{sq}^+(∞)` converges to `sInf_d (-barψ_{rd}) = -sSup_d barψ_{rd}`, equals the explicit
formula `eq:thmprac1eq1` at every level `d`, and satisfies all `(p, q, c)` stationarity
equations. -/
theorem thm_prac1_pos (m : ℕ → ℕ) (α : ℝ)
    (hα_pos : 0 < α) (hα : Tendsto (fun n : ℕ ↦ (m n : ℝ) / n) atTop (𝓝 α))
    (hm_pos : ∀ᶠ n in atTop, 0 < m n)
    (hsfl : CompleteSflRdtFrame m (fun n ↦ hopfieldHypercubeSet n)
      (fun n ↦ hopfieldSphere (m n)) (fun _ _ ↦ 0) {1} {1} 1 α)
    (pHat qHat cHat : (d : ℕ) → Fin (d + 2) → ℝ)
    (hHat : ∀ d : ℕ, HasSflRdtAdmissibleParams d (pHat d) (qHat d) (cHat d))
    (γSq : ℕ → ℝ) (hγ : ∀ d : ℕ, 0 < γSq d)
    (hadm : ∀ d : ℕ,
      ParisiThetaAdmissible (2 * γSq d) (sflRdtInnerB (pHat d)) (sflRdtInnerExp (cHat d)))
    (hderiv : ∀ d : ℕ,
      HasDerivAt (fun γ ↦ barPsiRd α d (pHat d) (qHat d) (cHat d) γ 1) 0 (γSq d))
    (hstat : ∀ d : ℕ,
      HasSflRdtStationarity (fun p q c ↦ barPsiRd α d p q c (γSq d) 1)
        (pHat d) (qHat d) (cHat d))
    (p_n q_n c_n : (d : ℕ) → ℕ → Fin (d + 2) → ℝ)
    (h_n : ∀ d : ℕ, ∀ᶠ n in atTop,
      HasSflRdtAdmissibleParams d (p_n d n) (q_n d n) (c_n d n) ∧
      HasSflRdtStationarity (fun p q c ↦ sflPsiRd d (m n) n (fun _ ↦ 0)
        (hopfieldHypercubeSet n) (hopfieldSphere (m n)) p q c 1 1 1)
        (p_n d n) (q_n d n) (c_n d n))
    (hp : ∀ d : ℕ, Tendsto (p_n d) atTop (𝓝 (pHat d)))
    (hq : ∀ d : ℕ, Tendsto (q_n d) atTop (𝓝 (qHat d)))
    (hc : ∀ d : ℕ, Tendsto (c_n d) atTop (𝓝 (cHat d)))
    (hBdd : BddAbove (Set.range fun d ↦
      barPsiRd α d (pHat d) (qHat d) (cHat d) (γSq d) 1)) :
    Tendsto (fun n : ℕ ↦
        hopfieldSqGroundEnergyN (m := m n) (hopfieldHypercube n)
          (hopfieldHypercube_nonempty n) 1)
      atTop
      (𝓝 (sInf (Set.range fun d ↦ -barPsiRd α d (pHat d) (qHat d) (cHat d) (γSq d) 1))) ∧
    sInf (Set.range fun d ↦ -barPsiRd α d (pHat d) (qHat d) (cHat d) (γSq d) 1) =
      -(sSup (Set.range fun d ↦ barPsiRd α d (pHat d) (qHat d) (cHat d) (γSq d) 1)) ∧
    (∀ d : ℕ, -barPsiRd α d (pHat d) (qHat d) (cHat d) (γSq d) 1 =
      -(1 / 2 : ℝ) *
          (∑ k : Fin (d + 1),
            ((pHat d) k.castSucc * (qHat d) k.castSucc -
              (pHat d) k.succ * (qHat d) k.succ) * (cHat d) k.succ) +
        phiBin d (qHat d) (cHat d) + γSq d +
        α * (parisiThetaLogSum (2 * γSq d) (sflRdtInnerB (pHat d)) (sflRdtInnerExp (cHat d)) +
          (pHat d) (Fin.castSucc (Fin.last d)) /
            (2 * parisiThetaSeq (2 * γSq d) (sflRdtInnerB (pHat d)) (sflRdtInnerExp (cHat d))))) ∧
    ∀ d : ℕ,
      (∀ j : Fin d, (pHat d) j.succ.succ < (pHat d) j.castSucc.castSucc →
        barPsiRdPDeriv α (pHat d) (qHat d) (cHat d) (γSq d) 1 j = 0) ∧
      (∀ j : Fin d, (qHat d) j.succ.succ < (qHat d) j.castSucc.castSucc →
        barPsiRdQDeriv (pHat d) (qHat d) (cHat d) j = 0) ∧
      (∀ j : Fin d, barPsiRdCDeriv α (pHat d) (qHat d) (cHat d) (γSq d) 1 j = 0) := by
  have hLrd : ∀ d : ℕ, IsSflRdtDualLimit d m (fun n ↦ hopfieldHypercubeSet n)
      (fun n ↦ hopfieldSphere (m n)) (fun _ _ ↦ 0) 1 1 1
      (barPsiRd α d (pHat d) (qHat d) (cHat d) (γSq d) 1) := fun d ↦ by
    have hadm1 : ParisiThetaAdmissible (1 * (2 * γSq d))
        (sflRdtInnerB (pHat d)) (sflRdtInnerExp (cHat d)) := by
      simpa only [one_mul] using hadm d
    have htend := tendsto_sflRdtDual_hopfield_of_tendsto hα_pos hα hm_pos d (hHat d) (hγ d)
      (Or.inl rfl) hadm1
      ((hasDerivAt_barPsiRd_gammaSq_iff α d (pHat d) (qHat d) (cHat d) (γSq d) 1).mp (hderiv d))
      ((h_n d).mono fun _ hn ↦ hn.1) (hp d) (hq d) (hc d)
    exact ⟨p_n d, q_n d, c_n d, by simpa only [mul_zero] using h_n d,
      by simpa only [mul_zero] using htend⟩
  have hneg_range :
      Set.range (fun d ↦ -barPsiRd α d (pHat d) (qHat d) (cHat d) (γSq d) 1) =
        -(Set.range fun d ↦ barPsiRd α d (pHat d) (qHat d) (cHat d) (γSq d) 1) := by
    ext y
    simp only [Set.mem_neg, Set.mem_range]
    constructor <;> rintro ⟨d, hd⟩ <;> exact ⟨d, by linarith⟩
  have hinf_eq :
      sInf (Set.range fun d ↦ -barPsiRd α d (pHat d) (qHat d) (cHat d) (γSq d) 1) =
        -(sSup (Set.range fun d ↦ barPsiRd α d (pHat d) (qHat d) (cHat d) (γSq d) 1)) := by
    rw [hneg_range, Real.sInf_neg]
  have hcor := (cor1_unit_norm (Or.inl rfl) hα_pos hα (hopfield_shells_eventually hm_pos) hsfl
    _ hLrd hBdd).neg
  have htend : Tendsto (fun n : ℕ ↦
      hopfieldSqGroundEnergyN (m := m n) (hopfieldHypercube n)
        (hopfieldHypercube_nonempty n) 1)
      atTop
      (𝓝 (sInf (Set.range fun d ↦ -barPsiRd α d (pHat d) (qHat d) (cHat d) (γSq d) 1))) := by
    rw [hinf_eq]
    refine hcor.congr' ?_
    filter_upwards [hm_pos] with n hmn
    rw [hopfieldSqGroundEnergyN_eq_neg_primal hmn (hopfieldHypercube n)
      (hopfieldHypercube_nonempty n) 1, hopfieldHypercubeSet_def, hopfieldSphere_def, neg_div]
  refine ⟨htend, hinf_eq,
    fun d ↦ neg_barPsiRd_pos_eq α d (pHat d) (qHat d) (cHat d) (γSq d), fun d ↦ ?_⟩
  have htheta := thetaSeq_ne_zero_of_admissible (hHat d).2.2.1 (hadm d)
  exact ⟨fun j hlt ↦ thm_prac1_pos_p_stationary α (hHat d) (γSq d) htheta (hstat d).1 j hlt,
    fun j hlt ↦ thm_prac1_pos_q_stationary α (hHat d) (γSq d) (hstat d).1 j hlt,
    fun j ↦ thm_prac1_pos_c_stationary α (hHat d) (γSq d) htheta (hstat d) j⟩

private lemma phiBin_d_zero_eq : phiBin 0 ![1, 0] ![1, 0] = √(2 / π) := by
  rw [phiBin_def]
  have hc : sflCk (![1, 0] : Fin 2 → ℝ) (Fin.last 0) = 1 := by
    have h0 : sflCk (![1, 0] : Fin 2 → ℝ) 0 = √((1 : ℝ) - 0) := rfl
    simpa using h0
  have hfn : (fun z_out : ℝ ↦
      parisiCascadeSeq (fun _ : Fin 0 ↦ gaussianReal 0 1) (sflRdtInnerExp ![1, 0])
        (fun v ↦ |sflCk (![1, 0] : Fin 2 → ℝ) (Fin.last 0) * z_out +
          ∑ l : Fin 0, sflCk (![1, 0] : Fin 2 → ℝ) (Fin.rev l).castSucc * v l|)) =
      fun z_out ↦ |z_out| := by
    ext z_out
    rw [parisiCascadeSeq_zero, Finset.univ_eq_empty, Finset.sum_empty, add_zero, hc, one_mul]
  rw [hfn]
  simpa using TauCeti.Probability.integral_abs_gaussianReal 1

/-- Unconditional `r = 1` (`d = 0`) upper bound from `thm_prac1_pos_finite_d`:
`L_primal ≤ √(2 / π) + √α` (`eq:prac20`). -/
theorem thm_prac1_pos_d_zero {m : ℕ → ℕ} {α : ℝ}
    (hα_pos : 0 < α) (hα : Tendsto (fun n : ℕ ↦ (m n : ℝ) / n) atTop (𝓝 α))
    (hm_pos : ∀ᶠ n in atTop, 0 < m n)
    (hsfl : CompleteSflRdtFrame m (fun n ↦ hopfieldHypercubeSet n)
      (fun n ↦ hopfieldSphere (m n)) (fun _ _ ↦ 0) {1} {1} 1 α)
    {L_primal : ℝ}
    (hL_primal : Tendsto (fun n : ℕ ↦ hopfieldSqGroundEnergyN (m := m n) (hopfieldHypercube n)
      (hopfieldHypercube_nonempty n) 1) atTop (𝓝 L_primal)) :
    L_primal ≤ √(2 / π) + √α := by
  let v₀ : Fin 2 → ℝ := ![1, 0]
  have hγ_pos : 0 < √α / 2 := div_pos (Real.sqrt_pos.mpr hα_pos) two_pos
  have hadm : ParisiThetaAdmissible (2 * (√α / 2))
      (sflRdtInnerB v₀) (sflRdtInnerExp v₀) := by
    rw [parisiThetaAdmissible_zero]
    linarith [Real.sqrt_pos.mpr hα_pos]
  have hderiv_sph := (ProbabilityTheory.sflRdtSphQuad_d_zero_stationary hα_pos
    (p := v₀) (c := v₀) rfl (Or.inl rfl)).1
  have hderiv : HasDerivAt (fun γ ↦ barPsiRd α 0 v₀ v₀ v₀ γ 1) 0 (√α / 2) :=
    (hasDerivAt_barPsiRd_gammaSq_iff α 0 v₀ v₀ v₀ (√α / 2) 1).mpr hderiv_sph
  have h_n : ∀ᶠ n : ℕ in atTop, HasSflRdtAdmissibleParams 0 v₀ v₀ v₀ ∧
      HasSflRdtStationarity
        (fun p q c ↦ sflPsiRd 0 (m n) n (fun _ ↦ 0) (hopfieldHypercubeSet n)
          (hopfieldSphere (m n)) p q c 1 1 1) v₀ v₀ v₀ :=
    Eventually.of_forall fun _ ↦
      ⟨ProbabilityTheory.isSflRdtParams_zero, ⟨fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k⟩⟩
  have hle := (thm_prac1_pos_finite_d 0 m α hα_pos hα hm_pos hsfl v₀ v₀ v₀
    ProbabilityTheory.isSflRdtParams_zero hγ_pos hadm hderiv
    ⟨fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k⟩ (fun _ ↦ v₀) (fun _ ↦ v₀) (fun _ ↦ v₀) h_n
    tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds hL_primal).1
  have hval : -barPsiRd α 0 v₀ v₀ v₀ (√α / 2) 1 = √(2 / π) + √α := by
    rw [neg_barPsiRd_pos_eq, Fin.sum_univ_one, parisiThetaLogSum_zero, parisiThetaSeq_zero,
      phiBin_d_zero_eq]
    have hc1 : v₀ (0 : Fin 1).succ = 0 := rfl
    have hp0 : v₀ (Fin.castSucc (Fin.last 0)) = 1 := rfl
    have hsq : √α ^ 2 = α := Real.sq_sqrt hα_pos.le
    have hsr : √α ≠ 0 := (Real.sqrt_pos.mpr hα_pos).ne'
    rw [hc1, hp0]
    field_simp [hsr]
    nlinarith [hsq]
  rwa [hval] at hle

/-- Non-vacuity of `CompleteSflRdtFrame` for `s = 1` on singleton unit vectors. -/
theorem cor1_pos_singleton_nonvacuity :
    CompleteSflRdtFrame (fun n ↦ n)
      (fun n ↦ {if h : 0 < n then EuclideanSpace.single ⟨0, h⟩ (1 : ℝ) else 0})
      (fun n ↦ {if h : 0 < n then EuclideanSpace.single ⟨0, h⟩ (1 : ℝ) else 0})
      (fun _ _ ↦ 0) {1} {1} 1 1 :=
  (cor1_singleton_nonvacuity (Or.inl rfl)).1

/-! ### 2. Analytical & numerical evaluations (`r = 1, 2, 3`, general `r`) -/

/-- Exact `d = 0` (`r = 1` full) evaluation of `-barPsiRd` (`eq:prac19`). -/
theorem neg_barPsiRd_d_zero_eq (α : ℝ) {γSq : ℝ} (hγ : γSq ≠ 0) :
    -barPsiRd α 0 ![1, 0] ![1, 0] ![1, 0] γSq 1 = √(2 / π) + γSq + α / (4 * γSq) := by
  rw [neg_barPsiRd_pos_eq, Fin.sum_univ_one, parisiThetaLogSum_zero, parisiThetaSeq_zero,
    phiBin_d_zero_eq]
  have hc1 : (![1, 0] : Fin 2 → ℝ) (0 : Fin 1).succ = 0 := rfl
  have hp0 : (![1, 0] : Fin 2 → ℝ) (Fin.castSucc (Fin.last 0)) = 1 := rfl
  rw [hc1, hp0]
  field_simp [hγ]
  ring

/-- Exact `r = 1` (`d = 1` partial-to-full limit family `eq:prac19`) evaluation of `-barPsiRd` at
`p = q = ![1, 0, 0]`, `c = ![1, c₂, 0]` for `0 < c₂ < 2 * γSq`. -/
theorem neg_barPsiRd_r1_eq (α c₂ γSq : ℝ) :
    -barPsiRd α 1 ![1, 0, 0] ![1, 0, 0] ![1, c₂, 0] γSq 1 =
      -(1 / 2 : ℝ) * c₂ + phiBin 1 ![1, 0, 0] ![1, c₂, 0] + γSq -
        α * (2 * c₂)⁻¹ * Real.log ((2 * γSq - c₂) / (2 * γSq)) := by
  rw [neg_barPsiRd_pos_eq, Fin.sum_univ_two, parisiThetaLogSum_succ, parisiThetaLogSum_zero,
    parisiThetaSeq_succ, parisiThetaSeq_zero]
  have hb0 : sflRdtInnerB (![1, 0, 0] : Fin 3 → ℝ) 0 = 1 := by
    change sflBk (![1, 0, 0] : Fin 3 → ℝ) (Fin.rev (0 : Fin 1)).castSucc = 1
    simp [ProbabilityTheory.sflRdtB_def]
  have hm0 : sflRdtInnerExp (![1, c₂, 0] : Fin 3 → ℝ) 0 = c₂ := rfl
  have hp0 : (![1, 0, 0] : Fin 3 → ℝ) 0 = 1 := rfl
  have hp1 : (![1, 0, 0] : Fin 3 → ℝ) 1 = 0 := rfl
  have hp2 : (![1, 0, 0] : Fin 3 → ℝ) 2 = 0 := rfl
  have hc1 : (![1, c₂, 0] : Fin 3 → ℝ) 1 = c₂ := rfl
  have hc2 : (![1, c₂, 0] : Fin 3 → ℝ) 2 = 0 := rfl
  change -(1 / 2 : ℝ) * (((![1, 0, 0] : Fin 3 → ℝ) 0 * (![1, 0, 0] : Fin 3 → ℝ) 0 -
      (![1, 0, 0] : Fin 3 → ℝ) 1 * (![1, 0, 0] : Fin 3 → ℝ) 1) *
      (![1, c₂, 0] : Fin 3 → ℝ) 1 +
    ((![1, 0, 0] : Fin 3 → ℝ) 1 * (![1, 0, 0] : Fin 3 → ℝ) 1 -
      (![1, 0, 0] : Fin 3 → ℝ) 2 * (![1, 0, 0] : Fin 3 → ℝ) 2) *
      (![1, c₂, 0] : Fin 3 → ℝ) 2) +
    phiBin 1 ![1, 0, 0] ![1, c₂, 0] + γSq +
    α * ((-(2 * sflRdtInnerExp ![1, c₂, 0] 0)⁻¹ *
      Real.log ((2 * γSq - sflRdtInnerExp ![1, c₂, 0] 0 * sflRdtInnerB ![1, 0, 0] 0 ^ 2) /
        (2 * γSq)) + 0) +
      (![1, 0, 0] : Fin 3 → ℝ) 1 /
        (2 * (2 * γSq - sflRdtInnerExp ![1, c₂, 0] 0 * sflRdtInnerB ![1, 0, 0] 0 ^ 2))) = _
  simp only [hb0, hm0, hp0, hp1, hp2, hc1, hc2, one_pow, mul_one, zero_div]
  ring

/-- Small-`c₂` limit (`c₂ → 0⁺`) of `-barPsiRd α 1 ![1, 0, 0] ![1, 0, 0] ![1, c₂, 0] γSq 1`,
recovering the `r = 1` formula `√(2/π) + γSq + α / (4 * γSq)` (`eq:prac19`). -/
theorem tendsto_neg_barPsiRd_r1_nhdsGT_zero (α : ℝ) {γSq : ℝ} (hγ : 0 < γSq) :
    Tendsto (fun c₂ : ℝ ↦ -barPsiRd α 1 ![1, 0, 0] ![1, 0, 0] ![1, c₂, 0] γSq 1)
      (𝓝[>] 0) (𝓝 (√(2 / π) + γSq + α / (4 * γSq))) := by
  have hc1 : Tendsto (fun c₂ : ℝ ↦ -(1 / 2 : ℝ) * c₂) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun c₂ : ℝ ↦ -(1 / 2 : ℝ) * c₂) (𝓝 0) (𝓝 (-(1 / 2 : ℝ) * 0)) :=
      (continuous_const.mul continuous_id).continuousAt.tendsto
    simpa only [mul_zero] using h0.mono_left nhdsWithin_le_nhds
  have hc2 : Tendsto (fun c₂ : ℝ ↦ phiBin 1 ![1, 0, 0] ![1, c₂, 0]) (𝓝[>] 0) (𝓝 (√(2 / π))) :=
    tendsto_phiBin_r1_nhdsGT_zero le_rfl zero_le_one
  have hlog : Tendsto (fun c₂ : ℝ ↦
      α * (2 * c₂)⁻¹ * Real.log ((2 * γSq - c₂) / (2 * γSq))) (𝓝[>] 0) (𝓝 (-(α / (4 * γSq)))) := by
    let g : ℝ → ℝ := fun t ↦ Real.log (1 - t / (2 * γSq))
    have hd : HasDerivAt g (-(2 * γSq)⁻¹) 0 := by
      have hlin' : HasDerivAt (fun t : ℝ ↦ 1 - t / (2 * γSq)) (-(2 * γSq)⁻¹) 0 := by
        have h0 := ((hasDerivAt_id (0 : ℝ)).div_const (2 * γSq)).const_sub (1 : ℝ)
        have hfn : (fun t : ℝ ↦ 1 - id t / (2 * γSq)) = fun t : ℝ ↦ 1 - t / (2 * γSq) := rfl
        rw [hfn, one_div] at h0
        exact h0
      have hlog' := hlin'.log (by norm_num)
      simpa [g, one_div] using hlog'
    have hslope : Tendsto (fun c₂ : ℝ ↦ c₂⁻¹ * (g (0 + c₂) - g 0)) (𝓝[>] 0)
        (𝓝 (-(2 * γSq)⁻¹)) :=
      hd.tendsto_slope_zero.mono_left (nhdsWithin_mono 0 fun _ hx ↦ (Set.mem_Ioi.mp hx).ne')
    have hslope' : Tendsto (fun c₂ : ℝ ↦ c₂⁻¹ * Real.log ((2 * γSq - c₂) / (2 * γSq)))
        (𝓝[>] 0) (𝓝 (-(2 * γSq)⁻¹)) := by
      refine hslope.congr' (Eventually.of_forall fun c₂ ↦ ?_)
      have harg : 1 - c₂ / (2 * γSq) = (2 * γSq - c₂) / (2 * γSq) := by
        field_simp [hγ.ne']
      dsimp only [g]
      rw [zero_add, harg, show Real.log (1 - 0 / (2 * γSq)) = 0 by simp, sub_zero]
    have hscaled := hslope'.const_mul (α / 2)
    have hscaled' : Tendsto (fun c₂ : ℝ ↦ α * (2 * c₂)⁻¹ * Real.log ((2 * γSq - c₂) / (2 * γSq)))
        (𝓝[>] 0) (𝓝 (α / 2 * -(2 * γSq)⁻¹)) := by
      refine hscaled.congr' (Eventually.of_forall fun c₂ ↦ ?_)
      ring
    simpa only [show α / 2 * -(2 * γSq)⁻¹ = -(α / (4 * γSq)) by ring] using hscaled'
  have hsum := (((hc1.add hc2).add tendsto_const_nhds).sub hlog).congr'
    (Eventually.of_forall fun c₂ ↦ (neg_barPsiRd_r1_eq α c₂ γSq).symm)
  simpa only [zero_add, sub_neg_eq_add] using hsum

/-- Exact stationary point `γ̂_{sq} = √α / 2` and optimal value `√(2/π) + √α` at `r = 1`
(`eq:prac20`), for both `-barPsiRd` and its closed form `γ ↦ √(2/π) + γ + α / (4 * γ)`. -/
theorem r1_pos_stationary_gammaSq {α : ℝ} (hα : 0 < α) :
    (HasDerivAt (fun γ ↦ -barPsiRd α 0 ![1, 0] ![1, 0] ![1, 0] γ 1) 0 (√α / 2) ∧
      -barPsiRd α 0 ![1, 0] ![1, 0] ![1, 0] (√α / 2) 1 = √(2 / π) + √α) ∧
    (HasDerivAt (fun γ ↦ √(2 / π) + γ + α / (4 * γ)) 0 (√α / 2) ∧
      √(2 / π) + √α / 2 + α / (4 * (√α / 2)) = √(2 / π) + √α) := by
  let v₀ : Fin 2 → ℝ := ![1, 0]
  have hγ_pos : 0 < √α / 2 := div_pos (Real.sqrt_pos.mpr hα) two_pos
  have hderiv_sph := (ProbabilityTheory.sflRdtSphQuad_d_zero_stationary hα
    (p := v₀) (c := v₀) rfl (Or.inl rfl)).1
  have hderiv_psi : HasDerivAt (fun γ ↦ barPsiRd α 0 v₀ v₀ v₀ γ 1) 0 (√α / 2) :=
    (hasDerivAt_barPsiRd_gammaSq_iff α 0 v₀ v₀ v₀ (√α / 2) 1).mpr hderiv_sph
  have hderiv_neg : HasDerivAt (fun γ ↦ -barPsiRd α 0 v₀ v₀ v₀ γ 1) 0 (√α / 2) := by
    convert hderiv_psi.neg using 1; ring
  have hval : -barPsiRd α 0 v₀ v₀ v₀ (√α / 2) 1 = √(2 / π) + √α := by
    rw [neg_barPsiRd_d_zero_eq α hγ_pos.ne']
    have hsq : √α ^ 2 = α := Real.sq_sqrt hα.le
    have hsr : √α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
    field_simp [hsr]
    nlinarith [hsq]
  have hev : (fun γ ↦ √(2 / π) + γ + α / (4 * γ)) =ᶠ[𝓝 (√α / 2)]
      fun γ ↦ -barPsiRd α 0 v₀ v₀ v₀ γ 1 := by
    filter_upwards [Ioi_mem_nhds hγ_pos] with γ hγ
    exact (neg_barPsiRd_d_zero_eq α (Set.mem_Ioi.mp hγ).ne').symm
  have hderiv_closed := hderiv_neg.congr_of_eventuallyEq hev
  have hval_closed : √(2 / π) + √α / 2 + α / (4 * (√α / 2)) = √(2 / π) + √α := by
    rw [← neg_barPsiRd_d_zero_eq α hγ_pos.ne']
    exact hval
  exact ⟨⟨hderiv_neg, hval⟩, ⟨hderiv_closed, hval_closed⟩⟩

/-- Rigorous numerical verification of the `r = 1`, `α = 1` square value `√(2/π) + 1 ≈ 1.7979`
(`eq:prac21`) via `Real.pi_gt_d6` and `Real.pi_lt_d6`. -/
theorem r1_pos_square_numeric_bounds :
    (1.79785 < √(2 / π) + 1 ∧ √(2 / π) + 1 < 1.79795) ∧
      (1.7978 < √(2 / π) + 1 ∧ √(2 / π) + 1 < 1.7980) := by
  have hlo_sq : (0.79785 : ℝ) ^ 2 < 2 / π := by
    rw [lt_div_iff₀ Real.pi_pos]
    nlinarith [Real.pi_lt_d6]
  have hhi_sq : 2 / π < (0.79795 : ℝ) ^ 2 := by
    rw [div_lt_iff₀ Real.pi_pos]
    nlinarith [Real.pi_gt_d6]
  have hlo : (0.79785 : ℝ) < √(2 / π) :=
    Real.lt_sqrt_of_sq_lt hlo_sq
  have hhi : √(2 / π) < (0.79795 : ℝ) :=
    (Real.sqrt_lt' (by norm_num)).mpr hhi_sq
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Exact partial `r = 2` (`d = 1` with `p = q = ![1, 0, 0]`, `c = ![1, c₂, 0]`) formula
(`eq:prac22`), including the 1-level `parisiLogMoment` representation of `phiBin`. -/
theorem neg_barPsiRd_r2_partial_eq (α c₂ γSq : ℝ) :
    -barPsiRd α 1 ![1, 0, 0] ![1, 0, 0] ![1, c₂, 0] γSq 1 =
      -(1 / 2 : ℝ) * c₂ + phiBin 1 ![1, 0, 0] ![1, c₂, 0] + γSq -
        α * (2 * c₂)⁻¹ * Real.log ((2 * γSq - c₂) / (2 * γSq)) ∧
      phiBin 1 ![1, 0, 0] ![1, c₂, 0] =
        parisiLogMoment (gaussianReal 0 1) c₂ (fun v : ℝ ↦ |v|) := by
  refine ⟨neg_barPsiRd_r1_eq α c₂ γSq, ?_⟩
  rw [phiBin_def]
  have hc0 : sflCk (![1, 0, 0] : Fin 3 → ℝ) (Fin.rev (0 : Fin 1)).castSucc = 1 := by
    change √((![1, 0, 0] : Fin 3 → ℝ) 0 - (![1, 0, 0] : Fin 3 → ℝ) 1) = 1
    simp
  have hc1 : sflCk (![1, 0, 0] : Fin 3 → ℝ) (Fin.last 1) = 0 := by
    change √((![1, 0, 0] : Fin 3 → ℝ) 1 - (![1, 0, 0] : Fin 3 → ℝ) 2) = 0
    simp
  have hm0 : sflRdtInnerExp (![1, c₂, 0] : Fin 3 → ℝ) 0 = c₂ := rfl
  have hpt (z_out : ℝ) :
      parisiCascadeSeq (fun _ : Fin 1 ↦ gaussianReal 0 1) (sflRdtInnerExp ![1, c₂, 0])
          (fun v ↦ |sflCk (![1, 0, 0] : Fin 3 → ℝ) (Fin.last 1) * z_out +
            ∑ l : Fin 1, sflCk (![1, 0, 0] : Fin 3 → ℝ) (Fin.rev l).castSucc * v l|) =
        parisiLogMoment (gaussianReal 0 1) c₂ (fun v : ℝ ↦ |v|) := by
    rw [parisiCascadeSeq_succ, hm0]
    congr 1
    ext u
    rw [parisiCascadeSeq_zero, Fin.sum_univ_one, Fin.cons_zero, hc0, hc1, zero_mul, zero_add,
      one_mul]
  have hint_eq : ∫ z_out : ℝ,
      parisiCascadeSeq (fun _ : Fin 1 ↦ gaussianReal 0 1) (sflRdtInnerExp ![1, c₂, 0])
        (fun v ↦ |sflCk (![1, 0, 0] : Fin 3 → ℝ) (Fin.last 1) * z_out +
          ∑ l : Fin 1, sflCk (![1, 0, 0] : Fin 3 → ℝ) (Fin.rev l).castSucc * v l|)
      ∂(gaussianReal 0 1) =
      ∫ _ : ℝ, parisiLogMoment (gaussianReal 0 1) c₂ (fun v : ℝ ↦ |v|) ∂(gaussianReal 0 1) :=
    integral_congr_ae (ae_of_all _ hpt)
  rw [hint_eq, integral_const, probReal_univ, one_smul]

/-- Exact full `r = 2` (`d = 1`, `p = ![1, p₂, 0]`, `q = ![1, q₂, 0]`, `c = ![1, c₂, 0]`)
formula (`eq:prac24`) under `p₂ ≤ 1`. -/
theorem neg_barPsiRd_r2_full_eq (α p₂ q₂ c₂ γSq : ℝ) (hp₂ : p₂ ≤ 1) :
    -barPsiRd α 1 ![1, p₂, 0] ![1, q₂, 0] ![1, c₂, 0] γSq 1 =
      -(1 / 2 : ℝ) * (1 - p₂ * q₂) * c₂ +
        phiBin 1 ![1, q₂, 0] ![1, c₂, 0] + γSq +
        α * (-(2 * c₂)⁻¹ * Real.log ((2 * γSq - c₂ * (1 - p₂)) / (2 * γSq)) +
          p₂ / (2 * (2 * γSq - c₂ * (1 - p₂)))) := by
  rw [neg_barPsiRd_pos_eq, Fin.sum_univ_two, parisiThetaLogSum_succ, parisiThetaLogSum_zero,
    parisiThetaSeq_succ, parisiThetaSeq_zero]
  have hb0_sq : sflRdtInnerB (![1, p₂, 0] : Fin 3 → ℝ) 0 ^ 2 = 1 - p₂ := by
    change (√((![1, p₂, 0] : Fin 3 → ℝ) 0 - (![1, p₂, 0] : Fin 3 → ℝ) 1)) ^ 2 = 1 - p₂
    simpa using Real.sq_sqrt (sub_nonneg.mpr hp₂)
  have hm0 : sflRdtInnerExp (![1, c₂, 0] : Fin 3 → ℝ) 0 = c₂ := rfl
  have hp0 : (![1, p₂, 0] : Fin 3 → ℝ) 0 = 1 := rfl
  have hp1 : (![1, p₂, 0] : Fin 3 → ℝ) 1 = p₂ := rfl
  have hp2 : (![1, p₂, 0] : Fin 3 → ℝ) 2 = 0 := rfl
  have hq0 : (![1, q₂, 0] : Fin 3 → ℝ) 0 = 1 := rfl
  have hq1 : (![1, q₂, 0] : Fin 3 → ℝ) 1 = q₂ := rfl
  have hq2 : (![1, q₂, 0] : Fin 3 → ℝ) 2 = 0 := rfl
  have hc1 : (![1, c₂, 0] : Fin 3 → ℝ) 1 = c₂ := rfl
  have hc2 : (![1, c₂, 0] : Fin 3 → ℝ) 2 = 0 := rfl
  change -(1 / 2 : ℝ) * (((![1, p₂, 0] : Fin 3 → ℝ) 0 * (![1, q₂, 0] : Fin 3 → ℝ) 0 -
      (![1, p₂, 0] : Fin 3 → ℝ) 1 * (![1, q₂, 0] : Fin 3 → ℝ) 1) *
      (![1, c₂, 0] : Fin 3 → ℝ) 1 +
    ((![1, p₂, 0] : Fin 3 → ℝ) 1 * (![1, q₂, 0] : Fin 3 → ℝ) 1 -
      (![1, p₂, 0] : Fin 3 → ℝ) 2 * (![1, q₂, 0] : Fin 3 → ℝ) 2) *
      (![1, c₂, 0] : Fin 3 → ℝ) 2) +
    phiBin 1 ![1, q₂, 0] ![1, c₂, 0] + γSq +
    α * ((-(2 * sflRdtInnerExp ![1, c₂, 0] 0)⁻¹ *
      Real.log ((2 * γSq - sflRdtInnerExp ![1, c₂, 0] 0 * sflRdtInnerB ![1, p₂, 0] 0 ^ 2) /
        (2 * γSq)) + 0) +
      (![1, p₂, 0] : Fin 3 → ℝ) 1 /
        (2 * (2 * γSq - sflRdtInnerExp ![1, c₂, 0] 0 * sflRdtInnerB ![1, p₂, 0] 0 ^ 2))) = _
  rw [hb0_sq, hm0, hp0, hp1, hp2, hq0, hq1, hq2, hc1, hc2]
  ring

/-- Exact full `r = 3` (`d = 2`, `p = ![1, p₂, p₃, 0]`, `q = ![1, q₂, q₃, 0]`,
`c = ![1, c₂, c₃, 0]`) formula (`eq:prac26`) under `p₃ ≤ p₂ ≤ 1`. -/
theorem neg_barPsiRd_r3_full_eq (α p₂ p₃ q₂ q₃ c₂ c₃ γSq : ℝ)
    (hp₃₂ : p₃ ≤ p₂) (hp₂₁ : p₂ ≤ 1) :
    -barPsiRd α 2 ![1, p₂, p₃, 0] ![1, q₂, q₃, 0] ![1, c₂, c₃, 0] γSq 1 =
      -(1 / 2 : ℝ) * ((1 - p₂ * q₂) * c₂ + (p₂ * q₂ - p₃ * q₃) * c₃) +
        phiBin 2 ![1, q₂, q₃, 0] ![1, c₂, c₃, 0] + γSq +
        α * (-(2 * c₂)⁻¹ * Real.log ((2 * γSq - c₂ * (1 - p₂)) / (2 * γSq)) -
          (2 * c₃)⁻¹ * Real.log ((2 * γSq - c₂ * (1 - p₂) - c₃ * (p₂ - p₃)) /
            (2 * γSq - c₂ * (1 - p₂))) +
          p₃ / (2 * (2 * γSq - c₂ * (1 - p₂) - c₃ * (p₂ - p₃)))) := by
  let p : Fin 4 → ℝ := ![1, p₂, p₃, 0]
  let q : Fin 4 → ℝ := ![1, q₂, q₃, 0]
  let c : Fin 4 → ℝ := ![1, c₂, c₃, 0]
  rw [neg_barPsiRd_pos_eq, Fin.sum_univ_three, parisiThetaLogSum_succ, parisiThetaLogSum_succ,
    parisiThetaLogSum_zero, parisiThetaSeq_succ, parisiThetaSeq_succ, parisiThetaSeq_zero]
  have hb0_sq : sflRdtInnerB p 0 ^ 2 = p₂ - p₃ := by
    change (√(p 1 - p 2)) ^ 2 = p₂ - p₃
    simpa [p] using Real.sq_sqrt (sub_nonneg.mpr hp₃₂)
  have hb1_sq : sflRdtInnerB p (Fin.succ 0) ^ 2 = 1 - p₂ := by
    change (√(p 0 - p 1)) ^ 2 = 1 - p₂
    simpa [p] using Real.sq_sqrt (sub_nonneg.mpr hp₂₁)
  have hm0 : sflRdtInnerExp c 0 = c₃ := rfl
  have hm1 : sflRdtInnerExp c (Fin.succ 0) = c₂ := rfl
  have hfl : p (Fin.castSucc (Fin.last 2)) = p₃ := rfl
  have hp0 : p 0 = 1 := rfl
  have hp1 : p 1 = p₂ := rfl
  have hp2 : p 2 = p₃ := rfl
  have hp3 : p 3 = 0 := rfl
  have hq0 : q 0 = 1 := rfl
  have hq1 : q 1 = q₂ := rfl
  have hq2 : q 2 = q₃ := rfl
  have hq3 : q 3 = 0 := rfl
  have hc1 : c 1 = c₂ := rfl
  have hc2 : c 2 = c₃ := rfl
  have hc3 : c 3 = 0 := rfl
  change -(1 / 2 : ℝ) * ((p 0 * q 0 - p 1 * q 1) * c 1 + (p 1 * q 1 - p 2 * q 2) * c 2 +
      (p 2 * q 2 - p 3 * q 3) * c 3) +
    phiBin 2 q c + γSq +
    α * ((-(2 * sflRdtInnerExp c 0)⁻¹ *
        Real.log ((2 * γSq - sflRdtInnerExp c (Fin.succ 0) * sflRdtInnerB p (Fin.succ 0) ^ 2 -
            sflRdtInnerExp c 0 * sflRdtInnerB p 0 ^ 2) /
          (2 * γSq - sflRdtInnerExp c (Fin.succ 0) * sflRdtInnerB p (Fin.succ 0) ^ 2)) +
      (-(2 * sflRdtInnerExp c (Fin.succ 0))⁻¹ *
        Real.log ((2 * γSq - sflRdtInnerExp c (Fin.succ 0) * sflRdtInnerB p (Fin.succ 0) ^ 2) /
          (2 * γSq)) + 0)) +
      p (Fin.castSucc (Fin.last 2)) /
        (2 * (2 * γSq - sflRdtInnerExp c (Fin.succ 0) * sflRdtInnerB p (Fin.succ 0) ^ 2 -
          sflRdtInnerExp c 0 * sflRdtInnerB p 0 ^ 2))) = _
  rw [hb0_sq, hb1_sq, hm0, hm1, hfl, hp0, hp1, hp2, hp3, hq0, hq1, hq2, hq3, hc1, hc2, hc3]
  ring

/-- General `r = d + 1` closed-form `Θ_k` formula (`eq:prac29`–`eq:prac30`): for `Antitone p`,
`-barPsiRd α d p q c γSq 1 = -barPsiRdTheta α d p q c γSq 1`, expanded cleanly. -/
theorem neg_barPsiRd_eq_prac29 {d : ℕ} (α : ℝ) {p q c : Fin (d + 2) → ℝ}
    (hp : Antitone p) (γSq : ℝ) :
    -barPsiRd α d p q c γSq 1 =
      -(1 / 2 : ℝ) *
          (∑ k : Fin (d + 1), (p k.castSucc * q k.castSucc - p k.succ * q k.succ) * c k.succ) +
        phiBin d q c + γSq +
        α * ((∑ k : Fin d, -(2 * c k.castSucc.succ)⁻¹ *
            Real.log (thetaSeq (2 * γSq) p c k.succ / thetaSeq (2 * γSq) p c k.castSucc)) +
          p (Fin.castSucc (Fin.last d)) / (2 * thetaSeq (2 * γSq) p c (Fin.last d))) := by
  rw [barPsiRd_eq_thetaSeq α hp γSq 1, barPsiRdTheta_def]
  simp only [one_mul]
  ring

/-! ### 3. Modulo-`m` Theorem (`thme:thmprac2`, `hopflrdt.tex:1620–1646`) -/

/-- **Theorem 3 (Modulo-`m` positive square-root Hopfield lower bound, `thme:thmprac2`,
`eq:thmprac2eq1`–`eq:thmprac2eq3`)**: under `ModuloMSflRdtFrame`, the infimum over all `(d, c)`
with `HasSflRdtAdmissibleCParams d c` of `-barPsiRd` at `(p, q)`- and `γSq`-stationary parameters
lower-bounds `fPosMod`, and every level satisfies the `(p, q)` stationarity equations. -/
theorem thm_prac2_pos (m : ℕ → ℕ) (α : ℝ)
    (hα_pos : 0 < α) (hα : Tendsto (fun n : ℕ ↦ (m n : ℝ) / n) atTop (𝓝 α))
    (hm_pos : ∀ᶠ n in atTop, 0 < m n)
    (hsflMod : ModuloMSflRdtFrame m (fun n ↦ hopfieldHypercubeSet n)
      (fun n ↦ hopfieldSphere (m n)) (fun _ _ ↦ 0) {1} {1} 1 α)
    (fPosMod : ℝ)
    (hf : Tendsto (fun n : ℕ ↦ hopfieldSqGroundEnergyN (m := m n) (hopfieldHypercube n)
      (hopfieldHypercube_nonempty n) 1) atTop (𝓝 fPosMod))
    (pHat qHat : (d : ℕ) → (Fin (d + 2) → ℝ) → ℕ → Fin (d + 2) → ℝ)
    (pHatLim qHatLim : (d : ℕ) → (Fin (d + 2) → ℝ) → Fin (d + 2) → ℝ)
    (γSq : (d : ℕ) → (Fin (d + 2) → ℝ) → ℝ)
    (hBdd : BddBelow {v : ℝ | ∃ (d : ℕ) (c : Fin (d + 2) → ℝ),
      HasSflRdtAdmissibleCParams d c ∧
      v = -barPsiRd α d (pHatLim d c) (qHatLim d c) c (γSq d c) 1})
    (hc_cond : ∀ (d : ℕ) (c : Fin (d + 2) → ℝ), HasSflRdtAdmissibleCParams d c →
      HasSflRdtAdmissibleParams d (pHatLim d c) (qHatLim d c) c ∧
      0 < γSq d c ∧
      ParisiThetaAdmissible (2 * γSq d c) (sflRdtInnerB (pHatLim d c)) (sflRdtInnerExp c) ∧
      HasDerivAt (fun γ ↦ barPsiRd α d (pHatLim d c) (qHatLim d c) c γ 1) 0 (γSq d c) ∧
      HasSflRdtStationarityPQ
        (fun p q c' ↦ barPsiRd α d p q c' (γSq d c) 1) (pHatLim d c) (qHatLim d c) c ∧
      Tendsto (pHat d c) atTop (𝓝 (pHatLim d c)) ∧
      Tendsto (qHat d c) atTop (𝓝 (qHatLim d c)) ∧
      ∀ᶠ n in atTop, HasSflRdtAdmissibleParams d (pHat d c n) (qHat d c n) c ∧
        HasSflRdtStationarityPQ
          (fun p q c' ↦ sflPsiRd d (m n) n (fun _ ↦ 0) (hopfieldHypercubeSet n)
            (hopfieldSphere (m n)) p q c' 1 1 1)
          (pHat d c n) (qHat d c n) c) :
    sInf {v : ℝ | ∃ (d : ℕ) (c : Fin (d + 2) → ℝ),
        HasSflRdtAdmissibleCParams d c ∧
        v = -barPsiRd α d (pHatLim d c) (qHatLim d c) c (γSq d c) 1} ≤ fPosMod ∧
      ∀ (d : ℕ) (c : Fin (d + 2) → ℝ), HasSflRdtAdmissibleCParams d c →
        ∀ j : Fin d,
          ((pHatLim d c) j.succ.succ < (pHatLim d c) j.castSucc.castSucc →
            barPsiRdPDeriv α (pHatLim d c) (qHatLim d c) c (γSq d c) 1 j = 0) ∧
          ((qHatLim d c) j.succ.succ < (qHatLim d c) j.castSucc.castSucc →
            barPsiRdQDeriv (pHatLim d c) (qHatLim d c) c j = 0) := by
  let Lrd : (d : ℕ) → (Fin (d + 2) → ℝ) → ℝ :=
    fun d c ↦ barPsiRd α d (pHatLim d c) (qHatLim d c) c (γSq d c) 1
  let S_pos : Set ℝ := {v : ℝ | ∃ (d : ℕ) (c : Fin (d + 2) → ℝ),
    HasSflRdtAdmissibleCParams d c ∧ v = Lrd d c}
  let S_neg : Set ℝ := {v : ℝ | ∃ (d : ℕ) (c : Fin (d + 2) → ℝ),
    HasSflRdtAdmissibleCParams d c ∧ v = -Lrd d c}
  have hBddAbove : BddAbove S_pos := by
    obtain ⟨b, hb⟩ := hBdd
    refine ⟨-b, fun v hv ↦ ?_⟩
    obtain ⟨d, c, hc, rfl⟩ := hv
    have hle : b ≤ -Lrd d c := hb ⟨d, c, hc, rfl⟩
    linarith
  have hLrd_pq : ∀ (d : ℕ) (c : Fin (d + 2) → ℝ), HasSflRdtAdmissibleCParams d c →
      IsSflRdtPQDualLimit d m (fun n ↦ hopfieldHypercubeSet n)
        (fun n ↦ hopfieldSphere (m n)) (fun _ _ ↦ 0) 1 1 1 c (Lrd d c) := by
    intro d c hc
    obtain ⟨hHat, hγ, hadm, hderiv, _, hp, hq, h_n⟩ := hc_cond d c hc
    have hadm1 : ParisiThetaAdmissible (1 * (2 * γSq d c))
        (sflRdtInnerB (pHatLim d c)) (sflRdtInnerExp c) := by
      simpa only [one_mul] using hadm
    have hderiv1 :=
      (hasDerivAt_barPsiRd_gammaSq_iff α d (pHatLim d c) (qHatLim d c) c (γSq d c) 1).mp hderiv
    have htend := tendsto_sflRdtDual_hopfield_of_tendsto hα_pos hα hm_pos d hHat hγ (Or.inl rfl)
      hadm1 hderiv1 (h_n.mono fun _ hn ↦ hn.1) hp hq tendsto_const_nhds
    exact ⟨pHat d c, qHat d c, by simpa only [mul_zero] using h_n,
      by simpa only [mul_zero] using htend⟩
  have hprimal : Tendsto (fun n ↦ (∫ G, sflPsiRp (m n) n (fun _ ↦ 0)
        (hopfieldHypercubeSet n) (hopfieldSphere (m n)) 1 G
        ∂(TauCeti.Probability.stdGaussianMatrix (m n) n)) / √(n : ℝ))
      atTop (𝓝 (-fPosMod)) := by
    refine hf.neg.congr' ?_
    filter_upwards [hm_pos] with n hmn
    rw [hopfieldSqGroundEnergyN_eq_neg_primal hmn (hopfieldHypercube n)
      (hopfieldHypercube_nonempty n) 1]
    simp_rw [hopfieldHypercubeSet_def, hopfieldSphere_def]
    ring
  have hmod := moduloM_unit_norm (Or.inl rfl) hα_pos hα (hopfield_shells_eventually hm_pos)
    hsflMod (-fPosMod) hprimal Lrd hLrd_pq hBddAbove
  have hneg_set : -S_pos = S_neg := by
    ext y
    simp only [Set.mem_neg, Set.mem_ofPred_eq, S_pos, S_neg]
    constructor <;> rintro ⟨d, c, hc, hy⟩ <;> exact ⟨d, c, hc, by linarith⟩
  have hinf_le : sInf S_neg ≤ fPosMod := by
    rw [← hneg_set, Real.sInf_neg]
    linarith
  refine ⟨hinf_le, fun d c hc j ↦ ?_⟩
  obtain ⟨hHat, _, hadm, _, hstatPQ, _, _, _⟩ := hc_cond d c hc
  have htheta := thetaSeq_ne_zero_of_admissible hHat.2.2.1 hadm
  exact ⟨fun hlt ↦ thm_prac1_pos_p_stationary α hHat (γSq d c) htheta hstatPQ j hlt,
    fun hlt ↦ thm_prac1_pos_q_stationary α hHat (γSq d c) hstatPQ j hlt⟩

/-- Specialization of `thm_prac2_pos` at `d = 0` (`r = 1`), showing that `c = ![1, 0]` is
admissible, stationary at `γSq = √α / 2` with value `√(2 / π) + √α`, and upper-bounds the
modulo-`m` infimum `sInf_d,c (-barψ_{rd}) ≤ √(2 / π) + √α`. -/
theorem thm_prac2_pos_d_zero (α : ℝ) (hα : 0 < α)
    (pHatLim qHatLim : (d : ℕ) → (Fin (d + 2) → ℝ) → Fin (d + 2) → ℝ)
    (γSq : (d : ℕ) → (Fin (d + 2) → ℝ) → ℝ)
    (hp0 : pHatLim 0 ![1, 0] = ![1, 0])
    (hq0 : qHatLim 0 ![1, 0] = ![1, 0])
    (hγ0 : γSq 0 ![1, 0] = √α / 2)
    (hBdd : BddBelow {v : ℝ | ∃ (d : ℕ) (c : Fin (d + 2) → ℝ),
      HasSflRdtAdmissibleCParams d c ∧
      v = -barPsiRd α d (pHatLim d c) (qHatLim d c) c (γSq d c) 1}) :
    HasSflRdtAdmissibleCParams 0 ![1, 0] ∧
      -barPsiRd α 0 ![1, 0] ![1, 0] ![1, 0] (γSq 0 ![1, 0]) 1 = √(2 / π) + √α ∧
      sInf {v : ℝ | ∃ (d : ℕ) (c : Fin (d + 2) → ℝ),
        HasSflRdtAdmissibleCParams d c ∧
        v = -barPsiRd α d (pHatLim d c) (qHatLim d c) c (γSq d c) 1} ≤ √(2 / π) + √α ∧
      HasDerivAt (fun γ ↦ barPsiRd α 0 ![1, 0] ![1, 0] ![1, 0] γ 1) 0 (γSq 0 ![1, 0]) := by
  have hc0 : HasSflRdtAdmissibleCParams 0 ![1, 0] := ProbabilityTheory.isSflRdtParams_zero.cParams
  obtain ⟨_, hval⟩ := (r1_pos_stationary_gammaSq hα).1
  have hval' : -barPsiRd α 0 ![1, 0] ![1, 0] ![1, 0] (γSq 0 ![1, 0]) 1 = √(2 / π) + √α := by
    rw [hγ0, hval]
  have hmem :
      -barPsiRd α 0 ![1, 0] ![1, 0] ![1, 0] (γSq 0 ![1, 0]) 1 ∈
        {v : ℝ | ∃ (d : ℕ) (c : Fin (d + 2) → ℝ),
          HasSflRdtAdmissibleCParams d c ∧
          v = -barPsiRd α d (pHatLim d c) (qHatLim d c) c (γSq d c) 1} :=
    ⟨0, ![1, 0], hc0, by rw [hp0, hq0]⟩
  have hle : sInf {v : ℝ | ∃ (d : ℕ) (c : Fin (d + 2) → ℝ),
      HasSflRdtAdmissibleCParams d c ∧
      v = -barPsiRd α d (pHatLim d c) (qHatLim d c) c (γSq d c) 1} ≤ √(2 / π) + √α := by
    rw [← hval']
    exact csInf_le hBdd hmem
  have hderiv :
      HasDerivAt (fun γ ↦ barPsiRd α 0 ![1, 0] ![1, 0] ![1, 0] γ 1) 0 (γSq 0 ![1, 0]) := by
    rw [hγ0]
    exact (hasDerivAt_barPsiRd_gammaSq_iff α 0 ![1, 0] ![1, 0] ![1, 0] (√α / 2) 1).mpr
      (ProbabilityTheory.sflRdtSphQuad_d_zero_stationary hα
        (p := ![1, 0]) (c := ![1, 0]) rfl (Or.inl rfl)).1
  exact ⟨hc0, hval', hle, hderiv⟩

private def D_pos (c₂ q y : ℝ) : ℝ := y / (q * (1 - y)) + c₂ * √(y / q)

private lemma continuousOn_D_pos (c₂ : ℝ) {q : ℝ} (hq0 : 0 < q) :
    ContinuousOn (D_pos c₂ q) (Ico 0 1) := by
  refine ContinuousOn.add ?_ ?_
  · refine continuousOn_id.div
      (continuousOn_const.mul (continuousOn_const.sub continuousOn_id)) fun y hy ↦ ?_
    exact mul_ne_zero hq0.ne' (sub_ne_zero.mpr (ne_of_gt hy.2))
  · exact continuousOn_const.mul (continuousOn_id.div_const q).sqrt

private lemma strictMonoOn_D_pos {c₂ q : ℝ} (hc₂ : 0 < c₂) (hq0 : 0 < q) :
    StrictMonoOn (D_pos c₂ q) (Ico 0 1) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  have h1y₁ : 0 < 1 - y₁ := sub_pos.mpr hy₁.2
  have h1y₂ : 0 < 1 - y₂ := sub_pos.mpr hy₂.2
  have hterm1 : y₁ / (q * (1 - y₁)) < y₂ / (q * (1 - y₂)) := by
    rw [div_lt_div_iff₀ (mul_pos hq0 h1y₁) (mul_pos hq0 h1y₂)]
    nlinarith
  have hterm2 : c₂ * √(y₁ / q) < c₂ * √(y₂ / q) :=
    mul_lt_mul_of_pos_left
      (Real.sqrt_lt_sqrt (div_nonneg hy₁.1 hq0.le) (div_lt_div_of_pos_right hlt hq0)) hc₂
  exact add_lt_add hterm1 hterm2

private lemma exists_pStar {c₂ q : ℝ} (hc₂ : 0 < c₂) (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ p ∈ Ioo 0 1, D_pos c₂ q p = 1 / (1 - q) := by
  let δ : ℝ := min (1 / 2) ((1 - q) / (4 * q))
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq1
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos h1q_pos (by positivity))
  have hδ_le1 : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_le2 : δ ≤ (1 - q) / (4 * q) := min_le_right _ _
  let y_hi : ℝ := 1 - δ
  have hy_half : (1 / 2 : ℝ) ≤ y_hi := by dsimp only [y_hi]; linarith
  have hy_pos : 0 < y_hi := by linarith
  have hy_lt : y_hi < 1 := by dsimp only [y_hi]; linarith
  have hsub : Icc 0 y_hi ⊆ Ico 0 1 := fun y hy ↦ ⟨hy.1, lt_of_le_of_lt hy.2 hy_lt⟩
  have hcont : ContinuousOn (D_pos c₂ q) (Icc 0 y_hi) := (continuousOn_D_pos c₂ hq0).mono hsub
  have hq_prod_le : q * (1 - y_hi) ≤ (1 - q) / 4 := by
    rw [show 1 - y_hi = δ by ring]
    calc q * δ ≤ q * ((1 - q) / (4 * q)) := mul_le_mul_of_nonneg_left hδ_le2 hq0.le
      _ = (1 - q) / 4 := by field_simp [hq0.ne']
  have hq_prod_pos : 0 < q * (1 - y_hi) := mul_pos hq0 (by linarith)
  have hdiv_ge : 1 / (1 - q) ≤ y_hi / (q * (1 - y_hi)) := by
    rw [le_div_iff₀ hq_prod_pos]
    calc 1 / (1 - q) * (q * (1 - y_hi))
        ≤ 1 / (1 - q) * ((1 - q) / 4) := mul_le_mul_of_nonneg_left hq_prod_le (by positivity)
      _ = 1 / 4 := by field_simp [h1q_pos.ne']
      _ ≤ y_hi := by linarith
  have hhi : 1 / (1 - q) ≤ D_pos c₂ q y_hi := by
    dsimp only [D_pos]
    linarith [mul_nonneg hc₂.le (Real.sqrt_nonneg (y_hi / q))]
  have h0 : D_pos c₂ q 0 = 0 := by simp [D_pos]
  have hmem : 1 / (1 - q) ∈ Icc (D_pos c₂ q 0) (D_pos c₂ q y_hi) := ⟨by rw [h0]; positivity, hhi⟩
  obtain ⟨p, hp_icc, hp_eq⟩ := intermediate_value_Icc hy_pos.le hcont hmem
  have hp_ne : p ≠ 0 := by
    intro h0p
    rw [h0p, h0] at hp_eq
    have : 0 < 1 / (1 - q) := by positivity
    linarith
  exact ⟨p, ⟨lt_of_le_of_ne hp_icc.1 (Ne.symm hp_ne), lt_of_le_of_lt hp_icc.2 hy_lt⟩, hp_eq⟩

private def pStar (c₂ q : ℝ) : ℝ :=
  if h : 0 < c₂ ∧ 0 < q ∧ q < 1 then (exists_pStar h.1 h.2.1 h.2.2).choose else 0

private lemma pStar_mem {c₂ q : ℝ} (hc₂ : 0 < c₂) (hq0 : 0 < q) (hq1 : q < 1) :
    pStar c₂ q ∈ Ioo 0 1 := by
  have h : 0 < c₂ ∧ 0 < q ∧ q < 1 := ⟨hc₂, hq0, hq1⟩
  rw [pStar, dite_eq_left h]
  exact (exists_pStar h.1 h.2.1 h.2.2).choose_spec.1

private lemma D_pos_pStar {c₂ q : ℝ} (hc₂ : 0 < c₂) (hq0 : 0 < q) (hq1 : q < 1) :
    D_pos c₂ q (pStar c₂ q) = 1 / (1 - q) := by
  have h : 0 < c₂ ∧ 0 < q ∧ q < 1 := ⟨hc₂, hq0, hq1⟩
  rw [pStar, dite_eq_left h]
  exact (exists_pStar h.1 h.2.1 h.2.2).choose_spec.2

private lemma pStar_lt_of_gt {c₂ q y : ℝ} (hc₂ : 0 < c₂) (hq0 : 0 < q) (hq1 : q < 1)
    (hy : y ∈ Ico 0 1) (hgt : 1 / (1 - q) < D_pos c₂ q y) : pStar c₂ q < y := by
  rw [← D_pos_pStar hc₂ hq0 hq1] at hgt
  have hp := pStar_mem hc₂ hq0 hq1
  exact ((strictMonoOn_D_pos hc₂ hq0).lt_iff_lt ⟨hp.1.le, hp.2⟩ hy).mp hgt

private lemma lt_pStar_of_lt {c₂ q y : ℝ} (hc₂ : 0 < c₂) (hq0 : 0 < q) (hq1 : q < 1)
    (hy : y ∈ Ico 0 1) (hlt : D_pos c₂ q y < 1 / (1 - q)) : y < pStar c₂ q := by
  rw [← D_pos_pStar hc₂ hq0 hq1] at hlt
  have hp := pStar_mem hc₂ hq0 hq1
  exact ((strictMonoOn_D_pos hc₂ hq0).lt_iff_lt hy ⟨hp.1.le, hp.2⟩).mp hlt

private lemma continuousOn_pStar {c₂ : ℝ} (hc₂ : 0 < c₂) :
    ContinuousOn (pStar c₂) (Ioo 0 1) := by
  rw [Metric.continuousOn_iff]
  intro q₀ hq₀ ε hε
  obtain ⟨hq₀_0, hq₀_1⟩ := hq₀
  let p₀ := pStar c₂ q₀
  have hp₀_mem : p₀ ∈ Ioo 0 1 := pStar_mem hc₂ hq₀_0 hq₀_1
  let p_lo := max (p₀ / 2) (p₀ - ε / 2)
  let p_hi := min ((p₀ + 1) / 2) (p₀ + ε / 2)
  have hp_lo_mem : p_lo ∈ Ioo 0 1 :=
    ⟨lt_max_of_lt_left (half_pos hp₀_mem.1),
      max_lt (by linarith [hp₀_mem.2]) (by linarith [hp₀_mem.2])⟩
  have hp_hi_mem : p_hi ∈ Ioo 0 1 :=
    ⟨lt_min (by linarith [hp₀_mem.1]) (by linarith [hp₀_mem.1]),
      min_lt_of_left_lt (by linarith [hp₀_mem.2])⟩
  have hp_lo_lt : p_lo < p₀ := max_lt (by linarith [hp₀_mem.1]) (by linarith)
  have hp_lt_hi : p₀ < p_hi := lt_min (by linarith [hp₀_mem.2]) (by linarith)
  have hD_lo : D_pos c₂ q₀ p_lo - 1 / (1 - q₀) < 0 := by
    rw [← D_pos_pStar hc₂ hq₀_0 hq₀_1]
    exact sub_neg.mpr (strictMonoOn_D_pos hc₂ hq₀_0 ⟨hp_lo_mem.1.le, hp_lo_mem.2⟩
      ⟨hp₀_mem.1.le, hp₀_mem.2⟩ hp_lo_lt)
  have hD_hi : 0 < D_pos c₂ q₀ p_hi - 1 / (1 - q₀) := by
    rw [← D_pos_pStar hc₂ hq₀_0 hq₀_1]
    exact sub_pos.mpr (strictMonoOn_D_pos hc₂ hq₀_0 ⟨hp₀_mem.1.le, hp₀_mem.2⟩
      ⟨hp_hi_mem.1.le, hp_hi_mem.2⟩ hp_lt_hi)
  have hcont_q (y : ℝ) (hy : y ∈ Ioo 0 1) :
      ContinuousAt (fun q ↦ D_pos c₂ q y - 1 / (1 - q)) q₀ := by
    refine ContinuousAt.sub (ContinuousAt.add ?_ ?_) ?_
    · exact continuousAt_const.div (continuousAt_id.mul continuousAt_const)
        (mul_ne_zero hq₀_0.ne' (sub_ne_zero.mpr hy.2.ne'))
    · exact continuousAt_const.mul (continuousAt_const.div continuousAt_id hq₀_0.ne').sqrt
    · exact continuousAt_const.div (continuousAt_const.sub continuousAt_id)
        (sub_ne_zero.mpr hq₀_1.ne')
  have hev : ∀ᶠ q in 𝓝 q₀,
      D_pos c₂ q p_lo - 1 / (1 - q) < 0 ∧ 0 < D_pos c₂ q p_hi - 1 / (1 - q) :=
    ((hcont_q p_lo hp_lo_mem).eventually (eventually_lt_nhds hD_lo)).and
      ((hcont_q p_hi hp_hi_mem).eventually (eventually_gt_nhds hD_hi))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨δ, hδ_pos, fun q hq hdist ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hδ hdist
  have hp_gt : p_lo < pStar c₂ q :=
    lt_pStar_of_lt hc₂ hq.1 hq.2 ⟨hp_lo_mem.1.le, hp_lo_mem.2⟩ (sub_neg.mp h1)
  have hp_lt : pStar c₂ q < p_hi :=
    pStar_lt_of_gt hc₂ hq.1 hq.2 ⟨hp_hi_mem.1.le, hp_hi_mem.2⟩ (sub_pos.mp h2)
  have hle1 : p₀ - ε / 2 ≤ p_lo := le_max_right _ _
  have hle2 : p_hi ≤ p₀ + ε / 2 := min_le_right _ _
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private lemma antitone_vec3_pos {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    Antitone (![1, a, 0] : Fin 3 → ℝ) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first | exact absurd hij (by decide) | exact le_rfl | exact ha0 | exact ha1 |
      exact ha0.trans ha1

private lemma continuousOn_F_pos {c₂ : ℝ} (hc₂ : 0 < c₂) :
    ContinuousOn (fun q ↦ ovlpPFormula 1 ![1, q, 0] ![1, c₂, 0] 0 - pStar c₂ q) (Ioo 0 1) := by
  let q_ref : Fin 3 → ℝ := ![1, 1 / 2, 0]
  have hq_anti : Antitone q_ref := antitone_vec3_pos (by norm_num) (by norm_num)
  have hAdm : HasSflRdtAdmissibleParams 1 q_ref q_ref ![1, c₂, 0] :=
    ⟨rfl, rfl, hq_anti, rfl, rfl, hq_anti, rfl, rfl, fun k ↦ by fin_cases k; exact hc₂⟩
  have hovlp_cont : ContinuousOn (fun q ↦ ovlpPFormula 1 ![1, q, 0] ![1, c₂, 0] 0) (Ioo 0 1) := by
    have hcon := (continuousOn_ovlpPFormula_update_q hAdm 0).mono
      (Ioo_subset_Icc_self : Ioo (0 : ℝ) 1 ⊆ Icc (q_ref 2) (q_ref 0))
    refine hcon.congr fun q _ ↦ ?_
    congr 1
    ext i
    fin_cases i <;> simp [q_ref]
  exact hovlp_cont.sub (continuousOn_pStar hc₂)

private lemma multipoint_saddle_props {c₂ q₂ : ℝ} (hc₂ : 0 < c₂) (hq0 : 0 < q₂) (hq1 : q₂ < 1)
    (hovlp : ovlpPFormula 1 ![1, q₂, 0] ![1, c₂, 0] 0 = pStar c₂ q₂) :
    let p : Fin 3 → ℝ := ![1, pStar c₂ q₂, 0]
    let q : Fin 3 → ℝ := ![1, q₂, 0]
    let c : Fin 3 → ℝ := ![1, c₂, 0]
    let γSq : ℝ := (√(pStar c₂ q₂ / q₂) + c₂ * (1 - pStar c₂ q₂)) / 2
    HasSflRdtAdmissibleParams 1 p q c ∧
    0 < p 1 ∧ p 1 < 1 ∧ 0 < q 1 ∧ q 1 < 1 ∧ 0 < γSq ∧
    ParisiThetaAdmissible (2 * γSq) (sflRdtInnerB p) (sflRdtInnerExp c) ∧
    HasDerivAt (fun γ ↦ barPsiRd 1 1 p q c γ 1) 0 γSq ∧
    HasSflRdtStationarityPQ (fun p' q' c' ↦ barPsiRd 1 1 p' q' c' γSq 1) p q c ∧
    barPsiRdPDeriv 1 p q c γSq 1 0 = 0 ∧
    barPsiRdQDeriv p q c 0 = 0 := by
  intro p q c γSq
  let p₂ : ℝ := pStar c₂ q₂
  let θ₁ : ℝ := √(p₂ / q₂)
  obtain ⟨hp0, hp1⟩ := pStar_mem hc₂ hq0 hq1
  have hθ₁_pos : 0 < θ₁ := Real.sqrt_pos.mpr (div_pos hp0 hq0)
  have hγ_pos : 0 < γSq := by
    have : 0 ≤ c₂ * (1 - p₂) := mul_nonneg hc₂.le (sub_pos.mpr hp1).le
    dsimp only [γSq]
    linarith [hθ₁_pos]
  have hHat : HasSflRdtAdmissibleParams 1 p q c :=
    ⟨rfl, rfl, antitone_vec3_pos hp0.le hp1.le, rfl, rfl, antitone_vec3_pos hq0.le hq1.le,
      rfl, rfl, fun k ↦ by fin_cases k; exact hc₂⟩
  have hb0_sq : sflRdtInnerB p 0 ^ 2 = 1 - p₂ := by
    change ProbabilityTheory.sflRdtB p (Fin.rev (0 : Fin 1)).castSucc ^ 2 = 1 - p₂
    rw [Fin.rev_zero, ProbabilityTheory.sflRdtB_def]
    exact Real.sq_sqrt (sub_nonneg.mpr hp1.le)
  have hm0 : sflRdtInnerExp c 0 = c₂ := rfl
  have hparisi_seq : parisiThetaSeq (2 * γSq) (sflRdtInnerB p) (sflRdtInnerExp c) = θ₁ := by
    rw [parisiThetaSeq_succ, parisiThetaSeq_zero, hb0_sq, hm0]
    dsimp only [γSq, θ₁, p₂]
    ring
  have hadm : ParisiThetaAdmissible (2 * γSq) (sflRdtInnerB p) (sflRdtInnerExp c) := by
    rw [parisiThetaAdmissible_succ, parisiThetaAdmissible_zero, hparisi_seq]
    exact ⟨(mul_pos two_pos hγ_pos).ne', div_pos hθ₁_pos (mul_pos two_pos hγ_pos)⟩
  have hθ_sq : θ₁ ^ 2 = p₂ / q₂ := Real.sq_sqrt (div_nonneg hp0.le hq0.le)
  have hp2_div : p₂ / θ₁ ^ 2 = q₂ := by
    rw [hθ_sq, div_div_eq_mul_div, mul_div_cancel_left₀ _ hp0.ne']
  have hquad_term : (1 - p₂) / ((2 * γSq) * θ₁) = 1 - q₂ := by
    have hp1_ne : 1 - p₂ ≠ 0 := (sub_pos.mpr hp1).ne'
    have hq1_ne : 1 - q₂ ≠ 0 := (sub_pos.mpr hq1).ne'
    have hD := D_pos_pStar hc₂ hq0 hq1
    have hmul_eq : (2 * γSq) * θ₁ * (1 - q₂) = 1 - p₂ := by
      have h1 : p₂ / q₂ + c₂ * (1 - p₂) * θ₁ =
          (1 - p₂) * (p₂ / (q₂ * (1 - p₂)) + c₂ * θ₁) := by
        field_simp [hq0.ne', hp1_ne]
      have h2 : (2 * γSq) * θ₁ = θ₁ ^ 2 + c₂ * (1 - p₂) * θ₁ := by
        dsimp only [γSq, θ₁, p₂]
        ring
      rw [h2, hθ_sq, h1]
      dsimp only [D_pos, θ₁, p₂] at hD ⊢
      rw [hD]
      field_simp [hq1_ne]
    have hden : (2 * γSq) * θ₁ ≠ 0 := mul_ne_zero (mul_pos two_pos hγ_pos).ne' hθ₁_pos.ne'
    field_simp [hden]
    linarith [hmul_eq]
  have hderiv : HasDerivAt (fun γ ↦ barPsiRd 1 1 p q c γ 1) 0 γSq := by
    have hadm1 : ParisiThetaAdmissible (1 * (2 * γSq)) (sflRdtInnerB p) (sflRdtInnerExp c) := by
      simpa only [one_mul] using hadm
    have hsph := ProbabilityTheory.hasDerivAt_sflRdtSphQuad 1 hHat.cParams hadm1
    have hzero : 1 * (1 - 1 * (parisiGibbsQuadSum (1 * (2 * γSq)) (sflRdtInnerB p)
        (sflRdtInnerExp c) + p (Fin.castSucc (Fin.last 1)) /
          parisiThetaSeq (1 * (2 * γSq)) (sflRdtInnerB p) (sflRdtInnerExp c) ^ 2)) = 0 := by
      simp_rw [one_mul]
      rw [parisiGibbsQuadSum_succ, parisiGibbsQuadSum_zero, parisiThetaSeq_zero, hb0_sq,
        hparisi_seq, show p (Fin.castSucc (Fin.last 1)) = p₂ from rfl, hquad_term, hp2_div]
      ring
    exact (hasDerivAt_barPsiRd_gammaSq_iff 1 1 p q c γSq 1).mpr (hsph.congr_deriv hzero)
  have hp_deriv : barPsiRdPDeriv 1 p q c γSq 1 0 = 0 := by
    rw [barPsiRdPDeriv_def]
    have hfilt : (Finset.univ.filter fun m : Fin 1 ↦ (0 : Fin 1) < m) = ∅ := by
      ext m; simp [Fin.eq_zero m]
    have hth1 : thetaSeq (1 * (2 * γSq)) p c (Fin.last 1) = θ₁ := by
      rw [one_mul, thetaSeq_eq_parisiThetaSeq _ hHat, hparisi_seq]
    rw [hfilt, Finset.sum_empty, add_zero, hth1, show p (Fin.castSucc (Fin.last 1)) = p₂ from rfl,
      hp2_div, show q (0 : Fin 1).castSucc.succ = q₂ from rfl]
    ring
  have hq_deriv : barPsiRdQDeriv p q c 0 = 0 := by
    rw [barPsiRdQDeriv_def, show p (0 : Fin 1).castSucc.succ = p₂ from rfl,
      show q = ![1, q₂, 0] from rfl, show c = ![1, c₂, 0] from rfl, hovlp]
    ring
  have hstatPQ : HasSflRdtStationarityPQ (fun p' q' c' ↦ barPsiRd 1 1 p' q' c' γSq 1) p q c := by
    intro k
    obtain rfl : k = 0 := Fin.eq_zero k
    have htheta := thetaSeq_ne_zero_of_admissible hHat.2.2.1 hadm
    have hdp := hasDerivAt_barPsiRd_p 1 hHat γSq 1 0 hp0 hp1
      (by simpa only [one_mul] using htheta)
    have hdq := hasDerivAt_barPsiRd_q 1 hHat γSq 1 0 hq0 hq1
    rw [hp_deriv] at hdp
    rw [hq_deriv] at hdq
    exact ⟨hdp.hasDerivWithinAt, hdq.hasDerivWithinAt⟩
  exact ⟨hHat, hp0, hp1, hq0, hq1, hγ_pos, hadm, hderiv, hstatPQ, hp_deriv, hq_deriv⟩

/-- Unconditional 2-point non-vacuity witness for the explicit dual-potential conditions of
`thm_prac2_pos` at `d = 1`, `α = 1`, `C = {![1, 5, 0], ![1, (10 : ℝ) ^ 9, 0]}`, solving the
coupled `(p, q, γSq)` saddle system via the intermediate value theorem at strictly interior
points `q₁ ∈ (1/4, 1 - 10^{-8})` and `q₂ ∈ (1 - 10^{-8}, 1 - 10^{-20})`. -/
theorem thm_prac2_pos_multipoint_nonvacuity :
    ∃ (pHat qHat : (Fin 3 → ℝ) → Fin 3 → ℝ) (γSq : (Fin 3 → ℝ) → ℝ),
      let C : Set (Fin 3 → ℝ) := {![1, 5, 0], ![1, (10 : ℝ) ^ 9, 0]}
      C.Nonempty ∧
      BddBelow ((fun c ↦ -barPsiRd 1 1 (pHat c) (qHat c) c (γSq c) 1) '' C) ∧
      (∀ c ∈ C,
        HasSflRdtAdmissibleParams 1 (pHat c) (qHat c) c ∧
        0 < pHat c 1 ∧ pHat c 1 < 1 ∧
        0 < qHat c 1 ∧ qHat c 1 < 1 ∧
        0 < γSq c ∧
        ParisiThetaAdmissible (2 * γSq c) (sflRdtInnerB (pHat c)) (sflRdtInnerExp c) ∧
        HasDerivAt (fun γ ↦ barPsiRd 1 1 (pHat c) (qHat c) c γ 1) 0 (γSq c) ∧
        HasSflRdtStationarityPQ
          (fun p q c' ↦ barPsiRd 1 1 p q c' (γSq c) 1) (pHat c) (qHat c) c ∧
        barPsiRdPDeriv 1 (pHat c) (qHat c) c (γSq c) 1 0 = 0 ∧
        barPsiRdQDeriv (pHat c) (qHat c) c 0 = 0) ∧
      qHat ![1, 5, 0] 1 < 1 - 1 / (10 : ℝ) ^ 8 ∧
      1 - 1 / (10 : ℝ) ^ 8 < qHat ![1, (10 : ℝ) ^ 9, 0] 1 := by
  have hex1 : ∃ q₁ ∈ Ioo (1 / 4 : ℝ) (1 - 1 / (10 : ℝ) ^ 8),
      ovlpPFormula 1 ![1, q₁, 0] ![1, 5, 0] 0 = pStar 5 q₁ := by
    let q_lo : ℝ := 1 / 4
    let q_hi : ℝ := 1 - 1 / (10 : ℝ) ^ 8
    have hcont : ContinuousOn (fun q ↦ ovlpPFormula 1 ![1, q, 0] ![1, 5, 0] 0 - pStar 5 q)
        (Icc q_lo q_hi) :=
      (continuousOn_F_pos (by norm_num)).mono fun x hx ↦ by
        dsimp only [q_lo, q_hi] at hx
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hF_lo : 0 < ovlpPFormula 1 ![1, q_lo, 0] ![1, 5, 0] 0 - pStar 5 q_lo := by
      have hov_ub := (one_sub_ovlpPFormula_r2_le (q₂ := q_lo) (c₂ := 5)
        (by norm_num) (by norm_num)).2
      have hsq_q : √q_lo = 1 / 2 := by
        rw [show q_lo = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hsq_q] at hov_ub
      have hov_ge : (17 / 25 : ℝ) ≤ ovlpPFormula 1 ![1, q_lo, 0] ![1, 5, 0] 0 := by linarith
      have hp_lt : pStar 5 q_lo < 1 / 50 := by
        refine pStar_lt_of_gt (by norm_num) (by norm_num) (by norm_num)
          ⟨by norm_num, by norm_num⟩ ?_
        have hsqrt_gt : (4 / 15 : ℝ) < √((1 / 50 : ℝ) / q_lo) :=
          Real.lt_sqrt_of_sq_lt (by dsimp only [q_lo]; norm_num)
        have hterm1 : (0 : ℝ) ≤ (1 / 50 : ℝ) / (q_lo * (1 - 1 / 50)) := by
          dsimp only [q_lo]; norm_num
        dsimp only [D_pos]
        rw [show (1 : ℝ) / (1 - q_lo) = 4 / 3 by dsimp only [q_lo]; norm_num]
        nlinarith
      linarith
    have hF_hi : ovlpPFormula 1 ![1, q_hi, 0] ![1, 5, 0] 0 - pStar 5 q_hi < 0 := by
      have hsq_1q : √(1 - q_hi) = 1 / (10 : ℝ) ^ 4 := by
        rw [show 1 - q_hi = (1 / (10 : ℝ) ^ 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hc_le : 5 * √(1 - q_hi) ≤ 1 := by rw [hsq_1q]; norm_num
      have hov_lb := (one_sub_ovlpPFormula_r2_ge (q₂ := q_hi) (c₂ := 5)
        (by norm_num) (by norm_num) (by norm_num)).2 hc_le
      have hsqrt_q_pos : 0 < √q_hi := Real.sqrt_pos.mpr (by norm_num)
      have hsqrt_q_le : √q_hi ≤ 1 := Real.sqrt_le_one.mpr (by norm_num)
      have hrat_ge : 1 / (10 : ℝ) ^ 4 ≤ √(1 - q_hi) / √q_hi := by
        rw [le_div_iff₀ hsqrt_q_pos, hsq_1q]
        exact (mul_le_mul_of_nonneg_left hsqrt_q_le (by positivity)).trans_eq (mul_one _)
      have hmin_ge : 1 / (10 : ℝ) ^ 4 ≤ min 1 (√(1 - q_hi) / √q_hi) :=
        le_min (by norm_num) hrat_ge
      have hov_le : ovlpPFormula 1 ![1, q_hi, 0] ![1, 5, 0] 0 ≤ 1 - 1 / (10 : ℝ) ^ 7 := by
        linarith
      have hlt_p : 1 - 1 / (10 : ℝ) ^ 7 < pStar 5 q_hi := by
        refine lt_pStar_of_lt (by norm_num) (by norm_num) (by norm_num)
          ⟨by norm_num, by norm_num⟩ ?_
        let u : ℝ := 1 - 1 / (10 : ℝ) ^ 7
        have hterm1 : u / (q_hi * (1 - u)) < 2 * (10 : ℝ) ^ 7 := by
          rw [div_lt_iff₀ (by dsimp only [u, q_hi]; positivity)]
          dsimp only [u, q_hi]
          norm_num
        have hterm2_sq : u / q_hi < 2 ^ 2 := by
          rw [div_lt_iff₀ (by dsimp only [q_hi]; norm_num)]
          dsimp only [u, q_hi]
          norm_num
        have hterm2 : √(u / q_hi) < 2 := (Real.sqrt_lt' (by norm_num)).mpr hterm2_sq
        dsimp only [D_pos]
        rw [show (1 : ℝ) / (1 - q_hi) = (10 : ℝ) ^ 8 by dsimp only [q_hi]; norm_num]
        linarith
      exact sub_neg.mpr (lt_of_le_of_lt hov_le hlt_p)
    obtain ⟨q₁, hq₁_icc, hq₁_eq⟩ :=
      intermediate_value_Icc' (by norm_num : q_lo ≤ q_hi) hcont ⟨hF_hi.le, hF_lo.le⟩
    dsimp only at hq₁_eq
    have hne_lo : q₁ ≠ q_lo := fun h ↦ by rw [← h, hq₁_eq] at hF_lo; exact lt_irrefl 0 hF_lo
    have hne_hi : q₁ ≠ q_hi := fun h ↦ by rw [← h, hq₁_eq] at hF_hi; exact lt_irrefl 0 hF_hi
    exact ⟨q₁, ⟨lt_of_le_of_ne hq₁_icc.1 (Ne.symm hne_lo), lt_of_le_of_ne hq₁_icc.2 hne_hi⟩,
      sub_eq_zero.mp hq₁_eq⟩
  have hex2 : ∃ q₂ ∈ Ioo (1 - 1 / (10 : ℝ) ^ 8) (1 - 1 / (10 : ℝ) ^ 20),
      ovlpPFormula 1 ![1, q₂, 0] ![1, (10 : ℝ) ^ 9, 0] 0 = pStar ((10 : ℝ) ^ 9) q₂ := by
    let q_lo : ℝ := 1 - 1 / (10 : ℝ) ^ 8
    let q_hi : ℝ := 1 - 1 / (10 : ℝ) ^ 20
    have hcont : ContinuousOn
        (fun q ↦ ovlpPFormula 1 ![1, q, 0] ![1, (10 : ℝ) ^ 9, 0] 0 - pStar ((10 : ℝ) ^ 9) q)
        (Icc q_lo q_hi) :=
      (continuousOn_F_pos (by positivity)).mono fun x hx ↦ by
        dsimp only [q_lo, q_hi] at hx
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hF_lo : 0 < ovlpPFormula 1 ![1, q_lo, 0] ![1, (10 : ℝ) ^ 9, 0] 0 -
        pStar ((10 : ℝ) ^ 9) q_lo := by
      have hov_ub := (one_sub_ovlpPFormula_r2_le (q₂ := q_lo) (c₂ := (10 : ℝ) ^ 9)
        (by norm_num) (by positivity)).2
      have hsq_ge : (1 / 2 : ℝ) ≤ √q_lo := Real.le_sqrt_of_sq_le (by dsimp only [q_lo]; norm_num)
      have hden_le : 4 / (5 * (10 : ℝ) ^ 9 * √q_lo) ≤ 4 / (5 * (10 : ℝ) ^ 9 * (1 / 2)) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
      have hov_ge : (99 / 100 : ℝ) < ovlpPFormula 1 ![1, q_lo, 0] ![1, (10 : ℝ) ^ 9, 0] 0 := by
        linarith
      have hp_lt : pStar ((10 : ℝ) ^ 9) q_lo < 1 / 100 := by
        refine pStar_lt_of_gt (by positivity) (by norm_num) (by norm_num)
          ⟨by norm_num, by norm_num⟩ ?_
        have hsqrt_sq : (1 / 10 : ℝ) ^ 2 < (1 / 100 : ℝ) / q_lo := by
          rw [lt_div_iff₀ (by dsimp only [q_lo]; norm_num)]
          dsimp only [q_lo]
          norm_num
        have hsqrt_gt : (1 / 10 : ℝ) < √((1 / 100 : ℝ) / q_lo) :=
          Real.lt_sqrt_of_sq_lt hsqrt_sq
        have hterm1 : (0 : ℝ) ≤ (1 / 100 : ℝ) / (q_lo * (1 - 1 / 100)) := by
          dsimp only [q_lo]; norm_num
        dsimp only [D_pos]
        rw [show (1 : ℝ) / (1 - q_lo) = (10 : ℝ) ^ 8 by dsimp only [q_lo]; norm_num]
        nlinarith
      exact sub_pos.mpr (lt_trans hp_lt (lt_trans (by norm_num) hov_ge))
    have hF_hi : ovlpPFormula 1 ![1, q_hi, 0] ![1, (10 : ℝ) ^ 9, 0] 0 -
        pStar ((10 : ℝ) ^ 9) q_hi < 0 := by
      have hsq_1q : √(1 - q_hi) = 1 / (10 : ℝ) ^ 10 := by
        rw [show 1 - q_hi = (1 / (10 : ℝ) ^ 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hc_le : (10 : ℝ) ^ 9 * √(1 - q_hi) ≤ 1 := by rw [hsq_1q]; norm_num
      have hov_lb := (one_sub_ovlpPFormula_r2_ge (q₂ := q_hi) (c₂ := (10 : ℝ) ^ 9)
        (by norm_num) (by norm_num) (by positivity)).2 hc_le
      have hsqrt_q_pos : 0 < √q_hi := Real.sqrt_pos.mpr (by norm_num)
      have hsqrt_q_le : √q_hi ≤ 1 := Real.sqrt_le_one.mpr (by norm_num)
      have hrat_ge : 1 / (10 : ℝ) ^ 10 ≤ √(1 - q_hi) / √q_hi := by
        rw [le_div_iff₀ hsqrt_q_pos, hsq_1q]
        exact (mul_le_mul_of_nonneg_left hsqrt_q_le (by positivity)).trans_eq (mul_one _)
      have hmin_ge : 1 / (10 : ℝ) ^ 10 ≤ min 1 (√(1 - q_hi) / √q_hi) :=
        le_min (by norm_num) hrat_ge
      have hov_le :
          ovlpPFormula 1 ![1, q_hi, 0] ![1, (10 : ℝ) ^ 9, 0] 0 ≤ 1 - 1 / (10 : ℝ) ^ 13 := by
        linarith
      have hlt_p : 1 - 1 / (10 : ℝ) ^ 13 < pStar ((10 : ℝ) ^ 9) q_hi := by
        refine lt_pStar_of_lt (by positivity) (by norm_num) (by norm_num)
          ⟨by norm_num, by norm_num⟩ ?_
        let u : ℝ := 1 - 1 / (10 : ℝ) ^ 13
        have hterm1 : u / (q_hi * (1 - u)) < 2 * (10 : ℝ) ^ 13 := by
          rw [div_lt_iff₀ (by dsimp only [u, q_hi]; positivity)]
          dsimp only [u, q_hi]
          norm_num
        have hterm2_sq : u / q_hi < 2 ^ 2 := by
          rw [div_lt_iff₀ (by dsimp only [q_hi]; norm_num)]
          dsimp only [u, q_hi]
          norm_num
        have hterm2 : √(u / q_hi) < 2 := (Real.sqrt_lt' (by norm_num)).mpr hterm2_sq
        dsimp only [D_pos]
        rw [show (1 : ℝ) / (1 - q_hi) = (10 : ℝ) ^ 20 by dsimp only [q_hi]; norm_num]
        linarith
      exact sub_neg.mpr (lt_of_le_of_lt hov_le hlt_p)
    obtain ⟨q₂, hq₂_icc, hq₂_eq⟩ :=
      intermediate_value_Icc' (by norm_num : q_lo ≤ q_hi) hcont ⟨hF_hi.le, hF_lo.le⟩
    dsimp only at hq₂_eq
    have hne_lo : q₂ ≠ q_lo := fun h ↦ by rw [← h, hq₂_eq] at hF_lo; exact lt_irrefl 0 hF_lo
    have hne_hi : q₂ ≠ q_hi := fun h ↦ by rw [← h, hq₂_eq] at hF_hi; exact lt_irrefl 0 hF_hi
    exact ⟨q₂, ⟨lt_of_le_of_ne hq₂_icc.1 (Ne.symm hne_lo), lt_of_le_of_ne hq₂_icc.2 hne_hi⟩,
      sub_eq_zero.mp hq₂_eq⟩
  obtain ⟨q₁, hq₁_mem, hq₁_eq⟩ := hex1
  obtain ⟨q₂, hq₂_mem, hq₂_eq⟩ := hex2
  let qVal : (Fin 3 → ℝ) → ℝ := fun c ↦ if c 1 = 5 then q₁ else q₂
  let pHat : (Fin 3 → ℝ) → Fin 3 → ℝ := fun c ↦ ![1, pStar (c 1) (qVal c), 0]
  let qHat : (Fin 3 → ℝ) → Fin 3 → ℝ := fun c ↦ ![1, qVal c, 0]
  let γSq : (Fin 3 → ℝ) → ℝ :=
    fun c ↦ (√(pStar (c 1) (qVal c) / qVal c) + c 1 * (1 - pStar (c 1) (qVal c))) / 2
  refine ⟨pHat, qHat, γSq, ⟨![1, 5, 0], Or.inl rfl⟩,
    ((Set.finite_singleton _).insert _).image _ |>.bddBelow, ?_, ?_, ?_⟩
  · intro c hc
    rcases Set.mem_insert_iff.mp hc with rfl | hc2
    · have hqval : qVal ![1, 5, 0] = q₁ := by simp [qVal]
      have hpr := multipoint_saddle_props (c₂ := 5) (q₂ := q₁)
        (by norm_num) (by linarith [hq₁_mem.1]) (by linarith [hq₁_mem.2]) hq₁_eq
      simpa [pHat, qHat, γSq, hqval] using hpr
    · rw [Set.mem_singleton_iff.mp hc2]
      have hne : ((10 : ℝ) ^ 9 : ℝ) ≠ 5 := by norm_num
      have hqval : qVal ![1, (10 : ℝ) ^ 9, 0] = q₂ := by simp [qVal, hne]
      have hpr := multipoint_saddle_props (c₂ := (10 : ℝ) ^ 9) (q₂ := q₂)
        (by positivity) (by linarith [hq₂_mem.1]) (by linarith [hq₂_mem.2]) hq₂_eq
      simpa [pHat, qHat, γSq, hqval] using hpr
  · have hqval : qVal ![1, 5, 0] = q₁ := by simp [qVal]
    change qVal ![1, 5, 0] < 1 - 1 / (10 : ℝ) ^ 8
    rw [hqval]
    exact hq₁_mem.2
  · have hne : ((10 : ℝ) ^ 9 : ℝ) ≠ 5 := by norm_num
    have hqval : qVal ![1, (10 : ℝ) ^ 9, 0] = q₂ := by simp [qVal, hne]
    change 1 - 1 / (10 : ℝ) ^ 8 < qVal ![1, (10 : ℝ) ^ 9, 0]
    rw [hqval]
    exact hq₂_mem.1

end Papers.arxiv_2312_00071
