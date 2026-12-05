module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuyuki Sekitani, Yu Zhao, "Closest
   targets in Russell graph measure of strongly monotonic efficiency for an extended facet
   production possibility set", arXiv:2312.15422v1, https://arxiv.org/abs/2312.15422. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_15422.ClosestTargets

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparisons with Slacks-Based and Maximum Slacks-Based Efficiency Measures

This module formalizes the theoretical comparison between the maximum Russell graph measure ($G$),
the slacks-based measure ($\gamma$), and the maximum slacks-based measure ($\Gamma$) on an extended
facet production possibility set under standard Lean axioms:

1. **SBM and maximum SBM (`sbmMeasure`, `maxSBM`)**:
   - `sbmObj` ($\rho(\bm{\theta}, \bm{\phi})$), `sbmMeasure` ($\gamma$), `IsSBMOptimal`,
     `maxSBM` ($\Gamma$), and `IsMaxSBMOptimal`.
   - `exists_isMaxSBMOptimal_exfaPPS`, `maxSBM_pos_and_le_one` ($0 < \Gamma(\bm{x}, \bm{y}) \le 1$),
     and `sbmMeasure_nonneg_and_le_one` ($0 \le \gamma(\bm{x}, \bm{y}) \le 1$).
2. **Free-lunch avoidance vs. vanishing-input non-monotonicity of max SBM**:
   - `maxSBMOptimal_not_freeLunch`: any optimal projection point of the max SBM DEA model has
     nonzero total input and is not a free-lunch vector.
   - `maxSBM_le_of_vanishing_input`: if an optimal solution $(\bm{\theta}^*, \bm{\phi}^*)$ of max
     SBM has $\theta^*_i = 0$, then $\Gamma(\bm{x}, \bm{y}) \le \Gamma(\bm{x} + \tau \bm{e}_i,
     \bm{y})$ for all $\tau > 0$.
   - `exists_maxSBMOptimal_vanishing_input_counterexample`: non-vacuity and strict-monotonicity
     counterexample on a 3-DMU, 2-input, 1-output FDEF extended facet technology.

## Main declarations

- `sbmObj`, `maxSBM`, `IsMaxSBMOptimal`, `sbmMeasure`, `IsSBMOptimal`
- `exists_isMaxSBMOptimal_exfaPPS`, `maxSBM_pos_and_le_one`, `sbmMeasure_nonneg_and_le_one`
- `maxSBMOptimal_not_freeLunch`, `maxSBM_le_of_vanishing_input`
- `exists_maxSBMOptimal_vanishing_input_counterexample`

## Source correspondence

- Source: Kazuyuki Sekitani and Yu Zhao, `arXiv:2312.15422v1` (`JORS_checked2.tex`)
- `\label{maxSBM}`, `\label{SBM'}`: `sbmObj`, `maxSBM`, `IsMaxSBMOptimal`,
  `exists_isMaxSBMOptimal_exfaPPS`, `maxSBM_pos_and_le_one`, `sbmMeasure`, `IsSBMOptimal`,
  `sbmMeasure_nonneg_and_le_one`
- `\label{Co4.1}`: `maxSBMOptimal_not_freeLunch`
- `\label{Th4.2}`: `maxSBM_le_of_vanishing_input`,
  `exists_maxSBMOptimal_vanishing_input_counterexample`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_15422

/-! ### 1. SBM and Maximum SBM: Attainment, Free-Lunch Avoidance, and Vanishing Inputs -/

section MaxSBMTheory

variable {K m s : ℕ}

/-- The Slacks-Based Measure (SBM / ERGM) objective function
$$\rho(\bm{\theta}, \bm{\phi}) := \frac{\frac{1}{m}\sum_{i=1}^m \theta_i}
{\frac{1}{s}\sum_{r=1}^s \phi_r}.$$ -/
noncomputable def sbmObj (theta : Fin m → ℝ) (phi : Fin s → ℝ) : ℝ :=
  ((∑ i, theta i) / m) / ((∑ r, phi r) / s)

/-- Definitional equality for `sbmObj`. -/
lemma sbmObj_def (theta : Fin m → ℝ) (phi : Fin s → ℝ) :
    sbmObj theta phi = ((∑ i, theta i) / m) / ((∑ r, phi r) / s) :=
  rfl

/-- Nonnegativity of `sbmObj` for nonnegative vectors. -/
lemma sbmObj_nonneg_of_bounds {theta : Fin m → ℝ} {phi : Fin s → ℝ}
    (ht : ∀ i, 0 ≤ theta i) (hp : ∀ r, 0 ≤ phi r) :
    0 ≤ sbmObj theta phi := by
  rw [sbmObj_def]
  exact div_nonneg
    (div_nonneg (Finset.sum_nonneg fun i _ ↦ ht i) (Nat.cast_nonneg m))
    (div_nonneg (Finset.sum_nonneg fun r _ ↦ hp r) (Nat.cast_nonneg s))

/-- Upper bound $\rho(\bm{\theta}, \bm{\phi}) \le 1$ when $\bm{\theta} \le \bm{e}$ and
$\bm{e} \le \bm{\phi}$ with $0 < m$ and $0 < s$. -/
lemma sbmObj_le_one_of_bounds (hm : 0 < m) (hs : 0 < s)
    {theta : Fin m → ℝ} {phi : Fin s → ℝ}
    (ht : ∀ i, theta i ≤ 1) (hp : ∀ r, 1 ≤ phi r) :
    sbmObj theta phi ≤ 1 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hnum : (∑ i, theta i) / m ≤ 1 := by
    rw [div_le_one hm_pos]
    simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ ht i
  have hden : 1 ≤ (∑ r, phi r) / s := by
    rw [one_le_div hs_pos]
    simpa using Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) ↦ hp r
  rw [sbmObj_def]
  exact div_le_one_of_le₀ (hnum.trans hden) (zero_le_one.trans hden)

/-- Strict positivity of `sbmObj` when $\bm{\theta} > \bm{0}$, $\bm{\phi} > \bm{0}$,
$0 < m$, and $0 < s$. -/
lemma sbmObj_pos_of_pos (hm : 0 < m) (hs : 0 < s)
    {theta : Fin m → ℝ} {phi : Fin s → ℝ}
    (ht : ∀ i, 0 < theta i) (hp : ∀ r, 0 < phi r) :
    0 < sbmObj theta phi := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hnum : 0 < (∑ i, theta i) / m :=
    div_pos (Finset.sum_pos (fun i _ ↦ ht i) ⟨⟨0, hm⟩, Finset.mem_univ _⟩) hm_pos
  have hden : 0 < (∑ r, phi r) / s :=
    div_pos (Finset.sum_pos (fun r _ ↦ hp r) ⟨⟨0, hs⟩, Finset.mem_univ _⟩) hs_pos
  rw [sbmObj_def]
  exact div_pos hnum hden

/-- The maximum SBM (max SBM) efficiency measure $\Gamma(\bm{x}, \bm{y})$ relative to
$\partial^s(Q)$:
$$\Gamma(\bm{x}, \bm{y}) := \max \left\{ \rho(\bm{\theta}, \bm{\phi}) \;\middle|\;
\left(\sum_{i=1}^m \theta_i x_i \bm{e}_i, \sum_{r=1}^s \phi_r y_r \bm{e}_r\right)
\in \partial^s(Q),\; \bm{0} \le \bm{\theta} \le \bm{e},\; \bm{e} \le \bm{\phi} \right\}.$$ -/
noncomputable def maxSBM (Q : Set ((Fin m → ℝ) × (Fin s → ℝ)))
    (x : Fin m → ℝ) (y : Fin s → ℝ) : ℝ :=
  sSup {val : ℝ | ∃ theta phi, IsMaxRMFeasible Q x y theta phi ∧ val = sbmObj theta phi}

/-- Definitional equality for `maxSBM`. -/
lemma maxSBM_def (Q : Set ((Fin m → ℝ) × (Fin s → ℝ)))
    (x : Fin m → ℝ) (y : Fin s → ℝ) :
    maxSBM Q x y =
      sSup {val : ℝ | ∃ theta phi, IsMaxRMFeasible Q x y theta phi ∧ val = sbmObj theta phi} :=
  rfl

/-- Optimality of $(\bm{\theta}^*, \bm{\phi}^*)$ in the max SBM DEA model at $(\bm{x}, \bm{y})$
relative to $Q$. -/
def IsMaxSBMOptimal (Q : Set ((Fin m → ℝ) × (Fin s → ℝ)))
    (x : Fin m → ℝ) (y : Fin s → ℝ) (theta : Fin m → ℝ) (phi : Fin s → ℝ) : Prop :=
  IsMaxRMFeasible Q x y theta phi ∧
    ∀ theta' phi', IsMaxRMFeasible Q x y theta' phi' → sbmObj theta' phi' ≤ sbmObj theta phi

/-- Definitional equality for `IsMaxSBMOptimal`. -/
lemma isMaxSBMOptimal_def (Q : Set ((Fin m → ℝ) × (Fin s → ℝ)))
    (x : Fin m → ℝ) (y : Fin s → ℝ) (theta : Fin m → ℝ) (phi : Fin s → ℝ) :
    IsMaxSBMOptimal Q x y theta phi =
      (IsMaxRMFeasible Q x y theta phi ∧
        ∀ theta' phi', IsMaxRMFeasible Q x y theta' phi' →
          sbmObj theta' phi' ≤ sbmObj theta phi) :=
  rfl

/-- Any max-SBM optimal solution evaluates `maxSBM` to `sbmObj theta phi`. -/
lemma IsMaxSBMOptimal.maxSBM_eq {Q : Set ((Fin m → ℝ) × (Fin s → ℝ))}
    {x : Fin m → ℝ} {y : Fin s → ℝ} {theta : Fin m → ℝ} {phi : Fin s → ℝ}
    (hopt : IsMaxSBMOptimal Q x y theta phi) :
    maxSBM Q x y = sbmObj theta phi := by
  rw [maxSBM_def]
  refine IsGreatest.csSup_eq ⟨⟨theta, phi, hopt.1, rfl⟩, ?_⟩
  rintro _ ⟨theta', phi', hfeas, rfl⟩
  exact hopt.2 theta' phi' hfeas

/-- The SBM efficiency measure $\gamma(\bm{x}, \bm{y})$ relative to $Q$:
$$\gamma(\bm{x}, \bm{y}) := \min \left\{ \rho(\bm{\theta}, \bm{\phi}) \;\middle|\;
\left(\sum_{i=1}^m \theta_i x_i \bm{e}_i, \sum_{r=1}^s \phi_r y_r \bm{e}_r\right) \in Q,\;
\bm{0} \le \bm{\theta} \le \bm{e},\; \bm{e} \le \bm{\phi} \right\}.$$ -/
noncomputable def sbmMeasure (Q : Set ((Fin m → ℝ) × (Fin s → ℝ)))
    (x : Fin m → ℝ) (y : Fin s → ℝ) : ℝ :=
  sInf {val : ℝ | ∃ theta phi, IsRMFeasible Q x y theta phi ∧ val = sbmObj theta phi}

/-- Definitional equality for `sbmMeasure`. -/
lemma sbmMeasure_def (Q : Set ((Fin m → ℝ) × (Fin s → ℝ)))
    (x : Fin m → ℝ) (y : Fin s → ℝ) :
    sbmMeasure Q x y =
      sInf {val : ℝ | ∃ theta phi, IsRMFeasible Q x y theta phi ∧ val = sbmObj theta phi} :=
  rfl

/-- Optimality of $(\bm{\theta}^*, \bm{\phi}^*)$ in the SBM DEA model at $(\bm{x}, \bm{y})$
relative to $Q$. -/
def IsSBMOptimal (Q : Set ((Fin m → ℝ) × (Fin s → ℝ)))
    (x : Fin m → ℝ) (y : Fin s → ℝ) (theta : Fin m → ℝ) (phi : Fin s → ℝ) : Prop :=
  IsRMFeasible Q x y theta phi ∧
    ∀ theta' phi', IsRMFeasible Q x y theta' phi' → sbmObj theta phi ≤ sbmObj theta' phi'

/-- Definitional equality for `IsSBMOptimal`. -/
lemma isSBMOptimal_def (Q : Set ((Fin m → ℝ) × (Fin s → ℝ)))
    (x : Fin m → ℝ) (y : Fin s → ℝ) (theta : Fin m → ℝ) (phi : Fin s → ℝ) :
    IsSBMOptimal Q x y theta phi =
      (IsRMFeasible Q x y theta phi ∧
        ∀ theta' phi', IsRMFeasible Q x y theta' phi' →
          sbmObj theta phi ≤ sbmObj theta' phi') :=
  rfl

/-- Any SBM-optimal solution evaluates `sbmMeasure` to `sbmObj theta phi`. -/
lemma IsSBMOptimal.sbmMeasure_eq {Q : Set ((Fin m → ℝ) × (Fin s → ℝ))}
    {x : Fin m → ℝ} {y : Fin s → ℝ} {theta : Fin m → ℝ} {phi : Fin s → ℝ}
    (hopt : IsSBMOptimal Q x y theta phi) :
    sbmMeasure Q x y = sbmObj theta phi := by
  rw [sbmMeasure_def]
  refine IsLeast.csInf_eq ⟨⟨theta, phi, hopt.1, rfl⟩, ?_⟩
  rintro _ ⟨theta', phi', hfeas, rfl⟩
  exact hopt.2 theta' phi' hfeas

/-- Attainment of an optimal solution $(\bm{\theta}^{\#}, \bm{\phi}^{\#})$ of the max SBM DEA model
on $P_{\mathrm{EXFA}}$ for any $(\bm{x}, \bm{y}) \in P_{\mathrm{EXFA}} \cap \mathbb{R}^{m+s}_{++}$
when $0 < K$, $0 < m$, $0 < s$, and $(V^k, U^k) \in \mathbb{R}^{m+s}_{++}$. -/
theorem exists_isMaxSBMOptimal_exfaPPS (hK : 0 < K) (hm : 0 < m) (hs : 0 < s)
    {V : Fin K → Fin m → ℝ} {U : Fin K → Fin s → ℝ} {psi : Fin K → ℝ}
    (hV : ∀ k i, 0 < V k i) (hU : ∀ k r, 0 < U k r)
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hp : (x, y) ∈ exfaPPS V U psi)
    (hx : ∀ i, 0 < x i) (hy : ∀ r, 0 < y r) :
    ∃ theta phi, IsMaxSBMOptimal (exfaPPS V U psi) x y theta phi := by
  let Q := exfaPPS V U psi
  obtain ⟨M, hM⟩ := output_le_of_mem_exfaPPS hK psi hU x
  let S : Set ((Fin m → ℝ) × (Fin s → ℝ)) :=
    {q | IsMaxRMFeasible Q x y q.1 q.2}
  have hphi_bdd : ∀ q ∈ S, ∀ r, q.2 r ≤ max 1 (M / y r) := fun q hq r ↦ by
    have hx_le : (fun i ↦ q.1 i * x i) ≤ x := fun i ↦ mul_le_of_le_one_left (hx i).le (hq.1 i).2
    exact ((le_div_iff₀ (hy r)).mpr (hM _ hq.2.2.1 hx_le r)).trans (le_max_right 1 _)
  have hS_closed : IsClosed S := by
    have heq : S =
        ((⋂ i : Fin m, {q : (Fin m → ℝ) × (Fin s → ℝ) | 0 ≤ q.1 i ∧ q.1 i ≤ 1}) ∩
         (⋂ r : Fin s, {q : (Fin m → ℝ) × (Fin s → ℝ) | 1 ≤ q.2 r})) ∩
        {q : (Fin m → ℝ) × (Fin s → ℝ) |
          (fun i ↦ q.1 i * x i, fun r ↦ q.2 r * y r) ∈ stronglyEfficientFrontier Q} := by
      ext q; simp [S, and_assoc]
    rw [heq]
    refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
    · exact isClosed_iInter fun i ↦
        (isClosed_le continuous_const ((continuous_apply i).comp continuous_fst)).inter
          (isClosed_le ((continuous_apply i).comp continuous_fst) continuous_const)
    · exact isClosed_iInter fun r ↦
        isClosed_le continuous_const ((continuous_apply r).comp continuous_snd)
    · have hmap : Continuous fun q : (Fin m → ℝ) × (Fin s → ℝ) ↦
          (fun i ↦ q.1 i * x i, fun r ↦ q.2 r * y r) :=
        Continuous.prodMk
          (continuous_pi fun i ↦ ((continuous_apply i).comp continuous_fst).mul continuous_const)
          (continuous_pi fun r ↦ ((continuous_apply r).comp continuous_snd).mul continuous_const)
      exact (isClosed_stronglyEfficientFrontier_exfaPPS hK hs hV hU).preimage hmap
  have hS_compact : IsCompact S := by
    let R : ℝ := Finset.univ.sup' ⟨⟨0, hs⟩, Finset.mem_univ _⟩ fun r : Fin s ↦ max 1 (M / y r)
    have hR1 : 1 ≤ R :=
      (le_max_left 1 (M / y ⟨0, hs⟩)).trans
        (Finset.le_sup' (fun r : Fin s ↦ max 1 (M / y r)) (Finset.mem_univ ⟨0, hs⟩))
    refine (isCompact_closedBall (0 : (Fin m → ℝ) × (Fin s → ℝ)) R).of_isClosed_subset
      hS_closed fun q hq ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    refine max_le ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg (zero_le_one.trans hR1)]
      intro i
      rw [Real.norm_of_nonneg (hq.1 i).1]
      exact (hq.1 i).2.trans hR1
    · rw [pi_norm_le_iff_of_nonneg (zero_le_one.trans hR1)]
      intro r
      rw [Real.norm_of_nonneg (zero_le_one.trans (hq.2.1 r))]
      exact (hphi_bdd q hq r).trans
        (Finset.le_sup' (fun r' : Fin s ↦ max 1 (M / y r')) (Finset.mem_univ r))
  obtain ⟨thetaRM, phiRM, hoptRM, _⟩ :=
    exists_isMaxRMOptimal_and_eq_weakMaxRM hK hm hs hV hU hp hx hy
  have hS_ne : S.Nonempty := ⟨(thetaRM, phiRM), hoptRM.1⟩
  have hcont : ContinuousOn (fun q : (Fin m → ℝ) × (Fin s → ℝ) ↦ sbmObj q.1 q.2) S := by
    refine ContinuousOn.div ?_ ?_ fun q hq ↦ ?_
    · exact Continuous.continuousOn
        ((continuous_finsetSum _ fun i _ ↦
          (continuous_apply i).comp continuous_fst).div_const _)
    · exact Continuous.continuousOn
        ((continuous_finsetSum _ fun r _ ↦
          (continuous_apply r).comp continuous_snd).div_const _)
    · have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
      have hsum_pos : 0 < ∑ r, q.2 r :=
        Finset.sum_pos (fun r _ ↦ lt_of_lt_of_le zero_lt_one (hq.2.1 r))
          ⟨⟨0, hs⟩, Finset.mem_univ _⟩
      exact (div_pos hsum_pos hs_pos).ne'
  obtain ⟨⟨thetaStar, phiStar⟩, hmemStar, hmaxStar⟩ := hS_compact.exists_isMaxOn hS_ne hcont
  exact ⟨thetaStar, phiStar, hmemStar, fun t p hf ↦ isMaxOn_iff.mp hmaxStar (t, p) hf⟩

/-- Range $0 < \Gamma(\bm{x}, \bm{y}) \le 1$ of `maxSBM` on
$P_{\mathrm{EXFA}} \cap \mathbb{R}^{m+s}_{++}$ when $0 < K$, $0 < m$, $0 < s$, and
$(V^k, U^k) \in \mathbb{R}^{m+s}_{++}$. -/
theorem maxSBM_pos_and_le_one (hK : 0 < K) (hm : 0 < m) (hs : 0 < s)
    {V : Fin K → Fin m → ℝ} {U : Fin K → Fin s → ℝ} {psi : Fin K → ℝ}
    (hV : ∀ k i, 0 < V k i) (hU : ∀ k r, 0 < U k r)
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hp : (x, y) ∈ exfaPPS V U psi)
    (hx : ∀ i, 0 < x i) (hy : ∀ r, 0 < y r) :
    0 < maxSBM (exfaPPS V U psi) x y ∧ maxSBM (exfaPPS V U psi) x y ≤ 1 := by
  obtain ⟨thetaStar, phiStar, hopt⟩ :=
    exists_isMaxSBMOptimal_exfaPPS hK hm hs hV hU hp hx hy
  obtain ⟨thetaRM, phiRM, hoptRM, _⟩ :=
    exists_isMaxRMOptimal_and_eq_weakMaxRM hK hm hs hV hU hp hx hy
  have hRM_prop := maxRMOptimal_closest_target_and_not_freeLunch hK hm hs hV hU hp hx hy hoptRM
  have hRM_pos : 0 < sbmObj thetaRM phiRM :=
    sbmObj_pos_of_pos hm hs (fun i ↦ (hRM_prop.2.1 i).1)
      fun r ↦ lt_of_lt_of_le zero_lt_one (hoptRM.1.2.1 r)
  rw [hopt.maxSBM_eq]
  exact ⟨lt_of_lt_of_le hRM_pos (hopt.2 thetaRM phiRM hoptRM.1),
    sbmObj_le_one_of_bounds hm hs (fun i ↦ (hopt.1.1 i).2) hopt.1.2.1⟩

/-- Range $0 \le \gamma(\bm{x}, \bm{y}) \le 1$ of `sbmMeasure` for any $(x, y) \in Q$ when
$0 < m$ and $0 < s$. -/
theorem sbmMeasure_nonneg_and_le_one (hm : 0 < m) (hs : 0 < s)
    {Q : Set ((Fin m → ℝ) × (Fin s → ℝ))} {x : Fin m → ℝ} {y : Fin s → ℝ} (hp : (x, y) ∈ Q) :
    0 ≤ sbmMeasure Q x y ∧ sbmMeasure Q x y ≤ 1 := by
  have h1 : IsRMFeasible Q x y (fun _ ↦ 1) (fun _ ↦ 1) := isRMFeasible_one hp
  have hb : BddBelow {val : ℝ | ∃ t p, IsRMFeasible Q x y t p ∧ val = sbmObj t p} := by
    refine ⟨0, ?_⟩
    rintro _ ⟨t, p, hf, rfl⟩
    exact sbmObj_nonneg_of_bounds (fun i ↦ (hf.1 i).1) fun r ↦ zero_le_one.trans (hf.2.1 r)
  rw [sbmMeasure_def]
  refine ⟨le_csInf ⟨_, _, _, h1, rfl⟩ ?_,
    (csInf_le hb ⟨_, _, h1, rfl⟩).trans
      (sbmObj_le_one_of_bounds hm hs (fun _ ↦ le_rfl) fun _ ↦ le_rfl)⟩
  rintro _ ⟨t, p, hf, rfl⟩
  exact sbmObj_nonneg_of_bounds (fun i ↦ (hf.1 i).1) fun r ↦ zero_le_one.trans (hf.2.1 r)

/-- **No free-lunch projection property of max SBM**:
for any $(\bm{x}, \bm{y}) \in P_{\mathrm{EXFA}} \cap \mathbb{R}^{m+s}_{++}$ and any optimal
solution $(\bm{\theta}^*, \bm{\phi}^*)$ of the max SBM DEA model at $(\bm{x}, \bm{y})$, we have
$\sum_{i=1}^m \theta^*_i x_i \bm{e}_i \ne \bm{0}$ and the projection point
$\left(\sum_{i=1}^m \theta^*_i x_i \bm{e}_i, \sum_{r=1}^s \phi^*_r y_r \bm{e}_r\right)$ is not
a free-lunch vector in $P_{\mathrm{EXFA}}$. -/
theorem maxSBMOptimal_not_freeLunch
    (hK : 0 < K) (hm : 0 < m) (hs : 0 < s)
    {V : Fin K → Fin m → ℝ} {U : Fin K → Fin s → ℝ} {psi : Fin K → ℝ}
    (hV : ∀ k i, 0 < V k i) (hU : ∀ k r, 0 < U k r)
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hp : (x, y) ∈ exfaPPS V U psi)
    (hx : ∀ i, 0 < x i) (hy : ∀ r, 0 < y r)
    {thetaStar : Fin m → ℝ} {phiStar : Fin s → ℝ}
    (hopt : IsMaxSBMOptimal (exfaPPS V U psi) x y thetaStar phiStar) :
    let Q := exfaPPS V U psi
    let proj : (Fin m → ℝ) × (Fin s → ℝ) := (fun i ↦ thetaStar i * x i, fun r ↦ phiStar r * y r)
    proj.1 ≠ 0 ∧ ¬ IsFreeLunchPair Q proj := by
  intro Q proj
  obtain ⟨thetaRM, phiRM, hoptRM, _⟩ :=
    exists_isMaxRMOptimal_and_eq_weakMaxRM hK hm hs hV hU hp hx hy
  have hRM_prop := maxRMOptimal_closest_target_and_not_freeLunch hK hm hs hV hU hp hx hy hoptRM
  have hRM_pos : 0 < sbmObj thetaRM phiRM :=
    sbmObj_pos_of_pos hm hs (fun i ↦ (hRM_prop.2.1 i).1)
      fun r ↦ lt_of_lt_of_le zero_lt_one (hoptRM.1.2.1 r)
  have hSBM_pos : 0 < sbmObj thetaStar phiStar :=
    lt_of_lt_of_le hRM_pos (hopt.2 thetaRM phiRM hoptRM.1)
  have hne0 : proj.1 ≠ 0 := by
    intro hzero
    have htheta0 : ∀ i, thetaStar i = 0 := fun i ↦ by
      have hi : thetaStar i * x i = 0 := congrFun hzero i
      exact (mul_eq_zero.mp hi).resolve_right (hx i).ne'
    have hobj0 : sbmObj thetaStar phiStar = 0 := by
      simp [sbmObj, htheta0]
    linarith
  exact ⟨hne0, fun ⟨_, hzero, _, _⟩ ↦ hne0 hzero⟩

/-- **Non-monotonicity of max SBM under a vanishing input**:
if $(\bm{x}, \bm{y}) \in P_{\mathrm{EXFA}} \cap \mathbb{R}^{m+s}_{++}$ and
$(\bm{\theta}^*, \bm{\phi}^*)$ is an optimal solution of the max SBM DEA model at $(\bm{x}, \bm{y})$
with $\theta^*_i = 0$ for some $i \in \{1, \dots, m\}$, then for every $\tau > 0$,
$(\bm{x} + \tau \bm{e}_i, \bm{y}) \in P_{\mathrm{EXFA}} \cap \mathbb{R}^{m+s}_{++}$ and
$$\Gamma(\bm{x}, \bm{y}) \le \Gamma(\bm{x} + \tau \bm{e}_i, \bm{y}).$$ -/
theorem maxSBM_le_of_vanishing_input (hm : 0 < m) (hs : 0 < s)
    {V : Fin K → Fin m → ℝ} {U : Fin K → Fin s → ℝ} {psi : Fin K → ℝ}
    (hV : ∀ k j, 0 < V k j)
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hp : (x, y) ∈ exfaPPS V U psi)
    (hx : ∀ j, 0 < x j)
    {thetaStar : Fin m → ℝ} {phiStar : Fin s → ℝ}
    (hopt : IsMaxSBMOptimal (exfaPPS V U psi) x y thetaStar phiStar)
    (i : Fin m) (hi0 : thetaStar i = 0) {tau : ℝ} (htau : 0 < tau) :
    let Q := exfaPPS V U psi
    let x' : Fin m → ℝ := x + tau • Pi.single i 1
    (x', y) ∈ Q ∧ (∀ j, 0 < x' j) ∧ maxSBM Q x y ≤ maxSBM Q x' y := by
  intro Q x'
  have hx_le : x ≤ x' := fun j ↦ by
    dsimp only [x']
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    by_cases hj : j = i
    · subst hj; simp [htau.le]
    · simp [hj]
  have hp' : (x', y) ∈ Q := by
    rw [mem_exfaPPS_iff] at hp ⊢
    refine ⟨fun j ↦ (hp.1 j).trans (hx_le j), hp.2.1, fun k ↦ ?_⟩
    have hdot : V k ⬝ᵥ x ≤ V k ⬝ᵥ x' :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hx_le j) (hV k j).le
    linarith [hp.2.2 k]
  have hx' : ∀ j, 0 < x' j := fun j ↦ lt_of_lt_of_le (hx j) (hx_le j)
  have hproj_eq :
      (fun p ↦ thetaStar p * x' p, fun r ↦ phiStar r * y r) =
      (fun p ↦ thetaStar p * x p, fun r ↦ phiStar r * y r) := by
    refine Prod.ext (funext fun p ↦ ?_) rfl
    dsimp only [x']
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    by_cases hp_eq : p = i
    · subst hp_eq; simp [hi0]
    · simp [hp_eq]
  have hfeas' : IsMaxRMFeasible Q x' y thetaStar phiStar :=
    ⟨hopt.1.1, hopt.1.2.1, hproj_eq ▸ hopt.1.2.2⟩
  refine ⟨hp', hx', ?_⟩
  rw [hopt.maxSBM_eq, maxSBM_def]
  refine le_csSup ⟨1, ?_⟩ ⟨thetaStar, phiStar, hfeas', rfl⟩
  rintro _ ⟨t, p, hf, rfl⟩
  exact sbmObj_le_one_of_bounds hm hs (fun j ↦ (hf.1 j).2) hf.2.1

end MaxSBMTheory

/-! ### 2. Vanishing-Input Non-Monotonicity Counterexample on an FDEF Technology -/

section VanishingInputCounterexample

/-- Constant 1-tuple vector. -/
def vec1 {α : Type*} (a : α) : Fin 1 → α
  | _ => a

@[simp]
private lemma vec1_apply {α : Type*} (a : α) (i : Fin 1) : vec1 a i = a := rfl

/-- Explicit 2-tuple vector. -/
def vec2 {α : Type*} (a b : α) : Fin 2 → α
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b

@[simp]
private lemma vec2_zero {α : Type*} (a b : α) : vec2 a b 0 = a := rfl

@[simp]
private lemma vec2_one {α : Type*} (a b : α) : vec2 a b 1 = b := rfl

/-- Explicit 3-tuple vector. -/
def vec3 {α : Type*} (a b c : α) : Fin 3 → α
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c

@[simp]
private lemma vec3_zero {α : Type*} (a b c : α) : vec3 a b c 0 = a := rfl

@[simp]
private lemma vec3_one {α : Type*} (a b c : α) : vec3 a b c 1 = b := rfl

@[simp]
private lemma vec3_two {α : Type*} (a b c : α) : vec3 a b c 2 = c := rfl

/-- Explicit 4-tuple vector. -/
def vec4 (a b c d : ℝ) : Fin 4 → ℝ
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c
  | ⟨3, _⟩ => d

/-- **Non-vacuity and strict-monotonicity counterexample for vanishing-input max SBM**:
for the 3-DMU, 2-input, 1-output VRS technology $P_0$ generated by
$A_0 = (1, 1; 5)$, $B_0 = (2, 1; 8)$, $C_0 = (1, 2; 6)$, which has the unique FDEF
$F_0 = P_0 \cap \{ -3x_1 - x_2 + y_1 = 1 \}$ and extended facet technology
$Q_0 = \{ (x_1, x_2, y_1) \in \mathbb{R}^3_+ \mid -3x_1 - x_2 + y_1 \le 1 \}$,
comparing $D_0 = (1, 1; 1) \in P_0 \subseteq Q_0$ and $E_0 = (2, 1; 1) \in P_0 \subseteq Q_0$
shows:
- $D_0$ strictly dominates $E_0$,
- $(\bm{\theta}^*, \bm{\phi}^*) = ((0, 1), 2)$ is optimal for max SBM at $D_0$ with vanishing
  first input $\theta^*_1 = 0$,
- $\Gamma(D_0) = 1/4 = \Gamma(E_0)$, violating strong monotonicity of $\Gamma$, while
  $G(E_0) = 17/24 < 11/15 = G(D_0)$ for max RM. -/
theorem exists_maxSBMOptimal_vanishing_input_counterexample :
    ∃ (X₀ : Fin 3 → Fin 2 → ℝ) (Y₀ : Fin 3 → Fin 1 → ℝ)
      (V₀ : Fin 1 → Fin 2 → ℝ) (U₀ : Fin 1 → Fin 1 → ℝ) (psi₀ : Fin 1 → ℝ)
      (xD xE : Fin 2 → ℝ) (yD yE : Fin 1 → ℝ)
      (thetaStar : Fin 2 → ℝ) (phiStar : Fin 1 → ℝ),
      (∀ k i, 0 < V₀ k i) ∧ (∀ k r, 0 < U₀ k r) ∧
      IsFDEF (vrsPPS X₀ Y₀)
        {p ∈ vrsPPS X₀ Y₀ | -(V₀ 0 ⬝ᵥ p.1) + U₀ 0 ⬝ᵥ p.2 - psi₀ 0 = 0} ∧
      (xD, yD) ∈ vrsPPS X₀ Y₀ ∧ (xE, yE) ∈ vrsPPS X₀ Y₀ ∧
      (∀ i, 0 < xD i) ∧ (∀ r, 0 < yD r) ∧
      (∀ i, 0 < xE i) ∧ (∀ r, 0 < yE r) ∧
      xD ≤ xE ∧ yE ≤ yD ∧ (xD, yD) ≠ (xE, yE) ∧
      IsMaxSBMOptimal (exfaPPS V₀ U₀ psi₀) xD yD thetaStar phiStar ∧
      thetaStar 0 = 0 ∧
      maxSBM (exfaPPS V₀ U₀ psi₀) xD yD = 1 / 4 ∧
      maxSBM (exfaPPS V₀ U₀ psi₀) xE yE = 1 / 4 ∧
      maxRM (exfaPPS V₀ U₀ psi₀) xE yE < maxRM (exfaPPS V₀ U₀ psi₀) xD yD := by
  let X₀ : Fin 3 → Fin 2 → ℝ := vec3 (vec2 1 1) (vec2 2 1) (vec2 1 2)
  let Y₀ : Fin 3 → Fin 1 → ℝ := vec3 (vec1 5) (vec1 8) (vec1 6)
  let V₀ : Fin 1 → Fin 2 → ℝ := fun _ ↦ vec2 3 1
  let U₀ : Fin 1 → Fin 1 → ℝ := fun _ ↦ vec1 1
  let psi₀ : Fin 1 → ℝ := vec1 1
  let xD : Fin 2 → ℝ := vec2 1 1
  let xE : Fin 2 → ℝ := vec2 2 1
  let yD : Fin 1 → ℝ := vec1 1
  let yE : Fin 1 → ℝ := vec1 1
  let thetaStar : Fin 2 → ℝ := vec2 0 1
  let phiStar : Fin 1 → ℝ := vec1 2
  let P₀ := vrsPPS X₀ Y₀
  let Q₀ := exfaPPS V₀ U₀ psi₀
  let F₀ := {p ∈ P₀ | -(V₀ 0 ⬝ᵥ p.1) + U₀ 0 ⬝ᵥ p.2 - psi₀ 0 = 0}
  have hX₀0 : ∀ j i, 0 ≤ X₀ j i := fun j i ↦ by fin_cases j <;> fin_cases i <;> norm_num [X₀]
  have hY₀0 : ∀ j r, 0 ≤ Y₀ j r := fun j r ↦ by fin_cases j <;> (fin_cases r; norm_num [Y₀])
  have hV₀ : ∀ k i, 0 < V₀ k i := fun k i ↦ by fin_cases k; fin_cases i <;> norm_num [V₀]
  have hU₀ : ∀ k r, 0 < U₀ k r := fun k r ↦ by fin_cases k; fin_cases r; norm_num [U₀]
  have hSupp : ∀ p ∈ P₀, -(V₀ 0 ⬝ᵥ p.1) + U₀ 0 ⬝ᵥ p.2 - psi₀ 0 ≤ 0 := by
    rintro ⟨px, py⟩ ⟨_, _, lam, hlam0, hlam1, hx, hy⟩
    simp only [V₀, U₀, psi₀, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one,
      vec2_zero, vec2_one, vec1_apply]
    rw [Fin.sum_univ_three] at hlam1
    have hx0 := hx 0; have hx1 := hx 1; have hy0 := hy 0
    rw [Fin.sum_univ_three] at hx0 hx1 hy0
    dsimp [X₀, Y₀] at hx0 hx1 hy0
    linarith
  have hFeff : F₀ ⊆ stronglyEfficientFrontier P₀ := by
    rintro ⟨px, py⟩ ⟨hpP, hpeq⟩
    refine ⟨hpP, fun ⟨qx, qy⟩ hne hqx hqy hqP ↦ ?_⟩
    have hq_supp := hSupp (qx, qy) hqP
    simp only [V₀, U₀, psi₀, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one,
      vec2_zero, vec2_one, vec1_apply] at hpeq hq_supp
    have hx0 : qx 0 ≤ px 0 := hqx 0
    have hx1 : qx 1 ≤ px 1 := hqx 1
    have hy0 : py 0 ≤ qy 0 := hqy 0
    have eqx0 : qx 0 = px 0 := by linarith
    have eqx1 : qx 1 = px 1 := by linarith
    have eqy0 : qy 0 = py 0 := by linarith
    exact hne (Prod.ext (funext fun i ↦ by fin_cases i <;> assumption)
      (funext fun r ↦ by fin_cases r; assumption))
  have hp₀F : (X₀ 0, Y₀ 0) ∈ F₀ := by
    refine ⟨mem_vrsPPS_self hX₀0 hY₀0 0, ?_⟩
    simp [V₀, U₀, psi₀, X₀, Y₀, dotProduct]; norm_num
  have hp₁F : (X₀ 1, Y₀ 1) ∈ F₀ := by
    refine ⟨mem_vrsPPS_self hX₀0 hY₀0 1, ?_⟩
    simp [V₀, U₀, psi₀, X₀, Y₀, dotProduct]; norm_num
  have hp₂F : (X₀ 2, Y₀ 2) ∈ F₀ := by
    refine ⟨mem_vrsPPS_self hX₀0 hY₀0 2, ?_⟩
    simp [V₀, U₀, psi₀, X₀, Y₀, dotProduct]; norm_num
  have hFDEF : IsFDEF P₀ F₀ := by
    refine ⟨⟨⟨fun _ h ↦ h.1, V₀ 0, U₀ 0, psi₀ 0,
      fun i ↦ (hV₀ 0 i).le, fun r ↦ (hU₀ 0 r).le, hSupp, rfl⟩, hFeff⟩,
      ⟨(X₀ 0, Y₀ 0), hp₀F⟩, by omega, ?_⟩
    let ell : ((Fin 2 → ℝ) × (Fin 1 → ℝ)) →ₗ[ℝ] ℝ :=
      { toFun := fun z ↦ -(V₀ 0 ⬝ᵥ z.1) + U₀ 0 ⬝ᵥ z.2
        map_add' := fun a b ↦ by simp [dotProduct]; ring
        map_smul' := fun c a ↦ by simp [dotProduct]; ring }
    have hle_ker : vectorSpan ℝ F₀ ≤ LinearMap.ker ell := by
      rw [vectorSpan_eq_span_vsub_set_right ℝ hp₀F, Submodule.span_le]
      rintro _ ⟨p, hpF, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      have h1 : -(V₀ 0 ⬝ᵥ p.1) + U₀ 0 ⬝ᵥ p.2 = psi₀ 0 := sub_eq_zero.mp hpF.2
      have h0 : -(V₀ 0 ⬝ᵥ (X₀ 0)) + U₀ 0 ⬝ᵥ (Y₀ 0) = psi₀ 0 := sub_eq_zero.mp hp₀F.2
      simp only [vsub_eq_sub, ell, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_sub, Prod.snd_sub,
        dotProduct_sub]
      linarith
    have hsurj : Function.Surjective ell := fun r ↦
      ⟨(0, vec1 r), by simp [ell, U₀, dotProduct]⟩
    have hker_dim : Module.finrank ℝ (LinearMap.ker ell) = 2 := by
      have hrank := LinearMap.finrank_range_add_finrank_ker ell
      have hrange : LinearMap.range ell = ⊤ := LinearMap.range_eq_top.mpr hsurj
      have hprod : Module.finrank ℝ ((Fin 2 → ℝ) × (Fin 1 → ℝ)) = 3 := by
        simp [Module.finrank_prod]
      rw [hrange, finrank_top, Module.finrank_self, hprod] at hrank
      omega
    have hupper : Module.finrank ℝ (vectorSpan ℝ F₀) ≤ 2 :=
      (Submodule.finrank_mono hle_ker).trans_eq hker_dim
    let w₁ : (Fin 2 → ℝ) × (Fin 1 → ℝ) := (X₀ 1, Y₀ 1) - (X₀ 0, Y₀ 0)
    let w₂ : (Fin 2 → ℝ) × (Fin 1 → ℝ) := (X₀ 2, Y₀ 2) - (X₀ 0, Y₀ 0)
    have hw₁ : w₁ ∈ vectorSpan ℝ F₀ := vsub_mem_vectorSpan ℝ hp₁F hp₀F
    have hw₂ : w₂ ∈ vectorSpan ℝ F₀ := vsub_mem_vectorSpan ℝ hp₂F hp₀F
    have hli : LinearIndependent ℝ ![w₁, w₂] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have h0 := congrArg (fun z : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ z.1 0) hc
      have h1 := congrArg (fun z : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ z.1 1) hc
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Prod.fst_add, Pi.add_apply, Prod.fst_zero, Pi.zero_apply] at h0 h1
      change c 0 * (X₀ 1 0 - X₀ 0 0) + c 1 * (X₀ 2 0 - X₀ 0 0) = 0 at h0
      change c 0 * (X₀ 1 1 - X₀ 0 1) + c 1 * (X₀ 2 1 - X₀ 0 1) = 0 at h1
      dsimp [X₀] at h0 h1
      have hc0 : c 0 = 0 := by linarith
      have hc1 : c 1 = 0 := by linarith
      intro idx
      fin_cases idx <;> assumption
    have hspan_le : Submodule.span ℝ (Set.range ![w₁, w₂]) ≤ vectorSpan ℝ F₀ := by
      rw [Submodule.span_le]
      rintro z ⟨idx, rfl⟩
      fin_cases idx
      · exact hw₁
      · exact hw₂
    have hlower : 2 ≤ Module.finrank ℝ (vectorSpan ℝ F₀) := by
      have h1 : Module.finrank ℝ (Submodule.span ℝ (Set.range ![w₁, w₂])) = 2 := by
        rw [finrank_span_eq_card hli, Fintype.card_fin]
      linarith [Submodule.finrank_mono hspan_le]
    omega
  have hDP₀ : (xD, yD) ∈ P₀ := by
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [xD], fun r ↦ by fin_cases r; norm_num [yD],
      vec3 1 0 0, fun j ↦ by fin_cases j <;> norm_num, by simp [Fin.sum_univ_three],
      fun i ↦ ?_, fun r ↦ ?_⟩
    · fin_cases i <;> simp [Fin.sum_univ_three, X₀, xD]
    · fin_cases r; norm_num [Fin.sum_univ_three, Y₀, yD]
  have hEP₀ : (xE, yE) ∈ P₀ := by
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [xE], fun r ↦ by fin_cases r; norm_num [yE],
      vec3 0 1 0, fun j ↦ by fin_cases j <;> norm_num, by simp [Fin.sum_univ_three],
      fun i ↦ ?_, fun r ↦ ?_⟩
    · fin_cases i <;> simp [Fin.sum_univ_three, X₀, xE]
    · fin_cases r; norm_num [Fin.sum_univ_three, Y₀, yE]
  have hstrongQ₀ : ∀ p : (Fin 2 → ℝ) × (Fin 1 → ℝ),
      p ∈ stronglyEfficientFrontier Q₀ ↔
        0 ≤ p.1 0 ∧ 0 ≤ p.1 1 ∧ 0 ≤ p.2 0 ∧ -(3 * p.1 0 + p.1 1) + p.2 0 = 1 := by
    intro ⟨px, py⟩
    rw [mem_stronglyEfficientFrontier_exfaPPS_iff (by norm_num) (by norm_num) hV₀ hU₀,
      mem_exfaPPS_iff, Fin.exists_fin_one]
    simp only [V₀, U₀, psi₀, dotProduct, Fin.forall_fin_two, Fin.forall_fin_one,
      Fin.sum_univ_two, Fin.sum_univ_one, vec2_zero, vec2_one, vec1_apply]
    constructor
    · rintro ⟨⟨⟨hx0, hx1⟩, hy0, _⟩, heq⟩
      exact ⟨hx0, hx1, hy0, by linarith⟩
    · rintro ⟨hx0, hx1, hy0, heq⟩
      exact ⟨⟨⟨hx0, hx1⟩, hy0, by linarith⟩, by linarith⟩
  have hoptD : IsMaxSBMOptimal Q₀ xD yD thetaStar phiStar := by
    refine ⟨⟨fun i ↦ by fin_cases i <;> norm_num [thetaStar],
      fun r ↦ by fin_cases r; norm_num [phiStar], (hstrongQ₀ _).mpr ?_⟩, ?_⟩
    · norm_num [thetaStar, phiStar, xD, yD]
    · rintro t p ⟨ht, _, hmem⟩
      rw [hstrongQ₀] at hmem
      dsimp only at hmem
      have ht0 : 0 ≤ t 0 := (ht 0).1
      have ht1_le : t 1 ≤ 1 := (ht 1).2
      have hxD0 : xD 0 = 1 := rfl
      have hxD1 : xD 1 = 1 := rfl
      have hyD0 : yD 0 = 1 := rfl
      rw [hxD0, hxD1, hyD0, mul_one, mul_one, mul_one] at hmem
      have hp0_eq : p 0 = 1 + 3 * t 0 + t 1 := by linarith
      have hp0_pos : 0 < p 0 := by linarith
      have hstar : sbmObj thetaStar phiStar = 1 / 4 := by
        simp [sbmObj, thetaStar, phiStar]
        norm_num
      rw [hstar, sbmObj_def, Fin.sum_univ_two, Fin.sum_univ_one]
      norm_num
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
  have hmaxD : maxSBM Q₀ xD yD = 1 / 4 := by
    rw [hoptD.maxSBM_eq]
    simp [sbmObj, thetaStar, phiStar]
    norm_num
  have hoptE : IsMaxSBMOptimal Q₀ xE yE thetaStar phiStar := by
    refine ⟨⟨fun i ↦ by fin_cases i <;> norm_num [thetaStar],
      fun r ↦ by fin_cases r; norm_num [phiStar], (hstrongQ₀ _).mpr ?_⟩, ?_⟩
    · norm_num [thetaStar, phiStar, xE, yE]
    · rintro t p ⟨ht, _, hmem⟩
      rw [hstrongQ₀] at hmem
      dsimp only at hmem
      have ht0 : 0 ≤ t 0 := (ht 0).1
      have ht1_le : t 1 ≤ 1 := (ht 1).2
      have hxE0 : xE 0 = 2 := rfl
      have hxE1 : xE 1 = 1 := rfl
      have hyE0 : yE 0 = 1 := rfl
      rw [hxE0, hxE1, hyE0, mul_one, mul_one] at hmem
      have hp0_eq : p 0 = 1 + 6 * t 0 + t 1 := by linarith
      have hp0_pos : 0 < p 0 := by linarith
      have hstar : sbmObj thetaStar phiStar = 1 / 4 := by
        simp [sbmObj, thetaStar, phiStar]
        norm_num
      rw [hstar, sbmObj_def, Fin.sum_univ_two, Fin.sum_univ_one]
      norm_num
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
  have hmaxE : maxSBM Q₀ xE yE = 1 / 4 := by
    rw [hoptE.maxSBM_eq]
    simp [sbmObj, thetaStar, phiStar]
    norm_num
  have hrmD_ge : 11 / 15 ≤ maxRM Q₀ xD yD := by
    have hfeas : IsMaxRMFeasible Q₀ xD yD (vec2 1 1) (vec1 5) :=
      ⟨fun i ↦ by fin_cases i <;> norm_num, fun r ↦ by fin_cases r; norm_num,
        (hstrongQ₀ _).mpr (by norm_num [xD, yD])⟩
    have hval : russellObj (vec2 1 1) (vec1 5) = 11 / 15 := by
      simp only [russellObj_def, Fin.sum_univ_two, Fin.sum_univ_one, vec2_zero, vec2_one,
        vec1_apply]
      norm_num
    rw [← hval, maxRM_def]
    refine le_csSup ⟨1, ?_⟩ ⟨vec2 1 1, vec1 5, hfeas, rfl⟩
    rintro _ ⟨t, p, hf, rfl⟩
    exact russellObj_le_one_of_bounds (fun i ↦ (hf.1 i).2) hf.2.1
  have hrmE_le : maxRM Q₀ xE yE ≤ 17 / 24 := by
    rw [maxRM_def]
    refine csSup_le ⟨_, ⟨vec2 1 1, vec1 8,
      ⟨fun i ↦ by fin_cases i <;> norm_num, fun r ↦ by fin_cases r; norm_num,
        (hstrongQ₀ _).mpr (by norm_num [xE, yE])⟩, rfl⟩⟩ ?_
    rintro _ ⟨t, p, ⟨ht, _, hmem⟩, rfl⟩
    rw [hstrongQ₀] at hmem
    dsimp only at hmem
    have ht0_0 : 0 ≤ t 0 := (ht 0).1
    have ht0_1 : t 0 ≤ 1 := (ht 0).2
    have ht1_0 : 0 ≤ t 1 := (ht 1).1
    have ht1_1 : t 1 ≤ 1 := (ht 1).2
    have hxE0 : xE 0 = 2 := rfl
    have hxE1 : xE 1 = 1 := rfl
    have hyE0 : yE 0 = 1 := rfl
    rw [hxE0, hxE1, hyE0, mul_one, mul_one] at hmem
    have hp0_eq : p 0 = 1 + 6 * t 0 + t 1 := by linarith
    have hp0_ge : 1 ≤ p 0 := by linarith
    have hp0_le : p 0 ≤ 8 := by linarith
    have hp0_pos : 0 < p 0 := by linarith
    have hinv_le : (p 0)⁻¹ ≤ (9 - p 0) / 8 := by
      rw [inv_eq_one_div, div_le_div_iff₀ hp0_pos (by norm_num)]
      nlinarith
    rw [russellObj_def, Fin.sum_univ_two, Fin.sum_univ_one]
    norm_num
    linarith
  have hneDE : (xD, yD) ≠ (xE, yE) := by
    intro heq
    have h := congrArg (fun z : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ z.1 0) heq
    norm_num [xD, xE] at h
  exact ⟨X₀, Y₀, V₀, U₀, psi₀, xD, xE, yD, yE, thetaStar, phiStar,
    hV₀, hU₀, hFDEF, hDP₀, hEP₀,
    fun i ↦ by fin_cases i <;> norm_num [xD], fun r ↦ by fin_cases r; norm_num [yD],
    fun i ↦ by fin_cases i <;> norm_num [xE], fun r ↦ by fin_cases r; norm_num [yE],
    fun i ↦ by fin_cases i <;> norm_num [xD, xE], fun r ↦ by fin_cases r; norm_num [yD, yE],
    hneDE, hoptD, rfl, hmaxD, hmaxE, by linarith⟩

end VanishingInputCounterexample

end Papers.arxiv_2312_15422
