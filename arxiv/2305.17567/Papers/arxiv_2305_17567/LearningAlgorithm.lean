module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengzi Amy Guo, Donghao Ying, Javad Lavaei,
   Zuo-Jun Max Shen, "No-Regret Learning in Dynamic Competition with Reference Effects Under
   Logit Demand", arXiv:2305.17567 (v1), https://arxiv.org/abs/2305.17567v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2305_17567/README.md.
-/

public import Papers.arxiv_2305_17567.StationaryNE
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Online Projected Gradient Ascent (OPGA) and Reference-Price Tracking

This module formalizes the Online Projected Gradient Ascent algorithm from
Section 3 of Guo, Ying, Lavaei, and Shen (`arXiv:2305.17567v1`, `sec/3_learning.tex`), the
gradient bounds and Lipschitz properties of Appendix E, the
asymptotic tracking of reference prices to posted prices, and the four-player online game and
dynamical-system
formulations of Appendix A (`appendix/appendix_A.tex`).

## Main declarations

- `Papers.arxiv_2305_17567.DuopolyMarket.opgaNextPrice`,
  `DuopolyMarket.opgaTrajectory`: Online Projected Gradient Ascent.
- `Papers.arxiv_2305_17567.DuopolyMarket.hasDerivAt_scaledGrad_self`,
  `DuopolyMarket.hasDerivAt_scaledGrad_other`,
  `DuopolyMarket.hasDerivAt_scaledGrad_ref_self`,
  `DuopolyMarket.hasDerivAt_scaledGrad_ref_other`,
  `DuopolyMarket.hasGradientAt_ref_scaledGrad`,
  `DuopolyMarket.norm_grad_ref_scaledGrad_le`,
  `DuopolyMarket.abs_scaledGrad_sub_scaledGrad_ref_le`: partial derivatives of `scaledGrad`,
  Euclidean gradient norm bound `‖gradient (m.scaledGrad i p) r‖ ≤ m.lrConst`, and the Lipschitz
  bound `|G_i(p, r_1) - G_i(p, r_2)| ≤ l_r ‖r_1 - r_2‖`.
- `Papers.arxiv_2305_17567.DuopolyMarket.tendsto_refPrice_sub_price_zero`:
  reference-price tracking `r^t - p^t → 0` as `eta^t → 0`.
- `Papers.arxiv_2305_17567.DuopolyMarket.virtualRevenue`,
  `DuopolyMarket.IsFourPlayerNE`,
  `DuopolyMarket.isFourPlayerNE_iff_isStationaryNE`,
  `DuopolyMarket.opgaDynSystem`,
  `DuopolyMarket.isFixedPoint_opgaDynSystem_iff_isStationaryNE`: Appendix A four-player online
  game (via `GameTheory.IsNashEquilibriumOn` on `Firm ⊕ Firm`) and dynamical-system fixed-point
  equivalence (`Function.IsFixedPt`, `appendix/appendix_A.tex`).

## Source correspondence

- Section 3 (`sec/3_learning.tex:23-38`): Algorithm 1.
- Appendix A (`appendix/appendix_A.tex:3-63`): four-player game `\label{eq: 4_player_dynamics}`
  and dynamical system `\label{eq: dynamical_system}`.
- Appendix E (`appendix/appendix_E.tex:2-36, 213-278`): Lemma E.1 and Lemma E.5.

## Formalization Notes

- None (using `alpha < 1` in `DuopolyMarket` and corrected `mgBound`).
-/

public section

namespace Papers.arxiv_2305_17567

namespace DuopolyMarket

section OPGAAlgorithm

variable (m : DuopolyMarket)

/-- One-step OPGA update for posted price $\mathbf{p}^{t+1}$ given current posted price
$\mathbf{p}^t$, reference price $\mathbf{r}^t$, and learning rate $\eta^t$:
$$p_i^{t+1} = \mathrm{Proj}_{\mathcal{P}}\!\left(p_i^t + \eta^t (b_i + c_i)
  G_i(\mathbf{p}^t, \mathbf{r}^t)\right).$$ -/
noncomputable def opgaNextPrice (eta : ℝ) (p r : PriceVec) : PriceVec :=
  m.projPriceVec (WithLp.toLp 2 (fun i ↦ p i + eta * ((m.b i + m.c i) * m.scaledGrad i p r)))

/-- Definitional equality for `opgaNextPrice`. -/
theorem opgaNextPrice_def (eta : ℝ) (p r : PriceVec) :
    m.opgaNextPrice eta p r =
      m.projPriceVec (WithLp.toLp 2
        (fun i ↦ p i + eta * ((m.b i + m.c i) * m.scaledGrad i p r))) := by
  rfl

/-- Coordinate evaluation for `opgaNextPrice`. -/
@[simp]
theorem opgaNextPrice_apply (eta : ℝ) (p r : PriceVec) (i : Firm) :
    m.opgaNextPrice eta p r i =
      m.projPrice (p i + eta * ((m.b i + m.c i) * m.scaledGrad i p r)) := by
  simp [opgaNextPrice_def]

/-- Scaled coordinate equivalence:
$$\frac{p_i^{t+1}}{b_i + c_i} = \mathrm{Proj}_{\mathcal{P}_i}\!\left(\frac{p_i^t}{b_i + c_i} +
  \eta^t G_i(\mathbf{p}^t, \mathbf{r}^t)\right).$$ -/
theorem opgaNextPrice_div_beta (eta : ℝ) (p r : PriceVec) (i : Firm) :
    m.opgaNextPrice eta p r i / (m.b i + m.c i) =
      (Set.projIcc (m.pMin / (m.b i + m.c i)) (m.pMax / (m.b i + m.c i))
        (div_le_div_of_nonneg_right m.hp (m.beta_pos i).le)
        (p i / (m.b i + m.c i) + eta * m.scaledGrad i p r) : ℝ) := by
  have hβ : 0 < m.b i + m.c i := m.beta_pos i
  rw [opgaNextPrice_apply, projPrice_def]
  set z := p i + eta * ((m.b i + m.c i) * m.scaledGrad i p r)
  have hz : p i / (m.b i + m.c i) + eta * m.scaledGrad i p r = z / (m.b i + m.c i) := by
    simp only [z]
    field_simp [hβ.ne']
  rw [hz]
  rcases le_total z m.pMin with h1 | h1
  · have h1' : z / (m.b i + m.c i) ≤ m.pMin / (m.b i + m.c i) :=
      div_le_div_of_nonneg_right h1 hβ.le
    rw [Set.projIcc_of_le_left m.hp h1,
      Set.projIcc_of_le_left (div_le_div_of_nonneg_right m.hp hβ.le) h1']
  · rcases le_total m.pMax z with h2 | h2
    · have h2' : m.pMax / (m.b i + m.c i) ≤ z / (m.b i + m.c i) :=
        div_le_div_of_nonneg_right h2 hβ.le
      rw [Set.projIcc_of_right_le m.hp h2,
        Set.projIcc_of_right_le (div_le_div_of_nonneg_right m.hp hβ.le) h2']
    · have hmem : z ∈ Set.Icc m.pMin m.pMax := ⟨h1, h2⟩
      have hmem' : z / (m.b i + m.c i) ∈
          Set.Icc (m.pMin / (m.b i + m.c i)) (m.pMax / (m.b i + m.c i)) :=
        ⟨div_le_div_of_nonneg_right h1 hβ.le, div_le_div_of_nonneg_right h2 hβ.le⟩
      rw [Set.projIcc_of_mem m.hp hmem,
        Set.projIcc_of_mem (div_le_div_of_nonneg_right m.hp hβ.le) hmem']

/-- Full state `(p^t, r^t)` trajectory generated by OPGA from initial prices `p0`, initial
reference prices `r0`, and step-size schedule `eta : ℕ → ℝ`. -/
noncomputable def opgaTrajectory (eta : ℕ → ℝ) (p0 r0 : PriceVec) : ℕ → PriceVec × PriceVec
  | 0 => (p0, r0)
  | t + 1 =>
      let cur := opgaTrajectory eta p0 r0 t
      (m.opgaNextPrice (eta t) cur.1 cur.2, m.nextRefPrice cur.2 cur.1)

/-- Price path $\{\mathbf{p}^t\}_{t \ge 0}$ generated by OPGA. -/
noncomputable def opgaPrice (eta : ℕ → ℝ) (p0 r0 : PriceVec) (t : ℕ) : PriceVec :=
  (m.opgaTrajectory eta p0 r0 t).1

/-- Reference price path $\{\mathbf{r}^t\}_{t \ge 0}$ generated by OPGA. -/
noncomputable def opgaRef (eta : ℕ → ℝ) (p0 r0 : PriceVec) (t : ℕ) : PriceVec :=
  (m.opgaTrajectory eta p0 r0 t).2

@[simp]
theorem opgaPrice_zero (eta : ℕ → ℝ) (p0 r0 : PriceVec) :
    m.opgaPrice eta p0 r0 0 = p0 := by rfl

@[simp]
theorem opgaRef_zero (eta : ℕ → ℝ) (p0 r0 : PriceVec) :
    m.opgaRef eta p0 r0 0 = r0 := by rfl

@[simp]
theorem opgaPrice_succ (eta : ℕ → ℝ) (p0 r0 : PriceVec) (t : ℕ) :
    m.opgaPrice eta p0 r0 (t + 1) =
      m.opgaNextPrice (eta t) (m.opgaPrice eta p0 r0 t) (m.opgaRef eta p0 r0 t) := by rfl

@[simp]
theorem opgaRef_succ (eta : ℕ → ℝ) (p0 r0 : PriceVec) (t : ℕ) :
    m.opgaRef eta p0 r0 (t + 1) =
      m.nextRefPrice (m.opgaRef eta p0 r0 t) (m.opgaPrice eta p0 r0 t) := by rfl

/-- For every $t \ge 1$ (and for $t = 0$ if $\mathbf{p}^0 \in \mathcal{P}^2$), the OPGA price
$\mathbf{p}^t$ lies in $\mathcal{P}^2$. -/
theorem opgaPrice_mem_priceBox (eta : ℕ → ℝ) {p0 r0 : PriceVec} (hp0 : p0 ∈ m.priceBox)
    (t : ℕ) : m.opgaPrice eta p0 r0 t ∈ m.priceBox := by
  cases t with
  | zero => exact hp0
  | succ t =>
      rw [opgaPrice_succ]
      exact m.projPriceVec_mem _

/-- For every $t \ge 0$, if $\mathbf{p}^0, \mathbf{r}^0 \in \mathcal{P}^2$, then
$\mathbf{r}^t \in \mathcal{P}^2$. -/
theorem opgaRef_mem_priceBox (eta : ℕ → ℝ) {p0 r0 : PriceVec} (hp0 : p0 ∈ m.priceBox)
    (hr0 : r0 ∈ m.priceBox) (t : ℕ) : m.opgaRef eta p0 r0 t ∈ m.priceBox := by
  induction t with
  | zero => exact hr0
  | succ t ih =>
      rw [opgaRef_succ]
      exact m.nextRefPrice_mem ih (m.opgaPrice_mem_priceBox eta hp0 t)

/-- Non-expansiveness of the single-step price increment:
$|p_i^{t+1} - p_i^t| \le |\eta^t| (b_i + c_i) |G_i(\mathbf{p}^t, \mathbf{r}^t)|$. -/
theorem abs_opgaPrice_succ_sub_le (eta : ℕ → ℝ) {p0 r0 : PriceVec} (hp0 : p0 ∈ m.priceBox)
    (t : ℕ) (i : Firm) :
    |m.opgaPrice eta p0 r0 (t + 1) i - m.opgaPrice eta p0 r0 t i| ≤
      |eta t| * (m.b i + m.c i) *
        |m.scaledGrad i (m.opgaPrice eta p0 r0 t) (m.opgaRef eta p0 r0 t)| := by
  have hmem : m.opgaPrice eta p0 r0 t i ∈ m.priceInterval :=
    m.opgaPrice_mem_priceBox eta hp0 t i
  rw [opgaPrice_succ, opgaNextPrice_apply]
  have hle := m.abs_projPrice_sub_le_of_mem hmem
    (x := m.opgaPrice eta p0 r0 t i +
      eta t * ((m.b i + m.c i) *
        m.scaledGrad i (m.opgaPrice eta p0 r0 t) (m.opgaRef eta p0 r0 t)))
  have hadd :
      m.opgaPrice eta p0 r0 t i +
        eta t * ((m.b i + m.c i) *
          m.scaledGrad i (m.opgaPrice eta p0 r0 t) (m.opgaRef eta p0 r0 t)) -
        m.opgaPrice eta p0 r0 t i =
      eta t * ((m.b i + m.c i) *
        m.scaledGrad i (m.opgaPrice eta p0 r0 t) (m.opgaRef eta p0 r0 t)) := by
    ring
  rw [hadd, abs_mul, abs_mul, abs_of_pos (m.beta_pos i)] at hle
  linarith

/-- Swap equivariance for `opgaNextPrice`. -/
@[simp]
theorem swap_opgaNextPrice (eta : ℝ) (p r : PriceVec) :
    m.swap.opgaNextPrice eta (swapVec p) (swapVec r) = swapVec (m.opgaNextPrice eta p r) := by
  ext i
  simp only [opgaNextPrice_apply, swapVec_apply]
  rw [m.swap_scaledGrad]
  simp [projPrice_def, swap_def]

/-- Swap equivariance for `opgaPrice` and `opgaRef`. -/
theorem swap_opgaTrajectory (eta : ℕ → ℝ) (p0 r0 : PriceVec) (t : ℕ) :
    m.swap.opgaTrajectory eta (swapVec p0) (swapVec r0) t =
      (swapVec (m.opgaPrice eta p0 r0 t), swapVec (m.opgaRef eta p0 r0 t)) := by
  induction t with
  | zero => rfl
  | succ t ih =>
      simp only [opgaTrajectory] at ih ⊢
      have hp : (m.swap.opgaTrajectory eta (swapVec p0) (swapVec r0) t).1 =
          swapVec (m.opgaPrice eta p0 r0 t) := by rw [ih]
      have hr : (m.swap.opgaTrajectory eta (swapVec p0) (swapVec r0) t).2 =
          swapVec (m.opgaRef eta p0 r0 t) := by rw [ih]
      rw [hp, hr]
      refine Prod.ext (m.swap_opgaNextPrice (eta t) _ _) ?_
      ext i
      simp [nextRefPrice_apply]

end OPGAAlgorithm

section LemmaConstant

variable (m : DuopolyMarket)

/-- Own-price partial derivative of `scaledGrad`:
$$\frac{\partial G_i(\mathbf{p}, \mathbf{r})}{\partial p_i} =
  -\frac{1}{(b_i + c_i) p_i^2} - (b_i + c_i) d_i(\mathbf{p}, \mathbf{r})
    (1 - d_i(\mathbf{p}, \mathbf{r})).$$ -/
theorem hasDerivAt_scaledGrad_self (i : Firm) (p r : PriceVec) (hp : p i ≠ 0) :
    HasDerivAt (fun x ↦ m.scaledGrad i (updatePriceVec p i x) r)
      (-(1 / ((m.b i + m.c i) * (p i) ^ 2)) -
        (m.b i + m.c i) * m.demand i p r * (1 - m.demand i p r)) (p i) := by
  have hβ : m.b i + m.c i ≠ 0 := (m.beta_pos i).ne'
  have hfn : (fun x ↦ m.scaledGrad i (updatePriceVec p i x) r) =
      fun x ↦ (1 / (m.b i + m.c i)) * x⁻¹ + m.demand i (updatePriceVec p i x) r - 1 := by
    ext x
    simp only [scaledGrad_apply, updatePriceVec_self]
    by_cases hx : x = 0
    · subst hx
      simp
    · field_simp [hx, hβ]
  rw [hfn]
  have hinv : HasDerivAt (fun x ↦ (1 / (m.b i + m.c i)) * x⁻¹)
      ((1 / (m.b i + m.c i)) * (-(p i ^ 2)⁻¹)) (p i) :=
    (hasDerivAt_inv hp).const_mul (1 / (m.b i + m.c i))
  have htot := (hinv.add (m.hasDerivAt_demand_self i p r)).sub_const 1
  convert htot using 1
  field_simp [hβ, hp]
  ring

/-- Competitor-price partial derivative of `scaledGrad`:
$$\frac{\partial G_i(\mathbf{p}, \mathbf{r})}{\partial p_{-i}} =
  (b_{-i} + c_{-i}) d_i(\mathbf{p}, \mathbf{r}) d_{-i}(\mathbf{p}, \mathbf{r}).$$ -/
theorem hasDerivAt_scaledGrad_other (i : Firm) (p r : PriceVec) :
    HasDerivAt (fun x ↦ m.scaledGrad i (updatePriceVec p i.other x) r)
      ((m.b i.other + m.c i.other) * m.demand i p r * m.demand i.other p r) (p i.other) := by
  have hfn : (fun x ↦ m.scaledGrad i (updatePriceVec p i.other x) r) =
      fun x ↦ 1 / ((m.b i + m.c i) * p i) + m.demand i (updatePriceVec p i.other x) r - 1 := by
    ext x
    have hself : updatePriceVec p i.other x i = p i := by
      rw [updatePriceVec_apply, ite_eq_right_iff]
      exact fun h ↦ absurd h (Firm.ne_other i)
    simp only [scaledGrad_apply, hself]
  rw [hfn]
  simpa using ((hasDerivAt_const (p i.other) (1 / ((m.b i + m.c i) * p i))).add
    (m.hasDerivAt_demand_other i p r)).sub_const 1

/-- Own reference-price partial derivative of `scaledGrad`:
$$\frac{\partial G_i(\mathbf{p}, \mathbf{r})}{\partial r_i} =
  c_i d_i(\mathbf{p}, \mathbf{r}) (1 - d_i(\mathbf{p}, \mathbf{r})).$$ -/
theorem hasDerivAt_scaledGrad_ref_self (i : Firm) (p r : PriceVec) :
    HasDerivAt (fun x ↦ m.scaledGrad i p (updatePriceVec r i x))
      (m.c i * m.demand i p r * (1 - m.demand i p r)) (r i) := by
  have hfn : (fun x ↦ m.scaledGrad i p (updatePriceVec r i x)) =
      fun x ↦ 1 / ((m.b i + m.c i) * p i) + m.demand i p (updatePriceVec r i x) - 1 := by
    ext x
    simp [scaledGrad_apply]
  rw [hfn]
  simpa using ((hasDerivAt_const (r i) (1 / ((m.b i + m.c i) * p i))).add
    (m.hasDerivAt_demand_ref_self i p r)).sub_const 1

/-- Competitor reference-price partial derivative of `scaledGrad`:
$$\frac{\partial G_i(\mathbf{p}, \mathbf{r})}{\partial r_{-i}} =
  -c_{-i} d_i(\mathbf{p}, \mathbf{r}) d_{-i}(\mathbf{p}, \mathbf{r}).$$ -/
theorem hasDerivAt_scaledGrad_ref_other (i : Firm) (p r : PriceVec) :
    HasDerivAt (fun x ↦ m.scaledGrad i p (updatePriceVec r i.other x))
      (-m.c i.other * m.demand i p r * m.demand i.other p r) (r i.other) := by
  have hfn : (fun x ↦ m.scaledGrad i p (updatePriceVec r i.other x)) =
      fun x ↦ 1 / ((m.b i + m.c i) * p i) + m.demand i p (updatePriceVec r i.other x) - 1 := by
    ext x
    simp [scaledGrad_apply]
  rw [hfn]
  simpa using ((hasDerivAt_const (r i.other) (1 / ((m.b i + m.c i) * p i))).add
    (m.hasDerivAt_demand_ref_other i p r)).sub_const 1

private def coordCLM (k : Firm) : PriceVec →L[ℝ] ℝ where
  toFun v := v k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := PiLp.continuous_apply 2 (fun _ ↦ ℝ) k

private theorem coordCLM_apply (k : Firm) (v : PriceVec) : coordCLM k v = v k := rfl

/-- Euclidean gradient of $G_i(\mathbf{p}, \cdot)$ with respect to the reference-price vector
$\mathbf{r}$. -/
theorem hasGradientAt_ref_scaledGrad (i : Firm) (p r : PriceVec) :
    HasGradientAt (m.scaledGrad i p)
      (WithLp.toLp 2 (fun j : Firm ↦
        if j = i then m.c i * m.demand i p r * (1 - m.demand i p r)
        else -m.c i.other * m.demand i p r * m.demand i.other p r)) r := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hu : ∀ k : Firm, HasFDerivAt (fun r' : PriceVec ↦ m.utility k p r')
      (m.c k • coordCLM k) r := by
    intro k
    have hfn : (fun r' : PriceVec ↦ m.utility k p r') =
        fun r' ↦ (m.a k - (m.b k + m.c k) * p k) + m.c k * coordCLM k r' := by
      ext r'
      simp only [utility_apply, coordCLM_apply]
      ring
    rw [hfn]
    have hadd := (hasFDerivAt_const (m.a k - (m.b k + m.c k) * p k) r).add
      (((coordCLM k).hasFDerivAt).const_mul (m.c k))
    rw [zero_add] at hadd
    exact hadd
  set Ei : ℝ := Real.exp (m.utility i p r) with hEi_def
  set Eo : ℝ := Real.exp (m.utility i.other p r) with hEo_def
  have he : ∀ k : Firm, HasFDerivAt (fun r' : PriceVec ↦ Real.exp (m.utility k p r'))
      (Real.exp (m.utility k p r) • (m.c k • coordCLM k)) r :=
    fun k ↦ (Real.hasDerivAt_exp (m.utility k p r)).comp_hasFDerivAt r (hu k)
  have hden_ne : 1 + Ei + Eo ≠ 0 := by positivity
  have hden := ((hasFDerivAt_const (1 : ℝ) r).add (he i)).add (he i.other)
  have hinv := (hasDerivAt_inv hden_ne).comp_hasFDerivAt r hden
  have hprod := (he i).mul hinv
  have htot := ((hasFDerivAt_const (1 / ((m.b i + m.c i) * p i)) r).add hprod).sub
    (hasFDerivAt_const (1 : ℝ) r)
  refine (htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r' ↦ ?_)).congr_fderiv ?_
  · simp only [scaledGrad_apply, demand_def, Pi.add_apply, Pi.sub_apply, Pi.mul_apply,
      Function.comp_apply, div_eq_mul_inv]
  · ext v
    rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Firm.sum_eq_self_add_other _ i]
    have hdi : m.demand i p r = Ei / (1 + Ei + Eo) := m.demand_def i p r
    have hdo : m.demand i.other p r = Eo / (1 + Ei + Eo) := by
      rw [m.demand_def i.other p r, Firm.other_other, ← hEi_def, ← hEo_def]
      ring
    simp (config := { zetaDelta := false }) only [add_apply, sub_apply, smul_apply, zero_apply,
      Function.comp_apply, Pi.add_apply, coordCLM_apply, ↓reduceIte, Firm.other_ne i,
      hdi, hdo, ← hEi_def, ← hEo_def, Real.inner_apply, smul_eq_mul]
    field_simp [hden_ne]
    ring

private theorem mul_sub_le_quarter {x : ℝ} : x * (1 - x) ≤ 1 / 4 := by
  nlinarith [sq_nonneg (x - 1 / 2)]

private theorem mul_le_quarter_of_sum_le_one {x y : ℝ} (hx : 0 ≤ x)
    (hsum : x + y ≤ 1) : x * y ≤ 1 / 4 := by
  have h1 : x * y ≤ x * (1 - x) := mul_le_mul_of_nonneg_left (by linarith) hx
  exact h1.trans mul_sub_le_quarter

private theorem norm_grad_ref_coords_le (i : Firm) (p r : PriceVec) :
    Real.sqrt
      ((m.c i * m.demand i p r * (1 - m.demand i p r)) ^ 2 +
        (-m.c i.other * m.demand i p r * m.demand i.other p r) ^ 2) ≤ m.lrConst := by
  rw [lrConst_def]
  have hd_pos : 0 ≤ m.demand i p r := (m.demand_pos i p r).le
  have hdo_pos : 0 ≤ m.demand i.other p r := (m.demand_pos i.other p r).le
  have hd_lt : m.demand i p r ≤ 1 := (m.demand_lt_one i p r).le
  have hsum : m.demand i p r + m.demand i.other p r ≤ 1 :=
    (m.demand_add_other_lt_one i p r).le
  have h1 : m.demand i p r * (1 - m.demand i p r) ≤ 1 / 4 := mul_sub_le_quarter
  have h2 : m.demand i p r * m.demand i.other p r ≤ 1 / 4 :=
    mul_le_quarter_of_sum_le_one hd_pos hsum
  have hsq1 : (m.demand i p r * (1 - m.demand i p r)) ^ 2 ≤ (1 / 4) ^ 2 := by
    have hnn : 0 ≤ m.demand i p r * (1 - m.demand i p r) := mul_nonneg hd_pos (sub_nonneg.mpr hd_lt)
    nlinarith
  have hsq2 : (m.demand i p r * m.demand i.other p r) ^ 2 ≤ (1 / 4) ^ 2 := by
    have hnn : 0 ≤ m.demand i p r * m.demand i.other p r := mul_nonneg hd_pos hdo_pos
    nlinarith
  have hbound :
      (m.c i * m.demand i p r * (1 - m.demand i p r)) ^ 2 +
        (-m.c i.other * m.demand i p r * m.demand i.other p r) ^ 2 ≤
      (1 / 4) ^ 2 * ((m.c .H) ^ 2 + (m.c .L) ^ 2) := by
    have hcomm : (m.c i) ^ 2 + (m.c i.other) ^ 2 = (m.c .H) ^ 2 + (m.c .L) ^ 2 := by
      cases i <;> simp [add_comm]
    calc
      (m.c i * m.demand i p r * (1 - m.demand i p r)) ^ 2 +
          (-m.c i.other * m.demand i p r * m.demand i.other p r) ^ 2
          = (m.c i) ^ 2 * (m.demand i p r * (1 - m.demand i p r)) ^ 2 +
              (m.c i.other) ^ 2 * (m.demand i p r * m.demand i.other p r) ^ 2 := by ring
      _ ≤ (m.c i) ^ 2 * (1 / 4) ^ 2 + (m.c i.other) ^ 2 * (1 / 4) ^ 2 := by
          gcongr
      _ = (1 / 4) ^ 2 * ((m.c .H) ^ 2 + (m.c .L) ^ 2) := by rw [← hcomm]; ring
  calc
    Real.sqrt ((m.c i * m.demand i p r * (1 - m.demand i p r)) ^ 2 +
        (-m.c i.other * m.demand i p r * m.demand i.other p r) ^ 2)
        ≤ Real.sqrt ((1 / 4) ^ 2 * ((m.c .H) ^ 2 + (m.c .L) ^ 2)) :=
      Real.sqrt_le_sqrt hbound
    _ = (1 / 4 : ℝ) * Real.sqrt ((m.c .H) ^ 2 + (m.c .L) ^ 2) := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

/-- Reference-price Euclidean gradient norm bound:
$$\left\|\nabla_{\mathbf{r}} G_i(\mathbf{p}, \mathbf{r})\right\|_2 \le l_r =
  \frac{1}{4} \sqrt{c_H^2 + c_L^2}.$$ -/
theorem norm_grad_ref_scaledGrad_le (i : Firm) (p r : PriceVec) :
    ‖gradient (m.scaledGrad i p) r‖ ≤ m.lrConst := by
  rw [(m.hasGradientAt_ref_scaledGrad i p r).gradient]
  set g : PriceVec := WithLp.toLp 2 (fun j : Firm ↦
    if j = i then m.c i * m.demand i p r * (1 - m.demand i p r)
    else -m.c i.other * m.demand i p r * m.demand i.other p r)
  have hnorm_eq : ‖g‖ = Real.sqrt
      ((m.c i * m.demand i p r * (1 - m.demand i p r)) ^ 2 +
        (-m.c i.other * m.demand i p r * m.demand i.other p r) ^ 2) := by
    have hsq : ‖g‖ ^ 2 = (g i) ^ 2 + (g i.other) ^ 2 := by
      have h0 := priceVec_sub_norm_sq_firm g 0 i
      simpa using h0
    have hgi : g i = m.c i * m.demand i p r * (1 - m.demand i p r) := by simp [g]
    have hgo : g i.other = -m.c i.other * m.demand i p r * m.demand i.other p r := by
      simp [g, Firm.other_ne i]
    rw [← Real.sqrt_sq (norm_nonneg g), hsq, hgi, hgo]
  rw [hnorm_eq]
  exact m.norm_grad_ref_coords_le i p r

/-- Reference-price Lipschitz inequality:
$$|G_i(\mathbf{p}, \mathbf{r}_1) - G_i(\mathbf{p}, \mathbf{r}_2)|
  \le l_r \|\mathbf{r}_1 - \mathbf{r}_2\|_2.$$ -/
theorem abs_scaledGrad_sub_scaledGrad_ref_le (i : Firm) (p r1 r2 : PriceVec) :
    |m.scaledGrad i p r1 - m.scaledGrad i p r2| ≤ m.lrConst * ‖r1 - r2‖ := by
  let g : ℝ → ℝ := fun t ↦ m.scaledGrad i p ((1 - t) • r2 + t • r1)
  let c1 := r1 i - r2 i
  let c2 := r1 i.other - r2 i.other
  have hpath : ∀ t : ℝ, HasDerivAt g
      (c1 * (m.c i * m.demand i p ((1 - t) • r2 + t • r1) *
          (1 - m.demand i p ((1 - t) • r2 + t • r1))) +
        c2 * (-m.c i.other * m.demand i p ((1 - t) • r2 + t • r1) *
          m.demand i.other p ((1 - t) • r2 + t • r1))) t := by
    intro t
    set rt := (1 - t) • r2 + t • r1
    have hut : HasDerivAt (fun s ↦ m.utility i p ((1 - s) • r2 + s • r1)) (m.c i * c1) t := by
      have hfn : (fun s ↦ m.utility i p ((1 - s) • r2 + s • r1)) =
          fun s ↦ (m.c i * c1) * s + (m.a i - (m.b i + m.c i) * p i + m.c i * r2 i) := by
        ext s
        simp only [utility_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, c1]
        ring
      rw [hfn]
      simpa using ((hasDerivAt_id t).const_mul (m.c i * c1)).add_const
        (m.a i - (m.b i + m.c i) * p i + m.c i * r2 i)
    have huo : HasDerivAt (fun s ↦ m.utility i.other p ((1 - s) • r2 + s • r1))
        (m.c i.other * c2) t := by
      have hfn : (fun s ↦ m.utility i.other p ((1 - s) • r2 + s • r1)) =
          fun s ↦ (m.c i.other * c2) * s +
            (m.a i.other - (m.b i.other + m.c i.other) * p i.other + m.c i.other * r2 i.other) := by
        ext s
        simp only [utility_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, c2]
        ring
      rw [hfn]
      simpa using ((hasDerivAt_id t).const_mul (m.c i.other * c2)).add_const
        (m.a i.other - (m.b i.other + m.c i.other) * p i.other + m.c i.other * r2 i.other)
    have he1 : HasDerivAt (fun s ↦ Real.exp (m.utility i p ((1 - s) • r2 + s • r1)))
        (Real.exp (m.utility i p rt) * (m.c i * c1)) t := HasDerivAt.exp hut
    have he2 : HasDerivAt (fun s ↦ Real.exp (m.utility i.other p ((1 - s) • r2 + s • r1)))
        (Real.exp (m.utility i.other p rt) * (m.c i.other * c2)) t := HasDerivAt.exp huo
    have hden_ne : 1 + Real.exp (m.utility i p rt) + Real.exp (m.utility i.other p rt) ≠ 0 := by
      positivity
    have hdem : HasDerivAt (fun s ↦ m.demand i p ((1 - s) • r2 + s • r1))
        (c1 * (m.c i * m.demand i p rt * (1 - m.demand i p rt)) +
          c2 * (-m.c i.other * m.demand i p rt * m.demand i.other p rt)) t := by
      have hdiv := he1.div (((hasDerivAt_const t 1).add he1).add he2) hden_ne
      refine (hdiv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
      · simp only [demand_def, Pi.div_apply, Pi.add_apply]
      · dsimp only [Pi.add_apply]
        change (Real.exp (m.utility i p rt) * (m.c i * c1) *
              (1 + Real.exp (m.utility i p rt) + Real.exp (m.utility i.other p rt)) -
            Real.exp (m.utility i p rt) *
              (0 + Real.exp (m.utility i p rt) * (m.c i * c1) +
                Real.exp (m.utility i.other p rt) * (m.c i.other * c2))) /
          (1 + Real.exp (m.utility i p rt) + Real.exp (m.utility i.other p rt)) ^ 2 =
          c1 * (m.c i * m.demand i p rt * (1 - m.demand i p rt)) +
            c2 * (-m.c i.other * m.demand i p rt * m.demand i.other p rt)
        simp only [demand_def, Firm.other_other]
        field_simp [hden_ne]
        ring
    have hg : g = fun s ↦ 1 / ((m.b i + m.c i) * p i) +
        m.demand i p ((1 - s) • r2 + s • r1) - 1 := by
      ext s
      simp [g, scaledGrad_apply]
    rw [hg]
    simpa using ((hasDerivAt_const t (1 / ((m.b i + m.c i) * p i))).add hdem).sub_const 1
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖c1 * (m.c i * m.demand i p ((1 - t) • r2 + t • r1) *
          (1 - m.demand i p ((1 - t) • r2 + t • r1))) +
        c2 * (-m.c i.other * m.demand i p ((1 - t) • r2 + t • r1) *
          m.demand i.other p ((1 - t) • r2 + t • r1))‖ ≤ m.lrConst * ‖r1 - r2‖ := by
    intro t _
    set rt := (1 - t) • r2 + t • r1
    set g1 := m.c i * m.demand i p rt * (1 - m.demand i p rt)
    set g2 := -m.c i.other * m.demand i p rt * m.demand i.other p rt
    rw [Real.norm_eq_abs]
    have hcs : |c1 * g1 + c2 * g2| ≤ Real.sqrt (c1 ^ 2 + c2 ^ 2) * Real.sqrt (g1 ^ 2 + g2 ^ 2) := by
      have hsq : (c1 * g1 + c2 * g2) ^ 2 ≤ (c1 ^ 2 + c2 ^ 2) * (g1 ^ 2 + g2 ^ 2) := by
        nlinarith [sq_nonneg (c1 * g2 - c2 * g1)]
      have hsq_rt : (c1 * g1 + c2 * g2) ^ 2 ≤
          (Real.sqrt (c1 ^ 2 + c2 ^ 2) * Real.sqrt (g1 ^ 2 + g2 ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        exact hsq
      have hpair := abs_le_of_sq_le_sq' hsq_rt (by positivity)
      exact abs_le.mpr hpair
    have hnorm : Real.sqrt (c1 ^ 2 + c2 ^ 2) = ‖r1 - r2‖ := by
      have hsq : c1 ^ 2 + c2 ^ 2 = ‖r1 - r2‖ ^ 2 := by
        rw [priceVec_sub_norm_sq_firm r1 r2 i]
      rw [hsq, Real.sqrt_sq (norm_nonneg _)]
    have hgrad : Real.sqrt (g1 ^ 2 + g2 ^ 2) ≤ m.lrConst := m.norm_grad_ref_coords_le i p rt
    rw [hnorm] at hcs
    calc
      |c1 * g1 + c2 * g2| ≤ ‖r1 - r2‖ * Real.sqrt (g1 ^ 2 + g2 ^ 2) := hcs
      _ ≤ ‖r1 - r2‖ * m.lrConst := mul_le_mul_of_nonneg_left hgrad (norm_nonneg _)
      _ = m.lrConst * ‖r1 - r2‖ := mul_comm _ _
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (hpath t).hasDerivWithinAt) hbound (convex_Icc 0 1)
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  have hg1 : g 1 = m.scaledGrad i p r1 := by simp [g]
  have hg0 : g 0 = m.scaledGrad i p r2 := by simp [g]
  simpa [hg1, hg0, Real.norm_eq_abs] using hmvt

end LemmaConstant

section ReferencePriceTracking

variable (m : DuopolyMarket)

/-- When the step-sizes $\{\eta^t\}_{t \ge 0}$ satisfy $\lim_{t \to \infty} \eta^t = 0$ and
$\mathbf{p}^0 \in \mathcal{P}^2$, the difference between the OPGA reference price and posted price
converges to zero: $\mathbf{r}^t - \mathbf{p}^t \to 0$ as $t \to \infty$. -/
theorem tendsto_refPrice_sub_price_zero (eta : ℕ → ℝ) (p0 r0 : PriceVec)
    (hp0 : p0 ∈ m.priceBox)
    (heta_tendsto : Filter.Tendsto eta Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun t ↦ m.opgaRef eta p0 r0 t - m.opgaPrice eta p0 r0 t)
      Filter.atTop (nhds 0) := by
  have hbmax_pos : 0 < max (m.b .H + m.c .H) (m.b .L + m.c .L) :=
    lt_of_lt_of_le (m.beta_pos .H) (le_max_left _ _)
  have hnorm_tendsto :
      Filter.Tendsto (fun t ↦ ‖m.opgaRef eta p0 r0 t - m.opgaPrice eta p0 r0 t‖)
        Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro eps heps
    have hα_nonneg : 0 ≤ m.alpha := m.halpha_nonneg
    have hα_lt : m.alpha < 1 := m.halpha_lt
    have h1m_pos : 0 < 1 - m.alpha := m.one_sub_alpha_pos
    set d0 : ℝ := ‖m.opgaRef eta p0 r0 0 - m.opgaPrice eta p0 r0 0‖
    have hd0_nonneg : 0 ≤ d0 := norm_nonneg _
    set Cstep : ℝ := Real.sqrt 2 * max (m.b .H + m.c .H) (m.b .L + m.c .L) * m.mgBound
    have hCstep_pos : 0 < Cstep := mul_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num)) hbmax_pos)
      m.mgBound_pos
    set delta : ℝ := eps * (1 - m.alpha) / (4 * Cstep)
    have hdelta_pos : 0 < delta := div_pos (mul_pos heps h1m_pos) (by positivity)
    obtain ⟨T1, hT1⟩ := (Metric.tendsto_atTop.mp heta_tendsto) delta hdelta_pos
    have hstep_norm : ∀ t ≥ T1,
        ‖m.opgaPrice eta p0 r0 (t + 1) - m.opgaPrice eta p0 r0 t‖ ≤ eps * (1 - m.alpha) / 4 := by
      intro t ht
      have heta_abs : |eta t| < delta := by
        simpa [Real.dist_eq] using hT1 t ht
      have hcoord : ∀ i : Firm,
          |m.opgaPrice eta p0 r0 (t + 1) i - m.opgaPrice eta p0 r0 t i| ≤
            delta * max (m.b .H + m.c .H) (m.b .L + m.c .L) * m.mgBound := by
        intro i
        have h1 := m.abs_opgaPrice_succ_sub_le eta (r0 := r0) hp0 t i
        have h2 : |m.scaledGrad i (m.opgaPrice eta p0 r0 t) (m.opgaRef eta p0 r0 t)| ≤ m.mgBound :=
          m.abs_scaledGrad_le_mgBound i (m.opgaPrice_mem_priceBox eta hp0 t) _
        have h3 : m.b i + m.c i ≤ max (m.b .H + m.c .H) (m.b .L + m.c .L) := by
          cases i <;> [exact le_max_left _ _; exact le_max_right _ _]
        calc
          |m.opgaPrice eta p0 r0 (t + 1) i - m.opgaPrice eta p0 r0 t i|
              ≤ |eta t| * (m.b i + m.c i) *
                  |m.scaledGrad i (m.opgaPrice eta p0 r0 t) (m.opgaRef eta p0 r0 t)| := h1
          _ ≤ delta * max (m.b .H + m.c .H) (m.b .L + m.c .L) * m.mgBound := by
              have h_le1 : |eta t| * (m.b i + m.c i) ≤
                  delta * max (m.b .H + m.c .H) (m.b .L + m.c .L) :=
                mul_le_mul heta_abs.le h3 (m.beta_pos i).le hdelta_pos.le
              exact mul_le_mul h_le1 h2 (abs_nonneg _) (by positivity)
      have hsq : ‖m.opgaPrice eta p0 r0 (t + 1) - m.opgaPrice eta p0 r0 t‖ ^ 2 ≤
          (delta * Cstep) ^ 2 := by
        rw [priceVec_sub_norm_sq]
        have hH := hcoord .H
        have hL := hcoord .L
        set bnd := delta * max (m.b .H + m.c .H) (m.b .L + m.c .L) * m.mgBound
        have hbnd_nonneg : 0 ≤ bnd := mul_nonneg (mul_nonneg hdelta_pos.le hbmax_pos.le)
          m.mgBound_pos.le
        have hHsq : (m.opgaPrice eta p0 r0 (t + 1) .H - m.opgaPrice eta p0 r0 t .H) ^ 2 ≤
            bnd ^ 2 := by
          rw [← sq_abs, ← abs_of_nonneg hbnd_nonneg, sq_le_sq]
          simpa [abs_of_nonneg hbnd_nonneg] using hH
        have hLsq : (m.opgaPrice eta p0 r0 (t + 1) .L - m.opgaPrice eta p0 r0 t .L) ^ 2 ≤
            bnd ^ 2 := by
          rw [← sq_abs, ← abs_of_nonneg hbnd_nonneg, sq_le_sq]
          simpa [abs_of_nonneg hbnd_nonneg] using hL
        have hCsq : (delta * Cstep) ^ 2 = 2 * bnd ^ 2 := by
          simp only [Cstep, bnd]
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
          ring
        linarith
      have hle_prod : ‖m.opgaPrice eta p0 r0 (t + 1) - m.opgaPrice eta p0 r0 t‖ ≤ delta * Cstep :=
        (abs_le_of_sq_le_sq' hsq (by positivity)).2
      have heq_eps : delta * Cstep = eps * (1 - m.alpha) / 4 := by
        simp only [delta]
        field_simp [hCstep_pos.ne']
      linarith
    have hrec : ∀ k : ℕ,
        ‖m.opgaRef eta p0 r0 (T1 + k) - m.opgaPrice eta p0 r0 (T1 + k)‖ ≤
          m.alpha ^ k * ‖m.opgaRef eta p0 r0 T1 - m.opgaPrice eta p0 r0 T1‖ + eps / 4 := by
      intro k
      induction k with
      | zero =>
          simp only [add_zero, pow_zero, one_mul]
          linarith
      | succ k ih =>
          have hstep_eq :
              m.opgaRef eta p0 r0 (T1 + (k + 1)) - m.opgaPrice eta p0 r0 (T1 + (k + 1)) =
                m.alpha • (m.opgaRef eta p0 r0 (T1 + k) - m.opgaPrice eta p0 r0 (T1 + k)) -
                  (m.opgaPrice eta p0 r0 (T1 + k + 1) - m.opgaPrice eta p0 r0 (T1 + k)) := by
            ext i
            rw [← add_assoc T1 k 1, opgaRef_succ]
            simp only [nextRefPrice_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
            ring
          have htri :
              ‖m.opgaRef eta p0 r0 (T1 + (k + 1)) - m.opgaPrice eta p0 r0 (T1 + (k + 1))‖ ≤
                m.alpha * ‖m.opgaRef eta p0 r0 (T1 + k) - m.opgaPrice eta p0 r0 (T1 + k)‖ +
                  ‖m.opgaPrice eta p0 r0 (T1 + k + 1) - m.opgaPrice eta p0 r0 (T1 + k)‖ := by
            rw [hstep_eq]
            refine (norm_sub_le _ _).trans ?_
            rw [norm_smul, Real.norm_of_nonneg hα_nonneg]
          have hs := hstep_norm (T1 + k) (Nat.le_add_right T1 k)
          have hmul : m.alpha * ‖m.opgaRef eta p0 r0 (T1 + k) - m.opgaPrice eta p0 r0 (T1 + k)‖ ≤
              m.alpha * (m.alpha ^ k *
                ‖m.opgaRef eta p0 r0 T1 - m.opgaPrice eta p0 r0 T1‖ + eps / 4) :=
            mul_le_mul_of_nonneg_left ih hα_nonneg
          have hpow : m.alpha * (m.alpha ^ k *
              ‖m.opgaRef eta p0 r0 T1 - m.opgaPrice eta p0 r0 T1‖ + eps / 4) +
              eps * (1 - m.alpha) / 4 =
              m.alpha ^ (k + 1) *
                ‖m.opgaRef eta p0 r0 T1 - m.opgaPrice eta p0 r0 T1‖ + eps / 4 := by
            rw [pow_succ']
            ring
          linarith
    have hpow_lim : Filter.Tendsto (fun k : ℕ ↦ m.alpha ^ k *
        ‖m.opgaRef eta p0 r0 T1 - m.opgaPrice eta p0 r0 T1‖) Filter.atTop (nhds 0) := by
      have h0 : Filter.Tendsto (fun k : ℕ ↦ m.alpha ^ k) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one hα_nonneg hα_lt
      simpa using h0.mul_const ‖m.opgaRef eta p0 r0 T1 - m.opgaPrice eta p0 r0 T1‖
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hpow_lim) (eps / 4) (by linarith)
    refine ⟨T1 + K, fun t ht ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
    have heq : T1 + K + k = T1 + (K + k) := by omega
    rw [heq]
    have hbound1 := hrec (K + k)
    have hbound2 : |m.alpha ^ (K + k) *
        ‖m.opgaRef eta p0 r0 T1 - m.opgaPrice eta p0 r0 T1‖| < eps / 4 := by
      simpa [Real.dist_eq] using hK (K + k) (Nat.le_add_right K k)
    have hnonneg : 0 ≤ m.alpha ^ (K + k) *
        ‖m.opgaRef eta p0 r0 T1 - m.opgaPrice eta p0 r0 T1‖ := by
      positivity
    rw [abs_of_nonneg hnonneg] at hbound2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    linarith
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_tendsto

end ReferencePriceTracking

section AppendixAFormulations

variable (m : DuopolyMarket)

/-- Virtual-player payoff function $R_i(p_i, r_i) = -\frac{1}{2} r_i^2 + r_i p_i$ in the
four-player online game formulation. -/
noncomputable def virtualRevenue (i : Firm) (p r : PriceVec) : ℝ :=
  -(1 / 2 : ℝ) * (r i) ^ 2 + r i * p i

/-- Definitional equality for `virtualRevenue`. -/
theorem virtualRevenue_def (i : Firm) (p r : PriceVec) :
    virtualRevenue i p r = -(1 / 2 : ℝ) * (r i) ^ 2 + r i * p i := by
  rfl

/-- Partial derivative $\frac{\partial R_i(p_i, r_i)}{\partial r_i} = p_i - r_i$. -/
theorem hasDerivAt_virtualRevenue_ref (i : Firm) (p r : PriceVec) :
    HasDerivAt (fun x ↦ virtualRevenue i p (updatePriceVec r i x)) (p i - r i) (r i) := by
  have hfn : (fun x ↦ virtualRevenue i p (updatePriceVec r i x)) =
      fun x ↦ -(1 / 2 : ℝ) * x ^ 2 + p i * x := by
    ext x
    simp only [virtualRevenue_def, updatePriceVec_self]
    ring
  rw [hfn]
  have h1 := ((hasDerivAt_pow 2 (r i)).const_mul (-(1 / 2 : ℝ))).add
    ((hasDerivAt_id (r i)).const_mul (p i))
  convert h1 using 1
  · ext x
    simp [mul_comm]
  · ring

/-- Virtual-player gradient step with step-size $1 - \alpha$ recovers the reference-price update
when $\mathbf{p}, \mathbf{r} \in \mathcal{P}^2$:
$$\mathrm{Proj}_{\mathcal{P}}\!\left(r_i + (1 - \alpha)(p_i - r_i)\right) =
  \alpha r_i + (1 - \alpha) p_i.$$ -/
theorem projPrice_virtualStep_eq_nextRefPrice {p r : PriceVec}
    (hp : p ∈ m.priceBox) (hr : r ∈ m.priceBox) (i : Firm) :
    m.projPrice (r i + (1 - m.alpha) * (p i - r i)) = m.nextRefPrice r p i := by
  have hmem : m.nextRefPrice r p i ∈ m.priceInterval := m.nextRefPrice_mem hr hp i
  have heq : r i + (1 - m.alpha) * (p i - r i) = m.nextRefPrice r p i := by
    simp only [nextRefPrice_apply]
    ring
  rw [heq, m.projPrice_of_mem hmem]

/-- Four-player static game Nash equilibrium predicate on `Firm ⊕ Firm`, instantiated via
`GameTheory.IsNashEquilibriumOn`, where `Sum.inl i` represents firm $i$ optimizing $\Pi_i$ over
$p_i \in \mathcal{P}$ and `Sum.inr i` represents virtual player $i$ optimizing $R_i$ over
$r_i \in \mathcal{P}$. -/
def IsFourPlayerNE (p r : PriceVec) : Prop :=
  GameTheory.IsNashEquilibriumOn (fun _ : Firm ⊕ Firm ↦ m.priceInterval)
    (fun k (s : Firm ⊕ Firm → ℝ) ↦
      let p' : PriceVec := WithLp.toLp 2 (fun j ↦ s (Sum.inl j))
      let r' : PriceVec := WithLp.toLp 2 (fun j ↦ s (Sum.inr j))
      match k with
      | Sum.inl i => m.revenue i p' r'
      | Sum.inr i => virtualRevenue i p' r')
    (Sum.elim (fun i ↦ p i) (fun i ↦ r i))

/-- Definitional equality for `IsFourPlayerNE`. -/
theorem isFourPlayerNE_def (p r : PriceVec) :
    m.IsFourPlayerNE p r =
      GameTheory.IsNashEquilibriumOn (fun _ : Firm ⊕ Firm ↦ m.priceInterval)
        (fun k (s : Firm ⊕ Firm → ℝ) ↦
          let p' : PriceVec := WithLp.toLp 2 (fun j ↦ s (Sum.inl j))
          let r' : PriceVec := WithLp.toLp 2 (fun j ↦ s (Sum.inr j))
          match k with
          | Sum.inl i => m.revenue i p' r'
          | Sum.inr i => virtualRevenue i p' r')
        (Sum.elim (fun i ↦ p i) (fun i ↦ r i)) := by
  rfl

/-- Coordinatewise characterization of `IsFourPlayerNE`. -/
theorem isFourPlayerNE_iff (p r : PriceVec) :
    m.IsFourPlayerNE p r ↔
      m.IsSinglePeriodNE r p ∧
        r ∈ m.priceBox ∧
          ∀ i (r' : ℝ), r' ∈ m.priceInterval →
            virtualRevenue i p (updatePriceVec r i r') ≤ virtualRevenue i p r := by
  rw [isFourPlayerNE_def, GameTheory.isNashEquilibriumOn_iff, m.isSinglePeriodNE_iff]
  have hinl_p : ∀ i p',
      (WithLp.toLp 2 fun j ↦
        Function.update (Sum.elim (fun k ↦ p k) (fun k ↦ r k)) (Sum.inl i) p' (Sum.inl j)) =
      updatePriceVec p i p' := by
    intro i p'
    ext j
    simp [Function.update_apply, updatePriceVec_apply]
  have hinl_r : ∀ i p',
      (WithLp.toLp 2 fun j ↦
        Function.update (Sum.elim (fun k ↦ p k) (fun k ↦ r k)) (Sum.inl i) p' (Sum.inr j)) = r := by
    intro i p'
    ext j
    simp
  have hinr_p : ∀ i r',
      (WithLp.toLp 2 fun j ↦
        Function.update (Sum.elim (fun k ↦ p k) (fun k ↦ r k)) (Sum.inr i) r' (Sum.inl j)) = p := by
    intro i r'
    ext j
    simp
  have hinr_r : ∀ i r',
      (WithLp.toLp 2 fun j ↦
        Function.update (Sum.elim (fun k ↦ p k) (fun k ↦ r k)) (Sum.inr i) r' (Sum.inr j)) =
      updatePriceVec r i r' := by
    intro i r'
    ext j
    simp [Function.update_apply, updatePriceVec_apply]
  have heta_p : (WithLp.toLp 2 fun j ↦ p j) = p := by ext j; rfl
  have heta_r : (WithLp.toLp 2 fun j ↦ r j) = r := by ext j; rfl
  constructor
  · rintro ⟨hmem, hopt⟩
    have hpbox : p ∈ m.priceBox := fun i ↦ hmem (Sum.inl i)
    have hrbox : r ∈ m.priceBox := fun i ↦ hmem (Sum.inr i)
    refine ⟨⟨hpbox, fun i p' hp' ↦ ?_⟩, hrbox, fun i r' hr' ↦ ?_⟩
    · have h := hopt (Sum.inl i) p' hp'
      dsimp only [Sum.elim_inl, Sum.elim_inr] at h
      rwa [hinl_p, hinl_r, heta_p, heta_r] at h
    · have h := hopt (Sum.inr i) r' hr'
      dsimp only [Sum.elim_inl, Sum.elim_inr] at h
      rwa [hinr_p, hinr_r, heta_p, heta_r] at h
  · rintro ⟨⟨hpbox, hpopt⟩, hrbox, hropt⟩
    refine ⟨?_, ?_⟩
    · rintro (i | i)
      · exact hpbox i
      · exact hrbox i
    · rintro (i | i) x hx
      · dsimp only [Sum.elim_inl, Sum.elim_inr]
        rw [hinl_p, hinl_r, heta_p, heta_r]
        exact hpopt i x hx
      · dsimp only [Sum.elim_inl, Sum.elim_inr]
        rw [hinr_p, hinr_r, heta_p, heta_r]
        exact hropt i x hx

/-- Pure Nash equilibria of the four-player static game coincide with pairs
$(\mathbf{p}, \mathbf{p})$ where $\mathbf{p}$ is a stationary Nash equilibrium. -/
theorem isFourPlayerNE_iff_isStationaryNE (p r : PriceVec) :
    m.IsFourPlayerNE p r ↔ r = p ∧ m.IsStationaryNE p := by
  rw [m.isFourPlayerNE_iff]
  constructor
  · rintro ⟨hne, hrbox, hropt⟩
    have hpbox : p ∈ m.priceBox := ((m.isSinglePeriodNE_iff r p).mp hne).1
    have hrp : r = p := by
      ext i
      have hle := hropt i (p i) (hpbox i)
      simp only [virtualRevenue_def, updatePriceVec_self] at hle
      have hsq : (r i - p i) ^ 2 ≤ 0 := by linarith
      have hzero : r i - p i = 0 := by nlinarith [sq_nonneg (r i - p i)]
      linarith
    subst r
    exact ⟨rfl, hne⟩
  · rintro ⟨hrp, hsne⟩
    subst r
    have hpbox : p ∈ m.priceBox := ((m.isStationaryNE_iff p).mp hsne).1
    refine ⟨hsne, hpbox, fun i r' _ ↦ ?_⟩
    simp only [virtualRevenue_def, updatePriceVec_self]
    nlinarith [sq_nonneg (r' - p i)]

/-- Nonlinear dynamical system map $\mathbf{f}(\mathbf{p}, \mathbf{r})$ for constant step-size
$\eta > 0$. -/
noncomputable def opgaDynSystem (eta : ℝ) (s : PriceVec × PriceVec) : PriceVec × PriceVec :=
  (m.opgaNextPrice eta s.1 s.2, m.projPriceVec (m.nextRefPrice s.2 s.1))

/-- Definitional equality for `opgaDynSystem`. -/
theorem opgaDynSystem_def (eta : ℝ) (s : PriceVec × PriceVec) :
    m.opgaDynSystem eta s =
      (m.opgaNextPrice eta s.1 s.2, m.projPriceVec (m.nextRefPrice s.2 s.1)) := by
  rfl

/-- Fixed points of the dynamical system $\mathbf{f}$ in $\mathcal{P}^2 \times \mathcal{P}^2$ for
any $\eta > 0$ are exactly pairs $(\mathbf{p}, \mathbf{p})$ where $\mathbf{p}$ is a stationary
Nash equilibrium. -/
theorem isFixedPoint_opgaDynSystem_iff_isStationaryNE
    {eta : ℝ} (heta : 0 < eta) {p r : PriceVec} (hp : p ∈ m.priceBox) (hr : r ∈ m.priceBox) :
    Function.IsFixedPt (m.opgaDynSystem eta) (p, r) ↔ r = p ∧ m.IsStationaryNE p := by
  rw [Function.IsFixedPt]
  constructor
  · intro hfp
    have h1 : m.opgaNextPrice eta p r = p := congrArg Prod.fst hfp
    have h2 : m.projPriceVec (m.nextRefPrice r p) = r := congrArg Prod.snd hfp
    rw [m.projPriceVec_of_mem (m.nextRefPrice_mem hr hp)] at h2
    have hrp : r = p := by
      ext i
      have hi := congrArg (fun v : PriceVec ↦ v i) h2
      simp only [nextRefPrice_apply] at hi
      have h1m : 1 - m.alpha ≠ 0 := m.one_sub_alpha_pos.ne'
      have hmul : (1 - m.alpha) * (p i - r i) = 0 := by linarith
      rcases mul_eq_zero.mp hmul with h | h
      · exact absurd h h1m
      · linarith
    subst r
    refine ⟨rfl, ?_⟩
    rcases eq_or_lt_of_le m.hp with heq_box | hlt_box
    · rw [m.isStationaryNE_iff]
      refine ⟨hp, fun i p' hp' ↦ ?_⟩
      have hp'_eq : p' = p i := by
        linarith [(hp i).1, (hp i).2, hp'.1, hp'.2, heq_box]
      have hupd : updatePriceVec p i p' = p := by
        ext j
        rcases Firm.eq_or_eq_other j i with rfl | rfl <;> simp [hp'_eq]
      rw [hupd]
    · rw [isStationaryNE_def, m.isSinglePeriodNE_iff_eq_projPrice]
      intro i
      have hi := congrArg (fun v : PriceVec ↦ v i) h1
      simp only [opgaNextPrice_apply] at hi
      set z := p i + eta * ((m.b i + m.c i) * m.scaledGrad i p p)
      have hproj_eq : m.projPrice z = p i := hi
      by_cases hlo : p i = m.pMin
      · have hz_le : z ≤ m.pMin := by
          by_contra hgt
          push Not at hgt
          by_cases hhi : z ≤ m.pMax
          · have hmem : z ∈ m.priceInterval := ⟨hgt.le, hhi⟩
            rw [m.projPrice_of_mem hmem] at hproj_eq
            linarith
          · push Not at hhi
            rw [m.projPrice_of_right_le hhi.le] at hproj_eq
            linarith [hlt_box]
        have hgrad_le : m.scaledGrad i p p ≤ 0 := by
          have hstep : eta * ((m.b i + m.c i) * m.scaledGrad i p p) ≤ 0 := by linarith [z]
          have hpos : 0 < eta * (m.b i + m.c i) := mul_pos heta (m.beta_pos i)
          exact nonpos_of_mul_nonpos_right (by linarith) hpos
        have hbr_le : m.unconstrainedBR i (p i.other) p ≤ m.pMin := by
          by_contra hbr_gt
          push Not at hbr_gt
          have hgrad_pos : 0 < m.scaledGrad i p p := by
            have hupd : updatePriceVec p i (p i) = p := by
              ext j
              rcases Firm.eq_or_eq_other j i with rfl | rfl <;> simp
            have hgrad_eq : m.scaledGrad i p p = m.brGap i (p i.other) p (p i) := by
              rw [m.brGap_eq_update, hupd]
            have h0 : m.brGap i (p i.other) p (m.unconstrainedBR i (p i.other) p) = 0 :=
              m.brGap_unconstrainedBR i (p i.other) p
            rw [hgrad_eq, ← h0, hlo]
            exact m.strictAntiOn_brGap i (p i.other) p m.hpMin
              (m.unconstrainedBR_pos i (p i.other) p) hbr_gt
          linarith
        rw [hlo, m.projPrice_of_le_left hbr_le]
      · by_cases hhi : p i = m.pMax
        · have hz_ge : m.pMax ≤ z := by
            by_contra hlt
            push Not at hlt
            by_cases hlo' : m.pMin ≤ z
            · have hmem : z ∈ m.priceInterval := ⟨hlo', hlt.le⟩
              rw [m.projPrice_of_mem hmem] at hproj_eq
              linarith
            · push Not at hlo'
              rw [m.projPrice_of_le_left hlo'.le] at hproj_eq
              linarith [hlt_box]
          have hgrad_ge : 0 ≤ m.scaledGrad i p p := by
            have hstep : 0 ≤ eta * ((m.b i + m.c i) * m.scaledGrad i p p) := by linarith [z]
            have hpos : 0 < eta * (m.b i + m.c i) := mul_pos heta (m.beta_pos i)
            exact nonneg_of_mul_nonneg_right (by linarith) hpos
          have hbr_ge : m.pMax ≤ m.unconstrainedBR i (p i.other) p := by
            by_contra hbr_lt
            push Not at hbr_lt
            have hgrad_neg : m.scaledGrad i p p < 0 := by
              have hupd : updatePriceVec p i (p i) = p := by
                ext j
                rcases Firm.eq_or_eq_other j i with rfl | rfl <;> simp
              have hgrad_eq : m.scaledGrad i p p = m.brGap i (p i.other) p (p i) := by
                rw [m.brGap_eq_update, hupd]
              have h0 : m.brGap i (p i.other) p (m.unconstrainedBR i (p i.other) p) = 0 :=
                m.brGap_unconstrainedBR i (p i.other) p
              rw [hgrad_eq, ← h0, hhi]
              exact m.strictAntiOn_brGap i (p i.other) p
                (m.unconstrainedBR_pos i (p i.other) p)
                (lt_trans m.hpMin hlt_box) hbr_lt
            linarith
          rw [hhi, m.projPrice_of_right_le hbr_ge]
        · have hint : p i ∈ Set.Ioo m.pMin m.pMax :=
            ⟨lt_of_le_of_ne (hp i).1 (Ne.symm hlo), lt_of_le_of_ne (hp i).2 hhi⟩
          have hz_eq : z = p i :=
            Set.eq_of_coe_projIcc_eq (by rwa [projPrice_def] at hproj_eq) hint
          have hgrad0 : m.scaledGrad i p p = 0 := by
            have hmul : eta * ((m.b i + m.c i) * m.scaledGrad i p p) = 0 := by linarith [z]
            rcases mul_eq_zero.mp hmul with h | h
            · exact absurd h heta.ne'
            · rcases mul_eq_zero.mp h with hb | hg
              · exact absurd hb (m.beta_pos i).ne'
              · exact hg
          have hbr_eq := m.eq_unconstrainedBR_of_scaledGrad_eq_zero i p p
            (m.coord_pos_of_mem_priceBox hp i) hgrad0
          rw [← hbr_eq, m.projPrice_of_mem (hp i)]
  · rintro ⟨hrp, hsne⟩
    subst r
    rw [opgaDynSystem_def]
    refine Prod.ext ?_ ?_
    · ext i
      simp only [opgaNextPrice_apply]
      have hp_proj : p i = m.projPrice (m.unconstrainedBR i (p i.other) p) :=
        (m.isSinglePeriodNE_iff_eq_projPrice p p).mp hsne i
      set y := m.unconstrainedBR i (p i.other) p
      have hupd : updatePriceVec p i (p i) = p := by
        ext j
        rcases Firm.eq_or_eq_other j i with rfl | rfl <;> simp
      have hgrad_eq : m.scaledGrad i p p = m.brGap i (p i.other) p (p i) := by
        rw [m.brGap_eq_update, hupd]
      have hy0 : m.brGap i (p i.other) p y = 0 := m.brGap_unconstrainedBR i (p i.other) p
      have hpos : 0 < eta * (m.b i + m.c i) := mul_pos heta (m.beta_pos i)
      rcases le_total y m.pMin with hy1 | hy1
      · have hp_eq : p i = m.pMin := hp_proj.trans (m.projPrice_of_le_left hy1)
        have hgrad_le : m.scaledGrad i p p ≤ 0 := by
          rw [hgrad_eq, ← hy0, hp_eq]
          rcases eq_or_lt_of_le hy1 with heq | hlt
          · rw [heq]
          · exact (m.strictAntiOn_brGap i (p i.other) p
              (m.unconstrainedBR_pos i (p i.other) p) m.hpMin hlt).le
        have hz_le : p i + eta * ((m.b i + m.c i) * m.scaledGrad i p p) ≤ m.pMin := by
          have : eta * ((m.b i + m.c i) * m.scaledGrad i p p) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos heta.le
              (mul_nonpos_of_nonneg_of_nonpos (m.beta_pos i).le hgrad_le)
          linarith
        rw [m.projPrice_of_le_left hz_le, hp_eq]
      · rcases le_total m.pMax y with hy2 | hy2
        · have hp_eq : p i = m.pMax := hp_proj.trans (m.projPrice_of_right_le hy2)
          have hgrad_ge : 0 ≤ m.scaledGrad i p p := by
            rw [hgrad_eq, ← hy0, hp_eq]
            rcases eq_or_lt_of_le hy2 with heq | hlt
            · rw [heq]
            · exact (m.strictAntiOn_brGap i (p i.other) p
                (lt_of_lt_of_le m.hpMin m.hp) (m.unconstrainedBR_pos i (p i.other) p) hlt).le
          have hz_ge : m.pMax ≤ p i + eta * ((m.b i + m.c i) * m.scaledGrad i p p) := by
            have : 0 ≤ eta * ((m.b i + m.c i) * m.scaledGrad i p p) :=
              mul_nonneg heta.le (mul_nonneg (m.beta_pos i).le hgrad_ge)
            linarith
          rw [m.projPrice_of_right_le hz_ge, hp_eq]
        · have hp_eq : p i = y := hp_proj.trans (m.projPrice_of_mem ⟨hy1, hy2⟩)
          have hgrad0 : m.scaledGrad i p p = 0 := by rw [hgrad_eq, hp_eq, hy0]
          rw [hgrad0, mul_zero, mul_zero, add_zero, m.projPrice_of_mem (hp i)]
    · have hnext : m.nextRefPrice p p = p := by
        ext i
        simp only [nextRefPrice_apply]
        ring
      rw [hnext, m.projPriceVec_of_mem hp]

end AppendixAFormulations

end DuopolyMarket

end Papers.arxiv_2305_17567
