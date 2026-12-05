module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Giacomo Albi and Federica Ferrarese, "Kinetic description of swarming dynamics with topological
interaction and transient leaders", arXiv:2307.12044 (2023), https://arxiv.org/abs/2307.12044.
Original paper copyright (c) 2023 Giacomo Albi and Federica Ferrarese, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2307_12044/README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Papers.arxiv_2307_12044.Defs
public import Papers.arxiv_2307_12044.KineticBoltzmannJacobian
public import Papers.arxiv_2307_12044.LeaderTransition
public import Papers.arxiv_2307_12044.TopologicalRadius
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Povzner–Boltzmann Kinetic Model and Conservation Laws (`arXiv:2307.12044`)

Povzner–Boltzmann operator (`eq:Bo`, `eq:collision`, `eq:boltz_weak_0`), local-domain
strong-to-weak equivalence, PDE (`eq:boltz_lin`) with time-dependent topological radius, and mass
conservation (`AF_arxiv.tex`: 289–315, 628–634, 832–839). Binary collision Jacobians live in
`KineticBoltzmannJacobian.lean`; the leader (`lam = 1`) local sub-critical ball diffeomorphism and
concrete 2D active-regime witnesses live in `KineticBoltzmannLeader.lean` and
`KineticBoltzmannWitnesses.lean`.
-/

public section

namespace Papers.arxiv_2307_12044

open Filter MeasureTheory
open scoped RealInnerProductSpace Topology

local notation:max "Vel " d:max => EuclideanSpace ℝ (Fin d)
local notation:max "Phase " d:max => EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
local notation "BallS(" x ", " r ")" => SProd.sprod (Metric.closedBall x r) Set.univ
local notation "GainKer(" pV ", " J ", " f ", " l ", " lS ", " p ", " q ")" =>
  (J l (Prod.fst p) (Prod.fst q) (Prod.snd p, Prod.snd q))⁻¹ *
    f l (Prod.fst p, Prod.fst (pV l (Prod.fst p) (Prod.fst q) (Prod.snd p, Prod.snd q))) *
    f lS (Prod.fst q, Prod.snd (pV l (Prod.fst p) (Prod.fst q) (Prod.snd p, Prod.snd q)))
local notation "GainInd(" d ", " r ", " pV ", " J ", " f ", " ψ ", " l ", " lS ")" =>
  fun pq : Phase d × Phase d ↦ Set.indicator BallS(Prod.fst (Prod.fst pq),
    r (Prod.fst (Prod.fst pq)))
    (fun q ↦ GainKer(pV, J, f, l, lS, Prod.fst pq, q) * ψ (Prod.fst pq)) (Prod.snd pq)
local notation "LossInd(" d ", " r ", " f ", " ψ ", " l ", " lS ")" =>
  fun pq : Phase d × Phase d ↦ Set.indicator BallS(Prod.fst (Prod.fst pq),
    r (Prod.fst (Prod.fst pq)))
    (fun q ↦ f l (Prod.fst pq) * f lS q * ψ (Prod.fst pq)) (Prod.snd pq)
local notation "WeakGainInd(" d ", " P ", " α ", " r ", " f ", " ψ ", " l ", " lS ")" =>
  fun pq : Phase d × Phase d ↦ Set.indicator BallS(Prod.fst (Prod.fst pq),
    r (Prod.fst (Prod.fst pq)))
    (fun q ↦ ψ (Prod.fst (Prod.fst pq), binaryPostVel P α l (Prod.fst (Prod.fst pq)) (Prod.fst q)
      (Prod.snd (Prod.fst pq)) (Prod.snd q)) * f l (Prod.fst pq) * f lS q) (Prod.snd pq)

/-! ### Povzner–Boltzmann operator, gain-loss split, weak form, and Jacobian equivalence -/

section PovznerBoltzmannOperator
variable {d nSrc : ℕ}

section OpDefs
variable (P : SwarmParams d nSrc) (α η : ℝ) (rStar : Vel d → ℝ)
  (preVel : Fin 2 → Vel d → Vel d → Phase d → Phase d) (J : Fin 2 → Vel d → Vel d → Phase d → ℝ)
  (f : Fin 2 → Phase d → ℝ) (ψ : Phase d → ℝ) (lam : Fin 2) (p : Phase d)
/-- Strong Povzner–Boltzmann binary collision operator `Q_λ(f, f)(x, v)` (`eq:Bo`). -/
noncomputable def povznerBoltzmannOp : ℝ :=
  η * ∑ lamStar : Fin 2, ∫ q in BallS(p.1, rStar p.1),
    (GainKer(preVel, J, f, lam, lamStar, p, q) - f lam p * f lamStar q)
/-- Unfolding lemma for `povznerBoltzmannOp`. -/
theorem povznerBoltzmannOp_def : povznerBoltzmannOp η rStar preVel J f lam p =
    η * ∑ lamStar : Fin 2, ∫ q in BallS(p.1, rStar p.1),
      (GainKer(preVel, J, f, lam, lamStar, p, q) - f lam p * f lamStar q) := by rfl
/-- Gain part `Q^+_λ(f, f)(x, v)` of the Povzner–Boltzmann collision operator. -/
noncomputable def povznerBoltzmannGainOp : ℝ :=
  ∑ lamStar : Fin 2, ∫ q in BallS(p.1, rStar p.1), GainKer(preVel, J, f, lam, lamStar, p, q)
/-- Unfolding lemma for `povznerBoltzmannGainOp`. -/
theorem povznerBoltzmannGainOp_def : povznerBoltzmannGainOp rStar preVel J f lam p =
    ∑ lamStar : Fin 2, ∫ q in BallS(p.1, rStar p.1),
      GainKer(preVel, J, f, lam, lamStar, p, q) := by rfl
/-- Loss part `Q^-_λ(f, f)(x, v)` of the Povzner–Boltzmann collision operator. -/
noncomputable def povznerBoltzmannLossOp : ℝ :=
  ∑ lamStar : Fin 2, ∫ q in BallS(p.1, rStar p.1), f lam p * f lamStar q
/-- Unfolding lemma for `povznerBoltzmannLossOp`. -/
theorem povznerBoltzmannLossOp_def : povznerBoltzmannLossOp rStar f lam p =
    ∑ lamStar : Fin 2, ∫ q in BallS(p.1, rStar p.1), f lam p * f lamStar q := by rfl
/-- Weak Povzner–Boltzmann collision operator tested against `ψ`. -/
noncomputable def povznerBoltzmannWeakOp : ℝ :=
  η * ∑ lamStar : Fin 2, ∫ p, ∫ q in BallS(p.1, rStar p.1),
    (ψ (p.1, binaryPostVel P α lam p.1 q.1 p.2 q.2) - ψ p) * f lam p * f lamStar q
/-- Unfolding lemma for `povznerBoltzmannWeakOp`. -/
theorem povznerBoltzmannWeakOp_def : povznerBoltzmannWeakOp P α η rStar f ψ lam =
    η * ∑ lamStar : Fin 2, ∫ p, ∫ q in BallS(p.1, rStar p.1),
      (ψ (p.1, binaryPostVel P α lam p.1 q.1 p.2 q.2) - ψ p) * f lam p * f lamStar q := by rfl
@[simp, grind =] theorem povznerBoltzmannOp_zero_rate :
    povznerBoltzmannOp 0 rStar preVel J f lam p = 0 := by simp [povznerBoltzmannOp_def]
@[simp, grind =] theorem povznerBoltzmannOp_zero_density :
    povznerBoltzmannOp η rStar preVel J (fun _ _ ↦ 0) lam p = 0 := by simp [povznerBoltzmannOp_def]
@[simp, grind =] theorem povznerBoltzmannWeakOp_zero_rate :
    povznerBoltzmannWeakOp P α 0 rStar f ψ lam = 0 := by simp [povznerBoltzmannWeakOp_def]
/-- Weak collision mass conservation for any constant test function `ψ = c`. -/
theorem povznerBoltzmannWeakOp_const (c : ℝ) :
    povznerBoltzmannWeakOp P α η rStar f (fun _ ↦ c) lam = 0 := by simp [povznerBoltzmannWeakOp_def]
/-- Weak collision mass conservation (`ψ ≡ 1`). -/
theorem povznerBoltzmannWeakOp_one : povznerBoltzmannWeakOp P α η rStar f (fun _ ↦ 1) lam = 0 :=
  povznerBoltzmannWeakOp_const P α η rStar f lam 1
/-- Gain-loss decomposition of `povznerBoltzmannOp`. -/
theorem povznerBoltzmannOp_eq_gain_sub_loss
    (hGain : ∀ lS : Fin 2, IntegrableOn (fun q ↦ GainKer(preVel, J, f, lam, lS, p, q))
      BallS(p.1, rStar p.1))
    (hLoss : ∀ lS : Fin 2, IntegrableOn (fun q ↦ f lam p * f lS q) BallS(p.1, rStar p.1)) :
    povznerBoltzmannOp η rStar preVel J f lam p =
      η * (povznerBoltzmannGainOp rStar preVel J f lam p -
        povznerBoltzmannLossOp rStar f lam p) := by
  rw [povznerBoltzmannOp_def, povznerBoltzmannGainOp_def, povznerBoltzmannLossOp_def,
    ← Finset.sum_sub_distrib]; exact congrArg (η * ·)
    (Finset.sum_congr rfl fun l _ ↦ integral_sub (hGain l) (hLoss l))
end OpDefs

/-- Factoring the loss operator in terms of `kineticBallMass`. -/
theorem povznerBoltzmannLossOp_eq_ballMass_mul (rStar : Vel d → ℝ) {f : Fin 2 → Phase d → ℝ}
    (hf0 : Integrable (f 0)) (hf1 : Integrable (f 1)) (lam : Fin 2) (p : Phase d) :
    povznerBoltzmannLossOp rStar f lam p = kineticBallMass f p.1 (rStar p.1) * f lam p := by
  rw [povznerBoltzmannLossOp_def]; simp_rw [integral_const_mul]
  rw [← Finset.mul_sum, mul_comm, kineticBallMass_eq_sum hf0 hf1]

/-- Scaled gain-loss split for `η = 1 / ε` when `kineticBallMass f p.1 (rStar p.1) = ρStar`. -/
theorem povznerBoltzmannOp_scaled_eq_gain_sub_rhoStar (ε ρStar : ℝ) (rStar : Vel d → ℝ)
    (preVel : Fin 2 → Vel d → Vel d → Phase d → Phase d) (J : Fin 2 → Vel d → Vel d → Phase d → ℝ)
    {f : Fin 2 → Phase d → ℝ} (hf0 : Integrable (f 0)) (hf1 : Integrable (f 1))
    (lam : Fin 2) (p : Phase d)
    (hGain : ∀ lS : Fin 2, IntegrableOn (fun q ↦ GainKer(preVel, J, f, lam, lS, p, q))
      BallS(p.1, rStar p.1)) (hmass : kineticBallMass f p.1 (rStar p.1) = ρStar) :
    povznerBoltzmannOp (1 / ε) rStar preVel J f lam p =
      (1 / ε) * (povznerBoltzmannGainOp rStar preVel J f lam p - ρStar * f lam p) := by
  rw [povznerBoltzmannOp_eq_gain_sub_loss (1 / ε) rStar preVel J f lam p hGain fun lS ↦ by
    fin_cases lS <;> [exact hf0.integrableOn.const_mul _; exact hf1.integrableOn.const_mul _],
    povznerBoltzmannLossOp_eq_ballMass_mul rStar hf0 hf1 lam p, hmass]

private lemma measurePreserving_prod_reorder {d : ℕ} :
    MeasurePreserving (fun pq : Phase d × Phase d ↦ ((pq.1.1, pq.2.1), (pq.1.2, pq.2.2)))
      volume volume := by
  let μ := (volume : Measure (Vel d))
  rw [Measure.volume_eq_prod (Phase d) (Phase d), Measure.volume_eq_prod (Vel d) (Vel d)]
  exact ((measurePreserving_prodAssoc μ μ (μ.prod μ)).symm.comp ((MeasurePreserving.id μ).prod
    ((measurePreserving_prodAssoc μ μ μ).comp (((Measure.measurePreserving_swap (μ := μ)
      (ν := μ)).prod (MeasurePreserving.id μ)).comp
      (measurePreserving_prodAssoc μ μ μ).symm)))).comp
    (measurePreserving_prodAssoc μ μ (μ.prod μ))

private lemma integral_prod_reorder {d : ℕ} {F : Phase d × Phase d → ℝ} (hF : Integrable F) :
    ∫ p : Phase d, ∫ q : Phase d, F (p, q) =
      ∫ xx : Phase d, ∫ vv : Phase d, F ((xx.1, vv.1), (xx.2, vv.2)) := by
  let f : Phase d × Phase d → Phase d × Phase d := fun pq ↦ ((pq.1.1, pq.2.1), (pq.1.2, pq.2.2))
  have hm := measurePreserving_prod_reorder (d := d)
  let e : Phase d × Phase d ≃ᵐ Phase d × Phase d :=
    ⟨⟨f, f, fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl, fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl⟩, hm.measurable, hm.measurable⟩
  have hG : Integrable (fun pq : Phase d × Phase d ↦ F (f pq)) :=
    (hm.integrable_comp_emb e.measurableEmbedding).mpr hF
  rw [← integral_prod F hF, ← integral_prod _ hG]
  exact (hm.integral_comp e.measurableEmbedding F).symm

private lemma integral_sub_prod {d : ℕ} {A B : Phase d × Phase d → ℝ}
    (hA : Integrable A) (hB : Integrable B) :
    ∫ p : Phase d, ∫ q : Phase d, (A (p, q) - B (p, q)) =
      (∫ p : Phase d, ∫ q : Phase d, A (p, q)) - ∫ p : Phase d, ∫ q : Phase d, B (p, q) := by
  rw [← integral_sub hA.integral_prod_left hB.integral_prod_left]; refine integral_congr_ae ?_
  filter_upwards [hA.prod_right_ae, hB.prod_right_ae] with p h1 h2; exact integral_sub h1 h2

private lemma integral_ball_sub_eq {d : ℕ} (x : Vel d) (r : ℝ) (f g : Phase d → ℝ) :
    ∫ q in BallS(x, r), (f q - g q) =
      ∫ q, (BallS(x, r).indicator f q - BallS(x, r).indicator g q) := by
  rw [← integral_indicator (measurableSet_closedBall.prod MeasurableSet.univ)]
  congr 1; ext q; by_cases hq : q ∈ BallS(x, r) <;> simp [hq]

/-- Local-domain weak-strong Jacobian equivalence for `povznerBoltzmannOp` against `ψ`. -/
theorem integral_povznerBoltzmannOp_mul_eq_weakOp_on (P : SwarmParams d nSrc) (α η : ℝ)
    (rStar : Vel d → ℝ) (preVel : Fin 2 → Vel d → Vel d → Phase d → Phase d)
    (J : Fin 2 → Vel d → Vel d → Phase d → ℝ) (f : Fin 2 → Phase d → ℝ) (ψ : Phase d → ℝ)
    (lam : Fin 2) (U : Vel d → Vel d → Set (Phase d)) (hU : ∀ x y, MeasurableSet (U x y))
    (hInj : ∀ x y, Set.InjOn (binaryVelMap P α lam x y) (U x y))
    (hPre : ∀ x y, ∀ vv ∈ U x y, preVel lam x y (binaryVelMap P α lam x y vv) = vv)
    (hJ : ∀ x y, ∀ vv ∈ U x y, J lam x y (binaryVelMap P α lam x y vv) =
      |(fderiv ℝ (binaryVelMap P α lam x y) vv).det|)
    (hJnz : ∀ x y, ∀ vv ∈ U x y, |(fderiv ℝ (binaryVelMap P α lam x y) vv).det| ≠ 0)
    (hSuppPre : ∀ lS x y, y ∈ Metric.closedBall x (rStar x) →
      ∀ vv ∉ U x y, f lam (x, vv.1) * f lS (y, vv.2) = 0)
    (hSuppPost : ∀ lS x y, y ∈ Metric.closedBall x (rStar x) →
      ∀ ww ∉ binaryVelMap P α lam x y '' U x y, (J lam x y ww)⁻¹ *
        f lam (x, (preVel lam x y ww).1) * f lS (y, (preVel lam x y ww).2) = 0)
    (hGain : ∀ lS : Fin 2, Integrable (GainInd(d, rStar, preVel, J, f, ψ, lam, lS)))
    (hLoss : ∀ lS : Fin 2, Integrable (LossInd(d, rStar, f, ψ, lam, lS)))
    (hWeakGain : ∀ lS : Fin 2, Integrable (WeakGainInd(d, P, α, rStar, f, ψ, lam, lS))) :
    ∫ p, povznerBoltzmannOp η rStar preVel J f lam p * ψ p =
      povznerBoltzmannWeakOp P α η rStar f ψ lam := by
  let G : Fin 2 → Phase d × Phase d → ℝ := fun lS ↦ GainInd(d, rStar, preVel, J, f, ψ, lam, lS)
  let L : Fin 2 → Phase d × Phase d → ℝ := fun lS ↦ LossInd(d, rStar, f, ψ, lam, lS)
  let W : Fin 2 → Phase d × Phase d → ℝ := fun lS ↦ WeakGainInd(d, P, α, rStar, f, ψ, lam, lS)
  have hLHS : ∫ p, povznerBoltzmannOp η rStar preVel J f lam p * ψ p =
      η * ∑ lS : Fin 2, ((∫ p, ∫ q, G lS (p, q)) - ∫ p, ∫ q, L lS (p, q)) := by
    have hpt : ∀ p, povznerBoltzmannOp η rStar preVel J f lam p * ψ p =
        η * ∑ l : Fin 2, ∫ q, (G l (p, q) - L l (p, q)) := fun p ↦ by
      rw [povznerBoltzmannOp_def, mul_assoc, Finset.sum_mul]; refine congrArg (η * ·)
        (Finset.sum_congr rfl fun _ _ ↦ by
          rw [← integral_mul_const]; simp_rw [sub_mul]; exact integral_ball_sub_eq p.1 _ _ _)
    have hI l := ((hGain l).sub (hLoss l) : Integrable fun pq ↦ G l pq - L l pq).integral_prod_left
    simp_rw [hpt, integral_const_mul, Fin.sum_univ_two]; congr 1
    rw [integral_add (hI 0) (hI 1), integral_sub_prod (hGain 0) (hLoss 0),
      integral_sub_prod (hGain 1) (hLoss 1)]
  have hRHS : povznerBoltzmannWeakOp P α η rStar f ψ lam =
      η * ∑ lS : Fin 2, ((∫ p, ∫ q, W lS (p, q)) - ∫ p, ∫ q, L lS (p, q)) := by
    rw [povznerBoltzmannWeakOp_def]; refine congrArg (η * ·) (Finset.sum_congr rfl fun l _ ↦ ?_)
    simp_rw [sub_mul, show ∀ p q, ψ p * f lam p * f l q = f lam p * f l q * ψ p from
      fun _ _ ↦ by ring, integral_ball_sub_eq]; exact integral_sub_prod (hWeakGain l) (hLoss l)
  rw [hLHS, hRHS]; refine congrArg (η * ·) (Finset.sum_congr rfl fun lS _ ↦ ?_); congr 1
  rw [integral_prod_reorder (hGain lS : Integrable (G lS)),
    integral_prod_reorder (hWeakGain lS : Integrable (W lS))]
  refine integral_congr_ae (Eventually.of_forall fun xx ↦ ?_); dsimp only
  let T := binaryVelMap P α lam xx.1 xx.2; let S := U xx.1 xx.2
  let g₁ : Phase d → ℝ := fun ww ↦ G lS ((xx.1, ww.1), (xx.2, ww.2))
  let w₁ : Phase d → ℝ := fun vv ↦ W lS ((xx.1, vv.1), (xx.2, vv.2))
  by_cases hx : xx.2 ∈ Metric.closedBall xx.1 (rStar xx.1)
  · have hmem : ∀ w : Vel d, (xx.2, w) ∈ BallS(xx.1, rStar xx.1) := fun _ ↦ ⟨hx, trivial⟩
    calc ∫ ww, g₁ ww
        = ∫ ww in T '' S, g₁ ww := (setIntegral_eq_integral_of_forall_compl_eq_zero fun ww hww ↦ by
          dsimp only [g₁, G]; rw [Set.indicator_of_mem (hmem ww.2)]
          dsimp only; rw [hSuppPost lS xx.1 xx.2 hx ww hww, zero_mul]).symm
      _ = ∫ vv in S, |(fderiv ℝ T vv).det| * g₁ (T vv) := by
          rw [Measure.volume_eq_prod (Vel d) (Vel d), integral_image_eq_integral_abs_det_fderiv_smul
            ((volume : Measure (Vel d)).prod volume) (hU xx.1 xx.2) (fun vv _ ↦
              (differentiable_binaryVelMap P α lam xx.1 xx.2 vv).hasFDerivAt.hasFDerivWithinAt)
            (hInj xx.1 xx.2) g₁, ← Measure.volume_eq_prod]; simp only [smul_eq_mul]; rfl
      _ = ∫ vv in S, w₁ vv := setIntegral_congr_fun (hU xx.1 xx.2) fun vv hvv ↦ by
          dsimp only [g₁, w₁, G, W, T]
          rw [Set.indicator_of_mem (hmem (T vv).2), Set.indicator_of_mem (hmem vv.2),
            binaryVelMap_fst, binaryVelMap_snd]; dsimp only
          rw [← binaryVelMap_def P α lam xx.1 xx.2 vv, hPre xx.1 xx.2 vv hvv, hJ xx.1 xx.2 vv hvv,
            ← mul_assoc, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (hJnz xx.1 xx.2 vv hvv),
            one_mul]; ring
      _ = ∫ vv, w₁ vv := setIntegral_eq_integral_of_forall_compl_eq_zero fun vv hvv ↦ by
          dsimp only [w₁, W]; rw [Set.indicator_of_mem (hmem vv.2)]
          dsimp only; rw [mul_assoc, hSuppPre lS xx.1 xx.2 hx vv hvv, mul_zero]
  · have hnot : ∀ w : Vel d, (xx.2, w) ∉ BallS(xx.1, rStar xx.1) := fun _ h ↦ hx h.1
    have hg0 : ∀ ww : Phase d, g₁ ww = 0 := fun ww ↦ Set.indicator_of_notMem (hnot ww.2) _
    have hw0 : ∀ vv : Phase d, w₁ vv = 0 := fun vv ↦ Set.indicator_of_notMem (hnot vv.2) _
    change ∫ ww, g₁ ww = ∫ vv, w₁ vv; simp only [hg0, hw0]

/-- Weak-strong Jacobian equivalence for `povznerBoltzmannOp` against test function `ψ`. -/
theorem integral_povznerBoltzmannOp_mul_eq_weakOp (P : SwarmParams d nSrc) (α η : ℝ)
    (rStar : Vel d → ℝ) (preVel : Fin 2 → Vel d → Vel d → Phase d → Phase d)
    (J : Fin 2 → Vel d → Vel d → Phase d → ℝ) (f : Fin 2 → Phase d → ℝ) (ψ : Phase d → ℝ)
    (lam : Fin 2) (hBij : ∀ x xStar, Function.Bijective (binaryVelMap P α lam x xStar))
    (hPre : ∀ x xStar vv, preVel lam x xStar (binaryVelMap P α lam x xStar vv) = vv)
    (hJ : ∀ x xStar vv, J lam x xStar (binaryVelMap P α lam x xStar vv) =
      |(fderiv ℝ (binaryVelMap P α lam x xStar) vv).det|)
    (hJnz : ∀ x xStar vv, |(fderiv ℝ (binaryVelMap P α lam x xStar) vv).det| ≠ 0)
    (hGain : ∀ lS : Fin 2, Integrable (GainInd(d, rStar, preVel, J, f, ψ, lam, lS)))
    (hLoss : ∀ lS : Fin 2, Integrable (LossInd(d, rStar, f, ψ, lam, lS)))
    (hWeakGain : ∀ lS : Fin 2, Integrable (WeakGainInd(d, P, α, rStar, f, ψ, lam, lS))) :
    ∫ p, povznerBoltzmannOp η rStar preVel J f lam p * ψ p =
      povznerBoltzmannWeakOp P α η rStar f ψ lam :=
  integral_povznerBoltzmannOp_mul_eq_weakOp_on P α η rStar preVel J f ψ lam
    (fun _ _ ↦ Set.univ) (fun _ _ ↦ MeasurableSet.univ)
    (fun x y ↦ (hBij x y).injective.injOn) (fun x y vv _ ↦ hPre x y vv)
    (fun x y vv _ ↦ hJ x y vv) (fun x y vv _ ↦ hJnz x y vv)
    (fun _ _ _ _ _ h ↦ (h trivial).elim) (fun _ x y _ _ h ↦
      (h (by rw [Set.image_univ, (hBij x y).surjective.range_eq]; trivial)).elim)
    hGain hLoss hWeakGain

/-- Follower (`lam = 0`) specialization of the weak-strong Jacobian equivalence. -/
theorem integral_povznerBoltzmannOp_mul_eq_weakOp_zero {P : SwarmParams d nSrc} {α : ℝ}
    (hα : 1 - α * P.cAli ≠ 0) (η : ℝ) (rStar : Vel d → ℝ) (f : Fin 2 → Phase d → ℝ)
    (ψ : Phase d → ℝ)
    (hGain : ∀ lS : Fin 2, Integrable (GainInd(d, rStar, fun _ ↦ binaryPreVelZero P α,
      fun _ _ _ _ ↦ |1 - α * P.cAli| ^ d, f, ψ, 0, lS)))
    (hLoss : ∀ lS : Fin 2, Integrable (LossInd(d, rStar, f, ψ, 0, lS)))
    (hWeakGain : ∀ lS : Fin 2, Integrable (WeakGainInd(d, P, α, rStar, f, ψ, 0, lS))) :
    ∫ p, povznerBoltzmannOp η rStar (fun _ ↦ binaryPreVelZero P α)
        (fun _ _ _ _ ↦ |1 - α * P.cAli| ^ d) f 0 p * ψ p =
      povznerBoltzmannWeakOp P α η rStar f ψ 0 :=
  integral_povznerBoltzmannOp_mul_eq_weakOp P α η rStar _ _ f ψ 0
    (binaryVelMap_zero_bijective hα) (binaryPreVelZero_binaryVelMap hα)
    (fun x y vv ↦ (abs_det_fderiv_binaryVelMap_zero P α x y vv).symm) (fun _ _ _ ↦ by
      rw [abs_det_fderiv_binaryVelMap_zero]; exact pow_ne_zero d (abs_ne_zero.mpr hα))
    hGain hLoss hWeakGain
end PovznerBoltzmannOperator

/-! ### Strong/weak Povzner–Boltzmann PDE solutions and total mass conservation -/

section KineticEquation
variable {d nSrc : ℕ}

section EqDefs
variable (P : SwarmParams d nSrc) (α η : ℝ) (rStar : ℝ → Vel d → ℝ)
  (preVel : Fin 2 → Vel d → Vel d → Phase d → Phase d) (J : Fin 2 → Vel d → Vel d → Phase d → ℝ)
  (πFL πLF : ℝ → Phase d → ℝ) (f : ℝ → Fin 2 → Phase d → ℝ)
/-- Strong solution predicate for the Povzner–Boltzmann kinetic equation (`eq:boltz_lin`). -/
def IsPovznerBoltzmannSolution : Prop :=
  ∀ lam t x v, HasDerivAt (fun s ↦ f s lam (x, v)) (-(fderiv ℝ (fun y ↦ f t lam (y, v)) x v) +
    transitionOp (πFL t) (πLF t) (f t) lam (x, v) +
    povznerBoltzmannOp η (rStar t) preVel J (f t) lam (x, v)) t
/-- Unfolding lemma for `IsPovznerBoltzmannSolution`. -/
theorem isPovznerBoltzmannSolution_def : IsPovznerBoltzmannSolution η rStar preVel J πFL πLF f ↔
    ∀ lam t x v, HasDerivAt (fun s ↦ f s lam (x, v)) (-(fderiv ℝ (fun y ↦ f t lam (y, v)) x v) +
      transitionOp (πFL t) (πLF t) (f t) lam (x, v) +
      povznerBoltzmannOp η (rStar t) preVel J (f t) lam (x, v)) t := by rfl
/-- Weak solution predicate for the Povzner–Boltzmann kinetic equation (`eq:boltz_weak_0`). -/
def IsPovznerBoltzmannWeakSolution (ψ : Phase d → ℝ) : Prop :=
  ∀ lam t, (∫ p, (deriv (fun s ↦ f s lam p) t + fderiv ℝ (fun y ↦ f t lam (y, p.2)) p.1 p.2) *
    ψ p) - (∫ p, transitionOp (πFL t) (πLF t) (f t) lam p * ψ p) =
    povznerBoltzmannWeakOp P α η (rStar t) (f t) ψ lam
/-- Unfolding lemma for `IsPovznerBoltzmannWeakSolution`. -/
theorem isPovznerBoltzmannWeakSolution_def (ψ : Phase d → ℝ) :
    IsPovznerBoltzmannWeakSolution P α η rStar πFL πLF f ψ ↔
      ∀ lam t, (∫ p, (deriv (fun s ↦ f s lam p) t + fderiv ℝ (fun y ↦ f t lam (y, p.2)) p.1 p.2) *
        ψ p) - (∫ p, transitionOp (πFL t) (πLF t) (f t) lam p * ψ p) =
        povznerBoltzmannWeakOp P α η (rStar t) (f t) ψ lam := by rfl
end EqDefs

private lemma integrable_fderiv_fst_apply {g : Phase d → ℝ}
    (hg : ContDiff ℝ 1 g) (hsupp : HasCompactSupport g) :
    Integrable (fun p : Phase d ↦ fderiv ℝ (fun y ↦ g (y, p.2)) p.1 p.2) := by
  rw [show (fun p : Phase d ↦ fderiv ℝ (fun y ↦ g (y, p.2)) p.1 p.2) =
      fun p : Phase d ↦ fderiv ℝ g p (p.2, 0) from funext fun p ↦ by
    have hp : HasFDerivAt (fun y : Vel d ↦ (y, p.2)) ((ContinuousLinearMap.id ℝ _).prod 0) p.1 :=
      (hasFDerivAt_id (𝕜 := ℝ) p.1).prodMk (hasFDerivAt_const (𝕜 := ℝ) p.2 p.1)
    change (fderiv ℝ (g ∘ fun y ↦ (y, p.2)) p.1) p.2 = (fderiv ℝ g p) (p.2, 0)
    rw [((hg.differentiable one_ne_zero p).hasFDerivAt.comp p.1 hp).fderiv]; simp]
  exact ((hg.continuous_fderiv one_ne_zero).clm_apply (continuous_snd.prodMk
    continuous_const)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact hsupp fun p hp ↦ by
      by_contra hn; exact (Function.mem_support.mp hp) (by
        rw [fderiv_of_notMem_tsupport ℝ hn, zero_apply]))

private lemma integral_fderiv_fst_apply_eq_zero {g : Phase d → ℝ}
    (hg : ContDiff ℝ 1 g) (hsupp : HasCompactSupport g) :
    ∫ p : Phase d, fderiv ℝ (fun y ↦ g (y, p.2)) p.1 p.2 = 0 := by
  have hint := integrable_fderiv_fst_apply hg hsupp
  rw [Measure.volume_eq_prod (Vel d) (Vel d)] at hint ⊢; rw [integral_prod_symm _ hint]
  exact integral_eq_zero_of_ae (Eventually.of_forall fun v ↦
    TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport
      (hg.comp (contDiff_id.prodMk contDiff_const))
      (HasCompactSupport.of_support_subset_isCompact (hsupp.image continuous_fst) fun y hy ↦
        ⟨(y, v), subset_tsupport g (Function.mem_support.mp hy), rfl⟩) v)

private lemma integrable_povznerBoltzmannOp (η : ℝ) (rStar : Vel d → ℝ)
    (preVel : Fin 2 → Vel d → Vel d → Phase d → Phase d)
    (J : Fin 2 → Vel d → Vel d → Phase d → ℝ) (g : Fin 2 → Phase d → ℝ) (lam : Fin 2)
    (hGain : ∀ lS, Integrable (fun pq : Phase d × Phase d ↦ BallS(pq.1.1, rStar pq.1.1).indicator
      (fun q ↦ GainKer(preVel, J, g, lam, lS, pq.1, q)) pq.2))
    (hLoss : ∀ lS, Integrable (fun pq : Phase d × Phase d ↦
      BallS(pq.1.1, rStar pq.1.1).indicator (fun q ↦ g lam pq.1 * g lS q) pq.2)) :
    Integrable (povznerBoltzmannOp η rStar preVel J g lam) := by
  let D : Fin 2 → Phase d × Phase d → ℝ := fun lS pq ↦
    BallS(pq.1.1, rStar pq.1.1).indicator (fun q ↦ GainKer(preVel, J, g, lam, lS, pq.1, q)) pq.2 -
    BallS(pq.1.1, rStar pq.1.1).indicator (fun q ↦ g lam pq.1 * g lS q) pq.2
  rw [show povznerBoltzmannOp η rStar preVel J g lam = fun p ↦ η * ((∫ q, D 0 (p, q)) +
      ∫ q, D 1 (p, q)) from funext fun p ↦ by rw [povznerBoltzmannOp_def, Fin.sum_univ_two,
    integral_ball_sub_eq p.1 (rStar p.1), integral_ball_sub_eq p.1 (rStar p.1)]]
  exact (((hGain 0).sub (hLoss 0) : Integrable (D 0)).integral_prod_left.add
    ((hGain 1).sub (hLoss 1) : Integrable (D 1)).integral_prod_left).const_mul η

section StrongWeakAndConservation
variable (P : SwarmParams d nSrc) (α η : ℝ) (rStar : ℝ → Vel d → ℝ)
  (preVel : Fin 2 → Vel d → Vel d → Phase d → Phase d) (J : Fin 2 → Vel d → Vel d → Phase d → ℝ)
  (πFL πLF : ℝ → Phase d → ℝ) (f : ℝ → Fin 2 → Phase d → ℝ)
  (hSol : IsPovznerBoltzmannSolution η rStar preVel J πFL πLF f)
include hSol

/-- Strong solution `IsPovznerBoltzmannSolution` implies `IsPovznerBoltzmannWeakSolution` on
local measurable invertibility domains `U t lam x y`. -/
theorem isPovznerBoltzmannWeakSolution_of_isPovznerBoltzmannSolution (ψ : Phase d → ℝ)
    (U : ℝ → Fin 2 → Vel d → Vel d → Set (Phase d))
    (hU : ∀ t lam x y, MeasurableSet (U t lam x y))
    (hInj : ∀ t lam x y, Set.InjOn (binaryVelMap P α lam x y) (U t lam x y))
    (hPre : ∀ t lam x y, ∀ vv ∈ U t lam x y, preVel lam x y (binaryVelMap P α lam x y vv) = vv)
    (hJ : ∀ t lam x y, ∀ vv ∈ U t lam x y, J lam x y (binaryVelMap P α lam x y vv) =
      |(fderiv ℝ (binaryVelMap P α lam x y) vv).det|)
    (hJnz : ∀ t lam x y, ∀ vv ∈ U t lam x y, |(fderiv ℝ (binaryVelMap P α lam x y) vv).det| ≠ 0)
    (hSuppPre : ∀ t lam lS x y, y ∈ Metric.closedBall x (rStar t x) →
      ∀ vv ∉ U t lam x y, f t lam (x, vv.1) * f t lS (y, vv.2) = 0)
    (hSuppPost : ∀ t lam lS x y, y ∈ Metric.closedBall x (rStar t x) →
      ∀ ww ∉ binaryVelMap P α lam x y '' U t lam x y, (J lam x y ww)⁻¹ *
        f t lam (x, (preVel lam x y ww).1) * f t lS (y, (preVel lam x y ww).2) = 0)
    (hTrans : ∀ lam t, Integrable fun p ↦ transitionOp (πFL t) (πLF t) (f t) lam p * ψ p)
    (hColl : ∀ lam t, Integrable fun p ↦ povznerBoltzmannOp η (rStar t) preVel J (f t) lam p * ψ p)
    (hGain : ∀ lam t lS, Integrable (GainInd(d, rStar t, preVel, J, f t, ψ, lam, lS)))
    (hLoss : ∀ lam t lS, Integrable (LossInd(d, rStar t, f t, ψ, lam, lS)))
    (hWeakGain : ∀ lam t lS, Integrable (WeakGainInd(d, P, α, rStar t, f t, ψ, lam, lS))) :
    IsPovznerBoltzmannWeakSolution P α η rStar πFL πLF f ψ := by
  intro lam t
  have hderiv : ∀ p : Phase d, (deriv (fun s ↦ f s lam p) t +
      fderiv ℝ (fun y ↦ f t lam (y, p.2)) p.1 p.2) * ψ p = transitionOp (πFL t) (πLF t) (f t)
      lam p * ψ p + povznerBoltzmannOp η (rStar t) preVel J (f t) lam p * ψ p :=
    fun p ↦ by rw [(hSol lam t p.1 p.2).deriv]; ring
  simp_rw [hderiv, integral_add (hTrans lam t) (hColl lam t), add_sub_cancel_left]
  exact integral_povznerBoltzmannOp_mul_eq_weakOp_on P α η (rStar t) preVel J (f t) ψ lam
    (U t lam) (hU t lam) (hInj t lam) (hPre t lam) (hJ t lam) (hJnz t lam)
    (hSuppPre t lam) (hSuppPost t lam) (hGain lam t) (hLoss lam t) (hWeakGain lam t)

/-- Total mass conservation for strong solutions of the Povzner–Boltzmann equation at time `t`
under local measurable velocity invertibility domains `U lam x y`. -/
theorem hasDerivAt_totalMass_eq_zero_of_povznerBoltzmann (t : ℝ)
    (U : Fin 2 → Vel d → Vel d → Set (Phase d)) (hU : ∀ lam x y, MeasurableSet (U lam x y))
    (hInj : ∀ lam x y, Set.InjOn (binaryVelMap P α lam x y) (U lam x y))
    (hPre : ∀ lam x y, ∀ vv ∈ U lam x y, preVel lam x y (binaryVelMap P α lam x y vv) = vv)
    (hJ : ∀ lam x y, ∀ vv ∈ U lam x y, J lam x y (binaryVelMap P α lam x y vv) =
      |(fderiv ℝ (binaryVelMap P α lam x y) vv).det|)
    (hJnz : ∀ lam x y, ∀ vv ∈ U lam x y, |(fderiv ℝ (binaryVelMap P α lam x y) vv).det| ≠ 0)
    (hSuppPre : ∀ lam lS x y, y ∈ Metric.closedBall x (rStar t x) →
      ∀ vv ∉ U lam x y, f t lam (x, vv.1) * f t lS (y, vv.2) = 0)
    (hSuppPost : ∀ lam lS x y, y ∈ Metric.closedBall x (rStar t x) →
      ∀ ww ∉ binaryVelMap P α lam x y '' U lam x y, (J lam x y ww)⁻¹ *
        f t lam (x, (preVel lam x y ww).1) * f t lS (y, (preVel lam x y ww).2) = 0)
    (hC1 : ∀ lam, ContDiff ℝ 1 (f t lam)) (hSupp : ∀ lam, HasCompactSupport (f t lam))
    (hMeas : ∀ lam, ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (f s lam))
    (hTransInt : ∀ lam, Integrable (transitionOp (πFL t) (πLF t) (f t) lam))
    (hGain : ∀ lam lS, Integrable (fun pq : Phase d × Phase d ↦ BallS(pq.1.1,
      rStar t pq.1.1).indicator (fun q ↦ GainKer(preVel, J, f t, lam, lS, pq.1, q)) pq.2))
    (hLoss : ∀ lam lS, Integrable (fun pq : Phase d × Phase d ↦
      BallS(pq.1.1, rStar t pq.1.1).indicator (fun q ↦ f t lam pq.1 * f t lS q) pq.2))
    (hBound : ∀ lam, ∃ (s₀ : Set ℝ) (bound : Phase d → ℝ), s₀ ∈ 𝓝 t ∧ Integrable bound ∧
      ∀ s ∈ s₀, ∀ p, ‖-(fderiv ℝ (fun y ↦ f s lam (y, p.2)) p.1 p.2) + transitionOp (πFL s)
        (πLF s) (f s) lam p + povznerBoltzmannOp η (rStar s) preVel J (f s) lam p‖ ≤ bound p) :
    HasDerivAt (fun s ↦ labelMass (f s) 0 + labelMass (f s) 1) 0 t := by
  have hMass : ∀ lam : Fin 2, HasDerivAt (fun s ↦ labelMass (f s) lam)
      (∫ p, transitionOp (πFL t) (πLF t) (f t) lam p) t := fun lam ↦ by
    obtain ⟨s₀, bound, hs₀, hboundInt, hboundLe⟩ := hBound lam
    have hFd : Integrable (fun p : Phase d ↦ -(fderiv ℝ (fun y ↦ f t lam (y, p.2)) p.1 p.2)) :=
      (integrable_fderiv_fst_apply (hC1 lam) (hSupp lam)).neg
    have hQInt := integrable_povznerBoltzmannOp η (rStar t) preVel J (f t) lam (hGain lam)
      (hLoss lam)
    have hQ0 : ∫ p, povznerBoltzmannOp η (rStar t) preVel J (f t) lam p = 0 := by
      rw [← mul_one (∫ p, _), ← integral_mul_const, integral_povznerBoltzmannOp_mul_eq_weakOp_on
        P α η (rStar t) preVel J (f t) (fun _ ↦ 1) lam (U lam) (hU lam) (hInj lam) (hPre lam)
        (hJ lam) (hJnz lam) (hSuppPre lam) (hSuppPost lam)
        (fun lS ↦ by simpa only [mul_one] using hGain lam lS)
        (fun lS ↦ by simpa only [mul_one] using hLoss lam lS)
        (fun lS ↦ by simpa only [one_mul] using hLoss lam lS),
        povznerBoltzmannWeakOp_one]
    have hsumI : ∫ p, (-(fderiv ℝ (fun y ↦ f t lam (y, p.2)) p.1 p.2) + transitionOp (πFL t)
        (πLF t) (f t) lam p + povznerBoltzmannOp η (rStar t) preVel J (f t) lam p) =
        ∫ p, transitionOp (πFL t) (πLF t) (f t) lam p := by
      have h1 := integral_add (hFd.add (hTransInt lam)) hQInt
      have h2 := integral_add hFd (hTransInt lam); simp only [Pi.add_apply] at h1 h2
      rw [h1, h2, integral_neg, integral_fderiv_fst_apply_eq_zero (hC1 lam) (hSupp lam), neg_zero,
        hQ0, zero_add, add_zero]
    rw [← hsumI]
    simpa only [labelMass_def] using (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs₀
      (hMeas lam) ((hC1 lam).continuous.integrable_of_hasCompactSupport (hSupp lam))
      ((hFd.add (hTransInt lam)).add hQInt).aestronglyMeasurable
      (Eventually.of_forall fun p s hs ↦ hboundLe s hs p) hboundInt
      (Eventually.of_forall fun p s _ ↦ hSol lam s p.1 p.2)).2
  have hsum := (hMass 0).add (hMass 1); rwa [integral_transitionOp_zero_add_one] at hsum

/-- Global total mass constancy along solutions of the Povzner–Boltzmann kinetic equation under
local measurable velocity invertibility domains `U t lam x y`. -/
theorem totalMass_eq_init_of_povznerBoltzmann (U : ℝ → Fin 2 → Vel d → Vel d → Set (Phase d))
    (hU : ∀ t lam x y, MeasurableSet (U t lam x y))
    (hInj : ∀ t lam x y, Set.InjOn (binaryVelMap P α lam x y) (U t lam x y))
    (hPre : ∀ t lam x y, ∀ vv ∈ U t lam x y, preVel lam x y (binaryVelMap P α lam x y vv) = vv)
    (hJ : ∀ t lam x y, ∀ vv ∈ U t lam x y, J lam x y (binaryVelMap P α lam x y vv) =
      |(fderiv ℝ (binaryVelMap P α lam x y) vv).det|)
    (hJnz : ∀ t lam x y, ∀ vv ∈ U t lam x y, |(fderiv ℝ (binaryVelMap P α lam x y) vv).det| ≠ 0)
    (hSuppPre : ∀ t lam lS x y, y ∈ Metric.closedBall x (rStar t x) →
      ∀ vv ∉ U t lam x y, f t lam (x, vv.1) * f t lS (y, vv.2) = 0)
    (hSuppPost : ∀ t lam lS x y, y ∈ Metric.closedBall x (rStar t x) →
      ∀ ww ∉ binaryVelMap P α lam x y '' U t lam x y, (J lam x y ww)⁻¹ *
        f t lam (x, (preVel lam x y ww).1) * f t lS (y, (preVel lam x y ww).2) = 0)
    (hC1 : ∀ t lam, ContDiff ℝ 1 (f t lam)) (hSupp : ∀ t lam, HasCompactSupport (f t lam))
    (hMeas : ∀ t lam, ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (f s lam))
    (hTransInt : ∀ t lam, Integrable (transitionOp (πFL t) (πLF t) (f t) lam))
    (hGain : ∀ t lam lS, Integrable (fun pq : Phase d × Phase d ↦ BallS(pq.1.1,
      rStar t pq.1.1).indicator (fun q ↦ GainKer(preVel, J, f t, lam, lS, pq.1, q)) pq.2))
    (hLoss : ∀ t lam lS, Integrable (fun pq : Phase d × Phase d ↦
      BallS(pq.1.1, rStar t pq.1.1).indicator (fun q ↦ f t lam pq.1 * f t lS q) pq.2))
    (hBound : ∀ t lam, ∃ (s₀ : Set ℝ) (bound : Phase d → ℝ), s₀ ∈ 𝓝 t ∧ Integrable bound ∧
      ∀ s ∈ s₀, ∀ p, ‖-(fderiv ℝ (fun y ↦ f s lam (y, p.2)) p.1 p.2) + transitionOp (πFL s)
        (πLF s) (f s) lam p + povznerBoltzmannOp η (rStar s) preVel J (f s) lam p‖ ≤ bound p)
    (t : ℝ) : labelMass (f t) 0 + labelMass (f t) 1 = labelMass (f 0) 0 + labelMass (f 0) 1 := by
  have hd : ∀ s, HasDerivAt (fun u ↦ labelMass (f u) 0 + labelMass (f u) 1) 0 s := fun s ↦
    hasDerivAt_totalMass_eq_zero_of_povznerBoltzmann P α η rStar preVel J πFL πLF f hSol s
      (U s) (hU s) (hInj s) (hPre s) (hJ s) (hJnz s) (hSuppPre s) (hSuppPost s)
      (hC1 s) (hSupp s) (hMeas s) (hTransInt s) (hGain s) (hLoss s) (hBound s)
  exact is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0
end StrongWeakAndConservation
end KineticEquation

/-! ### Concrete 2D non-vacuity witnesses -/

section Witnesses
/-- Concrete nonzero spatially homogeneous stationary witness of `IsPovznerBoltzmannSolution`
at detailed balance (`πFL = πLF = 1`) and `α = 0`. -/
theorem isPovznerBoltzmannSolution_stationary_witness (η : ℝ) (rStar : ℝ → Vel 2 → ℝ) :
    IsPovznerBoltzmannSolution η rStar (fun _ _ _ vv ↦ vv) (fun _ _ _ _ ↦ 1)
      (fun _ _ ↦ 1) (fun _ _ ↦ 1) (fun _ _ p ↦ Real.exp (-‖p.2‖ ^ 2)) := by
  intro lam t x v
  have h1 : fderiv ℝ (fun y : Vel 2 ↦ Real.exp (-‖v‖ ^ 2)) x v = 0 := by simp
  have h2 : transitionOp (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ))
      (fun _ p ↦ Real.exp (-‖p.2‖ ^ 2)) lam (x, v) = 0 := by fin_cases lam <;> simp
  have h3 : povznerBoltzmannOp η (rStar t) (fun _ _ _ vv ↦ vv) (fun _ _ _ _ ↦ 1)
      (fun _ p ↦ Real.exp (-‖p.2‖ ^ 2)) lam (x, v) = 0 := by simp [povznerBoltzmannOp_def]
  rw [h1, h2, h3, neg_zero, zero_add, zero_add]; exact hasDerivAt_const t _
end Witnesses
end Papers.arxiv_2307_12044
