module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Giacomo Albi and Federica Ferrarese, "Kinetic description of swarming dynamics with topological
interaction and transient leaders", arXiv:2307.12044 (2023), https://arxiv.org/abs/2307.12044.
Original paper copyright (c) 2023 Giacomo Albi and Federica Ferrarese, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2307_12044/README.md. -/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Papers.arxiv_2307_12044.Defs
public import Papers.arxiv_2307_12044.KineticBoltzmann
public import Papers.arxiv_2307_12044.LeaderTransition
public import Papers.arxiv_2307_12044.TopologicalRadius
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.IntermediateValue

/-!
# Leader Binary Velocity Local Diffeomorphism (`arXiv:2307.12044`)

Non-global invertibility of the cubic leader binary velocity map (`lam = 1`), local sub-critical
ball diffeomorphism and Borel-measurable pre-collision velocity/Jacobian maps (`binaryPreVelOneOn`,
`binaryJacOneOn`), and leader weak-strong Povzner–Boltzmann equivalence
(`integral_povznerBoltzmannOp_mul_eq_weakOp_one`) (`AF_arxiv.tex`: 289–315, 628–634). Concrete 2D
active-regime non-vacuity witnesses live in `KineticBoltzmannWitnesses.lean`.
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

/-! ### Leader binary velocity map: non-global invertibility and sub-critical ball diffeomorphism -/

section LeaderVelocityMap
variable {d nSrc : ℕ}

/-- Position-dependent velocity shift for a leader binary interaction (`lam = 1`). -/
noncomputable def leaderShift (P : SwarmParams d nSrc) (α : ℝ) (x xStar : Vel d) : Vel d :=
  α • (repulsionForce P.cRep x xStar +
    (sourceForce P.cSrc P.rBar P.eps P.sources x + centreForce P.cCtr P.rUnder P.eps P.xCenter x))

/-- Purely radial cubic velocity map `v ↦ (1 + α c_V (s - ‖v‖²)) v` of a leader interaction. -/
noncomputable def leaderRadialMap (cV s α : ℝ) (v : Vel d) : Vel d :=
  (1 + α * cV * (s - ‖v‖ ^ 2)) • v

/-- Unfolding lemma for `leaderRadialMap`. -/
theorem leaderRadialMap_def (cV s α : ℝ) (v : Vel d) :
    leaderRadialMap cV s α v = (1 + α * cV * (s - ‖v‖ ^ 2)) • v := by rfl

/-- Decomposition of leader post-interaction velocity into `leaderShift` and `leaderRadialMap`. -/
theorem binaryPostVel_one_eq_shift_add_radial (P : SwarmParams d nSrc) (α : ℝ)
    (x xStar v vStar : Vel d) : binaryPostVel P α 1 x xStar v vStar =
      leaderShift P α x xStar + leaderRadialMap P.cV P.s α v := by
  rw [binaryPostVel_one, leaderShift, leaderRadialMap, selfPropulsion_def]
  simp only [smul_add, add_smul, one_smul, smul_smul, mul_assoc]; abel

/-- In any active leader regime (`1 ≤ d`, `0 < α`, `0 < P.cV`, `0 ≤ P.s`), the cubic leader
binary velocity map `binaryVelMap P α 1 x xStar` is never globally injective. -/
theorem not_injective_binaryVelMap_one (hd : 1 ≤ d) {P : SwarmParams d nSrc} {α : ℝ}
    (hα : 0 < α) (hcV : 0 < P.cV) (hs : 0 ≤ P.s) (x xStar : Vel d) :
    ¬ Function.Injective (binaryVelMap P α 1 x xStar) := by
  intro hinj; let e₀ : Vel d := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have hpos : 0 < α * P.cV := mul_pos hα hcV; have hnum : 0 < 1 + α * P.cV * P.s := by nlinarith
  let r : ℝ := Real.sqrt ((1 + α * P.cV * P.s) / (α * P.cV))
  have hr : 0 < r := Real.sqrt_pos.mpr (div_pos hnum hpos)
  have hrad : leaderRadialMap P.cV P.s α (r • e₀) = 0 := by
    rw [leaderRadialMap, norm_smul, Real.norm_of_nonneg hr.le, show ‖e₀‖ = 1 by simp [e₀], mul_one,
      Real.sq_sqrt (div_pos hnum hpos).le, show 1 + α * P.cV * (P.s - (1 + α * P.cV * P.s) /
        (α * P.cV)) = 0 by field_simp [hpos.ne']; ring, zero_smul]
  have heq : binaryVelMap P α 1 x xStar (r • e₀, 0) = binaryVelMap P α 1 x xStar (0, 0) := by
    simp only [binaryVelMap_def, binaryPostVel_one_eq_shift_add_radial, hrad]
    simp [leaderRadialMap]
  have hv0 : r • e₀ = (0 : Vel d) := congrArg Prod.fst (hinj heq)
  linarith [show r = 0 by
    simpa [norm_smul, Real.norm_of_nonneg hr.le, e₀] using congrArg norm hv0]

/-- In any active leader regime (`1 ≤ d`, `0 < α`, `0 < P.cV`, `0 ≤ P.s`), the Jacobian
determinant of `binaryVelMap P α 1 x xStar` vanishes on the critical speed sphere. -/
theorem exists_det_fderiv_binaryVelMap_one_eq_zero (hd : 1 ≤ d) {P : SwarmParams d nSrc} {α : ℝ}
    (hα : 0 < α) (hcV : 0 < P.cV) (hs : 0 ≤ P.s) (x xStar : Vel d) :
    ∃ vv : Phase d, (fderiv ℝ (binaryVelMap P α 1 x xStar) vv).det = 0 := by
  let e₀ : Vel d := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have hpos : 0 < 3 * (α * P.cV) := by positivity
  have hnum : 0 < 1 + α * P.cV * P.s := by nlinarith
  refine ⟨(Real.sqrt ((1 + α * P.cV * P.s) / (3 * (α * P.cV))) • e₀, 0), ?_⟩
  rw [det_fderiv_binaryVelMap_one hd, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    show ‖e₀‖ = 1 by simp [e₀], mul_one, Real.sq_sqrt (div_pos hnum hpos).le, show 1 + α * P.cV *
      (P.s - 3 * ((1 + α * P.cV * P.s) / (3 * (α * P.cV)))) = 0 by field_simp [hpos.ne']; ring,
    mul_zero]

/-- Injectivity of `leaderRadialMap cV s α` on the sub-critical closed ball `closedBall 0 R`. -/
theorem leaderRadialMap_injOn_closedBall {cV s α R : ℝ} (hbc : 0 ≤ α * cV) (hR0 : 0 ≤ R)
    (hR : 3 * α * cV * R ^ 2 < 1 + α * cV * s) :
    Set.InjOn (leaderRadialMap cV s α) (Metric.closedBall (0 : Vel d) R) := by
  intro v₁ hv₁ v₂ hv₂ heq
  have hn₁ : ‖v₁‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hv₁
  have hn₂ : ‖v₂‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hv₂
  set a : ℝ := 1 + α * cV * s; set b : ℝ := α * cV
  have hsq₁ : ‖v₁‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg v₁]
  have hsq₂ : ‖v₂‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg v₂]
  have hR' : 3 * b * R ^ 2 < a := by dsimp [a, b]; linarith
  have hc₁ : 0 < a - b * ‖v₁‖ ^ 2 := by nlinarith [sq_nonneg R]
  have hc₂ : 0 < a - b * ‖v₂‖ ^ 2 := by nlinarith [sq_nonneg R]
  have heq' : (a - b * ‖v₁‖ ^ 2) • v₁ = (a - b * ‖v₂‖ ^ 2) • v₂ := by
    simpa [leaderRadialMap, a, b, mul_sub, add_sub_assoc] using heq
  have hnorm : (a - b * ‖v₁‖ ^ 2) * ‖v₁‖ = (a - b * ‖v₂‖ ^ 2) * ‖v₂‖ := by
    simpa [norm_smul, Real.norm_of_nonneg hc₁.le, Real.norm_of_nonneg hc₂.le] using
      congrArg norm heq'
  have hpos : 0 < a - b * (‖v₁‖ ^ 2 + ‖v₁‖ * ‖v₂‖ + ‖v₂‖ ^ 2) := by
    have h3 : ‖v₁‖ ^ 2 + ‖v₁‖ * ‖v₂‖ + ‖v₂‖ ^ 2 ≤ 3 * R ^ 2 := by
      nlinarith [norm_nonneg v₁, norm_nonneg v₂]
    nlinarith
  have hnEq : ‖v₁‖ = ‖v₂‖ := sub_eq_zero.mp ((mul_eq_zero.mp (by linarith :
    (‖v₁‖ - ‖v₂‖) * (a - b * (‖v₁‖ ^ 2 + ‖v₁‖ * ‖v₂‖ + ‖v₂‖ ^ 2)) = 0)).resolve_right hpos.ne')
  rw [hnEq] at heq'; exact smul_right_injective (Vel d) hc₂.ne' heq'

/-- Injectivity of `binaryVelMap P α 1 x xStar` on `closedBall 0 R ×ˢ Set.univ`. -/
theorem binaryVelMap_one_injOn_closedBall (P : SwarmParams d nSrc) {α R : ℝ}
    (hbc : 0 ≤ α * P.cV) (hR0 : 0 ≤ R) (hR : 3 * α * P.cV * R ^ 2 < 1 + α * P.cV * P.s)
    (x xStar : Vel d) :
    Set.InjOn (binaryVelMap P α 1 x xStar) (Metric.closedBall (0 : Vel d) R ×ˢ Set.univ) := by
  intro v₁ h₁ v₂ h₂ heq
  have hfst : leaderShift P α x xStar + leaderRadialMap P.cV P.s α v₁.1 =
      leaderShift P α x xStar + leaderRadialMap P.cV P.s α v₂.1 := by
    simpa [binaryVelMap_fst, binaryPostVel_one_eq_shift_add_radial] using congrArg Prod.fst heq
  refine Prod.ext (leaderRadialMap_injOn_closedBall hbc hR0 hR h₁.1 h₂.1 (add_left_cancel hfst)) ?_
  simpa [binaryVelMap_def] using congrArg Prod.snd heq

/-- Uniform positive lower bound on the leader Jacobian determinant on `closedBall 0 R ×ˢ univ`. -/
theorem det_fderiv_binaryVelMap_one_ge_of_mem_closedBall (hd : 1 ≤ d) (P : SwarmParams d nSrc)
    {α R : ℝ} (hbc : 0 ≤ α * P.cV) (hR : 3 * α * P.cV * R ^ 2 < 1 + α * P.cV * P.s)
    (x xStar : Vel d) {vv : Phase d} (hvv : vv ∈ Metric.closedBall (0 : Vel d) R ×ˢ Set.univ) :
    (1 + α * P.cV * (P.s - 3 * R ^ 2)) ^ d ≤ (fderiv ℝ (binaryVelMap P α 1 x xStar) vv).det := by
  have hn : ‖vv.1‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hvv.1
  have hn2 : ‖vv.1‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg vv.1]
  set c₀ : ℝ := 1 + α * P.cV * (P.s - 3 * R ^ 2); have hc₀ : 0 < c₀ := by dsimp [c₀]; linarith
  have h1 : c₀ ≤ 1 + α * P.cV * (P.s - 3 * ‖vv.1‖ ^ 2) := by dsimp [c₀]; nlinarith
  have h2 : c₀ ≤ 1 + α * P.cV * (P.s - ‖vv.1‖ ^ 2) := by nlinarith [sq_nonneg ‖vv.1‖]
  rw [det_fderiv_binaryVelMap_one hd, show c₀ ^ d = c₀ ^ (d - 1) * c₀ by
    nth_rw 1 [← Nat.sub_add_cancel hd]; rw [pow_succ]]
  exact mul_le_mul (pow_le_pow_left₀ hc₀.le h2 _) h1 hc₀.le (pow_nonneg (hc₀.le.trans h2) _)

/-- Strict positivity of the leader Jacobian determinant on `closedBall 0 R ×ˢ Set.univ`. -/
theorem det_fderiv_binaryVelMap_one_pos_of_mem_closedBall (hd : 1 ≤ d) (P : SwarmParams d nSrc)
    {α R : ℝ} (hbc : 0 ≤ α * P.cV) (hR : 3 * α * P.cV * R ^ 2 < 1 + α * P.cV * P.s)
    (x xStar : Vel d) {vv : Phase d} (hvv : vv ∈ Metric.closedBall (0 : Vel d) R ×ˢ Set.univ) :
    0 < (fderiv ℝ (binaryVelMap P α 1 x xStar) vv).det :=
  lt_of_lt_of_le (pow_pos (by linarith) d)
    (det_fderiv_binaryVelMap_one_ge_of_mem_closedBall hd P hbc hR x xStar hvv)

/-- Exact image of `closedBall 0 R` under `leaderRadialMap cV s α` in the sub-critical regime. -/
theorem leaderRadialMap_image_closedBall {cV s α R : ℝ} (hbc : 0 ≤ α * cV) (hR0 : 0 ≤ R)
    (hR : 3 * α * cV * R ^ 2 < 1 + α * cV * s) :
    leaderRadialMap cV s α '' Metric.closedBall (0 : Vel d) R =
      Metric.closedBall (0 : Vel d) ((1 + α * cV * (s - R ^ 2)) * R) := by
  let φ : ℝ → ℝ := fun r ↦ (1 + α * cV * (s - r ^ 2)) * r
  ext w; constructor
  · rintro ⟨v, hv, rfl⟩
    have hn : ‖v‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hv
    have hsq : ‖v‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg v]
    have hR' : 3 * (α * cV) * R ^ 2 < 1 + α * cV * s := by linarith
    have hc : 0 ≤ 1 + α * cV * (s - ‖v‖ ^ 2) := by nlinarith [sq_nonneg R]
    simp only [Metric.mem_closedBall, dist_zero_right, leaderRadialMap, norm_smul,
      Real.norm_of_nonneg hc]
    have hpos : 0 < (1 + α * cV * s) - (α * cV) * (‖v‖ ^ 2 + ‖v‖ * R + R ^ 2) := by
      have h3 : ‖v‖ ^ 2 + ‖v‖ * R + R ^ 2 ≤ 3 * R ^ 2 := by nlinarith [norm_nonneg v]
      nlinarith
    have : φ R - φ ‖v‖ =
        (R - ‖v‖) * ((1 + α * cV * s) - (α * cV) * (‖v‖ ^ 2 + ‖v‖ * R + R ^ 2)) := by
      dsimp [φ]; ring
    dsimp [φ] at this; nlinarith
  · intro hw
    have hwR : ‖w‖ ≤ φ R := by simpa [Metric.mem_closedBall, dist_zero_right, φ] using hw
    have hφ0 : φ 0 ≤ ‖w‖ := by simp [φ, norm_nonneg]
    obtain ⟨r, hrIcc, hrEq⟩ :=
      intermediate_value_Icc hR0 (by fun_prop : ContinuousOn φ _) ⟨hφ0, hwR⟩
    by_cases hw0 : w = 0
    · exact ⟨0, Metric.mem_closedBall_self hR0, by simp [hw0, leaderRadialMap]⟩
    · have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      refine ⟨(r / ‖w‖) • w, ?_, ?_⟩
      · simpa [Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (div_nonneg hrIcc.1 hwpos.le),
          div_mul_cancel₀ _ hwpos.ne'] using hrIcc.2
      · dsimp only [φ] at hrEq
        rw [leaderRadialMap, norm_smul, Real.norm_of_nonneg (div_nonneg hrIcc.1 hwpos.le),
          div_mul_cancel₀ _ hwpos.ne', smul_smul, ← mul_div_assoc, hrEq, div_self hwpos.ne',
          one_smul]

/-- Exact image of `closedBall 0 R ×ˢ Set.univ` under `binaryVelMap P α 1 x xStar`. -/
theorem binaryVelMap_one_image_closedBall (P : SwarmParams d nSrc) {α R : ℝ}
    (hbc : 0 ≤ α * P.cV) (hR0 : 0 ≤ R) (hR : 3 * α * P.cV * R ^ 2 < 1 + α * P.cV * P.s)
    (x xStar : Vel d) :
    binaryVelMap P α 1 x xStar '' (Metric.closedBall (0 : Vel d) R ×ˢ Set.univ) =
      Metric.closedBall (leaderShift P α x xStar)
        ((1 + α * P.cV * (P.s - R ^ 2)) * R) ×ˢ Set.univ := by
  ext ⟨w, wStar⟩
  simp only [Set.mem_image, Set.mem_prod, Set.mem_univ, and_true, Prod.exists, binaryVelMap_def,
    Prod.mk.injEq, binaryPostVel_one_eq_shift_add_radial, exists_eq_right_right]
  rw [show (∃ a ∈ Metric.closedBall (0 : Vel d) R, leaderShift P α x xStar +
      leaderRadialMap P.cV P.s α a = w) ↔ w - leaderShift P α x xStar ∈
      leaderRadialMap P.cV P.s α '' Metric.closedBall (0 : Vel d) R from
      ⟨fun ⟨a, ha, h⟩ ↦ ⟨a, ha, by rw [← h]; abel⟩, fun ⟨a, ha, h⟩ ↦ ⟨a, ha, by rw [h]; abel⟩⟩,
    leaderRadialMap_image_closedBall hbc hR0 hR]; simp [Metric.mem_closedBall, dist_eq_norm]

/-- Local inverse of `leaderRadialMap cV s α` on `closedBall 0 R'`, with exterior norm `R + 1`. -/
noncomputable def leaderRadialInv (hd : 1 ≤ d) (cV s α R : ℝ) (w : Vel d) : Vel d := by
  classical
  exact if w ∈ Metric.closedBall (0 : Vel d) ((1 + α * cV * (s - R ^ 2)) * R) then
    Function.invFunOn (leaderRadialMap cV s α) (Metric.closedBall (0 : Vel d) R) w
  else (R + 1) • EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)

/-- Local measurable pre-collision velocity map for leaders (`lam = 1`) on `closedBall 0 R`. -/
noncomputable def binaryPreVelOneOn (hd : 1 ≤ d) (P : SwarmParams d nSrc) (α R : ℝ)
    (x xStar : Vel d) (ww : Phase d) : Phase d :=
  (leaderRadialInv hd P.cV P.s α R (ww.1 - leaderShift P α x xStar), ww.2)

@[simp, grind =] theorem binaryPreVelOneOn_snd (hd : 1 ≤ d) (P : SwarmParams d nSrc) (α R : ℝ)
    (x xStar : Vel d) (ww : Phase d) : (binaryPreVelOneOn hd P α R x xStar ww).2 = ww.2 := by rfl

/-- Local measurable Jacobian factor for leaders (`lam = 1`) on `closedBall 0 R`. -/
noncomputable def binaryJacOneOn (hd : 1 ≤ d) (P : SwarmParams d nSrc) (α R : ℝ)
    (x xStar : Vel d) (ww : Phase d) : ℝ := by
  classical
  exact if ww.1 - leaderShift P α x xStar ∈
      Metric.closedBall (0 : Vel d) ((1 + α * P.cV * (P.s - R ^ 2)) * R) then
    let v := leaderRadialInv hd P.cV P.s α R (ww.1 - leaderShift P α x xStar)
    |(1 + α * P.cV * (P.s - ‖v‖ ^ 2)) ^ (d - 1) * (1 + α * P.cV * (P.s - 3 * ‖v‖ ^ 2))|
  else 1

private lemma leaderRadialInv_leaderRadialMap (hd : 1 ≤ d) {cV s α R : ℝ} (hbc : 0 ≤ α * cV)
    (hR0 : 0 ≤ R) (hR : 3 * α * cV * R ^ 2 < 1 + α * cV * s) {v : Vel d}
    (hv : v ∈ Metric.closedBall (0 : Vel d) R) :
    leaderRadialInv hd cV s α R (leaderRadialMap cV s α v) = v := by
  classical
  have hmem : leaderRadialMap cV s α v ∈
      Metric.closedBall (0 : Vel d) ((1 + α * cV * (s - R ^ 2)) * R) := by
    rw [← leaderRadialMap_image_closedBall hbc hR0 hR]
    exact ⟨v, hv, rfl⟩
  rw [leaderRadialInv, ite_eq_left_iff.mpr fun h ↦ (h hmem).elim]
  exact leaderRadialMap_injOn_closedBall hbc hR0 hR (Function.invFunOn_mem ⟨v, hv, rfl⟩) hv
    (Function.invFunOn_eq ⟨v, hv, rfl⟩)

/-- Joint Borel measurability of `leaderShift`. -/
theorem measurable_leaderShift (P : SwarmParams d nSrc) (α : ℝ) :
    Measurable (fun xx : Vel d × Vel d ↦ leaderShift P α xx.1 xx.2) := by
  have hdx : Measurable (fun xx : Vel d × Vel d ↦ xx.2 - xx.1) := measurable_snd.sub measurable_fst
  have hrep : Measurable (fun xx : Vel d × Vel d ↦ repulsionForce P.cRep xx.1 xx.2) := by
    simp_rw [repulsionForce_def]
    exact (measurable_const.div ((continuous_pow 2).measurable.comp
      (continuous_norm.measurable.comp hdx))).smul hdx
  have hsub : ∀ c : Vel d, Measurable (fun x : Vel d ↦ c - x) :=
    fun c ↦ (continuous_const.sub continuous_id).measurable
  have hsig : ∀ (r : ℝ) (c : Vel d),
      Measurable (fun x : Vel d ↦ perceptionSigmoid ‖c - x‖ r P.eps) :=
    fun r c ↦ by
      simp_rw [perceptionSigmoid_def]
      exact (measurable_const.add (Real.continuous_exp.measurable.comp
        (((continuous_norm.measurable.comp (hsub c)).sub measurable_const).div_const P.eps))).inv
  have hsrc : Measurable (fun x : Vel d ↦ sourceForce P.cSrc P.rBar P.eps P.sources x) := by
    simp_rw [sourceForce_def]
    exact (Finset.measurable_sum Finset.univ fun k _ ↦ ((hsig P.rBar (P.sources k)).div
      (continuous_norm.measurable.comp (hsub (P.sources k)))).smul (hsub (P.sources k))).const_smul
      P.cSrc
  have hctr : Measurable (fun x : Vel d ↦ centreForce P.cCtr P.rUnder P.eps P.xCenter x) := by
    simp_rw [centreForce_def]
    exact ((measurable_const.mul (measurable_const.sub (hsig P.rUnder P.xCenter))).div
      (continuous_norm.measurable.comp (hsub P.xCenter))).smul (hsub P.xCenter)
  exact (hrep.add ((hsrc.comp measurable_fst).add (hctr.comp measurable_fst))).const_smul α

/-- Global Borel measurability of `leaderRadialInv` in the sub-critical regime. -/
theorem measurable_leaderRadialInv (hd : 1 ≤ d) {cV s α R : ℝ} (hbc : 0 ≤ α * cV)
    (hR0 : 0 ≤ R) (hR : 3 * α * cV * R ^ 2 < 1 + α * cV * s) :
    Measurable (leaderRadialInv hd cV s α R : Vel d → Vel d) := by
  let K : Set (Vel d) := Metric.closedBall 0 R
  let K' : Set (Vel d) := Metric.closedBall 0 ((1 + α * cV * (s - R ^ 2)) * R)
  have hImg := leaderRadialMap_image_closedBall (d := d) hbc hR0 hR
  have hContMap : Continuous (leaderRadialMap cV s α : Vel d → Vel d) := by
    unfold leaderRadialMap; fun_prop
  let fK : K → K' := fun x ↦
    ⟨leaderRadialMap cV s α x.1, by dsimp only [K']; rw [← hImg]; exact ⟨x.1, x.2, rfl⟩⟩
  have hfK_bij : Function.Bijective fK :=
    ⟨fun a b h ↦ Subtype.ext (leaderRadialMap_injOn_closedBall hbc hR0 hR a.2 b.2
        (congrArg Subtype.val h)),
     fun y ↦ by
       have hy : y.1 ∈ leaderRadialMap cV s α '' K := by rw [hImg]; exact y.2
       obtain ⟨x, hx, hfx⟩ := hy
       exact ⟨⟨x, hx⟩, Subtype.ext hfx⟩⟩
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 R)
  let hHomeo : K ≃ₜ K' := ((hContMap.comp continuous_subtype_val).subtype_mk
    _).homeoOfEquivCompactToT2 (f := Equiv.ofBijective fK hfK_bij)
  have hCont : Continuous (fun y : K' ↦ leaderRadialInv hd cV s α R y.1) :=
    (continuous_subtype_val.comp hHomeo.symm.continuous).congr fun y ↦ by
      change (hHomeo.symm y).1 = leaderRadialInv hd cV s α R y.1
      have hval : leaderRadialMap cV s α (hHomeo.symm y).1 = y.1 :=
        congrArg Subtype.val (hHomeo.apply_symm_apply y)
      rw [← hval, leaderRadialInv_leaderRadialMap hd hbc hR0 hR (hHomeo.symm y).2]
  have hK' : MeasurableSet K' := measurableSet_closedBall
  intro t ht; let vOut : Vel d := (R + 1) • EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have hpre : leaderRadialInv hd cV s α R ⁻¹' t =
      (Subtype.val '' ((fun y : K' ↦ leaderRadialInv hd cV s α R y.1) ⁻¹' t)) ∪
        (K'ᶜ ∩ {w : Vel d | vOut ∈ t}) := by
    ext w; by_cases hmem : w ∈ K'
    · exact ⟨fun hw ↦ Or.inl ⟨⟨w, hmem⟩, hw, rfl⟩,
        fun h ↦ h.elim (fun ⟨⟨_, _⟩, hw, he⟩ ↦ he ▸ hw) fun ⟨hc, _⟩ ↦ (hc hmem).elim⟩
    · have hnot : w ∉ Metric.closedBall (0 : Vel d) ((1 + α * cV * (s - R ^ 2)) * R) := hmem
      classical
      simp [Set.mem_preimage, leaderRadialInv, hnot, hmem, vOut]
  rw [hpre]
  exact ((MeasurableEmbedding.subtype_coe hK').measurableSet_image.mpr (hCont.measurable ht)).union
    (hK'.compl.inter (MeasurableSet.const _))

section LeaderLocalInv
variable (hd : 1 ≤ d) (P : SwarmParams d nSrc) {α R : ℝ}
  (hbc : 0 ≤ α * P.cV) (hR0 : 0 ≤ R) (hR : 3 * α * P.cV * R ^ 2 < 1 + α * P.cV * P.s)
include hbc hR0 hR

/-- Left-inverse property of `binaryPreVelOneOn` on `closedBall 0 R ×ˢ Set.univ`. -/
theorem binaryPreVelOneOn_binaryVelMap (x xStar : Vel d) {vv : Phase d}
    (hvv : vv ∈ Metric.closedBall (0 : Vel d) R ×ˢ Set.univ) :
    binaryPreVelOneOn hd P α R x xStar (binaryVelMap P α 1 x xStar vv) = vv := by
  ext i
  · simp only [binaryPreVelOneOn, binaryVelMap_fst, binaryPostVel_one_eq_shift_add_radial,
      add_sub_cancel_left]; rw [leaderRadialInv_leaderRadialMap hd hbc hR0 hR hvv.1]
  · simp [binaryPreVelOneOn]

/-- Exact Jacobian identity for `binaryJacOneOn` on `closedBall 0 R ×ˢ Set.univ`. -/
theorem binaryJacOneOn_binaryVelMap (x xStar : Vel d) {vv : Phase d}
    (hvv : vv ∈ Metric.closedBall (0 : Vel d) R ×ˢ Set.univ) :
    binaryJacOneOn hd P α R x xStar (binaryVelMap P α 1 x xStar vv) =
      |(fderiv ℝ (binaryVelMap P α 1 x xStar) vv).det| := by
  classical
  have hmem : leaderRadialMap P.cV P.s α vv.1 ∈
      Metric.closedBall (0 : Vel d) ((1 + α * P.cV * (P.s - R ^ 2)) * R) := by
    rw [← leaderRadialMap_image_closedBall hbc hR0 hR]
    exact ⟨vv.1, hvv.1, rfl⟩
  rw [binaryJacOneOn, binaryVelMap_fst, binaryPostVel_one_eq_shift_add_radial,
    add_sub_cancel_left, ite_eq_left_iff.mpr fun h ↦ (h hmem).elim,
    leaderRadialInv_leaderRadialMap hd hbc hR0 hR hvv.1, det_fderiv_binaryVelMap_one hd]

/-- Exterior velocities outside the image of `closedBall 0 R ×ˢ univ` map to speed `> R`. -/
theorem norm_binaryPreVelOneOn_fst_gt_of_notMem (x xStar : Vel d) {ww : Phase d}
    (hww : ww ∉ binaryVelMap P α 1 x xStar '' (Metric.closedBall (0 : Vel d) R ×ˢ Set.univ)) :
    R < ‖(binaryPreVelOneOn hd P α R x xStar ww).1‖ := by
  classical
  have hnot : ww.1 - leaderShift P α x xStar ∉
      Metric.closedBall (0 : Vel d) ((1 + α * P.cV * (P.s - R ^ 2)) * R) := fun hmem ↦ hww <| by
    rw [binaryVelMap_one_image_closedBall P hbc hR0 hR]
    exact ⟨by simpa [Metric.mem_closedBall, dist_eq_norm] using hmem, trivial⟩
  rw [binaryPreVelOneOn, leaderRadialInv, ite_eq_right_iff.mpr fun h ↦ (hnot h).elim,
    norm_smul, Real.norm_of_nonneg (by linarith)]; simp

/-- Uniform positive lower bound on `binaryJacOneOn` over all of `Phase d`. -/
theorem binaryJacOneOn_pos_lower_bound (x xStar : Vel d) (ww : Phase d) :
    min 1 ((1 + α * P.cV * (P.s - 3 * R ^ 2)) ^ d) ≤ binaryJacOneOn hd P α R x xStar ww := by
  classical
  rw [binaryJacOneOn]; split_ifs with hmem
  · have hvMem : leaderRadialInv hd P.cV P.s α R (ww.1 - leaderShift P α x xStar) ∈
        Metric.closedBall (0 : Vel d) R := by
      rw [leaderRadialInv, ite_eq_left_iff.mpr fun h ↦ (h hmem).elim]
      have hmem' : ww.1 - leaderShift P α x xStar ∈
          leaderRadialMap P.cV P.s α '' Metric.closedBall (0 : Vel d) R := by
        rwa [leaderRadialMap_image_closedBall hbc hR0 hR]
      exact Function.invFunOn_mem hmem'
    have hge := det_fderiv_binaryVelMap_one_ge_of_mem_closedBall hd P hbc hR x xStar
      (vv := (leaderRadialInv hd P.cV P.s α R (ww.1 - leaderShift P α x xStar), ww.2))
      ⟨hvMem, trivial⟩
    rw [det_fderiv_binaryVelMap_one hd] at hge
    exact (min_le_right _ _).trans (hge.trans (le_abs_self _))
  · exact min_le_left _ _

/-- Joint Borel measurability of `binaryPreVelOneOn` on `Phase d × Phase d`. -/
theorem measurable_binaryPreVelOneOn : Measurable (fun pq : Phase d × Phase d ↦
    binaryPreVelOneOn hd P α R pq.1.1 pq.2.1 (pq.1.2, pq.2.2)) :=
  ((measurable_leaderRadialInv hd hbc hR0 hR).comp (measurable_fst.snd.sub
    ((measurable_leaderShift P α).comp (measurable_fst.fst.prodMk measurable_snd.fst)))).prodMk
    measurable_snd.snd

/-- Joint Borel measurability of `binaryJacOneOn` on `Phase d × Phase d`. -/
theorem measurable_binaryJacOneOn : Measurable (fun pq : Phase d × Phase d ↦
    binaryJacOneOn hd P α R pq.1.1 pq.2.1 (pq.1.2, pq.2.2)) := by
  have hdiff : Measurable (fun pq : Phase d × Phase d ↦ pq.1.2 - leaderShift P α pq.1.1 pq.2.1) :=
    measurable_fst.snd.sub
      ((measurable_leaderShift P α).comp (measurable_fst.fst.prodMk measurable_snd.fst))
  have hnorm2 : Measurable (fun pq : Phase d × Phase d ↦
      ‖leaderRadialInv hd P.cV P.s α R (pq.1.2 - leaderShift P α pq.1.1 pq.2.1)‖ ^ 2) :=
    (continuous_pow 2).measurable.comp
      (continuous_norm.measurable.comp ((measurable_leaderRadialInv hd hbc hR0 hR).comp hdiff))
  exact Measurable.ite (hdiff measurableSet_closedBall)
    (continuous_abs.measurable.comp ((((measurable_const.sub hnorm2).const_mul (α * P.cV)).const_add
      1).pow_const (d - 1) |>.mul (((measurable_const.sub (hnorm2.const_mul 3)).const_mul
      (α * P.cV)).const_add 1))) measurable_const
end LeaderLocalInv

/-- Leader (`lam = 1`) specialization of the weak-strong Jacobian equivalence on `‖v‖ ≤ R`. -/
theorem integral_povznerBoltzmannOp_mul_eq_weakOp_one (hd : 1 ≤ d) {P : SwarmParams d nSrc}
    {α R : ℝ} (hbc : 0 ≤ α * P.cV) (hR0 : 0 ≤ R) (hR : 3 * α * P.cV * R ^ 2 < 1 + α * P.cV * P.s)
    (η : ℝ) (rStar : Vel d → ℝ) (f : Fin 2 → Phase d → ℝ) (ψ : Phase d → ℝ)
    (hSupp : ∀ x v, R < ‖v‖ → f 1 (x, v) = 0)
    (hGain : ∀ lS : Fin 2, Integrable (GainInd(d, rStar, fun _ ↦ binaryPreVelOneOn hd P α R,
      fun _ ↦ binaryJacOneOn hd P α R, f, ψ, 1, lS)))
    (hLoss : ∀ lS : Fin 2, Integrable (LossInd(d, rStar, f, ψ, 1, lS)))
    (hWeakGain : ∀ lS : Fin 2, Integrable (WeakGainInd(d, P, α, rStar, f, ψ, 1, lS))) :
    ∫ p, povznerBoltzmannOp η rStar (fun _ ↦ binaryPreVelOneOn hd P α R)
        (fun _ ↦ binaryJacOneOn hd P α R) f 1 p * ψ p =
      povznerBoltzmannWeakOp P α η rStar f ψ 1 :=
  integral_povznerBoltzmannOp_mul_eq_weakOp_on P α η rStar _ _ f ψ 1
    (fun _ _ ↦ Metric.closedBall (0 : Vel d) R ×ˢ Set.univ)
    (fun _ _ ↦ measurableSet_closedBall.prod MeasurableSet.univ)
    (fun x y ↦ binaryVelMap_one_injOn_closedBall P hbc hR0 hR x y)
    (fun x y _ hvv ↦ binaryPreVelOneOn_binaryVelMap hd P hbc hR0 hR x y hvv)
    (fun x y _ hvv ↦ binaryJacOneOn_binaryVelMap hd P hbc hR0 hR x y hvv)
    (fun x y _ hvv ↦ abs_ne_zero.mpr
      (det_fderiv_binaryVelMap_one_pos_of_mem_closedBall hd P hbc hR x y hvv).ne')
    (fun _ x _ _ vv hvv ↦ by rw [hSupp x vv.1 (by simpa [Set.mem_prod, Metric.mem_closedBall,
      dist_zero_right, not_le] using hvv), zero_mul])
    (fun _ x y _ ww hww ↦ by
      rw [hSupp x _ (norm_binaryPreVelOneOn_fst_gt_of_notMem hd P hbc hR0 hR x y hww),
        mul_zero, zero_mul]) hGain hLoss hWeakGain
end LeaderVelocityMap

end Papers.arxiv_2307_12044
