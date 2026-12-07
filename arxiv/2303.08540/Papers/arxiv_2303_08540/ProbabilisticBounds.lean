module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marta Zagorowska, Paola Falugi, Edward
   O'Dwyer, Eric C. Kerrigan, "Automatic scenario generation for efficient solution of robust
   optimal control problems", arXiv:2303.08540 (v3), https://arxiv.org/abs/2303.08540, DOI:
   https://doi.org/10.1002/rnc.7038. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Probability.ConditionalProbability
public import Papers.arxiv_2303_08540.ProblemFormulation

import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# Lebesgue Volume Bounds and Probabilistic Dependence on Scenario Count

This module formalizes Section 3.5.2 and Theorem 3.5 (`\label{thm:DependenceonH}`,
Equations (33)–(40)) of Marta Zagorowska, Paola Falugi, Edward O'Dwyer, and Eric C. Kerrigan,
*Automatic scenario generation for efficient solution of robust optimal control problems*,
International Journal of Robust and Nonlinear Control (`arXiv:2303.08540v3`,
DOI `10.1002/rnc.7038`), under standard Lean axioms:

- Euclidean unit-ball volume constant $\kappa(n_g) = \pi^{n_g / 2} / \Gamma(n_g / 2 + 1)$
  (`unitBallVolConst`) and exact Lebesgue volumes of closed $\ell^2$ balls in `Vec n_g`
  (`volume_closedBall_eq_unitBallVolConst`, `volume_real_closedBall_eq_unitBallVolConst`).
- Constraint-space balls $\mathbb{S}_{k,\delta}^i = \mathbb{Q}_k \cap \overline{B}(c_i, \delta)$
  (`constraintBall`), finite unions $\mathbb{S}_{k,\delta}$ (`constraintBallUnion`),
  uniform probability $\mathrm{Vol}(\mathbb{Q}_k \cap A) / \mathrm{Vol}(\mathbb{Q}_k)$
  (`uniformProb`) bridged to Mathlib's conditional probability measure
  `ProbabilityTheory.cond volume Q` (`uniformProb_eq_cond_real`), and two-sided volume bounds
  (`volume_constraintBallUnion_bounds`).
- Distinct attained stage-$k$ constraint values (`RobustControlProblem.distinctConstraintValues`),
  collision strict cardinality reduction (`card_distinctConstraintValues_lt_of_collision`),
  explicit event equivalence `sdiff_constraintBallUnion_eq_forall_gt`, two-sided violation
  probability bounds (`thm_dependenceOnH`, `thm_dependenceOnH_normalized`), and minimum-scenario
  threshold equivalence (`minScenarios_bound_iff`).
- Concrete non-vacuity instantiation on `twoStageBenchmark`
  (`twoStageBenchmark_probabilisticBounds_witness`).
-/

public section

namespace Papers.arxiv_2303_08540

open Set MeasureTheory ProbabilityTheory
open scoped BigOperators Topology ENNReal

/-! ### 1. Euclidean Ball Volume Constant and Closed-Ball Lebesgue Volume -/

section BallVolume

/-- Euclidean unit-ball volume constant $\kappa(n_g) = \pi^{n_g / 2} / \Gamma(n_g / 2 + 1)$. -/
noncomputable def unitBallVolConst (n_g : ℕ) : ℝ :=
  Real.pi ^ ((n_g : ℝ) / 2) / Real.Gamma ((n_g : ℝ) / 2 + 1)

/-- Definitional unfolding of `unitBallVolConst`. -/
theorem unitBallVolConst_def (n_g : ℕ) :
    unitBallVolConst n_g = Real.pi ^ ((n_g : ℝ) / 2) / Real.Gamma ((n_g : ℝ) / 2 + 1) := by
  unfold unitBallVolConst; rfl

/-- Positivity of `unitBallVolConst n_g` for every $n_g \in \mathbb{N}$. -/
theorem unitBallVolConst_pos (n_g : ℕ) : 0 < unitBallVolConst n_g := by
  rw [unitBallVolConst_def]
  exact div_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos (by positivity))

private lemma sqrt_pi_pow_eq_rpow (n_g : ℕ) :
    (√Real.pi) ^ n_g = Real.pi ^ ((n_g : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
  congr 1
  ring

/-- Extended-real Lebesgue measure of a closed Euclidean ball of radius $\delta \ge 0$ in
`Vec n_g` ($n_g > 0$) in terms of `unitBallVolConst n_g`. -/
theorem volume_closedBall_eq_unitBallVolConst {n_g : ℕ} (hng : 0 < n_g)
    (c : Vec n_g) {δ : ℝ} (hδ : 0 ≤ δ) :
    volume (Metric.closedBall c δ) = ENNReal.ofReal (unitBallVolConst n_g * δ ^ n_g) := by
  have : Nonempty (Fin n_g) := Fin.pos_iff_nonempty.mp hng
  rw [EuclideanSpace.volume_closedBall, Fintype.card_fin, sqrt_pi_pow_eq_rpow,
    ← unitBallVolConst_def, ← ENNReal.ofReal_pow hδ,
    ← ENNReal.ofReal_mul (pow_nonneg hδ n_g), mul_comm]

/-- Real-valued Lebesgue volume of a closed Euclidean ball of radius $\delta \ge 0$ in
`Vec n_g` ($n_g > 0$). -/
theorem volume_real_closedBall_eq_unitBallVolConst {n_g : ℕ} (hng : 0 < n_g)
    (c : Vec n_g) {δ : ℝ} (hδ : 0 ≤ δ) :
    volume.real (Metric.closedBall c δ) = unitBallVolConst n_g * δ ^ n_g := by
  rw [Measure.real_def, volume_closedBall_eq_unitBallVolConst hng c hδ,
    ENNReal.toReal_ofReal (mul_nonneg (unitBallVolConst_pos n_g).le (pow_nonneg hδ n_g))]

end BallVolume

/-! ### 2. Constraint-Space Balls, Conditional Uniform Probability, and Union Volume -/

section ConstraintBalls

/-- Constraint-space ball $\mathbb{Q}_k \cap \overline{B}(c, \delta)$ of radius $\delta$ around
center $c$. -/
noncomputable def constraintBall {n_g : ℕ} (Q : Set (Vec n_g)) (c : Vec n_g) (δ : ℝ) :
    Set (Vec n_g) :=
  Q ∩ Metric.closedBall c δ

/-- Definitional unfolding of `constraintBall`. -/
theorem constraintBall_def {n_g : ℕ} (Q : Set (Vec n_g)) (c : Vec n_g) (δ : ℝ) :
    constraintBall Q c δ = Q ∩ Metric.closedBall c δ := by
  unfold constraintBall; rfl

/-- Pointwise membership in `constraintBall`. -/
@[simp, grind =]
theorem mem_constraintBall_iff {n_g : ℕ} {Q : Set (Vec n_g)} {c x : Vec n_g} {δ : ℝ} :
    x ∈ constraintBall Q c δ ↔ x ∈ Q ∧ dist x c ≤ δ := by
  unfold constraintBall; rfl

/-- Union of constraint-space balls centered at a finite set `centers` of constraint values. -/
noncomputable def constraintBallUnion {n_g : ℕ} (Q : Set (Vec n_g)) (centers : Finset (Vec n_g))
    (δ : ℝ) : Set (Vec n_g) :=
  ⋃ c ∈ centers, constraintBall Q c δ

/-- Definitional unfolding of `constraintBallUnion`. -/
theorem constraintBallUnion_def {n_g : ℕ} (Q : Set (Vec n_g)) (centers : Finset (Vec n_g)) (δ : ℝ) :
    constraintBallUnion Q centers δ = ⋃ c ∈ centers, constraintBall Q c δ := by
  unfold constraintBallUnion; rfl

/-- Pointwise membership in `constraintBallUnion`. -/
@[simp, grind =]
theorem mem_constraintBallUnion_iff {n_g : ℕ} {Q : Set (Vec n_g)} {centers : Finset (Vec n_g)}
    {x : Vec n_g} {δ : ℝ} :
    x ∈ constraintBallUnion Q centers δ ↔ ∃ c ∈ centers, x ∈ Q ∧ dist x c ≤ δ := by
  simp only [constraintBallUnion_def, mem_iUnion, exists_prop, mem_constraintBall_iff]

/-- Every `constraintBallUnion Q centers δ` is a subset of `Q`. -/
theorem constraintBallUnion_subset {n_g : ℕ} (Q : Set (Vec n_g)) (centers : Finset (Vec n_g))
    (δ : ℝ) : constraintBallUnion Q centers δ ⊆ Q := by
  intro x hx
  rcases mem_constraintBallUnion_iff.1 hx with ⟨_, _, hxQ, _⟩
  exact hxQ

/-- Measurability of `constraintBallUnion Q centers δ` whenever `Q` is measurable. -/
theorem measurableSet_constraintBallUnion {n_g : ℕ} {Q : Set (Vec n_g)} (hQ : MeasurableSet Q)
    (centers : Finset (Vec n_g)) (δ : ℝ) : MeasurableSet (constraintBallUnion Q centers δ) :=
  Finset.measurableSet_biUnion centers fun _ _ ↦ hQ.inter Metric.isClosed_closedBall.measurableSet

/-- Uniform probability $\mathrm{Vol}(Q \cap A) / \mathrm{Vol}(Q)$ of an event $A$ on a set
$Q \subseteq \mathbb{R}^{n_g}$. -/
noncomputable def uniformProb {n_g : ℕ} (Q A : Set (Vec n_g)) : ℝ :=
  volume.real (Q ∩ A) / volume.real Q

/-- Definitional unfolding of `uniformProb`. -/
theorem uniformProb_def {n_g : ℕ} (Q A : Set (Vec n_g)) :
    uniformProb Q A = volume.real (Q ∩ A) / volume.real Q := by
  unfold uniformProb; rfl

/-- Bridge between `uniformProb Q A` and Mathlib's conditional probability measure
`ProbabilityTheory.cond volume Q` for any measurable set $Q \subseteq \mathbb{R}^{n_g}$. -/
theorem uniformProb_eq_cond_real {n_g : ℕ} {Q : Set (Vec n_g)} (hQ : MeasurableSet Q)
    (A : Set (Vec n_g)) :
    uniformProb Q A = (ProbabilityTheory.cond volume Q).real A := by
  rw [uniformProb_def, Measure.real_def (ProbabilityTheory.cond volume Q) A,
    ProbabilityTheory.cond_apply hQ volume A, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← Measure.real_def, ← Measure.real_def, div_eq_mul_inv, mul_comm]

/-- When $0 < \mathrm{Vol}(Q) < \infty$, `ProbabilityTheory.cond volume Q` is a genuine
probability measure on `Vec n_g`. -/
theorem cond_volume_isProbabilityMeasure {n_g : ℕ} {Q : Set (Vec n_g)}
    (hQ_pos : 0 < volume Q) (hQ_fin : volume Q ≠ ⊤) :
    IsProbabilityMeasure (ProbabilityTheory.cond volume Q) :=
  ProbabilityTheory.cond_isProbabilityMeasure_of_finite hQ_pos.ne' hQ_fin

/-- Complement rule `uniformProb Q (Q \ A) = 1 - uniformProb Q A` for measurable $A \subseteq Q$
when $0 < \mathrm{Vol}(Q) < \infty$. -/
theorem uniformProb_compl_diff {n_g : ℕ} {Q A : Set (Vec n_g)}
    (hQ_pos : 0 < volume Q) (hQ_fin : volume Q ≠ ⊤) (hA_meas : MeasurableSet A) (hA_sub : A ⊆ Q) :
    uniformProb Q (Q \ A) = 1 - uniformProb Q A := by
  have hvol_pos : 0 < volume.real Q := ENNReal.toReal_pos hQ_pos.ne' hQ_fin
  have hvol_ne : volume.real Q ≠ 0 := hvol_pos.ne'
  have hQ_inter_diff : Q ∩ (Q \ A) = Q \ A := Set.inter_eq_right.mpr Set.sdiff_subset
  have hQ_inter_A : Q ∩ A = A := Set.inter_eq_right.mpr hA_sub
  have hA_fin : volume A ≠ ⊤ := ne_top_of_le_ne_top hQ_fin (measure_mono hA_sub)
  have hdiff : volume.real (Q \ A) = volume.real Q - volume.real A := by
    rw [Measure.real_def, Measure.real_def, Measure.real_def,
      measure_sdiff hA_sub hA_meas.nullMeasurableSet hA_fin,
      ENNReal.toReal_sub_of_le (measure_mono hA_sub) hQ_fin]
  rw [uniformProb_def, uniformProb_def, hQ_inter_diff, hQ_inter_A, hdiff]
  field_simp [hvol_ne]

/-- Two-sided Lebesgue volume bound for a nonempty finite union of $\delta$-balls contained in
$Q$: $\kappa(n_g)\delta^{n_g} \le \mathrm{Vol}(\mathbb{S}_{k,\delta}) \le
|centers| \cdot \kappa(n_g)\delta^{n_g}$. -/
theorem volume_constraintBallUnion_bounds {n_g : ℕ} (hng : 0 < n_g)
    {Q : Set (Vec n_g)} {centers : Finset (Vec n_g)} (hcenters : centers.Nonempty)
    {δ : ℝ} (hδ : 0 ≤ δ) (hsub : ∀ c ∈ centers, Metric.closedBall c δ ⊆ Q) :
    unitBallVolConst n_g * δ ^ n_g ≤ volume.real (constraintBallUnion Q centers δ) ∧
      volume.real (constraintBallUnion Q centers δ) ≤
        (centers.card : ℝ) * unitBallVolConst n_g * δ ^ n_g := by
  have hball_eq : ∀ c ∈ centers, constraintBall Q c δ = Metric.closedBall c δ := fun c hc ↦
    Set.inter_eq_right.mpr (hsub c hc)
  have hball_vol : ∀ c ∈ centers,
      volume (constraintBall Q c δ) = ENNReal.ofReal (unitBallVolConst n_g * δ ^ n_g) :=
    fun c hc ↦ by rw [hball_eq c hc, volume_closedBall_eq_unitBallVolConst hng c hδ]
  have hsubadd : volume (constraintBallUnion Q centers δ) ≤
      ∑ c ∈ centers, volume (constraintBall Q c δ) :=
    measure_biUnion_finset_le centers (fun c ↦ constraintBall Q c δ)
  have hsum_eq : ∑ c ∈ centers, volume (constraintBall Q c δ) =
      ENNReal.ofReal ((centers.card : ℝ) * (unitBallVolConst n_g * δ ^ n_g)) := by
    rw [Finset.sum_congr rfl hball_vol, Finset.sum_const, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hunion_ne_top : volume (constraintBallUnion Q centers δ) ≠ ⊤ :=
    ne_top_of_le_ne_top (hsum_eq ▸ ENNReal.ofReal_ne_top) hsubadd
  have hc_nonneg : 0 ≤ unitBallVolConst n_g * δ ^ n_g :=
    mul_nonneg (unitBallVolConst_pos n_g).le (pow_nonneg hδ n_g)
  constructor
  · obtain ⟨c₀, hc₀⟩ := hcenters
    have hsub_c0 : constraintBall Q c₀ δ ⊆ constraintBallUnion Q centers δ := fun x hx ↦
      Set.mem_iUnion₂.2 ⟨c₀, hc₀, hx⟩
    have hle_real := ENNReal.toReal_mono hunion_ne_top (measure_mono hsub_c0)
    rwa [hball_vol c₀ hc₀, ENNReal.toReal_ofReal hc_nonneg] at hle_real
  · have hle_real := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hsubadd.trans_eq hsum_eq)
    rw [ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) hc_nonneg)] at hle_real
    simpa only [Measure.real_def, mul_assoc] using hle_real

end ConstraintBalls

/-! ### 3. Distinct Constraint Values, Violation Event, and Theorem 3.5 -/

namespace RobustControlProblem

variable {N n_x n_u n_w n_d n_q n_r n_g : ℕ}

/-- Finite set of distinct stage-$k$ constraint values attained across scenarios in `H`. -/
noncomputable def distinctConstraintValues
    (P : RobustControlProblem N n_x n_u n_w n_d n_q n_r n_g)
    (qr : PolicyParam N n_q n_r) (k : Fin N) (H : Finset (Scenario N n_w n_d)) :
    Finset (Vec n_g) := by
  classical
  exact H.image fun sc ↦
    P.stageConstraint k ((P.rollout qr sc).x k.castSucc) ((P.rollout qr sc).u k) (sc.w k) sc.d

/-- Membership in `RobustControlProblem.distinctConstraintValues`. -/
@[simp, grind =]
theorem mem_distinctConstraintValues_iff
    (P : RobustControlProblem N n_x n_u n_w n_d n_q n_r n_g)
    (qr : PolicyParam N n_q n_r) (k : Fin N) (H : Finset (Scenario N n_w n_d))
    (c : Vec n_g) :
    c ∈ P.distinctConstraintValues qr k H ↔
      ∃ sc ∈ H,
        P.stageConstraint k ((P.rollout qr sc).x k.castSucc) ((P.rollout qr sc).u k) (sc.w k) sc.d =
          c := by
  classical
  unfold distinctConstraintValues
  exact Finset.mem_image

/-- The number $H_\delta$ of distinct constraint values over `H` is at most `H.card`. -/
theorem card_distinctConstraintValues_le
    (P : RobustControlProblem N n_x n_u n_w n_d n_q n_r n_g)
    (qr : PolicyParam N n_q n_r) (k : Fin N) (H : Finset (Scenario N n_w n_d)) :
    (P.distinctConstraintValues qr k H).card ≤ H.card := by
  classical
  unfold distinctConstraintValues
  exact Finset.card_image_le

/-- Strict inequality `(P.distinctConstraintValues qr k H).card < H.card` whenever two distinct
scenarios in `H` produce the same stage-$k$ constraint value. -/
theorem card_distinctConstraintValues_lt_of_collision
    (P : RobustControlProblem N n_x n_u n_w n_d n_q n_r n_g)
    (qr : PolicyParam N n_q n_r) (k : Fin N) (H : Finset (Scenario N n_w n_d))
    {sc₁ sc₂ : Scenario N n_w n_d} (h₁ : sc₁ ∈ H) (h₂ : sc₂ ∈ H) (hne : sc₁ ≠ sc₂)
    (heq : P.stageConstraint k ((P.rollout qr sc₁).x k.castSucc) ((P.rollout qr sc₁).u k)
        (sc₁.w k) sc₁.d =
      P.stageConstraint k ((P.rollout qr sc₂).x k.castSucc) ((P.rollout qr sc₂).u k)
        (sc₂.w k) sc₂.d) :
    (P.distinctConstraintValues qr k H).card < H.card := by
  classical
  let f : Scenario N n_w n_d → Vec n_g := fun sc ↦
    P.stageConstraint k ((P.rollout qr sc).x k.castSucc) ((P.rollout qr sc).u k) (sc.w k) sc.d
  have hsub : H.image f ⊆ (H.erase sc₂).image f := by
    intro y hy
    rcases Finset.mem_image.1 hy with ⟨sc, hsc, rfl⟩
    by_cases hsc2 : sc = sc₂
    · subst hsc2
      exact Finset.mem_image.2 ⟨sc₁, Finset.mem_erase.2 ⟨hne, h₁⟩, heq⟩
    · exact Finset.mem_image.2 ⟨sc, Finset.mem_erase.2 ⟨hsc2, hsc⟩, rfl⟩
  have hcard1 : (H.image f).card ≤ (H.erase sc₂).card :=
    (Finset.card_le_card hsub).trans Finset.card_image_le
  have hcard2 : (H.erase sc₂).card < H.card := Finset.card_erase_lt_of_mem h₂
  unfold distinctConstraintValues
  exact lt_of_le_of_lt hcard1 hcard2

/-- Explicit event equivalence for $\mathbb{S}^c_{k,\delta} = \mathbb{Q}_k \setminus
\mathbb{S}_{k,\delta}$: a constraint vector $x \in \mathbb{Q}_k$ lies outside the union of
closed $\delta$-balls around the attained constraint values if and only if
$\|x - g_k(z_k^i, w_k^i, d^i)\|_2 > \delta$ for every scenario $i \in H$. -/
theorem sdiff_constraintBallUnion_eq_forall_gt
    (P : RobustControlProblem N n_x n_u n_w n_d n_q n_r n_g)
    (qr : PolicyParam N n_q n_r) (k : Fin N) (Q : Set (Vec n_g))
    (H : Finset (Scenario N n_w n_d)) (δ : ℝ) :
    Q \ constraintBallUnion Q (P.distinctConstraintValues qr k H) δ =
      {x ∈ Q | ∀ sc ∈ H,
        δ < dist x (P.stageConstraint k ((P.rollout qr sc).x k.castSucc)
          ((P.rollout qr sc).u k) (sc.w k) sc.d)} := by
  ext x
  simp only [Set.mem_sdiff, mem_constraintBallUnion_iff, mem_distinctConstraintValues_iff,
    Set.mem_ofPred_eq, not_exists, not_and]
  constructor
  · rintro ⟨hxQ, hnot⟩
    refine ⟨hxQ, fun sc hsc ↦ lt_of_not_ge fun hle ↦ ?_⟩
    exact hnot _ ⟨sc, hsc, rfl⟩ hxQ hle
  · rintro ⟨hxQ, hgt⟩
    refine ⟨hxQ, ?_⟩
    rintro c ⟨sc, hsc, rfl⟩ _ hle
    exact not_lt_of_ge hle (hgt sc hsc)

/-- Two-sided uniform-probability bound (Theorem 3.5, Equation (37))
for the complement $S_c = \mathbb{Q}_k \setminus \mathbb{S}_{k,\delta}$ where
`centers = P.distinctConstraintValues qr k H`, assuming $0 < n_g$, $0 \le \delta$, measurable $Q$
with $0 < \mathrm{Vol}(Q) < \infty$, nonempty $H$, and every closed $\delta$-ball around
$c \in \mathrm{centers}$ contained in $Q$. By `uniformProb_eq_cond_real` and
`sdiff_constraintBallUnion_eq_forall_gt`, `uniformProb Q S_c` coincides with
`(ProbabilityTheory.cond volume Q).real {x ∈ Q | ∀ sc ∈ H, δ < dist x ...}`. -/
theorem thm_dependenceOnH
    (P : RobustControlProblem N n_x n_u n_w n_d n_q n_r n_g)
    (qr : PolicyParam N n_q n_r) (k : Fin N) (hng : 0 < n_g)
    {Q : Set (Vec n_g)} (hQ_meas : MeasurableSet Q)
    (hQ_pos : 0 < volume Q) (hQ_fin : volume Q ≠ ⊤)
    {H : Finset (Scenario N n_w n_d)} (hH : H.Nonempty)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hsub : ∀ c ∈ P.distinctConstraintValues qr k H, Metric.closedBall c δ ⊆ Q) :
    let centers := P.distinctConstraintValues qr k H
    let S_c := Q \ constraintBallUnion Q centers δ
    1 - (centers.card : ℝ) * unitBallVolConst n_g * δ ^ n_g / volume.real Q ≤
        uniformProb Q S_c ∧
      uniformProb Q S_c ≤
        1 - unitBallVolConst n_g * δ ^ n_g / volume.real Q := by
  classical
  dsimp only
  set centers := P.distinctConstraintValues qr k H
  set S := constraintBallUnion Q centers δ
  have hcenters_ne : centers.Nonempty := by
    obtain ⟨sc₀, hsc₀⟩ := hH
    exact ⟨_, (P.mem_distinctConstraintValues_iff qr k H _).2 ⟨sc₀, hsc₀, rfl⟩⟩
  have hvol_pos : 0 < volume.real Q := ENNReal.toReal_pos hQ_pos.ne' hQ_fin
  have hbounds := volume_constraintBallUnion_bounds hng hcenters_ne hδ hsub
  have hS_sub : S ⊆ Q := constraintBallUnion_subset Q centers δ
  have hS_meas : MeasurableSet S := measurableSet_constraintBallUnion hQ_meas centers δ
  have hcompl : uniformProb Q (Q \ S) = 1 - uniformProb Q S :=
    uniformProb_compl_diff hQ_pos hQ_fin hS_meas hS_sub
  have hprobS : uniformProb Q S = volume.real S / volume.real Q := by
    rw [uniformProb_def, Set.inter_eq_right.mpr hS_sub]
  have hlow : unitBallVolConst n_g * δ ^ n_g / volume.real Q ≤ uniformProb Q S := by
    rw [hprobS]
    exact div_le_div_of_nonneg_right hbounds.1 hvol_pos.le
  have hhigh : uniformProb Q S ≤
      (centers.card : ℝ) * unitBallVolConst n_g * δ ^ n_g / volume.real Q := by
    rw [hprobS]
    exact div_le_div_of_nonneg_right hbounds.2 hvol_pos.le
  rw [hcompl]
  exact ⟨by linarith, by linarith⟩

/-- Normalized corollary of `thm_dependenceOnH` (Equation (39)) when $\mathrm{Vol}(Q) = 1$:
$1 - \kappa(n_g) H_\delta \delta^{n_g} \le P(\overline{g}^*_k \in \mathbb{S}^c_{k,\delta}) \le
1 - \kappa(n_g) \delta^{n_g}$. -/
theorem thm_dependenceOnH_normalized
    (P : RobustControlProblem N n_x n_u n_w n_d n_q n_r n_g)
    (qr : PolicyParam N n_q n_r) (k : Fin N) (hng : 0 < n_g)
    {Q : Set (Vec n_g)} (hQ_meas : MeasurableSet Q)
    (hQ_pos : 0 < volume Q) (hQ_fin : volume Q ≠ ⊤) (hQ_one : volume.real Q = 1)
    {H : Finset (Scenario N n_w n_d)} (hH : H.Nonempty)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hsub : ∀ c ∈ P.distinctConstraintValues qr k H, Metric.closedBall c δ ⊆ Q) :
    let centers := P.distinctConstraintValues qr k H
    let S_c := Q \ constraintBallUnion Q centers δ
    1 - unitBallVolConst n_g * (centers.card : ℝ) * δ ^ n_g ≤ uniformProb Q S_c ∧
      uniformProb Q S_c ≤ 1 - unitBallVolConst n_g * δ ^ n_g := by
  have h := P.thm_dependenceOnH qr k hng hQ_meas hQ_pos hQ_fin hH hδ hsub
  dsimp only at h ⊢
  rw [hQ_one, div_one, div_one] at h
  exact ⟨by linarith [h.1], h.2⟩

end RobustControlProblem

/-- Equivalence between the normalized probability threshold
$1 - \kappa(n_g) H_\delta \delta^{n_g} \le p_{\mathrm{des}}$ and the minimum-scenario lower bound
$(1 - p_{\mathrm{des}}) / (\kappa(n_g) \delta^{n_g}) \le H_\delta$ (Equation (40)) for
$\delta > 0$. -/
theorem minScenarios_bound_iff (n_g H_δ : ℕ) {δ p_des : ℝ} (hδ : 0 < δ) :
    1 - unitBallVolConst n_g * (H_δ : ℝ) * δ ^ n_g ≤ p_des ↔
      (1 - p_des) / (unitBallVolConst n_g * δ ^ n_g) ≤ (H_δ : ℝ) := by
  have hpos : 0 < unitBallVolConst n_g * δ ^ n_g :=
    mul_pos (unitBallVolConst_pos n_g) (pow_pos hδ n_g)
  rw [div_le_iff₀ hpos]
  constructor <;> intro h <;> linarith

/-! ### 4. Concrete Non-Vacuity Witness on `twoStageBenchmark` -/

section BenchmarkWitness

private lemma continuous_stageConstraint_rollout_twoStage :
    Continuous (fun sc : Scenario 2 1 1 ↦
      twoStageBenchmark.stageConstraint 1
        ((twoStageBenchmark.rollout 0 sc).x (1 : Fin 2).castSucc)
        ((twoStageBenchmark.rollout 0 sc).u 1) (sc.w 1) sc.d) := by
  have hroll : ContDiff ℝ 1 (fun sc : Scenario 2 1 1 ↦ twoStageBenchmark.rollout 0 sc) :=
    twoStageBenchmark_isC1Problem.contDiff_rollout.comp
      ((WithLp.contDiff_toLp (𝕜 := ℝ) (n := 1)).comp (contDiff_const.prodMk contDiff_id))
  exact (twoStageBenchmark_isC1Problem.contDiff_stageConstraint_comp 1
    ((contDiff_piLp_apply (E := fun _ ↦ Vec 1) 2 (i := (1 : Fin 2).castSucc)).comp
      (SystemTraj.contDiff_x.comp hroll))
    ((contDiff_piLp_apply (E := fun _ ↦ Vec 1) 2 (i := 1)).comp
      (SystemTraj.contDiff_u.comp hroll))
    ((contDiff_piLp_apply (E := fun _ ↦ Vec 1) 2 (i := 1)).comp Scenario.contDiff_w)
    Scenario.contDiff_d).continuous

private def probVec1 (a : ℝ) : Vec 1 := WithLp.toLp 2 fun _ : Fin 1 ↦ a

private def probScenario (w₀ w₁ d : ℝ) : Scenario 2 1 1 :=
  Scenario.mk' (WithLp.toLp 2 ![probVec1 w₀, probVec1 w₁]) (probVec1 d)

private noncomputable def probTwoStageBenchmark : RobustControlProblem 2 1 1 1 1 1 1 1 :=
  RobustControlProblem.ofMemorylessPolicy 0 (fun _ x u w d ↦ x + u + w + d)
    (fun _ _ q r ↦ q + r) (fun x _ _ ↦ (x 0) ^ 2) (fun _ _ u _ _ ↦ (u 0) ^ 2)
    (fun _ x _ _ _ ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ x 0 - 3)
    {w | w 0 ∈ Set.Icc (-1 : ℝ) 1} {d | d 0 ∈ Set.Icc (-1 : ℝ) 1}

private lemma probTwoStageBenchmark_isC1 : probTwoStageBenchmark.IsC1Problem where
  contDiff_dynamics _ :=
    (((contDiff_withLp_fst.comp contDiff_withLp_fst).add
      (contDiff_withLp_snd.comp contDiff_withLp_fst)).add
      (contDiff_withLp_fst.comp contDiff_withLp_snd)).add
      (contDiff_withLp_snd.comp contDiff_withLp_snd)
  contDiff_policy k :=
    ((contDiff_piLp_apply 2 (i := Fin.last k.1)).comp
      (contDiff_withLp_fst.comp contDiff_withLp_snd)).add
      (contDiff_withLp_snd.comp contDiff_withLp_snd)
  contDiff_terminalCost := ((contDiff_piLp_apply 2 (i := 0)).comp contDiff_withLp_fst).pow 2
  contDiff_stageCost _ :=
    ((contDiff_piLp_apply 2 (i := 0)).comp (contDiff_withLp_snd.comp contDiff_withLp_fst)).pow 2
  contDiff_stageConstraint _ := contDiff_piLp' 2 fun _ ↦
    ((contDiff_piLp_apply 2 (i := 0)).comp
      (contDiff_withLp_fst.comp contDiff_withLp_fst)).sub contDiff_const

private lemma probTwoStageBenchmark_isCompact : probTwoStageBenchmark.IsCompactUncertainty := by
  have hcomp : IsCompact {v : Vec 1 | v 0 ∈ Set.Icc (-1 : ℝ) 1} := by
    have himg : (@WithLp.toLp 2 (Fin 1 → ℝ)) '' (Set.univ.pi fun _ : Fin 1 ↦ Set.Icc (-1 : ℝ) 1) =
        {v : Vec 1 | v 0 ∈ Set.Icc (-1 : ℝ) 1} := by
      ext v; exact ⟨by rintro ⟨f, hf, rfl⟩; exact hf 0 (mem_univ 0),
        fun hv ↦ ⟨v.ofLp, fun i _ ↦ by fin_cases i; exact hv, rfl⟩⟩
    rw [← himg]
    exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
      (PiLp.contDiff_toLp (𝕜 := ℝ) (n := 1)).continuous
  have hne : ({v : Vec 1 | v 0 ∈ Set.Icc (-1 : ℝ) 1}).Nonempty :=
    ⟨probVec1 0, by change (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1; norm_num⟩
  exact ⟨hne, hcomp, hne, hcomp⟩

/-- Concrete non-vacuity witness on `twoStageBenchmark` ($N = 2$, $n_g = 1$, $\delta = 1$)
instantiating:
1. admissible scenario and enclosing ball $Q = \overline{B}(0, R + 1) \subseteq \mathbb{R}^1$
   containing all unit-radius constraint balls over `twoStageBenchmark.uncertaintySet`,
2. the conditional-probability event bound `thm_dependenceOnH` written directly via
   `(ProbabilityTheory.cond volume Q).real {x ∈ Q | ∀ sc ∈ H, 1 < dist x ...}`,
3. an existential collision witness on the concrete two-stage benchmark (`IsC1Problem` and
   `IsCompactUncertainty`) exhibiting two distinct admissible scenarios with identical stage-$1$
   constraint values and strict cardinality drop `card_distinctConstraintValues_lt_of_collision`,
   and
4. the minimum-scenario threshold equivalence `minScenarios_bound_iff`. -/
theorem twoStageBenchmark_probabilisticBounds_witness :
    (∃ (sc₀ : Scenario 2 1 1) (R : ℝ),
      sc₀ ∈ twoStageBenchmark.uncertaintySet ∧ 0 ≤ R ∧
      let Q : Set (Vec 1) := Metric.closedBall 0 (R + 1)
      let H : Finset (Scenario 2 1 1) := by
        classical
        exact {sc₀}
      let centers := twoStageBenchmark.distinctConstraintValues 0 1 H
      let event := {x ∈ Q | ∀ sc ∈ H,
        (1 : ℝ) < dist x (twoStageBenchmark.stageConstraint 1
          ((twoStageBenchmark.rollout 0 sc).x (1 : Fin 2).castSucc)
          ((twoStageBenchmark.rollout 0 sc).u 1) (sc.w 1) sc.d)}
      1 - (centers.card : ℝ) * unitBallVolConst 1 * (1 : ℝ) ^ 1 / volume.real Q ≤
          (ProbabilityTheory.cond volume Q).real event ∧
        (ProbabilityTheory.cond volume Q).real event ≤
          1 - unitBallVolConst 1 * (1 : ℝ) ^ 1 / volume.real Q) ∧
      (∃ (P : RobustControlProblem 2 1 1 1 1 1 1 1) (sc₁ sc₂ : Scenario 2 1 1),
        P.IsC1Problem ∧ P.IsCompactUncertainty ∧
        sc₁ ∈ P.uncertaintySet ∧ sc₂ ∈ P.uncertaintySet ∧ sc₁ ≠ sc₂ ∧
        P.stageConstraint 1
            ((P.rollout 0 sc₁).x (1 : Fin 2).castSucc)
            ((P.rollout 0 sc₁).u 1) (sc₁.w 1) sc₁.d =
          P.stageConstraint 1
            ((P.rollout 0 sc₂).x (1 : Fin 2).castSucc)
            ((P.rollout 0 sc₂).u 1) (sc₂.w 1) sc₂.d ∧
        let H_coll : Finset (Scenario 2 1 1) := by
          classical
          exact {sc₁, sc₂}
        (P.distinctConstraintValues 0 1 H_coll).card < H_coll.card) ∧
      (2 * unitBallVolConst 1) / (unitBallVolConst 1 * (1 : ℝ) ^ 1) ≤ (2 : ℕ) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨sc₀, hsc₀⟩ := twoStageBenchmark_isCompactUncertainty.nonempty_uncertaintySet
    have hcomp := twoStageBenchmark_isCompactUncertainty.isCompact_uncertaintySet
    obtain ⟨sc_max, _, hmax⟩ := hcomp.exists_isMaxOn ⟨sc₀, hsc₀⟩
      (continuous_norm.comp continuous_stageConstraint_rollout_twoStage).continuousOn
    let R : ℝ := ‖twoStageBenchmark.stageConstraint 1
      ((twoStageBenchmark.rollout 0 sc_max).x (1 : Fin 2).castSucc)
      ((twoStageBenchmark.rollout 0 sc_max).u 1) (sc_max.w 1) sc_max.d‖
    have hR_nonneg : 0 ≤ R := norm_nonneg _
    let Q : Set (Vec 1) := Metric.closedBall 0 (R + 1)
    let H : Finset (Scenario 2 1 1) := {sc₀}
    refine ⟨sc₀, R, hsc₀, hR_nonneg, ?_⟩
    dsimp only
    have hQ_meas : MeasurableSet Q := Metric.isClosed_closedBall.measurableSet
    have hR1 : 0 ≤ R + 1 := by linarith
    have hQ_vol : volume Q = ENNReal.ofReal (unitBallVolConst 1 * (R + 1) ^ 1) :=
      volume_closedBall_eq_unitBallVolConst (by norm_num : 0 < 1) (0 : Vec 1) hR1
    have hQ_pos : 0 < volume Q := by
      rw [hQ_vol]
      exact ENNReal.ofReal_pos.mpr (mul_pos (unitBallVolConst_pos 1) (pow_pos (by linarith) 1))
    have hQ_fin : volume Q ≠ ⊤ := by
      rw [hQ_vol]
      exact ENNReal.ofReal_ne_top
    have hH_ne : H.Nonempty := ⟨sc₀, Finset.mem_singleton_self sc₀⟩
    have hball_sub : ∀ c ∈ twoStageBenchmark.distinctConstraintValues 0 1 H,
        Metric.closedBall c 1 ⊆ Q := by
      intro c hc
      rw [twoStageBenchmark.mem_distinctConstraintValues_iff] at hc
      rcases hc with ⟨sc, hsc, rfl⟩
      rw [Finset.mem_singleton] at hsc
      subst sc
      have hnorm_le : ‖twoStageBenchmark.stageConstraint 1
          ((twoStageBenchmark.rollout 0 sc₀).x (1 : Fin 2).castSucc)
          ((twoStageBenchmark.rollout 0 sc₀).u 1) (sc₀.w 1) sc₀.d‖ ≤ R :=
        isMaxOn_iff.1 hmax sc₀ hsc₀
      intro y hy
      let c₀ := twoStageBenchmark.stageConstraint 1
        ((twoStageBenchmark.rollout 0 sc₀).x (1 : Fin 2).castSucc)
        ((twoStageBenchmark.rollout 0 sc₀).u 1) (sc₀.w 1) sc₀.d
      change dist y c₀ ≤ 1 at hy
      rw [Metric.mem_closedBall, dist_zero_right]
      calc
        ‖y‖ = dist y 0 := (dist_zero_right y).symm
        _ ≤ dist y c₀ + dist c₀ 0 := dist_triangle y c₀ 0
        _ = dist y c₀ + ‖c₀‖ := by rw [dist_zero_right]
        _ ≤ 1 + R := add_le_add hy hnorm_le
        _ = R + 1 := add_comm 1 R
    have hthm := twoStageBenchmark.thm_dependenceOnH 0 1 (by norm_num : 0 < 1)
      hQ_meas hQ_pos hQ_fin hH_ne (by norm_num : (0 : ℝ) ≤ 1) hball_sub
    dsimp only at hthm
    rwa [twoStageBenchmark.sdiff_constraintBallUnion_eq_forall_gt 0 1 Q H 1,
      uniformProb_eq_cond_real hQ_meas] at hthm
  · let sc₁ : Scenario 2 1 1 := probScenario 0 0 0
    let sc₂ : Scenario 2 1 1 := probScenario 0 1 0
    have hsc₁_mem : sc₁ ∈ probTwoStageBenchmark.uncertaintySet := by
      rw [RobustControlProblem.mem_uncertaintySet_iff, RobustControlProblem.mem_distTrajSet_iff]
      refine ⟨fun k ↦ ?_, by change (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1; norm_num⟩
      fin_cases k <;> (change (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1; norm_num)
    have hsc₂_mem : sc₂ ∈ probTwoStageBenchmark.uncertaintySet := by
      rw [RobustControlProblem.mem_uncertaintySet_iff, RobustControlProblem.mem_distTrajSet_iff]
      refine ⟨fun k ↦ ?_, by change (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1; norm_num⟩
      fin_cases k
      · change (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1; norm_num
      · change (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1; norm_num
    have hne : sc₁ ≠ sc₂ := fun heq ↦ by
      have h1 : sc₁.w 1 0 = sc₂.w 1 0 := congrArg (fun s : Scenario 2 1 1 ↦ s.w 1 0) heq
      change (0 : ℝ) = 1 at h1
      norm_num at h1
    have hx1_eq : ∀ sc : Scenario 2 1 1,
        (probTwoStageBenchmark.rollout 0 sc).x 1 = sc.w 0 + sc.d := fun sc ↦ by
      have hx0 : (probTwoStageBenchmark.rollout 0 sc).x 0 = 0 :=
        probTwoStageBenchmark.rollout_x_zero 0 sc
      have hu0 : (probTwoStageBenchmark.rollout 0 sc).u 0 = 0 := PiLp.ext fun j ↦ by
        fin_cases j
        have h := congrArg (fun v : Vec 1 ↦ v 0) (probTwoStageBenchmark.rollout_u_apply 0 sc 0)
        change (probTwoStageBenchmark.rollout 0 sc).u 0 0 = (0 : ℝ) + 0 at h
        rw [add_zero] at h
        exact h
      have h := probTwoStageBenchmark.rollout_x_succ 0 sc 0
      change (probTwoStageBenchmark.rollout 0 sc).x 1 =
        (probTwoStageBenchmark.rollout 0 sc).x 0 + (probTwoStageBenchmark.rollout 0 sc).u 0 +
          sc.w 0 + sc.d at h
      rw [hx0, hu0, zero_add, zero_add] at h
      exact h
    have heq : probTwoStageBenchmark.stageConstraint 1
        ((probTwoStageBenchmark.rollout 0 sc₁).x (1 : Fin 2).castSucc)
        ((probTwoStageBenchmark.rollout 0 sc₁).u 1) (sc₁.w 1) sc₁.d =
        probTwoStageBenchmark.stageConstraint 1
          ((probTwoStageBenchmark.rollout 0 sc₂).x (1 : Fin 2).castSucc)
          ((probTwoStageBenchmark.rollout 0 sc₂).u 1) (sc₂.w 1) sc₂.d := by
      have h1 : (probTwoStageBenchmark.rollout 0 sc₁).x 1 =
          (probTwoStageBenchmark.rollout 0 sc₂).x 1 := by
        rw [hx1_eq sc₁, hx1_eq sc₂]
        rfl
      refine PiLp.ext fun j ↦ ?_
      fin_cases j
      change (probTwoStageBenchmark.rollout 0 sc₁).x 1 0 - 3 =
        (probTwoStageBenchmark.rollout 0 sc₂).x 1 0 - 3
      rw [h1]
    refine ⟨probTwoStageBenchmark, sc₁, sc₂, probTwoStageBenchmark_isC1,
      probTwoStageBenchmark_isCompact, hsc₁_mem, hsc₂_mem, hne, heq, ?_⟩
    dsimp only
    exact probTwoStageBenchmark.card_distinctConstraintValues_lt_of_collision 0 1 {sc₁, sc₂}
      (by simp) (by simp) hne heq
  · have h := (minScenarios_bound_iff 1 2 (δ := 1)
      (p_des := 1 - 2 * unitBallVolConst 1) (by norm_num)).1 (by push_cast; linarith)
    simpa only [sub_sub_cancel] using h

end BenchmarkWitness

end Papers.arxiv_2303_08540
