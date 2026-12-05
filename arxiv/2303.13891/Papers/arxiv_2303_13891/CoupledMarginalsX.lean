module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noam Berger, Diana Conache, Anders
   Johannson, Anders Öberg, "Doeblin measures: uniqueness and mixing properties",
   arXiv:2303.13891, https://arxiv.org/abs/2303.13891. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_13891.CoupledMarginals

/-!
# Coordinate Trajectory Marginals of the Coupled Process

Identification of the two `A^ℕ`-valued coordinate marginals `(x^(n))_{n ≥ 0}` and
`(x'^(n))_{n ≥ 0}` of the macro-block coupled Markov chain `coupledLaw` from Section 2
(`\label{sec:pfmn}`, `main.tex:575-605`) of `arXiv:2303.13891` (*Doeblin measures: uniqueness and
mixing properties*, Berger–Conache–Johansson–Öberg):

* `map_coupledLaw_x`: `(ω ↦ fun n ↦ (ω n).x)` pushes `coupledLaw N K g hg p hp0 hp1 ν ν'` forward
  to `TauCeti.Probability.markovChainLaw ν (transferKernel g hg)`.
* `map_coupledLaw_x'`: `(ω ↦ fun n ↦ (ω n).x')` pushes `coupledLaw N K g hg p hp0 hp1 ν ν'` forward
  to `TauCeti.Probability.markovChainLaw ν' (transferKernel g hg)`.

## Source correspondence

* `main.tex` (Section 2 `\label{sec:pfmn}`, `main.tex:575-605`):
  * Marginal laws of `(x^(n))` and `(x'^(n))` as `g`-chains started at `ν` and `ν'`:
    `map_coupledLaw_x`, `map_coupledLaw_x'`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators Topology

namespace Papers.arxiv_2303_13891

open SymbolicDynamics.FullShift

section CoordinateMarginals

variable {A : Type*} [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
  [MeasurableSpace A] [BorelSpace A]

/-! ### Symmetric Coordinate Selectors and Step Identities -/

private def coordX {α : Type*} (first : Bool) (s : CoupState α) : ℕ → α :=
  if first then s.x else s.x'

private def coordTargetX {α : Type*} (first : Bool) (s : CoupState α) : ℕ → α :=
  if first then s.targetX else s.targetX'

private def coordWord {α : Type*} (first : Bool) (q : α × α) : α :=
  if first then q.1 else q.2

private def initMarg {α : Type*} [MeasurableSpace α] (first : Bool) (ν ν' : Measure (ℕ → α)) :
    Measure (ℕ → α) :=
  if first then ν else ν'

private instance isProbabilityMeasure_initMarg (first : Bool) (ν ν' : Measure (ℕ → A))
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ν'] :
    IsProbabilityMeasure (initMarg first ν ν') := by
  cases first <;> dsimp [initMarg] <;> infer_instance

private lemma measurable_coordX {α : Type*} [MeasurableSpace α] (first : Bool) :
    Measurable (coordX (α := α) first) := by
  cases first
  · exact measurable_coupState_x'
  · exact measurable_coupState_x

private lemma measurable_coordTargetX {α : Type*} [MeasurableSpace α] (first : Bool) :
    Measurable (coordTargetX (α := α) first) := by
  cases first
  · exact measurable_coupState_targetX'
  · exact measurable_coupState_targetX

private lemma coordX_stepRemState {α : Type*} (first : Bool) (s : CoupState α) :
    coordX first (stepRemState s) =
      (TauCeti.Probability.shift α)^[s.rem - 1] (coordTargetX first s) := by
  cases first <;> simp [coordX, coordTargetX, stepRemState_def]

private lemma coordTargetX_stepRemState {α : Type*} (first : Bool) (s : CoupState α) :
    coordTargetX first (stepRemState s) = coordTargetX first s := by
  cases first <;> simp [coordTargetX, stepRemState_def]

private lemma measurable_finSnoc {α : Type*} [MeasurableSpace α] (n : ℕ) :
    Measurable (fun p : (Fin (n + 1) → α) × α ↦ (Fin.snoc p.1 p.2 : Fin (n + 2) → α)) :=
  measurable_pi_iff.2 fun i ↦ Fin.lastCases (by simp only [Fin.snoc_last]; exact measurable_snd)
    (fun j ↦ by simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply j).comp measurable_fst) i

/-! ### Generic Kernel-Restriction Pushforward and Block Extension Identities -/

private lemma map_compProd_restrict_of_fiber {Ω Γ Δ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Γ] [MeasurableSpace Δ]
    (P : Measure Ω) [SFinite P] (κ : Kernel Ω Γ) [IsMarkovKernel κ]
    {W : Set Ω} (hW : MeasurableSet W) {B : Set (Ω × Γ)} (hB : MeasurableSet B)
    {Φ : Ω × Γ → Δ} (hΦ : Measurable Φ)
    (μ_step : Ω → Measure Δ)
    (hfiber : ∀ w : Ω, ∀ {S : Set Δ}, MeasurableSet S →
      ((κ w).restrict (Prod.mk w ⁻¹' B)).map (fun s' ↦ Φ (w, s')) S =
        W.indicator (fun w₀ ↦ μ_step w₀ S) w)
    {S : Set Δ} (hS : MeasurableSet S) :
    (((P ⊗ₘ κ).restrict B).map Φ) S = ∫⁻ w in W, μ_step w S ∂P := by
  rw [Measure.map_apply hΦ hS, Measure.restrict_apply' hB,
    Measure.compProd_apply ((hΦ hS).inter hB), ← lintegral_indicator hW]
  refine lintegral_congr fun w ↦ ?_
  have hpre : Prod.mk w ⁻¹' (Φ ⁻¹' S ∩ B) =
      ((fun s' : Γ ↦ Φ (w, s')) ⁻¹' S) ∩ (Prod.mk w ⁻¹' B) := rfl
  have hmap_w : ((κ w).restrict (Prod.mk w ⁻¹' B)).map (fun s' ↦ Φ (w, s')) S =
      ((κ w).restrict (Prod.mk w ⁻¹' B)) ((fun s' : Γ ↦ Φ (w, s')) ⁻¹' S) :=
    Measure.map_apply (hΦ.comp measurable_prodMk_left) hS
  rw [hpre, ← Measure.restrict_apply' (measurable_prodMk_left hB), ← hmap_w, hfiber w hS]

private noncomputable def blockLenAt (N K : ℕ) (y : ℤ) : ℕ := by
  classical
  exact if h : isBreakingState N K y then
    stepLen N K (Classical.choose ((isBreakingState_iff N K y).mp h))
  else 1

private lemma one_le_blockLenAt {N K : ℕ} (hN : 1 ≤ N) (hK : 2 ≤ K) (y : ℤ) :
    1 ≤ blockLenAt N K y := by
  classical
  unfold blockLenAt
  split_ifs with h
  · exact stepLen_pos hN hK _
  · exact le_rfl

private lemma measurable_blockLenAt (N K : ℕ) : Measurable (blockLenAt N K) :=
  measurable_of_countable _

omit [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A] in
private lemma measurable_coordPrefix_targetX (first : Bool) (n : ℕ) :
    Measurable (fun ω : ℕ → CoupState A ↦
      (fun i : Fin (n + 2) ↦ coordX first (ω i.1), coordTargetX first (ω (n + 1)))) :=
  (measurable_pi_iff.2 fun i ↦
    (measurable_coordX first).comp (measurable_pi_apply i.1)).prodMk
    ((measurable_coordTargetX first).comp (measurable_pi_apply (n + 1)))

omit [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A] in
private lemma measurable_prefix_coordX_snd (first : Bool) (n : ℕ) :
    Measurable (fun ws : (Fin (n + 1) → CoupState A) × CoupState A ↦
      (fun i : Fin (n + 1) ↦ coordX first (ws.1 i), coordX first ws.2)) :=
  (measurable_pi_iff.2 fun i ↦
    (measurable_coordX first).comp ((measurable_pi_apply i).comp measurable_fst)).prodMk
    ((measurable_coordX first).comp measurable_snd)

private lemma map_coupStepMeasure_coord_of_rem_eq_zero {N K : ℕ} (hN : 1 ≤ N) (hK : 2 ≤ K)
    (g : (ℕ → A) → ℝ) (hg : IsDoeblinFunction g) {p : ℕ → ℝ} (hp0 : ∀ ℓ, 0 ≤ p ℓ)
    (first : Bool) {s : CoupState A} (hrem : s.rem = 0) :
    (coupStepMeasure N K g hg p s).map
        (fun s' ↦ (coordX first s', coordTargetX first s', s'.rem)) =
      (blockExtensionMeasure g hg (blockLenAt N K s.y) (coordX first s)).map
        (fun w ↦ ((TauCeti.Probability.shift A)^[blockLenAt N K s.y - 1]
            (prependWord w (coordX first s)),
          prependWord w (coordX first s), blockLenAt N K s.y - 1)) := by
  classical
  have hmeas_out : Measurable
      (fun s' : CoupState A ↦ (coordX first s', coordTargetX first s', s'.rem)) :=
    (measurable_coordX first).prodMk
      ((measurable_coordTargetX first).prodMk measurable_coupState_rem)
  by_cases hbrk : isBreakingState N K s.y
  · have hlen : blockLenAt N K s.y =
        stepLen N K (Classical.choose ((isBreakingState_iff N K s.y).mp hbrk)) := by
      unfold blockLenAt; exact dite_eq_left hbrk
    set ℓ := Classical.choose ((isBreakingState_iff N K s.y).mp hbrk)
    have hyℓ : breakingState N K ℓ = s.y :=
      Classical.choose_spec ((isBreakingState_iff N K s.y).mp hbrk)
    rw [coupStepMeasure_of_rem_eq_zero_of_isBreakingState hN hK g hg p hrem hyℓ,
      Measure.map_map hmeas_out Measurable.of_discrete]
    have hcomp : ((fun s' : CoupState A ↦ (coordX first s', coordTargetX first s', s'.rem)) ∘
        fun t : (Fin (stepLen N K ℓ) → A) × (Fin (stepLen N K ℓ) → A) × ℤ ↦
          launchState s.x s.x' t.1 t.2.1 t.2.2) =
        (fun w : Fin (stepLen N K ℓ) → A ↦
          ((TauCeti.Probability.shift A)^[stepLen N K ℓ - 1] (prependWord w (coordX first s)),
            prependWord w (coordX first s), stepLen N K ℓ - 1)) ∘
          fun t : (Fin (stepLen N K ℓ) → A) × (Fin (stepLen N K ℓ) → A) × ℤ ↦
            coordWord first (t.1, t.2.1) := by
      cases first <;> ext t <;>
        simp [Function.comp_apply, coordX, coordTargetX, coordWord, launchState_def]
    rw [hcomp, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    have hmarg : (blockJointMeasure N K g hg p ℓ s.x s.x').map
        (fun t : (Fin (stepLen N K ℓ) → A) × (Fin (stepLen N K ℓ) → A) × ℤ ↦
          coordWord first (t.1, t.2.1)) =
        blockExtensionMeasure g hg (stepLen N K ℓ) (coordX first s) := by
      cases first <;> dsimp [coordWord, coordX]
      · exact map_blockJointMeasure_snd N K g hg hp0 ℓ s.x s.x'
      · exact map_blockJointMeasure_fst N K g hg hp0 ℓ s.x s.x'
    rw [hmarg]
    revert hlen
    generalize blockLenAt N K s.y = b
    rintro rfl
    rfl
  · have hlen : blockLenAt N K s.y = 1 := by
      unfold blockLenAt; exact dite_eq_right hbrk
    have hstep : coupStepMeasure N K g hg p s =
        (maxBlockCoupling g hg 1 s.x s.x').map
          (fun ww ↦ launchState s.x s.x' ww.1 ww.2 (s.y + 1)) :=
      coupStepMeasure_of_rem_eq_zero_of_not_isBreakingState g hg p hrem hbrk
    rw [hstep, Measure.map_map hmeas_out Measurable.of_discrete]
    have hcomp : ((fun s' : CoupState A ↦ (coordX first s', coordTargetX first s', s'.rem)) ∘
        fun ww : (Fin 1 → A) × (Fin 1 → A) ↦
          launchState s.x s.x' ww.1 ww.2 (s.y + 1)) =
        (fun w : Fin 1 → A ↦
          ((TauCeti.Probability.shift A)^[1 - 1] (prependWord w (coordX first s)),
            prependWord w (coordX first s), 1 - 1)) ∘ coordWord first := by
      cases first <;> ext ww <;>
        simp [Function.comp_apply, coordX, coordTargetX, coordWord, launchState_def]
    rw [hcomp, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    have hmarg : (maxBlockCoupling g hg 1 s.x s.x').map (coordWord first) =
        blockExtensionMeasure g hg 1 (coordX first s) := by
      cases first <;> dsimp [coordWord, coordX]
      · exact (isCoupling_maxBlockCoupling g hg 1 s.x s.x').snd_eq
      · exact (isCoupling_maxBlockCoupling g hg 1 s.x s.x').fst_eq
    rw [hmarg]
    revert hlen
    generalize blockLenAt N K s.y = b
    rintro rfl
    rfl

private lemma compProd_map_snoc_congr {n : ℕ} (g : (ℕ → A) → ℝ) (hg : IsDoeblinFunction g)
    (Q : Measure (Fin (n + 1) → (ℕ → A))) [IsFiniteMeasure Q] (r : ℕ) :
    ((Q ⊗ₘ (blockExtensionKernel g hg (r + 1)).comap
        (fun w : Fin (n + 1) → (ℕ → A) ↦ w (Fin.last n))
        (measurable_pi_apply (Fin.last n))).map
      (fun q : (Fin (n + 1) → (ℕ → A)) × (ℕ → A) ↦
        (Fin.snoc q.1 ((TauCeti.Probability.shift A)^[r] q.2), q.2))) =
    (((Q ⊗ₘ (transferKernel g hg).comap
        (fun w : Fin (n + 1) → (ℕ → A) ↦ w (Fin.last n))
        (measurable_pi_apply (Fin.last n))).map
      (fun p : (Fin (n + 1) → (ℕ → A)) × (ℕ → A) ↦ Fin.snoc p.1 p.2)) ⊗ₘ
      (blockExtensionKernel g hg r).comap
        (fun w' : Fin (n + 2) → (ℕ → A) ↦ w' (Fin.last (n + 1)))
        (measurable_pi_apply (Fin.last (n + 1)))) := by
  let last := fun w : Fin (n + 1) → (ℕ → A) ↦ w (Fin.last n)
  have hlast : Measurable last := measurable_pi_apply (Fin.last n)
  let φ : (Fin (n + 1) → (ℕ → A)) × (ℕ → A) → (Fin (n + 2) → (ℕ → A)) × (ℕ → A) :=
    fun q ↦ (Fin.snoc q.1 ((TauCeti.Probability.shift A)^[r] q.2), q.2)
  have hφ : Measurable φ :=
    ((measurable_finSnoc n).comp
      (measurable_fst.prodMk
        ((TauCeti.Probability.measurable_shift.iterate r).comp measurable_snd))).prodMk
      measurable_snd
  have hsnoc_m : Measurable (fun p : (Fin (n + 1) → (ℕ → A)) × (ℕ → A) ↦
      (Fin.snoc p.1 p.2 : Fin (n + 1 + 1) → (ℕ → A))) := measurable_finSnoc n
  refine Measure.ext_prod fun {E F} hE hF ↦ ?_
  rw [Measure.map_apply hφ (hE.prod hF), Measure.compProd_apply (hφ (hE.prod hF)),
    Measure.compProd_apply_prod hE hF]
  conv_rhs =>
    rw [← lintegral_indicator hE, lintegral_map
      (((blockExtensionKernel g hg r).comap
        (fun w' : Fin (n + 2) → (ℕ → A) ↦ w' (Fin.last (n + 1)))
        (measurable_pi_apply (Fin.last (n + 1)))).measurable_coe hF |>.indicator hE)
      hsnoc_m]
  have hinner : ∀ w : Fin (n + 1) → (ℕ → A),
      (((blockExtensionKernel g hg (r + 1)).comap last hlast) w)
          (Prod.mk w ⁻¹' (φ ⁻¹' (E ×ˢ F))) =
        ∫⁻ xNext : ℕ → A,
          E.indicator (fun w' : Fin (n + 2) → (ℕ → A) ↦
            ((blockExtensionKernel g hg r).comap
              (fun w' : Fin (n + 2) → (ℕ → A) ↦ w' (Fin.last (n + 1)))
              (measurable_pi_apply (Fin.last (n + 1)))) w' F) (Fin.snoc w xNext)
          ∂(((transferKernel g hg).comap last hlast) w) := by
    intro w
    have hmeas_snoc_w : Measurable
        (fun xNext : ℕ → A ↦ (Fin.snoc w xNext : Fin (n + 2) → (ℕ → A))) :=
      (measurable_finSnoc n).comp (measurable_const.prodMk measurable_id)
    have hpre : Prod.mk w ⁻¹' (φ ⁻¹' (E ×ˢ F)) =
        (fun tx : ℕ → A ↦ ((TauCeti.Probability.shift A)^[r] tx, tx)) ⁻¹'
          (((fun xNext : ℕ → A ↦ (Fin.snoc w xNext : Fin (n + 2) → (ℕ → A))) ⁻¹' E) ×ˢ F) := by
      ext tx; simp [φ]
    have hmeas_pair : Measurable (fun tx : ℕ → A ↦ ((TauCeti.Probability.shift A)^[r] tx, tx)) :=
      (TauCeti.Probability.measurable_shift.iterate r).prodMk measurable_id
    rw [hpre, Kernel.comap_apply,
      ← Measure.map_apply hmeas_pair ((hmeas_snoc_w hE).prod hF),
      blockExtensionKernel_apply,
      Measure.map_map hmeas_pair (measurable_of_finite _)]
    have hcomp_p : ((fun tx : ℕ → A ↦ ((TauCeti.Probability.shift A)^[r] tx, tx)) ∘
        fun u : Fin (r + 1) → A ↦ prependWord u (last w)) =
        fun u ↦
          ((TauCeti.Probability.shift A)^[r] (prependWord u (last w)), prependWord u (last w)) :=
      rfl
    rw [hcomp_p, map_blockExtensionMeasure_pair_succ g hg r (last w),
      Measure.compProd_apply ((hmeas_snoc_w hE).prod hF),
      Kernel.comap_apply]
    refine lintegral_congr fun xNext ↦ ?_
    by_cases hmem : (Fin.snoc w xNext : Fin (n + 2) → (ℕ → A)) ∈ E
    · have hpre2 : Prod.mk xNext ⁻¹'
          (((fun xNext : ℕ → A ↦ (Fin.snoc w xNext : Fin (n + 2) → (ℕ → A))) ⁻¹' E) ×ˢ F) =
          F := by
        ext tx; simp [hmem]
      rw [hpre2, indicator_of_mem hmem, Kernel.comap_apply, Fin.snoc_last]
    · have hpre2 : Prod.mk xNext ⁻¹'
          (((fun xNext : ℕ → A ↦ (Fin.snoc w xNext : Fin (n + 2) → (ℕ → A))) ⁻¹' E) ×ˢ F) =
          ∅ := by
        ext tx; simp [hmem]
      rw [hpre2, measure_empty, indicator_of_notMem hmem]
  have hrhs_eq : ∫⁻ w : Fin (n + 1) → (ℕ → A),
      ∫⁻ xNext : ℕ → A,
        E.indicator (fun w' : Fin (n + 2) → (ℕ → A) ↦
          ((blockExtensionKernel g hg r).comap
            (fun w' : Fin (n + 2) → (ℕ → A) ↦ w' (Fin.last (n + 1)))
            (measurable_pi_apply (Fin.last (n + 1)))) w' F) (Fin.snoc w xNext)
        ∂(((transferKernel g hg).comap last hlast) w) ∂Q =
      ∫⁻ p : (Fin (n + 1) → (ℕ → A)) × (ℕ → A),
        E.indicator (fun w' : Fin (n + 2) → (ℕ → A) ↦
          ((blockExtensionKernel g hg r).comap
            (fun w' : Fin (n + 2) → (ℕ → A) ↦ w' (Fin.last (n + 1)))
            (measurable_pi_apply (Fin.last (n + 1)))) w' F) (Fin.snoc p.1 p.2)
        ∂(Q ⊗ₘ (transferKernel g hg).comap last hlast) := by
    rw [Measure.lintegral_compProd]
    exact (Measurable.indicator
      (((blockExtensionKernel g hg r).comap
        (fun w' : Fin (n + 2) → (ℕ → A) ↦ w' (Fin.last (n + 1)))
        (measurable_pi_apply (Fin.last (n + 1)))).measurable_coe hF) hE).comp
      (measurable_finSnoc n)
  rw [← hrhs_eq]
  exact lintegral_congr hinner

/-! ### Inductive Joint Prefix-Target Disintegration -/

private def HasBlockTargetLaw (N K : ℕ) (g : (ℕ → A) → ℝ) (hg : IsDoeblinFunction g)
    (p : ℕ → ℝ) (hp0 : ∀ ℓ, 0 ≤ p ℓ) (hp1 : ∀ ℓ, p ℓ ≤ 1)
    (ν ν' : Measure (ℕ → A)) (first : Bool) (n : ℕ) : Prop :=
  ∃ Q : ℕ → Measure (Fin (n + 1) → (ℕ → A)),
    (∀ r : ℕ, IsFiniteMeasure (Q r)) ∧
    (∀ r : ℕ,
      ((coupledLaw N K g hg p hp0 hp1 ν ν').restrict {ω | (ω n).rem = r}).map
          (fun ω ↦ (fun i : Fin (n + 1) ↦ coordX first (ω i.1), coordTargetX first (ω n))) =
        (Q r) ⊗ₘ (blockExtensionKernel g hg r).comap
          (fun w : Fin (n + 1) → (ℕ → A) ↦ w (Fin.last n))
          (measurable_pi_apply (Fin.last n))) ∧
    (Measure.sum Q =
      (TauCeti.Probability.markovChainLaw (initMarg first ν ν') (transferKernel g hg)).map
        (fun ξ (i : Fin (n + 1)) ↦ ξ i.1))

private lemma hasBlockTargetLaw_zero (N K : ℕ) (g : (ℕ → A) → ℝ) (hg : IsDoeblinFunction g)
    (p : ℕ → ℝ) (hp0 : ∀ ℓ, 0 ≤ p ℓ) (hp1 : ∀ ℓ, p ℓ ≤ 1)
    (ν ν' : Measure (ℕ → A)) [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
    (first : Bool) :
    HasBlockTargetLaw N K g hg p hp0 hp1 ν ν' first 0 := by
  let Q0 : Measure (Fin 1 → (ℕ → A)) :=
    (initMarg first ν ν').map (fun x (_ : Fin 1) ↦ x)
  have hQ0_fin : IsFiniteMeasure Q0 := by dsimp only [Q0]; infer_instance
  refine ⟨fun r ↦ if r = 0 then Q0 else 0, ?_, ?_, ?_⟩
  · intro r
    dsimp only
    split_ifs
    · exact hQ0_fin
    · infer_instance
  · intro r
    have hmeas_pair : Measurable (fun ω : ℕ → CoupState A ↦
        (fun i : Fin 1 ↦ coordX first (ω i.1), coordTargetX first (ω 0))) :=
      (measurable_pi_iff.2 fun i ↦
        (measurable_coordX first).comp (measurable_pi_apply i.1)).prodMk
        ((measurable_coordTargetX first).comp (measurable_pi_apply 0))
    cases r with
    | zero =>
      dsimp only
      rw [ite_eq_left rfl]
      have hrest : (coupledLaw N K g hg p hp0 hp1 ν ν').restrict {ω | (ω 0).rem = 0} =
          coupledLaw N K g hg p hp0 hp1 ν ν' := by
        refine Measure.restrict_eq_self_of_ae_mem ?_
        rw [ae_iff]
        have hcompl : {a : ℕ → CoupState A | a ∉ {ω : ℕ → CoupState A | (ω 0).rem = 0}} =
            (fun ω : ℕ → CoupState A ↦ ω 0) ⁻¹' {s : CoupState A | s.rem ≠ 0} := by
          ext ω; simp
        rw [hcompl, ← Measure.map_apply (measurable_pi_apply (0 : ℕ))
          (measurable_coupState_rem (measurableSet_singleton 0)).compl, coupledLaw_def,
          TauCeti.Probability.markovChainLaw_map_eval_zero, initCoupMeasure_def]
        exact (Measure.map_apply measurable_initCoup_mk
          (measurable_coupState_rem (measurableSet_singleton 0)).compl).trans (by
          have hemp : (fun q : (ℕ → A) × (ℕ → A) ↦
              (⟨q.1, q.2, 0, 0, q.1, q.2, 0⟩ : CoupState A)) ⁻¹'
              ((fun s : CoupState A ↦ s.rem) ⁻¹' {0})ᶜ = ∅ := by ext q; simp
          rw [hemp, measure_empty])
      rw [hrest]
      refine Measure.ext_prod fun {E F} hE hF ↦ ?_
      rw [Measure.map_apply hmeas_pair (hE.prod hF), Measure.compProd_apply_prod hE hF]
      have hpre0 : (fun ω : ℕ → CoupState A ↦
          (fun i : Fin 1 ↦ coordX first (ω i.1), coordTargetX first (ω 0))) ⁻¹' (E ×ˢ F) =
          (fun ω : ℕ → CoupState A ↦ ω 0) ⁻¹'
            ((fun s : CoupState A ↦ (fun _ : Fin 1 ↦ coordX first s, coordTargetX first s)) ⁻¹'
              (E ×ˢ F)) := by
        ext ω; simp [Fin.fin_one_eq_zero]
      have hmeas_s : Measurable
          (fun s : CoupState A ↦ (fun _ : Fin 1 ↦ coordX first s, coordTargetX first s)) :=
        (measurable_pi_iff.2 fun _ ↦ measurable_coordX first).prodMk (measurable_coordTargetX first)
      rw [hpre0, ← Measure.map_apply (measurable_pi_apply (0 : ℕ)) (hmeas_s (hE.prod hF)),
        coupledLaw_def, TauCeti.Probability.markovChainLaw_map_eval_zero, initCoupMeasure_def,
        Measure.map_apply measurable_initCoup_mk (hmeas_s (hE.prod hF))]
      have hinit_q : (ν.prod ν')
          ((fun q : (ℕ → A) × (ℕ → A) ↦
            (⟨q.1, q.2, 0, 0, q.1, q.2, 0⟩ : CoupState A)) ⁻¹'
            ((fun s : CoupState A ↦ (fun _ : Fin 1 ↦ coordX first s, coordTargetX first s)) ⁻¹'
              (E ×ˢ F))) =
          (initMarg first ν ν')
            {x : ℕ → A | (fun _ : Fin 1 ↦ x) ∈ E ∧ x ∈ F} := by
        cases first <;> dsimp [initMarg, coordX, coordTargetX]
        · have hset : (fun q : (ℕ → A) × (ℕ → A) ↦
              (⟨q.1, q.2, 0, 0, q.1, q.2, 0⟩ : CoupState A)) ⁻¹'
              ((fun s : CoupState A ↦ (fun _ : Fin 1 ↦ s.x', s.targetX')) ⁻¹' (E ×ˢ F)) =
              Set.univ ×ˢ {x : ℕ → A | (fun _ : Fin 1 ↦ x) ∈ E ∧ x ∈ F} := by
            ext q; simp
          rw [hset, Measure.prod_prod, measure_univ, one_mul]
        · have hset : (fun q : (ℕ → A) × (ℕ → A) ↦
              (⟨q.1, q.2, 0, 0, q.1, q.2, 0⟩ : CoupState A)) ⁻¹'
              ((fun s : CoupState A ↦ (fun _ : Fin 1 ↦ s.x, s.targetX)) ⁻¹' (E ×ˢ F)) =
              {x : ℕ → A | (fun _ : Fin 1 ↦ x) ∈ E ∧ x ∈ F} ×ˢ Set.univ := by
            ext q; simp
          rw [hset, Measure.prod_prod, measure_univ, mul_one]
      rw [hinit_q]
      dsimp only [Q0]
      let const1 : (ℕ → A) → Fin 1 → (ℕ → A) := fun x _ ↦ x
      have hmeas_const1 : Measurable const1 := measurable_pi_iff.2 fun _ ↦ measurable_id
      have hset_lhs : {x : ℕ → A | (fun _ : Fin 1 ↦ x) ∈ E ∧ x ∈ F} =
          (const1 ⁻¹' E) ∩ F := by ext x; simp [const1]
      rw [hset_lhs, ← lintegral_indicator_one ((hmeas_const1 hE).inter hF),
        ← lintegral_indicator hE, lintegral_map
        (((blockExtensionKernel g hg 0).comap
          (fun w : Fin 1 → (ℕ → A) ↦ w (Fin.last 0))
          (measurable_pi_apply (Fin.last 0))).measurable_coe hF |>.indicator hE)
        hmeas_const1]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : const1 x ∈ E
      · rw [indicator_of_mem hx, Kernel.comap_apply, blockExtensionKernel_zero,
          Measure.dirac_apply' _ hF]
        have hconst0 : const1 x 0 = x := rfl
        by_cases hxF : x ∈ F
        · have hmem : x ∈ (const1 ⁻¹' E) ∩ F := ⟨hx, hxF⟩
          simp [hconst0, hmem, hxF]
        · have hnmem : x ∉ (const1 ⁻¹' E) ∩ F := fun h ↦ hxF h.2
          simp [hconst0, hnmem, hxF]
      · rw [indicator_of_notMem hx]
        have hnmem : x ∉ (const1 ⁻¹' E) ∩ F := fun h ↦ hx h.1
        simp [hnmem]
    | succ r =>
      dsimp only
      rw [ite_eq_right (Nat.succ_ne_zero r), Measure.compProd_zero_left]
      have hzero : (coupledLaw N K g hg p hp0 hp1 ν ν').restrict {ω | (ω 0).rem = r + 1} = 0 := by
        rw [Measure.restrict_eq_zero]
        have hpre : {ω : ℕ → CoupState A | (ω 0).rem = r + 1} =
            (fun ω : ℕ → CoupState A ↦ ω 0) ⁻¹' {s : CoupState A | s.rem = r + 1} := rfl
        rw [hpre, ← Measure.map_apply (measurable_pi_apply (0 : ℕ))
          (measurable_coupState_rem (measurableSet_singleton (r + 1))), coupledLaw_def,
          TauCeti.Probability.markovChainLaw_map_eval_zero, initCoupMeasure_def]
        exact (Measure.map_apply measurable_initCoup_mk
          (measurable_coupState_rem (measurableSet_singleton (r + 1)))).trans (by
          have hemp : (fun q : (ℕ → A) × (ℕ → A) ↦
              (⟨q.1, q.2, 0, 0, q.1, q.2, 0⟩ : CoupState A)) ⁻¹'
              ((fun s : CoupState A ↦ s.rem) ⁻¹' {r + 1}) = ∅ := by ext q; simp
          rw [hemp, measure_empty])
      rw [hzero, Measure.map_zero]
  · refine Measure.ext fun S hS ↦ ?_
    rw [Measure.sum_apply _ hS, tsum_eq_single 0]
    · simp only [↓reduceIte, Q0]
      have hcomp : (fun (ξ : ℕ → (ℕ → A)) (i : Fin 1) ↦ ξ i.1) =
          (fun (x : ℕ → A) (_ : Fin 1) ↦ x) ∘ (fun ξ : ℕ → (ℕ → A) ↦ ξ 0) := by
        ext ξ i; simp [Fin.fin_one_eq_zero i]
      have hmeas_c1 : Measurable (fun (x : ℕ → A) (_ : Fin 1) ↦ x) :=
        measurable_pi_iff.2 fun _ ↦ measurable_id
      have hmap_eq :
          (TauCeti.Probability.markovChainLaw (initMarg first ν ν') (transferKernel g hg)).map
            (fun (ξ : ℕ → (ℕ → A)) (i : Fin 1) ↦ ξ i.1) =
          (initMarg first ν ν').map (fun x (_ : Fin 1) ↦ x) := by
        rw [hcomp, ← Measure.map_map hmeas_c1 (measurable_pi_apply (0 : ℕ)),
          TauCeti.Probability.markovChainLaw_map_eval_zero]
      rw [hmap_eq]
    · intro r hr; simp [hr]

-- `Measure.ext` + `compProd` disintegration over nested `Fin (n + 2)` product spaces
private lemma step_term_rem_pos {N K : ℕ} (g : (ℕ → A) → ℝ) (hg : IsDoeblinFunction g)
    (p : ℕ → ℝ) (hp0 : ∀ ℓ, 0 ≤ p ℓ) (hp1 : ∀ ℓ, p ℓ ≤ 1)
    (ν ν' : Measure (ℕ → A)) [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
    (first : Bool) (n r' : ℕ) (Qr1 : Measure (Fin (n + 1) → (ℕ → A))) [IsFiniteMeasure Qr1]
    (hQ_disint :
      ((coupledLaw N K g hg p hp0 hp1 ν ν').restrict {ω | (ω n).rem = r' + 1}).map
          (fun ω ↦ (fun i : Fin (n + 1) ↦ coordX first (ω i.1), coordTargetX first (ω n))) =
        Qr1 ⊗ₘ (blockExtensionKernel g hg (r' + 1)).comap
          (fun w : Fin (n + 1) → (ℕ → A) ↦ w (Fin.last n))
          (measurable_pi_apply (Fin.last n))) :
    ((coupledLaw N K g hg p hp0 hp1 ν ν').restrict
        ({ω | (ω (n + 1)).rem = r'} ∩ {ω | (ω n).rem = r' + 1})).map
        (fun ω ↦ (fun i : Fin (n + 2) ↦ coordX first (ω i.1), coordTargetX first (ω (n + 1)))) =
      ((Qr1 ⊗ₘ (transferKernel g hg).comap
          (fun w : Fin (n + 1) → (ℕ → A) ↦ w (Fin.last n))
          (measurable_pi_apply (Fin.last n))).map
        (fun q : (Fin (n + 1) → (ℕ → A)) × (ℕ → A) ↦ Fin.snoc q.1 q.2)) ⊗ₘ
        (blockExtensionKernel g hg r').comap
          (fun w' : Fin (n + 2) → (ℕ → A) ↦ w' (Fin.last (n + 1)))
          (measurable_pi_apply (Fin.last (n + 1))) := by
  rw [← compProd_map_snoc_congr g hg Qr1 r', ← hQ_disint]
  have hmarkov_n := TauCeti.Probability.markovChainLaw_map_prefix_succ_eq_compProd
    (initCoupMeasure ν ν') (coupKernel N K g hg p hp0 hp1) n
  rw [← coupledLaw_def] at hmarkov_n
  have hmeas_out := measurable_coordPrefix_targetX (A := A) first n
  have hmeas_pref_s : Measurable
      (fun ω : ℕ → CoupState A ↦ (fun i : Fin (n + 1) ↦ ω i.1, ω (n + 1))) :=
    (measurable_pi_iff.2 fun i ↦ measurable_pi_apply i.1).prodMk (measurable_pi_apply (n + 1))
  have hΦ1 := measurable_prefix_coordX_snd (A := A) first n
  let Φ : (Fin (n + 1) → CoupState A) × CoupState A → (Fin (n + 2) → (ℕ → A)) × (ℕ → A) :=
    fun ws ↦
      ((Fin.snoc (fun i : Fin (n + 1) ↦ coordX first (ws.1 i)) (coordX first ws.2) :
          Fin (n + 2) → (ℕ → A)),
        coordTargetX first ws.2)
  have hΦ : Measurable Φ :=
    ((measurable_finSnoc n).comp hΦ1).prodMk ((measurable_coordTargetX first).comp measurable_snd)
  have hW1 : MeasurableSet {w : Fin (n + 1) → CoupState A | (w (Fin.last n)).rem = r' + 1} :=
    (measurable_coupState_rem.comp (measurable_pi_apply (Fin.last n)))
      (measurableSet_singleton (r' + 1))
  let B : Set ((Fin (n + 1) → CoupState A) × CoupState A) :=
    {ws | ws.2.rem = r' ∧ (ws.1 (Fin.last n)).rem = r' + 1}
  have hB : MeasurableSet B :=
    ((measurable_coupState_rem.comp measurable_snd) (measurableSet_singleton r')).inter
      ((measurable_coupState_rem.comp ((measurable_pi_apply (Fin.last n)).comp measurable_fst))
        (measurableSet_singleton (r' + 1)))
  have hmeas_rem' : MeasurableSet {ω : ℕ → CoupState A | (ω (n + 1)).rem = r'} :=
    (measurable_coupState_rem.comp (measurable_pi_apply (n + 1))) (measurableSet_singleton r')
  have hmeas_rem1 : MeasurableSet {ω : ℕ → CoupState A | (ω n).rem = r' + 1} :=
    (measurable_coupState_rem.comp (measurable_pi_apply n)) (measurableSet_singleton (r' + 1))
  have hmeas_w1 : Measurable (fun w : Fin (n + 1) → CoupState A ↦
      (fun i : Fin (n + 1) ↦ coordX first (w i),
        (TauCeti.Probability.shift A)^[r'] (coordTargetX first (w (Fin.last n))))) :=
    (measurable_pi_iff.2 fun i ↦ (measurable_coordX first).comp (measurable_pi_apply i)).prodMk
      ((TauCeti.Probability.measurable_shift.iterate r').comp
        ((measurable_coordTargetX first).comp (measurable_pi_apply (Fin.last n))))
  let w_out : (Fin (n + 1) → CoupState A) → (Fin (n + 2) → (ℕ → A)) × (ℕ → A) :=
    fun w ↦
      ((Fin.snoc (fun i : Fin (n + 1) ↦ coordX first (w i))
          ((TauCeti.Probability.shift A)^[r'] (coordTargetX first (w (Fin.last n)))) :
            Fin (n + 2) → (ℕ → A)),
        coordTargetX first (w (Fin.last n)))
  have hmeas_w_out : Measurable w_out :=
    ((measurable_finSnoc n).comp hmeas_w1).prodMk
      ((measurable_coordTargetX first).comp (measurable_pi_apply (Fin.last n)))
  refine Measure.ext fun S hS ↦ ?_
  rw [Measure.map_apply hmeas_out hS, Measure.restrict_apply' (hmeas_rem'.inter hmeas_rem1)]
  have hpre_eq : (fun ω : ℕ → CoupState A ↦
      (fun i : Fin (n + 2) ↦ coordX first (ω i.1), coordTargetX first (ω (n + 1)))) ⁻¹' S ∩
      ({ω | (ω (n + 1)).rem = r'} ∩ {ω | (ω n).rem = r' + 1}) =
      (fun ω : ℕ → CoupState A ↦ (fun i : Fin (n + 1) ↦ ω i.1, ω (n + 1))) ⁻¹'
        (Φ ⁻¹' S ∩ B) := by
    ext ω
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, Φ, B]
    have hfst : (Fin.snoc (fun i : Fin (n + 1) ↦ coordX first (ω i.1))
          (coordX first (ω (n + 1))) : Fin (n + 2) → (ℕ → A)) =
        fun i : Fin (n + 2) ↦ coordX first (ω i.1) := by
      ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
    rw [hfst]
    rfl
  rw [hpre_eq, ← Measure.map_apply hmeas_pref_s ((hΦ hS).inter hB),
    hmarkov_n, ← Measure.restrict_apply' hB, ← Measure.map_apply hΦ hS,
    map_compProd_restrict_of_fiber
      ((coupledLaw N K g hg p hp0 hp1 ν ν').map (fun ω (i : Fin (n + 1)) ↦ ω i.1))
      ((coupKernel N K g hg p hp0 hp1).comap
        (fun w : Fin (n + 1) → CoupState A ↦ w (Fin.last n))
        (measurable_pi_apply (Fin.last n)))
      hW1 hB hΦ (fun w ↦ Measure.dirac (w_out w))
      (fun w {T} hT ↦ ?_) hS]
  · have hW1_P : (fun ω : ℕ → CoupState A ↦ fun i : Fin (n + 1) ↦ ω i.1) ⁻¹'
        {w : Fin (n + 1) → CoupState A | (w (Fin.last n)).rem = r' + 1} =
        {ω : ℕ → CoupState A | (ω n).rem = r' + 1} := by ext ω; simp
    have hrhs_eq : ∫⁻ w in {w : Fin (n + 1) → CoupState A | (w (Fin.last n)).rem = r' + 1},
        Measure.dirac (w_out w) S
        ∂((coupledLaw N K g hg p hp0 hp1 ν ν').map (fun ω (i : Fin (n + 1)) ↦ ω i.1)) =
        (((coupledLaw N K g hg p hp0 hp1 ν ν').map
          (fun ω (i : Fin (n + 1)) ↦ ω i.1)).restrict
            {w : Fin (n + 1) → CoupState A | (w (Fin.last n)).rem = r' + 1}).map w_out S := by
      rw [Measure.map_apply hmeas_w_out hS, Measure.restrict_apply' hW1,
        ← lintegral_indicator_one ((hmeas_w_out hS).inter hW1),
        ← lintegral_indicator hW1]
      refine lintegral_congr fun w ↦ ?_
      by_cases hw_rem : (w (Fin.last n)).rem = r' + 1
      · rw [indicator_of_mem hw_rem, Measure.dirac_apply' _ hS]
        by_cases hw : w_out w ∈ S
        · simp [hw, hw_rem]
        · simp [hw]
      · rw [indicator_of_notMem hw_rem]
        have hnot : w ∉ w_out ⁻¹' S ∩ {w | (w (Fin.last n)).rem = r' + 1} := fun h ↦ hw_rem h.2
        simp [hnot]
    have hmeas_snoc_q : Measurable (fun q : (Fin (n + 1) → (ℕ → A)) × (ℕ → A) ↦
        ((Fin.snoc q.1 ((TauCeti.Probability.shift A)^[r'] q.2) : Fin (n + 2) → (ℕ → A)), q.2)) :=
      ((measurable_finSnoc n).comp (measurable_fst.prodMk
        ((TauCeti.Probability.measurable_shift.iterate r').comp measurable_snd))).prodMk
        measurable_snd
    have hmeas_coord_pair : Measurable (fun ω : ℕ → CoupState A ↦
        (fun i : Fin (n + 1) ↦ coordX first (ω i.1), coordTargetX first (ω n))) :=
      (measurable_pi_iff.2 fun i : Fin (n + 1) ↦
        (measurable_coordX first).comp (measurable_pi_apply i.1)).prodMk
        ((measurable_coordTargetX first).comp (measurable_pi_apply n))
    rw [hrhs_eq, ← hW1_P,
      Measure.restrict_map (measurable_pi_iff.2 fun i ↦ measurable_pi_apply i.1) hW1,
      Measure.map_map hmeas_w_out (measurable_pi_iff.2 fun i ↦ measurable_pi_apply i.1)]
    change (Measure.map
        ((fun q : (Fin (n + 1) → (ℕ → A)) × (ℕ → A) ↦
            ((Fin.snoc q.1 ((TauCeti.Probability.shift A)^[r'] q.2) :
              Fin (n + 2) → (ℕ → A)), q.2)) ∘
          (fun ω : ℕ → CoupState A ↦
            (fun i : Fin (n + 1) ↦ coordX first (ω i.1), coordTargetX first (ω n))))
        ((coupledLaw N K g hg p hp0 hp1 ν ν').restrict
          ((fun ω i ↦ ω i.1) ⁻¹' {w | (w (Fin.last n)).rem = r' + 1}))) S = _
    rw [← Measure.map_map hmeas_snoc_q hmeas_coord_pair]
  · rw [Kernel.comap_apply, coupKernel_apply]
    have hcomp_Φ : (fun s' : CoupState A ↦ Φ (w, s')) = Φ ∘ Prod.mk w := rfl
    rw [hcomp_Φ, Measure.map_apply (hΦ.comp measurable_prodMk_left) hT,
      Measure.restrict_apply' (measurable_prodMk_left hB)]
    by_cases hw : (w (Fin.last n)).rem = r' + 1
    · rw [indicator_of_mem hw]
      have hr_ne : (w (Fin.last n)).rem ≠ 0 := by omega
      rw [coupStepMeasure_of_rem_ne_zero g hg p hr_ne,
        Measure.dirac_apply' _ ((hΦ.comp measurable_prodMk_left hT).inter
          (measurable_prodMk_left hB))]
      have hrem_sr : (stepRemState (w (Fin.last n))).rem = r' := by
        rw [stepRemState_def]; dsimp only; omega
      have hx_sr : coordX first (stepRemState (w (Fin.last n))) =
          (TauCeti.Probability.shift A)^[r'] (coordTargetX first (w (Fin.last n))) := by
        rw [coordX_stepRemState, hw, Nat.add_sub_cancel]
      have htx_sr : coordTargetX first (stepRemState (w (Fin.last n))) =
          coordTargetX first (w (Fin.last n)) :=
        coordTargetX_stepRemState first (w (Fin.last n))
      rw [Measure.dirac_apply' _ hT]
      have hΦ_eq : Φ (w, stepRemState (w (Fin.last n))) = w_out w := by
        simp [Φ, w_out, hx_sr, htx_sr]
      have hB_mem : stepRemState (w (Fin.last n)) ∈ Prod.mk w ⁻¹' B := by
        simp [B, hrem_sr, hw]
      by_cases hmem : w_out w ∈ T
      · have hm1 : stepRemState (w (Fin.last n)) ∈
            ((Φ ∘ Prod.mk w) ⁻¹' T) ∩ (Prod.mk w ⁻¹' B) :=
          ⟨by simpa [Function.comp_apply, hΦ_eq] using hmem, hB_mem⟩
        rw [indicator_of_mem hm1, indicator_of_mem hmem]
        rfl
      · have hm1 : stepRemState (w (Fin.last n)) ∉
            ((Φ ∘ Prod.mk w) ⁻¹' T) ∩ (Prod.mk w ⁻¹' B) := fun h ↦
          hmem (by simpa [Function.comp_apply, hΦ_eq] using h.1)
        rw [indicator_of_notMem hm1, indicator_of_notMem hmem]
    · rw [indicator_of_notMem hw]
      have hemp : ((Φ ∘ Prod.mk w) ⁻¹' T) ∩ (Prod.mk w ⁻¹' B) = ∅ := by
        ext s'
        simp only [B, mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        exact fun ⟨_, _, h2⟩ ↦ hw h2
      rw [hemp, measure_empty]

-- `Measure.ext` + `compProd` disintegration over nested `Fin (n + 2)` product spaces
private lemma step_term_rem_zero {N K : ℕ} (hN : 1 ≤ N) (hK : 2 ≤ K)
    (g : (ℕ → A) → ℝ) (hg : IsDoeblinFunction g)
    (p : ℕ → ℝ) (hp0 : ∀ ℓ, 0 ≤ p ℓ) (hp1 : ∀ ℓ, p ℓ ≤ 1)
    (ν ν' : Measure (ℕ → A)) [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
    (first : Bool) (n r' : ℕ) :
    ((coupledLaw N K g hg p hp0 hp1 ν ν').restrict
        ({ω | (ω (n + 1)).rem = r'} ∩ {ω | (ω n).rem = 0})).map
        (fun ω ↦ (fun i : Fin (n + 2) ↦ coordX first (ω i.1), coordTargetX first (ω (n + 1)))) =
      ((((((coupledLaw N K g hg p hp0 hp1 ν ν').restrict
          ({ω | (ω n).rem = 0} ∩ {ω | blockLenAt N K (ω n).y = r' + 1})).map
          (fun ω (i : Fin (n + 1)) ↦ coordX first (ω i.1))) ⊗ₘ
        (transferKernel g hg).comap
          (fun w : Fin (n + 1) → (ℕ → A) ↦ w (Fin.last n))
          (measurable_pi_apply (Fin.last n))).map
        (fun q : (Fin (n + 1) → (ℕ → A)) × (ℕ → A) ↦ Fin.snoc q.1 q.2)) ⊗ₘ
        (blockExtensionKernel g hg r').comap
          (fun w' : Fin (n + 2) → (ℕ → A) ↦ w' (Fin.last (n + 1)))
          (measurable_pi_apply (Fin.last (n + 1)))) := by
  have hQ0b_fin : IsFiniteMeasure
      (((coupledLaw N K g hg p hp0 hp1 ν ν').restrict
        ({ω | (ω n).rem = 0} ∩ {ω | blockLenAt N K (ω n).y = r' + 1})).map
        (fun ω (i : Fin (n + 1)) ↦ coordX first (ω i.1))) :=
    Measure.isFiniteMeasure_map _ _
  rw [← compProd_map_snoc_congr g hg _ r']
  have hmarkov_n := TauCeti.Probability.markovChainLaw_map_prefix_succ_eq_compProd
    (initCoupMeasure ν ν') (coupKernel N K g hg p hp0 hp1) n
  rw [← coupledLaw_def] at hmarkov_n
  have hmeas_out := measurable_coordPrefix_targetX (A := A) first n
  have hmeas_pref_s : Measurable
      (fun ω : ℕ → CoupState A ↦ (fun i : Fin (n + 1) ↦ ω i.1, ω (n + 1))) :=
    (measurable_pi_iff.2 fun i ↦ measurable_pi_apply i.1).prodMk (measurable_pi_apply (n + 1))
  have hΦ1 := measurable_prefix_coordX_snd (A := A) first n
  let Φ : (Fin (n + 1) → CoupState A) × CoupState A → (Fin (n + 2) → (ℕ → A)) × (ℕ → A) :=
    fun ws ↦
      ((Fin.snoc (fun i : Fin (n + 1) ↦ coordX first (ws.1 i)) (coordX first ws.2) :
          Fin (n + 2) → (ℕ → A)),
        coordTargetX first ws.2)
  have hΦ : Measurable Φ :=
    ((measurable_finSnoc n).comp hΦ1).prodMk ((measurable_coordTargetX first).comp measurable_snd)
  have hW0 : MeasurableSet
      ({w : Fin (n + 1) → CoupState A | (w (Fin.last n)).rem = 0} ∩
        {w | blockLenAt N K (w (Fin.last n)).y = r' + 1}) :=
    ((measurable_coupState_rem.comp (measurable_pi_apply (Fin.last n)))
      (measurableSet_singleton 0)).inter
      (((measurable_blockLenAt N K).comp
        (measurable_coupState_y.comp (measurable_pi_apply (Fin.last n))))
        (measurableSet_singleton (r' + 1)))
  let B : Set ((Fin (n + 1) → CoupState A) × CoupState A) :=
    {ws | ws.2.rem = r' ∧ (ws.1 (Fin.last n)).rem = 0}
  have hB : MeasurableSet B :=
    ((measurable_coupState_rem.comp measurable_snd) (measurableSet_singleton r')).inter
      ((measurable_coupState_rem.comp ((measurable_pi_apply (Fin.last n)).comp measurable_fst))
        (measurableSet_singleton 0))
  have hmeas_rem' : MeasurableSet {ω : ℕ → CoupState A | (ω (n + 1)).rem = r'} :=
    (measurable_coupState_rem.comp (measurable_pi_apply (n + 1))) (measurableSet_singleton r')
  have hmeas_rem0 : MeasurableSet {ω : ℕ → CoupState A | (ω n).rem = 0} :=
    (measurable_coupState_rem.comp (measurable_pi_apply n)) (measurableSet_singleton 0)
  refine Measure.ext fun S hS ↦ ?_
  rw [Measure.map_apply hmeas_out hS, Measure.restrict_apply' (hmeas_rem'.inter hmeas_rem0)]
  have hpre_eq : (fun ω : ℕ → CoupState A ↦
      (fun i : Fin (n + 2) ↦ coordX first (ω i.1), coordTargetX first (ω (n + 1)))) ⁻¹' S ∩
      ({ω | (ω (n + 1)).rem = r'} ∩ {ω | (ω n).rem = 0}) =
      (fun ω : ℕ → CoupState A ↦ (fun i : Fin (n + 1) ↦ ω i.1, ω (n + 1))) ⁻¹'
        (Φ ⁻¹' S ∩ B) := by
    ext ω
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, Φ, B]
    have hfst : (Fin.snoc (fun i : Fin (n + 1) ↦ coordX first (ω i.1))
          (coordX first (ω (n + 1))) : Fin (n + 2) → (ℕ → A)) =
        fun i : Fin (n + 2) ↦ coordX first (ω i.1) := by
      ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
    rw [hfst]
    rfl
  rw [hpre_eq, ← Measure.map_apply hmeas_pref_s ((hΦ hS).inter hB),
    hmarkov_n, ← Measure.restrict_apply' hB, ← Measure.map_apply hΦ hS,
    map_compProd_restrict_of_fiber
      ((coupledLaw N K g hg p hp0 hp1 ν ν').map (fun ω (i : Fin (n + 1)) ↦ ω i.1))
      ((coupKernel N K g hg p hp0 hp1).comap
        (fun w : Fin (n + 1) → CoupState A ↦ w (Fin.last n))
        (measurable_pi_apply (Fin.last n)))
      hW0 hB hΦ
      (fun w ↦ (blockExtensionMeasure g hg (r' + 1) (coordX first (w (Fin.last n)))).map
        (fun u : Fin (r' + 1) → A ↦
          (Fin.snoc (fun i : Fin (n + 1) ↦ coordX first (w i))
            ((TauCeti.Probability.shift A)^[r'] (prependWord u (coordX first (w (Fin.last n))))),
            prependWord u (coordX first (w (Fin.last n))))))
      (fun w {T} hT ↦ ?_) hS]
  · have hW0_P : (fun ω : ℕ → CoupState A ↦ fun i : Fin (n + 1) ↦ ω i.1) ⁻¹'
        ({w : Fin (n + 1) → CoupState A | (w (Fin.last n)).rem = 0} ∩
          {w | blockLenAt N K (w (Fin.last n)).y = r' + 1}) =
        {ω : ℕ → CoupState A | (ω n).rem = 0} ∩
          {ω : ℕ → CoupState A | blockLenAt N K (ω n).y = r' + 1} := by
      ext ω; simp
    have hQ0b_eq :
        ((coupledLaw N K g hg p hp0 hp1 ν ν').restrict
          ({ω | (ω n).rem = 0} ∩ {ω | blockLenAt N K (ω n).y = r' + 1})).map
          (fun ω (i : Fin (n + 1)) ↦ coordX first (ω i.1)) =
        (((coupledLaw N K g hg p hp0 hp1 ν ν').map
          (fun ω (i : Fin (n + 1)) ↦ ω i.1)).restrict
            ({w : Fin (n + 1) → CoupState A | (w (Fin.last n)).rem = 0} ∩
              {w | blockLenAt N K (w (Fin.last n)).y = r' + 1})).map
          (fun w (i : Fin (n + 1)) ↦ coordX first (w i)) := by
      rw [← hW0_P, Measure.restrict_map
        (measurable_pi_iff.2 fun i ↦ measurable_pi_apply i.1) hW0]
      symm
      exact Measure.map_map
        (measurable_pi_iff.2 fun i : Fin (n + 1) ↦
          (measurable_coordX first).comp (measurable_pi_apply i))
        (measurable_pi_iff.2 fun i : Fin (n + 1) ↦ measurable_pi_apply i.1)
    let snoc_pair : (Fin (n + 1) → (ℕ → A)) × (ℕ → A) → (Fin (n + 2) → (ℕ → A)) × (ℕ → A) :=
      fun q ↦ ((Fin.snoc q.1 ((TauCeti.Probability.shift A)^[r'] q.2) : Fin (n + 2) → (ℕ → A)), q.2)
    have hmeas_snoc_pair : Measurable snoc_pair :=
      ((measurable_finSnoc n).comp
        (measurable_fst.prodMk
          ((TauCeti.Probability.measurable_shift.iterate r').comp measurable_snd))).prodMk
        measurable_snd
    have hmeas_wcoord : Measurable (fun w : Fin (n + 1) → CoupState A ↦
        fun i : Fin (n + 1) ↦ coordX first (w i)) :=
      measurable_pi_iff.2 fun i : Fin (n + 1) ↦
        (measurable_coordX first).comp (measurable_pi_apply i)
    rw [Measure.map_apply hmeas_snoc_pair hS,
      Measure.compProd_apply (hmeas_snoc_pair hS),
      hQ0b_eq]
    have hK_meas : Measurable (fun a : Fin (n + 1) → (ℕ → A) ↦
        (((blockExtensionKernel g hg (r' + 1)).comap
          (fun w : Fin (n + 1) → (ℕ → A) ↦ w (Fin.last n))
          (measurable_pi_apply (Fin.last n))) a) (Prod.mk a ⁻¹' (snoc_pair ⁻¹' S))) :=
      Kernel.measurable_kernel_prodMk_left (hmeas_snoc_pair hS)
    change _ = ∫⁻ a : Fin (n + 1) → (ℕ → A),
      (((blockExtensionKernel g hg (r' + 1)).comap
        (fun w : Fin (n + 1) → (ℕ → A) ↦ w (Fin.last n))
        (measurable_pi_apply (Fin.last n))) a) (Prod.mk a ⁻¹' (snoc_pair ⁻¹' S))
      ∂(Measure.map (fun w : Fin (n + 1) → CoupState A ↦
          fun i : Fin (n + 1) ↦ coordX first (w i))
        ((Measure.map (fun ω (i : Fin (n + 1)) ↦ ω i.1)
          (coupledLaw N K g hg p hp0 hp1 ν ν')).restrict
          ({w : Fin (n + 1) → CoupState A | (w (Fin.last n)).rem = 0} ∩
            {w | blockLenAt N K (w (Fin.last n)).y = r' + 1})))
    rw [lintegral_map hK_meas hmeas_wcoord]
    refine setLIntegral_congr_fun hW0 fun w _ ↦ ?_
    rw [Measure.map_apply (measurable_of_finite _) hS, Kernel.comap_apply,
      blockExtensionKernel_apply,
      Measure.map_apply (measurable_of_finite _) (measurable_prodMk_left (hmeas_snoc_pair hS))]
    rfl
  · rw [Kernel.comap_apply, coupKernel_apply]
    have hmeas_22 : Measurable (fun t : (ℕ → A) × (ℕ → A) × ℕ ↦ t.2.2) :=
      measurable_snd.comp measurable_snd
    by_cases hw : w ∈
        ({w : Fin (n + 1) → CoupState A | (w (Fin.last n)).rem = 0} ∩
          {w | blockLenAt N K (w (Fin.last n)).y = r' + 1})
    · rw [indicator_of_mem hw]
      have hr0 : (w (Fin.last n)).rem = 0 := hw.1
      have hlen : blockLenAt N K (w (Fin.last n)).y = r' + 1 := hw.2
      have hrest_eq : (coupStepMeasure N K g hg p (w (Fin.last n))).restrict
          (Prod.mk w ⁻¹' B) =
          coupStepMeasure N K g hg p (w (Fin.last n)) := by
        refine Measure.restrict_eq_self_of_ae_mem ?_
        have hmap_rem := congrArg (Measure.map (fun t : (ℕ → A) × (ℕ → A) × ℕ ↦ t.2.2))
          (map_coupStepMeasure_coord_of_rem_eq_zero hN hK g hg hp0 first hr0)
        rw [Measure.map_map hmeas_22
          ((measurable_coordX first).prodMk
            ((measurable_coordTargetX first).prodMk measurable_coupState_rem)),
          Measure.map_map hmeas_22 (measurable_of_finite _)] at hmap_rem
        change (coupStepMeasure N K g hg p (w (Fin.last n))).map (fun s' : CoupState A ↦ s'.rem) =
            (blockExtensionMeasure g hg (blockLenAt N K (w (Fin.last n)).y)
              (coordX first (w (Fin.last n)))).map
                (fun _ : Fin (blockLenAt N K (w (Fin.last n)).y) → A ↦
                  blockLenAt N K (w (Fin.last n)).y - 1) at hmap_rem
        have h1 := congrFun (congrArg DFunLike.coe hmap_rem) {r'}ᶜ
        rw [Measure.map_apply measurable_coupState_rem (measurableSet_singleton r').compl,
          Measure.map_apply (measurable_of_finite _) (measurableSet_singleton r').compl] at h1
        have hemp : (fun _ : Fin (blockLenAt N K (w (Fin.last n)).y) → A ↦
            blockLenAt N K (w (Fin.last n)).y - 1) ⁻¹' {r'}ᶜ = ∅ := by
          ext _; simp [hlen]
        rw [hemp, measure_empty] at h1
        rw [ae_iff]
        have hsub : (Prod.mk w ⁻¹' B)ᶜ ⊆ (fun s' : CoupState A ↦ s'.rem) ⁻¹' {r'}ᶜ := by
          intro s' hs'
          simp only [B, mem_compl_iff, mem_preimage, mem_singleton_iff, mem_ofPred_eq] at hs' ⊢
          exact fun hr' ↦ hs' ⟨hr', hr0⟩
        exact measure_mono_null hsub h1
      rw [hrest_eq]
      have hmeas_w_snoc1 : Measurable (fun t : (ℕ → A) × (ℕ → A) × ℕ ↦
          (fun i : Fin (n + 1) ↦ coordX first (w i), t.1)) :=
        measurable_const.prodMk measurable_fst
      have hmeas_w_snoc : Measurable (fun t : (ℕ → A) × (ℕ → A) × ℕ ↦
          ((Fin.snoc (fun i : Fin (n + 1) ↦ coordX first (w i)) t.1 : Fin (n + 2) → (ℕ → A)),
            t.2.1)) :=
        ((measurable_finSnoc n).comp hmeas_w_snoc1).prodMk (measurable_fst.comp measurable_snd)
      have hcomp_f : (fun s' : CoupState A ↦ Φ (w, s')) =
          (fun t : (ℕ → A) × (ℕ → A) × ℕ ↦
            ((Fin.snoc (fun i : Fin (n + 1) ↦ coordX first (w i)) t.1 : Fin (n + 2) → (ℕ → A)),
              t.2.1)) ∘
            (fun s' : CoupState A ↦ (coordX first s', coordTargetX first s', s'.rem)) := rfl
      rw [hcomp_f, ← Measure.map_map hmeas_w_snoc
        ((measurable_coordX first).prodMk
          ((measurable_coordTargetX first).prodMk measurable_coupState_rem)),
        map_coupStepMeasure_coord_of_rem_eq_zero hN hK g hg hp0 first hr0,
        Measure.map_map hmeas_w_snoc (measurable_of_finite _)]
      revert hlen
      generalize blockLenAt N K (w (Fin.last n)).y = b
      rintro rfl
      rfl
    · rw [indicator_of_notMem hw]
      change (((coupStepMeasure N K g hg p (w (Fin.last n))).restrict (Prod.mk w ⁻¹' B)).map
        (Φ ∘ Prod.mk w)) T = 0
      rw [Measure.map_apply (hΦ.comp measurable_prodMk_left) hT,
        Measure.restrict_apply' (measurable_prodMk_left hB)]
      by_cases hr0 : (w (Fin.last n)).rem = 0
      · have hlen_ne : blockLenAt N K (w (Fin.last n)).y ≠ r' + 1 := fun hl ↦ hw ⟨hr0, hl⟩
        have hmap_rem := congrArg (Measure.map (fun t : (ℕ → A) × (ℕ → A) × ℕ ↦ t.2.2))
          (map_coupStepMeasure_coord_of_rem_eq_zero hN hK g hg hp0 first hr0)
        rw [Measure.map_map hmeas_22
          ((measurable_coordX first).prodMk
            ((measurable_coordTargetX first).prodMk measurable_coupState_rem)),
          Measure.map_map hmeas_22 (measurable_of_finite _)] at hmap_rem
        change (coupStepMeasure N K g hg p (w (Fin.last n))).map (fun s' : CoupState A ↦ s'.rem) =
            (blockExtensionMeasure g hg (blockLenAt N K (w (Fin.last n)).y)
              (coordX first (w (Fin.last n)))).map
                (fun _ : Fin (blockLenAt N K (w (Fin.last n)).y) → A ↦
                  blockLenAt N K (w (Fin.last n)).y - 1) at hmap_rem
        have hzero_rem : (coupStepMeasure N K g hg p (w (Fin.last n)))
            {s' : CoupState A | s'.rem = r'} = 0 := by
          have h1 := congrFun (congrArg DFunLike.coe hmap_rem) {r'}
          rw [Measure.map_apply measurable_coupState_rem (measurableSet_singleton r'),
            Measure.map_apply (measurable_of_finite _) (measurableSet_singleton r')] at h1
          have hemp : (fun _ : Fin (blockLenAt N K (w (Fin.last n)).y) → A ↦
              blockLenAt N K (w (Fin.last n)).y - 1) ⁻¹' {r'} = ∅ := by
            ext _
            simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
            have hpos := one_le_blockLenAt hN hK (w (Fin.last n)).y
            omega
          rw [hemp, measure_empty] at h1
          exact h1
        exact measure_mono_null (fun _ hs' ↦ hs'.2.1) hzero_rem
      · have hemp : ((Φ ∘ Prod.mk w) ⁻¹' T) ∩ (Prod.mk w ⁻¹' B) = ∅ := by
          ext s'
          simp only [B, mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
          exact fun ⟨_, _, h2⟩ ↦ hr0 h2
        rw [hemp, measure_empty]

-- `Measure.ext` + countable `Measure.sum` partition over remainder states
private lemma hasBlockTargetLaw_succ {N K : ℕ} (hN : 1 ≤ N) (hK : 2 ≤ K)
    (g : (ℕ → A) → ℝ) (hg : IsDoeblinFunction g)
    (p : ℕ → ℝ) (hp0 : ∀ ℓ, 0 ≤ p ℓ) (hp1 : ∀ ℓ, p ℓ ≤ 1)
    (ν ν' : Measure (ℕ → A)) [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
    (first : Bool) (n : ℕ)
    (ih : HasBlockTargetLaw N K g hg p hp0 hp1 ν ν' first n) :
    HasBlockTargetLaw N K g hg p hp0 hp1 ν ν' first (n + 1) := by
  obtain ⟨Q, hQ_fin, hQ_disint, hQ_sum⟩ := ih
  let P := coupledLaw N K g hg p hp0 hp1 ν ν'
  let last := fun w : Fin (n + 1) → (ℕ → A) ↦ w (Fin.last n)
  have hlast : Measurable last := measurable_pi_apply (Fin.last n)
  let Q0b : ℕ → Measure (Fin (n + 1) → (ℕ → A)) := fun b ↦
    (P.restrict ({ω : ℕ → CoupState A | (ω n).rem = 0} ∩
      {ω : ℕ → CoupState A | blockLenAt N K (ω n).y = b})).map
      (fun ω (i : Fin (n + 1)) ↦ coordX first (ω i.1))
  have hQ0b_fin : ∀ b, IsFiniteMeasure (Q0b b) := fun _ ↦ Measure.isFiniteMeasure_map _ _
  have hQ0b_sum : Measure.sum (fun m : ℕ ↦ Q0b (m + 1)) = Q 0 := by
    have hdisj : ∀ i j : ℕ, i ≠ j → Disjoint
        {ω : ℕ → CoupState A | blockLenAt N K (ω n).y = i + 1}
        {ω : ℕ → CoupState A | blockLenAt N K (ω n).y = j + 1} := by
      intro i j hij
      rw [Set.disjoint_left]
      intro ω h1 h2
      simp only [mem_ofPred_eq] at h1 h2
      exact hij (by omega)
    have hunion : (⋃ m : ℕ, {ω : ℕ → CoupState A | blockLenAt N K (ω n).y = m + 1}) =
        Set.univ := by
      ext ω
      simp only [mem_iUnion, mem_ofPred_eq, mem_univ, iff_true]
      have hpos := one_le_blockLenAt hN hK (ω n).y
      exact ⟨blockLenAt N K (ω n).y - 1, by omega⟩
    have hmeas_b : ∀ m : ℕ, MeasurableSet
        {ω : ℕ → CoupState A | blockLenAt N K (ω n).y = m + 1} := fun m ↦
      ((measurable_blockLenAt N K).comp (measurable_coupState_y.comp (measurable_pi_apply n)))
        (measurableSet_singleton (m + 1))
    have hmeas_rem0 : MeasurableSet {ω : ℕ → CoupState A | (ω n).rem = 0} :=
      (measurable_coupState_rem.comp (measurable_pi_apply n)) (measurableSet_singleton 0)
    let prefX : (ℕ → CoupState A) → Fin (n + 1) → (ℕ → A) :=
      fun ω i ↦ coordX first (ω i.1)
    have hmeas_pref : Measurable prefX :=
      measurable_pi_iff.2 fun i ↦ (measurable_coordX first).comp (measurable_pi_apply i.1)
    have hQ0_eq : Q 0 = (P.restrict {ω : ℕ → CoupState A | (ω n).rem = 0}).map prefX := by
      have hf := congrArg Measure.fst (hQ_disint 0)
      rw [Measure.fst_compProd] at hf
      have hfst : ((P.restrict {ω : ℕ → CoupState A | (ω n).rem = 0}).map
          (fun ω ↦ (prefX ω, coordTargetX first (ω n)))).fst =
          (P.restrict {ω : ℕ → CoupState A | (ω n).rem = 0}).map prefX :=
        Measure.fst_map_prodMk hmeas_pref
          ((measurable_coordTargetX first).comp (measurable_pi_apply n))
      exact hf.symm.trans hfst
    rw [hQ0_eq]
    refine Measure.ext fun S hS ↦ ?_
    rw [Measure.sum_apply _ hS, Measure.map_apply hmeas_pref hS]
    have hterm : ∀ m : ℕ, Q0b (m + 1) S =
        (P.restrict {ω : ℕ → CoupState A | (ω n).rem = 0})
          ((prefX ⁻¹' S) ∩ {ω : ℕ → CoupState A | blockLenAt N K (ω n).y = m + 1}) := by
      intro m
      dsimp only [Q0b]
      rw [Measure.map_apply hmeas_pref hS,
        Measure.restrict_apply' (hmeas_rem0.inter (hmeas_b m)),
        Measure.restrict_apply' hmeas_rem0]
      congr 1; ext ω; simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq]; tauto
    simp_rw [hterm]
    rw [← measure_iUnion
      (fun i j hij ↦ (hdisj i j hij).mono inter_subset_right inter_subset_right)
      (fun m ↦ (hmeas_pref hS).inter (hmeas_b m)),
      ← inter_iUnion, hunion, inter_univ]
  let Q' : ℕ → Measure (Fin (n + 2) → (ℕ → A)) := fun r' ↦
    ((Q (r' + 1) + Q0b (r' + 1)) ⊗ₘ (transferKernel g hg).comap last hlast).map
      (fun p : (Fin (n + 1) → (ℕ → A)) × (ℕ → A) ↦ Fin.snoc p.1 p.2)
  refine ⟨Q', fun _ ↦ Measure.isFiniteMeasure_map _ _, fun r' ↦ ?_, ?_⟩
  · have hmeas_rem' : MeasurableSet {ω : ℕ → CoupState A | (ω (n + 1)).rem = r'} :=
      (measurable_coupState_rem.comp (measurable_pi_apply (n + 1))) (measurableSet_singleton r')
    have hmeas_rem1 : MeasurableSet {ω : ℕ → CoupState A | (ω n).rem = r' + 1} :=
      (measurable_coupState_rem.comp (measurable_pi_apply n)) (measurableSet_singleton (r' + 1))
    have hmeas_rem0 : MeasurableSet {ω : ℕ → CoupState A | (ω n).rem = 0} :=
      (measurable_coupState_rem.comp (measurable_pi_apply n)) (measurableSet_singleton 0)
    have hae_rem : ∀ᵐ ω ∂P, (ω (n + 1)).rem = r' → (ω n).rem = r' + 1 ∨ (ω n).rem = 0 := by
      have hpair := TauCeti.Probability.markovChainLaw_map_pair_succ
        (initCoupMeasure ν ν') (coupKernel N K g hg p hp0 hp1) n
      rw [← coupledLaw_def] at hpair
      have hset_eq : {q : CoupState A × CoupState A |
          q.2.rem = r' → q.1.rem = r' + 1 ∨ q.1.rem = 0} =
          {q : CoupState A × CoupState A | q.2.rem = r'}ᶜ ∪
            ({q : CoupState A × CoupState A | q.1.rem = r' + 1} ∪
              {q : CoupState A × CoupState A | q.1.rem = 0}) := by
        ext q; simp [imp_iff_not_or]
      have hmsnd : MeasurableSet {q : CoupState A × CoupState A |
          q.2.rem = r' → q.1.rem = r' + 1 ∨ q.1.rem = 0} := by
        rw [hset_eq]
        exact ((measurable_coupState_rem.comp measurable_snd)
          (measurableSet_singleton r')).compl.union
          (((measurable_coupState_rem.comp measurable_fst) (measurableSet_singleton (r' + 1))).union
            ((measurable_coupState_rem.comp measurable_fst) (measurableSet_singleton 0)))
      have hae_pair : ∀ᵐ q ∂(P.map (fun ω : ℕ → CoupState A ↦ (ω n, ω (n + 1)))),
          q.2.rem = r' → q.1.rem = r' + 1 ∨ q.1.rem = 0 := by
        rw [hpair, Measure.ae_compProd_iff hmsnd]
        refine ae_of_all _ fun s ↦ ?_
        rw [coupKernel_apply]
        by_cases hrem : s.rem ≠ 0
        · rw [coupStepMeasure_of_rem_ne_zero g hg p hrem]
          refine (ae_dirac_iff (hmsnd.preimage measurable_prodMk_left)).mpr ?_
          change (stepRemState s).rem = r' → s.rem = r' + 1 ∨ s.rem = 0
          intro hr'
          left
          rw [stepRemState_def] at hr'
          dsimp only at hr'
          omega
        · exact ae_of_all _ fun _ _ ↦ Or.inr (not_ne_iff.mp hrem)
      exact (ae_map_iff (f := fun ω : ℕ → CoupState A ↦ (ω n, ω (n + 1)))
        (p := fun q : CoupState A × CoupState A ↦ q.2.rem = r' → q.1.rem = r' + 1 ∨ q.1.rem = 0)
        ((measurable_pi_apply n).prodMk (measurable_pi_apply (n + 1))).aemeasurable
        hmsnd).mp hae_pair
    have hsplit_rest : P.restrict {ω : ℕ → CoupState A | (ω (n + 1)).rem = r'} =
        P.restrict ({ω | (ω (n + 1)).rem = r'} ∩ {ω | (ω n).rem = r' + 1}) +
          P.restrict ({ω | (ω (n + 1)).rem = r'} ∩ {ω | (ω n).rem = 0}) := by
      refine Measure.ext fun S hS ↦ ?_
      rw [FunLike.coe_add, Pi.add_apply,
        Measure.restrict_apply' hmeas_rem',
        Measure.restrict_apply' (hmeas_rem'.inter hmeas_rem1),
        Measure.restrict_apply' (hmeas_rem'.inter hmeas_rem0)]
      have hdisj_s : Disjoint
          (S ∩ ({ω : ℕ → CoupState A | (ω (n + 1)).rem = r'} ∩ {ω | (ω n).rem = r' + 1}))
          (S ∩ ({ω : ℕ → CoupState A | (ω (n + 1)).rem = r'} ∩ {ω | (ω n).rem = 0})) := by
        rw [Set.disjoint_left]
        intro ω h1 h2
        simp only [mem_inter_iff, mem_ofPred_eq] at h1 h2
        exact absurd h2.2.2 (by omega)
      rw [← measure_union hdisj_s (hS.inter (hmeas_rem'.inter hmeas_rem0))]
      refine measure_congr (hae_rem.mono fun ω hω ↦ ?_)
      simp only [mem_inter_iff, mem_ofPred_eq, mem_union]
      exact ⟨fun h ↦ (hω h.2).imp (fun hr1 ↦ ⟨h.1, h.2, hr1⟩) (fun hr0 ↦ ⟨h.1, h.2, hr0⟩),
        fun h ↦ h.elim (fun h1 ↦ ⟨h1.1, h1.2.1⟩) (fun h0 ↦ ⟨h0.1, h0.2.1⟩)⟩
    have hmeas_out := measurable_coordPrefix_targetX (A := A) first n
    dsimp only [P, Q']
    rw [hsplit_rest, Measure.map_add _ _ hmeas_out,
      step_term_rem_pos g hg p hp0 hp1 ν ν' first n r' (Q (r' + 1)) (hQ_disint (r' + 1)),
      step_term_rem_zero hN hK g hg p hp0 hp1 ν ν' first n r',
      ← Measure.compProd_add_left,
      ← Measure.map_add _ _ (measurable_finSnoc n),
      ← Measure.compProd_add_left]
  · let snocMap : (Fin (n + 1) → (ℕ → A)) × (ℕ → A) → Fin (n + 2) → (ℕ → A) :=
      fun p ↦ Fin.snoc p.1 p.2
    have hsnoc : Measurable snocMap := measurable_finSnoc n
    have hsum_Q : Measure.sum (fun r' : ℕ ↦ Q (r' + 1) + Q0b (r' + 1)) = Measure.sum Q := by
      refine Measure.ext fun S hS ↦ ?_
      rw [Measure.sum_apply _ hS, Measure.sum_apply _ hS]
      have htsum0 : ∑' i : ℕ, (Q i) S = (Q 0) S + ∑' i : ℕ, (Q (i + 1)) S := by
        rw [tsum_eq_add_tsum_ite (0 : ℕ)]
        congr 1
        rw [ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat]
        refine le_antisymm (iSup_le fun m ↦ ?_) (iSup_le fun m ↦ ?_)
        · cases m with
          | zero => simp
          | succ m =>
            rw [Finset.sum_range_succ']
            simpa using le_iSup (fun k ↦ ∑ i ∈ Finset.range k, (Q (i + 1)) S) m
        · refine le_trans ?_
            (le_iSup (fun k ↦ ∑ i ∈ Finset.range k, @ite ℝ≥0∞ (i = 0)
              (Classical.propDecidable (i = 0)) 0 ((Q i) S)) (m + 1))
          rw [Finset.sum_range_succ']
          simp
      rw [htsum0, ← hQ0b_sum, Measure.sum_apply _ hS]
      simp only [FunLike.coe_add, Pi.add_apply, tsum_add]
      ring
    refine Measure.ext fun S hS ↦ ?_
    rw [Measure.sum_apply _ hS]
    have hterm : ∀ r' : ℕ, Q' r' S =
        ((Q (r' + 1) + Q0b (r' + 1)) ⊗ₘ (transferKernel g hg).comap last hlast)
          (snocMap ⁻¹' S) := fun r' ↦
      Measure.map_apply hsnoc hS
    simp_rw [hterm]
    rw [← Measure.sum_apply _ (hsnoc hS),
      ← Measure.compProd_sum_left, hsum_Q, hQ_sum]
    have hcomp_mc : (fun (ξ : ℕ → (ℕ → A)) (i : Fin (n + 2)) ↦ ξ i.1) =
        snocMap ∘ (fun ξ : ℕ → (ℕ → A) ↦ (fun i : Fin (n + 1) ↦ ξ i.1, ξ (n + 1))) := by
      ext ξ i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [snocMap]
    have hmc_step :
        (TauCeti.Probability.markovChainLaw (initMarg first ν ν') (transferKernel g hg)).map
          (fun (ξ : ℕ → (ℕ → A)) (i : Fin (n + 2)) ↦ ξ i.1) =
        (((TauCeti.Probability.markovChainLaw (initMarg first ν ν') (transferKernel g hg)).map
          (fun (ξ : ℕ → (ℕ → A)) (i : Fin (n + 1)) ↦ ξ i.1)) ⊗ₘ
          (transferKernel g hg).comap last hlast).map snocMap := by
      rw [hcomp_mc, ← Measure.map_map hsnoc
        ((measurable_pi_iff.2 fun i ↦ measurable_pi_apply i.1).prodMk
          (measurable_pi_apply (n + 1))),
        TauCeti.Probability.markovChainLaw_map_prefix_succ_eq_compProd]
    rw [hmc_step, Measure.map_apply hsnoc hS]

private theorem map_coupledLaw_coord {N K : ℕ} (hN : 1 ≤ N) (hK : 2 ≤ K)
    (g : (ℕ → A) → ℝ) (hg : IsDoeblinFunction g)
    (p : ℕ → ℝ) (hp0 : ∀ ℓ, 0 ≤ p ℓ) (hp1 : ∀ ℓ, p ℓ ≤ 1)
    (ν ν' : Measure (ℕ → A)) [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
    (first : Bool) :
    (coupledLaw N K g hg p hp0 hp1 ν ν').map (fun ω n ↦ coordX first (ω n)) =
      TauCeti.Probability.markovChainLaw (initMarg first ν ν') (transferKernel g hg) := by
  have hall : ∀ n : ℕ, HasBlockTargetLaw N K g hg p hp0 hp1 ν ν' first n := by
    intro n
    induction n with
    | zero => exact hasBlockTargetLaw_zero N K g hg p hp0 hp1 ν ν' first
    | succ n ih => exact hasBlockTargetLaw_succ hN hK g hg p hp0 hp1 ν ν' first n ih
  apply Eq.symm
  apply TauCeti.Probability.measure_eq_of_prefixProj_map_eq
  intro n
  obtain ⟨Q, _, hQ_disint, hQ_sum⟩ := hall n
  let prefX : (ℕ → CoupState A) → Fin (n + 1) → (ℕ → A) := fun ω i ↦ coordX first (ω i.1)
  have hmeas_pref : Measurable prefX :=
    measurable_pi_iff.2 fun i ↦ (measurable_coordX first).comp (measurable_pi_apply i.1)
  have hpre_n : (coupledLaw N K g hg p hp0 hp1 ν ν').map prefX =
      (TauCeti.Probability.markovChainLaw (initMarg first ν ν') (transferKernel g hg)).map
        (fun ξ (i : Fin (n + 1)) ↦ ξ i.1) := by
    rw [← hQ_sum]
    have hdisj : ∀ i j : ℕ, i ≠ j → Disjoint
        {ω : ℕ → CoupState A | (ω n).rem = i}
        {ω : ℕ → CoupState A | (ω n).rem = j} := by
      intro i j hij
      rw [Set.disjoint_left]; intro ω h1 h2; exact hij (h1.symm.trans h2)
    have hunion : (⋃ r : ℕ, {ω : ℕ → CoupState A | (ω n).rem = r}) = Set.univ := by
      ext ω; simp
    have hmeas_r : ∀ r : ℕ, MeasurableSet {ω : ℕ → CoupState A | (ω n).rem = r} := fun r ↦
      (measurable_coupState_rem.comp (measurable_pi_apply n)) (measurableSet_singleton r)
    refine Measure.ext fun S hS ↦ ?_
    rw [Measure.map_apply hmeas_pref hS, Measure.sum_apply _ hS]
    have hterm : ∀ r : ℕ, Q r S =
        (coupledLaw N K g hg p hp0 hp1 ν ν')
          ((prefX ⁻¹' S) ∩ {ω : ℕ → CoupState A | (ω n).rem = r}) := by
      intro r
      have hf := congrArg Measure.fst (hQ_disint r)
      rw [Measure.fst_compProd] at hf
      have hfst : (((coupledLaw N K g hg p hp0 hp1 ν ν').restrict
          {ω : ℕ → CoupState A | (ω n).rem = r}).map
          (fun ω ↦ (prefX ω, coordTargetX first (ω n)))).fst =
          ((coupledLaw N K g hg p hp0 hp1 ν ν').restrict
          {ω : ℕ → CoupState A | (ω n).rem = r}).map prefX :=
        Measure.fst_map_prodMk hmeas_pref
          ((measurable_coordTargetX first).comp (measurable_pi_apply n))
      have hQr : Q r = ((coupledLaw N K g hg p hp0 hp1 ν ν').restrict
          {ω : ℕ → CoupState A | (ω n).rem = r}).map prefX := hf.symm.trans hfst
      rw [hQr, Measure.map_apply hmeas_pref hS, Measure.restrict_apply' (hmeas_r r)]
    simp_rw [hterm]
    rw [← measure_iUnion
      (fun i j hij ↦ (hdisj i j hij).mono inter_subset_right inter_subset_right)
      (fun r ↦ (hmeas_pref hS).inter (hmeas_r r)),
      ← inter_iUnion, hunion, inter_univ]
  have hcomp_proj : TauCeti.Probability.prefixProj (ℕ → A) n =
      (fun (w : Fin (n + 1) → (ℕ → A)) (i : Fin n) ↦ w i.castSucc) ∘
        (fun ξ : ℕ → (ℕ → A) ↦ fun i : Fin (n + 1) ↦ ξ i.1) := by
    ext ξ i; simp
  have hmeas_cast : Measurable (fun (w : Fin (n + 1) → (ℕ → A)) (i : Fin n) ↦ w i.castSucc) :=
    measurable_pi_iff.2 fun i ↦ measurable_pi_apply i.castSucc
  have hmeas_coord : Measurable (fun (ω : ℕ → CoupState A) (k : ℕ) ↦ coordX first (ω k)) :=
    measurable_pi_iff.2 fun k ↦ (measurable_coordX first).comp (measurable_pi_apply k)
  rw [Measure.map_map (TauCeti.Probability.measurable_prefixProj n) hmeas_coord,
    hcomp_proj, Function.comp_assoc]
  have hcomp_left : ((fun ξ : ℕ → (ℕ → A) ↦ fun i : Fin (n + 1) ↦ ξ i.1) ∘
      fun ω : ℕ → CoupState A ↦ fun k : ℕ ↦ coordX first (ω k)) = prefX := rfl
  rw [← Measure.map_map hmeas_cast
    ((measurable_pi_iff.2 fun i ↦ measurable_pi_apply i.1).comp hmeas_coord),
    hcomp_left, hpre_n,
    Measure.map_map hmeas_cast (measurable_pi_iff.2 fun i ↦ measurable_pi_apply i.1)]

/-- Marginal trajectory law of the first coordinate `(x^(n))_{n ≥ 0}` under `coupledLaw`
(`main.tex:575-605`). -/
theorem map_coupledLaw_x {N K : ℕ} (hN : 1 ≤ N) (hK : 2 ≤ K)
    (g : (ℕ → A) → ℝ) (hg : IsDoeblinFunction g)
    (p : ℕ → ℝ) (hp0 : ∀ ℓ, 0 ≤ p ℓ) (hp1 : ∀ ℓ, p ℓ ≤ 1)
    (ν ν' : Measure (ℕ → A)) [IsProbabilityMeasure ν] [IsProbabilityMeasure ν'] :
    (coupledLaw N K g hg p hp0 hp1 ν ν').map (fun ω n ↦ (ω n).x) =
      TauCeti.Probability.markovChainLaw ν (transferKernel g hg) :=
  map_coupledLaw_coord hN hK g hg p hp0 hp1 ν ν' true

/-- Marginal trajectory law of the second coordinate `(x'^(n))_{n ≥ 0}` under `coupledLaw`
(`main.tex:575-605`). -/
theorem map_coupledLaw_x' {N K : ℕ} (hN : 1 ≤ N) (hK : 2 ≤ K)
    (g : (ℕ → A) → ℝ) (hg : IsDoeblinFunction g)
    (p : ℕ → ℝ) (hp0 : ∀ ℓ, 0 ≤ p ℓ) (hp1 : ∀ ℓ, p ℓ ≤ 1)
    (ν ν' : Measure (ℕ → A)) [IsProbabilityMeasure ν] [IsProbabilityMeasure ν'] :
    (coupledLaw N K g hg p hp0 hp1 ν ν').map (fun ω n ↦ (ω n).x') =
      TauCeti.Probability.markovChainLaw ν' (transferKernel g hg) :=
  map_coupledLaw_coord hN hK g hg p hp0 hp1 ν ν' false

end CoordinateMarginals

end Papers.arxiv_2303_13891
