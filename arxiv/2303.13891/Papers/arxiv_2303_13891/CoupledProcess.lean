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

public import PaperLib.Dynamics.SymbolicDynamics.DoeblinMeasure
public import Papers.arxiv_2303_13891.BlockCoupling
public import Papers.arxiv_2303_13891.AssociatedMarkovChain

/-!
# Macro-Block Coupled Process `(x^(n), x'^(n), Y^(n))`

Construction and marginal/agreement analysis of the coupled Markov chain
`(x^(n), x'^(n), Y^(n))_{n ≥ 0}` from Section 2 (`\label{sec:pfmn}`, `main.tex:535-620`) of
`arXiv:2303.13891` (*Doeblin measures: uniqueness and mixing properties*,
Berger–Conache–Johansson–Öberg):

* Macro-block state `CoupState A` storing `(x, x', y, rem, targetX, targetX', targetY)` so that
  blocks of length `b_ℓ = stepLen N K ℓ` evolve deterministically at intermediate steps while
  preserving `agreementLength x^(n) x'^(n) ≥ Y^(n)` at every time `n : ℕ`.
* Transition measure `coupStepMeasure`, Markov kernel `coupKernel`, initial distribution
  `initCoupMeasure`, and canonical Ionescu–Tulcea trajectory law `coupledLaw`.
* Pathwise agreement lower bound `ae_forall_agreementLength_ge` (`main.tex:555-563`).
* Marginal trajectory law identifications (`map_coupledLaw_x`, `map_coupledLaw_x'`,
  `map_coupledLaw_y`, `main.tex:565-620`).

## Source correspondence

* `main.tex` (Section 2 `\label{sec:pfmn}`, `main.tex:535-620`):
  * Coupled chain `(x^(n), x'^(n), Y^(n))`: `CoupState`, `coupStepMeasure`, `coupKernel`,
    `initCoupMeasure`, `coupledLaw`.
  * Pathwise agreement invariant `\kappa(x^{(n)}, x'^{(n)}) \ge Y^{(n)}`:
    `ae_forall_agreementLength_ge`.
  * Marginal laws of `x^(n)`, `x'^(n)`, and `Y^(n)`:
    `map_coupledLaw_x`, `map_coupledLaw_x'`, `map_coupledLaw_y`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators Topology

namespace Papers.arxiv_2303_13891

open SymbolicDynamics.FullShift

/-! ### Coupled Process State Space -/

section CoupledState

/-- State of the macro-block coupled process `(x^(n), x'^(n), Y^(n))`, storing the remaining
block duration `rem` and the macro-block endpoints `(targetX, targetX', targetY)` so that
intermediate steps evolve deterministically while preserving `agreementLength x x' ≥ y`. -/
@[ext] structure CoupState (A : Type*) where
  /-- Current trajectory of the first coupled process. -/
  x : ℕ → A
  /-- Current trajectory of the second coupled process. -/
  x' : ℕ → A
  /-- Current state of the auxiliary Markov chain `Y^(n)`. -/
  y : ℤ
  /-- Number of deterministic single-shift steps remaining in the active macro-block. -/
  rem : ℕ
  /-- Pre-sampled trajectory of the first process at the end of the active macro-block. -/
  targetX : ℕ → A
  /-- Pre-sampled trajectory of the second process at the end of the active macro-block. -/
  targetX' : ℕ → A
  /-- Pre-sampled state of `Y` at the end of the active macro-block. -/
  targetY : ℤ

private abbrev CoupProd (A : Type*) :=
  (ℕ → A) × (ℕ → A) × ℤ × ℕ × (ℕ → A) × (ℕ → A) × ℤ

private def coupToProd {A : Type*} (s : CoupState A) : CoupProd A :=
  (s.x, s.x', s.y, s.rem, s.targetX, s.targetX', s.targetY)

private def coupOfProd {A : Type*} (p : CoupProd A) : CoupState A :=
  ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2⟩

instance instMeasurableSpaceCoupState {A : Type*} [MeasurableSpace A] :
    MeasurableSpace (CoupState A) :=
  MeasurableSpace.comap
    (fun s : CoupState A ↦ (s.x, s.x', s.y, s.rem, s.targetX, s.targetX', s.targetY))
    inferInstance

private lemma measurable_coupToProd {A : Type*} [MeasurableSpace A] :
    Measurable (coupToProd (A := A)) :=
  (measurable_iff_comap_le (m₁ := instMeasurableSpaceCoupState)).mpr le_rfl

private lemma measurable_coupOfProd {A : Type*} [MeasurableSpace A] :
    Measurable (coupOfProd (A := A)) := by
  rw [measurable_iff_comap_le]
  intro s hs
  rcases hs with ⟨t, ⟨u, hu, rfl⟩, rfl⟩
  have hpre : coupOfProd ⁻¹'
      ((fun s : CoupState A ↦ (s.x, s.x', s.y, s.rem, s.targetX, s.targetX', s.targetY)) ⁻¹' u) =
      u := by
    ext p; rfl
  rwa [hpre]

instance instMeasurableSingletonClassCoupState {A : Type*} [MeasurableSpace A]
    [MeasurableSingletonClass A] : MeasurableSingletonClass (CoupState A) where
  measurableSet_singleton s := by
    have heq : ({s} : Set (CoupState A)) = coupToProd ⁻¹' {coupToProd s} := by
      ext t
      simp only [mem_singleton_iff, mem_preimage, coupToProd, Prod.mk.injEq, CoupState.ext_iff]
    rw [heq]
    exact measurable_coupToProd (measurableSet_singleton _)

theorem measurable_coupState_x {A : Type*} [MeasurableSpace A] :
    Measurable (fun s : CoupState A ↦ s.x) :=
  measurable_fst.comp measurable_coupToProd

theorem measurable_coupState_x' {A : Type*} [MeasurableSpace A] :
    Measurable (fun s : CoupState A ↦ s.x') :=
  (measurable_fst.comp measurable_snd).comp measurable_coupToProd

theorem measurable_coupState_y {A : Type*} [MeasurableSpace A] :
    Measurable (fun s : CoupState A ↦ s.y) :=
  (measurable_fst.comp (measurable_snd.comp measurable_snd)).comp measurable_coupToProd

theorem measurable_coupState_rem {A : Type*} [MeasurableSpace A] :
    Measurable (fun s : CoupState A ↦ s.rem) :=
  (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))).comp
    measurable_coupToProd

theorem measurable_coupState_targetX {A : Type*} [MeasurableSpace A] :
    Measurable (fun s : CoupState A ↦ s.targetX) :=
  (measurable_fst.comp
    (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))).comp
    measurable_coupToProd

theorem measurable_coupState_targetX' {A : Type*} [MeasurableSpace A] :
    Measurable (fun s : CoupState A ↦ s.targetX') :=
  (measurable_fst.comp (measurable_snd.comp
    (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))).comp
    measurable_coupToProd

theorem measurable_coupState_targetY {A : Type*} [MeasurableSpace A] :
    Measurable (fun s : CoupState A ↦ s.targetY) :=
  (measurable_snd.comp (measurable_snd.comp
    (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))).comp
    measurable_coupToProd

private lemma measurable_coupState_mk {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    {fx fx' ftx ftx' : Ω → ℕ → A} {fy fty : Ω → ℤ} {frem : Ω → ℕ}
    (hfx : Measurable fx) (hfx' : Measurable fx') (hfy : Measurable fy) (hfrem : Measurable frem)
    (hftx : Measurable ftx) (hftx' : Measurable ftx') (hfty : Measurable fty) :
    Measurable (fun ω ↦ (⟨fx ω, fx' ω, fy ω, frem ω, ftx ω, ftx' ω, fty ω⟩ : CoupState A)) :=
  measurable_coupOfProd.comp
    (hfx.prodMk (hfx'.prodMk (hfy.prodMk (hfrem.prodMk (hftx.prodMk (hftx'.prodMk hfty))))))

theorem measurable_eval_nat_shift {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    {fx : Ω → ℕ → A} (hfx : Measurable fx) {fk : Ω → ℕ} (hfk : Measurable fk) (i : ℕ) :
    Measurable (fun ω ↦ fx ω (i + fk ω)) := by
  intro S hS
  have heq : (fun ω ↦ fx ω (i + fk ω)) ⁻¹' S =
      ⋃ k : ℕ, (fk ⁻¹' {k}) ∩ ((fun ω ↦ fx ω (i + k)) ⁻¹' S) := by
    ext ω
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
    exact ⟨fun h ↦ ⟨fk ω, rfl, h⟩, fun ⟨k, hk, h⟩ ↦ hk ▸ h⟩
  rw [heq]
  exact MeasurableSet.iUnion fun k ↦
    (hfk (measurableSet_singleton k)).inter (((measurable_pi_apply (i + k)).comp hfx) hS)

private lemma measurable_map_of_countable {Ω α β : Type*} [MeasurableSpace Ω]
    [Countable α] [MeasurableSpace α] [DiscreteMeasurableSpace α] [MeasurableSpace β]
    {μ : Ω → Measure α} (hμ : Measurable μ) {f : Ω → α → β}
    (hf : ∀ a : α, Measurable (fun ω ↦ f ω a)) :
    Measurable (fun ω ↦ (μ ω).map (f ω)) := by
  refine Measure.measurable_of_measurable_coe _ fun E hE ↦ ?_
  have heq : (fun ω ↦ ((μ ω).map (f ω)) E) =
      fun ω ↦ ∑' a : α, μ ω {a} * E.indicator (1 : β → ℝ≥0∞) (f ω a) := by
    ext ω
    rw [Measure.map_apply Measurable.of_discrete hE]
    conv_lhs => rw [← (μ ω).sum_smul_dirac]
    rw [Measure.sum_apply _ (Measurable.of_discrete hE)]
    refine tsum_congr fun a ↦ ?_
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (Measurable.of_discrete hE)]
    by_cases ha : f ω a ∈ E <;> simp [ha]
  rw [heq]
  refine Measurable.tsum fun a ↦ Measurable.mul ?_ ?_
  · exact (Measure.measurable_coe (measurableSet_singleton a)).comp hμ
  · exact (measurable_one.indicator hE).comp (hf a)

/-- Launch a macro-block of length `b ≥ 1` from `(x, x')` with sampled words `(w, w')` and
target `Y`-endpoint `ty`. -/
@[expose] def launchState {A : Type*} {b : ℕ} (x x' : ℕ → A) (w w' : Fin b → A) (ty : ℤ) :
    CoupState A :=
  let tx := prependWord w x
  let tx' := prependWord w' x'
  let r := b - 1
  let y1 : ℤ := ty - (r : ℤ)
  ⟨(TauCeti.Probability.shift A)^[r] tx, (TauCeti.Probability.shift A)^[r] tx',
    y1, r, tx, tx', ty⟩

theorem launchState_def {A : Type*} {b : ℕ} (x x' : ℕ → A) (w w' : Fin b → A) (ty : ℤ) :
    launchState x x' w w' ty =
      let tx := prependWord w x
      let tx' := prependWord w' x'
      let r := b - 1
      let y1 : ℤ := ty - (r : ℤ)
      ⟨(TauCeti.Probability.shift A)^[r] tx, (TauCeti.Probability.shift A)^[r] tx',
        y1, r, tx, tx', ty⟩ := rfl

/-- Deterministic 1-step advance when `s.rem > 0`. -/
@[expose] def stepRemState {A : Type*} (s : CoupState A) : CoupState A :=
  let r := s.rem - 1
  ⟨(TauCeti.Probability.shift A)^[r] s.targetX, (TauCeti.Probability.shift A)^[r] s.targetX',
    s.targetY - (r : ℤ), r, s.targetX, s.targetX', s.targetY⟩

theorem stepRemState_def {A : Type*} (s : CoupState A) :
    stepRemState s =
      let r := s.rem - 1
      ⟨(TauCeti.Probability.shift A)^[r] s.targetX, (TauCeti.Probability.shift A)^[r] s.targetX',
        s.targetY - (r : ℤ), r, s.targetX, s.targetX', s.targetY⟩ := rfl

private lemma measurable_launchState {A : Type*} [MeasurableSpace A] {b : ℕ} :
    Measurable (fun q : (ℕ → A) × (ℕ → A) × (Fin b → A) × (Fin b → A) × ℤ ↦
      launchState q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) := by
  unfold launchState
  have htx : Measurable (fun q : (ℕ → A) × (ℕ → A) × (Fin b → A) × (Fin b → A) × ℤ ↦
      prependWord q.2.2.1 q.1) := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    simp only [prependWord_def]
    split_ifs with hi
    · exact (measurable_pi_apply (⟨i, hi⟩ : Fin b)).comp
        (measurable_fst.comp (measurable_snd.comp measurable_snd))
    · exact (measurable_pi_apply (i - b)).comp measurable_fst
  have htx' : Measurable (fun q : (ℕ → A) × (ℕ → A) × (Fin b → A) × (Fin b → A) × ℤ ↦
      prependWord q.2.2.2.1 q.2.1) := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    simp only [prependWord_def]
    split_ifs with hi
    · exact (measurable_pi_apply (⟨i, hi⟩ : Fin b)).comp
        (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
    · exact (measurable_pi_apply (i - b)).comp (measurable_fst.comp measurable_snd)
  exact measurable_coupState_mk
    ((TauCeti.Probability.measurable_shift.iterate (b - 1)).comp htx)
    ((TauCeti.Probability.measurable_shift.iterate (b - 1)).comp htx')
    ((measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))).sub
      measurable_const)
    measurable_const htx htx'
    (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))

private lemma measurable_stepRemState {A : Type*} [MeasurableSpace A] :
    Measurable (stepRemState (A := A)) := by
  unfold stepRemState
  have hr : Measurable (fun s : CoupState A ↦ s.rem - 1) :=
    measurable_coupState_rem.sub measurable_const
  have hstepX :
      Measurable (fun s : CoupState A ↦ (TauCeti.Probability.shift A)^[s.rem - 1] s.targetX) := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    have heq :
        (fun s : CoupState A ↦ ((TauCeti.Probability.shift A)^[s.rem - 1] s.targetX) i) =
        fun s : CoupState A ↦ s.targetX (i + (s.rem - 1)) := by
      ext s; rw [shift_iterate_apply]
    rw [heq]
    exact measurable_eval_nat_shift measurable_coupState_targetX hr i
  have hstepX' :
      Measurable (fun s : CoupState A ↦
        (TauCeti.Probability.shift A)^[s.rem - 1] s.targetX') := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    have heq :
        (fun s : CoupState A ↦ ((TauCeti.Probability.shift A)^[s.rem - 1] s.targetX') i) =
        fun s : CoupState A ↦ s.targetX' (i + (s.rem - 1)) := by
      ext s; rw [shift_iterate_apply]
    rw [heq]
    exact measurable_eval_nat_shift measurable_coupState_targetX' hr i
  exact measurable_coupState_mk hstepX hstepX'
    (measurable_coupState_targetY.sub (Measurable.of_discrete.comp hr))
    hr measurable_coupState_targetX measurable_coupState_targetX' measurable_coupState_targetY

end CoupledState

/-! ### Block Extension Kernel & Prefix Identities -/

section BlockKernel

variable {A : Type*} [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
  [MeasurableSpace A] [BorelSpace A]

/-- Kernel sending `x : ℕ → A` to the distribution of `prependWord p x` under `ξ_x^b`. -/
@[expose] noncomputable def blockExtensionKernel (g : (ℕ → A) → ℝ) (hg : IsDoeblinFunction g)
    (b : ℕ) : Kernel (ℕ → A) (ℕ → A) where
  toFun x := (blockExtensionMeasure g hg b x).map (fun p ↦ prependWord p x)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have hfun : (fun x : ℕ → A ↦
        ((blockExtensionMeasure g hg b x).map (fun p ↦ prependWord p x)) s) =
        fun x : ℕ → A ↦ ∑ p : Fin b → A,
          ENNReal.ofReal (blockWeight g b x p) * s.indicator (1 : (ℕ → A) → ℝ≥0∞)
            (prependWord p x) := by
      ext x
      have hmeas_pw : Measurable (fun p : Fin b → A ↦ prependWord p x) := measurable_of_finite _
      rw [Measure.map_apply hmeas_pw hs, blockExtensionMeasure_def,
        Measure.sum_apply _ (hmeas_pw hs), tsum_fintype]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (hmeas_pw hs)]
      by_cases hp : prependWord p x ∈ s <;> simp [hp]
    rw [hfun]
    refine Finset.measurable_sum _ fun p _ ↦ ?_
    have hmeas_w : Measurable (fun x : ℕ → A ↦ blockWeight g b x p) := by
      simp only [blockWeight_def]
      refine Finset.measurable_prod _ fun k _ ↦ hg.continuous.measurable.comp ?_
      exact (TauCeti.Probability.measurable_shift.iterate k).comp (measurable_prependWord p)
    have hmeas_ind : Measurable (fun x : ℕ → A ↦
        s.indicator (1 : (ℕ → A) → ℝ≥0∞) (prependWord p x)) :=
      (measurable_one.indicator hs).comp (measurable_prependWord p)
    exact (ENNReal.measurable_ofReal.comp hmeas_w).mul hmeas_ind

theorem blockExtensionKernel_apply (g : (ℕ → A) → ℝ) (hg : IsDoeblinFunction g)
    (b : ℕ) (x : ℕ → A) :
    blockExtensionKernel g hg b x =
      (blockExtensionMeasure g hg b x).map (fun p ↦ prependWord p x) := rfl

instance isMarkovKernel_blockExtensionKernel (g : (ℕ → A) → ℝ) (hg : IsDoeblinFunction g)
    (b : ℕ) : IsMarkovKernel (blockExtensionKernel g hg b) := by
  refine ⟨fun x ↦ ?_⟩
  rw [blockExtensionKernel_apply]
  have hmeas_pw : Measurable (fun p : Fin b → A ↦ prependWord p x) := measurable_of_finite _
  refine ⟨?_⟩
  rw [Measure.map_apply hmeas_pw MeasurableSet.univ, Set.preimage_univ, measure_univ]

theorem blockExtensionKernel_zero (g : (ℕ → A) → ℝ) (hg : IsDoeblinFunction g) (x : ℕ → A) :
    blockExtensionKernel g hg 0 x = Measure.dirac x := by
  rw [blockExtensionKernel_apply, map_prependWord_blockExtensionMeasure, Function.iterate_zero,
    id_eq]

omit [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A] in
private lemma prependWord_snoc_eq {b : ℕ} (p : Fin (b + 1) → A) (x : ℕ → A) :
    prependWord p x = prependWord (Fin.init p) (prependSymbol (p (Fin.last b)) x) := by
  ext i
  rw [prependWord_def, prependWord_def]
  by_cases hib : i < b
  · have hib1 : i < b + 1 := Nat.lt_succ_of_lt hib
    simp [hib, hib1, Fin.init_def]
  · have hge : b ≤ i := not_lt.mp hib
    by_cases heq : i = b
    · subst heq
      simp [Fin.last]
    · have hgt : b < i := Nat.lt_of_le_of_ne hge (Ne.symm heq)
      have hsub : i - b = (i - (b + 1)) + 1 := by omega
      simp [hib, not_lt.mpr (show b + 1 ≤ i from hgt), hsub]

omit [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A] in
private lemma shift_iterate_prependWord_snoc {b : ℕ} (p : Fin (b + 1) → A) (x : ℕ → A) :
    (TauCeti.Probability.shift A)^[b] (prependWord p x) = prependSymbol (p (Fin.last b)) x := by
  ext i
  rw [shift_iterate_apply]
  cases i with
  | zero =>
    rw [zero_add, prependWord_of_lt p x (Nat.lt_succ_self b)]
    simp [Fin.last]
  | succ n =>
    rw [prependWord_of_ge p x (by omega : b + 1 ≤ n + 1 + b)]
    have hsub : n + 1 + b - (b + 1) = n := by omega
    simp [hsub]

omit [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A] in
private lemma blockWeight_snoc {b : ℕ} (g : (ℕ → A) → ℝ) (x : ℕ → A) (p : Fin (b + 1) → A) :
    blockWeight g (b + 1) x p =
      blockWeight g b (prependSymbol (p (Fin.last b)) x) (Fin.init p) *
        g (prependSymbol (p (Fin.last b)) x) := by
  rw [blockWeight_def, Finset.prod_range_succ, shift_iterate_prependWord_snoc,
    blockWeight_def]
  congr 1
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [prependWord_snoc_eq]

theorem map_blockExtensionMeasure_pair_succ (g : (ℕ → A) → ℝ) (hg : IsDoeblinFunction g)
    (b : ℕ) (x : ℕ → A) :
    (blockExtensionMeasure g hg (b + 1) x).map
        (fun p ↦ ((TauCeti.Probability.shift A)^[b] (prependWord p x), prependWord p x)) =
      (transferKernel g hg x) ⊗ₘ blockExtensionKernel g hg b := by
  refine Measure.ext_prod fun {E F} hE hF ↦ ?_
  have hmeas_pair : Measurable
      (fun p : Fin (b + 1) → A ↦
        ((TauCeti.Probability.shift A)^[b] (prependWord p x), prependWord p x)) :=
    measurable_of_finite _
  rw [Measure.map_apply hmeas_pair (hE.prod hF), Measure.compProd_apply_prod hE hF,
    ← lintegral_indicator hE, blockExtensionMeasure_def,
    Measure.sum_apply _ (hmeas_pair (hE.prod hF)), tsum_fintype,
    transferKernel_apply, lintegral_sum_measure, tsum_fintype]
  rw [← Fintype.sum_equiv (Fin.snocEquiv fun _ : Fin (b + 1) ↦ A)
    (fun aq : A × (Fin b → A) ↦
      (ENNReal.ofReal (blockWeight g (b + 1) x (Fin.snoc aq.2 aq.1)) •
        Measure.dirac (Fin.snoc aq.2 aq.1))
        ((fun p ↦ ((TauCeti.Probability.shift A)^[b] (prependWord p x), prependWord p x)) ⁻¹'
          (E ×ˢ F)))
    (fun p : Fin (b + 1) → A ↦
      (ENNReal.ofReal (blockWeight g (b + 1) x p) • Measure.dirac p)
        ((fun p ↦ ((TauCeti.Probability.shift A)^[b] (prependWord p x), prependWord p x)) ⁻¹'
          (E ×ˢ F)))
    (fun _ ↦ rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [lintegral_smul_measure,
    lintegral_dirac' _ (((blockExtensionKernel g hg b).measurable_coe hF).indicator hE)]
  by_cases ha : prependSymbol a x ∈ E
  · have ha_ind : E.indicator (fun y ↦ blockExtensionKernel g hg b y F) (prependSymbol a x) =
        blockExtensionKernel g hg b (prependSymbol a x) F := indicator_of_mem ha _
    rw [ha_ind, blockExtensionKernel_apply]
    have hmeas_pw : Measurable (fun q : Fin b → A ↦ prependWord q (prependSymbol a x)) :=
      measurable_of_finite _
    rw [Measure.map_apply hmeas_pw hF, blockExtensionMeasure_def,
      Measure.sum_apply _ (hmeas_pw hF), tsum_fintype, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (hmeas_pw hF),
      Measure.dirac_apply' _ (hmeas_pair (hE.prod hF))]
    rw [blockWeight_snoc, Fin.snoc_last, Fin.init_snoc,
      ENNReal.ofReal_mul (blockWeight_nonneg hg b (prependSymbol a x) q)]
    have hmem_iff : Fin.snoc q a ∈
        (fun p ↦ ((TauCeti.Probability.shift A)^[b] (prependWord p x), prependWord p x)) ⁻¹'
          (E ×ˢ F) ↔
        prependWord q (prependSymbol a x) ∈ F := by
      simp only [mem_preimage, mem_prod]
      rw [shift_iterate_prependWord_snoc, Fin.snoc_last, prependWord_snoc_eq, Fin.snoc_last,
        Fin.init_snoc]
      simp [ha]
    by_cases hq : prependWord q (prependSymbol a x) ∈ F
    · rw [indicator_of_mem (hmem_iff.mpr hq),
        indicator_of_mem (show q ∈ (fun q ↦ prependWord q (prependSymbol a x)) ⁻¹' F from hq)]
      simp [mul_comm]
    · rw [indicator_of_notMem (mt hmem_iff.mp hq),
        indicator_of_notMem (show q ∉ (fun q ↦ prependWord q (prependSymbol a x)) ⁻¹' F from hq)]
      simp
  · have ha_ind : E.indicator (fun y ↦ blockExtensionKernel g hg b y F) (prependSymbol a x) = 0 :=
      indicator_of_notMem ha _
    rw [ha_ind, smul_eq_mul, mul_zero]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    simp [ha, shift_iterate_prependWord_snoc]

end BlockKernel

/-! ### Macro-Block Coupled Transition Kernel -/

section CoupledKernel

variable {A : Type*} [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
  [MeasurableSpace A] [BorelSpace A]

/-- Conditional restriction of `maxBlockCoupling` onto the diagonal `w = w'`. -/
noncomputable def diagBlockMeasure (g : (ℕ → A) → ℝ) (hg : IsDoeblinFunction g)
    (b : ℕ) (x x' : ℕ → A) : Measure ((Fin b → A) × (Fin b → A)) :=
  let M := maxBlockCoupling g hg b x x'
  let D := Set.diagonal (Fin b → A)
  let q := M.real D
  if q = 0 then M else (ENNReal.ofReal q)⁻¹ • M.restrict D

/-- Conditional restriction of `maxBlockCoupling` onto the off-diagonal `w ≠ w'`. -/
noncomputable def offDiagBlockMeasure (g : (ℕ → A) → ℝ) (hg : IsDoeblinFunction g)
    (b : ℕ) (x x' : ℕ → A) : Measure ((Fin b → A) × (Fin b → A)) :=
  let M := maxBlockCoupling g hg b x x'
  let D := Set.diagonal (Fin b → A)
  let q := M.real D
  if 1 - q = 0 then M else (ENNReal.ofReal (1 - q))⁻¹ • M.restrict Dᶜ

private lemma diagBlockMeasure_mix (g : (ℕ → A) → ℝ) (hg : IsDoeblinFunction g)
    (b : ℕ) (x x' : ℕ → A) :
    let M := maxBlockCoupling g hg b x x'
    let D := Set.diagonal (Fin b → A)
    let q := M.real D
    ENNReal.ofReal q • diagBlockMeasure g hg b x x' +
      ENNReal.ofReal (1 - q) • offDiagBlockMeasure g hg b x x' = M := by
  intro M D q
  have hD : MeasurableSet D := MeasurableSet.of_discrete
  have hprob : IsProbabilityMeasure M :=
    (isCoupling_maxBlockCoupling g hg b x x').isProbabilityMeasure
  have hq0 : 0 ≤ q := measureReal_nonneg
  have hq1 : q ≤ 1 := by
    have hle : M D ≤ M univ := measure_mono (subset_univ D)
    rw [measure_univ] at hle
    exact ENNReal.toReal_mono ENNReal.one_ne_top hle
  have hq_ne_top : M D ≠ ⊤ := measure_ne_top M D
  have hDc_ne_top : M Dᶜ ≠ ⊤ := measure_ne_top M Dᶜ
  have hDc_real : M.real Dᶜ = 1 - q := by
    rw [measureReal_def, prob_compl_eq_one_sub hD,
      ENNReal.toReal_sub_of_le (by rw [← measure_univ (μ := M)]; exact measure_mono (subset_univ D))
        ENNReal.one_ne_top]
    simp [measureReal_def, q]
  have h1 : ENNReal.ofReal q • diagBlockMeasure g hg b x x' = M.restrict D := by
    unfold diagBlockMeasure
    dsimp only
    by_cases hqz : q = 0
    · rw [ite_eq_left hqz, hqz, ENNReal.ofReal_zero, zero_smul]
      symm
      rw [Measure.restrict_eq_zero]
      have hqz' : (M D).toReal = 0 := by simpa [measureReal_def, q] using hqz
      rw [ENNReal.toReal_eq_zero_iff] at hqz'
      exact hqz'.resolve_right hq_ne_top
    · rw [ite_eq_right hqz, smul_smul,
        ENNReal.mul_inv_cancel
          (ENNReal.ofReal_pos.mpr (lt_of_le_of_ne hq0 (Ne.symm hqz))).ne' ENNReal.ofReal_ne_top,
        one_smul]
  have h2 : ENNReal.ofReal (1 - q) • offDiagBlockMeasure g hg b x x' = M.restrict Dᶜ := by
    unfold offDiagBlockMeasure
    dsimp only
    by_cases h1qz : 1 - q = 0
    · rw [ite_eq_left h1qz, h1qz, ENNReal.ofReal_zero, zero_smul]
      symm
      rw [Measure.restrict_eq_zero]
      have hDc0 : (M Dᶜ).toReal = 0 := by
        have h1' : M.real Dᶜ = 0 := by linarith
        simpa [measureReal_def] using h1'
      rw [ENNReal.toReal_eq_zero_iff] at hDc0
      exact hDc0.resolve_right hDc_ne_top
    · rw [ite_eq_right h1qz, smul_smul,
        ENNReal.mul_inv_cancel
          (ENNReal.ofReal_pos.mpr (lt_of_le_of_ne (sub_nonneg.mpr hq1) (Ne.symm h1qz))).ne'
          ENNReal.ofReal_ne_top,
        one_smul]
  rw [h1, h2, Measure.restrict_add_restrict_compl hD]

omit [DiscreteTopology A] [BorelSpace A] in
private lemma isProbabilityMeasure_diagBlockMeasure {g : (ℕ → A) → ℝ}
    {hg : IsDoeblinFunction g} {b : ℕ} {x x' : ℕ → A}
    (hq_pos : 0 < (maxBlockCoupling g hg b x x').real (Set.diagonal (Fin b → A))) :
    IsProbabilityMeasure (diagBlockMeasure g hg b x x') := by
  refine ⟨?_⟩
  unfold diagBlockMeasure
  dsimp only
  rw [ite_eq_right hq_pos.ne']
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
  have hne : (maxBlockCoupling g hg b x x') (Set.diagonal (Fin b → A)) ≠ ⊤ :=
    measure_ne_top _ _
  rw [← ENNReal.ofReal_toReal hne, ← measureReal_def,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hq_pos).ne' ENNReal.ofReal_ne_top]

private lemma isProbabilityMeasure_offDiagBlockMeasure (g : (ℕ → A) → ℝ)
    (hg : IsDoeblinFunction g) (b : ℕ) (x x' : ℕ → A) :
    IsProbabilityMeasure (offDiagBlockMeasure g hg b x x') := by
  have hprob : IsProbabilityMeasure (maxBlockCoupling g hg b x x') :=
    (isCoupling_maxBlockCoupling g hg b x x').isProbabilityMeasure
  refine ⟨?_⟩
  unfold offDiagBlockMeasure
  dsimp only
  set M := maxBlockCoupling g hg b x x'
  set D := Set.diagonal (Fin b → A)
  set q := M.real D
  by_cases h1q : 1 - q = 0
  · rw [ite_eq_left h1q, measure_univ]
  · rw [ite_eq_right h1q]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    have hD : MeasurableSet D := MeasurableSet.of_discrete
    have hDc_real : M.real Dᶜ = 1 - q := by
      have hle : M D ≤ 1 := by
        rw [← measure_univ (μ := M)]
        exact measure_mono (subset_univ D)
      rw [measureReal_def, prob_compl_eq_one_sub hD,
        ENNReal.toReal_sub_of_le hle ENNReal.one_ne_top]
      simp [measureReal_def, q]
    have h1q_pos : 0 < 1 - q :=
      lt_of_le_of_ne (by linarith [show 0 ≤ M.real Dᶜ from measureReal_nonneg]) (Ne.symm h1q)
    rw [← ENNReal.ofReal_toReal (measure_ne_top M Dᶜ), ← measureReal_def, hDc_real,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr h1q_pos).ne' ENNReal.ofReal_ne_top]

theorem ae_diagBlockMeasure_eq {g : (ℕ → A) → ℝ} {hg : IsDoeblinFunction g}
    {b : ℕ} {x x' : ℕ → A}
    (hq_pos : 0 < (maxBlockCoupling g hg b x x').real (Set.diagonal (Fin b → A))) :
    ∀ᵐ ww ∂diagBlockMeasure g hg b x x', ww.1 = ww.2 := by
  rw [ae_iff]
  unfold diagBlockMeasure
  dsimp only
  rw [ite_eq_right hq_pos.ne']
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  have hD : MeasurableSet (Set.diagonal (Fin b → A)) := MeasurableSet.of_discrete
  rw [Measure.restrict_apply' hD]
  have hemp : {ww : (Fin b → A) × (Fin b → A) | ¬ ww.1 = ww.2} ∩
      Set.diagonal (Fin b → A) = ∅ := by
    ext ww; simp
  rw [hemp, measure_empty, mul_zero]

/-- Joint distribution of `(w, w', targetY)` at a breaking state `s.y = B_ℓ` (`ℓ ≥ 0`). -/
noncomputable def blockJointMeasure (N K : ℕ) (g : (ℕ → A) → ℝ) (hg : IsDoeblinFunction g)
    (p : ℕ → ℝ) (ℓ : ℕ) (x x' : ℕ → A) :
    Measure ((Fin (stepLen N K ℓ) → A) × (Fin (stepLen N K ℓ) → A) × ℤ) :=
  let b := stepLen N K ℓ
  let M := maxBlockCoupling g hg b x x'
  let D := Set.diagonal (Fin b → A)
  let q := M.real D
  if p ℓ ≤ q then
    ENNReal.ofReal (p ℓ) •
      (diagBlockMeasure g hg b x x').map (fun ww ↦ (ww.1, ww.2, breakingState N K (ℓ + 1))) +
    ENNReal.ofReal (q - p ℓ) •
      (diagBlockMeasure g hg b x x').map (fun ww ↦ (ww.1, ww.2, 0)) +
    ENNReal.ofReal (1 - q) •
      (offDiagBlockMeasure g hg b x x').map (fun ww ↦ (ww.1, ww.2, 0))
  else
    M.map (fun ww ↦ (ww.1, ww.2, 0))

omit [DiscreteTopology A] [BorelSpace A] in
private lemma blockJointMeasure_eq_ite (N K : ℕ) (g : (ℕ → A) → ℝ) (hg : IsDoeblinFunction g)
    (p : ℕ → ℝ) (ℓ : ℕ) (x x' : ℕ → A) :
    blockJointMeasure N K g hg p ℓ x x' =
      if p ℓ ≤ (maxBlockCoupling g hg (stepLen N K ℓ) x x').real
          (Set.diagonal (Fin (stepLen N K ℓ) → A)) then
        ENNReal.ofReal (p ℓ) •
          (diagBlockMeasure g hg (stepLen N K ℓ) x x').map
            (fun ww ↦ (ww.1, ww.2, breakingState N K (ℓ + 1))) +
        ENNReal.ofReal ((maxBlockCoupling g hg (stepLen N K ℓ) x x').real
            (Set.diagonal (Fin (stepLen N K ℓ) → A)) - p ℓ) •
          (diagBlockMeasure g hg (stepLen N K ℓ) x x').map (fun ww ↦ (ww.1, ww.2, 0)) +
        ENNReal.ofReal (1 - (maxBlockCoupling g hg (stepLen N K ℓ) x x').real
            (Set.diagonal (Fin (stepLen N K ℓ) → A))) •
          (offDiagBlockMeasure g hg (stepLen N K ℓ) x x').map (fun ww ↦ (ww.1, ww.2, 0))
      else
        (maxBlockCoupling g hg (stepLen N K ℓ) x x').map (fun ww ↦ (ww.1, ww.2, 0)) := rfl

theorem ae_blockJointMeasure_eq_of_targetY_ne_zero {N K : ℕ} {g : (ℕ → A) → ℝ}
    {hg : IsDoeblinFunction g} {p : ℕ → ℝ} (hp : ∀ ℓ, 0 < p ℓ) (ℓ : ℕ) (x x' : ℕ → A) :
    ∀ᵐ t ∂blockJointMeasure N K g hg p ℓ x x', t.2.2 ≠ 0 → t.1 = t.2.1 := by
  rw [blockJointMeasure_eq_ite]
  set b := stepLen N K ℓ
  set q := (maxBlockCoupling g hg b x x').real (Set.diagonal (Fin b → A))
  by_cases hpq : p ℓ ≤ q
  · rw [ite_eq_left hpq, ae_add_measure_iff, ae_add_measure_iff]
    have hq_pos : 0 < q := lt_of_lt_of_le (hp ℓ) hpq
    have hdiag := ae_diagBlockMeasure_eq (g := g) (hg := hg) (b := b) (x := x) (x' := x') hq_pos
    have hsmul : ∀ (c : ℝ≥0∞) (μ : Measure ((Fin b → A) × (Fin b → A) × ℤ)),
        (∀ᵐ t ∂μ, t.2.2 ≠ 0 → t.1 = t.2.1) →
          ∀ᵐ t ∂(c • μ), t.2.2 ≠ 0 → t.1 = t.2.1 := by
      intro c μ hμ
      rw [ae_iff] at hμ ⊢
      simp only [smul_apply, smul_eq_mul, mul_eq_zero]
      exact Or.inr hμ
    refine ⟨⟨hsmul _ _ ?_, hsmul _ _ ?_⟩, hsmul _ _ ?_⟩
    · rw [ae_map_iff Measurable.of_discrete.aemeasurable (MeasurableSet.of_discrete)]
      exact hdiag.mono fun ww hww _ ↦ hww
    · rw [ae_map_iff Measurable.of_discrete.aemeasurable (MeasurableSet.of_discrete)]
      exact Filter.Eventually.of_forall fun _ h ↦ absurd rfl h
    · rw [ae_map_iff Measurable.of_discrete.aemeasurable (MeasurableSet.of_discrete)]
      exact Filter.Eventually.of_forall fun _ h ↦ absurd rfl h
  · rw [ite_eq_right hpq,
      ae_map_iff Measurable.of_discrete.aemeasurable (MeasurableSet.of_discrete)]
    exact Filter.Eventually.of_forall fun _ h ↦ absurd rfl h

omit [DiscreteTopology A] [BorelSpace A] in
private lemma diagBlockMeasure_univ_eq_one (g : (ℕ → A) → ℝ) (hg : IsDoeblinFunction g)
    (b : ℕ) (x x' : ℕ → A) :
    (diagBlockMeasure g hg b x x') univ = 1 := by
  have hprobM : IsProbabilityMeasure (maxBlockCoupling g hg b x x') :=
    (isCoupling_maxBlockCoupling g hg b x x').isProbabilityMeasure
  set q := (maxBlockCoupling g hg b x x').real (Set.diagonal (Fin b → A))
  by_cases hqz : q = 0
  · unfold diagBlockMeasure
    dsimp only
    rw [ite_eq_left hqz, measure_univ]
  · exact (isProbabilityMeasure_diagBlockMeasure
      (lt_of_le_of_ne measureReal_nonneg (Ne.symm hqz))).measure_univ

private lemma isProbabilityMeasure_blockJointMeasure {N K : ℕ} {g : (ℕ → A) → ℝ}
    {hg : IsDoeblinFunction g} {p : ℕ → ℝ} (hp0 : ∀ ℓ, 0 ≤ p ℓ) (_hp1 : ∀ ℓ, p ℓ ≤ 1)
    (ℓ : ℕ) (x x' : ℕ → A) :
    IsProbabilityMeasure (blockJointMeasure N K g hg p ℓ x x') := by
  rw [blockJointMeasure_eq_ite]
  set b := stepLen N K ℓ
  set M := maxBlockCoupling g hg b x x'
  set D := Set.diagonal (Fin b → A)
  set q := M.real D
  have hprobM : IsProbabilityMeasure M :=
    (isCoupling_maxBlockCoupling g hg b x x').isProbabilityMeasure
  by_cases hpq : p ℓ ≤ q
  · rw [ite_eq_left hpq]
    have hq1 : q ≤ 1 := by
      have hle : M D ≤ M univ := measure_mono (subset_univ D)
      rw [measure_univ] at hle
      exact ENNReal.toReal_mono ENNReal.one_ne_top hle
    have hdiag_tot := diagBlockMeasure_univ_eq_one g hg b x x'
    have hoff_tot := (isProbabilityMeasure_offDiagBlockMeasure g hg b x x').measure_univ
    refine ⟨?_⟩
    simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.map_apply Measurable.of_discrete MeasurableSet.univ, Set.preimage_univ,
      hdiag_tot, hoff_tot, mul_one]
    rw [← ENNReal.ofReal_add (hp0 ℓ) (sub_nonneg.mpr hpq),
      ← ENNReal.ofReal_add (by linarith [hp0 ℓ]) (sub_nonneg.mpr hq1)]
    have hsum : p ℓ + (q - p ℓ) + (1 - q) = 1 := by ring
    rw [hsum, ENNReal.ofReal_one]
  · rw [ite_eq_right hpq]
    refine ⟨?_⟩
    rw [Measure.map_apply Measurable.of_discrete MeasurableSet.univ,
      Set.preimage_univ, measure_univ]

theorem map_blockJointMeasure_words {N K : ℕ} (g : (ℕ → A) → ℝ)
    (hg : IsDoeblinFunction g) {p : ℕ → ℝ} (hp0 : ∀ ℓ, 0 ≤ p ℓ) (ℓ : ℕ) (x x' : ℕ → A) :
    (blockJointMeasure N K g hg p ℓ x x').map (fun t ↦ (t.1, t.2.1)) =
      maxBlockCoupling g hg (stepLen N K ℓ) x x' := by
  rw [blockJointMeasure_eq_ite]
  set b := stepLen N K ℓ
  set M := maxBlockCoupling g hg b x x'
  set D := Set.diagonal (Fin b → A)
  set q := M.real D
  have hmeas_proj : Measurable
      (fun t : (Fin b → A) × (Fin b → A) × ℤ ↦ (t.1, t.2.1)) := Measurable.of_discrete
  by_cases hpq : p ℓ ≤ q
  · rw [ite_eq_left hpq,
      Measure.map_add _ _ hmeas_proj,
      Measure.map_add _ _ hmeas_proj,
      Measure.map_smul, Measure.map_smul, Measure.map_smul,
      Measure.map_map hmeas_proj (Measurable.of_discrete :
        Measurable (fun ww : (Fin b → A) × (Fin b → A) ↦
          (ww.1, ww.2, breakingState N K (ℓ + 1)))),
      Measure.map_map hmeas_proj (Measurable.of_discrete :
        Measurable (fun ww : (Fin b → A) × (Fin b → A) ↦ (ww.1, ww.2, (0 : ℤ)))),
      Measure.map_map hmeas_proj (Measurable.of_discrete :
        Measurable (fun ww : (Fin b → A) × (Fin b → A) ↦ (ww.1, ww.2, (0 : ℤ))))]
    · have hid1 : ((fun t : (Fin b → A) × (Fin b → A) × ℤ ↦ (t.1, t.2.1)) ∘
          fun ww : (Fin b → A) × (Fin b → A) ↦ (ww.1, ww.2, breakingState N K (ℓ + 1))) = id := rfl
      have hid2 : ((fun t : (Fin b → A) × (Fin b → A) × ℤ ↦ (t.1, t.2.1)) ∘
          fun ww : (Fin b → A) × (Fin b → A) ↦ (ww.1, ww.2, (0 : ℤ))) = id := rfl
      rw [hid1, hid2, Measure.map_id, Measure.map_id, ← add_smul,
        ← ENNReal.ofReal_add (hp0 ℓ) (sub_nonneg.mpr hpq)]
      have hadd : p ℓ + (q - p ℓ) = q := by ring
      rw [hadd]
      exact diagBlockMeasure_mix g hg b x x'
    all_goals exact hmeas_proj.aemeasurable
  · rw [ite_eq_right hpq, Measure.map_map hmeas_proj (Measurable.of_discrete :
      Measurable (fun ww : (Fin b → A) × (Fin b → A) ↦ (ww.1, ww.2, (0 : ℤ))))]
    have hid : ((fun t : (Fin b → A) × (Fin b → A) × ℤ ↦ (t.1, t.2.1)) ∘
        fun ww : (Fin b → A) × (Fin b → A) ↦ (ww.1, ww.2, (0 : ℤ))) = id := rfl
    rw [hid, Measure.map_id]

theorem map_blockJointMeasure_targetY {N K : ℕ} {g : (ℕ → A) → ℝ}
    {hg : IsDoeblinFunction g} {p : ℕ → ℝ} {ℓ : ℕ} {x x' : ℕ → A}
    (hpq : p ℓ ≤ (maxBlockCoupling g hg (stepLen N K ℓ) x x').real
      (Set.diagonal (Fin (stepLen N K ℓ) → A))) :
    (blockJointMeasure N K g hg p ℓ x x').map (fun t ↦ t.2.2) =
      ENNReal.ofReal (p ℓ) • Measure.dirac (breakingState N K (ℓ + 1)) +
        ENNReal.ofReal (1 - p ℓ) • Measure.dirac 0 := by
  unfold blockJointMeasure
  dsimp only
  rw [ite_eq_left hpq]
  set b := stepLen N K ℓ
  set M := maxBlockCoupling g hg b x x'
  set D := Set.diagonal (Fin b → A)
  set q := M.real D
  have hprobM : IsProbabilityMeasure M :=
    (isCoupling_maxBlockCoupling g hg b x x').isProbabilityMeasure
  have hq1 : q ≤ 1 := by
    have hle : M D ≤ M univ := measure_mono (subset_univ D)
    rw [measure_univ] at hle
    exact ENNReal.toReal_mono ENNReal.one_ne_top hle
  have hdiag_tot := diagBlockMeasure_univ_eq_one g hg b x x'
  have hoff_tot := (isProbabilityMeasure_offDiagBlockMeasure g hg b x x').measure_univ
  have hmeas_y : Measurable (fun t : (Fin b → A) × (Fin b → A) × ℤ ↦ t.2.2) :=
    Measurable.of_discrete
  have hm1 : ((diagBlockMeasure g hg b x x').map
      (fun ww : (Fin b → A) × (Fin b → A) ↦ (ww.1, ww.2, breakingState N K (ℓ + 1)))).map
      (fun t : (Fin b → A) × (Fin b → A) × ℤ ↦ t.2.2) =
      Measure.dirac (breakingState N K (ℓ + 1)) := by
    rw [Measure.map_map hmeas_y (Measurable.of_discrete :
      Measurable (fun ww : (Fin b → A) × (Fin b → A) ↦
        (ww.1, ww.2, breakingState N K (ℓ + 1))))]
    change (diagBlockMeasure g hg b x x').map (fun _ ↦ breakingState N K (ℓ + 1)) = _
    rw [Measure.map_const, hdiag_tot, one_smul]
  have hm2 : ((diagBlockMeasure g hg b x x').map
      (fun ww : (Fin b → A) × (Fin b → A) ↦ (ww.1, ww.2, (0 : ℤ)))).map
      (fun t : (Fin b → A) × (Fin b → A) × ℤ ↦ t.2.2) = Measure.dirac 0 := by
    rw [Measure.map_map hmeas_y (Measurable.of_discrete :
      Measurable (fun ww : (Fin b → A) × (Fin b → A) ↦ (ww.1, ww.2, (0 : ℤ))))]
    change (diagBlockMeasure g hg b x x').map (fun _ ↦ (0 : ℤ)) = _
    rw [Measure.map_const, hdiag_tot, one_smul]
  have hm3 : ((offDiagBlockMeasure g hg b x x').map
      (fun ww : (Fin b → A) × (Fin b → A) ↦ (ww.1, ww.2, (0 : ℤ)))).map
      (fun t : (Fin b → A) × (Fin b → A) × ℤ ↦ t.2.2) = Measure.dirac 0 := by
    rw [Measure.map_map hmeas_y (Measurable.of_discrete :
      Measurable (fun ww : (Fin b → A) × (Fin b → A) ↦ (ww.1, ww.2, (0 : ℤ))))]
    change (offDiagBlockMeasure g hg b x x').map (fun _ ↦ (0 : ℤ)) = _
    rw [Measure.map_const, hoff_tot, one_smul]
  rw [Measure.map_add _ _ hmeas_y,
    Measure.map_add _ _ hmeas_y,
    Measure.map_smul, Measure.map_smul, Measure.map_smul,
    hm1, hm2, hm3, add_assoc, ← add_smul,
    ← ENNReal.ofReal_add (sub_nonneg.mpr hpq) (sub_nonneg.mpr hq1)]
  · have hsum : (q - p ℓ) + (1 - q) = 1 - p ℓ := by ring
    rw [hsum]
  all_goals exact hmeas_y.aemeasurable

/-- One-step transition measure of the coupled process on `CoupState A`. -/
@[expose] noncomputable def coupStepMeasure (N K : ℕ) (g : (ℕ → A) → ℝ) (hg : IsDoeblinFunction g)
    (p : ℕ → ℝ) (s : CoupState A) : Measure (CoupState A) := by
  classical
  exact if s.rem ≠ 0 then
    Measure.dirac (stepRemState s)
  else if h : isBreakingState N K s.y then
    let ℓ := Classical.choose ((isBreakingState_iff N K s.y).mp h)
    (blockJointMeasure N K g hg p ℓ s.x s.x').map
      (fun t ↦ launchState s.x s.x' t.1 t.2.1 t.2.2)
  else
    (maxBlockCoupling g hg 1 s.x s.x').map
      (fun ww ↦ launchState s.x s.x' ww.1 ww.2 (s.y + 1))

omit [DiscreteTopology A] [BorelSpace A] in
theorem coupStepMeasure_of_rem_ne_zero {N K : ℕ} (g : (ℕ → A) → ℝ) (hg : IsDoeblinFunction g)
    (p : ℕ → ℝ) {s : CoupState A} (hrem : s.rem ≠ 0) :
    coupStepMeasure N K g hg p s = Measure.dirac (stepRemState s) := by
  classical
  unfold coupStepMeasure
  exact ite_eq_left hrem

omit [DiscreteTopology A] [BorelSpace A] in
theorem coupStepMeasure_of_rem_eq_zero_of_isBreakingState {N K : ℕ} (hN : 1 ≤ N) (hK : 2 ≤ K)
    (g : (ℕ → A) → ℝ) (hg : IsDoeblinFunction g) (p : ℕ → ℝ) {s : CoupState A}
    (hrem : s.rem = 0) {ℓ : ℕ} (hyℓ : breakingState N K ℓ = s.y) :
    coupStepMeasure N K g hg p s =
      (blockJointMeasure N K g hg p ℓ s.x s.x').map
        (fun t ↦ launchState s.x s.x' t.1 t.2.1 t.2.2) := by
  classical
  unfold coupStepMeasure
  rw [ite_eq_right (not_ne_iff.mpr hrem)]
  have hbrk : isBreakingState N K s.y := (isBreakingState_iff N K s.y).mpr ⟨ℓ, hyℓ⟩
  have hch : Classical.choose ((isBreakingState_iff N K s.y).mp hbrk) = ℓ :=
    breakingState_injective hN hK
      ((Classical.choose_spec ((isBreakingState_iff N K s.y).mp hbrk)).trans hyℓ.symm)
  rw [dite_eq_left hbrk]
  dsimp only
  rw [hch]

omit [DiscreteTopology A] [BorelSpace A] in
theorem coupStepMeasure_of_rem_eq_zero_of_not_isBreakingState {N K : ℕ} (g : (ℕ → A) → ℝ)
    (hg : IsDoeblinFunction g) (p : ℕ → ℝ) {s : CoupState A} (hrem : s.rem = 0)
    (hbrk : ¬ isBreakingState N K s.y) :
    coupStepMeasure N K g hg p s =
      (maxBlockCoupling g hg 1 s.x s.x').map
        (fun ww ↦ launchState s.x s.x' ww.1 ww.2 (s.y + 1)) := by
  classical
  unfold coupStepMeasure
  rw [ite_eq_right (not_ne_iff.mpr hrem), dite_eq_right hbrk]

private lemma measurable_maxBlockCoupling (g : (ℕ → A) → ℝ) (hg : IsDoeblinFunction g) (b : ℕ) :
    Measurable (fun q : (ℕ → A) × (ℕ → A) ↦ maxBlockCoupling g hg b q.1 q.2) := by
  classical
  refine Measure.measurable_of_measurable_coe _ fun S _ ↦ ?_
  have hsing : ∀ ww : (Fin b → A) × (Fin b → A),
      Measurable (fun q : (ℕ → A) × (ℕ → A) ↦ maxBlockCoupling g hg b q.1 q.2 {ww}) := by
    intro ww
    have heq : (fun q : (ℕ → A) × (ℕ → A) ↦ maxBlockCoupling g hg b q.1 q.2 {ww}) =
        fun q : (ℕ → A) × (ℕ → A) ↦
          (if ww.1 = ww.2 then
            min (ENNReal.ofReal (blockWeight g b q.1 ww.1))
              (ENNReal.ofReal (blockWeight g b q.2 ww.1))
          else 0) +
          (∑ u : Fin b → A,
            (ENNReal.ofReal (blockWeight g b q.1 u) -
              min (ENNReal.ofReal (blockWeight g b q.1 u))
                (ENNReal.ofReal (blockWeight g b q.2 u))))⁻¹ *
            ((ENNReal.ofReal (blockWeight g b q.1 ww.1) -
              min (ENNReal.ofReal (blockWeight g b q.1 ww.1))
                (ENNReal.ofReal (blockWeight g b q.2 ww.1))) *
              (ENNReal.ofReal (blockWeight g b q.2 ww.2) -
                min (ENNReal.ofReal (blockWeight g b q.1 ww.2))
                  (ENNReal.ofReal (blockWeight g b q.2 ww.2)))) := by
      ext q
      rw [maxBlockCoupling_def, ProbabilityTheory.dobrushinCoupling_def]
      have hmin_sing : ∀ u : Fin b → A,
          (blockExtensionMeasure g hg b q.1 ⊓ blockExtensionMeasure g hg b q.2) {u} =
            min (ENNReal.ofReal (blockWeight g b q.1 u))
              (ENNReal.ofReal (blockWeight g b q.2 u)) := by
        intro u
        have h1 : (blockExtensionMeasure g hg b q.1) {u} =
            ENNReal.ofReal (blockWeight g b q.1 u) := by
          rw [blockExtensionMeasure_def, Measure.sum_apply _ (measurableSet_singleton u),
            tsum_fintype]
          simp [Measure.dirac_apply' _ (measurableSet_singleton u), Pi.single_apply]
        have h2 : (blockExtensionMeasure g hg b q.2) {u} =
            ENNReal.ofReal (blockWeight g b q.2 u) := by
          rw [blockExtensionMeasure_def, Measure.sum_apply _ (measurableSet_singleton u),
            tsum_fintype]
          simp [Measure.dirac_apply' _ (measurableSet_singleton u), Pi.single_apply]
        rw [Measure.inf_apply (measurableSet_singleton u)]
        refine le_antisymm ?_ ?_
        · exact le_min (sInf_le ⟨{u}, by simp [h1]⟩) (sInf_le ⟨∅, by simp [h2]⟩)
        · refine le_sInf fun m ⟨t, hm⟩ ↦ ?_
          rw [hm]
          by_cases hu : u ∈ t <;> simp [hu, h1, h2]
      have hsub_sing : ∀ u : Fin b → A,
          (blockExtensionMeasure g hg b q.1 -
              (blockExtensionMeasure g hg b q.1 ⊓ blockExtensionMeasure g hg b q.2)) {u} =
            ENNReal.ofReal (blockWeight g b q.1 u) -
              min (ENNReal.ofReal (blockWeight g b q.1 u))
                (ENNReal.ofReal (blockWeight g b q.2 u)) := by
        intro u
        have hle : blockExtensionMeasure g hg b q.1 ⊓ blockExtensionMeasure g hg b q.2 ≤
            blockExtensionMeasure g hg b q.1 := inf_le_left
        have : IsFiniteMeasure
            (blockExtensionMeasure g hg b q.1 ⊓ blockExtensionMeasure g hg b q.2) :=
          isFiniteMeasure_of_le _ hle
        rw [Measure.sub_apply (measurableSet_singleton u) hle, hmin_sing u,
          blockExtensionMeasure_def, Measure.sum_apply _ (measurableSet_singleton u),
          tsum_fintype]
        simp [Measure.dirac_apply' _ (measurableSet_singleton u), Pi.single_apply]
      have hsub_sing' : ∀ u : Fin b → A,
          (blockExtensionMeasure g hg b q.2 -
              (blockExtensionMeasure g hg b q.1 ⊓ blockExtensionMeasure g hg b q.2)) {u} =
            ENNReal.ofReal (blockWeight g b q.2 u) -
              min (ENNReal.ofReal (blockWeight g b q.1 u))
                (ENNReal.ofReal (blockWeight g b q.2 u)) := by
        intro u
        have hle : blockExtensionMeasure g hg b q.1 ⊓ blockExtensionMeasure g hg b q.2 ≤
            blockExtensionMeasure g hg b q.2 := inf_le_right
        have : IsFiniteMeasure
            (blockExtensionMeasure g hg b q.1 ⊓ blockExtensionMeasure g hg b q.2) :=
          isFiniteMeasure_of_le _ hle
        rw [Measure.sub_apply (measurableSet_singleton u) hle, hmin_sing u,
          blockExtensionMeasure_def, Measure.sum_apply _ (measurableSet_singleton u),
          tsum_fintype]
        simp [Measure.dirac_apply' _ (measurableSet_singleton u), Pi.single_apply]
      have huniv_sub : (blockExtensionMeasure g hg b q.1 -
            (blockExtensionMeasure g hg b q.1 ⊓ blockExtensionMeasure g hg b q.2)) univ =
          ∑ u : Fin b → A,
            (ENNReal.ofReal (blockWeight g b q.1 u) -
              min (ENNReal.ofReal (blockWeight g b q.1 u))
                (ENNReal.ofReal (blockWeight g b q.2 u))) := by
        rw [← Finset.coe_univ, ← sum_measure_singleton]
        exact Finset.sum_congr rfl fun u _ ↦ hsub_sing u
      have hprod_sing : ((blockExtensionMeasure g hg b q.1 -
            (blockExtensionMeasure g hg b q.1 ⊓ blockExtensionMeasure g hg b q.2)).prod
          (blockExtensionMeasure g hg b q.2 -
            (blockExtensionMeasure g hg b q.1 ⊓ blockExtensionMeasure g hg b q.2))) {ww} =
          (ENNReal.ofReal (blockWeight g b q.1 ww.1) -
            min (ENNReal.ofReal (blockWeight g b q.1 ww.1))
              (ENNReal.ofReal (blockWeight g b q.2 ww.1))) *
          (ENNReal.ofReal (blockWeight g b q.2 ww.2) -
            min (ENNReal.ofReal (blockWeight g b q.1 ww.2))
              (ENNReal.ofReal (blockWeight g b q.2 ww.2))) := by
        have hbox : ({ww} : Set ((Fin b → A) × (Fin b → A))) = {ww.1} ×ˢ {ww.2} := by
          ext u; simp [Prod.ext_iff]
        rw [hbox, Measure.prod_prod, hsub_sing, hsub_sing']
      simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        Measure.diagonalCoupling_apply _ (measurableSet_singleton ww),
        hprod_sing, huniv_sub]
      congr 1
      by_cases hw : ww.1 = ww.2
      · have hpre : {u : Fin b → A | (u, u) ∈ ({ww} : Set ((Fin b → A) × (Fin b → A)))} =
            {ww.1} := by
          ext u; simp [Prod.ext_iff, hw, eq_comm]
        rw [ite_eq_left hw, hpre, hmin_sing]
      · have hpre : {u : Fin b → A | (u, u) ∈ ({ww} : Set ((Fin b → A) × (Fin b → A)))} = ∅ := by
          ext u
          simp only [mem_singleton_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false]
          intro h
          exact hw (congrArg Prod.fst h.symm |>.trans (congrArg Prod.snd h))
        rw [ite_eq_right hw, hpre, measure_empty]
    rw [heq]
    have hw_meas : ∀ (proj : (ℕ → A) × (ℕ → A) → ℕ → A) (hproj : Measurable proj)
        (u : Fin b → A),
        Measurable (fun q : (ℕ → A) × (ℕ → A) ↦ ENNReal.ofReal (blockWeight g b (proj q) u)) := by
      intro proj hproj u
      have hm : Measurable (fun x : ℕ → A ↦ blockWeight g b x u) := by
        simp only [blockWeight_def]
        refine Finset.measurable_prod _ fun k _ ↦ hg.continuous.measurable.comp ?_
        exact (TauCeti.Probability.measurable_shift.iterate k).comp (measurable_prependWord u)
      exact ENNReal.measurable_ofReal.comp (hm.comp hproj)
    have hmin_m : ∀ u : Fin b → A, Measurable (fun q : (ℕ → A) × (ℕ → A) ↦
        min (ENNReal.ofReal (blockWeight g b q.1 u))
          (ENNReal.ofReal (blockWeight g b q.2 u))) := fun u ↦
      (hw_meas _ measurable_fst u).min (hw_meas _ measurable_snd u)
    have hinv_m : Measurable (fun q : (ℕ → A) × (ℕ → A) ↦
        (∑ u : Fin b → A,
          (ENNReal.ofReal (blockWeight g b q.1 u) -
            min (ENNReal.ofReal (blockWeight g b q.1 u))
              (ENNReal.ofReal (blockWeight g b q.2 u))))⁻¹) :=
      Measurable.inv (Finset.measurable_sum _ fun u _ ↦ (hw_meas _ measurable_fst u).sub (hmin_m u))
    have hfac1 : Measurable (fun q : (ℕ → A) × (ℕ → A) ↦
        ENNReal.ofReal (blockWeight g b q.1 ww.1) -
          min (ENNReal.ofReal (blockWeight g b q.1 ww.1))
            (ENNReal.ofReal (blockWeight g b q.2 ww.1))) :=
      (hw_meas _ measurable_fst ww.1).sub (hmin_m ww.1)
    have hfac2 : Measurable (fun q : (ℕ → A) × (ℕ → A) ↦
        ENNReal.ofReal (blockWeight g b q.2 ww.2) -
          min (ENNReal.ofReal (blockWeight g b q.1 ww.2))
            (ENNReal.ofReal (blockWeight g b q.2 ww.2))) :=
      (hw_meas _ measurable_snd ww.2).sub (hmin_m ww.2)
    refine Measurable.add ?_ (hinv_m.mul (hfac1.mul hfac2))
    split_ifs
    · exact hmin_m ww.1
    · exact measurable_const
  have hsum : (fun q : (ℕ → A) × (ℕ → A) ↦ maxBlockCoupling g hg b q.1 q.2 S) =
      fun q : (ℕ → A) × (ℕ → A) ↦
        ∑ ww : (Fin b → A) × (Fin b → A),
          if ww ∈ S then maxBlockCoupling g hg b q.1 q.2 {ww} else 0 := by
    ext q
    have hcoe : (↑(Finset.univ.filter (· ∈ S)) : Set ((Fin b → A) × (Fin b → A))) = S := by
      ext ww; simp
    calc (maxBlockCoupling g hg b q.1 q.2) S
        = (maxBlockCoupling g hg b q.1 q.2) ↑(Finset.univ.filter (· ∈ S)) := by rw [hcoe]
      _ = ∑ ww ∈ Finset.univ.filter (· ∈ S), maxBlockCoupling g hg b q.1 q.2 {ww} :=
          sum_measure_singleton.symm
      _ = ∑ ww : (Fin b → A) × (Fin b → A),
            if ww ∈ S then maxBlockCoupling g hg b q.1 q.2 {ww} else 0 :=
          Finset.sum_filter _ _
  rw [hsum]
  refine Finset.measurable_sum _ fun ww _ ↦ ?_
  by_cases hww : ww ∈ S
  · simp only [hww, ↓reduceIte]; exact hsing ww
  · simp only [hww, ↓reduceIte]; exact measurable_const

private lemma measurable_blockJointMeasure (N K : ℕ) (g : (ℕ → A) → ℝ) (hg : IsDoeblinFunction g)
    (p : ℕ → ℝ) (ℓ : ℕ) :
    Measurable (fun q : (ℕ → A) × (ℕ → A) ↦ blockJointMeasure N K g hg p ℓ q.1 q.2) := by
  refine Measure.measurable_of_measurable_coe _ fun S hS ↦ ?_
  let b := stepLen N K ℓ
  let D := Set.diagonal (Fin b → A)
  have hD : MeasurableSet D := MeasurableSet.of_discrete
  have hM := measurable_maxBlockCoupling g hg b
  have hq_meas : Measurable (fun q : (ℕ → A) × (ℕ → A) ↦
      (maxBlockCoupling g hg b q.1 q.2).real D) := by
    simp only [measureReal_def]
    exact ENNReal.measurable_toReal.comp ((Measure.measurable_coe hD).comp hM)
  have hq0_set : MeasurableSet
      {q : (ℕ → A) × (ℕ → A) | (maxBlockCoupling g hg b q.1 q.2).real D = 0} :=
    hq_meas (measurableSet_singleton 0)
  have hdiag_m : Measurable (fun q : (ℕ → A) × (ℕ → A) ↦ diagBlockMeasure g hg b q.1 q.2) := by
    refine Measure.measurable_of_measurable_coe _ fun T hT ↦ ?_
    have heq : (fun q : (ℕ → A) × (ℕ → A) ↦ diagBlockMeasure g hg b q.1 q.2 T) =
        fun q ↦ if (maxBlockCoupling g hg b q.1 q.2).real D = 0 then
          maxBlockCoupling g hg b q.1 q.2 T
        else
          (ENNReal.ofReal ((maxBlockCoupling g hg b q.1 q.2).real D))⁻¹ *
            maxBlockCoupling g hg b q.1 q.2 (T ∩ D) := by
      ext q
      unfold diagBlockMeasure
      dsimp only [b, D]
      split_ifs <;> simp [Measure.restrict_apply hT]
    rw [heq]
    exact Measurable.ite hq0_set ((Measure.measurable_coe hT).comp hM)
      ((ENNReal.measurable_ofReal.comp hq_meas).inv.mul
        ((Measure.measurable_coe (hT.inter hD)).comp hM))
  have h1q : Measurable (fun q : (ℕ → A) × (ℕ → A) ↦
      1 - (maxBlockCoupling g hg b q.1 q.2).real D) := measurable_const.sub hq_meas
  have h1q0_set : MeasurableSet
      {q : (ℕ → A) × (ℕ → A) | 1 - (maxBlockCoupling g hg b q.1 q.2).real D = 0} :=
    h1q (measurableSet_singleton 0)
  have hoff_m : Measurable (fun q : (ℕ → A) × (ℕ → A) ↦ offDiagBlockMeasure g hg b q.1 q.2) := by
    refine Measure.measurable_of_measurable_coe _ fun T hT ↦ ?_
    have heq : (fun q : (ℕ → A) × (ℕ → A) ↦ offDiagBlockMeasure g hg b q.1 q.2 T) =
        fun q ↦ if 1 - (maxBlockCoupling g hg b q.1 q.2).real D = 0 then
          maxBlockCoupling g hg b q.1 q.2 T
        else
          (ENNReal.ofReal (1 - (maxBlockCoupling g hg b q.1 q.2).real D))⁻¹ *
            maxBlockCoupling g hg b q.1 q.2 (T ∩ Dᶜ) := by
      ext q
      unfold offDiagBlockMeasure
      dsimp only [b, D]
      split_ifs <;> simp [Measure.restrict_apply hT]
    rw [heq]
    exact Measurable.ite h1q0_set ((Measure.measurable_coe hT).comp hM)
      ((ENNReal.measurable_ofReal.comp h1q).inv.mul
        ((Measure.measurable_coe (hT.inter hD.compl)).comp hM))
  have hpq_set : MeasurableSet
      {q : (ℕ → A) × (ℕ → A) | p ℓ ≤ (maxBlockCoupling g hg b q.1 q.2).real D} :=
    hq_meas measurableSet_Ici
  have hfull : (fun q : (ℕ → A) × (ℕ → A) ↦ blockJointMeasure N K g hg p ℓ q.1 q.2 S) =
      fun q ↦ if p ℓ ≤ (maxBlockCoupling g hg b q.1 q.2).real D then
        ENNReal.ofReal (p ℓ) *
          diagBlockMeasure g hg b q.1 q.2
            ((fun ww : (Fin b → A) × (Fin b → A) ↦
              (ww.1, ww.2, breakingState N K (ℓ + 1))) ⁻¹' S) +
        ENNReal.ofReal ((maxBlockCoupling g hg b q.1 q.2).real D - p ℓ) *
          diagBlockMeasure g hg b q.1 q.2
            ((fun ww : (Fin b → A) × (Fin b → A) ↦ (ww.1, ww.2, (0 : ℤ))) ⁻¹' S) +
        ENNReal.ofReal (1 - (maxBlockCoupling g hg b q.1 q.2).real D) *
          offDiagBlockMeasure g hg b q.1 q.2
            ((fun ww : (Fin b → A) × (Fin b → A) ↦ (ww.1, ww.2, (0 : ℤ))) ⁻¹' S)
      else
        maxBlockCoupling g hg b q.1 q.2
          ((fun ww : (Fin b → A) × (Fin b → A) ↦ (ww.1, ww.2, (0 : ℤ))) ⁻¹' S) := by
    ext q
    unfold blockJointMeasure
    dsimp only [b, D]
    split_ifs <;> simp [Measure.map_apply Measurable.of_discrete hS]
  rw [hfull]
  exact Measurable.ite hpq_set
    (Measurable.add
      (Measurable.add
        (measurable_const.mul ((Measure.measurable_coe (Measurable.of_discrete hS)).comp hdiag_m))
        ((ENNReal.measurable_ofReal.comp (hq_meas.sub measurable_const)).mul
          ((Measure.measurable_coe (Measurable.of_discrete hS)).comp hdiag_m)))
      ((ENNReal.measurable_ofReal.comp (measurable_const.sub hq_meas)).mul
        ((Measure.measurable_coe (Measurable.of_discrete hS)).comp hoff_m)))
    ((Measure.measurable_coe (Measurable.of_discrete hS)).comp hM)

/-- Markov transition kernel of the macro-block coupled chain on `CoupState A`. -/
@[expose] noncomputable def coupKernel (N K : ℕ) (g : (ℕ → A) → ℝ) (hg : IsDoeblinFunction g)
    (p : ℕ → ℝ) (_hp0 : ∀ ℓ, 0 ≤ p ℓ) (_hp1 : ∀ ℓ, p ℓ ≤ 1) :
    Kernel (CoupState A) (CoupState A) where
  toFun := coupStepMeasure N K g hg p
  measurable' := by
    classical
    have hrem_set : MeasurableSet {s : CoupState A | s.rem ≠ 0} :=
      (measurable_coupState_rem (measurableSet_singleton 0)).compl
    have hdirac_m : Measurable (fun s : CoupState A ↦ Measure.dirac (stepRemState s)) :=
      Measure.measurable_dirac.comp measurable_stepRemState
    have h_else_m : Measurable (fun s : CoupState A ↦
        (maxBlockCoupling g hg 1 s.x s.x').map
          (fun ww ↦ launchState s.x s.x' ww.1 ww.2 (s.y + 1))) := by
      refine measurable_map_of_countable
        ((measurable_maxBlockCoupling g hg 1).comp
          (measurable_coupState_x.prodMk measurable_coupState_x'))
        fun ww ↦ measurable_launchState.comp
          (measurable_coupState_x.prodMk (measurable_coupState_x'.prodMk
            (measurable_const.prodMk (measurable_const.prodMk
              (measurable_coupState_y.add measurable_const)))))
    have h_for_ell : ∀ ℓ : ℕ, Measurable (fun s : CoupState A ↦
        (blockJointMeasure N K g hg p ℓ s.x s.x').map
          (fun t ↦ launchState s.x s.x' t.1 t.2.1 t.2.2)) := fun ℓ ↦
      measurable_map_of_countable
        ((measurable_blockJointMeasure N K g hg p ℓ).comp
          (measurable_coupState_x.prodMk measurable_coupState_x'))
        fun t ↦ measurable_launchState.comp
          (measurable_coupState_x.prodMk (measurable_coupState_x'.prodMk
            (measurable_const.prodMk (measurable_const.prodMk measurable_const))))
    refine Measure.measurable_of_measurable_coe _ fun E hE ↦ ?_
    have h_brk_m : Measurable (fun s : CoupState A ↦
        if h : isBreakingState N K s.y then
          let ℓ := Classical.choose ((isBreakingState_iff N K s.y).mp h)
          ((blockJointMeasure N K g hg p ℓ s.x s.x').map
            (fun t ↦ launchState s.x s.x' t.1 t.2.1 t.2.2)) E
        else
          ((maxBlockCoupling g hg 1 s.x s.x').map
            (fun ww ↦ launchState s.x s.x' ww.1 ww.2 (s.y + 1))) E) := by
      have htsum_eq : (fun s : CoupState A ↦
          if h : isBreakingState N K s.y then
            let ℓ := Classical.choose ((isBreakingState_iff N K s.y).mp h)
            ((blockJointMeasure N K g hg p ℓ s.x s.x').map
              (fun t ↦ launchState s.x s.x' t.1 t.2.1 t.2.2)) E
          else
            ((maxBlockCoupling g hg 1 s.x s.x').map
              (fun ww ↦ launchState s.x s.x' ww.1 ww.2 (s.y + 1))) E) =
          fun s : CoupState A ↦
            ∑' z : ℤ, if s.y = z then
              if h : isBreakingState N K z then
                let ℓ := Classical.choose ((isBreakingState_iff N K z).mp h)
                ((blockJointMeasure N K g hg p ℓ s.x s.x').map
                  (fun t ↦ launchState s.x s.x' t.1 t.2.1 t.2.2)) E
              else
                ((maxBlockCoupling g hg 1 s.x s.x').map
                  (fun ww ↦ launchState s.x s.x' ww.1 ww.2 (z + 1))) E
            else 0 := by
        ext s
        rw [tsum_eq_single s.y]
        · simp
        · intro z hz
          simp [Ne.symm hz]
      rw [htsum_eq]
      refine Measurable.tsum fun z ↦
        Measurable.ite (measurable_coupState_y (measurableSet_singleton z)) ?_ measurable_const
      by_cases hz : isBreakingState N K z
      · simp only [dite_eq_left hz]
        exact (Measure.measurable_coe hE).comp
          (h_for_ell (Classical.choose ((isBreakingState_iff N K z).mp hz)))
      · simp only [dite_eq_right hz]
        refine (Measure.measurable_coe hE).comp ?_
        refine measurable_map_of_countable
          ((measurable_maxBlockCoupling g hg 1).comp
            (measurable_coupState_x.prodMk measurable_coupState_x'))
          fun ww ↦ measurable_launchState.comp
            (measurable_coupState_x.prodMk (measurable_coupState_x'.prodMk
              (measurable_const.prodMk (measurable_const.prodMk measurable_const))))
    have hfull : (fun s : CoupState A ↦ coupStepMeasure N K g hg p s E) =
        fun s : CoupState A ↦
          if s.rem ≠ 0 then (Measure.dirac (stepRemState s)) E
          else if h : isBreakingState N K s.y then
            let ℓ := Classical.choose ((isBreakingState_iff N K s.y).mp h)
            ((blockJointMeasure N K g hg p ℓ s.x s.x').map
              (fun t ↦ launchState s.x s.x' t.1 t.2.1 t.2.2)) E
          else
            ((maxBlockCoupling g hg 1 s.x s.x').map
              (fun ww ↦ launchState s.x s.x' ww.1 ww.2 (s.y + 1))) E := by
      ext s
      unfold coupStepMeasure
      split_ifs <;> rfl
    rw [hfull]
    exact Measurable.ite hrem_set ((Measure.measurable_coe hE).comp hdirac_m) h_brk_m

@[simp] theorem coupKernel_apply (N K : ℕ) (g : (ℕ → A) → ℝ) (hg : IsDoeblinFunction g)
    (p : ℕ → ℝ) (hp0 : ∀ ℓ, 0 ≤ p ℓ) (hp1 : ∀ ℓ, p ℓ ≤ 1) (s : CoupState A) :
    coupKernel N K g hg p hp0 hp1 s = coupStepMeasure N K g hg p s := rfl

instance isMarkovKernel_coupKernel (N K : ℕ) (g : (ℕ → A) → ℝ) (hg : IsDoeblinFunction g)
    (p : ℕ → ℝ) (hp0 : ∀ ℓ, 0 ≤ p ℓ) (hp1 : ∀ ℓ, p ℓ ≤ 1) :
    IsMarkovKernel (coupKernel N K g hg p hp0 hp1) := by
  classical
  refine ⟨fun s ↦ ?_⟩
  change IsProbabilityMeasure (coupStepMeasure N K g hg p s)
  unfold coupStepMeasure
  by_cases hrem : s.rem ≠ 0
  · rw [ite_eq_left hrem]
    infer_instance
  · rw [ite_eq_right hrem]
    by_cases hbrk : isBreakingState N K s.y
    · rw [dite_eq_left hbrk]
      dsimp only
      have := isProbabilityMeasure_blockJointMeasure (N := N) (K := K) (g := g) (hg := hg)
        hp0 hp1 (Classical.choose ((isBreakingState_iff N K s.y).mp hbrk)) s.x s.x'
      refine ⟨?_⟩
      rw [Measure.map_apply Measurable.of_discrete MeasurableSet.univ, Set.preimage_univ,
        measure_univ]
    · rw [dite_eq_right hbrk]
      have := (isCoupling_maxBlockCoupling g hg 1 s.x s.x').isProbabilityMeasure
      refine ⟨?_⟩
      rw [Measure.map_apply Measurable.of_discrete MeasurableSet.univ, Set.preimage_univ,
        measure_univ]

/-- Initial distribution on `CoupState A` starting `(x^(0), x'^(0), Y^(0))` from `ν × ν' × δ_0`. -/
@[expose] noncomputable def initCoupMeasure (ν ν' : Measure (ℕ → A)) : Measure (CoupState A) :=
  (ν.prod ν').map (fun q ↦ (⟨q.1, q.2, 0, 0, q.1, q.2, 0⟩ : CoupState A))

omit [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A] in
theorem initCoupMeasure_def (ν ν' : Measure (ℕ → A)) :
    initCoupMeasure ν ν' =
      (ν.prod ν').map (fun q ↦ (⟨q.1, q.2, 0, 0, q.1, q.2, 0⟩ : CoupState A)) := rfl

omit [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A] in
theorem measurable_initCoup_mk :
    Measurable (fun q : (ℕ → A) × (ℕ → A) ↦
      (⟨q.1, q.2, 0, 0, q.1, q.2, 0⟩ : CoupState A)) :=
  measurable_coupState_mk measurable_fst measurable_snd measurable_const measurable_const
    measurable_fst measurable_snd measurable_const

omit [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A] in
instance isProbabilityMeasure_initCoupMeasure (ν ν' : Measure (ℕ → A))
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ν'] :
    IsProbabilityMeasure (initCoupMeasure ν ν') := by
  rw [initCoupMeasure_def]
  refine ⟨?_⟩
  rw [Measure.map_apply measurable_initCoup_mk MeasurableSet.univ, Set.preimage_univ, measure_univ]

/-- Canonical trajectory law of the macro-block coupled Markov chain `(x^(n), x'^(n), Y^(n))`. -/
@[expose] noncomputable def coupledLaw (N K : ℕ) (g : (ℕ → A) → ℝ) (hg : IsDoeblinFunction g)
    (p : ℕ → ℝ) (hp0 : ∀ ℓ, 0 ≤ p ℓ) (hp1 : ∀ ℓ, p ℓ ≤ 1)
    (ν ν' : Measure (ℕ → A)) : Measure (ℕ → CoupState A) :=
  TauCeti.Probability.markovChainLaw (initCoupMeasure ν ν')
    (coupKernel N K g hg p hp0 hp1)

theorem coupledLaw_def (N K : ℕ) (g : (ℕ → A) → ℝ) (hg : IsDoeblinFunction g)
    (p : ℕ → ℝ) (hp0 : ∀ ℓ, 0 ≤ p ℓ) (hp1 : ∀ ℓ, p ℓ ≤ 1)
    (ν ν' : Measure (ℕ → A)) :
    coupledLaw N K g hg p hp0 hp1 ν ν' =
      TauCeti.Probability.markovChainLaw (initCoupMeasure ν ν')
        (coupKernel N K g hg p hp0 hp1) := rfl

instance isProbabilityMeasure_coupledLaw (N K : ℕ) (g : (ℕ → A) → ℝ) (hg : IsDoeblinFunction g)
    (p : ℕ → ℝ) (hp0 : ∀ ℓ, 0 ≤ p ℓ) (hp1 : ∀ ℓ, p ℓ ≤ 1)
    (ν ν' : Measure (ℕ → A)) [IsProbabilityMeasure ν] [IsProbabilityMeasure ν'] :
    IsProbabilityMeasure (coupledLaw N K g hg p hp0 hp1 ν ν') := by
  rw [coupledLaw_def]
  infer_instance

end CoupledKernel

end Papers.arxiv_2303_13891
