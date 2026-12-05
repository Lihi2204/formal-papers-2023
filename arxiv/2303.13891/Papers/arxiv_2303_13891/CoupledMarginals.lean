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

public import Papers.arxiv_2303_13891.CoupledProcess
import TauCeti.Probability.Process.PathLaw.Filtration

/-!
# Pathwise Agreement and Auxiliary Marginal Law of the Coupled Process

Pathwise agreement invariant and `Y^(n)` marginal trajectory identification for the macro-block
coupled process `(x^(n), x'^(n), Y^(n))_{n ≥ 0}` from Section 2 (`\label{sec:pfmn}`,
`main.tex:555-620`) of `arXiv:2303.13891` (*Doeblin measures: uniqueness and mixing properties*,
Berger–Conache–Johansson–Öberg):

* `GoodState` and `ae_forall_agreementLength_ge`: almost surely for every `n : ℕ`,
  `agreementLength (ω n).x (ω n).x' ≥ ((ω n).y).toNat`.
* `map_coupledLaw_y`: the auxiliary process `(ω n).y` follows `yChainLaw N K p hp0 hp1`.
* `map_blockJointMeasure_fst` and `map_blockJointMeasure_snd`: coordinate block marginals of
  `blockJointMeasure`.

## Source correspondence

* `main.tex` (Section 2 `\label{sec:pfmn}`, `main.tex:555-620`):
  * Pathwise invariant `\kappa(x^{(n)}, x'^{(n)}) \ge Y^{(n)}`: `GoodState`,
    `ae_forall_goodState`, `ae_forall_agreementLength_ge`.
  * Marginal law of `(Y^(n))`: `map_coupledLaw_y`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators Topology

namespace Papers.arxiv_2303_13891

open SymbolicDynamics.FullShift

/-! ### Pathwise Invariant `GoodState` and Agreement Lower Bound -/

section PathwiseAgreement

/-- Pathwise structural invariant preserved at every step of the macro-block coupled chain:
`s.targetY` is a breaking state `B_ℓ`, `s.rem` is strictly less than the current macro-block
duration, `(s.x, s.x', s.y)` equals `((shift A)^[s.rem] s.targetX, (shift A)^[s.rem] s.targetX',
s.targetY - s.rem)`, `s.targetX` and `s.targetX'` agree on the prefix of length `s.targetY` when
`s.targetY > 0`, and `agreementLength s.x s.x' ≥ s.y.toNat`. -/
def GoodState {A : Type*} (N K : ℕ) (s : CoupState A) : Prop :=
  isBreakingState N K s.targetY ∧
  (s.targetY = 0 ∨ ∃ ℓ : ℕ, s.targetY = breakingState N K (ℓ + 1) ∧ s.rem < stepLen N K ℓ) ∧
  (s.y.toNat : ℕ∞) ≤ agreementLength s.x s.x' ∧
  s.x = (TauCeti.Probability.shift A)^[s.rem] s.targetX ∧
  s.x' = (TauCeti.Probability.shift A)^[s.rem] s.targetX' ∧
  s.y = s.targetY - (s.rem : ℤ) ∧
  (0 < s.targetY →
    TauCeti.Probability.prefixProj A s.targetY.toNat s.targetX =
      TauCeti.Probability.prefixProj A s.targetY.toNat s.targetX')

private lemma prefixProj_prependWord_add {A : Type*} {b m : ℕ} (w : Fin b → A)
    {x x' : ℕ → A}
    (hx : TauCeti.Probability.prefixProj A m x = TauCeti.Probability.prefixProj A m x') :
    TauCeti.Probability.prefixProj A (b + m) (prependWord w x) =
      TauCeti.Probability.prefixProj A (b + m) (prependWord w x') := by
  ext ⟨i, hi⟩
  simp only [TauCeti.Probability.prefixProj_apply]
  by_cases hib : i < b
  · simp [hib]
  · rw [prependWord_of_ge w x (not_lt.mp hib), prependWord_of_ge w x' (not_lt.mp hib)]
    exact congrFun hx ⟨i - b, by omega⟩

private lemma goodState_init {A : Type*} (N K : ℕ) (x x' : ℕ → A) :
    GoodState N K ⟨x, x', 0, 0, x, x', 0⟩ := by
  refine ⟨isBreakingState_breakingState N K 0, Or.inl rfl, ?_, rfl, rfl, rfl,
    fun h ↦ absurd h (lt_irrefl 0)⟩
  simp

private lemma goodState_stepRemState {A : Type*} {N K : ℕ} (hN : 1 ≤ N) (hK : 2 ≤ K)
    {s : CoupState A} (hs : GoodState N K s) :
    GoodState N K (stepRemState s) := by
  obtain ⟨hbrk, hcases, _, _, _, _, hpref⟩ := hs
  rw [stepRemState_def]
  dsimp only
  refine ⟨hbrk, ?_, ?_, rfl, rfl, rfl, hpref⟩
  · rcases hcases with hy0 | ⟨ℓ, hyℓ, hrℓ⟩
    · exact Or.inl hy0
    · exact Or.inr ⟨ℓ, hyℓ, by dsimp only; omega⟩
  · rcases hcases with hy0 | ⟨ℓ, hyℓ, hrℓ⟩
    · rw [hy0]
      have htoNat : ((0 : ℤ) - ((s.rem - 1 : ℕ) : ℤ)).toNat = 0 := Int.toNat_of_nonpos (by omega)
      rw [htoNat, Nat.cast_zero]
      exact bot_le
    · have hpos : 0 < s.targetY := hyℓ ▸ breakingState_pos hN (by omega) (by omega)
      have hm : (s.targetY.toNat : ℕ∞) ≤ agreementLength s.targetX s.targetX' :=
        coe_le_agreementLength_iff.mpr (hpref hpos)
      have hB_le : stepLen N K ℓ ≤ s.targetY.toNat := by
        have h1 : (stepLen N K ℓ : ℤ) ≤ breakingState N K (ℓ + 1) := by
          rw [natCast_stepLen hN hK]
          have := breakingState_nonneg N K ℓ
          linarith
        omega
      have hr_le : s.rem - 1 ≤ s.targetY.toNat := by omega
      have htoNat : (s.targetY - ((s.rem - 1 : ℕ) : ℤ)).toNat = s.targetY.toNat - (s.rem - 1) := by
        omega
      rw [htoNat]
      exact coe_sub_le_agreementLength_shift_iterate hm hr_le

private lemma goodState_launchState {A : Type*} {N K ℓ : ℕ} (hN : 1 ≤ N) (hK : 2 ≤ K)
    {s : CoupState A} (hs : GoodState N K s) (hrem : s.rem = 0)
    (hyℓ : breakingState N K ℓ = s.y)
    {w w' : Fin (stepLen N K ℓ) → A} {ty : ℤ}
    (hty : ty = 0 ∨ (ty = breakingState N K (ℓ + 1) ∧ w = w')) :
    GoodState N K (launchState s.x s.x' w w' ty) := by
  obtain ⟨_, _, _, hx_eq, hx'_eq, hy_eq, hpref⟩ := hs
  have hsx : s.x = s.targetX := by simpa [hrem] using hx_eq
  have hsx' : s.x' = s.targetX' := by simpa [hrem] using hx'_eq
  have hsy : s.y = s.targetY := by simpa [hrem] using hy_eq
  rcases hty with rfl | ⟨rfl, hw⟩
  · rw [launchState_def]
    dsimp only
    refine ⟨isBreakingState_breakingState N K 0, Or.inl rfl, ?_, rfl, rfl, rfl,
      fun h ↦ absurd h (lt_irrefl 0)⟩
    have htoNat : ((0 : ℤ) - ((stepLen N K ℓ - 1 : ℕ) : ℤ)).toNat = 0 :=
      Int.toNat_of_nonpos (by omega)
    rw [htoNat, Nat.cast_zero]
    exact bot_le
  · rw [launchState_def]
    dsimp only
    let b := stepLen N K ℓ
    have hb_pos : 0 < b := stepLen_pos hN hK ℓ
    have hpref_next :
        TauCeti.Probability.prefixProj A (breakingState N K (ℓ + 1)).toNat (prependWord w s.x) =
        TauCeti.Probability.prefixProj A (breakingState N K (ℓ + 1)).toNat
          (prependWord w' s.x') := by
      rw [← hw]
      cases ℓ with
      | zero =>
        have hB1 : (breakingState N K 1).toNat = b := by
          simp [b, stepLen_zero, breakingState_succ]
        rw [hB1]
        ext ⟨i, hi⟩
        have hiN : i < N := by simpa [b, stepLen_zero] using hi
        simp [prependWord_def, dite_eq_left hiN]
      | succ m =>
        have hpos_m : 0 < s.targetY := by
          rw [← hsy, ← hyℓ]
          exact breakingState_pos hN (by omega) (by omega)
        have hpref_m :
            TauCeti.Probability.prefixProj A (breakingState N K (m + 1)).toNat s.x =
            TauCeti.Probability.prefixProj A (breakingState N K (m + 1)).toNat s.x' := by
          have hBm : s.targetY.toNat = (breakingState N K (m + 1)).toNat := by
            rw [← hsy, ← hyℓ]
          rw [hsx, hsx', ← hBm]
          exact hpref hpos_m
        have hsum_eq : b + (breakingState N K (m + 1)).toNat =
            (breakingState N K (m + 2)).toNat := by
          have hadd := breakingState_add_stepLen (N := N) (K := K) (ℓ := m + 1) hN hK
          have hnonneg1 := breakingState_nonneg N K (m + 1)
          have hnonneg2 := breakingState_nonneg N K (m + 2)
          zify [Int.toNat_of_nonneg hnonneg1, Int.toNat_of_nonneg hnonneg2]
          dsimp only [b]
          linarith
        rw [← hsum_eq]
        exact prefixProj_prependWord_add w hpref_m
    refine ⟨isBreakingState_breakingState N K (ℓ + 1),
      Or.inr ⟨ℓ, rfl, Nat.sub_lt hb_pos zero_lt_one⟩,
      ?_, rfl, rfl, rfl, fun _ ↦ hpref_next⟩
    have hm : ((breakingState N K (ℓ + 1)).toNat : ℕ∞) ≤
        agreementLength (prependWord w s.x) (prependWord w' s.x') :=
      coe_le_agreementLength_iff.mpr hpref_next
    have hr_le : b - 1 ≤ (breakingState N K (ℓ + 1)).toNat := by
      have h1 : (b : ℤ) ≤ breakingState N K (ℓ + 1) := by
        dsimp only [b]
        rw [natCast_stepLen hN hK]
        have := breakingState_nonneg N K ℓ
        linarith
      omega
    have htoNat : (breakingState N K (ℓ + 1) - ((b - 1 : ℕ) : ℤ)).toNat =
        (breakingState N K (ℓ + 1)).toNat - (b - 1) := by
      have hpos := breakingState_pos hN (by omega) (by omega : 1 ≤ ℓ + 1)
      omega
    rw [htoNat]
    exact coe_sub_le_agreementLength_shift_iterate hm hr_le

section MeasurableGoodState

variable {A : Type*} [MeasurableSpace A] [MeasurableEq A]

private lemma measurableSet_goodState (N K : ℕ) :
    MeasurableSet {s : CoupState A | GoodState N K s} := by
  have heq : {s : CoupState A | GoodState N K s} =
      (⋃ ℓ : ℕ, (fun s : CoupState A ↦ s.targetY) ⁻¹' {breakingState N K ℓ}) ∩
      (((fun s : CoupState A ↦ s.targetY) ⁻¹' {0}) ∪
        ⋃ ℓ : ℕ, ((fun s : CoupState A ↦ s.targetY) ⁻¹' {breakingState N K (ℓ + 1)}) ∩
          ((fun s : CoupState A ↦ s.rem) ⁻¹' {r : ℕ | r < stepLen N K ℓ})) ∩
      {s : CoupState A | (s.y.toNat : ℕ∞) ≤ agreementLength s.x s.x'} ∩
      {s : CoupState A | s.x = (TauCeti.Probability.shift A)^[s.rem] s.targetX} ∩
      {s : CoupState A | s.x' = (TauCeti.Probability.shift A)^[s.rem] s.targetX'} ∩
      {s : CoupState A | s.y = s.targetY - (s.rem : ℤ)} ∩
      {s : CoupState A | 0 < s.targetY →
        TauCeti.Probability.prefixProj A s.targetY.toNat s.targetX =
          TauCeti.Probability.prefixProj A s.targetY.toNat s.targetX'} := by
    ext s
    simp only [mem_ofPred_eq, GoodState, isBreakingState_iff, mem_inter_iff, mem_iUnion,
      mem_preimage, mem_singleton_iff, mem_union]
    tauto
  rw [heq]
  have h1 : MeasurableSet
      (⋃ ℓ : ℕ, (fun s : CoupState A ↦ s.targetY) ⁻¹' {breakingState N K ℓ}) :=
    MeasurableSet.iUnion fun ℓ ↦ measurable_coupState_targetY (measurableSet_singleton _)
  have h2 : MeasurableSet
      (((fun s : CoupState A ↦ s.targetY) ⁻¹' {0}) ∪
        ⋃ ℓ : ℕ, ((fun s : CoupState A ↦ s.targetY) ⁻¹' {breakingState N K (ℓ + 1)}) ∩
          ((fun s : CoupState A ↦ s.rem) ⁻¹' {r : ℕ | r < stepLen N K ℓ})) :=
    (measurable_coupState_targetY (measurableSet_singleton 0)).union
      (MeasurableSet.iUnion fun ℓ ↦
        (measurable_coupState_targetY (measurableSet_singleton _)).inter
          (measurable_coupState_rem (MeasurableSet.of_discrete)))
  have h3 : MeasurableSet {s : CoupState A | (s.y.toNat : ℕ∞) ≤ agreementLength s.x s.x'} := by
    have hsub : {s : CoupState A | (s.y.toNat : ℕ∞) ≤ agreementLength s.x s.x'} =
        ((fun s : CoupState A ↦ s.y) ⁻¹' Iic 0) ∪
          ⋃ k : ℕ, ((fun s : CoupState A ↦ s.y) ⁻¹' {(k : ℤ)}) ∩
            ⋂ i : Fin k, {s : CoupState A | s.x i = s.x' i} := by
      ext s
      simp only [mem_ofPred_eq, mem_union, mem_preimage, mem_Iic, mem_iUnion, mem_inter_iff,
        mem_singleton_iff, mem_iInter]
      constructor
      · intro h
        by_cases hy : s.y ≤ 0
        · exact Or.inl hy
        · right
          refine ⟨s.y.toNat, by omega, fun i ↦ ?_⟩
          rw [coe_le_agreementLength_iff] at h
          exact congrFun h i
      · rintro (hy | ⟨k, hky, hk⟩)
        · rw [Int.toNat_of_nonpos hy, Nat.cast_zero]
          exact bot_le
        · have htoNat : s.y.toNat = k := by omega
          rw [htoNat, coe_le_agreementLength_iff]
          ext i
          exact hk i
    rw [hsub]
    refine (measurable_coupState_y measurableSet_Iic).union
      (MeasurableSet.iUnion fun k ↦
        (measurable_coupState_y (measurableSet_singleton _)).inter
          (MeasurableSet.iInter fun i ↦
            measurableSet_eq_fun ((measurable_pi_apply (i : ℕ)).comp measurable_coupState_x)
              ((measurable_pi_apply (i : ℕ)).comp measurable_coupState_x')))
  have h4 :
      MeasurableSet {s : CoupState A | s.x = (TauCeti.Probability.shift A)^[s.rem] s.targetX} := by
    have hfin : {s : CoupState A | s.x = (TauCeti.Probability.shift A)^[s.rem] s.targetX} =
        ⋂ i : ℕ, {s : CoupState A | s.x i = s.targetX (i + s.rem)} := by
      ext s
      simp only [mem_ofPred_eq, mem_iInter, funext_iff, shift_iterate_apply]
    rw [hfin]
    exact MeasurableSet.iInter fun i ↦
      measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_coupState_x)
        (measurable_eval_nat_shift measurable_coupState_targetX measurable_coupState_rem i)
  have h5 :
      MeasurableSet
        {s : CoupState A | s.x' = (TauCeti.Probability.shift A)^[s.rem] s.targetX'} := by
    have hfin :
        {s : CoupState A | s.x' = (TauCeti.Probability.shift A)^[s.rem] s.targetX'} =
        ⋂ i : ℕ, {s : CoupState A | s.x' i = s.targetX' (i + s.rem)} := by
      ext s
      simp only [mem_ofPred_eq, mem_iInter, funext_iff, shift_iterate_apply]
    rw [hfin]
    exact MeasurableSet.iInter fun i ↦
      measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_coupState_x')
        (measurable_eval_nat_shift measurable_coupState_targetX' measurable_coupState_rem i)
  have h6 : MeasurableSet {s : CoupState A | s.y = s.targetY - (s.rem : ℤ)} :=
    measurableSet_eq_fun measurable_coupState_y
      (measurable_coupState_targetY.sub (Measurable.of_discrete.comp measurable_coupState_rem))
  have h7 : MeasurableSet {s : CoupState A | 0 < s.targetY →
      TauCeti.Probability.prefixProj A s.targetY.toNat s.targetX =
        TauCeti.Probability.prefixProj A s.targetY.toNat s.targetX'} := by
    have hsub : {s : CoupState A | 0 < s.targetY →
        TauCeti.Probability.prefixProj A s.targetY.toNat s.targetX =
          TauCeti.Probability.prefixProj A s.targetY.toNat s.targetX'} =
        ((fun s : CoupState A ↦ s.targetY) ⁻¹' Iic 0) ∪
          ⋃ k : ℕ, ((fun s : CoupState A ↦ s.targetY) ⁻¹' {((k + 1 : ℕ) : ℤ)}) ∩
            ⋂ i : Fin (k + 1), {s : CoupState A | s.targetX i = s.targetX' i} := by
      ext s
      simp only [mem_ofPred_eq, mem_union, mem_preimage, mem_Iic, mem_iUnion, mem_inter_iff,
        mem_singleton_iff, mem_iInter, funext_iff, TauCeti.Probability.prefixProj_apply]
      constructor
      · intro h
        by_cases hy : s.targetY ≤ 0
        · exact Or.inl hy
        · right
          obtain ⟨k, hk⟩ : ∃ k : ℕ, s.targetY = ((k + 1 : ℕ) : ℤ) :=
            ⟨s.targetY.toNat - 1, by omega⟩
          refine ⟨k, hk, fun i ↦ ?_⟩
          have hi' : (i : ℕ) < s.targetY.toNat := by omega
          exact h (by omega) ⟨i, hi'⟩
      · rintro (hy | ⟨k, hky, hk⟩) hpos ⟨i, hi⟩
        · omega
        · have hi' : i < k + 1 := by omega
          exact hk ⟨i, hi'⟩
    rw [hsub]
    refine (measurable_coupState_targetY measurableSet_Iic).union
      (MeasurableSet.iUnion fun k ↦
        (measurable_coupState_targetY (measurableSet_singleton _)).inter
          (MeasurableSet.iInter fun i ↦
            measurableSet_eq_fun ((measurable_pi_apply (i : ℕ)).comp measurable_coupState_targetX)
              ((measurable_pi_apply (i : ℕ)).comp measurable_coupState_targetX')))
  exact (((((h1.inter h2).inter h3).inter h4).inter h5).inter h6).inter h7

end MeasurableGoodState

section AgreementMain

variable {A : Type*} [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
  [MeasurableSpace A] [BorelSpace A]

private lemma ae_coupStepMeasure_goodState {N K : ℕ} (hN : 1 ≤ N) (hK : 2 ≤ K)
    {g : (ℕ → A) → ℝ} {hg : IsDoeblinFunction g} {p : ℕ → ℝ}
    (hp : ∀ ℓ, 0 < p ℓ)
    (hpq_all : ∀ ℓ x x', ((breakingState N K ℓ).toNat : ℕ∞) ≤ agreementLength x x' →
      p ℓ ≤ (maxBlockCoupling g hg (stepLen N K ℓ) x x').real
        (Set.diagonal (Fin (stepLen N K ℓ) → A)))
    {s : CoupState A} (hs : GoodState N K s) :
    ∀ᵐ s' ∂coupStepMeasure N K g hg p s, GoodState N K s' := by
  by_cases hrem : s.rem ≠ 0
  · rw [coupStepMeasure_of_rem_ne_zero g hg p hrem, ae_dirac_iff (measurableSet_goodState N K)]
    exact goodState_stepRemState hN hK hs
  · have hrem0 : s.rem = 0 := not_ne_iff.mp hrem
    have hsy : s.y = s.targetY := by simpa [hrem0] using hs.2.2.2.2.2.1
    obtain ⟨ℓ, hyℓ⟩ := (isBreakingState_iff N K s.y).mp (hsy ▸ hs.1)
    have hagree : ((breakingState N K ℓ).toNat : ℕ∞) ≤ agreementLength s.x s.x' := by
      rw [hyℓ]; exact hs.2.2.1
    rw [coupStepMeasure_of_rem_eq_zero_of_isBreakingState hN hK g hg p hrem0 hyℓ,
      ae_map_iff Measurable.of_discrete.aemeasurable (measurableSet_goodState N K)]
    have heq_y : ∀ᵐ t ∂blockJointMeasure N K g hg p ℓ s.x s.x',
        t.2.2 = breakingState N K (ℓ + 1) ∨ t.2.2 = 0 := by
      have hm := map_blockJointMeasure_targetY (N := N) (K := K) (g := g) (hg := hg) (p := p)
        (hpq_all ℓ s.x s.x' hagree)
      rw [ae_iff]
      have hpre : {t : (Fin (stepLen N K ℓ) → A) × (Fin (stepLen N K ℓ) → A) × ℤ |
          ¬(t.2.2 = breakingState N K (ℓ + 1) ∨ t.2.2 = 0)} =
          (fun t : (Fin (stepLen N K ℓ) → A) × (Fin (stepLen N K ℓ) → A) × ℤ ↦ t.2.2) ⁻¹'
            ({breakingState N K (ℓ + 1), 0}ᶜ) := by
        ext t; simp
      rw [hpre, ← Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete, hm]
      simp
    have heq_w := ae_blockJointMeasure_eq_of_targetY_ne_zero (N := N) (K := K) (g := g) (hg := hg)
      hp ℓ s.x s.x'
    refine (heq_y.and heq_w).mono fun t ⟨hy_or, hw_imp⟩ ↦ ?_
    refine goodState_launchState hN hK hs hrem0 hyℓ ?_
    rcases hy_or with hy1 | hy0
    · right
      have hne0 : t.2.2 ≠ 0 := by
        rw [hy1]
        exact (breakingState_pos hN (by omega) (by omega)).ne'
      exact ⟨hy1, hw_imp hne0⟩
    · exact Or.inl hy0

theorem ae_forall_goodState {N K : ℕ} (hN : 1 ≤ N) (hK : 2 ≤ K)
    {g : (ℕ → A) → ℝ} {hg : IsDoeblinFunction g} {p : ℕ → ℝ}
    (hp : ∀ ℓ, 0 < p ℓ) (hp1 : ∀ ℓ, p ℓ ≤ 1)
    (hpq_all : ∀ ℓ x x', ((breakingState N K ℓ).toNat : ℕ∞) ≤ agreementLength x x' →
      p ℓ ≤ (maxBlockCoupling g hg (stepLen N K ℓ) x x').real
        (Set.diagonal (Fin (stepLen N K ℓ) → A)))
    (ν ν' : Measure (ℕ → A)) [IsProbabilityMeasure ν] [IsProbabilityMeasure ν'] :
    ∀ᵐ ω ∂coupledLaw N K g hg p (fun ℓ ↦ (hp ℓ).le) hp1 ν ν',
      ∀ n : ℕ, GoodState N K (ω n) := by
  rw [ae_all_iff]
  intro n
  induction n with
  | zero =>
    rw [ae_iff]
    have hpre : {ω : ℕ → CoupState A | ¬ GoodState N K (ω 0)} =
        (fun ω : ℕ → CoupState A ↦ ω 0) ⁻¹' {s : CoupState A | GoodState N K s}ᶜ := rfl
    rw [hpre, ← Measure.map_apply (measurable_pi_apply (0 : ℕ))
      (measurableSet_goodState N K).compl, coupledLaw_def,
      TauCeti.Probability.markovChainLaw_map_eval_zero, initCoupMeasure_def,
      Measure.map_apply measurable_initCoup_mk (measurableSet_goodState N K).compl]
    have hemp : (fun q : (ℕ → A) × (ℕ → A) ↦ (⟨q.1, q.2, 0, 0, q.1, q.2, 0⟩ : CoupState A)) ⁻¹'
        {s : CoupState A | GoodState N K s}ᶜ = ∅ := by
      ext q
      simp [goodState_init]
    rw [hemp, measure_empty]
  | succ n ih =>
    have hpair := TauCeti.Probability.markovChainLaw_map_pair_succ (initCoupMeasure ν ν')
      (coupKernel N K g hg p (fun ℓ ↦ (hp ℓ).le) hp1) n
    rw [← coupledLaw_def] at hpair
    have hmsnd : MeasurableSet {q : CoupState A × CoupState A | GoodState N K q.2} :=
      (measurableSet_goodState N K).preimage measurable_snd
    have ih' : ∀ᵐ s ∂((coupledLaw N K g hg p (fun ℓ ↦ (hp ℓ).le) hp1 ν ν').map
        (fun ω : ℕ → CoupState A ↦ ω n)), GoodState N K s :=
      (ae_map_iff (f := fun ω : ℕ → CoupState A ↦ ω n) (p := GoodState N K)
        (measurable_pi_apply n).aemeasurable (measurableSet_goodState N K)).mpr ih
    have hae_pair : ∀ᵐ q ∂((coupledLaw N K g hg p (fun ℓ ↦ (hp ℓ).le) hp1 ν ν').map
        (fun ω : ℕ → CoupState A ↦ (ω n, ω (n + 1)))), GoodState N K q.2 := by
      rw [hpair, Measure.ae_compProd_iff hmsnd]
      exact ih'.mono fun s hs ↦ by
        simp only [coupKernel_apply]
        exact ae_coupStepMeasure_goodState hN hK hp hpq_all hs
    exact (ae_map_iff (f := fun ω : ℕ → CoupState A ↦ (ω n, ω (n + 1)))
      (p := fun q : CoupState A × CoupState A ↦ GoodState N K q.2)
      ((measurable_pi_apply n).prodMk (measurable_pi_apply (n + 1))).aemeasurable
      hmsnd).mp hae_pair

/-- Pathwise agreement bound (`main.tex:555-563`): almost surely under the coupled process law,
`agreementLength x^(n) x'^(n) ≥ Y^(n).toNat` holds simultaneously for all `n : ℕ`. -/
theorem ae_forall_agreementLength_ge {N K : ℕ} (hN : 1 ≤ N) (hK : 2 ≤ K)
    {g : (ℕ → A) → ℝ} {hg : IsDoeblinFunction g} {p : ℕ → ℝ}
    (hp : ∀ ℓ, 0 < p ℓ) (hp1 : ∀ ℓ, p ℓ ≤ 1)
    (hpq_all : ∀ ℓ x x', ((breakingState N K ℓ).toNat : ℕ∞) ≤ agreementLength x x' →
      p ℓ ≤ (maxBlockCoupling g hg (stepLen N K ℓ) x x').real
        (Set.diagonal (Fin (stepLen N K ℓ) → A)))
    (ν ν' : Measure (ℕ → A)) [IsProbabilityMeasure ν] [IsProbabilityMeasure ν'] :
    ∀ᵐ ω ∂coupledLaw N K g hg p (fun ℓ ↦ (hp ℓ).le) hp1 ν ν',
      ∀ n : ℕ, (((ω n).y).toNat : ℕ∞) ≤ agreementLength (ω n).x (ω n).x' :=
  (ae_forall_goodState hN hK hp hp1 hpq_all ν ν').mono fun _ hω n ↦ (hω n).2.2.1

end AgreementMain

end PathwiseAgreement

/-! ### Marginal Trajectory Law of `Y^(n)` -/

section MarginalY

variable {A : Type*} [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
  [MeasurableSpace A] [BorelSpace A]

private lemma map_coupStepMeasure_y_of_goodState {N K : ℕ} (hN : 1 ≤ N) (hK : 2 ≤ K)
    {g : (ℕ → A) → ℝ} {hg : IsDoeblinFunction g} {p : ℕ → ℝ}
    (hpq_all : ∀ ℓ x x', ((breakingState N K ℓ).toNat : ℕ∞) ≤ agreementLength x x' →
      p ℓ ≤ (maxBlockCoupling g hg (stepLen N K ℓ) x x').real
        (Set.diagonal (Fin (stepLen N K ℓ) → A)))
    {s : CoupState A} (hs : GoodState N K s) :
    (coupStepMeasure N K g hg p s).map (fun s' ↦ s'.y) = yStepMeasure N K p s.y := by
  by_cases hrem : s.rem ≠ 0
  · rw [coupStepMeasure_of_rem_ne_zero g hg p hrem, Measure.map_dirac]
    have hsy : s.y = s.targetY - (s.rem : ℤ) := hs.2.2.2.2.2.1
    have hrem1 : 1 ≤ s.rem := Nat.one_le_iff_ne_zero.mpr hrem
    have hstep_y : (stepRemState s).y = s.y + 1 := by
      rw [stepRemState_def]
      dsimp only
      omega
    have hnot_brk : ¬ isBreakingState N K s.y := by
      rcases hs.2.1 with hy0 | ⟨ℓ, hyℓ, hrℓ⟩
      · apply not_isBreakingState_of_neg
        omega
      · intro hbrk
        obtain ⟨m, hm⟩ := (isBreakingState_iff N K s.y).mp hbrk
        have hlt1 : breakingState N K ℓ < s.y := by
          have := natCast_stepLen (N := N) (K := K) (ℓ := ℓ) hN hK
          omega
        have hlt2 : s.y < breakingState N K (ℓ + 1) := by omega
        have hm1 : ℓ < m := (strictMono_breakingState hN hK).lt_iff_lt.mp (hm ▸ hlt1)
        have hm2 : m < ℓ + 1 := (strictMono_breakingState hN hK).lt_iff_lt.mp (hm ▸ hlt2)
        omega
    rw [hstep_y, yStepMeasure_of_not_isBreakingState p hnot_brk]
  · have hrem0 : s.rem = 0 := not_ne_iff.mp hrem
    have hsy : s.y = s.targetY := by simpa [hrem0] using hs.2.2.2.2.2.1
    obtain ⟨ℓ, hyℓ⟩ := (isBreakingState_iff N K s.y).mp (hsy ▸ hs.1)
    have hagree : ((breakingState N K ℓ).toNat : ℕ∞) ≤ agreementLength s.x s.x' := by
      rw [hyℓ]; exact hs.2.2.1
    rw [coupStepMeasure_of_rem_eq_zero_of_isBreakingState hN hK g hg p hrem0 hyℓ]
    have hcomp : ((fun s' : CoupState A ↦ s'.y) ∘
        fun t : (Fin (stepLen N K ℓ) → A) × (Fin (stepLen N K ℓ) → A) × ℤ ↦
          launchState s.x s.x' t.1 t.2.1 t.2.2) =
        fun t ↦ t.2.2 - ((stepLen N K ℓ - 1 : ℕ) : ℤ) := by
      ext t; rw [Function.comp_apply, launchState_def]
    rw [Measure.map_map measurable_coupState_y Measurable.of_discrete, hcomp]
    have hsub_map : (blockJointMeasure N K g hg p ℓ s.x s.x').map
        (fun t ↦ t.2.2 - ((stepLen N K ℓ - 1 : ℕ) : ℤ)) =
        ((blockJointMeasure N K g hg p ℓ s.x s.x').map (fun t ↦ t.2.2)).map
          (fun z : ℤ ↦ z - ((stepLen N K ℓ - 1 : ℕ) : ℤ)) :=
      (Measure.map_map
        (f := fun t : (Fin (stepLen N K ℓ) → A) × (Fin (stepLen N K ℓ) → A) × ℤ ↦ t.2.2)
        (g := fun z : ℤ ↦ z - ((stepLen N K ℓ - 1 : ℕ) : ℤ))
        Measurable.of_discrete Measurable.of_discrete).symm
    rw [hsub_map, map_blockJointMeasure_targetY (hpq_all ℓ s.x s.x' hagree),
      Measure.map_add _ _ Measurable.of_discrete,
      Measure.map_smul, Measure.map_smul, Measure.map_dirac, Measure.map_dirac,
      ← hyℓ, yStepMeasure_breakingState hN hK p ℓ]
    · have hb_pos := stepLen_pos hN hK ℓ
      have h1 : breakingState N K (ℓ + 1) - ((stepLen N K ℓ - 1 : ℕ) : ℤ) =
          breakingState N K ℓ + 1 := by
        have := natCast_stepLen (N := N) (K := K) (ℓ := ℓ) hN hK
        omega
      have h2 : (0 : ℤ) - ((stepLen N K ℓ - 1 : ℕ) : ℤ) = -(stepLen N K ℓ : ℤ) + 1 := by
        omega
      rw [h1, h2]
    all_goals exact Measurable.of_discrete.aemeasurable

/-- Marginal trajectory law of `(Y^(n))_{n ≥ 0}` under `coupledLaw` (`main.tex:565-575`). -/
theorem map_coupledLaw_y {N K : ℕ} (hN : 1 ≤ N) (hK : 2 ≤ K)
    {g : (ℕ → A) → ℝ} {hg : IsDoeblinFunction g} {p : ℕ → ℝ}
    (hp : ∀ ℓ, 0 < p ℓ) (hp1 : ∀ ℓ, p ℓ ≤ 1)
    (hpq_all : ∀ ℓ x x', ((breakingState N K ℓ).toNat : ℕ∞) ≤ agreementLength x x' →
      p ℓ ≤ (maxBlockCoupling g hg (stepLen N K ℓ) x x').real
        (Set.diagonal (Fin (stepLen N K ℓ) → A)))
    (ν ν' : Measure (ℕ → A)) [IsProbabilityMeasure ν] [IsProbabilityMeasure ν'] :
    (coupledLaw N K g hg p (fun ℓ ↦ (hp ℓ).le) hp1 ν ν').map (fun ω n ↦ (ω n).y) =
      yChainLaw N K p (fun ℓ ↦ (hp ℓ).le) hp1 := by
  set hp0 : ∀ ℓ, 0 ≤ p ℓ := fun ℓ ↦ (hp ℓ).le
  set P := coupledLaw N K g hg p hp0 hp1 ν ν'
  set η := coupKernel N K g hg p hp0 hp1
  set κ := yKernel N K p hp0 hp1
  have hY : ∀ n, Measurable fun ω : ℕ → CoupState A ↦ (ω n).y :=
    fun n ↦ measurable_coupState_y.comp (measurable_pi_apply n)
  have hae := ae_forall_goodState hN hK hp hp1 hpq_all ν ν'
  refine ((TauCeti.Probability.hasLaw_markovChainLaw_iff (Measure.dirac (0 : ℤ)) κ
    (X := fun n (ω : ℕ → CoupState A) ↦ (ω n).y)
    fun n ↦ (hY n).aemeasurable).2 ⟨?_, fun n ↦ ?_⟩).map_eq
  · have hcomp0 : (fun ω : ℕ → CoupState A ↦ (ω 0).y) =
        (fun s : CoupState A ↦ s.y) ∘ (fun ω : ℕ → CoupState A ↦ ω 0) := rfl
    rw [hcomp0, ← Measure.map_map measurable_coupState_y (measurable_pi_apply (0 : ℕ))]
    dsimp only [P]
    rw [coupledLaw_def, TauCeti.Probability.markovChainLaw_map_eval_zero, initCoupMeasure_def,
      Measure.map_map measurable_coupState_y measurable_initCoup_mk]
    change ((ν.prod ν').map (fun _ : (ℕ → A) × (ℕ → A) ↦ (0 : ℤ))) = Measure.dirac 0
    rw [Measure.map_const, measure_univ, one_smul]
  · refine Measure.ext_prod fun {E C} hE hC ↦ ?_
    have hpre : Measurable fun (ω : ℕ → CoupState A) (i : Fin (n + 1)) ↦ (ω i.1).y :=
      measurable_pi_iff.mpr fun i ↦ hY i
    have hB : MeasurableSet[MeasureTheory.Filtration.piLE n]
        ((fun (ω : ℕ → CoupState A) (i : Fin (n + 1)) ↦ (ω i.1).y) ⁻¹' E) := by
      rw [MeasureTheory.Filtration.piLE_eq_comap_prefix]
      exact ⟨(fun (w : Fin (n + 1) → CoupState A) i ↦ (w i).y) ⁻¹' E,
        hE.preimage (measurable_pi_iff.mpr fun i ↦
          measurable_coupState_y.comp (measurable_pi_apply i)), rfl⟩
    rw [TauCeti.Probability.prefixLaw_compProd_apply_prod κ hY n hE hC,
      Measure.map_apply (hpre.prodMk (hY (n + 1))) (hE.prod hC)]
    have hfib : (fun (ω : ℕ → CoupState A) ↦
        ((fun i : Fin (n + 1) ↦ (ω i.1).y), (ω (n + 1)).y)) ⁻¹' (E ×ˢ C) =
        ((fun (ω : ℕ → CoupState A) (i : Fin (n + 1)) ↦ (ω i.1).y) ⁻¹' E) ∩
          ((fun ω : ℕ → CoupState A ↦ ω (n + 1)) ⁻¹' ((fun s : CoupState A ↦ s.y) ⁻¹' C)) :=
      rfl
    rw [hfib]
    dsimp only [P]
    rw [coupledLaw_def,
      Measure.markovChainLaw_inter_preimage_eval_succ (initCoupMeasure ν ν') η n hB
        (measurable_coupState_y hC)]
    refine lintegral_congr_ae ?_
    exact (ae_restrict_of_ae hae).mono fun ω hω ↦ by
      dsimp only [η, κ]
      rw [coupKernel_apply, ← Measure.map_apply measurable_coupState_y hC]
      exact congrFun (congrArg DFunLike.coe
        (map_coupStepMeasure_y_of_goodState hN hK hpq_all (hω n))) C

end MarginalY

/-! ### Block Joint Marginal Helpers -/

section BlockJointMarginals

variable {A : Type*} [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
  [MeasurableSpace A] [BorelSpace A]

theorem map_blockJointMeasure_fst (N K : ℕ) (g : (ℕ → A) → ℝ) (hg : IsDoeblinFunction g)
    {p : ℕ → ℝ} (hp0 : ∀ ℓ, 0 ≤ p ℓ) (ℓ : ℕ) (x x' : ℕ → A) :
    (blockJointMeasure N K g hg p ℓ x x').map (fun t ↦ t.1) =
      blockExtensionMeasure g hg (stepLen N K ℓ) x := by
  have hcomp : (fun t : (Fin (stepLen N K ℓ) → A) × (Fin (stepLen N K ℓ) → A) × ℤ ↦ t.1) =
      Prod.fst ∘ (fun t ↦ (t.1, t.2.1)) := rfl
  rw [hcomp, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete,
    map_blockJointMeasure_words g hg hp0 ℓ x x']
  exact (isCoupling_maxBlockCoupling g hg (stepLen N K ℓ) x x').fst_eq

theorem map_blockJointMeasure_snd (N K : ℕ) (g : (ℕ → A) → ℝ) (hg : IsDoeblinFunction g)
    {p : ℕ → ℝ} (hp0 : ∀ ℓ, 0 ≤ p ℓ) (ℓ : ℕ) (x x' : ℕ → A) :
    (blockJointMeasure N K g hg p ℓ x x').map (fun t ↦ t.2.1) =
      blockExtensionMeasure g hg (stepLen N K ℓ) x' := by
  have hcomp : (fun t : (Fin (stepLen N K ℓ) → A) × (Fin (stepLen N K ℓ) → A) × ℤ ↦ t.2.1) =
      Prod.snd ∘ (fun t ↦ (t.1, t.2.1)) := rfl
  rw [hcomp, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete,
    map_blockJointMeasure_words g hg hp0 ℓ x x']
  exact (isCoupling_maxBlockCoupling g hg (stepLen N K ℓ) x x').snd_eq

end BlockJointMarginals

end Papers.arxiv_2303_13891
