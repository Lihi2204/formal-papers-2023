module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Iyer, Anup Rao, "XOR Lemmas for
   Communication via Marginal Information", arXiv:2312.03076v2, https://arxiv.org/abs/2312.03076v2.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03076.Defs
import Papers.arxiv_2312_03076.SendFin
import Papers.arxiv_2312_03076.Subroutines
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Correlated Sampling Subroutine (`lem:round-sim`, `defs.tex:158-166`)

Formalizes Lemma `lem:round-sim` (Braverman–Rao / Yu Lemma 43) directly on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2312_03076

open Cslib.Communication Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal

/-! ### Lemma `lem:round-sim` (`defs.tex:158-166`) -/

section RoundSim

private theorem pmf_toOuterMeasure_univ {α : Type*} (p : PMF α) :
    p.toOuterMeasure Set.univ = 1 := by
  rw [PMF.toOuterMeasure_apply]
  simp [PMF.tsum_coe]

/-- **Lemma (`lem:round-sim`, `defs.tex:158-166`)**:
One-round correlated sampling / rejection sampling with hashing (Braverman–Rao / Yu Lemma 43).
Given finite families of distributions `u : A → PMF M` (Alice) and `v : B → PMF M` (Bob) over a
nonempty finite alphabet `M`, threshold parameter `L ≥ 0`, and error parameter `ε ∈ (0, 1/2]`,
there exist public randomness `(R, ρ)`, a message alphabet `Msg` of cardinality at most
`2^(L + log₂(1/ε) + log₂(log₂(1/ε) + 4) + 12)`, Alice's message `sendA : A → R → Msg`, Alice's
output `outA : A → R → M`, and Bob's output `outB : B → R → Msg → Option M` satisfying:
1. `outA a` has exact distribution `u a`;
2. `Pr[outA a = z ∧ outB b ≠ some z] ≤ (ε + max 0 (1 - 2^L * v b z / u a z)) * u a z`;
3. `Pr[outB b ∉ {some (outA a), none}] ≤ ε`. -/
theorem round_sim.{u, v, w} {A : Type u} {B : Type v} {M : Type w}
    [Finite A] [Finite B] [Finite M] [Nonempty M]
    (u : A → PMF M) (v : B → PMF M) {L ε : ℝ} (hL : 0 ≤ L) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∃ (R : Type w) (Msg : Type) (_ : Fintype R) (_ : Fintype Msg) (ρ : PMF R)
      (sendA : A → R → Msg) (outA : A → R → M) (outB : B → R → Msg → Option M),
      (Fintype.card Msg : ℝ) ≤
        (2 : ℝ) ^ (L + Real.logb 2 (1 / ε) + Real.logb 2 (Real.logb 2 (1 / ε) + 4) + 12) ∧
      (∀ a z, (ρ.map (outA a) z).toReal = (u a z).toReal) ∧
      (∀ a b z,
        (ρ.toOuterMeasure { r | outA a r = z ∧ outB b r (sendA a r) ≠ some z }).toReal ≤
          (ε + max 0 (1 - (2 : ℝ) ^ L * (v b z).toReal / (u a z).toReal)) *
            (u a z).toReal) ∧
      (∀ a b,
        (ρ.toOuterMeasure { r |
          outB b r (sendA a r) ≠ some (outA a r) ∧ outB b r (sendA a r) ≠ none }).toReal ≤
            ε) := by
  classical
  have := Fintype.ofFinite A
  have := Fintype.ofFinite B
  have := Fintype.ofFinite M
  have hlog_inv_ge : (1 : ℝ) ≤ Real.logb 2 (1 / ε) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by positivity)]
    rw [Real.rpow_one, le_div_iff₀ hε0]
    linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt_one : Real.log 2 < 1 := by
    have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
    linarith
  -- Trivial case: |M| = 1.
  by_cases hm1 : Fintype.card M = 1
  · let z₀ : M := Classical.arbitrary M
    have huniq : ∀ z : M, z = z₀ := fun z =>
      (Fintype.card_le_one_iff.mp (le_of_eq hm1)) z z₀
    refine ⟨PUnit, Unit, inferInstance, inferInstance, PMF.pure PUnit.unit,
      fun _ _ => (), fun _ _ => z₀, fun _ _ _ => some z₀, ?_, ?_, ?_, ?_⟩
    · simp only [Fintype.card_unit, Nat.cast_one]
      have hexp_nn : 0 ≤ L + Real.logb 2 (1 / ε) + Real.logb 2 (Real.logb 2 (1 / ε) + 4) + 12 := by
        have h1 : 0 ≤ Real.logb 2 (Real.logb 2 (1 / ε) + 4) :=
          Real.logb_nonneg (by norm_num) (by linarith)
        linarith
      exact Real.one_le_rpow (by norm_num) hexp_nn
    · intro a z
      rw [huniq z, PMF.pure_map, PMF.pure_apply_self, ENNReal.toReal_one]
      have hsum := PMF.sum_toReal (u a)
      have hcard : (∑ w : M, (u a w).toReal) = (u a z₀).toReal := by
        rw [Finset.sum_eq_single z₀]
        · intro w _ hw; exact absurd (huniq w) hw
        · intro h; exact absurd (Finset.mem_univ z₀) h
      linarith
    · intro a b z
      have hset : { r : PUnit | z₀ = z ∧ (some z₀ : Option M) ≠ some z } = ∅ := by
        ext r; simp [huniq z]
      rw [hset]
      simp only [PMF.toOuterMeasure_apply, Set.indicator_empty, tsum_zero, ENNReal.toReal_zero]
      have h1 : 0 ≤ ε + max 0 (1 - (2 : ℝ) ^ L * (v b z).toReal / (u a z).toReal) :=
        add_nonneg hε0.le (le_max_left _ _)
      exact mul_nonneg h1 ENNReal.toReal_nonneg
    · intro a b
      have hset : { r : PUnit | (some z₀ : Option M) ≠ some z₀ ∧ (some z₀ : Option M) ≠ none } =
          ∅ := by ext r; simp
      rw [hset]
      simp only [PMF.toOuterMeasure_apply, Set.indicator_empty, tsum_zero, ENNReal.toReal_zero]
      exact hε0.le
  -- General case: |M| ≥ 2.
  have hm_ge2 : 2 ≤ Fintype.card M := by
    have := Fintype.card_pos (α := M); omega
  let mcard : ℕ := Fintype.card M
  have hm_pos : (0 : ℝ) < (mcard : ℝ) := by exact_mod_cast (show 0 < mcard by omega)
  let KT : ℕ := Nat.ceil (Real.log (4 / ε)) + 1
  have hKT_pos : 0 < KT := by positivity
  let T : ℕ := mcard * KT
  have hT_pos : 0 < T := Nat.mul_pos (by omega) hKT_pos
  have hfail_bound : (1 - 1 / (mcard : ℝ)) ^ T ≤ ε / 4 := by
    have hstep : 1 - 1 / (mcard : ℝ) ≤ Real.exp (-1 / (mcard : ℝ)) := by
      have := Real.add_one_le_exp (-1 / (mcard : ℝ))
      have hsub : -1 / (mcard : ℝ) + 1 = 1 - 1 / (mcard : ℝ) := by ring
      linarith
    have hnn : 0 ≤ 1 - 1 / (mcard : ℝ) := by
      have : (1 : ℝ) ≤ (mcard : ℝ) := by exact_mod_cast (show 1 ≤ mcard by omega)
      rw [sub_nonneg, div_le_one hm_pos]
      exact this
    calc
      (1 - 1 / (mcard : ℝ)) ^ T ≤ (Real.exp (-1 / (mcard : ℝ))) ^ T :=
        pow_le_pow_left₀ hnn hstep T
      _ = Real.exp ((T : ℝ) * (-1 / (mcard : ℝ))) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (-(KT : ℝ)) := by
        congr 1
        have hTcast : (T : ℝ) = (mcard : ℝ) * (KT : ℝ) := by push_cast [T]; ring
        rw [hTcast]
        field_simp
      _ ≤ Real.exp (-Real.log (4 / ε)) := by
        apply Real.exp_le_exp.mpr
        have hceil : Real.log (4 / ε) ≤ (Nat.ceil (Real.log (4 / ε)) : ℝ) := Nat.le_ceil _
        have : (KT : ℝ) = (Nat.ceil (Real.log (4 / ε)) : ℝ) + 1 := by push_cast [KT]; ring
        linarith
      _ = ε / 4 := by
        rw [Real.exp_neg, Real.exp_log (by positivity)]
        field_simp
  -- Build exact threshold PMF for all `u a z` and `min 1 (2^L * v b z)`.
  let Su : Finset ℝ := (Finset.univ ×ˢ Finset.univ).image (fun p : A × M => (u p.1 p.2).toReal)
  let Sv : Finset ℝ := (Finset.univ ×ˢ Finset.univ).image
    (fun p : B × M => min 1 ((2 : ℝ) ^ L * (v p.1 p.2).toReal))
  let Sthr : Finset ℝ := Su ∪ Sv
  have hSthr : ∀ t ∈ Sthr, 0 ≤ t ∧ t ≤ 1 := by
    intro t ht
    rcases Finset.mem_union.mp ht with ht | ht
    · obtain ⟨⟨a, z⟩, _, rfl⟩ := Finset.mem_image.mp ht
      exact ⟨ENNReal.toReal_nonneg, ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one (u a) z)⟩
    · obtain ⟨⟨b, z⟩, _, rfl⟩ := Finset.mem_image.mp ht
      exact ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩
  obtain ⟨N, θ, val, hval_pos, hval_eq⟩ := exists_thresholdPMF Sthr hSthr
  have hval_u : ∀ a z, (θ.toOuterMeasure { k | val k ≤ (u a z).toReal }).toReal = (u a z).toReal :=
    fun a z => hval_eq _ (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨(a, z), Finset.mem_univ _, rfl⟩))
  have hval_v : ∀ b z,
      (θ.toOuterMeasure { k | val k ≤ (2 : ℝ) ^ L * (v b z).toReal }).toReal =
        min 1 ((2 : ℝ) ^ L * (v b z).toReal) := by
    intro b z
    have heq : { k : Fin N | val k ≤ (2 : ℝ) ^ L * (v b z).toReal } =
        { k : Fin N | val k ≤ min 1 ((2 : ℝ) ^ L * (v b z).toReal) } := by
      ext k; simp only [Set.mem_ofPred_eq, le_min_iff, (hval_pos k).2, true_and]
    rw [heq]
    exact hval_eq _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(b, z), Finset.mem_univ _, rfl⟩))
  -- Build exact backup sampler for `u`.
  obtain ⟨Nbk, θbk, backup, hbackup⟩ := exists_family_samplePMF u
  -- Choose hash range `H`.
  let H : ℕ := Nat.ceil (4 * (KT : ℝ) * (2 : ℝ) ^ L / ε) + 1
  have hH_pos : 0 < H := by positivity
  have : NeZero H := ⟨Nat.ne_of_gt hH_pos⟩
  have hH_ge : 4 * (KT : ℝ) * (2 : ℝ) ^ L / ε ≤ (H : ℝ) := by
    have : 4 * (KT : ℝ) * (2 : ℝ) ^ L / ε ≤ (Nat.ceil (4 * (KT : ℝ) * (2 : ℝ) ^ L / ε) : ℝ) :=
      Nat.le_ceil _
    have hcast : (H : ℝ) = (Nat.ceil (4 * (KT : ℝ) * (2 : ℝ) ^ L / ε) : ℝ) + 1 := by
      push_cast [H]; ring
    linarith
  -- Public randomness space and PMF.
  let R := (Fin T → M × Fin N) × Fin Nbk × (Fin T → Fin H)
  let μ0 : PMF (M × Fin N) := pmfProd (PMF.uniformOfFintype M) θ
  let ρ₁ : PMF (Fin T → M × Fin N) := PMF.pi (fun _ : Fin T => μ0)
  let ρ₃ : PMF (Fin T → Fin H) := PMF.pi (fun _ : Fin T => PMF.uniformOfFintype (Fin H))
  let ρ : PMF R := pmfProd ρ₁ (pmfProd θbk ρ₃)
  -- Alice's hit finder: first `k : Fin T` with `val (x k).2 ≤ (u a (x k).1).toReal`.
  let hitsA : A → (Fin T → M × Fin N) → Finset (Fin T) :=
    fun a x => Finset.univ.filter fun k => val (x k).2 ≤ (u a (x k).1).toReal
  let firstHit : A → (Fin T → M × Fin N) → Option (Fin T) :=
    fun a x => if h : (hitsA a x).Nonempty then some ((hitsA a x).min' h) else none
  let sendA : A → R → Option (Fin H) :=
    fun a r => (firstHit a r.1).map (fun k => r.2.2 k)
  let outA : A → R → M :=
    fun a r => match firstHit a r.1 with
      | some k => (r.1 k).1
      | none => backup a r.2.1
  let candB : B → (Fin T → M × Fin N) → (Fin T → Fin H) → Fin H → Finset (Fin T) :=
    fun b x h c => Finset.univ.filter fun k =>
      val (x k).2 ≤ (2 : ℝ) ^ L * (v b (x k).1).toReal ∧ h k = c
  let outB : B → R → Option (Fin H) → Option M :=
    fun b r msg => match msg with
      | none => none
      | some c =>
        let S := candB b r.1 r.2.2 c
        if h1 : S.card = 1 then
          some (r.1 (S.min' (Finset.card_pos.mp (by omega)))).1
        else none
  -- Helper: single-coordinate probabilities under `μ0`.
  have hμ0_hit_z : ∀ a z,
      (μ0.toOuterMeasure { w : M × Fin N | w.1 = z ∧ val w.2 ≤ (u a z).toReal }).toReal =
        (u a z).toReal / (mcard : ℝ) := by
    intro a z
    have hset : { w : M × Fin N | w.1 = z ∧ val w.2 ≤ (u a z).toReal } =
        ({z} : Set M) ×ˢ { t : Fin N | val t ≤ (u a z).toReal } := by
      ext ⟨w1, w2⟩; simp
    rw [hset, prod_toOuterMeasure_setProd, hval_u a z]
    have hsing : ((PMF.uniformOfFintype M).toOuterMeasure {z}).toReal = 1 / (mcard : ℝ) := by
      rw [PMF.toOuterMeasure_apply_toReal]
      rw [Finset.sum_eq_single z]
      · simp [PMF.uniformOfFintype_apply, mcard]
      · intro w _ hw; simp [hw]
      · intro h; exact absurd (Finset.mem_univ z) h
    rw [hsing]; ring
  have hμ0_hit : ∀ a,
      (μ0.toOuterMeasure { w : M × Fin N | val w.2 ≤ (u a w.1).toReal }).toReal =
        1 / (mcard : ℝ) := by
    intro a
    rw [PMF.toOuterMeasure_apply_toReal]
    have hsplit : (∑ w : M × Fin N,
        if w ∈ { w : M × Fin N | val w.2 ≤ (u a w.1).toReal } then (μ0 w).toReal else 0) =
        ∑ z : M, (μ0.toOuterMeasure { w : M × Fin N | w.1 = z ∧
          val w.2 ≤ (u a z).toReal }).toReal := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [PMF.toOuterMeasure_apply_toReal, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single z]
      · refine Finset.sum_congr rfl fun t _ => ?_; simp
      · intro w _ hw; refine Finset.sum_eq_zero fun t _ => ?_; simp [hw]
      · intro h; exact absurd (Finset.mem_univ z) h
    rw [hsplit]
    simp_rw [hμ0_hit_z a, ← Finset.sum_div, PMF.sum_toReal]
  have hμ0_miss : ∀ a,
      (μ0.toOuterMeasure { w : M × Fin N | ¬(val w.2 ≤ (u a w.1).toReal) }).toReal =
        1 - 1 / (mcard : ℝ) := by
    intro a
    have hcomp : (μ0.toOuterMeasure { w | val w.2 ≤ (u a w.1).toReal }).toReal +
        (μ0.toOuterMeasure { w | ¬(val w.2 ≤ (u a w.1).toReal) }).toReal = 1 := by
      rw [PMF.toOuterMeasure_apply_toReal, PMF.toOuterMeasure_apply_toReal,
        ← Finset.sum_add_distrib]
      refine (Finset.sum_congr rfl fun w _ => ?_).trans (PMF.sum_toReal μ0)
      by_cases h : val w.2 ≤ (u a w.1).toReal <;> simp [h]
    linarith [hμ0_hit a]
  have hμ0_v : ∀ b,
      (μ0.toOuterMeasure { w : M × Fin N | val w.2 ≤ (2 : ℝ) ^ L * (v b w.1).toReal }).toReal ≤
        (2 : ℝ) ^ L / (mcard : ℝ) := by
    intro b
    rw [PMF.toOuterMeasure_apply_toReal, Fintype.sum_prod_type]
    have hterm : ∀ z : M, (∑ t : Fin N,
        if (z, t) ∈ { w : M × Fin N | val w.2 ≤ (2 : ℝ) ^ L * (v b w.1).toReal }
        then (μ0 (z, t)).toReal else 0) ≤ (2 : ℝ) ^ L * (v b z).toReal / (mcard : ℝ) := by
      intro z
      have h1 : (∑ t : Fin N,
          if (z, t) ∈ { w : M × Fin N | val w.2 ≤ (2 : ℝ) ^ L * (v b w.1).toReal }
          then (μ0 (z, t)).toReal else 0) =
          (1 / (mcard : ℝ)) *
            (θ.toOuterMeasure { t : Fin N | val t ≤ (2 : ℝ) ^ L * (v b z).toReal }).toReal := by
        rw [PMF.toOuterMeasure_apply_toReal, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        simp only [Set.mem_ofPred_eq, μ0, pmfProd_apply, ENNReal.toReal_mul,
          PMF.uniformOfFintype_apply, mcard]
        by_cases ht : val t ≤ (2 : ℝ) ^ L * (v b z).toReal <;> simp [ht]
      rw [h1, hval_v b z]
      have hmin : min 1 ((2 : ℝ) ^ L * (v b z).toReal) ≤ (2 : ℝ) ^ L * (v b z).toReal :=
        min_le_right _ _
      calc
        1 / (mcard : ℝ) * min 1 ((2 : ℝ) ^ L * (v b z).toReal) ≤
            1 / (mcard : ℝ) * ((2 : ℝ) ^ L * (v b z).toReal) :=
          mul_le_mul_of_nonneg_left hmin (by positivity)
        _ = (2 : ℝ) ^ L * (v b z).toReal / (mcard : ℝ) := by ring
    calc
      (∑ z : M, ∑ t : Fin N,
          if (z, t) ∈ { w : M × Fin N | val w.2 ≤ (2 : ℝ) ^ L * (v b w.1).toReal }
          then (μ0 (z, t)).toReal else 0) ≤
          ∑ z : M, (2 : ℝ) ^ L * (v b z).toReal / (mcard : ℝ) :=
        Finset.sum_le_sum fun z _ => hterm z
      _ = (2 : ℝ) ^ L * (∑ z : M, (v b z).toReal) / (mcard : ℝ) := by
        rw [← Finset.sum_div, ← Finset.mul_sum]
      _ = (2 : ℝ) ^ L / (mcard : ℝ) := by rw [PMF.sum_toReal, mul_one]
  -- Exact probabilities of `firstHit a x = some k` and `firstHit a x = none`.
  have hfirstHit_none : ∀ a,
      (ρ₁.toOuterMeasure { x | firstHit a x = none }).toReal = (1 - 1 / (mcard : ℝ)) ^ T := by
    intro a
    have hset : { x : Fin T → M × Fin N | firstHit a x = none } =
        { x | ∀ k : Fin T, x k ∈ { w : M × Fin N | ¬(val w.2 ≤ (u a w.1).toReal) } } := by
      ext x
      simp only [Set.mem_ofPred_eq, firstHit]
      by_cases h : (hitsA a x).Nonempty
      · simp only [h, ↓reduceDIte, reduceCtorEq, false_iff, not_forall, not_not]
        obtain ⟨k, hk⟩ := h
        exact ⟨k, by simpa [hitsA] using hk⟩
      · simp only [h, ↓reduceDIte, true_iff]
        intro k hk
        exact h ⟨k, by simpa [hitsA] using hk⟩
    rw [hset, pi_toOuterMeasure_pi]
    simp only [hμ0_miss a, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hfirstHit_some_z : ∀ a (k : Fin T) (z : M),
      (ρ₁.toOuterMeasure { x | firstHit a x = some k ∧ (x k).1 = z }).toReal =
        (1 - 1 / (mcard : ℝ)) ^ k.val * (1 / (mcard : ℝ)) * (u a z).toReal := by
    intro a k z
    have hset : { x : Fin T → M × Fin N | firstHit a x = some k ∧ (x k).1 = z } =
        { x | ∀ j : Fin T, x j ∈
          if j.val < k.val then { w : M × Fin N | ¬(val w.2 ≤ (u a w.1).toReal) }
          else if j = k then { w : M × Fin N | w.1 = z ∧ val w.2 ≤ (u a z).toReal }
          else Set.univ } := by
      ext x
      simp only [Set.mem_ofPred_eq, firstHit]
      constructor
      · rintro ⟨hfh, hxk⟩ j
        split_ifs at hfh with hne
        · have hmin : (hitsA a x).min' hne = k := Option.some.inj hfh
          split_ifs with hlt heq
          · intro hhit
            have hle : k ≤ j := hmin ▸ Finset.min'_le _ _ (by simpa [hitsA] using hhit)
            have : k.val ≤ j.val := hle
            omega
          · rw [heq]
            have hk_mem : k ∈ hitsA a x := hmin ▸ Finset.min'_mem _ hne
            exact ⟨hxk, by rw [← hxk]; exact (Finset.mem_filter.mp hk_mem).2⟩
          · trivial
      · intro hall
        have hk_mem : k ∈ hitsA a x := by
          have hk' := hall k
          simp only [lt_irrefl, ↓reduceIte, Set.mem_ofPred_eq] at hk'
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hk'.1]; exact hk'.2⟩
        have hne : (hitsA a x).Nonempty := ⟨k, hk_mem⟩
        refine ⟨?_, ?_⟩
        · simp only [hne, ↓reduceDIte, Option.some.injEq]
          apply le_antisymm (Finset.min'_le _ _ hk_mem)
          apply Finset.le_min'
          intro j hj
          by_contra hlt
          have hlt' : j.val < k.val := by exact_mod_cast (not_le.mp hlt)
          have hj' := hall j
          simp only [hlt', ↓reduceIte, Set.mem_ofPred_eq] at hj'
          exact hj' (Finset.mem_filter.mp hj).2
        · have hk' := hall k
          simp only [lt_irrefl, ↓reduceIte, Set.mem_ofPred_eq] at hk'
          exact hk'.1
    rw [hset, pi_toOuterMeasure_pi]
    have hsplit_prod :
        (∏ j : Fin T, (μ0.toOuterMeasure
          (if j.val < k.val then { w : M × Fin N | ¬(val w.2 ≤ (u a w.1).toReal) }
           else if j = k then { w : M × Fin N | w.1 = z ∧ val w.2 ≤ (u a z).toReal }
           else Set.univ)).toReal) =
        (∏ j ∈ Finset.univ.filter (fun j : Fin T => j.val < k.val), (1 - 1 / (mcard : ℝ))) *
        ((u a z).toReal / (mcard : ℝ)) := by
      have hk_not : k ∉ Finset.univ.filter (fun j : Fin T => j.val < k.val) := by simp
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin T => j.val < k.val)]
      congr 1
      · refine Finset.prod_congr rfl fun j hj => ?_
        have hlt : j.val < k.val := (Finset.mem_filter.mp hj).2
        simp only [hlt, ↓reduceIte, hμ0_miss a]
      · rw [Finset.prod_eq_single k]
        · simp only [lt_irrefl, ↓reduceIte, hμ0_hit_z a z]
        · intro j hj hjk
          have hnlt : ¬(j.val < k.val) := (Finset.mem_filter.mp hj).2
          simp only [hnlt, hjk, ↓reduceIte, pmf_toOuterMeasure_univ, ENNReal.toReal_one]
        · intro hk_abs
          exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ k, lt_irrefl k.val⟩) hk_abs
    rw [hsplit_prod]
    have hcard_lt : (Finset.univ.filter (fun j : Fin T => j.val < k.val)).card = k.val := by
      have : (Finset.univ.filter (fun j : Fin T => j.val < k.val)).card =
          (Finset.range k.val).card := by
        refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
        · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
        · intro j₁ _ j₂ _ h; exact Fin.ext h
        · intro n hn
          have hlt := Finset.mem_range.mp hn
          exact ⟨⟨n, lt_trans hlt k.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
      simpa using this
    rw [Finset.prod_const, hcard_lt]
    ring
  have hfirstHit_some : ∀ a (k : Fin T),
      (ρ₁.toOuterMeasure { x | firstHit a x = some k }).toReal =
        (1 - 1 / (mcard : ℝ)) ^ k.val * (1 / (mcard : ℝ)) := by
    intro a k
    have hsplit : (ρ₁.toOuterMeasure { x | firstHit a x = some k }).toReal =
        ∑ z : M, (ρ₁.toOuterMeasure { x | firstHit a x = some k ∧ (x k).1 = z }).toReal := by
      simp_rw [PMF.toOuterMeasure_apply_toReal]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h : firstHit a x = some k
      · rw [Finset.sum_eq_single (x k).1]
        · simp [h]
        · intro z _ hz; simp [hz.symm]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      · simp [h]
    rw [hsplit]
    simp_rw [hfirstHit_some_z a k, ← Finset.mul_sum, PMF.sum_toReal, mul_one]
  -- Hash collision probability under `ρ₃`: for `k' ≠ k`, `Pr[h k' = h k] = 1 / H`.
  have hhash_coll : ∀ (k k' : Fin T), k' ≠ k →
      (ρ₃.toOuterMeasure { h : Fin T → Fin H | h k' = h k }).toReal = 1 / (H : ℝ) := by
    intro k k' hne
    have hsplit : (ρ₃.toOuterMeasure { h | h k' = h k }).toReal =
        ∑ c : Fin H, (ρ₃.toOuterMeasure { h | h k = c ∧ h k' = c }).toReal := by
      simp_rw [PMF.toOuterMeasure_apply_toReal]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h _ => ?_
      by_cases heq : h k' = h k
      · rw [Finset.sum_eq_single (h k)]
        · simp [heq]
        · intro c _ hc; simp [hc.symm]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      · simp only [Set.mem_ofPred_eq, heq, ↓reduceIte]
        exact (Finset.sum_eq_zero fun c _ => by
          have : ¬(h k = c ∧ h k' = c) := fun ⟨h1, h2⟩ => heq (h2.trans h1.symm)
          simp [this]).symm
    rw [hsplit]
    have hpair : ∀ c : Fin H,
        (ρ₃.toOuterMeasure { h | h k = c ∧ h k' = c }).toReal = 1 / (H : ℝ) ^ 2 := by
      intro c
      have hset : { h : Fin T → Fin H | h k = c ∧ h k' = c } =
          { h | ∀ j : Fin T, h j ∈ if j = k ∨ j = k' then ({c} : Set (Fin H)) else Set.univ } := by
        ext h; simp only [Set.mem_ofPred_eq]
        constructor
        · rintro ⟨h1, h2⟩ j; split_ifs with hj
          · rcases hj with rfl | rfl <;> simp [h1, h2]
          · trivial
        · intro hall
          exact ⟨by simpa using hall k, by simpa using hall k'⟩
      rw [hset, pi_toOuterMeasure_pi]
      have hsing : ((PMF.uniformOfFintype (Fin H)).toOuterMeasure ({c} : Set (Fin H))).toReal =
          1 / (H : ℝ) := by
        rw [PMF.toOuterMeasure_apply_toReal, Finset.sum_eq_single c]
        · simp [PMF.uniformOfFintype_apply]
        · intro d _ hd; simp [hd]
        · intro h; exact absurd (Finset.mem_univ c) h
      have hprod : (∏ j : Fin T, ((PMF.uniformOfFintype (Fin H)).toOuterMeasure
          (if j = k ∨ j = k' then ({c} : Set (Fin H)) else Set.univ)).toReal) =
          (1 / (H : ℝ)) * (1 / (H : ℝ)) := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin T => j = k ∨ j = k')]
        have hf1 : (Finset.univ.filter fun j : Fin T => j = k ∨ j = k') = {k, k'} := by
          ext j; simp
        have hrest : (∏ j ∈ Finset.univ.filter (fun j : Fin T => ¬(j = k ∨ j = k')),
            ((PMF.uniformOfFintype (Fin H)).toOuterMeasure
              (if j = k ∨ j = k' then ({c} : Set (Fin H)) else Set.univ)).toReal) = 1 :=
          Finset.prod_eq_one fun j hj => by
            have hnot := (Finset.mem_filter.mp hj).2
            simp only [hnot, ↓reduceIte, pmf_toOuterMeasure_univ, ENNReal.toReal_one]
        rw [hrest, mul_one, hf1, Finset.prod_pair hne.symm]
        simp only [true_or, or_true, ↓reduceIte, hsing]
      rw [hprod]; ring
    simp_rw [hpair, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hHne : (H : ℝ) ≠ 0 := by positivity
    field_simp
  -- Collision event bound for fixed `(a, b, k, k' ≠ k, z)`.
  have hcoll_bound : ∀ a b (k k' : Fin T) (z : M), k' ≠ k →
      (ρ₁.toOuterMeasure { x | firstHit a x = some k ∧ (x k).1 = z ∧
        val (x k').2 ≤ (2 : ℝ) ^ L * (v b (x k').1).toReal }).toReal ≤
        2 * (1 - 1 / (mcard : ℝ)) ^ k.val * (1 / (mcard : ℝ)) * (u a z).toReal *
          ((2 : ℝ) ^ L / (mcard : ℝ)) := by
    intro a b k k' z hne
    by_cases hlt : k'.val < k.val
    · -- Case `k' < k`: replace coordinate `k'` in the product by the intersection event.
      have hsub : { x : Fin T → M × Fin N | firstHit a x = some k ∧ (x k).1 = z ∧
          val (x k').2 ≤ (2 : ℝ) ^ L * (v b (x k').1).toReal } ⊆
          { x | ∀ j : Fin T, x j ∈
            if j = k' then { w : M × Fin N | val w.2 ≤ (2 : ℝ) ^ L * (v b w.1).toReal }
            else if j.val < k.val then { w : M × Fin N | ¬(val w.2 ≤ (u a w.1).toReal) }
            else if j = k then { w : M × Fin N | w.1 = z ∧ val w.2 ≤ (u a z).toReal }
            else Set.univ } := by
        intro x ⟨hfh, hxk, hvk'⟩ j
        simp only [firstHit] at hfh ⊢
        split_ifs at hfh with hne_hit
        · have hmin : (hitsA a x).min' hne_hit = k := Option.some.inj hfh
          split_ifs with hj1 hj2 hj3
          · subst hj1; exact hvk'
          · intro hhit
            have hle : k ≤ j := hmin ▸ Finset.min'_le _ _ (by simpa [hitsA] using hhit)
            have : k.val ≤ j.val := hle
            omega
          · rw [hj3]
            have hk_mem : k ∈ hitsA a x := hmin ▸ Finset.min'_mem _ hne_hit
            exact ⟨hxk, by rw [← hxk]; exact (Finset.mem_filter.mp hk_mem).2⟩
          · trivial
      have hmono := ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
        (ρ₁.toOuterMeasure.mono hsub)
      rw [pi_toOuterMeasure_pi] at hmono
      refine hmono.trans ?_
      -- Evaluate the product: `k'` gives `≤ 2^L / mcard`, `k` gives `u a z / mcard`,
      -- and the `k - 1` other indices `< k` give `(1 - 1/mcard)^(k - 1) ≤ 2 * (1 - 1/mcard)^k`.
      let Slt := (Finset.univ.filter fun j : Fin T => j.val < k.val).erase k'
      have hprod_eq :
          (∏ j : Fin T, (μ0.toOuterMeasure
            (if j = k' then { w : M × Fin N | val w.2 ≤ (2 : ℝ) ^ L * (v b w.1).toReal }
             else if j.val < k.val then { w : M × Fin N | ¬(val w.2 ≤ (u a w.1).toReal) }
             else if j = k then { w : M × Fin N | w.1 = z ∧ val w.2 ≤ (u a z).toReal }
             else Set.univ)).toReal) =
          (μ0.toOuterMeasure { w : M × Fin N | val w.2 ≤ (2 : ℝ) ^ L * (v b w.1).toReal }).toReal *
          ((u a z).toReal / (mcard : ℝ)) *
          (1 - 1 / (mcard : ℝ)) ^ (k.val - 1) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k')]
        rw [← Finset.mul_prod_erase (Finset.univ.erase k') _
          (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ k⟩)]
        have hk'_term : (μ0.toOuterMeasure
            (if k' = k' then { w : M × Fin N | val w.2 ≤ (2 : ℝ) ^ L * (v b w.1).toReal }
             else if k'.val < k.val then { w : M × Fin N | ¬(val w.2 ≤ (u a w.1).toReal) }
             else if k' = k then { w : M × Fin N | w.1 = z ∧ val w.2 ≤ (u a z).toReal }
             else Set.univ)).toReal =
            (μ0.toOuterMeasure { w : M × Fin N | val w.2 ≤
              (2 : ℝ) ^ L * (v b w.1).toReal }).toReal := by
          simp
        have hk_term : (μ0.toOuterMeasure
            (if k = k' then { w : M × Fin N | val w.2 ≤ (2 : ℝ) ^ L * (v b w.1).toReal }
             else if k.val < k.val then { w : M × Fin N | ¬(val w.2 ≤ (u a w.1).toReal) }
             else if k = k then { w : M × Fin N | w.1 = z ∧ val w.2 ≤ (u a z).toReal }
             else Set.univ)).toReal = (u a z).toReal / (mcard : ℝ) := by
          simp only [hne.symm, lt_irrefl, ↓reduceIte, hμ0_hit_z a z]
        rw [hk'_term, hk_term, ← mul_assoc]
        congr 1
        have hrem : (∏ j ∈ (Finset.univ.erase k').erase k, (μ0.toOuterMeasure
            (if j = k' then { w : M × Fin N | val w.2 ≤ (2 : ℝ) ^ L * (v b w.1).toReal }
             else if j.val < k.val then { w : M × Fin N | ¬(val w.2 ≤ (u a w.1).toReal) }
             else if j = k then { w : M × Fin N | w.1 = z ∧ val w.2 ≤ (u a z).toReal }
             else Set.univ)).toReal) =
            (∏ j ∈ Slt, (1 - 1 / (mcard : ℝ))) := by
          rw [← Finset.prod_filter_mul_prod_filter_not ((Finset.univ.erase k').erase k)
            (fun j : Fin T => j.val < k.val)]
          have hfilt_eq : (((Finset.univ.erase k').erase k).filter fun j : Fin T => j.val < k.val) =
              Slt := by
            ext j; simp only [Slt, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
              true_and]
            constructor
            · rintro ⟨⟨_, hjk'⟩, hltj⟩; exact ⟨hjk', hltj⟩
            · rintro ⟨hjk', hltj⟩; exact ⟨⟨fun h => by subst h; omega, hjk'⟩, hltj⟩
          have hrest : (∏ j ∈ (((Finset.univ.erase k').erase k).filter
              fun j : Fin T => ¬(j.val < k.val)), (μ0.toOuterMeasure
                (if j = k' then { w : M × Fin N | val w.2 ≤ (2 : ℝ) ^ L * (v b w.1).toReal }
                 else if j.val < k.val then { w : M × Fin N | ¬(val w.2 ≤ (u a w.1).toReal) }
                 else if j = k then { w : M × Fin N | w.1 = z ∧ val w.2 ≤ (u a z).toReal }
                 else Set.univ)).toReal) = 1 :=
            Finset.prod_eq_one fun j hj => by
              simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hj
              simp only [hj.1.1, hj.1.2, hj.2, ↓reduceIte, pmf_toOuterMeasure_univ,
                ENNReal.toReal_one]
          rw [hrest, mul_one, hfilt_eq]
          refine Finset.prod_congr rfl fun j hj => ?_
          simp only [Slt, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          simp only [hj.1, hj.2, ↓reduceIte, hμ0_miss a]
        rw [hrem, Finset.prod_const]
        have hSlt_card : Slt.card = k.val - 1 := by
          have hk'_mem : k' ∈ Finset.univ.filter (fun j : Fin T => j.val < k.val) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
          rw [Finset.card_erase_of_mem hk'_mem]
          have hcard_lt : (Finset.univ.filter (fun j : Fin T => j.val < k.val)).card = k.val := by
            have : (Finset.univ.filter (fun j : Fin T => j.val < k.val)).card =
                (Finset.range k.val).card := by
              refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
              · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
              · intro j₁ _ j₂ _ h; exact Fin.ext h
              · intro n hn
                have hlt' := Finset.mem_range.mp hn
                exact ⟨⟨n, lt_trans hlt' k.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt'⟩,
                  rfl⟩
            simpa using this
          rw [hcard_lt]
        rw [hSlt_card]
      rw [hprod_eq]
      have hhalf : (1 / 2 : ℝ) ≤ 1 - 1 / (mcard : ℝ) := by
        have h2 : (2 : ℝ) ≤ (mcard : ℝ) := by exact_mod_cast hm_ge2
        have : 1 / (mcard : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
        linarith
      have hpow_le : (1 - 1 / (mcard : ℝ)) ^ (k.val - 1) ≤ 2 * (1 - 1 / (mcard : ℝ)) ^ k.val := by
        have hpow_eq : (1 - 1 / (mcard : ℝ)) ^ k.val =
            (1 - 1 / (mcard : ℝ)) ^ (k.val - 1) * (1 - 1 / (mcard : ℝ)) := by
          conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ k.val by omega), pow_succ]
        rw [hpow_eq]
        have hnn : 0 ≤ (1 - 1 / (mcard : ℝ)) ^ (k.val - 1) := pow_nonneg (by linarith) _
        nlinarith
      have h1 : (μ0.toOuterMeasure { w | val w.2 ≤ (2 : ℝ) ^ L * (v b w.1).toReal }).toReal ≤
          (2 : ℝ) ^ L / (mcard : ℝ) := hμ0_v b
      have hnn1 : 0 ≤ (u a z).toReal / (mcard : ℝ) := by positivity
      have hnn2 : 0 ≤ (1 - 1 / (mcard : ℝ)) ^ (k.val - 1) := pow_nonneg (by linarith) _
      have hnn3 : 0 ≤ (2 : ℝ) ^ L / (mcard : ℝ) := by positivity
      calc
        (μ0.toOuterMeasure { w | val w.2 ≤ (2 : ℝ) ^ L * (v b w.1).toReal }).toReal *
            ((u a z).toReal / (mcard : ℝ)) * (1 - 1 / (mcard : ℝ)) ^ (k.val - 1) ≤
            ((2 : ℝ) ^ L / (mcard : ℝ)) * ((u a z).toReal / (mcard : ℝ)) *
              (2 * (1 - 1 / (mcard : ℝ)) ^ k.val) := by
          have ha1 := mul_le_mul_of_nonneg_right h1 hnn1
          have ha2 := mul_le_mul h1 hpow_le hnn2 hnn3
          calc
            (μ0.toOuterMeasure { w | val w.2 ≤ (2 : ℝ) ^ L * (v b w.1).toReal }).toReal *
                ((u a z).toReal / (mcard : ℝ)) * (1 - 1 / (mcard : ℝ)) ^ (k.val - 1) =
                ((μ0.toOuterMeasure { w | val w.2 ≤ (2 : ℝ) ^ L * (v b w.1).toReal }).toReal *
                  (1 - 1 / (mcard : ℝ)) ^ (k.val - 1)) * ((u a z).toReal / (mcard : ℝ)) := by ring
            _ ≤ (((2 : ℝ) ^ L / (mcard : ℝ)) * (2 * (1 - 1 / (mcard : ℝ)) ^ k.val)) *
                ((u a z).toReal / (mcard : ℝ)) := mul_le_mul_of_nonneg_right ha2 hnn1
            _ = ((2 : ℝ) ^ L / (mcard : ℝ)) * ((u a z).toReal / (mcard : ℝ)) *
                (2 * (1 - 1 / (mcard : ℝ)) ^ k.val) := by ring
        _ = 2 * (1 - 1 / (mcard : ℝ)) ^ k.val * (1 / (mcard : ℝ)) * (u a z).toReal *
            ((2 : ℝ) ^ L / (mcard : ℝ)) := by ring
    · -- Case `k' > k`: coordinates `k'` and `{j ≤ k}` are disjoint!
      have hgt : k.val < k'.val := by
        have : k'.val ≠ k.val := fun h => hne (Fin.ext h)
        omega
      have hsub : { x : Fin T → M × Fin N | firstHit a x = some k ∧ (x k).1 = z ∧
          val (x k').2 ≤ (2 : ℝ) ^ L * (v b (x k').1).toReal } ⊆
          { x | ∀ j : Fin T, x j ∈
            if j.val < k.val then { w : M × Fin N | ¬(val w.2 ≤ (u a w.1).toReal) }
            else if j = k then { w : M × Fin N | w.1 = z ∧ val w.2 ≤ (u a z).toReal }
            else if j = k' then { w : M × Fin N | val w.2 ≤ (2 : ℝ) ^ L * (v b w.1).toReal }
            else Set.univ } := by
        intro x ⟨hfh, hxk, hvk'⟩ j
        simp only [firstHit] at hfh ⊢
        split_ifs at hfh with hne_hit
        · have hmin : (hitsA a x).min' hne_hit = k := Option.some.inj hfh
          split_ifs with hj1 hj2 hj3
          · intro hhit
            have hle : k ≤ j := hmin ▸ Finset.min'_le _ _ (by simpa [hitsA] using hhit)
            have : k.val ≤ j.val := hle
            omega
          · rw [hj2]
            have hk_mem : k ∈ hitsA a x := hmin ▸ Finset.min'_mem _ hne_hit
            exact ⟨hxk, by rw [← hxk]; exact (Finset.mem_filter.mp hk_mem).2⟩
          · rw [hj3]; exact hvk'
          · trivial
      have hmono := ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
        (ρ₁.toOuterMeasure.mono hsub)
      rw [pi_toOuterMeasure_pi] at hmono
      refine hmono.trans ?_
      have hprod_eq :
          (∏ j : Fin T, (μ0.toOuterMeasure
            (if j.val < k.val then { w : M × Fin N | ¬(val w.2 ≤ (u a w.1).toReal) }
             else if j = k then { w : M × Fin N | w.1 = z ∧ val w.2 ≤ (u a z).toReal }
             else if j = k' then { w : M × Fin N | val w.2 ≤ (2 : ℝ) ^ L * (v b w.1).toReal }
             else Set.univ)).toReal) =
          (1 - 1 / (mcard : ℝ)) ^ k.val * ((u a z).toReal / (mcard : ℝ)) *
            (μ0.toOuterMeasure { w | val w.2 ≤ (2 : ℝ) ^ L * (v b w.1).toReal }).toReal := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k')]
        rw [← Finset.mul_prod_erase (Finset.univ.erase k') _
          (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ k⟩)]
        have hk'_term : (μ0.toOuterMeasure
            (if k'.val < k.val then { w : M × Fin N | ¬(val w.2 ≤ (u a w.1).toReal) }
             else if k' = k then { w : M × Fin N | w.1 = z ∧ val w.2 ≤ (u a z).toReal }
             else if k' = k' then { w : M × Fin N | val w.2 ≤ (2 : ℝ) ^ L * (v b w.1).toReal }
             else Set.univ)).toReal =
            (μ0.toOuterMeasure { w | val w.2 ≤ (2 : ℝ) ^ L * (v b w.1).toReal }).toReal := by
          simp [hlt, hne]
        have hk_term : (μ0.toOuterMeasure
            (if k.val < k.val then { w : M × Fin N | ¬(val w.2 ≤ (u a w.1).toReal) }
             else if k = k then { w : M × Fin N | w.1 = z ∧ val w.2 ≤ (u a z).toReal }
             else if k = k' then { w : M × Fin N | val w.2 ≤ (2 : ℝ) ^ L * (v b w.1).toReal }
             else Set.univ)).toReal = (u a z).toReal / (mcard : ℝ) := by
          simp only [lt_irrefl, ↓reduceIte, hμ0_hit_z a z]
        rw [hk'_term, hk_term]
        have hrem : (∏ j ∈ (Finset.univ.erase k').erase k, (μ0.toOuterMeasure
            (if j.val < k.val then { w : M × Fin N | ¬(val w.2 ≤ (u a w.1).toReal) }
             else if j = k then { w : M × Fin N | w.1 = z ∧ val w.2 ≤ (u a z).toReal }
             else if j = k' then { w : M × Fin N | val w.2 ≤ (2 : ℝ) ^ L * (v b w.1).toReal }
             else Set.univ)).toReal) = (1 - 1 / (mcard : ℝ)) ^ k.val := by
          rw [← Finset.prod_filter_mul_prod_filter_not ((Finset.univ.erase k').erase k)
            (fun j : Fin T => j.val < k.val)]
          have hfilt_eq : (((Finset.univ.erase k').erase k).filter fun j : Fin T => j.val < k.val) =
              Finset.univ.filter fun j : Fin T => j.val < k.val := by
            ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
              true_and]
            constructor
            · exact fun h => h.2
            · intro hltj
              exact ⟨⟨fun h => by subst h; omega, fun h => by subst h; omega⟩, hltj⟩
          have hrest : (∏ j ∈ (((Finset.univ.erase k').erase k).filter
              fun j : Fin T => ¬(j.val < k.val)), (μ0.toOuterMeasure
                (if j.val < k.val then { w : M × Fin N | ¬(val w.2 ≤ (u a w.1).toReal) }
                 else if j = k then { w : M × Fin N | w.1 = z ∧ val w.2 ≤ (u a z).toReal }
                 else if j = k' then { w : M × Fin N | val w.2 ≤ (2 : ℝ) ^ L * (v b w.1).toReal }
                 else Set.univ)).toReal) = 1 :=
            Finset.prod_eq_one fun j hj => by
              simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hj
              simp only [hj.1.1, hj.1.2, hj.2, ↓reduceIte, pmf_toOuterMeasure_univ,
                ENNReal.toReal_one]
          rw [hrest, mul_one, hfilt_eq]
          have hcard_lt : (Finset.univ.filter (fun j : Fin T => j.val < k.val)).card = k.val := by
            have : (Finset.univ.filter (fun j : Fin T => j.val < k.val)).card =
                (Finset.range k.val).card := by
              refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
              · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
              · intro j₁ _ j₂ _ h; exact Fin.ext h
              · intro n hn
                have hlt' := Finset.mem_range.mp hn
                exact ⟨⟨n, lt_trans hlt' k.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt'⟩,
                  rfl⟩
            simpa using this
          have hprod1 : (∏ j ∈ Finset.univ.filter (fun j : Fin T => j.val < k.val),
              (μ0.toOuterMeasure
                (if j.val < k.val then { w : M × Fin N | ¬(val w.2 ≤ (u a w.1).toReal) }
                 else if j = k then { w : M × Fin N | w.1 = z ∧ val w.2 ≤ (u a z).toReal }
                 else if j = k' then { w : M × Fin N | val w.2 ≤ (2 : ℝ) ^ L * (v b w.1).toReal }
                 else Set.univ)).toReal) = (1 - 1 / (mcard : ℝ)) ^ k.val := by
            refine (Finset.prod_congr rfl fun j hj => ?_).trans
              (by rw [Finset.prod_const, hcard_lt])
            have hltj := (Finset.mem_filter.mp hj).2
            simp only [hltj, ↓reduceIte, hμ0_miss a]
          exact hprod1
        rw [hrem]; ring
      rw [hprod_eq]
      have h1 := hμ0_v b
      have hnn : 0 ≤ (1 - 1 / (mcard : ℝ)) ^ k.val * ((u a z).toReal / (mcard : ℝ)) := by
        have h2 : (1 : ℝ) ≤ (mcard : ℝ) := by exact_mod_cast (show 1 ≤ mcard by omega)
        have : 0 ≤ 1 - 1 / (mcard : ℝ) := by rw [sub_nonneg, div_le_one hm_pos]; exact h2
        positivity
      have hle1 := mul_le_mul_of_nonneg_left h1 hnn
      have hnn2 : 0 ≤ (1 - 1 / (mcard : ℝ)) ^ k.val * (1 / (mcard : ℝ)) * (u a z).toReal *
          ((2 : ℝ) ^ L / (mcard : ℝ)) := by
        have h2 : (1 : ℝ) ≤ (mcard : ℝ) := by exact_mod_cast (show 1 ≤ mcard by omega)
        have : 0 ≤ 1 - 1 / (mcard : ℝ) := by rw [sub_nonneg, div_le_one hm_pos]; exact h2
        positivity
      have hrew : (1 - 1 / (mcard : ℝ)) ^ k.val * ((u a z).toReal / (mcard : ℝ)) *
          ((2 : ℝ) ^ L / (mcard : ℝ)) =
          (1 - 1 / (mcard : ℝ)) ^ k.val * (1 / (mcard : ℝ)) * (u a z).toReal *
            ((2 : ℝ) ^ L / (mcard : ℝ)) := by ring
      linarith
  -- Total collision event probability for fixed `(a, b, z)`.
  have hcoll_sum : ∀ a b z,
      (ρ.toOuterMeasure { r : R | ∃ k k' : Fin T, k' ≠ k ∧
        firstHit a r.1 = some k ∧ (r.1 k).1 = z ∧
        val (r.1 k').2 ≤ (2 : ℝ) ^ L * (v b (r.1 k').1).toReal ∧ r.2.2 k' = r.2.2 k }).toReal ≤
        (ε / 2) * (u a z).toReal := by
    intro a b z
    let Ekk : Fin T → Fin T → Set R := fun k k' =>
      { r : R | firstHit a r.1 = some k ∧ (r.1 k).1 = z ∧
        val (r.1 k').2 ≤ (2 : ℝ) ^ L * (v b (r.1 k').1).toReal ∧ r.2.2 k' = r.2.2 k }
    have hsub : { r : R | ∃ k k' : Fin T, k' ≠ k ∧
        firstHit a r.1 = some k ∧ (r.1 k).1 = z ∧
        val (r.1 k').2 ≤ (2 : ℝ) ^ L * (v b (r.1 k').1).toReal ∧ r.2.2 k' = r.2.2 k } ⊆
        ⋃ k : Fin T, ⋃ k' : { k' : Fin T // k' ≠ k }, Ekk k k'.1 := by
      intro r ⟨k, k', hne, h⟩
      exact Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨⟨k', hne⟩, h⟩⟩
    have hunion : (ρ.toOuterMeasure { r : R | ∃ k k' : Fin T, k' ≠ k ∧
        firstHit a r.1 = some k ∧ (r.1 k).1 = z ∧
        val (r.1 k').2 ≤ (2 : ℝ) ^ L * (v b (r.1 k').1).toReal ∧ r.2.2 k' = r.2.2 k }).toReal ≤
        ∑ k : Fin T, ∑ k' : Fin T, if k' ≠ k then (ρ.toOuterMeasure (Ekk k k')).toReal else 0 := by
      have h1 := ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) (ρ.toOuterMeasure.mono hsub)
      refine h1.trans ?_
      rw [PMF.toOuterMeasure_apply_toReal]
      have hterm : ∀ r : R,
          (if r ∈ ⋃ k : Fin T, ⋃ k' : { k' : Fin T // k' ≠ k }, Ekk k k'.1
           then (ρ r).toReal else 0) ≤
          ∑ k : Fin T, ∑ k' : Fin T,
            if k' ≠ k then (if r ∈ Ekk k k' then (ρ r).toReal else 0) else 0 := by
        intro r
        by_cases hr : r ∈ ⋃ k : Fin T, ⋃ k' : { k' : Fin T // k' ≠ k }, Ekk k k'.1
        · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hr
          obtain ⟨⟨k', hne⟩, hmem⟩ := Set.mem_iUnion.mp hk
          simp only [hr, ↓reduceIte]
          have hinner : (ρ r).toReal ≤
              ∑ k'' : Fin T, if k'' ≠ k then (if r ∈ Ekk k k'' then (ρ r).toReal else 0) else 0 :=
            Finset.single_le_sum (f := fun k'' =>
              if k'' ≠ k then (if r ∈ Ekk k k'' then (ρ r).toReal else 0) else 0)
              (fun _ _ => by
                split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl; exact le_rfl])
              (Finset.mem_univ k') |>.trans' (by simp [hne, hmem])
          exact hinner.trans (Finset.single_le_sum
            (f := fun k₁ => ∑ k'' : Fin T,
              if k'' ≠ k₁ then (if r ∈ Ekk k₁ k'' then (ρ r).toReal else 0) else 0)
            (fun _ _ => Finset.sum_nonneg fun _ _ => by
              split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl; exact le_rfl])
            (Finset.mem_univ k))
        · simp only [hr, ↓reduceIte]
          exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
            split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl; exact le_rfl]
      calc
        (∑ r : R, if r ∈ ⋃ k : Fin T, ⋃ k' : { k' : Fin T // k' ≠ k }, Ekk k k'.1
            then (ρ r).toReal else 0) ≤
            ∑ r : R, ∑ k : Fin T, ∑ k' : Fin T,
              if k' ≠ k then (if r ∈ Ekk k k' then (ρ r).toReal else 0) else 0 :=
          Finset.sum_le_sum fun r _ => hterm r
        _ = ∑ k : Fin T, ∑ k' : Fin T,
              if k' ≠ k then (ρ.toOuterMeasure (Ekk k k')).toReal else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k' _ => ?_
          by_cases hne : k' ≠ k
          · have h1 : (∑ r : R, if k' ≠ k then (if r ∈ Ekk k k' then (ρ r).toReal else 0) else 0) =
                (ρ.toOuterMeasure (Ekk k k')).toReal := by
              rw [PMF.toOuterMeasure_apply_toReal]
              refine Finset.sum_congr rfl fun r _ => ?_
              simp [hne]
            rw [h1]; simp [hne]
          · simp [hne]
    have hEkk_eq : ∀ k k' : Fin T, k' ≠ k →
        (ρ.toOuterMeasure (Ekk k k')).toReal =
          (ρ₁.toOuterMeasure { x | firstHit a x = some k ∧ (x k).1 = z ∧
            val (x k').2 ≤ (2 : ℝ) ^ L * (v b (x k').1).toReal }).toReal * (1 / (H : ℝ)) := by
      intro k k' hne
      have hset : Ekk k k' =
          { x | firstHit a x = some k ∧ (x k).1 = z ∧
            val (x k').2 ≤ (2 : ℝ) ^ L * (v b (x k').1).toReal } ×ˢ
          (Set.univ ×ˢ { h : Fin T → Fin H | h k' = h k }) := by
        ext ⟨x, s, h⟩
        exact ⟨fun hx => ⟨⟨hx.1, hx.2.1, hx.2.2.1⟩, trivial, hx.2.2.2⟩,
          fun ⟨⟨h1, h2, h3⟩, _, h4⟩ => ⟨h1, h2, h3, h4⟩⟩
      rw [hset, prod_toOuterMeasure_setProd, prod_toOuterMeasure_setProd,
        pmf_toOuterMeasure_univ, ENNReal.toReal_one, one_mul, hhash_coll k k' hne]
    refine hunion.trans ?_
    calc
      (∑ k : Fin T, ∑ k' : Fin T, if k' ≠ k then (ρ.toOuterMeasure (Ekk k k')).toReal else 0) ≤
          ∑ k : Fin T, ∑ k' : Fin T,
            (2 * (1 - 1 / (mcard : ℝ)) ^ k.val * (1 / (mcard : ℝ)) * (u a z).toReal *
              ((2 : ℝ) ^ L / (mcard : ℝ)) * (1 / (H : ℝ))) := by
        refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun k' _ => ?_
        split_ifs with hne
        · rw [hEkk_eq k k' hne]
          exact mul_le_mul_of_nonneg_right (hcoll_bound a b k k' z hne) (by positivity)
        · have h2 : (1 : ℝ) ≤ (mcard : ℝ) := by exact_mod_cast (show 1 ≤ mcard by omega)
          have : 0 ≤ 1 - 1 / (mcard : ℝ) := by rw [sub_nonneg, div_le_one hm_pos]; exact h2
          positivity
      _ = (∑ k : Fin T, (1 - 1 / (mcard : ℝ)) ^ k.val * (1 / (mcard : ℝ))) *
          (2 * (T : ℝ) * (2 : ℝ) ^ L / ((H : ℝ) * (mcard : ℝ))) * (u a z).toReal := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      _ ≤ 1 * (ε / 2) * (u a z).toReal := by
        have hsum_k_le : ∑ k : Fin T, (1 - 1 / (mcard : ℝ)) ^ k.val * (1 / (mcard : ℝ)) ≤ 1 := by
          have : (∑ k : Fin T, (1 - 1 / (mcard : ℝ)) ^ k.val * (1 / (mcard : ℝ))) =
              ∑ k : Fin T, (ρ₁.toOuterMeasure { x | firstHit a x = some k }).toReal := by
            refine Finset.sum_congr rfl fun k _ => (hfirstHit_some a k).symm
          rw [this]
          simp_rw [PMF.toOuterMeasure_apply_toReal]
          rw [Finset.sum_comm]
          have hle_sum : (∑ x : Fin T → M × Fin N, ∑ k : Fin T,
              if x ∈ { x | firstHit a x = some k } then (ρ₁ x).toReal else 0) ≤
              ∑ x : Fin T → M × Fin N, (ρ₁ x).toReal := by
            refine Finset.sum_le_sum fun x _ => ?_
            by_cases hex : ∃ k₀ : Fin T, firstHit a x = some k₀
            · obtain ⟨k₀, hk₀⟩ := hex
              rw [Finset.sum_eq_single k₀]
              · simp [hk₀]
              · intro k _ hk; simp [hk₀, hk.symm]
              · intro h'; exact absurd (Finset.mem_univ k₀) h'
            · push Not at hex
              have hzero : (∑ k : Fin T,
                  if x ∈ { x | firstHit a x = some k } then (ρ₁ x).toReal else 0) = 0 :=
                Finset.sum_eq_zero fun k _ => by simp [hex k]
              rw [hzero]; exact ENNReal.toReal_nonneg
          exact (le_of_eq (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun k _ => by
            convert rfl)).trans (hle_sum.trans (le_of_eq (PMF.sum_toReal ρ₁)))
        have hratio_le : 2 * (T : ℝ) * (2 : ℝ) ^ L / ((H : ℝ) * (mcard : ℝ)) ≤ ε / 2 := by
          have hTcast : (T : ℝ) = (mcard : ℝ) * (KT : ℝ) := by push_cast [T]; ring
          rw [hTcast]
          have hsimp : 2 * ((mcard : ℝ) * (KT : ℝ)) * (2 : ℝ) ^ L / ((H : ℝ) * (mcard : ℝ)) =
              2 * (KT : ℝ) * (2 : ℝ) ^ L / (H : ℝ) := by field_simp
          rw [hsimp, div_le_iff₀ (by positivity)]
          have := (div_le_iff₀ hε0).mp hH_ge
          linarith
        have hnn_ratio : 0 ≤ 2 * (T : ℝ) * (2 : ℝ) ^ L / ((H : ℝ) * (mcard : ℝ)) := by positivity
        have h1 := mul_le_mul hsum_k_le hratio_le hnn_ratio zero_le_one
        exact mul_le_mul_of_nonneg_right h1 ENNReal.toReal_nonneg
      _ = (ε / 2) * (u a z).toReal := by ring
  -- Now verify all four conclusions of `round_sim`.
  refine ⟨R, Option (Fin H), inferInstance, inferInstance, ρ, sendA, outA, outB, ?_, ?_, ?_, ?_⟩
  · -- (0) Communication bound: `|Option (Fin H)| = H + 1 ≤ 2^(...)`.
    have hcard : (Fintype.card (Option (Fin H)) : ℝ) = (H : ℝ) + 1 := by
      simp only [Fintype.card_option, Fintype.card_fin]
      push_cast; ring
    rw [hcard]
    have hKT_le : (KT : ℝ) ≤ Real.logb 2 (1 / ε) + 4 := by
      have hceil : (Nat.ceil (Real.log (4 / ε)) : ℝ) ≤ Real.log (4 / ε) + 1 := by
        have hnn : 0 ≤ Real.log (4 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε0]; linarith)
        exact le_of_lt (Nat.ceil_lt_add_one hnn)
      have hlog_le : Real.log (4 / ε) ≤ Real.logb 2 (4 / ε) := by
        rw [Real.logb]
        exact le_div_self (Real.log_nonneg (by rw [le_div_iff₀ hε0]; linarith))
          hlog2_pos hlog2_lt_one.le
      have hlog4 : Real.logb 2 (4 / ε) = 2 + Real.logb 2 (1 / ε) := by
        have h4 : (4 / ε : ℝ) = 2 ^ (2 : ℝ) * (1 / ε) := by norm_num; ring
        rw [h4, Real.logb_mul (by positivity) (by positivity),
          Real.logb_rpow (by norm_num) (by norm_num)]
      have hcast : (KT : ℝ) = (Nat.ceil (Real.log (4 / ε)) : ℝ) + 1 := by push_cast [KT]; ring
      linarith
    have hH1_le : (H : ℝ) + 1 ≤ 8 * (Real.logb 2 (1 / ε) + 4) * (2 : ℝ) ^ L / ε := by
      have hceil_lt : (Nat.ceil (4 * (KT : ℝ) * (2 : ℝ) ^ L / ε) : ℝ) ≤
          4 * (KT : ℝ) * (2 : ℝ) ^ L / ε + 1 :=
        le_of_lt (Nat.ceil_lt_add_one (by positivity))
      have hcast : (H : ℝ) = (Nat.ceil (4 * (KT : ℝ) * (2 : ℝ) ^ L / ε) : ℝ) + 1 := by
        push_cast [H]; ring
      have hbig : 1 ≤ (KT : ℝ) * (2 : ℝ) ^ L / ε := by
        have h1 : (1 : ℝ) ≤ (KT : ℝ) := by exact_mod_cast hKT_pos
        have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ L := Real.one_le_rpow (by norm_num) hL
        have h3 : (1 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε0]; linarith
        have h4 : 1 ≤ (KT : ℝ) * (2 : ℝ) ^ L := by nlinarith
        calc
          (1 : ℝ) = 1 * 1 := by ring
          _ ≤ ((KT : ℝ) * (2 : ℝ) ^ L) * (1 / ε) :=
            mul_le_mul h4 h3 zero_le_one (by positivity)
          _ = (KT : ℝ) * (2 : ℝ) ^ L / ε := by ring
      have hKT_mul : 8 * (KT : ℝ) * (2 : ℝ) ^ L / ε ≤
          8 * (Real.logb 2 (1 / ε) + 4) * (2 : ℝ) ^ L / ε := by
        have hnn : 0 ≤ 8 * (2 : ℝ) ^ L / ε := by positivity
        have h1 := mul_le_mul_of_nonneg_right hKT_le hnn
        calc
          8 * (KT : ℝ) * (2 : ℝ) ^ L / ε = (KT : ℝ) * (8 * (2 : ℝ) ^ L / ε) := by ring
          _ ≤ (Real.logb 2 (1 / ε) + 4) * (8 * (2 : ℝ) ^ L / ε) := h1
          _ = 8 * (Real.logb 2 (1 / ε) + 4) * (2 : ℝ) ^ L / ε := by ring
      have h4eq : 4 * (KT : ℝ) * (2 : ℝ) ^ L / ε = 4 * ((KT : ℝ) * (2 : ℝ) ^ L / ε) := by ring
      have h8eq : 8 * (KT : ℝ) * (2 : ℝ) ^ L / ε = 8 * ((KT : ℝ) * (2 : ℝ) ^ L / ε) := by ring
      linarith
    refine hH1_le.trans ?_
    have hrhs : (2 : ℝ) ^ (L + Real.logb 2 (1 / ε) + Real.logb 2 (Real.logb 2 (1 / ε) + 4) + 12) =
        (2 : ℝ) ^ (12 : ℝ) * (Real.logb 2 (1 / ε) + 4) * (2 : ℝ) ^ L / ε := by
      have h1 : (2 : ℝ) ^ (Real.logb 2 (1 / ε)) = 1 / ε :=
        Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
      have h2 : (2 : ℝ) ^ (Real.logb 2 (Real.logb 2 (1 / ε) + 4)) = Real.logb 2 (1 / ε) + 4 :=
        Real.rpow_logb (by norm_num) (by norm_num) (by linarith)
      rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num), Real.rpow_add (by norm_num),
        h1, h2]
      ring
    rw [hrhs]
    have hpow12 : (8 : ℝ) ≤ (2 : ℝ) ^ (12 : ℝ) := by norm_num
    have hnn : 0 ≤ (Real.logb 2 (1 / ε) + 4) * (2 : ℝ) ^ L / ε := by positivity
    calc
      8 * (Real.logb 2 (1 / ε) + 4) * (2 : ℝ) ^ L / ε
        = 8 * ((Real.logb 2 (1 / ε) + 4) * (2 : ℝ) ^ L / ε) := by ring
      _ ≤ (2 : ℝ) ^ (12 : ℝ) * ((Real.logb 2 (1 / ε) + 4) * (2 : ℝ) ^ L / ε) :=
          mul_le_mul_of_nonneg_right hpow12 hnn
      _ = (2 : ℝ) ^ (12 : ℝ) * (Real.logb 2 (1 / ε) + 4) * (2 : ℝ) ^ L / ε := by ring
  · -- (1) Exact marginal of `outA a`.
    intro a z
    have hmap_eq : (ρ.map (outA a) z).toReal = (ρ.toOuterMeasure { r | outA a r = z }).toReal := by
      rw [PMF.map_apply, PMF.toOuterMeasure_apply]
      congr 1
      rw [tsum_fintype, tsum_fintype]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hr : outA a r = z
      · simp [hr]
      · simp [hr, Ne.symm hr]
    rw [hmap_eq]
    have hpart : (ρ.toOuterMeasure { r | outA a r = z }).toReal =
        (ρ.toOuterMeasure { r | firstHit a r.1 = none ∧ backup a r.2.1 = z }).toReal +
        ∑ k : Fin T, (ρ.toOuterMeasure { r | firstHit a r.1 = some k ∧ (r.1 k).1 = z }).toReal := by
      simp_rw [PMF.toOuterMeasure_apply_toReal]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hex : ∃ k₀ : Fin T, firstHit a r.1 = some k₀
      · obtain ⟨k₀, hfh⟩ := hex
        rw [Finset.sum_eq_single k₀]
        · simp [outA, hfh]
        · intro k _ hk; simp [hfh, hk.symm]
        · intro h'; exact absurd (Finset.mem_univ k₀) h'
      · push Not at hex
        have hfh : firstHit a r.1 = none := Option.eq_none_iff_forall_ne_some.mpr hex
        simp [outA, hfh]
    rw [hpart]
    have hnone_term : (ρ.toOuterMeasure { r | firstHit a r.1 = none ∧ backup a r.2.1 = z }).toReal =
        (1 - 1 / (mcard : ℝ)) ^ T * (u a z).toReal := by
      have hset : { r : R | firstHit a r.1 = none ∧ backup a r.2.1 = z } =
          { x | firstHit a x = none } ×ˢ ({ s | backup a s = z } ×ˢ Set.univ) := by
        ext ⟨x, s, h⟩
        exact ⟨fun hx => ⟨hx.1, hx.2, trivial⟩, fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩⟩
      rw [hset, prod_toOuterMeasure_setProd, prod_toOuterMeasure_setProd,
        pmf_toOuterMeasure_univ, ENNReal.toReal_one, mul_one, hfirstHit_none a]
      congr 1
      have hbk := hbackup a z
      rw [PMF.map_apply] at hbk
      rw [PMF.toOuterMeasure_apply, ← hbk]
      congr 1
      rw [tsum_fintype, tsum_fintype]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hs : backup a s = z
      · simp [hs]
      · simp [hs, Ne.symm hs]
    have hsome_term : ∀ k : Fin T,
        (ρ.toOuterMeasure { r | firstHit a r.1 = some k ∧ (r.1 k).1 = z }).toReal =
          (1 - 1 / (mcard : ℝ)) ^ k.val * (1 / (mcard : ℝ)) * (u a z).toReal := by
      intro k
      have hset : { r : R | firstHit a r.1 = some k ∧ (r.1 k).1 = z } =
          { x | firstHit a x = some k ∧ (x k).1 = z } ×ˢ Set.univ := by
        ext ⟨x, s, h⟩
        exact ⟨fun hx => ⟨hx, trivial⟩, fun ⟨hx, _⟩ => hx⟩
      rw [hset, prod_toOuterMeasure_setProd, pmf_toOuterMeasure_univ, ENNReal.toReal_one,
        mul_one, hfirstHit_some_z a k z]
    rw [hnone_term]
    simp_rw [hsome_term]
    rw [← Finset.sum_mul, ← add_mul]
    have htot : (1 - 1 / (mcard : ℝ)) ^ T +
        ∑ k : Fin T, (1 - 1 / (mcard : ℝ)) ^ k.val * (1 / (mcard : ℝ)) = 1 := by
      rw [← hfirstHit_none a]
      simp_rw [← hfirstHit_some a, PMF.toOuterMeasure_apply_toReal]
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      refine (Finset.sum_congr rfl fun x _ => ?_).trans (PMF.sum_toReal ρ₁)
      by_cases hex : ∃ k₀ : Fin T, firstHit a x = some k₀
      · obtain ⟨k₀, hfh⟩ := hex
        rw [Finset.sum_eq_single k₀]
        · simp [hfh]
        · intro k _ hk; simp [hfh, hk.symm]
        · intro h'; exact absurd (Finset.mem_univ k₀) h'
      · push Not at hex
        have hfh : firstHit a x = none := Option.eq_none_iff_forall_ne_some.mpr hex
        simp [hfh]
    rw [htot, one_mul]
  · -- (2) Conditional disagreement bound.
    intro a b z
    let E1 : Set R := { r | firstHit a r.1 = none ∧ backup a r.2.1 = z }
    let E2 : Set R := { r | ∃ k : Fin T, firstHit a r.1 = some k ∧ (r.1 k).1 = z ∧
      ¬(val (r.1 k).2 ≤ (2 : ℝ) ^ L * (v b z).toReal) }
    let E3 : Set R := { r | ∃ k k' : Fin T, k' ≠ k ∧
      firstHit a r.1 = some k ∧ (r.1 k).1 = z ∧
      val (r.1 k').2 ≤ (2 : ℝ) ^ L * (v b (r.1 k').1).toReal ∧ r.2.2 k' = r.2.2 k }
    have hsub : { r : R | outA a r = z ∧ outB b r (sendA a r) ≠ some z } ⊆ E1 ∪ E2 ∪ E3 := by
      intro r ⟨houtA, hneB⟩
      cases hfh : firstHit a r.1 with
      | none =>
        left; left
        exact ⟨hfh, by simpa [outA, hfh] using houtA⟩
      | some k =>
        have hzk : (r.1 k).1 = z := by simpa [outA, hfh] using houtA
        by_cases hvb : val (r.1 k).2 ≤ (2 : ℝ) ^ L * (v b z).toReal
        · right
          -- `k ∈ candB`, so `outB ≠ some z` implies there is another `k' ≠ k` in `candB`.
          have hk_cand : k ∈ candB b r.1 r.2.2 (r.2.2 k) := by
            simp only [candB, Finset.mem_filter, Finset.mem_univ, true_and, hzk]
            exact ⟨hvb, trivial⟩
          have hcard_ne1 : (candB b r.1 r.2.2 (r.2.2 k)).card ≠ 1 := by
            intro hcard1
            have hmin_eq : (candB b r.1 r.2.2 (r.2.2 k)).min'
                (Finset.card_pos.mp (by omega)) = k := by
              obtain ⟨k₀, hk₀⟩ := Finset.card_eq_one.mp hcard1
              have h1 : k = k₀ := Finset.mem_singleton.mp (hk₀ ▸ hk_cand)
              have h2 : (candB b r.1 r.2.2 (r.2.2 k)).min' (Finset.card_pos.mp (by omega)) = k₀ :=
                Finset.mem_singleton.mp (hk₀ ▸ Finset.min'_mem _ _)
              exact h2.trans h1.symm
            apply hneB
            simp only [outB, sendA, hfh, Option.map_some, hcard1, ↓reduceDIte, hmin_eq, hzk]
          have hgt1 : 1 < (candB b r.1 r.2.2 (r.2.2 k)).card := by
            have := Finset.card_pos.mpr ⟨k, hk_cand⟩; omega
          obtain ⟨k', hk', hk'_ne⟩ := Finset.exists_mem_ne hgt1 k
          have hk'_mem := (Finset.mem_filter.mp hk').2
          exact ⟨k, k', hk'_ne, hfh, hzk, hk'_mem.1, hk'_mem.2⟩
        · left; right
          exact ⟨k, hfh, hzk, hvb⟩
    have hunion : (ρ.toOuterMeasure { r | outA a r = z ∧ outB b r (sendA a r) ≠ some z }).toReal ≤
        (ρ.toOuterMeasure E1).toReal + (ρ.toOuterMeasure E2).toReal +
          (ρ.toOuterMeasure E3).toReal := by
      have h1 := ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) (ρ.toOuterMeasure.mono hsub)
      refine h1.trans ?_
      rw [PMF.toOuterMeasure_apply_toReal, PMF.toOuterMeasure_apply_toReal,
        PMF.toOuterMeasure_apply_toReal, PMF.toOuterMeasure_apply_toReal,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun r _ => ?_
      by_cases h1' : r ∈ E1 <;> by_cases h2' : r ∈ E2 <;> by_cases h3' : r ∈ E3 <;>
        simp [h1', h2', h3', Set.mem_union]
    have hE1 : (ρ.toOuterMeasure E1).toReal ≤ (ε / 4) * (u a z).toReal := by
      have hset : E1 = { x | firstHit a x = none } ×ˢ ({ s | backup a s = z } ×ˢ Set.univ) := by
        ext ⟨x, s, h⟩
        exact ⟨fun hx => ⟨hx.1, hx.2, trivial⟩, fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩⟩
      rw [hset, prod_toOuterMeasure_setProd, prod_toOuterMeasure_setProd,
        pmf_toOuterMeasure_univ, ENNReal.toReal_one, mul_one, hfirstHit_none a]
      have hbk_eq : (θbk.toOuterMeasure { s | backup a s = z }).toReal = (u a z).toReal := by
        have hbk := hbackup a z
        rw [PMF.map_apply] at hbk
        rw [PMF.toOuterMeasure_apply, ← hbk]; congr 1
        rw [tsum_fintype, tsum_fintype]
        refine Finset.sum_congr rfl fun s _ => ?_
        by_cases hs : backup a s = z
        · simp [hs]
        · simp [hs, Ne.symm hs]
      rw [hbk_eq]
      exact mul_le_mul_of_nonneg_right hfail_bound ENNReal.toReal_nonneg
    have hE2 : (ρ.toOuterMeasure E2).toReal ≤
        max 0 (1 - (2 : ℝ) ^ L * (v b z).toReal / (u a z).toReal) * (u a z).toReal := by
      have hset : E2 = { x | ∃ k : Fin T, firstHit a x = some k ∧ (x k).1 = z ∧
          ¬(val (x k).2 ≤ (2 : ℝ) ^ L * (v b z).toReal) } ×ˢ Set.univ := by
        ext ⟨x, s, h⟩
        exact ⟨fun hx => ⟨hx, trivial⟩, fun ⟨hx, _⟩ => hx⟩
      rw [hset, prod_toOuterMeasure_setProd, pmf_toOuterMeasure_univ, ENNReal.toReal_one,
        mul_one]
      -- Compute each `k` term directly.
      have hdiff_z :
          (μ0.toOuterMeasure { w : M × Fin N | w.1 = z ∧ val w.2 ≤ (u a z).toReal ∧
            ¬(val w.2 ≤ (2 : ℝ) ^ L * (v b z).toReal) }).toReal =
            max 0 ((u a z).toReal - (2 : ℝ) ^ L * (v b z).toReal) / (mcard : ℝ) := by
        have hset' : { w : M × Fin N | w.1 = z ∧ val w.2 ≤ (u a z).toReal ∧
            ¬(val w.2 ≤ (2 : ℝ) ^ L * (v b z).toReal) } =
            ({z} : Set M) ×ˢ { t : Fin N | val t ≤ (u a z).toReal ∧
              ¬(val t ≤ (2 : ℝ) ^ L * (v b z).toReal) } := by
          ext ⟨w1, w2⟩; simp
        rw [hset', prod_toOuterMeasure_setProd]
        have hsing : ((PMF.uniformOfFintype M).toOuterMeasure {z}).toReal = 1 / (mcard : ℝ) := by
          rw [PMF.toOuterMeasure_apply_toReal, Finset.sum_eq_single z]
          · simp [PMF.uniformOfFintype_apply, mcard]
          · intro w _ hw; simp [hw]
          · intro h; exact absurd (Finset.mem_univ z) h
        rw [hsing]
        by_cases hcmp : (u a z).toReal ≤ (2 : ℝ) ^ L * (v b z).toReal
        · have hempty : { t : Fin N | val t ≤ (u a z).toReal ∧
              ¬(val t ≤ (2 : ℝ) ^ L * (v b z).toReal) } = ∅ := by
            ext t; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and,
              not_not]
            exact fun h => le_trans h hcmp
          rw [hempty]
          simp only [PMF.toOuterMeasure_apply, Set.indicator_empty, tsum_zero, ENNReal.toReal_zero,
            mul_zero]
          have : max 0 ((u a z).toReal - (2 : ℝ) ^ L * (v b z).toReal) = 0 :=
            max_eq_left (by linarith)
          rw [this, zero_div]
        · push Not at hcmp
          have hsub' : { t : Fin N | val t ≤ (2 : ℝ) ^ L * (v b z).toReal } ⊆
              { t : Fin N | val t ≤ (u a z).toReal } := fun t ht => le_trans ht hcmp.le
          have hdiff' : { t : Fin N | val t ≤ (u a z).toReal ∧
              ¬(val t ≤ (2 : ℝ) ^ L * (v b z).toReal) } =
              { t : Fin N | val t ≤ (u a z).toReal } \
                { t : Fin N | val t ≤ (2 : ℝ) ^ L * (v b z).toReal } := by
            ext t; simp [Set.mem_sdiff]
          rw [hdiff']
          have hsd : (θ.toOuterMeasure ({ t | val t ≤ (u a z).toReal } \
              { t | val t ≤ (2 : ℝ) ^ L * (v b z).toReal })).toReal =
              (θ.toOuterMeasure { t | val t ≤ (u a z).toReal }).toReal -
              (θ.toOuterMeasure { t | val t ≤ (2 : ℝ) ^ L * (v b z).toReal }).toReal := by
            rw [PMF.toOuterMeasure_apply_toReal, PMF.toOuterMeasure_apply_toReal,
              PMF.toOuterMeasure_apply_toReal]
            have : ∀ t : Fin N,
                (if t ∈ { t | val t ≤ (u a z).toReal } \ { t | val t ≤
                  (2 : ℝ) ^ L * (v b z).toReal }
                  then (θ t).toReal else 0) =
                (if t ∈ { t | val t ≤ (u a z).toReal } then (θ t).toReal else 0) -
                (if t ∈ { t | val t ≤ (2 : ℝ) ^ L * (v b z).toReal } then (θ t).toReal else 0) := by
              intro t
              by_cases h1 : val t ≤ (2 : ℝ) ^ L * (v b z).toReal
              · simp [Set.mem_sdiff, h1, hsub' h1]
              · by_cases h2 : val t ≤ (u a z).toReal <;> simp [Set.mem_sdiff, h1, h2]
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun t _ => ?_
            convert this t
          rw [hsd, hval_u a z, hval_v b z]
          have hmin : min 1 ((2 : ℝ) ^ L * (v b z).toReal) = (2 : ℝ) ^ L * (v b z).toReal :=
            min_eq_right (le_trans hcmp.le
              (ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one (u a) z)))
          rw [hmin, max_eq_right (by linarith)]
          ring
      have hE2_eq : (ρ₁.toOuterMeasure { x | ∃ k : Fin T, firstHit a x = some k ∧ (x k).1 = z ∧
          ¬(val (x k).2 ≤ (2 : ℝ) ^ L * (v b z).toReal) }).toReal =
          ∑ k : Fin T, (1 - 1 / (mcard : ℝ)) ^ k.val * (1 / (mcard : ℝ)) *
            max 0 ((u a z).toReal - (2 : ℝ) ^ L * (v b z).toReal) := by
        have hsum_k : (ρ₁.toOuterMeasure { x | ∃ k : Fin T, firstHit a x = some k ∧ (x k).1 = z ∧
            ¬(val (x k).2 ≤ (2 : ℝ) ^ L * (v b z).toReal) }).toReal =
            ∑ k : Fin T, (ρ₁.toOuterMeasure { x | firstHit a x = some k ∧ (x k).1 = z ∧
              ¬(val (x k).2 ≤ (2 : ℝ) ^ L * (v b z).toReal) }).toReal := by
          simp_rw [PMF.toOuterMeasure_apply_toReal]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          cases hfh : firstHit a x with
          | none => simp [hfh]
          | some k₀ =>
            rw [Finset.sum_eq_single k₀]
            · simp [hfh]
            · intro k _ hk; simp [hfh, hk.symm]
            · intro h'; exact absurd (Finset.mem_univ k₀) h'
        rw [hsum_k]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hset' : { x : Fin T → M × Fin N | firstHit a x = some k ∧ (x k).1 = z ∧
            ¬(val (x k).2 ≤ (2 : ℝ) ^ L * (v b z).toReal) } =
            { x | ∀ j : Fin T, x j ∈
              if j.val < k.val then { w : M × Fin N | ¬(val w.2 ≤ (u a w.1).toReal) }
              else if j = k then { w : M × Fin N | w.1 = z ∧ val w.2 ≤ (u a z).toReal ∧
                ¬(val w.2 ≤ (2 : ℝ) ^ L * (v b z).toReal) }
              else Set.univ } := by
          ext x; simp only [Set.mem_ofPred_eq, firstHit]
          constructor
          · rintro ⟨hfh, hxk, hnv⟩ j
            split_ifs at hfh with hne_hit
            · have hmin : (hitsA a x).min' hne_hit = k := Option.some.inj hfh
              split_ifs with hj1 hj2
              · intro hhit
                have hle : k ≤ j := hmin ▸ Finset.min'_le _ _ (by simpa [hitsA] using hhit)
                have : k.val ≤ j.val := hle
                omega
              · rw [hj2]
                have hk_mem : k ∈ hitsA a x := hmin ▸ Finset.min'_mem _ hne_hit
                exact ⟨hxk, by rw [← hxk]; exact (Finset.mem_filter.mp hk_mem).2, hnv⟩
              · trivial
          · intro hall
            have hk' := hall k
            simp only [lt_irrefl, ↓reduceIte, Set.mem_ofPred_eq] at hk'
            have hk_mem : k ∈ hitsA a x :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hk'.1]; exact hk'.2.1⟩
            have hne_hit : (hitsA a x).Nonempty := ⟨k, hk_mem⟩
            refine ⟨?_, hk'.1, hk'.2.2⟩
            simp only [hne_hit, ↓reduceDIte, Option.some.injEq]
            apply le_antisymm (Finset.min'_le _ _ hk_mem)
            apply Finset.le_min'
            intro j hj
            by_contra hlt
            have hlt' : j.val < k.val := by exact_mod_cast (not_le.mp hlt)
            have hj' := hall j
            simp only [hlt', ↓reduceIte, Set.mem_ofPred_eq] at hj'
            exact hj' (Finset.mem_filter.mp hj).2
        rw [hset', pi_toOuterMeasure_pi]
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin T => j.val < k.val)]
        have h1 : (∏ j ∈ Finset.univ.filter (fun j : Fin T => j.val < k.val),
            (μ0.toOuterMeasure
              (if j.val < k.val then { w : M × Fin N | ¬(val w.2 ≤ (u a w.1).toReal) }
               else if j = k then { w : M × Fin N | w.1 = z ∧ val w.2 ≤ (u a z).toReal ∧
                 ¬(val w.2 ≤ (2 : ℝ) ^ L * (v b z).toReal) }
               else Set.univ)).toReal) =
            (1 - 1 / (mcard : ℝ)) ^ k.val := by
          have hcard_lt : (Finset.univ.filter (fun j : Fin T => j.val < k.val)).card = k.val := by
            have : (Finset.univ.filter (fun j : Fin T => j.val < k.val)).card =
                (Finset.range k.val).card := by
              refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
              · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
              · intro j₁ _ j₂ _ h; exact Fin.ext h
              · intro n hn
                have hlt' := Finset.mem_range.mp hn
                exact ⟨⟨n, lt_trans hlt' k.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt'⟩,
                  rfl⟩
            simpa using this
          refine (Finset.prod_congr rfl fun j hj => ?_).trans (by rw [Finset.prod_const, hcard_lt])
          have hltj := (Finset.mem_filter.mp hj).2
          simp only [hltj, ↓reduceIte, hμ0_miss a]
        have h2 : (∏ j ∈ Finset.univ.filter (fun j : Fin T => ¬(j.val < k.val)),
            (μ0.toOuterMeasure
              (if j.val < k.val then { w : M × Fin N | ¬(val w.2 ≤ (u a w.1).toReal) }
               else if j = k then { w : M × Fin N | w.1 = z ∧ val w.2 ≤ (u a z).toReal ∧
                 ¬(val w.2 ≤ (2 : ℝ) ^ L * (v b z).toReal) }
               else Set.univ)).toReal) =
            max 0 ((u a z).toReal - (2 : ℝ) ^ L * (v b z).toReal) / (mcard : ℝ) := by
          rw [Finset.prod_eq_single k]
          · simp only [lt_irrefl, ↓reduceIte, hdiff_z]
          · intro j hj hjk
            have hnlt := (Finset.mem_filter.mp hj).2
            simp only [hnlt, hjk, ↓reduceIte, pmf_toOuterMeasure_univ, ENNReal.toReal_one]
          · intro hk_abs
            exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ k, lt_irrefl k.val⟩) hk_abs
        rw [h1, h2]; ring
      rw [hE2_eq, ← Finset.sum_mul]
      have hsum_k_le : ∑ k : Fin T, (1 - 1 / (mcard : ℝ)) ^ k.val * (1 / (mcard : ℝ)) ≤ 1 := by
        have : (∑ k : Fin T, (1 - 1 / (mcard : ℝ)) ^ k.val * (1 / (mcard : ℝ))) =
            ∑ k : Fin T, (ρ₁.toOuterMeasure { x | firstHit a x = some k }).toReal :=
          Finset.sum_congr rfl fun k _ => (hfirstHit_some a k).symm
        rw [this]
        simp_rw [PMF.toOuterMeasure_apply_toReal]
        rw [Finset.sum_comm]
        have hle_sum : (∑ x : Fin T → M × Fin N, ∑ k : Fin T,
            if x ∈ { x | firstHit a x = some k } then (ρ₁ x).toReal else 0) ≤
            ∑ x : Fin T → M × Fin N, (ρ₁ x).toReal := by
          refine Finset.sum_le_sum fun x _ => ?_
          by_cases hex : ∃ k₀ : Fin T, firstHit a x = some k₀
          · obtain ⟨k₀, hk₀⟩ := hex
            rw [Finset.sum_eq_single k₀]
            · simp [hk₀]
            · intro k _ hk; simp [hk₀, hk.symm]
            · intro h'; exact absurd (Finset.mem_univ k₀) h'
          · push Not at hex
            have hzero : (∑ k : Fin T,
                if x ∈ { x | firstHit a x = some k } then (ρ₁ x).toReal else 0) = 0 :=
              Finset.sum_eq_zero fun k _ => by simp [hex k]
            rw [hzero]; exact ENNReal.toReal_nonneg
        exact (le_of_eq (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun k _ => by
          convert rfl)).trans (hle_sum.trans (le_of_eq (PMF.sum_toReal ρ₁)))
      have hmax_eq : max 0 ((u a z).toReal - (2 : ℝ) ^ L * (v b z).toReal) =
          max 0 (1 - (2 : ℝ) ^ L * (v b z).toReal / (u a z).toReal) * (u a z).toReal := by
        by_cases hu : (u a z).toReal = 0
        · simp only [hu, zero_sub, mul_zero]
          exact max_eq_left (neg_nonpos.mpr (by positivity))
        · have hupos : 0 < (u a z).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hu)
          conv_rhs => rw [mul_comm]
          rw [mul_max_of_nonneg _ _ hupos.le, mul_zero, mul_sub, mul_one,
            mul_div_cancel₀ _ hu]
      rw [hmax_eq]
      have hnn : 0 ≤ max 0 (1 - (2 : ℝ) ^ L * (v b z).toReal / (u a z).toReal) * (u a z).toReal :=
        mul_nonneg (le_max_left _ _) ENNReal.toReal_nonneg
      exact (mul_le_mul_of_nonneg_right hsum_k_le hnn).trans (by rw [one_mul])
    have hE3 : (ρ.toOuterMeasure E3).toReal ≤ (ε / 2) * (u a z).toReal := hcoll_sum a b z
    have hu_nn : 0 ≤ (u a z).toReal := ENNReal.toReal_nonneg
    nlinarith
  · -- (3) Wrong non-bot output bound.
    intro a b
    let E3all : Set R := { r | ∃ k k' : Fin T, k' ≠ k ∧
      firstHit a r.1 = some k ∧
      val (r.1 k').2 ≤ (2 : ℝ) ^ L * (v b (r.1 k').1).toReal ∧ r.2.2 k' = r.2.2 k }
    have hsub : { r : R | outB b r (sendA a r) ≠ some (outA a r) ∧
        outB b r (sendA a r) ≠ none } ⊆ E3all := by
      intro r ⟨hneA, hneN⟩
      cases hfh : firstHit a r.1 with
      | none =>
        exact absurd (by simp [outB, sendA, hfh]) hneN
      | some k =>
        let S := candB b r.1 r.2.2 (r.2.2 k)
        by_cases hcard1 : S.card = 1
        · obtain ⟨k', hk'⟩ := Finset.card_eq_one.mp hcard1
          have hmin_eq : S.min' (Finset.card_pos.mp (by omega)) = k' :=
            Finset.mem_singleton.mp (hk' ▸ Finset.min'_mem S _)
          have hBval : outB b r (sendA a r) = some (r.1 k').1 := by
            simp [outB, sendA, hfh, S, hcard1, hmin_eq]
          have hAval : outA a r = (r.1 k).1 := by simp [outA, hfh]
          have hk'ne : k' ≠ k := by
            intro heq; subst heq; exact hneA (hBval.trans (by rw [hAval]))
          have hk'mem : k' ∈ S := by rw [hk']; exact Finset.mem_singleton_self k'
          have hk'filt := (Finset.mem_filter.mp hk'mem).2
          exact ⟨k, k', hk'ne, hfh, hk'filt.1, hk'filt.2⟩
        · exact absurd (by simp [outB, sendA, hfh, S, hcard1]) hneN
    have h1 := ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) (ρ.toOuterMeasure.mono hsub)
    refine h1.trans ?_
    -- Split `E3all` by `z = (r.1 k).1` and apply `hcoll_sum a b z`.
    have hsum_z : (ρ.toOuterMeasure E3all).toReal ≤
        ∑ z : M, (ρ.toOuterMeasure { r : R | ∃ k k' : Fin T, k' ≠ k ∧
          firstHit a r.1 = some k ∧ (r.1 k).1 = z ∧
          val (r.1 k').2 ≤ (2 : ℝ) ^ L * (v b (r.1 k').1).toReal ∧
            r.2.2 k' = r.2.2 k }).toReal := by
      simp_rw [PMF.toOuterMeasure_apply_toReal]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun r _ => ?_
      by_cases hr : r ∈ E3all
      · obtain ⟨k, k', hne, hfh, hvk', hhk⟩ := hr
        simp only [E3all, Set.mem_ofPred_eq]
        simp only [show ∃ k k', k' ≠ k ∧ firstHit a r.1 = some k ∧
          val (r.1 k').2 ≤ (2 : ℝ) ^ L * (v b (r.1 k').1).toReal ∧ r.2.2 k' = r.2.2 k from
          ⟨k, k', hne, hfh, hvk', hhk⟩, ↓reduceIte]
        let P : M → Prop := fun z => ∃ k₁ k₂ : Fin T, k₂ ≠ k₁ ∧ firstHit a r.1 = some k₁ ∧
          (r.1 k₁).1 = z ∧ val (r.1 k₂).2 ≤ (2 : ℝ) ^ L * (v b (r.1 k₂).1).toReal ∧
          r.2.2 k₂ = r.2.2 k₁
        have hP : P (r.1 k).1 := ⟨k, k', hne, hfh, rfl, hvk', hhk⟩
        have hle_z : (ρ r).toReal ≤ ∑ z : M, if P z then (ρ r).toReal else 0 := by
          have hterm := Finset.single_le_sum (f := fun z : M => if P z then (ρ r).toReal else 0)
            (fun _ _ => by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
            (Finset.mem_univ (r.1 k).1)
          simpa only [hP, ↓reduceIte] using hterm
        refine hle_z.trans_eq (Finset.sum_congr rfl fun z _ => ?_)
        by_cases hz : P z <;> simp [P, hz]
      · simp only [hr, ↓reduceIte]
        exact Finset.sum_nonneg fun _ _ => by
          split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
    calc
      (ρ.toOuterMeasure E3all).toReal ≤ ∑ z : M, (ε / 2) * (u a z).toReal :=
        hsum_z.trans (Finset.sum_le_sum fun z _ => hcoll_sum a b z)
      _ = ε / 2 := by rw [← Finset.mul_sum, PMF.sum_toReal, mul_one]
      _ ≤ ε := by linarith

end RoundSim


end Papers.arxiv_2312_03076
