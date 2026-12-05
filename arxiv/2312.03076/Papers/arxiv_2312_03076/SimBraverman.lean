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
public import Papers.arxiv_2312_03076.MarginalInfoBounds
import Papers.arxiv_2312_03076.Consequences
import Papers.arxiv_2312_03076.ConsequencesKL
import Papers.arxiv_2312_03076.ProtocolMarginal
import Papers.arxiv_2312_03076.SendFin
import Papers.arxiv_2312_03076.SimBravermanDefs
import Papers.arxiv_2312_03076.SimReject
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Communication-Independent Compression (Section 9, `thm:braverman-sim`)

Formalizes Theorem `thm:braverman-sim` (`main.tex:172-174`, `braverman-sim.tex:1-230`):
for every `α > 0` there is `Δ > 0` such that if `marginalInfo I p f ≤ α * I` (with `I ≥ 1`)
and `μ = margXY p`, then `advDist μ (Δ * I) f ≥ exp(-Δ * I)`.

We construct a finite two-round public-coin protocol using padded uniform transcript sampling
with exact finite-`PMF` threshold coupling (`exists_exact_threshold_pmf`), pairwise-independent
hashing (`evalHash`) of the accepting index and `⌈log₂ g₁(x, m)⌉`, and Bob's rejection-sampling
check on `g₂(y, m)`.
-/

public section

namespace Papers.arxiv_2312_03076

open Cslib.Communication Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal

section SimBraverman

universe u

/-! ### Core communication-independent simulation for `0 < C` -/

private theorem brav_hash_T_le {Cell ΩA ΩB HashH : Type*}
    [Fintype Cell] [Fintype ΩA] [Fintype ΩB] [Fintype HashH]
    {N H : ℕ} (hN_pos : 0 < N) (hH_pos : 0 < H)
    (νSeq : PMF (Fin N → Cell)) (νA : PMF ΩA) (νB : PMF ΩB) (νH : PMF HashH)
    (idxA idxB : (Fin N → Cell) → Option (Fin N)) :
    let νT : PMF (Fin N → Fin H) := @PMF.uniformOfFintype (Fin N → Fin H) _ ⟨fun _ => ⟨0, hH_pos⟩⟩
    let ν := pmfProd νSeq (pmfProd νA (pmfProd νB (pmfProd νH νT)))
    ∑ ω : (Fin N → Cell) × ΩA × ΩB × HashH × (Fin N → Fin H), (ν ω).toReal *
      (if ∃ ia ib : Fin N, idxA ω.1 = some ia ∧ idxB ω.1 = some ib ∧ ia ≠ ib ∧
        ω.2.2.2.2 ib = ω.2.2.2.2 ia then (1 : ℝ) else 0) ≤ 1 / (H : ℝ) := by
  classical
  intro νT ν
  dsimp only [ν]
  simp_rw [pmfProd_apply, ENNReal.toReal_mul, Fintype.sum_prod_type]
  calc
    _ = ∑ s : Fin N → Cell, (νSeq s).toReal *
          ((∑ _a : ΩA, (νA _a).toReal) * ((∑ _b : ΩB, (νB _b).toReal) *
           ((∑ _h : HashH, (νH _h).toReal) *
            (∑ th : Fin N → Fin H, if ∃ ia ib : Fin N, idxA s = some ia ∧ idxB s = some ib ∧
              ia ≠ ib ∧ th ib = th ia then (νT th).toReal else 0)))) := by
      refine Finset.sum_congr rfl fun s _ => ?_
      simp_rw [show ∀ (a : ΩA) (b : ΩB) (h : HashH) (th : Fin N → Fin H),
          (νSeq s).toReal * ((νA a).toReal * ((νB b).toReal * ((νH h).toReal * (νT th).toReal))) *
            (if ∃ ia ib : Fin N, idxA s = some ia ∧ idxB s = some ib ∧ ia ≠ ib ∧ th ib = th ia
             then (1 : ℝ) else 0) =
          (νSeq s).toReal * ((νA a).toReal * ((νB b).toReal * ((νH h).toReal *
            (if ∃ ia ib : Fin N, idxA s = some ia ∧ idxB s = some ib ∧ ia ≠ ib ∧ th ib = th ia
             then (νT th).toReal else 0)))) by intros; split_ifs <;> ring]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ ∑ s : Fin N → Cell, (νSeq s).toReal * (1 / (H : ℝ)) := by
      simp_rw [PMF.sum_toReal, one_mul]
      refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      cases hA : idxA s with
      | none => simp
      | some ia =>
        cases hB : idxB s with
        | none => simp
        | some ib =>
          by_cases hne : ia = ib
          · simp [hne]
          · have hiff : ∀ th : Fin N → Fin H,
                (∃ ia' ib' : Fin N, some ia = some ia' ∧ some ib = some ib' ∧
                  ia' ≠ ib' ∧ th ib' = th ia') ↔ th ib = th ia := fun th => by
              constructor
              · rintro ⟨ia', ib', h1, h2, _, h4⟩; cases h1; cases h2; exact h4
              · intro h4; exact ⟨ia, ib, rfl, rfl, hne, h4⟩
            simp_rw [hiff]
            exact le_of_eq (uniform_index_hash_collision hN_pos hH_pos hne)
    _ = 1 / (H : ℝ) := by rw [← Finset.sum_mul, PMF.sum_toReal, one_mul]

private theorem brav_hash_H_le {Cell ΩA ΩB HashT : Type*}
    [Fintype Cell] [Fintype ΩA] [Fintype ΩB] [Fintype HashT]
    {N B H : ℕ} (hH_pos : 0 < H)
    (νSeq : PMF (Fin N → Cell)) (νA : PMF ΩA) (νB : PMF ΩB) (νT : PMF HashT)
    (idxA : (Fin N → Cell) → Option (Fin N))
    (cand : Cell → Finset ℤ) (z1 : Cell → ℤ) {K_ratio t : ℝ}
    (hK_nn : 0 ≤ K_ratio) (hK_eq : K_ratio = 3 * t)
    (hB_z1 : ∀ c, -(B : ℤ) ≤ z1 c ∧ z1 c ≤ (B : ℤ))
    (hB_cand : ∀ c, ∀ z ∈ cand c, -(B : ℤ) ≤ z ∧ z ≤ (B : ℤ))
    (hcard : ∀ c, ((cand c).card : ℝ) ≤ 2 * K_ratio + 3) :
    let HashH := Fin (2 * B + 1) → Fin H
    let νH : PMF HashH := @PMF.uniformOfFintype HashH _ ⟨fun _ => ⟨0, hH_pos⟩⟩
    let ν := pmfProd νSeq (pmfProd νA (pmfProd νB (pmfProd νH νT)))
    ∑ ω : (Fin N → Cell) × ΩA × ΩB × HashH × HashT, (ν ω).toReal *
      (if ∃ i : Fin N, idxA ω.1 = some i ∧
        ∃ z ∈ cand (ω.1 i), z ≠ z1 (ω.1 i) ∧
          evalHash hH_pos ω.2.2.2.1 z = evalHash hH_pos ω.2.2.2.1 (z1 (ω.1 i))
       then (1 : ℝ) else 0) ≤ (6 * t + 3) / (H : ℝ) := by
  classical
  intro HashH νH ν
  dsimp only [ν]
  simp_rw [pmfProd_apply, ENNReal.toReal_mul, Fintype.sum_prod_type]
  calc
    _ = ∑ s : Fin N → Cell, (νSeq s).toReal *
          ((∑ _a : ΩA, (νA _a).toReal) * ((∑ _b : ΩB, (νB _b).toReal) *
           ((∑ h : HashH, if ∃ i : Fin N, idxA s = some i ∧
               ∃ z ∈ cand (s i), z ≠ z1 (s i) ∧
                 evalHash hH_pos h z = evalHash hH_pos h (z1 (s i))
             then (νH h).toReal else 0) *
            (∑ _th : HashT, (νT _th).toReal)))) := by
      refine Finset.sum_congr rfl fun s _ => ?_
      simp_rw [show ∀ (a : ΩA) (b : ΩB) (h : HashH) (th : HashT),
          (νSeq s).toReal * ((νA a).toReal * ((νB b).toReal * ((νH h).toReal * (νT th).toReal))) *
            (if ∃ i : Fin N, idxA s = some i ∧ ∃ z ∈ cand (s i), z ≠ z1 (s i) ∧
               evalHash hH_pos h z = evalHash hH_pos h (z1 (s i)) then (1 : ℝ) else 0) =
          (νSeq s).toReal * ((νA a).toReal * ((νB b).toReal *
            ((if ∃ i : Fin N, idxA s = some i ∧ ∃ z ∈ cand (s i), z ≠ z1 (s i) ∧
               evalHash hH_pos h z = evalHash hH_pos h (z1 (s i)) then (νH h).toReal else 0) *
             (νT th).toReal))) by intros; split_ifs <;> ring]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ ∑ s : Fin N → Cell, (νSeq s).toReal * ((6 * t + 3) / (H : ℝ)) := by
      simp_rw [PMF.sum_toReal, one_mul, mul_one]
      refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      cases hA : idxA s with
      | none =>
        have ht_nn : 0 ≤ 6 * t + 3 := by linarith
        simp only [reduceCtorEq, ne_eq, false_and, exists_false, ↓reduceIte, Finset.sum_const_zero]
        positivity
      | some i =>
        have hiff : ∀ h : HashH,
            (∃ i' : Fin N, some i = some i' ∧
              ∃ z ∈ cand (s i'), z ≠ z1 (s i') ∧
                evalHash hH_pos h z = evalHash hH_pos h (z1 (s i'))) ↔
            (∃ z ∈ cand (s i), z ≠ z1 (s i) ∧
              evalHash hH_pos h z = evalHash hH_pos h (z1 (s i))) := fun h => by
          constructor
          · rintro ⟨i', hi', hz⟩; cases hi'; exact hz
          · intro hz; exact ⟨i, rfl, hz⟩
        simp_rw [hiff]
        refine (hashCollision_set_le hH_pos (hB_z1 (s i)) (cand (s i)) (hB_cand (s i))).trans ?_
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        linarith [hcard (s i)]
    _ = (6 * t + 3) / (H : ℝ) := by rw [← Finset.sum_mul, PMF.sum_toReal, one_mul]

private theorem prod4_ite {P1 P2 P3 P4 : Prop} [Decidable P1] [Decidable P2]
    [Decidable P3] [Decidable P4] (a b c d e : ℝ) :
    a * (b * (c * (d * e))) * (if P1 ∧ P2 ∧ P3 ∧ P4 then (1 : ℝ) else 0) =
      (if P1 then a else 0) * ((if P2 then b else 0) *
        ((if P3 then c else 0) * ((if P4 then d else 0) * e))) := by
  by_cases h1 : P1
  · by_cases h2 : P2
    · by_cases h3 : P3
      · by_cases h4 : P4
        · simp only [h1, h2, h3, h4, and_self, ↓reduceIte]; ring
        · simp only [h1, h2, h3, h4, and_false, ↓reduceIte, mul_zero, zero_mul]
      · simp only [h1, h2, h3, false_and, and_false, ↓reduceIte, mul_zero, zero_mul]
    · simp only [h1, h2, false_and, and_false, ↓reduceIte, mul_zero, zero_mul]
  · simp only [h1, false_and, ↓reduceIte, mul_zero, zero_mul]

private theorem ite_add_ite_ge_of_imp {P Q : Prop} [Decidable P] [Decidable Q]
    {a : ℝ} (ha : 0 ≤ a) (h : ¬P → Q) :
    a ≤ (if P then a else 0) + (if Q then a else 0) := by
  by_cases hP : P
  · by_cases hQ : Q <;> [simp [hP, hQ, ha]; simp [hP, hQ]]
  · by_cases hQ : Q <;> [simp [hP, hQ]; exact absurd (h hP) hQ]

private theorem ite_le_add3_of_or {P Q1 Q2 Q3 : Prop} [Decidable P]
    [Decidable Q1] [Decidable Q2] [Decidable Q3]
    (h : P → Q1 ∨ Q2 ∨ Q3) :
    (if P then (1 : ℝ) else 0) ≤
      (if Q1 then (1 : ℝ) else 0) + (if Q2 then (1 : ℝ) else 0) +
      (if Q3 then (1 : ℝ) else 0) := by
  have hnn : ∀ (R : Prop) [Decidable R], 0 ≤ (if R then (1 : ℝ) else 0) := fun R _ => by
    by_cases hR : R <;> simp [hR]
  have h1 := hnn Q1; have h2 := hnn Q2; have h3 := hnn Q3
  by_cases hP : P
  · rcases h hP with c1 | c2 | c3
    · simp only [hP, c1, ↓reduceIte]; linarith only [h2, h3]
    · simp only [hP, c2, ↓reduceIte]; linarith only [h1, h3]
    · simp only [hP, c3, ↓reduceIte]; linarith only [h1, h2]
  · simp only [hP, ↓reduceIte]; linarith only [h1, h2, h3]

private theorem brav_Z_nn {M_eff t : ℝ} {H : ℕ} (hH_pos : 0 < H)
    (hMeff_ge : (16 : ℝ) ≤ M_eff) (ht_ge : (16 : ℝ) ≤ t) (htM : t ≤ M_eff)
    (hH_ge : (2 : ℝ) ^ (10 * M_eff + 5 * t + 12) ≤ (H : ℝ)) :
    0 ≤ 1 - (6 * t + 3) / (H : ℝ) := by
  have h1H : (6 * t + 3) / (H : ℝ) ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hH_pos)]
    have hln2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have h1 := mul_le_mul_of_nonneg_right (show (1 / 2 : ℝ) ≤ Real.exp (-1 / 2 : ℝ) by
        linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]) (Real.exp_pos (1 / 2 : ℝ)).le
      rw [← Real.exp_add, show (-1 / 2 : ℝ) + 1 / 2 = 0 by ring, Real.exp_zero] at h1; linarith
    have hexp : 1 + (10 * M_eff + 5 * t + 12) / 2 ≤ (2 : ℝ) ^ (10 * M_eff + 5 * t + 12) := by
      rw [Real.rpow_def_of_pos (by norm_num)]
      linarith [Real.add_one_le_exp (Real.log 2 * (10 * M_eff + 5 * t + 12)),
        show (10 * M_eff + 5 * t + 12) / 2 ≤ Real.log 2 * (10 * M_eff + 5 * t + 12) by nlinarith]
    linarith
  linarith

private theorem brav_STc_le {X Y : Type u} [Fintype X] [Fintype Y] {C : ℕ} (hC : 0 < C)
    {M : Fin (C + 1) → Type} [∀ j, Finite (M j)]
    {p q : PMF (X × Y × Transcript M)} (hp : IsProtocolDist p)
    {g₁ : X → Transcript M → ℝ} {g₂ : Y → Transcript M → ℝ}
    (hfac : ∀ x y m, (x, y, m) ∈ q.support →
      0 < g₁ x m ∧ 0 < g₂ y m ∧ (q (x, y, m)).toReal / (p (x, y, m)).toReal = g₁ x m * g₂ y m)
    {f : X → Y → Bool} {I Mval K t : ℝ} (hI : 1 ≤ I) (hK : 3 ≤ K)
    (ht : t = (Mval + K * I) / I) (hq_ub : marginalInfoDist I q p f ≤ (Mval : EReal)) :
    (q.toOuterMeasure (setS g₁ g₂ I Mval K ∩ setTBraverman p I Mval K)ᶜ).toReal ≤
      11 * (2 : ℝ) ^ (-t) := by
  classical
  have := fun j => Fintype.ofFinite (M j)
  have hS_lb := (claim_q_S_lb hC hp hfac hI hK hq_ub).1
  have hT_lb := claim_R_bound_for_Braverman hfac hI hK hq_ub
  have hneg : -(Mval + K * I) / I = -t := by rw [ht]; ring
  rw [hneg] at hS_lb hT_lb
  have hcompl : (q.toOuterMeasure (setS g₁ g₂ I Mval K)).toReal ≤ 1 := by
    rw [PMF.toOuterMeasure_apply_toReal, ← PMF.sum_toReal q]
    exact Finset.sum_le_sum fun u _ => by
      split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
  have hT_num : (q.toOuterMeasure ((setTBraverman p I Mval K)ᶜ ∩ setS g₁ g₂ I Mval K)).toReal ≤
      6 * (2 : ℝ) ^ (-t) := by
    by_cases hqS0 : (q.toOuterMeasure (setS g₁ g₂ I Mval K)).toReal = 0
    · have hle : (q.toOuterMeasure ((setTBraverman p I Mval K)ᶜ ∩ setS g₁ g₂ I Mval K)).toReal ≤
          (q.toOuterMeasure (setS g₁ g₂ I Mval K)).toReal :=
        ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
          (q.toOuterMeasure.mono Set.inter_subset_right)
      have h6_nn : (0 : ℝ) ≤ 6 * (2 : ℝ) ^ (-t) := by positivity
      linarith only [hle, hqS0, h6_nn]
    · have hqS_pos : 0 < (q.toOuterMeasure (setS g₁ g₂ I Mval K)).toReal :=
        lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hqS0)
      have h1 := (div_le_iff₀ hqS_pos).mp hT_lb
      have h2 := mul_le_mul_of_nonneg_left hcompl
        (show (0 : ℝ) ≤ 6 * (2 : ℝ) ^ (-t) by positivity)
      linarith only [h1, h2]
  have hunion : (q.toOuterMeasure (setS g₁ g₂ I Mval K ∩ setTBraverman p I Mval K)ᶜ).toReal ≤
      (q.toOuterMeasure (setS g₁ g₂ I Mval K)ᶜ).toReal +
      (q.toOuterMeasure ((setTBraverman p I Mval K)ᶜ ∩ setS g₁ g₂ I Mval K)).toReal := by
    simp_rw [PMF.toOuterMeasure_apply_toReal, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u _ => ?_
    by_cases hS : u ∈ setS g₁ g₂ I Mval K
    · by_cases hT : u ∈ setTBraverman p I Mval K <;> simp [hS, hT]
    · by_cases hT : u ∈ setTBraverman p I Mval K <;> simp [hS, hT]
  linarith only [hunion, hS_lb, hT_num]

private theorem brav_split_adv {X Y : Type u} [Fintype X] [Fintype Y] {Ω : Type*} [Fintype Ω]
    (μ : PMF (X × Y)) (ν : PMF Ω) (f : X → Y → Bool)
    (outOpt : X → Y → Ω → Option Bool) (evGood : X → Y → Ω → Prop)
    [∀ x y ω, Decidable (evGood x y ω)]
    (hGood_some : ∀ x y ω, evGood x y ω → (outOpt x y ω).isSome = true) :
    (∑ xy : X × Y, (μ xy).toReal *
      ∑ ω : Ω, (ν ω).toReal *
        (if evGood xy.1 xy.2 ω then
          boolSign (xor ((outOpt xy.1 xy.2 ω).getD false) (f xy.1 xy.2)) else 0)) -
    (∑ xy : X × Y, (μ xy).toReal *
      ∑ ω : Ω, (ν ω).toReal *
        (if (outOpt xy.1 xy.2 ω).isSome = true ∧ ¬evGood xy.1 xy.2 ω then (1 : ℝ) else 0)) ≤
    ∑ xy : X × Y, (μ xy).toReal *
      ∑ ω : Ω, (ν ω).toReal *
        (if (outOpt xy.1 xy.2 ω).isSome = true then
          boolSign (xor ((outOpt xy.1 xy.2 ω).getD false) (f xy.1 xy.2)) else 0) := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun xy _ => ?_
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω _ => ?_) ENNReal.toReal_nonneg
  rw [← mul_sub]; refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  by_cases hGd : evGood xy.1 xy.2 ω
  · simp [hGd, hGood_some xy.1 xy.2 ω hGd]
  · by_cases hG : (outOpt xy.1 xy.2 ω).isSome = true
    · simp only [hGd, hG, and_self, not_false_eq_true, ↓reduceIte, zero_sub]
      cases (outOpt xy.1 xy.2 ω).getD false <;> cases f xy.1 xy.2 <;> simp [boolSign_eq_ite]
    · simp [hGd, hG]

private theorem braverman_sim_pos {α : ℝ} (hα : 0 < α) :
    ∀ {X Y : Type u} [Fintype X] [Fintype Y] {C : ℕ} (_hC : 0 < C)
      {M : Fin (C + 1) → Type} [∀ j, Finite (M j)] [∀ j, Nonempty (M j)]
      {p : PMF (X × Y × Transcript M)} (_hp : IsProtocolDist p)
      {f : X → Y → Bool} {I : ℝ} (_hI : 1 ≤ I),
      marginalInfo I p f ≤ ((α * I : ℝ) : EReal) →
      Real.exp (-(30 * α + 550) * I) ≤ advDist (margXY p) ((30 * α + 550) * I) f := by
  classical
  intro X Y _ _ C hC M _ _ p hp f I hI hM_inf
  have := fun j => Fintype.ofFinite (M j)
  have hI_pos : 0 < I := by linarith
  -- Step 1: Extract a rectangular distribution `q` with `marginalInfoDist I q p f ≤ α * I + 1`.
  let Mval : ℝ := α * I + 1
  have hlt : marginalInfo I p f < (Mval : EReal) :=
    lt_of_le_of_lt hM_inf (EReal.coe_lt_coe_iff.mpr (by dsimp [Mval]; linarith))
  obtain ⟨v, ⟨q, hq_rect, rfl⟩, hv_lt⟩ := sInf_lt_iff.mp hlt
  have hq_ub : marginalInfoDist I q p f ≤ (Mval : EReal) := hv_lt.le
  have hpt := marginalInfoDist_le_iff.mp hq_ub
  have hsupp : q.support ⊆ p.support := fun ⟨x, y, m⟩ h =>
    (pmf_toReal_pos_iff p _).mp (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm (hpt x y m h).1))
  obtain ⟨g₁, g₂, hg₁_nn, hg₂_nn, hfac, hfac_supp⟩ :=
    exists_g1_g2_factorization_strict hp hq_rect hsupp
  -- Parameters: `K = 16`, `t = (Mval + 16 * I) / I ∈ [16, α + 17]`, `M_eff = t * I`.
  let K : ℝ := 16
  let M_eff : ℝ := Mval + K * I
  let t : ℝ := M_eff / I
  let K_ratio : ℝ := 3 * t
  let L : ℝ := 6 * M_eff
  have hK : (3 : ℝ) ≤ K := by norm_num [K]
  have ht_ge : (16 : ℝ) ≤ t := by
    dsimp [t, M_eff, Mval, K]; rw [le_div_iff₀ hI_pos]; nlinarith
  have ht_le : t ≤ α + 17 := by
    dsimp [t, M_eff, Mval, K]; rw [div_le_iff₀ hI_pos]
    have : (1 : ℝ) ≤ I := hI
    nlinarith
  have hMeff_eq : M_eff = t * I := by dsimp [t]; rw [div_mul_cancel₀ _ hI_pos.ne']
  have hMeff_ge : (16 : ℝ) ≤ M_eff := by nlinarith
  have hMeff_le : M_eff ≤ (α + 17) * I := by nlinarith
  have hMval_nn : 0 ≤ Mval := by dsimp [Mval]; positivity
  -- Finite padding size `K_pad`, total padded size `M_pad`, sample count `N`, hash size `H`.
  let K_pad : ℕ := Nat.ceil ((2 : ℝ) ^ (16 * M_eff)) + 1
  let M_pad : ℕ := Fintype.card (Transcript M) * K_pad
  let N : ℕ := Nat.floor ((M_pad : ℝ) / (2 : ℝ) ^ (10 * M_eff))
  let H : ℕ := Nat.ceil ((2 : ℝ) ^ (10 * M_eff + 5 * t + 12)) + 1
  have hT_pos : 0 < Fintype.card (Transcript M) := Fintype.card_pos
  have hKpad_ge : (2 : ℝ) ^ (16 * M_eff) ≤ (K_pad : ℝ) := by
    dsimp [K_pad]; push_cast; linarith [Nat.le_ceil ((2 : ℝ) ^ (16 * M_eff))]
  have hKpad_pos : 0 < K_pad := by dsimp [K_pad]; omega
  have hMpad_pos : 0 < M_pad := Nat.mul_pos hT_pos hKpad_pos
  have hMpad_ge : (2 : ℝ) ^ (16 * M_eff) ≤ (M_pad : ℝ) := by
    have h1 : (1 : ℝ) ≤ (Fintype.card (Transcript M) : ℝ) := by exact_mod_cast hT_pos
    have hcast : (M_pad : ℝ) = (Fintype.card (Transcript M) : ℝ) * (K_pad : ℝ) := by
      dsimp [M_pad]; push_cast; rfl
    nlinarith
  have hdiv_ge : (2 : ℝ) ^ (6 * M_eff) ≤ (M_pad : ℝ) / (2 : ℝ) ^ (10 * M_eff) := by
    rw [le_div_iff₀ (by positivity), ← Real.rpow_add (by norm_num)]
    simpa [show 6 * M_eff + 10 * M_eff = 16 * M_eff by ring] using hMpad_ge
  have h2_6M : (2 : ℝ) ≤ (2 : ℝ) ^ (6 * M_eff) := by
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ (2 : ℝ) ^ (6 * M_eff) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hN_pos : 0 < N := by
    refine Nat.floor_pos.mpr (by linarith)
  let c0 : ℝ := (N : ℝ) / (M_pad : ℝ)
  have hc0_ub : c0 ≤ (2 : ℝ) ^ (-10 * M_eff) := by
    dsimp [c0]
    rw [show -10 * M_eff = -(10 * M_eff) by ring, Real.rpow_neg (by norm_num),
      div_le_iff₀ (by exact_mod_cast hMpad_pos)]
    have hfl : (N : ℝ) ≤ (M_pad : ℝ) / (2 : ℝ) ^ (10 * M_eff) := Nat.floor_le (by positivity)
    rw [div_eq_mul_inv, mul_comm] at hfl
    exact hfl
  have hc0_lb : (1 / 2 : ℝ) * (2 : ℝ) ^ (-10 * M_eff) ≤ c0 := by
    dsimp [c0]
    rw [le_div_iff₀ (by exact_mod_cast hMpad_pos)]
    have hfl : (M_pad : ℝ) / (2 : ℝ) ^ (10 * M_eff) - 1 < (N : ℝ) := Nat.sub_one_lt_floor _
    have hhalf : (1 / 2 : ℝ) * ((M_pad : ℝ) / (2 : ℝ) ^ (10 * M_eff)) ≤
        (M_pad : ℝ) / (2 : ℝ) ^ (10 * M_eff) - 1 := by linarith
    have hrew : (1 / 2 : ℝ) * (2 : ℝ) ^ (-10 * M_eff) * (M_pad : ℝ) =
        (1 / 2 : ℝ) * ((M_pad : ℝ) / (2 : ℝ) ^ (10 * M_eff)) := by
      rw [show -10 * M_eff = -(10 * M_eff) by ring, Real.rpow_neg (by norm_num), div_eq_mul_inv]
      ring
    linarith
  have hH_pos : 0 < H := by dsimp [H]; omega
  have hH_ge : (2 : ℝ) ^ (10 * M_eff + 5 * t + 12) ≤ (H : ℝ) := by
    dsimp [H]; push_cast; linarith [Nat.le_ceil ((2 : ℝ) ^ (10 * M_eff + 5 * t + 12))]
  -- Step 2: Threshold couplings for `ρ_A`, `ρ_B`, `η_A`, `η_B`.
  let tA : (X ⊕ Y) × Transcript M → ℝ := fun u =>
    match u.1 with
    | Sum.inl x => bravP1 p x u.2
    | Sum.inr y => min 1 ((2 : ℝ) ^ L * bravP1B p y u.2)
  have htA : ∀ u, 0 ≤ tA u ∧ tA u ≤ 1 := fun ⟨s, m⟩ => by
    cases s with
    | inl x => exact bravP1_bounds p x m
    | inr y => exact ⟨le_min zero_le_one (mul_nonneg (by positivity) (bravP1B_bounds p y m).1),
        min_le_left _ _⟩
  obtain ⟨Ω_A, instFΩA, ν_A, accA, haccA_1, haccA_2⟩ := exists_exact_threshold_pmf tA htA
  let tB : (X ⊕ Y) × Transcript M → ℝ := fun u =>
    match u.1 with
    | Sum.inl x => min 1 ((2 : ℝ) ^ L * bravP2A p x u.2)
    | Sum.inr y => bravP2 p y u.2
  have htB : ∀ u, 0 ≤ tB u ∧ tB u ≤ 1 := fun ⟨s, m⟩ => by
    cases s with
    | inl x => exact ⟨le_min zero_le_one (mul_nonneg (by positivity) (bravP2A_bounds p x m).1),
        min_le_left _ _⟩
    | inr y => exact bravP2_bounds p y m
  obtain ⟨Ω_B, instFΩB, ν_B, accB, haccB_1, haccB_2⟩ := exists_exact_threshold_pmf tB htB
  let tηA : X × Transcript M → ℝ := fun u =>
    if 0 < g₁ u.1 u.2 then g₁ u.1 u.2 * (2 : ℝ) ^ (-(Int.ceil (Real.logb 2 (g₁ u.1 u.2)) : ℝ))
    else 0
  have htηA : ∀ u, 0 ≤ tηA u ∧ tηA u ≤ 1 := fun ⟨x, m⟩ => by
    dsimp [tηA]; split_ifs with hv
    · refine ⟨by positivity, ?_⟩
      have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (Int.le_ceil (Real.logb 2 (g₁ x m)))
      rw [Real.rpow_logb (by norm_num) (by norm_num) hv] at hpow
      rw [Real.rpow_neg (by norm_num),
        mul_inv_le_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)]
      linarith
    · exact ⟨le_rfl, zero_le_one⟩
  obtain ⟨Ω_ηA, instFΩηA, ν_ηA, accηA, haccηA_prob, _⟩ := exists_exact_threshold_pmf tηA htηA
  -- Finite hash domain bound `B` covering all `⌈log₂ g₁(x,m)⌉` and `candZ (g₂ y m) K_ratio`.
  let fB : X × Y × Transcript M → ℕ := fun u =>
    Int.natAbs (Int.ceil (Real.logb 2 (g₁ u.1 u.2.2))) +
    Int.natAbs (Int.floor (-Real.logb 2 (g₂ u.2.1 u.2.2) - K_ratio)) +
    Int.natAbs (Int.ceil (-Real.logb 2 (g₂ u.2.1 u.2.2) + K_ratio))
  let B : ℕ := (Finset.univ.image fB).sup id
  have hB_g1 : ∀ x y m, -(B : ℤ) ≤ Int.ceil (Real.logb 2 (g₁ x m)) ∧
      Int.ceil (Real.logb 2 (g₁ x m)) ≤ (B : ℤ) := fun x y m => by
    have h2 := Finset.le_sup (f := id) (Finset.mem_image_of_mem fB (Finset.mem_univ (x, y, m)))
    have hle : Int.natAbs (Int.ceil (Real.logb 2 (g₁ x m))) ≤ B := by dsimp [B, fB] at h2 ⊢; omega
    omega
  have hB_cand : ∀ x y m, ∀ z ∈ candZ (g₂ y m) K_ratio, -(B : ℤ) ≤ z ∧ z ≤ (B : ℤ) :=
    fun x y m z hz => by
      rw [mem_candZ_iff] at hz
      have h2 := Finset.le_sup (f := id) (Finset.mem_image_of_mem fB (Finset.mem_univ (x, y, m)))
      have hb1 : Int.natAbs (Int.floor (-Real.logb 2 (g₂ y m) - K_ratio)) ≤ B := by
        dsimp [B, fB] at h2 ⊢; omega
      have hb2 : Int.natAbs (Int.ceil (-Real.logb 2 (g₂ y m) + K_ratio)) ≤ B := by
        dsimp [B, fB] at h2 ⊢; omega
      omega
  let toIntB : Fin (2 * B + 1) → ℤ := fun k => (k.val : ℤ) - (B : ℤ)
  let fromIntB : ℤ → Fin (2 * B + 1) := fun z =>
    ⟨Int.toNat (min (max (z + (B : ℤ)) 0) (2 * (B : ℤ))), by omega⟩
  have htoFromB : ∀ z : ℤ, -(B : ℤ) ≤ z → z ≤ (B : ℤ) → toIntB (fromIntB z) = z := by
    intro z hz1 hz2; dsimp [toIntB, fromIntB]; omega
  let tηB : (Y × Transcript M) × ℤ → ℝ := fun u =>
    if 0 < g₂ u.1.1 u.1.2 then
      min 1 (g₂ u.1.1 u.1.2 * (2 : ℝ) ^ ((u.2 : ℝ) - K_ratio))
    else 0
  have htηB_fin : ∀ u : (Y × Transcript M) × Fin (2 * B + 1),
      0 ≤ tηB (u.1, toIntB u.2) ∧ tηB (u.1, toIntB u.2) ≤ 1 := fun ⟨⟨y, m⟩, k⟩ => by
    dsimp [tηB]; split_ifs with hv
    · exact ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩
    · exact ⟨le_rfl, zero_le_one⟩
  obtain ⟨Ω_ηB, instFΩηB, ν_ηB, accηB_fin, haccηB_fin_prob, _⟩ :=
    exists_exact_threshold_pmf
      (fun u : (Y × Transcript M) × Fin (2 * B + 1) => tηB (u.1, toIntB u.2)) htηB_fin
  let accηB : (Y × Transcript M) × ℤ → Ω_ηB → Bool := fun u ω => accηB_fin (u.1, fromIntB u.2) ω
  have haccηB_prob : ∀ u, -(B : ℤ) ≤ u.2 → u.2 ≤ (B : ℤ) →
      ∑ ω : Ω_ηB, (if accηB u ω then (ν_ηB ω).toReal else 0) = tηB u := by
    intro u hu1 hu2
    simpa [accηB, htoFromB u.2 hu1 hu2] using haccηB_fin_prob (u.1, fromIntB u.2)
  -- Step 3: Public-coin space `Ω = (Fin N → Cell) × Ω_ηA × Ω_ηB × HashH × HashT`.
  let Cell := Transcript M × Fin K_pad × Ω_A × Ω_B
  let νCell : PMF Cell :=
    pmfProd (PMF.uniformOfFintype (Transcript M))
      (pmfProd (@PMF.uniformOfFintype (Fin K_pad) _ ⟨⟨0, hKpad_pos⟩⟩) (pmfProd ν_A ν_B))
  let νSeq : PMF (Fin N → Cell) := PMF.pi (fun _ : Fin N => νCell)
  let HashH := Fin (2 * B + 1) → Fin H
  let HashT := Fin N → Fin H
  let νH : PMF HashH := @PMF.uniformOfFintype HashH _ ⟨fun _ => ⟨0, hH_pos⟩⟩
  let νT : PMF HashT := @PMF.uniformOfFintype HashT _ ⟨fun _ => ⟨0, hH_pos⟩⟩
  let Ω := (Fin N → Cell) × Ω_ηA × Ω_ηB × HashH × HashT
  let ν : PMF Ω := pmfProd νSeq (pmfProd ν_ηA (pmfProd ν_ηB (pmfProd νH νT)))
  -- Alice and Bob acceptance predicates on a single cell and first-index selectors.
  let cellA : X → Cell → Bool := fun x c =>
    decide (c.2.1.val = 0) && accA (Sum.inl x, c.1) c.2.2.1 && accB (Sum.inl x, c.1) c.2.2.2
  let cellB : Y → Cell → Bool := fun y c =>
    decide (c.2.1.val = 0) && accA (Sum.inr y, c.1) c.2.2.1 && accB (Sum.inr y, c.1) c.2.2.2
  let idxA : X → (Fin N → Cell) → Option (Fin N) := fun x s => firstTrue N (fun i => cellA x (s i))
  let idxB : Y → (Fin N → Cell) → Option (Fin N) := fun y s => firstTrue N (fun i => cellB y (s i))
  -- Alice's message and Bob's output option.
  let aliceMsg : X → Ω → Option (Fin H × Fin H) := fun x ω =>
    match idxA x ω.1 with
    | none => none
    | some ia =>
      let m := (ω.1 ia).1
      if 0 < g₁ x m ∧ accηA (x, m) ω.2.1 = true then
        some (ω.2.2.2.2 ia, evalHash hH_pos ω.2.2.2.1 (Int.ceil (Real.logb 2 (g₁ x m))))
      else none
  let bobCheck : Y → Ω → Option (Fin H × Fin H) → Option Bool := fun y ω msg =>
    match msg, idxB y ω.1 with
    | some (ti, hv), some ib =>
      if ω.2.2.2.2 ib = ti then
        let m := (ω.1 ib).1
        if 0 < g₂ y m then
          let cands := (candZ (g₂ y m) K_ratio).filter fun (z : ℤ) =>
            |(z : ℝ) + Real.logb 2 (g₂ y m)| ≤ K_ratio ∧ evalHash hH_pos ω.2.2.2.1 z = hv
          if hcard : cands.card = 1 then
            let z0 := cands.min' (Finset.card_pos.mp (by omega))
            if accηB ((y, m), z0) ω.2.2.1 = true then
              some (decide (condAdv q f m < 0))
            else none
          else none
        else none
      else none
    | _, _ => none
  let outOpt : X → Y → Ω → Option Bool := fun x y ω => bobCheck y ω (aliceMsg x ω)
  -- Step 4: Two-round deterministic protocol `detProto ω b_rand` and public-coin `π`.
  let EncMsg : Option (Fin H × Fin H) → Fin (H * H + 1) := fun o =>
    match o with
    | none => ⟨0, by omega⟩
    | some (a, b) => ⟨a.val * H + b.val + 1, by
        have ha := a.isLt; have hb := b.isLt
        have : a.val * H + H ≤ H * H := by
          calc a.val * H + H = (a.val + 1) * H := by ring
            _ ≤ H * H := Nat.mul_le_mul_right H (by omega)
        omega⟩
  let DecMsg : Fin (H * H + 1) → Option (Fin H × Fin H) := fun k =>
    if h : k.val = 0 then none
    else some (⟨(k.val - 1) / H, Nat.div_lt_of_lt_mul (by omega)⟩,
               ⟨(k.val - 1) % H, Nat.mod_lt _ hH_pos⟩)
  have hDecEnc : ∀ o, DecMsg (EncMsg o) = o := fun o => by
    cases o with
    | none => simp [EncMsg, DecMsg]
    | some p =>
      rcases p with ⟨a, b⟩
      have ha := a.isLt; have hb := b.isLt
      simp only [EncMsg, DecMsg, show a.val * H + b.val + 1 ≠ 0 by omega, ↓reduceDIte,
        Nat.add_sub_cancel, Option.some.injEq, Prod.mk.injEq]
      constructor
      · refine Fin.ext ?_
        dsimp only
        rw [show a.val * H + b.val = H * a.val + b.val by ring, Nat.mul_add_div hH_pos,
          Nat.div_eq_of_lt hb, add_zero]
      · refine Fin.ext ?_
        dsimp only
        rw [show a.val * H + b.val = H * a.val + b.val by ring, Nat.mul_add_mod,
          Nat.mod_eq_of_lt hb]
  let EncB : Option Bool → Fin 3 := fun o =>
    match o with | none => ⟨0, by omega⟩ | some false => ⟨1, by omega⟩ | some true => ⟨2, by omega⟩
  let DecB : Fin 3 → Option Bool := fun k =>
    if k.val = 0 then none else if k.val = 1 then some false else some true
  have hDecEncB : ∀ o, DecB (EncB o) = o := fun o => by
    cases o with
    | none => simp [EncB, DecB]
    | some b => cases b <;> simp [EncB, DecB]
  let detProto : Ω → Bool → Protocol X Y Bool := fun ω b_rand =>
    aliceSendFin (by omega : 0 < H * H + 1)
      (fun x => EncMsg (aliceMsg x ω))
      (fun code =>
        bobSendFin (by norm_num : 0 < 3)
          (fun y => EncB (bobCheck y ω (DecMsg code)))
          (fun cOut => Protocol.output ((DecB cOut).getD b_rand)))
  let π : PublicCoin X Y Bool :=
    (pmfProd ν (PMF.uniformOfFintype Bool)).map fun z => detProto z.1 z.2
  -- Communication cost bound: `π.depth ≤ (30 * α + 550) * I`.
  have hπ_cost : PublicCoinHasCost π ((30 * α + 550) * I) := by
    intro pr hpr
    rw [PMF.mem_support_map_iff] at hpr
    obtain ⟨⟨ω, b_rand⟩, _, rfl⟩ := hpr
    have hdepth : (detProto ω b_rand).depth ≤ Nat.clog 2 (H * H + 1) + 2 := by
      refine (depth_aliceSendFin_le _ _ _ (d := 2) fun _ => ?_).trans (by rfl)
      refine (depth_bobSendFin_le _ _ _ (d := 0) fun _ => by simp).trans ?_
      have : Nat.clog 2 3 = 2 := by decide
      omega
    have hH_def : (H : ℝ) < (2 : ℝ) ^ (10 * M_eff + 5 * t + 12) + 2 := by
      dsimp [H]; push_cast
      linarith [Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (2 : ℝ) ^ (10 * M_eff + 5 * t + 12) by
        positivity)]
    exact braverman_depth_bound hI ht_ge ht_le hMeff_ge hMeff_le hH_def hdepth
  -- Step 5: Exact advantage formula via `protoAdvDist_of_abort_protocol`.
  have hrun : ∀ x y ω b_rand,
      (detProto ω b_rand).run x y =
        if (outOpt x y ω).isSome then (outOpt x y ω).getD false else b_rand := by
    intro x y ω b_rand
    dsimp [detProto, outOpt]
    rw [run_aliceSendFin, hDecEnc, run_bobSendFin, hDecEncB, Protocol.run_output]
    have hget : ∀ o : Option Bool, o.getD b_rand = if o.isSome then o.getD false else b_rand :=
      fun o => by cases o <;> simp
    exact hget _
  have hadv_eq : protoAdvDist π (margXY p) f =
      ∑ xy : X × Y, (margXY p xy).toReal *
        ∑ ω : Ω, (ν ω).toReal *
          (if (outOpt xy.1 xy.2 ω).isSome then
            boolSign (xor ((outOpt xy.1 xy.2 ω).getD false) (f xy.1 xy.2))
           else 0) :=
    protoAdvDist_of_abort_protocol (margXY p) ν f (fun x y ω => (outOpt x y ω).isSome)
      (fun x y ω => (outOpt x y ω).getD false) detProto hrun
  -- Events `E, G, Q, Z, Good`.
  let evE : X → Y → Ω → Prop := fun x y ω => ∃ i : Fin N, idxA x ω.1 = some i ∧ idxB y ω.1 = some i
  let evG : X → Y → Ω → Prop := fun x y ω => (outOpt x y ω).isSome
  let evQ : X → Y → Ω → Prop := fun x y ω =>
    ∃ i : Fin N, idxA x ω.1 = some i ∧
      let m := (ω.1 i).1
      0 < g₁ x m ∧ 0 < g₂ y m ∧
      accηA (x, m) ω.2.1 = true ∧
      accηB ((y, m), Int.ceil (Real.logb 2 (g₁ x m))) ω.2.2.1 = true
  let evZ : X → Y → Ω → Prop := fun x y ω =>
    ∃ i : Fin N, idxA x ω.1 = some i ∧
      let m := (ω.1 i).1
      ∀ z ∈ candZ (g₂ y m) K_ratio, |(z : ℝ) + Real.logb 2 (g₂ y m)| ≤ K_ratio →
        z ≠ Int.ceil (Real.logb 2 (g₁ x m)) →
        evalHash hH_pos ω.2.2.2.1 z ≠ evalHash hH_pos ω.2.2.2.1 (Int.ceil (Real.logb 2 (g₁ x m)))
  let evGood : X → Y → Ω → Prop := fun x y ω =>
    evE x y ω ∧ evQ x y ω ∧ evZ x y ω ∧
      ∃ i : Fin N, idxA x ω.1 = some i ∧ (x, y, (ω.1 i).1) ∈ setS g₁ g₂ I Mval K ∩ q.support
  -- On `evGood`, `outOpt x y ω = some (decide (condAdv q f m < 0))`.
  have hGood_ok : ∀ x y ω, evGood x y ω →
      ∃ i : Fin N, idxA x ω.1 = some i ∧
        outOpt x y ω = some (decide (condAdv q f (ω.1 i).1 < 0)) := by
    rintro x y ω ⟨⟨i, hiA, hiB⟩, ⟨iQ, hiAQ, hg1, hg2, hηA, hηB⟩, ⟨iZ, hiAZ, hZ⟩,
      ⟨iS, hiAS, hS, _⟩⟩
    have hiQ_eq : iQ = i := Option.some.inj (hiAQ.symm.trans hiA)
    have hiZ_eq : iZ = i := Option.some.inj (hiAZ.symm.trans hiA)
    have hiS_eq : iS = i := Option.some.inj (hiAS.symm.trans hiA)
    subst iQ iZ iS
    refine ⟨i, hiA, ?_⟩
    set m := (ω.1 i).1
    have hmsg : aliceMsg x ω = some (ω.2.2.2.2 i,
        evalHash hH_pos ω.2.2.2.1 (Int.ceil (Real.logb 2 (g₁ x m)))) := by
      simp [aliceMsg, hiA, hg1, hηA, m]
    dsimp only [outOpt, bobCheck]
    rw [hmsg, hiB]
    simp only [↓reduceIte]
    set z1 : ℤ := Int.ceil (Real.logb 2 (g₁ x m))
    have hz1_in : |(z1 : ℝ) + Real.logb 2 (g₂ y m)| ≤ K_ratio := by
      have hKr : K_ratio = 3 * (Mval + K * I) / I := by dsimp [K_ratio, t, M_eff]; ring
      rw [hKr]; exact hS
    have hcands : ((candZ (g₂ y m) K_ratio).filter fun (z : ℤ) =>
        |(z : ℝ) + Real.logb 2 (g₂ y m)| ≤ K_ratio ∧
        evalHash hH_pos ω.2.2.2.1 z = evalHash hH_pos ω.2.2.2.1 z1) = {z1} := by
      ext z; simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hz_c, hz_b, hz_h⟩
        by_contra hne
        exact hZ z hz_c hz_b hne hz_h
      · rintro rfl; exact ⟨abs_le_implies_mem_candZ hz1_in, hz1_in, rfl⟩
    have hcard1 : ((candZ (g₂ y m) K_ratio).filter fun (z : ℤ) =>
        |(z : ℝ) + Real.logb 2 (g₂ y m)| ≤ K_ratio ∧
        evalHash hH_pos ω.2.2.2.1 z = evalHash hH_pos ω.2.2.2.1 z1).card = 1 := by
      rw [hcands, Finset.card_singleton]
    dsimp only [m, z1] at hg2 hηB hcands hcard1 ⊢
    simp only [hg2, ↓reduceIte, hcard1, ↓reduceDIte]
    have hmin : ((candZ (g₂ y (ω.1 i).1) K_ratio).filter fun (z : ℤ) =>
        |(z : ℝ) + Real.logb 2 (g₂ y (ω.1 i).1)| ≤ K_ratio ∧
        evalHash hH_pos ω.2.2.2.1 z = evalHash hH_pos ω.2.2.2.1
          (Int.ceil (Real.logb 2 (g₁ x (ω.1 i).1)))).min' (Finset.card_pos.mp (by omega)) =
        Int.ceil (Real.logb 2 (g₁ x (ω.1 i).1)) := by
      simp only [hcands, Finset.min'_singleton]
    rw [hmin]; simp only [hηB, ↓reduceIte]
  -- Helper: single-cell probability of `cellA ∧ cellB ∧ c.1 = m`.
  have hcell_and : ∀ (x : X) (y : Y) (m : Transcript M),
      (∑ c : Cell, if cellA x c = true ∧ cellB y c = true ∧ c.1 = m then (νCell c).toReal else 0) =
      (1 / (M_pad : ℝ)) * min (bravP1 p x m) (min 1 ((2 : ℝ) ^ L * bravP1B p y m)) *
        min (min 1 ((2 : ℝ) ^ L * bravP2A p x m)) (bravP2 p y m) := by
    intro x y m
    dsimp only [Cell, νCell, cellA, cellB]
    simp_rw [pmfProd_apply, ENNReal.toReal_mul, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single m]
    · rw [Finset.sum_eq_single (⟨0, hKpad_pos⟩ : Fin K_pad)]
      · simp only [decide_true, Bool.true_and, Bool.and_eq_true, and_true]
        have hsplit : (∑ a : Ω_A, ∑ b : Ω_B,
            if (accA (Sum.inl x, m) a = true ∧ accB (Sum.inl x, m) b = true) ∧
                (accA (Sum.inr y, m) a = true ∧ accB (Sum.inr y, m) b = true) then
              (PMF.uniformOfFintype (Transcript M) m).toReal *
                ((@PMF.uniformOfFintype (Fin K_pad) _ ⟨⟨0, hKpad_pos⟩⟩ ⟨0, hKpad_pos⟩).toReal *
                 ((ν_A a).toReal * (ν_B b).toReal)) else 0) =
            ((PMF.uniformOfFintype (Transcript M) m).toReal *
              (@PMF.uniformOfFintype (Fin K_pad) _ ⟨⟨0, hKpad_pos⟩⟩ ⟨0, hKpad_pos⟩).toReal) *
            (∑ a : Ω_A, if accA (Sum.inl x, m) a = true ∧ accA (Sum.inr y, m) a = true then
              (ν_A a).toReal else 0) *
            (∑ b : Ω_B, if accB (Sum.inl x, m) b = true ∧ accB (Sum.inr y, m) b = true then
              (ν_B b).toReal else 0) := by
          simp_rw [show ∀ (a : Ω_A) (b : Ω_B),
              (if (accA (Sum.inl x, m) a = true ∧ accB (Sum.inl x, m) b = true) ∧
                  (accA (Sum.inr y, m) a = true ∧ accB (Sum.inr y, m) b = true) then
                (PMF.uniformOfFintype (Transcript M) m).toReal *
                  ((@PMF.uniformOfFintype (Fin K_pad) _ ⟨⟨0, hKpad_pos⟩⟩ ⟨0, hKpad_pos⟩).toReal *
                   ((ν_A a).toReal * (ν_B b).toReal)) else 0) =
              ((PMF.uniformOfFintype (Transcript M) m).toReal *
                (@PMF.uniformOfFintype (Fin K_pad) _ ⟨⟨0, hKpad_pos⟩⟩ ⟨0, hKpad_pos⟩).toReal) *
              ((if accA (Sum.inl x, m) a = true ∧ accA (Sum.inr y, m) a = true then
                (ν_A a).toReal else 0) *
               (if accB (Sum.inl x, m) b = true ∧ accB (Sum.inr y, m) b = true then
                (ν_B b).toReal else 0)) by
            intro a b
            by_cases h1 : accA (Sum.inl x, m) a = true ∧ accA (Sum.inr y, m) a = true <;>
              by_cases h2 : accB (Sum.inl x, m) b = true ∧ accB (Sum.inr y, m) b = true
            · simp only [h1.1, h1.2, h2.1, h2.2, and_self, ↓reduceIte]; ring
            · have hn : ¬((accA (Sum.inl x, m) a = true ∧ accB (Sum.inl x, m) b = true) ∧
                  (accA (Sum.inr y, m) a = true ∧ accB (Sum.inr y, m) b = true)) :=
                fun hc => h2 ⟨hc.1.2, hc.2.2⟩
              simp only [hn, h2, ↓reduceIte, mul_zero]
            all_goals
              have hn : ¬((accA (Sum.inl x, m) a = true ∧ accB (Sum.inl x, m) b = true) ∧
                  (accA (Sum.inr y, m) a = true ∧ accB (Sum.inr y, m) b = true)) :=
                fun hc => h1 ⟨hc.1.1, hc.2.1⟩
              simp only [hn, h1, ↓reduceIte, zero_mul, mul_zero]]
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
        rw [hsplit, exact_threshold_and_prob tA ν_A accA haccA_1 haccA_2,
          exact_threshold_and_prob tB ν_B accB haccB_1 haccB_2]
        simp only [tA, tB, PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
          ENNReal.toReal_natCast, Fintype.card_fin, M_pad, Nat.cast_mul]
        congr 2; ring
      · intro k _ hk
        have hk0 : k.val ≠ 0 := fun h => hk (Fin.ext h)
        exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hk0]
      · intro hc; exact absurd (Finset.mem_univ _) hc
    · intro m' _ hm'
      exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => by simp [hm']
    · intro hc; exact absurd (Finset.mem_univ _) hc
  have hcell_and_le : ∀ x y m,
      (∑ c : Cell, if cellA x c = true ∧ cellB y c = true ∧ c.1 = m then (νCell c).toReal else 0) ≤
      (1 / (M_pad : ℝ)) * (bravP1 p x m * bravP2 p y m) := by
    intro x y m; rw [hcell_and]
    have h1 : min (bravP1 p x m) (min 1 ((2 : ℝ) ^ L * bravP1B p y m)) ≤ bravP1 p x m :=
      min_le_left _ _
    have h2 : min (min 1 ((2 : ℝ) ^ L * bravP2A p x m)) (bravP2 p y m) ≤ bravP2 p y m :=
      min_le_right _ _
    have h1n : 0 ≤ min (bravP1 p x m) (min 1 ((2 : ℝ) ^ L * bravP1B p y m)) :=
      le_min (bravP1_bounds p x m).1
        (le_min zero_le_one (mul_nonneg (by positivity) (bravP1B_bounds p y m).1))
    have h2n : 0 ≤ min (min 1 ((2 : ℝ) ^ L * bravP2A p x m)) (bravP2 p y m) :=
      le_min (le_min zero_le_one (mul_nonneg (by positivity) (bravP2A_bounds p x m).1))
        (bravP2_bounds p y m).1
    have hmul := mul_le_mul h1 h2 h2n (bravP1_bounds p x m).1
    calc
      _ = (1 / (M_pad : ℝ)) * (min (bravP1 p x m) (min 1 ((2 : ℝ) ^ L * bravP1B p y m)) *
            min (min 1 ((2 : ℝ) ^ L * bravP2A p x m)) (bravP2 p y m)) := by ring
      _ ≤ (1 / (M_pad : ℝ)) * (bravP1 p x m * bravP2 p y m) :=
        mul_le_mul_of_nonneg_left hmul (by positivity)
  -- Helper: single-cell probability of `cellA x c = true` and `cellB y c = true`.
  have hcellA_le : ∀ x, 0 < (margX p x).toReal →
      (∑ c : Cell, if cellA x c = true then (νCell c).toReal else 0) ≤
      (2 : ℝ) ^ L / (M_pad : ℝ) := by
    intro x hx
    dsimp only [Cell, νCell, cellA]
    simp_rw [pmfProd_apply, ENNReal.toReal_mul, Fintype.sum_prod_type]
    have hstep : ∀ m : Transcript M,
        (∑ k : Fin K_pad, ∑ a : Ω_A, ∑ b : Ω_B,
          if (decide (k.val = 0) && accA (Sum.inl x, m) a && accB (Sum.inl x, m) b) = true then
            (PMF.uniformOfFintype (Transcript M) m).toReal *
              ((@PMF.uniformOfFintype (Fin K_pad) _ ⟨⟨0, hKpad_pos⟩⟩ k).toReal *
               ((ν_A a).toReal * (ν_B b).toReal)) else 0) =
        (1 / (M_pad : ℝ)) * (bravP1 p x m * min 1 ((2 : ℝ) ^ L * bravP2A p x m)) := fun m => by
      rw [Finset.sum_eq_single (⟨0, hKpad_pos⟩ : Fin K_pad)]
      · simp only [decide_true]
        have hsp : (∑ a : Ω_A, ∑ b : Ω_B,
            if (true && accA (Sum.inl x, m) a && accB (Sum.inl x, m) b) = true then
              (PMF.uniformOfFintype (Transcript M) m).toReal *
                ((@PMF.uniformOfFintype (Fin K_pad) _ ⟨⟨0, hKpad_pos⟩⟩ ⟨0, hKpad_pos⟩).toReal *
                 ((ν_A a).toReal * (ν_B b).toReal)) else 0) =
            ((PMF.uniformOfFintype (Transcript M) m).toReal *
              (@PMF.uniformOfFintype (Fin K_pad) _ ⟨⟨0, hKpad_pos⟩⟩ ⟨0, hKpad_pos⟩).toReal) *
            ((∑ a : Ω_A, if accA (Sum.inl x, m) a = true then (ν_A a).toReal else 0) *
             (∑ b : Ω_B, if accB (Sum.inl x, m) b = true then (ν_B b).toReal else 0)) := by
          simp_rw [show ∀ (a : Ω_A) (b : Ω_B),
              (if (true && accA (Sum.inl x, m) a && accB (Sum.inl x, m) b) = true then
                (PMF.uniformOfFintype (Transcript M) m).toReal *
                  ((@PMF.uniformOfFintype (Fin K_pad) _ ⟨⟨0, hKpad_pos⟩⟩ ⟨0, hKpad_pos⟩).toReal *
                   ((ν_A a).toReal * (ν_B b).toReal)) else 0) =
              ((PMF.uniformOfFintype (Transcript M) m).toReal *
                (@PMF.uniformOfFintype (Fin K_pad) _ ⟨⟨0, hKpad_pos⟩⟩ ⟨0, hKpad_pos⟩).toReal) *
              ((if accA (Sum.inl x, m) a = true then (ν_A a).toReal else 0) *
               (if accB (Sum.inl x, m) b = true then (ν_B b).toReal else 0)) by
            intro a b
            by_cases ha : accA (Sum.inl x, m) a = true <;>
              by_cases hb : accB (Sum.inl x, m) b = true <;> simp [ha, hb]; ring]
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        rw [hsp, haccA_1, haccB_1]
        simp only [tA, tB, PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
          ENNReal.toReal_natCast, Fintype.card_fin, M_pad, Nat.cast_mul]
        congr 1; ring
      · intro k _ hk
        have hk0 : k.val ≠ 0 := fun h => hk (Fin.ext h)
        exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hk0]
      · intro hc; exact absurd (Finset.mem_univ _) hc
    simp_rw [hstep, ← Finset.mul_sum]
    calc
      (1 / (M_pad : ℝ)) * ∑ m : Transcript M, bravP1 p x m * min 1 ((2 : ℝ) ^ L * bravP2A p x m) ≤
          (1 / (M_pad : ℝ)) * ∑ m : Transcript M, (2 : ℝ) ^ L * (bravP1 p x m * bravP2A p x m) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => ?_) (by positivity)
        have := mul_le_mul_of_nonneg_left (min_le_right 1 ((2 : ℝ) ^ L * bravP2A p x m))
          (bravP1_bounds p x m).1
        linarith
      _ = ((2 : ℝ) ^ L / (M_pad : ℝ)) * ∑ m : Transcript M, (margXM p (x, m)).toReal /
            (margX p x).toReal := by
        rw [← Finset.mul_sum]; simp_rw [bravP1_mul_P2A hp x _ hx]; ring
      _ = (2 : ℝ) ^ L / (M_pad : ℝ) := by
        rw [← Finset.sum_div]
        have hsum_xm : ∑ m : Transcript M, (margXM p (x, m)).toReal = (margX p x).toReal := by
          rw [margX_eq_map, PMF.map_apply_toReal]; simp_rw [margXM_eq_map, PMF.map_apply_toReal]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
          by_cases hu : x = u.1
          · simp only [hu, ↓reduceIte]; rw [Finset.sum_eq_single u.2.2]
            · simp
            · intro m' _ hm'; simp [hm']
            · intro hc; exact absurd (Finset.mem_univ _) hc
          · simp only [hu, ↓reduceIte]
            exact Finset.sum_eq_zero fun m' _ => by
              simp only [Prod.mk.injEq, hu, false_and, ↓reduceIte]
        rw [hsum_xm, div_self hx.ne', mul_one]
  have hcellB_le : ∀ y, 0 < (margY p y).toReal →
      (∑ c : Cell, if cellB y c = true then (νCell c).toReal else 0) ≤
      (2 : ℝ) ^ L / (M_pad : ℝ) := by
    intro y hy
    dsimp only [Cell, νCell, cellB]
    simp_rw [pmfProd_apply, ENNReal.toReal_mul, Fintype.sum_prod_type]
    have hstep : ∀ m : Transcript M,
        (∑ k : Fin K_pad, ∑ a : Ω_A, ∑ b : Ω_B,
          if (decide (k.val = 0) && accA (Sum.inr y, m) a && accB (Sum.inr y, m) b) = true then
            (PMF.uniformOfFintype (Transcript M) m).toReal *
              ((@PMF.uniformOfFintype (Fin K_pad) _ ⟨⟨0, hKpad_pos⟩⟩ k).toReal *
               ((ν_A a).toReal * (ν_B b).toReal)) else 0) =
        (1 / (M_pad : ℝ)) * (min 1 ((2 : ℝ) ^ L * bravP1B p y m) * bravP2 p y m) := fun m => by
      rw [Finset.sum_eq_single (⟨0, hKpad_pos⟩ : Fin K_pad)]
      · simp only [decide_true]
        have hsp : (∑ a : Ω_A, ∑ b : Ω_B,
            if (true && accA (Sum.inr y, m) a && accB (Sum.inr y, m) b) = true then
              (PMF.uniformOfFintype (Transcript M) m).toReal *
                ((@PMF.uniformOfFintype (Fin K_pad) _ ⟨⟨0, hKpad_pos⟩⟩ ⟨0, hKpad_pos⟩).toReal *
                 ((ν_A a).toReal * (ν_B b).toReal)) else 0) =
            ((PMF.uniformOfFintype (Transcript M) m).toReal *
              (@PMF.uniformOfFintype (Fin K_pad) _ ⟨⟨0, hKpad_pos⟩⟩ ⟨0, hKpad_pos⟩).toReal) *
            ((∑ a : Ω_A, if accA (Sum.inr y, m) a = true then (ν_A a).toReal else 0) *
             (∑ b : Ω_B, if accB (Sum.inr y, m) b = true then (ν_B b).toReal else 0)) := by
          simp_rw [show ∀ (a : Ω_A) (b : Ω_B),
              (if (true && accA (Sum.inr y, m) a && accB (Sum.inr y, m) b) = true then
                (PMF.uniformOfFintype (Transcript M) m).toReal *
                  ((@PMF.uniformOfFintype (Fin K_pad) _ ⟨⟨0, hKpad_pos⟩⟩ ⟨0, hKpad_pos⟩).toReal *
                   ((ν_A a).toReal * (ν_B b).toReal)) else 0) =
              ((PMF.uniformOfFintype (Transcript M) m).toReal *
                (@PMF.uniformOfFintype (Fin K_pad) _ ⟨⟨0, hKpad_pos⟩⟩ ⟨0, hKpad_pos⟩).toReal) *
              ((if accA (Sum.inr y, m) a = true then (ν_A a).toReal else 0) *
               (if accB (Sum.inr y, m) b = true then (ν_B b).toReal else 0)) by
            intro a b
            by_cases ha : accA (Sum.inr y, m) a = true <;>
              by_cases hb : accB (Sum.inr y, m) b = true <;> simp [ha, hb]; ring]
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        rw [hsp, haccA_1, haccB_1]
        simp only [tA, tB, PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
          ENNReal.toReal_natCast, Fintype.card_fin, M_pad, Nat.cast_mul]
        congr 1; ring
      · intro k _ hk
        have hk0 : k.val ≠ 0 := fun h => hk (Fin.ext h)
        exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hk0]
      · intro hc; exact absurd (Finset.mem_univ _) hc
    simp_rw [hstep, ← Finset.mul_sum]
    calc
      (1 / (M_pad : ℝ)) * ∑ m : Transcript M, min 1 ((2 : ℝ) ^ L * bravP1B p y m) * bravP2 p y m ≤
          (1 / (M_pad : ℝ)) * ∑ m : Transcript M, (2 : ℝ) ^ L * (bravP1B p y m * bravP2 p y m) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => ?_) (by positivity)
        have := mul_le_mul_of_nonneg_right (min_le_right 1 ((2 : ℝ) ^ L * bravP1B p y m))
          (bravP2_bounds p y m).1
        linarith
      _ = ((2 : ℝ) ^ L / (M_pad : ℝ)) * ∑ m : Transcript M, (margYM p (y, m)).toReal /
            (margY p y).toReal := by
        rw [← Finset.mul_sum]; simp_rw [bravP1B_mul_P2 hp y _ hy]; ring
      _ = (2 : ℝ) ^ L / (M_pad : ℝ) := by
        rw [← Finset.sum_div]
        have hsum_ym : ∑ m : Transcript M, (margYM p (y, m)).toReal = (margY p y).toReal := by
          rw [margY_eq_map, PMF.map_apply_toReal]; simp_rw [margYM_eq_map, PMF.map_apply_toReal]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
          by_cases hu : y = u.2.1
          · simp only [hu, ↓reduceIte]; rw [Finset.sum_eq_single u.2.2]
            · simp
            · intro m' _ hm'
              simp only [show (u.2.1, m') ≠ u.2 from fun h => hm' (congrArg Prod.snd h),
                ↓reduceIte]
            · intro hc; exact absurd (Finset.mem_univ _) hc
          · simp only [hu, ↓reduceIte]
            exact Finset.sum_eq_zero fun m' _ => by
              simp only [Prod.mk.injEq, hu, false_and, ↓reduceIte]
        rw [hsum_ym, div_self hy.ne', mul_one]
  -- Upper bound on bad event `G ∧ ¬Good`: `≤ (6 * t + 4) / H`.
  have hBad_le : ∑ xy : X × Y, (margXY p xy).toReal *
        ∑ ω : Ω, (ν ω).toReal * (if evG xy.1 xy.2 ω ∧ ¬evGood xy.1 xy.2 ω then (1 : ℝ) else 0) ≤
      (6 * t + 4) / (H : ℝ) := by
    have hper_xy : ∀ x y, 0 < (margXY p (x, y)).toReal →
        ∑ ω : Ω, (ν ω).toReal * (if evG x y ω ∧ ¬evGood x y ω then (1 : ℝ) else 0) ≤
          (6 * t + 4) / (H : ℝ) := by
      intro x y hxy_pos
      -- Split `G ∧ ¬Good` into 3 events:
      -- (1) `ia ≠ ib ∧ t(ib) = t(ia)` (prob `≤ 1 / H`),
      -- (2) `ia = ib` and `(x, y, m) ∉ p.support` (prob `= 0`),
      -- (3) `ia = ib` and hash collision of `h` on `candZ` (prob `≤ (6 * t + 3) / H`).
      have hbad_sub : ∀ ω : Ω, (evG x y ω ∧ ¬evGood x y ω) →
          (∃ ia ib : Fin N, idxA x ω.1 = some ia ∧ idxB y ω.1 = some ib ∧ ia ≠ ib ∧
            ω.2.2.2.2 ib = ω.2.2.2.2 ia) ∨
          (∃ i : Fin N, idxA x ω.1 = some i ∧ idxB y ω.1 = some i ∧
            (x, y, (ω.1 i).1) ∉ p.support) ∨
          (∃ i : Fin N, idxA x ω.1 = some i ∧
            ∃ z ∈ candZ (g₂ y (ω.1 i).1) K_ratio,
              z ≠ Int.ceil (Real.logb 2 (g₁ x (ω.1 i).1)) ∧
              evalHash hH_pos ω.2.2.2.1 z =
                evalHash hH_pos ω.2.2.2.1 (Int.ceil (Real.logb 2 (g₁ x (ω.1 i).1)))) := by
        rintro ω ⟨hG, hng⟩
        dsimp only [evG, outOpt, aliceMsg, bobCheck] at hG
        cases hA : idxA x ω.1 with
        | none => simp [hA] at hG
        | some ia =>
          cases hB : idxB y ω.1 with
          | none => simp [hA, hB] at hG
          | some ib =>
            simp only [hA, hB] at hG
            by_cases h1 : 0 < g₁ x (ω.1 ia).1 ∧ accηA (x, (ω.1 ia).1) ω.2.1 = true
            · simp only [h1, and_self, ↓reduceIte] at hG
              by_cases ht_eq : ω.2.2.2.2 ib = ω.2.2.2.2 ia
              · by_cases hi_eq : ia = ib
                · subst hi_eq
                  by_cases hpm : (x, y, (ω.1 ia).1) ∈ p.support
                  · right; right; refine ⟨ia, rfl, ?_⟩
                    simp only [↓reduceIte] at hG
                    by_cases hg2 : 0 < g₂ y (ω.1 ia).1
                    · simp only [hg2, ↓reduceIte] at hG
                      set cands := (candZ (g₂ y (ω.1 ia).1) K_ratio).filter fun (z : ℤ) =>
                        |(z : ℝ) + Real.logb 2 (g₂ y (ω.1 ia).1)| ≤ K_ratio ∧
                        evalHash hH_pos ω.2.2.2.1 z =
                          evalHash hH_pos ω.2.2.2.1 (Int.ceil (Real.logb 2 (g₁ x (ω.1 ia).1)))
                      by_cases hcard : cands.card = 1
                      · change (if hcard : cands.card = 1 then _ else none).isSome = true at hG
                        simp only [hcard, ↓reduceDIte] at hG
                        set z0 := cands.min' (Finset.card_pos.mp (by omega))
                        by_cases hηB : accηB ((y, (ω.1 ia).1), z0) ω.2.2.1 = true
                        · have hz0_mem : z0 ∈ cands := Finset.min'_mem _ _
                          have hfilt := Finset.mem_filter.mp hz0_mem
                          by_cases hz_eq : z0 = Int.ceil (Real.logb 2 (g₁ x (ω.1 ia).1))
                          · exfalso; apply hng
                            have hZ : ∀ z ∈ candZ (g₂ y (ω.1 ia).1) K_ratio,
                                |(z : ℝ) + Real.logb 2 (g₂ y (ω.1 ia).1)| ≤ K_ratio →
                                z ≠ Int.ceil (Real.logb 2 (g₁ x (ω.1 ia).1)) →
                                evalHash hH_pos ω.2.2.2.1 z ≠
                                  evalHash hH_pos ω.2.2.2.1
                                    (Int.ceil (Real.logb 2 (g₁ x (ω.1 ia).1))) := by
                              intro z hzc hzb hne hcol
                              have hz_in : z ∈ cands := Finset.mem_filter.mpr ⟨hzc, hzb, hcol⟩
                              obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard
                              have h1w : z = w := Finset.mem_singleton.mp (hw ▸ hz_in)
                              have h2w : z0 = w := Finset.mem_singleton.mp (hw ▸ hz0_mem)
                              exact hne (by rw [h1w, ← h2w, hz_eq])
                            have hS_mem : (x, y, (ω.1 ia).1) ∈ setS g₁ g₂ I Mval K := by
                              change |(Int.ceil (Real.logb 2 (g₁ x (ω.1 ia).1)) : ℝ) +
                                Real.logb 2 (g₂ y (ω.1 ia).1)| ≤ 3 * (Mval + K * I) / I
                              have hKeq : K_ratio = 3 * (Mval + K * I) / I := by
                                dsimp [K_ratio, t, M_eff]; ring
                              rw [← hKeq, ← hz_eq]; exact hfilt.2.1
                            have hq_mem : (x, y, (ω.1 ia).1) ∈ q.support :=
                              hfac_supp x y (ω.1 ia).1 hpm h1.1 hg2
                            exact ⟨⟨ia, hA, hB⟩, ⟨ia, hA, h1.1, hg2, h1.2, hz_eq ▸ hηB⟩,
                              ⟨ia, hA, hZ⟩, ⟨ia, hA, hS_mem, hq_mem⟩⟩
                          · exact ⟨z0, hfilt.1, hz_eq, hfilt.2.2⟩
                        · simp [hηB] at hG
                      · change (if hcard : cands.card = 1 then _ else none).isSome = true at hG
                        simp [hcard] at hG
                    · simp [hg2] at hG
                  · right; left; exact ⟨ia, rfl, rfl, hpm⟩
                · left; exact ⟨ia, ib, rfl, rfl, hi_eq, ht_eq⟩
              · simp [ht_eq] at hG
            · simp [h1] at hG
      -- Bound the 3 events separately.
      have hB1 : ∑ ω : Ω, (ν ω).toReal *
            (if ∃ ia ib : Fin N, idxA x ω.1 = some ia ∧ idxB y ω.1 = some ib ∧ ia ≠ ib ∧
              ω.2.2.2.2 ib = ω.2.2.2.2 ia then (1 : ℝ) else 0) ≤ 1 / (H : ℝ) :=
        brav_hash_T_le hN_pos hH_pos νSeq ν_ηA ν_ηB νH (idxA x) (idxB y)
      have hB2 : ∑ ω : Ω, (ν ω).toReal *
            (if ∃ i : Fin N, idxA x ω.1 = some i ∧ idxB y ω.1 = some i ∧
              (x, y, (ω.1 i).1) ∉ p.support then (1 : ℝ) else 0) = 0 := by
        dsimp only [Ω, ν]
        simp_rw [pmfProd_apply, ENNReal.toReal_mul, Fintype.sum_prod_type]
        refine Finset.sum_eq_zero fun s _ => ?_
        have hzero : (if ∃ i : Fin N, idxA x s = some i ∧ idxB y s = some i ∧
            (x, y, (s i).1) ∉ p.support then (νSeq s).toReal else 0) = 0 := by
          split_ifs with hex
          · obtain ⟨i, hiA, hiB, hnp⟩ := hex
            have hA := (firstTrue_eq_some_iff N _ i).mp hiA
            have hB := (firstTrue_eq_some_iff N _ i).mp hiB
            have hp0 : (p (x, y, (s i).1)).toReal = 0 := by
              rw [(p.apply_eq_zero_iff _).mpr hnp, ENNReal.toReal_zero]
            have hprod0 : bravP1 p x (s i).1 * bravP2 p y (s i).1 = 0 := by
              have := bravP1_mul_P2 hp x y (s i).1; rw [hp0] at this
              exact (mul_eq_zero.mp this).resolve_left hxy_pos.ne'
            have hνi0 : (νCell (s i)).toReal = 0 := by
              have hle : (νCell (s i)).toReal ≤
                  ∑ c : Cell, if cellA x c = true ∧ cellB y c = true ∧ c.1 = (s i).1 then
                    (νCell c).toReal else 0 :=
                (Finset.single_le_sum (f := fun c : Cell =>
                  if cellA x c = true ∧ cellB y c = true ∧ c.1 = (s i).1 then (νCell c).toReal
                  else 0) (fun _ _ => by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
                  (Finset.mem_univ (s i))).trans' (by simp [hA.1, hB.1])
              have hle2 := hle.trans (hcell_and_le x y (s i).1)
              rw [hprod0, mul_zero] at hle2
              exact le_antisymm hle2 ENNReal.toReal_nonneg
            have hseq0 : (νSeq s).toReal = 0 := by
              rw [PMF.pi_apply, ENNReal.toReal_prod]
              exact Finset.prod_eq_zero (Finset.mem_univ i) hνi0
            exact hseq0
          · rfl
        by_cases hex : ∃ i : Fin N, idxA x s = some i ∧ idxB y s = some i ∧
            (x, y, (s i).1) ∉ p.support
        · simp only [hex, ↓reduceIte, mul_one] at hzero ⊢
          simp only [← Finset.mul_sum, PMF.sum_toReal, mul_one]; exact hzero
        · simp only [hex, ↓reduceIte, mul_zero, Finset.sum_const_zero]
      have hB3 : ∑ ω : Ω, (ν ω).toReal *
            (if ∃ i : Fin N, idxA x ω.1 = some i ∧
              ∃ z ∈ candZ (g₂ y (ω.1 i).1) K_ratio,
                z ≠ Int.ceil (Real.logb 2 (g₁ x (ω.1 i).1)) ∧
                evalHash hH_pos ω.2.2.2.1 z =
                  evalHash hH_pos ω.2.2.2.1 (Int.ceil (Real.logb 2 (g₁ x (ω.1 i).1)))
             then (1 : ℝ) else 0) ≤ (6 * t + 3) / (H : ℝ) :=
        brav_hash_H_le hH_pos νSeq ν_ηA ν_ηB νT (idxA x) (fun c => candZ (g₂ y c.1) K_ratio)
          (fun c => Int.ceil (Real.logb 2 (g₁ x c.1))) (by linarith) rfl
          (fun c => hB_g1 x y c.1) (fun c => hB_cand x y c.1)
          (fun c => candZ_card_le (by linarith))
      have hsum_le : ∑ ω : Ω, (ν ω).toReal * (if evG x y ω ∧ ¬evGood x y ω then (1 : ℝ) else 0) ≤
          (∑ ω : Ω, (ν ω).toReal *
            (if ∃ ia ib : Fin N, idxA x ω.1 = some ia ∧ idxB y ω.1 = some ib ∧ ia ≠ ib ∧
              ω.2.2.2.2 ib = ω.2.2.2.2 ia then (1 : ℝ) else 0)) +
          (∑ ω : Ω, (ν ω).toReal *
            (if ∃ i : Fin N, idxA x ω.1 = some i ∧ idxB y ω.1 = some i ∧
              (x, y, (ω.1 i).1) ∉ p.support then (1 : ℝ) else 0)) +
          (∑ ω : Ω, (ν ω).toReal *
            (if ∃ i : Fin N, idxA x ω.1 = some i ∧
              ∃ z ∈ candZ (g₂ y (ω.1 i).1) K_ratio,
                z ≠ Int.ceil (Real.logb 2 (g₁ x (ω.1 i).1)) ∧
                evalHash hH_pos ω.2.2.2.1 z =
                  evalHash hH_pos ω.2.2.2.1 (Int.ceil (Real.logb 2 (g₁ x (ω.1 i).1)))
             then (1 : ℝ) else 0)) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun ω _ => ?_
        rw [← mul_add, ← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        exact ite_le_add3_of_or (hbad_sub ω)
      have hadd : 1 / (H : ℝ) + 0 + (6 * t + 3) / (H : ℝ) = (6 * t + 4) / (H : ℝ) := by ring
      linarith
    calc
      _ ≤ ∑ xy : X × Y, (margXY p xy).toReal * ((6 * t + 4) / (H : ℝ)) := by
        refine Finset.sum_le_sum fun xy _ => ?_
        by_cases hpos : 0 < (margXY p xy).toReal
        · exact mul_le_mul_of_nonneg_left (hper_xy xy.1 xy.2 hpos) ENNReal.toReal_nonneg
        · have hz : (margXY p xy).toReal = 0 := le_antisymm (not_lt.mp hpos) ENNReal.toReal_nonneg
          rw [hz, zero_mul, zero_mul]
      _ = (6 * t + 4) / (H : ℝ) := by rw [← Finset.sum_mul, PMF.sum_toReal, one_mul]
  -- Step 6: Bounds on `w_fn x y m := p(x,y) * Pr[Good ∧ m^{i_A} = m | x,y]`.
  let w_fn : X → Y → Transcript M → ℝ := fun x y m =>
    (margXY p (x, y)).toReal *
      ∑ ω : Ω, (ν ω).toReal *
        (if evGood x y ω ∧ ∃ i : Fin N, idxA x ω.1 = some i ∧ (ω.1 i).1 = m then (1 : ℝ) else 0)
  have hw_factor : ∀ x y m, (x, y, m) ∈ setS g₁ g₂ I Mval K ∩ q.support →
      w_fn x y m =
        (margXY p (x, y)).toReal *
        (∑ s : Fin N → Cell, if ∃ i : Fin N, idxA x s = some i ∧ idxB y s = some i ∧ (s i).1 = m
          then (νSeq s).toReal else 0) *
        ((q (x, y, m)).toReal / (p (x, y, m)).toReal * (2 : ℝ) ^ (-K_ratio)) *
        (∑ h : HashH, if ∀ z ∈ candZ (g₂ y m) K_ratio,
            |(z : ℝ) + Real.logb 2 (g₂ y m)| ≤ K_ratio →
            z ≠ Int.ceil (Real.logb 2 (g₁ x m)) →
            evalHash hH_pos h z ≠ evalHash hH_pos h (Int.ceil (Real.logb 2 (g₁ x m)))
          then (νH h).toReal else 0) := by
    intro x y m ⟨hS, hq⟩
    obtain ⟨hg1, hg2, hfac_eq⟩ := hfac x y m hq
    have hQ_prob := reject_prob_Q_on_S hI_pos hS hg1 hg2 hfac_eq
    have hQ_eq : (∑ a : Ω_ηA, if accηA (x, m) a = true then (ν_ηA a).toReal else 0) *
        (∑ b : Ω_ηB, if accηB ((y, m), Int.ceil (Real.logb 2 (g₁ x m))) b = true then
          (ν_ηB b).toReal else 0) =
        (q (x, y, m)).toReal / (p (x, y, m)).toReal * (2 : ℝ) ^ (-K_ratio) := by
      rw [haccηA_prob, haccηB_prob ((y, m), Int.ceil (Real.logb 2 (g₁ x m)))
        (hB_g1 x y m).1 (hB_g1 x y m).2]
      dsimp [tηA, tηB]
      simp only [hg1, hg2, ↓reduceIte]
      have hKr : K_ratio = 3 * (Mval + K * I) / I := by dsimp [K_ratio, t, M_eff]; ring
      rw [hKr, min_eq_right hQ_prob.2.2.2.2]; exact hQ_prob.1
    rw [← hQ_eq]
    dsimp only [w_fn, Ω, ν]
    simp_rw [pmfProd_apply, ENNReal.toReal_mul, Fintype.sum_prod_type]
    have hiff : ∀ (s : Fin N → Cell) (a : Ω_ηA) (b : Ω_ηB) (h : HashH) (th : HashT),
        (evGood x y (s, a, b, h, th) ∧ ∃ i : Fin N, idxA x s = some i ∧ (s i).1 = m) ↔
        ((∃ i : Fin N, idxA x s = some i ∧ idxB y s = some i ∧ (s i).1 = m) ∧
         accηA (x, m) a = true ∧
         accηB ((y, m), Int.ceil (Real.logb 2 (g₁ x m))) b = true ∧
         (∀ z ∈ candZ (g₂ y m) K_ratio, |(z : ℝ) + Real.logb 2 (g₂ y m)| ≤ K_ratio →
           z ≠ Int.ceil (Real.logb 2 (g₁ x m)) →
           evalHash hH_pos h z ≠ evalHash hH_pos h (Int.ceil (Real.logb 2 (g₁ x m))))) := by
      intro s a b h th
      constructor
      · rintro ⟨⟨⟨i, hiA, hiB⟩, ⟨iQ, hiAQ, _, _, hηA, hηB⟩, ⟨iZ, hiAZ, hZ⟩, _⟩, ⟨im, hiAm, hm⟩⟩
        have h1 : iQ = i := Option.some.inj (hiAQ.symm.trans hiA)
        have h2 : iZ = i := Option.some.inj (hiAZ.symm.trans hiA)
        have h3 : im = i := Option.some.inj (hiAm.symm.trans hiA)
        subst iQ iZ im hm
        exact ⟨⟨i, hiA, hiB, rfl⟩, hηA, hηB, hZ⟩
      · rintro ⟨⟨i, hiA, hiB, rfl⟩, hηA, hηB, hZ⟩
        exact ⟨⟨⟨i, hiA, hiB⟩, ⟨i, hiA, hg1, hg2, hηA, hηB⟩, ⟨i, hiA, hZ⟩,
          ⟨i, hiA, hS, hq⟩⟩, ⟨i, hiA, rfl⟩⟩
    simp_rw [hiff]
    have hsplit : (∑ s : Fin N → Cell, ∑ a : Ω_ηA, ∑ b : Ω_ηB, ∑ h : HashH, ∑ th : HashT,
        (νSeq s).toReal * ((ν_ηA a).toReal * ((ν_ηB b).toReal * ((νH h).toReal * (νT th).toReal))) *
        (if (∃ i : Fin N, idxA x s = some i ∧ idxB y s = some i ∧ (s i).1 = m) ∧
            accηA (x, m) a = true ∧
            accηB ((y, m), Int.ceil (Real.logb 2 (g₁ x m))) b = true ∧
            (∀ z ∈ candZ (g₂ y m) K_ratio, |(z : ℝ) + Real.logb 2 (g₂ y m)| ≤ K_ratio →
              z ≠ Int.ceil (Real.logb 2 (g₁ x m)) →
              evalHash hH_pos h z ≠ evalHash hH_pos h (Int.ceil (Real.logb 2 (g₁ x m))))
         then (1 : ℝ) else 0)) =
        (∑ s : Fin N → Cell, if ∃ i : Fin N, idxA x s = some i ∧ idxB y s = some i ∧ (s i).1 = m
          then (νSeq s).toReal else 0) *
        ((∑ a : Ω_ηA, if accηA (x, m) a = true then (ν_ηA a).toReal else 0) *
         (∑ b : Ω_ηB, if accηB ((y, m), Int.ceil (Real.logb 2 (g₁ x m))) b = true
           then (ν_ηB b).toReal else 0)) *
        (∑ h : HashH, if ∀ z ∈ candZ (g₂ y m) K_ratio,
            |(z : ℝ) + Real.logb 2 (g₂ y m)| ≤ K_ratio →
            z ≠ Int.ceil (Real.logb 2 (g₁ x m)) →
            evalHash hH_pos h z ≠ evalHash hH_pos h (Int.ceil (Real.logb 2 (g₁ x m)))
          then (νH h).toReal else 0) *
        (∑ th : HashT, (νT th).toReal) := by
      simp_rw [prod4_ite]
      simp_rw [← Finset.mul_sum]
      simp_rw [← Finset.sum_mul]
      ring
    rw [hsplit, PMF.sum_toReal, mul_one]; ring
  -- Probability of `E ∧ m^{i_A} = m`: upper bound `≤ c0 * p(m | x,y)` everywhere,
  -- lower bound `≥ c0 * (1 - 2^(-4*M_eff + 1)) * p(m | x,y)` on `setTBraverman ∩ p.support`.
  have hc0_mul : ((N : ℝ) / (M_pad : ℝ)) * (2 : ℝ) ^ L ≤ (2 : ℝ) ^ (-4 * M_eff) := by
    calc ((N : ℝ) / (M_pad : ℝ)) * (2 : ℝ) ^ L = c0 * (2 : ℝ) ^ L := rfl
      _ ≤ (2 : ℝ) ^ (-10 * M_eff) * (2 : ℝ) ^ L :=
          mul_le_mul_of_nonneg_right hc0_ub (Real.rpow_nonneg (by norm_num) _)
      _ = (2 : ℝ) ^ (-4 * M_eff) := by
          rw [← Real.rpow_add (by norm_num)]; congr 1; dsimp [L]; ring
  have hE_ub : ∀ x y m, 0 < (margXY p (x, y)).toReal →
      (margXY p (x, y)).toReal *
        (∑ s : Fin N → Cell, if ∃ i : Fin N, idxA x s = some i ∧ idxB y s = some i ∧ (s i).1 = m
          then (νSeq s).toReal else 0) ≤
      c0 * (p (x, y, m)).toReal := fun x y m _ => by
    have h := brav_E_ub (N := N) (M_pad := M_pad) hp νCell cellA cellB (fun c => c.1) x y m (by
      convert hcell_and_le x y m using 1
      exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl)
    convert h using 2
    exact Finset.sum_congr rfl fun _ _ => by
      dsimp only [idxA, idxB, νSeq]; split_ifs <;> rfl
  have hE_lb : ∀ x y m, (x, y, m) ∈ setTBraverman p I Mval K ∩ p.support →
      c0 * (1 - 2 * (2 : ℝ) ^ (-4 * M_eff)) * (p (x, y, m)).toReal ≤
      (margXY p (x, y)).toReal *
        (∑ s : Fin N → Cell, if ∃ i : Fin N, idxA x s = some i ∧ idxB y s = some i ∧ (s i).1 = m
          then (νSeq s).toReal else 0) := fun x y m hmem => by
    have hpos := marg_pos_of_mem_support hmem.2
    have h := brav_E_lb (N := N) (M_pad := M_pad) hp νCell cellA cellB (fun c => c.1) rfl rfl
      (by linarith) hMpad_pos hMpad_ge hc0_mul x y m hmem
      (by convert hcell_and x y m using 1
          exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl)
      (by convert hcellA_le x hpos.2.2.1 using 1
          exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl)
      (by convert hcellB_le y hpos.2.2.2.1 using 1
          exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl)
    convert h using 2
    exact Finset.sum_congr rfl fun _ _ => by
      dsimp only [idxA, idxB, νSeq]; split_ifs <;> rfl
  -- Step 7: Combine `w_fn` bounds with `claim_q_S_lb`, `claim_R_bound_for_Braverman`.
  let A_fn : X → Y → Transcript M → ℝ := fun x y m =>
    boolSign (xor (decide (condAdv q f m < 0)) (f x y))
  have hA_abs : ∀ x y m, |A_fn x y m| = 1 := fun _ _ _ => abs_boolSign _
  have hGood_sum_eq :
      ∑ xy : X × Y, (margXY p xy).toReal *
        ∑ ω : Ω, (ν ω).toReal *
          (if evGood xy.1 xy.2 ω then
            boolSign (xor ((outOpt xy.1 xy.2 ω).getD false) (f xy.1 xy.2)) else 0) =
      ∑ u : X × Y × Transcript M,
        if u ∈ setS g₁ g₂ I Mval K ∩ q.support then w_fn u.1 u.2.1 u.2.2 * A_fn u.1 u.2.1 u.2.2
        else 0 := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    conv_rhs => arg 2; ext x; rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    dsimp only [w_fn]
    have hswap : (∑ m : Transcript M, if (x, y, m) ∈ setS g₁ g₂ I Mval K ∩ q.support then
          (margXY p (x, y)).toReal * (∑ ω : Ω, (ν ω).toReal *
            (if evGood x y ω ∧ ∃ i : Fin N, idxA x ω.1 = some i ∧ (ω.1 i).1 = m
             then (1 : ℝ) else 0)) * A_fn x y m else 0) =
        (margXY p (x, y)).toReal *
          ∑ ω : Ω, (ν ω).toReal *
            ∑ m : Transcript M,
              if (x, y, m) ∈ setS g₁ g₂ I Mval K ∩ q.support ∧
                  evGood x y ω ∧ ∃ i : Fin N, idxA x ω.1 = some i ∧ (ω.1 i).1 = m
              then A_fn x y m else 0 := by
      rw [Finset.mul_sum]
      calc
        _ = ∑ m : Transcript M, (margXY p (x, y)).toReal * ∑ ω : Ω, (ν ω).toReal *
              (if (x, y, m) ∈ setS g₁ g₂ I Mval K ∩ q.support ∧
                  evGood x y ω ∧ ∃ i : Fin N, idxA x ω.1 = some i ∧ (ω.1 i).1 = m
               then A_fn x y m else 0) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          by_cases hSq : (x, y, m) ∈ setS g₁ g₂ I Mval K ∩ q.support
          · simp only [hSq, true_and, ↓reduceIte]; rw [mul_assoc]; congr 1
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun ω _ => ?_
            split_ifs <;> ring
          · simp only [hSq, false_and, ↓reduceIte, Finset.sum_const_zero, mul_zero]
        _ = (margXY p (x, y)).toReal * ∑ m : Transcript M, ∑ ω : Ω, (ν ω).toReal *
              (if (x, y, m) ∈ setS g₁ g₂ I Mval K ∩ q.support ∧
                  evGood x y ω ∧ ∃ i : Fin N, idxA x ω.1 = some i ∧ (ω.1 i).1 = m
               then A_fn x y m else 0) := by rw [← Finset.mul_sum]
        _ = (margXY p (x, y)).toReal * ∑ ω : Ω, ∑ m : Transcript M, (ν ω).toReal *
              (if (x, y, m) ∈ setS g₁ g₂ I Mval K ∩ q.support ∧
                  evGood x y ω ∧ ∃ i : Fin N, idxA x ω.1 = some i ∧ (ω.1 i).1 = m
               then A_fn x y m else 0) := by rw [Finset.sum_comm]
        _ = _ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ => ?_
          rw [← Finset.mul_sum]
    rw [hswap]; congr 1; refine Finset.sum_congr rfl fun ω _ => ?_; congr 1
    by_cases hGd : evGood x y ω
    · obtain ⟨i, hiA, hout⟩ := hGood_ok x y ω hGd
      have ⟨_, _, _, ⟨iS, hiAS, hSq⟩⟩ := hGd
      have hiS_eq : iS = i := Option.some.inj (hiAS.symm.trans hiA)
      subst iS
      simp only [hGd, hout, Option.getD_some, ↓reduceIte]
      rw [Finset.sum_eq_single (ω.1 i).1]
      · simp [hSq, hiA, A_fn]
      · intro m' _ hm'; split_ifs with h'
        · exfalso; obtain ⟨_, _, i', hiA', rfl⟩ := h'
          exact hm' (congrArg (fun j => (ω.1 j).1) (Option.some.inj (hiA'.symm.trans hiA)))
        · rfl
      · intro hc; exact absurd (Finset.mem_univ _) hc
    · simp only [hGd, ↓reduceIte, false_and, and_false, Finset.sum_const_zero]
  -- Bounds on `w_fn`:
  have hw_ub : ∀ x y m, (x, y, m) ∈ setS g₁ g₂ I Mval K ∩ q.support →
      0 ≤ w_fn x y m ∧ w_fn x y m ≤ c0 * (2 : ℝ) ^ (-K_ratio) * (q (x, y, m)).toReal := by
    intro x y m hSq
    refine ⟨mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun _ _ =>
      mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num)), ?_⟩
    rw [hw_factor x y m hSq]
    have hpos := marg_pos_of_mem_support (hsupp hSq.2)
    have h1 := hE_ub x y m hpos.2.1
    have hZ_le1 : (∑ h : HashH, if ∀ z ∈ candZ (g₂ y m) K_ratio,
        |(z : ℝ) + Real.logb 2 (g₂ y m)| ≤ K_ratio → z ≠ Int.ceil (Real.logb 2 (g₁ x m)) →
        evalHash hH_pos h z ≠ evalHash hH_pos h (Int.ceil (Real.logb 2 (g₁ x m)))
      then (νH h).toReal else 0) ≤ 1 := by
      calc _ ≤ ∑ h : HashH, (νH h).toReal := Finset.sum_le_sum fun _ _ => by
            split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
        _ = 1 := PMF.sum_toReal _
    have hc0_nn : 0 ≤ c0 := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hqp_nn : 0 ≤ (q (x, y, m)).toReal / (p (x, y, m)).toReal * (2 : ℝ) ^ (-K_ratio) :=
      mul_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        (Real.rpow_nonneg (by norm_num) _)
    calc
      _ ≤ (c0 * (p (x, y, m)).toReal) *
            ((q (x, y, m)).toReal / (p (x, y, m)).toReal * (2 : ℝ) ^ (-K_ratio)) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_right h1 hqp_nn) hZ_le1
          (Finset.sum_nonneg fun _ _ => by
            split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
          (mul_nonneg (mul_nonneg hc0_nn ENNReal.toReal_nonneg) hqp_nn)
      _ = c0 * (2 : ℝ) ^ (-K_ratio) * (q (x, y, m)).toReal := by
        rw [show (c0 * (p (x, y, m)).toReal) *
            ((q (x, y, m)).toReal / (p (x, y, m)).toReal * (2 : ℝ) ^ (-K_ratio)) * 1 =
            c0 * (2 : ℝ) ^ (-K_ratio) * (q (x, y, m)).toReal *
            ((p (x, y, m)).toReal / (p (x, y, m)).toReal) by ring, div_self hpos.1.ne', mul_one]
  have hw_lb : ∀ x y m, (x, y, m) ∈ setS g₁ g₂ I Mval K ∩ setTBraverman p I Mval K ∩ q.support →
      c0 * (2 : ℝ) ^ (-K_ratio) * (q (x, y, m)).toReal *
        (1 - 2 * (2 : ℝ) ^ (-4 * M_eff) - (6 * t + 3) / (H : ℝ)) ≤ w_fn x y m := by
    intro x y m ⟨⟨hS, hT⟩, hq⟩
    rw [hw_factor x y m ⟨hS, hq⟩]
    have hpos := marg_pos_of_mem_support (hsupp hq)
    have h1 := hE_lb x y m ⟨hT, hsupp hq⟩
    have hZ_lb : 1 - (6 * t + 3) / (H : ℝ) ≤
        (∑ h : HashH, if ∀ z ∈ candZ (g₂ y m) K_ratio,
            |(z : ℝ) + Real.logb 2 (g₂ y m)| ≤ K_ratio → z ≠ Int.ceil (Real.logb 2 (g₁ x m)) →
            evalHash hH_pos h z ≠ evalHash hH_pos h (Int.ceil (Real.logb 2 (g₁ x m)))
          then (νH h).toReal else 0) := by
      have htot : (∑ h : HashH, if ∀ z ∈ candZ (g₂ y m) K_ratio,
            |(z : ℝ) + Real.logb 2 (g₂ y m)| ≤ K_ratio → z ≠ Int.ceil (Real.logb 2 (g₁ x m)) →
            evalHash hH_pos h z ≠ evalHash hH_pos h (Int.ceil (Real.logb 2 (g₁ x m)))
          then (νH h).toReal else 0) +
          (∑ h : HashH, if ∃ z ∈ candZ (g₂ y m) K_ratio,
            z ≠ Int.ceil (Real.logb 2 (g₁ x m)) ∧
            evalHash hH_pos h z = evalHash hH_pos h (Int.ceil (Real.logb 2 (g₁ x m)))
          then (νH h).toReal else 0) ≥ 1 := by
        rw [← Finset.sum_add_distrib, ← PMF.sum_toReal νH]
        refine Finset.sum_le_sum fun h _ => ite_add_ite_ge_of_imp ENNReal.toReal_nonneg fun hc => ?_
        push Not at hc; obtain ⟨z, hz1, _, hz3, hz4⟩ := hc
        exact ⟨z, hz1, hz3, hz4⟩
      have hcol : (∑ h : HashH, if ∃ z ∈ candZ (g₂ y m) K_ratio,
            z ≠ Int.ceil (Real.logb 2 (g₁ x m)) ∧
            evalHash hH_pos h z = evalHash hH_pos h (Int.ceil (Real.logb 2 (g₁ x m)))
          then (νH h).toReal else 0) ≤ (6 * t + 3) / (H : ℝ) := by
        refine (hashCollision_set_le hH_pos (hB_g1 x y m)
          (candZ (g₂ y m) K_ratio) (hB_cand x y m)).trans (div_le_div_of_nonneg_right ?_ (by
            exact_mod_cast hH_pos.le))
        have hc := candZ_card_le (g₂_val := g₂ y m) (show 0 ≤ K_ratio by dsimp [K_ratio]; linarith)
        dsimp [K_ratio] at hc; linarith
      linarith
    have htM : t ≤ M_eff := by rw [hMeff_eq]; nlinarith [show 0 < t by linarith]
    have hZ_nn : 0 ≤ 1 - (6 * t + 3) / (H : ℝ) := brav_Z_nn hH_pos hMeff_ge ht_ge htM hH_ge
    have hqp_nn : 0 ≤ (q (x, y, m)).toReal / (p (x, y, m)).toReal * (2 : ℝ) ^ (-K_ratio) :=
      mul_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        (Real.rpow_nonneg (by norm_num) _)
    have hmul := mul_le_mul (mul_le_mul_of_nonneg_right h1 hqp_nn) hZ_lb hZ_nn
      (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun _ _ =>
        ite_nonneg ENNReal.toReal_nonneg le_rfl)) hqp_nn)
    refine le_trans ?_ hmul
    have hsimp : c0 * (1 - 2 * (2 : ℝ) ^ (-4 * M_eff)) * (p (x, y, m)).toReal *
        ((q (x, y, m)).toReal / (p (x, y, m)).toReal * (2 : ℝ) ^ (-K_ratio)) *
        (1 - (6 * t + 3) / (H : ℝ)) =
        c0 * (2 : ℝ) ^ (-K_ratio) * (q (x, y, m)).toReal *
          ((1 - 2 * (2 : ℝ) ^ (-4 * M_eff)) * (1 - (6 * t + 3) / (H : ℝ))) := by
      rw [show c0 * (1 - 2 * (2 : ℝ) ^ (-4 * M_eff)) * (p (x, y, m)).toReal *
            ((q (x, y, m)).toReal / (p (x, y, m)).toReal * (2 : ℝ) ^ (-K_ratio)) *
            (1 - (6 * t + 3) / (H : ℝ)) =
          c0 * (2 : ℝ) ^ (-K_ratio) * (q (x, y, m)).toReal *
            ((1 - 2 * (2 : ℝ) ^ (-4 * M_eff)) * (1 - (6 * t + 3) / (H : ℝ))) *
            ((p (x, y, m)).toReal / (p (x, y, m)).toReal) by ring, div_self hpos.1.ne', mul_one]
    rw [hsimp]
    have hc0q_nn : 0 ≤ c0 * (2 : ℝ) ^ (-K_ratio) * (q (x, y, m)).toReal :=
      mul_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (Real.rpow_nonneg (by norm_num) _)) ENNReal.toReal_nonneg
    refine mul_le_mul_of_nonneg_left ?_ hc0q_nn
    have hprod_nn : 0 ≤ (2 * (2 : ℝ) ^ (-4 * M_eff)) * ((6 * t + 3) / (H : ℝ)) :=
      mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (by norm_num) _))
        (div_nonneg (by linarith) (Nat.cast_nonneg _))
    linarith
  -- Measure of `(setS ∩ setTBraverman)^c` under `q`: `≤ 11 * 2^(-t)`.
  have hq_STc : (q.toOuterMeasure (setS g₁ g₂ I Mval K ∩ setTBraverman p I Mval K)ᶜ).toReal ≤
      11 * (2 : ℝ) ^ (-t) := brav_STc_le hC hp hfac hI hK rfl hq_ub
  -- Good-event advantage lower bound via `w_fn` comparison with `q`.
  have hGood_lb :
      c0 * (2 : ℝ) ^ (-K_ratio) *
        ((2 : ℝ) ^ (-deltaConst * Mval / (12 * I)) - 11 * (2 : ℝ) ^ (-t) -
          2 * (2 : ℝ) ^ (-4 * M_eff) - (6 * t + 3) / (H : ℝ)) ≤
      ∑ xy : X × Y, (margXY p xy).toReal *
        ∑ ω : Ω, (ν ω).toReal *
          (if evGood xy.1 xy.2 ω then
            boolSign (xor ((outOpt xy.1 xy.2 ω).getD false) (f xy.1 xy.2)) else 0) := by
    rw [hGood_sum_eq]
    have hsum_qA : (2 : ℝ) ^ (-deltaConst * Mval / (12 * I)) ≤
        ∑ u : X × Y × Transcript M, (q u).toReal * A_fn u.1 u.2.1 u.2.2 := by
      dsimp only [A_fn]; rw [expect_signAdv_eq q f]
      refine (expect_adv_ge_of_marginalInfoDist hI_pos hq_ub).trans_eq ?_
      simp_rw [margM_eq_map, PMF.map_apply_toReal, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_eq_single t.2.2]
      · simp
      · intro m _ hm; simp [hm]
      · intro hc; exact absurd (Finset.mem_univ _) hc
    have h := brav_good_lb q (setS g₁ g₂ I Mval K) (setTBraverman p I Mval K)
      (fun u => w_fn u.1 u.2.1 u.2.2) (fun u => A_fn u.1 u.2.1 u.2.2)
      (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by linarith)
      (fun u => hA_abs u.1 u.2.1 u.2.2)
      hsum_qA hq_STc (fun u hu => hw_ub u.1 u.2.1 u.2.2 hu) (fun u hu => hw_lb u.1 u.2.1 u.2.2 hu)
    convert h using 1
    exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl
  -- Step 8: Final numeric assembly: `protoAdvDist π (margXY p) f ≥ exp(-(30 * α + 550) * I)`.
  have hsplit_adv :
      (∑ xy : X × Y, (margXY p xy).toReal *
        ∑ ω : Ω, (ν ω).toReal *
          (if evGood xy.1 xy.2 ω then
            boolSign (xor ((outOpt xy.1 xy.2 ω).getD false) (f xy.1 xy.2)) else 0)) -
      (∑ xy : X × Y, (margXY p xy).toReal *
        ∑ ω : Ω, (ν ω).toReal *
          (if evG xy.1 xy.2 ω ∧ ¬evGood xy.1 xy.2 ω then (1 : ℝ) else 0)) ≤
      protoAdvDist π (margXY p) f := by
    rw [hadv_eq]
    exact brav_split_adv (margXY p) ν f outOpt evGood fun x y ω hGd => by
      obtain ⟨_, _, hout⟩ := hGood_ok x y ω hGd; simp [hout]
  have hmain : (1 / 4 : ℝ) * c0 * (2 : ℝ) ^ (-K_ratio - t / 180) ≤ protoAdvDist π (margXY p) f := by
    have hI_eq : M_eff / t = I := by
      have ht_pos : 0 < t := by linarith
      rw [hMeff_eq, mul_div_cancel_left₀ _ ht_pos.ne']
    have hcomb : c0 * (2 : ℝ) ^ (-K_ratio) *
          ((2 : ℝ) ^ (-deltaConst * Mval / (12 * (M_eff / t))) - 11 * (2 : ℝ) ^ (-t) -
            2 * (2 : ℝ) ^ (-4 * M_eff) - (6 * t + 3) / (H : ℝ)) -
          (6 * t + 4) / (H : ℝ) ≤ protoAdvDist π (margXY p) f := by
      rw [hI_eq]; linarith [hGood_lb, hBad_le, hsplit_adv]
    exact braverman_numeric_assembly (by rw [hI_eq]; exact hI) ht_ge hMeff_ge
      (by dsimp [M_eff, K]; linarith) rfl hH_pos hH_ge hc0_ub hc0_lb hcomb
  have hfinal_exp : Real.exp (-(30 * α + 550) * I) ≤
      (1 / 4 : ℝ) * c0 * (2 : ℝ) ^ (-K_ratio - t / 180) :=
    braverman_final_exp hI ht_ge ht_le hMeff_le rfl hc0_lb
  simp_rw [advDist_eq_sSup]
  refine le_trans (hfinal_exp.trans hmain) (le_csSup ?_ ⟨π, hπ_cost, rfl⟩)
  refine ⟨1, ?_⟩; rintro _ ⟨π', _, rfl⟩; exact protoAdvDist_le_one π' (margXY p) f

/-- **Theorem (`thm:braverman-sim`, `main.tex:172-174`, `braverman-sim.tex:1-230`)**:
For every `α > 0`, there exists `Δ > 0` such that if `p` is a protocol distribution with `I ≥ 1`
and `marginalInfo I p f ≤ α * I`, then `advDist (margXY p) (Δ * I) f ≥ exp(-Δ * I)`. -/
theorem thm_braverman_sim {α : ℝ} (hα : 0 < α) :
    ∃ Δ : ℝ, 0 < Δ ∧
      ∀ {X Y : Type u} [Fintype X] [Fintype Y] {C : ℕ}
        {M : Fin (C + 1) → Type} [∀ j, Fintype (M j)] [∀ j, Nonempty (M j)]
        {p : PMF (X × Y × Transcript M)}, IsProtocolDist p →
        ∀ {f : X → Y → Bool} {I : ℝ}, 1 ≤ I →
        marginalInfo I p f ≤ ((α * I : ℝ) : EReal) →
        Real.exp (-Δ * I) ≤ advDist (margXY p) (Δ * I) f := by
  classical
  refine ⟨30 * α + 550, by positivity, ?_⟩
  intro X Y _ _ C M _ _ p hp f I hI hM_inf
  by_cases hC : 0 < C
  · simpa [neg_mul] using braverman_sim_pos hα hC hp hI hM_inf
  · have hC0 : C = 0 := by omega
    subst hC0
    obtain ⟨M', instFM', instNM', p', hp', hmargXY, hM'⟩ := braverman_pad_zero hp hM_inf
    rw [← hmargXY]
    simpa [neg_mul] using braverman_sim_pos hα (by omega : 0 < 1) hp' hI hM'

end SimBraverman

end Papers.arxiv_2312_03076
