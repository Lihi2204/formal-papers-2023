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
import Papers.arxiv_2312_03076.MainTheoremsReductions
import Papers.arxiv_2312_03076.ProtocolBridges
import Papers.arxiv_2312_03076.SimBoundedRound
import Papers.arxiv_2312_03076.SingleShot
import Papers.arxiv_2312_03076.Step1
import Papers.arxiv_2312_03076.YaoMinMax
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Auxiliary Assembly Lemmas for Headline XOR and Direct-Product Theorems

Provides monotonicity, empty-domain, lower-bound, coordinate-projection, Step 1+2 composition,
and bounded-round contradiction helpers shared by the headline theorems in `MainTheorems.lean`.
-/

public section

namespace Papers.arxiv_2312_03076

open Cslib.Communication Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal

section MainTheoremsHelpers

theorem advDist_mono {X Y : Type*} [Fintype X] [Fintype Y]
    (μ : PMF (X × Y)) {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC : C₁ ≤ C₂) (f : X → Y → Bool) :
    advDist μ C₁ f ≤ advDist μ C₂ f := by
  have hne : { v : ℝ | ∃ π : PublicCoin X Y Bool, PublicCoinHasCost π C₁ ∧
      v = protoAdvDist π μ f }.Nonempty := by
    refine ⟨_, PMF.pure (Protocol.output false), fun p hp => ?_, rfl⟩
    rw [PMF.mem_support_pure_iff] at hp; subst hp; simpa using hC₁
  refine csSup_le hne ?_
  rintro _ ⟨π, hπ, rfl⟩
  exact protoAdvDist_le_advDist fun p hp => (hπ p hp).trans hC

theorem advDistRounds_mono {X Y : Type*} [Fintype X] [Fintype Y]
    (r : ℕ) (μ : PMF (X × Y)) {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC : C₁ ≤ C₂) (f : X → Y → Bool) :
    advDistRounds r μ C₁ f ≤ advDistRounds r μ C₂ f := by
  have hne : { v : ℝ | ∃ π : PublicCoin X Y Bool, PublicCoinHasCostRounds π C₁ r ∧
      v = protoAdvDist π μ f }.Nonempty := by
    refine ⟨_, PMF.pure (Protocol.output false), ⟨fun p hp => ?_, fun p hp => ?_⟩, rfl⟩
    · rw [PMF.mem_support_pure_iff] at hp; subst hp; simpa using hC₁
    · rw [PMF.mem_support_pure_iff] at hp; subst hp; simp
  refine csSup_le hne ?_
  rintro _ ⟨π, ⟨hc, hr⟩, rfl⟩
  exact protoAdvDist_le_advDistRounds ⟨fun p hp => (hc p hp).trans hC, hr⟩

theorem adv_eq_zero_of_not_nonempty {X Y : Type*}
    {C : ℝ} (hC : 0 ≤ C) (f : X → Y → Bool) (hne : ¬(Nonempty X ∧ Nonempty Y)) :
    adv C f = 0 := by
  have huniv : { v : ℝ | ∃ π : PublicCoin X Y Bool, PublicCoinHasCost π C ∧
      ∀ x y, v ≤ protoAdvAt π f x y } = Set.univ := by
    ext v; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    refine ⟨PMF.pure (Protocol.output false), fun p hp => ?_, fun x y => ?_⟩
    · rw [PMF.mem_support_pure_iff] at hp; subst hp; simpa using hC
    · exact (hne ⟨⟨x⟩, ⟨y⟩⟩).elim
  simp_rw [adv_eq_sSup]; rw [huniv, Real.sSup_univ]

theorem suc_eq_zero_of_not_nonempty {X Y Z : Type*} [Nonempty Z]
    {C : ℝ} (hC : 0 ≤ C) (f : X → Y → Z) (hne : ¬(Nonempty X ∧ Nonempty Y)) :
    suc C f = 0 := by
  obtain ⟨z₀⟩ := ‹Nonempty Z›
  have huniv : { v : ℝ | ∃ π : PublicCoin X Y Z, PublicCoinHasCost π C ∧
      ∀ x y, v ≤ protoSuccessAt π f x y } = Set.univ := by
    ext v; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    refine ⟨PMF.pure (Protocol.output z₀), fun p hp => ?_, fun x y => ?_⟩
    · rw [PMF.mem_support_pure_iff] at hp; subst hp; simpa using hC
    · exact (hne ⟨⟨x⟩, ⟨y⟩⟩).elim
  simp_rw [suc_eq_sSup]; rw [huniv, Real.sSup_univ]

theorem sucRounds_eq_zero_of_not_nonempty {X Y Z : Type*}
    [Nonempty Z] (r : ℕ) {C : ℝ} (hC : 0 ≤ C) (f : X → Y → Z)
    (hne : ¬(Nonempty X ∧ Nonempty Y)) :
    sucRounds r C f = 0 := by
  obtain ⟨z₀⟩ := ‹Nonempty Z›
  have huniv : { v : ℝ | ∃ π : PublicCoin X Y Z, PublicCoinHasCostRounds π C r ∧
      ∀ x y, v ≤ protoSuccessAt π f x y } = Set.univ := by
    ext v; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    refine ⟨PMF.pure (Protocol.output z₀), ⟨fun p hp => ?_, fun p hp => ?_⟩, fun x y => ?_⟩
    · rw [PMF.mem_support_pure_iff] at hp; subst hp; simpa using hC
    · rw [PMF.mem_support_pure_iff] at hp; subst hp; simp
    · exact (hne ⟨⟨x⟩, ⟨y⟩⟩).elim
  simp_rw [sucRounds_eq_sSup]; rw [huniv, Real.sSup_univ]

theorem bddBelow_advDist_set {X Y : Type*} [Fintype X] [Fintype Y]
    {C : ℝ} (hC : 0 ≤ C) (f : X → Y → Bool) :
    BddBelow { u : ℝ | ∃ μ : PMF (X × Y), u = advDist μ C f } := by
  refine ⟨-1, ?_⟩
  rintro u ⟨μ, rfl⟩
  have hcost : PublicCoinHasCost (PMF.pure (Protocol.output (X := X) (Y := Y) false)) C := by
    intro p hp; rw [PMF.mem_support_pure_iff] at hp; subst hp; simpa using hC
  have hlb : (-1 : ℝ) ≤ protoAdvDist (PMF.pure (Protocol.output false)) μ f := by
    simp_rw [protoAdvDist_eq_sum]
    calc
      (-1 : ℝ) = ∑ xy : X × Y, (μ xy).toReal * (-1) := by
        rw [← Finset.sum_mul, PMF.sum_toReal μ, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun xy _ =>
        mul_le_mul_of_nonneg_left (neg_one_le_protoAdvAt _ _ _ _) ENNReal.toReal_nonneg
  exact hlb.trans (protoAdvDist_le_advDist hcost)

theorem bddBelow_sucDist_set {X Y Z : Type*} [Fintype X] [Fintype Y] [Nonempty Z]
    {C : ℝ} (hC : 0 ≤ C) (f : X → Y → Z) :
    BddBelow { u : ℝ | ∃ μ : PMF (X × Y), u = sucDist μ C f } := by
  obtain ⟨z₀⟩ := ‹Nonempty Z›
  refine ⟨0, ?_⟩
  rintro u ⟨μ, rfl⟩
  have hcost : PublicCoinHasCost (PMF.pure (Protocol.output (X := X) (Y := Y) z₀)) C := by
    intro p hp; rw [PMF.mem_support_pure_iff] at hp; subst hp; simpa using hC
  have hlb : (0 : ℝ) ≤ protoSuccessDist (PMF.pure (Protocol.output z₀)) μ f :=
    Finset.sum_nonneg fun xy _ =>
      mul_nonneg ENNReal.toReal_nonneg (protoSuccessAt_nonneg _ _ _ _)
  refine hlb.trans (le_csSup ⟨1, ?_⟩ ⟨PMF.pure (Protocol.output z₀), hcost, rfl⟩)
  rintro _ ⟨π', _, rfl⟩; exact protoSuccessDist_le_one π' μ f

theorem bddBelow_sucDistRounds_set {X Y Z : Type*} [Fintype X] [Fintype Y] [Nonempty Z]
    (r : ℕ) {C : ℝ} (hC : 0 ≤ C) (f : X → Y → Z) :
    BddBelow { u : ℝ | ∃ μ : PMF (X × Y), u = sucDistRounds r μ C f } := by
  obtain ⟨z₀⟩ := ‹Nonempty Z›
  refine ⟨0, ?_⟩
  rintro u ⟨μ, rfl⟩
  have hcost :
      PublicCoinHasCostRounds (PMF.pure (Protocol.output (X := X) (Y := Y) z₀)) C r := by
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · rw [PMF.mem_support_pure_iff] at hp; subst hp; simpa using hC
    · rw [PMF.mem_support_pure_iff] at hp; subst hp; simp
  have hlb : (0 : ℝ) ≤ protoSuccessDist (PMF.pure (Protocol.output z₀)) μ f :=
    Finset.sum_nonneg fun xy _ =>
      mul_nonneg ENNReal.toReal_nonneg (protoSuccessAt_nonneg _ _ _ _)
  refine hlb.trans (le_csSup ⟨1, ?_⟩ ⟨PMF.pure (Protocol.output z₀), hcost, rfl⟩)
  rintro _ ⟨π', _, rfl⟩; exact protoSuccessDist_le_one π' μ f

/-- Shared coordinate-0 projection inequality for any bounded-cost tuple protocol `π`. -/
private theorem protoSuccessDist_tuplePow_le_proj0 {X Y : Type*} [Fintype X] [Fintype Y]
    {μ : PMF (X × Y)} {f : X → Y → Bool} {n : ℕ} (hn : 0 < n) {T : ℝ} (hT : 0 ≤ T)
    (π : PublicCoin (Fin n → X) (Fin n → Y) (Fin n → Bool)) (hcost : PublicCoinHasCost π T)
    {B : ℝ} (hB : ∀ (a : X → (Fin n → X)) (b : Y → (Fin n → Y)),
      protoSuccessDist (π.map fun p => protoMapOut (fun v => v ⟨0, hn⟩) (p.comap a b)) μ f ≤ B) :
    protoSuccessDist π (prodDistPow μ n) (tuplePow f n) ≤ B := by
  classical
  let i0 : Fin n := ⟨0, hn⟩
  let d := ⌊T⌋₊
  have hP : ∀ p ∈ π.support, p.depth ≤ d := fun p hp => (Nat.le_floor_iff hT).mpr (hcost p hp)
  have := finite_protoDepthLe (Fin n → X) (Fin n → Y) (Fin n → Bool) d
  have := Fintype.ofFinite { p : Protocol (Fin n → X) (Fin n → Y) (Fin n → Bool) // p.depth ≤ d }
  let w := restrictPublicCoin π hP
  let n' := n - 1
  let eFin : Fin n ≃ Unit ⊕ Fin n' :=
    { toFun := fun i => if h : i.val = 0 then Sum.inl () else Sum.inr ⟨i.val - 1, by omega⟩
      invFun := Sum.elim (fun _ => i0) (fun j => ⟨j.val + 1, by omega⟩)
      left_inv := fun i => by
        by_cases h : i.val = 0
        · simp [h, Fin.ext_iff, i0]
        · simp only [h, ↓reduceDIte, Sum.elim_inr]; ext; dsimp; omega
      right_inv := fun s => by
        cases s with
        | inl u => cases u; simp [i0]
        | inr j => simp }
  let combX : X → (Fin n' → X) → (Fin n → X) := fun x0 xR i => Sum.elim (fun _ => x0) xR (eFin i)
  let combY : Y → (Fin n' → Y) → (Fin n → Y) := fun y0 yR i => Sum.elim (fun _ => y0) yR (eFin i)
  let eComb : (X × Y) × ((Fin n' → X) × (Fin n' → Y)) ≃ (Fin n → X) × (Fin n → Y) :=
    { toFun := fun p => (combX p.1.1 p.2.1, combY p.1.2 p.2.2)
      invFun := fun xy => ((xy.1 i0, xy.2 i0),
        (fun j => xy.1 ⟨j.val + 1, by omega⟩, fun j => xy.2 ⟨j.val + 1, by omega⟩))
      left_inv := fun ⟨⟨x0, y0⟩, ⟨xR, yR⟩⟩ => by
        refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
        · simp [combX, eFin, i0]
        · simp [combY, eFin, i0]
        · ext j; simp [combX, eFin]
        · ext j; simp [combY, eFin]
      right_inv := fun ⟨x, y⟩ => by
        refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
        · dsimp [combX, eFin]; split_ifs with h
          · simp [show i = i0 from Fin.ext h]
          · simp [show (⟨i.val - 1 + 1, _⟩ : Fin n) = i from Fin.ext (by dsimp; omega)]
        · dsimp [combY, eFin]; split_ifs with h
          · simp [show i = i0 from Fin.ext h]
          · simp [show (⟨i.val - 1 + 1, _⟩ : Fin n) = i from Fin.ext (by dsimp; omega)] }
  have hprod_split : ∀ (xy0 : X × Y) (xyR : (Fin n' → X) × (Fin n' → Y)),
      (prodDistPow μ n (eComb (xy0, xyR))).toReal =
        (μ xy0).toReal * (prodDistPow μ n' xyR).toReal := fun xy0 xyR => by
    rw [prodDistPow_apply_toReal, prodDistPow_apply_toReal, ← eFin.symm.prod_comp,
      Fintype.prod_sum_type, Fintype.prod_unique]
    simp [eComb, combX, combY, eFin, i0]
  have hstep : protoSuccessDist π (prodDistPow μ n) (tuplePow f n) ≤
      ∑ xyR : (Fin n' → X) × (Fin n' → Y), (prodDistPow μ n' xyR).toReal *
        protoSuccessDist (π.map fun p => protoMapOut (fun v => v i0)
          (p.comap (fun x0 => combX x0 xyR.1) (fun y0 => combY y0 xyR.2))) μ f := by
    simp_rw [protoSuccessDist_eq_sum]
    rw [← eComb.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun xyR _ => Finset.sum_le_sum fun xy0 _ => ?_
    rw [hprod_split, show (μ xy0).toReal * (prodDistPow μ n' xyR).toReal *
        protoSuccessAt π (tuplePow f n) (eComb (xy0, xyR)).1 (eComb (xy0, xyR)).2 =
        (prodDistPow μ n' xyR).toReal * ((μ xy0).toReal *
          protoSuccessAt π (tuplePow f n) (eComb (xy0, xyR)).1 (eComb (xy0, xyR)).2) by ring]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg)
      ENNReal.toReal_nonneg
    rw [protoSuccessAt_eq_sum_subtype π hP]
    let π' := π.map fun p => protoMapOut (fun v => v i0)
      (p.comap (fun x0 => combX x0 xyR.1) (fun y0 => combY y0 xyR.2))
    have hsucc' : protoSuccessAt π' f xy0.1 xy0.2 =
        ∑ q : { p : Protocol (Fin n → X) (Fin n → Y) (Fin n → Bool) // p.depth ≤ d },
          (w q).toReal * (if f xy0.1 xy0.2 = q.1.run (combX xy0.1 xyR.1) (combY xy0.2 xyR.2) i0
            then (1 : ℝ) else 0) := by
      have hmap : π' = w.map fun q => protoMapOut (fun v => v i0)
          (q.1.comap (fun x0 => combX x0 xyR.1) (fun y0 => combY y0 xyR.2)) := by
        dsimp only [π']
        have hcomp : ((fun p : Protocol (Fin n → X) (Fin n → Y) (Fin n → Bool) =>
            protoMapOut (fun v => v i0)
              (p.comap (fun x0 => combX x0 xyR.1) (fun y0 => combY y0 xyR.2))) ∘ Subtype.val) =
            fun q : { p // p.depth ≤ d } => protoMapOut (fun v => v i0)
              (q.1.comap (fun x0 => combX x0 xyR.1) (fun y0 => combY y0 xyR.2)) := rfl
        rw [← hcomp, ← PMF.map_comp]
        congr 1; ext p; rw [PMF.map_apply]
        by_cases hp : p.depth ≤ d
        · rw [tsum_eq_single (⟨p, hp⟩ : { p // p.depth ≤ d })]
          · simp [w, restrictPublicCoin_apply]
          · intro q hq; simp [show p ≠ q.1 from fun h => hq (Subtype.ext h.symm)]
        · have h0 : π p = 0 := (π.apply_eq_zero_iff p).mpr fun hm => hp (hP p hm)
          rw [h0]
          exact (tsum_eq_zero_iff.mpr fun q => by
            simp [show p ≠ q.1 from fun h => hp (h ▸ q.2)]).symm
      rw [protoSuccessAt_eq_sub, hmap, PublicCoin.errorProb, PMF.errorProb, pmf_toOuterMeasure_map,
        PMF.toOuterMeasure_apply_toReal]
      have h1 : (1 : ℝ) = ∑ q, (w q).toReal := (PMF.sum_toReal w).symm
      conv_lhs => arg 1; rw [h1]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, protoMapOut_run, Protocol.run_comap]
      by_cases h : f xy0.1 xy0.2 = q.1.run (combX xy0.1 xyR.1) (combY xy0.2 xyR.2) i0 <;> simp [h]
    rw [hsucc']
    refine Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    by_cases h : tuplePow f n (eComb (xy0, xyR)).1 (eComb (xy0, xyR)).2 =
        q.1.run (eComb (xy0, xyR)).1 (eComb (xy0, xyR)).2
    · have hi0 : f xy0.1 xy0.2 = q.1.run (combX xy0.1 xyR.1) (combY xy0.2 xyR.2) i0 := by
        have := congrFun h i0
        simpa [tuplePow_apply, eComb, combX, combY, eFin, i0] using this
      simp [h, hi0]
    · simp only [h, ↓reduceIte]; split_ifs <;> norm_num
  refine hstep.trans ?_
  calc
    _ ≤ ∑ xyR : (Fin n' → X) × (Fin n' → Y), (prodDistPow μ n' xyR).toReal * B :=
      Finset.sum_le_sum fun xyR _ =>
        mul_le_mul_of_nonneg_left (hB (fun x0 => combX x0 xyR.1) (fun y0 => combY y0 xyR.2))
          ENNReal.toReal_nonneg
    _ = B := by rw [← Finset.sum_mul, PMF.sum_toReal, one_mul]

/-- Projecting a tuple protocol for `tuplePow f n` (`n ≥ 1`) onto coordinate `0` bounds its
success probability by `(1 + advDist μ T f) / 2`. -/
theorem sucDist_tuplePow_le_half_one_add_advDist {X Y : Type*} [Fintype X] [Fintype Y]
    {μ : PMF (X × Y)} {f : X → Y → Bool} {n : ℕ} (hn : 0 < n) {T : ℝ} (hT : 0 ≤ T) :
    sucDist (prodDistPow μ n) T (tuplePow f n) ≤ (1 + advDist μ T f) / 2 := by
  have hne : { v : ℝ | ∃ π : PublicCoin (Fin n → X) (Fin n → Y) (Fin n → Bool),
      PublicCoinHasCost π T ∧
        v = protoSuccessDist π (prodDistPow μ n) (tuplePow f n) }.Nonempty := by
    refine ⟨_, PMF.pure (Protocol.output (fun _ => false)), fun p hp => ?_, rfl⟩
    rw [PMF.mem_support_pure_iff] at hp; subst hp; simpa using hT
  refine csSup_le hne ?_
  rintro _ ⟨π, hcost, rfl⟩
  refine protoSuccessDist_tuplePow_le_proj0 hn hT π hcost fun a b => ?_
  have hcost' : PublicCoinHasCost
      (π.map fun p => protoMapOut (fun v => v ⟨0, hn⟩) (p.comap a b)) T := by
    intro p hp; rw [PMF.mem_support_map_iff] at hp
    rcases hp with ⟨p₀, hp₀, rfl⟩; simpa using hcost p₀ hp₀
  have hadv' := protoAdvDist_le_advDist (μ := μ) (f := f) hcost'
  rw [protoAdvDist_eq_two_mul_success_sub_one] at hadv'
  linarith

/-- Bounded-round version of `sucDist_tuplePow_le_half_one_add_advDist`. -/
theorem sucDistRounds_tuplePow_le_half_one_add_advDistRounds {X Y : Type*}
    [Fintype X] [Fintype Y] {μ : PMF (X × Y)} {f : X → Y → Bool} {r n : ℕ}
    (hn : 0 < n) {T : ℝ} (hT : 0 ≤ T) :
    sucDistRounds r (prodDistPow μ n) T (tuplePow f n) ≤ (1 + advDistRounds r μ T f) / 2 := by
  have hne : { v : ℝ | ∃ π : PublicCoin (Fin n → X) (Fin n → Y) (Fin n → Bool),
      PublicCoinHasCostRounds π T r ∧
        v = protoSuccessDist π (prodDistPow μ n) (tuplePow f n) }.Nonempty := by
    refine ⟨_, PMF.pure (Protocol.output (fun _ => false)), ⟨fun p hp => ?_, fun p hp => ?_⟩, rfl⟩
    · rw [PMF.mem_support_pure_iff] at hp; subst hp; simpa using hT
    · rw [PMF.mem_support_pure_iff] at hp; subst hp; simp
  refine csSup_le hne ?_
  rintro _ ⟨π, hcost, rfl⟩
  refine protoSuccessDist_tuplePow_le_proj0 hn hT π hcost.1 fun a b => ?_
  have hcost' : PublicCoinHasCostRounds
      (π.map fun p => protoMapOut (fun v => v ⟨0, hn⟩) (p.comap a b)) T r := by
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · rw [PMF.mem_support_map_iff] at hp
      rcases hp with ⟨p₀, hp₀, rfl⟩; simpa using hcost.1 p₀ hp₀
    · rw [PMF.mem_support_map_iff] at hp
      rcases hp with ⟨p₀, hp₀, rfl⟩
      rw [protoMapOut_rounds, protocolRounds_comap]; exact hcost.2 p₀ hp₀
  have hadv' := protoAdvDist_le_advDistRounds (μ := μ) (f := f) hcost'
  rw [protoAdvDist_eq_two_mul_success_sub_one] at hadv'
  linarith

/-- Common Step 1 + Step 2 core on `Type 0` for alternating bit-protocol distributions. -/
theorem step12_bit_core {Δ_ss : ℝ}
    (hss : ∀ {X Y : Type} [Fintype X] [Fintype Y] {n r : ℕ}, 0 < n → 0 < r →
      ∀ {M : Fin (r + 1) → Type} [∀ j, Fintype (M j)] [∀ j, Nonempty (M j)]
        {μ : PMF (X × Y)}
        {p : PMF ((Fin n → X) × (Fin n → Y) × Transcript M)},
        IsProtocolDist p → margXY p = prodDistPow μ n →
        ∀ (f : X → Y → Bool) {I M_val : ℝ}, 1 ≤ I → 0 ≤ M_val →
        marginalInfo I p (xorPow f n) ≤ (M_val : EReal) →
      ∃ (M' : Fin (r + 1) → Type) (_ : ∀ j, Fintype (M' j)) (_ : ∀ j, Nonempty (M' j))
        (p' : PMF (X × Y × Transcript M')),
        (∀ j : Fin (r + 1), 1 < j.val → M' j = M j) ∧
        IsProtocolDist p' ∧ margXY p' = μ ∧
        marginalInfo I p' f ≤
          ((M_val / n + Δ_ss * I * (1 + Real.logb 2 (max 1 (M_val / (n * I)))) : ℝ) : EReal))
    {X Y : Type} [Fintype X] [Fintype Y]
    {μ : PMF (X × Y)} {f : X → Y → Bool} {n : ℕ} (hn : 0 < n)
    {κ T : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hT0 : 0 ≤ T)
    (hadv : Real.exp (-κ * (n : ℝ)) ≤ advDist (prodDistPow μ n) T (xorPow f n)) :
    let d := ⌊T⌋₊
    let I := max 1 (T / (n : ℝ))
    let α₀ := 1300 + Δ_ss * (1 + Real.logb 2 1300)
    ∃ (M' : Fin (2 * d + 2 + 1) → Type) (_ : ∀ j, Fintype (M' j)) (_ : ∀ j, Nonempty (M' j))
      (p' : PMF (X × Y × Transcript M')),
      (∀ j : Fin (2 * d + 2 + 1), 1 < j.val → M' j = Bool) ∧
      IsProtocolDist p' ∧ margXY p' = μ ∧
      marginalInfo I p' f ≤ ((α₀ * I : ℝ) : EReal) := by
  classical
  intro d I α₀
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hI_ge1 : 1 ≤ I := le_max_left _ _
  have hI_pos : 0 < I := by linarith
  have hT_le_In : T ≤ I * (n : ℝ) := (div_le_iff₀ hn_pos).mp (le_max_right _ _)
  have hexp_lt : Real.exp (-2 * κ * (n : ℝ)) < Real.exp (-κ * (n : ℝ)) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  have hne : { v : ℝ | ∃ π : PublicCoin (Fin n → X) (Fin n → Y) Bool,
      PublicCoinHasCost π T ∧ v = protoAdvDist π (prodDistPow μ n) (xorPow f n) }.Nonempty := by
    refine ⟨_, PMF.pure (Protocol.output false), fun p hp => ?_, rfl⟩
    rw [PMF.mem_support_pure_iff] at hp; subst hp; simpa using hT0
  obtain ⟨_, ⟨π, hπ_cost, rfl⟩, hπ_gt⟩ := exists_lt_of_lt_csSup hne (lt_of_lt_of_le hexp_lt hadv)
  obtain ⟨proto, hproto_mem, hproto_ge⟩ := exists_det_proto_ge_advDist (μ := prodDistPow μ n)
    (f := xorPow f n) hπ_cost
  have hd_le : proto.depth ≤ d := (Nat.le_floor_iff hT0).mpr (hπ_cost proto hproto_mem)
  obtain ⟨M, _, _, p, hM_bool, hp_proto, hp_xy, hp_comm, hp_adv⟩ :=
    detProto_to_bitProtocolDist (prodDistPow μ n) (xorPow f n) proto hd_le
  have hA_gt : Real.exp (-2 * κ * (n : ℝ)) < expectedCondAdv p (xorPow f n) :=
    lt_of_lt_of_le hπ_gt (hproto_ge.trans hp_adv)
  have hA_pos : 0 < expectedCondAdv p (xorPow f n) := lt_trans (Real.exp_pos _) hA_gt
  have hstep1 := thm_construct_rect_dist hp_proto hp_comm (xorPow f n) hI_ge1 hA_pos
  have hlog_lb : -4 * κ * (n : ℝ) ≤ Real.logb 2 (expectedCondAdv p (xorPow f n)) := by
    have hlog1 : Real.logb 2 (Real.exp (-2 * κ * (n : ℝ))) ≤
        Real.logb 2 (expectedCondAdv p (xorPow f n)) :=
      Real.logb_le_logb_of_le (by norm_num) (Real.exp_pos _) hA_gt.le
    rw [Real.logb, Real.log_exp] at hlog1
    have hln2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hκn_nn : 0 ≤ κ * (n : ℝ) := by positivity
    have hdiv : -4 * κ * (n : ℝ) ≤ (-2 * κ * (n : ℝ)) / Real.log 2 := by
      rw [le_div_iff₀ (Real.log_pos (by norm_num))]; nlinarith
    linarith
  have hd_real : (d : ℝ) ≤ T := Nat.floor_le hT0
  have hIn_ge1 : 1 ≤ I * (n : ℝ) := one_le_mul_of_one_le_of_one_le hI_ge1 hn_ge1
  have hMval_le : 2 * ((2 * d + 2 : ℕ) : ℝ) -
      (1 + 12 / deltaConst) * I * Real.logb 2 (expectedCondAdv p (xorPow f n)) + 560 * I ≤
      1300 * I * (n : ℝ) := by
    have h2d : 2 * ((2 * d + 2 : ℕ) : ℝ) ≤ 8 * I * (n : ℝ) := by push_cast; linarith
    have h181 : 1 + 12 / deltaConst = 181 := by simp only [deltaConst_eq_val]; norm_num
    rw [h181]
    have hterm2 : -(181 * I * Real.logb 2 (expectedCondAdv p (xorPow f n))) ≤
        724 * I * (n : ℝ) := by
      have h1 : 181 * I * (-4 * κ * (n : ℝ)) ≤
          181 * I * Real.logb 2 (expectedCondAdv p (xorPow f n)) :=
        mul_le_mul_of_nonneg_left hlog_lb (by positivity)
      have h2 : 724 * κ * (I * (n : ℝ)) ≤ 724 * (I * (n : ℝ)) := by nlinarith
      linarith
    have h560 : 560 * I ≤ 560 * I * (n : ℝ) := le_mul_of_one_le_right (by positivity) hn_ge1
    linarith
  have hM_ub : marginalInfo I p (xorPow f n) ≤ ((1300 * I * (n : ℝ) : ℝ) : EReal) :=
    hstep1.trans (EReal.coe_le_coe_iff.mpr hMval_le)
  obtain ⟨M', hFM', hNM', p', hM'_eq, hp'_proto, hp'_xy, hp'_M⟩ :=
    hss hn (by omega : 0 < 2 * d + 2) hp_proto hp_xy f hI_ge1 (by positivity) hM_ub
  refine ⟨M', hFM', hNM', p', fun j hj => (hM'_eq j hj).trans (hM_bool j hj),
    hp'_proto, hp'_xy, hp'_M.trans (le_of_eq ?_)⟩
  congr 1
  have hdiv1 : 1300 * I * (n : ℝ) / (n : ℝ) = 1300 * I := by field_simp [hn_pos.ne']
  have hdiv2 : 1300 * I * (n : ℝ) / ((n : ℝ) * I) = 1300 := by
    field_simp [hn_pos.ne', hI_pos.ne']
  rw [hdiv1, hdiv2, max_eq_right (by norm_num : (1 : ℝ) ≤ 1300)]
  dsimp only [α₀]; ring

/-- Contradiction core for `thm_main_round` (`r ≥ 2`) on an Alice-first deterministic protocol. -/
theorem main_round_contra {Δ_ss Δ_br κ C T I : ℝ} {r n d : ℕ}
    (hss : ∀ {X Y : Type} [Fintype X] [Fintype Y] {n r : ℕ}, 0 < n → 0 < r →
      ∀ {M : Fin (r + 1) → Type} [∀ j, Fintype (M j)] [∀ j, Nonempty (M j)]
        {μ : PMF (X × Y)}
        {p : PMF ((Fin n → X) × (Fin n → Y) × Transcript M)},
        IsProtocolDist p → margXY p = prodDistPow μ n →
        ∀ (f : X → Y → Bool) {I M_val : ℝ}, 1 ≤ I → 0 ≤ M_val →
        marginalInfo I p (xorPow f n) ≤ (M_val : EReal) →
      ∃ (M' : Fin (r + 1) → Type) (_ : ∀ j, Fintype (M' j)) (_ : ∀ j, Nonempty (M' j))
        (p' : PMF (X × Y × Transcript M')),
        (∀ j : Fin (r + 1), 1 < j.val → M' j = M j) ∧
        IsProtocolDist p' ∧ margXY p' = μ ∧
        marginalInfo I p' f ≤
          ((M_val / n + Δ_ss * I * (1 + Real.logb 2 (max 1 (M_val / (n * I)))) : ℝ) : EReal))
    (hbr : ∀ {X Y : Type} [Fintype X] [Fintype Y] {r : ℕ} (_hr : 2 ≤ r)
      {M : Fin (r + 1) → Type} [∀ j, Fintype (M j)] [∀ j, Nonempty (M j)]
      (_hMr : M ⟨r, by omega⟩ = Bool)
      {p : PMF (X × Y × Transcript M)} (_hp : IsProtocolDist p)
      {f : X → Y → Bool} {I : ℝ} (_hI : 1 ≤ I),
      marginalInfo I p f ≤ (((1300 + Δ_ss * (1 + Real.logb 2 1300)) * I : ℝ) : EReal) →
      1 / Δ_br ≤ advDistRounds r (margXY p) (Δ_br * (r : ℝ) * (I + Real.logb 2 (r : ℝ))) f)
    (hn : 0 < n) (hr2 : 2 ≤ r) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hT0 : 0 ≤ T)
    (hd_le_T : (d : ℝ) ≤ T) (hI_ge1 : 1 ≤ I) (hT_le_In : T ≤ I * (n : ℝ))
    (hΔ_br_pos : 0 < Δ_br)
    (hcost_le : Δ_br * (r : ℝ) * (I + Real.logb 2 (r : ℝ)) ≤ C) (hκ_lt : κ < 1 / Δ_br)
    {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (ν : PMF (A × B)) (g : A → B → Bool) (pr : Protocol (Fin n → A) (Fin n → B) Bool)
    (hpd : pr.depth ≤ d) (hpr : protocolRounds pr ≤ r)
    (hnb : ∀ s p₀ p₁, pr ≠ Protocol.bob s p₀ p₁)
    (hpr_gt : Real.exp (-2 * κ * (n : ℝ)) < protoAdvDist (PMF.pure pr) (prodDistPow ν n)
      (xorPow g n))
    (hν_lt : advDistRounds r ν C g < κ) : False := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hI_pos : 0 < I := by linarith
  have hlogr_nn : 0 ≤ Real.logb 2 (r : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ r))
  obtain ⟨M, _, _, p, hMr, hp_proto, hp_xy, hp_comm, hp_adv⟩ :=
    detProto_to_roundProtocolDist (prodDistPow ν n) (xorPow g n) hr2 pr hpd hpr hnb
  have hA_gt : Real.exp (-2 * κ * (n : ℝ)) < expectedCondAdv p (xorPow g n) :=
    lt_of_lt_of_le hpr_gt hp_adv
  have hA_pos : 0 < expectedCondAdv p (xorPow g n) := lt_trans (Real.exp_pos _) hA_gt
  have hstep1 := thm_construct_rect_dist hp_proto hp_comm (xorPow g n) hI_ge1 hA_pos
  have hlog_lb : -4 * κ * (n : ℝ) ≤ Real.logb 2 (expectedCondAdv p (xorPow g n)) := by
    have hlog1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (Real.exp_pos _) hA_gt.le
    rw [Real.logb, Real.log_exp] at hlog1
    have hln2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hκn_nn : 0 ≤ κ * (n : ℝ) := by positivity
    have hdiv : -4 * κ * (n : ℝ) ≤ (-2 * κ * (n : ℝ)) / Real.log 2 := by
      rw [le_div_iff₀ (Real.log_pos (by norm_num))]; nlinarith
    linarith
  have hMval_le : 2 * (d : ℝ) -
      (1 + 12 / deltaConst) * I * Real.logb 2 (expectedCondAdv p (xorPow g n)) + 560 * I ≤
      1300 * I * (n : ℝ) := by
    have h181 : 1 + 12 / deltaConst = 181 := by simp only [deltaConst_eq_val]; norm_num
    rw [h181]
    have hterm2 : -(181 * I * Real.logb 2 (expectedCondAdv p (xorPow g n))) ≤
        724 * I * (n : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hlog_lb (show 0 ≤ 181 * I by positivity)
      have h2 : 724 * κ * (I * (n : ℝ)) ≤ 724 * (I * (n : ℝ)) := by nlinarith
      linarith
    have h560 : 560 * I ≤ 560 * I * (n : ℝ) := le_mul_of_one_le_right (by positivity) hn_ge1
    linarith
  have hM_ub : marginalInfo I p (xorPow g n) ≤ ((1300 * I * (n : ℝ) : ℝ) : EReal) :=
    hstep1.trans (EReal.coe_le_coe_iff.mpr hMval_le)
  obtain ⟨M', _, _, p', hM'_eq, hp'_proto, hp'_xy, hp'_M⟩ :=
    hss hn (by omega : 0 < r) hp_proto hp_xy g hI_ge1 (by positivity) hM_ub
  have hp'_M' : marginalInfo I p' g ≤
    (((1300 + Δ_ss * (1 + Real.logb 2 1300)) * I : ℝ) : EReal) := by
    refine hp'_M.trans (le_of_eq ?_)
    congr 1
    have hdiv1 : 1300 * I * (n : ℝ) / (n : ℝ) = 1300 * I := by field_simp [hn_pos.ne']
    have hdiv2 : 1300 * I * (n : ℝ) / ((n : ℝ) * I) = 1300 := by
      field_simp [hn_pos.ne', hI_pos.ne']
    rw [hdiv1, hdiv2, max_eq_right (by norm_num : (1 : ℝ) ≤ 1300)]; ring
  have hM'r : M' ⟨r, by omega⟩ = Bool := (hM'_eq ⟨r, by omega⟩ (by dsimp; omega)).trans hMr
  have hbr_lb := hbr hr2 hM'r hp'_proto hI_ge1 hp'_M'
  rw [hp'_xy] at hbr_lb
  have hmono := advDistRounds_mono r ν (by positivity) hcost_le g
  linarith

/-- Exponential sum bound `exp(-n/16) + exp(-κ₀ * n / 4) < exp(-κ * n)` for large `n`. -/
theorem exp_sum_lt_exp_of_large {κ₀ κ : ℝ} {n : ℕ}
    (hκ₀ : 0 < κ₀) (_hκ : 0 < κ) (hκ_1 : κ ≤ 1 / 32) (hκ_2 : κ ≤ κ₀ / 8)
    (hn_large : max (32 : ℝ) (8 / κ₀) ≤ (n : ℝ)) :
    Real.exp (-(n : ℝ) / 16) + Real.exp (-κ₀ * (n : ℝ) / 4) < Real.exp (-κ * (n : ℝ)) := by
  have hn1 : (32 : ℝ) ≤ (n : ℝ) := le_trans (le_max_left _ _) hn_large
  have hn2 : 8 / κ₀ ≤ (n : ℝ) := le_trans (le_max_right _ _) hn_large
  have hln2_lt1 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hhalf_eq : (1 / 2 : ℝ) * Real.exp (-κ * (n : ℝ)) =
      Real.exp (-Real.log 2 - κ * (n : ℝ)) := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, Real.exp_log (by norm_num), inv_eq_one_div,
      neg_mul]
  have h1 : Real.exp (-(n : ℝ) / 16) < (1 / 2 : ℝ) * Real.exp (-κ * (n : ℝ)) := by
    rw [hhalf_eq]
    have hκn : κ * (n : ℝ) ≤ (n : ℝ) / 32 := by nlinarith
    exact Real.exp_lt_exp.mpr (by linarith)
  have h2 : Real.exp (-κ₀ * (n : ℝ) / 4) < (1 / 2 : ℝ) * Real.exp (-κ * (n : ℝ)) := by
    rw [hhalf_eq]
    have hκ₀n : 8 ≤ κ₀ * (n : ℝ) := by have := (div_le_iff₀ hκ₀).mp hn2; linarith
    have hκn : κ * (n : ℝ) ≤ κ₀ * (n : ℝ) / 8 := by nlinarith
    exact Real.exp_lt_exp.mpr (by linarith)
  linarith

/-- Small-`n` direct-product bound: `(1 + κ) / 2 < exp(-κ * n)` when `κ * n ≤ 1 / 4`. -/
theorem half_one_add_lt_exp_neg {κ : ℝ} {n : ℕ}
    (hκ1 : κ ≤ 1 / 4) (hκn : κ * (n : ℝ) ≤ 1 / 4) :
    (1 + κ) / 2 < Real.exp (-κ * (n : ℝ)) := by
  have hexp : 1 - κ * (n : ℝ) ≤ Real.exp (-κ * (n : ℝ)) := by
    linarith [Real.add_one_le_exp (-κ * (n : ℝ))]
  linarith

/-- Zero-round (`r = 0`) XOR bound: if `advDistRounds 0 μ C f < κ`, then
`advDistRounds 0 (prodDistPow μ n) 0 (xorPow f n) < exp(-κ * n)`. -/
theorem advDistRounds_zero_xorPow_lt {X Y : Type*} [Fintype X] [Fintype Y]
    {μ : PMF (X × Y)} {f : X → Y → Bool} {C κ : ℝ} {n : ℕ}
    (hn : 0 < n) (hC : 0 ≤ C) (hκ0 : 0 < κ) (hκ3 : κ ≤ 1 / 3)
    (hadv : advDistRounds 0 μ C f < κ) :
    advDistRounds 0 (prodDistPow μ n) 0 (xorPow f n) < Real.exp (-κ * (n : ℝ)) := by
  have hbias_lt : |∑ xy : X × Y, (μ xy).toReal * boolSign (f xy.1 xy.2)| < κ := by
    have hcost : ∀ b : Bool,
        PublicCoinHasCostRounds (PMF.pure (Protocol.output (X := X) (Y := Y) b)) C 0 := fun b =>
      ⟨fun p hp => by rw [PMF.mem_support_pure_iff] at hp; subst hp; simpa using hC,
       fun p hp => by rw [PMF.mem_support_pure_iff] at hp; subst hp; simp⟩
    have hf : ∑ xy : X × Y, (μ xy).toReal * boolSign (f xy.1 xy.2) < κ := by
      have h1 := (protoAdvDist_le_advDistRounds (μ := μ) (f := f) (hcost false)).trans_lt hadv
      rw [protoAdvDist_pure] at h1
      simpa [Protocol.run_output] using h1
    have ht : -(∑ xy : X × Y, (μ xy).toReal * boolSign (f xy.1 xy.2)) < κ := by
      have h1 := (protoAdvDist_le_advDistRounds (μ := μ) (f := f) (hcost true)).trans_lt hadv
      rw [protoAdvDist_pure] at h1
      have hneg : ∑ xy : X × Y, (μ xy).toReal *
          boolSign (xor ((Protocol.output true : Protocol X Y Bool).run xy.1 xy.2) (f xy.1 xy.2)) =
          -(∑ xy : X × Y, (μ xy).toReal * boolSign (f xy.1 xy.2)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun xy _ => ?_
        simp only [Protocol.run_output]; rw [boolSign_xor, boolSign_true]; ring
      rwa [hneg] at h1
    exact abs_lt.mpr ⟨by linarith, hf⟩
  have hprod_eq : ∑ xy : (Fin n → X) × (Fin n → Y),
      (prodDistPow μ n xy).toReal * boolSign (xorPow f n xy.1 xy.2) =
      (∑ xy : X × Y, (μ xy).toReal * boolSign (f xy.1 xy.2)) ^ n := by
    let e : (Fin n → X × Y) ≃ (Fin n → X) × (Fin n → Y) :=
      { toFun := fun z => (fun i => (z i).1, fun i => (z i).2)
        invFun := fun xy i => (xy.1 i, xy.2 i)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← e.sum_comp]
    have hrew : ∀ z : Fin n → X × Y,
        (prodDistPow μ n (e z)).toReal * boolSign (xorPow f n (e z).1 (e z).2) =
        ∏ i : Fin n, ((μ (z i)).toReal * boolSign (f (z i).1 (z i).2)) := fun z => by
      rw [Finset.prod_mul_distrib, prodDistPow_apply_toReal, boolSign_xorPow]; rfl
    simp_rw [hrew, ← Fintype.prod_sum (fun (_ : Fin n) (xy : X × Y) =>
      (μ xy).toReal * boolSign (f xy.1 xy.2))]
    simp [Finset.prod_const]
  have hne : { v : ℝ | ∃ π : PublicCoin (Fin n → X) (Fin n → Y) Bool,
      PublicCoinHasCostRounds π 0 0 ∧
        v = protoAdvDist π (prodDistPow μ n) (xorPow f n) }.Nonempty := by
    refine ⟨_, PMF.pure (Protocol.output false), ⟨fun p hp => ?_, fun p hp => ?_⟩, rfl⟩
    · rw [PMF.mem_support_pure_iff] at hp; subst hp; simp
    · rw [PMF.mem_support_pure_iff] at hp; subst hp; simp
  have hle_pow : advDistRounds 0 (prodDistPow μ n) 0 (xorPow f n) ≤ κ ^ n := by
    refine csSup_le hne ?_
    rintro _ ⟨π, hcost, rfl⟩
    obtain ⟨proto, hpmem, hge⟩ := exists_det_proto_ge_advDist (μ := prodDistPow μ n)
      (f := xorPow f n) hcost.1
    have hr0 : protocolRounds proto = 0 := Nat.eq_zero_of_le_zero (hcost.2 proto hpmem)
    cases proto with
    | alice _ _ _ => simp [protocolRounds_eq_aux] at hr0
    | bob _ _ _ => simp [protocolRounds_eq_aux] at hr0
    | output b =>
      refine hge.trans ?_
      rw [protoAdvDist_pure]
      have hfac : ∑ xy : (Fin n → X) × (Fin n → Y),
          (prodDistPow μ n xy).toReal * boolSign (xor b (xorPow f n xy.1 xy.2)) =
          boolSign b * (∑ xy : X × Y, (μ xy).toReal * boolSign (f xy.1 xy.2)) ^ n := by
        rw [← hprod_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun xy _ => by rw [boolSign_xor]; ring
      simp only [Protocol.run_output]
      rw [hfac]
      calc
        boolSign b * (∑ xy : X × Y, (μ xy).toReal * boolSign (f xy.1 xy.2)) ^ n
          ≤ |boolSign b * (∑ xy : X × Y, (μ xy).toReal * boolSign (f xy.1 xy.2)) ^ n| :=
            le_abs_self _
        _ = |∑ xy : X × Y, (μ xy).toReal * boolSign (f xy.1 xy.2)| ^ n := by
            rw [abs_mul, abs_boolSign, one_mul, abs_pow]
        _ ≤ κ ^ n := pow_le_pow_left₀ (abs_nonneg _) hbias_lt.le n
  have hκ_lt_exp : κ < Real.exp (-κ) := by
    have hexp : 1 - κ ≤ Real.exp (-κ) := by linarith [Real.add_one_le_exp (-κ)]
    linarith
  have hpow_lt : κ ^ n < Real.exp (-κ * (n : ℝ)) := by
    calc
      κ ^ n < (Real.exp (-κ)) ^ n := pow_lt_pow_left₀ hκ_lt_exp hκ0.le hn.ne'
      _ = Real.exp (-κ * (n : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
  exact lt_of_le_of_lt hle_pow hpow_lt

end MainTheoremsHelpers

end Papers.arxiv_2312_03076
