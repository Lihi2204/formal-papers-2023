module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingzhou Sun, Lehan Wang, Zhaojun Nan,
   Yuxuan Sun, Sheng Zhou, Zhisheng Niu, "Optimizing Task-Specific Timeliness With Edge-Assisted
   Scheduling for Status Update", arXiv:2310.18895 (v1), https://arxiv.org/abs/2310.18895.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_18895.Defs
public import PaperLib.Optimization.Convex.FenchelRockafellar

import PaperLib.Analysis.Convex.PerspectiveRecession
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Convexity of P4, Slater Regularity, and KKT Conditions

Formalization of Lemma 1 (`\label{thm_1}`), Slater regularity, KKT multiplier existence,
Theorem 1 (`\label{thm-lagrange}`), and Remark 1 (`\label{eq2-1}`) for optimization problem P4.

## Main declarations

* `Papers.«arxiv-2310.18895».convexOn_extCumPenalty`
* `Papers.«arxiv-2310.18895».p4_single_term_convexOn`
* `Papers.«arxiv-2310.18895».lemma_thm_1_convex_p4Obj`
* `Papers.«arxiv-2310.18895».p4_hasSlaterCondition`
* `Papers.«arxiv-2310.18895».theorem_thm_lagrange`
* `Papers.«arxiv-2310.18895».remark_kkt_interior`

## Source correspondence

* `2-Bound.tex` (`\label{thm_1}`, `\label{lagrange}`, `\label{thm-lagrange}`, `\label{KKT-final-2}`,
  `\label{eq1-3}`, `\label{eq1-4}`, `\label{eq2-1}`)
* `Appendix.tex` (`\label{app-1}`, `\label{app-1-2}`, `\label{KKT-1}`, `\label{eq1-2}`,
  `\label{KKT-final}`)
-/

namespace Papers.arxiv_2310_18895

open Filter Set Topology
open scoped BigOperators

public section
noncomputable section

/-! ### Section 1: Convexity of `extCumPenalty` and Problem P4 (`Lemma \ref{thm_1}`) -/

private lemma convexOn_extCumPenalty_le {f_tilde : ℝ → ℝ} {S : Set ℝ} (hS : Convex ℝ S)
    (h0 : (0 : ℝ) ∈ S) (hf : MonotoneOn f_tilde S) {x y a b : ℝ} (hx : x ∈ S) (hy : y ∈ S)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (hxy : x ≤ y) :
    extCumPenalty f_tilde (a * x + b * y) ≤
      a * extCumPenalty f_tilde x + b * extCumPenalty f_tilde y := by
  set z : ℝ := a * x + b * y
  have hzS : z ∈ S := hS hx hy ha hb hab
  have hxz : x ≤ z := by
    have h1 : x = (a + b) * x := by rw [hab, one_mul]
    nlinarith
  have hzy : z ≤ y := by
    have h1 : y = (a + b) * y := by rw [hab, one_mul]
    nlinarith
  have hi0x : IntervalIntegrable f_tilde MeasureTheory.volume 0 x :=
    (hf.mono (hS.ordConnected.uIcc_subset h0 hx)).intervalIntegrable
  have hi0z : IntervalIntegrable f_tilde MeasureTheory.volume 0 z :=
    (hf.mono (hS.ordConnected.uIcc_subset h0 hzS)).intervalIntegrable
  have hi0y : IntervalIntegrable f_tilde MeasureTheory.volume 0 y :=
    (hf.mono (hS.ordConnected.uIcc_subset h0 hy)).intervalIntegrable
  have hixz : IntervalIntegrable f_tilde MeasureTheory.volume x z :=
    (hf.mono (hS.ordConnected.uIcc_subset hx hzS)).intervalIntegrable
  have hizy : IntervalIntegrable f_tilde MeasureTheory.volume z y :=
    (hf.mono (hS.ordConnected.uIcc_subset hzS hy)).intervalIntegrable
  have hsub1 : extCumPenalty f_tilde z - extCumPenalty f_tilde x =
      ∫ t in x..z, f_tilde t := by
    simp only [extCumPenalty_def]
    exact intervalIntegral.integral_interval_sub_left hi0z hi0x
  have hsub2 : extCumPenalty f_tilde y - extCumPenalty f_tilde z =
      ∫ t in z..y, f_tilde t := by
    simp only [extCumPenalty_def]
    exact intervalIntegral.integral_interval_sub_left hi0y hi0z
  have hle1 : ∫ t in x..z, f_tilde t ≤ (z - x) * f_tilde z := by
    have hm := intervalIntegral.integral_mono_on hxz hixz intervalIntegrable_const
      fun t ht ↦ hf (hS.ordConnected.uIcc_subset hx hzS (Set.uIcc_of_le hxz ▸ ht)) hzS ht.2
    simpa [intervalIntegral.integral_const, smul_eq_mul] using hm
  have hle2 : (y - z) * f_tilde z ≤ ∫ t in z..y, f_tilde t := by
    have hm := intervalIntegral.integral_mono_on hzy intervalIntegrable_const hizy
      fun t ht ↦ hf hzS (hS.ordConnected.uIcc_subset hzS hy (Set.uIcc_of_le hzy ▸ ht)) ht.1
    simpa [intervalIntegral.integral_const, smul_eq_mul] using hm
  have hmul1 : a * (extCumPenalty f_tilde z - extCumPenalty f_tilde x) ≤
      a * ((z - x) * f_tilde z) :=
    mul_le_mul_of_nonneg_left (hsub1 ▸ hle1) ha
  have hmul2 : b * ((y - z) * f_tilde z) ≤
      b * (extCumPenalty f_tilde y - extCumPenalty f_tilde z) :=
    mul_le_mul_of_nonneg_left (hsub2 ▸ hle2) hb
  have hbal : a * (z - x) = b * (y - z) := by
    have hmul := congrArg (· * (a * x + b * y)) hab
    dsimp only [z]
    linarith
  have heq_bal : a * ((z - x) * f_tilde z) = b * ((y - z) * f_tilde z) := by
    calc
      a * ((z - x) * f_tilde z) = (a * (z - x)) * f_tilde z := by ring
      _ = (b * (y - z)) * f_tilde z := by rw [hbal]
      _ = b * ((y - z) * f_tilde z) := by ring
  have hcomb : a * (extCumPenalty f_tilde z - extCumPenalty f_tilde x) ≤
      b * (extCumPenalty f_tilde y - extCumPenalty f_tilde z) :=
    hmul1.trans (heq_bal.trans_le hmul2)
  have hz_eq : extCumPenalty f_tilde z =
      a * extCumPenalty f_tilde z + b * extCumPenalty f_tilde z := by
    rw [← add_mul, hab, one_mul]
  linarith

private lemma convexOn_extCumPenalty_of_monotoneOn {f_tilde : ℝ → ℝ} {S : Set ℝ}
    (hS : Convex ℝ S) (h0 : (0 : ℝ) ∈ S) (hf : MonotoneOn f_tilde S) :
    ConvexOn ℝ S (extCumPenalty f_tilde) := by
  refine ⟨hS, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rcases le_total x y with hxy | hyx
  · exact convexOn_extCumPenalty_le hS h0 hf hx hy ha hb hab hxy
  · rw [add_comm (a * x), add_comm (a * extCumPenalty f_tilde x)]
    exact convexOn_extCumPenalty_le hS h0 hf hy hx hb ha (add_comm b a ▸ hab) hyx

/-- If `f_tilde` is monotone on `[0, ∞)`, then `extCumPenalty f_tilde` is convex on `[0, ∞)`. -/
theorem convexOn_extCumPenalty_Ici {f_tilde : ℝ → ℝ} (hf : MonotoneOn f_tilde (Set.Ici 0)) :
    ConvexOn ℝ (Set.Ici 0) (extCumPenalty f_tilde) :=
  convexOn_extCumPenalty_of_monotoneOn (convex_Ici 0) (Set.mem_Ici.2 le_rfl) hf

/-- If `f_tilde` is monotone on `ℝ`, then `extCumPenalty f_tilde` is convex on `ℝ`. -/
theorem convexOn_extCumPenalty {f_tilde : ℝ → ℝ} (hf : Monotone f_tilde) :
    ConvexOn ℝ Set.univ (extCumPenalty f_tilde) :=
  convexOn_extCumPenalty_of_monotoneOn convex_univ (Set.mem_univ 0) (hf.monotoneOn _)

/-- Nonnegative pairs `(x, y)` with strictly positive weighted sum `a * x + b * y > 0`. -/
def posActivityCone (a b : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 < a * p.1 + b * p.2 ∧ 0 ≤ p.1 ∧ 0 ≤ p.2}

/-- Definition of `posActivityCone`. -/
theorem posActivityCone_def (a b : ℝ) :
    posActivityCone a b = {p : ℝ × ℝ | 0 < a * p.1 + b * p.2 ∧ 0 ≤ p.1 ∧ 0 ≤ p.2} := by rfl

/-- Membership characterization for `posActivityCone`. -/
@[simp]
theorem mem_posActivityCone_iff {a b : ℝ} {p : ℝ × ℝ} :
    p ∈ posActivityCone a b ↔ 0 < a * p.1 + b * p.2 ∧ 0 ≤ p.1 ∧ 0 ≤ p.2 := by rfl

/-- Convexity of `posActivityCone`. -/
theorem convex_posActivityCone (a b : ℝ) : Convex ℝ (posActivityCone a b) := by
  intro p hp q hq u v hu hv huv
  simp only [mem_posActivityCone_iff, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul] at hp hq ⊢
  refine ⟨?_, by nlinarith [hp.2.1, hq.2.1], by nlinarith [hp.2.2, hq.2.2]⟩
  have heq : a * (u * p.1 + v * q.1) + b * (u * p.2 + v * q.2) =
      u * (a * p.1 + b * p.2) + v * (a * q.1 + b * q.2) := by ring
  rw [heq]
  rcases eq_or_lt_of_le hu with rfl | hu'
  · simp only [zero_add] at huv
    rw [huv]
    simpa using hq.1
  · exact add_pos_of_pos_of_nonneg (mul_pos hu' hp.1) (mul_nonneg hv hq.1.le)

/-- Open half-plane `{(x, y) | 0 < a * x + b * y}` where weighted activity is positive. -/
def posWeightedCone (a b : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 < a * p.1 + b * p.2}

/-- Definition of `posWeightedCone`. -/
theorem posWeightedCone_def (a b : ℝ) :
    posWeightedCone a b = {p : ℝ × ℝ | 0 < a * p.1 + b * p.2} := by rfl

/-- Membership characterization for `posWeightedCone`. -/
@[simp]
theorem mem_posWeightedCone_iff {a b : ℝ} {p : ℝ × ℝ} :
    p ∈ posWeightedCone a b ↔ 0 < a * p.1 + b * p.2 := by rfl

/-- `posWeightedCone a b` is convex. -/
theorem convex_posWeightedCone (a b : ℝ) : Convex ℝ (posWeightedCone a b) := by
  intro p hp q hq u v hu hv huv
  simp only [mem_posWeightedCone_iff, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul] at hp hq ⊢
  have heq : a * (u * p.1 + v * q.1) + b * (u * p.2 + v * q.2) =
      u * (a * p.1 + b * p.2) + v * (a * q.1 + b * q.2) := by ring
  rw [heq]
  rcases eq_or_lt_of_le hu with rfl | hu'
  · simp only [zero_add] at huv
    rw [huv]
    simpa using hq
  · exact add_pos_of_pos_of_nonneg (mul_pos hu' hp) (mul_nonneg hv hq.le)

/-- `posWeightedCone a b` is open in `ℝ × ℝ`. -/
theorem isOpen_posWeightedCone (a b : ℝ) : IsOpen (posWeightedCone a b) :=
  isOpen_lt continuous_const ((continuous_const.mul continuous_fst).add
    (continuous_const.mul continuous_snd))

private def p4TermAffineMap (a b c d : ℝ) : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ) :=
  (LinearMap.toAffineMap
    { toFun := fun p ↦ (a * c * p.1 + b * d * p.2, a * p.1 + b * p.2)
      map_add' := fun p q ↦ by ext <;> simp <;> ring
      map_smul' := fun r p ↦ by ext <;> simp <;> ring }) +
    AffineMap.const ℝ (ℝ × ℝ) ((1 : ℝ), (0 : ℝ))

private lemma p4TermAffineMap_apply (a b c d : ℝ) (p : ℝ × ℝ) :
    p4TermAffineMap a b c d p = (1 + a * c * p.1 + b * d * p.2, a * p.1 + b * p.2) := by
  ext <;> simp [p4TermAffineMap]
  ring

/-- Convexity of the single-device perspective term on the open half-plane `posWeightedCone a b`
when `f_tilde` is monotone on `ℝ`. -/
theorem p4_single_term_convexOn_posWeightedCone {f_tilde : ℝ → ℝ} (hf : Monotone f_tilde)
    (a b c d : ℝ) :
    ConvexOn ℝ (posWeightedCone a b) (fun p : ℝ × ℝ ↦
      (a * p.1 + b * p.2) *
        extCumPenalty f_tilde ((1 + a * c * p.1 + b * d * p.2) / (a * p.1 + b * p.2))) := by
  have hpersp := TauCeti.convexOn_realPerspective (convexOn_extCumPenalty hf)
  have hcomp := hpersp.comp_affineMap (p4TermAffineMap a b c d)
  have hsub : posWeightedCone a b ⊆
      p4TermAffineMap a b c d ⁻¹' {q : ℝ × ℝ | 0 < q.2 ∧ q.2⁻¹ • q.1 ∈ Set.univ} := by
    intro p hp
    simp only [mem_preimage, mem_ofPred_eq, p4TermAffineMap_apply, mem_univ, and_true]
    exact mem_posWeightedCone_iff.1 hp
  refine (hcomp.subset hsub (convex_posWeightedCone a b)).congr fun p hp ↦ ?_
  simp only [Function.comp_apply, p4TermAffineMap_apply]
  rw [TauCeti.realPerspective_of_pos _ (mem_posWeightedCone_iff.1 hp), smul_eq_mul, inv_mul_eq_div]

/-- Convexity of the single-device perspective term on `{(x, y) | 0 ≤ x ∧ 0 ≤ y ∧ 0 < x + y}`
when `f_tilde` is monotone on `[0, ∞)` and `0 < a`, `0 < b`, `0 ≤ c`, `0 ≤ d`. -/
theorem p4_single_term_convexOn {f_tilde : ℝ → ℝ} (hf : MonotoneOn f_tilde (Set.Ici 0))
    {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    ConvexOn ℝ {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ 0 < p.1 + p.2} (fun p : ℝ × ℝ ↦
      (a * p.1 + b * p.2) *
        extCumPenalty f_tilde ((1 + a * c * p.1 + b * d * p.2) / (a * p.1 + b * p.2))) := by
  have hpersp := TauCeti.convexOn_realPerspective (convexOn_extCumPenalty_Ici hf)
  have hcomp := hpersp.comp_affineMap (p4TermAffineMap a b c d)
  have hS : Convex ℝ {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ 0 < p.1 + p.2} := by
    have heq : {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ 0 < p.1 + p.2} = posActivityCone 1 1 := by
      ext p; simp [posActivityCone_def]; tauto
    rw [heq]
    exact convex_posActivityCone 1 1
  have hpos_sum : ∀ p ∈ {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ 0 < p.1 + p.2},
      0 < a * p.1 + b * p.2 := by
    rintro ⟨x, y⟩ ⟨hx, hy, hxy⟩
    rcases eq_or_lt_of_le hx with rfl | hx'
    · simp only [zero_add] at hxy
      simpa using mul_pos hb hxy
    · exact add_pos_of_pos_of_nonneg (mul_pos ha hx') (mul_nonneg hb.le hy)
  have hsub : {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ 0 < p.1 + p.2} ⊆
      p4TermAffineMap a b c d ⁻¹' {q : ℝ × ℝ | 0 < q.2 ∧ q.2⁻¹ • q.1 ∈ Set.Ici 0} := by
    intro p hp
    have hden := hpos_sum p hp
    simp only [mem_preimage, mem_ofPred_eq, p4TermAffineMap_apply, mem_Ici, smul_eq_mul]
    refine ⟨hden, mul_nonneg (inv_nonneg.2 hden.le) ?_⟩
    have h1 : 0 ≤ a * c * p.1 := mul_nonneg (mul_nonneg ha.le hc) hp.1
    have h2 : 0 ≤ b * d * p.2 := mul_nonneg (mul_nonneg hb.le hd) hp.2.1
    linarith
  refine (hcomp.subset hsub hS).congr fun p hp ↦ ?_
  have hden := hpos_sum p hp
  simp only [Function.comp_apply, p4TermAffineMap_apply]
  rw [TauCeti.realPerspective_of_pos _ hden, smul_eq_mul, inv_mul_eq_div]

/-- Convexity of the feasible set `p4Feasible M E_t E_bar`. -/
theorem convex_p4Feasible {ι : Type*} [Fintype ι] (M : ℕ) (E_t E_bar : ι → ℝ) :
    Convex ℝ (p4Feasible M E_t E_bar) := by
  intro ρ hρ σ hσ a b ha hb hab
  rw [mem_p4Feasible_iff] at hρ hσ ⊢
  refine ⟨?_, fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_⟩
  · simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc
      ∑ n : ι, (a * ρ.2 n + b * σ.2 n) * E_bar n / E_t n
          = a * (∑ n : ι, ρ.2 n * E_bar n / E_t n) +
            b * (∑ n : ι, σ.2 n * E_bar n / E_t n) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun n _ ↦ by ring
      _ ≤ a * (M : ℝ) + b * (M : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left hρ.1 ha) (mul_le_mul_of_nonneg_left hσ.1 hb)
      _ = (M : ℝ) := by rw [← add_mul, hab, one_mul]
  · simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    have h1 := hρ.2.1 n
    have h2 := hσ.2.1 n
    nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]
  · simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [hρ.2.2.1 n, hσ.2.2.1 n]
  · simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [hρ.2.2.2 n, hσ.2.2.2 n]

/-- Convexity of the active feasible set `p4ActiveFeasible M E_t E_bar`. -/
theorem convex_p4ActiveFeasible {ι : Type*} [Fintype ι] (M : ℕ) (E_t E_bar : ι → ℝ) :
    Convex ℝ (p4ActiveFeasible M E_t E_bar) := by
  intro ρ hρ σ hσ a b ha hb hab
  rw [mem_p4ActiveFeasible_iff] at hρ hσ ⊢
  refine ⟨convex_p4Feasible M E_t E_bar hρ.1 hσ.1 ha hb hab, fun n ↦ ?_⟩
  simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  have heq : a * ρ.1 n + b * σ.1 n + (a * ρ.2 n + b * σ.2 n) =
      a * (ρ.1 n + ρ.2 n) + b * (σ.1 n + σ.2 n) := by ring
  rw [heq]
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp only [zero_add] at hab
    rw [hab]
    simpa using hσ.2 n
  · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hρ.2 n)) (mul_nonneg hb (hσ.2 n).le)

private lemma convexOn_finset_sum {E κ : Type*} [AddCommMonoid E] [Module ℝ E]
    {S : Set E} (hS : Convex ℝ S) {s : Finset κ} {f : κ → E → ℝ}
    (hf : ∀ i ∈ s, ConvexOn ℝ S (f i)) :
    ConvexOn ℝ S (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using convexOn_const (0 : ℝ) hS
  | @insert i s hi ih =>
    have hrest : ConvexOn ℝ S (fun x ↦ ∑ j ∈ s, f j x) :=
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hi_conv := hf i (Finset.mem_insert_self i s)
    refine (hi_conv.add hrest).congr fun x _ ↦ ?_
    simp [Finset.sum_insert hi]

private def pairProjLinear {ι : Type*} (n : ι) : ((ι → ℝ) × (ι → ℝ)) →ₗ[ℝ] (ℝ × ℝ) where
  toFun ρ := (ρ.1 n, ρ.2 n)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma convex_p4NonnegActiveCone (ι : Type*) :
    Convex ℝ {ρ : (ι → ℝ) × (ι → ℝ) |
      (∀ n, 0 ≤ ρ.1 n ∧ 0 ≤ ρ.2 n) ∧ (∀ n, 0 < ρ.1 n + ρ.2 n)} := by
  rintro ρ ⟨hρ1, hρ2⟩ σ ⟨hσ1, hσ2⟩ a b ha hb hab
  refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩
  · simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    exact ⟨by nlinarith [(hρ1 n).1, (hσ1 n).1], by nlinarith [(hρ1 n).2, (hσ1 n).2]⟩
  · simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    have heq : a * ρ.1 n + b * σ.1 n + (a * ρ.2 n + b * σ.2 n) =
        a * (ρ.1 n + ρ.2 n) + b * (σ.1 n + σ.2 n) := by ring
    rw [heq]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp only [zero_add] at hab
      rw [hab]
      simpa using hσ2 n
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hρ2 n)) (mul_nonneg hb (hσ2 n).le)

/-- **Lemma 1 (`\label{thm_1}`)**: On the active nonnegative cone
`{(ρ_l, ρ_t) | (∀ n, 0 ≤ ρ_l n ∧ 0 ≤ ρ_t n) ∧ (∀ n, 0 < ρ_l n + ρ_t n)}`,
the objective `p4Obj` of problem P4 is convex. -/
theorem lemma_thm_1_convex_p4Obj {ι : Type*} [Fintype ι]
    {E_l E_t E_bar D_bar_l D_bar_t D_bar_e v w : ι → ℝ} {f_tilde : ι → ℝ → ℝ}
    (hEl : ∀ n, 0 < E_l n) (hEt : ∀ n, 0 < E_t n) (hEbar : ∀ n, 0 < E_bar n)
    (hDl : ∀ n, 1 ≤ D_bar_l n) (hDt : ∀ n, 1 ≤ D_bar_t n) (hDe : ∀ n, 0 ≤ D_bar_e n)
    (hf_mono : ∀ n, MonotoneOn (f_tilde n) (Set.Ici 0)) :
    ConvexOn ℝ {ρ : (ι → ℝ) × (ι → ℝ) |
        (∀ n, 0 ≤ ρ.1 n ∧ 0 ≤ ρ.2 n) ∧ (∀ n, 0 < ρ.1 n + ρ.2 n)}
      (fun ρ ↦ p4Obj E_l E_t E_bar D_bar_l D_bar_t D_bar_e v w f_tilde ρ.1 ρ.2) := by
  let S : Set ((ι → ℝ) × (ι → ℝ)) :=
    {ρ | (∀ n, 0 ≤ ρ.1 n ∧ 0 ≤ ρ.2 n) ∧ (∀ n, 0 < ρ.1 n + ρ.2 n)}
  have hS : Convex ℝ S := convex_p4NonnegActiveCone ι
  let term : ι → ((ι → ℝ) × (ι → ℝ)) → ℝ := fun n ρ ↦
    ((E_bar n / (E_l n * D_bar_l n)) * ρ.1 n +
      (E_bar n / (E_t n * D_bar_t n)) * ρ.2 n) *
        extCumPenalty (f_tilde n)
          (singleOptAge (E_l n) (E_t n) (E_bar n) (D_bar_l n) (D_bar_t n) (D_bar_e n)
            (ρ.1 n) (ρ.2 n))
  have hterm : ∀ n, ConvexOn ℝ S (term n) := fun n ↦ by
    have ha : 0 < E_bar n / (E_l n * D_bar_l n) :=
      div_pos (hEbar n) (mul_pos (hEl n) (lt_of_lt_of_le zero_lt_one (hDl n)))
    have hb : 0 < E_bar n / (E_t n * D_bar_t n) :=
      div_pos (hEbar n) (mul_pos (hEt n) (lt_of_lt_of_le zero_lt_one (hDt n)))
    have hc : 0 ≤ D_bar_l n - 1 := sub_nonneg.2 (hDl n)
    have hd : 0 ≤ D_bar_t n + D_bar_e n - 1 := by linarith [hDt n, hDe n]
    have h1 := (p4_single_term_convexOn (hf_mono n) ha hb hc hd).comp_linearMap
      (pairProjLinear n)
    have hsub : S ⊆ pairProjLinear n ⁻¹'
        {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ 0 < p.1 + p.2} := fun ρ hρ ↦
      ⟨(hρ.1 n).1, (hρ.1 n).2, hρ.2 n⟩
    refine (h1.subset hsub hS).congr fun ρ _ ↦ ?_
    simp only [Function.comp_apply, pairProjLinear, LinearMap.coe_mk, AddHom.coe_mk, term]
    rw [singleOptAge_def]
  have hsum_term : ConvexOn ℝ S (fun ρ ↦ ∑ n : ι, term n ρ) :=
    convexOn_finset_sum hS fun n _ ↦ hterm n
  let lin : ((ι → ℝ) × (ι → ℝ)) →ₗ[ℝ] ℝ :=
    { toFun := fun ρ ↦ ∑ n : ι,
        ((E_bar n / (E_l n * D_bar_l n)) * v n * ρ.1 n +
          (E_bar n / (E_t n * D_bar_t n)) * w n * ρ.2 n)
      map_add' := fun ρ σ ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun n _ ↦ by ring
      map_smul' := fun r ρ ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ by ring }
  refine (hsum_term.sub (lin.concaveOn hS)).congr fun ρ _ ↦ ?_
  rw [p4Obj_def]
  rfl

/-- Convexity of `p4Obj` on `p4ActiveFeasible M E_t E_bar`. -/
theorem lemma_thm_1_convex_p4Obj_activeFeasible {ι : Type*} [Fintype ι] (M : ℕ)
    {E_l E_t E_bar D_bar_l D_bar_t D_bar_e v w : ι → ℝ} {f_tilde : ι → ℝ → ℝ}
    (hEl : ∀ n, 0 < E_l n) (hEt : ∀ n, 0 < E_t n) (hEbar : ∀ n, 0 < E_bar n)
    (hDl : ∀ n, 1 ≤ D_bar_l n) (hDt : ∀ n, 1 ≤ D_bar_t n) (hDe : ∀ n, 0 ≤ D_bar_e n)
    (hf_mono : ∀ n, MonotoneOn (f_tilde n) (Set.Ici 0)) :
    ConvexOn ℝ (p4ActiveFeasible M E_t E_bar)
      (fun ρ ↦ p4Obj E_l E_t E_bar D_bar_l D_bar_t D_bar_e v w f_tilde ρ.1 ρ.2) := by
  have hconv := lemma_thm_1_convex_p4Obj (v := v) (w := w) hEl hEt hEbar hDl hDt hDe hf_mono
  refine hconv.subset (fun ρ hρ ↦ ?_) (convex_p4ActiveFeasible M E_t E_bar)
  rw [mem_p4ActiveFeasible_iff, mem_p4Feasible_iff] at hρ
  exact ⟨fun n ↦ ⟨hρ.1.2.2.1 n, hρ.1.2.2.2 n⟩, hρ.2⟩

/-! ### Section 2: Open Domain, Constraint Family, Slater Condition, and Derivatives -/

/-- Open weighted-activity domain where each device has strictly positive denominator
`a_n * ρ_l n + b_n * ρ_t n > 0` in `singleOptAge`. -/
def p4ActiveDomain {ι : Type*} (E_l E_t E_bar D_bar_l D_bar_t : ι → ℝ) :
    Set ((ι → ℝ) × (ι → ℝ)) :=
  {ρ | ∀ n,
    0 < (E_bar n / (E_l n * D_bar_l n)) * ρ.1 n + (E_bar n / (E_t n * D_bar_t n)) * ρ.2 n}

/-- Definition of `p4ActiveDomain`. -/
theorem p4ActiveDomain_def {ι : Type*} (E_l E_t E_bar D_bar_l D_bar_t : ι → ℝ) :
    p4ActiveDomain E_l E_t E_bar D_bar_l D_bar_t =
      {ρ | ∀ n, 0 < (E_bar n / (E_l n * D_bar_l n)) * ρ.1 n +
        (E_bar n / (E_t n * D_bar_t n)) * ρ.2 n} := by rfl

/-- Membership characterization for `p4ActiveDomain`. -/
@[simp]
theorem mem_p4ActiveDomain_iff {ι : Type*} {E_l E_t E_bar D_bar_l D_bar_t : ι → ℝ}
    {ρ : (ι → ℝ) × (ι → ℝ)} :
    ρ ∈ p4ActiveDomain E_l E_t E_bar D_bar_l D_bar_t ↔
      ∀ n, 0 < (E_bar n / (E_l n * D_bar_l n)) * ρ.1 n +
        (E_bar n / (E_t n * D_bar_t n)) * ρ.2 n := by rfl

/-- Convexity of `p4ActiveDomain`. -/
theorem convex_p4ActiveDomain {ι : Type*} (E_l E_t E_bar D_bar_l D_bar_t : ι → ℝ) :
    Convex ℝ (p4ActiveDomain E_l E_t E_bar D_bar_l D_bar_t) := by
  intro ρ hρ σ hσ u v hu hv huv n
  simp only [mem_p4ActiveDomain_iff, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hρ hσ ⊢
  set a := E_bar n / (E_l n * D_bar_l n)
  set b := E_bar n / (E_t n * D_bar_t n)
  have heq : a * (u * ρ.1 n + v * σ.1 n) + b * (u * ρ.2 n + v * σ.2 n) =
      u * (a * ρ.1 n + b * ρ.2 n) + v * (a * σ.1 n + b * σ.2 n) := by ring
  rw [heq]
  rcases eq_or_lt_of_le hu with rfl | hu'
  · simp only [zero_add] at huv
    rw [huv]
    simpa using hσ n
  · exact add_pos_of_pos_of_nonneg (mul_pos hu' (hρ n)) (mul_nonneg hv (hσ n).le)

/-- Openness of `p4ActiveDomain` when `ι` is finite. -/
theorem isOpen_p4ActiveDomain {ι : Type*} [Finite ι]
    (E_l E_t E_bar D_bar_l D_bar_t : ι → ℝ) :
    IsOpen (p4ActiveDomain E_l E_t E_bar D_bar_l D_bar_t) := by
  have heq : p4ActiveDomain E_l E_t E_bar D_bar_l D_bar_t =
      ⋂ n : ι, {ρ : (ι → ℝ) × (ι → ℝ) |
        0 < (E_bar n / (E_l n * D_bar_l n)) * ρ.1 n +
          (E_bar n / (E_t n * D_bar_t n)) * ρ.2 n} := by
    ext ρ
    simp [mem_p4ActiveDomain_iff]
  rw [heq]
  refine isOpen_iInter_of_finite fun n ↦ isOpen_lt continuous_const ?_
  have h1 : Continuous fun ρ : (ι → ℝ) × (ι → ℝ) ↦ ρ.1 n :=
    (continuous_apply n).comp continuous_fst
  have h2 : Continuous fun ρ : (ι → ℝ) × (ι → ℝ) ↦ ρ.2 n :=
    (continuous_apply n).comp continuous_snd
  exact (continuous_const.mul h1).add (continuous_const.mul h2)

/-- Convexity of `p4Obj` on the open domain `p4ActiveDomain` when each `f_tilde n` is
monotone on `ℝ`. -/
theorem p4Obj_convexOn_p4ActiveDomain {ι : Type*} [Fintype ι]
    {E_l E_t E_bar D_bar_l D_bar_t D_bar_e v w : ι → ℝ} {f_tilde : ι → ℝ → ℝ}
    (hf_mono : ∀ n, Monotone (f_tilde n)) :
    ConvexOn ℝ (p4ActiveDomain E_l E_t E_bar D_bar_l D_bar_t)
      (fun ρ ↦ p4Obj E_l E_t E_bar D_bar_l D_bar_t D_bar_e v w f_tilde ρ.1 ρ.2) := by
  let S := p4ActiveDomain E_l E_t E_bar D_bar_l D_bar_t
  have hS : Convex ℝ S := convex_p4ActiveDomain E_l E_t E_bar D_bar_l D_bar_t
  let term : ι → ((ι → ℝ) × (ι → ℝ)) → ℝ := fun n ρ ↦
    ((E_bar n / (E_l n * D_bar_l n)) * ρ.1 n +
      (E_bar n / (E_t n * D_bar_t n)) * ρ.2 n) *
        extCumPenalty (f_tilde n)
          (singleOptAge (E_l n) (E_t n) (E_bar n) (D_bar_l n) (D_bar_t n) (D_bar_e n)
            (ρ.1 n) (ρ.2 n))
  have hterm : ∀ n, ConvexOn ℝ S (term n) := fun n ↦ by
    set a := E_bar n / (E_l n * D_bar_l n)
    set b := E_bar n / (E_t n * D_bar_t n)
    set c := D_bar_l n - 1
    set d := D_bar_t n + D_bar_e n - 1
    have h1 := (p4_single_term_convexOn_posWeightedCone (hf_mono n) a b c d).comp_linearMap
      (pairProjLinear n)
    have hsub : S ⊆ pairProjLinear n ⁻¹' posWeightedCone a b := fun ρ hρ ↦ by
      simp only [mem_preimage, mem_posWeightedCone_iff, pairProjLinear, LinearMap.coe_mk,
        AddHom.coe_mk]
      exact mem_p4ActiveDomain_iff.1 hρ n
    refine (h1.subset hsub hS).congr fun ρ _ ↦ ?_
    simp only [Function.comp_apply, pairProjLinear, LinearMap.coe_mk, AddHom.coe_mk, term]
    rw [singleOptAge_def]
  have hsum_term : ConvexOn ℝ S (fun ρ ↦ ∑ n : ι, term n ρ) :=
    convexOn_finset_sum hS fun n _ ↦ hterm n
  let lin : ((ι → ℝ) × (ι → ℝ)) →ₗ[ℝ] ℝ :=
    { toFun := fun ρ ↦ ∑ n : ι,
        ((E_bar n / (E_l n * D_bar_l n)) * v n * ρ.1 n +
          (E_bar n / (E_t n * D_bar_t n)) * w n * ρ.2 n)
      map_add' := fun ρ σ ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun n _ ↦ by ring
      map_smul' := fun r ρ ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ by ring }
  refine (hsum_term.sub (lin.concaveOn hS)).congr fun ρ _ ↦ ?_
  rw [p4Obj_def]
  rfl

/-- Inequality constraints of P4 indexed by `Unit ⊕ ι ⊕ ι ⊕ ι`:
channel budget (`inl ()`), per-device total share `≤ 1` (`inr (inl n)`), and nonnegativity
`-ρ_l n ≤ 0`, `-ρ_t n ≤ 0`. -/
def p4Constraints {ι : Type*} [Fintype ι] (M : ℕ) (E_t E_bar : ι → ℝ) :
    (Unit ⊕ ι ⊕ ι ⊕ ι) → ((ι → ℝ) × (ι → ℝ)) → ℝ
  | .inl () => fun ρ ↦ (∑ n : ι, ρ.2 n * E_bar n / E_t n) - (M : ℝ)
  | .inr (.inl n) => fun ρ ↦ ρ.1 n + ρ.2 n - 1
  | .inr (.inr (.inl n)) => fun ρ ↦ -ρ.1 n
  | .inr (.inr (.inr n)) => fun ρ ↦ -ρ.2 n

/-- Definition of `p4Constraints` at the channel budget index. -/
@[simp]
theorem p4Constraints_inl {ι : Type*} [Fintype ι] (M : ℕ) (E_t E_bar : ι → ℝ)
    (ρ : (ι → ℝ) × (ι → ℝ)) :
    p4Constraints M E_t E_bar (.inl ()) ρ = (∑ n : ι, ρ.2 n * E_bar n / E_t n) - (M : ℝ) := by
  rfl

/-- Definition of `p4Constraints` at the per-device unit sum index. -/
@[simp]
theorem p4Constraints_inr_inl {ι : Type*} [Fintype ι] (M : ℕ) (E_t E_bar : ι → ℝ) (n : ι)
    (ρ : (ι → ℝ) × (ι → ℝ)) :
    p4Constraints M E_t E_bar (.inr (.inl n)) ρ = ρ.1 n + ρ.2 n - 1 := by rfl

/-- Definition of `p4Constraints` at the local-share nonnegativity index. -/
@[simp]
theorem p4Constraints_inr_inr_inl {ι : Type*} [Fintype ι] (M : ℕ) (E_t E_bar : ι → ℝ) (n : ι)
    (ρ : (ι → ℝ) × (ι → ℝ)) :
    p4Constraints M E_t E_bar (.inr (.inr (.inl n))) ρ = -ρ.1 n := by rfl

/-- Definition of `p4Constraints` at the offloading-share nonnegativity index. -/
@[simp]
theorem p4Constraints_inr_inr_inr {ι : Type*} [Fintype ι] (M : ℕ) (E_t E_bar : ι → ℝ) (n : ι)
    (ρ : (ι → ℝ) × (ι → ℝ)) :
    p4Constraints M E_t E_bar (.inr (.inr (.inr n))) ρ = -ρ.2 n := by rfl

/-- The inequality-constrained feasible set of `p4Constraints` on `p4ActiveDomain` coincides with
`p4ActiveFeasible`. -/
theorem ineqFeasibleSet_p4Constraints_eq {ι : Type*} [Fintype ι] (M : ℕ)
    {E_l E_t E_bar D_bar_l D_bar_t : ι → ℝ}
    (hEl : ∀ n, 0 < E_l n) (hEt : ∀ n, 0 < E_t n) (hEbar : ∀ n, 0 < E_bar n)
    (hDl : ∀ n, 0 < D_bar_l n) (hDt : ∀ n, 0 < D_bar_t n) :
    TauCeti.ineqFeasibleSet (p4ActiveDomain E_l E_t E_bar D_bar_l D_bar_t)
        (p4Constraints M E_t E_bar) =
      p4ActiveFeasible M E_t E_bar := by
  ext ρ
  rw [TauCeti.mem_ineqFeasibleSet_iff, mem_p4ActiveFeasible_iff, mem_p4Feasible_iff,
    mem_p4ActiveDomain_iff]
  constructor
  · rintro ⟨hdom, hcon⟩
    have hM : ∑ n : ι, ρ.2 n * E_bar n / E_t n ≤ (M : ℝ) := by
      have h := hcon (.inl ())
      simp only [p4Constraints_inl, sub_nonpos] at h
      exact h
    have hsum1 : ∀ n, ρ.1 n + ρ.2 n ≤ 1 := fun n ↦ by
      have h := hcon (.inr (.inl n))
      simp only [p4Constraints_inr_inl, sub_nonpos] at h
      exact h
    have hx : ∀ n, 0 ≤ ρ.1 n := fun n ↦ by
      have h := hcon (.inr (.inr (.inl n)))
      simp only [p4Constraints_inr_inr_inl, neg_nonpos] at h
      exact h
    have hy : ∀ n, 0 ≤ ρ.2 n := fun n ↦ by
      have h := hcon (.inr (.inr (.inr n)))
      simp only [p4Constraints_inr_inr_inr, neg_nonpos] at h
      exact h
    refine ⟨⟨hM, hsum1, hx, hy⟩, fun n ↦ ?_⟩
    by_contra hle
    push Not at hle
    have hx0 : ρ.1 n = 0 := le_antisymm (by linarith [hy n]) (hx n)
    have hy0 : ρ.2 n = 0 := le_antisymm (by linarith [hx n]) (hy n)
    have hn := hdom n
    rw [hx0, hy0, mul_zero, mul_zero, add_zero] at hn
    exact (lt_irrefl 0) hn
  · rintro ⟨⟨hM, hsum1, hx, hy⟩, hpos⟩
    refine ⟨fun n ↦ ?_, fun i ↦ ?_⟩
    · have ha : 0 < E_bar n / (E_l n * D_bar_l n) :=
        div_pos (hEbar n) (mul_pos (hEl n) (hDl n))
      have hb : 0 < E_bar n / (E_t n * D_bar_t n) :=
        div_pos (hEbar n) (mul_pos (hEt n) (hDt n))
      rcases eq_or_lt_of_le (hx n) with hx0 | hxpos
      · have hypos : 0 < ρ.2 n := by linarith [hpos n]
        rw [← hx0, mul_zero, zero_add]
        exact mul_pos hb hypos
      · exact add_pos_of_pos_of_nonneg (mul_pos ha hxpos) (mul_nonneg hb.le (hy n))
    · rcases i with u | n | n | n
      · cases u; simp only [p4Constraints_inl, sub_nonpos]; exact hM
      · simp only [p4Constraints_inr_inl, sub_nonpos]; exact hsum1 n
      · simp only [p4Constraints_inr_inr_inl, neg_nonpos]; exact hx n
      · simp only [p4Constraints_inr_inr_inr, neg_nonpos]; exact hy n

/-- Every constraint function in `p4Constraints` is convex on any convex set `C`. -/
theorem p4Constraints_convexOn {ι : Type*} [Fintype ι] (M : ℕ) (E_t E_bar : ι → ℝ)
    {C : Set ((ι → ℝ) × (ι → ℝ))} (hC : Convex ℝ C) (i : Unit ⊕ ι ⊕ ι ⊕ ι) :
    ConvexOn ℝ C (p4Constraints M E_t E_bar i) := by
  rcases i with u | n | n | n
  · cases u
    let ℓ : ((ι → ℝ) × (ι → ℝ)) →ₗ[ℝ] ℝ :=
      { toFun := fun ρ ↦ ∑ n : ι, ρ.2 n * E_bar n / E_t n
        map_add' := fun ρ σ ↦ by
          simp only [Prod.snd_add, Pi.add_apply, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun n _ ↦ by ring
        map_smul' := fun r ρ ↦ by
          simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          change (r * ρ.2 n) * E_bar n / E_t n = r * (ρ.2 n * E_bar n / E_t n)
          ring }
    refine ((ℓ.convexOn hC).add_const (-(M : ℝ))).congr fun ρ _ ↦ ?_
    simp [ℓ, p4Constraints_inl, sub_eq_add_neg]
  · let ℓ : ((ι → ℝ) × (ι → ℝ)) →ₗ[ℝ] ℝ :=
      { toFun := fun ρ ↦ ρ.1 n + ρ.2 n
        map_add' := fun ρ σ ↦ by simp; ring
        map_smul' := fun r ρ ↦ by simp [smul_eq_mul]; ring }
    refine ((ℓ.convexOn hC).add_const (-1 : ℝ)).congr fun ρ _ ↦ ?_
    simp [ℓ, p4Constraints_inr_inl, sub_eq_add_neg]
  · let ℓ : ((ι → ℝ) × (ι → ℝ)) →ₗ[ℝ] ℝ :=
      { toFun := fun ρ ↦ -ρ.1 n
        map_add' := fun ρ σ ↦ by simp; ring
        map_smul' := fun r ρ ↦ by simp [smul_eq_mul] }
    exact (ℓ.convexOn hC).congr fun ρ _ ↦ rfl
  · let ℓ : ((ι → ℝ) × (ι → ℝ)) →ₗ[ℝ] ℝ :=
      { toFun := fun ρ ↦ -ρ.2 n
        map_add' := fun ρ σ ↦ by simp; ring
        map_smul' := fun r ρ ↦ by simp [smul_eq_mul] }
    exact (ℓ.convexOn hC).congr fun ρ _ ↦ rfl

private def slaterWitness {ι : Type*} [Fintype ι] (M : ℕ) (E_t E_bar : ι → ℝ) :
    (ι → ℝ) × (ι → ℝ) :=
  (fun _ ↦ (1 / 4 : ℝ),
   fun n ↦ min (1 / 4 : ℝ) ((M : ℝ) / (2 * ((Fintype.card ι : ℝ) + 1) * (E_bar n / E_t n))))

private lemma slaterWitness_strict {ι : Type*} [Fintype ι] {M : ℕ} (hM : 0 < M)
    {E_t E_bar : ι → ℝ} (hEt : ∀ n, 0 < E_t n) (hEbar : ∀ n, 0 < E_bar n) :
    (∀ n, 0 < (slaterWitness M E_t E_bar).1 n) ∧
      (∀ n, 0 < (slaterWitness M E_t E_bar).2 n) ∧
      (∀ i, p4Constraints M E_t E_bar i (slaterWitness M E_t E_bar) < 0) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 hM
  have hN_pos : (0 : ℝ) < (Fintype.card ι : ℝ) + 1 := by positivity
  have hx_pos : ∀ n, 0 < (slaterWitness M E_t E_bar).1 n := fun _ ↦ by
    dsimp [slaterWitness]; norm_num
  have hy_pos : ∀ n, 0 < (slaterWitness M E_t E_bar).2 n := fun n ↦ by
    dsimp [slaterWitness]
    refine lt_min (by norm_num) ?_
    have hr : 0 < E_bar n / E_t n := div_pos (hEbar n) (hEt n)
    positivity
  refine ⟨hx_pos, hy_pos, fun i ↦ ?_⟩
  rcases i with u | n | n | n
  · cases u
    simp only [p4Constraints_inl, sub_neg]
    have hterm : ∀ n : ι,
        (slaterWitness M E_t E_bar).2 n * E_bar n / E_t n ≤
          (M : ℝ) / (2 * ((Fintype.card ι : ℝ) + 1)) := fun n ↦ by
      have hr : 0 < E_bar n / E_t n := div_pos (hEbar n) (hEt n)
      have hmin : (slaterWitness M E_t E_bar).2 n ≤
          (M : ℝ) / (2 * ((Fintype.card ι : ℝ) + 1) * (E_bar n / E_t n)) :=
        min_le_right _ _
      calc
        (slaterWitness M E_t E_bar).2 n * E_bar n / E_t n
            = (slaterWitness M E_t E_bar).2 n * (E_bar n / E_t n) := by ring
        _ ≤ ((M : ℝ) / (2 * ((Fintype.card ι : ℝ) + 1) * (E_bar n / E_t n))) *
              (E_bar n / E_t n) :=
          mul_le_mul_of_nonneg_right hmin hr.le
        _ = (M : ℝ) / (2 * ((Fintype.card ι : ℝ) + 1)) := by
          field_simp [hN_pos.ne', hr.ne', (hEt n).ne', (hEbar n).ne']
    calc
      ∑ n : ι, (slaterWitness M E_t E_bar).2 n * E_bar n / E_t n
          ≤ ∑ _n : ι, (M : ℝ) / (2 * ((Fintype.card ι : ℝ) + 1)) :=
        Finset.sum_le_sum fun n _ ↦ hterm n
      _ = (Fintype.card ι : ℝ) * ((M : ℝ) / (2 * ((Fintype.card ι : ℝ) + 1))) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      _ < (M : ℝ) / 2 := by
        have hlt : (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) + 1) < 1 :=
          (div_lt_one hN_pos).2 (lt_add_one _)
        have hlt2 := mul_lt_mul_of_pos_right hlt (half_pos hM_pos)
        calc
          (Fintype.card ι : ℝ) * ((M : ℝ) / (2 * ((Fintype.card ι : ℝ) + 1)))
              = ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) + 1)) * ((M : ℝ) / 2) := by
            field_simp [hN_pos.ne']
          _ < 1 * ((M : ℝ) / 2) := hlt2
          _ = (M : ℝ) / 2 := one_mul _
      _ < (M : ℝ) := by linarith
  · simp only [p4Constraints_inr_inl, sub_neg]
    have hx_eq : (slaterWitness M E_t E_bar).1 n = 1 / 4 := rfl
    have hy_le : (slaterWitness M E_t E_bar).2 n ≤ 1 / 4 := min_le_left _ _
    linarith
  · simp only [p4Constraints_inr_inr_inl, Left.neg_neg_iff]
    exact hx_pos n
  · simp only [p4Constraints_inr_inr_inr, Left.neg_neg_iff]
    exact hy_pos n

/-- **Slater condition** for P4 on the open active domain `p4ActiveDomain` when `M > 0` and all
parameters are strictly positive. -/
theorem p4_hasSlaterCondition {ι : Type*} [Fintype ι] {M : ℕ} (hM : 0 < M)
    {E_l E_t E_bar D_bar_l D_bar_t : ι → ℝ}
    (hEl : ∀ n, 0 < E_l n) (hEt : ∀ n, 0 < E_t n) (hEbar : ∀ n, 0 < E_bar n)
    (hDl : ∀ n, 0 < D_bar_l n) (hDt : ∀ n, 0 < D_bar_t n) :
    TauCeti.HasSlaterCondition (p4ActiveDomain E_l E_t E_bar D_bar_l D_bar_t)
      (p4Constraints M E_t E_bar) := by
  obtain ⟨hx_pos, hy_pos, hcon⟩ := slaterWitness_strict hM hEt hEbar
  rw [TauCeti.hasSlaterCondition_iff]
  refine ⟨slaterWitness M E_t E_bar, fun n ↦ ?_, hcon⟩
  have ha : 0 < E_bar n / (E_l n * D_bar_l n) := div_pos (hEbar n) (mul_pos (hEl n) (hDl n))
  have hb : 0 < E_bar n / (E_t n * D_bar_t n) := div_pos (hEbar n) (mul_pos (hEt n) (hDt n))
  exact add_pos (mul_pos ha (hx_pos n)) (mul_pos hb (hy_pos n))

/-- **Slater condition** for P4 on the open positive-sum cone `{ρ | ∀ n, 0 < ρ.1 n + ρ.2 n}`. -/
theorem p4_hasSlaterCondition_posSum {ι : Type*} [Fintype ι] {M : ℕ} (hM : 0 < M)
    {E_t E_bar : ι → ℝ} (hEt : ∀ n, 0 < E_t n) (hEbar : ∀ n, 0 < E_bar n) :
    TauCeti.HasSlaterCondition {ρ : (ι → ℝ) × (ι → ℝ) | ∀ n, 0 < ρ.1 n + ρ.2 n}
      (p4Constraints M E_t E_bar) := by
  obtain ⟨hx_pos, hy_pos, hcon⟩ := slaterWitness_strict hM hEt hEbar
  rw [TauCeti.hasSlaterCondition_iff]
  exact ⟨slaterWitness M E_t E_bar, fun n ↦ add_pos (hx_pos n) (hy_pos n), hcon⟩

/-- Partial derivative with respect to `x` of the single-device objective term
`(a x + b y) F̃((1 + a c x + b d y) / (a x + b y)) - (a v x + b w y)`. -/
def p4TermDx (a b c d v : ℝ) (f_tilde : ℝ → ℝ) (x y : ℝ) : ℝ :=
  a * extCumPenalty f_tilde ((1 + a * c * x + b * d * y) / (a * x + b * y)) +
    ((a * b * y * (c - d) - a) / (a * x + b * y)) *
      f_tilde ((1 + a * c * x + b * d * y) / (a * x + b * y)) -
    a * v

/-- Definition of `p4TermDx`. -/
theorem p4TermDx_def (a b c d v : ℝ) (f_tilde : ℝ → ℝ) (x y : ℝ) :
    p4TermDx a b c d v f_tilde x y =
      a * extCumPenalty f_tilde ((1 + a * c * x + b * d * y) / (a * x + b * y)) +
        ((a * b * y * (c - d) - a) / (a * x + b * y)) *
          f_tilde ((1 + a * c * x + b * d * y) / (a * x + b * y)) -
        a * v := by rfl

/-- Partial derivative with respect to `y` of the single-device objective term
`(a x + b y) F̃((1 + a c x + b d y) / (a x + b y)) - (a v x + b w y)`. -/
def p4TermDy (a b c d w : ℝ) (f_tilde : ℝ → ℝ) (x y : ℝ) : ℝ :=
  b * extCumPenalty f_tilde ((1 + a * c * x + b * d * y) / (a * x + b * y)) +
    ((a * b * x * (d - c) - b) / (a * x + b * y)) *
      f_tilde ((1 + a * c * x + b * d * y) / (a * x + b * y)) -
    b * w

/-- Definition of `p4TermDy`. -/
theorem p4TermDy_def (a b c d w : ℝ) (f_tilde : ℝ → ℝ) (x y : ℝ) :
    p4TermDy a b c d w f_tilde x y =
      b * extCumPenalty f_tilde ((1 + a * c * x + b * d * y) / (a * x + b * y)) +
        ((a * b * x * (d - c) - b) / (a * x + b * y)) *
          f_tilde ((1 + a * c * x + b * d * y) / (a * x + b * y)) -
        b * w := by rfl

private lemma p4SingleTerm_hasFDerivAt {a b c d v w : ℝ} {f_tilde : ℝ → ℝ}
    (hf : Continuous f_tilde) {p : ℝ × ℝ} (hp : 0 < a * p.1 + b * p.2) :
    HasFDerivAt
      (fun q : ℝ × ℝ ↦
        (a * q.1 + b * q.2) *
          extCumPenalty f_tilde ((1 + a * c * q.1 + b * d * q.2) / (a * q.1 + b * q.2)) -
          (a * v * q.1 + b * w * q.2))
      (p4TermDx a b c d v f_tilde p.1 p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        p4TermDy a b c d w f_tilde p.1 p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)
      p := by
  let S : (ℝ × ℝ) → ℝ := fun q ↦ a * q.1 + b * q.2
  let dS : StrongDual ℝ (ℝ × ℝ) :=
    a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hS : HasFDerivAt S dS p :=
    (hasFDerivAt_fst.const_smul a).add (hasFDerivAt_snd.const_smul b)
  let N : (ℝ × ℝ) → ℝ := fun q ↦ 1 + a * c * q.1 + b * d * q.2
  let dN : StrongDual ℝ (ℝ × ℝ) :=
    (a * c) • ContinuousLinearMap.fst ℝ ℝ ℝ + (b * d) • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hN : HasFDerivAt N dN p := by
    have h1 := ((hasFDerivAt_const (1 : ℝ) p).add
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p) |>.const_smul (a * c))).add
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p) |>.const_smul (b * d))
    refine h1.congr_fderiv ?_
    simp only [zero_add]
    rfl
  have hS_ne : S p ≠ 0 := hp.ne'
  have hSinv : HasFDerivAt (fun q ↦ (S q)⁻¹) (-(S p ^ 2)⁻¹ • dS) p :=
    (hasDerivAt_inv hS_ne).comp_hasFDerivAt p hS
  let G : (ℝ × ℝ) → ℝ := fun q ↦ N q / S q
  let dG : StrongDual ℝ (ℝ × ℝ) := N p • (-(S p ^ 2)⁻¹ • dS) + (S p)⁻¹ • dN
  have hG : HasFDerivAt G dG p :=
    (hN.mul hSinv).congr_of_eventuallyEq (Eventually.of_forall fun q ↦ div_eq_mul_inv (N q) (S q))
  have hF : HasDerivAt (extCumPenalty f_tilde) (f_tilde (G p)) (G p) := by
    have heq : extCumPenalty f_tilde = fun u ↦ ∫ x in (0 : ℝ)..u, f_tilde x :=
      funext (extCumPenalty_def f_tilde)
    rw [heq]
    exact intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 (G p))
      (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  have hFG : HasFDerivAt (fun q ↦ extCumPenalty f_tilde (G q)) (f_tilde (G p) • dG) p :=
    hF.comp_hasFDerivAt p hG
  have hprod : HasFDerivAt (fun q ↦ S q * extCumPenalty f_tilde (G q))
      (S p • (f_tilde (G p) • dG) + extCumPenalty f_tilde (G p) • dS) p :=
    hS.mul hFG
  have hlin : HasFDerivAt (fun q : ℝ × ℝ ↦ a * v * q.1 + b * w * q.2)
      ((a * v) • ContinuousLinearMap.fst ℝ ℝ ℝ + (b * w) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (hasFDerivAt_fst.const_smul (a * v)).add (hasFDerivAt_snd.const_smul (b * w))
  refine (hprod.sub hlin).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun ⟨dx, dy⟩ ↦ ?_
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul, p4TermDx_def, p4TermDy_def, S, dS, N, dN, G, dG]
  field_simp [hS_ne]
  ring

private def coordFst {ι : Type*} (n : ι) : ((ι → ℝ) × (ι → ℝ)) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj n).comp (ContinuousLinearMap.fst ℝ (ι → ℝ) (ι → ℝ))

private def coordSnd {ι : Type*} (n : ι) : ((ι → ℝ) × (ι → ℝ)) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj n).comp (ContinuousLinearMap.snd ℝ (ι → ℝ) (ι → ℝ))

@[simp]
private lemma coordFst_apply {ι : Type*} (n : ι) (ρ : (ι → ℝ) × (ι → ℝ)) :
    coordFst n ρ = ρ.1 n := rfl

@[simp]
private lemma coordSnd_apply {ι : Type*} (n : ι) (ρ : (ι → ℝ) × (ι → ℝ)) :
    coordSnd n ρ = ρ.2 n := rfl

/-- Fréchet gradient of `p4Obj` as an element of `StrongDual ℝ ((ι → ℝ) × (ι → ℝ))`. -/
def p4ObjGrad {ι : Type*} [Fintype ι]
    (E_l E_t E_bar D_bar_l D_bar_t D_bar_e v w : ι → ℝ)
    (f_tilde : ι → ℝ → ℝ) (ρ : (ι → ℝ) × (ι → ℝ)) :
    StrongDual ℝ ((ι → ℝ) × (ι → ℝ)) :=
  ∑ n : ι,
    (p4TermDx (E_bar n / (E_l n * D_bar_l n)) (E_bar n / (E_t n * D_bar_t n))
        (D_bar_l n - 1) (D_bar_t n + D_bar_e n - 1) (v n) (f_tilde n) (ρ.1 n) (ρ.2 n) •
          coordFst n +
      p4TermDy (E_bar n / (E_l n * D_bar_l n)) (E_bar n / (E_t n * D_bar_t n))
        (D_bar_l n - 1) (D_bar_t n + D_bar_e n - 1) (w n) (f_tilde n) (ρ.1 n) (ρ.2 n) •
          coordSnd n)

/-- Evaluation of `p4ObjGrad` on a direction `δ`. -/
@[simp]
theorem p4ObjGrad_apply {ι : Type*} [Fintype ι]
    (E_l E_t E_bar D_bar_l D_bar_t D_bar_e v w : ι → ℝ)
    (f_tilde : ι → ℝ → ℝ) (ρ δ : (ι → ℝ) × (ι → ℝ)) :
    p4ObjGrad E_l E_t E_bar D_bar_l D_bar_t D_bar_e v w f_tilde ρ δ =
      ∑ n : ι,
        (p4TermDx (E_bar n / (E_l n * D_bar_l n)) (E_bar n / (E_t n * D_bar_t n))
            (D_bar_l n - 1) (D_bar_t n + D_bar_e n - 1) (v n) (f_tilde n) (ρ.1 n) (ρ.2 n) *
              δ.1 n +
          p4TermDy (E_bar n / (E_l n * D_bar_l n)) (E_bar n / (E_t n * D_bar_t n))
            (D_bar_l n - 1) (D_bar_t n + D_bar_e n - 1) (w n) (f_tilde n) (ρ.1 n) (ρ.2 n) *
              δ.2 n) := by
  simp [p4ObjGrad, sum_apply, smul_eq_mul]

/-- Fréchet differentiability of `p4Obj` on `p4ActiveDomain` when each `f_tilde n` is
continuous. -/
theorem p4Obj_hasFDerivAt {ι : Type*} [Fintype ι]
    {E_l E_t E_bar D_bar_l D_bar_t D_bar_e v w : ι → ℝ} {f_tilde : ι → ℝ → ℝ}
    (hf_cont : ∀ n, Continuous (f_tilde n)) {ρ : (ι → ℝ) × (ι → ℝ)}
    (hρ : ρ ∈ p4ActiveDomain E_l E_t E_bar D_bar_l D_bar_t) :
    HasFDerivAt
      (fun σ ↦ p4Obj E_l E_t E_bar D_bar_l D_bar_t D_bar_e v w f_tilde σ.1 σ.2)
      (p4ObjGrad E_l E_t E_bar D_bar_l D_bar_t D_bar_e v w f_tilde ρ) ρ := by
  let term : ι → ((ι → ℝ) × (ι → ℝ)) → ℝ := fun n σ ↦
    ((E_bar n / (E_l n * D_bar_l n)) * σ.1 n + (E_bar n / (E_t n * D_bar_t n)) * σ.2 n) *
      extCumPenalty (f_tilde n)
        ((1 + (E_bar n / (E_l n * D_bar_l n)) * (D_bar_l n - 1) * σ.1 n +
          (E_bar n / (E_t n * D_bar_t n)) * (D_bar_t n + D_bar_e n - 1) * σ.2 n) /
          ((E_bar n / (E_l n * D_bar_l n)) * σ.1 n +
            (E_bar n / (E_t n * D_bar_t n)) * σ.2 n)) -
      ((E_bar n / (E_l n * D_bar_l n)) * v n * σ.1 n +
        (E_bar n / (E_t n * D_bar_t n)) * w n * σ.2 n)
  have hobj : (fun σ : (ι → ℝ) × (ι → ℝ) ↦
      p4Obj E_l E_t E_bar D_bar_l D_bar_t D_bar_e v w f_tilde σ.1 σ.2) =
      ∑ n : ι, term n := by
    ext σ
    rw [p4Obj_def]
    simp only [Finset.sum_apply, ← Finset.sum_sub_distrib, term, singleOptAge_def]
  rw [hobj]
  refine HasFDerivAt.sum fun n _ ↦ ?_
  let proj : ((ι → ℝ) × (ι → ℝ)) →L[ℝ] (ℝ × ℝ) := (coordFst n).prod (coordSnd n)
  have hsingle := p4SingleTerm_hasFDerivAt (a := E_bar n / (E_l n * D_bar_l n))
    (b := E_bar n / (E_t n * D_bar_t n)) (c := D_bar_l n - 1)
    (d := D_bar_t n + D_bar_e n - 1) (v := v n) (w := w n) (hf_cont n)
    (p := (ρ.1 n, ρ.2 n)) (mem_p4ActiveDomain_iff.1 hρ n)
  have hcomp := hsingle.comp ρ proj.hasFDerivAt
  refine hcomp.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun δ ↦ ?_
  simp [proj, smul_eq_mul]

/-- Fréchet derivatives of `p4Constraints`. -/
def p4ConstraintsDeriv {ι : Type*} [Fintype ι] (E_t E_bar : ι → ℝ) :
    (Unit ⊕ ι ⊕ ι ⊕ ι) → StrongDual ℝ ((ι → ℝ) × (ι → ℝ))
  | .inl () => ∑ n : ι, (E_bar n / E_t n) • coordSnd n
  | .inr (.inl n) => coordFst n + coordSnd n
  | .inr (.inr (.inl n)) => -coordFst n
  | .inr (.inr (.inr n)) => -coordSnd n

@[simp]
private lemma p4ConstraintsDeriv_inl {ι : Type*} [Fintype ι] (E_t E_bar : ι → ℝ)
    (δ : (ι → ℝ) × (ι → ℝ)) :
    p4ConstraintsDeriv E_t E_bar (.inl ()) δ = ∑ n : ι, (E_bar n / E_t n) * δ.2 n := by
  simp [p4ConstraintsDeriv, sum_apply, smul_eq_mul]

@[simp]
private lemma p4ConstraintsDeriv_inr_inl {ι : Type*} [Fintype ι] (E_t E_bar : ι → ℝ)
    (n : ι) (δ : (ι → ℝ) × (ι → ℝ)) :
    p4ConstraintsDeriv E_t E_bar (.inr (.inl n)) δ = δ.1 n + δ.2 n := by
  simp [p4ConstraintsDeriv]

@[simp]
private lemma p4ConstraintsDeriv_inr_inr_inl {ι : Type*} [Fintype ι] (E_t E_bar : ι → ℝ)
    (n : ι) (δ : (ι → ℝ) × (ι → ℝ)) :
    p4ConstraintsDeriv E_t E_bar (.inr (.inr (.inl n))) δ = -δ.1 n := by
  simp [p4ConstraintsDeriv]

@[simp]
private lemma p4ConstraintsDeriv_inr_inr_inr {ι : Type*} [Fintype ι] (E_t E_bar : ι → ℝ)
    (n : ι) (δ : (ι → ℝ) × (ι → ℝ)) :
    p4ConstraintsDeriv E_t E_bar (.inr (.inr (.inr n))) δ = -δ.2 n := by
  simp [p4ConstraintsDeriv]

/-- Every constraint function in `p4Constraints` is Fréchet differentiable everywhere. -/
theorem p4Constraints_hasFDerivAt {ι : Type*} [Fintype ι] (M : ℕ) (E_t E_bar : ι → ℝ)
    (i : Unit ⊕ ι ⊕ ι ⊕ ι) (ρ : (ι → ℝ) × (ι → ℝ)) :
    HasFDerivAt (p4Constraints M E_t E_bar i) (p4ConstraintsDeriv E_t E_bar i) ρ := by
  rcases i with u | n | n | n
  · cases u
    have h1 : HasFDerivAt (fun σ : (ι → ℝ) × (ι → ℝ) ↦
        ∑ n : ι, σ.2 n * E_bar n / E_t n)
        (∑ n : ι, (E_bar n / E_t n) • coordSnd n) ρ := by
      have hfun : (fun σ : (ι → ℝ) × (ι → ℝ) ↦ ∑ n : ι, σ.2 n * E_bar n / E_t n) =
          ∑ n : ι, fun σ : (ι → ℝ) × (ι → ℝ) ↦ (E_bar n / E_t n) * σ.2 n := by
        ext σ; simp only [Finset.sum_apply]; refine Finset.sum_congr rfl fun n _ ↦ by ring
      rw [hfun]
      exact HasFDerivAt.sum fun n _ ↦ (coordSnd n).hasFDerivAt.const_smul (E_bar n / E_t n)
    have h2 := h1.sub (hasFDerivAt_const (M : ℝ) ρ)
    rw [sub_zero] at h2
    exact h2.congr_of_eventuallyEq (Eventually.of_forall fun σ ↦ by simp)
  · have h1 := ((coordFst n).hasFDerivAt (x := ρ)).add ((coordSnd n).hasFDerivAt (x := ρ))
    have h2 := h1.sub (hasFDerivAt_const (1 : ℝ) ρ)
    rw [sub_zero] at h2
    exact h2.congr_of_eventuallyEq (Eventually.of_forall fun σ ↦ by simp)
  · have h1 := ((coordFst n).hasFDerivAt (x := ρ)).neg
    exact h1.congr_of_eventuallyEq (Eventually.of_forall fun σ ↦ by simp)
  · have h1 := ((coordSnd n).hasFDerivAt (x := ρ)).neg
    exact h1.congr_of_eventuallyEq (Eventually.of_forall fun σ ↦ by simp)

/-! ### Section 3: KKT Existence, `Theorem \ref{thm-lagrange}`, and `Remark 1` -/

private lemma eq_zero_of_open_nonneg_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC_open : IsOpen C) {xBar : E} (hxBar : xBar ∈ C) (L : StrongDual ℝ E)
    (hnonneg : ∀ x ∈ C, 0 ≤ L (x - xBar)) : L = 0 := by
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.1 (hC_open.mem_nhds hxBar)
  refine ContinuousLinearMap.ext fun v ↦ ?_
  set t : ℝ := r / (2 * (‖v‖ + 1))
  have ht_pos : 0 < t := by positivity
  have ht_norm : ‖t • v‖ < r := by
    rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
    have hlt : ‖v‖ / (‖v‖ + 1) < 1 := (div_lt_one (by positivity)).2 (lt_add_one _)
    calc
      t * ‖v‖ = (r / 2) * (‖v‖ / (‖v‖ + 1)) := by
        dsimp [t]
        field_simp [show ‖v‖ + 1 ≠ 0 by positivity]
      _ < (r / 2) * 1 := mul_lt_mul_of_pos_left hlt (half_pos hr_pos)
      _ = r / 2 := mul_one _
      _ < r := half_lt_self hr_pos
  have hmem_add : xBar + t • v ∈ C :=
    hr_ball (by rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact ht_norm)
  have hmem_sub : xBar - t • v ∈ C :=
    hr_ball (by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]
      exact ht_norm)
  have h1 := hnonneg (xBar + t • v) hmem_add
  have h2 := hnonneg (xBar - t • v) hmem_sub
  rw [add_sub_cancel_left, map_smul, smul_eq_mul] at h1
  rw [sub_sub_cancel_left, map_neg, map_smul, smul_eq_mul] at h2
  have hge : 0 ≤ L v := nonneg_of_mul_nonneg_right h1 ht_pos
  have hle : L v ≤ 0 := by
    have h2' : 0 ≤ t * (-L v) := by linarith
    linarith [nonneg_of_mul_nonneg_right h2' ht_pos]
  exact le_antisymm hle hge

private lemma p4Lagrangian_eq_ineqLagrangian {ι : Type*} [Fintype ι] (M : ℕ)
    (E_l E_t E_bar D_bar_l D_bar_t D_bar_e v w : ι → ℝ) (f_tilde : ι → ℝ → ℝ)
    (ρ : (ι → ℝ) × (ι → ℝ)) (α : ℝ) (β γ ν : ι → ℝ) :
    p4Lagrangian M E_l E_t E_bar D_bar_l D_bar_t D_bar_e v w f_tilde ρ.1 ρ.2 α β γ ν =
      TauCeti.ineqLagrangian
        (fun σ ↦ p4Obj E_l E_t E_bar D_bar_l D_bar_t D_bar_e v w f_tilde σ.1 σ.2)
        (p4Constraints M E_t E_bar) ρ
        (Sum.elim (fun _ ↦ α) (Sum.elim β (Sum.elim γ ν))) := by
  rw [p4Lagrangian_def, TauCeti.ineqLagrangian_def]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, Sum.elim_inl, Sum.elim_inr,
    p4Constraints_inr_inl, p4Constraints_inr_inr_inl,
    p4Constraints_inr_inr_inr, mul_neg, Finset.sum_neg_distrib]
  have hu : (default : Unit) = () := rfl
  rw [hu, p4Constraints_inl]
  ring

/-- **KKT existence for P4**: at any active minimizer `(x_star, y_star)` of P4 with `M > 0`,
strictly positive parameters, and monotone continuous penalty extensions `f_tilde n`, there exist
nonnegative Lagrange multipliers `(α_star, β_star, γ_star, ν_star)` satisfying complementary
slackness, the partial-derivative stationarity equations (`Appendix.tex:142-147`), and
`HasFDerivAt (p4Lagrangian ...) 0 (x_star, y_star)`. -/
theorem p4_kkt_exists {ι : Type*} [Fintype ι] {M : ℕ} (hM : 0 < M)
    {E_l E_t E_bar D_bar_l D_bar_t D_bar_e v w : ι → ℝ} {f_tilde : ι → ℝ → ℝ}
    (hEl : ∀ n, 0 < E_l n) (hEt : ∀ n, 0 < E_t n) (hEbar : ∀ n, 0 < E_bar n)
    (hDl : ∀ n, 0 < D_bar_l n) (hDt : ∀ n, 0 < D_bar_t n)
    (hf_mono : ∀ n, Monotone (f_tilde n)) (hf_cont : ∀ n, Continuous (f_tilde n))
    {x_star y_star : ι → ℝ} (hfeas : (x_star, y_star) ∈ p4ActiveFeasible M E_t E_bar)
    (hmin : IsMinOn
      (fun ρ ↦ p4Obj E_l E_t E_bar D_bar_l D_bar_t D_bar_e v w f_tilde ρ.1 ρ.2)
      (p4ActiveFeasible M E_t E_bar) (x_star, y_star)) :
    ∃ (α_star : ℝ) (β_star γ_star ν_star : ι → ℝ),
      0 ≤ α_star ∧ (∀ n, 0 ≤ β_star n) ∧ (∀ n, 0 ≤ γ_star n) ∧ (∀ n, 0 ≤ ν_star n) ∧
      α_star * ((∑ n : ι, y_star n * E_bar n / E_t n) - (M : ℝ)) = 0 ∧
      (∀ n, β_star n * (x_star n + y_star n - 1) = 0) ∧
      (∀ n, γ_star n * x_star n = 0) ∧
      (∀ n, ν_star n * y_star n = 0) ∧
      (∀ n, p4TermDx (E_bar n / (E_l n * D_bar_l n)) (E_bar n / (E_t n * D_bar_t n))
          (D_bar_l n - 1) (D_bar_t n + D_bar_e n - 1) (v n) (f_tilde n)
          (x_star n) (y_star n) + β_star n - γ_star n = 0) ∧
      (∀ n, p4TermDy (E_bar n / (E_l n * D_bar_l n)) (E_bar n / (E_t n * D_bar_t n))
          (D_bar_l n - 1) (D_bar_t n + D_bar_e n - 1) (w n) (f_tilde n)
          (x_star n) (y_star n) + (E_bar n / E_t n) * α_star + β_star n - ν_star n = 0) ∧
      HasFDerivAt
        (fun ρ : (ι → ℝ) × (ι → ℝ) ↦
          p4Lagrangian M E_l E_t E_bar D_bar_l D_bar_t D_bar_e v w f_tilde
            ρ.1 ρ.2 α_star β_star γ_star ν_star)
        (0 : StrongDual ℝ ((ι → ℝ) × (ι → ℝ))) (x_star, y_star) := by
  classical
  let C := p4ActiveDomain E_l E_t E_bar D_bar_l D_bar_t
  let f₀ : ((ι → ℝ) × (ι → ℝ)) → ℝ :=
    fun ρ ↦ p4Obj E_l E_t E_bar D_bar_l D_bar_t D_bar_e v w f_tilde ρ.1 ρ.2
  let g := p4Constraints M E_t E_bar
  let f₀' := p4ObjGrad E_l E_t E_bar D_bar_l D_bar_t D_bar_e v w f_tilde (x_star, y_star)
  let g' := p4ConstraintsDeriv E_t E_bar
  have hfeas_eq : TauCeti.ineqFeasibleSet C g = p4ActiveFeasible M E_t E_bar :=
    ineqFeasibleSet_p4Constraints_eq M hEl hEt hEbar hDl hDt
  have hfeas' : (x_star, y_star) ∈ TauCeti.ineqFeasibleSet C g := hfeas_eq ▸ hfeas
  have hdom : (x_star, y_star) ∈ C := (TauCeti.mem_ineqFeasibleSet_iff.1 hfeas').1
  have hmin' : IsMinOn f₀ (TauCeti.ineqFeasibleSet C g) (x_star, y_star) := hfeas_eq ▸ hmin
  have hC_conv : Convex ℝ C := convex_p4ActiveDomain E_l E_t E_bar D_bar_l D_bar_t
  have hf₀_conv : ConvexOn ℝ C f₀ := p4Obj_convexOn_p4ActiveDomain hf_mono
  have hg_conv : ∀ i, ConvexOn ℝ C (g i) := fun i ↦ p4Constraints_convexOn M E_t E_bar hC_conv i
  have hf₀_deriv : HasFDerivAt f₀ f₀' (x_star, y_star) := p4Obj_hasFDerivAt hf_cont hdom
  have hg_deriv : ∀ i, HasFDerivAt (g i) (g' i) (x_star, y_star) :=
    fun i ↦ p4Constraints_hasFDerivAt M E_t E_bar i (x_star, y_star)
  have hsl : TauCeti.HasSlaterCondition C g :=
    p4_hasSlaterCondition hM hEl hEt hEbar hDl hDt
  obtain ⟨lam, hkkt⟩ :=
    (TauCeti.feasible_and_isMinOn_iff_exists_isKKTPairOn hC_conv hf₀_conv hg_conv
      hf₀_deriv.hasFDerivWithinAt (fun i ↦ (hg_deriv i).hasFDerivWithinAt) hsl).1
      ⟨hfeas', hmin'⟩
  obtain ⟨_, _, _, hlam_nn, hcompl, hstat_sub⟩ := TauCeti.isKKTPairOn_iff.1 hkkt
  have hstat_zero : f₀' + ∑ i, lam i • g' i = 0 :=
    eq_zero_of_open_nonneg_sub (isOpen_p4ActiveDomain E_l E_t E_bar D_bar_l D_bar_t) hdom
      (f₀' + ∑ i, lam i • g' i) hstat_sub
  let α_star : ℝ := lam (.inl ())
  let β_star : ι → ℝ := fun n ↦ lam (.inr (.inl n))
  let γ_star : ι → ℝ := fun n ↦ lam (.inr (.inr (.inl n)))
  let ν_star : ι → ℝ := fun n ↦ lam (.inr (.inr (.inr n)))
  have hlam_eq : lam = Sum.elim (fun _ ↦ α_star) (Sum.elim β_star (Sum.elim γ_star ν_star)) := by
    ext i
    rcases i with u | n | n | n
    · cases u; rfl
    · rfl
    · rfl
    · rfl
  have hcompl_γ : ∀ n, γ_star n * x_star n = 0 := fun n ↦ by
    have h := hcompl (.inr (.inr (.inl n)))
    simp only [g, p4Constraints_inr_inr_inl, mul_neg, neg_eq_zero] at h
    exact h
  have hcompl_ν : ∀ n, ν_star n * y_star n = 0 := fun n ↦ by
    have h := hcompl (.inr (.inr (.inr n)))
    simp only [g, p4Constraints_inr_inr_inr, mul_neg, neg_eq_zero] at h
    exact h
  have hsingle : ∀ (u : ι → ℝ) (k : ι),
      ∑ n : ι, u n * (Pi.single k (1 : ℝ) : ι → ℝ) n = u k := by
    intro u k
    rw [Finset.sum_eq_single k (fun n _ hne ↦ by simp [hne])
      (fun hk ↦ absurd (Finset.mem_univ k) hk)]
    simp
  have hsingle_neg : ∀ (u : ι → ℝ) (k : ι),
      ∑ n : ι, u n * -((Pi.single k (1 : ℝ) : ι → ℝ) n) = -u k := by
    intro u k
    simp only [mul_neg, Finset.sum_neg_distrib, hsingle]
  have hdx : ∀ k, p4TermDx (E_bar k / (E_l k * D_bar_l k)) (E_bar k / (E_t k * D_bar_t k))
      (D_bar_l k - 1) (D_bar_t k + D_bar_e k - 1) (v k) (f_tilde k)
      (x_star k) (y_star k) + β_star k - γ_star k = 0 := fun k ↦ by
    have heval := congrArg (fun Φ : StrongDual ℝ ((ι → ℝ) × (ι → ℝ)) ↦
      Φ (Pi.single k (1 : ℝ), (0 : ι → ℝ))) hstat_zero
    have hu : (default : Unit) = () := rfl
    simp only [add_apply, sum_apply, smul_apply, smul_eq_mul, zero_apply,
      f₀', g', p4ObjGrad_apply, Fintype.sum_sum_type, Fintype.sum_unique,
      p4ConstraintsDeriv_inr_inl, p4ConstraintsDeriv_inr_inr_inl,
      p4ConstraintsDeriv_inr_inr_inr, Pi.zero_apply, mul_zero, add_zero, Finset.sum_const_zero,
      neg_zero] at heval
    rw [hu, p4ConstraintsDeriv_inl] at heval
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add] at heval
    rw [hsingle, hsingle, hsingle_neg] at heval
    linarith
  have hdy : ∀ k, p4TermDy (E_bar k / (E_l k * D_bar_l k)) (E_bar k / (E_t k * D_bar_t k))
      (D_bar_l k - 1) (D_bar_t k + D_bar_e k - 1) (w k) (f_tilde k)
      (x_star k) (y_star k) + (E_bar k / E_t k) * α_star + β_star k - ν_star k = 0 := fun k ↦ by
    have heval := congrArg (fun Φ : StrongDual ℝ ((ι → ℝ) × (ι → ℝ)) ↦
      Φ ((0 : ι → ℝ), Pi.single k (1 : ℝ))) hstat_zero
    have hu : (default : Unit) = () := rfl
    simp only [add_apply, sum_apply, smul_apply, smul_eq_mul, zero_apply,
      f₀', g', p4ObjGrad_apply, Fintype.sum_sum_type, Fintype.sum_unique,
      p4ConstraintsDeriv_inr_inl, p4ConstraintsDeriv_inr_inr_inl,
      p4ConstraintsDeriv_inr_inr_inr, Pi.zero_apply, mul_zero, zero_add, neg_zero,
      Finset.sum_const_zero] at heval
    rw [hu, p4ConstraintsDeriv_inl] at heval
    rw [hsingle, hsingle, hsingle, hsingle_neg] at heval
    linarith
  have hlag_deriv : HasFDerivAt
      (fun ρ : (ι → ℝ) × (ι → ℝ) ↦
        p4Lagrangian M E_l E_t E_bar D_bar_l D_bar_t D_bar_e v w f_tilde
          ρ.1 ρ.2 α_star β_star γ_star ν_star)
      (0 : StrongDual ℝ ((ι → ℝ) × (ι → ℝ))) (x_star, y_star) := by
    have hsum_deriv : HasFDerivAt
        (f₀ + ∑ i, fun ρ ↦ lam i * g i ρ)
        (f₀' + ∑ i, lam i • g' i) (x_star, y_star) :=
      hf₀_deriv.add (HasFDerivAt.sum fun i _ ↦ (hg_deriv i).const_smul (lam i))
    rw [hstat_zero] at hsum_deriv
    refine hsum_deriv.congr_of_eventuallyEq (Eventually.of_forall fun ρ ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [p4Lagrangian_eq_ineqLagrangian, TauCeti.ineqLagrangian_def, ← hlam_eq]
    simp only [Finset.sum_apply]
    rfl
  refine ⟨α_star, β_star, γ_star, ν_star, hlam_nn (.inl ()),
    fun n ↦ hlam_nn (.inr (.inl n)), fun n ↦ hlam_nn (.inr (.inr (.inl n))),
    fun n ↦ hlam_nn (.inr (.inr (.inr n))), hcompl (.inl ()),
    fun n ↦ hcompl (.inr (.inl n)), hcompl_γ, hcompl_ν, hdx, hdy, hlag_deriv⟩

/-- Auxiliary algebraic identity `(eq1-2)` in `Appendix.tex:167-170`. -/
private lemma kkt_coeff_identity (a b c d x y : ℝ) (hden : a * x + b * y ≠ 0) :
    (a * b * (d - c) * (x + y) + a - b) / (a * x + b * y) =
      (a - b) * ((1 + a * c * x + b * d * y) / (a * x + b * y)) + b * d - a * c := by
  field_simp [hden]
  ring

/-- **Algebraic reduction (`eq1-2`, `KKT-1`, `KKT-final-2`)**: eliminates `β_n^*` between the two
KKT stationarity equations (`Appendix.tex:142-147`) to obtain equation `\eqref{KKT-final-2}`. -/
theorem kkt_algebraic_reduction
    {E_l E_t E_bar D_bar_l D_bar_t D_bar_e v w x_star y_star α_star β_star γ_star ν_star : ℝ}
    {f_tilde : ℝ → ℝ}
    (hEl : E_l ≠ 0) (hEt : E_t ≠ 0) (hEbar : E_bar ≠ 0) (hDl : D_bar_l ≠ 0) (hDt : D_bar_t ≠ 0)
    (hden : (E_bar / (E_l * D_bar_l)) * x_star + (E_bar / (E_t * D_bar_t)) * y_star ≠ 0)
    (hdx : p4TermDx (E_bar / (E_l * D_bar_l)) (E_bar / (E_t * D_bar_t))
        (D_bar_l - 1) (D_bar_t + D_bar_e - 1) v f_tilde x_star y_star + β_star - γ_star = 0)
    (hdy : p4TermDy (E_bar / (E_l * D_bar_l)) (E_bar / (E_t * D_bar_t))
        (D_bar_l - 1) (D_bar_t + D_bar_e - 1) w f_tilde x_star y_star +
        (E_bar / E_t) * α_star + β_star - ν_star = 0) :
    let g_val := singleOptAge E_l E_t E_bar D_bar_l D_bar_t D_bar_e x_star y_star
    let h_t := g_val - (D_bar_t + D_bar_e - 1)
    let h_l := g_val - (D_bar_l - 1)
    priorityEdge f_tilde D_bar_t D_bar_e w h_t / (E_t * D_bar_t) -
      priorityLocal f_tilde D_bar_l v h_l / (E_l * D_bar_l) -
      (γ_star - ν_star) / E_bar = α_star / E_t := by
  dsimp only
  set a := E_bar / (E_l * D_bar_l)
  set b := E_bar / (E_t * D_bar_t)
  set c := D_bar_l - 1
  set d := D_bar_t + D_bar_e - 1
  set G := (1 + a * c * x_star + b * d * y_star) / (a * x_star + b * y_star)
  have hG_eq : singleOptAge E_l E_t E_bar D_bar_l D_bar_t D_bar_e x_star y_star = G := by
    rw [singleOptAge_def]
  rw [hG_eq]
  have hht : G - (D_bar_t + D_bar_e - 1) + D_bar_t + D_bar_e - 1 = G := by ring
  have hhl : G - (D_bar_l - 1) + D_bar_l - 1 = G := by ring
  rw [priorityEdge_def, priorityLocal_def, hht, hhl]
  rw [p4TermDx_def] at hdx
  rw [p4TermDy_def] at hdy
  change a * extCumPenalty f_tilde G +
      ((a * b * y_star * (c - d) - a) / (a * x_star + b * y_star)) * f_tilde G -
      a * v + β_star - γ_star = 0 at hdx
  change b * extCumPenalty f_tilde G +
      ((a * b * x_star * (d - c) - b) / (a * x_star + b * y_star)) * f_tilde G -
      b * w + (E_bar / E_t) * α_star + β_star - ν_star = 0 at hdy
  have hsub :
      (a - b) * extCumPenalty f_tilde G +
        ((a * b * y_star * (c - d) - a - (a * b * x_star * (d - c) - b)) /
          (a * x_star + b * y_star)) * f_tilde G -
        a * v + b * w - (E_bar / E_t) * α_star - γ_star + ν_star = 0 := by
    linear_combination hdx - hdy
  have hcoeff :
      (a * b * y_star * (c - d) - a - (a * b * x_star * (d - c) - b)) /
        (a * x_star + b * y_star) =
      -((a - b) * G + b * d - a * c) := by
    have hid := kkt_coeff_identity a b c d x_star y_star hden
    have hnum : a * b * y_star * (c - d) - a - (a * b * x_star * (d - c) - b) =
        -(a * b * (d - c) * (x_star + y_star) + a - b) := by ring
    rw [hnum, neg_div, hid]
  rw [hcoeff] at hsub
  have hrearr :
      b * ((G - d) * f_tilde G - (extCumPenalty f_tilde G - w)) -
        a * ((G - c) * f_tilde G - (extCumPenalty f_tilde G - v)) -
        (γ_star - ν_star) - (E_bar / E_t) * α_star = 0 := by
    linear_combination hsub
  have hsplit :
      ((G - (D_bar_t + D_bar_e - 1)) * f_tilde G - (extCumPenalty f_tilde G - w)) /
          (E_t * D_bar_t) -
        ((G - (D_bar_l - 1)) * f_tilde G - (extCumPenalty f_tilde G - v)) /
          (E_l * D_bar_l) -
        (γ_star - ν_star) / E_bar - α_star / E_t =
      (b * ((G - d) * f_tilde G - (extCumPenalty f_tilde G - w)) -
        a * ((G - c) * f_tilde G - (extCumPenalty f_tilde G - v)) -
        (γ_star - ν_star) - (E_bar / E_t) * α_star) / E_bar := by
    set Fval := extCumPenalty f_tilde G
    set fval := f_tilde G
    set Gval := G
    dsimp only [a, b, c, d]
    field_simp [hEl, hEt, hEbar, hDl, hDt]
  rw [hrearr, zero_div] at hsplit
  linarith

/-- **Theorem 1 (`\label{thm-lagrange}`, `2-Bound.tex:139-158`)**: Any active minimizer
`(x_star, y_star)` of problem P4 admits nonnegative Lagrange multipliers
`(α_star, β_star, γ_star, ν_star)` satisfying complementary slackness and the KKT priority
equation `\eqref{KKT-final-2}`. -/
theorem theorem_thm_lagrange {ι : Type*} [Fintype ι] {M : ℕ} (hM : 0 < M)
    {E_l E_t E_bar D_bar_l D_bar_t D_bar_e v w : ι → ℝ} {f_tilde : ι → ℝ → ℝ}
    (hEl : ∀ n, 0 < E_l n) (hEt : ∀ n, 0 < E_t n) (hEbar : ∀ n, 0 < E_bar n)
    (hDl : ∀ n, 0 < D_bar_l n) (hDt : ∀ n, 0 < D_bar_t n)
    (hf_mono : ∀ n, Monotone (f_tilde n)) (hf_cont : ∀ n, Continuous (f_tilde n))
    {x_star y_star : ι → ℝ} (hfeas : (x_star, y_star) ∈ p4ActiveFeasible M E_t E_bar)
    (hmin : IsMinOn
      (fun ρ ↦ p4Obj E_l E_t E_bar D_bar_l D_bar_t D_bar_e v w f_tilde ρ.1 ρ.2)
      (p4ActiveFeasible M E_t E_bar) (x_star, y_star)) :
    ∃ (α_star : ℝ) (β_star γ_star ν_star : ι → ℝ),
      0 ≤ α_star ∧ (∀ n, 0 ≤ β_star n) ∧ (∀ n, 0 ≤ γ_star n) ∧ (∀ n, 0 ≤ ν_star n) ∧
      α_star * ((∑ n : ι, y_star n * E_bar n / E_t n) - (M : ℝ)) = 0 ∧
      (∀ n, β_star n * (x_star n + y_star n - 1) = 0) ∧
      (∀ n, γ_star n * x_star n = 0) ∧
      (∀ n, ν_star n * y_star n = 0) ∧
      ∀ n,
        let g_n := singleOptAge (E_l n) (E_t n) (E_bar n) (D_bar_l n) (D_bar_t n) (D_bar_e n)
          (x_star n) (y_star n)
        let h_t_n := g_n - (D_bar_t n + D_bar_e n - 1)
        let h_l_n := g_n - (D_bar_l n - 1)
        priorityEdge (f_tilde n) (D_bar_t n) (D_bar_e n) (w n) h_t_n / (E_t n * D_bar_t n) -
          priorityLocal (f_tilde n) (D_bar_l n) (v n) h_l_n / (E_l n * D_bar_l n) -
          (γ_star n - ν_star n) / E_bar n = α_star / E_t n := by
  obtain ⟨α_star, β_star, γ_star, ν_star, hα, hβ, hγ, hν, hcα, hcβ, hcγ, hcν, hdx, hdy, _⟩ :=
    p4_kkt_exists hM hEl hEt hEbar hDl hDt hf_mono hf_cont hfeas hmin
  refine ⟨α_star, β_star, γ_star, ν_star, hα, hβ, hγ, hν, hcα, hcβ, hcγ, hcν, fun n ↦ ?_⟩
  have hdom := (TauCeti.mem_ineqFeasibleSet_iff.1
    (ineqFeasibleSet_p4Constraints_eq M hEl hEt hEbar hDl hDt ▸ hfeas)).1
  have hden := (mem_p4ActiveDomain_iff.1 hdom n).ne'
  exact kkt_algebraic_reduction (hEl n).ne' (hEt n).ne' (hEbar n).ne' (hDl n).ne' (hDt n).ne'
    hden (hdx n) (hdy n)

/-- On `p4ActiveFeasible`, complementary slackness `γ n * x n = 0` and `ν n * y n = 0` imply
that `γ n` and `ν n` cannot both be strictly positive (`2-Bound.tex:172`). -/
theorem not_pos_gamma_and_pos_nu {ι : Type*} [Fintype ι] {M : ℕ} {E_t E_bar : ι → ℝ}
    {x y γ ν : ι → ℝ} (hfeas : (x, y) ∈ p4ActiveFeasible M E_t E_bar)
    (hcγ : ∀ n, γ n * x n = 0) (hcν : ∀ n, ν n * y n = 0) (n : ι) :
    ¬ (0 < γ n ∧ 0 < ν n) := by
  rintro ⟨hγ, hν⟩
  have hxy : 0 < x n + y n := (mem_p4ActiveFeasible_iff.1 hfeas).2 n
  have hx0 : x n = 0 := (mul_eq_zero.1 (hcγ n)).resolve_left hγ.ne'
  have hy0 : y n = 0 := (mul_eq_zero.1 (hcν n)).resolve_left hν.ne'
  linarith

/-- **Remark 1 (`\label{eq2-1}`, `2-Bound.tex:171-178`)**: When both `0 < x_star n` and
`0 < y_star n`, complementary slackness forces `γ_star n = 0` and `ν_star n = 0`, simplifying
`\eqref{KKT-final-2}` to `\eqref{eq2-1}`. -/
theorem remark_kkt_interior
    {E_l E_t E_bar D_bar_l D_bar_t D_bar_e v w x_star y_star α_star γ_star ν_star : ℝ}
    {f_tilde : ℝ → ℝ}
    (hEt : E_t ≠ 0)
    (hx_pos : 0 < x_star) (hy_pos : 0 < y_star)
    (hcγ : γ_star * x_star = 0) (hcν : ν_star * y_star = 0)
    (hkkt :
      let g_val := singleOptAge E_l E_t E_bar D_bar_l D_bar_t D_bar_e x_star y_star
      let h_t := g_val - (D_bar_t + D_bar_e - 1)
      let h_l := g_val - (D_bar_l - 1)
      priorityEdge f_tilde D_bar_t D_bar_e w h_t / (E_t * D_bar_t) -
        priorityLocal f_tilde D_bar_l v h_l / (E_l * D_bar_l) -
        (γ_star - ν_star) / E_bar = α_star / E_t) :
    let g_val := singleOptAge E_l E_t E_bar D_bar_l D_bar_t D_bar_e x_star y_star
    let h_t := g_val - (D_bar_t + D_bar_e - 1)
    let h_l := g_val - (D_bar_l - 1)
    γ_star = 0 ∧ ν_star = 0 ∧
      (1 / D_bar_t) * priorityEdge f_tilde D_bar_t D_bar_e w h_t -
        (E_t / (E_l * D_bar_l)) * priorityLocal f_tilde D_bar_l v h_l = α_star := by
  have hγ0 : γ_star = 0 := (mul_eq_zero.1 hcγ).resolve_right hx_pos.ne'
  have hν0 : ν_star = 0 := (mul_eq_zero.1 hcν).resolve_right hy_pos.ne'
  refine ⟨hγ0, hν0, ?_⟩
  dsimp only at hkkt ⊢
  rw [hγ0, hν0, sub_self, zero_div, sub_zero] at hkkt
  have hmul := congrArg (· * E_t) hkkt
  have hleft :
      (priorityEdge f_tilde D_bar_t D_bar_e w
          (singleOptAge E_l E_t E_bar D_bar_l D_bar_t D_bar_e x_star y_star -
            (D_bar_t + D_bar_e - 1)) / (E_t * D_bar_t) -
        priorityLocal f_tilde D_bar_l v
          (singleOptAge E_l E_t E_bar D_bar_l D_bar_t D_bar_e x_star y_star -
            (D_bar_l - 1)) / (E_l * D_bar_l)) * E_t =
      (1 / D_bar_t) * priorityEdge f_tilde D_bar_t D_bar_e w
          (singleOptAge E_l E_t E_bar D_bar_l D_bar_t D_bar_e x_star y_star -
            (D_bar_t + D_bar_e - 1)) -
        (E_t / (E_l * D_bar_l)) * priorityLocal f_tilde D_bar_l v
          (singleOptAge E_l E_t E_bar D_bar_l D_bar_t D_bar_e x_star y_star -
            (D_bar_l - 1)) := by
    field_simp [hEt]
  rw [hleft, div_mul_cancel₀ _ hEt] at hmul
  exact hmul

/-- Non-vacuity witness showing all hypotheses of `theorem_thm_lagrange` and
`remark_kkt_interior` are jointly satisfiable at an interior symmetric minimizer of **P4** on a
two-device (`Fin 2`), single-channel (`M = 1`) system with linear penalty `f(x) = x`. -/
theorem exists_nondegenerate_p4_kkt_minimizer :
    let E_l : Fin 2 → ℝ := fun _ ↦ 10
    let E_t : Fin 2 → ℝ := fun _ ↦ 1
    let E_bar : Fin 2 → ℝ := fun _ ↦ 1
    let D_bar_l : Fin 2 → ℝ := fun _ ↦ 1
    let D_bar_t : Fin 2 → ℝ := fun _ ↦ 1
    let D_bar_e : Fin 2 → ℝ := fun _ ↦ 0
    let v : Fin 2 → ℝ := fun _ ↦ 0
    let w : Fin 2 → ℝ := fun _ ↦ 0
    let f_tilde : Fin 2 → ℝ → ℝ := fun _ x ↦ x
    let x_star : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let y_star : Fin 2 → ℝ := fun _ ↦ 1 / 2
    (x_star, y_star) ∈ p4ActiveFeasible 1 E_t E_bar ∧
    IsMinOn (fun ρ ↦ p4Obj E_l E_t E_bar D_bar_l D_bar_t D_bar_e v w f_tilde ρ.1 ρ.2)
      (p4ActiveFeasible 1 E_t E_bar) (x_star, y_star) ∧
    ∃ (α_star : ℝ) (β_star γ_star ν_star : Fin 2 → ℝ),
      0 ≤ α_star ∧ (∀ n, 0 ≤ β_star n) ∧ (∀ n, γ_star n = 0 ∧ ν_star n = 0) ∧
      ∀ n,
        let g_n := singleOptAge (E_l n) (E_t n) (E_bar n) (D_bar_l n) (D_bar_t n) (D_bar_e n)
          (x_star n) (y_star n)
        let h_t_n := g_n - (D_bar_t n + D_bar_e n - 1)
        let h_l_n := g_n - (D_bar_l n - 1)
        (1 / D_bar_t n) * priorityEdge (f_tilde n) (D_bar_t n) (D_bar_e n) (w n) h_t_n -
          (E_t n / (E_l n * D_bar_l n)) *
            priorityLocal (f_tilde n) (D_bar_l n) (v n) h_l_n = α_star := by
  intro E_l E_t E_bar D_bar_l D_bar_t D_bar_e v w f_tilde x_star y_star
  have hfeas : (x_star, y_star) ∈ p4ActiveFeasible 1 E_t E_bar := by
    rw [mem_p4ActiveFeasible_iff, mem_p4Feasible_iff]
    refine ⟨⟨?_, fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩,
      fun _ ↦ by norm_num⟩
    simp [E_t, E_bar, y_star]
  have hobj : ∀ ρ ∈ p4ActiveFeasible 1 E_t E_bar,
      p4Obj E_l E_t E_bar D_bar_l D_bar_t D_bar_e v w f_tilde ρ.1 ρ.2 =
        1 / (2 * ((1 / 10 : ℝ) * ρ.1 0 + ρ.2 0)) +
          1 / (2 * ((1 / 10 : ℝ) * ρ.1 1 + ρ.2 1)) := by
    intro ρ hρ
    rw [p4Obj_def, Fin.sum_univ_two, Fin.sum_univ_two]
    have hext (u : ℝ) : extCumPenalty (fun x ↦ x) u = u ^ 2 / 2 := by
      rw [extCumPenalty_def]
      have hd : ∀ x ∈ Set.uIcc (0 : ℝ) u, HasDerivAt (fun t : ℝ ↦ t * t / 2) x x := by
        intro x _
        have h : HasDerivAt (fun t : ℝ ↦ t * t / 2) ((1 * x + x * 1) / 2) x :=
          ((hasDerivAt_id x).mul (hasDerivAt_id x)).div_const 2
        rwa [show (1 * x + x * 1) / 2 = x by ring] at h
      have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (continuous_id.intervalIntegrable _ _)
      calc ∫ t in (0 : ℝ)..u, t = u * u / 2 - 0 * 0 / 2 := hi
        _ = u ^ 2 / 2 := by ring
    have hr (n : Fin 2) : (1 / 10 : ℝ) * ρ.1 n + ρ.2 n ≠ 0 := by
      rw [mem_p4ActiveFeasible_iff, mem_p4Feasible_iff] at hρ
      have := hρ.2 n
      have := hρ.1.2.2.1 n
      have := hρ.1.2.2.2 n
      linarith
    simp only [E_l, E_t, E_bar, D_bar_l, D_bar_t, D_bar_e, v, w, f_tilde,
      singleOptAge_unit_delay, hext]
    have h0 := hr 0
    have h1 := hr 1
    field_simp [h0, h1]
    ring
  have hmin : IsMinOn (fun ρ ↦ p4Obj E_l E_t E_bar D_bar_l D_bar_t D_bar_e v w f_tilde ρ.1 ρ.2)
      (p4ActiveFeasible 1 E_t E_bar) (x_star, y_star) := by
    rw [isMinOn_iff]
    intro ρ hρ
    rw [hobj ρ hρ, hobj (x_star, y_star) hfeas]
    have hρ' := hρ
    rw [mem_p4ActiveFeasible_iff, mem_p4Feasible_iff] at hρ'
    have hM : ρ.2 0 + ρ.2 1 ≤ 1 := by simpa [E_t, E_bar, Fin.sum_univ_two] using hρ'.1.1
    have h0_sum := hρ'.1.2.1 0
    have h1_sum := hρ'.1.2.1 1
    have hx0 := hρ'.1.2.2.1 0
    have hy0 := hρ'.1.2.2.2 0
    have hact0 := hρ'.2 0
    have hx1 := hρ'.1.2.2.1 1
    have hy1 := hρ'.1.2.2.2 1
    have hact1 := hρ'.2 1
    set r0 := (1 / 10 : ℝ) * ρ.1 0 + ρ.2 0
    set r1 := (1 / 10 : ℝ) * ρ.1 1 + ρ.2 1
    have hr0_pos : 0 < r0 := by dsimp [r0]; linarith
    have hr1_pos : 0 < r1 := by dsimp [r1]; linarith
    have hr_sum : r0 + r1 ≤ 11 / 10 := by
      dsimp [r0, r1]
      linarith
    have hstar_val : 1 / (2 * ((1 / 10 : ℝ) * x_star 0 + y_star 0)) +
        1 / (2 * ((1 / 10 : ℝ) * x_star 1 + y_star 1)) = 20 / 11 := by
      simp [x_star, y_star]
      norm_num
    rw [hstar_val]
    have hcs : 2 / (r0 + r1) ≤ 1 / (2 * r0) + 1 / (2 * r1) := by
      have hd : 1 / (2 * r0) + 1 / (2 * r1) - 2 / (r0 + r1) =
          (r0 - r1) ^ 2 / (2 * r0 * r1 * (r0 + r1)) := by
        field_simp [hr0_pos.ne', hr1_pos.ne', (add_pos hr0_pos hr1_pos).ne']
        ring
      have hnn : 0 ≤ (r0 - r1) ^ 2 / (2 * r0 * r1 * (r0 + r1)) := by positivity
      linarith
    have hmono : (20 / 11 : ℝ) ≤ 2 / (r0 + r1) := by
      rw [le_div_iff₀ (add_pos hr0_pos hr1_pos)]
      linarith
    exact hmono.trans hcs
  obtain ⟨α_star, β_star, γ_star, ν_star, hα, hβ, _, _, _, _, hcγ, hcν, hkkt⟩ :=
    theorem_thm_lagrange (M := 1) Nat.one_pos (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
      (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
      (fun _ ↦ monotone_id) (fun _ ↦ continuous_id) hfeas hmin
  refine ⟨hfeas, hmin, α_star, β_star, γ_star, ν_star, hα, hβ, fun n ↦ ?_, fun n ↦ ?_⟩
  · have hr := remark_kkt_interior (by norm_num) (by norm_num : 0 < x_star n)
      (by norm_num : 0 < y_star n) (hcγ n) (hcν n) (hkkt n)
    exact ⟨hr.1, hr.2.1⟩
  · have hr := remark_kkt_interior (by norm_num) (by norm_num : 0 < x_star n)
      (by norm_num : 0 < y_star n) (hcγ n) (hcν n) (hkkt n)
    exact hr.2.2

end
end

end Papers.arxiv_2310_18895
