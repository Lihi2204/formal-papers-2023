module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Filmus, Itai Leigh, Artur Riazanov,
   Dmitry Sokolov, "Sampling and Certifying Symmetric Functions", arXiv:2305.04363,
   https://arxiv.org/abs/2305.04363. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2305_04363.Defs
public import Papers.arxiv_2305_04363.RobustSunflower
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Probability.StatisticalDistance.Event
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2305_04363.SamplingU1

/-!
# Generalized Lower Bound for Sampling Low-Weight Distributions

Formalizes Section 3.2 (Theorem 3.2) of *"Sampling and Certifying Symmetric Functions"*
(`arXiv:2305.04363`) under standard Lean axioms.

## Main results

* `Papers.arxiv_2305_04363.dnf_sampling_general_lower_bound`: Theorem 3.2
  (`thm:general-sunflowers`, `random.tex:739`), proved for arbitrary DNF size `s` via
  `dnf_sparsification`.
-/

public section

namespace Papers.arxiv_2305_04363

open Cslib Cslib.BitString Cslib.Probability.PMF Cslib.Logic.PL Finset
open scoped unitInterval ENNReal Cslib.Probability.PMF

/-! ### Section 3.2: Generalized Lower Bound for Low-Weight Distributions (Theorem 3.2) -/

/-- Coupling bound: the total variation distance between two pushforwards of `μ` is at most the
probability that the two maps disagree. -/
private theorem dist_map_le_toOuterMeasure_ne {α β : Type*} [Finite α] [Fintype β]
    (μ : PMF α) (f g : α → β) :
    dist (μ.map f) (μ.map g) ≤ (μ.toOuterMeasure {y | f y ≠ g y}).toReal := by
  classical
  have := Fintype.ofFinite α
  have hdist_eq : dist (μ.map f) (μ.map g) =
      (∑ z : β, |((μ.map f) z).toReal - ((μ.map g) z).toReal|) / 2 := rfl
  rw [hdist_eq, toOuterMeasure_apply_toReal]
  have hpt : ∀ z : β,
      |((μ.map f) z).toReal - ((μ.map g) z).toReal| ≤
      ∑ y : α, if f y ≠ g y ∧ (f y = z ∨ g y = z) then (μ y).toReal else 0 := by
    intro z
    have hmap_apply : ∀ h : α → β,
        ((μ.map h) z).toReal = ∑ y : α, if h y = z then (μ y).toReal else 0 := by
      intro h
      have h1 : (μ.map h) z = (μ.map h).toOuterMeasure {z} := by simp
      rw [h1, PMF.toOuterMeasure_map_apply, toOuterMeasure_apply_toReal]
      refine Finset.sum_congr rfl fun y _ => by simp
    rw [hmap_apply f, hmap_apply g, ← Finset.sum_sub_distrib]
    calc |∑ y : α, ((if f y = z then (μ y).toReal else 0) -
            (if g y = z then (μ y).toReal else 0))|
        ≤ ∑ y : α, |(if f y = z then (μ y).toReal else 0) -
            (if g y = z then (μ y).toReal else 0)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ y : α, if f y ≠ g y ∧ (f y = z ∨ g y = z) then (μ y).toReal else 0 := by
          refine Finset.sum_le_sum fun y _ => ?_
          by_cases hfz : f y = z <;> by_cases hgz : g y = z
          · simp [hfz, hgz]
          · have hne : f y ≠ g y := fun h => hgz (h.symm.trans hfz)
            have hite : (if f y ≠ g y ∧ (f y = z ∨ g y = z) then (μ y).toReal else 0) =
                (μ y).toReal := ite_eq_left ⟨hne, Or.inl hfz⟩
            rw [hite]
            simp only [hfz, hgz, ↓reduceIte, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg, le_refl]
          · have hne : f y ≠ g y := fun h => hfz (h.trans hgz)
            have hite : (if f y ≠ g y ∧ (f y = z ∨ g y = z) then (μ y).toReal else 0) =
                (μ y).toReal := ite_eq_left ⟨hne, Or.inr hgz⟩
            rw [hite]
            simp only [hfz, hgz, ↓reduceIte, zero_sub, abs_neg,
              abs_of_nonneg ENNReal.toReal_nonneg, le_refl]
          · simp [hfz, hgz]
  have hsum_le : ∑ z : β, |((μ.map f) z).toReal - ((μ.map g) z).toReal| ≤
      2 * ∑ y : α, if y ∈ ({y : α | f y ≠ g y} : Set _) then (μ y).toReal else 0 := by
    calc _ ≤ ∑ z : β, ∑ y : α,
            if f y ≠ g y ∧ (f y = z ∨ g y = z) then (μ y).toReal else 0 :=
          Finset.sum_le_sum fun z _ => hpt z
      _ = ∑ y : α, ∑ z : β,
            if f y ≠ g y ∧ (f y = z ∨ g y = z) then (μ y).toReal else 0 := Finset.sum_comm
      _ ≤ ∑ y : α, 2 * (if y ∈ ({y : α | f y ≠ g y} : Set _) then (μ y).toReal else 0) := by
          refine Finset.sum_le_sum fun y _ => ?_
          by_cases hne : f y ≠ g y
          · have hsub : (Finset.univ.filter fun z : β => f y = z ∨ g y = z) = {f y, g y} := by
              ext z; simp [eq_comm]
            have hcard : ({f y, g y} : Finset β).card ≤ 2 :=
              (Finset.card_insert_le _ _).trans (by simp)
            have h1 : (∑ z : β, if f y ≠ g y ∧ (f y = z ∨ g y = z) then (μ y).toReal else 0) =
                ∑ _z ∈ ({f y, g y} : Finset β), (μ y).toReal := by
              rw [← hsub, Finset.sum_filter]
              refine Finset.sum_congr rfl fun z _ => by simp [hne]
            rw [h1, Finset.sum_const, nsmul_eq_mul]
            have hite : (if y ∈ ({y : α | f y ≠ g y} : Set _) then (μ y).toReal else 0) =
                (μ y).toReal := by simp [hne]
            rw [hite]
            have hcardR : (({f y, g y} : Finset β).card : ℝ) ≤ 2 := by exact_mod_cast hcard
            exact mul_le_mul_of_nonneg_right hcardR ENNReal.toReal_nonneg
          · simp [hne]
      _ = 2 * ∑ y : α, if y ∈ ({y : α | f y ≠ g y} : Set _) then (μ y).toReal else 0 :=
          (Finset.mul_sum ..).symm
  refine (div_le_iff₀ (by norm_num)).2 (hsum_le.trans ?_)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (le_of_eq (Finset.sum_congr rfl fun y _ => by
    by_cases h : y ∈ ({y : α | f y ≠ g y} : Set _) <;> simp [h])) (by norm_num)

/-- Coordinatewise DNF sparsification step for Theorem 3.2: approximates any `(s, d)`-DNF sampler
within statistical distance `1 / (4 n)` by a width-`d` DNF sampler of size `s' ∈ [1, n]`. -/
private theorem exists_sparsified_dnf_sampler {m n s d t : ℕ} (hn2 : 2 ≤ n) (hd1 : 1 ≤ d)
    (ht1 : 1 ≤ t) {f : BitString m → BitString n} (hrep : HasDNFRep s d f)
    (hcond : 2 * (d : ℝ) * (t : ℝ) * (40 * sunflowerConst * (t : ℝ) * Real.log (n : ℝ)) ^ d ≤
      (n : ℝ)) :
    ∃ (s' : ℕ) (ψ : Fin n → DNF (Fin m)),
      1 ≤ s' ∧ (s' : ℝ) ≤ (n : ℝ) ∧
      (∀ i : Fin n, (ψ i).length ≤ s') ∧
      (∀ i : Fin n, ∀ q ∈ ψ i, q.length ≤ d) ∧
      dist (sampledDist f) (sampledDist (fun y i => (ψ i).eval y)) ≤ 1 / (4 * (n : ℝ)) := by
  classical
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  have hd1R : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have ht1R : (1 : ℝ) ≤ t := by exact_mod_cast ht1
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have : Real.exp (1 / 2 : ℝ) < 2 := by
      have h := Real.exp_bound (x := (1 / 2 : ℝ)) (n := 3) (by norm_num) (by norm_num)
      rw [abs_le] at h
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
      norm_num at h; linarith
    rw [← Real.log_exp (1 / 2 : ℝ)]
    exact Real.log_lt_log (Real.exp_pos _) this
  have hlogn_gt : (1 / 2 : ℝ) < Real.log (n : ℝ) :=
    lt_of_lt_of_le hlog2 (Real.log_le_log (by norm_num) (by exact_mod_cast hn2))
  have hbase_ge4000 : (4000 : ℝ) ≤ 40 * sunflowerConst * (t : ℝ) * Real.log (n : ℝ) := by
    rw [sunflowerConst_eq]; nlinarith
  have hpow_ge4000 : (4000 : ℝ) ≤ (40 * sunflowerConst * (t : ℝ) * Real.log (n : ℝ)) ^ d := by
    calc (4000 : ℝ) = (4000 : ℝ) ^ 1 := by norm_num
      _ ≤ (4000 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hd1
      _ ≤ (40 * sunflowerConst * (t : ℝ) * Real.log (n : ℝ)) ^ d :=
          pow_le_pow_left₀ (by norm_num) hbase_ge4000 d
  have hn_ge8000 : (8000 : ℝ) ≤ (n : ℝ) := by
    have h2dt : (2 : ℝ) ≤ 2 * (d : ℝ) * (t : ℝ) := by
      have : (1 : ℝ) ≤ (d : ℝ) * (t : ℝ) := one_le_mul_of_one_le_of_one_le hd1R ht1R
      linarith
    calc (8000 : ℝ) = 2 * 4000 := by norm_num
      _ ≤ (2 * (d : ℝ) * (t : ℝ)) * (40 * sunflowerConst * (t : ℝ) * Real.log (n : ℝ)) ^ d :=
          mul_le_mul h2dt hpow_ge4000 (by norm_num) (by positivity)
      _ ≤ (n : ℝ) := hcond
  have h2d_le_pow :
      (2 : ℝ) ^ d * 2000 ≤ (40 * sunflowerConst * (t : ℝ) * Real.log (n : ℝ)) ^ d := by
    have h1 : (2 : ℝ) * 2000 ≤ 40 * sunflowerConst * (t : ℝ) * Real.log (n : ℝ) := by linarith
    have h2 : ((2 : ℝ) * 2000) ^ d ≤ (40 * sunflowerConst * (t : ℝ) * Real.log (n : ℝ)) ^ d :=
      pow_le_pow_left₀ (by norm_num) h1 d
    rw [mul_pow] at h2
    have h2000 : (2000 : ℝ) ≤ (2000 : ℝ) ^ d := by
      calc (2000 : ℝ) = (2000 : ℝ) ^ 1 := by norm_num
        _ ≤ (2000 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hd1
    have h2d_nn : (0 : ℝ) ≤ (2 : ℝ) ^ d := by positivity
    nlinarith
  let M : ℝ := (d : ℝ) * (40 * sunflowerConst * Real.log (n : ℝ)) ^ d
  have hM_ge1 : (1 : ℝ) ≤ M := by
    have h1 : (4000 : ℝ) ≤ 40 * sunflowerConst * Real.log (n : ℝ) := by
      rw [sunflowerConst_eq]; nlinarith
    have h2 : (1 : ℝ) ≤ (40 * sunflowerConst * Real.log (n : ℝ)) ^ d :=
      one_le_pow₀ (by linarith)
    dsimp [M]; nlinarith
  have hM_le : M ≤ (n : ℝ) / 2 := by
    have hbase : 40 * sunflowerConst * Real.log (n : ℝ) ≤
        40 * sunflowerConst * (t : ℝ) * Real.log (n : ℝ) := by
      have hB := sunflowerConst_pos
      nlinarith
    have hpow := pow_le_pow_left₀ (by have := sunflowerConst_pos; positivity) hbase d
    have h1 : 2 * M ≤
        2 * (d : ℝ) * (t : ℝ) * (40 * sunflowerConst * (t : ℝ) * Real.log (n : ℝ)) ^ d := by
      dsimp [M]
      have hpow_nn : (0 : ℝ) ≤ (40 * sunflowerConst * (t : ℝ) * Real.log (n : ℝ)) ^ d := by
        positivity
      have hle1 : (d : ℝ) * (40 * sunflowerConst * Real.log (n : ℝ)) ^ d ≤
          (d : ℝ) * (t : ℝ) * (40 * sunflowerConst * (t : ℝ) * Real.log (n : ℝ)) ^ d := by
        calc (d : ℝ) * (40 * sunflowerConst * Real.log (n : ℝ)) ^ d
            ≤ (d : ℝ) * (40 * sunflowerConst * (t : ℝ) * Real.log (n : ℝ)) ^ d :=
              mul_le_mul_of_nonneg_left hpow hd_pos.le
          _ ≤ ((d : ℝ) * (t : ℝ)) * (40 * sunflowerConst * (t : ℝ) * Real.log (n : ℝ)) ^ d :=
              mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hd_pos.le ht1R) hpow_nn
      linarith
    linarith
  let δ₀ : ℝ := 1 / (8 * (2 : ℝ) ^ d * M * (n : ℝ) ^ 2)
  have hδ₀_pos : 0 < δ₀ := by positivity
  have hδ₀_lt : δ₀ < 1 / 4 := by
    dsimp [δ₀]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have h2d : (2 : ℝ) ≤ (2 : ℝ) ^ d := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
        _ ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hd1
    have h1 : (1 : ℝ) ≤ M * (n : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ (by linarith)
      exact one_le_mul_of_one_le_of_one_le hM_ge1 this
    have h2 : 8 * (2 : ℝ) ^ d ≤ 8 * (2 : ℝ) ^ d * (M * (n : ℝ) ^ 2) :=
      le_mul_of_one_le_right (by positivity) h1
    linarith
  have hM_cond : (d : ℝ) * (8 * sunflowerConst * Real.log ((d : ℝ) / δ₀)) ^ d ≤ M := by
    dsimp [M]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ d) hd_pos.le
    · have hde2 : (2 : ℝ) ≤ (d : ℝ) / δ₀ := by
        rw [le_div_iff₀ hδ₀_pos]; linarith
      have hlog : 0 ≤ Real.log ((d : ℝ) / δ₀) := Real.log_nonneg (by linarith)
      have hB := sunflowerConst_pos
      positivity
    · have hde_le : (d : ℝ) / δ₀ ≤ (n : ℝ) ^ 5 := by
        have heq : (d : ℝ) / δ₀ = 8 * (d : ℝ) * (2 : ℝ) ^ d * M * (n : ℝ) ^ 2 := by
          dsimp [δ₀]
          have hpos : (0 : ℝ) < 8 * (2 : ℝ) ^ d * M * (n : ℝ) ^ 2 := by positivity
          field_simp [hpos.ne']
        rw [heq]
        have hd2d : 2 * (d : ℝ) * (2 : ℝ) ^ d ≤ (n : ℝ) / 2000 := by
          have h1 : 2 * (d : ℝ) * ((2 : ℝ) ^ d * 2000) ≤
              2 * (d : ℝ) * (t : ℝ) * (40 * sunflowerConst * (t : ℝ) * Real.log (n : ℝ)) ^ d := by
            have h2 := mul_le_mul_of_nonneg_left h2d_le_pow (by positivity : 0 ≤ 2 * (d : ℝ))
            have hpow_nn :
                (0 : ℝ) ≤ (40 * sunflowerConst * (t : ℝ) * Real.log (n : ℝ)) ^ d := by positivity
            have h3 : (2 * (d : ℝ)) * (40 * sunflowerConst * (t : ℝ) * Real.log (n : ℝ)) ^ d ≤
                (2 * (d : ℝ) * (t : ℝ)) * (40 * sunflowerConst * (t : ℝ) * Real.log (n : ℝ)) ^ d :=
              mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) ht1R) hpow_nn
            linarith
          linarith
        have h1 : 8 * (d : ℝ) * (2 : ℝ) ^ d * M * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 4 := by
          have h2 : 8 * (d : ℝ) * (2 : ℝ) ^ d = 4 * (2 * (d : ℝ) * (2 : ℝ) ^ d) := by ring
          rw [h2]
          have h3 : 4 * (2 * (d : ℝ) * (2 : ℝ) ^ d) * M ≤ (n : ℝ) ^ 2 := by nlinarith
          nlinarith [sq_nonneg (n : ℝ)]
        have h4 : (n : ℝ) ^ 4 ≤ (n : ℝ) ^ 5 := by
          have : (1 : ℝ) ≤ (n : ℝ) := by linarith
          calc (n : ℝ) ^ 4 = (n : ℝ) ^ 4 * 1 := by ring
            _ ≤ (n : ℝ) ^ 4 * (n : ℝ) := mul_le_mul_of_nonneg_left this (by positivity)
            _ = (n : ℝ) ^ 5 := by ring
        linarith
      have hlog : Real.log ((d : ℝ) / δ₀) ≤ 5 * Real.log (n : ℝ) := by
        calc Real.log ((d : ℝ) / δ₀) ≤ Real.log ((n : ℝ) ^ 5) :=
              Real.log_le_log (by positivity) hde_le
          _ = 5 * Real.log (n : ℝ) := by rw [Real.log_pow]; ring
      have hB := sunflowerConst_pos
      nlinarith
  have herr_cond : 2 * (2 : ℝ) ^ d * M * δ₀ ≤ 1 / (4 * (n : ℝ) ^ 2) := by
    dsimp [δ₀]
    have hpos : (0 : ℝ) < 8 * (2 : ℝ) ^ d * M * (n : ℝ) ^ 2 := by positivity
    rw [mul_one_div, div_le_div_iff₀ hpos (by positivity)]
    linarith
  have hsp_exists : ∀ i : Fin n, ∃ ψ : DNF (Fin m),
      (ψ.length : ℝ) ≤ M + 1 ∧
      (∀ q ∈ ψ, q.length ≤ d) ∧
      ((uniformOfFintype (BitString m)).toOuterMeasure
        {y | f y i ≠ ψ.eval y}).toReal ≤ 1 / (4 * (n : ℝ) ^ 2) := by
    intro i
    obtain ⟨φ, -, hφw, hφeval⟩ := hasDNFRep_iff.1 hrep i
    obtain ⟨ψ, -, hψlen, hψw, -, hψerr⟩ :=
      dnf_sparsification hd1 φ hφw hδ₀_pos hδ₀_lt M hM_cond herr_cond
    refine ⟨ψ, hψlen, hψw, ?_⟩
    have heq : {y : BitString m | f y i ≠ ψ.eval y} =
        {y : BitString m | φ.eval y ≠ ψ.eval y} := by
      ext y; simp [hφeval y]
    rwa [heq]
  let ψ (i : Fin n) : DNF (Fin m) := (hsp_exists i).choose
  let g : BitString m → BitString n := fun y i => (ψ i).eval y
  let s' : ℕ := Nat.floor M + 1
  refine ⟨s', ψ, Nat.succ_le_succ (Nat.zero_le _), ?_, ?_,
    fun i q hq => (hsp_exists i).choose_spec.2.1 q hq, ?_⟩
  · have hfl : (Nat.floor M : ℝ) ≤ M := Nat.floor_le (by linarith)
    dsimp [s']; push_cast; linarith
  · intro i
    have h1 : ((ψ i).length : ℝ) ≤ M + 1 := (hsp_exists i).choose_spec.1
    have h2 : ((ψ i).length : ℝ) < (Nat.floor M : ℝ) + 2 :=
      lt_of_le_of_lt h1 (by linarith [Nat.lt_floor_add_one M])
    have h3 : (ψ i).length < Nat.floor M + 2 := by exact_mod_cast h2
    omega
  · have hdiff : ((uniformOfFintype (BitString m)).toOuterMeasure {y | f y ≠ g y}).toReal ≤
        1 / (4 * (n : ℝ)) := by
      have hcov : {y : BitString m | f y ≠ g y} ⊆
          ⋃ i ∈ (Finset.univ : Finset (Fin n)), {y : BitString m | f y i ≠ (ψ i).eval y} := by
        intro y hy
        have hex : ∃ i : Fin n, f y i ≠ g y i := by
          by_contra hno
          push Not at hno
          exact hy (funext hno)
        obtain ⟨i, hi⟩ := hex
        exact Set.mem_biUnion (Finset.mem_univ i) hi
      calc ((uniformOfFintype (BitString m)).toOuterMeasure {y | f y ≠ g y}).toReal
          ≤ ((uniformOfFintype (BitString m)).toOuterMeasure
              (⋃ i ∈ (Finset.univ : Finset (Fin n)), {y | f y i ≠ (ψ i).eval y})).toReal :=
            ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
              ((uniformOfFintype _).toOuterMeasure.mono hcov)
        _ ≤ ∑ i : Fin n, ((uniformOfFintype (BitString m)).toOuterMeasure
              {y | f y i ≠ (ψ i).eval y}).toReal :=
            toOuterMeasure_toReal_biUnion_finset_le _ _ _
        _ ≤ ∑ _i : Fin n, (1 / (4 * (n : ℝ) ^ 2)) :=
            Finset.sum_le_sum fun i _ => (hsp_exists i).choose_spec.2.2
        _ = (n : ℝ) * (1 / (4 * (n : ℝ) ^ 2)) := by simp
        _ = 1 / (4 * (n : ℝ)) := by field_simp [hn_pos.ne']
    rw [sampledDist_eq_map, sampledDist_eq_map]
    exact (dist_map_le_toOuterMeasure_ne (uniformOfFintype (BitString m)) f g).trans hdiff

/-- **Theorem 3.2 (`thm:general-sunflowers`, `random.tex:739`)**: Suppose every bit of `f(Y)` is
computed by a DNF of size at most `s` and width at most `d` (`d ≥ 1`), and `F` is a distribution
on `{0, 1}^n` (`n ≥ 2`) such that for some `t ∈ [1, n]` and `α ∈ ℝ`:
1. every set `T ⊆ [n]` with `|T| ≥ n / 2` satisfies `Pr[F_T = 0^T] ≤ α`, and
2. `Pr[weight(F) > t] ≤ α`.
If `2 * d * t * (40 * B * t * log n)^d ≤ n`, then `Δ(f(Y), F) ≥ 1 - 2 * α - 1 / (2 * n)`.
No restriction on the DNF size `s` is needed (large DNFs are first sparsified via
`dnf_sparsification`). -/
theorem dnf_sampling_general_lower_bound {m n s d t : ℕ} (hn2 : 2 ≤ n) (hd1 : 1 ≤ d)
    (ht1 : 1 ≤ t) (_htn : t ≤ n) {f : BitString m → BitString n} (hrep : HasDNFRep s d f)
    (α : ℝ) (F : PMF (BitString n))
    (hF_zero : ∀ T : Finset (Fin n), (n : ℝ) / 2 ≤ (T.card : ℝ) →
      (F.toOuterMeasure {y | ∀ i ∈ T, y i = false}).toReal ≤ α)
    (hF_wt : (F.toOuterMeasure {y | t < weight y}).toReal ≤ α)
    (hcond : 2 * (d : ℝ) * (t : ℝ) * (40 * sunflowerConst * (t : ℝ) * Real.log (n : ℝ)) ^ d ≤
      (n : ℝ)) :
    1 - 2 * α - 1 / (2 * (n : ℝ)) ≤ dist (sampledDist f) F := by
  classical
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.2 (by omega)
  have hd1R : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have ht1R : (1 : ℝ) ≤ t := by exact_mod_cast ht1
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have : Real.exp (1 / 2 : ℝ) < 2 := by
      have h := Real.exp_bound (x := (1 / 2 : ℝ)) (n := 3) (by norm_num) (by norm_num)
      rw [abs_le] at h
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
      norm_num at h; linarith
    rw [← Real.log_exp (1 / 2 : ℝ)]
    exact Real.log_lt_log (Real.exp_pos _) this
  have hlogn_gt : (1 / 2 : ℝ) < Real.log (n : ℝ) :=
    lt_of_lt_of_le hlog2 (Real.log_le_log (by norm_num) (by exact_mod_cast hn2))
  have hbase_ge4000 : (4000 : ℝ) ≤ 40 * sunflowerConst * (t : ℝ) * Real.log (n : ℝ) := by
    rw [sunflowerConst_eq]; nlinarith
  have hpow_ge4000 : (4000 : ℝ) ≤ (40 * sunflowerConst * (t : ℝ) * Real.log (n : ℝ)) ^ d := by
    calc (4000 : ℝ) = (4000 : ℝ) ^ 1 := by norm_num
      _ ≤ (4000 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hd1
      _ ≤ (40 * sunflowerConst * (t : ℝ) * Real.log (n : ℝ)) ^ d :=
          pow_le_pow_left₀ (by norm_num) hbase_ge4000 d
  have hn_ge8000 : (8000 : ℝ) ≤ (n : ℝ) := by
    have h2dt : (2 : ℝ) ≤ 2 * (d : ℝ) * (t : ℝ) := by
      have : (1 : ℝ) ≤ (d : ℝ) * (t : ℝ) := one_le_mul_of_one_le_of_one_le hd1R ht1R
      linarith
    calc (8000 : ℝ) = 2 * 4000 := by norm_num
      _ ≤ (2 * (d : ℝ) * (t : ℝ)) * (40 * sunflowerConst * (t : ℝ) * Real.log (n : ℝ)) ^ d :=
          mul_le_mul h2dt hpow_ge4000 (by norm_num) (by positivity)
      _ ≤ (n : ℝ) := hcond
  -- Step 1: Sparsify each coordinate's DNF via `exists_sparsified_dnf_sampler`.
  obtain ⟨s', ψ, hs'_ge1, hs'_le_n, hψ_len, hψ_width, hdist_fg⟩ :=
    exists_sparsified_dnf_sampler hn2 hd1 ht1 hrep hcond
  let g : BitString m → BitString n := fun y i => (ψ i).eval y
  -- Step 2: Prove `1 - 2 * α - 1 / (4 * n) ≤ dist (sampledDist g) F`, then apply triangle ineq.
  suffices hdist_g : 1 - 2 * α - 1 / (4 * (n : ℝ)) ≤ dist (sampledDist g) F by
    have htri := dist_triangle (sampledDist g) (sampledDist f) F
    rw [dist_comm (sampledDist g) (sampledDist f)] at htri
    have h42 : 1 / (4 * (n : ℝ)) + 1 / (4 * (n : ℝ)) = 1 / (2 * (n : ℝ)) := by ring
    linarith
  let G : Finset (Fin n) := Finset.univ.filter fun i =>
    1 / (4 * (n : ℝ) ^ 2) ≤
      ((uniformOfFintype (BitString m)).toOuterMeasure
        {y | g y i = true ∧ weight (g y) ≤ t}).toReal
  -- Case 1: `|G| ≤ n / 2` gives the desired TV distance lower bound immediately.
  by_cases hGsmall : (G.card : ℝ) ≤ (n : ℝ) / 2
  · have hGc_ge : (n : ℝ) / 2 ≤ (Gᶜ.card : ℝ) := by
      have hle : G.card ≤ n := (Finset.card_le_univ G).trans_eq (Fintype.card_fin n)
      rw [Finset.card_compl, Fintype.card_fin, Nat.cast_sub hle]
      linarith
    let E : Set (BitString n) := {z | (∃ i ∈ Gᶜ, z i = true) ∧ weight z ≤ t}
    have htv := abs_toOuterMeasure_toReal_sub_le_dist (sampledDist g) F E
    have hF_E : 1 - 2 * α ≤ (F.toOuterMeasure E).toReal := by
      have hcov : Eᶜ ⊆
          {z : BitString n | ∀ i ∈ Gᶜ, z i = false} ∪ {z : BitString n | t < weight z} := by
        intro z hz
        by_cases hwt : t < weight z
        · exact Or.inr hwt
        · refine Or.inl fun i hi => ?_
          by_contra hne
          have htrue : z i = true := Bool.eq_true_of_not_eq_false hne
          exact hz ⟨⟨i, hi, htrue⟩, by omega⟩
      have hmiss : (F.toOuterMeasure Eᶜ).toReal ≤ 2 * α := by
        calc (F.toOuterMeasure Eᶜ).toReal
            ≤ (F.toOuterMeasure ({z | ∀ i ∈ Gᶜ, z i = false} ∪ {z | t < weight z})).toReal :=
              ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) (F.toOuterMeasure.mono hcov)
          _ ≤ (F.toOuterMeasure {z | ∀ i ∈ Gᶜ, z i = false}).toReal +
              (F.toOuterMeasure {z | t < weight z}).toReal :=
              ENNReal.toReal_le_add (MeasureTheory.measure_union_le _ _)
                (toOuterMeasure_ne_top _ _) (toOuterMeasure_ne_top _ _)
          _ ≤ α + α := add_le_add (hF_zero Gᶜ hGc_ge) hF_wt
          _ = 2 * α := by ring
      have hcomp := toOuterMeasure_toReal_add_compl F E
      linarith
    have hg_E : ((sampledDist g).toOuterMeasure E).toReal ≤ 1 / (4 * (n : ℝ)) := by
      rw [sampledDist_eq_map, PMF.toOuterMeasure_map_apply]
      have hcov : g ⁻¹' E ⊆
          ⋃ i ∈ Gᶜ, {y : BitString m | g y i = true ∧ weight (g y) ≤ t} := by
        rintro y ⟨⟨i, hi, hgi⟩, hwt⟩
        exact Set.mem_biUnion hi ⟨hgi, hwt⟩
      calc ((uniformOfFintype (BitString m)).toOuterMeasure (g ⁻¹' E)).toReal
          ≤ ((uniformOfFintype (BitString m)).toOuterMeasure
              (⋃ i ∈ Gᶜ, {y | g y i = true ∧ weight (g y) ≤ t})).toReal :=
            ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
              ((uniformOfFintype _).toOuterMeasure.mono hcov)
        _ ≤ ∑ i ∈ Gᶜ, ((uniformOfFintype (BitString m)).toOuterMeasure
              {y | g y i = true ∧ weight (g y) ≤ t}).toReal :=
            toOuterMeasure_toReal_biUnion_finset_le _ _ _
        _ ≤ ∑ _i ∈ Gᶜ, (1 / (4 * (n : ℝ) ^ 2)) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hnot : i ∉ G := Finset.mem_compl.1 hi
            have hlt : ((uniformOfFintype (BitString m)).toOuterMeasure
                {y | g y i = true ∧ weight (g y) ≤ t}).toReal < 1 / (4 * (n : ℝ) ^ 2) := by
              simpa [G] using hnot
            exact hlt.le
        _ = (Gᶜ.card : ℝ) * (1 / (4 * (n : ℝ) ^ 2)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (n : ℝ) * (1 / (4 * (n : ℝ) ^ 2)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast (Finset.card_le_univ Gᶜ).trans_eq (Fintype.card_fin n)
        _ = 1 / (4 * (n : ℝ)) := by field_simp [hn_pos.ne']
    have habs : (F.toOuterMeasure E).toReal - ((sampledDist g).toOuterMeasure E).toReal ≤
        |((sampledDist g).toOuterMeasure E).toReal - (F.toOuterMeasure E).toReal| := by
      rw [abs_sub_comm]; exact le_abs_self _
    linarith
  -- Case 2: `|G| > n / 2` leads to a contradiction via Corollary 2.4 + Lemmas 2.5, 2.6 + FKG.
  exfalso
  push Not at hGsmall
  have hterm_exists : ∀ i ∈ G, ∃ q : Term (Fin m),
      q.length ≤ d ∧
      (∀ y : BitString m, q.eval y = true → g y i = true) ∧
      1 / (4 * (n : ℝ) ^ 2) ≤ (s' : ℝ) *
        ((uniformOfFintype (BitString m)).toOuterMeasure
          {y | weight (g y) ≤ t ∧ q.eval y = true}).toReal := by
    intro i hi
    have hgood : 1 / (4 * (n : ℝ) ^ 2) ≤
        ((uniformOfFintype (BitString m)).toOuterMeasure
          {y | g y i = true ∧ weight (g y) ≤ t}).toReal := (Finset.mem_filter.1 hi).2
    have hcov : {y : BitString m | g y i = true ∧ weight (g y) ≤ t} ⊆
        ⋃ q ∈ (ψ i).toFinset, {y : BitString m | weight (g y) ≤ t ∧ q.eval y = true} := by
      rintro y ⟨hgi, hwt⟩
      obtain ⟨q, hqψ, hqy⟩ := (DNF.eval_eq_true_iff y (ψ i)).1 hgi
      exact Set.mem_biUnion (List.mem_toFinset.2 hqψ) ⟨hwt, hqy⟩
    have hne : (ψ i).toFinset.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have h0 : ((uniformOfFintype (BitString m)).toOuterMeasure
          {y : BitString m | g y i = true ∧ weight (g y) ≤ t}).toReal = 0 := by
        have hsub : {y : BitString m | g y i = true ∧ weight (g y) ≤ t} ⊆ ∅ := by
          simpa [hemp] using hcov
        simp [Set.eq_empty_of_subset_empty hsub]
      rw [h0] at hgood
      have : (0 : ℝ) < 1 / (4 * (n : ℝ) ^ 2) := by positivity
      linarith
    obtain ⟨q₀, hq₀mem, hq₀max⟩ := (ψ i).toFinset.exists_max_image
      (fun q => ((uniformOfFintype (BitString m)).toOuterMeasure
        {y : BitString m | weight (g y) ≤ t ∧ q.eval y = true}).toReal) hne
    have hq₀ψ : q₀ ∈ ψ i := List.mem_toFinset.1 hq₀mem
    refine ⟨q₀, hψ_width i q₀ hq₀ψ,
      fun y hy => (DNF.eval_eq_true_iff y (ψ i)).2 ⟨q₀, hq₀ψ, hy⟩, ?_⟩
    have hsum : ((uniformOfFintype (BitString m)).toOuterMeasure
          {y | g y i = true ∧ weight (g y) ≤ t}).toReal ≤
        (s' : ℝ) * ((uniformOfFintype (BitString m)).toOuterMeasure
          {y | weight (g y) ≤ t ∧ q₀.eval y = true}).toReal := by
      calc _ ≤ ((uniformOfFintype (BitString m)).toOuterMeasure
                (⋃ q ∈ (ψ i).toFinset, {y | weight (g y) ≤ t ∧ q.eval y = true})).toReal :=
              ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
                ((uniformOfFintype _).toOuterMeasure.mono hcov)
        _ ≤ ∑ q ∈ (ψ i).toFinset, ((uniformOfFintype (BitString m)).toOuterMeasure
                {y | weight (g y) ≤ t ∧ q.eval y = true}).toReal :=
              toOuterMeasure_toReal_biUnion_finset_le _ _ _
        _ ≤ ∑ _q ∈ (ψ i).toFinset, ((uniformOfFintype (BitString m)).toOuterMeasure
                {y | weight (g y) ≤ t ∧ q₀.eval y = true}).toReal :=
              Finset.sum_le_sum hq₀max
        _ = ((ψ i).toFinset.card : ℝ) * ((uniformOfFintype (BitString m)).toOuterMeasure
                {y | weight (g y) ≤ t ∧ q₀.eval y = true}).toReal := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (s' : ℝ) * ((uniformOfFintype (BitString m)).toOuterMeasure
                {y | weight (g y) ≤ t ∧ q₀.eval y = true}).toReal := by
              refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
              exact_mod_cast (List.toFinset_card_le (ψ i)).trans (hψ_len i)
    linarith
  let tmax (i : Fin n) : Term (Fin m) :=
    if hi : i ∈ G then (hterm_exists i hi).choose else []
  have htmax_spec : ∀ i ∈ G,
      (tmax i).length ≤ d ∧
      (∀ y : BitString m, (tmax i).eval y = true → g y i = true) ∧
      1 / (4 * (n : ℝ) ^ 2) ≤ (s' : ℝ) *
        ((uniformOfFintype (BitString m)).toOuterMeasure
          {y | weight (g y) ≤ t ∧ (tmax i).eval y = true}).toReal := by
    intro i hi
    simp only [tmax, dite_eq_left hi]
    exact (hterm_exists i hi).choose_spec
  have htmax_sat : ∀ i ∈ G, ∃ y : BitString m, (tmax i).eval y = true := by
    intro i hi
    by_contra hno
    push Not at hno
    have hemp : {y : BitString m | weight (g y) ≤ t ∧ (tmax i).eval y = true} = ∅ := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _; exact hno y
    have hbd := (htmax_spec i hi).2.2
    have hzero : ((uniformOfFintype (BitString m)).toOuterMeasure ∅).toReal = 0 := by simp
    rw [hemp, hzero, mul_zero] at hbd
    have : (0 : ℝ) < 1 / (4 * (n : ℝ) ^ 2) := by positivity
    linarith
  obtain ⟨ρ, hρ_card⟩ :=
    exists_assignment_satisfying_many_terms G tmax (fun i hi => (htmax_spec i hi).1) htmax_sat
  let T : Finset (Fin n) := G.filter fun i => (tmax i).eval ρ = true
  let N (i : Fin n) : Finset (Fin m) := (tmax i).toFinset.image Prod.fst
  -- Every fiber `{i ∈ T | N i = A}` has cardinality at most `t`.
  have hfiber_le : ∀ A : Finset (Fin m), (T.filter fun i => N i = A).card ≤ t := by
    intro A
    by_contra hgt
    push Not at hgt
    have hne : (T.filter fun i => N i = A).Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨i₁, hi₁⟩ := hne
    have hi₁T : i₁ ∈ T := (Finset.mem_filter.1 hi₁).1
    have hi₁A : N i₁ = A := (Finset.mem_filter.1 hi₁).2
    have hi₁G : i₁ ∈ G := (Finset.mem_filter.1 hi₁T).1
    have hi₁ρ : (tmax i₁).eval ρ = true := (Finset.mem_filter.1 hi₁T).2
    have hemp : {y : BitString m | weight (g y) ≤ t ∧ (tmax i₁).eval y = true} = ∅ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hwt hti₁
      have hsub : A ⊆ Finset.univ.filter fun u : Fin m => y u = ρ u :=
        hi₁A ▸ (term_eval_eq_true_iff_vars_subset_agree hi₁ρ y).1 hti₁
      have hall1 : T.filter (fun i => N i = A) ⊆
          Finset.univ.filter (fun i : Fin n => g y i = true) := by
        intro j hj
        have hjT : j ∈ T := (Finset.mem_filter.1 hj).1
        have hjA : N j = A := (Finset.mem_filter.1 hj).2
        have hjG : j ∈ G := (Finset.mem_filter.1 hjT).1
        have hjρ : (tmax j).eval ρ = true := (Finset.mem_filter.1 hjT).2
        have hsub' : (tmax j).toFinset.image Prod.fst ⊆
            Finset.univ.filter fun u : Fin m => y u = ρ u := by
          change N j ⊆ _; rw [hjA]; exact hsub
        have htj : (tmax j).eval y = true :=
          (term_eval_eq_true_iff_vars_subset_agree hjρ y).2 hsub'
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (htmax_spec j hjG).2.1 y htj⟩
      have hge : (T.filter fun i => N i = A).card ≤ weight (g y) := Finset.card_le_card hall1
      omega
    have hbd := (htmax_spec i₁ hi₁G).2.2
    have hzero : ((uniformOfFintype (BitString m)).toOuterMeasure ∅).toReal = 0 := by simp
    rw [hemp, hzero, mul_zero] at hbd
    have : (0 : ℝ) < 1 / (4 * (n : ℝ) ^ 2) := by positivity
    linarith
  let 𝒩 : Finset (Finset (Fin m)) := (T.image N).erase ∅
  have h𝒩_card : (n : ℝ) / (2 * (2 : ℝ) ^ d * (t : ℝ)) - 1 ≤ (𝒩.card : ℝ) := by
    have hT_le : T.card ≤ (T.image N).card * t := by
      calc T.card = (T.filter fun i => N i ∈ T.image N).card := by
            rw [Finset.filter_true_of_mem fun i hi => Finset.mem_image_of_mem N hi]
        _ = ∑ A ∈ T.image N, (T.filter fun i => N i = A).card :=
            (Finset.sum_card_fiberwise_eq_card_filter (s := T) (t := T.image N) (g := N)).symm
        _ ≤ ∑ _A ∈ T.image N, t := Finset.sum_le_sum fun A _ => hfiber_le A
        _ = (T.image N).card * t := by simp
    have hT_ge : (n : ℝ) / (2 * (2 : ℝ) ^ d) ≤ (T.card : ℝ) := by
      calc (n : ℝ) / (2 * (2 : ℝ) ^ d)
          = ((n : ℝ) / 2) / (2 : ℝ) ^ d := by ring
        _ ≤ (G.card : ℝ) / (2 : ℝ) ^ d := div_le_div_of_nonneg_right hGsmall.le (by positivity)
        _ ≤ (T.card : ℝ) := hρ_card
    have hT_leR : (T.card : ℝ) ≤ ((T.image N).card : ℝ) * (t : ℝ) := by exact_mod_cast hT_le
    have himg_ge : (n : ℝ) / (2 * (2 : ℝ) ^ d * (t : ℝ)) ≤ ((T.image N).card : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (2 : ℝ) ^ d)).1 hT_ge
      calc (n : ℝ) ≤ (T.card : ℝ) * (2 * (2 : ℝ) ^ d) := h1
        _ ≤ (((T.image N).card : ℝ) * (t : ℝ)) * (2 * (2 : ℝ) ^ d) :=
            mul_le_mul_of_nonneg_right hT_leR (by positivity)
        _ = ((T.image N).card : ℝ) * (2 * (2 : ℝ) ^ d * (t : ℝ)) := by ring
    have herase : (T.image N).card ≤ 𝒩.card + 1 := by
      by_cases hmem : (∅ : Finset (Fin m)) ∈ T.image N
      · have := Finset.card_erase_add_one hmem
        dsimp [𝒩]; omega
      · simp [𝒩, Finset.erase_eq_of_notMem hmem]
    have heraseR : ((T.image N).card : ℝ) ≤ (𝒩.card : ℝ) + 1 := by exact_mod_cast herase
    linarith only [himg_ge, heraseR]
  -- Choose `ε = 1 / (16 * s' * t * n^2)` and apply Corollary 2.4 to `𝒩` with `p = 1 / (4 t)`.
  let ε : ℝ := 1 / (16 * (s' : ℝ) * (t : ℝ) * (n : ℝ) ^ 2)
  have hs'_pos : (0 : ℝ) < s' := Nat.cast_pos.2 hs'_ge1
  have hε0 : 0 < ε := by positivity
  have hε_lt4 : ε < 1 / 4 := by
    dsimp [ε]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have hs1R : (1 : ℝ) ≤ s' := by exact_mod_cast hs'_ge1
    have hprod : (1 : ℝ) ≤ (s' : ℝ) * (t : ℝ) * (n : ℝ) ^ 2 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hs1R ht1R)
        (one_le_pow₀ (by linarith only [hn_ge8000]))
    linarith only [hprod]
  let p_t : I := ⟨1 / (4 * (t : ℝ)), by positivity, by
    rw [div_le_one (by positivity)]; linarith only [ht1R]⟩
  have h𝒩_big : (d : ℝ) * (sunflowerConst * Real.log ((d : ℝ) / ε) / (p_t : ℝ)) ^ d ≤
      (𝒩.card : ℝ) := by
    have hde_le : (d : ℝ) / ε ≤ (n : ℝ) ^ 4 := by
      have heq : (d : ℝ) / ε = 16 * (d : ℝ) * (s' : ℝ) * (t : ℝ) * (n : ℝ) ^ 2 := by
        dsimp [ε]; field_simp [hs'_pos.ne', ht_pos.ne', hn_pos.ne']
      rw [heq]
      have hdt : 2 * (d : ℝ) * (t : ℝ) * 4000 ≤ (n : ℝ) :=
        (mul_le_mul_of_nonneg_left hpow_ge4000 (by positivity)).trans hcond
      have hdt_nn : (0 : ℝ) ≤ (d : ℝ) * (t : ℝ) := by positivity
      have h16dt : 16 * (d : ℝ) * (t : ℝ) ≤ (n : ℝ) := by linarith only [hdt, hdt_nn]
      calc 16 * (d : ℝ) * (s' : ℝ) * (t : ℝ) * (n : ℝ) ^ 2
          = (16 * (d : ℝ) * (t : ℝ)) * (s' : ℝ) * (n : ℝ) ^ 2 := by ring
        _ ≤ (n : ℝ) * (n : ℝ) * (n : ℝ) ^ 2 := by gcongr
        _ = (n : ℝ) ^ 4 := by ring
    have hlog_de : Real.log ((d : ℝ) / ε) ≤ 4 * Real.log (n : ℝ) := by
      calc Real.log ((d : ℝ) / ε) ≤ Real.log ((n : ℝ) ^ 4) :=
            Real.log_le_log (by positivity) hde_le
        _ = 4 * Real.log (n : ℝ) := by rw [Real.log_pow]; ring
    have hpt_val : (p_t : ℝ) = 1 / (4 * (t : ℝ)) := rfl
    rw [hpt_val]
    have hlhs_le :
        (d : ℝ) * (sunflowerConst * Real.log ((d : ℝ) / ε) / (1 / (4 * (t : ℝ)))) ^ d ≤
        (d : ℝ) * (16 * sunflowerConst * (t : ℝ) * Real.log (n : ℝ)) ^ d := by
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ d) hd_pos.le
      · have hde2 : (2 : ℝ) ≤ (d : ℝ) / ε := by
          rw [le_div_iff₀ hε0]; linarith only [hd1R, hε_lt4]
        have hlog : 0 ≤ Real.log ((d : ℝ) / ε) := Real.log_nonneg (by linarith only [hde2])
        have hB := sunflowerConst_pos
        positivity
      · have h1 : sunflowerConst * Real.log ((d : ℝ) / ε) / (1 / (4 * (t : ℝ))) =
            4 * sunflowerConst * (t : ℝ) * Real.log ((d : ℝ) / ε) := by
          field_simp [ht_pos.ne']
        rw [h1]
        have hB := sunflowerConst_pos
        calc 4 * sunflowerConst * (t : ℝ) * Real.log ((d : ℝ) / ε)
            ≤ 4 * sunflowerConst * (t : ℝ) * (4 * Real.log (n : ℝ)) :=
              mul_le_mul_of_nonneg_left hlog_de (by positivity)
          _ = 16 * sunflowerConst * (t : ℝ) * Real.log (n : ℝ) := by ring
    have hrhs_ge : (d : ℝ) * (20 * sunflowerConst * (t : ℝ) * Real.log (n : ℝ)) ^ d ≤
        (n : ℝ) / (2 * (2 : ℝ) ^ d * (t : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      calc (d : ℝ) * (20 * sunflowerConst * (t : ℝ) * Real.log (n : ℝ)) ^ d *
              (2 * (2 : ℝ) ^ d * (t : ℝ))
          = 2 * (d : ℝ) * (t : ℝ) *
              ((2 : ℝ) ^ d * (20 * sunflowerConst * (t : ℝ) * Real.log (n : ℝ)) ^ d) := by ring
        _ = 2 * (d : ℝ) * (t : ℝ) *
              ((2 : ℝ) * (20 * sunflowerConst * (t : ℝ) * Real.log (n : ℝ))) ^ d := by
            rw [← mul_pow]
        _ = 2 * (d : ℝ) * (t : ℝ) * (40 * sunflowerConst * (t : ℝ) * Real.log (n : ℝ)) ^ d := by
            congr 2; ring
        _ ≤ (n : ℝ) := hcond
    -- Gap `(20 * B * t * log n)^d - (16 * B * t * log n)^d ≥ 1`.
    have hgap : (d : ℝ) * (16 * sunflowerConst * (t : ℝ) * Real.log (n : ℝ)) ^ d + 1 ≤
        (d : ℝ) * (20 * sunflowerConst * (t : ℝ) * Real.log (n : ℝ)) ^ d := by
      let A := sunflowerConst * (t : ℝ) * Real.log (n : ℝ)
      have hA : (100 : ℝ) ≤ A := by
        dsimp [A]; rw [sunflowerConst_eq]
        calc (100 : ℝ) = 200 * 1 * (1 / 2) := by norm_num
          _ ≤ 200 * (t : ℝ) * Real.log (n : ℝ) :=
              mul_le_mul (by linarith only [ht1R]) hlogn_gt.le (by norm_num) (by positivity)
      have hpow_ratio : (16 * A) ^ d + 4 * A ≤ (20 * A) ^ d := by
        have hmul : (20 * A) ^ d - (16 * A) ^ d =
            ((20 : ℝ) ^ d - (16 : ℝ) ^ d) * A ^ d := by
          rw [mul_pow, mul_pow]; ring
        have hdiff : (4 : ℝ) ≤ (20 : ℝ) ^ d - (16 : ℝ) ^ d := by
          have h1 : (16 : ℝ) ^ d + 4 * (16 : ℝ) ^ (d - 1) ≤ (20 : ℝ) ^ d := by
            cases d with
            | zero => omega
            | succ k =>
              have hge : (16 : ℝ) ^ k ≤ (20 : ℝ) ^ k :=
                pow_le_pow_left₀ (by norm_num) (by norm_num) k
              simp only [Nat.add_sub_cancel, pow_succ']
              linarith only [hge]
          have h16 : (1 : ℝ) ≤ (16 : ℝ) ^ (d - 1) := one_le_pow₀ (by norm_num)
          linarith only [h1, h16]
        have hAd : A ≤ A ^ d := by
          calc A = A ^ 1 := (pow_one A).symm
            _ ≤ A ^ d := pow_le_pow_right₀ (by linarith only [hA]) hd1
        have hmul4 : 4 * A ≤ ((20 : ℝ) ^ d - (16 : ℝ) ^ d) * A ^ d :=
          mul_le_mul hdiff hAd (by linarith only [hA]) (by linarith only [hdiff])
        linarith only [hmul, hmul4]
      have h16A : 16 * sunflowerConst * (t : ℝ) * Real.log (n : ℝ) = 16 * A := by dsimp [A]; ring
      have h20A : 20 * sunflowerConst * (t : ℝ) * Real.log (n : ℝ) = 20 * A := by dsimp [A]; ring
      rw [h16A, h20A]
      have hmul_d : (d : ℝ) * ((16 * A) ^ d + 4 * A) ≤ (d : ℝ) * (20 * A) ^ d :=
        mul_le_mul_of_nonneg_left hpow_ratio hd_pos.le
      have h4dA : (1 : ℝ) ≤ (d : ℝ) * (4 * A) := by
        have h4A : (1 : ℝ) ≤ 4 * A := by linarith only [hA]
        exact one_le_mul_of_one_le_of_one_le hd1R h4A
      linarith only [hmul_d, h4dA]
    linarith only [hlhs_le, hgap, hrhs_ge, h𝒩_card]
  have h𝒩_ne : ∀ S ∈ 𝒩, S.Nonempty := fun S hS =>
    Finset.nonempty_iff_ne_empty.2 (Finset.mem_erase.1 hS).1
  have h𝒩_le : ∀ S ∈ 𝒩, S.card ≤ d := by
    intro S hS
    obtain ⟨i, hiT, rfl⟩ := Finset.mem_image.1 (Finset.mem_erase.1 hS).2
    exact (Finset.card_image_le).trans
      ((List.toFinset_card_le _).trans (htmax_spec i (Finset.mem_filter.1 hiT).1).1)
  obtain ⟨𝒮, h𝒮sub, h𝒮sf⟩ := exists_robustSunflower_nonempty hd1 (p := p_t)
    (by change 0 < 1 / (4 * (t : ℝ)); positivity)
    (by
      change 1 / (4 * (t : ℝ)) ≤ 1 / 2
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [ht1R])
    hε0 (by linarith only [hε_lt4]) h𝒩_ne h𝒩_le h𝒩_big
  obtain ⟨h𝒮ne, hKnotin, h𝒮prob⟩ := isRobustSunflower_iff.1 h𝒮sf
  have ⟨A₀, hA₀⟩ := h𝒮ne
  obtain ⟨i₀, hi₀T, hi₀eq⟩ := Finset.mem_image.1 (Finset.mem_erase.1 (h𝒮sub hA₀)).2
  have hi₀G : i₀ ∈ G := (Finset.mem_filter.1 hi₀T).1
  have hi₀ρ : (tmax i₀).eval ρ = true := (Finset.mem_filter.1 hi₀T).2
  -- Remove petal `A₀` via Lemma 2.5 (`robustSunflower_erase`) and get `t` petals via Lemma 2.6.
  have hpε_lt : (p_t : ℝ) + ε < 1 / 2 := by
    have hpt14 : (p_t : ℝ) ≤ 1 / 4 := by
      change 1 / (4 * (t : ℝ)) ≤ 1 / 4
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [ht1R]
    linarith only [hpt14, hε_lt4]
  obtain ⟨h𝒮'ne, hkern', hSF'⟩ := robustSunflower_erase hpε_lt hε0.le h𝒮ne hKnotin h𝒮prob A₀
  obtain ⟨_, hK'notin, hprob'⟩ := isRobustSunflower_iff.1 hSF'
  let K := setFamilyKernel 𝒮 h𝒮ne
  have hp2_eq :
      (⟨2 * (p_t : ℝ), by linarith only [p_t.2.1], by linarith only [hpε_lt, hε0]⟩ : I) =
      ⟨1 / (2 * (t : ℝ)), by positivity, by
        rw [div_le_one (by positivity)]; linarith only [ht1R]⟩ := by
    apply Subtype.ext
    change 2 * (1 / (4 * (t : ℝ))) = 1 / (2 * (t : ℝ))
    field_simp [ht_pos.ne']; ring
  rw [hp2_eq] at hprob'
  have hkpetals := robustSunflower_k_petals_prob ht1 h𝒮'ne hK'notin hprob'
  rw [hkern'] at hkpetals
  -- Apply Harris–FKG conditioning on `K ⊆ A₀`.
  let p_half : I := ⟨1 / 2, by norm_num, by norm_num⟩
  let E : Set (Finset (Fin m)) :=
    {U | ∃ 𝒯 ⊆ 𝒮.erase A₀, 𝒯.card = t ∧ ∀ A ∈ 𝒯, A ⊆ U}
  have hE_up : IsUpperSet E := by
    rintro U₁ U₂ h12 ⟨𝒯, h𝒯sub, h𝒯card, h𝒯cov⟩
    exact ⟨𝒯, h𝒯sub, h𝒯card, fun A hA => (h𝒯cov A hA).trans h12⟩
  have hfkg := harris_fkg_kernel_miss (setFamilyKernel_subset h𝒮ne hA₀) hE_up
  have hmiss_le :
      ((bernoulliSubsetPMF (Fin m) p_half).toOuterMeasure {U | A₀ ⊆ U ∧ U ∉ E}).toReal ≤
        (2 * ε) * (t : ℝ) := by
    have heq : {U : Finset (Fin m) | U ∪ K ∈ E} =
        {U : Finset (Fin m) | ∃ 𝒯 ⊆ 𝒮.erase A₀, 𝒯.card = t ∧ ∀ A ∈ 𝒯, A ⊆ U ∪ K} := rfl
    rw [heq] at hfkg
    linarith only [hfkg, hkpetals]
  let agree : BitString m → Finset (Fin m) := fun y =>
    Finset.univ.filter fun u : Fin m => y u = ρ u
  have hsub_ev : {y : BitString m | weight (g y) ≤ t ∧ (tmax i₀).eval y = true} ⊆
      agree ⁻¹' {U | A₀ ⊆ U ∧ U ∉ E} := by
    rintro y ⟨hwt, ht0⟩
    refine ⟨by rw [← hi₀eq]; exact (term_eval_eq_true_iff_vars_subset_agree hi₀ρ y).1 ht0, ?_⟩
    rintro ⟨𝒯, h𝒯sub, h𝒯card, h𝒯cov⟩
    -- Pick one `j_A ∈ T` for each `A ∈ 𝒯`; all are distinct from each other and from `i₀`.
    have hpick : ∀ A ∈ 𝒯, ∃ j ∈ T, N j = A := fun A hA =>
      Finset.mem_image.1 (Finset.mem_erase.1 (h𝒮sub (Finset.mem_of_mem_erase (h𝒯sub hA)))).2
    let J : Finset (Fin n) := 𝒯.attach.image fun A => (hpick A.1 A.2).choose
    have hJ_card : J.card = t := by
      have hinj : Set.InjOn (fun A : {A // A ∈ 𝒯} => (hpick A.1 A.2).choose) 𝒯.attach := by
        intro A₁ _ A₂ _ heq
        dsimp only at heq
        apply Subtype.ext
        rw [← (hpick A₁.1 A₁.2).choose_spec.2, ← (hpick A₂.1 A₂.2).choose_spec.2, heq]
      rw [Finset.card_image_of_injOn hinj, Finset.card_attach, h𝒯card]
    have hi₀_notJ : i₀ ∉ J := by
      intro hmem
      obtain ⟨⟨A, hA⟩, -, heq⟩ := Finset.mem_image.1 hmem
      have hAeq : A = A₀ := by
        rw [← (hpick A hA).choose_spec.2, heq, hi₀eq]
      exact (Finset.mem_erase.1 (h𝒯sub hA)).1 hAeq
    have hall1 : insert i₀ J ⊆ Finset.univ.filter (fun j : Fin n => g y j = true) := by
      intro j hj
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_insert.1 hj with hj0 | hjJ
      · rw [hj0]; exact (htmax_spec i₀ hi₀G).2.1 y ht0
      · obtain ⟨⟨A, hA⟩, -, rfl⟩ := Finset.mem_image.1 hjJ
        have hjT := (hpick A hA).choose_spec.1
        have hjN := (hpick A hA).choose_spec.2
        have hjG : (hpick A hA).choose ∈ G := (Finset.mem_filter.1 hjT).1
        have hjρ : (tmax (hpick A hA).choose).eval ρ = true := (Finset.mem_filter.1 hjT).2
        have hsubA : (tmax (hpick A hA).choose).toFinset.image Prod.fst ⊆
            Finset.univ.filter fun u : Fin m => y u = ρ u := by
          change N _ ⊆ _; rw [hjN]; exact h𝒯cov A hA
        have htj : (tmax (hpick A hA).choose).eval y = true :=
          (term_eval_eq_true_iff_vars_subset_agree hjρ y).2 hsubA
        exact (htmax_spec _ hjG).2.1 y htj
    have hge : t + 1 ≤ weight (g y) := by
      calc t + 1 = (insert i₀ J).card := by rw [Finset.card_insert_of_notMem hi₀_notJ, hJ_card]
        _ ≤ weight (g y) := Finset.card_le_card hall1
    omega
  have hprob_le : ((uniformOfFintype (BitString m)).toOuterMeasure
        {y | weight (g y) ≤ t ∧ (tmax i₀).eval y = true}).toReal ≤ (2 * ε) * (t : ℝ) := by
    calc _ ≤ (((uniformOfFintype (BitString m)).map agree).toOuterMeasure
              {U | A₀ ⊆ U ∧ U ∉ E}).toReal := by
            rw [PMF.toOuterMeasure_map_apply]
            exact ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
              ((uniformOfFintype _).toOuterMeasure.mono hsub_ev)
      _ = ((bernoulliSubsetPMF (Fin m) p_half).toOuterMeasure {U | A₀ ⊆ U ∧ U ∉ E}).toReal := by
            rw [agreeSet_law ρ]
      _ ≤ (2 * ε) * (t : ℝ) := hmiss_le
  have hbd := (htmax_spec i₀ hi₀G).2.2
  have hprod : (s' : ℝ) * ((2 * ε) * (t : ℝ)) = 1 / (8 * (n : ℝ) ^ 2) := by
    dsimp [ε]
    field_simp [hs'_pos.ne', ht_pos.ne', hn_pos.ne']
    ring
  have hmul : (s' : ℝ) * ((uniformOfFintype (BitString m)).toOuterMeasure
        {y | weight (g y) ≤ t ∧ (tmax i₀).eval y = true}).toReal ≤ 1 / (8 * (n : ℝ) ^ 2) := by
    rw [← hprod]
    exact mul_le_mul_of_nonneg_left hprob_le hs'_pos.le
  have hpos : (0 : ℝ) < 1 / (8 * (n : ℝ) ^ 2) := by positivity
  have h48 : 1 / (4 * (n : ℝ) ^ 2) = 2 * (1 / (8 * (n : ℝ) ^ 2)) := by ring
  linarith only [hbd, hmul, hpos, h48]

end Papers.arxiv_2305_04363
