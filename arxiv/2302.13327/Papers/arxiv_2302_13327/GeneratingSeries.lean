module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Heim, Markus Neuhauser,
   "Log-Concavity of Infinite Product and Infinite Sum Generating Functions", arXiv:2302.13327
   (v1), https://arxiv.org/abs/2302.13327v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.DonaldsonThomas.PlanePartition
public import PaperLib.Combinatorics.Enumerative.Partition
public import PaperLib.Combinatorics.Enumerative.WeakComposition
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Papers.arxiv_2302_13327.Defs

import PaperLib.AlgebraicGeometry.DonaldsonThomas.Plethystic
import PaperLib.RingTheory.PowerSeries.BinomialEuler
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.PowerSeries.Log
import TauCeti.RingTheory.PowerSeries.PiTopology
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Generating Series Identities, Euler Products, and Partition Specializations

This module proves the structural identities and exponential specializations of the geometric and
exponential generating functions `geomGenSeries` and `expGenSeries`:

- Composition expansion for $q^g(n)$ over positive compositions `Combinatorics.posCompositions n`
  and `Composition n`, and monotonicity `geomCoeff_mono`.
- Infinite Euler product convergence $\exp(\sum_{n \ge 1} g(n) t^n / n) =
  \prod_{m = 1}^\infty (1 - t^m)^{-\alpha(m) / m}$ in `PowerSeries.WithPiTopology`.
- Specializations $p^{\sigma_1}(n) = p(n)$ (ordinary partitions) and
  $p^{\sigma_2}(n) = \mathrm{pp}(n)$ (plane partitions via MacMahon's series).

## Main declarations

- `geomCoeff_eq_sum_posCompositions`, `geomCoeff_eq_sum_composition`, `geomCoeff_mono`
- `hasProd_expGenSeries_eulerFactor`, `expGenSeries_eq_tprod_eulerFactor`
- `expGenSeries_sigmaSeq_one`, `expCoeff_sigmaSeq_one`
- `expGenSeries_sigmaSeq_two`, `expCoeff_sigmaSeq_two`

## Source correspondence

- `main.tex`:
  - Section 1: Euler product
    `hasProd_expGenSeries_eulerFactor` and partition / plane partition specializations
    `expCoeff_sigmaSeq_one` and `expCoeff_sigmaSeq_two`.
  - Section 2: `geomCoeff_eq_sum_posCompositions`,
    `geomCoeff_eq_sum_composition`, `geomCoeff_mono`.
-/

public section

namespace Papers.arxiv_2302_13327

open scoped PowerSeries.WithPiTopology

/-! ### 1. Composition Formula and Monotonicity for Geometric Coefficients -/

private lemma neg_one_pow_mul_prod_neg (g : ℕ → ℝ) (K : List ℕ) :
    (-1 : ℝ) ^ K.length * (K.map fun k ↦ -g k).prod = (K.map g).prod := by
  induction K with
  | nil => simp
  | cons a L ih =>
    simp only [List.length_cons, List.map_cons, List.prod_cons, pow_succ]
    calc
      (-1 : ℝ) ^ L.length * (-1 : ℝ) * (-g a * (L.map fun k ↦ -g k).prod)
        = g a * ((-1 : ℝ) ^ L.length * (L.map fun k ↦ -g k).prod) := by ring
      _ = g a * (L.map g).prod := by rw [ih]

/-- Composition expansion of $q^g(n)$ as a sum over positive compositions of $n$. -/
theorem geomCoeff_eq_sum_posCompositions (g : ℕ → ℝ) (n : ℕ) :
    geomCoeff g n = ∑ K ∈ Combinatorics.posCompositions n, (K.map g).prod := by
  let Y : PowerSeries ℝ := PowerSeries.mk fun k ↦ if k = 0 then (1 : ℝ) else -g k
  have hY : Y = 1 - PowerSeries.mk fun k ↦ if k = 0 then (0 : ℝ) else g k := by
    ext k
    cases k with
    | zero => simp [Y]
    | succ k => simp [Y]
  have hinv := Combinatorics.invOfUnit_one_add_eq_mk_posCompositionSignedSum (fun k ↦ -g k)
  have hmul₁ : PowerSeries.invOfUnit Y 1 * Y = 1 :=
    PowerSeries.invOfUnit_mul Y 1 rfl
  have hmul₂ : Y * geomGenSeries g = 1 := by
    rw [hY]
    exact one_sub_mk_mul_geomGenSeries g
  have hG : geomGenSeries g =
      PowerSeries.mk (Combinatorics.posCompositionSignedSum (fun k ↦ -g k)) :=
    (left_inv_eq_right_inv hmul₁ hmul₂).symm.trans hinv
  rw [geomCoeff_def, hG, PowerSeries.coeff_mk, Combinatorics.posCompositionSignedSum_def]
  exact Finset.sum_congr rfl fun K _ ↦ neg_one_pow_mul_prod_neg g K

/-- Composition expansion of $q^g(n)$ indexed by `Composition n`. -/
theorem geomCoeff_eq_sum_composition (g : ℕ → ℝ) (n : ℕ) :
    geomCoeff g n = ∑ c : Composition n, ∏ i : Fin c.length, g (c.blocksFun i) := by
  rw [geomCoeff_eq_sum_posCompositions, ← Finset.sum_coe_sort (Combinatorics.posCompositions n),
    ← Fintype.sum_equiv (Combinatorics.compositionEquivPosCompositions n)
      (fun c ↦ (c.blocks.map g).prod)
      (fun K ↦ (K.1.map g).prod) (fun _ ↦ rfl)]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← c.ofFn_blocksFun, List.map_ofFn, List.prod_ofFn]
  rfl

private lemma prod_map_le_prod_map {g₁ g₂ : ℕ → ℝ} {K : List ℕ}
    (hnonneg : ∀ k ∈ K, 0 ≤ g₁ k) (hle : ∀ k ∈ K, g₁ k ≤ g₂ k) :
    (K.map g₁).prod ≤ (K.map g₂).prod := by
  induction K with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.prod_cons]
    have ha0 : 0 ≤ g₁ a := hnonneg a (by simp)
    have hL0 : 0 ≤ (L.map g₁).prod :=
      List.prod_nonneg fun x hx ↦ by
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
        exact hnonneg k (by simp [hk])
    exact mul_le_mul (hle a (by simp))
      (ih (fun k hk ↦ hnonneg k (by simp [hk])) (fun k hk ↦ hle k (by simp [hk])))
      hL0 (ha0.trans (hle a (by simp)))

/-- Monotonicity of $q^g(n)$ in the weight sequence $g$ when $0 \le g_1(m) \le g_2(m)$ for all
$m \ge 1$. -/
theorem geomCoeff_mono {g₁ g₂ : ℕ → ℝ} (hnonneg : ∀ m, 1 ≤ m → 0 ≤ g₁ m)
    (hle : ∀ m, 1 ≤ m → g₁ m ≤ g₂ m) (n : ℕ) :
    geomCoeff g₁ n ≤ geomCoeff g₂ n := by
  rw [geomCoeff_eq_sum_posCompositions, geomCoeff_eq_sum_posCompositions]
  refine Finset.sum_le_sum fun K hK ↦ ?_
  have hpos := (Combinatorics.mem_posCompositions_iff.mp hK).1
  exact prod_map_le_prod_map (fun k hk ↦ hnonneg k (hpos k hk)) (fun k hk ↦ hle k (hpos k hk))

/-! ### 2. Euler Product for the Exponential Generating Series -/

private lemma logOf_one_sub_X_pow {m : ℕ} (hm : m ≠ 0) :
    PowerSeries.logOf (1 - (PowerSeries.X : PowerSeries ℝ) ^ m) =
      PowerSeries.divisorTransform (-(PowerSeries.X : PowerSeries ℝ) ^ m) := by
  rw [← PowerSeries.plethysticExp_neg_X_pow (A := ℝ) hm, PowerSeries.plethysticExp_def,
    PowerSeries.logOf_subst_exp (PowerSeries.constantCoeff_divisorTransform _)]

private lemma coeff_logOf_one_sub_X_pow {m : ℕ} (hm : m ≠ 0) (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.logOf (1 - (PowerSeries.X : PowerSeries ℝ) ^ m)) =
      if k = 0 then 0 else if m ∣ k then -((m : ℝ) / (k : ℝ)) else 0 := by
  rw [logOf_one_sub_X_pow hm, PowerSeries.coeff_divisorTransform]
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · simp only [hk, ↓reduceIte, map_neg, PowerSeries.coeff_X_pow, mul_ite, mul_neg, mul_one,
      mul_zero]
    by_cases hmk : m ∣ k
    · have hmem : k / m ∈ k.divisors := Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hmk, hk⟩
      rw [ite_eq_left hmk, Finset.sum_eq_single (k / m)]
      · have hdiv : k / (k / m) = m := Nat.div_div_self hmk hk
        have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
        have hkm0 : ((k / m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
          (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hk) hmk) (Nat.pos_of_ne_zero hm)).ne'
        have hkm : ((k / m : ℕ) : ℝ) * (m : ℝ) = (k : ℝ) := by
          exact_mod_cast Nat.div_mul_cancel hmk
        rw [ite_eq_left hdiv, map_div₀, map_one, map_natCast, ← hkm]
        field_simp
      · intro d hd hne
        have hne_m : k / d ≠ m := fun heq ↦ hne (by
          have hdvd : d ∣ k := Nat.dvd_of_mem_divisors hd
          have hmul : d * m = k := by rw [← heq, Nat.mul_div_cancel' hdvd]
          exact Nat.eq_div_of_mul_eq_left hm hmul)
        rw [ite_eq_right hne_m, neg_zero]
      · intro hnot
        exact absurd hmem hnot
    · rw [ite_eq_right hmk]
      refine Finset.sum_eq_zero fun d hd ↦ ?_
      have hne_m : k / d ≠ m := fun heq ↦ hmk ⟨d, by
        have hdvd : d ∣ k := Nat.dvd_of_mem_divisors hd
        exact (Nat.mul_div_cancel' hdvd).symm.trans (by rw [heq, mul_comm])⟩
      rw [ite_eq_right hne_m, neg_zero]

private lemma coeff_smul_logOf_one_sub_X_pow (g : ℕ → ℝ) {m : ℕ} (hm : m ≠ 0) (k : ℕ) :
    PowerSeries.coeff k
        ((-alphaSeq g m / (m : ℝ)) •
          PowerSeries.logOf (1 - (PowerSeries.X : PowerSeries ℝ) ^ m)) =
      if k = 0 then 0 else if m ∣ k then alphaSeq g m / (k : ℝ) else 0 := by
  rw [PowerSeries.coeff_smul, smul_eq_mul, coeff_logOf_one_sub_X_pow hm k]
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · by_cases hmk : m ∣ k
    · have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
      simp only [hk, ↓reduceIte, hmk]
      field_simp
    · simp [hk, hmk]

private lemma X_pow_dvd_eulerFactor_sub_one (r : ℝ) {m : ℕ} (hm : m ≠ 0) :
    (PowerSeries.X : PowerSeries ℝ) ^ m ∣ eulerFactor r m - 1 := by
  have hlog_dvd : (PowerSeries.X : PowerSeries ℝ) ^ m ∣
      r • PowerSeries.logOf (1 - (PowerSeries.X : PowerSeries ℝ) ^ m) := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro k hk
    rw [PowerSeries.coeff_smul, smul_eq_mul, coeff_logOf_one_sub_X_pow hm k]
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · have hndvd : ¬ m ∣ k := fun h ↦
        absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) h) (not_le.mpr hk)
      simp [hk0, hndvd]
  have hdvd0 : (PowerSeries.X : PowerSeries ℝ) ^ m ∣
      (0 : PowerSeries ℝ) - r • PowerSeries.logOf (1 - (PowerSeries.X : PowerSeries ℝ) ^ m) := by
    simpa only [zero_sub, dvd_neg] using hlog_dvd
  have hsub := PowerSeries.X_pow_dvd_subst_sub_subst (a := (0 : PowerSeries ℝ))
    PowerSeries.constantCoeff_zero hdvd0 (PowerSeries.exp ℝ)
  rw [PowerSeries.subst_exp_zero, ← eulerFactor_def] at hsub
  simpa only [← neg_sub (eulerFactor r m) 1, dvd_neg] using hsub

private lemma constantCoeff_logOf_one_sub_X_pow {m : ℕ} (hm : m ≠ 0) :
    PowerSeries.constantCoeff (PowerSeries.logOf (1 - (PowerSeries.X : PowerSeries ℝ) ^ m)) = 0 :=
  PowerSeries.constantCoeff_logOf (by simp [hm])

private lemma prod_eulerFactor_eq_subst_exp (r : ℕ → ℝ) (n : ℕ) :
    (∏ m ∈ Finset.range n, eulerFactor (r m) (m + 1)) =
      (PowerSeries.exp ℝ).subst
        (∑ m ∈ Finset.range n,
          r m • PowerSeries.logOf (1 - (PowerSeries.X : PowerSeries ℝ) ^ (m + 1))) := by
  induction n with
  | zero => simp [PowerSeries.subst_exp_zero]
  | succ n ih =>
    have hcc_sum : PowerSeries.constantCoeff
        (∑ m ∈ Finset.range n,
          r m • PowerSeries.logOf (1 - (PowerSeries.X : PowerSeries ℝ) ^ (m + 1))) = 0 := by
      rw [map_sum]
      exact Finset.sum_eq_zero fun m _ ↦ by
        rw [PowerSeries.constantCoeff_smul, smul_eq_mul,
          constantCoeff_logOf_one_sub_X_pow (Nat.succ_ne_zero m), mul_zero]
    have hcc_term : PowerSeries.constantCoeff
        (r n • PowerSeries.logOf (1 - (PowerSeries.X : PowerSeries ℝ) ^ (n + 1))) = 0 := by
      rw [PowerSeries.constantCoeff_smul, smul_eq_mul,
        constantCoeff_logOf_one_sub_X_pow (Nat.succ_ne_zero n), mul_zero]
    rw [Finset.prod_range_succ, Finset.sum_range_succ, ih, eulerFactor_def,
      PowerSeries.subst_exp_add hcc_sum hcc_term]

private lemma coeff_expGenSeries_eq_coeff_prod_eulerFactor (g : ℕ → ℝ) (n : ℕ) :
    PowerSeries.coeff n (expGenSeries g) =
      PowerSeries.coeff n (∏ m ∈ Finset.range n,
        eulerFactor (-alphaSeq g (m + 1) / (m + 1 : ℝ)) (m + 1)) := by
  let G : PowerSeries ℝ := PowerSeries.mk fun k ↦ if k = 0 then 0 else g k / (k : ℝ)
  let S : PowerSeries ℝ := ∑ m ∈ Finset.range n,
    (-alphaSeq g (m + 1) / (m + 1 : ℝ)) •
      PowerSeries.logOf (1 - (PowerSeries.X : PowerSeries ℝ) ^ (m + 1))
  have hG0 : PowerSeries.constantCoeff G = 0 := by simp [G]
  have hdvd : (PowerSeries.X : PowerSeries ℝ) ^ (n + 1) ∣ G - S := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro k hk
    rw [map_sub, sub_eq_zero, PowerSeries.coeff_mk]
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [↓reduceIte, S, map_sum]
      symm
      exact Finset.sum_eq_zero fun m _ ↦ by
        have hc := coeff_smul_logOf_one_sub_X_pow g (Nat.add_one_ne_zero m) 0
        rw [Nat.cast_add_one] at hc
        simpa using hc
    · simp only [hk0, ↓reduceIte, S, map_sum]
      have hterm : ∀ m : ℕ,
          PowerSeries.coeff k ((-alphaSeq g (m + 1) / (m + 1 : ℝ)) •
            PowerSeries.logOf (1 - (PowerSeries.X : PowerSeries ℝ) ^ (m + 1))) =
          if m + 1 ∣ k then alphaSeq g (m + 1) / (k : ℝ) else 0 := fun m ↦ by
        have hc := coeff_smul_logOf_one_sub_X_pow g (Nat.add_one_ne_zero m) k
        rw [Nat.cast_add_one, ite_eq_right hk0] at hc
        exact hc
      simp_rw [hterm]
      have hbij : (∑ m ∈ Finset.range n, if m + 1 ∣ k then alphaSeq g (m + 1) / (k : ℝ) else 0) =
          ∑ d ∈ Finset.Icc 1 n, if d ∣ k then alphaSeq g d / (k : ℝ) else 0 := by
        refine Finset.sum_bij (fun m _ ↦ m + 1)
          (fun m hm ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos m, Finset.mem_range.mp hm⟩)
          (fun _ _ _ _ h ↦ Nat.succ.inj h)
          (fun d hd ↦ ⟨d - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hd; omega), by
            have := Finset.mem_Icc.mp hd; omega⟩)
          (fun _ _ ↦ rfl)
      rw [hbij]
      have hsub : k.divisors ⊆ Finset.Icc 1 n := fun d hd ↦ Finset.mem_Icc.mpr
        ⟨Nat.pos_of_mem_divisors hd,
          (Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) (Nat.dvd_of_mem_divisors hd)).trans (by omega)⟩
      have hsum_div :
          (∑ d ∈ Finset.Icc 1 n, if d ∣ k then alphaSeq g d / (k : ℝ) else 0) =
          ∑ d ∈ k.divisors, alphaSeq g d / (k : ℝ) := by
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun d hd ↦ by
            rw [ite_eq_left (Nat.dvd_of_mem_divisors hd)]
        · intro d _ hnot
          have hndvd : ¬ d ∣ k := fun h ↦ hnot (Nat.mem_divisors.mpr ⟨h, hk0⟩)
          rw [ite_eq_right hndvd]
      rw [hsum_div, ← Finset.sum_div, sum_divisors_alphaSeq g (Nat.pos_of_ne_zero hk0)]
  have hexp := PowerSeries.X_pow_dvd_subst_sub_subst hG0 hdvd (PowerSeries.exp ℝ)
  have hcoeff := PowerSeries.X_pow_dvd_iff.mp hexp n (Nat.lt_succ_self n)
  rw [map_sub, sub_eq_zero] at hcoeff
  rw [expGenSeries_def, prod_eulerFactor_eq_subst_exp]
  exact hcoeff

/-- Infinite Euler product convergence for `expGenSeries g` in `PowerSeries.WithPiTopology`. -/
theorem hasProd_expGenSeries_eulerFactor (g : ℕ → ℝ) :
    HasProd (fun m : ℕ ↦ eulerFactor (-alphaSeq g (m + 1) / (m + 1 : ℝ)) (m + 1))
      (expGenSeries g) := by
  have hprod := PowerSeries.WithPiTopology.hasProd_of_X_pow_dvd_sub_one
    (g := fun m : ℕ ↦ eulerFactor (-alphaSeq g (m + 1) / (m + 1 : ℝ)) (m + 1))
    Finset.range fun n m hm ↦ by
      have hle : n + 1 ≤ m + 1 := by rw [Finset.mem_range] at hm; omega
      exact (pow_dvd_pow (PowerSeries.X : PowerSeries ℝ) hle).trans
        (X_pow_dvd_eulerFactor_sub_one (-alphaSeq g (m + 1) / (m + 1 : ℝ)) (Nat.succ_ne_zero m))
  have heq : (PowerSeries.mk fun n ↦ PowerSeries.coeff n (∏ m ∈ Finset.range n,
      eulerFactor (-alphaSeq g (m + 1) / (m + 1 : ℝ)) (m + 1))) = expGenSeries g := by
    ext n
    rw [PowerSeries.coeff_mk, ← coeff_expGenSeries_eq_coeff_prod_eulerFactor]
  rwa [heq] at hprod

/-- Topological infinite-product formula for `expGenSeries g`. -/
theorem expGenSeries_eq_tprod_eulerFactor (g : ℕ → ℝ) :
    expGenSeries g =
      ∏' m : ℕ, eulerFactor (-alphaSeq g (m + 1) / (m + 1 : ℝ)) (m + 1) :=
  (hasProd_expGenSeries_eulerFactor g).tprod_eq.symm

/-! ### 3. Partition and Plane Partition Specializations -/

private lemma alphaSeq_sigmaSeq (d : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    alphaSeq (sigmaSeq d) m = (m : ℝ) ^ d := by
  have hiff := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℝ)
    (f := fun k ↦ (k : ℝ) ^ d) (g := sigmaSeq d)).mp
  have h := hiff (fun n _ ↦ (sigmaSeq_apply d n).symm) m (by omega)
  rw [Nat.sum_divisorsAntidiagonal
    (fun x y ↦ (ArithmeticFunction.moebius x : ℝ) * sigmaSeq d y), ← alphaSeq_def] at h
  exact h

private lemma eulerFactor_neg_one {m : ℕ} (hm : m ≠ 0) :
    eulerFactor (-1 : ℝ) m = PowerSeries.invOneSubXPowBinomial m hm (1 : ℝ) := by
  let u : PowerSeries ℝ := 1 - (PowerSeries.X : PowerSeries ℝ) ^ m
  have hu : IsUnit u := PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [u, hm])
  have hu_cc : PowerSeries.constantCoeff u = 1 := by simp [u, hm]
  have heul_mul : eulerFactor (-1 : ℝ) m * u = 1 := by
    have h1 : (-1 : ℝ) • PowerSeries.logOf u = -PowerSeries.logOf u := neg_one_smul ℝ _
    have hcc : PowerSeries.constantCoeff (PowerSeries.logOf u) = 0 :=
      PowerSeries.constantCoeff_logOf hu_cc
    have hcc_neg : PowerSeries.constantCoeff (-PowerSeries.logOf u) = 0 := by
      rw [map_neg, hcc, neg_zero]
    calc eulerFactor (-1 : ℝ) m * u
        = (PowerSeries.exp ℝ).subst (-PowerSeries.logOf u) *
            (PowerSeries.exp ℝ).subst (PowerSeries.logOf u) := by
          rw [eulerFactor_def, h1, PowerSeries.subst_exp_logOf hu_cc]
      _ = (PowerSeries.exp ℝ).subst (-PowerSeries.logOf u + PowerSeries.logOf u) :=
          (PowerSeries.subst_exp_add hcc_neg hcc).symm
      _ = 1 := by rw [neg_add_cancel, PowerSeries.subst_exp_zero]
  exact hu.mul_right_cancel (heul_mul.trans (PowerSeries.invOneSubXPowBinomial_one m hm).symm)

/-- Specialization $p^{\sigma_1}$: `expGenSeries (sigmaSeq 1)` equals the partition generating
series `Nat.Partition.partitionSeries ℝ`. -/
theorem expGenSeries_sigmaSeq_one :
    expGenSeries (sigmaSeq 1) = Nat.Partition.partitionSeries ℝ := by
  ext n
  rw [coeff_expGenSeries_eq_coeff_prod_eulerFactor (sigmaSeq 1) n]
  have hprod :
      (∏ m ∈ Finset.range n,
        eulerFactor (-alphaSeq (sigmaSeq 1) (m + 1) / (m + 1 : ℝ)) (m + 1)) =
      ∏ m ∈ Finset.range n,
        PowerSeries.invOneSubXPowBinomial (m + 1) (Nat.succ_ne_zero m) (1 : ℝ) := by
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    have hα : alphaSeq (sigmaSeq 1) (m + 1) = (m + 1 : ℝ) := by
      simpa using alphaSeq_sigmaSeq 1 (Nat.succ_pos m)
    have hm0 : (m + 1 : ℝ) ≠ 0 := by positivity
    rw [hα, neg_div, div_self hm0, eulerFactor_neg_one (Nat.succ_ne_zero m)]
  rw [hprod, ← PowerSeries.coeff_eulerProdBinomial_eq_coeff_prod (fun _ ↦ (1 : ℝ)) le_rfl,
    PowerSeries.coeff_eulerProdBinomial_one, Nat.Partition.coeff_partitionSeries]

/-- Coefficient specialization $p^{\sigma_1}(n) = p(n)$. -/
theorem expCoeff_sigmaSeq_one (n : ℕ) :
    expCoeff (sigmaSeq 1) n = (Fintype.card n.Partition : ℝ) := by
  rw [expCoeff_def, expGenSeries_sigmaSeq_one, Nat.Partition.coeff_partitionSeries]

/-- Specialization $p^{\sigma_2}$: `expGenSeries (sigmaSeq 2)` equals the plane partition
generating series `PlanePartition.generatingSeries ℝ`. -/
theorem expGenSeries_sigmaSeq_two :
    expGenSeries (sigmaSeq 2) = PlanePartition.generatingSeries ℝ := by
  have hlog : PowerSeries.logOf (PowerSeries.macMahonSeries ℝ) =
      PowerSeries.mk fun n ↦ if n = 0 then (0 : ℝ) else sigmaSeq 2 n / (n : ℝ) := by
    ext n
    rcases eq_or_ne n 0 with rfl | hn
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.constantCoeff_logOf (PowerSeries.constantCoeff_macMahonSeries ℝ),
        PowerSeries.coeff_mk, ite_eq_left rfl]
    · rw [PowerSeries.coeff_logOf_macMahonSeries hn, PowerSeries.coeff_mk, ite_eq_right hn,
        sigmaSeq_apply]
      simp [map_div₀, map_sum, map_pow, map_natCast]
  rw [expGenSeries_def, ← hlog,
    PowerSeries.subst_exp_logOf (PowerSeries.constantCoeff_macMahonSeries ℝ),
    PlanePartition.generatingSeries_eq_macMahonSeries ℝ]

/-- Coefficient specialization $p^{\sigma_2}(n) = \mathrm{pp}(n)$. -/
theorem expCoeff_sigmaSeq_two (n : ℕ) :
    expCoeff (sigmaSeq 2) n = (Nat.card {π : PlanePartition // π.volume = n} : ℝ) := by
  rw [expCoeff_def, expGenSeries_sigmaSeq_two, PlanePartition.coeff_generatingSeries]

end Papers.arxiv_2302_13327
