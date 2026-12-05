module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerardo González Robert, Mumtaz Hussain,
   Nikita Shulga, Hiroki Takahasi, "Restricted slowly growing digits for infinite iterated
   function systems", arXiv:2312.17388, https://arxiv.org/abs/2312.17388. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_17388.Examples

import Papers.arxiv_2312_17388.InfiniteIFS

/-!
# Weighted-Product Reduction and Regular Continued-Fraction Bridge

This module provides two reusable pillars connecting weighted multi-digit product sets,
single-digit slowly growing sets, and regular continued fractions:

1. **Section 3.2 weighted-product subset reduction**: exact evaluation of
   `Dynamics.productThreshold` at uniform unit weights `t = fun _ ↦ 1`, coordinate-wise lower
   bounds from `Dynamics.minDigit`, and the subset reduction
   `Dynamics.exists_slowlyGrowing_subset_weightedProductDigitSet` producing a divergent threshold
   `ζ : ℕ+ → ℝ` bounded below by `minDigit D` with
   `slowlyGrowingDigitSet f D ζ ⊆ weightedProductDigitSet f D φ t g` for arbitrary positive weights
   `t : Fin m → ℝ` and arbitrary index maps `g : Fin m → ℕ+ → ℕ+`.
2. **Regular continued fractions and `Dynamics.rcfIFS` bridge**: the `ℕ`-indexed sequence
   adapter `Dynamics.cfSeqOfPNat`, exact identification
   `Dynamics.ifsProj rcfIFS a = GenContFract.infEvalInt 0 (cfSeqOfPNat a)`, global injectivity
   `Dynamics.ifsProj_rcfIFS_injective`, attractor characterization `Dynamics.ifsAttractor_rcfIFS`,
   partial-quotient matching `Dynamics.ifsDigit_rcfIFS`, and exact set equalities
   `Dynamics.hirstSet_eq_divergentDigitSet_rcfIFS` and
   `Dynamics.hirstSlowlyGrowingSet_eq_slowlyGrowingDigitSet_rcfIFS`.

## Main declarations

- **Weighted-product reduction**: `Dynamics.productThreshold_const_one`,
  `Dynamics.minDigit_le_rpow_productThreshold`,
  `Dynamics.exists_slowlyGrowing_subset_weightedProductDigitSet`.
- **Continued-fraction bridge**: `Dynamics.cfSeqOfPNat`, `Dynamics.cfSeqOfPNat_def`,
  `Dynamics.cfSeqOfPNat_apply`, `Dynamics.cfSeqOfPNat_zero`, `Dynamics.cfSeqOfPNat_coe`,
  `Dynamics.cfSeqOfPNat_succ`, `Dynamics.one_le_cfSeqOfPNat`, `Dynamics.ifsProj_rcfIFS`,
  `Dynamics.ifsProj_rcfIFS_injective`, `Dynamics.ifsDigit_ifsProj_rcfIFS`,
  `Dynamics.ifsAttractor_rcfIFS`, `Dynamics.ifsDigit_rcfIFS`,
  `Dynamics.hirstSet_eq_divergentDigitSet_rcfIFS`,
  `Dynamics.hirstSlowlyGrowingSet_eq_slowlyGrowingDigitSet_rcfIFS`.
- **Non-vacuity witnesses**: `Dynamics.rcfIFS_bridge_witness`.

## Source correspondence

In `main.tex`:
- Lines 515–584 (`E(D)`, Theorem `\label{thm:Takahasi}`):
  `Dynamics.hirstSet_eq_divergentDigitSet_rcfIFS`,
  `Dynamics.hirstSlowlyGrowingSet_eq_slowlyGrowingDigitSet_rcfIFS`.
- Section 1.2, lines 720–725 (`M(D)`, `P_m(\bff, D, \varphi, \overline{t}, \overline{g})`):
  `Dynamics.productThreshold_const_one`, `Dynamics.minDigit_le_rpow_productThreshold`.
- Section 1.3, lines 798–806 (regular continued fraction iIFS `f_n(x) = 1 / (x + n)`):
  `Dynamics.cfSeqOfPNat`, `Dynamics.ifsProj_rcfIFS`, `Dynamics.ifsProj_rcfIFS_injective`,
  `Dynamics.ifsDigit_ifsProj_rcfIFS`, `Dynamics.ifsAttractor_rcfIFS`, `Dynamics.ifsDigit_rcfIFS`.
- Section 3.2, lines 1417–1499 (subset reduction `P_m(\bff, D, \varphi, \overline{t}, \overline{g})
  \supseteq S(\bff, D, \zeta)` in the proof of `\label{thm:product}`):
  `Dynamics.exists_slowlyGrowing_subset_weightedProductDigitSet`.

## Formalization Notes

None.
-/

public section

namespace Dynamics

/-! ### Section 1: Weighted-Product Subset Reduction -/

section ProductReduction

/-- For uniform unit weights `t = fun _ ↦ 1`, `productThreshold D t` simplifies to
`(minDigit D : ℝ) ^ (m : ℕ)`. -/
@[simp]
theorem productThreshold_const_one {m : ℕ+} (D : Set ℕ+) :
    productThreshold D (fun _ : Fin m ↦ (1 : ℝ)) = (minDigit D : ℝ) ^ (m : ℕ) := by
  rw [productThreshold_def, Finset.sup'_const Finset.univ_nonempty (1 : ℝ), mul_one,
    Real.rpow_natCast]
  exact max_eq_right (le_self_pow₀ (one_le_cast_minDigit D) m.pos.ne')

/-- For every coordinate `i : Fin m` with `0 < t i`,
`(minDigit D : ℝ) ≤ (productThreshold D t) ^ (1 / ((m : ℝ) * t i))`. -/
theorem minDigit_le_rpow_productThreshold {m : ℕ+} (D : Set ℕ+) {t : Fin m → ℝ}
    {i : Fin m} (hti : 0 < t i) :
    (minDigit D : ℝ) ≤ (productThreshold D t) ^ (1 / ((m : ℝ) * t i)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr m.pos
  have hc_pos : 0 < (m : ℝ) * t i := mul_pos hm_pos hti
  have hmin_nn : (0 : ℝ) ≤ (minDigit D : ℝ) := (cast_minDigit_pos D).le
  have hle := Real.rpow_le_rpow (Real.rpow_nonneg hmin_nn ((m : ℝ) * t i))
    (rpow_minDigit_le_productThreshold D t i) (div_nonneg zero_le_one hc_pos.le)
  rw [← Real.rpow_mul hmin_nn, mul_one_div_cancel hc_pos.ne', Real.rpow_one] at hle
  exact hle

private noncomputable def coordThreshold {m : ℕ+} (D : Set ℕ+) (φ : ℕ+ → ℝ)
    (t : Fin m → ℝ) (g : Fin m → ℕ+ → ℕ+) (i : Fin m) (k : ℕ+) : ℝ := by
  classical
  exact if h : ∃ n : ℕ+, g i n = k then
    sInf ((fun n : ℕ+ ↦ (φ n) ^ (1 / ((m : ℝ) * t i))) '' {n : ℕ+ | g i n = k})
  else (minDigit D : ℝ) + (k : ℝ)

private lemma rpow_le_coord_image_mem {m : ℕ+} {D : Set ℕ+} {φ : ℕ+ → ℝ}
    {t : Fin m → ℝ} {i : Fin m} (hti : 0 < t i)
    (hφ_ge : ∀ n : ℕ+, productThreshold D t ≤ φ n) (n : ℕ+) :
    (minDigit D : ℝ) ≤ (φ n) ^ (1 / ((m : ℝ) * t i)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr m.pos
  have hexp_nn : 0 ≤ 1 / ((m : ℝ) * t i) := div_nonneg zero_le_one (mul_pos hm_pos hti).le
  have hM_pos : 0 < productThreshold D t := lt_of_lt_of_le zero_lt_one (one_le_productThreshold D t)
  exact (minDigit_le_rpow_productThreshold D hti).trans
    (Real.rpow_le_rpow hM_pos.le (hφ_ge n) hexp_nn)

private lemma minDigit_le_coordThreshold {m : ℕ+} (D : Set ℕ+) {φ : ℕ+ → ℝ}
    {t : Fin m → ℝ} {i : Fin m} (hti : 0 < t i) (g : Fin m → ℕ+ → ℕ+)
    (hφ_ge : ∀ n : ℕ+, productThreshold D t ≤ φ n) (k : ℕ+) :
    (minDigit D : ℝ) ≤ coordThreshold D φ t g i k := by
  classical
  rw [coordThreshold]
  split_ifs with h
  · obtain ⟨n₀, hn₀⟩ := h
    refine le_csInf ⟨(φ n₀) ^ (1 / ((m : ℝ) * t i)), n₀, hn₀, rfl⟩ ?_
    rintro y ⟨n, -, rfl⟩
    exact rpow_le_coord_image_mem hti hφ_ge n
  · exact le_add_of_nonneg_right (Nat.cast_nonneg _)

private lemma coordThreshold_apply_le {m : ℕ+} (D : Set ℕ+) {φ : ℕ+ → ℝ}
    {t : Fin m → ℝ} {i : Fin m} (hti : 0 < t i) (g : Fin m → ℕ+ → ℕ+)
    (hφ_ge : ∀ n : ℕ+, productThreshold D t ≤ φ n) (n : ℕ+) :
    coordThreshold D φ t g i (g i n) ≤ (φ n) ^ (1 / ((m : ℝ) * t i)) := by
  classical
  rw [coordThreshold]
  split_ifs with h
  · refine csInf_le ⟨(minDigit D : ℝ), ?_⟩ ⟨n, rfl, rfl⟩
    rintro y ⟨r, -, rfl⟩
    exact rpow_le_coord_image_mem hti hφ_ge r
  · exact absurd ⟨n, rfl⟩ h

private lemma tendsto_coordThreshold {m : ℕ+} (D : Set ℕ+) {φ : ℕ+ → ℝ}
    {t : Fin m → ℝ} {i : Fin m} (hti : 0 < t i) (g : Fin m → ℕ+ → ℕ+)
    (hφ_lim : Filter.Tendsto φ Filter.atTop Filter.atTop) :
    Filter.Tendsto (coordThreshold D φ t g i) Filter.atTop Filter.atTop := by
  classical
  rw [Filter.tendsto_atTop_atTop]
  intro B
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr m.pos
  have hp_pos : 0 < 1 / ((m : ℝ) * t i) := div_pos zero_lt_one (mul_pos hm_pos hti)
  have hrpow_lim : Filter.Tendsto (fun n : ℕ+ ↦ (φ n) ^ (1 / ((m : ℝ) * t i)))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hp_pos).comp hφ_lim
  obtain ⟨N, hN⟩ := (Filter.tendsto_atTop_atTop.mp hrpow_lim) B
  let M : ℕ := (Finset.range (N : ℕ)).sup fun j ↦ (g i ⟨j + 1, Nat.succ_pos j⟩ : ℕ)
  let K : ℕ+ := ⟨M + 1 + ⌈max B 0⌉₊, Nat.add_pos_left (Nat.succ_pos M) _⟩
  refine ⟨K, fun k hk ↦ ?_⟩
  have hk_gt_M : M < (k : ℕ) := by
    have hk_ge : M + 1 + ⌈max B 0⌉₊ ≤ (k : ℕ) := hk
    omega
  have hk_ge_B : B ≤ (k : ℝ) := by
    have h1 : B ≤ max B 0 := le_max_left B 0
    have h2 : max B 0 ≤ (⌈max B 0⌉₊ : ℝ) := Nat.le_ceil (max B 0)
    have h3 : (⌈max B 0⌉₊ : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (le_trans (Nat.le_add_left _ (M + 1)) hk)
    exact h1.trans (h2.trans h3)
  rw [coordThreshold]
  split_ifs with h
  · obtain ⟨n₀, hn₀⟩ := h
    refine le_csInf ⟨(φ n₀) ^ (1 / ((m : ℝ) * t i)), n₀, hn₀, rfl⟩ ?_
    rintro y ⟨n, hn_eq, rfl⟩
    have hn_ge_N : N ≤ n := by
      by_contra! hlt
      have hj_mem : (n : ℕ) - 1 ∈ Finset.range (N : ℕ) := by
        rw [Finset.mem_range]
        have hlt_nat : (n : ℕ) < (N : ℕ) := hlt
        omega
      have hsub_eq : (⟨(n : ℕ) - 1 + 1, Nat.succ_pos _⟩ : ℕ+) = n :=
        Subtype.ext (Nat.sub_add_cancel n.pos)
      have hle_M : (k : ℕ) ≤ M := by
        rw [← hn_eq, ← hsub_eq]
        exact Finset.le_sup (f := fun j ↦ (g i ⟨j + 1, Nat.succ_pos j⟩ : ℕ)) hj_mem
      omega
    exact hN n hn_ge_N
  · linarith [(cast_minDigit_pos D).le]

/-- Given `D : Set ℕ+`, positive exponents `t : Fin m → ℝ`, arbitrary index maps
`g : Fin m → ℕ+ → ℕ+`, and a threshold function `φ : ℕ+ → ℝ` diverging to `∞` with
`productThreshold D t ≤ φ n` for all `n ∈ ℕ+`, there exists a threshold function `ζ : ℕ+ → ℝ`
bounded below by `minDigit D` and diverging to `∞` such that
`slowlyGrowingDigitSet f D ζ ⊆ weightedProductDigitSet f D φ t g`. -/
theorem exists_slowlyGrowing_subset_weightedProductDigitSet
    (f : ℕ+ → ℝ → ℝ) (D : Set ℕ+) {m : ℕ+} {φ : ℕ+ → ℝ}
    {t : Fin m → ℝ} (ht : ∀ i : Fin m, 0 < t i)
    (g : Fin m → ℕ+ → ℕ+)
    (hφ_ge : ∀ n : ℕ+, productThreshold D t ≤ φ n)
    (hφ_lim : Filter.Tendsto φ Filter.atTop Filter.atTop) :
    ∃ ζ : ℕ+ → ℝ,
      (∀ k : ℕ+, (minDigit D : ℝ) ≤ ζ k) ∧
        Filter.Tendsto ζ Filter.atTop Filter.atTop ∧
        slowlyGrowingDigitSet f D ζ ⊆ weightedProductDigitSet f D φ t g := by
  let ζ : ℕ+ → ℝ := fun k ↦ Finset.univ.inf' Finset.univ_nonempty (fun i : Fin m ↦
    coordThreshold D φ t g i k)
  refine ⟨ζ, fun k ↦ ?_, ?_, fun x hx ↦ ?_⟩
  · exact Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦
      minDigit_le_coordThreshold D (ht i) g hφ_ge k
  · rw [Filter.tendsto_atTop_atTop]
    intro B
    have hK : ∀ i : Fin m, ∃ K : ℕ+, ∀ k : ℕ+, K ≤ k → B ≤ coordThreshold D φ t g i k :=
      fun i ↦ (Filter.tendsto_atTop_atTop.mp (tendsto_coordThreshold D (ht i) g hφ_lim)) B
    choose K hK using hK
    refine ⟨Finset.univ.sup' Finset.univ_nonempty K, fun k hk ↦ ?_⟩
    exact Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦
      hK i k ((Finset.le_sup' K (Finset.mem_univ i)).trans hk)
  · rw [mem_slowlyGrowingDigitSet_iff] at hx
    rw [mem_weightedProductDigitSet_iff]
    refine ⟨hx.1, fun n ↦ ?_⟩
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr m.pos
    have hφ_pos : 0 < φ n := lt_of_lt_of_le (zero_lt_one.trans_le (one_le_productThreshold D t))
      (hφ_ge n)
    have hcoord_le : ∀ i : Fin m,
        (ifsDigit f x (g i n) : ℝ) ^ (t i) ≤ (φ n) ^ (1 / (m : ℝ)) := fun i ↦ by
      have hd_le : (ifsDigit f x (g i n) : ℝ) ≤ (φ n) ^ (1 / ((m : ℝ) * t i)) :=
        (hx.2 (g i n)).trans
          ((Finset.inf'_le (fun j : Fin m ↦ coordThreshold D φ t g j (g i n))
            (Finset.mem_univ i)).trans (coordThreshold_apply_le D (ht i) g hφ_ge n))
      have hrpow := Real.rpow_le_rpow (Nat.cast_nonneg _) hd_le (ht i).le
      rw [← Real.rpow_mul hφ_pos.le] at hrpow
      have hexp : 1 / ((m : ℝ) * t i) * t i = 1 / (m : ℝ) := by
        field_simp [hm_pos.ne', (ht i).ne']
      rwa [hexp] at hrpow
    have hprod_le : (∏ i : Fin m, (ifsDigit f x (g i n) : ℝ) ^ (t i)) ≤
        ∏ _ : Fin m, (φ n) ^ (1 / (m : ℝ)) :=
      Finset.prod_le_prod₀ (fun i _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) fun i _ ↦
        hcoord_le i
    refine hprod_le.trans_eq ?_
    rw [Finset.prod_const, Finset.card_fin, ← Real.rpow_natCast, ← Real.rpow_mul hφ_pos.le,
      one_div_mul_cancel hm_pos.ne', Real.rpow_one]

end ProductReduction

/-! ### Section 2: Regular Continued Fractions and `rcfIFS` Bridge -/

section RCFBridge

/-- Convert a `1`-indexed positive-integer sequence `a : ℕ+ → ℕ+` into a `0`-indexed natural-number
sequence sending `0` to `0` and `k ≥ 1` to `a k`. -/
def cfSeqOfPNat (a : ℕ+ → ℕ+) : ℕ → ℕ :=
  fun k ↦ if hk : 1 ≤ k then (a (⟨k, hk⟩ : ℕ+) : ℕ) else 0

/-- Function-level definitional unfolding of `Dynamics.cfSeqOfPNat`. -/
theorem cfSeqOfPNat_def (a : ℕ+ → ℕ+) :
    cfSeqOfPNat a = fun k ↦ if hk : 1 ≤ k then (a (⟨k, hk⟩ : ℕ+) : ℕ) else 0 := by
  rfl

/-- Pointwise evaluation of `Dynamics.cfSeqOfPNat`. -/
theorem cfSeqOfPNat_apply (a : ℕ+ → ℕ+) (k : ℕ) :
    cfSeqOfPNat a k = if hk : 1 ≤ k then (a (⟨k, hk⟩ : ℕ+) : ℕ) else 0 := by
  rfl

/-- At index `0`, `cfSeqOfPNat a 0 = 0`. -/
@[simp, grind =]
theorem cfSeqOfPNat_zero (a : ℕ+ → ℕ+) : cfSeqOfPNat a 0 = 0 := by
  rw [cfSeqOfPNat_apply]
  split_ifs with hk
  · omega
  · rfl

/-- On coerced positive integers `(n : ℕ)`, `cfSeqOfPNat a (n : ℕ) = (a n : ℕ)`. -/
@[simp, grind =]
theorem cfSeqOfPNat_coe (a : ℕ+ → ℕ+) (n : ℕ+) : cfSeqOfPNat a (n : ℕ) = (a n : ℕ) := by
  rw [cfSeqOfPNat_apply]
  split_ifs with hk
  · rfl
  · exact absurd n.pos hk

/-- On successors `k + 1`, `cfSeqOfPNat a (k + 1) = (a ⟨k + 1, Nat.succ_pos k⟩ : ℕ)`. -/
theorem cfSeqOfPNat_succ (a : ℕ+ → ℕ+) (k : ℕ) :
    cfSeqOfPNat a (k + 1) = (a ⟨k + 1, Nat.succ_pos k⟩ : ℕ) := by
  rw [cfSeqOfPNat_apply]
  split_ifs with hk
  · rfl
  · exact absurd (Nat.succ_pos k) hk

/-- Every positive-index entry `cfSeqOfPNat a k` (`1 ≤ k`) is at least `1`. -/
theorem one_le_cfSeqOfPNat (a : ℕ+ → ℕ+) : ∀ k : ℕ, 1 ≤ k → 1 ≤ cfSeqOfPNat a k := by
  intro k hk
  simp only [cfSeqOfPNat_apply, hk, ↓reduceDIte]
  exact (a (⟨k, hk⟩ : ℕ+)).pos

private lemma infEvalInt_congr (a₀ : ℤ) {a b : ℕ → ℕ} (h : ∀ k : ℕ, 1 ≤ k → a k = b k) :
    GenContFract.infEvalInt a₀ a = GenContFract.infEvalInt a₀ b := by
  rw [GenContFract.infEvalInt_def, GenContFract.infEvalInt_def]
  congr 1
  ext n
  rw [GenContFract.finEvalInt_def, GenContFract.finEvalInt_def]
  congr 1
  exact List.map_congr_left fun i _ ↦ h (i + 1) (Nat.succ_pos i)

private lemma infEvalInt_zero_cfSeqOfPNat_mem_Ioo (a : ℕ+ → ℕ+) :
    GenContFract.infEvalInt 0 (cfSeqOfPNat a) ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨GenContFract.infEvalInt_zero_pos (one_le_cfSeqOfPNat a),
    GenContFract.infEvalInt_zero_lt_one (one_le_cfSeqOfPNat a)⟩

private lemma infEvalInt_zero_cfSeqOfPNat_eq_ifsWord (n : ℕ) (a : ℕ+ → ℕ+) :
    GenContFract.infEvalInt 0 (cfSeqOfPNat a) =
      ifsWord rcfIFS (ifsPrefixWord a n)
        (GenContFract.infEvalInt 0
          (cfSeqOfPNat fun j ↦ a ⟨n + j.1, Nat.add_pos_right n j.2⟩)) := by
  induction n generalizing a with
  | zero =>
    rw [ifsPrefixWord_zero, ifsWord_nil, id_eq]
    refine infEvalInt_congr 0 fun k hk ↦ ?_
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [cfSeqOfPNat_succ, cfSeqOfPNat_succ]
    exact congrArg (fun p : ℕ+ ↦ (p : ℕ)) (congrArg a (Subtype.ext (Nat.zero_add (j + 1)).symm))
  | succ n ih =>
    let a' : ℕ+ → ℕ+ := fun k ↦ a (k + 1)
    have hstep := GenContFract.infEvalInt_zero_eq_gaussBranch (one_le_cfSeqOfPNat a)
    have htail : GenContFract.infEvalInt 0 (fun i ↦ cfSeqOfPNat a (i + 1)) =
        GenContFract.infEvalInt 0 (cfSeqOfPNat a') := by
      refine infEvalInt_congr 0 fun k hk ↦ ?_
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
      rw [cfSeqOfPNat_succ, cfSeqOfPNat_succ]
      exact congrArg (fun p : ℕ+ ↦ (p : ℕ)) (congrArg a (Subtype.ext rfl))
    have h1 : (cfSeqOfPNat a 1 : ℝ) = ((a 1 : ℕ) : ℝ) := by
      rw [cfSeqOfPNat_succ]
      rfl
    rw [hstep, htail, h1, ← rcfIFS_eq_gaussBranch, ih a', ifsPrefixWord_succ_cons, ifsWord_cons]
    refine congrArg (rcfIFS (a 1)) (congrArg (ifsWord rcfIFS (ifsPrefixWord a' n)) ?_)
    refine infEvalInt_congr 0 fun k hk ↦ ?_
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [cfSeqOfPNat_succ, cfSeqOfPNat_succ]
    refine congrArg (fun p : ℕ+ ↦ (p : ℕ)) (congrArg a (Subtype.ext ?_))
    change n + (j + 1) + 1 = n + 1 + (j + 1)
    omega

/-- Exact identity between the symbolic projection of `rcfIFS` and infinite continued-fraction
evaluation `GenContFract.infEvalInt 0 (cfSeqOfPNat a)`. -/
theorem ifsProj_rcfIFS (a : ℕ+ → ℕ+) :
    ifsProj rcfIFS a = GenContFract.infEvalInt 0 (cfSeqOfPNat a) := by
  refine IsInfiniteIFS.ifsProj_eq_of_forall_mem fun n ↦ ?_
  let tail : ℝ := GenContFract.infEvalInt 0
    (cfSeqOfPNat fun j ↦ a ⟨n + j.1, Nat.add_pos_right n j.2⟩)
  exact ⟨tail, Set.Ioo_subset_Icc_self (infEvalInt_zero_cfSeqOfPNat_mem_Ioo _),
    (infEvalInt_zero_cfSeqOfPNat_eq_ifsWord n a).symm⟩

/-- Global injectivity of `ifsProj rcfIFS` on `(ℕ+ → ℕ+)`. -/
theorem ifsProj_rcfIFS_injective : Function.Injective (ifsProj rcfIFS) := by
  intro a b hab
  rw [ifsProj_rcfIFS, ifsProj_rcfIFS] at hab
  ext n
  have hdig := congrArg (fun y ↦ GenContFract.cfDigit y (n : ℕ)) hab
  rw [GenContFract.cfDigit_infEvalInt_zero (one_le_cfSeqOfPNat a) n.pos,
    GenContFract.cfDigit_infEvalInt_zero (one_le_cfSeqOfPNat b) n.pos,
    cfSeqOfPNat_coe, cfSeqOfPNat_coe] at hdig
  exact PNat.coe_inj.mp hdig

/-- On any digit sequence `a : ℕ+ → ℕ+`, `ifsDigit rcfIFS (ifsProj rcfIFS a) = a`. -/
theorem ifsDigit_ifsProj_rcfIFS (a : ℕ+ → ℕ+) :
    ifsDigit rcfIFS (ifsProj rcfIFS a) = a :=
  ifsDigit_eq_of_unique rfl fun _ hb ↦ ifsProj_rcfIFS_injective hb

/-- Exact characterization of the attractor `ifsAttractor rcfIFS` as the irrationals in `(0, 1)`. -/
theorem ifsAttractor_rcfIFS :
    ifsAttractor rcfIFS = {x ∈ Set.Ioo (0 : ℝ) 1 | Irrational x} := by
  ext x
  rw [mem_ifsAttractor_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨a, rfl⟩
    rw [ifsProj_rcfIFS]
    exact ⟨infEvalInt_zero_cfSeqOfPNat_mem_Ioo a,
      GenContFract.irrational_infEvalInt 0 (one_le_cfSeqOfPNat a)⟩
  · rintro ⟨hx, hirr⟩
    have hx_Ico : x ∈ Set.Ico (0 : ℝ) 1 := Set.Ioo_subset_Ico_self hx
    have hd := (GenContFract.irrational_iff_forall_one_le_cfDigit hx_Ico).mp hirr
    let a : ℕ+ → ℕ+ := fun n ↦ ⟨GenContFract.cfDigit x (n : ℕ), hd (n : ℕ) n.pos⟩
    refine ⟨a, ?_⟩
    rw [ifsProj_rcfIFS]
    have hcongr : GenContFract.infEvalInt 0 (cfSeqOfPNat a) =
        GenContFract.infEvalInt 0 (GenContFract.cfDigit x) := by
      refine infEvalInt_congr 0 fun k hk ↦ ?_
      simp only [cfSeqOfPNat_apply, hk, ↓reduceDIte]
      rfl
    rw [hcongr]
    exact (GenContFract.eq_infEvalInt_of_one_le_cfDigit hx_Ico hd).symm

/-- For every irrational `x ∈ (0, 1)` and `n ∈ ℕ+`, the `rcfIFS` digit `ifsDigit rcfIFS x n`
coincides with `GenContFract.cfDigit x (n : ℕ)`. -/
theorem ifsDigit_rcfIFS {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hirr : Irrational x) (n : ℕ+) :
    (ifsDigit rcfIFS x n : ℕ) = GenContFract.cfDigit x (n : ℕ) := by
  have hx_attr : x ∈ ifsAttractor rcfIFS := by
    rw [ifsAttractor_rcfIFS]
    exact ⟨hx, hirr⟩
  have hproj : GenContFract.infEvalInt 0 (cfSeqOfPNat (ifsDigit rcfIFS x)) = x := by
    rw [← ifsProj_rcfIFS, ifsProj_ifsDigit hx_attr]
  conv_rhs => rw [← hproj]
  rw [GenContFract.cfDigit_infEvalInt_zero
    (one_le_cfSeqOfPNat (ifsDigit rcfIFS x)) n.pos, cfSeqOfPNat_coe]

private lemma tendsto_pnat_atTop_iff_coe (a : ℕ+ → ℕ+) :
    Filter.Tendsto a Filter.atTop Filter.atTop ↔
      Filter.Tendsto (fun n : ℕ+ ↦ (a n : ℕ)) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop, Filter.tendsto_atTop_atTop]
  refine ⟨fun h B ↦ ?_, fun h B ↦ ?_⟩
  · obtain ⟨N, hN⟩ := h ⟨max 1 B, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 B)⟩
    exact ⟨N, fun n hn ↦ (le_max_right 1 B).trans (hN n hn)⟩
  · obtain ⟨N, hN⟩ := h (B : ℕ)
    exact ⟨N, fun n hn ↦ hN n hn⟩

/-- Exact equality between Hirst's continued-fraction set `hirstSet D` and the divergent digit set
`divergentDigitSet rcfIFS D`. -/
theorem hirstSet_eq_divergentDigitSet_rcfIFS (D : Set ℕ+) :
    hirstSet D = divergentDigitSet rcfIFS D := by
  ext x
  rw [mem_hirstSet_iff, mem_divergentDigitSet_iff, ifsAttractor_rcfIFS]
  refine ⟨?_, ?_⟩
  · rintro ⟨hx, hirr, hD, htop⟩
    refine ⟨⟨hx, hirr⟩, fun n ↦ ?_, ?_⟩
    · obtain ⟨d, hdD, hdeq⟩ := hD n
      have hcoe : (ifsDigit rcfIFS x n : ℕ) = (d : ℕ) :=
        (ifsDigit_rcfIFS hx hirr n).trans hdeq
      exact PNat.coe_inj.mp hcoe ▸ hdD
    · rw [tendsto_pnat_atTop_iff_coe]
      exact htop.congr fun n ↦ (ifsDigit_rcfIFS hx hirr n).symm
  · rintro ⟨⟨hx, hirr⟩, hD, htop⟩
    refine ⟨hx, hirr, fun n ↦ ⟨ifsDigit rcfIFS x n, hD n, (ifsDigit_rcfIFS hx hirr n).symm⟩, ?_⟩
    rw [tendsto_pnat_atTop_iff_coe] at htop
    exact htop.congr fun n ↦ ifsDigit_rcfIFS hx hirr n

/-- Exact equality between Hirst's restricted growth set
`{x ∈ hirstSet D | ∀ n : ℕ+, (GenContFract.cfDigit x (n : ℕ) : ℝ) ≤ φ n}` and
`slowlyGrowingDigitSet rcfIFS D φ`. -/
theorem hirstSlowlyGrowingSet_eq_slowlyGrowingDigitSet_rcfIFS (D : Set ℕ+) (φ : ℕ+ → ℝ) :
    {x ∈ hirstSet D | ∀ n : ℕ+, (GenContFract.cfDigit x (n : ℕ) : ℝ) ≤ φ n} =
      slowlyGrowingDigitSet rcfIFS D φ := by
  ext x
  rw [Set.mem_ofPred_eq, mem_slowlyGrowingDigitSet_iff, hirstSet_eq_divergentDigitSet_rcfIFS D]
  refine and_congr_right fun hdiv ↦ ?_
  have hx_attr : x ∈ ifsAttractor rcfIFS := divergentDigitSet_subset_ifsAttractor rcfIFS D hdiv
  rw [ifsAttractor_rcfIFS] at hx_attr
  obtain ⟨hx, hirr⟩ := hx_attr
  refine forall_congr' fun n ↦ ?_
  have hcast : ((ifsDigit rcfIFS x n : ℕ) : ℝ) = (GenContFract.cfDigit x (n : ℕ) : ℝ) :=
    congrArg (Nat.cast : ℕ → ℝ) (ifsDigit_rcfIFS hx hirr n)
  rw [show (ifsDigit rcfIFS x n : ℝ) = ((ifsDigit rcfIFS x n : ℕ) : ℝ) from rfl, hcast]

end RCFBridge

/-! ### Section 3: Non-Vacuity Witnesses -/

section Witnesses

/-- Non-vacuity witness on regular continued fractions and weighted-product reduction:
1. `(√5 - 1) / 2` lies in `ifsAttractor rcfIFS` with constant digit sequence `1` (hence outside
   `hirstSet Set.univ`).
2. `ifsProj rcfIFS id` belongs to `hirstSet Set.univ`, `divergentDigitSet rcfIFS Set.univ`, and
   `weightedProductDigitSet rcfIFS Set.univ (fun n ↦ (n : ℝ) ^ 2) (fun _ : Fin (2 : ℕ+) ↦ 1)
   (fun _ n ↦ n)`.
3. Applying `exists_slowlyGrowing_subset_weightedProductDigitSet` on these parameters yields a
   threshold `ζ` whose `slowlyGrowingDigitSet rcfIFS Set.univ ζ` is nonempty and contained in the
   weighted-product set. -/
theorem rcfIFS_bridge_witness :
    let m : ℕ+ := 2
    let φ : ℕ+ → ℝ := fun n ↦ (n : ℝ) ^ 2
    let t : Fin m → ℝ := fun _ ↦ 1
    let g : Fin m → ℕ+ → ℕ+ := fun _ n ↦ n
    (√5 - 1) / 2 ∈ ifsAttractor rcfIFS ∧
      ifsDigit rcfIFS ((√5 - 1) / 2) = (fun _ ↦ 1) ∧
      (√5 - 1) / 2 ∉ hirstSet Set.univ ∧
      ifsProj rcfIFS id ∈ hirstSet Set.univ ∧
      ifsProj rcfIFS id ∈ weightedProductDigitSet rcfIFS Set.univ φ t g ∧
      ∃ ζ : ℕ+ → ℝ,
        (∀ k : ℕ+, (minDigit Set.univ : ℝ) ≤ ζ k) ∧
          Filter.Tendsto ζ Filter.atTop Filter.atTop ∧
          slowlyGrowingDigitSet rcfIFS Set.univ ζ ⊆
            weightedProductDigitSet rcfIFS Set.univ φ t g ∧
          (slowlyGrowingDigitSet rcfIFS Set.univ ζ).Nonempty := by
  intro m φ t g
  have hphi_ge : ∀ n : ℕ+, productThreshold Set.univ t ≤ φ n := fun n ↦ by
    rw [show t = fun _ : Fin m ↦ (1 : ℝ) from rfl, productThreshold_const_one, minDigit_univ,
      PNat.one_coe, Nat.cast_one, one_pow]
    have hn : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (one_le : (1 : ℕ+) ≤ n)
    exact one_le_pow₀ hn
  have hphi_lim : Filter.Tendsto φ Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro B
    refine ⟨⟨max 1 ⌈max B 0⌉₊, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)⟩, fun n hn ↦ ?_⟩
    have hB : B ≤ (n : ℝ) := by
      have h1 : B ≤ max B 0 := le_max_left B 0
      have h2 : max B 0 ≤ (⌈max B 0⌉₊ : ℝ) := Nat.le_ceil _
      have h3 : (⌈max B 0⌉₊ : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (le_trans (le_max_right 1 ⌈max B 0⌉₊) hn)
      exact h1.trans (h2.trans h3)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (one_le : (1 : ℕ+) ≤ n)
    exact hB.trans (le_self_pow₀ hn1 (by decide))
  obtain ⟨ζ, hζ_ge, hζ_lim, hζ_sub⟩ := exists_slowlyGrowing_subset_weightedProductDigitSet
    rcfIFS Set.univ (fun _ ↦ zero_lt_one) g hphi_ge hphi_lim
  have hgold_proj : ifsProj rcfIFS (fun _ : ℕ+ ↦ 1) = (√5 - 1) / 2 := by
    rw [ifsProj_rcfIFS]
    have hcongr : GenContFract.infEvalInt 0 (cfSeqOfPNat fun _ : ℕ+ ↦ 1) =
        GenContFract.infEvalInt 0 (fun _ : ℕ ↦ 1) :=
      infEvalInt_congr 0 fun k hk ↦ by
        simp only [cfSeqOfPNat_apply, hk, ↓reduceDIte]
        rfl
    rw [hcongr, GenContFract.golden_ratio_infEval_witness.1]
  have hgold_dig : ifsDigit rcfIFS ((√5 - 1) / 2) = (fun _ ↦ 1) := by
    rw [← hgold_proj, ifsDigit_ifsProj_rcfIFS]
  have hgold_not : (√5 - 1) / 2 ∉ hirstSet Set.univ := by
    rw [hirstSet_eq_divergentDigitSet_rcfIFS, mem_divergentDigitSet_iff, hgold_dig]
    rintro ⟨-, -, htop⟩
    obtain ⟨N, hN⟩ := (Filter.tendsto_atTop_atTop.mp htop) (2 : ℕ+)
    exact absurd (hN N le_rfl) (by decide)
  have hid_div : ifsProj rcfIFS id ∈ divergentDigitSet rcfIFS Set.univ := by
    rw [mem_divergentDigitSet_iff, ifsDigit_ifsProj_rcfIFS]
    refine ⟨ifsProj_mem_ifsAttractor rcfIFS id, fun _ ↦ trivial, Filter.tendsto_id⟩
  have hid_prod : ifsProj rcfIFS id ∈ weightedProductDigitSet rcfIFS Set.univ φ t g := by
    rw [mem_weightedProductDigitSet_iff, ifsDigit_ifsProj_rcfIFS]
    refine ⟨hid_div, fun n ↦ ?_⟩
    simp only [t, g, φ, Real.rpow_one, Finset.prod_const, id_eq]
    rw [Finset.card_fin]
    exact le_rfl
  let b : ℕ+ → ℕ+ := fun k ↦
    ⟨min (k : ℕ) ⌊ζ k⌋₊, lt_min k.pos (Nat.floor_pos.mpr (by simpa using hζ_ge k))⟩
  have hb_top : Filter.Tendsto b Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro M
    obtain ⟨N, hN⟩ := (Filter.tendsto_atTop_atTop.mp hζ_lim) ((M : ℕ) : ℝ)
    refine ⟨max M N, fun k hk ↦ ?_⟩
    have hkM : (M : ℕ) ≤ (k : ℕ) := (le_max_left M N).trans hk
    have hkζ : (M : ℕ) ≤ ⌊ζ k⌋₊ := Nat.le_floor (hN k ((le_max_right M N).trans hk))
    exact le_min hkM hkζ
  have hb_mem : ifsProj rcfIFS b ∈ slowlyGrowingDigitSet rcfIFS Set.univ ζ := by
    rw [mem_slowlyGrowingDigitSet_iff, mem_divergentDigitSet_iff, ifsDigit_ifsProj_rcfIFS]
    refine ⟨⟨ifsProj_mem_ifsAttractor rcfIFS b, fun _ ↦ trivial, hb_top⟩, fun k ↦ ?_⟩
    have h1 : (b k : ℝ) ≤ (⌊ζ k⌋₊ : ℝ) := by exact_mod_cast min_le_right (k : ℕ) ⌊ζ k⌋₊
    have h2 : (⌊ζ k⌋₊ : ℝ) ≤ ζ k := Nat.floor_le (by
      have hge := hζ_ge k
      simp only [minDigit_univ, PNat.one_coe, Nat.cast_one] at hge
      linarith)
    exact h1.trans h2
  refine ⟨hgold_proj ▸ ifsProj_mem_ifsAttractor rcfIFS _, hgold_dig, hgold_not, ?_, hid_prod,
    ζ, hζ_ge, hζ_lim, hζ_sub, ⟨ifsProj rcfIFS b, hb_mem⟩⟩
  rwa [hirstSet_eq_divergentDigitSet_rcfIFS]

end Witnesses

end Dynamics
