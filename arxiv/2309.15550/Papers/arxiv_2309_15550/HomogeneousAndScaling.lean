module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasudevarao Allu, Himadri Halder, Subhadip
   Pal, "Arithmetic Bohr radius for the Minkowski space", arXiv:2309.15550,
   https://arxiv.org/abs/2309.15550, DOI: https://doi.org/10.1515/forum-2023-0425. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeveralComplexVariables.BohrRadius.CaratheodoryBounds

import PaperLib.Analysis.Complex.PositiveRealPart

/-!
# Homogeneous Polynomial Comparison, Scaling Laws, and General Domain Lower Bound

This module formalizes the foundational results of Allu, Halder, and Pal
(`arXiv:2309.15550v3`, Sections 1--2) relating the arithmetic Bohr radius $A_p(\mathcal{B}(\Omega))$
of the Carathéodory class on a complete Reinhardt domain $\Omega \subseteq \mathbb{C}^n$ to the
$m$-homogeneous Carathéodory classes $\mathcal{P}^m(\Omega)$ and the $p$-powered Bohr radius
$H^n_p(\Omega)$.

## Main declarations

* `Papers.«arxiv-2309.15550».das_polydisc_poweredBohrRadius_of_two_le`: Das's polydisc evaluation
  $H^n_p(B_{\ell^n_\infty}) = ((2^p - 1) / (2^{p+1} - 1))^{1/p}$ for $n > 1$ and $p \ge 2$.
* `Papers.«arxiv-2309.15550».arithmeticBohrRadius_le_iUnion_homogCaratheodoryClass`,
  `Papers.«arxiv-2309.15550».one_div_two_pow_add_one_rpow_mul_iUnion_homogCaratheodoryClass_le`,
  `Papers.«arxiv-2309.15550».arithmeticBohrRadius_one_iUnion_homog_bounds`: upper bound and sharp
  $(2^p + 1)^{-1/p}$ lower bound comparing $A_p(\mathcal{B}(\Omega))$ with
  $A_p(\bigcup_{m=1}^\infty \mathcal{P}^m(\Omega))$, specializing to the exact factor $1/3$ at
  $p = 1$.
* `Papers.«arxiv-2309.15550».prop_2_1_proof_step_counterexample`: disproof on $\mathbb{D}$ at
  $p = 2$ of the intermediate inequality $\sum_{|\alpha|=m} |c_\alpha(f) r^\alpha|^p \le 2^p - 1$
  used in the proof of Proposition 2.1.
* `Papers.«arxiv-2309.15550».remark_reinhardtScaling_smul`,
  `Papers.«arxiv-2309.15550».remark_arithmeticBohrRadius_smul`,
  `Papers.«arxiv-2309.15550».remark_arithmeticBohrRadius_mono`: scaling and monotonicity remarks.
* `Papers.«arxiv-2309.15550».arithmeticBohrRadius_ge_reinhardtScaling_mul_poweredBohrRadius`:
  general lower bound $A_p(\Omega) \ge (S(\Omega, B_{\ell^n_1}) / n) H^n_p(\Omega)$ on bounded
  nonempty open complete Reinhardt sets.

## Source correspondence

In `AHP-Bohr-02.tex` (`arXiv:2309.15550v3`):

* `\label{das-thm-2023}` (Theorem 1.1, $p \ge 2$ case): `das_polydisc_poweredBohrRadius_of_two_le`.
* `\label{Pal-Vasu-P4-prop-2.1}` (Proposition 2.1):
  `arithmeticBohrRadius_le_iUnion_homogCaratheodoryClass`,
  `one_div_two_pow_add_one_rpow_mul_iUnion_homogCaratheodoryClass_le`,
  `arithmeticBohrRadius_one_iUnion_homog_bounds`, `prop_2_1_proof_step_counterexample`.
* Remark 2.1 and Section 2 monotonicity/scaling: `remark_reinhardtScaling_smul`,
  `remark_arithmeticBohrRadius_smul`, `remark_arithmeticBohrRadius_mono`.
* `\label{Pal-Vasu-P4-lem-2.1}` (Lemma 2.4):
  `arithmeticBohrRadius_ge_reinhardtScaling_mul_poweredBohrRadius`.
-/

public section

open Complex Filter Metric Set Topology
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2309_15550

/-! ### Background Polydisc Evaluation for $p \ge 2$ -/

/-- Das's polydisc evaluation (`\label{das-thm-2023}`, regime `p ∈ [2, ∞)`): for every `n > 1`
and `2 ≤ p`, `H^n_p(B_{\ell^n_\infty}) = ((2^p - 1) / (2^{p+1} - 1))^{1/p}`. -/
theorem das_polydisc_poweredBohrRadius_of_two_le {n : ℕ} (hn : 1 < n) {p : ℝ} (hp : 2 ≤ p) :
    poweredBohrRadius p (lpUnitBall ⊤ n) =
      ENNReal.ofReal (((2 ^ p - 1) / (2 ^ (p + 1) - 1)) ^ (1 / p)) :=
  poweredBohrRadius_lpUnitBall_of_two_le (Nat.le_of_lt hn) le_top hp

/-! ### Proposition 2.1: Homogeneous Polynomial Comparison -/

/-- Upper bound in Proposition 2.1 (`\label{Pal-Vasu-P4-prop-2.1}`): since every $m$-homogeneous
Carathéodory polynomial belongs to `caratheodoryClass Ω`,
`A_p(ℬ(Ω)) ≤ A_p(⋃_{m=1}^∞ 𝒫^m(Ω))`. -/
theorem arithmeticBohrRadius_le_iUnion_homogCaratheodoryClass {n : ℕ} (p : ℝ)
    (Ω : Set (Fin n → ℂ)) :
    arithmeticBohrRadius p Ω ≤
      arithmeticBohrRadiusClass p (⋃ m : ℕ, homogCaratheodoryClass Ω (m + 1)) := by
  rw [arithmeticBohrRadius_def]
  exact arithmeticBohrRadiusClass_anti p
    (iUnion_subset fun m ↦ homogCaratheodoryClass_subset_caratheodoryClass Ω (m + 1))

private lemma hasSum_ofReal_geometric_mul {c q : ℝ} (hc : 0 ≤ c) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    HasSum (fun m : ℕ ↦ ENNReal.ofReal (c * q ^ (m + 1)))
      (ENNReal.ofReal (c * (q / (1 - q)))) := by
  have h1 : HasSum (fun m : ℕ ↦ c * (q ^ m * q)) (c * ((1 - q)⁻¹ * q)) :=
    ((hasSum_geometric_of_lt_one hq0 hq1).mul_right q).mul_left c
  have h2 : HasSum (fun m : ℕ ↦ c * q ^ (m + 1)) (c * (q / (1 - q))) := by
    convert h1 using 1
    · ext m; rw [pow_succ]
    · rw [div_eq_inv_mul]
  have hts : (∑' m : ℕ, ENNReal.ofReal (c * q ^ (m + 1))) =
      ENNReal.ofReal (c * (q / (1 - q))) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ mul_nonneg hc (pow_nonneg hq0 _)) h2.summable,
      h2.tsum_eq]
  rw [← hts]
  exact CompleteLattice.summable.hasSum

private lemma holomorphicTaylorCoeff_homogTaylorPoly_of_sum_eq {n : ℕ} (f : (Fin n → ℂ) → ℂ)
    (m : ℕ) {α : Fin n → ℕ} (hα : ∑ j, α j = m) :
    holomorphicTaylorCoeff (homogTaylorPoly f m) 0 α = holomorphicTaylorCoeff f 0 α := by
  classical
  let P : MvPolynomial (Fin n) ℂ :=
    ∑ β ∈ Finset.Nat.antidiagonalTuple n m,
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm β) (holomorphicTaylorCoeff f 0 β)
  have hP_eval (z : Fin n → ℂ) : homogTaylorPoly f m z = MvPolynomial.eval z P := by
    rw [homogTaylorPoly_def]
    simp only [P, map_sum, MvPolynomial.eval_monomial]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    congr 1; rw [Finsupp.prod]; symm
    refine Finset.prod_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
    have h0 : β j = 0 := by simpa using Finsupp.notMem_support_iff.mp hj
    simp [h0]
  rw [funext hP_eval, holomorphicTaylorCoeff_mvPolynomial_eval]
  simp only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single α]
  · simp
  · intro β _ hβα
    have hne : Finsupp.equivFunOnFinite.symm β ≠ Finsupp.equivFunOnFinite.symm α :=
      fun h ↦ hβα (Equiv.injective Finsupp.equivFunOnFinite.symm h)
    simp [hne]
  · intro hnot
    exact absurd (Finset.Nat.mem_antidiagonalTuple.mpr hα) hnot

private lemma homog_coeff_sum_bound_of_mem_iUnion {n : ℕ} {Ω : Set (Fin n → ℂ)}
    (hΩ_open : IsOpen Ω) (hΩ_comp : IsCompleteReinhardt Ω) {p : ℝ} (hp : 0 < p)
    {r : Fin n → ℝ}
    (hadm : ∀ g ∈ ⋃ m : ℕ, homogCaratheodoryClass Ω (m + 1), poweredBohrSum p g r ≤ 1)
    {f : (Fin n → ℂ) → ℂ} (hf : f ∈ caratheodoryClass Ω) (m : ℕ) :
    (∑ α ∈ Finset.Nat.antidiagonalTuple n (m + 1),
      (ENNReal.ofReal (‖holomorphicTaylorCoeff f 0 α‖ * ∏ j, |r j| ^ α j)) ^ p) ≤
      ENNReal.ofReal (2 ^ p * (2 ^ p - 1)) := by
  let g : (Fin n → ℂ) → ℂ := fun z ↦ 1 + (1 / 2 : ℂ) * homogTaylorPoly f (m + 1) z
  have hg_mem : g ∈ homogCaratheodoryClass Ω (m + 1) :=
    one_add_half_homogTaylorPoly_mem_homogCaratheodoryClass hΩ_open hΩ_comp hf (Nat.succ_pos m)
  have hbound := hadm g (mem_iUnion.mpr ⟨m, hg_mem⟩)
  rw [poweredBohrSum_le_one_iff hp] at hbound
  have hg0 : g 0 = 1 := (mem_caratheodoryClass_iff.mp
    (mem_homogCaratheodoryClass_iff.mp hg_mem).1).2.2
  simp only [holomorphicTaylorCoeff_zero, hg0, norm_one, ENNReal.ofReal_one,
    ENNReal.one_rpow] at hbound
  have hle_2p :
      1 + (∑ α ∈ Finset.Nat.antidiagonalTuple n (m + 1),
        (ENNReal.ofReal (‖holomorphicTaylorCoeff g 0 α‖ * ∏ j, |r j| ^ α j)) ^ p) ≤
        (2 : ℝ≥0∞) ^ p :=
    (add_le_add_right (le_tsum (fun k : ℕ ↦
      ∑ α ∈ Finset.Nat.antidiagonalTuple n (k + 1),
        (ENNReal.ofReal (‖holomorphicTaylorCoeff g 0 α‖ * ∏ j, |r j| ^ α j)) ^ p) m) 1).trans
      hbound
  obtain ⟨P, _, hP_eval⟩ := homogTaylorPoly_eq_mvPolynomial_eval f (m + 1)
  have hcoeff_g (α : Fin n → ℕ) (hα : α ∈ Finset.Nat.antidiagonalTuple n (m + 1)) :
      holomorphicTaylorCoeff g 0 α = (1 / 2 : ℂ) * holomorphicTaylorCoeff f 0 α := by
    have hm_sum := Finset.Nat.mem_antidiagonalTuple.mp hα
    have hdeg_ne : Finsupp.equivFunOnFinite.symm α ≠ 0 := by
      intro h0
      have hα0 : α = 0 := by ext j; simpa using DFunLike.congr_fun h0 j
      subst hα0; simp at hm_sum
    have heq_poly : g = fun z ↦ MvPolynomial.eval z (1 + MvPolynomial.C (1 / 2 : ℂ) * P) := by
      ext z; simp [g, hP_eval z]
    rw [heq_poly, holomorphicTaylorCoeff_mvPolynomial_eval,
      AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
      MvPolynomial.coeff_one, ite_eq_right (fun h ↦ absurd h hdeg_ne.symm),
      MvPolynomial.coeff_C_mul, zero_add,
      ← holomorphicTaylorCoeff_mvPolynomial_eval P α, ← funext hP_eval,
      holomorphicTaylorCoeff_homogTaylorPoly_of_sum_eq f (m + 1) hm_sum]
  have h2p_gt : 1 < (2 : ℝ) ^ p := Real.one_lt_rpow (by norm_num) hp
  have hterm_eq (α : Fin n → ℕ) (hα : α ∈ Finset.Nat.antidiagonalTuple n (m + 1)) :
      (ENNReal.ofReal (‖holomorphicTaylorCoeff g 0 α‖ * ∏ j, |r j| ^ α j)) ^ p =
        ENNReal.ofReal ((2 : ℝ) ^ (-p) *
          (‖holomorphicTaylorCoeff f 0 α‖ * ∏ j, |r j| ^ α j) ^ p) := by
    rw [hcoeff_g α hα, norm_mul, norm_div, norm_one, RCLike.norm_ofNat, mul_assoc]
    have hnonneg : 0 ≤ ‖holomorphicTaylorCoeff f 0 α‖ * ∏ j, |r j| ^ α j :=
      mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (abs_nonneg _) _)
    rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (by positivity) hnonneg) hp.le,
      Real.mul_rpow (by positivity) hnonneg, one_div, Real.inv_rpow zero_le_two,
      ← Real.rpow_neg zero_le_two]
  rw [Finset.sum_congr rfl hterm_eq,
    ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one
      (Finset.sum_nonneg fun _ _ ↦ by positivity),
    ← ENNReal.ofReal_ofNat, ENNReal.ofReal_rpow_of_pos zero_lt_two,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle_2p
  rw [← Finset.mul_sum] at hle_2p
  have hsum_real :
      (∑ α ∈ Finset.Nat.antidiagonalTuple n (m + 1),
        (‖holomorphicTaylorCoeff f 0 α‖ * ∏ j, |r j| ^ α j) ^ p) ≤
        2 ^ p * (2 ^ p - 1) := by
    have h1 : (2 : ℝ) ^ (-p) *
        ∑ α ∈ Finset.Nat.antidiagonalTuple n (m + 1),
          (‖holomorphicTaylorCoeff f 0 α‖ * ∏ j, |r j| ^ α j) ^ p ≤
        (2 : ℝ) ^ p - 1 := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg zero_le_two p)
    rw [← mul_assoc, ← Real.rpow_add zero_lt_two, add_neg_cancel, Real.rpow_zero, one_mul] at h2
    exact h2
  have hterm_lhs (α : Fin n → ℕ) :
      (ENNReal.ofReal (‖holomorphicTaylorCoeff f 0 α‖ * ∏ j, |r j| ^ α j)) ^ p =
        ENNReal.ofReal ((‖holomorphicTaylorCoeff f 0 α‖ * ∏ j, |r j| ^ α j) ^ p) :=
    ENNReal.ofReal_rpow_of_nonneg
      (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (abs_nonneg _) _)) hp.le
  rw [Finset.sum_congr rfl fun α _ ↦ hterm_lhs α,
    ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
  exact ENNReal.ofReal_le_ofReal hsum_real

/-- Sharp homogeneous-polynomial lower bound for Proposition 2.1 (`\label{Pal-Vasu-P4-prop-2.1}`):
for any nonempty open complete Reinhardt set `Ω ⊆ Fin n → ℂ` and `0 < p`,
`(2^p + 1)^{-1/p} A_p(⋃_{m=1}^∞ 𝒫^m(Ω)) ≤ A_p(ℬ(Ω))`. -/
theorem one_div_two_pow_add_one_rpow_mul_iUnion_homogCaratheodoryClass_le {n : ℕ}
    {Ω : Set (Fin n → ℂ)} (hΩ_open : IsOpen Ω) (hΩ_comp : IsCompleteReinhardt Ω)
    {p : ℝ} (hp : 0 < p) :
    ENNReal.ofReal (((2 : ℝ) ^ p + 1) ^ (-(1 / p))) *
        arithmeticBohrRadiusClass p (⋃ m : ℕ, homogCaratheodoryClass Ω (m + 1)) ≤
      arithmeticBohrRadius p Ω := by
  have h2p_pos : 0 < (2 : ℝ) ^ p := Real.rpow_pos_of_pos zero_lt_two p
  have h2p_gt : 1 < (2 : ℝ) ^ p := Real.one_lt_rpow (by norm_num) hp
  have hbase_pos : 0 < (2 : ℝ) ^ p + 1 := by linarith
  set lam : ℝ := ((2 : ℝ) ^ p + 1) ^ (-(1 / p))
  have hlam_pos : 0 < lam := Real.rpow_pos_of_pos hbase_pos _
  have hlam_pow : lam ^ p = ((2 : ℝ) ^ p + 1)⁻¹ := by
    dsimp [lam]
    rw [← Real.rpow_mul hbase_pos.le, neg_mul, one_div_mul_cancel hp.ne', Real.rpow_neg_one]
  rw [arithmeticBohrRadius_def, arithmeticBohrRadiusClass_def, arithmeticBohrRadiusClass_def,
    ENNReal.mul_sSup]
  refine iSup₂_le ?_; rintro _ ⟨r, hr₀, rfl, hadm⟩
  let r' : Fin n → ℝ := lam • r
  have hr'₀ (j : Fin n) : 0 ≤ r' j := mul_nonneg hlam_pos.le (hr₀ j)
  have hadm' : ∀ f ∈ caratheodoryClass Ω, poweredBohrSum p f r' ≤ 1 := fun f hf ↦ by
    rw [poweredBohrSum_le_one_iff hp]
    have hf0 : f 0 = 1 := (mem_caratheodoryClass_iff.mp hf).2.2
    simp only [holomorphicTaylorCoeff_zero, hf0, norm_one, ENNReal.ofReal_one, ENNReal.one_rpow]
    have hm_bound (m : ℕ) :
        (∑ α ∈ Finset.Nat.antidiagonalTuple n (m + 1),
          (ENNReal.ofReal (‖holomorphicTaylorCoeff f 0 α‖ * ∏ j, |r' j| ^ α j)) ^ p) ≤
          ENNReal.ofReal ((2 ^ p * (2 ^ p - 1)) * (((2 : ℝ) ^ p + 1)⁻¹) ^ (m + 1)) := by
      have hterm (α : Fin n → ℕ) (hα : α ∈ Finset.Nat.antidiagonalTuple n (m + 1)) :
          (ENNReal.ofReal (‖holomorphicTaylorCoeff f 0 α‖ * ∏ j, |r' j| ^ α j)) ^ p =
            ENNReal.ofReal ((((2 : ℝ) ^ p + 1)⁻¹) ^ (m + 1)) *
              (ENNReal.ofReal (‖holomorphicTaylorCoeff f 0 α‖ * ∏ j, |r j| ^ α j)) ^ p := by
        have hm_sum := Finset.Nat.mem_antidiagonalTuple.mp hα
        have hprod : (∏ j : Fin n, |r' j| ^ α j) = lam ^ (m + 1) * ∏ j : Fin n, |r j| ^ α j := by
          calc
            (∏ j : Fin n, |r' j| ^ α j)
                = ∏ j : Fin n, (lam ^ α j * |r j| ^ α j) :=
                  Finset.prod_congr rfl fun j _ ↦ by
                    dsimp only [r']
                    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hlam_pos, mul_pow]
            _ = (∏ j : Fin n, lam ^ α j) * ∏ j : Fin n, |r j| ^ α j := Finset.prod_mul_distrib
            _ = lam ^ (m + 1) * ∏ j : Fin n, |r j| ^ α j := by
                  rw [Finset.prod_pow_eq_pow_sum, hm_sum]
        have hnonneg : 0 ≤ ‖holomorphicTaylorCoeff f 0 α‖ * ∏ j, |r j| ^ α j :=
          mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (abs_nonneg _) _)
        rw [hprod, ← mul_assoc, mul_comm _ (lam ^ (m + 1)), mul_assoc,
          ENNReal.ofReal_mul (pow_nonneg hlam_pos.le _),
          ENNReal.mul_rpow_of_nonneg _ _ hp.le,
          ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hlam_pos.le _) hp.le,
          ← Real.rpow_natCast lam (m + 1), ← Real.rpow_mul hlam_pos.le,
          mul_comm ((m + 1 : ℕ) : ℝ) p, Real.rpow_mul hlam_pos.le, Real.rpow_natCast, hlam_pow]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
        ENNReal.ofReal_mul (by positivity)]
      exact (mul_le_mul_of_nonneg_left
        (homog_coeff_sum_bound_of_mem_iUnion hΩ_open hΩ_comp hp hadm hf m) bot_le).trans_eq
        (mul_comm _ _)
    have hq0 : 0 ≤ ((2 : ℝ) ^ p + 1)⁻¹ := inv_nonneg.mpr hbase_pos.le
    have hq1 : ((2 : ℝ) ^ p + 1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    have hgeom_val :
        (2 ^ p * (2 ^ p - 1)) * (((2 : ℝ) ^ p + 1)⁻¹ / (1 - ((2 : ℝ) ^ p + 1)⁻¹)) =
          (2 : ℝ) ^ p - 1 := by
      have hne1 : (2 : ℝ) ^ p + 1 ≠ 0 := hbase_pos.ne'
      have hne2 : (2 : ℝ) ^ p ≠ 0 := h2p_pos.ne'
      field_simp [hne1, hne2]; ring
    have h2p_pow_eq : (2 : ℝ≥0∞) ^ p = ENNReal.ofReal ((2 : ℝ) ^ p) := by
      rw [← ENNReal.ofReal_ofNat, ENNReal.ofReal_rpow_of_pos zero_lt_two]
    calc
      1 + (∑' m : ℕ, ∑ α ∈ Finset.Nat.antidiagonalTuple n (m + 1),
            (ENNReal.ofReal (‖holomorphicTaylorCoeff f 0 α‖ * ∏ j, |r' j| ^ α j)) ^ p)
          ≤ ENNReal.ofReal 1 + ENNReal.ofReal ((2 : ℝ) ^ p - 1) := by
            rw [ENNReal.ofReal_one]
            exact add_le_add_right ((tsum_le_tsum hm_bound).trans_eq
              ((hasSum_ofReal_geometric_mul (by positivity) hq0 hq1).tsum_eq.trans
                (by rw [hgeom_val]))) _
      _ = (2 : ℝ≥0∞) ^ p := by
            rw [← ENNReal.ofReal_add zero_le_one (sub_nonneg.mpr h2p_gt.le),
              add_sub_cancel, h2p_pow_eq]
  have hsum_eq : ENNReal.ofReal lam * ENNReal.ofReal ((∑ j, r j) / n) =
      ENNReal.ofReal ((∑ j, r' j) / n) := by
    rw [← ENNReal.ofReal_mul hlam_pos.le]
    simp [r', ← Finset.mul_sum, mul_div_assoc]
  rw [hsum_eq]
  exact le_sSup ⟨r', hr'₀, rfl, hadm'⟩

/-- Exact `p = 1` specialization of Proposition 2.1 (`\label{Pal-Vasu-P4-prop-2.1}`):
`(1 / 3) A_1(⋃_{m=1}^∞ 𝒫^m(Ω)) ≤ A_1(ℬ(Ω)) ≤ A_1(⋃_{m=1}^∞ 𝒫^m(Ω))`. -/
theorem arithmeticBohrRadius_one_iUnion_homog_bounds {n : ℕ} {Ω : Set (Fin n → ℂ)}
    (hΩ_open : IsOpen Ω) (hΩ_comp : IsCompleteReinhardt Ω) :
    ENNReal.ofReal (1 / 3 : ℝ) *
        arithmeticBohrRadiusClass 1 (⋃ m : ℕ, homogCaratheodoryClass Ω (m + 1)) ≤
      arithmeticBohrRadius 1 Ω ∧
      arithmeticBohrRadius 1 Ω ≤
        arithmeticBohrRadiusClass 1 (⋃ m : ℕ, homogCaratheodoryClass Ω (m + 1)) := by
  refine ⟨?_, arithmeticBohrRadius_le_iUnion_homogCaratheodoryClass 1 Ω⟩
  have h := one_div_two_pow_add_one_rpow_mul_iUnion_homogCaratheodoryClass_le
    hΩ_open hΩ_comp zero_lt_one
  have hconst : ((2 : ℝ) ^ (1 : ℝ) + 1) ^ (-(1 / (1 : ℝ))) = (1 / 3 : ℝ) := by norm_num
  rwa [hconst] at h

/-- Disproof on the open unit disc `𝔻 = lpUnitBall ⊤ 1` at `p = 2` and degree `m = 1` of the
intermediate bound `∑_{|α|=m} |c_α(f) r^α|^p ≤ 2^p - 1` asserted in the proof of Proposition 2.1
(`AHP-Bohr-02.tex`, Section 3): for `f(z) = (1 + z_0) / (1 - z_0) ∈ ℬ(𝔻)` and `r = ![1]`, the
`m = 1` squared modulus sum equals `4 > 3 = 2^2 - 1`. -/
theorem prop_2_1_proof_step_counterexample :
    ∃ f ∈ caratheodoryClass (lpUnitBall ⊤ 1),
      (4 : ℝ) = ∑ α ∈ Finset.Nat.antidiagonalTuple 1 1,
        (‖holomorphicTaylorCoeff f 0 α‖ * ∏ j, |(![(1 : ℝ)] : Fin 1 → ℝ) j| ^ α j) ^ (2 : ℝ) ∧
      (2 : ℝ) ^ (2 : ℝ) - 1 < (4 : ℝ) := by
  let f : (Fin 1 → ℂ) → ℂ := fun z ↦ (z 0).cayleyCaratheodoryKernel
  have hmaps : MapsTo (fun z : Fin 1 → ℂ ↦ z 0) (lpUnitBall ⊤ 1) (ball (0 : ℂ) 1) := by
    intro z hz; rw [lpUnitBall_top_eq_pi_ball] at hz; exact hz 0 trivial
  have hker_diff : DifferentiableOn ℂ cayleyCaratheodoryKernel (ball 0 1) :=
    (isCaratheodoryOnDisc_iff.mp
      (isNormalizedCaratheodory_iff.mp isNormalizedCaratheodory_cayleyCaratheodoryKernel).1).1
  have hf_mem : f ∈ caratheodoryClass (lpUnitBall ⊤ 1) := by
    rw [mem_caratheodoryClass_iff]
    refine ⟨hker_diff.comp (by fun_prop) hmaps,
      fun z hz ↦ isNormalizedCaratheodory_cayleyCaratheodoryKernel.re_pos (hmaps hz),
      by dsimp only [f]; exact cayleyCaratheodoryKernel_zero⟩
  refine ⟨f, hf_mem, ?_, by norm_num⟩
  have hanti1 : Finset.Nat.antidiagonalTuple 1 1 = {fun _ : Fin 1 ↦ 1} := by
    ext α; simp only [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_one, Finset.mem_singleton,
      funext_iff, Fin.forall_fin_one]
  rw [hanti1, Finset.sum_singleton]
  have hcoeff1 : holomorphicTaylorCoeff f 0 (fun _ : Fin 1 ↦ 1) = 2 := by
    have haux (k : ℕ) (hk : (∑ j : Fin 1, (fun _ : Fin 1 ↦ (1 : ℕ)) j) = k) :
        holomorphicTaylorCoeff f 0 (fun _ : Fin 1 ↦ 1) =
          iteratedDeriv k cayleyCaratheodoryKernel 0 / (k.factorial : ℂ) := by
      rw [holomorphicTaylorCoeff_def]; subst hk
      have hfilt : Finset.univ.filter
          (fun a : Fin (∑ j : Fin 1, (fun _ : Fin 1 ↦ (1 : ℕ)) j) → Fin 1 ↦
            ∀ j : Fin 1,
              Fintype.card {i : Fin (∑ j : Fin 1, (fun _ : Fin 1 ↦ (1 : ℕ)) j) // a i = j} =
                (fun _ : Fin 1 ↦ (1 : ℕ)) j) = {fun _ ↦ 0} := by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        refine ⟨fun _ ↦ funext fun i ↦ Fin.eq_zero (a i), fun h j ↦ ?_⟩
        fin_cases j; subst h
        have hcard : Fintype.card {i : Fin (∑ j : Fin 1, (fun _ : Fin 1 ↦ (1 : ℕ)) j) //
            (0 : Fin 1) = 0} = ∑ j : Fin 1, (fun _ : Fin 1 ↦ (1 : ℕ)) j := by
          rw [Fintype.card_congr ⟨fun l ↦ l.1, fun l ↦ ⟨l, rfl⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
            Fintype.card_fin]
        simp
      rw [hfilt, Finset.sum_singleton]
      have hL : (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 ↦ ℂ) 0)
          (Pi.single 0 (1 : ℂ)) = 1 := by simp
      have hiter : iteratedFDeriv ℂ (∑ j : Fin 1, (fun _ : Fin 1 ↦ (1 : ℕ)) j)
          (cayleyCaratheodoryKernel ∘
            (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 ↦ ℂ) 0)) 0
          (fun _ ↦ Pi.single 0 (1 : ℂ)) =
          iteratedDeriv (∑ j : Fin 1, (fun _ : Fin 1 ↦ (1 : ℕ)) j)
            cayleyCaratheodoryKernel 0 := by
        have h1 : iteratedFDeriv ℂ 1
            (cayleyCaratheodoryKernel ∘
              (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 ↦ ℂ) 0)) 0
            (fun _ ↦ Pi.single 0 (1 : ℂ)) =
            (fderiv ℂ (cayleyCaratheodoryKernel ∘
              (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 ↦ ℂ) 0)) 0)
              (Pi.single 0 (1 : ℂ)) := by
          rw [iteratedFDeriv_one_apply]
        have hfd : HasFDerivAt (cayleyCaratheodoryKernel ∘
            (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 ↦ ℂ) 0))
            ((deriv cayleyCaratheodoryKernel 0) •
              (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 ↦ ℂ) 0)) 0 := by
          have hd := (hker_diff.differentiableAt
            (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasDerivAt
          simpa using hd.comp_hasFDerivAt (0 : Fin 1 → ℂ)
            (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 ↦ ℂ) 0).hasFDerivAt
        have hsum1 : (∑ j : Fin 1, (fun _ : Fin 1 ↦ (1 : ℕ)) j) = 1 := by simp
        rw [hsum1, h1, hfd.fderiv, iteratedDeriv_one]; simp [hL]
      rw [show f = cayleyCaratheodoryKernel ∘
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 ↦ ℂ) 0) from rfl, hiter]
      ring
    rw [haux 1 (by simp), iteratedDeriv_cayleyCaratheodoryKernel_zero le_rfl]
  rw [hcoeff1]; norm_num

/-! ### Remark (a)--(b) and Lemma 2.1: General Domain Lower Bound -/

/-- Remark 2.1 (`AHP-Bohr-02.tex`, Section 2): `S(Ω, t Ω) = 1 / t` and `S(t Ω, Ω) = t` for any
bounded nonempty open set `Ω ⊆ Fin n → ℂ` (`1 ≤ n`) and `0 < t`. -/
theorem remark_reinhardtScaling_smul {n : ℕ} (hn : 1 ≤ n) {Ω : Set (Fin n → ℂ)}
    (hbdd : Bornology.IsBounded Ω) (hne : Ω.Nonempty) (hopen : IsOpen Ω) {t : ℝ} (ht : 0 < t) :
    reinhardtScaling Ω ((t : ℂ) • Ω) = ENNReal.ofReal (1 / t) ∧
      reinhardtScaling ((t : ℂ) • Ω) Ω = ENNReal.ofReal t :=
  ⟨reinhardtScaling_smul_right hn hbdd hne hopen ht,
   reinhardtScaling_smul_left hn hbdd hne hopen ht⟩

/-- Scaling homogeneity of the arithmetic Bohr radius: `A_p(t Ω) = t A_p(Ω)` for `0 < t`. -/
theorem remark_arithmeticBohrRadius_smul {n : ℕ} (p : ℝ) (Ω : Set (Fin n → ℂ)) {t : ℝ}
    (ht : 0 < t) :
    arithmeticBohrRadius p ((t : ℂ) • Ω) = ENNReal.ofReal t * arithmeticBohrRadius p Ω :=
  arithmeticBohrRadius_smul p Ω ht

/-- Domain monotonicity (`AHP-Bohr-02.tex`, Section 1): `A_p(Ω₁) ≤ A_p(Ω₂)` whenever `Ω₁ ⊆ Ω₂`. -/
theorem remark_arithmeticBohrRadius_mono {n : ℕ} (p : ℝ) {Ω₁ Ω₂ : Set (Fin n → ℂ)}
    (h : Ω₁ ⊆ Ω₂) :
    arithmeticBohrRadius p Ω₁ ≤ arithmeticBohrRadius p Ω₂ :=
  arithmeticBohrRadius_mono p h

private lemma exists_nonzero_mem_of_isOpen_nonempty {n : ℕ} (hn : 1 ≤ n)
    {Ω : Set (Fin n → ℂ)} (hne : Ω.Nonempty) (hopen : IsOpen Ω) :
    ∃ z₀ ∈ Ω, z₀ ≠ 0 := by
  obtain ⟨w, hw⟩ := hne
  by_cases hw0 : w = 0
  · subst hw0
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 hw
    let j₀ : Fin n := ⟨0, hn⟩
    let z₀ : Fin n → ℂ := Pi.single j₀ ((ε / 2 : ℝ) : ℂ)
    refine ⟨z₀, hball ?_, fun h0 ↦ ?_⟩
    · rw [ball_pi 0 hε]; intro j _; simp only [Pi.zero_apply, mem_ball_zero_iff]
      by_cases hj : j = j₀
      · subst hj; simp [z₀, abs_of_pos hε, half_lt_self hε]
      · simp [z₀, Pi.single_eq_of_ne hj, hε]
    · have hj := congr_fun h0 j₀
      simp [z₀] at hj; linarith
  · exact ⟨w, hw, hw0⟩

private lemma poweredBohrRadius_ne_top_of_isBounded_isOpen {n : ℕ} (hn : 1 ≤ n)
    {Ω : Set (Fin n → ℂ)} (hbdd : Bornology.IsBounded Ω) (hne : Ω.Nonempty) (hopen : IsOpen Ω)
    (hcomp : IsCompleteReinhardt Ω) {p : ℝ} (hp : 0 < p) :
    poweredBohrRadius p Ω ≠ ⊤ := by
  obtain ⟨z₀, hz₀, hz₀_ne⟩ := exists_nonzero_mem_of_isOpen_nonempty hn hne hopen
  have hex_j : ∃ j₀ : Fin n, z₀ j₀ ≠ 0 := Function.ne_iff.mp hz₀_ne
  obtain ⟨j₀, hj₀⟩ := hex_j
  let R₀ : ℝ := ‖z₀ j₀‖
  have hR₀_pos : 0 < R₀ := norm_pos_iff.mpr hj₀
  obtain ⟨M₀, hM₀⟩ := hbdd.subset_closedBall 0
  let M : ℝ := max M₀ 0 + 1
  have hM_pos : 0 < M := by dsimp [M]; positivity
  let f : (Fin n → ℂ) → ℂ := fun z ↦ (z j₀ / (M : ℂ)).cayleyCaratheodoryKernel
  have hmaps : MapsTo (fun z : Fin n → ℂ ↦ z j₀ / (M : ℂ)) Ω (ball (0 : ℂ) 1) := by
    intro z hz
    have hzm : ‖z j₀‖ ≤ M₀ := by
      have h1 : ‖z‖ ≤ M₀ := by simpa [mem_closedBall_zero_iff] using hM₀ hz
      exact (norm_le_pi_norm z j₀).trans h1
    rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hM_pos.le,
      div_lt_one hM_pos]
    have hle : M₀ ≤ max M₀ 0 := le_max_left _ _
    dsimp [M]; linarith
  have hker_diff : DifferentiableOn ℂ cayleyCaratheodoryKernel (ball 0 1) :=
    (isCaratheodoryOnDisc_iff.mp
      (isNormalizedCaratheodory_iff.mp isNormalizedCaratheodory_cayleyCaratheodoryKernel).1).1
  have hproj_diff : Differentiable ℂ (fun z : Fin n → ℂ ↦ z j₀ / (M : ℂ)) := by
    have heq : (fun z : Fin n → ℂ ↦ z j₀ / (M : ℂ)) =
        (((M : ℂ)⁻¹) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) j₀) := by
      ext z; simp [div_eq_inv_mul, mul_comm]
    rw [heq]
    exact (((M : ℂ)⁻¹) •
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) j₀).differentiable
  have hf_mem : f ∈ caratheodoryClass Ω := by
    rw [mem_caratheodoryClass_iff]
    refine ⟨hker_diff.comp hproj_diff.differentiableOn hmaps,
      fun z hz ↦ isNormalizedCaratheodory_cayleyCaratheodoryKernel.re_pos (hmaps hz),
      by dsimp only [f]; rw [Pi.zero_apply, zero_div]; exact cayleyCaratheodoryKernel_zero⟩
  have hcoeff1 : ‖holomorphicTaylorCoeff f 0 (Finsupp.single j₀ 1)‖ = 2 / M := by
    have haux (k : ℕ) (hk : (∑ j : Fin n, (Finsupp.single j₀ (1 : ℕ) : Fin n → ℕ) j) = k) :
        holomorphicTaylorCoeff f 0 (Finsupp.single j₀ 1) =
          iteratedDeriv k cayleyCaratheodoryKernel 0 * (M : ℂ)⁻¹ / (k.factorial : ℂ) := by
      rw [holomorphicTaylorCoeff_def]; subst hk
      let L : (Fin n → ℂ) →L[ℂ] ℂ := ((M : ℂ)⁻¹) • ContinuousLinearMap.proj j₀
      have hfL : f = cayleyCaratheodoryKernel ∘ L := by
        ext z; simp [f, L, div_eq_inv_mul, mul_comm]
      have hfilt : Finset.univ.filter
          (fun a : Fin (∑ j : Fin n, (Finsupp.single j₀ (1 : ℕ) : Fin n → ℕ) j) → Fin n ↦
            ∀ j : Fin n,
              Fintype.card
                {i : Fin (∑ j : Fin n, (Finsupp.single j₀ (1 : ℕ) : Fin n → ℕ) j) // a i = j} =
                (Finsupp.single j₀ (1 : ℕ) : Fin n → ℕ) j) = {fun _ ↦ j₀} := by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        refine ⟨fun h ↦ funext fun i ↦ ?_, fun h j ↦ ?_⟩
        · by_contra hne_i
          have h0 := h (a i)
          have hne' : ¬j₀ = a i := fun h1 ↦ hne_i h1.symm
          simp [hne'] at h0
        · subst h; by_cases hj : j = j₀
          · subst hj
            have hcard_eq :
                Fintype.card {l : Fin (∑ i : Fin n, (Finsupp.single j (1 : ℕ) : Fin n → ℕ) i) //
                  (j : Fin n) = j} =
                Fintype.card (Fin (∑ i : Fin n, (Finsupp.single j (1 : ℕ) : Fin n → ℕ) i)) :=
              Fintype.card_congr
                { toFun := fun l ↦ l.1, invFun := fun l ↦ ⟨l, rfl⟩,
                  left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
            have hsum_s : (∑ i : Fin n, (Finsupp.single j (1 : ℕ) : Fin n → ℕ) i) = 1 := by simp
            rw [hcard_eq, Fintype.card_fin, hsum_s]
            simp
          · simp [Ne.symm hj]
      rw [hfL, hfilt, Finset.sum_singleton]
      have hsum1 : (∑ j : Fin n, (Finsupp.single j₀ (1 : ℕ) : Fin n → ℕ) j) = 1 := by simp
      rw [hsum1, iteratedFDeriv_one_apply]
      have hfd : HasFDerivAt (cayleyCaratheodoryKernel ∘ L)
          ((deriv cayleyCaratheodoryKernel 0) • L) 0 := by
        have hd : HasDerivAt cayleyCaratheodoryKernel (deriv cayleyCaratheodoryKernel 0) (L 0) := by
          rw [map_zero L]
          exact (hker_diff.differentiableAt
            (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasDerivAt
        exact hd.comp_hasFDerivAt (0 : Fin n → ℂ) L.hasFDerivAt
      rw [hfd.fderiv, iteratedDeriv_one]; simp [L, div_eq_inv_mul]
    rw [haux 1 (by simp), mul_div_right_comm, iteratedDeriv_cayleyCaratheodoryKernel_zero le_rfl]
    simp [hM_pos.le, div_eq_mul_inv]
  have hw₀_mem : Pi.single j₀ (R₀ : ℂ) ∈ Ω := by
    refine isCompleteReinhardt_iff.mp hcomp hz₀ fun j ↦ ?_
    by_cases hj : j = j₀
    · subst hj; simp [R₀]
    · simp [Pi.single_eq_of_ne hj]
  let B : ℝ := 2 * M / R₀
  have hB_pos : 0 < B := by dsimp [B]; positivity
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := B)) ?_
  rw [poweredBohrRadius_def]
  refine sSup_le ?_; rintro _ ⟨ρ, hρ0, rfl, hadm⟩
  refine ENNReal.ofReal_le_ofReal ?_
  rcases eq_or_lt_of_le hρ0 with rfl | hρ_pos
  · exact hB_pos.le
  · let w : Fin n → ℂ := Pi.single j₀ (((ρ / 2) * R₀ : ℝ) : ℂ)
    have hw_mem : w ∈ (ρ : ℂ) • Ω := by
      refine ⟨Pi.single j₀ (((1 / 2 : ℝ) * R₀ : ℝ) : ℂ), ?_, ?_⟩
      · refine isCompleteReinhardt_iff.mp hcomp hw₀_mem fun j ↦ ?_
        by_cases hj : j = j₀
        · subst hj
          simp only [Pi.single_eq_same, norm_real, Real.norm_eq_abs,
            abs_of_pos hR₀_pos, abs_of_pos (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) hR₀_pos)]
          linarith
        · simp [Pi.single_eq_of_ne hj]
      · ext j; by_cases hj : j = j₀
        · subst hj; simp [w, div_eq_inv_mul]; ring
        · simp [w, Pi.single_eq_of_ne hj]
    have hbound := hadm f hf_mem w hw_mem
    rw [poweredBohrSum_le_one_iff hp] at hbound
    have hf0 : f 0 = 1 := (mem_caratheodoryClass_iff.mp hf_mem).2.2
    simp only [holomorphicTaylorCoeff_zero, hf0, norm_one, ENNReal.ofReal_one,
      ENNReal.one_rpow] at hbound
    have hsum1 : (∑ i : Fin n, (Finsupp.single j₀ (1 : ℕ) : Fin n → ℕ) i) = 1 := by simp
    have hmem_anti : (Finsupp.single j₀ (1 : ℕ) : Fin n → ℕ) ∈
        Finset.Nat.antidiagonalTuple n 1 :=
      Finset.Nat.mem_antidiagonalTuple.mpr hsum1
    have hterm_le :
        (ENNReal.ofReal (‖holomorphicTaylorCoeff f 0 (Finsupp.single j₀ 1)‖ *
          ∏ j, |‖w j‖| ^ (Finsupp.single j₀ (1 : ℕ) : Fin n → ℕ) j)) ^ p ≤ (2 : ℝ≥0∞) ^ p := by
      have h1 : (ENNReal.ofReal (‖holomorphicTaylorCoeff f 0 (Finsupp.single j₀ 1)‖ *
          ∏ j, |‖w j‖| ^ (Finsupp.single j₀ (1 : ℕ) : Fin n → ℕ) j)) ^ p ≤
          ∑ α ∈ Finset.Nat.antidiagonalTuple n 1,
            (ENNReal.ofReal (‖holomorphicTaylorCoeff f 0 α‖ * ∏ j, |‖w j‖| ^ α j)) ^ p :=
        Finset.single_le_sum (f := fun α : Fin n → ℕ ↦
          (ENNReal.ofReal (‖holomorphicTaylorCoeff f 0 α‖ * ∏ j, |‖w j‖| ^ α j)) ^ p)
          (fun _ _ ↦ bot_le) hmem_anti
      exact (h1.trans (le_tsum (fun k : ℕ ↦
        ∑ α ∈ Finset.Nat.antidiagonalTuple n (k + 1),
          (ENNReal.ofReal (‖holomorphicTaylorCoeff f 0 α‖ * ∏ j, |‖w j‖| ^ α j)) ^ p) 0)).trans
        (le_add_self.trans hbound)
    rw [ENNReal.rpow_le_rpow_iff hp] at hterm_le
    have hprod_w : (∏ j : Fin n, |‖w j‖| ^ (Finsupp.single j₀ (1 : ℕ) : Fin n → ℕ) j) =
        (ρ / 2) * R₀ := by
      rw [Finset.prod_eq_single j₀]
      · simp [w, abs_of_pos hρ_pos, abs_of_pos hR₀_pos, abs_of_pos (half_pos hρ_pos)]
      · intro j _ hj; simp [hj.symm]
      · intro h; exact absurd (Finset.mem_univ j₀) h
    rw [hcoeff1, hprod_w, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ENNReal.ofReal_le_ofReal_iff zero_le_two] at hterm_le
    have hmul : ρ ≤ B := by
      dsimp [B]
      rw [le_div_iff₀ hR₀_pos]
      have h1 : ρ * R₀ / M ≤ 2 := by convert hterm_le using 1; ring
      rwa [div_le_iff₀ hM_pos] at h1
    exact hmul

/-- Lemma 2.4 (`\label{Pal-Vasu-P4-lem-2.1}`): for any bounded nonempty open complete Reinhardt
set `Ω ⊆ Fin n → ℂ` (`1 ≤ n`) and `1 ≤ p`,
`A_p(Ω) ≥ (S(Ω, B_{\ell^n_1}) / n) H^n_p(Ω)`. -/
theorem arithmeticBohrRadius_ge_reinhardtScaling_mul_poweredBohrRadius {n : ℕ} (hn : 1 ≤ n)
    {Ω : Set (Fin n → ℂ)} (hbdd : Bornology.IsBounded Ω) (hne : Ω.Nonempty) (hopen : IsOpen Ω)
    (hcomp : IsCompleteReinhardt Ω) {p : ℝ} (hp : 1 ≤ p) :
    reinhardtScaling Ω (lpUnitBall 1 n) / (n : ℝ≥0∞) * poweredBohrRadius p Ω ≤
      arithmeticBohrRadius p Ω := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  set S : ℝ≥0∞ := reinhardtScaling Ω (lpUnitBall 1 n)
  set H : ℝ≥0∞ := poweredBohrRadius p Ω
  have hS_ne_top : S ≠ ⊤ := by
    obtain ⟨M₀, hM₀⟩ := hbdd.subset_closedBall 0
    let M : ℝ := max M₀ 0
    rw [show S = reinhardtScaling Ω (lpUnitBall 1 n) from rfl, reinhardtScaling_lpUnitBall_one]
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := (n : ℝ) * M)) (sSup_le ?_)
    rintro _ ⟨z, hz, rfl⟩
    refine ENNReal.ofReal_le_ofReal ?_
    have hzm (j : Fin n) : ‖z j‖ ≤ M :=
      (norm_le_pi_norm z j).trans
        ((by simpa [mem_closedBall_zero_iff] using hM₀ hz : ‖z‖ ≤ M₀).trans (le_max_left _ _))
    calc
      ∑ j : Fin n, ‖z j‖ ≤ ∑ _ : Fin n, M := Finset.sum_le_sum fun j _ ↦ hzm j
      _ = (n : ℝ) * M := by simp
  have hH_ne_top : H ≠ ⊤ :=
    poweredBohrRadius_ne_top_of_isBounded_isOpen hn hbdd hne hopen hcomp hp_pos
  rcases eq_or_ne S 0 with hS0 | hS_ne0
  · simp [hS0]
  rcases eq_or_ne H 0 with hH0 | hH_ne0
  · simp [hH0]
  have hs_pos : 0 < S.toReal := ENNReal.toReal_pos hS_ne0 hS_ne_top
  have hh_pos : 0 < H.toReal := ENNReal.toReal_pos hH_ne0 hH_ne_top
  have hlhs_eq : S / (n : ℝ≥0∞) * H = ENNReal.ofReal ((S.toReal / n) * H.toReal) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hS_ne_top, ← ENNReal.ofReal_toReal hH_ne_top]
    rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_div_of_pos hn_pos,
      ← ENNReal.ofReal_mul (div_nonneg hs_pos.le hn_pos.le)]
  rw [hlhs_eq]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  let N : ℝ := (S.toReal / n) * H.toReal
  have hN_pos : 0 < N := mul_pos (div_pos hs_pos hn_pos) hh_pos
  let δ : ℝ := min (1 / 2) ((ε : ℝ) / (2 * N))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos (mod_cast hε) (mul_pos zero_lt_two hN_pos))
  have h1δ_pos : 0 < 1 - δ := sub_pos.mpr ((min_le_left _ _).trans_lt (by norm_num))
  let θ : ℝ := Real.sqrt (1 - δ)
  have hθ_pos : 0 < θ := Real.sqrt_pos.mpr h1δ_pos
  have hθ_lt : θ < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt h1δ_pos.le (sub_lt_self 1 hδ_pos)
  have hθ_sq : θ ^ 2 = 1 - δ := Real.sq_sqrt h1δ_pos.le
  have hS_lt : ENNReal.ofReal (θ * S.toReal) <
      sSup ((fun z : Fin n → ℂ ↦ ENNReal.ofReal (∑ j, ‖z j‖)) '' Ω) := by
    rw [← reinhardtScaling_lpUnitBall_one, show reinhardtScaling Ω (lpUnitBall 1 n) = S from rfl]
    conv_rhs => rw [← ENNReal.ofReal_toReal hS_ne_top]
    exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg (mul_nonneg hθ_pos.le hs_pos.le) |>.mpr
      (mul_lt_of_lt_one_left hs_pos hθ_lt)
  obtain ⟨_, ⟨z₀, hz₀, rfl⟩, hz₀_gt⟩ := lt_sSup_iff.mp hS_lt
  have hz₀_sum : θ * S.toReal < ∑ j, ‖z₀ j‖ :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (mul_nonneg hθ_pos.le hs_pos.le)).mp hz₀_gt
  have hH_lt : ENNReal.ofReal (θ * H.toReal) <
      sSup {r : ℝ≥0∞ | ∃ ρ : ℝ, 0 ≤ ρ ∧ r = ENNReal.ofReal ρ ∧
        ∀ f ∈ caratheodoryClass Ω, ∀ z ∈ (ρ : ℂ) • Ω, poweredBohrSum p f (fun j ↦ ‖z j‖) ≤ 1} := by
    rw [← poweredBohrRadius_def, show poweredBohrRadius p Ω = H from rfl]
    conv_rhs => rw [← ENNReal.ofReal_toReal hH_ne_top]
    exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg (mul_nonneg hθ_pos.le hh_pos.le) |>.mpr
      (mul_lt_of_lt_one_left hh_pos hθ_lt)
  obtain ⟨_, ⟨ρ, hρ0, rfl, hadm_ρ⟩, hρ_gt⟩ := lt_sSup_iff.mp hH_lt
  have hρ_gt' : θ * H.toReal < ρ :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (mul_nonneg hθ_pos.le hh_pos.le)).mp hρ_gt
  let t : ℝ := θ * H.toReal
  have ht_pos : 0 < t := mul_pos hθ_pos hh_pos
  have hρ_pos : 0 < ρ := ht_pos.trans hρ_gt'
  let r : Fin n → ℝ := fun j ↦ t * ‖z₀ j‖
  have hr₀ (j : Fin n) : 0 ≤ r j := mul_nonneg ht_pos.le (norm_nonneg _)
  have hadm_r : ∀ f ∈ caratheodoryClass Ω, poweredBohrSum p f r ≤ 1 := fun f hf ↦ by
    let v : Fin n → ℂ := (t : ℂ) • z₀
    have hv_mem : v ∈ (ρ : ℂ) • Ω := by
      refine ⟨((t / ρ : ℝ) : ℂ) • z₀, ?_, ?_⟩
      · refine isCompleteReinhardt_iff.mp hcomp hz₀ fun j ↦ ?_
        rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_real,
          Real.norm_of_nonneg (div_nonneg ht_pos.le hρ_pos.le)]
        exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hρ_pos).mpr hρ_gt'.le)
      · dsimp only [v]
        rw [smul_smul, ← ofReal_mul, mul_div_cancel₀ t hρ_pos.ne']
    have hr_eq : (fun j ↦ ‖v j‖) = r := by
      ext j; simp [v, r, Real.norm_of_nonneg ht_pos.le]
    rw [← hr_eq]
    exact hadm_ρ f hf v hv_mem
  have hle_A : ENNReal.ofReal ((∑ j, r j) / n) ≤ arithmeticBohrRadius p Ω := by
    rw [arithmeticBohrRadius_def, arithmeticBohrRadiusClass_def]
    exact le_sSup ⟨r, hr₀, rfl, hadm_r⟩
  have hN_bound : N ≤ (∑ j, r j) / n + (ε : ℝ) := by
    have hsum_r : (∑ j, r j) / n = (t * ∑ j, ‖z₀ j‖) / n := by
      simp [r, ← Finset.mul_sum]
    have h1 : (1 - δ) * N ≤ (∑ j, r j) / n := by
      rw [hsum_r, ← hθ_sq]
      have hprod : θ ^ 2 * N = (t * (θ * S.toReal)) / n := by
        dsimp [N, t]; ring
      rw [hprod]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hz₀_sum.le ht_pos.le) hn_pos.le
    have hδN : δ * N ≤ (ε : ℝ) / 2 :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hN_pos.le).trans_eq
        (by field_simp [hN_pos.ne'])
    have hε_pos : (0 : ℝ) < ε := mod_cast hε
    linarith
  refine (ENNReal.ofReal_le_ofReal hN_bound).trans ?_
  rw [ENNReal.ofReal_add (div_nonneg (Finset.sum_nonneg fun j _ ↦ hr₀ j) hn_pos.le) ε.coe_nonneg,
    ENNReal.ofReal_coe_nnreal]
  gcongr

end Papers.arxiv_2309_15550
