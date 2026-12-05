module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prayaag Venkat, "Efficient Algorithms for
   Certifying Lower Bounds on the Discrepancy of Random Matrices", lipics-itcs-2023-98, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2023.98. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Analysis.Lattice.Minimum
public import CslibFrontier.Foundations.Analysis.Lattice.Dual
public import CslibFrontier.Foundations.Probability.Gaussian.Poisson
public import CslibFrontier.Foundations.Probability.Gaussian.OffCenterTail
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Banaszczyk's transference theorem

This module proves Banaszczyk's transference theorem (Banaszczyk 1993, Theorem 2.1): for any
full-rank discrete lattice `L` in a finite-dimensional real inner product space `E` of positive
dimension `n = finrank ℝ E`,
`λ₁(L) · λₙ(L*) ≤ 2 n`,
and deduces the subspace dual-vector corollary for rectangular linearly independent bases
`b : Fin k → EuclideanSpace ℝ (Fin d)`.

## Main results

* `Papers.«lipics-itcs-2023-98».banaszczyk_transference`:
  `ZLattice.minimum L * ZLattice.successiveMinimum L* (finrank ℝ E) ≤ 2 * finrank ℝ E`.
* `Papers.«lipics-itcs-2023-98».banaszczyk_subspace_dual_vectors`: for any `k ≥ 1` linearly
  independent vectors `b : Fin k → EuclideanSpace ℝ (Fin d)`, there exist `k` linearly independent
  dual vectors `w_i ∈ span ℝ (range b)` with integer inner products `⟪w_i, b_j⟫ ∈ ℤ` and
  `‖w_i‖ ≤ 2 k / λ₁(L)`.
-/

public section

namespace Papers.lipics_itcs_2023_98

open Module MeasureTheory
open scoped RealInnerProductSpace

section FullRank

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Banaszczyk's Transference Theorem** (Banaszczyk 1993, Theorem 2.1): for any full-rank
discrete lattice `L` in a real inner product space `E` of positive dimension `n`,
`λ₁(L) · λₙ(L*) ≤ 2 n`. -/
theorem banaszczyk_transference
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (hn : 0 < finrank ℝ E) :
    ZLattice.minimum L *
      ZLattice.successiveMinimum (LinearMap.BilinForm.dualSubmodule (innerₗ E) L) (finrank ℝ E) ≤
      2 * (finrank ℝ E : ℝ) := by
  classical
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  let D := LinearMap.BilinForm.dualSubmodule (innerₗ E) L
  have _ : DiscreteTopology D := ZLattice.discreteTopology_dualSubmodule L
  have _ : IsZLattice ℝ D := ZLattice.isZLattice_dualSubmodule L
  have _ : ProperSpace E := FiniteDimensional.proper ℝ E
  set n : ℕ := finrank ℝ E
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnR
  have hL_ne_bot : L ≠ ⊥ := by
    intro hbot
    have htop : Submodule.span ℝ (L : Set E) = ⊤ := IsZLattice.span_top
    rw [hbot] at htop
    simp only [Submodule.bot_coe, Submodule.span_singleton_eq_bot.mpr rfl] at htop
    have h0 : finrank ℝ E = 0 := by
      have : Subsingleton E := Subsingleton.intro fun x y => by
        have hx : x ∈ (⊥ : Submodule ℝ E) := by rw [htop]; trivial
        have hy : y ∈ (⊥ : Submodule ℝ E) := by rw [htop]; trivial
        rw [Submodule.mem_bot] at hx hy
        rw [hx, hy]
      exact finrank_zero_of_subsingleton
    omega
  have hlam1_pos : 0 < ZLattice.minimum L := ZLattice.minimum_pos hL_ne_bot
  by_contra hlt
  push Not at hlt
  set lam1 : ℝ := ZLattice.minimum L
  set lamD : ℝ := ZLattice.successiveMinimum D n
  have hlamD_pos : 0 < lamD := by
    have : 0 < lam1 * lamD := lt_trans (by positivity) hlt
    exact pos_of_mul_pos_right this hlam1_pos.le
  -- Choose `s` strictly between `2 √n / lam1` and `lamD / √n`.
  have hs_gap : 2 * Real.sqrt (n : ℝ) / lam1 < lamD / Real.sqrt (n : ℝ) := by
    rw [div_lt_div_iff₀ hlam1_pos hsqrt_pos]
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hnR.le
    calc 2 * Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)
        = 2 * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by ring
      _ = 2 * (n : ℝ) := by rw [hsq]
      _ < lam1 * lamD := hlt
      _ = lamD * lam1 := mul_comm _ _
  let s : ℝ := (2 * Real.sqrt (n : ℝ) / lam1 + lamD / Real.sqrt (n : ℝ)) / 2
  have hs_lo : 2 * Real.sqrt (n : ℝ) / lam1 < s := by dsimp only [s]; linarith
  have hs_hi : s < lamD / Real.sqrt (n : ℝ) := by dsimp only [s]; linarith
  have hs_pos : 0 < s := lt_trans (by positivity) hs_lo
  have hs_inv_pos : 0 < 1 / s := one_div_pos.mpr hs_pos
  have hR_dual : s * Real.sqrt (n : ℝ) < lamD := (lt_div_iff₀ hsqrt_pos).mp hs_hi
  have hR_primal : (1 / s) * Real.sqrt (n : ℝ) < lam1 / 2 := by
    have h1 : 2 * Real.sqrt (n : ℝ) < s * lam1 := (div_lt_iff₀ hlam1_pos).mp hs_lo
    rw [one_div, inv_mul_lt_iff₀ hs_pos]
    linarith
  -- The short dual vectors of norm `≤ s √n` span a proper subspace `H`.
  let Sshort : Set E := {w : E | w ∈ D ∧ ‖w‖ ≤ s * Real.sqrt (n : ℝ)}
  let H : Submodule ℝ E := Submodule.span ℝ Sshort
  have hH_lt : finrank ℝ H < n := by
    by_contra hge
    push Not at hge
    have hH_top : H = ⊤ := Submodule.eq_top_of_finrank_eq
      (le_antisymm (Submodule.finrank_le H) hge)
    obtain ⟨t, ht_sub, ht_span, ht_li⟩ := exists_linearIndependent ℝ Sshort
    have ht_top : ⊤ ≤ Submodule.span ℝ t := by
      rw [ht_span]
      exact hH_top.symm.le
    let bE : Basis t ℝ E := Basis.mk ht_li (by simpa [Subtype.range_coe_subtype] using ht_top)
    have : Finite t := bE.finite_index_of_rank_lt_aleph0 (Module.rank_lt_aleph0 ℝ E)
    let _ : Fintype t := Fintype.ofFinite t
    have hcard : Fintype.card t = n := by
      simpa [n] using (finrank_eq_card_basis bE).symm
    let e : Fin n ≃ t := (Fintype.equivFinOfCardEq hcard).symm
    have hle : lamD ≤ s * Real.sqrt (n : ℝ) := by
      refine ZLattice.successiveMinimum_le_of_linearIndependent
        (v := fun i : Fin n => (e i : E))
        (ht_li.comp e e.injective)
        (fun i => (ht_sub (e i).2).1)
        (by positivity)
        (fun i => (ht_sub (e i).2).2)
    linarith
  have hHorth_pos : 0 < finrank ℝ Hᗮ := by
    have hadd := Submodule.finrank_add_finrank_orthogonal H
    omega
  have hHorth_ne : Hᗮ ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hHorth_pos
    omega
  obtain ⟨u, hu_mem, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hHorth_ne
  -- Rescale `u ∈ Hᗮ` to norm `lam1 / 2`.
  let c : E := (lam1 / (2 * ‖u‖)) • u
  have hc_mem : c ∈ Hᗮ := Submodule.smul_mem Hᗮ _ hu_mem
  have hc_norm : ‖c‖ = lam1 / 2 := by
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 hu_ne
    rw [show c = (lam1 / (2 * ‖u‖)) • u from rfl, norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp [hu_pos.ne']
  -- Step A: Upper bound `gaussianMass L (1 / s) c < (1 / 4) ^ n * gaussianMass L (1 / s) 0`.
  have hdist_all : ∀ z : L, (1 / s) * Real.sqrt (n : ℝ) < ‖(z : E) - c‖ := by
    intro z
    by_cases hz : (z : E) = 0
    · rw [hz, zero_sub, norm_neg, hc_norm]
      exact hR_primal
    · have hz_norm : lam1 ≤ ‖(z : E)‖ := ZLattice.minimum_le_norm z.2 hz
      have hrev : ‖(z : E)‖ - ‖c‖ ≤ ‖(z : E) - c‖ := norm_sub_norm_le (z : E) c
      linarith [hc_norm]
  have hupper : ZLattice.gaussianMass L (1 / s) c <
      (1 / 4 : ℝ) ^ n * ZLattice.gaussianMass L (1 / s) 0 := by
    have htail := ZLattice.tsum_gaussianWeight_norm_sub_gt_sqrt_lt L (1 / s) hs_inv_pos c
    have huniv : {z : L | (1 / s) * Real.sqrt (n : ℝ) < ‖(z : E) - c‖} = Set.univ :=
      Set.eq_univ_iff_forall.mpr hdist_all
    rw [show finrank ℝ E = n from rfl, huniv] at htail
    have htsum_eq :
        (∑' z : (Set.univ : Set L), ProbabilityTheory.gaussianWeight (1 / s) ((z : E) - c)) =
          ZLattice.gaussianMass L (1 / s) c := by
      rw [ZLattice.gaussianMass]
      exact Equiv.tsum_eq (Equiv.Set.univ L)
        (fun z : L => ProbabilityTheory.gaussianWeight (1 / s) ((z : E) - c))
    rwa [htsum_eq] at htail
  have hpow4 : (1 / 4 : ℝ) ^ n ≤ 1 / 4 := by
    calc (1 / 4 : ℝ) ^ n ≤ (1 / 4 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
      _ = 1 / 4 := pow_one _
  have hmass0_pos : 0 < ZLattice.gaussianMass L (1 / s) 0 :=
    ZLattice.gaussianMass_pos L (1 / s) hs_inv_pos 0
  have hupper_quarter :
      ZLattice.gaussianMass L (1 / s) c < (1 / 4 : ℝ) * ZLattice.gaussianMass L (1 / s) 0 :=
    hupper.trans_le (mul_le_mul_of_nonneg_right hpow4 hmass0_pos.le)
  -- Step B: Lower bound `gaussianMass L (1 / s) c > (1 / 2) * gaussianMass L (1 / s) 0`.
  have hpois_c := ZLattice.gaussianMass_eq_tsum_dual L (1 / s) hs_inv_pos c
  have hpois_0 := ZLattice.gaussianMass_eq_tsum_dual L (1 / s) hs_inv_pos 0
  have h1s : 1 / (1 / s) = s := one_div_one_div s
  rw [h1s] at hpois_c hpois_0
  have hcov_pos : 0 < ZLattice.covolume L := ZLattice.covolume_pos L volume
  set scale : ℝ := (1 / s) ^ n / ZLattice.covolume L
  have hscale_pos : 0 < scale := div_pos (pow_pos hs_inv_pos n) hcov_pos
  have hscale_cast : ((1 / s : ℝ) : ℂ) ^ n / (ZLattice.covolume L : ℂ) = (scale : ℂ) := by
    simp [scale]
  -- Extract real parts of both Poisson identities.
  have hsumm_dual : Summable (fun w : D => ProbabilityTheory.gaussianWeight s (w : E)) := by
    simpa [sub_zero] using ZLattice.summable_gaussianWeight D s hs_pos 0
  have hsumm_c : Summable (fun w : D =>
      (ProbabilityTheory.gaussianWeight s (w : E) : ℂ) *
        (Real.fourierChar (-⟪c, (w : E)⟫) : ℂ)) := by
    refine Summable.of_norm_bounded
      (g := fun w : D => ProbabilityTheory.gaussianWeight s (w : E)) hsumm_dual fun w => ?_
    rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (ProbabilityTheory.gaussianWeight_pos _ _).le,
      Circle.norm_coe, mul_one]
  have hmass_c_re : ZLattice.gaussianMass L (1 / s) c =
      scale * ∑' w : D,
        ProbabilityTheory.gaussianWeight s (w : E) *
          ((Real.fourierChar (-⟪c, (w : E)⟫) : ℂ).re) := by
    have hre := congrArg Complex.re hpois_c
    rw [Complex.ofReal_re, show finrank ℝ E = n from rfl, hscale_cast, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      ← Complex.reCLM_apply, hsumm_c.map_tsum Complex.reCLM Complex.reCLM.continuous] at hre
    rw [hre]
    congr 1
    refine tsum_congr fun w => ?_
    simp [Complex.reCLM_apply, Complex.mul_re]
  have hmass_0_re : ZLattice.gaussianMass L (1 / s) 0 = scale * ZLattice.gaussianMass D s 0 := by
    have hre := congrArg Complex.re hpois_0
    have hzero_terms :
        (∑' w : D, (ProbabilityTheory.gaussianWeight s (w : E) : ℂ) *
            (Real.fourierChar (-⟪(0 : E), (w : E)⟫) : ℂ)) =
          (ZLattice.gaussianMass D s 0 : ℂ) := by
      simp only [inner_zero_left, neg_zero, AddChar.map_zero_eq_one, Circle.coe_one, mul_one,
        ZLattice.gaussianMass, sub_zero, Complex.ofReal_tsum]
    rw [show finrank ℝ E = n from rfl, hscale_cast, hzero_terms, ← Complex.ofReal_mul,
      Complex.ofReal_re, Complex.ofReal_re] at hre
    exact hre
  -- Bound the dual difference `gaussianMass D s 0 - ∑' w, ρ_s(w) Re(e(-⟪c, w⟫))`.
  let Sdual : Set D := {w : D | s * Real.sqrt (n : ℝ) < ‖(w : E)‖}
  have hdiff_summ : Summable (fun w : D =>
      ProbabilityTheory.gaussianWeight s (w : E) *
        (1 - ((Real.fourierChar (-⟪c, (w : E)⟫) : ℂ).re))) := by
    refine Summable.of_nonneg_of_le (fun w => ?_) (fun w => ?_) (hsumm_dual.mul_left 2)
    · have hle1 : ((Real.fourierChar (-⟪c, (w : E)⟫) : ℂ).re) ≤ 1 := by
        have := Complex.re_le_norm (Real.fourierChar (-⟪c, (w : E)⟫) : ℂ)
        rwa [Circle.norm_coe] at this
      exact mul_nonneg (ProbabilityTheory.gaussianWeight_pos _ _).le (by linarith)
    · have hge1 : -1 ≤ ((Real.fourierChar (-⟪c, (w : E)⟫) : ℂ).re) := by
        have := neg_le_of_abs_le (Complex.abs_re_le_norm (Real.fourierChar (-⟪c, (w : E)⟫) : ℂ))
        rwa [Circle.norm_coe] at this
      nlinarith [ProbabilityTheory.gaussianWeight_pos s (w : E)]
  have hre_summ : Summable (fun w : D =>
      ProbabilityTheory.gaussianWeight s (w : E) *
        ((Real.fourierChar (-⟪c, (w : E)⟫) : ℂ).re)) := by
    refine (hsumm_c.map Complex.reCLM.toAddMonoidHom Complex.reCLM.continuous).congr fun w => ?_
    simp [Complex.mul_re]
  have hdiff_eq : ZLattice.gaussianMass D s 0 -
      (∑' w : D,
        ProbabilityTheory.gaussianWeight s (w : E) *
          ((Real.fourierChar (-⟪c, (w : E)⟫) : ℂ).re)) =
      ∑' w : D,
        ProbabilityTheory.gaussianWeight s (w : E) *
          (1 - ((Real.fourierChar (-⟪c, (w : E)⟫) : ℂ).re)) := by
    simp only [ZLattice.gaussianMass, sub_zero]
    rw [← hsumm_dual.tsum_sub hre_summ]
    refine tsum_congr fun w => ?_
    ring
  have hdiff_le :
      (∑' w : D,
        ProbabilityTheory.gaussianWeight s (w : E) *
          (1 - ((Real.fourierChar (-⟪c, (w : E)⟫) : ℂ).re))) ≤
      2 * ∑' w : Sdual, ProbabilityTheory.gaussianWeight s (w : E) := by
    rw [← tsum_mul_left]
    have hsplit : (∑' w : D,
        ProbabilityTheory.gaussianWeight s (w : E) *
          (1 - ((Real.fourierChar (-⟪c, (w : E)⟫) : ℂ).re))) =
      ∑' w : Sdual,
        ProbabilityTheory.gaussianWeight s (w : E) *
          (1 - ((Real.fourierChar (-⟪c, (w : E)⟫) : ℂ).re)) := by
      rw [← tsum_subtype_eq_of_support_subset]
      intro w hw
      rw [Function.mem_support] at hw
      change s * Real.sqrt (n : ℝ) < ‖(w : E)‖
      by_contra hle
      push Not at hle
      have hwH : (w : E) ∈ H := Submodule.subset_span ⟨w.2, hle⟩
      have hinner0 : ⟪c, (w : E)⟫ = 0 := (Submodule.mem_orthogonal' H c).1 hc_mem (w : E) hwH
      apply hw
      simp [hinner0]
    rw [hsplit]
    refine Summable.tsum_le_tsum (fun w => ?_) (hdiff_summ.subtype (· ∈ Sdual))
      ((hsumm_dual.subtype (· ∈ Sdual)).mul_left 2)
    have hge1 : -1 ≤ ((Real.fourierChar (-⟪c, (w : E)⟫) : ℂ).re) := by
      have := neg_le_of_abs_le (Complex.abs_re_le_norm (Real.fourierChar (-⟪c, (w : E)⟫) : ℂ))
      rwa [Circle.norm_coe] at this
    nlinarith [ProbabilityTheory.gaussianWeight_pos s (w : E)]
  have hdual_tail : (∑' w : Sdual, ProbabilityTheory.gaussianWeight s (w : E)) <
      (1 / 4 : ℝ) ^ n * ZLattice.gaussianMass D s 0 := by
    have h := ZLattice.tsum_gaussianWeight_norm_sub_gt_sqrt_lt D s hs_pos 0
    have hS : {z : D | s * Real.sqrt (finrank ℝ E) < ‖(z : E) - 0‖} = Sdual := by
      ext w; simp [Sdual, n]
    rw [hS] at h
    simpa [n, sub_zero] using h
  have hmassD_pos : 0 < ZLattice.gaussianMass D s 0 := ZLattice.gaussianMass_pos D s hs_pos 0
  have hdual_quarter : (∑' w : Sdual, ProbabilityTheory.gaussianWeight s (w : E)) <
      (1 / 4 : ℝ) * ZLattice.gaussianMass D s 0 :=
    hdual_tail.trans_le (mul_le_mul_of_nonneg_right hpow4 hmassD_pos.le)
  have hlower_dual : (1 / 2 : ℝ) * ZLattice.gaussianMass D s 0 <
      ∑' w : D,
        ProbabilityTheory.gaussianWeight s (w : E) *
          ((Real.fourierChar (-⟪c, (w : E)⟫) : ℂ).re) := by
    linarith [hdiff_eq, hdiff_le, hdual_quarter]
  have hlower_half :
      (1 / 2 : ℝ) * ZLattice.gaussianMass L (1 / s) 0 < ZLattice.gaussianMass L (1 / s) c := by
    rw [hmass_c_re, hmass_0_re]
    nlinarith [mul_lt_mul_of_pos_left hlower_dual hscale_pos]
  linarith

end FullRank

section Subspace

/-- **Subspace Banaszczyk Dual Basis Corollary**: for any `k ≥ 1` linearly independent vectors
`b : Fin k → EuclideanSpace ℝ (Fin d)`, there exist `k` linearly independent dual vectors
`w : Fin k → EuclideanSpace ℝ (Fin d)` in `Submodule.span ℝ (Set.range b)` such that every inner
product `⟪w i, b j⟫_ℝ` is an integer and `‖w i‖ ≤ 2 k / λ₁(L)`. -/
theorem banaszczyk_subspace_dual_vectors {k d : ℕ} (hk : 0 < k)
    (b : Fin k → EuclideanSpace ℝ (Fin d)) (hli : LinearIndependent ℝ b) :
    let L : Submodule ℤ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℤ (Set.range b)
    ∃ w : Fin k → EuclideanSpace ℝ (Fin d),
      LinearIndependent ℝ w ∧
      (∀ i, w i ∈ Submodule.span ℝ (Set.range b)) ∧
      (∀ i j, ∃ z : ℤ, ⟪w i, b j⟫ = (z : ℝ)) ∧
      (∀ i, ‖w i‖ ≤ 2 * (k : ℝ) / ZLattice.minimum L) := by
  classical
  intro L
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℝ (Set.range b)
  let bV : Fin k → V := fun i => ⟨b i, Submodule.subset_span ⟨i, rfl⟩⟩
  have hbV_li : LinearIndependent ℝ bV := LinearIndependent.of_comp V.subtype hli
  have hbV_span : ⊤ ≤ Submodule.span ℝ (Set.range bV) := by
    intro x _
    have hx : (x : EuclideanSpace ℝ (Fin d)) ∈ V := x.2
    rw [Submodule.mem_span_range_iff_exists_fun] at hx ⊢
    obtain ⟨c, hc⟩ := hx
    refine ⟨c, Subtype.ext ?_⟩
    simpa [bV] using hc
  let basisV : Basis (Fin k) ℝ V := Basis.mk hbV_li hbV_span
  have hbasisV_apply : ∀ i : Fin k, basisV i = bV i := fun i => Basis.mk_apply hbV_li hbV_span i
  have hfinV : finrank ℝ V = k := by
    rw [finrank_eq_card_basis basisV, Fintype.card_fin]
  let LV : Submodule ℤ V := Submodule.span ℤ (Set.range basisV)
  have _ : DiscreteTopology LV := inferInstance
  have _ : IsZLattice ℝ LV := inferInstance
  let DV := LinearMap.BilinForm.dualSubmodule (innerₗ V) LV
  have _ : DiscreteTopology DV := ZLattice.discreteTopology_dualSubmodule LV
  have _ : IsZLattice ℝ DV := ZLattice.isZLattice_dualSubmodule LV
  have htrans := banaszczyk_transference LV (hfinV.symm ▸ hk)
  rw [hfinV] at htrans
  -- Match `ZLattice.minimum LV = ZLattice.minimum L`.
  have hmap_LV : LV.map (V.subtype.restrictScalars ℤ) = L := by
    dsimp only [LV, L]
    rw [Submodule.map_span]
    congr 1
    ext y
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨i, by simp [hbasisV_apply, bV]⟩
    · rintro ⟨i, rfl⟩; exact ⟨i, by simp [hbasisV_apply, bV]⟩
  have hLV_ne : LV ≠ ⊥ := by
    intro hbot
    have hb0 : basisV ⟨0, hk⟩ ∈ LV := Submodule.subset_span ⟨⟨0, hk⟩, rfl⟩
    rw [hbot, Submodule.mem_bot] at hb0
    exact basisV.ne_zero ⟨0, hk⟩ hb0
  have hL_ne : L ≠ ⊥ := by
    intro hbot
    have hb0 : b ⟨0, hk⟩ ∈ L := Submodule.subset_span ⟨⟨0, hk⟩, rfl⟩
    rw [hbot, Submodule.mem_bot] at hb0
    exact hli.ne_zero ⟨0, hk⟩ hb0
  have hmin_eq : ZLattice.minimum LV = ZLattice.minimum L := by
    apply le_antisymm
    · rw [ZLattice.le_minimum_iff hL_ne]
      intro x hxL hx0
      rw [← hmap_LV] at hxL
      obtain ⟨v, hvLV, rfl⟩ := Submodule.mem_map.1 hxL
      exact ZLattice.minimum_le_norm hvLV (fun h0 => hx0 (by simp [h0]))
    · rw [ZLattice.le_minimum_iff hLV_ne]
      intro v hvLV hv0
      have hvL : (v : EuclideanSpace ℝ (Fin d)) ∈ L := by
        rw [← hmap_LV]; exact Submodule.mem_map_of_mem hvLV
      exact ZLattice.minimum_le_norm hvL (fun h0 => hv0 (Subtype.ext h0))
  have hmin_pos : 0 < ZLattice.minimum L := hmin_eq ▸ ZLattice.minimum_pos hLV_ne
  obtain ⟨wV, hwV_li, hwV_mem, hwV_norm⟩ :=
    ZLattice.exists_linearIndependent_norm_le_successiveMinimum DV (k := k) (by omega)
  refine ⟨fun i => (wV i : EuclideanSpace ℝ (Fin d)), ?_, fun i => (wV i).2, fun i j => ?_,
    fun i => ?_⟩
  · exact hwV_li.map' V.subtype (Submodule.ker_subtype V)
  · have hmem := (LinearMap.BilinForm.mem_dualSubmodule (innerₗ V)).1 (hwV_mem i)
    have hbj : basisV j ∈ LV := Submodule.subset_span ⟨j, rfl⟩
    obtain ⟨z, hz⟩ := hmem (basisV j) hbj
    refine ⟨z, ?_⟩
    have h1 : inner ℝ (wV i) (basisV j) = (z : ℝ) := by
      simpa [innerₗ_apply_apply, real_inner_comm] using hz.symm
    simpa [hbasisV_apply, bV] using h1
  · have hle : ZLattice.successiveMinimum DV k ≤ 2 * (k : ℝ) / ZLattice.minimum L := by
      rw [le_div_iff₀ hmin_pos, mul_comm, ← hmin_eq]
      exact htrans
    exact (hwV_norm i).trans hle

end Subspace

end Papers.lipics_itcs_2023_98
