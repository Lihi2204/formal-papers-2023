/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Murmann, Marcel Schmidt, "Harris'
   criterion and Hardy inequalites on graphs", arXiv:2303.07092,
   https://arxiv.org/abs/2303.07092v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_07092.MainCriteria

import TauCeti.Topology.Instances.ENNReal

/-!
# Boundary Hardy Inequalities on Discrete Graphs

Formalizes the boundary Hardy theorem (Theorem 2.6) and its Sobolev characterizations
(Corollaries 2.7–2.8) from Sections 2 and 5 of *Harris' criterion and Hardy inequalities on
graphs* (`arXiv:2303.07092`), extending the compactly supported Hardy estimates of
`ChainRulesHardy` to `H_0^{1,p}(X, m)`.

## Main declarations

* `Papers.arxiv_2303_07092.hardy_sqrt_le_pEnergy_H01p_of_two_le`,
  `inH01p_subset_memEllPPGradDiv_sqrt_of_two_le` (Theorem 2.6 Part 1 for `2 ≤ p`).
* `Papers.arxiv_2303_07092.hardy_sqrt_le_pEnergy_H01p_of_ratio_bdd`,
  `inH01p_subset_memEllPPGradDiv_sqrt_of_ratio_bdd`,
  `hardy_le_pEnergy_H01p_of_ratio_bdd`, `inH01p_subset_memEllPPGradDiv_of_ratio_bdd`
  (Theorem 2.6 Parts 1–2 under an edge-ratio bound).
* `Papers.arxiv_2303_07092.inH01p_iff_memEllPPGradDiv_sqrt_of_two_le`,
  `inH01p_iff_memEllPPGradDiv_sqrt_of_ratio_bdd` (Corollary 2.7).
* `Papers.arxiv_2303_07092.hardy_div_delta_le_pEnergy_H01p`,
  `inH01p_iff_memEllP_div_delta` (Corollary 2.8).

## Source correspondence

* Section 2 (lines 443–505) and Section 5 (lines 945–956):
  Theorem 2.6, Corollary 2.7,
  and Corollary 2.8.

## Formalization Notes

* Theorem 2.6 Part 1 and Corollary 2.7 (inherited from Lemma 4.4 and Proposition 4.6) hold for
  $p \ge 2$ (`hardy_sqrt_le_pEnergy_H01p_of_two_le`,
  `inH01p_iff_memEllPPGradDiv_sqrt_of_two_le`) but fail for $1 < p < 2$
  (`exists_nat_not_boundary_hardy_lt_two` in `BoundaryHardyCounterexample`). Under
  $h(x)/h(y) \le K'$ ($x \sim y$), both hold for all $1 < p < \infty$
  (`hardy_sqrt_le_pEnergy_H01p_of_ratio_bdd`, `inH01p_iff_memEllPPGradDiv_sqrt_of_ratio_bdd`).
  Theorem 2.6 Part 2 and Corollary 2.8 hold unconditionally for all $1 < p < \infty$.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology UniformSpace
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2303_07092

section BoundaryHardy

open scoped H1p

variable {X : Type*}

private lemma tsum_liminf_le_liminf_tsum'' {ι : Type*} (g : ℕ → ι → ℝ≥0∞) :
    ∑' i, Filter.liminf (fun n ↦ g n i) atTop ≤ Filter.liminf (fun n ↦ ∑' i, g n i) atTop := by
  rw [tsum_eq_iSup_sum]
  exact iSup_le fun s ↦ (ENNReal.sum_liminf_le_liminf_sum s (fun i n ↦ g n i)).trans
    (Filter.liminf_le_liminf (Eventually.of_forall fun _ ↦ sum_le_tsum s))

private lemma exists_lam_le_of_finite_except (G : WeightedGraph X) (m : X → ℝ) {p : ℝ}
    {h : X → ℝ} (hh_pos : ∀ x, 0 < h x) {K : Set X} (hK_fin : K.Finite) {lam : ℝ}
    (hlam : ∀ x ∉ K, lam * h x ^ (p - 1) ≤ pLaplacian G m p h x) :
    ∃ lam₀ : ℝ, ∀ x, lam₀ * h x ^ (p - 1) ≤ pLaplacian G m p h x := by
  classical
  rcases hK_fin.toFinset.eq_empty_or_nonempty with hKF | hKF
  · exact ⟨lam, fun x ↦ hlam x fun hx ↦ by
      have := hK_fin.mem_toFinset.mpr hx; simp_all⟩
  · refine ⟨min lam (hK_fin.toFinset.inf' hKF fun x ↦ pLaplacian G m p h x / h x ^ (p - 1)),
      fun x ↦ ?_⟩
    by_cases hx : x ∈ K
    · exact (le_div_iff₀ (Real.rpow_pos_of_pos (hh_pos x) _)).mp
        ((min_le_right _ _).trans (Finset.inf'_le _ (hK_fin.mem_toFinset.mpr hx)))
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _)
        (Real.rpow_nonneg (hh_pos x).le _)).trans (hlam x hx)

private lemma hardy_H01p_of_cc_bound (G : WeightedGraph X) {m : X → ℝ} (hm : ∀ x, 0 < m x)
    {p : ℝ} (hp : 1 < p) {w : X → ℝ} (hw_nn : ∀ x, 0 ≤ w x) {c₀ lam₀ : ℝ} (hc₀ : 0 < c₀)
    (hcc : ∀ φ : X → ℝ, Set.Finite (Function.support φ) →
      c₀ * ∑' x, w x * |φ x| ^ p * m x + lam₀ * ellPNorm m p φ ^ p ≤ pEnergy G p φ) :
    ∃ C > 0, ∀ f, InH01p G m p f →
      Summable (fun x ↦ |f x| ^ p * w x * m x) ∧
        C * ∑' x, |f x| ^ p * w x * m x ≤ pEnergy G p f + ellPNorm m p f ^ p := by
  let : Fact (∀ x, 0 < m x) := ⟨hm⟩; let : Fact (1 ≤ p) := ⟨hp.le⟩
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  let M : ℝ := max 1 (-lam₀); have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨c₀ / M, div_pos hc₀ hM_pos, fun f hf ↦ ?_⟩
  obtain ⟨hf_in, φ, hφ_supp, hφ_in, hφ_tend⟩ := (inH01p_def G m p f).mp hf
  let fH : H1p G m p := ⟨f, hf_in.1, hf_in.2⟩
  let φH : ℕ → H1p G m p := fun n ↦ ⟨φ n, (hφ_in n).1, (hφ_in n).2⟩
  have hφH_tend : Tendsto φH atTop (𝓝 fH) := tendsto_iff_norm_sub_tendsto_zero.mpr (by
    have hcomp := (Real.continuous_rpow_const (one_div_nonneg.mpr hp0.le)).continuousAt.tendsto.comp
      (hφ_tend.congr fun n ↦ by simpa [fH, φH] using (H1p.norm_rpow_eq G m p (fH - φH n)).symm)
    rw [Function.comp_def, Real.zero_rpow (one_div_pos.mpr hp0).ne'] at hcomp
    simpa [norm_sub_rev] using hcomp.congr fun n ↦ by
      rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one])
  have henergy_tend : Tendsto (fun n ↦ pEnergy G p (φ n) + ellPNorm m p (φ n) ^ p) atTop
      (𝓝 (pEnergy G p f + ellPNorm m p f ^ p)) := by
    rw [← H1p.norm_rpow_eq G m p fH]
    exact ((Real.continuous_rpow_const hp0.le).continuousAt.tendsto.comp hφH_tend.norm).congr'
      (Eventually.of_forall fun n ↦ H1p.norm_rpow_eq G m p (φH n))
  have hnn : ∀ g : X → ℝ, ∀ x, 0 ≤ c₀ * (|g x| ^ p * w x * m x) := fun g x ↦
    mul_nonneg hc₀.le (mul_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hw_nn x))
      (hm x).le)
  have hENN : ∑' x, ENNReal.ofReal (c₀ * (|f x| ^ p * w x * m x)) ≤
      ENNReal.ofReal (M * (pEnergy G p f + ellPNorm m p f ^ p)) := by
    have hfatou : ∑' x, ENNReal.ofReal (c₀ * (|f x| ^ p * w x * m x)) ≤
        Filter.liminf (fun n ↦ ∑' x, ENNReal.ofReal (c₀ * (|φ n x| ^ p * w x * m x))) atTop :=
      (tsum_le_tsum fun x ↦ (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (Tendsto.const_mul _ (Tendsto.mul_const _ (Tendsto.mul_const _
          ((Real.continuous_rpow_const hp0.le).continuousAt.tendsto.comp
            (H1p.tendsto_apply_of_tendsto G m p hφH_tend x).abs))))).liminf_eq.symm.le).trans
        (tsum_liminf_le_liminf_tsum'' _)
    refine hfatou.trans ((Filter.liminf_le_liminf (Eventually.of_forall fun n ↦ ?_)).trans_eq
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (henergy_tend.const_mul M)).liminf_eq)
    rw [← ENNReal.ofReal_tsum_of_nonneg (hnn _) (summable_of_ne_finset_zero
      (s := (hφ_supp n).toFinset) fun x hx ↦ by
        have hφ0 : φ n x = 0 := by by_contra hne; exact hx ((hφ_supp n).mem_toFinset.mpr hne)
        rw [hφ0, abs_zero, Real.zero_rpow hp0.ne', zero_mul, zero_mul, mul_zero])]
    refine ENNReal.ofReal_le_ofReal ?_; have h1 := hcc (φ n) (hφ_supp n)
    have h3 : pEnergy G p (φ n) + (-lam₀) * ellPNorm m p (φ n) ^ p ≤
        M * pEnergy G p (φ n) + M * ellPNorm m p (φ n) ^ p :=
      add_le_add (le_mul_of_one_le_left (pEnergy_nonneg _ _ _) (le_max_left _ _))
        (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (Real.rpow_nonneg (ellPNorm_nonneg _ _ _) _))
    rw [tsum_mul_left, (tsum_congr fun x ↦ by ring :
      (∑' x, |φ n x| ^ p * w x * m x) = ∑' x, w x * |φ n x| ^ p * m x)]
    linarith
  have hsum_c : Summable fun x ↦ c₀ * (|f x| ^ p * w x * m x) := by
    have hlt : (∑' x, ENNReal.ofReal (c₀ * (|f x| ^ p * w x * m x))) < ⊤ :=
      lt_of_le_of_lt hENN ENNReal.ofReal_lt_top
    change (∑' x, ((Real.toNNReal (c₀ * (|f x| ^ p * w x * m x)) : ℝ≥0) : ℝ≥0∞)) < ⊤ at hlt
    rw [lt_top_iff_ne_top, ENNReal.tsum_coe_ne_top_iff_summable, ← NNReal.summable_coe] at hlt
    simpa [Real.coe_toNNReal _ (hnn f _)] using hlt
  refine ⟨by simpa [hc₀.ne'] using hsum_c.mul_left c₀⁻¹, ?_⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg (hnn f) hsum_c] at hENN
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hENN
  rw [ENNReal.toReal_ofReal (tsum_nonneg (hnn f)),
    ENNReal.toReal_ofReal (mul_nonneg hM_pos.le (add_nonneg (pEnergy_nonneg _ _ _)
      (Real.rpow_nonneg (ellPNorm_nonneg _ _ _) _))), tsum_mul_left] at hreal
  exact ((mul_le_mul_of_nonneg_left hreal (inv_nonneg.mpr hM_pos.le)).trans_eq
    (by rw [← mul_assoc, inv_mul_cancel₀ hM_pos.ne', one_mul])).trans_eq' (by ring)

private lemma memEllPPGradDiv_sqrt_of_summable (G : WeightedGraph X) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) {p : ℝ} (hp : 0 < p) {h f : X → ℝ} (hh_pos : ∀ x, 0 < h x)
    (hh_p2 : InFormalDomain G (p / 2 + 1) h)
    (hsum : Summable fun x ↦ |f x| ^ p *
      (pGrad G m p (fun y ↦ Real.sqrt (h y)) x ^ p / h x ^ (p / 2)) * m x) :
    MemEllPPGradDiv G m p (fun x ↦ Real.sqrt (h x)) f := by
  have hgrad_lt := (pGradENN_lt_top_iff_inFormalDomain G hm hp _).mpr
    (inFormalDomain_add_one_sqrt_of_inFormalDomain G hp.le (fun x ↦ (hh_pos x).le) hh_p2)
  refine ⟨fun x htop ↦ absurd htop (hgrad_lt x).ne, (memEllP_iff_summable hm p _).mpr
    (hsum.congr fun x ↦ ?_)⟩
  have hg : 0 ≤ pGrad G m p (fun y ↦ Real.sqrt (h y)) x := pGrad_nonneg _ _ _ _ _
  have hrpow : Real.sqrt (h x) ^ p = h x ^ (p / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (hh_pos x).le]; ring_nf
  rw [abs_mul, abs_of_nonneg (div_nonneg hg (Real.sqrt_pos.mpr (hh_pos x)).le),
    Real.mul_rpow (div_nonneg hg (Real.sqrt_pos.mpr (hh_pos x)).le) (abs_nonneg _),
    Real.div_rpow hg (Real.sqrt_pos.mpr (hh_pos x)).le, hrpow]; ring

private lemma ratio_c0_pos {p K₀ : ℝ} (hp : 1 < p) :
    0 < min 1 ((p - 1) * (max 1 ((1 + Real.sqrt K₀) / 2)) ^ (p - 2)) :=
  lt_min zero_lt_one (mul_pos (sub_pos.mpr hp)
    (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) _))

/-- Boundary Hardy inequality for `2 ≤ p` with weight `|∇ h^{1/2}|^p / h^{p/2}` extended to
`H_0^{1,p}(X, m)`. -/
theorem hardy_sqrt_le_pEnergy_H01p_of_two_le (G : WeightedGraph X) {m : X → ℝ} (hm : ∀ x, 0 < m x)
    {p : ℝ} (hp : 2 ≤ p) {h : X → ℝ} (hh_pos : ∀ x, 0 < h x) (hh_p : InFormalDomain G p h)
    (hh_p2 : InFormalDomain G (p / 2 + 1) h) {K : Set X} (hK_fin : K.Finite) {lam : ℝ}
    (hlam : ∀ x ∉ K, lam * h x ^ (p - 1) ≤ pLaplacian G m p h x) :
    ∃ C > 0, ∀ f, InH01p G m p f →
      Summable (fun x ↦ |f x| ^ p *
        (pGrad G m p (fun y ↦ Real.sqrt (h y)) x ^ p / h x ^ (p / 2)) * m x) ∧
        C * ∑' x, |f x| ^ p *
          (pGrad G m p (fun y ↦ Real.sqrt (h y)) x ^ p / h x ^ (p / 2)) * m x ≤
          pEnergy G p f + ellPNorm m p f ^ p :=
  have ⟨_, hlam₀⟩ := exists_lam_le_of_finite_except G m hh_pos hK_fin hlam
  hardy_H01p_of_cc_bound G hm (by linarith)
    (fun x ↦ div_nonneg (Real.rpow_nonneg (pGrad_nonneg _ _ _ _ _) _)
      (Real.rpow_nonneg (hh_pos x).le _))
    (c₀ := 1 / p) (lam₀ := _ / (p * 2 ^ (p - 2))) (one_div_pos.mpr (by linarith))
    fun φ hsupp ↦ hardy_sqrt_le_pEnergy_of_two_le G hm hp hh_pos hh_p hh_p2 hlam₀ φ hsupp

/-- Inclusion `H_0^{1,p}(X, m) ⊆ {f ∈ H^{1,p}(X, m) | (|∇ h^{1/2}| / h^{1/2}) f ∈ ℓ^p(X, m)}`
for `2 ≤ p`. -/
theorem inH01p_subset_memEllPPGradDiv_sqrt_of_two_le (G : WeightedGraph X) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) {p : ℝ} (hp : 2 ≤ p) {h : X → ℝ} (hh_pos : ∀ x, 0 < h x)
    (hh_p : InFormalDomain G p h) (hh_p2 : InFormalDomain G (p / 2 + 1) h) {K : Set X}
    (hK_fin : K.Finite) {lam : ℝ} (hlam : ∀ x ∉ K, lam * h x ^ (p - 1) ≤ pLaplacian G m p h x)
    {f : X → ℝ} (hf : InH01p G m p f) :
    InH1p G m p f ∧ MemEllPPGradDiv G m p (fun x ↦ Real.sqrt (h x)) f :=
  have ⟨_, _, hH⟩ := hardy_sqrt_le_pEnergy_H01p_of_two_le G hm hp hh_pos hh_p hh_p2 hK_fin hlam
  ⟨hf.1, memEllPPGradDiv_sqrt_of_summable G hm (by linarith) hh_pos hh_p2 (hH f hf).1⟩

/-- Repaired boundary square-root Hardy inequality for all `1 < p` under an edge-ratio bound
`h(x) / h(y) ≤ K'`. -/
theorem hardy_sqrt_le_pEnergy_H01p_of_ratio_bdd (G : WeightedGraph X) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) {p : ℝ} (hp : 1 < p) {h : X → ℝ} (hh_pos : ∀ x, 0 < h x)
    (hh_p : InFormalDomain G p h) (hh_p2 : InFormalDomain G (p / 2 + 1) h) {K : Set X}
    (hK_fin : K.Finite) {lam : ℝ} (hlam : ∀ x ∉ K, lam * h x ^ (p - 1) ≤ pLaplacian G m p h x)
    (hratio : ∃ K' : ℝ, ∀ x y, G.Adj x y → h x / h y ≤ K') :
    ∃ C > 0, ∀ f, InH01p G m p f →
      Summable (fun x ↦ |f x| ^ p *
        (pGrad G m p (fun y ↦ Real.sqrt (h y)) x ^ p / h x ^ (p / 2)) * m x) ∧
        C * ∑' x, |f x| ^ p *
          (pGrad G m p (fun y ↦ Real.sqrt (h y)) x ^ p / h x ^ (p / 2)) * m x ≤
          pEnergy G p f + ellPNorm m p f ^ p :=
  have ⟨_, hlam₀⟩ := exists_lam_le_of_finite_except G m hh_pos hK_fin hlam
  have ⟨K', hK'⟩ := hratio
  hardy_H01p_of_cc_bound G hm hp
    (fun x ↦ div_nonneg (Real.rpow_nonneg (pGrad_nonneg _ _ _ _ _) _)
      (Real.rpow_nonneg (hh_pos x).le _))
    (c₀ := min 1 ((p - 1) * (max 1 ((1 + Real.sqrt (max K' 1)) / 2)) ^ (p - 2)) / p)
    (lam₀ := _ / (p * 2 ^ (p - 2))) (div_pos (ratio_c0_pos hp) (lt_trans zero_lt_one hp))
    fun φ hsupp ↦ hardy_sqrt_le_pEnergy_of_ratio_bdd G hm hp hh_pos hh_p hh_p2 hlam₀
      (fun x y hadj ↦ (div_le_iff₀ (hh_pos x)).mp
        ((hK' y x (G.adj_symm hadj)).trans (le_max_left _ _))) φ hsupp

/-- Repaired square-root Sobolev inclusion for all `1 < p` under an edge-ratio bound. -/
theorem inH01p_subset_memEllPPGradDiv_sqrt_of_ratio_bdd (G : WeightedGraph X) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) {p : ℝ} (hp : 1 < p) {h : X → ℝ} (hh_pos : ∀ x, 0 < h x)
    (hh_p : InFormalDomain G p h) (hh_p2 : InFormalDomain G (p / 2 + 1) h) {K : Set X}
    (hK_fin : K.Finite) {lam : ℝ} (hlam : ∀ x ∉ K, lam * h x ^ (p - 1) ≤ pLaplacian G m p h x)
    (hratio : ∃ K' : ℝ, ∀ x y, G.Adj x y → h x / h y ≤ K') {f : X → ℝ} (hf : InH01p G m p f) :
    InH1p G m p f ∧ MemEllPPGradDiv G m p (fun x ↦ Real.sqrt (h x)) f :=
  have ⟨_, _, hH⟩ :=
    hardy_sqrt_le_pEnergy_H01p_of_ratio_bdd G hm hp hh_pos hh_p hh_p2 hK_fin hlam hratio
  ⟨hf.1, memEllPPGradDiv_sqrt_of_summable G hm (lt_trans zero_lt_one hp) hh_pos hh_p2 (hH f hf).1⟩

/-- Boundary Hardy inequality for all `1 < p < ∞` with weight `|∇ h|^p / h^p` under an edge-ratio
bound `h(x) / h(y) ≤ K'`. -/
theorem hardy_le_pEnergy_H01p_of_ratio_bdd (G : WeightedGraph X) {m : X → ℝ} (hm : ∀ x, 0 < m x)
    {p : ℝ} (hp : 1 < p) {h : X → ℝ} (hh_pos : ∀ x, 0 < h x) (hh_p : InFormalDomain G p h)
    (hh_p2 : InFormalDomain G (p / 2 + 1) h) {K : Set X} (hK_fin : K.Finite) {lam : ℝ}
    (hlam : ∀ x ∉ K, lam * h x ^ (p - 1) ≤ pLaplacian G m p h x)
    (hratio : ∃ K' : ℝ, ∀ x y, G.Adj x y → h x / h y ≤ K') :
    ∃ C' > 0, ∀ f, InH01p G m p f →
      Summable (fun x ↦ |f x| ^ p * (pGrad G m p h x ^ p / h x ^ p) * m x) ∧
        C' * ∑' x, |f x| ^ p * (pGrad G m p h x ^ p / h x ^ p) * m x ≤
          pEnergy G p f + ellPNorm m p f ^ p :=
  have ⟨_, hlam₀⟩ := exists_lam_le_of_finite_except G m hh_pos hK_fin hlam
  have ⟨K', hK'⟩ := hratio
  hardy_H01p_of_cc_bound G hm hp
    (fun x ↦ div_nonneg (Real.rpow_nonneg (pGrad_nonneg _ _ _ _ _) _)
      (Real.rpow_nonneg (hh_pos x).le _))
    (c₀ := min 1 ((p - 1) * (max 1 ((1 + Real.sqrt (max K' 1)) / 2)) ^ (p - 2)) /
      (p * 2 ^ p * (max K' 1) ^ (p / 2)))
    (lam₀ := _ / (p * 2 ^ (p - 2))) (div_pos (ratio_c0_pos hp) (by positivity))
    fun φ hsupp ↦ hardy_le_pEnergy_of_ratio_bdd G hm hp hh_pos hh_p hh_p2 hlam₀
      (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
      (fun x y hadj ↦ (div_le_iff₀ (hh_pos x)).mp
        ((hK' y x (G.adj_symm hadj)).trans (le_max_left _ _))) φ hsupp

/-- Inclusion `H_0^{1,p}(X, m) ⊆ {f ∈ H^{1,p}(X, m) | (|∇ h| / h) f ∈ ℓ^p(X, m)}` for all
`1 < p < ∞` under an edge-ratio bound `h(x) / h(y) ≤ K'`. -/
theorem inH01p_subset_memEllPPGradDiv_of_ratio_bdd (G : WeightedGraph X) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) {p : ℝ} (hp : 1 < p) {h : X → ℝ} (hh_pos : ∀ x, 0 < h x)
    (hh_p : InFormalDomain G p h) (hh_p2 : InFormalDomain G (p / 2 + 1) h) {K : Set X}
    (hK_fin : K.Finite) {lam : ℝ} (hlam : ∀ x ∉ K, lam * h x ^ (p - 1) ≤ pLaplacian G m p h x)
    (hratio : ∃ K' : ℝ, ∀ x y, G.Adj x y → h x / h y ≤ K') {f : X → ℝ} (hf : InH01p G m p f) :
    InH1p G m p f ∧ MemEllPPGradDiv G m p h f := by
  obtain ⟨K', hK'⟩ := hratio
  have hgrad_lt := (pGradENN_lt_top_iff_inFormalDomain G hm (lt_trans zero_lt_one hp) h).mpr
    (inFormalDomain_of_adj_ratio_bdd G (by linarith) fun x y hadj ↦ by
      rw [abs_of_pos (hh_pos y), abs_of_pos (hh_pos x)]
      exact (div_le_iff₀ (hh_pos x)).mp (hK' y x (G.adj_symm hadj)))
  obtain ⟨_, _, hH⟩ :=
    hardy_le_pEnergy_H01p_of_ratio_bdd G hm hp hh_pos hh_p hh_p2 hK_fin hlam ⟨K', hK'⟩
  refine ⟨hf.1, fun x htop ↦ absurd htop (hgrad_lt x).ne, (memEllP_iff_summable hm p _).mpr
    ((hH f hf).1.congr fun x ↦ ?_)⟩
  have hg : 0 ≤ pGrad G m p h x := pGrad_nonneg _ _ _ _ _
  rw [abs_mul, abs_of_nonneg (div_nonneg hg (hh_pos x).le),
    Real.mul_rpow (div_nonneg hg (hh_pos x).le) (abs_nonneg _),
    Real.div_rpow hg (hh_pos x).le]; ring

/-- Characterization of `H_0^{1,p}(X, m)` for `2 ≤ p` via `(|∇ δ^{1/2}| / δ^{1/2}) f ∈ ℓ^p(X, m)`.
-/
theorem inH01p_iff_memEllPPGradDiv_sqrt_of_two_le (G : WeightedGraph X) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) {p : ℝ} (hp : 2 ≤ p) {D : ℝ} (hD : 0 < D) [PseudoMetricSpace X]
    (hσ : IsPIntrinsic G m p) (hclosed : IsClosed (cauchyBoundary X))
    (hdeg : ∀ ε > 0, ∀ S ⊆ {x | ε ≤ delta X D x}, Bornology.IsBounded S →
      ∃ C : ℝ, ∀ x ∈ S, G.deg x ≤ C * m x)
    (hsup : ∃ (K : Set X) (lam : ℝ), K.Finite ∧
      ∀ x ∉ K, lam * delta X D x ^ (p - 1) ≤ pLaplacian G m p (delta X D) x) (f : X → ℝ) :
    InH01p G m p f ↔
      InH1p G m p f ∧ MemEllPPGradDiv G m p (fun x ↦ Real.sqrt (delta X D x)) f :=
  have hδ : ∀ x, |delta X D x| ≤ D := fun x ↦
    (abs_of_nonneg (delta_nonneg X D x)).symm ▸ delta_le X hD.le x
  let ⟨_, _, hK, hlam⟩ := hsup
  ⟨fun hf ↦ inH01p_subset_memEllPPGradDiv_sqrt_of_two_le G hm hp
    ((delta_pos_iff_isClosed X hD).mpr hclosed) (inFormalDomain_of_bdd G (by linarith) hδ)
    (inFormalDomain_of_bdd G (by linarith) hδ) hK hlam hf, fun ⟨hfH, hfG⟩ ↦
    inH01p_of_delta_rpow_memEllPPGradDiv G hm (by linarith) hD (α := 1 / 2) (by norm_num)
      hσ hclosed hdeg hfH (by rwa [show (fun x ↦ delta X D x ^ (1 / 2 : ℝ)) =
        fun x ↦ Real.sqrt (delta X D x) from funext fun x ↦ (Real.sqrt_eq_rpow _).symm])⟩

/-- Repaired characterization of `H_0^{1,p}(X, m)` for all `1 < p < ∞` via
`(|∇ δ^{1/2}| / δ^{1/2}) f ∈ ℓ^p(X, m)` under an edge-ratio bound on `delta X D`. -/
theorem inH01p_iff_memEllPPGradDiv_sqrt_of_ratio_bdd (G : WeightedGraph X) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) {p : ℝ} (hp : 1 < p) {D : ℝ} (hD : 0 < D) [PseudoMetricSpace X]
    (hσ : IsPIntrinsic G m p) (hclosed : IsClosed (cauchyBoundary X))
    (hdeg : ∀ ε > 0, ∀ S ⊆ {x | ε ≤ delta X D x}, Bornology.IsBounded S →
      ∃ C : ℝ, ∀ x ∈ S, G.deg x ≤ C * m x)
    (hsup : ∃ (K : Set X) (lam : ℝ), K.Finite ∧
      ∀ x ∉ K, lam * delta X D x ^ (p - 1) ≤ pLaplacian G m p (delta X D) x)
    (hratio : ∃ K' : ℝ, ∀ x y, G.Adj x y → delta X D x / delta X D y ≤ K') (f : X → ℝ) :
    InH01p G m p f ↔
      InH1p G m p f ∧ MemEllPPGradDiv G m p (fun x ↦ Real.sqrt (delta X D x)) f :=
  have hδ : ∀ x, |delta X D x| ≤ D := fun x ↦
    (abs_of_nonneg (delta_nonneg X D x)).symm ▸ delta_le X hD.le x
  let ⟨_, _, hK, hlam⟩ := hsup
  ⟨fun hf ↦ inH01p_subset_memEllPPGradDiv_sqrt_of_ratio_bdd G hm hp
    ((delta_pos_iff_isClosed X hD).mpr hclosed) (inFormalDomain_of_bdd G hp.le hδ)
    (inFormalDomain_of_bdd G (by linarith) hδ) hK hlam hratio hf, fun ⟨hfH, hfG⟩ ↦
    inH01p_of_delta_rpow_memEllPPGradDiv G hm hp hD (α := 1 / 2) (by norm_num)
      hσ hclosed hdeg hfH (by rwa [show (fun x ↦ delta X D x ^ (1 / 2 : ℝ)) =
        fun x ↦ Real.sqrt (delta X D x) from funext fun x ↦ (Real.sqrt_eq_rpow _).symm])⟩

/-- Boundary-distance Hardy inequality (unconditional for all `1 < p < ∞`): if `delta X D` is
superharmonic outside a finite set, has bounded edge ratios, and satisfies
`inf_x |∇ delta|(x) ≥ c₀ > 0`, then `C' * ∑' x, |f x / delta X D x| ^ p * m x ≤ ‖f‖_{H^{1,p}}^p`
for all `f ∈ H_0^{1,p}(X, m)`. -/
theorem hardy_div_delta_le_pEnergy_H01p (G : WeightedGraph X) {m : X → ℝ} (hm : ∀ x, 0 < m x)
    {p : ℝ} (hp : 1 < p) {D : ℝ} (hD : 0 < D) [PseudoMetricSpace X]
    (hclosed : IsClosed (cauchyBoundary X))
    (hsup : ∃ (K : Set X) (lam : ℝ), K.Finite ∧
      ∀ x ∉ K, lam * delta X D x ^ (p - 1) ≤ pLaplacian G m p (delta X D) x)
    (hratio : ∃ K' : ℝ, ∀ x y, G.Adj x y → delta X D x / delta X D y ≤ K')
    (hc0 : ∃ c₀ > 0, ∀ x, c₀ ≤ pGrad G m p (delta X D) x) :
    ∃ C' > 0, ∀ f, InH01p G m p f →
      Summable (fun x ↦ |f x / delta X D x| ^ p * m x) ∧
        C' * ∑' x, |f x / delta X D x| ^ p * m x ≤ pEnergy G p f + ellPNorm m p f ^ p := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hδ_pos : ∀ x, 0 < delta X D x := (delta_pos_iff_isClosed X hD).mpr hclosed
  have hδ : ∀ x, |delta X D x| ≤ D := fun x ↦
    (abs_of_nonneg (delta_nonneg X D x)).symm ▸ delta_le X hD.le x
  obtain ⟨K, lam, hK_fin, hlam⟩ := hsup; obtain ⟨c₀, hc₀_pos, hc₀⟩ := hc0
  obtain ⟨C₀, hC₀_pos, hH⟩ := hardy_le_pEnergy_H01p_of_ratio_bdd G hm hp hδ_pos
    (inFormalDomain_of_bdd G hp.le hδ) (inFormalDomain_of_bdd G (by linarith) hδ)
    hK_fin hlam hratio
  refine ⟨C₀ * c₀ ^ p, mul_pos hC₀_pos (Real.rpow_pos_of_pos hc₀_pos _), fun f hf ↦ ?_⟩
  obtain ⟨hsum_grad, hle_grad⟩ := hH f hf
  have hpt : ∀ x, c₀ ^ p * (|f x / delta X D x| ^ p * m x) ≤
      |f x| ^ p * (pGrad G m p (delta X D) x ^ p / delta X D x ^ p) * m x := fun x ↦ by
    have h1 := Real.rpow_le_rpow hc₀_pos.le (hc₀ x) hp0.le
    rw [abs_div, abs_of_pos (hδ_pos x), Real.div_rpow (abs_nonneg (f x)) (hδ_pos x).le]
    exact (mul_le_mul_of_nonneg_right h1 (mul_nonneg (div_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (Real.rpow_nonneg (hδ_pos x).le _)) (hm x).le)).trans_eq (by ring)
  have hsum_c : Summable fun x ↦ c₀ ^ p * (|f x / delta X D x| ^ p * m x) :=
    Summable.of_nonneg_of_le (fun x ↦ mul_nonneg (Real.rpow_nonneg hc₀_pos.le _)
      (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hm x).le)) hpt hsum_grad
  refine ⟨by simpa [(Real.rpow_pos_of_pos hc₀_pos p).ne'] using hsum_c.mul_left (c₀ ^ p)⁻¹, ?_⟩
  calc (C₀ * c₀ ^ p) * ∑' x, |f x / delta X D x| ^ p * m x
      = C₀ * ∑' x, c₀ ^ p * (|f x / delta X D x| ^ p * m x) := by
          simp_rw [← tsum_mul_left, mul_assoc]
    _ ≤ C₀ * ∑' x, |f x| ^ p * (pGrad G m p (delta X D) x ^ p / delta X D x ^ p) * m x :=
          mul_le_mul_of_nonneg_left (hsum_c.tsum_le_tsum hpt hsum_grad) hC₀_pos.le
    _ ≤ pEnergy G p f + ellPNorm m p f ^ p := hle_grad

/-- Discrete Harris criterion and its converse (unconditional for all `1 < p < ∞`):
`H_0^{1,p}(X, m) = {f ∈ H^{1,p}(X, m) | f / delta ∈ ℓ^p(X, m)}`. -/
theorem inH01p_iff_memEllP_div_delta (G : WeightedGraph X) {m : X → ℝ} (hm : ∀ x, 0 < m x)
    {p : ℝ} (hp : 1 < p) {D : ℝ} (hD : 0 < D) [PseudoMetricSpace X] (hσ : IsPIntrinsic G m p)
    (hclosed : IsClosed (cauchyBoundary X))
    (hdeg : ∀ ε > 0, ∀ S ⊆ {x | ε ≤ delta X D x}, Bornology.IsBounded S →
      ∃ C : ℝ, ∀ x ∈ S, G.deg x ≤ C * m x)
    (hsup : ∃ (K : Set X) (lam : ℝ), K.Finite ∧
      ∀ x ∉ K, lam * delta X D x ^ (p - 1) ≤ pLaplacian G m p (delta X D) x)
    (hratio : ∃ K' : ℝ, ∀ x y, G.Adj x y → delta X D x / delta X D y ≤ K')
    (hc0 : ∃ c₀ > 0, ∀ x, c₀ ≤ pGrad G m p (delta X D) x) (f : X → ℝ) :
    InH01p G m p f ↔ InH1p G m p f ∧ MemEllP m p (fun x ↦ f x / delta X D x) :=
  ⟨fun hf ↦ let ⟨_, _, hH⟩ := hardy_div_delta_le_pEnergy_H01p G hm hp hD hclosed hsup hratio hc0
    ⟨hf.1, (memEllP_iff_summable hm p _).mpr (hH f hf).1⟩,
    fun ⟨hfH, hfD⟩ ↦ inH01p_of_div_delta G hm hp hD hσ hclosed hdeg hfH hfD⟩

end BoundaryHardy

end Papers.arxiv_2303_07092
