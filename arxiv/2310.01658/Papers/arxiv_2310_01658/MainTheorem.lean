module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Eterović, Adele Padgett, "Some
   equations involving the gamma function", arXiv:2310.01658, https://arxiv.org/abs/2310.01658,
   DOI: https://doi.org/10.1090/tran/9361. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_01658.AlgebraicBranches
public import Papers.arxiv_2310_01658.DominantRabinowitsch
public import Papers.arxiv_2310_01658.SectorBoxes

import PaperLib.Analysis.Complex.MultivariableRouche
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Existential Closedness of Euler's Gamma Function on Dominant Varieties and Periodic Points

Formalization of Theorem 1.1 (`\label{thm:ecforgamma}`, lines 106–109, 1053–1114), the reducible
variety sharpness counterexample, and Corollary 4.5 (infinitely many periodic points of every
minimal period `n ≥ 1`, lines 1122–1136) of Sebastian Eterović and Adele Padgett, *Some equations
involving the gamma function*, `arXiv:2310.01658` (`transAMS.tex`),
under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2310.01658».nonempty_inter_gammaGraph_of_prime`,
  `Papers.«arxiv-2310.01658».infinite_inter_gammaGraph_of_prime`: nonempty and infinite intersection
  of `Z(P)` with `graph(Γ)` in `Q_{α,0}^n`.
- `Papers.«arxiv-2310.01658».zariskiDense_inter_gammaGraph_of_prime`,
  `Papers.«arxiv-2310.01658».zariskiDense_inter_gammaGraph`: Theorem 1.1 in both prime-ideal and
  irreducible-variety forms.
- `Papers.«arxiv-2310.01658».not_zariskiDense_reducible_counterexample`: reducible counterexample
  `V = {X₁ = 1} ∪ {Y₁ = 0} ⊆ ℂ²` showing irreducibility is essential in Theorem 1.1.
- `Papers.«arxiv-2310.01658».infinite_minimal_periodicPoints_Gamma`: Corollary 4.5 proving `Γ` has
  infinitely many periodic points of every minimal period `n ≥ 1`.

## Source correspondence

- Theorem 1.1 (`\label{thm:ecforgamma}`, lines 106–109, 1053–1114):
  `zariskiDense_inter_gammaGraph_of_prime`, `zariskiDense_inter_gammaGraph`.
- Corollary 4.5 (`transAMS.tex`, lines 1122–1136): `infinite_minimal_periodicPoints_Gamma`.

## Formalization notes

- Theorem 1.1 requires `V` to be an *irreducible* variety
  (`not_zariskiDense_reducible_counterexample`);
  see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2310_01658

open Complex Filter Metric MvPolynomial Set Topology
open scoped Real

/-! ### 3. Unbounded and Nonempty Intersection with the Graph of `Γ` -/

section NonemptyIntersection

private lemma arc_dom_bound {c_re C_max a r X_dig A_bnd B_bnd : ℝ} {d : ℤ}
    (hc_ge : 1 ≤ c_re) (hc_le : c_re ≤ C_max) (ha_pos : 0 < a) (hX_ge2 : 2 ≤ X_dig)
    (hr_exp16 : Real.exp 16 ≤ r) (hr_quad : (max (4 * A_bnd) (4 * B_bnd) + 2) ^ 2 ≤ r)
    (hA_le : X_dig * C_max + 5 + |Real.log (a / 4)| + 1 ≤ A_bnd)
    (hB_le : 2 * (X_dig + |(d - 1 : ℝ)| + 1) ≤ B_bnd)
    (hAbnd_pos : 0 < A_bnd) :
    X_dig * Real.log (c_re * r) + 5 + |Real.log ((a / 4) * r ^ (d - 1))| < r / 2 := by
  have hr_gt16 : 16 < r :=
    lt_of_lt_of_le (by linarith [Real.add_one_lt_exp (by norm_num : (16 : ℝ) ≠ 0)]) hr_exp16
  have hr_pos : 0 < r := by linarith
  have hlogr_pos : 0 < Real.log r :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 16) ((Real.le_log_iff_exp_le hr_pos).mpr hr_exp16)
  have hlogρ : Real.log (c_re * r) ≤ C_max + Real.log r := by
    rw [Real.log_mul (by linarith) hr_pos.ne']
    linarith [Real.log_le_sub_one_of_pos (show 0 < c_re by linarith)]
  have hlogrin : |Real.log ((a / 4) * r ^ (d - 1))| ≤
      |Real.log (a / 4)| + |(d - 1 : ℝ)| * Real.log r := by
    have heq : Real.log ((a / 4) * r ^ (d - 1)) =
        Real.log (a / 4) + (d - 1 : ℝ) * Real.log r := by
      rw [Real.log_mul (by linarith) (zpow_ne_zero _ hr_pos.ne'), Real.log_zpow]
      push_cast; rfl
    rw [heq]
    calc |Real.log (a / 4) + (d - 1 : ℝ) * Real.log r|
        ≤ |Real.log (a / 4)| + |(d - 1 : ℝ) * Real.log r| := abs_add_le _ _
      _ = |Real.log (a / 4)| + |(d - 1 : ℝ)| * Real.log r := by
          rw [abs_mul, abs_of_pos hlogr_pos]
  set s : ℝ := Real.sqrt r
  have hs_ge : max (4 * A_bnd) (4 * B_bnd) + 2 ≤ s := by
    have h1 : Real.sqrt ((max (4 * A_bnd) (4 * B_bnd) + 2) ^ 2) ≤ s := Real.sqrt_le_sqrt hr_quad
    rwa [Real.sqrt_sq (by linarith [le_max_left (4 * A_bnd) (4 * B_bnd)])] at h1
  have hs_gtA : 4 * A_bnd < s := by linarith [le_max_left (4 * A_bnd) (4 * B_bnd)]
  have hs_gtB : 4 * B_bnd < s := by linarith [le_max_right (4 * A_bnd) (4 * B_bnd)]
  have hs_gt2 : 2 < s := by linarith [le_max_left (4 * A_bnd) (4 * B_bnd)]
  have hs_sq : s ^ 2 = r := Real.sq_sqrt hr_pos.le
  have hA_lt : A_bnd < r / 4 := by nlinarith
  have hB_lt : B_bnd * s < r / 4 := by nlinarith
  have hterm_log : (X_dig + |(d - 1 : ℝ)|) * Real.log r ≤ B_bnd * s := by
    have h1 : Real.log r ≤ 2 * s := log_le_two_sqrt hr_pos
    have h2 : 2 * (X_dig + |(d - 1 : ℝ)|) ≤ B_bnd := by linarith
    calc (X_dig + |(d - 1 : ℝ)|) * Real.log r
        ≤ (X_dig + |(d - 1 : ℝ)|) * (2 * s) :=
          mul_le_mul_of_nonneg_left h1 (by linarith [abs_nonneg (d - 1 : ℝ)])
      _ = 2 * (X_dig + |(d - 1 : ℝ)|) * s := by ring
      _ ≤ B_bnd * s := mul_le_mul_of_nonneg_right h2 (by linarith)
  have hX_logρ : X_dig * Real.log (c_re * r) ≤ X_dig * C_max + X_dig * Real.log r := by
    calc X_dig * Real.log (c_re * r) ≤ X_dig * (C_max + Real.log r) :=
          mul_le_mul_of_nonneg_left hlogρ (by linarith)
      _ = X_dig * C_max + X_dig * Real.log r := by ring
  linarith

private lemma exists_arc_center_in_sectorPolydisk {n : ℕ} (last : Fin n) {c : Fin n → ℂ}
    {ε M N R₀ X_dig : ℝ} {a b : Fin n → ℝ} {d : Fin n → ℤ}
    (hc_last : c last = 1) (hc_real : ∀ k, 1 ≤ (c k).re ∧ (c k).im = 0)
    (hε_pos : 0 < ε) (hM_inv : 1 / ε < M) (ha_pos : ∀ i, 0 < a i) (hX_ge2 : 2 ≤ X_dig) :
    ∃ (r C_max : ℝ) (ξ : Fin n → ℂ),
      (∀ k, (c k).re ≤ C_max) ∧
      16 < r ∧ M + 5 ≤ r ∧ N + 1 ≤ r ∧ R₀ + 5 ≤ r ∧
      16 * (1 + C_max) / ε < r ∧ (∀ i, 8 * b i / a i ≤ r) ∧
      ‖ξ last‖ = r ∧ (∀ i, ‖ξ i‖ = (c i).re * r) ∧
      (∀ i, ξ i ∈ Complex.gammaQuadrant) ∧ (∀ i, X_dig ≤ (ξ i).re) ∧
      (∀ i, ‖Complex.Gamma (ξ i)‖ = (a i / 4) * r ^ (d i - 1)) ∧
      (∀ k, ‖ξ k / ξ last - c k‖ < ε / 2) ∧
      ξ ∈ sectorPolydisk last c ε 0 (Real.pi / 2) := by
  have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨last, Finset.mem_univ last⟩
  set C_max : ℝ := Finset.univ.sup' huniv_ne fun k ↦ (c k).re
  have hC_ge1 : 1 ≤ C_max :=
    (hc_real last).1.trans (Finset.le_sup' (fun k ↦ (c k).re) (Finset.mem_univ last))
  set B_ratio : ℝ := Finset.univ.sup' huniv_ne fun i ↦ 8 * b i / a i
  set fA : Fin n → ℝ := fun i ↦ X_dig * C_max + 5 + |Real.log (a i / 4)| + 1
  set fB : Fin n → ℝ := fun i ↦ 2 * (X_dig + |(d i - 1 : ℝ)| + 1)
  set A_bnd : ℝ := Finset.univ.sup' huniv_ne fA
  set B_bnd : ℝ := Finset.univ.sup' huniv_ne fB
  have hAbnd_pos : 0 < A_bnd := by
    have h0 : 0 < fA last := by
      dsimp only [fA]; have : 0 ≤ |Real.log (a last / 4)| := abs_nonneg _; nlinarith
    exact h0.trans_le (Finset.le_sup' fA (Finset.mem_univ last))
  set r_quad : ℝ := (max (4 * A_bnd) (4 * B_bnd) + 2) ^ 2
  set r : ℝ := max (max (max (Real.exp 16) (M + 5)) (max (N + 1) (R₀ + 5)))
    (max (max (Real.exp (16 * C_max / ε) + 1) (16 * (1 + C_max) / ε + 1)) (max B_ratio r_quad))
  have hrL : max (max (Real.exp 16) (M + 5)) (max (N + 1) (R₀ + 5)) ≤ r := le_max_left _ _
  have hrR : max (max (Real.exp (16 * C_max / ε) + 1) (16 * (1 + C_max) / ε + 1))
      (max B_ratio r_quad) ≤ r := le_max_right _ _
  have hr_exp16 : Real.exp 16 ≤ r := ((le_max_left _ _).trans (le_max_left _ _)).trans hrL
  have hr_M5 : M + 5 ≤ r := ((le_max_right _ _).trans (le_max_left _ _)).trans hrL
  have hr_N : N + 1 ≤ r := ((le_max_left _ _).trans (le_max_right _ _)).trans hrL
  have hr_R₀ : R₀ + 5 ≤ r := ((le_max_right _ _).trans (le_max_right _ _)).trans hrL
  have hr_expε : Real.exp (16 * C_max / ε) < r :=
    lt_of_lt_of_le (by linarith) (((le_max_left _ _).trans (le_max_left _ _)).trans hrR)
  have hr_divε : 16 * (1 + C_max) / ε < r :=
    lt_of_lt_of_le (by linarith) (((le_max_right _ _).trans (le_max_left _ _)).trans hrR)
  have hr_Bratio : B_ratio ≤ r := ((le_max_left _ _).trans (le_max_right _ _)).trans hrR
  have hr_quad : r_quad ≤ r := ((le_max_right _ _).trans (le_max_right _ _)).trans hrR
  have hr_gt16 : 16 < r :=
    lt_of_lt_of_le (by linarith [Real.add_one_lt_exp (by norm_num : (16 : ℝ) ≠ 0)]) hr_exp16
  have hr_pos : 0 < r := by linarith
  have hlogr_pos : 0 < Real.log r :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 16) ((Real.le_log_iff_exp_le hr_pos).mpr hr_exp16)
  have hex_arc (i : Fin n) :=
    exists_arc_point_norm_Gamma_eq (ρ := (c i).re * r) hr_exp16
      (le_mul_of_one_le_left hr_pos.le (hc_real i).1)
      (mul_pos (by linarith [ha_pos i]) (zpow_pos hr_pos _)) hX_ge2
      (arc_dom_bound (hc_real i).1 (Finset.le_sup' (fun k ↦ (c k).re) (Finset.mem_univ i))
        (ha_pos i) hX_ge2 hr_exp16 hr_quad (Finset.le_sup' fA (Finset.mem_univ i))
        (Finset.le_sup' fB (Finset.mem_univ i)) hAbnd_pos)
  choose t htIcc hξQ hξre hξnorm hξarg hξG using hex_arc
  let ξ : Fin n → ℂ := fun i ↦ (((c i).re * r : ℝ) : ℂ) * Complex.exp ((t i : ℂ) * I)
  have hξ_last_norm : ‖ξ last‖ = r := by simpa [ξ, hc_last] using hξnorm last
  have hξ_ratio (k : Fin n) : ‖ξ k / ξ last - c k‖ < ε / 2 := by
    have hck_eq : (((c k).re : ℝ) : ℂ) = c k :=
      Complex.ext (by simp) (by simp [(hc_real k).2])
    have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr_pos.ne'
    have hdiv : ξ k / ξ last = c k * Complex.exp (((t k - t last : ℝ) : ℂ) * I) := by
      dsimp only [ξ]
      rw [hc_last, Complex.one_re, one_mul, Complex.ofReal_mul, hck_eq,
        show (((t k - t last : ℝ) : ℂ) * I) = (t k : ℂ) * I - (t last : ℂ) * I by push_cast; ring,
        Complex.exp_sub]
      field_simp [hrC, Complex.exp_ne_zero _]
    rw [hdiv, show c k * Complex.exp (((t k - t last : ℝ) : ℂ) * I) - c k =
        c k * (Complex.exp (((t k - t last : ℝ) : ℂ) * I) - 1) by ring, norm_mul]
    have hck_norm : ‖c k‖ = (c k).re := by
      conv_lhs => rw [← hck_eq]
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [(hc_real k).1])]
    have htdiff : |t k - t last| ≤ 8 / Real.log r := by
      have htk_le (j : Fin n) : t j ≤ Real.pi / 2 := (htIcc j).2.trans (by
        have hcj_pos : 0 < (c j).re := by linarith [(hc_real j).1]
        have : 0 < 1 / ((c j).re * r) := by positivity
        linarith)
      rw [abs_le]
      exact ⟨by linarith [(htIcc k).1, htk_le last], by linarith [(htIcc last).1, htk_le k]⟩
    have hlogr_gt : 16 * C_max / ε < Real.log r := (Real.lt_log_iff_exp_lt hr_pos).mpr hr_expε
    have hck_le : (c k).re ≤ C_max := Finset.le_sup' (fun j ↦ (c j).re) (Finset.mem_univ k)
    calc ‖c k‖ * ‖Complex.exp (((t k - t last : ℝ) : ℂ) * I) - 1‖
        ≤ (c k).re * (8 / Real.log r) := by
          rw [hck_norm]
          exact mul_le_mul_of_nonneg_left ((norm_exp_mul_I_sub_one_le _).trans htdiff)
            (by linarith [(hc_real k).1])
      _ ≤ C_max * (8 / Real.log r) := mul_le_mul_of_nonneg_right hck_le (by positivity)
      _ < ε / 2 := by
          rw [mul_div_assoc', div_lt_iff₀ hlogr_pos]
          linarith [(div_lt_iff₀ hε_pos).mp hlogr_gt]
  have hξ_mem : ξ ∈ sectorPolydisk last c ε 0 (Real.pi / 2) := by
    rw [mem_sectorPolydisk_iff, mem_projPolydisk_iff]
    refine ⟨⟨by rw [hξ_last_norm]; linarith, fun k ↦ (hξ_ratio k).trans (by linarith)⟩, ?_⟩
    exact arg_mem_Ioo_of_mem_gammaQuadrant (hξQ last)
  refine ⟨r, C_max, ξ, fun k ↦ Finset.le_sup' (fun j ↦ (c j).re) (Finset.mem_univ k),
    hr_gt16, hr_M5, hr_N, hr_R₀, hr_divε,
    fun i ↦ (Finset.le_sup' (fun j ↦ 8 * b j / a j) (Finset.mem_univ i)).trans hr_Bratio,
    hξ_last_norm, hξnorm, hξQ, hξre, hξG, hξ_ratio, hξ_mem⟩

private lemma exists_zero_in_gammaBox_product {n : ℕ} {U : Set (Fin n → ℂ)}
    {A : Fin n → (Fin n → ℂ) → ℂ} {ξ β : Fin n → ℂ} {r_in R : Fin n → ℝ}
    (hβQ : ∀ i, β i ∈ Complex.gammaQuadrant)
    (hrin_pos : ∀ i, 0 < r_in i)
    (hA_ne : ∀ i, A i ξ ≠ 0)
    (hrin_lt : ∀ i, r_in i < ‖A i ξ‖ / 4)
    (hR_ge : ∀ i, 2 * ‖A i ξ‖ ≤ R i)
    (hβ_Gnorm : ∀ i, ‖Complex.Gamma (β i)‖ = r_in i)
    (hβ_dir : ∀ i, Complex.Gamma (β i) = -(((r_in i / ‖A i ξ‖ : ℝ) : ℂ) * A i ξ))
    (hA_cont : ∀ i, ContinuousOn (A i) U)
    (hcl_sub : closure (Set.univ.pi fun i ↦ gammaBox (β i) (R i)) ⊆ U)
    (hshift : ∀ z ∈ closure (Set.univ.pi fun i ↦ gammaBox (β i) (R i)),
      ∀ i, ‖A i z - A i ξ‖ < ‖A i ξ‖ / 4) :
    ∃ w ∈ Set.univ.pi (fun i ↦ gammaBox (β i) (R i)),
      ∀ i, Complex.Gamma (w i) = A i w := by
  let Ω_coord : Fin n → Set ℂ := fun i ↦ gammaBox (β i) (R i)
  let Ω : Set (Fin n → ℂ) := Set.univ.pi Ω_coord
  have hR_gt (i : Fin n) : ‖Complex.Gamma (β i)‖ < R i := by
    rw [hβ_Gnorm i]
    linarith [hrin_lt i, hR_ge i, norm_pos_iff.mpr (hA_ne i)]
  have hcl_sub_Q (i : Fin n) : closure (Ω_coord i) ⊆ Complex.gammaQuadrant := fun z hz ↦ by
    rw [closure_gammaBox (hβQ i) (hR_gt i)] at hz
    exact hz.1
  let φ : Fin n → ℂ → ℂ := fun i z ↦ Complex.Gamma z - A i ξ
  let g : (Fin n → ℂ) → (Fin n → ℂ) := fun z i ↦ Complex.Gamma (z i) - A i z
  have huniq (i : Fin n) : ∃! z : ℂ, z ∈ Ω_coord i ∧ Complex.Gamma z = A i ξ :=
    existsUnique_Gamma_eq_in_gammaBox_of_opposite_ray (hβQ i) (hrin_pos i)
      (by linarith [hrin_lt i, norm_pos_iff.mpr (hA_ne i)])
      (by linarith [hR_ge i, norm_pos_iff.mpr (hA_ne i)]) (hβ_dir i)
  choose x₀ hx₀_spec hx₀_uniq using huniq
  have hφ_cont (i : Fin n) : ContinuousOn (φ i) (closure (Ω_coord i)) := fun z hz ↦
    ((Complex.hasDerivAt_Gamma_of_mem (hcl_sub_Q i hz)).continuousAt.sub continuousAt_const)
      |>.continuousWithinAt
  have hg_cont : ContinuousOn g (closure Ω) := by
    refine continuousOn_pi.2 fun i ↦ ContinuousOn.sub ?_ ((hA_cont i).mono hcl_sub)
    have hG_cont : ContinuousOn Complex.Gamma (closure (Ω_coord i)) := fun z hz ↦
      (Complex.hasDerivAt_Gamma_of_mem (hcl_sub_Q i hz)).continuousAt.continuousWithinAt
    refine hG_cont.comp (continuous_apply i).continuousOn fun z hz ↦ ?_
    rw [closure_pi_set] at hz; exact hz i trivial
  have hrouche : ∀ z ∈ frontier Ω, ∃ i : Fin n, ‖g z i - φ i (z i)‖ < ‖φ i (z i)‖ := by
    intro z hz
    rw [mem_frontier_univ_pi_iff (fun i ↦ isOpen_gammaBox (hβQ i) (hR_gt i))] at hz
    obtain ⟨hcl, i, hi_fr⟩ := hz
    refine ⟨i, ?_⟩
    rw [frontier_gammaBox_eq_gammaBoxBoundary (hβQ i) (hR_gt i)] at hi_fr
    have hz_cl : z ∈ closure Ω := by rw [closure_pi_set]; exact fun j _ ↦ hcl j
    have hdiff : g z i - φ i (z i) = -(A i z - A i ξ) := by dsimp only [g, φ]; ring
    rw [hdiff, norm_neg]
    have hbdry := min_le_norm_Gamma_sub_on_gammaBoxBoundary (hβQ i) (hrin_pos i) (hA_ne i)
      (hβ_dir i) hi_fr
    have hmin_ge : ‖A i ξ‖ / 4 ≤ min (‖A i ξ‖ - r_in i) (R i - ‖A i ξ‖) :=
      le_min (by linarith [hrin_lt i, norm_pos_iff.mpr (hA_ne i)])
        (by linarith [hR_ge i, norm_pos_iff.mpr (hA_ne i)])
    exact (hshift z hz_cl i).trans_le (hmin_ge.trans hbdry)
  obtain ⟨w, hwΩ, hgw⟩ := Complex.exists_eq_zero_of_multivariableRouche_product
    (fun i ↦ isOpen_gammaBox (hβQ i) (hR_gt i))
    (fun i ↦ isBounded_gammaBox (hβQ i) (hR_gt i))
    (φ := φ) (φ' := fun i ↦ Complex.Gamma (x₀ i) * Complex.digamma (x₀ i)) (x₀ := x₀)
    hφ_cont (fun i ↦ (hx₀_spec i).1)
    (fun i ↦ sub_eq_zero.mpr (hx₀_spec i).2)
    (fun i z hz hφz ↦ hx₀_uniq i z ⟨hz, sub_eq_zero.mp hφz⟩)
    (fun i ↦ (Complex.hasDerivAt_Gamma_of_mem
      (hcl_sub_Q i (subset_closure (hx₀_spec i).1))).sub_const _)
    (fun i ↦ mul_ne_zero
      (Complex.Gamma_ne_zero (Complex.nonpole_of_mem_gammaQuadrant
        (hcl_sub_Q i (subset_closure (hx₀_spec i).1))))
      (Complex.digamma_ne_zero_of_re_pos_of_im_pos
        (Real.gammaMinPos_pos.trans
          (Complex.mem_gammaQuadrant_iff.mp (hcl_sub_Q i (subset_closure (hx₀_spec i).1))).1)
        (Complex.mem_gammaQuadrant_iff.mp (hcl_sub_Q i (subset_closure (hx₀_spec i).1))).2))
    hg_cont hrouche
  exact ⟨w, hwΩ, fun i ↦ sub_eq_zero.mp (congrFun hgw i)⟩

private lemma exists_mem_inter_gammaGraph_of_prime_gt {n : ℕ} (hn : 1 ≤ n)
    {P : Ideal (MvPolynomial (Fin n ⊕ Fin n) ℂ)} [P.IsPrime]
    (hdom : P.comap (inclX n).toRingHom = ⊥)
    (hY0 : ∀ i : Fin n, MvPolynomial.X (Sum.inr i) ∉ P) (R₀ : ℝ) :
    ∃ p ∈ MvPolynomial.zeroLocus ℂ P ∩ gammaGraphSet n, R₀ < ‖firstProj p‖ := by
  classical
  let last : Fin n := ⟨n - 1, by omega⟩
  obtain ⟨c, ε, M, A, a, b, d, _, _, hc_last, hc_real, hε_pos, _, hM_inv, _,
    ha_pos, _, hA_an, hA_memV, hA_asympt, _, _, hA_shift⟩ :=
    exists_analyticBranches_at_infinity hn hdom hY0
  obtain ⟨N, _, hN_shift⟩ := hA_shift 4 (by norm_num)
  obtain ⟨X₀, hX₀⟩ := (Real.tendsto_digamma_atTop.eventually_ge_atTop (16 * Real.pi))
    |>.exists_forall_of_atTop
  set X_dig : ℝ := max X₀ 2
  have hX_ge2 : 2 ≤ X_dig := le_max_right _ _
  have hX_dig (x : ℝ) (hx : X_dig ≤ x) : 16 * Real.pi ≤ Real.digamma x :=
    hX₀ x ((le_max_left _ _).trans hx)
  obtain ⟨r, C_max, ξ, hC_le, hr_gt16, hr_M5, hr_N, hr_R₀, hr_divε, hr_Bratio,
    hξ_last_norm, hξnorm, hξQ, hξre, hξG, hξ_ratio, hξ_mem⟩ :=
    exists_arc_center_in_sectorPolydisk last (N := N) (R₀ := R₀) (b := b) (d := d)
      hc_last hc_real hε_pos hM_inv ha_pos hX_ge2
  have hr_pos : 0 < r := by linarith
  let r_in : Fin n → ℝ := fun i ↦ (a i / 4) * r ^ (d i - 1)
  have hξG_rin (i : Fin n) : ‖Complex.Gamma (ξ i)‖ = r_in i := hξG i
  have hrin_pos (i : Fin n) : 0 < r_in i :=
    mul_pos (by linarith [ha_pos i]) (zpow_pos hr_pos _)
  have hA_bnd (i : Fin n) : a i * r ^ (d i - 1) < ‖A i ξ‖ ∧ ‖A i ξ‖ ≤ b i * r ^ (d i) := by
    have h := hA_asympt ξ hξ_mem (by change M < ‖ξ last‖; rw [hξ_last_norm]; linarith) i
    change a i * ‖ξ last‖ ^ (d i - 1) < ‖A i ξ‖ ∧ ‖A i ξ‖ ≤ b i * ‖ξ last‖ ^ d i at h
    rwa [hξ_last_norm] at h
  have hA_ne (i : Fin n) : A i ξ ≠ 0 :=
    norm_pos_iff.mp ((mul_pos (ha_pos i) (zpow_pos hr_pos _)).trans (hA_bnd i).1)
  have hrin_lt_quarter (i : Fin n) : r_in i < ‖A i ξ‖ / 4 := by
    dsimp only [r_in]; linarith [(hA_bnd i).1]
  have hex_β (i : Fin n) := exists_beta_on_modCurve_opposite (hξQ i) (hA_ne i)
  choose β hβQ hβ_re hβ_norm hβ_dist hβ_Gnorm hβ_dir using hex_β
  let R : Fin n → ℝ := fun i ↦ ‖Complex.Gamma (β i + 2)‖
  have hR_ge (i : Fin n) : 2 * ‖A i ξ‖ ≤ R i := by
    have h1 := norm_Gamma_add_two_ge (hβQ i)
    have hβ_ge_r : r ≤ ‖β i‖ :=
      (le_mul_of_one_le_left hr_pos.le (hc_real i).1).trans ((hξnorm i).symm ▸ hβ_norm i)
    have hpow : r ^ (2 : ℕ) * r ^ (d i - 1) = r * r ^ (d i) := by
      rw [← zpow_natCast r 2, ← zpow_add₀ hr_pos.ne',
        show ((2 : ℕ) : ℤ) + (d i - 1) = 1 + d i by omega, zpow_add₀ hr_pos.ne', zpow_one]
    have h2b : 2 * b i ≤ (a i / 4) * r := by
      linarith [(div_le_iff₀ (ha_pos i)).mp (hr_Bratio i)]
    calc 2 * ‖A i ξ‖ ≤ 2 * (b i * r ^ (d i)) :=
          mul_le_mul_of_nonneg_left (hA_bnd i).2 zero_le_two
      _ = (2 * b i) * r ^ (d i) := by ring
      _ ≤ ((a i / 4) * r) * r ^ (d i) :=
          mul_le_mul_of_nonneg_right h2b (zpow_pos hr_pos (d i)).le
      _ = (a i / 4) * (r * r ^ (d i)) := by ring
      _ = r ^ 2 * r_in i := by dsimp only [r_in]; rw [← hpow]; ring
      _ ≤ ‖β i‖ ^ 2 * ‖Complex.Gamma (β i)‖ := by
          rw [hβ_Gnorm i, hξG_rin i]
          exact mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith) hβ_ge_r) (hrin_pos i).le
      _ ≤ R i := h1
  have hR_gt (i : Fin n) : ‖Complex.Gamma (β i)‖ < R i := by
    rw [hβ_Gnorm i, hξG_rin i]
    linarith [hrin_lt_quarter i, hR_ge i, norm_pos_iff.mpr (hA_ne i)]
  let Ω : Set (Fin n → ℂ) := Set.univ.pi fun i ↦ gammaBox (β i) (R i)
  have hcl_sub_Q (i : Fin n) :
      closure (gammaBox (β i) (R i)) ⊆ Complex.gammaQuadrant := fun z hz ↦ by
    rw [closure_gammaBox (hβQ i) (hR_gt i)] at hz; exact hz.1
  have hcl_norm_sub {z : Fin n → ℂ} (hz : z ∈ closure Ω) : ‖z - ξ‖ ≤ 4 := by
    rw [closure_pi_set] at hz
    rw [pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    intro i
    exact norm_sub_le_four_of_mem_closure_gammaBox (hβQ i) (hX_ge2.trans (hξre i)) (hβ_re i)
      (hX_dig _ (hξre i)) (hX_dig _ ((hξre i).trans (hβ_re i))) (hβ_dist i) (hR_gt i) (hz i trivial)
  have hcl_sub_sec : closure Ω ⊆ sectorPolydisk last c ε 0 (Real.pi / 2) := fun z hz ↦ by
    have hz_last : z last ∈ closure (gammaBox (β last) (R last)) := by
      rw [closure_pi_set] at hz; exact hz last trivial
    exact mem_sectorPolydisk_of_norm_sub_le_four hε_pos hC_le (by linarith) (by linarith) hr_divε
      hξ_last_norm hξnorm hξ_ratio (hcl_norm_sub hz) (hcl_sub_Q last hz_last)
  obtain ⟨w, hwΩ, hGw⟩ := exists_zero_in_gammaBox_product hβQ hrin_pos hA_ne hrin_lt_quarter hR_ge
    (fun i ↦ (hβ_Gnorm i).trans (hξG_rin i)) (fun i ↦ by rw [← hξG_rin i]; exact hβ_dir i)
    (fun i ↦ (hA_an i).continuousOn) hcl_sub_sec (fun z hz i ↦ by
      have hξnorm_gt : N < ‖ξ‖ := by linarith [hξ_last_norm ▸ norm_le_pi_norm ξ last]
      have h := hN_shift ξ hξ_mem hξnorm_gt (z - ξ) (hcl_norm_sub hz)
        (by simpa [add_sub_cancel] using hcl_sub_sec hz) i
      simpa [add_sub_cancel] using h)
  refine ⟨Sum.elim w (fun i ↦ A i w),
    ⟨hA_memV w (hcl_sub_sec (subset_closure hwΩ)), mem_gammaGraphSet.mpr
      ⟨fun i m ↦ Complex.nonpole_of_mem_gammaQuadrant
          (hcl_sub_Q i (subset_closure (hwΩ i trivial))) m,
       fun i ↦ (hGw i).symm⟩⟩, ?_⟩
  have hlast_ge : r - 4 ≤ ‖w last‖ := by
    have h1 : ‖ξ last‖ ≤ ‖w last‖ + ‖w last - ξ last‖ := by
      simpa only [add_sub_cancel, norm_sub_rev] using norm_add_le (w last) (ξ last - w last)
    have h2 : ‖w last - ξ last‖ ≤ 4 := by
      simpa only [Pi.sub_apply] using
        (norm_le_pi_norm (w - ξ) last).trans (hcl_norm_sub (subset_closure hwΩ))
    linarith [hξ_last_norm]
  have hfst : firstProj (Sum.elim w (fun i ↦ A i w)) = w := by ext i; simp
  rw [hfst]
  exact lt_of_lt_of_le (by linarith) (hlast_ge.trans (norm_le_pi_norm w last))

/-- **Nonempty intersection with the graph of `Γ`**: for every `n ≥ 1` and every prime ideal `P` of
`MvPolynomial (Fin n ⊕ Fin n) ℂ` whose projection onto the first `n` coordinates is dominant
(`P.comap (inclX n).toRingHom = ⊥`) and containing none of the `Y`-variables
`MvPolynomial.X (Sum.inr i)`, the intersection `MvPolynomial.zeroLocus ℂ P ∩ gammaGraphSet n` is
nonempty. -/
theorem nonempty_inter_gammaGraph_of_prime {n : ℕ} (hn : 1 ≤ n)
    {P : Ideal (MvPolynomial (Fin n ⊕ Fin n) ℂ)} [P.IsPrime]
    (hdom : P.comap (inclX n).toRingHom = ⊥)
    (hY0 : ∀ i : Fin n, MvPolynomial.X (Sum.inr i) ∉ P) :
    (MvPolynomial.zeroLocus ℂ P ∩ gammaGraphSet n).Nonempty := by
  obtain ⟨p, hp, _⟩ := exists_mem_inter_gammaGraph_of_prime_gt hn hdom hY0 0
  exact ⟨p, hp⟩

/-- **Infinite intersection with the graph of `Γ`**: under the same hypotheses as
`nonempty_inter_gammaGraph_of_prime`, the intersection
`MvPolynomial.zeroLocus ℂ P ∩ gammaGraphSet n` is infinite. -/
theorem infinite_inter_gammaGraph_of_prime {n : ℕ} (hn : 1 ≤ n)
    {P : Ideal (MvPolynomial (Fin n ⊕ Fin n) ℂ)} [P.IsPrime]
    (hdom : P.comap (inclX n).toRingHom = ⊥)
    (hY0 : ∀ i : Fin n, MvPolynomial.X (Sum.inr i) ∉ P) :
    (MvPolynomial.zeroLocus ℂ P ∩ gammaGraphSet n).Infinite := by
  intro hfin
  let S : Finset (Fin n ⊕ Fin n → ℂ) := hfin.toFinset
  let f : (Fin n ⊕ Fin n → ℂ) → ℝ := fun p ↦ ‖firstProj p‖
  by_cases hne : S.Nonempty
  · let M₀ : ℝ := (S.image f).sup' (hne.image f) id
    obtain ⟨p, hp, hp_gt⟩ := exists_mem_inter_gammaGraph_of_prime_gt hn hdom hY0 M₀
    have hle : f p ≤ M₀ := Finset.le_sup' id (Finset.mem_image_of_mem f (hfin.mem_toFinset.mpr hp))
    dsimp only [f] at hle
    linarith
  · obtain ⟨p, hp, _⟩ := exists_mem_inter_gammaGraph_of_prime_gt hn hdom hY0 0
    exact hne ⟨p, hfin.mem_toFinset.mpr hp⟩

end NonemptyIntersection

/-! ### 4. Main Existential Closedness Theorem and Sharpness Counterexample -/

section MainTheorem

/-- **Existential closedness for `Γ` (prime-ideal form)**: for every `n ≥ 1` and every prime ideal
`P` of `MvPolynomial (Fin n ⊕ Fin n) ℂ` with `P.comap (inclX n).toRingHom = ⊥` and no
constant coordinate (`∀ k c, X k - C c ∉ P`), the intersection
`MvPolynomial.zeroLocus ℂ P ∩ gammaGraphSet n` is Zariski dense in `MvPolynomial.zeroLocus ℂ P`. -/
theorem zariskiDense_inter_gammaGraph_of_prime {n : ℕ} (hn : 1 ≤ n)
    {P : Ideal (MvPolynomial (Fin n ⊕ Fin n) ℂ)} [P.IsPrime]
    (hdom : P.comap (inclX n).toRingHom = ⊥)
    (hnc : ∀ (k : Fin n ⊕ Fin n) (c : ℂ), MvPolynomial.X k - MvPolynomial.C c ∉ P) :
    MvPolynomial.zariskiClosure ℂ (MvPolynomial.zeroLocus ℂ P ∩ gammaGraphSet n) =
      MvPolynomial.zeroLocus ℂ P :=
  zariskiDense_inter_gammaGraph_of_forall_nonempty
    (fun m hm Q hQ hQdom hQnc ↦
      have : Q.IsPrime := hQ
      nonempty_inter_gammaGraph_of_prime hm hQdom fun i ↦ by
        simpa only [map_zero, sub_zero] using hQnc (Sum.inr i) 0)
    hn hdom hnc

/-- **Existential closedness for `Γ` (variety form)**: let `n ≥ 1` and let `V ⊆ ℂ^{2n}` be an
irreducible affine algebraic variety (`IsIrreducibleVariety V`) whose first-coordinate
projection has Krull dimension `n` (`affineDim (firstProj '' V) = n`) and which
has no constant coordinate. Then `V ∩ gammaGraphSet n` is Zariski dense in `V`. -/
theorem zariskiDense_inter_gammaGraph {n : ℕ} (hn : 1 ≤ n)
    {V : Set (Fin n ⊕ Fin n → ℂ)} (hV : IsIrreducibleVariety V)
    (hdim : affineDim (firstProj '' V) = (n : WithBot ℕ∞))
    (hnc : ∀ (k : Fin n ⊕ Fin n) (c : ℂ), ¬ ∀ p ∈ V, p k = c) :
    MvPolynomial.zariskiClosure ℂ (V ∩ gammaGraphSet n) = V := by
  let P : Ideal (MvPolynomial (Fin n ⊕ Fin n) ℂ) := MvPolynomial.vanishingIdeal ℂ V
  have : P.IsPrime := hV.2
  have hV_eq : MvPolynomial.zeroLocus ℂ P = V :=
    (MvPolynomial.zariskiClosure_apply (K := ℂ) V).symm.trans hV.1.closure_eq
  have hdom : P.comap (inclX n).toRingHom = ⊥ :=
    (zariskiClosure_firstProj_zeroLocus_eq_univ_iff_comap_eq_bot (P := P)).mp
      ((zariskiClosure_firstProj_eq_univ_iff_affineDim _).mpr (hV_eq.symm ▸ hdim))
  have hnc_ideal : ∀ (k : Fin n ⊕ Fin n) (c : ℂ), MvPolynomial.X k - MvPolynomial.C c ∉ P := by
    intro k c hmem
    refine hnc k c fun p hp ↦ ?_
    have h0 := hmem p hp
    simp only [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, Algebra.algebraMap_self,
      RingHom.id_apply, sub_eq_zero] at h0
    exact h0
  rw [← hV_eq]
  exact zariskiDense_inter_gammaGraph_of_prime hn hdom hnc_ideal

/-- **Sharpness counterexample for irreducibility**: the reducible affine algebraic set
`V = {X = 1} ∪ {Y = 0} ⊆ ℂ²` satisfies `IsAffineVariety V`, `¬ IsIrreducibleVariety
V`, `affineDim (firstProj '' V) = 1`, and has no global constant coordinate, yet
`V ∩ gammaGraphSet 1 = {(1, 1)}` is not Zariski dense in `V`. -/
theorem not_zariskiDense_reducible_counterexample :
    let I : Ideal (MvPolynomial (Fin 1 ⊕ Fin 1) ℂ) :=
      Ideal.span {(MvPolynomial.X (Sum.inl (0 : Fin 1)) - 1) * MvPolynomial.X (Sum.inr 0)}
    let V : Set (Fin 1 ⊕ Fin 1 → ℂ) := MvPolynomial.zeroLocus ℂ I
    IsAffineVariety V ∧ ¬ IsIrreducibleVariety V ∧
    affineDim (firstProj '' V) = ((1 : ℕ) : WithBot ℕ∞) ∧
    (∀ (k : Fin 1 ⊕ Fin 1) (c : ℂ), ¬ ∀ p ∈ V, p k = c) ∧
    V ∩ gammaGraphSet 1 = {Sum.elim (fun _ ↦ (1 : ℂ)) (fun _ ↦ 1)} ∧
    MvPolynomial.zariskiClosure ℂ (V ∩ gammaGraphSet 1) ≠ V := by
  intro I V
  have hmemV (p : Fin 1 ⊕ Fin 1 → ℂ) : p ∈ V ↔ p (Sum.inl 0) = 1 ∨ p (Sum.inr 0) = 0 := by
    simp only [V, I, MvPolynomial.zeroLocus_span, Set.mem_ofPred_eq, Set.mem_singleton_iff,
      forall_eq, map_mul, map_sub, map_one, MvPolynomial.aeval_X, mul_eq_zero, sub_eq_zero]
  have hp00 : Sum.elim (fun _ : Fin 1 ↦ (0 : ℂ)) (fun _ : Fin 1 ↦ 0) ∈ V :=
    (hmemV _).mpr (Or.inr rfl)
  have hp10 : Sum.elim (fun _ : Fin 1 ↦ (1 : ℂ)) (fun _ : Fin 1 ↦ 0) ∈ V :=
    (hmemV _).mpr (Or.inr rfl)
  have hp11 : Sum.elim (fun _ : Fin 1 ↦ (1 : ℂ)) (fun _ : Fin 1 ↦ 1) ∈ V :=
    (hmemV _).mpr (Or.inl rfl)
  have haff : IsAffineVariety V := isAffineVariety_iff.mpr ⟨I, rfl⟩
  have hnot_irr : ¬ IsIrreducibleVariety V := by
    intro hIrr
    have hP : (MvPolynomial.vanishingIdeal ℂ V).IsPrime := hIrr.2
    have hprod : (MvPolynomial.X (Sum.inl (0 : Fin 1)) - 1) * MvPolynomial.X (Sum.inr 0) ∈
        MvPolynomial.vanishingIdeal ℂ V :=
      MvPolynomial.mem_vanishingIdeal_iff.mpr fun p hp ↦
        (MvPolynomial.mem_zeroLocus_iff.mp hp) _ (Ideal.subset_span (Set.mem_singleton _))
    rcases hP.mem_or_mem hprod with h1 | h2
    · have h0 := h1 _ hp00
      simp at h0
    · have h0 := h2 _ hp11
      simp at h0
  have hfst : firstProj '' V = Set.univ := by
    ext x
    simp only [Set.mem_image, Set.mem_univ, iff_true]
    exact ⟨Sum.elim x (fun _ ↦ 0), (hmemV _).mpr (Or.inr rfl), by ext i; simp⟩
  have hdim : affineDim (firstProj '' V) = ((1 : ℕ) : WithBot ℕ∞) := by
    rw [← zariskiClosure_firstProj_eq_univ_iff_affineDim, hfst,
      MvPolynomial.zariskiClosure_univ]
  have hnc : ∀ (k : Fin 1 ⊕ Fin 1) (c : ℂ), ¬ ∀ p ∈ V, p k = c := by
    intro k c hall
    rcases k with i | i <;> fin_cases i
    · have h0 := hall _ hp00
      have h1 := hall _ hp10
      simp only [Sum.elim_inl] at h0 h1
      exact zero_ne_one (h0.trans h1.symm)
    · have h0 := hall _ hp10
      have h1 := hall _ hp11
      simp only [Sum.elim_inr] at h0 h1
      exact zero_ne_one (h0.trans h1.symm)
  have hinter : V ∩ gammaGraphSet 1 = {Sum.elim (fun _ ↦ (1 : ℂ)) (fun _ ↦ 1)} := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff, hmemV, mem_gammaGraphSet]
    constructor
    · rintro ⟨hV, hnp, hG⟩
      have hGne : p (Sum.inr 0) ≠ 0 := by
        rw [hG 0]; exact Complex.Gamma_ne_zero (hnp 0)
      have hx1 : p (Sum.inl 0) = 1 := hV.resolve_right hGne
      have hy1 : p (Sum.inr 0) = 1 := by rw [hG 0, hx1, Complex.Gamma_one]
      ext (i | i) <;> fin_cases i
      · exact hx1
      · exact hy1
    · rintro rfl
      refine ⟨Or.inl rfl, fun _ m hm ↦ ?_, fun _ ↦ by simp [Complex.Gamma_one]⟩
      have hre := congrArg Complex.re hm
      simp only [Sum.elim_inl, Complex.one_re, Complex.neg_re, Complex.natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) m]
  have hnot_dense : MvPolynomial.zariskiClosure ℂ (V ∩ gammaGraphSet 1) ≠ V := by
    intro hcl
    have hmem : Sum.elim (fun _ : Fin 1 ↦ (0 : ℂ)) (fun _ : Fin 1 ↦ 0) ∈
        MvPolynomial.zariskiClosure ℂ (V ∩ gammaGraphSet 1) := by
      rw [hcl]; exact hp00
    rw [MvPolynomial.mem_zariskiClosure_iff] at hmem
    have hvan : MvPolynomial.X (Sum.inl (0 : Fin 1)) - 1 ∈
        MvPolynomial.vanishingIdeal ℂ (V ∩ gammaGraphSet 1) := by
      rw [hinter, MvPolynomial.mem_vanishingIdeal_iff]
      rintro _ rfl
      simp
    have h0 := hmem _ hvan
    simp at h0
  exact ⟨haff, hnot_irr, hdim, hnc, hinter, hnot_dense⟩

end MainTheorem

/-! ### 5. Periodic Points of Every Period for Euler's Gamma Function -/

section PeriodicPoints

/-- **Periodic points of every period for `Γ`**: for every positive integer `n ≥ 1`, Euler's
Gamma function has infinitely many pole-free periodic points of exact minimal period `n`. -/
theorem infinite_minimal_periodicPoints_Gamma {n : ℕ} (hn : 1 ≤ n) :
    {z : ℂ | (∀ k : ℕ, ∀ m : ℕ, Complex.Gamma^[k] z ≠ -(m : ℂ)) ∧
      Complex.Gamma^[n] z = z ∧
      ∀ m : ℕ, 1 ≤ m → m < n → Complex.Gamma^[m] z ≠ z}.Infinite := by
  classical
  let i0 : Fin n := ⟨0, hn⟩
  let succ : Fin n → Fin n := fun i ↦ ⟨(i.1 + 1) % n, Nat.mod_lt _ hn⟩
  let φ : MvPolynomial (Fin n ⊕ Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
    MvPolynomial.aeval (Sum.elim MvPolynomial.X (fun i ↦ MvPolynomial.X (succ i)))
  let P : Ideal (MvPolynomial (Fin n ⊕ Fin n) ℂ) := RingHom.ker φ.toRingHom
  have : P.IsPrime := RingHom.ker_isPrime φ.toRingHom
  have hcomp : φ.comp (inclX n) = AlgHom.id ℂ (MvPolynomial (Fin n) ℂ) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [φ]
  have hdom : P.comap (inclX n).toRingHom = ⊥ := by
    rw [eq_bot_iff]
    intro f hf
    rw [Ideal.mem_bot]
    have h0 : φ (inclX n f) = 0 := hf
    have h1 := DFunLike.congr_fun hcomp f
    simpa [AlgHom.comp_apply, AlgHom.id_apply] using h1.symm.trans h0
  have hnc : ∀ (k : Fin n ⊕ Fin n) (c : ℂ), MvPolynomial.X k - MvPolynomial.C c ∉ P := by
    intro k c hmem
    have h0 : φ (MvPolynomial.X k - MvPolynomial.C c) = 0 := hmem
    have h1 := congrArg (MvPolynomial.eval (fun _ : Fin n ↦ c + 1)) h0
    rcases k with i | i <;>
      simp [φ] at h1
  have hdense := zariskiDense_inter_gammaGraph_of_prime hn hdom hnc
  have hcyc_mem (i : Fin n) :
      MvPolynomial.X (Sum.inr i) - MvPolynomial.X (Sum.inl (succ i)) ∈ P := by
    change φ (MvPolynomial.X (Sum.inr i) - MvPolynomial.X (Sum.inl (succ i))) = 0
    simp [φ]
  intro hfin
  let F : Finset ℂ := hfin.toFinset
  let g : MvPolynomial (Fin n ⊕ Fin n) ℂ :=
    (∏ a ∈ F, (MvPolynomial.X (Sum.inl i0) - MvPolynomial.C a)) *
      ∏ i ∈ Finset.univ.erase i0, (MvPolynomial.X (Sum.inl i) - MvPolynomial.X (Sum.inl i0))
  have hg_van : g ∈ MvPolynomial.vanishingIdeal ℂ
      (MvPolynomial.zeroLocus ℂ P ∩ gammaGraphSet n) := by
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    rintro p ⟨hpP, hpG⟩
    rw [mem_gammaGraphSet] at hpG
    have hstep (i : Fin n) : Complex.Gamma (p (Sum.inl i)) = p (Sum.inl (succ i)) := by
      have h0 := (MvPolynomial.mem_zeroLocus_iff.mp hpP) _ (hcyc_mem i)
      simp only [map_sub, MvPolynomial.aeval_X, sub_eq_zero] at h0
      rw [← hpG.2 i, h0]
    have hiter : ∀ k : ℕ, Complex.Gamma^[k] (p (Sum.inl i0)) =
        p (Sum.inl ⟨k % n, Nat.mod_lt k hn⟩) := by
      intro k
      induction k with
      | zero => simp [i0]
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih, hstep]
        congr 2
        ext
        simp [succ, Nat.add_mod]
    by_cases hper : ∃ i ∈ Finset.univ.erase i0, p (Sum.inl i) = p (Sum.inl i0)
    · obtain ⟨i, hi, heq⟩ := hper
      have hprod0 : (∏ j ∈ Finset.univ.erase i0,
          (p (Sum.inl j) - p (Sum.inl i0))) = 0 :=
        Finset.prod_eq_zero hi (sub_eq_zero.mpr heq)
      simp [g, hprod0]
    · push Not at hper
      have hmemS : p (Sum.inl i0) ∈
          {z : ℂ | (∀ k : ℕ, ∀ m : ℕ, Complex.Gamma^[k] z ≠ -(m : ℂ)) ∧
            Complex.Gamma^[n] z = z ∧
            ∀ m : ℕ, 1 ≤ m → m < n → Complex.Gamma^[m] z ≠ z} := by
        refine ⟨fun k m ↦ ?_, ?_, fun m hm1 hmn ↦ ?_⟩
        · rw [hiter k]; exact hpG.1 _ m
        · rw [hiter n]; simp [i0]
        · rw [hiter m]
          have hfin_eq : (⟨m % n, Nat.mod_lt m hn⟩ : Fin n) = ⟨m, hmn⟩ := by
            ext; exact Nat.mod_eq_of_lt hmn
          rw [hfin_eq]
          have hne : (⟨m, hmn⟩ : Fin n) ≠ i0 := by
            intro heq
            have hval := congrArg Fin.val heq
            dsimp only [i0] at hval
            omega
          exact hper ⟨m, hmn⟩ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
      have hmemF : p (Sum.inl i0) ∈ F := hfin.mem_toFinset.mpr hmemS
      have hprod0 : (∏ a ∈ F, (p (Sum.inl i0) - a)) = 0 :=
        Finset.prod_eq_zero hmemF (sub_self _)
      simp [g, hprod0]
  obtain ⟨z₀, hz₀⟩ := Infinite.exists_notMem_finset F
  let x : Fin n → ℂ := fun i ↦ z₀ + (i.1 : ℂ)
  let q : Fin n ⊕ Fin n → ℂ := Sum.elim x (fun i ↦ x (succ i))
  have hqP : q ∈ MvPolynomial.zeroLocus ℂ P := by
    have haeval_q : MvPolynomial.aeval q = (MvPolynomial.aeval x).comp φ := by
      apply MvPolynomial.algHom_ext
      rintro (i | i) <;> simp [φ, q]
    rw [MvPolynomial.mem_zeroLocus_iff]
    intro f hf
    have hf0 : φ f = 0 := hf
    rw [DFunLike.congr_fun haeval_q f, AlgHom.comp_apply, hf0, map_zero]
  have hq_cl : q ∈ MvPolynomial.zariskiClosure ℂ
      (MvPolynomial.zeroLocus ℂ P ∩ gammaGraphSet n) := hdense.symm ▸ hqP
  have hqg0 : MvPolynomial.aeval q g = 0 := (MvPolynomial.mem_zariskiClosure_iff.mp hq_cl) g hg_van
  have hqg_ne : MvPolynomial.aeval q g ≠ 0 := by
    simp only [g, q, x, i0, map_mul, map_prod, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
      Algebra.algebraMap_self, RingHom.id_apply, Sum.elim_inl, Nat.cast_zero, add_zero]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun a ha ↦ ?_)
      (Finset.prod_ne_zero_iff.mpr fun i hi ↦ ?_)
    · exact sub_ne_zero.mpr fun heq ↦ hz₀ (heq ▸ ha)
    · have hi0 : i.1 ≠ 0 := by
        intro h0
        exact (Finset.mem_erase.mp hi).1 (Fin.ext h0)
      have hsub : z₀ + (i.1 : ℂ) - z₀ = (i.1 : ℂ) := by ring
      rw [hsub]
      exact Nat.cast_ne_zero.mpr hi0
  exact hqg_ne hqg0

end PeriodicPoints

end Papers.arxiv_2310_01658
