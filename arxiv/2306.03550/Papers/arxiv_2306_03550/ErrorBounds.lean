module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bosco García-Archilla, Volker John, Julia
   Novo, "Second order error bounds for POD-ROM methods based on first order divided
   differences", arXiv:2306.03550, https://arxiv.org/abs/2306.03550v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_03550.PodStiffness
public import Papers.arxiv_2306_03550.StabilityLemma

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Pointwise-in-Time Second-Order Error Bounds for Difference-Quotient POD-ROM BDF2

Formalization of the $L^2(\Omega)$ and $H_0^1(\Omega)$ POD-ROM error equations and the main
pointwise-in-time second-order
$L^2(\Omega)$ error bounds
from García-Archilla, John, and Novo (`arXiv:2306.03550`).

## Main declarations

- `Papers.arxiv_2306_03550.l2_error_equation`, `Papers.arxiv_2306_03550.h10_error_equation`:
  discrete variational error equations for $e_r^n = u_r^n - P^r u_h^n$ when $X = L^2(\Omega)$ and
  $X = H_0^1(\Omega)$.
- `Papers.arxiv_2306_03550.l2_pod_bdf2_error_bound`,
  `Papers.arxiv_2306_03550.l2_pod_bdf2_error_bound_sobolev`:
  Theorem 1 — pointwise-in-time second-order
  error bound for $X = L^2(\Omega)$.
- `Papers.arxiv_2306_03550.h10_pod_bdf2_error_bound_sharp`,
  `Papers.arxiv_2306_03550.h10_pod_bdf2_error_bound`,
  `Papers.arxiv_2306_03550.h10_pod_bdf2_error_bound_sobolev`:
  Theorem 2 — sharp unconditional error bound proved by the paper's
  argument and exact printed formula in the regime where $3 C_1 (T/\tau)^2$ dominates.

## Source correspondence

- `temporal_POD_arxiv.tex` (`arXiv:2306.03550v1`):
  - Section 3: `l2_error_equation`.
  - Section 3: `l2_pod_bdf2_error_bound`,
    `l2_pod_bdf2_error_bound_sobolev`.
  - Section 3: `h10_error_equation`,
    `h10_pod_bdf2_error_bound_sharp`, `h10_pod_bdf2_error_bound`,
    `h10_pod_bdf2_error_bound_sobolev`.

## Formalization Notes

- In Theorem 2 (`temporal_POD_arxiv.tex` lines 650–654, ), three arithmetic
  slips occur when collecting lines 670, 689, and 698 into line 706 and factoring $(T/\tau)^2$:
  1. Substituting $28 (\Delta t)^2 \|\tau_1^1\|_0^2$ from line 670 (`(4 T / \tau^2) C_p^2 \Delta t`)
     produces $112 (\Delta t / T) C_p^2 (T^2 / \tau^2)$, whereas line 706 writes
     $4 (\Delta t / T) C_p^2 (T^2 / \tau^2)$ (omitting the factor $28$ on $\Delta t / T$).
  2. In Lemma 2, $3 \|\eta_h^n\|_0^2 \le (6 + 12 \tilde{C} (T/\tau)^2) C_p^2
     \sum_{k \ge r} \lambda_k$, whereas factoring $(T/\tau)^2$ outside $C_1$ in `\eqref{cota_u2_l2}`
     replaces $6$ by $6 (T/\tau)^2$, which requires $\tau \le T$ when $6$ is unscaled.
  3. Integrating the BDF2 truncation remainder over $j = 2, \dots, n$ in line 689 yields
     $2 T \sum_{j=2}^n \Delta t \cdot 10 (\Delta t)^3 \int_{t_{j-2}}^{t_j}
       \|\partial_{ttt} u_h\|_0^2\,dt \le 40 T (\Delta t)^4 \int_0^T
       \|\partial_{ttt} u_h\|_0^2\,dt$, whereas lines 653 and 706 omit
     the factor $T$ on the $\partial_{ttt} u_h$ integral (unlike Theorem 1 `\eqref{cota_u2_l2_d2}`).
  `h10_pod_bdf2_error_bound_sharp` and `h10_pod_bdf2_error_bound_sobolev` state the exact
  unconditional bound proved by the paper's argument (note also that line 692 already includes the
  factor $2$ from `\eqref{muno}`, yielding $60 e^4$ rather than $120 e^4$ on $(T/\tau)^2$), and
  `h10_pod_bdf2_error_bound` establishes the paper's printed formula `\eqref{cota_u2_l2}` whenever
  $324 e^4 (\Delta t / T)(T/\tau)^2 + 6 \le 6 (T/\tau)^2$ and $T \le 1$.
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace Interval Matrix

namespace Papers.arxiv_2306_03550

section Helpers

private lemma three_add_norm_sq_le {H : Type*} [NormedAddCommGroup H] (a b c : H) :
    ‖a + b + c‖ ^ 2 ≤ 3 * ‖a‖ ^ 2 + 3 * ‖b‖ ^ 2 + 3 * ‖c‖ ^ 2 := by
  have htri : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ :=
    (norm_add_le (a + b) c).trans (add_le_add_left (norm_add_le a b) _)
  have hnn : 0 ≤ ‖a + b + c‖ := norm_nonneg _
  have hsq : ‖a + b + c‖ ^ 2 ≤ (‖a‖ + ‖b‖ + ‖c‖) ^ 2 := by gcongr
  have h3 : (‖a‖ + ‖b‖ + ‖c‖) ^ 2 ≤ 3 * ‖a‖ ^ 2 + 3 * ‖b‖ ^ 2 + 3 * ‖c‖ ^ 2 := by
    have h1 : 0 ≤ (‖a‖ - ‖b‖) ^ 2 + (‖b‖ - ‖c‖) ^ 2 + (‖c‖ - ‖a‖) ^ 2 := by positivity
    linarith
  linarith

private lemma combine_error_decomposition {V H₀ H₁ : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀]
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    (valMap : V →ₗ[ℝ] H₀) (gradMap : V →ₗ[ℝ] H₁)
    {T C_u h B_e B_eta : ℝ} (hT : 0 < T) (hh : 0 ≤ h) {M n l : ℕ}
    (hM : 0 < M) (hnM : n ≤ M) {u u_h : ℝ → V}
    (hgal : HasGalerkinErrorBound valMap gradMap T u u_h C_u h l)
    (P : V → V) (u_r : ℕ → V)
    (her_sq : l2Norm valMap (u_r n - P (u_h ((n : ℝ) * (T / (M : ℝ))))) ^ 2 ≤ B_e)
    (heta_sq : l2Norm valMap (P (u_h ((n : ℝ) * (T / (M : ℝ)))) -
      u_h ((n : ℝ) * (T / (M : ℝ)))) ^ 2 ≤ B_eta) :
    l2Norm valMap (u_r n - u ((n : ℝ) * (T / (M : ℝ)))) ^ 2 ≤
      3 * B_e + 3 * B_eta + 3 * C_u ^ 2 * h ^ (2 * (l + 1)) := by
  let Δt := T / (M : ℝ)
  let u_h_n := u_h ((n : ℝ) * Δt)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have htn : (n : ℝ) * Δt ∈ Set.Icc 0 T := by
    refine ⟨by positivity, ?_⟩
    have hnM' : (n : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hnM
    calc
      (n : ℝ) * (T / (M : ℝ)) ≤ (M : ℝ) * (T / (M : ℝ)) := by gcongr
      _ = T := by field_simp [hM_pos.ne']
  have hg := hgal.l2Norm_le hh htn
  have hrev : l2Norm valMap (u_h_n - u ((n : ℝ) * Δt)) =
      l2Norm valMap (u ((n : ℝ) * Δt) - u_h ((n : ℝ) * Δt)) := by
    simp only [u_h_n, l2Norm_def, map_sub]; exact norm_sub_rev _ _
  have h0 := l2Norm_nonneg valMap (u ((n : ℝ) * Δt) - u_h ((n : ℝ) * Δt))
  have hsq : l2Norm valMap (u ((n : ℝ) * Δt) - u_h ((n : ℝ) * Δt)) ^ 2 ≤
      (C_u * h ^ (l + 1)) ^ 2 := by gcongr
  have hgal_n : l2Norm valMap (u_h_n - u ((n : ℝ) * Δt)) ^ 2 ≤ C_u ^ 2 * h ^ (2 * (l + 1)) := by
    rw [hrev]
    calc
      l2Norm valMap (u ((n : ℝ) * Δt) - u_h ((n : ℝ) * Δt)) ^ 2 ≤ (C_u * h ^ (l + 1)) ^ 2 := hsq
      _ = C_u ^ 2 * h ^ (2 * (l + 1)) := by rw [mul_pow, ← pow_mul]; ring
  have hdecomp : valMap (u_r n - u ((n : ℝ) * Δt)) =
      valMap (u_r n - P u_h_n) + valMap (P u_h_n - u_h_n) + valMap (u_h_n - u ((n : ℝ) * Δt)) := by
    simp only [← map_add]
    congr 1
    abel
  have htri3 : l2Norm valMap (u_r n - u ((n : ℝ) * Δt)) ^ 2 ≤
      3 * l2Norm valMap (u_r n - P u_h_n) ^ 2 +
        3 * l2Norm valMap (P u_h_n - u_h_n) ^ 2 +
        3 * l2Norm valMap (u_h_n - u ((n : ℝ) * Δt)) ^ 2 := by
    simpa only [l2Norm_def, hdecomp] using
      three_add_norm_sq_le (valMap (u_r n - P u_h_n)) (valMap (P u_h_n - u_h_n))
        (valMap (u_h_n - u ((n : ℝ) * Δt)))
  linarith

private lemma sum_Icc_integral_two_step_le {T : ℝ} (hT : 0 < T) {M n : ℕ}
    (hM : 0 < M) (hn : n ≤ M) {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Set.Icc 0 T))
    (hg_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ g t) :
    let Δt := T / (M : ℝ)
    ∑ j ∈ Finset.Icc 2 n,
        ∫ t in (((j - 2 : ℕ) : ℝ) * Δt)..((j : ℝ) * Δt), g t ≤
      2 * ∫ t in (0 : ℝ)..T, g t := by
  intro Δt
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hΔt_pos : 0 < Δt := div_pos hT hM_pos
  have hg_int : IntervalIntegrable g volume 0 T := hg_cont.intervalIntegrable_of_Icc hT.le
  have ht_le_T : ∀ m ≤ M, (m : ℝ) * Δt ≤ T := fun m hm ↦ by
    have hm' : (m : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hm
    calc
      (m : ℝ) * (T / (M : ℝ)) ≤ (M : ℝ) * (T / (M : ℝ)) := by gcongr
      _ = T := by field_simp [hM_pos.ne']
  have hsub_int : ∀ a b : ℕ, a ≤ b → b ≤ M →
      IntervalIntegrable g volume ((a : ℝ) * Δt) ((b : ℝ) * Δt) := fun a b hab hb ↦
    hg_int.mono_set (by
      have ha_nn : 0 ≤ (a : ℝ) * Δt := by positivity
      have hab' : (a : ℝ) * Δt ≤ (b : ℝ) * Δt := by gcongr
      rw [Set.uIcc_of_le hab', Set.uIcc_of_le hT.le]
      exact Set.Icc_subset_Icc ha_nn (ht_le_T b hb))
  have hsplit : ∀ j ∈ Finset.Icc 2 n,
      (∫ t in (((j - 2 : ℕ) : ℝ) * Δt)..((j : ℝ) * Δt), g t) =
        (∫ t in (((j - 2 : ℕ) : ℝ) * Δt)..(((j - 1 : ℕ) : ℝ) * Δt), g t) +
          (∫ t in (((j - 1 : ℕ) : ℝ) * Δt)..((j : ℝ) * Δt), g t) := by
    intro j hj
    obtain ⟨hj2, hjn⟩ := Finset.mem_Icc.mp hj
    have hjM : j ≤ M := hjn.trans hn
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hsub_int (j - 2) (j - 1) (by omega) (by omega))
      (hsub_int (j - 1) j (by omega) hjM)).symm
  have hstep_nn : ∀ m ≤ M,
      0 ≤ ∫ t in (((m - 1 : ℕ) : ℝ) * Δt)..((m : ℝ) * Δt), g t := fun m hm ↦
    intervalIntegral.integral_nonneg (by gcongr; exact Nat.cast_le.mpr (Nat.sub_le m 1))
      fun t ht ↦ hg_nn t ⟨(by positivity : 0 ≤ ((m - 1 : ℕ) : ℝ) * Δt).trans ht.1,
        ht.2.trans (ht_le_T m hm)⟩
  have htele : ∀ k ≤ M,
      ∑ j ∈ Finset.Icc 1 k, ∫ t in (((j - 1 : ℕ) : ℝ) * Δt)..((j : ℝ) * Δt), g t =
        ∫ t in (0 : ℝ)..((k : ℝ) * Δt), g t := by
    intro k hk
    induction k with
    | zero =>
      simp only [show Finset.Icc 1 0 = ∅ by decide, Finset.sum_empty, Nat.cast_zero, zero_mul,
        intervalIntegral.integral_same]
    | succ k ih =>
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp
      rw [hIcc, Finset.sum_insert hnotmem, ih (Nat.le_of_succ_le hk), Nat.add_sub_cancel, add_comm]
      have h0k := hsub_int 0 k (Nat.zero_le k) (Nat.le_of_succ_le hk)
      simp only [Nat.cast_zero, zero_mul] at h0k
      exact intervalIntegral.integral_add_adjacent_intervals h0k
        (hsub_int k (k + 1) (Nat.le_succ k) hk)
  have hpart_le_T : ∀ k ≤ n,
      ∑ j ∈ Finset.Icc 1 k, ∫ t in (((j - 1 : ℕ) : ℝ) * Δt)..((j : ℝ) * Δt), g t ≤
        ∫ t in (0 : ℝ)..T, g t := by
    intro k hk
    have hkM : k ≤ M := hk.trans hn
    rw [htele k hkM]
    have hsplitT := intervalIntegral.integral_add_adjacent_intervals
      (hsub_int 0 k (Nat.zero_le k) hkM)
      (hg_int.mono_set (by
        rw [Set.uIcc_of_le (ht_le_T k hkM), Set.uIcc_of_le hT.le]
        exact Set.Icc_subset_Icc (by positivity) le_rfl))
    have hrem_nn : 0 ≤ ∫ t in ((k : ℝ) * Δt)..T, g t :=
      intervalIntegral.integral_nonneg (ht_le_T k hkM) fun t ht ↦
        hg_nn t ⟨(by positivity : 0 ≤ (k : ℝ) * Δt).trans ht.1, ht.2⟩
    simp only [Nat.cast_zero, zero_mul] at hsplitT
    linarith
  have hshift :
      ∑ j ∈ Finset.Icc 2 n, ∫ t in (((j - 2 : ℕ) : ℝ) * Δt)..(((j - 1 : ℕ) : ℝ) * Δt), g t =
        ∑ j ∈ Finset.Icc 1 (n - 1), ∫ t in (((j - 1 : ℕ) : ℝ) * Δt)..((j : ℝ) * Δt), g t := by
    refine Finset.sum_bij (fun j _ ↦ j - 1)
      (fun j hj ↦ by
        obtain ⟨hj2, hjn⟩ := Finset.mem_Icc.mp hj
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun a ha b hb hab ↦ by
        obtain ⟨ha2, _⟩ := Finset.mem_Icc.mp ha
        obtain ⟨hb2, _⟩ := Finset.mem_Icc.mp hb
        omega)
      (fun m hm ↦ by
        obtain ⟨hm1, hmn⟩ := Finset.mem_Icc.mp hm
        exact ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.add_sub_cancel m 1⟩)
      (fun j hj ↦ by
        obtain ⟨hj2, _⟩ := Finset.mem_Icc.mp hj
        have hsub : j - 1 - 1 = j - 2 := by omega
        rw [hsub])
  have hsum2_le :
      ∑ j ∈ Finset.Icc 2 n, ∫ t in (((j - 1 : ℕ) : ℝ) * Δt)..((j : ℝ) * Δt), g t ≤
        ∑ j ∈ Finset.Icc 1 n, ∫ t in (((j - 1 : ℕ) : ℝ) * Δt)..((j : ℝ) * Δt), g t :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left (by decide))
      fun j hj _ ↦ hstep_nn j ((Finset.mem_Icc.mp hj).2.trans hn)
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, hshift]
  have h1 := hpart_le_T (n - 1) (Nat.sub_le n 1)
  have h2 := hsum2_le.trans (hpart_le_T n le_rfl)
  linarith

end Helpers

section ErrorEquations

variable {V H₀ H₁ : Type*} [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀]
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]

private lemma bdfStepDiff_map_linear (f : V →ₗ[ℝ] V) (Δt : ℝ) (u : ℕ → V) (n : ℕ) :
    f (bdfStepDiff Δt u n) = bdfStepDiff Δt (fun m ↦ f (u m)) n := by
  simp only [bdfStepDiff_def, backwardDiff1_def, backwardDiff2_def]
  split_ifs <;> simp only [map_smul, map_add, map_sub]

private noncomputable def podProjLM (valMap : V →ₗ[ℝ] H₀) (gradMap : V →ₗ[ℝ] H₁)
    (space : PodInnerSpace) {N : ℕ} (y : Fin N → V) (lam : Fin N → ℝ)
    (v : Fin N → Fin N → ℝ) (r : ℕ) (hr : r ≤ N) : V →ₗ[ℝ] V where
  toFun := podProj valMap gradMap space y lam v r hr
  map_add' := podProj_add valMap gradMap space y lam v r hr
  map_smul' c u := by
    rw [RingHom.id_apply]
    exact podProj_smul valMap gradMap space y lam v r hr c u

/-- Discrete error equation for $X = L^2(\Omega)$:
$(D e_r^n, w)_0 + \nu(\nabla e_r^n, \nabla w)_0 = (\partial_t u_h^n - D u_h^n, w)_0 -
\nu(\nabla \eta_h^n, \nabla w)_0$ for all $w \in \mathbf{U}^r$. -/
theorem l2_error_equation (valMap : V →ₗ[ℝ] H₀) (gradMap : V →ₗ[ℝ] H₁)
    {X_h : Submodule ℝ V} {ν T : ℝ} (hT : 0 < T) {M r : ℕ} (hM : 0 < M) (hr : r ≤ M + 1)
    {u_h u_h_t f : ℝ → V} (hfom : IsGalerkinFOM valMap gradMap X_h ν T u_h u_h_t f)
    {y : Fin (M + 1) → V} {lam : Fin (M + 1) → ℝ} {v : Fin (M + 1) → Fin (M + 1) → ℝ}
    (heig : IsPodEigenSystem valMap gradMap .L2 y lam v)
    (hpos : ∀ i : Fin r, 0 < lam (Fin.castLE hr i))
    (hsub : podSubspace y lam v r hr ≤ X_h)
    {u_r : ℕ → V} (hrom : IsPodRomBdf2 valMap gradMap (podSubspace y lam v r hr) ν T M f u_r) :
    let Δt := T / (M : ℝ)
    let P := podProj valMap gradMap .L2 y lam v r hr
    let u_h_n : ℕ → V := fun m ↦ u_h ((m : ℝ) * Δt)
    let e_r : ℕ → V := fun m ↦ u_r m - P (u_h_n m)
    let η_h : ℕ → V := fun m ↦ P (u_h_n m) - u_h_n m
    ∀ n ∈ Finset.Icc 1 M, ∀ w ∈ podSubspace y lam v r hr,
      l2Inner valMap (bdfStepDiff Δt e_r n) w + ν * h10Inner gradMap (e_r n) w =
        l2Inner valMap (u_h_t ((n : ℝ) * Δt) - bdfStepDiff Δt u_h_n n) w +
          ν * h10Inner gradMap (-η_h n) w := by
  intro Δt P u_h_n e_r η_h n hn w hw
  obtain ⟨hn1, hnM⟩ := Finset.mem_Icc.mp hn
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hΔt_pos : 0 < Δt := div_pos hT hM_pos
  have htn_mem : (n : ℝ) * Δt ∈ Set.Icc 0 T := by
    refine ⟨by positivity, ?_⟩
    have hnM' : (n : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hnM
    calc
      (n : ℝ) * (T / (M : ℝ)) ≤ (M : ℝ) * (T / (M : ℝ)) := by gcongr
      _ = T := by field_simp [hM_pos.ne']
  have hrom_n := hrom.2 n hn w hw
  have hfom_n := hfom.2 ((n : ℝ) * Δt) htn_mem w (hsub hw)
  have hPbdf : bdfStepDiff Δt (fun m ↦ P (u_h_n m)) n = P (bdfStepDiff Δt u_h_n n) :=
    (bdfStepDiff_map_linear (podProjLM valMap gradMap .L2 y lam v r hr) Δt u_h_n n).symm
  have horth : l2Inner valMap (bdfStepDiff Δt u_h_n n - P (bdfStepDiff Δt u_h_n n)) w = 0 :=
    podInner_sub_podProj_eq_zero valMap gradMap .L2 (Nat.succ_pos M) heig hr hpos _ hw
  have hbdf_sub : bdfStepDiff Δt e_r n =
      bdfStepDiff Δt u_r n - bdfStepDiff Δt (fun m ↦ P (u_h_n m)) n := by
    simp only [e_r, bdfStepDiff_def, backwardDiff1_def, backwardDiff2_def]
    split_ifs <;> module
  have heta_neg : -η_h n = u_h_n n - P (u_h_n n) := by
    simp only [η_h]
    abel
  rw [hbdf_sub, heta_neg, l2Inner_sub_left, l2Inner_sub_left, h10Inner_sub_left,
    h10Inner_sub_left, hPbdf]
  rw [l2Inner_sub_left] at horth
  dsimp only [Δt, u_h_n] at *
  linarith

/-- Discrete error equation ( setup) for $X = H_0^1(\Omega)$:
$(D e_r^n, w)_0 + \nu(\nabla e_r^n, \nabla w)_0 = (\partial_t u_h^n - P^r(D u_h^n), w)_0$
for all $w \in \mathbf{U}^r$. -/
theorem h10_error_equation (valMap : V →ₗ[ℝ] H₀) (gradMap : V →ₗ[ℝ] H₁)
    {X_h : Submodule ℝ V} {ν T : ℝ} (hT : 0 < T) {M r : ℕ} (hM : 0 < M) (hr : r ≤ M + 1)
    {u_h u_h_t f : ℝ → V} (hfom : IsGalerkinFOM valMap gradMap X_h ν T u_h u_h_t f)
    {y : Fin (M + 1) → V} {lam : Fin (M + 1) → ℝ} {v : Fin (M + 1) → Fin (M + 1) → ℝ}
    (heig : IsPodEigenSystem valMap gradMap .H10 y lam v)
    (hpos : ∀ i : Fin r, 0 < lam (Fin.castLE hr i))
    (hsub : podSubspace y lam v r hr ≤ X_h)
    {u_r : ℕ → V} (hrom : IsPodRomBdf2 valMap gradMap (podSubspace y lam v r hr) ν T M f u_r) :
    let Δt := T / (M : ℝ)
    let P := podProj valMap gradMap .H10 y lam v r hr
    let u_h_n : ℕ → V := fun m ↦ u_h ((m : ℝ) * Δt)
    let e_r : ℕ → V := fun m ↦ u_r m - P (u_h_n m)
    ∀ n ∈ Finset.Icc 1 M, ∀ w ∈ podSubspace y lam v r hr,
      l2Inner valMap (bdfStepDiff Δt e_r n) w + ν * h10Inner gradMap (e_r n) w =
        l2Inner valMap (u_h_t ((n : ℝ) * Δt) - P (bdfStepDiff Δt u_h_n n)) w +
          ν * h10Inner gradMap 0 w := by
  intro Δt P u_h_n e_r n hn w hw
  obtain ⟨hn1, hnM⟩ := Finset.mem_Icc.mp hn
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hΔt_pos : 0 < Δt := div_pos hT hM_pos
  have htn_mem : (n : ℝ) * Δt ∈ Set.Icc 0 T := by
    refine ⟨by positivity, ?_⟩
    have hnM' : (n : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hnM
    calc
      (n : ℝ) * (T / (M : ℝ)) ≤ (M : ℝ) * (T / (M : ℝ)) := by gcongr
      _ = T := by field_simp [hM_pos.ne']
  have hrom_n := hrom.2 n hn w hw
  have hfom_n := hfom.2 ((n : ℝ) * Δt) htn_mem w (hsub hw)
  have hPbdf : bdfStepDiff Δt (fun m ↦ P (u_h_n m)) n = P (bdfStepDiff Δt u_h_n n) :=
    (bdfStepDiff_map_linear (podProjLM valMap gradMap .H10 y lam v r hr) Δt u_h_n n).symm
  have horth : h10Inner gradMap (u_h_n n - P (u_h_n n)) w = 0 :=
    podInner_sub_podProj_eq_zero valMap gradMap .H10 (Nat.succ_pos M) heig hr hpos _ hw
  have hbdf_sub : bdfStepDiff Δt e_r n =
      bdfStepDiff Δt u_r n - bdfStepDiff Δt (fun m ↦ P (u_h_n m)) n := by
    simp only [e_r, bdfStepDiff_def, backwardDiff1_def, backwardDiff2_def]
    split_ifs <;> module
  rw [hbdf_sub, l2Inner_sub_left, l2Inner_sub_left, h10Inner_sub_left, h10Inner_zero_left, hPbdf]
  rw [h10Inner_sub_left] at horth
  have hgrad_eq : h10Inner gradMap (P (u_h_n n)) w = h10Inner gradMap (u_h_n n) w :=
    (sub_eq_zero.mp horth).symm
  rw [hgrad_eq]
  dsimp only [Δt, u_h_n] at *
  linarith

end ErrorEquations

section MainErrorBounds

variable {V H₀ H₁ : Type*} [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀]
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]

/-- **Theorem 1**: pointwise-in-time second-order
$L^2(\Omega)$ error bound for the difference-quotient POD-ROM $\mathrm{BDF}2$ method with
$X = L^2(\Omega)$ and $\Delta t \le T / 4$. -/
theorem l2_pod_bdf2_error_bound [CompleteSpace H₀] (valMap : V →ₗ[ℝ] H₀) (gradMap : V →ₗ[ℝ] H₁)
    (hinj : Function.Injective valMap) (opt : InitialSnapshotOption)
    {X_h : Submodule ℝ V} {ν T τ C_p C_u h M₂ : ℝ} {M r d l : ℕ}
    (hν : 0 ≤ ν) (hT : 0 < T) (hτ : 0 < τ) (hh : 0 ≤ h)
    (hM : 0 < M) (hΔt_le : T / (M : ℝ) ≤ T / 4)
    (hr : r ≤ M + 1) (hd : d ≤ M + 1)
    {u u_h u_h_t u_h_tt u_h_ttt f : ℝ → V}
    (hfom : IsGalerkinFOM valMap gradMap X_h ν T u_h u_h_t f)
    (hgal : HasGalerkinErrorBound valMap gradMap T u u_h C_u h l)
    (hu_tt : ∀ t ∈ Set.Icc 0 T, HasDerivAt (fun s ↦ valMap (u_h s)) (valMap (u_h_t t)) t ∧
      HasDerivAt (fun s ↦ valMap (u_h_t s)) (valMap (u_h_tt t)) t)
    (hu_ttt : ∀ t ∈ Set.Icc 0 T, HasDerivAt (fun s ↦ valMap (u_h_tt s)) (valMap (u_h_ttt t)) t)
    (hu_ttt_cont : ContinuousOn (fun t ↦ valMap (u_h_ttt t)) (Set.Icc 0 T))
    (hM₂ : ∀ t ∈ Set.Icc 0 (T / (M : ℝ)), l2Norm valMap (u_h_tt t) ≤ M₂)
    {lam : Fin (M + 1) → ℝ} {v : Fin (M + 1) → Fin (M + 1) → ℝ}
    (heig : IsPodEigenSystem valMap gradMap .L2
      (diffQuotSnapshots opt T τ M (fun m ↦ u_h ((m : ℝ) * (T / (M : ℝ))))) lam v)
    (hpos : ∀ i : Fin d, 0 < lam (Fin.castLE hd i))
    (htail : ∀ k : Fin (M + 1), d ≤ k.val → lam k = 0)
    (hr_le_d : ∀ i : Fin r, 0 < lam (Fin.castLE hr i))
    (hsub : podSubspace (diffQuotSnapshots opt T τ M (fun m ↦ u_h ((m : ℝ) * (T / (M : ℝ)))))
      lam v r hr ≤ X_h)
    (hCp : IsPoincareConst valMap gradMap C_p)
    {u_r : ℕ → V}
    (hrom : IsPodRomBdf2 valMap gradMap
      (podSubspace (diffQuotSnapshots opt T τ M (fun m ↦ u_h ((m : ℝ) * (T / (M : ℝ)))))
        lam v r hr) ν T M f u_r) :
    let Δt := T / (M : ℝ)
    let u_h_n : ℕ → V := fun m ↦ u_h ((m : ℝ) * Δt)
    let y := diffQuotSnapshots opt T τ M u_h_n
    let P := podProj valMap gradMap .L2 y lam v r hr
    let S := podStiffnessMatrix gradMap (podBasis y lam v d hd)
    ∀ n ∈ Finset.Icc 1 M,
      l2Norm valMap (u_r n - u ((n : ℝ) * Δt)) ^ 2 ≤
        60 * Real.exp 4 *
            (l2Norm valMap (u_r 0 - P (u_h_n 0)) ^ 2 +
              Δt ^ 4 * M₂ ^ 2 +
              T * Δt ^ 4 * ∫ s in (0 : ℝ)..T, l2Norm valMap (u_h_ttt s) ^ 2) +
          3 * (1 + 14 * T * ν * Real.exp 4 * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) S‖) *
            (2 + 4 * tildeC opt * (T ^ 2 / τ ^ 2)) *
            (∑ k ∈ Finset.univ.filter (fun k : Fin (M + 1) ↦ r ≤ k.val), lam k) +
          3 * C_u ^ 2 * h ^ (2 * (l + 1)) := by
  intro Δt u_h_n y P S n hn
  obtain ⟨hn1, hnM⟩ := Finset.mem_Icc.mp hn
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hΔt_pos : 0 < Δt := div_pos hT hM_pos
  have hΔt_le_T : Δt ≤ T := by
    calc
      Δt ≤ T / 4 := hΔt_le
      _ ≤ T := by linarith
  let e_r : ℕ → V := fun m ↦ u_r m - P (u_h_n m)
  let η_h : ℕ → V := fun m ↦ P (u_h_n m) - u_h_n m
  let τ₁ : ℕ → V := fun m ↦ u_h_t ((m : ℝ) * Δt) - bdfStepDiff Δt u_h_n m
  have herr_eq := l2_error_equation valMap gradMap hT hM hr hfom heig hr_le_d hsub hrom
  have he_mem : ∀ m ≤ M, e_r m ∈ podSubspace y lam v r hr := fun m hm ↦
    Submodule.sub_mem _ (hrom.1 m hm) (podProj_mem_podSubspace _ _ _ _ _ _ _ _ _)
  have hstab := pod_bdf2_stability_estimate valMap gradMap (podSubspace y lam v r hr)
    hν hT hM hΔt_le hn1 hnM he_mem herr_eq
  have htrun1 : l2Norm valMap (τ₁ 1) ≤ (Δt / 2) * M₂ := by
    have hsub1 : Set.Icc (0 : ℝ) Δt ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right hΔt_le_T
    have h1 := norm_deriv_sub_backwardDiff1_le (B := H₀) hΔt_pos
      (fun t ht ↦ (hu_tt t (hsub1 ht)).1)
      (fun t ht ↦ (hu_tt t (hsub1 ht)).2)
      (HasDerivAt.continuousOn
        (f := fun s ↦ valMap (u_h_tt s)) (f' := fun s ↦ valMap (u_h_ttt s))
        (by simpa [Set.uIcc_of_le hΔt_pos.le] using fun t ht ↦ hu_ttt t (hsub1 ht)))
      hM₂
    have hmap : valMap (τ₁ 1) =
        valMap (u_h_t Δt) - backwardDiff1 Δt (fun m ↦ valMap (u_h_n m)) 1 := by
      simp only [τ₁, bdfStepDiff_one, backwardDiff1_one, Nat.cast_one, one_mul, map_sub, map_smul,
        u_h_n]
    simpa only [l2Norm_def, hmap] using h1
  have htrun1_sq : 28 * Δt ^ 2 * l2Norm valMap (τ₁ 1) ^ 2 ≤ 20 * Δt ^ 4 * M₂ ^ 2 := by
    have h0 := l2Norm_nonneg valMap (τ₁ 1)
    have hsq : l2Norm valMap (τ₁ 1) ^ 2 ≤ ((Δt / 2) * M₂) ^ 2 := by gcongr
    have hM₂_nn : 0 ≤ M₂ := (l2Norm_nonneg valMap (u_h_tt 0)).trans
      (hM₂ 0 ⟨le_rfl, hΔt_pos.le⟩)
    nlinarith
  have htrun_j : ∀ j ∈ Finset.Icc 2 n,
      l2Norm valMap (τ₁ j) ^ 2 ≤
        5 * Δt ^ 3 * ∫ t in (((j - 2 : ℕ) : ℝ) * Δt)..((j : ℝ) * Δt),
          l2Norm valMap (u_h_ttt t) ^ 2 := by
    intro j hj
    obtain ⟨hj2, hjn⟩ := Finset.mem_Icc.mp hj
    have hjM : j ≤ M := hjn.trans hnM
    have hjT : (j : ℝ) * Δt ≤ T := by
      have hj' : (j : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hjM
      calc
        (j : ℝ) * (T / (M : ℝ)) ≤ (M : ℝ) * (T / (M : ℝ)) := by gcongr
        _ = T := by field_simp [hM_pos.ne']
    have hsub_j : Set.Icc (((j - 2 : ℕ) : ℝ) * Δt) ((j : ℝ) * Δt) ⊆ Set.Icc 0 T :=
      Set.Icc_subset_Icc (by positivity) hjT
    have h2 := norm_deriv_sub_backwardDiff2_le (B := H₀) hΔt_pos hj2
      (fun t ht ↦ (hu_tt t (hsub_j ht)).1)
      (fun t ht ↦ (hu_tt t (hsub_j ht)).2)
      (fun t ht ↦ hu_ttt t (hsub_j ht))
      (hu_ttt_cont.mono hsub_j)
    have hmap : valMap (τ₁ j) =
        valMap (u_h_t ((j : ℝ) * Δt)) -
          backwardDiff2 Δt (fun m ↦ valMap (u_h_n m)) j := by
      simp only [τ₁, bdfStepDiff_of_two_le Δt u_h_n hj2, backwardDiff2_def, map_sub, map_add,
        map_smul, u_h_n]
    have h2' : l2Norm valMap (τ₁ j) ≤
        Real.sqrt 5 * Δt ^ ((3 : ℝ) / 2) *
          Real.sqrt (∫ t in (((j - 2 : ℕ) : ℝ) * Δt)..((j : ℝ) * Δt),
            l2Norm valMap (u_h_ttt t) ^ 2) := by
      simpa only [l2Norm_def, hmap] using h2
    have h0 := l2Norm_nonneg valMap (τ₁ j)
    have hint_nn : 0 ≤ ∫ t in (((j - 2 : ℕ) : ℝ) * Δt)..((j : ℝ) * Δt),
        l2Norm valMap (u_h_ttt t) ^ 2 :=
      intervalIntegral.integral_nonneg (by gcongr; exact Nat.cast_le.mpr (Nat.sub_le j 2))
        fun _ _ ↦ sq_nonneg _
    have hsq : l2Norm valMap (τ₁ j) ^ 2 ≤
        (Real.sqrt 5 * Δt ^ ((3 : ℝ) / 2) *
          Real.sqrt (∫ t in (((j - 2 : ℕ) : ℝ) * Δt)..((j : ℝ) * Δt),
            l2Norm valMap (u_h_ttt t) ^ 2)) ^ 2 := by gcongr
    have hrpow : (Δt ^ ((3 : ℝ) / 2)) ^ 2 = Δt ^ 3 := by
      rw [← Real.rpow_natCast (Δt ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul hΔt_pos.le]
      norm_num
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), hrpow, Real.sq_sqrt hint_nn] at hsq
    exact hsq
  have hsum_trun :
      2 * T * ∑ j ∈ Finset.Icc 2 n, Δt * l2Norm valMap (τ₁ j) ^ 2 ≤
        20 * T * Δt ^ 4 * ∫ s in (0 : ℝ)..T, l2Norm valMap (u_h_ttt s) ^ 2 := by
    have hcont_sq : ContinuousOn (fun t ↦ l2Norm valMap (u_h_ttt t) ^ 2) (Set.Icc 0 T) :=
      (continuous_norm.comp_continuousOn hu_ttt_cont).pow 2
    have h2step := sum_Icc_integral_two_step_le hT hM hnM hcont_sq (fun _ _ ↦ sq_nonneg _)
    calc
      2 * T * ∑ j ∈ Finset.Icc 2 n, Δt * l2Norm valMap (τ₁ j) ^ 2
        ≤ 2 * T * ∑ j ∈ Finset.Icc 2 n,
            Δt * (5 * Δt ^ 3 * ∫ t in (((j - 2 : ℕ) : ℝ) * Δt)..((j : ℝ) * Δt),
              l2Norm valMap (u_h_ttt t) ^ 2) := by
          gcongr with j hj
          exact htrun_j j hj
      _ = 10 * T * Δt ^ 4 * ∑ j ∈ Finset.Icc 2 n,
            ∫ t in (((j - 2 : ℕ) : ℝ) * Δt)..((j : ℝ) * Δt),
              l2Norm valMap (u_h_ttt t) ^ 2 := by
          simp_rw [← mul_assoc]
          rw [← Finset.mul_sum]
          ring
      _ ≤ 10 * T * Δt ^ 4 * (2 * ∫ s in (0 : ℝ)..T, l2Norm valMap (u_h_ttt s) ^ 2) := by
          gcongr
      _ = 20 * T * Δt ^ 4 * ∫ s in (0 : ℝ)..T, l2Norm valMap (u_h_ttt s) ^ 2 := by ring
  have heta_term :
      14 * ν * Δt * gradNorm gradMap (-η_h 1) ^ 2 +
          2 * ν * ∑ j ∈ Finset.Icc 2 n, Δt * gradNorm gradMap (-η_h j) ^ 2 ≤
        14 * ν * T * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) S‖ *
          (2 + 4 * tildeC opt * (T ^ 2 / τ ^ 2)) *
          ∑ k ∈ Finset.univ.filter (fun k : Fin (M + 1) ↦ r ≤ k.val), lam k := by
    have hneg : ∀ j, gradNorm gradMap (-η_h j) ^ 2 = gradNorm gradMap (η_h j) ^ 2 := fun j ↦ by
      simp only [gradNorm_def, map_neg, norm_neg]
    simp_rw [hneg]
    have hIcc1 : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem1 : (1 : ℕ) ∉ Finset.Icc 2 n := by simp
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.Icc 2 n, Δt * gradNorm gradMap (η_h j) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg hΔt_pos.le (sq_nonneg _)
    have h5 := nu_sum_dt_gradNorm_eta_sq_le valMap gradMap hinj opt hν hT hτ hM hnM hr hd
      u_h_n heig hpos htail hCp
    have hle14 :
        14 * ν * Δt * gradNorm gradMap (η_h 1) ^ 2 +
            2 * ν * ∑ j ∈ Finset.Icc 2 n, Δt * gradNorm gradMap (η_h j) ^ 2 ≤
          14 * (ν * ∑ j ∈ Finset.Icc 1 n, Δt * gradNorm gradMap (η_h j) ^ 2) := by
      rw [hIcc1, Finset.sum_insert hnotmem1]
      nlinarith
    linarith
  have her_sq : l2Norm valMap (e_r n) ^ 2 ≤
      20 * Real.exp 4 *
          (l2Norm valMap (e_r 0) ^ 2 + Δt ^ 4 * M₂ ^ 2 +
            T * Δt ^ 4 * ∫ s in (0 : ℝ)..T, l2Norm valMap (u_h_ttt s) ^ 2) +
        14 * T * ν * Real.exp 4 * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) S‖ *
          (2 + 4 * tildeC opt * (T ^ 2 / τ ^ 2)) *
          ∑ k ∈ Finset.univ.filter (fun k : Fin (M + 1) ↦ r ≤ k.val), lam k := by
    have hgrad_nn : 0 ≤ 2 * ν * ∑ j ∈ Finset.Icc 1 n, Δt * gradNorm gradMap (e_r j) ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ mul_nonneg hΔt_pos.le (sq_nonneg _))
    have hexp_pos : 0 < Real.exp 4 := Real.exp_pos 4
    have h17 : 17 * l2Norm valMap (e_r 0) ^ 2 ≤ 20 * l2Norm valMap (e_r 0) ^ 2 := by
      have := sq_nonneg (l2Norm valMap (e_r 0)); linarith
    have hinner_le :
        17 * l2Norm valMap (e_r 0) ^ 2 + 28 * Δt ^ 2 * l2Norm valMap (τ₁ 1) ^ 2 +
            2 * T * ∑ j ∈ Finset.Icc 2 n, Δt * l2Norm valMap (τ₁ j) ^ 2 +
            14 * ν * Δt * gradNorm gradMap (-η_h 1) ^ 2 +
            2 * ν * ∑ j ∈ Finset.Icc 2 n, Δt * gradNorm gradMap (-η_h j) ^ 2 ≤
          20 * l2Norm valMap (e_r 0) ^ 2 + 20 * Δt ^ 4 * M₂ ^ 2 +
            20 * T * Δt ^ 4 * (∫ s in (0 : ℝ)..T, l2Norm valMap (u_h_ttt s) ^ 2) +
            14 * ν * T * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) S‖ *
              (2 + 4 * tildeC opt * (T ^ 2 / τ ^ 2)) *
              ∑ k ∈ Finset.univ.filter (fun k : Fin (M + 1) ↦ r ≤ k.val), lam k := by
      dsimp only [τ₁, η_h, u_h_n, Δt] at h17 htrun1_sq hsum_trun heta_term ⊢
      linarith
    calc
      l2Norm valMap (e_r n) ^ 2
        ≤ l2Norm valMap (e_r n) ^ 2 +
            2 * ν * ∑ j ∈ Finset.Icc 1 n, Δt * gradNorm gradMap (e_r j) ^ 2 := by linarith
      _ ≤ Real.exp 4 *
            (17 * l2Norm valMap (e_r 0) ^ 2 + 28 * Δt ^ 2 * l2Norm valMap (τ₁ 1) ^ 2 +
              2 * T * ∑ j ∈ Finset.Icc 2 n, Δt * l2Norm valMap (τ₁ j) ^ 2 +
              14 * ν * Δt * gradNorm gradMap (-η_h 1) ^ 2 +
              2 * ν * ∑ j ∈ Finset.Icc 2 n, Δt * gradNorm gradMap (-η_h j) ^ 2) := hstab
      _ ≤ Real.exp 4 *
            (20 * l2Norm valMap (e_r 0) ^ 2 + 20 * Δt ^ 4 * M₂ ^ 2 +
              20 * T * Δt ^ 4 * (∫ s in (0 : ℝ)..T, l2Norm valMap (u_h_ttt s) ^ 2) +
              14 * ν * T * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) S‖ *
                (2 + 4 * tildeC opt * (T ^ 2 / τ ^ 2)) *
                ∑ k ∈ Finset.univ.filter (fun k : Fin (M + 1) ↦ r ≤ k.val), lam k) :=
          mul_le_mul_of_nonneg_left hinner_le hexp_pos.le
      _ = 20 * Real.exp 4 *
            (l2Norm valMap (e_r 0) ^ 2 + Δt ^ 4 * M₂ ^ 2 +
              T * Δt ^ 4 * ∫ s in (0 : ℝ)..T, l2Norm valMap (u_h_ttt s) ^ 2) +
          14 * T * ν * Real.exp 4 * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) S‖ *
            (2 + 4 * tildeC opt * (T ^ 2 / τ ^ 2)) *
            ∑ k ∈ Finset.univ.filter (fun k : Fin (M + 1) ↦ r ≤ k.val), lam k := by ring
  have heta_n : l2Norm valMap (η_h n) ^ 2 ≤
      (2 + 4 * tildeC opt * (T ^ 2 / τ ^ 2)) *
        ∑ k ∈ Finset.univ.filter (fun k : Fin (M + 1) ↦ r ≤ k.val), lam k := by
    have hmax :=
      max_l2Norm_sub_podProj_sq_le valMap gradMap .L2 opt hT hτ hM hr u_h_n heig hCp n hnM
    simp only [cSpace_L2, mul_one] at hmax
    have hrev : l2Norm valMap (η_h n) = l2Norm valMap (u_h_n n - P (u_h_n n)) := by
      simp only [η_h, l2Norm_def, map_sub]; exact norm_sub_rev _ _
    rw [hrev]
    exact hmax
  exact (combine_error_decomposition valMap gradMap hT hh hM hnM hgal P u_r her_sq heta_n).trans
    (le_of_eq (by ring))

/-- First-step and second-step $H_0^1$-POD truncation residual bounds
(`temporal_POD_arxiv.tex` lines 666–694). -/
private lemma h10_pod_bdf2_tau1_sum_bound [CompleteSpace H₀] (valMap : V →ₗ[ℝ] H₀)
    (gradMap : V →ₗ[ℝ] H₁) (opt : InitialSnapshotOption)
    {T τ C_p M₂ : ℝ} {M r n : ℕ}
    (hT : 0 < T) (hτ : 0 < τ)
    (hM : 0 < M) (hΔt_le : T / (M : ℝ) ≤ T / 4) (hr : r ≤ M + 1)
    {u_h u_h_t u_h_tt u_h_ttt : ℝ → V}
    (hu_tt : ∀ t ∈ Set.Icc 0 T, HasDerivAt (fun s ↦ valMap (u_h s)) (valMap (u_h_t t)) t ∧
      HasDerivAt (fun s ↦ valMap (u_h_t s)) (valMap (u_h_tt t)) t)
    (hu_ttt : ∀ t ∈ Set.Icc 0 T, HasDerivAt (fun s ↦ valMap (u_h_tt s)) (valMap (u_h_ttt t)) t)
    (hu_ttt_cont : ContinuousOn (fun t ↦ valMap (u_h_ttt t)) (Set.Icc 0 T))
    (hM₂ : ∀ t ∈ Set.Icc 0 (T / (M : ℝ)), l2Norm valMap (u_h_tt t) ≤ M₂)
    {lam : Fin (M + 1) → ℝ} {v : Fin (M + 1) → Fin (M + 1) → ℝ}
    (heig : IsPodEigenSystem valMap gradMap .H10
      (diffQuotSnapshots opt T τ M (fun m ↦ u_h ((m : ℝ) * (T / (M : ℝ))))) lam v)
    (hCp : IsPoincareConst valMap gradMap C_p)
    (hnM : n ≤ M) :
    let Δt := T / (M : ℝ)
    let u_h_n : ℕ → V := fun m ↦ u_h ((m : ℝ) * Δt)
    let y := diffQuotSnapshots opt T τ M u_h_n
    let P := podProj valMap gradMap .H10 y lam v r hr
    let τ₁ : ℕ → V := fun m ↦ u_h_t ((m : ℝ) * Δt) - P (bdfStepDiff Δt u_h_n m)
    28 * Δt ^ 2 * l2Norm valMap (τ₁ 1) ^ 2 ≤
        14 * Δt ^ 4 * M₂ ^ 2 + 112 * (Δt / T) * C_p ^ 2 * (T / τ) ^ 2 *
          (∑ k ∈ Finset.univ.filter (fun k : Fin (M + 1) ↦ r ≤ k.val), lam k) ∧
      2 * T * ∑ j ∈ Finset.Icc 2 n, Δt * l2Norm valMap (τ₁ j) ^ 2 ≤
        (40 * T * Δt ^ 4 * ∫ s in (0 : ℝ)..T, l2Norm valMap (u_h_ttt s) ^ 2) +
          40 * C_p ^ 2 * (T / τ) ^ 2 *
            (∑ k ∈ Finset.univ.filter (fun k : Fin (M + 1) ↦ r ≤ k.val), lam k) := by
  intro Δt u_h_n y P τ₁
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hΔt_pos : 0 < Δt := div_pos hT hM_pos
  have hΔt_le_T : Δt ≤ T := by
    calc
      Δt ≤ T / 4 := hΔt_le
      _ ≤ T := by linarith
  let Λ := ∑ k ∈ Finset.univ.filter (fun k : Fin (M + 1) ↦ r ≤ k.val), lam k
  have hΛ_nn : 0 ≤ Λ := Finset.sum_nonneg fun k _ ↦ heig.2.1 k
  have hres := pod_projection_residual_sum_eq valMap gradMap .H10 heig hr
  have hN_pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
  have hN_ne : ((M + 1 : ℕ) : ℝ) ≠ 0 := hN_pos.ne'
  have hNM : ((M + 1 : ℕ) : ℝ) ≤ 2 * (M : ℝ) := by
    exact_mod_cast (show M + 1 ≤ 2 * M by omega)
  have hres_mul : ∑ j : Fin (M + 1), gradNorm gradMap (y j - P (y j)) ^ 2 =
      ((M + 1 : ℕ) : ℝ) * Λ := by
    calc
      ∑ j : Fin (M + 1), gradNorm gradMap (y j - P (y j)) ^ 2
        = ((M + 1 : ℕ) : ℝ) *
            (((M + 1 : ℕ) : ℝ)⁻¹ *
              ∑ j : Fin (M + 1), gradNorm gradMap (y j - P (y j)) ^ 2) := by
          rw [← mul_assoc, mul_inv_cancel₀ hN_ne, one_mul]
      _ = ((M + 1 : ℕ) : ℝ) * Λ := by
          congr 1
  have hsplit_res : ∑ j : Fin (M + 1), gradNorm gradMap (y j - P (y j)) ^ 2 =
      gradNorm gradMap (y ⟨0, Nat.succ_pos M⟩ - P (y ⟨0, Nat.succ_pos M⟩)) ^ 2 +
        ∑ m : Fin M,
          gradNorm gradMap (y ⟨m.val + 1, Nat.succ_lt_succ m.isLt⟩ -
            P (y ⟨m.val + 1, Nat.succ_lt_succ m.isLt⟩)) ^ 2 :=
    Fin.sum_univ_succ _
  have hdiff_grad_eq : ∀ m : Fin M,
      gradNorm gradMap (y ⟨m.val + 1, Nat.succ_lt_succ m.isLt⟩ -
          P (y ⟨m.val + 1, Nat.succ_lt_succ m.isLt⟩)) ^ 2 =
        τ ^ 2 * gradNorm gradMap (backwardDiff1 Δt u_h_n (m.val + 1) -
          P (backwardDiff1 Δt u_h_n (m.val + 1))) ^ 2 := by
    intro m
    have hy_eq : y ⟨m.val + 1, Nat.succ_lt_succ m.isLt⟩ -
        P (y ⟨m.val + 1, Nat.succ_lt_succ m.isLt⟩) =
        τ • (backwardDiff1 Δt u_h_n (m.val + 1) - P (backwardDiff1 Δt u_h_n (m.val + 1))) := by
      simp only [y, diffQuotSnapshots_succ]
      dsimp only [P]
      rw [podProj_smul, ← smul_sub]
    rw [hy_eq, gradNorm_smul, abs_of_nonneg hτ.le, mul_pow]
  have hsum_Icc_grad :
      ∑ m : Fin M, gradNorm gradMap (backwardDiff1 Δt u_h_n (m.val + 1) -
          P (backwardDiff1 Δt u_h_n (m.val + 1))) ^ 2 =
        ∑ j ∈ Finset.Icc 1 M,
          gradNorm gradMap (backwardDiff1 Δt u_h_n j - P (backwardDiff1 Δt u_h_n j)) ^ 2 := by
    refine Finset.sum_bij (fun m _ ↦ m.val + 1)
      (fun m _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun a _ b _ hab ↦ Fin.ext (by omega))
      (fun j hj ↦ ?_)
      (fun _ _ ↦ rfl)
    obtain ⟨hj1, hjM⟩ := Finset.mem_Icc.mp hj
    exact ⟨⟨j - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
  have hsum_diff1_grad :
      ∑ j ∈ Finset.Icc 1 M,
          gradNorm gradMap (backwardDiff1 Δt u_h_n j - P (backwardDiff1 Δt u_h_n j)) ^ 2 ≤
        (((M + 1 : ℕ) : ℝ) / τ ^ 2) * Λ := by
    have h0_nn : 0 ≤ gradNorm gradMap (y ⟨0, Nat.succ_pos M⟩ - P (y ⟨0, Nat.succ_pos M⟩)) ^ 2 :=
      sq_nonneg _
    have hτ2 : 0 < τ ^ 2 := sq_pos_of_pos hτ
    rw [div_mul_eq_mul_div, le_div_iff₀ hτ2]
    have htot : gradNorm gradMap (y ⟨0, Nat.succ_pos M⟩ - P (y ⟨0, Nat.succ_pos M⟩)) ^ 2 +
        τ ^ 2 * ∑ j ∈ Finset.Icc 1 M,
          gradNorm gradMap (backwardDiff1 Δt u_h_n j - P (backwardDiff1 Δt u_h_n j)) ^ 2 =
        ((M + 1 : ℕ) : ℝ) * Λ := by
      rw [← hres_mul, hsplit_res, ← hsum_Icc_grad, Finset.mul_sum]
      simp_rw [hdiff_grad_eq]
    nlinarith
  have hproj_d1_l2 : ∀ j ∈ Finset.Icc 1 M,
      l2Norm valMap (backwardDiff1 Δt u_h_n j - P (backwardDiff1 Δt u_h_n j)) ^ 2 ≤
        C_p ^ 2 *
          gradNorm gradMap (backwardDiff1 Δt u_h_n j - P (backwardDiff1 Δt u_h_n j)) ^ 2 := by
    intro j _
    have h := l2Norm_sq_le_cSpace_mul_podNorm_sq valMap gradMap .H10 hCp
      (backwardDiff1 Δt u_h_n j - P (backwardDiff1 Δt u_h_n j))
    simpa only [cSpace_H10, podNorm_H10] using h
  have hproj_d1_1 :
      l2Norm valMap (backwardDiff1 Δt u_h_n 1 - P (backwardDiff1 Δt u_h_n 1)) ^ 2 ≤
        (2 * T / (Δt * τ ^ 2)) * C_p ^ 2 * Λ := by
    have h1_mem : (1 : ℕ) ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨le_rfl, hM⟩
    have hterm_le_sum :
        gradNorm gradMap (backwardDiff1 Δt u_h_n 1 - P (backwardDiff1 Δt u_h_n 1)) ^ 2 ≤
          ∑ j ∈ Finset.Icc 1 M,
            gradNorm gradMap (backwardDiff1 Δt u_h_n j - P (backwardDiff1 Δt u_h_n j)) ^ 2 :=
      Finset.single_le_sum
        (f := fun j ↦
          gradNorm gradMap (backwardDiff1 Δt u_h_n j - P (backwardDiff1 Δt u_h_n j)) ^ 2)
        (fun _ _ ↦ sq_nonneg _) h1_mem
    have hCp2_nn : 0 ≤ C_p ^ 2 := sq_nonneg C_p
    calc
      l2Norm valMap (backwardDiff1 Δt u_h_n 1 - P (backwardDiff1 Δt u_h_n 1)) ^ 2
        ≤ C_p ^ 2 *
            gradNorm gradMap (backwardDiff1 Δt u_h_n 1 - P (backwardDiff1 Δt u_h_n 1)) ^ 2 :=
          hproj_d1_l2 1 h1_mem
      _ ≤ C_p ^ 2 * ((((M + 1 : ℕ) : ℝ) / τ ^ 2) * Λ) :=
          mul_le_mul_of_nonneg_left (hterm_le_sum.trans hsum_diff1_grad) hCp2_nn
      _ ≤ C_p ^ 2 * ((2 * (M : ℝ) / τ ^ 2) * Λ) := by gcongr
      _ = (2 * T / (Δt * τ ^ 2)) * C_p ^ 2 * Λ := by
          dsimp [Δt]
          field_simp [hM_pos.ne', hT.ne', hτ.ne']
  have htrun1_d1 : l2Norm valMap (u_h_t Δt - backwardDiff1 Δt u_h_n 1) ≤ (Δt / 2) * M₂ := by
    have hsub1 : Set.Icc (0 : ℝ) Δt ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right hΔt_le_T
    have h1 := norm_deriv_sub_backwardDiff1_le (B := H₀) hΔt_pos
      (fun t ht ↦ (hu_tt t (hsub1 ht)).1)
      (fun t ht ↦ (hu_tt t (hsub1 ht)).2)
      (HasDerivAt.continuousOn
        (f := fun s ↦ valMap (u_h_tt s)) (f' := fun s ↦ valMap (u_h_ttt s))
        (by simpa [Set.uIcc_of_le hΔt_pos.le] using fun t ht ↦ hu_ttt t (hsub1 ht)))
      hM₂
    have hmap : valMap (u_h_t Δt - backwardDiff1 Δt u_h_n 1) =
        valMap (u_h_t Δt) - backwardDiff1 Δt (fun m ↦ valMap (u_h_n m)) 1 := by
      simp only [backwardDiff1_one, Nat.cast_one, one_mul, map_sub, map_smul, u_h_n]
    simpa only [l2Norm_def, hmap] using h1
  have htau1_1_sq :
      28 * Δt ^ 2 * l2Norm valMap (τ₁ 1) ^ 2 ≤
        14 * Δt ^ 4 * M₂ ^ 2 + 112 * (Δt / T) * C_p ^ 2 * (T / τ) ^ 2 * Λ := by
    have hsplit1 : valMap (τ₁ 1) =
        valMap (u_h_t Δt - backwardDiff1 Δt u_h_n 1) +
          valMap (backwardDiff1 Δt u_h_n 1 - P (backwardDiff1 Δt u_h_n 1)) := by
      simp only [τ₁, bdfStepDiff_one, Nat.cast_one, one_mul, ← map_add]
      congr 1
      abel
    have htri : l2Norm valMap (τ₁ 1) ^ 2 ≤
        2 * l2Norm valMap (u_h_t Δt - backwardDiff1 Δt u_h_n 1) ^ 2 +
          2 * l2Norm valMap (backwardDiff1 Δt u_h_n 1 - P (backwardDiff1 Δt u_h_n 1)) ^ 2 := by
      have hle : l2Norm valMap (τ₁ 1) ≤
          l2Norm valMap (u_h_t Δt - backwardDiff1 Δt u_h_n 1) +
            l2Norm valMap (backwardDiff1 Δt u_h_n 1 - P (backwardDiff1 Δt u_h_n 1)) := by
        simpa only [l2Norm_def, hsplit1] using norm_add_le
          (valMap (u_h_t Δt - backwardDiff1 Δt u_h_n 1))
          (valMap (backwardDiff1 Δt u_h_n 1 - P (backwardDiff1 Δt u_h_n 1)))
      have h0 := l2Norm_nonneg valMap (τ₁ 1)
      have hsq : l2Norm valMap (τ₁ 1) ^ 2 ≤
          (l2Norm valMap (u_h_t Δt - backwardDiff1 Δt u_h_n 1) +
            l2Norm valMap (backwardDiff1 Δt u_h_n 1 - P (backwardDiff1 Δt u_h_n 1))) ^ 2 := by
        gcongr
      have h2 : 0 ≤ (l2Norm valMap (u_h_t Δt - backwardDiff1 Δt u_h_n 1) -
          l2Norm valMap (backwardDiff1 Δt u_h_n 1 - P (backwardDiff1 Δt u_h_n 1))) ^ 2 :=
        sq_nonneg _
      linarith
    have h0' := l2Norm_nonneg valMap (u_h_t Δt - backwardDiff1 Δt u_h_n 1)
    have hd1_sq : l2Norm valMap (u_h_t Δt - backwardDiff1 Δt u_h_n 1) ^ 2 ≤
        ((Δt / 2) * M₂) ^ 2 := pow_le_pow_left₀ h0' htrun1_d1 2
    have hcomb : Δt ^ 2 * l2Norm valMap (τ₁ 1) ^ 2 ≤
        (1 / 2 : ℝ) * Δt ^ 4 * M₂ ^ 2 + 4 * (Δt / T) * C_p ^ 2 * (T / τ) ^ 2 * Λ := by
      have hsum_terms : l2Norm valMap (τ₁ 1) ^ 2 ≤
          2 * ((Δt / 2) * M₂) ^ 2 + 2 * ((2 * T / (Δt * τ ^ 2)) * C_p ^ 2 * Λ) :=
        htri.trans (add_le_add (mul_le_mul_of_nonneg_left hd1_sq (by norm_num))
          (mul_le_mul_of_nonneg_left hproj_d1_1 (by norm_num)))
      calc
        Δt ^ 2 * l2Norm valMap (τ₁ 1) ^ 2
          ≤ Δt ^ 2 * (2 * ((Δt / 2) * M₂) ^ 2 +
              2 * ((2 * T / (Δt * τ ^ 2)) * C_p ^ 2 * Λ)) :=
            mul_le_mul_of_nonneg_left hsum_terms (sq_nonneg Δt)
        _ = (1 / 2 : ℝ) * Δt ^ 4 * M₂ ^ 2 + 4 * (Δt / T) * C_p ^ 2 * (T / τ) ^ 2 * Λ := by
            field_simp [hΔt_pos.ne', hT.ne', hτ.ne']
            ring
    linarith
  have htrun_d2 : ∀ j ∈ Finset.Icc 2 n,
      l2Norm valMap (u_h_t ((j : ℝ) * Δt) - backwardDiff2 Δt u_h_n j) ^ 2 ≤
        5 * Δt ^ 3 * ∫ t in (((j - 2 : ℕ) : ℝ) * Δt)..((j : ℝ) * Δt),
          l2Norm valMap (u_h_ttt t) ^ 2 := by
    intro j hj
    obtain ⟨hj2, hjn⟩ := Finset.mem_Icc.mp hj
    have hjM : j ≤ M := hjn.trans hnM
    have hjT : (j : ℝ) * Δt ≤ T := by
      have hj' : (j : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hjM
      calc
        (j : ℝ) * (T / (M : ℝ)) ≤ (M : ℝ) * (T / (M : ℝ)) := by gcongr
        _ = T := by field_simp [hM_pos.ne']
    have hsub_j : Set.Icc (((j - 2 : ℕ) : ℝ) * Δt) ((j : ℝ) * Δt) ⊆ Set.Icc 0 T :=
      Set.Icc_subset_Icc (by positivity) hjT
    have h2 := norm_deriv_sub_backwardDiff2_le (B := H₀) hΔt_pos hj2
      (fun t ht ↦ (hu_tt t (hsub_j ht)).1)
      (fun t ht ↦ (hu_tt t (hsub_j ht)).2)
      (fun t ht ↦ hu_ttt t (hsub_j ht))
      (hu_ttt_cont.mono hsub_j)
    have hmap : valMap (u_h_t ((j : ℝ) * Δt) - backwardDiff2 Δt u_h_n j) =
        valMap (u_h_t ((j : ℝ) * Δt)) -
          backwardDiff2 Δt (fun m ↦ valMap (u_h_n m)) j := by
      simp only [backwardDiff2_def, map_sub, map_add, map_smul, u_h_n]
    have h2' : l2Norm valMap (u_h_t ((j : ℝ) * Δt) - backwardDiff2 Δt u_h_n j) ≤
        Real.sqrt 5 * Δt ^ ((3 : ℝ) / 2) *
          Real.sqrt (∫ t in (((j - 2 : ℕ) : ℝ) * Δt)..((j : ℝ) * Δt),
            l2Norm valMap (u_h_ttt t) ^ 2) := by
      simpa only [l2Norm_def, hmap] using h2
    have h0 := l2Norm_nonneg valMap (u_h_t ((j : ℝ) * Δt) - backwardDiff2 Δt u_h_n j)
    have hint_nn : 0 ≤ ∫ t in (((j - 2 : ℕ) : ℝ) * Δt)..((j : ℝ) * Δt),
        l2Norm valMap (u_h_ttt t) ^ 2 :=
      intervalIntegral.integral_nonneg (by gcongr; exact Nat.cast_le.mpr (Nat.sub_le j 2))
        fun _ _ ↦ sq_nonneg _
    have hsq : l2Norm valMap (u_h_t ((j : ℝ) * Δt) - backwardDiff2 Δt u_h_n j) ^ 2 ≤
        (Real.sqrt 5 * Δt ^ ((3 : ℝ) / 2) *
          Real.sqrt (∫ t in (((j - 2 : ℕ) : ℝ) * Δt)..((j : ℝ) * Δt),
            l2Norm valMap (u_h_ttt t) ^ 2)) ^ 2 := by gcongr
    have hrpow : (Δt ^ ((3 : ℝ) / 2)) ^ 2 = Δt ^ 3 := by
      rw [← Real.rpow_natCast (Δt ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul hΔt_pos.le]
      norm_num
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), hrpow, Real.sq_sqrt hint_nn] at hsq
    exact hsq
  have hproj_d2 : ∀ j ∈ Finset.Icc 2 n,
      2 * l2Norm valMap (backwardDiff2 Δt u_h_n j - P (backwardDiff2 Δt u_h_n j)) ^ 2 ≤
        9 * l2Norm valMap (backwardDiff1 Δt u_h_n j - P (backwardDiff1 Δt u_h_n j)) ^ 2 +
          l2Norm valMap
            (backwardDiff1 Δt u_h_n (j - 1) - P (backwardDiff1 Δt u_h_n (j - 1))) ^ 2 := by
    intro j hj
    obtain ⟨hj2, _⟩ := Finset.mem_Icc.mp hj
    have hd2_decomp : backwardDiff2 Δt u_h_n j - P (backwardDiff2 Δt u_h_n j) =
        (3 / 2 : ℝ) • (backwardDiff1 Δt u_h_n j - P (backwardDiff1 Δt u_h_n j)) -
          (1 / 2 : ℝ) •
            (backwardDiff1 Δt u_h_n (j - 1) - P (backwardDiff1 Δt u_h_n (j - 1))) := by
      dsimp only [P]
      rw [backwardDiff2_eq_linearComb_backwardDiff1 Δt u_h_n hj2, podProj_sub, podProj_smul,
        podProj_smul]
      module
    let a := l2Norm valMap (backwardDiff1 Δt u_h_n j - P (backwardDiff1 Δt u_h_n j))
    let b := l2Norm valMap (backwardDiff1 Δt u_h_n (j - 1) - P (backwardDiff1 Δt u_h_n (j - 1)))
    have htri : l2Norm valMap (backwardDiff2 Δt u_h_n j - P (backwardDiff2 Δt u_h_n j)) ≤
        (3 / 2 : ℝ) * a + (1 / 2 : ℝ) * b := by
      have hle : ‖valMap (backwardDiff2 Δt u_h_n j - P (backwardDiff2 Δt u_h_n j))‖ ≤
          ‖valMap ((3 / 2 : ℝ) •
              (backwardDiff1 Δt u_h_n j - P (backwardDiff1 Δt u_h_n j)))‖ +
            ‖valMap ((1 / 2 : ℝ) •
              (backwardDiff1 Δt u_h_n (j - 1) - P (backwardDiff1 Δt u_h_n (j - 1))))‖ := by
        rw [hd2_decomp, map_sub]
        exact norm_sub_le _ _
      simp only [map_smul, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 3 / 2),
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)] at hle
      exact hle
    have h0 := l2Norm_nonneg valMap (backwardDiff2 Δt u_h_n j - P (backwardDiff2 Δt u_h_n j))
    have hsq : l2Norm valMap (backwardDiff2 Δt u_h_n j - P (backwardDiff2 Δt u_h_n j)) ^ 2 ≤
        ((3 / 2 : ℝ) * a + (1 / 2 : ℝ) * b) ^ 2 := pow_le_pow_left₀ h0 htri 2
    have h2 : 0 ≤ ((3 / 2 : ℝ) * a - (1 / 2 : ℝ) * b) ^ 2 := sq_nonneg _
    dsimp only [a, b] at hsq h2
    linarith
  have hsum_proj_d2 :
      2 * T * ∑ j ∈ Finset.Icc 2 n,
          Δt * (2 * l2Norm valMap (backwardDiff2 Δt u_h_n j - P (backwardDiff2 Δt u_h_n j)) ^ 2) ≤
        40 * C_p ^ 2 * (T / τ) ^ 2 * Λ := by
    let g : ℕ → ℝ := fun j ↦
      l2Norm valMap (backwardDiff1 Δt u_h_n j - P (backwardDiff1 Δt u_h_n j)) ^ 2
    have hg_nn : ∀ j, 0 ≤ g j := fun _ ↦ sq_nonneg _
    have hshift : ∑ j ∈ Finset.Icc 2 n, Δt * g (j - 1) =
        ∑ j ∈ Finset.Icc 1 (n - 1), Δt * g j := by
      refine Finset.sum_bij (fun j _ ↦ j - 1)
        (fun j hj ↦ by
          obtain ⟨hj2, hjn⟩ := Finset.mem_Icc.mp hj
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (fun a ha b hb hab ↦ by
          obtain ⟨ha2, _⟩ := Finset.mem_Icc.mp ha
          obtain ⟨hb2, _⟩ := Finset.mem_Icc.mp hb
          omega)
        (fun m hm ↦ by
          obtain ⟨hm1, hmn⟩ := Finset.mem_Icc.mp hm
          exact ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.add_sub_cancel m 1⟩)
        (fun _ _ ↦ rfl)
    have hsub1 : ∑ j ∈ Finset.Icc 2 n, Δt * g j ≤ ∑ j ∈ Finset.Icc 1 M, Δt * g j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc (by decide) hnM)
        fun j _ _ ↦ mul_nonneg hΔt_pos.le (hg_nn j)
    have hsub2 : ∑ j ∈ Finset.Icc 1 (n - 1), Δt * g j ≤ ∑ j ∈ Finset.Icc 1 M, Δt * g j :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Icc_subset_Icc_right ((Nat.sub_le n 1).trans hnM))
        fun j _ _ ↦ mul_nonneg hΔt_pos.le (hg_nn j)
    have hsum_M : ∑ j ∈ Finset.Icc 1 M, Δt * g j ≤ 2 * C_p ^ 2 * (T / τ ^ 2) * Λ := by
      have hCp2_nn : 0 ≤ C_p ^ 2 := sq_nonneg C_p
      calc
        ∑ j ∈ Finset.Icc 1 M, Δt * g j
          ≤ ∑ j ∈ Finset.Icc 1 M,
              Δt * (C_p ^ 2 *
                gradNorm gradMap (backwardDiff1 Δt u_h_n j - P (backwardDiff1 Δt u_h_n j)) ^ 2) :=
            Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hproj_d1_l2 j hj) hΔt_pos.le
        _ = Δt * C_p ^ 2 * ∑ j ∈ Finset.Icc 1 M,
              gradNorm gradMap (backwardDiff1 Δt u_h_n j - P (backwardDiff1 Δt u_h_n j)) ^ 2 := by
            rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
        _ ≤ Δt * C_p ^ 2 * ((((M + 1 : ℕ) : ℝ) / τ ^ 2) * Λ) := by gcongr
        _ ≤ Δt * C_p ^ 2 * ((2 * (M : ℝ) / τ ^ 2) * Λ) := by gcongr
        _ = 2 * C_p ^ 2 * (T / τ ^ 2) * Λ := by
            dsimp [Δt]; field_simp [hM_pos.ne', hτ.ne']
    have h10sum :
        ∑ j ∈ Finset.Icc 2 n,
            Δt * (2 * l2Norm valMap (backwardDiff2 Δt u_h_n j - P (backwardDiff2 Δt u_h_n j)) ^ 2) ≤
          10 * ∑ j ∈ Finset.Icc 1 M, Δt * g j := by
      calc
        ∑ j ∈ Finset.Icc 2 n,
            Δt * (2 * l2Norm valMap (backwardDiff2 Δt u_h_n j - P (backwardDiff2 Δt u_h_n j)) ^ 2)
          ≤ ∑ j ∈ Finset.Icc 2 n, Δt * (9 * g j + g (j - 1)) :=
            Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hproj_d2 j hj) hΔt_pos.le
        _ = 9 * ∑ j ∈ Finset.Icc 2 n, Δt * g j +
              ∑ j ∈ Finset.Icc 2 n, Δt * g (j - 1) := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
            ring
        _ = 9 * ∑ j ∈ Finset.Icc 2 n, Δt * g j +
              ∑ j ∈ Finset.Icc 1 (n - 1), Δt * g j := by rw [hshift]
        _ ≤ 9 * ∑ j ∈ Finset.Icc 1 M, Δt * g j +
              ∑ j ∈ Finset.Icc 1 M, Δt * g j := by linarith
        _ = 10 * ∑ j ∈ Finset.Icc 1 M, Δt * g j := by ring
    calc
      2 * T * ∑ j ∈ Finset.Icc 2 n,
          Δt * (2 * l2Norm valMap (backwardDiff2 Δt u_h_n j - P (backwardDiff2 Δt u_h_n j)) ^ 2)
        ≤ 2 * T * (10 * (2 * C_p ^ 2 * (T / τ ^ 2) * Λ)) := by
          gcongr
          exact h10sum.trans (mul_le_mul_of_nonneg_left hsum_M (by norm_num))
      _ = 40 * C_p ^ 2 * (T / τ) ^ 2 * Λ := by field_simp [hτ.ne']; ring
  have hsum_tau1_j :
      2 * T * ∑ j ∈ Finset.Icc 2 n, Δt * l2Norm valMap (τ₁ j) ^ 2 ≤
        (40 * T * Δt ^ 4 * ∫ s in (0 : ℝ)..T, l2Norm valMap (u_h_ttt s) ^ 2) +
          40 * C_p ^ 2 * (T / τ) ^ 2 * Λ := by
    have hsplit_tau : ∀ j ∈ Finset.Icc 2 n,
        l2Norm valMap (τ₁ j) ^ 2 ≤
          2 * l2Norm valMap (u_h_t ((j : ℝ) * Δt) - backwardDiff2 Δt u_h_n j) ^ 2 +
            2 * l2Norm valMap (backwardDiff2 Δt u_h_n j - P (backwardDiff2 Δt u_h_n j)) ^ 2 := by
      intro j hj
      have hsp : valMap (τ₁ j) =
          valMap (u_h_t ((j : ℝ) * Δt) - backwardDiff2 Δt u_h_n j) +
            valMap (backwardDiff2 Δt u_h_n j - P (backwardDiff2 Δt u_h_n j)) := by
        simp only [τ₁, bdfStepDiff_of_two_le Δt u_h_n (Finset.mem_Icc.mp hj).1, ← map_add]
        congr 1; abel
      have hle : l2Norm valMap (τ₁ j) ≤
          l2Norm valMap (u_h_t ((j : ℝ) * Δt) - backwardDiff2 Δt u_h_n j) +
            l2Norm valMap (backwardDiff2 Δt u_h_n j - P (backwardDiff2 Δt u_h_n j)) := by
        simpa only [l2Norm_def, hsp] using norm_add_le
          (valMap (u_h_t ((j : ℝ) * Δt) - backwardDiff2 Δt u_h_n j))
          (valMap (backwardDiff2 Δt u_h_n j - P (backwardDiff2 Δt u_h_n j)))
      have h0 := l2Norm_nonneg valMap (τ₁ j)
      have hsq : l2Norm valMap (τ₁ j) ^ 2 ≤
          (l2Norm valMap (u_h_t ((j : ℝ) * Δt) - backwardDiff2 Δt u_h_n j) +
            l2Norm valMap (backwardDiff2 Δt u_h_n j - P (backwardDiff2 Δt u_h_n j))) ^ 2 := by
        gcongr
      have h2 : 0 ≤ (l2Norm valMap (u_h_t ((j : ℝ) * Δt) - backwardDiff2 Δt u_h_n j) -
          l2Norm valMap (backwardDiff2 Δt u_h_n j - P (backwardDiff2 Δt u_h_n j))) ^ 2 :=
        sq_nonneg _
      linarith
    have hcont_sq : ContinuousOn (fun t ↦ l2Norm valMap (u_h_ttt t) ^ 2) (Set.Icc 0 T) :=
      (continuous_norm.comp_continuousOn hu_ttt_cont).pow 2
    have h2step := sum_Icc_integral_two_step_le hT hM hnM hcont_sq (fun _ _ ↦ sq_nonneg _)
    have hfirst_part :
        2 * T * ∑ j ∈ Finset.Icc 2 n,
            Δt * (2 * l2Norm valMap (u_h_t ((j : ℝ) * Δt) - backwardDiff2 Δt u_h_n j) ^ 2) ≤
          40 * T * Δt ^ 4 * ∫ s in (0 : ℝ)..T, l2Norm valMap (u_h_ttt s) ^ 2 := by
      calc
        2 * T * ∑ j ∈ Finset.Icc 2 n,
            Δt * (2 * l2Norm valMap (u_h_t ((j : ℝ) * Δt) - backwardDiff2 Δt u_h_n j) ^ 2)
          ≤ 2 * T * ∑ j ∈ Finset.Icc 2 n,
              Δt * (2 * (5 * Δt ^ 3 * ∫ t in (((j - 2 : ℕ) : ℝ) * Δt)..((j : ℝ) * Δt),
                l2Norm valMap (u_h_ttt t) ^ 2)) := by
            gcongr with j hj
            exact htrun_d2 j hj
        _ = 20 * T * Δt ^ 4 * ∑ j ∈ Finset.Icc 2 n,
              ∫ t in (((j - 2 : ℕ) : ℝ) * Δt)..((j : ℝ) * Δt),
                l2Norm valMap (u_h_ttt t) ^ 2 := by
            simp_rw [← mul_assoc]
            rw [← Finset.mul_sum]
            have hring : ∀ X : ℝ, 2 * T * (Δt * 2 * 5 * Δt ^ 3 * X) = 20 * T * Δt ^ 4 * X :=
              fun _ ↦ by ring
            exact hring (∑ j ∈ Finset.Icc 2 n,
              ∫ t in (((j - 2 : ℕ) : ℝ) * Δt)..((j : ℝ) * Δt), l2Norm valMap (u_h_ttt t) ^ 2)
        _ ≤ 20 * T * Δt ^ 4 * (2 * ∫ s in (0 : ℝ)..T, l2Norm valMap (u_h_ttt s) ^ 2) := by
            gcongr
        _ = 40 * T * Δt ^ 4 * ∫ s in (0 : ℝ)..T, l2Norm valMap (u_h_ttt s) ^ 2 := by ring
    calc
      2 * T * ∑ j ∈ Finset.Icc 2 n, Δt * l2Norm valMap (τ₁ j) ^ 2
        ≤ 2 * T * ∑ j ∈ Finset.Icc 2 n,
            Δt * (2 * l2Norm valMap (u_h_t ((j : ℝ) * Δt) - backwardDiff2 Δt u_h_n j) ^ 2 +
              2 * l2Norm valMap (backwardDiff2 Δt u_h_n j - P (backwardDiff2 Δt u_h_n j)) ^ 2) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hsplit_tau j hj) hΔt_pos.le)
            (by positivity)
      _ = 2 * T * ∑ j ∈ Finset.Icc 2 n,
            Δt * (2 * l2Norm valMap (u_h_t ((j : ℝ) * Δt) - backwardDiff2 Δt u_h_n j) ^ 2) +
          2 * T * ∑ j ∈ Finset.Icc 2 n,
            Δt * (2 * l2Norm valMap (backwardDiff2 Δt u_h_n j -
              P (backwardDiff2 Δt u_h_n j)) ^ 2) := by
          simp_rw [mul_add, Finset.sum_add_distrib, mul_add]
      _ ≤ (40 * T * Δt ^ 4 * ∫ s in (0 : ℝ)..T, l2Norm valMap (u_h_ttt s) ^ 2) +
            40 * C_p ^ 2 * (T / τ) ^ 2 * Λ := add_le_add hfirst_part hsum_proj_d2
  exact ⟨htau1_1_sq, hsum_tau1_j⟩

/-- Interior stability bound on $\|e_r^n\|_0^2$ for the $X = H_0^1(\Omega)$ POD-ROM $\mathrm{BDF}2$
method (`temporal_POD_arxiv.tex` lines 657–706). -/
private lemma h10_pod_bdf2_er_sq_bound [CompleteSpace H₀] (valMap : V →ₗ[ℝ] H₀)
    (gradMap : V →ₗ[ℝ] H₁) (opt : InitialSnapshotOption)
    {X_h : Submodule ℝ V} {ν T τ C_p M₂ : ℝ} {M r : ℕ}
    (hν : 0 ≤ ν) (hT : 0 < T) (hτ : 0 < τ)
    (hM : 0 < M) (hΔt_le : T / (M : ℝ) ≤ T / 4) (hr : r ≤ M + 1)
    {u_h u_h_t u_h_tt u_h_ttt f : ℝ → V}
    (hfom : IsGalerkinFOM valMap gradMap X_h ν T u_h u_h_t f)
    (hu_tt : ∀ t ∈ Set.Icc 0 T, HasDerivAt (fun s ↦ valMap (u_h s)) (valMap (u_h_t t)) t ∧
      HasDerivAt (fun s ↦ valMap (u_h_t s)) (valMap (u_h_tt t)) t)
    (hu_ttt : ∀ t ∈ Set.Icc 0 T, HasDerivAt (fun s ↦ valMap (u_h_tt s)) (valMap (u_h_ttt t)) t)
    (hu_ttt_cont : ContinuousOn (fun t ↦ valMap (u_h_ttt t)) (Set.Icc 0 T))
    (hM₂ : ∀ t ∈ Set.Icc 0 (T / (M : ℝ)), l2Norm valMap (u_h_tt t) ≤ M₂)
    {lam : Fin (M + 1) → ℝ} {v : Fin (M + 1) → Fin (M + 1) → ℝ}
    (heig : IsPodEigenSystem valMap gradMap .H10
      (diffQuotSnapshots opt T τ M (fun m ↦ u_h ((m : ℝ) * (T / (M : ℝ))))) lam v)
    (hr_le_d : ∀ i : Fin r, 0 < lam (Fin.castLE hr i))
    (hsub : podSubspace (diffQuotSnapshots opt T τ M (fun m ↦ u_h ((m : ℝ) * (T / (M : ℝ)))))
      lam v r hr ≤ X_h)
    (hCp : IsPoincareConst valMap gradMap C_p)
    {u_r : ℕ → V}
    (hrom : IsPodRomBdf2 valMap gradMap
      (podSubspace (diffQuotSnapshots opt T τ M (fun m ↦ u_h ((m : ℝ) * (T / (M : ℝ)))))
        lam v r hr) ν T M f u_r) :
    let Δt := T / (M : ℝ)
    let u_h_n : ℕ → V := fun m ↦ u_h ((m : ℝ) * Δt)
    let y := diffQuotSnapshots opt T τ M u_h_n
    let P := podProj valMap gradMap .H10 y lam v r hr
    ∀ n ∈ Finset.Icc 1 M,
      l2Norm valMap (u_r n - P (u_h_n n)) ^ 2 ≤
        20 * Real.exp 4 *
            (l2Norm valMap (u_r 0 - P (u_h_n 0)) ^ 2 + Δt ^ 4 * M₂ ^ 2 +
              2 * T * Δt ^ 4 * ∫ s in (0 : ℝ)..T, l2Norm valMap (u_h_ttt s) ^ 2) +
          (40 * Real.exp 4 + 112 * Real.exp 4 * (Δt / T)) * C_p ^ 2 * (T / τ) ^ 2 *
            (∑ k ∈ Finset.univ.filter (fun k : Fin (M + 1) ↦ r ≤ k.val), lam k) := by
  intro Δt u_h_n y P n hn
  obtain ⟨hn1, hnM⟩ := Finset.mem_Icc.mp hn
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hΔt_pos : 0 < Δt := div_pos hT hM_pos
  let e_r : ℕ → V := fun m ↦ u_r m - P (u_h_n m)
  let τ₁ : ℕ → V := fun m ↦ u_h_t ((m : ℝ) * Δt) - P (bdfStepDiff Δt u_h_n m)
  let Λ := ∑ k ∈ Finset.univ.filter (fun k : Fin (M + 1) ↦ r ≤ k.val), lam k
  have herr_eq := h10_error_equation valMap gradMap hT hM hr hfom heig hr_le_d hsub hrom
  have he_mem : ∀ m ≤ M, e_r m ∈ podSubspace y lam v r hr := fun m hm ↦
    Submodule.sub_mem _ (hrom.1 m hm) (podProj_mem_podSubspace _ _ _ _ _ _ _ _ _)
  have hstab := pod_bdf2_stability_estimate valMap gradMap (podSubspace y lam v r hr)
    hν hT hM hΔt_le hn1 hnM he_mem herr_eq
  obtain ⟨htau1_1_sq, hsum_tau1_j⟩ := h10_pod_bdf2_tau1_sum_bound valMap gradMap opt
    hT hτ hM hΔt_le hr hu_tt hu_ttt hu_ttt_cont hM₂ heig hCp hnM
  have hgrad_nn : 0 ≤ 2 * ν * ∑ j ∈ Finset.Icc 1 n, Δt * gradNorm gradMap (e_r j) ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ mul_nonneg hΔt_pos.le (sq_nonneg _))
  have hexp_pos : 0 < Real.exp 4 := Real.exp_pos 4
  have h17 : 17 * l2Norm valMap (e_r 0) ^ 2 ≤ 20 * l2Norm valMap (e_r 0) ^ 2 := by
    have := sq_nonneg (l2Norm valMap (e_r 0)); linarith
  have h14 : 14 * Δt ^ 4 * M₂ ^ 2 ≤ 20 * Δt ^ 4 * M₂ ^ 2 := by
    have : 0 ≤ Δt ^ 4 * M₂ ^ 2 := by positivity
    linarith
  have hzero_term :
      14 * ν * Δt * gradNorm gradMap 0 ^ 2 +
        2 * ν * ∑ j ∈ Finset.Icc 2 n, Δt * gradNorm gradMap 0 ^ 2 = 0 := by
    simp only [gradNorm_zero, sq, mul_zero, Finset.sum_const_zero, add_zero]
  have hinner_le :
      17 * l2Norm valMap (e_r 0) ^ 2 + 28 * Δt ^ 2 * l2Norm valMap (τ₁ 1) ^ 2 +
          2 * T * ∑ j ∈ Finset.Icc 2 n, Δt * l2Norm valMap (τ₁ j) ^ 2 +
          14 * ν * Δt * gradNorm gradMap 0 ^ 2 +
          2 * ν * ∑ j ∈ Finset.Icc 2 n, Δt * gradNorm gradMap 0 ^ 2 ≤
        20 * l2Norm valMap (e_r 0) ^ 2 + 20 * Δt ^ 4 * M₂ ^ 2 +
          40 * T * Δt ^ 4 * (∫ s in (0 : ℝ)..T, l2Norm valMap (u_h_ttt s) ^ 2) +
          (40 + 112 * (Δt / T)) * C_p ^ 2 * (T / τ) ^ 2 * Λ := by
    have h123 := add_le_add (add_le_add h17 htau1_1_sq) hsum_tau1_j
    have h12345 := add_le_add h123 (le_of_eq hzero_term)
    have hring1 : ∀ A B C D X Y Z : ℝ,
        ((A + (B + C * X * Y * Z)) + D) + 0 = A + B + D + C * X * Y * Z :=
      fun _ _ _ _ _ _ _ ↦ by ring
    have hring2 : ∀ A B C D X Y Z : ℝ,
        A + B + (C + 40 * X * Y * Z) + D * X * Y * Z = (A + B + C) + (40 + D) * X * Y * Z :=
      fun _ _ _ _ _ _ _ ↦ by ring
    have hstep :
        ((20 * l2Norm valMap (e_r 0) ^ 2 +
            (14 * Δt ^ 4 * M₂ ^ 2 + 112 * (Δt / T) * C_p ^ 2 * (T / τ) ^ 2 * Λ)) +
            (40 * T * Δt ^ 4 * (∫ s in (0 : ℝ)..T, l2Norm valMap (u_h_ttt s) ^ 2) +
              40 * C_p ^ 2 * (T / τ) ^ 2 * Λ)) + 0 ≤
          20 * l2Norm valMap (e_r 0) ^ 2 + 20 * Δt ^ 4 * M₂ ^ 2 +
            40 * T * Δt ^ 4 * (∫ s in (0 : ℝ)..T, l2Norm valMap (u_h_ttt s) ^ 2) +
            (40 + 112 * (Δt / T)) * C_p ^ 2 * (T / τ) ^ 2 * Λ := by
      rw [hring1 (20 * l2Norm valMap (e_r 0) ^ 2) (14 * Δt ^ 4 * M₂ ^ 2) (112 * (Δt / T))
        (40 * T * Δt ^ 4 * (∫ s in (0 : ℝ)..T, l2Norm valMap (u_h_ttt s) ^ 2) +
          40 * C_p ^ 2 * (T / τ) ^ 2 * Λ) (C_p ^ 2) ((T / τ) ^ 2) Λ]
      rw [hring2 (20 * l2Norm valMap (e_r 0) ^ 2) (14 * Δt ^ 4 * M₂ ^ 2)
        (40 * T * Δt ^ 4 * (∫ s in (0 : ℝ)..T, l2Norm valMap (u_h_ttt s) ^ 2))
        (112 * (Δt / T)) (C_p ^ 2) ((T / τ) ^ 2) Λ]
      gcongr
    have hassoc : ∀ P₁ P₂ P₃ P₄ P₅ : ℝ,
        P₁ + P₂ + P₃ + P₄ + P₅ = (P₁ + P₂ + P₃) + (P₄ + P₅) := fun _ _ _ _ _ ↦ by ring
    rw [hassoc]
    exact h12345.trans hstep
  have hmul_exp := mul_le_mul_of_nonneg_left hinner_le hexp_pos.le
  have hring : ∀ A B C1 C2 D1 D2 D3 E F1 F2 F3 : ℝ,
      A * (20 * B + 20 * C1 * C2 + 40 * D1 * D2 * D3 + (40 + 112 * E) * F1 * F2 * F3) =
        20 * A * (B + C1 * C2 + 2 * D1 * D2 * D3) + (40 * A + 112 * A * E) * F1 * F2 * F3 :=
    fun _ _ _ _ _ _ _ _ _ _ _ ↦ by ring
  dsimp only at hstab
  calc
    l2Norm valMap (e_r n) ^ 2
      ≤ l2Norm valMap (e_r n) ^ 2 +
          2 * ν * ∑ j ∈ Finset.Icc 1 n, Δt * gradNorm gradMap (e_r j) ^ 2 :=
        le_add_of_nonneg_right hgrad_nn
    _ ≤ Real.exp 4 *
          (17 * l2Norm valMap (e_r 0) ^ 2 + 28 * Δt ^ 2 * l2Norm valMap (τ₁ 1) ^ 2 +
            2 * T * ∑ j ∈ Finset.Icc 2 n, Δt * l2Norm valMap (τ₁ j) ^ 2 +
            14 * ν * Δt * gradNorm gradMap 0 ^ 2 +
            2 * ν * ∑ j ∈ Finset.Icc 2 n, Δt * gradNorm gradMap 0 ^ 2) := hstab
    _ ≤ Real.exp 4 *
          (20 * l2Norm valMap (e_r 0) ^ 2 + 20 * Δt ^ 4 * M₂ ^ 2 +
            40 * T * Δt ^ 4 * (∫ s in (0 : ℝ)..T, l2Norm valMap (u_h_ttt s) ^ 2) +
            (40 + 112 * (Δt / T)) * C_p ^ 2 * (T / τ) ^ 2 * Λ) := hmul_exp
    _ = 20 * Real.exp 4 *
          (l2Norm valMap (e_r 0) ^ 2 + Δt ^ 4 * M₂ ^ 2 +
            2 * T * Δt ^ 4 * ∫ s in (0 : ℝ)..T, l2Norm valMap (u_h_ttt s) ^ 2) +
        (40 * Real.exp 4 + 112 * Real.exp 4 * (Δt / T)) * C_p ^ 2 * (T / τ) ^ 2 * Λ :=
        hring (Real.exp 4) (l2Norm valMap (e_r 0) ^ 2) (Δt ^ 4) (M₂ ^ 2)
          T (Δt ^ 4) (∫ s in (0 : ℝ)..T, l2Norm valMap (u_h_ttt s) ^ 2)
          (Δt / T) (C_p ^ 2) ((T / τ) ^ 2) Λ

/-- **Theorem 2 (Sharp Proved Form)**: unconditional pointwise-in-time
second-order $L^2(\Omega)$ error bound for the difference-quotient POD-ROM $\mathrm{BDF}2$ method
with $X = H_0^1(\Omega)$ and $\Delta t \le T / 4$, preserving the exact constants produced by the
proof in `temporal_POD_arxiv.tex` lines 657–710. -/
theorem h10_pod_bdf2_error_bound_sharp [CompleteSpace H₀] (valMap : V →ₗ[ℝ] H₀)
    (gradMap : V →ₗ[ℝ] H₁) (opt : InitialSnapshotOption)
    {X_h : Submodule ℝ V} {ν T τ C_p C_u h M₂ : ℝ} {M r l : ℕ}
    (hν : 0 ≤ ν) (hT : 0 < T) (hτ : 0 < τ) (hh : 0 ≤ h)
    (hM : 0 < M) (hΔt_le : T / (M : ℝ) ≤ T / 4) (hr : r ≤ M + 1)
    {u u_h u_h_t u_h_tt u_h_ttt f : ℝ → V}
    (hfom : IsGalerkinFOM valMap gradMap X_h ν T u_h u_h_t f)
    (hgal : HasGalerkinErrorBound valMap gradMap T u u_h C_u h l)
    (hu_tt : ∀ t ∈ Set.Icc 0 T, HasDerivAt (fun s ↦ valMap (u_h s)) (valMap (u_h_t t)) t ∧
      HasDerivAt (fun s ↦ valMap (u_h_t s)) (valMap (u_h_tt t)) t)
    (hu_ttt : ∀ t ∈ Set.Icc 0 T, HasDerivAt (fun s ↦ valMap (u_h_tt s)) (valMap (u_h_ttt t)) t)
    (hu_ttt_cont : ContinuousOn (fun t ↦ valMap (u_h_ttt t)) (Set.Icc 0 T))
    (hM₂ : ∀ t ∈ Set.Icc 0 (T / (M : ℝ)), l2Norm valMap (u_h_tt t) ≤ M₂)
    {lam : Fin (M + 1) → ℝ} {v : Fin (M + 1) → Fin (M + 1) → ℝ}
    (heig : IsPodEigenSystem valMap gradMap .H10
      (diffQuotSnapshots opt T τ M (fun m ↦ u_h ((m : ℝ) * (T / (M : ℝ))))) lam v)
    (hr_le_d : ∀ i : Fin r, 0 < lam (Fin.castLE hr i))
    (hsub : podSubspace (diffQuotSnapshots opt T τ M (fun m ↦ u_h ((m : ℝ) * (T / (M : ℝ)))))
      lam v r hr ≤ X_h)
    (hCp : IsPoincareConst valMap gradMap C_p)
    {u_r : ℕ → V}
    (hrom : IsPodRomBdf2 valMap gradMap
      (podSubspace (diffQuotSnapshots opt T τ M (fun m ↦ u_h ((m : ℝ) * (T / (M : ℝ)))))
        lam v r hr) ν T M f u_r) :
    let Δt := T / (M : ℝ)
    let u_h_n : ℕ → V := fun m ↦ u_h ((m : ℝ) * Δt)
    let y := diffQuotSnapshots opt T τ M u_h_n
    let P := podProj valMap gradMap .H10 y lam v r hr
    ∀ n ∈ Finset.Icc 1 M,
      l2Norm valMap (u_r n - u ((n : ℝ) * Δt)) ^ 2 ≤
        60 * Real.exp 4 *
            (l2Norm valMap (u_r 0 - P (u_h_n 0)) ^ 2 +
              Δt ^ 4 * M₂ ^ 2 +
              2 * T * Δt ^ 4 * ∫ s in (0 : ℝ)..T, l2Norm valMap (u_h_ttt s) ^ 2) +
          ((120 * Real.exp 4 + 336 * Real.exp 4 * (Δt / T) + 12 * tildeC opt) *
              (T / τ) ^ 2 + 6) * C_p ^ 2 *
            (∑ k ∈ Finset.univ.filter (fun k : Fin (M + 1) ↦ r ≤ k.val), lam k) +
          3 * C_u ^ 2 * h ^ (2 * (l + 1)) := by
  intro Δt u_h_n y P n hn
  obtain ⟨_, hnM⟩ := Finset.mem_Icc.mp hn
  have her_sq := h10_pod_bdf2_er_sq_bound valMap gradMap opt hν hT hτ hM hΔt_le hr
    hfom hu_tt hu_ttt hu_ttt_cont hM₂ heig hr_le_d hsub hCp hrom n hn
  have heta_n : l2Norm valMap (P (u_h_n n) - u_h_n n) ^ 2 ≤
      (2 + 4 * tildeC opt * (T / τ) ^ 2) * C_p ^ 2 *
        (∑ k ∈ Finset.univ.filter (fun k : Fin (M + 1) ↦ r ≤ k.val), lam k) := by
    have heig' :
        IsPodEigenSystem valMap gradMap .H10 (diffQuotSnapshots opt T τ M u_h_n) lam v := by
      dsimp only [u_h_n, Δt]; exact heig
    have hmax := max_l2Norm_sub_podProj_sq_le valMap gradMap .H10 opt hT hτ hM hr
      u_h_n heig' hCp n hnM
    simp only [cSpace_H10, ← div_pow] at hmax
    have hrev : l2Norm valMap (P (u_h_n n) - u_h_n n) = l2Norm valMap (u_h_n n - P (u_h_n n)) := by
      simp only [l2Norm_def, map_sub]; exact norm_sub_rev _ _
    rw [hrev]
    exact hmax
  have hcomb := combine_error_decomposition valMap gradMap hT hh hM hnM hgal P u_r her_sq heta_n
  have hring : ∀ A B C D E F G : ℝ,
      3 * (20 * A * B + (40 * A + 112 * A * C) * E * D * F) +
          3 * ((2 + 4 * G * D) * E * F) =
        60 * A * B + ((120 * A + 336 * A * C + 12 * G) * D + 6) * E * F :=
    fun _ _ _ _ _ _ _ ↦ by ring
  rw [hring] at hcomb
  exact hcomb

/-- **Theorem 2 (Exact Printed Formula)**: exact printed bound of
Theorem 2 with $C_1 = 4 e^4 (10 + \Delta t / T) + 2 + 4 \tilde{C}$ whenever
$324 e^4 (\Delta t / T)(T/\tau)^2 + 6 \le 6 (T/\tau)^2$ and $T \le 1$. -/
theorem h10_pod_bdf2_error_bound [CompleteSpace H₀] (valMap : V →ₗ[ℝ] H₀)
    (gradMap : V →ₗ[ℝ] H₁) (opt : InitialSnapshotOption)
    {X_h : Submodule ℝ V} {ν T τ C_p C_u h M₂ : ℝ} {M r l : ℕ}
    (hν : 0 ≤ ν) (hT : 0 < T) (hτ : 0 < τ) (hh : 0 ≤ h)
    (hM : 0 < M) (hΔt_le : T / (M : ℝ) ≤ T / 4) (hr : r ≤ M + 1)
    (hregime : 324 * Real.exp 4 * ((T / (M : ℝ)) / T) * (T / τ) ^ 2 + 6 ≤ 6 * (T / τ) ^ 2)
    (hT1 : T ≤ 1)
    {u u_h u_h_t u_h_tt u_h_ttt f : ℝ → V}
    (hfom : IsGalerkinFOM valMap gradMap X_h ν T u_h u_h_t f)
    (hgal : HasGalerkinErrorBound valMap gradMap T u u_h C_u h l)
    (hu_tt : ∀ t ∈ Set.Icc 0 T, HasDerivAt (fun s ↦ valMap (u_h s)) (valMap (u_h_t t)) t ∧
      HasDerivAt (fun s ↦ valMap (u_h_t s)) (valMap (u_h_tt t)) t)
    (hu_ttt : ∀ t ∈ Set.Icc 0 T, HasDerivAt (fun s ↦ valMap (u_h_tt s)) (valMap (u_h_ttt t)) t)
    (hu_ttt_cont : ContinuousOn (fun t ↦ valMap (u_h_ttt t)) (Set.Icc 0 T))
    (hM₂ : ∀ t ∈ Set.Icc 0 (T / (M : ℝ)), l2Norm valMap (u_h_tt t) ≤ M₂)
    {lam : Fin (M + 1) → ℝ} {v : Fin (M + 1) → Fin (M + 1) → ℝ}
    (heig : IsPodEigenSystem valMap gradMap .H10
      (diffQuotSnapshots opt T τ M (fun m ↦ u_h ((m : ℝ) * (T / (M : ℝ))))) lam v)
    (hr_le_d : ∀ i : Fin r, 0 < lam (Fin.castLE hr i))
    (hsub : podSubspace (diffQuotSnapshots opt T τ M (fun m ↦ u_h ((m : ℝ) * (T / (M : ℝ)))))
      lam v r hr ≤ X_h)
    (hCp : IsPoincareConst valMap gradMap C_p)
    {u_r : ℕ → V}
    (hrom : IsPodRomBdf2 valMap gradMap
      (podSubspace (diffQuotSnapshots opt T τ M (fun m ↦ u_h ((m : ℝ) * (T / (M : ℝ)))))
        lam v r hr) ν T M f u_r) :
    let Δt := T / (M : ℝ)
    let C₁ := 4 * Real.exp 4 * (10 + Δt / T) + 2 + 4 * tildeC opt
    let u_h_n : ℕ → V := fun m ↦ u_h ((m : ℝ) * Δt)
    let y := diffQuotSnapshots opt T τ M u_h_n
    let P := podProj valMap gradMap .H10 y lam v r hr
    ∀ m ∈ Finset.Icc 1 M,
      l2Norm valMap (u_r m - u ((m : ℝ) * Δt)) ^ 2 ≤
        60 * Real.exp 4 *
            (l2Norm valMap (u_r 0 - P (u_h_n 0)) ^ 2 +
              Δt ^ 4 * M₂ ^ 2 +
              2 * Δt ^ 4 * ∫ s in (0 : ℝ)..T, l2Norm valMap (u_h_ttt s) ^ 2) +
          3 * C₁ * C_p ^ 2 * (T / τ) ^ 2 *
            (∑ k ∈ Finset.univ.filter (fun k : Fin (M + 1) ↦ r ≤ k.val), lam k) +
          3 * C_u ^ 2 * h ^ (2 * (l + 1)) := by
  intro Δt C₁ u_h_n y P n hn
  have hsharp := h10_pod_bdf2_error_bound_sharp valMap gradMap opt hν hT hτ hh hM hΔt_le hr
    hfom hgal hu_tt hu_ttt hu_ttt_cont hM₂ heig hr_le_d hsub hCp hrom n hn
  have hΛ_nn : 0 ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin (M + 1) ↦ r ≤ k.val), lam k :=
    Finset.sum_nonneg fun k _ ↦ heig.2.1 k
  have hCp2_nn : 0 ≤ C_p ^ 2 := sq_nonneg C_p
  have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..T, l2Norm valMap (u_h_ttt s) ^ 2 :=
    intervalIntegral.integral_nonneg hT.le fun _ _ ↦ sq_nonneg _
  have hint_T :
      60 * Real.exp 4 *
          (l2Norm valMap (u_r 0 - P (u_h_n 0)) ^ 2 + Δt ^ 4 * M₂ ^ 2 +
            2 * T * Δt ^ 4 * ∫ s in (0 : ℝ)..T, l2Norm valMap (u_h_ttt s) ^ 2) ≤
        60 * Real.exp 4 *
          (l2Norm valMap (u_r 0 - P (u_h_n 0)) ^ 2 + Δt ^ 4 * M₂ ^ 2 +
            2 * Δt ^ 4 * ∫ s in (0 : ℝ)..T, l2Norm valMap (u_h_ttt s) ^ 2) := by
    gcongr
    linarith
  have hcoeff :
      ((120 * Real.exp 4 + 336 * Real.exp 4 * (Δt / T) + 12 * tildeC opt) * (T / τ) ^ 2 + 6) *
          C_p ^ 2 * (∑ k ∈ Finset.univ.filter (fun k : Fin (M + 1) ↦ r ≤ k.val), lam k) ≤
        3 * C₁ * C_p ^ 2 * (T / τ) ^ 2 *
          (∑ k ∈ Finset.univ.filter (fun k : Fin (M + 1) ↦ r ≤ k.val), lam k) := by
    have hlin :
        ((120 * Real.exp 4 + 336 * Real.exp 4 * (Δt / T) + 12 * tildeC opt) * (T / τ) ^ 2 + 6) ≤
          3 * C₁ * (T / τ) ^ 2 := by
      have hexp_nn : 0 ≤ Real.exp 4 * (T / τ) ^ 2 := by positivity
      dsimp [C₁, Δt]
      linarith
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlin hCp2_nn) hΛ_nn
    have hcomm : ∀ X Y Z : ℝ, (X * Y) * Z = X * Z * Y := fun _ _ _ ↦ by ring
    rw [hcomm (3 * C₁) ((T / τ) ^ 2) (C_p ^ 2)] at hmul
    exact hmul
  exact hsharp.trans (add_le_add (add_le_add hint_T hcoeff) le_rfl)

end MainErrorBounds

section SobolevSpecialization

variable {n : ℕ}

/-- Concrete instantiation of **Theorem 1** on
the Sobolev space $H_0^1(\Omega) = W^{1,2}_0(\Omega)$ (`TauCeti.W1p0 volume Omega 2`) for any
open domain $\Omega \subseteq B(c, R) \subset \mathbb{R}^{n+1}$. -/
theorem l2_pod_bdf2_error_bound_sobolev
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {c : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    (hOmega : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Metric.ball c R)
    (opt : InitialSnapshotOption)
    {X_h : Submodule ℝ (TauCeti.W1p0 volume Omega 2)} {ν T τ C_u h M₂ : ℝ} {M r d l : ℕ}
    (hν : 0 ≤ ν) (hT : 0 < T) (hτ : 0 < τ) (hh : 0 ≤ h)
    (hM : 0 < M) (hΔt_le : T / (M : ℝ) ≤ T / 4)
    (hr : r ≤ M + 1) (hd : d ≤ M + 1)
    {u u_h u_h_t u_h_tt u_h_ttt f : ℝ → TauCeti.W1p0 volume Omega 2}
    (hfom : IsGalerkinFOM (sobolevValueLM Omega) (sobolevGradLM Omega) X_h ν T u_h u_h_t f)
    (hgal : HasGalerkinErrorBound (sobolevValueLM Omega) (sobolevGradLM Omega) T u u_h C_u h l)
    (hu_tt : ∀ t ∈ Set.Icc 0 T,
      HasDerivAt (fun s ↦ sobolevValueLM Omega (u_h s)) (sobolevValueLM Omega (u_h_t t)) t ∧
        HasDerivAt (fun s ↦ sobolevValueLM Omega (u_h_t s)) (sobolevValueLM Omega (u_h_tt t)) t)
    (hu_ttt : ∀ t ∈ Set.Icc 0 T,
      HasDerivAt (fun s ↦ sobolevValueLM Omega (u_h_tt s)) (sobolevValueLM Omega (u_h_ttt t)) t)
    (hu_ttt_cont : ContinuousOn (fun t ↦ sobolevValueLM Omega (u_h_ttt t)) (Set.Icc 0 T))
    (hM₂ : ∀ t ∈ Set.Icc 0 (T / (M : ℝ)), l2Norm (sobolevValueLM Omega) (u_h_tt t) ≤ M₂)
    {lam : Fin (M + 1) → ℝ} {v : Fin (M + 1) → Fin (M + 1) → ℝ}
    (heig : IsPodEigenSystem (sobolevValueLM Omega) (sobolevGradLM Omega) .L2
      (diffQuotSnapshots opt T τ M (fun m ↦ u_h ((m : ℝ) * (T / (M : ℝ))))) lam v)
    (hpos : ∀ i : Fin d, 0 < lam (Fin.castLE hd i))
    (htail : ∀ k : Fin (M + 1), d ≤ k.val → lam k = 0)
    (hr_le_d : ∀ i : Fin r, 0 < lam (Fin.castLE hr i))
    (hsub : podSubspace (diffQuotSnapshots opt T τ M (fun m ↦ u_h ((m : ℝ) * (T / (M : ℝ)))))
      lam v r hr ≤ X_h)
    {u_r : ℕ → TauCeti.W1p0 volume Omega 2}
    (hrom : IsPodRomBdf2 (sobolevValueLM Omega) (sobolevGradLM Omega)
      (podSubspace (diffQuotSnapshots opt T τ M (fun m ↦ u_h ((m : ℝ) * (T / (M : ℝ)))))
        lam v r hr) ν T M f u_r) :
    let Δt := T / (M : ℝ)
    let u_h_n : ℕ → TauCeti.W1p0 volume Omega 2 := fun m ↦ u_h ((m : ℝ) * Δt)
    let y := diffQuotSnapshots opt T τ M u_h_n
    let P := podProj (sobolevValueLM Omega) (sobolevGradLM Omega) .L2 y lam v r hr
    let S := podStiffnessMatrix (sobolevGradLM Omega) (podBasis y lam v d hd)
    ∀ j ∈ Finset.Icc 1 M,
      l2Norm (sobolevValueLM Omega) (u_r j - u ((j : ℝ) * Δt)) ^ 2 ≤
        60 * Real.exp 4 *
            (l2Norm (sobolevValueLM Omega) (u_r 0 - P (u_h_n 0)) ^ 2 +
              Δt ^ 4 * M₂ ^ 2 +
              T * Δt ^ 4 * ∫ s in (0 : ℝ)..T, l2Norm (sobolevValueLM Omega) (u_h_ttt s) ^ 2) +
          3 * (1 + 14 * T * ν * Real.exp 4 * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) S‖) *
            (2 + 4 * tildeC opt * (T ^ 2 / τ ^ 2)) *
            (∑ k ∈ Finset.univ.filter (fun k : Fin (M + 1) ↦ r ≤ k.val), lam k) +
          3 * C_u ^ 2 * h ^ (2 * (l + 1)) :=
  l2_pod_bdf2_error_bound (sobolevValueLM Omega) (sobolevGradLM Omega)
    (sobolevValueLM_injective Omega) opt hν hT hτ hh hM hΔt_le hr hd hfom hgal
    hu_tt hu_ttt hu_ttt_cont hM₂ heig hpos htail hr_le_d hsub
    (isPoincareConst_sobolev_of_subset_ball hOmega) hrom

/-- Concrete instantiation of **Theorem 2 (Sharp Proved Form)** on
the Sobolev space $H_0^1(\Omega) = W^{1,2}_0(\Omega)$ (`TauCeti.W1p0 volume Omega 2`) for any
open domain $\Omega \subseteq B(c, R) \subset \mathbb{R}^{n+1}$ with Poincaré constant
$C_p = 2 R$. -/
theorem h10_pod_bdf2_error_bound_sobolev
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {c : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    (hOmega : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Metric.ball c R)
    (opt : InitialSnapshotOption)
    {X_h : Submodule ℝ (TauCeti.W1p0 volume Omega 2)} {ν T τ C_u h M₂ : ℝ} {M r l : ℕ}
    (hν : 0 ≤ ν) (hT : 0 < T) (hτ : 0 < τ) (hh : 0 ≤ h)
    (hM : 0 < M) (hΔt_le : T / (M : ℝ) ≤ T / 4) (hr : r ≤ M + 1)
    {u u_h u_h_t u_h_tt u_h_ttt f : ℝ → TauCeti.W1p0 volume Omega 2}
    (hfom : IsGalerkinFOM (sobolevValueLM Omega) (sobolevGradLM Omega) X_h ν T u_h u_h_t f)
    (hgal : HasGalerkinErrorBound (sobolevValueLM Omega) (sobolevGradLM Omega) T u u_h C_u h l)
    (hu_tt : ∀ t ∈ Set.Icc 0 T,
      HasDerivAt (fun s ↦ sobolevValueLM Omega (u_h s)) (sobolevValueLM Omega (u_h_t t)) t ∧
        HasDerivAt (fun s ↦ sobolevValueLM Omega (u_h_t s)) (sobolevValueLM Omega (u_h_tt t)) t)
    (hu_ttt : ∀ t ∈ Set.Icc 0 T,
      HasDerivAt (fun s ↦ sobolevValueLM Omega (u_h_tt s)) (sobolevValueLM Omega (u_h_ttt t)) t)
    (hu_ttt_cont : ContinuousOn (fun t ↦ sobolevValueLM Omega (u_h_ttt t)) (Set.Icc 0 T))
    (hM₂ : ∀ t ∈ Set.Icc 0 (T / (M : ℝ)), l2Norm (sobolevValueLM Omega) (u_h_tt t) ≤ M₂)
    {lam : Fin (M + 1) → ℝ} {v : Fin (M + 1) → Fin (M + 1) → ℝ}
    (heig : IsPodEigenSystem (sobolevValueLM Omega) (sobolevGradLM Omega) .H10
      (diffQuotSnapshots opt T τ M (fun m ↦ u_h ((m : ℝ) * (T / (M : ℝ))))) lam v)
    (hr_le_d : ∀ i : Fin r, 0 < lam (Fin.castLE hr i))
    (hsub : podSubspace (diffQuotSnapshots opt T τ M (fun m ↦ u_h ((m : ℝ) * (T / (M : ℝ)))))
      lam v r hr ≤ X_h)
    {u_r : ℕ → TauCeti.W1p0 volume Omega 2}
    (hrom : IsPodRomBdf2 (sobolevValueLM Omega) (sobolevGradLM Omega)
      (podSubspace (diffQuotSnapshots opt T τ M (fun m ↦ u_h ((m : ℝ) * (T / (M : ℝ)))))
        lam v r hr) ν T M f u_r) :
    let Δt := T / (M : ℝ)
    let u_h_n : ℕ → TauCeti.W1p0 volume Omega 2 := fun m ↦ u_h ((m : ℝ) * Δt)
    let y := diffQuotSnapshots opt T τ M u_h_n
    let P := podProj (sobolevValueLM Omega) (sobolevGradLM Omega) .H10 y lam v r hr
    ∀ j ∈ Finset.Icc 1 M,
      l2Norm (sobolevValueLM Omega) (u_r j - u ((j : ℝ) * Δt)) ^ 2 ≤
        60 * Real.exp 4 *
            (l2Norm (sobolevValueLM Omega) (u_r 0 - P (u_h_n 0)) ^ 2 +
              Δt ^ 4 * M₂ ^ 2 +
              2 * T * Δt ^ 4 * ∫ s in (0 : ℝ)..T, l2Norm (sobolevValueLM Omega) (u_h_ttt s) ^ 2) +
          ((120 * Real.exp 4 + 336 * Real.exp 4 * (Δt / T) + 12 * tildeC opt) *
              (T / τ) ^ 2 + 6) * (2 * R) ^ 2 *
            (∑ k ∈ Finset.univ.filter (fun k : Fin (M + 1) ↦ r ≤ k.val), lam k) +
          3 * C_u ^ 2 * h ^ (2 * (l + 1)) :=
  h10_pod_bdf2_error_bound_sharp (sobolevValueLM Omega) (sobolevGradLM Omega) opt
    hν hT hτ hh hM hΔt_le hr hfom hgal hu_tt hu_ttt hu_ttt_cont hM₂ heig hr_le_d hsub
    (isPoincareConst_sobolev_of_subset_ball hOmega) hrom

end SobolevSpecialization

end Papers.arxiv_2306_03550
