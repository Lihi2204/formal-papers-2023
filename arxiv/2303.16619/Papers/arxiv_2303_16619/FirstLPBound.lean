module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nati Linial, Elyassaf Loyfer, "An
   Elementary Proof of the First LP Bound on the Rate of Binary Codes", arXiv:2303.16619 (v1),
   https://arxiv.org/abs/2303.16619. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_16619.WalkAsymptotics

/-!
# Proposition 1, the MRRW First LP Bound on Binary Code Rate, and Related Work

This module completes the formalization of Section 4 (*The Proof*, Proposition 1 and the proof of
Equation (1)) and Section 5 (*Related Work*) of Linial and Loyfer, *"An Elementary Proof of the
First LP Bound on the Rate of Binary Codes"* (`arXiv:2303.16619v1`):

1. **Proposition 1 (`\label{prop:feasible_solution}`, lines 282–287 and 391–411)**:
   - `ourDualSolution`: the candidate dual function $g(x) := \phi_m(x) \cdot \Gamma_r(x)^2$.
   - `isDelsarteDualFeasible_ourDualSolution_of_walkCount`: finite-parameter Delsarte dual
     feasibility of $g = \phi_m \cdot \Gamma_r^2$ whenever $m$ is odd, $1 \le r \le n$, and both
     walk counts $P_{r, m, -1}$ and $P_{r-1, m, 1}$ are at least $(n - 2d)^m + 1$.
   - `maxBinaryCodeSize_le_ourPhi_zero_mul_card_support` and
     `maxBinaryCodeSize_le_two_mul_pow_mul_choose`: the non-asymptotic upper bound
     $A(n, d) \le \phi_m(0) |\mathrm{supp}(\widehat{\Gamma}_r)| \le 2 n^m \binom{n}{r}$ (line 410).
   - `four_mul_sub_sq_eq`, `prop_feasible_solution_and_bound`, `prop_feasible_solution`, and
     `prop_feasible_solution_of_tendsto`: uniform asymptotic Delsarte dual feasibility of
     $g_n = \phi_{m_n} \cdot \Gamma_r^2$ under Equation (11) (`\label{eq:condition_on_r}`,
     $|r - n/2| \le \sqrt{d(n - d)} - o(n)$) and $\omega(1) \le m_n \le o(n)$ odd, together with
     its convergent-ratio corollary for all $\rho \in (0, 1)$.
2. **Main Theorem — The First LP Bound (`\label{eq:first_lp_bound}`, lines 102–105 and 410–420)**:
   - `slowOddSeq`: explicit slowly growing odd degree sequence
     $m_n = 2 \lfloor \log_2 n \rfloor + 1 = o(n / \log n)$ (line 412).
   - `asymptoticRate_le_firstLPBound`: for all $\delta \in [0, 1/2]$,
     $$\mathcal{R}(\delta) \le H\left(\frac{1}{2} - \sqrt{\delta(1 - \delta)}\right).$$
   - `asymptoticRate_one_half` and `asymptoticRate_eq_zero_of_ge_one_half`: $\mathcal{R}(1/2) = 0$
     and $\mathcal{R}(\delta) = 0$ for all $\delta \ge 1/2$ (Section 1, line 88).
3. **Section 5 (*Related Work*, lines 422–460) and Non-Vacuity Witnesses**:
   - `mrrwPhi`, `mrrwPhi_nonpos_of_le`, `mrrwPhi_zero_pos`, and `mrrwGamma`.
   - `nonvacuity_witness_firstLPBound`: concrete intended-domain witness verifying the hypotheses
     and conclusions of the paper's theorems (including Propositions 1 and 2) on non-degenerate
     binary codes.
-/

@[expose] public section

namespace Papers.arxiv_2303_16619

open Finset Filter
open scoped BigOperators Topology

/-! ### 1. Proposition 1 — Feasibility of $g$ -/

/-- The Linial–Loyfer candidate dual solution $g(x) := \phi_m(x) \cdot \Gamma_r(x)^2$
(Section 4, Proposition 1, line 283). -/
noncomputable def ourDualSolution (n d m r : ℕ) (x : BinaryCube n) : ℝ :=
  ourPhi n d m x * ourGamma n r x ^ 2

theorem ourDualSolution_def (n d m r : ℕ) (x : BinaryCube n) :
    ourDualSolution n d m r x = ourPhi n d m x * ourGamma n r x ^ 2 := rfl

private lemma ourPhi_ourGamma_conv_of_walkCount {n d m r : ℕ} (hr1 : 1 ≤ r)
    (hP1 : ((n : ℝ) - 2 * (d : ℝ)) ^ m + 1 ≤ levelWalkCount n (r : ℤ) m (-1))
    (hP2 : ((n : ℝ) - 2 * (d : ℝ)) ^ m + 1 ≤ levelWalkCount n ((r - 1 : ℕ) : ℤ) m 1) :
    ∀ x : BinaryCube n,
      fourierTransform (ourGamma n r) x ≤
        fourierConv (fourierTransform (ourPhi n d m)) (fourierTransform (ourGamma n r)) x := by
  intro x
  rw [fourierTransform_ourGamma]
  refine (main_goal_iff n d m r).mpr (fun y ↦ ?_) x
  calc (((n : ℝ) - 2 * (d : ℝ)) ^ m + 1) * ourGammaHat n r y
      = (((n : ℝ) - 2 * (d : ℝ)) ^ m + 1) * levelIndicator n r y +
          (((n : ℝ) - 2 * (d : ℝ)) ^ m + 1) * levelIndicator n (r - 1) y := by
        rw [ourGammaHat_def, mul_add]
    _ ≤ levelWalkCount n (r : ℤ) m (-1) * levelIndicator n r y +
          levelWalkCount n ((r - 1 : ℕ) : ℤ) m 1 * levelIndicator n (r - 1) y :=
        add_le_add (mul_le_mul_of_nonneg_right hP1 (levelIndicator_nonneg n r y))
          (mul_le_mul_of_nonneg_right hP2 (levelIndicator_nonneg n (r - 1) y))
    _ ≤ (cubeAdjOp n)^[m] (ourGammaHat n r) y := bound_by_num_walks hr1 y

/-- **Finite-Parameter Feasibility of $g = \phi_m \cdot \Gamma_r^2$ (Proof of Proposition 1,
lines 290–344 and 391–408)**:
For odd $m$, $1 \le r \le n$, whenever both walk counts $P_{r, m, -1}$ and $P_{r-1, m, 1}$ are at
least $(n - 2d)^m + 1$, the function $g = \phi_m \cdot \Gamma_r^2$ is Delsarte dual feasible. -/
theorem isDelsarteDualFeasible_ourDualSolution_of_walkCount {n d m r : ℕ}
    (hm : Odd m) (hr1 : 1 ≤ r) (hrn : r ≤ n)
    (hP1 : ((n : ℝ) - 2 * (d : ℝ)) ^ m + 1 ≤ levelWalkCount n (r : ℤ) m (-1))
    (hP2 : ((n : ℝ) - 2 * (d : ℝ)) ^ m + 1 ≤ levelWalkCount n ((r - 1 : ℕ) : ℤ) m 1) :
    IsDelsarteDualFeasible n d (ourDualSolution n d m r) :=
  (isDelsarteDualFeasible_mul_sq (fun _ hx ↦ ourPhi_nonpos_of_le hm hx) (ourGamma_ne_zero hrn)
    (fun x ↦ by rw [fourierTransform_ourGamma]; exact ourGammaHat_nonneg n r x)
    (ourPhi_ourGamma_conv_of_walkCount hr1 hP1 hP2)).2

/-- **Section 4, line 410 (First Inequality:
$A(n, d) \le \phi_m(0) |\mathrm{supp}(\widehat{\Gamma}_r)|$)**:
When $m$ is odd, $1 \le d$, $1 \le r \le n$, and both walk counts $P_{r, m, -1}$ and $P_{r-1, m, 1}$
are at least $(n - 2d)^m + 1$,
$A(n, d) \le \phi_m(0) |\mathrm{supp}(\widehat{\Gamma}_r)|$. -/
theorem maxBinaryCodeSize_le_ourPhi_zero_mul_card_support {n d m r : ℕ}
    (hd : 1 ≤ d) (hm : Odd m) (hr1 : 1 ≤ r) (hrn : r ≤ n)
    (hP1 : ((n : ℝ) - 2 * (d : ℝ)) ^ m + 1 ≤ levelWalkCount n (r : ℤ) m (-1))
    (hP2 : ((n : ℝ) - 2 * (d : ℝ)) ^ m + 1 ≤ levelWalkCount n ((r - 1 : ℕ) : ℤ) m 1) :
    (maxBinaryCodeSize n d : ℝ) ≤
      ourPhi n d m 0 * ((supportFinset (ourGammaHat n r)).card : ℝ) := by
  have hbound := maxBinaryCodeSize_le_mul_card_support (ourPhi_zero_pos hm hd)
    (fun _ hx ↦ ourPhi_nonpos_of_le hm hx) (ourGamma_ne_zero hrn)
    (fun x ↦ by rw [fourierTransform_ourGamma]; exact ourGammaHat_nonneg n r x)
    (ourPhi_ourGamma_conv_of_walkCount hr1 hP1 hP2)
  rwa [fourierTransform_ourGamma] at hbound

/-- **Section 4, line 410 (Second Inequality: $A(n, d) \le 2 n^m \binom{n}{r}$)**:
When $m$ is odd, $1 \le d$ with $2d \le n$, $1 \le r \le n$ with $2r \le n + 1$, and both walk
counts $P_{r, m, -1}$ and $P_{r-1, m, 1}$ are at least $(n - 2d)^m + 1$, the maximum binary code
size satisfies $A(n, d) \le 2 n^m \binom{n}{r}$. -/
theorem maxBinaryCodeSize_le_two_mul_pow_mul_choose {n d m r : ℕ}
    (hd : 1 ≤ d) (hd2 : 2 * d ≤ n) (hm : Odd m)
    (hr1 : 1 ≤ r) (hr2 : 2 * r ≤ n + 1) (hrn : r ≤ n)
    (hP1 : ((n : ℝ) - 2 * (d : ℝ)) ^ m + 1 ≤ levelWalkCount n (r : ℤ) m (-1))
    (hP2 : ((n : ℝ) - 2 * (d : ℝ)) ^ m + 1 ≤ levelWalkCount n ((r - 1 : ℕ) : ℤ) m 1) :
    (maxBinaryCodeSize n d : ℝ) ≤ 2 * (n : ℝ) ^ m * (n.choose r : ℝ) := by
  have hbound := maxBinaryCodeSize_le_ourPhi_zero_mul_card_support hd hm hr1 hrn hP1 hP2
  have hphi : ourPhi n d m 0 ≤ (n : ℝ) ^ m := ourPhi_zero_le_pow hd2
  have hsupp : ((supportFinset (ourGammaHat n r)).card : ℝ) ≤ 2 * (n.choose r : ℝ) := by
    exact_mod_cast card_supportFinset_ourGammaHat_le hr1 hr2
  calc (maxBinaryCodeSize n d : ℝ)
      ≤ ourPhi n d m 0 * ((supportFinset (ourGammaHat n r)).card : ℝ) := hbound
    _ ≤ (n : ℝ) ^ m * (2 * (n.choose r : ℝ)) :=
        mul_le_mul hphi hsupp (Nat.cast_nonneg _) (by positivity)
    _ = 2 * (n : ℝ) ^ m * (n.choose r : ℝ) := by ring

/-- Algebraic identity equating the square difference $(2 \sqrt{r(n - r)})^2 - (n - 2d)^2$ with
$4 d (n - d) - 4 (r - n/2)^2$ (Section 4, lines 398–404). -/
theorem four_mul_sub_sq_eq (n d r : ℝ) :
    4 * r * (n - r) - (n - 2 * d) ^ 2 = 4 * d * (n - d) - 4 * (r - n / 2) ^ 2 := by
  ring

private lemma pow_add_one_le_add_one_pow {x : ℝ} (hx : 0 ≤ x) {m : ℕ} (hm : 1 ≤ m) :
    x ^ m + 1 ≤ (x + 1) ^ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction k with
  | zero => simp
  | succ k ih =>
    calc x ^ (1 + (k + 1)) + 1
        = x ^ (1 + k) * x + 1 := by rw [← add_assoc, pow_succ]
      _ ≤ (x ^ (1 + k) + 1) * (x + 1) := by nlinarith [pow_nonneg hx (1 + k)]
      _ ≤ (x + 1) ^ (1 + k) * (x + 1) := mul_le_mul_of_nonneg_right ih (by linarith)
      _ = (x + 1) ^ (1 + (k + 1)) := by rw [← add_assoc, pow_succ]

private lemma pow_le_of_le_rpow_inv {a P : ℝ} {m : ℕ} (ha : 0 ≤ a) (hP : 0 ≤ P) (hm : 1 ≤ m)
    (h : a ≤ P ^ (1 / (m : ℝ))) : a ^ m ≤ P := by
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  calc a ^ m ≤ (P ^ (1 / (m : ℝ))) ^ m := pow_le_pow_left₀ ha h m
    _ = P ^ ((1 / (m : ℝ)) * (m : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hP]
    _ = P := by rw [one_div_mul_cancel hm0, Real.rpow_one]

/-- **Proposition 1 with Explicit Code-Size Bounds (`\label{prop:feasible_solution}`,
Equation (11) `\label{eq:condition_on_r}`, lines 282–287 and 391–411)**:
For every sequence $\omega(1) \le m_n \le o(n)$ that is eventually odd, there exists an explicit
error sequence $\mathrm{err}_n = o(n)$ (depending only on $m$, independent of $d$ and $r$) such
that eventually for all $n$ and all $d, r \in \mathbb{N}$ satisfying
$$|r - n/2| \le \sqrt{d(n - d)} - \mathrm{err}_n,$$
1. $g_n = \phi_{m_n} \cdot \Gamma_r^2$ is Delsarte dual feasible for $(n, d)$;
2. $A(n, d) \le \phi_{m_n}(0) |\mathrm{supp}(\widehat{\Gamma}_r)|$; and
3. if additionally $2d \le n$ and $2r \le n + 1$, then $A(n, d) \le 2 n^{m_n} \binom{n}{r}$. -/
theorem prop_feasible_solution_and_bound {m : ℕ → ℕ}
    (hm_top : Tendsto m atTop atTop)
    (hm_zero : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (nhds 0))
    (hm_odd : ∀ᶠ n : ℕ in atTop, Odd (m n)) :
    ∃ err : ℕ → ℝ,
      Tendsto (fun n : ℕ ↦ err n / (n : ℝ)) atTop (nhds 0) ∧
      ∀ᶠ n : ℕ in atTop, ∀ d r : ℕ,
        |(r : ℝ) - (n : ℝ) / 2| ≤ Real.sqrt ((d : ℝ) * ((n : ℝ) - (d : ℝ))) - err n →
          IsDelsarteDualFeasible n d (ourDualSolution n d (m n) r) ∧
          (maxBinaryCodeSize n d : ℝ) ≤
            ourPhi n d (m n) 0 * ((supportFinset (ourGammaHat n r)).card : ℝ) ∧
          (2 * d ≤ n → 2 * r ≤ n + 1 →
            (maxBinaryCodeSize n d : ℝ) ≤ 2 * (n : ℝ) ^ (m n) * (n.choose r : ℝ)) := by
  let α₁ : ℕ → ℝ := fun n ↦
    (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun k : ℕ ↦
      |((levelWalkCount n (k : ℤ) (m n) (-1)) ^ (1 / (m n : ℝ)) -
        2 * Real.sqrt ((k : ℝ) * ((n : ℝ) - (k : ℝ)))) / (n : ℝ)|
  let α₂ : ℕ → ℝ := fun n ↦
    (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun k : ℕ ↦
      |((levelWalkCount n (k : ℤ) (m n) 1) ^ (1 / (m n : ℝ)) -
        2 * Real.sqrt ((k : ℝ) * ((n : ℝ) - (k : ℝ)))) / (n : ℝ)|
  have hj1_zero : Tendsto (fun n : ℕ ↦ ((-1 : ℤ) : ℝ) / (m n : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hm_top)
  have hj2_zero : Tendsto (fun n : ℕ ↦ ((1 : ℤ) : ℝ) / (m n : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hm_top)
  have hpar1 : ∀ᶠ n : ℕ in atTop, Even ((m n : ℤ) - (-1 : ℤ)) := by
    filter_upwards [hm_odd] with n ⟨a, ha⟩
    refine ⟨(a : ℤ) + 1, ?_⟩
    push_cast [ha]
    ring
  have hpar2 : ∀ᶠ n : ℕ in atTop, Even ((m n : ℤ) - (1 : ℤ)) := by
    filter_upwards [hm_odd] with n ⟨a, ha⟩
    refine ⟨(a : ℤ), ?_⟩
    push_cast [ha]
    ring
  have hα₁_lim : Tendsto α₁ atTop (nhds 0) :=
    tendsto_sup_levelWalkCount_error hm_top hm_zero hj1_zero hpar1
  have hα₂_lim : Tendsto α₂ atTop (nhds 0) :=
    tendsto_sup_levelWalkCount_error hm_top hm_zero hj2_zero hpar2
  let α : ℕ → ℝ := fun n ↦ max (α₁ n) (α₂ n)
  have hα_lim : Tendsto α atTop (nhds 0) := by
    simpa [α] using hα₁_lim.max hα₂_lim
  have hα_nn : ∀ n : ℕ, 0 ≤ α n := fun n ↦
    le_trans
      (le_trans (abs_nonneg _)
        (Finset.le_sup' (f := fun k : ℕ ↦
          |((levelWalkCount n (k : ℤ) (m n) (-1)) ^ (1 / (m n : ℝ)) -
            2 * Real.sqrt ((k : ℝ) * ((n : ℝ) - (k : ℝ)))) / (n : ℝ)|)
          (Finset.mem_range.mpr (Nat.zero_lt_succ n))))
      (le_max_left (α₁ n) (α₂ n))
  let γ : ℕ → ℝ := fun n ↦ Real.sqrt ((α n + 1 / (n : ℝ)) / 2)
  have hγ_lim : Tendsto γ atTop (nhds 0) := by
    have hinner : Tendsto (fun n : ℕ ↦ (α n + 1 / (n : ℝ)) / 2) atTop (nhds 0) := by
      simpa using (hα_lim.add tendsto_one_div_atTop_nhds_zero_nat).div_const 2
    have h := (Real.continuous_sqrt.tendsto 0).comp hinner
    rwa [Real.sqrt_zero] at h
  let err : ℕ → ℝ := fun n ↦ γ n * (n : ℝ) + 1
  refine ⟨err, ?_, ?_⟩
  · have hlim : Tendsto (fun n : ℕ ↦ γ n + 1 / (n : ℝ)) atTop (nhds 0) := by
      simpa using hγ_lim.add tendsto_one_div_atTop_nhds_zero_nat
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    dsimp only [err]
    field_simp [hn_ne]
  · have hev_m1 : ∀ᶠ n : ℕ in atTop, 1 ≤ m n := hm_top.eventually (eventually_ge_atTop 1)
    filter_upwards [eventually_ge_atTop 1, hm_odd, hev_m1] with n hn1 hmodd hm1 d r hcond
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hγ_nn : 0 ≤ γ n := Real.sqrt_nonneg _
    have herr_ge1 : 1 ≤ err n := by dsimp only [err]; nlinarith
    let D : ℝ := Real.sqrt ((d : ℝ) * ((n : ℝ) - (d : ℝ)))
    have hD_ge1 : 1 ≤ D := by
      have : 0 ≤ |(r : ℝ) - (n : ℝ) / 2| := abs_nonneg _
      linarith
    have hD_pos : 0 < D := by linarith
    have hdn_prod_pos : 0 < (d : ℝ) * ((n : ℝ) - (d : ℝ)) := by
      by_contra hle
      push Not at hle
      have hzero : D = 0 := Real.sqrt_eq_zero_of_nonpos hle
      linarith
    have hd1 : 1 ≤ d := by
      by_contra hd0
      have hd_eq : d = 0 := by omega
      simp [hd_eq] at hdn_prod_pos
    have hd_lt_n : d < n := by
      by_contra hge
      have hsub : (n : ℝ) - (d : ℝ) ≤ 0 := by
        have : (n : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : n ≤ d)
        linarith
      have hmul : (d : ℝ) * ((n : ℝ) - (d : ℝ)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg d) hsub
      linarith
    have hD_le_half : D ≤ (n : ℝ) / 2 := by
      have hsq : (d : ℝ) * ((n : ℝ) - (d : ℝ)) ≤ ((n : ℝ) / 2) ^ 2 := by
        have : 0 ≤ ((d : ℝ) - (n : ℝ) / 2) ^ 2 := sq_nonneg _
        linarith
      have h := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (by positivity)] at h
    have hr_abs_le : |(r : ℝ) - (n : ℝ) / 2| ≤ (n : ℝ) / 2 - 1 := by linarith
    have hr_bounds_real := abs_le.mp hr_abs_le
    have hr1 : 1 ≤ r := by
      have : (1 : ℝ) ≤ (r : ℝ) := by linarith
      exact_mod_cast this
    have hr_lt_n : r < n := by
      have : (r : ℝ) ≤ (n : ℝ) - 1 := by linarith
      have : (r : ℝ) < (n : ℝ) := by linarith
      exact_mod_cast this
    have hrn : r ≤ n := hr_lt_n.le
    have hwalk_bound : ∀ (k : ℕ) (j : ℤ), k ≤ n → (j = -1 ∨ j = 1) →
        |(k : ℝ) - (n : ℝ) / 2| ≤ D - γ n * (n : ℝ) →
        ((n : ℝ) - 2 * (d : ℝ)) ^ (m n) + 1 ≤ levelWalkCount n (k : ℤ) (m n) j := by
      intro k j hk_le hj hk_cond
      have hP_nn : 0 ≤ levelWalkCount n (k : ℤ) (m n) j := by
        rw [levelWalkCount_def]
        exact levelWalkRec_nonneg (m n) (Int.natCast_nonneg k) (by exact_mod_cast hk_le) _
      by_cases hd2 : 2 * d ≤ n
      · have hx_nn : 0 ≤ (n : ℝ) - 2 * (d : ℝ) := by
          have : (2 * d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hd2
          linarith
        have hk_nn : 0 ≤ (k : ℝ) * ((n : ℝ) - (k : ℝ)) := by
          have : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk_le
          exact mul_nonneg (Nat.cast_nonneg k) (by linarith)
        let S : ℝ := 2 * Real.sqrt ((k : ℝ) * ((n : ℝ) - (k : ℝ)))
        have hS_nn : 0 ≤ S := by positivity
        have hS_sq : S ^ 2 = 4 * (k : ℝ) * ((n : ℝ) - (k : ℝ)) := by
          dsimp only [S]
          rw [mul_pow, Real.sq_sqrt hk_nn]
          ring
        have hD_sq : D ^ 2 = (d : ℝ) * ((n : ℝ) - (d : ℝ)) := Real.sq_sqrt hdn_prod_pos.le
        have hD_ge_γn : γ n * (n : ℝ) ≤ D := by
          have : 0 ≤ |(k : ℝ) - (n : ℝ) / 2| := abs_nonneg _
          linarith
        have hsq_k : ((k : ℝ) - (n : ℝ) / 2) ^ 2 ≤ (D - γ n * (n : ℝ)) ^ 2 := by
          have h := mul_self_le_mul_self (abs_nonneg _) hk_cond
          rwa [← sq, sq_abs, ← sq] at h
        have hdiff_sq :
            4 * (γ n * (n : ℝ)) ^ 2 ≤ S ^ 2 - ((n : ℝ) - 2 * (d : ℝ)) ^ 2 := by
          rw [hS_sq, four_mul_sub_sq_eq (n : ℝ) (d : ℝ) (k : ℝ), mul_assoc 4, ← hD_sq]
          nlinarith [mul_nonneg hγ_nn hn_pos.le]
        have hS_le_n : S ≤ (n : ℝ) := by
          have hsq : 4 * ((k : ℝ) * ((n : ℝ) - (k : ℝ))) ≤ (n : ℝ) ^ 2 := by
            have : 0 ≤ ((n : ℝ) - 2 * (k : ℝ)) ^ 2 := sq_nonneg _
            linarith
          have hle := Real.sqrt_le_sqrt hsq
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num), Real.sqrt_sq hn_pos.le] at hle
          exact hle
        have hSx_le : S + ((n : ℝ) - 2 * (d : ℝ)) ≤ 2 * (n : ℝ) := by linarith
        have hγ_sq : (γ n) ^ 2 = (α n + 1 / (n : ℝ)) / 2 :=
          Real.sq_sqrt (by have := hα_nn n; positivity)
        have hγ_sq_pos : 0 < 4 * (γ n * (n : ℝ)) ^ 2 := by
          have hαn := hα_nn n
          have h1 : 4 * (γ n * (n : ℝ)) ^ 2 = 2 * (α n + 1 / (n : ℝ)) * (n : ℝ) ^ 2 := by
            rw [mul_pow, hγ_sq]; ring
          rw [h1]
          positivity
        have hSx_pos : 0 < S + ((n : ℝ) - 2 * (d : ℝ)) := by
          by_contra hle
          push Not at hle
          have hzero : S + ((n : ℝ) - 2 * (d : ℝ)) = 0 := le_antisymm hle (by linarith)
          have : S ^ 2 - ((n : ℝ) - 2 * (d : ℝ)) ^ 2 =
              (S - ((n : ℝ) - 2 * (d : ℝ))) * (S + ((n : ℝ) - 2 * (d : ℝ))) := by ring
          rw [hzero, mul_zero] at this
          linarith
        have hgap : α n * (n : ℝ) + 1 ≤ S - ((n : ℝ) - 2 * (d : ℝ)) := by
          have hfac :
              4 * (γ n * (n : ℝ)) ^ 2 ≤
                (S - ((n : ℝ) - 2 * (d : ℝ))) * (S + ((n : ℝ) - 2 * (d : ℝ))) := by
            linarith
          have hS_ge_x : 0 ≤ S - ((n : ℝ) - 2 * (d : ℝ)) := by nlinarith
          have hmul_le :
              4 * (γ n * (n : ℝ)) ^ 2 ≤ (S - ((n : ℝ) - 2 * (d : ℝ))) * (2 * (n : ℝ)) :=
            hfac.trans (mul_le_mul_of_nonneg_left hSx_le hS_ge_x)
          have hident : 4 * (γ n * (n : ℝ)) ^ 2 = (α n * (n : ℝ) + 1) * (2 * (n : ℝ)) := by
            rw [mul_pow, hγ_sq]
            field_simp [hn_pos.ne']
            ring
          nlinarith
        have hk_mem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le)
        have herr_k :
            |((levelWalkCount n (k : ℤ) (m n) j) ^ (1 / (m n : ℝ)) - S) / (n : ℝ)| ≤ α n := by
          rcases hj with rfl | rfl
          · exact le_trans
              (Finset.le_sup' (f := fun t : ℕ ↦
                |((levelWalkCount n (t : ℤ) (m n) (-1)) ^ (1 / (m n : ℝ)) -
                  2 * Real.sqrt ((t : ℝ) * ((n : ℝ) - (t : ℝ)))) / (n : ℝ)|) hk_mem)
              (le_max_left (α₁ n) (α₂ n))
          · exact le_trans
              (Finset.le_sup' (f := fun t : ℕ ↦
                |((levelWalkCount n (t : ℤ) (m n) 1) ^ (1 / (m n : ℝ)) -
                  2 * Real.sqrt ((t : ℝ) * ((n : ℝ) - (t : ℝ)))) / (n : ℝ)|) hk_mem)
              (le_max_right (α₁ n) (α₂ n))
        have hlo_k :
            -(α n) ≤ ((levelWalkCount n (k : ℤ) (m n) j) ^ (1 / (m n : ℝ)) - S) / (n : ℝ) :=
          (abs_le.mp herr_k).1
        have hmul_lo :
            -(α n * (n : ℝ)) ≤ (levelWalkCount n (k : ℤ) (m n) j) ^ (1 / (m n : ℝ)) - S := by
          have h := (le_div_iff₀ hn_pos).mp hlo_k
          linarith
        have hle_rpow :
            (n : ℝ) - 2 * (d : ℝ) + 1 ≤ (levelWalkCount n (k : ℤ) (m n) j) ^ (1 / (m n : ℝ)) := by
          linarith
        exact (pow_add_one_le_add_one_pow hx_nn hm1).trans
          (pow_le_of_le_rpow_inv (by linarith) hP_nn hm1 hle_rpow)
      · have hx_le : (n : ℝ) - 2 * (d : ℝ) ≤ -1 := by
          have : (n : ℝ) + 1 ≤ 2 * (d : ℝ) := by
            exact_mod_cast (by omega : n + 1 ≤ 2 * d)
          linarith
        obtain ⟨t, ht⟩ := hmodd
        have hsq_ge1 : 1 ≤ ((n : ℝ) - 2 * (d : ℝ)) ^ 2 := by nlinarith
        have hpow_ge1 : 1 ≤ (((n : ℝ) - 2 * (d : ℝ)) ^ 2) ^ t := one_le_pow₀ hsq_ge1
        have hpow_le : ((n : ℝ) - 2 * (d : ℝ)) ^ (m n) ≤ -1 := by
          rw [ht, pow_succ, pow_mul]
          nlinarith
        linarith
    have hP1 :
        ((n : ℝ) - 2 * (d : ℝ)) ^ (m n) + 1 ≤ levelWalkCount n (r : ℤ) (m n) (-1) :=
      hwalk_bound r (-1) hrn (Or.inl rfl) (by dsimp only [err] at hcond; linarith)
    have hP2 :
        ((n : ℝ) - 2 * (d : ℝ)) ^ (m n) + 1 ≤ levelWalkCount n ((r - 1 : ℕ) : ℤ) (m n) 1 := by
      refine hwalk_bound (r - 1) 1 (by omega) (Or.inr rfl) ?_
      rw [Nat.cast_sub hr1, Nat.cast_one]
      have htri : |((r : ℝ) - 1) - (n : ℝ) / 2| ≤ |(r : ℝ) - (n : ℝ) / 2| + 1 := by
        have hsub : ((r : ℝ) - 1) - (n : ℝ) / 2 = ((r : ℝ) - (n : ℝ) / 2) + (-1) := by ring
        rw [hsub]
        simpa using abs_add_le ((r : ℝ) - (n : ℝ) / 2) (-1)
      dsimp only [err] at hcond
      linarith
    exact ⟨isDelsarteDualFeasible_ourDualSolution_of_walkCount hmodd hr1 hrn hP1 hP2,
      maxBinaryCodeSize_le_ourPhi_zero_mul_card_support hd1 hmodd hr1 hrn hP1 hP2,
      fun hd2 hr2 ↦ maxBinaryCodeSize_le_two_mul_pow_mul_choose hd1 hd2 hmodd hr1 hr2 hrn hP1 hP2⟩

/-- **Proposition 1 (`\label{prop:feasible_solution}`, Equation (11) `\label{eq:condition_on_r}`,
lines 282–287 and 391–408)**:
For every sequence $\omega(1) \le m_n \le o(n)$ that is eventually odd, there exists an error
sequence $\mathrm{err}_n = o(n)$ such that eventually for all $n$ and all $d, r \in \mathbb{N}$
satisfying Equation (11),
$$|r - n/2| \le \sqrt{d(n - d)} - \mathrm{err}_n,$$
the candidate function $g_n = \phi_{m_n} \cdot \Gamma_r^2$ (`ourDualSolution n d (m n) r`) is a
Delsarte dual feasible solution for $(n, d)$. -/
theorem prop_feasible_solution {m : ℕ → ℕ}
    (hm_top : Tendsto m atTop atTop)
    (hm_zero : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (nhds 0))
    (hm_odd : ∀ᶠ n : ℕ in atTop, Odd (m n)) :
    ∃ err : ℕ → ℝ,
      Tendsto (fun n : ℕ ↦ err n / (n : ℝ)) atTop (nhds 0) ∧
      ∀ᶠ n : ℕ in atTop, ∀ d r : ℕ,
        |(r : ℝ) - (n : ℝ) / 2| ≤ Real.sqrt ((d : ℝ) * ((n : ℝ) - (d : ℝ))) - err n →
          IsDelsarteDualFeasible n d (ourDualSolution n d (m n) r) := by
  obtain ⟨err, herr_lim, hev⟩ := prop_feasible_solution_and_bound hm_top hm_zero hm_odd
  exact ⟨err, herr_lim, hev.mono fun _ hn d r hcond ↦ (hn d r hcond).1⟩

private lemma eventually_condition_on_r {δ ρ : ℝ}
    (hcond : |ρ - 1 / 2| < Real.sqrt (δ * (1 - δ)))
    {d r : ℕ → ℕ} {err : ℕ → ℝ}
    (hd_lim : Tendsto (fun n : ℕ ↦ (d n : ℝ) / (n : ℝ)) atTop (nhds δ))
    (hr_lim : Tendsto (fun n : ℕ ↦ (r n : ℝ) / (n : ℝ)) atTop (nhds ρ))
    (herr_lim : Tendsto (fun n : ℕ ↦ err n / (n : ℝ)) atTop (nhds 0)) :
    ∀ᶠ n : ℕ in atTop,
      |(r n : ℝ) - (n : ℝ) / 2| ≤ Real.sqrt ((d n : ℝ) * ((n : ℝ) - (d n : ℝ))) - err n := by
  have hlhs_lim :
      Tendsto (fun n : ℕ ↦ |(r n : ℝ) / (n : ℝ) - 1 / 2|) atTop (nhds |ρ - 1 / 2|) :=
    (continuous_abs.tendsto (ρ - 1 / 2)).comp (hr_lim.sub tendsto_const_nhds)
  have hsqrt_lim :
      Tendsto (fun n : ℕ ↦ Real.sqrt (((d n : ℝ) / (n : ℝ)) * (1 - (d n : ℝ) / (n : ℝ))))
        atTop (nhds (Real.sqrt (δ * (1 - δ)))) :=
    (Real.continuous_sqrt.tendsto _).comp (hd_lim.mul (tendsto_const_nhds.sub hd_lim))
  have hrhs_lim :
      Tendsto
        (fun n : ℕ ↦
          Real.sqrt (((d n : ℝ) / (n : ℝ)) * (1 - (d n : ℝ) / (n : ℝ))) - err n / (n : ℝ))
        atTop (nhds (Real.sqrt (δ * (1 - δ)))) := by
    simpa using hsqrt_lim.sub herr_lim
  have hdiff_lim :
      Tendsto
        (fun n : ℕ ↦
          (Real.sqrt (((d n : ℝ) / (n : ℝ)) * (1 - (d n : ℝ) / (n : ℝ))) - err n / (n : ℝ)) -
            |(r n : ℝ) / (n : ℝ) - 1 / 2|)
        atTop (nhds (Real.sqrt (δ * (1 - δ)) - |ρ - 1 / 2|)) :=
    hrhs_lim.sub hlhs_lim
  have hev_pos :
      ∀ᶠ n : ℕ in atTop,
        0 < (Real.sqrt (((d n : ℝ) / (n : ℝ)) * (1 - (d n : ℝ) / (n : ℝ))) - err n / (n : ℝ)) -
          |(r n : ℝ) / (n : ℝ) - 1 / 2| :=
    hdiff_lim.eventually (lt_mem_nhds (sub_pos.mpr hcond))
  filter_upwards [hev_pos, eventually_ge_atTop 1] with n hpos hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hle :
      |(r n : ℝ) / (n : ℝ) - 1 / 2| ≤
        Real.sqrt (((d n : ℝ) / (n : ℝ)) * (1 - (d n : ℝ) / (n : ℝ))) - err n / (n : ℝ) := by
    linarith
  have hmul := mul_le_mul_of_nonneg_right hle hn_pos.le
  have hlhs_eq : |(r n : ℝ) / (n : ℝ) - 1 / 2| * (n : ℝ) = |(r n : ℝ) - (n : ℝ) / 2| := by
    calc |(r n : ℝ) / (n : ℝ) - 1 / 2| * (n : ℝ)
        = |(r n : ℝ) / (n : ℝ) - 1 / 2| * |(n : ℝ)| := by rw [abs_of_pos hn_pos]
      _ = |((r n : ℝ) / (n : ℝ) - 1 / 2) * (n : ℝ)| := (abs_mul _ _).symm
      _ = |(r n : ℝ) - (n : ℝ) / 2| := by congr 1; field_simp [hn_pos.ne']
  have hquad_eq :
      ((d n : ℝ) / (n : ℝ)) * (1 - (d n : ℝ) / (n : ℝ)) =
        ((d n : ℝ) * ((n : ℝ) - (d n : ℝ))) / (n : ℝ) ^ 2 := by
    field_simp [hn_pos.ne']
  have hrhs_eq :
      (Real.sqrt (((d n : ℝ) / (n : ℝ)) * (1 - (d n : ℝ) / (n : ℝ))) - err n / (n : ℝ)) *
          (n : ℝ) =
        Real.sqrt ((d n : ℝ) * ((n : ℝ) - (d n : ℝ))) - err n := by
    rw [hquad_eq, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hn_pos.le, sub_mul,
      div_mul_cancel₀ _ hn_pos.ne', div_mul_cancel₀ _ hn_pos.ne']
  rwa [hlhs_eq, hrhs_eq] at hmul

/-- **Proposition 1 — Convergent-Ratio Corollary (`\label{prop:feasible_solution}`, Equation (11)
`\label{eq:condition_on_r}`)**:
For any $\delta, \rho \in \mathbb{R}$ satisfying $|\rho - 1/2| < \sqrt{\delta(1 - \delta)}$
(for all $\rho \in (0, 1)$, without any $\rho < 1/2$ or $2 d_n \le n$ restriction), and any
sequences with $d_n / n \to \delta$, $r_n / n \to \rho$, and $\omega(1) \le m_n \le o(n)$
eventually odd, the candidate solution `ourDualSolution n (d n) (m n) (r n)` is eventually
Delsarte dual feasible for $(n, d_n)$. -/
theorem prop_feasible_solution_of_tendsto {δ ρ : ℝ}
    (hcond : |ρ - 1 / 2| < Real.sqrt (δ * (1 - δ)))
    {d r m : ℕ → ℕ}
    (hd_lim : Tendsto (fun n : ℕ ↦ (d n : ℝ) / (n : ℝ)) atTop (nhds δ))
    (hr_lim : Tendsto (fun n : ℕ ↦ (r n : ℝ) / (n : ℝ)) atTop (nhds ρ))
    (hm_top : Tendsto m atTop atTop)
    (hm_zero : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (nhds 0))
    (hm_odd : ∀ᶠ n : ℕ in atTop, Odd (m n)) :
    ∀ᶠ n : ℕ in atTop,
      IsDelsarteDualFeasible n (d n) (ourDualSolution n (d n) (m n) (r n)) := by
  obtain ⟨err, herr_lim, hev⟩ := prop_feasible_solution hm_top hm_zero hm_odd
  have hev_cond := eventually_condition_on_r hcond hd_lim hr_lim herr_lim
  filter_upwards [hev, hev_cond] with n hn hcond_n
  exact hn (d n) (r n) hcond_n

/-! ### 2. Slow Odd Degree Sequence $m_n = 2 \lfloor \log_2 n \rfloor + 1 = o(n / \log n)$ -/

/-- Explicit slowly growing odd degree sequence $m_n := 2 \lfloor \log_2 n \rfloor + 1$ satisfying
$\omega(1) \le m_n \le o(n / \log n)$ (Section 4, lines 286 and 412). -/
def slowOddSeq (n : ℕ) : ℕ :=
  2 * Nat.log 2 n + 1

theorem slowOddSeq_odd (n : ℕ) : Odd (slowOddSeq n) :=
  ⟨Nat.log 2 n, rfl⟩

theorem tendsto_slowOddSeq_atTop : Tendsto slowOddSeq atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨2 ^ b, fun n hn ↦ ?_⟩
  have hlog : b ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) hn
  dsimp [slowOddSeq]
  omega

private lemma slowOddSeq_le_three_mul_log {n : ℕ} (hn : 2 ≤ n) :
    (slowOddSeq n : ℝ) ≤ 3 / Real.log 2 * Real.log (n : ℝ) := by
  have hn0 : n ≠ 0 := by omega
  have hpow : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 hn0
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_le : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
    have h := Real.log_le_log (by positivity) hpow
    rwa [Real.log_pow] at h
  have hlog2_le_logn : Real.log 2 ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hcast : (slowOddSeq n : ℝ) = 2 * (Nat.log 2 n : ℝ) + 1 := by
    dsimp [slowOddSeq]; push_cast; ring
  rw [hcast, div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
  linarith

theorem tendsto_slowOddSeq_div_atTop :
    Tendsto (fun n : ℕ ↦ (slowOddSeq n : ℝ) / (n : ℝ)) atTop (nhds 0) := by
  have hlog_div : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (nhds 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      tendsto_natCast_atTop_atTop
    exact h.congr fun n ↦ by simp [Function.comp_apply]
  have hub : Tendsto (fun n : ℕ ↦ (3 / Real.log 2) * (Real.log (n : ℝ) / (n : ℝ)))
      atTop (nhds 0) := by
    simpa using hlog_div.const_mul (3 / Real.log 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub ?_ ?_
  · filter_upwards with n; positivity
  · filter_upwards [eventually_ge_atTop 2] with n hn2
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (slowOddSeq_le_three_mul_log hn2) (by positivity)

theorem tendsto_slowOddSeq_mul_logb_div_atTop :
    Tendsto
      (fun n : ℕ ↦ (slowOddSeq n : ℝ) * Real.logb 2 (n : ℝ) / (n : ℝ)) atTop (nhds 0) := by
  have hlog_sq_div : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) ^ 2 / (n : ℝ)) atTop (nhds 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
      tendsto_natCast_atTop_atTop
    exact h.congr fun n ↦ by simp [Function.comp_apply]
  have hub : Tendsto (fun n : ℕ ↦ (3 / Real.log 2 ^ 2) * (Real.log (n : ℝ) ^ 2 / (n : ℝ)))
      atTop (nhds 0) := by
    simpa using hlog_sq_div.const_mul (3 / Real.log 2 ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn2
    have hlogb_nn : 0 ≤ Real.logb 2 (n : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ n))
    positivity
  · filter_upwards [eventually_ge_atTop 2] with n hn2
    have hlogb_nn : 0 ≤ Real.logb 2 (n : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ n))
    have hmul : (slowOddSeq n : ℝ) * Real.logb 2 (n : ℝ) ≤
        (3 / Real.log 2 ^ 2) * Real.log (n : ℝ) ^ 2 := by
      calc (slowOddSeq n : ℝ) * Real.logb 2 (n : ℝ)
          ≤ (3 / Real.log 2 * Real.log (n : ℝ)) * (Real.log (n : ℝ) / Real.log 2) :=
            mul_le_mul (slowOddSeq_le_three_mul_log hn2) (le_of_eq rfl) hlogb_nn (by positivity)
        _ = (3 / Real.log 2 ^ 2) * Real.log (n : ℝ) ^ 2 := by ring
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hmul (by positivity)

private lemma tendsto_natFloor_mul_div_atTop {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ ↦ (⌊x * (n : ℝ)⌋₊ : ℝ) / (n : ℝ)) atTop (nhds x) := by
  have hlow : Tendsto (fun n : ℕ ↦ x - 1 / (n : ℝ)) atTop (nhds x) := by
    simpa using (tendsto_const_nhds (x := x)).sub tendsto_one_div_atTop_nhds_zero_nat
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    rw [le_div_iff₀ hn_pos, sub_mul, div_mul_cancel₀ _ hn_pos.ne']
    exact (Nat.sub_one_lt_floor (x * (n : ℝ))).le
  · filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    rw [div_le_iff₀ hn_pos]
    exact Nat.floor_le (by positivity)

/-! ### 3. Main Theorem — The MRRW First LP Bound -/

private lemma asymptoticRate_le_binaryEntropyBase2_of_lt {δ ρ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hρ_low : 1 / 2 - Real.sqrt (δ * (1 - δ)) < ρ) (hρ_high : ρ < 1 / 2) :
    asymptoticRate δ ≤ binaryEntropyBase2 ρ := by
  have hsqrt_le : Real.sqrt (δ * (1 - δ)) ≤ 1 / 2 := by
    have hsq : δ * (1 - δ) ≤ (1 / 2 : ℝ) ^ 2 := by
      have : 0 ≤ (δ - 1 / 2) ^ 2 := sq_nonneg _
      linarith
    have h := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by norm_num)] at h
  have hρ0 : 0 < ρ := by linarith
  have hcond : |ρ - 1 / 2| < Real.sqrt (δ * (1 - δ)) := by
    rw [abs_of_neg (by linarith)]
    linarith
  let d : ℕ → ℕ := fun n ↦ ⌊δ * (n : ℝ)⌋₊
  let r : ℕ → ℕ := fun n ↦ ⌊ρ * (n : ℝ)⌋₊
  have hd_lim : Tendsto (fun n : ℕ ↦ (d n : ℝ) / (n : ℝ)) atTop (nhds δ) :=
    tendsto_natFloor_mul_div_atTop hδ0.le
  have hr_lim : Tendsto (fun n : ℕ ↦ (r n : ℝ) / (n : ℝ)) atTop (nhds ρ) :=
    tendsto_natFloor_mul_div_atTop hρ0.le
  have hd_le : ∀ᶠ n : ℕ in atTop, 2 * d n ≤ n := by
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hd_le_half : (d n : ℝ) ≤ (n : ℝ) / 2 := by
      calc (d n : ℝ) ≤ δ * (n : ℝ) := Nat.floor_le (by positivity)
        _ ≤ (1 / 2) * (n : ℝ) := mul_le_mul_of_nonneg_right hδ1 hn_pos.le
        _ = (n : ℝ) / 2 := by ring
    have : 2 * (d n : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast this
  have hr_le : ∀ᶠ n : ℕ in atTop, 2 * r n ≤ n + 1 ∧ r n ≤ n := by
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hr_le_half : (r n : ℝ) ≤ (n : ℝ) / 2 := by
      calc (r n : ℝ) ≤ ρ * (n : ℝ) := Nat.floor_le (by positivity)
        _ ≤ (1 / 2) * (n : ℝ) := mul_le_mul_of_nonneg_right hρ_high.le hn_pos.le
        _ = (n : ℝ) / 2 := by ring
    have h2r : 2 * r n ≤ n := by
      have : 2 * (r n : ℝ) ≤ (n : ℝ) := by linarith
      exact_mod_cast this
    exact ⟨by omega, by omega⟩
  obtain ⟨err, herr_lim, hev_prop⟩ :=
    prop_feasible_solution_and_bound tendsto_slowOddSeq_atTop tendsto_slowOddSeq_div_atTop
      (Eventually.of_forall slowOddSeq_odd)
  have hev_cond := eventually_condition_on_r hcond hd_lim hr_lim herr_lim
  have hev_rate :
      ∀ᶠ n : ℕ in atTop,
        extremalRateSeq δ n ≤
          1 / (n : ℝ) + (slowOddSeq n : ℝ) * Real.logb 2 (n : ℝ) / (n : ℝ) +
            binaryEntropyBase2 ((r n : ℝ) / (n : ℝ)) := by
    filter_upwards [hd_le, hr_le, hev_prop, hev_cond, eventually_ge_atTop 1] with
      n hd2 ⟨hr2, hrn⟩ hprop hcond_n hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hA_le := (hprop (d n) (r n) hcond_n).2.2 hd2 hr2
    have hA_pos : (0 : ℝ) < (maxBinaryCodeSize n (d n) : ℝ) := by
      exact_mod_cast maxBinaryCodeSize_pos n (d n)
    have hchoose_pos : (0 : ℝ) < (n.choose (r n) : ℝ) := by
      exact_mod_cast Nat.choose_pos hrn
    have hlog_le :
        Real.logb 2 (maxBinaryCodeSize n (d n) : ℝ) ≤
          1 + (slowOddSeq n : ℝ) * Real.logb 2 (n : ℝ) +
            (n : ℝ) * binaryEntropyBase2 ((r n : ℝ) / (n : ℝ)) := by
      calc Real.logb 2 (maxBinaryCodeSize n (d n) : ℝ)
          ≤ Real.logb 2 (2 * (n : ℝ) ^ (slowOddSeq n) * (n.choose (r n) : ℝ)) :=
            Real.logb_le_logb_of_le (by norm_num) hA_pos hA_le
        _ = Real.logb 2 2 + Real.logb 2 ((n : ℝ) ^ (slowOddSeq n)) +
              Real.logb 2 (n.choose (r n) : ℝ) := by
            rw [Real.logb_mul (by positivity) hchoose_pos.ne',
              Real.logb_mul two_ne_zero (by positivity)]
        _ = 1 + (slowOddSeq n : ℝ) * Real.logb 2 (n : ℝ) +
              Real.logb 2 (n.choose (r n) : ℝ) := by
            rw [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), Real.logb_pow]
        _ ≤ 1 + (slowOddSeq n : ℝ) * Real.logb 2 (n : ℝ) +
              (n : ℝ) * binaryEntropyBase2 ((r n : ℝ) / (n : ℝ)) :=
            add_le_add_right (logb_two_choose_le_mul_binaryEntropyBase2 hn1 hrn) _
    have hdiv := div_le_div_of_nonneg_right hlog_le hn_pos.le
    calc extremalRateSeq δ n
        = Real.logb 2 (maxBinaryCodeSize n (d n) : ℝ) / (n : ℝ) := by
          rw [extremalRateSeq_def, inv_mul_eq_div]
      _ ≤ (1 + (slowOddSeq n : ℝ) * Real.logb 2 (n : ℝ) +
            (n : ℝ) * binaryEntropyBase2 ((r n : ℝ) / (n : ℝ))) / (n : ℝ) := hdiv
      _ = 1 / (n : ℝ) + (slowOddSeq n : ℝ) * Real.logb 2 (n : ℝ) / (n : ℝ) +
            binaryEntropyBase2 ((r n : ℝ) / (n : ℝ)) := by
          field_simp [hn_pos.ne']
  have hrhs_lim :
      Tendsto
        (fun n : ℕ ↦
          1 / (n : ℝ) + (slowOddSeq n : ℝ) * Real.logb 2 (n : ℝ) / (n : ℝ) +
            binaryEntropyBase2 ((r n : ℝ) / (n : ℝ)))
        atTop (nhds (binaryEntropyBase2 ρ)) := by
    have h1 := (tendsto_one_div_atTop_nhds_zero_nat.add tendsto_slowOddSeq_mul_logb_div_atTop).add
      ((continuous_binaryEntropyBase2.tendsto ρ).comp hr_lim)
    simpa using h1
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  have hev_lt :
      ∀ᶠ n : ℕ in atTop,
        1 / (n : ℝ) + (slowOddSeq n : ℝ) * Real.logb 2 (n : ℝ) / (n : ℝ) +
          binaryEntropyBase2 ((r n : ℝ) / (n : ℝ)) < binaryEntropyBase2 ρ + ε / 2 :=
    hrhs_lim.eventually (gt_mem_nhds (by linarith))
  have hev_le : ∀ᶠ n : ℕ in atTop, extremalRateSeq δ n ≤ binaryEntropyBase2 ρ + ε / 2 := by
    filter_upwards [hev_rate, hev_lt] with n h1 h2 using h1.trans h2.le
  have hlimsup : asymptoticRate δ ≤ binaryEntropyBase2 ρ + ε / 2 :=
    Filter.limsup_le_of_le (isCoboundedUnder_le_extremalRateSeq δ) hev_le
  linarith

/-- **Main Theorem — The MRRW First Linear Programming Bound (Section 1, Equation (1), lines
102–105 and 410–420)**:
For every relative distance $\delta \in [0, 1/2]$, the asymptotic binary code rate
$\mathcal{R}(\delta)$ satisfies
$$\mathcal{R}(\delta) \le H\left(\frac{1}{2} - \sqrt{\delta(1 - \delta)}\right).$$ -/
theorem asymptoticRate_le_firstLPBound {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) :
    asymptoticRate δ ≤ firstLPBound δ := by
  rcases eq_or_lt_of_le hδ0 with rfl | hδ_pos
  · rw [asymptoticRate_zero, firstLPBound_zero]
  let ρ₀ : ℝ := 1 / 2 - Real.sqrt (δ * (1 - δ))
  have hsqrt_pos : 0 < Real.sqrt (δ * (1 - δ)) :=
    Real.sqrt_pos.mpr (mul_pos hδ_pos (by linarith))
  have hρ0_lt : ρ₀ < 1 / 2 := by dsimp [ρ₀]; linarith
  have hseq_lim :
      Tendsto (fun k : ℕ ↦ ρ₀ + (1 / 2 - ρ₀) / ((k : ℝ) + 2)) atTop (nhds ρ₀) := by
    have hdiv : Tendsto (fun k : ℕ ↦ (1 / 2 - ρ₀) / ((k : ℝ) + 2)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.add hdiv
  have hent_lim :
      Tendsto (fun k : ℕ ↦ binaryEntropyBase2 (ρ₀ + (1 / 2 - ρ₀) / ((k : ℝ) + 2)))
        atTop (nhds (firstLPBound δ)) :=
    (continuous_binaryEntropyBase2.tendsto ρ₀).comp hseq_lim
  refine ge_of_tendsto hent_lim (Eventually.of_forall fun k ↦ ?_)
  have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hstep_pos : 0 < (1 / 2 - ρ₀) / ((k : ℝ) + 2) := div_pos (by linarith) hk_pos
  have hstep_lt : (1 / 2 - ρ₀) / ((k : ℝ) + 2) < 1 / 2 - ρ₀ :=
    div_lt_self (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) k])
  exact asymptoticRate_le_binaryEntropyBase2_of_lt hδ_pos hδ1 (by dsimp [ρ₀]; linarith)
    (by linarith)

/-- At $\delta = 1/2$, the asymptotic binary code rate vanishes: $\mathcal{R}(1/2) = 0$
(Section 1, line 88). -/
theorem asymptoticRate_one_half : asymptoticRate (1 / 2) = 0 := by
  have hle := asymptoticRate_le_firstLPBound (by norm_num : (0 : ℝ) ≤ 1 / 2) le_rfl
  rw [firstLPBound_one_half] at hle
  have hge : 0 ≤ asymptoticRate (1 / 2) :=
    Filter.le_limsup_of_frequently_le
      (Eventually.of_forall fun n ↦ (extremalRateSeq_mem_Icc (1 / 2) n).1).frequently
      (isBoundedUnder_le_extremalRateSeq (1 / 2))
  exact le_antisymm hle hge

/-- Antitonicity of $A(n, d)$ in the minimum distance $d$: for $d_1 \le d_2$,
$A(n, d_2) \le A(n, d_1)$. -/
theorem maxBinaryCodeSize_anti (n : ℕ) {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    maxBinaryCodeSize n d₂ ≤ maxBinaryCodeSize n d₁ := by
  obtain ⟨C, hC, hcard⟩ := exists_binaryCode_card_eq_maxBinaryCodeSize n d₂
  exact hcard ▸ card_le_maxBinaryCodeSize fun x hx y hy hxy ↦ hd.trans (hC x hx y hy hxy)

/-- For every $\delta \ge 1/2$, the asymptotic binary code rate vanishes: $\mathcal{R}(\delta) = 0$
(Section 1, line 88). -/
theorem asymptoticRate_eq_zero_of_ge_one_half {δ : ℝ} (hδ : 1 / 2 ≤ δ) :
    asymptoticRate δ = 0 := by
  have hle : asymptoticRate δ ≤ asymptoticRate (1 / 2) := by
    refine Filter.limsup_le_limsup (Eventually.of_forall fun n ↦ ?_)
      (isCoboundedUnder_le_extremalRateSeq δ) (isBoundedUnder_le_extremalRateSeq (1 / 2))
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [extremalRateSeq_def]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hfloor : ⌊(1 / 2 : ℝ) * (n : ℝ)⌋₊ ≤ ⌊δ * (n : ℝ)⌋₊ :=
      Nat.floor_mono (mul_le_mul_of_nonneg_right hδ hn_pos.le)
    have hA_le : (maxBinaryCodeSize n ⌊δ * (n : ℝ)⌋₊ : ℝ) ≤
        (maxBinaryCodeSize n ⌊(1 / 2 : ℝ) * (n : ℝ)⌋₊ : ℝ) := by
      exact_mod_cast maxBinaryCodeSize_anti n hfloor
    have hA_pos : (0 : ℝ) < (maxBinaryCodeSize n ⌊δ * (n : ℝ)⌋₊ : ℝ) := by
      exact_mod_cast maxBinaryCodeSize_pos n ⌊δ * (n : ℝ)⌋₊
    exact mul_le_mul_of_nonneg_left
      (Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hA_pos hA_le) (by positivity)
  rw [asymptoticRate_one_half] at hle
  have hge : 0 ≤ asymptoticRate δ :=
    Filter.le_limsup_of_frequently_le
      (Eventually.of_forall fun n ↦ (extremalRateSeq_mem_Icc δ n).1).frequently
      (isBoundedUnder_le_extremalRateSeq δ)
  exact le_antisymm hle hge

/-! ### 4. Section 5 (*Related Work*) and Concrete Intended-Domain Non-Vacuity Witnesses -/

/-- The classical MRRW linear multiplier $\phi_{\mathrm{MRRW}}(x) := 2(d - |x|)$
(Section 3, line 254, and Section 5, display line 433). -/
def mrrwPhi (n d : ℕ) (x : BinaryCube n) : ℝ :=
  2 * ((d : ℝ) - (hammingNorm x : ℝ))

/-- $\phi_{\mathrm{MRRW}}(x) \le 0$ whenever $|x| \ge d$ (Section 3, item 1, lines 226–227). -/
theorem mrrwPhi_nonpos_of_le {n d : ℕ} {x : BinaryCube n} (hx : d ≤ hammingNorm x) :
    mrrwPhi n d x ≤ 0 := by
  have hx' : (d : ℝ) ≤ (hammingNorm x : ℝ) := by exact_mod_cast hx
  dsimp [mrrwPhi]
  linarith

/-- $\phi_{\mathrm{MRRW}}(0) = 2d > 0$ for $d > 0$ (Section 3, item 1, lines 226–227). -/
theorem mrrwPhi_zero_pos {n d : ℕ} (hd : 0 < d) :
    0 < mrrwPhi n d 0 := by
  have hd' : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  dsimp [mrrwPhi]
  rw [hammingNorm_zero, Nat.cast_zero, sub_zero]
  linarith

/-- The MRRW Krawtchouk kernel
$\Gamma_{\mathrm{MRRW}}(x) := \sum_{j=0}^{r} \binom{n}{j}^{-1} K_j(d) K_j(|x|)$
(Section 5, display line 437). -/
noncomputable def mrrwGamma (n d r : ℕ) (x : BinaryCube n) : ℝ :=
  ∑ j ∈ Finset.range (r + 1),
    ((n.choose j : ℝ))⁻¹ * (TauCeti.krawtchouk 2 n j d : ℝ) *
      (TauCeti.krawtchouk 2 n j (hammingNorm x) : ℝ)

/-- **Joint Intended-Domain Non-Vacuity Witness**:
1. On $\mathbb{F}_2^4$ with minimum distance $d = 2$, $m = 1$, $r = 1$, the Linial–Loyfer candidate
   `ourDualSolution 4 2 1 1` satisfies all hypotheses of
   `isDelsarteDualFeasible_ourDualSolution_of_walkCount` and
   `maxBinaryCodeSize_le_two_mul_pow_mul_choose` ($P_{1, 1, -1} = 1$, $P_{0, 1, 1} = 4$,
   $(4 - 4)^1 + 1 = 1 \le 1$, and $A(4, 2) \le 2 \cdot 4^1 \cdot \binom{4}{1} = 32$).
2. On the asymptotic rate curve, $\mathcal{R}(0) = H(1/2) = 1$, $\mathcal{R}(1/2) = H(0) = 0$,
   and for $\delta = 1/5 \in (0, 1/2)$, $\mathcal{R}(1/5) \le H(1/10)$.
3. Proposition 1 (`prop_feasible_solution`) holds on the concrete sequences
   $d_n = \lfloor n / 4 \rfloor$, $r_n = \lfloor n / 2 \rfloor$, and
   $m_n = \mathrm{slowOddSeq}(n)$, yielding eventual Delsarte dual feasibility of
   `ourDualSolution n (n / 4) (slowOddSeq n) (n / 2)`.
4. Proposition 2 (`prop_num_walks`) holds on $r_n = \lfloor n / 2 \rfloor$,
   $m_n = \mathrm{slowOddSeq}(n)$, and $j_n = 1$. -/
theorem nonvacuity_witness_firstLPBound :
    IsDelsarteDualFeasible 4 2 (ourDualSolution 4 2 1 1) ∧
    (maxBinaryCodeSize 4 2 : ℝ) ≤ 2 * (4 : ℝ) ^ 1 * ((4 : ℕ).choose 1 : ℝ) ∧
    asymptoticRate 0 = 1 ∧
    asymptoticRate (1 / 2) = 0 ∧
    asymptoticRate (1 / 5) ≤ firstLPBound (1 / 5) ∧
    (∀ᶠ n : ℕ in atTop,
      IsDelsarteDualFeasible n (n / 4) (ourDualSolution n (n / 4) (slowOddSeq n) (n / 2))) ∧
    Tendsto
      (fun n : ℕ ↦
        ((levelWalkCount n ((n / 2 : ℕ) : ℤ) (slowOddSeq n) 1) ^ (1 / (slowOddSeq n : ℝ)) -
          2 * Real.sqrt (((n / 2 : ℕ) : ℝ) * ((n : ℝ) - ((n / 2 : ℕ) : ℝ)))) / (n : ℝ))
      atTop (nhds 0) := by
  have hP1 : ((4 : ℝ) - 2 * (2 : ℝ)) ^ 1 + 1 ≤ levelWalkCount 4 1 1 (-1) := by
    norm_num [levelWalkCount_def]
  have hP2 : ((4 : ℝ) - 2 * (2 : ℝ)) ^ 1 + 1 ≤ levelWalkCount 4 0 1 1 := by
    norm_num [levelWalkCount_def]
  have hd_lim : Tendsto (fun n : ℕ ↦ ((n / 4 : ℕ) : ℝ) / (n : ℝ)) atTop (nhds (1 / 4)) := by
    have hlow : Tendsto (fun n : ℕ ↦ (1 / 4 : ℝ) - 1 / (n : ℝ)) atTop (nhds (1 / 4)) := by
      simpa using (tendsto_const_nhds (x := (1 / 4 : ℝ))).sub tendsto_one_div_atTop_nhds_zero_nat
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      rw [le_div_iff₀ hn_pos, sub_mul, div_mul_cancel₀ _ hn_pos.ne']
      have hnat : (n : ℝ) ≤ 4 * ((n / 4 : ℕ) : ℝ) + 4 := by
        exact_mod_cast (by omega : n ≤ 4 * (n / 4) + 4)
      linarith
    · filter_upwards [eventually_ge_atTop 1] with n hn1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      rw [div_le_iff₀ hn_pos]
      have hnat : 4 * ((n / 4 : ℕ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (by omega : 4 * (n / 4) ≤ n)
      linarith
  have hr_lim : Tendsto (fun n : ℕ ↦ ((n / 2 : ℕ) : ℝ) / (n : ℝ)) atTop (nhds (1 / 2)) := by
    have hlow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) - 1 / (n : ℝ)) atTop (nhds (1 / 2)) := by
      simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub tendsto_one_div_atTop_nhds_zero_nat
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      rw [le_div_iff₀ hn_pos, sub_mul, div_mul_cancel₀ _ hn_pos.ne']
      have hnat : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 2 := by
        exact_mod_cast (by omega : n ≤ 2 * (n / 2) + 2)
      linarith
    · filter_upwards [eventually_ge_atTop 1] with n hn1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      rw [div_le_iff₀ hn_pos]
      have hnat : 2 * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (by omega : 2 * (n / 2) ≤ n)
      linarith
  have hprop1 :
      ∀ᶠ n : ℕ in atTop,
        IsDelsarteDualFeasible n (n / 4) (ourDualSolution n (n / 4) (slowOddSeq n) (n / 2)) := by
    obtain ⟨err, herr_lim, hev⟩ := prop_feasible_solution tendsto_slowOddSeq_atTop
      tendsto_slowOddSeq_div_atTop (Eventually.of_forall slowOddSeq_odd)
    have hcond : |(1 / 2 : ℝ) - 1 / 2| < Real.sqrt ((1 / 4 : ℝ) * (1 - 1 / 4)) := by
      rw [sub_self, abs_zero]
      exact Real.sqrt_pos.mpr (by norm_num)
    have hev_cond := eventually_condition_on_r hcond hd_lim hr_lim herr_lim
    filter_upwards [hev, hev_cond] with n hn hcond_n
    exact hn (n / 4) (n / 2) hcond_n
  have hprop2 :
      Tendsto
        (fun n : ℕ ↦
          ((levelWalkCount n ((n / 2 : ℕ) : ℤ) (slowOddSeq n) 1) ^ (1 / (slowOddSeq n : ℝ)) -
            2 * Real.sqrt (((n / 2 : ℕ) : ℝ) * ((n : ℝ) - ((n / 2 : ℕ) : ℝ)))) / (n : ℝ))
        atTop (nhds 0) := by
    have h := prop_num_walks (r := fun n : ℕ ↦ ((n / 2 : ℕ) : ℤ)) (j := fun _ ↦ (1 : ℤ))
      (m := slowOddSeq)
      (Eventually.of_forall fun n ↦ ⟨Int.natCast_nonneg _, by exact_mod_cast Nat.div_le_self n 2⟩)
      tendsto_slowOddSeq_atTop tendsto_slowOddSeq_div_atTop
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp tendsto_slowOddSeq_atTop))
      (Eventually.of_forall fun n ↦ ⟨(Nat.log 2 n : ℤ), by dsimp [slowOddSeq]; ring⟩)
    simpa only [Int.cast_natCast] using h
  refine ⟨isDelsarteDualFeasible_ourDualSolution_of_walkCount odd_one le_rfl (by omega) hP1 hP2,
    maxBinaryCodeSize_le_two_mul_pow_mul_choose (by omega) (by omega) odd_one le_rfl (by omega)
      (by omega) hP1 hP2,
    asymptoticRate_zero, asymptoticRate_one_half,
    asymptoticRate_le_firstLPBound (by norm_num) (by norm_num),
    hprop1, hprop2⟩

end Papers.arxiv_2303_16619
