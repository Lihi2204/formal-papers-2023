module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marta Lazzaretti, Zeljko Kereta, Luca
   Calatroni, Claudio Estatico, "Stochastic gradient descent for linear inverse problems in
   variable exponent Lebesgue spaces", arXiv:2303.09182, https://arxiv.org/abs/2303.09182.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Papers.arxiv_2303_09182.BanachDuality

/-!
# Section 3: Modular-Based Gradient Descent in `\ell^{(p_n)}(\mathbb{R})`

This module formalizes Section 3 (`Modular-based gradient-descent in \ell^{(p_n)}(\mathbb{R})`) of
Lazzaretti, Kereta, Estatico, and Calatroni (`arXiv:2303.09182v1`):

* **Proposition 3.1 (Equation (10a), lines 455–469)**: Invertibility of the modular derivative map
  `J_{\bar{\rho}_{(p_n)}} : \ell^{(p_n)}(\mathbb{R}) → (\ell^{(p_n)}(\mathbb{R}))^*`, with explicit
  pointwise inverse
  `(J_{\bar{\rho}_{(p_n)}})^{-1}(v) = (|v_n|^{1/(p_n - 1)} \mathrm{sign}(v_n))_{n ∈ ℕ} ∈`
  `\ell^{(p_n)}(\mathbb{R})`.
* **Algorithm 1 (`\label{alg_modular_gd}`, `\label{eq:GD_var}`, lines 427–452 & 474–478)**:
  The modular-based gradient descent update `modularGDStep` and iterate sequence `modularGDIter`,
  its componentwise update rule (Equation (10)), its stationary-point characterization when
  `∇f(x^k) = 0`, and its exact characterization as the unique global minimizer of the per-step
  variational subproblem
  `\argmin_{u ∈ \ell^{(p_n)}(\mathbb{R})} \bar{\rho}_{(p_n)}(u)`
  `- \langle J_{\bar{\rho}_{(p_n)}}(x^k), u \rangle + μ_k \langle ∇f(x^k), u \rangle`.
* **Assumptions A.1 & A.2 (`\label{assump1}`, `\label{assump2}`) and Proposition 3.2
  (`\label{prop:convergencerate}`, `\label{eq:conv_GS}`, lines 395–403 & 484–495)**:
  `(\mathtt{p} - 1)`-Hölder continuity of `∇f`, modular coercivity of `J_{\bar{\rho}_{(p_n)}}`,
  admissible step-size rules, one-step sufficient decrease, and the `O(1 / k^{\mathtt{p} - 1})`
  objective convergence rate for bounded iterates of Algorithm 1 (both explicit radius and
  `Bornology.IsBounded` forms).
* **Section 3 Modular Discrepancy Objective (line 500) & Joint Non-Vacuity**:
  The modular discrepancy functional `f(x) = \bar{\rho}_{(q_n)}(A x - y)` with Gateaux gradient
  `∇f(x) = A^* J_{\bar{\rho}_{(q_n)}}(A x - y)` and a non-vacuous witness with genuine geometric
  decay `x^k = (1/2)^k x^0 ≠ x^*` for all `k ∈ ℕ`.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_09182

open Set Filter Topology BigOperators PaperLib PaperLib.MusielakOrliczSeq
open PaperLib.NormedSpace NormedSpace

/-! ### Proposition 3.1: Pointwise Inverse of `J_{\bar{\rho}_{(p_n)}}` -/

namespace VarExpSeq

variable {p : VariableExponentSeq}

/-- Decomposition of a single-coordinate vector `single n c` as `c • single n 1`. -/
theorem single_eq_smul_single_one (n : ℕ) (c : ℝ) :
    (single n c : VarExpSeq p) = c • single n 1 := by
  refine DFunLike.ext _ _ fun m ↦ ?_
  rw [LargeModularSeq.coe_smul, single_apply, single_apply, Pi.single_apply, Pi.single_apply]
  split_ifs <;> ring

/-- Coordinate extraction `v_n := \langle v, e_n \rangle` of a continuous linear functional
`v ∈ (\ell^{(p_n)}(\mathbb{R}))^*` on the standard unit basis vectors `e_n = single n 1`
(Section 3, Proposition 3.1, line 456). -/
def dualCoord (v : StrongDual ℝ (VarExpSeq p)) (n : ℕ) : ℝ := v (single n 1)

theorem dualCoord_def (v : StrongDual ℝ (VarExpSeq p)) (n : ℕ) :
    dualCoord v n = v (single n 1) := by rfl
@[simp] theorem dualCoord_apply (v : StrongDual ℝ (VarExpSeq p)) (n : ℕ) :
    dualCoord v n = v (single n 1) := by rfl
theorem dualCoord_zero (n : ℕ) : dualCoord (0 : StrongDual ℝ (VarExpSeq p)) n = 0 := by rfl
theorem dualCoord_add (v₁ v₂ : StrongDual ℝ (VarExpSeq p)) (n : ℕ) :
    dualCoord (v₁ + v₂) n = dualCoord v₁ n + dualCoord v₂ n := by rfl
theorem dualCoord_sub (v₁ v₂ : StrongDual ℝ (VarExpSeq p)) (n : ℕ) :
    dualCoord (v₁ - v₂) n = dualCoord v₁ n - dualCoord v₂ n := by rfl
theorem dualCoord_neg (v : StrongDual ℝ (VarExpSeq p)) (n : ℕ) :
    dualCoord (-v) n = -dualCoord v n := by rfl
theorem dualCoord_smul (c : ℝ) (v : StrongDual ℝ (VarExpSeq p)) (n : ℕ) :
    dualCoord (c • v) n = c * dualCoord v n := by rfl
theorem dualCoord_jRhoBarCLM (x : VarExpSeq p) (n : ℕ) :
    dualCoord (jRhoBarCLM x) n = signedRpow (p n - 1) (x n) := by
  rw [dualCoord_apply, jRhoBarCLM_apply_single, mul_one]

/-- Evaluation of `v ∈ (\ell^{(p_n)}(\mathbb{R}))^*` on `single n c` in terms of `dualCoord`. -/
theorem apply_single_eq_mul_dualCoord (v : StrongDual ℝ (VarExpSeq p)) (n : ℕ) (c : ℝ) :
    v (single n c) = c * dualCoord v n := by
  rw [single_eq_smul_single_one, map_smul, smul_eq_mul, dualCoord_apply]

/-- For a finite sum of single-coordinate vectors `∑ n ∈ F, single n (c n)`, its `m`-th coordinate
is `c m` if `m ∈ F` and `0` otherwise. -/
private lemma sum_single_apply (F : Finset ℕ) (c : ℕ → ℝ) (m : ℕ) :
    (∑ n ∈ F, (single n (c n) : VarExpSeq p)) m = if m ∈ F then c m else 0 := by
  rw [LargeModularSeq.coe_sum]
  simp only [single_apply, Pi.single_apply]
  by_cases hm : m ∈ F
  · rw [Finset.sum_eq_single m]
    · simp [hm]
    · exact fun n _ hnm ↦ ite_eq_right_iff.2 fun h ↦ absurd h.symm hnm
    · exact fun hnot ↦ absurd hm hnot
  · rw [ite_eq_right_iff.2 fun h ↦ absurd h hm, Finset.sum_eq_zero]
    exact fun n hn ↦ ite_eq_right_iff.2 fun h ↦ absurd (h ▸ hn) hm

/-- The modular `\rho_{(p_n)}` of a finitely supported sum `∑ n ∈ F, single n (c n)` equals the
finite sum `∑ n ∈ F, |c n| ^ p n`. -/
private lemma seqModularRho_sum_single (F : Finset ℕ) (c : ℕ → ℝ) :
    seqModularRho p (fun m ↦ (∑ n ∈ F, (single n (c n) : VarExpSeq p)) m) =
      ∑ n ∈ F, |c n| ^ p n := by
  rw [seqModularRho_def, tsum_eq_sum (s := F)]
  · refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [sum_single_apply, ite_eq_left_iff.2 fun h ↦ absurd hn h]
  · intro m hm
    rw [sum_single_apply, ite_eq_right_iff.2 fun h ↦ absurd h hm,
      abs_zero, Real.zero_rpow (p.pos m).ne']

/-- Any dual functional `w ∈ (\ell^{(p_n)}(\mathbb{R}))^*` with `‖w‖ ≤ 1` satisfies
`∑ n ∈ F, |w_n|^{p_n^*} ≤ 1` on every finite subset `F ⊆ ℕ`. -/
private lemma sum_abs_dualCoord_rpow_conjugate_le_one {w : StrongDual ℝ (VarExpSeq p)}
    (hw : ‖w‖ ≤ 1) (F : Finset ℕ) :
    ∑ n ∈ F, |dualCoord w n| ^ (p.conjugate n) ≤ 1 := by
  by_contra hgt
  push Not at hgt
  set S : ℝ := ∑ n ∈ F, |dualCoord w n| ^ (p.conjugate n)
  have hS_gt : 1 < S := hgt
  have hS_pos : 0 < S := lt_trans zero_lt_one hS_gt
  let c : ℕ → ℝ := fun n ↦ signedRpow (p.conjugate n - 1) (dualCoord w n) / S ^ (1 / p n)
  let xF : VarExpSeq p := ∑ n ∈ F, single n (c n)
  have hc_pow : ∀ n : ℕ, |c n| ^ p n = |dualCoord w n| ^ (p.conjugate n) / S := by
    intro n
    have hSp : 0 < S ^ (1 / p n) := Real.rpow_pos_of_pos hS_pos _
    dsimp [c]
    rw [abs_div, abs_of_pos hSp, abs_signedRpow (p.conjugate.sub_one_pos n),
      Real.div_rpow (Real.rpow_nonneg (abs_nonneg _) _) hSp.le,
      ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul hS_pos.le,
      one_div_mul_cancel (p.pos n).ne', Real.rpow_one]
    congr 2
    rw [VariableExponentSeq.conjugate_apply, conjExponent_sub_one (p.one_lt n),
      one_div_mul_eq_div, ← conjExponent_def]
  have hmod_xF : seqModularRho p (fun n ↦ xF n / 1) ≤ 1 := by
    have hdiv1 : (fun n ↦ xF n / 1) = fun n ↦ xF n := by ext n; exact div_one (xF n)
    rw [hdiv1]; dsimp [xF]; rw [seqModularRho_sum_single]
    have hsum_eq : (∑ n ∈ F, |c n| ^ p n) = S / S := by
      dsimp [S]; rw [Finset.sum_div]; exact Finset.sum_congr rfl fun n _ ↦ hc_pow n
    rw [hsum_eq, div_self hS_pos.ne']
  have hnorm_xF : ‖xF‖ ≤ 1 := (norm_le_iff_seqModularRho_le_one zero_lt_one xF).2 hmod_xF
  have hwxF_le : w xF ≤ 1 := by
    have h1 : w xF ≤ |w xF| := le_abs_self _
    have h2 : |w xF| ≤ ‖w‖ * ‖xF‖ := by simpa only [Real.norm_eq_abs] using w.le_opNorm xF
    have h3 : ‖w‖ * ‖xF‖ ≤ 1 * 1 := mul_le_mul hw hnorm_xF (norm_nonneg _) zero_le_one
    linarith
  have hwxF_eq : w xF = ∑ n ∈ F, |dualCoord w n| ^ (p.conjugate n) / S ^ (1 / p n) := by
    dsimp [xF]; rw [map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [apply_single_eq_mul_dualCoord]; dsimp [c]
    rw [div_mul_eq_mul_div, signedRpow_mul_self (p.conjugate.one_lt n)]
  have hwxF_ge : S / S ^ (1 / p.pMin) ≤ w xF := by
    have hS_sum : S / S ^ (1 / p.pMin) =
        ∑ n ∈ F, |dualCoord w n| ^ (p.conjugate n) / S ^ (1 / p.pMin) :=
      Finset.sum_div F (fun n ↦ |dualCoord w n| ^ (p.conjugate n)) (S ^ (1 / p.pMin))
    rw [hwxF_eq, hS_sum]
    refine Finset.sum_le_sum fun n _ ↦
      div_le_div_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) _)
        (Real.rpow_pos_of_pos hS_pos _)
        (Real.rpow_le_rpow_of_exponent_le hS_gt.le
          (one_div_le_one_div_of_le p.pMin_pos (p.pMin_le n)))
  have hS_pow_lt : S ^ (1 / p.pMin) < S := by
    simpa only [Real.rpow_one] using
      Real.rpow_lt_rpow_of_exponent_lt hS_gt ((div_lt_one p.pMin_pos).2 p.one_lt_pMin)
  have hgt_one : 1 < S / S ^ (1 / p.pMin) :=
    (one_lt_div (Real.rpow_pos_of_pos hS_pos _)).2 hS_pow_lt
  linarith

/-- For any `v ∈ (\ell^{(p_n)}(\mathbb{R}))^*`, the coordinate sequence `(v_n)_{n ∈ ℕ}` satisfies
`\sum_{n ∈ ℕ} |v_n|^{p_n^*} < ∞`. -/
theorem summable_abs_dualCoord_rpow_conjugate (v : StrongDual ℝ (VarExpSeq p)) :
    Summable (fun n : ℕ ↦ |dualCoord v n| ^ (p.conjugate n)) := by
  rcases eq_or_ne v 0 with rfl | hv
  · refine (summable_zero (α := ℝ)).congr fun n ↦ ?_
    rw [dualCoord_zero, abs_zero, Real.zero_rpow (p.conjugate.pos n).ne']
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
    let w : StrongDual ℝ (VarExpSeq p) := (‖v‖⁻¹ : ℝ) • v
    have hw_norm : ‖w‖ ≤ 1 := by
      dsimp [w]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hv_pos), inv_mul_cancel₀ hv_pos.ne']
    have hw_sum : Summable (fun n : ℕ ↦ |dualCoord w n| ^ (p.conjugate n)) :=
      summable_of_sum_le (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        (sum_abs_dualCoord_rpow_conjugate_le_one hw_norm)
    set M : ℝ := max (‖v‖ ^ p.conjugate.pMin) (‖v‖ ^ p.conjugate.pMax)
    refine Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      (fun n ↦ ?_) (hw_sum.mul_left M)
    have hvn : |dualCoord v n| = ‖v‖ * |dualCoord w n| := by
      dsimp [w]
      rw [dualCoord_smul, abs_mul, abs_of_pos (inv_pos.2 hv_pos),
        ← mul_assoc, mul_inv_cancel₀ hv_pos.ne', one_mul]
    rw [hvn, Real.mul_rpow hv_pos.le (abs_nonneg _)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (abs_nonneg _) _)
    rcases le_or_gt ‖v‖ 1 with hle1 | hgt1
    · exact le_trans (Real.rpow_le_rpow_of_exponent_ge hv_pos hle1 (p.conjugate.pMin_le n))
        (le_max_left _ _)
    · exact le_trans (Real.rpow_le_rpow_of_exponent_le hgt1.le (p.conjugate.le_pMax n))
        (le_max_right _ _)

/-- For any `v ∈ (\ell^{(p_n)}(\mathbb{R}))^*`, the componentwise inverse sequence
`u_n = \mathrm{sign}(v_n) |v_n|^{1 / (p_n - 1)}` satisfies `\sum_{n ∈ ℕ} |u_n|^{p_n} < ∞`
(Proposition 3.1, Equation (10a)). -/
theorem summable_jRhoBarInv_rpow (v : StrongDual ℝ (VarExpSeq p)) :
    Summable (fun n : ℕ ↦ |signedRpow (1 / (p n - 1)) (dualCoord v n)| ^ p n) := by
  refine (summable_abs_dualCoord_rpow_conjugate v).congr fun n ↦ ?_
  rw [abs_signedRpow (one_div_pos.2 (p.sub_one_pos n)),
    ← Real.rpow_mul (abs_nonneg _), one_div_mul_eq_div,
    ← conjExponent_def, ← VariableExponentSeq.conjugate_apply]

/-- **Proposition 3.1 (Equation (10a), lines 455–461)**:
The inverse map `(J_{\bar{\rho}_{(p_n)}})^{-1} : (\ell^{(p_n)}(\mathbb{R}))^* →`
`\ell^{(p_n)}(\mathbb{R})` defined componentwise by
`((J_{\bar{\rho}_{(p_n)}})^{-1}(v))_n = |v_n|^{1 / (p_n - 1)} \mathrm{sign}(v_n)`. -/
def jRhoBarInv (v : StrongDual ℝ (VarExpSeq p)) : VarExpSeq p :=
  ofSummable (fun n ↦ signedRpow (1 / (p n - 1)) (dualCoord v n)) (summable_jRhoBarInv_rpow v)

theorem jRhoBarInv_def (v : StrongDual ℝ (VarExpSeq p)) :
    jRhoBarInv v =
      ofSummable (fun n ↦ signedRpow (1 / (p n - 1)) (dualCoord v n))
        (summable_jRhoBarInv_rpow v) := by rfl

@[simp]
theorem jRhoBarInv_apply (v : StrongDual ℝ (VarExpSeq p)) (n : ℕ) :
    jRhoBarInv v n = signedRpow (1 / (p n - 1)) (v (single n 1)) := by
  rw [jRhoBarInv_def, ofSummable_apply, dualCoord_apply]

/-- Componentwise formula for `(J_{\bar{\rho}_{(p_n)}})^{-1}(v)` written as
`|v_n|^{1 / (p_n - 1)} \mathrm{sign}(v_n)`, matching Equation (10a) (line 460). -/
theorem jRhoBarInv_apply_abs_mul_realSign (v : StrongDual ℝ (VarExpSeq p)) (n : ℕ) :
    jRhoBarInv v n = |v (single n 1)| ^ (1 / (p n - 1)) * realSign (v (single n 1)) := by
  rw [jRhoBarInv_apply, signedRpow_eq_abs_rpow_mul_realSign]

@[simp]
theorem jRhoBarInv_zero : jRhoBarInv (0 : StrongDual ℝ (VarExpSeq p)) = 0 := by
  refine DFunLike.ext _ _ fun n ↦ ?_; simp

@[simp]
theorem jRhoBarInv_neg (v : StrongDual ℝ (VarExpSeq p)) : jRhoBarInv (-v) = -jRhoBarInv v := by
  refine DFunLike.ext _ _ fun n ↦ ?_; simp

/-- The `N`-term coordinate truncation `\sum_{n < N} x_n e_n ∈ \ell^{(p_n)}(\mathbb{R})` of a
sequence `x ∈ \ell^{(p_n)}(\mathbb{R})`. -/
def truncSeq (x : VarExpSeq p) (N : ℕ) : VarExpSeq p :=
  ∑ n ∈ Finset.range N, single n (x n)

@[simp]
theorem truncSeq_apply (x : VarExpSeq p) (N n : ℕ) :
    truncSeq x N n = if n < N then x n else 0 := by
  simpa only [truncSeq, Finset.mem_range] using sum_single_apply (Finset.range N) x n

/-- Finite-support norm approximation in `\ell^{(p_n)}(\mathbb{R})`: the coordinate truncations
`truncSeq x N` converge in norm to `x` as `N → ∞`. -/
theorem tendsto_truncSeq (x : VarExpSeq p) : Tendsto (truncSeq x) atTop (𝓝 x) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hr : 0 < ε / 2 := half_pos hε
  have hsum : Summable (fun n : ℕ ↦ |x n / (ε / 2)| ^ p n) := by
    have hsmul := (memLargeModularSeq_iff_summable_rpow (((ε / 2)⁻¹ : ℝ) • (x : ℕ → ℝ))).1
      (x.memLargeModularSeq.smul (ε / 2)⁻¹)
    simpa only [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul] using hsmul
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 hsum.tendsto_sum_tsum_nat 1 zero_lt_one
  refine ⟨N₀, fun N hN ↦ ?_⟩
  rw [dist_comm, dist_eq_norm]
  have htail : seqModularRho p (fun n ↦ (x - truncSeq x N) n / (ε / 2)) ≤ 1 := by
    have hfun : (fun n : ℕ ↦ |(x - truncSeq x N) n / (ε / 2)| ^ p n) =
        fun n : ℕ ↦ |x n / (ε / 2)| ^ p n -
          if n ∈ Finset.range N then |x n / (ε / 2)| ^ p n else 0 := by
      ext n; rw [LargeModularSeq.coe_sub, truncSeq_apply]
      by_cases hn : n < N
      · simp [hn, Finset.mem_range.2 hn, Real.zero_rpow (p.pos n).ne']
      · have hnotmem : n ∉ Finset.range N := by simpa only [Finset.mem_range] using hn
        simp [hn, hnotmem]
    have hsum_fin : Summable (fun n : ℕ ↦
        if n ∈ Finset.range N then |x n / (ε / 2)| ^ p n else 0) :=
      summable_of_ne_finset_zero (s := Finset.range N) fun n hn ↦
        ite_eq_right_iff.2 fun h ↦ absurd h hn
    rw [seqModularRho_def, hfun, hsum.tsum_sub hsum_fin,
      tsum_eq_sum (s := Finset.range N) (fun n hn ↦ ite_eq_right_iff.2 fun h ↦ absurd h hn)]
    have hfin_eq : (∑ n ∈ Finset.range N,
        if n ∈ Finset.range N then |x n / (ε / 2)| ^ p n else 0) =
        ∑ n ∈ Finset.range N, |x n / (ε / 2)| ^ p n :=
      Finset.sum_congr rfl fun n hn ↦ ite_eq_left_iff.2 fun h ↦ absurd hn h
    rw [hfin_eq]
    have hdist := hN₀ N hN
    rw [Real.dist_eq, abs_lt] at hdist
    linarith
  exact lt_of_le_of_lt ((norm_le_iff_seqModularRho_le_one hr (x - truncSeq x N)).2 htail)
    (half_lt_self hε)

/-- Two continuous linear functionals on `\ell^{(p_n)}(\mathbb{R})` that agree on every standard
unit basis vector `single n 1` are equal. -/
theorem strongDual_ext_single {v₁ v₂ : StrongDual ℝ (VarExpSeq p)}
    (h : ∀ n : ℕ, v₁ (single n 1) = v₂ (single n 1)) : v₁ = v₂ := by
  ext x
  have ht1 : Tendsto (fun N : ℕ ↦ v₁ (truncSeq x N)) atTop (𝓝 (v₁ x)) :=
    (v₁.continuous.tendsto x).comp (tendsto_truncSeq x)
  have ht2 : Tendsto (fun N : ℕ ↦ v₂ (truncSeq x N)) atTop (𝓝 (v₂ x)) :=
    (v₂.continuous.tendsto x).comp (tendsto_truncSeq x)
  have heq : (fun N : ℕ ↦ v₁ (truncSeq x N)) = fun N : ℕ ↦ v₂ (truncSeq x N) := by
    ext N; dsimp [truncSeq]; rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [apply_single_eq_mul_dualCoord, apply_single_eq_mul_dualCoord,
      dualCoord_apply, dualCoord_apply, h n]
  rw [heq] at ht1
  exact tendsto_nhds_unique ht1 ht2

/-- **Proposition 3.1, Left Inverse (`\label{alg_modular_gd}`, lines 455–469)**:
For every `x ∈ \ell^{(p_n)}(\mathbb{R})`,
`(J_{\bar{\rho}_{(p_n)}})^{-1}(J_{\bar{\rho}_{(p_n)}}(x)) = x`. -/
@[simp]
theorem jRhoBarInv_jRhoBarCLM (x : VarExpSeq p) : jRhoBarInv (jRhoBarCLM x) = x := by
  refine DFunLike.ext _ _ fun n ↦ ?_
  rw [jRhoBarInv_apply, jRhoBarCLM_apply_single, mul_one,
    signedRpow_inv_sub_one_comp (p.one_lt n)]

/-- **Proposition 3.1, Right Inverse (`\label{alg_modular_gd}`, lines 455–469)**:
For every `v ∈ (\ell^{(p_n)}(\mathbb{R}))^*`,
`J_{\bar{\rho}_{(p_n)}}((J_{\bar{\rho}_{(p_n)}})^{-1}(v)) = v`. -/
@[simp]
theorem jRhoBarCLM_jRhoBarInv (v : StrongDual ℝ (VarExpSeq p)) :
    jRhoBarCLM (jRhoBarInv v) = v := by
  refine strongDual_ext_single fun n ↦ ?_
  rw [jRhoBarCLM_apply_single, mul_one, jRhoBarInv_apply,
    signedRpow_sub_one_comp_inv (p.one_lt n)]

theorem jRhoBarCLM_leftInverse :
    Function.LeftInverse (jRhoBarInv (p := p)) (jRhoBarCLM (p := p)) :=
  jRhoBarInv_jRhoBarCLM

theorem jRhoBarCLM_rightInverse :
    Function.RightInverse (jRhoBarInv (p := p)) (jRhoBarCLM (p := p)) :=
  jRhoBarCLM_jRhoBarInv

theorem jRhoBarCLM_injective : Function.Injective (jRhoBarCLM (p := p)) :=
  jRhoBarCLM_leftInverse.injective

theorem jRhoBarCLM_surjective : Function.Surjective (jRhoBarCLM (p := p)) :=
  jRhoBarCLM_rightInverse.surjective

/-- **Proposition 3.1 (Bijectivity of `J_{\bar{\rho}_{(p_n)}}`, lines 455–469)**:
The modular derivative operator `J_{\bar{\rho}_{(p_n)}} : \ell^{(p_n)}(\mathbb{R}) →`
`(\ell^{(p_n)}(\mathbb{R}))^*` is a bijection with inverse `jRhoBarInv`. -/
theorem jRhoBarCLM_bijective : Function.Bijective (jRhoBarCLM (p := p)) :=
  ⟨jRhoBarCLM_injective, jRhoBarCLM_surjective⟩

theorem jRhoBarInv_bijective : Function.Bijective (jRhoBarInv (p := p)) :=
  ⟨jRhoBarCLM_rightInverse.injective, jRhoBarCLM_leftInverse.surjective⟩

end VarExpSeq

/-! ### Algorithm 1: Modular-Based Gradient Descent and Variational Subproblem -/

section Algorithm1

variable (p : VariableExponentSeq) (gradF : VarExpSeq p → StrongDual ℝ (VarExpSeq p))

/-- **Algorithm 1 (`\label{alg_modular_gd}`, `\label{eq:GD_var}`, lines 430–452 & 474–478)**:
One step of the modular-based gradient descent scheme in `\ell^{(p_n)}(\mathbb{R})`,
`x^{k+1} = (J_{\bar{\rho}_{(p_n)}})^{-1}(J_{\bar{\rho}_{(p_n)}}(x^k) - μ_k ∇f(x^k))`. -/
def modularGDStep (μ : ℝ) (x : VarExpSeq p) : VarExpSeq p :=
  VarExpSeq.jRhoBarInv (VarExpSeq.jRhoBarCLM x - μ • gradF x)

theorem modularGDStep_def (μ : ℝ) (x : VarExpSeq p) :
    modularGDStep p gradF μ x =
      VarExpSeq.jRhoBarInv (VarExpSeq.jRhoBarCLM x - μ • gradF x) := by rfl

@[simp]
theorem modularGDStep_apply (μ : ℝ) (x : VarExpSeq p) :
    modularGDStep p gradF μ x =
      VarExpSeq.jRhoBarInv (VarExpSeq.jRhoBarCLM x - μ • gradF x) := by rfl

/-- The sequence of iterates `(x^k)_{k ∈ ℕ}` generated by Algorithm 1
(`\label{alg_modular_gd}`, lines 430–452). -/
def modularGDIter (μ : ℕ → ℝ) (x₀ : VarExpSeq p) : ℕ → VarExpSeq p
  | 0 => x₀
  | k + 1 => modularGDStep p gradF (μ k) (modularGDIter μ x₀ k)

@[simp]
theorem modularGDIter_zero (μ : ℕ → ℝ) (x₀ : VarExpSeq p) :
    modularGDIter p gradF μ x₀ 0 = x₀ := by rfl

@[simp]
theorem modularGDIter_succ (μ : ℕ → ℝ) (x₀ : VarExpSeq p) (k : ℕ) :
    modularGDIter p gradF μ x₀ (k + 1) =
      modularGDStep p gradF (μ k) (modularGDIter p gradF μ x₀ k) := by rfl

/-- **Equation (10) (`\label{eq:GD_var}`, line 445)**:
Componentwise coordinate formula for the modular-based gradient descent step in terms of
`signedRpow`. -/
theorem modularGDStep_coord (μ : ℝ) (x : VarExpSeq p) (n : ℕ) :
    modularGDStep p gradF μ x n =
      signedRpow (1 / (p n - 1))
        (signedRpow (p n - 1) (x n) - μ * gradF x (VarExpSeq.single n 1)) := by
  rw [modularGDStep_def, VarExpSeq.jRhoBarInv_apply, sub_apply,
    smul_apply, smul_eq_mul, VarExpSeq.jRhoBarCLM_apply_single, mul_one]

/-- **Equation (10) (`\label{eq:GD_var}`, line 445)**:
Componentwise coordinate formula for Algorithm 1 written explicitly as
`|J_{\bar{\rho}_{(p_n)}}(x^k)_n - μ_k ∇f(x^k)_n|^{1/(p_n - 1)}`
`\cdot \mathrm{sign}(J_{\bar{\rho}_{(p_n)}}(x^k)_n - μ_k ∇f(x^k)_n)`. -/
theorem modularGDStep_coord_abs_mul_realSign (μ : ℝ) (x : VarExpSeq p) (n : ℕ) :
    modularGDStep p gradF μ x n =
      |signedRpow (p n - 1) (x n) - μ * gradF x (VarExpSeq.single n 1)| ^ (1 / (p n - 1)) *
        realSign (signedRpow (p n - 1) (x n) - μ * gradF x (VarExpSeq.single n 1)) := by
  rw [modularGDStep_coord, signedRpow_eq_abs_rpow_mul_realSign]

/-- Dual representation of the modular-based gradient descent update:
`J_{\bar{\rho}_{(p_n)}}(x^{k+1}) = J_{\bar{\rho}_{(p_n)}}(x^k) - μ_k ∇f(x^k)`. -/
theorem jRhoBarCLM_modularGDStep (μ : ℝ) (x : VarExpSeq p) :
    VarExpSeq.jRhoBarCLM (modularGDStep p gradF μ x) =
      VarExpSeq.jRhoBarCLM x - μ • gradF x := by
  rw [modularGDStep_def, VarExpSeq.jRhoBarCLM_jRhoBarInv]

/-- Dual difference identity for Algorithm 1:
`J_{\bar{\rho}_{(p_n)}}(x^k) - J_{\bar{\rho}_{(p_n)}}(x^{k+1}) = μ_k ∇f(x^k)`. -/
theorem jRhoBarCLM_sub_jRhoBarCLM_modularGDStep (μ : ℝ) (x : VarExpSeq p) :
    VarExpSeq.jRhoBarCLM x - VarExpSeq.jRhoBarCLM (modularGDStep p gradF μ x) = μ • gradF x := by
  rw [jRhoBarCLM_modularGDStep, sub_sub_cancel]

/-- **Stationary-Point Consequence of Proposition 3.1 (Section 3, line 478)**:
Whenever `∇f(x^k) = 0`, Algorithm 1 produces the stationary point `x^{k+1} = x^k`. -/
theorem modularGDStep_eq_self_of_grad_eq_zero (μ : ℝ) (x : VarExpSeq p) (hgrad : gradF x = 0) :
    modularGDStep p gradF μ x = x := by
  rw [modularGDStep_def, hgrad, smul_zero, sub_zero, VarExpSeq.jRhoBarInv_jRhoBarCLM]

/-- Exact stationary-point equivalence for Algorithm 1 when `μ ≠ 0`:
`x^{k+1} = x^k ↔ ∇f(x^k) = 0`. -/
theorem modularGDStep_eq_self_iff {μ : ℝ} (hμ : μ ≠ 0) (x : VarExpSeq p) :
    modularGDStep p gradF μ x = x ↔ gradF x = 0 := by
  refine ⟨fun hstep ↦ ?_, modularGDStep_eq_self_of_grad_eq_zero p gradF μ x⟩
  have hdual := jRhoBarCLM_sub_jRhoBarCLM_modularGDStep p gradF μ x
  rw [hstep, sub_self] at hdual
  exact (smul_eq_zero.1 hdual.symm).resolve_left hμ

/-- The per-iteration variational objective minimized by Algorithm 1 (Section 3, line 427):
`u ↦ \bar{\rho}_{(p_n)}(u) - \langle J_{\bar{\rho}_{(p_n)}}(x^k), u \rangle`
`+ μ_k \langle ∇f(x^k), u \rangle`. -/
def modularGDVariationalObj (μ : ℝ) (x u : VarExpSeq p) : ℝ :=
  seqModularRhoBar p u - VarExpSeq.jRhoBarCLM x u + μ * gradF x u

theorem modularGDVariationalObj_def (μ : ℝ) (x u : VarExpSeq p) :
    modularGDVariationalObj p gradF μ x u =
      seqModularRhoBar p u - VarExpSeq.jRhoBarCLM x u + μ * gradF x u := by rfl

@[simp]
theorem modularGDVariationalObj_apply (μ : ℝ) (x u : VarExpSeq p) :
    modularGDVariationalObj p gradF μ x u =
      seqModularRhoBar p u - VarExpSeq.jRhoBarCLM x u + μ * gradF x u := by rfl

end Algorithm1

/-- Strict Young inequality for distinct nonnegative numbers `a ≠ b` and `p > 1`:
`a ^ (p - 1) * b < \frac{p - 1}{p} a ^ p + \frac{1}{p} b ^ p`. -/
private lemma rpow_sub_one_mul_lt_young_of_ne {p a b : ℝ} (hp : 1 < p) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a ≠ b) :
    a ^ (p - 1) * b < ((p - 1) / p) * a ^ p + (1 / p) * b ^ p := by
  have hp_pos : 0 < p := lt_trans zero_lt_one hp
  have hp1_pos : 0 < p - 1 := sub_pos.2 hp
  let g : ℝ → ℝ := fun u ↦ (1 / p) * |u| ^ p
  have hg_deriv : ∀ u : ℝ, HasDerivAt g (signedRpow (p - 1) u) u := hasDerivAt_div_abs_rpow hp
  have hg_cont : Continuous g := Differentiable.continuous fun u ↦ (hg_deriv u).differentiableAt
  have ha_split : a ^ (p - 1) * a = ((p - 1) / p) * a ^ p + (1 / p) * a ^ p := by
    have hpow : a ^ (p - 1) * a = a ^ p := by
      rcases eq_or_lt_of_le ha with rfl | hapos
      · simp [Real.zero_rpow hp_pos.ne']
      · rw [← Real.rpow_add_one hapos.ne', sub_add_cancel]
    rw [hpow]; field_simp [hp_pos.ne']; ring
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · obtain ⟨c, ⟨hac, hcb⟩, hslope⟩ := exists_hasDerivAt_eq_slope g (signedRpow (p - 1)) hlt
      hg_cont.continuousOn (fun u _ ↦ hg_deriv u)
    have hc_pos : 0 < c := lt_of_le_of_lt ha hac
    have hc_eq : signedRpow (p - 1) c = c ^ (p - 1) := by
      rw [signedRpow_def, realSign_of_pos hc_pos, abs_of_pos hc_pos, one_mul]
    have ha_lt_c : a ^ (p - 1) < c ^ (p - 1) := Real.rpow_lt_rpow ha hac hp1_pos
    have h1 : signedRpow (p - 1) c * (b - a) = g b - g a :=
      (eq_div_iff (sub_pos.2 hlt).ne').1 hslope
    dsimp [g] at h1; rw [abs_of_nonneg hb, abs_of_nonneg ha, hc_eq] at h1
    have hmul : a ^ (p - 1) * (b - a) < (1 / p) * b ^ p - (1 / p) * a ^ p := by nlinarith
    linarith
  · obtain ⟨c, ⟨hbc, hca⟩, hslope⟩ := exists_hasDerivAt_eq_slope g (signedRpow (p - 1)) hgt
      hg_cont.continuousOn (fun u _ ↦ hg_deriv u)
    have hc_pos : 0 < c := lt_of_le_of_lt hb hbc
    have hc_eq : signedRpow (p - 1) c = c ^ (p - 1) := by
      rw [signedRpow_def, realSign_of_pos hc_pos, abs_of_pos hc_pos, one_mul]
    have hc_lt_a : c ^ (p - 1) < a ^ (p - 1) := Real.rpow_lt_rpow hc_pos.le hca hp1_pos
    have h1 : signedRpow (p - 1) c * (a - b) = g a - g b :=
      (eq_div_iff (sub_pos.2 hgt).ne').1 hslope
    dsimp [g] at h1; rw [abs_of_nonneg ha, abs_of_nonneg hb, hc_eq] at h1
    have hmul : (1 / p) * a ^ p - (1 / p) * b ^ p < a ^ (p - 1) * (a - b) := by nlinarith
    linarith

/-- Pointwise Bregman gap `\frac{p - 1}{p} |s|^p + \frac{1}{p} |t|^p - \mathrm{sign}(s)|s|^{p-1} t`
of the scalar potential `u ↦ \frac{1}{p} |u|^p`. -/
private def youngPointwiseGap (p s t : ℝ) : ℝ :=
  ((p - 1) / p) * |s| ^ p + (1 / p) * |t| ^ p - signedRpow (p - 1) s * t

private lemma youngPointwiseGap_nonneg {p : ℝ} (hp : 1 < p) (s t : ℝ) :
    0 ≤ youngPointwiseGap p s t := by
  dsimp [youngPointwiseGap]
  have h1 : signedRpow (p - 1) s * t ≤ |signedRpow (p - 1) s * t| := le_abs_self _
  have h2 : |signedRpow (p - 1) s * t| = |s| ^ (p - 1) * |t| := by
    rw [abs_mul, abs_signedRpow (sub_pos.2 hp)]
  linarith [rpow_sub_one_mul_le_young hp (abs_nonneg s) (abs_nonneg t)]

private lemma youngPointwiseGap_eq_zero_iff {p : ℝ} (hp : 1 < p) (s t : ℝ) :
    youngPointwiseGap p s t = 0 ↔ t = s := by
  have hp_pos : 0 < p := lt_trans zero_lt_one hp
  refine ⟨fun hzero ↦ ?_, ?_⟩
  · dsimp [youngPointwiseGap] at hzero
    have h1 : signedRpow (p - 1) s * t ≤ |s| ^ (p - 1) * |t| := by
      have := le_abs_self (signedRpow (p - 1) s * t)
      rwa [abs_mul, abs_signedRpow (sub_pos.2 hp)] at this
    have habs_eq : |s| = |t| := by
      by_contra hne
      linarith [rpow_sub_one_mul_lt_young_of_ne hp (abs_nonneg s) (abs_nonneg t) hne]
    rcases eq_or_ne s 0 with rfl | hs0
    · simp only [abs_zero, eq_comm, abs_eq_zero] at habs_eq; exact habs_eq
    · have hprod_eq : signedRpow (p - 1) s * t = |s| ^ p := by
        have hsplit : ((p - 1) / p) * |s| ^ p + (1 / p) * |s| ^ p = |s| ^ p := by
          field_simp [hp_pos.ne']; ring
        rw [← habs_eq] at hzero; linarith
      have hs_rpow_ne : signedRpow (p - 1) s ≠ 0 := by
        intro hsr
        have : |signedRpow (p - 1) s| = 0 := by rw [hsr, abs_zero]
        rw [abs_signedRpow (sub_pos.2 hp)] at this
        exact (Real.rpow_pos_of_pos (abs_pos.2 hs0) _).ne' this
      exact mul_left_cancel₀ hs_rpow_ne (hprod_eq.trans (signedRpow_mul_self hp s).symm)
  · rintro rfl
    dsimp [youngPointwiseGap]; rw [signedRpow_mul_self hp t]; field_simp [hp_pos.ne']; ring

private lemma summable_youngPointwiseGap {p : VariableExponentSeq} (w u : VarExpSeq p) :
    Summable (fun n : ℕ ↦ youngPointwiseGap (p n) (w n) (u n)) := by
  have hw_term : Summable (fun n : ℕ ↦ ((p n - 1) / p n) * |w n| ^ p n) :=
    Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (div_nonneg (p.sub_one_pos n).le (p.nonneg n))
        (Real.rpow_nonneg (abs_nonneg _) _))
      (fun n ↦ mul_le_of_le_one_left (Real.rpow_nonneg (abs_nonneg _) _)
        ((div_le_iff₀ (p.pos n)).2 (by linarith)))
      (VarExpSeq.summable_rpow w)
  exact (hw_term.add (VarExpSeq.summable_div_rpow u)).sub (VarExpSeq.summable_signedRpow_mul w u)

/-- Exact series representation of the Bregman divergence of `\bar{\rho}_{(p_n)}`:
`\bar{\rho}_{(p_n)}(u) - \bar{\rho}_{(p_n)}(w) - \langle J_{\bar{\rho}_{(p_n)}}(w), u - w \rangle`
`= \sum_{n ∈ ℕ} (\frac{p_n - 1}{p_n} |w_n|^{p_n} + \frac{1}{p_n} |u_n|^{p_n}`
`- \mathrm{sign}(w_n)|w_n|^{p_n - 1} u_n)`. -/
private lemma seqModularRhoBar_sub_jRhoBarCLM_eq_tsum {p : VariableExponentSeq}
    (w u : VarExpSeq p) :
    seqModularRhoBar p u - seqModularRhoBar p w - VarExpSeq.jRhoBarCLM w (u - w) =
      ∑' n : ℕ, youngPointwiseGap (p n) (w n) (u n) := by
  have hsub : VarExpSeq.jRhoBarCLM w (u - w) = VarExpSeq.jRhoBarCLM w u - seqModularRho p w := by
    rw [map_sub, VarExpSeq.jRhoBarCLM_apply_self]
  rw [hsub, seqModularRhoBar_def p u, seqModularRhoBar_def p w,
    VarExpSeq.jRhoBarCLM_apply w u, seqModularRho_def p w]
  have h1 := (VarExpSeq.summable_div_rpow u).tsum_sub (VarExpSeq.summable_div_rpow w)
  have h2 := (VarExpSeq.summable_signedRpow_mul w u).tsum_sub (VarExpSeq.summable_rpow w)
  have h3 := ((VarExpSeq.summable_div_rpow u).sub (VarExpSeq.summable_div_rpow w)).tsum_sub
    ((VarExpSeq.summable_signedRpow_mul w u).sub (VarExpSeq.summable_rpow w))
  rw [← h1, ← h2, ← h3]; congr 1; ext n
  dsimp [youngPointwiseGap]; field_simp [(p.pos n).ne']; ring

/-- Strict convexity / Bregman nonnegativity of `\bar{\rho}_{(p_n)}` on
`\ell^{(p_n)}(\mathbb{R})`: for all `w, u ∈ \ell^{(p_n)}(\mathbb{R})`,
`\bar{\rho}_{(p_n)}(w) + \langle J_{\bar{\rho}_{(p_n)}}(w), u - w \rangle`
`≤ \bar{\rho}_{(p_n)}(u)`. -/
theorem seqModularRhoBar_add_jRhoBarCLM_le (p : VariableExponentSeq) (w u : VarExpSeq p) :
    seqModularRhoBar p w + VarExpSeq.jRhoBarCLM w (u - w) ≤ seqModularRhoBar p u := by
  have htsum :
      0 ≤ seqModularRhoBar p u - seqModularRhoBar p w - VarExpSeq.jRhoBarCLM w (u - w) := by
    rw [seqModularRhoBar_sub_jRhoBarCLM_eq_tsum]
    exact tsum_nonneg fun n ↦ youngPointwiseGap_nonneg (p.one_lt n) (w n) (u n)
  linarith

/-- Strict Bregman positivity of `\bar{\rho}_{(p_n)}`: equality
`\bar{\rho}_{(p_n)}(w) + \langle J_{\bar{\rho}_{(p_n)}}(w), u - w \rangle = \bar{\rho}_{(p_n)}(u)`
holds if and only if `u = w`. -/
theorem seqModularRhoBar_add_jRhoBarCLM_eq_iff (p : VariableExponentSeq) (w u : VarExpSeq p) :
    seqModularRhoBar p w + VarExpSeq.jRhoBarCLM w (u - w) = seqModularRhoBar p u ↔ u = w := by
  have hrew : seqModularRhoBar p w + VarExpSeq.jRhoBarCLM w (u - w) = seqModularRhoBar p u ↔
      seqModularRhoBar p u - seqModularRhoBar p w - VarExpSeq.jRhoBarCLM w (u - w) = 0 :=
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hrew, seqModularRhoBar_sub_jRhoBarCLM_eq_tsum]
  refine ⟨fun htsum ↦ DFunLike.ext _ _ fun n ↦ ?_, ?_⟩
  · have hnonneg : ∀ m : ℕ, 0 ≤ youngPointwiseGap (p m) (w m) (u m) :=
      fun m ↦ youngPointwiseGap_nonneg (p.one_lt m) (w m) (u m)
    have hle := (summable_youngPointwiseGap w u).le_tsum n (fun m _ ↦ hnonneg m)
    exact (youngPointwiseGap_eq_zero_iff (p.one_lt n) (w n) (u n)).1
      (le_antisymm (hle.trans htsum.le) (hnonneg n))
  · rintro rfl
    have hfun : (fun n : ℕ ↦ youngPointwiseGap (p n) (u n) (u n)) = fun _ ↦ 0 :=
      funext fun n ↦ (youngPointwiseGap_eq_zero_iff (p.one_lt n) (u n) (u n)).2 rfl
    rw [hfun, tsum_zero]

/-- Exact Bregman decomposition of the Algorithm 1 variational objective (Section 3, line 427):
for `w = modularGDStep p gradF μ x` and any `u ∈ \ell^{(p_n)}(\mathbb{R})`,
`modularGDVariationalObj p gradF μ x u - modularGDVariationalObj p gradF μ x w =`
`\bar{\rho}_{(p_n)}(u) - \bar{\rho}_{(p_n)}(w) - \langle J_{\bar{\rho}_{(p_n)}}(w), u - w \rangle`.
-/
theorem modularGDVariationalObj_sub_step (p : VariableExponentSeq)
    (gradF : VarExpSeq p → StrongDual ℝ (VarExpSeq p)) (μ : ℝ) (x u : VarExpSeq p) :
    modularGDVariationalObj p gradF μ x u -
        modularGDVariationalObj p gradF μ x (modularGDStep p gradF μ x) =
      seqModularRhoBar p u - seqModularRhoBar p (modularGDStep p gradF μ x) -
        VarExpSeq.jRhoBarCLM (modularGDStep p gradF μ x) (u - modularGDStep p gradF μ x) := by
  rw [modularGDVariationalObj_apply, modularGDVariationalObj_apply,
    jRhoBarCLM_modularGDStep p gradF μ x, sub_apply, smul_apply, map_sub, map_sub, smul_eq_mul]
  ring

/-- **Variational Optimality of Algorithm 1 (Section 3, line 427)**:
The modular-based gradient descent update `x^{k+1} = modularGDStep p gradF μ x^k` minimizes the
per-iteration variational subproblem
`u ↦ \bar{\rho}_{(p_n)}(u) - \langle J_{\bar{\rho}_{(p_n)}}(x^k), u \rangle`
`+ μ_k \langle ∇f(x^k), u \rangle` over `\ell^{(p_n)}(\mathbb{R})`. -/
theorem modularGDVariationalObj_le (p : VariableExponentSeq)
    (gradF : VarExpSeq p → StrongDual ℝ (VarExpSeq p)) (μ : ℝ) (x u : VarExpSeq p) :
    modularGDVariationalObj p gradF μ x (modularGDStep p gradF μ x) ≤
      modularGDVariationalObj p gradF μ x u := by
  have hdiff := modularGDVariationalObj_sub_step p gradF μ x u
  have hge := seqModularRhoBar_add_jRhoBarCLM_le p (modularGDStep p gradF μ x) u
  linarith

/-- **Uniqueness of the Variational Minimizer of Algorithm 1 (Section 3, line 427)**:
`u ∈ \ell^{(p_n)}(\mathbb{R})` attains the minimum value of `modularGDVariationalObj p gradF μ x`
if and only if `u = modularGDStep p gradF μ x`. -/
theorem modularGDVariationalObj_eq_iff (p : VariableExponentSeq)
    (gradF : VarExpSeq p → StrongDual ℝ (VarExpSeq p)) (μ : ℝ) (x u : VarExpSeq p) :
    modularGDVariationalObj p gradF μ x u =
        modularGDVariationalObj p gradF μ x (modularGDStep p gradF μ x) ↔
      u = modularGDStep p gradF μ x := by
  have hdiff := modularGDVariationalObj_sub_step p gradF μ x u
  rw [← seqModularRhoBar_add_jRhoBarCLM_eq_iff p (modularGDStep p gradF μ x) u]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

theorem isMinOn_modularGDVariationalObj (p : VariableExponentSeq)
    (gradF : VarExpSeq p → StrongDual ℝ (VarExpSeq p)) (μ : ℝ) (x : VarExpSeq p) :
    IsMinOn (modularGDVariationalObj p gradF μ x) Set.univ (modularGDStep p gradF μ x) :=
  fun u _ ↦ modularGDVariationalObj_le p gradF μ x u

/-! ### Assumptions A.1 & A.2 and Proposition 3.2: Convergence Rate of Algorithm 1 -/

/-- **Assumption A.1 (`\label{assump1}`, Section 3, line 396)**:
`∇f : \ell^{(p_n)}(\mathbb{R}) → (\ell^{(p_n)}(\mathbb{R}))^*` is `(\mathtt{p} - 1)`-Hölder
continuous with exponent `1 < \mathtt{p} ≤ 2` and constant `K > 0`. -/
def IsHolderContinuousGrad (p : VariableExponentSeq)
    (gradF : VarExpSeq p → StrongDual ℝ (VarExpSeq p)) (pHolder K : ℝ) : Prop :=
  1 < pHolder ∧ pHolder ≤ 2 ∧ 0 < K ∧
    ∀ u v : VarExpSeq p, ‖gradF u - gradF v‖ ≤ K * ‖u - v‖ ^ (pHolder - 1)

theorem isHolderContinuousGrad_def (p : VariableExponentSeq)
    (gradF : VarExpSeq p → StrongDual ℝ (VarExpSeq p)) (pHolder K : ℝ) :
    IsHolderContinuousGrad p gradF pHolder K =
      (1 < pHolder ∧ pHolder ≤ 2 ∧ 0 < K ∧
        ∀ u v : VarExpSeq p, ‖gradF u - gradF v‖ ≤ K * ‖u - v‖ ^ (pHolder - 1)) := by rfl

@[simp]
theorem isHolderContinuousGrad_iff (p : VariableExponentSeq)
    (gradF : VarExpSeq p → StrongDual ℝ (VarExpSeq p)) (pHolder K : ℝ) :
    IsHolderContinuousGrad p gradF pHolder K ↔
      1 < pHolder ∧ pHolder ≤ 2 ∧ 0 < K ∧
        ∀ u v : VarExpSeq p, ‖gradF u - gradF v‖ ≤ K * ‖u - v‖ ^ (pHolder - 1) := by rfl

/-- **Assumption A.2 (`\label{assump2}`, `\label{eq:SGD_mod_based_it}`, Section 3, lines 397–402)**:
Modular coercivity of `J_{\bar{\rho}_{(p_n)}}` with exponent `\mathtt{p}` and constant `c > 0`:
for all `u, v ∈ \ell^{(p_n)}(\mathbb{R})`,
`\langle J_{\bar{\rho}_{(p_n)}}(u) - J_{\bar{\rho}_{(p_n)}}(v), u - v \rangle ≥`
`c \max \{ ‖u - v‖_{\ell^{(p_n)}}^{\mathtt{p}},`
`‖J_{\bar{\rho}_{(p_n)}}(u) - J_{\bar{\rho}_{(p_n)}}(v)\|_{(\ell^{(p_n)})^*}^{\mathtt{p}^*} \}`. -/
def IsModularCoercive (p : VariableExponentSeq) (pHolder c : ℝ) : Prop :=
  0 < c ∧ ∀ u v : VarExpSeq p,
    (VarExpSeq.jRhoBarCLM u - VarExpSeq.jRhoBarCLM v) (u - v) ≥
      c * max (‖u - v‖ ^ pHolder)
        (‖VarExpSeq.jRhoBarCLM u - VarExpSeq.jRhoBarCLM v‖ ^ conjExponent pHolder)

theorem isModularCoercive_def (p : VariableExponentSeq) (pHolder c : ℝ) :
    IsModularCoercive p pHolder c =
      (0 < c ∧ ∀ u v : VarExpSeq p,
        (VarExpSeq.jRhoBarCLM u - VarExpSeq.jRhoBarCLM v) (u - v) ≥
          c * max (‖u - v‖ ^ pHolder)
            (‖VarExpSeq.jRhoBarCLM u - VarExpSeq.jRhoBarCLM v‖ ^ conjExponent pHolder)) := by rfl

@[simp]
theorem isModularCoercive_iff (p : VariableExponentSeq) (pHolder c : ℝ) :
    IsModularCoercive p pHolder c ↔
      0 < c ∧ ∀ u v : VarExpSeq p,
        (VarExpSeq.jRhoBarCLM u - VarExpSeq.jRhoBarCLM v) (u - v) ≥
          c * max (‖u - v‖ ^ pHolder)
            (‖VarExpSeq.jRhoBarCLM u - VarExpSeq.jRhoBarCLM v‖ ^ conjExponent pHolder) := by rfl

/-- Primal norm coercivity consequence of Assumption A.2. -/
theorem IsModularCoercive.norm_rpow_le {p : VariableExponentSeq} {pHolder c : ℝ}
    (hA2 : IsModularCoercive p pHolder c) (u v : VarExpSeq p) :
    c * ‖u - v‖ ^ pHolder ≤ (VarExpSeq.jRhoBarCLM u - VarExpSeq.jRhoBarCLM v) (u - v) :=
  le_trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hA2.1.le) (hA2.2 u v)

/-- Dual norm coercivity consequence of Assumption A.2. -/
theorem IsModularCoercive.dual_norm_rpow_le {p : VariableExponentSeq} {pHolder c : ℝ}
    (hA2 : IsModularCoercive p pHolder c) (u v : VarExpSeq p) :
    c * ‖VarExpSeq.jRhoBarCLM u - VarExpSeq.jRhoBarCLM v‖ ^ conjExponent pHolder ≤
      (VarExpSeq.jRhoBarCLM u - VarExpSeq.jRhoBarCLM v) (u - v) :=
  le_trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hA2.1.le) (hA2.2 u v)

/-- **Algorithm 1 Step-Size Admissibility Condition (`\label{alg_modular_gd}`, line 438)**:
`0 < \bar{μ} ≤ μ_k ≤ \frac{\mathtt{p} c (1 - δ)}{K}` with `0 < δ < 1` for all `k ≥ 0`. -/
def IsAdmissibleModularGDStepSize (pHolder c K μBar δ : ℝ) (μ : ℕ → ℝ) : Prop :=
  0 < μBar ∧ 0 < δ ∧ δ < 1 ∧ ∀ k : ℕ, μBar ≤ μ k ∧ μ k ≤ pHolder * c * (1 - δ) / K

theorem isAdmissibleModularGDStepSize_def (pHolder c K μBar δ : ℝ) (μ : ℕ → ℝ) :
    IsAdmissibleModularGDStepSize pHolder c K μBar δ μ =
      (0 < μBar ∧ 0 < δ ∧ δ < 1 ∧ ∀ k : ℕ, μBar ≤ μ k ∧ μ k ≤ pHolder * c * (1 - δ) / K) := by rfl

@[simp]
theorem isAdmissibleModularGDStepSize_iff (pHolder c K μBar δ : ℝ) (μ : ℕ → ℝ) :
    IsAdmissibleModularGDStepSize pHolder c K μBar δ μ ↔
      0 < μBar ∧ 0 < δ ∧ δ < 1 ∧ ∀ k : ℕ, μBar ≤ μ k ∧ μ k ≤ pHolder * c * (1 - δ) / K := by rfl

theorem IsAdmissibleModularGDStepSize.step_pos {pHolder c K μBar δ : ℝ} {μ : ℕ → ℝ}
    (hμ : IsAdmissibleModularGDStepSize pHolder c K μBar δ μ) (k : ℕ) : 0 < μ k :=
  lt_of_lt_of_le hμ.1 (hμ.2.2.2 k).1

/-- First-order convexity lower bound for a convex Gateaux-differentiable objective
`f : \ell^{(p_n)}(\mathbb{R}) → \mathbb{R}`:
`f(x) + \langle ∇f(x), y - x \rangle ≤ f(y)`. -/
theorem convex_first_order_lower_bound {p : VariableExponentSeq}
    {f : VarExpSeq p → ℝ} {gradF : VarExpSeq p → StrongDual ℝ (VarExpSeq p)}
    (hconv : ConvexOn ℝ Set.univ f)
    (hderiv : ∀ x h : VarExpSeq p, HasDerivAt (fun t : ℝ ↦ f (x + t • h)) (gradF x h) 0)
    (x y : VarExpSeq p) :
    f x + gradF x (y - x) ≤ f y := by
  let g : ℝ → ℝ := fun t ↦ f (x + t • (y - x))
  have hg0 : g 0 = f x := by simp [g]
  have htend : Tendsto (slope g 0) (𝓝[>] (0 : ℝ)) (𝓝 (gradF x (y - x))) :=
    (hasDerivAt_iff_tendsto_slope.1 (hderiv x (y - x))).mono_left (nhdsGT_le_nhdsNE 0)
  have hbound : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), slope g 0 t ≤ f y - f x := by
    refine Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ ?_
    have hcomb : (1 - t) • x + t • y = x + t • (y - x) := by
      rw [sub_smul, one_smul, smul_sub]; abel
    have hcvx := hconv.2 (mem_univ x) (mem_univ y) (sub_nonneg.2 ht.2.le) ht.1.le
      (sub_add_cancel 1 t)
    rw [hcomb] at hcvx; simp only [smul_eq_mul] at hcvx
    rw [slope_def_field, hg0, sub_zero, div_le_iff₀ ht.1]; dsimp [g]; linarith
  linarith [le_of_tendsto htend hbound]

/-- `(\mathtt{p} - 1)`-Hölder descent upper bound under Assumption A.1:
for all `u, v ∈ \ell^{(p_n)}(\mathbb{R})`,
`f(v) - f(u) ≤ \langle ∇f(u), v - u \rangle + \frac{K}{\mathtt{p}} ‖v - u‖^{\mathtt{p}}`. -/
theorem holder_descent_upper_bound {p : VariableExponentSeq}
    {f : VarExpSeq p → ℝ} {gradF : VarExpSeq p → StrongDual ℝ (VarExpSeq p)}
    {pHolder K : ℝ} (hA1 : IsHolderContinuousGrad p gradF pHolder K)
    (hderiv : ∀ x h : VarExpSeq p, HasDerivAt (fun t : ℝ ↦ f (x + t • h)) (gradF x h) 0)
    (u v : VarExpSeq p) :
    f v - f u ≤ gradF u (v - u) + (K / pHolder) * ‖v - u‖ ^ pHolder := by
  have hpHolder : 1 < pHolder := hA1.1
  let h : VarExpSeq p := v - u
  let φ : ℝ → ℝ := fun t ↦ f (u + t • h) - t * gradF u h
  let φ' : ℝ → ℝ := fun t ↦ gradF (u + t • h) h - gradF u h
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (φ' t) t := by
    intro t
    have hline : HasDerivAt (fun τ : ℝ ↦ f (u + τ • h)) (gradF (u + t • h) h) t := by
      have h0 : HasDerivAt (fun s : ℝ ↦ f ((u + t • h) + s • h))
          (gradF (u + t • h) h) (t - t) := by
        simpa only [sub_self] using hderiv (u + t • h) h
      have hsub : HasDerivAt (fun τ : ℝ ↦ τ - t) 1 t := (hasDerivAt_id' t).sub_const t
      have hcomp := HasDerivAt.comp (h := fun τ : ℝ ↦ τ - t) t h0 hsub
      have hfun : ((fun s : ℝ ↦ f ((u + t • h) + s • h)) ∘ fun τ : ℝ ↦ τ - t) =
          fun τ : ℝ ↦ f (u + τ • h) := by
        ext τ; dsimp; congr 1; rw [add_assoc, ← add_smul, add_sub_cancel]
      rwa [hfun, mul_one] at hcomp
    exact hline.sub (by simpa only [one_mul] using (hasDerivAt_id' t).mul_const (gradF u h))
  let ψ : ℝ → ℝ := fun t ↦ (K * ‖h‖ ^ pHolder) * ((1 / pHolder) * |t| ^ pHolder)
  let ψ' : ℝ → ℝ := fun t ↦ (K * ‖h‖ ^ pHolder) * signedRpow (pHolder - 1) t
  have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ (ψ' t) t :=
    fun t ↦ (hasDerivAt_div_abs_rpow hpHolder t).const_mul (K * ‖h‖ ^ pHolder)
  let Φ : ℝ → ℝ := fun t ↦ φ t - ψ t
  let Φ' : ℝ → ℝ := fun t ↦ φ' t - ψ' t
  have hΦ_deriv : ∀ t : ℝ, HasDerivAt Φ (Φ' t) t := fun t ↦ (hφ_deriv t).sub (hψ_deriv t)
  have hΦ_cont : Continuous Φ := Differentiable.continuous fun t ↦ (hΦ_deriv t).differentiableAt
  obtain ⟨c, ⟨hc0, hc1⟩, hslope⟩ :=
    exists_hasDerivAt_eq_slope Φ Φ' zero_lt_one hΦ_cont.continuousOn (fun t _ ↦ hΦ_deriv t)
  have hΦ'_le : Φ' c ≤ 0 := by
    dsimp [Φ', φ', ψ']
    have hdiff : gradF (u + c • h) h - gradF u h ≤ ‖gradF (u + c • h) - gradF u‖ * ‖h‖ := by
      change (gradF (u + c • h) - gradF u) h ≤ _
      exact le_trans (le_abs_self _)
        (by simpa only [Real.norm_eq_abs] using (gradF (u + c • h) - gradF u).le_opNorm h)
    have hbound := mul_le_mul_of_nonneg_right (hA1.2.2.2 (u + c • h) u) (norm_nonneg h)
    rw [add_sub_cancel_left] at hbound
    have hnorm_ch : ‖c • h‖ ^ (pHolder - 1) * ‖h‖ = c ^ (pHolder - 1) * ‖h‖ ^ pHolder := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc0,
        Real.mul_rpow hc0.le (norm_nonneg h), mul_assoc]
      congr 1
      rcases eq_or_lt_of_le (norm_nonneg h) with hh0 | hh_pos
      · rw [← hh0, Real.zero_rpow (lt_trans zero_lt_one hpHolder).ne', mul_zero]
      · rw [← Real.rpow_add_one hh_pos.ne', sub_add_cancel]
    have hsign_c : signedRpow (pHolder - 1) c = c ^ (pHolder - 1) := by
      rw [signedRpow_def, realSign_of_pos hc0, abs_of_pos hc0, one_mul]
    have hholder : ‖gradF (u + c • h) - gradF u‖ * ‖h‖ ≤
        (K * ‖h‖ ^ pHolder) * signedRpow (pHolder - 1) c := by
      calc ‖gradF (u + c • h) - gradF u‖ * ‖h‖ ≤ K * (‖c • h‖ ^ (pHolder - 1) * ‖h‖) := by linarith
        _ = (K * ‖h‖ ^ pHolder) * signedRpow (pHolder - 1) c := by rw [hnorm_ch, hsign_c]; ring
    linarith
  have hΦ1_le : Φ 1 ≤ Φ 0 := by rw [sub_zero, div_one] at hslope; linarith
  have hΦ0 : Φ 0 = f u := by
    dsimp [Φ, φ, ψ]; simp [Real.zero_rpow (lt_trans zero_lt_one hpHolder).ne']
  have hΦ1 : Φ 1 = f v - gradF u (v - u) - (K / pHolder) * ‖v - u‖ ^ pHolder := by
    dsimp [Φ, φ, ψ, h]; rw [one_smul, one_mul, abs_one, Real.one_rpow, add_sub_cancel]; ring
  linarith

/-- Fundamental one-step modular descent pairing estimate for Algorithm 1 under Assumptions A.1
and A.2 and an admissible step-size `μ_k`:
`\frac{δ}{μ_k} \langle J_{\bar{\rho}_{(p_n)}}(x^{k+1}) - J_{\bar{\rho}_{(p_n)}}(x^k),`
`x^{k+1} - x^k \rangle ≤ f(x^k) - f(x^{k+1})`. -/
theorem modularGDStep_pairing_le {p : VariableExponentSeq}
    {f : VarExpSeq p → ℝ} {gradF : VarExpSeq p → StrongDual ℝ (VarExpSeq p)}
    {pHolder c K μBar δ : ℝ} {μ : ℕ → ℝ}
    (hA1 : IsHolderContinuousGrad p gradF pHolder K) (hA2 : IsModularCoercive p pHolder c)
    (hμ : IsAdmissibleModularGDStepSize pHolder c K μBar δ μ)
    (hderiv : ∀ x h : VarExpSeq p, HasDerivAt (fun t : ℝ ↦ f (x + t • h)) (gradF x h) 0)
    (x : VarExpSeq p) (k : ℕ) :
    (δ / μ k) *
        (VarExpSeq.jRhoBarCLM (modularGDStep p gradF (μ k) x) - VarExpSeq.jRhoBarCLM x)
          (modularGDStep p gradF (μ k) x - x) ≤
      f x - f (modularGDStep p gradF (μ k) x) := by
  set xNext := modularGDStep p gradF (μ k) x
  have hμk_pos : 0 < μ k := hμ.step_pos k
  have hpHolder_pos : 0 < pHolder := lt_trans zero_lt_one hA1.1
  have hdesc := holder_descent_upper_bound hA1 hderiv x xNext
  have hgrad_eq : gradF x (xNext - x) =
      -(1 / μ k) * (VarExpSeq.jRhoBarCLM xNext - VarExpSeq.jRhoBarCLM x) (xNext - x) := by
    have hdual := jRhoBarCLM_sub_jRhoBarCLM_modularGDStep p gradF (μ k) x
    have happly : (VarExpSeq.jRhoBarCLM x - VarExpSeq.jRhoBarCLM xNext) (xNext - x) =
        μ k * gradF x (xNext - x) := by
      dsimp [xNext]; rw [hdual, smul_apply, smul_eq_mul]
    have hneg : (VarExpSeq.jRhoBarCLM xNext - VarExpSeq.jRhoBarCLM x) (xNext - x) =
        -((VarExpSeq.jRhoBarCLM x - VarExpSeq.jRhoBarCLM xNext) (xNext - x)) := by
      rw [← neg_apply, neg_sub]
    rw [hneg, happly]; field_simp [hμk_pos.ne']
  have hstep_bound : K / pHolder ≤ c * (1 - δ) / μ k := by
    rw [div_le_div_iff₀ hpHolder_pos hμk_pos]
    have h1 := (le_div_iff₀ hA1.2.2.1).1 (hμ.2.2.2 k).2; nlinarith
  have hnorm_le : (K / pHolder) * ‖xNext - x‖ ^ pHolder ≤
      ((1 - δ) / μ k) * (VarExpSeq.jRhoBarCLM xNext - VarExpSeq.jRhoBarCLM x) (xNext - x) := by
    calc (K / pHolder) * ‖xNext - x‖ ^ pHolder
        ≤ (c * (1 - δ) / μ k) * ‖xNext - x‖ ^ pHolder :=
          mul_le_mul_of_nonneg_right hstep_bound (Real.rpow_nonneg (norm_nonneg _) _)
      _ = ((1 - δ) / μ k) * (c * ‖xNext - x‖ ^ pHolder) := by ring
      _ ≤ ((1 - δ) / μ k) *
          (VarExpSeq.jRhoBarCLM xNext - VarExpSeq.jRhoBarCLM x) (xNext - x) :=
        mul_le_mul_of_nonneg_left (hA2.norm_rpow_le xNext x)
          (div_nonneg (sub_nonneg.2 hμ.2.2.1.le) hμk_pos.le)
  have halg : -(1 / μ k) * (VarExpSeq.jRhoBarCLM xNext - VarExpSeq.jRhoBarCLM x) (xNext - x) +
      ((1 - δ) / μ k) * (VarExpSeq.jRhoBarCLM xNext - VarExpSeq.jRhoBarCLM x) (xNext - x) =
      -(δ / μ k) * (VarExpSeq.jRhoBarCLM xNext - VarExpSeq.jRhoBarCLM x) (xNext - x) := by ring
  linarith

/-- **One-Step Primal Sufficient Decrease for Algorithm 1 (Section 3, Proposition 3.2)**:
`f(x^{k+1}) ≤ f(x^k) - \frac{c δ}{μ_k} ‖x^{k+1} - x^k‖_{\ell^{(p_n)}}^{\mathtt{p}}`. -/
theorem modularGDIter_sufficient_decrease_norm {p : VariableExponentSeq}
    {f : VarExpSeq p → ℝ} {gradF : VarExpSeq p → StrongDual ℝ (VarExpSeq p)}
    {pHolder c K μBar δ : ℝ} {μ : ℕ → ℝ}
    (hA1 : IsHolderContinuousGrad p gradF pHolder K) (hA2 : IsModularCoercive p pHolder c)
    (hμ : IsAdmissibleModularGDStepSize pHolder c K μBar δ μ)
    (hderiv : ∀ x h : VarExpSeq p, HasDerivAt (fun t : ℝ ↦ f (x + t • h)) (gradF x h) 0)
    (x₀ : VarExpSeq p) (k : ℕ) :
    f (modularGDIter p gradF μ x₀ (k + 1)) ≤
      f (modularGDIter p gradF μ x₀ k) -
        (c * δ / μ k) *
          ‖modularGDIter p gradF μ x₀ (k + 1) - modularGDIter p gradF μ x₀ k‖ ^ pHolder := by
  set xk := modularGDIter p gradF μ x₀ k
  have hpair := modularGDStep_pairing_le hA1 hA2 hμ hderiv xk k
  have hmul := mul_le_mul_of_nonneg_left (hA2.norm_rpow_le (modularGDStep p gradF (μ k) xk) xk)
    (div_nonneg hμ.2.1.le (hμ.step_pos k).le)
  rw [modularGDIter_succ]
  linarith [show (δ / μ k) * (c * ‖modularGDStep p gradF (μ k) xk - xk‖ ^ pHolder) =
      (c * δ / μ k) * ‖modularGDStep p gradF (μ k) xk - xk‖ ^ pHolder by ring]

/-- **One-Step Dual Gradient Sufficient Decrease for Algorithm 1 (Section 3, Proposition 3.2)**:
`f(x^k) - f(x^{k+1}) ≥`
`δ c \bar{μ}^{\mathtt{p}^* - 1} ‖∇f(x^k)‖_{(\ell^{(p_n)})^*}^{\mathtt{p}^*}`. -/
theorem modularGDIter_sufficient_decrease_grad {p : VariableExponentSeq}
    {f : VarExpSeq p → ℝ} {gradF : VarExpSeq p → StrongDual ℝ (VarExpSeq p)}
    {pHolder c K μBar δ : ℝ} {μ : ℕ → ℝ}
    (hA1 : IsHolderContinuousGrad p gradF pHolder K) (hA2 : IsModularCoercive p pHolder c)
    (hμ : IsAdmissibleModularGDStepSize pHolder c K μBar δ μ)
    (hderiv : ∀ x h : VarExpSeq p, HasDerivAt (fun t : ℝ ↦ f (x + t • h)) (gradF x h) 0)
    (x₀ : VarExpSeq p) (k : ℕ) :
    δ * c * μBar ^ (conjExponent pHolder - 1) *
        ‖gradF (modularGDIter p gradF μ x₀ k)‖ ^ conjExponent pHolder ≤
      f (modularGDIter p gradF μ x₀ k) - f (modularGDIter p gradF μ x₀ (k + 1)) := by
  set xk := modularGDIter p gradF μ x₀ k
  set xNext := modularGDStep p gradF (μ k) xk
  set q := conjExponent pHolder
  have hμk_pos : 0 < μ k := hμ.step_pos k
  have hq_gt_one : 1 < q := one_lt_conjExponent hA1.1
  have hpair := modularGDStep_pairing_le hA1 hA2 hμ hderiv xk k
  have hcoerc := hA2.dual_norm_rpow_le xNext xk
  have hnorm_dual : ‖VarExpSeq.jRhoBarCLM xNext - VarExpSeq.jRhoBarCLM xk‖ =
      μ k * ‖gradF xk‖ := by
    rw [← norm_neg, neg_sub, jRhoBarCLM_sub_jRhoBarCLM_modularGDStep,
      norm_smul, Real.norm_eq_abs, abs_of_pos hμk_pos]
  rw [hnorm_dual, Real.mul_rpow hμk_pos.le (norm_nonneg _)] at hcoerc
  have hmul := mul_le_mul_of_nonneg_left hcoerc (div_nonneg hμ.2.1.le hμk_pos.le)
  have hpow_μ : (δ / μ k) * (c * (μ k ^ q * ‖gradF xk‖ ^ q)) =
      δ * c * μ k ^ (q - 1) * ‖gradF xk‖ ^ q := by
    have hsplit : μ k ^ q = μ k * μ k ^ (q - 1) := by
      rw [← Real.rpow_one_add' hμk_pos.le (by linarith)]; ring_nf
    rw [hsplit]; field_simp [hμk_pos.ne']
  rw [hpow_μ] at hmul
  have hμBar_le : μBar ^ (q - 1) ≤ μ k ^ (q - 1) :=
    Real.rpow_le_rpow hμ.1.le (hμ.2.2.2 k).1 (sub_pos.2 hq_gt_one).le
  have hmono : δ * c * μBar ^ (q - 1) * ‖gradF xk‖ ^ q ≤
      δ * c * μ k ^ (q - 1) * ‖gradF xk‖ ^ q :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hμBar_le (mul_nonneg hμ.2.1.le hA2.1.le))
      (Real.rpow_nonneg (norm_nonneg _) _)
  rw [modularGDIter_succ]; linarith

/-- Monotonicity of the objective value along the iterates of Algorithm 1:
`f(x^{k+1}) ≤ f(x^k)` for all `k ∈ ℕ`. -/
theorem modularGDIter_obj_antitone {p : VariableExponentSeq}
    {f : VarExpSeq p → ℝ} {gradF : VarExpSeq p → StrongDual ℝ (VarExpSeq p)}
    {pHolder c K μBar δ : ℝ} {μ : ℕ → ℝ}
    (hA1 : IsHolderContinuousGrad p gradF pHolder K) (hA2 : IsModularCoercive p pHolder c)
    (hμ : IsAdmissibleModularGDStepSize pHolder c K μBar δ μ)
    (hderiv : ∀ x h : VarExpSeq p, HasDerivAt (fun t : ℝ ↦ f (x + t • h)) (gradF x h) 0)
    (x₀ : VarExpSeq p) :
    Antitone (fun k : ℕ ↦ f (modularGDIter p gradF μ x₀ k)) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hdec := modularGDIter_sufficient_decrease_grad hA1 hA2 hμ hderiv x₀ k
  have hnonneg : 0 ≤ δ * c * μBar ^ (conjExponent pHolder - 1) *
      ‖gradF (modularGDIter p gradF μ x₀ k)‖ ^ conjExponent pHolder :=
    mul_nonneg (mul_nonneg (mul_nonneg hμ.2.1.le hA2.1.le) (Real.rpow_nonneg hμ.1.le _))
      (Real.rpow_nonneg (norm_nonneg _) _)
  linarith

/-- Mean-value inequality on `t ↦ -t^{-r}` for `0 < b ≤ a` and `r > 0`:
`r a^{-(r + 1)} (a - b) ≤ b^{-r} - a^{-r}`. -/
private lemma rpow_neg_sub_rpow_neg_ge {r a b : ℝ} (hr : 0 < r) (hb : 0 < b) (hba : b ≤ a) :
    r * a ^ (-(r + 1)) * (a - b) ≤ b ^ (-r) - a ^ (-r) := by
  rcases eq_or_lt_of_le hba with rfl | hlt
  · simp
  · let g : ℝ → ℝ := fun t ↦ -(t ^ (-r))
    let g' : ℝ → ℝ := fun t ↦ r * t ^ (-r - 1)
    have hg_deriv : ∀ t ∈ Icc b a, HasDerivAt g (g' t) t := fun t ht ↦
      ((Real.hasDerivAt_rpow_const (p := -r) (Or.inl (lt_of_lt_of_le hb ht.1).ne')).neg).congr_deriv
        (by ring)
    have hg_cont : ContinuousOn g (Icc b a) :=
      fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt
    obtain ⟨ξ, ⟨hbξ, hξa⟩, hslope⟩ :=
      exists_hasDerivAt_eq_slope g g' hlt hg_cont (fun t ht ↦ hg_deriv t ⟨ht.1.le, ht.2.le⟩)
    have hξ_pos : 0 < ξ := lt_trans hb hbξ
    have ha_pos : 0 < a := lt_trans hb hlt
    have hab_pos : 0 < a - b := sub_pos.2 hlt
    have h1 : g' ξ * (a - b) = b ^ (-r) - a ^ (-r) := by
      have h2 := (eq_div_iff hab_pos.ne').1 hslope; dsimp [g] at h2; linarith
    have hpow_le : a ^ (-(r + 1)) ≤ ξ ^ (-r - 1) := by
      have hexp : -r - 1 = -(r + 1) := by ring
      rw [hexp, Real.rpow_neg ha_pos.le, Real.rpow_neg hξ_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hξ_pos _)
        (Real.rpow_le_rpow hξ_pos.le hξa.le (by linarith))
    have hg'_ge : r * a ^ (-(r + 1)) ≤ g' ξ := mul_le_mul_of_nonneg_left hpow_le hr.le
    nlinarith

/-- Explicit convergence rate constant `\eta > 0` for Proposition 3.2
(`\label{prop:convergencerate}`, `\label{eq:conv_GS}`, line 489). -/
def modularGDRateConst (pHolder c μBar δ R : ℝ) : ℝ :=
  (((1 / (pHolder - 1)) *
    (δ * c * μBar ^ (conjExponent pHolder - 1) / R ^ conjExponent pHolder))⁻¹) ^ (pHolder - 1)

theorem modularGDRateConst_def (pHolder c μBar δ R : ℝ) :
    modularGDRateConst pHolder c μBar δ R =
      (((1 / (pHolder - 1)) *
        (δ * c * μBar ^ (conjExponent pHolder - 1) / R ^ conjExponent pHolder))⁻¹) ^
          (pHolder - 1) := by rfl

theorem modularGDRateConst_pos {pHolder c μBar δ R : ℝ}
    (hp : 1 < pHolder) (hc : 0 < c) (hμBar : 0 < μBar) (hδ : 0 < δ) (hR : 0 < R) :
    0 < modularGDRateConst pHolder c μBar δ R := by
  rw [modularGDRateConst_def]
  exact Real.rpow_pos_of_pos (inv_pos.2 (mul_pos (one_div_pos.2 (sub_pos.2 hp))
    (div_pos (mul_pos (mul_pos hδ hc) (Real.rpow_pos_of_pos hμBar _))
      (Real.rpow_pos_of_pos hR _)))) _

/-- **Proposition 3.2 (Explicit Constant Form, `\label{prop:convergencerate}`,
`\label{eq:conv_GS}`, lines 484–491)**:
Let `x^* ∈ \ell^{(p_n)}(\mathbb{R})` be a minimizer of a convex Gateaux-differentiable objective
`f` satisfying Assumptions A.1 and A.2, and let `x^k = modularGDIter p gradF μ x₀ k` be the
sequence generated by Algorithm 1 with admissible step-sizes `μ`. If `‖x^k - x^*‖ ≤ R` for all
`k ∈ ℕ` with `R > 0`, then for all `k ≥ 1`,
`f(x^k) - f(x^*) ≤`
`\frac{\text{modularGDRateConst}(\mathtt{p}, c, \bar{μ}, δ, R)}{k^{\mathtt{p} - 1}}`. -/
theorem modularGDIter_sub_min_le_rate {p : VariableExponentSeq}
    {f : VarExpSeq p → ℝ} {gradF : VarExpSeq p → StrongDual ℝ (VarExpSeq p)}
    {pHolder c K μBar δ R : ℝ} {μ : ℕ → ℝ}
    (hA1 : IsHolderContinuousGrad p gradF pHolder K) (hA2 : IsModularCoercive p pHolder c)
    (hμ : IsAdmissibleModularGDStepSize pHolder c K μBar δ μ)
    (hconv : ConvexOn ℝ Set.univ f)
    (hderiv : ∀ x h : VarExpSeq p, HasDerivAt (fun t : ℝ ↦ f (x + t • h)) (gradF x h) 0)
    (x₀ xStar : VarExpSeq p) (hmin : ∀ u : VarExpSeq p, f xStar ≤ f u)
    (hR_pos : 0 < R) (hbound : ∀ k : ℕ, ‖modularGDIter p gradF μ x₀ k - xStar‖ ≤ R)
    {k : ℕ} (hk : 1 ≤ k) :
    f (modularGDIter p gradF μ x₀ k) - f xStar ≤
      modularGDRateConst pHolder c μBar δ R / (k : ℝ) ^ (pHolder - 1) := by
  let x : ℕ → VarExpSeq p := modularGDIter p gradF μ x₀
  let Δ : ℕ → ℝ := fun j ↦ f (x j) - f xStar
  have hp1_pos : 0 < pHolder - 1 := sub_pos.2 hA1.1
  set q : ℝ := conjExponent pHolder
  set r : ℝ := 1 / (pHolder - 1)
  have hr_pos : 0 < r := one_div_pos.2 hp1_pos
  have hr1_eq : r + 1 = q := by have := conjExponent_sub_one hA1.1; linarith
  set α : ℝ := δ * c * μBar ^ (q - 1) / R ^ q
  have hα_pos : 0 < α := div_pos (mul_pos (mul_pos hμ.2.1 hA2.1) (Real.rpow_pos_of_pos hμ.1 _))
    (Real.rpow_pos_of_pos hR_pos _)
  have hΔ_nonneg : ∀ j : ℕ, 0 ≤ Δ j := fun j ↦ sub_nonneg.2 (hmin (x j))
  have hΔ_anti : Antitone Δ := fun i j hij ↦
    sub_le_sub_right (modularGDIter_obj_antitone hA1 hA2 hμ hderiv x₀ hij) (f xStar)
  have hΔ_rec : ∀ j : ℕ, α * (Δ j) ^ q ≤ Δ j - Δ (j + 1) := by
    intro j
    have hcvx := convex_first_order_lower_bound hconv hderiv (x j) xStar
    have hpair_le : Δ j ≤ ‖gradF (x j)‖ * R := by
      have h1 : Δ j ≤ gradF (x j) (x j - xStar) := by
        have hneg : gradF (x j) (xStar - x j) = -gradF (x j) (x j - xStar) := by
          rw [← map_neg, neg_sub]
        dsimp [Δ]; linarith
      have h2 : gradF (x j) (x j - xStar) ≤ ‖gradF (x j)‖ * ‖x j - xStar‖ :=
        le_trans (le_abs_self _)
          (by simpa only [Real.norm_eq_abs] using (gradF (x j)).le_opNorm (x j - xStar))
      exact le_trans h1 (le_trans h2 (mul_le_mul_of_nonneg_left (hbound j) (norm_nonneg _)))
    have hpow_le : (Δ j) ^ q / R ^ q ≤ ‖gradF (x j)‖ ^ q := by
      rw [← Real.div_rpow (hΔ_nonneg j) hR_pos.le]
      exact Real.rpow_le_rpow (div_nonneg (hΔ_nonneg j) hR_pos.le) ((div_le_iff₀ hR_pos).2 hpair_le)
        (conjExponent_pos hA1.1).le
    have hdec := modularGDIter_sufficient_decrease_grad hA1 hA2 hμ hderiv x₀ j
    have hc_nonneg : 0 ≤ δ * c * μBar ^ (q - 1) :=
      mul_nonneg (mul_nonneg hμ.2.1.le hA2.1.le) (Real.rpow_nonneg hμ.1.le (q - 1))
    have hmul := mul_le_mul_of_nonneg_left hpow_le hc_nonneg
    have hrew : (δ * c * μBar ^ (q - 1)) * ((Δ j) ^ q / R ^ q) = α * (Δ j) ^ q := by
      dsimp [α]; ring
    have hdiff : f (x j) - f (x (j + 1)) = Δ j - Δ (j + 1) := by dsimp [Δ]; ring
    linarith
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.2 (lt_of_lt_of_le zero_lt_one hk)
  rcases eq_or_lt_of_le (hΔ_nonneg k) with hΔk0 | hΔk_pos
  · change Δ k ≤ _; rw [← hΔk0]
    exact div_nonneg (modularGDRateConst_pos hA1.1 hA2.1 hμ.1 hμ.2.1 hR_pos).le
      (Real.rpow_nonneg hk_pos.le _)
  · have hstep_inv : ∀ j ∈ Finset.range k, r * α ≤ (Δ (j + 1)) ^ (-r) - (Δ j) ^ (-r) := by
      intro j hj
      have hjk : j + 1 ≤ k := Nat.succ_le_of_lt (Finset.mem_range.1 hj)
      have hΔj1_pos : 0 < Δ (j + 1) := lt_of_lt_of_le hΔk_pos (hΔ_anti hjk)
      have hΔj_pos : 0 < Δ j := lt_of_lt_of_le hΔj1_pos (hΔ_anti (Nat.le_succ j))
      have hmvt := rpow_neg_sub_rpow_neg_ge hr_pos hΔj1_pos (hΔ_anti (Nat.le_succ j))
      rw [hr1_eq] at hmvt
      have hcancel : (Δ j) ^ (-q) * (Δ j) ^ q = 1 := by
        rw [← Real.rpow_add hΔj_pos, neg_add_cancel, Real.rpow_zero]
      have hprod_ge : r * α ≤ r * (Δ j) ^ (-q) * (Δ j - Δ (j + 1)) := by
        calc r * α = r * α * ((Δ j) ^ (-q) * (Δ j) ^ q) := by rw [hcancel, mul_one]
          _ = r * (Δ j) ^ (-q) * (α * (Δ j) ^ q) := by ring
          _ ≤ r * (Δ j) ^ (-q) * (Δ j - Δ (j + 1)) :=
            mul_le_mul_of_nonneg_left (hΔ_rec j)
              (mul_nonneg hr_pos.le (Real.rpow_nonneg hΔj_pos.le _))
      exact le_trans hprod_ge hmvt
    have hsum_le : (k : ℝ) * (r * α) ≤ (Δ k) ^ (-r) := by
      have h1 := Finset.sum_le_sum hstep_inv
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        Finset.sum_range_sub (fun j ↦ (Δ j) ^ (-r))] at h1
      have hΔ0_pos : 0 < (Δ 0) ^ (-r) :=
        Real.rpow_pos_of_pos (lt_of_lt_of_le hΔk_pos (hΔ_anti (Nat.zero_le k))) _
      linarith
    have hkrα_pos : 0 < (k : ℝ) * (r * α) := mul_pos hk_pos (mul_pos hr_pos hα_pos)
    have hΔk_r_le : (Δ k) ^ r ≤ (r * α)⁻¹ / (k : ℝ) := by
      rw [Real.rpow_neg hΔk_pos.le] at hsum_le
      have hinv := (le_inv_comm₀ hkrα_pos (Real.rpow_pos_of_pos hΔk_pos r)).1 hsum_le
      rwa [mul_inv_rev, ← div_eq_mul_inv] at hinv
    have hpow_both := Real.rpow_le_rpow (Real.rpow_nonneg hΔk_pos.le r) hΔk_r_le hp1_pos.le
    have hlhs : ((Δ k) ^ r) ^ (pHolder - 1) = Δ k := by
      rw [← Real.rpow_mul hΔk_pos.le]; dsimp [r]; rw [one_div_mul_cancel hp1_pos.ne', Real.rpow_one]
    have hrhs : ((r * α)⁻¹ / (k : ℝ)) ^ (pHolder - 1) =
        modularGDRateConst pHolder c μBar δ R / (k : ℝ) ^ (pHolder - 1) := by
      rw [Real.div_rpow (inv_nonneg.2 (mul_pos hr_pos hα_pos).le) hk_pos.le]; rfl
    rwa [hlhs, hrhs] at hpow_both

/-- **Proposition 3.2 (`\label{prop:convergencerate}`, `\label{eq:conv_GS}`, lines 484–491)**:
If `x^* ∈ \ell^{(p_n)}(\mathbb{R})` is a minimizer of `f` and the sequence `(x^k)_{k ∈ ℕ}`
generated by Algorithm 1 is bounded (`∃ R > 0, ∀ k, ‖x^k - x^*‖ ≤ R`), then there exists a
constant `η > 0` such that `f(x^k) - f(x^*) ≤ \frac{η}{k^{\mathtt{p} - 1}}` for all `k ≥ 1`. -/
theorem exists_pos_modularGDIter_convergence_rate {p : VariableExponentSeq}
    {f : VarExpSeq p → ℝ} {gradF : VarExpSeq p → StrongDual ℝ (VarExpSeq p)}
    {pHolder c K μBar δ : ℝ} {μ : ℕ → ℝ}
    (hA1 : IsHolderContinuousGrad p gradF pHolder K) (hA2 : IsModularCoercive p pHolder c)
    (hμ : IsAdmissibleModularGDStepSize pHolder c K μBar δ μ)
    (hconv : ConvexOn ℝ Set.univ f)
    (hderiv : ∀ x h : VarExpSeq p, HasDerivAt (fun t : ℝ ↦ f (x + t • h)) (gradF x h) 0)
    (x₀ xStar : VarExpSeq p) (hmin : ∀ u : VarExpSeq p, f xStar ≤ f u)
    (hbdd : ∃ R > 0, ∀ k : ℕ, ‖modularGDIter p gradF μ x₀ k - xStar‖ ≤ R) :
    ∃ η > 0, ∀ k : ℕ, 1 ≤ k →
      f (modularGDIter p gradF μ x₀ k) - f xStar ≤ η / (k : ℝ) ^ (pHolder - 1) := by
  rcases hbdd with ⟨R, hR_pos, hbound⟩
  exact ⟨modularGDRateConst pHolder c μBar δ R,
    modularGDRateConst_pos hA1.1 hA2.1 hμ.1 hμ.2.1 hR_pos,
    fun k hk ↦ modularGDIter_sub_min_le_rate hA1 hA2 hμ hconv hderiv x₀ xStar hmin hR_pos hbound hk⟩

/-- **Proposition 3.2 (Bornological Boundedness Form, `\label{prop:convergencerate}`,
`\label{eq:conv_GS}`, lines 484–491)**:
If `x^* ∈ \ell^{(p_n)}(\mathbb{R})` is a minimizer of `f` and the range of iterates
`Set.range (modularGDIter p gradF μ x₀)` is bounded (`Bornology.IsBounded`), then there exists a
constant `η > 0` such that `f(x^k) - f(x^*) ≤ \frac{η}{k^{\mathtt{p} - 1}}` for all `k ≥ 1`. -/
theorem exists_pos_modularGDIter_convergence_rate_of_isBounded {p : VariableExponentSeq}
    {f : VarExpSeq p → ℝ} {gradF : VarExpSeq p → StrongDual ℝ (VarExpSeq p)}
    {pHolder c K μBar δ : ℝ} {μ : ℕ → ℝ}
    (hA1 : IsHolderContinuousGrad p gradF pHolder K) (hA2 : IsModularCoercive p pHolder c)
    (hμ : IsAdmissibleModularGDStepSize pHolder c K μBar δ μ)
    (hconv : ConvexOn ℝ Set.univ f)
    (hderiv : ∀ x h : VarExpSeq p, HasDerivAt (fun t : ℝ ↦ f (x + t • h)) (gradF x h) 0)
    (x₀ xStar : VarExpSeq p) (hmin : ∀ u : VarExpSeq p, f xStar ≤ f u)
    (hbdd : Bornology.IsBounded (Set.range (modularGDIter p gradF μ x₀))) :
    ∃ η > 0, ∀ k : ℕ, 1 ≤ k →
      f (modularGDIter p gradF μ x₀ k) - f xStar ≤ η / (k : ℝ) ^ (pHolder - 1) := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall xStar).1 hbdd
  refine exists_pos_modularGDIter_convergence_rate hA1 hA2 hμ hconv hderiv x₀ xStar hmin
    ⟨max R 1, lt_of_lt_of_le zero_lt_one (le_max_right R 1), fun k ↦ ?_⟩
  have hmem : modularGDIter p gradF μ x₀ k ∈ Metric.closedBall xStar R :=
    hR (Set.mem_range_self k)
  rw [Metric.mem_closedBall, dist_eq_norm] at hmem
  exact le_trans hmem (le_max_left R 1)

/-! ### Modular Discrepancy Objective (Section 3, line 500) -/

/-- Convexity of the weighted modular functional
`\bar{\rho}_{(p_n)} : \ell^{(p_n)}(\mathbb{R}) → \mathbb{R}`. -/
theorem convexOn_seqModularRhoBar (p : VariableExponentSeq) :
    ConvexOn ℝ Set.univ (fun x : VarExpSeq p ↦ seqModularRhoBar p x) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  set w : VarExpSeq p := a • x + b • y
  have hx := seqModularRhoBar_add_jRhoBarCLM_le p w x
  have hy := seqModularRhoBar_add_jRhoBarCLM_le p w y
  have hlin : a * VarExpSeq.jRhoBarCLM w (x - w) + b * VarExpSeq.jRhoBarCLM w (y - w) = 0 := by
    rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add]
    have hzero : a • (x - w) + b • (y - w) = 0 := by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]; exact sub_self w
    rw [hzero, map_zero]
  have hmul_x := mul_le_mul_of_nonneg_left hx ha
  have hmul_y := mul_le_mul_of_nonneg_left hy hb
  simp only [smul_eq_mul]
  have hsum_w : a * seqModularRhoBar p w + b * seqModularRhoBar p w = seqModularRhoBar p w := by
    rw [← add_mul, hab, one_mul]
  linarith

/-- The modular discrepancy objective `f(x) := \bar{\rho}_{(q_n)}(A x - y)` for a bounded linear
forward operator `A : \ell^{(p_n)}(\mathbb{R}) →L[ℝ] \ell^{(q_n)}(\mathbb{R})` and observation
`y ∈ \ell^{(q_n)}(\mathbb{R})` (Section 3, line 500; Section 4, line 542). -/
def modularDiscrepancyObj (p q : VariableExponentSeq)
    (A : VarExpSeq p →L[ℝ] VarExpSeq q) (y : VarExpSeq q) (x : VarExpSeq p) : ℝ :=
  seqModularRhoBar q (A x - y)

theorem modularDiscrepancyObj_def (p q : VariableExponentSeq)
    (A : VarExpSeq p →L[ℝ] VarExpSeq q) (y : VarExpSeq q) (x : VarExpSeq p) :
    modularDiscrepancyObj p q A y x = seqModularRhoBar q (A x - y) := by rfl

@[simp]
theorem modularDiscrepancyObj_apply (p q : VariableExponentSeq)
    (A : VarExpSeq p →L[ℝ] VarExpSeq q) (y : VarExpSeq q) (x : VarExpSeq p) :
    modularDiscrepancyObj p q A y x = seqModularRhoBar q (A x - y) := by rfl

theorem modularDiscrepancyObj_eq_discrepancyObjective (p q : VariableExponentSeq)
    (A : VarExpSeq p →L[ℝ] VarExpSeq q) (y : VarExpSeq q) (x : VarExpSeq p) :
    modularDiscrepancyObj p q A y x =
      discrepancyObjective A y (fun z : VarExpSeq q ↦ seqModularRhoBar q z) x := by
  rw [modularDiscrepancyObj_apply, discrepancyObjective_apply]; rfl

/-- Convexity of the modular discrepancy objective `x ↦ \bar{\rho}_{(q_n)}(A x - y)`. -/
theorem convexOn_modularDiscrepancyObj (p q : VariableExponentSeq)
    (A : VarExpSeq p →L[ℝ] VarExpSeq q) (y : VarExpSeq q) :
    ConvexOn ℝ Set.univ (modularDiscrepancyObj p q A y) := by
  refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
  change seqModularRhoBar q (DFunLike.coe (A (a • x₁ + b • x₂) - y)) ≤
    a • seqModularRhoBar q (DFunLike.coe (A x₁ - y)) +
      b • seqModularRhoBar q (DFunLike.coe (A x₂ - y))
  have haff : A (a • x₁ + b • x₂) - y = a • (A x₁ - y) + b • (A x₂ - y) := by
    rw [map_add, map_smul, map_smul, smul_sub, smul_sub, sub_add_sub_comm,
      ← add_smul, hab, one_smul]
  rw [haff]
  exact (convexOn_seqModularRhoBar q).2 (mem_univ _) (mem_univ _) ha hb hab

/-- The Gateaux gradient
`∇f(x) = A^* J_{\bar{\rho}_{(q_n)}}(A x - y) ∈ (\ell^{(p_n)}(\mathbb{R}))^*`
of the modular discrepancy objective `f(x) = \bar{\rho}_{(q_n)}(A x - y)`
(Section 3, line 500; Section 4, line 542). -/
def modularDiscrepancyGrad (p q : VariableExponentSeq)
    (A : VarExpSeq p →L[ℝ] VarExpSeq q) (y : VarExpSeq q) (x : VarExpSeq p) :
    StrongDual ℝ (VarExpSeq p) :=
  (VarExpSeq.jRhoBarCLM (A x - y)).comp A

theorem modularDiscrepancyGrad_def (p q : VariableExponentSeq)
    (A : VarExpSeq p →L[ℝ] VarExpSeq q) (y : VarExpSeq q) (x : VarExpSeq p) :
    modularDiscrepancyGrad p q A y x = (VarExpSeq.jRhoBarCLM (A x - y)).comp A := by rfl

@[simp]
theorem modularDiscrepancyGrad_apply (p q : VariableExponentSeq)
    (A : VarExpSeq p →L[ℝ] VarExpSeq q) (y : VarExpSeq q) (x h : VarExpSeq p) :
    modularDiscrepancyGrad p q A y x h = VarExpSeq.jRhoBarCLM (A x - y) (A h) := by rfl

/-- Gateaux differentiability of `modularDiscrepancyObj p q A y` along any direction
`h ∈ \ell^{(p_n)}(\mathbb{R})`, with derivative `modularDiscrepancyGrad p q A y x h`. -/
theorem hasDerivAt_modularDiscrepancyObj_line (p q : VariableExponentSeq)
    (A : VarExpSeq p →L[ℝ] VarExpSeq q) (y : VarExpSeq q) (x h : VarExpSeq p) :
    HasDerivAt (fun t : ℝ ↦ modularDiscrepancyObj p q A y (x + t • h))
      (modularDiscrepancyGrad p q A y x h) 0 := by
  have hfun : (fun t : ℝ ↦ modularDiscrepancyObj p q A y (x + t • h)) =
      fun t : ℝ ↦ seqModularRhoBar q ((A x - y) + t • A h) := by
    ext t
    change seqModularRhoBar q (DFunLike.coe (A (x + t • h) - y)) =
      seqModularRhoBar q (DFunLike.coe ((A x - y) + t • A h))
    have harg : A (x + t • h) - y = (A x - y) + t • A h := by
      rw [map_add, map_smul, sub_add_eq_add_sub]
    rw [harg]
  rw [hfun, modularDiscrepancyGrad_apply]
  exact VarExpSeq.hasDerivAt_seqModularRhoBar_line (A x - y) (A h)

/-! ### Non-Vacuity Witness on `\ell^{(p_n)}(\mathbb{R})` -/

/-- For the constant exponent sequence `p_n = 2`, the modular derivative operator
`J_{\bar{\rho}_{(2)}}` is linear: `J_{\bar{\rho}_{(2)}}(u) - J_{\bar{\rho}_{(2)}}(v) =`
`J_{\bar{\rho}_{(2)}}(u - v)`. -/
private lemma jRhoBarCLM_const_two_sub
    (u v : VarExpSeq (VariableExponentSeq.const 2 one_lt_two)) :
    VarExpSeq.jRhoBarCLM u - VarExpSeq.jRhoBarCLM v = VarExpSeq.jRhoBarCLM (u - v) := by
  refine VarExpSeq.strongDual_ext_single fun n ↦ ?_
  have h21 : (2 : ℝ) - 1 = 1 := by norm_num
  rw [sub_apply, VarExpSeq.jRhoBarCLM_apply_single, VarExpSeq.jRhoBarCLM_apply_single,
    VarExpSeq.jRhoBarCLM_apply_single]
  simp [VariableExponentSeq.const_apply, h21]

/-- For the constant exponent sequence `p_n = 2`, `J_{\bar{\rho}_{(2)}}` coincides with the
`2`-duality map `varExpDualityMapCLM 2` of Theorem 2.2. -/
private lemma jRhoBarCLM_const_two_eq_varExpDualityMapCLM
    (u : VarExpSeq (VariableExponentSeq.const 2 one_lt_two)) :
    VarExpSeq.jRhoBarCLM u = VarExpSeq.varExpDualityMapCLM 2 u := by
  ext h
  rw [VarExpSeq.varExpDualityMapCLM_const_apply one_lt_two u h, VarExpSeq.jRhoBarCLM_apply]
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  · rw [sub_self, Real.rpow_zero, one_mul]
    congr 1; ext n; simp [VariableExponentSeq.const_apply]

/-- For the constant exponent sequence `p_n = 2`, `J_{\bar{\rho}_{(2)}}(w)(w) = ‖w‖^2` and
`‖J_{\bar{\rho}_{(2)}}(w)‖ = ‖w‖`. -/
private lemma jRhoBarCLM_const_two_self_and_norm
    (w : VarExpSeq (VariableExponentSeq.const 2 one_lt_two)) :
    VarExpSeq.jRhoBarCLM w w = ‖w‖ ^ (2 : ℝ) ∧ ‖VarExpSeq.jRhoBarCLM w‖ = ‖w‖ := by
  have hmem : VarExpSeq.jRhoBarCLM w ∈ NormedSpace.dualitySetP 2 w := by
    rw [jRhoBarCLM_const_two_eq_varExpDualityMapCLM]
    exact VarExpSeq.varExpDualityMapCLM_mem_dualitySetP one_lt_two w
  rw [NormedSpace.mem_dualitySetP_iff_of_one_lt one_lt_two] at hmem
  have h21 : (2 : ℝ) - 1 = 1 := by norm_num
  rwa [h21, Real.rpow_one] at hmem

/-- **Joint Non-Vacuity Theorem for Section 3 (Assumptions A.1 & A.2, Admissible Step-Sizes, and
Proposition 3.2)**:
On `\ell^{(p_n)}(\mathbb{R})` with `(p_n) = \mathrm{const}(2) ∈ \mathcal{P}`, the modular
discrepancy objective `f(x) = \bar{\rho}_{(p_n)}(I x - 0)` with Gateaux gradient
`∇f = J_{\bar{\rho}_{(p_n)}}`, non-zero initial point `x^0 = e_0 ≠ 0`, minimizer `x^* = 0`,
Hölder exponent `\mathtt{p} = 2`, constants `K = 1`, `c = 1`, `\bar{μ} = 1/2`, `δ = 1/2`, and
step-size sequence `μ_k = 1/2` generates non-trivial geometrically decaying iterates
`x^k = (1/2)^k x^0 ≠ x^*` for all `k ∈ ℕ`, and jointly satisfies `IsHolderContinuousGrad`,
`IsModularCoercive`, `IsAdmissibleModularGDStepSize`, `ConvexOn`, Gateaux differentiability,
iterate boundedness, and the `O(1 / k^{\mathtt{p} - 1})` convergence rate of Proposition 3.2. -/
theorem exists_nonvacuous_modularGD_convergence :
    let p := VariableExponentSeq.const 2 one_lt_two
    let A := ContinuousLinearMap.id ℝ (VarExpSeq p)
    let f := modularDiscrepancyObj p p A 0
    let gradF := modularDiscrepancyGrad p p A 0
    let x₀ : VarExpSeq p := VarExpSeq.single 0 1
    let xStar : VarExpSeq p := 0
    let μ : ℕ → ℝ := fun _ ↦ (1 / 2 : ℝ)
    x₀ ≠ xStar ∧
      (∀ k : ℕ, modularGDIter p gradF μ x₀ k ≠ xStar) ∧
      IsHolderContinuousGrad p gradF 2 1 ∧
      IsModularCoercive p 2 1 ∧
      IsAdmissibleModularGDStepSize 2 1 1 (1 / 2) (1 / 2) μ ∧
      ConvexOn ℝ Set.univ f ∧
      (∀ x h : VarExpSeq p, HasDerivAt (fun t : ℝ ↦ f (x + t • h)) (gradF x h) 0) ∧
      (∀ u : VarExpSeq p, f xStar ≤ f u) ∧
      (∃ R > 0, ∀ k : ℕ, ‖modularGDIter p gradF μ x₀ k - xStar‖ ≤ R) ∧
      (∃ η > 0, ∀ k : ℕ, 1 ≤ k →
        f (modularGDIter p gradF μ x₀ k) - f xStar ≤ η / (k : ℝ) ^ ((2 : ℝ) - 1)) := by
  intro p A f gradF x₀ xStar μ
  have hgrad_eq : ∀ u : VarExpSeq p, gradF u = VarExpSeq.jRhoBarCLM u := fun u ↦ by
    ext h; simp [gradF, A]
  have hx0_ne : x₀ ≠ xStar := fun h ↦ by
    have h0 : x₀ 0 = xStar 0 := by rw [h]
    simp [x₀, xStar] at h0
  have hstep_half : ∀ x : VarExpSeq p, modularGDStep p gradF (1 / 2 : ℝ) x = (1 / 2 : ℝ) • x :=
    fun x ↦ DFunLike.ext _ _ fun n ↦ by
      rw [modularGDStep_coord, hgrad_eq x, VarExpSeq.jRhoBarCLM_apply_single, mul_one,
        LargeModularSeq.coe_smul]
      have h21 : p n - 1 = 1 := by simp [p]; norm_num
      rw [h21, div_one, signedRpow_one, signedRpow_one]; ring
  have hiter_eq : ∀ k : ℕ, modularGDIter p gradF μ x₀ k = ((1 / 2 : ℝ) ^ k) • x₀ := fun k ↦ by
    induction k with
    | zero => simp [modularGDIter_zero]
    | succ k ih => rw [modularGDIter_succ, ih]; dsimp [μ]; rw [hstep_half, smul_smul, pow_succ']
  have hiter_ne : ∀ k : ℕ, modularGDIter p gradF μ x₀ k ≠ xStar := fun k hk ↦ by
    have h0 : modularGDIter p gradF μ x₀ k 0 = xStar 0 := by rw [hk]
    rw [hiter_eq k, LargeModularSeq.coe_smul] at h0
    simp only [x₀, xStar, VarExpSeq.single_apply_self, mul_one, LargeModularSeq.coe_zero] at h0
    exact (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k).ne' h0
  have hA1 : IsHolderContinuousGrad p gradF 2 1 := by
    refine ⟨one_lt_two, le_rfl, zero_lt_one, fun u v ↦ ?_⟩
    rw [hgrad_eq u, hgrad_eq v, jRhoBarCLM_const_two_sub,
      (jRhoBarCLM_const_two_self_and_norm (u - v)).2]
    have h21 : (2 : ℝ) - 1 = 1 := by norm_num
    rw [h21, Real.rpow_one, one_mul]
  have hA2 : IsModularCoercive p 2 1 := by
    refine ⟨zero_lt_one, fun u v ↦ ?_⟩
    rw [jRhoBarCLM_const_two_sub]
    obtain ⟨hself, hnorm⟩ := jRhoBarCLM_const_two_self_and_norm (u - v)
    have hconj2 : conjExponent 2 = 2 := by rw [conjExponent_def]; norm_num
    rw [hself, hnorm, hconj2, max_self, one_mul]
  have hμ : IsAdmissibleModularGDStepSize 2 1 1 (1 / 2) (1 / 2) μ :=
    ⟨by norm_num, by norm_num, by norm_num,
      fun _ ↦ ⟨by dsimp [μ]; norm_num, by dsimp [μ]; norm_num⟩⟩
  have hconv : ConvexOn ℝ Set.univ f := convexOn_modularDiscrepancyObj p p A 0
  have hderiv : ∀ x h : VarExpSeq p, HasDerivAt (fun t : ℝ ↦ f (x + t • h)) (gradF x h) 0 :=
    hasDerivAt_modularDiscrepancyObj_line p p A 0
  have hmin : ∀ u : VarExpSeq p, f xStar ≤ f u := fun u ↦ by
    dsimp [f, xStar]; simp [seqModularRhoBar_nonneg]
  have hbdd : ∃ R > 0, ∀ k : ℕ, ‖modularGDIter p gradF μ x₀ k - xStar‖ ≤ R := by
    refine ⟨‖x₀‖, norm_pos_iff.2 hx0_ne, fun k ↦ ?_⟩
    dsimp [xStar]
    rw [sub_zero, hiter_eq k, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k)]
    exact mul_le_of_le_one_left (norm_nonneg x₀)
      (pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1))
  exact ⟨hx0_ne, hiter_ne, hA1, hA2, hμ, hconv, hderiv, hmin, hbdd,
    exists_pos_modularGDIter_convergence_rate hA1 hA2 hμ hconv hderiv x₀ xStar hmin hbdd⟩

end Papers.arxiv_2303_09182
end
