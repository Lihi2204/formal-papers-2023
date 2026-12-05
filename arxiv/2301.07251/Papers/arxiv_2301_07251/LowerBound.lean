module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weichen Xie, Christino Tamon, "No Infinite
   Tail Beats Optimal Spatial Search", arXiv:2301.07251, https://arxiv.org/abs/2301.07251, DOI:
   https://doi.org/10.1103/PhysRevA.107.032416. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2301_07251.GatewaySearch

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Optimality Lower Bound and Joint Non-Vacuity Witnesses (Section 5)

Formalization of Section 5 (, `main.tex:559-687`) of Weichen Xie and
Christino Tamon, *No Infinite Tail Beats Optimal Spatial Search* (`arXiv:2301.07251`): an
infinite-dimensional generalization of the Farhi–Gutmann lower bound to tail-attached cones
`Ĝ_n(P_∞)` over `(n, d)`-regular graphs with `d = ω(√n)` (Theorem 3, ),
its matching optimality corollary for the infinite lollipop, and joint intended-domain non-vacuity
witnesses for Theorems 1–3 and Section 4.

## Main definitions

* `Papers.arxiv_2301_07251.coneBoundRoot`: the unit-interval Jost root
  `x̂ = 2 / (d + √(d² + 4(n - 1)))` (`main.tex:607-611`).
* `Papers.arxiv_2301_07251.coneBoundState`: the normalized bound eigenstate
  `β₁ ∈ ℓ²(Option V ⊕ ℕ)` of `ℋ_0 = coneAdjOp G` (`main.tex:584-586, 612-616`).

## Main results

* `Papers.arxiv_2301_07251.coneAdjOp_coneBoundState`: exact eigenvalue equation
  `ℋ_0 β₁ = (x̂ + x̂⁻¹) • β₁`.
* `Papers.arxiv_2301_07251.isTailExponentiallyDecaying_coneBoundState`: exponential tail decay of
  `ψ_0(t) = e^{-itℋ_0} β₁` (`main.tex:620-622, 650`).
* `Papers.arxiv_2301_07251.thm_lower_bound`: Theorem 3 (,
  `main.tex:571-582`), proving `|γ k * t_0 k| ≥ c / ε_1 k` eventually for every `c < 1`.
* `Papers.arxiv_2301_07251.thm_lower_bound_nonneg`: signed form `γ k * t_0 k ≥ c / ε_1 k`
  when `0 ≤ γ k * t_0 k` eventually.
* `Papers.arxiv_2301_07251.lollipop_lower_bound`: specialization to `K_n` with `γ = n + O(1)`,
  yielding `|t_0| = Ω(1 / √n)` matching Theorem 1 (`main.tex:683-686`).
* `Papers.arxiv_2301_07251.witness_thm_lollipop`, `Papers.arxiv_2301_07251.witness_golinskii`,
  `Papers.arxiv_2301_07251.witness_thm_lower_bound`: unconditional intended-domain non-vacuity
  witnesses for all main theorems.
-/

public section
noncomputable section

open Complex Filter Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2301_07251

/-! ### 1. Bound Eigenstate `β₁` for `coneWithTail G` (`main.tex:584-623`) -/

/-- The unique root `x̂ = 2 / (d + √(d² + 4(n - 1))) ∈ (0, 1)` of `(1 - n) x² - d x + 1 = 0`
(`main.tex:607-611`). -/
def coneBoundRoot (n d : ℕ) : ℝ :=
  2 / ((d : ℝ) + Real.sqrt ((d : ℝ) ^ 2 + 4 * ((n : ℝ) - 1)))

/-- Bounds `0 < x̂ < 1` and `x̂ ≤ 1 / d` for `coneBoundRoot n d` when `2 ≤ n` and `1 ≤ d`. -/
theorem coneBoundRoot_bounds {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) :
    0 < coneBoundRoot n d ∧ coneBoundRoot n d < 1 ∧ coneBoundRoot n d ≤ (d : ℝ)⁻¹ := by
  have hn_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hd_r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hrad : (d : ℝ) ^ 2 < (d : ℝ) ^ 2 + 4 * ((n : ℝ) - 1) := by linarith
  have hsqrt_gt : (d : ℝ) < Real.sqrt ((d : ℝ) ^ 2 + 4 * ((n : ℝ) - 1)) := by
    calc (d : ℝ) = Real.sqrt ((d : ℝ) ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ < Real.sqrt ((d : ℝ) ^ 2 + 4 * ((n : ℝ) - 1)) := Real.sqrt_lt_sqrt (sq_nonneg _) hrad
  have hden_gt : 2 * (d : ℝ) < (d : ℝ) + Real.sqrt ((d : ℝ) ^ 2 + 4 * ((n : ℝ) - 1)) := by
    linarith
  have hden_pos : 0 < (d : ℝ) + Real.sqrt ((d : ℝ) ^ 2 + 4 * ((n : ℝ) - 1)) := by linarith
  refine ⟨div_pos two_pos hden_pos, ?_, ?_⟩
  · unfold coneBoundRoot
    rw [div_lt_one hden_pos]
    linarith
  · unfold coneBoundRoot
    rw [inv_eq_one_div, div_le_div_iff₀ hden_pos (by linarith)]
    linarith

/-- Quadratic identity `(1 - n) x̂² - d x̂ + 1 = 0` (`main.tex:607`). -/
theorem coneBoundRoot_quadratic {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) :
    (1 - (n : ℝ)) * (coneBoundRoot n d) ^ 2 - (d : ℝ) * coneBoundRoot n d + 1 = 0 := by
  have hn_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hd_r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  let D : ℝ := Real.sqrt ((d : ℝ) ^ 2 + 4 * ((n : ℝ) - 1))
  have hD_sq : D ^ 2 = (d : ℝ) ^ 2 + 4 * ((n : ℝ) - 1) :=
    Real.sq_sqrt (by linarith [sq_nonneg (d : ℝ)])
  have hden : (d : ℝ) + D ≠ 0 := ne_of_gt (by positivity)
  change (1 - (n : ℝ)) * (2 / ((d : ℝ) + D)) ^ 2 - (d : ℝ) * (2 / ((d : ℝ) + D)) + 1 = 0
  field_simp [hden]
  linarith [hD_sq]

/-- Eigenvalue identity `x̂ + x̂⁻¹ = d + n x̂`. -/
theorem coneBoundRoot_add_inv {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) :
    coneBoundRoot n d + (coneBoundRoot n d)⁻¹ = (d : ℝ) + (n : ℝ) * coneBoundRoot n d := by
  have hx_ne : coneBoundRoot n d ≠ 0 := ne_of_gt (coneBoundRoot_bounds hn hd).1
  have hq := coneBoundRoot_quadratic hn hd
  field_simp [hx_ne]
  linarith

/-- Unnormalized Jost bound-state coordinate function on `Option V ⊕ ℕ`. -/
def coneBoundRawFun (V : Type*) [Fintype V] (d : ℕ) : Option V ⊕ ℕ → ℂ
  | Sum.inl (some _) => ((Real.sqrt (Fintype.card V) : ℝ)⁻¹ : ℂ)
  | Sum.inl none => ((Real.sqrt (Fintype.card V) * coneBoundRoot (Fintype.card V) d : ℝ) : ℂ)
  | Sum.inr k =>
      ((Real.sqrt (Fintype.card V) * (coneBoundRoot (Fintype.card V) d) ^ (k + 2) : ℝ) : ℂ)

private theorem hasSum_option_sum_nat {V : Type*} [Fintype V] (f : Option V ⊕ ℕ → ℝ) {b : ℝ}
    (hb : HasSum (fun k : ℕ ↦ f (Sum.inr k)) b) :
    HasSum f ((∑ o : Option V, f (Sum.inl o)) + b) := by
  let f₁ : Option V ⊕ ℕ → ℝ := Function.extend Sum.inl (fun o ↦ f (Sum.inl o)) 0
  let f₂ : Option V ⊕ ℕ → ℝ := Function.extend Sum.inr (fun k ↦ f (Sum.inr k)) 0
  have hf₁ : HasSum f₁ (∑ o : Option V, f (Sum.inl o)) :=
    (hasSum_extend_zero Sum.inl_injective).mpr (hasSum_fintype _)
  have hf₂ : HasSum f₂ b :=
    (hasSum_extend_zero Sum.inr_injective).mpr hb
  have hadd : HasSum (fun x ↦ f₁ x + f₂ x) ((∑ o : Option V, f (Sum.inl o)) + b) :=
    hf₁.add hf₂
  refine hadd.congr_fun fun x ↦ ?_
  cases x with
  | inl o =>
    have h1 : f₁ (Sum.inl o) = f (Sum.inl o) := Sum.inl_injective.extend_apply _ _ o
    have h2 : f₂ (Sum.inl o) = 0 :=
      Function.extend_apply' _ _ _ (by rintro ⟨k, hk⟩; cases hk)
    rw [h1, h2, add_zero]
  | inr k =>
    have h1 : f₁ (Sum.inr k) = 0 :=
      Function.extend_apply' _ _ _ (by rintro ⟨o, ho⟩; cases ho)
    have h2 : f₂ (Sum.inr k) = f (Sum.inr k) := Sum.inr_injective.extend_apply _ _ k
    rw [h1, h2, zero_add]

private theorem hasSum_coneBoundRawFun_sq {V : Type*} [Fintype V] {d : ℕ}
    (hn : 2 ≤ Fintype.card V) (hd : 1 ≤ d) :
    HasSum (fun x : Option V ⊕ ℕ ↦ ‖coneBoundRawFun V d x‖ ^ (2 : ℕ))
      (1 + (Fintype.card V : ℝ) * (coneBoundRoot (Fintype.card V) d) ^ 2 /
        (1 - (coneBoundRoot (Fintype.card V) d) ^ 2)) := by
  have hx := coneBoundRoot_bounds hn hd
  have hx2_lt : (coneBoundRoot (Fintype.card V) d) ^ 2 < 1 := by nlinarith [hx.1, hx.2.1]
  have hgeom : HasSum (fun k : ℕ ↦
      ((Fintype.card V : ℝ) * (coneBoundRoot (Fintype.card V) d) ^ 4) *
        ((coneBoundRoot (Fintype.card V) d) ^ 2) ^ k)
      (((Fintype.card V : ℝ) * (coneBoundRoot (Fintype.card V) d) ^ 4) *
        (1 - (coneBoundRoot (Fintype.card V) d) ^ 2)⁻¹) :=
    (hasSum_geometric_of_lt_one (sq_nonneg _) hx2_lt).mul_left _
  have htail : HasSum (fun k : ℕ ↦ ‖coneBoundRawFun V d (Sum.inr k)‖ ^ (2 : ℕ))
      ((Fintype.card V : ℝ) * (coneBoundRoot (Fintype.card V) d) ^ 4 /
        (1 - (coneBoundRoot (Fintype.card V) d) ^ 2)) := by
    rw [div_eq_mul_inv]
    refine hgeom.congr_fun fun k ↦ ?_
    simp only [coneBoundRawFun, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg _)]
    rw [pow_add, mul_pow, ← pow_mul, mul_comm k 2, pow_mul]
    ring
  have htot := hasSum_option_sum_nat (fun x ↦ ‖coneBoundRawFun V d x‖ ^ (2 : ℕ)) htail
  have hfin : ∑ o : Option V, ‖coneBoundRawFun V d (Sum.inl o)‖ ^ (2 : ℕ) =
      (Fintype.card V : ℝ) * (coneBoundRoot (Fintype.card V) d) ^ 2 + 1 := by
    rw [Fintype.sum_option]
    have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by positivity
    have hV_sum : ∑ v : V, ‖coneBoundRawFun V d (Sum.inl (some v))‖ ^ (2 : ℕ) = 1 := by
      have hcongr : ∀ v : V, ‖coneBoundRawFun V d (Sum.inl (some v))‖ ^ (2 : ℕ) =
          (Fintype.card V : ℝ)⁻¹ := fun v ↦ by
        simp only [coneBoundRawFun, norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_pow, sq_abs,
          Real.sq_sqrt (Nat.cast_nonneg _)]
      rw [Finset.sum_congr rfl (fun v _ ↦ hcongr v), Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_inv_cancel₀ (ne_of_gt hn_pos)]
    have hnone : ‖coneBoundRawFun V d (Sum.inl none)‖ ^ (2 : ℕ) =
        (Fintype.card V : ℝ) * (coneBoundRoot (Fintype.card V) d) ^ 2 := by
      simp only [coneBoundRawFun, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
        Real.sq_sqrt (Nat.cast_nonneg _)]
    rw [hnone, hV_sum]
  have h1mx : 1 - (coneBoundRoot (Fintype.card V) d) ^ 2 ≠ 0 := by linarith
  have hsum_val : (∑ o : Option V, ‖coneBoundRawFun V d (Sum.inl o)‖ ^ (2 : ℕ)) +
      (Fintype.card V : ℝ) * (coneBoundRoot (Fintype.card V) d) ^ 4 /
        (1 - (coneBoundRoot (Fintype.card V) d) ^ 2) =
      1 + (Fintype.card V : ℝ) * (coneBoundRoot (Fintype.card V) d) ^ 2 /
        (1 - (coneBoundRoot (Fintype.card V) d) ^ 2) := by
    rw [hfin]; field_simp [h1mx]; ring
  rwa [hsum_val] at htot

private theorem memℓp_coneBoundRawFun {V : Type*} [Fintype V] {d : ℕ}
    (hn : 2 ≤ Fintype.card V) (hd : 1 ≤ d) :
    Memℓp (coneBoundRawFun V d) 2 := by
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [memℓp_gen_iff h2]
  simpa [ENNReal.toReal_ofNat, Real.rpow_two] using (hasSum_coneBoundRawFun_sq hn hd).summable

/-- Unnormalized bound eigenstate `u ∈ ℓ²(Option V ⊕ ℕ)` of `coneAdjOp G`. -/
def coneBoundRaw (V : Type*) [Fintype V] (d : ℕ) (hn : 2 ≤ Fintype.card V) (hd : 1 ≤ d) :
    lp (fun _ : Option V ⊕ ℕ ↦ ℂ) 2 :=
  ⟨coneBoundRawFun V d, memℓp_coneBoundRawFun hn hd⟩

/-- Exact squared norm of `coneBoundRaw`: `‖u‖² = 1 + n x̂² / (1 - x̂²)`. -/
theorem norm_sq_coneBoundRaw {V : Type*} [Fintype V] {d : ℕ}
    (hn : 2 ≤ Fintype.card V) (hd : 1 ≤ d) :
    ‖coneBoundRaw V d hn hd‖ ^ 2 =
      1 + (Fintype.card V : ℝ) * (coneBoundRoot (Fintype.card V) d) ^ 2 /
        (1 - (coneBoundRoot (Fintype.card V) d) ^ 2) := by
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hsq : ‖coneBoundRaw V d hn hd‖ ^ 2 =
      ∑' x : Option V ⊕ ℕ, ‖coneBoundRawFun V d x‖ ^ (2 : ℕ) := by
    rw [lp.norm_eq_tsum_rpow h2]
    have hnn : 0 ≤ ∑' x : Option V ⊕ ℕ, ‖(coneBoundRaw V d hn hd : Option V ⊕ ℕ → ℂ) x‖ ^
        (2 : ℝ≥0∞).toReal := tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    have hpow : ((∑' x : Option V ⊕ ℕ, ‖(coneBoundRaw V d hn hd : Option V ⊕ ℕ → ℂ) x‖ ^
        (2 : ℝ≥0∞).toReal) ^ (1 / (2 : ℝ≥0∞).toReal)) ^ (2 : ℕ) =
        ∑' x : Option V ⊕ ℕ, ‖(coneBoundRaw V d hn hd : Option V ⊕ ℕ → ℂ) x‖ ^
          (2 : ℝ≥0∞).toReal := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]; simp
    rw [hpow]
    refine tsum_congr fun x ↦ ?_
    simp [coneBoundRaw, ENNReal.toReal_ofNat]
  rw [hsq, (hasSum_coneBoundRawFun_sq hn hd).tsum_eq]

/-- `1 ≤ ‖coneBoundRaw V d hn hd‖`. -/
theorem one_le_norm_coneBoundRaw {V : Type*} [Fintype V] {d : ℕ}
    (hn : 2 ≤ Fintype.card V) (hd : 1 ≤ d) :
    1 ≤ ‖coneBoundRaw V d hn hd‖ := by
  have hx := coneBoundRoot_bounds hn hd
  have hx2_lt : (coneBoundRoot (Fintype.card V) d) ^ 2 < 1 := by nlinarith [hx.1, hx.2.1]
  have hsq : 1 ≤ ‖coneBoundRaw V d hn hd‖ ^ 2 := by
    rw [norm_sq_coneBoundRaw hn hd]
    have : 0 ≤ (Fintype.card V : ℝ) * (coneBoundRoot (Fintype.card V) d) ^ 2 /
        (1 - (coneBoundRoot (Fintype.card V) d) ^ 2) := by
      apply div_nonneg (by positivity) (by linarith)
    linarith
  nlinarith [norm_nonneg (coneBoundRaw V d hn hd)]

/-- Exact squared distance `‖coneBoundRaw - coneInitVec V‖² = n x̂² / (1 - x̂²)`. -/
theorem norm_sq_coneBoundRaw_sub_initVec {V : Type*} [Fintype V] {d : ℕ}
    (hn : 2 ≤ Fintype.card V) (hd : 1 ≤ d) :
    ‖coneBoundRaw V d hn hd - coneInitVec V‖ ^ 2 =
      (Fintype.card V : ℝ) * (coneBoundRoot (Fintype.card V) d) ^ 2 /
        (1 - (coneBoundRoot (Fintype.card V) d) ^ 2) := by
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hsum : Summable (fun x : Option V ⊕ ℕ ↦
      ‖((coneBoundRaw V d hn hd - coneInitVec V : lp (fun _ : Option V ⊕ ℕ ↦ ℂ) 2) :
        Option V ⊕ ℕ → ℂ) x‖ ^ (2 : ℕ)) := by
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp (coneBoundRaw V d hn hd - coneInitVec V)).summable h2
  have hsq : ‖coneBoundRaw V d hn hd - coneInitVec V‖ ^ 2 =
      ∑' x : Option V ⊕ ℕ,
        ‖((coneBoundRaw V d hn hd - coneInitVec V : lp (fun _ : Option V ⊕ ℕ ↦ ℂ) 2) :
          Option V ⊕ ℕ → ℂ) x‖ ^ (2 : ℕ) := by
    rw [lp.norm_eq_tsum_rpow h2]
    have hnn : 0 ≤ ∑' x : Option V ⊕ ℕ,
        ‖((coneBoundRaw V d hn hd - coneInitVec V : lp (fun _ : Option V ⊕ ℕ ↦ ℂ) 2) :
          Option V ⊕ ℕ → ℂ) x‖ ^ (2 : ℝ≥0∞).toReal :=
      tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    have hpow : ((∑' x : Option V ⊕ ℕ,
        ‖((coneBoundRaw V d hn hd - coneInitVec V : lp (fun _ : Option V ⊕ ℕ ↦ ℂ) 2) :
          Option V ⊕ ℕ → ℂ) x‖ ^ (2 : ℝ≥0∞).toReal) ^ (1 / (2 : ℝ≥0∞).toReal)) ^ (2 : ℕ) =
        ∑' x : Option V ⊕ ℕ,
          ‖((coneBoundRaw V d hn hd - coneInitVec V : lp (fun _ : Option V ⊕ ℕ ↦ ℂ) 2) :
            Option V ⊕ ℕ → ℂ) x‖ ^ (2 : ℝ≥0∞).toReal := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]; simp
    rw [hpow]
    refine tsum_congr fun x ↦ ?_
    simp [ENNReal.toReal_ofNat]
  have hx := coneBoundRoot_bounds hn hd
  have hx2_lt : (coneBoundRoot (Fintype.card V) d) ^ 2 < 1 := by nlinarith [hx.1, hx.2.1]
  have htail : HasSum (fun k : ℕ ↦
      ‖((coneBoundRaw V d hn hd - coneInitVec V : lp (fun _ : Option V ⊕ ℕ ↦ ℂ) 2) :
        Option V ⊕ ℕ → ℂ) (Sum.inr k)‖ ^ (2 : ℕ))
      ((Fintype.card V : ℝ) * (coneBoundRoot (Fintype.card V) d) ^ 4 /
        (1 - (coneBoundRoot (Fintype.card V) d) ^ 2)) := by
    have hgeom : HasSum (fun k : ℕ ↦
        ((Fintype.card V : ℝ) * (coneBoundRoot (Fintype.card V) d) ^ 4) *
          ((coneBoundRoot (Fintype.card V) d) ^ 2) ^ k)
        (((Fintype.card V : ℝ) * (coneBoundRoot (Fintype.card V) d) ^ 4) *
          (1 - (coneBoundRoot (Fintype.card V) d) ^ 2)⁻¹) :=
      (hasSum_geometric_of_lt_one (sq_nonneg _) hx2_lt).mul_left _
    rw [div_eq_mul_inv]
    refine hgeom.congr_fun fun k ↦ ?_
    rw [lp.coeFn_sub, Pi.sub_apply, coneInitVec_apply, sub_zero]
    change ‖coneBoundRawFun V d (Sum.inr k)‖ ^ (2 : ℕ) = _
    simp only [coneBoundRawFun, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg _)]
    rw [pow_add, mul_pow, ← pow_mul, mul_comm k 2, pow_mul]
    ring
  have htot := hasSum_option_sum_nat
    (fun x ↦ ‖((coneBoundRaw V d hn hd - coneInitVec V : lp (fun _ : Option V ⊕ ℕ ↦ ℂ) 2) :
      Option V ⊕ ℕ → ℂ) x‖ ^ (2 : ℕ)) htail
  rw [hsq, htot.tsum_eq, Fintype.sum_option]
  have hV_zero : ∑ v : V,
      ‖((coneBoundRaw V d hn hd - coneInitVec V : lp (fun _ : Option V ⊕ ℕ ↦ ℂ) 2) :
        Option V ⊕ ℕ → ℂ) (Sum.inl (some v))‖ ^ (2 : ℕ) = 0 := by
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    rw [lp.coeFn_sub, Pi.sub_apply, coneInitVec_apply]
    change ‖coneBoundRawFun V d (Sum.inl (some v)) -
      ((Real.sqrt (Fintype.card V) : ℝ)⁻¹ : ℂ)‖ ^ (2 : ℕ) = 0
    simp [coneBoundRawFun]
  have hnone :
      ‖((coneBoundRaw V d hn hd - coneInitVec V : lp (fun _ : Option V ⊕ ℕ ↦ ℂ) 2) :
        Option V ⊕ ℕ → ℂ) (Sum.inl none)‖ ^ (2 : ℕ) =
      (Fintype.card V : ℝ) * (coneBoundRoot (Fintype.card V) d) ^ 2 := by
    rw [lp.coeFn_sub, Pi.sub_apply, coneInitVec_apply, sub_zero]
    change ‖coneBoundRawFun V d (Sum.inl none)‖ ^ (2 : ℕ) = _
    simp only [coneBoundRawFun, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [hV_zero, hnone, add_zero]
  have h1mx : 1 - (coneBoundRoot (Fintype.card V) d) ^ 2 ≠ 0 := by linarith
  field_simp [h1mx]
  ring

/-- Normalized bound eigenstate `β₁ ∈ ℓ²(Option V ⊕ ℕ)` of `ℋ_0 = coneAdjOp G`
(`main.tex:584-586, 612-616`). -/
def coneBoundState (V : Type*) [Fintype V] (d : ℕ) (hn : 2 ≤ Fintype.card V) (hd : 1 ≤ d) :
    lp (fun _ : Option V ⊕ ℕ ↦ ℂ) 2 :=
  ((‖coneBoundRaw V d hn hd‖⁻¹ : ℝ) : ℂ) • coneBoundRaw V d hn hd

/-- `coneBoundState` has unit norm. -/
theorem norm_coneBoundState {V : Type*} [Fintype V] {d : ℕ}
    (hn : 2 ≤ Fintype.card V) (hd : 1 ≤ d) :
    ‖coneBoundState V d hn hd‖ = 1 := by
  have hge := one_le_norm_coneBoundRaw (V := V) hn hd
  have hpos : 0 < ‖coneBoundRaw V d hn hd‖ := by linarith
  unfold coneBoundState
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
    inv_mul_cancel₀ (ne_of_gt hpos)]

/-- Exact eigenvalue equation for `coneBoundRaw` under `coneAdjOp G` for any `d`-regular graph. -/
private theorem coneAdjOp_coneBoundRaw {V : Type*} [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (hn : 2 ≤ Fintype.card V) (hd : 1 ≤ d) :
    coneAdjOp G (coneBoundRaw V d hn hd) =
      (((coneBoundRoot (Fintype.card V) d + (coneBoundRoot (Fintype.card V) d)⁻¹ : ℝ) : ℂ)) •
        coneBoundRaw V d hn hd := by
  classical
  let n : ℕ := Fintype.card V
  let x : ℝ := coneBoundRoot n d
  have hx_pos : 0 < x := (coneBoundRoot_bounds hn hd).1
  have hx_ne : x ≠ 0 := ne_of_gt hx_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hs_ne : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hn_pos)
  have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  have hlam : x + x⁻¹ = (d : ℝ) + (n : ℝ) * x := coneBoundRoot_add_inv hn hd
  ext v
  rw [coneAdjOp_apply_sum, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  change ∑ y ∈ (isLocallyFinite_graphWithTail (coneGraph G) none v).toFinset,
      coneBoundRawFun V d y = ((x + x⁻¹ : ℝ) : ℂ) * coneBoundRawFun V d v
  cases v with
  | inl o =>
    cases o with
    | some u =>
      have hset : (isLocallyFinite_graphWithTail (coneGraph G) none (Sum.inl (some u))).toFinset =
          insert (Sum.inl none) ((G.neighborFinset u).image (fun y ↦ Sum.inl (some y))) := by
        ext z
        simp only [Set.Finite.mem_toFinset, SimpleGraph.mem_neighborSet, Finset.mem_insert,
          Finset.mem_image, SimpleGraph.mem_neighborFinset, ← coneWithTail_eq]
        have hadj := coneWithTail_adj_inl_some G u
        cases z with
        | inl oz =>
          cases oz with
          | none =>
            have h1 : (coneWithTail G).Adj (Sum.inl (some u)) (Sum.inl none) := hadj.2.1
            exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ h1⟩
          | some w =>
            have h1 : (coneWithTail G).Adj (Sum.inl (some u)) (Sum.inl (some w)) ↔ G.Adj u w :=
              hadj.1 w
            constructor
            · intro h; exact Or.inr ⟨w, h1.mp h, rfl⟩
            · rintro (h | ⟨y, hy, hyw⟩)
              · cases h
              · cases hyw; exact h1.mpr hy
        | inr k =>
          have h1 : ¬ (coneWithTail G).Adj (Sum.inl (some u)) (Sum.inr k) := hadj.2.2 k
          constructor
          · intro h; exact False.elim (h1 h)
          · rintro (h | ⟨y, _, hy⟩)
            · cases h
            · cases hy
      have hnotmem : (Sum.inl none : Option V ⊕ ℕ) ∉
          (G.neighborFinset u).image (fun y ↦ Sum.inl (some y)) := by
        simp only [Finset.mem_image, not_exists, not_and]
        intro y _ h; cases h
      rw [hset, Finset.sum_insert hnotmem, Finset.sum_image (by
        intro a _ b _ h; cases h; rfl)]
      have hcongr : ∀ y ∈ G.neighborFinset u,
          coneBoundRawFun V d (Sum.inl (some y)) = ((Real.sqrt (n : ℝ) : ℝ)⁻¹ : ℂ) := fun _ _ ↦ rfl
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree,
        hreg.degree_eq u, nsmul_eq_mul]
      change ((Real.sqrt (n : ℝ) * x : ℝ) : ℂ) + (d : ℂ) * ((Real.sqrt (n : ℝ) : ℝ)⁻¹ : ℂ) =
        ((x + x⁻¹ : ℝ) : ℂ) * ((Real.sqrt (n : ℝ) : ℝ)⁻¹ : ℂ)
      rw [hlam]
      have hreal : Real.sqrt (n : ℝ) * x + (d : ℝ) * (Real.sqrt (n : ℝ))⁻¹ =
          ((d : ℝ) + (n : ℝ) * x) * (Real.sqrt (n : ℝ))⁻¹ := by
        field_simp [hs_ne]; rw [hsq]; ring
      rw [← Complex.ofReal_inv]
      exact_mod_cast hreal
    | none =>
      have hset : (isLocallyFinite_graphWithTail (coneGraph G) none (Sum.inl none)).toFinset =
          insert (Sum.inr 0) (Finset.univ.image (fun y : V ↦ Sum.inl (some y))) := by
        ext z
        simp only [Set.Finite.mem_toFinset, SimpleGraph.mem_neighborSet, Finset.mem_insert,
          Finset.mem_image, Finset.mem_univ, true_and, ← coneWithTail_eq]
        have hadj := coneWithTail_adj_inl_none G
        cases z with
        | inl oz =>
          cases oz with
          | none =>
            have h1 : ¬ (coneWithTail G).Adj (Sum.inl none) (Sum.inl none) := hadj.2.1
            constructor
            · intro h; exact False.elim (h1 h)
            · rintro (h | ⟨y, hy⟩)
              · cases h
              · cases hy
          | some w =>
            exact ⟨fun _ ↦ Or.inr ⟨w, rfl⟩, fun _ ↦ hadj.1 w⟩
        | inr k =>
          have h1 : (coneWithTail G).Adj (Sum.inl none) (Sum.inr k) ↔ k = 0 := hadj.2.2 k
          constructor
          · intro h; exact Or.inl (by rw [h1.mp h])
          · rintro (h | ⟨y, hy⟩)
            · cases h; exact h1.mpr rfl
            · cases hy
      have hnotmem : (Sum.inr 0 : Option V ⊕ ℕ) ∉
          Finset.univ.image (fun y : V ↦ Sum.inl (some y)) := by
        simp only [Finset.mem_image, not_exists, not_and]
        intro y _ h; cases h
      rw [hset, Finset.sum_insert hnotmem, Finset.sum_image (by
        intro a _ b _ h; cases h; rfl)]
      have hcongr : ∀ y ∈ (Finset.univ : Finset V),
          coneBoundRawFun V d (Sum.inl (some y)) = ((Real.sqrt (n : ℝ) : ℝ)⁻¹ : ℂ) := fun _ _ ↦ rfl
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change ((Real.sqrt (n : ℝ) * x ^ 2 : ℝ) : ℂ) + (n : ℂ) * ((Real.sqrt (n : ℝ) : ℝ)⁻¹ : ℂ) =
        ((x + x⁻¹ : ℝ) : ℂ) * ((Real.sqrt (n : ℝ) * x : ℝ) : ℂ)
      have hreal : Real.sqrt (n : ℝ) * x ^ 2 + (n : ℝ) * (Real.sqrt (n : ℝ))⁻¹ =
          (x + x⁻¹) * (Real.sqrt (n : ℝ) * x) := by
        field_simp [hs_ne, hx_ne]; rw [hsq]; ring
      rw [← Complex.ofReal_inv]
      exact_mod_cast hreal
  | inr k =>
    cases k with
    | zero =>
      have hset : (isLocallyFinite_graphWithTail (coneGraph G) none (Sum.inr 0)).toFinset =
          {Sum.inl none, Sum.inr 1} := by
        ext z
        simp only [Set.Finite.mem_toFinset, SimpleGraph.mem_neighborSet, Finset.mem_insert,
          Finset.mem_singleton, ← coneWithTail_eq]
        have hadj := coneWithTail_adj_inr G 0
        cases z with
        | inl oz =>
          cases oz with
          | none =>
            exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ hadj.2.1.mpr rfl⟩
          | some w =>
            constructor
            · intro h; exact False.elim (hadj.1 w h)
            · rintro (h | h) <;> cases h
        | inr m =>
          have h1 : (coneWithTail G).Adj (Sum.inr 0) (Sum.inr m) ↔ m = 1 ∨ 0 = m + 1 := hadj.2.2 m
          constructor
          · intro h
            rcases h1.mp h with rfl | h0
            · exact Or.inr rfl
            · omega
          · rintro (h | h)
            · cases h
            · cases h; exact h1.mpr (Or.inl rfl)
      have hne : (Sum.inl none : Option V ⊕ ℕ) ≠ Sum.inr 1 := by simp
      rw [hset, Finset.sum_pair hne]
      change ((Real.sqrt (n : ℝ) * x : ℝ) : ℂ) + ((Real.sqrt (n : ℝ) * x ^ 3 : ℝ) : ℂ) =
        ((x + x⁻¹ : ℝ) : ℂ) * ((Real.sqrt (n : ℝ) * x ^ 2 : ℝ) : ℂ)
      have hreal : Real.sqrt (n : ℝ) * x + Real.sqrt (n : ℝ) * x ^ 3 =
          (x + x⁻¹) * (Real.sqrt (n : ℝ) * x ^ 2) := by
        field_simp [hx_ne]; ring
      exact_mod_cast hreal
    | succ m =>
      have hset : (isLocallyFinite_graphWithTail (coneGraph G) none (Sum.inr (m + 1))).toFinset =
          {Sum.inr m, Sum.inr (m + 2)} := by
        ext z
        simp only [Set.Finite.mem_toFinset, SimpleGraph.mem_neighborSet, Finset.mem_insert,
          Finset.mem_singleton, ← coneWithTail_eq]
        have hadj := coneWithTail_adj_inr G (m + 1)
        cases z with
        | inl oz =>
          cases oz with
          | none =>
            constructor
            · intro h; have := hadj.2.1.mp h; omega
            · rintro (h | h) <;> cases h
          | some w =>
            constructor
            · intro h; exact False.elim (hadj.1 w h)
            · rintro (h | h) <;> cases h
        | inr j =>
          have h1 : (coneWithTail G).Adj (Sum.inr (m + 1)) (Sum.inr j) ↔
              j = m + 2 ∨ m + 1 = j + 1 := hadj.2.2 j
          constructor
          · intro h
            rcases h1.mp h with rfl | h0
            · exact Or.inr rfl
            · exact Or.inl (by congr 1; omega)
          · rintro (h | h)
            · cases h; exact h1.mpr (Or.inr rfl)
            · cases h; exact h1.mpr (Or.inl rfl)
      have hne : (Sum.inr m : Option V ⊕ ℕ) ≠ Sum.inr (m + 2) := by simp
      rw [hset, Finset.sum_pair hne]
      change ((Real.sqrt (n : ℝ) * x ^ (m + 2) : ℝ) : ℂ) +
          ((Real.sqrt (n : ℝ) * x ^ (m + 4) : ℝ) : ℂ) =
        ((x + x⁻¹ : ℝ) : ℂ) * ((Real.sqrt (n : ℝ) * x ^ (m + 3) : ℝ) : ℂ)
      have hreal : Real.sqrt (n : ℝ) * x ^ (m + 2) + Real.sqrt (n : ℝ) * x ^ (m + 4) =
          (x + x⁻¹) * (Real.sqrt (n : ℝ) * x ^ (m + 3)) := by
        field_simp [hx_ne]; ring
      exact_mod_cast hreal

/-- Exact eigenvalue equation `ℋ_0 β₁ = (x̂ + x̂⁻¹) • β₁` (`main.tex:584-586`). -/
theorem coneAdjOp_coneBoundState {V : Type*} [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (hn : 2 ≤ Fintype.card V) (hd : 1 ≤ d) :
    coneAdjOp G (coneBoundState V d hn hd) =
      (((coneBoundRoot (Fintype.card V) d + (coneBoundRoot (Fintype.card V) d)⁻¹ : ℝ) : ℂ)) •
        coneBoundState V d hn hd := by
  unfold coneBoundState
  rw [map_smul, coneAdjOp_coneBoundRaw hreg hn hd, smul_comm]

/-- Exact overlap bound `|⟨e_w, β₁⟩| ≤ ε₁ = |V|^{-1/2}` (`main.tex:645, 674`). -/
theorem norm_inner_coneBoundState_le {V : Type*} [Fintype V] {d : ℕ}
    (hn : 2 ≤ Fintype.card V) (hd : 1 ≤ d) (w : V) :
    ‖⟪basisVec (Sum.inl (some w) : Option V ⊕ ℕ), coneBoundState V d hn hd⟫_ℂ‖ ≤
      (Real.sqrt (Fintype.card V))⁻¹ := by
  have hge := one_le_norm_coneBoundRaw (V := V) hn hd
  have hpos : 0 < ‖coneBoundRaw V d hn hd‖ := by linarith
  have hinv_le : ‖coneBoundRaw V d hn hd‖⁻¹ ≤ 1 := by
    rw [inv_le_one_iff₀]; exact Or.inr hge
  unfold coneBoundState
  rw [inner_basisVec_left, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  change ‖((‖coneBoundRaw V d hn hd‖⁻¹ : ℝ) : ℂ) * ((Real.sqrt (Fintype.card V) : ℝ)⁻¹ : ℂ)‖ ≤ _
  rw [norm_mul, norm_inv, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hpos), abs_of_nonneg (Real.sqrt_nonneg _)]
  calc ‖coneBoundRaw V d hn hd‖⁻¹ * (Real.sqrt (Fintype.card V))⁻¹
      ≤ 1 * (Real.sqrt (Fintype.card V))⁻¹ := by gcongr
    _ = (Real.sqrt (Fintype.card V))⁻¹ := one_mul _

/-- Distance bound `‖β₁ - z₁‖ ≤ 2 √(n x̂² / (1 - x̂²))` (`main.tex:585, 616`). -/
theorem norm_coneBoundState_sub_initVec_le {V : Type*} [Fintype V] {d : ℕ}
    (hn : 2 ≤ Fintype.card V) (hd : 1 ≤ d) :
    ‖coneBoundState V d hn hd - coneInitVec V‖ ≤
      2 * Real.sqrt ((Fintype.card V : ℝ) * (coneBoundRoot (Fintype.card V) d) ^ 2 /
        (1 - (coneBoundRoot (Fintype.card V) d) ^ 2)) := by
  let u := coneBoundRaw V d hn hd
  let r := (Fintype.card V : ℝ) * (coneBoundRoot (Fintype.card V) d) ^ 2 /
    (1 - (coneBoundRoot (Fintype.card V) d) ^ 2)
  have hu_ge : 1 ≤ ‖u‖ := one_le_norm_coneBoundRaw hn hd
  have hu_pos : 0 < ‖u‖ := by linarith
  have hu_sq : ‖u‖ ^ 2 = 1 + r := norm_sq_coneBoundRaw hn hd
  have hdiff_sq : ‖u - coneInitVec V‖ ^ 2 = r := norm_sq_coneBoundRaw_sub_initVec hn hd
  have hr_nn : 0 ≤ r := by rw [← hdiff_sq]; exact sq_nonneg _
  have h1 : ‖coneBoundState V d hn hd - u‖ ≤ Real.sqrt r := by
    have heq : coneBoundState V d hn hd - u = (((‖u‖⁻¹ - 1 : ℝ) : ℂ)) • u := by
      change (((‖u‖⁻¹ : ℝ) : ℂ)) • u - u = (((‖u‖⁻¹ - 1 : ℝ) : ℂ)) • u
      rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
    rw [heq, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have hinv_le : ‖u‖⁻¹ ≤ 1 := by rw [inv_le_one_iff₀]; exact Or.inr hu_ge
    rw [abs_of_nonpos (by linarith)]
    have hsimp : -(‖u‖⁻¹ - 1) * ‖u‖ = ‖u‖ - 1 := by field_simp [ne_of_gt hu_pos]; ring
    rw [hsimp]
    have hsq_le : (‖u‖ - 1) ^ 2 ≤ r := by nlinarith
    rw [← Real.sqrt_sq (by linarith : 0 ≤ ‖u‖ - 1)]
    exact Real.sqrt_le_sqrt hsq_le
  have h2 : ‖u - coneInitVec V‖ = Real.sqrt r := by
    rw [← hdiff_sq, Real.sqrt_sq (norm_nonneg _)]
  calc ‖coneBoundState V d hn hd - coneInitVec V‖
      = ‖(coneBoundState V d hn hd - u) + (u - coneInitVec V)‖ := by abel_nf
    _ ≤ ‖coneBoundState V d hn hd - u‖ + ‖u - coneInitVec V‖ := norm_add_le _ _
    _ ≤ Real.sqrt r + Real.sqrt r := by rw [h2]; linarith
    _ = 2 * Real.sqrt r := by ring

/-- Exponential tail decay of `ψ_0(t) = e^{-itℋ_0} β₁` (`main.tex:620-622, 650`). -/
theorem isTailExponentiallyDecaying_coneBoundState {V : Type*} [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (hn : 2 ≤ Fintype.card V) (hd : 1 ≤ d) :
    IsTailExponentiallyDecaying
      (fun t ↦ quantumWalk (coneAdjOp G) t (coneBoundState V d hn hd)) := by
  have hx := coneBoundRoot_bounds hn hd
  let x := coneBoundRoot (Fintype.card V) d
  have hx0 : 0 ≤ x := le_of_lt hx.1
  have hge := one_le_norm_coneBoundRaw (V := V) hn hd
  have hpos : 0 < ‖coneBoundRaw V d hn hd‖ := by linarith
  rw [isTailExponentiallyDecaying_iff]
  refine ⟨0, Real.sqrt (Fintype.card V) * x ^ 2, x, by positivity, hx0, hx.2.1, ?_⟩
  intro t m _
  rw [quantumWalk_apply_eigenvector (coneAdjOp_coneBoundState hreg hn hd) t,
    inner_smul_right, norm_mul]
  have hphase : ‖Complex.exp (-Complex.I * (t : ℂ) *
      (((x + x⁻¹ : ℝ) : ℂ)))‖ = 1 := by
    have h : -Complex.I * (t : ℂ) * (((x + x⁻¹ : ℝ) : ℂ)) =
        ((-(t * (x + x⁻¹)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [h]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [hphase, one_mul, inner_basisVec_left]
  unfold coneBoundState
  rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  change ‖((‖coneBoundRaw V d hn hd‖⁻¹ : ℝ) : ℂ) *
    ((Real.sqrt (Fintype.card V) * x ^ (m + 2) : ℝ) : ℂ)‖ ≤ _
  have hterm_nn : 0 ≤ Real.sqrt (Fintype.card V) * x ^ (m + 2) :=
    mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hx0 _)
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hpos), abs_of_nonneg hterm_nn]
  have hinv_le : ‖coneBoundRaw V d hn hd‖⁻¹ ≤ 1 := by rw [inv_le_one_iff₀]; exact Or.inr hge
  calc ‖coneBoundRaw V d hn hd‖⁻¹ * (Real.sqrt (Fintype.card V) * x ^ (m + 2))
      ≤ 1 * (Real.sqrt (Fintype.card V) * x ^ (m + 2)) := by gcongr
    _ = Real.sqrt (Fintype.card V) * x ^ 2 * x ^ m := by rw [one_mul, pow_add]; ring

/-! ### 2. Farhi–Gutmann Derivative Bound (`main.tex:632-678`) -/

/-- For any bounded self-adjoint `H₀` and oracle weight `γ`, the squared distance
`M(t) = ‖e^{-it(H₀ + γ P_w)} β - e^{-itH₀} β‖²` satisfies `M'(t) = 2 γ Im⟨P_w ψ_w(t), ψ_0(t)⟩`
(`main.tex:642-673`). -/
theorem hasDerivAt_norm_sq_quantumWalk_sub {V : Type*}
    {H₀ : lp (fun _ : V ↦ ℂ) 2 →L[ℂ] lp (fun _ : V ↦ ℂ) 2} (hH₀ : IsSelfAdjoint H₀)
    (γ : ℝ) (w : V) (β : lp (fun _ : V ↦ ℂ) 2) (t : ℝ) :
    HasDerivAt
      (fun u : ℝ ↦
        ‖quantumWalk (searchHamiltonian H₀ γ w) u β - quantumWalk H₀ u β‖ ^ 2)
      (2 * γ * (⟪rankOneProj w (quantumWalk (searchHamiltonian H₀ γ w) t β),
        quantumWalk H₀ t β⟫_ℂ).im) t := by
  let Hw := searchHamiltonian H₀ γ w
  have hHw : IsSelfAdjoint Hw := isSelfAdjoint_searchHamiltonian hH₀ γ w
  let ψw : ℝ → lp (fun _ : V ↦ ℂ) 2 := fun u ↦ quantumWalk Hw u β
  let ψ0 : ℝ → lp (fun _ : V ↦ ℂ) 2 := fun u ↦ quantumWalk H₀ u β
  have hM_eq : ∀ u : ℝ, ‖ψw u - ψ0 u‖ ^ 2 = 2 * ‖β‖ ^ 2 - 2 * (⟪ψw u, ψ0 u⟫_ℂ).re := fun u ↦ by
    rw [norm_sub_sq (𝕜 := ℂ), RCLike.re_to_complex,
      norm_quantumWalk_apply_of_isSelfAdjoint hHw,
      norm_quantumWalk_apply_of_isSelfAdjoint hH₀]
    ring
  have hd_w : HasDerivAt ψw ((-Complex.I) • Hw (ψw t)) t := hasDerivAt_quantumWalk_apply Hw β t
  have hd_0 : HasDerivAt ψ0 ((-Complex.I) • H₀ (ψ0 t)) t := hasDerivAt_quantumWalk_apply H₀ β t
  have hd_inner : HasDerivAt (fun u : ℝ ↦ ⟪ψw u, ψ0 u⟫_ℂ)
      (⟪ψw t, (-Complex.I) • H₀ (ψ0 t)⟫_ℂ + ⟪(-Complex.I) • Hw (ψw t), ψ0 t⟫_ℂ) t :=
    HasDerivAt.inner ℂ hd_w hd_0
  have hre : HasDerivAt (fun u : ℝ ↦ (⟪ψw u, ψ0 u⟫_ℂ).re)
      ((⟪ψw t, (-Complex.I) • H₀ (ψ0 t)⟫_ℂ + ⟪(-Complex.I) • Hw (ψw t), ψ0 t⟫_ℂ).re) t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd_inner
  have hM_deriv : HasDerivAt (fun u : ℝ ↦ 2 * ‖β‖ ^ 2 - 2 * (⟪ψw u, ψ0 u⟫_ℂ).re)
      (0 - 2 * (⟪ψw t, (-Complex.I) • H₀ (ψ0 t)⟫_ℂ +
        ⟪(-Complex.I) • Hw (ψw t), ψ0 t⟫_ℂ).re) t :=
    (hasDerivAt_const t (2 * ‖β‖ ^ 2)).sub (hre.const_mul 2)
  have hsimp :
      ⟪ψw t, (-Complex.I) • H₀ (ψ0 t)⟫_ℂ + ⟪(-Complex.I) • Hw (ψw t), ψ0 t⟫_ℂ =
        Complex.I * (γ : ℂ) * ⟪rankOneProj w (ψw t), ψ0 t⟫_ℂ := by
    have hsym := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hH₀) (ψw t) (ψ0 t)
    change ⟪H₀ (ψw t), ψ0 t⟫_ℂ = ⟪ψw t, H₀ (ψ0 t)⟫_ℂ at hsym
    have hHw_val : Hw (ψw t) = H₀ (ψw t) + (γ : ℂ) • rankOneProj w (ψw t) :=
      searchHamiltonian_apply H₀ γ w (ψw t)
    rw [hHw_val, inner_smul_right, inner_smul_left, inner_add_left, inner_smul_left, ← hsym]
    simp only [map_neg, Complex.conj_I, neg_neg, Complex.conj_ofReal]
    ring
  have hval : 0 - 2 * (⟪ψw t, (-Complex.I) • H₀ (ψ0 t)⟫_ℂ +
      ⟪(-Complex.I) • Hw (ψw t), ψ0 t⟫_ℂ).re =
      2 * γ * (⟪rankOneProj w (ψw t), ψ0 t⟫_ℂ).im := by
    rw [hsimp]
    have him : (Complex.I * (γ : ℂ) * ⟪rankOneProj w (ψw t), ψ0 t⟫_ℂ).re =
        -γ * (⟪rankOneProj w (ψw t), ψ0 t⟫_ℂ).im := by
      have hmul : Complex.I * (γ : ℂ) * ⟪rankOneProj w (ψw t), ψ0 t⟫_ℂ =
          (γ : ℂ) * (Complex.I * ⟪rankOneProj w (ψw t), ψ0 t⟫_ℂ) := by ring
      rw [hmul, Complex.re_ofReal_mul, Complex.I_mul]
      simp
    rw [him]
    ring
  rw [hval] at hM_deriv
  exact hM_deriv.congr_of_eventuallyEq (Eventually.of_forall hM_eq)

/-- Integral / MVT upper bound `‖e^{-it₀(H₀ + γ P_w)} β - e^{-it₀H₀} β‖² ≤ 2 |γ t₀| |⟨e_w, β⟩|`
when `β` is a unit eigenvector of `H₀` with real eigenvalue (`main.tex:674-677`). -/
theorem norm_sq_quantumWalk_sub_le {V : Type*}
    {H₀ : lp (fun _ : V ↦ ℂ) 2 →L[ℂ] lp (fun _ : V ↦ ℂ) 2} (hH₀ : IsSelfAdjoint H₀)
    {β : lp (fun _ : V ↦ ℂ) 2} {lam : ℝ} (hβ_eig : H₀ β = (lam : ℂ) • β) (hβ_norm : ‖β‖ = 1)
    (γ t₀ : ℝ) (w : V) :
    ‖quantumWalk (searchHamiltonian H₀ γ w) t₀ β - quantumWalk H₀ t₀ β‖ ^ 2 ≤
      2 * |γ * t₀| * ‖⟪basisVec w, β⟫_ℂ‖ := by
  let Hw := searchHamiltonian H₀ γ w
  have hHw : IsSelfAdjoint Hw := isSelfAdjoint_searchHamiltonian hH₀ γ w
  let M : ℝ → ℝ := fun u ↦ ‖quantumWalk Hw u β - quantumWalk H₀ u β‖ ^ 2
  let M' : ℝ → ℝ := fun u ↦
    2 * γ * (⟪rankOneProj w (quantumWalk Hw u β), quantumWalk H₀ u β⟫_ℂ).im
  have hderiv : ∀ u ∈ (Set.univ : Set ℝ), HasDerivWithinAt M (M' u) Set.univ u := fun u _ ↦
    (hasDerivAt_norm_sq_quantumWalk_sub hH₀ γ w β u).hasDerivWithinAt
  have hbound : ∀ u ∈ (Set.univ : Set ℝ), ‖M' u‖ ≤ 2 * |γ| * ‖⟪basisVec w, β⟫_ℂ‖ := by
    intro u _
    rw [Real.norm_eq_abs]
    dsimp only [M']
    have hsym := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (isSelfAdjoint_rankOneProj w)) (quantumWalk Hw u β) (quantumWalk H₀ u β)
    change ⟪rankOneProj w (quantumWalk Hw u β), quantumWalk H₀ u β⟫_ℂ =
      ⟪quantumWalk Hw u β, rankOneProj w (quantumWalk H₀ u β)⟫_ℂ at hsym
    have him : |(⟪rankOneProj w (quantumWalk Hw u β), quantumWalk H₀ u β⟫_ℂ).im| ≤
        ‖⟪basisVec w, β⟫_ℂ‖ := by
      rw [hsym]
      calc |(⟪quantumWalk Hw u β, rankOneProj w (quantumWalk H₀ u β)⟫_ℂ).im|
          ≤ ‖⟪quantumWalk Hw u β, rankOneProj w (quantumWalk H₀ u β)⟫_ℂ‖ :=
            Complex.abs_im_le_norm _
        _ ≤ ‖quantumWalk Hw u β‖ * ‖rankOneProj w (quantumWalk H₀ u β)‖ := norm_inner_le_norm _ _
        _ = 1 * ‖(quantumWalk H₀ u β : V → ℂ) w‖ := by
            rw [norm_quantumWalk_apply_of_isSelfAdjoint hHw, hβ_norm, norm_rankOneProj_apply]
        _ = ‖⟪basisVec w, quantumWalk H₀ u β⟫_ℂ‖ := by rw [one_mul, inner_basisVec_left]
        _ = ‖⟪basisVec w, β⟫_ℂ‖ := by
            rw [quantumWalk_apply_eigenvector hβ_eig u, inner_smul_right, norm_mul]
            have hphase : ‖Complex.exp (-Complex.I * (u : ℂ) * (lam : ℂ))‖ = 1 := by
              have h : -Complex.I * (u : ℂ) * (lam : ℂ) =
                  ((-(u * lam) : ℝ) : ℂ) * Complex.I := by push_cast; ring
              rw [h]
              exact Complex.norm_exp_ofReal_mul_I _
            rw [hphase, one_mul]
    rw [abs_mul, abs_mul, abs_of_pos two_pos]
    gcongr
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound convex_univ
    (Set.mem_univ (0 : ℝ)) (Set.mem_univ t₀)
  have hM0 : M 0 = 0 := by simp [M]
  have hM_nn : 0 ≤ M t₀ := sq_nonneg _
  rw [hM0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hM_nn] at hmvt
  calc M t₀ ≤ 2 * |γ| * ‖⟪basisVec w, β⟫_ℂ‖ * |t₀| := hmvt
    _ = 2 * |γ * t₀| * ‖⟪basisVec w, β⟫_ℂ‖ := by rw [abs_mul]; ring

/-! ### 3. Theorem 3 (, `main.tex:571-582`) -/

/-- **Theorem 3 (, `main.tex:571-582`)**: Let `G_k` be a sequence of
`(n_k, d_k)`-regular graphs with `n_k → ∞` and `d_k = ω(√n_k)`, and let `ℋ_0 = coneAdjOp (G k)`
be the adjacency operator of `Ĝ_k(P_∞)`. If `‖e^{-i t_0 (ℋ_0 + γ P_w)} z_1 - ζ e_w‖² → 0` for
phases `ζ k ∈ U(1)` and target vertices `w k`, then for every `c < 1` we eventually have
`|γ k * t_0 k| ≥ c / ε_1 k`, where `ε_1 k = |⟨e_{w k}, z_1 k⟩| = 1 / √n_k`. -/
theorem thm_lower_bound
    {V : ℕ → Type*} [∀ k, Fintype (V k)]
    (G : ∀ k, SimpleGraph (V k)) [∀ k, (G k).LocallyFinite]
    (d : ℕ → ℕ) (hreg : ∀ k, (G k).IsRegularOfDegree (d k))
    (hcard : Tendsto (fun k ↦ Fintype.card (V k)) atTop atTop)
    (hd : Tendsto (fun k ↦ (d k : ℝ) / Real.sqrt (Fintype.card (V k))) atTop atTop)
    (w : ∀ k, V k) (t₀ γ : ℕ → ℝ) (ζ : ℕ → ℂ) (hζ : ∀ k, ‖ζ k‖ = 1)
    (hsearch : Tendsto (fun k ↦
      ‖quantumWalk (coneSearchHamiltonian (G k) (γ k) (w k)) (t₀ k) (coneInitVec (V k)) -
        ζ k • basisVec (Sum.inl (some (w k)) : Option (V k) ⊕ ℕ)‖ ^ 2) atTop (𝓝 0)) :
    ∀ c : ℝ, c < 1 → ∀ᶠ k : ℕ in atTop,
      c / ‖⟪basisVec (Sum.inl (some (w k)) : Option (V k) ⊕ ℕ), coneInitVec (V k)⟫_ℂ‖ ≤
        |γ k * t₀ k| := by
  have hcard2 : ∀ᶠ k : ℕ in atTop, 2 ≤ Fintype.card (V k) :=
    hcard.eventually (eventually_ge_atTop 2)
  have hd_ge1 : ∀ᶠ k : ℕ in atTop, 1 ≤ d k := by
    have hgt := hd.eventually (eventually_gt_atTop (1 : ℝ))
    filter_upwards [hcard2, hgt] with k hk hdk
    have hs_pos : 0 < Real.sqrt (Fintype.card (V k)) := Real.sqrt_pos.mpr (by positivity)
    have h1 : Real.sqrt (Fintype.card (V k)) < (d k : ℝ) := (one_lt_div hs_pos).mp hdk
    have hs1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card (V k)) := by
      rw [Real.one_le_sqrt]; exact_mod_cast (by omega : 1 ≤ Fintype.card (V k))
    have hd_pos : (0 : ℝ) < (d k : ℝ) := by linarith
    exact_mod_cast (Nat.pos_of_ne_zero (by
      intro hz; rw [hz, Nat.cast_zero] at hd_pos; linarith))
  have hε₁_zero : Tendsto (fun k ↦ (Real.sqrt (Fintype.card (V k)))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hcard))
  have herr_zero : Tendsto (fun k ↦
      ‖quantumWalk (coneSearchHamiltonian (G k) (γ k) (w k)) (t₀ k) (coneInitVec (V k)) -
        ζ k • basisVec (Sum.inl (some (w k)) : Option (V k) ⊕ ℕ)‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsearch
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun k ↦ by
      dsimp only [Function.comp_apply]
      exact Real.sqrt_sq (norm_nonneg _)
  have hd_inv_zero : Tendsto (fun k ↦ ((d k : ℝ) / Real.sqrt (Fintype.card (V k)))⁻¹)
      atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hd
  have hx_zero : Tendsto (fun k ↦ coneBoundRoot (Fintype.card (V k)) (d k)) atTop (𝓝 0) := by
    have hinv_d : Tendsto (fun k ↦ (d k : ℝ)⁻¹) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hd_inv_zero
      filter_upwards [hcard2, hd_ge1] with k hk hdk
      have hs1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card (V k)) := by
        rw [Real.one_le_sqrt]; exact_mod_cast (by omega : 1 ≤ Fintype.card (V k))
      have hd_pos : (0 : ℝ) < (d k : ℝ) := by positivity
      rw [inv_div, inv_eq_one_div]
      exact div_le_div_of_nonneg_right hs1 (le_of_lt hd_pos)
    refine squeeze_zero' ?_ ?_ hinv_d
    · filter_upwards [hcard2, hd_ge1] with k hk hdk
      exact le_of_lt (coneBoundRoot_bounds hk hdk).1
    · filter_upwards [hcard2, hd_ge1] with k hk hdk
      exact (coneBoundRoot_bounds hk hdk).2.2
  have hnx2_zero : Tendsto (fun k ↦
      (Fintype.card (V k) : ℝ) * (coneBoundRoot (Fintype.card (V k)) (d k)) ^ 2)
      atTop (𝓝 0) := by
    have hsq := hd_inv_zero.pow 2
    rw [zero_pow two_ne_zero] at hsq
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hsq
    filter_upwards [hcard2, hd_ge1] with k hk hdk
    have hx := coneBoundRoot_bounds hk hdk
    have hsq_le : (coneBoundRoot (Fintype.card (V k)) (d k)) ^ 2 ≤ ((d k : ℝ)⁻¹) ^ 2 :=
      pow_le_pow_left₀ (le_of_lt hx.1) hx.2.2 2
    have hcard_sq : Real.sqrt (Fintype.card (V k)) ^ 2 = (Fintype.card (V k) : ℝ) :=
      Real.sq_sqrt (Nat.cast_nonneg _)
    calc (Fintype.card (V k) : ℝ) * (coneBoundRoot (Fintype.card (V k)) (d k)) ^ 2
        ≤ (Fintype.card (V k) : ℝ) * ((d k : ℝ)⁻¹) ^ 2 := by gcongr
      _ = ((d k : ℝ) / Real.sqrt (Fintype.card (V k)))⁻¹ ^ 2 := by
          rw [inv_div, div_pow, hcard_sq, inv_pow, div_eq_mul_inv]
  have hδ_zero : Tendsto (fun k ↦
      2 * Real.sqrt ((Fintype.card (V k) : ℝ) * (coneBoundRoot (Fintype.card (V k)) (d k)) ^ 2 /
        (1 - (coneBoundRoot (Fintype.card (V k)) (d k)) ^ 2))) atTop (𝓝 0) := by
    have hden : Tendsto (fun k ↦ 1 - (coneBoundRoot (Fintype.card (V k)) (d k)) ^ 2)
        atTop (𝓝 1) := by simpa using tendsto_const_nhds.sub (hx_zero.pow 2)
    have hdiv : Tendsto (fun k ↦
        (Fintype.card (V k) : ℝ) * (coneBoundRoot (Fintype.card (V k)) (d k)) ^ 2 /
          (1 - (coneBoundRoot (Fintype.card (V k)) (d k)) ^ 2)) atTop (𝓝 0) := by
      have h := hnx2_zero.div hden one_ne_zero
      rw [zero_div] at h
      exact h.congr fun _ ↦ rfl
    have hsq := (Real.continuous_sqrt.tendsto 0).comp hdiv
    rw [Real.sqrt_zero] at hsq
    simpa using hsq.const_mul 2
  have hlow_lim : Tendsto (fun k ↦
      Real.sqrt (2 * (1 - (Real.sqrt (Fintype.card (V k)))⁻¹)) -
        (2 * Real.sqrt ((Fintype.card (V k) : ℝ) *
          (coneBoundRoot (Fintype.card (V k)) (d k)) ^ 2 /
          (1 - (coneBoundRoot (Fintype.card (V k)) (d k)) ^ 2)) +
        ‖quantumWalk (coneSearchHamiltonian (G k) (γ k) (w k)) (t₀ k) (coneInitVec (V k)) -
          ζ k • basisVec (Sum.inl (some (w k)) : Option (V k) ⊕ ℕ)‖))
      atTop (𝓝 (Real.sqrt 2)) := by
    have h1 : Tendsto (fun k ↦ 2 * (1 - (Real.sqrt (Fintype.card (V k)))⁻¹)) atTop (𝓝 2) := by
      have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub hε₁_zero).const_mul 2
      simpa using h
    have h2 : Tendsto (fun k ↦ Real.sqrt (2 * (1 - (Real.sqrt (Fintype.card (V k)))⁻¹)))
        atTop (𝓝 (Real.sqrt 2)) :=
      ((Real.continuous_sqrt.tendsto 2).comp h1).congr fun _ ↦ rfl
    simpa using h2.sub (hδ_zero.add herr_zero)
  intro c hc
  have hlo_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hc_lt : Real.sqrt (max 0 (2 * c)) < Real.sqrt 2 := by
    refine Real.sqrt_lt_sqrt (le_max_left _ _) ?_
    exact max_lt zero_lt_two (by linarith)
  have hev_lo : ∀ᶠ k : ℕ in atTop,
      Real.sqrt (max 0 (2 * c)) <
        Real.sqrt (2 * (1 - (Real.sqrt (Fintype.card (V k)))⁻¹)) -
          (2 * Real.sqrt ((Fintype.card (V k) : ℝ) *
            (coneBoundRoot (Fintype.card (V k)) (d k)) ^ 2 /
            (1 - (coneBoundRoot (Fintype.card (V k)) (d k)) ^ 2)) +
          ‖quantumWalk (coneSearchHamiltonian (G k) (γ k) (w k)) (t₀ k) (coneInitVec (V k)) -
            ζ k • basisVec (Sum.inl (some (w k)) : Option (V k) ⊕ ℕ)‖) :=
    hlow_lim.eventually (isOpen_Ioi.mem_nhds hc_lt)
  filter_upwards [hcard2, hd_ge1, hev_lo] with k hk hdk hlo
  rw [norm_inner_coneInitVec]
  let β₁ := coneBoundState (V k) (d k) hk hdk
  let H₀ := coneAdjOp (G k)
  let Hw := coneSearchHamiltonian (G k) (γ k) (w k)
  let e_w : lp (fun _ : Option (V k) ⊕ ℕ ↦ ℂ) 2 := basisVec (Sum.inl (some (w k)))
  have hH₀ : IsSelfAdjoint H₀ := isSelfAdjoint_coneAdjOp (G k)
  have hHw : IsSelfAdjoint Hw := isSelfAdjoint_coneSearchHamiltonian (G k) (γ k) (w k)
  have hβ_eig := coneAdjOp_coneBoundState (hreg k) hk hdk
  have hβ_norm := norm_coneBoundState (V := V k) hk hdk
  have hβ_inner := norm_inner_coneBoundState_le (V := V k) hk hdk (w k)
  have hβ_dist := norm_coneBoundState_sub_initVec_le (V := V k) hk hdk
  have hmvt : ‖quantumWalk Hw (t₀ k) β₁ - quantumWalk H₀ (t₀ k) β₁‖ ^ 2 ≤
      2 * |γ k * t₀ k| * (Real.sqrt (Fintype.card (V k)))⁻¹ := by
    have h1 := norm_sq_quantumWalk_sub_le hH₀ hβ_eig hβ_norm (γ k) (t₀ k) (Sum.inl (some (w k)))
    have hHw_eq : Hw = searchHamiltonian H₀ (γ k) (Sum.inl (some (w k))) :=
      coneSearchHamiltonian_eq (G k) (γ k) (w k)
    rw [hHw_eq]
    calc ‖quantumWalk (searchHamiltonian H₀ (γ k) (Sum.inl (some (w k)))) (t₀ k) β₁ -
            quantumWalk H₀ (t₀ k) β₁‖ ^ 2
        ≤ 2 * |γ k * t₀ k| * ‖⟪e_w, β₁⟫_ℂ‖ := h1
      _ ≤ 2 * |γ k * t₀ k| * (Real.sqrt (Fintype.card (V k)))⁻¹ := by gcongr
  have hdist_ew : Real.sqrt (2 * (1 - (Real.sqrt (Fintype.card (V k)))⁻¹)) ≤
      ‖ζ k • e_w - quantumWalk H₀ (t₀ k) β₁‖ := by
    have hsq_ge : 2 * (1 - (Real.sqrt (Fintype.card (V k)))⁻¹) ≤
        ‖ζ k • e_w - quantumWalk H₀ (t₀ k) β₁‖ ^ 2 := by
      rw [norm_sub_sq (𝕜 := ℂ), RCLike.re_to_complex,
        norm_smul, hζ k, norm_basisVec, mul_one,
        norm_quantumWalk_apply_of_isSelfAdjoint hH₀, hβ_norm]
      have hre_le : (⟪ζ k • e_w, quantumWalk H₀ (t₀ k) β₁⟫_ℂ).re ≤
          (Real.sqrt (Fintype.card (V k)))⁻¹ := by
        calc (⟪ζ k • e_w, quantumWalk H₀ (t₀ k) β₁⟫_ℂ).re
            ≤ ‖⟪ζ k • e_w, quantumWalk H₀ (t₀ k) β₁⟫_ℂ‖ := Complex.re_le_norm _
          _ = ‖⟪e_w, β₁⟫_ℂ‖ := by
              rw [quantumWalk_apply_eigenvector hβ_eig (t₀ k), inner_smul_left, inner_smul_right,
                norm_mul, norm_mul, RCLike.norm_conj, hζ k, one_mul]
              have hphase : ‖Complex.exp (-Complex.I * (t₀ k : ℂ) *
                  (((coneBoundRoot (Fintype.card (V k)) (d k) +
                    (coneBoundRoot (Fintype.card (V k)) (d k))⁻¹ : ℝ) : ℂ)))‖ = 1 := by
                have h : -Complex.I * (t₀ k : ℂ) *
                    (((coneBoundRoot (Fintype.card (V k)) (d k) +
                      (coneBoundRoot (Fintype.card (V k)) (d k))⁻¹ : ℝ) : ℂ)) =
                    ((-(t₀ k * (coneBoundRoot (Fintype.card (V k)) (d k) +
                      (coneBoundRoot (Fintype.card (V k)) (d k))⁻¹)) : ℝ) : ℂ) * Complex.I := by
                  push_cast; ring
                rw [h]
                exact Complex.norm_exp_ofReal_mul_I _
              rw [hphase, one_mul]
          _ ≤ (Real.sqrt (Fintype.card (V k)))⁻¹ := hβ_inner
      linarith
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt hsq_ge
  have hwalk_err : ‖quantumWalk Hw (t₀ k) β₁ - ζ k • e_w‖ ≤
      2 * Real.sqrt ((Fintype.card (V k) : ℝ) *
        (coneBoundRoot (Fintype.card (V k)) (d k)) ^ 2 /
        (1 - (coneBoundRoot (Fintype.card (V k)) (d k)) ^ 2)) +
      ‖quantumWalk Hw (t₀ k) (coneInitVec (V k)) - ζ k • e_w‖ := by
    have hsplit : quantumWalk Hw (t₀ k) β₁ - ζ k • e_w =
        quantumWalk Hw (t₀ k) (β₁ - coneInitVec (V k)) +
          (quantumWalk Hw (t₀ k) (coneInitVec (V k)) - ζ k • e_w) := by
      rw [map_sub]; abel
    rw [hsplit]
    calc ‖quantumWalk Hw (t₀ k) (β₁ - coneInitVec (V k)) +
            (quantumWalk Hw (t₀ k) (coneInitVec (V k)) - ζ k • e_w)‖
        ≤ ‖quantumWalk Hw (t₀ k) (β₁ - coneInitVec (V k))‖ +
            ‖quantumWalk Hw (t₀ k) (coneInitVec (V k)) - ζ k • e_w‖ := norm_add_le _ _
      _ = ‖β₁ - coneInitVec (V k)‖ +
            ‖quantumWalk Hw (t₀ k) (coneInitVec (V k)) - ζ k • e_w‖ := by
          rw [norm_quantumWalk_apply_of_isSelfAdjoint hHw]
      _ ≤ _ := by linarith
  have htri : ‖ζ k • e_w - quantumWalk H₀ (t₀ k) β₁‖ - ‖quantumWalk Hw (t₀ k) β₁ - ζ k • e_w‖ ≤
      ‖quantumWalk Hw (t₀ k) β₁ - quantumWalk H₀ (t₀ k) β₁‖ := by
    have hsum : ζ k • e_w - quantumWalk H₀ (t₀ k) β₁ =
        (quantumWalk Hw (t₀ k) β₁ - quantumWalk H₀ (t₀ k) β₁) -
          (quantumWalk Hw (t₀ k) β₁ - ζ k • e_w) := by abel
    have hle := norm_sub_le (quantumWalk Hw (t₀ k) β₁ - quantumWalk H₀ (t₀ k) β₁)
      (quantumWalk Hw (t₀ k) β₁ - ζ k • e_w)
    rw [← hsum] at hle
    linarith
  have hnorm_gt : Real.sqrt (max 0 (2 * c)) ≤
      ‖quantumWalk Hw (t₀ k) β₁ - quantumWalk H₀ (t₀ k) β₁‖ := by linarith
  have hsq_ge : 2 * c ≤ ‖quantumWalk Hw (t₀ k) β₁ - quantumWalk H₀ (t₀ k) β₁‖ ^ 2 := by
    calc 2 * c ≤ max 0 (2 * c) := le_max_right _ _
      _ = Real.sqrt (max 0 (2 * c)) ^ 2 := (Real.sq_sqrt (le_max_left _ _)).symm
      _ ≤ ‖quantumWalk Hw (t₀ k) β₁ - quantumWalk H₀ (t₀ k) β₁‖ ^ 2 :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) hnorm_gt 2
  have hε_pos : 0 < (Real.sqrt (Fintype.card (V k)))⁻¹ :=
    inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  rw [div_le_iff₀ hε_pos]
  linarith

/-- Signed form of Theorem 3 (`main.tex:580`): when `0 ≤ γ k * t_0 k` eventually,
`c / ε_1 k ≤ γ k * t_0 k` eventually for every `c < 1`. -/
theorem thm_lower_bound_nonneg
    {V : ℕ → Type*} [∀ k, Fintype (V k)]
    (G : ∀ k, SimpleGraph (V k)) [∀ k, (G k).LocallyFinite]
    (d : ℕ → ℕ) (hreg : ∀ k, (G k).IsRegularOfDegree (d k))
    (hcard : Tendsto (fun k ↦ Fintype.card (V k)) atTop atTop)
    (hd : Tendsto (fun k ↦ (d k : ℝ) / Real.sqrt (Fintype.card (V k))) atTop atTop)
    (w : ∀ k, V k) (t₀ γ : ℕ → ℝ) (ζ : ℕ → ℂ) (hζ : ∀ k, ‖ζ k‖ = 1)
    (hnonneg : ∀ᶠ k : ℕ in atTop, 0 ≤ γ k * t₀ k)
    (hsearch : Tendsto (fun k ↦
      ‖quantumWalk (coneSearchHamiltonian (G k) (γ k) (w k)) (t₀ k) (coneInitVec (V k)) -
        ζ k • basisVec (Sum.inl (some (w k)) : Option (V k) ⊕ ℕ)‖ ^ 2) atTop (𝓝 0)) :
    ∀ c : ℝ, c < 1 → ∀ᶠ k : ℕ in atTop,
      c / ‖⟪basisVec (Sum.inl (some (w k)) : Option (V k) ⊕ ℕ), coneInitVec (V k)⟫_ℂ‖ ≤
        γ k * t₀ k := by
  intro c hc
  filter_upwards [thm_lower_bound G d hreg hcard hd w t₀ γ ζ hζ hsearch c hc, hnonneg] with
    k hk hnn
  rwa [abs_of_nonneg hnn] at hk

/-- **Lollipop optimality corollary (`main.tex:683-686`)**: specializing Theorem 3 to `G_n = K_n`
with `γ = n + O(1)` gives `|t_0 n| = Ω(1 / √n)`, matching the `t = π / (2 √n)` upper bound of
Theorem 1 and Section 4. -/
theorem lollipop_lower_bound
    (w : ∀ n, Fin (n + 1)) (t₀ γ : ℕ → ℝ) (ζ : ℕ → ℂ) (hζ : ∀ n, ‖ζ n‖ = 1)
    (hγ : ∃ C : ℝ, ∀ n, |γ n - (n + 1 : ℝ)| ≤ C)
    (hsearch : Tendsto (fun n ↦
      ‖quantumWalk (coneSearchHamiltonian (⊤ : SimpleGraph (Fin (n + 1))) (γ n) (w n))
          (t₀ n) (coneInitVec (Fin (n + 1))) -
        ζ n • basisVec (Sum.inl (some (w n)) : Option (Fin (n + 1)) ⊕ ℕ)‖ ^ 2) atTop (𝓝 0)) :
    ∀ c : ℝ, c < 1 → ∀ᶠ n : ℕ in atTop,
      c / Real.sqrt (n + 1 : ℝ) ≤ |t₀ n| := by
  obtain ⟨C, hC⟩ := hγ
  have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hC 0)
  have hreg : ∀ n : ℕ, (⊤ : SimpleGraph (Fin (n + 1))).IsRegularOfDegree n := fun n ↦ by
    simpa using SimpleGraph.IsRegularOfDegree.top (V := Fin (n + 1))
  have hcard : Tendsto (fun n : ℕ ↦ Fintype.card (Fin (n + 1))) atTop atTop := by
    simpa [Fintype.card_fin] using Filter.tendsto_add_atTop_nat 1
  have hd : Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.sqrt (Fintype.card (Fin (n + 1)))) atTop atTop := by
    have hsqrt_atTop : Tendsto (fun n : ℕ ↦ Real.sqrt (n + 1 : ℝ) / 2) atTop atTop := by
      have h1 := (Real.tendsto_sqrt_atTop.comp
        (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1)))
      have h2 := Filter.Tendsto.atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 2) h1
      exact h2.congr fun n ↦ by simp [div_eq_mul_inv]
    refine tendsto_atTop_mono' atTop ?_ hsqrt_atTop
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [Fintype.card_fin, Nat.cast_add, Nat.cast_one]
    have hs_pos : 0 < Real.sqrt (n + 1 : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hsq : Real.sqrt (n + 1 : ℝ) ^ 2 = (n + 1 : ℝ) := Real.sq_sqrt (by positivity)
    have hn_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [div_le_div_iff₀ two_pos hs_pos]
    nlinarith [hsq]
  intro c hc
  by_cases hc_pos : c ≤ 0
  · refine Eventually.of_forall fun n ↦ ?_
    have : c / Real.sqrt (n + 1 : ℝ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hc_pos (Real.sqrt_nonneg _)
    linarith [abs_nonneg (t₀ n)]
  · have hc_pos : 0 < c := lt_of_not_ge hc_pos
    let c' : ℝ := (c + 1) / 2
    have hc'_lt : c' < 1 := by dsimp only [c']; linarith
    have hlb := thm_lower_bound (fun n ↦ (⊤ : SimpleGraph (Fin (n + 1)))) (fun n ↦ n) hreg hcard
      hd w t₀ γ ζ hζ hsearch c' hc'_lt
    let N₀ : ℕ := Nat.ceil (C * c' / (c' - c)) + 2
    filter_upwards [hlb, eventually_ge_atTop N₀] with n hn_lb hn
    rw [norm_inner_coneInitVec, Fintype.card_fin, Nat.cast_add, Nat.cast_one,
      div_inv_eq_mul] at hn_lb
    have hγ_le : |γ n| ≤ (n + 1 : ℝ) + C := by
      calc |γ n| = |(γ n - (n + 1 : ℝ)) + (n + 1 : ℝ)| := by ring_nf
        _ ≤ |γ n - (n + 1 : ℝ)| + |(n + 1 : ℝ)| := abs_add_le _ _
        _ ≤ C + (n + 1 : ℝ) := by rw [abs_of_pos (by positivity : (0 : ℝ) < n + 1)]; linarith [hC n]
        _ = (n + 1 : ℝ) + C := by ring
    have hγ_pos : 0 < |γ n| := by
      have hn_pos : (0 : ℝ) < Real.sqrt (n + 1 : ℝ) := Real.sqrt_pos.mpr (by positivity)
      have hc'_pos : 0 < c' := by dsimp only [c']; linarith
      have hprod_pos : 0 < |γ n| * |t₀ n| := by
        rw [← abs_mul]; exact lt_of_lt_of_le (mul_pos hc'_pos hn_pos) hn_lb
      exact pos_of_mul_pos_left hprod_pos (abs_nonneg _)
    have hratio : c * ((n + 1 : ℝ) + C) ≤ c' * (n + 1 : ℝ) := by
      have hdiff : 0 < c' - c := by dsimp only [c']; linarith
      have h1 : C * c' / (c' - c) ≤ (n : ℝ) := by
        have := Nat.le_ceil (C * c' / (c' - c))
        have h2 : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        dsimp only [N₀] at h2
        push_cast at h2
        linarith
      have h2 : C * c' ≤ (n : ℝ) * (c' - c) := (div_le_iff₀ hdiff).mp h1
      have h3 : C * c ≤ C * c' := by nlinarith
      nlinarith
    have hs_pos : 0 < Real.sqrt (n + 1 : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hsq : Real.sqrt (n + 1 : ℝ) ^ 2 = (n + 1 : ℝ) := Real.sq_sqrt (by positivity)
    rw [abs_mul] at hn_lb
    rw [div_le_iff₀ hs_pos]
    have hstep : c * |γ n| ≤ |γ n| * |t₀ n| * Real.sqrt (n + 1 : ℝ) := by
      calc c * |γ n| ≤ c * ((n + 1 : ℝ) + C) := by gcongr
        _ ≤ c' * (n + 1 : ℝ) := hratio
        _ = c' * Real.sqrt (n + 1 : ℝ) * Real.sqrt (n + 1 : ℝ) := by
            rw [mul_assoc, ← sq, hsq]
        _ ≤ (|γ n| * |t₀ n|) * Real.sqrt (n + 1 : ℝ) := by gcongr
    have hfin : |γ n| * c ≤ |γ n| * (|t₀ n| * Real.sqrt (n + 1 : ℝ)) := by linarith
    exact le_of_mul_le_mul_left hfin hγ_pos

/-! ### 4. Unconditional Joint Non-Vacuity Witnesses -/

/-- Joint non-vacuity witness for **Theorem 2** (`golinskii_jacobi_spectral_theorem`): the rank-2
gateway Jacobi matrix `gatewayJacobi 4 4` is a genuine nontrivial eventually-free Jacobi operator
whose Jost function is nonzero at `0` and whose discrete spectrum matches its unit-disk roots. -/
theorem witness_golinskii :
    let J := gatewayJacobi 4 4 (by omega)
    (∀ μ : ℝ, (∃ v : lp (fun _ : ℕ ↦ ℂ) 2, v ≠ 0 ∧ J.toOp v = (μ : ℂ) • v) ↔
      ∃ x ∈ Set.Ioo (-1 : ℝ) 1,
        x ≠ 0 ∧ Polynomial.eval x J.jostFunction = 0 ∧ μ = x + x⁻¹) ∧
    J.a 0 = Real.sqrt 3 ∧ J.b 0 = 2 ∧ J.b 1 = 4 := by
  have he := gatewayJacobi_entries (n := 4) (γ := 4) (by omega)
  refine ⟨fun μ ↦ (golinskii_jacobi_spectral_theorem (gatewayJacobi 4 4 (by omega))).2.2 μ,
    by rw [he.1]; norm_num, by rw [he.2.1]; norm_num, he.2.2⟩

/-- Joint non-vacuity witness for **Theorem 1** (`thm_lollipop`, `thm_lollipop_tendsto_one`) and
**Section 4** (`thm_gateway_lollipop_tendsto_one`, `thm_lollipop_oblivious_tendsto_one`): concrete
weight `γ(n) = n` satisfies `|γ n - n| ≤ 0` and achieves asymptotic fidelity `1` at both interior
vertex `0` and gateway vertex `n - 1`. -/
theorem witness_thm_lollipop :
    Tendsto (fun n : ℕ ↦ ‖⟪basisVec 0,
      quantumWalk (lollipopHamiltonian n (n : ℝ) 0) (Real.pi / (2 * Real.sqrt n))
        (lollipopInitVec n)⟫_ℂ‖) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ ↦ ‖⟪basisVec (n - 1),
      quantumWalk (lollipopHamiltonian n (n : ℝ) (n - 1)) (Real.pi / (2 * Real.sqrt n))
        (lollipopInitVec n)⟫_ℂ‖) atTop (𝓝 1) :=
  ⟨thm_lollipop_tendsto_one ⟨0, fun _ ↦ by simp⟩,
   thm_gateway_lollipop_tendsto_one ⟨0, fun _ ↦ by simp⟩⟩

/-- Joint non-vacuity witness for **Theorem 3** (`thm_lower_bound`): the complete-graph cone family
`G_k = K_{k+3}` with `γ(k) = k + 4`, `t_0(k) = π / (2 √(k + 4))`, and optimal target phase `ζ(k)`
satisfies **all** hypotheses of `thm_lower_bound` (including `‖e^{-it₀ ℋ_w} z₁ - ζ e_w‖² → 0`)
and yields the matching lower bound `1 / 2 · √(k + 3) ≤ |(k + 4) · t_0(k)|` eventually. -/
theorem witness_thm_lower_bound :
    ∃ (t₀ γ : ℕ → ℝ) (ζ : ℕ → ℂ),
      (∀ k, ‖ζ k‖ = 1) ∧
      Tendsto (fun k ↦
        ‖quantumWalk
            (coneSearchHamiltonian (⊤ : SimpleGraph (Fin (k + 3))) (γ k) ⟨0, by omega⟩)
            (t₀ k) (coneInitVec (Fin (k + 3))) -
          ζ k • basisVec (Sum.inl (some ⟨0, by omega⟩) : Option (Fin (k + 3)) ⊕ ℕ)‖ ^ 2)
        atTop (𝓝 0) ∧
      ∀ᶠ k : ℕ in atTop,
        (1 / 2 : ℝ) /
          ‖⟪basisVec (Sum.inl (some ⟨0, by omega⟩) : Option (Fin (k + 3)) ⊕ ℕ),
            coneInitVec (Fin (k + 3))⟫_ℂ‖ ≤ |γ k * t₀ k| := by
  classical
  let t₀ : ℕ → ℝ := fun k ↦ Real.pi / (2 * Real.sqrt ((k + 4 : ℕ) : ℝ))
  let γ : ℕ → ℝ := fun k ↦ ((k + 4 : ℕ) : ℝ)
  let amp : ℕ → ℂ := fun k ↦
    ⟪basisVec 0, quantumWalk (lollipopHamiltonian (k + 4) (γ k) 0) (t₀ k)
      (lollipopInitVec (k + 4))⟫_ℂ
  let ζ : ℕ → ℂ := fun k ↦ if amp k = 0 then 1 else amp k / (‖amp k‖ : ℂ)
  have hζ : ∀ k, ‖ζ k‖ = 1 := fun k ↦ by
    dsimp only [ζ]
    split_ifs with h
    · exact norm_one
    · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr h)]
  have hamp_norm : Tendsto (fun k ↦ ‖amp k‖) atTop (𝓝 1) :=
    (thm_lollipop_tendsto_one (γ := fun n ↦ (n : ℝ)) ⟨0, fun _ ↦ by simp⟩).comp
      (Filter.tendsto_add_atTop_nat 4)
  have hlollipop_err : Tendsto (fun k ↦
      ‖quantumWalk (lollipopHamiltonian (k + 4) (γ k) 0) (t₀ k) (lollipopInitVec (k + 4)) -
        ζ k • basisVec 0‖) atTop (𝓝 0) := by
    have hsq : Tendsto (fun k ↦
        ‖quantumWalk (lollipopHamiltonian (k + 4) (γ k) 0) (t₀ k) (lollipopInitVec (k + 4)) -
          ζ k • basisVec 0‖ ^ 2) atTop (𝓝 0) := by
      have hlim : Tendsto (fun k ↦ 2 - 2 * ‖amp k‖) atTop (𝓝 0) := by
        have h := (tendsto_const_nhds (x := (2 : ℝ))).sub (hamp_norm.const_mul 2)
        simpa using h
      refine hlim.congr' ?_
      filter_upwards [hamp_norm.eventually (isOpen_Ioi.mem_nhds (by norm_num : (0 : ℝ) < 1))] with
        k hk
      have hne : amp k ≠ 0 := norm_pos_iff.mp hk
      have hH := isSelfAdjoint_lollipopHamiltonian (k + 4) (γ k) 0
      rw [norm_sub_sq (𝕜 := ℂ), RCLike.re_to_complex,
        norm_quantumWalk_apply_of_isSelfAdjoint hH, norm_lollipopInitVec (by omega),
        norm_smul, hζ k, norm_basisVec, mul_one]
      have hinner : ⟪quantumWalk (lollipopHamiltonian (k + 4) (γ k) 0) (t₀ k)
          (lollipopInitVec (k + 4)), ζ k • basisVec 0⟫_ℂ = (‖amp k‖ : ℂ) := by
        rw [inner_smul_right, ← inner_conj_symm]
        change ζ k * (starRingEnd ℂ) (amp k) = (‖amp k‖ : ℂ)
        simp only [ζ, hne, ↓reduceIte]
        have hmul : amp k * (starRingEnd ℂ) (amp k) = ((‖amp k‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.conj_mul']; push_cast; rfl
        have hn_ne : (‖amp k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hk)
        rw [div_mul_eq_mul_div, hmul]
        push_cast
        field_simp [hn_ne]
      rw [hinner, Complex.ofReal_re]
      ring
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun k ↦ by
      dsimp only [Function.comp_apply]
      exact Real.sqrt_sq (norm_nonneg _)
  have hinit_diff : Tendsto (fun k ↦
      ‖coneInitVec (Fin (k + 3)) -
        equivUnitary (infiniteLollipopIsoConeWithTail (k + 3)).toEquiv
          (lollipopInitVec (k + 4))‖) atTop (𝓝 0) := by
    have hsq : Tendsto (fun k ↦
        ‖coneInitVec (Fin (k + 3)) -
          equivUnitary (infiniteLollipopIsoConeWithTail (k + 3)).toEquiv
            (lollipopInitVec (k + 4))‖ ^ 2) atTop (𝓝 0) := by
      have hlim : Tendsto (fun k : ℕ ↦ 2 - 2 * Real.sqrt (((k + 3 : ℕ) : ℝ) / ((k + 4 : ℕ) : ℝ)))
          atTop (𝓝 0) := by
        have hrat := tendsto_sqrt_div_self.comp (Filter.tendsto_add_atTop_nat 4)
        have hrat' : Tendsto (fun k : ℕ ↦ Real.sqrt (((k + 3 : ℕ) : ℝ) / ((k + 4 : ℕ) : ℝ)))
            atTop (𝓝 1) :=
          hrat.congr fun k ↦ by
            dsimp only [Function.comp_apply]
            congr 1
            push_cast
            ring
        have h := (tendsto_const_nhds (x := (2 : ℝ))).sub (hrat'.const_mul 2)
        simpa using h
      refine hlim.congr fun k ↦ ?_
      let φ := infiniteLollipopIsoConeWithTail (k + 3)
      let U := equivUnitary φ.toEquiv
      rw [norm_sub_sq (𝕜 := ℂ), RCLike.re_to_complex,
        norm_coneInitVec, LinearIsometryEquiv.norm_map, norm_lollipopInitVec (by omega)]
      have hinner : ⟪coneInitVec (Fin (k + 3)), U (lollipopInitVec (k + 4))⟫_ℂ =
          (Real.sqrt (((k + 3 : ℕ) : ℝ) / ((k + 4 : ℕ) : ℝ)) : ℂ) := by
        rw [coneInitVec_eq_smul_sum, inner_smul_left, sum_inner]
        have hterm : ∀ i : Fin (k + 3),
            ⟪basisVec (Sum.inl (some i) : Option (Fin (k + 3)) ⊕ ℕ),
              U (lollipopInitVec (k + 4))⟫_ℂ = ((Real.sqrt ((k + 4 : ℕ) : ℝ) : ℝ)⁻¹ : ℂ) := by
          intro i
          have hφi : φ.toEquiv i.val = Sum.inl (some i) :=
            infiniteLollipopIsoConeWithTail_apply_lt (k + 3) i.isLt
          have hbas : U (basisVec i.val) =
              basisVec (Sum.inl (some i) : Option (Fin (k + 3)) ⊕ ℕ) := by
            rw [← hφi]; exact equivUnitary_basisVec φ.toEquiv i.val
          rw [← hbas, LinearIsometryEquiv.inner_map_map, inner_basisVec_left, lollipopInitVec_apply]
          have hilt : i.val < k + 4 := by omega
          simp [hilt]
        rw [Finset.sum_congr rfl (fun i _ ↦ hterm i), Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        simp only [map_inv₀, Complex.conj_ofReal]
        rw [← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_natCast,
          ← Complex.ofReal_mul, ← Complex.ofReal_mul]
        congr 1
        have h3 : (0 : ℝ) < ((k + 3 : ℕ) : ℝ) := by positivity
        have h4 : (0 : ℝ) < ((k + 4 : ℕ) : ℝ) := by positivity
        have hs3 : Real.sqrt ((k + 3 : ℕ) : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h3)
        have hsq3 : Real.sqrt ((k + 3 : ℕ) : ℝ) ^ 2 = ((k + 3 : ℕ) : ℝ) :=
          Real.sq_sqrt (le_of_lt h3)
        rw [Real.sqrt_div (le_of_lt h3)]
        field_simp [hs3, ne_of_gt (Real.sqrt_pos.mpr h4)]
        linarith [hsq3]
      rw [hinner, Complex.ofReal_re]
      ring
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun k ↦ by
      dsimp only [Function.comp_apply]
      exact Real.sqrt_sq (norm_nonneg _)
  have hsearch : Tendsto (fun k ↦
      ‖quantumWalk
          (coneSearchHamiltonian (⊤ : SimpleGraph (Fin (k + 3))) (γ k) ⟨0, by omega⟩)
          (t₀ k) (coneInitVec (Fin (k + 3))) -
        ζ k • basisVec (Sum.inl (some ⟨0, by omega⟩) : Option (Fin (k + 3)) ⊕ ℕ)‖ ^ 2)
      atTop (𝓝 0) := by
    have hnorm : Tendsto (fun k ↦
        ‖quantumWalk
            (coneSearchHamiltonian (⊤ : SimpleGraph (Fin (k + 3))) (γ k) ⟨0, by omega⟩)
            (t₀ k) (coneInitVec (Fin (k + 3))) -
          ζ k • basisVec (Sum.inl (some ⟨0, by omega⟩) : Option (Fin (k + 3)) ⊕ ℕ)‖)
        atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        (by simpa using hinit_diff.add hlollipop_err)
      let φ := infiniteLollipopIsoConeWithTail (k + 3)
      let U := equivUnitary φ.toEquiv
      let Hc := coneSearchHamiltonian (⊤ : SimpleGraph (Fin (k + 3))) (γ k) ⟨0, by omega⟩
      have hHc := isSelfAdjoint_coneSearchHamiltonian (⊤ : SimpleGraph (Fin (k + 3))) (γ k)
        ⟨0, by omega⟩
      have hφ0 : φ.toEquiv 0 = Sum.inl (some ⟨0, by omega⟩) :=
        infiniteLollipopIsoConeWithTail_apply_lt (k + 3) (by omega)
      have hU_adj : ∀ f, coneAdjOp (⊤ : SimpleGraph (Fin (k + 3))) (U f) =
          U (lollipopAdjOp (k + 4) f) := fun f ↦ by
        rw [coneAdjOp_eq, graphWithTailAdjOp_eq, lollipopAdjOp_eq]
        let φ' : infiniteLollipop (k + 4) ≃g
            graphWithTail (coneGraph (⊤ : SimpleGraph (Fin (k + 3)))) none :=
          { toEquiv := φ.toEquiv
            map_rel_iff' := by
              intro a b
              rw [← coneWithTail_eq (⊤ : SimpleGraph (Fin (k + 3)))]
              exact φ.map_rel_iff }
        exact equivUnitary_adjOpOfBddDegree φ' (isLocallyFinite_infiniteLollipop (k + 4))
          (isLocallyFinite_graphWithTail _ _) (card_neighborSet_infiniteLollipop_le (k + 4))
          (card_neighborSet_graphWithTail_le _ _) f
      have hU_ham : ∀ f, Hc (U f) = U (lollipopHamiltonian (k + 4) (γ k) 0 f) := fun f ↦ by
        dsimp only [Hc]
        rw [coneSearchHamiltonian_apply, lollipopHamiltonian_apply, map_add, map_smul, hU_adj,
          ← hφ0, equivUnitary_rankOneProj]
      have hU_walk :=
        linearIsometryEquiv_quantumWalk_apply U hU_ham (t₀ k) (lollipopInitVec (k + 4))
      have hU_bas : U (basisVec 0) =
          basisVec (Sum.inl (some ⟨0, by omega⟩) : Option (Fin (k + 3)) ⊕ ℕ) := by
        rw [← hφ0]; exact equivUnitary_basisVec φ.toEquiv 0
      let ψL := quantumWalk (lollipopHamiltonian (k + 4) (γ k) 0) (t₀ k) (lollipopInitVec (k + 4))
      have hsplit : quantumWalk Hc (t₀ k) (coneInitVec (Fin (k + 3))) -
          ζ k • basisVec (Sum.inl (some ⟨0, by omega⟩) : Option (Fin (k + 3)) ⊕ ℕ) =
          quantumWalk Hc (t₀ k) (coneInitVec (Fin (k + 3)) - U (lollipopInitVec (k + 4))) +
            U (ψL - ζ k • basisVec 0) := by
        dsimp only [ψL]
        rw [map_sub, map_sub, map_smul, hU_walk, hU_bas]; abel
      rw [hsplit]
      calc ‖quantumWalk Hc (t₀ k) (coneInitVec (Fin (k + 3)) - U (lollipopInitVec (k + 4))) +
              U (ψL - ζ k • basisVec 0)‖
          ≤ ‖quantumWalk Hc (t₀ k) (coneInitVec (Fin (k + 3)) - U (lollipopInitVec (k + 4)))‖ +
              ‖U (ψL - ζ k • basisVec 0)‖ := norm_add_le _ _
        _ = ‖coneInitVec (Fin (k + 3)) - U (lollipopInitVec (k + 4))‖ +
              ‖ψL - ζ k • basisVec 0‖ := by
            rw [norm_quantumWalk_apply_of_isSelfAdjoint hHc, LinearIsometryEquiv.norm_map]
    simpa using hnorm.pow 2
  have hreg : ∀ k : ℕ, (⊤ : SimpleGraph (Fin (k + 3))).IsRegularOfDegree (k + 2) := fun k ↦ by
    simpa using SimpleGraph.IsRegularOfDegree.top (V := Fin (k + 3))
  have hcard : Tendsto (fun k : ℕ ↦ Fintype.card (Fin (k + 3))) atTop atTop := by
    simpa [Fintype.card_fin] using Filter.tendsto_add_atTop_nat 3
  have hd : Tendsto (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) / Real.sqrt (Fintype.card (Fin (k + 3))))
      atTop atTop := by
    have hsqrt_atTop : Tendsto (fun k : ℕ ↦ Real.sqrt (k + 3 : ℝ) / 2) atTop atTop := by
      have h1 := Real.tendsto_sqrt_atTop.comp
        (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 3))
      have h2 := Filter.Tendsto.atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 2) h1
      exact h2.congr fun k ↦ by simp [div_eq_mul_inv]
    refine tendsto_atTop_mono' atTop ?_ hsqrt_atTop
    filter_upwards with k
    rw [Fintype.card_fin]
    have hs_pos : 0 < Real.sqrt (k + 3 : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hsq : Real.sqrt (k + 3 : ℝ) ^ 2 = (k + 3 : ℝ) := Real.sq_sqrt (by positivity)
    push_cast
    rw [div_le_div_iff₀ two_pos hs_pos]
    nlinarith [hsq]
  exact ⟨t₀, γ, ζ, hζ, hsearch,
    thm_lower_bound (fun k ↦ (⊤ : SimpleGraph (Fin (k + 3)))) (fun k ↦ k + 2) hreg hcard hd
      (fun k ↦ ⟨0, by omega⟩) t₀ γ ζ hζ hsearch (1 / 2) (by norm_num)⟩

end Papers.arxiv_2301_07251
