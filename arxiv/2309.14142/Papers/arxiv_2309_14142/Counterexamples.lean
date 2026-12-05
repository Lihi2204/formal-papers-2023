module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guido Carnevale, Nicola Bastianello,
   Giuseppe Notarstefano, Ruggero Carli, "ADMM-Tracking Gradient for Distributed Optimization
   over Asynchronous and Unreliable Networks", arXiv:2309.14142 (v1),
   https://arxiv.org/abs/2309.14142, DOI: https://doi.org/10.1109/TAC.2025.3539454. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_14142.Defs
public import Papers.arxiv_2309_14142.SingularPerturbation
import Papers.arxiv_2309_14142.AdmmSpectrum

/-!
# Errata Counterexamples and Joint Non-Vacuity Witness for `arXiv:2309.14142v1`

This module formalizes four results under standard Lean axioms:

1. `counterexample_theorem1_frozen_time_index`: a concrete 2D linear time-varying system showing
   that the literal frozen time index `W(x + γ f(x, h(x), t), t)` in Theorem 1
   (`eq:W_minus_generic`) does not imply stability without the repaired next-step index `t + 1`.
2. `counterexample_theorem1_quantifier_order` and `counterexample_theorem2_quantifier_order`:
   disproofs of the literal parameter-independent quantifier order in Theorems 1 and 2.
3. `joint_nonvacuity_witness`: a genuine heterogeneous instance on `K_2` with nontrivial
   asynchronous and lossy link activations satisfying all hypotheses of Theorems 2–4 jointly.
-/

namespace Papers.arxiv_2309_14142

open scoped BigOperators RealInnerProductSpace NNReal
open PaperLib.Optimization.FirstOrder

public section

/-! ### 0. Shared Elementary Helpers -/

private lemma norm_sq_fin2 (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [Real.norm_eq_abs]

private lemma norm_sq_fin1 (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ ^ 2 = (x 0) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]; simp [Real.norm_eq_abs]

private lemma norm_fin1 (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  have hsq : ‖x‖ ^ 2 = |x 0| ^ 2 := by rw [norm_sq_fin1, sq_abs]
  nlinarith [norm_nonneg x, abs_nonneg (x 0)]

private lemma hasGradientAt_quad_fin1 (c a : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ c * (y 0 - a) ^ 2)
      (WithLp.toLp 2 ![2 * c * (x 0 - a)]) x := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL, hasFDerivAt_iff_isLittleO_nhds_zero,
    Asymptotics.isLittleO_iff]
  intro ε hε
  have hden : 0 < |c| + 1 := by positivity
  rw [Metric.eventually_nhds_iff]
  refine ⟨ε / (|c| + 1), div_pos hε hden, fun h hh ↦ ?_⟩
  have hnorm : ‖h‖ < ε / (|c| + 1) := by simpa [dist_zero_right] using hh
  have hrem : c * ((x + h) 0 - a) ^ 2 - c * (x 0 - a) ^ 2 -
      innerSL ℝ (WithLp.toLp 2 ![2 * c * (x 0 - a)]) h = c * (h 0) ^ 2 := by
    simp [innerSL_apply_apply, PiLp.inner_apply]; ring
  rw [hrem, Real.norm_eq_abs, abs_mul, abs_pow, ← norm_fin1 h]
  have hle : |c| * ‖h‖ ≤ ε := by
    have h1 : (|c| + 1) * ‖h‖ ≤ ε := le_of_lt ((lt_div_iff₀' hden).1 hnorm)
    nlinarith [norm_nonneg h]
  calc |c| * ‖h‖ ^ 2 = (|c| * ‖h‖) * ‖h‖ := by ring
    _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg h)

private lemma isProblemSetup_half_sq {N : ℕ} (hN : 0 < N) :
    let f : Fin N → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ (1 / 2 : ℝ) * (x 0) ^ 2
    let g : Fin N → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ x ↦ x
    IsProblemSetup f g (N : ℝ) 1 ∧ IsMinOn (aggObj f) Set.univ 0 := by
  intro f g
  have hgrad : ∀ i x, HasGradientAt (f i) (g i x) x := fun i x ↦ by
    have h := hasGradientAt_quad_fin1 (1 / 2) 0 x
    have hfun : (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (y 0 - 0) ^ 2) = f i := by
      ext y; simp [f]
    have hg_eq : WithLp.toLp 2 ![2 * (1 / 2 : ℝ) * (x 0 - 0)] = g i x := by
      apply PiLp.ext; intro j; fin_cases j; simp [g]
    rwa [hfun, hg_eq] at h
  have hagg_grad : ∀ x ∈ Set.univ, HasGradientAt (aggObj f) (aggGrad g x) x := fun x _ ↦ by
    rw [hasGradientAt_iff_hasFDerivAt_innerSL]
    have hsum : ∀ s : Finset (Fin N), HasFDerivAt (fun y ↦ ∑ i ∈ s, f i y)
        (∑ i ∈ s, innerSL ℝ (g i x)) x := fun s ↦ by
      classical
      refine Finset.induction_on s (by simpa using hasFDerivAt_const (0 : ℝ) x) fun a s ha ih ↦ ?_
      simpa [Finset.sum_insert ha] using
        ((hasGradientAt_iff_hasFDerivAt_innerSL).1 (hgrad a x)).fun_add ih
    have hobj : aggObj f = fun y ↦ ∑ i, f i y := funext fun y ↦ aggObj_def f y
    have hlin : (∑ i : Fin N, innerSL ℝ (g i x)) = innerSL ℝ (aggGrad g x) := by
      ext v; simp [aggGrad_def, map_sum]
    simpa [hobj, hlin] using hsum Finset.univ
  constructor
  · rw [isProblemSetup_def]
    refine ⟨Nat.cast_pos.2 hN, by norm_num, ?_, hgrad, fun _ ↦ LipschitzWith.id⟩
    rw [strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ hagg_grad]
    intro x _ y _
    have hsub : aggGrad g y - aggGrad g x = (N : ℝ) • (y - x) := by
      simp only [aggGrad_def, g, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_sub]
    rw [hsub, real_inner_smul_left, real_inner_self_eq_norm_sq]
  · intro x _
    change aggObj f 0 ≤ aggObj f x
    simp only [aggObj_def, f, PiLp.zero_apply, zero_pow two_ne_zero, mul_zero,
      Finset.sum_const_zero]
    exact Finset.sum_nonneg fun _ _ ↦ by positivity

private lemma one_add_mul_le_pow_real {x : ℝ} (hx : -1 ≤ x) (n : ℕ) :
    1 + (n : ℝ) * x ≤ (1 + x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmul := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 + x)
    have hsq : 0 ≤ (n : ℝ) * x ^ 2 := mul_nonneg (Nat.cast_nonneg n) (sq_nonneg x)
    rw [pow_succ, Nat.cast_succ]; nlinarith

private lemma hasUniformTimeAvg_of_periodic {s : ℕ → ℝ} {p : ℕ} {S : ℝ}
    (hp : 1 ≤ p) (hper : ∀ t, s (t + p) = s t)
    (hsum : ∑ k ∈ Finset.range p, s k = S) (hbdd : ∀ t, 0 ≤ s t ∧ s t ≤ 1) :
    HasUniformTimeAvg s (S / (p : ℝ)) := by
  have hmod : ∀ t, s t = s (t % p) := fun t ↦ by
    have hdiv : ∀ q r, s (r + q * p) = s r := fun q r ↦ by
      induction q with
      | zero => simp
      | succ q ih => rw [show r + (q + 1) * p = (r + q * p) + p by ring, hper, ih]
    conv_lhs => rw [← Nat.mod_add_div t p, mul_comm]
    exact hdiv (t / p) (t % p)
  have hblock : ∀ a, ∑ k ∈ Finset.range p, s (a + k) = S := fun a ↦ by
    rw [← hsum]
    refine Finset.sum_bij (fun k _ ↦ (a + k) % p)
      (fun _ _ ↦ Finset.mem_range.2 (Nat.mod_lt _ (by omega)))
      (fun k₁ hk₁ k₂ hk₂ heq ↦ by
        have hsub : k₁ % p = k₂ % p := Nat.ModEq.add_left_cancel' a heq
        rwa [Nat.mod_eq_of_lt (Finset.mem_range.1 hk₁),
          Nat.mod_eq_of_lt (Finset.mem_range.1 hk₂)] at hsub)
      (fun j hj ↦ by
        have hjlt := Finset.mem_range.1 hj
        have hma : a % p < p := Nat.mod_lt a (by omega)
        refine ⟨(p + j - a % p) % p, Finset.mem_range.2 (Nat.mod_lt _ (by omega)), ?_⟩
        calc (a + (p + j - a % p) % p) % p
            = (a % p + (p + j - a % p) % p % p) % p := Nat.add_mod _ _ _
          _ = (a % p % p + (p + j - a % p) % p) % p := by rw [Nat.mod_mod, Nat.mod_mod]
          _ = (a % p + (p + j - a % p)) % p := (Nat.add_mod _ _ _).symm
          _ = (j + p) % p := by congr 1; omega
          _ = j := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hjlt])
      (fun k _ ↦ hmod (a + k))
  have hS_nn : 0 ≤ S := hsum ▸ Finset.sum_nonneg fun k _ ↦ (hbdd k).1
  have hS_le : S ≤ (p : ℝ) := hsum ▸ le_trans (Finset.sum_le_sum fun k _ ↦ (hbdd k).2) (by simp)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 (by omega)
  rw [hasUniformTimeAvg_def]; intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((p : ℝ) / ε)
  refine ⟨max 1 N₀, le_max_left 1 N₀, fun T hT t ↦ ?_⟩
  have hT_pos : (0 : ℝ) < (T : ℝ) :=
    Nat.cast_pos.2 (by have := le_trans (le_max_left 1 N₀) hT; omega)
  have hIcc : ∑ τ ∈ Finset.Icc (t + 1) (t + T), s τ = ∑ k ∈ Finset.range T, s (t + 1 + k) :=
    Finset.sum_bij (fun τ _ ↦ τ - (t + 1))
      (fun _ hτ ↦ Finset.mem_range.2 (by have := Finset.mem_Icc.1 hτ; omega))
      (fun _ ha _ hb h ↦ by have := Finset.mem_Icc.1 ha; have := Finset.mem_Icc.1 hb; omega)
      (fun k hk ↦ ⟨t + 1 + k, Finset.mem_Icc.2 (by have := Finset.mem_range.1 hk; omega), by omega⟩)
      (fun _ hτ ↦ by congr 1; have := Finset.mem_Icc.1 hτ; omega)
  have hq : ∀ q a, ∑ k ∈ Finset.range (q * p), s (a + k) = (q : ℝ) * S := fun q a ↦ by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show (q + 1) * p = q * p + p by ring, Finset.sum_range_add, ih, Nat.cast_succ,
        show ∑ x ∈ Finset.range p, s (a + (q * p + x)) =
          ∑ x ∈ Finset.range p, s ((a + q * p) + x) from
          Finset.sum_congr rfl fun _ _ ↦ by congr 1; omega, hblock]; ring
  have hT_nat : T = (T / p) * p + T % p := by
    have := Nat.div_add_mod T p; rw [mul_comm] at this; exact this.symm
  have hsplit : ∑ k ∈ Finset.range T, s (t + 1 + k) =
      ((T / p : ℕ) : ℝ) * S + ∑ k ∈ Finset.range (T % p), s (t + 1 + (T / p) * p + k) := by
    conv_lhs => rw [hT_nat]
    rw [Finset.sum_range_add, hq]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by congr 1; omega)
  set R : ℝ := ∑ k ∈ Finset.range (T % p), s (t + 1 + (T / p) * p + k)
  have hR_nn : 0 ≤ R := Finset.sum_nonneg fun _ _ ↦ (hbdd _).1
  have hR_le : R ≤ ((T % p : ℕ) : ℝ) :=
    le_trans (Finset.sum_le_sum fun _ _ ↦ (hbdd _).2) (by simp)
  have hrem_lt : ((T % p : ℕ) : ℝ) < (p : ℝ) := Nat.cast_lt.2 (Nat.mod_lt T (by omega))
  have hT_eq : (T : ℝ) = ((T / p : ℕ) : ℝ) * (p : ℝ) + ((T % p : ℕ) : ℝ) := by exact_mod_cast hT_nat
  have hstep : (T : ℝ)⁻¹ * (∑ τ ∈ Finset.Icc (t + 1) (t + T), s τ) - S / (p : ℝ) =
      (R - ((T % p : ℕ) : ℝ) * (S / (p : ℝ))) / (T : ℝ) := by
    rw [hIcc, hsplit]
    field_simp [ne_of_gt hp_pos, ne_of_gt hT_pos]
    rw [hT_eq]; ring
  have habs : |R - ((T % p : ℕ) : ℝ) * (S / (p : ℝ))| ≤ (p : ℝ) := by
    have hSp_nn : 0 ≤ S / (p : ℝ) := div_nonneg hS_nn (le_of_lt hp_pos)
    have hSp_le : S / (p : ℝ) ≤ 1 := (div_le_one hp_pos).2 hS_le
    rw [abs_le]; constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) (T % p)]
  rw [hstep, abs_div, abs_of_pos hT_pos]
  have hT_gt : (p : ℝ) / ε < (T : ℝ) :=
    lt_of_lt_of_le hN₀ (Nat.cast_le.2 (le_trans (le_max_right 1 N₀) hT))
  calc |R - ((T % p : ℕ) : ℝ) * (S / (p : ℝ))| / (T : ℝ) ≤ (p : ℝ) / (T : ℝ) :=
        div_le_div_of_nonneg_right habs (le_of_lt hT_pos)
    _ < ε := (div_lt_iff₀ hT_pos).2 (by linarith [(div_lt_iff₀ hε).1 hT_gt])

/-! ### 1. Counterexample 1: Theorem 1 (`eq:W_minus_generic`) Frozen Time-Index Erratum -/

private lemma quad2_frozen_dec {γ a b : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1 / 60) :
    (a + γ * (-a + 3 * b)) ^ 2 + 4 * (b + γ * -b) ^ 2 - (a ^ 2 + 4 * b ^ 2) ≤
      -(1 / 4) * γ * (a ^ 2 + b ^ 2) := by
  have hlin : -2 * a ^ 2 + 6 * a * b - 8 * b ^ 2 ≤ -(1 / 2) * (a ^ 2 + b ^ 2) := by
    nlinarith [sq_nonneg (a - 2 * b), sq_nonneg b]
  have hquad : (-a + 3 * b) ^ 2 + 4 * (-b) ^ 2 ≤ 15 * (a ^ 2 + b ^ 2) := by
    nlinarith [sq_nonneg (3 * a + b), sq_nonneg a, sq_nonneg b]
  have hexp : (a + γ * (-a + 3 * b)) ^ 2 + 4 * (b + γ * -b) ^ 2 - (a ^ 2 + 4 * b ^ 2) =
      γ * (-2 * a ^ 2 + 6 * a * b - 8 * b ^ 2) + γ ^ 2 * ((-a + 3 * b) ^ 2 + 4 * (-b) ^ 2) := by
    ring
  have h1 := mul_le_mul_of_nonneg_left hlin (le_of_lt hγ₀)
  have h2 := mul_le_mul_of_nonneg_left hquad (sq_nonneg γ)
  have h3 := mul_le_mul_of_nonneg_right (show 15 * γ ^ 2 ≤ (1 / 4) * γ by nlinarith)
    (show 0 ≤ a ^ 2 + b ^ 2 by positivity)
  linarith

/-- Counterexample 1 (`README.md#formalization-notes`): a 2D linear time-varying singularly
perturbed system that
satisfies every literal hypothesis of Theorem 1 with the frozen time index
`W(x + γ f(x, z_eq(x), t), t) - W(x, t) ≤ -c₃ γ ‖x‖²` for `γ ∈ (0, 1 / 60)`, yet diverges
exponentially for every `γ ∈ (0, 1 / 60)`. -/
theorem counterexample_theorem1_frozen_time_index :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → ℕ → EuclideanSpace ℝ (Fin 2))
      (g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) → ℕ → EuclideanSpace ℝ (Fin 1))
      (zeq : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1))
      (U : EuclideanSpace ℝ (Fin 1) → ℕ → ℝ)
      (W : EuclideanSpace ℝ (Fin 2) → ℕ → ℝ)
      (Lf Lg Leq γbar₁ b₁ b₂ b₃ b₄ c₁ c₂ c₃ c₄ : ℝ),
      0 < Lf ∧ 0 < Lg ∧ 0 < Leq ∧ 0 < γbar₁ ∧
      (∀ x₁ x₂ z₁ z₂ t, ‖f x₁ z₁ t - f x₂ z₂ t‖ ≤ Lf * (‖x₁ - x₂‖ + ‖z₁ - z₂‖)) ∧
      (∀ z₁ z₂ x₁ x₂ t, ‖g z₁ x₁ t - g z₂ x₂ t‖ ≤ Lg * (‖z₁ - z₂‖ + ‖x₁ - x₂‖)) ∧
      (∀ x₁ x₂, ‖zeq x₁ - zeq x₂‖ ≤ Leq * ‖x₁ - x₂‖) ∧
      (∀ t, f 0 (zeq 0) t = 0) ∧
      (∀ x t, g (zeq x) x t = zeq x) ∧
      0 < b₁ ∧ 0 < b₂ ∧ 0 < b₃ ∧ 0 < b₄ ∧
      (∀ z t, b₁ * ‖z‖ ^ 2 ≤ U z t ∧ U z t ≤ b₂ * ‖z‖ ^ 2) ∧
      (∀ z x t, U (g (z + zeq x) x t - zeq x) (t + 1) - U z t ≤ -b₃ * ‖z‖ ^ 2) ∧
      (∀ z₁ z₂ t, |U z₁ t - U z₂ t| ≤ b₄ * ‖z₁ - z₂‖ * (‖z₁‖ + ‖z₂‖)) ∧
      0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ 0 < c₄ ∧
      (∀ x t, c₁ * ‖x‖ ^ 2 ≤ W x t ∧ W x t ≤ c₂ * ‖x‖ ^ 2) ∧
      (∀ γ ∈ Set.Ioo 0 γbar₁, ∀ x t,
        W (x + γ • f x (zeq x) t) t - W x t ≤ -c₃ * γ * ‖x‖ ^ 2) ∧
      (∀ x₁ x₂ t, |W x₁ t - W x₂ t| ≤ c₄ * ‖x₁ - x₂‖ * (‖x₁‖ + ‖x₂‖)) ∧
      ∀ γ ∈ Set.Ioo 0 γbar₁, ¬ (∃ κ₁ > 0, ∃ κ₂ > 0, ∀ x₀ z₀ k,
        let s := spTraj f g γ 0 x₀ z₀ k
        Real.sqrt (‖s.1‖ ^ 2 + ‖s.2 - zeq s.1‖ ^ 2) ≤
          κ₁ * Real.sqrt (‖x₀‖ ^ 2 + ‖z₀ - zeq x₀‖ ^ 2) * Real.exp (-κ₂ * (k : ℝ))) := by
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → ℕ → EuclideanSpace ℝ (Fin 2) :=
    fun x _ t ↦ WithLp.toLp 2 (if t % 2 = 0 then ![-x 0 + 3 * x 1, -x 1]
      else ![-x 0, 3 * x 0 - x 1])
  let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) → ℕ → EuclideanSpace ℝ (Fin 1) :=
    fun _ _ _ ↦ 0
  let zeq : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let U : EuclideanSpace ℝ (Fin 1) → ℕ → ℝ := fun z _ ↦ ‖z‖ ^ 2
  let W : EuclideanSpace ℝ (Fin 2) → ℕ → ℝ :=
    fun x t ↦ if t % 2 = 0 then (x 0) ^ 2 + 4 * (x 1) ^ 2 else 4 * (x 0) ^ 2 + (x 1) ^ 2
  refine ⟨f, g, zeq, U, W, 4, 1, 1, 1 / 60, 1, 1, 1, 1, 1, 4, 1 / 4, 4,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · intro x₁ x₂ z₁ z₂ t
    have hsq : ‖f x₁ z₁ t - f x₂ z₂ t‖ ^ 2 ≤ (4 * ‖x₁ - x₂‖) ^ 2 := by
      rw [norm_sq_fin2, mul_pow, norm_sq_fin2]
      by_cases ht : t % 2 = 0 <;>
        simp only [f, ht, ↓reduceIte, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      · nlinarith [sq_nonneg (3 * (x₁ 0 - x₂ 0) + (x₁ 1 - x₂ 1))]
      · nlinarith [sq_nonneg ((x₁ 0 - x₂ 0) + 3 * (x₁ 1 - x₂ 1))]
    have hle : ‖f x₁ z₁ t - f x₂ z₂ t‖ ≤ 4 * ‖x₁ - x₂‖ := by
      nlinarith [norm_nonneg (f x₁ z₁ t - f x₂ z₂ t), norm_nonneg (x₁ - x₂)]
    linarith [norm_nonneg (z₁ - z₂)]
  · intro z₁ z₂ x₁ x₂ t; simp only [g, sub_self, norm_zero, one_mul]; positivity
  · intro x₁ x₂; simp only [zeq, sub_self, norm_zero, one_mul]; exact norm_nonneg _
  · intro t; apply PiLp.ext; intro i; fin_cases i <;> by_cases ht : t % 2 = 0 <;> simp [f, ht]
  · intro _ _; rfl
  · intro z t; exact ⟨by simp [U], by simp [U]⟩
  · intro z x t; simp [U, g, zeq]
  · intro z₁ z₂ t
    simp only [U, one_mul]
    rw [show ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 = (‖z₁‖ - ‖z₂‖) * (‖z₁‖ + ‖z₂‖) by ring, abs_mul,
      abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le z₁ z₂)
      (add_nonneg (norm_nonneg _) (norm_nonneg _))
  · intro x t
    rw [norm_sq_fin2]
    by_cases ht : t % 2 = 0 <;> simp only [W, ht, ↓reduceIte] <;>
      exact ⟨by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)],
             by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]⟩
  · intro γ hγ x t
    rw [norm_sq_fin2]
    by_cases ht : t % 2 = 0
    · simp only [W, f, ht, ↓reduceIte, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      exact quad2_frozen_dec hγ.1 hγ.2
    · simp only [W, f, ht, ↓reduceIte, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith [quad2_frozen_dec (a := x 1) (b := x 0) hγ.1 hγ.2]
  · intro x₁ x₂ t
    have hcs : ∀ u v : EuclideanSpace ℝ (Fin 2),
        |u 0| * |v 0| + |u 1| * |v 1| ≤ ‖u‖ * ‖v‖ := fun u v ↦ by
      have hsq : (|u 0| * |v 0| + |u 1| * |v 1|) ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
        rw [mul_pow, norm_sq_fin2, norm_sq_fin2]
        nlinarith [sq_nonneg (|u 0| * |v 1| - |u 1| * |v 0|), sq_abs (u 0), sq_abs (u 1),
          sq_abs (v 0), sq_abs (v 1)]
      have hnn1 : 0 ≤ |u 0| * |v 0| + |u 1| * |v 1| := by positivity
      have hnn2 : 0 ≤ ‖u‖ * ‖v‖ := mul_nonneg (norm_nonneg u) (norm_nonneg v)
      nlinarith
    have hcs1 := hcs (x₁ - x₂) x₁; have hcs2 := hcs (x₁ - x₂) x₂
    simp only [PiLp.sub_apply] at hcs1 hcs2
    have htri : ∀ a b : ℝ, |a ^ 2 - b ^ 2| ≤ |a - b| * (|a| + |b|) := fun a b ↦ by
      rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring, abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)
    by_cases ht : t % 2 = 0 <;> simp only [W, ht, ↓reduceIte]
    · have habs := abs_add_le ((x₁ 0) ^ 2 - (x₂ 0) ^ 2) (4 * ((x₁ 1) ^ 2 - (x₂ 1) ^ 2))
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at habs
      have hre : (x₁ 0) ^ 2 + 4 * (x₁ 1) ^ 2 - ((x₂ 0) ^ 2 + 4 * (x₂ 1) ^ 2) =
          ((x₁ 0) ^ 2 - (x₂ 0) ^ 2) + 4 * ((x₁ 1) ^ 2 - (x₂ 1) ^ 2) := by ring
      rw [hre]; nlinarith [htri (x₁ 0) (x₂ 0), htri (x₁ 1) (x₂ 1),
        abs_nonneg (x₁ 0 - x₂ 0), abs_nonneg (x₁ 0), abs_nonneg (x₂ 0)]
    · have habs := abs_add_le (4 * ((x₁ 0) ^ 2 - (x₂ 0) ^ 2)) ((x₁ 1) ^ 2 - (x₂ 1) ^ 2)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at habs
      have hre : 4 * (x₁ 0) ^ 2 + (x₁ 1) ^ 2 - (4 * (x₂ 0) ^ 2 + (x₂ 1) ^ 2) =
          4 * ((x₁ 0) ^ 2 - (x₂ 0) ^ 2) + ((x₁ 1) ^ 2 - (x₂ 1) ^ 2) := by ring
      rw [hre]; nlinarith [htri (x₁ 0) (x₂ 0), htri (x₁ 1) (x₂ 1),
        abs_nonneg (x₁ 1 - x₂ 1), abs_nonneg (x₁ 1), abs_nonneg (x₂ 1)]
  · intro γ hγ ⟨κ₁, hκ₁, κ₂, hκ₂, hbound⟩
    rcases hγ with ⟨hγ₀, hγ₁⟩
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    have hgrow : ∀ k : ℕ,
        (1 + γ / 2) ^ k ≤ (spTraj f g γ 0 x₀ 0 (2 * k)).1 0 ∧
        (1 + γ / 2) ^ k ≤ (spTraj f g γ 0 x₀ 0 (2 * k)).1 1 := fun k ↦ by
      induction k with
      | zero => simp [x₀]
      | succ k ih =>
        set s := spTraj f g γ 0 x₀ 0 (2 * k)
        have h2k : (0 + 2 * k) % 2 = 0 := by omega
        have h2k1 : (0 + (2 * k + 1)) % 2 ≠ 0 := by omega
        rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, spTraj_succ, spTraj_succ]
        simp only [f, h2k, h2k1, ↓reduceIte, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        have ha : (1 - γ) ^ 2 + 3 * γ * (1 - γ) ≥ 1 + γ / 2 := by nlinarith
        have hb : 3 * γ * (1 - γ) + (9 * γ ^ 2 + (1 - γ) ^ 2) ≥ 1 + γ / 2 := by nlinarith
        have hc_nn : 0 ≤ (1 + γ / 2) ^ k := pow_nonneg (by linarith) k
        have heq0 : (s.1 0 + γ * (-s.1 0 + 3 * s.1 1)) +
            γ * -(s.1 0 + γ * (-s.1 0 + 3 * s.1 1)) =
            (1 - γ) ^ 2 * s.1 0 + 3 * γ * (1 - γ) * s.1 1 := by ring
        have heq1 : (s.1 1 + γ * -s.1 1) +
            γ * (3 * (s.1 0 + γ * (-s.1 0 + 3 * s.1 1)) - (s.1 1 + γ * -s.1 1)) =
            3 * γ * (1 - γ) * s.1 0 + (9 * γ ^ 2 + (1 - γ) ^ 2) * s.1 1 := by ring
        rw [heq0, heq1, pow_succ']
        exact ⟨by nlinarith [ih.1, ih.2], by nlinarith [ih.1, ih.2]⟩
    obtain ⟨k, hk⟩ := exists_nat_gt ((κ₁ * Real.sqrt 2) / (γ / 2))
    have hbk := hbound x₀ 0 (2 * k)
    have hx0_norm : ‖x₀‖ ^ 2 = 2 := by rw [norm_sq_fin2]; norm_num [x₀]
    simp only [zeq, sub_zero, norm_zero, zero_pow two_ne_zero, add_zero, hx0_norm] at hbk
    have hexp_le : Real.exp (-κ₂ * ((2 * k : ℕ) : ℝ)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith [Nat.cast_nonneg (α := ℝ) (2 * k)]
    have hsqrt_le : Real.sqrt (‖(spTraj f g γ 0 x₀ 0 (2 * k)).1‖ ^ 2) ≤
        Real.sqrt (‖(spTraj f g γ 0 x₀ 0 (2 * k)).1‖ ^ 2 +
          ‖(spTraj f g γ 0 x₀ 0 (2 * k)).2‖ ^ 2) :=
      Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖(spTraj f g γ 0 x₀ 0 (2 * k)).2‖])
    have hlhs : 1 + (k : ℝ) * (γ / 2) ≤ Real.sqrt (‖(spTraj f g γ 0 x₀ 0 (2 * k)).1‖ ^ 2) := by
      rw [Real.sqrt_sq (norm_nonneg _)]
      have hcoord : (spTraj f g γ 0 x₀ 0 (2 * k)).1 0 ≤ ‖(spTraj f g γ 0 x₀ 0 (2 * k)).1‖ := by
        have hsq : ((spTraj f g γ 0 x₀ 0 (2 * k)).1 0) ^ 2 ≤
            ‖(spTraj f g γ 0 x₀ 0 (2 * k)).1‖ ^ 2 := by
          rw [norm_sq_fin2]; linarith [sq_nonneg ((spTraj f g γ 0 x₀ 0 (2 * k)).1 1)]
        nlinarith [norm_nonneg (spTraj f g γ 0 x₀ 0 (2 * k)).1]
      exact le_trans (one_add_mul_le_pow_real (by linarith) k) (le_trans (hgrow k).1 hcoord)
    have hrhs : κ₁ * Real.sqrt 2 * Real.exp (-κ₂ * ((2 * k : ℕ) : ℝ)) ≤ κ₁ * Real.sqrt 2 := by
      nlinarith [mul_nonneg (le_of_lt hκ₁) (Real.sqrt_nonneg 2)]
    have hgt : κ₁ * Real.sqrt 2 < (k : ℝ) * (γ / 2) :=
      (div_lt_iff₀ (by positivity : (0 : ℝ) < γ / 2)).1 hk
    linarith

/-! ### 2. Counterexample 2: Quantifier-Order Errata in Theorems 1 and 2 -/

/-- Elementary contradiction against a uniform exponential decay rate for `(1 - γ)^k`
as `γ → 0⁺`. -/
private lemma not_uniform_geom_decay {γbar c₂ : ℝ} (c₁ : ℝ) (hγbar : 0 < γbar) (hc₂ : 0 < c₂) :
    ∃ γ ∈ Set.Ioo (0 : ℝ) γbar, ∃ k : ℕ, c₁ * Real.exp (-c₂ * (k : ℝ)) < |(1 - γ) ^ k| := by
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * c₁ / c₂)
  set γ : ℝ := min (γbar / 2) (1 / (2 * ((k : ℝ) + 1)))
  have hγ_pos : 0 < γ := lt_min (by linarith) (by positivity)
  have hγ_lt : γ < γbar := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hγbar)
  have hγ_le : γ ≤ 1 / (2 * ((k : ℝ) + 1)) := min_le_right _ _
  refine ⟨γ, ⟨hγ_pos, hγ_lt⟩, k, ?_⟩
  have h1γ_nn : 0 ≤ 1 - γ := by
    have : γ ≤ 1 / 2 := le_trans hγ_le (by
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      linarith [Nat.cast_nonneg (α := ℝ) k])
    linarith
  have hlhs : 1 / 2 ≤ |(1 - γ) ^ k| := by
    rw [abs_of_nonneg (pow_nonneg h1γ_nn k)]
    have hbern : 1 + (k : ℝ) * (-γ) ≤ (1 - γ) ^ k := by
      simpa [sub_eq_add_neg] using one_add_mul_le_pow_real (x := -γ) (by linarith) k
    have hkγ : (k : ℝ) * γ ≤ 1 / 2 := le_trans
      (mul_le_mul_of_nonneg_left hγ_le (Nat.cast_nonneg k)) (by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]; linarith)
    linarith
  have hrhs : c₁ * Real.exp (-c₂ * (k : ℝ)) < 1 / 2 := by
    have hlin : 2 * c₁ < (k : ℝ) * c₂ := (div_lt_iff₀ hc₂).1 hk
    have hexp : 2 * c₁ < Real.exp (c₂ * (k : ℝ)) := by
      linarith [Real.add_one_le_exp (c₂ * (k : ℝ))]
    rw [show -c₂ * (k : ℝ) = -(c₂ * (k : ℝ)) by ring, Real.exp_neg, ← div_eq_mul_inv,
      div_lt_iff₀ (Real.exp_pos _)]
    linarith
  linarith

/-- Counterexample 2a (`README.md#formalization-notes`): in Theorem 1, the decay constants
`(κ₁, κ₂)` must depend on
the step size `γ` (they cannot be chosen uniformly for all `γ ∈ (0, γbar)`). -/
theorem counterexample_theorem1_quantifier_order :
    let f : ℝ → ℝ → ℕ → ℝ := fun x _ _ ↦ -x
    let g : ℝ → ℝ → ℕ → ℝ := fun _ _ _ ↦ 0
    let zeq : ℝ → ℝ := fun _ ↦ 0
    let U : ℝ → ℕ → ℝ := fun z _ ↦ z ^ 2
    let W : ℝ → ℕ → ℝ := fun x _ ↦ x ^ 2
    (∀ x₁ x₂ z₁ z₂ t, ‖f x₁ z₁ t - f x₂ z₂ t‖ ≤ 1 * (‖x₁ - x₂‖ + ‖z₁ - z₂‖)) ∧
    (∀ z₁ z₂ x₁ x₂ t, ‖g z₁ x₁ t - g z₂ x₂ t‖ ≤ 1 * (‖z₁ - z₂‖ + ‖x₁ - x₂‖)) ∧
    (∀ x₁ x₂, ‖zeq x₁ - zeq x₂‖ ≤ 1 * ‖x₁ - x₂‖) ∧
    (∀ t, f 0 (zeq 0) t = 0) ∧ (∀ x t, g (zeq x) x t = zeq x) ∧
    (∀ z t, 1 * ‖z‖ ^ 2 ≤ U z t ∧ U z t ≤ 1 * ‖z‖ ^ 2) ∧
    (∀ z x t, U (g (z + zeq x) x t - zeq x) (t + 1) - U z t ≤ -1 * ‖z‖ ^ 2) ∧
    (∀ z₁ z₂ t, |U z₁ t - U z₂ t| ≤ 1 * ‖z₁ - z₂‖ * (‖z₁‖ + ‖z₂‖)) ∧
    (∀ x t, 1 * ‖x‖ ^ 2 ≤ W x t ∧ W x t ≤ 1 * ‖x‖ ^ 2) ∧
    (∀ γ ∈ Set.Ioo (0 : ℝ) 1, ∀ x t,
      W (x + γ • f x (zeq x) t) (t + 1) - W x t ≤ -1 * γ * ‖x‖ ^ 2) ∧
    (∀ x₁ x₂ t, |W x₁ t - W x₂ t| ≤ 1 * ‖x₁ - x₂‖ * (‖x₁‖ + ‖x₂‖)) ∧
    ¬ (∃ γbar ∈ Set.Ioo (0 : ℝ) 1, ∃ κ₁ > 0, ∃ κ₂ > 0, ∀ γ ∈ Set.Ioo 0 γbar, ∀ x₀ z₀ k,
      let s := spTraj f g γ 0 x₀ z₀ k
      Real.sqrt (‖s.1‖ ^ 2 + ‖s.2 - zeq s.1‖ ^ 2) ≤
        κ₁ * Real.sqrt (‖x₀‖ ^ 2 + ‖z₀ - zeq x₀‖ ^ 2) * Real.exp (-κ₂ * (k : ℝ))) := by
  intro f g zeq U W
  refine ⟨fun x₁ x₂ z₁ z₂ _ ↦ by
      simp only [f, neg_sub_neg, one_mul, norm_sub_rev]
      linarith [norm_nonneg (z₁ - z₂)],
    fun _ _ _ _ _ ↦ by simp only [g, sub_self, norm_zero, one_mul]; positivity,
    fun _ _ ↦ by simp [zeq], fun _ ↦ by simp [f],
    fun _ _ ↦ rfl, fun _ _ ↦ by simp [U], fun _ _ _ ↦ by simp [U, g, zeq],
    fun z₁ z₂ _ ↦ by
      simp only [U, one_mul, Real.norm_eq_abs]
      rw [show z₁ ^ 2 - z₂ ^ 2 = (z₁ - z₂) * (z₁ + z₂) by ring, abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_add_le z₁ z₂) (abs_nonneg _),
    fun _ _ ↦ by simp [W],
    fun γ hγ x _ ↦ by
      simp only [W, f, smul_eq_mul, Real.norm_eq_abs, sq_abs]; nlinarith [hγ.1, hγ.2, sq_nonneg x],
    fun x₁ x₂ _ ↦ by
      simp only [W, one_mul, Real.norm_eq_abs]
      rw [show x₁ ^ 2 - x₂ ^ 2 = (x₁ - x₂) * (x₁ + x₂) by ring, abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_add_le x₁ x₂) (abs_nonneg _), ?_⟩
  rintro ⟨γbar, hγbar, κ₁, _hκ₁, κ₂, hκ₂, hbound⟩
  rcases not_uniform_geom_decay κ₁ hγbar.1 hκ₂ with ⟨γ, hγ, k, hlt⟩
  have htraj : ∀ n : ℕ, spTraj f g γ 0 1 0 n = ((1 - γ) ^ n, 0) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [spTraj_succ, ih]; refine Prod.ext ?_ rfl
      simp only [f, smul_eq_mul]; rw [pow_succ]; ring
  have hbk := hbound γ hγ 1 0 k
  rw [htraj k] at hbk
  simp only [zeq, sub_zero, norm_zero, zero_pow two_ne_zero, add_zero, Real.norm_eq_abs, abs_one,
    one_pow, Real.sqrt_one, mul_one, Real.sqrt_sq_eq_abs, abs_abs] at hbk
  linarith

/-- Counterexample 2b (`README.md#formalization-notes`): on `K_2` (`⊤ : SimpleGraph (Fin 2)`),
`f_i(x) = (1/2) ‖x‖²`,
`g_i(x) = x`, the literal quantifier order in Theorem 2 fails both for arbitrary initial states `x₀`
and even for fixed `(ρ, α, δ, x₀, z₀)` because the decay rate `c₂` must depend on `γ`. -/
theorem counterexample_theorem2_quantifier_order :
    let G : SimpleGraph (Fin 2) := ⊤
    let f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ (1 / 2 : ℝ) * (x 0) ^ 2
    let g : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ x ↦ x
    G.Connected ∧ IsProblemSetup f g 2 1 ∧ IsMinOn (aggObj f) Set.univ 0 ∧
      ¬ (∃ γbar > 0, ∃ c₁ > 0, ∃ c₂ > 0,
          ∀ ρ > 0, ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ γ ∈ Set.Ioo (0 : ℝ) γbar,
            ∀ δ ∈ Set.Ioo (0 : ℝ) (2 * 2 / ((2 : ℝ) * (1 : ℝ) ^ 2)),
              ∀ x₀ z₀ t i,
                ‖(atgTraj G g γ δ α ρ x₀ z₀ t).1 i - 0‖ ≤ c₁ * Real.exp (-c₂ * (t : ℝ))) ∧
      ¬ (∃ γbar > 0, ∃ c₁ > 0, ∃ c₂ > 0,
          ∀ γ ∈ Set.Ioo (0 : ℝ) γbar, ∀ (t : ℕ) (i : Fin 2),
            ‖(atgTraj G g γ 1 (1 / 2) 1
              (consensusVec 2 (WithLp.toLp 2 ![1])) 0 t).1 i - 0‖ ≤
              c₁ * Real.exp (-c₂ * (t : ℝ))) := by
  intro G f g
  have hconn : G.Connected := SimpleGraph.Connected.mk fun u v ↦
    if huv : u = v then huv ▸ SimpleGraph.Reachable.refl u else SimpleGraph.Adj.reachable huv
  have hprob := isProblemSetup_half_sq (N := 2) (by omega)
  have hfixed : ¬ (∃ γbar > 0, ∃ c₁ > 0, ∃ c₂ > 0,
      ∀ γ ∈ Set.Ioo (0 : ℝ) γbar, ∀ (t : ℕ) (i : Fin 2),
        ‖(atgTraj G g γ 1 (1 / 2) 1
          (consensusVec 2 (WithLp.toLp 2 ![1])) 0 t).1 i - 0‖ ≤
          c₁ * Real.exp (-c₂ * (t : ℝ))) := by
    rintro ⟨γbar, hγbar, c₁, _hc₁, c₂, hc₂, hbound⟩
    rcases not_uniform_geom_decay c₁ hγbar hc₂ with ⟨γ, hγ, k, hlt⟩
    let x₀ := consensusVec 2 (WithLp.toLp 2 ![1])
    have hdiag : ∀ t : ℕ,
        (∀ i : Fin 2, (atgTraj G g γ 1 (1 / 2) 1 x₀ 0 t).1 i =
          (1 - γ) ^ t • WithLp.toLp 2 ![1]) ∧
        (∀ e : Arc G, ((atgTraj G g γ 1 (1 / 2) 1 x₀ 0 t).2 e).ofLp.1 =
          ((atgTraj G g γ 1 (1 / 2) 1 x₀ 0 t).2 e).ofLp.2) := fun t ↦ by
      induction t with
      | zero => exact ⟨fun i ↦ by simp [x₀], fun e ↦ by simp [atgTraj_zero]⟩
      | succ t ih =>
        rw [atgTraj_succ, atgLocalStep_eq_atgAggStep]
        have hinc_eq : incXAdjOp G (atgTraj G g γ 1 (1 / 2) 1 x₀ 0 t).2 =
            incGAdjOp G (atgTraj G g γ 1 (1 / 2) 1 x₀ 0 t).2 := by
          apply PiLp.ext; intro i
          simp only [incXAdjOp_apply, incGAdjOp_apply, incAdjOp_apply, WithLp.ofLp_sum,
            Prod.fst_sum, Prod.snd_sum]
          exact Finset.sum_congr rfl fun e _ ↦ ih.2 e
        have hstack_eq : stackGrad g (atgTraj G g γ 1 (1 / 2) 1 x₀ 0 t).1 =
            (atgTraj G g γ 1 (1 / 2) 1 x₀ 0 t).1 := by
          apply PiLp.ext; intro i; simp [stackGrad_apply, g]
        constructor
        · intro i
          rw [atgAggStep_fst, hstack_eq, hinc_eq]
          simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, mul_one]
          rw [ih.1 i, pow_succ']; module
        · intro e
          rw [atgAggStep_snd]
          have hadmm_eq : ((admmOp G 1 (atgTraj G g γ 1 (1 / 2) 1 x₀ 0 t).2 e).ofLp).1 =
              ((admmOp G 1 (atgTraj G g γ 1 (1 / 2) 1 x₀ 0 t).2 e).ofLp).2 := by
            rw [admmOp_apply]
            have hinc_a : ((incAdjOp G (atgTraj G g γ 1 (1 / 2) 1 x₀ 0 t).2 e.1.2).ofLp).1 =
                ((incAdjOp G (atgTraj G g γ 1 (1 / 2) 1 x₀ 0 t).2 e.1.2).ofLp).2 := by
              simpa [incXAdjOp_apply, incGAdjOp_apply] using
                congrArg (fun u : StateSpace 2 1 ↦ u e.1.2) hinc_eq
            simp only [WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul, Prod.fst_sub,
              Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
              ih.2 e, ih.2 (arcSwap e), hinc_a]
          simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, swapOp_apply, incOp_apply,
            dualScaleOp_apply, stackPair_apply, g, WithLp.ofLp_add, WithLp.ofLp_sub,
            WithLp.ofLp_smul, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
            Prod.smul_fst, Prod.smul_snd, ih.2 e, hadmm_eq]
    have hbk := hbound γ hγ k 0
    rw [(hdiag k).1 0, sub_zero, norm_smul, Real.norm_eq_abs,
      show ‖(WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1))‖ = 1 by rw [norm_fin1]; simp,
      mul_one] at hbk
    linarith
  refine ⟨hconn, by simpa only [Nat.cast_ofNat] using hprob.1, hprob.2, ?_, hfixed⟩
  rintro ⟨γbar, hγbar, c₁, hc₁, c₂, hc₂, hall⟩
  exact hfixed ⟨γbar, hγbar, c₁, hc₁, c₂, hc₂, fun γ hγ t i ↦
    hall 1 zero_lt_one (1 / 2) ⟨by norm_num, by norm_num⟩ γ hγ 1
      ⟨by norm_num, by norm_num⟩ (consensusVec 2 (WithLp.toLp 2 ![1])) 0 t i⟩

/-! ### 3. Joint Non-Vacuity Witness for Theorems 2, 3, and 4 -/

/-- Joint non-vacuity witness: a heterogeneous quadratic problem on `K_2`
(`f_0(x) = (x 0 - 1)²`, `f_1(x) = (x 0 + 1)²`, `μ = 4`, `L = 2`, unique minimizer `x⋆ = 0`)
with nontrivial asynchronous and lossy periodic activations `(lam, beta)` satisfying all
hypotheses of Theorems 2, 3, and 4 simultaneously. -/
theorem joint_nonvacuity_witness :
    ∃ (G : SimpleGraph (Fin 2)) (_ : DecidableRel G.Adj)
      (f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ)
      (g : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (lam : ℕ → Fin 2 → Bool) (beta : ℕ → Arc G → Bool),
      G.Connected ∧ IsProblemSetup f g 4 2 ∧ IsMinOn (aggObj f) Set.univ 0 ∧
      HasNetworkImperfections G lam beta ∧ HasUniformLinkAverages G lam beta ∧
      (f 0 ≠ f 1) ∧ (∃ t i, lam t i = false) ∧ (∃ t e, beta t e = false) := by
  let G : SimpleGraph (Fin 2) := ⊤
  let f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun i x ↦ if i = 0 then (x 0 - 1) ^ 2 else (x 0 + 1) ^ 2
  let g : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun i x ↦ if i = 0 then WithLp.toLp 2 ![2 * (x 0 - 1)] else WithLp.toLp 2 ![2 * (x 0 + 1)]
  let lam : ℕ → Fin 2 → Bool := fun t i ↦ (t % 2 == i.1)
  let beta : ℕ → Arc G → Bool := fun t _ ↦ decide (t % 4 < 2)
  refine ⟨G, inferInstance, f, g, lam, beta, ?_, ?_, ?_, ?_, ?_, ?_, ⟨0, 1, rfl⟩,
    ⟨2, ⟨(0, 1), by decide⟩, rfl⟩⟩
  · exact SimpleGraph.Connected.mk fun u v ↦
      if huv : u = v then huv ▸ SimpleGraph.Reachable.refl u else SimpleGraph.Adj.reachable huv
  · have hgrad : ∀ i x, HasGradientAt (f i) (g i x) x := fun i x ↦ by
      fin_cases i
      · simpa [f, g] using hasGradientAt_quad_fin1 1 1 x
      · have h := hasGradientAt_quad_fin1 1 (-1) x
        have hfun : (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ) * (y 0 - -1) ^ 2) = f 1 := by
          ext y; simp [f]
        have hg_eq : WithLp.toLp 2 ![2 * (1 : ℝ) * (x 0 - -1)] = g 1 x := by
          apply PiLp.ext; intro j; fin_cases j; simp [g]
        rwa [hfun, hg_eq] at h
    have hlip : ∀ i, LipschitzWith 2 (g i) := fun i ↦ by
      rw [lipschitzWith_iff_dist_le_mul]; intro x y
      rw [dist_eq_norm, dist_eq_norm, norm_fin1, norm_fin1]
      fin_cases i
      · simp only [g, Fin.mk_zero, ↓reduceIte, PiLp.sub_apply, Matrix.cons_val_zero]
        rw [show 2 * (x 0 - 1) - 2 * (y 0 - 1) = 2 * (x 0 - y 0) by ring, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]; simp
      · simp only [g, Fin.mk_one, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte,
          PiLp.sub_apply, Matrix.cons_val_zero]
        rw [show 2 * (x 0 + 1) - 2 * (y 0 + 1) = 2 * (x 0 - y 0) by ring, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]; simp
    rw [isProblemSetup_def]
    refine ⟨by norm_num, by norm_num, ?_, hgrad, hlip⟩
    have hagg_grad : ∀ x ∈ Set.univ, HasGradientAt (aggObj f) (aggGrad g x) x := fun x _ ↦ by
      rw [hasGradientAt_iff_hasFDerivAt_innerSL]
      have hsum : aggObj f = fun y ↦ f 0 y + f 1 y := by ext y; simp [aggObj_def, Fin.sum_univ_two]
      have hlin : innerSL ℝ (g 0 x) + innerSL ℝ (g 1 x) = innerSL ℝ (aggGrad g x) := by
        ext v; simp [aggGrad_def, Fin.sum_univ_two]
      rw [hsum, ← hlin]
      exact ((hasGradientAt_iff_hasFDerivAt_innerSL).1 (hgrad 0 x)).fun_add
        ((hasGradientAt_iff_hasFDerivAt_innerSL).1 (hgrad 1 x))
    rw [strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ hagg_grad]
    intro x _ y _
    have h4 : aggGrad g y - aggGrad g x = (4 : ℝ) • (y - x) := by
      apply PiLp.ext; intro j; fin_cases j
      simp only [aggGrad_def, Fin.sum_univ_two, g, Fin.mk_zero, ↓reduceIte, Fin.one_eq_zero_iff,
        Nat.reduceEqDiff, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
        Matrix.cons_val_zero, smul_eq_mul]; ring
    rw [h4, real_inner_smul_left, real_inner_self_eq_norm_sq]
  · intro x _
    change aggObj f 0 ≤ aggObj f x
    simp only [aggObj_def, Fin.sum_univ_two, f, ↓reduceIte, Fin.one_eq_zero_iff,
      Nat.reduceEqDiff, PiLp.zero_apply]
    nlinarith [sq_nonneg (x 0)]
  · rw [hasNetworkImperfections_def]
    constructor
    · refine ⟨4, ?_⟩; rw [isEssentiallyCyclic_def]; refine ⟨by omega, fun t ↦ ?_⟩
      have hrem : ∀ r : ℕ, r < 4 → ∃ τ ∈ Finset.Icc (t + 1) (t + 4), τ % 4 = r := fun r hr ↦ by
        by_cases h1 : (t + 1) % 4 = r
        · exact ⟨t + 1, Finset.mem_Icc.2 (by omega), h1⟩
        · by_cases h2 : (t + 2) % 4 = r
          · exact ⟨t + 2, Finset.mem_Icc.2 (by omega), h2⟩
          · by_cases h3 : (t + 3) % 4 = r
            · exact ⟨t + 3, Finset.mem_Icc.2 (by omega), h3⟩
            · exact ⟨t + 4, Finset.mem_Icc.2 (by omega), by omega⟩
      refine ⟨fun i ↦ ?_, fun e ↦ ?_⟩
      · fin_cases i
        · rcases hrem 0 (by omega) with ⟨τ, hτ, hm⟩; exact ⟨τ, hτ, by simp [lam]; omega⟩
        · rcases hrem 1 (by omega) with ⟨τ, hτ, hm⟩; exact ⟨τ, hτ, by simp [lam]; omega⟩
      · rcases e with ⟨⟨u, v⟩, _⟩; fin_cases u
        · rcases hrem 0 (by omega) with ⟨τ, hτ, hm⟩; exact ⟨τ, hτ, by simp [lam, beta, hm]; omega⟩
        · rcases hrem 1 (by omega) with ⟨τ, hτ, hm⟩; exact ⟨τ, hτ, by simp [lam, beta, hm]; omega⟩
    · intro i
      have hsum : ∑ k ∈ Finset.range 2, boolInd (lam k i) = 1 := by
        rw [Finset.sum_range_succ, Finset.sum_range_one]; fin_cases i <;> simp [lam]
      refine ⟨1 / 2, ?_⟩
      simpa only [Nat.cast_ofNat] using
        hasUniformTimeAvg_of_periodic (s := fun t ↦ boolInd (lam t i)) (p := 2) (S := 1)
          (by omega) (fun t ↦ by simp [lam]) hsum (fun t ↦ ⟨boolInd_nonneg _, boolInd_le_one _⟩)
  · rw [hasUniformLinkAverages_def]; intro e
    have hsum : ∑ k ∈ Finset.range 4, boolInd (lam k e.1.1 && beta k e) = 1 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      rcases e with ⟨⟨u, v⟩, _⟩; fin_cases u <;> simp [lam, beta]
    have hper : ∀ t, boolInd (lam (t + 4) e.1.1 && beta (t + 4) e) =
        boolInd (lam t e.1.1 && beta t e) := fun t ↦ by
      have h2 : (t + 4) % 2 = t % 2 := by omega
      have h4 : (t + 4) % 4 = t % 4 := by omega
      simp [lam, beta, h2, h4]
    refine ⟨1 / 4, ?_⟩
    simpa only [Nat.cast_ofNat] using
      hasUniformTimeAvg_of_periodic (s := fun t ↦ boolInd (lam t e.1.1 && beta t e))
        (p := 4) (S := 1) (by omega) hper hsum (fun t ↦ ⟨boolInd_nonneg _, boolInd_le_one _⟩)
  · intro heq
    have h1 := congrArg (fun φ ↦ φ (WithLp.toLp 2 ![1])) heq
    simp [f] at h1; norm_num at h1

end

end Papers.arxiv_2309_14142
