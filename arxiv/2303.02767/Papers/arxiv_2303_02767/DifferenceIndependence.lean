module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiongyan Wang, Xiao Yao, "Difference
   independence of the Euler gamma function", arXiv:2303.02767,
   https://arxiv.org/abs/2303.02767. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_02767.ShiftReduction

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finsupp.BigOperators

/-!
# Difference Independence of the Euler Gamma Function

This module completes the proof of algebraic difference independence of the Euler gamma function
`Γ` over `ℂ` from Qiongyan Wang and Xiao Yao, "Difference independence of the Euler gamma
function" (`arXiv:2303.02767`):

1. **Root analysis of the shift multiplier `R`**: starting from `gammaShiftOp_eq_mul_of_minimal`
   for a minimal counterexample `Q ∈ vanishingIdeal a`, any root `β` of `R` outside `{-a_k}`
   divides out `X - (β + 1)` from `Q` and lowers `(leadingPolyCoeff Q).natDegree` (Case 1), while
   any root `-a_{k₀}` forces `Y_{k₀} ∣ Q` when `a ∈ nonIntDiffSet n` and lowers `leadingMonomial Q`
   in `lexLt` (Case 2).
2. **Main theorem**: for any `a ∈ nonIntDiffSet n`, no nonzero polynomial in
   `ℂ[X, Y_0, …, Y_{n-1}]` vanishes along `(s, Γ(s + a_0), …, Γ(s + a_{n-1}))` on `poleFreeSet a`
   (or on any nonempty open subset `U ⊆ ℂ`, or on all of `ℂ`).

## Main declarations
- `Papers.arxiv_2303_02767.evalXZeroSlice`, `Papers.arxiv_2303_02767.scaleVars`,
  `Papers.arxiv_2303_02767.zeroSlice`: variable-specialization and scaling homomorphisms used in
  the root analysis at `-a_{k₀}`.
- `Papers.arxiv_2303_02767.difference_independence_gamma`,
  `Papers.arxiv_2303_02767.difference_independence_gamma_of_isOpen`,
  `Papers.arxiv_2303_02767.difference_independence_gamma_univ`: algebraic difference independence
  of `Γ` for tuples in `nonIntDiffSet n`.

## Source correspondence
- `arXiv:2303.02767` (`main.tex`), Section 2: root analysis of `R` and proof of the main theorem.
- `arXiv:2303.02767` (`main.tex`), Section 1 (`thm-difference-Holder`): algebraic difference
  independence of `Γ` for tuples in `ℋ`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2303_02767

open scoped Topology

/-! ### Case 1: Root of `R` outside `{-a_k}` -/

private lemma eval_coeff_add_one_eq_zero_of_root_outside {n : ℕ} {a : Fin n → ℂ}
    {Q : MvPolynomial (Fin (n + 1)) ℂ} {R : Polynomial ℂ} {β : ℂ}
    (hmul : gammaShiftOp a Q = (splitXEquiv n).symm (MvPolynomial.C R) * Q)
    (hRβ : R.eval β = 0) (hβ : ∀ k : Fin n, β + a k ≠ 0) (i : Fin n →₀ ℕ) :
    ((splitXEquiv n Q).coeff i).eval (β + 1) = 0 := by
  have hsplit : splitXEquiv n (gammaShiftOp a Q) = MvPolynomial.C R * splitXEquiv n Q := by
    rw [hmul, map_mul, AlgEquiv.apply_symm_apply]
  have hcoeff := congrArg (fun S : MvPolynomial (Fin n) (Polynomial ℂ) => S.coeff i) hsplit
  rw [splitXEquiv_gammaShiftOp_coeff, MvPolynomial.coeff_C_mul] at hcoeff
  have hev := congrArg (Polynomial.eval β) hcoeff
  simp only [Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_C, hRβ,
    zero_mul] at hev
  have hprod_ne : (∏ k : Fin n, (β + a k) ^ (i k)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero (i k) (hβ k)
  exact (mul_eq_zero.mp hev).resolve_right hprod_ne

private lemma exists_factor_of_eval_coeff_eq_zero {n : ℕ}
    {Q : MvPolynomial (Fin (n + 1)) ℂ} {c : ℂ}
    (hcoeff : ∀ i : Fin n →₀ ℕ, ((splitXEquiv n Q).coeff i).eval c = 0) :
    ∃ Q₁ : MvPolynomial (Fin (n + 1)) ℂ,
      Q = (MvPolynomial.X 0 - MvPolynomial.C c) * Q₁ ∧
        ∀ i : Fin n →₀ ℕ,
          (splitXEquiv n Q).coeff i =
            (Polynomial.X - Polynomial.C c) * (splitXEquiv n Q₁).coeff i := by
  classical
  set p : Polynomial ℂ := Polynomial.X - Polynomial.C c
  have hp_ne : p ≠ 0 := (Polynomial.monic_X_sub_C c).ne_zero
  let S₁ : MvPolynomial (Fin n) (Polynomial ℂ) :=
    ∑ i ∈ (splitXEquiv n Q).support,
      MvPolynomial.monomial i ((splitXEquiv n Q).coeff i / p)
  have hS₁_coeff : ∀ i : Fin n →₀ ℕ, S₁.coeff i = (splitXEquiv n Q).coeff i / p := by
    intro i
    simp only [S₁, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
    split_ifs with hi
    · rfl
    · rw [MvPolynomial.notMem_support_iff.mp hi, EuclideanDomain.zero_div]
  have hmul_S₁ : MvPolynomial.C p * S₁ = splitXEquiv n Q := by
    refine MvPolynomial.ext _ _ fun i => ?_
    rw [MvPolynomial.coeff_C_mul, hS₁_coeff i]
    have hdvd : p ∣ (splitXEquiv n Q).coeff i :=
      Polynomial.dvd_iff_isRoot.mpr (Polynomial.IsRoot.def.mpr (hcoeff i))
    exact EuclideanDomain.mul_div_cancel' hp_ne hdvd
  refine ⟨(splitXEquiv n).symm S₁, ?_, ?_⟩
  · have hCp : (splitXEquiv n).symm (MvPolynomial.C p) = MvPolynomial.X 0 - MvPolynomial.C c := by
      simp only [p, map_sub, splitXEquiv_symm_C_X, splitXEquiv_symm_C_C]
    calc
      Q = (splitXEquiv n).symm (splitXEquiv n Q) := (AlgEquiv.symm_apply_apply _ _).symm
      _ = (splitXEquiv n).symm (MvPolynomial.C p * S₁) := by rw [hmul_S₁]
      _ = (MvPolynomial.X 0 - MvPolynomial.C c) * (splitXEquiv n).symm S₁ := by
        rw [map_mul, hCp]
  · intro i
    rw [AlgEquiv.apply_symm_apply, ← hmul_S₁, MvPolynomial.coeff_C_mul]

private lemma mem_vanishingIdeal_of_sub_mul {n : ℕ} {a : Fin n → ℂ}
    {Q Q₁ : MvPolynomial (Fin (n + 1)) ℂ} {c : ℂ} (hQ : Q ∈ vanishingIdeal a)
    (hfac : Q = (MvPolynomial.X 0 - MvPolynomial.C c) * Q₁) :
    Q₁ ∈ vanishingIdeal a := by
  rw [mem_vanishingIdeal_iff] at hQ ⊢
  have hne_c : ∀ s ∈ poleFreeSet a, s ≠ c → evalGamma a Q₁ s = 0 := by
    intro s hs hne
    have hev : evalGamma a Q s = 0 := hQ s hs
    rw [hfac, evalGamma_mul, evalGamma_sub, evalGamma_X_zero, evalGamma_C] at hev
    exact (mul_eq_zero.mp hev).resolve_left (sub_ne_zero.mpr hne)
  intro s hs
  by_cases hsc : s = c
  · subst hsc
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (isOpen_poleFreeSet a) s hs
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
    let d : ℕ → ℝ := fun m => ((m : ℝ) + 1)⁻¹
    let u : ℕ → ℂ := fun m => s + (d m : ℂ)
    have hu_tendsto : Filter.Tendsto u Filter.atTop (𝓝 s) := by
      have h1 : Filter.Tendsto d Filter.atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h2 : Filter.Tendsto (fun m : ℕ => (d m : ℂ)) Filter.atTop (𝓝 (0 : ℂ)) := by
        simpa only [Function.comp_def, Complex.ofReal_zero] using
          Complex.continuous_ofReal.continuousAt.tendsto.comp h1
      simpa [u] using tendsto_const_nhds.add h2
    have hu_ev : ∀ᶠ m in Filter.atTop, evalGamma a Q₁ (u m) = 0 := by
      rw [Filter.eventually_atTop]
      refine ⟨N, fun m hm => hne_c (u m) (hball ?_) ?_⟩
      · rw [Metric.mem_ball, Complex.dist_eq, add_sub_cancel_left, Complex.norm_real,
          Real.norm_eq_abs]
        have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
        have hle : d m ≤ d N := inv_anti₀ hN_pos (by exact_mod_cast Nat.add_le_add_right hm 1)
        rw [abs_of_pos (inv_pos.mpr hm_pos)]
        rw [one_div] at hN
        exact lt_of_le_of_lt hle hN
      · intro heq
        have hinv : (d m : ℂ) = 0 := add_eq_left.mp heq
        have hinvR : d m = 0 := Complex.ofReal_eq_zero.mp hinv
        have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        exact hm_pos.ne' (inv_eq_zero.mp hinvR)
    have hcont : Filter.Tendsto (fun m => evalGamma a Q₁ (u m)) Filter.atTop
        (𝓝 (evalGamma a Q₁ s)) :=
      (continuousAt_evalGamma a Q₁ hs).tendsto.comp hu_tendsto
    have hzero : Filter.Tendsto (fun m => evalGamma a Q₁ (u m)) Filter.atTop (𝓝 (0 : ℂ)) :=
      tendsto_const_nhds.congr' (hu_ev.mono fun _ h => h.symm)
    exact tendsto_nhds_unique hcont hzero
  · exact hne_c s hs hsc

private lemma false_of_root_outside {n : ℕ} {a : Fin n → ℂ}
    {Q : MvPolynomial (Fin (n + 1)) ℂ} {R : Polynomial ℂ} {β : ℂ}
    (hmin : IsMinimalCounterexample a Q)
    (hmul : gammaShiftOp a Q = (splitXEquiv n).symm (MvPolynomial.C R) * Q)
    (hRβ : R.eval β = 0) (hβ : ∀ k : Fin n, β + a k ≠ 0) : False := by
  obtain ⟨hQ_mem, hQ_ne, _, hmin_deg⟩ := (isMinimalCounterexample_iff a Q).1 hmin
  have hcoeff := eval_coeff_add_one_eq_zero_of_root_outside hmul hRβ hβ
  obtain ⟨Q₁, hfac, hcoeff_mul⟩ := exists_factor_of_eval_coeff_eq_zero hcoeff
  have hQ₁_ne : Q₁ ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hfac
    exact hQ_ne hfac
  have hQ₁_mem : Q₁ ∈ vanishingIdeal a := mem_vanishingIdeal_of_sub_mul hQ_mem hfac
  set p : Polynomial ℂ := Polynomial.X - Polynomial.C (β + 1)
  have hp_ne : p ≠ 0 := (Polynomial.monic_X_sub_C (β + 1)).ne_zero
  have hQ₁_lm : leadingMonomial Q₁ = leadingMonomial Q := by
    refine leadingMonomial_eq_of_coeff_top ?_ ?_
    · intro h0
      have hlc : leadingPolyCoeff Q = 0 := by
        rw [leadingPolyCoeff_def, hcoeff_mul (leadingMonomial Q), h0, mul_zero]
      exact leadingPolyCoeff_ne_zero hQ_ne hlc
    · intro u hu
      have hmul0 : p * (splitXEquiv n Q₁).coeff u = 0 := by
        rw [← hcoeff_mul u]
        exact splitXEquiv_coeff_eq_zero_of_lexLt Q hu
      exact (mul_eq_zero.mp hmul0).resolve_left hp_ne
  have hlc_eq : leadingPolyCoeff Q = p * leadingPolyCoeff Q₁ := by
    rw [leadingPolyCoeff_def, hcoeff_mul (leadingMonomial Q), ← hQ₁_lm, leadingPolyCoeff_def]
  have hdeg_lt : (leadingPolyCoeff Q₁).natDegree < (leadingPolyCoeff Q).natDegree := by
    rw [hlc_eq, Polynomial.natDegree_mul hp_ne (leadingPolyCoeff_ne_zero hQ₁_ne),
      Polynomial.natDegree_X_sub_C]
    omega
  have hle := hmin_deg Q₁ hQ₁_mem hQ₁_ne hQ₁_lm
  omega

/-! ### Case 2: Root `-a_{k₀}` in `{-a_k}` -/

/-- The `ℂ`-algebra homomorphism specializing `X 0 ↦ x` and `X k₀.succ ↦ 0` while preserving
the remaining variables `X k.succ ↦ X k`. -/
noncomputable def evalXZeroSlice {n : ℕ} (k₀ : Fin n) (x : ℂ) :
    MvPolynomial (Fin (n + 1)) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
  MvPolynomial.aeval
    (Fin.cons (MvPolynomial.C x) (fun k : Fin n => if k = k₀ then 0 else MvPolynomial.X k))

/-- Action of `evalXZeroSlice` on `X 0`. -/
@[simp]
lemma evalXZeroSlice_X_zero {n : ℕ} (k₀ : Fin n) (x : ℂ) :
    evalXZeroSlice k₀ x (MvPolynomial.X 0) = MvPolynomial.C x := by
  simp [evalXZeroSlice]

/-- Action of `evalXZeroSlice` on `X k.succ`. -/
@[simp]
lemma evalXZeroSlice_X_succ {n : ℕ} (k₀ : Fin n) (x : ℂ) (k : Fin n) :
    evalXZeroSlice k₀ x (MvPolynomial.X k.succ) =
      if k = k₀ then 0 else MvPolynomial.X k := by
  simp [evalXZeroSlice]

/-- Action of `evalXZeroSlice` on constants `C c`. -/
lemma evalXZeroSlice_C {n : ℕ} (k₀ : Fin n) (x c : ℂ) :
    evalXZeroSlice k₀ x (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [evalXZeroSlice]

/-- The `ℂ`-algebra endomorphism on `ℂ[Y_0, …, Y_{n-1}]` scaling each variable `Y_k` by `c k`. -/
noncomputable def scaleVars {n : ℕ} (c : Fin n → ℂ) :
    MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
  MvPolynomial.aeval (fun k : Fin n => MvPolynomial.C (c k) * MvPolynomial.X k)

/-- Action of `scaleVars` on `X k`. -/
@[simp]
lemma scaleVars_X {n : ℕ} (c : Fin n → ℂ) (k : Fin n) :
    scaleVars c (MvPolynomial.X k) = MvPolynomial.C (c k) * MvPolynomial.X k := by
  simp [scaleVars]

/-- Action of `scaleVars` on constants `C r`. -/
lemma scaleVars_C {n : ℕ} (c : Fin n → ℂ) (r : ℂ) :
    scaleVars c (MvPolynomial.C r) = MvPolynomial.C r := by
  simp [scaleVars]

/-- When all scaling factors `c k` are nonzero, `scaleVars c` is injective. -/
lemma scaleVars_injective {n : ℕ} {c : Fin n → ℂ} (hc : ∀ k : Fin n, c k ≠ 0) :
    Function.Injective (scaleVars c) := by
  have hleft : Function.LeftInverse (scaleVars (fun k => (c k)⁻¹)) (scaleVars c) := by
    intro P
    change (scaleVars (fun k => (c k)⁻¹)).comp (scaleVars c) P = AlgHom.id ℂ _ P
    congr 1
    apply MvPolynomial.algHom_ext
    intro k
    simp only [AlgHom.comp_apply, scaleVars_X, map_mul, scaleVars_C, AlgHom.coe_id, id_eq]
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ (hc k), map_one, one_mul]
  exact hleft.injective

/-- The `ℂ`-algebra endomorphism on `ℂ[X, Y_0, …, Y_{n-1}]` setting `Y_{k₀} = 0` and leaving all
other variables unchanged. -/
noncomputable def zeroSlice {n : ℕ} (k₀ : Fin n) :
    MvPolynomial (Fin (n + 1)) ℂ →ₐ[ℂ] MvPolynomial (Fin (n + 1)) ℂ :=
  MvPolynomial.aeval
    (Fin.cons (MvPolynomial.X 0)
      (fun k : Fin n => if k = k₀ then 0 else MvPolynomial.X k.succ))

/-- Action of `zeroSlice` on `X 0`. -/
@[simp]
lemma zeroSlice_X_zero {n : ℕ} (k₀ : Fin n) :
    zeroSlice k₀ (MvPolynomial.X 0) = MvPolynomial.X 0 := by
  simp [zeroSlice]

/-- Action of `zeroSlice` on `X k.succ`. -/
@[simp]
lemma zeroSlice_X_succ {n : ℕ} (k₀ k : Fin n) :
    zeroSlice k₀ (MvPolynomial.X k.succ) = if k = k₀ then 0 else MvPolynomial.X k.succ := by
  simp [zeroSlice]

/-- Action of `zeroSlice` on constants `C c`. -/
lemma zeroSlice_C {n : ℕ} (k₀ : Fin n) (c : ℂ) :
    zeroSlice k₀ (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [zeroSlice]

private lemma evalXZeroSlice_gammaShiftOp {n : ℕ} (a : Fin n → ℂ) (k₀ : Fin n) (x : ℂ)
    (Q : MvPolynomial (Fin (n + 1)) ℂ) :
    evalXZeroSlice k₀ x (gammaShiftOp a Q) =
      scaleVars (fun k => if k = k₀ then 1 else x + a k) (evalXZeroSlice k₀ (x + 1) Q) := by
  change (evalXZeroSlice k₀ x).comp (gammaShiftOp a) Q =
    (scaleVars (fun k => if k = k₀ then 1 else x + a k)).comp (evalXZeroSlice k₀ (x + 1)) Q
  congr 1
  apply MvPolynomial.algHom_ext
  intro j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp
  · by_cases hk : k = k₀ <;> simp [hk]

private lemma evalXZeroSlice_symm_C {n : ℕ} (k₀ : Fin n) (x : ℂ) (R : Polynomial ℂ) :
    evalXZeroSlice k₀ x ((splitXEquiv n).symm (MvPolynomial.C R)) =
      MvPolynomial.C (R.eval x) := by
  induction R using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | monomial m c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp_rw [map_mul, map_pow]
    rw [splitXEquiv_symm_C_C, evalXZeroSlice_C, splitXEquiv_symm_C_X, evalXZeroSlice_X_zero,
      ← map_pow, ← map_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]

private lemma evalXZeroSlice_neg_add_nat_eq_zero {n : ℕ} {a : Fin n → ℂ}
    (ha : a ∈ nonIntDiffSet n) {Q : MvPolynomial (Fin (n + 1)) ℂ} {R : Polynomial ℂ}
    (hmul : gammaShiftOp a Q = (splitXEquiv n).symm (MvPolynomial.C R) * Q)
    (k₀ : Fin n) (hRk₀ : R.eval (-a k₀) = 0) :
    ∀ m : ℕ, evalXZeroSlice k₀ (-a k₀ + ((m + 1 : ℕ) : ℂ)) Q = 0 := by
  have hstep : ∀ x : ℂ,
      scaleVars (fun k => if k = k₀ then 1 else x + a k) (evalXZeroSlice k₀ (x + 1) Q) =
        MvPolynomial.C (R.eval x) * evalXZeroSlice k₀ x Q := by
    intro x
    rw [← evalXZeroSlice_gammaShiftOp, hmul, map_mul, evalXZeroSlice_symm_C]
  have hinj : ∀ m : ℕ,
      Function.Injective (scaleVars (fun k => if k = k₀ then 1 else (-a k₀ + (m : ℂ)) + a k)) := by
    intro m
    refine scaleVars_injective fun k => ?_
    split_ifs with hk
    · exact one_ne_zero
    · rw [show (-a k₀ + (m : ℂ)) + a k = a k - a k₀ + (m : ℂ) by ring]
      exact sub_add_nat_ne_zero_of_ne ha hk m
  intro m
  induction m with
  | zero =>
    have h0 := hstep (-a k₀)
    rw [hRk₀, map_zero, zero_mul] at h0
    have h0' : scaleVars (fun k => if k = k₀ then 1 else (-a k₀ + ((0 : ℕ) : ℂ)) + a k)
        (evalXZeroSlice k₀ (-a k₀ + ((0 + 1 : ℕ) : ℂ)) Q) =
        scaleVars (fun k => if k = k₀ then 1 else (-a k₀ + ((0 : ℕ) : ℂ)) + a k) 0 := by
      simpa using h0
    exact hinj 0 h0'
  | succ m ih =>
    have hs := hstep (-a k₀ + ((m + 1 : ℕ) : ℂ))
    rw [ih, mul_zero] at hs
    have hs' : scaleVars (fun k => if k = k₀ then 1 else (-a k₀ + ((m + 1 : ℕ) : ℂ)) + a k)
        (evalXZeroSlice k₀ (-a k₀ + (((m + 1) + 1 : ℕ) : ℂ)) Q) =
        scaleVars (fun k => if k = k₀ then 1 else (-a k₀ + ((m + 1 : ℕ) : ℂ)) + a k) 0 := by
      rw [show (-a k₀ + ((m + 1 : ℕ) : ℂ)) + 1 = -a k₀ + (((m + 1) + 1 : ℕ) : ℂ) by
        push_cast; ring] at hs
      simpa using hs
    exact hinj (m + 1) hs'

private lemma evalXZeroSlice_eq_map_zeroSlice {n : ℕ} (k₀ : Fin n) (x : ℂ)
    (Q : MvPolynomial (Fin (n + 1)) ℂ) :
    evalXZeroSlice k₀ x Q =
      MvPolynomial.map (Polynomial.evalRingHom x) (splitXEquiv n (zeroSlice k₀ Q)) := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp
  | add P₁ P₂ h₁ h₂ => simp [h₁, h₂]
  | mul_X P j hP =>
    simp only [map_mul, hP]
    congr 1
    refine Fin.cases ?_ (fun k => ?_) j
    · simp
    · by_cases hk : k = k₀ <;> simp [hk]

private lemma splitXEquiv_zeroSlice_symm_C {n : ℕ} (k₀ : Fin n) (p : Polynomial ℂ) :
    splitXEquiv n (zeroSlice k₀ ((splitXEquiv n).symm (MvPolynomial.C p))) =
      MvPolynomial.C p := by
  induction p using Polynomial.induction_on' with
  | add q₁ q₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | monomial m c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp_rw [map_mul, map_pow]
    rw [splitXEquiv_symm_C_C, zeroSlice_C, splitXEquiv_C, splitXEquiv_symm_C_X,
      zeroSlice_X_zero, splitXEquiv_X_zero, ← map_pow, ← map_mul]

private lemma coeff_splitXEquiv_zeroSlice_symm {n : ℕ} (k₀ : Fin n)
    (S : MvPolynomial (Fin n) (Polynomial ℂ)) (u : Fin n →₀ ℕ) :
    (splitXEquiv n (zeroSlice k₀ ((splitXEquiv n).symm S))).coeff u =
      if u k₀ = 0 then S.coeff u else 0 := by
  induction S using MvPolynomial.induction_on' with
  | monomial v p =>
    have hmon : MvPolynomial.monomial v p =
        MvPolynomial.C p * ∏ k : Fin n, MvPolynomial.X k ^ (v k) := by
      rw [MvPolynomial.monomial_eq]
      congr 1
      exact Finsupp.prod_fintype v (fun k e => MvPolynomial.X k ^ e) (fun _ => pow_zero _)
    have hev : splitXEquiv n (zeroSlice k₀ ((splitXEquiv n).symm (MvPolynomial.monomial v p))) =
        MvPolynomial.C p * ∏ k : Fin n, (if k = k₀ then 0 else MvPolynomial.X k) ^ (v k) := by
      rw [hmon]
      simp_rw [map_mul, map_prod, map_pow]
      rw [splitXEquiv_zeroSlice_symm_C]
      congr 1
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [splitXEquiv_symm_X, zeroSlice_X_succ]
      split_ifs <;> simp
    by_cases hv : v k₀ = 0
    · have hprod : (∏ k : Fin n,
          (if k = k₀ then 0 else (MvPolynomial.X k : MvPolynomial (Fin n) (Polynomial ℂ))) ^
            (v k)) =
          ∏ k : Fin n, (MvPolynomial.X k : MvPolynomial (Fin n) (Polynomial ℂ)) ^ (v k) := by
        refine Finset.prod_congr rfl fun k _ => ?_
        split_ifs with hk
        · subst hk; simp [hv]
        · rfl
      have hprod_eq : (∏ k : Fin n, MvPolynomial.X k ^ (v k)) =
          v.prod (fun k e => (MvPolynomial.X k : MvPolynomial (Fin n) (Polynomial ℂ)) ^ e) :=
        (Finsupp.prod_fintype v
          (fun k e => (MvPolynomial.X k : MvPolynomial (Fin n) (Polynomial ℂ)) ^ e)
          (fun _ => pow_zero _)).symm
      have hev' : splitXEquiv n (zeroSlice k₀ ((splitXEquiv n).symm (MvPolynomial.monomial v p))) =
          MvPolynomial.monomial v p := by
        rw [hev, hprod, hprod_eq, ← MvPolynomial.monomial_eq]
      rw [hev', MvPolynomial.coeff_monomial]
      by_cases hvu : v = u
      · subst hvu; simp [hv]
      · simp [hvu]
    · have hprod : (∏ k : Fin n,
          (if k = k₀ then 0 else (MvPolynomial.X k : MvPolynomial (Fin n) (Polynomial ℂ))) ^
            (v k)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k₀) (by simp [hv])
      rw [hev, hprod, mul_zero, AddMonoidAlgebra.coeff_zero, MvPolynomial.coeff_monomial]
      split_ifs with hu hvu
      · subst hvu; exact absurd hu hv
      · rfl
      · rfl
  | add S₁ S₂ h₁ h₂ =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h₁, h₂]
    split_ifs <;> simp

private lemma coeff_splitXEquiv_zeroSlice {n : ℕ} (k₀ : Fin n)
    (Q : MvPolynomial (Fin (n + 1)) ℂ) (u : Fin n →₀ ℕ) :
    (splitXEquiv n (zeroSlice k₀ Q)).coeff u =
      if u k₀ = 0 then (splitXEquiv n Q).coeff u else 0 := by
  simpa using coeff_splitXEquiv_zeroSlice_symm k₀ (splitXEquiv n Q) u

private lemma X_succ_dvd_sub_zeroSlice {n : ℕ} (k₀ : Fin n)
    (Q : MvPolynomial (Fin (n + 1)) ℂ) :
    MvPolynomial.X k₀.succ ∣ Q - zeroSlice k₀ Q := by
  induction Q using MvPolynomial.induction_on' with
  | monomial u c =>
    have hmon : MvPolynomial.monomial u c =
        MvPolynomial.C c * ∏ j : Fin (n + 1), MvPolynomial.X j ^ (u j) := by
      rw [MvPolynomial.monomial_eq]
      congr 1
      exact Finsupp.prod_fintype u (fun j e => MvPolynomial.X j ^ e) (fun _ => pow_zero _)
    by_cases hu : u k₀.succ = 0
    · have hslice : zeroSlice k₀ (MvPolynomial.monomial u c) = MvPolynomial.monomial u c := by
        rw [hmon, map_mul, zeroSlice_C]
        congr 1
        rw [map_prod]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [map_pow]
        refine Fin.cases (by simp) (fun k => ?_) j
        rw [zeroSlice_X_succ]
        split_ifs with hk
        · subst hk; simp [hu]
        · rfl
      rw [hslice, sub_self]
      exact dvd_zero _
    · have hslice : zeroSlice k₀ (MvPolynomial.monomial u c) = 0 := by
        rw [hmon, map_mul, map_prod]
        simp_rw [map_pow]
        have hzero : (∏ j : Fin (n + 1), zeroSlice k₀ (MvPolynomial.X j) ^ (u j)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ k₀.succ) (by simp [hu])
        rw [hzero, mul_zero]
      have hle : Finsupp.single k₀.succ 1 ≤ u :=
        Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero hu)
      have hX : (MvPolynomial.X k₀.succ : MvPolynomial (Fin (n + 1)) ℂ) =
          MvPolynomial.monomial (Finsupp.single k₀.succ 1) 1 := rfl
      have hdecomp : MvPolynomial.monomial u c =
          MvPolynomial.X k₀.succ * MvPolynomial.monomial (u - Finsupp.single k₀.succ 1) c := by
        rw [hX, MvPolynomial.monomial_mul_monomial, one_mul, add_tsub_cancel_of_le hle]
      rw [hslice, sub_zero, hdecomp]
      exact dvd_mul_right _ _
  | add P₁ P₂ h₁ h₂ =>
    rw [map_add, show (P₁ + P₂) - (zeroSlice k₀ P₁ + zeroSlice k₀ P₂) =
      (P₁ - zeroSlice k₀ P₁) + (P₂ - zeroSlice k₀ P₂) by ring]
    exact dvd_add h₁ h₂

private lemma zeroSlice_eq_zero_of_eval_nat_eq_zero {n : ℕ} (k₀ : Fin n) (b : ℂ)
    {Q : MvPolynomial (Fin (n + 1)) ℂ}
    (hvan : ∀ m : ℕ, evalXZeroSlice k₀ (b + ((m + 1 : ℕ) : ℂ)) Q = 0) :
    zeroSlice k₀ Q = 0 := by
  classical
  have hsplit : splitXEquiv n (zeroSlice k₀ Q) = 0 := by
    refine MvPolynomial.ext _ _ fun u => ?_
    rw [coeff_splitXEquiv_zeroSlice, AddMonoidAlgebra.coeff_zero]
    split_ifs with hu
    · by_contra hp_ne
      set p : Polynomial ℂ := (splitXEquiv n Q).coeff u
      let f : ℕ → ℂ := fun m => b + ((m + 1 : ℕ) : ℂ)
      have hf_inj : Function.Injective f := by
        intro m₁ m₂ h
        have h1 : ((m₁ + 1 : ℕ) : ℂ) = ((m₂ + 1 : ℕ) : ℂ) := add_left_cancel h
        exact Nat.succ_injective (Nat.cast_injective h1)
      have hsub : Set.range f ⊆ {z : ℂ | z ∈ p.roots} := by
        rintro z ⟨m, rfl⟩
        rw [Set.mem_ofPred_eq, Polynomial.mem_roots hp_ne, Polynomial.IsRoot.def]
        have hc := congrArg (fun S : MvPolynomial (Fin n) ℂ => S.coeff u) (hvan m)
        rw [evalXZeroSlice_eq_map_zeroSlice, MvPolynomial.coeff_map,
          coeff_splitXEquiv_zeroSlice, ite_eq_left hu, AddMonoidAlgebra.coeff_zero] at hc
        exact hc
      exact (Set.infinite_range_of_injective hf_inj)
        ((Multiset.finite_toSet p.roots).subset hsub)
    · rfl
  exact (splitXEquiv n).injective (by simpa using hsplit)

private lemma false_of_root_neg_a {n : ℕ} {a : Fin n → ℂ} (ha : a ∈ nonIntDiffSet n)
    {Q : MvPolynomial (Fin (n + 1)) ℂ} {R : Polynomial ℂ}
    (hmin : IsMinimalCounterexample a Q)
    (hmul : gammaShiftOp a Q = (splitXEquiv n).symm (MvPolynomial.C R) * Q)
    (k₀ : Fin n) (hRk₀ : R.eval (-a k₀) = 0) : False := by
  obtain ⟨hQ_mem, hQ_ne, hmin_lm, _⟩ := (isMinimalCounterexample_iff a Q).1 hmin
  have hnat := evalXZeroSlice_neg_add_nat_eq_zero ha hmul k₀ hRk₀
  have hslice : zeroSlice k₀ Q = 0 := zeroSlice_eq_zero_of_eval_nat_eq_zero k₀ (-a k₀) hnat
  have hdvd : MvPolynomial.X k₀.succ ∣ Q := by
    have hsub := X_succ_dvd_sub_zeroSlice k₀ Q
    rwa [hslice, sub_zero] at hsub
  obtain ⟨Q₁, hfac⟩ := hdvd
  have hQ₁_ne : Q₁ ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hfac
    exact hQ_ne hfac
  have hQ₁_mem : Q₁ ∈ vanishingIdeal a := by
    rw [mem_vanishingIdeal_iff] at hQ_mem ⊢
    intro s hs
    have hev : evalGamma a Q s = 0 := hQ_mem s hs
    rw [hfac, evalGamma_mul, evalGamma_X_succ] at hev
    have hgamma_ne : Complex.Gamma (s + a k₀) ≠ 0 :=
      Complex.Gamma_ne_zero ((mem_poleFreeSet_iff a s).1 hs k₀)
    exact (mul_eq_zero.mp hev).resolve_left hgamma_ne
  have hlt : lexLt (leadingMonomial Q₁) (leadingMonomial Q) := by
    rw [hfac, leadingMonomial_X_succ_mul hQ₁_ne k₀]
    exact lexLt_add_single (leadingMonomial Q₁) k₀ Nat.zero_lt_one
  exact not_lexLe_of_lexLt hlt (hmin_lm Q₁ hQ₁_mem hQ₁_ne)

private lemma false_of_isMinimalCounterexample {n : ℕ} {a : Fin n → ℂ}
    (ha : a ∈ nonIntDiffSet n) {Q : MvPolynomial (Fin (n + 1)) ℂ}
    (hmin : IsMinimalCounterexample a Q) : False := by
  obtain ⟨R, hmul, hdeg⟩ := gammaShiftOp_eq_mul_of_minimal hmin
  obtain ⟨hQ_mem, hQ_ne, _, _⟩ := (isMinimalCounterexample_iff a Q).1 hmin
  have hht_pos : 0 < polyHeight Q := pos_polyHeight_of_mem_vanishingIdeal a hQ_mem hQ_ne
  have hR_deg : R.degree ≠ 0 := by
    intro h0
    have hnat : R.natDegree = 0 := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
    omega
  obtain ⟨β, hβ_root⟩ := IsAlgClosed.exists_root R hR_deg
  have hRβ : R.eval β = 0 := Polynomial.IsRoot.def.mp hβ_root
  by_cases hmem : ∃ k₀ : Fin n, β + a k₀ = 0
  · obtain ⟨k₀, hk₀⟩ := hmem
    have hβ_eq : β = -a k₀ := eq_neg_of_add_eq_zero_left hk₀
    exact false_of_root_neg_a ha hmin hmul k₀ (hβ_eq ▸ hRβ)
  · push Not at hmem
    exact false_of_root_outside hmin hmul hRβ hmem

/-! ### Main Theorem: Algebraic Difference Independence of `Γ` -/

/-- Algebraic difference independence of the Euler gamma function: for any tuple `a : Fin n → ℂ`
whose pairwise differences are never integers, any polynomial `P ∈ ℂ[X, Y_0, …, Y_{n-1}]`
vanishing along `(s, Γ(s + a_0), …, Γ(s + a_{n-1}))` on `poleFreeSet a` is identically zero. -/
theorem difference_independence_gamma {n : ℕ} {a : Fin n → ℂ} (ha : a ∈ nonIntDiffSet n)
    (P : MvPolynomial (Fin (n + 1)) ℂ)
    (hvan : ∀ s ∈ poleFreeSet a,
      MvPolynomial.eval (Fin.cons s (fun i => Complex.Gamma (s + a i))) P = 0) :
    P = 0 := by
  by_contra hP
  have hmem : P ∈ vanishingIdeal a :=
    (mem_vanishingIdeal_iff a P).2 fun s hs => (evalGamma_def a P s).symm ▸ hvan s hs
  obtain ⟨Q, hmin⟩ := exists_minimalCounterexample a ⟨P, hmem, hP⟩
  exact false_of_isMinimalCounterexample ha hmin

/-- Open-set form of algebraic difference independence of `Γ`: vanishing of
`s ↦ P(s, Γ(s + a_0), …, Γ(s + a_{n-1}))` on `U ∩ poleFreeSet a` for any nonempty open set
`U ⊆ ℂ` implies `P = 0` whenever `a ∈ nonIntDiffSet n`. -/
theorem difference_independence_gamma_of_isOpen {n : ℕ} {a : Fin n → ℂ}
    (ha : a ∈ nonIntDiffSet n) (P : MvPolynomial (Fin (n + 1)) ℂ) {U : Set ℂ}
    (hU : IsOpen U) (hne : U.Nonempty)
    (hvan : ∀ s ∈ U, s ∈ poleFreeSet a →
      MvPolynomial.eval (Fin.cons s (fun i => Complex.Gamma (s + a i))) P = 0) :
    P = 0 :=
  difference_independence_gamma ha P fun s hs =>
    (evalGamma_def a P s) ▸ eqOn_zero_poleFreeSet_of_isOpen a P hU hne
      (fun t htU htP => (evalGamma_def a P t).symm ▸ hvan t htU htP) s hs

/-- Global form of algebraic difference independence of `Γ`: vanishing of
`s ↦ P(s, Γ(s + a_0), …, Γ(s + a_{n-1}))` for all `s : ℂ` implies `P = 0` whenever
`a ∈ nonIntDiffSet n`. -/
theorem difference_independence_gamma_univ {n : ℕ} {a : Fin n → ℂ}
    (ha : a ∈ nonIntDiffSet n) (P : MvPolynomial (Fin (n + 1)) ℂ)
    (hvan : ∀ s : ℂ,
      MvPolynomial.eval (Fin.cons s (fun i => Complex.Gamma (s + a i))) P = 0) :
    P = 0 :=
  difference_independence_gamma ha P fun s _ => hvan s

end Papers.arxiv_2303_02767
end
