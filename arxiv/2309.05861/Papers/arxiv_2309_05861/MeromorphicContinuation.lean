module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eun Hye Lee, Ramin Takloo-Bighash, "A two
   variable zeta function associated to the space of binary forms of degree $d$",
   arXiv:2309.05861, https://arxiv.org/abs/2309.05861. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Papers.arxiv_2309_05861.BinaryForms
public import Papers.arxiv_2309_05861.FiberContinuation
public import Papers.arxiv_2309_05861.HalfPlaneLBounds
public import Papers.arxiv_2309_05861.ZetaOrthogonality
public import Papers.arxiv_2309_05861.ZetaTwoVar

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Group
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.UniformLimit
import TauCeti.NumberTheory.DirichletCharacter.LFunction.ChangeLevel
import TauCeti.NumberTheory.PrimeFactors.Bounds

/-!
# Meromorphic Continuation of `fiberSeries` and `zetaTwoVar 1 0` on `zetaMeroDomain`

This module formalizes the meromorphic continuation of `fiberSeries`, `oddSqfCoprimeSeries`, and
`zetaTwoVar 1 0` to the open domain `zetaMeroDomain` $\subseteq \mathbb{C} \times \mathbb{C}$
combining the absolute-convergence quadrant $\{\mathrm{Re}(s_1) > 1, \mathrm{Re}(s_2) > 1\}$, the
character-orthogonality $k$-series region $\{\mathrm{Re}(s_1) > 2, \mathrm{Re}(s_2) > 0\}$, and the
Euler-product $n$-series region $\{\mathrm{Re}(s_1) > 0, \mathrm{Re}(s_2) > 2\}$ in Eun Hye Lee and
Ramin Takloo-Bighash, *"A two variable zeta function associated to the space of binary forms of
degree $d$"* (`main.tex`, `arXiv:2309.05861v3`), in Lean under
standard Lean axioms. Continuation of `zetaCoprimeFilter`, `zetaTilde`, `zetaSubset`,
`zetaCoprime`, `zetaTwoVar`, and `zetaBinaryForm` is proved in `BinaryFormContinuation.lean`.

## Main declarations

* `Papers.arxiv_2309_05861.exists_meromorphic_fiberSeries`: meromorphic continuation of
  `fiberSeries A B D t` to `zetaMeroDomain` for `0 < A`, `B ≠ 0`, `IsCoprime A B`, `0 < D`.
* `Papers.arxiv_2309_05861.oddSqfCoprimeSeries`,
  `Papers.arxiv_2309_05861.exists_meromorphic_oddSqfCoprimeSeries`: odd square-free coprime
  series and its continuation to `zetaMeroDomain`.
* `Papers.arxiv_2309_05861.exists_meromorphic_zetaTwoVar_one_zero`: meromorphic continuation of
  `zetaTwoVar 1 0` to `zetaMeroDomain`.
-/

public section

namespace Papers.arxiv_2309_05861

open Complex Filter Finset Metric Set
open scoped Topology

/-! ### 1. Character-Weighted `k`-Series on `U₁` and `exists_meromorphic_fiberSeries` -/

private lemma dist_fst_le_of_mem_ball {p p₀ : ℂ × ℂ} {r : ℝ} (hp : p ∈ Metric.ball p₀ r) :
    dist p.1 p₀.1 ≤ r := by
  have hd : dist p p₀ < r := Metric.mem_ball.mp hp
  rw [Prod.dist_eq] at hd
  exact (le_max_left _ _).trans hd.le

private lemma dist_snd_le_of_mem_ball {p p₀ : ℂ × ℂ} {r : ℝ} (hp : p ∈ Metric.ball p₀ r) :
    dist p.2 p₀.2 ≤ r := by
  have hd : dist p p₀ < r := Metric.mem_ball.mp hp
  rw [Prod.dist_eq] at hd
  exact (le_max_right _ _).trans hd.le

private lemma odd_of_coprime_two_mul {n k : ℕ} (h : Nat.Coprime n (2 * k)) : Odd n :=
  Nat.odd_iff.mpr (Nat.two_dvd_ne_zero.mp (Nat.prime_two.coprime_iff_not_dvd.mp
    (h.coprime_dvd_right (dvd_mul_right 2 k)).symm))

private lemma ne_one_of_one_lt_re {s : ℂ} (hs : 1 < s.re) : s ≠ 1 := by
  intro rfl
  norm_num at hs

private lemma twistChar_sq_eq_changeLevel {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M)
    (k : { k : ℕ // Odd k }) :
    (twistChar χ k.1 k.2) ^ 2 = (χ ^ 2).changeLevel (dvd_mul_right M k.1) := by
  have _ : NeZero k.1 := ⟨k.2.pos.ne'⟩
  have _ : NeZero (M * k.1) := ⟨mul_ne_zero (NeZero.ne M) k.2.pos.ne'⟩
  ext x
  let v : ℕ := (x : ZMod (M * k.1)).val
  have hx : IsUnit (v : ZMod (M * k.1)) := by
    dsimp only [v]
    rw [ZMod.natCast_zmod_val]
    exact x.isUnit
  have hcop_Mk : Nat.Coprime v (M * k.1) := (ZMod.isUnit_iff_coprime v (M * k.1)).mp hx
  have hcop_k : Nat.Coprime v k.1 := hcop_Mk.coprime_dvd_right (dvd_mul_left k.1 M)
  have hcop_int : IsCoprime (v : ℤ) ((M * k.1 : ℕ) : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
    exact hcop_Mk
  have hjac_ne : jacobiSym (v : ℤ) k.1 ≠ 0 := by
    rw [ne_eq, jacobiSym.eq_zero_iff_not_coprime, Int.gcd_natCast_natCast,
      Nat.coprime_iff_gcd_eq_one.mp hcop_k]
    simp
  have hjac_sq : (jacobiSym (v : ℤ) k.1 : ℂ) ^ 2 = 1 := by
    rcases jacobiSym.trichotomy (v : ℤ) k.1 with h0 | h1 | hm1
    · exact absurd h0 hjac_ne
    · simp [h1]
    · simp [hm1]
  rw [← ZMod.natCast_zmod_val (x : ZMod (M * k.1))]
  change ((twistChar χ k.1 k.2 ^ 2) (v : ZMod (M * k.1))) =
    ((χ ^ 2).changeLevel (dvd_mul_right M k.1) (v : ZMod (M * k.1)))
  rw [MulChar.pow_apply' _ (by decide : 2 ≠ 0), twistChar_natCast]
  conv_rhs =>
    rw [← Int.cast_natCast v,
      DirichletCharacter.changeLevel_eq_cast_of_dvd' (χ ^ 2) (dvd_mul_right M k.1) hcop_int,
      Int.cast_natCast, MulChar.pow_apply' _ (by decide : 2 ≠ 0)]
  rw [mul_pow, hjac_sq, mul_one]

private lemma prod_primeFactors_mul_char_eq {M : ℕ} [NeZero M] (η : DirichletCharacter ℂ M)
    {k : ℕ} (hk : 0 < k) (z : ℂ) :
    (∏ q ∈ (M * k).primeFactors, (1 - η q * (q : ℂ) ^ z)) =
      ∏ q ∈ k.primeFactors, (1 - η q * (q : ℂ) ^ z) := by
  have hMk : (M * k).primeFactors = M.primeFactors ∪ k.primeFactors :=
    Nat.primeFactors_mul (NeZero.ne M) hk.ne'
  rw [hMk]
  symm
  refine Finset.prod_subset Finset.subset_union_right fun q hqM hqk ↦ ?_
  have hqM' : q ∈ M.primeFactors := (Finset.mem_union.mp hqM).resolve_right hqk
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hqM'
  have hq_dvd : q ∣ M := Nat.dvd_of_mem_primeFactors hqM'
  have hnu : ¬ IsUnit (q : ZMod M) := by
    rw [ZMod.isUnit_iff_coprime]
    intro hcop
    exact hq_prime.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hq_dvd)
  rw [η.map_nonunit hnu, zero_mul, sub_zero]

private lemma isUnit_jacobiSym_norm_le_one (a : ℤ) (k : ℕ) :
    ‖(jacobiSym a k : ℂ)‖ ≤ 1 := by
  rcases jacobiSym.trichotomy a k with h | h | h <;> simp [h]

private noncomputable def charKSeriesU1 (M : ℕ) [NeZero M] (t : ℕ) (B : ℤ)
    (χ : DirichletCharacter ℂ M) (s₁ s₂ : ℂ) : ℂ :=
  ∑' k : { k : ℕ // Odd k },
    ((jacobiSym (-(t : ℤ) * B) k.1 : ℂ) / (k.1 : ℂ) ^ s₁) *
      (@regL (M * k.1) ⟨mul_ne_zero (NeZero.ne M) k.2.pos.ne'⟩ (twistChar χ k.1 k.2) s₂ /
        ∏ q ∈ k.1.primeFactors, (1 - (χ ^ 2) q * (q : ℂ) ^ (-(2 * s₂))))

private lemma norm_charKSeriesU1_term_le (M : ℕ) [NeZero M] (t : ℕ) (B : ℤ)
    (χ : DirichletCharacter ℂ M) {C_L A_ω ε : ℝ} (hC_L : 0 ≤ C_L) (hε : 0 < ε)
    (k : { k : ℕ // Odd k }) {p : ℂ × ℂ} (hp₁ : 2 + 3 * ε ≤ p.1.re)
    (hreg : ‖@regL (M * k.1) ⟨mul_ne_zero (NeZero.ne M) k.2.pos.ne'⟩
        (twistChar χ k.1 k.2) p.2‖ ≤
      C_L * ((M * k.1 : ℕ) : ℝ) * (1 + Real.log (M * k.1 : ℕ)))
    (heuler : ‖(∏ q ∈ k.1.primeFactors, (1 - (χ ^ 2) q * (q : ℂ) ^ (-(2 * p.2))))⁻¹‖ ≤
      A_ω * (k.1 : ℝ) ^ ε) :
    ‖((jacobiSym (-(t : ℤ) * B) k.1 : ℂ) / (k.1 : ℂ) ^ p.1) *
        (@regL (M * k.1) ⟨mul_ne_zero (NeZero.ne M) k.2.pos.ne'⟩ (twistChar χ k.1 k.2) p.2 /
          ∏ q ∈ k.1.primeFactors, (1 - (χ ^ 2) q * (q : ℂ) ^ (-(2 * p.2))))‖ ≤
      (C_L * (1 + ε⁻¹) * (M : ℝ) ^ (1 + ε) * A_ω) * (k.1 : ℝ) ^ (-1 - ε) := by
  have hk_pos : (0 : ℝ) < (k.1 : ℝ) := by exact_mod_cast k.2.pos
  have hk_one : (1 : ℝ) ≤ (k.1 : ℝ) := by exact_mod_cast k.2.pos
  have hM_pos : 0 < M := NeZero.pos M
  have hlog := nat_mul_one_add_log_le_rpow hM_pos k.2.pos hε
  have hreg2 : ‖@regL (M * k.1) ⟨mul_ne_zero (NeZero.ne M) k.2.pos.ne'⟩
      (twistChar χ k.1 k.2) p.2‖ ≤
      C_L * ((1 + ε⁻¹) * (M : ℝ) ^ (1 + ε)) * (k.1 : ℝ) ^ (1 + ε) := by
    calc ‖@regL (M * k.1) ⟨mul_ne_zero (NeZero.ne M) k.2.pos.ne'⟩
          (twistChar χ k.1 k.2) p.2‖
        ≤ C_L * (((M * k.1 : ℕ) : ℝ) * (1 + Real.log (M * k.1 : ℕ))) := by
          linarith [hreg]
      _ ≤ C_L * ((1 + ε⁻¹) * (M : ℝ) ^ (1 + ε) * (k.1 : ℝ) ^ (1 + ε)) :=
          mul_le_mul_of_nonneg_left hlog hC_L
      _ = C_L * ((1 + ε⁻¹) * (M : ℝ) ^ (1 + ε)) * (k.1 : ℝ) ^ (1 + ε) := by ring
  have hjac_k : ‖(jacobiSym (-(t : ℤ) * B) k.1 : ℂ) / (k.1 : ℂ) ^ p.1‖ ≤
      (k.1 : ℝ) ^ (-(2 + 3 * ε)) := by
    rw [norm_div, Complex.norm_natCast_cpow_of_pos k.2.pos, div_eq_mul_inv,
      ← Real.rpow_neg hk_pos.le]
    have hpow : (k.1 : ℝ) ^ (-p.1.re) ≤ (k.1 : ℝ) ^ (-(2 + 3 * ε)) :=
      Real.rpow_le_rpow_of_exponent_le hk_one (by linarith)
    calc ‖(jacobiSym (-(t : ℤ) * B) k.1 : ℂ)‖ * (k.1 : ℝ) ^ (-p.1.re)
        ≤ 1 * (k.1 : ℝ) ^ (-p.1.re) :=
          mul_le_mul_of_nonneg_right (isUnit_jacobiSym_norm_le_one _ _)
            (Real.rpow_nonneg hk_pos.le _)
      _ = (k.1 : ℝ) ^ (-p.1.re) := one_mul _
      _ ≤ (k.1 : ℝ) ^ (-(2 + 3 * ε)) := hpow
  have hquot : ‖@regL (M * k.1) ⟨mul_ne_zero (NeZero.ne M) k.2.pos.ne'⟩
        (twistChar χ k.1 k.2) p.2 /
        ∏ q ∈ k.1.primeFactors, (1 - (χ ^ 2) q * (q : ℂ) ^ (-(2 * p.2)))‖ ≤
      (C_L * ((1 + ε⁻¹) * (M : ℝ) ^ (1 + ε)) * (k.1 : ℝ) ^ (1 + ε)) *
        (A_ω * (k.1 : ℝ) ^ ε) := by
    rw [norm_div, div_eq_mul_inv, ← norm_inv]
    exact mul_le_mul hreg2 heuler (norm_nonneg _) (by positivity)
  rw [norm_mul]
  calc ‖(jacobiSym (-(t : ℤ) * B) k.1 : ℂ) / (k.1 : ℂ) ^ p.1‖ *
        ‖@regL (M * k.1) ⟨mul_ne_zero (NeZero.ne M) k.2.pos.ne'⟩ (twistChar χ k.1 k.2) p.2 /
          ∏ q ∈ k.1.primeFactors, (1 - (χ ^ 2) q * (q : ℂ) ^ (-(2 * p.2)))‖
      ≤ (k.1 : ℝ) ^ (-(2 + 3 * ε)) *
          ((C_L * ((1 + ε⁻¹) * (M : ℝ) ^ (1 + ε)) * (k.1 : ℝ) ^ (1 + ε)) *
            (A_ω * (k.1 : ℝ) ^ ε)) :=
        mul_le_mul hjac_k hquot (norm_nonneg _) (Real.rpow_nonneg hk_pos.le _)
    _ = (C_L * (1 + ε⁻¹) * (M : ℝ) ^ (1 + ε) * A_ω) *
          ((k.1 : ℝ) ^ (-(2 + 3 * ε)) * ((k.1 : ℝ) ^ (1 + ε) * (k.1 : ℝ) ^ ε)) := by ring
    _ = (C_L * (1 + ε⁻¹) * (M : ℝ) ^ (1 + ε) * A_ω) * (k.1 : ℝ) ^ (-1 - ε) := by
        rw [← Real.rpow_add hk_pos, ← Real.rpow_add hk_pos]
        ring_nf

private lemma differentiableOn_finset_prod {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (s : Finset ι) (f : ι → E → ℂ) {U : Set E} (hf : ∀ i ∈ s, DifferentiableOn ℂ (f i) U) :
    DifferentiableOn ℂ (fun x ↦ ∏ i ∈ s, f i x) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    have hmul := (hf a (Finset.mem_insert_self a s)).fun_mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    exact hmul.congr fun x _ ↦ Finset.prod_insert has

private lemma differentiable_finset_prod {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (s : Finset ι) (f : ι → E → ℂ) (hf : ∀ i ∈ s, Differentiable ℂ (f i)) :
    Differentiable ℂ (fun x ↦ ∏ i ∈ s, f i x) := by
  rw [← differentiableOn_univ]
  exact differentiableOn_finset_prod s f fun i hi ↦ (hf i hi).differentiableOn

private lemma differentiableOn_charKSeriesU1_term (M : ℕ) [NeZero M] (t : ℕ) (B : ℤ)
    (χ : DirichletCharacter ℂ M) (k : { k : ℕ // Odd k }) {U : Set (ℂ × ℂ)}
    (hU : ∀ p ∈ U, 0 < p.2.re) :
    DifferentiableOn ℂ (fun p : ℂ × ℂ ↦
      ((jacobiSym (-(t : ℤ) * B) k.1 : ℂ) / (k.1 : ℂ) ^ p.1) *
        (@regL (M * k.1) ⟨mul_ne_zero (NeZero.ne M) k.2.pos.ne'⟩ (twistChar χ k.1 k.2) p.2 /
          ∏ q ∈ k.1.primeFactors, (1 - (χ ^ 2) q * (q : ℂ) ^ (-(2 * p.2))))) U := by
  let _ : NeZero (M * k.1) := ⟨mul_ne_zero (NeZero.ne M) k.2.pos.ne'⟩
  have hk_ne : (k.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.2.pos.ne'
  have h1 : DifferentiableOn ℂ (fun p : ℂ × ℂ ↦
      (jacobiSym (-(t : ℤ) * B) k.1 : ℂ) * ((k.1 : ℂ) ^ p.1)⁻¹) U :=
    ((differentiable_const _).fun_mul ((differentiable_fst.const_cpow (Or.inl hk_ne)).inv
      fun _ ↦ Complex.cpow_ne_zero_iff.mpr (Or.inl hk_ne))).differentiableOn
  have h2 : DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ regL (twistChar χ k.1 k.2) p.2) U :=
    ((differentiable_regL _).comp differentiable_snd).differentiableOn
  have hprod_diff : DifferentiableOn ℂ (fun p : ℂ × ℂ ↦
      ∏ q ∈ k.1.primeFactors, (1 - (χ ^ 2) q * (q : ℂ) ^ (-(2 * p.2)))) U := by
    refine differentiableOn_finset_prod _ _ fun q hq ↦ ?_
    have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hq).ne_zero
    exact ((differentiable_const 1).sub ((differentiable_const _).fun_mul
      (((differentiable_const 2).fun_mul differentiable_snd).neg.const_cpow
        (Or.inl hq_ne)))).differentiableOn
  have hprod_ne : ∀ p ∈ U,
      (∏ q ∈ k.1.primeFactors, (1 - (χ ^ 2) q * (q : ℂ) ^ (-(2 * p.2)))) ≠ 0 := by
    intro p hp
    have h2re : 0 < (2 * p.2).re := by simp [hU p hp]
    exact DirichletCharacter.prod_one_sub_mul_prime_cpow_ne_zero (χ ^ 2) h2re
  have hprod_inv : DifferentiableOn ℂ (fun p : ℂ × ℂ ↦
      (∏ q ∈ k.1.primeFactors, (1 - (χ ^ 2) q * (q : ℂ) ^ (-(2 * p.2))))⁻¹) U :=
    fun p hp ↦ (hprod_diff p hp).inv (hprod_ne p hp)
  have h3 := h2.fun_mul hprod_inv
  simpa only [div_eq_mul_inv] using h1.fun_mul h3

private lemma analyticOnNhd_charKSeriesU1 (M : ℕ) [NeZero M] (t : ℕ) (B : ℤ)
    (χ : DirichletCharacter ℂ M) :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦ charKSeriesU1 M t B χ p.1 p.2)
      { p : ℂ × ℂ | 2 < p.1.re ∧ 0 < p.2.re } := by
  intro p₀ hp₀
  let ε : ℝ := (p₀.1.re - 2) / 4
  have hε : 0 < ε := by dsimp [ε]; linarith [hp₀.1]
  let δ₂ : ℝ := p₀.2.re / 2
  have hδ₂ : 0 < δ₂ := by dsimp [δ₂]; linarith [hp₀.2]
  let r : ℝ := min ε δ₂
  have hr : 0 < r := lt_min hε hδ₂
  let K₂ : Set ℂ := Metric.closedBall p₀.2 r
  have hK₂_pos : K₂ ⊆ { s : ℂ | 0 < s.re } := fun s hs ↦ by
    have hd : ‖s - p₀.2‖ ≤ r := by rwa [← dist_eq_norm]
    have hre := (abs_le.mp (Complex.abs_re_le_norm (s - p₀.2))).1
    have hr2 : r ≤ δ₂ := min_le_right _ _
    simp only [Complex.sub_re] at hre
    change 0 < s.re
    dsimp [δ₂] at hr2 hδ₂
    linarith
  obtain ⟨C_L, hC_L, hreg_le⟩ :=
    exists_bound_regL_on_isCompact (isCompact_closedBall p₀.2 r) hK₂_pos
  obtain ⟨A_ω, _, heuler_le⟩ :=
    DirichletCharacter.exists_norm_prod_one_sub_mul_prime_cpow_le_rpow hδ₂ hε
  let K_tot : ℝ := C_L * (1 + ε⁻¹) * (M : ℝ) ^ (1 + ε) * A_ω
  let term : { k : ℕ // Odd k } → ℂ × ℂ → ℂ := fun k p ↦
    ((jacobiSym (-(t : ℤ) * B) k.1 : ℂ) / (k.1 : ℂ) ^ p.1) *
      (@regL (M * k.1) ⟨mul_ne_zero (NeZero.ne M) k.2.pos.ne'⟩ (twistChar χ k.1 k.2) p.2 /
        ∏ q ∈ k.1.primeFactors, (1 - (χ ^ 2) q * (q : ℂ) ^ (-(2 * p.2))))
  let u : { k : ℕ // Odd k } → ℝ := fun k ↦ K_tot * (k.1 : ℝ) ^ (-1 - ε)
  have hu : Summable u :=
    ((Real.summable_nat_rpow.mpr (by linarith : -1 - ε < -1)).comp_injective
      Subtype.val_injective).mul_left K_tot
  have hbound : ∀ (k : { k : ℕ // Odd k }) (p : ℂ × ℂ),
      p ∈ Metric.ball p₀ r → ‖term k p‖ ≤ u k := fun k p hp ↦ by
    have hp1_re : 2 + 3 * ε ≤ p.1.re := by
      have hd1 : ‖p.1 - p₀.1‖ ≤ ε := by
        rw [← dist_eq_norm]
        exact (dist_fst_le_of_mem_ball hp).trans (min_le_left _ _)
      have hre1 := (abs_le.mp (Complex.abs_re_le_norm (p.1 - p₀.1))).1
      simp only [Complex.sub_re] at hre1
      dsimp [ε] at hd1 ⊢
      linarith
    have hp2_K : p.2 ∈ K₂ := Metric.mem_closedBall.mpr (dist_snd_le_of_mem_ball hp)
    have hp2_re : δ₂ ≤ p.2.re := by
      have hd2 : ‖p.2 - p₀.2‖ ≤ δ₂ := by
        rw [← dist_eq_norm]
        exact (dist_snd_le_of_mem_ball hp).trans (min_le_right _ _)
      have hre2 := (abs_le.mp (Complex.abs_re_le_norm (p.2 - p₀.2))).1
      simp only [Complex.sub_re] at hre2
      dsimp [δ₂] at hd2 ⊢
      linarith
    have h2p2_re : δ₂ ≤ (2 * p.2).re := by simp only [Complex.mul_re, Complex.re_ofNat,
      Complex.im_ofNat, zero_mul, sub_zero]; linarith
    let _ : NeZero (M * k.1) := ⟨mul_ne_zero (NeZero.ne M) k.2.pos.ne'⟩
    have hreg := hreg_le (M * k.1) (twistChar χ k.1 k.2) p.2 hp2_K
    have heul := (heuler_le M k.1 k.2.pos.ne' (χ ^ 2) (2 * p.2) h2p2_re).2
    exact norm_charKSeriesU1_term_le M t B χ hC_L hε k hp1_re hreg heul
  have hball_pos : ∀ p ∈ Metric.ball p₀ r, 0 < p.2.re := fun p hp ↦
    hK₂_pos (Metric.mem_closedBall.mpr (dist_snd_le_of_mem_ball hp))
  have hdiff_term : ∀ k : { k : ℕ // Odd k },
      DifferentiableOn ℂ (term k) (Metric.ball p₀ r) := fun k ↦
    differentiableOn_charKSeriesU1_term M t B χ k hball_pos
  have hunif : TendstoUniformlyOn
      (fun (s : Finset { k : ℕ // Odd k }) (p : ℂ × ℂ) ↦ ∑ k ∈ s, term k p)
      (fun p : ℂ × ℂ ↦ ∑' k : { k : ℕ // Odd k }, term k p) atTop (Metric.ball p₀ r) :=
    tendstoUniformlyOn_tsum hu hbound
  have hdiff_fin : ∀ s : Finset { k : ℕ // Odd k },
      DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ ∑ k ∈ s, term k p) (Metric.ball p₀ r) := fun s ↦
    DifferentiableOn.fun_sum fun k _ ↦ hdiff_term k
  exact (DifferentiableOn.analyticOnNhd_of_finiteDimensional
    (hunif.differentiableOn (Eventually.of_forall hdiff_fin) Metric.isOpen_ball)
    Metric.isOpen_ball) p₀ (Metric.mem_ball_self hr)

private noncomputable def charDenomU1 (M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M)
    (s₂ : ℂ) : ℂ :=
  by classical exact
    (s₂ - 1) *
      (if χ ^ 2 = 1 then
        (∏ q ∈ M.primeFactors, (1 - (q : ℂ) ^ (-(2 * s₂)))) *
          regL (1 : DirichletCharacter ℂ 1) (2 * s₂)
      else (χ ^ 2).LFunction (2 * s₂))

private noncomputable def charNumFacU1 {M : ℕ} (χ : DirichletCharacter ℂ M) (s₂ : ℂ) : ℂ :=
  by classical exact if χ ^ 2 = 1 then 2 * s₂ - 1 else 1

private noncomputable def charDoubleQuotU1 (M : ℕ) [NeZero M] (t : ℕ) (B : ℤ)
    (W : DirichletCharacter ℂ M → ℂ → ℂ) (p : ℂ × ℂ) : ℂ :=
  ∑ χ : DirichletCharacter ℂ M,
    ((riemannZeta p.1 / riemannZeta (2 * p.1)) * W χ p.1 *
        charNumFacU1 χ p.2 * charKSeriesU1 M t B χ p.1 p.2) /
      charDenomU1 M χ p.2

private lemma analyticOnNhd_zeta_div_zeta_two :
    AnalyticOnNhd ℂ (fun s₁ : ℂ ↦ riemannZeta s₁ / riemannZeta (2 * s₁))
      { s₁ : ℂ | 1 < s₁.re } := by
  have hopen : IsOpen { s₁ : ℂ | 1 < s₁.re } := isOpen_lt continuous_const Complex.continuous_re
  refine DifferentiableOn.analyticOnNhd (fun s₁ hs₁ ↦ ?_) hopen
  have hs₁' : (s₁ : ℂ) ≠ 1 := ne_one_of_one_lt_re hs₁
  have h2s₁_re : 1 < (2 * s₁).re := by simp; change 1 < s₁.re at hs₁; linarith
  have h2s₁' : 2 * s₁ ≠ 1 := ne_one_of_one_lt_re h2s₁_re
  have hd1 : DifferentiableAt ℂ riemannZeta s₁ := differentiableAt_riemannZeta hs₁'
  have hd2 : DifferentiableAt ℂ (fun z : ℂ ↦ riemannZeta (2 * z)) s₁ :=
    (differentiableAt_riemannZeta h2s₁').comp s₁
      ((differentiableAt_const 2).mul differentiableAt_id)
  exact (hd1.div hd2 (riemannZeta_ne_zero_of_one_lt_re h2s₁_re)).differentiableWithinAt

private lemma differentiable_charDenomU1 (M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M) :
    Differentiable ℂ (charDenomU1 M χ) := by
  classical
  have hfun : charDenomU1 M χ = fun s₂ ↦
      (s₂ - 1) *
        (if χ ^ 2 = 1 then
          (∏ q ∈ M.primeFactors, (1 - (q : ℂ) ^ (-(2 * s₂)))) *
            regL (1 : DirichletCharacter ℂ 1) (2 * s₂)
        else (χ ^ 2).LFunction (2 * s₂)) := rfl
  rw [hfun]
  refine (differentiable_id.sub (differentiable_const 1)).mul ?_
  split_ifs with h
  · have hprod : Differentiable ℂ (fun s₂ : ℂ ↦
        ∏ q ∈ M.primeFactors, (1 - (q : ℂ) ^ (-(2 * s₂)))) := by
      refine differentiable_finset_prod _ _ fun q hq ↦ ?_
      have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hq).ne_zero
      exact (differentiable_const 1).sub
        (((differentiable_const 2).mul differentiable_id).neg.const_cpow (Or.inl hq_ne))
    have hreg : Differentiable ℂ (fun s₂ : ℂ ↦ regL (1 : DirichletCharacter ℂ 1) (2 * s₂)) :=
      (differentiable_regL _).comp ((differentiable_const 2).mul differentiable_id)
    exact hprod.mul hreg
  · exact (DirichletCharacter.differentiable_LFunction h).comp
      ((differentiable_const 2).mul differentiable_id)

private lemma charDenomU1_two_ne_zero (M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M) :
    charDenomU1 M χ (2 : ℂ) ≠ 0 := by
  classical
  rw [charDenomU1]
  refine mul_ne_zero (by norm_num) ?_
  split_ifs with h
  · refine mul_ne_zero ?_ (regL_ne_zero_of_one_lt_re _ (by norm_num))
    have hprod := DirichletCharacter.prod_one_sub_mul_prime_cpow_ne_zero
      (1 : DirichletCharacter ℂ 1) (N := M) (s := 2 * (2 : ℂ)) (by norm_num)
    simpa only [MulChar.one_apply, isUnit_of_subsingleton, one_mul, forall_true_left] using hprod
  · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re (χ ^ 2) (Or.inl h) (by norm_num)

private lemma isMeromorphicOn_charDoubleQuotU1 (M : ℕ) [NeZero M] (t : ℕ) (B : ℤ)
    (W : DirichletCharacter ℂ M → ℂ → ℂ)
    (hW : ∀ χ, AnalyticOnNhd ℂ (W χ) { s₁ : ℂ | 0 < s₁.re }) :
    IsMeromorphicOn (charDoubleQuotU1 M t B W) { p : ℂ × ℂ | 2 < p.1.re ∧ 0 < p.2.re } := by
  classical
  let U₁ : Set (ℂ × ℂ) := { p : ℂ × ℂ | 2 < p.1.re ∧ 0 < p.2.re }
  have hU₁_open : IsOpen U₁ := isOpen_re_gt_quadrant 2 0
  have hU₁_conn : IsConnected U₁ := isConnected_re_gt_quadrant 2 0
  refine isMeromorphicOn_finset_sum Finset.univ hU₁_open fun χ _ ↦ ?_
  have hζ : AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦ riemannZeta p.1 / riemannZeta (2 * p.1)) U₁ :=
    analyticOnNhd_zeta_div_zeta_two.comp (fun _ _ ↦ analyticAt_fst) fun _ hp ↦ by
      change 1 < _
      linarith [hp.1]
  have hW' : AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦ W χ p.1) U₁ :=
    (hW χ).comp (fun _ _ ↦ analyticAt_fst) fun _ hp ↦ by
      change 0 < _
      linarith [hp.1]
  have hfac : AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦ charNumFacU1 χ p.2) U₁ := by
    have hfun : (fun p : ℂ × ℂ ↦ charNumFacU1 χ p.2) =
        fun p : ℂ × ℂ ↦ if χ ^ 2 = 1 then 2 * p.2 - 1 else 1 := rfl
    rw [hfun]
    split_ifs
    · have hd : Differentiable ℂ (fun p : ℂ × ℂ ↦ (2 : ℂ) * p.2 - 1) :=
        ((differentiable_const (2 : ℂ)).fun_mul differentiable_snd).sub
          (differentiable_const (1 : ℂ))
      exact hd.differentiableOn.analyticOnNhd_of_finiteDimensional hU₁_open
    · exact analyticOnNhd_const
  have hg : AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦
      (riemannZeta p.1 / riemannZeta (2 * p.1)) * W χ p.1 *
        charNumFacU1 χ p.2 * charKSeriesU1 M t B χ p.1 p.2) U₁ :=
    ((hζ.mul hW').mul hfac).mul (analyticOnNhd_charKSeriesU1 M t B χ)
  have hh_diff : Differentiable ℂ (fun p : ℂ × ℂ ↦ charDenomU1 M χ p.2) :=
    (differentiable_charDenomU1 M χ).comp differentiable_snd
  have hh : AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦ charDenomU1 M χ p.2) U₁ :=
    hh_diff.differentiableOn.analyticOnNhd_of_finiteDimensional hU₁_open
  have hw : ((3 : ℂ), (2 : ℂ)) ∈ U₁ := by simp [U₁]; norm_num
  exact isMeromorphicOn_of_quotient hU₁_open hU₁_conn hg hh
    ⟨(3, 2), hw, charDenomU1_two_ne_zero M χ⟩

private lemma trivChar_LFunction_eq {M : ℕ} [NeZero M] {s : ℂ} (hs : s ≠ 1) :
    (1 : DirichletCharacter ℂ M).LFunction s =
      riemannZeta s * ∏ q ∈ M.primeFactors, (1 - (q : ℂ) ^ (-s)) := by
  have h := DirichletCharacter.LFunction_changeLevel (Nat.one_dvd M)
    (1 : DirichletCharacter ℂ 1) (Or.inr hs)
  rw [DirichletCharacter.changeLevel_one, DirichletCharacter.LFunction_modOne_eq] at h
  simpa using h

private lemma twistChar_LFunction_ratio_eq {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M)
    (k : { k : ℕ // Odd k }) {s₂ : ℂ} (hs₂ : 1 < s₂.re) :
    @DirichletCharacter.LFunction (M * k.1) ⟨mul_ne_zero (NeZero.ne M) k.2.pos.ne'⟩
        (twistChar χ k.1 k.2) s₂ /
      @DirichletCharacter.LFunction (M * k.1) ⟨mul_ne_zero (NeZero.ne M) k.2.pos.ne'⟩
        ((twistChar χ k.1 k.2) ^ 2) (2 * s₂) =
      (charNumFacU1 χ s₂ / charDenomU1 M χ s₂) *
        (@regL (M * k.1) ⟨mul_ne_zero (NeZero.ne M) k.2.pos.ne'⟩ (twistChar χ k.1 k.2) s₂ /
          ∏ q ∈ k.1.primeFactors, (1 - (χ ^ 2) q * (q : ℂ) ^ (-(2 * s₂)))) := by
  classical
  let _ : NeZero k.1 := ⟨k.2.pos.ne'⟩
  let _ : NeZero (M * k.1) := ⟨mul_ne_zero (NeZero.ne M) k.2.pos.ne'⟩
  have hs₂_ne : s₂ ≠ 1 := ne_one_of_one_lt_re hs₂
  have h2s₂_re : 1 < (2 * s₂).re := by simp; linarith
  have h2s₂_ne : 2 * s₂ ≠ 1 := ne_one_of_one_lt_re h2s₂_re
  have hsub1_ne : s₂ - 1 ≠ 0 := sub_ne_zero.mpr hs₂_ne
  have hsub2_ne : 2 * s₂ - 1 ≠ 0 := sub_ne_zero.mpr h2s₂_ne
  have heul_ne : (∏ q ∈ k.1.primeFactors, (1 - (χ ^ 2) q * (q : ℂ) ^ (-(2 * s₂)))) ≠ 0 :=
    DirichletCharacter.prod_one_sub_mul_prime_cpow_ne_zero (χ ^ 2) (by linarith)
  have hLnum : (twistChar χ k.1 k.2).LFunction s₂ = regL (twistChar χ k.1 k.2) s₂ / (s₂ - 1) := by
    rw [regL_eq_sub_one_mul_of_ne_one _ hs₂_ne, mul_div_cancel_left₀ _ hsub1_ne]
  have hLden : ((twistChar χ k.1 k.2) ^ 2).LFunction (2 * s₂) =
      (χ ^ 2).LFunction (2 * s₂) *
        ∏ q ∈ k.1.primeFactors, (1 - (χ ^ 2) q * (q : ℂ) ^ (-(2 * s₂))) := by
    rw [twistChar_sq_eq_changeLevel,
      DirichletCharacter.LFunction_changeLevel (dvd_mul_right M k.1) (χ ^ 2) (Or.inr h2s₂_ne),
      prod_primeFactors_mul_char_eq (χ ^ 2) k.2.pos (-(2 * s₂))]
  rw [hLnum, hLden, charNumFacU1, charDenomU1]
  by_cases h1 : χ ^ 2 = 1
  · have heul_one : (∏ q ∈ k.1.primeFactors,
        (1 - (1 : DirichletCharacter ℂ M) q * (q : ℂ) ^ (-(2 * s₂)))) ≠ 0 := by
      simpa [h1] using heul_ne
    simp only [h1, ite_true, trivChar_LFunction_eq h2s₂_ne, regL_modOne_eq_of_ne_one h2s₂_ne]
    have hζ_ne : riemannZeta (2 * s₂) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re h2s₂_re
    have hM_ne : (∏ q ∈ M.primeFactors, (1 - (q : ℂ) ^ (-(2 * s₂)))) ≠ 0 := by
      have h := DirichletCharacter.prod_one_sub_mul_prime_cpow_ne_zero
        (1 : DirichletCharacter ℂ 1) (N := M) (s := 2 * s₂) (by linarith)
      simpa only [MulChar.one_apply, isUnit_of_subsingleton, one_mul, forall_true_left] using h
    have hsub2' : s₂ * 2 - 1 ≠ 0 := by rw [mul_comm]; exact hsub2_ne
    field_simp [hsub1_ne, hsub2', heul_one, hζ_ne, hM_ne]
  · simp only [h1, ite_false]
    have hL_ne : (χ ^ 2).LFunction (2 * s₂) ≠ 0 :=
      DirichletCharacter.LFunction_ne_zero_of_one_le_re (χ ^ 2) (Or.inl h1) h2s₂_re.le
    field_simp [hsub1_ne, heul_ne, hL_ne]

private lemma charDoubleQuotU1_eq_sum_tsum (M : ℕ) [NeZero M] (t : ℕ) (B : ℤ)
    (W : DirichletCharacter ℂ M → ℂ → ℂ) {p : ℂ × ℂ} (hp₂ : 1 < p.2.re) :
    charDoubleQuotU1 M t B W p =
      (riemannZeta p.1 / riemannZeta (2 * p.1)) *
        ∑ χ : DirichletCharacter ℂ M, W χ p.1 *
          ∑' k : { k : ℕ // Odd k },
            ((jacobiSym (-(t : ℤ) * B) k.1 : ℂ) / (k.1 : ℂ) ^ p.1) *
              (@DirichletCharacter.LFunction (M * k.1) ⟨mul_ne_zero (NeZero.ne M) k.2.pos.ne'⟩
                  (twistChar χ k.1 k.2) p.2 /
                @DirichletCharacter.LFunction (M * k.1) ⟨mul_ne_zero (NeZero.ne M) k.2.pos.ne'⟩
                  ((twistChar χ k.1 k.2) ^ 2) (2 * p.2)) := by
  rw [charDoubleQuotU1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun χ _ ↦ ?_
  have hterm : ∀ k : { k : ℕ // Odd k },
      ((jacobiSym (-(t : ℤ) * B) k.1 : ℂ) / (k.1 : ℂ) ^ p.1) *
        (@DirichletCharacter.LFunction (M * k.1) ⟨mul_ne_zero (NeZero.ne M) k.2.pos.ne'⟩
            (twistChar χ k.1 k.2) p.2 /
          @DirichletCharacter.LFunction (M * k.1) ⟨mul_ne_zero (NeZero.ne M) k.2.pos.ne'⟩
            ((twistChar χ k.1 k.2) ^ 2) (2 * p.2)) =
      (charNumFacU1 χ p.2 / charDenomU1 M χ p.2) *
        (((jacobiSym (-(t : ℤ) * B) k.1 : ℂ) / (k.1 : ℂ) ^ p.1) *
          (@regL (M * k.1) ⟨mul_ne_zero (NeZero.ne M) k.2.pos.ne'⟩ (twistChar χ k.1 k.2) p.2 /
            ∏ q ∈ k.1.primeFactors, (1 - (χ ^ 2) q * (q : ℂ) ^ (-(2 * p.2))))) := fun k ↦ by
    rw [twistChar_LFunction_ratio_eq χ k hp₂]; ring
  rw [tsum_congr hterm, tsum_mul_left, ← charKSeriesU1]
  ring

private lemma tsum_subtype_ite_equiv {α β : Type} (P : α → Prop) [DecidablePred P]
    (F : ℕ → ℂ) (valA : α → ℕ) (valB : β → ℕ) (toA : β → α) (invB : ∀ x, P x → β)
    (hP : ∀ y, P (toA y)) (hl : ∀ y, invB (toA y) (hP y) = y)
    (hr : ∀ x (hx : P x), toA (invB x hx) = x) (hval : ∀ y, valA (toA y) = valB y) :
    (∑' y : β, F (valB y)) = ∑' x : α, (if P x then F (valA x) else 0) := by
  let e : β ≃ { x : α // x ∈ ({ z : α | P z } : Set α) } :=
    { toFun := fun y ↦ ⟨toA y, hP y⟩, invFun := fun x ↦ invB x.1 x.2
      left_inv := hl, right_inv := fun x ↦ Subtype.ext (hr x.1 x.2) }
  rw [← tsum_subtype_eq_of_support_subset (s := { x : α | P x }) (fun x hx ↦ by
    by_contra hnot; exact hx (ite_eq_right hnot)), ← e.tsum_eq]
  exact tsum_congr fun y ↦ by dsimp [e]; rw [ite_eq_left (hP y), hval y]

private noncomputable def kronLFiber (t n : ℕ) (B : ℤ) (s : ℂ) : ℂ :=
  if h : 0 < t ∧ 0 < n ∧ B ≠ 0 then
    @DirichletCharacter.LFunction (-4 * ((t * n : ℕ) : ℤ) * B).natAbs
      ⟨Int.natAbs_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num)
        (Int.natCast_ne_zero.mpr (mul_pos h.1 h.2.1).ne')) h.2.2)⟩
      (TauCeti.kroneckerChar ℂ (-4 * ((t * n : ℕ) : ℤ) * B) (Or.inl (Int.modEq_zero_iff_dvd.mpr
        ⟨-(((t * n : ℕ) : ℤ) * B), by ring⟩)) (mul_ne_zero (mul_ne_zero (by norm_num)
          (Int.natCast_ne_zero.mpr (mul_pos h.1 h.2.1).ne')) h.2.2)) s
  else 0

private lemma coprime_two_mul_iff_eight_mul (k n : ℕ) :
    Nat.Coprime n (2 * k) ↔ Nat.Coprime n (8 * k) := by
  conv_rhs => rw [show 8 * k = 4 * (2 * k) by ring, Nat.coprime_mul_iff_right,
    show (4 : ℕ) = 2 ^ 2 by decide, Nat.coprime_pow_right_iff (by decide : 0 < 2)]
  exact ⟨fun h ↦ ⟨h.coprime_dvd_right (dvd_mul_right 2 k), h⟩, fun h ↦ h.2⟩

private lemma fiber_step1 {A B : ℤ} {D t : ℕ} {s₁ s₂ : ℂ} (hA : 0 < A) (hB : B ≠ 0)
    (hAB : IsCoprime A B) (ht : 0 < t) (ht_odd : Odd t) (ht_sq : Squarefree t)
    (ht_cop : ∀ n', Nat.Coprime n' (2 * A.natAbs * D) → Nat.Coprime t n') (hs₁ : 1 < s₁.re) :
    fiberSeries A B D t s₁ s₂ =
      (riemannZeta s₁ / riemannZeta (2 * s₁)) * (t : ℂ) ^ (-s₂) *
        ∑' n' : { n' : ℕ // 0 < n' ∧ Squarefree n' },
          if Nat.Coprime n'.1 (2 * A.natAbs * D) then
            corrCoeff (t * n'.1) A B s₁ * kronLFiber t n'.1 B s₁ / (n'.1 : ℂ) ^ s₂
          else 0 := by
  let F : ℕ → ℂ := fun n' ↦ corrCoeff (t * n') A B s₁ * kronLFiber t n' B s₁ / (n' : ℂ) ^ s₂
  have hsplit : ∀ n' : FiberIdx A D,
      dirichletZetaN (t * n'.1) A B s₁ / ((t * n'.1 : ℕ) : ℂ) ^ s₂ =
        ((riemannZeta s₁ / riemannZeta (2 * s₁)) * (t : ℂ) ^ (-s₂)) * F n'.1 := fun n' ↦ by
    have hn'_odd : Odd n'.1 :=
      odd_of_coprime_two_mul (k := A.natAbs * D) (by rw [← mul_assoc]; exact n'.2.2.2)
    rw [dirichletZetaN_eq_mul_LFunction hA hB hAB (mul_pos ht n'.2.1) (ht_odd.mul hn'_odd)
      (Nat.squarefree_mul_iff.mpr ⟨ht_cop n'.1 n'.2.2.2, ht_sq, n'.2.2.1⟩) hs₁]
    simp only [F, kronLFiber, dite_eq_left (⟨ht, n'.2.1, hB⟩ : 0 < t ∧ 0 < n'.1 ∧ B ≠ 0),
      Nat.cast_mul]
    rw [← Complex.ofReal_natCast t, ← Complex.ofReal_natCast n'.1,
      Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg t) (Nat.cast_nonneg n'.1),
      Complex.cpow_neg]
    ring
  rw [fiberSeries_def, tsum_congr hsplit, tsum_mul_left]
  congr 1
  exact tsum_subtype_ite_equiv
    (fun n' : { n' : ℕ // 0 < n' ∧ Squarefree n' } ↦ Nat.Coprime n'.1 (2 * A.natAbs * D))
    F Subtype.val Subtype.val (fun n' ↦ ⟨n'.1, n'.2.1, n'.2.2.1⟩)
    (fun n' hn' ↦ ⟨n'.1, n'.2.1, n'.2.2, hn'⟩) (fun n' ↦ n'.2.2.2)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl)

private lemma fiber_step2 {A B : ℤ} {D t : ℕ} (hA : 0 < A) (hB : B ≠ 0) (hD : 0 < D)
    (ht : 0 < t) {s₁ s₂ : ℂ} (hs₁ : 1 < s₁.re)
    (n' : { n' : ℕ // 0 < n' ∧ Squarefree n' }) :
    let M := 8 * A.natAbs * D
    let _ : NeZero M := ⟨mul_ne_zero (mul_ne_zero (by decide) (Int.natAbs_ne_zero.mpr hA.ne'))
      hD.ne'⟩
    (if Nat.Coprime n'.1 (2 * A.natAbs * D) then
        corrCoeff (t * n'.1) A B s₁ * kronLFiber t n'.1 B s₁ / (n'.1 : ℂ) ^ s₂ else 0) =
      ∑ χ : DirichletCharacter ℂ M, unitFiberCharWeight A B M t χ s₁ *
        (χ n'.1 * (∑' k : { k : ℕ // Odd k }, (jacobiSym (-(t : ℤ) * B) k.1 : ℂ) *
          (jacobiSym (n'.1 : ℤ) k.1 : ℂ) / (k.1 : ℂ) ^ s₁) / (n'.1 : ℂ) ^ s₂) := by
  intro M _
  have h8AM : 8 * A.natAbs ∣ M := dvd_mul_right _ D
  have hcop_iff : ∀ m, Nat.Coprime m (2 * A.natAbs * D) ↔ Nat.Coprime m M := fun m ↦ by
    dsimp [M]
    rw [show 2 * A.natAbs * D = 2 * (A.natAbs * D) by ring,
      show 8 * A.natAbs * D = 8 * (A.natAbs * D) by ring]
    exact coprime_two_mul_iff_eight_mul _ m
  have hfib : (if Nat.Coprime n'.1 (2 * A.natAbs * D) then corrCoeff (t * n'.1) A B s₁ else 0) =
      ∑ j : (ZMod M)ˣ,
        (if (n'.1 : ZMod M) = j.1 then (1 : ℂ) else 0) * corrCoeff (t * j.1.val) A B s₁ := by
    by_cases hcop : Nat.Coprime n'.1 (2 * A.natAbs * D)
    · have hu := (ZMod.isUnit_iff_coprime n'.1 M).mpr ((hcop_iff n'.1).mp hcop)
      rw [ite_eq_left hcop, Finset.sum_eq_single_of_mem hu.unit (Finset.mem_univ _)]
      · rw [ite_eq_left (IsUnit.unit_spec hu).symm, one_mul]
        exact corrCoeff_congr ((((ZMod.natCast_eq_natCast_iff _ _ M).mp
          (by rw [ZMod.natCast_zmod_val, IsUnit.unit_spec])).of_dvd h8AM).mul_left t)
      · intro _ _ hj
        rw [ite_eq_right (fun h ↦ hj (Units.ext (h.symm.trans (IsUnit.unit_spec hu)))), zero_mul]
    · have hnu : ¬ IsUnit (n'.1 : ZMod M) := fun hu ↦
        hcop ((hcop_iff n'.1).mpr ((ZMod.isUnit_iff_coprime n'.1 M).mp hu))
      rw [ite_eq_right hcop]
      exact (Finset.sum_eq_zero fun j _ ↦ by
        rw [ite_eq_right (fun h ↦ hnu (by rw [h]; exact j.isUnit)), zero_mul]).symm
  rw [show (if Nat.Coprime n'.1 (2 * A.natAbs * D) then
        corrCoeff (t * n'.1) A B s₁ * kronLFiber t n'.1 B s₁ / (n'.1 : ℂ) ^ s₂ else 0) =
      (if Nat.Coprime n'.1 (2 * A.natAbs * D) then corrCoeff (t * n'.1) A B s₁ else 0) *
        (kronLFiber t n'.1 B s₁ / (n'.1 : ℂ) ^ s₂) by split_ifs <;> ring,
    hfib,
    show kronLFiber t n'.1 B s₁ = ∑' k : { k : ℕ // Odd k },
        (jacobiSym (-(t : ℤ) * B) k.1 : ℂ) * (jacobiSym (n'.1 : ℤ) k.1 : ℂ) / (k.1 : ℂ) ^ s₁ by
      simp only [kronLFiber, dite_eq_left (⟨ht, n'.2.1, hB⟩ : 0 < t ∧ 0 < n'.1 ∧ B ≠ 0)]
      exact LFunction_kroneckerChar_mul_eq_tsum_odd ht n'.2.1 hB hs₁]
  simp_rw [indicator_modEq_eq_sum_dirichletCharacter M _ (Units.isUnit _) n'.1,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun χ _ ↦ ?_
  rw [unitFiberCharWeight_def, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma norm_kron_term_le {a b : ℤ} {k : ℕ} (hk : 0 < k) {s : ℂ} :
    ‖(jacobiSym a k : ℂ) * (jacobiSym b k : ℂ) / (k : ℂ) ^ s‖ ≤ (k : ℝ) ^ (-s.re) := by
  have hmul_le : ‖(jacobiSym a k : ℂ)‖ * ‖(jacobiSym b k : ℂ)‖ ≤ 1 := by
    simpa only [one_mul] using mul_le_mul (isUnit_jacobiSym_norm_le_one a k)
      (isUnit_jacobiSym_norm_le_one b k) (norm_nonneg _) zero_le_one
  rw [norm_div, norm_mul, Complex.norm_natCast_cpow_of_pos hk, Real.rpow_neg (Nat.cast_nonneg k),
    div_eq_mul_inv]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hmul_le
    (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg k) _))

private lemma summable_odd_rpow_local {s : ℂ} (hs : 1 < s.re) :
    Summable fun k : { k : ℕ // Odd k } ↦ (k.1 : ℝ) ^ (-s.re) :=
  ((Real.summable_nat_rpow_inv.mpr hs).comp_injective Subtype.val_injective).congr
    fun k ↦ by simp [Real.rpow_neg (Nat.cast_nonneg k.1)]

private lemma fiber_step3_comm_chi (M : ℕ) (t : ℕ) (B : ℤ) {s₁ s₂ : ℂ}
    (W : DirichletCharacter ℂ M → ℂ) (hs₁ : 1 < s₁.re) (hs₂ : 1 < s₂.re) :
    (∑' n' : { n' : ℕ // 0 < n' ∧ Squarefree n' }, ∑ χ : DirichletCharacter ℂ M, W χ *
        (χ n'.1 * (∑' k : { k : ℕ // Odd k }, (jacobiSym (-(t : ℤ) * B) k.1 : ℂ) *
          (jacobiSym (n'.1 : ℤ) k.1 : ℂ) / (k.1 : ℂ) ^ s₁) / (n'.1 : ℂ) ^ s₂)) =
      ∑ χ : DirichletCharacter ℂ M, W χ * ∑' n' : { n' : ℕ // 0 < n' ∧ Squarefree n' },
        χ n'.1 * (∑' k : { k : ℕ // Odd k }, (jacobiSym (-(t : ℤ) * B) k.1 : ℂ) *
          (jacobiSym (n'.1 : ℤ) k.1 : ℂ) / (k.1 : ℂ) ^ s₁) / (n'.1 : ℂ) ^ s₂ := by
  have h1 := summable_odd_rpow_local hs₁
  have h2 := (Real.summable_nat_rpow_inv.mpr hs₂).comp_injective
    (Subtype.val_injective : Function.Injective (Subtype.val :
      { n' : ℕ // 0 < n' ∧ Squarefree n' } → ℕ))
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, ∀ n' : { n' : ℕ // 0 < n' ∧ Squarefree n' },
      ‖∑' k : { k : ℕ // Odd k }, (jacobiSym (-(t : ℤ) * B) k.1 : ℂ) *
        (jacobiSym (n'.1 : ℤ) k.1 : ℂ) / (k.1 : ℂ) ^ s₁‖ ≤ C₁ :=
    ⟨∑' k : { k : ℕ // Odd k }, (k.1 : ℝ) ^ (-s₁.re), fun n' ↦
      have hk := h1.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k : { k : ℕ // Odd k } ↦
        (norm_kron_term_le k.2.pos : ‖(jacobiSym (-(t : ℤ) * B) k.1 : ℂ) *
          (jacobiSym (n'.1 : ℤ) k.1 : ℂ) / (k.1 : ℂ) ^ s₁‖ ≤ _)
      (norm_tsum_le_tsum_norm hk).trans
        (hk.tsum_le_tsum (fun k ↦ norm_kron_term_le k.2.pos) h1)⟩
  have hsum_chi : ∀ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ M)),
      Summable fun n' : { n' : ℕ // 0 < n' ∧ Squarefree n' } ↦ W χ * (χ n'.1 *
        (∑' k : { k : ℕ // Odd k }, (jacobiSym (-(t : ℤ) * B) k.1 : ℂ) *
          (jacobiSym (n'.1 : ℤ) k.1 : ℂ) / (k.1 : ℂ) ^ s₁) / (n'.1 : ℂ) ^ s₂) := fun χ _ ↦ by
    refine (((h2.mul_left C₁).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n' ↦ ?_).of_norm).mul_left
      (W χ)
    rw [norm_div, norm_mul, Complex.norm_natCast_cpow_of_pos n'.2.1, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    simpa only [one_mul] using mul_le_mul (χ.norm_le_one (n'.1 : ZMod M)) (hC₁ n')
      (norm_nonneg _) zero_le_one
  rw [Summable.tsum_finsetSum hsum_chi]
  exact Finset.sum_congr rfl fun χ _ ↦ tsum_mul_left

private lemma summable_prod_twist_local (M : ℕ) (t : ℕ) (B : ℤ) {s₁ s₂ : ℂ}
    (χ : DirichletCharacter ℂ M) (hs₁ : 1 < s₁.re) (hs₂ : 1 < s₂.re) :
    Summable (Function.uncurry fun (k : { k : ℕ // Odd k })
        (n' : { n' : ℕ // 0 < n' ∧ Squarefree n' }) ↦
      χ n'.1 * ((jacobiSym (-(t : ℤ) * B) k.1 : ℂ) * (jacobiSym (n'.1 : ℤ) k.1 : ℂ) /
        (k.1 : ℂ) ^ s₁) / (n'.1 : ℂ) ^ s₂) := by
  have hmul := (summable_odd_rpow_local hs₁).mul_of_nonneg ((Real.summable_nat_rpow_inv.mpr
    hs₂).comp_injective (Subtype.val_injective : Function.Injective (Subtype.val :
      { n' : ℕ // 0 < n' ∧ Squarefree n' } → ℕ)))
    (fun k ↦ Real.rpow_nonneg (Nat.cast_nonneg k.1) _)
    fun n' ↦ inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg n'.1) _)
  refine (hmul.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ ?_).of_norm
  dsimp only [Function.uncurry]
  rw [norm_div, norm_mul, Complex.norm_natCast_cpow_of_pos p.2.2.1, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  simpa only [one_mul] using mul_le_mul (χ.norm_le_one (p.2.1 : ZMod M))
    (norm_kron_term_le p.1.2.pos) (norm_nonneg _) zero_le_one

private lemma fiber_step3_swap_k_n (M : ℕ) [NeZero M] (t : ℕ) (B : ℤ) {s₁ s₂ : ℂ}
    (χ : DirichletCharacter ℂ M) (hs₁ : 1 < s₁.re) (hs₂ : 1 < s₂.re) :
    (∑' n' : { n' : ℕ // 0 < n' ∧ Squarefree n' }, χ n'.1 * (∑' k : { k : ℕ // Odd k },
        (jacobiSym (-(t : ℤ) * B) k.1 : ℂ) * (jacobiSym (n'.1 : ℤ) k.1 : ℂ) /
          (k.1 : ℂ) ^ s₁) / (n'.1 : ℂ) ^ s₂) =
      ∑' k : { k : ℕ // Odd k }, ((jacobiSym (-(t : ℤ) * B) k.1 : ℂ) / (k.1 : ℂ) ^ s₁) *
        (@DirichletCharacter.LFunction (M * k.1) ⟨mul_ne_zero (NeZero.ne M) k.2.pos.ne'⟩
            (twistChar χ k.1 k.2) s₂ /
          @DirichletCharacter.LFunction (M * k.1) ⟨mul_ne_zero (NeZero.ne M) k.2.pos.ne'⟩
            ((twistChar χ k.1 k.2) ^ 2) (2 * s₂)) := by
  have hinner : ∀ n' : { n' : ℕ // 0 < n' ∧ Squarefree n' }, χ n'.1 *
      (∑' k : { k : ℕ // Odd k }, (jacobiSym (-(t : ℤ) * B) k.1 : ℂ) *
        (jacobiSym (n'.1 : ℤ) k.1 : ℂ) / (k.1 : ℂ) ^ s₁) / (n'.1 : ℂ) ^ s₂ =
      ∑' k : { k : ℕ // Odd k }, χ n'.1 * ((jacobiSym (-(t : ℤ) * B) k.1 : ℂ) *
        (jacobiSym (n'.1 : ℤ) k.1 : ℂ) / (k.1 : ℂ) ^ s₁) / (n'.1 : ℂ) ^ s₂ :=
    fun _ ↦ by rw [← tsum_mul_left, ← tsum_div_const]
  rw [tsum_congr hinner, Summable.tsum_comm (summable_prod_twist_local M t B χ hs₁ hs₂)]
  refine tsum_congr fun k ↦ ?_
  have hfac : ∀ n' : { n' : ℕ // 0 < n' ∧ Squarefree n' }, χ n'.1 * ((jacobiSym (-(t : ℤ) * B)
      k.1 : ℂ) * (jacobiSym (n'.1 : ℤ) k.1 : ℂ) / (k.1 : ℂ) ^ s₁) / (n'.1 : ℂ) ^ s₂ =
      ((jacobiSym (-(t : ℤ) * B) k.1 : ℂ) / (k.1 : ℂ) ^ s₁) * (χ n'.1 *
        (jacobiSym (n'.1 : ℤ) k.1 : ℂ) / (n'.1 : ℂ) ^ s₂) := fun _ ↦ by ring
  rw [tsum_congr hfac, tsum_mul_left, tsum_squarefree_dirichletChar_mul_jacobiSym χ k.2 hs₂]

private lemma analyticOnNhd_unitFiberCharWeight (A B : ℤ) (M t : ℕ) [NeZero M]
    (χ : DirichletCharacter ℂ M) :
    AnalyticOnNhd ℂ (unitFiberCharWeight A B M t χ) { s₁ : ℂ | 0 < s₁.re } := by
  have hsum : AnalyticOnNhd ℂ
      (fun s₁ : ℂ ↦ (M.totient : ℂ)⁻¹ *
        ∑ j : (ZMod M)ˣ, (χ j.1)⁻¹ * corrCoeff (t * j.1.val) A B s₁)
      { s₁ : ℂ | 0 < s₁.re } := by
    refine analyticOnNhd_const.mul (Finset.analyticOnNhd_fun_sum Finset.univ fun j _ ↦ ?_)
    exact analyticOnNhd_const.mul (analyticOnNhd_corrCoeff (t * j.1.val) A B)
  exact fun s₁ hs₁ ↦ (hsum s₁ hs₁).congr <| Eventually.of_forall fun z ↦
    (unitFiberCharWeight_def A B M t χ z).symm

/-- Meromorphic continuation of `fiberSeries A B D t` to `zetaMeroDomain` for `0 < A`, `B ≠ 0`,
`IsCoprime A B`, `0 < D`, and odd squarefree `t > 0` coprime to every `n'` coprime to `2 |A| D`. -/
theorem exists_meromorphic_fiberSeries {A B : ℤ} {D t : ℕ} (hA : 0 < A) (hB : B ≠ 0)
    (hAB : IsCoprime A B) (hD : 0 < D) (ht : 0 < t) (ht_odd : Odd t) (ht_sq : Squarefree t)
    (ht_cop : ∀ n', Nat.Coprime n' (2 * A.natAbs * D) → Nat.Coprime t n') :
    ∃ F : ℂ × ℂ → ℂ, IsMeromorphicOn F zetaMeroDomain ∧
      ∀ s₁ s₂ : ℂ, 1 < s₁.re → 1 < s₂.re → F (s₁, s₂) = fiberSeries A B D t s₁ s₂ := by
  let M : ℕ := 8 * A.natAbs * D
  let _ : NeZero M := ⟨mul_ne_zero (mul_ne_zero (by decide) (Int.natAbs_ne_zero.mpr hA.ne'))
    hD.ne'⟩
  let W := unitFiberCharWeight A B M t
  let U₁ : Set (ℂ × ℂ) := { p : ℂ × ℂ | 2 < p.1.re ∧ 0 < p.2.re }
  let F₀ : ℂ × ℂ → ℂ := fun p ↦ fiberSeries A B D t p.1 p.2
  let F₁ : ℂ × ℂ → ℂ := fun p ↦ (t : ℂ) ^ (-p.2) * charDoubleQuotU1 M t B W p
  let F₂ : ℂ × ℂ → ℂ := fiberQuotU2 A B D t ht hB
  have h₀ : AnalyticOnNhd ℂ F₀ { p : ℂ × ℂ | 1 < p.1.re ∧ 1 < p.2.re } :=
    analyticOnNhd_fiberSeries hA hAB ht ht_odd ht_sq ht_cop
  have h₁_diff : Differentiable ℂ (fun p : ℂ × ℂ ↦ (t : ℂ) ^ (-p.2)) :=
    differentiable_snd.neg.const_cpow (Or.inl (Nat.cast_ne_zero.mpr ht.ne'))
  have h₁_pow : IsMeromorphicOn (fun p : ℂ × ℂ ↦ (t : ℂ) ^ (-p.2)) U₁ :=
    isMeromorphicOn_of_analyticOnNhd (isOpen_re_gt_quadrant 2 0)
      (h₁_diff.differentiableOn.analyticOnNhd_of_finiteDimensional
        (isOpen_re_gt_quadrant 2 0))
  have h₁ : IsMeromorphicOn F₁ U₁ := isMeromorphicOn_mul h₁_pow
    (isMeromorphicOn_charDoubleQuotU1 M t B W (analyticOnNhd_unitFiberCharWeight A B M t))
  have h₂ : IsMeromorphicOn F₂ { p : ℂ × ℂ | 0 < p.1.re ∧ 2 < p.2.re } :=
    isMeromorphicOn_fiberQuotU2 D t hA ht hB
  have heq₁ : ∀ p : ℂ × ℂ, 2 < p.1.re → 1 < p.2.re → F₁ p = F₀ p := fun p hp₁ hp₂ ↦ by
    have hs₁ : 1 < p.1.re := by linarith
    dsimp only [F₁, F₀]
    rw [charDoubleQuotU1_eq_sum_tsum M t B W hp₂,
      fiber_step1 hA hB hAB ht ht_odd ht_sq ht_cop hs₁]
    have hmul : ((t : ℂ) ^ (-p.2)) * ((riemannZeta p.1 / riemannZeta (2 * p.1)) *
        ∑ χ : DirichletCharacter ℂ M, W χ p.1 * ∑' k : { k : ℕ // Odd k },
          ((jacobiSym (-(t : ℤ) * B) k.1 : ℂ) / (k.1 : ℂ) ^ p.1) *
            (@DirichletCharacter.LFunction (M * k.1) ⟨mul_ne_zero (NeZero.ne M) k.2.pos.ne'⟩
                (twistChar χ k.1 k.2) p.2 /
              @DirichletCharacter.LFunction (M * k.1) ⟨mul_ne_zero (NeZero.ne M) k.2.pos.ne'⟩
                ((twistChar χ k.1 k.2) ^ 2) (2 * p.2))) =
        (riemannZeta p.1 / riemannZeta (2 * p.1)) * (t : ℂ) ^ (-p.2) *
          ∑ χ : DirichletCharacter ℂ M, W χ p.1 * ∑' k : { k : ℕ // Odd k },
            ((jacobiSym (-(t : ℤ) * B) k.1 : ℂ) / (k.1 : ℂ) ^ p.1) *
              (@DirichletCharacter.LFunction (M * k.1) ⟨mul_ne_zero (NeZero.ne M) k.2.pos.ne'⟩
                  (twistChar χ k.1 k.2) p.2 /
                @DirichletCharacter.LFunction (M * k.1) ⟨mul_ne_zero (NeZero.ne M) k.2.pos.ne'⟩
                  ((twistChar χ k.1 k.2) ^ 2) (2 * p.2)) := by ring
    rw [hmul]
    congr 1
    simp_rw [fiber_step2 hA hB hD ht hs₁]
    rw [fiber_step3_comm_chi M t B (fun χ ↦ W χ p.1) hs₁ hp₂]
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    congr 1
    exact (fiber_step3_swap_k_n M t B χ hs₁ hp₂).symm
  have heq₂ : ∀ p : ℂ × ℂ, 1 < p.1.re → 2 < p.2.re → F₂ p = F₀ p := fun p hp₁ _ ↦
    fiberQuotU2_eq_fiberSeries hA hB hAB ht ht_odd ht_sq ht_cop p hp₁
  exact exists_meromorphic_zetaMeroDomain_of_gluing F₀ F₁ F₂ h₀ h₁ h₂ heq₁ heq₂

/-! ### 2. `B = 0` (`A = 1`) Meromorphic Continuation on `zetaMeroDomain` -/

/-- A positive integer `A` coprime to `0` must equal `1`. -/
theorem eq_one_of_pos_isCoprime_zero {A : ℤ} (hA : 0 < A) (hAB : IsCoprime A 0) :
    A = 1 := by
  rcases Int.isUnit_iff.mp (isCoprime_zero_right.mp hAB) with rfl | rfl
  · rfl
  · omega

/-- For `A = 1`, `B = 0`, `dirichletZetaN n 1 0 s₁` collapses to `1`. -/
theorem dirichletZetaN_one_zero (n : ℕ) (s₁ : ℂ) : dirichletZetaN n 1 0 s₁ = 1 := by
  rw [dirichletZetaN_def]
  let m₁ : { m : ℕ // 0 < m ∧ Nat.Coprime m (0 : ℤ).natAbs } :=
    ⟨1, one_pos, (Nat.coprime_zero_right 1).mpr rfl⟩
  have huniq : ∀ m : { m : ℕ // 0 < m ∧ Nat.Coprime m (0 : ℤ).natAbs }, m = m₁ := fun m ↦ by
    apply Subtype.ext
    simpa [m₁, Nat.coprime_zero_right] using m.2.2
  rw [tsum_eq_single m₁ fun m hm ↦ absurd (huniq m) hm]
  simp [m₁, countSqMod_one]

/-- The Dirichlet series `∑' n, n^(-s₂)` over positive odd square-free `n` coprime to `D`. -/
noncomputable def oddSqfCoprimeSeries (D : ℕ) (s₂ : ℂ) : ℂ :=
  ∑' n : { n : ℕ // 0 < n ∧ Odd n ∧ Squarefree n ∧ Nat.Coprime n D }, (n.1 : ℂ) ^ (-s₂)

/-- Definitional unfolding of `oddSqfCoprimeSeries`. -/
theorem oddSqfCoprimeSeries_def (D : ℕ) (s₂ : ℂ) :
    oddSqfCoprimeSeries D s₂ =
      ∑' n : { n : ℕ // 0 < n ∧ Odd n ∧ Squarefree n ∧ Nat.Coprime n D }, (n.1 : ℂ) ^ (-s₂) := by
  rw [oddSqfCoprimeSeries]

private lemma odd_and_coprime_iff_coprime_two_mul {n D : ℕ} :
    (Odd n ∧ Nat.Coprime n D) ↔ Nat.Coprime n (2 * D) := by
  rw [Nat.coprime_mul_iff_right, Nat.coprime_two_right]

private lemma oddSqfCoprimeSeries_eq {D : ℕ} (hD : 0 < D) {s₂ : ℂ} (hs₂ : 1 < s₂.re) :
    oddSqfCoprimeSeries D s₂ =
      (∏ p ∈ (2 * D).primeFactors, (1 + (p : ℂ) ^ (-s₂))⁻¹) *
        (riemannZeta s₂ / riemannZeta (2 * s₂)) := by
  have _ : NeZero (2 * D) := ⟨(Nat.mul_pos (by decide) hD).ne'⟩
  have hs₂_ne : s₂ ≠ 1 := ne_one_of_one_lt_re hs₂
  have h2s₂_re : 1 < (2 * s₂).re := by simp; linarith
  have h2s₂_ne : 2 * s₂ ≠ 1 := ne_one_of_one_lt_re h2s₂_re
  have htriv : oddSqfCoprimeSeries D s₂ =
      ∑' n : { n : ℕ // 0 < n ∧ Squarefree n },
        (1 : DirichletCharacter ℂ (2 * D)) n.1 / (n.1 : ℂ) ^ s₂ := by
    let P : { n : ℕ // 0 < n ∧ Squarefree n } → Prop := fun n ↦ Nat.Coprime n.1 (2 * D)
    have h1 := tsum_subtype_ite_equiv
      (β := { n : ℕ // 0 < n ∧ Odd n ∧ Squarefree n ∧ Nat.Coprime n D })
      P (fun n ↦ (n : ℂ) ^ (-s₂)) Subtype.val Subtype.val
      (fun n ↦ ⟨n.1, n.2.1, n.2.2.2.1⟩)
      (fun n hn ↦ ⟨n.1, n.2.1, (odd_and_coprime_iff_coprime_two_mul.mpr hn).1, n.2.2,
        (odd_and_coprime_iff_coprime_two_mul.mpr hn).2⟩)
      (fun n ↦ odd_and_coprime_iff_coprime_two_mul.mp ⟨n.2.2.1, n.2.2.2.2⟩)
      (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    rw [oddSqfCoprimeSeries_def, h1]
    refine tsum_congr fun n ↦ ?_
    by_cases hn : Nat.Coprime n.1 (2 * D)
    · have hu : IsUnit (n.1 : ZMod (2 * D)) := (ZMod.isUnit_iff_coprime n.1 (2 * D)).mpr hn
      rw [ite_eq_left hn, MulChar.one_apply hu, one_div, ← Complex.cpow_neg]
    · have hnu : ¬ IsUnit (n.1 : ZMod (2 * D)) := fun hu ↦
        hn ((ZMod.isUnit_iff_coprime n.1 (2 * D)).mp hu)
      rw [ite_eq_right hn, MulChar.map_nonunit _ hnu, zero_div]
  rw [htriv,
    tsum_dirichletChar_div_eq_LFunction_div (1 : DirichletCharacter ℂ (2 * D)) hs₂, one_pow,
    trivChar_LFunction_eq hs₂_ne, trivChar_LFunction_eq h2s₂_ne]
  have hprod_sq : (∏ q ∈ (2 * D).primeFactors, (1 - (q : ℂ) ^ (-(2 * s₂)))) =
      (∏ q ∈ (2 * D).primeFactors, (1 - (q : ℂ) ^ (-s₂))) *
        ∏ q ∈ (2 * D).primeFactors, (1 + (q : ℂ) ^ (-s₂)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun q hq ↦ ?_
    have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hq).ne_zero
    have hsq : (q : ℂ) ^ (-(2 * s₂)) = ((q : ℂ) ^ (-s₂)) ^ 2 := by
      rw [show -(2 * s₂) = ((2 : ℕ) : ℂ) * (-s₂) by push_cast; ring, Complex.cpow_nat_mul]
    rw [hsq]
    ring
  have hsub_ne : (∏ q ∈ (2 * D).primeFactors, (1 - (q : ℂ) ^ (-s₂))) ≠ 0 := by
    have h := DirichletCharacter.prod_one_sub_mul_prime_cpow_ne_zero
      (1 : DirichletCharacter ℂ 1) (N := 2 * D) (s := s₂) (by linarith)
    simpa only [MulChar.one_apply, isUnit_of_subsingleton, one_mul, forall_true_left] using h
  have hadd_ne : (∏ q ∈ (2 * D).primeFactors, (1 + (q : ℂ) ^ (-s₂))) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun q hq h0 ↦ lt_irrefl (1 : ℝ) ?_
    have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hnorm : ‖(q : ℂ) ^ (-s₂)‖ < 1 := by
      rw [Complex.norm_natCast_cpow_of_pos hq_p.pos, Complex.neg_re]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hq_p.one_lt) (by linarith)
    rwa [eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one] at hnorm
  have hζ₂_ne : riemannZeta (2 * s₂) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re h2s₂_re
  rw [hprod_sq, Finset.prod_inv_distrib]
  field_simp [hsub_ne, hadd_ne, hζ₂_ne]

private lemma isOpen_snd_re_gt (b : ℝ) : IsOpen { p : ℂ × ℂ | b < p.2.re } :=
  isOpen_lt continuous_const (Complex.continuous_re.comp continuous_snd)

private lemma isConnected_snd_re_gt (b : ℝ) : IsConnected { p : ℂ × ℂ | b < p.2.re } := by
  have hne : ({ p : ℂ × ℂ | b < p.2.re }).Nonempty := ⟨(0, ((b + 1 : ℝ) : ℂ)), by simp⟩
  have hconv : Convex ℝ { p : ℂ × ℂ | b < p.2.re } := by
    intro x hx y hy u v hu hv huv
    rcases lt_or_eq_of_le hu with hu' | rfl
    · change b < (u • x.2 + v • y.2).re
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      have h1 : u * b < u * x.2.re := mul_lt_mul_of_pos_left hx hu'
      have h2 : v * b ≤ v * y.2.re := mul_le_mul_of_nonneg_left hy.le hv
      linarith [show u * b + v * b = b by linear_combination b * huv]
    · have hv1 : v = 1 := by linarith
      subst hv1
      simpa using hy
  exact hconv.isConnected hne

private lemma zetaMeroDomain_subset_snd_re_pos :
    zetaMeroDomain ⊆ { p : ℂ × ℂ | 0 < p.2.re } := by
  intro p hp
  dsimp only [Set.mem_ofPred_eq]
  rcases mem_zetaMeroDomain.mp hp with h | h | h <;> linarith [h.2]

private lemma zetaMeroDomain_subset_fst_re_pos :
    zetaMeroDomain ⊆ { p : ℂ × ℂ | 0 < p.1.re } := by
  intro p hp
  dsimp only [Set.mem_ofPred_eq]
  rcases mem_zetaMeroDomain.mp hp with h | h | h <;> linarith [h.1]

private lemma one_add_prime_cpow_neg_ne_zero {q : ℕ} (hq : q.Prime) {s : ℂ} (hs : 0 < s.re) :
    1 + (q : ℂ) ^ (-s) ≠ 0 := by
  intro h0
  have hnorm : ‖(q : ℂ) ^ (-s)‖ < 1 := by
    rw [Complex.norm_natCast_cpow_of_pos hq.pos, Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hq.one_lt) (by linarith)
  rw [eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one] at hnorm
  exact lt_irrefl 1 hnorm

/-- Meromorphic continuation of `oddSqfCoprimeSeries D` to `zetaMeroDomain` for `0 < D`. -/
theorem exists_meromorphic_oddSqfCoprimeSeries {D : ℕ} (hD : 0 < D) :
    ∃ F : ℂ × ℂ → ℂ, IsMeromorphicOn F zetaMeroDomain ∧
      ∀ s₁ s₂ : ℂ, 1 < s₁.re → 1 < s₂.re → F (s₁, s₂) = oddSqfCoprimeSeries D s₂ := by
  let U : Set (ℂ × ℂ) := { p : ℂ × ℂ | 0 < p.2.re }
  let F : ℂ × ℂ → ℂ := fun p ↦
    ((2 * p.2 - 1) * regL (1 : DirichletCharacter ℂ 1) p.2) /
      ((p.2 - 1) * regL (1 : DirichletCharacter ℂ 1) (2 * p.2) *
        ∏ q ∈ (2 * D).primeFactors, (1 + (q : ℂ) ^ (-p.2)))
  have hU_open : IsOpen U := isOpen_snd_re_gt 0
  have hU_conn : IsConnected U := isConnected_snd_re_gt 0
  have hg_diff : Differentiable ℂ (fun p : ℂ × ℂ ↦
      (2 * p.2 - 1) * regL (1 : DirichletCharacter ℂ 1) p.2) :=
    (((differentiable_const 2).fun_mul differentiable_snd).sub
      (differentiable_const 1)).fun_mul ((differentiable_regL _).comp differentiable_snd)
  have hg : AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦
      (2 * p.2 - 1) * regL (1 : DirichletCharacter ℂ 1) p.2) U :=
    hg_diff.differentiableOn.analyticOnNhd_of_finiteDimensional hU_open
  have hprod : Differentiable ℂ (fun p : ℂ × ℂ ↦
      ∏ q ∈ (2 * D).primeFactors, (1 + (q : ℂ) ^ (-p.2))) := by
    refine differentiable_finset_prod _ _ fun q hq ↦ ?_
    have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hq).ne_zero
    exact (differentiable_const 1).add (differentiable_snd.neg.const_cpow (Or.inl hq_ne))
  have hh_diff : Differentiable ℂ (fun p : ℂ × ℂ ↦
      (p.2 - 1) * regL (1 : DirichletCharacter ℂ 1) (2 * p.2) *
        ∏ q ∈ (2 * D).primeFactors, (1 + (q : ℂ) ^ (-p.2))) :=
    ((differentiable_snd.sub (differentiable_const 1)).fun_mul
      ((differentiable_regL _).comp
        ((differentiable_const 2).fun_mul differentiable_snd))).fun_mul hprod
  have hh : AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦
      (p.2 - 1) * regL (1 : DirichletCharacter ℂ 1) (2 * p.2) *
        ∏ q ∈ (2 * D).primeFactors, (1 + (q : ℂ) ^ (-p.2))) U :=
    hh_diff.differentiableOn.analyticOnNhd_of_finiteDimensional hU_open
  have hne : ((2 : ℂ) - 1) * regL (1 : DirichletCharacter ℂ 1) (2 * (2 : ℂ)) *
      ∏ q ∈ (2 * D).primeFactors, (1 + (q : ℂ) ^ (-(2 : ℂ))) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (regL_ne_zero_of_one_lt_re _ (by norm_num)))
      (Finset.prod_ne_zero_iff.mpr fun q hq ↦
        one_add_prime_cpow_neg_ne_zero (Nat.prime_of_mem_primeFactors hq) (by norm_num))
  have hmU : IsMeromorphicOn F U :=
    isMeromorphicOn_of_quotient hU_open hU_conn hg hh ⟨(2, 2), by simp [U], hne⟩
  refine ⟨F, hmU.mono isOpen_zetaMeroDomain zetaMeroDomain_subset_snd_re_pos, fun s₁ s₂ _ hs₂ ↦ ?_⟩
  have hs₂_ne : s₂ ≠ 1 := ne_one_of_one_lt_re hs₂
  have h2s₂_re : 1 < (2 * s₂).re := by simp; linarith
  have h2s₂_ne : 2 * s₂ ≠ 1 := ne_one_of_one_lt_re h2s₂_re
  have hζ₂_ne : riemannZeta (2 * s₂) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re h2s₂_re
  have hprod_ne : (∏ q ∈ (2 * D).primeFactors, (1 + (q : ℂ) ^ (-s₂))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q hq ↦
      one_add_prime_cpow_neg_ne_zero (Nat.prime_of_mem_primeFactors hq) (by linarith)
  rw [oddSqfCoprimeSeries_eq hD hs₂]
  dsimp only [F]
  rw [regL_modOne_eq_of_ne_one hs₂_ne, regL_modOne_eq_of_ne_one h2s₂_ne, Finset.prod_inv_distrib]
  field_simp [sub_ne_zero.mpr hs₂_ne, sub_ne_zero.mpr h2s₂_ne, hζ₂_ne, hprod_ne]

private lemma countQuadCongruence_one_zero (m n : ℕ) (hm : 0 < m) :
    countQuadCongruence 1 0 m n = if m ∣ n then m else 0 := by
  have _ : NeZero m := ⟨hm.ne'⟩
  rw [countQuadCongruence_def, Int.natAbs_one, mul_one]
  simp only [Int.cast_zero, zero_mul]
  by_cases hd : m ∣ n
  · have hz : -(n : ZMod m) = 0 := by rw [neg_eq_zero, ZMod.natCast_eq_zero_iff]; exact hd
    rw [ite_eq_left hd]
    have heq : Nat.card { x : ZMod m // (0 : ZMod m) = -(n : ZMod m) } = Nat.card (ZMod m) :=
      Nat.card_congr ⟨fun x ↦ x.1, fun x ↦ ⟨x, hz.symm⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [heq, Nat.card_eq_fintype_card, ZMod.card]
  · have hz : (0 : ZMod m) ≠ -(n : ZMod m) := by
      intro h
      exact hd ((ZMod.natCast_eq_zero_iff n m).mp (neg_eq_zero.mp h.symm))
    rw [ite_eq_right hd]
    let _ : IsEmpty { x : ZMod m // (0 : ZMod m) = -(n : ZMod m) } := ⟨fun x ↦ hz x.2⟩
    exact Nat.card_of_isEmpty

private lemma zetaTwoVar_one_zero_inner {s₁ s₂ : ℂ} (m : { m : ℕ // 0 < m }) :
    (∑' n : { n : ℕ // 0 < n ∧ Odd n ∧ Squarefree n },
        (countQuadCongruence 1 0 m.1 n.1 : ℂ) / ((m.1 : ℂ) ^ s₁ * (n.1 : ℂ) ^ s₂)) =
      if Odd m.1 ∧ Squarefree m.1 then
        (m.1 : ℂ) ^ (1 - s₁ - s₂) * oddSqfCoprimeSeries m.1 s₂
      else 0 := by
  have hm_ne : (m.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.2.ne'
  by_cases hm_os : Odd m.1 ∧ Squarefree m.1
  · rw [ite_eq_left hm_os]
    have hterm : ∀ n : { n : ℕ // 0 < n ∧ Odd n ∧ Squarefree n },
        (countQuadCongruence 1 0 m.1 n.1 : ℂ) / ((m.1 : ℂ) ^ s₁ * (n.1 : ℂ) ^ s₂) =
          if m.1 ∣ n.1 then (m.1 : ℂ) / ((m.1 : ℂ) ^ s₁ * (n.1 : ℂ) ^ s₂) else 0 := fun n ↦ by
      rw [countQuadCongruence_one_zero m.1 n.1 m.2]
      split_ifs <;> simp
    rw [tsum_congr hterm]
    let B := { k : ℕ // 0 < k ∧ Odd k ∧ Squarefree k ∧ Nat.Coprime k m.1 }
    have hsum_eq : (∑' n : { n : ℕ // 0 < n ∧ Odd n ∧ Squarefree n },
          if m.1 ∣ n.1 then (m.1 : ℂ) / ((m.1 : ℂ) ^ s₁ * (n.1 : ℂ) ^ s₂) else 0) =
        ∑' k : B, (m.1 : ℂ) / ((m.1 : ℂ) ^ s₁ * ((m.1 * k.1 : ℕ) : ℂ) ^ s₂) := by
      refine (tsum_subtype_ite_equiv (fun n : { n : ℕ // 0 < n ∧ Odd n ∧ Squarefree n } ↦ m.1 ∣ n.1)
        (fun n ↦ (m.1 : ℂ) / ((m.1 : ℂ) ^ s₁ * (n : ℂ) ^ s₂)) Subtype.val
        (fun k : B ↦ m.1 * k.1)
        (fun k : B ↦ ⟨m.1 * k.1, Nat.mul_pos m.2 k.2.1, hm_os.1.mul k.2.2.1,
          Nat.squarefree_mul_iff.mpr ⟨k.2.2.2.2.symm, hm_os.2, k.2.2.2.1⟩⟩)
        (fun n hn ↦
          have hmul_eq : m.1 * (n.1 / m.1) = n.1 := Nat.mul_div_cancel' hn
          have hodd_mul : Odd (m.1 * (n.1 / m.1)) := by rw [hmul_eq]; exact n.2.2.1
          have hsq_mul : Squarefree (m.1 * (n.1 / m.1)) := by rw [hmul_eq]; exact n.2.2.2
          ⟨n.1 / m.1, Nat.div_pos (Nat.le_of_dvd n.2.1 hn) m.2,
            (Nat.odd_mul.mp hodd_mul).2, (Nat.squarefree_mul_iff.mp hsq_mul).2.2,
            (Nat.squarefree_mul_iff.mp hsq_mul).1.symm⟩)
        (fun k ↦ dvd_mul_right m.1 k.1)
        (fun k ↦ Subtype.ext (Nat.mul_div_cancel_left k.1 m.2))
        (fun n hn ↦ Subtype.ext (Nat.mul_div_cancel' hn))
        (fun _ ↦ rfl)).symm
    rw [hsum_eq]
    have hfac : ∀ k : B, (m.1 : ℂ) / ((m.1 : ℂ) ^ s₁ * ((m.1 * k.1 : ℕ) : ℂ) ^ s₂) =
        (m.1 : ℂ) ^ (1 - s₁ - s₂) * (k.1 : ℂ) ^ (-s₂) := fun k ↦ by
      have hmk : ((m.1 * k.1 : ℕ) : ℂ) ^ s₂ = (m.1 : ℂ) ^ s₂ * (k.1 : ℂ) ^ s₂ := by
        rw [Nat.cast_mul, ← Complex.ofReal_natCast m.1, ← Complex.ofReal_natCast k.1,
          Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg m.1) (Nat.cast_nonneg k.1),
          Complex.ofReal_natCast, Complex.ofReal_natCast]
      rw [hmk, Complex.cpow_neg, sub_sub, Complex.cpow_sub _ _ hm_ne, Complex.cpow_one,
        Complex.cpow_add _ _ hm_ne]
      ring
    rw [tsum_congr hfac, tsum_mul_left, ← oddSqfCoprimeSeries_def]
  · rw [ite_eq_right hm_os]
    have hzero : ∀ n : { n : ℕ // 0 < n ∧ Odd n ∧ Squarefree n },
        (countQuadCongruence 1 0 m.1 n.1 : ℂ) / ((m.1 : ℂ) ^ s₁ * (n.1 : ℂ) ^ s₂) = 0 :=
      fun n ↦ by
        have hnd : ¬ m.1 ∣ n.1 := fun hd ↦ hm_os
          ⟨(Nat.odd_mul.mp (Nat.mul_div_cancel' hd ▸ n.2.2.1)).1,
            n.2.2.2.squarefree_of_dvd hd⟩
        rw [countQuadCongruence_one_zero m.1 n.1 m.2, ite_eq_right hnd]
        simp
    simp [hzero]

private lemma zetaTwoVar_one_zero_eq {s₁ s₂ : ℂ} (hs₁ : 1 < s₁.re) (hs₂ : 1 < s₂.re) :
    zetaTwoVar 1 0 s₁ s₂ =
      (riemannZeta s₂ / riemannZeta (2 * s₂)) *
        ∑' m : { m : ℕ // 0 < m ∧ Odd m ∧ Squarefree m },
          (m.1 : ℂ) ^ (1 - s₁ - s₂) *
            ∏ p ∈ (2 * m.1).primeFactors, (1 + (p : ℂ) ^ (-s₂))⁻¹ := by
  rw [zetaTwoVar_eq_tsum_tsum_countQuadCongruence one_pos isCoprime_one_left hs₁ hs₂]
  simp_rw [zetaTwoVar_one_zero_inner]
  have h1 := tsum_subtype_ite_equiv (fun m : { m : ℕ // 0 < m } ↦ Odd m.1 ∧ Squarefree m.1)
    (fun m ↦ (m : ℂ) ^ (1 - s₁ - s₂) * oddSqfCoprimeSeries m s₂) Subtype.val Subtype.val
    (fun m : { m : ℕ // 0 < m ∧ Odd m ∧ Squarefree m } ↦ ⟨m.1, m.2.1⟩)
    (fun m hm ↦ ⟨m.1, m.2, hm.1, hm.2⟩) (fun m ↦ m.2.2) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ ↦ rfl)
  rw [← h1]
  have hterm : ∀ m : { m : ℕ // 0 < m ∧ Odd m ∧ Squarefree m },
      (m.1 : ℂ) ^ (1 - s₁ - s₂) * oddSqfCoprimeSeries m.1 s₂ =
        (riemannZeta s₂ / riemannZeta (2 * s₂)) *
          ((m.1 : ℂ) ^ (1 - s₁ - s₂) *
            ∏ p ∈ (2 * m.1).primeFactors, (1 + (p : ℂ) ^ (-s₂))⁻¹) := fun m ↦ by
    rw [oddSqfCoprimeSeries_eq m.2.1 hs₂]
    ring
  rw [tsum_congr hterm, tsum_mul_left]

private lemma isOpen_one_zero_domain :
    IsOpen { p : ℂ × ℂ | 0 < p.2.re ∧ 2 < p.1.re + p.2.re } :=
  (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_snd)).inter
    (isOpen_lt continuous_const ((Complex.continuous_re.comp continuous_fst).add
      (Complex.continuous_re.comp continuous_snd)))

private lemma isConnected_one_zero_domain :
    IsConnected { p : ℂ × ℂ | 0 < p.2.re ∧ 2 < p.1.re + p.2.re } := by
  have hne : ({ p : ℂ × ℂ | 0 < p.2.re ∧ 2 < p.1.re + p.2.re }).Nonempty :=
    ⟨(2, 2), by norm_num⟩
  have hconv : Convex ℝ { p : ℂ × ℂ | 0 < p.2.re ∧ 2 < p.1.re + p.2.re } := by
    intro x hx y hy u v hu hv huv
    rcases lt_or_eq_of_le hu with hu' | rfl
    · constructor
      · change 0 < (u • x.2 + v • y.2).re
        simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
        nlinarith [hx.1, hy.1]
      · change 2 < (u • x.1 + v • y.1).re + (u • x.2 + v • y.2).re
        simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
        have h1 : u * 2 < u * (x.1.re + x.2.re) := mul_lt_mul_of_pos_left hx.2 hu'
        have h2 : v * 2 ≤ v * (y.1.re + y.2.re) := mul_le_mul_of_nonneg_left hy.2.le hv
        linarith [show u * 2 + v * 2 = 2 by linear_combination 2 * huv]
    · have hv1 : v = 1 := by linarith
      subst hv1
      simpa using hy
  exact hconv.isConnected hne

private lemma zetaMeroDomain_subset_one_zero_domain :
    zetaMeroDomain ⊆ { p : ℂ × ℂ | 0 < p.2.re ∧ 2 < p.1.re + p.2.re } := by
  intro p hp
  rcases mem_zetaMeroDomain.mp hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    exact ⟨by linarith, by linarith⟩

private lemma analyticOnNhd_one_zero_series :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦
      ∑' m : { m : ℕ // 0 < m ∧ Odd m ∧ Squarefree m },
        (m.1 : ℂ) ^ (1 - p.1 - p.2) *
          ∏ q ∈ (2 * m.1).primeFactors, (1 + (q : ℂ) ^ (-p.2))⁻¹)
      { p : ℂ × ℂ | 0 < p.2.re ∧ 2 < p.1.re + p.2.re } := by
  intro p₀ hp₀
  let ε : ℝ := (p₀.1.re + p₀.2.re - 2) / 4
  have hε : 0 < ε := by dsimp [ε]; linarith [hp₀.2]
  let δ : ℝ := p₀.2.re / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith [hp₀.1]
  let r : ℝ := min δ ε
  have hr : 0 < r := lt_min hδ hε
  let r₂ : ℝ := 2 ^ (-δ)
  have hr₂_lt : r₂ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  let K : ℝ := (1 - r₂)⁻¹
  have hK : 1 ≤ K := (one_le_inv₀ (by linarith)).mpr
    (by linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-δ)])
  obtain ⟨A_K, hA_K, hpow_le⟩ := TauCeti.exists_pow_card_primeFactors_le_mul_rpow hK hε
  let C_tot : ℝ := A_K * (2 : ℝ) ^ ε
  let term : { m : ℕ // 0 < m ∧ Odd m ∧ Squarefree m } → ℂ × ℂ → ℂ := fun m p ↦
    (m.1 : ℂ) ^ (1 - p.1 - p.2) * ∏ q ∈ (2 * m.1).primeFactors, (1 + (q : ℂ) ^ (-p.2))⁻¹
  let u : { m : ℕ // 0 < m ∧ Odd m ∧ Squarefree m } → ℝ := fun m ↦ C_tot * (m.1 : ℝ) ^ (-1 - ε)
  have hu : Summable u :=
    ((Real.summable_nat_rpow.mpr (by linarith : -1 - ε < -1)).comp_injective
      Subtype.val_injective).mul_left C_tot
  have hp_ball_re : ∀ p ∈ Metric.ball p₀ r, δ ≤ p.2.re ∧ 2 + 2 * ε ≤ p.1.re + p.2.re :=
    fun p hp ↦ by
      have hd1 : ‖p.1 - p₀.1‖ ≤ ε := by
        rw [← dist_eq_norm]
        exact (dist_fst_le_of_mem_ball hp).trans (min_le_right _ _)
      have hd2e : ‖p.2 - p₀.2‖ ≤ ε := by
        rw [← dist_eq_norm]
        exact (dist_snd_le_of_mem_ball hp).trans (min_le_right _ _)
      have hd2d : ‖p.2 - p₀.2‖ ≤ δ := by
        rw [← dist_eq_norm]
        exact (dist_snd_le_of_mem_ball hp).trans (min_le_left _ _)
      have h1 := (abs_le.mp (Complex.abs_re_le_norm (p.1 - p₀.1))).1
      have h2 := (abs_le.mp (Complex.abs_re_le_norm (p.2 - p₀.2))).1
      simp only [Complex.sub_re] at h1 h2
      dsimp [ε, δ] at hd1 hd2e hd2d ⊢
      exact ⟨by linarith, by linarith⟩
  have hbound : ∀ (m : { m : ℕ // 0 < m ∧ Odd m ∧ Squarefree m }) (p : ℂ × ℂ),
      p ∈ Metric.ball p₀ r → ‖term m p‖ ≤ u m := fun m p hp ↦ by
    obtain ⟨hp₂, hp₁₂⟩ := hp_ball_re p hp
    have hm_pos : (0 : ℝ) < (m.1 : ℝ) := by exact_mod_cast m.2.1
    have hm_one : (1 : ℝ) ≤ (m.1 : ℝ) := by exact_mod_cast m.2.1
    have hre_le : (1 - p.1 - p.2).re ≤ -1 - 2 * ε := by
      simp only [Complex.sub_re, Complex.one_re]; linarith
    have hm_pow : ‖(m.1 : ℂ) ^ (1 - p.1 - p.2)‖ ≤ (m.1 : ℝ) ^ (-1 - 2 * ε) := by
      rw [Complex.norm_natCast_cpow_of_pos m.2.1]
      exact Real.rpow_le_rpow_of_exponent_le hm_one hre_le
    have hq_le : ∀ q ∈ (2 * m.1).primeFactors, ‖(1 + (q : ℂ) ^ (-p.2))⁻¹‖ ≤ K := fun q hq ↦ by
      have hq_p := Nat.prime_of_mem_primeFactors hq
      have hqn : ‖(q : ℂ) ^ (-p.2)‖ ≤ r₂ := by
        rw [Complex.norm_natCast_cpow_of_pos hq_p.pos, Complex.neg_re]
        calc (q : ℝ) ^ (-p.2.re) ≤ (q : ℝ) ^ (-δ) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq_p.one_lt.le) (by linarith)
          _ ≤ (2 : ℝ) ^ (-δ) :=
              Real.rpow_le_rpow_of_nonpos
                (by norm_num) (by exact_mod_cast hq_p.two_le) (by linarith)
      have hlo : 1 - r₂ ≤ ‖1 + (q : ℂ) ^ (-p.2)‖ := by
        have hsub := norm_sub_norm_le (1 : ℂ) (-(q : ℂ) ^ (-p.2))
        simp only [sub_neg_eq_add, norm_one, norm_neg] at hsub
        linarith
      rw [norm_inv]
      exact inv_anti₀ (by linarith) hlo
    have hprod_le : ‖∏ q ∈ (2 * m.1).primeFactors, (1 + (q : ℂ) ^ (-p.2))⁻¹‖ ≤
        A_K * (2 : ℝ) ^ ε * (m.1 : ℝ) ^ ε := by
      have hp1 : ‖∏ q ∈ (2 * m.1).primeFactors, (1 + (q : ℂ) ^ (-p.2))⁻¹‖ ≤
          K ^ (2 * m.1).primeFactors.card := by
        rw [norm_prod]
        calc ∏ q ∈ (2 * m.1).primeFactors, ‖(1 + (q : ℂ) ^ (-p.2))⁻¹‖
            ≤ ∏ _ ∈ (2 * m.1).primeFactors, K :=
              Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) hq_le
          _ = K ^ (2 * m.1).primeFactors.card := by rw [Finset.prod_const]
      have hp2 := hpow_le (2 * m.1) (Nat.mul_pos (by decide) m.2.1).ne'
      have h2m : ((2 * m.1 : ℕ) : ℝ) ^ ε = (2 : ℝ) ^ ε * (m.1 : ℝ) ^ ε := by
        push_cast
        exact Real.mul_rpow (by norm_num) hm_pos.le
      calc ‖∏ q ∈ (2 * m.1).primeFactors, (1 + (q : ℂ) ^ (-p.2))⁻¹‖
          ≤ K ^ (2 * m.1).primeFactors.card := hp1
        _ ≤ A_K * ((2 * m.1 : ℕ) : ℝ) ^ ε := hp2
        _ = A_K * (2 : ℝ) ^ ε * (m.1 : ℝ) ^ ε := by rw [h2m]; ring
    dsimp only [term, u]
    rw [norm_mul]
    calc ‖(m.1 : ℂ) ^ (1 - p.1 - p.2)‖ *
          ‖∏ q ∈ (2 * m.1).primeFactors, (1 + (q : ℂ) ^ (-p.2))⁻¹‖
        ≤ (m.1 : ℝ) ^ (-1 - 2 * ε) * (A_K * (2 : ℝ) ^ ε * (m.1 : ℝ) ^ ε) :=
          mul_le_mul hm_pow hprod_le (norm_nonneg _) (Real.rpow_nonneg hm_pos.le _)
      _ = C_tot * ((m.1 : ℝ) ^ (-1 - 2 * ε) * (m.1 : ℝ) ^ ε) := by dsimp [C_tot]; ring
      _ = C_tot * (m.1 : ℝ) ^ (-1 - ε) := by rw [← Real.rpow_add hm_pos]; ring_nf
  have hdiff_term : ∀ m : { m : ℕ // 0 < m ∧ Odd m ∧ Squarefree m },
      DifferentiableOn ℂ (term m) (Metric.ball p₀ r) := fun m ↦ by
    have hm_ne : (m.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.2.1.ne'
    have h1 : DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ (m.1 : ℂ) ^ (1 - p.1 - p.2))
        (Metric.ball p₀ r) :=
      (((differentiable_const 1).sub differentiable_fst).sub differentiable_snd).const_cpow
        (Or.inl hm_ne) |>.differentiableOn
    have h2 : DifferentiableOn ℂ
        (fun p : ℂ × ℂ ↦ ∏ q ∈ (2 * m.1).primeFactors, (1 + (q : ℂ) ^ (-p.2))⁻¹)
        (Metric.ball p₀ r) := by
      refine differentiableOn_finset_prod _ _ fun q hq ↦ ?_
      have hq_p := Nat.prime_of_mem_primeFactors hq
      have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq_p.ne_zero
      have hadd : DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ 1 + (q : ℂ) ^ (-p.2))
          (Metric.ball p₀ r) :=
        ((differentiable_const 1).add (differentiable_snd.neg.const_cpow
          (Or.inl hq_ne))).differentiableOn
      exact hadd.inv fun p hp ↦
        one_add_prime_cpow_neg_ne_zero hq_p (hδ.trans_le (hp_ball_re p hp).1)
    exact h1.mul h2
  have hunif : TendstoUniformlyOn
      (fun (s : Finset { m : ℕ // 0 < m ∧ Odd m ∧ Squarefree m }) (p : ℂ × ℂ) ↦
        ∑ m ∈ s, term m p)
      (fun p : ℂ × ℂ ↦ ∑' m : { m : ℕ // 0 < m ∧ Odd m ∧ Squarefree m }, term m p)
      atTop (Metric.ball p₀ r) :=
    tendstoUniformlyOn_tsum hu hbound
  have hdiff_fin : ∀ s : Finset { m : ℕ // 0 < m ∧ Odd m ∧ Squarefree m },
      DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ ∑ m ∈ s, term m p) (Metric.ball p₀ r) := fun s ↦
    DifferentiableOn.fun_sum fun m _ ↦ hdiff_term m
  exact ((hunif.differentiableOn (Eventually.of_forall hdiff_fin)
    Metric.isOpen_ball).analyticOnNhd_of_finiteDimensional Metric.isOpen_ball) p₀
    (Metric.mem_ball_self hr)

/-- Meromorphic continuation of `zetaTwoVar 1 0` (`B = 0`) to `zetaMeroDomain`. -/
theorem exists_meromorphic_zetaTwoVar_one_zero :
    ∃ F : ℂ × ℂ → ℂ, IsMeromorphicOn F zetaMeroDomain ∧
      ∀ s₁ s₂ : ℂ, 1 < s₁.re → 1 < s₂.re → F (s₁, s₂) = zetaTwoVar 1 0 s₁ s₂ := by
  let V : Set (ℂ × ℂ) := { p : ℂ × ℂ | 0 < p.2.re ∧ 2 < p.1.re + p.2.re }
  let S : ℂ × ℂ → ℂ := fun p ↦
    ∑' m : { m : ℕ // 0 < m ∧ Odd m ∧ Squarefree m },
      (m.1 : ℂ) ^ (1 - p.1 - p.2) * ∏ q ∈ (2 * m.1).primeFactors, (1 + (q : ℂ) ^ (-p.2))⁻¹
  let F : ℂ × ℂ → ℂ := fun p ↦
    ((2 * p.2 - 1) * regL (1 : DirichletCharacter ℂ 1) p.2 * S p) /
      ((p.2 - 1) * regL (1 : DirichletCharacter ℂ 1) (2 * p.2))
  have hg_diff : Differentiable ℂ (fun p : ℂ × ℂ ↦
      (2 * p.2 - 1) * regL (1 : DirichletCharacter ℂ 1) p.2) :=
    (((differentiable_const 2).fun_mul differentiable_snd).sub
      (differentiable_const 1)).fun_mul ((differentiable_regL _).comp differentiable_snd)
  have hg : AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦
      (2 * p.2 - 1) * regL (1 : DirichletCharacter ℂ 1) p.2 * S p) V :=
    (hg_diff.differentiableOn.analyticOnNhd_of_finiteDimensional
      isOpen_one_zero_domain).mul analyticOnNhd_one_zero_series
  have hh_diff : Differentiable ℂ (fun p : ℂ × ℂ ↦
      (p.2 - 1) * regL (1 : DirichletCharacter ℂ 1) (2 * p.2)) :=
    (differentiable_snd.sub (differentiable_const 1)).fun_mul
      ((differentiable_regL _).comp ((differentiable_const 2).fun_mul differentiable_snd))
  have hh : AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦
      (p.2 - 1) * regL (1 : DirichletCharacter ℂ 1) (2 * p.2)) V :=
    hh_diff.differentiableOn.analyticOnNhd_of_finiteDimensional isOpen_one_zero_domain
  have hne : ((2 : ℂ) - 1) * regL (1 : DirichletCharacter ℂ 1) (2 * (2 : ℂ)) ≠ 0 :=
    mul_ne_zero (by norm_num) (regL_ne_zero_of_one_lt_re _ (by norm_num))
  have hmV : IsMeromorphicOn F V :=
    isMeromorphicOn_of_quotient isOpen_one_zero_domain isConnected_one_zero_domain hg hh
      ⟨(2, 2), ⟨by norm_num, by norm_num⟩, hne⟩
  refine ⟨F, hmV.mono isOpen_zetaMeroDomain zetaMeroDomain_subset_one_zero_domain,
    fun s₁ s₂ hs₁ hs₂ ↦ ?_⟩
  have hs₂_ne : s₂ ≠ 1 := ne_one_of_one_lt_re hs₂
  have h2s₂_re : 1 < (2 * s₂).re := by simp; linarith
  have h2s₂_ne : 2 * s₂ ≠ 1 := ne_one_of_one_lt_re h2s₂_re
  have hζ₂_ne : riemannZeta (2 * s₂) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re h2s₂_re
  rw [zetaTwoVar_one_zero_eq hs₁ hs₂]
  dsimp only [F, S]
  rw [regL_modOne_eq_of_ne_one hs₂_ne, regL_modOne_eq_of_ne_one h2s₂_ne]
  field_simp [sub_ne_zero.mpr hs₂_ne, sub_ne_zero.mpr h2s₂_ne, hζ₂_ne]

end Papers.arxiv_2309_05861
