module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Bedert, "On the zeros of
   reciprocal Littlewood polynomials", arXiv:2312.04454, https://arxiv.org/abs/2312.04454v1, DOI:
   https://doi.org/10.4064/aa231207-20-4. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_04454.BlockDecomp
public import PaperLib.Analysis.Polynomial.FejerRiesz
public import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Cast.Order

/-!
# Fejér–Riesz Sign-Change Criterion and Rational Case (Corollary 2)

Formalization of Corollary 2 (`cor1`, `main.tex:262-264`) via the Fejér–Riesz factorization theorem,
together with the rational-frequency case `signchange_of_rat_case` used in Lemma 3 (`signchange`)
of Benjamin Bedert, *"On the zeros of reciprocal Littlewood polynomials"* (`arXiv:2312.04454v1`),
proved under standard Lean axioms.

## Main declarations

- `cor1`: Fejér–Riesz sign-change criterion for real-valued trigonometric polynomials.
- `norm_sum_eUnit_nat_le`, `eUnit_ne_one_of_forall_ne_int`, `re_add_conj_abs_le`,
  `real_trig_re_abs_le`, `re_add_conj_mul_sum_eUnit_le`, `add_conj_eq_re`: trigonometric bounds.
- `signchange_of_rat_case`: Case 1 of Lemma 3 (`main.tex:281-285`) reducing to `cor1` on `w₁`
  plus bounded exponential sums on irrational frequencies `w₂`.
-/

namespace Papers.arxiv_2312_04454

open scoped BigOperators
open Polynomial Complex Real Set Finset Filter

public section

/-- Corollary 2 (`main.tex:262-264`): a real-valued trigonometric polynomial of degree `N ≥ 1`
satisfying `2 * ‖c N‖ > ‖c 0‖`, or `2 * ‖c N‖ = ‖c 0‖` with some nonzero middle coefficient `c n`
(`1 ≤ n ≤ N - 1`), changes sign on `ℝ`. -/
theorem cor1 {N : ℕ} (hN : 1 ≤ N) {c : ℤ → ℂ}
    (him : ∀ t : ℝ, (Polynomial.unitCircleTrigSum N c t).im = 0)
    (hcond : 2 * ‖c (N : ℤ)‖ > ‖c 0‖ ∨
      (2 * ‖c (N : ℤ)‖ = ‖c 0‖ ∧ ∃ n ∈ Finset.Icc 1 (N - 1), c (n : ℤ) ≠ 0)) :
    ∃ θ₁ θ₂ : ℝ,
      (Polynomial.unitCircleTrigSum N c θ₁).re < 0 ∧
      0 < (Polynomial.unitCircleTrigSum N c θ₂).re := by
  have hcontra : ∀ (d : ℤ → ℂ),
      (∀ t : ℝ, (Polynomial.unitCircleTrigSum N d t).im = 0) →
      (∀ t : ℝ, 0 ≤ (Polynomial.unitCircleTrigSum N d t).re) →
      (2 * ‖d (N : ℤ)‖ > ‖d 0‖ ∨
        (2 * ‖d (N : ℤ)‖ = ‖d 0‖ ∧ ∃ n ∈ Finset.Icc 1 (N - 1), d (n : ℤ) ≠ 0)) → False := by
    intro d hd_im hd_nonneg hd_cond
    obtain ⟨p, _, _, hp_pos, _⟩ := Polynomial.exists_trig_fejerRiesz_factorization hd_im hd_nonneg
    have hd0 : d 0 = ∑ j ∈ Finset.range (N + 1), ((‖p.coeff j‖ ^ 2 : ℝ) : ℂ) := by
      simpa only [Nat.cast_zero, Nat.sub_zero, add_zero, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.ofReal_pow] using hp_pos 0 (Nat.zero_le N)
    have hnorm0 : ‖d 0‖ = ∑ j ∈ Finset.range (N + 1), ‖p.coeff j‖ ^ 2 := by
      rw [hd0, ← Complex.ofReal_sum, Complex.norm_real,
        Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    have hnormN : ‖d (N : ℤ)‖ = ‖p.coeff N‖ * ‖p.coeff 0‖ := by
      have hdN : d (N : ℤ) = p.coeff N * starRingEnd ℂ (p.coeff 0) := by
        simpa only [Nat.sub_self, Finset.range_one, Finset.sum_singleton, zero_add] using
          hp_pos N le_rfl
      rw [hdN, norm_mul, RCLike.norm_conj]
    have hsplit : ∑ j ∈ Finset.range (N + 1), ‖p.coeff j‖ ^ 2 =
        ‖p.coeff 0‖ ^ 2 + ‖p.coeff N‖ ^ 2 + ∑ j ∈ Finset.Icc 1 (N - 1), ‖p.coeff j‖ ^ 2 := by
      conv_lhs =>
        rw [Finset.sum_range_succ]; arg 1
        rw [show N = (N - 1) + 1 by omega, Finset.sum_range_succ']
      have hIcc : ∑ x ∈ Finset.range (N - 1), ‖p.coeff (x + 1)‖ ^ 2 =
          ∑ j ∈ Finset.Icc 1 (N - 1), ‖p.coeff j‖ ^ 2 :=
        Finset.sum_bij (fun x _ ↦ x + 1)
          (fun x hx ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hx; omega⟩)
          (fun _ _ _ _ h ↦ by omega)
          (fun j hj ↦ ⟨j - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hj; omega),
            by rw [Finset.mem_Icc] at hj; omega⟩) (fun _ _ ↦ rfl)
      rw [hIcc]; ring
    have hmid_nn : 0 ≤ ∑ j ∈ Finset.Icc 1 (N - 1), ‖p.coeff j‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hamgm : 2 * ‖d (N : ℤ)‖ ≤ ‖d 0‖ := by
      rw [hnormN, hnorm0, hsplit]; nlinarith [sq_nonneg (‖p.coeff N‖ - ‖p.coeff 0‖)]
    rcases hd_cond with hgt | ⟨heq, n, hn_Icc, hdn_ne⟩
    · linarith
    · have hmid0 : ∑ j ∈ Finset.Icc 1 (N - 1), ‖p.coeff j‖ ^ 2 = 0 := by
        rw [hnormN, hnorm0, hsplit] at heq; nlinarith [sq_nonneg (‖p.coeff N‖ - ‖p.coeff 0‖)]
      have hp_mid : ∀ j ∈ Finset.Icc 1 (N - 1), p.coeff j = 0 := fun j hj ↦
        norm_eq_zero.mp (sq_eq_zero_iff.mp
          ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hmid0 j hj))
      rcases Finset.mem_Icc.mp hn_Icc with ⟨hn1, hnN⟩
      exact hdn_ne (by
        rw [hp_pos n (by omega)]
        refine Finset.sum_eq_zero fun j hj ↦ ?_; rw [Finset.mem_range] at hj
        by_cases hj0 : j = 0
        · subst hj0; rw [zero_add, hp_mid n hn_Icc, zero_mul]
        · rw [hp_mid j (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), map_zero, mul_zero])
  have hex1 : ∃ θ₁ : ℝ, (Polynomial.unitCircleTrigSum N c θ₁).re < 0 := by
    by_contra! hnonneg; exact hcontra c him hnonneg hcond
  have hex2 : ∃ θ₂ : ℝ, 0 < (Polynomial.unitCircleTrigSum N c θ₂).re := by
    by_contra! hnonpos
    have hneg_sum : ∀ t : ℝ, Polynomial.unitCircleTrigSum N (fun n ↦ -c n) t =
        -Polynomial.unitCircleTrigSum N c t := fun t ↦ by
      simp only [Polynomial.unitCircleTrigSum_apply, neg_mul, Finset.sum_neg_distrib]
    refine hcontra (fun n ↦ -c n)
      (fun t ↦ by rw [hneg_sum t, Complex.neg_im, him t, neg_zero])
      (fun t ↦ by rw [hneg_sum t, Complex.neg_re]; linarith [hnonpos t]) ?_
    simpa only [norm_neg, neg_ne_zero] using hcond
  rcases hex1 with ⟨θ₁, h₁⟩; rcases hex2 with ⟨θ₂, h₂⟩; exact ⟨θ₁, θ₂, h₁, h₂⟩

/-- Geometric-series uniform bound `‖∑_{m < n} e(m α)‖ ≤ 2 / ‖e(α) - 1‖` when `e(α) ≠ 1`. -/
theorem norm_sum_eUnit_nat_le {α : ℝ} (hα : eUnit α ≠ 1) (n : ℕ) :
    ‖∑ m ∈ Finset.range n, eUnit ((m : ℝ) * α)‖ ≤ 2 / ‖eUnit α - 1‖ := by
  have hpow : ∀ m : ℕ, eUnit ((m : ℝ) * α) = eUnit α ^ m := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.cast_succ, add_mul, one_mul, eUnit_add, ih, pow_succ]
  simp_rw [hpow]
  have hmul : ‖∑ m ∈ Finset.range n, eUnit α ^ m‖ * ‖eUnit α - 1‖ ≤ 2 := by
    rw [← norm_mul, geom_sum_mul]
    exact (norm_sub_le _ _).trans (by rw [norm_pow, norm_eUnit, one_pow, norm_one]; norm_num)
  exact (le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hα))).mpr hmul

/-- Non-integrality implies `e(α) ≠ 1`. -/
theorem eUnit_ne_one_of_forall_ne_int {α : ℝ} (h : ∀ k : ℤ, α ≠ (k : ℝ)) : eUnit α ≠ 1 := by
  intro h1; rw [eUnit_apply, Complex.exp_eq_one_iff] at h1; rcases h1 with ⟨k, hk⟩
  have him := congrArg Complex.im hk
  rw [show 2 * (Real.pi : ℂ) * (α : ℂ) * Complex.I = ((2 * Real.pi * α : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.mul_I_im, Complex.ofReal_re,
    show (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
      (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.mul_I_im, Complex.ofReal_re] at him
  exact h k (mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) (by linarith))

/-- Triangle bound `|(z + star z).re| ≤ 2 ‖z‖`. -/
theorem re_add_conj_abs_le (z : ℂ) : |(z + starRingEnd ℂ z).re| ≤ 2 * ‖z‖ := by
  rw [Complex.add_re, Complex.conj_re, show z.re + z.re = 2 * z.re by ring, abs_mul,
    abs_of_pos two_pos]
  exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm z) two_pos.le

/-- Pointwise bound `|(a e(x) + star a e(-x)).re| ≤ 2 ‖a‖`. -/
theorem real_trig_re_abs_le (a : ℂ) (x : ℝ) :
    |(a * eUnit x + starRingEnd ℂ a * eUnit (-x)).re| ≤ 2 * ‖a‖ := by
  have hc : starRingEnd ℂ (a * eUnit x) = starRingEnd ℂ a * eUnit (-x) := by
    rw [map_mul, ← eUnit_neg]
  rw [← hc]; exact (re_add_conj_abs_le _).trans (by rw [norm_mul, norm_eUnit, mul_one])

/-- Uniform bound for sums over non-integer geometric progressions of `(b e + star b e(-·)).re`. -/
theorem re_add_conj_mul_sum_eUnit_le {ι : Type*} (S : Finset ι)
    (b : ι → ℂ) (γ : ι → ℝ) (hγ : ∀ j ∈ S, eUnit (γ j) ≠ 1) (n : ℕ) :
    |∑ j ∈ S, (b j * ∑ m ∈ Finset.range n, eUnit ((m : ℝ) * γ j) +
      starRingEnd ℂ (b j) * ∑ m ∈ Finset.range n, eUnit (-((m : ℝ) * γ j))).re| ≤
      ∑ j ∈ S, 2 * ‖b j‖ * (2 / ‖eUnit (γ j) - 1‖) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
  have hc : starRingEnd ℂ (b j * ∑ m ∈ Finset.range n, eUnit ((m : ℝ) * γ j)) =
      starRingEnd ℂ (b j) * ∑ m ∈ Finset.range n, eUnit (-((m : ℝ) * γ j)) := by
    rw [map_mul, map_sum]; congr 1; exact Finset.sum_congr rfl fun m _ ↦ (eUnit_neg _).symm
  rw [← hc]; refine (re_add_conj_abs_le _).trans ?_; rw [norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (norm_sum_eUnit_nat_le (hγ j hj) n) (norm_nonneg _)) two_pos.le

/-- Identity `z + star z = ((z + star z).re : ℂ)`. -/
theorem add_conj_eq_re (z : ℂ) :
    z + starRingEnd ℂ z = ((z + starRingEnd ℂ z).re : ℂ) :=
  Complex.ext rfl (by simp [Complex.add_im, Complex.conj_im])

/-- Rational-frequency case of Lemma 3 (`main.tex:281-285`): when the rational-frequency part
satisfies `2 ‖a last‖ > |a₀|` or (`2 ‖a last‖ = |a₀|` and some rational `j ≠ last` has `a j ≠ 0`),
averaging along integer multiples of the common period `p` gives infinite sign changes. -/
theorem signchange_of_rat_case {l : ℕ} (a₀ : ℝ) (a : Fin l → ℂ) (ρ : Fin l → ℝ)
    (hρ_mono : StrictMono ρ) (hρ_pos : ∀ j, 0 < ρ j)
    (last : Fin l) (hρ_last : ρ last = 1) (hlast_ge : ∀ j : Fin l, j ≤ last)
    (Qset Iset : Finset (Fin l))
    (hQset : ∀ j, j ∈ Qset ↔ ¬ Irrational (ρ j))
    (hIset : ∀ j, j ∈ Iset ↔ Irrational (ρ j))
    (hlast_Q : last ∈ Qset)
    (hcase1 : 2 * ‖a last‖ > |a₀| ∨
      (2 * ‖a last‖ = |a₀| ∧ ∃ j ∈ Qset, j ≠ last ∧ a j ≠ 0)) :
    let H : ℝ → ℝ := fun u ↦
      a₀ + ∑ j : Fin l, (a j * eUnit (ρ j * u) + starRingEnd ℂ (a j) * eUnit (-ρ j * u)).re
    ∃ η : ℝ, 0 < η ∧ ∀ M : ℝ, ∃ u₁ u₂ : ℝ, M < u₁ ∧ M < u₂ ∧ η ≤ H u₁ ∧ H u₂ ≤ -η := by
  classical
  intro H
  have hQeq : Qset = Finset.univ.filter fun j ↦ ¬ Irrational (ρ j) := by ext j; simp [hQset]
  have hIeq : Iset = Finset.univ.filter fun j ↦ Irrational (ρ j) := by ext j; simp [hIset]
  let w₁ : ℝ → ℝ := fun u ↦
    a₀ + ∑ j ∈ Qset, (a j * eUnit (ρ j * u) + starRingEnd ℂ (a j) * eUnit (-ρ j * u)).re
  let w₂ : ℝ → ℝ := fun u ↦
    ∑ j ∈ Iset, (a j * eUnit (ρ j * u) + starRingEnd ℂ (a j) * eUnit (-ρ j * u)).re
  have hH_split : ∀ u, H u = w₁ u + w₂ u := fun u ↦ by
    simp only [H, w₁, w₂, hQeq, hIeq, add_assoc]; congr 1; rw [add_comm]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ Irrational (ρ j)) _).symm
  have hrat : ∀ j ∈ Qset, ∃ q : ℚ, (q : ℝ) = ρ j := fun j hj ↦ by
    have hj' : ¬ Irrational (ρ j) := (hQset j).mp hj
    simpa [Irrational, Set.mem_range] using hj'
  let qrat : Fin l → ℚ := fun j ↦ if h : j ∈ Qset then (hrat j h).choose else 0
  have hqrat : ∀ j ∈ Qset, (qrat j : ℝ) = ρ j := fun j hj ↦ by
    simp only [qrat, hj, ↓reduceDIte]; exact (hrat j hj).choose_spec
  let p : ℕ := ∏ j ∈ Qset, (qrat j).den
  have hp_pos : 0 < p := Finset.prod_pos fun j _ ↦ (qrat j).den_pos
  have hρ_p_nat : ∀ j ∈ Qset, ∃ m : ℕ, 1 ≤ m ∧ m ≤ p ∧ (m : ℝ) = (p : ℝ) * ρ j := fun j hj ↦ by
    rcases Finset.dvd_prod_of_mem (fun i ↦ (qrat i).den) hj with ⟨k, hk⟩
    have hq_pos : 0 < qrat j := by exact_mod_cast (hqrat j hj).symm ▸ hρ_pos j
    have hq_le1 : qrat j ≤ 1 := by
      exact_mod_cast (show (qrat j : ℝ) ≤ 1 by
        rw [hqrat j hj]; by_cases hjl : j = last
        · rw [hjl, hρ_last]
        · exact (hρ_last ▸ hρ_mono (by
            by_contra hge; exact hjl (le_antisymm (hlast_ge j) (not_lt.mp hge)) : j < last)).le)
    let m : ℕ := (qrat j).num.toNat * k
    have hm_real : (m : ℝ) = (p : ℝ) * ρ j := by
      have hpeq : p = (qrat j).den * k := hk
      rw [← hqrat j hj, Rat.cast_def, hpeq]
      have hne : ((qrat j).den : ℝ) ≠ 0 := by exact_mod_cast (qrat j).den_pos.ne'
      have hnum : ((qrat j).num.toNat : ℝ) = ((qrat j).num : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (Rat.num_pos.mpr hq_pos).le
      dsimp only [m]; push_cast; rw [hnum]; field_simp
    have hk_pos : 0 < k := by
      by_contra h0; have : k = 0 := by omega
      have hpeq : p = (qrat j).den * k := hk
      rw [this, mul_zero] at hpeq; omega
    have hmp : m ≤ p := by
      exact_mod_cast (show (m : ℝ) ≤ (p : ℝ) by
        rw [hm_real]; nlinarith [show (ρ j : ℝ) ≤ 1 by rw [← hqrat j hj]; exact_mod_cast hq_le1])
    exact ⟨m, Nat.mul_pos (Int.lt_toNat.mpr (Rat.num_pos.mpr hq_pos)) hk_pos, hmp, hm_real⟩
  let mIdx : Fin l → ℕ := fun j ↦ if h : j ∈ Qset then (hρ_p_nat j h).choose else 0
  have hmIdx_spec : ∀ j ∈ Qset, 1 ≤ mIdx j ∧ mIdx j ≤ p ∧ (mIdx j : ℝ) = (p : ℝ) * ρ j :=
    fun j hj ↦ by simp only [mIdx, hj, ↓reduceDIte]; exact (hρ_p_nat j hj).choose_spec
  have hmIdx_last : mIdx last = p := by
    have h := (hmIdx_spec last hlast_Q).2.2; rw [hρ_last, mul_one] at h; exact_mod_cast h
  have hmIdx_inj : Set.InjOn mIdx (Qset : Set (Fin l)) := fun j₁ hj₁ j₂ hj₂ heq ↦ by
    have h1 := (hmIdx_spec j₁ hj₁).2.2; have h2 := (hmIdx_spec j₂ hj₂).2.2; rw [heq] at h1
    exact hρ_mono.injective (mul_left_cancel₀ (by exact_mod_cast hp_pos.ne') (h1.symm.trans h2))
  let c : ℤ → ℂ := fun n ↦ if n = 0 then (a₀ : ℂ) else ∑ j ∈ Qset,
    ((if (mIdx j : ℤ) = n then a j else 0) +
      (if -(mIdx j : ℤ) = n then starRingEnd ℂ (a j) else 0))
  have hc0 : c 0 = (a₀ : ℂ) := by simp [c]
  have hcw : ∀ t : ℝ, Polynomial.unitCircleTrigSum p c t =
      (w₁ (p * t / (2 * Real.pi)) : ℂ) := fun t ↦ by
    rw [Polynomial.unitCircleTrigSum_apply]
    have hexp_eq : ∀ n : ℤ, Complex.exp ((n : ℂ) * (t : ℂ) * Complex.I) =
        eUnit ((n : ℝ) * (t / (2 * Real.pi))) := fun n ↦ by
      rw [eUnit_apply]; congr 1
      have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := by
        exact_mod_cast mul_ne_zero two_ne_zero Real.pi_ne_zero
      push_cast; field_simp
    rw [← Finset.add_sum_erase _ _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩ :
      (0 : ℤ) ∈ Finset.Icc (-(p : ℤ)) p), hc0, Int.cast_zero, zero_mul, zero_mul,
      Complex.exp_zero, mul_one]
    have hrest : ∑ n ∈ (Finset.Icc (-(p : ℤ)) p).erase 0,
          c n * Complex.exp ((n : ℂ) * (t : ℂ) * Complex.I) =
        ∑ j ∈ Qset, (a j * eUnit (ρ j * (p * t / (2 * Real.pi))) +
          starRingEnd ℂ (a j) * eUnit (-ρ j * (p * t / (2 * Real.pi)))) := by
      have hcongr : ∑ n ∈ (Finset.Icc (-(p : ℤ)) p).erase 0,
            c n * Complex.exp ((n : ℂ) * (t : ℂ) * Complex.I) =
          ∑ n ∈ (Finset.Icc (-(p : ℤ)) p).erase 0, ∑ j ∈ Qset,
            ((if (mIdx j : ℤ) = n then a j else 0) +
              (if -(mIdx j : ℤ) = n then starRingEnd ℂ (a j) else 0)) *
                Complex.exp ((n : ℂ) * (t : ℂ) * Complex.I) :=
        Finset.sum_congr rfl fun n hn ↦ by
          simp only [c, (Finset.mem_erase.mp hn).1, ↓reduceIte, Finset.sum_mul]
      rw [hcongr, Finset.sum_comm]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      rcases hmIdx_spec j hj with ⟨hm1, hmp, hmeq⟩; simp_rw [add_mul, Finset.sum_add_distrib]
      have hp_m : (mIdx j : ℤ) ∈ (Finset.Icc (-(p : ℤ)) p).erase 0 :=
        Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
      have hn_m : -(mIdx j : ℤ) ∈ (Finset.Icc (-(p : ℤ)) p).erase 0 :=
        Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
      rw [Finset.sum_eq_single (mIdx j : ℤ)
          (fun n _ hne ↦ by rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne, zero_mul])
          (fun h ↦ absurd hp_m h),
        Finset.sum_eq_single (-(mIdx j : ℤ))
          (fun n _ hne ↦ by rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne, zero_mul])
          (fun h ↦ absurd hn_m h)]
      simp only [↓reduceIte, hexp_eq]
      rw [show ((mIdx j : ℤ) : ℝ) * (t / (2 * Real.pi)) = ρ j * (p * t / (2 * Real.pi)) by
          push_cast; rw [hmeq]; ring,
        show ((-(mIdx j : ℤ) : ℤ) : ℝ) * (t / (2 * Real.pi)) = -ρ j * (p * t / (2 * Real.pi)) by
          push_cast; rw [hmeq]; ring]
    rw [hrest]; simp only [w₁, Complex.ofReal_add, Complex.ofReal_sum]; congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    let z := a j * eUnit (ρ j * (p * t / (2 * Real.pi)))
    have hconj : starRingEnd ℂ z =
        starRingEnd ℂ (a j) * eUnit (-ρ j * (p * t / (2 * Real.pi))) := by
      dsimp [z]; rw [map_mul, ← eUnit_neg]; congr 2; ring
    rw [← hconj]; exact add_conj_eq_re z
  have hcp : ∀ j ∈ Qset, c (mIdx j : ℤ) = a j := fun j hj ↦ by
    have hm1 := (hmIdx_spec j hj).1; simp only [c, show (mIdx j : ℤ) ≠ 0 by omega, ↓reduceIte]
    refine (Finset.sum_eq_single j (fun j' hj' hne ↦ ?_) fun h ↦ absurd hj h).trans
      (by rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        ite_eq_right_iff.mpr (fun _ ↦ by omega), add_zero])
    have h1 : (mIdx j' : ℤ) ≠ (mIdx j : ℤ) := fun h ↦ hne (hmIdx_inj hj' hj (by exact_mod_cast h))
    have hm1' := (hmIdx_spec j' hj').1
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_right_iff.mpr fun h ↦ by omega, add_zero]
  have hcor_cond : 2 * ‖c (p : ℤ)‖ > ‖c 0‖ ∨
      (2 * ‖c (p : ℤ)‖ = ‖c 0‖ ∧ ∃ n ∈ Finset.Icc 1 (p - 1), c (n : ℤ) ≠ 0) := by
    rw [← hmIdx_last, hcp last hlast_Q, hc0, Complex.norm_real, Real.norm_eq_abs]
    rcases hcase1 with hgt | ⟨heq, j, hjQ, hjl, haj⟩
    · exact Or.inl hgt
    · have hm_lt : mIdx j < p := by
        exact_mod_cast (by
          rw [(hmIdx_spec j hjQ).2.2]
          have hlt : ρ j < 1 := hρ_last ▸ hρ_mono (lt_of_le_of_ne (hlast_ge j) hjl)
          nlinarith [show (0 : ℝ) < (p : ℝ) by exact_mod_cast hp_pos] : (mIdx j : ℝ) < (p : ℝ))
      exact Or.inr ⟨heq, mIdx j, Finset.mem_Icc.mpr ⟨(hmIdx_spec j hjQ).1, by omega⟩,
        by rw [hcp j hjQ]; exact haj⟩
  obtain ⟨t₁, t₂, ht₁, ht₂⟩ := cor1 hp_pos (fun t ↦ by rw [hcw t, Complex.ofReal_im]) hcor_cond
  rw [hcw t₁, Complex.ofReal_re] at ht₁; rw [hcw t₂, Complex.ofReal_re] at ht₂
  let θ₁ := (p : ℝ) * t₁ / (2 * Real.pi); let θ₂ := (p : ℝ) * t₂ / (2 * Real.pi)
  let κ : ℝ := min (-w₁ θ₁) (w₁ θ₂); have hκ : 0 < κ := lt_min (by linarith) ht₂
  have hw₁_per : ∀ θ (m : ℕ), w₁ (θ + (p : ℝ) * (m : ℝ)) = w₁ θ := fun θ m ↦ by
    simp only [w₁]; congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
    rcases hmIdx_spec j hj with ⟨_, _, hmeq⟩
    rw [show ρ j * (θ + (p : ℝ) * (m : ℝ)) = ρ j * θ + (((mIdx j * m : ℕ) : ℤ) : ℝ) by
        push_cast; rw [hmeq]; ring, eUnit_add, eUnit_int, mul_one,
      show -ρ j * (θ + (p : ℝ) * (m : ℝ)) = -ρ j * θ + ((-((mIdx j * m : ℕ) : ℤ) : ℤ) : ℝ) by
        push_cast; rw [hmeq]; ring, eUnit_add, eUnit_int, mul_one]
  have hw₂_bdd : ∀ θ : ℝ, ∃ B₂ : ℝ, ∀ n : ℕ,
      |∑ m ∈ Finset.range n, w₂ (θ + (p : ℝ) * (m : ℝ))| ≤ B₂ := fun θ ↦ by
    refine ⟨∑ j ∈ Iset, 2 * ‖a j‖ * (2 / ‖eUnit (ρ j * (p : ℝ)) - 1‖), fun n ↦ ?_⟩
    have hswap : ∑ m ∈ Finset.range n, w₂ (θ + (p : ℝ) * (m : ℝ)) = ∑ j ∈ Iset,
        (a j * eUnit (ρ j * θ) * (∑ m ∈ Finset.range n, eUnit ((m : ℝ) * (ρ j * (p : ℝ)))) +
        starRingEnd ℂ (a j * eUnit (ρ j * θ)) *
          (∑ m ∈ Finset.range n, eUnit (-((m : ℝ) * (ρ j * (p : ℝ)))))).re := by
      simp only [w₂]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Complex.re_sum, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      refine congrArg Complex.re (congrArg₂ (· + ·) (Finset.sum_congr rfl fun m _ ↦ by
        rw [show ρ j * (θ + (p : ℝ) * (m : ℝ)) = ρ j * θ + (m : ℝ) * (ρ j * (p : ℝ)) by ring,
          eUnit_add]; ring) (Finset.sum_congr rfl fun m _ ↦ by
        rw [map_mul, ← eUnit_neg, show -ρ j * (θ + (p : ℝ) * (m : ℝ)) =
          -(ρ j * θ) + -((m : ℝ) * (ρ j * (p : ℝ))) by ring, eUnit_add]; ring))
    rw [hswap]
    refine (re_add_conj_mul_sum_eUnit_le Iset (fun j ↦ a j * eUnit (ρ j * θ))
      (fun j ↦ ρ j * (p : ℝ)) (fun j hj ↦ eUnit_ne_one_of_forall_ne_int fun k ↦
        ((by simpa [hIeq] using hj : Irrational (ρ j)).mul_natCast hp_pos.ne').ne_int k)
      n).trans_eq (Finset.sum_congr rfl fun j _ ↦ by rw [norm_mul, norm_eUnit, mul_one])
  refine ⟨κ / 2, half_pos hκ, fun M ↦ ?_⟩
  have hex_sign : ∀ (s θ : ℝ), |s| = 1 → κ ≤ s * w₁ θ → ∃ u, M < u ∧ κ / 2 ≤ s * H u :=
    fun s θ hsabs hθ ↦ by
      rcases hw₂_bdd θ with ⟨B₂, hB₂⟩
      let m₀ : ℕ := ⌈max (0 : ℝ) (M - θ) / (p : ℝ)⌉₊ + 1
      let K_step : ℕ := ⌈(4 * B₂ + 1) / (κ / 2)⌉₊ + 1
      by_contra! hall
      have hupper : ∑ m ∈ Finset.range (m₀ + K_step), s * H (θ + (p : ℝ) * (m : ℝ)) <
          (∑ m ∈ Finset.range m₀, s * H (θ + (p : ℝ) * (m : ℝ))) + (K_step : ℝ) * (κ / 2) := by
        rw [Finset.sum_range_add]
        have htail : ∑ m ∈ Finset.range K_step, s * H (θ + (p : ℝ) * ((m₀ + m : ℕ) : ℝ)) <
            ∑ _m ∈ Finset.range K_step, (κ / 2) :=
          Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) fun m _ ↦
            hall (θ + (p : ℝ) * ((m₀ + m : ℕ) : ℝ)) (by
              have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos
              have hm0_gt : (M - θ) / (p : ℝ) < (m₀ : ℝ) := by
                have hce := Nat.le_ceil (max (0 : ℝ) (M - θ) / (p : ℝ))
                have hdiv := div_le_div_of_nonneg_right (le_max_right (0 : ℝ) (M - θ)) hpR.le
                dsimp [m₀]; push_cast; linarith
              have hM1 : M - θ < (m₀ : ℝ) * (p : ℝ) := (div_lt_iff₀ hpR).mp hm0_gt
              have hm_nn : (0 : ℝ) ≤ (p : ℝ) * (m : ℝ) := mul_nonneg hpR.le (Nat.cast_nonneg m)
              push_cast; linarith)
        simpa [Finset.sum_const, nsmul_eq_mul] using htail
      have hsw2 : ∀ n : ℕ, |s * ∑ m ∈ Finset.range n, w₂ (θ + (p : ℝ) * (m : ℝ))| ≤ B₂ :=
        fun n ↦ by rw [abs_mul, hsabs, one_mul]; exact hB₂ n
      have hsum_eq : ∀ n : ℕ, ∑ m ∈ Finset.range n, s * H (θ + (p : ℝ) * (m : ℝ)) =
          (n : ℝ) * (s * w₁ θ) + s * ∑ m ∈ Finset.range n, w₂ (θ + (p : ℝ) * (m : ℝ)) := fun n ↦ by
        simp_rw [hH_split, hw₁_per, mul_add, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul, Finset.mul_sum]
      have hhead := (hsum_eq m₀) ▸ (by linarith [(abs_le.mp (hsw2 m₀)).2] :
        (m₀ : ℝ) * (s * w₁ θ) + s * ∑ m ∈ Finset.range m₀, w₂ (θ + (p : ℝ) * (m : ℝ)) ≤
          (m₀ : ℝ) * (s * w₁ θ) + B₂)
      have hlb := (hsum_eq (m₀ + K_step)) ▸ (by linarith [(abs_le.mp (hsw2 (m₀ + K_step))).1] :
        ((m₀ + K_step : ℕ) : ℝ) * (s * w₁ θ) - B₂ ≤ ((m₀ + K_step : ℕ) : ℝ) * (s * w₁ θ) +
          s * ∑ m ∈ Finset.range (m₀ + K_step), w₂ (θ + (p : ℝ) * (m : ℝ)))
      have hK_big : 2 * B₂ < (K_step : ℝ) * (κ / 2) := by
        have hlt : (4 * B₂ + 1) / (κ / 2) < (K_step : ℝ) := by
          have := Nat.le_ceil ((4 * B₂ + 1) / (κ / 2)); dsimp [K_step]; push_cast; linarith
        have := (div_lt_iff₀ (half_pos hκ)).mp hlt; have : 0 ≤ B₂ := (abs_nonneg _).trans (hB₂ 0)
        linarith
      push_cast at hlb; nlinarith
  rcases hex_sign 1 θ₂ (by norm_num) (by rw [one_mul]; exact min_le_right _ _) with ⟨u₁, hu₁M, hu₁⟩
  rcases hex_sign (-1) θ₁ (by norm_num) (by linarith [min_le_left (-w₁ θ₁) (w₁ θ₂)]) with
    ⟨u₂, hu₂M, hu₂⟩
  exact ⟨u₁, u₂, hu₁M, hu₂M, by linarith, by linarith⟩

end

end Papers.arxiv_2312_04454
