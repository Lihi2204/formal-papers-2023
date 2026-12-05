module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giancarlo Benettin, Giuseppe Orsatti,
   Antonio Ponno, "On the role of the Integrable Toda model in one-dimensional molecular
   dynamics", arXiv:2307.00596 (v1), https://arxiv.org/abs/2307.00596v1, DOI:
   https://doi.org/10.1007/s10955-023-03147-x. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_00596.Defs
public import Papers.arxiv_2307_00596.TodaCharacterization

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2307_00596.PotentialNormalForm

/-!
# Universality of the Hard-Core Toda Limit for Generalized Attractive Tails

Formalization of the Section 2.2 Remark (*on the tail of MLJ potentials*) showing that replacing the
attractive power `(r / a)^{-m}` in the Mie–Lennard–Jones potential by any `n`-independent
real-analytic tail `\varphi(r / a)` with `\varphi(1) = 1` and `\varphi'(1) = -m` preserves the
equilibrium critical point `a`, automatically yields a generic minimum for large `n`, and converges
in `\lambda`-normal form to `todaPotential` at uniform rate `O(1 / n)` on bounded sets, from
Giancarlo Benettin, Giuseppe Orsatti, and Antonio Ponno, *On the role of the integrable Toda model
in one-dimensional molecular dynamics* (`arXiv:2307.00596v1`), Section 2.2.

## Main declarations

- `generalizedMljReducedPotential`, `generalizedMljPotential`: reduced and physical pair potentials
  with general attractive tail `\varphi`.
- `generalizedMljReducedPotential_one`, `generalizedMljPotential_apply_eq`,
  `deriv_generalizedMljReducedPotential_one`, `deriv_generalizedMljPotential_eq_zero`: well depth
  and equilibrium critical-point identities.
- `eventually_isGenericMinimumAt_generalizedMljReducedPotential`,
  `eventually_isGenericMinimumAt_generalizedMljPotential`: automatic generic minimum at `a` for
  sufficiently large repulsive exponent `n`.
- `exists_lambdaNormalForm_generalizedMljPotential_sub_todaPotential_le`,
  `bddAbove_abs_lambdaNormalForm_generalizedMljPotential_sub_todaPotential`,
  `sSup_abs_lambdaNormalForm_generalizedMljPotential_sub_todaPotential_isBigO`,
  `tendstoUniformlyOn_lambdaNormalForm_generalizedMljPotential`: uniform `O(1 / n)` approximation of
  `todaPotential` on bounded sets.

## Source correspondence (`role_of_toda.tex`, `arXiv:2307.00596v1`)

- Section 2.2 Remark (*on the tail of MLJ potentials*, lines 460–475): `generalizedMljPotential`,
  `deriv_generalizedMljPotential_eq_zero`, `eventually_isGenericMinimumAt_generalizedMljPotential`,
  `sSup_abs_lambdaNormalForm_generalizedMljPotential_sub_todaPotential_isBigO`,
  `tendstoUniformlyOn_lambdaNormalForm_generalizedMljPotential`.

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology
open scoped ContDiff BigOperators

namespace Papers.arxiv_2307_00596

section AnalyticHelpers

private lemma abs_log_one_add_sub_le {h : ℝ} (hh : |h| ≤ 1 / 2) :
    |Real.log (1 + h) - h| ≤ 2 * h ^ 2 := by
  have hmem : ∀ s ∈ uIcc (0 : ℝ) h, |s| ≤ |h| ∧ 1 / 2 ≤ 1 + s := by
    intro s hs
    have habs : |s| ≤ |h| := by
      rcases le_total 0 h with h0 | h0
      · rw [uIcc_of_le h0] at hs; rw [abs_of_nonneg hs.1, abs_of_nonneg h0]; exact hs.2
      · rw [uIcc_of_ge h0] at hs; rw [abs_of_nonpos hs.2, abs_of_nonpos h0]; linarith [hs.1]
    exact ⟨habs, by linarith [(abs_le.mp (habs.trans hh)).1]⟩
  have hd : ∀ s ∈ uIcc (0 : ℝ) h,
      HasDerivWithinAt (fun t ↦ Real.log (1 + t) - t) ((1 + s)⁻¹ - 1) (uIcc 0 h) s := by
    intro s hs; have hpos : (0 : ℝ) < 1 + s := by linarith [(hmem s hs).2]
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 s := by simpa using (hasDerivAt_id s).const_add 1
    exact (((h1.log hpos.ne').congr_deriv (by ring)).sub (hasDerivAt_id s)).hasDerivWithinAt
  have hb : ∀ s ∈ uIcc (0 : ℝ) h, ‖(1 + s)⁻¹ - 1‖ ≤ 2 * |h| := by
    intro s hs; obtain ⟨hsh, h1s⟩ := hmem s hs; have hpos : 0 < 1 + s := by linarith
    rw [Real.norm_eq_abs, show (1 + s)⁻¹ - 1 = -s / (1 + s) by field_simp; ring, abs_div, abs_neg,
      abs_of_pos hpos, div_le_iff₀ hpos]
    exact hsh.trans ((by ring : |h| = 2 * |h| * (1 / 2)).trans_le (by gcongr))
  simpa [Real.norm_eq_abs, sq, mul_assoc] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (convex_uIcc 0 h)
      left_mem_uIcc right_mem_uIcc

private lemma abs_exp_sub_exp_le {x y B : ℝ} (hx : |x| ≤ B) (hy : |y| ≤ B) :
    |Real.exp x - Real.exp y| ≤ Real.exp B * |x - y| := by
  have hb : ∀ s ∈ uIcc y x, ‖Real.exp s‖ ≤ Real.exp B := by
    intro s hs; rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos s), Real.exp_le_exp]
    rcases le_total y x with hyx | hxy
    · rw [uIcc_of_le hyx] at hs; exact hs.2.trans (abs_le.mp hx).2
    · rw [uIcc_of_ge hxy] at hs; exact hs.2.trans (abs_le.mp hy).2
  simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ ↦ (Real.hasDerivAt_exp s).hasDerivWithinAt) hb (convex_uIcc y x)
    left_mem_uIcc right_mem_uIcc

private lemma abs_div_sub_div_le {a' a d' d : ℝ} (hd : 0 < d) (hdd' : d / 2 ≤ d') :
    |a' / d' - a / d| ≤ 2 * (|a' - a| * d + |a| * |d' - d|) / d ^ 2 := by
  have hd' : 0 < d' := by linarith
  have hsub : a' / d' - a / d = ((a' - a) * d + a * (d - d')) / (d' * d) := by field_simp; ring
  rw [hsub, abs_div, abs_mul, abs_of_pos hd', abs_of_pos hd]
  have hnum : |(a' - a) * d + a * (d - d')| ≤ |a' - a| * d + |a| * |d' - d| := by
    refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_of_pos hd, abs_mul, abs_sub_comm d d']
  calc |(a' - a) * d + a * (d - d')| / (d' * d)
      ≤ (|a' - a| * d + |a| * |d' - d|) / (d' * d) :=
        div_le_div_of_nonneg_right hnum (mul_pos hd' hd).le
    _ ≤ (|a' - a| * d + |a| * |d' - d|) / (d ^ 2 / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
    _ = 2 * (|a' - a| * d + |a| * |d' - d|) / d ^ 2 := by ring

private lemma exists_abs_sub_linear_le_sq_of_analyticAt {φ : ℝ → ℝ} (hφ : AnalyticAt ℝ φ 1) :
    ∃ δ₀ > 0, ∃ Cφ ≥ 0, ∀ h, |h| ≤ δ₀ → |φ (1 + h) - φ 1 - deriv φ 1 * h| ≤ Cφ * h ^ 2 := by
  obtain ⟨r, hr, han⟩ := Metric.eventually_nhds_iff.mp hφ.eventually_analyticAt
  have hcd : ContDiffOn ℝ 2 φ (Metric.ball 1 r) := fun y hy ↦
    ((han (by simpa [dist_eq_norm] using hy)).contDiffAt).contDiffWithinAt
  have h1 : (1 : ℝ) ∈ Metric.ball 1 r := Metric.mem_ball_self hr
  have hlo := taylor_isLittleO (convex_ball (1 : ℝ) r) h1 hcd
  rw [nhdsWithin_eq_nhds.mpr (Metric.isOpen_ball.mem_nhds h1)] at hlo
  have htay : ∀ x, taylorWithinEval φ 2 (Metric.ball 1 r) 1 x =
      φ 1 + deriv φ 1 * (x - 1) + 2⁻¹ * iteratedDeriv 2 φ 1 * (x - 1) ^ 2 := by
    intro x
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_mul, smul_eq_mul,
      Nat.factorial_one, pow_one, iteratedDerivWithin_of_isOpen Metric.isOpen_ball h1,
      iteratedDeriv_zero, iteratedDeriv_one, Nat.factorial_two, Nat.cast_ofNat]; ring
  have hbig : (fun x ↦ φ x - φ 1 - deriv φ 1 * (x - 1)) =O[𝓝 (1 : ℝ)] (fun x ↦ (x - 1) ^ 2) := by
    have h2 := (Asymptotics.isBigO_refl (fun x : ℝ ↦ (x - 1) ^ 2) (𝓝 1)).const_mul_left
      (2⁻¹ * iteratedDeriv 2 φ 1)
    refine (hlo.isBigO.add h2).congr' (EventuallyEq.of_eq ?_) EventuallyEq.rfl
    ext x; rw [htay x]; ring
  obtain ⟨C, hC_ev⟩ := Asymptotics.isBigO_iff.mp hbig
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hC_ev
  refine ⟨ε / 2, half_pos hε, max C 0, le_max_right C 0, fun h hh ↦ ?_⟩
  have hle := hball (by rw [Real.dist_eq, add_sub_cancel_left]; linarith)
  simp only [Real.norm_eq_abs, add_sub_cancel_left, abs_pow, sq_abs] at hle
  exact hle.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (sq_nonneg h))

private lemma iteratedDeriv_rpow_one (r : ℝ) (k : ℕ) :
    iteratedDeriv k (fun ρ : ℝ ↦ ρ ^ r) 1 = (descPochhammer ℝ k).eval r := by
  rw [iteratedDeriv_eq_iterate, Real.iter_deriv_rpow_const, Real.one_rpow, mul_one]

private lemma iteratedDeriv_zpow_neg_nat_one (n k : ℕ) :
    iteratedDeriv k (fun ρ : ℝ ↦ ρ ^ (-(n : ℤ))) 1 =
      (descPochhammer ℝ k).eval (-(n : ℝ)) := by
  have hev : (fun ρ : ℝ ↦ ρ ^ (-(n : ℤ))) =ᶠ[𝓝 (1 : ℝ)] fun ρ : ℝ ↦ ρ ^ (-(n : ℝ)) := by
    filter_upwards [lt_mem_nhds one_pos] with ρ _
    rw [← Real.rpow_intCast ρ (-(n : ℤ))]; norm_cast
  rw [hev.iteratedDeriv_eq k, iteratedDeriv_rpow_one]

private lemma descPochhammer_two_neg (p : ℝ) :
    (descPochhammer ℝ 2).eval (-p) = p * (p + 1) := by
  simp only [descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul,
    Polynomial.eval_one, Polynomial.eval_sub, Polynomial.eval_X, Nat.cast_zero, sub_zero,
    Nat.cast_one, one_mul]; ring

private lemma descPochhammer_three_neg (p : ℝ) :
    (descPochhammer ℝ 3).eval (-p) = -p * (p + 1) * (p + 2) := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, descPochhammer_succ_right, Polynomial.eval_mul,
    descPochhammer_two_neg]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_ofNat, Nat.cast_ofNat]; ring

private lemma bounded_abs_le_const {I : Set ℝ} (hI : Bornology.IsBounded I) :
    ∃ R ≥ 0, ∀ ξ ∈ I, |ξ| ≤ R := by
  obtain ⟨R, hR⟩ := hI.exists_pos_norm_le
  exact ⟨R, hR.1.le, fun ξ hξ ↦ by simpa [Real.norm_eq_abs] using hR.2 ξ hξ⟩

private lemma bddAbove_abs_image_of_inv_nat {α : Type*} {F : ℕ → α → ℝ} {G : α → ℝ} {S : Set α}
    (h : ∃ C > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ x ∈ S, |F n x - G x| ≤ C / (n : ℝ)) :
    ∀ᶠ n : ℕ in Filter.atTop, BddAbove ((fun x ↦ |F n x - G x|) '' S) := by
  obtain ⟨C, _, N₀, hN₀⟩ := h
  exact Filter.eventually_atTop.mpr ⟨N₀, fun n hn ↦ ⟨C / (n : ℝ), fun _ ⟨x, hx, hy⟩ ↦
    hy ▸ hN₀ n hn x hx⟩⟩

private lemma sSup_abs_image_isBigO_of_inv_nat {α : Type*} {F : ℕ → α → ℝ} {G : α → ℝ}
    {S : Set α} (hSne : S.Nonempty)
    (h : ∃ C > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ x ∈ S, |F n x - G x| ≤ C / (n : ℝ)) :
    (fun n : ℕ ↦ sSup ((fun x ↦ |F n x - G x|) '' S)) =O[Filter.atTop]
      (fun n : ℕ ↦ (1 : ℝ) / n) := by
  obtain ⟨C, _, N₀, hN₀⟩ := h
  refine Asymptotics.IsBigO.of_bound C (Filter.eventually_atTop.mpr ⟨max N₀ 1, fun n hn ↦ ?_⟩)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsup_le : sSup ((fun x ↦ |F n x - G x|) '' S) ≤ C / (n : ℝ) :=
    csSup_le (hSne.image _) fun _ ⟨x, hx, hy⟩ ↦ hy ▸ hN₀ n ((le_max_left _ _).trans hn) x hx
  obtain ⟨x₀, hx₀⟩ := hSne
  have hsup_nonneg : 0 ≤ sSup ((fun x ↦ |F n x - G x|) '' S) := (abs_nonneg _).trans
    (le_csSup ⟨C / (n : ℝ), fun _ ⟨x, hx, hy⟩ ↦ hy ▸ hN₀ n ((le_max_left _ _).trans hn) x hx⟩
      ⟨x₀, hx₀, rfl⟩)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hsup_nonneg,
    abs_of_pos (one_div_pos.mpr hn_pos)]; simpa [div_eq_mul_inv] using hsup_le

private lemma tendstoUniformlyOn_of_inv_nat {α : Type*} {F : ℕ → α → ℝ} {G : α → ℝ} {S : Set α}
    (h : ∃ C > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ x ∈ S, |F n x - G x| ≤ C / (n : ℝ)) :
    TendstoUniformlyOn F G Filter.atTop S := by
  obtain ⟨C, _, N₀, hN₀⟩ := h; rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε; obtain ⟨N₁, hN₁⟩ := exists_nat_gt (C / ε)
  refine Filter.eventually_atTop.mpr ⟨max N₀ (max N₁ 1), fun n hn x hx ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h1 : C / ε < (n : ℝ) := hN₁.trans_le (Nat.cast_le.mpr (by omega))
  rw [Real.dist_eq, abs_sub_comm]; exact (hN₀ n ((le_max_left _ _).trans hn) x hx).trans_lt
    ((div_lt_iff₀ hn_pos).mpr (by linarith [(div_lt_iff₀ hε).mp h1]))

end AnalyticHelpers

/-! ### 1. Generalized Attractive-Tail Potentials (`Section 2.2 Remark`) -/

section GeneralizedTail

/-- Reduced generalized Mie–Lennard-Jones potential
`g_{nm, φ}(ρ) = (m ρ^{-n} - n φ(ρ)) / (n - m)`. -/
noncomputable def generalizedMljReducedPotential (n m : ℕ) (φ : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  ((m : ℝ) * ρ ^ (-(n : ℤ)) - (n : ℝ) * φ ρ) / ((n : ℝ) - m)

theorem generalizedMljReducedPotential_def (n m : ℕ) (φ : ℝ → ℝ) (ρ : ℝ) :
    generalizedMljReducedPotential n m φ ρ =
      ((m : ℝ) * ρ ^ (-(n : ℤ)) - (n : ℝ) * φ ρ) / ((n : ℝ) - m) := by rfl

/-- Physical generalized Mie–Lennard-Jones pair potential `Φ_{nm, φ}(r) = ε₀ * g_{nm, φ}(r / a)`. -/
noncomputable def generalizedMljPotential (ε₀ a : ℝ) (n m : ℕ) (φ : ℝ → ℝ) (r : ℝ) : ℝ :=
  ε₀ * generalizedMljReducedPotential n m φ (r / a)

theorem generalizedMljPotential_def (ε₀ a : ℝ) (n m : ℕ) (φ : ℝ → ℝ) (r : ℝ) :
    generalizedMljPotential ε₀ a n m φ r =
      ε₀ * generalizedMljReducedPotential n m φ (r / a) := by rfl

/-- When `φ 1 = 1` and `m ≠ n`, `generalizedMljReducedPotential n m φ 1 = -1`. -/
theorem generalizedMljReducedPotential_one {n m : ℕ} {φ : ℝ → ℝ}
    (hφ1 : φ 1 = 1) (hmn : m ≠ n) :
    generalizedMljReducedPotential n m φ 1 = -1 := by
  rw [generalizedMljReducedPotential_def, one_zpow, hφ1, mul_one, mul_one]
  field_simp [sub_ne_zero.mpr (by exact_mod_cast hmn.symm : (n : ℝ) ≠ m)]; ring

/-- When `a ≠ 0`, `φ 1 = 1`, and `m ≠ n`, `generalizedMljPotential ε₀ a n m φ a = -ε₀`. -/
theorem generalizedMljPotential_apply_eq {ε₀ a : ℝ} {n m : ℕ} {φ : ℝ → ℝ}
    (ha : a ≠ 0) (hφ1 : φ 1 = 1) (hmn : m ≠ n) :
    generalizedMljPotential ε₀ a n m φ a = -ε₀ := by
  rw [generalizedMljPotential_def, div_self ha, generalizedMljReducedPotential_one hφ1 hmn,
    mul_neg_one]

/-- Critical point `1` of `generalizedMljReducedPotential` when `deriv φ 1 = -m`. -/
theorem deriv_generalizedMljReducedPotential_one {n m : ℕ} {φ : ℝ → ℝ}
    (hφ : DifferentiableAt ℝ φ 1) (hφ' : deriv φ 1 = -(m : ℝ)) :
    deriv (generalizedMljReducedPotential n m φ) 1 = 0 := by
  have hzpow : HasDerivAt (fun ρ : ℝ ↦ ρ ^ (-(n : ℤ))) (-(n : ℝ)) 1 := by
    simpa using hasDerivAt_zpow (-(n : ℤ)) (1 : ℝ) (Or.inl one_ne_zero)
  have hnum : HasDerivAt (fun ρ : ℝ ↦ (m : ℝ) * ρ ^ (-(n : ℤ)) - (n : ℝ) * φ ρ)
      ((m : ℝ) * -(n : ℝ) - (n : ℝ) * -(m : ℝ)) 1 :=
    (hzpow.const_mul (m : ℝ)).sub ((hφ.hasDerivAt.congr_deriv hφ').const_mul (n : ℝ))
  have hd : HasDerivAt (generalizedMljReducedPotential n m φ)
      (((m : ℝ) * -(n : ℝ) - (n : ℝ) * -(m : ℝ)) / ((n : ℝ) - m)) 1 :=
    hnum.div_const ((n : ℝ) - m)
  rw [hd.deriv]; ring

/-- If `a ≠ 0` and `deriv φ 1 = -m`, `a` is a critical point of `generalizedMljPotential`. -/
theorem deriv_generalizedMljPotential_eq_zero {ε₀ a : ℝ} {n m : ℕ} {φ : ℝ → ℝ}
    (ha : a ≠ 0) (hφ : DifferentiableAt ℝ φ 1) (hφ' : deriv φ 1 = -(m : ℝ)) :
    deriv (generalizedMljPotential ε₀ a n m φ) a = 0 := by
  have hfn := funext (generalizedMljPotential_def ε₀ a n m φ)
  rw [← iteratedDeriv_one, hfn, iteratedDeriv_scaleReduced, div_self ha, iteratedDeriv_one,
    deriv_generalizedMljReducedPotential_one hφ hφ', mul_zero]

private lemma analyticAt_zpow_neg_nat (n : ℕ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    AnalyticAt ℝ (fun s : ℝ ↦ s ^ (-(n : ℤ))) ρ := by
  rw [show (fun s : ℝ ↦ s ^ (-(n : ℤ))) = fun s : ℝ ↦ (s ^ n)⁻¹ by
    ext s; rw [zpow_neg, zpow_natCast]]
  exact (analyticAt_id.pow n).inv (pow_ne_zero n hρ)

private lemma analyticAt_generalizedMljReducedPotential (n m : ℕ) {φ : ℝ → ℝ} {ρ : ℝ}
    (hρ : ρ ≠ 0) (hφ : AnalyticAt ℝ φ ρ) :
    AnalyticAt ℝ (generalizedMljReducedPotential n m φ) ρ := by
  unfold generalizedMljReducedPotential
  exact ((analyticAt_const.mul (analyticAt_zpow_neg_nat n hρ)).sub
    (analyticAt_const.mul hφ)).div_const

private lemma iteratedDeriv_two_three_generalizedMljReducedPotential_one (n m : ℕ) {φ : ℝ → ℝ}
    (hφ : AnalyticAt ℝ φ 1) :
    iteratedDeriv 2 (generalizedMljReducedPotential n m φ) 1 =
      (n : ℝ) * ((m : ℝ) * ((n : ℝ) + 1) - iteratedDeriv 2 φ 1) / ((n : ℝ) - m) ∧
    iteratedDeriv 3 (generalizedMljReducedPotential n m φ) 1 =
      -(n : ℝ) * ((m : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2) + iteratedDeriv 3 φ 1) /
        ((n : ℝ) - m) := by
  have hfun : generalizedMljReducedPotential n m φ =
      fun ρ ↦ ((n : ℝ) - m)⁻¹ * ((m : ℝ) * ρ ^ (-(n : ℤ)) - (n : ℝ) * φ ρ) := by
    ext ρ; rw [generalizedMljReducedPotential_def, div_eq_inv_mul]
  have hsub (k : ℕ) : iteratedDeriv k (generalizedMljReducedPotential n m φ) 1 =
      ((n : ℝ) - m)⁻¹ * ((m : ℝ) * (descPochhammer ℝ k).eval (-(n : ℝ)) -
        (n : ℝ) * iteratedDeriv k φ 1) := by
    have h1 : ContDiffAt ℝ k (fun ρ : ℝ ↦ (m : ℝ) * ρ ^ (-(n : ℤ))) 1 :=
      (analyticAt_const.mul (analyticAt_zpow_neg_nat n one_ne_zero)).contDiffAt
    have h2 : ContDiffAt ℝ k (fun ρ : ℝ ↦ (n : ℝ) * φ ρ) 1 := (analyticAt_const.mul hφ).contDiffAt
    rw [hfun, iteratedDeriv_const_mul_field, iteratedDeriv_fun_sub h1 h2,
      iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field, iteratedDeriv_zpow_neg_nat_one]
  exact ⟨by rw [hsub 2, descPochhammer_two_neg]; ring,
    by rw [hsub 3, descPochhammer_three_neg]; ring⟩

/-- **Automatic Generic Minimum for Large `n` (Reduced Form).** If `φ` is real-analytic at `1` with
`deriv φ 1 = -m` (`m > 0`), then `generalizedMljReducedPotential n m φ` eventually has a generic
minimum at `1`. -/
theorem eventually_isGenericMinimumAt_generalizedMljReducedPotential {m : ℕ} {φ : ℝ → ℝ}
    (hm : 0 < m) (hφ : AnalyticAt ℝ φ 1) (hφ' : deriv φ 1 = -(m : ℝ)) :
    ∀ᶠ n : ℕ in Filter.atTop, IsGenericMinimumAt (generalizedMljReducedPotential n m φ) 1 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (|iteratedDeriv 2 φ 1| / m)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (|iteratedDeriv 3 φ 1| / m)
  refine Filter.eventually_atTop.mpr ⟨max (m + 1) (max N₁ N₂), fun n hn ↦ ?_⟩
  have hmn : m < n := by omega
  have hsub_pos : (0 : ℝ) < (n : ℝ) - m := sub_pos.mpr (Nat.cast_lt.mpr hmn)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (hm.trans hmn)
  have hn1 : (N₁ : ℝ) ≤ n := Nat.cast_le.mpr ((le_max_left N₁ N₂).trans (le_of_max_le_right hn))
  have hn2 : (N₂ : ℝ) ≤ n := Nat.cast_le.mpr ((le_max_right N₁ N₂).trans (le_of_max_le_right hn))
  obtain ⟨hd2, hd3⟩ := iteratedDeriv_two_three_generalizedMljReducedPotential_one n m hφ
  rw [isGenericMinimumAt_iff]
  refine ⟨analyticAt_generalizedMljReducedPotential n m one_ne_zero hφ,
    deriv_generalizedMljReducedPotential_one hφ.differentiableAt hφ', ?_, ?_⟩
  · rw [hd2]; have habs := (div_lt_iff₀ hm_pos).mp (hN₁.trans_le hn1)
    exact div_pos (mul_pos hn_pos (by linarith [le_abs_self (iteratedDeriv 2 φ 1)])) hsub_pos
  · rw [hd3]; have habs := (div_lt_iff₀ hm_pos).mp (hN₂.trans_le hn2)
    have hquad : (m : ℝ) * n ≤ (m : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2) := by
      have hsq : (n : ℝ) ≤ ((n : ℝ) + 1) * ((n : ℝ) + 2) := by nlinarith
      calc (m : ℝ) * n ≤ (m : ℝ) * (((n : ℝ) + 1) * ((n : ℝ) + 2)) :=
            mul_le_mul_of_nonneg_left hsq hm_pos.le
        _ = (m : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2) := by ring
    have hnum3 : 0 < (m : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2) + iteratedDeriv 3 φ 1 := by
      linarith [neg_abs_le (iteratedDeriv 3 φ 1)]
    exact (div_neg_of_neg_of_pos (by nlinarith) hsub_pos).ne

/-- **Automatic Generic Minimum for Large `n`.** For `ε₀ > 0`, `a > 0`, `m > 0`, and `φ`
real-analytic at `1` with `deriv φ 1 = -m`, `generalizedMljPotential ε₀ a n m φ` eventually has a
generic minimum at `a`. -/
theorem eventually_isGenericMinimumAt_generalizedMljPotential {ε₀ a : ℝ} {m : ℕ} {φ : ℝ → ℝ}
    (hε₀ : 0 < ε₀) (ha : 0 < a) (hm : 0 < m) (hφ : AnalyticAt ℝ φ 1)
    (hφ' : deriv φ 1 = -(m : ℝ)) :
    ∀ᶠ n : ℕ in Filter.atTop, IsGenericMinimumAt (generalizedMljPotential ε₀ a n m φ) a := by
  let g : AffinePotentialTransform := ⟨ε₀, 0, a⁻¹, 0, hε₀, inv_ne_zero ha.ne'⟩
  have harg : g.argScale * a + g.argShift = 1 := by simp [g, inv_mul_cancel₀ ha.ne']
  refine (eventually_isGenericMinimumAt_generalizedMljReducedPotential hm hφ hφ').mono fun n hn ↦ ?_
  have hsmul : g • generalizedMljReducedPotential n m φ = generalizedMljPotential ε₀ a n m φ := by
    ext r
    simp [g, affinePotentialTransform_smul_apply, generalizedMljPotential_def, div_eq_inv_mul]
  rw [← hsmul]; exact (isGenericMinimumAt_smul_iff harg).mpr hn

private lemma abs_cubic_poly_le {c3 c2 c1 c0 x : ℝ} (hx : 1 ≤ x) :
    |c3 * x ^ 3 + c2 * x ^ 2 + c1 * x - c0| ≤ (|c3| + |c2| + |c1| + |c0|) * x ^ 3 := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have ha1 := abs_add_le (c3 * x ^ 3 + c2 * x ^ 2 + c1 * x) (-c0)
  have ha2 := abs_add_le (c3 * x ^ 3 + c2 * x ^ 2) (c1 * x)
  have ha3 := abs_add_le (c3 * x ^ 3) (c2 * x ^ 2)
  rw [abs_neg, ← sub_eq_add_neg] at ha1
  rw [abs_mul, abs_of_pos hx0] at ha2
  rw [abs_mul, abs_of_pos (pow_pos hx0 3), abs_mul, abs_of_pos (pow_pos hx0 2)] at ha3
  have b2 : |c2| * x ^ 2 ≤ |c2| * x ^ 3 := mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg _)
  have b1 : |c1| * x ≤ |c1| * x ^ 3 := mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg _)
  have b0 : |c0| ≤ |c0| * x ^ 3 := le_mul_of_one_le_right (abs_nonneg _) (by nlinarith)
  linarith

private lemma generalizedMlj_den_err_bound {m n : ℕ} {A₂ A₃ lam B_den : ℝ}
    (hm_pos : (0 : ℝ) < m) (hn_ge_one : (1 : ℝ) ≤ n)
    (hB_den : B_den = |(-6 * (m : ℝ) ^ 3 + 3 * (m : ℝ) ^ 2 * ((m : ℝ) - A₂))| +
      |3 * (m : ℝ) * ((m : ℝ) - A₂) ^ 2 - 9 * (m : ℝ) ^ 3 -
        2 * (m : ℝ) ^ 2 * (2 * (m : ℝ) + A₃)| +
      |((m : ℝ) - A₂) ^ 3 - 6 * (m : ℝ) ^ 2 * (2 * (m : ℝ) + A₃)| +
      |(m : ℝ) * (2 * (m : ℝ) + A₃) ^ 2|)
    {num₂ num₃ : ℝ} (hnum₂_eq : num₂ = (m : ℝ) * n + ((m : ℝ) - A₂))
    (hnum₃_eq : num₃ = (m : ℝ) * (n : ℝ) ^ 2 + 3 * (m : ℝ) * n + (2 * (m : ℝ) + A₃))
    (hnum₃_lb : (m : ℝ) * (n : ℝ) ^ 2 / 2 ≤ num₃) :
    |lam ^ 2 * ((n : ℝ) * num₂ ^ 3 / ((m : ℝ) * num₃ ^ 2)) - lam ^ 2| ≤
      (4 * lam ^ 2 * B_den / (m : ℝ) ^ 3) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := zero_lt_one.trans_le hn_ge_one
  have hnum₃_pos : 0 < num₃ := lt_of_lt_of_le (by positivity) hnum₃_lb
  have hpoly_err : |(n : ℝ) * num₂ ^ 3 - (m : ℝ) * num₃ ^ 2| ≤ B_den * (n : ℝ) ^ 3 := by
    rw [show (n : ℝ) * num₂ ^ 3 - (m : ℝ) * num₃ ^ 2 =
        (-6 * (m : ℝ) ^ 3 + 3 * (m : ℝ) ^ 2 * ((m : ℝ) - A₂)) * (n : ℝ) ^ 3 +
          (3 * (m : ℝ) * ((m : ℝ) - A₂) ^ 2 - 9 * (m : ℝ) ^ 3 -
            2 * (m : ℝ) ^ 2 * (2 * (m : ℝ) + A₃)) * (n : ℝ) ^ 2 +
          (((m : ℝ) - A₂) ^ 3 - 6 * (m : ℝ) ^ 2 * (2 * (m : ℝ) + A₃)) * (n : ℝ) -
          (m : ℝ) * (2 * (m : ℝ) + A₃) ^ 2 by rw [hnum₂_eq, hnum₃_eq]; ring, hB_den]
    exact abs_cubic_poly_le hn_ge_one
  rw [show lam ^ 2 * ((n : ℝ) * num₂ ^ 3 / ((m : ℝ) * num₃ ^ 2)) - lam ^ 2 =
      lam ^ 2 * ((n : ℝ) * num₂ ^ 3 - (m : ℝ) * num₃ ^ 2) / ((m : ℝ) * num₃ ^ 2) by
    field_simp [hm_pos.ne', hnum₃_pos.ne'], abs_div, abs_mul, abs_of_nonneg (sq_nonneg lam),
    abs_of_pos (mul_pos hm_pos (sq_pos_of_pos hnum₃_pos))]
  have hden_lb : (m : ℝ) ^ 3 * (n : ℝ) ^ 4 / 4 ≤ (m : ℝ) * num₃ ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hnum₃_lb 2
    calc (m : ℝ) ^ 3 * (n : ℝ) ^ 4 / 4 = (m : ℝ) * ((m : ℝ) * (n : ℝ) ^ 2 / 2) ^ 2 := by ring
      _ ≤ (m : ℝ) * num₃ ^ 2 := mul_le_mul_of_nonneg_left hsq hm_pos.le
  have hB_den_nonneg : 0 ≤ B_den := by rw [hB_den]; positivity
  calc lam ^ 2 * |(n : ℝ) * num₂ ^ 3 - (m : ℝ) * num₃ ^ 2| / ((m : ℝ) * num₃ ^ 2)
      ≤ lam ^ 2 * (B_den * (n : ℝ) ^ 3) / ((m : ℝ) ^ 3 * (n : ℝ) ^ 4 / 4) := by gcongr
    _ = (4 * lam ^ 2 * B_den / (m : ℝ) ^ 3) / (n : ℝ) := by field_simp [hm_pos.ne', hn_pos.ne']

/-- **Quantitative `O(1 / n)` Uniform Approximation of Toda for Generalized Attractive Tails.** -/
theorem exists_lambdaNormalForm_generalizedMljPotential_sub_todaPotential_le
    {ε₀ a lam : ℝ} {m : ℕ} {φ : ℝ → ℝ} {I : Set ℝ}
    (hε₀ : ε₀ ≠ 0) (ha : a ≠ 0) (hlam : lam ≠ 0) (hm : 0 < m)
    (hφ : AnalyticAt ℝ φ 1) (hφ1 : φ 1 = 1) (hφ' : deriv φ 1 = -(m : ℝ))
    (hI : Bornology.IsBounded I) :
    ∃ C > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ ξ ∈ I,
      |lambdaNormalForm lam (generalizedMljPotential ε₀ a n m φ) a ξ - todaPotential lam ξ| ≤
        C / (n : ℝ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  obtain ⟨R, hR_nonneg, hR⟩ := bounded_abs_le_const hI
  obtain ⟨δ₀, hδ₀_pos, Cφ, hCφ_nonneg, hφ_tay⟩ := exists_abs_sub_linear_le_sq_of_analyticAt hφ
  set A₂ := iteratedDeriv 2 φ 1; set A₃ := iteratedDeriv 3 φ 1
  set M := |lam| * R; have hM_nonneg : 0 ≤ M := by positivity
  set δ₁ := min (1 / 2 : ℝ) δ₀; have hδ₁_pos : 0 < δ₁ := lt_min (by norm_num) hδ₀_pos
  set B_den := |(-6 * (m : ℝ) ^ 3 + 3 * (m : ℝ) ^ 2 * ((m : ℝ) - A₂))| +
    |3 * (m : ℝ) * ((m : ℝ) - A₂) ^ 2 - 9 * (m : ℝ) ^ 3 -
      2 * (m : ℝ) ^ 2 * (2 * (m : ℝ) + A₃)| +
    |((m : ℝ) - A₂) ^ 3 - 6 * (m : ℝ) ^ 2 * (2 * (m : ℝ) + A₃)| +
    |(m : ℝ) * (2 * (m : ℝ) + A₃) ^ 2|
  set C_s := (2 * |2 * (m : ℝ) + A₂| + 2 * |2 * (m : ℝ) + A₃|) / m
  set C_exp := Real.exp (M + 1) * (C_s * M + 8 * M ^ 2)
  set C_tail := C_s * M + 4 * Cφ * M ^ 2 / m
  set C_num := C_exp + C_tail; set M_toda := Real.exp M + M + 1
  set C_den := 4 * lam ^ 2 * B_den / (m : ℝ) ^ 3
  set C := 2 * (C_num * lam ^ 2 + M_toda * C_den) / (lam ^ 2) ^ 2 + 1
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt
    (max ((2 * |m - A₂| + 2 * |2 * m + A₃| + 12 * m) / m)
      (max (2 * (M + 1) / δ₁) (max (8 * B_den / (m : ℝ) ^ 3) (C_s * M + 8 * M ^ 2))))
  refine ⟨C, by positivity, max (m + 2) (N₁ + 1), fun n hn ξ hξ ↦ ?_⟩
  have hmn : m < n := by omega
  have hn1_gt : (N₁ : ℝ) < n := by exact_mod_cast (by omega : N₁ < n)
  have hn_ge_one : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn_pos : (0 : ℝ) < n := zero_lt_one.trans_le hn_ge_one
  have hsub_ne : (n : ℝ) - m ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hmn.ne')
  have hN_bound1 := (le_max_left _ _).trans_lt (hN₁.trans hn1_gt)
  have hN_bound2 := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt (hN₁.trans hn1_gt)
  have hN_bound3 :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans_lt
      (hN₁.trans hn1_gt)
  have hN_bound4 :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans_lt
      (hN₁.trans hn1_gt)
  have hm_mul_n : 2 * |m - A₂| + 2 * |2 * m + A₃| + 12 * m < (m : ℝ) * n := by
    have := (div_lt_iff₀ hm_pos).mp hN_bound1; linarith
  set num₂ := (m : ℝ) * ((n : ℝ) + 1) - A₂
  set num₃ := (m : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2) + A₃
  have hnum₂_eq : num₂ = (m : ℝ) * n + ((m : ℝ) - A₂) := by ring
  have hnum₃_eq : num₃ = (m : ℝ) * (n : ℝ) ^ 2 + 3 * (m : ℝ) * n + (2 * (m : ℝ) + A₃) := by ring
  have hma2_le : |m - A₂| ≤ (m : ℝ) * n / 2 := by linarith [abs_nonneg (2 * (m : ℝ) + A₃)]
  have h2ma3_le : |2 * (m : ℝ) + A₃| ≤ (m : ℝ) * n / 2 := by linarith [abs_nonneg ((m : ℝ) - A₂)]
  have hnum₂_pos : (m : ℝ) * n / 2 ≤ num₂ := by rw [hnum₂_eq]; linarith [neg_abs_le ((m : ℝ) - A₂)]
  have hnum₂_ub : num₂ ≤ 2 * (m : ℝ) * n := by rw [hnum₂_eq]; linarith [le_abs_self ((m : ℝ) - A₂)]
  have hnum₃_lb : (m : ℝ) * (n : ℝ) ^ 2 / 2 ≤ num₃ := by
    rw [hnum₃_eq]
    have hmn_le_sq : (m : ℝ) * n ≤ (m : ℝ) * (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith) hm_pos.le
    linarith [neg_abs_le (2 * (m : ℝ) + A₃), (by positivity : 0 ≤ 3 * (m : ℝ) * n)]
  have hnum₃_pos : 0 < num₃ := lt_of_lt_of_le (by positivity) hnum₃_lb
  set s_n := num₂ / num₃
  have hs_pos : 0 < s_n := div_pos (lt_of_lt_of_le (by positivity) hnum₂_pos) hnum₃_pos
  have hs_ub : s_n ≤ 2 / (n : ℝ) := by
    have h3 : (m : ℝ) * (n : ℝ) ^ 2 ≤ num₃ := by
      rw [hnum₃_eq]; linarith [neg_abs_le (2 * (m : ℝ) + A₃)]
    exact (div_le_iff₀ hnum₃_pos).mpr (calc num₂ ≤ 2 * (m : ℝ) * n := hnum₂_ub
      _ = 2 / (n : ℝ) * ((m : ℝ) * (n : ℝ) ^ 2) := by field_simp
      _ ≤ 2 / (n : ℝ) * num₃ := mul_le_mul_of_nonneg_left h3 (by positivity))
  have hns_err : |(n : ℝ) * s_n - 1| ≤ C_s / (n : ℝ) := by
    have hid : (n : ℝ) * s_n - 1 = (-(2 * (m : ℝ) + A₂) * n - (2 * (m : ℝ) + A₃)) / num₃ := by
      dsimp [s_n]; rw [← mul_div_assoc, div_sub_one hnum₃_pos.ne', hnum₂_eq, hnum₃_eq]; ring_nf
    rw [hid, abs_div, abs_of_pos hnum₃_pos]
    have htop : |-(2 * (m : ℝ) + A₂) * n - (2 * (m : ℝ) + A₃)| ≤
        (|2 * (m : ℝ) + A₂| + |2 * (m : ℝ) + A₃|) * n := by
      have htri := abs_add_le (-(2 * (m : ℝ) + A₂) * n) (-(2 * (m : ℝ) + A₃))
      rw [abs_mul, abs_neg, abs_neg, abs_of_pos hn_pos, ← sub_eq_add_neg] at htri
      have hadd := mul_le_mul_of_nonneg_left hn_ge_one (abs_nonneg (2 * (m : ℝ) + A₃))
      linarith
    calc |-(2 * (m : ℝ) + A₂) * n - (2 * (m : ℝ) + A₃)| / num₃
        ≤ ((|2 * (m : ℝ) + A₂| + |2 * (m : ℝ) + A₃|) * n) / ((m : ℝ) * (n : ℝ) ^ 2 / 2) :=
          div_le_div₀ (by positivity) htop (by positivity) hnum₃_lb
      _ = C_s / (n : ℝ) := by dsimp [C_s]; field_simp [hm_pos.ne', hn_pos.ne']
  obtain ⟨hd2, hd3⟩ := iteratedDeriv_two_three_generalizedMljReducedPotential_one n m hφ
  rw [funext (generalizedMljPotential_def ε₀ a n m φ), lambdaNormalForm_scaleReduced hε₀ ha
    (generalizedMljReducedPotential_one hφ1 hmn.ne), hd2, hd3]
  set u_n := s_n * (lam * ξ)
  have hlamξ : |lam * ξ| ≤ M := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hR ξ hξ) (abs_nonneg lam)
  have hu_abs : |u_n| ≤ 2 * M / (n : ℝ) := by
    rw [abs_mul, abs_of_pos hs_pos]
    exact (mul_le_mul hs_ub hlamξ (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hu_lt_δ₁ : |u_n| ≤ δ₁ := by
    have h2 : 2 * (M + 1) / (n : ℝ) ≤ δ₁ := by
      rw [div_le_iff₀ hn_pos]; linarith [(div_lt_iff₀ hδ₁_pos).mp hN_bound2]
    exact hu_abs.trans ((div_le_div_of_nonneg_right (by linarith) hn_pos.le).trans h2)
  have hu_half : |u_n| ≤ 1 / 2 := hu_lt_δ₁.trans (min_le_left _ _)
  have hu_δ₀ : |u_n| ≤ δ₀ := hu_lt_δ₁.trans (min_le_right _ _)
  have h1mu_pos : 0 < 1 - u_n := by linarith [(abs_le.mp hu_half).2]
  have harg_eq : 1 + lam * ((n : ℝ) * num₂ / ((n : ℝ) - m)) * ξ /
      (-(n : ℝ) * num₃ / ((n : ℝ) - m)) = 1 - u_n := by
    dsimp [u_n, s_n]; field_simp [hn_pos.ne', hsub_ne, hnum₃_pos.ne']; ring
  set Num_n := (1 - u_n) ^ (-(n : ℤ)) - ((n : ℝ) / m) * (φ (1 - u_n) - 1) - 1
  set Den_n := lam ^ 2 * ((n : ℝ) * num₂ ^ 3 / ((m : ℝ) * num₃ ^ 2))
  have hquot_eq : (generalizedMljReducedPotential n m φ
      (1 + lam * ((n : ℝ) * num₂ / ((n : ℝ) - m)) * ξ /
        (-(n : ℝ) * num₃ / ((n : ℝ) - m))) + 1) /
      (lam ^ 2 * ((n : ℝ) * num₂ / ((n : ℝ) - m)) ^ 3 /
        (-(n : ℝ) * num₃ / ((n : ℝ) - m)) ^ 2) = Num_n / Den_n := by
    rw [harg_eq, generalizedMljReducedPotential_def]; dsimp [Num_n, Den_n]
    have hnum2_ne : num₂ ≠ 0 := (lt_of_lt_of_le (by positivity) hnum₂_pos).ne'
    have heq_sub : ((m : ℝ) * (1 - u_n) ^ (-(n : ℤ)) - (n : ℝ) * φ (1 - u_n)) / ((n : ℝ) - m) +
        1 = (m : ℝ) / ((n : ℝ) - m) *
          ((1 - u_n) ^ (-(n : ℤ)) - ((n : ℝ) / m) * (φ (1 - u_n) - 1) - 1) := by
      field_simp [hm_pos.ne', hsub_ne]; ring
    rw [heq_sub]; field_simp [hlam, hn_pos.ne', hm_pos.ne', hsub_ne, hnum2_ne, hnum₃_pos.ne']
  rw [hquot_eq, todaPotential_def]
  have hzpow_exp : (1 - u_n) ^ (-(n : ℤ)) = Real.exp (-(n : ℝ) * Real.log (1 - u_n)) := by
    rw [← Real.rpow_intCast (1 - u_n) (-(n : ℤ)), Real.rpow_def_of_pos h1mu_pos]
    norm_cast; ring_nf
  have hp_ns : |((n : ℝ) * s_n - 1) * (lam * ξ)| ≤ C_s * M / (n : ℝ) := by
    rw [abs_mul]
    exact (mul_le_mul hns_err hlamξ (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hexp_arg_err : |-(n : ℝ) * Real.log (1 - u_n) - lam * ξ| ≤
      (C_s * M + 8 * M ^ 2) / (n : ℝ) := by
    have hlog := abs_log_one_add_sub_le (h := -u_n) (by simpa using hu_half)
    rw [show -(n : ℝ) * Real.log (1 - u_n) - lam * ξ =
      -(n : ℝ) * (Real.log (1 + -u_n) - -u_n) + ((n : ℝ) * s_n - 1) * (lam * ξ) by
      rw [sub_eq_add_neg 1 u_n]; dsimp [u_n]; ring]
    have hp1 : |-(n : ℝ) * (Real.log (1 + -u_n) - -u_n)| ≤ 8 * M ^ 2 / (n : ℝ) := by
      rw [abs_mul, abs_neg, abs_of_pos hn_pos]
      have hsq : (-u_n) ^ 2 ≤ (2 * M / (n : ℝ)) ^ 2 := by
        rw [neg_sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu_abs 2
      exact (mul_le_mul_of_nonneg_left hlog hn_pos.le).trans
        ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq zero_le_two) hn_pos.le).trans_eq
          (by field_simp [hn_pos.ne']; linarith))
    have htri := abs_add_le (-(n : ℝ) * (Real.log (1 + -u_n) - -u_n))
      (((n : ℝ) * s_n - 1) * (lam * ξ))
    have hsum : 8 * M ^ 2 / (n : ℝ) + C_s * M / (n : ℝ) = (C_s * M + 8 * M ^ 2) / (n : ℝ) := by ring
    linarith
  have hexp_arg_bdd : |-(n : ℝ) * Real.log (1 - u_n)| ≤ M + 1 := by
    have h1 : (C_s * M + 8 * M ^ 2) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hN_bound4.le
    have htri := abs_add_le (-(n : ℝ) * Real.log (1 - u_n) - lam * ξ) (lam * ξ)
    rw [show (-(n : ℝ) * Real.log (1 - u_n) - lam * ξ) + lam * ξ =
      -(n : ℝ) * Real.log (1 - u_n) by ring] at htri
    linarith
  have hexp_err : |(1 - u_n) ^ (-(n : ℤ)) - Real.exp (lam * ξ)| ≤ C_exp / (n : ℝ) := by
    rw [hzpow_exp]
    exact (abs_exp_sub_exp_le hexp_arg_bdd (by linarith)).trans
      ((mul_le_mul_of_nonneg_left hexp_arg_err (Real.exp_pos _).le).trans_eq
        (by dsimp [C_exp]; ring))
  have htail_err : |-((n : ℝ) / m) * (φ (1 - u_n) - 1) - (-(lam * ξ))| ≤ C_tail / (n : ℝ) := by
    have ht' : |φ (1 - u_n) - 1 - (m : ℝ) * u_n| ≤ Cφ * u_n ^ 2 := by
      simpa [sub_eq_add_neg, hφ1, hφ'] using hφ_tay (-u_n) (by simpa using hu_δ₀)
    rw [show -((n : ℝ) / m) * (φ (1 - u_n) - 1) - (-(lam * ξ)) =
      -((n : ℝ) / m) * (φ (1 - u_n) - 1 - (m : ℝ) * u_n) - ((n : ℝ) * s_n - 1) * (lam * ξ) by
      dsimp [u_n]; field_simp [hm_pos.ne']; ring]
    have htri := abs_add_le (-((n : ℝ) / m) * (φ (1 - u_n) - 1 - (m : ℝ) * u_n))
      (-(((n : ℝ) * s_n - 1) * (lam * ξ)))
    rw [abs_neg, ← sub_eq_add_neg] at htri
    have hp1 : |-((n : ℝ) / m) * (φ (1 - u_n) - 1 - (m : ℝ) * u_n)| ≤
        (4 * Cφ * M ^ 2 / m) / (n : ℝ) := by
      rw [abs_mul, abs_neg, abs_of_pos (div_pos hn_pos hm_pos)]
      have hsq : u_n ^ 2 ≤ (2 * M / (n : ℝ)) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu_abs 2
      exact (mul_le_mul_of_nonneg_left ht' (div_pos hn_pos hm_pos).le).trans
        ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq hCφ_nonneg)
          (div_pos hn_pos hm_pos).le).trans_eq
          (by field_simp [hm_pos.ne', hn_pos.ne']; norm_num; ring))
    have hsum : (4 * Cφ * M ^ 2 / m) / (n : ℝ) + C_s * M / (n : ℝ) = C_tail / (n : ℝ) := by
      dsimp [C_tail]; ring
    linarith [htri, hp1, hp_ns, hsum]
  have hnum_err : |Num_n - (Real.exp (lam * ξ) - lam * ξ - 1)| ≤ C_num / (n : ℝ) := by
    rw [show Num_n - (Real.exp (lam * ξ) - lam * ξ - 1) =
      ((1 - u_n) ^ (-(n : ℤ)) - Real.exp (lam * ξ)) +
        (-((n : ℝ) / m) * (φ (1 - u_n) - 1) - (-(lam * ξ))) by dsimp [Num_n]; ring]
    have hsum : C_exp / (n : ℝ) + C_tail / (n : ℝ) = C_num / (n : ℝ) := by dsimp [C_num]; ring
    linarith [abs_add_le ((1 - u_n) ^ (-(n : ℤ)) - Real.exp (lam * ξ))
      (-((n : ℝ) / m) * (φ (1 - u_n) - 1) - (-(lam * ξ))), hsum]
  have hden_err : |Den_n - lam ^ 2| ≤ C_den / (n : ℝ) :=
    generalizedMlj_den_err_bound hm_pos hn_ge_one rfl hnum₂_eq hnum₃_eq hnum₃_lb
  have hden_half : lam ^ 2 / 2 ≤ Den_n := by
    have h1 : C_den / (n : ℝ) ≤ lam ^ 2 / 2 := (div_le_iff₀ hn_pos).mpr
      ((by dsimp [C_den]; ring : C_den = (lam ^ 2 / 2) * (8 * B_den / (m : ℝ) ^ 3)).trans_le
        (mul_le_mul_of_nonneg_left hN_bound3.le (by positivity)))
    linarith [(abs_le.mp (hden_err.trans h1)).1]
  have hm_toda : |Real.exp (lam * ξ) - lam * ξ - 1| ≤ M_toda := by
    have ha1 := abs_add_le (Real.exp (lam * ξ) - lam * ξ) (-1 : ℝ)
    have ha2 := abs_add_le (Real.exp (lam * ξ)) (-(lam * ξ))
    rw [abs_neg, abs_one] at ha1; rw [abs_neg] at ha2
    rw [sub_eq_add_neg (Real.exp (lam * ξ) - lam * ξ) 1]
    rw [sub_eq_add_neg (Real.exp (lam * ξ)) (lam * ξ)] at ha1 ⊢
    have h2 : |Real.exp (lam * ξ)| ≤ Real.exp M :=
      (abs_of_pos (Real.exp_pos _)).trans_le (Real.exp_le_exp.mpr (abs_le.mp hlamξ).2)
    dsimp [M_toda]; linarith
  exact (abs_div_sub_div_le (sq_pos_of_ne_zero hlam) hden_half).trans
    ((by gcongr : _ ≤ 2 * ((C_num / (n : ℝ)) * lam ^ 2 + M_toda * (C_den / (n : ℝ))) /
      (lam ^ 2) ^ 2).trans ((by ring : _ = (2 * (C_num * lam ^ 2 + M_toda * C_den) /
      (lam ^ 2) ^ 2) / (n : ℝ)).trans_le
      (div_le_div_of_nonneg_right (by dsimp [C]; linarith) hn_pos.le)))

/-- Boundedness of the pointwise approximation errors on a bounded set `I ⊆ ℝ`. -/
theorem bddAbove_abs_lambdaNormalForm_generalizedMljPotential_sub_todaPotential
    {ε₀ a lam : ℝ} {m : ℕ} {φ : ℝ → ℝ} {I : Set ℝ}
    (hε₀ : ε₀ ≠ 0) (ha : a ≠ 0) (hlam : lam ≠ 0) (hm : 0 < m)
    (hφ : AnalyticAt ℝ φ 1) (hφ1 : φ 1 = 1) (hφ' : deriv φ 1 = -(m : ℝ))
    (hI : Bornology.IsBounded I) :
    ∀ᶠ n : ℕ in Filter.atTop, BddAbove ((fun ξ ↦ |lambdaNormalForm lam
      (generalizedMljPotential ε₀ a n m φ) a ξ - todaPotential lam ξ|) '' I) :=
  bddAbove_abs_image_of_inv_nat
    (exists_lambdaNormalForm_generalizedMljPotential_sub_todaPotential_le
      hε₀ ha hlam hm hφ hφ1 hφ' hI)

/-- **Asymptotic `O(1 / n)` Supremum Error for Generalized Attractive Tails.** -/
theorem sSup_abs_lambdaNormalForm_generalizedMljPotential_sub_todaPotential_isBigO
    {ε₀ a lam : ℝ} {m : ℕ} {φ : ℝ → ℝ} {I : Set ℝ}
    (hε₀ : ε₀ ≠ 0) (ha : a ≠ 0) (hlam : lam ≠ 0) (hm : 0 < m)
    (hφ : AnalyticAt ℝ φ 1) (hφ1 : φ 1 = 1) (hφ' : deriv φ 1 = -(m : ℝ))
    (hIne : I.Nonempty) (hI : Bornology.IsBounded I) :
    (fun n : ℕ ↦ sSup ((fun ξ ↦ |lambdaNormalForm lam
      (generalizedMljPotential ε₀ a n m φ) a ξ - todaPotential lam ξ|) '' I)) =O[Filter.atTop]
      (fun n : ℕ ↦ (1 : ℝ) / n) :=
  sSup_abs_image_isBigO_of_inv_nat hIne
    (exists_lambdaNormalForm_generalizedMljPotential_sub_todaPotential_le
      hε₀ ha hlam hm hφ hφ1 hφ' hI)

/-- **Uniform Convergence to Toda for Generalized Attractive Tails.** -/
theorem tendstoUniformlyOn_lambdaNormalForm_generalizedMljPotential
    {ε₀ a lam : ℝ} {m : ℕ} {φ : ℝ → ℝ} {I : Set ℝ}
    (hε₀ : ε₀ ≠ 0) (ha : a ≠ 0) (hlam : lam ≠ 0) (hm : 0 < m)
    (hφ : AnalyticAt ℝ φ 1) (hφ1 : φ 1 = 1) (hφ' : deriv φ 1 = -(m : ℝ))
    (hI : Bornology.IsBounded I) :
    TendstoUniformlyOn (fun n : ℕ ↦ lambdaNormalForm lam (generalizedMljPotential ε₀ a n m φ) a)
      (todaPotential lam) Filter.atTop I :=
  tendstoUniformlyOn_of_inv_nat
    (exists_lambdaNormalForm_generalizedMljPotential_sub_todaPotential_le
      hε₀ ha hlam hm hφ hφ1 hφ' hI)

end GeneralizedTail

end Papers.arxiv_2307_00596
