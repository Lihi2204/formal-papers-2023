module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Imre Fekete, Lajos Lóczi, "Linear multistep
   methods with repeated global Richardson extrapolation", arXiv:2307.01345 (v2),
   https://arxiv.org/abs/2307.01345. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.Adams
public import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.BDF
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.LinearAlgebra.Lagrange

/-!
# General Adams–Bashforth, Adams–Moulton, and BDF Base Method Families

Construction, consistency orders, uniqueness characterizations, concrete low-step specializations,
and strict characteristic root structure (zero-stability and unique unimodular root at $1$) for the
three canonical $k$-step linear multistep families studied in `arXiv:2307.01345v2`:

1. Explicit $k$-step Adams–Bashforth methods `abGeneral k` ($k \ge 1$, order $k$).
2. Implicit $k$-step Adams–Moulton methods `amGeneral k` ($k \ge 1$, order $k + 1$).
3. Implicit $k$-step Backward Differentiation Formula methods `bdfGeneral k` ($k \ge 1$, order $k$,
   strict root condition and zero-stability for $1 \le k \le 6$, and zero-instability at $k = 7$).

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2307_01345.abGeneral`: general $k$-step explicit Adams–Bashforth method via
  Lagrange quadrature weights `abGeneralLagWeight`.
- `Papers.arxiv_2307_01345.isConsistentOfOrder_abGeneral`,
  `Papers.arxiv_2307_01345.abGeneral_strict_root_structure`,
  `Papers.arxiv_2307_01345.isZeroStable_abGeneral`: order-$k$ consistency, strict root condition,
  and zero-stability of `abGeneral k` for $k \ge 1$.
- `Papers.arxiv_2307_01345.amGeneral`: general $k$-step implicit Adams–Moulton method via
  Lagrange quadrature weights `amGeneralBeta`.
- `Papers.arxiv_2307_01345.isConsistentOfOrder_amGeneral`,
  `Papers.arxiv_2307_01345.amGeneral_strict_root_structure`,
  `Papers.arxiv_2307_01345.isZeroStable_amGeneral`: order-$(k + 1)$ consistency, strict root
  condition, and zero-stability of `amGeneral k` for $k \ge 1$.
- `Papers.arxiv_2307_01345.bdfGeneral`: general normalized $k$-step BDF method with harmonic
  normalizer `bdfHarmonic k`.
- `Papers.arxiv_2307_01345.isConsistentOfOrder_bdfGeneral`: order-$k$ consistency of
  `bdfGeneral k` for every $k \ge 1$.
- `Papers.arxiv_2307_01345.bdfGeneral_strict_root_structure`,
  `Papers.arxiv_2307_01345.satisfiesDahlquistRootCondition_bdfGeneral`,
  `Papers.arxiv_2307_01345.isZeroStable_bdfGeneral`: strict root structure, Dahlquist root
  condition, and zero-stability of `bdfGeneral k` for $1 \le k \le 6$.

## Source correspondence

- `FL_ArXiv.tex` (`arXiv:2307.01345v2`):
  - Subsection `\label{sec:notation}` ($k$-step $\mathrm{AB}k$, $\mathrm{AM}k$, $\mathrm{BDF}k$
    notation): `abGeneral`, `amGeneral`, `bdfGeneral`, `abGeneral_one`, `abGeneral_two`,
    `abGeneral_three`, `amGeneral_one`, `bdfGeneral_one`, `bdfGeneral_two`, `bdfGeneral_three`.
  - Section `\label{secconv}` and Corollary `\label{maincorollary}` (assumptions `\boxed{a2}` and
    `\boxed{a4}` for $\mathrm{AB}k$, $\mathrm{AM}k$, and $\mathrm{BDF}k$ with $2 \le k \le 6$):
    `isConsistentOfOrder_abGeneral`, `abGeneral_strict_root_structure`, `isZeroStable_abGeneral`,
    `isConsistentOfOrder_amGeneral`, `amGeneral_strict_root_structure`, `isZeroStable_amGeneral`,
    `isConsistentOfOrder_bdfGeneral`, `bdfGeneral_strict_root_structure`, `isZeroStable_bdfGeneral`.
  - Section `\label{seclinstab}` (base methods for linear stability of
    $\mathrm{LMM}$-$\mathrm{RGRE}$): `rhoPoly_abGeneral`, `rhoPoly_amGeneral`,
    `rhoPoly_bdfGeneral`, `sigmaPoly_bdfGeneral`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2307_01345

open Polynomial

section LagrangeAdamsHelpers

/-- Injective uniform grid node embedding `i ↦ (i : ℝ)` on `Fin m`. -/
def lmmNode (m : ℕ) : Fin m ↪ ℝ :=
  ⟨fun i ↦ ((i : ℕ) : ℝ), fun _ _ h ↦ Fin.ext (Nat.cast_injective h)⟩

/-- Definitional unfolding of `lmmNode`. -/
lemma lmmNode_def (m : ℕ) :
    lmmNode m = ⟨fun i ↦ ((i : ℕ) : ℝ), fun _ _ h ↦ Fin.ext (Nat.cast_injective h)⟩ := by rfl

@[simp, grind =] lemma lmmNode_apply (m : ℕ) (i : Fin m) :
    lmmNode m i = ((i : ℕ) : ℝ) := by rfl

private lemma injOn_fin_node (m : ℕ) :
    Set.InjOn (fun i : Fin m ↦ ((i : ℕ) : ℝ)) (↑(Finset.univ : Finset (Fin m))) :=
  fun _ _ _ _ h ↦ Fin.ext (Nat.cast_injective h)

private lemma poly_continuous (Q : ℝ[X]) : Continuous (fun s : ℝ ↦ Q.eval s) := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    have h : Continuous (fun s : ℝ ↦ p.eval s + q.eval s) := hp.add hq
    exact h.congr fun s ↦ (eval_add).symm
  | monomial n a =>
    have h : Continuous (fun s : ℝ ↦ a * s ^ n) := continuous_const.mul (continuous_pow n)
    exact h.congr fun s ↦ (eval_monomial).symm

private lemma poly_hasDerivAt (Q : ℝ[X]) (x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Q.eval s) (Q.derivative.eval x) x := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [derivative_add, eval_add]
    exact (hp.add hq).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ eval_add)
  | monomial n a =>
    cases n with
    | zero => simpa using hasDerivAt_const x a
    | succ n =>
      simpa [eval_monomial, derivative_monomial, mul_assoc, mul_left_comm] using
        (hasDerivAt_pow (n + 1) x).const_mul a

private lemma degree_derivative_lt_fin_card {m : ℕ} {P : ℝ[X]} (hP : P.degree ≤ m) :
    P.derivative.degree < (Finset.univ : Finset (Fin m)).card := by
  rw [Finset.card_univ, Fintype.card_fin]
  by_cases hP' : P.derivative = 0
  · rw [hP', degree_zero]
    exact WithBot.bot_lt_coe m
  · have hnat_ne : P.natDegree ≠ 0 := by
      intro h0
      rw [eq_C_of_natDegree_eq_zero h0, derivative_C] at hP'
      exact hP' rfl
    have hnat_le : P.natDegree ≤ m := natDegree_le_iff_degree_le.mpr hP
    have hlt : P.derivative.natDegree < m :=
      lt_of_lt_of_le (natDegree_derivative_lt hnat_ne) hnat_le
    rw [degree_eq_natDegree hP']
    exact Nat.cast_lt.mpr hlt

private lemma lagrange_quadrature_eq_sub (m : ℕ) (a b : ℝ) {P : ℝ[X]} (hP : P.degree ≤ m) :
    P.eval b - P.eval a =
      ∑ j : Fin m,
        (∫ s in a..b,
          (Lagrange.basis Finset.univ (fun i : Fin m ↦ ((i : ℕ) : ℝ)) j).eval s) *
        P.derivative.eval ((j : ℕ) : ℝ) := by
  have hdeg := degree_derivative_lt_fin_card hP
  have hinterp : P.derivative =
      ∑ j : Fin m, C (P.derivative.eval ((j : ℕ) : ℝ)) *
        Lagrange.basis Finset.univ (fun i : Fin m ↦ ((i : ℕ) : ℝ)) j := by
    simpa [Lagrange.interpolate_apply] using Lagrange.eq_interpolate (injOn_fin_node m) hdeg
  have hftc : ∫ s in a..b, P.derivative.eval s = P.eval b - P.eval a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ poly_hasDerivAt P x) ((poly_continuous P.derivative).intervalIntegrable a b)
  rw [← hftc]
  have heval : (fun s : ℝ ↦ P.derivative.eval s) = fun s : ℝ ↦
      ∑ j : Fin m,
        (Lagrange.basis Finset.univ (fun i : Fin m ↦ ((i : ℕ) : ℝ)) j).eval s *
          P.derivative.eval ((j : ℕ) : ℝ) := by
    ext s
    conv_lhs => rw [hinterp]
    rw [eval_finsetSum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [eval_mul, eval_C, mul_comm]
  rw [heval, intervalIntegral.integral_finsetSum]
  · exact Finset.sum_congr rfl fun j _ ↦ intervalIntegral.integral_mul_const _ _
  · intro j _
    exact ((poly_continuous (Lagrange.basis Finset.univ (fun i : Fin m ↦ ((i : ℕ) : ℝ)) j)).mul
      continuous_const).intervalIntegrable a b

private noncomputable def polyAntideriv (Q : ℝ[X]) : ℝ[X] :=
  ∑ n ∈ Finset.range (Q.natDegree + 1), C (Q.coeff n / ((n + 1 : ℕ) : ℝ)) * X ^ (n + 1)

private lemma derivative_polyAntideriv (Q : ℝ[X]) : (polyAntideriv Q).derivative = Q := by
  rw [polyAntideriv, derivative_sum]
  have hterm : ∀ n ∈ Finset.range (Q.natDegree + 1),
      (C (Q.coeff n / ((n + 1 : ℕ) : ℝ)) * X ^ (n + 1)).derivative = C (Q.coeff n) * X ^ n := by
    intro n _
    have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    rw [derivative_C_mul, derivative_X_pow, Nat.add_sub_cancel, ← mul_assoc, ← map_mul,
      div_mul_cancel₀ _ hn]
  rw [Finset.sum_congr rfl hterm]
  simpa [C_mul_X_pow_eq_monomial] using (as_sum_range Q).symm

private lemma degree_polyAntideriv_le {Q : ℝ[X]} {m : ℕ} (hQ : Q.natDegree < m) :
    (polyAntideriv Q).degree ≤ m := by
  refine (degree_sum_le _ _).trans (Finset.sup_le fun n hn ↦ ?_)
  have hnlt : n < Q.natDegree + 1 := Finset.mem_range.mp hn
  have hle : n + 1 ≤ m := by omega
  exact (degree_C_mul_X_pow_le (n + 1) _).trans (Nat.cast_le.mpr hle)

private lemma multistepDefect_adamsMethod_zero_one {k : ℕ} (hk : 1 ≤ k)
    (beta : Fin (k + 1) → ℝ) (y y' : ℝ → ℝ) :
    (LinearMultistep.adamsMethod k beta).multistepDefect y y' 0 1 =
      (y (k : ℝ) - y ((k - 1 : ℕ) : ℝ)) - ∑ j : Fin (k + 1), beta j * y' ((j : ℕ) : ℝ) := by
  rw [LinearMultistep.multistepDefect_apply]
  simp only [LinearMultistep.adamsMethod_alpha, LinearMultistep.adamsMethod_beta,
    zero_add, mul_one, one_mul, smul_eq_mul, Finset.sum_sub_distrib]
  congr 1
  rw [Fin.sum_univ_castSucc, LinearMultistep.adamsAlpha_last, Fin.val_last, one_mul]
  simp only [Fin.val_castSucc]
  have hinit : (∑ j : Fin k, LinearMultistep.adamsAlpha k (Fin.castSucc j) * y ((j : ℕ) : ℝ)) =
      -y ((k - 1 : ℕ) : ℝ) := by
    rw [Finset.sum_eq_single ⟨k - 1, by omega⟩]
    · have hpred : Fin.castSucc (⟨k - 1, by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ := rfl
      rw [hpred, LinearMultistep.adamsAlpha_pred hk, neg_one_mul]
    · intro j _ hj
      have hjlt : (j : ℕ) + 1 < k := by
        have hne : (j : ℕ) ≠ k - 1 := fun h ↦ hj (Fin.ext h)
        have := j.isLt; omega
      rw [LinearMultistep.adamsAlpha_of_lt_pred hjlt, zero_mul]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  rw [hinit]; ring

private lemma adamsMethod_strict_root_structure {k : ℕ} (hk : 1 ≤ k) (beta : Fin (k + 1) → ℝ) :
    (∀ ζ : ℂ, aeval ζ (LinearMultistep.adamsMethod k beta).rhoPoly = 0 →
      ‖ζ‖ ≤ 1 ∧ (‖ζ‖ = 1 → ζ = 1)) ∧
    aeval (1 : ℂ) (LinearMultistep.adamsMethod k beta).rhoPoly = 0 ∧
    aeval (1 : ℂ) (LinearMultistep.adamsMethod k beta).rhoPoly.derivative ≠ 0 := by
  have hρ := LinearMultistep.rhoPoly_adamsMethod hk beta
  have hfact : ∀ ζ : ℂ, aeval ζ (LinearMultistep.adamsMethod k beta).rhoPoly =
      ζ ^ (k - 1) * (ζ - 1) := by
    intro ζ
    rw [hρ, map_sub, map_pow, map_pow, aeval_X, ← Nat.sub_add_cancel hk, pow_succ,
      Nat.add_sub_cancel]
    ring
  refine ⟨fun ζ hζ ↦ ?_, by rw [hfact]; ring, ?_⟩
  · rw [hfact] at hζ
    rcases mul_eq_zero.mp hζ with hpow | hsub
    · rw [eq_zero_of_pow_eq_zero hpow]
      exact ⟨by simp, fun h1 ↦ by norm_num at h1⟩
    · rw [sub_eq_zero.mp hsub]
      exact ⟨by simp, fun _ ↦ rfl⟩
  · rw [hρ, derivative_sub]
    rcases eq_or_lt_of_le hk with rfl | hk2
    · simp
    · rw [derivative_X_pow, derivative_X_pow]
      simp only [map_sub, map_mul, map_pow, aeval_X, one_pow, mul_one, map_natCast]
      rw [Nat.cast_sub hk]
      norm_num

end LagrangeAdamsHelpers

section GeneralAdamsBashforth

/-- Lag-indexed Lagrange quadrature weight
$b_\ell = \int_{k-1}^k L_{k - 1 - \ell}(s)\,ds$ for the $k$-step explicit Adams–Bashforth method
($\ell \in \mathrm{Fin}\,k$). -/
noncomputable def abGeneralLagWeight (k : ℕ) (ℓ : Fin k) : ℝ :=
  ∫ s in ((k - 1 : ℕ) : ℝ)..(k : ℝ),
    (Lagrange.basis Finset.univ (fun j : Fin k ↦ ((j : ℕ) : ℝ))
      ⟨k - 1 - (ℓ : ℕ), by have := ℓ.isLt; omega⟩).eval s

/-- Definitional unfolding of `abGeneralLagWeight`. -/
lemma abGeneralLagWeight_def (k : ℕ) :
    abGeneralLagWeight k = fun ℓ : Fin k ↦
      ∫ s in ((k - 1 : ℕ) : ℝ)..(k : ℝ),
        (Lagrange.basis Finset.univ (fun j : Fin k ↦ ((j : ℕ) : ℝ))
          ⟨k - 1 - (ℓ : ℕ), by have := ℓ.isLt; omega⟩).eval s := by rfl

@[simp, grind =] lemma abGeneralLagWeight_apply (k : ℕ) (ℓ : Fin k) :
    abGeneralLagWeight k ℓ =
      ∫ s in ((k - 1 : ℕ) : ℝ)..(k : ℝ),
        (Lagrange.basis Finset.univ (fun j : Fin k ↦ ((j : ℕ) : ℝ))
          ⟨k - 1 - (ℓ : ℕ), by have := ℓ.isLt; omega⟩).eval s := by rfl

/-- General $k$-step explicit Adams–Bashforth linear multistep method $\mathrm{AB}k$. -/
noncomputable def abGeneral (k : ℕ) : LinearMultistep k :=
  LinearMultistep.adamsBashforth k (abGeneralLagWeight k)

/-- Definitional unfolding of `abGeneral`. -/
lemma abGeneral_def (k : ℕ) :
    abGeneral k = LinearMultistep.adamsBashforth k (abGeneralLagWeight k) := by rfl

/-- Every $k$-step Adams–Bashforth method `abGeneral k` is normalized ($\alpha_k = 1$). -/
theorem isNormalized_abGeneral (k : ℕ) : (abGeneral k).IsNormalized :=
  LinearMultistep.isNormalized_adamsBashforth k (abGeneralLagWeight k)

/-- Every $k$-step Adams–Bashforth method `abGeneral k` is explicit ($\beta_k = 0$). -/
theorem isExplicit_abGeneral (k : ℕ) : (abGeneral k).IsExplicit :=
  LinearMultistep.isExplicit_adamsBashforth k (abGeneralLagWeight k)

/-- First generating polynomial $\rho(\zeta) = \zeta^k - \zeta^{k-1}$ of `abGeneral k`
for $k \ge 1$. -/
theorem rhoPoly_abGeneral {k : ℕ} (hk : 1 ≤ k) :
    (abGeneral k).rhoPoly = X ^ k - X ^ (k - 1) :=
  LinearMultistep.rhoPoly_adamsBashforth hk (abGeneralLagWeight k)

/-- Forward-indexed $\beta$-coefficients of `abGeneral k` for $j \in \mathrm{Fin}\,k$:
$\beta_j = \int_{k-1}^k L_j(s)\,ds$. -/
theorem abGeneral_beta_castSucc (k : ℕ) (j : Fin k) :
    (abGeneral k).beta (Fin.castSucc j) =
      ∫ s in ((k - 1 : ℕ) : ℝ)..(k : ℝ),
        (Lagrange.basis Finset.univ (fun i : Fin k ↦ ((i : ℕ) : ℝ)) j).eval s := by
  rw [abGeneral_def, LinearMultistep.adamsBashforth_beta,
    LinearMultistep.adamsBashforthBeta_castSucc, abGeneralLagWeight_apply]
  have hj : (⟨k - 1 - (k - 1 - (j : ℕ)), by have := j.isLt; omega⟩ : Fin k) = j := by
    ext
    dsimp only
    have := j.isLt
    omega
  rw [hj]

/-- Strict characteristic root structure of `abGeneral k` ($k \ge 1$): all roots of $\rho$ lie in
the closed unit disk, $1$ is the unique root of modulus $1$, and $1$ is a simple root. -/
theorem abGeneral_strict_root_structure {k : ℕ} (hk : 1 ≤ k) :
    (∀ ζ : ℂ, aeval ζ (abGeneral k).rhoPoly = 0 → ‖ζ‖ ≤ 1 ∧ (‖ζ‖ = 1 → ζ = 1)) ∧
    aeval (1 : ℂ) (abGeneral k).rhoPoly = 0 ∧
    aeval (1 : ℂ) (abGeneral k).rhoPoly.derivative ≠ 0 := by
  rw [abGeneral_def, LinearMultistep.adamsBashforth_def]
  exact adamsMethod_strict_root_structure hk _

/-- The generating polynomial of `abGeneral k` satisfies the Dahlquist root condition for every
$k \ge 1$. -/
theorem satisfiesDahlquistRootCondition_abGeneral {k : ℕ} (hk : 1 ≤ k) :
    LinearMultistep.SatisfiesDahlquistRootCondition (abGeneral k).rhoPoly := by
  rw [abGeneral_def, LinearMultistep.adamsBashforth_def]
  exact LinearMultistep.satisfiesDahlquistRootCondition_adamsMethod hk _

/-- Every $k$-step Adams–Bashforth method `abGeneral k` ($k \ge 1$) is zero-stable. -/
theorem isZeroStable_abGeneral {k : ℕ} (hk : 1 ≤ k) : (abGeneral k).IsZeroStable :=
  LinearMultistep.isZeroStable_adamsBashforth hk (abGeneralLagWeight k)

/-- Every $k$-step explicit Adams–Bashforth method `abGeneral k` ($k \ge 1$) is consistent of
order $k$. -/
theorem isConsistentOfOrder_abGeneral {k : ℕ} (hk : 1 ≤ k) :
    (abGeneral k).IsConsistentOfOrder k := by
  rw [LinearMultistep.isConsistentOfOrder_iff_polynomial_defect_eq_zero]
  intro P hP
  have hdef : (abGeneral k).multistepDefect (fun τ ↦ P.eval τ)
      (fun τ ↦ P.derivative.eval τ) 0 1 =
      (P.eval (k : ℝ) - P.eval ((k - 1 : ℕ) : ℝ)) -
        ∑ j : Fin k, (abGeneral k).beta (Fin.castSucc j) * P.derivative.eval ((j : ℕ) : ℝ) := by
    conv_lhs => rw [abGeneral_def, LinearMultistep.adamsBashforth_def]
    rw [multistepDefect_adamsMethod_zero_one hk, Fin.sum_univ_castSucc,
      LinearMultistep.adamsBashforthBeta_last, zero_mul, add_zero]
    rfl
  rw [hdef, lagrange_quadrature_eq_sub k ((k - 1 : ℕ) : ℝ) (k : ℝ) hP]
  have hsum : (∑ j : Fin k, (abGeneral k).beta (Fin.castSucc j) *
        P.derivative.eval ((j : ℕ) : ℝ)) =
      ∑ j : Fin k,
        (∫ s in ((k - 1 : ℕ) : ℝ)..(k : ℝ),
          (Lagrange.basis Finset.univ (fun i : Fin k ↦ ((i : ℕ) : ℝ)) j).eval s) *
        P.derivative.eval ((j : ℕ) : ℝ) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [abGeneral_beta_castSucc]
  rw [hsum, sub_self]

/-- Uniqueness characterization of $k$-step explicit Adams–Bashforth weights ($k \ge 1$):
`adamsBashforth k bLag` has consistency order $k$ if and only if `bLag = abGeneralLagWeight k`. -/
theorem isConsistentOfOrder_adamsBashforth_iff_eq_abGeneral {k : ℕ} (hk : 1 ≤ k)
    {bLag : Fin k → ℝ} :
    (LinearMultistep.adamsBashforth k bLag).IsConsistentOfOrder k ↔
      bLag = abGeneralLagWeight k := by
  refine ⟨fun hcons ↦ funext fun ℓ ↦ ?_, fun h ↦ h ▸ isConsistentOfOrder_abGeneral hk⟩
  let j₀ : Fin k := ⟨k - 1 - (ℓ : ℕ), by have := ℓ.isLt; omega⟩
  let L : ℝ[X] := Lagrange.basis Finset.univ (fun i : Fin k ↦ ((i : ℕ) : ℝ)) j₀
  have hLdeg : L.natDegree < k := by
    dsimp only [L]
    rw [Lagrange.natDegree_basis (injOn_fin_node k) (Finset.mem_univ j₀), Finset.card_univ,
      Fintype.card_fin]
    omega
  let P : ℝ[X] := polyAntideriv L
  have hPdeg : P.degree ≤ k := degree_polyAntideriv_le hLdeg
  have hP' : P.derivative = L := derivative_polyAntideriv L
  have hd1 := (LinearMultistep.isConsistentOfOrder_iff_polynomial_defect_eq_zero _).mp hcons P hPdeg
  have hd2 := (LinearMultistep.isConsistentOfOrder_iff_polynomial_defect_eq_zero _).mp
    (isConsistentOfOrder_abGeneral hk) P hPdeg
  rw [LinearMultistep.adamsBashforth_def, multistepDefect_adamsMethod_zero_one hk,
    Fin.sum_univ_castSucc, LinearMultistep.adamsBashforthBeta_last, zero_mul, add_zero] at hd1
  rw [abGeneral_def, LinearMultistep.adamsBashforth_def, multistepDefect_adamsMethod_zero_one hk,
    Fin.sum_univ_castSucc, LinearMultistep.adamsBashforthBeta_last, zero_mul, add_zero] at hd2
  have heq : (∑ j : Fin k, LinearMultistep.adamsBashforthBeta bLag (Fin.castSucc j) *
        L.eval ((j : ℕ) : ℝ)) =
      ∑ j : Fin k, LinearMultistep.adamsBashforthBeta (abGeneralLagWeight k) (Fin.castSucc j) *
        L.eval ((j : ℕ) : ℝ) := by
    simp only [Fin.val_castSucc, hP'] at hd1 hd2
    linarith
  have heval : ∀ w : Fin k → ℝ,
      (∑ j : Fin k, LinearMultistep.adamsBashforthBeta w (Fin.castSucc j) *
        L.eval ((j : ℕ) : ℝ)) = w ℓ := by
    intro w
    rw [Finset.sum_eq_single j₀]
    · have hself : L.eval ((j₀ : ℕ) : ℝ) = 1 := by
        dsimp only [L]
        exact Lagrange.eval_basis_self (injOn_fin_node k) (Finset.mem_univ j₀)
      rw [hself, mul_one, LinearMultistep.adamsBashforthBeta_castSucc]
      congr 1
      ext
      dsimp only [j₀]
      have := ℓ.isLt
      omega
    · intro j _ hj
      have h0 : L.eval ((j : ℕ) : ℝ) = 0 := by
        dsimp only [L]
        exact Lagrange.eval_basis_of_ne (v := fun i : Fin k ↦ ((i : ℕ) : ℝ))
          hj.symm (Finset.mem_univ j)
      rw [h0, mul_zero]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ j₀))
  rwa [heval, heval] at heq

/-- Agreement of `abGeneral 1` with the canonical $1$-step Forward Euler method `ab1`. -/
theorem abGeneral_one : abGeneral 1 = LinearMultistep.ab1 := by
  have h := (isConsistentOfOrder_adamsBashforth_iff_eq_abGeneral (by decide)).mp
    (LinearMultistep.ab1_def ▸ LinearMultistep.isConsistentOfOrder_ab1)
  rw [abGeneral_def, LinearMultistep.ab1_def, h]

/-- Agreement of `abGeneral 2` with the canonical $2$-step Adams–Bashforth method `ab2`. -/
theorem abGeneral_two : abGeneral 2 = LinearMultistep.ab2 := by
  have h := (isConsistentOfOrder_adamsBashforth_iff_eq_abGeneral (by decide)).mp
    (LinearMultistep.ab2_def ▸ LinearMultistep.isConsistentOfOrder_ab2)
  rw [abGeneral_def, LinearMultistep.ab2_def, h]

/-- Agreement of `abGeneral 3` with the canonical $3$-step Adams–Bashforth method `ab3`. -/
theorem abGeneral_three : abGeneral 3 = LinearMultistep.ab3 := by
  have h := (isConsistentOfOrder_adamsBashforth_iff_eq_abGeneral (by decide)).mp
    (LinearMultistep.ab3_def ▸ LinearMultistep.isConsistentOfOrder_ab3)
  rw [abGeneral_def, LinearMultistep.ab3_def, h]

/-- Agreement of `abGeneral 4` with the canonical $4$-step Adams–Bashforth method `ab4`. -/
theorem abGeneral_four : abGeneral 4 = LinearMultistep.ab4 := by
  have h := (isConsistentOfOrder_adamsBashforth_iff_eq_abGeneral (by decide)).mp
    (LinearMultistep.ab4_def ▸ LinearMultistep.isConsistentOfOrder_ab4)
  rw [abGeneral_def, LinearMultistep.ab4_def, h]

end GeneralAdamsBashforth

section GeneralAdamsMoulton

/-- Forward-indexed Lagrange quadrature weight
$\beta_j = \int_{k-1}^k L_j(s)\,ds$ on the $k + 1$ uniform nodes $0, \dots, k$ for the $k$-step
implicit Adams–Moulton method ($j \in \mathrm{Fin}\,(k + 1)$). -/
noncomputable def amGeneralBeta (k : ℕ) (j : Fin (k + 1)) : ℝ :=
  ∫ s in ((k - 1 : ℕ) : ℝ)..(k : ℝ),
    (Lagrange.basis Finset.univ (fun i : Fin (k + 1) ↦ ((i : ℕ) : ℝ)) j).eval s

/-- Definitional unfolding of `amGeneralBeta`. -/
lemma amGeneralBeta_def (k : ℕ) :
    amGeneralBeta k = fun j : Fin (k + 1) ↦
      ∫ s in ((k - 1 : ℕ) : ℝ)..(k : ℝ),
        (Lagrange.basis Finset.univ (fun i : Fin (k + 1) ↦ ((i : ℕ) : ℝ)) j).eval s := by rfl

@[simp, grind =] lemma amGeneralBeta_apply (k : ℕ) (j : Fin (k + 1)) :
    amGeneralBeta k j =
      ∫ s in ((k - 1 : ℕ) : ℝ)..(k : ℝ),
        (Lagrange.basis Finset.univ (fun i : Fin (k + 1) ↦ ((i : ℕ) : ℝ)) j).eval s := by rfl

/-- General $k$-step implicit Adams–Moulton linear multistep method $\mathrm{AM}k$ of order
$k + 1$. -/
noncomputable def amGeneral (k : ℕ) : LinearMultistep k :=
  LinearMultistep.adamsMethod k (amGeneralBeta k)

/-- Definitional unfolding of `amGeneral`. -/
lemma amGeneral_def (k : ℕ) :
    amGeneral k = LinearMultistep.adamsMethod k (amGeneralBeta k) := by rfl

/-- Every $k$-step Adams–Moulton method `amGeneral k` is normalized ($\alpha_k = 1$). -/
theorem isNormalized_amGeneral (k : ℕ) : (amGeneral k).IsNormalized :=
  LinearMultistep.isNormalized_adamsMethod k (amGeneralBeta k)

/-- First generating polynomial $\rho(\zeta) = \zeta^k - \zeta^{k-1}$ of `amGeneral k`
for $k \ge 1$. -/
theorem rhoPoly_amGeneral {k : ℕ} (hk : 1 ≤ k) :
    (amGeneral k).rhoPoly = X ^ k - X ^ (k - 1) :=
  LinearMultistep.rhoPoly_adamsMethod hk (amGeneralBeta k)

/-- Strict characteristic root structure of `amGeneral k` ($k \ge 1$): all roots of $\rho$ lie in
the closed unit disk, $1$ is the unique root of modulus $1$, and $1$ is a simple root. -/
theorem amGeneral_strict_root_structure {k : ℕ} (hk : 1 ≤ k) :
    (∀ ζ : ℂ, aeval ζ (amGeneral k).rhoPoly = 0 → ‖ζ‖ ≤ 1 ∧ (‖ζ‖ = 1 → ζ = 1)) ∧
    aeval (1 : ℂ) (amGeneral k).rhoPoly = 0 ∧
    aeval (1 : ℂ) (amGeneral k).rhoPoly.derivative ≠ 0 := by
  rw [amGeneral_def]
  exact adamsMethod_strict_root_structure hk _

/-- The generating polynomial of `amGeneral k` satisfies the Dahlquist root condition for every
$k \ge 1$. -/
theorem satisfiesDahlquistRootCondition_amGeneral {k : ℕ} (hk : 1 ≤ k) :
    LinearMultistep.SatisfiesDahlquistRootCondition (amGeneral k).rhoPoly := by
  rw [amGeneral_def]
  exact LinearMultistep.satisfiesDahlquistRootCondition_adamsMethod hk _

/-- Every $k$-step Adams–Moulton method `amGeneral k` ($k \ge 1$) is zero-stable. -/
theorem isZeroStable_amGeneral {k : ℕ} (hk : 1 ≤ k) : (amGeneral k).IsZeroStable :=
  LinearMultistep.isZeroStable_adamsMethod hk (amGeneralBeta k)

/-- Every $k$-step implicit Adams–Moulton method `amGeneral k` ($k \ge 1$) is consistent of
order $k + 1$. -/
theorem isConsistentOfOrder_amGeneral {k : ℕ} (hk : 1 ≤ k) :
    (amGeneral k).IsConsistentOfOrder (k + 1) := by
  rw [LinearMultistep.isConsistentOfOrder_iff_polynomial_defect_eq_zero]
  intro P hP
  rw [amGeneral_def, multistepDefect_adamsMethod_zero_one hk,
    lagrange_quadrature_eq_sub (k + 1) ((k - 1 : ℕ) : ℝ) (k : ℝ) hP]
  simp [amGeneralBeta_apply]

/-- Uniqueness characterization of $k$-step implicit Adams–Moulton weights ($k \ge 1$):
`adamsMethod k beta` has consistency order $k + 1$ if and only if `beta = amGeneralBeta k`. -/
theorem isConsistentOfOrder_adamsMethod_iff_eq_amGeneral {k : ℕ} (hk : 1 ≤ k)
    {beta : Fin (k + 1) → ℝ} :
    (LinearMultistep.adamsMethod k beta).IsConsistentOfOrder (k + 1) ↔
      beta = amGeneralBeta k := by
  refine ⟨fun hcons ↦ funext fun j₀ ↦ ?_, fun h ↦ h ▸ isConsistentOfOrder_amGeneral hk⟩
  let L : ℝ[X] := Lagrange.basis Finset.univ (fun i : Fin (k + 1) ↦ ((i : ℕ) : ℝ)) j₀
  have hLdeg : L.natDegree < k + 1 := by
    dsimp only [L]
    rw [Lagrange.natDegree_basis (injOn_fin_node (k + 1)) (Finset.mem_univ j₀), Finset.card_univ,
      Fintype.card_fin]
    omega
  let P : ℝ[X] := polyAntideriv L
  have hPdeg : P.degree ≤ (k + 1 : ℕ) := degree_polyAntideriv_le hLdeg
  have hP' : P.derivative = L := derivative_polyAntideriv L
  have hd1 := (LinearMultistep.isConsistentOfOrder_iff_polynomial_defect_eq_zero _).mp hcons P hPdeg
  have hd2 := (LinearMultistep.isConsistentOfOrder_iff_polynomial_defect_eq_zero _).mp
    (isConsistentOfOrder_amGeneral hk) P hPdeg
  rw [multistepDefect_adamsMethod_zero_one hk] at hd1
  rw [amGeneral_def, multistepDefect_adamsMethod_zero_one hk] at hd2
  have heq : (∑ j : Fin (k + 1), beta j * L.eval ((j : ℕ) : ℝ)) =
      ∑ j : Fin (k + 1), amGeneralBeta k j * L.eval ((j : ℕ) : ℝ) := by
    rw [hP'] at hd1 hd2
    linarith
  have heval : ∀ w : Fin (k + 1) → ℝ,
      (∑ j : Fin (k + 1), w j * L.eval ((j : ℕ) : ℝ)) = w j₀ := by
    intro w
    rw [Finset.sum_eq_single j₀]
    · have hself : L.eval ((j₀ : ℕ) : ℝ) = 1 := by
        dsimp only [L]
        exact Lagrange.eval_basis_self (injOn_fin_node (k + 1)) (Finset.mem_univ j₀)
      rw [hself, mul_one]
    · intro j _ hj
      have h0 : L.eval ((j : ℕ) : ℝ) = 0 := by
        dsimp only [L]
        exact Lagrange.eval_basis_of_ne (v := fun i : Fin (k + 1) ↦ ((i : ℕ) : ℝ))
          hj.symm (Finset.mem_univ j)
      rw [h0, mul_zero]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ j₀))
  rwa [heval, heval] at heq

/-- Agreement of the $1$-step Adams–Moulton method `amGeneral 1` (order $2$) with the canonical
trapezoidal method `am2`. -/
theorem amGeneral_one : amGeneral 1 = LinearMultistep.am2 := by
  have h := (isConsistentOfOrder_adamsMethod_iff_eq_amGeneral (by decide)).mp
    (LinearMultistep.am2_def ▸ LinearMultistep.isConsistentOfOrder_am2)
  rw [amGeneral_def, LinearMultistep.am2_def, h]

end GeneralAdamsMoulton

section GeneralBDF

/-- Harmonic normalization factor $H_k = \sum_{m=1}^k \frac{1}{m}$ for the $k$-step Backward
Differentiation Formula. -/
noncomputable def bdfHarmonic (k : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 k, (1 / (m : ℝ))

/-- Definitional unfolding of `bdfHarmonic`. -/
lemma bdfHarmonic_def (k : ℕ) :
    bdfHarmonic k = ∑ m ∈ Finset.Icc 1 k, (1 / (m : ℝ)) := by rfl

@[simp, grind =] lemma bdfHarmonic_zero : bdfHarmonic 0 = 0 := by
  simp [bdfHarmonic_def]

lemma bdfHarmonic_succ (k : ℕ) :
    bdfHarmonic (k + 1) = bdfHarmonic k + 1 / ((k + 1 : ℕ) : ℝ) := by
  rw [bdfHarmonic_def, bdfHarmonic_def, Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]

/-- For $k \ge 1$, the harmonic normalization factor $H_k$ is strictly positive. -/
theorem bdfHarmonic_pos {k : ℕ} (hk : 1 ≤ k) : 0 < bdfHarmonic k := by
  rw [bdfHarmonic_def]
  exact Finset.sum_pos' (fun m _ ↦ by positivity) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩, by norm_num⟩

/-- For $k \ge 1$, `bdfHarmonic k` is non-zero. -/
lemma bdfHarmonic_ne_zero {k : ℕ} (hk : 1 ≤ k) : bdfHarmonic k ≠ 0 :=
  (bdfHarmonic_pos hk).ne'

/-- General normalized $k$-step Backward Differentiation Formula ($\mathrm{BDF}k$), defined by
normalizing $\tilde{\rho}_k(\zeta) = \sum_{m=1}^k \frac{1}{m}\zeta^{k-m}(\zeta - 1)^m$ by $H_k^{-1}$
so that $\alpha_k = 1$ and $\sigma(\zeta) = H_k^{-1} \zeta^k$. -/
noncomputable def bdfGeneral (k : ℕ) : LinearMultistep k where
  alpha j := (bdfHarmonic k)⁻¹ * (LinearMultistep.bdfUnnormRho k).coeff (j : ℕ)
  beta j := if (j : ℕ) = k then (bdfHarmonic k)⁻¹ else 0

/-- Definitional unfolding of `bdfGeneral`. -/
lemma bdfGeneral_def (k : ℕ) :
    bdfGeneral k =
      ⟨fun j ↦ (bdfHarmonic k)⁻¹ * (LinearMultistep.bdfUnnormRho k).coeff (j : ℕ),
       fun j ↦ if (j : ℕ) = k then (bdfHarmonic k)⁻¹ else 0⟩ := by rfl

@[simp, grind =] lemma bdfGeneral_alpha (k : ℕ) (j : Fin (k + 1)) :
    (bdfGeneral k).alpha j =
      (bdfHarmonic k)⁻¹ * (LinearMultistep.bdfUnnormRho k).coeff (j : ℕ) := by rfl

/-- Step-derivative coefficients $\beta_j = \delta_{j,k} H_k^{-1}$ of `bdfGeneral k`. -/
lemma bdfGeneral_beta (k : ℕ) (j : Fin (k + 1)) :
    (bdfGeneral k).beta j = if (j : ℕ) = k then (bdfHarmonic k)⁻¹ else 0 := by rfl

@[simp, grind =] lemma bdfGeneral_beta_last (k : ℕ) :
    (bdfGeneral k).beta (Fin.last k) = (bdfHarmonic k)⁻¹ := by
  simp [bdfGeneral_beta]

@[simp, grind =] lemma bdfGeneral_beta_castSucc (k : ℕ) (j : Fin k) :
    (bdfGeneral k).beta (Fin.castSucc j) = 0 := by
  simp [bdfGeneral_beta, ne_of_lt j.isLt]

/-- Every $k$-step BDF method ($k \ge 1$) is implicit ($\beta_k = H_k^{-1} \ne 0$). -/
theorem not_isExplicit_bdfGeneral {k : ℕ} (hk : 1 ≤ k) : ¬ (bdfGeneral k).IsExplicit := by
  rw [LinearMultistep.isExplicit_iff, bdfGeneral_beta_last]
  exact inv_ne_zero (bdfHarmonic_ne_zero hk)

private lemma bdfUnnormRho_zero : LinearMultistep.bdfUnnormRho 0 = 0 := by
  simp [LinearMultistep.bdfUnnormRho_def]

private lemma bdfUnnormRho_succ (k : ℕ) :
    LinearMultistep.bdfUnnormRho (k + 1) =
      X * LinearMultistep.bdfUnnormRho k + C (1 / ((k + 1 : ℕ) : ℝ)) * (X - 1) ^ (k + 1) := by
  rw [LinearMultistep.bdfUnnormRho_def, LinearMultistep.bdfUnnormRho_def,
    Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmk : m ≤ k := (Finset.mem_Icc.mp hm).2
    rw [show k + 1 - m = (k - m) + 1 by omega, pow_succ]
    ring
  · simp

private lemma monic_X_pow_mul_X_sub_one_pow {k m : ℕ} :
    (X ^ (k - m) * (X - 1 : ℝ[X]) ^ m).Monic := by
  rw [← C_1]
  exact (monic_X_pow (k - m)).mul ((monic_X_sub_C (1 : ℝ)).pow m)

private lemma natDegree_X_pow_mul_X_sub_one_pow {k m : ℕ} (hm : m ≤ k) :
    (X ^ (k - m) * (X - 1 : ℝ[X]) ^ m).natDegree = k := by
  rw [← C_1, (monic_X_pow (k - m)).natDegree_mul ((monic_X_sub_C (1 : ℝ)).pow m),
    natDegree_X_pow, ((monic_X_sub_C (1 : ℝ)).natDegree_pow m), natDegree_X_sub_C]
  omega

private lemma coeff_bdfUnnormRho_self (k : ℕ) :
    (LinearMultistep.bdfUnnormRho k).coeff k = bdfHarmonic k := by
  rw [LinearMultistep.bdfUnnormRho_def, bdfHarmonic_def, finsetSum_coeff]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmk : m ≤ k := (Finset.mem_Icc.mp hm).2
  rw [mul_assoc, coeff_C_mul]
  have hmon := (monic_X_pow_mul_X_sub_one_pow (k := k) (m := m)).coeff_natDegree
  rw [natDegree_X_pow_mul_X_sub_one_pow hmk] at hmon
  rw [hmon, mul_one]

private lemma coeff_bdfUnnormRho_of_gt {k n : ℕ} (hn : k < n) :
    (LinearMultistep.bdfUnnormRho k).coeff n = 0 := by
  rw [LinearMultistep.bdfUnnormRho_def, finsetSum_coeff]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  have hmk : m ≤ k := (Finset.mem_Icc.mp hm).2
  rw [mul_assoc, coeff_C_mul,
    coeff_eq_zero_of_natDegree_lt ((natDegree_X_pow_mul_X_sub_one_pow hmk).trans_lt hn), mul_zero]

/-- For $k \ge 1$, `bdfGeneral k` is normalized ($\alpha_k = 1$). -/
theorem isNormalized_bdfGeneral {k : ℕ} (hk : 1 ≤ k) : (bdfGeneral k).IsNormalized := by
  rw [LinearMultistep.isNormalized_iff, bdfGeneral_alpha, Fin.val_last, coeff_bdfUnnormRho_self]
  exact inv_mul_cancel₀ (bdfHarmonic_ne_zero hk)

/-- First generating polynomial of `bdfGeneral k`:
$\rho_k(\zeta) = H_k^{-1} \tilde{\rho}_k(\zeta)$. -/
theorem rhoPoly_bdfGeneral (k : ℕ) :
    (bdfGeneral k).rhoPoly = C (bdfHarmonic k)⁻¹ * LinearMultistep.bdfUnnormRho k := by
  ext n
  rw [coeff_C_mul]
  by_cases hn : n ≤ k
  · let j : Fin (k + 1) := ⟨n, by omega⟩
    have hj : (j : ℕ) = n := rfl
    rw [← hj, LinearMultistep.coeff_rhoPoly, bdfGeneral_alpha]
  · rw [LinearMultistep.coeff_rhoPoly_of_gt _ (by omega),
      coeff_bdfUnnormRho_of_gt (by omega), mul_zero]

/-- Second generating polynomial of `bdfGeneral k`:
$\sigma_k(\zeta) = H_k^{-1} \zeta^k$. -/
theorem sigmaPoly_bdfGeneral (k : ℕ) :
    (bdfGeneral k).sigmaPoly = C (bdfHarmonic k)⁻¹ * X ^ k := by
  rw [LinearMultistep.sigmaPoly_def, Fin.sum_univ_castSucc, bdfGeneral_beta_last, Fin.val_last]
  have h0 : (∑ j : Fin k, C ((bdfGeneral k).beta j.castSucc) * X ^ (j.castSucc : ℕ)) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [bdfGeneral_beta_castSucc, C_0, zero_mul]
  rw [h0, zero_add]

private lemma ext_of_rhoPoly_beta {k : ℕ} {M₁ M₂ : LinearMultistep k}
    (hρ : M₁.rhoPoly = M₂.rhoPoly) (hβ : ∀ j, M₁.beta j = M₂.beta j) : M₁ = M₂ :=
  LinearMultistep.ext
    (funext fun j ↦ by
      rw [← LinearMultistep.coeff_rhoPoly, ← LinearMultistep.coeff_rhoPoly, hρ])
    (funext hβ)

/-- Agreement of `bdfGeneral 1` with the canonical $1$-step Backward Euler method `bdf1`. -/
theorem bdfGeneral_one : bdfGeneral 1 = LinearMultistep.bdf1 := by
  change bdfGeneral 1 = ⟨![-1, 1], ![0, 1]⟩
  refine ext_of_rhoPoly_beta (Polynomial.funext fun x ↦ ?_) fun j ↦ ?_
  · rw [rhoPoly_bdfGeneral, LinearMultistep.rhoPoly_def, Fin.sum_univ_two]
    dsimp
    simp only [bdfHarmonic_succ, bdfHarmonic_zero, bdfUnnormRho_succ, bdfUnnormRho_zero,
      eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one, eval_zero]
    ring
  · fin_cases j <;> norm_num [bdfGeneral_beta, bdfHarmonic_succ, bdfHarmonic_zero]

/-- Agreement of `bdfGeneral 2` with the canonical $2$-step method `bdf2`. -/
theorem bdfGeneral_two : bdfGeneral 2 = LinearMultistep.bdf2 := by
  change bdfGeneral 2 = ⟨![1 / 3, -4 / 3, 1], ![0, 0, 2 / 3]⟩
  refine ext_of_rhoPoly_beta (Polynomial.funext fun x ↦ ?_) fun j ↦ ?_
  · rw [rhoPoly_bdfGeneral, LinearMultistep.rhoPoly_def, Fin.sum_univ_three]
    dsimp
    simp only [bdfHarmonic_succ, bdfHarmonic_zero, bdfUnnormRho_succ, bdfUnnormRho_zero,
      eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one, eval_zero]
    ring
  · fin_cases j <;> norm_num [bdfGeneral_beta, bdfHarmonic_succ, bdfHarmonic_zero]

/-- Agreement of `bdfGeneral 3` with the canonical $3$-step method `bdf3`. -/
theorem bdfGeneral_three : bdfGeneral 3 = LinearMultistep.bdf3 := by
  change bdfGeneral 3 = ⟨![-2 / 11, 9 / 11, -18 / 11, 1], ![0, 0, 0, 6 / 11]⟩
  refine ext_of_rhoPoly_beta (Polynomial.funext fun x ↦ ?_) fun j ↦ ?_
  · rw [rhoPoly_bdfGeneral, LinearMultistep.rhoPoly_def, Fin.sum_univ_four]
    dsimp
    simp only [bdfHarmonic_succ, bdfHarmonic_zero, bdfUnnormRho_succ, bdfUnnormRho_zero,
      eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one, eval_zero]
    ring
  · fin_cases j <;> norm_num [bdfGeneral_beta, bdfHarmonic_succ, bdfHarmonic_zero]

/-- Agreement of `bdfGeneral 7` with the canonical unstable $7$-step method `bdf7`. -/
theorem bdfGeneral_seven : bdfGeneral 7 = LinearMultistep.bdf7 := by
  change bdfGeneral 7 =
    ⟨![-20 / 363, 490 / 1089, -196 / 121, 1225 / 363, -4900 / 1089, 490 / 121, -980 / 363, 1],
     ![0, 0, 0, 0, 0, 0, 0, 140 / 363]⟩
  refine ext_of_rhoPoly_beta (Polynomial.funext fun x ↦ ?_) fun j ↦ ?_
  · rw [rhoPoly_bdfGeneral, LinearMultistep.rhoPoly_def, Fin.sum_univ_eight]
    dsimp
    simp only [bdfHarmonic_succ, bdfHarmonic_zero, bdfUnnormRho_succ, bdfUnnormRho_zero,
      eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one, eval_zero]
    ring
  · fin_cases j <;> norm_num [bdfGeneral_beta, bdfHarmonic_succ, bdfHarmonic_zero]

/-- The $7$-step BDF method `bdfGeneral 7` is not zero-stable (Dahlquist's $k \le 6$ barrier). -/
theorem not_isZeroStable_bdfGeneral_seven : ¬ (bdfGeneral 7).IsZeroStable := by
  rw [bdfGeneral_seven]
  exact LinearMultistep.not_isZeroStable_bdf7

section BDFConsistency

private noncomputable def polyShift (c : ℝ) : Module.End ℝ ℝ[X] where
  toFun P := P.comp (X + C c)
  map_add' P Q := add_comp
  map_smul' r P := by simp [smul_comp]

private lemma polyShift_apply (c : ℝ) (P : ℝ[X]) :
    polyShift c P = P.comp (X + C c) := by rfl

private lemma end_mul_apply (f g : Module.End ℝ ℝ[X]) (P : ℝ[X]) :
    (f * g) P = f (g P) := by rfl

private lemma end_one_apply (P : ℝ[X]) :
    (1 : Module.End ℝ ℝ[X]) P = P := by rfl

private lemma eval_polyShift (c x : ℝ) (P : ℝ[X]) :
    (polyShift c P).eval x = P.eval (x + c) := by
  simp [polyShift_apply, eval_comp]

private lemma polyShift_mul (a b : ℝ) :
    polyShift a * polyShift b = polyShift (b + a) := by
  apply LinearMap.ext
  intro P
  apply Polynomial.funext
  intro x
  simp only [end_mul_apply, polyShift_apply, eval_comp, eval_add, eval_X, eval_C]
  congr 1
  ring

private lemma polyShift_zero : polyShift 0 = 1 := by
  apply LinearMap.ext
  intro P
  simp [polyShift_apply]

private lemma polyShift_one_pow (n : ℕ) : (polyShift 1) ^ n = polyShift (n : ℝ) := by
  induction n with
  | zero => simp [polyShift_zero]
  | succ n ih =>
    rw [pow_succ', ih, polyShift_mul, Nat.cast_add, Nat.cast_one]

private noncomputable def bwdDiff : Module.End ℝ ℝ[X] :=
  1 - polyShift (-1)

private lemma polyShift_one_mul_bwdDiff :
    polyShift 1 * bwdDiff = polyShift 1 - 1 := by
  rw [bwdDiff, mul_sub, mul_one, polyShift_mul, neg_add_cancel, polyShift_zero]

private lemma commute_polyShift_bwdDiff (c : ℝ) : Commute (polyShift c) bwdDiff := by
  change polyShift c * (1 - polyShift (-1)) = (1 - polyShift (-1)) * polyShift c
  rw [mul_sub, sub_mul, mul_one, one_mul, polyShift_mul, polyShift_mul, add_comm]

private lemma bdf_operator_eval_zero {k m : ℕ} (hm : m ≤ k) (P : ℝ[X]) :
    (((polyShift 1) ^ (k - m) * (polyShift 1 - 1) ^ m) P).eval 0 =
      ((bwdDiff ^ m) (polyShift (k : ℝ) P)).eval 0 := by
  have hpow : (polyShift 1 - 1) ^ m = (polyShift 1) ^ m * bwdDiff ^ m := by
    rw [← polyShift_one_mul_bwdDiff, (commute_polyShift_bwdDiff 1).mul_pow]
  have hcomb : (polyShift 1) ^ (k - m) * (polyShift 1 - 1) ^ m =
      polyShift (k : ℝ) * bwdDiff ^ m := by
    rw [hpow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hm, polyShift_one_pow]
  have hcomm : polyShift (k : ℝ) * bwdDiff ^ m = bwdDiff ^ m * polyShift (k : ℝ) :=
    (commute_polyShift_bwdDiff (k : ℝ)).pow_right m
  rw [hcomb, hcomm, end_mul_apply]

private noncomputable def risingFact : ℕ → ℝ[X]
  | 0 => 1
  | r + 1 => risingFact r * (X + C (r : ℝ))

private lemma monic_risingFact (r : ℕ) : (risingFact r).Monic := by
  induction r with
  | zero => exact monic_one
  | succ r ih => exact ih.mul (monic_X_add_C (r : ℝ))

private lemma natDegree_risingFact (r : ℕ) : (risingFact r).natDegree = r := by
  induction r with
  | zero => simp [risingFact]
  | succ r ih =>
    rw [risingFact, (monic_risingFact r).natDegree_mul (monic_X_add_C (r : ℝ)), ih,
      natDegree_X_add_C]

private lemma eval_zero_risingFact : ∀ r : ℕ, (risingFact r).eval 0 = if r = 0 then 1 else 0
  | 0 => by simp [risingFact]
  | 1 => by simp [risingFact]
  | r + 2 => by
      have ih := eval_zero_risingFact (r + 1)
      rw [ite_eq_right_iff.mpr (by omega)] at ih
      rw [ite_eq_right_iff.mpr (by omega), risingFact, eval_mul, ih, zero_mul]

private lemma risingFact_comp_sub_one :
    ∀ r : ℕ, polyShift (-1) (risingFact (r + 1)) = (X - 1) * risingFact r
  | 0 => by
      simp [risingFact, polyShift_apply, sub_eq_add_neg]
  | r + 1 => by
      have ih := risingFact_comp_sub_one r
      simp only [polyShift_apply] at ih ⊢
      calc ((risingFact (r + 1)) * (X + C ((r + 1 : ℕ) : ℝ))).comp (X + C (-1))
          = (risingFact (r + 1)).comp (X + C (-1)) *
              ((X + C (-1)) + C ((r + 1 : ℕ) : ℝ)) := by
              rw [mul_comp, add_comp, X_comp, C_comp]
        _ = ((X - 1) * risingFact r) * (X + C (r : ℝ)) := by
              rw [ih]
              congr 1
              apply Polynomial.funext
              intro x
              simp only [eval_add, eval_X, eval_C, Nat.cast_add, Nat.cast_one]
              ring
        _ = (X - 1) * risingFact (r + 1) := by rw [risingFact, mul_assoc]

private lemma bwdDiff_risingFact_zero : bwdDiff (risingFact 0) = 0 := by
  simp [bwdDiff, risingFact, polyShift_apply]

private lemma bwdDiff_risingFact_succ (r : ℕ) :
    bwdDiff (risingFact (r + 1)) = ((r + 1 : ℕ) : ℝ) • risingFact r := by
  change risingFact (r + 1) - polyShift (-1) (risingFact (r + 1)) =
    ((r + 1 : ℕ) : ℝ) • risingFact r
  rw [risingFact_comp_sub_one, risingFact, Algebra.smul_def, C_eq_algebraMap]
  push_cast
  ring

private lemma bwdDiff_pow_risingFact_eval_zero :
    ∀ m r : ℕ, ((bwdDiff ^ m) (risingFact r)).eval 0 =
      if m = r then (r.factorial : ℝ) else 0
  | 0, r => by
      rw [pow_zero, end_one_apply, eval_zero_risingFact]
      rcases r with _ | r <;> simp
  | m + 1, 0 => by
      rw [pow_succ, end_mul_apply, bwdDiff_risingFact_zero, map_zero, eval_zero]
      simp
  | m + 1, r + 1 => by
      rw [pow_succ, end_mul_apply, bwdDiff_risingFact_succ, map_smul, eval_smul,
        smul_eq_mul, bwdDiff_pow_risingFact_eval_zero m r]
      by_cases hmr : m = r
      · subst hmr
        simp [Nat.factorial_succ, mul_comm]
      · simp [hmr]

private lemma derivative_risingFact_eval_zero :
    ∀ r : ℕ, (risingFact r).derivative.eval 0 =
      if r = 0 then 0 else ((r - 1).factorial : ℝ)
  | 0 => by simp [risingFact]
  | 1 => by simp [risingFact]
  | r + 2 => by
      have ih := derivative_risingFact_eval_zero (r + 1)
      have hev := eval_zero_risingFact (r + 1)
      rw [ite_eq_right_iff.mpr (by omega), Nat.add_sub_cancel] at ih
      rw [ite_eq_right_iff.mpr (by omega)] at hev
      rw [ite_eq_right_iff.mpr (by omega), show r + 2 - 1 = r + 1 by omega, risingFact,
        derivative_mul, eval_add, eval_mul, eval_mul, ih, hev]
      simp [Nat.factorial_succ, mul_comm]

private lemma sum_bwdDiff_risingFact_eq_deriv {k r : ℕ} (hr : r ≤ k) :
    (∑ m ∈ Finset.Icc 1 k, (1 / (m : ℝ)) * ((bwdDiff ^ m) (risingFact r)).eval 0) =
      (risingFact r).derivative.eval 0 := by
  rw [derivative_risingFact_eval_zero]
  rcases r with _ | r
  · simp only [↓reduceIte]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    rw [bwdDiff_pow_risingFact_eval_zero, ite_eq_right_iff.mpr (by omega), mul_zero]
  · rw [ite_eq_right_iff.mpr (by omega), Nat.add_sub_cancel, Finset.sum_eq_single (r + 1)]
    · rw [bwdDiff_pow_risingFact_eval_zero, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        Nat.factorial_succ]
      push_cast
      have hr0 : ((r : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hr0]
    · intro m _ hm
      rw [bwdDiff_pow_risingFact_eval_zero, ite_eq_right_iff.mpr fun h ↦ absurd h hm, mul_zero]
    · intro hmem
      exact False.elim (hmem (Finset.mem_Icc.mpr ⟨by omega, hr⟩))

private lemma sum_bwdDiff_eq_deriv_zero {k : ℕ} :
    ∀ n : ℕ, n ≤ k → ∀ Q : ℝ[X], Q.natDegree ≤ n →
      (∑ m ∈ Finset.Icc 1 k, (1 / (m : ℝ)) * ((bwdDiff ^ m) Q).eval 0) =
        Q.derivative.eval 0 := by
  intro n
  induction n with
  | zero =>
    intro _ Q hQ
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hQ)]
    have hconst : ∀ m ≥ 1, (bwdDiff ^ m) (C (Q.coeff 0)) = 0 := by
      intro m hm
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨m', rfl⟩
      have h1 : bwdDiff (C (Q.coeff 0)) = 0 := by simp [bwdDiff, polyShift_apply]
      rw [pow_succ, end_mul_apply, h1, map_zero]
    refine (Finset.sum_eq_zero fun m hm ↦ ?_).trans (by simp)
    rw [hconst m (Finset.mem_Icc.mp hm).1, eval_zero, mul_zero]
  | succ n ih =>
    intro hnk Q hQ
    rcases lt_or_eq_of_le hQ with hlt | heq
    · exact ih (by omega) Q (Nat.lt_succ_iff.mp hlt)
    · let c := Q.leadingCoeff
      let R := Q - C c * risingFact (n + 1)
      have hR_deg : R.natDegree ≤ n := by
        rw [natDegree_le_iff_coeff_eq_zero]
        intro j hj
        dsimp only [R]
        rw [coeff_sub, coeff_C_mul]
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hj) with rfl | hjgt
        · have h1 := (monic_risingFact (n + 1)).coeff_natDegree
          rw [natDegree_risingFact] at h1
          have h2 : Q.coeff (n + 1) = c := by
            dsimp only [c]; rw [← heq, coeff_natDegree]
          rw [h1, h2, mul_one, sub_self]
        · have hlt1 : Q.natDegree < j := by omega
          have hlt2 : (risingFact (n + 1)).natDegree < j := by
            rw [natDegree_risingFact]; omega
          rw [coeff_eq_zero_of_natDegree_lt hlt1, coeff_eq_zero_of_natDegree_lt hlt2,
            mul_zero, sub_zero]
      have hQ_decomp : Q = R + c • risingFact (n + 1) := by
        simp [R, Algebra.smul_def, C_eq_algebraMap]
      have hR := ih (by omega) R hR_deg
      have hF := sum_bwdDiff_risingFact_eq_deriv hnk
      rw [hQ_decomp]
      simp only [map_add, map_smul, eval_add, eval_smul, smul_eq_mul, mul_add,
        Finset.sum_add_distrib]
      have hpull : (∑ x ∈ Finset.Icc 1 k,
            1 / (x : ℝ) * (c * ((bwdDiff ^ x) (risingFact (n + 1))).eval 0)) =
          c * ∑ x ∈ Finset.Icc 1 k,
            1 / (x : ℝ) * ((bwdDiff ^ x) (risingFact (n + 1))).eval 0 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ ↦ by ring
      rw [hpull, hR, hF]

/-- Every normalized $k$-step BDF method `bdfGeneral k` ($k \ge 1$) is consistent of order $k$. -/
theorem isConsistentOfOrder_bdfGeneral {k : ℕ} (hk : 1 ≤ k) :
    (bdfGeneral k).IsConsistentOfOrder k := by
  have hH_ne : bdfHarmonic k ≠ 0 := bdfHarmonic_ne_zero hk
  rw [LinearMultistep.isConsistentOfOrder_iff_polynomial_defect_eq_zero]
  intro P hP
  have hPnat : P.natDegree ≤ k := natDegree_le_iff_degree_le.mpr hP
  have hQnat : (polyShift (k : ℝ) P).natDegree ≤ k := by
    refine natDegree_comp_le.trans ?_
    rw [natDegree_X_add_C, mul_one]
    exact hPnat
  have hQderiv : (polyShift (k : ℝ) P).derivative.eval 0 = P.derivative.eval (k : ℝ) := by
    rw [polyShift_apply, derivative_comp, derivative_add, derivative_X, derivative_C, add_zero,
      one_mul, eval_comp, eval_add, eval_X, eval_C, zero_add]
  have haeval_sum : (∑ j : Fin (k + 1),
        (LinearMultistep.bdfUnnormRho k).coeff (j : ℕ) * P.eval ((j : ℕ) : ℝ)) =
      ((aeval (polyShift 1) (LinearMultistep.bdfUnnormRho k)) P).eval 0 := by
    have hexp : LinearMultistep.bdfUnnormRho k =
        ∑ j : Fin (k + 1), C ((LinearMultistep.bdfUnnormRho k).coeff (j : ℕ)) * X ^ (j : ℕ) := by
      ext n
      rw [finsetSum_coeff]
      by_cases hn : n ≤ k
      · rw [Finset.sum_eq_single ⟨n, by omega⟩]
        · simp
        · intro j _ hj
          simp [show n ≠ (j : ℕ) from fun h ↦ hj (Fin.ext h.symm)]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      · rw [coeff_bdfUnnormRho_of_gt (by omega)]
        symm
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp [show n ≠ (j : ℕ) by have := j.isLt; omega]
    conv_rhs => rw [hexp]
    simp only [map_sum, map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, map_pow, aeval_X,
      one_mul, smul_mul_assoc, LinearMap.sum_apply, LinearMap.smul_apply, eval_finsetSum,
      eval_smul, smul_eq_mul, polyShift_one_pow, eval_polyShift, zero_add]
  have haeval_bdf : ((aeval (polyShift 1) (LinearMultistep.bdfUnnormRho k)) P).eval 0 =
      P.derivative.eval (k : ℝ) := by
    rw [LinearMultistep.bdfUnnormRho_def]
    simp only [map_sum, mul_assoc, map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, one_mul,
      smul_mul_assoc, map_pow, map_sub, aeval_X, map_one, LinearMap.sum_apply,
      LinearMap.smul_apply, eval_finsetSum, eval_smul, smul_eq_mul]
    have hcongr : (∑ m ∈ Finset.Icc 1 k,
          (1 / (m : ℝ)) * (((polyShift 1) ^ (k - m) * (polyShift 1 - 1) ^ m) P).eval 0) =
        ∑ m ∈ Finset.Icc 1 k,
          (1 / (m : ℝ)) * ((bwdDiff ^ m) (polyShift (k : ℝ) P)).eval 0 :=
      Finset.sum_congr rfl fun m hm ↦ by
        rw [bdf_operator_eval_zero (Finset.mem_Icc.mp hm).2 P]
    rw [hcongr, sum_bwdDiff_eq_deriv_zero k le_rfl _ hQnat, hQderiv]
  refine mul_left_cancel₀ hH_ne ?_
  rw [mul_zero, LinearMultistep.multistepDefect_apply]
  simp only [zero_add, mul_one, one_mul, smul_eq_mul, Finset.sum_sub_distrib, mul_sub]
  have halpha_sum : bdfHarmonic k * (∑ j : Fin (k + 1),
        (bdfGeneral k).alpha j * P.eval ((j : ℕ) : ℝ)) =
      P.derivative.eval (k : ℝ) := by
    rw [Finset.mul_sum]
    have hcancel : (∑ j : Fin (k + 1),
          bdfHarmonic k * ((bdfGeneral k).alpha j * P.eval ((j : ℕ) : ℝ))) =
        ∑ j : Fin (k + 1),
          (LinearMultistep.bdfUnnormRho k).coeff (j : ℕ) * P.eval ((j : ℕ) : ℝ) :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [bdfGeneral_alpha, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hH_ne, one_mul]
    rw [hcancel, haeval_sum, haeval_bdf]
  have hbeta_sum : bdfHarmonic k * (∑ j : Fin (k + 1),
        (bdfGeneral k).beta j * P.derivative.eval ((j : ℕ) : ℝ)) =
      P.derivative.eval (k : ℝ) := by
    rw [Fin.sum_univ_castSucc, bdfGeneral_beta_last, Fin.val_last]
    have h0 : (∑ j : Fin k,
          (bdfGeneral k).beta j.castSucc * P.derivative.eval ((j.castSucc : ℕ) : ℝ)) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [bdfGeneral_beta_castSucc, zero_mul]
    rw [h0, zero_add, ← mul_assoc, mul_inv_cancel₀ hH_ne, one_mul]
  rw [halpha_sum, hbeta_sum, sub_self]

end BDFConsistency

section BDFRootStructure

private lemma cayley_re_nonneg {ζ : ℂ} (hge1 : 1 ≤ ‖ζ‖) (hζ1 : ζ - 1 ≠ 0) :
    0 ≤ ((ζ + 1) / (ζ - 1)).re := by
  let w : ℂ := (ζ + 1) / (ζ - 1)
  have hnsq_pos : 0 < Complex.normSq (ζ - 1) := Complex.normSq_pos.mpr hζ1
  have hw_mul : w * (Complex.normSq (ζ - 1) : ℂ) = (ζ + 1) * starRingEnd ℂ (ζ - 1) := by
    dsimp [w]
    rw [← Complex.mul_conj, ← mul_assoc, div_mul_cancel₀ _ hζ1]
  have hre := congr_arg Complex.re hw_mul
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.add_re, Complex.sub_re, Complex.one_re, Complex.add_im, Complex.sub_im,
    Complex.one_im, add_zero, Complex.conj_re, Complex.conj_im, mul_neg,
    sub_neg_eq_add] at hre
  have hnsq_ge1 : 1 ≤ Complex.normSq ζ := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith
  have hge0 : 0 ≤ (ζ.re + 1) * (ζ.re - 1) + ζ.im * ζ.im := by
    have hnsq_apply : Complex.normSq ζ = ζ.re * ζ.re + ζ.im * ζ.im := Complex.normSq_apply ζ
    linarith
  nlinarith

private lemma re_im_eq_zero_of_decomp {H : ℂ} {R J y : ℝ} (hH : H = 0)
    (hdecomp : H = (R : ℂ) + ((y * J : ℝ) : ℂ) * Complex.I) : R = 0 ∧ y * J = 0 := by
  rw [hH] at hdecomp
  have hre := congr_arg Complex.re hdecomp
  have him := congr_arg Complex.im hdecomp
  simp only [Complex.zero_re, Complex.zero_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add, sub_zero] at hre him
  exact ⟨hre.symm, him.symm⟩

/-- Every root $\zeta \ne 1$ of `(bdfGeneral k).rhoPoly` for $1 \le k \le 6$ lies strictly inside
the open unit disk ($|\zeta| < 1$). -/
theorem norm_lt_one_of_aeval_rhoPoly_bdfGeneral_ne_one {k : ℕ} (hk1 : 1 ≤ k) (hk6 : k ≤ 6)
    {ζ : ℂ} (hζ : aeval ζ (bdfGeneral k).rhoPoly = 0) (hne : ζ ≠ 1) : ‖ζ‖ < 1 := by
  rw [rhoPoly_bdfGeneral, map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, Complex.real_smul,
    mul_one] at hζ
  have hinv_ne : (((bdfHarmonic k)⁻¹ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (inv_ne_zero (bdfHarmonic_ne_zero hk1))
  have hunnorm : aeval ζ (LinearMultistep.bdfUnnormRho k) = 0 :=
    (mul_eq_zero.mp hζ).resolve_left hinv_ne
  by_contra! hge1
  have hζ1 : ζ - 1 ≠ 0 := sub_ne_zero.mpr hne
  let w : ℂ := (ζ + 1) / (ζ - 1)
  have hre_nonneg : 0 ≤ w.re := cayley_re_nonneg hge1 hζ1
  obtain ⟨x, hx_eq⟩ : ∃ x : ℝ, w.re = x := ⟨w.re, rfl⟩
  obtain ⟨y, hy_eq⟩ : ∃ y : ℝ, w.im = y := ⟨w.im, rfl⟩
  obtain ⟨s, hs_eq⟩ : ∃ s : ℝ, y ^ 2 = s := ⟨y ^ 2, rfl⟩
  have hx : 0 ≤ x := hx_eq ▸ hre_nonneg
  have hs : 0 ≤ s := hs_eq ▸ sq_nonneg y
  have hw : w = (x : ℂ) + (y : ℂ) * Complex.I := by
    rw [← hx_eq, ← hy_eq]
    exact (Complex.re_add_im w).symm
  interval_cases k
  · simp only [bdfUnnormRho_succ, bdfUnnormRho_zero, mul_zero, zero_add, Nat.cast_one, div_one,
      map_one, one_mul, pow_one, map_sub, aeval_X] at hunnorm
    exact hζ1 hunnorm
  · have hrel : (ζ - 1) ^ 2 * (2 * w + 4) =
        4 * aeval ζ (LinearMultistep.bdfUnnormRho 2) := by
      simp only [bdfUnnormRho_succ, bdfUnnormRho_zero, map_add, map_mul, map_sub, map_pow,
        aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, Complex.real_smul, map_one, map_zero]
      dsimp [w]; push_cast; field_simp [hζ1]; ring
    rw [hunnorm, mul_zero] at hrel
    have hH : 2 * w + 4 = 0 := (mul_eq_zero.mp hrel).resolve_left (pow_ne_zero 2 hζ1)
    have hre := congr_arg Complex.re hH
    simp only [Complex.add_re, Complex.mul_re] at hre
    norm_num at hre
    rw [hx_eq] at hre
    linarith
  · have hrel : (ζ - 1) ^ 3 * (6 * w ^ 2 + 18 * w + 20) =
        24 * aeval ζ (LinearMultistep.bdfUnnormRho 3) := by
      simp only [bdfUnnormRho_succ, bdfUnnormRho_zero, map_add, map_mul, map_sub, map_pow,
        aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, Complex.real_smul, map_one, map_zero]
      dsimp [w]; push_cast; field_simp [hζ1]; ring
    rw [hunnorm, mul_zero] at hrel
    have hH : 6 * w ^ 2 + 18 * w + 20 = 0 :=
      (mul_eq_zero.mp hrel).resolve_left (pow_ne_zero 3 hζ1)
    let R : ℝ := -6 * s + 6 * x ^ 2 + 18 * x + 20
    let J : ℝ := 12 * x + 18
    have hdec : 6 * w ^ 2 + 18 * w + 20 = (R : ℂ) + ((y * J : ℝ) : ℂ) * Complex.I := by
      rw [hw]; dsimp [R, J]; rw [← hs_eq]; push_cast
      linear_combination (6 * (y : ℂ) ^ 2) * Complex.I_sq
    obtain ⟨hR0, hyJ0⟩ := re_im_eq_zero_of_decomp hH hdec
    rcases mul_eq_zero.mp hyJ0 with hy0 | hJ0
    · have hs0 : s = 0 := by rw [← hs_eq, hy0]; ring
      have hRpos : 0 < R := by dsimp [R]; rw [hs0]; linarith [pow_nonneg hx 2]
      linarith
    · have hJpos : 0 < J := by dsimp [J]; linarith
      linarith
  · have hrel : (ζ - 1) ^ 4 * (12 * w ^ 3 + 48 * w ^ 2 + 76 * w + 64) =
        96 * aeval ζ (LinearMultistep.bdfUnnormRho 4) := by
      simp only [bdfUnnormRho_succ, bdfUnnormRho_zero, map_add, map_mul, map_sub, map_pow,
        aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, Complex.real_smul, map_one, map_zero]
      dsimp [w]; push_cast; field_simp [hζ1]; ring
    rw [hunnorm, mul_zero] at hrel
    have hH : 12 * w ^ 3 + 48 * w ^ 2 + 76 * w + 64 = 0 :=
      (mul_eq_zero.mp hrel).resolve_left (pow_ne_zero 4 hζ1)
    let R : ℝ := -36 * s * x - 48 * s + 12 * x ^ 3 + 48 * x ^ 2 + 76 * x + 64
    let J : ℝ := -12 * s + 36 * x ^ 2 + 96 * x + 76
    have hdec : 12 * w ^ 3 + 48 * w ^ 2 + 76 * w + 64 =
        (R : ℂ) + ((y * J : ℝ) : ℂ) * Complex.I := by
      rw [hw]; dsimp [R, J]; rw [← hs_eq]; push_cast
      linear_combination
        (36 * (x : ℂ) * (y : ℂ) ^ 2 + 48 * (y : ℂ) ^ 2 + 12 * (y : ℂ) ^ 3 * Complex.I) *
          Complex.I_sq
    obtain ⟨hR0, hyJ0⟩ := re_im_eq_zero_of_decomp hH hdec
    rcases mul_eq_zero.mp hyJ0 with hy0 | hJ0
    · have hs0 : s = 0 := by rw [← hs_eq, hy0]; ring
      have hRpos : 0 < R := by
        dsimp [R]; rw [hs0]; linarith [pow_nonneg hx 2, pow_nonneg hx 3]
      linarith
    · have hbez : (-1) * R + (3 * x + 4) * J =
          96 * x ^ 3 + 384 * x ^ 2 + 536 * x + 240 := by dsimp [R, J]; ring
      have hpos : 0 < 96 * x ^ 3 + 384 * x ^ 2 + 536 * x + 240 := by
        linarith [pow_nonneg hx 2, pow_nonneg hx 3]
      rw [hR0, hJ0] at hbez
      linarith
  · have hrel : (ζ - 1) ^ 5 * (60 * w ^ 4 + 300 * w ^ 3 + 620 * w ^ 2 + 700 * w + 512) =
        960 * aeval ζ (LinearMultistep.bdfUnnormRho 5) := by
      simp only [bdfUnnormRho_succ, bdfUnnormRho_zero, map_add, map_mul, map_sub, map_pow,
        aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, Complex.real_smul, map_one, map_zero]
      dsimp [w]; push_cast; field_simp [hζ1]; ring
    rw [hunnorm, mul_zero] at hrel
    have hH : 60 * w ^ 4 + 300 * w ^ 3 + 620 * w ^ 2 + 700 * w + 512 = 0 :=
      (mul_eq_zero.mp hrel).resolve_left (pow_ne_zero 5 hζ1)
    let R : ℝ := 60 * s ^ 2 - 360 * s * x ^ 2 - 900 * s * x - 620 * s +
      60 * x ^ 4 + 300 * x ^ 3 + 620 * x ^ 2 + 700 * x + 512
    let J : ℝ := -240 * s * x - 300 * s + 240 * x ^ 3 + 900 * x ^ 2 + 1240 * x + 700
    have hdec : 60 * w ^ 4 + 300 * w ^ 3 + 620 * w ^ 2 + 700 * w + 512 =
        (R : ℂ) + ((y * J : ℝ) : ℂ) * Complex.I := by
      rw [hw]; dsimp [R, J]; rw [← hs_eq]; push_cast
      linear_combination
        (360 * (x : ℂ) ^ 2 * (y : ℂ) ^ 2 + 900 * (x : ℂ) * (y : ℂ) ^ 2 + 620 * (y : ℂ) ^ 2 +
          (240 * (x : ℂ) * (y : ℂ) ^ 3 + 300 * (y : ℂ) ^ 3) * Complex.I +
          60 * (y : ℂ) ^ 4 * (Complex.I ^ 2 - 1)) * Complex.I_sq
    obtain ⟨hR0, hyJ0⟩ := re_im_eq_zero_of_decomp hH hdec
    rcases mul_eq_zero.mp hyJ0 with hy0 | hJ0
    · have hs0 : s = 0 := by rw [← hs_eq, hy0]; ring
      have hRpos : 0 < R := by
        dsimp [R]; rw [hs0]
        linarith [pow_nonneg hx 2, pow_nonneg hx 3, pow_nonneg hx 4]
      linarith
    · have hbez : (-48 * x ^ 2 - 120 * x - 75) * R +
          (-12 * s * x - 15 * s + 60 * x ^ 3 + 225 * x ^ 2 + 287 * x + 120) * J =
          11520 * x ^ 6 + 86400 * x ^ 5 + 275520 * x ^ 4 + 477600 * x ^ 3 +
            466304 * x ^ 2 + 235760 * x + 45600 := by dsimp [R, J]; ring
      have hpos : 0 < 11520 * x ^ 6 + 86400 * x ^ 5 + 275520 * x ^ 4 + 477600 * x ^ 3 +
          466304 * x ^ 2 + 235760 * x + 45600 := by
        linarith [pow_nonneg hx 2, pow_nonneg hx 3, pow_nonneg hx 4, pow_nonneg hx 5,
          pow_nonneg hx 6]
      rw [hR0, hJ0] at hbez
      linarith
  · have hrel : (ζ - 1) ^ 6 *
        (60 * w ^ 5 + 360 * w ^ 4 + 920 * w ^ 3 + 1320 * w ^ 2 + 1212 * w + 832) =
        1920 * aeval ζ (LinearMultistep.bdfUnnormRho 6) := by
      simp only [bdfUnnormRho_succ, bdfUnnormRho_zero, map_add, map_mul, map_sub, map_pow,
        aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, Complex.real_smul, map_one, map_zero]
      dsimp [w]; push_cast; field_simp [hζ1]; ring
    rw [hunnorm, mul_zero] at hrel
    have hH : 60 * w ^ 5 + 360 * w ^ 4 + 920 * w ^ 3 + 1320 * w ^ 2 + 1212 * w + 832 = 0 :=
      (mul_eq_zero.mp hrel).resolve_left (pow_ne_zero 6 hζ1)
    let R : ℝ := 300 * s ^ 2 * x + 360 * s ^ 2 - 600 * s * x ^ 3 - 2160 * s * x ^ 2 -
      2760 * s * x - 1320 * s + 60 * x ^ 5 + 360 * x ^ 4 + 920 * x ^ 3 + 1320 * x ^ 2 +
      1212 * x + 832
    let J : ℝ := 60 * s ^ 2 - 600 * s * x ^ 2 - 1440 * s * x - 920 * s +
      300 * x ^ 4 + 1440 * x ^ 3 + 2760 * x ^ 2 + 2640 * x + 1212
    have hdec : 60 * w ^ 5 + 360 * w ^ 4 + 920 * w ^ 3 + 1320 * w ^ 2 + 1212 * w + 832 =
        (R : ℂ) + ((y * J : ℝ) : ℂ) * Complex.I := by
      rw [hw]; dsimp [R, J]; rw [← hs_eq]; push_cast
      linear_combination
        ((600 * (x : ℂ) ^ 3 + 2160 * (x : ℂ) ^ 2 + 2760 * (x : ℂ) + 1320) * (y : ℂ) ^ 2 +
          (600 * (x : ℂ) ^ 2 + 1440 * (x : ℂ) + 920) * (y : ℂ) ^ 3 * Complex.I +
          (300 * (x : ℂ) + 360) * (y : ℂ) ^ 4 * (Complex.I ^ 2 - 1) +
          60 * (y : ℂ) ^ 5 * Complex.I * (Complex.I ^ 2 - 1)) * Complex.I_sq
    obtain ⟨hR0, hyJ0⟩ := re_im_eq_zero_of_decomp hH hdec
    rcases mul_eq_zero.mp hyJ0 with hy0 | hJ0
    · have hs0 : s = 0 := by rw [← hs_eq, hy0]; ring
      have hRpos : 0 < R := by
        dsimp [R]; rw [hs0]
        linarith [pow_nonneg hx 2, pow_nonneg hx 3, pow_nonneg hx 4, pow_nonneg hx 5]
      linarith
    · have hbez :
          (900 * s * x ^ 3 + 3240 * s * x ^ 2 + 3930 * s * x + 1575 * s -
            8460 * x ^ 5 - 50760 * x ^ 4 - 122790 * x ^ 3 - 149085 * x ^ 2 -
            90302 * x - 21735) * R +
          (-4500 * s * x ^ 4 - 21600 * s * x ^ 3 - 39090 * s * x ^ 2 - 31455 * s * x -
            9450 * s + 6300 * x ^ 6 + 45360 * x ^ 5 + 137550 * x ^ 4 + 224325 * x ^ 3 +
            205980 * x ^ 2 + 100287 * x + 20160) * J =
          1382400 * x ^ 10 + 16588800 * x ^ 9 + 90547200 * x ^ 8 + 296179200 * x ^ 7 +
            642533760 * x ^ 6 + 962328960 * x ^ 5 + 999146240 * x ^ 4 + 699444480 * x ^ 3 +
            307872096 * x ^ 2 + 73296160 * x + 6350400 := by dsimp [R, J]; ring
      have hpos : 0 < 1382400 * x ^ 10 + 16588800 * x ^ 9 + 90547200 * x ^ 8 +
          296179200 * x ^ 7 + 642533760 * x ^ 6 + 962328960 * x ^ 5 + 999146240 * x ^ 4 +
          699444480 * x ^ 3 + 307872096 * x ^ 2 + 73296160 * x + 6350400 := by
        linarith [pow_nonneg hx 2, pow_nonneg hx 3, pow_nonneg hx 4, pow_nonneg hx 5,
          pow_nonneg hx 6, pow_nonneg hx 7, pow_nonneg hx 8, pow_nonneg hx 9,
          pow_nonneg hx 10]
      rw [hR0, hJ0] at hbez
      linarith

/-- Strict characteristic root structure of `bdfGeneral k` for $1 \le k \le 6$: all roots of
$\rho_k$ lie in the closed unit disk, $1$ is the unique root of modulus $1$, and $1$ is a simple
root of $\rho_k$. -/
theorem bdfGeneral_strict_root_structure {k : ℕ} (hk1 : 1 ≤ k) (hk6 : k ≤ 6) :
    (∀ ζ : ℂ, aeval ζ (bdfGeneral k).rhoPoly = 0 →
      ‖ζ‖ ≤ 1 ∧ (‖ζ‖ = 1 → ζ = 1)) ∧
    aeval (1 : ℂ) (bdfGeneral k).rhoPoly = 0 ∧
    aeval (1 : ℂ) (bdfGeneral k).rhoPoly.derivative ≠ 0 := by
  have hcons : (bdfGeneral k).IsConsistent := by
    have hord := (LinearMultistep.isConsistentOfOrder_iff.mp (isConsistentOfOrder_bdfGeneral hk1))
    rw [LinearMultistep.isConsistent_def]
    exact ⟨hord 0 (by omega), hord 1 hk1⟩
  obtain ⟨hρ1, hρ'1⟩ := LinearMultistep.isConsistent_iff.mp hcons
  have hσ1 : (bdfGeneral k).sigmaPoly.eval 1 = (bdfHarmonic k)⁻¹ := by
    rw [sigmaPoly_bdfGeneral]; simp
  have haeval_one : ∀ Q : ℝ[X], aeval (1 : ℂ) Q = ((Q.eval 1 : ℝ) : ℂ) := fun Q ↦ by
    rw [aeval_def, ← map_one (algebraMap ℝ ℂ), eval₂_hom]
    rfl
  refine ⟨fun ζ hζ ↦ ?_, ?_, ?_⟩
  · by_cases h1 : ζ = 1
    · subst h1
      exact ⟨by simp, fun _ ↦ rfl⟩
    · have hlt := norm_lt_one_of_aeval_rhoPoly_bdfGeneral_ne_one hk1 hk6 hζ h1
      exact ⟨hlt.le, fun heq ↦ absurd heq hlt.ne⟩
  · rw [haeval_one, hρ1, Complex.ofReal_zero]
  · rw [haeval_one, hρ'1, hσ1]
    exact_mod_cast inv_ne_zero (bdfHarmonic_ne_zero hk1)

/-- The generating polynomial of `bdfGeneral k` satisfies the Dahlquist root condition for
$1 \le k \le 6$. -/
theorem satisfiesDahlquistRootCondition_bdfGeneral {k : ℕ} (hk1 : 1 ≤ k) (hk6 : k ≤ 6) :
    LinearMultistep.SatisfiesDahlquistRootCondition (bdfGeneral k).rhoPoly := by
  obtain ⟨hroots, _, hderiv⟩ := bdfGeneral_strict_root_structure hk1 hk6
  rw [LinearMultistep.satisfiesDahlquistRootCondition_iff]
  intro ζ hζ
  obtain ⟨hle, heq1⟩ := hroots ζ hζ
  exact ⟨hle, fun hn1 ↦ by rw [heq1 hn1]; exact hderiv⟩

/-- Every $k$-step BDF method `bdfGeneral k` with $1 \le k \le 6$ is zero-stable. -/
theorem isZeroStable_bdfGeneral {k : ℕ} (hk1 : 1 ≤ k) (hk6 : k ≤ 6) :
    (bdfGeneral k).IsZeroStable :=
  (LinearMultistep.isZeroStable_iff_satisfiesDahlquistRootCondition hk1
    (isNormalized_bdfGeneral hk1)).mpr (satisfiesDahlquistRootCondition_bdfGeneral hk1 hk6)

end BDFRootStructure

end GeneralBDF

end Papers.arxiv_2307_01345
