module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahiro Watanabe, "On the calculation of
   the ramified Siegel series", arXiv:2302.04429 (v2), https://arxiv.org/abs/2302.04429, DOI:
   https://doi.org/10.1007/s40993-026-00708-3. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.LocalField.WeilHilbertCocycle
public import Papers.arxiv_2302_04429.PartitionInvariants
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.NumberTheory.LocalField.MultiplicativeGroup
import TauCeti.NumberTheory.LocalField.QuadraticForm.OddResidue.Padic
import TauCeti.NumberTheory.LocalField.Squares

/-!
# Order-Zero Weil Constants, Gauss-Sum Pairings, and Exponent Recombination

This module formalizes Section 3.4 (order-zero Weil constants, local quadratic Gauss integrals,
the Hilbert-symbol cocycle, non-square unit twists, and the odd-prime $p$-adic evaluation) and
the Section 4 Gauss-sum column evaluations and partition exponent recombination identities for
Masahiro Watanabe, *On the calculation of the ramified Siegel series* (`arXiv:2302.04429v2`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2302_04429.weilConstant_orderZero_spec`,
  `Papers.arxiv_2302_04429.weilConstant_orderZero_unique`,
  `Papers.arxiv_2302_04429.weilConstant_mul_sq_eq`: Definition 3.1 functional equation,
  uniqueness, and square-invariance for order-zero additive characters on $C_c^\infty(F)$.
- `Papers.arxiv_2302_04429.weilConstant_cocycle_hilbert`: Lemma 3.3 Hilbert-symbol cocycle
  $\alpha_\psi(a)\,\alpha_\psi(b)/(\alpha_\psi(ab)\,\alpha_\psi(1)) = \langle a, b \rangle_F$.
- `Papers.arxiv_2302_04429.localQuadGaussIntegral_eq_weilConstant_of_ord_neg`,
  `Papers.arxiv_2302_04429.localQuadGaussIntegral_unit_mul_zpow`,
  `Papers.arxiv_2302_04429.unitQuadGaussIntegral_unit_mul_zpow`: Lemma 3.4 and explicit shell
  formulas for $I_\psi(v \pi^k)$ and $I_\psi^*(v \pi^k)$.
- `Papers.arxiv_2302_04429.weilConstant_nonsquare_mul_ite`: Lemma 3.5 non-square unit twist
  $\alpha_\psi(\delta a) = \pm \alpha_\psi(a)$ according to valuation parity.
- `Papers.arxiv_2302_04429.weilConstant_padic_prime`,
  `Papers.arxiv_2302_04429.weilConstant_padic_three_ne_I`: Remark 3.1 odd-prime evaluation
  $\alpha_\psi(p) \in \{1, -i\}$ on $\mathbb{Q}_p$ and $\mathbb{Q}_3$ witness.
- `Papers.arxiv_2302_04429.chiUnit`, `Papers.arxiv_2302_04429.chiNegOne`,
  `Papers.arxiv_2302_04429.sum_nonsquare_pair_chi_prod_weilConstant`,
  `Papers.arxiv_2302_04429.sum_nonsquare_pair_prod_weilConstant`,
  `Papers.arxiv_2302_04429.weilConstant_mul_eq_ramifiedQuadChar_of_odd`,
  `Papers.arxiv_2302_04429.weilConstant_mul_ne_ramifiedQuadChar_padicThree`: Lemmas 4.2 and 4.3
  (with $\mathbb{Q}_3$ even-valuation counterexample).
- `Papers.arxiv_2302_04429.fixedOffDiagExpTwo`,
  `Papers.arxiv_2302_04429.fixedColumnFactorChi`,
  `Papers.arxiv_2302_04429.fixedColumnFactorTriv`,
  `Papers.arxiv_2302_04429.fixedColumnFactorGen`,
  `Papers.arxiv_2302_04429.fixedColumnFactorChi_eq`,
  `Papers.arxiv_2302_04429.fixedColumnFactorTriv_eq`,
  `Papers.arxiv_2302_04429.fixedColumnFactorGen_of_neg`,
  `Papers.arxiv_2302_04429.fixedColumnFactorGen_of_nonneg`: Lemma 4.1 and its
  $\omega = \mathbf{1}$ and Section 4 general-$t$ counterparts.
- `Papers.arxiv_2302_04429.twoCycleExp`,
  `Papers.arxiv_2302_04429.two_mul_twoCycleExp_add_fixed_eq_sum_rhoTildeTwo`,
  `Papers.arxiv_2302_04429.two_mul_twoCycleExp_add_fixed_lt_eq_sum_rhoTildeTwo_lt`:
  $2$-cycle exponent $d(\sigma, h, \beta)$ and Section 4 recombination into
  $\tilde{\rho}_{l,\lambda}$.

## Source correspondence

- `On_the_calculation_of_the_ramified_Siegel_series_250901.tex`
  lines 679–684, 766–828, 949–959, 976–1024, 1054–1195, 1222–1231, 1303–1328: Definition 3.1,
  Lemmas 3.3–3.5, Remark 3.1, Lemmas 4.1–4.3, column factors $q_{i,\lambda}(\sigma; B)$,
  $q^{\mathbf{1}}_{i,\lambda}(B)$, $q'_{i,\lambda}(\sigma; B)$, and exponent recombination into
  $\tilde{\rho}_{l,\lambda}(\sigma; B)$.

## Formalization notes

- **Remark 3.1 (`On_the_calculation_of_the_ramified_Siegel_series_250901.tex` lines 818–828)**:
  For $\psi(x) = \exp(-2\pi i \{x\}_p)$ with the minus sign specified at line 820
  (`IsNonarchimedeanLocalField.padicNegStdAddChar p`), the quadratic Gauss sum at $-1 \bmod p$
  evaluates to $-i \sqrt{p}$ when $p \equiv 3 \pmod 4$, giving $\alpha_\psi(p) = -i$ rather
  than $+i$ (`weilConstant_padic_prime`, with explicit counterexample
  `weilConstant_padic_three_ne_I` at $p = 3$).
- **Lemma 4.3 (`On_the_calculation_of_the_ramified_Siegel_series_250901.tex` lines 1137–1140)**:
  While `arXiv:2302.04429v1` stated $\alpha_\psi(a)\,\alpha_\psi(b) = \chi(-ab)$
  for $a, b \in \pi\mathfrak{o}$ and `arXiv:2302.04429v2` narrowed the statement to
  $a, b \in \pi\mathfrak{o}^\times$, `weilConstant_mul_eq_ramifiedQuadChar_of_odd` proves the
  general odd-valuation law for all $a, b \in F^\times$ with $v_F(a), v_F(b)$ odd (the generality
  used in Lemma 4.1 at lines 1168–1171), whereas it fails for even-valuation elements of
  $\pi\mathfrak{o}_F \setminus \{0\}$ when $q \equiv 3 \pmod 4$ ($\mathbb{Q}_3$ counterexample
  `weilConstant_mul_ne_ramifiedQuadChar_padicThree` at $\pi = 3$, $a = b = 9$).
-/

public section

namespace Papers.arxiv_2302_04429

open IsLocalRing IsNonarchimedeanLocalField MeasureTheory Multiplicative TauCeti
open scoped ValuativeRel

/-! ### Section 3.4: Order-Zero Weil Constant and Local Quadratic Gauss Integrals -/

section WeilAndGauss

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private lemma units_map_subtype_eq (u : 𝒪[F]ˣ) :
    Units.map (Subring.subtype 𝒪[F]).toMonoidHom u =
      Units.map (Subring.subtype 𝒪[F] : 𝒪[F] →* F) u :=
  Units.ext rfl

/-- **Definition 3.1 (`On_the_calculation_of_the_ramified_Siegel_series_250901.tex:766-772`):**
functional equation of the Weil constant $\alpha_\psi(a)$ on $C_c^\infty(F)$ with respect to the
normalized additive Haar measure $\mu_F$ ($\mu_F(\mathfrak{o}_F) = 1$) for an order-zero
character $\psi$ on a non-dyadic local field. -/
theorem weilConstant_orderZero_spec [MeasurableSpace F] [BorelSpace F]
    (h2u : IsUnit (2 : 𝒪[F])) {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    (hc : addCharConductor hψ = 0) (a : Fˣ) {φ : F → ℂ} (hφ : φ ∈ localSchwartz F) :
    ∫ x, φ x * ψ ((a : F) * x ^ 2) ∂(localAddHaar F) =
      weilConstant hψ (two_ne_zero_of_isUnit_two h2u) a *
        (((normalizedAbsoluteValue F (2 * (a : F)) : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        ∫ x, (∫ y, φ y * ψ (x * y) ∂(localAddHaar F)) * ψ (-x ^ 2 / (4 * (a : F)))
          ∂(localAddHaar F) := by
  have hμ := selfDualAddHaar_eq_localAddHaar_of_conductor_zero hψ hc
  have hw := (isWeilConstant_def hψ a (weilConstant hψ (two_ne_zero_of_isUnit_two h2u) a)).mp
    (isWeilConstant_weilConstant hψ (two_ne_zero_of_isUnit_two h2u) a) φ hφ
  simpa only [scalarFourierTransform_def, hμ] using hw

/-- Uniqueness of the Weil constant $\alpha_\psi(a)$ characterized by the Definition 3.1
functional equation for an order-zero character $\psi$. -/
theorem weilConstant_orderZero_unique [MeasurableSpace F] [BorelSpace F]
    (h2u : IsUnit (2 : 𝒪[F])) {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    (hc : addCharConductor hψ = 0) (a : Fˣ) (α : ℂ) :
    (∀ φ ∈ localSchwartz F,
      ∫ x, φ x * ψ ((a : F) * x ^ 2) ∂(localAddHaar F) =
        α * (((normalizedAbsoluteValue F (2 * (a : F)) : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          ∫ x, (∫ y, φ y * ψ (x * y) ∂(localAddHaar F)) * ψ (-x ^ 2 / (4 * (a : F)))
            ∂(localAddHaar F)) ↔
      α = weilConstant hψ (two_ne_zero_of_isUnit_two h2u) a := by
  have hμ := selfDualAddHaar_eq_localAddHaar_of_conductor_zero hψ hc
  simpa only [isWeilConstant_def, scalarFourierTransform_def, hμ] using
    isWeilConstant_iff hψ (two_ne_zero_of_isUnit_two h2u) a α

/-- Square-invariance $\alpha_\psi(a b^2) = \alpha_\psi(a)$
(`On_the_calculation_of_the_ramified_Siegel_series_250901.tex:781`). -/
theorem weilConstant_mul_sq_eq (h2u : IsUnit (2 : 𝒪[F])) {ψ : AddChar F ℂ}
    (hψ : IsSmoothUnitaryAddChar ψ) (a b : Fˣ) :
    weilConstant hψ (two_ne_zero_of_isUnit_two h2u) (a * b ^ 2) =
      weilConstant hψ (two_ne_zero_of_isUnit_two h2u) a :=
  weilConstant_mul_sq hψ (two_ne_zero_of_isUnit_two h2u) a b

/-- **Lemma 3.3 (`\label{Hilbert}`,
`On_the_calculation_of_the_ramified_Siegel_series_250901.tex:776-779`):** Weil's Hilbert-symbol
cocycle formula $\frac{\alpha_\psi(a)\,\alpha_\psi(b)}{\alpha_\psi(ab)\,\alpha_\psi(1)} =
\langle a, b \rangle_F$. -/
theorem weilConstant_cocycle_hilbert (h2u : IsUnit (2 : 𝒪[F])) {ψ : AddChar F ℂ}
    (hψ : IsSmoothUnitaryAddChar ψ) (a b : Fˣ) :
    weilConstant hψ (two_ne_zero_of_isUnit_two h2u) a *
        weilConstant hψ (two_ne_zero_of_isUnit_two h2u) b /
      (weilConstant hψ (two_ne_zero_of_isUnit_two h2u) (a * b) *
        weilConstant hψ (two_ne_zero_of_isUnit_two h2u) 1) =
      (TauCeti.hilbertSymbol a b : ℤ) :=
  weilConstant_cocycle_eq_hilbertSymbol hψ h2u a b

/-- **Lemma 3.4 (`On_the_calculation_of_the_ramified_Siegel_series_250901.tex:784-786`):** when
$v_F(a) < 0$, the local quadratic Gauss integral satisfies
$I_\psi(a) = \alpha_\psi(a)\,|a|_F^{-1/2}$. -/
theorem localQuadGaussIntegral_eq_weilConstant_of_ord_neg [MeasurableSpace F] [BorelSpace F]
    (h2u : IsUnit (2 : 𝒪[F])) {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    (hc : addCharConductor hψ = 0) {a : Fˣ} (ha : (normalizedValuation F a).toAdd < 0) :
    localQuadGaussIntegral ψ (a : F) =
      weilConstant hψ (two_ne_zero_of_isUnit_two h2u) a *
        (((normalizedAbsoluteValue F (a : F) : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) :=
  localQuadGaussIntegral_of_neg hψ hc h2u ha

private lemma toAdd_normalizedValuation_unit_mul_zpow {ϖ : Fˣ}
    (hϖ : normalizedValuation F ϖ = .ofAdd 1) (v : 𝒪[F]ˣ) (k : ℤ) :
    (normalizedValuation F
      (Units.map (Subring.subtype 𝒪[F]).toMonoidHom v * ϖ ^ k)).toAdd = k := by
  rw [units_map_subtype_eq, map_mul, normalizedValuation_integerUnits, one_mul,
    normalizedValuation_zpow_of_eq_ofAdd_one hϖ, toAdd_ofAdd]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private lemma coe_unit_mul_zpow (v : 𝒪[F]ˣ) (ϖ : Fˣ) (k : ℤ) :
    ((Units.map (Subring.subtype 𝒪[F]).toMonoidHom v * ϖ ^ k : Fˣ) : F) =
      ((v : 𝒪[F]) : F) * (ϖ : F) ^ k := by
  simp [Units.val_mul, Units.val_zpow_eq_zpow_val]

/-- Explicit shell evaluation of $I_\psi(v \pi^k)$ for $v \in \mathfrak{o}_F^\times$ and
$k \in \mathbb{Z}$
(`On_the_calculation_of_the_ramified_Siegel_series_250901.tex:1018-1022, 1072-1077`). -/
theorem localQuadGaussIntegral_unit_mul_zpow [MeasurableSpace F] [BorelSpace F]
    (h2u : IsUnit (2 : 𝒪[F])) {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    (hc : addCharConductor hψ = 0) {ϖ : Fˣ} (hϖ : normalizedValuation F ϖ = .ofAdd 1)
    (v : 𝒪[F]ˣ) (k : ℤ) :
    localQuadGaussIntegral ψ (((v : 𝒪[F]) : F) * (ϖ : F) ^ k) =
      if 0 ≤ k then 1
      else weilConstant hψ (two_ne_zero_of_isUnit_two h2u)
          (Units.map (Subring.subtype 𝒪[F]).toMonoidHom v * ϖ ^ k) *
        (Nat.card 𝓀[F] : ℂ) ^ ((k : ℂ) / 2) := by
  rw [← coe_unit_mul_zpow]
  have hv := toAdd_normalizedValuation_unit_mul_zpow hϖ v k
  split_ifs with hk
  · exact localQuadGaussIntegral_of_nonneg hψ hc (by omega)
  · rw [localQuadGaussIntegral_of_neg_cpow hψ hc h2u (by omega), hv]

/-- Explicit shell evaluation of the unit quadratic Gauss integral $I_\psi^*(v \pi^k)$ for
$v \in \mathfrak{o}_F^\times$ and $k \in \mathbb{Z}$
(`On_the_calculation_of_the_ramified_Siegel_series_250901.tex:1023, 1088-1094`). -/
theorem unitQuadGaussIntegral_unit_mul_zpow [MeasurableSpace F] [BorelSpace F]
    (h2u : IsUnit (2 : 𝒪[F])) {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    (hc : addCharConductor hψ = 0) {ϖ : Fˣ} (hϖ : normalizedValuation F ϖ = .ofAdd 1)
    (v : 𝒪[F]ˣ) (k : ℤ) :
    unitQuadGaussIntegral ψ (((v : 𝒪[F]) : F) * (ϖ : F) ^ k) =
      if 0 ≤ k then 1 - (Nat.card 𝓀[F] : ℂ)⁻¹
      else if k = -1 then
        weilConstant hψ (two_ne_zero_of_isUnit_two h2u)
            (Units.map (Subring.subtype 𝒪[F]).toMonoidHom v * ϖ⁻¹) *
          (Nat.card 𝓀[F] : ℂ) ^ (-(1 : ℂ) / 2) - (Nat.card 𝓀[F] : ℂ)⁻¹
      else 0 := by
  rw [← coe_unit_mul_zpow]
  have hv := toAdd_normalizedValuation_unit_mul_zpow hϖ v k
  split_ifs with hk hk1
  · exact unitQuadGaussIntegral_of_nonneg hψ hc (by omega)
  · subst hk1
    rw [unitQuadGaussIntegral_of_eq_neg_one hψ hc h2u hv, zpow_neg_one, neg_div]
  · exact unitQuadGaussIntegral_of_le_neg_two hψ hc h2u (by omega)

/-- **Lemma 3.5 (`\label{Weildelta}`,
`On_the_calculation_of_the_ramified_Siegel_series_250901.tex:798-804`):** twisting by a non-square
integral unit $\delta \in \mathfrak{o}_F^\times \setminus (\mathfrak{o}_F^\times)^2$ multiplies
$\alpha_\psi(a)$ by $+1$ when $v_F(a)$ is even and by $-1$ when $v_F(a)$ is odd. -/
theorem weilConstant_nonsquare_mul_ite (h2u : IsUnit (2 : 𝒪[F])) {ψ : AddChar F ℂ}
    (hψ : IsSmoothUnitaryAddChar ψ) (hc : addCharConductor hψ = 0)
    {δ : 𝒪[F]ˣ} (hδ : ¬ IsSquare δ) (a : Fˣ) :
    weilConstant hψ (two_ne_zero_of_isUnit_two h2u)
        (Units.map (Subring.subtype 𝒪[F]).toMonoidHom δ * a) =
      if Even (normalizedValuation F a).toAdd then
        weilConstant hψ (two_ne_zero_of_isUnit_two h2u) a
      else
        -weilConstant hψ (two_ne_zero_of_isUnit_two h2u) a := by
  rw [units_map_subtype_eq, weilConstant_nonsquare_unit_mul hψ hc h2u hδ a]
  split_ifs with hev
  · rcases hev with ⟨m, hm⟩
    rw [hm, ← two_mul, zpow_mul, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, one_mul]
  · rcases Int.not_even_iff_odd.mp hev with ⟨m, hm⟩
    rw [hm, zpow_add_one₀ (by norm_num), zpow_mul, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num,
      one_zpow, one_mul, neg_one_mul]

end WeilAndGauss

/-- **Remark 3.1 (`On_the_calculation_of_the_ramified_Siegel_series_250901.tex:818-828`,
Formalization Note #3):** for any odd prime $p$ and the standard order-zero character
$\psi(r / p^k) = \exp(-2\pi i r / p^k)$ on $\mathbb{Q}_p$, $\alpha_\psi(p) = 1$ if
$p \equiv 1 \pmod 4$ and $\alpha_\psi(p) = -i$ if $p \equiv 3 \pmod 4$. -/
theorem weilConstant_padic_prime (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    weilConstant (isSmoothUnitaryAddChar_padicNegStdAddChar p)
      (two_ne_zero_of_isUnit_two (Padic.isUnit_two_integerRing hp))
      (Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) =
      if p % 4 = 1 then 1 else -Complex.I :=
  weilConstant_padicNegStdAddChar_prime p hp

/-- **Counterexample for Remark 3.1
(`On_the_calculation_of_the_ramified_Siegel_series_250901.tex:825`, Formalization Note #3):** on
$\mathbb{Q}_3$ with $\psi(r / 3^k) = \exp(-2\pi i r / 3^k)$, $\alpha_\psi(3) = -i \neq i$. -/
theorem weilConstant_padic_three_ne_I :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    weilConstant (isSmoothUnitaryAddChar_padicNegStdAddChar 3)
        (two_ne_zero_of_isUnit_two (Padic.isUnit_two_integerRing (by decide)))
        (Units.mk0 (3 : ℚ_[3]) (by norm_num)) = -Complex.I ∧
      weilConstant (isSmoothUnitaryAddChar_padicNegStdAddChar 3)
        (two_ne_zero_of_isUnit_two (Padic.isUnit_two_integerRing (by decide)))
        (Units.mk0 (3 : ℚ_[3]) (by norm_num)) ≠ Complex.I := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hval : weilConstant (isSmoothUnitaryAddChar_padicNegStdAddChar 3)
      (two_ne_zero_of_isUnit_two (Padic.isUnit_two_integerRing (by decide)))
      (Units.mk0 (3 : ℚ_[3]) (by norm_num)) = -Complex.I := by
    simpa using weilConstant_padic_prime 3 (by decide)
  refine ⟨hval, fun hEq ↦ ?_⟩
  have him := congrArg Complex.im (hval.symm.trans hEq)
  norm_num at him

/-! ### Section 4: Ramified Character Restrictions and Gauss-Sum Pairings -/

section GaussPairings

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Complex-valued restriction $u \mapsto \chi(u)$ of `ramifiedQuadChar` to
$\mathfrak{o}_F^\times$. -/
noncomputable def chiUnit (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ) (u : 𝒪[F]ˣ) : ℂ :=
  (ramifiedQuadChar h2u ϖ (Units.map (Subring.subtype 𝒪[F]).toMonoidHom u) : ℂ)

/-- Explicit formula for `chiUnit`. -/
theorem chiUnit_def (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ) (u : 𝒪[F]ˣ) :
    chiUnit h2u ϖ u =
      (ramifiedQuadChar h2u ϖ (Units.map (Subring.subtype 𝒪[F]).toMonoidHom u) : ℂ) := by
  rfl

/-- Complex value $\chi(-1) = (\pi, -1)_F \in \{\pm 1\}$ of `ramifiedQuadChar` at $-1$. -/
noncomputable def chiNegOne (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ) : ℂ :=
  (ramifiedQuadChar h2u ϖ (-1) : ℂ)

/-- Explicit formula for `chiNegOne`. -/
theorem chiNegOne_def (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ) :
    chiNegOne h2u ϖ = (ramifiedQuadChar h2u ϖ (-1) : ℂ) := by rfl

/-- `chiUnit` sends $1 \in \mathfrak{o}_F^\times$ to $1$. -/
@[simp, grind =]
theorem chiUnit_one (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ) : chiUnit h2u ϖ 1 = 1 := by
  simp [chiUnit]

/-- Multiplicativity of `chiUnit` on $\mathfrak{o}_F^\times$. -/
theorem chiUnit_mul (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ) (u v : 𝒪[F]ˣ) :
    chiUnit h2u ϖ (u * v) = chiUnit h2u ϖ u * chiUnit h2u ϖ v := by
  simp [chiUnit, map_mul]

/-- Every value of `chiUnit` squares to $1$. -/
@[simp, grind =]
theorem chiUnit_sq (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ) (u : 𝒪[F]ˣ) :
    chiUnit h2u ϖ u ^ 2 = 1 := by
  rw [chiUnit_def, ← Units.val_pow_eq_pow_val, ramifiedQuadChar_sq, Units.val_one]

/-- Evaluation of `chiUnit` at $-1 \in \mathfrak{o}_F^\times$ equals `chiNegOne`. -/
@[simp, grind =]
theorem chiUnit_neg_one (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ) :
    chiUnit h2u ϖ (-1) = chiNegOne h2u ϖ := by
  rw [chiUnit_def, chiNegOne_def]; congr 2

/-- Sign rule $\chi(-u) = \chi(-1)\,\chi(u)$ on $\mathfrak{o}_F^\times$. -/
theorem chiUnit_neg (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ) (u : 𝒪[F]ˣ) :
    chiUnit h2u ϖ (-u) = chiNegOne h2u ϖ * chiUnit h2u ϖ u := by
  rw [show (-u : 𝒪[F]ˣ) = (-1) * u from Units.ext (by simp), chiUnit_mul, chiUnit_neg_one]

/-- `chiNegOne` squares to $1$. -/
@[simp, grind =]
theorem chiNegOne_sq (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ) : chiNegOne h2u ϖ ^ 2 = 1 := by
  rw [chiNegOne_def, ← Units.val_pow_eq_pow_val, ramifiedQuadChar_sq, Units.val_one]

/-- `chiNegOne` is nonzero. -/
theorem chiNegOne_ne_zero (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ) : chiNegOne h2u ϖ ≠ 0 :=
  Units.ne_zero _

/-- On any non-square integral unit
$\delta \in \mathfrak{o}_F^\times \setminus (\mathfrak{o}_F^\times)^2$, $\chi(\delta) = -1$. -/
theorem chiUnit_nonsquare (h2u : IsUnit (2 : 𝒪[F])) {ϖ : Fˣ}
    (hϖ : normalizedValuation F ϖ = .ofAdd 1) {δ : 𝒪[F]ˣ} (hδ : ¬ IsSquare δ) :
    chiUnit h2u ϖ δ = -1 := by
  have : Invertible (2 : F) := invertibleOfNonzero (two_ne_zero_of_isUnit_two h2u)
  rw [chiUnit_def, units_map_subtype_eq, ramifiedQuadChar_apply]
  change ((TauCeti.hilbertSymbol ϖ
    (Units.map (Subring.subtype 𝒪[F] : 𝒪[F] →* F) δ) : ℤ) : ℂ) = -1
  rw [TauCeti.hilbertSymbol_comm, hilbertSymbol_nonsquare_unit_uniformizer h2u hδ hϖ]
  norm_num

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private lemma one_ne_of_not_isSquare {δ : 𝒪[F]ˣ} (hδ : ¬ IsSquare δ) : (1 : 𝒪[F]ˣ) ≠ δ := by
  rintro rfl; exact hδ ⟨1, (mul_one 1).symm⟩

private lemma prod_weilConstant_nonsquare_finset {ι : Type*} (h2u : IsUnit (2 : 𝒪[F]))
    {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ) (hc : addCharConductor hψ = 0)
    {δ : 𝒪[F]ˣ} (hδ : ¬ IsSquare δ) (S : Finset ι) (a : ι → Fˣ) :
    (∏ k ∈ S, weilConstant hψ (two_ne_zero_of_isUnit_two h2u)
        (Units.map (Subring.subtype 𝒪[F]).toMonoidHom δ * a k)) =
      (-1 : ℂ) ^ (S.filter fun k ↦ Odd (normalizedValuation F (a k)).toAdd).card *
        ∏ k ∈ S, weilConstant hψ (two_ne_zero_of_isUnit_two h2u) (a k) := by
  have hterm (k : ι) :
      weilConstant hψ (two_ne_zero_of_isUnit_two h2u)
          (Units.map (Subring.subtype 𝒪[F]).toMonoidHom δ * a k) =
        (if Odd (normalizedValuation F (a k)).toAdd then (-1 : ℂ) else 1) *
          weilConstant hψ (two_ne_zero_of_isUnit_two h2u) (a k) := by
    rw [weilConstant_nonsquare_mul_ite h2u hψ hc hδ (a k)]
    by_cases hodd : Odd (normalizedValuation F (a k)).toAdd
    · rw [ite_eq_left hodd, ite_eq_right (Int.not_even_iff_odd.mpr hodd), neg_one_mul]
    · rw [ite_eq_right hodd, ite_eq_left (Int.not_odd_iff_even.mp hodd), one_mul]
  simp_rw [hterm, Finset.prod_mul_distrib]; congr 1
  rw [← Finset.prod_filter_mul_prod_filter_not S
    (fun k ↦ Odd (normalizedValuation F (a k)).toAdd)]
  have h1 : (∏ x ∈ S.filter (fun k ↦ Odd (normalizedValuation F (a k)).toAdd),
      if Odd (normalizedValuation F (a x)).toAdd then (-1 : ℂ) else 1) =
      (-1 : ℂ) ^ (S.filter fun k ↦ Odd (normalizedValuation F (a k)).toAdd).card := by
    rw [Finset.prod_congr rfl fun x hx ↦ ite_eq_left (Finset.mem_filter.mp hx).2,
      Finset.prod_const]
  have h2 : (∏ x ∈ S.filter (fun k ↦ ¬ Odd (normalizedValuation F (a k)).toAdd),
      if Odd (normalizedValuation F (a x)).toAdd then (-1 : ℂ) else 1) = 1 := by
    rw [Finset.prod_congr rfl fun x hx ↦ ite_eq_right (Finset.mem_filter.mp hx).2,
      Finset.prod_const_one]
  rw [h1, h2, mul_one]

/-- Finset form of **Lemma 4.2
(`On_the_calculation_of_the_ramified_Siegel_series_250901.tex:1111-1122`)**: summing
$\chi(\varepsilon)\prod_{k \in S} \alpha_\psi(\varepsilon a_k)$ over
$\varepsilon \in \{1, \delta\}$ isolates odd-cardinality odd-valuation subsets. -/
theorem sum_nonsquare_pair_chi_prod_weilConstant_finset {ι : Type*} [DecidableEq 𝒪[F]ˣ]
    (h2u : IsUnit (2 : 𝒪[F])) {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    (hc : addCharConductor hψ = 0) {ϖ : Fˣ} (hϖ : normalizedValuation F ϖ = .ofAdd 1)
    {δ : 𝒪[F]ˣ} (hδ : ¬ IsSquare δ) (S : Finset ι) (a : ι → Fˣ) :
    (∑ ε ∈ ({1, δ} : Finset 𝒪[F]ˣ),
      chiUnit h2u ϖ ε *
        ∏ k ∈ S, weilConstant hψ (two_ne_zero_of_isUnit_two h2u)
          (Units.map (Subring.subtype 𝒪[F]).toMonoidHom ε * a k)) =
      if Odd (S.filter fun k ↦ Odd (normalizedValuation F (a k)).toAdd).card then
        2 * ∏ k ∈ S, weilConstant hψ (two_ne_zero_of_isUnit_two h2u) (a k)
      else 0 := by
  classical
  rw [Finset.sum_pair (one_ne_of_not_isSquare hδ), chiUnit_one, one_mul,
    chiUnit_nonsquare h2u hϖ hδ]
  simp only [map_one, one_mul]
  rw [prod_weilConstant_nonsquare_finset h2u hψ hc hδ S a]
  split_ifs with hodd
  · rw [Odd.neg_one_pow hodd]; ring
  · rw [(Nat.not_odd_iff_even.mp hodd).neg_one_pow]; ring

/-- **Lemma 4.2 (`On_the_calculation_of_the_ramified_Siegel_series_250901.tex:1111-1122`):** for
any finite index type $\iota$ (such as `Fin r`) and $a : \iota \to F^\times$, with
$A = \{k \mid v_F(a_k) \text{ is odd}\}$,
$\sum_{\varepsilon \in \{1, \delta\}} \chi(\varepsilon) \prod_k \alpha_\psi(\varepsilon a_k)$
equals $2 \prod_k \alpha_\psi(a_k)$ if $\#A$ is odd and $0$ if $\#A$ is even. -/
theorem sum_nonsquare_pair_chi_prod_weilConstant {ι : Type*} [Fintype ι] [DecidableEq 𝒪[F]ˣ]
    (h2u : IsUnit (2 : 𝒪[F])) {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    (hc : addCharConductor hψ = 0) {ϖ : Fˣ} (hϖ : normalizedValuation F ϖ = .ofAdd 1)
    {δ : 𝒪[F]ˣ} (hδ : ¬ IsSquare δ) (a : ι → Fˣ) :
    (∑ ε ∈ ({1, δ} : Finset 𝒪[F]ˣ),
      chiUnit h2u ϖ ε *
        ∏ k : ι, weilConstant hψ (two_ne_zero_of_isUnit_two h2u)
          (Units.map (Subring.subtype 𝒪[F]).toMonoidHom ε * a k)) =
      if Odd (Finset.univ.filter fun k : ι ↦ Odd (normalizedValuation F (a k)).toAdd).card then
        2 * ∏ k : ι, weilConstant hψ (two_ne_zero_of_isUnit_two h2u) (a k)
      else 0 := by
  classical
  simpa using sum_nonsquare_pair_chi_prod_weilConstant_finset h2u hψ hc hϖ hδ Finset.univ a

/-- Finset untwisted counterpart of Lemma 4.2
(`On_the_calculation_of_the_ramified_Siegel_series_250901.tex:1303-1328`): summing
$\prod_{k \in S} \alpha_\psi(\varepsilon a_k)$ over $\varepsilon \in \{1, \delta\}$ isolates
even-cardinality odd-valuation subsets. -/
theorem sum_nonsquare_pair_prod_weilConstant_finset {ι : Type*} [DecidableEq 𝒪[F]ˣ]
    (h2u : IsUnit (2 : 𝒪[F])) {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    (hc : addCharConductor hψ = 0) {δ : 𝒪[F]ˣ} (hδ : ¬ IsSquare δ) (S : Finset ι)
    (a : ι → Fˣ) :
    (∑ ε ∈ ({1, δ} : Finset 𝒪[F]ˣ),
      ∏ k ∈ S, weilConstant hψ (two_ne_zero_of_isUnit_two h2u)
        (Units.map (Subring.subtype 𝒪[F]).toMonoidHom ε * a k)) =
      if Even (S.filter fun k ↦ Odd (normalizedValuation F (a k)).toAdd).card then
        2 * ∏ k ∈ S, weilConstant hψ (two_ne_zero_of_isUnit_two h2u) (a k)
      else 0 := by
  classical
  rw [Finset.sum_pair (one_ne_of_not_isSquare hδ)]
  simp only [map_one, one_mul]
  rw [prod_weilConstant_nonsquare_finset h2u hψ hc hδ S a]
  split_ifs with hev
  · rw [hev.neg_one_pow]; ring
  · rw [(Nat.not_even_iff_odd.mp hev).neg_one_pow]; ring

/-- Untwisted counterpart of Lemma 4.2
(`On_the_calculation_of_the_ramified_Siegel_series_250901.tex:1303-1328`) for
$\omega = \mathbf{1}$: $\sum_{\varepsilon \in \{1, \delta\}} \prod_k \alpha_\psi(\varepsilon a_k)$
equals $2 \prod_k \alpha_\psi(a_k)$ if $\#A$ is even and $0$ if $\#A$ is odd. -/
theorem sum_nonsquare_pair_prod_weilConstant {ι : Type*} [Fintype ι] [DecidableEq 𝒪[F]ˣ]
    (h2u : IsUnit (2 : 𝒪[F])) {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    (hc : addCharConductor hψ = 0) {δ : 𝒪[F]ˣ} (hδ : ¬ IsSquare δ) (a : ι → Fˣ) :
    (∑ ε ∈ ({1, δ} : Finset 𝒪[F]ˣ),
      ∏ k : ι, weilConstant hψ (two_ne_zero_of_isUnit_two h2u)
        (Units.map (Subring.subtype 𝒪[F]).toMonoidHom ε * a k)) =
      if Even (Finset.univ.filter fun k : ι ↦ Odd (normalizedValuation F (a k)).toAdd).card then
        2 * ∏ k : ι, weilConstant hψ (two_ne_zero_of_isUnit_two h2u) (a k)
      else 0 := by
  classical
  simpa using sum_nonsquare_pair_prod_weilConstant_finset h2u hψ hc hδ Finset.univ a

/-- **Lemma 4.3 (`\label{chi}`,
`On_the_calculation_of_the_ramified_Siegel_series_250901.tex:1137-1140`, Formalization Note #4):**
for $a, b \in F^\times$ with $v_F(a)$ and $v_F(b)$ both odd,
$\alpha_\psi(a)\,\alpha_\psi(b) = \chi(-ab)$. -/
theorem weilConstant_mul_eq_ramifiedQuadChar_of_odd (h2u : IsUnit (2 : 𝒪[F]))
    {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ) (hc : addCharConductor hψ = 0)
    {ϖ : Fˣ} (hϖ : normalizedValuation F ϖ = .ofAdd 1) {a b : Fˣ}
    (ha : Odd (normalizedValuation F a).toAdd) (hb : Odd (normalizedValuation F b).toAdd) :
    weilConstant hψ (two_ne_zero_of_isUnit_two h2u) a *
        weilConstant hψ (two_ne_zero_of_isUnit_two h2u) b =
      (ramifiedQuadChar h2u ϖ (-a * b) : ℂ) := by
  rw [weilConstant_mul_of_odd_valuation hψ hc h2u hϖ ha hb, ramifiedQuadChar_apply, neg_mul]; rfl

end GaussPairings

/-- **Counterexample for Lemma 4.3
(`On_the_calculation_of_the_ramified_Siegel_series_250901.tex:1137-1140`, Formalization Note #4):**
on $\mathbb{Q}_3$ with uniformizer $\pi = 3$ and $a = b = 9 \in 3\mathbb{Z}_3 \setminus \{0\}$
($v_{\mathbb{Q}_3}(9) = 2$), $\alpha_\psi(9)\,\alpha_\psi(9) = 1 \neq -1 = \chi(-81)$. -/
theorem weilConstant_mul_ne_ramifiedQuadChar_padicThree :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let hψ := isSmoothUnitaryAddChar_padicNegStdAddChar 3
    let h2u : IsUnit (2 : 𝒪[ℚ_[3]]) := Padic.isUnit_two_integerRing (by decide)
    let ϖ : ℚ_[3]ˣ := Units.mk0 (3 : ℚ_[3]) (by norm_num)
    let a : ℚ_[3]ˣ := Units.mk0 (9 : ℚ_[3]) (by norm_num)
    (normalizedValuation ℚ_[3] a).toAdd = 2 ∧
      weilConstant hψ (two_ne_zero_of_isUnit_two h2u) a *
          weilConstant hψ (two_ne_zero_of_isUnit_two h2u) a = 1 ∧
      (ramifiedQuadChar h2u ϖ (-a * a) : ℂ) = -1 ∧
      weilConstant hψ (two_ne_zero_of_isUnit_two h2u) a *
          weilConstant hψ (two_ne_zero_of_isUnit_two h2u) a ≠
        (ramifiedQuadChar h2u ϖ (-a * a) : ℂ) := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩; dsimp only
  set hψ := isSmoothUnitaryAddChar_padicNegStdAddChar 3
  set h2u : IsUnit (2 : 𝒪[ℚ_[3]]) := Padic.isUnit_two_integerRing (by decide)
  set ϖ : ℚ_[3]ˣ := Units.mk0 (3 : ℚ_[3]) (by norm_num)
  set a : ℚ_[3]ˣ := Units.mk0 (9 : ℚ_[3]) (by norm_num)
  have ha_sq : a = ϖ ^ (2 : ℕ) := by ext; norm_num [a, ϖ]
  have hϖ := (isUniformizer_def ϖ).mp (TauCeti.Padic.isUniformizer_natCast_self 3)
  have hva : (normalizedValuation ℚ_[3] a).toAdd = 2 := by
    rw [ha_sq, map_pow, hϖ, toAdd_pow, toAdd_ofAdd]; rfl
  rcases weilConstant_mul_even_valuation_sharpness_padic_three with ⟨hwc, hsym, hne⟩
  rw [← ha_sq] at hwc hsym hne
  have hchi : (ramifiedQuadChar h2u ϖ (-a * a) : ℂ) =
      ((TauCeti.hilbertSymbol ϖ (-(a * a)) : ℤ) : ℂ) := by
    rw [ramifiedQuadChar_apply, neg_mul]; rfl
  exact ⟨hva, hwc, hchi.trans hsym, hchi.symm ▸ hne⟩

/-! ### Section 4: Fixed-Point Column Factors $q_{i,\lambda}$, $q^{\mathbf{1}}_{i,\lambda}$,
and $q'_{i,\lambda}$ -/

section FixedColumnFactors

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Twice the off-diagonal Gauss exponent $2 r'_i = \sum_{k < i} \min(e_k + \lambda, 0) +
\sum_{k > i} \min(e_k + \lambda + 2, 0)$ from Lemma 4.1
(`On_the_calculation_of_the_ramified_Siegel_series_250901.tex:1062-1063`). -/
def fixedOffDiagExpTwo {n : ℕ} (e : Fin n → ℤ) (i : Fin n) (lam : ℤ) : ℤ :=
  (∑ k ∈ Finset.univ.filter (· < i), min (e k + lam) 0) +
    (∑ k ∈ Finset.univ.filter (i < ·), min (e k + lam + 2) 0)

/-- Explicit formula for `fixedOffDiagExpTwo`. -/
theorem fixedOffDiagExpTwo_def {n : ℕ} (e : Fin n → ℤ) (i : Fin n) (lam : ℤ) :
    fixedOffDiagExpTwo e i lam =
      (∑ k ∈ Finset.univ.filter (· < i), min (e k + lam) 0) +
        (∑ k ∈ Finset.univ.filter (i < ·), min (e k + lam + 2) 0) := by
  rfl

/-- Weighted fixed-point column Gauss-integral summand
$\omega(\varepsilon)\, I_\psi^*(-\varepsilon v_i \pi^{e_i+\lambda})
\prod_{k < i} I_\psi(-\varepsilon v_k \pi^{e_k+\lambda})
\prod_{k > i} I_\psi(-\varepsilon v_k \pi^{e_k+\lambda+2})$
(`On_the_calculation_of_the_ramified_Siegel_series_250901.tex:986-990, 1007-1010`). -/
noncomputable def fixedColumnTerm [MeasurableSpace F] [BorelSpace F] {n : ℕ}
    (ψ : AddChar F ℂ) (ϖ : Fˣ) (v : Fin n → 𝒪[F]ˣ) (e : Fin n → ℤ)
    (i : Fin n) (lam : ℤ) (weight : 𝒪[F]ˣ → ℂ) (ε : 𝒪[F]ˣ) : ℂ :=
  weight ε *
    unitQuadGaussIntegral ψ (-((ε : 𝒪[F]) : F) * ((v i : 𝒪[F]) : F) * (ϖ : F) ^ (e i + lam)) *
    (∏ k ∈ Finset.univ.filter (· < i),
      localQuadGaussIntegral ψ
        (-((ε : 𝒪[F]) : F) * ((v k : 𝒪[F]) : F) * (ϖ : F) ^ (e k + lam))) *
    (∏ k ∈ Finset.univ.filter (i < ·),
      localQuadGaussIntegral ψ
        (-((ε : 𝒪[F]) : F) * ((v k : 𝒪[F]) : F) * (ϖ : F) ^ (e k + lam + 2)))

/-- Explicit product formula for `fixedColumnTerm`. -/
theorem fixedColumnTerm_def [MeasurableSpace F] [BorelSpace F] {n : ℕ}
    (ψ : AddChar F ℂ) (ϖ : Fˣ) (v : Fin n → 𝒪[F]ˣ) (e : Fin n → ℤ)
    (i : Fin n) (lam : ℤ) (weight : 𝒪[F]ˣ → ℂ) (ε : 𝒪[F]ˣ) :
    fixedColumnTerm ψ ϖ v e i lam weight ε =
      weight ε *
        unitQuadGaussIntegral ψ
          (-((ε : 𝒪[F]) : F) * ((v i : 𝒪[F]) : F) * (ϖ : F) ^ (e i + lam)) *
        (∏ k ∈ Finset.univ.filter (· < i),
          localQuadGaussIntegral ψ
            (-((ε : 𝒪[F]) : F) * ((v k : 𝒪[F]) : F) * (ϖ : F) ^ (e k + lam))) *
        (∏ k ∈ Finset.univ.filter (i < ·),
          localQuadGaussIntegral ψ
            (-((ε : 𝒪[F]) : F) * ((v k : 𝒪[F]) : F) * (ϖ : F) ^ (e k + lam + 2))) := by
  rfl

/-- Fixed-point column Gauss-sum factor $q_{i,\lambda}(\sigma; B)$ for $\omega = \chi$
(`On_the_calculation_of_the_ramified_Siegel_series_250901.tex:986-990`). -/
noncomputable def fixedColumnFactorChi [MeasurableSpace F] [BorelSpace F] [DecidableEq 𝒪[F]ˣ]
    {n : ℕ} (h2u : IsUnit (2 : 𝒪[F])) (ψ : AddChar F ℂ) (ϖ : Fˣ) (δ : 𝒪[F]ˣ)
    (v : Fin n → 𝒪[F]ˣ) (e : Fin n → ℤ) (i : Fin n) (lam : ℤ) : ℂ :=
  ∑ ε ∈ ({1, δ} : Finset 𝒪[F]ˣ), fixedColumnTerm ψ ϖ v e i lam (chiUnit h2u ϖ) ε

/-- Explicit formula for `fixedColumnFactorChi`. -/
theorem fixedColumnFactorChi_def [MeasurableSpace F] [BorelSpace F] [DecidableEq 𝒪[F]ˣ]
    {n : ℕ} (h2u : IsUnit (2 : 𝒪[F])) (ψ : AddChar F ℂ) (ϖ : Fˣ) (δ : 𝒪[F]ˣ)
    (v : Fin n → 𝒪[F]ˣ) (e : Fin n → ℤ) (i : Fin n) (lam : ℤ) :
    fixedColumnFactorChi h2u ψ ϖ δ v e i lam =
      ∑ ε ∈ ({1, δ} : Finset 𝒪[F]ˣ), fixedColumnTerm ψ ϖ v e i lam (chiUnit h2u ϖ) ε := by
  rfl

/-- Fixed-point column Gauss-sum factor $q^{\mathbf{1}}_{i,\lambda}(B)$ for the trivial character
$\omega = \mathbf{1}$ (`On_the_calculation_of_the_ramified_Siegel_series_250901.tex:1304-1309`). -/
noncomputable def fixedColumnFactorTriv [MeasurableSpace F] [BorelSpace F] [DecidableEq 𝒪[F]ˣ]
    {n : ℕ} (ψ : AddChar F ℂ) (ϖ : Fˣ) (δ : 𝒪[F]ˣ)
    (v : Fin n → 𝒪[F]ˣ) (e : Fin n → ℤ) (i : Fin n) (lam : ℤ) : ℂ :=
  ∑ ε ∈ ({1, δ} : Finset 𝒪[F]ˣ), fixedColumnTerm ψ ϖ v e i lam (fun _ ↦ 1) ε

/-- Explicit formula for `fixedColumnFactorTriv`. -/
theorem fixedColumnFactorTriv_def [MeasurableSpace F] [BorelSpace F] [DecidableEq 𝒪[F]ˣ]
    {n : ℕ} (ψ : AddChar F ℂ) (ϖ : Fˣ) (δ : 𝒪[F]ˣ)
    (v : Fin n → 𝒪[F]ˣ) (e : Fin n → ℤ) (i : Fin n) (lam : ℤ) :
    fixedColumnFactorTriv ψ ϖ δ v e i lam =
      ∑ ε ∈ ({1, δ} : Finset 𝒪[F]ˣ), fixedColumnTerm ψ ϖ v e i lam (fun _ ↦ 1) ε := by
  rfl

/-- General Section 4 fixed-point column Gauss-sum factor $q'_{i,\lambda}(\sigma; B)$ using
$\chi(\varepsilon)$ if $\lambda < 0$ and $1$ if $\lambda \ge 0$
(`On_the_calculation_of_the_ramified_Siegel_series_250901.tex:976-981, 1007-1010`). -/
noncomputable def fixedColumnFactorGen [MeasurableSpace F] [BorelSpace F] [DecidableEq 𝒪[F]ˣ]
    {n : ℕ} (h2u : IsUnit (2 : 𝒪[F])) (ψ : AddChar F ℂ) (ϖ : Fˣ) (δ : 𝒪[F]ˣ)
    (v : Fin n → 𝒪[F]ˣ) (e : Fin n → ℤ) (i : Fin n) (lam : ℤ) : ℂ :=
  ∑ ε ∈ ({1, δ} : Finset 𝒪[F]ˣ),
    fixedColumnTerm ψ ϖ v e i lam (fun ε ↦ if lam < 0 then chiUnit h2u ϖ ε else 1) ε

/-- Explicit formula for `fixedColumnFactorGen`. -/
theorem fixedColumnFactorGen_def [MeasurableSpace F] [BorelSpace F] [DecidableEq 𝒪[F]ˣ]
    {n : ℕ} (h2u : IsUnit (2 : 𝒪[F])) (ψ : AddChar F ℂ) (ϖ : Fˣ) (δ : 𝒪[F]ˣ)
    (v : Fin n → 𝒪[F]ˣ) (e : Fin n → ℤ) (i : Fin n) (lam : ℤ) :
    fixedColumnFactorGen h2u ψ ϖ δ v e i lam =
      ∑ ε ∈ ({1, δ} : Finset 𝒪[F]ˣ),
        fixedColumnTerm ψ ϖ v e i lam (fun ε ↦ if lam < 0 then chiUnit h2u ϖ ε else 1) ε := by
  rfl

private lemma prod_cpow_eq_cpow_sum {ι : Type*} (S : Finset ι) {z : ℂ} (hz : z ≠ 0)
    (f : ι → ℂ) : (∏ k ∈ S, z ^ f k) = z ^ (∑ k ∈ S, f k) := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => rw [Finset.prod_cons, Finset.sum_cons, ih, ← Complex.cpow_add _ _ hz]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private lemma neg_eps_mul_unit_coe (ε u : 𝒪[F]ˣ) :
    -((ε : 𝒪[F]) : F) * ((u : 𝒪[F]) : F) = (((-(ε * u) : 𝒪[F]ˣ) : 𝒪[F]) : F) := by
  rw [Units.val_neg, Units.val_mul, Subring.coe_neg, Subring.coe_mul, neg_mul]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private lemma units_map_neg_eps_mul (ε u : 𝒪[F]ˣ) (ϖ : Fˣ) (m : ℤ) :
    Units.map (Subring.subtype 𝒪[F]).toMonoidHom (-(ε * u)) * ϖ ^ m =
      Units.map (Subring.subtype 𝒪[F]).toMonoidHom ε *
        (Units.map (Subring.subtype 𝒪[F]).toMonoidHom (-u) * ϖ ^ m) := by
  ext; simp [Units.val_mul]; ring

private lemma odd_add_iff_not_two_dvd_sub (a b : ℤ) :
    Odd (a + b) ↔ ¬ (2 : ℤ) ∣ (a - b) := by
  rw [← even_iff_two_dvd, Int.not_even_iff_odd]
  exact ⟨fun ⟨m, hm⟩ ↦ ⟨m - b, by omega⟩, fun ⟨m, hm⟩ ↦ ⟨m + b, by omega⟩⟩

private lemma odd_add_two_iff_not_two_dvd_sub (a b : ℤ) :
    Odd (a + b + 2) ↔ ¬ (2 : ℤ) ∣ (a - b) := by
  rw [← odd_add_iff_not_two_dvd_sub]
  exact ⟨fun ⟨m, hm⟩ ↦ ⟨m - 1, by omega⟩, fun ⟨m, hm⟩ ↦ ⟨m + 1, by omega⟩⟩

private def offDiagSet {n : ℕ} (e : Fin n → ℤ) (i : Fin n) (lam : ℤ) : Finset (Fin n) :=
  (Finset.univ.filter fun k : Fin n ↦ k < i ∧ e k + lam < 0) ∪
    (Finset.univ.filter fun k : Fin n ↦ i < k ∧ e k + lam + 2 < 0)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private noncomputable def offDiagTerm {n : ℕ} (ϖ : Fˣ) (v : Fin n → 𝒪[F]ˣ) (e : Fin n → ℤ)
    (i : Fin n) (lam : ℤ) (k : Fin n) : Fˣ :=
  Units.map (Subring.subtype 𝒪[F]).toMonoidHom (-(v k)) *
    ϖ ^ (if k < i then e k + lam else e k + lam + 2)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private noncomputable def diagInsertTerm {n : ℕ} (ϖ : Fˣ) (v : Fin n → 𝒪[F]ˣ) (e : Fin n → ℤ)
    (i : Fin n) (lam : ℤ) (k : Fin n) : Fˣ :=
  if k = i then Units.map (Subring.subtype 𝒪[F]).toMonoidHom (-(v i)) * ϖ⁻¹
  else offDiagTerm ϖ v e i lam k

private lemma singleSide_gauss_prod [MeasurableSpace F] [BorelSpace F] {n : ℕ}
    (h2u : IsUnit (2 : 𝒪[F])) {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    (hc : addCharConductor hψ = 0) {ϖ : Fˣ} (hϖ : normalizedValuation F ϖ = .ofAdd 1)
    (v : Fin n → 𝒪[F]ˣ) (ε : 𝒪[F]ˣ) (T : Finset (Fin n)) (m : Fin n → ℤ) :
    (∏ k ∈ T, localQuadGaussIntegral ψ
        (-((ε : 𝒪[F]) : F) * ((v k : 𝒪[F]) : F) * (ϖ : F) ^ m k)) =
      (Nat.card 𝓀[F] : ℂ) ^ ((∑ k ∈ T, min (m k) 0 : ℤ) / (2 : ℂ)) *
        ∏ k ∈ T.filter (fun k ↦ m k < 0),
          weilConstant hψ (two_ne_zero_of_isUnit_two h2u)
            (Units.map (Subring.subtype 𝒪[F]).toMonoidHom ε *
              (Units.map (Subring.subtype 𝒪[F]).toMonoidHom (-(v k)) * ϖ ^ m k)) := by
  have hq_ne : (Nat.card 𝓀[F] : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hterm (k : Fin n) (_ : k ∈ T) :
      localQuadGaussIntegral ψ (-((ε : 𝒪[F]) : F) * ((v k : 𝒪[F]) : F) * (ϖ : F) ^ m k) =
        (Nat.card 𝓀[F] : ℂ) ^ ((min (m k) 0 : ℤ) / (2 : ℂ)) *
          if m k < 0 then
            weilConstant hψ (two_ne_zero_of_isUnit_two h2u)
              (Units.map (Subring.subtype 𝒪[F]).toMonoidHom ε *
                (Units.map (Subring.subtype 𝒪[F]).toMonoidHom (-(v k)) * ϖ ^ m k))
          else 1 := by
    rw [neg_eps_mul_unit_coe, localQuadGaussIntegral_unit_mul_zpow h2u hψ hc hϖ,
      units_map_neg_eps_mul]
    by_cases hneg : m k < 0
    · rw [ite_eq_right (not_le.mpr hneg), ite_eq_left hneg, min_eq_left hneg.le]; ring
    · have hnn : 0 ≤ m k := not_lt.mp hneg
      rw [ite_eq_left hnn, ite_eq_right hneg, min_eq_right hnn]; simp
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, prod_cpow_eq_cpow_sum _ hq_ne]
  congr 1
  · congr 1; simp [div_eq_mul_inv, ← Finset.sum_mul]
  · rw [← Finset.prod_filter (p := fun k ↦ m k < 0)]

private lemma offDiag_gauss_prod [MeasurableSpace F] [BorelSpace F] {n : ℕ}
    (h2u : IsUnit (2 : 𝒪[F])) {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    (hc : addCharConductor hψ = 0) {ϖ : Fˣ} (hϖ : normalizedValuation F ϖ = .ofAdd 1)
    (v : Fin n → 𝒪[F]ˣ) (e : Fin n → ℤ) (i : Fin n) (lam : ℤ) (ε : 𝒪[F]ˣ) :
    (∏ k ∈ Finset.univ.filter (· < i),
        localQuadGaussIntegral ψ
          (-((ε : 𝒪[F]) : F) * ((v k : 𝒪[F]) : F) * (ϖ : F) ^ (e k + lam))) *
      (∏ k ∈ Finset.univ.filter (i < ·),
        localQuadGaussIntegral ψ
          (-((ε : 𝒪[F]) : F) * ((v k : 𝒪[F]) : F) * (ϖ : F) ^ (e k + lam + 2))) =
      (Nat.card 𝓀[F] : ℂ) ^ ((fixedOffDiagExpTwo e i lam : ℂ) / 2) *
        ∏ k ∈ offDiagSet e i lam,
          weilConstant hψ (two_ne_zero_of_isUnit_two h2u)
            (Units.map (Subring.subtype 𝒪[F]).toMonoidHom ε * offDiagTerm ϖ v e i lam k) := by
  have hq_ne : (Nat.card 𝓀[F] : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [singleSide_gauss_prod h2u hψ hc hϖ v ε (Finset.univ.filter (· < i)) (fun k ↦ e k + lam),
    singleSide_gauss_prod h2u hψ hc hϖ v ε (Finset.univ.filter (i < ·)) (fun k ↦ e k + lam + 2)]
  set S₁ := Finset.univ.filter fun k : Fin n ↦ k < i ∧ e k + lam < 0
  set S₂ := Finset.univ.filter fun k : Fin n ↦ i < k ∧ e k + lam + 2 < 0
  have hp1 : (∏ k ∈ (Finset.univ.filter (· < i)).filter (fun k ↦ e k + lam < 0),
      weilConstant hψ (two_ne_zero_of_isUnit_two h2u)
        (Units.map (Subring.subtype 𝒪[F]).toMonoidHom ε *
          (Units.map (Subring.subtype 𝒪[F]).toMonoidHom (-(v k)) * ϖ ^ (e k + lam)))) =
      ∏ k ∈ S₁, weilConstant hψ (two_ne_zero_of_isUnit_two h2u)
        (Units.map (Subring.subtype 𝒪[F]).toMonoidHom ε * offDiagTerm ϖ v e i lam k) :=
    Finset.prod_congr (by ext k; simp [S₁]) fun k hk ↦ by
      simp only [offDiagTerm, ite_eq_left (Finset.mem_filter.mp hk).2.1]
  have hp2 : (∏ k ∈ (Finset.univ.filter (i < ·)).filter (fun k ↦ e k + lam + 2 < 0),
      weilConstant hψ (two_ne_zero_of_isUnit_two h2u)
        (Units.map (Subring.subtype 𝒪[F]).toMonoidHom ε *
          (Units.map (Subring.subtype 𝒪[F]).toMonoidHom (-(v k)) * ϖ ^ (e k + lam + 2)))) =
      ∏ k ∈ S₂, weilConstant hψ (two_ne_zero_of_isUnit_two h2u)
        (Units.map (Subring.subtype 𝒪[F]).toMonoidHom ε * offDiagTerm ϖ v e i lam k) :=
    Finset.prod_congr (by ext k; simp [S₂]) fun k hk ↦ by
      simp only [offDiagTerm, ite_eq_right (lt_asymm (Finset.mem_filter.mp hk).2.1)]
  have hdisj : Disjoint S₁ S₂ :=
    Finset.disjoint_filter.mpr fun k _ h1 h2 ↦ lt_asymm h1.1 h2.1
  rw [hp1, hp2, offDiagSet, Finset.prod_union hdisj, mul_mul_mul_comm,
    ← Complex.cpow_add _ _ hq_ne, fixedOffDiagExpTwo_def]
  push_cast; rw [add_div]

private lemma filter_odd_offDiag_eq_oddNegIndexSet {n : ℕ} {ϖ : Fˣ}
    (hϖ : normalizedValuation F ϖ = .ofAdd 1) (v : Fin n → 𝒪[F]ˣ) (e : Fin n → ℤ)
    (i : Fin n) (lam : ℤ) :
    ((offDiagSet e i lam).filter
        fun k ↦ Odd (normalizedValuation F (offDiagTerm ϖ v e i lam k)).toAdd) =
      oddNegIndexSet e i lam := by
  ext k
  simp only [offDiagSet, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and,
    mem_oddNegIndexSet_iff, offDiagTerm, toAdd_normalizedValuation_unit_mul_zpow hϖ]
  by_cases hki : k < i
  · have hni : ¬ i < k := lt_asymm hki
    simp only [hki, ↓reduceIte, hni, false_and, or_false, true_and, odd_add_iff_not_two_dvd_sub]
  · simp only [hki, ↓reduceIte, false_and, false_or, odd_add_two_iff_not_two_dvd_sub, and_assoc]

private lemma filter_odd_insert_diag {n : ℕ} {ϖ : Fˣ}
    (hϖ : normalizedValuation F ϖ = .ofAdd 1) (v : Fin n → 𝒪[F]ˣ) (e : Fin n → ℤ)
    (i : Fin n) (lam : ℤ) :
    ((insert i (offDiagSet e i lam)).filter
        fun k ↦ Odd (normalizedValuation F (diagInsertTerm ϖ v e i lam k)).toAdd) =
      insert i (oddNegIndexSet e i lam) := by
  ext k
  by_cases hki : k = i
  · subst hki
    have hv_ai : (normalizedValuation F (diagInsertTerm ϖ v e k lam k)).toAdd = -1 := by
      simpa [diagInsertTerm, zpow_neg_one] using
        toAdd_normalizedValuation_unit_mul_zpow hϖ (-(v k)) (-1)
    have hodd_m1 : Odd (-1 : ℤ) := ⟨-1, by omega⟩
    simp [hv_ai, hodd_m1]
  · rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_insert, or_iff_right hki,
      or_iff_right hki, diagInsertTerm, ite_eq_right hki,
      ← filter_odd_offDiag_eq_oddNegIndexSet hϖ v e i lam, Finset.mem_filter]

private lemma weilConstant_unit_mul_odd_eq_chi {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    (hc : addCharConductor hψ = 0) (h2u : IsUnit (2 : 𝒪[F])) {ϖ : Fˣ}
    (hϖ : normalizedValuation F ϖ = .ofAdd 1) (u : 𝒪[F]ˣ) {m : ℤ} (hm : Odd m) :
    weilConstant hψ (two_ne_zero_of_isUnit_two h2u)
        (Units.map (Subring.subtype 𝒪[F]).toMonoidHom (-u) * ϖ ^ m) =
      chiNegOne h2u ϖ * chiUnit h2u ϖ u *
        weilConstant hψ (two_ne_zero_of_isUnit_two h2u) ϖ := by
  have hu0 : (normalizedValuation F
      (Units.map (Subring.subtype 𝒪[F]).toMonoidHom (-u))).toAdd = 0 := by
    rw [units_map_subtype_eq, normalizedValuation_integerUnits, toAdd_one]
  rw [weilConstant_unit_mul_odd_pow hψ hc h2u hu0 hϖ hm, ← chiUnit_neg h2u ϖ u,
    chiUnit_def, ramifiedQuadChar_apply]; rfl

private lemma prod_offDiag_weilConstant_eq {n : ℕ} (h2u : IsUnit (2 : 𝒪[F]))
    {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ) (hc : addCharConductor hψ = 0)
    {ϖ : Fˣ} (hϖ : normalizedValuation F ϖ = .ofAdd 1)
    (v : Fin n → 𝒪[F]ˣ) (e : Fin n → ℤ) (i : Fin n) (lam : ℤ) :
    (∏ k ∈ offDiagSet e i lam,
      weilConstant hψ (two_ne_zero_of_isUnit_two h2u) (offDiagTerm ϖ v e i lam k)) =
      (∏ k ∈ oddNegIndexSet e i lam, chiUnit h2u ϖ (v k)) *
        chiNegOne h2u ϖ ^ (oddNegIndexSet e i lam).card *
        weilConstant hψ (two_ne_zero_of_isUnit_two h2u) ϖ ^ (oddNegIndexSet e i lam).card := by
  rw [← Finset.prod_filter_mul_prod_filter_not (offDiagSet e i lam)
    (fun k ↦ Odd (normalizedValuation F (offDiagTerm ϖ v e i lam k)).toAdd)]
  have heven : (∏ k ∈ (offDiagSet e i lam).filter
      (fun k ↦ ¬ Odd (normalizedValuation F (offDiagTerm ϖ v e i lam k)).toAdd),
      weilConstant hψ (two_ne_zero_of_isUnit_two h2u) (offDiagTerm ϖ v e i lam k)) = 1 :=
    Finset.prod_eq_one fun k hk ↦ weilConstant_of_even_valuation hψ hc h2u
      (Int.not_odd_iff_even.mp (Finset.mem_filter.mp hk).2)
  rw [heven, mul_one, filter_odd_offDiag_eq_oddNegIndexSet hϖ v e i lam]
  have hodd_term (k : Fin n) (hk : k ∈ oddNegIndexSet e i lam) :
      weilConstant hψ (two_ne_zero_of_isUnit_two h2u) (offDiagTerm ϖ v e i lam k) =
        chiUnit h2u ϖ (v k) * chiNegOne h2u ϖ *
          weilConstant hψ (two_ne_zero_of_isUnit_two h2u) ϖ := by
    have hodd : Odd (if k < i then e k + lam else e k + lam + 2) := by
      rcases mem_oddNegIndexSet_iff.mp hk with ⟨hki, _, hndvd⟩ | ⟨hik, _, hndvd⟩
      · rw [ite_eq_left hki]; exact (odd_add_iff_not_two_dvd_sub _ _).mpr hndvd
      · rw [ite_eq_right (lt_asymm hik)]; exact (odd_add_two_iff_not_two_dvd_sub _ _).mpr hndvd
    rw [offDiagTerm, weilConstant_unit_mul_odd_eq_chi hψ hc h2u hϖ (v k) hodd]; ring
  rw [Finset.prod_congr rfl hodd_term, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.prod_const]

private lemma chiNegOne_mul_weil_pow_even {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    (hc : addCharConductor hψ = 0) (h2u : IsUnit (2 : 𝒪[F])) {ϖ : Fˣ}
    (hϖ : normalizedValuation F ϖ = .ofAdd 1) {b : ℕ} (hb : Even b) :
    chiNegOne h2u ϖ ^ b * weilConstant hψ (two_ne_zero_of_isUnit_two h2u) ϖ ^ b =
      chiNegOne h2u ϖ ^ (b / 2) := by
  have hαsq : weilConstant hψ (two_ne_zero_of_isUnit_two h2u) ϖ ^ 2 = chiNegOne h2u ϖ := by
    rw [weilConstant_sq_uniformizer hψ hc h2u hϖ, chiNegOne_def, ramifiedQuadChar_apply]; rfl
  rcases hb with ⟨m, rfl⟩
  rw [show m + m = 2 * m by omega, Nat.mul_div_cancel_left m (by omega),
    pow_mul, chiNegOne_sq, one_pow, one_mul, pow_mul, hαsq]

private lemma chiNegOne_mul_weil_pow_odd {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    (hc : addCharConductor hψ = 0) (h2u : IsUnit (2 : 𝒪[F])) {ϖ : Fˣ}
    (hϖ : normalizedValuation F ϖ = .ofAdd 1) {b : ℕ} (hb : Odd b) :
    chiNegOne h2u ϖ ^ b * weilConstant hψ (two_ne_zero_of_isUnit_two h2u) ϖ ^ b =
      weilConstant hψ (two_ne_zero_of_isUnit_two h2u) ϖ * chiNegOne h2u ϖ ^ (b / 2 + 1) := by
  have hαsq : weilConstant hψ (two_ne_zero_of_isUnit_two h2u) ϖ ^ 2 = chiNegOne h2u ϖ := by
    rw [weilConstant_sq_uniformizer hψ hc h2u hϖ, chiNegOne_def, ramifiedQuadChar_apply]; rfl
  rcases hb with ⟨m, rfl⟩
  rw [show (2 * m + 1) / 2 = m by omega, pow_succ, pow_mul, chiNegOne_sq, one_pow, one_mul,
    pow_succ, pow_mul, hαsq]; ring

private lemma fixedColumn_weighted_sum [MeasurableSpace F] [BorelSpace F] [DecidableEq 𝒪[F]ˣ]
    {n : ℕ} (h2u : IsUnit (2 : 𝒪[F])) {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    (hc : addCharConductor hψ = 0) {ϖ : Fˣ} (hϖ : normalizedValuation F ϖ = .ofAdd 1)
    (δ : 𝒪[F]ˣ) (w : 𝒪[F]ˣ → ℂ) (v : Fin n → 𝒪[F]ˣ) (e : Fin n → ℤ)
    (i : Fin n) (lam : ℤ) :
    (∑ ε ∈ ({1, δ} : Finset 𝒪[F]ˣ), fixedColumnTerm ψ ϖ v e i lam w ε) =
      (Nat.card 𝓀[F] : ℂ) ^ ((fixedOffDiagExpTwo e i lam : ℂ) / 2) *
        if 0 ≤ e i + lam then
          (1 - (Nat.card 𝓀[F] : ℂ)⁻¹) *
            ∑ ε ∈ ({1, δ} : Finset 𝒪[F]ˣ), w ε *
              ∏ k ∈ offDiagSet e i lam, weilConstant hψ (two_ne_zero_of_isUnit_two h2u)
                (Units.map (Subring.subtype 𝒪[F]).toMonoidHom ε * offDiagTerm ϖ v e i lam k)
        else if e i + lam = -1 then
          (Nat.card 𝓀[F] : ℂ) ^ (-(1 : ℂ) / 2) *
              (∑ ε ∈ ({1, δ} : Finset 𝒪[F]ˣ), w ε *
                ∏ k ∈ insert i (offDiagSet e i lam),
                  weilConstant hψ (two_ne_zero_of_isUnit_two h2u)
                    (Units.map (Subring.subtype 𝒪[F]).toMonoidHom ε *
                      diagInsertTerm ϖ v e i lam k)) -
            (Nat.card 𝓀[F] : ℂ)⁻¹ *
              (∑ ε ∈ ({1, δ} : Finset 𝒪[F]ˣ), w ε *
                ∏ k ∈ offDiagSet e i lam, weilConstant hψ (two_ne_zero_of_isUnit_two h2u)
                  (Units.map (Subring.subtype 𝒪[F]).toMonoidHom ε * offDiagTerm ϖ v e i lam k))
        else 0 := by
  classical
  have hrew (ε : 𝒪[F]ˣ) :
      fixedColumnTerm ψ ϖ v e i lam w ε =
      (Nat.card 𝓀[F] : ℂ) ^ ((fixedOffDiagExpTwo e i lam : ℂ) / 2) *
        (unitQuadGaussIntegral ψ
          (-((ε : 𝒪[F]) : F) * ((v i : 𝒪[F]) : F) * (ϖ : F) ^ (e i + lam)) *
          (w ε * ∏ k ∈ offDiagSet e i lam, weilConstant hψ (two_ne_zero_of_isUnit_two h2u)
            (Units.map (Subring.subtype 𝒪[F]).toMonoidHom ε * offDiagTerm ϖ v e i lam k))) := by
    dsimp only [fixedColumnTerm]
    rw [mul_assoc (w ε * _), offDiag_gauss_prod h2u hψ hc hϖ v e i lam ε]; ring
  simp_rw [hrew, ← Finset.mul_sum]; congr 1
  split_ifs with hnn hm1
  · have hunit (ε : 𝒪[F]ˣ) :
        unitQuadGaussIntegral ψ
          (-((ε : 𝒪[F]) : F) * ((v i : 𝒪[F]) : F) * (ϖ : F) ^ (e i + lam)) =
          1 - (Nat.card 𝓀[F] : ℂ)⁻¹ := by
      rw [neg_eps_mul_unit_coe, unitQuadGaussIntegral_unit_mul_zpow h2u hψ hc hϖ, ite_eq_left hnn]
    simp_rw [hunit, ← Finset.mul_sum]
  · rw [hm1]
    have hi_not_S : i ∉ offDiagSet e i lam := by simp [offDiagSet]
    have hf_S (ε : 𝒪[F]ˣ) :
        (∏ k ∈ offDiagSet e i lam, weilConstant hψ (two_ne_zero_of_isUnit_two h2u)
            (Units.map (Subring.subtype 𝒪[F]).toMonoidHom ε * offDiagTerm ϖ v e i lam k)) =
          ∏ k ∈ offDiagSet e i lam, weilConstant hψ (two_ne_zero_of_isUnit_two h2u)
            (Units.map (Subring.subtype 𝒪[F]).toMonoidHom ε * diagInsertTerm ϖ v e i lam k) :=
      Finset.prod_congr rfl fun k hk ↦ by
        have hki : k ≠ i := fun h ↦ hi_not_S (h ▸ hk)
        simp [diagInsertTerm, hki]
    have hsplit (ε : 𝒪[F]ˣ) :
        unitQuadGaussIntegral ψ (-((ε : 𝒪[F]) : F) * ((v i : 𝒪[F]) : F) * (ϖ : F) ^ (-1 : ℤ)) *
          (w ε * ∏ k ∈ offDiagSet e i lam, weilConstant hψ (two_ne_zero_of_isUnit_two h2u)
            (Units.map (Subring.subtype 𝒪[F]).toMonoidHom ε * offDiagTerm ϖ v e i lam k)) =
        (Nat.card 𝓀[F] : ℂ) ^ (-(1 : ℂ) / 2) *
            (w ε * ∏ k ∈ insert i (offDiagSet e i lam),
              weilConstant hψ (two_ne_zero_of_isUnit_two h2u)
                (Units.map (Subring.subtype 𝒪[F]).toMonoidHom ε *
                  diagInsertTerm ϖ v e i lam k)) -
          (Nat.card 𝓀[F] : ℂ)⁻¹ *
            (w ε * ∏ k ∈ offDiagSet e i lam, weilConstant hψ (two_ne_zero_of_isUnit_two h2u)
              (Units.map (Subring.subtype 𝒪[F]).toMonoidHom ε * offDiagTerm ϖ v e i lam k)) := by
      have hunit :
          unitQuadGaussIntegral ψ (-((ε : 𝒪[F]) : F) * ((v i : 𝒪[F]) : F) * (ϖ : F) ^ (-1 : ℤ)) =
            weilConstant hψ (two_ne_zero_of_isUnit_two h2u)
                (Units.map (Subring.subtype 𝒪[F]).toMonoidHom ε * diagInsertTerm ϖ v e i lam i) *
              (Nat.card 𝓀[F] : ℂ) ^ (-(1 : ℂ) / 2) - (Nat.card 𝓀[F] : ℂ)⁻¹ := by
        rw [neg_eps_mul_unit_coe, unitQuadGaussIntegral_unit_mul_zpow h2u hψ hc hϖ,
          ite_eq_right (by omega), ite_eq_left rfl]
        have heq : Units.map (Subring.subtype 𝒪[F]).toMonoidHom (-(ε * v i)) * ϖ⁻¹ =
            Units.map (Subring.subtype 𝒪[F]).toMonoidHom ε * diagInsertTerm ϖ v e i lam i := by
          simpa [diagInsertTerm, zpow_neg_one] using units_map_neg_eps_mul ε (v i) ϖ (-1)
        rw [heq]
      rw [hunit, Finset.prod_insert hi_not_S, ← hf_S ε]; ring
    simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum]
  · refine Finset.sum_eq_zero fun ε _ ↦ ?_
    have hzero : unitQuadGaussIntegral ψ
        (-((ε : 𝒪[F]) : F) * ((v i : 𝒪[F]) : F) * (ϖ : F) ^ (e i + lam)) = 0 := by
      rw [neg_eps_mul_unit_coe, unitQuadGaussIntegral_unit_mul_zpow h2u hψ hc hϖ,
        ite_eq_right hnn, ite_eq_right hm1]
    rw [hzero, zero_mul]

/-- **Lemma 4.1 (`On_the_calculation_of_the_ramified_Siegel_series_250901.tex:1060-1067`):**
closed-form evaluation of the fixed-point column factor
$q_{i,\lambda}(\sigma; B) = 2\,\alpha_\psi(\pi)\,q^{r'_i + \frac{1}{2}\min(e_i + \lambda, 0)}
\xi_{i,\lambda}(B)_\chi$ for all $\lambda \in \mathbb{Z}$. -/
theorem fixedColumnFactorChi_eq [MeasurableSpace F] [BorelSpace F] [DecidableEq 𝒪[F]ˣ] {n : ℕ}
    (h2u : IsUnit (2 : 𝒪[F])) {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    (hc : addCharConductor hψ = 0) {ϖ : Fˣ} (hϖ : normalizedValuation F ϖ = .ofAdd 1)
    {δ : 𝒪[F]ˣ} (hδ : ¬ IsSquare δ) (v : Fin n → 𝒪[F]ˣ) (e : Fin n → ℤ)
    (i : Fin n) (lam : ℤ) :
    fixedColumnFactorChi h2u ψ ϖ δ v e i lam =
      2 * weilConstant hψ (two_ne_zero_of_isUnit_two h2u) ϖ *
        (Nat.card 𝓀[F] : ℂ) ^
          (((fixedOffDiagExpTwo e i lam + min (e i + lam) 0 : ℤ) : ℂ) / 2) *
        xiFactorChi (Nat.card 𝓀[F]) (chiUnit h2u ϖ) (chiNegOne h2u ϖ) v e i lam := by
  classical
  have hq_ne : (Nat.card 𝓀[F] : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [fixedColumnFactorChi_def,
    fixedColumn_weighted_sum h2u hψ hc hϖ δ (chiUnit h2u ϖ) v e i lam, xiFactorChi_def]
  dsimp only
  set B := oddNegIndexSet e i lam
  by_cases hnn : 0 ≤ e i + lam
  · rw [ite_eq_left hnn, ite_eq_left hnn,
      sum_nonsquare_pair_chi_prod_weilConstant_finset h2u hψ hc hϖ hδ,
      filter_odd_offDiag_eq_oddNegIndexSet hϖ v e i lam, min_eq_right hnn, add_zero]
    by_cases hev : Even B.card
    · rw [ite_eq_left hev, ite_eq_right (Nat.not_odd_iff_even.mpr hev)]; ring
    · have hodd := Nat.not_even_iff_odd.mp hev
      rw [ite_eq_right hev, ite_eq_left hodd, prod_offDiag_weilConstant_eq h2u hψ hc hϖ v e i lam,
        mul_assoc (∏ k ∈ B, chiUnit h2u ϖ (v k)),
        chiNegOne_mul_weil_pow_odd hψ hc h2u hϖ hodd]; ring
  · rw [ite_eq_right hnn, ite_eq_right hnn]
    by_cases hm1 : e i + lam = -1
    · rw [ite_eq_left hm1, ite_eq_left hm1, hm1, show min (-1 : ℤ) 0 = -1 by omega,
        sum_nonsquare_pair_chi_prod_weilConstant_finset h2u hψ hc hϖ hδ
          (insert i (offDiagSet e i lam)) (diagInsertTerm ϖ v e i lam),
        sum_nonsquare_pair_chi_prod_weilConstant_finset h2u hψ hc hϖ hδ (offDiagSet e i lam),
        filter_odd_offDiag_eq_oddNegIndexSet hϖ v e i lam, filter_odd_insert_diag hϖ v e i lam]
      have hi_not_S : i ∉ offDiagSet e i lam := by simp [offDiagSet]
      have hi_not_B : i ∉ B := by simp [B, mem_oddNegIndexSet_iff]
      have hf_prod :
          (∏ k ∈ offDiagSet e i lam,
            weilConstant hψ (two_ne_zero_of_isUnit_two h2u) (diagInsertTerm ϖ v e i lam k)) =
          ∏ k ∈ offDiagSet e i lam,
            weilConstant hψ (two_ne_zero_of_isUnit_two h2u) (offDiagTerm ϖ v e i lam k) :=
        Finset.prod_congr rfl fun k hk ↦ by
          have hki : k ≠ i := fun h ↦ hi_not_S (h ▸ hk); simp [diagInsertTerm, hki]
      have hai_wc :
          weilConstant hψ (two_ne_zero_of_isUnit_two h2u) (diagInsertTerm ϖ v e i lam i) =
            chiNegOne h2u ϖ * chiUnit h2u ϖ (v i) *
              weilConstant hψ (two_ne_zero_of_isUnit_two h2u) ϖ := by
        simpa [diagInsertTerm, zpow_neg_one] using
          weilConstant_unit_mul_odd_eq_chi hψ hc h2u hϖ (v i) (m := -1) ⟨-1, by omega⟩
      rw [Finset.card_insert_of_notMem hi_not_B, Finset.prod_insert hi_not_S, hf_prod, hai_wc]
      by_cases hev : Even B.card
      · rw [ite_eq_left hev, ite_eq_left hev.add_one,
          ite_eq_right (Nat.not_odd_iff_even.mpr hev), mul_zero, sub_zero,
          prod_offDiag_weilConstant_eq h2u hψ hc hϖ v e i lam,
          mul_assoc (∏ k ∈ B, chiUnit h2u ϖ (v k)),
          chiNegOne_mul_weil_pow_even hψ hc h2u hϖ hev]
        have hpow : (Nat.card 𝓀[F] : ℂ) ^ (((fixedOffDiagExpTwo e i lam + -1 : ℤ) : ℂ) / 2) =
            (Nat.card 𝓀[F] : ℂ) ^ ((fixedOffDiagExpTwo e i lam : ℂ) / 2) *
              (Nat.card 𝓀[F] : ℂ) ^ (-(1 : ℂ) / 2) := by
          rw [← Complex.cpow_add _ _ hq_ne]; congr 1; push_cast; ring
        rw [hpow, pow_succ]; ring
      · have hodd := Nat.not_even_iff_odd.mp hev
        rw [ite_eq_right hev, ite_eq_right (Nat.not_odd_iff_even.mpr (hodd.add_odd odd_one)),
          ite_eq_left hodd, mul_zero, zero_sub,
          prod_offDiag_weilConstant_eq h2u hψ hc hϖ v e i lam,
          mul_assoc (∏ k ∈ B, chiUnit h2u ϖ (v k)),
          chiNegOne_mul_weil_pow_odd hψ hc h2u hϖ hodd]
        have hpow : (Nat.card 𝓀[F] : ℂ) ^ ((fixedOffDiagExpTwo e i lam : ℂ) / 2) *
            (Nat.card 𝓀[F] : ℂ)⁻¹ =
            (Nat.card 𝓀[F] : ℂ) ^ (((fixedOffDiagExpTwo e i lam + -1 : ℤ) : ℂ) / 2) *
              (Nat.card 𝓀[F] : ℂ) ^ (-(1 : ℂ) / 2) := by
          rw [← Complex.cpow_neg_one, ← Complex.cpow_add _ _ hq_ne,
            ← Complex.cpow_add _ _ hq_ne]
          congr 1; push_cast; ring
        have hrhs : (Nat.card 𝓀[F] : ℂ) ^ ((fixedOffDiagExpTwo e i lam : ℂ) / 2) *
            -((Nat.card 𝓀[F] : ℂ)⁻¹ * (2 * ((∏ k ∈ B, chiUnit h2u ϖ (v k)) *
              (weilConstant hψ (two_ne_zero_of_isUnit_two h2u) ϖ *
                chiNegOne h2u ϖ ^ (B.card / 2 + 1))))) =
            -2 * weilConstant hψ (two_ne_zero_of_isUnit_two h2u) ϖ *
              ((Nat.card 𝓀[F] : ℂ) ^ ((fixedOffDiagExpTwo e i lam : ℂ) / 2) *
                (Nat.card 𝓀[F] : ℂ)⁻¹) *
              (∏ k ∈ B, chiUnit h2u ϖ (v k)) * chiNegOne h2u ϖ ^ (B.card / 2 + 1) := by ring
        rw [hrhs, hpow]; ring
    · rw [ite_eq_right hm1, ite_eq_right hm1]; ring

/-- Trivial-character counterpart of Lemma 4.1
(`On_the_calculation_of_the_ramified_Siegel_series_250901.tex:1303-1328`):
$q^{\mathbf{1}}_{i,\lambda}(B) = 2\,q^{r'_i + \frac{1}{2}\min(e_i + \lambda, 0)}
\xi_{i,\lambda}(B)_1$ for all $\lambda \in \mathbb{Z}$. -/
theorem fixedColumnFactorTriv_eq [MeasurableSpace F] [BorelSpace F] [DecidableEq 𝒪[F]ˣ] {n : ℕ}
    (h2u : IsUnit (2 : 𝒪[F])) {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    (hc : addCharConductor hψ = 0) {ϖ : Fˣ} (hϖ : normalizedValuation F ϖ = .ofAdd 1)
    {δ : 𝒪[F]ˣ} (hδ : ¬ IsSquare δ) (v : Fin n → 𝒪[F]ˣ) (e : Fin n → ℤ)
    (i : Fin n) (lam : ℤ) :
    fixedColumnFactorTriv ψ ϖ δ v e i lam =
      2 * (Nat.card 𝓀[F] : ℂ) ^
          (((fixedOffDiagExpTwo e i lam + min (e i + lam) 0 : ℤ) : ℂ) / 2) *
        xiFactorTriv (Nat.card 𝓀[F]) (chiUnit h2u ϖ) (chiNegOne h2u ϖ) v e i lam := by
  classical
  have hq_ne : (Nat.card 𝓀[F] : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hαsq : weilConstant hψ (two_ne_zero_of_isUnit_two h2u) ϖ ^ 2 = chiNegOne h2u ϖ := by
    rw [weilConstant_sq_uniformizer hψ hc h2u hϖ, chiNegOne_def, ramifiedQuadChar_apply]; rfl
  rw [fixedColumnFactorTriv_def,
    fixedColumn_weighted_sum h2u hψ hc hϖ δ (fun _ ↦ 1) v e i lam, xiFactorTriv_def]
  dsimp only; simp only [one_mul]; set B := oddNegIndexSet e i lam
  by_cases hnn : 0 ≤ e i + lam
  · rw [ite_eq_left hnn, ite_eq_left hnn,
      sum_nonsquare_pair_prod_weilConstant_finset h2u hψ hc hδ,
      filter_odd_offDiag_eq_oddNegIndexSet hϖ v e i lam, min_eq_right hnn, add_zero]
    by_cases hev : Even B.card
    · rw [ite_eq_left hev, prod_offDiag_weilConstant_eq h2u hψ hc hϖ v e i lam,
        mul_assoc (∏ k ∈ B, chiUnit h2u ϖ (v k)), chiNegOne_mul_weil_pow_even hψ hc h2u hϖ hev]
      simp only [ite_eq_left hev]; ring
    · rw [ite_eq_right hev]; simp only [ite_eq_right hev]; ring
  · rw [ite_eq_right hnn, ite_eq_right hnn]
    by_cases hm1 : e i + lam = -1
    · rw [ite_eq_left hm1, ite_eq_left hm1, hm1, show min (-1 : ℤ) 0 = -1 by omega,
        sum_nonsquare_pair_prod_weilConstant_finset h2u hψ hc hδ
          (insert i (offDiagSet e i lam)) (diagInsertTerm ϖ v e i lam),
        sum_nonsquare_pair_prod_weilConstant_finset h2u hψ hc hδ (offDiagSet e i lam),
        filter_odd_offDiag_eq_oddNegIndexSet hϖ v e i lam, filter_odd_insert_diag hϖ v e i lam]
      have hi_not_S : i ∉ offDiagSet e i lam := by simp [offDiagSet]
      have hi_not_B : i ∉ B := by simp [B, mem_oddNegIndexSet_iff]
      have hf_prod :
          (∏ k ∈ offDiagSet e i lam,
            weilConstant hψ (two_ne_zero_of_isUnit_two h2u) (diagInsertTerm ϖ v e i lam k)) =
          ∏ k ∈ offDiagSet e i lam,
            weilConstant hψ (two_ne_zero_of_isUnit_two h2u) (offDiagTerm ϖ v e i lam k) :=
        Finset.prod_congr rfl fun k hk ↦ by
          have hki : k ≠ i := fun h ↦ hi_not_S (h ▸ hk); simp [diagInsertTerm, hki]
      have hai_wc :
          weilConstant hψ (two_ne_zero_of_isUnit_two h2u) (diagInsertTerm ϖ v e i lam i) =
            chiNegOne h2u ϖ * chiUnit h2u ϖ (v i) *
              weilConstant hψ (two_ne_zero_of_isUnit_two h2u) ϖ := by
        simpa [diagInsertTerm, zpow_neg_one] using
          weilConstant_unit_mul_odd_eq_chi hψ hc h2u hϖ (v i) (m := -1) ⟨-1, by omega⟩
      rw [Finset.card_insert_of_notMem hi_not_B, Finset.prod_insert hi_not_S, hf_prod, hai_wc]
      by_cases hev : Even B.card
      · rw [ite_eq_left hev, ite_eq_right (Nat.not_even_iff_odd.mpr hev.add_one),
          mul_zero, zero_sub, prod_offDiag_weilConstant_eq h2u hψ hc hϖ v e i lam,
          mul_assoc (∏ k ∈ B, chiUnit h2u ϖ (v k)), chiNegOne_mul_weil_pow_even hψ hc h2u hϖ hev]
        simp only [ite_eq_left hev]
        have hpow : (Nat.card 𝓀[F] : ℂ) ^ ((fixedOffDiagExpTwo e i lam : ℂ) / 2) *
            (Nat.card 𝓀[F] : ℂ)⁻¹ =
            (Nat.card 𝓀[F] : ℂ) ^ (((fixedOffDiagExpTwo e i lam + -1 : ℤ) : ℂ) / 2) *
              (Nat.card 𝓀[F] : ℂ) ^ (-(1 : ℂ) / 2) := by
          rw [← Complex.cpow_neg_one, ← Complex.cpow_add _ _ hq_ne, ← Complex.cpow_add _ _ hq_ne]
          congr 1; push_cast; ring
        have hrhs : (Nat.card 𝓀[F] : ℂ) ^ ((fixedOffDiagExpTwo e i lam : ℂ) / 2) *
            -((Nat.card 𝓀[F] : ℂ)⁻¹ * (2 * ((∏ k ∈ B, chiUnit h2u ϖ (v k)) *
              chiNegOne h2u ϖ ^ (B.card / 2)))) =
            -2 * ((Nat.card 𝓀[F] : ℂ) ^ ((fixedOffDiagExpTwo e i lam : ℂ) / 2) *
              (Nat.card 𝓀[F] : ℂ)⁻¹) * (∏ k ∈ B, chiUnit h2u ϖ (v k)) *
              chiNegOne h2u ϖ ^ (B.card / 2) := by ring
        rw [hrhs, hpow]; ring
      · have hodd := Nat.not_even_iff_odd.mp hev
        rw [ite_eq_right hev, ite_eq_left (hodd.add_odd odd_one), mul_zero, sub_zero,
          prod_offDiag_weilConstant_eq h2u hψ hc hϖ v e i lam,
          mul_assoc (∏ k ∈ B, chiUnit h2u ϖ (v k)), chiNegOne_mul_weil_pow_odd hψ hc h2u hϖ hodd]
        simp only [ite_eq_right hev]
        have hpow : (Nat.card 𝓀[F] : ℂ) ^ ((fixedOffDiagExpTwo e i lam : ℂ) / 2) *
            (Nat.card 𝓀[F] : ℂ) ^ (-(1 : ℂ) / 2) =
            (Nat.card 𝓀[F] : ℂ) ^ (((fixedOffDiagExpTwo e i lam + -1 : ℤ) : ℂ) / 2) := by
          rw [← Complex.cpow_add _ _ hq_ne]; congr 1; push_cast; ring
        have hcancel : chiNegOne h2u ϖ *
            weilConstant hψ (two_ne_zero_of_isUnit_two h2u) ϖ ^ 2 = 1 := by
          rw [hαsq, ← sq, chiNegOne_sq]
        have hrew : (Nat.card 𝓀[F] : ℂ) ^ ((fixedOffDiagExpTwo e i lam : ℂ) / 2) *
            ((Nat.card 𝓀[F] : ℂ) ^ (-(1 : ℂ) / 2) * (2 * (chiNegOne h2u ϖ * chiUnit h2u ϖ (v i) *
              weilConstant hψ (two_ne_zero_of_isUnit_two h2u) ϖ *
              ((∏ k ∈ B, chiUnit h2u ϖ (v k)) *
                (weilConstant hψ (two_ne_zero_of_isUnit_two h2u) ϖ *
                  chiNegOne h2u ϖ ^ (B.card / 2 + 1)))))) =
            2 * ((Nat.card 𝓀[F] : ℂ) ^ ((fixedOffDiagExpTwo e i lam : ℂ) / 2) *
              (Nat.card 𝓀[F] : ℂ) ^ (-(1 : ℂ) / 2)) * (∏ k ∈ B, chiUnit h2u ϖ (v k)) *
              chiUnit h2u ϖ (v i) * chiNegOne h2u ϖ ^ (B.card / 2 + 1) *
              (chiNegOne h2u ϖ * weilConstant hψ (two_ne_zero_of_isUnit_two h2u) ϖ ^ 2) := by ring
        rw [hrew, hcancel, mul_one, hpow]; ring
    · rw [ite_eq_right hm1, ite_eq_right hm1]; ring

/-- When $\lambda < 0$, $q'_{i,\lambda}(\sigma; B) = q_{i,\lambda}(\sigma; B)$
(`On_the_calculation_of_the_ramified_Siegel_series_250901.tex:1012-1016`). -/
theorem fixedColumnFactorGen_of_neg [MeasurableSpace F] [BorelSpace F] [DecidableEq 𝒪[F]ˣ]
    {n : ℕ} (h2u : IsUnit (2 : 𝒪[F])) (ψ : AddChar F ℂ) (ϖ : Fˣ) (δ : 𝒪[F]ˣ)
    (v : Fin n → 𝒪[F]ˣ) (e : Fin n → ℤ) (i : Fin n) {lam : ℤ} (hlam : lam < 0) :
    fixedColumnFactorGen h2u ψ ϖ δ v e i lam =
      fixedColumnFactorChi h2u ψ ϖ δ v e i lam := by
  simp [fixedColumnFactorGen_def, fixedColumnFactorChi_def, hlam]

/-- When $\lambda \ge 0$ and all diagonal valuations satisfy $e_k \ge 0$,
$q'_{i,\lambda}(\sigma; B) = 2(1 - q^{-1})$
(`On_the_calculation_of_the_ramified_Siegel_series_250901.tex:1012-1016`). -/
theorem fixedColumnFactorGen_of_nonneg [MeasurableSpace F] [BorelSpace F] [DecidableEq 𝒪[F]ˣ]
    {n : ℕ} (h2u : IsUnit (2 : 𝒪[F])) {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    (hc : addCharConductor hψ = 0) {ϖ : Fˣ} (hϖ : normalizedValuation F ϖ = .ofAdd 1)
    {δ : 𝒪[F]ˣ} (hδ : ¬ IsSquare δ) (v : Fin n → 𝒪[F]ˣ) {e : Fin n → ℤ}
    (he : ∀ k : Fin n, 0 ≤ e k) (i : Fin n) {lam : ℤ} (hlam : 0 ≤ lam) :
    fixedColumnFactorGen h2u ψ ϖ δ v e i lam = 2 * (1 - (Nat.card 𝓀[F] : ℂ)⁻¹) := by
  classical
  rw [fixedColumnFactorGen_def, Finset.sum_pair (one_ne_of_not_isSquare hδ)]
  have hterm (ε : 𝒪[F]ˣ) :
      fixedColumnTerm ψ ϖ v e i lam (fun ε ↦ if lam < 0 then chiUnit h2u ϖ ε else 1) ε =
        1 - (Nat.card 𝓀[F] : ℂ)⁻¹ := by
    dsimp only [fixedColumnTerm]
    have h1 : unitQuadGaussIntegral ψ
        (-((ε : 𝒪[F]) : F) * ((v i : 𝒪[F]) : F) * (ϖ : F) ^ (e i + lam)) =
        1 - (Nat.card 𝓀[F] : ℂ)⁻¹ := by
      rw [neg_eps_mul_unit_coe, unitQuadGaussIntegral_unit_mul_zpow h2u hψ hc hϖ,
        ite_eq_left (by have := he i; omega)]
    have h2 : (∏ k ∈ Finset.univ.filter (· < i),
        localQuadGaussIntegral ψ
          (-((ε : 𝒪[F]) : F) * ((v k : 𝒪[F]) : F) * (ϖ : F) ^ (e k + lam))) = 1 :=
      Finset.prod_eq_one fun k _ ↦ by
        rw [neg_eps_mul_unit_coe, localQuadGaussIntegral_unit_mul_zpow h2u hψ hc hϖ,
          ite_eq_left (by have := he k; omega)]
    have h3 : (∏ k ∈ Finset.univ.filter (i < ·),
        localQuadGaussIntegral ψ
          (-((ε : 𝒪[F]) : F) * ((v k : 𝒪[F]) : F) * (ϖ : F) ^ (e k + lam + 2))) = 1 :=
      Finset.prod_eq_one fun k _ ↦ by
        rw [neg_eps_mul_unit_coe, localQuadGaussIntegral_unit_mul_zpow h2u hψ hc hϖ,
          ite_eq_left (by have := he k; omega)]
    rw [ite_eq_right (not_lt.mpr hlam), one_mul, h1, h2, h3, mul_one, mul_one]
  rw [hterm 1, hterm δ]; ring

/-- Block product formula $\prod_{i \in S, \sigma(i) = i} q'_{i,\lambda}(\sigma; B) =
(2(1 - q^{-1}))^{c_1^{(S)}(\sigma)}$ for $\lambda \ge 0$, $e_k \ge 0$
(`On_the_calculation_of_the_ramified_Siegel_series_250901.tex:1054-1058`). -/
theorem prod_fixedColumnFactorGen_of_nonneg [MeasurableSpace F] [BorelSpace F] [DecidableEq 𝒪[F]ˣ]
    {n : ℕ} (h2u : IsUnit (2 : 𝒪[F])) {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    (hc : addCharConductor hψ = 0) {ϖ : Fˣ} (hϖ : normalizedValuation F ϖ = .ofAdd 1)
    {δ : 𝒪[F]ˣ} (hδ : ¬ IsSquare δ) (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n))
    (v : Fin n → 𝒪[F]ˣ) {e : Fin n → ℤ} (he : ∀ k : Fin n, 0 ≤ e k)
    {lam : ℤ} (hlam : 0 ≤ lam) :
    (∏ i ∈ S.filter (fun i ↦ σ i = i), fixedColumnFactorGen h2u ψ ϖ δ v e i lam) =
      (2 * (1 - (Nat.card 𝓀[F] : ℂ)⁻¹)) ^ blockFixedCount σ S := by
  rw [Finset.prod_congr rfl fun i _ ↦
    fixedColumnFactorGen_of_nonneg h2u hψ hc hϖ hδ v he i hlam,
    Finset.prod_const, blockFixedCount_def]

end FixedColumnFactors

/-! ### Section 4: $2$-Cycle Exponent $d(\sigma, h, \beta)$ and Recombination -/

section ExponentRecombination

/-- $2$-cycle Gauss exponent $d(\sigma, h, \beta)$ from Proposition 3.3 / Theorem 3.4
(`On_the_calculation_of_the_ramified_Siegel_series_250901.tex:679-684`). -/
def twoCycleExp {n : ℕ} (σ : Equiv.Perm (Fin n)) (h β : Fin n → ℤ) : ℤ :=
  ∑ i ∈ Finset.univ.filter (fun i ↦ i < σ i),
    ((∑ k ∈ Finset.univ.filter (· < i), min (h i + β k) 0) +
      (∑ k ∈ Finset.univ.filter (fun k ↦ i < k ∧ k < σ i), min (h i + β k + 1) 0) +
      (∑ k ∈ Finset.univ.filter (σ i < ·), min (h i + β k + 2) 0))

/-- Explicit triple-sum formula for `twoCycleExp`. -/
theorem twoCycleExp_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (h β : Fin n → ℤ) :
    twoCycleExp σ h β =
      ∑ i ∈ Finset.univ.filter (fun i ↦ i < σ i),
        ((∑ k ∈ Finset.univ.filter (· < i), min (h i + β k) 0) +
          (∑ k ∈ Finset.univ.filter (fun k ↦ i < k ∧ k < σ i), min (h i + β k + 1) 0) +
          (∑ k ∈ Finset.univ.filter (σ i < ·), min (h i + β k + 2) 0)) := by
  rfl

private lemma sigmaShift_nonneg {n : ℕ} (σ : Equiv.Perm (Fin n)) (i k : Fin n) :
    0 ≤ sigmaShift σ i k := by
  rw [sigmaShift_def]; split_ifs <;> omega

private lemma sigmaShift_symm {n : ℕ} {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ involutionSet n)
    (i k : Fin n) : sigmaShift σ (σ i) k = sigmaShift σ i k := by
  simp only [sigmaShift_def, involutionSet_apply_apply hσ]
  congr 1
  · exact propext and_comm
  · congr 1; exact propext or_comm

/-- Rewriting `twoCycleExp` in terms of `sigmaShift`
(`On_the_calculation_of_the_ramified_Siegel_series_250901.tex:950-956`). -/
theorem twoCycleExp_eq_sum_sigmaShift {n : ℕ} (σ : Equiv.Perm (Fin n)) (h e : Fin n → ℤ) :
    twoCycleExp σ h e =
      ∑ i ∈ Finset.univ.filter (fun i ↦ i < σ i),
        ∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ i ∧ k ≠ σ i),
          min (e k + sigmaShift σ i k + h i) 0 := by
  rw [twoCycleExp_def]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have his : i < σ i := (Finset.mem_filter.mp hi).2
  set A₁ := Finset.univ.filter (· < i)
  set A₂ := Finset.univ.filter (fun k : Fin n ↦ i < k ∧ k < σ i)
  set A₃ := Finset.univ.filter (σ i < ·)
  have hd12 : Disjoint A₁ A₂ := Finset.disjoint_filter.mpr fun k _ h1 h2 ↦ lt_asymm h1 h2.1
  have hd123 : Disjoint (A₁ ∪ A₂) A₃ := Finset.disjoint_left.mpr fun k hk12 hk3 ↦ by
    simp only [A₁, A₂, A₃, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at *
    omega
  have hunion : A₁ ∪ A₂ ∪ A₃ = Finset.univ.filter (fun k ↦ k ≠ i ∧ k ≠ σ i) := by
    ext k
    simp only [A₁, A₂, A₃, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.lt_def, ne_eq, Fin.ext_iff]
    omega
  have hs1 : (∑ k ∈ A₁, min (h i + e k) 0) =
      ∑ k ∈ A₁, min (e k + sigmaShift σ i k + h i) 0 :=
    Finset.sum_congr rfl fun k hk ↦ by
      have hki : k < i := (Finset.mem_filter.mp hk).2
      have hsh : sigmaShift σ i k = 0 := by
        rw [sigmaShift_def, ite_eq_left ⟨hki.le, (hki.trans his).le⟩]
      rw [hsh]; congr 1; ring
  have hs2 : (∑ k ∈ A₂, min (h i + e k + 1) 0) =
      ∑ k ∈ A₂, min (e k + sigmaShift σ i k + h i) 0 :=
    Finset.sum_congr rfl fun k hk ↦ by
      rcases (Finset.mem_filter.mp hk).2 with ⟨hik, hks⟩
      have hsh : sigmaShift σ i k = 1 := by
        rw [sigmaShift_def, ite_eq_right (by omega), ite_eq_left (Or.inr ⟨hik, hks.le⟩)]
      rw [hsh]; congr 1; ring
  have hs3 : (∑ k ∈ A₃, min (h i + e k + 2) 0) =
      ∑ k ∈ A₃, min (e k + sigmaShift σ i k + h i) 0 :=
    Finset.sum_congr rfl fun k hk ↦ by
      have hsk : σ i < k := (Finset.mem_filter.mp hk).2
      have hsh : sigmaShift σ i k = 2 := by
        rw [sigmaShift_def, ite_eq_right (by omega), ite_eq_right (by omega)]
      rw [hsh]; congr 1; ring
  rw [hs1, hs2, hs3, ← Finset.sum_union hd12, ← Finset.sum_union hd123, hunion]

private lemma biUnion_blocks_eq_univ {n : ℕ} {σ : Equiv.Perm (Fin n)}
    {L : List (Finset (Fin n))} (hL : IsSigmaPartition σ L) :
    (Finset.univ : Finset (Fin L.length)).biUnion (fun l ↦ L[l]) = Finset.univ := by
  rcases (isSigmaPartition_def σ L).mp hL with ⟨_, _, _, hfold_eq⟩
  have hfold : ∀ M : List (Finset (Fin n)),
      (Finset.univ : Finset (Fin M.length)).biUnion (fun l ↦ M[l]) = M.foldr (· ∪ ·) ∅ := by
    intro M; induction M with
    | nil => simp
    | cons S M ih =>
      rw [List.foldr_cons, ← ih]; ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
      exact ⟨fun ⟨⟨k, hk⟩, hl⟩ ↦ by
          cases k with
          | zero => exact Or.inl hl
          | succ j => exact Or.inr ⟨⟨j, Nat.lt_of_succ_lt_succ hk⟩, hl⟩,
        fun h ↦ h.elim (fun hx ↦ ⟨⟨0, Nat.zero_lt_succ _⟩, hx⟩)
          fun ⟨j, hj⟩ ↦ ⟨⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, hj⟩⟩
  exact (hfold L).trans hfold_eq

private lemma pairwiseDisjoint_blocks {n : ℕ} {σ : Equiv.Perm (Fin n)}
    {L : List (Finset (Fin n))} (hL : IsSigmaPartition σ L) :
    Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin L.length)))
      (fun l : Fin L.length ↦ L[l]) := by
  rcases (isSigmaPartition_def σ L).mp hL with ⟨_, hdisj, _, _⟩
  intro l₁ _ l₂ _ hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact List.pairwise_iff_getElem.mp hdisj l₁.val l₂.val l₁.isLt l₂.isLt hlt
  · exact (List.pairwise_iff_getElem.mp hdisj l₂.val l₁.val l₂.isLt l₁.isLt hgt).symm

private lemma fixed_sum_eq_sigmaShift_sum {n : ℕ} {σ : Equiv.Perm (Fin n)} {i : Fin n}
    (hi : σ i = i) (e : Fin n → ℤ) (lam : ℤ) :
    fixedOffDiagExpTwo e i lam + min (e i + lam) 0 =
      ∑ k : Fin n, min (e k + sigmaShift σ i k + lam) 0 := by
  have hdisj1 : Disjoint (Finset.univ.filter (· < i)) ({i} : Finset (Fin n)) := by simp
  have hdisj2 : Disjoint (Finset.univ.filter (· < i) ∪ {i}) (Finset.univ.filter (i < ·)) := by
    rw [Finset.disjoint_union_left]
    exact ⟨Finset.disjoint_filter.mpr fun k _ h1 h2 ↦ lt_asymm h1 h2, by simp⟩
  have huniv : (Finset.univ : Finset (Fin n)) =
      (Finset.univ.filter (· < i) ∪ {i}) ∪ Finset.univ.filter (i < ·) := by
    ext k
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton,
      true_and, true_iff, Fin.lt_def, Fin.ext_iff]
    omega
  conv_rhs => rw [huniv]
  rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton,
    sigmaShift_fixed hi i, ite_eq_left le_rfl]
  have hs1 : (∑ k ∈ Finset.univ.filter (· < i), min (e k + sigmaShift σ i k + lam) 0) =
      ∑ k ∈ Finset.univ.filter (· < i), min (e k + lam) 0 :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [sigmaShift_fixed hi k, ite_eq_left (Finset.mem_filter.mp hk).2.le, add_zero]
  have hs2 : (∑ k ∈ Finset.univ.filter (i < ·), min (e k + sigmaShift σ i k + lam) 0) =
      ∑ k ∈ Finset.univ.filter (i < ·), min (e k + lam + 2) 0 :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [sigmaShift_fixed hi k, ite_eq_right (not_le.mpr (Finset.mem_filter.mp hk).2)]
      congr 1; ring
  rw [hs1, hs2, fixedOffDiagExpTwo_def]; omega

/-- **Section 4 Exponent Recombination
(`On_the_calculation_of_the_ramified_Siegel_series_250901.tex:950-959, 1222-1231`):** combining
twice the $2$-cycle exponent $d(\sigma, h, e)$ with fixed-point off-diagonal and diagonal exponents
across all blocks of an ordered $\sigma$-stable partition gives
$\sum_{l=0}^r 2\tilde{\rho}_{l,\lambda_l}$. -/
theorem two_mul_twoCycleExp_add_fixed_eq_sum_rhoTildeTwo {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ involutionSet n) {L : List (Finset (Fin n))} (hL : IsSigmaPartition σ L)
    (e : Fin n → ℤ) (lam : Fin L.length → ℤ) (h : Fin n → ℤ)
    (hh : ∀ (l : Fin L.length) (i : Fin n), i ∈ L[l] → h i = lam l)
    (hb : ∀ l : Fin L.length, -blockLowerBound σ L[l] e ≤ lam l) :
    2 * twoCycleExp σ h e +
        ∑ l : Fin L.length, ∑ i ∈ L[l].filter (fun i ↦ σ i = i),
          (fixedOffDiagExpTwo e i (lam l) + min (e i + lam l) 0) =
      ∑ l : Fin L.length, rhoTildeTwo σ L[l] e (lam l) := by
  rcases (isSigmaPartition_def σ L).mp hL with ⟨_, _, hL_stab, _⟩
  rw [twoCycleExp_eq_sum_sigmaShift]
  have hpart_lt : Finset.univ.filter (fun i : Fin n ↦ i < σ i) =
      (Finset.univ : Finset (Fin L.length)).biUnion
        (fun l ↦ L[l].filter (fun i ↦ i < σ i)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    refine ⟨fun his ↦ ?_, fun ⟨_, _, his⟩ ↦ his⟩
    have hi_mem : i ∈ (Finset.univ : Finset (Fin L.length)).biUnion (fun l ↦ L[l]) := by
      rw [biUnion_blocks_eq_univ hL]; exact Finset.mem_univ i
    rcases Finset.mem_biUnion.mp hi_mem with ⟨l, _, hil⟩
    exact ⟨l, hil, his⟩
  have hdisj_lt : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin L.length)))
      (fun l : Fin L.length ↦ L[l].filter (fun i ↦ i < σ i)) :=
    fun l₁ hl₁ l₂ hl₂ hne ↦
      (pairwiseDisjoint_blocks hL hl₁ hl₂ hne).mono
        (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [hpart_lt, Finset.sum_biUnion hdisj_lt, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hL_mem : L[l] ∈ L := List.getElem_mem l.isLt
  have hstab (i : Fin n) (hi : i ∈ L[l]) : σ i ∈ L[l] := hL_stab L[l] hL_mem i hi
  have hlt_full (i : Fin n) (hi : i ∈ L[l].filter (fun i ↦ i < σ i)) :
      (∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ i ∧ k ≠ σ i),
          min (e k + sigmaShift σ i k + h i) 0) =
        ∑ k : Fin n, min (e k + sigmaShift σ i k + lam l) 0 := by
    rcases Finset.mem_filter.mp hi with ⟨hil, his⟩
    rw [hh l i hil]
    have hsi_ne : i ≠ σ i := his.ne
    have hpart_k : (Finset.univ : Finset (Fin n)) =
        insert i (insert (σ i) (Finset.univ.filter (fun k ↦ k ≠ i ∧ k ≠ σ i))) := by
      ext k; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
      tauto
    conv_rhs => rw [hpart_k]
    rw [Finset.sum_insert (by simp [hsi_ne]), Finset.sum_insert (by simp)]
    have hki : min (e i + sigmaShift σ i i + lam l) 0 = 0 := by
      have hsh0 : sigmaShift σ i i = 0 := by rw [sigmaShift_def, ite_eq_left ⟨le_rfl, his.le⟩]
      have hbi := blockLowerBound_le_of_mem σ hil e
      rw [ite_eq_left his] at hbi
      have hbl := hb l; rw [hsh0]; omega
    have hksi : min (e (σ i) + sigmaShift σ i (σ i) + lam l) 0 = 0 := by
      have hsh1 : sigmaShift σ i (σ i) = 1 := by
        rw [sigmaShift_def, ite_eq_right (by omega), ite_eq_left (Or.inr ⟨his, le_rfl⟩)]
      have hbi := blockLowerBound_le_of_mem σ (hstab i hil) e
      have hnlt : ¬ σ i < σ (σ i) := by rw [involutionSet_apply_apply hσ]; exact not_lt.mpr his.le
      rw [ite_eq_right hnlt] at hbi
      have hbl := hb l; rw [hsh1]; omega
    rw [hki, hksi, zero_add, zero_add]
  rw [Finset.sum_congr rfl hlt_full]
  have hbij :
      (∑ i ∈ L[l].filter (fun i ↦ σ i < i),
          ∑ k : Fin n, min (e k + sigmaShift σ i k + lam l) 0) =
        ∑ i ∈ L[l].filter (fun i ↦ i < σ i),
          ∑ k : Fin n, min (e k + sigmaShift σ i k + lam l) 0 := by
    refine Finset.sum_bij (fun i _ ↦ σ i) ?_ ?_ ?_ ?_
    · intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hil, hsi⟩
      exact Finset.mem_filter.mpr ⟨hstab i hil, by rwa [involutionSet_apply_apply hσ]⟩
    · intro _ _ _ _ h; exact σ.injective h
    · intro j hj
      rcases Finset.mem_filter.mp hj with ⟨hjl, hjs⟩
      exact ⟨σ j, Finset.mem_filter.mpr ⟨hstab j hjl, by rwa [involutionSet_apply_apply hσ]⟩,
        involutionSet_apply_apply hσ j⟩
    · intro i _; exact Finset.sum_congr rfl fun k _ ↦ by rw [sigmaShift_symm hσ i k]
  have htwo :
      2 * (∑ i ∈ L[l].filter (fun i ↦ i < σ i),
          ∑ k : Fin n, min (e k + sigmaShift σ i k + lam l) 0) =
        ∑ i ∈ L[l].filter (fun i ↦ σ i ≠ i),
          ∑ k : Fin n, min (e k + sigmaShift σ i k + lam l) 0 := by
    have hdisj_ne : Disjoint (L[l].filter (fun i ↦ i < σ i)) (L[l].filter (fun i ↦ σ i < i)) :=
      Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ lt_asymm h1 h2
    have hunion_ne : L[l].filter (fun i ↦ σ i ≠ i) =
        L[l].filter (fun i ↦ i < σ i) ∪ L[l].filter (fun i ↦ σ i < i) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_union, ne_iff_lt_or_gt, or_comm]; tauto
    rw [hunion_ne, Finset.sum_union hdisj_ne, hbij, two_mul]
  have hfix :
      (∑ i ∈ L[l].filter (fun i ↦ σ i = i),
          (fixedOffDiagExpTwo e i (lam l) + min (e i + lam l) 0)) =
        ∑ i ∈ L[l].filter (fun i ↦ σ i = i),
          ∑ k : Fin n, min (e k + sigmaShift σ i k + lam l) 0 :=
    Finset.sum_congr rfl fun i hi ↦
      fixed_sum_eq_sigmaShift_sum (Finset.mem_filter.mp hi).2 e (lam l)
  rw [htwo, hfix, add_comm, Finset.sum_filter_add_sum_filter_not L[l] (fun i ↦ σ i = i),
    rhoTildeTwo_def]

/-- When all diagonal valuations satisfy $e_m \ge 0$ and $\lambda \ge 0$,
`rhoTildeTwo` vanishes. -/
theorem rhoTildeTwo_eq_zero_of_nonneg {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n))
    {e : Fin n → ℤ} (he : ∀ m : Fin n, 0 ≤ e m) {lam : ℤ} (hlam : 0 ≤ lam) :
    rhoTildeTwo σ S e lam = 0 := by
  rw [rhoTildeTwo_def]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun m _ ↦ min_eq_right ?_
  have h1 := he m; have h2 := sigmaShift_nonneg σ i m; omega

/-- **Section 4 Truncated Exponent Recombination
(`On_the_calculation_of_the_ramified_Siegel_series_250901.tex:1222-1231`):** when $e_m \ge 0$ for
all $m$, $-b_l(\sigma, B) \le \lambda_l$ for $l < k$, and $\lambda_l \ge 0$ for $l \ge k$, the
tail blocks $l \ge k$ vanish and the exponent sum truncates to $l < k$. -/
theorem two_mul_twoCycleExp_add_fixed_lt_eq_sum_rhoTildeTwo_lt {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ involutionSet n) {L : List (Finset (Fin n))} (hL : IsSigmaPartition σ L)
    (k : ℕ) {e : Fin n → ℤ} (he : ∀ m : Fin n, 0 ≤ e m)
    (lam : Fin L.length → ℤ) (h : Fin n → ℤ)
    (hh : ∀ (l : Fin L.length) (i : Fin n), i ∈ L[l] → h i = lam l)
    (hb_lt : ∀ l : Fin L.length, l.val < k → -blockLowerBound σ L[l] e ≤ lam l)
    (hlam_ge : ∀ l : Fin L.length, k ≤ l.val → 0 ≤ lam l) :
    2 * twoCycleExp σ h e +
        ∑ l ∈ Finset.univ.filter (fun l : Fin L.length ↦ l.val < k),
          ∑ i ∈ L[l].filter (fun i ↦ σ i = i),
            (fixedOffDiagExpTwo e i (lam l) + min (e i + lam l) 0) =
      ∑ l ∈ Finset.univ.filter (fun l : Fin L.length ↦ l.val < k),
        rhoTildeTwo σ L[l] e (lam l) := by
  rcases (isSigmaPartition_def σ L).mp hL with ⟨hL_ne, _, _, _⟩
  have hb_all (l : Fin L.length) : -blockLowerBound σ L[l] e ≤ lam l := by
    by_cases hlk : l.val < k
    · exact hb_lt l hlk
    · have hne : L[l].Nonempty := hL_ne L[l] (List.getElem_mem l.isLt)
      have hb_nn : 0 ≤ blockLowerBound σ L[l] e := by
        rw [blockLowerBound_of_nonempty σ hne]
        refine Finset.le_inf' hne _ fun i _ ↦ ?_
        have hi := he i; split_ifs <;> omega
      have hge := hlam_ge l (not_lt.mp hlk); omega
  have hfull := two_mul_twoCycleExp_add_fixed_eq_sum_rhoTildeTwo hσ hL e lam h hh hb_all
  have hfix_tail :
      (∑ l ∈ Finset.univ.filter (fun l : Fin L.length ↦ ¬ l.val < k),
        ∑ i ∈ L[l].filter (fun i ↦ σ i = i),
          (fixedOffDiagExpTwo e i (lam l) + min (e i + lam l) 0)) = 0 := by
    refine Finset.sum_eq_zero fun l hl ↦ Finset.sum_eq_zero fun i hi ↦ ?_
    have hge := hlam_ge l (not_lt.mp (Finset.mem_filter.mp hl).2)
    rw [fixed_sum_eq_sigmaShift_sum (Finset.mem_filter.mp hi).2 e (lam l)]
    refine Finset.sum_eq_zero fun m _ ↦ min_eq_right ?_
    have h1 := he m; have h2 := sigmaShift_nonneg σ i m; omega
  have hrho_tail :
      (∑ l ∈ Finset.univ.filter (fun l : Fin L.length ↦ ¬ l.val < k),
        rhoTildeTwo σ L[l] e (lam l)) = 0 :=
    Finset.sum_eq_zero fun l hl ↦
      rhoTildeTwo_eq_zero_of_nonneg σ L[l] he (hlam_ge l (not_lt.mp (Finset.mem_filter.mp hl).2))
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin L.length))
      (fun l : Fin L.length ↦ l.val < k)] at hfull
  conv_rhs at hfull =>
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin L.length))
      (fun l : Fin L.length ↦ l.val < k)]
  rw [hfix_tail, hrho_tail, add_zero, add_zero] at hfull
  exact hfull

end ExponentRecombination

end Papers.arxiv_2302_04429
