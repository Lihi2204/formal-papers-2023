module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lantian Liu, Xinxing Wu, Guanrong Chen,
   "Picture Fuzzy Interactional Bonferroni Mean Operators via Strict Triangular Norms and
   Applications to Multi-Criteria Decision Making", arXiv:2301.01192 (v1),
   https://arxiv.org/abs/2301.01192, DOI: https://doi.org/10.1109/TFUZZ.2023.3234589. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01192.PFIBM
public import PaperLib.Order.Lattice.StrictNormFamilies

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Special Cases of the PFIBM Operator for Classical Strict Triangular Norms

This module formalizes the six closed-form specializations of the picture fuzzy interactional
Bonferroni mean (`pfibm`) for the classical parametric strict triangular norm families:
algebraic product ($T_{\mathrm{P}}$), Schweizer--Sklar ($T_\gamma^{\mathrm{SS}}$, $\gamma < 0$),
Hamacher ($T_\gamma^{\mathrm{H}}$, $\gamma > 0$), Frank ($T_\gamma^{\mathrm{F}}$,
$\gamma \in (0, 1) \cup (1, +\infty)$), Dombi ($T_\gamma^{\mathrm{D}}$, $\gamma > 0$), and
Aczél--Alsina ($T_\gamma^{\mathrm{AA}}$, $\gamma > 0$), together with the intuitionistic fuzzy
specializations ($\eta_{\alpha_i} = 0$) for algebraic product and Dombi t-norms. All results are
proved under standard Lean axioms.

## Main declarations

- `pfibm_product_formula`, `pfibm_product_formula_of_eta_zero`: unconditional closed-form product
  PFIBM formula and its intuitionistic specialization.
- `pfibm_schweizerSklar_formula`: closed-form Schweizer--Sklar PFIBM formula for $\gamma < 0$.
- `pfibm_hamacherParam_formula`: closed-form parametric Hamacher PFIBM formula for $\gamma > 0$.
- `pfibm_frank_formula`: closed-form Frank PFIBM formula for $\gamma > 0$, $\gamma \ne 1$.
- `pfibm_dombi_formula`, `pfibm_dombi_formula_of_eta_zero`: closed-form Dombi PFIBM formula for
  $\gamma > 0$ and its intuitionistic specialization.
- `pfibm_aczelAlsina_formula`: closed-form Aczél--Alsina PFIBM formula for $\gamma > 0$.

## Source correspondence

From `TFS-2022-0362R1.tex` (`arXiv:2301.01192v1`), Section 4
special cases following Remark 2:

- Item (1), algebraic product $T_{\mathrm{P}}$ (L657–712): `pfibm_product_formula`,
  `pfibm_product_formula_of_eta_zero` (eq. `\eqref{eq-Tp}`).
- Item (2), Schweizer--Sklar $T_\gamma^{\mathrm{SS}}$ (L714–748): `pfibm_schweizerSklar_formula`.
- Item (3), Hamacher $T_\gamma^{\mathrm{H}}$ (L750–785): `pfibm_hamacherParam_formula`.
- Item (4), Frank $T_\gamma^{\mathrm{F}}$ (L787–823): `pfibm_frank_formula`.
- Item (5), Dombi $T_\gamma^{\mathrm{D}}$ (L825–887): `pfibm_dombi_formula`,
  `pfibm_dombi_formula_of_eta_zero` (eq. `\eqref{eq-Dom}`).
- Item (6), Aczél--Alsina $T_\gamma^{\mathrm{AA}}$ (L890–916): `pfibm_aczelAlsina_formula`.

## Formalization Notes

- In Section 4, item (1) (`TFS-2022-0362R1.tex`, L678), the third product inside the neutral
  coordinate prints $1 - \mu_{\alpha_i}^p \mu_{\alpha_i}^q$ with a repeated subscript $i$ instead
  of $1 - \mu_{\alpha_i}^p \mu_{\alpha_j}^q$; `pfibm_product_formula` proves the mathematically
  correct formula with $\mu_{\alpha_i}^p \mu_{\alpha_j}^q$.
- Items (2)–(6) apply real algebraic expressions involving division by $\mu_{\alpha_i}$,
  $\eta_{\alpha_i} + \mu_{\alpha_i}$, $1 - \nu_{\alpha_i}$, or logarithms/negative powers at
  interior points; the minimal interiority hypothesis $\forall i,\, \mu_{\alpha_i} > 0$ and
  $\nu_{\alpha_i} > 0$ guarantees that every intermediate quantity lies strictly in $(0, 1)$.
-/

public section

namespace Papers.arxiv_2301_01192

open PictureFuzzy TNorm
open scoped unitInterval ENNReal

/-! ### Private general interiority and real-valued generator helpers -/

private lemma denom_pos {n : ℕ} (hn : 2 ≤ n) : 0 < (n : ℝ) * ((n : ℝ) - 1) := by
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  nlinarith

private lemma inv_denom_pos {n : ℕ} (hn : 2 ≤ n) : 0 < 1 / ((n : ℝ) * ((n : ℝ) - 1)) :=
  one_div_pos.mpr (denom_pos hn)

private lemma unit_pos_iff {x : unitInterval} : (0 : unitInterval) < x ↔ (0 : ℝ) < (x : ℝ) :=
  Subtype.coe_lt_coe.symm

private lemma unit_lt_one_iff {x : unitInterval} : x < 1 ↔ (x : ℝ) < 1 :=
  Subtype.coe_lt_coe.symm

private lemma μUnit_pos {α : PFN} (hμ : 0 < α.μ) : (0 : unitInterval) < α.μUnit := by
  rw [unit_pos_iff, PFN.coe_μUnit]; exact hμ

private lemma μUnit_lt_one {α : PFN} (hν : 0 < α.ν) : α.μUnit < 1 := by
  rw [unit_lt_one_iff, PFN.coe_μUnit]
  linarith [α.η_nonneg, α.sum_le_one]

private lemma ηAddμUnit_pos {α : PFN} (hμ : 0 < α.μ) : (0 : unitInterval) < α.ηAddμUnit := by
  rw [unit_pos_iff, PFN.coe_ηAddμUnit]
  linarith [α.η_nonneg]

private lemma ηAddμUnit_lt_one {α : PFN} (hν : 0 < α.ν) : α.ηAddμUnit < 1 := by
  rw [unit_lt_one_iff, PFN.coe_ηAddμUnit]
  linarith [α.sum_le_one]

private lemma νUnit_pos {α : PFN} (hν : 0 < α.ν) : (0 : unitInterval) < α.νUnit := by
  rw [unit_pos_iff, PFN.coe_νUnit]; exact hν

private lemma νUnit_lt_one {α : PFN} (hμ : 0 < α.μ) : α.νUnit < 1 := by
  rw [unit_lt_one_iff, PFN.coe_νUnit]
  linarith [α.η_nonneg, α.sum_le_one]

private lemma dualStrictGen_pos_of_pos {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ)
    {x : unitInterval} (hx : 0 < x) : 0 < dualStrictGen τ x := by
  rw [← dualStrictGen_zero hτ]; exact (dualStrictGen_strictMono hτ) hx

private lemma dualStrictGen_lt_top_of_lt_one {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ)
    {x : unitInterval} (hx : x < 1) : dualStrictGen τ x < ⊤ := by
  rw [← dualStrictGen_one hτ]; exact (dualStrictGen_strictMono hτ) hx

private lemma dualStrictGenInv_pos_iff {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ)
    {y : ℝ≥0∞} : 0 < dualStrictGenInv hτ y ↔ 0 < y := by
  rw [← dualStrictGenInv_zero hτ]; exact (dualStrictGenInv_strictMono hτ).lt_iff_lt

private lemma dualStrictGenInv_lt_one_iff {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ)
    {y : ℝ≥0∞} : dualStrictGenInv hτ y < 1 ↔ y < ⊤ := by
  rw [← dualStrictGenInv_top hτ]; exact (dualStrictGenInv_strictMono hτ).lt_iff_lt

private lemma ofReal_mul_pos {c : ℝ} (hc : 0 < c) {x : ℝ≥0∞} (hx : 0 < x) :
    0 < ENNReal.ofReal c * x :=
  ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc).ne' hx.ne'

private lemma ofReal_mul_lt_top {c : ℝ} {x : ℝ≥0∞} (hx : x < ⊤) :
    ENNReal.ofReal c * x < ⊤ :=
  ENNReal.mul_lt_top ENNReal.ofReal_lt_top hx

private lemma pairStrictGenInv_interior {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ)
    {p q : ℝ} (hp : 0 < p) {x y : unitInterval}
    (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 < y) :
    0 < strictGenInv hτ (ENNReal.ofReal p * τ x + ENNReal.ofReal q * τ y) ∧
    strictGenInv hτ (ENNReal.ofReal p * τ x + ENNReal.ofReal q * τ y) < 1 := by
  refine ⟨(strictGenInv_pos_iff hτ).mpr ?_, (strictGenInv_lt_one_iff hτ).mpr ?_⟩
  · exact ENNReal.add_lt_top.mpr
      ⟨ofReal_mul_lt_top (hτ.lt_top_of_pos hx0), ofReal_mul_lt_top (hτ.lt_top_of_pos hy0)⟩
  · exact lt_of_lt_of_le (ofReal_mul_pos hp (hτ.pos_of_lt_one hx1)) le_self_add

private lemma pairDualStrictGenInv_interior {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ)
    {p q : ℝ} (hp : 0 < p) {x y : unitInterval}
    (hx0 : 0 < x) (hx1 : x < 1) (hy1 : y < 1) :
    0 < dualStrictGenInv hτ (ENNReal.ofReal p * dualStrictGen τ x +
      ENNReal.ofReal q * dualStrictGen τ y) ∧
    dualStrictGenInv hτ (ENNReal.ofReal p * dualStrictGen τ x +
      ENNReal.ofReal q * dualStrictGen τ y) < 1 := by
  refine ⟨(dualStrictGenInv_pos_iff hτ).mpr ?_, (dualStrictGenInv_lt_one_iff hτ).mpr ?_⟩
  · exact lt_of_lt_of_le (ofReal_mul_pos hp (dualStrictGen_pos_of_pos hτ hx0)) le_self_add
  · exact ENNReal.add_lt_top.mpr
      ⟨ofReal_mul_lt_top (dualStrictGen_lt_top_of_lt_one hτ hx1),
        ofReal_mul_lt_top (dualStrictGen_lt_top_of_lt_one hτ hy1)⟩

private lemma pairOtimesEtaAddNuUnit_interior {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ)
    {p q : ℝ} (hp : 0 < p) {α₁ α₂ : PFN}
    (hμ₁ : 0 < α₁.μ) (hν₁ : 0 < α₁.ν) (hμ₂ : 0 < α₂.μ) :
    0 < pairOtimesEtaAddNuUnit hτ p q α₁ α₂ ∧ pairOtimesEtaAddNuUnit hτ p q α₁ α₂ < 1 := by
  have hμ_int := pairStrictGenInv_interior hτ (q := q) hp (μUnit_pos hμ₁) (μUnit_lt_one hν₁)
    (μUnit_pos hμ₂)
  have hν_int := pairDualStrictGenInv_interior hτ (q := q) hp (νUnit_pos hν₁) (νUnit_lt_one hμ₁)
    (νUnit_lt_one hμ₂)
  have hle1 : (strictGenInv hτ (ENNReal.ofReal p * τ α₁.μUnit +
        ENNReal.ofReal q * τ α₂.μUnit) : ℝ) ≤
      (strictGenInv hτ (ENNReal.ofReal p * τ α₁.ηAddμUnit +
        ENNReal.ofReal q * τ α₂.ηAddμUnit) : ℝ) :=
    (strictGenInv_strictAnti hτ).antitone (add_le_add
      (mul_le_mul_right (hτ.strictAnti.antitone α₁.μUnit_le_ηAddμUnit) _)
      (mul_le_mul_right (hτ.strictAnti.antitone α₂.μUnit_le_ηAddμUnit) _))
  have hle2 : (strictGenInv hτ (ENNReal.ofReal p * τ α₁.ηAddμUnit +
        ENNReal.ofReal q * τ α₂.ηAddμUnit) : ℝ) ≤
      1 - (dualStrictGenInv hτ (ENNReal.ofReal p * dualStrictGen τ α₁.νUnit +
        ENNReal.ofReal q * dualStrictGen τ α₂.νUnit) : ℝ) := by
    rw [dualStrictGenInv_def, unitInterval.coe_symm_eq, sub_sub_cancel]
    refine (strictGenInv_strictAnti hτ).antitone ?_
    rw [dualStrictGen_def, dualStrictGen_def]
    exact add_le_add (mul_le_mul_right (hτ.strictAnti.antitone α₁.ηAddμUnit_le_symm_νUnit) _)
      (mul_le_mul_right (hτ.strictAnti.antitone α₂.ηAddμUnit_le_symm_νUnit) _)
  refine ⟨?_, ?_⟩
  · rw [unit_pos_iff, coe_pairOtimesEtaAddNuUnit]
    have hν0 : (0 : ℝ) < (dualStrictGenInv hτ (ENNReal.ofReal p * dualStrictGen τ α₁.νUnit +
      ENNReal.ofReal q * dualStrictGen τ α₂.νUnit) : ℝ) := hν_int.1
    linarith
  · rw [unit_lt_one_iff, coe_pairOtimesEtaAddNuUnit]
    have hμ0 : (0 : ℝ) < (strictGenInv hτ (ENNReal.ofReal p * τ α₁.μUnit +
      ENNReal.ofReal q * τ α₂.μUnit) : ℝ) := hμ_int.1
    linarith

private lemma pfibmInnerGen_interior {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ)
    {n : ℕ} (hn : 2 ≤ n) {p q : ℝ} (hp : 0 < p) {α : Fin n → PFN}
    (hμ : ∀ i, 0 < (α i).μ) (hν : ∀ i, 0 < (α i).ν) :
    0 < (pfibmInnerGen hτ p q α).μUnit ∧ (pfibmInnerGen hτ p q α).μUnit < 1 ∧
    0 < (pfibmInnerGen hτ p q α).ηAddμUnit ∧ (pfibmInnerGen hτ p q α).ηAddμUnit < 1 ∧
    0 < (pfibmInnerGen hτ p q α).νUnit ∧ (pfibmInnerGen hτ p q α).νUnit < 1 := by
  have hc : 0 < 1 / ((n : ℝ) * ((n : ℝ) - 1)) := inv_denom_pos hn
  obtain ⟨x₀, hx₀⟩ := offDiagPairs_nonempty hn
  let gμ : Fin n × Fin n → ℝ≥0∞ := fun x ↦ dualStrictGen τ (strictGenInv hτ
    (ENNReal.ofReal p * τ (α x.1).μUnit + ENNReal.ofReal q * τ (α x.2).μUnit))
  have hSμ_pos : 0 < ∑ x ∈ offDiagPairs n, gμ x := by
    have h0 := (pairStrictGenInv_interior hτ (q := q) hp (μUnit_pos (hμ x₀.1))
      (μUnit_lt_one (hν x₀.1)) (μUnit_pos (hμ x₀.2))).1
    exact lt_of_lt_of_le (dualStrictGen_pos_of_pos hτ h0)
      (Finset.single_le_sum (f := gμ) (fun _ _ ↦ bot_le) hx₀)
  let gν : Fin n × Fin n → ℝ≥0∞ := fun x ↦ τ (dualStrictGenInv hτ
    (ENNReal.ofReal p * dualStrictGen τ (α x.1).νUnit +
      ENNReal.ofReal q * dualStrictGen τ (α x.2).νUnit))
  have hSν_lt_top : (∑ x ∈ offDiagPairs n, gν x) < ⊤ := by
    refine ENNReal.sum_lt_top.mpr fun x _ ↦ hτ.lt_top_of_pos ?_
    exact (pairDualStrictGenInv_interior hτ (q := q) hp (νUnit_pos (hν x.1))
      (νUnit_lt_one (hμ x.1)) (νUnit_lt_one (hμ x.2))).1
  have hγμ_pos : 0 < (pfibmInnerGen hτ p q α).μ := by
    rw [pfibmInnerGen_μ]
    exact (dualStrictGenInv_pos_iff hτ).mpr (ofReal_mul_pos hc hSμ_pos)
  have hγν_pos : 0 < (pfibmInnerGen hτ p q α).ν := by
    rw [pfibmInnerGen_ν]
    exact (strictGenInv_pos_iff hτ).mpr (ofReal_mul_lt_top hSν_lt_top)
  exact ⟨μUnit_pos hγμ_pos, μUnit_lt_one hγν_pos, ηAddμUnit_pos hγμ_pos, ηAddμUnit_lt_one hγν_pos,
    νUnit_pos hγν_pos, νUnit_lt_one hγμ_pos⟩

private lemma realGen_scale {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ) {φ ψ : ℝ → ℝ}
    (hφ_eq : ∀ {x : unitInterval}, 0 < x → τ x = ENNReal.ofReal (φ (x : ℝ)))
    (hφ_nn : ∀ {x : ℝ}, 0 < x → x ≤ 1 → 0 ≤ φ x)
    (hψ_eq : ∀ {r : ℝ}, 0 ≤ r → (strictGenInv hτ (ENNReal.ofReal r) : ℝ) = ψ r)
    {c : ℝ} (hc : 0 < c) {x : unitInterval} (hx : 0 < x) :
    (strictGenInv hτ (ENNReal.ofReal c * τ x) : ℝ) = ψ (c * φ (x : ℝ)) := by
  have hnn : 0 ≤ φ (x : ℝ) := hφ_nn hx x.2.2
  rw [hφ_eq hx, ← ENNReal.ofReal_mul hc.le, hψ_eq (mul_nonneg hc.le hnn)]

private lemma realGen_dual_scale {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ) {φ ψ : ℝ → ℝ}
    (hφ_eq : ∀ {x : unitInterval}, 0 < x → τ x = ENNReal.ofReal (φ (x : ℝ)))
    (hφ_nn : ∀ {x : ℝ}, 0 < x → x ≤ 1 → 0 ≤ φ x)
    (hψ_eq : ∀ {r : ℝ}, 0 ≤ r → (strictGenInv hτ (ENNReal.ofReal r) : ℝ) = ψ r)
    {c : ℝ} (hc : 0 < c) {x : unitInterval} (hx : x < 1) :
    (dualStrictGenInv hτ (ENNReal.ofReal c * dualStrictGen τ x) : ℝ) =
      1 - ψ (c * φ (1 - (x : ℝ))) := by
  have hσ : 0 < σ x := by rw [unit_pos_iff, unitInterval.coe_symm_eq]; exact sub_pos.mpr hx
  rw [dualStrictGenInv_def, dualStrictGen_def, unitInterval.coe_symm_eq,
    realGen_scale hτ hφ_eq hφ_nn hψ_eq hc hσ, unitInterval.coe_symm_eq]

private lemma realGen_pair {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ) {φ ψ : ℝ → ℝ}
    (hφ_eq : ∀ {x : unitInterval}, 0 < x → τ x = ENNReal.ofReal (φ (x : ℝ)))
    (hφ_nn : ∀ {x : ℝ}, 0 < x → x ≤ 1 → 0 ≤ φ x)
    (hψ_eq : ∀ {r : ℝ}, 0 ≤ r → (strictGenInv hτ (ENNReal.ofReal r) : ℝ) = ψ r)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {x y : unitInterval} (hx : 0 < x) (hy : 0 < y) :
    (strictGenInv hτ (ENNReal.ofReal p * τ x + ENNReal.ofReal q * τ y) : ℝ) =
      ψ (p * φ (x : ℝ) + q * φ (y : ℝ)) := by
  have hnx : 0 ≤ φ (x : ℝ) := hφ_nn hx x.2.2
  have hny : 0 ≤ φ (y : ℝ) := hφ_nn hy y.2.2
  rw [hφ_eq hx, hφ_eq hy, ← ENNReal.ofReal_mul hp.le, ← ENNReal.ofReal_mul hq.le,
    ← ENNReal.ofReal_add (mul_nonneg hp.le hnx) (mul_nonneg hq.le hny),
    hψ_eq (add_nonneg (mul_nonneg hp.le hnx) (mul_nonneg hq.le hny))]

private lemma realGen_dual_pair {τ : unitInterval → ℝ≥0∞} (hτ : IsStrictGenerator τ) {φ ψ : ℝ → ℝ}
    (hφ_eq : ∀ {x : unitInterval}, 0 < x → τ x = ENNReal.ofReal (φ (x : ℝ)))
    (hφ_nn : ∀ {x : ℝ}, 0 < x → x ≤ 1 → 0 ≤ φ x)
    (hψ_eq : ∀ {r : ℝ}, 0 ≤ r → (strictGenInv hτ (ENNReal.ofReal r) : ℝ) = ψ r)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {x y : unitInterval} (hx : x < 1) (hy : y < 1) :
    (dualStrictGenInv hτ (ENNReal.ofReal p * dualStrictGen τ x +
        ENNReal.ofReal q * dualStrictGen τ y) : ℝ) =
      1 - ψ (p * φ (1 - (x : ℝ)) + q * φ (1 - (y : ℝ))) := by
  have hσx : 0 < σ x := by rw [unit_pos_iff, unitInterval.coe_symm_eq]; exact sub_pos.mpr hx
  have hσy : 0 < σ y := by rw [unit_pos_iff, unitInterval.coe_symm_eq]; exact sub_pos.mpr hy
  rw [dualStrictGenInv_def, dualStrictGen_def, dualStrictGen_def, unitInterval.coe_symm_eq,
    realGen_pair hτ hφ_eq hφ_nn hψ_eq hp hq hσx hσy, unitInterval.coe_symm_eq,
    unitInterval.coe_symm_eq]

private lemma realGen_sum {ι : Type*} (s : Finset ι) {τ : unitInterval → ℝ≥0∞}
    (hτ : IsStrictGenerator τ) {φ ψ : ℝ → ℝ}
    (hφ_eq : ∀ {x : unitInterval}, 0 < x → τ x = ENNReal.ofReal (φ (x : ℝ)))
    (hφ_nn : ∀ {x : ℝ}, 0 < x → x ≤ 1 → 0 ≤ φ x)
    (hψ_eq : ∀ {r : ℝ}, 0 ≤ r → (strictGenInv hτ (ENNReal.ofReal r) : ℝ) = ψ r)
    {c : ℝ} (hc : 0 < c) {f : ι → unitInterval} (hf : ∀ i ∈ s, 0 < f i) :
    (strictGenInv hτ (ENNReal.ofReal c * ∑ i ∈ s, τ (f i)) : ℝ) =
      ψ (c * ∑ i ∈ s, φ (f i : ℝ)) := by
  have hnn : ∀ i ∈ s, 0 ≤ φ (f i : ℝ) := fun i hi ↦ hφ_nn (hf i hi) (f i).2.2
  have hsum : (∑ i ∈ s, τ (f i)) = ENNReal.ofReal (∑ i ∈ s, φ (f i : ℝ)) := by
    rw [ENNReal.ofReal_sum_of_nonneg hnn]
    exact Finset.sum_congr rfl fun i hi ↦ hφ_eq (hf i hi)
  rw [hsum, ← ENNReal.ofReal_mul hc.le, hψ_eq (mul_nonneg hc.le (Finset.sum_nonneg hnn))]

private lemma realGen_dual_sum {ι : Type*} (s : Finset ι) {τ : unitInterval → ℝ≥0∞}
    (hτ : IsStrictGenerator τ) {φ ψ : ℝ → ℝ}
    (hφ_eq : ∀ {x : unitInterval}, 0 < x → τ x = ENNReal.ofReal (φ (x : ℝ)))
    (hφ_nn : ∀ {x : ℝ}, 0 < x → x ≤ 1 → 0 ≤ φ x)
    (hψ_eq : ∀ {r : ℝ}, 0 ≤ r → (strictGenInv hτ (ENNReal.ofReal r) : ℝ) = ψ r)
    {c : ℝ} (hc : 0 < c) {f : ι → unitInterval} (hf : ∀ i ∈ s, f i < 1) :
    (dualStrictGenInv hτ (ENNReal.ofReal c * ∑ i ∈ s, dualStrictGen τ (f i)) : ℝ) =
      1 - ψ (c * ∑ i ∈ s, φ (1 - (f i : ℝ))) := by
  have hσ : ∀ i ∈ s, 0 < σ (f i) := fun i hi ↦ by
    rw [unit_pos_iff, unitInterval.coe_symm_eq]; exact sub_pos.mpr (hf i hi)
  rw [dualStrictGenInv_def, unitInterval.coe_symm_eq]
  simp_rw [dualStrictGen_def]
  rw [realGen_sum s hτ hφ_eq hφ_nn hψ_eq hc hσ]
  rfl

private lemma pfibm_realGen_formula {T : TNorm} (hT : T.IsStrict) {τ : unitInterval → ℝ≥0∞}
    (hτ : IsStrictGenerator τ) (hg : T.IsAdditiveGenerator τ) {φ ψ : ℝ → ℝ}
    (hφ_eq : ∀ {x : unitInterval}, 0 < x → τ x = ENNReal.ofReal (φ (x : ℝ)))
    (hφ_nn : ∀ {x : ℝ}, 0 < x → x ≤ 1 → 0 ≤ φ x)
    (hψ_eq : ∀ {r : ℝ}, 0 ≤ r → (strictGenInv hτ (ENNReal.ofReal r) : ℝ) = ψ r)
    {n : ℕ} (hn : 2 ≤ n) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {α : Fin n → PFN}
    (hμ : ∀ i, 0 < (α i).μ) (hν : ∀ i, 0 < (α i).ν) :
    let e₁ : Fin n → Fin n → ℝ := fun i j ↦
      ψ (p * φ ((α i).η + (α i).μ) + q * φ ((α j).η + (α j).μ))
    let e₂ : Fin n → Fin n → ℝ := fun i j ↦ ψ (p * φ (α i).μ + q * φ (α j).μ)
    let e₃ : Fin n → Fin n → ℝ := fun i j ↦ ψ (p * φ (1 - (α i).ν) + q * φ (1 - (α j).ν))
    let μ₀ : ℝ :=
      1 - ψ ((1 / ((n : ℝ) * ((n : ℝ) - 1))) * ∑ x ∈ offDiagPairs n, φ (1 - e₂ x.1 x.2))
    let ν₀ : ℝ :=
      ψ ((1 / ((n : ℝ) * ((n : ℝ) - 1))) * ∑ x ∈ offDiagPairs n, φ (1 - e₃ x.1 x.2))
    let η₀ : ℝ :=
      ψ ((1 / ((n : ℝ) * ((n : ℝ) - 1))) * ∑ x ∈ offDiagPairs n,
        φ (e₁ x.1 x.2 - e₂ x.1 x.2 + 1 - e₃ x.1 x.2)) - ν₀
    (pfibm T hT p q α).μ = ψ ((1 / (p + q)) * φ μ₀) ∧
    (pfibm T hT p q α).η = ψ ((1 / (p + q)) * φ (η₀ + μ₀)) - ψ ((1 / (p + q)) * φ μ₀) ∧
    (pfibm T hT p q α).ν = 1 - ψ ((1 / (p + q)) * φ (1 - ν₀)) ∧
    (0 < μ₀ ∧ μ₀ < 1 ∧ 0 < η₀ + μ₀ ∧ η₀ + μ₀ < 1 ∧ 0 < ν₀ ∧ ν₀ < 1) ∧
    (∀ x ∈ offDiagPairs n,
      0 < e₁ x.1 x.2 ∧ e₁ x.1 x.2 < 1 ∧ 0 < e₂ x.1 x.2 ∧ e₂ x.1 x.2 < 1 ∧
      0 < e₃ x.1 x.2 ∧ e₃ x.1 x.2 < 1 ∧
      0 < e₁ x.1 x.2 - e₂ x.1 x.2 + 1 - e₃ x.1 x.2 ∧
      e₁ x.1 x.2 - e₂ x.1 x.2 + 1 - e₃ x.1 x.2 < 1) := by
  intro e₁ e₂ e₃ μ₀ ν₀ η₀
  have hc : 0 < 1 / ((n : ℝ) * ((n : ℝ) - 1)) := inv_denom_pos hn
  have hpq : 0 < 1 / (p + q) := one_div_pos.mpr (add_pos hp hq)
  have hγ_int := pfibmInnerGen_interior hτ hn (q := q) hp hμ hν
  have he₁_eq : ∀ i j,
      (strictGenInv hτ (ENNReal.ofReal p * τ (α i).ηAddμUnit +
        ENNReal.ofReal q * τ (α j).ηAddμUnit) : ℝ) = e₁ i j := fun i j ↦ by
    rw [realGen_pair hτ hφ_eq hφ_nn hψ_eq hp hq (ηAddμUnit_pos (hμ i)) (ηAddμUnit_pos (hμ j)),
      PFN.coe_ηAddμUnit, PFN.coe_ηAddμUnit]
  have he₂_eq : ∀ i j,
      (strictGenInv hτ (ENNReal.ofReal p * τ (α i).μUnit +
        ENNReal.ofReal q * τ (α j).μUnit) : ℝ) = e₂ i j := fun i j ↦ by
    rw [realGen_pair hτ hφ_eq hφ_nn hψ_eq hp hq (μUnit_pos (hμ i)) (μUnit_pos (hμ j)),
      PFN.coe_μUnit, PFN.coe_μUnit]
  have he₃_eq : ∀ i j,
      (dualStrictGenInv hτ (ENNReal.ofReal p * dualStrictGen τ (α i).νUnit +
        ENNReal.ofReal q * dualStrictGen τ (α j).νUnit) : ℝ) = 1 - e₃ i j := fun i j ↦ by
    rw [realGen_dual_pair hτ hφ_eq hφ_nn hψ_eq hp hq (νUnit_lt_one (hμ i)) (νUnit_lt_one (hμ j)),
      PFN.coe_νUnit, PFN.coe_νUnit]
  have hpair_eq : ∀ i j,
      (pairOtimesEtaAddNuUnit hτ p q (α i) (α j) : ℝ) = e₁ i j - e₂ i j + 1 - e₃ i j :=
    fun i j ↦ by
      rw [coe_pairOtimesEtaAddNuUnit, he₁_eq, he₂_eq, he₃_eq]
      ring
  have hγμ_eq : (pfibmInnerGen hτ p q α).μ = μ₀ := by
    rw [pfibmInnerGen_μ, realGen_dual_sum (offDiagPairs n) hτ hφ_eq hφ_nn hψ_eq hc]
    · simp only [μ₀, he₂_eq]
    · intro x _
      exact (pairStrictGenInv_interior hτ (q := q) hp (μUnit_pos (hμ x.1))
        (μUnit_lt_one (hν x.1)) (μUnit_pos (hμ x.2))).2
  have hγν_eq : (pfibmInnerGen hτ p q α).ν = ν₀ := by
    rw [pfibmInnerGen_ν, realGen_sum (offDiagPairs n) hτ hφ_eq hφ_nn hψ_eq hc]
    · simp only [ν₀, he₃_eq]
    · intro x _
      exact (pairDualStrictGenInv_interior hτ (q := q) hp (νUnit_pos (hν x.1))
        (νUnit_lt_one (hμ x.1)) (νUnit_lt_one (hμ x.2))).1
  have hγη_eq : (pfibmInnerGen hτ p q α).η = η₀ := by
    rw [pfibmInnerGen_η, realGen_sum (offDiagPairs n) hτ hφ_eq hφ_nn hψ_eq hc,
      realGen_sum (offDiagPairs n) hτ hφ_eq hφ_nn hψ_eq hc]
    · simp only [η₀, ν₀, hpair_eq, he₃_eq]
    · intro x _
      exact (pairDualStrictGenInv_interior hτ (q := q) hp (νUnit_pos (hν x.1))
        (νUnit_lt_one (hμ x.1)) (νUnit_lt_one (hμ x.2))).1
    · intro x _
      exact (pairOtimesEtaAddNuUnit_interior hτ (q := q) hp (hμ x.1) (hν x.1) (hμ x.2)).1
  have hγ_bounds : 0 < μ₀ ∧ μ₀ < 1 ∧ 0 < η₀ + μ₀ ∧ η₀ + μ₀ < 1 ∧ 0 < ν₀ ∧ ν₀ < 1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← hγμ_eq, ← PFN.coe_μUnit]; exact hγ_int.1
    · rw [← hγμ_eq, ← PFN.coe_μUnit]; exact hγ_int.2.1
    · rw [← hγη_eq, ← hγμ_eq, ← PFN.coe_ηAddμUnit]; exact hγ_int.2.2.1
    · rw [← hγη_eq, ← hγμ_eq, ← PFN.coe_ηAddμUnit]; exact hγ_int.2.2.2.1
    · rw [← hγν_eq, ← PFN.coe_νUnit]; exact hγ_int.2.2.2.2.1
    · rw [← hγν_eq, ← PFN.coe_νUnit]; exact hγ_int.2.2.2.2.2
  have he_bounds : ∀ x ∈ offDiagPairs n,
      0 < e₁ x.1 x.2 ∧ e₁ x.1 x.2 < 1 ∧ 0 < e₂ x.1 x.2 ∧ e₂ x.1 x.2 < 1 ∧
      0 < e₃ x.1 x.2 ∧ e₃ x.1 x.2 < 1 ∧
      0 < e₁ x.1 x.2 - e₂ x.1 x.2 + 1 - e₃ x.1 x.2 ∧
      e₁ x.1 x.2 - e₂ x.1 x.2 + 1 - e₃ x.1 x.2 < 1 := by
    intro x _
    have h1 := pairStrictGenInv_interior hτ (q := q) hp (ηAddμUnit_pos (hμ x.1))
      (ηAddμUnit_lt_one (hν x.1)) (ηAddμUnit_pos (hμ x.2))
    have h2 := pairStrictGenInv_interior hτ (q := q) hp (μUnit_pos (hμ x.1))
      (μUnit_lt_one (hν x.1)) (μUnit_pos (hμ x.2))
    have h3 := pairDualStrictGenInv_interior hτ (q := q) hp (νUnit_pos (hν x.1))
      (νUnit_lt_one (hμ x.1)) (νUnit_lt_one (hμ x.2))
    have h4 := pairOtimesEtaAddNuUnit_interior hτ (q := q) hp (hμ x.1) (hν x.1) (hμ x.2)
    have h1a : 0 < e₁ x.1 x.2 := by rw [← he₁_eq]; exact h1.1
    have h1b : e₁ x.1 x.2 < 1 := by rw [← he₁_eq]; exact h1.2
    have h2a : 0 < e₂ x.1 x.2 := by rw [← he₂_eq]; exact h2.1
    have h2b : e₂ x.1 x.2 < 1 := by rw [← he₂_eq]; exact h2.2
    have h3a : 0 < e₃ x.1 x.2 := by
      have h3' : 1 - e₃ x.1 x.2 < 1 := by rw [← he₃_eq]; exact h3.2
      linarith
    have h3b : e₃ x.1 x.2 < 1 := by
      have h3' : 0 < 1 - e₃ x.1 x.2 := by rw [← he₃_eq]; exact h3.1
      linarith
    have h4a : 0 < e₁ x.1 x.2 - e₂ x.1 x.2 + 1 - e₃ x.1 x.2 := by
      rw [← hpair_eq]; exact h4.1
    have h4b : e₁ x.1 x.2 - e₂ x.1 x.2 + 1 - e₃ x.1 x.2 < 1 := by
      rw [← hpair_eq]; exact h4.2
    exact ⟨h1a, h1b, h2a, h2b, h3a, h3b, h4a, h4b⟩
  refine ⟨?_, ?_, ?_, hγ_bounds, he_bounds⟩
  · rw [pfibm_μ_eq hT hτ hg hn hp hq α,
      realGen_scale hτ hφ_eq hφ_nn hψ_eq hpq hγ_int.1, PFN.coe_μUnit, hγμ_eq]
  · rw [pfibm_η_eq hT hτ hg hn hp hq α,
      realGen_scale hτ hφ_eq hφ_nn hψ_eq hpq hγ_int.2.2.1,
      realGen_scale hτ hφ_eq hφ_nn hψ_eq hpq hγ_int.1,
      PFN.coe_ηAddμUnit, PFN.coe_μUnit, hγη_eq, hγμ_eq]
  · rw [pfibm_ν_eq hT hτ hg hn hp hq α,
      realGen_dual_scale hτ hφ_eq hφ_nn hψ_eq hpq hγ_int.2.2.2.2.2, PFN.coe_νUnit, hγν_eq]

/-! ### Private real exponential and logarithm helpers -/

private lemma exp_mul_log {a c : ℝ} (ha : 0 < a) :
    Real.exp (c * Real.log a) = a ^ c := by
  rw [Real.rpow_def_of_pos ha, mul_comm]

private lemma exp_lincomb_log {p q a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.exp (p * Real.log a + q * Real.log b) = a ^ p * b ^ q := by
  rw [Real.exp_add, exp_mul_log ha, exp_mul_log hb]

private lemma exp_mul_sum_log {ι : Type*} (s : Finset ι) {c : ℝ} {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 < f i) :
    Real.exp (c * ∑ i ∈ s, Real.log (f i)) = (∏ i ∈ s, f i) ^ c := by
  have hprod : 0 < ∏ i ∈ s, f i := Finset.prod_pos hf
  rw [← Real.log_prod (fun i hi ↦ (hf i hi).ne'), exp_mul_log hprod]

/-! ### Algebraic Product $T_{\mathrm{P}}$ -/

private lemma coe_strictGenInv_product_scale (c : ℝ) (hc : 0 < c) (x : unitInterval) :
    (strictGenInv isStrictGenerator_productGenerator
      (ENNReal.ofReal c * productGenerator x) : ℝ) = (x : ℝ) ^ c := by
  rcases eq_or_lt_of_le (unitInterval.nonneg x) with hx0 | hx
  · have hx' : x = 0 := Subtype.ext hx0.symm
    rw [hx', productGenerator_zero, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne',
      strictGenInv_top, Set.Icc.coe_zero, Real.zero_rpow hc.ne']
  · have hx_pos : (0 : ℝ) < (x : ℝ) := hx
    have hlog : 0 ≤ -Real.log (x : ℝ) := neg_nonneg.mpr (Real.log_nonpos hx_pos.le x.2.2)
    rw [productGenerator_of_pos hx, ← ENNReal.ofReal_mul hc.le,
      coe_strictGenInv_productGenerator_ofReal (mul_nonneg hc.le hlog),
      Real.rpow_def_of_pos hx_pos]
    congr 1
    ring

private lemma coe_dualStrictGenInv_product_scale (c : ℝ) (hc : 0 < c) (x : unitInterval) :
    (dualStrictGenInv isStrictGenerator_productGenerator
      (ENNReal.ofReal c * dualStrictGen productGenerator x) : ℝ) = 1 - (1 - (x : ℝ)) ^ c := by
  rw [dualStrictGenInv_def, dualStrictGen_def, unitInterval.coe_symm_eq,
    coe_strictGenInv_product_scale c hc (σ x), unitInterval.coe_symm_eq]

private lemma coe_strictGenInv_product_pair {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (x y : unitInterval) :
    (strictGenInv isStrictGenerator_productGenerator
      (ENNReal.ofReal p * productGenerator x + ENNReal.ofReal q * productGenerator y) : ℝ) =
      (x : ℝ) ^ p * (y : ℝ) ^ q := by
  rcases eq_or_lt_of_le (unitInterval.nonneg x) with hx0 | hx
  · have hx' : x = 0 := Subtype.ext hx0.symm
    rw [hx', productGenerator_zero, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hp).ne', top_add,
      strictGenInv_top, Set.Icc.coe_zero, Real.zero_rpow hp.ne', zero_mul]
  rcases eq_or_lt_of_le (unitInterval.nonneg y) with hy0 | hy
  · have hy' : y = 0 := Subtype.ext hy0.symm
    rw [hy', productGenerator_zero, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hq).ne', add_top,
      strictGenInv_top, Set.Icc.coe_zero, Real.zero_rpow hq.ne', mul_zero]
  have hx_pos : (0 : ℝ) < (x : ℝ) := hx
  have hy_pos : (0 : ℝ) < (y : ℝ) := hy
  have hrx : 0 ≤ -Real.log (x : ℝ) := neg_nonneg.mpr (Real.log_nonpos hx_pos.le x.2.2)
  have hry : 0 ≤ -Real.log (y : ℝ) := neg_nonneg.mpr (Real.log_nonpos hy_pos.le y.2.2)
  rw [productGenerator_of_pos hx, productGenerator_of_pos hy, ← ENNReal.ofReal_mul hp.le,
    ← ENNReal.ofReal_mul hq.le,
    ← ENNReal.ofReal_add (mul_nonneg hp.le hrx) (mul_nonneg hq.le hry),
    coe_strictGenInv_productGenerator_ofReal
      (add_nonneg (mul_nonneg hp.le hrx) (mul_nonneg hq.le hry)),
    Real.rpow_def_of_pos hx_pos, Real.rpow_def_of_pos hy_pos, ← Real.exp_add]
  congr 1
  ring

private lemma coe_dualStrictGenInv_product_pair {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (x y : unitInterval) :
    (dualStrictGenInv isStrictGenerator_productGenerator
      (ENNReal.ofReal p * dualStrictGen productGenerator x +
        ENNReal.ofReal q * dualStrictGen productGenerator y) : ℝ) =
      1 - (1 - (x : ℝ)) ^ p * (1 - (y : ℝ)) ^ q := by
  rw [dualStrictGenInv_def, dualStrictGen_def, dualStrictGen_def, unitInterval.coe_symm_eq,
    coe_strictGenInv_product_pair hp hq (σ x) (σ y), unitInterval.coe_symm_eq,
    unitInterval.coe_symm_eq]

private lemma coe_strictGenInv_product_sum {ι : Type*} (s : Finset ι) {c : ℝ} (hc : 0 < c)
    (f : ι → unitInterval) :
    (strictGenInv isStrictGenerator_productGenerator
      (ENNReal.ofReal c * ∑ i ∈ s, productGenerator (f i)) : ℝ) =
      (∏ i ∈ s, (f i : ℝ)) ^ c := by
  by_cases hzero : ∃ i ∈ s, f i = 0
  · obtain ⟨i₀, hi₀, hfi₀⟩ := hzero
    have hsum : (∑ i ∈ s, productGenerator (f i)) = ⊤ := by
      rw [← top_le_iff]
      calc (⊤ : ℝ≥0∞) = productGenerator (f i₀) := by rw [hfi₀, productGenerator_zero]
        _ ≤ ∑ i ∈ s, productGenerator (f i) :=
          Finset.single_le_sum (f := fun i ↦ productGenerator (f i)) (fun _ _ ↦ bot_le) hi₀
    have hprod : (∏ i ∈ s, (f i : ℝ)) = 0 :=
      Finset.prod_eq_zero hi₀ (by rw [hfi₀, Set.Icc.coe_zero])
    rw [hsum, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne', strictGenInv_top,
      Set.Icc.coe_zero, hprod, Real.zero_rpow hc.ne']
  · push Not at hzero
    have hpos : ∀ i ∈ s, 0 < f i := fun i hi ↦
      lt_of_le_of_ne (unitInterval.nonneg (f i)) (Ne.symm (hzero i hi))
    have hposR : ∀ i ∈ s, (0 : ℝ) < (f i : ℝ) := fun i hi ↦ hpos i hi
    have hnonneg : ∀ i ∈ s, 0 ≤ -Real.log (f i : ℝ) := fun i hi ↦
      neg_nonneg.mpr (Real.log_nonpos (hposR i hi).le (f i).2.2)
    have hsum : (∑ i ∈ s, productGenerator (f i)) =
        ENNReal.ofReal (∑ i ∈ s, -Real.log (f i : ℝ)) := by
      rw [ENNReal.ofReal_sum_of_nonneg hnonneg]
      exact Finset.sum_congr rfl fun i hi ↦ productGenerator_of_pos (hpos i hi)
    have hprod_pos : 0 < ∏ i ∈ s, (f i : ℝ) := Finset.prod_pos hposR
    rw [hsum, ← ENNReal.ofReal_mul hc.le,
      coe_strictGenInv_productGenerator_ofReal
        (mul_nonneg hc.le (Finset.sum_nonneg hnonneg)),
      Real.rpow_def_of_pos hprod_pos,
      Real.log_prod fun i hi ↦ (hposR i hi).ne']
    congr 1
    rw [Finset.sum_neg_distrib]
    ring

private lemma coe_dualStrictGenInv_product_sum {ι : Type*} (s : Finset ι) {c : ℝ} (hc : 0 < c)
    (f : ι → unitInterval) :
    (dualStrictGenInv isStrictGenerator_productGenerator
      (ENNReal.ofReal c * ∑ i ∈ s, dualStrictGen productGenerator (f i)) : ℝ) =
      1 - (∏ i ∈ s, (1 - (f i : ℝ))) ^ c := by
  rw [dualStrictGenInv_def, unitInterval.coe_symm_eq]
  simp_rw [dualStrictGen_def]
  rw [coe_strictGenInv_product_sum s hc (fun i ↦ σ (f i))]
  rfl

/-- Closed-form formula for the algebraic-product PFIBM operator $T = T_{\mathrm{P}}$ for all
$n \ge 2$, $p, q > 0$, and arbitrary input picture fuzzy numbers $\alpha_1, \dots, \alpha_n$,
using the mathematically consistent index pair $\mu_{\alpha_i}^p \mu_{\alpha_j}^q$ in every
off-diagonal product. -/
theorem pfibm_product_formula {n : ℕ} (hn : 2 ≤ n) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (α : Fin n → PFN) :
    (pfibm TNorm.product isStrict_product p q α).μ =
      (1 - (∏ x ∈ offDiagPairs n, (1 - (α x.1).μ ^ p * (α x.2).μ ^ q)) ^
        (1 / ((n : ℝ) * ((n : ℝ) - 1)))) ^ (1 / (p + q)) ∧
    (pfibm TNorm.product isStrict_product p q α).η =
      ((∏ x ∈ offDiagPairs n,
          (((α x.1).η + (α x.1).μ) ^ p * ((α x.2).η + (α x.2).μ) ^ q -
            (α x.1).μ ^ p * (α x.2).μ ^ q +
            1 - (1 - (α x.1).ν) ^ p * (1 - (α x.2).ν) ^ q)) ^
          (1 / ((n : ℝ) * ((n : ℝ) - 1))) -
        (∏ x ∈ offDiagPairs n, (1 - (1 - (α x.1).ν) ^ p * (1 - (α x.2).ν) ^ q)) ^
          (1 / ((n : ℝ) * ((n : ℝ) - 1))) +
        1 -
        (∏ x ∈ offDiagPairs n, (1 - (α x.1).μ ^ p * (α x.2).μ ^ q)) ^
          (1 / ((n : ℝ) * ((n : ℝ) - 1)))) ^ (1 / (p + q)) -
      (1 - (∏ x ∈ offDiagPairs n, (1 - (α x.1).μ ^ p * (α x.2).μ ^ q)) ^
        (1 / ((n : ℝ) * ((n : ℝ) - 1)))) ^ (1 / (p + q)) ∧
    (pfibm TNorm.product isStrict_product p q α).ν =
      1 - (1 - (∏ x ∈ offDiagPairs n, (1 - (1 - (α x.1).ν) ^ p * (1 - (α x.2).ν) ^ q)) ^
        (1 / ((n : ℝ) * ((n : ℝ) - 1)))) ^ (1 / (p + q)) := by
  have hc : 0 < 1 / ((n : ℝ) * ((n : ℝ) - 1)) := inv_denom_pos hn
  have hpq : 0 < 1 / (p + q) := one_div_pos.mpr (add_pos hp hq)
  have hτ := isStrictGenerator_productGenerator
  have hg := isAdditiveGenerator_product
  have hγμ : (pfibmInnerGen hτ p q α).μ =
      1 - (∏ x ∈ offDiagPairs n, (1 - (α x.1).μ ^ p * (α x.2).μ ^ q)) ^
        (1 / ((n : ℝ) * ((n : ℝ) - 1))) := by
    rw [pfibmInnerGen_μ, coe_dualStrictGenInv_product_sum (offDiagPairs n) hc]
    congr 2
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    rw [coe_strictGenInv_product_pair hp hq, PFN.coe_μUnit, PFN.coe_μUnit]
  have hγν : (pfibmInnerGen hτ p q α).ν =
      (∏ x ∈ offDiagPairs n, (1 - (1 - (α x.1).ν) ^ p * (1 - (α x.2).ν) ^ q)) ^
        (1 / ((n : ℝ) * ((n : ℝ) - 1))) := by
    rw [pfibmInnerGen_ν, coe_strictGenInv_product_sum (offDiagPairs n) hc]
    congr 1
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    rw [coe_dualStrictGenInv_product_pair hp hq, PFN.coe_νUnit, PFN.coe_νUnit]
  have hγη : (pfibmInnerGen hτ p q α).η =
      (∏ x ∈ offDiagPairs n,
          (((α x.1).η + (α x.1).μ) ^ p * ((α x.2).η + (α x.2).μ) ^ q -
            (α x.1).μ ^ p * (α x.2).μ ^ q +
            1 - (1 - (α x.1).ν) ^ p * (1 - (α x.2).ν) ^ q)) ^
          (1 / ((n : ℝ) * ((n : ℝ) - 1))) -
      (∏ x ∈ offDiagPairs n, (1 - (1 - (α x.1).ν) ^ p * (1 - (α x.2).ν) ^ q)) ^
        (1 / ((n : ℝ) * ((n : ℝ) - 1))) := by
    rw [pfibmInnerGen_η, coe_strictGenInv_product_sum (offDiagPairs n) hc,
      coe_strictGenInv_product_sum (offDiagPairs n) hc]
    congr 1
    · congr 1
      refine Finset.prod_congr rfl fun x _ ↦ ?_
      rw [coe_pairOtimesEtaAddNuUnit, coe_strictGenInv_product_pair hp hq,
        coe_strictGenInv_product_pair hp hq, coe_dualStrictGenInv_product_pair hp hq,
        PFN.coe_ηAddμUnit, PFN.coe_ηAddμUnit, PFN.coe_μUnit, PFN.coe_μUnit,
        PFN.coe_νUnit, PFN.coe_νUnit]
      ring
    · congr 1
      refine Finset.prod_congr rfl fun x _ ↦ ?_
      rw [coe_dualStrictGenInv_product_pair hp hq, PFN.coe_νUnit, PFN.coe_νUnit]
  refine ⟨?_, ?_, ?_⟩
  · rw [pfibm_μ_eq isStrict_product hτ hg hn hp hq α, coe_strictGenInv_product_scale _ hpq,
      PFN.coe_μUnit, hγμ]
  · rw [pfibm_η_eq isStrict_product hτ hg hn hp hq α, coe_strictGenInv_product_scale _ hpq,
      coe_strictGenInv_product_scale _ hpq, PFN.coe_ηAddμUnit, PFN.coe_μUnit, hγη, hγμ]
    ring_nf
  · rw [pfibm_ν_eq isStrict_product hτ hg hn hp hq α, coe_dualStrictGenInv_product_scale _ hpq,
      PFN.coe_νUnit, hγν]

/-- Intuitionistic fuzzy specialization of the algebraic-product PFIBM operator when
$\eta_{\alpha_i} = 0$ for all $i$. -/
theorem pfibm_product_formula_of_eta_zero {n : ℕ} (hn : 2 ≤ n) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {α : Fin n → PFN} (hη : ∀ i, (α i).η = 0) :
    (pfibm TNorm.product isStrict_product p q α).μ =
      (1 - (∏ x ∈ offDiagPairs n, (1 - (α x.1).μ ^ p * (α x.2).μ ^ q)) ^
        (1 / ((n : ℝ) * ((n : ℝ) - 1)))) ^ (1 / (p + q)) ∧
    (pfibm TNorm.product isStrict_product p q α).η = 0 ∧
    (pfibm TNorm.product isStrict_product p q α).ν =
      1 - (1 - (∏ x ∈ offDiagPairs n, (1 - (1 - (α x.1).ν) ^ p * (1 - (α x.2).ν) ^ q)) ^
        (1 / ((n : ℝ) * ((n : ℝ) - 1)))) ^ (1 / (p + q)) := by
  obtain ⟨hμ, _, hν⟩ := pfibm_product_formula hn hp hq α
  exact ⟨hμ, pfibm_eta_zero TNorm.product isStrict_product hn hp hq hη, hν⟩

/-! ### Schweizer--Sklar $T_\gamma^{\mathrm{SS}}$ ($\gamma < 0$) -/

private lemma schweizerSklar_phi_nonneg {γ x : ℝ} (hγ : γ < 0) (hx0 : 0 < x) (hx1 : x ≤ 1) :
    0 ≤ (1 - x ^ γ) / γ :=
  div_nonneg_of_nonpos
    (sub_nonpos.mpr (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx0 hx1 hγ.le)) hγ.le

private lemma schweizerSklar_scale_arg {γ c x : ℝ} (hγ : γ ≠ 0) :
    1 - γ * (c * ((1 - x ^ γ) / γ)) = 1 - c * (1 - x ^ γ) := by
  field_simp

private lemma schweizerSklar_pair_arg {γ p q x y : ℝ} (hγ : γ ≠ 0) :
    1 - γ * (p * ((1 - x ^ γ) / γ) + q * ((1 - y ^ γ) / γ)) =
      1 - p * (1 - x ^ γ) - q * (1 - y ^ γ) := by
  field_simp
  ring

private lemma schweizerSklar_avg_arg {n : ℕ} (hn : 2 ≤ n) {γ : ℝ} (hγ : γ ≠ 0)
    (f : Fin n × Fin n → ℝ) :
    1 - γ * ((1 / ((n : ℝ) * ((n : ℝ) - 1))) *
        ∑ x ∈ offDiagPairs n, (1 - (f x) ^ γ) / γ) =
      (1 / ((n : ℝ) * ((n : ℝ) - 1))) * ∑ x ∈ offDiagPairs n, (f x) ^ γ := by
  have hd : (n : ℝ) * ((n : ℝ) - 1) ≠ 0 := (denom_pos hn).ne'
  have hsum : (∑ x ∈ offDiagPairs n, (1 - (f x) ^ γ) / γ) =
      ((n : ℝ) * ((n : ℝ) - 1) - ∑ x ∈ offDiagPairs n, (f x) ^ γ) / γ := by
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      cast_card_offDiagPairs (by omega : 1 ≤ n)]
  rw [hsum]
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  field_simp [hγ, hd, hn0, hn1]
  ring

/-- Closed-form formula for the Schweizer--Sklar PFIBM operator $T = T_\gamma^{\mathrm{SS}}$
($\gamma < 0$) for $n \ge 2$, $p, q > 0$, and interior picture fuzzy inputs
($\mu_{\alpha_i} > 0$, $\nu_{\alpha_i} > 0$). -/
theorem pfibm_schweizerSklar_formula {γ : ℝ} (hγ : γ < 0) {n : ℕ} (hn : 2 ≤ n) {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) {α : Fin n → PFN}
    (hμ : ∀ i, 0 < (α i).μ) (hν : ∀ i, 0 < (α i).ν) :
    let μ : ℝ :=
      1 - ((1 / ((n : ℝ) * ((n : ℝ) - 1))) * ∑ x ∈ offDiagPairs n,
        (1 - (1 - p * (1 - (α x.1).μ ^ γ) -
          q * (1 - (α x.2).μ ^ γ)) ^ (1 / γ)) ^ γ) ^ (1 / γ)
    let η : ℝ :=
      ((1 / ((n : ℝ) * ((n : ℝ) - 1))) * ∑ x ∈ offDiagPairs n,
          ((1 - p * (1 - ((α x.1).η + (α x.1).μ) ^ γ) -
              q * (1 - ((α x.2).η + (α x.2).μ) ^ γ)) ^ (1 / γ) -
            (1 - p * (1 - (α x.1).μ ^ γ) - q * (1 - (α x.2).μ ^ γ)) ^ (1 / γ) +
            1 -
            (1 - p * (1 - (1 - (α x.1).ν) ^ γ) -
              q * (1 - (1 - (α x.2).ν) ^ γ)) ^ (1 / γ)) ^ γ) ^ (1 / γ) -
        ((1 / ((n : ℝ) * ((n : ℝ) - 1))) * ∑ x ∈ offDiagPairs n,
          (1 - (1 - p * (1 - (1 - (α x.1).ν) ^ γ) -
            q * (1 - (1 - (α x.2).ν) ^ γ)) ^ (1 / γ)) ^ γ) ^ (1 / γ)
    let ν : ℝ :=
      ((1 / ((n : ℝ) * ((n : ℝ) - 1))) * ∑ x ∈ offDiagPairs n,
        (1 - (1 - p * (1 - (1 - (α x.1).ν) ^ γ) -
          q * (1 - (1 - (α x.2).ν) ^ γ)) ^ (1 / γ)) ^ γ) ^ (1 / γ)
    (pfibm (TNorm.schweizerSklar γ hγ) (isStrict_schweizerSklar hγ) p q α).μ =
      (1 - (1 / (p + q)) * (1 - μ ^ γ)) ^ (1 / γ) ∧
    (pfibm (TNorm.schweizerSklar γ hγ) (isStrict_schweizerSklar hγ) p q α).η =
      (1 - (1 / (p + q)) * (1 - (η + μ) ^ γ)) ^ (1 / γ) -
        (1 - (1 / (p + q)) * (1 - μ ^ γ)) ^ (1 / γ) ∧
    (pfibm (TNorm.schweizerSklar γ hγ) (isStrict_schweizerSklar hγ) p q α).ν =
      1 - (1 - (1 / (p + q)) * (1 - (1 - ν) ^ γ)) ^ (1 / γ) := by
  intro μ η ν
  have hγne : γ ≠ 0 := hγ.ne
  obtain ⟨hμ_eq, hη_eq, hν_eq, _, _⟩ := pfibm_realGen_formula
    (isStrict_schweizerSklar hγ) (isStrictGenerator_schweizerSklarGenerator hγ)
    (isAdditiveGenerator_schweizerSklar hγ)
    (fun hx ↦ schweizerSklarGenerator_of_pos γ hx)
    (fun hx0 hx1 ↦ schweizerSklar_phi_nonneg hγ hx0 hx1)
    (fun hr ↦ coe_strictGenInv_schweizerSklarGenerator_ofReal hγ hr)
    hn hp hq hμ hν
  dsimp only at hμ_eq hη_eq hν_eq
  simp only [schweizerSklar_scale_arg hγne, schweizerSklar_pair_arg hγne,
    schweizerSklar_avg_arg hn hγne] at hμ_eq hη_eq hν_eq
  exact ⟨hμ_eq, hη_eq, hν_eq⟩

/-! ### Parametric Hamacher $T_\gamma^{\mathrm{H}}$ ($\gamma > 0$) -/

private lemma one_le_hamacher_arg {γ x : ℝ} (hγ : 0 < γ) (hx0 : 0 < x) (hx1 : x ≤ 1) :
    1 ≤ γ / x + 1 - γ := by
  have hge : γ ≤ γ / x := (le_div_iff₀ hx0).mpr (mul_le_of_le_one_right hγ.le hx1)
  linarith

private lemma one_lt_hamacher_arg {γ x : ℝ} (hγ : 0 < γ) (hx0 : 0 < x) (hx1 : x < 1) :
    1 < γ / x + 1 - γ := by
  have hgt : γ < γ / x := (lt_div_iff₀ hx0).mpr (mul_lt_of_lt_one_right hγ hx1)
  linarith

private lemma hamacher_phi_nonneg {γ x : ℝ} (hγ : 0 < γ) (hx0 : 0 < x) (hx1 : x ≤ 1) :
    0 ≤ Real.log (γ / x + 1 - γ) :=
  Real.log_nonneg (one_le_hamacher_arg hγ hx0 hx1)

private lemma hamacher_dual_rewrite {γ E : ℝ} (hγ : 0 < γ) (hE : γ < E) :
    γ / (1 - γ / E) + 1 - γ = γ ^ 2 / (E - γ) + 1 := by
  have hE0 : E ≠ 0 := (lt_trans hγ hE).ne'
  have hsub : E - γ ≠ 0 := sub_ne_zero.mpr hE.ne'
  have hden : 1 - γ / E ≠ 0 := by
    rw [sub_ne_zero]
    exact (div_lt_one (lt_trans hγ hE)).mpr hE |>.ne'
  field_simp
  ring

/-- Closed-form formula for the parametric Hamacher PFIBM operator $T = T_\gamma^{\mathrm{H}}$
($\gamma > 0$) for $n \ge 2$, $p, q > 0$, and interior picture fuzzy inputs
($\mu_{\alpha_i} > 0$, $\nu_{\alpha_i} > 0$). -/
theorem pfibm_hamacherParam_formula {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : 2 ≤ n) {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) {α : Fin n → PFN}
    (hμ : ∀ i, 0 < (α i).μ) (hν : ∀ i, 0 < (α i).ν) :
    let η₁ : Fin n → Fin n → ℝ := fun i j ↦
      (γ / ((α i).η + (α i).μ) + 1 - γ) ^ p *
        (γ / ((α j).η + (α j).μ) + 1 - γ) ^ q + γ - 1
    let η₂ : Fin n → Fin n → ℝ := fun i j ↦
      (γ / (α i).μ + 1 - γ) ^ p * (γ / (α j).μ + 1 - γ) ^ q + γ - 1
    let η₃ : Fin n → Fin n → ℝ := fun i j ↦
      (γ / (1 - (α i).ν) + 1 - γ) ^ p * (γ / (1 - (α j).ν) + 1 - γ) ^ q + γ - 1
    let μ : ℝ :=
      1 - γ / ((∏ x ∈ offDiagPairs n, (γ ^ 2 / (η₂ x.1 x.2 - γ) + 1)) ^
        (1 / ((n : ℝ) * ((n : ℝ) - 1))) + γ - 1)
    let η : ℝ :=
      γ / ((∏ x ∈ offDiagPairs n,
          (γ / (γ / η₁ x.1 x.2 - γ / η₂ x.1 x.2 + 1 - γ / η₃ x.1 x.2) + 1 - γ)) ^
            (1 / ((n : ℝ) * ((n : ℝ) - 1))) + γ - 1) -
        γ / ((∏ x ∈ offDiagPairs n, (γ ^ 2 / (η₃ x.1 x.2 - γ) + 1)) ^
          (1 / ((n : ℝ) * ((n : ℝ) - 1))) + γ - 1)
    let ν : ℝ :=
      γ / ((∏ x ∈ offDiagPairs n, (γ ^ 2 / (η₃ x.1 x.2 - γ) + 1)) ^
        (1 / ((n : ℝ) * ((n : ℝ) - 1))) + γ - 1)
    (pfibm (TNorm.hamacherParam γ hγ) (isStrict_hamacherParam hγ) p q α).μ =
      γ / ((γ / μ + 1 - γ) ^ (1 / (p + q)) + γ - 1) ∧
    (pfibm (TNorm.hamacherParam γ hγ) (isStrict_hamacherParam hγ) p q α).η =
      γ / ((γ / (η + μ) + 1 - γ) ^ (1 / (p + q)) + γ - 1) -
        γ / ((γ / μ + 1 - γ) ^ (1 / (p + q)) + γ - 1) ∧
    (pfibm (TNorm.hamacherParam γ hγ) (isStrict_hamacherParam hγ) p q α).ν =
      1 - γ / ((γ / (1 - ν) + 1 - γ) ^ (1 / (p + q)) + γ - 1) := by
  intro η₁ η₂ η₃ μ η ν
  obtain ⟨hμ_eq, hη_eq, hν_eq, hγb, heb⟩ := pfibm_realGen_formula
    (isStrict_hamacherParam hγ) (isStrictGenerator_hamacherParamGenerator hγ)
    (isAdditiveGenerator_hamacherParam hγ)
    (fun hx ↦ hamacherParamGenerator_of_pos γ hx)
    (fun hx0 hx1 ↦ hamacher_phi_nonneg hγ hx0 hx1)
    (fun hr ↦ coe_strictGenInv_hamacherParamGenerator_ofReal hγ hr)
    hn hp hq hμ hν
  dsimp only at hμ_eq hη_eq hν_eq hγb heb
  have ha₁ : ∀ i, 1 < γ / ((α i).η + (α i).μ) + 1 - γ := fun i ↦
    one_lt_hamacher_arg hγ (by linarith [hμ i, (α i).η_nonneg])
      (by linarith [hν i, (α i).sum_le_one])
  have ha₂ : ∀ i, 1 < γ / (α i).μ + 1 - γ := fun i ↦
    one_lt_hamacher_arg hγ (hμ i) (by linarith [hν i, (α i).η_nonneg, (α i).sum_le_one])
  have ha₃ : ∀ i, 1 < γ / (1 - (α i).ν) + 1 - γ := fun i ↦
    one_lt_hamacher_arg hγ (by linarith [hμ i, (α i).η_nonneg, (α i).sum_le_one])
      (by linarith [hν i])
  have hpair₁ : ∀ i j,
      Real.exp (p * Real.log (γ / ((α i).η + (α i).μ) + 1 - γ) +
        q * Real.log (γ / ((α j).η + (α j).μ) + 1 - γ)) + γ - 1 = η₁ i j := fun i j ↦ by
    rw [exp_lincomb_log (lt_trans zero_lt_one (ha₁ i)) (lt_trans zero_lt_one (ha₁ j))]
  have hpair₂ : ∀ i j,
      Real.exp (p * Real.log (γ / (α i).μ + 1 - γ) +
        q * Real.log (γ / (α j).μ + 1 - γ)) + γ - 1 = η₂ i j := fun i j ↦ by
    rw [exp_lincomb_log (lt_trans zero_lt_one (ha₂ i)) (lt_trans zero_lt_one (ha₂ j))]
  have hpair₃ : ∀ i j,
      Real.exp (p * Real.log (γ / (1 - (α i).ν) + 1 - γ) +
        q * Real.log (γ / (1 - (α j).ν) + 1 - γ)) + γ - 1 = η₃ i j := fun i j ↦ by
    rw [exp_lincomb_log (lt_trans zero_lt_one (ha₃ i)) (lt_trans zero_lt_one (ha₃ j))]
  have hη₂_gt : ∀ i j, γ < η₂ i j := fun i j ↦ by
    have h1 : 1 < (γ / (α i).μ + 1 - γ) ^ p := Real.one_lt_rpow (ha₂ i) hp
    have h2 : 1 < (γ / (α j).μ + 1 - γ) ^ q := Real.one_lt_rpow (ha₂ j) hq
    have hmul : 1 < (γ / (α i).μ + 1 - γ) ^ p * (γ / (α j).μ + 1 - γ) ^ q :=
      one_lt_mul_of_lt_of_le h1 h2.le
    dsimp [η₂]; linarith
  have hη₃_gt : ∀ i j, γ < η₃ i j := fun i j ↦ by
    have h1 : 1 < (γ / (1 - (α i).ν) + 1 - γ) ^ p := Real.one_lt_rpow (ha₃ i) hp
    have h2 : 1 < (γ / (1 - (α j).ν) + 1 - γ) ^ q := Real.one_lt_rpow (ha₃ j) hq
    have hmul : 1 < (γ / (1 - (α i).ν) + 1 - γ) ^ p * (γ / (1 - (α j).ν) + 1 - γ) ^ q :=
      one_lt_mul_of_lt_of_le h1 h2.le
    dsimp [η₃]; linarith
  simp only [hpair₁, hpair₂, hpair₃] at hμ_eq hη_eq hν_eq hγb heb
  have hsum_μ :
      Real.exp ((1 / ((n : ℝ) * ((n : ℝ) - 1))) *
        ∑ x ∈ offDiagPairs n, Real.log (γ / (1 - γ / η₂ x.1 x.2) + 1 - γ)) =
      (∏ x ∈ offDiagPairs n, (γ ^ 2 / (η₂ x.1 x.2 - γ) + 1)) ^
        (1 / ((n : ℝ) * ((n : ℝ) - 1))) := by
    rw [exp_mul_sum_log]
    · congr 1
      exact Finset.prod_congr rfl fun x _ ↦ hamacher_dual_rewrite hγ (hη₂_gt x.1 x.2)
    · intro x _
      rw [hamacher_dual_rewrite hγ (hη₂_gt x.1 x.2)]
      have hpos : 0 < γ ^ 2 / (η₂ x.1 x.2 - γ) :=
        div_pos (sq_pos_of_pos hγ) (sub_pos.mpr (hη₂_gt x.1 x.2))
      linarith
  have hsum_ν :
      Real.exp ((1 / ((n : ℝ) * ((n : ℝ) - 1))) *
        ∑ x ∈ offDiagPairs n, Real.log (γ / (1 - γ / η₃ x.1 x.2) + 1 - γ)) =
      (∏ x ∈ offDiagPairs n, (γ ^ 2 / (η₃ x.1 x.2 - γ) + 1)) ^
        (1 / ((n : ℝ) * ((n : ℝ) - 1))) := by
    rw [exp_mul_sum_log]
    · congr 1
      exact Finset.prod_congr rfl fun x _ ↦ hamacher_dual_rewrite hγ (hη₃_gt x.1 x.2)
    · intro x _
      rw [hamacher_dual_rewrite hγ (hη₃_gt x.1 x.2)]
      have hpos : 0 < γ ^ 2 / (η₃ x.1 x.2 - γ) :=
        div_pos (sq_pos_of_pos hγ) (sub_pos.mpr (hη₃_gt x.1 x.2))
      linarith
  have hsum_η :
      Real.exp ((1 / ((n : ℝ) * ((n : ℝ) - 1))) *
        ∑ x ∈ offDiagPairs n,
          Real.log (γ / (γ / η₁ x.1 x.2 - γ / η₂ x.1 x.2 + 1 - γ / η₃ x.1 x.2) + 1 - γ)) =
      (∏ x ∈ offDiagPairs n,
        (γ / (γ / η₁ x.1 x.2 - γ / η₂ x.1 x.2 + 1 - γ / η₃ x.1 x.2) + 1 - γ)) ^
        (1 / ((n : ℝ) * ((n : ℝ) - 1))) := by
    refine exp_mul_sum_log (offDiagPairs n) fun x hx ↦ ?_
    have h4 := (heb x hx).2.2.2.2.2.2
    exact lt_of_lt_of_le zero_lt_one (one_le_hamacher_arg hγ h4.1 h4.2.le)
  simp only [hsum_μ, hsum_ν, hsum_η] at hμ_eq hη_eq hν_eq hγb
  have harg_μ : 0 < γ / μ + 1 - γ :=
    lt_of_lt_of_le zero_lt_one (one_le_hamacher_arg hγ hγb.1 hγb.2.1.le)
  have harg_ημ : 0 < γ / (η + μ) + 1 - γ :=
    lt_of_lt_of_le zero_lt_one (one_le_hamacher_arg hγ hγb.2.2.1 hγb.2.2.2.1.le)
  have harg_ν : 0 < γ / (1 - ν) + 1 - γ :=
    lt_of_lt_of_le zero_lt_one (one_le_hamacher_arg hγ (sub_pos.mpr hγb.2.2.2.2.2) (by linarith))
  rw [exp_mul_log harg_μ] at hμ_eq hη_eq
  rw [exp_mul_log harg_ημ] at hη_eq
  rw [exp_mul_log harg_ν] at hν_eq
  exact ⟨hμ_eq, hη_eq, hν_eq⟩

/-! ### Frank $T_\gamma^{\mathrm{F}}$ ($\gamma > 0$, $\gamma \ne 1$) -/

private lemma one_le_frank_arg {γ x : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≠ 1) (hx0 : 0 < x)
    (hx1 : x ≤ 1) : 1 ≤ (γ - 1) / (γ ^ x - 1) := by
  rcases lt_or_gt_of_ne hγ1 with hlt | hgt
  · have h1 : γ ^ x < 1 := Real.rpow_lt_one hγ0.le hlt hx0
    have h2 : γ ≤ γ ^ x := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hγ0 hlt.le hx1
    rw [← neg_sub 1 γ, ← neg_sub 1 (γ ^ x), neg_div_neg_eq]
    exact (one_le_div (sub_pos.mpr h1)).mpr (by linarith)
  · have h1 : 1 < γ ^ x := Real.one_lt_rpow hgt hx0
    have h2 : γ ^ x ≤ γ := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hgt.le hx1
    exact (one_le_div (sub_pos.mpr h1)).mpr (by linarith)

private lemma frank_phi_nonneg {γ x : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≠ 1) (hx0 : 0 < x)
    (hx1 : x ≤ 1) : 0 ≤ Real.log ((γ - 1) / (γ ^ x - 1)) :=
  Real.log_nonneg (one_le_frank_arg hγ0 hγ1 hx0 hx1)

/-- Closed-form formula for the Frank PFIBM operator $T = T_\gamma^{\mathrm{F}}$
($\gamma > 0$, $\gamma \ne 1$) for $n \ge 2$, $p, q > 0$, and interior picture fuzzy inputs
($\mu_{\alpha_i} > 0$, $\nu_{\alpha_i} > 0$). -/
theorem pfibm_frank_formula {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≠ 1) {n : ℕ} (hn : 2 ≤ n) {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) {α : Fin n → PFN}
    (hμ : ∀ i, 0 < (α i).μ) (hν : ∀ i, 0 < (α i).ν) :
    let η₁ : Fin n → Fin n → ℝ := fun i j ↦
      Real.logb γ ((γ - 1) /
        (((γ - 1) / (γ ^ ((α i).η + (α i).μ) - 1)) ^ p *
          ((γ - 1) / (γ ^ ((α j).η + (α j).μ) - 1)) ^ q) + 1)
    let η₂ : Fin n → Fin n → ℝ := fun i j ↦
      Real.logb γ ((γ - 1) /
        (((γ - 1) / (γ ^ (α i).μ - 1)) ^ p * ((γ - 1) / (γ ^ (α j).μ - 1)) ^ q) + 1)
    let η₃ : Fin n → Fin n → ℝ := fun i j ↦
      Real.logb γ ((γ - 1) /
        (((γ - 1) / (γ ^ (1 - (α i).ν) - 1)) ^ p *
          ((γ - 1) / (γ ^ (1 - (α j).ν) - 1)) ^ q) + 1)
    let η₀ : ℝ :=
      (∏ x ∈ offDiagPairs n,
        ((γ - 1) / (γ ^ (η₁ x.1 x.2 - η₂ x.1 x.2 + 1 - η₃ x.1 x.2) - 1))) ^
          (1 / ((n : ℝ) * ((n : ℝ) - 1)))
    let μ : ℝ :=
      1 - Real.logb γ ((γ - 1) /
        ((∏ x ∈ offDiagPairs n, ((γ - 1) / (γ ^ (1 - η₂ x.1 x.2) - 1))) ^
          (1 / ((n : ℝ) * ((n : ℝ) - 1)))) + 1)
    let η : ℝ :=
      Real.logb γ ((γ - 1) / η₀ + 1) -
      Real.logb γ ((γ - 1) /
        ((∏ x ∈ offDiagPairs n, ((γ - 1) / (γ ^ (1 - η₃ x.1 x.2) - 1))) ^
          (1 / ((n : ℝ) * ((n : ℝ) - 1)))) + 1)
    let ν : ℝ :=
      Real.logb γ ((γ - 1) /
        ((∏ x ∈ offDiagPairs n, ((γ - 1) / (γ ^ (1 - η₃ x.1 x.2) - 1))) ^
          (1 / ((n : ℝ) * ((n : ℝ) - 1)))) + 1)
    (pfibm (TNorm.frank γ hγ0 hγ1) (isStrict_frank hγ0 hγ1) p q α).μ =
      Real.logb γ ((γ - 1) / (((γ - 1) / (γ ^ μ - 1)) ^ (1 / (p + q))) + 1) ∧
    (pfibm (TNorm.frank γ hγ0 hγ1) (isStrict_frank hγ0 hγ1) p q α).η =
      Real.logb γ ((γ - 1) / (((γ - 1) / (γ ^ (η + μ) - 1)) ^ (1 / (p + q))) + 1) -
        Real.logb γ ((γ - 1) / (((γ - 1) / (γ ^ μ - 1)) ^ (1 / (p + q))) + 1) ∧
    (pfibm (TNorm.frank γ hγ0 hγ1) (isStrict_frank hγ0 hγ1) p q α).ν =
      1 - Real.logb γ ((γ - 1) / (((γ - 1) / (γ ^ (1 - ν) - 1)) ^ (1 / (p + q))) + 1) := by
  intro η₁ η₂ η₃ η₀ μ η ν
  obtain ⟨hμ_eq, hη_eq, hν_eq, hγb, heb⟩ := pfibm_realGen_formula
    (isStrict_frank hγ0 hγ1) (isStrictGenerator_frankGenerator hγ0 hγ1)
    (isAdditiveGenerator_frank hγ0 hγ1)
    (fun hx ↦ frankGenerator_of_pos γ hx)
    (fun hx0 hx1 ↦ frank_phi_nonneg hγ0 hγ1 hx0 hx1)
    (fun hr ↦ coe_strictGenInv_frankGenerator_ofReal hγ0 hγ1 hr)
    hn hp hq hμ hν
  dsimp only at hμ_eq hη_eq hν_eq hγb heb
  have hf_pos : ∀ {x : ℝ}, 0 < x → x ≤ 1 → 0 < (γ - 1) / (γ ^ x - 1) := fun hx0 hx1 ↦
    lt_of_lt_of_le zero_lt_one (one_le_frank_arg hγ0 hγ1 hx0 hx1)
  have hpair₁ : ∀ i j,
      Real.exp (p * Real.log ((γ - 1) / (γ ^ ((α i).η + (α i).μ) - 1)) +
        q * Real.log ((γ - 1) / (γ ^ ((α j).η + (α j).μ) - 1))) =
      ((γ - 1) / (γ ^ ((α i).η + (α i).μ) - 1)) ^ p *
        ((γ - 1) / (γ ^ ((α j).η + (α j).μ) - 1)) ^ q := fun i j ↦
    exp_lincomb_log
      (hf_pos (by linarith [hμ i, (α i).η_nonneg]) (by linarith [hν i, (α i).sum_le_one]))
      (hf_pos (by linarith [hμ j, (α j).η_nonneg]) (by linarith [hν j, (α j).sum_le_one]))
  have hpair₂ : ∀ i j,
      Real.exp (p * Real.log ((γ - 1) / (γ ^ (α i).μ - 1)) +
        q * Real.log ((γ - 1) / (γ ^ (α j).μ - 1))) =
      ((γ - 1) / (γ ^ (α i).μ - 1)) ^ p * ((γ - 1) / (γ ^ (α j).μ - 1)) ^ q := fun i j ↦
    exp_lincomb_log
      (hf_pos (hμ i) (by linarith [hν i, (α i).η_nonneg, (α i).sum_le_one]))
      (hf_pos (hμ j) (by linarith [hν j, (α j).η_nonneg, (α j).sum_le_one]))
  have hpair₃ : ∀ i j,
      Real.exp (p * Real.log ((γ - 1) / (γ ^ (1 - (α i).ν) - 1)) +
        q * Real.log ((γ - 1) / (γ ^ (1 - (α j).ν) - 1))) =
      ((γ - 1) / (γ ^ (1 - (α i).ν) - 1)) ^ p *
        ((γ - 1) / (γ ^ (1 - (α j).ν) - 1)) ^ q := fun i j ↦
    exp_lincomb_log
      (hf_pos (by linarith [hμ i, (α i).η_nonneg, (α i).sum_le_one]) (by linarith [hν i]))
      (hf_pos (by linarith [hμ j, (α j).η_nonneg, (α j).sum_le_one]) (by linarith [hν j]))
  simp only [hpair₁, hpair₂, hpair₃] at hμ_eq hη_eq hν_eq hγb heb
  have hsum_μ :
      Real.exp ((1 / ((n : ℝ) * ((n : ℝ) - 1))) *
        ∑ x ∈ offDiagPairs n, Real.log ((γ - 1) / (γ ^ (1 - η₂ x.1 x.2) - 1))) =
      (∏ x ∈ offDiagPairs n, ((γ - 1) / (γ ^ (1 - η₂ x.1 x.2) - 1))) ^
        (1 / ((n : ℝ) * ((n : ℝ) - 1))) := by
    refine exp_mul_sum_log (offDiagPairs n) fun x hx ↦ ?_
    have h2 := (heb x hx).2.2
    exact hf_pos (sub_pos.mpr h2.2.1) (by linarith [h2.1])
  have hsum_ν :
      Real.exp ((1 / ((n : ℝ) * ((n : ℝ) - 1))) *
        ∑ x ∈ offDiagPairs n, Real.log ((γ - 1) / (γ ^ (1 - η₃ x.1 x.2) - 1))) =
      (∏ x ∈ offDiagPairs n, ((γ - 1) / (γ ^ (1 - η₃ x.1 x.2) - 1))) ^
        (1 / ((n : ℝ) * ((n : ℝ) - 1))) := by
    refine exp_mul_sum_log (offDiagPairs n) fun x hx ↦ ?_
    have h3 := (heb x hx).2.2.2.2
    exact hf_pos (sub_pos.mpr h3.2.1) (by linarith [h3.1])
  have hsum_η :
      Real.exp ((1 / ((n : ℝ) * ((n : ℝ) - 1))) *
        ∑ x ∈ offDiagPairs n,
          Real.log ((γ - 1) / (γ ^ (η₁ x.1 x.2 - η₂ x.1 x.2 + 1 - η₃ x.1 x.2) - 1))) = η₀ := by
    refine exp_mul_sum_log (offDiagPairs n) fun x hx ↦ ?_
    have h4 := (heb x hx).2.2.2.2.2.2
    exact hf_pos h4.1 h4.2.le
  rw [hsum_μ] at hμ_eq hη_eq hγb
  rw [hsum_ν] at hη_eq hν_eq hγb
  rw [hsum_η] at hη_eq hγb
  rw [exp_mul_log (hf_pos hγb.1 hγb.2.1.le)] at hμ_eq hη_eq
  rw [exp_mul_log (hf_pos hγb.2.2.1 hγb.2.2.2.1.le)] at hη_eq
  rw [exp_mul_log (hf_pos (sub_pos.mpr hγb.2.2.2.2.2) (by linarith [hγb.2.2.2.2.1]))] at hν_eq
  exact ⟨hμ_eq, hη_eq, hν_eq⟩

/-! ### Dombi $T_\gamma^{\mathrm{D}}$ ($\gamma > 0$) -/

private lemma dombi_phi_nonneg {γ x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    0 ≤ ((1 - x) / x) ^ γ :=
  Real.rpow_nonneg (div_nonneg (sub_nonneg.mpr hx1) hx0.le) γ

private lemma dombi_dual_frac {γ r : ℝ} (hr : 0 ≤ r) :
    1 - 1 / (1 + r ^ (1 / γ)) = r ^ (1 / γ) / (1 + r ^ (1 / γ)) := by
  have hpos : 0 < 1 + r ^ (1 / γ) := by linarith [Real.rpow_nonneg hr (1 / γ)]
  field_simp [hpos.ne']
  ring

private lemma dombi_inv_recip {γ r : ℝ} (hγ : 0 < γ) (hr : 0 < r) :
    ((1 - (1 - 1 / (1 + r ^ (1 / γ)))) / (1 - 1 / (1 + r ^ (1 / γ)))) ^ γ = 1 / r := by
  have hrp : 0 < r ^ (1 / γ) := Real.rpow_pos_of_pos hr (1 / γ)
  have hden : 0 < 1 + r ^ (1 / γ) := by linarith
  have hsimp : (1 - (1 - 1 / (1 + r ^ (1 / γ)))) / (1 - 1 / (1 + r ^ (1 / γ))) =
      1 / r ^ (1 / γ) := by
    rw [sub_sub_cancel, dombi_dual_frac hr.le]
    field_simp [hden.ne', hrp.ne']
  rw [hsimp, Real.div_rpow zero_le_one hrp.le, Real.one_rpow,
    ← Real.rpow_mul hr.le, one_div_mul_cancel hγ.ne', Real.rpow_one]

/-- Closed-form formula for the Dombi PFIBM operator $T = T_\gamma^{\mathrm{D}}$ ($\gamma > 0$)
for $n \ge 2$, $p, q > 0$, and interior picture fuzzy inputs
($\mu_{\alpha_i} > 0$, $\nu_{\alpha_i} > 0$). -/
theorem pfibm_dombi_formula {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : 2 ≤ n) {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) {α : Fin n → PFN}
    (hμ : ∀ i, 0 < (α i).μ) (hν : ∀ i, 0 < (α i).ν) :
    let η₁ : Fin n → Fin n → ℝ := fun i j ↦
      p * ((1 - (α i).η - (α i).μ) / ((α i).η + (α i).μ)) ^ γ +
      q * ((1 - (α j).η - (α j).μ) / ((α j).η + (α j).μ)) ^ γ
    let η₂ : Fin n → Fin n → ℝ := fun i j ↦
      p * ((1 - (α i).μ) / (α i).μ) ^ γ + q * ((1 - (α j).μ) / (α j).μ) ^ γ
    let η₃ : Fin n → Fin n → ℝ := fun i j ↦
      p * ((α i).ν / (1 - (α i).ν)) ^ γ + q * ((α j).ν / (1 - (α j).ν)) ^ γ
    let μ : ℝ :=
      ((1 / ((n : ℝ) * ((n : ℝ) - 1))) * ∑ x ∈ offDiagPairs n,
          (1 / (p * ((1 - (α x.1).μ) / (α x.1).μ) ^ γ +
            q * ((1 - (α x.2).μ) / (α x.2).μ) ^ γ))) ^ (1 / γ) /
        (1 + ((1 / ((n : ℝ) * ((n : ℝ) - 1))) * ∑ x ∈ offDiagPairs n,
          (1 / (p * ((1 - (α x.1).μ) / (α x.1).μ) ^ γ +
            q * ((1 - (α x.2).μ) / (α x.2).μ) ^ γ))) ^ (1 / γ))
    let η : ℝ :=
      1 / (1 + ((1 / ((n : ℝ) * ((n : ℝ) - 1))) * ∑ x ∈ offDiagPairs n,
          ((1 - 1 / (1 + (η₁ x.1 x.2) ^ (1 / γ)) + 1 / (1 + (η₂ x.1 x.2) ^ (1 / γ)) -
              (η₃ x.1 x.2) ^ (1 / γ) / (1 + (η₃ x.1 x.2) ^ (1 / γ))) /
            (1 / (1 + (η₁ x.1 x.2) ^ (1 / γ)) - 1 / (1 + (η₂ x.1 x.2) ^ (1 / γ)) +
              (η₃ x.1 x.2) ^ (1 / γ) / (1 + (η₃ x.1 x.2) ^ (1 / γ)))) ^ γ) ^ (1 / γ)) -
      1 / (1 + ((1 / ((n : ℝ) * ((n : ℝ) - 1))) * ∑ x ∈ offDiagPairs n,
          (1 / (p * ((α x.1).ν / (1 - (α x.1).ν)) ^ γ +
            q * ((α x.2).ν / (1 - (α x.2).ν)) ^ γ))) ^ (1 / γ))
    let ν : ℝ :=
      1 / (1 + ((1 / ((n : ℝ) * ((n : ℝ) - 1))) * ∑ x ∈ offDiagPairs n,
          (1 / (p * ((α x.1).ν / (1 - (α x.1).ν)) ^ γ +
            q * ((α x.2).ν / (1 - (α x.2).ν)) ^ γ))) ^ (1 / γ))
    (pfibm (TNorm.dombi γ hγ) (isStrict_dombi hγ) p q α).μ =
      1 / (1 + ((1 / (p + q)) * ((1 - μ) / μ) ^ γ) ^ (1 / γ)) ∧
    (pfibm (TNorm.dombi γ hγ) (isStrict_dombi hγ) p q α).η =
      1 / (1 + ((1 / (p + q)) * ((1 - η - μ) / (η + μ)) ^ γ) ^ (1 / γ)) -
        1 / (1 + ((1 / (p + q)) * ((1 - μ) / μ) ^ γ) ^ (1 / γ)) ∧
    (pfibm (TNorm.dombi γ hγ) (isStrict_dombi hγ) p q α).ν =
      ((1 / (p + q)) * (ν / (1 - ν)) ^ γ) ^ (1 / γ) /
        (1 + ((1 / (p + q)) * (ν / (1 - ν)) ^ γ) ^ (1 / γ)) := by
  intro η₁ η₂ η₃ μ η ν
  obtain ⟨hμ_eq, hη_eq, hν_eq, hγb, _⟩ := pfibm_realGen_formula
    (isStrict_dombi hγ) (isStrictGenerator_dombiGenerator hγ)
    (isAdditiveGenerator_dombi hγ)
    (fun hx ↦ dombiGenerator_of_pos γ hx)
    (fun hx0 hx1 ↦ dombi_phi_nonneg hx0 hx1)
    (fun hr ↦ coe_strictGenInv_dombiGenerator_ofReal hγ hr)
    hn hp hq hμ hν
  dsimp only at hμ_eq hη_eq hν_eq hγb
  have hη₂_pos : ∀ i j, 0 < η₂ i j := fun i j ↦ by
    have h1 : 0 < (1 - (α i).μ) / (α i).μ :=
      div_pos (by linarith [hν i, (α i).η_nonneg, (α i).sum_le_one]) (hμ i)
    have h2 : 0 < (1 - (α j).μ) / (α j).μ :=
      div_pos (by linarith [hν j, (α j).η_nonneg, (α j).sum_le_one]) (hμ j)
    exact add_pos (mul_pos hp (Real.rpow_pos_of_pos h1 γ))
      (mul_pos hq (Real.rpow_pos_of_pos h2 γ))
  have hη₃_pos : ∀ i j, 0 < η₃ i j := fun i j ↦ by
    have h1 : 0 < (α i).ν / (1 - (α i).ν) :=
      div_pos (hν i) (by linarith [hμ i, (α i).η_nonneg, (α i).sum_le_one])
    have h2 : 0 < (α j).ν / (1 - (α j).ν) :=
      div_pos (hν j) (by linarith [hμ j, (α j).η_nonneg, (α j).sum_le_one])
    exact add_pos (mul_pos hp (Real.rpow_pos_of_pos h1 γ))
      (mul_pos hq (Real.rpow_pos_of_pos h2 γ))
  have hsub_ν : ∀ i : Fin n, (1 - (1 - (α i).ν)) / (1 - (α i).ν) = (α i).ν / (1 - (α i).ν) :=
    fun i ↦ by ring_nf
  have hsub_ημ : ∀ i : Fin n,
      (1 - ((α i).η + (α i).μ)) / ((α i).η + (α i).μ) =
        (1 - (α i).η - (α i).μ) / ((α i).η + (α i).μ) := fun i ↦ by ring_nf
  have hsum_μ_eq :
      (∑ x ∈ offDiagPairs n,
        ((1 - (1 - 1 / (1 + (η₂ x.1 x.2) ^ (1 / γ)))) /
          (1 - 1 / (1 + (η₂ x.1 x.2) ^ (1 / γ)))) ^ γ) =
      ∑ x ∈ offDiagPairs n, (1 / η₂ x.1 x.2) :=
    Finset.sum_congr rfl fun x _ ↦ dombi_inv_recip hγ (hη₂_pos x.1 x.2)
  have hsum_ν_eq :
      (∑ x ∈ offDiagPairs n,
        ((1 - (1 - 1 / (1 + (η₃ x.1 x.2) ^ (1 / γ)))) /
          (1 - 1 / (1 + (η₃ x.1 x.2) ^ (1 / γ)))) ^ γ) =
      ∑ x ∈ offDiagPairs n, (1 / η₃ x.1 x.2) :=
    Finset.sum_congr rfl fun x _ ↦ dombi_inv_recip hγ (hη₃_pos x.1 x.2)
  have hsum_η_eq :
      (∑ x ∈ offDiagPairs n,
        ((1 - (1 / (1 + (η₁ x.1 x.2) ^ (1 / γ)) - 1 / (1 + (η₂ x.1 x.2) ^ (1 / γ)) + 1 -
            1 / (1 + (η₃ x.1 x.2) ^ (1 / γ)))) /
          (1 / (1 + (η₁ x.1 x.2) ^ (1 / γ)) - 1 / (1 + (η₂ x.1 x.2) ^ (1 / γ)) + 1 -
            1 / (1 + (η₃ x.1 x.2) ^ (1 / γ)))) ^ γ) =
      ∑ x ∈ offDiagPairs n,
        ((1 - 1 / (1 + (η₁ x.1 x.2) ^ (1 / γ)) + 1 / (1 + (η₂ x.1 x.2) ^ (1 / γ)) -
            (η₃ x.1 x.2) ^ (1 / γ) / (1 + (η₃ x.1 x.2) ^ (1 / γ))) /
          (1 / (1 + (η₁ x.1 x.2) ^ (1 / γ)) - 1 / (1 + (η₂ x.1 x.2) ^ (1 / γ)) +
            (η₃ x.1 x.2) ^ (1 / γ) / (1 + (η₃ x.1 x.2) ^ (1 / γ)))) ^ γ := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hfrac := dombi_dual_frac (γ := γ) (hη₃_pos x.1 x.2).le
    congr 1
    have h1 : 1 - (1 / (1 + (η₁ x.1 x.2) ^ (1 / γ)) - 1 / (1 + (η₂ x.1 x.2) ^ (1 / γ)) + 1 -
        1 / (1 + (η₃ x.1 x.2) ^ (1 / γ))) =
        1 - 1 / (1 + (η₁ x.1 x.2) ^ (1 / γ)) + 1 / (1 + (η₂ x.1 x.2) ^ (1 / γ)) -
          (η₃ x.1 x.2) ^ (1 / γ) / (1 + (η₃ x.1 x.2) ^ (1 / γ)) := by linarith
    have h2 : 1 / (1 + (η₁ x.1 x.2) ^ (1 / γ)) - 1 / (1 + (η₂ x.1 x.2) ^ (1 / γ)) + 1 -
        1 / (1 + (η₃ x.1 x.2) ^ (1 / γ)) =
        1 / (1 + (η₁ x.1 x.2) ^ (1 / γ)) - 1 / (1 + (η₂ x.1 x.2) ^ (1 / γ)) +
          (η₃ x.1 x.2) ^ (1 / γ) / (1 + (η₃ x.1 x.2) ^ (1 / γ)) := by linarith
    rw [h1, h2]
  have hSμ_nn : 0 ≤ (1 / ((n : ℝ) * ((n : ℝ) - 1))) * ∑ x ∈ offDiagPairs n, (1 / η₂ x.1 x.2) :=
    mul_nonneg (inv_denom_pos hn).le
      (Finset.sum_nonneg fun x _ ↦ (one_div_pos.mpr (hη₂_pos x.1 x.2)).le)
  simp only [hsub_ν, hsub_ημ] at hμ_eq hη_eq hν_eq hγb
  rw [hsum_μ_eq, dombi_dual_frac hSμ_nn] at hμ_eq hη_eq hγb
  rw [hsum_η_eq] at hη_eq hγb
  rw [hsum_ν_eq] at hη_eq hν_eq hγb
  have houter_ν_nn : 0 ≤ (1 / (p + q)) * ((1 - (1 - ν)) / (1 - ν)) ^ γ :=
    mul_nonneg (one_div_pos.mpr (add_pos hp hq)).le
      (dombi_phi_nonneg (sub_pos.mpr hγb.2.2.2.2.2) (by linarith [hγb.2.2.2.2.1]))
  rw [dombi_dual_frac houter_ν_nn] at hν_eq
  have hsub_outer_ν : (1 - (1 - ν)) / (1 - ν) = ν / (1 - ν) := by ring_nf
  have hsub_outer_ημ : (1 - (η + μ)) / (η + μ) = (1 - η - μ) / (η + μ) := by ring_nf
  rw [hsub_outer_ν] at hν_eq
  rw [hsub_outer_ημ] at hη_eq
  exact ⟨hμ_eq, hη_eq, hν_eq⟩

/-- Intuitionistic fuzzy specialization of the Dombi PFIBM operator when $\eta_{\alpha_i} = 0$
for all $i$ and $\mu_{\alpha_i}, \nu_{\alpha_i} > 0$. -/
theorem pfibm_dombi_formula_of_eta_zero {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : 2 ≤ n) {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) {α : Fin n → PFN} (hη : ∀ i, (α i).η = 0)
    (hμ : ∀ i, 0 < (α i).μ) (hν : ∀ i, 0 < (α i).ν) :
    (pfibm (TNorm.dombi γ hγ) (isStrict_dombi hγ) p q α).μ =
      1 / (1 + 1 / (((p + q) / ((n : ℝ) * ((n : ℝ) - 1))) *
        ∑ x ∈ offDiagPairs n,
          (1 / (p * ((1 - (α x.1).μ) / (α x.1).μ) ^ γ +
            q * ((1 - (α x.2).μ) / (α x.2).μ) ^ γ))) ^ (1 / γ)) ∧
    (pfibm (TNorm.dombi γ hγ) (isStrict_dombi hγ) p q α).η = 0 ∧
    (pfibm (TNorm.dombi γ hγ) (isStrict_dombi hγ) p q α).ν =
      1 - 1 / (1 + 1 / (((p + q) / ((n : ℝ) * ((n : ℝ) - 1))) *
        ∑ x ∈ offDiagPairs n,
          (1 / (p * ((α x.1).ν / (1 - (α x.1).ν)) ^ γ +
            q * ((α x.2).ν / (1 - (α x.2).ν)) ^ γ))) ^ (1 / γ)) := by
  obtain ⟨hμ_eq, _, hν_eq⟩ := pfibm_dombi_formula hγ hn hp hq hμ hν
  have hpq : 0 < p + q := add_pos hp hq
  have hd : 0 < (n : ℝ) * ((n : ℝ) - 1) := denom_pos hn
  set Sμ : ℝ := ∑ x ∈ offDiagPairs n,
    (1 / (p * ((1 - (α x.1).μ) / (α x.1).μ) ^ γ + q * ((1 - (α x.2).μ) / (α x.2).μ) ^ γ))
  set Sν : ℝ := ∑ x ∈ offDiagPairs n,
    (1 / (p * ((α x.1).ν / (1 - (α x.1).ν)) ^ γ + q * ((α x.2).ν / (1 - (α x.2).ν)) ^ γ))
  have hSμ_pos : 0 < Sμ := Finset.sum_pos (fun x _ ↦ one_div_pos.mpr (add_pos
    (mul_pos hp (Real.rpow_pos_of_pos
      (div_pos (by linarith [hν x.1, (α x.1).η_nonneg, (α x.1).sum_le_one]) (hμ x.1)) γ))
    (mul_pos hq (Real.rpow_pos_of_pos
      (div_pos (by linarith [hν x.2, (α x.2).η_nonneg, (α x.2).sum_le_one]) (hμ x.2)) γ))))
    (offDiagPairs_nonempty hn)
  have hSν_pos : 0 < Sν := Finset.sum_pos (fun x _ ↦ one_div_pos.mpr (add_pos
    (mul_pos hp (Real.rpow_pos_of_pos
      (div_pos (hν x.1) (by linarith [hμ x.1, (α x.1).η_nonneg, (α x.1).sum_le_one])) γ))
    (mul_pos hq (Real.rpow_pos_of_pos
      (div_pos (hν x.2) (by linarith [hμ x.2, (α x.2).η_nonneg, (α x.2).sum_le_one])) γ))))
    (offDiagPairs_nonempty hn)
  have hA_pos : 0 < (1 / ((n : ℝ) * ((n : ℝ) - 1))) * Sμ := mul_pos (inv_denom_pos hn) hSμ_pos
  have hB_pos : 0 < (1 / ((n : ℝ) * ((n : ℝ) - 1))) * Sν := mul_pos (inv_denom_pos hn) hSν_pos
  have hAp : 0 < ((1 / ((n : ℝ) * ((n : ℝ) - 1))) * Sμ) ^ (1 / γ) :=
    Real.rpow_pos_of_pos hA_pos (1 / γ)
  have hBp : 0 < ((1 / ((n : ℝ) * ((n : ℝ) - 1))) * Sν) ^ (1 / γ) :=
    Real.rpow_pos_of_pos hB_pos (1 / γ)
  have hμ_simp :
      ((1 / (p + q)) *
          ((1 - ((1 / ((n : ℝ) * ((n : ℝ) - 1))) * Sμ) ^ (1 / γ) /
              (1 + ((1 / ((n : ℝ) * ((n : ℝ) - 1))) * Sμ) ^ (1 / γ))) /
            (((1 / ((n : ℝ) * ((n : ℝ) - 1))) * Sμ) ^ (1 / γ) /
              (1 + ((1 / ((n : ℝ) * ((n : ℝ) - 1))) * Sμ) ^ (1 / γ)))) ^ γ) ^ (1 / γ) =
      1 / (((p + q) / ((n : ℝ) * ((n : ℝ) - 1))) * Sμ) ^ (1 / γ) := by
    have hden : 0 < 1 + ((1 / ((n : ℝ) * ((n : ℝ) - 1))) * Sμ) ^ (1 / γ) := by linarith
    have hratio :
        (1 - ((1 / ((n : ℝ) * ((n : ℝ) - 1))) * Sμ) ^ (1 / γ) /
            (1 + ((1 / ((n : ℝ) * ((n : ℝ) - 1))) * Sμ) ^ (1 / γ))) /
          (((1 / ((n : ℝ) * ((n : ℝ) - 1))) * Sμ) ^ (1 / γ) /
            (1 + ((1 / ((n : ℝ) * ((n : ℝ) - 1))) * Sμ) ^ (1 / γ))) =
        1 / ((1 / ((n : ℝ) * ((n : ℝ) - 1))) * Sμ) ^ (1 / γ) := by
      field_simp [hden.ne', hAp.ne']
      ring
    rw [hratio, Real.div_rpow zero_le_one hAp.le, Real.one_rpow,
      ← Real.rpow_mul hA_pos.le, one_div_mul_cancel hγ.ne', Real.rpow_one]
    have hprod_eq : (1 / (p + q)) * (1 / ((1 / ((n : ℝ) * ((n : ℝ) - 1))) * Sμ)) =
        1 / (((p + q) / ((n : ℝ) * ((n : ℝ) - 1))) * Sμ) := by
      field_simp [hpq.ne', hd.ne', hSμ_pos.ne']
    rw [hprod_eq, Real.div_rpow zero_le_one (mul_pos (div_pos hpq hd) hSμ_pos).le, Real.one_rpow]
  have hν_simp :
      ((1 / (p + q)) *
          ((1 / (1 + ((1 / ((n : ℝ) * ((n : ℝ) - 1))) * Sν) ^ (1 / γ))) /
            (1 - 1 / (1 + ((1 / ((n : ℝ) * ((n : ℝ) - 1))) * Sν) ^ (1 / γ)))) ^ γ) ^ (1 / γ) =
      1 / (((p + q) / ((n : ℝ) * ((n : ℝ) - 1))) * Sν) ^ (1 / γ) := by
    have hden : 0 < 1 + ((1 / ((n : ℝ) * ((n : ℝ) - 1))) * Sν) ^ (1 / γ) := by linarith
    have hratio :
        (1 / (1 + ((1 / ((n : ℝ) * ((n : ℝ) - 1))) * Sν) ^ (1 / γ))) /
          (1 - 1 / (1 + ((1 / ((n : ℝ) * ((n : ℝ) - 1))) * Sν) ^ (1 / γ))) =
        1 / ((1 / ((n : ℝ) * ((n : ℝ) - 1))) * Sν) ^ (1 / γ) := by
      rw [dombi_dual_frac hB_pos.le]
      field_simp [hden.ne', hBp.ne']
    rw [hratio, Real.div_rpow zero_le_one hBp.le, Real.one_rpow,
      ← Real.rpow_mul hB_pos.le, one_div_mul_cancel hγ.ne', Real.rpow_one]
    have hprod_eq : (1 / (p + q)) * (1 / ((1 / ((n : ℝ) * ((n : ℝ) - 1))) * Sν)) =
        1 / (((p + q) / ((n : ℝ) * ((n : ℝ) - 1))) * Sν) := by
      field_simp [hpq.ne', hd.ne', hSν_pos.ne']
    rw [hprod_eq, Real.div_rpow zero_le_one (mul_pos (div_pos hpq hd) hSν_pos).le, Real.one_rpow]
  refine ⟨?_, pfibm_eta_zero (TNorm.dombi γ hγ) (isStrict_dombi hγ) hn hp hq hη, ?_⟩
  · rw [hμ_eq, hμ_simp]
  · rw [hν_eq, hν_simp]
    have hpos : 0 < 1 + 1 / (((p + q) / ((n : ℝ) * ((n : ℝ) - 1))) * Sν) ^ (1 / γ) := by
      have : 0 < 1 / (((p + q) / ((n : ℝ) * ((n : ℝ) - 1))) * Sν) ^ (1 / γ) :=
        one_div_pos.mpr (Real.rpow_pos_of_pos (mul_pos (div_pos hpq hd) hSν_pos) (1 / γ))
      linarith
    field_simp [hpos.ne']
    ring

/-! ### Aczél--Alsina $T_\gamma^{\mathrm{AA}}$ ($\gamma > 0$) -/

private lemma aczelAlsina_phi_nonneg {γ x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    0 ≤ (-Real.log x) ^ γ :=
  Real.rpow_nonneg (neg_nonneg.mpr (Real.log_nonpos hx0.le hx1)) γ

/-- Closed-form formula for the Aczél--Alsina PFIBM operator $T = T_\gamma^{\mathrm{AA}}$
($\gamma > 0$) for $n \ge 2$, $p, q > 0$, and interior picture fuzzy inputs
($\mu_{\alpha_i} > 0$, $\nu_{\alpha_i} > 0$). -/
theorem pfibm_aczelAlsina_formula {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : 2 ≤ n) {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) {α : Fin n → PFN}
    (hμ : ∀ i, 0 < (α i).μ) (hν : ∀ i, 0 < (α i).ν) :
    let η₁ : Fin n → Fin n → ℝ := fun i j ↦
      Real.exp (-((p * (-Real.log ((α i).η + (α i).μ)) ^ γ +
        q * (-Real.log ((α j).η + (α j).μ)) ^ γ) ^ (1 / γ)))
    let η₂ : Fin n → Fin n → ℝ := fun i j ↦
      Real.exp (-((p * (-Real.log (α i).μ) ^ γ + q * (-Real.log (α j).μ) ^ γ) ^ (1 / γ)))
    let η₃ : Fin n → Fin n → ℝ := fun i j ↦
      Real.exp (-((p * (-Real.log (1 - (α i).ν)) ^ γ +
        q * (-Real.log (1 - (α j).ν)) ^ γ) ^ (1 / γ)))
    let μ : ℝ :=
      1 - Real.exp (-(((1 / ((n : ℝ) * ((n : ℝ) - 1))) *
        ∑ x ∈ offDiagPairs n, (-Real.log (1 - η₂ x.1 x.2)) ^ γ) ^ (1 / γ)))
    let η : ℝ :=
      Real.exp (-(((1 / ((n : ℝ) * ((n : ℝ) - 1))) *
        ∑ x ∈ offDiagPairs n,
          (-Real.log (η₁ x.1 x.2 - η₂ x.1 x.2 + 1 - η₃ x.1 x.2)) ^ γ) ^ (1 / γ))) -
      Real.exp (-(((1 / ((n : ℝ) * ((n : ℝ) - 1))) *
        ∑ x ∈ offDiagPairs n, (-Real.log (1 - η₃ x.1 x.2)) ^ γ) ^ (1 / γ)))
    let ν : ℝ :=
      Real.exp (-(((1 / ((n : ℝ) * ((n : ℝ) - 1))) *
        ∑ x ∈ offDiagPairs n, (-Real.log (1 - η₃ x.1 x.2)) ^ γ) ^ (1 / γ)))
    (pfibm (TNorm.aczelAlsina γ hγ) (isStrict_aczelAlsina hγ) p q α).μ =
      Real.exp (-(((1 / (p + q)) * (-Real.log μ) ^ γ) ^ (1 / γ))) ∧
    (pfibm (TNorm.aczelAlsina γ hγ) (isStrict_aczelAlsina hγ) p q α).η =
      Real.exp (-(((1 / (p + q)) * (-Real.log (η + μ)) ^ γ) ^ (1 / γ))) -
        Real.exp (-(((1 / (p + q)) * (-Real.log μ) ^ γ) ^ (1 / γ))) ∧
    (pfibm (TNorm.aczelAlsina γ hγ) (isStrict_aczelAlsina hγ) p q α).ν =
      1 - Real.exp (-(((1 / (p + q)) * (-Real.log (1 - ν)) ^ γ) ^ (1 / γ))) := by
  intro η₁ η₂ η₃ μ η ν
  obtain ⟨hμ_eq, hη_eq, hν_eq, _, _⟩ := pfibm_realGen_formula
    (isStrict_aczelAlsina hγ) (isStrictGenerator_aczelAlsinaGenerator hγ)
    (isAdditiveGenerator_aczelAlsina hγ)
    (fun hx ↦ aczelAlsinaGenerator_of_pos γ hx)
    (fun hx0 hx1 ↦ aczelAlsina_phi_nonneg hx0 hx1)
    (fun hr ↦ coe_strictGenInv_aczelAlsinaGenerator_ofReal hγ hr)
    hn hp hq hμ hν
  exact ⟨hμ_eq, hη_eq, hν_eq⟩

end Papers.arxiv_2301_01192

end
