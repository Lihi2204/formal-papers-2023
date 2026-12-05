module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Vidal Alegría, Fredrik Rusek,
   "Trade-Offs in Decentralized Multi-Antenna Architectures: Sparse Combining Modules for WAX
   Decomposition", arXiv:2309.04297 (v1), https://arxiv.org/abs/2309.04297v1, DOI:
   https://doi.org/10.1109/TSP.2023.3302939. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Papers.arxiv_2309_04297.EquivalentFormulation

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Hybrid Sparse Combining Module and Inductive Schur-Complement Proof (Proposition 5)

This module formalizes Proposition 5 (`\label{prop:Ab3}`, `Section IV-B`) and Appendix C
(`main.tex` lines 424–452 and 806–918) from `arXiv:2309.04297v1` under standard Lean axioms:
trade-off characterizations and panel-group decoupling (`\eqref{eq:Q3}`, `\eqref{eq:cond_Ab3}`,
`\eqref{eq:New_Ab3_form}`), Appendix C inductive Schur-complement elimination and Moore–Penrose
pseudoinverse solver (`\eqref{eq:set_eq_Ab3}`–`\eqref{eq:Wi_Ab3}`), and Proposition 5 validity
with arbitrary invertible reference panel filter `W₁` (`prop_Ab3`, `prop_Ab3_of_waxJ_eq_zero`,
`prop_Ab3_witness`).

## Main declarations

* `cond_Ab3_iff_nat`, `cond_Ab3_iff_cases`, `achievableTradeoff_iff_cond_Ab3_of_dvd`: arithmetic
  characterizations of `\eqref{eq:cond_Ab3}` and reduction to `\eqref{eq:new_tradeoff}`.
* `ab3GroupSize`, `ab3GroupRow`, `ab3GroupRowEquiv`, `ab3RefPanel`, `ab3ProcPanel`,
  `ab3PassivePanel`, `ab3PanelEquiv`, `combiningA3_faceSplit_iff_groups`: decoupled group
  structure (`\eqref{eq:New_Ab3_form}`).
* `ab3IsolateLast`, `ab3SchurStep`, `ab3RightTransformStep`, `ab3InductiveReduction`: Appendix C
  inductive Schur-complement elimination (`\eqref{eq:set_eq_Ab3}`–`\eqref{eq:New_Ab3_final_red}`).
* `ab3Theta`, `ab3Hcal`, `ab3W1Inv`, `ab3WiInv`, `ab3WiInv_mul_sq`, `ab3FinalRed_solved_by_pinv`:
  Moore–Penrose pseudoinverse solver (`\eqref{eq:W1_isol_Ab3}`, `\eqref{eq:Wi_Ab3}`).
* `prop_Ab3`, `prop_Ab3_of_waxJ_eq_zero`, `prop_Ab3_witness`: Proposition 5.

## Source correspondence

* `\label{prop:Ab3}`, `\eqref{eq:Ab3}`, `\eqref{eq:Q3}`, `\eqref{eq:cond_Ab3}` (`main.tex` lines
  424–452): `cond_Ab3_iff_nat`, `cond_Ab3_iff_cases`, `achievableTradeoff_iff_cond_Ab3_of_dvd`,
  `prop_Ab3`, `prop_Ab3_of_waxJ_eq_zero`, `prop_Ab3_witness`.
* `\eqref{eq:New_Ab3_form}` (`main.tex` lines 807–828): `ab3GroupSize`, `ab3GroupRow`,
  `ab3GroupRowEquiv`, `ab3PanelEquiv`, `combiningA3_faceSplit_iff_groups`.
* `\eqref{eq:set_eq_Ab3}`–`\eqref{eq:Wi_Ab3}` (`main.tex` lines 829–916): `ab3IsolateLast`,
  `ab3SchurStep`, `ab3RightTransformStep`, `ab3InductiveReduction`, `ab3Theta`, `ab3Hcal`,
  `ab3W1Inv`, `ab3WiInv`, `ab3WiInv_mul_sq`, `ab3FinalRed_solved_by_pinv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_04297

open Matrix MeasureTheory
open scoped Kronecker

/-! ### 1. Trade-off characterizations and panel-group decoupling (`\eqref{eq:New_Ab3_form}`) -/

section TradeOffAndGroups

/-- Hypothesis `1 ≤ waxQ1 Tp Φ` forces both `0 < Φ` and `1 < Tp`. -/
theorem pos_and_one_lt_of_one_le_waxQ1 {Tp Φ : ℕ} (hQ1 : 1 ≤ waxQ1 Tp Φ) :
    0 < Φ ∧ 1 < Tp := by
  rw [waxQ1_def] at hQ1
  have hPhi : 0 < Φ := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hQ1
  have hle : 1 * Φ ≤ Tp - 1 := (Nat.mul_le_mul_right Φ hQ1).trans (Nat.div_mul_le_self _ _)
  exact ⟨hPhi, by omega⟩

/-- For positive `Φ`, the Euclidean remainder `waxJ Tp Φ` satisfies `waxJ Tp Φ < Φ`. -/
theorem waxJ_lt_of_pos {Tp Φ : ℕ} (hPhi : 0 < Φ) : waxJ Tp Φ < Φ := by
  rw [waxJ_eq_mod]; exact Nat.mod_lt _ hPhi

/-- Natural-number characterization of `\eqref{eq:cond_Ab3}` when `0 < Φ` and `0 < waxJ Tp Φ`. -/
theorem cond_Ab3_iff_nat {Tp Φ K L : ℕ} (hPhi : 0 < Φ) (hJ : 0 < waxJ Tp Φ) :
    (K : ℝ) / (1 + (waxQ1 Tp Φ : ℝ) + 1 / (waxQ2FromJ Tp Φ : ℝ)) ≤ L ↔
      K * waxQ2FromJ Tp Φ ≤ ((waxQ1 Tp Φ + 1) * waxQ2FromJ Tp Φ + 1) * L := by
  have hQ2r : (0 : ℝ) < waxQ2FromJ Tp Φ := Nat.cast_pos.mpr (waxQ2FromJ_pos hJ hPhi)
  have hden_eq : (1 : ℝ) + (waxQ1 Tp Φ : ℝ) + 1 / (waxQ2FromJ Tp Φ : ℝ) =
      (((waxQ1 Tp Φ + 1) * waxQ2FromJ Tp Φ + 1 : ℕ) : ℝ) / (waxQ2FromJ Tp Φ : ℝ) := by
    push_cast; field_simp; ring
  have hden_pos : (0 : ℝ) < (1 : ℝ) + (waxQ1 Tp Φ : ℝ) + 1 / (waxQ2FromJ Tp Φ : ℝ) := by
    rw [hden_eq]; exact div_pos (by positivity) hQ2r
  rw [div_le_iff₀ hden_pos, hden_eq, mul_div_assoc', le_div_iff₀ hQ2r]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact_mod_cast (show (K : ℝ) * waxQ2FromJ Tp Φ ≤
      (((waxQ1 Tp Φ + 1) * waxQ2FromJ Tp Φ + 1 : ℕ) : ℝ) * L by linarith)
  · have h' : (K : ℝ) * waxQ2FromJ Tp Φ ≤
      (((waxQ1 Tp Φ + 1) * waxQ2FromJ Tp Φ + 1 : ℕ) : ℝ) * L := by exact_mod_cast h
    linarith

/-- Split-case characterization of `\eqref{eq:cond_Ab3}` into `K ≤ (Q₁ + 1) * L` and
`Q₂ * (K - (Q₁ + 1) * L) ≤ L`. -/
theorem cond_Ab3_iff_cases {Tp Φ K L : ℕ} (hPhi : 0 < Φ) (hJ : 0 < waxJ Tp Φ) :
    (K : ℝ) / (1 + (waxQ1 Tp Φ : ℝ) + 1 / (waxQ2FromJ Tp Φ : ℝ)) ≤ L ↔
      K ≤ (waxQ1 Tp Φ + 1) * L ∨ waxQ2FromJ Tp Φ * (K - (waxQ1 Tp Φ + 1) * L) ≤ L := by
  rw [cond_Ab3_iff_nat hPhi hJ]
  set Q₁ := waxQ1 Tp Φ; set Q₂ := waxQ2FromJ Tp Φ
  rw [show ((Q₁ + 1) * Q₂ + 1) * L = Q₂ * ((Q₁ + 1) * L) + L by ring]
  by_cases hle : K ≤ (Q₁ + 1) * L
  · exact ⟨fun _ ↦ Or.inl hle, fun _ ↦
      (Nat.mul_comm K Q₂ ▸ Nat.mul_le_mul_left Q₂ hle).trans (Nat.le_add_right _ _)⟩
  · have hsub : Q₂ * (K - (Q₁ + 1) * L) = K * Q₂ - Q₂ * ((Q₁ + 1) * L) := by
      rw [Nat.mul_sub_left_distrib, mul_comm Q₂ K]
    have hmul_le : Q₂ * ((Q₁ + 1) * L) ≤ K * Q₂ :=
      mul_comm Q₂ K ▸ Nat.mul_le_mul_left Q₂ (Nat.le_of_not_ge hle)
    exact ⟨fun h ↦ Or.inr (by rw [hsub]; omega),
      fun h ↦ h.elim (fun h1 ↦ (hle h1).elim) (fun h2 ↦ by rw [hsub] at h2; omega)⟩

/-- When `waxJ Tp (Mp - Tp)` divides `Mp - Tp`, `\eqref{eq:cond_Ab3}` coincides with
`achievableTradeoff Mp Tp K L` (`\eqref{eq:new_tradeoff}`, `main.tex` lines 450–452). -/
theorem achievableTradeoff_iff_cond_Ab3_of_dvd {Mp Tp K L : ℕ}
    (hTp : 0 < Tp) (hMp : Tp < Mp) (hJ : 0 < waxJ Tp (Mp - Tp))
    (hdvd : waxJ Tp (Mp - Tp) ∣ Mp - Tp) :
    (K : ℝ) / (1 + (waxQ1 Tp (Mp - Tp) : ℝ) + 1 / (waxQ2FromJ Tp (Mp - Tp) : ℝ)) ≤ L ↔
      achievableTradeoff Mp Tp K L := by
  set Φ := Mp - Tp; set Q₁ := waxQ1 Tp Φ; set J := waxJ Tp Φ
  have hPhi : 0 < Φ := by omega
  rcases hdvd with ⟨q, hq⟩
  have hQ2_eq : waxQ2FromJ Tp Φ = q := by
    rw [waxQ2FromJ_def]; change (Φ + J - 1) / J = q
    rw [show Φ + J - 1 = (J - 1) + J * q by omega, Nat.add_mul_div_left _ _ hJ,
      Nat.div_eq_of_lt (by omega), zero_add]
  have hMp_sub_one : Mp - 1 = ((Q₁ + 1) * q + 1) * J := by
    have hTp_eq : 1 + J + Q₁ * Φ = Tp := one_add_waxJ_add_waxQ1_mul hTp
    rw [show Mp - 1 = Q₁ * Φ + J + Φ by omega, hq]; ring
  rw [cond_Ab3_iff_nat hPhi hJ, hQ2_eq, achievableTradeoff_def]
  have hMp1_pos : (0 : ℝ) < (Mp : ℝ) - 1 := by
    have : (1 : ℝ) < Mp := by exact_mod_cast (show 1 < Mp by omega)
    linarith
  have hJr : (0 : ℝ) < J := Nat.cast_pos.mpr hJ
  rw [div_le_iff₀ hMp1_pos, show (Mp : ℝ) - Tp = ((J * q : ℕ) : ℝ) by
    rw [← Nat.cast_sub (le_of_lt hMp), ← hq],
    show (Mp : ℝ) - 1 = ((((Q₁ + 1) * q + 1) * J : ℕ) : ℝ) by
    rw [← Nat.cast_one, ← Nat.cast_sub (by omega), hMp_sub_one]]
  push_cast
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hr : (K : ℝ) * q ≤ ((Q₁ + 1 : ℝ) * q + 1) * L := by exact_mod_cast h
    have hmul := mul_le_mul_of_nonneg_right hr (le_of_lt hJr)
    linarith
  · exact_mod_cast le_of_mul_le_mul_right
      (show ((K : ℝ) * q) * J ≤ (((Q₁ + 1 : ℝ) * q + 1) * L) * J by linarith) hJr

/-- Number `q_g` of bottom-block rows `r : Fin Φ` in residue group `g : Fin (waxJ Tp Φ)`. -/
def ab3GroupSize (Tp Φ : ℕ) (g : Fin (waxJ Tp Φ)) : ℕ :=
  (Φ - g.1 + waxJ Tp Φ - 1) / waxJ Tp Φ

/-- Definitional expansion of `ab3GroupSize`. -/
theorem ab3GroupSize_def (Tp Φ : ℕ) (g : Fin (waxJ Tp Φ)) :
    ab3GroupSize Tp Φ g = (Φ - g.1 + waxJ Tp Φ - 1) / waxJ Tp Φ := by rfl

/-- Every residue group `g : Fin (waxJ Tp Φ)` satisfies `0 < q_g ≤ waxQ2FromJ Tp Φ`. -/
theorem ab3GroupSize_pos_and_le {Tp Φ : ℕ} (hPhi : 0 < Φ) (g : Fin (waxJ Tp Φ)) :
    0 < ab3GroupSize Tp Φ g ∧ ab3GroupSize Tp Φ g ≤ waxQ2FromJ Tp Φ := by
  have hJlt : waxJ Tp Φ < Φ := waxJ_lt_of_pos hPhi
  rw [ab3GroupSize_def, waxQ2FromJ_def]
  exact ⟨Nat.div_pos (by omega) (Nat.zero_lt_of_lt g.2), Nat.div_le_div_right (by omega)⟩

/-- Characterization `s < ab3GroupSize Tp Φ g ↔ g.1 + s * waxJ Tp Φ < Φ` for `0 < Φ`. -/
theorem lt_ab3GroupSize_iff {Tp Φ : ℕ} (hPhi : 0 < Φ) (g : Fin (waxJ Tp Φ)) (s : ℕ) :
    s < ab3GroupSize Tp Φ g ↔ g.1 + s * waxJ Tp Φ < Φ := by
  have hJ : 0 < waxJ Tp Φ := Nat.zero_lt_of_lt g.2
  have hJlt : waxJ Tp Φ < Φ := waxJ_lt_of_pos hPhi
  have hexp : (s + 1) * waxJ Tp Φ = s * waxJ Tp Φ + waxJ Tp Φ := by ring
  rw [ab3GroupSize_def]
  refine ⟨fun hs ↦ ?_, fun hlt ↦ ?_⟩
  · have h1 : s + 1 ≤ (Φ - g.1 + waxJ Tp Φ - 1) / waxJ Tp Φ := by omega
    have hmul := (Nat.mul_le_mul_right (waxJ Tp Φ) h1).trans (Nat.div_mul_le_self _ _)
    omega
  · have hdiv : s + 1 ≤ (Φ - g.1 + waxJ Tp Φ - 1) / waxJ Tp Φ := by
      calc s + 1 = (s + 1) * waxJ Tp Φ / waxJ Tp Φ := (Nat.mul_div_cancel _ hJ).symm
        _ ≤ (Φ - g.1 + waxJ Tp Φ - 1) / waxJ Tp Φ := Nat.div_le_div_right (by omega)
    omega

/-- The `s`-th bottom-block row `g.1 + s.1 * waxJ Tp Φ` belonging to group `g`. -/
def ab3GroupRow {Tp Φ : ℕ} (hPhi : 0 < Φ) (g : Fin (waxJ Tp Φ))
    (s : Fin (ab3GroupSize Tp Φ g)) : Fin Φ :=
  ⟨g.1 + s.1 * waxJ Tp Φ, (lt_ab3GroupSize_iff hPhi g s.1).mp s.2⟩

@[simp]
theorem ab3GroupRow_val {Tp Φ : ℕ} (hPhi : 0 < Φ) (g : Fin (waxJ Tp Φ))
    (s : Fin (ab3GroupSize Tp Φ g)) :
    (ab3GroupRow hPhi g s).1 = g.1 + s.1 * waxJ Tp Φ := by rfl

/-- Residue and quotient of `ab3GroupRow hPhi g s` modulo `waxJ Tp Φ` recover `g.1` and `s.1`. -/
theorem ab3GroupRow_mod_and_div {Tp Φ : ℕ} (hPhi : 0 < Φ) (g : Fin (waxJ Tp Φ))
    (s : Fin (ab3GroupSize Tp Φ g)) :
    (ab3GroupRow hPhi g s).1 % waxJ Tp Φ = g.1 ∧
      (ab3GroupRow hPhi g s).1 / waxJ Tp Φ = s.1 := by
  rw [ab3GroupRow_val]
  exact ⟨by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt g.2],
    by rw [Nat.add_mul_div_right _ _ (Nat.zero_lt_of_lt g.2), Nat.div_eq_of_lt g.2, zero_add]⟩

private def mkGroupSigma {Tp Φ : ℕ} (hPhi : 0 < Φ) (g : Fin (waxJ Tp Φ)) (s : ℕ)
    (hs : g.1 + s * waxJ Tp Φ < Φ) : (g : Fin (waxJ Tp Φ)) × Fin (ab3GroupSize Tp Φ g) :=
  ⟨g, ⟨s, (lt_ab3GroupSize_iff hPhi g s).mpr hs⟩⟩

private lemma mkGroupSigma_eq {Tp Φ : ℕ} (hPhi : 0 < Φ) {g' g : Fin (waxJ Tp Φ)}
    {s' : ℕ} {s : Fin (ab3GroupSize Tp Φ g)} (hs' : g'.1 + s' * waxJ Tp Φ < Φ)
    (hg : g' = g) (hs : s' = s.1) : mkGroupSigma hPhi g' s' hs' = ⟨g, s⟩ := by
  subst hg; exact congr_arg (Sigma.mk g') (Fin.ext hs)

/-- Bijection partitioning `Fin Φ` into the `waxJ Tp Φ` residue groups `(g, s)`. -/
def ab3GroupRowEquiv {Tp Φ : ℕ} (hPhi : 0 < Φ) (hJ : 0 < waxJ Tp Φ) :
    ((g : Fin (waxJ Tp Φ)) × Fin (ab3GroupSize Tp Φ g)) ≃ Fin Φ where
  toFun p := ab3GroupRow hPhi p.1 p.2
  invFun r := mkGroupSigma hPhi ⟨r.1 % waxJ Tp Φ, Nat.mod_lt r.1 hJ⟩ (r.1 / waxJ Tp Φ) (by
    dsimp only
    have := Nat.mod_add_div r.1 (waxJ Tp Φ)
    have : (r.1 / waxJ Tp Φ) * waxJ Tp Φ = waxJ Tp Φ * (r.1 / waxJ Tp Φ) := mul_comm _ _
    omega)
  left_inv := fun ⟨g, s⟩ ↦
    let ⟨hmod, hdiv⟩ := ab3GroupRow_mod_and_div hPhi g s
    mkGroupSigma_eq hPhi _ (Fin.ext hmod) hdiv
  right_inv r := Fin.ext (by
    simp only [mkGroupSigma, ab3GroupRow_val]
    have := Nat.mod_add_div r.1 (waxJ Tp Φ)
    have : (r.1 / waxJ Tp Φ) * waxJ Tp Φ = waxJ Tp Φ * (r.1 / waxJ Tp Φ) := mul_comm _ _
    omega)

/-- Shared reference panel `Sum.inl ⟨0, hTp⟩` corresponding to `W₁` in Proposition 5. -/
def ab3RefPanel {Tp Φ : ℕ} (hTp : 0 < Tp) : Fin Tp ⊕ Fin Φ := Sum.inl ⟨0, hTp⟩

/-- Processing panel `Sum.inl ⟨1 + g.1, _⟩` dedicated to residue group `g : Fin (waxJ Tp Φ)`. -/
def ab3ProcPanel {Tp Φ : ℕ} (hTp : 0 < Tp) (g : Fin (waxJ Tp Φ)) : Fin Tp ⊕ Fin Φ :=
  Sum.inl ⟨1 + g.1, by have := one_add_waxJ_add_waxQ1_mul (Φ := Φ) hTp; omega⟩

/-- Index bound `1 + waxJ Tp Φ + t * Φ + r.1 < Tp` for top passive panels `t < waxQ1 Tp Φ`. -/
theorem ab3PassiveTop_lt {Tp Φ : ℕ} (hTp : 0 < Tp) (r : Fin Φ) {t : ℕ} (ht : t < waxQ1 Tp Φ) :
    1 + waxJ Tp Φ + t * Φ + r.1 < Tp := by
  have := one_add_waxJ_add_waxQ1_mul (Φ := Φ) hTp
  have : (t + 1) * Φ ≤ waxQ1 Tp Φ * Φ := Nat.mul_le_mul_right Φ ht
  have : (t + 1) * Φ = t * Φ + Φ := by ring
  omega

/-- Passive panel `(r, t)` (`t : Fin (waxQ1 Tp Φ + 1)`) associated to row `r : Fin Φ`. -/
def ab3PassivePanel {Tp Φ : ℕ} (hTp : 0 < Tp) (r : Fin Φ)
    (t : Fin (waxQ1 Tp Φ + 1)) : Fin Tp ⊕ Fin Φ :=
  if ht : t.1 < waxQ1 Tp Φ then
    Sum.inl ⟨1 + waxJ Tp Φ + t.1 * Φ + r.1, ab3PassiveTop_lt hTp r ht⟩
  else Sum.inr r

/-- Sign factor (`+1` on the `Q₁` top passive panels, `-1` on `Sum.inr r`) in `reducedNullMatrix`.
-/
def ab3PassiveSign (R : Type*) [One R] [Neg R] {Tp Φ : ℕ} (t : Fin (waxQ1 Tp Φ + 1)) : R :=
  if t.1 < waxQ1 Tp Φ then 1 else -1

@[simp]
theorem ab3PassiveSign_mul_self {R : Type*} [Ring R] {Tp Φ : ℕ} (t : Fin (waxQ1 Tp Φ + 1)) :
    ab3PassiveSign R t * ab3PassiveSign R t = 1 := by
  dsimp [ab3PassiveSign]; split_ifs <;> simp

/-- Equivalence partitioning all `Tp + Φ` panels into reference, processing, and passive panels.
-/
def ab3PanelEquiv {Tp Φ : ℕ} (hTp : 0 < Tp) (hPhi : 0 < Φ) :
    (Unit ⊕ Fin (waxJ Tp Φ) ⊕ (Fin Φ × Fin (waxQ1 Tp Φ + 1))) ≃ (Fin Tp ⊕ Fin Φ) where
  toFun
    | Sum.inl () => ab3RefPanel hTp
    | Sum.inr (Sum.inl g) => ab3ProcPanel hTp g
    | Sum.inr (Sum.inr (r, t)) => ab3PassivePanel hTp r t
  invFun
    | Sum.inl c =>
      if _ : c.1 = 0 then Sum.inl ()
      else if hcj : c.1 < 1 + waxJ Tp Φ then Sum.inr (Sum.inl ⟨c.1 - 1, by omega⟩)
      else
        let u := c.1 - (1 + waxJ Tp Φ)
        have hu_lt : u < Φ * waxQ1 Tp Φ := by
          have := one_add_waxJ_add_waxQ1_mul (Φ := Φ) hTp
          have : waxQ1 Tp Φ * Φ = Φ * waxQ1 Tp Φ := mul_comm _ _
          omega
        Sum.inr (Sum.inr (⟨u % Φ, Nat.mod_lt u hPhi⟩,
          ⟨u / Φ, Nat.lt_succ_of_lt (Nat.div_lt_of_lt_mul hu_lt)⟩))
    | Sum.inr r => Sum.inr (Sum.inr (r, Fin.last (waxQ1 Tp Φ)))
  left_inv x := by
    rcases x with ⟨⟩ | (g | ⟨r, t⟩)
    · rfl
    · dsimp only [ab3ProcPanel]
      simp only [show 1 + g.1 ≠ 0 by omega, show 1 + g.1 < 1 + waxJ Tp Φ by omega, ↓reduceDIte]
      exact congr_arg (Sum.inr ∘ Sum.inl) (Fin.ext (by dsimp only; omega))
    · by_cases ht : t.1 < waxQ1 Tp Φ
      · dsimp only [ab3PassivePanel]; simp only [ht, ↓reduceDIte]
        simp only [show 1 + waxJ Tp Φ + t.1 * Φ + r.1 ≠ 0 by omega,
          show ¬ (1 + waxJ Tp Φ + t.1 * Φ + r.1 < 1 + waxJ Tp Φ) by omega, ↓reduceDIte]
        have hsub : 1 + waxJ Tp Φ + t.1 * Φ + r.1 - (1 + waxJ Tp Φ) = r.1 + Φ * t.1 := by
          rw [mul_comm t.1 Φ]; omega
        refine congr_arg (Sum.inr ∘ Sum.inr) (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) <;> dsimp only
        · rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.2]
        · rw [hsub, Nat.add_mul_div_left _ _ hPhi, Nat.div_eq_of_lt r.2, zero_add]
      · obtain rfl : t = Fin.last (waxQ1 Tp Φ) := Fin.ext (by rw [Fin.val_last]; omega)
        dsimp only [ab3PassivePanel]; simp
  right_inv m := by
    rcases m with c | r
    · dsimp only; by_cases hc0 : c.1 = 0
      · simp only [hc0, ↓reduceDIte, ab3RefPanel]; exact congr_arg Sum.inl (Fin.ext hc0.symm)
      · by_cases hcj : c.1 < 1 + waxJ Tp Φ
        · simp only [hc0, hcj, ↓reduceDIte, ab3ProcPanel]
          exact congr_arg Sum.inl (Fin.ext (by dsimp only; omega))
        · simp only [hc0, hcj, ↓reduceDIte, ab3PassivePanel]
          have hu_lt : c.1 - (1 + waxJ Tp Φ) < Φ * waxQ1 Tp Φ := by
            have := one_add_waxJ_add_waxQ1_mul (Φ := Φ) hTp; rw [mul_comm]; omega
          simp only [Nat.div_lt_of_lt_mul hu_lt, ↓reduceDIte]
          refine congr_arg Sum.inl (Fin.ext ?_); dsimp only
          have := Nat.mod_add_div (c.1 - (1 + waxJ Tp Φ)) Φ
          rw [mul_comm ((c.1 - (1 + waxJ Tp Φ)) / Φ) Φ]; omega
    · dsimp only [ab3PassivePanel]; simp

@[simp]
theorem ab3PanelEquiv_inl {Tp Φ : ℕ} (hTp : 0 < Tp) (hPhi : 0 < Φ) (u : Unit) :
    ab3PanelEquiv hTp hPhi (Sum.inl u) = ab3RefPanel hTp := by rfl

@[simp]
theorem ab3PanelEquiv_inr_inl {Tp Φ : ℕ} (hTp : 0 < Tp) (hPhi : 0 < Φ) (g : Fin (waxJ Tp Φ)) :
    ab3PanelEquiv hTp hPhi (Sum.inr (Sum.inl g)) = ab3ProcPanel hTp g := by rfl

@[simp]
theorem ab3PanelEquiv_inr_inr {Tp Φ : ℕ} (hTp : 0 < Tp) (hPhi : 0 < Φ)
    (r : Fin Φ) (t : Fin (waxQ1 Tp Φ + 1)) :
    ab3PanelEquiv hTp hPhi (Sum.inr (Sum.inr (r, t))) = ab3PassivePanel hTp r t := by rfl

@[simp]
private lemma ab3PanelEquiv_symm_ref {Tp Φ : ℕ} (hTp : 0 < Tp) (hPhi : 0 < Φ) :
    (ab3PanelEquiv hTp hPhi).symm (ab3RefPanel hTp) = Sum.inl () := by
  rw [← ab3PanelEquiv_inl hTp hPhi (), Equiv.symm_apply_apply]

@[simp]
private lemma ab3PanelEquiv_symm_proc {Tp Φ : ℕ} (hTp : 0 < Tp) (hPhi : 0 < Φ)
    (g : Fin (waxJ Tp Φ)) :
    (ab3PanelEquiv hTp hPhi).symm (ab3ProcPanel hTp g) = Sum.inr (Sum.inl g) := by
  rw [← ab3PanelEquiv_inr_inl hTp hPhi g, Equiv.symm_apply_apply]

@[simp]
private lemma ab3PanelEquiv_symm_passive {Tp Φ : ℕ} (hTp : 0 < Tp) (hPhi : 0 < Φ)
    (r : Fin Φ) (t : Fin (waxQ1 Tp Φ + 1)) :
    (ab3PanelEquiv hTp hPhi).symm (ab3PassivePanel hTp r t) = Sum.inr (Sum.inr (r, t)) := by
  rw [← ab3PanelEquiv_inr_inr hTp hPhi r t, Equiv.symm_apply_apply]

/-- The top panel block of `tildeA3 R Tp Φ` is `1` and hence invertible over any commutative ring.
-/
theorem isUnit_topPanelBlock_tildeA3 (R : Type*) [CommRing R] (Tp Φ : ℕ) :
    IsUnit (topPanelBlock (tildeA3 R Tp Φ)) := by
  rw [tildeA3_def, topPanelBlock_fromBotPanelBlock]; exact isUnit_one

private lemma reducedNullMatrix_tildeA3_ref {R : Type*} [CommRing R] {Tp Φ : ℕ}
    (hTp : 0 < Tp) (r : Fin Φ) :
    reducedNullMatrix (tildeA3 R Tp Φ) (ab3RefPanel hTp) r = 1 := by
  rw [ab3RefPanel, tildeA3_def, reducedNullMatrix_fromBotPanelBlock_inl, tildeAB3_apply]; simp

private lemma reducedNullMatrix_tildeA3_proc {R : Type*} [CommRing R] {Tp Φ : ℕ}
    (hTp : 0 < Tp) (g : Fin (waxJ Tp Φ)) (r : Fin Φ) :
    reducedNullMatrix (tildeA3 R Tp Φ) (ab3ProcPanel hTp g) r =
      if r.1 % waxJ Tp Φ = g.1 then 1 else 0 := by
  rw [ab3ProcPanel, tildeA3_def, reducedNullMatrix_fromBotPanelBlock_inl, tildeAB3_apply]
  dsimp only
  simp only [show (1 + g.1 = 0 ∨
      (1 ≤ 1 + g.1 ∧ 1 + g.1 < 1 + waxJ Tp Φ ∧ r.1 % waxJ Tp Φ = 1 + g.1 - 1) ∨
      (1 + waxJ Tp Φ ≤ 1 + g.1 ∧ (1 + g.1 - (1 + waxJ Tp Φ)) % Φ = r.1)) ↔
      r.1 % waxJ Tp Φ = g.1 by omega]

private lemma reducedNullMatrix_tildeA3_passive {R : Type*} [CommRing R] {Tp Φ : ℕ}
    (hTp : 0 < Tp) (r' r : Fin Φ) (t : Fin (waxQ1 Tp Φ + 1)) :
    reducedNullMatrix (tildeA3 R Tp Φ) (ab3PassivePanel hTp r' t) r =
      if r' = r then ab3PassiveSign R t else 0 := by
  dsimp only [ab3PassivePanel, ab3PassiveSign]
  by_cases ht : t.1 < waxQ1 Tp Φ
  · simp only [ht, ↓reduceDIte, ↓reduceIte, tildeA3_def, reducedNullMatrix_fromBotPanelBlock_inl,
      tildeAB3_apply]
    have hmod : (1 + waxJ Tp Φ + t.1 * Φ + r'.1 - (1 + waxJ Tp Φ)) % Φ = r'.1 := by
      rw [show 1 + waxJ Tp Φ + t.1 * Φ + r'.1 - (1 + waxJ Tp Φ) = r'.1 + Φ * t.1 by
        rw [mul_comm]; omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r'.2]
    by_cases hreq : r' = r
    · subst hreq; simp only [↓reduceIte, ite_eq_left_iff]
      exact fun hnot ↦ (hnot (Or.inr (Or.inr ⟨by omega, hmod⟩))).elim
    · have hne : r'.1 ≠ r.1 := fun hv ↦ hreq (Fin.ext hv)
      simp only [hreq, ↓reduceIte, ite_eq_right_iff]
      rintro (h0 | ⟨_, hlt, _⟩ | ⟨_, hm⟩) <;> omega
  · simp only [ht, ↓reduceDIte, ↓reduceIte, reducedNullMatrix_apply_inr]
    by_cases hreq : r' = r
    · subst hreq; simp
    · simp [hreq]

/-- Row-by-row expansion of the face-splitting equation for `combiningA3`. -/
theorem combiningA3_faceSplit_iff_rows {l k R : Type*} [Fintype l] [CommRing R]
    {Tp Φ : ℕ} (hTp : 0 < Tp) (hPhi : 0 < Φ)
    (V : Fin Tp ⊕ Fin Φ → Matrix l l R) (H : Matrix ((Fin Tp ⊕ Fin Φ) × l) k R) :
    blockRowMatrix V * panelFaceSplit (reducedNullMatrix (tildeA3 R Tp Φ)) H = 0 ↔
      ∀ r : Fin Φ,
        V (ab3RefPanel hTp) * panelBlock H (ab3RefPanel hTp) +
          (∑ g : Fin (waxJ Tp Φ),
            if r.1 % waxJ Tp Φ = g.1 then
              V (ab3ProcPanel hTp g) * panelBlock H (ab3ProcPanel hTp g)
            else 0) +
          (∑ t : Fin (waxQ1 Tp Φ + 1),
            ab3PassiveSign R t •
              (V (ab3PassivePanel hTp r t) * panelBlock H (ab3PassivePanel hTp r t))) = 0 := by
  have hcol : blockRowMatrix V * panelFaceSplit (reducedNullMatrix (tildeA3 R Tp Φ)) H = 0 ↔
      ∀ r : Fin Φ, ∑ m : Fin Tp ⊕ Fin Φ,
        reducedNullMatrix (tildeA3 R Tp Φ) m r • (V m * panelBlock H m) = 0 :=
    ⟨fun h r ↦ by rw [← blockRowMatrix_mul_panelFaceSplit_colBlock, h]; ext; simp,
     fun h ↦ by ext i ⟨r, j⟩; simpa using congr_fun (congr_fun
       ((blockRowMatrix_mul_panelFaceSplit_colBlock V _ H r).trans (h r)) i) j⟩
  rw [hcol]; refine forall_congr' fun r ↦ ?_
  rw [← (ab3PanelEquiv hTp hPhi).sum_comp]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_prod_type,
    ab3PanelEquiv_inl, ab3PanelEquiv_inr_inl, ab3PanelEquiv_inr_inr,
    reducedNullMatrix_tildeA3_ref, one_smul, reducedNullMatrix_tildeA3_proc,
    reducedNullMatrix_tildeA3_passive, ite_smul, zero_smul]
  have hpas : (∑ x : Fin Φ, ∑ t : Fin (waxQ1 Tp Φ + 1),
      if x = r then
        ab3PassiveSign R t •
          (V (ab3PassivePanel hTp x t) * panelBlock H (ab3PassivePanel hTp x t))
      else 0) = ∑ t : Fin (waxQ1 Tp Φ + 1),
        ab3PassiveSign R t •
          (V (ab3PassivePanel hTp r t) * panelBlock H (ab3PassivePanel hTp r t)) := by
    rw [Finset.sum_eq_single r]; · simp
    · intro x _ hx; simp [hx]
    · simp
  rw [hpas, add_assoc]

/-- **Decoupled panel-group system (`\eqref{eq:New_Ab3_form}`, `main.tex` lines 812–828)**: when
`0 < waxJ Tp Φ`, the face-splitting equation for `combiningA3` partitions into `J = waxJ Tp Φ`
independent group equations sharing only `ab3RefPanel hTp`. -/
theorem combiningA3_faceSplit_iff_groups {l k R : Type*} [Fintype l] [CommRing R]
    {Tp Φ : ℕ} (hTp : 0 < Tp) (hPhi : 0 < Φ) (hJ : 0 < waxJ Tp Φ)
    (V : Fin Tp ⊕ Fin Φ → Matrix l l R) (H : Matrix ((Fin Tp ⊕ Fin Φ) × l) k R) :
    blockRowMatrix V * panelFaceSplit (reducedNullMatrix (tildeA3 R Tp Φ)) H = 0 ↔
      ∀ (g : Fin (waxJ Tp Φ)) (s : Fin (ab3GroupSize Tp Φ g)),
        V (ab3ProcPanel hTp g) * panelBlock H (ab3ProcPanel hTp g) +
          (∑ t : Fin (waxQ1 Tp Φ + 1),
            ab3PassiveSign R t •
              (V (ab3PassivePanel hTp (ab3GroupRow hPhi g s) t) *
                panelBlock H (ab3PassivePanel hTp (ab3GroupRow hPhi g s) t))) =
          -(V (ab3RefPanel hTp) * panelBlock H (ab3RefPanel hTp)) := by
  rw [combiningA3_faceSplit_iff_rows hTp hPhi]
  have hgrp : ∀ (g : Fin (waxJ Tp Φ)) (s : Fin (ab3GroupSize Tp Φ g)),
      (∑ g' : Fin (waxJ Tp Φ), if (ab3GroupRow hPhi g s).1 % waxJ Tp Φ = g'.1 then
        V (ab3ProcPanel hTp g') * panelBlock H (ab3ProcPanel hTp g') else 0) =
      V (ab3ProcPanel hTp g) * panelBlock H (ab3ProcPanel hTp g) := fun g s ↦ by
    simp only [(ab3GroupRow_mod_and_div hPhi g s).1, Fin.val_inj, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  have hneg : ∀ a b c : Matrix l k R, a + b + c = 0 ↔ b + c = -a := fun a b c ↦
    ⟨fun h ↦ eq_neg_of_add_eq_zero_left (by rw [← h]; abel),
     fun h ↦ by rw [add_assoc, h, add_neg_cancel]⟩
  refine ⟨fun h g s ↦ ?_, fun h r ↦ ?_⟩
  · have hgs := h (ab3GroupRow hPhi g s)
    rwa [hgrp g s, hneg] at hgs
  · obtain ⟨⟨g, s⟩, rfl⟩ := (ab3GroupRowEquiv hPhi hJ).surjective r
    have hr : (ab3GroupRowEquiv hPhi hJ) ⟨g, s⟩ = ab3GroupRow hPhi g s := rfl
    rw [hr, hgrp g s, hneg]; exact h g s

end TradeOffAndGroups

/-! ### 2. Appendix C Schur-complement reduction and Moore–Penrose pseudoinverse solver -/

section AppendixCReduction

private lemma sum_mul_matrix {ι m n p R : Type*} [Fintype n] [NonUnitalNonAssocSemiring R]
    (s : Finset ι) (f : ι → Matrix m n R) (B : Matrix n p R) :
    (∑ x ∈ s, f x) * B = ∑ x ∈ s, f x * B := by
  ext i k; simp only [Matrix.mul_apply, Matrix.sum_apply, Finset.sum_mul]; rw [Finset.sum_comm]

private lemma submatrix_id_linComb_mul {l m s R : Type*} [Fintype l] [Fintype m] [CommRing R]
    {n : ℕ} (V₁ : Matrix l l R) (U : Fin n → Matrix l l R)
    (H1til : Matrix l m R) (Hqtil : Fin n → Matrix l m R)
    (R_mat : Matrix m m R) (f : s → m) :
    ((V₁ * H1til + ∑ q : Fin n, U q * Hqtil q) * R_mat).submatrix id f =
      V₁ * (H1til * R_mat).submatrix id f +
        ∑ q : Fin n, U q * (Hqtil q * R_mat).submatrix id f := by
  ext i j
  simp only [Matrix.add_mul, sum_mul_matrix, Matrix.mul_assoc, Matrix.submatrix_apply, id_eq,
    Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply]

section SchurSingleStep

variable {l c R : Type*} [Fintype l] [DecidableEq l] [CommRing R] {n : ℕ}

/-- Isolated filter `(H₀_sq - V₁ * H₁_sq - ∑_{q < n} V_q * H_{q,sq}) * (H_{n,sq})⁻¹` from
`\eqref{eq:set_eq_Ab3}` (`main.tex` lines 842–845). -/
noncomputable def ab3IsolateLast (V₁ : Matrix l l R) (V : Fin n → Matrix l l R)
    (H₀_sq H₁_sq : Matrix l l R) (H_sq : Fin (n + 1) → Matrix l l R) : Matrix l l R :=
  (H₀_sq - V₁ * H₁_sq - ∑ q : Fin n, V q * H_sq q.castSucc) * (H_sq (Fin.last n))⁻¹

/-- Definitional expansion of `ab3IsolateLast`. -/
theorem ab3IsolateLast_def (V₁ : Matrix l l R) (V : Fin n → Matrix l l R)
    (H₀_sq H₁_sq : Matrix l l R) (H_sq : Fin (n + 1) → Matrix l l R) :
    ab3IsolateLast V₁ V H₀_sq H₁_sq H_sq =
      (H₀_sq - V₁ * H₁_sq - ∑ q : Fin n, V q * H_sq q.castSucc) * (H_sq (Fin.last n))⁻¹ := by rfl

/-- Reduced processing block `H₁_sq * (H_{n,sq})⁻¹ * H_{n,rem}` in `\eqref{eq:New_Ab3_1st_red}`.
-/
noncomputable def ab3SchurH1 (H₁_sq : Matrix l l R) (H_sq : Fin (n + 1) → Matrix l l R)
    (H_rem : Fin (n + 1) → Matrix l c R) : Matrix l c R :=
  H₁_sq * (H_sq (Fin.last n))⁻¹ * H_rem (Fin.last n)

/-- Reduced passive block `H_{q,rem} - H_{q,sq} * (H_{n,sq})⁻¹ * H_{n,rem}` for `q < n`. -/
noncomputable def ab3SchurHq (H_sq : Fin (n + 1) → Matrix l l R)
    (H_rem : Fin (n + 1) → Matrix l c R) (q : Fin n) : Matrix l c R :=
  H_rem q.castSucc - H_sq q.castSucc * (H_sq (Fin.last n))⁻¹ * H_rem (Fin.last n)

/-- Reduced right-hand side `H₀_sq * (H_{n,sq})⁻¹ * H_{n,rem} - H₀_rem` after Schur elimination.
-/
noncomputable def ab3SchurRhs (H₀_sq : Matrix l l R) (H₀_rem : Matrix l c R)
    (H_sq : Fin (n + 1) → Matrix l l R) (H_rem : Fin (n + 1) → Matrix l c R) : Matrix l c R :=
  H₀_sq * (H_sq (Fin.last n))⁻¹ * H_rem (Fin.last n) - H₀_rem

/-- **Single-step Schur-complement elimination (`\eqref{eq:set_eq_Ab3}` →
`\eqref{eq:New_Ab3_1st_red}`, `main.tex` lines 834–870)**. -/
theorem ab3SchurStep (V₁ : Matrix l l R) (V : Fin (n + 1) → Matrix l l R)
    (H₀_sq H₁_sq : Matrix l l R) (H₀_rem : Matrix l c R)
    (H_sq : Fin (n + 1) → Matrix l l R) (H_rem : Fin (n + 1) → Matrix l c R)
    (hUnit : IsUnit (H_sq (Fin.last n))) :
    (V₁ * H₁_sq + (∑ q : Fin (n + 1), V q * H_sq q) = H₀_sq ∧
      (∑ q : Fin (n + 1), V q * H_rem q) = H₀_rem) ↔
      (V (Fin.last n) = ab3IsolateLast V₁ (fun q ↦ V q.castSucc) H₀_sq H₁_sq H_sq ∧
        V₁ * ab3SchurH1 H₁_sq H_sq H_rem +
          (∑ q : Fin n, (-V q.castSucc) * ab3SchurHq H_sq H_rem q) =
          ab3SchurRhs H₀_sq H₀_rem H_sq H_rem) := by
  have hdet : IsUnit (H_sq (Fin.last n)).det := (Matrix.isUnit_iff_isUnit_det _).mp hUnit
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have hisol : V₁ * H₁_sq + ((∑ q : Fin n, V q.castSucc * H_sq q.castSucc) +
        V (Fin.last n) * H_sq (Fin.last n)) = H₀_sq ↔
      V (Fin.last n) = ab3IsolateLast V₁ (fun q ↦ V q.castSucc) H₀_sq H₁_sq H_sq := by
    rw [ab3IsolateLast_def]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h1 : V (Fin.last n) * H_sq (Fin.last n) =
          H₀_sq - V₁ * H₁_sq - ∑ q : Fin n, V q.castSucc * H_sq q.castSucc := by rw [← h]; abel
      rw [← h1, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
    · rw [h, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]; abel
  rw [hisol]; refine and_congr_right fun hVlast ↦ ?_
  rw [hVlast, ab3IsolateLast_def, ab3SchurH1, ab3SchurRhs]
  have hterm : ∀ q : Fin n, (-V q.castSucc) * ab3SchurHq H_sq H_rem q =
      V q.castSucc * (H_sq q.castSucc * ((H_sq (Fin.last n))⁻¹ * H_rem (Fin.last n))) -
        V q.castSucc * H_rem q.castSucc := fun q ↦ by
    rw [ab3SchurHq, Matrix.neg_mul, Matrix.mul_sub, neg_sub]; simp only [Matrix.mul_assoc]
  have hexpand : (∑ q : Fin n, V q.castSucc * H_rem q.castSucc) +
      ((H₀_sq - V₁ * H₁_sq - ∑ q : Fin n, V q.castSucc * H_sq q.castSucc) *
        (H_sq (Fin.last n))⁻¹) * H_rem (Fin.last n) =
      H₀_sq * (H_sq (Fin.last n))⁻¹ * H_rem (Fin.last n) -
        (V₁ * (H₁_sq * (H_sq (Fin.last n))⁻¹ * H_rem (Fin.last n)) +
          ∑ q : Fin n, (-V q.castSucc) * ab3SchurHq H_sq H_rem q) := by
    simp only [hterm, Finset.sum_sub_distrib, Matrix.sub_mul, sum_mul_matrix, Matrix.mul_assoc]
    abel
  rw [hexpand]; exact ⟨fun h ↦ by rw [← h]; abel, fun h ↦ by rw [h]; abel⟩

/-- **Column-splitting reduction (`\eqref{eq:New_Ab3_1st_red}` → `\eqref{eq:set2_eq_Ab3}`,
`main.tex` lines 853–878)**. -/
theorem ab3RightTransformStep [Fintype c] [DecidableEq c]
    (V₁ : Matrix l l R) (U : Fin n → Matrix l l R)
    (H1til H0til : Matrix l (l ⊕ c) R) (Hqtil : Fin n → Matrix l (l ⊕ c) R)
    (R_mat : Matrix (l ⊕ c) (l ⊕ c) R) (hR : IsUnit R_mat)
    (hzero : (H1til * R_mat).submatrix id Sum.inr = 0) :
    V₁ * H1til + (∑ q : Fin n, U q * Hqtil q) = H0til ↔
      (V₁ * (H1til * R_mat).submatrix id Sum.inl +
        (∑ q : Fin n, U q * (Hqtil q * R_mat).submatrix id Sum.inl) =
          (H0til * R_mat).submatrix id Sum.inl ∧
      (∑ q : Fin n, U q * (Hqtil q * R_mat).submatrix id Sum.inr) =
        (H0til * R_mat).submatrix id Sum.inr) := by
  have hdet : IsUnit R_mat.det := (Matrix.isUnit_iff_isUnit_det _).mp hR
  have hmulR : V₁ * H1til + (∑ q : Fin n, U q * Hqtil q) = H0til ↔
      (V₁ * H1til + (∑ q : Fin n, U q * Hqtil q)) * R_mat = H0til * R_mat :=
    ⟨fun h ↦ by rw [h], fun h ↦ by
      have := congr_arg (· * R_mat⁻¹) h
      simpa only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one] using this⟩
  have hsplit : ∀ M N : Matrix l (l ⊕ c) R, M = N ↔
      M.submatrix id Sum.inl = N.submatrix id Sum.inl ∧
        M.submatrix id Sum.inr = N.submatrix id Sum.inr := fun M N ↦
    ⟨fun h ↦ ⟨by rw [h], by rw [h]⟩, fun ⟨h1, h2⟩ ↦ by
      ext i (j | j); exacts [congr_fun (congr_fun h1 i) j, congr_fun (congr_fun h2 i) j]⟩
  rw [hmulR, hsplit, submatrix_id_linComb_mul, submatrix_id_linComb_mul, hzero, Matrix.mul_zero,
    zero_add]

end SchurSingleStep

/-- Iterated column index type `l ⊕ (l ⊕ ... ⊕ c)` with `n` square `l`-blocks followed by `c`. -/
@[expose]
def ab3ColType.{u} (l c : Type u) : ℕ → Type u
  | 0 => c
  | n + 1 => l ⊕ ab3ColType l c n

private instance instFintypeAb3ColType.{u} (l c : Type u) [Fintype l] [Fintype c] :
    ∀ n, Fintype (ab3ColType l c n)
  | 0 => inferInstanceAs (Fintype c)
  | n + 1 => @instFintypeSum l (ab3ColType l c n) _ (instFintypeAb3ColType l c n)

private instance instDecidableEqAb3ColType.{u} (l c : Type u) [DecidableEq l] [DecidableEq c] :
    ∀ n, DecidableEq (ab3ColType l c n)
  | 0 => inferInstanceAs (DecidableEq c)
  | n + 1 => @instDecidableEqSum l (ab3ColType l c n) _ (instDecidableEqAb3ColType l c n)

/-- Upper-triangular block-elimination matrix `[1_l, -(A⁻¹ * B); 0, 1_d]` zeroing out `Sum.inr`.
-/
noncomputable def ab3BlockElim {l d R : Type*} [Fintype l] [DecidableEq l] [DecidableEq d]
    [CommRing R] (M : Matrix l (l ⊕ d) R) : Matrix (l ⊕ d) (l ⊕ d) R :=
  Matrix.fromBlocks (1 : Matrix l l R) (-((M.submatrix id Sum.inl)⁻¹ * M.submatrix id Sum.inr))
    (0 : Matrix d l R) (1 : Matrix d d R)

private lemma isUnit_ab3BlockElim {l d R : Type*} [Fintype l] [Fintype d] [DecidableEq l]
    [DecidableEq d] [CommRing R] (M : Matrix l (l ⊕ d) R) : IsUnit (ab3BlockElim M) := by
  let B := (M.submatrix id Sum.inl)⁻¹ * M.submatrix id Sum.inr
  refine isUnit_iff_exists_inv.mpr ⟨Matrix.fromBlocks 1 B 0 1, ?_⟩
  change Matrix.fromBlocks 1 (-B) 0 1 * Matrix.fromBlocks 1 B 0 1 = 1
  rw [Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]

private lemma ab3BlockElim_mul_inr {l d R : Type*} [Fintype l] [Fintype d] [DecidableEq l]
    [DecidableEq d] [CommRing R] (M : Matrix l (l ⊕ d) R)
    (hA : IsUnit (M.submatrix id Sum.inl)) :
    (M * ab3BlockElim M).submatrix id Sum.inr = 0 := by
  have hdet : IsUnit (M.submatrix id Sum.inl).det := (Matrix.isUnit_iff_isUnit_det _).mp hA
  have hprod : M.submatrix id Sum.inl *
      (-((M.submatrix id Sum.inl)⁻¹ * M.submatrix id Sum.inr)) + M.submatrix id Sum.inr = 0 := by
    rw [Matrix.mul_neg, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul,
      neg_add_cancel]
  ext i j
  have hlhs : (M * ab3BlockElim M).submatrix id Sum.inr i j =
      (M.submatrix id Sum.inl * (-((M.submatrix id Sum.inl)⁻¹ * M.submatrix id Sum.inr)) +
        M.submatrix id Sum.inr) i j := by
    simp [ab3BlockElim, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  exact hlhs.trans (congr_fun (congr_fun hprod i) j)

/-- Recursive `n`-step Schur-complement reduction down to `\eqref{eq:set_eq_Ab3_final_red}`. -/
noncomputable def ab3ReduceData.{u, v} {l c : Type u} {R : Type v} [Fintype l] [Fintype c]
    [DecidableEq l] [DecidableEq c] [CommRing R] :
    ∀ (n : ℕ), Matrix l l R → Matrix l l R → Matrix l (ab3ColType l c n) R →
      (Fin (n + 1) → Matrix l l R) → (Fin (n + 1) → Matrix l (ab3ColType l c n) R) →
      Matrix l l R × Matrix l l R × Matrix l c R × Matrix l l R × Matrix l c R
  | 0, H₁_sq, H₀_sq, H₀_rem, H_sq, H_rem => (H₁_sq, H₀_sq, H₀_rem, H_sq 0, H_rem 0)
  | m + 1, H₁_sq, H₀_sq, H₀_rem, H_sq, H_rem =>
    let H1til : Matrix l (l ⊕ ab3ColType l c m) R := ab3SchurH1 H₁_sq H_sq H_rem
    let Hqtil : Fin (m + 1) → Matrix l (l ⊕ ab3ColType l c m) R := ab3SchurHq H_sq H_rem
    let H0til : Matrix l (l ⊕ ab3ColType l c m) R := ab3SchurRhs H₀_sq H₀_rem H_sq H_rem
    let Rm := ab3BlockElim H1til
    ab3ReduceData m ((H1til * Rm).submatrix id Sum.inl) ((H0til * Rm).submatrix id Sum.inl)
      ((H0til * Rm).submatrix id Sum.inr) (fun q ↦ (Hqtil q * Rm).submatrix id Sum.inl)
      (fun q ↦ (Hqtil q * Rm).submatrix id Sum.inr)

/-- Recursive pivot-invertibility predicate across the `n` Schur-complement steps. -/
def ab3PivotsInvertible.{u, v} {l c : Type u} {R : Type v} [Fintype l] [Fintype c]
    [DecidableEq l] [DecidableEq c] [CommRing R] :
    ∀ (n : ℕ), Matrix l l R → Matrix l l R → Matrix l (ab3ColType l c n) R →
      (Fin (n + 1) → Matrix l l R) → (Fin (n + 1) → Matrix l (ab3ColType l c n) R) → Prop
  | 0, _, _, _, _, _ => True
  | m + 1, H₁_sq, H₀_sq, H₀_rem, H_sq, H_rem =>
    let H1til : Matrix l (l ⊕ ab3ColType l c m) R := ab3SchurH1 H₁_sq H_sq H_rem
    let Hqtil : Fin (m + 1) → Matrix l (l ⊕ ab3ColType l c m) R := ab3SchurHq H_sq H_rem
    let H0til : Matrix l (l ⊕ ab3ColType l c m) R := ab3SchurRhs H₀_sq H₀_rem H_sq H_rem
    let Rm := ab3BlockElim H1til
    IsUnit (H_sq (Fin.last (m + 1))) ∧ IsUnit (H1til.submatrix id Sum.inl) ∧
      ab3PivotsInvertible m ((H1til * Rm).submatrix id Sum.inl)
        ((H0til * Rm).submatrix id Sum.inl) ((H0til * Rm).submatrix id Sum.inr)
        (fun q ↦ (Hqtil q * Rm).submatrix id Sum.inl)
        (fun q ↦ (Hqtil q * Rm).submatrix id Sum.inr)

/-- **`n`-fold (`Q₁`-fold) inductive Schur-complement reduction (`\eqref{eq:set_eq_Ab3}` →
`\eqref{eq:New_Ab3_final_red}`, `main.tex` lines 878–893)**. -/
theorem ab3InductiveReduction.{u, v} {l c : Type u} {R : Type v} [Fintype l] [Fintype c]
    [DecidableEq l] [DecidableEq c] [CommRing R] :
    ∀ (n : ℕ) (V₁ H₁_sq H₀_sq : Matrix l l R) (H₀_rem : Matrix l (ab3ColType l c n) R)
      (H_sq : Fin (n + 1) → Matrix l l R) (H_rem : Fin (n + 1) → Matrix l (ab3ColType l c n) R),
      ab3PivotsInvertible n H₁_sq H₀_sq H₀_rem H_sq H_rem →
      ∀ (U₀ : Matrix l l R),
        let red := ab3ReduceData n H₁_sq H₀_sq H₀_rem H_sq H_rem
        (V₁ * red.1 + U₀ * red.2.2.2.1 = red.2.1 ∧ U₀ * red.2.2.2.2 = red.2.2.1) ↔
          ∃ V : Fin (n + 1) → Matrix l l R,
            (-1 : R) ^ n • V 0 = U₀ ∧
            V₁ * H₁_sq + (∑ q : Fin (n + 1), V q * H_sq q) = H₀_sq ∧
            (∑ q : Fin (n + 1), V q * H_rem q) = H₀_rem
  | 0, V₁, H₁_sq, H₀_sq, H₀_rem, H_sq, H_rem, _, U₀ => by
    dsimp only [ab3ReduceData]; simp only [pow_zero, one_smul]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun _ ↦ U₀, rfl, ?_, ?_⟩, fun ⟨V, hV0, h1, h2⟩ ↦ ?_⟩
    · rw [Fin.sum_univ_one]; exact h1
    · rw [Fin.sum_univ_one]; exact h2
    · subst hV0; rw [Fin.sum_univ_one] at h1 h2; exact ⟨h1, h2⟩
  | m + 1, V₁, H₁_sq, H₀_sq, H₀_rem, H_sq, H_rem, hpiv, U₀ => by
    rcases hpiv with ⟨hU_last, hU_inl, hpiv_m⟩
    let H1til : Matrix l (l ⊕ ab3ColType l c m) R := ab3SchurH1 H₁_sq H_sq H_rem
    let Hqtil : Fin (m + 1) → Matrix l (l ⊕ ab3ColType l c m) R := ab3SchurHq H_sq H_rem
    let H0til : Matrix l (l ⊕ ab3ColType l c m) R := ab3SchurRhs H₀_sq H₀_rem H_sq H_rem
    let Rm := ab3BlockElim H1til
    have hRm_unit : IsUnit Rm := isUnit_ab3BlockElim H1til
    have hRm_zero : (H1til * Rm).submatrix id Sum.inr = 0 := ab3BlockElim_mul_inr H1til hU_inl
    have ih := ab3InductiveReduction m V₁ ((H1til * Rm).submatrix id Sum.inl)
      ((H0til * Rm).submatrix id Sum.inl) ((H0til * Rm).submatrix id Sum.inr)
      (fun q ↦ (Hqtil q * Rm).submatrix id Sum.inl)
      (fun q ↦ (Hqtil q * Rm).submatrix id Sum.inr) hpiv_m U₀
    dsimp only [ab3ReduceData] at ih ⊢
    refine ih.trans ⟨?_, ?_⟩
    · rintro ⟨W, hW0, hW_sq, hW_rem⟩
      have hW_eq :=
        (ab3RightTransformStep V₁ W H1til H0til Hqtil Rm hRm_unit hRm_zero).mpr ⟨hW_sq, hW_rem⟩
      let Vpre : Fin (m + 1) → Matrix l l R := fun q ↦ -W q
      let V : Fin (m + 2) → Matrix l l R :=
        Fin.snoc Vpre (ab3IsolateLast V₁ Vpre H₀_sq H₁_sq H_sq)
      refine ⟨V, ?_, (ab3SchurStep V₁ V H₀_sq H₁_sq H₀_rem H_sq H_rem hU_last).mpr ⟨?_, ?_⟩⟩
      · have hV0 : V 0 = -W 0 := by
          rw [show (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc from rfl]
          dsimp only [V]; rw [Fin.snoc_castSucc]
        rw [hV0, pow_succ, mul_comm, mul_smul, neg_one_smul, smul_neg, neg_neg, hW0]
      · dsimp only [V]; rw [Fin.snoc_last]; congr 1; ext q i j; simp [Fin.snoc_castSucc]
      · dsimp only [ab3ColType] at *
        have hsum : (∑ q : Fin (m + 1), (-V q.castSucc) * Hqtil q) =
            ∑ q : Fin (m + 1), W q * Hqtil q := by
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          dsimp only [V]; rw [Fin.snoc_castSucc]; simp [Vpre]
        change V₁ * H1til + (∑ q : Fin (m + 1), (-V q.castSucc) * Hqtil q) = H0til
        rw [hsum]; exact hW_eq
    · rintro ⟨V, hV0, hV_sq, hV_rem⟩
      obtain ⟨_, hred⟩ :=
        (ab3SchurStep V₁ V H₀_sq H₁_sq H₀_rem H_sq H_rem hU_last).mp ⟨hV_sq, hV_rem⟩
      let W : Fin (m + 1) → Matrix l l R := fun q ↦ -V q.castSucc
      obtain ⟨hW_sq, hW_rem⟩ :=
        (ab3RightTransformStep V₁ W H1til H0til Hqtil Rm hRm_unit hRm_zero).mp hred
      refine ⟨W, ?_, hW_sq, hW_rem⟩
      change (-1 : R) ^ m • (-V 0) = U₀
      rw [smul_neg, ← neg_one_smul R ((-1 : R) ^ m • V 0), ← mul_smul, mul_comm (-1 : R),
        ← pow_succ, hV0]

/-- Auxiliary block `Θ_i = H₀_{i,sq} * (H_{i+1,sq})⁻¹ * H_{i+1,r}` in `\eqref{eq:W1_isol_Ab3}`. -/
noncomputable def ab3Theta {l ι c R : Type*} [Fintype l] [DecidableEq l] [CommRing R]
    (H0_sq H_sq : ι → Matrix l l R) (H_rem : ι → Matrix l c R) (i : ι) : Matrix l c R :=
  H0_sq i * (H_sq i)⁻¹ * H_rem i

/-- Definitional expansion of `ab3Theta`. -/
theorem ab3Theta_def {l ι c R : Type*} [Fintype l] [DecidableEq l] [CommRing R]
    (H0_sq H_sq : ι → Matrix l l R) (H_rem : ι → Matrix l c R) (i : ι) :
    ab3Theta H0_sq H_sq H_rem i = H0_sq i * (H_sq i)⁻¹ * H_rem i := by rfl

/-- Stacked matrix `ℋ = [H_{11,sq} H_{2,sq}⁻¹ H_{2,r} ... H_{1Q₂,sq} H_{Q₂+1,sq}⁻¹ H_{Q₂+1,r}]`
in `\eqref{eq:W1_isol_Ab3}` (`main.tex` line 906). -/
noncomputable def ab3Hcal {l ι c R : Type*} [Fintype l] [DecidableEq l] [CommRing R]
    (H1_sq H_sq : ι → Matrix l l R) (H_rem : ι → Matrix l c R) : Matrix l (ι × c) R :=
  horizConcat fun i ↦ H1_sq i * (H_sq i)⁻¹ * H_rem i

/-- Definitional expansion of `ab3Hcal`. -/
theorem ab3Hcal_def {l ι c R : Type*} [Fintype l] [DecidableEq l] [CommRing R]
    (H1_sq H_sq : ι → Matrix l l R) (H_rem : ι → Matrix l c R) :
    ab3Hcal H1_sq H_sq H_rem =
      horizConcat fun i ↦ H1_sq i * (H_sq i)⁻¹ * H_rem i := by rfl

section PinvSolver

variable {l ι c R : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype l] [Fintype ι] [Fintype c] [DecidableEq l]

/-- Closed-form Moore–Penrose pseudoinverse formula `\eqref{eq:W1_isol_Ab3}` (`main.tex` line 903)
for `W̌₁⁻¹ = ℋ ℋ† + [Θ₁ - H₀_{1,r} ... Θ_{Q₂} - H₀_{Q₂,r}] ℋ† + N_ℋ`. -/
noncomputable def ab3W1Inv (H0_sq H1_sq H_sq : ι → Matrix l l R) (H0_rem H_rem : ι → Matrix l c R)
    (N : Matrix l l R) : Matrix l l R :=
  let Hcal := ab3Hcal H1_sq H_sq H_rem
  Hcal * Hcal.pinv +
    horizConcat (fun i ↦ ab3Theta H0_sq H_sq H_rem i - H0_rem i) * Hcal.pinv + N

/-- Definitional expansion of `ab3W1Inv`. -/
theorem ab3W1Inv_def (H0_sq H1_sq H_sq : ι → Matrix l l R) (H0_rem H_rem : ι → Matrix l c R)
    (N : Matrix l l R) :
    ab3W1Inv H0_sq H1_sq H_sq H0_rem H_rem N =
      let Hcal := ab3Hcal H1_sq H_sq H_rem
      Hcal * Hcal.pinv +
        horizConcat (fun i ↦ ab3Theta H0_sq H_sq H_rem i - H0_rem i) * Hcal.pinv + N := by rfl

/-- Closed-form passive filter
`W̌_{i+1}⁻¹ = (H₀_{i,sq} + H₁_{i,sq} - W̌₁⁻¹ * H₁_{i,sq}) * H_{i+1,sq}⁻¹`. -/
noncomputable def ab3WiInv (H0_sq H1_sq H_sq : ι → Matrix l l R) (H0_rem H_rem : ι → Matrix l c R)
    (N : Matrix l l R) (i : ι) : Matrix l l R :=
  (H0_sq i + H1_sq i - ab3W1Inv H0_sq H1_sq H_sq H0_rem H_rem N * H1_sq i) * (H_sq i)⁻¹

/-- Definitional expansion of `ab3WiInv`. -/
theorem ab3WiInv_def (H0_sq H1_sq H_sq : ι → Matrix l l R) (H0_rem H_rem : ι → Matrix l c R)
    (N : Matrix l l R) (i : ι) :
    ab3WiInv H0_sq H1_sq H_sq H0_rem H_rem N i =
      (H0_sq i + H1_sq i - ab3W1Inv H0_sq H1_sq H_sq H0_rem H_rem N * H1_sq i) * (H_sq i)⁻¹ := by
  rfl

/-- Expansion of `ab3WiInv ... i * H_sq i` matching `\eqref{eq:Wi_Ab3}` (`main.tex` lines
908–915). -/
theorem ab3WiInv_mul_sq (H0_sq H1_sq H_sq : ι → Matrix l l R) (H0_rem H_rem : ι → Matrix l c R)
    (N : Matrix l l R) {i : ι} (hUnit : IsUnit (H_sq i)) :
    let Hcal := ab3Hcal H1_sq H_sq H_rem
    ab3WiInv H0_sq H1_sq H_sq H0_rem H_rem N i * H_sq i =
      H0_sq i +
        (horizConcat H0_rem * Hcal.pinv + 1 - Hcal * Hcal.pinv - N -
          horizConcat (ab3Theta H0_sq H_sq H_rem) * Hcal.pinv) * H1_sq i := by
  have hdet : IsUnit (H_sq i).det := (Matrix.isUnit_iff_isUnit_det _).mp hUnit
  intro Hcal
  rw [ab3WiInv_def, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one, ab3W1Inv_def]
  have hdiff : horizConcat (fun j ↦ ab3Theta H0_sq H_sq H_rem j - H0_rem j) =
      horizConcat (ab3Theta H0_sq H_sq H_rem) - horizConcat H0_rem := by ext _ ⟨_, _⟩; simp
  change H0_sq i + H1_sq i -
      (Hcal * Hcal.pinv +
        horizConcat (fun j ↦ ab3Theta H0_sq H_sq H_rem j - H0_rem j) * Hcal.pinv + N) *
        H1_sq i =
    H0_sq i + (horizConcat H0_rem * Hcal.pinv + 1 - Hcal * Hcal.pinv - N -
      horizConcat (ab3Theta H0_sq H_sq H_rem) * Hcal.pinv) * H1_sq i
  rw [hdiff, Matrix.sub_mul, Matrix.add_mul, Matrix.add_mul, Matrix.sub_mul, Matrix.sub_mul,
    Matrix.sub_mul, Matrix.sub_mul, Matrix.add_mul, Matrix.one_mul]
  abel

/-- **Appendix C base-step solver (`\eqref{eq:set_eq_Ab3_final_red}` ← `\eqref{eq:W1_isol_Ab3}` &
`\eqref{eq:Wi_Ab3}`, `main.tex` lines 895–916)**. -/
theorem ab3FinalRed_solved_by_pinv
    (H0_sq H1_sq H_sq : ι → Matrix l l R) (H0_rem H_rem : ι → Matrix l c R)
    (N : Matrix l l R) (hInj : Function.Injective (ab3Hcal H1_sq H_sq H_rem).mulVec)
    (hN : N * ab3Hcal H1_sq H_sq H_rem = 0) (hSq : ∀ i, IsUnit (H_sq i)) :
    ∀ i : ι,
      ab3W1Inv H0_sq H1_sq H_sq H0_rem H_rem N * H1_sq i +
          ab3WiInv H0_sq H1_sq H_sq H0_rem H_rem N i * H_sq i = H0_sq i + H1_sq i ∧
      ab3WiInv H0_sq H1_sq H_sq H0_rem H_rem N i * H_rem i = H0_rem i := by
  classical
  let Hcal := ab3Hcal H1_sq H_sq H_rem
  have hGramDet : IsUnit (Hcalᴴ * Hcal).det := (Matrix.isUnit_iff_isUnit_det _).mp
    ((Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective Hcal).mpr hInj)
  have hpinv_left : Hcal.pinv * Hcal = 1 := by
    rw [Matrix.pinv_eq_of_mulVec_injective hInj, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hGramDet]
  have hW1_Hcal : ab3W1Inv H0_sq H1_sq H_sq H0_rem H_rem N * Hcal =
      Hcal + horizConcat (fun j ↦ ab3Theta H0_sq H_sq H_rem j - H0_rem j) := by
    rw [ab3W1Inv_def]
    change (Hcal * Hcal.pinv +
        horizConcat (fun j ↦ ab3Theta H0_sq H_sq H_rem j - H0_rem j) * Hcal.pinv + N) *
          Hcal = _
    rw [Matrix.add_mul, Matrix.add_mul, Matrix.mul_assoc Hcal,
      Matrix.mul_assoc (horizConcat _), hpinv_left, hN, Matrix.mul_one, Matrix.mul_one,
      add_zero]
  intro i
  have hdet_i : IsUnit (H_sq i).det := (Matrix.isUnit_iff_isUnit_det _).mp (hSq i)
  refine ⟨by rw [ab3WiInv_def, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet_i,
    Matrix.mul_one]; abel, ?_⟩
  have hcol : ab3W1Inv H0_sq H1_sq H_sq H0_rem H_rem N * (H1_sq i * (H_sq i)⁻¹ * H_rem i) =
      H1_sq i * (H_sq i)⁻¹ * H_rem i + (ab3Theta H0_sq H_sq H_rem i - H0_rem i) := by
    ext a b
    have hab := congr_fun (congr_fun hW1_Hcal a) (i, b)
    have hlhs : (ab3W1Inv H0_sq H1_sq H_sq H0_rem H_rem N * Hcal) a (i, b) =
        (ab3W1Inv H0_sq H1_sq H_sq H0_rem H_rem N * (H1_sq i * (H_sq i)⁻¹ * H_rem i)) a b := by
      simp [Hcal, ab3Hcal_def, Matrix.mul_apply]
    rw [← hlhs, hab]; simp [Hcal, ab3Hcal_def]
  rw [ab3WiInv_def, Matrix.sub_mul, Matrix.add_mul, Matrix.sub_mul, Matrix.add_mul]
  change ab3Theta H0_sq H_sq H_rem i + H1_sq i * (H_sq i)⁻¹ * H_rem i -
      ab3W1Inv H0_sq H1_sq H_sq H0_rem H_rem N * H1_sq i * (H_sq i)⁻¹ * H_rem i = H0_rem i
  rw [show ab3W1Inv H0_sq H1_sq H_sq H0_rem H_rem N * H1_sq i * (H_sq i)⁻¹ * H_rem i =
    ab3W1Inv H0_sq H1_sq H_sq H0_rem H_rem N * (H1_sq i * (H_sq i)⁻¹ * H_rem i) by
      simp only [Matrix.mul_assoc], hcol]
  abel

end PinvSolver

end AppendixCReduction

/-! ### 3. Polynomial Cramer proof of Proposition 5 -/

section Proposition5Proof

private lemma map_mul_adjugate {m n R S : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CommRing S] (φ : R →+* S) (A : Matrix m n R) (B : Matrix n n R) :
    (A * B.adjugate).map φ = A.map φ * (B.map φ).adjugate := by
  rw [Matrix.map_mul, ← RingHom.mapMatrix_apply φ B.adjugate, RingHom.map_adjugate,
    RingHom.mapMatrix_apply]

private lemma isUnit_inv_of_det_ne_zero {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hdet : M.det ≠ 0) : IsUnit M⁻¹ ∧ (M⁻¹)⁻¹ = M := by
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  exact ⟨(Matrix.isUnit_iff_isUnit_det M⁻¹).mpr (Matrix.isUnit_nonsing_inv_det M hu),
    Matrix.inv_eq_right_inv (Matrix.nonsing_inv_mul M hu)⟩

private lemma ae_cramer_block_solve {p k α : Type} [Fintype p] [Fintype k]
    [DecidableEq p] [DecidableEq k] [Finite α] {L : ℕ}
    {β γ : α → Type} [∀ a, Fintype (β a)] [∀ a, Fintype (γ a)]
    (hcard : ∀ a, Fintype.card (β a × Fin L) = Fintype.card (γ a))
    (G_poly : ∀ a, β a → Matrix (Fin L) (γ a) (MvPolynomial (p × k) ℂ))
    (B_poly : ∀ a, Matrix (Fin L) (γ a) (MvPolynomial (p × k) ℂ))
    (hstar : ∃ ωstar : p × k → ℂ, ∀ a : α,
      (∑ b : β a, (G_poly a b).map (MvPolynomial.eval ωstar)) =
        (B_poly a).map (MvPolynomial.eval ωstar) ∧
      ∀ w : β a → Fin L → ℂ,
        (∑ b : β a, w b ᵥ* (G_poly a b).map (MvPolynomial.eval ωstar)) = 0 → w = 0) :
    ∀ᵐ ω ∂stdComplexGaussianMeasure p k,
      ∃ U : ∀ a, β a → Matrix (Fin L) (Fin L) ℂ, ∀ a : α,
        (∀ b : β a, IsUnit (U a b)⁻¹ ∧ ((U a b)⁻¹)⁻¹ = U a b) ∧
        (∑ b : β a, U a b * (G_poly a b).map (MvPolynomial.eval ω)) =
          (B_poly a).map (MvPolynomial.eval ω) := by
  classical
  cases nonempty_fintype α
  by_cases hL0 : L = 0
  · subst hL0
    refine Filter.Eventually.of_forall fun _ ↦ ⟨fun _ _ ↦ 1, fun _ ↦ ⟨fun _ ↦ by simp, ?_⟩⟩
    ext i _; exact Fin.elim0 i
  rw [ae_stdComplexGaussianMeasure_iff_ae_volume]
  let ec (a : α) : (β a × Fin L) ≃ γ a := Fintype.equivOfCardEq (hcard a)
  let M_of {R : Type} (a : α) (g : β a → Matrix (Fin L) (γ a) R) :
      Matrix (β a × Fin L) (β a × Fin L) R := Matrix.of fun (b, i) c' ↦ g b i (ec a c')
  let R_of {R : Type} (a : α) (r : Matrix (Fin L) (γ a) R) :
      Matrix (Fin L) (β a × Fin L) R := Matrix.of fun i c' ↦ r i (ec a c')
  let S_of {R : Type} [CommRing R] (a : α) (g : β a → Matrix (Fin L) (γ a) R)
      (r : Matrix (Fin L) (γ a) R) (b : β a) : Matrix (Fin L) (Fin L) R :=
    Matrix.of fun i i' ↦ (R_of a r * (M_of a g).adjugate) i (b, i')
  let P : MvPolynomial (p × k) ℂ :=
    ∏ a : α, ((M_of a (G_poly a)).det * ∏ b : β a, (S_of a (G_poly a) (B_poly a) b).det)
  have heval_P : ∀ ω, MvPolynomial.eval ω P =
      ∏ a : α, ((M_of a (fun b ↦ (G_poly a b).map (MvPolynomial.eval ω))).det *
        ∏ b : β a, (S_of a (fun b' ↦ (G_poly a b').map (MvPolynomial.eval ω))
          ((B_poly a).map (MvPolynomial.eval ω)) b).det) := fun ω ↦ by
    dsimp only [P]; rw [map_prod]; refine Finset.prod_congr rfl fun a _ ↦ ?_
    have hM : (M_of a (G_poly a)).map (MvPolynomial.eval ω) =
        M_of a (fun b ↦ (G_poly a b).map (MvPolynomial.eval ω)) := by ext ⟨_, _⟩ _; rfl
    have hR : (R_of a (B_poly a)).map (MvPolynomial.eval ω) =
        R_of a ((B_poly a).map (MvPolynomial.eval ω)) := by ext _ _; rfl
    have hU := map_mul_adjugate (MvPolynomial.eval ω) (R_of a (B_poly a)) (M_of a (G_poly a))
    rw [hR, hM] at hU; rw [map_mul, map_prod, RingHom.map_det, RingHom.mapMatrix_apply, hM]
    congr 1; refine Finset.prod_congr rfl fun b _ ↦ ?_
    rw [RingHom.map_det, RingHom.mapMatrix_apply]; congr 1
    ext i i'; exact congr_fun (congr_fun hU i) (b, i')
  have hP_ne : P ≠ 0 := by
    rcases hstar with ⟨ωstar, hstar⟩
    have hev_ne : MvPolynomial.eval ωstar P ≠ 0 := by
      rw [heval_P, Finset.prod_ne_zero_iff]; intro a _
      let g_st := fun b ↦ (G_poly a b).map (MvPolynomial.eval ωstar)
      let b_st := (B_poly a).map (MvPolynomial.eval ωstar)
      have hdet : (M_of a g_st).det ≠ 0 := by
        have hker : ∀ v : β a × Fin L → ℂ, v ᵥ* M_of a g_st = 0 → v = 0 := fun v hv ↦ by
          have hw : (fun b i ↦ v (b, i)) = 0 := (hstar a).2 _ (by
            ext col; have hc := congr_fun hv ((ec a).symm col)
            simpa only [M_of, Matrix.vecMul, dotProduct, Matrix.of_apply, Equiv.apply_symm_apply,
              Fintype.sum_prod_type, Finset.sum_apply, Pi.zero_apply] using hc)
          ext ⟨b, i⟩; exact congr_fun (congr_fun hw b) i
        have hinj : Function.Injective (M_of a g_st).vecMul := fun u v huv ↦ by
          dsimp only at huv
          exact sub_eq_zero.mp (hker (u - v) (by rw [Matrix.sub_vecMul, huv, sub_self]))
        have hrk := (Matrix.rank_eq_card_iff_vecMul_injective _).mpr hinj
        have hu := Matrix.mulVec_injective_iff_isUnit.mp
          ((Matrix.rank_eq_card_iff_mulVec_injective _).mp hrk)
        exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu)
      let OneRow : Matrix (Fin L) (β a × Fin L) ℂ := Matrix.of fun i (_, i') ↦
        if i = i' then 1 else 0
      have hOne : OneRow * M_of a g_st = R_of a b_st := by
        ext i c'
        simp only [OneRow, M_of, R_of, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply,
          ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
          ← Matrix.sum_apply]
        dsimp only [g_st, b_st]; rw [(hstar a).1]
      have hU_eq : R_of a b_st * (M_of a g_st).adjugate = (M_of a g_st).det • OneRow := by
        rw [← hOne, Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
      refine mul_ne_zero hdet (Finset.prod_ne_zero_iff.mpr fun b _ ↦ ?_)
      have hblk : S_of a g_st b_st b = (M_of a g_st).det • (1 : Matrix (Fin L) (Fin L) ℂ) := by
        ext i i'; have h1 := congr_fun (congr_fun hU_eq i) (b, i')
        dsimp only [S_of, Matrix.of_apply]; rw [h1]
        dsimp only [OneRow, Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply]
      rw [hblk, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
      exact pow_ne_zero L hdet
    intro h0; rw [h0, map_zero] at hev_ne; exact hev_ne rfl
  filter_upwards [ae_mvPolynomial_eval_ne_zero hP_ne] with ω hω
  rw [heval_P, Finset.prod_ne_zero_iff] at hω
  let g_ω (a : α) (b : β a) := (G_poly a b).map (MvPolynomial.eval ω)
  let b_ω (a : α) := (B_poly a).map (MvPolynomial.eval ω)
  let U (a : α) (b : β a) : Matrix (Fin L) (Fin L) ℂ :=
    (M_of a (g_ω a)).det⁻¹ • S_of a (g_ω a) (b_ω a) b
  refine ⟨U, fun a ↦ ?_⟩
  have ha := hω a (Finset.mem_univ a)
  have hd : (M_of a (g_ω a)).det ≠ 0 := left_ne_zero_of_mul ha
  have hs : ∀ b, (S_of a (g_ω a) (b_ω a) b).det ≠ 0 :=
    fun b ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha)) b (Finset.mem_univ b)
  refine ⟨fun b ↦ isUnit_inv_of_det_ne_zero ?_, ?_⟩
  · dsimp only [U]; rw [Matrix.det_smul, Fintype.card_fin]
    exact mul_ne_zero (pow_ne_zero L (inv_ne_zero hd)) (hs b)
  · have hprod_adj : ((M_of a (g_ω a)).det⁻¹ •
        (R_of a (b_ω a) * (M_of a (g_ω a)).adjugate)) * M_of a (g_ω a) = R_of a (b_ω a) := by
      rw [Matrix.smul_mul, Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.mul_smul, Matrix.mul_one,
        smul_smul, inv_mul_cancel₀ hd, one_smul]
    ext i col
    change (∑ b : β a, U a b * g_ω a b) i col = b_ω a i col
    have hij := congr_fun (congr_fun hprod_adj i) ((ec a).symm col)
    dsimp only [R_of, Matrix.of_apply] at hij; rw [Equiv.apply_symm_apply] at hij
    rw [← hij, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun i' _ ↦ ?_
    dsimp only [U, S_of, M_of, Matrix.smul_apply, Matrix.of_apply]; rw [Equiv.apply_symm_apply]

private lemma hasFullRank_combiningA3_of_panelSolve {Tp Φ L K : ℕ} (hTp : 0 < Tp) (hPhi : 0 < Φ)
    (H : Matrix ((Fin Tp ⊕ Fin Φ) × Fin L) (Fin K) ℂ)
    (V_proc : Fin (waxJ Tp Φ) → Matrix (Fin L) (Fin L) ℂ)
    (V_pas : Fin Φ → Fin (waxQ1 Tp Φ + 1) → Matrix (Fin L) (Fin L) ℂ)
    (hproc_inv : ∀ g, IsUnit (V_proc g)⁻¹ ∧ ((V_proc g)⁻¹)⁻¹ = V_proc g)
    (hpas_inv : ∀ r t, IsUnit (V_pas r t)⁻¹ ∧ ((V_pas r t)⁻¹)⁻¹ = V_pas r t)
    (heq : let V : Fin Tp ⊕ Fin Φ → Matrix (Fin L) (Fin L) ℂ := fun m ↦
        match (ab3PanelEquiv hTp hPhi).symm m with
        | Sum.inl () => -1
        | Sum.inr (Sum.inl g) => V_proc g
        | Sum.inr (Sum.inr (r, t)) => V_pas r t
      blockRowMatrix V * panelFaceSplit (reducedNullMatrix (tildeA3 ℂ Tp Φ)) H = 0) :
    HasFullRankWAXDecomp (combiningA3 ℂ Tp Φ L) H := by
  let V : Fin Tp ⊕ Fin Φ → Matrix (Fin L) (Fin L) ℂ := fun m ↦
    match (ab3PanelEquiv hTp hPhi).symm m with
    | Sum.inl () => -1
    | Sum.inr (Sum.inl g) => V_proc g
    | Sum.inr (Sum.inr (r, t)) => V_pas r t
  have hV_inv : ∀ m, IsUnit (V m)⁻¹ ∧ ((V m)⁻¹)⁻¹ = V m := fun m ↦ by
    obtain ⟨x, rfl⟩ := (ab3PanelEquiv hTp hPhi).surjective m
    rcases x with ⟨⟩ | (g | ⟨r, t⟩) <;> simp only [V, Equiv.symm_apply_apply]
    · exact isUnit_inv_of_det_ne_zero (by simp [Matrix.det_neg])
    · exact hproc_inv g
    · exact hpas_inv r t
  rw [combiningA3_def,
    hasFullRankWAXDecomp_kronecker_iff_faceSplit (isUnit_topPanelBlock_tildeA3 ℂ Tp Φ)]
  refine ⟨fun m ↦ (V m)⁻¹, fun m ↦ (hV_inv m).1, ?_⟩
  rwa [show (fun m ↦ ((V m)⁻¹)⁻¹) = V from funext fun m ↦ (hV_inv m).2]

private def equivColA {Q₁ L K : ℕ} (hK : K ≤ (Q₁ + 1) * L) :
    (Fin K ⊕ Fin ((Q₁ + 1) * L - K)) ≃ (Fin (Q₁ + 1) × Fin L) :=
  (finSumFinEquiv.trans (Fin.castOrderIso (by omega)).toEquiv).trans finProdFinEquiv.symm

private lemma ae_fullRank_subcaseA {Tp Φ L K : ℕ} (hTp : 0 < Tp) (hPhi : 0 < Φ)
    (hK : K ≤ (waxQ1 Tp Φ + 1) * L) :
    ∀ᵐ ω ∂stdComplexGaussianMeasure ((Fin Tp ⊕ Fin Φ) × Fin L) (Fin K),
      HasFullRankWAXDecomp (combiningA3 ℂ Tp Φ L) (entryToMatrix ω) := by
  let γ := Fin K ⊕ Fin ((waxQ1 Tp Φ + 1) * L - K)
  let G_poly (r : Fin Φ) (t : Fin (waxQ1 Tp Φ + 1)) :
      Matrix (Fin L) γ (MvPolynomial (((Fin Tp ⊕ Fin Φ) × Fin L) × Fin K) ℂ) :=
    Matrix.of fun i col ↦ match col with
      | Sum.inl j => MvPolynomial.C (ab3PassiveSign ℂ t) *
          MvPolynomial.X ((ab3PassivePanel hTp r t, i), j)
      | Sum.inr u => if (t, i) = equivColA hK (Sum.inr u) then 1 else 0
  let B_poly (r : Fin Φ) :
      Matrix (Fin L) γ (MvPolynomial (((Fin Tp ⊕ Fin Φ) × Fin L) × Fin K) ℂ) :=
    Matrix.of fun i col ↦ match col with
      | Sum.inl j =>
        if hJ : 0 < waxJ Tp Φ then
          MvPolynomial.X ((ab3RefPanel hTp, i), j) -
            MvPolynomial.X ((ab3ProcPanel hTp ⟨r.1 % waxJ Tp Φ, Nat.mod_lt r.1 hJ⟩, i), j)
        else MvPolynomial.X ((ab3RefPanel hTp, i), j)
      | Sum.inr u => if (equivColA hK (Sum.inr u)).2 = i then 1 else 0
  have hae := ae_cramer_block_solve (α := Fin Φ)
    (β := fun _ ↦ Fin (waxQ1 Tp Φ + 1)) (γ := fun _ ↦ γ)
    (fun _ ↦ by simp [γ]; omega) G_poly B_poly (by
      let ωstar : ((Fin Tp ⊕ Fin Φ) × Fin L) × Fin K → ℂ := fun (⟨m, i⟩, j) ↦
        match (ab3PanelEquiv hTp hPhi).symm m with
        | Sum.inl () => if (equivColA hK (Sum.inl j)).2 = i then 1 else 0
        | Sum.inr (Sum.inl _) => 0
        | Sum.inr (Sum.inr (_, t)) =>
          if (t, i) = equivColA hK (Sum.inl j) then ab3PassiveSign ℂ t else 0
      refine ⟨ωstar, fun r ↦ ?_⟩
      have hg_eq : ∀ t : Fin (waxQ1 Tp Φ + 1),
          (G_poly r t).map (MvPolynomial.eval ωstar) =
            Matrix.of fun i col ↦ if (t, i) = equivColA hK col then 1 else 0 := fun t ↦ by
        ext i (j | u) <;> dsimp only [G_poly, Matrix.map_apply, Matrix.of_apply]
        · simp [ωstar]
        · by_cases h : (t, i) = equivColA hK (Sum.inr u) <;> simp [h]
      have hb_eq : (B_poly r).map (MvPolynomial.eval ωstar) =
          Matrix.of fun i col ↦ if (equivColA hK col).2 = i then 1 else 0 := by
        ext i (j | u) <;> dsimp only [B_poly, Matrix.map_apply, Matrix.of_apply]
        · by_cases hJ : 0 < waxJ Tp Φ <;>
            simp only [hJ, ↓reduceDIte, map_sub, MvPolynomial.eval_X, ωstar,
              ab3PanelEquiv_symm_ref, ab3PanelEquiv_symm_proc, sub_zero]
        · by_cases h : (equivColA hK (Sum.inr u)).2 = i <;> simp [h]
      simp only [hg_eq, hb_eq]
      refine ⟨?_, fun w hw ↦ ?_⟩
      · ext i col
        rw [Matrix.sum_apply, Matrix.of_apply, Finset.sum_eq_single (equivColA hK col).1]
        · simp only [Matrix.of_apply]
          by_cases h : (equivColA hK col).2 = i
          · simp [h, show ((equivColA hK col).1, i) = equivColA hK col from Prod.ext rfl h.symm]
          · simp [h, show ((equivColA hK col).1, i) ≠ equivColA hK col from
              fun hp ↦ h (congr_arg Prod.snd hp).symm]
        · intro t _ ht; simp only [Matrix.of_apply]
          exact ite_eq_right_iff.mpr fun hp ↦ (ht (congr_arg Prod.fst hp)).elim
        · simp
      · ext t₀ i₀
        have hc := congr_fun hw ((equivColA hK).symm (t₀, i₀))
        simp only [Finset.sum_apply, Pi.zero_apply, Matrix.vecMul, dotProduct, Matrix.of_apply,
          Equiv.apply_symm_apply] at hc
        rw [Finset.sum_eq_single t₀] at hc
        · rw [Finset.sum_eq_single i₀] at hc
          · simpa using hc
          · intro i _ hi
            exact mul_eq_zero_of_right _
              (ite_eq_right_iff.mpr fun hp ↦ (hi (Prod.mk.inj hp).2).elim)
          · simp
        · intro t _ ht
          exact Finset.sum_eq_zero fun i _ ↦ mul_eq_zero_of_right _
            (ite_eq_right_iff.mpr fun hp ↦ (ht (Prod.mk.inj hp).1).elim)
        · simp)
  filter_upwards [hae] with ω ⟨U, hU⟩
  let H := entryToMatrix ω
  refine hasFullRank_combiningA3_of_panelSolve hTp hPhi H (fun _ ↦ 1) U
    (fun _ ↦ isUnit_inv_of_det_ne_zero (by simp)) (fun r t ↦ (hU r).1 t) ?_
  dsimp only
  rw [combiningA3_faceSplit_iff_rows hTp hPhi]; intro r
  simp only [ab3PanelEquiv_symm_ref, ab3PanelEquiv_symm_proc, ab3PanelEquiv_symm_passive,
    Matrix.neg_mul, Matrix.one_mul]
  have hrow : (∑ t : Fin (waxQ1 Tp Φ + 1), ab3PassiveSign ℂ t •
      (U r t * panelBlock H (ab3PassivePanel hTp r t))) =
      if hJ : 0 < waxJ Tp Φ then
        panelBlock H (ab3RefPanel hTp) -
          panelBlock H (ab3ProcPanel hTp ⟨r.1 % waxJ Tp Φ, Nat.mod_lt r.1 hJ⟩)
      else panelBlock H (ab3RefPanel hTp) := by
    ext i j; have hij := congr_fun (congr_fun (hU r).2 i) (Sum.inl j)
    have hlhs : (∑ b : Fin (waxQ1 Tp Φ + 1),
        U r b * (G_poly r b).map (MvPolynomial.eval ω)) i (Sum.inl j) =
        (∑ t : Fin (waxQ1 Tp Φ + 1), ab3PassiveSign ℂ t •
          (U r t * panelBlock H (ab3PassivePanel hTp r t))) i j := by
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
        Finset.mul_sum, G_poly, Matrix.map_apply, Matrix.of_apply, map_mul, MvPolynomial.eval_C,
        MvPolynomial.eval_X, panelBlock_apply, H, entryToMatrix_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [← hlhs, hij]; dsimp only [B_poly, Matrix.map_apply, Matrix.of_apply]
    split_ifs <;> simp [H]
  rw [hrow]; split_ifs with hJ
  · rw [Finset.sum_eq_single ⟨r.1 % waxJ Tp Φ, Nat.mod_lt r.1 hJ⟩]
    · simp
    · intro g _ hg
      simp only [show r.1 % waxJ Tp Φ ≠ g.1 from fun hv ↦ hg (Fin.ext hv.symm), ↓reduceIte]
    · simp
  · have hJ0 : waxJ Tp Φ = 0 := by omega
    rw [Finset.sum_eq_zero fun g _ ↦ Fin.elim0 (hJ0 ▸ g), add_zero, neg_add_cancel]

private def equivUserB {Q₁ L K : ℕ} (hK_gt : (Q₁ + 1) * L < K) :
    ((Fin (Q₁ + 1) × Fin L) ⊕ Fin (K - (Q₁ + 1) * L)) ≃ Fin K :=
  (Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans
    (finSumFinEquiv.trans (Fin.castOrderIso (by omega)).toEquiv)

private abbrev subcaseBBeta (Tp Φ : ℕ) (g : Fin (waxJ Tp Φ)) : Type :=
  Unit ⊕ (Fin (ab3GroupSize Tp Φ g) × Fin (waxQ1 Tp Φ + 1))

private abbrev subcaseBGamma (Tp Φ L K : ℕ) (g : Fin (waxJ Tp Φ)) : Type :=
  (Fin (ab3GroupSize Tp Φ g) × Fin K) ⊕
    Fin (L - ab3GroupSize Tp Φ g * (K - (waxQ1 Tp Φ + 1) * L))

private noncomputable def subcaseBGPoly {Tp Φ L K : ℕ} (hTp : 0 < Tp) (hPhi : 0 < Φ)
    (g : Fin (waxJ Tp Φ)) (b : subcaseBBeta Tp Φ g) :
    Matrix (Fin L) (subcaseBGamma Tp Φ L K g)
      (MvPolynomial (((Fin Tp ⊕ Fin Φ) × Fin L) × Fin K) ℂ) :=
  Matrix.of fun i col ↦ match b, col with
    | Sum.inl (), Sum.inl (_, j) => MvPolynomial.X ((ab3ProcPanel hTp g, i), j)
    | Sum.inr (s', t), Sum.inl (s, j) =>
      if s' = s then MvPolynomial.C (ab3PassiveSign ℂ t) *
        MvPolynomial.X ((ab3PassivePanel hTp (ab3GroupRow hPhi g s) t, i), j)
      else 0
    | Sum.inl (), Sum.inr u =>
      if i.1 = ab3GroupSize Tp Φ g * (K - (waxQ1 Tp Φ + 1) * L) + u.1 then 1 else 0
    | Sum.inr _, Sum.inr _ => 0

private noncomputable def subcaseBBPoly {Tp Φ L K : ℕ} (hTp : 0 < Tp)
    (g : Fin (waxJ Tp Φ)) :
    Matrix (Fin L) (subcaseBGamma Tp Φ L K g)
      (MvPolynomial (((Fin Tp ⊕ Fin Φ) × Fin L) × Fin K) ℂ) :=
  Matrix.of fun i col ↦ match col with
    | Sum.inl (_, j) => MvPolynomial.X ((ab3RefPanel hTp, i), j)
    | Sum.inr u =>
      if i.1 = ab3GroupSize Tp Φ g * (K - (waxQ1 Tp Φ + 1) * L) + u.1 then 1 else 0

private def subcaseBOmegaStar {Tp Φ L K : ℕ} (hTp : 0 < Tp) (hPhi : 0 < Φ)
    (hK_gt : (waxQ1 Tp Φ + 1) * L < K) : ((Fin Tp ⊕ Fin Φ) × Fin L) × Fin K → ℂ :=
  let r_rem := K - (waxQ1 Tp Φ + 1) * L
  fun (⟨m, i⟩, j) ↦
    match (ab3PanelEquiv hTp hPhi).symm m, (equivUserB hK_gt).symm j with
    | Sum.inl (), Sum.inl (t', i') => if 1 ≤ t'.1 ∧ i = i' then 1 else 0
    | Sum.inl (), Sum.inr _ => 0
    | Sum.inr (Sum.inl _), Sum.inl (t', i') => if t'.1 = 0 ∧ i = i' then -1 else 0
    | Sum.inr (Sum.inl _), Sum.inr _ => 0
    | Sum.inr (Sum.inr (_, t)), Sum.inl (t', i') =>
      ab3PassiveSign ℂ t * (if t = t' ∧ i = i' then 1 else 0)
    | Sum.inr (Sum.inr (r, t)), Sum.inr v =>
      ab3PassiveSign ℂ t *
        (if t.1 = 0 then (if i.1 = (r.1 / waxJ Tp Φ) * r_rem + v.1 then 1 else 0)
         else if t.1 = 1 then (if i.1 = (r.1 / waxJ Tp Φ) * r_rem + v.1 then -1 else 0)
         else 0)

private lemma subcaseBOmegaStar_pas {Tp Φ L K : ℕ} (hTp : 0 < Tp) (hPhi : 0 < Φ)
    (hK_gt : (waxQ1 Tp Φ + 1) * L < K) (g : Fin (waxJ Tp Φ))
    (s : Fin (ab3GroupSize Tp Φ g)) (t : Fin (waxQ1 Tp Φ + 1)) (i : Fin L) (j : Fin K) :
    ab3PassiveSign ℂ t *
        subcaseBOmegaStar hTp hPhi hK_gt ((ab3PassivePanel hTp (ab3GroupRow hPhi g s) t, i), j) =
      match (equivUserB hK_gt).symm j with
      | Sum.inl (t', i') => if t = t' ∧ i = i' then 1 else 0
      | Sum.inr v =>
        if t.1 = 0 then (if i.1 = s.1 * (K - (waxQ1 Tp Φ + 1) * L) + v.1 then 1 else 0)
        else if t.1 = 1 then (if i.1 = s.1 * (K - (waxQ1 Tp Φ + 1) * L) + v.1 then -1 else 0)
        else 0 := by
  simp only [subcaseBOmegaStar, ab3PanelEquiv_symm_passive]
  cases (equivUserB hK_gt).symm j with
  | inl _ => rw [← mul_assoc, ab3PassiveSign_mul_self, one_mul]
  | inr _ =>
    rw [← mul_assoc, ab3PassiveSign_mul_self, one_mul, (ab3GroupRow_mod_and_div hPhi g s).2]

private lemma subcaseB_witness_sum {Tp Φ L K : ℕ} (hQ1 : 1 ≤ waxQ1 Tp Φ)
    (hTp : 0 < Tp) (hPhi : 0 < Φ) (hK_gt : (waxQ1 Tp Φ + 1) * L < K) (g : Fin (waxJ Tp Φ)) :
    (∑ b : subcaseBBeta Tp Φ g,
        (subcaseBGPoly hTp hPhi g b).map (MvPolynomial.eval (subcaseBOmegaStar hTp hPhi hK_gt))) =
      (subcaseBBPoly hTp g).map (MvPolynomial.eval (subcaseBOmegaStar hTp hPhi hK_gt)) := by
  ext i col
  rw [Matrix.sum_apply, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_prod_type]
  rcases col with ⟨s, j⟩ | u
  · rw [Finset.sum_eq_single s]
    · dsimp only [subcaseBGPoly, subcaseBBPoly, Matrix.map_apply, Matrix.of_apply]
      simp only [↓reduceIte, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
        subcaseBOmegaStar_pas]
      simp only [subcaseBOmegaStar, ab3PanelEquiv_symm_proc, ab3PanelEquiv_symm_ref]
      rcases (equivUserB hK_gt).symm j with ⟨t', i'⟩ | v
      · rw [Finset.sum_eq_single t']
        · by_cases ht0 : t'.1 = 0 <;> by_cases hii : i = i' <;>
            simp [ht0, hii, show ¬ t'.1 = 0 → 1 ≤ t'.1 by omega]
        · intro t _ ht; simp [ht]
        · simp
      · rw [zero_add]
        let t₀ : Fin (waxQ1 Tp Φ + 1) := ⟨0, by omega⟩
        let t₁ : Fin (waxQ1 Tp Φ + 1) := ⟨1, by omega⟩
        have ht01 : t₀ ≠ t₁ := Fin.ne_of_val_ne (show (0 : ℕ) ≠ 1 by decide)
        rw [← Finset.sum_subset (Finset.subset_univ {t₀, t₁})]
        · rw [Finset.sum_pair ht01]
          by_cases h : i.1 = s.1 * (K - (waxQ1 Tp Φ + 1) * L) + v.1 <;> simp [t₀, t₁, h]
        · intro t _ ht; rw [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
          simp [show t.1 ≠ 0 from fun hv ↦ ht.1 (Fin.ext hv),
            show t.1 ≠ 1 from fun hv ↦ ht.2 (Fin.ext hv)]
    · intro x _ hx; simp [subcaseBGPoly, hx]
    · simp
  · simp [subcaseBGPoly, subcaseBBPoly]

private lemma subcaseB_witness {Tp Φ L K : ℕ} (hQ1 : 1 ≤ waxQ1 Tp Φ)
    (hTp : 0 < Tp) (hPhi : 0 < Φ) (hK_gt : (waxQ1 Tp Φ + 1) * L < K)
    (hrem : waxQ2FromJ Tp Φ * (K - (waxQ1 Tp Φ + 1) * L) ≤ L) :
    ∃ ωstar : ((Fin Tp ⊕ Fin Φ) × Fin L) × Fin K → ℂ, ∀ g : Fin (waxJ Tp Φ),
      (∑ b : subcaseBBeta Tp Φ g, (subcaseBGPoly hTp hPhi g b).map (MvPolynomial.eval ωstar)) =
        (subcaseBBPoly hTp g).map (MvPolynomial.eval ωstar) ∧
      ∀ w : subcaseBBeta Tp Φ g → Fin L → ℂ,
        (∑ b : subcaseBBeta Tp Φ g,
          w b ᵥ* (subcaseBGPoly hTp hPhi g b).map (MvPolynomial.eval ωstar)) = 0 → w = 0 := by
  let r_rem := K - (waxQ1 Tp Φ + 1) * L
  have hr_pos : 0 < r_rem := by omega
  let eK := equivUserB hK_gt
  let ωstar := subcaseBOmegaStar hTp hPhi hK_gt
  have hproc_star : ∀ (g : Fin (waxJ Tp Φ)) (i : Fin L) (j : Fin K),
      ωstar ((ab3ProcPanel hTp g, i), j) = match eK.symm j with
        | Sum.inl (t', i') => if t'.1 = 0 ∧ i = i' then -1 else 0
        | Sum.inr _ => 0 := fun g i j ↦ by
    simp only [ωstar, subcaseBOmegaStar, ab3PanelEquiv_symm_proc]; cases eK.symm j <;> rfl
  refine ⟨ωstar, fun g ↦ ⟨subcaseB_witness_sum hQ1 hTp hPhi hK_gt g, fun w hw ↦ ?_⟩⟩
  have hqg_rem : ab3GroupSize Tp Φ g * r_rem ≤ L :=
    (Nat.mul_le_mul_right _ (ab3GroupSize_pos_and_le hPhi g).2).trans hrem
  have hcol : ∀ col : subcaseBGamma Tp Φ L K g,
      (∑ x : Fin L, w (Sum.inl ()) x *
          (subcaseBGPoly hTp hPhi g (Sum.inl ())).map (MvPolynomial.eval ωstar) x col) +
        (∑ x : Fin (ab3GroupSize Tp Φ g), ∑ t : Fin (waxQ1 Tp Φ + 1), ∑ i : Fin L,
          w (Sum.inr (x, t)) i *
            (subcaseBGPoly hTp hPhi g (Sum.inr (x, t))).map (MvPolynomial.eval ωstar) i col) =
        0 := fun col ↦ by
    simpa only [Finset.sum_apply, Pi.zero_apply, Fintype.sum_sum_type, Fintype.sum_unique,
      Fintype.sum_prod_type, Matrix.vecMul, dotProduct] using congr_fun hw col
  have hw_pas : ∀ (s : Fin (ab3GroupSize Tp Φ g)) (t' : Fin (waxQ1 Tp Φ + 1)) (i' : Fin L),
      w (Sum.inr (s, t')) i' = if t'.1 = 0 then w (Sum.inl ()) i' else 0 := fun s t' i' ↦ by
    have hc := hcol (Sum.inl (s, eK (Sum.inl (t', i'))))
    dsimp only [subcaseBGPoly, Matrix.map_apply, Matrix.of_apply] at hc
    have hp1 : (∑ x : Fin L, w (Sum.inl ()) x *
        (MvPolynomial.eval ωstar)
          (MvPolynomial.X ((ab3ProcPanel hTp g, x), eK (Sum.inl (t', i'))))) =
        if t'.1 = 0 then -w (Sum.inl ()) i' else 0 := by
      rw [Finset.sum_eq_single i']
      · simp only [MvPolynomial.eval_X, hproc_star, Equiv.symm_apply_apply]
        by_cases ht0 : t'.1 = 0 <;> simp [ht0]
      · intro x _ hx; simp [hproc_star, hx]
      · simp
    have hp2 : (∑ x : Fin (ab3GroupSize Tp Φ g), ∑ t : Fin (waxQ1 Tp Φ + 1), ∑ i : Fin L,
        w (Sum.inr (x, t)) i * (MvPolynomial.eval ωstar)
          (if x = s then MvPolynomial.C (ab3PassiveSign ℂ t) *
            MvPolynomial.X ((ab3PassivePanel hTp (ab3GroupRow hPhi g s) t, i),
              eK (Sum.inl (t', i'))) else 0)) = w (Sum.inr (s, t')) i' := by
      rw [Finset.sum_eq_single s]
      · rw [Finset.sum_eq_single t']
        · rw [Finset.sum_eq_single i']
          · simp [ωstar, subcaseBOmegaStar_pas, eK]
          · intro i _ hi; simp [ωstar, subcaseBOmegaStar_pas, eK, hi]
          · simp
        · intro t _ ht
          exact Finset.sum_eq_zero fun _ _ ↦ by simp [ωstar, subcaseBOmegaStar_pas, eK, ht]
        · simp
      · intro x _ hx; simp [hx]
      · simp
    rw [hp1, hp2] at hc; split_ifs at hc ⊢ with ht0
    · exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg, add_comm] using hc)
    · simpa using hc
  have hw_proc : ∀ i : Fin L, w (Sum.inl ()) i = 0 := fun i ↦ by
    by_cases hi : i.1 < ab3GroupSize Tp Φ g * r_rem
    · let s : Fin (ab3GroupSize Tp Φ g) :=
        ⟨i.1 / r_rem, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
      let v : Fin r_rem := ⟨i.1 % r_rem, Nat.mod_lt i.1 hr_pos⟩
      have hval : s.1 * r_rem + v.1 = i.1 := by
        dsimp only [s, v]; have := Nat.mod_add_div i.1 r_rem; rw [mul_comm (i.1 / r_rem)]; omega
      have hc := hcol (Sum.inl (s, eK (Sum.inr v)))
      dsimp only [subcaseBGPoly, Matrix.map_apply, Matrix.of_apply] at hc
      simp only [MvPolynomial.eval_X, hproc_star, Equiv.symm_apply_apply, mul_zero,
        Finset.sum_const_zero, zero_add, hw_pas] at hc
      rw [Finset.sum_eq_single s] at hc
      · rw [Finset.sum_eq_single ⟨0, by omega⟩] at hc
        · rw [Finset.sum_eq_single i] at hc
          · simpa [ωstar, subcaseBOmegaStar_pas, eK, r_rem, hval] using hc
          · intro x _ hx; simp [ωstar, subcaseBOmegaStar_pas, eK,
              show x.1 ≠ s.1 * (K - (waxQ1 Tp Φ + 1) * L) + v.1 from
                fun hv ↦ hx (Fin.ext (hv.trans hval))]
          · simp
        · intro t _ ht; simp [show t.1 ≠ 0 from fun hv ↦ ht (Fin.ext hv)]
        · simp
      · intro x _ hx; simp [hx]
      · simp
    · let u : Fin (L - ab3GroupSize Tp Φ g * r_rem) :=
        ⟨i.1 - ab3GroupSize Tp Φ g * r_rem, by omega⟩
      have hval : ab3GroupSize Tp Φ g * r_rem + u.1 = i.1 := by dsimp only [u]; omega
      have hc := hcol (Sum.inr u)
      dsimp only [subcaseBGPoly, Matrix.map_apply, Matrix.of_apply] at hc
      simp only [map_zero, mul_zero, Finset.sum_const_zero, add_zero] at hc
      rw [Finset.sum_eq_single i] at hc
      · simpa [r_rem, hval] using hc
      · intro x _ hx; simp [r_rem, show x.1 ≠ ab3GroupSize Tp Φ g * r_rem + u.1 from
          fun hv ↦ hx (Fin.ext (hv.trans hval))]
      · simp
  ext b i; rcases b with ⟨⟩ | ⟨s, t⟩
  · exact hw_proc i
  · rw [hw_pas, hw_proc]; simp

private lemma ae_fullRank_subcaseB {Tp Φ L K : ℕ} (hQ1 : 1 ≤ waxQ1 Tp Φ) (hJ : 0 < waxJ Tp Φ)
    (hK_gt : (waxQ1 Tp Φ + 1) * L < K)
    (hrem : waxQ2FromJ Tp Φ * (K - (waxQ1 Tp Φ + 1) * L) ≤ L) :
    ∀ᵐ ω ∂stdComplexGaussianMeasure ((Fin Tp ⊕ Fin Φ) × Fin L) (Fin K),
      HasFullRankWAXDecomp (combiningA3 ℂ Tp Φ L) (entryToMatrix ω) := by
  obtain ⟨hPhi, hTp1⟩ := pos_and_one_lt_of_one_le_waxQ1 hQ1
  have hTp : 0 < Tp := by omega
  let r_rem := K - (waxQ1 Tp Φ + 1) * L
  have hcard : ∀ g,
      Fintype.card (subcaseBBeta Tp Φ g × Fin L) = Fintype.card (subcaseBGamma Tp Φ L K g) :=
    fun g ↦ by
      have hqg_rem : ab3GroupSize Tp Φ g * r_rem ≤ L :=
        (Nat.mul_le_mul_right _ (ab3GroupSize_pos_and_le hPhi g).2).trans hrem
      simp only [subcaseBBeta, subcaseBGamma, Fintype.card_prod, Fintype.card_sum,
        Fintype.card_unique, Fintype.card_fin]
      have hK_split : K = (waxQ1 Tp Φ + 1) * L + r_rem := by omega
      calc (1 + ab3GroupSize Tp Φ g * (waxQ1 Tp Φ + 1)) * L
          = ab3GroupSize Tp Φ g * ((waxQ1 Tp Φ + 1) * L) +
              (ab3GroupSize Tp Φ g * r_rem + (L - ab3GroupSize Tp Φ g * r_rem)) := by
              rw [show (1 + ab3GroupSize Tp Φ g * (waxQ1 Tp Φ + 1)) * L =
                ab3GroupSize Tp Φ g * ((waxQ1 Tp Φ + 1) * L) + L by ring]; omega
        _ = ab3GroupSize Tp Φ g * K + (L - ab3GroupSize Tp Φ g * r_rem) := by
              rw [← add_assoc, ← mul_add, ← hK_split]
  filter_upwards [ae_cramer_block_solve hcard (subcaseBGPoly hTp hPhi) (subcaseBBPoly hTp)
    (subcaseB_witness hQ1 hTp hPhi hK_gt hrem)] with ω ⟨U, hU⟩
  let H := entryToMatrix ω
  let V_pas (r : Fin Φ) (t : Fin (waxQ1 Tp Φ + 1)) :=
    let gs := (ab3GroupRowEquiv hPhi hJ).symm r
    U gs.1 (Sum.inr (gs.2, t))
  refine hasFullRank_combiningA3_of_panelSolve hTp hPhi H (fun g ↦ U g (Sum.inl ())) V_pas
    (fun g ↦ (hU g).1 (Sum.inl ()))
    (fun r t ↦ (hU ((ab3GroupRowEquiv hPhi hJ).symm r).1).1 (Sum.inr (_, t))) ?_
  dsimp only
  rw [combiningA3_faceSplit_iff_groups hTp hPhi hJ]; intro g s
  simp only [ab3PanelEquiv_symm_ref, ab3PanelEquiv_symm_proc, ab3PanelEquiv_symm_passive,
    Matrix.neg_mul, Matrix.one_mul, neg_neg]
  have hV_pas : ∀ t : Fin (waxQ1 Tp Φ + 1), V_pas (ab3GroupRow hPhi g s) t =
      U g (Sum.inr (s, t)) := fun t ↦ by
    dsimp only [V_pas]
    have hgs : (ab3GroupRowEquiv hPhi hJ).symm (ab3GroupRow hPhi g s) = ⟨g, s⟩ :=
      (ab3GroupRowEquiv hPhi hJ).left_inv ⟨g, s⟩
    rw [hgs]
  ext i j
  have hij := congr_fun (congr_fun (hU g).2 i) (Sum.inl (s, j))
  have hrhs : (subcaseBBPoly (K := K) hTp g).map (MvPolynomial.eval ω) i (Sum.inl (s, j)) =
      panelBlock H (ab3RefPanel hTp) i j := by simp [subcaseBBPoly, H]
  rw [hrhs, Matrix.sum_apply, Fintype.sum_sum_type, Fintype.sum_unique,
    Fintype.sum_prod_type] at hij
  have hp1 : (U g (Sum.inl ()) *
      (subcaseBGPoly (K := K) hTp hPhi g (Sum.inl ())).map (MvPolynomial.eval ω)) i
        (Sum.inl (s, j)) = (U g (Sum.inl ()) * panelBlock H (ab3ProcPanel hTp g)) i j := by
    simp [Matrix.mul_apply, subcaseBGPoly, H]
  have hp2 : (∑ s' : Fin (ab3GroupSize Tp Φ g), ∑ t : Fin (waxQ1 Tp Φ + 1),
      (U g (Sum.inr (s', t)) *
        (subcaseBGPoly (K := K) hTp hPhi g (Sum.inr (s', t))).map (MvPolynomial.eval ω)) i
          (Sum.inl (s, j))) =
      (∑ t : Fin (waxQ1 Tp Φ + 1), ab3PassiveSign ℂ t •
        (V_pas (ab3GroupRow hPhi g s) t *
          panelBlock H (ab3PassivePanel hTp (ab3GroupRow hPhi g s) t))) i j := by
    rw [Finset.sum_eq_single s, Matrix.sum_apply]
    · refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [hV_pas t, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.mul_apply,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i' _ ↦ ?_
      simp only [subcaseBGPoly, Matrix.map_apply, Matrix.of_apply, ↓reduceIte, map_mul,
        MvPolynomial.eval_C, MvPolynomial.eval_X, panelBlock_apply, H, entryToMatrix_apply]
      ring
    · intro s' _ hs'
      exact Finset.sum_eq_zero fun _ _ ↦ by simp [Matrix.mul_apply, subcaseBGPoly, hs']
    · simp
  rw [hp1, hp2] at hij; exact (Matrix.add_apply _ _ i j).trans hij

/-- **Proposition 5 (`\label{prop:Ab3}`, `main.tex` lines 424–446)**: For `Q₁ = waxQ1 Tp Φ ≥ 1`,
`0 < waxJ Tp Φ`, and `L ≥ K / (1 + Q₁ + 1 / Q₂)` (`Q₂ = waxQ2FromJ Tp Φ = ⌈Φ / J⌉`),
`combiningA3 ℂ Tp Φ L` is valid for WAX decomposition and almost surely admits a full-rank WAX
decomposition with any prescribed invertible first panel filter `W₁`. -/
theorem prop_Ab3 {Tp Φ K L : ℕ} (hQ1 : 1 ≤ waxQ1 Tp Φ) (hJ : 0 < waxJ Tp Φ)
    (hcond : (K : ℝ) / (1 + (waxQ1 Tp Φ : ℝ) + 1 / (waxQ2FromJ Tp Φ : ℝ)) ≤ L) :
    IsValidWAXCombining (Fin K) (combiningA3 ℂ Tp Φ L) ∧
      ∀ᵐ ω ∂stdComplexGaussianMeasure ((Fin Tp ⊕ Fin Φ) × Fin L) (Fin K),
        ∀ W₁ : Matrix (Fin L) (Fin L) ℂ, IsUnit W₁ →
          ∃ W X, W (Sum.inl ⟨0, Nat.zero_lt_of_lt (pos_and_one_lt_of_one_le_waxQ1 hQ1).2⟩) = W₁ ∧
            (∀ m, IsUnit (W m)) ∧
            IsWAXDecomp (combiningA3 ℂ Tp Φ L) (entryToMatrix ω) W X := by
  let hTp : 0 < Tp := Nat.zero_lt_of_lt (pos_and_one_lt_of_one_le_waxQ1 hQ1).2
  have hPhi : 0 < Φ := (pos_and_one_lt_of_one_le_waxQ1 hQ1).1
  have hae_full : ∀ᵐ ω ∂stdComplexGaussianMeasure ((Fin Tp ⊕ Fin Φ) × Fin L) (Fin K),
      HasFullRankWAXDecomp (combiningA3 ℂ Tp Φ L) (entryToMatrix ω) := by
    by_cases hK : K ≤ (waxQ1 Tp Φ + 1) * L
    · exact ae_fullRank_subcaseA hTp hPhi hK
    · exact ((cond_Ab3_iff_cases hPhi hJ).mp hcond).elim (fun h1 ↦ (hK h1).elim)
        (ae_fullRank_subcaseB hQ1 hJ (Nat.lt_of_not_ge hK))
  refine ⟨(isValidWAXCombining_def _ _).mpr (hae_full.mono fun _ hfull ↦ hfull.hasWAXDecomp), ?_⟩
  filter_upwards [hae_full] with ω hfull W₁ hW₁
  rw [combiningA3_def] at hfull ⊢
  exact hasFullRankWAXDecomp_kronecker_arbitrary_panel hfull (Sum.inl ⟨0, hTp⟩) hW₁

/-- **Degenerate `J = 0` companion to Proposition 5 (`main.tex` line 448)**: When `waxJ Tp Φ = 0`
(`Φ ∣ Tp - 1`, where `combiningA3` coincides with `combiningA1`) and `L ≥ K / (1 + Q₁)`,
`combiningA3 ℂ Tp Φ L` is valid and admits an arbitrary invertible `W₁` almost everywhere. -/
theorem prop_Ab3_of_waxJ_eq_zero {Tp Φ K L : ℕ} (hTp : 0 < Tp) (hPhi : 0 < Φ)
    (hJ0 : waxJ Tp Φ = 0) (hcond : (K : ℝ) / (1 + (waxQ1 Tp Φ : ℝ)) ≤ L) :
    combiningA3 ℂ Tp Φ L = combiningA1 ℂ Tp Φ L ∧
      IsValidWAXCombining (Fin K) (combiningA3 ℂ Tp Φ L) ∧
      ∀ᵐ ω ∂stdComplexGaussianMeasure ((Fin Tp ⊕ Fin Φ) × Fin L) (Fin K),
        ∀ W₁ : Matrix (Fin L) (Fin L) ℂ, IsUnit W₁ →
          ∃ W X, W (Sum.inl ⟨0, hTp⟩) = W₁ ∧ (∀ m, IsUnit (W m)) ∧
            IsWAXDecomp (combiningA3 ℂ Tp Φ L) (entryToMatrix ω) W X := by
  have heqA : combiningA3 ℂ Tp Φ L = combiningA1 ℂ Tp Φ L := by
    rw [combiningA3_def, combiningA1_def, tildeA3_def, tildeA1_def,
      tildeAB3_eq_tildeAB1_of_waxJ_eq_zero ℂ hJ0]
  have hK : K ≤ (waxQ1 Tp Φ + 1) * L := by
    rw [div_le_iff₀ (by positivity)] at hcond
    exact_mod_cast (show (K : ℝ) ≤ (((waxQ1 Tp Φ + 1) * L : ℕ) : ℝ) by push_cast; linarith)
  have hae_full := ae_fullRank_subcaseA (K := K) hTp hPhi hK
  refine ⟨heqA, (isValidWAXCombining_def _ _).mpr
    (hae_full.mono fun _ hfull ↦ hfull.hasWAXDecomp), ?_⟩
  filter_upwards [hae_full] with ω hfull W₁ hW₁
  rw [combiningA3_def] at hfull ⊢
  exact hasFullRankWAXDecomp_kronecker_arbitrary_panel hfull (Sum.inl ⟨0, hTp⟩) hW₁

/-- Concrete non-vacuity witness (`Mp = 9, Tp = 6, Φ = 3, Q₁ = 1, J = 2, Q₂ = 2, K = 5, L = 2`)
in the genuinely hybrid regime where Proposition 3's bound `K / (1 + Q₁) ≤ L` fails (`2 < 5 / 2`).
-/
theorem prop_Ab3_witness :
    1 ≤ waxQ1 6 3 ∧ 0 < waxJ 6 3 ∧
      (5 : ℝ) / (1 + (waxQ1 6 3 : ℝ) + 1 / (waxQ2FromJ 6 3 : ℝ)) ≤ (2 : ℝ) ∧
      (2 : ℝ) < (5 : ℝ) / (1 + (waxQ1 6 3 : ℝ)) ∧
      IsValidWAXCombining (Fin 5) (combiningA3 ℂ 6 3 2) := by
  have hQ1_val : waxQ1 6 3 = 1 := by rw [waxQ1_def]
  have hJ_val : waxJ 6 3 = 2 := by rw [waxJ_def, hQ1_val]
  have hQ2_val : waxQ2FromJ 6 3 = 2 := by rw [waxQ2FromJ_def, hJ_val]
  have hcond : (5 : ℝ) / (1 + (waxQ1 6 3 : ℝ) + 1 / (waxQ2FromJ 6 3 : ℝ)) ≤ (2 : ℝ) := by
    rw [hQ1_val, hQ2_val]; norm_num
  exact ⟨by omega, by omega, hcond, by rw [hQ1_val]; norm_num,
    (prop_Ab3 (by omega) (by omega) hcond).1⟩

end Proposition5Proof

end Papers.arxiv_2309_04297
