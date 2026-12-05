module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iswar Mahato, M. Rajesh Kannan, "Extremal
   problems for the eccentricity matrices of complements of trees", arXiv:2301.01708 (v1),
   https://arxiv.org/abs/2301.01708. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01708.LowerTreeEnergyOrdering

import PaperLib.Combinatorics.DistanceSpectrum.Barbell
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Extremal $\mathcal{E}$-Energy of Complements of Trees

This module formalizes Section 5 (items 5.1–5.3) and the Appendix Table 1 small-order analysis of
Iswar Mahato and M. Rajesh Kannan, *Extremal problems for the eccentricity matrices of complements
of trees* (`arXiv:2301.01708v1`), under standard Lean axioms:

1. **Diameter-$3$ $\mathcal{E}$-energy ordering and extremal corollaries**: strict increasing
   monotonicity of $E_{\mathcal{E}}((T_{n,3}^{a, n - 4 - a})^c)$ along
   $0 \le a \le \lfloor (n - 4) / 2 \rfloor$, closed-form evaluations at $a = 0$ and
   $a = \lfloor (n - 4) / 2 \rfloor$, and unique minimization and maximization of
   $E_{\mathcal{E}}(T^c)$ among trees of diameter $3$.
2. **Exact $\mathcal{E}$-spectrum and $\mathcal{E}$-energy of $(T_{n,4}^{0, n - 5})^c$**: exact
   $\mathcal{E}$-spectrum multiset and closed-form identity
   $E_{\mathcal{E}}((T_{n,4}^{0, n - 5})^c) = 2\sqrt{4(n - 1) + 8\sqrt{2n - 7}}$ for all
   $n \ge 5$.
3. **Global minimum $\mathcal{E}$-energy among tree complements**: sharp unique minimization by
   $(T_{n,3}^{0, n - 4})^c$ for $n = 4$ and all $n \ge 7$ (including $n = 8$), together with
   explicit counterexamples at $n = 5$ and $n = 6$ and exact global minimizers $P_5^c$ ($n = 5$)
   and $(T_{6,4}^{0,1})^c$ ($n = 6$).
4. **Global maximum $\mathcal{E}$-energy among tree complements**: sharp unique maximization by
   $P_n^c$ for $n = 4$ and all $n \ge 6$, together with the $n = 5$ counterexample and exact global
   maximizer $(T_{5,3}^{0,1})^c$.

## Main declarations

- **Diameter-$3$ $\mathcal{E}$-energy ordering & corollaries**:
  `eccEnergy_compl_treeT3_strictMono`, `eccEnergy_compl_treeT3_zero_eq`,
  `eccEnergy_compl_treeT3_balanced_eq`, `eccEnergy_compl_ge_of_diam_eq_three`,
  `eccEnergy_compl_eq_min_diam_three_iff`, `eccEnergy_compl_le_of_diam_eq_three`,
  `eccEnergy_compl_eq_max_diam_three_iff`.
- **Spectrum & $\mathcal{E}$-energy of $(T_{n,4}^{0, n - 5})^c$**:
  `eccSpectrumMultiset_compl_endStarTree_four_zero_sub_five`,
  `eccEnergy_compl_endStarTree_four_zero_sub_five`.
- **Global minimum $\mathcal{E}$-energy & $n = 5, 6$ exact minimizers**:
  `eccEnergy_compl_ge_treeT3_zero`, `eccEnergy_compl_eq_treeT3_zero_iff`,
  `counterexample_thm_5_2_and_5_3_order_five`, `eccEnergy_compl_min_order_five`,
  `eccEnergy_compl_eq_min_order_five_iff`, `counterexample_thm_5_2_order_six`,
  `eccEnergy_compl_min_order_six`, `eccEnergy_compl_eq_min_order_six_iff`.
- **Global maximum $\mathcal{E}$-energy & $n = 5$ exact maximizer**:
  `eccEnergy_compl_le_pathGraph`, `eccEnergy_compl_eq_pathGraph_iff`,
  `eccEnergy_compl_max_order_five`, `eccEnergy_compl_eq_max_order_five_iff`.

## Source correspondence

- Theorem 5.1 (`\label{comple-energy-ordering}`, `24-12-22.tex` lines 459–476):
  `eccEnergy_compl_treeT3_strictMono`, `eccEnergy_compl_treeT3_zero_eq`,
  `eccEnergy_compl_treeT3_balanced_eq`.
- Corollary 5.1 (`\label{min-ener-diam3}`, lines 480–496):
  `eccEnergy_compl_ge_of_diam_eq_three`, `eccEnergy_compl_eq_min_diam_three_iff`.
- Corollary 5.2 (`\label{max-ener-diam3}`, lines 500–536):
  `eccEnergy_compl_le_of_diam_eq_three`, `eccEnergy_compl_eq_max_diam_three_iff`.
- Lemma 5.1 (`\label{comple-energy-411}`, lines 548–598):
  `eccSpectrumMultiset_compl_endStarTree_four_zero_sub_five`,
  `eccEnergy_compl_endStarTree_four_zero_sub_five`.
- Theorem 5.2 (`\label{complement-min-energy}`, lines 601–612) & Appendix (`\label{tab1}`,
  lines 676–701): `eccEnergy_compl_ge_treeT3_zero`, `eccEnergy_compl_eq_treeT3_zero_iff`,
  `counterexample_thm_5_2_and_5_3_order_five`, `eccEnergy_compl_min_order_five`,
  `eccEnergy_compl_eq_min_order_five_iff`, `counterexample_thm_5_2_order_six`,
  `eccEnergy_compl_min_order_six`, `eccEnergy_compl_eq_min_order_six_iff`.
- Theorem 5.3 (`\label{comple-max-energy}`, lines 616–655) & Appendix (`\label{tab1}`,
  lines 676–701): `eccEnergy_compl_le_pathGraph`, `eccEnergy_compl_eq_pathGraph_iff`,
  `eccEnergy_compl_max_order_five`, `eccEnergy_compl_eq_max_order_five_iff`.
-/

public section

open SimpleGraph Polynomial
open scoped Finset Matrix

namespace Papers.arxiv_2301_01708

/-! ### 1. Diameter-$3$ $\mathcal{E}$-Energy Ordering and Extremal Corollaries -/

section DiamThreeEnergy

private def complIsoOfIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    Gᶜ ≃g Hᶜ where
  toEquiv := φ.toEquiv
  map_rel_iff' := by simp [compl_adj, φ.map_adj_iff, φ.injective.eq_iff]

/-- **Strict increasing ordering of $E_{\mathcal{E}}((T_{n,3}^{a,b})^c)$**: if
`a₁ + b₁ = n - 4`, `a₂ + b₂ = n - 4`, `a₂ ≤ b₂`, and `a₁ < a₂`, then
`eccEnergy (treeT3 a₁ b₁)ᶜ < eccEnergy (treeT3 a₂ b₂)ᶜ`. -/
theorem eccEnergy_compl_treeT3_strictMono {n a₁ b₁ a₂ b₂ : ℕ}
    (hab₁ : a₁ + b₁ = n - 4) (hab₂ : a₂ + b₂ = n - 4)
    (hle₂ : a₂ ≤ b₂) (hlt : a₁ < a₂) :
    eccEnergy (treeT3 a₁ b₁)ᶜ < eccEnergy (treeT3 a₂ b₂)ᶜ := by
  rw [treeT3_def, eccEnergy_compl_endStarTree_three, eccEnergy_compl_endStarTree_three]
  have hsum : (a₁ + b₁ + 4 : ℝ) = (a₂ + b₂ + 4 : ℝ) := by
    have : a₁ + b₁ = a₂ + b₂ := hab₁.trans hab₂.symm
    exact_mod_cast congrArg (· + 4) this
  have hprod : (a₁ + 1 : ℝ) * (b₁ + 1 : ℝ) < (a₂ + 1 : ℝ) * (b₂ + 1 : ℝ) := by
    have hnat : (a₁ + 1) * (b₁ + 1) < (a₂ + 1) * (b₂ + 1) := by
      have hsum_nat : a₁ + b₁ = a₂ + b₂ := hab₁.trans hab₂.symm
      nlinarith
    exact_mod_cast hnat
  have hsqrt_lt :
      Real.sqrt ((a₁ + 1 : ℝ) * (b₁ + 1 : ℝ)) < Real.sqrt ((a₂ + 1 : ℝ) * (b₂ + 1 : ℝ)) :=
    Real.sqrt_lt_sqrt (by positivity) hprod
  have houter_lt :
      Real.sqrt (4 * (a₁ + b₁ + 4 : ℝ) + 1 + 8 * Real.sqrt ((a₁ + 1 : ℝ) * (b₁ + 1 : ℝ))) <
        Real.sqrt (4 * (a₂ + b₂ + 4 : ℝ) + 1 + 8 * Real.sqrt ((a₂ + 1 : ℝ) * (b₂ + 1 : ℝ))) :=
    Real.sqrt_lt_sqrt (by positivity) (by linarith)
  linarith

/-- Closed-form evaluation of `eccEnergy (treeT3 0 (n - 4))ᶜ` for `4 ≤ n`:
`2 * √(4n + 1 + 8√(n - 3))`. -/
theorem eccEnergy_compl_treeT3_zero_eq {n : ℕ} (hn : 4 ≤ n) :
    eccEnergy (treeT3 0 (n - 4))ᶜ =
      2 * Real.sqrt (4 * (n : ℝ) + 1 + 8 * Real.sqrt ((n : ℝ) - 3)) := by
  rw [treeT3_def, eccEnergy_compl_endStarTree_three]
  have hnb : ((n - 4 : ℕ) : ℝ) = (n : ℝ) - 4 := by rw [Nat.cast_sub hn]; norm_num
  simp only [Nat.cast_zero, zero_add, one_mul, hnb]
  congr 1; congr 1
  rw [show (n : ℝ) - 4 + 1 = (n : ℝ) - 3 by ring]
  ring

/-- Parity closed-form evaluation of `eccEnergy (treeT3 ((n - 4) / 2) ((n - 3) / 2))ᶜ` for
`4 ≤ n`: `2 * √(8n - 7)` when `n` is even, and `2 * √(4n + 1 + 4√(n^2 - 4n + 3))` when `n` is
odd. -/
theorem eccEnergy_compl_treeT3_balanced_eq {n : ℕ} (hn : 4 ≤ n) :
    eccEnergy (treeT3 ((n - 4) / 2) ((n - 3) / 2))ᶜ =
      if Even n then
        2 * Real.sqrt (8 * (n : ℝ) - 7)
      else
        2 * Real.sqrt
          (4 * (n : ℝ) + 1 + 4 * Real.sqrt ((n : ℝ) ^ 2 - 4 * (n : ℝ) + 3)) := by
  rw [treeT3_def, eccEnergy_compl_endStarTree_three]
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hev : Even n := ⟨k, hk⟩
    simp only [hev, ↓reduceIte]
    have ha : (n - 4) / 2 = k - 2 := by omega
    have hb : (n - 3) / 2 = k - 2 := by omega
    have hk2 : 2 ≤ k := by omega
    have hnk : (n : ℝ) = 2 * (k : ℝ) := by
      have : n = 2 * k := by omega
      exact_mod_cast this
    have hak : (((n - 4) / 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
      rw [ha, Nat.cast_sub hk2]; norm_num
    have hbk : (((n - 3) / 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
      rw [hb, Nat.cast_sub hk2]; norm_num
    have hk1_nn : (0 : ℝ) ≤ (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk2
      linarith
    rw [hak, hbk, hnk]
    congr 1; congr 1
    have hsq : ((k : ℝ) - 2 + 1) * ((k : ℝ) - 2 + 1) = ((k : ℝ) - 1) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq hk1_nn]
    ring
  · have hnev : ¬ Even n := Nat.not_even_iff_odd.mpr ⟨k, hk⟩
    simp only [hnev, ↓reduceIte]
    have ha : (n - 4) / 2 = k - 2 := by omega
    have hb : (n - 3) / 2 = k - 1 := by omega
    have hk2 : 2 ≤ k := by omega
    have hnk : (n : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast hk
    have hak : (((n - 4) / 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
      rw [ha, Nat.cast_sub hk2]; norm_num
    have hbk : (((n - 3) / 2 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [hb, Nat.cast_sub (by omega : 1 ≤ k)]; norm_num
    rw [hak, hbk, hnk]
    congr 1; congr 1
    have h8 :
        8 * Real.sqrt (((k : ℝ) - 2 + 1) * ((k : ℝ) - 1 + 1)) =
          4 * Real.sqrt ((2 * (k : ℝ) + 1) ^ 2 - 4 * (2 * (k : ℝ) + 1) + 3) := by
      have hpoly :
          (2 * (k : ℝ) + 1) ^ 2 - 4 * (2 * (k : ℝ) + 1) + 3 =
            (2 : ℝ) ^ 2 * (((k : ℝ) - 2 + 1) * ((k : ℝ) - 1 + 1)) := by ring
      rw [hpoly, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ (2 : ℝ) ^ 2),
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    rw [h8]
    ring

/-- **Minimum $\mathcal{E}$-energy among complements of diameter-$3$ trees**: for any finite tree
`T` with `T.diam = 3`, `2 * √(4|V| + 1 + 8√(|V| - 3)) ≤ eccEnergy Tᶜ`. -/
theorem eccEnergy_compl_ge_of_diam_eq_three {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (hd : T.diam = 3) :
    2 * Real.sqrt
        (4 * (Fintype.card V : ℝ) + 1 + 8 * Real.sqrt ((Fintype.card V : ℝ) - 3)) ≤
      eccEnergy Tᶜ := by
  have : Nonempty V := hT.connected.nonempty
  have hV : 4 ≤ Fintype.card V := by
    have := hT.connected.diam_le_card_sub_one; omega
  rw [← eccEnergy_compl_treeT3_zero_eq hV]
  obtain ⟨a, b, hle_ab, hab, ⟨φ⟩⟩ := (diam_eq_three_iff_exists_iso_treeT3 hT).mp hd
  rw [eccEnergy_iso (complIsoOfIso φ)]
  rcases eq_or_ne a 0 with rfl | ha_ne
  · have hb : b = Fintype.card V - 4 := by omega
    subst hb; exact le_rfl
  · exact (eccEnergy_compl_treeT3_strictMono (n := Fintype.card V)
      (by omega) (by omega) hle_ab (by omega)).le

/-- Equality characterization for `eccEnergy_compl_ge_of_diam_eq_three`: equality holds if and
only if `Nonempty (T ≃g treeT3 0 (Fintype.card V - 4))`. -/
theorem eccEnergy_compl_eq_min_diam_three_iff {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (hd : T.diam = 3) :
    eccEnergy Tᶜ =
        2 * Real.sqrt
          (4 * (Fintype.card V : ℝ) + 1 + 8 * Real.sqrt ((Fintype.card V : ℝ) - 3)) ↔
      Nonempty (T ≃g treeT3 0 (Fintype.card V - 4)) := by
  have : Nonempty V := hT.connected.nonempty
  have hV : 4 ≤ Fintype.card V := by
    have := hT.connected.diam_le_card_sub_one; omega
  rw [← eccEnergy_compl_treeT3_zero_eq hV]
  refine ⟨fun heq ↦ ?_, fun ⟨φ⟩ ↦ eccEnergy_iso (complIsoOfIso φ)⟩
  obtain ⟨a, b, hle_ab, hab, ⟨φ⟩⟩ := (diam_eq_three_iff_exists_iso_treeT3 hT).mp hd
  have hφ : eccEnergy Tᶜ = eccEnergy (treeT3 a b)ᶜ := eccEnergy_iso (complIsoOfIso φ)
  rcases eq_or_ne a 0 with rfl | ha_ne
  · have hb : b = Fintype.card V - 4 := by omega
    subst hb; exact ⟨φ⟩
  · exfalso
    have hlt := eccEnergy_compl_treeT3_strictMono (n := Fintype.card V)
      (a₁ := 0) (b₁ := Fintype.card V - 4) (a₂ := a) (b₂ := b)
      (by omega) (by omega) hle_ab (by omega)
    linarith

/-- **Maximum $\mathcal{E}$-energy among complements of diameter-$3$ trees**: for any finite tree
`T` with `T.diam = 3`, `eccEnergy Tᶜ` is bounded above by `2 * √(8|V| - 7)` when `|V|` is even
and `2 * √(4|V| + 1 + 4√(|V|^2 - 4|V| + 3))` when `|V|` is odd. -/
theorem eccEnergy_compl_le_of_diam_eq_three {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (hd : T.diam = 3) :
    eccEnergy Tᶜ ≤
      if Even (Fintype.card V) then
        2 * Real.sqrt (8 * (Fintype.card V : ℝ) - 7)
      else
        2 * Real.sqrt (4 * (Fintype.card V : ℝ) + 1 +
          4 * Real.sqrt ((Fintype.card V : ℝ) ^ 2 - 4 * (Fintype.card V : ℝ) + 3)) := by
  have : Nonempty V := hT.connected.nonempty
  have hV : 4 ≤ Fintype.card V := by
    have := hT.connected.diam_le_card_sub_one; omega
  rw [← eccEnergy_compl_treeT3_balanced_eq hV]
  obtain ⟨a, b, hle_ab, hab, ⟨φ⟩⟩ := (diam_eq_three_iff_exists_iso_treeT3 hT).mp hd
  rw [eccEnergy_iso (complIsoOfIso φ)]
  have ha_le : a ≤ (Fintype.card V - 4) / 2 := by omega
  rcases eq_or_lt_of_le ha_le with rfl | hlt
  · have hb : b = (Fintype.card V - 3) / 2 := by omega
    subst hb; exact le_rfl
  · exact (eccEnergy_compl_treeT3_strictMono (n := Fintype.card V)
      (a₁ := a) (b₁ := b) (a₂ := (Fintype.card V - 4) / 2) (b₂ := (Fintype.card V - 3) / 2)
      (by omega) (by omega) (by omega) hlt).le

/-- Equality characterization for `eccEnergy_compl_le_of_diam_eq_three`: equality holds if and
only if `Nonempty (T ≃g treeT3 ((Fintype.card V - 4) / 2) ((Fintype.card V - 3) / 2))`. -/
theorem eccEnergy_compl_eq_max_diam_three_iff {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (hd : T.diam = 3) :
    eccEnergy Tᶜ =
        (if Even (Fintype.card V) then
          2 * Real.sqrt (8 * (Fintype.card V : ℝ) - 7)
        else
          2 * Real.sqrt (4 * (Fintype.card V : ℝ) + 1 +
            4 * Real.sqrt ((Fintype.card V : ℝ) ^ 2 - 4 * (Fintype.card V : ℝ) + 3))) ↔
      Nonempty (T ≃g treeT3 ((Fintype.card V - 4) / 2) ((Fintype.card V - 3) / 2)) := by
  have : Nonempty V := hT.connected.nonempty
  have hV : 4 ≤ Fintype.card V := by
    have := hT.connected.diam_le_card_sub_one; omega
  rw [← eccEnergy_compl_treeT3_balanced_eq hV]
  refine ⟨fun heq ↦ ?_, fun ⟨φ⟩ ↦ eccEnergy_iso (complIsoOfIso φ)⟩
  obtain ⟨a, b, hle_ab, hab, ⟨φ⟩⟩ := (diam_eq_three_iff_exists_iso_treeT3 hT).mp hd
  have hφ : eccEnergy Tᶜ = eccEnergy (treeT3 a b)ᶜ := eccEnergy_iso (complIsoOfIso φ)
  have ha_le : a ≤ (Fintype.card V - 4) / 2 := by omega
  rcases eq_or_lt_of_le ha_le with rfl | hlt
  · have hb : b = (Fintype.card V - 3) / 2 := by omega
    subst hb; exact ⟨φ⟩
  · exfalso
    have hlt' := eccEnergy_compl_treeT3_strictMono (n := Fintype.card V)
      (a₁ := a) (b₁ := b) (a₂ := (Fintype.card V - 4) / 2) (b₂ := (Fintype.card V - 3) / 2)
      (by omega) (by omega) (by omega) hlt
    linarith

end DiamThreeEnergy

/-! ### 2. Exact $\mathcal{E}$-Spectrum and $\mathcal{E}$-Energy of $(T_{n,4}^{0, n - 5})^c$ -/

section EndStarFourSpectrumAndEnergy

/-- **Exact $\mathcal{E}$-spectrum multiset of $(T_{n,4}^{0, n - 5})^c$** for `5 ≤ n`:
`{α, -α, β, -β} + Multiset.replicate (n - 4) 0`, where
`α = √(2n - 2 + 2√(n^2 - 10n + 29))` and `β = √(2n - 2 - 2√(n^2 - 10n + 29))`. -/
theorem eccSpectrumMultiset_compl_endStarTree_four_zero_sub_five {n : ℕ} (hn : 5 ≤ n) :
    eccSpectrumMultiset (endStarTree 4 0 (n - 5))ᶜ =
      {Real.sqrt (2 * (n : ℝ) - 2 + 2 * Real.sqrt ((n : ℝ) ^ 2 - 10 * (n : ℝ) + 29)),
       -Real.sqrt (2 * (n : ℝ) - 2 + 2 * Real.sqrt ((n : ℝ) ^ 2 - 10 * (n : ℝ) + 29)),
       Real.sqrt (2 * (n : ℝ) - 2 - 2 * Real.sqrt ((n : ℝ) ^ 2 - 10 * (n : ℝ) + 29)),
       -Real.sqrt (2 * (n : ℝ) - 2 - 2 * Real.sqrt ((n : ℝ) ^ 2 - 10 * (n : ℝ) + 29))} +
        Multiset.replicate (n - 4) 0 := by
  have hd4 : 4 ≤ (endStarTree 4 0 (n - 5)).diam := by
    rw [diam_endStarTree (by decide : 2 ≤ 4)]
  rw [eccSpectrumMultiset_compl_eq_map_two_mul (isTree_endStarTree 4 0 (n - 5)) hd4,
    (endStarTree 4 0 (n - 5)).spectrumMultiset_eq_map_adjEigenvalues,
    ← (endStarTree 4 0 (n - 5)).roots_charpoly_adjMatrix_real]
  set D : ℝ := Real.sqrt ((n : ℝ) ^ 2 - 10 * (n : ℝ) + 29)
  set α : ℝ := Real.sqrt (2 * (n : ℝ) - 2 + 2 * D)
  set β : ℝ := Real.sqrt (2 * (n : ℝ) - 2 - 2 * D)
  set r₁ : ℝ := α / 2
  set r₂ : ℝ := β / 2
  have hn_real : (5 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hD_rad : 0 ≤ (n : ℝ) ^ 2 - 10 * (n : ℝ) + 29 := by
    nlinarith [sq_nonneg ((n : ℝ) - 5)]
  have hD_nn : 0 ≤ D := Real.sqrt_nonneg _
  have hD_sq : D ^ 2 = (n : ℝ) ^ 2 - 10 * (n : ℝ) + 29 := Real.sq_sqrt hD_rad
  have h2D_lt : 2 * D < 2 * (n : ℝ) - 2 := by
    have hdiff : (2 * (n : ℝ) - 2) ^ 2 - (2 * D) ^ 2 = 32 * (n : ℝ) - 112 := by
      rw [mul_pow, hD_sq]; ring
    nlinarith
  have hα_sq : α ^ 2 = 2 * (n : ℝ) - 2 + 2 * D := Real.sq_sqrt (by linarith)
  have hβ_sq : β ^ 2 = 2 * (n : ℝ) - 2 - 2 * D := Real.sq_sqrt (by linarith)
  have hsum_sq : r₁ ^ 2 + r₂ ^ 2 = (n : ℝ) - 1 := by
    dsimp [r₁, r₂]; rw [div_pow, div_pow, hα_sq, hβ_sq]; ring
  have hmul_sq : r₁ ^ 2 * r₂ ^ 2 = 2 * (n : ℝ) - 7 := by
    dsimp [r₁, r₂]
    rw [div_pow, div_pow, hα_sq, hβ_sq]
    have hdiff :
        ((2 * (n : ℝ) - 2 + 2 * D) / 2 ^ 2) * ((2 * (n : ℝ) - 2 - 2 * D) / 2 ^ 2) =
          ((2 * (n : ℝ) - 2) ^ 2 - 4 * D ^ 2) / 16 := by ring
    rw [hdiff, hD_sq]; ring
  have hfac :
      X ^ 4 - C ((n : ℝ) - 1) * X ^ 2 + C (2 * (n : ℝ) - 7) =
        (X - C r₁) * (X - C (-r₁)) * (X - C r₂) * (X - C (-r₂)) := by
    rw [← hsum_sq, ← hmul_sq]; simp only [map_add, map_mul, map_neg, map_pow]; ring
  rw [charpoly_adjMatrix_endStarTree_four_zero_sub_five hn, hfac]
  have hx : (X ^ (n - 4) : ℝ[X]) ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
  have h1 : (X - C r₁ : ℝ[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero _
  have h2 : (X - C (-r₁) : ℝ[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero _
  have h3 : (X - C r₂ : ℝ[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero _
  have h4 : (X - C (-r₂) : ℝ[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero _
  rw [Polynomial.roots_mul (mul_ne_zero hx (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4)),
    Polynomial.roots_X_pow,
    Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4),
    Polynomial.roots_mul (mul_ne_zero (mul_ne_zero h1 h2) h3),
    Polynomial.roots_mul (mul_ne_zero h1 h2)]
  simp only [Polynomial.roots_X_sub_C, Multiset.nsmul_singleton, Multiset.map_add,
    Multiset.map_replicate, mul_zero, Multiset.map_singleton, Multiset.insert_eq_cons,
    ← Multiset.singleton_add]
  have hr1 : 2 * r₁ = α := by dsimp [r₁]; ring
  have hr1n : 2 * -r₁ = -α := by dsimp [r₁]; ring
  have hr2 : 2 * r₂ = β := by dsimp [r₂]; ring
  have hr2n : 2 * -r₂ = -β := by dsimp [r₂]; ring
  rw [hr1, hr1n, hr2, hr2n]
  abel

/-- **Exact closed-form $\mathcal{E}$-energy of $(T_{n,4}^{0, n - 5})^c$** for `5 ≤ n`:
`eccEnergy (endStarTree 4 0 (n - 5))ᶜ = 2 * √(4(n - 1) + 8√(2n - 7))`. -/
theorem eccEnergy_compl_endStarTree_four_zero_sub_five {n : ℕ} (hn : 5 ≤ n) :
    eccEnergy (endStarTree 4 0 (n - 5))ᶜ =
      2 * Real.sqrt (4 * ((n : ℝ) - 1) + 8 * Real.sqrt (2 * (n : ℝ) - 7)) := by
  have hd4 : 4 ≤ (endStarTree 4 0 (n - 5)).diam := by
    rw [diam_endStarTree (by decide : 2 ≤ 4)]
  rw [eccEnergy_compl_eq_two_mul_energy (isTree_endStarTree 4 0 (n - 5)) hd4,
    energy_endStarTree_four_zero_sub_five hn]

end EndStarFourSpectrumAndEnergy

/-! ### 3. Global Minimum $\mathcal{E}$-Energy and $n = 5, 6$ Counterexamples & Minimizers -/

section GlobalMinEnergy

private def pathGraphCongrIso {n m : ℕ} (h : n = m) : pathGraph n ≃g pathGraph m where
  toEquiv := finCongr h
  map_rel_iff' := by subst h; intro _ _; rfl

private def endStarTreeCongrRight {d a b₁ b₂ : ℕ} (h : b₁ = b₂) :
    endStarTree d a b₁ ≃g endStarTree d a b₂ := by
  subst h; exact SimpleGraph.Iso.refl

private lemma eccEnergy_compl_treeT3_zero_lt_endStarTree_four {n : ℕ} (hn : 7 ≤ n) :
    eccEnergy (treeT3 0 (n - 4))ᶜ < eccEnergy (endStarTree 4 0 (n - 5))ᶜ := by
  rw [eccEnergy_compl_treeT3_zero_eq (by omega),
    eccEnergy_compl_endStarTree_four_zero_sub_five (by omega)]
  have hn_real : (7 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  set t : ℝ := (n : ℝ) - 7
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have hx : (n : ℝ) = t + 7 := by dsimp [t]; ring
  have hstep1 : 80 * Real.sqrt ((n : ℝ) - 3) < 64 * (n : ℝ) - 281 := by
    have hpoly :
        0 < (64 * (n : ℝ) - 281) ^ 2 - (80 * Real.sqrt ((n : ℝ) - 3)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith), hx]
      have hring :
          (64 * (t + 7) - 281) ^ 2 - 80 ^ 2 * (t + 7 - 3) =
            4096 * t ^ 2 + 14976 * t + 2289 := by ring
      rw [hring]; positivity
    have hrhs_pos : 0 < 64 * (n : ℝ) - 281 := by linarith
    have hlhs_nn : 0 ≤ 80 * Real.sqrt ((n : ℝ) - 3) := by positivity
    nlinarith
  have hstep2 : 5 + 8 * Real.sqrt ((n : ℝ) - 3) < 8 * Real.sqrt (2 * (n : ℝ) - 7) := by
    have hdiff :
        0 < (8 * Real.sqrt (2 * (n : ℝ) - 7)) ^ 2 - (5 + 8 * Real.sqrt ((n : ℝ) - 3)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      have hexp :
          (5 + 8 * Real.sqrt ((n : ℝ) - 3)) ^ 2 =
            25 + 80 * Real.sqrt ((n : ℝ) - 3) + 64 * (Real.sqrt ((n : ℝ) - 3)) ^ 2 := by ring
      rw [hexp, Real.sq_sqrt (by linarith)]
      linarith
    have hrhs_pos : 0 < 8 * Real.sqrt (2 * (n : ℝ) - 7) :=
      mul_pos (by norm_num) (Real.sqrt_pos.mpr (by linarith))
    have hlhs_nn : 0 ≤ 5 + 8 * Real.sqrt ((n : ℝ) - 3) := by positivity
    nlinarith
  have houter :
      Real.sqrt (4 * (n : ℝ) + 1 + 8 * Real.sqrt ((n : ℝ) - 3)) <
        Real.sqrt (4 * ((n : ℝ) - 1) + 8 * Real.sqrt (2 * (n : ℝ) - 7)) :=
    Real.sqrt_lt_sqrt (by positivity) (by linarith)
  linarith

private lemma iso_treeT3_zero_of_card_four {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hd : 3 ≤ T.diam) (hV4 : Fintype.card V = 4) :
    Nonempty (T ≃g treeT3 0 0) := by
  have : Nonempty V := hT.connected.nonempty
  have hd_le : T.diam ≤ 3 := by have := hT.connected.diam_le_card_sub_one; omega
  obtain ⟨a, b, -, hab, ⟨φ⟩⟩ := (diam_eq_three_iff_exists_iso_treeT3 hT).mp (by omega)
  have ha0 : a = 0 := by omega
  have hb0 : b = 0 := by omega
  subst ha0 hb0
  exact ⟨φ⟩

private lemma eccEnergy_compl_treeT3_zero_lt_of_four_le_diam {V : Type*} [Fintype V]
    [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree) (hd4 : 4 ≤ T.diam)
    (hV7 : 7 ≤ Fintype.card V) :
    eccEnergy (treeT3 0 (Fintype.card V - 4))ᶜ < eccEnergy Tᶜ := by
  classical
  have hle_adj := energy_endStarTree_four_le_of_four_le_diam hT (by omega) hd4
  have heq_T := eccEnergy_compl_eq_two_mul_energy hT hd4
  have hd_ref : 4 ≤ (endStarTree 4 0 (Fintype.card V - 5)).diam := by
    rw [diam_endStarTree (by decide : 2 ≤ 4)]
  have heq_ref :=
    eccEnergy_compl_eq_two_mul_energy (isTree_endStarTree 4 0 (Fintype.card V - 5)) hd_ref
  linarith [eccEnergy_compl_treeT3_zero_lt_endStarTree_four hV7]

/-- **Global minimum $\mathcal{E}$-energy of tree complements for $n = 4$ and $n \ge 7$**: for
every finite tree `T` with connected complement (`3 ≤ T.diam`) and
`Fintype.card V = 4 ∨ 7 ≤ Fintype.card V`,
`eccEnergy (treeT3 0 (Fintype.card V - 4))ᶜ ≤ eccEnergy Tᶜ`. -/
theorem eccEnergy_compl_ge_treeT3_zero {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (hd : 3 ≤ T.diam)
    (hV : Fintype.card V = 4 ∨ 7 ≤ Fintype.card V) :
    eccEnergy (treeT3 0 (Fintype.card V - 4))ᶜ ≤ eccEnergy Tᶜ := by
  rcases hV with hV4 | hV7
  · obtain ⟨φ⟩ := iso_treeT3_zero_of_card_four hT hd hV4
    rw [hV4, show 4 - 4 = 0 by rfl, eccEnergy_iso (complIsoOfIso φ)]
  · rcases (show T.diam = 3 ∨ 4 ≤ T.diam by omega) with hd3 | hd4
    · rw [eccEnergy_compl_treeT3_zero_eq (by omega)]
      exact eccEnergy_compl_ge_of_diam_eq_three hT hd3
    · exact (eccEnergy_compl_treeT3_zero_lt_of_four_le_diam hT hd4 hV7).le

/-- **Equality characterization for minimum $\mathcal{E}$-energy ($n = 4$ or $n \ge 7$)**: for
every finite tree `T` with `3 ≤ T.diam` and `Fintype.card V = 4 ∨ 7 ≤ Fintype.card V`,
`eccEnergy Tᶜ = eccEnergy (treeT3 0 (Fintype.card V - 4))ᶜ` if and only if
`Nonempty (T ≃g treeT3 0 (Fintype.card V - 4))`. -/
theorem eccEnergy_compl_eq_treeT3_zero_iff {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (hd : 3 ≤ T.diam)
    (hV : Fintype.card V = 4 ∨ 7 ≤ Fintype.card V) :
    eccEnergy Tᶜ = eccEnergy (treeT3 0 (Fintype.card V - 4))ᶜ ↔
      Nonempty (T ≃g treeT3 0 (Fintype.card V - 4)) := by
  refine ⟨fun heq ↦ ?_, fun ⟨φ⟩ ↦ eccEnergy_iso (complIsoOfIso φ)⟩
  rcases hV with hV4 | hV7
  · obtain ⟨φ⟩ := iso_treeT3_zero_of_card_four hT hd hV4
    rw [hV4]; exact ⟨φ⟩
  · rcases (show T.diam = 3 ∨ 4 ≤ T.diam by omega) with hd3 | hd4
    · rw [eccEnergy_compl_treeT3_zero_eq (by omega)] at heq
      exact (eccEnergy_compl_eq_min_diam_three_iff hT hd3).mp heq
    · exact ((eccEnergy_compl_treeT3_zero_lt_of_four_le_diam hT hd4 hV7).ne' heq).elim

/-- **Order-$5$ counterexample**: both `pathGraph 5` and `treeT3 0 1` are trees on `5` vertices
with connected complements, yet
`eccEnergy (pathGraph 5)ᶜ = 2 * √(16 + 8√3) < 2 * √(21 + 8√2) = eccEnergy (treeT3 0 1)ᶜ`. -/
theorem counterexample_thm_5_2_and_5_3_order_five :
    (pathGraph 5).IsTree ∧
      (pathGraph 5)ᶜ.Connected ∧
      (treeT3 0 1).IsTree ∧
      (treeT3 0 1)ᶜ.Connected ∧
      eccEnergy (pathGraph 5)ᶜ = 2 * Real.sqrt (16 + 8 * Real.sqrt 3) ∧
      eccEnergy (treeT3 0 1)ᶜ = 2 * Real.sqrt (21 + 8 * Real.sqrt 2) ∧
      eccEnergy (pathGraph 5)ᶜ < eccEnergy (treeT3 0 1)ᶜ := by
  have hp_tree : (pathGraph 5).IsTree := isTree_pathGraph_add_one 4
  have hp_conn : (pathGraph 5)ᶜ.Connected :=
    (compl_connected_iff_three_le_diam hp_tree (by decide)).mpr (by rw [diam_pathGraph]; decide)
  have ht_tree : (treeT3 0 1).IsTree := isTree_endStarTree 3 0 1
  have ht_conn : (treeT3 0 1)ᶜ.Connected := connected_compl_endStarTree (by decide : 3 ≤ 3) 0 1
  have hp_eq : eccEnergy (pathGraph 5)ᶜ = 2 * Real.sqrt (16 + 8 * Real.sqrt 3) := by
    rw [eccEnergy_iso (complIsoOfIso (endStarTreeZeroZeroIsoPathGraph 4).symm)]
    exact (eccEnergy_compl_endStarTree_four_zero_sub_five (n := 5) (by decide)).trans (by norm_num)
  have ht_eq : eccEnergy (treeT3 0 1)ᶜ = 2 * Real.sqrt (21 + 8 * Real.sqrt 2) :=
    (eccEnergy_compl_treeT3_zero_eq (n := 5) (by decide)).trans (by norm_num)
  have hlt : eccEnergy (pathGraph 5)ᶜ < eccEnergy (treeT3 0 1)ᶜ := by
    rw [hp_eq, ht_eq]
    have hs3 : Real.sqrt 3 < 7 / 4 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hs2 : 9 / 8 < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    have hrad :
        Real.sqrt (16 + 8 * Real.sqrt 3) < Real.sqrt (21 + 8 * Real.sqrt 2) :=
      Real.sqrt_lt_sqrt (by positivity) (by linarith)
    linarith
  exact ⟨hp_tree, hp_conn, ht_tree, ht_conn, hp_eq, ht_eq, hlt⟩

private lemma order_five_tree_dichotomy {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hV : Fintype.card V = 5) (hd : 3 ≤ T.diam) :
    Nonempty (T ≃g treeT3 0 1) ∨ Nonempty (T ≃g pathGraph 5) := by
  classical
  let _ : DecidableEq V := Classical.decEq V
  rcases (show T.diam = 3 ∨ 4 ≤ T.diam by omega) with hd3 | hd4
  · obtain ⟨a, b, hle_ab, hab, ⟨φ⟩⟩ := (diam_eq_three_iff_exists_iso_treeT3 hT).mp hd3
    have ha0 : a = 0 := by omega
    have hb1 : b = 1 := by omega
    subst ha0 hb1
    exact Or.inl ⟨φ⟩
  · right
    have hge := energy_endStarTree_four_le_of_four_le_diam hT (by omega) hd4
    have hle := isAcyclic_energy_le_pathGraph hT.isAcyclic
    rw [hV] at hge hle
    have href : (endStarTree 4 0 0).energy = (pathGraph 5).energy :=
      (endStarTreeZeroZeroIsoPathGraph 4).energy_eq
    have heq : T.energy = (pathGraph (Fintype.card V)).energy := by
      rw [hV]; linarith
    obtain ⟨φ⟩ := (isTree_energy_eq_pathGraph_iff_iso hT).mp heq
    exact ⟨φ.trans (pathGraphCongrIso hV)⟩

/-- **Exact minimum $\mathcal{E}$-energy at order $5$**: for every tree `T` on `5` vertices with
`3 ≤ T.diam`, `eccEnergy (pathGraph 5)ᶜ ≤ eccEnergy Tᶜ`. -/
theorem eccEnergy_compl_min_order_five {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (hV : Fintype.card V = 5) (hd : 3 ≤ T.diam) :
    eccEnergy (pathGraph 5)ᶜ ≤ eccEnergy Tᶜ := by
  rcases order_five_tree_dichotomy hT hV hd with h | h
  · obtain ⟨φ⟩ := h
    rw [eccEnergy_iso (complIsoOfIso φ)]
    exact counterexample_thm_5_2_and_5_3_order_five.2.2.2.2.2.2.le
  · obtain ⟨φ⟩ := h
    rw [eccEnergy_iso (complIsoOfIso φ)]

/-- Equality characterization for `eccEnergy_compl_min_order_five`: at order `5`,
`eccEnergy Tᶜ = eccEnergy (pathGraph 5)ᶜ` if and only if `Nonempty (T ≃g pathGraph 5)`. -/
theorem eccEnergy_compl_eq_min_order_five_iff {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (hV : Fintype.card V = 5) (hd : 3 ≤ T.diam) :
    eccEnergy Tᶜ = eccEnergy (pathGraph 5)ᶜ ↔ Nonempty (T ≃g pathGraph 5) := by
  refine ⟨fun heq ↦ ?_, fun ⟨φ⟩ ↦ eccEnergy_iso (complIsoOfIso φ)⟩
  rcases order_five_tree_dichotomy hT hV hd with h | hpath
  · exfalso
    obtain ⟨φ⟩ := h
    rw [eccEnergy_iso (complIsoOfIso φ)] at heq
    exact counterexample_thm_5_2_and_5_3_order_five.2.2.2.2.2.2.ne' heq
  · exact hpath

/-- **Order-$6$ counterexample**: `endStarTree 4 0 1` ($T_{6,4}^{0,1}$) is a tree on `6` vertices
with connected complement satisfying
`eccEnergy (endStarTree 4 0 1)ᶜ = 2 * √(20 + 8√5) < 2 * √(25 + 8√3) = eccEnergy (treeT3 0 2)ᶜ`. -/
theorem counterexample_thm_5_2_order_six :
    (endStarTree 4 0 1).IsTree ∧
      (endStarTree 4 0 1)ᶜ.Connected ∧
      eccEnergy (endStarTree 4 0 1)ᶜ = 2 * Real.sqrt (20 + 8 * Real.sqrt 5) ∧
      eccEnergy (treeT3 0 2)ᶜ = 2 * Real.sqrt (25 + 8 * Real.sqrt 3) ∧
      eccEnergy (endStarTree 4 0 1)ᶜ < eccEnergy (treeT3 0 2)ᶜ := by
  have htree : (endStarTree 4 0 1).IsTree := isTree_endStarTree 4 0 1
  have hconn : (endStarTree 4 0 1)ᶜ.Connected := connected_compl_endStarTree (by decide : 3 ≤ 4) 0 1
  have he4 : eccEnergy (endStarTree 4 0 1)ᶜ = 2 * Real.sqrt (20 + 8 * Real.sqrt 5) :=
    (eccEnergy_compl_endStarTree_four_zero_sub_five (n := 6) (by decide)).trans (by norm_num)
  have he3 : eccEnergy (treeT3 0 2)ᶜ = 2 * Real.sqrt (25 + 8 * Real.sqrt 3) :=
    (eccEnergy_compl_treeT3_zero_eq (n := 6) (by decide)).trans (by norm_num)
  have hlt : eccEnergy (endStarTree 4 0 1)ᶜ < eccEnergy (treeT3 0 2)ᶜ := by
    rw [he4, he3]
    have hs5 : Real.sqrt 5 < 9 / 4 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hs3 : 13 / 8 < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    have hrad :
        Real.sqrt (20 + 8 * Real.sqrt 5) < Real.sqrt (25 + 8 * Real.sqrt 3) :=
      Real.sqrt_lt_sqrt (by positivity) (by linarith)
    linarith
  exact ⟨htree, hconn, he4, he3, hlt⟩

/-- **Exact minimum $\mathcal{E}$-energy at order $6$**: for every tree `T` on `6` vertices with
`3 ≤ T.diam`, `eccEnergy (endStarTree 4 0 1)ᶜ ≤ eccEnergy Tᶜ`. -/
theorem eccEnergy_compl_min_order_six {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (hV : Fintype.card V = 6) (hd : 3 ≤ T.diam) :
    eccEnergy (endStarTree 4 0 1)ᶜ ≤ eccEnergy Tᶜ := by
  classical
  rcases (show T.diam = 3 ∨ 4 ≤ T.diam by omega) with hd3 | hd4
  · have h3 : eccEnergy (treeT3 0 2)ᶜ ≤ eccEnergy Tᶜ := by
      rw [show (2 : ℕ) = Fintype.card V - 4 by omega,
        eccEnergy_compl_treeT3_zero_eq (by omega)]
      exact eccEnergy_compl_ge_of_diam_eq_three hT hd3
    exact counterexample_thm_5_2_order_six.2.2.2.2.le.trans h3
  · have hle_adj := energy_endStarTree_four_le_of_four_le_diam hT (by omega) hd4
    rw [hV] at hle_adj
    have hd_ref : 4 ≤ (endStarTree 4 0 1).diam := by rw [diam_endStarTree (by decide : 2 ≤ 4)]
    rw [eccEnergy_compl_eq_two_mul_energy hT hd4,
      eccEnergy_compl_eq_two_mul_energy (isTree_endStarTree 4 0 1) hd_ref]
    exact mul_le_mul_of_nonneg_left hle_adj zero_le_two

/-- Equality characterization for `eccEnergy_compl_min_order_six`: at order `6`,
`eccEnergy Tᶜ = eccEnergy (endStarTree 4 0 1)ᶜ` if and only if
`Nonempty (T ≃g endStarTree 4 0 1)`. -/
theorem eccEnergy_compl_eq_min_order_six_iff {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (hV : Fintype.card V = 6) (hd : 3 ≤ T.diam) :
    eccEnergy Tᶜ = eccEnergy (endStarTree 4 0 1)ᶜ ↔
      Nonempty (T ≃g endStarTree 4 0 1) := by
  classical
  refine ⟨fun heq ↦ ?_, fun ⟨φ⟩ ↦ eccEnergy_iso (complIsoOfIso φ)⟩
  rcases (show T.diam = 3 ∨ 4 ≤ T.diam by omega) with hd3 | hd4
  · exfalso
    have h3 : eccEnergy (treeT3 0 2)ᶜ ≤ eccEnergy Tᶜ := by
      rw [show (2 : ℕ) = Fintype.card V - 4 by omega,
        eccEnergy_compl_treeT3_zero_eq (by omega)]
      exact eccEnergy_compl_ge_of_diam_eq_three hT hd3
    exact (counterexample_thm_5_2_order_six.2.2.2.2.trans_le h3).ne' heq
  · have hd_ref : 4 ≤ (endStarTree 4 0 1).diam := by rw [diam_endStarTree (by decide : 2 ≤ 4)]
    rw [eccEnergy_compl_eq_two_mul_energy hT hd4,
      eccEnergy_compl_eq_two_mul_energy (isTree_endStarTree 4 0 1) hd_ref] at heq
    have hadj_eq : T.energy = (endStarTree 4 0 (Fintype.card V - 5)).energy := by
      rw [hV]; linarith
    obtain ⟨φ⟩ := (energy_eq_endStarTree_four_iff_of_four_le_diam hT (by omega) hd4).mp hadj_eq
    exact ⟨φ.trans (endStarTreeCongrRight (by omega))⟩

end GlobalMinEnergy

/-! ### 4. Global Maximum $\mathcal{E}$-Energy and $n = 5$ Exact Maximizer -/

section GlobalMaxEnergy

private lemma eccEnergy_compl_le_two_mul_sqrt_of_diam_eq_three {V : Type*}
    [Fintype V] [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree) (hd : T.diam = 3) :
    eccEnergy Tᶜ ≤ 2 * Real.sqrt (8 * (Fintype.card V : ℝ) - 7) := by
  have : Nonempty V := hT.connected.nonempty
  have hV : 4 ≤ Fintype.card V := by
    have := hT.connected.diam_le_card_sub_one; omega
  refine (eccEnergy_compl_le_of_diam_eq_three hT hd).trans ?_
  split_ifs with hev
  · exact le_rfl
  · have hn_real : (4 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_le.mpr hV
    have hsq_le :
        Real.sqrt ((Fintype.card V : ℝ) ^ 2 - 4 * (Fintype.card V : ℝ) + 3) ≤
          (Fintype.card V : ℝ) - 2 := by
      refine (Real.sqrt_le_iff).mpr ⟨by linarith, ?_⟩
      nlinarith
    have hrad :
        Real.sqrt (4 * (Fintype.card V : ℝ) + 1 +
            4 * Real.sqrt ((Fintype.card V : ℝ) ^ 2 - 4 * (Fintype.card V : ℝ) + 3)) ≤
          Real.sqrt (8 * (Fintype.card V : ℝ) - 7) :=
      Real.sqrt_le_sqrt (by linarith)
    linarith

private lemma two_mul_sqrt_forty_one_lt_two_mul_energy_pathGraph_six :
    2 * Real.sqrt 41 < 2 * (pathGraph 6).energy := by
  rw [energy_pathGraph_of_even (by decide : Even 6)]
  have harg : (2 : ℝ) * ((6 : ℕ) + 1) = 14 := by norm_num
  rw [harg]
  have hθ_pos : (0 : ℝ) < Real.pi / 14 := by positivity
  have hθ_lt_pi : Real.pi / 14 < Real.pi := div_lt_self Real.pi_pos (by norm_num)
  have hsin_pos : 0 < Real.sin (Real.pi / 14) := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi
  have hsin_lt : Real.sin (Real.pi / 14) < Real.pi / 14 := Real.sin_lt hθ_pos
  have hinv_gt : (Real.pi / 14)⁻¹ < (Real.sin (Real.pi / 14))⁻¹ :=
    inv_strictAnti₀ hsin_pos hsin_lt
  have hpi_lt : Real.pi < 63 / 20 := by
    have h := Real.pi_lt_d2
    norm_num at h
    exact h
  have h14_gt : (40 : ℝ) / 9 < (Real.pi / 14)⁻¹ := by
    rw [inv_div]
    have hdiv : (14 : ℝ) / (63 / 20) < 14 / Real.pi :=
      div_lt_div_of_pos_left (by norm_num) Real.pi_pos hpi_lt
    norm_num at hdiv
    exact hdiv
  have hsqrt41 : 2 * Real.sqrt 41 < 124 / 9 := by
    have hs : Real.sqrt 41 < 62 / 9 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    linarith
  linarith

private lemma eccEnergy_compl_lt_pathGraph_of_diam_eq_three {V : Type*} [Fintype V]
    [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree) (hd3 : T.diam = 3)
    (hV6 : 6 ≤ Fintype.card V) :
    eccEnergy Tᶜ < 2 * (pathGraph (Fintype.card V)).energy := by
  have hle_d3 := eccEnergy_compl_le_two_mul_sqrt_of_diam_eq_three hT hd3
  rcases eq_or_lt_of_le hV6 with hn6 | hn7
  · have hgt6 := two_mul_sqrt_forty_one_lt_two_mul_energy_pathGraph_six
    have hsqrt6 : 2 * Real.sqrt (8 * (Fintype.card V : ℝ) - 7) = 2 * Real.sqrt 41 := by
      rw [← hn6]; norm_num
    rw [← hn6]; linarith
  · exact hle_d3.trans_lt (two_mul_energy_pathGraph_gt_two_mul_sqrt (by omega))

/-- **Global maximum $\mathcal{E}$-energy of tree complements for $n = 4$ and $n \ge 6$**: for
every finite tree `T` with connected complement (`3 ≤ T.diam`) and
`Fintype.card V = 4 ∨ 6 ≤ Fintype.card V`,
`eccEnergy Tᶜ ≤ eccEnergy (pathGraph (Fintype.card V))ᶜ`. -/
theorem eccEnergy_compl_le_pathGraph {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (hd : 3 ≤ T.diam)
    (hV : Fintype.card V = 4 ∨ 6 ≤ Fintype.card V) :
    eccEnergy Tᶜ ≤ eccEnergy (pathGraph (Fintype.card V))ᶜ := by
  classical
  set n := Fintype.card V
  rcases hV with hV4 | hV6
  · obtain ⟨φ⟩ := iso_treeT3_zero_of_card_four hT hd hV4
    have hiso : T ≃g pathGraph n :=
      (φ.trans (endStarTreeZeroZeroIsoPathGraph 3)).trans (pathGraphCongrIso hV4).symm
    rw [eccEnergy_iso (complIsoOfIso hiso)]
  · have hp_tree : (pathGraph n).IsTree := by
      obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      exact hm ▸ isTree_pathGraph_add_one m
    have hp_diam : 4 ≤ (pathGraph n).diam := by rw [diam_pathGraph]; omega
    rw [eccEnergy_compl_eq_two_mul_energy hp_tree hp_diam]
    rcases (show T.diam = 3 ∨ 4 ≤ T.diam by omega) with hd3 | hd4
    · exact (eccEnergy_compl_lt_pathGraph_of_diam_eq_three hT hd3 hV6).le
    · rw [eccEnergy_compl_eq_two_mul_energy hT hd4]
      exact mul_le_mul_of_nonneg_left (isAcyclic_energy_le_pathGraph hT.isAcyclic) zero_le_two

/-- **Equality characterization for maximum $\mathcal{E}$-energy ($n = 4$ or $n \ge 6$)**: for
every finite tree `T` with `3 ≤ T.diam` and `Fintype.card V = 4 ∨ 6 ≤ Fintype.card V`,
`eccEnergy Tᶜ = eccEnergy (pathGraph (Fintype.card V))ᶜ` if and only if
`Nonempty (T ≃g pathGraph (Fintype.card V))`. -/
theorem eccEnergy_compl_eq_pathGraph_iff {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (hd : 3 ≤ T.diam)
    (hV : Fintype.card V = 4 ∨ 6 ≤ Fintype.card V) :
    eccEnergy Tᶜ = eccEnergy (pathGraph (Fintype.card V))ᶜ ↔
      Nonempty (T ≃g pathGraph (Fintype.card V)) := by
  classical
  set n := Fintype.card V
  refine ⟨fun heq ↦ ?_, fun ⟨φ⟩ ↦ eccEnergy_iso (complIsoOfIso φ)⟩
  rcases hV with hV4 | hV6
  · obtain ⟨φ⟩ := iso_treeT3_zero_of_card_four hT hd hV4
    exact ⟨(φ.trans (endStarTreeZeroZeroIsoPathGraph 3)).trans (pathGraphCongrIso hV4).symm⟩
  · have hp_tree : (pathGraph n).IsTree := by
      obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      exact hm ▸ isTree_pathGraph_add_one m
    have hp_diam : 4 ≤ (pathGraph n).diam := by rw [diam_pathGraph]; omega
    rw [eccEnergy_compl_eq_two_mul_energy hp_tree hp_diam] at heq
    rcases (show T.diam = 3 ∨ 4 ≤ T.diam by omega) with hd3 | hd4
    · exact ((eccEnergy_compl_lt_pathGraph_of_diam_eq_three hT hd3 hV6).ne heq).elim
    · rw [eccEnergy_compl_eq_two_mul_energy hT hd4] at heq
      exact (isTree_energy_eq_pathGraph_iff_iso hT).mp (by linarith)

/-- **Exact maximum $\mathcal{E}$-energy at order $5$**: for every tree `T` on `5` vertices with
`3 ≤ T.diam`, `eccEnergy Tᶜ ≤ eccEnergy (treeT3 0 1)ᶜ`. -/
theorem eccEnergy_compl_max_order_five {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (hV : Fintype.card V = 5) (hd : 3 ≤ T.diam) :
    eccEnergy Tᶜ ≤ eccEnergy (treeT3 0 1)ᶜ := by
  rcases order_five_tree_dichotomy hT hV hd with h | h
  · obtain ⟨φ⟩ := h
    rw [eccEnergy_iso (complIsoOfIso φ)]
  · obtain ⟨φ⟩ := h
    rw [eccEnergy_iso (complIsoOfIso φ)]
    exact counterexample_thm_5_2_and_5_3_order_five.2.2.2.2.2.2.le

/-- Equality characterization for `eccEnergy_compl_max_order_five`: at order `5`,
`eccEnergy Tᶜ = eccEnergy (treeT3 0 1)ᶜ` if and only if `Nonempty (T ≃g treeT3 0 1)`. -/
theorem eccEnergy_compl_eq_max_order_five_iff {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (hV : Fintype.card V = 5) (hd : 3 ≤ T.diam) :
    eccEnergy Tᶜ = eccEnergy (treeT3 0 1)ᶜ ↔ Nonempty (T ≃g treeT3 0 1) := by
  refine ⟨fun heq ↦ ?_, fun ⟨φ⟩ ↦ eccEnergy_iso (complIsoOfIso φ)⟩
  rcases order_five_tree_dichotomy hT hV hd with ht3 | h
  · exact ht3
  · exfalso
    obtain ⟨φ⟩ := h
    rw [eccEnergy_iso (complIsoOfIso φ)] at heq
    exact counterexample_thm_5_2_and_5_3_order_five.2.2.2.2.2.2.ne heq

end GlobalMaxEnergy

end Papers.arxiv_2301_01708
