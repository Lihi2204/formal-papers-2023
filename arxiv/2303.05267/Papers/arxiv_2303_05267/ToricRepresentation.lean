module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian Zhao, Yu-Chun Wu, Guo-Ping Guo,
   "Quantum memory error correction computation based on Chamon model", arXiv:2303.05267 (v1),
   https://arxiv.org/abs/2303.05267. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_05267.Model
public import Papers.arxiv_2303_05267.LogicalQubits

/-!
# Toric Representations of the Chamon Model (`Appendix A`)

This module formalizes Appendix A of Zhao, Wu, and Guo (`arXiv:2303.05267v1`), proved under
standard Lean axioms.

## Main definitions and results
- `stabHexVertices`, `stabHexVertices_injective`, `stabHexVertices_couplings`,
  `dataIncidentStabs`, `dataIncidentStabs_injective`: hexagonal representation of each six-body
  Chamon stabilizer and the dual 6-to-1 incidence of data qubits with stabilizers
  (`Appendix A.1`, `main.tex:873-882`, `main.tex:913-915`).
- `layerBaseStab`, `toricStabMap`, `toricStabEquiv`, `toricLayerEquiv`,
  `stabHexVertices_inter_diagStepStab`: diagonal-row ordering along $e_x + e_y$, shared-edge
  intersection of adjacent hexagons, single-layer bijection, and full 3D toric bijection when
  $\gcd(\alpha_x, \alpha_y) = 1$ (`Appendix A.1`, `main.tex:884-916`).
- `example3_toric_2_3_5`: verification of Example 3 at $(\alpha_x, \alpha_y, \alpha_z) = (2, 3, 5)$
  with $12$ hexagons per layer, $10$ layers, and $120$ hexagons in total (`main.tex:917-923`).
- `fullPlaneZChain_eq_plane_zero`, `fullPlaneZChain_weight`, `fullPlaneZChain_mem_normalizer`,
  `fullPlaneZChain_anticomm_halfPlaneXOp`, `halfChain_weights`: full-plane diagonal chain
  $Z_{L0} Z_{L1}$ and exact half-chain operator weights (`Appendix A.2`, `main.tex:934-949`).
-/

namespace Papers.arxiv_2303_05267

open _root_.Matrix QuantumCode

public section

/-! ### Private arithmetic helpers on `ZMod (2 * n)` -/

private lemma zmod_one_ne_zero_of_ge_two {n : ℕ} (hn : 2 ≤ n) :
    (1 : ZMod (2 * n)) ≠ 0 := by
  have : Fact (1 < 2 * n) := ⟨by omega⟩
  intro h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_one, ZMod.val_zero] at hv
  exact Nat.one_ne_zero hv

private lemma zmod_neg_one_ne_zero_of_ge_two {n : ℕ} (hn : 2 ≤ n) :
    (-1 : ZMod (2 * n)) ≠ 0 := by
  intro h
  exact zmod_one_ne_zero_of_ge_two hn (neg_eq_zero.mp h)

private lemma zmod_one_ne_neg_one_of_ge_two {n : ℕ} (hn : 2 ≤ n) :
    (1 : ZMod (2 * n)) ≠ -1 := by
  have : NeZero (2 * n) := ⟨by omega⟩
  intro h
  have h2 : ((2 : ℕ) : ZMod (2 * n)) = 0 := by
    calc ((2 : ℕ) : ZMod (2 * n)) = 1 + 1 := by norm_num
      _ = 1 + (-1) := by rw [← h]
      _ = 0 := by ring
  have hdvd : 2 * n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (2 * n)).mp h2
  have hle : 2 * n ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide
private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by revert a; decide

private lemma parity_data_add_step {αx αy αz : ℕ} (d : ChamonData αx αy αz)
    (e : ChamonSite αx αy αz) (he : siteParity e = 1) :
    siteParity (d.1 + e) = 1 := by
  rw [map_add, d.2, he, zero_add]

/-! ### Section 1: Hexagon representation of stabilizers (`Appendix A.1`) -/

/-- The six data-qubit vertices of the regular hexagon representing stabilizer `s`:
`0 ↦ s + e_x^+`, `1 ↦ s + e_x^-`, `2 ↦ s + e_y^+`, `3 ↦ s + e_y^-`,
`4 ↦ s + e_z^+`, `5 ↦ s + e_z^-` (`Appendix A.1`, `main.tex:873-882`). -/
def stabHexVertices {αx αy αz : ℕ} (s : ChamonStabSite αx αy αz) :
    Fin 6 → ChamonData αx αy αz
  | 0 => ⟨s.1 + exPlus, parity_add_step s exPlus siteParity_exPlus⟩
  | 1 => ⟨s.1 + exMinus, parity_add_step s exMinus siteParity_exMinus⟩
  | 2 => ⟨s.1 + eyPlus, parity_add_step s eyPlus siteParity_eyPlus⟩
  | 3 => ⟨s.1 + eyMinus, parity_add_step s eyMinus siteParity_eyMinus⟩
  | 4 => ⟨s.1 + ezPlus, parity_add_step s ezPlus siteParity_ezPlus⟩
  | 5 => ⟨s.1 + ezMinus, parity_add_step s ezMinus siteParity_ezMinus⟩

@[simp] theorem stabHexVertices_zero {αx αy αz : ℕ} (s : ChamonStabSite αx αy αz) :
    stabHexVertices s 0 = ⟨s.1 + exPlus, parity_add_step s exPlus siteParity_exPlus⟩ := by rfl

@[simp] theorem stabHexVertices_one {αx αy αz : ℕ} (s : ChamonStabSite αx αy αz) :
    stabHexVertices s 1 = ⟨s.1 + exMinus, parity_add_step s exMinus siteParity_exMinus⟩ := by rfl

@[simp] theorem stabHexVertices_two {αx αy αz : ℕ} (s : ChamonStabSite αx αy αz) :
    stabHexVertices s 2 = ⟨s.1 + eyPlus, parity_add_step s eyPlus siteParity_eyPlus⟩ := by rfl

@[simp] theorem stabHexVertices_three {αx αy αz : ℕ} (s : ChamonStabSite αx αy αz) :
    stabHexVertices s 3 = ⟨s.1 + eyMinus, parity_add_step s eyMinus siteParity_eyMinus⟩ := by rfl

@[simp] theorem stabHexVertices_four {αx αy αz : ℕ} (s : ChamonStabSite αx αy αz) :
    stabHexVertices s 4 = ⟨s.1 + ezPlus, parity_add_step s ezPlus siteParity_ezPlus⟩ := by rfl

@[simp] theorem stabHexVertices_five {αx αy αz : ℕ} (s : ChamonStabSite αx αy αz) :
    stabHexVertices s 5 = ⟨s.1 + ezMinus, parity_add_step s ezMinus siteParity_ezMinus⟩ := by rfl

private def unitStep {αx αy αz : ℕ} : Fin 6 → ChamonSite αx αy αz
  | 0 => exPlus
  | 1 => exMinus
  | 2 => eyPlus
  | 3 => eyMinus
  | 4 => ezPlus
  | 5 => ezMinus

private lemma unitStep_injective {αx αy αz : ℕ}
    (hx : 2 ≤ αx) (hy : 2 ≤ αy) (hz : 2 ≤ αz) :
    Function.Injective (unitStep (αx := αx) (αy := αy) (αz := αz)) := by
  have hx1 : (1 : ZMod (2 * αx)) ≠ 0 := zmod_one_ne_zero_of_ge_two hx
  have hx1' : (-1 : ZMod (2 * αx)) ≠ 0 := zmod_neg_one_ne_zero_of_ge_two hx
  have hx2 : (1 : ZMod (2 * αx)) ≠ -1 := zmod_one_ne_neg_one_of_ge_two hx
  have hy1 : (1 : ZMod (2 * αy)) ≠ 0 := zmod_one_ne_zero_of_ge_two hy
  have hy1' : (-1 : ZMod (2 * αy)) ≠ 0 := zmod_neg_one_ne_zero_of_ge_two hy
  have hy2 : (1 : ZMod (2 * αy)) ≠ -1 := zmod_one_ne_neg_one_of_ge_two hy
  have hz2 : (1 : ZMod (2 * αz)) ≠ -1 := zmod_one_ne_neg_one_of_ge_two hz
  intro i j h
  fin_cases i <;> fin_cases j <;>
    simp only [unitStep, exPlus_def, exMinus_def, eyPlus_def, eyMinus_def, ezPlus_def,
      ezMinus_def, Prod.mk.injEq] at h <;>
    first
    | rfl
    | exact absurd h.1 hx1 | exact absurd h.1 hx1' | exact absurd h.1 hx2
    | exact absurd h.1.symm hx1 | exact absurd h.1.symm hx1' | exact absurd h.1.symm hx2
    | exact absurd h.2.1 hy1 | exact absurd h.2.1 hy1' | exact absurd h.2.1 hy2
    | exact absurd h.2.1.symm hy1 | exact absurd h.2.1.symm hy1' | exact absurd h.2.1.symm hy2
    | exact absurd h.2.2 hz2 | exact absurd h.2.2.symm hz2

private lemma stabHexVertices_val_eq_add_unitStep {αx αy αz : ℕ}
    (s : ChamonStabSite αx αy αz) (i : Fin 6) :
    (stabHexVertices s i).1 = s.1 + unitStep i := by
  fin_cases i <;> rfl

/-- When $\alpha_x, \alpha_y, \alpha_z \ge 2$, the six data-qubit vertices of each stabilizer
hexagon are pairwise distinct (`Appendix A.1`, `main.tex:873-882`). -/
theorem stabHexVertices_injective {αx αy αz : ℕ}
    (hx : 2 ≤ αx) (hy : 2 ≤ αy) (hz : 2 ≤ αz) (s : ChamonStabSite αx αy αz) :
    Function.Injective (stabHexVertices s) := by
  intro i j h
  have hval : s.1 + unitStep i = s.1 + unitStep j := by
    rw [← stabHexVertices_val_eq_add_unitStep, ← stabHexVertices_val_eq_add_unitStep, h]
  exact unitStep_injective hx hy hz (add_left_cancel hval)

/-- Each stabilizer hexagon contains exactly 6 distinct data qubits when
$\alpha_x, \alpha_y, \alpha_z \ge 2$. -/
theorem card_stabHexVertices {αx αy αz : ℕ}
    (hx : 2 ≤ αx) (hy : 2 ≤ αy) (hz : 2 ≤ αz) (s : ChamonStabSite αx αy αz) :
    (Finset.image (stabHexVertices s) Finset.univ).card = 6 := by
  rw [Finset.card_image_of_injective _ (stabHexVertices_injective hx hy hz s),
    Finset.card_univ, Fintype.card_fin]

/-- The three longest diagonals `(0, 1)`, `(2, 3)`, `(4, 5)` of the hexagon `stabHexVertices s`
carry the $X$, $Y$, and $Z$ Pauli couplings of `chamonStabGen s`, respectively, and the stabilizer
acts as the identity outside the six vertices (`main.tex:874-882`). -/
theorem stabHexVertices_couplings {αx αy αz : ℕ}
    (hx : 2 ≤ αx) (hy : 2 ≤ αy) (hz : 2 ≤ αz) (s : ChamonStabSite αx αy αz) :
    ((stabXVec s (stabHexVertices s 0), stabZVec s (stabHexVertices s 0)) = (1, 0) ∧
     (stabXVec s (stabHexVertices s 1), stabZVec s (stabHexVertices s 1)) = (1, 0)) ∧
    ((stabXVec s (stabHexVertices s 2), stabZVec s (stabHexVertices s 2)) = (1, 1) ∧
     (stabXVec s (stabHexVertices s 3), stabZVec s (stabHexVertices s 3)) = (1, 1)) ∧
    ((stabXVec s (stabHexVertices s 4), stabZVec s (stabHexVertices s 4)) = (0, 1) ∧
     (stabXVec s (stabHexVertices s 5), stabZVec s (stabHexVertices s 5)) = (0, 1)) ∧
    (∀ d : ChamonData αx αy αz, d ∉ Set.range (stabHexVertices s) →
      (stabXVec s d, stabZVec s d) = (0, 0)) := by
  have hne : ∀ i j : Fin 6, i ≠ j →
      (unitStep (αx := αx) (αy := αy) (αz := αz) i) ≠ unitStep j := fun i j hij h =>
    hij (unitStep_injective hx hy hz h)
  have h01 : (exPlus : ChamonSite αx αy αz) ≠ exMinus := hne 0 1 (by decide)
  have h02 : (exPlus : ChamonSite αx αy αz) ≠ eyPlus := hne 0 2 (by decide)
  have h03 : (exPlus : ChamonSite αx αy αz) ≠ eyMinus := hne 0 3 (by decide)
  have h04 : (exPlus : ChamonSite αx αy αz) ≠ ezPlus := hne 0 4 (by decide)
  have h05 : (exPlus : ChamonSite αx αy αz) ≠ ezMinus := hne 0 5 (by decide)
  have h12 : (exMinus : ChamonSite αx αy αz) ≠ eyPlus := hne 1 2 (by decide)
  have h13 : (exMinus : ChamonSite αx αy αz) ≠ eyMinus := hne 1 3 (by decide)
  have h14 : (exMinus : ChamonSite αx αy αz) ≠ ezPlus := hne 1 4 (by decide)
  have h15 : (exMinus : ChamonSite αx αy αz) ≠ ezMinus := hne 1 5 (by decide)
  have h23 : (eyPlus : ChamonSite αx αy αz) ≠ eyMinus := hne 2 3 (by decide)
  have h24 : (eyPlus : ChamonSite αx αy αz) ≠ ezPlus := hne 2 4 (by decide)
  have h25 : (eyPlus : ChamonSite αx αy αz) ≠ ezMinus := hne 2 5 (by decide)
  have h34 : (eyMinus : ChamonSite αx αy αz) ≠ ezPlus := hne 3 4 (by decide)
  have h35 : (eyMinus : ChamonSite αx αy αz) ≠ ezMinus := hne 3 5 (by decide)
  have h45 : (ezPlus : ChamonSite αx αy αz) ≠ ezMinus := hne 4 5 (by decide)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · simp [stabXVec_apply, stabZVec_apply, h01, h02, h03, h04, h05]
  · simp [stabXVec_apply, stabZVec_apply, h01.symm, h12, h13, h14, h15]
  · simp [stabXVec_apply, stabZVec_apply, h02.symm, h12.symm, h23, h24, h25]
  · simp [stabXVec_apply, stabZVec_apply, h03.symm, h13.symm, h23.symm, h34, h35]
  · simp [stabXVec_apply, stabZVec_apply, h04.symm, h14.symm, h24.symm, h34.symm, h45]
  · simp [stabXVec_apply, stabZVec_apply, h05.symm, h15.symm, h25.symm, h35.symm, h45.symm]
  · intro d hd
    have hnot : ∀ i : Fin 6, d.1 ≠ s.1 + unitStep i := fun i h =>
      hd ⟨i, Subtype.ext (by rw [stabHexVertices_val_eq_add_unitStep, h])⟩
    have hn0 : d.1 ≠ s.1 + exPlus := hnot 0
    have hn1 : d.1 ≠ s.1 + exMinus := hnot 1
    have hn2 : d.1 ≠ s.1 + eyPlus := hnot 2
    have hn3 : d.1 ≠ s.1 + eyMinus := hnot 3
    have hn4 : d.1 ≠ s.1 + ezPlus := hnot 4
    have hn5 : d.1 ≠ s.1 + ezMinus := hnot 5
    simp [stabXVec_apply, stabZVec_apply, hn0, hn1, hn2, hn3, hn4, hn5]

/-- Every Chamon stabilizer generator has Pauli weight 6 when
$\alpha_x, \alpha_y, \alpha_z \ge 2$. -/
theorem pauliSymplecticWeight_stab {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (hx : 2 ≤ αx) (hy : 2 ≤ αy) (hz : 2 ≤ αz) (s : ChamonStabSite αx αy αz) :
    pauliSymplecticWeight (stabXVec s) (stabZVec s) = 6 := by
  rw [pauliSymplecticWeight_def, ← card_stabHexVertices hx hy hz s]
  congr 1
  ext d
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  have hc := stabHexVertices_couplings hx hy hz s
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  constructor
  · intro hne
    by_contra hnot
    have h0 := hc.2.2.2 d (by rintro ⟨i, rfl⟩; exact hnot ⟨i, rfl⟩)
    simp only [Prod.mk.injEq] at h0
    rcases hne with hx0 | hz0
    · exact hx0 h0.1
    · exact hz0 h0.2
  · rintro ⟨i, rfl⟩
    fin_cases i
    · left; simpa using (Prod.mk.injEq .. |>.mp hc.1.1).1.symm ▸ h10
    · left; simpa using (Prod.mk.injEq .. |>.mp hc.1.2).1.symm ▸ h10
    · left; simpa using (Prod.mk.injEq .. |>.mp hc.2.1.1).1.symm ▸ h10
    · left; simpa using (Prod.mk.injEq .. |>.mp hc.2.1.2).1.symm ▸ h10
    · right; simpa using (Prod.mk.injEq .. |>.mp hc.2.2.1.1).2.symm ▸ h10
    · right; simpa using (Prod.mk.injEq .. |>.mp hc.2.2.1.2).2.symm ▸ h10

/-- The six stabilizer sites incident to a data qubit `d`:
`d ± e_x^+`, `d ± e_y^+`, `d ± e_z^+` (`Appendix A.1`, `main.tex:913-915`). -/
def dataIncidentStabs {αx αy αz : ℕ} (d : ChamonData αx αy αz) :
    Fin 6 → ChamonStabSite αx αy αz
  | 0 => ⟨d.1 + exPlus, parity_data_add_step d exPlus siteParity_exPlus⟩
  | 1 => ⟨d.1 + exMinus, parity_data_add_step d exMinus siteParity_exMinus⟩
  | 2 => ⟨d.1 + eyPlus, parity_data_add_step d eyPlus siteParity_eyPlus⟩
  | 3 => ⟨d.1 + eyMinus, parity_data_add_step d eyMinus siteParity_eyMinus⟩
  | 4 => ⟨d.1 + ezPlus, parity_data_add_step d ezPlus siteParity_ezPlus⟩
  | 5 => ⟨d.1 + ezMinus, parity_data_add_step d ezMinus siteParity_ezMinus⟩

@[simp] theorem dataIncidentStabs_zero {αx αy αz : ℕ} (d : ChamonData αx αy αz) :
    dataIncidentStabs d 0 =
      ⟨d.1 + exPlus, by rw [map_add, d.2, siteParity_exPlus, zero_add]⟩ := by rfl

@[simp] theorem dataIncidentStabs_one {αx αy αz : ℕ} (d : ChamonData αx αy αz) :
    dataIncidentStabs d 1 =
      ⟨d.1 + exMinus, by rw [map_add, d.2, siteParity_exMinus, zero_add]⟩ := by rfl

@[simp] theorem dataIncidentStabs_two {αx αy αz : ℕ} (d : ChamonData αx αy αz) :
    dataIncidentStabs d 2 =
      ⟨d.1 + eyPlus, by rw [map_add, d.2, siteParity_eyPlus, zero_add]⟩ := by rfl

@[simp] theorem dataIncidentStabs_three {αx αy αz : ℕ} (d : ChamonData αx αy αz) :
    dataIncidentStabs d 3 =
      ⟨d.1 + eyMinus, by rw [map_add, d.2, siteParity_eyMinus, zero_add]⟩ := by rfl

@[simp] theorem dataIncidentStabs_four {αx αy αz : ℕ} (d : ChamonData αx αy αz) :
    dataIncidentStabs d 4 =
      ⟨d.1 + ezPlus, by rw [map_add, d.2, siteParity_ezPlus, zero_add]⟩ := by rfl

@[simp] theorem dataIncidentStabs_five {αx αy αz : ℕ} (d : ChamonData αx αy αz) :
    dataIncidentStabs d 5 =
      ⟨d.1 + ezMinus, by rw [map_add, d.2, siteParity_ezMinus, zero_add]⟩ := by rfl

private lemma dataIncidentStabs_val_eq_add_unitStep {αx αy αz : ℕ}
    (d : ChamonData αx αy αz) (i : Fin 6) :
    (dataIncidentStabs d i).1 = d.1 + unitStep i := by
  fin_cases i <;> rfl

/-- When $\alpha_x, \alpha_y, \alpha_z \ge 2$, each data qubit is coupled to 6 distinct
stabilizers (`main.tex:913-915`). -/
theorem dataIncidentStabs_injective {αx αy αz : ℕ}
    (hx : 2 ≤ αx) (hy : 2 ≤ αy) (hz : 2 ≤ αz) (d : ChamonData αx αy αz) :
    Function.Injective (dataIncidentStabs d) := by
  intro i j h
  have hval : d.1 + unitStep i = d.1 + unitStep j := by
    rw [← dataIncidentStabs_val_eq_add_unitStep, ← dataIncidentStabs_val_eq_add_unitStep, h]
  exact unitStep_injective hx hy hz (add_left_cancel hval)

private def oppStepIdx : Fin 6 → Fin 6
  | 0 => 1
  | 1 => 0
  | 2 => 3
  | 3 => 2
  | 4 => 5
  | 5 => 4

private lemma unitStep_add_opp {αx αy αz : ℕ} (i : Fin 6) :
    (unitStep i : ChamonSite αx αy αz) + unitStep (oppStepIdx i) = 0 := by
  fin_cases i <;>
    ext <;>
    simp [unitStep, oppStepIdx, exPlus_def, exMinus_def, eyPlus_def, eyMinus_def,
      ezPlus_def, ezMinus_def]

/-- Incidence duality between stabilizer hexagons and data-incident stabilizers: a data qubit `d`
is a vertex of hexagon `s` if and only if `s` is one of the six stabilizers incident to `d`. -/
theorem mem_range_stabHexVertices_iff_mem_range_dataIncidentStabs {αx αy αz : ℕ}
    (s : ChamonStabSite αx αy αz) (d : ChamonData αx αy αz) :
    d ∈ Set.range (stabHexVertices s) ↔ s ∈ Set.range (dataIncidentStabs d) := by
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨oppStepIdx i, Subtype.ext ?_⟩
    rw [dataIncidentStabs_val_eq_add_unitStep, stabHexVertices_val_eq_add_unitStep,
      add_assoc, unitStep_add_opp, add_zero]
  · rintro ⟨i, rfl⟩
    refine ⟨oppStepIdx i, Subtype.ext ?_⟩
    rw [stabHexVertices_val_eq_add_unitStep, dataIncidentStabs_val_eq_add_unitStep,
      add_assoc, unitStep_add_opp, add_zero]

/-- Each data qubit belongs to exactly 6 stabilizer hexagons (hence corresponds to 2 vertices in
a degree-3 hexagonal tessellation, `main.tex:913-915`). -/
theorem card_incidentStabs_of_data {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (hx : 2 ≤ αx) (hy : 2 ≤ αy) (hz : 2 ≤ αz) (d : ChamonData αx αy αz) :
    (Finset.univ.filter fun s : ChamonStabSite αx αy αz =>
      d ∈ Finset.image (stabHexVertices s) Finset.univ).card = 6 := by
  have hset : (Finset.univ.filter fun s : ChamonStabSite αx αy αz =>
      d ∈ Finset.image (stabHexVertices s) Finset.univ) =
      Finset.image (dataIncidentStabs d) Finset.univ := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    simpa [Set.mem_range] using mem_range_stabHexVertices_iff_mem_range_dataIncidentStabs s d
  rw [hset, Finset.card_image_of_injective _ (dataIncidentStabs_injective hx hy hz d),
    Finset.card_univ, Fintype.card_fin]

/-! ### Section 2: Diagonal row ordering and full 3D toric bijection (`Appendix A.1`) -/

/-- Base stabilizer site in the $z$-layer (`(1, 0, z)` if `z` is even, `(0, 0, z)` if `z` is odd).
-/
def layerBaseStab {αx αy αz : ℕ} (z : ZMod (2 * αz)) : ChamonStabSite αx αy αz :=
  ⟨(if coordParity z = 0 then 1 else 0, 0, z), by
    rw [siteParity_eq_coordParity]
    rcases zmod2_cases (coordParity z) with hz | hz
    · simp [hz]
    · simp [hz]⟩

@[simp] theorem layerBaseStab_val {αx αy αz : ℕ} (z : ZMod (2 * αz)) :
    (layerBaseStab (αx := αx) (αy := αy) z).1 = (if coordParity z = 0 then 1 else 0, 0, z) := by
  rfl

private lemma coordParity_castHom_eq {αx αy : ℕ} (k : ZMod (2 * αx * αy)) :
    coordParity (ZMod.castHom (dvd_mul_right (2 * αx) αy) (ZMod (2 * αx)) k) =
      coordParity (ZMod.castHom (⟨αx, by ring⟩ : 2 * αy ∣ 2 * αx * αy) (ZMod (2 * αy)) k) := by
  have hx : (ZMod.castHom (dvd_mul_right 2 αx) (ZMod 2)).comp
      (ZMod.castHom (dvd_mul_right (2 * αx) αy) (ZMod (2 * αx))) =
      ZMod.castHom (show 2 ∣ 2 * αx * αy from ⟨αx * αy, by ring⟩) (ZMod 2) :=
    ZMod.castHom_comp _ _
  have hy : (ZMod.castHom (dvd_mul_right 2 αy) (ZMod 2)).comp
      (ZMod.castHom (⟨αx, by ring⟩ : 2 * αy ∣ 2 * αx * αy) (ZMod (2 * αy))) =
      ZMod.castHom (show 2 ∣ 2 * αx * αy from ⟨αx * αy, by ring⟩) (ZMod 2) :=
    ZMod.castHom_comp _ _
  simp only [coordParity_def]
  change ((ZMod.castHom (dvd_mul_right 2 αx) (ZMod 2)).comp
      (ZMod.castHom (dvd_mul_right (2 * αx) αy) (ZMod (2 * αx)))) k =
    ((ZMod.castHom (dvd_mul_right 2 αy) (ZMod 2)).comp
      (ZMod.castHom (⟨αx, by ring⟩ : 2 * αy ∣ 2 * αx * αy) (ZMod (2 * αy)))) k
  rw [hx, hy]

/-- Toric parameterization sending `(z, k) ∈ ZMod (2*αz) × ZMod (2*αx*αy)` to the `k`-th
stabilizer along the diagonal direction $e_x^+ + e_y^+$ in layer `z` (`main.tex:884-916`).
Well-defined modulo `2 * αx * αy` via the ring projections `2 * αx ∣ 2 * αx * αy` and
`2 * αy ∣ 2 * αx * αy`. -/
def toricStabMap {αx αy αz : ℕ}
    (z : ZMod (2 * αz)) (k : ZMod (2 * αx * αy)) : ChamonStabSite αx αy αz :=
  ⟨((layerBaseStab (αx := αx) (αy := αy) z).1.1 +
      ZMod.castHom (dvd_mul_right (2 * αx) αy) (ZMod (2 * αx)) k,
    ZMod.castHom (⟨αx, by ring⟩ : 2 * αy ∣ 2 * αx * αy) (ZMod (2 * αy)) k,
    z), by
    rw [siteParity_eq_coordParity]
    have hbase := (layerBaseStab (αx := αx) (αy := αy) z).2
    rw [siteParity_eq_coordParity, layerBaseStab_val] at hbase
    simp only [layerBaseStab_val, coordParity_add, coordParity_zero, add_zero] at hbase ⊢
    rw [coordParity_castHom_eq k]
    set a := coordParity (ZMod.castHom (⟨αx, by ring⟩ : 2 * αy ∣ 2 * αx * αy) (ZMod (2 * αy)) k)
    set b := coordParity (if coordParity z = 0 then (1 : ZMod (2 * αx)) else 0)
    calc b + a + a + coordParity z = (a + a) + (b + coordParity z) := by ring
      _ = 0 + 1 := by rw [zmod2_add_self, hbase]
      _ = 1 := zero_add 1⟩

theorem toricStabMap_val {αx αy αz : ℕ}
    (z : ZMod (2 * αz)) (k : ZMod (2 * αx * αy)) :
    (toricStabMap z k).1 =
      ((layerBaseStab (αx := αx) (αy := αy) z).1.1 +
        ZMod.castHom (dvd_mul_right (2 * αx) αy) (ZMod (2 * αx)) k,
       ZMod.castHom (⟨αx, by ring⟩ : 2 * αy ∣ 2 * αx * αy) (ZMod (2 * αy)) k,
       z) := by rfl

@[simp] theorem toricStabMap_snd_snd {αx αy αz : ℕ}
    (z : ZMod (2 * αz)) (k : ZMod (2 * αx * αy)) :
    (toricStabMap z k).1.2.2 = z := by rfl

/-- Evaluating `toricStabMap` at a natural number `n : ℕ` shifts `layerBaseStab z` by
`n • (exPlus + eyPlus)`. -/
theorem toricStabMap_natCast {αx αy αz : ℕ}
    (z : ZMod (2 * αz)) (n : ℕ) :
    (toricStabMap z (n : ZMod (2 * αx * αy))).1 =
      (layerBaseStab (αx := αx) (αy := αy) z).1 + n • (exPlus + eyPlus) := by
  rw [toricStabMap_val]
  ext <;> simp [exPlus_def, eyPlus_def, nsmul_eq_mul]

/-- Explicit `k.val • (exPlus + eyPlus)` formula for `toricStabMap` when `[NeZero αx] [NeZero αy]`.
-/
theorem toricStabMap_eq_add_nsmul {αx αy αz : ℕ} [NeZero αx] [NeZero αy]
    (z : ZMod (2 * αz)) (k : ZMod (2 * αx * αy)) :
    (toricStabMap z k).1 =
      (layerBaseStab (αx := αx) (αy := αy) z).1 + k.val • (exPlus + eyPlus) := by
  have : NeZero (2 * αx * αy) :=
    ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (by decide) (NeZero.ne αx)) (NeZero.ne αy)⟩
  conv_lhs => rw [← ZMod.natCast_zmod_val k]
  exact toricStabMap_natCast z k.val

/-- Stepping `k ↦ k + 1` in `toricStabMap` translates the stabilizer by $e_x^+ + e_y^+$. -/
theorem toricStabMap_add_one {αx αy αz : ℕ}
    (z : ZMod (2 * αz)) (k : ZMod (2 * αx * αy)) :
    (toricStabMap z (k + 1)).1 = (toricStabMap z k).1 + (exPlus + eyPlus) := by
  rw [toricStabMap_val, toricStabMap_val]
  ext
  · simp only [map_add, map_one, exPlus_def, eyPlus_def, Prod.fst_add, add_zero, add_assoc]
  · simp only [map_add, map_one, exPlus_def, eyPlus_def, Prod.snd_add, Prod.fst_add, zero_add]
  · simp only [exPlus_def, eyPlus_def, Prod.snd_add, add_zero]

private lemma toricStabMap_injective {αx αy αz : ℕ} [NeZero αx] [NeZero αy]
    (hxy : Nat.Coprime αx αy) :
    Function.Injective
      (fun p : ZMod (2 * αz) × ZMod (2 * αx * αy) => toricStabMap p.1 p.2) := by
  have : NeZero (2 * αx * αy) :=
    ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (by decide) (NeZero.ne αx)) (NeZero.ne αy)⟩
  rintro ⟨z₁, k₁⟩ ⟨z₂, k₂⟩ h
  have hz : z₁ = z₂ := congrArg (fun s : ChamonStabSite αx αy αz => s.1.2.2) h
  subst hz
  have hval := congrArg Subtype.val h
  rw [toricStabMap_val, toricStabMap_val] at hval
  have hx : ZMod.castHom (dvd_mul_right (2 * αx) αy) (ZMod (2 * αx)) (k₁ - k₂) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact add_left_cancel (congrArg Prod.fst hval)
  have hy : ZMod.castHom (⟨αx, by ring⟩ : 2 * αy ∣ 2 * αx * αy) (ZMod (2 * αy)) (k₁ - k₂) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact congrArg (fun p => p.2.1) hval
  set d : ZMod (2 * αx * αy) := k₁ - k₂
  have hdx : 2 * αx ∣ d.val := by
    rw [← ZMod.natCast_eq_zero_iff]
    rw [← map_natCast (ZMod.castHom (dvd_mul_right (2 * αx) αy) (ZMod (2 * αx))),
      ZMod.natCast_zmod_val]
    exact hx
  have hdy : 2 * αy ∣ d.val := by
    rw [← ZMod.natCast_eq_zero_iff]
    rw [← map_natCast (ZMod.castHom (⟨αx, by ring⟩ : 2 * αy ∣ 2 * αx * αy) (ZMod (2 * αy))),
      ZMod.natCast_zmod_val]
    exact hy
  have hlcm : Nat.lcm (2 * αx) (2 * αy) ∣ d.val := Nat.lcm_dvd hdx hdy
  have hlcm_eq : Nat.lcm (2 * αx) (2 * αy) = 2 * αx * αy := by
    rw [Nat.lcm_mul_left, hxy.lcm_eq_mul, mul_assoc]
  rw [hlcm_eq] at hlcm
  have hd0 : d.val = 0 := Nat.eq_zero_of_dvd_of_lt hlcm (ZMod.val_lt d)
  have hd : d = 0 := by
    rw [← ZMod.natCast_zmod_val d, hd0, Nat.cast_zero]
  exact Prod.ext rfl (sub_eq_zero.mp hd)

/-- **Full 3D toric bijection (`Appendix A.1`, `main.tex:884-916`)**: when $\gcd(\alpha_x, \alpha_y)
= 1$, the stabilizer sublattice $\mathcal{A} \setminus \mathcal{D}$ is in bijection with the
discrete 2-torus $\mathbb{Z}_{2\alpha_z} \times \mathbb{Z}_{2\alpha_x\alpha_y}$ via diagonal rows
along $e_x^+ + e_y^+$ in each $z$-layer. -/
noncomputable def toricStabEquiv {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (hxy : Nat.Coprime αx αy) :
    ZMod (2 * αz) × ZMod (2 * αx * αy) ≃ ChamonStabSite αx αy αz :=
  have : NeZero (2 * αz) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne αz)⟩
  have : NeZero (2 * αx * αy) :=
    ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (by decide) (NeZero.ne αx)) (NeZero.ne αy)⟩
  Equiv.ofBijective (fun p => toricStabMap p.1 p.2)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨toricStabMap_injective hxy, by
        rw [Fintype.card_prod, ZMod.card, ZMod.card, card_chamonStabSite]
        ring⟩)

@[simp] theorem toricStabEquiv_apply {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (hxy : Nat.Coprime αx αy) (p : ZMod (2 * αz) × ZMod (2 * αx * αy)) :
    toricStabEquiv hxy p = toricStabMap p.1 p.2 := by rfl

/-- **Single-layer toric bijection (`Appendix A.1`, `main.tex:887-891`)**: when
$\gcd(\alpha_x, \alpha_y) = 1$, each $z$-plane contains $2\alpha_x\alpha_y$ stabilizers arranged
in a single periodic diagonal row along $e_x^+ + e_y^+$. -/
noncomputable def toricLayerEquiv {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (hxy : Nat.Coprime αx αy) (z : ZMod (2 * αz)) :
    ZMod (2 * αx * αy) ≃ {s : ChamonStabSite αx αy αz // s.1.2.2 = z} :=
  Equiv.ofBijective (fun k => ⟨toricStabMap z k, rfl⟩) ⟨by
    intro k₁ k₂ h
    have h1 : toricStabMap z k₁ = toricStabMap z k₂ := congrArg Subtype.val h
    exact congrArg Prod.snd (toricStabMap_injective hxy (a₁ := (z, k₁)) (a₂ := (z, k₂)) h1), by
    rintro ⟨s, hs⟩
    obtain ⟨⟨z', k⟩, hzk⟩ := (toricStabEquiv hxy).surjective s
    have hz' : z' = z := by
      have := congrArg (fun u : ChamonStabSite αx αy αz => u.1.2.2) hzk
      simpa [toricStabEquiv_apply, hs] using this
    subst hz'
    exact ⟨k, Subtype.ext hzk⟩⟩

@[simp] theorem toricLayerEquiv_apply {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (hxy : Nat.Coprime αx αy) (z : ZMod (2 * αz)) (k : ZMod (2 * αx * αy)) :
    (toricLayerEquiv hxy z k).1 = toricStabMap z k := by rfl

/-- Every $z$-layer contains exactly $2\alpha_x\alpha_y$ stabilizers when
$\gcd(\alpha_x, \alpha_y) = 1$. -/
theorem card_chamonStabSite_layer {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (hxy : Nat.Coprime αx αy) (z : ZMod (2 * αz)) :
    Fintype.card {s : ChamonStabSite αx αy αz // s.1.2.2 = z} = 2 * αx * αy := by
  have : NeZero (2 * αx * αy) :=
    ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (by decide) (NeZero.ne αx)) (NeZero.ne αy)⟩
  rw [← Fintype.card_congr (toricLayerEquiv hxy z), ZMod.card]

/-- Diagonal neighbor `s + (e_x^+ + e_y^+)` of a stabilizer site `s` in the same $z$-plane. -/
def diagStepStab {αx αy αz : ℕ} (s : ChamonStabSite αx αy αz) : ChamonStabSite αx αy αz :=
  ⟨s.1 + (exPlus + eyPlus), by
    rw [map_add, map_add, s.2, siteParity_exPlus, siteParity_eyPlus]; decide⟩

@[simp] theorem diagStepStab_val {αx αy αz : ℕ} (s : ChamonStabSite αx αy αz) :
    (diagStepStab s).1 = s.1 + (exPlus + eyPlus) := by rfl

/-- The two data qubits `s + e_x^+` and `s + e_y^+` coincide with `s' + e_y^-` and `s' + e_x^-`
of the diagonally adjacent stabilizer `s' = s + (e_x^+ + e_y^+)`. -/
theorem diagStepStab_shared_vertices {αx αy αz : ℕ} (s : ChamonStabSite αx αy αz) :
    stabHexVertices s 0 = stabHexVertices (diagStepStab s) 3 ∧
    stabHexVertices s 2 = stabHexVertices (diagStepStab s) 1 := by
  constructor <;> apply Subtype.ext <;> ext <;>
    simp [exPlus_def, exMinus_def, eyPlus_def, eyMinus_def]

/-- **Shared edge between adjacent hexagons (`main.tex:886-888`)**: for `2 ≤ αx` and `2 ≤ αy`,
the hexagons of `s` and `s' = s + (e_x^+ + e_y^+)` intersect in exactly the two data qubits
`{s + e_x^+, s + e_y^+}`. -/
theorem stabHexVertices_inter_diagStepStab {αx αy αz : ℕ}
    (hx : 2 ≤ αx) (hy : 2 ≤ αy) (s : ChamonStabSite αx αy αz) :
    Finset.image (stabHexVertices s) Finset.univ ∩
      Finset.image (stabHexVertices (diagStepStab s)) Finset.univ =
      {stabHexVertices s 0, stabHexVertices s 2} := by
  have hx1 : (1 : ZMod (2 * αx)) ≠ 0 := zmod_one_ne_zero_of_ge_two hx
  have hx2 : (1 : ZMod (2 * αx)) ≠ -1 := zmod_one_ne_neg_one_of_ge_two hx
  have hy1 : (1 : ZMod (2 * αy)) ≠ 0 := zmod_one_ne_zero_of_ge_two hy
  have hy2 : (1 : ZMod (2 * αy)) ≠ -1 := zmod_one_ne_neg_one_of_ge_two hy
  have hshared := diagStepStab_shared_vertices s
  ext d
  simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨i, rfl⟩, ⟨j, hj⟩⟩
    have hval : (unitStep i : ChamonSite αx αy αz) = (exPlus + eyPlus) + unitStep j := by
      have h0 : s.1 + unitStep i = s.1 + ((exPlus + eyPlus) + unitStep j) := by
        rw [← stabHexVertices_val_eq_add_unitStep, ← hj, stabHexVertices_val_eq_add_unitStep,
          diagStepStab_val, add_assoc]
      exact add_left_cancel h0
    fin_cases i
    · left; rfl
    · exfalso
      fin_cases j <;>
        simp only [unitStep, exPlus_def, exMinus_def, eyPlus_def, eyMinus_def, ezPlus_def,
          ezMinus_def, Prod.mk_add_mk, add_zero, zero_add, add_neg_cancel, Prod.mk.injEq] at hval
      · exact hy1 hval.2.1.symm
      · exact hy1 hval.2.1.symm
      · exact hx2 hval.1.symm
      · exact hx2 hval.1.symm
      · exact hy1 hval.2.1.symm
      · exact hy1 hval.2.1.symm
    · right; rfl
    · exfalso
      fin_cases j <;>
        simp only [unitStep, exPlus_def, exMinus_def, eyPlus_def, eyMinus_def, ezPlus_def,
          ezMinus_def, Prod.mk_add_mk, add_zero, zero_add, add_neg_cancel, Prod.mk.injEq] at hval
      · exact hy2 hval.2.1.symm
      · exact hy2 hval.2.1.symm
      · exact hx1 hval.1.symm
      · exact hx1 hval.1.symm
      · exact hx1 hval.1.symm
      · exact hx1 hval.1.symm
    · exfalso
      fin_cases j <;>
        simp only [unitStep, exPlus_def, exMinus_def, eyPlus_def, eyMinus_def, ezPlus_def,
          ezMinus_def, Prod.mk_add_mk, add_zero, zero_add, add_neg_cancel, Prod.mk.injEq] at hval
      · exact hy1 hval.2.1.symm
      · exact hy1 hval.2.1.symm
      · exact hx1 hval.1.symm
      · exact hx1 hval.1.symm
      · exact hx1 hval.1.symm
      · exact hx1 hval.1.symm
    · exfalso
      fin_cases j <;>
        simp only [unitStep, exPlus_def, exMinus_def, eyPlus_def, eyMinus_def, ezPlus_def,
          ezMinus_def, Prod.mk_add_mk, add_zero, zero_add, add_neg_cancel, Prod.mk.injEq] at hval
      · exact hy1 hval.2.1.symm
      · exact hy1 hval.2.1.symm
      · exact hx1 hval.1.symm
      · exact hx1 hval.1.symm
      · exact hx1 hval.1.symm
      · exact hx1 hval.1.symm
  · rintro (rfl | rfl)
    · exact ⟨⟨0, rfl⟩, ⟨3, hshared.1.symm⟩⟩
    · exact ⟨⟨2, rfl⟩, ⟨1, hshared.2.symm⟩⟩

/-- Adjacent hexagons along $e_x^+ + e_y^+$ share exactly 2 data qubits (`main.tex:886-888`). -/
theorem card_stabHexVertices_inter_diagStepStab {αx αy αz : ℕ}
    (hx : 2 ≤ αx) (hy : 2 ≤ αy) (s : ChamonStabSite αx αy αz) :
    (Finset.image (stabHexVertices s) Finset.univ ∩
      Finset.image (stabHexVertices (diagStepStab s)) Finset.univ).card = 2 := by
  rw [stabHexVertices_inter_diagStepStab hx hy s, Finset.card_pair]
  intro h
  have hval := congrArg (fun d : ChamonData αx αy αz => d.1.1) h
  simp only [stabHexVertices_zero, stabHexVertices_two, exPlus_def, eyPlus_def,
    Prod.fst_add, add_zero] at hval
  exact zmod_one_ne_zero_of_ge_two hx (by simpa [add_eq_left] using hval)

/-- Consecutive hexagons `toricStabMap z k` and `toricStabMap z (k + 1)` in a toric row share
exactly 2 data qubits. -/
theorem card_stabHexVertices_inter_toricStabMap_succ {αx αy αz : ℕ}
    (hx : 2 ≤ αx) (hy : 2 ≤ αy) (z : ZMod (2 * αz)) (k : ZMod (2 * αx * αy)) :
    (Finset.image (stabHexVertices (toricStabMap z k)) Finset.univ ∩
      Finset.image (stabHexVertices (toricStabMap z (k + 1))) Finset.univ).card = 2 := by
  have hnext : toricStabMap z (k + 1) = diagStepStab (toricStabMap z k) :=
    Subtype.ext (toricStabMap_add_one z k)
  rw [hnext]
  exact card_stabHexVertices_inter_diagStepStab hx hy (toricStabMap z k)

/-! ### Section 3: Example 3 (`main.tex:917-923`) -/

/-- **Example 3 (`main.tex:917-923`)**: for $(\alpha_x, \alpha_y, \alpha_z) = (2, 3, 5)$,
$\gcd(2, 3) = 1$, each of the $2\alpha_z = 10$ layers contains $2\alpha_x\alpha_y = 12$ regular
hexagons, and the entire toric representation contains $4\alpha_x\alpha_y\alpha_z = 120$ regular
hexagons. -/
theorem example3_toric_2_3_5 :
    Nat.Coprime 2 3 ∧
    (∀ z : ZMod (2 * 5), Fintype.card {s : ChamonStabSite 2 3 5 // s.1.2.2 = z} = 12) ∧
    Fintype.card (ZMod (2 * 5)) = 10 ∧
    Fintype.card (ChamonStabSite 2 3 5) = 120 := by
  have hcop : Nat.Coprime 2 3 := by decide
  refine ⟨hcop, ?_, ?_, ?_⟩
  · intro z
    exact card_chamonStabSite_layer hcop z
  · exact ZMod.card 10
  · exact card_chamonStabSite 2 3 5

/-! ### Section 4: Full-plane chain $Z_{L0} Z_{L1}$ and half-chain weights (`Appendix A.2`) -/

/-- The diagonal full-plane chain $Z_L = Z_{L0} Z_{L1}$ covers all data qubits in the $z = 0$
plane (`Appendix A.2`, `main.tex:938-939`). -/
theorem fullPlaneZChain_eq_plane_zero {αx αy αz : ℕ} :
    halfPlaneZVec (αx := αx) (αy := αy) (αz := αz) 0 + halfPlaneZVec 1 =
      fun d => if d.1.2.2 = 0 then 1 else 0 := by
  funext d
  simp only [Pi.add_apply, halfPlaneZVec_def, halfPlaneZVecAt_apply, baseGen_zero, baseGen_one,
    coordParity_zero, coordParity_one]
  by_cases hz : d.1.2.2 = 0
  · rcases zmod2_cases (coordParity d.1.2.1) with hy | hy <;> simp [hz, hy]
  · simp [hz]

/-- Exact Pauli symplectic weight of each half-plane $Z$ operator:
$|\mathcal{D}_z^{g_i}| = \alpha_x \alpha_y$ (`main.tex:946`). -/
theorem pauliSymplecticWeight_halfPlaneZVec {αx αy αz : ℕ}
    [NeZero αx] [NeZero αy] [NeZero αz] (i : Fin 4) :
    pauliSymplecticWeight (0 : ChamonData αx αy αz → ZMod 2) (halfPlaneZVec i) = αx * αy := by
  rw [pauliSymplecticWeight_def, ← card_halfPlaneZVec (αx := αx) (αy := αy) (αz := αz) i]
  congr 1
  ext d
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.zero_apply, ne_eq, not_true_eq_false,
    false_or]
  rcases zmod2_cases (halfPlaneZVec i d) with h | h <;> simp [h]

/-- Exact Pauli symplectic weight of each half-plane $X$ operator:
$|\mathcal{D}_x^{g_i}| = \alpha_y \alpha_z$ (`main.tex:947-948`). -/
theorem pauliSymplecticWeight_halfPlaneXVec {αx αy αz : ℕ}
    [NeZero αx] [NeZero αy] [NeZero αz] (i : Fin 4) :
    pauliSymplecticWeight (halfPlaneXVec (αx := αx) (αy := αy) (αz := αz) i) 0 = αy * αz := by
  rw [pauliSymplecticWeight_def, ← card_halfPlaneXVec (αx := αx) (αy := αy) (αz := αz) i]
  congr 1
  ext d
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.zero_apply, ne_eq, not_true_eq_false,
    or_false]
  rcases zmod2_cases (halfPlaneXVec i d) with h | h <;> simp [h]

/-- Summary of half-chain logical operator weights (`main.tex:946-948`):
`wt(Z_{L0}) = αx * αy` and `wt(X_{L0}) = αy * αz`. -/
theorem halfChain_weights {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz] :
    pauliSymplecticWeight (0 : ChamonData αx αy αz → ZMod 2) (halfPlaneZVec 0) = αx * αy ∧
    pauliSymplecticWeight (halfPlaneXVec (αx := αx) (αy := αy) (αz := αz) 0) 0 = αy * αz :=
  ⟨pauliSymplecticWeight_halfPlaneZVec 0, pauliSymplecticWeight_halfPlaneXVec 0⟩

/-- The full-plane chain $Z_{L0} Z_{L1}$ has Pauli weight $2\alpha_x\alpha_y$, covering all
data qubits in the $z = 0$ plane (`main.tex:938-939`). -/
theorem fullPlaneZChain_weight {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz] :
    pauliSymplecticWeight (0 : ChamonData αx αy αz → ZMod 2)
      (halfPlaneZVec 0 + halfPlaneZVec 1) = 2 * αx * αy := by
  rw [pauliSymplecticWeight_def]
  have hdisj : Disjoint
      (Finset.univ.filter fun d : ChamonData αx αy αz => halfPlaneZVec 0 d = 1)
      (Finset.univ.filter fun d : ChamonData αx αy αz => halfPlaneZVec 1 d = 1) := by
    rw [Finset.disjoint_filter]
    intro d _ h0 h1
    have h0' := halfPlaneZVec_disjoint (show (0 : Fin 4) ≠ 1 by decide) d h0
    rw [h0'] at h1
    exact absurd h1 (by decide)
  have hunion : (Finset.univ.filter fun d : ChamonData αx αy αz =>
      (0 : ChamonData αx αy αz → ZMod 2) d ≠ 0 ∨
      ((halfPlaneZVec (αx := αx) (αy := αy) (αz := αz) 0 +
        halfPlaneZVec (αx := αx) (αy := αy) (αz := αz) 1) :
          ChamonData αx αy αz → ZMod 2) d ≠ 0) =
      (Finset.univ.filter fun d : ChamonData αx αy αz => halfPlaneZVec 0 d = 1) ∪
      (Finset.univ.filter fun d : ChamonData αx αy αz => halfPlaneZVec 1 d = 1) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Pi.zero_apply,
      ne_eq, not_true_eq_false, false_or, Pi.add_apply]
    rcases zmod2_cases (halfPlaneZVec 0 d) with h0 | h0 <;>
      rcases zmod2_cases (halfPlaneZVec 1 d) with h1 | h1
    · simp [h0, h1]
    · simp [h0, h1]
    · simp [h0, h1]
    · exfalso
      have h0' := halfPlaneZVec_disjoint (show (0 : Fin 4) ≠ 1 by decide) d h0
      rw [h0'] at h1
      exact absurd h1 (by decide)
  rw [hunion, Finset.card_union_of_disjoint hdisj, card_halfPlaneZVec 0, card_halfPlaneZVec 1]
  ring

/-- The full-plane chain $Z_{L0} Z_{L1}$ commutes symplectically with every stabilizer generator. -/
theorem fullPlaneZChain_comm_stab {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (s : ChamonStabSite αx αy αz) :
    symplecticPairing (stabXVec s) (stabZVec s) 0 (halfPlaneZVec 0 + halfPlaneZVec 1) = 0 := by
  have hadd : symplecticPairing (stabXVec s) (stabZVec s) 0 (halfPlaneZVec 0 + halfPlaneZVec 1) =
      symplecticPairing (stabXVec s) (stabZVec s) 0 (halfPlaneZVec 0) +
      symplecticPairing (stabXVec s) (stabZVec s) 0 (halfPlaneZVec 1) := by
    simp only [symplecticPairing_def, dotProduct_add, dotProduct_zero, add_zero]
  rw [hadd, halfPlaneZVec_def, halfPlaneZVec_def,
    symplecticPairing_stab_halfPlaneZAt, symplecticPairing_stab_halfPlaneZAt, add_zero]

/-- Operator-level normalizer membership: $Z_{L0} Z_{L1} \in N(\mathcal{S}_{\mathcal{D}})$. -/
theorem fullPlaneZChain_mem_normalizer {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz] :
    halfPlaneZOp (αx := αx) (αy := αy) (αz := αz) 0 * halfPlaneZOp 1 ∈
      Subgroup.normalizer
        ((chamonStabilizer αx αy αz).subgroupOf (Matrix.pauliGroup (ChamonData αx αy αz)) :
          Set (Matrix.pauliGroup (ChamonData αx αy αz))) := by
  rw [mem_normalizer_chamon_iff]
  intro s
  rw [halfPlaneZOp_def, halfPlaneZOp_def, pauliZUnitary_mul, pauliZUnitary_def,
    pauliSymplecticRepr_pauliHermUnitary]
  exact fullPlaneZChain_comm_stab s

/-- When $\alpha_y$ is odd, the full-plane chain $Z_{L0} Z_{L1}$ anticommutes with $X_{L0}$
(`main.tex:938-939`). -/
theorem fullPlaneZChain_anticomm_halfPlaneXOp {αx αy αz : ℕ}
    [NeZero αx] [NeZero αy] [NeZero αz] (hodd : Odd αy) :
    (halfPlaneXOp (αx := αx) (αy := αy) (αz := αz) 0).1.1 *
      (halfPlaneZOp (αx := αx) (αy := αy) (αz := αz) 0 * halfPlaneZOp 1).1.1 =
      -((halfPlaneZOp (αx := αx) (αy := αy) (αz := αz) 0 * halfPlaneZOp 1).1.1 *
        (halfPlaneXOp (αx := αx) (αy := αy) (αz := αz) 0).1.1) := by
  have hαy : (αy : ZMod 2) = 1 := by
    obtain ⟨m, rfl⟩ := hodd
    push_cast
    have h2 : (2 : ZMod 2) = 0 := by decide
    simp [h2]
  have hmul : halfPlaneZOp (αx := αx) (αy := αy) (αz := αz) 0 * halfPlaneZOp 1 =
      pauliZUnitary (halfPlaneZVec 0 + halfPlaneZVec 1) := by
    rw [halfPlaneZOp_def, halfPlaneZOp_def, pauliZUnitary_mul]
  rw [hmul, halfPlaneXOp_def, pauliXUnitary_def, pauliZUnitary_def]
  have hcomm := pauliHermUnitary_mul_comm
    (halfPlaneXVec (αx := αx) (αy := αy) (αz := αz) 0) 0
    0 (halfPlaneZVec 0 + halfPlaneZVec 1)
  have hsp : symplecticPairing (halfPlaneXVec (αx := αx) (αy := αy) (αz := αz) 0) 0
      0 (halfPlaneZVec 0 + halfPlaneZVec 1) = 1 := by
    rw [symplecticPairing_def, dotProduct_add, zero_dotProduct, add_zero,
      halfPlaneXVec_dotProduct_halfPlaneZVec, halfPlaneXVec_dotProduct_halfPlaneZVec]
    simp [hαy]
  rw [hsp] at hcomm
  simpa [ZMod.val_one] using hcomm

/-- When $\alpha_y$ is odd, the full-plane chain $Z_{L0} Z_{L1}$ is a nontrivial logical operator
(it does not belong to $Z(\mathcal{P}) \sqcup \mathcal{S}_{\mathcal{D}}$). -/
theorem fullPlaneZChain_not_mem_center_sup {αx αy αz : ℕ}
    [NeZero αx] [NeZero αy] [NeZero αz] (hodd : Odd αy) :
    halfPlaneZOp (αx := αx) (αy := αy) (αz := αz) 0 * halfPlaneZOp 1 ∉
      Subgroup.center (Matrix.pauliGroup (ChamonData αx αy αz)) ⊔
        (chamonStabilizer αx αy αz).subgroupOf (Matrix.pauliGroup (ChamonData αx αy αz)) := by
  intro hmem
  have hαy : (αy : ZMod 2) = 1 := by
    obtain ⟨m, rfl⟩ := hodd
    push_cast
    have h2 : (2 : ZMod 2) = 0 := by decide
    simp [h2]
  have hstab := (mem_center_sup_chamon_iff _).mp hmem
  rw [halfPlaneZOp_def, halfPlaneZOp_def, pauliZUnitary_mul, pauliZUnitary_def,
    pauliSymplecticRepr_pauliHermUnitary, mem_chamonStabSpace_iff] at hstab
  obtain ⟨R, hR⟩ := hstab
  have hsp : symplecticPairing (0 : ChamonData αx αy αz → ZMod 2)
      (halfPlaneZVec 0 + halfPlaneZVec 1) (halfPlaneXVec 0) 0 = 0 := by
    have hZ : halfPlaneZVec (αx := αx) (αy := αy) (αz := αz) 0 + halfPlaneZVec 1 =
        ∑ s ∈ R, stabZVec s := congrArg Prod.snd hR
    rw [symplecticPairing_def, dotProduct_zero, zero_add, hZ, sum_dotProduct]
    refine Finset.sum_eq_zero fun s _ => ?_
    have h0 := symplecticPairing_stab_halfPlaneXAt (baseGen αx αy αz 0) s
    simpa [symplecticPairing_def, halfPlaneXVec_def] using h0
  have hsp1 : symplecticPairing (0 : ChamonData αx αy αz → ZMod 2)
      (halfPlaneZVec 0 + halfPlaneZVec 1) (halfPlaneXVec 0) 0 = 1 := by
    rw [symplecticPairing_comm, symplecticPairing_def, dotProduct_add, zero_dotProduct, add_zero,
      halfPlaneXVec_dotProduct_halfPlaneZVec, halfPlaneXVec_dotProduct_halfPlaneZVec]
    simp [hαy]
  rw [hsp] at hsp1
  exact absurd hsp1 (by decide)

end

end Papers.arxiv_2303_05267
