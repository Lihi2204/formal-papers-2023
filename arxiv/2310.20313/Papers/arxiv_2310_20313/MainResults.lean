module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zhengyang Tang and Shuqiang Zhu,
"Perturbing Masses: A Study of Centered Co-Circular Configurations in Power-Law n-Body Problems",
arXiv:2310.20313 (v1), https://arxiv.org/abs/2310.20313.
Original paper copyright (c) 2023 Zhengyang Tang and Shuqiang Zhu, licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv-2310.20313/README.md.
-/

public import Papers.arxiv_2310_20313.CyclicPolygon
public import Papers.arxiv_2310_20313.DihedralCriterion

/-!
# Nonexistence of Centered Co-Circular Power-Law Central Configurations for Perturbed Masses

This module formalizes the main mass-rigidity and nonexistence theorems of Section 3
(`\label{sec:thm1}`) of Zhengyang Tang and Shuqiang Zhu, *Perturbing Masses: A Study of Centered
Co-Circular Configurations in Power-Law n-Body Problems* (`arXiv:2310.20313v1`), in Lean with
standard axioms:

1. **All masses equal except two (`\label{thm:twounequal}`, Subsection 3.1)**: in the general
   $\alpha$-power-law $n$-body problem ($\alpha > 0$), no centered co-circular central configuration
   exists when all positive masses are equal except for exactly two indices.
2. **Two groups of equal masses (`\label{thm:three}` and `\label{thm:main}`, Subsections 3.2–3.3)**:
   in the general $\alpha$-power-law $n$-body problem ($\alpha > 0$), when positive masses can be
   partitioned into two groups of equal masses (in particular when the second group has cardinality
   $3$, or whenever `Set.range m` has cardinality at most $2$), no centered co-circular central
   configuration exists unless all masses are equal; combined with the regular $n$-gon construction,
   this yields a sharp necessary-and-sufficient characterization for $n \ge 2$.
3. **Concrete multi-body benchmark witnesses**: explicit $5$-, $6$-, and $7$-body mass vectors
   verifying non-vacuity and sharpness of every hypothesis regime.

## Main declarations

- Dihedral quadratic-form transport:
  `Papers.arxiv_2310_20313.invDistPowQuadForm_dihedral`,
  `Papers.arxiv_2310_20313.invDistPowQuadForm_dihedral_conj`.
- Subsection 3.1 — All masses equal except two (`\label{thm:twounequal}`):
  `Papers.arxiv_2310_20313.exists_dihedral_quadForm_neg_of_ncard_ne_eq_two`,
  `Papers.arxiv_2310_20313.not_mem_centeredCoCircularConfigSet_of_ncard_ne_eq_two`,
  `Papers.arxiv_2310_20313.not_mem_centeredCoCircularConfigSet_of_three_le_of_ncard_ne_eq_two`,
  `not_isCenteredCosphericalPowerLawCentralConfig_complex_of_ncard_ne_eq_two`,
  `Papers.arxiv_2310_20313.not_isCenteredCosphericalPowerLawCentralConfig_plane_of_ncard_ne_eq_two`,
  `not_isCenteredCosphericalPowerLawCentralConfig_complex_of_three_le_ncard_eq_two`,
  `not_isCenteredCosphericalPowerLawCentralConfig_plane_of_three_le_ncard_eq_two`.
- Subsections 3.2 & 3.3 — Two groups of equal masses (`\label{thm:three}`, `\label{thm:main}`):
  `Papers.arxiv_2310_20313.shift_quadForm_neg_of_two_values`,
  `Papers.arxiv_2310_20313.eq_of_mem_centeredCoCircularConfigSet_of_card_eq_three`,
  `eq_of_isCenteredCosphericalPowerLawCentralConfig_complex_of_card_eq_three`,
  `Papers.arxiv_2310_20313.eq_of_isCenteredCosphericalPowerLawCentralConfig_plane_of_card_eq_three`,
  `Papers.arxiv_2310_20313.not_isCenteredCosphericalPowerLawCentralConfig_plane_of_card_eq_three`,
  `Papers.arxiv_2310_20313.eq_of_mem_centeredCoCircularConfigSet_of_two_groups`,
  `Papers.arxiv_2310_20313.eq_of_mem_centeredCoCircularConfigSet_of_ncard_range_le_two`,
  `Papers.arxiv_2310_20313.eq_of_isCenteredCosphericalPowerLawCentralConfig_complex_of_two_groups`,
  `Papers.arxiv_2310_20313.eq_of_isCenteredCosphericalPowerLawCentralConfig_plane_of_two_groups`,
  `eq_of_isCenteredCosphericalPowerLawCentralConfig_complex_of_ncard_range_le_two`,
  `eq_of_isCenteredCosphericalPowerLawCentralConfig_plane_of_ncard_range_le_two`,
  `Papers.arxiv_2310_20313.not_isCenteredCosphericalPowerLawCentralConfig_plane_of_two_groups`,
  `not_isCenteredCosphericalPowerLawCentralConfig_plane_of_ncard_range_le_two`,
  `Papers.arxiv_2310_20313.exists_isCenteredCosphericalPowerLawCentralConfig_plane_iff_forall_eq`.
- Concrete intended-domain witnesses:
  `Papers.arxiv_2310_20313.fiveBody_twoUnequal_no_coCircular`,
  `Papers.arxiv_2310_20313.sixBody_antipodalPair_no_coCircular`,
  `Papers.arxiv_2310_20313.sevenBody_groupThree_no_coCircular`,
  `Papers.arxiv_2310_20313.sixBody_equalMass_exists_coCircular`.

## Source correspondence

Corresponds to `CC0-with_Tang-4.tex` (`arXiv:2310.20313v1`),
Section 1 (`\label{thm:twounequal}` and `\label{thm:main}`, lines 126–133) and Section 3
(`\label{sec:thm1}`, lines 320–580):

- `\label{thm:twounequal}` and Subsection 3.1 (`\label{subsec:thm1}`, lines 126–129, 327–393):
  `Papers.arxiv_2310_20313.exists_dihedral_quadForm_neg_of_ncard_ne_eq_two`,
  `Papers.arxiv_2310_20313.not_mem_centeredCoCircularConfigSet_of_ncard_ne_eq_two`,
  `Papers.arxiv_2310_20313.not_mem_centeredCoCircularConfigSet_of_three_le_of_ncard_ne_eq_two`,
  `not_isCenteredCosphericalPowerLawCentralConfig_complex_of_ncard_ne_eq_two`,
  `Papers.arxiv_2310_20313.not_isCenteredCosphericalPowerLawCentralConfig_plane_of_ncard_ne_eq_two`,
  `not_isCenteredCosphericalPowerLawCentralConfig_complex_of_three_le_ncard_eq_two`,
  `not_isCenteredCosphericalPowerLawCentralConfig_plane_of_three_le_ncard_eq_two`.
- `\label{thm:three}` and Subsection 3.2 (`\label{subsec:thm2-1}`, lines 465–518):
  `Papers.arxiv_2310_20313.eq_of_mem_centeredCoCircularConfigSet_of_card_eq_three`,
  `eq_of_isCenteredCosphericalPowerLawCentralConfig_complex_of_card_eq_three`,
  `Papers.arxiv_2310_20313.eq_of_isCenteredCosphericalPowerLawCentralConfig_plane_of_card_eq_three`,
  `Papers.arxiv_2310_20313.not_isCenteredCosphericalPowerLawCentralConfig_plane_of_card_eq_three`.
- `\label{thm:main}` and Subsection 3.3 (lines 131–133, 552–580):
  `Papers.arxiv_2310_20313.shift_quadForm_neg_of_two_values`,
  `Papers.arxiv_2310_20313.eq_of_mem_centeredCoCircularConfigSet_of_two_groups`,
  `Papers.arxiv_2310_20313.eq_of_mem_centeredCoCircularConfigSet_of_ncard_range_le_two`,
  `Papers.arxiv_2310_20313.eq_of_isCenteredCosphericalPowerLawCentralConfig_complex_of_two_groups`,
  `Papers.arxiv_2310_20313.eq_of_isCenteredCosphericalPowerLawCentralConfig_plane_of_two_groups`,
  `eq_of_isCenteredCosphericalPowerLawCentralConfig_complex_of_ncard_range_le_two`,
  `eq_of_isCenteredCosphericalPowerLawCentralConfig_plane_of_ncard_range_le_two`,
  `Papers.arxiv_2310_20313.not_isCenteredCosphericalPowerLawCentralConfig_plane_of_two_groups`,
  `not_isCenteredCosphericalPowerLawCentralConfig_plane_of_ncard_range_le_two`,
  `Papers.arxiv_2310_20313.exists_isCenteredCosphericalPowerLawCentralConfig_plane_iff_forall_eq`.
-/

public section

namespace Papers.arxiv_2310_20313

open Dynamics

/-! ### Dihedral quadratic-form transport -/

private lemma dihedralMassAction_sub {n : ℕ} (g : DihedralGroup n) (x y : Fin n → ℝ) :
    dihedralMassAction g (x - y) = dihedralMassAction g x - dihedralMassAction g y := by
  ext k
  simp [dihedralMassAction_apply]

/-- Dihedral invariance of `invDistPowQuadForm` on `angularSimplex n`. -/
theorem invDistPowQuadForm_dihedral {n : ℕ} (α : ℝ) (g : DihedralGroup n)
    {θ : Fin n → ℝ} (hθ : θ ∈ angularSimplex n) (x : Fin n → ℝ) :
    invDistPowQuadForm α (dihedralAngleAction g θ) (dihedralMassAction g x) =
      invDistPowQuadForm α θ x := by
  rw [← two_mul_coCircularPotential_eq_invDistPowQuadForm,
    ← two_mul_coCircularPotential_eq_invDistPowQuadForm, coCircularPotential_dihedral α g x hθ]

/-- Conjugation transport identity relating the dihedral mass perturbation of a rotated/reflected
configuration `(dihedralMassAction g₀ m, dihedralAngleAction g₀ θ)` under `g₁` to the perturbation
of `(m, θ)` under `g₀⁻¹ * g₁ * g₀`. -/
theorem invDistPowQuadForm_dihedral_conj {n : ℕ} (α : ℝ) (g₀ g₁ : DihedralGroup n)
    {θ : Fin n → ℝ} (hθ : θ ∈ angularSimplex n) (m : Fin n → ℝ) :
    invDistPowQuadForm α (dihedralAngleAction g₀ θ)
        (dihedralMassAction g₁ (dihedralMassAction g₀ m) - dihedralMassAction g₀ m) =
      invDistPowQuadForm α θ (dihedralMassAction (g₀⁻¹ * g₁ * g₀) m - m) := by
  have hg : g₀ * (g₀⁻¹ * g₁ * g₀) = g₁ * g₀ := by
    rw [← mul_assoc g₀, ← mul_assoc g₀, mul_inv_cancel, one_mul]
  rw [← invDistPowQuadForm_dihedral α g₀ hθ (dihedralMassAction (g₀⁻¹ * g₁ * g₀) m - m),
    dihedralMassAction_sub, ← dihedralMassAction_mul g₀, hg, dihedralMassAction_mul]

/-! ### Subsection 3.1: Nonexistence when all masses are equal except two -/

private lemma three_le_of_mem_range_of_ncard_ne_eq_two {n : ℕ} {m : Fin n → ℝ} {c : ℝ}
    (hc : c ∈ Set.range m) (hne : ({k : Fin n | m k ≠ c}).ncard = 2) : 3 ≤ n := by
  obtain ⟨k₀, rfl⟩ := hc
  let S : Set (Fin n) := {k : Fin n | m k ≠ m k₀}
  have hk₀ : k₀ ∉ S := by simp [S]
  have hcard : (insert k₀ S).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem hk₀, hne]
  have hle : (insert k₀ S).ncard ≤ n := by
    simpa using Set.ncard_le_card (insert k₀ S)
  omega

private lemma mem_range_of_three_le_of_ncard_ne_eq_two {n : ℕ} (hn : 3 ≤ n) {m : Fin n → ℝ}
    {c : ℝ} (hne : ({k : Fin n | m k ≠ c}).ncard = 2) : c ∈ Set.range m := by
  by_contra hnot
  have huniv : {k : Fin n | m k ≠ c} = Set.univ := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact fun hk ↦ hnot ⟨k, hk⟩
  rw [huniv, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at hne
  omega

private lemma finRotate_val_of_lt {n : ℕ} {u : Fin n} (hu : u.val + 1 < n) :
    (finRotate n u).val = u.val + 1 := by
  have hv := dihedralMassPerm_r_natCast_val 1 u
  rw [Nat.cast_one, dihedralMassPerm_r_one, Nat.mod_eq_of_lt hu] at hv
  exact hv

private lemma finRotate_val_of_last {n : ℕ} {u : Fin n} (hu : ¬ u.val + 1 < n) :
    (finRotate n u).val = 0 := by
  have hv := dihedralMassPerm_r_natCast_val 1 u
  rw [Nat.cast_one, dihedralMassPerm_r_one, show u.val + 1 = n by omega, Nat.mod_self] at hv
  exact hv

private lemma quadForm_neg_normalized_two_unequal {n : ℕ} (hn : 3 ≤ n) {α : ℝ} (hα : 0 < α)
    {m' θ' : Fin n → ℝ} (hθ' : θ' ∈ angularSimplex n) {c : ℝ} {j : Fin n}
    (hj_lt : j.val + 1 < n) (hmj : m' j ≠ c) (hmlast : m' ⟨n - 1, by omega⟩ ≠ c)
    (hm_other : ∀ u : Fin n, u ≠ j → u ≠ ⟨n - 1, by omega⟩ → m' u = c) :
    ∃ g₁ : DihedralGroup n,
      invDistPowQuadForm α θ' (dihedralMassAction g₁ m' - m') < 0 := by
  let last : Fin n := ⟨n - 1, by omega⟩
  change m' last ≠ c at hmlast
  have hj_ne_last : j ≠ last := Fin.ne_of_val_ne (by dsimp [last]; omega)
  by_cases hmid : n - 2 - j.val ≠ j.val
  · refine ⟨DihedralGroup.sr 0, ?_⟩
    let j' : Fin n := ⟨n - 2 - j.val, by omega⟩
    have hj'_lt : j'.val + 1 < n := by dsimp [j']; omega
    have hj'_ne_j : j' ≠ j := Fin.ne_of_val_ne (by dsimp [j']; exact hmid)
    have hj'_ne_last : j' ≠ last := Fin.ne_of_val_ne (by dsimp [j', last]; omega)
    let σ := dihedralMassPerm (DihedralGroup.sr 0 : DihedralGroup n)
    have hσj : σ j = j' := Fin.ext (by rw [dihedralMassPerm_sr_zero_val, ite_eq_left hj_lt])
    have hσj' : σ j' = j := Fin.ext (by
      rw [dihedralMassPerm_sr_zero_val, ite_eq_left hj'_lt]
      dsimp [j']; omega)
    have hσlast : σ last = last := Fin.ext (by
      rw [dihedralMassPerm_sr_zero_val, ite_eq_right (by dsimp [last]; omega)])
    have hmj' : m' j' = c := hm_other j' hj'_ne_j hj'_ne_last
    refine invDistPowQuadForm_neg_of_two_opposite hα hθ' hj'_ne_j.symm
      (sub_ne_zero.mpr hmj.symm) ?_ ?_ ?_
    · simp [dihedralMassAction_apply, σ, hσj, hmj']
    · simp [dihedralMassAction_apply, σ, hσj', hmj']
    · intro u huj huj'
      simp only [Pi.sub_apply, dihedralMassAction_apply]
      by_cases hul : u = last
      · subst hul; simp [σ, hσlast]
      · have hσu_ne_j : σ u ≠ j := fun h ↦ huj' (σ.injective (h.trans hσj'.symm))
        have hσu_ne_last : σ u ≠ last := fun h ↦ hul (σ.injective (h.trans hσlast.symm))
        rw [hm_other (σ u) hσu_ne_j hσu_ne_last, hm_other u huj hul, sub_self]
  · push Not at hmid
    have hn_even : n = 2 * j.val + 2 := by omega
    have hj_pos : 1 ≤ j.val := by omega
    by_cases hml_eq : m' j ≠ m' last
    · let d : ℕ := j.val + 1
      refine ⟨DihedralGroup.r (d : ZMod n), ?_⟩
      let σ := dihedralMassPerm (DihedralGroup.r (d : ZMod n))
      have hσj : σ j = last := Fin.ext (by
        rw [dihedralMassPerm_r_natCast_val, Nat.mod_eq_of_lt (by dsimp [d]; omega)]
        dsimp [d, last]; omega)
      have hσlast : σ last = j := Fin.ext (by
        rw [dihedralMassPerm_r_natCast_val]
        conv_lhs => rw [show last.val + d = j.val + n by dsimp [last, d]; omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt])
      refine invDistPowQuadForm_neg_of_two_opposite hα hθ' hj_ne_last
        (sub_ne_zero.mpr hml_eq.symm) ?_ ?_ ?_
      · simp [dihedralMassAction_apply, σ, hσj]
      · simp [dihedralMassAction_apply, σ, hσlast]
      · intro u huj hul
        simp only [Pi.sub_apply, dihedralMassAction_apply]
        have hσu_ne_j : σ u ≠ j := fun h ↦ hul (σ.injective (h.trans hσlast.symm))
        have hσu_ne_last : σ u ≠ last := fun h ↦ huj (σ.injective (h.trans hσj.symm))
        rw [hm_other (σ u) hσu_ne_j hσu_ne_last, hm_other u huj hul, sub_self]
    · push Not at hml_eq
      refine ⟨DihedralGroup.r 1, ?_⟩
      let i₀ : Fin n := ⟨j.val - 1, by omega⟩
      let i₂ : Fin n := ⟨n - 2, by omega⟩
      let ι : Fin (2 * 2) → Fin n := ![i₀, j, i₂, last]
      have hι : StrictMono ι := by
        refine Fin.strictMono_iff_lt_succ.mpr fun p ↦ ?_
        fin_cases p
        · exact Fin.lt_def.mpr (by dsimp [ι, i₀]; omega)
        · exact Fin.lt_def.mpr (by dsimp [ι, i₂]; omega)
        · exact Fin.lt_def.mpr (by dsimp [ι, i₂, last]; omega)
      have hrot_i₀ : finRotate n i₀ = j :=
        Fin.ext (by rw [finRotate_val_of_lt (by dsimp [i₀]; omega)]; dsimp [i₀]; omega)
      have hrot_j : finRotate n j = ⟨j.val + 1, hj_lt⟩ := Fin.ext (finRotate_val_of_lt hj_lt)
      have hrot_i₂ : finRotate n i₂ = last :=
        Fin.ext (by rw [finRotate_val_of_lt (by dsimp [i₂]; omega)]; dsimp [i₂, last]; omega)
      have hrot_last : finRotate n last = ⟨0, by omega⟩ :=
        Fin.ext (finRotate_val_of_last (by dsimp [last]; omega))
      have hi₀_c : m' i₀ = c := hm_other i₀
        (Fin.ne_of_val_ne (by dsimp [i₀]; omega)) (Fin.ne_of_val_ne (by dsimp [i₀, last]; omega))
      have hjp1_c : m' ⟨j.val + 1, hj_lt⟩ = c := hm_other ⟨j.val + 1, hj_lt⟩
        (Fin.ne_of_val_ne (by simp)) (Fin.ne_of_val_ne (by dsimp [last]; omega))
      have hi₂_c : m' i₂ = c := hm_other i₂
        (Fin.ne_of_val_ne (by dsimp [i₂]; omega)) (Fin.ne_of_val_ne (by dsimp [i₂, last]; omega))
      have h0_c : m' ⟨0, by omega⟩ = c := hm_other ⟨0, by omega⟩
        (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by dsimp [last]; omega))
      refine invDistPowQuadForm_neg_of_alternating_support (by decide : 1 ≤ 2) hα hθ' hι
        (sub_ne_zero.mpr hmlast) (fun p ↦ ?_) (fun u hu ↦ ?_)
      · fin_cases p
        · simp [ι, dihedralMassAction_apply, hrot_i₀, hi₀_c, hml_eq]
        · simp [ι, dihedralMassAction_apply, hrot_j, hjp1_c, hml_eq]
        · simp [ι, dihedralMassAction_apply, hrot_i₂, hi₂_c]
        · simp [ι, dihedralMassAction_apply, hrot_last, h0_c]; ring
      · have hu0 : u ≠ i₀ := fun h ↦ hu ⟨0, by simp [ι, h]⟩
        have hu1 : u ≠ j := fun h ↦ hu ⟨1, by simp [ι, h]⟩
        have hu2 : u ≠ i₂ := fun h ↦ hu ⟨2, by simp [ι, h]⟩
        have hu3 : u ≠ last := fun h ↦ hu ⟨3, by simp [ι, h]⟩
        have hru_j : finRotate n u ≠ j :=
          fun h ↦ hu0 ((finRotate n).injective (h.trans hrot_i₀.symm))
        have hru_l : finRotate n u ≠ last :=
          fun h ↦ hu2 ((finRotate n).injective (h.trans hrot_i₂.symm))
        simp only [Pi.sub_apply, dihedralMassAction_apply, dihedralMassPerm_r_one]
        rw [hm_other (finRotate n u) hru_j hru_l, hm_other u hu1 hu3, sub_self]

/-- For every $\alpha > 0$, $\theta \in \mathcal{K}_0$, and mass vector $m$ equal to $c \in
\mathrm{range}\, m$ at all but two indices, there exists $g \in D_n$ with
`invDistPowQuadForm α θ (dihedralMassAction g m - m) < 0`. -/
theorem exists_dihedral_quadForm_neg_of_ncard_ne_eq_two {n : ℕ} {α : ℝ} (hα : 0 < α)
    {m θ : Fin n → ℝ} (hθ : θ ∈ angularSimplex n) {c : ℝ} (hc : c ∈ Set.range m)
    (hne : ({k : Fin n | m k ≠ c}).ncard = 2) :
    ∃ g : DihedralGroup n, invDistPowQuadForm α θ (dihedralMassAction g m - m) < 0 := by
  have hn : 3 ≤ n := three_le_of_mem_range_of_ncard_ne_eq_two hc hne
  obtain ⟨a, b, hab, hset⟩ := Set.ncard_eq_two.mp hne
  let g₀ : DihedralGroup n := DihedralGroup.r ((b.val + 1 : ℕ) : ZMod n)
  let σ₀ := dihedralMassPerm g₀
  let last : Fin n := ⟨n - 1, by omega⟩
  have hσ₀_last : σ₀ last = b := Fin.ext (by
    rw [dihedralMassPerm_r_natCast_val]
    conv_lhs => rw [show last.val + (b.val + 1) = b.val + n by dsimp [last]; omega]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt])
  let j : Fin n := σ₀.symm a
  have hj_ne_last : j ≠ last := fun h ↦ hab (by
    have h1 := congrArg σ₀ h
    dsimp only [j] at h1
    rw [σ₀.apply_symm_apply, hσ₀_last] at h1
    exact h1)
  have hj_lt : j.val + 1 < n := by
    have := Fin.val_ne_of_ne hj_ne_last
    dsimp [last] at this
    omega
  let m' := dihedralMassAction g₀ m
  let θ' := dihedralAngleAction g₀ θ
  have hθ' : θ' ∈ angularSimplex n := dihedralAngleAction_mem_angularSimplex g₀ hθ
  have hmem_ab : ∀ k : Fin n, m k ≠ c ↔ k = a ∨ k = b := fun k ↦ by
    simpa [Set.ext_iff] using congrArg (k ∈ ·) hset
  have hmj : m' j ≠ c := by
    dsimp only [m', j]
    rw [dihedralMassAction_apply, σ₀.apply_symm_apply]
    exact (hmem_ab a).mpr (Or.inl rfl)
  have hmlast : m' last ≠ c := by
    dsimp only [m']
    rw [dihedralMassAction_apply, hσ₀_last]
    exact (hmem_ab b).mpr (Or.inr rfl)
  have hm_other : ∀ u : Fin n, u ≠ j → u ≠ last → m' u = c := fun u huj hul ↦ by
    by_contra huc
    have huc' : m (σ₀ u) ≠ c := by simpa [m', σ₀, dihedralMassAction_apply] using huc
    rcases (hmem_ab (σ₀ u)).mp huc' with ha | hb
    · exact huj (σ₀.symm_apply_eq.mpr ha.symm).symm
    · exact hul (σ₀.injective (hb.trans hσ₀_last.symm))
  obtain ⟨g₁, hg₁⟩ := quadForm_neg_normalized_two_unequal hn hα hθ' hj_lt hmj hmlast hm_other
  refine ⟨g₀⁻¹ * g₁ * g₀, ?_⟩
  rwa [← invDistPowQuadForm_dihedral_conj α g₀ g₁ hθ m]

/-- For $\alpha > 0$, no centered co-circular configuration in $\mathcal{CC}_0$ exists when all
masses equal $c \in \mathrm{range}\, m$ except at two indices. -/
theorem not_mem_centeredCoCircularConfigSet_of_ncard_ne_eq_two {n : ℕ} {α : ℝ} (hα : 0 < α)
    {m θ : Fin n → ℝ} {c : ℝ} (hc : c ∈ Set.range m)
    (hne : ({k : Fin n | m k ≠ c}).ncard = 2) :
    (m, θ) ∉ centeredCoCircularConfigSet α n :=
  not_mem_centeredCoCircularConfigSet_of_forall_angularSimplex_quadForm_neg hα
    (fun _ hθ ↦ exists_dihedral_quadForm_neg_of_ncard_ne_eq_two hα hθ hc hne) θ

/-- For $n \ge 3$ and $\alpha > 0$, no centered co-circular configuration in $\mathcal{CC}_0$ exists
when $|\{k : m_k \ne c\}| = 2$. -/
theorem not_mem_centeredCoCircularConfigSet_of_three_le_of_ncard_ne_eq_two {n : ℕ} (hn : 3 ≤ n)
    {α : ℝ} (hα : 0 < α) {m θ : Fin n → ℝ} {c : ℝ}
    (hne : ({k : Fin n | m k ≠ c}).ncard = 2) :
    (m, θ) ∉ centeredCoCircularConfigSet α n :=
  not_mem_centeredCoCircularConfigSet_of_ncard_ne_eq_two hα
    (mem_range_of_three_le_of_ncard_ne_eq_two hn hne) hne

/-- For $\alpha > 0$ and positive masses equal to $c \in \mathrm{range}\, m$ at all but two indices,
no centered cospherical $\alpha$-power-law central configuration exists in $\mathbb{C}$. -/
theorem not_isCenteredCosphericalPowerLawCentralConfig_complex_of_ncard_ne_eq_two {n : ℕ}
    {α : ℝ} (hα : 0 < α) {m : Fin n → ℝ} (hm : ∀ k, 0 < m k) {c : ℝ} (hc : c ∈ Set.range m)
    (hne : ({k : Fin n | m k ≠ c}).ncard = 2) (q : Fin n → ℂ) :
    ¬ IsCenteredCosphericalPowerLawCentralConfig α m q := by
  intro hq
  have hn : 3 ≤ n := three_le_of_mem_range_of_ncard_ne_eq_two hc hne
  obtain ⟨σ, θ, hcc⟩ := exists_perm_mem_centeredCoCircularConfigSet_of_complex (by omega) hα hm hq
  obtain ⟨k₀, rfl⟩ := hc
  have hc' : m k₀ ∈ Set.range (m ∘ σ) := ⟨σ.symm k₀, by simp⟩
  have himg : σ.symm '' {k : Fin n | m k ≠ m k₀} = {k : Fin n | (m ∘ σ) k ≠ m k₀} := by
    ext u
    simp only [Set.mem_image, Set.mem_ofPred_eq, Function.comp_apply]
    exact ⟨fun ⟨v, hv, huv⟩ ↦ by subst huv; simpa using hv,
      fun hu ↦ ⟨σ u, hu, σ.symm_apply_apply u⟩⟩
  have hne' : ({k : Fin n | (m ∘ σ) k ≠ m k₀}).ncard = 2 := by
    rw [← himg, Set.ncard_image_of_injective _ σ.symm.injective, hne]
  exact not_mem_centeredCoCircularConfigSet_of_ncard_ne_eq_two hα hc' hne' hcc

/-- For $\alpha > 0$ and positive masses equal to $c \in \mathrm{range}\, m$ at all but two indices,
no planar centered cospherical $\alpha$-power-law central configuration exists in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem not_isCenteredCosphericalPowerLawCentralConfig_plane_of_ncard_ne_eq_two {n : ℕ}
    {α : ℝ} (hα : 0 < α) {m : Fin n → ℝ} (hm : ∀ k, 0 < m k) {c : ℝ} (hc : c ∈ Set.range m)
    (hne : ({k : Fin n | m k ≠ c}).ncard = 2) (q : Fin n → EuclideanSpace ℝ (Fin 2)) :
    ¬ IsCenteredCosphericalPowerLawCentralConfig α m q := fun hq ↦
  not_isCenteredCosphericalPowerLawCentralConfig_complex_of_ncard_ne_eq_two hα hm hc hne
    (euclideanPlaneToComplex ∘ q)
    ((isCenteredCosphericalPowerLawCentralConfig_comp_linearIsometry_iff
      euclideanPlaneToComplex.toLinearIsometry).mpr hq)

/-- For $n \ge 3$, $\alpha > 0$, and positive masses with $|\{k : m_k \ne c\}| = 2$, no centered
cospherical $\alpha$-power-law central configuration exists in $\mathbb{C}$. -/
theorem not_isCenteredCosphericalPowerLawCentralConfig_complex_of_three_le_ncard_eq_two
    {n : ℕ} (hn : 3 ≤ n) {α : ℝ} (hα : 0 < α) {m : Fin n → ℝ} (hm : ∀ k, 0 < m k) {c : ℝ}
    (hne : ({k : Fin n | m k ≠ c}).ncard = 2) (q : Fin n → ℂ) :
    ¬ IsCenteredCosphericalPowerLawCentralConfig α m q :=
  not_isCenteredCosphericalPowerLawCentralConfig_complex_of_ncard_ne_eq_two hα hm
    (mem_range_of_three_le_of_ncard_ne_eq_two hn hne) hne q

/-- For $n \ge 3$, $\alpha > 0$, and positive masses with $|\{k : m_k \ne c\}| = 2$, no planar
centered cospherical $\alpha$-power-law central configuration exists in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem not_isCenteredCosphericalPowerLawCentralConfig_plane_of_three_le_ncard_eq_two
    {n : ℕ} (hn : 3 ≤ n) {α : ℝ} (hα : 0 < α) {m : Fin n → ℝ} (hm : ∀ k, 0 < m k) {c : ℝ}
    (hne : ({k : Fin n | m k ≠ c}).ncard = 2) (q : Fin n → EuclideanSpace ℝ (Fin 2)) :
    ¬ IsCenteredCosphericalPowerLawCentralConfig α m q :=
  not_isCenteredCosphericalPowerLawCentralConfig_plane_of_ncard_ne_eq_two hα hm
    (mem_range_of_three_le_of_ncard_ne_eq_two hn hne) hne q

/-! ### Subsections 3.2 & 3.3: Two groups of equal masses -/

private lemma sum_neg_one_pow_range_eq_zero_iff (M : ℕ) :
    (∑ i ∈ Finset.range M, (-1 : ℝ) ^ i) = 0 ↔ M % 2 = 0 := by
  suffices h : (∑ i ∈ Finset.range M, (-1 : ℝ) ^ i) = if M % 2 = 0 then 0 else 1 by
    rw [h]; split_ifs with h0 <;> simp [h0]
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.mod_two_eq_zero_or_one M with h0 | h1
    · have hpow : (-1 : ℝ) ^ M = 1 := by
        rw [← Nat.div_add_mod M 2, h0, add_zero, pow_mul]; norm_num
      rw [ite_eq_left h0, ite_eq_right (by omega), hpow]; norm_num
    · have hpow : (-1 : ℝ) ^ M = -1 := by
        rw [← Nat.div_add_mod M 2, h1, pow_add, pow_mul]; norm_num
      rw [ite_eq_right (by omega), ite_eq_left (by omega), hpow]; norm_num

/-- Cyclic-shift quadratic-form negativity for any non-constant two-valued mass vector on
`angularSimplex n`: for $\alpha > 0$, $\theta \in \mathcal{K}_0$, $m_k \in \{m_1, m_2\}$, and
$\exists i, j,\, m_i \ne m_j$, the unit shift $P = \mathrm{r}(1) \in D_n$ satisfies
`invDistPowQuadForm α θ (dihedralMassAction (DihedralGroup.r 1) m - m) < 0`. -/
theorem shift_quadForm_neg_of_two_values {n : ℕ} {α : ℝ} (hα : 0 < α)
    {m θ : Fin n → ℝ} (hθ : θ ∈ angularSimplex n) {m₁ m₂ : ℝ}
    (hm_val : ∀ k, m k = m₁ ∨ m k = m₂) (hne : ∃ i j : Fin n, m i ≠ m j) :
    invDistPowQuadForm α θ (dihedralMassAction (DihedralGroup.r 1) m - m) < 0 := by
  obtain ⟨i₀, j₀, hij₀⟩ := hne
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero (fun h ↦ by subst h; exact i₀.elim0)
  let x : Fin n → ℝ := dihedralMassAction (DihedralGroup.r 1) m - m
  have hx_eq : ∀ u : Fin n, x u = m (finRotate n u) - m u := fun u ↦ by
    simp [x, dihedralMassAction_apply]
  let S : Finset (Fin n) := Finset.univ.filter (fun u : Fin n ↦ x u ≠ 0)
  have hS_ne : S.Nonempty := by
    by_contra hEmpty
    rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
    have hx0 : ∀ u : Fin n, m (finRotate n u) = m u := fun u ↦ by
      have hu : u ∉ S := by rw [hEmpty]; simp
      have h0 : ¬ x u ≠ 0 := fun h ↦ hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩)
      push Not at h0
      linarith [hx_eq u]
    have hconst : ∀ (t : ℕ) (ht : t < n), m ⟨t, ht⟩ = m ⟨0, hn1⟩ := by
      intro t
      induction t with
      | zero => intro _; rfl
      | succ t ih =>
        intro ht
        have hrot : finRotate n ⟨t, by omega⟩ = ⟨t + 1, ht⟩ :=
          Fin.ext (finRotate_val_of_lt ht)
        rw [← hrot, hx0, ih (by omega)]
    exact hij₀ ((hconst i₀.val i₀.isLt).trans (hconst j₀.val j₀.isLt).symm)
  let M : ℕ := S.card
  have hM_pos : 0 < M := Finset.card_pos.mpr hS_ne
  let e : Fin M ↪o Fin n := S.orderEmbOfFin rfl
  have he_mem : ∀ p : Fin M, x (e p) ≠ 0 := fun p ↦
    (Finset.mem_filter.mp (S.orderEmbOfFin_mem rfl p)).2
  have hstep : ∀ (p : Fin M) (hp : p.val + 1 < M), x (e ⟨p.val + 1, hp⟩) = -x (e p) := by
    intro p hp
    let a := e p
    let b := e ⟨p.val + 1, hp⟩
    have hab : a < b := e.strictMono (Fin.mk_lt_mk.mpr (by omega))
    have hab_val : a.val < b.val := Fin.lt_def.mp hab
    have hb_lt : b.val < n := b.isLt
    have hbetween : ∀ (t : ℕ) (ht : t < n) (_ : a.val < t) (htb : t < b.val),
        m ⟨t + 1, by omega⟩ = m ⟨t, ht⟩ := by
      intro t ht hat htb
      have hnotS : (⟨t, ht⟩ : Fin n) ∉ S := by
        intro hmem
        have hr : (⟨t, ht⟩ : Fin n) ∈ Set.range e := by
          rw [Finset.range_orderEmbOfFin]; exact hmem
        obtain ⟨q, hq⟩ := hr
        have hlt1 : p < q := e.strictMono.lt_iff_lt.mp (by rw [hq]; exact Fin.lt_def.mpr hat)
        have hlt2 : q < ⟨p.val + 1, hp⟩ :=
          e.strictMono.lt_iff_lt.mp (by rw [hq]; exact Fin.lt_def.mpr htb)
        have h1 := Fin.lt_def.mp hlt1; have h2 := Fin.lt_def.mp hlt2
        dsimp at h1 h2; omega
      have hx_t : ¬ x ⟨t, ht⟩ ≠ 0 := fun h ↦ hnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      push Not at hx_t
      have hrot : finRotate n ⟨t, ht⟩ = ⟨t + 1, by omega⟩ :=
        Fin.ext (finRotate_val_of_lt (by simp; omega))
      rw [hx_eq, hrot] at hx_t
      linarith
    have hchain : ∀ (d : ℕ) (hd : a.val + 1 + d ≤ b.val),
        m ⟨a.val + 1 + d, by omega⟩ = m ⟨a.val + 1, by omega⟩ := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        have hprev := hbetween (a.val + 1 + d) (by omega) (by omega) (by omega)
        have heq_idx : (⟨a.val + 1 + (d + 1), by omega⟩ : Fin n) =
            ⟨a.val + 1 + d + 1, by omega⟩ := Fin.ext (by simp; omega)
        rw [heq_idx, hprev, ih (by omega)]
    have hmb : m b = m (finRotate n a) := by
      have hb_eq : b = ⟨a.val + 1 + (b.val - (a.val + 1)), by omega⟩ :=
        Fin.ext (by simp; omega)
      have hrot_a : finRotate n a = ⟨a.val + 1, by omega⟩ :=
        Fin.ext (finRotate_val_of_lt (by omega))
      rw [hb_eq, hchain _ (by omega), hrot_a]
    have hxa : x a = m b - m a := by rw [hx_eq, ← hmb]
    have hxb : x b = m (finRotate n b) - m b := hx_eq b
    have hxa_ne : m b ≠ m a := sub_ne_zero.mp (hxa ▸ he_mem p)
    have hxb_ne : m (finRotate n b) ≠ m b := sub_ne_zero.mp (hxb ▸ he_mem ⟨p.val + 1, hp⟩)
    have hrot_eq_ma : m (finRotate n b) = m a := by
      rcases hm_val a with ha1 | ha2 <;> rcases hm_val b with hb1 | hb2 <;>
        rcases hm_val (finRotate n b) with hr1 | hr2 <;> grind
    rw [hxb, hrot_eq_ma, hxa]; ring
  let c₀ : ℝ := x (e ⟨0, hM_pos⟩)
  have hc₀ : c₀ ≠ 0 := he_mem ⟨0, hM_pos⟩
  have halt_M : ∀ (t : ℕ) (ht : t < M), x (e ⟨t, ht⟩) = (-1 : ℝ) ^ t * c₀ := by
    intro t
    induction t with
    | zero => intro _; simp [c₀]
    | succ t ih =>
      intro ht
      have hs := hstep ⟨t, by omega⟩ ht
      dsimp at hs
      rw [hs, ih (by omega), pow_succ]; ring
  have hsum_zero : (∑ p : Fin M, (-1 : ℝ) ^ p.val) * c₀ = 0 := by
    have htot : ∑ u : Fin n, x u = 0 := sum_dihedralMassAction_sub_eq_zero (DihedralGroup.r 1) m
    have hsub_S : ∑ u ∈ S, x u = ∑ u : Fin n, x u := by
      refine Finset.sum_subset (Finset.subset_univ S) fun u _ hu ↦ ?_
      have h0 : ¬ x u ≠ 0 := fun h ↦ hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩)
      push Not at h0; exact h0
    have hmap : ∑ u ∈ S, x u = ∑ p : Fin M, x (e p) := by
      conv_lhs => rw [← S.map_orderEmbOfFin_univ (rfl : S.card = M)]
      rw [Finset.sum_map]; rfl
    rw [Finset.sum_mul]
    have hcongr : (∑ p : Fin M, (-1 : ℝ) ^ p.val * c₀) = ∑ p : Fin M, x (e p) :=
      Finset.sum_congr rfl fun p _ ↦ (halt_M p.val p.isLt).symm
    rw [hcongr, ← hmap, hsub_S, htot]
  have hsum_pow : (∑ i ∈ Finset.range M, (-1 : ℝ) ^ i) = 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact (mul_eq_zero.mp hsum_zero).resolve_right hc₀
  have hM_even : M % 2 = 0 := (sum_neg_one_pow_range_eq_zero_iff M).mp hsum_pow
  let k : ℕ := M / 2
  have hcard : S.card = 2 * k := by dsimp [k, M]; omega
  have hk : 1 ≤ k := by dsimp [k]; omega
  let ι : Fin (2 * k) ↪o Fin n := S.orderEmbOfFin hcard
  have hι_eq : ∀ (p : Fin (2 * k)) (hpM : p.val < M), ι p = e ⟨p.val, hpM⟩ := fun p _ ↦ by
    rw [Finset.orderEmbOfFin_apply, Finset.orderEmbOfFin_apply]
    simp only [Fin.getElem_fin]
  have hx_on : ∀ p : Fin (2 * k), x (ι p) = (-1 : ℝ) ^ p.val * c₀ := fun p ↦ by
    have hpM : p.val < M := by dsimp [M]; omega
    rw [hι_eq p hpM, halt_M p.val hpM]
  have hx_off : ∀ u : Fin n, u ∉ Set.range ι → x u = 0 := fun u hu ↦ by
    rw [Finset.range_orderEmbOfFin] at hu
    have h0 : ¬ x u ≠ 0 := fun h ↦ hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩)
    push Not at h0; exact h0
  exact invDistPowQuadForm_neg_of_alternating_support hk hα hθ ι.strictMono hc₀ hx_on hx_off

private lemma eq_of_mem_centeredCoCircularConfigSet_of_two_values {n : ℕ} {α : ℝ} (hα : 0 < α)
    {m θ : Fin n → ℝ} {m₁ m₂ : ℝ} (hm_val : ∀ k, m k = m₁ ∨ m k = m₂)
    (hcc : (m, θ) ∈ centeredCoCircularConfigSet α n) (i j : Fin n) : m i = m j := by
  by_contra hne
  have hθ := (mem_centeredCoCircularConfigSet_iff.mp hcc).2.1
  have hneg := shift_quadForm_neg_of_two_values hα hθ hm_val ⟨i, j, hne⟩
  exact not_mem_centeredCoCircularConfigSet_of_exists_dihedral_quadForm_neg hα
    ⟨DihedralGroup.r 1, hneg⟩ hcc

/-- If $\alpha > 0$, $(m, \theta) \in \mathcal{CC}_0$, and `Fin n` is partitioned into two disjoint
groups $A, B$ of equal masses with $|B| = 3$, then all masses are equal. -/
theorem eq_of_mem_centeredCoCircularConfigSet_of_card_eq_three {n : ℕ} {α : ℝ} (hα : 0 < α)
    {m θ : Fin n → ℝ} {A B : Finset (Fin n)} (hdisj : Disjoint A B)
    (hcov : A ∪ B = Finset.univ) (hB : B.card = 3) {m₁ m₂ : ℝ}
    (hA_eq : ∀ k ∈ A, m k = m₁) (hB_eq : ∀ k ∈ B, m k = m₂)
    (hcc : (m, θ) ∈ centeredCoCircularConfigSet α n) (i j : Fin n) : m i = m j := by
  have hB_compl : B = Aᶜ := by
    ext k; simp only [Finset.mem_compl]
    exact ⟨fun hkB hkA ↦ Finset.disjoint_left.mp hdisj hkA hkB,
      fun hkA ↦ (Finset.mem_union.mp (hcov ▸ Finset.mem_univ k)).resolve_left hkA⟩
  have hB_pos : 0 < B.card := by omega
  obtain ⟨b, hb⟩ := Finset.card_pos.mp hB_pos
  have hm_val : ∀ k, m k = m₁ ∨ m k = m₂ := fun k ↦ by
    by_cases hkA : k ∈ A
    · exact Or.inl (hA_eq k hkA)
    · exact Or.inr (hB_eq k (hB_compl ▸ Finset.mem_compl.mpr hkA))
  rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · rw [hB_eq i (hB_compl ▸ by simp), hB_eq j (hB_compl ▸ by simp)]
  · by_cases hm12 : m₁ = m₂
    · subst hm12
      have hconst : ∀ k, m k = m₁ := fun k ↦ (hm_val k).elim id id
      rw [hconst i, hconst j]
    · have hma_ne_mb : m a ≠ m b := by rw [hA_eq a ha, hB_eq b hb]; exact hm12
      exfalso
      have hθ := (mem_centeredCoCircularConfigSet_iff.mp hcc).2.1
      exact not_mem_centeredCoCircularConfigSet_of_exists_dihedral_quadForm_neg hα
        ⟨DihedralGroup.r 1, shift_quadForm_neg_of_two_values hα hθ hm_val ⟨a, b, hma_ne_mb⟩⟩ hcc

private lemma perm_partition_spec {n : ℕ} (σ : Equiv.Perm (Fin n)) {A B : Finset (Fin n)}
    (hdisj : Disjoint A B) (hcov : A ∪ B = Finset.univ) {m : Fin n → ℝ} {m₁ m₂ : ℝ}
    (hA_eq : ∀ k ∈ A, m k = m₁) (hB_eq : ∀ k ∈ B, m k = m₂) :
    let A' := A.map σ.symm.toEmbedding
    let B' := B.map σ.symm.toEmbedding
    Disjoint A' B' ∧ A' ∪ B' = Finset.univ ∧
      (∀ u ∈ A', (m ∘ σ) u = m₁) ∧ (∀ u ∈ B', (m ∘ σ) u = m₂) := by
  refine ⟨Finset.disjoint_left.mpr fun u huA huB ↦ ?_, ?_, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · obtain ⟨v₁, hv₁, hv₁_eq⟩ := Finset.mem_map.mp huA
    obtain ⟨v₂, hv₂, hv₂_eq⟩ := Finset.mem_map.mp huB
    have hv : v₁ = v₂ := σ.symm.injective (hv₁_eq.trans hv₂_eq.symm)
    subst hv
    exact Finset.disjoint_left.mp hdisj hv₁ hv₂
  · ext u
    simp only [Finset.mem_union, Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_univ, iff_true]
    rcases Finset.mem_union.mp (hcov ▸ Finset.mem_univ (σ u)) with hA | hB
    · exact Or.inl ⟨σ u, hA, σ.symm_apply_apply u⟩
    · exact Or.inr ⟨σ u, hB, σ.symm_apply_apply u⟩
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hu
    simpa using hA_eq v hv
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hu
    simpa using hB_eq v hv

/-- If $\alpha > 0$, positive masses $m$ are partitioned into disjoint groups $A, B$ of equal
masses with $|B| = 3$, and $q$ is a centered cospherical $\alpha$-power-law central configuration in
$\mathbb{C}$, then all masses are equal. -/
theorem eq_of_isCenteredCosphericalPowerLawCentralConfig_complex_of_card_eq_three {n : ℕ}
    {α : ℝ} (hα : 0 < α) {m : Fin n → ℝ} (hm : ∀ k, 0 < m k) {A B : Finset (Fin n)}
    (hdisj : Disjoint A B) (hcov : A ∪ B = Finset.univ) (hB : B.card = 3) {m₁ m₂ : ℝ}
    (hA_eq : ∀ k ∈ A, m k = m₁) (hB_eq : ∀ k ∈ B, m k = m₂) {q : Fin n → ℂ}
    (hq : IsCenteredCosphericalPowerLawCentralConfig α m q) (i j : Fin n) : m i = m j := by
  have hn : 3 ≤ n := by
    have := Finset.card_le_univ B
    rw [hB, Fintype.card_fin] at this
    exact this
  obtain ⟨σ, θ, hcc⟩ := exists_perm_mem_centeredCoCircularConfigSet_of_complex (by omega) hα hm hq
  obtain ⟨hdisj', hcov', hA_eq', hB_eq'⟩ := perm_partition_spec σ hdisj hcov hA_eq hB_eq
  have hB' : (B.map σ.symm.toEmbedding).card = 3 := by simp [hB]
  have heq := eq_of_mem_centeredCoCircularConfigSet_of_card_eq_three hα hdisj' hcov' hB'
    hA_eq' hB_eq' hcc (σ.symm i) (σ.symm j)
  simpa using heq

/-- If $\alpha > 0$, positive masses $m$ are partitioned into disjoint groups $A, B$ of equal
masses with $|B| = 3$, and $q$ is a planar centered cospherical $\alpha$-power-law central
configuration in `EuclideanSpace ℝ (Fin 2)`, then all masses are equal. -/
theorem eq_of_isCenteredCosphericalPowerLawCentralConfig_plane_of_card_eq_three {n : ℕ}
    {α : ℝ} (hα : 0 < α) {m : Fin n → ℝ} (hm : ∀ k, 0 < m k) {A B : Finset (Fin n)}
    (hdisj : Disjoint A B) (hcov : A ∪ B = Finset.univ) (hB : B.card = 3) {m₁ m₂ : ℝ}
    (hA_eq : ∀ k ∈ A, m k = m₁) (hB_eq : ∀ k ∈ B, m k = m₂)
    {q : Fin n → EuclideanSpace ℝ (Fin 2)}
    (hq : IsCenteredCosphericalPowerLawCentralConfig α m q) (i j : Fin n) : m i = m j :=
  eq_of_isCenteredCosphericalPowerLawCentralConfig_complex_of_card_eq_three hα hm hdisj hcov hB
    hA_eq hB_eq
    ((isCenteredCosphericalPowerLawCentralConfig_comp_linearIsometry_iff
      euclideanPlaneToComplex.toLinearIsometry).mpr hq) i j

/-- If positive masses are partitioned into disjoint groups $A, B$ of equal masses with $|B| = 3$
and not all masses are equal, no planar centered cospherical $\alpha$-power-law central
configuration exists in `EuclideanSpace ℝ (Fin 2)` for $\alpha > 0$. -/
theorem not_isCenteredCosphericalPowerLawCentralConfig_plane_of_card_eq_three {n : ℕ}
    {α : ℝ} (hα : 0 < α) {m : Fin n → ℝ} (hm : ∀ k, 0 < m k) {A B : Finset (Fin n)}
    (hdisj : Disjoint A B) (hcov : A ∪ B = Finset.univ) (hB : B.card = 3) {m₁ m₂ : ℝ}
    (hA_eq : ∀ k ∈ A, m k = m₁) (hB_eq : ∀ k ∈ B, m k = m₂)
    (hne : ∃ i j : Fin n, m i ≠ m j) (q : Fin n → EuclideanSpace ℝ (Fin 2)) :
    ¬ IsCenteredCosphericalPowerLawCentralConfig α m q := fun hq ↦ by
  obtain ⟨i, j, hij⟩ := hne
  exact hij (eq_of_isCenteredCosphericalPowerLawCentralConfig_plane_of_card_eq_three hα hm hdisj
    hcov hB hA_eq hB_eq hq i j)

/-- If $\alpha > 0$, $(m, \theta) \in \mathcal{CC}_0$, and `Fin n` is partitioned into two disjoint
groups $A, B$ of equal masses, then all masses are equal. -/
theorem eq_of_mem_centeredCoCircularConfigSet_of_two_groups {n : ℕ} {α : ℝ} (hα : 0 < α)
    {m θ : Fin n → ℝ} {A B : Finset (Fin n)} (hdisj : Disjoint A B)
    (hcov : A ∪ B = Finset.univ) {m₁ m₂ : ℝ} (hA_eq : ∀ k ∈ A, m k = m₁)
    (hB_eq : ∀ k ∈ B, m k = m₂) (hcc : (m, θ) ∈ centeredCoCircularConfigSet α n)
    (i j : Fin n) : m i = m j := by
  have hB_compl : B = Aᶜ := by
    ext k
    simp only [Finset.mem_compl]
    exact ⟨fun hkB hkA ↦ Finset.disjoint_left.mp hdisj hkA hkB,
      fun hkA ↦ (Finset.mem_union.mp (hcov ▸ Finset.mem_univ k)).resolve_left hkA⟩
  have hm_val : ∀ k, m k = m₁ ∨ m k = m₂ := fun k ↦ by
    by_cases hk : k ∈ A
    · exact Or.inl (hA_eq k hk)
    · exact Or.inr (hB_eq k (hB_compl ▸ Finset.mem_compl.mpr hk))
  exact eq_of_mem_centeredCoCircularConfigSet_of_two_values hα hm_val hcc i j

/-- If $\alpha > 0$, $(m, \theta) \in \mathcal{CC}_0$, and `m` takes at most two distinct values,
then all masses are equal. -/
theorem eq_of_mem_centeredCoCircularConfigSet_of_ncard_range_le_two {n : ℕ} {α : ℝ} (hα : 0 < α)
    {m θ : Fin n → ℝ} (hrange : (Set.range m).ncard ≤ 2)
    (hcc : (m, θ) ∈ centeredCoCircularConfigSet α n) (i j : Fin n) : m i = m j := by
  by_contra hne
  have hm_val : ∀ k, m k = m i ∨ m k = m j := fun k ↦ by
    by_contra hk
    push Not at hk
    let T : Set ℝ := {m k, m i, m j}
    have hT_sub : T ⊆ Set.range m := by
      rintro x (rfl | rfl | rfl) <;> exact ⟨_, rfl⟩
    have hT_card : T.ncard = 3 := by
      have hnot : m k ∉ ({m i, m j} : Set ℝ) := by simp [hk.1, hk.2]
      rw [Set.ncard_insert_of_notMem hnot, Set.ncard_pair hne]
    have hle : T.ncard ≤ (Set.range m).ncard := Set.ncard_le_ncard hT_sub (Set.toFinite _)
    omega
  exact hne (eq_of_mem_centeredCoCircularConfigSet_of_two_values hα hm_val hcc i j)

/-- If $\alpha > 0$, positive masses $m$ are partitioned into disjoint groups $A, B$ of equal
masses, and $q$ is a centered cospherical $\alpha$-power-law central configuration in $\mathbb{C}$,
then all masses are equal. -/
theorem eq_of_isCenteredCosphericalPowerLawCentralConfig_complex_of_two_groups {n : ℕ} {α : ℝ}
    (hα : 0 < α) {m : Fin n → ℝ} (hm : ∀ k, 0 < m k) {A B : Finset (Fin n)}
    (hdisj : Disjoint A B) (hcov : A ∪ B = Finset.univ) {m₁ m₂ : ℝ}
    (hA_eq : ∀ k ∈ A, m k = m₁) (hB_eq : ∀ k ∈ B, m k = m₂) {q : Fin n → ℂ}
    (hq : IsCenteredCosphericalPowerLawCentralConfig α m q) (i j : Fin n) : m i = m j := by
  by_cases hn2 : 2 ≤ n
  · obtain ⟨σ, θ, hcc⟩ := exists_perm_mem_centeredCoCircularConfigSet_of_complex hn2 hα hm hq
    obtain ⟨hdisj', hcov', hA_eq', hB_eq'⟩ := perm_partition_spec σ hdisj hcov hA_eq hB_eq
    have heq := eq_of_mem_centeredCoCircularConfigSet_of_two_groups hα hdisj' hcov' hA_eq' hB_eq'
      hcc (σ.symm i) (σ.symm j)
    simpa using heq
  · have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.mpr (by omega)
    exact congrArg m (Subsingleton.elim i j)

/-- If $\alpha > 0$, positive masses $m$ are partitioned into disjoint groups $A, B$ of equal
masses, and $q$ is a planar centered cospherical $\alpha$-power-law central configuration in
`EuclideanSpace ℝ (Fin 2)`, then all masses are equal. -/
theorem eq_of_isCenteredCosphericalPowerLawCentralConfig_plane_of_two_groups {n : ℕ} {α : ℝ}
    (hα : 0 < α) {m : Fin n → ℝ} (hm : ∀ k, 0 < m k) {A B : Finset (Fin n)}
    (hdisj : Disjoint A B) (hcov : A ∪ B = Finset.univ) {m₁ m₂ : ℝ}
    (hA_eq : ∀ k ∈ A, m k = m₁) (hB_eq : ∀ k ∈ B, m k = m₂)
    {q : Fin n → EuclideanSpace ℝ (Fin 2)}
    (hq : IsCenteredCosphericalPowerLawCentralConfig α m q) (i j : Fin n) : m i = m j :=
  eq_of_isCenteredCosphericalPowerLawCentralConfig_complex_of_two_groups hα hm hdisj hcov hA_eq
    hB_eq ((isCenteredCosphericalPowerLawCentralConfig_comp_linearIsometry_iff
      euclideanPlaneToComplex.toLinearIsometry).mpr hq) i j

/-- If $\alpha > 0$, positive masses $m$ take at most two distinct values, and $q$ is a centered
cospherical $\alpha$-power-law central configuration in $\mathbb{C}$, then all masses are equal. -/
theorem eq_of_isCenteredCosphericalPowerLawCentralConfig_complex_of_ncard_range_le_two {n : ℕ}
    {α : ℝ} (hα : 0 < α) {m : Fin n → ℝ} (hm : ∀ k, 0 < m k)
    (hrange : (Set.range m).ncard ≤ 2) {q : Fin n → ℂ}
    (hq : IsCenteredCosphericalPowerLawCentralConfig α m q) (i j : Fin n) : m i = m j := by
  by_cases hn2 : 2 ≤ n
  · obtain ⟨σ, θ, hcc⟩ := exists_perm_mem_centeredCoCircularConfigSet_of_complex hn2 hα hm hq
    have hrange' : (Set.range (m ∘ σ)).ncard ≤ 2 := by
      rwa [Set.range_comp, Equiv.range_eq_univ, Set.image_univ]
    have heq := eq_of_mem_centeredCoCircularConfigSet_of_ncard_range_le_two hα hrange' hcc
      (σ.symm i) (σ.symm j)
    simpa using heq
  · have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.mpr (by omega)
    exact congrArg m (Subsingleton.elim i j)

/-- If $\alpha > 0$, positive masses $m$ take at most two distinct values, and $q$ is a planar
centered cospherical $\alpha$-power-law central configuration in `EuclideanSpace ℝ (Fin 2)`, then
all masses are equal. -/
theorem eq_of_isCenteredCosphericalPowerLawCentralConfig_plane_of_ncard_range_le_two {n : ℕ}
    {α : ℝ} (hα : 0 < α) {m : Fin n → ℝ} (hm : ∀ k, 0 < m k)
    (hrange : (Set.range m).ncard ≤ 2) {q : Fin n → EuclideanSpace ℝ (Fin 2)}
    (hq : IsCenteredCosphericalPowerLawCentralConfig α m q) (i j : Fin n) : m i = m j :=
  eq_of_isCenteredCosphericalPowerLawCentralConfig_complex_of_ncard_range_le_two hα hm hrange
    ((isCenteredCosphericalPowerLawCentralConfig_comp_linearIsometry_iff
      euclideanPlaneToComplex.toLinearIsometry).mpr hq) i j

/-- If positive masses are partitioned into two nonempty disjoint groups $A, B$ with distinct values
$m_1 \ne m_2$, no planar centered cospherical $\alpha$-power-law central configuration exists in
`EuclideanSpace ℝ (Fin 2)` for $\alpha > 0$. -/
theorem not_isCenteredCosphericalPowerLawCentralConfig_plane_of_two_groups {n : ℕ} {α : ℝ}
    (hα : 0 < α) {m : Fin n → ℝ} (hm : ∀ k, 0 < m k) {A B : Finset (Fin n)}
    (hdisj : Disjoint A B) (hcov : A ∪ B = Finset.univ) (hA : A.Nonempty) (hB : B.Nonempty)
    {m₁ m₂ : ℝ} (hA_eq : ∀ k ∈ A, m k = m₁) (hB_eq : ∀ k ∈ B, m k = m₂) (hm_ne : m₁ ≠ m₂)
    (q : Fin n → EuclideanSpace ℝ (Fin 2)) :
    ¬ IsCenteredCosphericalPowerLawCentralConfig α m q := fun hq ↦ by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  have hab := eq_of_isCenteredCosphericalPowerLawCentralConfig_plane_of_two_groups hα hm hdisj hcov
    hA_eq hB_eq hq a b
  rw [hA_eq a ha, hB_eq b hb] at hab
  exact hm_ne hab

/-- If positive masses take at most two distinct values and are not all equal, no planar centered
cospherical $\alpha$-power-law central configuration exists in `EuclideanSpace ℝ (Fin 2)` for
$\alpha > 0$. -/
theorem not_isCenteredCosphericalPowerLawCentralConfig_plane_of_ncard_range_le_two {n : ℕ}
    {α : ℝ} (hα : 0 < α) {m : Fin n → ℝ} (hm : ∀ k, 0 < m k)
    (hrange : (Set.range m).ncard ≤ 2) (hne : ∃ i j : Fin n, m i ≠ m j)
    (q : Fin n → EuclideanSpace ℝ (Fin 2)) :
    ¬ IsCenteredCosphericalPowerLawCentralConfig α m q := fun hq ↦ by
  obtain ⟨i, j, hij⟩ := hne
  exact hij (eq_of_isCenteredCosphericalPowerLawCentralConfig_plane_of_ncard_range_le_two hα hm
    hrange hq i j)

/-- **Sharp bidirectional characterization for two-valued masses ($n \ge 2$, $\alpha > 0$)**: for
any positive mass vector $m : \mathrm{Fin}\, n \to \mathbb{R}$ taking at most two distinct values, a
planar centered cospherical $\alpha$-power-law central configuration exists if and only if all
masses are equal. -/
theorem exists_isCenteredCosphericalPowerLawCentralConfig_plane_iff_forall_eq {n : ℕ}
    (hn : 2 ≤ n) {α : ℝ} (hα : 0 < α) {m : Fin n → ℝ} (hm : ∀ k, 0 < m k)
    (hrange : (Set.range m).ncard ≤ 2) :
    (∃ q : Fin n → EuclideanSpace ℝ (Fin 2),
      IsCenteredCosphericalPowerLawCentralConfig α m q) ↔ ∀ i j : Fin n, m i = m j := by
  refine ⟨fun ⟨q, hq⟩ i j ↦
    eq_of_isCenteredCosphericalPowerLawCentralConfig_plane_of_ncard_range_le_two hα hm hrange hq
      i j, fun hall ↦ ?_⟩
  let k₀ : Fin n := ⟨0, by omega⟩
  have hm_const : m = fun _ ↦ m k₀ := funext fun k ↦ hall k k₀
  rw [hm_const]
  exact ⟨euclideanPlaneToComplex.symm ∘ unitCirclePoint ∘ regularSimplexAngles n,
    isCenteredCosphericalPowerLawCentralConfig_regularPolygon_plane hn hα (hm k₀)⟩

/-! ### Concrete intended-domain multi-body witnesses -/

/-- Five-body witness $m = (1, 2, 1, 1, 3)$ with three equal masses and two distinct unequal masses
admitting no planar centered cospherical $\alpha$-power-law central configuration for
$\alpha > 0$. -/
theorem fiveBody_twoUnequal_no_coCircular :
    let m : Fin 5 → ℝ := ![1, 2, 1, 1, 3]
    (∀ k, 0 < m k) ∧ (1 : ℝ) ∈ Set.range m ∧ ({k : Fin 5 | m k ≠ 1}).ncard = 2 ∧
      ∀ {α : ℝ}, 0 < α → ∀ q : Fin 5 → EuclideanSpace ℝ (Fin 2),
        ¬ IsCenteredCosphericalPowerLawCentralConfig α m q := by
  dsimp only
  let m : Fin 5 → ℝ := ![1, 2, 1, 1, 3]
  have hm : ∀ k, 0 < m k := fun k ↦ by fin_cases k <;> norm_num [m]
  have hc : (1 : ℝ) ∈ Set.range m := ⟨0, by norm_num [m]⟩
  have hset : {k : Fin 5 | m k ≠ 1} = ({1, 4} : Set (Fin 5)) := by
    ext k; fin_cases k <;> simp [m]
  have hne : ({k : Fin 5 | m k ≠ 1}).ncard = 2 := by
    rw [hset]; exact Set.ncard_pair (by decide)
  exact ⟨hm, hc, hne, fun hα q ↦
    not_isCenteredCosphericalPowerLawCentralConfig_plane_of_ncard_ne_eq_two hα hm hc hne q⟩

/-- Six-body antipodal witness $m = (1, 1, 2, 1, 1, 2)$ simultaneously inhabiting both the even-$n$
antipodal equal-pair two-perturbation regime and the $4 + 2$ two-group regime, admitting no planar
centered cospherical $\alpha$-power-law central configuration for $\alpha > 0$. -/
theorem sixBody_antipodalPair_no_coCircular :
    let m : Fin 6 → ℝ := ![1, 1, 2, 1, 1, 2]
    (∀ k, 0 < m k) ∧ (1 : ℝ) ∈ Set.range m ∧ ({k : Fin 6 | m k ≠ 1}).ncard = 2 ∧
      (Set.range m).ncard ≤ 2 ∧ (∃ i j, m i ≠ m j) ∧
      ∀ {α : ℝ}, 0 < α → ∀ q : Fin 6 → EuclideanSpace ℝ (Fin 2),
        ¬ IsCenteredCosphericalPowerLawCentralConfig α m q := by
  dsimp only
  let m : Fin 6 → ℝ := ![1, 1, 2, 1, 1, 2]
  have hm : ∀ k, 0 < m k := fun k ↦ by fin_cases k <;> norm_num [m]
  have hc : (1 : ℝ) ∈ Set.range m := ⟨0, by norm_num [m]⟩
  have hset : {k : Fin 6 | m k ≠ 1} = ({2, 5} : Set (Fin 6)) := by
    ext k; fin_cases k <;> simp [m]
  have hne2 : ({k : Fin 6 | m k ≠ 1}).ncard = 2 := by
    rw [hset]; exact Set.ncard_pair (by decide)
  have hrange : (Set.range m).ncard ≤ 2 := by
    have hsub : Set.range m ⊆ ({1, 2} : Set ℝ) := by
      rintro _ ⟨k, rfl⟩; fin_cases k <;> simp [m]
    exact (Set.ncard_le_ncard hsub (by simp)).trans (by rw [Set.ncard_pair (by norm_num)])
  have hdiff : ∃ i j : Fin 6, m i ≠ m j := ⟨0, 2, by norm_num [m]⟩
  exact ⟨hm, hc, hne2, hrange, hdiff, fun hα q ↦
    not_isCenteredCosphericalPowerLawCentralConfig_plane_of_ncard_ne_eq_two hα hm hc hne2 q⟩

/-- Seven-body nonadjacent $4 + 3$ two-group witness $m = (1, 2, 1, 2, 1, 1, 2)$ with
$A = \{0, 2, 4, 5\}$ and $B = \{1, 3, 6\}$ ($|B| = 3$) admitting no planar centered cospherical
$\alpha$-power-law central configuration for $\alpha > 0$. -/
theorem sevenBody_groupThree_no_coCircular :
    let m : Fin 7 → ℝ := ![1, 2, 1, 2, 1, 1, 2]
    let A : Finset (Fin 7) := {0, 2, 4, 5}
    let B : Finset (Fin 7) := {1, 3, 6}
    (∀ k, 0 < m k) ∧ Disjoint A B ∧ A ∪ B = Finset.univ ∧ B.card = 3 ∧
      (∀ k ∈ A, m k = 1) ∧ (∀ k ∈ B, m k = 2) ∧ (∃ i j, m i ≠ m j) ∧
      ∀ {α : ℝ}, 0 < α → ∀ q : Fin 7 → EuclideanSpace ℝ (Fin 2),
        ¬ IsCenteredCosphericalPowerLawCentralConfig α m q := by
  dsimp only
  let m : Fin 7 → ℝ := ![1, 2, 1, 2, 1, 1, 2]
  let A : Finset (Fin 7) := {0, 2, 4, 5}
  let B : Finset (Fin 7) := {1, 3, 6}
  have hm : ∀ k, 0 < m k := fun k ↦ by fin_cases k <;> norm_num [m]
  have hdisj : Disjoint A B := by decide
  have hcov : A ∪ B = Finset.univ := by decide
  have hB : B.card = 3 := by decide
  have hA_eq : ∀ k ∈ A, m k = 1 := fun k hk ↦ by fin_cases k <;> simp [A, m] at hk ⊢
  have hB_eq : ∀ k ∈ B, m k = 2 := fun k hk ↦ by fin_cases k <;> simp [B, m] at hk ⊢
  have hne : ∃ i j : Fin 7, m i ≠ m j := ⟨0, 1, by norm_num [m]⟩
  exact ⟨hm, hdisj, hcov, hB, hA_eq, hB_eq, hne, fun hα q ↦
    not_isCenteredCosphericalPowerLawCentralConfig_plane_of_card_eq_three hα hm hdisj hcov hB
      hA_eq hB_eq hne q⟩

/-- Six-body positive benchmark witness $m = (2, 2, 2, 2, 2, 2)$ confirming that equal positive
masses admit a planar centered cospherical $\alpha$-power-law central configuration for every
$\alpha > 0$. -/
theorem sixBody_equalMass_exists_coCircular :
    let m : Fin 6 → ℝ := fun _ ↦ 2
    (∀ k, 0 < m k) ∧ (Set.range m).ncard ≤ 2 ∧
      ∀ {α : ℝ}, 0 < α → ∃ q : Fin 6 → EuclideanSpace ℝ (Fin 2),
        IsCenteredCosphericalPowerLawCentralConfig α m q := by
  dsimp only
  let m : Fin 6 → ℝ := fun _ ↦ 2
  have hm : ∀ k, 0 < m k := fun _ ↦ by norm_num [m]
  have hrange : (Set.range m).ncard ≤ 2 := by
    have hsub : Set.range m ⊆ ({2} : Set ℝ) := by rintro _ ⟨_, rfl⟩; simp [m]
    exact (Set.ncard_le_ncard hsub (by simp)).trans (by simp)
  exact ⟨hm, hrange, fun hα ↦
    (exists_isCenteredCosphericalPowerLawCentralConfig_plane_iff_forall_eq (by decide) hα hm
      hrange).mpr fun _ _ ↦ rfl⟩

end Papers.arxiv_2310_20313
