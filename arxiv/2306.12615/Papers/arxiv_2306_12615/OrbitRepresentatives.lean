module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yao Ming Chan, "Wedge product matrices and
   orbits of principal congruence subgroups", arXiv:2306.12615,
   https://arxiv.org/abs/2306.12615, DOI: https://doi.org/10.1016/j.laa.2024.05.008. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_12615.LeftBruhat
public import Papers.arxiv_2306_12615.OrbitWords

/-!
# Five-Case Orbit Representatives and Bijection for $\Gamma_\infty(3) \backslash \Gamma(3)$

This module formalizes the main representative theorem and orbit-space bijection of Subsection 3.2
of Yao Ming Chan, *Wedge product matrices and orbits of principal congruence subgroups*
(`arXiv:2306.12615`, `main.tex`): all five invariant cases (both
universal verification for valid parameter tuples and unique `∃!` parameter existence plus
standalone representative existence), five-case exhaustiveness, and the explicit bijection
`orbitSpaceEquivInvariants` between $\Gamma_\infty(3) \backslash \Gamma(3)$ and admissible
invariant 6-tuples.

## Main declarations

* `Matrix.SpecialLinearGroup.orbit_representative_case_one`..`five`,
  `Matrix.SpecialLinearGroup.existsUnique_case_one_params`..`four_params`,
  `Matrix.SpecialLinearGroup.exists_orbit_representative_case_one`..`five`:
  repaired universal verification, unique parameter existence, and standalone representative
  existence across all five invariant loci.
* `Papers.arxiv_2306_12615.Matrix.SpecialLinearGroup.orbitInvariant_five_cases_exhaustive`,
  `Papers.arxiv_2306_12615.Matrix.SpecialLinearGroup.exists_gammaThree_orbitInvariants_eq`,
  `Papers.arxiv_2306_12615.Matrix.SpecialLinearGroup.orbitRepresentative`,
  `Papers.arxiv_2306_12615.Matrix.SpecialLinearGroup.orbitSpaceInvariants_surjective`,
  `Papers.arxiv_2306_12615.Matrix.SpecialLinearGroup.orbitSpaceInvariants_bijective`,
  `Papers.arxiv_2306_12615.Matrix.SpecialLinearGroup.orbitSpaceEquivInvariants`:
  five-case exhaustiveness and explicit bijection
  $\Gamma_\infty(3) \backslash \Gamma(3) \simeq \{S \in \mathbb{Z}[\omega]^6 \mid
  \mathrm{IsOrbitInvariant}(S)\}$.

## Source correspondence

* Introduction (Eq. (Cases), lines 112–125): `orbitInvariant_five_cases_exhaustive`,
  `orbitRepresentative`, `orbitSpaceInvariants_bijective`, `orbitSpaceEquivInvariants`.
* Subsection 3.2 (Theorem 3.3, Eqs. (3.4)–(3.7) and (3.10), lines 1437–1754):
  `orbit_representative_case_one`..`five`, `existsUnique_case_one_params`..`four_params`,
  `exists_orbit_representative_case_one`..`five`.

## Formalization Notes

* Statement discrepancy in Theorem 3.3 Cases 1–4, Eqs. (3.4)–(3.7) (`main.tex`, lines 1446,
  1460, 1474, 1488): all four displayed
  blocks print $p_2 s_2 - q_2 s_2 = 1$ instead of $\det(y_2) = p_2 s_2 - q_2 r_2 = 1$ (used in the
  proof on line 1584); formalized with $p_2 s_2 - q_2 r_2 = 1$ here and accompanied by
  counterexamples to the literal equation in `Papers/arxiv_2306_12615/OrbitExamples.lean`.
-/

public section

namespace Papers.arxiv_2306_12615

namespace Matrix.SpecialLinearGroup
open _root_.Matrix _root_.Matrix.SpecialLinearGroup

private lemma units_eq_inv_mul_of_mul_eq_one {α β γ : EisensteinIntˣ} (h : α * β * γ = 1) :
    γ = (α * β)⁻¹ := by
  calc γ = (α * β)⁻¹ * (α * β * γ) := by rw [← mul_assoc, inv_mul_cancel, one_mul]
    _ = (α * β)⁻¹ := by rw [h, mul_one]
private lemma existsUnique_unit_sectorRep_units {z : EisensteinInt} (hz : z ≠ 0) :
    ∃! ur : EisensteinIntˣ × EisensteinInt,
      EisensteinInt.IsSectorRep ur.2 ∧ z = (ur.1 : EisensteinInt) * ur.2 := by
  obtain ⟨⟨u₀, r⟩, ⟨hu₀, hr, hmul⟩, huniq⟩ := EisensteinInt.existsUnique_unit_mul_sectorRep hz
  refine ⟨(hu₀.unit, r), ⟨hr, by simpa using hmul⟩, fun ⟨u', r'⟩ ⟨hr', hmul'⟩ ↦ ?_⟩
  obtain ⟨hu', hr'_eq⟩ := Prod.mk.inj (huniq ((u' : EisensteinInt), r') ⟨u'.isUnit, hr', hmul'⟩)
  exact Prod.ext (Units.ext (hu'.trans hu₀.unit_spec.symm)) hr'_eq
private lemma isCoprime_r₃_s₃_of_relations
    {A₁ B₁ C₁ A₂ B₂ C₂ g p₁ q₁ r₁ s₁ r₂ s₂ r₃ s₃ : EisensteinInt} {α β : EisensteinIntˣ}
    (hInv : EisensteinInt.IsOrbitInvariant (A₁, B₁, C₁, A₂, B₂, C₂)) (hg_ne : g ≠ 0)
    (hA₁ : A₁ = g * r₁) (hB₁ : g * s₁ = B₁) (hpq₁ : p₁ * s₁ - q₁ * r₁ = 1)
    (hg : g = (α : EisensteinInt) * r₂) (hC₁ : C₁ = (α : EisensteinInt) * s₂)
    (hA₂ : A₂ = g * (β : EisensteinInt) * r₃)
    (hs₃_rel : (α : EisensteinInt) * (β : EisensteinInt) * s₃ = p₁ * C₂ - q₁ * B₂) :
    IsCoprime r₃ s₃ := by
  obtain ⟨_, _, ⟨_, hgcd2⟩, hI4⟩ :=
    (EisensteinInt.isOrbitInvariant_mk_iff A₁ B₁ C₁ A₂ B₂ C₂).mp hInv
  obtain ⟨hB₂_eq, hC₂_eq⟩ := B₂_C₂_eq_of_relations hI4 hg_ne hA₁ hB₁ hpq₁ hC₁ hA₂ hs₃_rel
  obtain ⟨δ₁, δ₂, δ₃, hbez⟩ := EisensteinInt.exists_bezout_of_gcdThree_eq_one hgcd2
  refine ⟨(δ₁ * r₂ + δ₂ * p₁ * s₂ + δ₃ * q₁ * s₂) * (α : EisensteinInt) * (β : EisensteinInt),
    (δ₂ * r₁ + δ₃ * s₁) * (α : EisensteinInt) * (β : EisensteinInt), ?_⟩
  rw [← hbez, ← hB₂_eq, ← hC₂_eq, hA₂, hg]; ring
private abbrev sl2Quad := EisensteinInt × EisensteinInt × EisensteinInt × EisensteinInt
private lemma existsUnique_case_one_two_front
    {A₁ B₁ C₁ A₂ B₂ C₂ : EisensteinInt}
    (hInv : EisensteinInt.IsOrbitInvariant (A₁, B₁, C₁, A₂, B₂, C₂)) (hA₁ : A₁ ≠ 0) :
    ∃! F : (EisensteinInt × EisensteinIntˣ) × sl2Quad × sl2Quad,
      Associated F.1.1 (EisensteinInt.gcdTwo A₁ B₁) ∧ EisensteinInt.IsSectorRep F.2.1.2.2.1 ∧
        EisensteinInt.IsCanonicalResidue F.2.1.2.2.1 F.2.1.1 ∧
        A₁ = F.1.1 * F.2.1.2.2.1 ∧ F.1.1 * F.2.1.2.2.2 = B₁ ∧
        F.2.1.1 * F.2.1.2.2.2 - F.2.1.2.1 * F.2.1.2.2.1 = 1 ∧
        EisensteinInt.IsSectorRep F.2.2.2.2.1 ∧
        EisensteinInt.IsCanonicalResidue F.2.2.2.2.1 F.2.2.1 ∧
        F.1.1 = (F.1.2 : EisensteinInt) * F.2.2.2.2.1 ∧
        F.2.2.2.2.2 = (↑F.1.2⁻¹ : EisensteinInt) * C₁ ∧
        F.2.2.1 * F.2.2.2.2.2 - F.2.2.2.1 * F.2.2.2.2.1 = 1 := by
  let r₂ := EisensteinInt.gcdTwo A₁ B₁
  have hr₂ : EisensteinInt.IsSectorRep r₂ := EisensteinInt.isSectorRep_gcdTwo (Or.inl hA₁)
  obtain ⟨q₀, hq₀_eq⟩ := EisensteinInt.gcdTwo_dvd_left A₁ B₁
  have hq₀_ne : q₀ ≠ 0 := fun h0 ↦ hA₁ (by rw [hq₀_eq, h0, mul_zero])
  obtain ⟨⟨α, r₁⟩, ⟨hr₁, hq₀_fac⟩, hαr₁_uniq⟩ := existsUnique_unit_sectorRep_units hq₀_ne
  dsimp only at hr₁ hq₀_fac
  let g := (α : EisensteinInt) * r₂
  have hg_assoc : Associated g r₂ :=
    ⟨α⁻¹, by dsimp [g]; rw [mul_right_comm, Units.mul_inv, one_mul]⟩
  have hg_ne : g ≠ 0 := mul_ne_zero α.ne_zero hr₂.ne_zero
  have hA₁_eq : A₁ = g * r₁ := by rw [hq₀_eq, hq₀_fac]; dsimp [g]; ring
  obtain ⟨b₀, hb₀_eq⟩ := EisensteinInt.gcdTwo_dvd_right A₁ B₁
  let s₁ := (↑α⁻¹ : EisensteinInt) * b₀
  have hB₁_eq : g * s₁ = B₁ := by
    rw [hb₀_eq, show g * s₁ = r₂ * ((α : EisensteinInt) * (↑α⁻¹ : EisensteinInt)) * b₀ by
      dsimp [g, s₁]; ring, Units.mul_inv, mul_one]
  have hrs₁ : IsCoprime r₁ s₁ := by
    obtain ⟨u, v, huv⟩ := EisensteinInt.exists_bezout_gcdTwo A₁ B₁
    refine ⟨u * (α : EisensteinInt), v * (α : EisensteinInt), mul_left_cancel₀ hr₂.ne_zero ?_⟩
    calc r₂ * (u * (α : EisensteinInt) * r₁ + v * (α : EisensteinInt) * s₁) =
          u * (g * r₁) + v * (g * s₁) := by dsimp [g]; ring
      _ = r₂ * 1 := by rw [← hA₁_eq, hB₁_eq, huv, mul_one]
  obtain ⟨⟨p₁, q₁⟩, ⟨hp₁, hpq₁⟩, hpq₁_uniq⟩ := existsUnique_top_row_of_isCoprime hr₁.ne_zero hrs₁
  dsimp only at hp₁ hpq₁
  let s₂ := (↑α⁻¹ : EisensteinInt) * C₁
  have hC₁_eq : C₁ = (α : EisensteinInt) * s₂ := by
    dsimp [s₂]; rw [← mul_assoc, Units.mul_inv, one_mul]
  have hrs₂ : IsCoprime r₂ s₂ := by
    obtain ⟨u, v, huv⟩ := hInv.isCoprime_gcdTwo_C₁
    exact ⟨u, v * (α : EisensteinInt), by rw [← huv, hC₁_eq]; ring⟩
  obtain ⟨⟨p₂, q₂⟩, ⟨hp₂, hpq₂⟩, hpq₂_uniq⟩ := existsUnique_top_row_of_isCoprime hr₂.ne_zero hrs₂
  dsimp only at hp₂ hpq₂
  refine ⟨((g, α), (p₁, q₁, r₁, s₁), (p₂, q₂, r₂, s₂)),
    ⟨hg_assoc, hr₁, hp₁, hA₁_eq, hB₁_eq, hpq₁, hr₂, hp₂, rfl, rfl, hpq₂⟩, ?_⟩
  rintro ⟨⟨g', α'⟩, ⟨p₁', q₁', r₁', s₁'⟩, ⟨p₂', q₂', r₂', s₂'⟩⟩
    ⟨hg'_assoc, hr₁', hp₁', hA₁', hB₁', hpq₁', hr₂', hp₂', hg', hs₂', hpq₂'⟩
  dsimp only at hg'_assoc hr₁' hp₁' hA₁' hB₁' hpq₁' hr₂' hp₂' hg' hs₂' hpq₂'
  have hr₂'_eq : r₂' = r₂ := EisensteinInt.eq_of_isSectorRep_of_associated hr₂' hr₂
    (Associated.trans ⟨α', by rw [hg', mul_comm]⟩ hg'_assoc)
  subst hr₂'_eq
  obtain ⟨hα'_eq, hr₁'_eq⟩ := Prod.mk.inj (hαr₁_uniq (α', r₁')
    ⟨hr₁', mul_left_cancel₀ hr₂.ne_zero (by rw [← hq₀_eq, hA₁', hg']; ring)⟩)
  subst hα'_eq hr₁'_eq hg' hs₂'
  have hs₁'_eq : s₁' = s₁ := mul_left_cancel₀ hg_ne (hB₁'.trans hB₁_eq.symm)
  subst hs₁'_eq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hpq₁_uniq (p₁', q₁') ⟨hp₁', hpq₁'⟩)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hpq₂_uniq (p₂', q₂') ⟨hp₂', hpq₂'⟩); rfl
private lemma existsUnique_case_three_four_front
    {B₁ C₁ A₂ B₂ C₂ : EisensteinInt}
    (hInv : EisensteinInt.IsOrbitInvariant (0, B₁, C₁, A₂, B₂, C₂)) (hB₁ : B₁ ≠ 0) :
    ∃! F : EisensteinIntˣ × sl2Quad,
      EisensteinInt.IsSectorRep F.2.2.2.1 ∧ EisensteinInt.IsCanonicalResidue F.2.2.2.1 F.2.1 ∧
        B₁ = (F.1 : EisensteinInt) * F.2.2.2.1 ∧ F.2.2.2.2 = (↑F.1⁻¹ : EisensteinInt) * C₁ ∧
        F.2.1 * F.2.2.2.2 - F.2.2.1 * F.2.2.2.1 = 1 := by
  obtain ⟨⟨α, r₂⟩, ⟨hr₂, hB₁_eq⟩, hαr₂_uniq⟩ := existsUnique_unit_sectorRep_units hB₁
  dsimp only at hr₂ hB₁_eq
  let s₂ := (↑α⁻¹ : EisensteinInt) * C₁
  have hC₁_eq : C₁ = (α : EisensteinInt) * s₂ := by
    dsimp [s₂]; rw [← mul_assoc, Units.mul_inv, one_mul]
  have hrs₂ : IsCoprime r₂ s₂ := by
    have hgcd₁ := ((EisensteinInt.isOrbitInvariant_mk_iff _ _ _ _ _ _).mp hInv).2.2.1.1
    obtain ⟨x, y, z, hbez⟩ := EisensteinInt.exists_bezout_of_gcdThree_eq_one hgcd₁
    exact ⟨y * (α : EisensteinInt), z * (α : EisensteinInt),
      by rw [← hbez, hB₁_eq, hC₁_eq]; ring⟩
  obtain ⟨⟨p₂, q₂⟩, ⟨hp₂, hpq₂⟩, hpq₂_uniq⟩ := existsUnique_top_row_of_isCoprime hr₂.ne_zero hrs₂
  dsimp only at hp₂ hpq₂
  refine ⟨(α, (p₂, q₂, r₂, s₂)), ⟨hr₂, hp₂, hB₁_eq, rfl, hpq₂⟩, ?_⟩
  rintro ⟨α', ⟨p₂', q₂', r₂', s₂'⟩⟩ ⟨hr₂', hp₂', hB₁', hs₂', hpq₂'⟩
  dsimp only at hr₂' hp₂' hB₁' hs₂' hpq₂'
  obtain ⟨hα'_eq, hr₂'_eq⟩ := Prod.mk.inj (hαr₂_uniq (α', r₂') ⟨hr₂', hB₁'⟩)
  subst hα'_eq hr₂'_eq hs₂'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hpq₂_uniq (p₂', q₂') ⟨hp₂', hpq₂'⟩); rfl
private lemma existsUnique_case_one_three_back
    {A₁ B₁ C₁ A₂ B₂ C₂ g p₁ q₁ r₁ s₁ r₂ s₂ : EisensteinInt} {α : EisensteinIntˣ}
    (hInv : EisensteinInt.IsOrbitInvariant (A₁, B₁, C₁, A₂, B₂, C₂))
    (hg_ne : g ≠ 0) (hA₂_ne : A₂ ≠ 0) (hdvd : g ∣ A₂)
    (hA₁ : A₁ = g * r₁) (hB₁ : g * s₁ = B₁) (hpq₁ : p₁ * s₁ - q₁ * r₁ = 1)
    (hg : g = (α : EisensteinInt) * r₂) (hC₁ : C₁ = (α : EisensteinInt) * s₂) :
    ∃! B : (EisensteinIntˣ × EisensteinIntˣ) × sl2Quad,
      EisensteinInt.IsSectorRep B.2.2.2.1 ∧ EisensteinInt.IsCanonicalResidue B.2.2.2.1 B.2.1 ∧
        A₂ = g * (B.1.1 : EisensteinInt) * B.2.2.2.1 ∧
        B.2.2.2.2 = (B.1.2 : EisensteinInt) * (p₁ * C₂ - q₁ * B₂) ∧
        B.2.1 * B.2.2.2.2 - B.2.2.1 * B.2.2.2.1 = 1 ∧ α * B.1.1 * B.1.2 = 1 := by
  obtain ⟨q₃_raw, hq₃_raw⟩ := hdvd
  have hq₃_ne : q₃_raw ≠ 0 := fun h0 ↦ hA₂_ne (by rw [hq₃_raw, h0, mul_zero])
  obtain ⟨⟨β, r₃⟩, ⟨hr₃, hq₃_fac⟩, hβr₃_uniq⟩ := existsUnique_unit_sectorRep_units hq₃_ne
  dsimp only at hr₃ hq₃_fac
  have hA₂ : A₂ = g * (β : EisensteinInt) * r₃ := by rw [hq₃_raw, hq₃_fac]; ring
  let γ : EisensteinIntˣ := (α * β)⁻¹; have hαβγ : α * β * γ = 1 := mul_inv_cancel (α * β)
  let s₃ := (γ : EisensteinInt) * (p₁ * C₂ - q₁ * B₂)
  have hs₃_rel : (α : EisensteinInt) * (β : EisensteinInt) * s₃ = p₁ * C₂ - q₁ * B₂ := by
    have hv : ((α * β * γ : EisensteinIntˣ) : EisensteinInt) = 1 := by rw [hαβγ, Units.val_one]
    push_cast at hv; dsimp [s₃]; linear_combination (p₁ * C₂ - q₁ * B₂) * hv
  have hrs₃ : IsCoprime r₃ s₃ :=
    isCoprime_r₃_s₃_of_relations hInv hg_ne hA₁ hB₁ hpq₁ hg hC₁ hA₂ hs₃_rel
  obtain ⟨⟨p₃, q₃⟩, ⟨hp₃, hpq₃⟩, hpq₃_uniq⟩ := existsUnique_top_row_of_isCoprime hr₃.ne_zero hrs₃
  dsimp only at hp₃ hpq₃
  refine ⟨((β, γ), (p₃, q₃, r₃, s₃)), ⟨hr₃, hp₃, hA₂, rfl, hpq₃, hαβγ⟩, ?_⟩
  rintro ⟨⟨β', γ'⟩, ⟨p₃', q₃', r₃', s₃'⟩⟩ ⟨hr₃', hp₃', hA₂', hs₃', hpq₃', hαβγ'⟩
  dsimp only at hr₃' hp₃' hA₂' hs₃' hpq₃' hαβγ'
  have hq₃' : q₃_raw = (β' : EisensteinInt) * r₃' :=
    mul_left_cancel₀ hg_ne (by rw [← hq₃_raw, hA₂', mul_assoc])
  obtain ⟨hβ'_eq, hr₃'_eq⟩ := Prod.mk.inj (hβr₃_uniq (β', r₃') ⟨hr₃', hq₃'⟩)
  have hβ_symm : β = β' := hβ'_eq.symm; subst hβ_symm hr₃'_eq
  have hγ_eq : γ' = γ := units_eq_inv_mul_of_mul_eq_one hαβγ'
  subst hγ_eq hs₃'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hpq₃_uniq (p₃', q₃') ⟨hp₃', hpq₃'⟩); rfl

private lemma exists_unipotent_lift_deltaOneOne
    {A₁ B₁ C₁ A₂ B₂ C₂ g p₁ q₁ r₁ s₁ p₂ q₂ r₂ s₂ p₃ q₃ r₃ s₃ : EisensteinInt}
    {α β γ : EisensteinIntˣ}
    (hInv : EisensteinInt.IsOrbitInvariant (A₁, B₁, C₁, A₂, B₂, C₂)) (hg_ne : g ≠ 0)
    (hA₁ : A₁ = g * r₁) (hB₁ : g * s₁ = B₁) (hpq₁ : p₁ * s₁ - q₁ * r₁ = 1)
    (hg : g = (α : EisensteinInt) * r₂) (hC₁ : C₁ = (α : EisensteinInt) * s₂)
    (hpq₂ : p₂ * s₂ - q₂ * r₂ = 1) (hA₂ : A₂ = g * (β : EisensteinInt) * r₃)
    (hpq₃ : p₃ * s₃ - q₃ * r₃ = 1)
    (hs₃_rel : (α : EisensteinInt) * (β : EisensteinInt) * s₃ = p₁ * C₂ - q₁ * B₂)
    (hαβγ : α * β * γ = 1) :
    let d := mkDiagUnits α β γ hαβγ
    let y₁ := mkSL2 p₁ q₁ r₁ s₁ hpq₁
    let y₂ := mkSL2 p₂ q₂ r₂ s₂ hpq₂
    let y₃ := mkSL2 p₃ q₃ r₃ s₃ hpq₃
    let W := mkOrbitWord d y₁ y₂ y₃
    ∃ V : SpecialLinearGroup (Fin 3) EisensteinInt,
      (V : Matrix (Fin 3) (Fin 3) EisensteinInt) = Matrix.modThreeMatrix (↑W⁻¹) ∧
      V ∈ unipotentModThree ∧ V * W ∈ gammaThree ∧
      orbitInvariants (V * W) = (A₁, B₁, C₁, A₂, B₂, C₂) ∧
      V * W = 1 * V * d * phiOne y₃ * phiTwo y₂ * phiOne y₁ ∧
      V * W ∈ leftCellDeltaOneOne y₁ y₂ y₃ d V := by
  obtain ⟨hW, hInvW⟩ := mkOrbitWord_congr_and_invariants hInv hg_ne hA₁ hB₁ hpq₁ hg hC₁ hpq₂
    hA₂ hpq₃ hs₃_rel hαβγ
  set W := mkOrbitWord (mkDiagUnits α β γ hαβγ)
    (mkSL2 p₁ q₁ r₁ s₁ hpq₁) (mkSL2 p₂ q₂ r₂ s₂ hpq₂) (mkSL2 p₃ q₃ r₃ s₃ hpq₃)
  obtain ⟨hV_mem, hVW_gamma, hVW_inv⟩ := modThreeInvSL3_spec W hW
  have hbruhat : modThreeInvSL3 W hW * W = 1 * modThreeInvSL3 W hW * mkDiagUnits α β γ hαβγ *
      phiOne (mkSL2 p₃ q₃ r₃ s₃ hpq₃) * phiTwo (mkSL2 p₂ q₂ r₂ s₂ hpq₂) *
      phiOne (mkSL2 p₁ q₁ r₁ s₁ hpq₁) := by rw [one_mul]; simp only [W, mkOrbitWord_def, mul_assoc]
  exact ⟨modThreeInvSL3 W hW, coe_modThreeInvSL3 W hW, hV_mem, hVW_gamma,
    hVW_inv.trans hInvW, hbruhat,
    (mem_leftCellDeltaOneOne_iff _ _ _ _ _ _).mpr ⟨1, gammaInftyThree.one_mem, hbruhat⟩⟩

private lemma exists_unipotent_lift_deltaOneZero
    {A₁ B₁ C₁ A₂ B₂ C₂ g p₁ q₁ r₁ s₁ p₂ q₂ r₂ s₂ : EisensteinInt} {α β γ : EisensteinIntˣ}
    (hInv : EisensteinInt.IsOrbitInvariant (A₁, B₁, C₁, A₂, B₂, C₂)) (hg_ne : g ≠ 0)
    (hA₁ : A₁ = g * r₁) (hB₁ : g * s₁ = B₁) (hpq₁ : p₁ * s₁ - q₁ * r₁ = 1)
    (hg : g = (α : EisensteinInt) * r₂) (hC₁ : C₁ = (α : EisensteinInt) * s₂)
    (hpq₂ : p₂ * s₂ - q₂ * r₂ = 1) (hA₂ : A₂ = 0)
    (hs₃_rel : (α : EisensteinInt) * (β : EisensteinInt) * 1 = p₁ * C₂ - q₁ * B₂)
    (hαβγ : α * β * γ = 1) :
    let d := mkDiagUnits α β γ hαβγ
    let y₁ := mkSL2 p₁ q₁ r₁ s₁ hpq₁
    let y₂ := mkSL2 p₂ q₂ r₂ s₂ hpq₂
    let W := mkOrbitWord d y₁ y₂ 1
    ∃ V : SpecialLinearGroup (Fin 3) EisensteinInt,
      (V : Matrix (Fin 3) (Fin 3) EisensteinInt) = Matrix.modThreeMatrix (↑W⁻¹) ∧
      V ∈ unipotentModThree ∧ V * W ∈ gammaThree ∧
      orbitInvariants (V * W) = (A₁, B₁, C₁, A₂, B₂, C₂) ∧
      V * W = 1 * V * d * phiTwo y₂ * phiOne y₁ ∧
      V * W ∈ leftCellDeltaOneZero y₁ y₂ d V := by
  have hpq₃ : (1 : EisensteinInt) * 1 - 0 * 0 = 1 := by ring
  have hy₃_eq : mkSL2 (1 : EisensteinInt) 0 0 1 hpq₃ = 1 := by
    apply Subtype.ext; refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> rfl
  obtain ⟨hW, hInvW⟩ := mkOrbitWord_congr_and_invariants hInv hg_ne hA₁ hB₁ hpq₁ hg hC₁ hpq₂
    (by rw [hA₂, mul_zero]) hpq₃ hs₃_rel hαβγ
  rw [hy₃_eq] at hW hInvW
  set W := mkOrbitWord (mkDiagUnits α β γ hαβγ)
    (mkSL2 p₁ q₁ r₁ s₁ hpq₁) (mkSL2 p₂ q₂ r₂ s₂ hpq₂) 1
  obtain ⟨hV_mem, hVW_gamma, hVW_inv⟩ := modThreeInvSL3_spec W hW
  have hbruhat : modThreeInvSL3 W hW * W = 1 * modThreeInvSL3 W hW * mkDiagUnits α β γ hαβγ *
      phiTwo (mkSL2 p₂ q₂ r₂ s₂ hpq₂) * phiOne (mkSL2 p₁ q₁ r₁ s₁ hpq₁) := by
    rw [one_mul]; simp only [W, mkOrbitWord_def, map_one, mul_one, mul_assoc]
  exact ⟨modThreeInvSL3 W hW, coe_modThreeInvSL3 W hW, hV_mem, hVW_gamma,
    hVW_inv.trans hInvW, hbruhat,
    (mem_leftCellDeltaOneZero_iff _ _ _ _ _).mpr ⟨1, gammaInftyThree.one_mem, hbruhat⟩⟩

/-! ### Repaired five-case orbit representative construction -/
/-- **First invariant locus ($A_1 \ne 0$, $A_2 \ne 0$): universal verification.** -/
theorem orbit_representative_case_one
    {A₁ B₁ C₁ A₂ B₂ C₂ g p₁ q₁ r₁ s₁ p₂ q₂ r₂ s₂ p₃ q₃ r₃ s₃ : EisensteinInt}
    {α β γ : EisensteinIntˣ}
    (hInv : EisensteinInt.IsOrbitInvariant (A₁, B₁, C₁, A₂, B₂, C₂))
    (hA₁_ne : A₁ ≠ 0) (hA₂_ne : A₂ ≠ 0)
    (hr₁ : EisensteinInt.IsUnitOrbitRep r₁) (hr₂ : EisensteinInt.IsUnitOrbitRep r₂)
    (hr₃ : EisensteinInt.IsUnitOrbitRep r₃)
    (hp₁ : EisensteinInt.IsCanonicalResidue r₁ p₁) (hp₂ : EisensteinInt.IsCanonicalResidue r₂ p₂)
    (hp₃ : EisensteinInt.IsCanonicalResidue r₃ p₃)
    (hA₁ : A₁ = g * r₁) (hB₁ : g * s₁ = B₁) (hpq₁ : p₁ * s₁ - q₁ * r₁ = 1)
    (hg : g = (α : EisensteinInt) * r₂) (hs₂ : s₂ = (↑α⁻¹ : EisensteinInt) * C₁)
    (hpq₂ : p₂ * s₂ - q₂ * r₂ = 1) (hA₂ : A₂ = g * (β : EisensteinInt) * r₃)
    (hs₃ : s₃ = (γ : EisensteinInt) * (p₁ * C₂ - q₁ * B₂))
    (hpq₃ : p₃ * s₃ - q₃ * r₃ = 1) (hαβγ : α * β * γ = 1) :
    let d := mkDiagUnits α β γ hαβγ
    let y₁ := mkSL2 p₁ q₁ r₁ s₁ hpq₁; let y₂ := mkSL2 p₂ q₂ r₂ s₂ hpq₂
    let y₃ := mkSL2 p₃ q₃ r₃ s₃ hpq₃
    Associated g (EisensteinInt.gcdTwo A₁ B₁) ∧ r₂ = EisensteinInt.gcdTwo A₁ B₁ ∧
      y₁ ∈ steinbergY ∧ y₂ ∈ steinbergY ∧ y₃ ∈ steinbergY ∧
      y₁ ≠ 1 ∧ y₂ ≠ 1 ∧ y₃ ≠ 1 ∧ d ∈ diagonalThree ∧
      (∃ V : SpecialLinearGroup (Fin 3) EisensteinInt,
        (V : Matrix (Fin 3) (Fin 3) EisensteinInt) = Matrix.modThreeMatrix
          (((mkOrbitWord d y₁ y₂ y₃)⁻¹ : SpecialLinearGroup (Fin 3) EisensteinInt) :
            Matrix (Fin 3) (Fin 3) EisensteinInt) ∧
        V ∈ unipotentModThree ∧ V * mkOrbitWord d y₁ y₂ y₃ ∈ gammaThree ∧
        orbitInvariants (V * mkOrbitWord d y₁ y₂ y₃) = (A₁, B₁, C₁, A₂, B₂, C₂) ∧
        V * mkOrbitWord d y₁ y₂ y₃ = 1 * V * d * phiOne y₃ * phiTwo y₂ * phiOne y₁ ∧
        V * mkOrbitWord d y₁ y₂ y₃ ∈ leftCellDeltaOneOne y₁ y₂ y₃ d V) := by
  have hg_ne : g ≠ 0 := fun h0 ↦ hA₁_ne (by rw [hA₁, h0, zero_mul])
  have hr₁_sec : EisensteinInt.IsSectorRep r₁ :=
    hr₁.isSectorRep_of_ne_zero fun h0 ↦ hA₁_ne (by rw [hA₁, h0, mul_zero])
  have hr₂_sec : EisensteinInt.IsSectorRep r₂ :=
    hr₂.isSectorRep_of_ne_zero fun h0 ↦ hg_ne (by rw [hg, h0, mul_zero])
  have hr₃_sec : EisensteinInt.IsSectorRep r₃ :=
    hr₃.isSectorRep_of_ne_zero fun h0 ↦ hA₂_ne (by rw [hA₂, h0, mul_zero])
  obtain ⟨hg_assoc, hr₂_eq⟩ := associated_gcdTwo_and_eq_of_relations hr₂_sec hA₁ hB₁ hpq₁ hg
  have hC₁ : C₁ = (α : EisensteinInt) * s₂ := by rw [hs₂, ← mul_assoc, Units.mul_inv, one_mul]
  have hs₃_rel : (α : EisensteinInt) * (β : EisensteinInt) * s₃ = p₁ * C₂ - q₁ * B₂ := by
    have hv : ((α * β * γ : EisensteinIntˣ) : EisensteinInt) = 1 := by rw [hαβγ, Units.val_one]
    push_cast at hv; rw [hs₃]; linear_combination (p₁ * C₂ - q₁ * B₂) * hv
  obtain ⟨hy₁, hy₁_ne⟩ := mem_steinbergY_mkSL2 hpq₁ hr₁_sec hp₁
  obtain ⟨hy₂, hy₂_ne⟩ := mem_steinbergY_mkSL2 hpq₂ hr₂_sec hp₂
  obtain ⟨hy₃, hy₃_ne⟩ := mem_steinbergY_mkSL2 hpq₃ hr₃_sec hp₃
  exact ⟨hg_assoc, hr₂_eq, hy₁, hy₂, hy₃, hy₁_ne, hy₂_ne, hy₃_ne,
    mkDiagUnits_mem_diagonalThree α β γ hαβγ,
    exists_unipotent_lift_deltaOneOne hInv hg_ne hA₁ hB₁ hpq₁ hg hC₁ hpq₂ hA₂ hpq₃ hs₃_rel
      hαβγ⟩
/-- **Unique parameter existence for the first invariant locus ($A_1 \ne 0$, $A_2 \ne 0$).** -/
theorem existsUnique_case_one_params
    {A₁ B₁ C₁ A₂ B₂ C₂ : EisensteinInt}
    (hInv : EisensteinInt.IsOrbitInvariant (A₁, B₁, C₁, A₂, B₂, C₂))
    (hA₁_ne : A₁ ≠ 0) (hA₂_ne : A₂ ≠ 0) :
    ∃! P : (EisensteinInt × EisensteinIntˣ × EisensteinIntˣ × EisensteinIntˣ) ×
        (EisensteinInt × EisensteinInt × EisensteinInt × EisensteinInt) ×
        (EisensteinInt × EisensteinInt × EisensteinInt × EisensteinInt) ×
        (EisensteinInt × EisensteinInt × EisensteinInt × EisensteinInt),
      Associated P.1.1 (EisensteinInt.gcdTwo A₁ B₁) ∧
        EisensteinInt.IsSectorRep P.2.1.2.2.1 ∧ EisensteinInt.IsSectorRep P.2.2.1.2.2.1 ∧
        EisensteinInt.IsSectorRep P.2.2.2.2.2.1 ∧
        EisensteinInt.IsCanonicalResidue P.2.1.2.2.1 P.2.1.1 ∧
        EisensteinInt.IsCanonicalResidue P.2.2.1.2.2.1 P.2.2.1.1 ∧
        EisensteinInt.IsCanonicalResidue P.2.2.2.2.2.1 P.2.2.2.1 ∧
        A₁ = P.1.1 * P.2.1.2.2.1 ∧ P.1.1 * P.2.1.2.2.2 = B₁ ∧
        P.2.1.1 * P.2.1.2.2.2 - P.2.1.2.1 * P.2.1.2.2.1 = 1 ∧
        P.1.1 = (P.1.2.1 : EisensteinInt) * P.2.2.1.2.2.1 ∧
        P.2.2.1.2.2.2 = (↑P.1.2.1⁻¹ : EisensteinInt) * C₁ ∧
        P.2.2.1.1 * P.2.2.1.2.2.2 - P.2.2.1.2.1 * P.2.2.1.2.2.1 = 1 ∧
        A₂ = P.1.1 * (P.1.2.2.1 : EisensteinInt) * P.2.2.2.2.2.1 ∧
        P.2.2.2.2.2.2 = (P.1.2.2.2 : EisensteinInt) * (P.2.1.1 * C₂ - P.2.1.2.1 * B₂) ∧
        P.2.2.2.1 * P.2.2.2.2.2.2 - P.2.2.2.2.1 * P.2.2.2.2.2.1 = 1 ∧
        P.1.2.1 * P.1.2.2.1 * P.1.2.2.2 = 1 := by
  obtain ⟨⟨⟨g, α⟩, ⟨p₁, q₁, r₁, s₁⟩, ⟨p₂, q₂, r₂, s₂⟩⟩,
    ⟨hg_assoc, hr₁, hp₁, hA₁, hB₁, hpq₁, hr₂, hp₂, hg, hs₂, hpq₂⟩, hfront_uniq⟩ :=
    existsUnique_case_one_two_front hInv hA₁_ne
  dsimp only at hg_assoc hr₁ hp₁ hA₁ hB₁ hpq₁ hr₂ hp₂ hg hs₂ hpq₂
  have hg_ne : g ≠ 0 := fun h0 ↦ hA₁_ne (by rw [hA₁, h0, zero_mul])
  have hC₁ : C₁ = (α : EisensteinInt) * s₂ := by rw [hs₂, ← mul_assoc, Units.mul_inv, one_mul]
  obtain ⟨⟨⟨β, γ⟩, ⟨p₃, q₃, r₃, s₃⟩⟩, ⟨hr₃, hp₃, hA₂, hs₃, hpq₃, hαβγ⟩, hback_uniq⟩ :=
    existsUnique_case_one_three_back hInv hg_ne hA₂_ne
      (hg_assoc.dvd.trans hInv.dvd_A₂_of_gcdTwo) hA₁ hB₁ hpq₁ hg hC₁
  dsimp only at hr₃ hp₃ hA₂ hs₃ hpq₃ hαβγ
  refine ⟨((g, α, β, γ), (p₁, q₁, r₁, s₁), (p₂, q₂, r₂, s₂), (p₃, q₃, r₃, s₃)),
    ⟨hg_assoc, hr₁, hr₂, hr₃, hp₁, hp₂, hp₃, hA₁, hB₁, hpq₁, hg, hs₂, hpq₂, hA₂, hs₃, hpq₃,
      hαβγ⟩, ?_⟩
  rintro ⟨⟨g', α', β', γ'⟩, ⟨p₁', q₁', r₁', s₁'⟩, ⟨p₂', q₂', r₂', s₂'⟩, ⟨p₃', q₃', r₃', s₃'⟩⟩
    ⟨hg'_assoc, hr₁', hr₂', hr₃', hp₁', hp₂', hp₃', hA₁', hB₁', hpq₁', hg', hs₂', hpq₂',
      hA₂', hs₃', hpq₃', hαβγ'⟩
  have hf := hfront_uniq ((g', α'), (p₁', q₁', r₁', s₁'), (p₂', q₂', r₂', s₂'))
    ⟨hg'_assoc, hr₁', hp₁', hA₁', hB₁', hpq₁', hr₂', hp₂', hg', hs₂', hpq₂'⟩
  obtain ⟨hgα, hy12⟩ := Prod.mk.inj hf; obtain ⟨rfl, hα'_eq⟩ := Prod.mk.inj hgα
  have hα_symm : α = α' := hα'_eq.symm; subst hα_symm
  obtain ⟨hy₁_eq, hy₂_eq⟩ := Prod.mk.inj hy12; cases hy₁_eq; cases hy₂_eq
  have hb := hback_uniq ((β', γ'), (p₃', q₃', r₃', s₃')) ⟨hr₃', hp₃', hA₂', hs₃', hpq₃', hαβγ'⟩
  obtain ⟨hβγ, hy3⟩ := Prod.mk.inj hb; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hβγ; cases hy3; rfl
/-- **First invariant locus ($A_1 \ne 0$, $A_2 \ne 0$): standalone representative existence.** -/
theorem exists_orbit_representative_case_one
    {A₁ B₁ C₁ A₂ B₂ C₂ : EisensteinInt}
    (hInv : EisensteinInt.IsOrbitInvariant (A₁, B₁, C₁, A₂, B₂, C₂))
    (hA₁_ne : A₁ ≠ 0) (hA₂_ne : A₂ ≠ 0) :
    ∃ (y₁ y₂ y₃ : SpecialLinearGroup (Fin 2) EisensteinInt)
      (d V : SpecialLinearGroup (Fin 3) EisensteinInt),
      y₁ ∈ steinbergY ∧ y₂ ∈ steinbergY ∧ y₃ ∈ steinbergY ∧
        y₁ ≠ 1 ∧ y₂ ≠ 1 ∧ y₃ ≠ 1 ∧ d ∈ diagonalThree ∧ V ∈ unipotentModThree ∧
        V * d * phiOne y₃ * phiTwo y₂ * phiOne y₁ ∈ gammaThree ∧
        orbitInvariants (V * d * phiOne y₃ * phiTwo y₂ * phiOne y₁) =
          (A₁, B₁, C₁, A₂, B₂, C₂) ∧
        V * d * phiOne y₃ * phiTwo y₂ * phiOne y₁ ∈ leftCellDeltaOneOne y₁ y₂ y₃ d V := by
  obtain ⟨⟨⟨g, α, β, γ⟩, ⟨p₁, q₁, r₁, s₁⟩, ⟨p₂, q₂, r₂, s₂⟩, ⟨p₃, q₃, r₃, s₃⟩⟩,
    ⟨_, hr₁, hr₂, hr₃, hp₁, hp₂, hp₃, hA₁, hB₁, hpq₁, hg, hs₂, hpq₂, hA₂, hs₃, hpq₃, hαβγ⟩,
    _⟩ := existsUnique_case_one_params hInv hA₁_ne hA₂_ne
  obtain ⟨_, _, hy₁, hy₂, hy₃, hy₁_ne, hy₂_ne, hy₃_ne, hd, V, _, hV_mem, hX_gamma, hX_inv, hX_eq,
    hX_cell⟩ := orbit_representative_case_one hInv hA₁_ne hA₂_ne hr₁.isUnitOrbitRep
      hr₂.isUnitOrbitRep hr₃.isUnitOrbitRep hp₁ hp₂ hp₃ hA₁ hB₁ hpq₁ hg hs₂ hpq₂ hA₂ hs₃ hpq₃
      hαβγ
  rw [one_mul] at hX_eq
  exact ⟨_, _, _, _, V, hy₁, hy₂, hy₃, hy₁_ne, hy₂_ne, hy₃_ne, hd, hV_mem,
    hX_eq ▸ hX_gamma, hX_eq ▸ hX_inv, hX_eq ▸ hX_cell⟩
/-- **Second invariant locus ($A_1 \ne 0$, $A_2 = 0$): universal verification.** -/
theorem orbit_representative_case_two
    {A₁ B₁ C₁ A₂ B₂ C₂ g p₁ q₁ r₁ s₁ p₂ q₂ r₂ s₂ : EisensteinInt} {α β γ : EisensteinIntˣ}
    (hInv : EisensteinInt.IsOrbitInvariant (A₁, B₁, C₁, A₂, B₂, C₂))
    (hA₁_ne : A₁ ≠ 0) (hA₂ : A₂ = 0)
    (hr₁ : EisensteinInt.IsUnitOrbitRep r₁) (hr₂ : EisensteinInt.IsUnitOrbitRep r₂)
    (hp₁ : EisensteinInt.IsCanonicalResidue r₁ p₁) (hp₂ : EisensteinInt.IsCanonicalResidue r₂ p₂)
    (hA₁ : A₁ = g * r₁) (hB₁ : g * s₁ = B₁) (hpq₁ : p₁ * s₁ - q₁ * r₁ = 1)
    (hg : g = (α : EisensteinInt) * r₂) (hs₂ : s₂ = (↑α⁻¹ : EisensteinInt) * C₁)
    (hpq₂ : p₂ * s₂ - q₂ * r₂ = 1)
    (hpqBC : p₁ * C₂ - q₁ * B₂ = (α : EisensteinInt) * (β : EisensteinInt))
    (hαβγ : α * β * γ = 1) :
    let d := mkDiagUnits α β γ hαβγ
    let y₁ := mkSL2 p₁ q₁ r₁ s₁ hpq₁; let y₂ := mkSL2 p₂ q₂ r₂ s₂ hpq₂
    let y₃ : SpecialLinearGroup (Fin 2) EisensteinInt := 1
    Associated g (EisensteinInt.gcdTwo A₁ B₁) ∧ r₂ = EisensteinInt.gcdTwo A₁ B₁ ∧
      y₁ ∈ steinbergY ∧ y₂ ∈ steinbergY ∧ y₃ ∈ steinbergY ∧ y₁ ≠ 1 ∧ y₂ ≠ 1 ∧
      d ∈ diagonalThree ∧ (∃ V : SpecialLinearGroup (Fin 3) EisensteinInt,
        (V : Matrix (Fin 3) (Fin 3) EisensteinInt) = Matrix.modThreeMatrix
          (((mkOrbitWord d y₁ y₂ 1)⁻¹ : SpecialLinearGroup (Fin 3) EisensteinInt) :
            Matrix (Fin 3) (Fin 3) EisensteinInt) ∧
        V ∈ unipotentModThree ∧ V * mkOrbitWord d y₁ y₂ 1 ∈ gammaThree ∧
        orbitInvariants (V * mkOrbitWord d y₁ y₂ 1) = (A₁, B₁, C₁, A₂, B₂, C₂) ∧
        V * mkOrbitWord d y₁ y₂ 1 = 1 * V * d * phiTwo y₂ * phiOne y₁ ∧
        V * mkOrbitWord d y₁ y₂ 1 ∈ leftCellDeltaOneZero y₁ y₂ d V) := by
  have hg_ne : g ≠ 0 := fun h0 ↦ hA₁_ne (by rw [hA₁, h0, zero_mul])
  have hr₁_sec := hr₁.isSectorRep_of_ne_zero fun h0 ↦ hA₁_ne (by rw [hA₁, h0, mul_zero])
  have hr₂_sec := hr₂.isSectorRep_of_ne_zero fun h0 ↦ hg_ne (by rw [hg, h0, mul_zero])
  obtain ⟨hg_assoc, hr₂_eq⟩ := associated_gcdTwo_and_eq_of_relations hr₂_sec hA₁ hB₁ hpq₁ hg
  have hC₁ : C₁ = (α : EisensteinInt) * s₂ := by rw [hs₂, ← mul_assoc, Units.mul_inv, one_mul]
  obtain ⟨hy₁, hy₁_ne⟩ := mem_steinbergY_mkSL2 hpq₁ hr₁_sec hp₁
  obtain ⟨hy₂, hy₂_ne⟩ := mem_steinbergY_mkSL2 hpq₂ hr₂_sec hp₂
  exact ⟨hg_assoc, hr₂_eq, hy₁, hy₂, one_mem_steinbergY, hy₁_ne, hy₂_ne,
    mkDiagUnits_mem_diagonalThree α β γ hαβγ, exists_unipotent_lift_deltaOneZero hInv hg_ne
      hA₁ hB₁ hpq₁ hg hC₁ hpq₂ hA₂ (by rw [mul_one, hpqBC]) hαβγ⟩
/-- **Unique parameter existence for the second invariant locus ($A_1 \ne 0$, $A_2 = 0$).** -/
theorem existsUnique_case_two_params
    {A₁ B₁ C₁ A₂ B₂ C₂ : EisensteinInt}
    (hInv : EisensteinInt.IsOrbitInvariant (A₁, B₁, C₁, A₂, B₂, C₂))
    (hA₁_ne : A₁ ≠ 0) (hA₂ : A₂ = 0) :
    ∃! P : (EisensteinInt × EisensteinIntˣ × EisensteinIntˣ × EisensteinIntˣ) ×
        (EisensteinInt × EisensteinInt × EisensteinInt × EisensteinInt) ×
        (EisensteinInt × EisensteinInt × EisensteinInt × EisensteinInt),
      Associated P.1.1 (EisensteinInt.gcdTwo A₁ B₁) ∧
        EisensteinInt.IsSectorRep P.2.1.2.2.1 ∧ EisensteinInt.IsSectorRep P.2.2.2.2.1 ∧
        EisensteinInt.IsCanonicalResidue P.2.1.2.2.1 P.2.1.1 ∧
        EisensteinInt.IsCanonicalResidue P.2.2.2.2.1 P.2.2.1 ∧
        A₁ = P.1.1 * P.2.1.2.2.1 ∧ P.1.1 * P.2.1.2.2.2 = B₁ ∧
        P.2.1.1 * P.2.1.2.2.2 - P.2.1.2.1 * P.2.1.2.2.1 = 1 ∧
        P.1.1 = (P.1.2.1 : EisensteinInt) * P.2.2.2.2.1 ∧
        P.2.2.2.2.2 = (↑P.1.2.1⁻¹ : EisensteinInt) * C₁ ∧
        P.2.2.1 * P.2.2.2.2.2 - P.2.2.2.1 * P.2.2.2.2.1 = 1 ∧
        P.2.1.1 * C₂ - P.2.1.2.1 * B₂ = (P.1.2.1 : EisensteinInt) * (P.1.2.2.1 : EisensteinInt) ∧
        P.1.2.1 * P.1.2.2.1 * P.1.2.2.2 = 1 := by
  obtain ⟨⟨⟨g, α⟩, ⟨p₁, q₁, r₁, s₁⟩, ⟨p₂, q₂, r₂, s₂⟩⟩,
    ⟨hg_assoc, hr₁, hp₁, hA₁, hB₁, hpq₁, hr₂, hp₂, hg, hs₂, hpq₂⟩, hfront_uniq⟩ :=
    existsUnique_case_one_two_front hInv hA₁_ne
  dsimp only at hg_assoc hr₁ hp₁ hA₁ hB₁ hpq₁ hr₂ hp₂ hg hs₂ hpq₂
  have hg_ne : g ≠ 0 := fun h0 ↦ hA₁_ne (by rw [hA₁, h0, zero_mul])
  obtain ⟨_, _, ⟨_, hgcd2⟩, hI4⟩ :=
    (EisensteinInt.isOrbitInvariant_mk_iff A₁ B₁ C₁ A₂ B₂ C₂).mp hInv
  rw [hA₂] at hI4 hgcd2
  have hI4_red : r₁ * C₂ - s₁ * B₂ = 0 := mul_left_cancel₀ hg_ne
    (by calc g * (r₁ * C₂ - s₁ * B₂) = (g * r₁) * C₂ - (g * s₁) * B₂ := by ring
          _ = g * 0 := by rw [← hA₁, hB₁]; linear_combination hI4)
  have hu_BC : IsUnit (p₁ * C₂ - q₁ * B₂) := by
    obtain ⟨δ₁, δ₂, δ₃, hbez⟩ := EisensteinInt.exists_bezout_of_gcdThree_eq_one hgcd2
    refine IsUnit.of_mul_eq_one (δ₂ * r₁ + δ₃ * s₁) ?_
    linear_combination hbez + (δ₂ * p₁ + δ₃ * q₁) * hI4_red + (δ₂ * B₂ + δ₃ * C₂) * hpq₁
  let β : EisensteinIntˣ := α⁻¹ * hu_BC.unit; let γ : EisensteinIntˣ := (α * β)⁻¹
  have hpqBC : p₁ * C₂ - q₁ * B₂ = (α : EisensteinInt) * (β : EisensteinInt) := by
    rw [show (β : EisensteinInt) = (↑α⁻¹ : EisensteinInt) * (p₁ * C₂ - q₁ * B₂) by
      rw [show β = α⁻¹ * hu_BC.unit from rfl, Units.val_mul, IsUnit.unit_spec],
      ← mul_assoc, Units.mul_inv, one_mul]
  have hαβγ : α * β * γ = 1 := mul_inv_cancel (α * β)
  refine ⟨((g, α, β, γ), (p₁, q₁, r₁, s₁), (p₂, q₂, r₂, s₂)),
    ⟨hg_assoc, hr₁, hr₂, hp₁, hp₂, hA₁, hB₁, hpq₁, hg, hs₂, hpq₂, hpqBC, hαβγ⟩, ?_⟩
  rintro ⟨⟨g', α', β', γ'⟩, ⟨p₁', q₁', r₁', s₁'⟩, ⟨p₂', q₂', r₂', s₂'⟩⟩
    ⟨hg'_assoc, hr₁', hr₂', hp₁', hp₂', hA₁', hB₁', hpq₁', hg', hs₂', hpq₂', hpqBC', hαβγ'⟩
  have hf := hfront_uniq ((g', α'), (p₁', q₁', r₁', s₁'), (p₂', q₂', r₂', s₂'))
    ⟨hg'_assoc, hr₁', hp₁', hA₁', hB₁', hpq₁', hr₂', hp₂', hg', hs₂', hpq₂'⟩
  obtain ⟨hgα, hy12⟩ := Prod.mk.inj hf; obtain ⟨rfl, hα'_eq⟩ := Prod.mk.inj hgα
  have hα_symm : α = α' := hα'_eq.symm; subst hα_symm
  obtain ⟨hy₁_eq, hy₂_eq⟩ := Prod.mk.inj hy12; cases hy₁_eq; cases hy₂_eq
  have hβ_eq : β' = β := Units.ext <| mul_left_cancel₀ α.ne_zero (hpqBC'.symm.trans hpqBC)
  subst hβ_eq
  have hγ_eq : γ' = γ := units_eq_inv_mul_of_mul_eq_one hαβγ'
  subst hγ_eq; rfl
/-- **Second invariant locus ($A_1 \ne 0$, $A_2 = 0$): standalone representative existence.** -/
theorem exists_orbit_representative_case_two
    {A₁ B₁ C₁ A₂ B₂ C₂ : EisensteinInt}
    (hInv : EisensteinInt.IsOrbitInvariant (A₁, B₁, C₁, A₂, B₂, C₂))
    (hA₁_ne : A₁ ≠ 0) (hA₂ : A₂ = 0) :
    ∃ (y₁ y₂ : SpecialLinearGroup (Fin 2) EisensteinInt)
      (d V : SpecialLinearGroup (Fin 3) EisensteinInt),
      y₁ ∈ steinbergY ∧ y₂ ∈ steinbergY ∧ y₁ ≠ 1 ∧ y₂ ≠ 1 ∧
        d ∈ diagonalThree ∧ V ∈ unipotentModThree ∧
        V * d * phiTwo y₂ * phiOne y₁ ∈ gammaThree ∧
        orbitInvariants (V * d * phiTwo y₂ * phiOne y₁) = (A₁, B₁, C₁, A₂, B₂, C₂) ∧
        V * d * phiTwo y₂ * phiOne y₁ ∈ leftCellDeltaOneZero y₁ y₂ d V := by
  obtain ⟨⟨⟨g, α, β, γ⟩, ⟨p₁, q₁, r₁, s₁⟩, ⟨p₂, q₂, r₂, s₂⟩⟩,
    ⟨_, hr₁, hr₂, hp₁, hp₂, hA₁, hB₁, hpq₁, hg, hs₂, hpq₂, hpqBC, hαβγ⟩, _⟩ :=
    existsUnique_case_two_params hInv hA₁_ne hA₂
  obtain ⟨_, _, hy₁, hy₂, _, hy₁_ne, hy₂_ne, hd, V, _, hV_mem, hX_gamma, hX_inv, hX_eq, hX_cell⟩ :=
    orbit_representative_case_two hInv hA₁_ne hA₂ hr₁.isUnitOrbitRep hr₂.isUnitOrbitRep
      hp₁ hp₂ hA₁ hB₁ hpq₁ hg hs₂ hpq₂ hpqBC hαβγ
  rw [one_mul] at hX_eq
  exact ⟨_, _, _, V, hy₁, hy₂, hy₁_ne, hy₂_ne, hd, hV_mem,
    hX_eq ▸ hX_gamma, hX_eq ▸ hX_inv, hX_eq ▸ hX_cell⟩
/-- **Third invariant locus ($A_1 = 0$, $B_1 \ne 0$, $A_2 \ne 0$): universal verification.** -/
theorem orbit_representative_case_three
    {A₁ B₁ C₁ A₂ B₂ C₂ p₂ q₂ r₂ s₂ p₃ q₃ r₃ s₃ : EisensteinInt} {α β γ : EisensteinIntˣ}
    (hInv : EisensteinInt.IsOrbitInvariant (A₁, B₁, C₁, A₂, B₂, C₂))
    (hA₁ : A₁ = 0) (hB₁_ne : B₁ ≠ 0) (hA₂_ne : A₂ ≠ 0)
    (hr₂ : EisensteinInt.IsUnitOrbitRep r₂) (hr₃ : EisensteinInt.IsUnitOrbitRep r₃)
    (hp₂ : EisensteinInt.IsCanonicalResidue r₂ p₂) (hp₃ : EisensteinInt.IsCanonicalResidue r₃ p₃)
    (hB₁ : B₁ = (α : EisensteinInt) * r₂) (hs₂ : s₂ = (↑α⁻¹ : EisensteinInt) * C₁)
    (hpq₂ : p₂ * s₂ - q₂ * r₂ = 1) (hA₂ : A₂ = (β : EisensteinInt) * B₁ * r₃)
    (hs₃ : s₃ = (γ : EisensteinInt) * C₂) (hpq₃ : p₃ * s₃ - q₃ * r₃ = 1)
    (hαβγ : α * β * γ = 1) :
    let d := mkDiagUnits α β γ hαβγ; let y₁ : SpecialLinearGroup (Fin 2) EisensteinInt := 1
    let y₂ := mkSL2 p₂ q₂ r₂ s₂ hpq₂; let y₃ := mkSL2 p₃ q₃ r₃ s₃ hpq₃
    y₁ ∈ steinbergY ∧ y₂ ∈ steinbergY ∧ y₃ ∈ steinbergY ∧ y₂ ≠ 1 ∧ y₃ ≠ 1 ∧
      d ∈ diagonalThree ∧ (∃ V : SpecialLinearGroup (Fin 3) EisensteinInt,
        (V : Matrix (Fin 3) (Fin 3) EisensteinInt) = Matrix.modThreeMatrix
          (((mkOrbitWord d y₁ y₂ y₃)⁻¹ : SpecialLinearGroup (Fin 3) EisensteinInt) :
            Matrix (Fin 3) (Fin 3) EisensteinInt) ∧
        V ∈ unipotentModThree ∧ V * mkOrbitWord d y₁ y₂ y₃ ∈ gammaThree ∧
        orbitInvariants (V * mkOrbitWord d y₁ y₂ y₃) = (A₁, B₁, C₁, A₂, B₂, C₂) ∧
        V * mkOrbitWord d y₁ y₂ y₃ = 1 * V * d * phiOne y₃ * phiTwo y₂ * phiOne y₁ ∧
        V * mkOrbitWord d y₁ y₂ y₃ ∈ leftCellDeltaOneOne y₁ y₂ y₃ d V) := by
  have hr₂_sec := hr₂.isSectorRep_of_ne_zero fun h0 ↦ hB₁_ne (by rw [hB₁, h0, mul_zero])
  have hr₃_sec := hr₃.isSectorRep_of_ne_zero fun h0 ↦ hA₂_ne (by rw [hA₂, h0, mul_zero])
  have hC₁ : C₁ = (α : EisensteinInt) * s₂ := by rw [hs₂, ← mul_assoc, Units.mul_inv, one_mul]
  have hpq₁ : (1 : EisensteinInt) * 1 - 0 * 0 = 1 := by ring
  have hy₁_eq : mkSL2 (1 : EisensteinInt) 0 0 1 hpq₁ = 1 := by
    apply Subtype.ext; refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> rfl
  have hs₃_rel : (α : EisensteinInt) * (β : EisensteinInt) * s₃ = 1 * C₂ - 0 * B₂ := by
    have hv : ((α * β * γ : EisensteinIntˣ) : EisensteinInt) = 1 := by rw [hαβγ, Units.val_one]
    push_cast at hv; rw [hs₃]; linear_combination C₂ * hv
  obtain ⟨hy₂, hy₂_ne⟩ := mem_steinbergY_mkSL2 hpq₂ hr₂_sec hp₂
  obtain ⟨hy₃, hy₃_ne⟩ := mem_steinbergY_mkSL2 hpq₃ hr₃_sec hp₃
  have hspec := exists_unipotent_lift_deltaOneOne hInv hB₁_ne (by rw [hA₁, mul_zero])
    (mul_one B₁) hpq₁ hB₁ hC₁ hpq₂ (by rw [hA₂]; ring) hpq₃ hs₃_rel hαβγ
  rw [hy₁_eq] at hspec
  exact ⟨one_mem_steinbergY, hy₂, hy₃, hy₂_ne, hy₃_ne, mkDiagUnits_mem_diagonalThree α β γ hαβγ,
    hspec⟩
/-- **Unique parameter existence for the third invariant locus
($A_1 = 0$, $B_1 \ne 0$, $A_2 \ne 0$).** -/
theorem existsUnique_case_three_params
    {A₁ B₁ C₁ A₂ B₂ C₂ : EisensteinInt}
    (hInv : EisensteinInt.IsOrbitInvariant (A₁, B₁, C₁, A₂, B₂, C₂))
    (hA₁ : A₁ = 0) (hB₁_ne : B₁ ≠ 0) (hA₂_ne : A₂ ≠ 0) :
    ∃! P : (EisensteinIntˣ × EisensteinIntˣ × EisensteinIntˣ) ×
        (EisensteinInt × EisensteinInt × EisensteinInt × EisensteinInt) ×
        (EisensteinInt × EisensteinInt × EisensteinInt × EisensteinInt),
      EisensteinInt.IsSectorRep P.2.1.2.2.1 ∧ EisensteinInt.IsSectorRep P.2.2.2.2.1 ∧
        EisensteinInt.IsCanonicalResidue P.2.1.2.2.1 P.2.1.1 ∧
        EisensteinInt.IsCanonicalResidue P.2.2.2.2.1 P.2.2.1 ∧
        B₁ = (P.1.1 : EisensteinInt) * P.2.1.2.2.1 ∧
        P.2.1.2.2.2 = (↑P.1.1⁻¹ : EisensteinInt) * C₁ ∧
        P.2.1.1 * P.2.1.2.2.2 - P.2.1.2.1 * P.2.1.2.2.1 = 1 ∧
        A₂ = (P.1.2.1 : EisensteinInt) * B₁ * P.2.2.2.2.1 ∧
        P.2.2.2.2.2 = (P.1.2.2 : EisensteinInt) * C₂ ∧
        P.2.2.1 * P.2.2.2.2.2 - P.2.2.2.1 * P.2.2.2.2.1 = 1 ∧
        P.1.1 * P.1.2.1 * P.1.2.2 = 1 := by
  subst hA₁
  obtain ⟨⟨α, ⟨p₂, q₂, r₂, s₂⟩⟩, ⟨hr₂, hp₂, hB₁, hs₂, hpq₂⟩, hfront_uniq⟩ :=
    existsUnique_case_three_four_front hInv hB₁_ne
  dsimp only at hr₂ hp₂ hB₁ hs₂ hpq₂
  have hdvd : B₁ ∣ A₂ := by
    have hassoc : Associated (EisensteinInt.gcdTwo 0 B₁) B₁ := by
      rw [← Ideal.span_singleton_eq_span_singleton, EisensteinInt.span_singleton_gcdTwo]; simp
    exact hassoc.symm.dvd.trans hInv.dvd_A₂_of_gcdTwo
  have hC₁ : C₁ = (α : EisensteinInt) * s₂ := by rw [hs₂, ← mul_assoc, Units.mul_inv, one_mul]
  obtain ⟨⟨⟨β, γ⟩, ⟨p₃, q₃, r₃, s₃⟩⟩, ⟨hr₃, hp₃, hA₂, hs₃, hpq₃, hαβγ⟩, hback_uniq⟩ :=
    existsUnique_case_one_three_back (p₁ := 1) (q₁ := 0) (r₁ := 0) (s₁ := 1)
      hInv hB₁_ne hA₂_ne hdvd (mul_zero B₁).symm (mul_one B₁) (by ring) hB₁ hC₁
  dsimp only at hr₃ hp₃ hA₂ hs₃ hpq₃ hαβγ
  refine ⟨((α, β, γ), (p₂, q₂, r₂, s₂), (p₃, q₃, r₃, s₃)), ⟨hr₂, hr₃, hp₂, hp₃, hB₁, hs₂, hpq₂,
    by rw [hA₂]; ring, by simpa using hs₃, hpq₃, hαβγ⟩, ?_⟩
  rintro ⟨⟨α', β', γ'⟩, ⟨p₂', q₂', r₂', s₂'⟩, ⟨p₃', q₃', r₃', s₃'⟩⟩
    ⟨hr₂', hr₃', hp₂', hp₃', hB₁', hs₂', hpq₂', hA₂'', hs₃'', hpq₃', hαβγ'⟩
  have hf := hfront_uniq (α', (p₂', q₂', r₂', s₂')) ⟨hr₂', hp₂', hB₁', hs₂', hpq₂'⟩
  obtain ⟨hα'_eq, hy₂_eq⟩ := Prod.mk.inj hf
  have hα_symm : α = α' := hα'_eq.symm; subst hα_symm; cases hy₂_eq
  have hb := hback_uniq ((β', γ'), (p₃', q₃', r₃', s₃'))
    ⟨hr₃', hp₃', by rw [hA₂'']; ring, by simpa using hs₃'', hpq₃', hαβγ'⟩
  obtain ⟨hβγ, hy3⟩ := Prod.mk.inj hb; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hβγ; cases hy3; rfl
/-- **Third invariant locus ($A_1 = 0$, $B_1 \ne 0$, $A_2 \ne 0$): standalone representative
existence.** -/
theorem exists_orbit_representative_case_three
    {A₁ B₁ C₁ A₂ B₂ C₂ : EisensteinInt}
    (hInv : EisensteinInt.IsOrbitInvariant (A₁, B₁, C₁, A₂, B₂, C₂))
    (hA₁ : A₁ = 0) (hB₁_ne : B₁ ≠ 0) (hA₂_ne : A₂ ≠ 0) :
    ∃ (y₂ y₃ : SpecialLinearGroup (Fin 2) EisensteinInt)
      (d V : SpecialLinearGroup (Fin 3) EisensteinInt),
      y₂ ∈ steinbergY ∧ y₃ ∈ steinbergY ∧ y₂ ≠ 1 ∧ y₃ ≠ 1 ∧
        d ∈ diagonalThree ∧ V ∈ unipotentModThree ∧
        V * d * phiOne y₃ * phiTwo y₂ * phiOne 1 ∈ gammaThree ∧
        orbitInvariants (V * d * phiOne y₃ * phiTwo y₂ * phiOne 1) =
          (A₁, B₁, C₁, A₂, B₂, C₂) ∧
        V * d * phiOne y₃ * phiTwo y₂ * phiOne 1 ∈ leftCellDeltaOneOne 1 y₂ y₃ d V := by
  obtain ⟨⟨⟨α, β, γ⟩, ⟨p₂, q₂, r₂, s₂⟩, ⟨p₃, q₃, r₃, s₃⟩⟩,
    ⟨hr₂, hr₃, hp₂, hp₃, hB₁, hs₂, hpq₂, hA₂, hs₃, hpq₃, hαβγ⟩, _⟩ :=
    existsUnique_case_three_params hInv hA₁ hB₁_ne hA₂_ne
  obtain ⟨_, hy₂, hy₃, hy₂_ne, hy₃_ne, hd, V, _, hV_mem, hX_gamma, hX_inv, hX_eq, hX_cell⟩ :=
    orbit_representative_case_three hInv hA₁ hB₁_ne hA₂_ne hr₂.isUnitOrbitRep hr₃.isUnitOrbitRep
      hp₂ hp₃ hB₁ hs₂ hpq₂ hA₂ hs₃ hpq₃ hαβγ
  rw [one_mul] at hX_eq
  exact ⟨_, _, _, V, hy₂, hy₃, hy₂_ne, hy₃_ne, hd, hV_mem,
    hX_eq ▸ hX_gamma, hX_eq ▸ hX_inv, hX_eq ▸ hX_cell⟩
/-- **Fourth invariant locus ($A_1 = 0$, $A_2 = 0$, $B_1 \ne 0$): universal verification.** -/
theorem orbit_representative_case_four
    {A₁ B₁ C₁ A₂ B₂ C₂ p₂ q₂ r₂ s₂ : EisensteinInt} {α β γ : EisensteinIntˣ}
    (hInv : EisensteinInt.IsOrbitInvariant (A₁, B₁, C₁, A₂, B₂, C₂))
    (hA₁ : A₁ = 0) (hA₂ : A₂ = 0) (hB₁_ne : B₁ ≠ 0)
    (hr₂ : EisensteinInt.IsUnitOrbitRep r₂) (hp₂ : EisensteinInt.IsCanonicalResidue r₂ p₂)
    (hB₁ : B₁ = (α : EisensteinInt) * r₂) (hs₂ : s₂ = (β : EisensteinInt) * C₁)
    (hpq₂ : p₂ * s₂ - q₂ * r₂ = 1) (hαβ : α * β = 1) (hγ : γ = 1) :
    let d := mkDiagUnits α β γ ((congrArg₂ (· * ·) hαβ hγ).trans (mul_one 1))
    let y₁ : SpecialLinearGroup (Fin 2) EisensteinInt := 1; let y₂ := mkSL2 p₂ q₂ r₂ s₂ hpq₂
    let y₃ : SpecialLinearGroup (Fin 2) EisensteinInt := 1
    y₁ ∈ steinbergY ∧ y₂ ∈ steinbergY ∧ y₃ ∈ steinbergY ∧ y₂ ≠ 1 ∧ d ∈ diagonalThree ∧
      (∃ V : SpecialLinearGroup (Fin 3) EisensteinInt,
        (V : Matrix (Fin 3) (Fin 3) EisensteinInt) = Matrix.modThreeMatrix
          (((mkOrbitWord d y₁ y₂ 1)⁻¹ : SpecialLinearGroup (Fin 3) EisensteinInt) :
            Matrix (Fin 3) (Fin 3) EisensteinInt) ∧
        V ∈ unipotentModThree ∧ V * mkOrbitWord d y₁ y₂ 1 ∈ gammaThree ∧
        orbitInvariants (V * mkOrbitWord d y₁ y₂ 1) = (A₁, B₁, C₁, A₂, B₂, C₂) ∧
        V * mkOrbitWord d y₁ y₂ 1 = 1 * V * d * phiTwo y₂ * phiOne y₁ ∧
        V * mkOrbitWord d y₁ y₂ 1 ∈ leftCellDeltaOneZero y₁ y₂ d V) := by
  have hr₂_sec := hr₂.isSectorRep_of_ne_zero fun h0 ↦ hB₁_ne (by rw [hB₁, h0, mul_zero])
  have hαβγ : α * β * γ = 1 := (congrArg₂ (· * ·) hαβ hγ).trans (mul_one 1)
  have hInv0 : EisensteinInt.IsOrbitInvariant (0, B₁, C₁, 0, B₂, C₂) := by
    simpa [hA₁, hA₂] using hInv
  obtain ⟨_, hC₂, _⟩ := hInv0.case_four_forces hB₁_ne
  have hαβ_val : (α : EisensteinInt) * (β : EisensteinInt) = 1 := by
    have hv : ((α * β : EisensteinIntˣ) : EisensteinInt) = 1 := by rw [hαβ, Units.val_one]
    push_cast at hv; exact hv
  have hC₁ : C₁ = (α : EisensteinInt) * s₂ := by rw [hs₂]; linear_combination -C₁ * hαβ_val
  have hpq₁ : (1 : EisensteinInt) * 1 - 0 * 0 = 1 := by ring
  have hy₁_eq : mkSL2 (1 : EisensteinInt) 0 0 1 hpq₁ = 1 := by
    apply Subtype.ext; refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> rfl
  have hs₃_rel : (α : EisensteinInt) * (β : EisensteinInt) * 1 = 1 * C₂ - 0 * B₂ := by
    rw [mul_one, hαβ_val, hC₂]; ring
  obtain ⟨hy₂, hy₂_ne⟩ := mem_steinbergY_mkSL2 hpq₂ hr₂_sec hp₂
  have hspec := exists_unipotent_lift_deltaOneZero hInv hB₁_ne (by rw [hA₁, mul_zero])
    (mul_one B₁) hpq₁ hB₁ hC₁ hpq₂ hA₂ hs₃_rel hαβγ
  rw [hy₁_eq] at hspec
  exact ⟨one_mem_steinbergY, hy₂, one_mem_steinbergY, hy₂_ne,
    mkDiagUnits_mem_diagonalThree α β γ hαβγ, hspec⟩
/-- **Unique parameter existence for the fourth invariant locus ($A_1 = 0$, $A_2 = 0$,
$B_1 \ne 0$).** -/
theorem existsUnique_case_four_params
    {A₁ B₁ C₁ A₂ B₂ C₂ : EisensteinInt}
    (hInv : EisensteinInt.IsOrbitInvariant (A₁, B₁, C₁, A₂, B₂, C₂))
    (hA₁ : A₁ = 0) (hA₂ : A₂ = 0) (hB₁_ne : B₁ ≠ 0) :
    ∃! P : (EisensteinIntˣ × EisensteinIntˣ × EisensteinIntˣ) ×
        (EisensteinInt × EisensteinInt × EisensteinInt × EisensteinInt),
      EisensteinInt.IsSectorRep P.2.2.2.1 ∧ EisensteinInt.IsCanonicalResidue P.2.2.2.1 P.2.1 ∧
        B₁ = (P.1.1 : EisensteinInt) * P.2.2.2.1 ∧
        P.2.2.2.2 = (P.1.2.1 : EisensteinInt) * C₁ ∧
        P.2.1 * P.2.2.2.2 - P.2.2.1 * P.2.2.2.1 = 1 ∧ P.1.1 * P.1.2.1 = 1 ∧ P.1.2.2 = 1 := by
  subst hA₁ hA₂
  obtain ⟨⟨α, ⟨p₂, q₂, r₂, s₂⟩⟩, ⟨hr₂, hp₂, hB₁, hs₂, hpq₂⟩, hfront_uniq⟩ :=
    existsUnique_case_three_four_front hInv hB₁_ne
  dsimp only at hr₂ hp₂ hB₁ hs₂ hpq₂
  refine ⟨((α, α⁻¹, 1), (p₂, q₂, r₂, s₂)),
    ⟨hr₂, hp₂, hB₁, hs₂, hpq₂, mul_inv_cancel α, rfl⟩, ?_⟩
  rintro ⟨⟨α', β', γ'⟩, ⟨p₂', q₂', r₂', s₂'⟩⟩ ⟨hr₂', hp₂', hB₁', hs₂', hpq₂', hαβ', hγ'⟩
  dsimp only at hr₂' hp₂' hB₁' hs₂' hpq₂' hαβ' hγ'
  have hβ'_eq : β' = α'⁻¹ := eq_inv_of_mul_eq_one_right hαβ'
  subst hβ'_eq hγ'
  obtain ⟨rfl, hy₂_eq⟩ := Prod.mk.inj (hfront_uniq (α', (p₂', q₂', r₂', s₂'))
    ⟨hr₂', hp₂', hB₁', hs₂', hpq₂'⟩); cases hy₂_eq; rfl
/-- **Fourth invariant locus ($A_1 = 0$, $A_2 = 0$, $B_1 \ne 0$): standalone representative
existence.** -/
theorem exists_orbit_representative_case_four
    {A₁ B₁ C₁ A₂ B₂ C₂ : EisensteinInt}
    (hInv : EisensteinInt.IsOrbitInvariant (A₁, B₁, C₁, A₂, B₂, C₂))
    (hA₁ : A₁ = 0) (hA₂ : A₂ = 0) (hB₁_ne : B₁ ≠ 0) :
    ∃ (y₂ : SpecialLinearGroup (Fin 2) EisensteinInt)
      (d V : SpecialLinearGroup (Fin 3) EisensteinInt),
      y₂ ∈ steinbergY ∧ y₂ ≠ 1 ∧ d ∈ diagonalThree ∧ V ∈ unipotentModThree ∧
        V * d * phiTwo y₂ ∈ gammaThree ∧
        orbitInvariants (V * d * phiTwo y₂) = (A₁, B₁, C₁, A₂, B₂, C₂) ∧
        V * d * phiTwo y₂ ∈ leftCellDeltaOneZero 1 y₂ d V := by
  obtain ⟨⟨⟨α, β, γ⟩, ⟨p₂, q₂, r₂, s₂⟩⟩, ⟨hr₂, hp₂, hB₁, hs₂, hpq₂, hαβ, hγ⟩, _⟩ :=
    existsUnique_case_four_params hInv hA₁ hA₂ hB₁_ne
  have hαβγ : α * β * γ = 1 := (congrArg₂ (· * ·) hαβ hγ).trans (mul_one 1)
  obtain ⟨_, hy₂, _, hy₂_ne, hd, V, _, hV_mem, hX_gamma, hX_inv, hX_eq, hX_cell⟩ :=
    orbit_representative_case_four hInv hA₁ hA₂ hB₁_ne hr₂.isUnitOrbitRep hp₂ hB₁ hs₂ hpq₂ hαβ hγ
  change V * mkOrbitWord (mkDiagUnits α β γ hαβγ) 1 (mkSL2 p₂ q₂ r₂ s₂ hpq₂) 1 = _ at hX_eq
  rw [one_mul, map_one, mul_one] at hX_eq
  exact ⟨_, _, V, hy₂, hy₂_ne, hd, hV_mem, hX_eq ▸ hX_gamma, hX_eq ▸ hX_inv, hX_eq ▸ hX_cell⟩
/-- **Fifth invariant locus ($A_1 = B_1 = A_2 = 0$): universal verification.** -/
theorem orbit_representative_case_five
    {A₁ B₁ C₁ A₂ B₂ C₂ a b : EisensteinInt}
    (hInv : EisensteinInt.IsOrbitInvariant (A₁, B₁, C₁, A₂, B₂, C₂))
    (hA₁ : A₁ = 0) (hB₁ : B₁ = 0) (hA₂ : A₂ = 0) (hab : a * C₂ - b * B₂ = 1) :
    let hdet : (a - b * B₂) * C₂ - (b - b * C₂) * B₂ = 1 := by linear_combination hab
    let y : SpecialLinearGroup (Fin 2) EisensteinInt := mkSL2 (a - b * B₂) (b - b * C₂) B₂ C₂ hdet
    let X : SpecialLinearGroup (Fin 3) EisensteinInt := phiOne y
    X ∈ gammaThree ∧ orbitInvariants X = (A₁, B₁, C₁, A₂, B₂, C₂) ∧ X ∈ leftLocusDeltaTwo := by
  have hI4_red := (by
    simpa [hA₁, hB₁, hA₂] using hInv : EisensteinInt.IsOrbitInvariant (0, 0, C₁, 0, B₂, C₂))
  obtain ⟨hC₁, _, _⟩ := hI4_red.case_five_forces
  obtain ⟨⟨_, _, _, h3B₂⟩, ⟨_, h3C₂⟩, _, _⟩ :=
    (EisensteinInt.isOrbitInvariant_mk_iff A₁ B₁ C₁ A₂ B₂ C₂).mp hInv
  have hdet : (a - b * B₂) * C₂ - (b - b * C₂) * B₂ = 1 := by linear_combination hab
  dsimp only; let y := mkSL2 (a - b * B₂) (b - b * C₂) B₂ C₂ hdet; let X := phiOne y
  have hX_gamma : X ∈ gammaThree := by
    rw [mem_gammaThree_iff]; intro i j
    have h01 : (3 : EisensteinInt) ∣ b - b * C₂ := by
      rw [show b - b * C₂ = -b * (C₂ - 1) by ring]; exact dvd_mul_of_dvd_right h3C₂ _
    have h00 : (3 : EisensteinInt) ∣ (a - b * B₂) - 1 := by
      rw [show (a - b * B₂) - 1 = -(a - b * B₂) * (C₂ - 1) + (b - b * C₂) * B₂ by
        linear_combination hdet]
      exact dvd_add (dvd_mul_of_dvd_right h3C₂ _) (dvd_mul_of_dvd_left h01 _)
    fin_cases i <;> fin_cases j <;> simp [X, y, coe_phiOne, mkSL2_def, h00, h01, h3B₂, h3C₂]
  have hX_inv : orbitInvariants X = (A₁, B₁, C₁, A₂, B₂, C₂) := by
    rw [orbitInvariants_def, Matrix.wedgeInvariants_def, show (X : Matrix (Fin 3) (Fin 3)
      EisensteinInt) = Matrix.phiOne (y : Matrix (Fin 2) (Fin 2) EisensteinInt) from rfl,
      Matrix.wedgeTwo_phiOne_coe]
    simp [y, mkSL2_def, hA₁, hB₁, hC₁, hA₂]
  exact ⟨hX_gamma, hX_inv, by rw [mem_leftLocusDeltaTwo_iff]; simp [coe_phiOne]⟩
/-- **Fifth invariant locus ($A_1 = B_1 = A_2 = 0$): standalone representative existence.** -/
theorem exists_orbit_representative_case_five
    {A₁ B₁ C₁ A₂ B₂ C₂ : EisensteinInt}
    (hInv : EisensteinInt.IsOrbitInvariant (A₁, B₁, C₁, A₂, B₂, C₂))
    (hA₁ : A₁ = 0) (hB₁ : B₁ = 0) (hA₂ : A₂ = 0) :
    (∃ a b : EisensteinInt, a * C₂ - b * B₂ = 1) ∧
      ∃ X ∈ gammaThree, orbitInvariants X = (A₁, B₁, C₁, A₂, B₂, C₂) ∧ X ∈ leftLocusDeltaTwo := by
  obtain ⟨_, _, ⟨u, v, huv⟩⟩ := (by
    simpa [hA₁, hB₁, hA₂] using hInv :
      EisensteinInt.IsOrbitInvariant (0, 0, C₁, 0, B₂, C₂)).case_five_forces
  have hab : v * C₂ - (-u) * B₂ = 1 := by linear_combination huv
  obtain ⟨hX_gamma, hX_inv, hX_locus⟩ := orbit_representative_case_five hInv hA₁ hB₁ hA₂ hab
  exact ⟨⟨v, -u, hab⟩, _, hX_gamma, hX_inv, hX_locus⟩
/-! ### Five-case exhaustiveness and explicit bijection $\Gamma_\infty(3) \backslash \Gamma(3)
\simeq \mathrm{Inv}$ -/
/-- **Five-case exhaustiveness for admissible invariant 6-tuples.** -/
theorem orbitInvariant_five_cases_exhaustive
    {A₁ B₁ C₁ A₂ B₂ C₂ : EisensteinInt}
    (hInv : EisensteinInt.IsOrbitInvariant (A₁, B₁, C₁, A₂, B₂, C₂)) :
    (A₁ ≠ 0 ∧ A₂ ≠ 0) ∨ (A₁ ≠ 0 ∧ A₂ = 0) ∨ (A₁ = 0 ∧ B₁ ≠ 0 ∧ A₂ ≠ 0) ∨
      (A₁ = 0 ∧ B₁ ≠ 0 ∧ A₂ = 0) ∨ (A₁ = 0 ∧ B₁ = 0 ∧ A₂ = 0) := by
  by_cases hA₁ : A₁ = 0
  · by_cases hB₁ : B₁ = 0
    · exact Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨hA₁, hB₁, (by simpa [hA₁, hB₁] using hInv :
        EisensteinInt.IsOrbitInvariant (0, 0, C₁, A₂, B₂, C₂)).case_five_forces.2.1⟩
    · by_cases hA₂ : A₂ = 0 <;> tauto
  · by_cases hA₂ : A₂ = 0 <;> tauto
/-- Every admissible invariant 6-tuple `S` satisfying `EisensteinInt.IsOrbitInvariant` is realized
as `orbitInvariants X` for some $X \in \Gamma(3)$. -/
theorem exists_gammaThree_orbitInvariants_eq
    {S : EisensteinInt × EisensteinInt × EisensteinInt ×
      EisensteinInt × EisensteinInt × EisensteinInt}
    (hS : EisensteinInt.IsOrbitInvariant S) : ∃ X ∈ gammaThree, orbitInvariants X = S := by
  rcases S with ⟨A₁, B₁, C₁, A₂, B₂, C₂⟩
  rcases orbitInvariant_five_cases_exhaustive hS with
      ⟨hA₁, hA₂⟩ | ⟨hA₁, hA₂⟩ | ⟨hA₁, hB₁, hA₂⟩ | ⟨hA₁, hB₁, hA₂⟩ | ⟨hA₁, hB₁, hA₂⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hg, hi, _⟩ :=
      exists_orbit_representative_case_one hS hA₁ hA₂; exact ⟨_, hg, hi⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, hg, hi, _⟩ :=
      exists_orbit_representative_case_two hS hA₁ hA₂; exact ⟨_, hg, hi⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, hg, hi, _⟩ :=
      exists_orbit_representative_case_three hS hA₁ hB₁ hA₂; exact ⟨_, hg, hi⟩
  · obtain ⟨_, _, _, _, _, _, _, hg, hi, _⟩ :=
      exists_orbit_representative_case_four hS hA₁ hA₂ hB₁; exact ⟨_, hg, hi⟩
  · obtain ⟨_, X, hg, hi, _⟩ := exists_orbit_representative_case_five hS hA₁ hB₁ hA₂
    exact ⟨X, hg, hi⟩
/-- Explicit representative $X \in \Gamma(3)$ attached to any admissible invariant 6-tuple `S`. -/
@[nolint defsWithUnderscore]
noncomputable def orbitRepresentative (S : {S : EisensteinInt × EisensteinInt × EisensteinInt ×
    EisensteinInt × EisensteinInt × EisensteinInt // EisensteinInt.IsOrbitInvariant S}) :
    gammaThree :=
  ⟨(exists_gammaThree_orbitInvariants_eq S.2).choose,
    (exists_gammaThree_orbitInvariants_eq S.2).choose_spec.1⟩
/-- The explicit representative `orbitRepresentative S` has exact invariant tuple `S.1`. -/
@[simp] theorem orbitInvariants_orbitRepresentative (S : {S : EisensteinInt × EisensteinInt ×
    EisensteinInt × EisensteinInt × EisensteinInt × EisensteinInt //
    EisensteinInt.IsOrbitInvariant S}) :
    orbitInvariants (orbitRepresentative S : SpecialLinearGroup (Fin 3) EisensteinInt) = S.1 :=
  (exists_gammaThree_orbitInvariants_eq S.2).choose_spec.2
/-- Evaluating `orbitSpaceInvariants` on `toGammaThreeOrbitSpace (orbitRepresentative S)`
recovers `S`. -/
@[simp] theorem orbitSpaceInvariants_toGammaThreeOrbitSpace_orbitRepresentative (S : {S :
    EisensteinInt × EisensteinInt × EisensteinInt × EisensteinInt × EisensteinInt × EisensteinInt
    // EisensteinInt.IsOrbitInvariant S}) :
    orbitSpaceInvariants (toGammaThreeOrbitSpace (orbitRepresentative S)) = S := by
  rw [Subtype.ext_iff, coe_orbitSpaceInvariants_toGammaThreeOrbitSpace]
  exact orbitInvariants_orbitRepresentative S
/-- `orbitSpaceInvariants` is surjective onto admissible invariant 6-tuples. -/
theorem orbitSpaceInvariants_surjective : Function.Surjective orbitSpaceInvariants := fun S ↦
  ⟨toGammaThreeOrbitSpace (orbitRepresentative S),
    orbitSpaceInvariants_toGammaThreeOrbitSpace_orbitRepresentative S⟩
/-- `orbitSpaceInvariants` is bijective on $\Gamma_\infty(3) \backslash \Gamma(3)$. -/
theorem orbitSpaceInvariants_bijective : Function.Bijective orbitSpaceInvariants :=
  ⟨orbitSpaceInvariants_injective, orbitSpaceInvariants_surjective⟩
/-- **Canonical equivalence $\Gamma_\infty(3) \backslash \Gamma(3) \simeq \{S \in
\mathbb{Z}[\omega]^6 \mid \mathrm{IsOrbitInvariant}(S)\}$.** -/
@[nolint defsWithUnderscore] noncomputable def orbitSpaceEquivInvariants :
    GammaThreeOrbitSpace ≃ {S : EisensteinInt × EisensteinInt × EisensteinInt ×
      EisensteinInt × EisensteinInt × EisensteinInt // EisensteinInt.IsOrbitInvariant S} where
  toFun := orbitSpaceInvariants
  invFun := fun S ↦ toGammaThreeOrbitSpace (orbitRepresentative S)
  left_inv x := orbitSpaceInvariants_injective
    (orbitSpaceInvariants_toGammaThreeOrbitSpace_orbitRepresentative (orbitSpaceInvariants x))
  right_inv := orbitSpaceInvariants_toGammaThreeOrbitSpace_orbitRepresentative
/-- Evaluating `orbitSpaceEquivInvariants` agrees with `orbitSpaceInvariants`. -/
@[simp] theorem orbitSpaceEquivInvariants_apply (x : GammaThreeOrbitSpace) :
    orbitSpaceEquivInvariants x = orbitSpaceInvariants x := by rfl
/-- Evaluating `orbitSpaceEquivInvariants.symm` yields the coset of `orbitRepresentative`. -/
@[simp] theorem orbitSpaceEquivInvariants_symm_apply (S : {S : EisensteinInt × EisensteinInt ×
    EisensteinInt × EisensteinInt × EisensteinInt × EisensteinInt //
    EisensteinInt.IsOrbitInvariant S}) :
    orbitSpaceEquivInvariants.symm S = toGammaThreeOrbitSpace (orbitRepresentative S) := by rfl
end Matrix.SpecialLinearGroup

end Papers.arxiv_2306_12615

end
