module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Su Hyeong Lee, "Chemical Integration of
   ODEs using Idealized Abstract Solutions", arXiv:2301.09987 (v1),
   https://arxiv.org/abs/2301.09987v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_09987.ReactionNetworks

/-!
# Canonical Inversion and Non-Kinetic Canonical Inversion

Formalizes the polynomial-level and network-level canonical inversion constructions, reaction
channel bounds, and the exact equivalence between kinetic polynomial vector fields and mass-action
reaction networks with strictly positive rate constants from Chapter 2 of Su Hyeong Lee,
*Chemical Integration of ODEs using Idealized Abstract Solutions* (`arXiv:2301.09987v1`).

## Main declarations

- `InversionReaction`, `card_inversionReaction_le`, `nonKineticCanonicalInversion`,
  `canonicalInversion`.
- `hasDistinctComplexes_nonKineticCanonicalInversion`, `hasDistinctComplexes_canonicalInversion`,
  `isLoopless_nonKineticCanonicalInversion`, `isLoopless_canonicalInversion`,
  `hasPosRates_canonicalInversion`.
- `massActionDriftPoly_nonKineticCanonicalInversion`,
  `canonicalInversion_eq_nonKineticCanonicalInversion`, `massActionDriftPoly_canonicalInversion`,
  `isKineticPolyField_massActionDriftPoly`, `exists_neg_rate_nonKineticCanonicalInversion_iff`,
  `isKineticPolyField_iff_exists_posRates_network`.
- `NetworkInversionReaction`, `card_networkInversionReaction_le`, `networkCanonicalInversion`,
  `hasPosRates_networkCanonicalInversion`, `isLoopless_networkCanonicalInversion`,
  `massActionDrift_networkCanonicalInversion`.

## Source correspondence

- `chapter2.tex`:
  - ,  (lines 97–111):
    `networkCanonicalInversion`, `card_networkInversionReaction_le`,
    `massActionDrift_networkCanonicalInversion`, `canonicalInversion`,
    `massActionDriftPoly_canonicalInversion`, `hasPosRates_canonicalInversion`,
    `card_inversionReaction_le`.
  - ,
    (lines 123–139): `nonKineticCanonicalInversion`,
    `massActionDriftPoly_nonKineticCanonicalInversion`,
    `exists_neg_rate_nonKineticCanonicalInversion_iff`,
    `isKineticPolyField_massActionDriftPoly`, `isKineticPolyField_iff_exists_posRates_network`.

## Formalization Notes

None.
-/

public section

open Finset MvPolynomial ODE

namespace Papers.arxiv_2301_09987

section CanonicalInversion

variable {σ : Type*}

/-- Index type of active monomial reactions `(s, α)` in a polynomial vector field `P`. -/
abbrev InversionReaction (P : PolyVectorField σ ℝ) := Σ s : σ, (P s).support

/-- The number of inverted reaction channels is bounded by `|σ| * max_s |support (P s)|`. -/
theorem card_inversionReaction_le [Fintype σ] (P : PolyVectorField σ ℝ) :
    Fintype.card (InversionReaction P) ≤
      Fintype.card σ * Finset.univ.sup (fun s ↦ (P s).support.card) := by
  rw [Fintype.card_sigma]
  calc
    ∑ s : σ, Fintype.card (P s).support = ∑ s : σ, (P s).support.card := by simp
    _ ≤ ∑ _s : σ, Finset.univ.sup (fun s ↦ (P s).support.card) :=
      Finset.sum_le_sum fun s _ ↦
        Finset.le_sup (f := fun s ↦ (P s).support.card) (Finset.mem_univ s)
    _ = Fintype.card σ * Finset.univ.sup (fun s ↦ (P s).support.card) := by simp

/-- Non-kinetic canonical inversion of an arbitrary polynomial vector field `P` into a mass-action
network on complex space `σ →₀ ℕ`: kinetic terms receive positive rates `|c|` and cross-negative
terms receive negative rates `c`. -/
noncomputable def nonKineticCanonicalInversion (P : PolyVectorField σ ℝ) :
    MassActionNetwork σ (σ →₀ ℕ) (InversionReaction P) ℝ where
  complexMatrix i u := u i
  sourceComplex j := j.2.1
  targetComplex j := by
    classical
    let s := j.1
    let α := j.2.1
    let c := (P s).coeff α
    exact if 0 < c then α + Finsupp.single s 1
      else if 0 < α s then α - Finsupp.single s 1
      else α + Finsupp.single s 1
  rate j :=
    let s := j.1
    let α := j.2.1
    let c := (P s).coeff α
    if 0 < c then c
    else if 0 < α s then -c
    else c

/-- Kinetic canonical inversion of a polynomial vector field `P` into a mass-action network on
complex space `σ →₀ ℕ` with strictly positive rate coefficients `|c|`. -/
noncomputable def canonicalInversion (P : PolyVectorField σ ℝ) :
    MassActionNetwork σ (σ →₀ ℕ) (InversionReaction P) ℝ where
  complexMatrix i u := u i
  sourceComplex j := j.2.1
  targetComplex j := by
    classical
    let s := j.1
    let α := j.2.1
    exact if 0 < (P s).coeff α then α + Finsupp.single s 1
      else α - Finsupp.single s 1
  rate j := |(P j.1).coeff j.2.1|

/-- `nonKineticCanonicalInversion P` has distinct complex vectors. -/
theorem hasDistinctComplexes_nonKineticCanonicalInversion (P : PolyVectorField σ ℝ) :
    (nonKineticCanonicalInversion P).HasDistinctComplexes :=
  fun _ _ huv ↦ DFunLike.ext _ _ (congrFun huv)

/-- `canonicalInversion P` has distinct complex vectors. -/
theorem hasDistinctComplexes_canonicalInversion (P : PolyVectorField σ ℝ) :
    (canonicalInversion P).HasDistinctComplexes :=
  fun _ _ huv ↦ DFunLike.ext _ _ (congrFun huv)

/-- `nonKineticCanonicalInversion P` is loopless. -/
theorem isLoopless_nonKineticCanonicalInversion (P : PolyVectorField σ ℝ) :
    (nonKineticCanonicalInversion P).IsLoopless := by
  classical
  intro ⟨s, ⟨α, _⟩⟩ h
  dsimp only [nonKineticCanonicalInversion] at h
  split_ifs at h with hpos hαs
  · have h0 := DFunLike.congr_fun h s
    simp at h0
  · have h0 := DFunLike.congr_fun h s
    simp only [Finsupp.tsub_apply, Finsupp.single_eq_same] at h0
    omega
  · have h0 := DFunLike.congr_fun h s
    simp at h0

/-- `canonicalInversion P` is loopless when `P` is kinetic. -/
theorem isLoopless_canonicalInversion {P : PolyVectorField σ ℝ} (hP : IsKineticPolyField P) :
    (canonicalInversion P).IsLoopless := by
  classical
  intro ⟨s, ⟨α, hα⟩⟩ h
  have hc_ne : (P s).coeff α ≠ 0 := MvPolynomial.mem_support_iff.mp hα
  dsimp only [canonicalInversion] at h
  split_ifs at h with hpos
  · have h0 := DFunLike.congr_fun h s
    simp at h0
  · have hlt : (P s).coeff α < 0 := lt_of_le_of_ne (not_lt.mp hpos) hc_ne
    have hαs : α s ≠ 0 := fun h0 ↦ not_lt.mpr ((isKineticPolyField_def P).mp hP s α h0) hlt
    have h0 := DFunLike.congr_fun h s
    simp only [Finsupp.tsub_apply, Finsupp.single_eq_same] at h0
    omega

/-- `canonicalInversion P` has strictly positive reaction rates. -/
theorem hasPosRates_canonicalInversion (P : PolyVectorField σ ℝ) :
    (canonicalInversion P).HasPosRates := by
  intro ⟨s, ⟨α, hα⟩⟩
  exact abs_pos.mpr (MvPolynomial.mem_support_iff.mp hα)

private lemma single_reaction_drift_nonKinetic [DecidableEq σ] (P : PolyVectorField σ ℝ) (s i : σ)
    (α : (P s).support) :
    ((nonKineticCanonicalInversion P).stoichiometricMatrixRing ℝ i ⟨s, α⟩) *
        (nonKineticCanonicalInversion P).rate ⟨s, α⟩ =
      if i = s then (P s).coeff α.1 else 0 := by
  classical
  by_cases hc : 0 < (P s).coeff α.1
  · have htgt :
        (nonKineticCanonicalInversion P).targetComplex ⟨s, α⟩ = α.1 + Finsupp.single s 1 := by
      dsimp only [nonKineticCanonicalInversion]; simp only [hc, ↓reduceIte]
    have hrate : (nonKineticCanonicalInversion P).rate ⟨s, α⟩ = (P s).coeff α.1 := by
      dsimp only [nonKineticCanonicalInversion]; simp only [hc, ↓reduceIte]
    have hsrc : (nonKineticCanonicalInversion P).sourceComplex ⟨s, α⟩ = α.1 := rfl
    rw [MassActionNetwork.stoichiometricMatrixRing_apply, htgt, hrate, hsrc]
    dsimp only [nonKineticCanonicalInversion]
    by_cases his : i = s
    · subst his; simp [Finsupp.single_eq_same]
    · simp [his]
  · by_cases hαs : 0 < α.1 s
    · have htgt :
          (nonKineticCanonicalInversion P).targetComplex ⟨s, α⟩ = α.1 - Finsupp.single s 1 := by
        dsimp only [nonKineticCanonicalInversion]; simp only [hc, hαs, ↓reduceIte]
      have hrate : (nonKineticCanonicalInversion P).rate ⟨s, α⟩ = -(P s).coeff α.1 := by
        dsimp only [nonKineticCanonicalInversion]; simp only [hc, hαs, ↓reduceIte]
      have hsrc : (nonKineticCanonicalInversion P).sourceComplex ⟨s, α⟩ = α.1 := rfl
      rw [MassActionNetwork.stoichiometricMatrixRing_apply, htgt, hrate, hsrc]
      dsimp only [nonKineticCanonicalInversion]
      by_cases his : i = s
      · subst his
        have h1 : 1 ≤ α.1 i := hαs
        simp [Finsupp.single_eq_same, Nat.cast_sub h1]
      · simp [his]
    · have htgt :
          (nonKineticCanonicalInversion P).targetComplex ⟨s, α⟩ = α.1 + Finsupp.single s 1 := by
        dsimp only [nonKineticCanonicalInversion]; simp only [hc, hαs, ↓reduceIte]
      have hrate : (nonKineticCanonicalInversion P).rate ⟨s, α⟩ = (P s).coeff α.1 := by
        dsimp only [nonKineticCanonicalInversion]; simp only [hc, hαs, ↓reduceIte]
      have hsrc : (nonKineticCanonicalInversion P).sourceComplex ⟨s, α⟩ = α.1 := rfl
      rw [MassActionNetwork.stoichiometricMatrixRing_apply, htgt, hrate, hsrc]
      dsimp only [nonKineticCanonicalInversion]
      by_cases his : i = s
      · subst his; simp [Finsupp.single_eq_same]
      · simp [his]

/-- The mass-action drift polynomial of `nonKineticCanonicalInversion P` identically equals `P`
for every polynomial vector field `P`. -/
theorem massActionDriftPoly_nonKineticCanonicalInversion [Fintype σ] (P : PolyVectorField σ ℝ) :
    (nonKineticCanonicalInversion P).massActionDriftPoly = P := by
  classical
  funext i
  refine MvPolynomial.ext _ _ fun α ↦ ?_
  simp only [MassActionNetwork.massActionDriftPoly_apply, MassActionNetwork.massActionFluxPoly_def,
    MassActionNetwork.complexMonomialPoly_def]
  have hmon (β : σ →₀ ℕ) :
      (∏ k : σ, (MvPolynomial.X k : MvPolynomial σ ℝ) ^ β k) = MvPolynomial.monomial β 1 := by
    rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_of_support_subset β
      (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
  have hsrc (j : InversionReaction P) :
      (∏ k : σ, (MvPolynomial.X k : MvPolynomial σ ℝ) ^
        (nonKineticCanonicalInversion P).complexMatrix k
          ((nonKineticCanonicalInversion P).sourceComplex j)) =
      MvPolynomial.monomial j.2.1 1 := hmon j.2.1
  simp_rw [hsrc]
  have hterm (j : InversionReaction P) :
      (MvPolynomial.C ((nonKineticCanonicalInversion P).stoichiometricMatrixRing ℝ i j) *
            (MvPolynomial.C ((nonKineticCanonicalInversion P).rate j) *
              MvPolynomial.monomial j.2.1 1)).coeff α =
        if j.2.1 = α then
          (nonKineticCanonicalInversion P).stoichiometricMatrixRing ℝ i j *
            (nonKineticCanonicalInversion P).rate j
        else 0 := by
    rw [← mul_assoc, ← map_mul, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
  simp only [MvPolynomial.coeff_sum]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Fintype.sum_sigma]
  have hinner (s : σ) :
      (∑ x : (P s).support,
          if x.1 = α then
            (nonKineticCanonicalInversion P).stoichiometricMatrixRing ℝ i ⟨s, x⟩ *
              (nonKineticCanonicalInversion P).rate ⟨s, x⟩
          else 0) =
        if i = s then (P s).coeff α else 0 := by
    by_cases hmem : α ∈ (P s).support
    · rw [Finset.sum_eq_single ⟨α, hmem⟩]
      · simp only [↓reduceIte]
        exact single_reaction_drift_nonKinetic P s i ⟨α, hmem⟩
      · intro x _ hxa
        have hx1 : x.1 ≠ α := fun h ↦ hxa (Subtype.ext h)
        simp [hx1]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · have hc0 : (P s).coeff α = 0 := MvPolynomial.notMem_support_iff.mp hmem
      have hzero : (∑ x : (P s).support,
          if x.1 = α then
            (nonKineticCanonicalInversion P).stoichiometricMatrixRing ℝ i ⟨s, x⟩ *
              (nonKineticCanonicalInversion P).rate ⟨s, x⟩
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        have hxa : x.1 ≠ α := fun h ↦ hmem (h ▸ x.2)
        simp [hxa]
      rw [hzero]
      split_ifs <;> simp [hc0]
  simp_rw [hinner]
  simp

/-- For a kinetic polynomial vector field `P`, `canonicalInversion P` agrees with
`nonKineticCanonicalInversion P` and recovers `P` with strictly positive rates. -/
theorem canonicalInversion_eq_nonKineticCanonicalInversion {P : PolyVectorField σ ℝ}
    (hP : IsKineticPolyField P) :
    canonicalInversion P = nonKineticCanonicalInversion P := by
  classical
  ext
  · rfl
  · rfl
  · rename_i j _
    obtain ⟨s, ⟨α, hα⟩⟩ := j
    have hc_ne : (P s).coeff α ≠ 0 := MvPolynomial.mem_support_iff.mp hα
    dsimp only [canonicalInversion, nonKineticCanonicalInversion]
    split_ifs with hpos hαs
    · rfl
    · rfl
    · exfalso
      have hlt : (P s).coeff α < 0 := lt_of_le_of_ne (not_lt.mp hpos) hc_ne
      exact not_lt.mpr ((isKineticPolyField_def P).mp hP s α (Nat.eq_zero_of_not_pos hαs)) hlt
  · rename_i j
    obtain ⟨s, ⟨α, hα⟩⟩ := j
    have hc_ne : (P s).coeff α ≠ 0 := MvPolynomial.mem_support_iff.mp hα
    dsimp only [canonicalInversion, nonKineticCanonicalInversion]
    split_ifs with hpos hαs
    · exact abs_of_pos hpos
    · exact abs_of_neg (lt_of_le_of_ne (not_lt.mp hpos) hc_ne)
    · exfalso
      have hlt : (P s).coeff α < 0 := lt_of_le_of_ne (not_lt.mp hpos) hc_ne
      exact not_lt.mpr ((isKineticPolyField_def P).mp hP s α (Nat.eq_zero_of_not_pos hαs)) hlt

/-- For every kinetic polynomial vector field `P`, `canonicalInversion P` has mass-action drift
polynomial identically equal to `P`. -/
theorem massActionDriftPoly_canonicalInversion [Fintype σ] {P : PolyVectorField σ ℝ}
    (hP : IsKineticPolyField P) :
    (canonicalInversion P).massActionDriftPoly = P := by
  rw [canonicalInversion_eq_nonKineticCanonicalInversion hP,
    massActionDriftPoly_nonKineticCanonicalInversion]

/-- Converse characterization: every mass-action network with nonnegative rate constants has a
kinetic drift polynomial (no cross-negative terms). -/
theorem isKineticPolyField_massActionDriftPoly [Fintype σ] {κ ρ : Type*} [Fintype ρ]
    {M : MassActionNetwork σ κ ρ ℝ} (hM : M.HasNonnegRates) :
    IsKineticPolyField M.massActionDriftPoly := by
  classical
  rw [isKineticPolyField_def]
  intro s α hαs
  simp only [MassActionNetwork.massActionDriftPoly_apply, MassActionNetwork.massActionFluxPoly_def,
    MassActionNetwork.complexMonomialPoly_def, MvPolynomial.coeff_sum]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  have hmon : (∏ k : σ, (MvPolynomial.X k : MvPolynomial σ ℝ) ^
      M.complexMatrix k (M.sourceComplex j)) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm
        (fun k ↦ M.complexMatrix k (M.sourceComplex j))) 1 := by
    rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_of_support_subset _
      (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
    rfl
  rw [hmon, ← mul_assoc, ← map_mul, MvPolynomial.C_mul_monomial, mul_one,
    MvPolynomial.coeff_monomial]
  split_ifs with heq
  · have hsrc0 : M.complexMatrix s (M.sourceComplex j) = 0 := by
      have hs := DFunLike.congr_fun heq s
      simpa [hαs] using hs
    have hstoich : 0 ≤ M.stoichiometricMatrixRing ℝ s j := by
      simp [MassActionNetwork.stoichiometricMatrixRing_apply, hsrc0]
    exact mul_nonneg hstoich (hM j)
  · exact le_rfl

/-- `nonKineticCanonicalInversion P` possesses at least one negative rate coefficient iff `P` is
not a kinetic polynomial vector field. -/
theorem exists_neg_rate_nonKineticCanonicalInversion_iff (P : PolyVectorField σ ℝ) :
    (∃ j : InversionReaction P, (nonKineticCanonicalInversion P).rate j < 0) ↔
      ¬ IsKineticPolyField P := by
  constructor
  · rintro ⟨⟨s, ⟨α, _⟩⟩, hlt⟩ hkin
    dsimp only [nonKineticCanonicalInversion] at hlt
    split_ifs at hlt with hpos hαs
    · linarith
    · linarith [not_lt.mp hpos]
    · exact not_lt.mpr ((isKineticPolyField_def P).mp hkin s α (Nat.eq_zero_of_not_pos hαs)) hlt
  · intro hnot
    rw [isKineticPolyField_def] at hnot
    push Not at hnot
    obtain ⟨s, α, hαs, hlt⟩ := hnot
    have hmem : α ∈ (P s).support := MvPolynomial.mem_support_iff.mpr (ne_of_lt hlt)
    refine ⟨⟨s, ⟨α, hmem⟩⟩, ?_⟩
    dsimp only [nonKineticCanonicalInversion]
    have hnotpos : ¬ 0 < (P s).coeff α := not_lt.mpr hlt.le
    have hnotα : ¬ 0 < α s := by simp [hαs]
    simp [hnotpos, hnotα, hlt]

/-- A polynomial vector field `P` on a finite species set `σ` is kinetic iff it is the mass-action
drift polynomial of a loopless mass-action network with strictly positive rate constants. -/
theorem isKineticPolyField_iff_exists_posRates_network.{u} {σ : Type u} [Fintype σ]
    (P : PolyVectorField σ ℝ) :
    IsKineticPolyField P ↔
      ∃ (κ ρ : Type u) (_ : Fintype ρ) (M : MassActionNetwork σ κ ρ ℝ),
        M.HasPosRates ∧ M.IsLoopless ∧ M.massActionDriftPoly = P := by
  constructor
  · intro hP
    exact ⟨σ →₀ ℕ, InversionReaction P, inferInstance, canonicalInversion P,
      hasPosRates_canonicalInversion P, isLoopless_canonicalInversion hP,
      massActionDriftPoly_canonicalInversion hP⟩
  · rintro ⟨κ, ρ, _, M, hpos, _, rfl⟩
    exact isKineticPolyField_massActionDriftPoly fun j ↦ (hpos j).le

/-- Reaction index type `{(i, j) ∈ σ × ρ | ν_{ij} ≠ 0}` for network-level canonical inversion. -/
abbrev NetworkInversionReaction {κ ρ : Type*} (M : MassActionNetwork σ κ ρ ℝ) :=
  {p : σ × ρ // M.stoichiometricMatrix p.1 p.2 ≠ 0}

/-- Network-level canonical inversion produces at most `|σ × ρ|` reaction channels. -/
theorem card_networkInversionReaction_le [Fintype σ] {κ ρ : Type*} [Fintype ρ]
    (M : MassActionNetwork σ κ ρ ℝ) :
    Fintype.card (NetworkInversionReaction M) ≤ Fintype.card (σ × ρ) :=
  Fintype.card_subtype_le _

/-- Canonical inversion of a mass-action network `M` splitting every active stoichiometric entry
`ν_{ij} ≠ 0` into a single-species step `ν_j⁻ → ν_j⁻ + sign(ν_{ij}) e_i` with rate `k_j |ν_{ij}|`.
-/
noncomputable def networkCanonicalInversion {κ ρ : Type*}
    (M : MassActionNetwork σ κ ρ ℝ) :
    MassActionNetwork σ (σ → ℕ) (NetworkInversionReaction M) ℝ where
  complexMatrix k v := v k
  sourceComplex p := fun k ↦ M.complexMatrix k (M.sourceComplex p.1.2)
  targetComplex p := by
    classical
    exact fun k ↦
      if k = p.1.1 then
        if 0 < M.stoichiometricMatrix p.1.1 p.1.2 then
          M.complexMatrix k (M.sourceComplex p.1.2) + 1
        else
          M.complexMatrix k (M.sourceComplex p.1.2) - 1
      else M.complexMatrix k (M.sourceComplex p.1.2)
  rate p := M.rate p.1.2 * |M.stoichiometricMatrixRing ℝ p.1.1 p.1.2|

/-- `networkCanonicalInversion M` has strictly positive rates whenever `M` has strictly positive
rates. -/
theorem hasPosRates_networkCanonicalInversion {κ ρ : Type*}
    {M : MassActionNetwork σ κ ρ ℝ} (hM : M.HasPosRates) :
    (networkCanonicalInversion M).HasPosRates := by
  intro p
  have hne : M.stoichiometricMatrixRing ℝ p.1.1 p.1.2 ≠ 0 := by
    rw [MassActionNetwork.stoichiometricMatrixRing_def, Matrix.map_apply]
    exact Int.cast_ne_zero.mpr p.2
  exact mul_pos (hM p.1.2) (abs_pos.mpr hne)

/-- `networkCanonicalInversion M` is loopless for every mass-action network `M`. -/
theorem isLoopless_networkCanonicalInversion {κ ρ : Type*}
    (M : MassActionNetwork σ κ ρ ℝ) :
    (networkCanonicalInversion M).IsLoopless := by
  classical
  intro ⟨⟨i, j⟩, hp⟩ h
  have hi := congrFun h i
  dsimp only [networkCanonicalInversion] at hi
  simp only [↓reduceIte] at hi
  split_ifs at hi with hpos
  · omega
  · have hne : M.stoichiometricMatrix i j ≠ 0 := hp
    have hlt : M.stoichiometricMatrix i j < 0 := lt_of_le_of_ne (not_lt.mp hpos) hne
    rw [MassActionNetwork.stoichiometricMatrix_apply] at hlt
    omega

/-- `networkCanonicalInversion M` preserves the exact mass-action drift of `M`. -/
theorem massActionDrift_networkCanonicalInversion [Fintype σ] {κ ρ : Type*} [Fintype ρ]
    (M : MassActionNetwork σ κ ρ ℝ) (x : σ → ℝ) :
    (networkCanonicalInversion M).massActionDrift x = M.massActionDrift x := by
  classical
  ext i'
  simp only [MassActionNetwork.massActionDrift_apply, MassActionNetwork.massActionFlux_def]
  have hmon (p : NetworkInversionReaction M) :
      (networkCanonicalInversion M).complexMonomial x
        ((networkCanonicalInversion M).sourceComplex p) =
      M.complexMonomial x (M.sourceComplex p.1.2) := rfl
  have hstoich (p : NetworkInversionReaction M) :
      (networkCanonicalInversion M).stoichiometricMatrixRing ℝ i' p *
        (networkCanonicalInversion M).rate p =
      if i' = p.1.1 then M.stoichiometricMatrixRing ℝ p.1.1 p.1.2 * M.rate p.1.2 else 0 := by
    obtain ⟨⟨i, j⟩, hp⟩ := p
    have hp' : M.stoichiometricMatrix i j ≠ 0 := hp
    have hring_eq : M.stoichiometricMatrixRing ℝ i j = (M.stoichiometricMatrix i j : ℝ) := by
      rw [MassActionNetwork.stoichiometricMatrixRing_def, Matrix.map_apply]
    rw [MassActionNetwork.stoichiometricMatrixRing_apply]
    dsimp only [networkCanonicalInversion]
    by_cases hi : i' = i
    · subst hi
      simp only [↓reduceIte]
      by_cases hpos : 0 < M.stoichiometricMatrix i' j
      · have hposR : 0 < M.stoichiometricMatrixRing ℝ i' j := by
          rw [hring_eq]; exact Int.cast_pos.mpr hpos
        simp only [hpos, ↓reduceIte, Nat.cast_add, Nat.cast_one, add_sub_cancel_left, one_mul,
          abs_of_pos hposR]
        ring
      · have hlt : M.stoichiometricMatrix i' j < 0 := lt_of_le_of_ne (not_lt.mp hpos) hp'
        have h1 : 1 ≤ M.complexMatrix i' (M.sourceComplex j) := by
          rw [MassActionNetwork.stoichiometricMatrix_apply] at hlt; omega
        have hltR : M.stoichiometricMatrixRing ℝ i' j < 0 := by
          rw [hring_eq]; exact Int.cast_lt_zero.mpr hlt
        simp only [hpos, ↓reduceIte, Nat.cast_sub h1, Nat.cast_one, sub_sub_cancel_left,
          abs_of_neg hltR]
        ring
    · simp [hi]
  have hterm (p : NetworkInversionReaction M) :
      (networkCanonicalInversion M).stoichiometricMatrixRing ℝ i' p *
        ((networkCanonicalInversion M).rate p *
          (networkCanonicalInversion M).complexMonomial x
            ((networkCanonicalInversion M).sourceComplex p)) =
      if i' = p.1.1 then
        M.stoichiometricMatrixRing ℝ p.1.1 p.1.2 *
          (M.rate p.1.2 * M.complexMonomial x (M.sourceComplex p.1.2))
      else 0 := by
    rw [← mul_assoc, hstoich p, hmon p]
    split_ifs <;> ring
  simp_rw [hterm]
  let g : σ × ρ → ℝ := fun p ↦
    if i' = p.1 then
      M.stoichiometricMatrixRing ℝ p.1 p.2 *
        (M.rate p.2 * M.complexMonomial x (M.sourceComplex p.2))
    else 0
  have hsub :
      (∑ p : NetworkInversionReaction M, g p.1) = ∑ p : σ × ρ, g p := by
    rw [← Fintype.sum_subtype_add_sum_subtype
      (fun p : σ × ρ ↦ M.stoichiometricMatrix p.1 p.2 ≠ 0) g]
    have hzero :
        (∑ p : {p : σ × ρ // ¬ M.stoichiometricMatrix p.1 p.2 ≠ 0}, g p.1) = 0 := by
      refine Finset.sum_eq_zero fun ⟨⟨i, j⟩, hnot⟩ _ ↦ ?_
      push Not at hnot
      have hring0 : M.stoichiometricMatrixRing ℝ i j = 0 := by
        rw [MassActionNetwork.stoichiometricMatrixRing_def, Matrix.map_apply, hnot, Int.cast_zero]
      dsimp only [g]
      rw [hring0]
      simp
    rw [hzero, add_zero]
  change (∑ p : NetworkInversionReaction M, g p.1) = _
  rw [hsub, Fintype.sum_prod_type, Finset.sum_eq_single i']
  · simp [g]
  · intro i _ hii'
    have hne : i' ≠ i := Ne.symm hii'
    simp [g, hne]
  · intro hnot; exact absurd (Finset.mem_univ i') hnot

end CanonicalInversion

end Papers.arxiv_2301_09987
