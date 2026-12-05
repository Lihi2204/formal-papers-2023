module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard F. Bartels, "Generalized Loewy
   length of Cohen-Macaulay local and graded rings", arXiv:2308.14932v3,
   https://arxiv.org/abs/2308.14932, DOI: https://doi.org/10.1016/j.jalgebra.2024.05.003.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_14932.CyclotomicPrimitiveRoot
public import Papers.arxiv_2308_14932.HypersurfaceIndex
public import Papers.arxiv_2308_14932.HypersurfaceOrder

/-!
# Generalized Loewy Length of One-Dimensional Bivariate Hypersurface Rings

This module integrates `AuslanderIndex`, `DimensionOneBounds`, `CyclotomicPrimitiveRoot`,
`HypersurfaceIndex`, and `HypersurfaceOrder` to prove all generalized Loewy length theorems of
Section 3 in Richard F. Bartels, *Generalized Loewy length of Cohen-Macaulay local and graded rings*
(`arXiv:2308.14932v3`), under standard Lean axioms on canonical bivariate power-series quotient
carriers:

1. **Order bound for witnesses**:
   If `R = k⟦x, y⟧ ⧸ (f)` with `maximalOrder S f = e ≥ 1`, `g = gll R ≤ e + i`, and `z ∈ 𝔪`
   satisfies `𝔪 ^ g ≤ (z)` (in particular `IsGllWitness R [z]`), then `maximalOrder R z ≤ i + 1`
   (`maximalOrder_le_succ_of_le_span_singleton`, `maximalOrder_le_succ_of_isGllWitness`).
2. **Exact formula with a regular initial form**:
   If `z` is a witness to `gll R` whose initial form `initialForm R z` in `𝔪.AssociatedGraded` is
   regular, then `gll R = maximalOrder R z + e - 1`
   (`gll_hypersurface_eq_of_initialForm_isRegular`, `gll_hypersurface_eq_maximalOrder_add_sub_one`).
3. **Obstruction without linear nonzerodivisors**:
   If `e ≥ 2` and `R` has no nonzerodivisor of the form `α x + β y` (`α, β ∈ k`), then
   `e < gll R` (`lt_gll_of_forall_linear_not_isSMulRegular`,
   `auslanderIndex_lt_gll_of_forall_linear_not_isSMulRegular`).
4. **Finite-field linear-product hypersurfaces and Hashimoto–Shida's `𝔽₂` example**:
   For `R = k⟦x, y⟧ ⧸ (y ∏_{α ∈ k} (x + α y))` with `Fintype k`, `auslanderIndex R = |k| + 1`,
   `gll R = auslanderIndex R + 1 = |k| + 2`, and `gll (𝔽₂⟦x, y⟧ ⧸ (xy(x + y))) = 4`
   (`gll_linearProduct_eq`, `gll_hashimoto_shida_zmod2_eq`).
5. **Fermat-node hypersurfaces in characteristic `≠ 2` and odd characteristic `p > 2`**:
   For `R = k⟦x, y⟧ ⧸ (xy(x^n + y^n))` (`n ≥ 1`) with `ringChar k ≠ 2` and `¬ ((ringChar k : ℤ) ∣
   1 + (-2)^n)` (equivalently `1 + (-2 : k)^n ≠ 0`, and in particular `CharP k p` with `p > 2` at
   exponent `p^n`), `maximalIdeal R ^ (n + 2) = Ideal.span {x + 2 y} * maximalIdeal R ^ (n + 1)`
   and `gll R = auslanderIndex R = n + 2` (`gll_fermatHypersurface_of_not_ringChar_dvd`,
   `gll_fermatHypersurface_eq`, `gll_fermatHypersurface_charP_eq`).
6. **Fermat-node hypersurfaces over `𝔽₂`**:
   For `R = 𝔽₂⟦x, y⟧ ⧸ (xy(x^{2^n p^m} + y^{2^n p^m}))` (`p > 3` prime, `2` primitive root
   mod `p` if `m = 1` or mod `p^2` if `m ≥ 2`), `auslanderIndex R = 2^n p^m + 2`,
   `gll R = auslanderIndex R + 1 = 2^n p^m + 3`, and
   `maximalIdeal R ^ (2^n p^m + 3) ≤ Ideal.span {x^2 + xy + y^2}`
   (`gll_fermatHypersurface_zmod2_eq`, `gll_fermatHypersurface_zmod2_of_isPrimitiveRootMod_sq`,
   `gll_fermatHypersurface_zmod2_pow_one_of_isPrimitiveRootMod`,
   `gll_fermatHypersurface_zmod2_five`).

## Main declarations

- `Papers.arxiv_2308_14932.initialForm`
- `Papers.arxiv_2308_14932.maximalOrder_le_succ_of_le_span_singleton`,
  `Papers.arxiv_2308_14932.maximalOrder_le_succ_of_isGllWitness`
- `Papers.arxiv_2308_14932.gll_hypersurface_eq_of_initialForm_isRegular`,
  `Papers.arxiv_2308_14932.gll_hypersurface_eq_maximalOrder_add_sub_one`
- `Papers.arxiv_2308_14932.lt_gll_of_forall_linear_not_isSMulRegular`,
  `Papers.arxiv_2308_14932.auslanderIndex_lt_gll_of_forall_linear_not_isSMulRegular`
- `Papers.arxiv_2308_14932.isLocalRing_linearProduct`,
  `Papers.arxiv_2308_14932.gll_linearProduct_eq`,
  `Papers.arxiv_2308_14932.gll_hashimoto_shida_zmod2_eq`
- `Papers.arxiv_2308_14932.isLocalRing_fermatHypersurface`,
  `Papers.arxiv_2308_14932.gll_fermatHypersurface_of_not_ringChar_dvd`,
  `Papers.arxiv_2308_14932.gll_fermatHypersurface_eq`,
  `Papers.arxiv_2308_14932.gll_fermatHypersurface_charP_eq`
- `Papers.arxiv_2308_14932.gll_fermatHypersurface_zmod2_eq`,
  `Papers.arxiv_2308_14932.gll_fermatHypersurface_zmod2_of_isPrimitiveRootMod_sq`,
  `Papers.arxiv_2308_14932.gll_fermatHypersurface_zmod2_pow_one_of_isPrimitiveRootMod`,
  `Papers.arxiv_2308_14932.gll_fermatHypersurface_zmod2_five`

## Source correspondence

- Section 3 (`main.tex`, lines 162–245):
  Lemma 3.1, Definition 3.2, Proposition 3.3, Lemma 3.4, Proposition 3.5, Remark 3.6,
  Proposition 3.7, Corollary 3.8, and Proposition 3.12.
-/

public section

namespace Papers.arxiv_2308_14932

open IsLocalRing Pointwise

universe u

section HypersurfaceGll

/-! ### 1. Initial Forms, Order Bounds, Regular-Initial-Form Formula, and Linear Obstruction -/

/-- Over a Noetherian local ring `R`, every `z : R` lies in `maximalIdeal R ^ maximalOrder R z`. -/
theorem mem_pow_maximalOrder {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (z : R) : z ∈ maximalIdeal R ^ maximalOrder R z := by
  by_cases hz0 : z = 0
  · subst hz0; simp [maximalOrder_def]
  · exact (mem_pow_and_notMem_pow_succ_maximalOrder hz0).1

/-- The canonical initial form $z^* \in \mathrm{gr}_{\mathfrak{m}}(R)$ of an element `z` of a
Noetherian local ring `(R, 𝔪)` in degree `maximalOrder R z`. -/
@[expose] noncomputable def initialForm (R : Type*) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (z : R) : (maximalIdeal R).AssociatedGraded :=
  Ideal.AssociatedGraded.mk (maximalIdeal R) (maximalOrder R z) ⟨z, mem_pow_maximalOrder z⟩

/-- Definitional unfolding of `initialForm`. -/
theorem initialForm_def (R : Type*) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (z : R) :
    initialForm R z =
      Ideal.AssociatedGraded.mk (maximalIdeal R) (maximalOrder R z) ⟨z, mem_pow_maximalOrder z⟩ :=
  rfl

private lemma ne_zero_of_maximalIdeal_pow_le_span_hypersurface {k : Type u} [Field k]
    {f : MvPowerSeries (Fin 2) k} {e : ℕ} (he : 1 ≤ e)
    (hf : maximalOrder (MvPowerSeries (Fin 2) k) f = e)
    [IsLocalRing (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f})]
    {m : ℕ} {z : MvPowerSeries (Fin 2) k ⧸ Ideal.span {f}}
    (hz_pow : maximalIdeal (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f}) ^ m ≤ Ideal.span {z}) :
    z ≠ 0 := fun hz0 ↦ by
  let R := MvPowerSeries (Fin 2) k ⧸ Ideal.span {f}
  subst hz0
  have hbot : maximalIdeal R ^ m = ⊥ := by
    rwa [Ideal.span_singleton_zero, le_bot_iff] at hz_pow
  have hdim1 : ringKrullDim R = 1 := ringKrullDim_hypersurface_eq_one he hf
  have hle0 : ringKrullDim R ≤ 0 := by
    rw [ringKrullDim]; refine Order.krullDim_nonpos_iff_forall_isMax.mpr fun p ↦ ?_
    have hmax_le : ∀ r : PrimeSpectrum R, maximalIdeal R ≤ r.asIdeal := fun r a ha ↦
      r.isPrime.mem_of_pow_mem m (by
        have hmem : a ^ m ∈ (⊥ : Ideal R) := hbot ▸ Ideal.pow_mem_pow ha _
        rw [Ideal.mem_bot.mp hmem]; exact zero_mem _)
    exact fun q _ ↦ le_of_eq (PrimeSpectrum.ext (le_antisymm
      ((IsLocalRing.le_maximalIdeal q.isPrime.ne_top).trans (hmax_le p))
      ((IsLocalRing.le_maximalIdeal p.isPrime.ne_top).trans (hmax_le q))))
  rw [hdim1] at hle0
  exact absurd hle0 (by decide)

/-- Order bound for generalized Loewy length witnesses over bivariate hypersurfaces: if
`R = k⟦x, y⟧ ⧸ (f)` with `maximalOrder S f = e ≥ 1`, `g = gll R ≤ e + i`, and `z ∈ 𝔪` satisfies
`𝔪 ^ g ≤ Ideal.span {z}`, then `maximalOrder R z ≤ i + 1`. -/
theorem maximalOrder_le_succ_of_le_span_singleton {k : Type u} [Field k]
    {f : MvPowerSeries (Fin 2) k} {e : ℕ} (he : 1 ≤ e)
    (hf : maximalOrder (MvPowerSeries (Fin 2) k) f = e)
    [IsLocalRing (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f})]
    {z : MvPowerSeries (Fin 2) k ⧸ Ideal.span {f}}
    (hz_mem : z ∈ maximalIdeal (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f}))
    (hz_pow : maximalIdeal (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f}) ^
      gll (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f}) ≤ Ideal.span {z})
    {i : ℕ} (hg : gll (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f}) ≤ e + i) :
    maximalOrder (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f}) z ≤ i + 1 := by
  let S := MvPowerSeries (Fin 2) k
  let R := S ⧸ Ideal.span {f}
  let π : S →+* R := Ideal.Quotient.mk (Ideal.span {f})
  have hf_mem_e : f ∈ maximalIdeal S ^ e := (maximalOrder_eq_iff_of_one_le he).mp hf |>.1
  have h1_le_g : 1 ≤ gll R := one_le_gll R
  have hz0 : z ≠ 0 := ne_zero_of_maximalIdeal_pow_le_span_hypersurface he hf hz_pow
  have hr1 : 1 ≤ maximalOrder R z := one_le_maximalOrder_of_mem_of_ne_zero hz_mem hz0
  have hz_map : z ∈ (maximalIdeal S).map π ^ maximalOrder R z := by
    rw [← maximalIdeal_hypersurface_eq_map]
    exact (mem_pow_and_notMem_pow_succ_maximalOrder hz0).1
  have hpow_map : (maximalIdeal S).map π ^ gll R ≤ Ideal.span {z} := by
    rwa [← maximalIdeal_hypersurface_eq_map]
  have hsum := quotient_order_add_le_succ_of_maximalIdeal_pow_le_span_singleton
    he hf_mem_e hr1 hz_map h1_le_g hpow_map
  change e + maximalOrder R z ≤ gll R + 1 at hsum
  change maximalOrder R z ≤ i + 1
  have hgi : gll R ≤ e + i := hg
  omega

/-- Witness version of `maximalOrder_le_succ_of_le_span_singleton`: if `IsGllWitness R [z]` and
`gll R ≤ e + i`, then `maximalOrder R z ≤ i + 1`. -/
theorem maximalOrder_le_succ_of_isGllWitness {k : Type u} [Field k]
    {f : MvPowerSeries (Fin 2) k} {e : ℕ} (he : 1 ≤ e)
    (hf : maximalOrder (MvPowerSeries (Fin 2) k) f = e)
    [IsLocalRing (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f})]
    {z : MvPowerSeries (Fin 2) k ⧸ Ideal.span {f}}
    (hz : IsGllWitness (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f}) [z])
    {i : ℕ} (hg : gll (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f}) ≤ e + i) :
    maximalOrder (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f}) z ≤ i + 1 :=
  maximalOrder_le_succ_of_le_span_singleton he hf
    (hz.1.mem_maximalIdeal (List.mem_singleton.mpr rfl))
    (by simpa [Ideal.ofList_singleton] using hz.2) hg

/-- Explicit-degree generalized Loewy length formula for one-dimensional bivariate power-series
hypersurfaces having a witness with a regular initial form: if `R = k⟦x, y⟧ ⧸ (f)` with
`maximalOrder S f = e ≥ 1`, and `z ∈ 𝔪` satisfies `IsGllWitness R [z]` and induces a regular
initial form of degree `t ≥ 1` in `𝔪.AssociatedGraded`, then `gll R = maximalOrder R z + e - 1`. -/
theorem gll_hypersurface_eq_maximalOrder_add_sub_one {k : Type u} [Field k]
    {f : MvPowerSeries (Fin 2) k} {e : ℕ} (he : 1 ≤ e)
    (hf : maximalOrder (MvPowerSeries (Fin 2) k) f = e)
    [IsLocalRing (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f})]
    {t : ℕ} (ht : 1 ≤ t) {z : MvPowerSeries (Fin 2) k ⧸ Ideal.span {f}}
    (hz_mem : z ∈ maximalIdeal (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f}) ^ t)
    (hz_notMem : z ∉ maximalIdeal (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f}) ^ (t + 1))
    (hgr_reg : _root_.IsRegular
      (Ideal.AssociatedGraded.mk (maximalIdeal (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f}))
        t ⟨z, hz_mem⟩))
    (hz_wit : IsGllWitness (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f}) [z]) :
    gll (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f}) =
      maximalOrder (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f}) z + e - 1 := by
  let R := MvPowerSeries (Fin 2) k ⧸ Ideal.span {f}
  let _ : TauCeti.IsIwanagaGorenstein R := isIwanagaGorenstein_hypersurface he hf
  have hdim : ringKrullDim R = 1 := ringKrullDim_hypersurface_eq_one he hf
  have hord : maximalOrder R z = t := maximalOrder_eq_of_mem_notMem hz_mem hz_notMem
  have hidx : auslanderIndex R = e := auslanderIndex_hypersurface_eq he hf
  obtain ⟨_, h_le, h_ge⟩ :=
    auslanderIndex_le_gll_and_gll_le_add_sub_one_of_isIwanagaGorenstein hdim ht hz_mem hz_notMem
      hgr_reg
  rw [hidx] at h_le h_ge
  let i : ℕ := gll R - e
  have hgi : gll R ≤ e + i := by omega
  have hord_le := maximalOrder_le_succ_of_isGllWitness he hf hz_wit hgi
  change gll R = maximalOrder R z + e - 1
  change maximalOrder R z ≤ i + 1 at hord_le
  rw [hord] at hord_le ⊢
  omega

/-- Exact generalized Loewy length formula for one-dimensional bivariate power-series hypersurfaces
(`R = k⟦x, y⟧ ⧸ (f)`, `maximalOrder S f = e ≥ 1`): if `z` is a witness to `gll R` whose canonical
initial form `initialForm R z` is regular in `𝔪.AssociatedGraded`, then
`gll R = maximalOrder R z + e - 1`. -/
theorem gll_hypersurface_eq_of_initialForm_isRegular {k : Type u} [Field k]
    {f : MvPowerSeries (Fin 2) k} {e : ℕ} (he : 1 ≤ e)
    (hf : maximalOrder (MvPowerSeries (Fin 2) k) f = e)
    [IsLocalRing (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f})]
    {z : MvPowerSeries (Fin 2) k ⧸ Ideal.span {f}}
    (hgr_reg : _root_.IsRegular
      (initialForm (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f}) z))
    (hz_wit : IsGllWitness (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f}) [z]) :
    gll (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f}) =
      maximalOrder (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f}) z + e - 1 := by
  let R := MvPowerSeries (Fin 2) k ⧸ Ideal.span {f}
  have hz_max : z ∈ maximalIdeal R := hz_wit.1.mem_maximalIdeal (List.mem_singleton.mpr rfl)
  have hz_pow : maximalIdeal R ^ gll R ≤ Ideal.span {z} := by
    simpa [Ideal.ofList_singleton] using hz_wit.2
  have hz0 : z ≠ 0 := ne_zero_of_maximalIdeal_pow_le_span_hypersurface he hf hz_pow
  have ht : 1 ≤ maximalOrder R z := one_le_maximalOrder_of_mem_of_ne_zero hz_max hz0
  obtain ⟨hz_mem, hz_notMem⟩ := mem_pow_and_notMem_pow_succ_maximalOrder hz0
  exact gll_hypersurface_eq_maximalOrder_add_sub_one he hf ht hz_mem hz_notMem hgr_reg hz_wit

/-- Strict lower bound `e < gll R` when `maximalOrder S f = e ≥ 2` and no linear form `α x + β y`
(`α, β ∈ k`) is regular on `R = k⟦x, y⟧ ⧸ (f)`. -/
theorem lt_gll_of_forall_linear_not_isSMulRegular {k : Type u} [Field k]
    {f : MvPowerSeries (Fin 2) k} {e : ℕ} (he : 2 ≤ e)
    (hf : maximalOrder (MvPowerSeries (Fin 2) k) f = e)
    [IsLocalRing (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f})]
    (hlin : ∀ α β : k,
      ¬ IsSMulRegular (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f})
        (Ideal.Quotient.mk (Ideal.span {f})
          (MvPowerSeries.C α * MvPowerSeries.X 0 + MvPowerSeries.C β * MvPowerSeries.X 1))) :
    e < gll (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f}) := by
  let S := MvPowerSeries (Fin 2) k
  let R := S ⧸ Ideal.span {f}
  have he1 : 1 ≤ e := by omega
  have hf_mem_e : f ∈ maximalIdeal S ^ e := (maximalOrder_eq_iff_of_one_le he1).mp hf |>.1
  let _ : TauCeti.IsIwanagaGorenstein R := isIwanagaGorenstein_hypersurface he1 hf
  have hdim : ringKrullDim R = 1 := ringKrullDim_hypersurface_eq_one he1 hf
  have hidx_eq : auslanderIndex R = e := auslanderIndex_hypersurface_eq he1 hf
  obtain ⟨_, h_le⟩ := hasFiniteAuslanderIndex_and_le_gll_of_isIwanagaGorenstein hdim
  rw [hidx_eq] at h_le
  refine lt_of_le_of_ne h_le fun h_eq ↦ ?_
  obtain ⟨z, hz_mem, hz_wit⟩ := exists_singleton_isGllWitness_of_ringKrullDim_eq_one hdim
  have hz_map : z ∈ (maximalIdeal S).map (Ideal.Quotient.mk (Ideal.span {f})) := by
    rwa [← maximalIdeal_hypersurface_eq_map]
  have hpow : (maximalIdeal S).map (Ideal.Quotient.mk (Ideal.span {f})) ^ e ≤ Ideal.span {z} := by
    rw [← maximalIdeal_hypersurface_eq_map]
    change maximalIdeal R ^ e ≤ Ideal.span {z}
    rw [show e = gll R from h_eq]
    simpa [Ideal.ofList_singleton] using hz_wit.2
  exact not_maximalIdeal_pow_quotient_le_span_singleton_of_forall_linear_not_isSMulRegular
    he1 hf_mem_e hlin hz_map hpow

/-- Companion form `auslanderIndex R < gll R` of `lt_gll_of_forall_linear_not_isSMulRegular`. -/
theorem auslanderIndex_lt_gll_of_forall_linear_not_isSMulRegular {k : Type u} [Field k]
    {f : MvPowerSeries (Fin 2) k} {e : ℕ} (he : 2 ≤ e)
    (hf : maximalOrder (MvPowerSeries (Fin 2) k) f = e)
    [IsLocalRing (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f})]
    (hlin : ∀ α β : k,
      ¬ IsSMulRegular (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f})
        (Ideal.Quotient.mk (Ideal.span {f})
          (MvPowerSeries.C α * MvPowerSeries.X 0 + MvPowerSeries.C β * MvPowerSeries.X 1))) :
    auslanderIndex (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f}) <
      gll (MvPowerSeries (Fin 2) k ⧸ Ideal.span {f}) := by
  rw [auslanderIndex_hypersurface_eq (by omega) hf]
  exact lt_gll_of_forall_linear_not_isSMulRegular he hf hlin

end HypersurfaceGll

section ConcretePolynomialHypersurfaceHelpers

/-! ### 2. Homogeneous Polynomial-Product Order and Local-Ring Helpers -/

private lemma coeToMvPowerSeries_ringHom_X {k : Type*} [CommRing k] (i : Fin 2) :
    MvPolynomial.coeToMvPowerSeries.ringHom (MvPolynomial.X i : MvPolynomial (Fin 2) k) =
      MvPowerSeries.X i :=
  MvPolynomial.coe_X i

private lemma coeToMvPowerSeries_ringHom_C {k : Type*} [CommRing k] (c : k) :
    MvPolynomial.coeToMvPowerSeries.ringHom (MvPolynomial.C c : MvPolynomial (Fin 2) k) =
      MvPowerSeries.C c :=
  MvPolynomial.coe_C c

private lemma maximalOrder_and_homogeneousComponent_linearProduct (k : Type*) [Field k]
    [Fintype k] :
    let P : MvPolynomial (Fin 2) k :=
      MvPolynomial.X 1 * ∏ α : k, (MvPolynomial.X 0 + MvPolynomial.C α * MvPolynomial.X 1)
    P.IsHomogeneous (Fintype.card k + 1) ∧ P ≠ 0 ∧
      maximalOrder (MvPowerSeries (Fin 2) k) (P : MvPowerSeries (Fin 2) k) = Fintype.card k + 1 ∧
      MvPowerSeries.homogeneousComponentPolynomial (Fintype.card k + 1)
        (P : MvPowerSeries (Fin 2) k) = P ∧
      IsLocalRing (MvPowerSeries (Fin 2) k ⧸ Ideal.span {(P : MvPowerSeries (Fin 2) k)}) := by
  intro P
  have hlin_hom : ∀ α : k, (MvPolynomial.X 0 + MvPolynomial.C α * MvPolynomial.X 1 :
      MvPolynomial (Fin 2) k).IsHomogeneous 1 := fun α ↦
    (MvPolynomial.isHomogeneous_X k (0 : Fin 2)).add <| by
      simpa using (MvPolynomial.isHomogeneous_C (Fin 2) α).mul
        (MvPolynomial.isHomogeneous_X k (1 : Fin 2))
  have hprod_hom : (∏ α : k, (MvPolynomial.X 0 + MvPolynomial.C α * MvPolynomial.X 1 :
      MvPolynomial (Fin 2) k)).IsHomogeneous (Fintype.card k) := by
    rw [← (by simp : (∑ _α : k, 1) = Fintype.card k)]
    exact MvPolynomial.IsHomogeneous.prod Finset.univ _ (fun _ ↦ 1) fun α _ ↦ hlin_hom α
  have hP_hom : P.IsHomogeneous (Fintype.card k + 1) := by
    rw [Nat.add_comm]; exact (MvPolynomial.isHomogeneous_X k (1 : Fin 2)).mul hprod_hom
  have hlin_ne : ∀ α : k,
      (MvPolynomial.X 0 + MvPolynomial.C α * MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ≠ 0 :=
    fun α h0 ↦ by
      have hc := congrArg (fun q : MvPolynomial (Fin 2) k ↦ q.coeff (Finsupp.single 0 1)) h0
      have hne : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single 0 1 := fun heq ↦ by
        have h1 := DFunLike.congr_fun heq 0; simp at h1
      simp [MvPolynomial.coeff_X, MvPolynomial.coeff_C_mul, hne] at hc
  have hP_ne : P ≠ 0 :=
    mul_ne_zero (MvPolynomial.X_ne_zero 1) (Finset.prod_ne_zero_iff.mpr fun α _ ↦ hlin_ne α)
  obtain ⟨hmax, hcomp, hloc⟩ :=
    maximalOrder_and_homogeneousComponent_coe_of_isHomogeneous (by omega) hP_hom hP_ne
  exact ⟨hP_hom, hP_ne, hmax, hcomp, hloc⟩

private lemma maximalOrder_and_homogeneousComponent_fermatProduct (k : Type*) [Field k] {d : ℕ}
    (hd : 1 ≤ d) :
    let P : MvPolynomial (Fin 2) k :=
      MvPolynomial.X 0 * MvPolynomial.X 1 * (MvPolynomial.X 0 ^ d + MvPolynomial.X 1 ^ d)
    P.IsHomogeneous (d + 2) ∧ P ≠ 0 ∧
      maximalOrder (MvPowerSeries (Fin 2) k) (P : MvPowerSeries (Fin 2) k) = d + 2 ∧
      MvPowerSeries.homogeneousComponentPolynomial (d + 2) (P : MvPowerSeries (Fin 2) k) = P ∧
      IsLocalRing (MvPowerSeries (Fin 2) k ⧸ Ideal.span {(P : MvPowerSeries (Fin 2) k)}) := by
  intro P
  have hP_hom : P.IsHomogeneous (d + 2) := by
    rw [Nat.add_comm]
    exact ((MvPolynomial.isHomogeneous_X k (0 : Fin 2)).mul
      (MvPolynomial.isHomogeneous_X k (1 : Fin 2))).mul
      ((MvPolynomial.isHomogeneous_X_pow (R := k) (0 : Fin 2) d).add
        (MvPolynomial.isHomogeneous_X_pow (R := k) (1 : Fin 2) d))
  have hsum_ne : (MvPolynomial.X 0 ^ d + MvPolynomial.X 1 ^ d : MvPolynomial (Fin 2) k) ≠ 0 :=
    fun h0 ↦ by
      have hc := congrArg (fun q : MvPolynomial (Fin 2) k ↦ q.coeff (Finsupp.single 0 d)) h0
      have hne : Finsupp.single (1 : Fin 2) d ≠ Finsupp.single 0 d := fun heq ↦ by
        have h1 := DFunLike.congr_fun heq 0; simp at h1; omega
      simp [MvPolynomial.X_pow_eq_monomial, hne] at hc
  have hP_ne : P ≠ 0 :=
    mul_ne_zero (mul_ne_zero (MvPolynomial.X_ne_zero 0) (MvPolynomial.X_ne_zero 1)) hsum_ne
  obtain ⟨hmax, hcomp, hloc⟩ :=
    maximalOrder_and_homogeneousComponent_coe_of_isHomogeneous (by omega) hP_hom hP_ne
  exact ⟨hP_hom, hP_ne, hmax, hcomp, hloc⟩

/-- Over any finite field `k`, `k⟦x, y⟧ ⧸ (y ∏_{α ∈ k} (x + α y))` is a local ring. -/
theorem isLocalRing_linearProduct (k : Type u) [Field k] [Fintype k] :
    IsLocalRing (MvPowerSeries (Fin 2) k ⧸ Ideal.span
      {(MvPowerSeries.X 1 : MvPowerSeries (Fin 2) k) *
        ∏ α : k, (MvPowerSeries.X 0 + MvPowerSeries.C α * MvPowerSeries.X 1)}) := by
  let P : MvPolynomial (Fin 2) k :=
    MvPolynomial.X 1 * ∏ α : k, (MvPolynomial.X 0 + MvPolynomial.C α * MvPolynomial.X 1)
  have hf_eq : (P : MvPowerSeries (Fin 2) k) =
      MvPowerSeries.X 1 * ∏ α : k, (MvPowerSeries.X 0 + MvPowerSeries.C α * MvPowerSeries.X 1) := by
    change MvPolynomial.coeToMvPowerSeries.ringHom P = _
    simp only [P, map_mul, map_prod, map_add,
      coeToMvPowerSeries_ringHom_X, coeToMvPowerSeries_ringHom_C]
  exact hf_eq ▸ (maximalOrder_and_homogeneousComponent_linearProduct k).2.2.2.2

/-- Over any field `k` and `1 ≤ d`, `k⟦x, y⟧ ⧸ (xy(x^d + y^d))` is a local ring. -/
theorem isLocalRing_fermatHypersurface (k : Type u) [Field k] {d : ℕ} (hd : 1 ≤ d) :
    IsLocalRing (MvPowerSeries (Fin 2) k ⧸ Ideal.span
      {(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) k) * MvPowerSeries.X 1 *
        (MvPowerSeries.X 0 ^ d + MvPowerSeries.X 1 ^ d)}) := by
  let P : MvPolynomial (Fin 2) k :=
    MvPolynomial.X 0 * MvPolynomial.X 1 * (MvPolynomial.X 0 ^ d + MvPolynomial.X 1 ^ d)
  have hf_eq : (P : MvPowerSeries (Fin 2) k) =
      MvPowerSeries.X 0 * MvPowerSeries.X 1 * (MvPowerSeries.X 0 ^ d + MvPowerSeries.X 1 ^ d) := by
    change MvPolynomial.coeToMvPowerSeries.ringHom P = _
    simp only [P, map_mul, map_add, map_pow, coeToMvPowerSeries_ringHom_X]
  exact hf_eq ▸ (maximalOrder_and_homogeneousComponent_fermatProduct k hd).2.2.2.2

end ConcretePolynomialHypersurfaceHelpers

section FiniteFieldExamples

/-! ### 3. Finite-Field Linear-Product Hypersurfaces and Hashimoto–Shida's Example -/

/-- For any finite field `k`, let `R = k⟦x, y⟧ ⧸ (y ∏_{α ∈ k} (x + α y))`. Then `R` has finite
Auslander index `auslanderIndex R = Fintype.card k + 1` and generalized Loewy length
`gll R = auslanderIndex R + 1 = Fintype.card k + 2`, witnessed by a degree-`2` element `z` with
`maximalIdeal R ^ (Fintype.card k + 2) ≤ Ideal.span {z}`. -/
theorem gll_linearProduct_eq (k : Type u) [Field k] [Fintype k] :
    let f : MvPowerSeries (Fin 2) k :=
      MvPowerSeries.X 1 * ∏ α : k, (MvPowerSeries.X 0 + MvPowerSeries.C α * MvPowerSeries.X 1)
    let R := MvPowerSeries (Fin 2) k ⧸ Ideal.span {f}
    let _ : IsLocalRing R := isLocalRing_linearProduct k
    HasFiniteAuslanderIndex R ∧
      auslanderIndex R = Fintype.card k + 1 ∧
      gll R = auslanderIndex R + 1 ∧
      gll R = Fintype.card k + 2 ∧
      ∃ z : R, z ∈ maximalIdeal R ^ 2 ∧ z ∉ maximalIdeal R ^ 3 ∧
        maximalIdeal R ^ (Fintype.card k + 2) ≤ Ideal.span {z} := by
  let P : MvPolynomial (Fin 2) k :=
    MvPolynomial.X 1 * ∏ α : k, (MvPolynomial.X 0 + MvPolynomial.C α * MvPolynomial.X 1)
  have hf_eq : (P : MvPowerSeries (Fin 2) k) =
      MvPowerSeries.X 1 * ∏ α : k, (MvPowerSeries.X 0 + MvPowerSeries.C α * MvPowerSeries.X 1) := by
    change MvPolynomial.coeToMvPowerSeries.ringHom P = _
    simp only [P, map_mul, map_prod, map_add,
      coeToMvPowerSeries_ringHom_X, coeToMvPowerSeries_ringHom_C]
  intro f R _
  have hf_P : f = (P : MvPowerSeries (Fin 2) k) := hf_eq.symm
  obtain ⟨_, _, hmax, hcomp, _⟩ := maximalOrder_and_homogeneousComponent_linearProduct k
  rw [← hf_P] at hmax hcomp
  have he1 : 1 ≤ Fintype.card k + 1 := by omega
  have he2 : 2 ≤ Fintype.card k + 1 := by
    have : 2 ≤ Fintype.card k := Fintype.one_lt_card
    omega
  let _ : TauCeti.IsIwanagaGorenstein R := isIwanagaGorenstein_hypersurface he1 hmax
  have hdim : ringKrullDim R = 1 := ringKrullDim_hypersurface_eq_one he1 hmax
  have hfin : HasFiniteAuslanderIndex R := hasFiniteAuslanderIndex_hypersurface he1 hmax
  have hidx : auslanderIndex R = Fintype.card k + 1 := auslanderIndex_hypersurface_eq he1 hmax
  have hlt : auslanderIndex R < gll R :=
    auslanderIndex_lt_gll_of_forall_linear_not_isSMulRegular he2 hmax
      (fun α β ↦ by simpa [hf_P] using forall_linear_not_isSMulRegular_linearProduct k α β)
  obtain ⟨g, hg_hom, _, hg_reg⟩ := exists_homogeneous_quad_regular_quotient_linearProduct k
  have hg_reg' : _root_.IsRegular (Ideal.Quotient.mk
      (Ideal.span {MvPowerSeries.homogeneousComponentPolynomial (Fintype.card k + 1) f}) g) := by
    rwa [hcomp]
  obtain ⟨hz_mem, hz_notMem, _, hgr_reg⟩ :=
    isRegular_associatedGraded_of_isHomogeneous_isRegular he1 hmax hg_hom hg_reg'
  let z : R := Ideal.Quotient.mk (Ideal.span {f}) (g : MvPowerSeries (Fin 2) k)
  obtain ⟨_, _, hle⟩ := auslanderIndex_le_gll_and_gll_le_add_sub_one_of_isIwanagaGorenstein
    hdim (by decide : 1 ≤ 2) hz_mem hz_notMem hgr_reg
  have hgll_eq : gll R = auslanderIndex R + 1 := by omega
  have hgll_val : gll R = Fintype.card k + 2 := by omega
  have hnprinc : ¬ (maximalIdeal R ^ (auslanderIndex R + 2 - 1)).IsPrincipal :=
    not_isPrincipal_maximalIdeal_pow_hypersurface he2 hmax (by omega)
  have hpow_le : maximalIdeal R ^ (Fintype.card k + 2) ≤ Ideal.span {z} := by
    have hsp := maximalIdeal_pow_le_span_of_associatedGraded_isRegular
      hdim hfin (by decide : 1 ≤ 2) hz_mem hz_notMem hgr_reg hnprinc
    rwa [hidx, show Fintype.card k + 1 + 2 - 1 = Fintype.card k + 2 by omega] at hsp
  exact ⟨hfin, hidx, hgll_eq, hgll_val, z, hz_mem, hz_notMem, hpow_le⟩

private lemma fermatProduct_zmod2_gll_of_quad_regular {d : ℕ} (hd1 : 1 ≤ d)
    (hreg : _root_.IsRegular (Ideal.Quotient.mk (Ideal.span
      {(MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod 2)) * MvPolynomial.X 1 *
        (MvPolynomial.X 0 ^ d + MvPolynomial.X 1 ^ d)})
      (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 1 ^ 2))) :
    let f : MvPowerSeries (Fin 2) (ZMod 2) :=
      MvPowerSeries.X 0 * MvPowerSeries.X 1 * (MvPowerSeries.X 0 ^ d + MvPowerSeries.X 1 ^ d)
    let R := MvPowerSeries (Fin 2) (ZMod 2) ⧸ Ideal.span {f}
    let _ : IsLocalRing R := isLocalRing_fermatHypersurface (ZMod 2) hd1
    let z : R := Ideal.Quotient.mk (Ideal.span {f})
      (MvPowerSeries.X 0 ^ 2 + MvPowerSeries.X 0 * MvPowerSeries.X 1 + MvPowerSeries.X 1 ^ 2)
    HasFiniteAuslanderIndex R ∧
      auslanderIndex R = d + 2 ∧
      gll R = auslanderIndex R + 1 ∧
      gll R = d + 3 ∧
      maximalIdeal R ^ (d + 3) ≤ Ideal.span {z} := by
  intro f R _ z
  let P : MvPolynomial (Fin 2) (ZMod 2) :=
    MvPolynomial.X 0 * MvPolynomial.X 1 * (MvPolynomial.X 0 ^ d + MvPolynomial.X 1 ^ d)
  have hf_eq : f = (P : MvPowerSeries (Fin 2) (ZMod 2)) := by
    change _ = MvPolynomial.coeToMvPowerSeries.ringHom P
    simp only [f, P, map_mul, map_add, map_pow, coeToMvPowerSeries_ringHom_X]
  obtain ⟨_, _, hmax, hcomp, _⟩ :=
    maximalOrder_and_homogeneousComponent_fermatProduct (ZMod 2) hd1
  rw [← hf_eq] at hmax hcomp
  have he1 : 1 ≤ d + 2 := by omega
  have he2 : 2 ≤ d + 2 := by omega
  let _ : TauCeti.IsIwanagaGorenstein R := isIwanagaGorenstein_hypersurface he1 hmax
  have hdim : ringKrullDim R = 1 := ringKrullDim_hypersurface_eq_one he1 hmax
  have hfin : HasFiniteAuslanderIndex R := hasFiniteAuslanderIndex_hypersurface he1 hmax
  have hidx : auslanderIndex R = d + 2 := auslanderIndex_hypersurface_eq he1 hmax
  have hlt : auslanderIndex R < gll R :=
    auslanderIndex_lt_gll_of_forall_linear_not_isSMulRegular he2 hmax
      (fun α β ↦ forall_linear_not_isSMulRegular_fermatHypersurface_zmod2 hd1 α β)
  let Q : MvPolynomial (Fin 2) (ZMod 2) :=
    MvPolynomial.X 0 ^ 2 + MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 1 ^ 2
  have hQ_hom : Q.IsHomogeneous 2 := by
    refine ((MvPolynomial.isHomogeneous_X_pow (R := ZMod 2) 0 2).add ?_).add
      (MvPolynomial.isHomogeneous_X_pow 1 2)
    simpa using (MvPolynomial.isHomogeneous_X (ZMod 2) (0 : Fin 2)).mul
      (MvPolynomial.isHomogeneous_X (ZMod 2) (1 : Fin 2))
  have hQ_reg : _root_.IsRegular (Ideal.Quotient.mk
      (Ideal.span {MvPowerSeries.homogeneousComponentPolynomial (d + 2) f}) Q) := by
    rw [hcomp]; exact hreg
  obtain ⟨hz_mem, hz_notMem, _, hgr_reg⟩ :=
    isRegular_associatedGraded_of_isHomogeneous_isRegular he1 hmax hQ_hom hQ_reg
  obtain ⟨_, _, hle⟩ := auslanderIndex_le_gll_and_gll_le_add_sub_one_of_isIwanagaGorenstein
    hdim (by decide : 1 ≤ 2) hz_mem hz_notMem hgr_reg
  have hgll_eq : gll R = auslanderIndex R + 1 := by omega
  have hgll_val : gll R = d + 3 := by omega
  have hnprinc : ¬ (maximalIdeal R ^ (auslanderIndex R + 2 - 1)).IsPrincipal :=
    not_isPrincipal_maximalIdeal_pow_hypersurface he2 hmax (by omega)
  have hpow := maximalIdeal_pow_le_span_of_associatedGraded_isRegular
    hdim hfin (by decide : 1 ≤ 2) hz_mem hz_notMem hgr_reg hnprinc
  rw [hidx, show d + 2 + 2 - 1 = d + 3 by omega] at hpow
  have hQ_coe : (Q : MvPowerSeries (Fin 2) (ZMod 2)) =
      MvPowerSeries.X 0 ^ 2 + MvPowerSeries.X 0 * MvPowerSeries.X 1 + MvPowerSeries.X 1 ^ 2 := by
    change MvPolynomial.coeToMvPowerSeries.ringHom Q = _
    simp only [Q, map_add, map_mul, map_pow, coeToMvPowerSeries_ringHom_X]
  let zQ : R := Ideal.Quotient.mk (Ideal.span {f}) (Q : MvPowerSeries (Fin 2) (ZMod 2))
  have hpow' : maximalIdeal R ^ (d + 3) ≤ Ideal.span {zQ} := hpow
  have hzQ : zQ = z := by dsimp only [zQ, z]; rw [hQ_coe]
  rw [hzQ] at hpow'
  exact ⟨hfin, hidx, hgll_eq, hgll_val, hpow'⟩

/-- **Hashimoto–Shida example (`k = 𝔽₂`)**: for `R = 𝔽₂⟦x, y⟧ ⧸ (xy(x + y))`,
`auslanderIndex R = 3`, `gll R = 4`, and `maximalIdeal R ^ 4 ≤ Ideal.span {x^2 + xy + y^2}`. -/
theorem gll_hashimoto_shida_zmod2_eq :
    let f : MvPowerSeries (Fin 2) (ZMod 2) :=
      MvPowerSeries.X 0 * MvPowerSeries.X 1 * (MvPowerSeries.X 0 + MvPowerSeries.X 1)
    let R := MvPowerSeries (Fin 2) (ZMod 2) ⧸ Ideal.span {f}
    let _ : IsLocalRing R := isLocalRing_quotient_span_singleton_of_mem_maximalIdeal
      (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _
        (MvPowerSeries.X_mem_maximalIdeal (ZMod 2) 0)))
    let z : R := Ideal.Quotient.mk (Ideal.span {f})
      (MvPowerSeries.X 0 ^ 2 + MvPowerSeries.X 0 * MvPowerSeries.X 1 + MvPowerSeries.X 1 ^ 2)
    auslanderIndex R = 3 ∧ gll R = 4 ∧ maximalIdeal R ^ 4 ≤ Ideal.span {z} := by
  have hreg := isRegular_quad_quotient_fermatHypersurface_zmod2 (p := 5) (by decide) (by decide)
    0 0 (by omega) (by omega)
  rw [show (2 ^ 0 * 5 ^ 0 : ℕ) = 1 by decide] at hreg
  have hres := fermatProduct_zmod2_gll_of_quad_regular le_rfl hreg
  let f₁ : MvPowerSeries (Fin 2) (ZMod 2) :=
    MvPowerSeries.X 0 * MvPowerSeries.X 1 * (MvPowerSeries.X 0 ^ 1 + MvPowerSeries.X 1 ^ 1)
  intro f R hloc z
  have hf_eq : f₁ = f := by
    change MvPowerSeries.X 0 * MvPowerSeries.X 1 * (MvPowerSeries.X 0 ^ 1 + MvPowerSeries.X 1 ^ 1) =
      MvPowerSeries.X 0 * MvPowerSeries.X 1 * (MvPowerSeries.X 0 + MvPowerSeries.X 1)
    rw [pow_one, pow_one]
  let P : MvPowerSeries (Fin 2) (ZMod 2) → Prop := fun g ↦
    ∀ (hg : IsLocalRing (MvPowerSeries (Fin 2) (ZMod 2) ⧸ Ideal.span {g})),
      let Rg := MvPowerSeries (Fin 2) (ZMod 2) ⧸ Ideal.span {g}
      let _ : IsLocalRing Rg := hg
      let zg : Rg := Ideal.Quotient.mk (Ideal.span {g})
        (MvPowerSeries.X 0 ^ 2 + MvPowerSeries.X 0 * MvPowerSeries.X 1 + MvPowerSeries.X 1 ^ 2)
      auslanderIndex Rg = 3 ∧ gll Rg = 4 ∧ maximalIdeal Rg ^ 4 ≤ Ideal.span {zg}
  have hPf₁ : P f₁ := fun hg ↦ by
    have heq_inst : hg = isLocalRing_fermatHypersurface (ZMod 2) le_rfl := Subsingleton.elim _ _
    subst heq_inst
    exact ⟨hres.2.1, hres.2.2.2.1, hres.2.2.2.2⟩
  exact (hf_eq ▸ hPf₁) hloc

end FiniteFieldExamples

section FermatExamples

/-! ### 4. Fermat-Node Hypersurfaces in Odd Characteristic and over `𝔽₂` -/

/-- Over a field `k` with `ringChar k ≠ 2` and `1 + (-2 : k)^n ≠ 0` (`n ≥ 1`), for
`R = k⟦x, y⟧ ⧸ (xy(x^n + y^n))`, `maximalIdeal R ^ (n + 2) = Ideal.span {x + 2 y} *
maximalIdeal R ^ (n + 1)`, `HasFiniteAuslanderIndex R`, and `gll R = auslanderIndex R = n + 2`. -/
theorem gll_fermatHypersurface_eq {k : Type u} [Field k] {n : ℕ} (hn : 1 ≤ n)
    (hchar2 : ringChar k ≠ 2) (h12 : (1 + (-2 : k) ^ n) ≠ 0) :
    let f : MvPowerSeries (Fin 2) k :=
      MvPowerSeries.X 0 * MvPowerSeries.X 1 * (MvPowerSeries.X 0 ^ n + MvPowerSeries.X 1 ^ n)
    let R := MvPowerSeries (Fin 2) k ⧸ Ideal.span {f}
    let _ : IsLocalRing R := isLocalRing_fermatHypersurface k hn
    let w : R := Ideal.Quotient.mk (Ideal.span {f})
      (MvPowerSeries.X 0 + MvPowerSeries.C 2 * MvPowerSeries.X 1)
    maximalIdeal R ^ (n + 2) = Ideal.span {w} * maximalIdeal R ^ (n + 1) ∧
      HasFiniteAuslanderIndex R ∧
      auslanderIndex R = n + 2 ∧
      gll R = auslanderIndex R ∧
      gll R = n + 2 := by
  let P : MvPolynomial (Fin 2) k :=
    MvPolynomial.X 0 * MvPolynomial.X 1 * (MvPolynomial.X 0 ^ n + MvPolynomial.X 1 ^ n)
  have hf_P : (P : MvPowerSeries (Fin 2) k) =
      MvPowerSeries.X 0 * MvPowerSeries.X 1 * (MvPowerSeries.X 0 ^ n + MvPowerSeries.X 1 ^ n) := by
    change MvPolynomial.coeToMvPowerSeries.ringHom P = _
    simp only [P, map_mul, map_add, map_pow, coeToMvPowerSeries_ringHom_X]
  intro f R _ w
  have hf_eq : f = (P : MvPowerSeries (Fin 2) k) := hf_P.symm
  obtain ⟨_, _, hmax, _, _⟩ := maximalOrder_and_homogeneousComponent_fermatProduct k hn
  rw [← hf_eq] at hmax
  have he1 : 1 ≤ n + 2 := by omega
  let _ : TauCeti.IsIwanagaGorenstein R := isIwanagaGorenstein_hypersurface he1 hmax
  have hdim : ringKrullDim R = 1 := ringKrullDim_hypersurface_eq_one he1 hmax
  have hfin : HasFiniteAuslanderIndex R := hasFiniteAuslanderIndex_hypersurface he1 hmax
  have hidx : auslanderIndex R = n + 2 := auslanderIndex_hypersurface_eq he1 hmax
  have hpow_eq : maximalIdeal R ^ (n + 2) = Ideal.span {w} * maximalIdeal R ^ (n + 1) := by
    have h := maximalIdeal_pow_fermatHypersurface_eq hchar2 h12
    change (maximalIdeal (MvPowerSeries (Fin 2) k)).map (Ideal.Quotient.mk (Ideal.span {f})) ^
        (n + 2) = _ at h
    rwa [← maximalIdeal_hypersurface_eq_map] at h
  have hpow_le : maximalIdeal R ^ (n + 2) ≤ Ideal.span {w} := by
    have h := maximalIdeal_pow_fermatHypersurface_le_span hchar2 h12
    change (maximalIdeal (MvPowerSeries (Fin 2) k)).map (Ideal.Quotient.mk (Ideal.span {f})) ^
        (n + 2) ≤ _ at h
    rwa [← maximalIdeal_hypersurface_eq_map] at h
  have hw_mem : w ∈ maximalIdeal R := by
    dsimp [w]; rw [maximalIdeal_hypersurface_eq_map]
    refine Ideal.mem_map_of_mem _ ((maximalIdeal (MvPowerSeries (Fin 2) k)).add_mem
      (MvPowerSeries.X_mem_maximalIdeal k 0)
      (Ideal.mul_mem_left _ _ (MvPowerSeries.X_mem_maximalIdeal k 1)))
  have hgll_le : gll R ≤ n + 2 :=
    gll_le_of_maximalIdeal_pow_le_span_singleton hdim he1 hw_mem hpow_le
  obtain ⟨_, hidx_le⟩ := hasFiniteAuslanderIndex_and_le_gll_of_isIwanagaGorenstein hdim
  rw [hidx] at hidx_le
  have hgll_val : gll R = n + 2 := le_antisymm hgll_le hidx_le
  exact ⟨hpow_eq, hfin, hidx, by omega, hgll_val⟩

/-- Integer-divisibility formulation of `gll_fermatHypersurface_eq`: over a field `k` with
`ringChar k ≠ 2` and `¬ ((ringChar k : ℤ) ∣ 1 + (-2 : ℤ) ^ n)` (`n ≥ 1`),
`maximalIdeal R ^ (n + 2) = Ideal.span {x + 2 y} * maximalIdeal R ^ (n + 1)` and
`gll R = auslanderIndex R = n + 2`. -/
theorem gll_fermatHypersurface_of_not_ringChar_dvd {k : Type u} [Field k] {n : ℕ} (hn : 1 ≤ n)
    (hchar2 : ringChar k ≠ 2) (hdiv : ¬ ((ringChar k : ℤ) ∣ 1 + (-2 : ℤ) ^ n)) :
    let f : MvPowerSeries (Fin 2) k :=
      MvPowerSeries.X 0 * MvPowerSeries.X 1 * (MvPowerSeries.X 0 ^ n + MvPowerSeries.X 1 ^ n)
    let R := MvPowerSeries (Fin 2) k ⧸ Ideal.span {f}
    let _ : IsLocalRing R := isLocalRing_fermatHypersurface k hn
    let w : R := Ideal.Quotient.mk (Ideal.span {f})
      (MvPowerSeries.X 0 + MvPowerSeries.C 2 * MvPowerSeries.X 1)
    maximalIdeal R ^ (n + 2) = Ideal.span {w} * maximalIdeal R ^ (n + 1) ∧
      HasFiniteAuslanderIndex R ∧
      auslanderIndex R = n + 2 ∧
      gll R = auslanderIndex R ∧
      gll R = n + 2 :=
  gll_fermatHypersurface_eq hn hchar2 ((not_ringChar_dvd_one_add_neg_two_pow_iff k n).mp hdiv)

/-- Over a field `k` of odd prime characteristic `p > 2`, for `n : ℕ` and
`R = k⟦x, y⟧ ⧸ (xy(x^(p^n) + y^(p^n)))`, `maximalIdeal R ^ (p^n + 2) = Ideal.span {x + 2 y} *
maximalIdeal R ^ (p^n + 1)` and `gll R = auslanderIndex R = p^n + 2`. -/
theorem gll_fermatHypersurface_charP_eq {k : Type u} [Field k] {p : ℕ} [CharP k p]
    (hp : 2 < p) (n : ℕ) :
    let f : MvPowerSeries (Fin 2) k :=
      MvPowerSeries.X 0 * MvPowerSeries.X 1 *
        (MvPowerSeries.X 0 ^ (p ^ n) + MvPowerSeries.X 1 ^ (p ^ n))
    let R := MvPowerSeries (Fin 2) k ⧸ Ideal.span {f}
    let _ : IsLocalRing R :=
      isLocalRing_fermatHypersurface k
        (Nat.one_le_pow n p ((CharP.char_is_prime_or_zero k p).resolve_right (by omega)).pos)
    let w : R := Ideal.Quotient.mk (Ideal.span {f})
      (MvPowerSeries.X 0 + MvPowerSeries.C 2 * MvPowerSeries.X 1)
    maximalIdeal R ^ (p ^ n + 2) = Ideal.span {w} * maximalIdeal R ^ (p ^ n + 1) ∧
      HasFiniteAuslanderIndex R ∧
      auslanderIndex R = p ^ n + 2 ∧
      gll R = auslanderIndex R ∧
      gll R = p ^ n + 2 := by
  have hp_prime : p.Prime := (CharP.char_is_prime_or_zero k p).resolve_right (by omega)
  have hpn1 : 1 ≤ p ^ n := Nat.one_le_pow n p hp_prime.pos
  obtain ⟨hchar2, h12⟩ := ringChar_ne_two_and_one_add_neg_two_pow_prime_pow_ne_zero (k := k) hp n
  exact gll_fermatHypersurface_eq hpn1 hchar2 h12

/-- Over `𝔽₂` (`ZMod 2`), for a prime `p > 3` and `m, n : ℕ`, suppose `2` is a
primitive root modulo `p` when `m = 1` and modulo `p^2` when `2 ≤ m`. Then for
`R = 𝔽₂⟦x, y⟧ ⧸ (xy(x^{2^n p^m} + y^{2^n p^m}))`, `HasFiniteAuslanderIndex R`,
`auslanderIndex R = 2^n p^m + 2`, `gll R = auslanderIndex R + 1 = 2^n p^m + 3`, and
`maximalIdeal R ^ (2^n p^m + 3) ≤ Ideal.span {x^2 + xy + y^2}`. -/
theorem gll_fermatHypersurface_zmod2_eq {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (m n : ℕ)
    (hm1 : m = 1 → IsPrimitiveRootMod 2 p) (hm2 : 2 ≤ m → IsPrimitiveRootMod 2 (p ^ 2)) :
    let d : ℕ := 2 ^ n * p ^ m
    let f : MvPowerSeries (Fin 2) (ZMod 2) :=
      MvPowerSeries.X 0 * MvPowerSeries.X 1 * (MvPowerSeries.X 0 ^ d + MvPowerSeries.X 1 ^ d)
    let R := MvPowerSeries (Fin 2) (ZMod 2) ⧸ Ideal.span {f}
    let _ : IsLocalRing R := isLocalRing_fermatHypersurface (ZMod 2)
      (Nat.mul_pos (Nat.one_le_pow n 2 (by decide)) (Nat.one_le_pow m p hp.pos))
    let z : R := Ideal.Quotient.mk (Ideal.span {f})
      (MvPowerSeries.X 0 ^ 2 + MvPowerSeries.X 0 * MvPowerSeries.X 1 + MvPowerSeries.X 1 ^ 2)
    HasFiniteAuslanderIndex R ∧
      auslanderIndex R = d + 2 ∧
      gll R = auslanderIndex R + 1 ∧
      gll R = d + 3 ∧
      maximalIdeal R ^ (d + 3) ≤ Ideal.span {z} :=
  fermatProduct_zmod2_gll_of_quad_regular
    (Nat.mul_pos (Nat.one_le_pow n 2 (by decide)) (Nat.one_le_pow m p hp.pos))
    (isRegular_quad_quotient_fermatHypersurface_zmod2 hp hp3 m n hm1 hm2)

/-- Specialization of `gll_fermatHypersurface_zmod2_eq` when `2` is a primitive root modulo `p^2`
(`p > 3` prime), valid for all `m, n : ℕ`. -/
theorem gll_fermatHypersurface_zmod2_of_isPrimitiveRootMod_sq {p : ℕ} (hp : p.Prime)
    (hp3 : 3 < p) (hprim : IsPrimitiveRootMod 2 (p ^ 2)) (m n : ℕ) :
    let d : ℕ := 2 ^ n * p ^ m
    let f : MvPowerSeries (Fin 2) (ZMod 2) :=
      MvPowerSeries.X 0 * MvPowerSeries.X 1 * (MvPowerSeries.X 0 ^ d + MvPowerSeries.X 1 ^ d)
    let R := MvPowerSeries (Fin 2) (ZMod 2) ⧸ Ideal.span {f}
    let _ : IsLocalRing R := isLocalRing_fermatHypersurface (ZMod 2)
      (Nat.mul_pos (Nat.one_le_pow n 2 (by decide)) (Nat.one_le_pow m p hp.pos))
    let z : R := Ideal.Quotient.mk (Ideal.span {f})
      (MvPowerSeries.X 0 ^ 2 + MvPowerSeries.X 0 * MvPowerSeries.X 1 + MvPowerSeries.X 1 ^ 2)
    HasFiniteAuslanderIndex R ∧ auslanderIndex R = d + 2 ∧
      gll R = auslanderIndex R + 1 ∧ gll R = d + 3 ∧
      maximalIdeal R ^ (d + 3) ≤ Ideal.span {z} := by
  have h21 : IsPrimitiveRootMod 2 (p ^ 2) ↔
      IsPrimitiveRootMod 2 p ∧ (2 : ZMod (p ^ 2)) ^ (p - 1) ≠ 1 :=
    (primitiveRootMod_prime_pow_tfae hp (by omega) 2).out 2 1
  exact gll_fermatHypersurface_zmod2_eq hp hp3 m n (fun _ ↦ (h21.mp hprim).1) (fun _ ↦ hprim)

/-- Specialization of `gll_fermatHypersurface_zmod2_eq` for `m = 1` assuming only that `2` is a
primitive root modulo `p` (`p > 3` prime). -/
theorem gll_fermatHypersurface_zmod2_pow_one_of_isPrimitiveRootMod {p : ℕ} (hp : p.Prime)
    (hp3 : 3 < p) (hprim : IsPrimitiveRootMod 2 p) (n : ℕ) :
    let d : ℕ := 2 ^ n * p
    let f : MvPowerSeries (Fin 2) (ZMod 2) :=
      MvPowerSeries.X 0 * MvPowerSeries.X 1 * (MvPowerSeries.X 0 ^ d + MvPowerSeries.X 1 ^ d)
    let R := MvPowerSeries (Fin 2) (ZMod 2) ⧸ Ideal.span {f}
    let _ : IsLocalRing R :=
      isLocalRing_fermatHypersurface (ZMod 2) (Nat.mul_pos (Nat.one_le_pow n 2 (by decide)) hp.pos)
    let z : R := Ideal.Quotient.mk (Ideal.span {f})
      (MvPowerSeries.X 0 ^ 2 + MvPowerSeries.X 0 * MvPowerSeries.X 1 + MvPowerSeries.X 1 ^ 2)
    HasFiniteAuslanderIndex R ∧ auslanderIndex R = d + 2 ∧
      gll R = auslanderIndex R + 1 ∧ gll R = d + 3 ∧
      maximalIdeal R ^ (d + 3) ≤ Ideal.span {z} :=
  fermatProduct_zmod2_gll_of_quad_regular
    (Nat.mul_pos (Nat.one_le_pow n 2 (by decide)) hp.pos)
    (isRegular_quad_quotient_pow_one_of_isPrimitiveRootMod hp hp3 hprim n)

/-- Concrete example: `2` is a primitive root modulo `5^2 = 25`, so
for all `m, n : ℕ`, `R = 𝔽₂⟦x, y⟧ ⧸ (xy(x^{2^n 5^m} + y^{2^n 5^m}))` has
`auslanderIndex R = 2^n 5^m + 2`, `gll R = 2^n 5^m + 3`, and
`maximalIdeal R ^ (2^n 5^m + 3) ≤ Ideal.span {x^2 + xy + y^2}`. -/
theorem gll_fermatHypersurface_zmod2_five (m n : ℕ) :
    let d : ℕ := 2 ^ n * 5 ^ m
    let f : MvPowerSeries (Fin 2) (ZMod 2) :=
      MvPowerSeries.X 0 * MvPowerSeries.X 1 * (MvPowerSeries.X 0 ^ d + MvPowerSeries.X 1 ^ d)
    let R := MvPowerSeries (Fin 2) (ZMod 2) ⧸ Ideal.span {f}
    let _ : IsLocalRing R := isLocalRing_fermatHypersurface (ZMod 2)
      (Nat.mul_pos (Nat.one_le_pow n 2 (by decide)) (Nat.one_le_pow m 5 (by decide)))
    let z : R := Ideal.Quotient.mk (Ideal.span {f})
      (MvPowerSeries.X 0 ^ 2 + MvPowerSeries.X 0 * MvPowerSeries.X 1 + MvPowerSeries.X 1 ^ 2)
    auslanderIndex R = d + 2 ∧ gll R = d + 3 ∧ maximalIdeal R ^ (d + 3) ≤ Ideal.span {z} := by
  have hprim : IsPrimitiveRootMod 2 (5 ^ 2) := by
    have h5 : IsPrimitiveRootMod 2 5 := by
      rw [isPrimitiveRootMod_def]
      refine ⟨by decide, (ZMod.isUnit_iff_coprime 2 5).mpr (by decide), ?_⟩
      rw [show Nat.totient 5 = 4 by decide, orderOf_eq_iff (by decide)]
      refine ⟨by decide, fun m hm4 hm0 ↦ ?_⟩; interval_cases m <;> decide
    have h2 : (2 : ZMod 25) ^ 4 ≠ 1 := by decide
    have htfae := primitiveRootMod_prime_pow_tfae (by decide : Nat.Prime 5) (by decide) 2
    have h25 : IsPrimitiveRootMod 2 5 ∧ (2 : ZMod (5 ^ 2)) ^ (5 - 1) ≠ 1 := ⟨h5, by simpa using h2⟩
    exact (htfae.out 1 2).mp h25
  obtain ⟨_, hidx, _, hgll, hpow⟩ :=
    gll_fermatHypersurface_zmod2_of_isPrimitiveRootMod_sq (by decide : Nat.Prime 5) (by decide)
      hprim m n
  exact ⟨hidx, hgll, hpow⟩

end FermatExamples

end Papers.arxiv_2308_14932
