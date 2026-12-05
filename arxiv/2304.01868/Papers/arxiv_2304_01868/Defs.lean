module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Przemysław Berk, Frank Trujillo, "On the
   ergodicity of infinite antisymmetric extensions of symmetric IETs", arXiv:2304.01868,
   https://arxiv.org/abs/2304.01868v1, DOI: https://doi.org/10.4171/jems/1635. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Ergodic.EssentialValues
public import PaperLib.Dynamics.Teichmuller.RauzyVeech.RauzyErgodic
public import PaperLib.Dynamics.Teichmuller.RauzyVeech.Towers
public import PaperLib.Dynamics.Teichmuller.VeechCriterion

/-!
# Core Definitions for Antisymmetric Skew-Product Extensions of Symmetric IETs

Formalizes the shared definitions and basic algebraic and measure-theoretic API for
Przemysław Berk and Frank Trujillo, *"On the ergodicity of infinite antisymmetric extensions of
symmetric IETs"* (`arXiv:2304.01868v1`, *J. Eur. Math. Soc.*, 2025), under standard Lean axioms:

1. **Symmetric combinatorial permutations (`IsSymmetricPermPair`, `stdSymmPerm`)**:
   Symmetric permutation pairs $\pi = (\pi_0, \pi_1)$ satisfying $\pi_1(\pi_0^{-1}(k)) = d + 1 - k$
   (encoded on $0$-indexed `Fin (Fintype.card 𝒜)` as `π.bot α = Fin.rev (π.top α)`), symmetry under
   `PermPair.swap`, automatic irreducibility for `2 ≤ Fintype.card 𝒜`, and the standard symmetric
   permutation on `Fin d`.
2. **Invertible IET maps on `ℝ` and `[0, 1)` (`ietRealPerm`, `unitIntervalMeasure`, `unitIETMap`,
   `unitIETMeasurableEquiv`)**:
   Two-sided permutation `ietRealPerm π hℓ : Equiv.Perm ℝ` realizing `T^n` ($n \in \mathbb{Z}$) on
   `ℝ`, the canonical Lebesgue probability measure `unitIntervalMeasure` on `Set.Ico (0 : ℝ) 1`, and
   the unit-interval restriction `unitIETMap` / `unitIETMeasurableEquiv` preserving
   `unitIntervalMeasure` when `ietTotalLength ℓ = 1`.
3. **Interval involutions, odd cocycles, and the antisymmetric cocycle (`intervalInvolution`,
   `unitInvolution`, `IsOddCocycle`, `antisymCocycle`, `antisymCocycleUnit`)**:
   Reflections $\mathcal{I}_L(x) = L - x$ and $\mathcal{I}(x) = 1 - x$, odd cocycles on `(0, 1)`,
   and the antisymmetric cocycle $f = \chi_{(0, 1/2)} - \chi_{(1/2, 1)} : [0, 1) \to \mathbb{Z}$.
4. **Subinterval centers, minimum tower heights, and simplex target neighborhoods (`ietCenter`,
   `rvCenter`, `minTowerHeight`, `openBoxOdd`, `simplexSetOdd`, `openBoxEven`, `simplexSetEven`)**:
   Centers $c_\alpha$ and $c_\alpha^n$ of exchanged subintervals, minimum tower height
   $q_n = \min_{\alpha \in \mathcal{A}} h_\alpha^n$, and the open-box simplex neighborhoods
   $A \subseteq \Lambda^{\mathcal{A}}$ for odd $d \ge 3$ and even $d \ge 4$, together with
   positivity of their simplex Lebesgue measure.

## Main declarations

- `Papers.arxiv_2304_01868.IsSymmetricPermPair`,
  `Papers.arxiv_2304_01868.IsSymmetricPermPair.isIrreduciblePermPair`,
  `Papers.arxiv_2304_01868.stdSymmPerm`.
- `Papers.arxiv_2304_01868.unitIntervalMeasure`, `Papers.arxiv_2304_01868.ietRealPerm`,
  `Papers.arxiv_2304_01868.unitIETMap`, `Papers.arxiv_2304_01868.unitIETMeasurableEquiv`,
  `Papers.arxiv_2304_01868.measurePreserving_unitIETMap`.
- `Papers.arxiv_2304_01868.intervalInvolution`, `Papers.arxiv_2304_01868.unitInvolution`,
  `Papers.arxiv_2304_01868.IsOddCocycle`, `Papers.arxiv_2304_01868.antisymCocycle`,
  `Papers.arxiv_2304_01868.antisymCocycleUnit`,
  `Papers.arxiv_2304_01868.integral_antisymCocycleUnit_eq_zero`.
- `Papers.arxiv_2304_01868.ietCenter`, `Papers.arxiv_2304_01868.rvCenter`,
  `Papers.arxiv_2304_01868.minTowerHeight`, `Papers.arxiv_2304_01868.simplexSetOdd`,
  `Papers.arxiv_2304_01868.simplexSetEven`,
  `Papers.arxiv_2304_01868.rvSimplexLebesgue_simplexSetOdd_pos`,
  `Papers.arxiv_2304_01868.rvSimplexLebesgue_simplexSetEven_pos`.

## Source correspondence

- `one-half_v6_essential_one.tex` (`arXiv:2304.01868v1`):
  - Equation `\label{eq:IET_skewproduct}` (Section 1): `antisymCocycle`, `antisymCocycleUnit`,
    `unitIntervalMeasure`, `unitIETMap`.
  - Section 3 (`\label{sc:IETs}`, lines 332–342): `IsSymmetricPermPair`, `stdSymmPerm`,
    `IsSymmetricPermPair.isIrreduciblePermPair`.
  - Section 5 (`\label{sec: symmetricinv}`, lines 487–524):
    `intervalInvolution`, `unitInvolution`, `ietRealPerm`, `IsOddCocycle`,
    `isOddCocycle_antisymCocycle`.
  - Section 6 (`\label{sc:centers}`, line 574): `ietCenter`, `rvCenter`.
  - Section 7:
    `simplexSetOdd`, `simplexSetEven`, `minTowerHeight`,
    `rvSimplexLebesgue_simplexSetOdd_pos`, `rvSimplexLebesgue_simplexSetEven_pos`.

## Formalization notes

None in this module (see `## Formalization Notes` in `Papers/arxiv_2304_01868/README.md` for
statement discrepancies and proof adjustments in downstream modules).
-/

public section

namespace Papers.arxiv_2304_01868

open Dynamics Filter Function MeasureTheory Set
open scoped ENNReal Matrix Pointwise Topology

/-! ### 1. Symmetric Combinatorial Permutations -/

section SymmetricPerm

variable {𝒜 : Type*} [Fintype 𝒜]

/-- A combinatorial permutation pair `π : PermPair 𝒜` is *symmetric* if it reverses the order of
exchanged intervals: in $0$-indexed coordinates `Fin (Fintype.card 𝒜)`,
`π.bot α = Fin.rev (π.top α)` for every `α : 𝒜` (equivalent to $\pi_1(\pi_0^{-1}(k)) = d + 1 - k$
for $1 \le k \le d$ in $1$-indexed coordinates). -/
def IsSymmetricPermPair (π : PermPair 𝒜) : Prop :=
  ∀ α : 𝒜, π.bot α = Fin.rev (π.top α)

lemma isSymmetricPermPair_def (π : PermPair 𝒜) :
    IsSymmetricPermPair π = ∀ α : 𝒜, π.bot α = Fin.rev (π.top α) := by
  rfl

lemma isSymmetricPermPair_iff {π : PermPair 𝒜} :
    IsSymmetricPermPair π ↔ ∀ α : 𝒜, π.bot α = Fin.rev (π.top α) := by
  rfl

theorem IsSymmetricPermPair.bot_apply {π : PermPair 𝒜} (hπ : IsSymmetricPermPair π) (α : 𝒜) :
    π.bot α = Fin.rev (π.top α) :=
  hπ α

theorem IsSymmetricPermPair.top_apply {π : PermPair 𝒜} (hπ : IsSymmetricPermPair π) (α : 𝒜) :
    π.top α = Fin.rev (π.bot α) := by
  rw [hπ α, Fin.rev_rev]

theorem IsSymmetricPermPair.bot_top_symm {π : PermPair 𝒜} (hπ : IsSymmetricPermPair π)
    (i : Fin (Fintype.card 𝒜)) :
    π.bot (π.top.symm i) = Fin.rev i := by
  rw [hπ (π.top.symm i), Equiv.apply_symm_apply]

theorem IsSymmetricPermPair.top_bot_symm {π : PermPair 𝒜} (hπ : IsSymmetricPermPair π)
    (i : Fin (Fintype.card 𝒜)) :
    π.top (π.bot.symm i) = Fin.rev i := by
  rw [hπ.top_apply (π.bot.symm i), Equiv.apply_symm_apply]

theorem IsSymmetricPermPair.add_val_eq {π : PermPair 𝒜} (hπ : IsSymmetricPermPair π) (α : 𝒜) :
    (π.top α : ℕ) + (π.bot α : ℕ) + 1 = Fintype.card 𝒜 := by
  rw [hπ α, Fin.val_rev]
  have hlt : (π.top α : ℕ) < Fintype.card 𝒜 := (π.top α).isLt
  omega

theorem isSymmetricPermPair_iff_add_val {π : PermPair 𝒜} :
    IsSymmetricPermPair π ↔ ∀ α : 𝒜, (π.top α : ℕ) + (π.bot α : ℕ) + 1 = Fintype.card 𝒜 := by
  refine ⟨fun hπ α ↦ hπ.add_val_eq α, fun h α ↦ Fin.ext ?_⟩
  have hα := h α
  rw [Fin.val_rev]
  omega

@[simp, grind =]
theorem isSymmetricPermPair_swap_iff {π : PermPair 𝒜} :
    IsSymmetricPermPair π.swap ↔ IsSymmetricPermPair π := by
  simp only [isSymmetricPermPair_iff, PermPair.swap_bot, PermPair.swap_top]
  exact ⟨fun h α ↦ by rw [h α, Fin.rev_rev], fun h α ↦ by rw [h α, Fin.rev_rev]⟩

theorem IsSymmetricPermPair.swap {π : PermPair 𝒜} (hπ : IsSymmetricPermPair π) :
    IsSymmetricPermPair π.swap :=
  isSymmetricPermPair_swap_iff.mpr hπ

theorem IsSymmetricPermPair.coe_bot_topRightLabel [Nonempty 𝒜] {π : PermPair 𝒜}
    (hπ : IsSymmetricPermPair π) :
    (π.bot (topRightLabel π) : ℕ) = 0 := by
  have hsum := hπ.add_val_eq (topRightLabel π)
  rw [coe_top_topRightLabel] at hsum
  have hpos : 0 < Fintype.card 𝒜 := Fintype.card_pos
  omega

theorem IsSymmetricPermPair.coe_top_botRightLabel [Nonempty 𝒜] {π : PermPair 𝒜}
    (hπ : IsSymmetricPermPair π) :
    (π.top (botRightLabel π) : ℕ) = 0 := by
  have hsum := hπ.add_val_eq (botRightLabel π)
  rw [coe_bot_botRightLabel] at hsum
  have hpos : 0 < Fintype.card 𝒜 := Fintype.card_pos
  omega

/-- Every symmetric permutation pair on an alphabet of size `d ≥ 2` is irreducible. -/
theorem IsSymmetricPermPair.isIrreduciblePermPair {π : PermPair 𝒜}
    (hπ : IsSymmetricPermPair π) (hd : 2 ≤ Fintype.card 𝒜) :
    IsIrreduciblePermPair π := by
  have : Nonempty 𝒜 := Fintype.card_pos_iff.mp (by omega)
  rw [isIrreduciblePermPair_iff]
  intro k hk1 hkd heq
  let α₀ : 𝒜 := π.top.symm ⟨0, by omega⟩
  have htop : (π.top α₀ : ℕ) < k := by
    simp only [α₀, Equiv.apply_symm_apply]
    omega
  have hbot : α₀ ∈ {α : 𝒜 | (π.bot α : ℕ) < k} := heq ▸ htop
  have hbot_val : (π.bot α₀ : ℕ) = Fintype.card 𝒜 - 1 := by
    simp [α₀, hπ.bot_top_symm, Fin.val_rev]
  simp only [mem_ofPred_eq, hbot_val] at hbot
  omega

/-- The standard symmetric permutation pair on `Fin d` (`top = id`, `bot = Fin.revPerm`,
conjugated by `Fintype.card (Fin d) = d`). -/
def stdSymmPerm (d : ℕ) : PermPair (Fin d) where
  top := finCongr (Fintype.card_fin d).symm
  bot := Fin.revPerm.trans (finCongr (Fintype.card_fin d).symm)

lemma stdSymmPerm_def (d : ℕ) :
    stdSymmPerm d = ⟨finCongr (Fintype.card_fin d).symm,
      Fin.revPerm.trans (finCongr (Fintype.card_fin d).symm)⟩ := by
  rfl

@[simp, grind =]
lemma stdSymmPerm_top (d : ℕ) :
    (stdSymmPerm d).top = finCongr (Fintype.card_fin d).symm := by
  rfl

@[simp, grind =]
lemma stdSymmPerm_bot (d : ℕ) :
    (stdSymmPerm d).bot = Fin.revPerm.trans (finCongr (Fintype.card_fin d).symm) := by
  rfl

lemma coe_stdSymmPerm_top (d : ℕ) (α : Fin d) :
    ((stdSymmPerm d).top α : ℕ) = α := by
  simp [stdSymmPerm_top]

lemma coe_stdSymmPerm_bot (d : ℕ) (α : Fin d) :
    ((stdSymmPerm d).bot α : ℕ) = d - 1 - α := by
  simp [stdSymmPerm_bot, Fin.val_rev]
  omega

theorem isSymmetricPermPair_stdSymmPerm (d : ℕ) : IsSymmetricPermPair (stdSymmPerm d) := by
  rw [isSymmetricPermPair_iff_add_val]
  intro α
  simp only [coe_stdSymmPerm_top, coe_stdSymmPerm_bot, Fintype.card_fin]
  have hlt : (α : ℕ) < d := α.isLt
  omega

end SymmetricPerm

/-! ### 2. Unit Interval Lebesgue Measure and Invertible IET Permutations -/

section IETPermutations

/-- Canonical Lebesgue probability measure on the half-open unit interval
`Set.Ico (0 : ℝ) 1 = [0, 1)`, obtained by pulling back `volume : Measure ℝ` along `Subtype.val`. -/
noncomputable def unitIntervalMeasure : Measure (Ico (0 : ℝ) 1) :=
  volume.comap Subtype.val

lemma unitIntervalMeasure_def :
    unitIntervalMeasure = volume.comap (Subtype.val : Ico (0 : ℝ) 1 → ℝ) := by
  rfl

theorem measurableEmbedding_coe_Ico_unit :
    MeasurableEmbedding ((↑) : Ico (0 : ℝ) 1 → ℝ) where
  injective := Subtype.val_injective
  measurable := measurable_subtype_coe
  measurableSet_image' _ := measurableSet_Ico.subtype_image

@[simp, grind =]
theorem unitIntervalMeasure_apply {s : Set (Ico (0 : ℝ) 1)} :
    unitIntervalMeasure s = volume (Subtype.val '' s) := by
  rw [unitIntervalMeasure_def]
  exact measurableEmbedding_coe_Ico_unit.comap_apply ..

/-- `unitIntervalMeasure` is a Borel probability measure on `Set.Ico (0 : ℝ) 1`. -/
scoped instance instIsProbabilityMeasureUnitIntervalMeasure :
    IsProbabilityMeasure unitIntervalMeasure where
  measure_univ := by
    rw [unitIntervalMeasure_apply, Subtype.coe_image_univ, Real.volume_Ico, sub_zero,
      ENNReal.ofReal_one]

/-- `unitIntervalMeasure` has no atoms (`NullSingletonClass`). -/
scoped instance instNullSingletonClassUnitIntervalMeasure :
    NullSingletonClass unitIntervalMeasure where
  measure_singleton x := by
    rw [unitIntervalMeasure_apply, image_singleton, Real.volume_singleton]

/-- `unitIntervalMeasure` is atomless (`IsAtomless`). -/
scoped instance instIsAtomlessUnitIntervalMeasure :
    IsAtomless unitIntervalMeasure := by
  rw [isAtomless_iff]
  intro A hA hA_pos
  rw [unitIntervalMeasure_apply] at hA_pos
  have hAm : MeasurableSet (Subtype.val '' A) :=
    measurableEmbedding_coe_Ico_unit.measurableSet_image.mpr hA
  obtain ⟨B, hBm, hBA, hB_pos, hB_lt⟩ := IsAtomless.exists_lt_lt hAm hA_pos
  refine ⟨Subtype.val ⁻¹' B, measurable_subtype_coe hBm, fun x hx ↦ ?_, ?_, ?_⟩
  · obtain ⟨y, hyA, hyx⟩ := hBA hx
    rwa [Subtype.ext hyx] at hyA
  · have himg : Subtype.val '' ((Subtype.val : Ico (0 : ℝ) 1 → ℝ) ⁻¹' B) = B := by
      ext z
      refine ⟨fun ⟨x, hx, hxz⟩ ↦ hxz ▸ hx, fun hz ↦ ?_⟩
      obtain ⟨x, _, rfl⟩ := hBA hz
      exact ⟨x, hz, rfl⟩
    rwa [unitIntervalMeasure_apply, himg]
  · have himg : Subtype.val '' ((Subtype.val : Ico (0 : ℝ) 1 → ℝ) ⁻¹' B) = B := by
      ext z
      refine ⟨fun ⟨x, hx, hxz⟩ ↦ hxz ▸ hx, fun hz ↦ ?_⟩
      obtain ⟨x, _, rfl⟩ := hBA hz
      exact ⟨x, hz, rfl⟩
    rwa [unitIntervalMeasure_apply, unitIntervalMeasure_apply, himg]

theorem measurePreserving_coe_Ico_unit :
    MeasurePreserving ((↑) : Ico (0 : ℝ) 1 → ℝ)
      unitIntervalMeasure (volume.restrict (Ico (0 : ℝ) 1)) := by
  rw [unitIntervalMeasure_def]
  exact measurePreserving_subtype_coe measurableSet_Ico

variable {𝒜 : Type*} [Fintype 𝒜]

/-- The ambient bijection `Equiv.Perm ℝ` induced by `ietMap π ℓ` when `∀ α, 0 ≤ ℓ α`, with inverse
`ietMap π.swap ℓ` (acting as the identity outside `ietInterval ℓ`). -/
noncomputable def ietRealPerm (π : PermPair 𝒜) {ℓ : 𝒜 → ℝ} (hℓ : ∀ α, 0 ≤ ℓ α) : Equiv.Perm ℝ where
  toFun := ietMap π ℓ
  invFun := ietMap π.swap ℓ
  left_inv := ietMap_swap_ietMap π hℓ
  right_inv := ietMap_ietMap_swap π hℓ

lemma ietRealPerm_def (π : PermPair 𝒜) {ℓ : 𝒜 → ℝ} (hℓ : ∀ α, 0 ≤ ℓ α) :
    (ietRealPerm π hℓ : ℝ → ℝ) = ietMap π ℓ := by
  rfl

@[simp, grind =]
lemma ietRealPerm_apply (π : PermPair 𝒜) {ℓ : 𝒜 → ℝ} (hℓ : ∀ α, 0 ≤ ℓ α) (x : ℝ) :
    ietRealPerm π hℓ x = ietMap π ℓ x := by
  rfl

@[simp, grind =]
lemma ietRealPerm_symm (π : PermPair 𝒜) {ℓ : 𝒜 → ℝ} (hℓ : ∀ α, 0 ≤ ℓ α) :
    (ietRealPerm π hℓ).symm = ietRealPerm π.swap hℓ := by
  ext x
  rfl

lemma ietRealPerm_zpow_natCast (π : PermPair 𝒜) {ℓ : 𝒜 → ℝ} (hℓ : ∀ α, 0 ≤ ℓ α) (n : ℕ) (x : ℝ) :
    (ietRealPerm π hℓ ^ (n : ℤ)) x = (ietMap π ℓ)^[n] x := by
  rw [zpow_natCast, Equiv.Perm.coe_pow]
  rfl

lemma ietRealPerm_zpow_neg_natCast (π : PermPair 𝒜) {ℓ : 𝒜 → ℝ} (hℓ : ∀ α, 0 ≤ ℓ α)
    (n : ℕ) (x : ℝ) :
    (ietRealPerm π hℓ ^ (-(n : ℤ))) x = (ietMap π.swap ℓ)^[n] x := by
  rw [zpow_neg, zpow_natCast, ← inv_pow, Equiv.Perm.inv_def, ietRealPerm_symm, Equiv.Perm.coe_pow]
  rfl

theorem ietMap_mem_Ico_unit (π : PermPair 𝒜) {ℓ : 𝒜 → ℝ} (hℓ0 : ∀ α, 0 ≤ ℓ α)
    (hℓ1 : ietTotalLength ℓ = 1) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    ietMap π ℓ x ∈ Ico (0 : ℝ) 1 := by
  have hmem : x ∈ ietInterval ℓ := by rwa [ietInterval_def, hℓ1]
  have himg := (bijOn_ietMap π hℓ0).mapsTo hmem
  rwa [ietInterval_def, hℓ1] at himg

/-- Restriction of a normalized interval exchange transformation (`ietTotalLength ℓ = 1`) to the
canonical unit interval `Set.Ico (0 : ℝ) 1 = [0, 1)`. -/
noncomputable def unitIETMap (π : PermPair 𝒜) {ℓ : 𝒜 → ℝ} (hℓ0 : ∀ α, 0 ≤ ℓ α)
    (hℓ1 : ietTotalLength ℓ = 1) (x : Ico (0 : ℝ) 1) : Ico (0 : ℝ) 1 :=
  ⟨ietMap π ℓ x.1, ietMap_mem_Ico_unit π hℓ0 hℓ1 x.2⟩

lemma unitIETMap_def (π : PermPair 𝒜) {ℓ : 𝒜 → ℝ} (hℓ0 : ∀ α, 0 ≤ ℓ α)
    (hℓ1 : ietTotalLength ℓ = 1) (x : Ico (0 : ℝ) 1) :
    unitIETMap π hℓ0 hℓ1 x = ⟨ietMap π ℓ x.1, ietMap_mem_Ico_unit π hℓ0 hℓ1 x.2⟩ := by
  rfl

@[simp, grind =]
lemma coe_unitIETMap (π : PermPair 𝒜) {ℓ : 𝒜 → ℝ} (hℓ0 : ∀ α, 0 ≤ ℓ α)
    (hℓ1 : ietTotalLength ℓ = 1) (x : Ico (0 : ℝ) 1) :
    (unitIETMap π hℓ0 hℓ1 x : ℝ) = ietMap π ℓ x.1 := by
  rfl

@[simp, grind =]
lemma coe_unitIETMap_iterate (π : PermPair 𝒜) {ℓ : 𝒜 → ℝ} (hℓ0 : ∀ α, 0 ≤ ℓ α)
    (hℓ1 : ietTotalLength ℓ = 1) (n : ℕ) (x : Ico (0 : ℝ) 1) :
    ((unitIETMap π hℓ0 hℓ1)^[n] x : ℝ) = (ietMap π ℓ)^[n] x.1 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply', coe_unitIETMap, ih, iterate_succ_apply']

/-- Measurable automorphism of `Set.Ico (0 : ℝ) 1` induced by a normalized interval exchange
transformation (`ietTotalLength ℓ = 1`). -/
noncomputable def unitIETMeasurableEquiv (π : PermPair 𝒜) {ℓ : 𝒜 → ℝ} (hℓ0 : ∀ α, 0 ≤ ℓ α)
    (hℓ1 : ietTotalLength ℓ = 1) : Ico (0 : ℝ) 1 ≃ᵐ Ico (0 : ℝ) 1 where
  toFun := unitIETMap π hℓ0 hℓ1
  invFun := unitIETMap π.swap hℓ0 hℓ1
  left_inv x := Subtype.ext (ietMap_swap_ietMap π hℓ0 x.1)
  right_inv x := Subtype.ext (ietMap_ietMap_swap π hℓ0 x.1)
  measurable_toFun := ((measurable_ietMap π hℓ0).comp measurable_subtype_coe).subtype_mk
  measurable_invFun := ((measurable_ietMap π.swap hℓ0).comp measurable_subtype_coe).subtype_mk

lemma unitIETMeasurableEquiv_def (π : PermPair 𝒜) {ℓ : 𝒜 → ℝ} (hℓ0 : ∀ α, 0 ≤ ℓ α)
    (hℓ1 : ietTotalLength ℓ = 1) :
    (unitIETMeasurableEquiv π hℓ0 hℓ1 : Ico (0 : ℝ) 1 → Ico (0 : ℝ) 1) =
      unitIETMap π hℓ0 hℓ1 := by
  rfl

@[simp, grind =]
lemma unitIETMeasurableEquiv_apply (π : PermPair 𝒜) {ℓ : 𝒜 → ℝ} (hℓ0 : ∀ α, 0 ≤ ℓ α)
    (hℓ1 : ietTotalLength ℓ = 1) (x : Ico (0 : ℝ) 1) :
    unitIETMeasurableEquiv π hℓ0 hℓ1 x = unitIETMap π hℓ0 hℓ1 x := by
  rfl

@[simp, grind =]
lemma unitIETMeasurableEquiv_symm (π : PermPair 𝒜) {ℓ : 𝒜 → ℝ} (hℓ0 : ∀ α, 0 ≤ ℓ α)
    (hℓ1 : ietTotalLength ℓ = 1) :
    (unitIETMeasurableEquiv π hℓ0 hℓ1).symm = unitIETMeasurableEquiv π.swap hℓ0 hℓ1 := by
  ext x
  rfl

@[simp, grind =]
lemma coe_unitIETMeasurableEquiv_zpow (π : PermPair 𝒜) {ℓ : 𝒜 → ℝ} (hℓ0 : ∀ α, 0 ≤ ℓ α)
    (hℓ1 : ietTotalLength ℓ = 1) (n : ℤ) (x : Ico (0 : ℝ) 1) :
    (((unitIETMeasurableEquiv π hℓ0 hℓ1).toEquiv ^ n) x : ℝ) =
      (ietRealPerm π hℓ0 ^ n) x.1 := by
  cases n with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, ietRealPerm_zpow_natCast, Equiv.Perm.coe_pow]
    exact coe_unitIETMap_iterate π hℓ0 hℓ1 m x
  | negSucc m =>
    rw [zpow_negSucc, zpow_negSucc, ← inv_pow, ← inv_pow, Equiv.Perm.inv_def, Equiv.Perm.inv_def,
      ietRealPerm_symm, Equiv.Perm.coe_pow, Equiv.Perm.coe_pow]
    exact coe_unitIETMap_iterate π.swap hℓ0 hℓ1 (m + 1) x

/-- For any normalized IET (`ietTotalLength ℓ = 1`), `unitIETMap` preserves Lebesgue probability
measure `unitIntervalMeasure` on `Set.Ico (0 : ℝ) 1`. -/
theorem measurePreserving_unitIETMap (π : PermPair 𝒜) {ℓ : 𝒜 → ℝ} (hℓ0 : ∀ α, 0 ≤ ℓ α)
    (hℓ1 : ietTotalLength ℓ = 1) :
    MeasurePreserving (unitIETMap π hℓ0 hℓ1) unitIntervalMeasure unitIntervalMeasure := by
  have hmeas : Measurable (unitIETMap π hℓ0 hℓ1) := (unitIETMeasurableEquiv π hℓ0 hℓ1).measurable
  refine ⟨hmeas, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hmeas hs, unitIntervalMeasure_apply, unitIntervalMeasure_apply]
  have himg_meas : MeasurableSet (Subtype.val '' s) :=
    measurableEmbedding_coe_Ico_unit.measurableSet_image.mpr hs
  have hmp := measurePreserving_ietMap π hℓ0
  have hI : ietInterval ℓ = Ico (0 : ℝ) 1 := by rw [ietInterval_def, hℓ1]
  rw [hI] at hmp
  have himg_eq : Subtype.val '' (unitIETMap π hℓ0 hℓ1 ⁻¹' s) =
      (ietMap π ℓ ⁻¹' (Subtype.val '' s)) ∩ Ico (0 : ℝ) 1 := by
    ext y
    constructor
    · rintro ⟨x, hxs, rfl⟩
      exact ⟨⟨unitIETMap π hℓ0 hℓ1 x, hxs, rfl⟩, x.2⟩
    · rintro ⟨⟨z, hzs, hzy⟩, hyI⟩
      have hx_eq : unitIETMap π hℓ0 hℓ1 ⟨y, hyI⟩ = z := Subtype.ext hzy.symm
      refine ⟨⟨y, hyI⟩, ?_, rfl⟩
      rw [mem_preimage, hx_eq]
      exact hzs
  rw [himg_eq, ← Measure.restrict_apply (measurable_ietMap π hℓ0 himg_meas),
    hmp.measure_preimage himg_meas.nullMeasurableSet, Measure.restrict_apply himg_meas,
    inter_eq_self_of_subset_left (by rintro _ ⟨x, _, rfl⟩; exact x.2)]

end IETPermutations

/-! ### 3. Interval Involutions, Odd Cocycles, and the Antisymmetric Cocycle -/

section OddAndAntisymCocycle

/-- Order-reversing involution $\mathcal{I}_L(x) = L - x$ of `[0, L]`. -/
def intervalInvolution (L : ℝ) (x : ℝ) : ℝ :=
  L - x

lemma intervalInvolution_def (L : ℝ) : intervalInvolution L = fun x : ℝ ↦ L - x := by
  rfl

@[simp, grind =]
lemma intervalInvolution_apply (L x : ℝ) : intervalInvolution L x = L - x := by
  rfl

lemma intervalInvolution_involutive (L x : ℝ) :
    intervalInvolution L (intervalInvolution L x) = x := by
  simp [intervalInvolution_apply]

lemma intervalInvolution_midpoint (L : ℝ) : intervalInvolution L (L / 2) = L / 2 := by
  rw [intervalInvolution_apply]
  ring

/-- Order-reversing involution $\mathcal{I}(x) = 1 - x$ of `[0, 1]`. -/
def unitInvolution (x : ℝ) : ℝ :=
  1 - x

lemma unitInvolution_def : unitInvolution = intervalInvolution 1 := by
  rfl

@[simp, grind =]
lemma unitInvolution_apply (x : ℝ) : unitInvolution x = 1 - x := by
  rfl

lemma unitInvolution_involutive (x : ℝ) : unitInvolution (unitInvolution x) = x := by
  simp [unitInvolution_apply]

lemma unitInvolution_half : unitInvolution (1 / 2) = 1 / 2 := by
  rw [unitInvolution_apply]
  norm_num

/-- A cocycle `φ : ℝ → G` into an additive group `G` is *odd* on `(0, 1)` if
`φ x = -φ (1 - x)` for every `x ∈ Set.Ioo (0 : ℝ) 1`. -/
def IsOddCocycle {G : Type*} [AddGroup G] (φ : ℝ → G) : Prop :=
  ∀ x ∈ Ioo (0 : ℝ) 1, φ x = -φ (unitInvolution x)

lemma isOddCocycle_def {G : Type*} [AddGroup G] (φ : ℝ → G) :
    IsOddCocycle φ = ∀ x ∈ Ioo (0 : ℝ) 1, φ x = -φ (unitInvolution x) := by
  rfl

lemma isOddCocycle_iff {G : Type*} [AddGroup G] {φ : ℝ → G} :
    IsOddCocycle φ ↔ ∀ x ∈ Ioo (0 : ℝ) 1, φ x = -φ (1 - x) := by
  simp [isOddCocycle_def]

theorem IsOddCocycle.apply_half_real {φ : ℝ → ℝ} (hφ : IsOddCocycle φ) :
    φ (1 / 2) = 0 := by
  have h := isOddCocycle_iff.mp hφ (1 / 2) (by norm_num)
  norm_num at h
  linarith

theorem IsOddCocycle.apply_half_int {φ : ℝ → ℤ} (hφ : IsOddCocycle φ) :
    φ (1 / 2) = 0 := by
  have h := isOddCocycle_iff.mp hφ (1 / 2) (by norm_num)
  norm_num at h
  omega

/-- The antisymmetric step cocycle $f = \chi_{(0, 1/2)} - \chi_{(1/2, 1)} : \mathbb{R} \to
\mathbb{Z}$ taking value `1` on `(0, 1/2)`, `-1` on `(1/2, 1)`, and `0` elsewhere. -/
noncomputable def antisymCocycle (x : ℝ) : ℤ :=
  (Ioo (0 : ℝ) (1 / 2)).indicator 1 x - (Ioo (1 / 2 : ℝ) 1).indicator 1 x

lemma antisymCocycle_def (x : ℝ) :
    antisymCocycle x =
      (Ioo (0 : ℝ) (1 / 2)).indicator 1 x - (Ioo (1 / 2 : ℝ) 1).indicator 1 x := by
  rfl

theorem antisymCocycle_of_mem_left {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) (1 / 2)) :
    antisymCocycle x = 1 := by
  have hnot : x ∉ Ioo (1 / 2 : ℝ) 1 := fun hr ↦ by linarith [hx.2, hr.1]
  rw [antisymCocycle_def, indicator_of_mem hx, indicator_of_notMem hnot, Pi.one_apply, sub_zero]

theorem antisymCocycle_of_mem_right {x : ℝ} (hx : x ∈ Ioo (1 / 2 : ℝ) 1) :
    antisymCocycle x = -1 := by
  have hnot : x ∉ Ioo (0 : ℝ) (1 / 2) := fun hl ↦ by linarith [hl.2, hx.1]
  rw [antisymCocycle_def, indicator_of_notMem hnot, indicator_of_mem hx, Pi.one_apply, zero_sub]

@[simp, grind =]
theorem antisymCocycle_zero : antisymCocycle 0 = 0 := by
  rw [antisymCocycle_def, indicator_of_notMem (by norm_num), indicator_of_notMem (by norm_num),
    sub_self]

theorem antisymCocycle_half : antisymCocycle (1 / 2) = 0 := by
  rw [antisymCocycle_def, indicator_of_notMem (by norm_num), indicator_of_notMem (by norm_num),
    sub_self]

@[simp, grind =]
theorem antisymCocycle_inv_two : antisymCocycle (2 : ℝ)⁻¹ = 0 := by
  simpa only [one_div] using antisymCocycle_half

@[simp, grind =]
theorem antisymCocycle_one : antisymCocycle 1 = 0 := by
  rw [antisymCocycle_def, indicator_of_notMem (by norm_num), indicator_of_notMem (by norm_num),
    sub_self]

theorem antisymCocycle_of_le_zero {x : ℝ} (hx : x ≤ 0) : antisymCocycle x = 0 := by
  have hl : x ∉ Ioo (0 : ℝ) (1 / 2) := fun h ↦ by linarith [h.1]
  have hr : x ∉ Ioo (1 / 2 : ℝ) 1 := fun h ↦ by linarith [h.1]
  rw [antisymCocycle_def, indicator_of_notMem hl, indicator_of_notMem hr, sub_self]

theorem antisymCocycle_of_one_le {x : ℝ} (hx : 1 ≤ x) : antisymCocycle x = 0 := by
  have hl : x ∉ Ioo (0 : ℝ) (1 / 2) := fun h ↦ by linarith [h.2]
  have hr : x ∉ Ioo (1 / 2 : ℝ) 1 := fun h ↦ by linarith [h.2]
  rw [antisymCocycle_def, indicator_of_notMem hl, indicator_of_notMem hr, sub_self]

theorem measurable_antisymCocycle : Measurable antisymCocycle :=
  (measurable_const.indicator measurableSet_Ioo).sub
    (measurable_const.indicator measurableSet_Ioo)

/-- The antisymmetric cocycle $f = \chi_{(0, 1/2)} - \chi_{(1/2, 1)}$ is odd on `(0, 1)`. -/
theorem isOddCocycle_antisymCocycle : IsOddCocycle antisymCocycle := by
  rw [isOddCocycle_iff]
  intro x ⟨hx0, hx1⟩
  rcases lt_trichotomy x (1 / 2) with hlt | rfl | hgt
  · rw [antisymCocycle_of_mem_left ⟨hx0, hlt⟩,
      antisymCocycle_of_mem_right ⟨by linarith, by linarith⟩, neg_neg]
  · rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by ring, antisymCocycle_half, neg_zero]
  · rw [antisymCocycle_of_mem_right ⟨hgt, hx1⟩,
      antisymCocycle_of_mem_left ⟨by linarith, by linarith⟩]

theorem isOddCocycle_real_antisymCocycle :
    IsOddCocycle (fun x : ℝ ↦ (antisymCocycle x : ℝ)) := by
  rw [isOddCocycle_iff]
  intro x hx
  have h := isOddCocycle_iff.mp isOddCocycle_antisymCocycle x hx
  exact_mod_cast h

/-- Restriction of $f = \chi_{(0, 1/2)} - \chi_{(1/2, 1)}$ to the unit interval
`Set.Ico (0 : ℝ) 1 = [0, 1)`. -/
noncomputable def antisymCocycleUnit (x : Ico (0 : ℝ) 1) : ℤ :=
  antisymCocycle x.1

lemma antisymCocycleUnit_def (x : Ico (0 : ℝ) 1) :
    antisymCocycleUnit x = antisymCocycle x.1 := by
  rfl

@[simp, grind =]
lemma antisymCocycleUnit_apply (x : Ico (0 : ℝ) 1) :
    antisymCocycleUnit x = antisymCocycle x.1 := by
  rfl

theorem measurable_antisymCocycleUnit : Measurable antisymCocycleUnit :=
  measurable_antisymCocycle.comp measurable_subtype_coe

theorem abs_antisymCocycle_le_one (x : ℝ) : |(antisymCocycle x : ℝ)| ≤ 1 := by
  by_cases hl : x ∈ Ioo (0 : ℝ) (1 / 2)
  · rw [antisymCocycle_of_mem_left hl]; norm_num
  · by_cases hr : x ∈ Ioo (1 / 2 : ℝ) 1
    · rw [antisymCocycle_of_mem_right hr]; norm_num
    · rw [antisymCocycle_def, indicator_of_notMem hl, indicator_of_notMem hr, sub_self]
      norm_num

/-- `antisymCocycleUnit` is integrable (as a real-valued function) on `Set.Ico (0 : ℝ) 1` with
respect to `unitIntervalMeasure`. -/
theorem integrable_antisymCocycleUnit :
    Integrable (fun x : Ico (0 : ℝ) 1 ↦ (antisymCocycleUnit x : ℝ)) unitIntervalMeasure := by
  have hcast : Measurable (Int.cast : ℤ → ℝ) := Measurable.of_discrete
  refine Integrable.mono' (integrable_const (1 : ℝ))
    (hcast.comp measurable_antisymCocycleUnit).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun x ↦ by
    simpa only [Real.norm_eq_abs, antisymCocycleUnit_apply] using abs_antisymCocycle_le_one x.1

/-- `antisymCocycleUnit` has zero mean on `Set.Ico (0 : ℝ) 1` with respect to
`unitIntervalMeasure`. -/
theorem integral_antisymCocycleUnit_eq_zero :
    ∫ x : Ico (0 : ℝ) 1, (antisymCocycleUnit x : ℝ) ∂unitIntervalMeasure = 0 := by
  have hcast : Measurable (Int.cast : ℤ → ℝ) := Measurable.of_discrete
  have hmap : unitIntervalMeasure.map (Subtype.val : Ico (0 : ℝ) 1 → ℝ) =
      volume.restrict (Ico (0 : ℝ) 1) :=
    measurePreserving_coe_Ico_unit.map_eq
  have hint_eq : ∫ x : Ico (0 : ℝ) 1, (antisymCocycleUnit x : ℝ) ∂unitIntervalMeasure =
      ∫ y in Ico (0 : ℝ) 1, (antisymCocycle y : ℝ) ∂volume := by
    rw [← hmap, integral_map (f := fun y : ℝ ↦ (antisymCocycle y : ℝ))
      measurable_subtype_coe.aemeasurable
      (hcast.comp measurable_antisymCocycle).aestronglyMeasurable]
    rfl
  rw [hint_eq]
  let f₁ : ℝ → ℝ := (Ioo (0 : ℝ) (1 / 2)).indicator (fun _ ↦ 1)
  let f₂ : ℝ → ℝ := (Ioo (1 / 2 : ℝ) 1).indicator (fun _ ↦ 1)
  have hf_eq : (fun y : ℝ ↦ (antisymCocycle y : ℝ)) = fun y ↦ f₁ y - f₂ y := by
    ext y
    rw [antisymCocycle_def]
    dsimp only [f₁, f₂]
    push_cast
    congr 1
    · by_cases h : y ∈ Ioo (0 : ℝ) (1 / 2)
      · rw [indicator_of_mem h, indicator_of_mem h]; norm_num
      · rw [indicator_of_notMem h, indicator_of_notMem h]; norm_num
    · by_cases h : y ∈ Ioo (1 / 2 : ℝ) 1
      · rw [indicator_of_mem h, indicator_of_mem h]; norm_num
      · rw [indicator_of_notMem h, indicator_of_notMem h]; norm_num
  have hf₁_int : IntegrableOn f₁ (Ico (0 : ℝ) 1) volume :=
    (integrableOn_const (hs := by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)).mono_set
      Subset.rfl |>.indicator measurableSet_Ioo
  have hf₂_int : IntegrableOn f₂ (Ico (0 : ℝ) 1) volume :=
    (integrableOn_const (hs := by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)).mono_set
      Subset.rfl |>.indicator measurableSet_Ioo
  rw [hf_eq, integral_sub hf₁_int hf₂_int]
  have h1 : ∫ y in Ico (0 : ℝ) 1, f₁ y ∂volume = 1 / 2 := by
    rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_self_of_subset_left (Ioo_subset_Ico_self.trans (Ico_subset_Ico_right (by norm_num))),
      setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioo]
    norm_num
  have h2 : ∫ y in Ico (0 : ℝ) 1, f₂ y ∂volume = 1 / 2 := by
    rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_self_of_subset_left
        (Ioo_subset_Ico_self.trans (Ico_subset_Ico_left (by norm_num))),
      setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioo]
    norm_num
  rw [h1, h2, sub_self]

end OddAndAntisymCocycle

/-! ### 4. Subinterval Centers, Minimum Tower Heights, and Simplex Target Sets -/

section CentersAndTargetSets

variable {𝒜 : Type*} [Fintype 𝒜]

/-- Center $c_\alpha = \frac{1}{2}(l_\alpha + r_\alpha)$ of the top subinterval $I_\alpha$. -/
noncomputable def ietCenter (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) (α : 𝒜) : ℝ :=
  (ietTopLeft π ℓ α + ietTopRight π ℓ α) / 2

lemma ietCenter_def (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) (α : 𝒜) :
    ietCenter π ℓ α = (ietTopLeft π ℓ α + ietTopRight π ℓ α) / 2 := by
  rfl

theorem ietCenter_eq_left_add_half (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) (α : 𝒜) :
    ietCenter π ℓ α = ietTopLeft π ℓ α + ℓ α / 2 := by
  rw [ietCenter_def, ietTopRight_eq_add]
  ring

theorem ietCenter_eq_right_sub_half (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) (α : 𝒜) :
    ietCenter π ℓ α = ietTopRight π ℓ α - ℓ α / 2 := by
  rw [ietCenter_def, ietTopRight_eq_add]
  ring

theorem ietCenter_mem_ietTopSubinterval (π : PermPair 𝒜) {ℓ : 𝒜 → ℝ} (hℓ : IsPosLengthVec ℓ)
    (α : 𝒜) :
    ietCenter π ℓ α ∈ ietTopSubinterval π ℓ α := by
  rw [mem_ietTopSubinterval_iff, ietCenter_eq_left_add_half, ietTopRight_eq_add]
  have hpos := hℓ.pos α
  constructor <;> linarith

theorem ietCenter_mem_ietInterval (π : PermPair 𝒜) {ℓ : 𝒜 → ℝ} (hℓ : IsPosLengthVec ℓ) (α : 𝒜) :
    ietCenter π ℓ α ∈ ietInterval ℓ :=
  ietTopSubinterval_subset_ietInterval π hℓ.nonneg α (ietCenter_mem_ietTopSubinterval π hℓ α)

/-- Center $c_\alpha^n$ of the $n$-th Rauzy–Veech induced subinterval $I_\alpha^n$. -/
noncomputable def rvCenter [Nonempty 𝒜] (n : ℕ) (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) (α : 𝒜) : ℝ :=
  ietCenter (rauzyVeechPermIter n π ℓ) (rauzyVeechLenIter n π ℓ) α

lemma rvCenter_def [Nonempty 𝒜] (n : ℕ) (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) (α : 𝒜) :
    rvCenter n π ℓ α = ietCenter (rauzyVeechPermIter n π ℓ) (rauzyVeechLenIter n π ℓ) α := by
  rfl

@[simp, grind =]
lemma rvCenter_zero [Nonempty 𝒜] (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) (α : 𝒜) :
    rvCenter 0 π ℓ α = ietCenter π ℓ α := by
  rw [rvCenter_def, rauzyVeechPermIter_zero, rauzyVeechLenIter_zero]

/-- Minimum tower height $q_n = \min_{\alpha \in \mathcal{A}} h_\alpha^n$ at step $n$. -/
noncomputable def minTowerHeight [Nonempty 𝒜] (n : ℕ) (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty (rauzyTowerHeightIter π ℓ n)

lemma minTowerHeight_def [Nonempty 𝒜] (n : ℕ) (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) :
    minTowerHeight n π ℓ = Finset.univ.inf' Finset.univ_nonempty (rauzyTowerHeightIter π ℓ n) := by
  rfl

theorem minTowerHeight_le [Nonempty 𝒜] (n : ℕ) (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) (α : 𝒜) :
    minTowerHeight n π ℓ ≤ rauzyTowerHeightIter π ℓ n α :=
  Finset.inf'_le _ (Finset.mem_univ α)

theorem le_minTowerHeight_iff [Nonempty 𝒜] {n m : ℕ} {π : PermPair 𝒜} {ℓ : 𝒜 → ℝ} :
    m ≤ minTowerHeight n π ℓ ↔ ∀ α : 𝒜, m ≤ rauzyTowerHeightIter π ℓ n α := by
  rw [minTowerHeight_def, Finset.le_inf'_iff]
  simp

end CentersAndTargetSets

section TargetSets

/-- Ambient open box in `𝒜 → ℝ` of length vectors close to `(1/d, ..., 1/d)`. -/
def openBoxOdd (𝒜 : Type*) [Fintype 𝒜] : Set (𝒜 → ℝ) :=
  {ℓ : 𝒜 → ℝ | ∀ α : 𝒜,
    1 / (Fintype.card 𝒜 : ℝ) - 1 / (100 * (Fintype.card 𝒜 : ℝ) ^ 3) < ℓ α ∧
      ℓ α < 1 / (Fintype.card 𝒜 : ℝ) + 1 / (100 * (Fintype.card 𝒜 : ℝ) ^ 3)}

lemma openBoxOdd_def (𝒜 : Type*) [Fintype 𝒜] :
    openBoxOdd 𝒜 = {ℓ : 𝒜 → ℝ | ∀ α : 𝒜,
      1 / (Fintype.card 𝒜 : ℝ) - 1 / (100 * (Fintype.card 𝒜 : ℝ) ^ 3) < ℓ α ∧
        ℓ α < 1 / (Fintype.card 𝒜 : ℝ) + 1 / (100 * (Fintype.card 𝒜 : ℝ) ^ 3)} := by
  rfl

/-- Target simplex neighborhood `openBoxOdd 𝒜 ∩ rvSimplex 𝒜` around the barycenter `(1/d, ..., 1/d)`
for odd alphabet size `d = Fintype.card 𝒜`. -/
def simplexSetOdd (𝒜 : Type*) [Fintype 𝒜] : Set (𝒜 → ℝ) :=
  openBoxOdd 𝒜 ∩ rvSimplex 𝒜

lemma simplexSetOdd_def (𝒜 : Type*) [Fintype 𝒜] :
    simplexSetOdd 𝒜 = openBoxOdd 𝒜 ∩ rvSimplex 𝒜 := by
  rfl

variable {𝒜 : Type*} [Fintype 𝒜]

@[simp, grind =]
lemma mem_openBoxOdd_iff {ℓ : 𝒜 → ℝ} :
    ℓ ∈ openBoxOdd 𝒜 ↔ ∀ α : 𝒜,
      1 / (Fintype.card 𝒜 : ℝ) - 1 / (100 * (Fintype.card 𝒜 : ℝ) ^ 3) < ℓ α ∧
        ℓ α < 1 / (Fintype.card 𝒜 : ℝ) + 1 / (100 * (Fintype.card 𝒜 : ℝ) ^ 3) := by
  rfl

theorem isOpen_openBoxOdd : IsOpen (openBoxOdd 𝒜) := by
  have heq : openBoxOdd 𝒜 = ⋂ α : 𝒜,
      (fun ℓ : 𝒜 → ℝ ↦ ℓ α) ⁻¹'
        Ioo (1 / (Fintype.card 𝒜 : ℝ) - 1 / (100 * (Fintype.card 𝒜 : ℝ) ^ 3))
          (1 / (Fintype.card 𝒜 : ℝ) + 1 / (100 * (Fintype.card 𝒜 : ℝ) ^ 3)) := by
    ext ℓ; simp [openBoxOdd_def, mem_Ioo]
  rw [heq]
  exact isOpen_iInter_of_finite fun α ↦ isOpen_Ioo.preimage (continuous_apply α)

@[simp, grind =]
lemma mem_simplexSetOdd_iff {ℓ : 𝒜 → ℝ} :
    ℓ ∈ simplexSetOdd 𝒜 ↔ ℓ ∈ openBoxOdd 𝒜 ∧ ℓ ∈ rvSimplex 𝒜 := by
  rfl

theorem simplexSetOdd_subset_rvSimplex : simplexSetOdd 𝒜 ⊆ rvSimplex 𝒜 :=
  inter_subset_right

private lemma rvSimplexLebesgue_inter_rvSimplex [Nonempty 𝒜] {U : Set (𝒜 → ℝ)}
    (hU : MeasurableSet U) :
    rvSimplexLebesgue 𝒜 (U ∩ rvSimplex 𝒜) = rvSimplexLebesgue 𝒜 U := by
  rw [rvSimplexLebesgue_def,
    Measure.map_apply measurable_rvProj (hU.inter measurableSet_rvSimplex),
    Measure.map_apply measurable_rvProj hU,
    Measure.restrict_apply (measurable_rvProj (hU.inter measurableSet_rvSimplex)),
    Measure.restrict_apply (measurable_rvProj hU)]
  congr 1
  ext x
  simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq]
  refine ⟨fun ⟨⟨hxU, _⟩, hcone⟩ ↦ ⟨hxU, hcone⟩, fun ⟨hxU, hcone⟩ ↦ ⟨⟨hxU, ?_⟩, hcone⟩⟩
  exact rvProj_mem_rvSimplex hcone.1

/-- For `2 ≤ Fintype.card 𝒜`, `simplexSetOdd 𝒜` has strictly positive simplex Lebesgue measure. -/
theorem rvSimplexLebesgue_simplexSetOdd_pos (hd : 2 ≤ Fintype.card 𝒜) :
    0 < rvSimplexLebesgue 𝒜 (simplexSetOdd 𝒜) := by
  have : Nonempty 𝒜 := Fintype.card_pos_iff.mp (by omega)
  let c : 𝒜 → ℝ := fun _ ↦ 1 / (Fintype.card 𝒜 : ℝ)
  have hd_pos : (0 : ℝ) < Fintype.card 𝒜 := by exact_mod_cast (show 0 < Fintype.card 𝒜 by omega)
  have hc_box : c ∈ openBoxOdd 𝒜 := by
    intro α
    have hε : 0 < 1 / (100 * (Fintype.card 𝒜 : ℝ) ^ 3) := by positivity
    exact ⟨by dsimp [c]; linarith, by dsimp [c]; linarith⟩
  have hc_simp : c ∈ rvSimplex 𝒜 := by
    refine ⟨fun _ ↦ by dsimp [c]; positivity, ?_⟩
    rw [ietTotalLength_apply]
    simp only [c, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_one_div_cancel hd_pos.ne'
  rw [simplexSetOdd_def, rvSimplexLebesgue_inter_rvSimplex isOpen_openBoxOdd.measurableSet]
  exact rvSimplexLebesgue_pos_of_open_inter (𝒜 := 𝒜) isOpen_openBoxOdd ⟨c, hc_box, hc_simp⟩

/-- Ambient open box in `𝒜 → ℝ` defining `simplexSetEven π` around the `(3/7, 4/7, 1, ..., 1)`
model vector, where `(π.top α : ℕ) = 0` and `(π.top α : ℕ) = 1` encode the first two top
subintervals in $0$-indexed coordinates. -/
def openBoxEven (π : PermPair 𝒜) : Set (𝒜 → ℝ) :=
  {ℓ : 𝒜 → ℝ |
    (∀ α : 𝒜, (π.top α : ℕ) ≠ 0 → (π.top α : ℕ) ≠ 1 →
      1 / ((Fintype.card 𝒜 : ℝ) - 1) - 1 / (100 * (Fintype.card 𝒜 : ℝ) ^ 3) < ℓ α ∧
        ℓ α < 1 / ((Fintype.card 𝒜 : ℝ) - 1) + 1 / (100 * (Fintype.card 𝒜 : ℝ) ^ 3)) ∧
    (∀ α : 𝒜, (π.top α : ℕ) = 0 →
      (3 / 7 : ℝ) * (1 / ((Fintype.card 𝒜 : ℝ) - 1) -
        1 / (100 * (Fintype.card 𝒜 : ℝ) ^ 3)) < ℓ α ∧
        ℓ α < (3 / 7 : ℝ) * (1 / ((Fintype.card 𝒜 : ℝ) - 1) +
          1 / (100 * (Fintype.card 𝒜 : ℝ) ^ 3))) ∧
    (∀ α : 𝒜, (π.top α : ℕ) = 1 →
      (4 / 7 : ℝ) * (1 / ((Fintype.card 𝒜 : ℝ) - 1) -
        1 / (100 * (Fintype.card 𝒜 : ℝ) ^ 3)) < ℓ α ∧
        ℓ α < (4 / 7 : ℝ) * (1 / ((Fintype.card 𝒜 : ℝ) - 1) +
          1 / (100 * (Fintype.card 𝒜 : ℝ) ^ 3)))}

lemma openBoxEven_def (π : PermPair 𝒜) :
    openBoxEven π = {ℓ : 𝒜 → ℝ |
      (∀ α : 𝒜, (π.top α : ℕ) ≠ 0 → (π.top α : ℕ) ≠ 1 →
        1 / ((Fintype.card 𝒜 : ℝ) - 1) - 1 / (100 * (Fintype.card 𝒜 : ℝ) ^ 3) < ℓ α ∧
          ℓ α < 1 / ((Fintype.card 𝒜 : ℝ) - 1) + 1 / (100 * (Fintype.card 𝒜 : ℝ) ^ 3)) ∧
      (∀ α : 𝒜, (π.top α : ℕ) = 0 →
        (3 / 7 : ℝ) * (1 / ((Fintype.card 𝒜 : ℝ) - 1) -
          1 / (100 * (Fintype.card 𝒜 : ℝ) ^ 3)) < ℓ α ∧
          ℓ α < (3 / 7 : ℝ) * (1 / ((Fintype.card 𝒜 : ℝ) - 1) +
            1 / (100 * (Fintype.card 𝒜 : ℝ) ^ 3))) ∧
      (∀ α : 𝒜, (π.top α : ℕ) = 1 →
        (4 / 7 : ℝ) * (1 / ((Fintype.card 𝒜 : ℝ) - 1) -
          1 / (100 * (Fintype.card 𝒜 : ℝ) ^ 3)) < ℓ α ∧
          ℓ α < (4 / 7 : ℝ) * (1 / ((Fintype.card 𝒜 : ℝ) - 1) +
            1 / (100 * (Fintype.card 𝒜 : ℝ) ^ 3)))} := by
  rfl

theorem isOpen_openBoxEven (π : PermPair 𝒜) : IsOpen (openBoxEven π) := by
  let a := 1 / ((Fintype.card 𝒜 : ℝ) - 1) - 1 / (100 * (Fintype.card 𝒜 : ℝ) ^ 3)
  let b := 1 / ((Fintype.card 𝒜 : ℝ) - 1) + 1 / (100 * (Fintype.card 𝒜 : ℝ) ^ 3)
  let intervalOf (α : 𝒜) : Set ℝ :=
    if (π.top α : ℕ) = 0 then Ioo ((3 / 7 : ℝ) * a) ((3 / 7 : ℝ) * b)
    else if (π.top α : ℕ) = 1 then Ioo ((4 / 7 : ℝ) * a) ((4 / 7 : ℝ) * b)
    else Ioo a b
  have heq : openBoxEven π = ⋂ α : 𝒜, (fun ℓ : 𝒜 → ℝ ↦ ℓ α) ⁻¹' intervalOf α := by
    ext ℓ
    simp only [openBoxEven_def, mem_ofPred_eq, mem_iInter, mem_preimage, intervalOf]
    constructor
    · rintro ⟨hrest, h0, h1⟩ α
      by_cases hp0 : (π.top α : ℕ) = 0
      · simp only [hp0, ↓reduceIte, mem_Ioo]; exact h0 α hp0
      · by_cases hp1 : (π.top α : ℕ) = 1
        · simp only [hp1, ↓reduceIte, Nat.one_ne_zero, mem_Ioo]; exact h1 α hp1
        · simp only [hp0, hp1, ↓reduceIte, mem_Ioo]; exact hrest α hp0 hp1
    · intro hall
      refine ⟨fun α hp0 hp1 ↦ ?_, fun α hp0 ↦ ?_, fun α hp1 ↦ ?_⟩
      · have h := hall α; simp only [hp0, hp1, ↓reduceIte, mem_Ioo] at h; exact h
      · have h := hall α; simp only [hp0, ↓reduceIte, mem_Ioo] at h; exact h
      · have h := hall α; simp only [hp1, ↓reduceIte, Nat.one_ne_zero, mem_Ioo] at h; exact h
  rw [heq]
  refine isOpen_iInter_of_finite fun α ↦ ?_
  have ho : IsOpen (intervalOf α) := by
    dsimp [intervalOf]
    split_ifs <;> exact isOpen_Ioo
  exact ho.preimage (continuous_apply α)

/-- Target simplex neighborhood `openBoxEven π ∩ rvSimplex 𝒜` for even alphabet size `d ≥ 4`. -/
def simplexSetEven (π : PermPair 𝒜) : Set (𝒜 → ℝ) :=
  openBoxEven π ∩ rvSimplex 𝒜

lemma simplexSetEven_def (π : PermPair 𝒜) :
    simplexSetEven π = openBoxEven π ∩ rvSimplex 𝒜 := by
  rfl

@[simp, grind =]
lemma mem_simplexSetEven_iff {π : PermPair 𝒜} {ℓ : 𝒜 → ℝ} :
    ℓ ∈ simplexSetEven π ↔ ℓ ∈ openBoxEven π ∧ ℓ ∈ rvSimplex 𝒜 := by
  rfl

theorem simplexSetEven_subset_rvSimplex (π : PermPair 𝒜) :
    simplexSetEven π ⊆ rvSimplex 𝒜 :=
  inter_subset_right

/-- For `3 ≤ Fintype.card 𝒜`, `simplexSetEven π` has strictly positive simplex Lebesgue measure,
witnessed by the normalized model vector `(3/(7(d-1)), 4/(7(d-1)), 1/(d-1), ..., 1/(d-1))`. -/
theorem rvSimplexLebesgue_simplexSetEven_pos (π : PermPair 𝒜) (hd : 3 ≤ Fintype.card 𝒜) :
    0 < rvSimplexLebesgue 𝒜 (simplexSetEven π) := by
  have : Nonempty 𝒜 := Fintype.card_pos_iff.mp (by omega)
  have hd_ge3 : (3 : ℝ) ≤ (Fintype.card 𝒜 : ℝ) := by exact_mod_cast hd
  let d : ℝ := Fintype.card 𝒜
  have hd1_pos : 0 < d - 1 := by dsimp [d]; linarith
  have hε : 0 < 1 / (100 * d ^ 3) := by positivity
  let c : 𝒜 → ℝ := fun α ↦
    if (π.top α : ℕ) = 0 then (3 / 7 : ℝ) * (1 / (d - 1))
    else if (π.top α : ℕ) = 1 then (4 / 7 : ℝ) * (1 / (d - 1))
    else 1 / (d - 1)
  have hc_box : c ∈ openBoxEven π := by
    refine ⟨fun α hp0 hp1 ↦ ?_, fun α hp0 ↦ ?_, fun α hp1 ↦ ?_⟩
    · simp only [c, hp0, hp1, ↓reduceIte, d]; constructor <;> linarith
    · simp only [c, hp0, ↓reduceIte, d]; constructor <;> linarith
    · simp only [c, hp1, ↓reduceIte, Nat.one_ne_zero, d]; constructor <;> linarith
  have hc_simp : c ∈ rvSimplex 𝒜 := by
    refine ⟨fun α ↦ ?_, ?_⟩
    · dsimp [c]; split_ifs <;> positivity
    · rw [ietTotalLength_apply]
      have hsum_fin : ∑ α : 𝒜, c α = ∑ i : Fin (Fintype.card 𝒜), c (π.top.symm i) :=
        (Equiv.sum_comp π.top.symm c).symm
      rw [hsum_fin]
      let i₀ : Fin (Fintype.card 𝒜) := ⟨0, by omega⟩
      let i₁ : Fin (Fintype.card 𝒜) := ⟨1, by omega⟩
      have hi₀₁ : i₀ ≠ i₁ := by
        intro h
        have hv := congrArg Fin.val h
        dsimp [i₀, i₁] at hv
        omega
      have hc_symm : ∀ i : Fin (Fintype.card 𝒜), c (π.top.symm i) =
          if (i : ℕ) = 0 then (3 / 7 : ℝ) * (1 / (d - 1))
          else if (i : ℕ) = 1 then (4 / 7 : ℝ) * (1 / (d - 1))
          else 1 / (d - 1) := fun i ↦ by simp [c]
      rw [Finset.sum_congr rfl fun i _ ↦ hc_symm i]
      have hsplit1 : Finset.univ = insert i₀ (insert i₁ ((Finset.univ.erase i₀).erase i₁)) := by
        ext i
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_erase, ne_eq, true_iff]
        by_cases h0 : i = i₀
        · exact Or.inl h0
        · by_cases h1 : i = i₁
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr ⟨h1, h0, trivial⟩)
      rw [hsplit1, Finset.sum_insert (by simp [hi₀₁]),
        Finset.sum_insert (by simp)]
      have hrest : ∀ i ∈ (Finset.univ.erase i₀).erase i₁,
          (if (i : ℕ) = 0 then (3 / 7 : ℝ) * (1 / (d - 1))
          else if (i : ℕ) = 1 then (4 / 7 : ℝ) * (1 / (d - 1))
          else 1 / (d - 1)) = 1 / (d - 1) := by
        intro i hi
        simp only [Finset.mem_erase] at hi
        have hn0 : (i : ℕ) ≠ 0 := fun h ↦ hi.2.1 (Fin.ext h)
        have hn1 : (i : ℕ) ≠ 1 := fun h ↦ hi.1 (Fin.ext h)
        simp [hn0, hn1]
      rw [Finset.sum_congr rfl hrest, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi₀₁.symm, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      have hcard_cast : ((Fintype.card 𝒜 - 1 - 1 : ℕ) : ℝ) = d - 2 := by
        dsimp [d]
        have h2 : 2 ≤ Fintype.card 𝒜 := by omega
        have hsub : Fintype.card 𝒜 - 1 - 1 = Fintype.card 𝒜 - 2 := by omega
        rw [hsub, Nat.cast_sub h2]
        norm_num
      simp only [i₀, i₁, ↓reduceIte, Nat.one_ne_zero, nsmul_eq_mul, hcard_cast]
      calc (3 / 7 : ℝ) * (1 / (d - 1)) +
            ((4 / 7 : ℝ) * (1 / (d - 1)) + (d - 2) * (1 / (d - 1)))
          = (d - 1) * (1 / (d - 1)) := by ring
        _ = 1 := mul_one_div_cancel hd1_pos.ne'
  rw [simplexSetEven_def, rvSimplexLebesgue_inter_rvSimplex (isOpen_openBoxEven π).measurableSet]
  exact rvSimplexLebesgue_pos_of_open_inter (𝒜 := 𝒜) (isOpen_openBoxEven π) ⟨c, hc_box, hc_simp⟩

end TargetSets

end Papers.arxiv_2304_01868
