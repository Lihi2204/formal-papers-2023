module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgii Veprev, "Scaling entropy growth
   gap", arXiv:2311.17580, https://arxiv.org/abs/2311.17580v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Georgii Veprev,
"Scaling entropy growth gap", arXiv:2311.17580 (v1), https://arxiv.org/abs/2311.17580v1.
Original paper copyright (c) 2023 Georgii Veprev, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See Papers/arxiv_2311_17580/README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.Perm.ViaEmbedding
public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2311_17580.Semimetric
public import TauCeti.Algebra.GroupAction.FiniteSupportPerm

import Mathlib.GroupTheory.Index
import Papers.arxiv_2311_17580.SL2Quasirandom

/-!
# $\varepsilon$-Entropy Growth Bound on $\mathrm{SL}(2, \mathbb{F}_q)$ and Symmetric Embeddings

This module establishes the $\varepsilon$-entropy lower bound for left-invariant semimetrics on
$\mathrm{SL}(2, k)$ over arbitrary finite fields $k$ and constructs the $p$-cycle embeddings and
finite-group averaging reductions in symmetric groups $S_{m_q}$
($m_q = \lvert \mathrm{SL}(2, k) \rvert$).

## Main declarations

- `MeasureTheory.IsLeftInvariantSemimetric`: left-translation invariance
  $\rho(g x, g y) = \rho(x, y)$ for semimetrics on groups and multiplicative carriers.
- `MeasureTheory.IsMeasurableSemimetric.isAdmissibleSemimetric_of_finite`,
  `MeasureTheory.IsMeasurableSemimetric.of_discrete`: automatic admissibility on finite measurable
  spaces and automatic measurability on countable discrete measurable spaces.
- `MeasureTheory.uniformOn_univ_lt_ofReal_iff`,
  `MeasureTheory.smulInvariantMeasure_uniformOn_univ`: cardinality characterization and
  group-translation invariance for `ProbabilityTheory.uniformOn Set.univ` on finite spaces.
- `MeasureTheory.semimetricDiam_mul_inv_mul_lt_of_finite`: triple-product diameter bound
  $\mathrm{diam}_\rho(A A^{-1} A) < 3\delta$ for left-invariant semimetrics on finite groups.
- `MeasureTheory.sl2EntropyConst`, `MeasureTheory.sl2_epsEntropy_ge`,
  `MeasureTheory.exists_const_sl2_epsEntropy_ge`: logarithmic $\varepsilon$-entropy lower bound
  $\mathbb{H}_\delta(\mathrm{SL}(2, k), \nu, \rho) \ge c \log \lvert k \rvert$ across all finite
  fields $k$ (including characteristic $2$ and small cardinalities).
- `Matrix.SpecialLinearGroup.upperTransvectionOne`,
  `Matrix.SpecialLinearGroup.orderOf_upperTransvectionOne`,
  `Matrix.SpecialLinearGroup.natCard_le_natCard_sl2`,
  `Matrix.SpecialLinearGroup.natCard_sl2_le_pow_four`,
  `Matrix.SpecialLinearGroup.log_log_card_perm_sl2_le`: the upper unipotent generator
  $g_0 = \bigl(\begin{smallmatrix} 1 & 1 \\ 0 & 1 \end{smallmatrix}\bigr)$, its prime order $p$,
  and double-logarithmic cardinality comparison between $\lvert k \rvert$ and
  $\lvert S_{m_q} \rvert$.
- `Equiv.Perm.finPermToFinitary`, `Equiv.Perm.sigmaZeroFinitary`, `Equiv.Perm.sigmaZeroPerm`,
  `Equiv.Perm.sigmaOnePerm`, `Equiv.Perm.sigmaTwoPerm`, `Equiv.Perm.sl2TauOne`,
  `Equiv.Perm.sl2TauTwo`: canonical block-cycle permutations $\sigma_0, \sigma_1, \sigma_2$ of
  prime order $p$, compatibility with the finitary symmetric group `Equiv.Perm.finitary ℕ`, and
  injective embeddings $\tau_1, \tau_2 : \mathrm{SL}(2, k) \hookrightarrow S_{m_q}$ sending $g_0$
  to $\sigma_1$ and $\sigma_2$.
- `MeasureTheory.univAvgSemimetric`, `MeasureTheory.finset_avg_orbit_eq_univAvgSemimetric`,
  `MeasureTheory.symGroupEntropyConst`,
  `MeasureTheory.sl2_epsEntropy_le_perm_groupAvg_cutSemimetric`,
  `MeasureTheory.log_log_card_perm_le_epsEntropy_groupAvg_cutSemimetric`: right-coset discrepancy,
  Petrov–Zatitskiy averaging reduction from $S_{m_q}$ to $\tau_i(\mathrm{SL}(2, k))$, and the
  uniform $\varepsilon$-entropy lower bound $c_0 \log \log \lvert S_{m_q} \rvert$ on $S_{m_q}$.

## Source correspondence

Coverage of `main.tex` (`arXiv:2311.17580v1`):
- Section 2 (`lines 287–359`):
  - Upper unipotent element $g_0$, prime-order $p$-cycle embeddings $\tau_1, \tau_2$, and commuting
    permutations $\sigma_0, \sigma_1, \sigma_2$ (lines 290–306):
    `Matrix.SpecialLinearGroup.upperTransvectionOne`,
    `Matrix.SpecialLinearGroup.orderOf_upperTransvectionOne`,
    `Matrix.SpecialLinearGroup.exists_injective_monoidHom_perm_of_pow_prime_eq_one`,
    `Equiv.Perm.sigmaZeroPerm`, `Equiv.Perm.sigmaOnePerm`, `Equiv.Perm.sigmaTwoPerm`,
    `Equiv.Perm.sigmaZeroFinitary`, `Equiv.Perm.sl2TauOne`, `Equiv.Perm.sl2TauTwo`.
  - Proposition 8 (`\label{prop_sl2}`, lines 348–350):
    `MeasureTheory.sl2EntropyConst`, `MeasureTheory.sl2_epsEntropy_ge_natCard`,
    `MeasureTheory.sl2_epsEntropy_ge`, `MeasureTheory.exists_const_sl2_epsEntropy_ge`.
  - Orbit-level symmetric group averaging, right-coset density, and double-logarithmic lower bound
    (`lines 315–346, 351–355`):
    `MeasureTheory.univAvgSemimetric`, `MeasureTheory.symGroupEntropyConst`,
    `MeasureTheory.sl2_epsEntropy_le_perm_groupAvg_cutSemimetric`,
    `MeasureTheory.log_log_card_perm_le_epsEntropy_groupAvg_cutSemimetric`.

## Formalization Notes

None.
-/

public section

open Set Filter Function MeasureTheory Equiv Equiv.Perm Matrix.SpecialLinearGroup
open scoped ENNReal Topology Pointwise MatrixGroups

/-! ### 1. Finite-space admissibility, uniform measure, and left-invariant semimetrics -/

namespace Papers.arxiv_2311_17580

section FiniteAndUniform

/-- On a countable measurable space with measurable singletons, any nonnegative symmetric function
vanishing on the diagonal and satisfying the triangle inequality is a measurable semimetric. -/
theorem IsMeasurableSemimetric.of_discrete {X : Type*} [Countable X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {ρ : X → X → ℝ}
    (hnonneg : ∀ x y, 0 ≤ ρ x y) (hself : ∀ x, ρ x x = 0)
    (hsymm : ∀ x y, ρ x y = ρ y x) (htri : ∀ x y z, ρ x z ≤ ρ x y + ρ y z) :
    IsMeasurableSemimetric ρ :=
  isMeasurableSemimetric_iff.mpr ⟨hnonneg, hself, hsymm, htri, measurable_of_countable _⟩

/-- Every measurable semimetric on a finite measurable space is admissible with respect to any
measure `μ`, without requiring measurable singletons. -/
theorem IsMeasurableSemimetric.isAdmissibleSemimetric_of_finite {X : Type*} [Finite X]
    [MeasurableSpace X] (μ : Measure X) {ρ : X → X → ℝ} (hρ : IsMeasurableSemimetric ρ) :
    IsAdmissibleSemimetric μ ρ := by
  refine isAdmissibleSemimetric_iff.mpr ⟨hρ, fun ε hε ↦ ?_⟩
  have hε' : 0 < ENNReal.ofReal ε := ENNReal.ofReal_pos.mpr hε
  rcases isEmpty_or_nonempty X with hempty | _
  · refine ⟨1, isEpsEntropyCover_iff.mpr ⟨Nat.one_pos, ∅, fun _ ↦ ∅, MeasurableSet.empty,
      fun _ ↦ MeasurableSet.empty, ?_, by simpa using hε', fun _ ↦ by simpa using hε'⟩⟩
    ext x; exact False.elim (hempty.false x)
  · classical
    let _ : Fintype X := Fintype.ofFinite X
    let e : Fin (Fintype.card X) ≃ X := (Fintype.equivFin X).symm
    refine ⟨Fintype.card X, isEpsEntropyCover_iff.mpr ⟨Fintype.card_pos, ∅,
      fun i ↦ {y : X | ρ (e i) y < ε / 3}, MeasurableSet.empty,
      fun i ↦ (hρ.measurable_right (e i)) measurableSet_Iio, ?_,
      by simpa using hε', fun i ↦ ?_⟩⟩
    · refine Set.eq_univ_iff_forall.mpr fun y ↦ Or.inr (Set.mem_iUnion.mpr ⟨e.symm y, ?_⟩)
      change ρ (e (e.symm y)) y < ε / 3
      rw [e.apply_symm_apply, hρ.self y]; linarith
    · refine semimetricDiam_lt_ofReal_of_forall_le (δ := 2 * ε / 3) hε (by linarith)
        fun u hu v hv ↦ ?_
      change ρ (e i) u < ε / 3 at hu; change ρ (e i) v < ε / 3 at hv
      linarith [hρ.triangle u (e i) v, hρ.symm (e i) u]

/-- Evaluation of `ProbabilityTheory.uniformOn Set.univ` on any measurable subset of a finite space
in terms of `Set.ncard` and `Nat.card`. -/
theorem uniformOn_univ_apply_measurableSet {X : Type*} [Finite X]
    [MeasurableSpace X] {s : Set X} (hs : MeasurableSet s) :
    ProbabilityTheory.uniformOn (Set.univ : Set X) s =
      (s.ncard : ℝ≥0∞) / (Nat.card X : ℝ≥0∞) := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  rw [ProbabilityTheory.uniformOn_univ, Measure.count_apply hs, Nat.card_eq_fintype_card,
    ← s.toFinite.cast_ncard_eq, ENat.toENNReal_coe]

/-- On a nonempty finite space, `ProbabilityTheory.uniformOn Set.univ s < ENNReal.ofReal ε` holds
for a measurable set `s` if and only if `(s.ncard : ℝ) < ε * Nat.card X`. -/
theorem uniformOn_univ_lt_ofReal_iff {X : Type*} [Finite X] [Nonempty X] [MeasurableSpace X]
    {s : Set X} (hs : MeasurableSet s) {ε : ℝ} :
    ProbabilityTheory.uniformOn (Set.univ : Set X) s < ENNReal.ofReal ε ↔
      (s.ncard : ℝ) < ε * (Nat.card X : ℝ) := by
  rw [uniformOn_univ_apply_measurableSet hs]
  have hcard_pos : 0 < Nat.card X := Nat.card_pos
  have hcard_rpos : (0 : ℝ) < Nat.card X := Nat.cast_pos.mpr hcard_pos
  have hcard_ne0 : (Nat.card X : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hcard_pos.ne'
  have hcard_top : (Nat.card X : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rcases le_or_gt ε 0 with hε | hε
  · rw [ENNReal.ofReal_of_nonpos hε]
    refine ⟨fun h ↦ False.elim (not_lt_of_ge zero_le h), fun h ↦ False.elim ?_⟩
    linarith [mul_nonpos_of_nonpos_of_nonneg hε hcard_rpos.le, Nat.cast_nonneg (α := ℝ) s.ncard]
  · rw [ENNReal.div_lt_iff (Or.inl hcard_ne0) (Or.inl hcard_top),
      ← ENNReal.ofReal_natCast s.ncard, ← ENNReal.ofReal_natCast (Nat.card X),
      ← ENNReal.ofReal_mul hε.le, ENNReal.ofReal_lt_ofReal_iff (mul_pos hε hcard_rpos)]

/-- Any measurable group action on a finite measurable space preserves
`ProbabilityTheory.uniformOn Set.univ`. -/
theorem smulInvariantMeasure_uniformOn_univ (G X : Type*) [Group G] [MulAction G X]
    [Finite X] [MeasurableSpace X] [MeasurableConstSMul G X] :
    SMulInvariantMeasure G X (ProbabilityTheory.uniformOn (Set.univ : Set X)) where
  measure_preimage_smul g s hs := by
    rcases isEmpty_or_nonempty X with _ | _
    · simp [Set.eq_empty_of_isEmpty s]
    · have hpre : MeasurableSet ((g • ·) ⁻¹' s) := hs.preimage (measurable_const_smul g)
      rw [uniformOn_univ_apply_measurableSet hpre, uniformOn_univ_apply_measurableSet hs]
      have himg : (g • ·) ⁻¹' s = (MulAction.toPerm g⁻¹ : X → X) '' s := by
        ext x; simp only [Set.mem_preimage, Set.mem_image, MulAction.toPerm_apply]
        refine ⟨fun hx ↦ ⟨g • x, hx, inv_smul_smul g x⟩, fun ⟨y, hy, hxy⟩ ↦ ?_⟩
        rw [← hxy, smul_inv_smul]; exact hy
      rw [himg, Set.ncard_image_of_injective s (MulAction.toPerm g⁻¹).injective]

/-- On a nonempty finite space, for `0 ≤ d`, `ENNReal.ofReal d < semimetricDiam ρ Set.univ` holds
whenever `d * |X| ^ 2` is strictly bounded by the total sum of `ρ` over `X × X`. -/
theorem ofReal_lt_semimetricDiam_univ_of_lt_avg {X : Type*} [Fintype X] [Nonempty X]
    {ρ : X → X → ℝ} {d : ℝ} (hd : 0 ≤ d)
    (havg : d * (Fintype.card X : ℝ) ^ 2 < ∑ x : X, ∑ y : X, ρ x y) :
    ENNReal.ofReal d < semimetricDiam ρ Set.univ := by
  classical
  have hcard_pos : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨p, _, hp_max⟩ := Finset.exists_max_image (Finset.univ ×ˢ Finset.univ)
    (fun p : X × X ↦ ρ p.1 p.2) (Finset.univ_nonempty.product Finset.univ_nonempty)
  have hsum_le : (∑ x : X, ∑ y : X, ρ x y) ≤ (Fintype.card X : ℝ) ^ 2 * ρ p.1 p.2 := by
    rw [← Finset.sum_product']
    calc ∑ q ∈ Finset.univ ×ˢ Finset.univ, ρ q.1 q.2
      _ ≤ ∑ _q ∈ Finset.univ ×ˢ Finset.univ, ρ p.1 p.2 :=
        Finset.sum_le_sum fun q hq ↦ hp_max q hq
      _ = (Fintype.card X : ℝ) ^ 2 * ρ p.1 p.2 := by
        rw [Finset.sum_const, Finset.card_product, Finset.card_univ, nsmul_eq_mul]
        push_cast; ring
  have hd_lt : d < ρ p.1 p.2 := by nlinarith [sq_pos_of_pos hcard_pos]
  exact ((ENNReal.ofReal_lt_ofReal_iff (hd.trans_lt hd_lt)).mpr hd_lt).trans_le
    (ofReal_le_semimetricDiam (Set.mem_univ p.1) (Set.mem_univ p.2))

end FiniteAndUniform

section LeftInvariant

/-- A function `ρ : G → G → ℝ` on a multiplicative type `G` is left-invariant if left
multiplication by every element `g : G` preserves `ρ`. -/
def IsLeftInvariantSemimetric {G : Type*} [Mul G] (ρ : G → G → ℝ) : Prop :=
  ∀ g x y : G, ρ (g * x) (g * y) = ρ x y

theorem isLeftInvariantSemimetric_def {G : Type*} [Mul G] (ρ : G → G → ℝ) :
    IsLeftInvariantSemimetric ρ = ∀ g x y : G, ρ (g * x) (g * y) = ρ x y := by rfl

@[simp, grind =]
theorem isLeftInvariantSemimetric_iff {G : Type*} [Mul G] {ρ : G → G → ℝ} :
    IsLeftInvariantSemimetric ρ ↔ ∀ g x y : G, ρ (g * x) (g * y) = ρ x y := by rfl

/-- Pulling back a left-invariant semimetric along a multiplicative map preserves
left-invariance. -/
theorem IsLeftInvariantSemimetric.comp_mulHom {G H : Type*} [Mul G] [Mul H]
    {ρ : H → H → ℝ} (hρ : IsLeftInvariantSemimetric ρ) {F : Type*} [FunLike F G H]
    [MulHomClass F G H] (f : F) :
    IsLeftInvariantSemimetric (fun x y ↦ ρ (f x) (f y)) := by
  rw [isLeftInvariantSemimetric_iff] at hρ ⊢
  intro g x y
  rw [map_mul, map_mul, hρ]

/-- For a left-invariant function `ρ` satisfying the triangle inequality on a finite group `G`,
if `semimetricDiam ρ A < ENNReal.ofReal δ` with `0 < δ`, then the triple product `A * A⁻¹ * A` has
diameter strictly less than `3 * δ`. -/
theorem semimetricDiam_mul_inv_mul_lt_of_finite {G : Type*} [Group G] [Finite G]
    {ρ : G → G → ℝ} (htri : ∀ x y z, ρ x z ≤ ρ x y + ρ y z)
    (hinv : IsLeftInvariantSemimetric ρ) {A : Set G} {δ : ℝ} (hδ : 0 < δ)
    (hdiam : semimetricDiam ρ A < ENNReal.ofReal δ) :
    semimetricDiam ρ (A * A⁻¹ * A) < ENNReal.ofReal (3 * δ) := by
  refine (semimetricDiam_lt_ofReal_iff_of_finite (Set.toFinite _) (by linarith)).mpr ?_
  rintro u ⟨w₁, ⟨a₁, ha₁, d₁, hd₁, rfl⟩, c₁, hc₁, rfl⟩
    v ⟨w₂, ⟨a₂, ha₂, d₂, hd₂, rfl⟩, c₂, hc₂, rfl⟩
  have hb₁ : d₁⁻¹ ∈ A := Set.mem_inv.mp hd₁
  have hb₂ : d₂⁻¹ ∈ A := Set.mem_inv.mp hd₂
  have h₁ : ρ (a₁ * d₁ * c₁) a₁ < δ := by
    have heq : ρ ((a₁ * d₁) * c₁) ((a₁ * d₁) * d₁⁻¹) = ρ c₁ d₁⁻¹ := hinv (a₁ * d₁) c₁ d₁⁻¹
    rw [mul_assoc a₁ d₁ d₁⁻¹, mul_inv_cancel, mul_one] at heq
    exact heq ▸ lt_of_semimetricDiam_lt_ofReal hdiam hc₁ hb₁
  have h₂ : ρ a₁ a₂ < δ := lt_of_semimetricDiam_lt_ofReal hdiam ha₁ ha₂
  have h₃ : ρ a₂ (a₂ * d₂ * c₂) < δ := by
    have heq : ρ ((a₂ * d₂) * d₂⁻¹) ((a₂ * d₂) * c₂) = ρ d₂⁻¹ c₂ := hinv (a₂ * d₂) d₂⁻¹ c₂
    rw [mul_assoc a₂ d₂ d₂⁻¹, mul_inv_cancel, mul_one] at heq
    exact heq ▸ lt_of_semimetricDiam_lt_ofReal hdiam hb₂ hc₂
  linarith [htri (a₁ * d₁ * c₁) a₁ (a₂ * d₂ * c₂), htri a₁ a₂ (a₂ * d₂ * c₂)]

/-- On any finite group `G`, a left-invariant measurable semimetric of diameter at least `2 * δ`
with `δ ∈ (0, 1 / 2)` cannot be covered by a single `δ`-diameter cell up to uniform measure `δ`, so
`2 ≤ minEpsEntropyCover (ProbabilityTheory.uniformOn Set.univ) ρ δ`. -/
theorem two_le_minEpsEntropyCover_uniformOn_of_diam_gt {G : Type*} [Group G] [Finite G]
    [MeasurableSpace G] {ρ : G → G → ℝ} (hinv : IsLeftInvariantSemimetric ρ)
    (hmeas : IsMeasurableSemimetric ρ) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hdiam : ENNReal.ofReal (2 * δ) ≤ semimetricDiam ρ Set.univ) :
    2 ≤ minEpsEntropyCover (ProbabilityTheory.uniformOn Set.univ) ρ δ := by
  rcases hδ with ⟨hδ0, hδ_half⟩
  have hadm := hmeas.isAdmissibleSemimetric_of_finite (ProbabilityTheory.uniformOn Set.univ)
  have hex := hadm.exists_isEpsEntropyCover hδ0
  have hpos := minEpsEntropyCover_pos hex
  by_contra hlt
  have hm1 : minEpsEntropyCover (ProbabilityTheory.uniformOn Set.univ) ρ δ = 1 := by omega
  obtain ⟨_, X₀, P, hX₀, _, huniv, hμX₀, hPdiam⟩ :=
    isEpsEntropyCover_iff.mp (hm1 ▸ isEpsEntropyCover_minEpsEntropyCover hex)
  have hX₀_card : (X₀.ncard : ℝ) < δ * (Nat.card G : ℝ) :=
    (uniformOn_univ_lt_ofReal_iff hX₀).mp hμX₀
  have hcardG_pos : (0 : ℝ) < Nat.card G := Nat.cast_pos.mpr Nat.card_pos
  have huniv_eq : X₀ ∪ P 0 = Set.univ := by
    have hU : (⋃ i : Fin 1, P i) = P 0 := by ext x; simp
    rwa [hU] at huniv
  have hcard_le : Nat.card G ≤ X₀.ncard + (P 0).ncard := by
    calc Nat.card G = (Set.univ : Set G).ncard := (Set.ncard_univ G).symm
      _ = (X₀ ∪ P 0).ncard := by rw [huniv_eq]
      _ ≤ X₀.ncard + (P 0).ncard := Set.ncard_union_le X₀ (P 0)
  have hP0_nat : Nat.card G < 2 * (P 0).ncard := by
    have hcard_r : (Nat.card G : ℝ) ≤ (X₀.ncard : ℝ) + ((P 0).ncard : ℝ) := by
      exact_mod_cast hcard_le
    have hP0_gt : (Nat.card G : ℝ) < 2 * ((P 0).ncard : ℝ) := by nlinarith
    exact_mod_cast hP0_gt
  have hdist_one : ∀ g : G, ρ g 1 < δ := fun g ↦ by
    let T : Set G := (· * g) '' P 0
    have hT_card : T.ncard = (P 0).ncard :=
      Set.ncard_image_of_injective (P 0) (mul_left_injective g)
    have hnot_disj : ¬ Disjoint (P 0) T := fun hdisj ↦ by
      have hunion_card : (P 0 ∪ T).ncard = (P 0).ncard + T.ncard :=
        Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)
      have hle_univ : (P 0 ∪ T).ncard ≤ Nat.card G := by
        simpa [Set.ncard_univ G] using
          Set.ncard_le_ncard (Set.subset_univ (P 0 ∪ T)) (Set.toFinite _)
      omega
    obtain ⟨y, hyP, x, hxP, rfl⟩ := Set.not_disjoint_iff.mp hnot_disj
    have hgx : g = x⁻¹ * (x * g) := (inv_mul_cancel_left x g).symm
    have heq : ρ (x⁻¹ * (x * g)) (x⁻¹ * x) = ρ (x * g) x := hinv x⁻¹ (x * g) x
    rw [inv_mul_cancel] at heq; rw [hgx, heq]
    exact lt_of_semimetricDiam_lt_ofReal (hPdiam 0) hyP hxP
  have hdiam_lt : semimetricDiam ρ Set.univ < ENNReal.ofReal (2 * δ) := by
    refine (semimetricDiam_lt_ofReal_iff_of_finite Set.finite_univ (by linarith)).mpr
      fun g _ h _ ↦ ?_
    linarith [hmeas.triangle g 1 h, hmeas.symm 1 h, hdist_one g, hdist_one h]
  exact not_lt_of_ge hdiam hdiam_lt

/-- Under the hypotheses of `two_le_minEpsEntropyCover_uniformOn_of_diam_gt`, the `δ`-entropy of
`(G, uniformOn Set.univ, ρ)` is at least `1`. -/
theorem one_le_epsEntropy_uniformOn_of_diam_gt {G : Type*} [Group G] [Finite G]
    [MeasurableSpace G] {ρ : G → G → ℝ} (hinv : IsLeftInvariantSemimetric ρ)
    (hmeas : IsMeasurableSemimetric ρ) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hdiam : ENNReal.ofReal (2 * δ) ≤ semimetricDiam ρ Set.univ) :
    1 ≤ epsEntropy (ProbabilityTheory.uniformOn Set.univ) ρ δ := by
  have h2 := two_le_minEpsEntropyCover_uniformOn_of_diam_gt hinv hmeas hδ hdiam
  rw [epsEntropy_def]
  calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
    _ ≤ Real.logb 2 (minEpsEntropyCover (ProbabilityTheory.uniformOn Set.univ) ρ δ) :=
      Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast h2)

end LeftInvariant

/-! ### 2. Logarithmic $\varepsilon$-entropy lower bound on $\mathrm{SL}(2, k)$ -/

section SL2Bound

/-- The explicit absolute constant `1 / 10` in the $\varepsilon$-entropy lower bound on
$\mathrm{SL}(2, k)$. -/
noncomputable def sl2EntropyConst : ℝ := 1 / 10

theorem sl2EntropyConst_def : sl2EntropyConst = 1 / 10 := by rfl

/-- Positivity of `sl2EntropyConst`. -/
theorem sl2EntropyConst_pos : 0 < sl2EntropyConst := by rw [sl2EntropyConst_def]; norm_num

private lemma log_two_lt_one : Real.log 2 < 1 := by
  have hexp : (2 : ℝ) < Real.exp 1 := by
    simpa [one_add_one_eq_two] using Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
  exact (Real.log_lt_log (by norm_num) hexp).trans_eq (Real.log_exp 1)

/-- **Logarithmic $\varepsilon$-entropy lower bound on $\mathrm{SL}(2, k)$ (`Nat.card` form).**
For any finite field `k`, any left-invariant measurable semimetric `ρ` on `SL(2, k)`, and any
`δ ∈ (0, 1 / 2)` with `ENNReal.ofReal (3 * δ) < semimetricDiam ρ Set.univ`, the `δ`-entropy of `ρ`
with respect to the uniform probability measure is at least
`sl2EntropyConst * Real.log (Nat.card k)`. -/
theorem sl2_epsEntropy_ge_natCard {k : Type*} [Field k] [Finite k] {_ : MeasurableSpace SL(2, k)}
    (ρ : SL(2, k) → SL(2, k) → ℝ) (hinv : IsLeftInvariantSemimetric ρ)
    (hmeas : IsMeasurableSemimetric ρ) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hdiam : ENNReal.ofReal (3 * δ) < semimetricDiam ρ Set.univ) :
    sl2EntropyConst * Real.log (Nat.card k) ≤
      epsEntropy (ProbabilityTheory.uniformOn Set.univ) ρ δ := by
  classical
  rcases hδ with ⟨hδ0, hδ_half⟩
  set μ : Measure SL(2, k) := ProbabilityTheory.uniformOn Set.univ
  set q : ℕ := Nat.card k
  have hq_gt1 : 1 < q := Finite.one_lt_card
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (lt_trans Nat.zero_lt_one hq_gt1)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt1 : Real.log 2 < 1 := log_two_lt_one
  have hadm := hmeas.isAdmissibleSemimetric_of_finite μ
  set m : ℕ := minEpsEntropyCover μ ρ δ
  have hex := hadm.exists_isEpsEntropyCover hδ0
  have hm_cov : IsEpsEntropyCover μ ρ δ m := isEpsEntropyCover_minEpsEntropyCover hex
  have hm_pos : 0 < m := minEpsEntropyCover_pos hex
  have hdiam2 : ENNReal.ofReal (2 * δ) ≤ semimetricDiam ρ Set.univ :=
    (ENNReal.ofReal_le_ofReal (by linarith)).trans hdiam.le
  by_cases hq_small : q ≤ 256
  · have hent1 : 1 ≤ epsEntropy μ ρ δ :=
      one_le_epsEntropy_uniformOn_of_diam_gt hinv hmeas ⟨hδ0, hδ_half⟩ hdiam2
    have hlogq_le : Real.log (q : ℝ) ≤ 8 * Real.log 2 := by
      calc Real.log (q : ℝ) ≤ Real.log (256 : ℝ) :=
            Real.log_le_log hq_pos (by exact_mod_cast hq_small)
        _ = Real.log ((2 : ℝ) ^ 8) := by norm_num
        _ = 8 * Real.log 2 := by rw [Real.log_pow]; norm_num
    rw [sl2EntropyConst_def]; linarith
  · push Not at hq_small
    let _ : Fintype k := Fintype.ofFinite k
    let _ : Fintype SL(2, k) := Fintype.ofFinite SL(2, k)
    obtain ⟨_, X₀, P, hX₀, _, huniv, hμX₀, hPdiam⟩ := isEpsEntropyCover_iff.mp hm_cov
    have hX₀_card : (X₀.ncard : ℝ) < δ * (Nat.card SL(2, k) : ℝ) :=
      (uniformOn_univ_lt_ofReal_iff hX₀).mp hμX₀
    have hcard_union : Nat.card SL(2, k) ≤ X₀.ncard + ∑ i : Fin m, (P i).ncard := by
      have huniv_fin : (Finset.univ : Finset SL(2, k)) =
          X₀.toFinset ∪ Finset.univ.biUnion fun i : Fin m ↦ (P i).toFinset := by
        ext g
        have hg : g ∈ X₀ ∪ ⋃ i : Fin m, P i := huniv ▸ Set.mem_univ g
        simpa using hg
      have hle_fin : Fintype.card SL(2, k) ≤
          X₀.toFinset.card + ∑ i : Fin m, (P i).toFinset.card := by
        calc Fintype.card SL(2, k) = (Finset.univ : Finset SL(2, k)).card := Finset.card_univ.symm
          _ = (X₀.toFinset ∪ Finset.univ.biUnion fun i : Fin m ↦ (P i).toFinset).card := by
              rw [huniv_fin]
          _ ≤ X₀.toFinset.card + (Finset.univ.biUnion fun i : Fin m ↦ (P i).toFinset).card :=
              Finset.card_union_le _ _
          _ ≤ X₀.toFinset.card + ∑ i : Fin m, (P i).toFinset.card :=
              Nat.add_le_add_left Finset.card_biUnion_le _
      simpa [Nat.card_eq_fintype_card, Set.ncard_eq_toFinset_card'] using hle_fin
    obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ
      (fun i : Fin m ↦ (P i).ncard) (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm_pos⟩⟩)
    have hsum_le : (∑ i : Fin m, (P i).ncard) ≤ m * (P i₀).ncard :=
      (Finset.sum_le_sum fun i hi ↦ hi₀_max i hi).trans_eq (by simp)
    set A : Set SL(2, k) := P i₀
    have hG_pos : (0 : ℝ) < Nat.card SL(2, k) := Nat.cast_pos.mpr Nat.card_pos
    have hA_gt : (Nat.card SL(2, k) : ℝ) < 2 * (m : ℝ) * (A.ncard : ℝ) := by
      have hcard_r : (Nat.card SL(2, k) : ℝ) ≤ (X₀.ncard : ℝ) + (m : ℝ) * (A.ncard : ℝ) := by
        exact_mod_cast hcard_union.trans (Nat.add_le_add_left hsum_le _)
      nlinarith
    have hA_pos : (0 : ℝ) < A.ncard := by
      by_contra hle; push Not at hle
      have hA0 : (A.ncard : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
      rw [hA0, mul_zero] at hA_gt; linarith
    have hA_inv_card : A⁻¹.ncard = A.ncard := by
      rw [← Set.image_inv_eq_inv, Set.ncard_image_of_injective A inv_injective]
    have hne_univ : A * A⁻¹ * A ≠ Set.univ := fun heq ↦ by
      have hlt := semimetricDiam_mul_inv_mul_lt_of_finite hmeas.triangle hinv hδ0 (hPdiam i₀)
      exact not_lt_of_ge hdiam.le (heq ▸ hlt)
    have hq_fintype : Fintype.card k = q := (Nat.card_eq_fintype_card (α := k)).symm
    have hgowers : (((q - 1) / 2 : ℕ) : ℝ) * (A.ncard : ℝ) ^ 3 ≤ (Nat.card SL(2, k) : ℝ) ^ 3 := by
      by_contra hgt; push Not at hgt
      refine hne_univ (sl2_mul_mul_eq_univ_of_natCard_lt ?_)
      rw [hq_fintype, hA_inv_card]
      linarith [show (((q - 1) / 2 : ℕ) : ℝ) * A.ncard * A.ncard * A.ncard =
        (((q - 1) / 2 : ℕ) : ℝ) * (A.ncard : ℝ) ^ 3 by ring]
    have hcube_lt : (Nat.card SL(2, k) : ℝ) ^ 3 < 8 * (m : ℝ) ^ 3 * (A.ncard : ℝ) ^ 3 := by
      have hpow := pow_lt_pow_left₀ hA_gt hG_pos.le (by norm_num : 3 ≠ 0)
      linarith [show (2 * (m : ℝ) * (A.ncard : ℝ)) ^ 3 =
        8 * (m : ℝ) ^ 3 * (A.ncard : ℝ) ^ 3 by ring]
    have hhalf_lt : (q - 1) / 2 < 8 * m ^ 3 := by
      have hmul := hgowers.trans_lt hcube_lt
      exact_mod_cast lt_of_mul_lt_mul_right hmul (pow_nonneg hA_pos.le 3)
    have hm_ge3 : 3 ≤ m := by
      by_contra hm_lt3
      have hm3_le : m ^ 3 ≤ 8 := (Nat.pow_le_pow_left (by omega : m ≤ 2) 3).trans (by decide)
      omega
    have hm3_ge27 : 27 ≤ m ^ 3 := (by decide : 27 = 3 ^ 3) ▸ Nat.pow_le_pow_left hm_ge3 3
    have hq_le_m6 : q ≤ m ^ 6 := by
      have hq_le16 : q ≤ 16 * m ^ 3 := by omega
      have h16_le : 16 * m ^ 3 ≤ m ^ 3 * m ^ 3 :=
        Nat.mul_le_mul_right (m ^ 3) (show 16 ≤ m ^ 3 by omega)
      exact hq_le16.trans (h16_le.trans_eq (by ring))
    have hlog_le : Real.log (q : ℝ) ≤ 6 * Real.log (m : ℝ) := by
      calc Real.log (q : ℝ) ≤ Real.log ((m ^ 6 : ℕ) : ℝ) :=
            Real.log_le_log hq_pos (by exact_mod_cast hq_le_m6)
        _ = 6 * Real.log (m : ℝ) := by push_cast; rw [Real.log_pow]; norm_num
    rw [sl2EntropyConst_def, epsEntropy_def, Real.logb, le_div_iff₀ hlog2_pos]
    nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ q by exact_mod_cast hq_gt1.le)]

/-- **Logarithmic $\varepsilon$-entropy lower bound on $\mathrm{SL}(2, k)$ (`Fintype.card`
form).** -/
theorem sl2_epsEntropy_ge {k : Type*} [Field k] [Fintype k] {_ : MeasurableSpace SL(2, k)}
    (ρ : SL(2, k) → SL(2, k) → ℝ) (hinv : IsLeftInvariantSemimetric ρ)
    (hmeas : IsMeasurableSemimetric ρ) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hdiam : ENNReal.ofReal (3 * δ) < semimetricDiam ρ Set.univ) :
    sl2EntropyConst * Real.log (Fintype.card k) ≤
      epsEntropy (ProbabilityTheory.uniformOn Set.univ) ρ δ := by
  rw [← Nat.card_eq_fintype_card]
  exact sl2_epsEntropy_ge_natCard ρ hinv hmeas hδ hdiam

/-- **Existence of an absolute logarithmic $\varepsilon$-entropy constant on $\mathrm{SL}(2, k)$.**
There exists an absolute constant `c > 0` such that for every finite field `k`, every
left-invariant measurable semimetric `ρ` on `SL(2, k)`, and every `δ ∈ (0, 1 / 2)` with diameter
exceeding `3 * δ`, the `δ`-entropy of `ρ` with respect to the uniform probability measure on
`SL(2, k)` is at least `c * Real.log (Fintype.card k)`. -/
theorem exists_const_sl2_epsEntropy_ge.{u} :
    ∃ c : ℝ, 0 < c ∧
      ∀ {k : Type u} [Field k] [Fintype k] [MeasurableSpace SL(2, k)]
        (ρ : SL(2, k) → SL(2, k) → ℝ),
        IsLeftInvariantSemimetric ρ → IsMeasurableSemimetric ρ →
        ∀ {δ : ℝ}, δ ∈ Set.Ioo (0 : ℝ) (1 / 2) →
        ENNReal.ofReal (3 * δ) < semimetricDiam ρ Set.univ →
        c * Real.log (Fintype.card k) ≤
          epsEntropy (ProbabilityTheory.uniformOn Set.univ) ρ δ := by
  refine ⟨sl2EntropyConst, sl2EntropyConst_pos, ?_⟩
  intro k _ _ _ ρ hinv hmeas δ hδ hdiam
  exact sl2_epsEntropy_ge ρ hinv hmeas hδ hdiam

end SL2Bound

/-! ### 3. Prime-order unipotent generator and cardinality bounds on $\mathrm{SL}(2, k)$ -/

/-- On a finite type `α`, if `p` is prime and `σ : Equiv.Perm α` satisfies `σ ^ p = 1` and moves
every point, then `σ.cycleType` consists exclusively of `Fintype.card α / p` cycles of length
`p`. -/
theorem cycleType_eq_replicate_of_pow_prime_eq_one {α : Type*} [Fintype α] [DecidableEq α]
    {p : ℕ} (hp : p.Prime) {σ : Equiv.Perm α} (hpow : σ ^ p = 1) (hmove : ∀ x : α, σ x ≠ x) :
    σ.cycleType = Multiset.replicate (Fintype.card α / p) p := by
  have hsupp : σ.support = Finset.univ := by ext x; simp [Equiv.Perm.mem_support, hmove x]
  have hall_eq_p : ∀ c ∈ σ.cycleType, c = p := fun c hc ↦ by
    have hc_ge2 : 2 ≤ c := two_le_of_mem_cycleType hc
    have hc_dvd : c ∣ p := (dvd_of_mem_cycleType hc).trans (orderOf_dvd_of_pow_eq_one hpow)
    exact (hp.dvd_iff_eq (by omega)).mp hc_dvd |>.symm
  have hrep : σ.cycleType = Multiset.replicate σ.cycleType.card p :=
    Multiset.eq_replicate.mpr ⟨rfl, hall_eq_p⟩
  have hsum : σ.cycleType.card * p = Fintype.card α := by
    calc σ.cycleType.card * p = (Multiset.replicate σ.cycleType.card p).sum :=
          (Multiset.sum_replicate σ.cycleType.card p).symm
      _ = σ.cycleType.sum := by rw [← hrep]
      _ = Fintype.card α := by rw [sum_cycleType, hsupp, Finset.card_univ]
  rw [← hsum, Nat.mul_div_cancel _ hp.pos, ← hrep]

/-- The upper elementary unipotent matrix
$g_0 = \bigl(\begin{smallmatrix} 1 & 1 \\ 0 & 1 \end{smallmatrix}\bigr) \in \mathrm{SL}(2, k)$. -/
def upperTransvectionOne (k : Type*) [Field k] : SL(2, k) :=
  transvection (zero_ne_one' (Fin 2)) (1 : k)

theorem upperTransvectionOne_def (k : Type*) [Field k] :
    upperTransvectionOne k = transvection (zero_ne_one' (Fin 2)) (1 : k) := by rfl

/-- Natural-number powers of `upperTransvectionOne k` add in the upper-right entry. -/
theorem upperTransvectionOne_pow (k : Type*) [Field k] (n : ℕ) :
    upperTransvectionOne k ^ n = transvection (zero_ne_one' (Fin 2)) (n : k) := by
  induction n with
  | zero => simp [transvection_coeff_zero]
  | succ n ih =>
    rw [pow_succ, ih, upperTransvectionOne_def, ← transvection_add, Nat.cast_add, Nat.cast_one]

/-- `upperTransvectionOne k` is distinct from the identity in `SL(2, k)`. -/
theorem upperTransvectionOne_ne_one (k : Type*) [Field k] :
    upperTransvectionOne k ≠ 1 := by
  intro h
  have h01 : ((upperTransvectionOne k : SL(2, k)) : Matrix (Fin 2) (Fin 2) k) 0 1 =
      ((1 : SL(2, k)) : Matrix (Fin 2) (Fin 2) k) 0 1 := by rw [h]
  simp [upperTransvectionOne_def, transvection_coe] at h01

/-- Over a field `k` of prime characteristic `p`, `upperTransvectionOne k` has order `p`. -/
theorem orderOf_upperTransvectionOne (k : Type*) [Field k] {p : ℕ} [CharP k p] (hp : p.Prime) :
    orderOf (upperTransvectionOne k) = p := by
  have _ : Fact p.Prime := ⟨hp⟩
  refine orderOf_eq_prime ?_ (upperTransvectionOne_ne_one k)
  rw [upperTransvectionOne_pow, CharP.cast_eq_zero k p, transvection_coeff_zero]

/-- Over a field `k` of prime characteristic `p`, `p` divides `Nat.card SL(2, k)`. -/
theorem char_dvd_natCard_sl2 (k : Type*) [Field k] {p : ℕ} [CharP k p] (hp : p.Prime) :
    p ∣ Nat.card SL(2, k) :=
  orderOf_upperTransvectionOne k hp ▸ orderOf_dvd_natCard (upperTransvectionOne k)

/-- Injectivity of the upper transvection subgroup yields `Nat.card k ≤ Nat.card SL(2, k)`. -/
theorem natCard_le_natCard_sl2 (k : Type*) [Field k] :
    Nat.card k ≤ Nat.card SL(2, k) := by
  rcases finite_or_infinite k with _ | _
  · refine Nat.card_le_card_of_injective (fun x : k ↦ transvection (zero_ne_one' (Fin 2)) x)
      fun x y hxy ↦ ?_
    simpa [transvection_coe] using congr_fun (congr_fun (congrArg Subtype.val hxy) 0) 1
  · simp [Nat.card_eq_zero_of_infinite]

/-- Embedding `SL(2, k)` into `2 × 2` matrices yields `Nat.card SL(2, k) ≤ Nat.card k ^ 4`. -/
theorem natCard_sl2_le_pow_four (k : Type*) [Field k] [Finite k] :
    Nat.card SL(2, k) ≤ Nat.card k ^ 4 := by
  classical
  let _ : Fintype k := Fintype.ofFinite k
  have hle : Nat.card SL(2, k) ≤ Nat.card (Matrix (Fin 2) (Fin 2) k) :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have hmat : Nat.card (Matrix (Fin 2) (Fin 2) k) = Nat.card k ^ 4 := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    change Fintype.card (Fin 2 → Fin 2 → k) = Fintype.card k ^ 4
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin]; ring
  exact hle.trans_eq hmat

/-- Double-logarithmic growth comparison: for any finite field `k` with `m = Nat.card SL(2, k)`,
`Real.log (Real.log (Fintype.card (Equiv.Perm (Fin m)))) ≤ 7 * Real.log (Nat.card k)`. -/
theorem log_log_card_perm_sl2_le (k : Type*) [Field k] [Finite k] :
    Real.log (Real.log (Fintype.card (Equiv.Perm (Fin (Nat.card SL(2, k)))))) ≤
      7 * Real.log (Nat.card k) := by
  set q : ℕ := Nat.card k
  set m : ℕ := Nat.card SL(2, k)
  have hq_ge2 : 2 ≤ q := Finite.one_lt_card
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hlogq_nonneg : 0 ≤ Real.log (q : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
  have hm_le : m ≤ q ^ 4 := natCard_sl2_le_pow_four k
  have hfact_pos : 1 ≤ m.factorial := Nat.factorial_pos m
  have hfact_le : m.factorial ≤ q ^ (4 * q ^ 4) := by
    have hq4_pos : 0 < q ^ 4 := Nat.pow_pos (by omega)
    calc m.factorial ≤ m ^ m := Nat.factorial_le_pow m
      _ ≤ (q ^ 4) ^ m := Nat.pow_le_pow_left hm_le m
      _ ≤ (q ^ 4) ^ (q ^ 4) := Nat.pow_le_pow_right hq4_pos hm_le
      _ = q ^ (4 * q ^ 4) := (Nat.pow_mul q 4 (q ^ 4)).symm
  rw [Fintype.card_perm, Fintype.card_fin]
  have hlog_nonneg : 0 ≤ Real.log (m.factorial : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hfact_pos)
  rcases le_or_gt (Real.log (m.factorial : ℝ)) 1 with hle1 | hgt1
  · exact (Real.log_nonpos hlog_nonneg hle1).trans (by positivity)
  · have hlog_le : Real.log (m.factorial : ℝ) ≤ (q : ℝ) ^ 7 := by
      have h1 : Real.log (m.factorial : ℝ) ≤ (4 * (q : ℝ) ^ 4) * Real.log (q : ℝ) := by
        calc Real.log (m.factorial : ℝ)
            ≤ Real.log ((q ^ (4 * q ^ 4) : ℕ) : ℝ) :=
              Real.log_le_log (by exact_mod_cast hfact_pos) (by exact_mod_cast hfact_le)
          _ = (4 * (q : ℝ) ^ 4) * Real.log (q : ℝ) := by
              push_cast; rw [Real.log_pow]; push_cast; ring
      have hlogq_le_q : Real.log (q : ℝ) ≤ (q : ℝ) :=
        (Real.log_le_sub_one_of_pos hq_pos).trans (by linarith)
      have h4_le_q2 : (4 : ℝ) ≤ (q : ℝ) ^ 2 := by
        have hq_r : (2 : ℝ) ≤ q := by exact_mod_cast hq_ge2
        nlinarith
      calc Real.log (m.factorial : ℝ)
          ≤ (4 * (q : ℝ) ^ 4) * Real.log (q : ℝ) := h1
        _ ≤ ((q : ℝ) ^ 2 * (q : ℝ) ^ 4) * (q : ℝ) := by gcongr
        _ = (q : ℝ) ^ 7 := by ring
    calc Real.log (Real.log (m.factorial : ℝ))
        ≤ Real.log ((q : ℝ) ^ 7) := Real.log_le_log (by linarith) hlog_le
      _ = 7 * Real.log (q : ℝ) := by rw [Real.log_pow]; norm_num

/-- **Cycle-conjugacy embedding of $\mathrm{SL}(2, k)$ into $\mathrm{Perm}\,\beta$.**
Over a finite field `k` of prime characteristic `p`, for any finite type `β` with
`Fintype.card β = Nat.card SL(2, k)` and any fixed-point-free permutation `σ : Equiv.Perm β`
satisfying `σ ^ p = 1`, there exists an injective group homomorphism
`τ : SL(2, k) →* Equiv.Perm β` sending `upperTransvectionOne k` to `σ`. -/
theorem exists_injective_monoidHom_perm_of_pow_prime_eq_one {k β : Type*}
    [Field k] [Finite k] [Fintype β] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hcard : Fintype.card β = Nat.card SL(2, k)) {σ : Equiv.Perm β}
    (hpow : σ ^ p = 1) (hmove : ∀ y : β, σ y ≠ y) :
    ∃ τ : SL(2, k) →* Equiv.Perm β,
      Function.Injective τ ∧ τ (upperTransvectionOne k) = σ := by
  classical
  let _ : Fintype SL(2, k) := Fintype.ofFinite SL(2, k)
  have hcard' : Fintype.card SL(2, k) = Fintype.card β := by
    rw [hcard, Nat.card_eq_fintype_card]
  let e₀ : SL(2, k) ≃ β := Fintype.equivOfCardEq hcard'
  let reg : SL(2, k) →* Equiv.Perm β :=
    (Equiv.permCongrHom e₀).toMonoidHom.comp (MulAction.toPermHom SL(2, k) SL(2, k))
  have hreg_inj : Function.Injective reg := by
    refine (Equiv.permCongr e₀).injective.comp fun g₁ g₂ hg ↦ ?_
    simpa [MulAction.toPermHom_apply, MulAction.toPerm_apply] using Equiv.congr_fun hg 1
  set σ₀ : Equiv.Perm β := reg (upperTransvectionOne k)
  have hσ₀_pow : σ₀ ^ p = 1 := by
    rw [← map_pow, upperTransvectionOne_pow, CharP.cast_eq_zero k p,
      transvection_coeff_zero, map_one]
  have hσ₀_move : ∀ y : β, σ₀ y ≠ y := fun y hfix ↦ by
    have h1 : upperTransvectionOne k * e₀.symm y = 1 * e₀.symm y := by
      rw [one_mul]; apply e₀.injective
      simpa [σ₀, reg, Equiv.permCongr_apply, MulAction.toPerm_apply] using hfix
    exact upperTransvectionOne_ne_one k (mul_right_cancel h1)
  have hct : σ.cycleType = σ₀.cycleType := by
    rw [cycleType_eq_replicate_of_pow_prime_eq_one hp hpow hmove,
      cycleType_eq_replicate_of_pow_prime_eq_one hp hσ₀_pow hσ₀_move]
  obtain ⟨c, hc⟩ := isConj_iff.mp (Equiv.Perm.isConj_iff_cycleType_eq.mpr hct.symm)
  refine ⟨(MulAut.conj c).toMonoidHom.comp reg, (MulAut.conj c).injective.comp hreg_inj, ?_⟩
  simpa [MulAut.conj_apply] using hc

/-! ### 4. Commuting block cycles $\sigma_0, \sigma_1, \sigma_2$ and embeddings $\tau_1, \tau_2$ -/

section BlockCycles

private def blockEmb (p m : ℕ) : Fin (m / p) × Fin p ↪ Fin m :=
  finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb (Nat.div_mul_le_self m p))

private lemma val_blockEmb (p m : ℕ) (j : Fin (m / p)) (i : Fin p) :
    (blockEmb p m (j, i) : ℕ) = i.1 + p * j.1 := rfl

private lemma surjective_blockEmb {p m : ℕ} (hdvd : p ∣ m) :
    Function.Surjective (blockEmb p m) := by
  refine ((Fintype.bijective_iff_injective_and_card (blockEmb p m)).mpr
    ⟨(blockEmb p m).injective, ?_⟩).2
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
    Nat.div_mul_cancel hdvd]

private noncomputable def blockPermHom (p m : ℕ) :
    (Fin (m / p) → Equiv.Perm (Fin p)) →* Equiv.Perm (Fin m) :=
  (viaEmbeddingHom (blockEmb p m)).comp
    { toFun := Equiv.prodCongrRight
      map_one' := by ext ⟨j, i⟩ <;> rfl
      map_mul' := fun _ _ ↦ by ext ⟨j, i⟩ <;> rfl }

private lemma blockPermHom_apply_blockEmb (p m : ℕ) (f : Fin (m / p) → Equiv.Perm (Fin p))
    (j : Fin (m / p)) (i : Fin p) :
    blockPermHom p m f (blockEmb p m (j, i)) = blockEmb p m (j, f j i) :=
  viaEmbedding_apply (Equiv.prodCongrRight f) (blockEmb p m) (j, i)

private lemma finRotate_pow_self (p : ℕ) : finRotate p ^ p = 1 := by
  rcases p with _ | _ | n
  · simp
  · ext i; fin_cases i; rfl
  · have _ : NeZero (n + 2) := ⟨by omega⟩
    ext i
    have hval : ∀ r : ℕ, ((finRotate (n + 2) ^ r) i : ℕ) = (i.1 + r) % (n + 2) := fun r ↦ by
      induction r with
      | zero => exact (Nat.mod_eq_of_lt i.isLt).symm
      | succ r ih =>
        rw [pow_succ', Perm.mul_apply, finRotate_apply, Fin.val_add, ih, Fin.val_one,
          Nat.mod_add_mod, Nat.add_assoc]
    exact (hval (n + 2)).trans ((Nat.add_mod_right i.1 (n + 2)).trans (Nat.mod_eq_of_lt i.isLt))

private lemma finRotate_ne_self {p : ℕ} (hp : 2 ≤ p) (i : Fin p) : finRotate p i ≠ i := by
  rcases p with _ | _ | n
  · omega
  · omega
  · exact mem_support.mp (by simp [support_finRotate])

private lemma finRotate_sq_ne_self {p : ℕ} (hp : 3 ≤ p) (i : Fin p) :
    (finRotate p ^ 2) i ≠ i := by
  rcases p with _ | _ | _ | n
  · omega
  · omega
  · omega
  · have _ : NeZero (n + 3) := ⟨by omega⟩
    intro hEq
    have hstep : ((finRotate (n + 3) ^ 2) i : ℕ) = (i.1 + 2) % (n + 3) := by
      rw [sq, Perm.mul_apply, finRotate_apply, finRotate_apply]
      simp [Fin.val_add, Nat.add_assoc]
    have hval : (i.1 + 2) % (n + 3) = i.1 := hstep ▸ congrArg Fin.val hEq
    have hi_lt : i.1 < n + 3 := i.isLt
    rcases lt_or_ge (i.1 + 2) (n + 3) with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt] at hval; omega
    · rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)] at hval; omega

/-- Canonical embedding of the finite symmetric group `Equiv.Perm (Fin m)` into the finitary
symmetric group `Equiv.Perm.finitary ℕ`, extending permutations by the identity on `[m, ∞)`. -/
noncomputable def finPermToFinitary (m : ℕ) : Equiv.Perm (Fin m) →* Equiv.Perm.finitary ℕ where
  toFun σ := ⟨viaEmbeddingHom Fin.valEmbedding σ, mem_finitary.mpr <|
    TauCeti.finite_compl_fixedBy_of_eventually_eq_self ⟨m, fun n hn ↦ by
      refine viaEmbedding_apply_of_notMem σ Fin.valEmbedding n ?_
      rintro ⟨i, rfl⟩; exact i.isLt.not_ge hn⟩⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' σ τ := Subtype.ext (map_mul _ σ τ)

theorem finPermToFinitary_def (m : ℕ) (σ : Equiv.Perm (Fin m)) :
    (finPermToFinitary m σ : Equiv.Perm ℕ) = viaEmbeddingHom Fin.valEmbedding σ := by rfl

@[simp, grind =]
theorem finPermToFinitary_apply_lt {m : ℕ} (σ : Equiv.Perm (Fin m)) {n : ℕ} (hn : n < m) :
    (finPermToFinitary m σ : Equiv.Perm ℕ) n = (σ ⟨n, hn⟩ : ℕ) :=
  viaEmbedding_apply σ Fin.valEmbedding ⟨n, hn⟩

@[simp, grind =]
theorem finPermToFinitary_apply_ge {m : ℕ} (σ : Equiv.Perm (Fin m)) {n : ℕ} (hn : m ≤ n) :
    (finPermToFinitary m σ : Equiv.Perm ℕ) n = n := by
  refine viaEmbedding_apply_of_notMem σ Fin.valEmbedding n ?_
  rintro ⟨i, rfl⟩; exact i.isLt.not_ge hn

/-- `finPermToFinitary m` is injective for every `m : ℕ`. -/
theorem finPermToFinitary_injective (m : ℕ) : Function.Injective (finPermToFinitary m) :=
  Function.Injective.of_comp (f := Subtype.val) (viaEmbeddingHom_injective Fin.valEmbedding)

/-- The cyclic permutation $\sigma^0 = (0, 1, \dots, p - 1)$ inside `Equiv.Perm.finitary ℕ`,
independent of the ambient finite degree $m_q$. -/
noncomputable def sigmaZeroFinitary (p : ℕ) : Equiv.Perm.finitary ℕ :=
  finPermToFinitary p (finRotate p)

theorem sigmaZeroFinitary_def (p : ℕ) :
    sigmaZeroFinitary p = finPermToFinitary p (finRotate p) := by rfl

/-- For every prime `p`, `sigmaZeroFinitary p` has order `p` in `Equiv.Perm.finitary ℕ`. -/
theorem orderOf_sigmaZeroFinitary {p : ℕ} (hp : p.Prime) :
    orderOf (sigmaZeroFinitary p) = p := by
  have _ : Fact p.Prime := ⟨hp⟩
  rw [sigmaZeroFinitary_def,
    orderOf_injective (finPermToFinitary p) (finPermToFinitary_injective p)]
  refine orderOf_eq_prime (finRotate_pow_self p) fun h1 ↦ ?_
  exact finRotate_ne_self hp.two_le ⟨0, hp.pos⟩ (Equiv.congr_fun h1 ⟨0, hp.pos⟩)

/-- The permutation $\sigma_0 \in S_m$ rotating the first block `[0, p)` by `finRotate p` and fixing
all remaining indices. -/
noncomputable def sigmaZeroPerm (p m : ℕ) : Equiv.Perm (Fin m) :=
  blockPermHom p m (fun j ↦ if (j : ℕ) = 0 then finRotate p else 1)

/-- The permutation $\sigma_1 \in S_m$ acting as `(finRotate p) ^ 2` on the first $p$-block and as
`finRotate p` on each subsequent $p$-block. -/
noncomputable def sigmaOnePerm (p m : ℕ) : Equiv.Perm (Fin m) :=
  blockPermHom p m (fun j ↦ if (j : ℕ) = 0 then finRotate p ^ 2 else finRotate p)

/-- The permutation $\sigma_2 \in S_m$ acting as `(finRotate p)⁻¹` on every $p$-block. -/
noncomputable def sigmaTwoPerm (p m : ℕ) : Equiv.Perm (Fin m) :=
  blockPermHom p m (fun _ ↦ (finRotate p)⁻¹)

/-- Exact algebraic factorization $\sigma_0 \sigma_1^{-1} = \sigma_2$ in `Equiv.Perm (Fin m)`. -/
theorem sigmaZeroPerm_mul_sigmaOnePerm_inv (p m : ℕ) :
    sigmaZeroPerm p m * (sigmaOnePerm p m)⁻¹ = sigmaTwoPerm p m := by
  change blockPermHom p m _ * (blockPermHom p m _)⁻¹ = blockPermHom p m _
  rw [← map_inv, ← map_mul]; congr 1; ext j : 1
  change (if (j : ℕ) = 0 then finRotate p else 1) *
    (if (j : ℕ) = 0 then finRotate p ^ 2 else finRotate p)⁻¹ = (finRotate p)⁻¹
  split_ifs <;> group

/-- `sigmaZeroPerm p m` and `sigmaOnePerm p m` commute. -/
theorem commute_sigmaZeroPerm_sigmaOnePerm (p m : ℕ) :
    Commute (sigmaZeroPerm p m) (sigmaOnePerm p m) := by
  refine Commute.map ?_ (blockPermHom p m)
  rw [commute_iff_eq]; ext j : 1; simp only [Pi.mul_apply]; split_ifs <;> group

/-- `sigmaZeroPerm p m` and `sigmaTwoPerm p m` commute. -/
theorem commute_sigmaZeroPerm_sigmaTwoPerm (p m : ℕ) :
    Commute (sigmaZeroPerm p m) (sigmaTwoPerm p m) := by
  refine Commute.map ?_ (blockPermHom p m)
  rw [commute_iff_eq]; ext j : 1; simp only [Pi.mul_apply]; split_ifs <;> group

/-- `sigmaOnePerm p m` and `sigmaTwoPerm p m` commute. -/
theorem commute_sigmaOnePerm_sigmaTwoPerm (p m : ℕ) :
    Commute (sigmaOnePerm p m) (sigmaTwoPerm p m) := by
  refine Commute.map ?_ (blockPermHom p m)
  rw [commute_iff_eq]; ext j : 1; simp only [Pi.mul_apply]; split_ifs <;> group

/-- `(sigmaZeroPerm p m) ^ p = 1` for all `p m : ℕ`. -/
@[simp]
theorem sigmaZeroPerm_pow_self (p m : ℕ) : sigmaZeroPerm p m ^ p = 1 := by
  change (blockPermHom p m _) ^ p = 1; rw [← map_pow]; convert map_one (blockPermHom p m)
  ext j : 1; simp only [Pi.pow_apply, Pi.one_apply]; split_ifs <;> simp [finRotate_pow_self]

/-- `(sigmaOnePerm p m) ^ p = 1` for all `p m : ℕ`. -/
@[simp]
theorem sigmaOnePerm_pow_self (p m : ℕ) : sigmaOnePerm p m ^ p = 1 := by
  change (blockPermHom p m _) ^ p = 1; rw [← map_pow]; convert map_one (blockPermHom p m)
  ext j : 1; simp only [Pi.pow_apply, Pi.one_apply]; split_ifs
  · rw [← pow_mul, mul_comm, pow_mul, finRotate_pow_self, one_pow]
  · exact finRotate_pow_self p

/-- `(sigmaTwoPerm p m) ^ p = 1` for all `p m : ℕ`. -/
@[simp]
theorem sigmaTwoPerm_pow_self (p m : ℕ) : sigmaTwoPerm p m ^ p = 1 := by
  change (blockPermHom p m _) ^ p = 1; rw [← map_pow]; convert map_one (blockPermHom p m)
  ext j : 1; simp only [Pi.pow_apply, Pi.one_apply, inv_pow, finRotate_pow_self, inv_one]

/-- When `p ≤ m` and `0 < p`, pushing `sigmaZeroPerm p m` into `Equiv.Perm.finitary ℕ` yields the
degree-independent cycle `sigmaZeroFinitary p`. -/
theorem finPermToFinitary_sigmaZeroPerm {p m : ℕ} (hp : 0 < p) (hpm : p ≤ m) :
    finPermToFinitary m (sigmaZeroPerm p m) = sigmaZeroFinitary p := by
  apply Subtype.ext; ext n
  have hdiv_pos : 0 < m / p := Nat.div_pos hpm hp
  rcases lt_or_ge n p with hnp | hnp
  · have hnm : n < m := hnp.trans_le hpm
    rw [finPermToFinitary_apply_lt _ hnm, sigmaZeroFinitary_def, finPermToFinitary_apply_lt _ hnp]
    have hidx : (⟨n, hnm⟩ : Fin m) = blockEmb p m (⟨0, hdiv_pos⟩, ⟨n, hnp⟩) := by
      ext; simp [val_blockEmb]
    rw [hidx]; change (blockPermHom p m _ (blockEmb p m _) : ℕ) = _
    rw [blockPermHom_apply_blockEmb]; simp [val_blockEmb]
  · rw [sigmaZeroFinitary_def, finPermToFinitary_apply_ge _ hnp]
    rcases lt_or_ge n m with hnm | hnm
    · rw [finPermToFinitary_apply_lt _ hnm]
      by_cases hmem : (⟨n, hnm⟩ : Fin m) ∈ _root_.Set.range (blockEmb p m)
      · rcases hmem with ⟨⟨j, i⟩, hji⟩
        have hval := congrArg Fin.val hji; simp only [val_blockEmb] at hval
        have hj_ne0 : (j : ℕ) ≠ 0 := fun hj0 ↦ by
          rw [hj0, mul_zero, add_zero] at hval; have := i.isLt; omega
        rw [← hji]; change (blockPermHom p m _ (blockEmb p m _) : ℕ) = _
        rw [blockPermHom_apply_blockEmb]; simp [hj_ne0, val_blockEmb, hval]
      · exact congrArg Fin.val (viaEmbedding_apply_of_notMem _ (blockEmb p m) ⟨n, hnm⟩ hmem)
    · exact finPermToFinitary_apply_ge _ hnm

/-- When `p ∣ m` and `p` is an odd prime, `sigmaOnePerm p m` moves every element of `Fin m`. -/
theorem sigmaOnePerm_ne_self {p m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hdvd : p ∣ m) (x : Fin m) :
    sigmaOnePerm p m x ≠ x := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  obtain ⟨⟨j, i⟩, rfl⟩ := surjective_blockEmb hdvd x
  change blockPermHom p m _ (blockEmb p m (j, i)) ≠ blockEmb p m (j, i)
  rw [blockPermHom_apply_blockEmb]; intro hEq
  have hij := congrArg Prod.snd ((blockEmb p m).injective hEq)
  dsimp only at hij
  split_ifs at hij with hj0
  · exact finRotate_sq_ne_self hp3 i hij
  · exact finRotate_ne_self hp.two_le i hij

/-- When `p ∣ m` and `2 ≤ p`, `sigmaTwoPerm p m` moves every element of `Fin m`. -/
theorem sigmaTwoPerm_ne_self {p m : ℕ} (hp : 2 ≤ p) (hdvd : p ∣ m) (x : Fin m) :
    sigmaTwoPerm p m x ≠ x := by
  obtain ⟨⟨j, i⟩, rfl⟩ := surjective_blockEmb hdvd x
  change blockPermHom p m _ (blockEmb p m (j, i)) ≠ blockEmb p m (j, i)
  rw [blockPermHom_apply_blockEmb]; intro hEq
  have hij := congrArg Prod.snd ((blockEmb p m).injective hEq)
  dsimp only at hij
  have hij' : finRotate p i = i := by
    calc finRotate p i = finRotate p ((finRotate p)⁻¹ i) := by rw [hij]
      _ = (finRotate p * (finRotate p)⁻¹) i := rfl
      _ = i := by rw [mul_inv_cancel, Perm.one_apply]
  exact finRotate_ne_self hp i hij'

/-- Order of `sigmaZeroPerm p m` for prime `p ≤ m`. -/
theorem orderOf_sigmaZeroPerm {p m : ℕ} (hp : p.Prime) (hpm : p ≤ m) :
    orderOf (sigmaZeroPerm p m) = p := by
  rw [← orderOf_injective (finPermToFinitary m) (finPermToFinitary_injective m),
    finPermToFinitary_sigmaZeroPerm hp.pos hpm, orderOf_sigmaZeroFinitary hp]

/-- Order of `sigmaOnePerm p m` for an odd prime `p ∣ m` with `0 < m`. -/
theorem orderOf_sigmaOnePerm {p m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hdvd : p ∣ m) (hm : 0 < m) :
    orderOf (sigmaOnePerm p m) = p := by
  have _ : Fact p.Prime := ⟨hp⟩
  exact orderOf_eq_prime (sigmaOnePerm_pow_self p m) fun h1 ↦
    sigmaOnePerm_ne_self hp hp2 hdvd ⟨0, hm⟩ (Equiv.congr_fun h1 ⟨0, hm⟩)

/-- Order of `sigmaTwoPerm p m` for a prime `p ∣ m` with `0 < m`. -/
theorem orderOf_sigmaTwoPerm {p m : ℕ} (hp : p.Prime) (hdvd : p ∣ m) (hm : 0 < m) :
    orderOf (sigmaTwoPerm p m) = p := by
  have _ : Fact p.Prime := ⟨hp⟩
  exact orderOf_eq_prime (sigmaTwoPerm_pow_self p m) fun h1 ↦
    sigmaTwoPerm_ne_self hp.two_le hdvd ⟨0, hm⟩ (Equiv.congr_fun h1 ⟨0, hm⟩)

end BlockCycles

section SL2PermEmbeddings

private lemma sl2TauOne_exists (k : Type*) [Field k] [Finite k] {p : ℕ} [CharP k p]
    (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ τ : SL(2, k) →* Equiv.Perm (Fin (Nat.card SL(2, k))),
      Function.Injective τ ∧
        τ (upperTransvectionOne k) =
          sigmaOnePerm p (Nat.card SL(2, k)) :=
  exists_injective_monoidHom_perm_of_pow_prime_eq_one hp
    (Fintype.card_fin (Nat.card SL(2, k))) (sigmaOnePerm_pow_self p (Nat.card SL(2, k)))
    (sigmaOnePerm_ne_self hp hp2 (char_dvd_natCard_sl2 k hp))

private lemma sl2TauTwo_exists (k : Type*) [Field k] [Finite k] {p : ℕ} [CharP k p]
    (hp : p.Prime) :
    ∃ τ : SL(2, k) →* Equiv.Perm (Fin (Nat.card SL(2, k))),
      Function.Injective τ ∧
        τ (upperTransvectionOne k) =
          sigmaTwoPerm p (Nat.card SL(2, k)) :=
  exists_injective_monoidHom_perm_of_pow_prime_eq_one hp
    (Fintype.card_fin (Nat.card SL(2, k))) (sigmaTwoPerm_pow_self p (Nat.card SL(2, k)))
    (sigmaTwoPerm_ne_self hp.two_le (char_dvd_natCard_sl2 k hp))

/-- Given a finite field `k` of odd prime characteristic `p`, `sl2TauOne k hp hp2` is an injective
homomorphism `SL(2, k) →* Equiv.Perm (Fin (Nat.card SL(2, k)))` sending `upperTransvectionOne k`
to `sigmaOnePerm p (Nat.card SL(2, k))`. -/
noncomputable def sl2TauOne (k : Type*) [Field k] [Finite k] {p : ℕ} [CharP k p]
    (hp : p.Prime) (hp2 : p ≠ 2) : SL(2, k) →* Equiv.Perm (Fin (Nat.card SL(2, k))) :=
  Classical.choose (sl2TauOne_exists k hp hp2)

/-- Injectivity of `sl2TauOne`. -/
theorem sl2TauOne_injective (k : Type*) [Field k] [Finite k] {p : ℕ} [CharP k p]
    (hp : p.Prime) (hp2 : p ≠ 2) : Function.Injective (sl2TauOne k hp hp2) :=
  (Classical.choose_spec (sl2TauOne_exists k hp hp2)).1

/-- `sl2TauOne` maps `upperTransvectionOne k` to `sigmaOnePerm p (Nat.card SL(2, k))`. -/
@[simp]
theorem sl2TauOne_upperTransvectionOne (k : Type*) [Field k] [Finite k] {p : ℕ} [CharP k p]
    (hp : p.Prime) (hp2 : p ≠ 2) :
    sl2TauOne k hp hp2 (upperTransvectionOne k) =
      sigmaOnePerm p (Nat.card SL(2, k)) :=
  (Classical.choose_spec (sl2TauOne_exists k hp hp2)).2

/-- Given a finite field `k` of prime characteristic `p`, `sl2TauTwo k hp` is an injective
homomorphism `SL(2, k) →* Equiv.Perm (Fin (Nat.card SL(2, k)))` sending `upperTransvectionOne k`
to `sigmaTwoPerm p (Nat.card SL(2, k))`. -/
noncomputable def sl2TauTwo (k : Type*) [Field k] [Finite k] {p : ℕ} [CharP k p]
    (hp : p.Prime) : SL(2, k) →* Equiv.Perm (Fin (Nat.card SL(2, k))) :=
  Classical.choose (sl2TauTwo_exists k hp)

/-- Injectivity of `sl2TauTwo`. -/
theorem sl2TauTwo_injective (k : Type*) [Field k] [Finite k] {p : ℕ} [CharP k p]
    (hp : p.Prime) : Function.Injective (sl2TauTwo k hp) :=
  (Classical.choose_spec (sl2TauTwo_exists k hp)).1

/-- `sl2TauTwo` maps `upperTransvectionOne k` to `sigmaTwoPerm p (Nat.card SL(2, k))`. -/
@[simp]
theorem sl2TauTwo_upperTransvectionOne (k : Type*) [Field k] [Finite k] {p : ℕ} [CharP k p]
    (hp : p.Prime) :
    sl2TauTwo k hp (upperTransvectionOne k) =
      sigmaTwoPerm p (Nat.card SL(2, k)) :=
  (Classical.choose_spec (sl2TauTwo_exists k hp)).2

end SL2PermEmbeddings

/-! ### 5. Finite-group averaging, right-coset density, and symmetric-group entropy bound -/

section GroupAverageAndCosetBound

/-- The uniform average of `ρ : X → X → ℝ` over the action of a finite type `G` on `X`,
`univAvgSemimetric G ρ x y = (Fintype.card G)⁻¹ * ∑ g : G, ρ (g • x) (g • y)`. -/
noncomputable def univAvgSemimetric (G : Type*) [Fintype G] {X : Type*} [SMul G X]
    (ρ : X → X → ℝ) (x y : X) : ℝ :=
  (Fintype.card G : ℝ)⁻¹ * ∑ g : G, ρ (g • x) (g • y)

theorem univAvgSemimetric_def (G : Type*) [Fintype G] {X : Type*} [SMul G X]
    (ρ : X → X → ℝ) (x y : X) :
    univAvgSemimetric G ρ x y = (Fintype.card G : ℝ)⁻¹ * ∑ g : G, ρ (g • x) (g • y) := by rfl

@[simp, grind =]
theorem univAvgSemimetric_apply (G : Type*) [Fintype G] {X : Type*} [SMul G X]
    (ρ : X → X → ℝ) (x y : X) :
    univAvgSemimetric G ρ x y = (Fintype.card G : ℝ)⁻¹ * ∑ g : G, ρ (g • x) (g • y) := by rfl

/-- Restricting the uniform `Finset` average over `Finset.univ.map ⟨ι, hι⟩` of `ρ : X → X → ℝ` to an
orbit map `σ ↦ ι σ • x₀` equals `univAvgSemimetric S` of the pullback
`fun u v ↦ ρ (ι u • x₀) (ι v • x₀)`. -/
theorem finset_avg_orbit_eq_univAvgSemimetric {G S X : Type*} [Group G] [MulAction G X]
    [Group S] [Fintype S] {ι : S →* G} (hι : Function.Injective ι)
    (ρ : X → X → ℝ) (x₀ : X) (σ₁ σ₂ : S) :
    ((Finset.univ.map ⟨ι, hι⟩ : Finset G).card : ℝ)⁻¹ *
        ∑ g ∈ Finset.univ.map ⟨ι, hι⟩, ρ (g • (ι σ₁ • x₀)) (g • (ι σ₂ • x₀)) =
      univAvgSemimetric S (fun u v ↦ ρ (ι u • x₀) (ι v • x₀)) σ₁ σ₂ := by
  rw [Finset.card_map, Finset.card_univ, Finset.sum_map, univAvgSemimetric_def]
  refine congrArg ((Fintype.card S : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun τ _ ↦ ?_)
  simp only [Function.Embedding.coeFn_mk, smul_smul, ← map_mul, smul_eq_mul]

/-- If `G` acts measurably on `X` and `ρ` is a measurable semimetric, then
`univAvgSemimetric G ρ` is a measurable semimetric. -/
theorem isMeasurableSemimetric_univAvgSemimetric (G : Type*) [Fintype G] {X : Type*}
    [MeasurableSpace X] [SMul G X] [MeasurableConstSMul G X] {ρ : X → X → ℝ}
    (hρ : IsMeasurableSemimetric ρ) :
    IsMeasurableSemimetric (univAvgSemimetric G ρ) := by
  change IsMeasurableSemimetric
    (fun x y ↦ ((Finset.univ : Finset G).card : ℝ)⁻¹ * ∑ g ∈ Finset.univ, ρ (g • x) (g • y))
  exact IsMeasurableSemimetric.finset_avg Finset.univ fun g _ ↦ hρ.comp_smul g

/-- Pointwise upper bound preservation for `univAvgSemimetric G ρ` when `Nonempty G`. -/
theorem univAvgSemimetric_le_of_forall_le (G : Type*) [Fintype G] [Nonempty G]
    {X : Type*} [SMul G X] {ρ : X → X → ℝ} {C : ℝ} (hC : ∀ x y, ρ x y ≤ C) (x y : X) :
    univAvgSemimetric G ρ x y ≤ C := by
  have hpos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  rw [univAvgSemimetric_def]
  calc (Fintype.card G : ℝ)⁻¹ * ∑ g : G, ρ (g • x) (g • y)
      ≤ (Fintype.card G : ℝ)⁻¹ * ∑ _g : G, C :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g _ ↦ hC _ _) (inv_nonneg.mpr hpos.le)
    _ = C := by simp [hpos.ne']

/-- Averaging `ρ` over a finite group `S` after averaging over a group `H` acting via `τ : H →* S`
recovers the `S`-average of `ρ`. -/
theorem univAvgSemimetric_comp_hom_eq {H S : Type*} [Group H] [Fintype H] [Nonempty H]
    [Group S] [Fintype S] (τ : H →* S) (ρ : S → S → ℝ) (x y : S) :
    univAvgSemimetric S (fun u v ↦ (Fintype.card H : ℝ)⁻¹ * ∑ h : H, ρ (τ h * u) (τ h * v)) x y =
      univAvgSemimetric S ρ x y := by
  have hH_pos : (0 : ℝ) < Fintype.card H := Nat.cast_pos.mpr Fintype.card_pos
  rw [univAvgSemimetric_def]; simp only [smul_eq_mul]
  have hswap : (Fintype.card S : ℝ)⁻¹ *
        ∑ σ : S, ((Fintype.card H : ℝ)⁻¹ * ∑ h : H, ρ (τ h * (σ * x)) (τ h * (σ * y))) =
      (Fintype.card H : ℝ)⁻¹ *
        ∑ h : H, ((Fintype.card S : ℝ)⁻¹ * ∑ σ : S, ρ ((τ h * σ) * x) ((τ h * σ) * y)) := by
    simp only [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [mul_assoc (τ h) σ x, mul_assoc (τ h) σ y]; ring
  rw [hswap]
  have hinner : ∀ h : H,
      (Fintype.card S : ℝ)⁻¹ * ∑ σ : S, ρ ((τ h * σ) * x) ((τ h * σ) * y) =
        univAvgSemimetric S ρ x y := fun h ↦ by
    rw [univAvgSemimetric_def]; simp only [smul_eq_mul]
    exact congrArg ((Fintype.card S : ℝ)⁻¹ * ·)
      (Fintype.sum_equiv (Equiv.mulLeft (τ h)) _ _ fun _ ↦ rfl)
  simp [hinner, hH_pos.ne']

/-- Pulling back the `H`-averaged semimetric `(x, y) ↦ |H|⁻¹ ∑_{h : H} ρ(τ h * x, τ h * y)` along a
right-coset parameterization `h ↦ τ h * r` yields a left-invariant function on `H`. -/
theorem isLeftInvariantSemimetric_coset_pullback {H S : Type*} [Group H] [Fintype H] [Group S]
    (τ : H →* S) (r : S) (ρ : S → S → ℝ) :
    IsLeftInvariantSemimetric (fun g₁ g₂ : H ↦
      (Fintype.card H : ℝ)⁻¹ * ∑ h : H, ρ (τ h * (τ g₁ * r)) (τ h * (τ g₂ * r))) := by
  rw [isLeftInvariantSemimetric_iff]
  intro g₀ g₁ g₂
  refine congrArg ((Fintype.card H : ℝ)⁻¹ * ·) ?_
  have hstep : ∀ h : H, ρ (τ h * (τ (g₀ * g₁) * r)) (τ h * (τ (g₀ * g₂) * r)) =
      ρ (τ (h * g₀) * (τ g₁ * r)) (τ (h * g₀) * (τ g₂ * r)) := fun h ↦ by
    simp only [map_mul, mul_assoc]
  simp_rw [hstep]
  exact Fintype.sum_equiv (Equiv.mulRight g₀) _ _ fun _ ↦ rfl

private noncomputable def rightCosetIdx {H S : Type*} [Group H] [Group S] (τ : H →* S) (x : S) :
    S ⧸ τ.range :=
  QuotientGroup.mk x⁻¹

private lemma rightCosetIdx_mul {H S : Type*} [Group H] [Group S] (τ : H →* S) (h : H) (x : S) :
    rightCosetIdx τ (τ h * x) = rightCosetIdx τ x :=
  QuotientGroup.eq.mpr (by rw [inv_inv, mul_inv_cancel_right]; exact ⟨h, rfl⟩)

private noncomputable def rightCosetRep {H S : Type*} [Group H] [Group S] (τ : H →* S)
    (q : S ⧸ τ.range) : S :=
  (Quotient.out q)⁻¹

private lemma rightCosetIdx_rep {H S : Type*} [Group H] [Group S] (τ : H →* S)
    (q : S ⧸ τ.range) : rightCosetIdx τ (rightCosetRep τ q) = q := by
  simp [rightCosetIdx, rightCosetRep]

private noncomputable def rightCosetFinset {H S : Type*} [Group H] [Group S] [Fintype S]
    (τ : H →* S) (q : S ⧸ τ.range) : Finset S := by
  classical exact Finset.univ.filter fun x : S ↦ rightCosetIdx τ x = q

private lemma mem_rightCosetFinset_iff {H S : Type*} [Group H] [Group S] [Fintype S]
    (τ : H →* S) (q : S ⧸ τ.range) (x : S) :
    x ∈ rightCosetFinset τ q ↔ rightCosetIdx τ x = q := by
  classical simp [rightCosetFinset]

private noncomputable def rightCosetEquiv {H S : Type*} [Group H] [Group S] [Fintype S]
    {τ : H →* S} (hτ : Function.Injective τ) (q : S ⧸ τ.range) :
    H ≃ {x : S // x ∈ rightCosetFinset τ q} where
  toFun h := ⟨τ h * rightCosetRep τ q, (mem_rightCosetFinset_iff τ q _).mpr
    (by rw [rightCosetIdx_mul, rightCosetIdx_rep])⟩
  invFun x := by
    have hmem : x.1 * (rightCosetRep τ q)⁻¹ ∈ τ.range := by
      have hx := ((mem_rightCosetFinset_iff τ q x.1).mp x.2).trans (rightCosetIdx_rep τ q).symm
      simpa using QuotientGroup.eq.mp hx
    exact Classical.choose hmem
  left_inv h := by
    apply hτ
    have hspec := Classical.choose_spec (show (τ h * rightCosetRep τ q) * (rightCosetRep τ q)⁻¹ ∈
      τ.range from by rw [mul_inv_cancel_right]; exact ⟨h, rfl⟩)
    simpa [mul_inv_cancel_right] using hspec
  right_inv := fun ⟨x, hx⟩ ↦ by
    apply Subtype.ext
    have hmem : x * (rightCosetRep τ q)⁻¹ ∈ τ.range := by
      have hx' := ((mem_rightCosetFinset_iff τ q x).mp hx).trans (rightCosetIdx_rep τ q).symm
      simpa using QuotientGroup.eq.mp hx'
    dsimp only; rw [Classical.choose_spec hmem, inv_mul_cancel_right]

/-- Extraction of a monochromatic set `B` and heavy right-coset family `𝒞` with
`|S| / (4p) ≤ |𝒞| * |H|`. -/
private lemma exists_heavy_rightCosets {H S : Type*} [Group H] [Fintype H] [Group S] [Fintype S]
    [DecidableEq S] {p : ℕ} (hp_pos : 0 < p) {τ : H →* S} (hτ : Function.Injective τ)
    {h₀ : S} (c : S → Fin p)
    (hhalf : (Fintype.card S : ℝ) / 2 ≤
      ((Finset.univ.filter fun σ : S ↦ cutSemimetric c (h₀ * σ) σ = 1).card : ℝ)) :
    ∃ (i₀ : Fin p) (B : Finset S) (𝒞 : Finset (S ⧸ τ.range)),
      (∀ x ∈ B, c x = i₀) ∧ (∀ z ∈ B, cutSemimetric c (h₀ * z) z = 1) ∧
      (∀ q ∈ 𝒞, (Fintype.card H : ℝ) / (4 * p) ≤ ((rightCosetFinset τ q ∩ B).card : ℝ)) ∧
      (Fintype.card S : ℝ) / (4 * p) ≤ (𝒞.card : ℝ) * Fintype.card H := by
  classical
  let A : Finset S := Finset.univ.filter fun σ : S ↦ cutSemimetric c (h₀ * σ) σ = 1
  obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ
    (fun i : Fin p ↦ (A.filter fun σ ↦ c σ = i).card) (Finset.univ_nonempty_iff.mpr ⟨⟨0, hp_pos⟩⟩)
  let B : Finset S := A.filter fun σ ↦ c σ = i₀
  have hB_card : (Fintype.card S : ℝ) / (2 * p) ≤ B.card := by
    have hA_part : (A.card : ℝ) = ∑ i : Fin p, ((A.filter fun σ ↦ c σ = i).card : ℝ) := by
      exact_mod_cast Finset.card_eq_sum_card_fiberwise (f := c) (s := A)
        (t := Finset.univ) fun _ _ ↦ Finset.mem_univ _
    have hsum_le : (A.card : ℝ) ≤ (p : ℝ) * B.card := by
      rw [hA_part]
      calc ∑ i : Fin p, ((A.filter fun σ ↦ c σ = i).card : ℝ)
          ≤ ∑ _i : Fin p, (B.card : ℝ) :=
            Finset.sum_le_sum fun i hi ↦ Nat.cast_le.mpr (hi₀_max i hi)
        _ = (p : ℝ) * B.card := by simp
    rw [div_le_iff₀ (by positivity)]; nlinarith [hhalf]
  have hcoset_card : ∀ q : S ⧸ τ.range, (rightCosetFinset τ q).card = Fintype.card H := fun q ↦
    (Fintype.card_coe (rightCosetFinset τ q)) ▸ (Fintype.card_congr (rightCosetEquiv hτ q)).symm
  have hquot_card : (Fintype.card (S ⧸ τ.range) : ℝ) * Fintype.card H = Fintype.card S := by
    have hf : ∀ q, Finset.univ.filter (fun x : S ↦ rightCosetIdx τ x = q) =
        rightCosetFinset τ q := fun q ↦ by ext x; simp [mem_rightCosetFinset_iff]
    have h1 : Fintype.card S = ∑ q : S ⧸ τ.range, (rightCosetFinset τ q).card := by
      simpa [hf] using Finset.card_eq_sum_card_fiberwise (f := rightCosetIdx τ) (s := Finset.univ)
        (t := Finset.univ) fun _ _ ↦ Finset.mem_univ _
    simp_rw [hcoset_card] at h1; rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h1
    exact_mod_cast h1.symm
  let 𝒞 : Finset (S ⧸ τ.range) := Finset.univ.filter fun q : S ⧸ τ.range ↦
    (Fintype.card H : ℝ) / (4 * p) ≤ ((rightCosetFinset τ q ∩ B).card : ℝ)
  refine ⟨i₀, B, 𝒞, fun _ hx ↦ (Finset.mem_filter.mp hx).2,
    fun _ hz ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2,
    fun _ hq ↦ (Finset.mem_filter.mp hq).2, ?_⟩
  have hB_sum : (B.card : ℝ) = ∑ q : S ⧸ τ.range, ((rightCosetFinset τ q ∩ B).card : ℝ) := by
    have h1 := Finset.card_eq_sum_card_fiberwise (f := rightCosetIdx τ) (s := B)
      (t := Finset.univ) fun _ _ ↦ Finset.mem_univ _
    have hf : ∀ q, B.filter (fun x ↦ rightCosetIdx τ x = q) = rightCosetFinset τ q ∩ B :=
      fun q ↦ by ext x; simp [mem_rightCosetFinset_iff, and_comm]
    simp_rw [hf] at h1; exact_mod_cast h1
  rw [← Finset.sum_add_sum_compl 𝒞 (fun q ↦ ((rightCosetFinset τ q ∩ B).card : ℝ))] at hB_sum
  have hsum1 : ∑ q ∈ 𝒞, ((rightCosetFinset τ q ∩ B).card : ℝ) ≤ (𝒞.card : ℝ) * Fintype.card H := by
    calc ∑ q ∈ 𝒞, ((rightCosetFinset τ q ∩ B).card : ℝ)
        ≤ ∑ _q ∈ 𝒞, (Fintype.card H : ℝ) := Finset.sum_le_sum fun q _ ↦ by
          rw [← hcoset_card q]; exact_mod_cast Finset.card_le_card Finset.inter_subset_left
      _ = (𝒞.card : ℝ) * Fintype.card H := by simp
  have hsum2 : ∑ q ∈ 𝒞ᶜ, ((rightCosetFinset τ q ∩ B).card : ℝ) ≤
      (Fintype.card S : ℝ) / (4 * p) := by
    calc ∑ q ∈ 𝒞ᶜ, ((rightCosetFinset τ q ∩ B).card : ℝ)
        ≤ ∑ _q ∈ 𝒞ᶜ, (Fintype.card H : ℝ) / (4 * p) := Finset.sum_le_sum fun q hq ↦ by
          have hnot : ¬ (Fintype.card H : ℝ) / (4 * p) ≤
              ((rightCosetFinset τ q ∩ B).card : ℝ) := by simpa [𝒞] using hq
          linarith
      _ = (𝒞ᶜ.card : ℝ) * ((Fintype.card H : ℝ) / (4 * p)) := by simp
      _ ≤ (Fintype.card (S ⧸ τ.range) : ℝ) * ((Fintype.card H : ℝ) / (4 * p)) := by
          gcongr; exact_mod_cast Finset.card_le_univ 𝒞ᶜ
      _ = (Fintype.card S : ℝ) / (4 * p) := by rw [← mul_div_assoc, hquot_card]
  linarith [show (Fintype.card S : ℝ) / (2 * p) = 2 * ((Fintype.card S : ℝ) / (4 * p)) by ring]

private lemma coset_sum_tildeRho_ge {H S : Type*} [Group H] [Fintype H] [Group S] [Fintype S]
    [DecidableEq S] {p : ℕ} (τ : H →* S) {h₀ : S} (hh₀ : h₀ ∈ τ.range)
    (c : S → Fin p) {i₀ : Fin p} {B : Finset S}
    (hB_color : ∀ x ∈ B, c x = i₀) (hB_shift : ∀ z ∈ B, cutSemimetric c (h₀ * z) z = 1)
    {q : S ⧸ τ.range}
    (hq : (Fintype.card H : ℝ) / (4 * p) ≤ ((rightCosetFinset τ q ∩ B).card : ℝ)) :
    (Fintype.card H : ℝ) ^ 2 / (16 * (p : ℝ) ^ 2) ≤
      ∑ x ∈ rightCosetFinset τ q, ∑ y ∈ rightCosetFinset τ q,
        ((Fintype.card H : ℝ)⁻¹ * ∑ h : H, cutSemimetric c (τ h * x) (τ h * y)) := by
  rcases isEmpty_or_nonempty H with _ | _
  · simp [Fintype.card_eq_zero]
  · have hm_rpos : (0 : ℝ) < Fintype.card H := Nat.cast_pos.mpr Fintype.card_pos
    let ρ := cutSemimetric c; let C := rightCosetFinset τ q; let D := C ∩ B
    obtain ⟨g_h₀, hg_h₀⟩ := hh₀
    let D' : Finset S := D.map ⟨fun x ↦ h₀ * x, mul_right_injective h₀⟩
    have hD'_sub : D' ⊆ C := fun y hy ↦ by
      rcases Finset.mem_map.mp hy with ⟨x, hxD, rfl⟩
      have hxC := (mem_rightCosetFinset_iff τ q x).mp (Finset.mem_inter.mp hxD).1
      rw [Function.Embedding.coeFn_mk, mem_rightCosetFinset_iff, ← hg_h₀, rightCosetIdx_mul, hxC]
    have hρ_one_DD' : ∀ x ∈ D, ∀ y ∈ D', ρ x y = 1 := fun x hx y hy ↦ by
      rcases Finset.mem_map.mp hy with ⟨z, hzD, rfl⟩
      have hcx := hB_color x (Finset.mem_inter.mp hx).2
      have hcz := hB_color z (Finset.mem_inter.mp hzD).2
      have hne_z := cutSemimetric_eq_one_iff.mp (hB_shift z (Finset.mem_inter.mp hzD).2)
      exact cutSemimetric_eq_one_iff.mpr fun heq ↦ hne_z (heq.symm.trans (hcx.trans hcz.symm))
    have hsum_ρ : (Fintype.card H : ℝ) ^ 2 / (16 * (p : ℝ) ^ 2) ≤ ∑ x ∈ C, ∑ y ∈ C, ρ x y := by
      have hsub_prod : D ×ˢ D' ⊆ C ×ˢ C :=
        Finset.product_subset_product Finset.inter_subset_left hD'_sub
      have h1 : ∑ p₁ ∈ D ×ˢ D', ρ p₁.1 p₁.2 ≤ ∑ p₁ ∈ C ×ˢ C, ρ p₁.1 p₁.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_prod fun p₁ _ _ ↦ cutSemimetric_nonneg c _ _
      have h2 : ∑ p₁ ∈ D ×ˢ D', ρ p₁.1 p₁.2 = (D.card : ℝ) ^ 2 := by
        rw [Finset.sum_congr rfl fun p₁ hp₁ ↦
          hρ_one_DD' p₁.1 (Finset.mem_product.mp hp₁).1 p₁.2 (Finset.mem_product.mp hp₁).2]
        simp only [Finset.sum_const, Finset.card_product, D', Finset.card_map, nsmul_eq_mul,
          mul_one]; push_cast; ring
      have hsq : ((Fintype.card H : ℝ) / (4 * p)) ^ 2 ≤ (D.card : ℝ) ^ 2 := by
        rcases Nat.eq_zero_or_pos p with rfl | _
        · simp
        · exact pow_le_pow_left₀ (by positivity) hq 2
      rw [← Finset.sum_product']
      linarith [show ((Fintype.card H : ℝ) / (4 * p)) ^ 2 =
        (Fintype.card H : ℝ) ^ 2 / (16 * (p : ℝ) ^ 2) by ring]
    have hinv_C : ∀ h : H, ∑ x ∈ C, ∑ y ∈ C, ρ (τ h * x) (τ h * y) =
        ∑ x ∈ C, ∑ y ∈ C, ρ x y := fun h ↦ by
      have hbij : ∀ f : S → ℝ, ∑ x ∈ C, f (τ h * x) = ∑ x ∈ C, f x := fun f ↦ by
        refine Finset.sum_bij (fun x _ ↦ τ h * x) (fun x hx ↦ ?_) (fun _ _ _ _ heq ↦
          mul_left_cancel heq) (fun y hy ↦ ⟨τ h⁻¹ * y, ?_, by simp⟩) (fun _ _ ↦ rfl)
        · rw [mem_rightCosetFinset_iff, rightCosetIdx_mul]
          exact (mem_rightCosetFinset_iff _ _ _).mp hx
        · rw [mem_rightCosetFinset_iff, rightCosetIdx_mul]
          exact (mem_rightCosetFinset_iff _ _ _).mp hy
      exact (Finset.sum_congr rfl fun x _ ↦ hbij (fun y ↦ ρ (τ h * x) y)).trans
        (hbij (fun x ↦ ∑ y ∈ C, ρ x y))
    have havg_C : ∑ x ∈ C, ∑ y ∈ C, ((Fintype.card H : ℝ)⁻¹ * ∑ h : H, ρ (τ h * x) (τ h * y)) =
        ∑ x ∈ C, ∑ y ∈ C, ρ x y := by
      simp only [← Finset.mul_sum]
      rw [(Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm).trans Finset.sum_comm]
      simp [hinv_C, hm_rpos.ne']
    rwa [havg_C]

private lemma sl2_epsEntropy_le_groupAvg_of_half {k S : Type*} [Field k] [Finite k]
    [Group S] [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {p : ℕ} (hp3 : 3 ≤ p) (τ : SL(2, k) →* S) (hτ : Function.Injective τ)
    {h₀ : S} (hh₀ : h₀ ∈ τ.range) (c : S → Fin p)
    (hhalf : (Fintype.card S : ℝ) / 2 ≤
      ((Finset.univ.filter fun σ : S ↦ cutSemimetric c (h₀ * σ) σ = 1).card : ℝ))
    {ε : ℝ} (hε0 : 0 < ε) (hε_ub : ε < (1 / (384 * (p : ℝ) ^ 3)) ^ 4) :
    sl2EntropyConst * Real.log (Nat.card k) ≤
      epsEntropy (ProbabilityTheory.uniformOn Set.univ)
        (univAvgSemimetric S (cutSemimetric c)) ε := by
  classical
  let _ : Fintype SL(2, k) := Fintype.ofFinite SL(2, k)
  let _ : MeasurableSpace SL(2, k) := ⊤
  have _ : DiscreteMeasurableSpace SL(2, k) := inferInstance
  have _ : DiscreteMeasurableSpace S := inferInstance
  have _ : MeasurableConstSMul S S := ⟨fun _ ↦ measurable_of_countable _⟩
  set ν : Measure S := ProbabilityTheory.uniformOn Set.univ
  have _ : SMulInvariantMeasure S S ν := smulInvariantMeasure_uniformOn_univ S S
  set m : ℕ := Fintype.card SL(2, k)
  have hm_nat : m = Nat.card SL(2, k) := (Nat.card_eq_fintype_card (α := SL(2, k))).symm
  have hm_rpos : (0 : ℝ) < m := Nat.cast_pos.mpr Fintype.card_pos
  let ρ : S → S → ℝ := cutSemimetric c
  have hρ_meas : IsMeasurableSemimetric ρ :=
    IsMeasurableSemimetric.of_discrete (cutSemimetric_nonneg c) (cutSemimetric_self c)
      (cutSemimetric_symm c) (cutSemimetric_triangle c)
  obtain ⟨i₀, B, 𝒞, hB_color, hB_shift, h𝒞_mem, h𝒞_card⟩ :=
    exists_heavy_rightCosets (by omega : 0 < p) hτ c hhalf
  let tildeRhoQ : S → S → ℝ := fun x y ↦ (m : ℝ)⁻¹ * ∑ g : SL(2, k), ρ (τ g * x) (τ g * y)
  have htildeQ_meas : IsMeasurableSemimetric tildeRhoQ :=
    IsMeasurableSemimetric.finset_avg Finset.univ
      (ρ := fun g x y ↦ ρ (τ g * x) (τ g * y)) fun g _ ↦ hρ_meas.comp_smul (τ g)
  have htildeQ_le1 : ∀ x y : S, tildeRhoQ x y ≤ 1 := fun x y ↦
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦ cutSemimetric_le_one c _ _)
      (inv_nonneg.mpr hm_rpos.le)).trans_eq (by simp [m, hm_rpos.ne'])
  have h384_gt1 : (1 : ℝ) < 384 * (p : ℝ) ^ 3 := by
    have hp_r3 : (3 : ℝ) ≤ p := by exact_mod_cast hp3
    nlinarith [sq_nonneg (p : ℝ)]
  have hε1 : ε < 1 := hε_ub.trans
    (pow_lt_one₀ (by positivity) (div_lt_one (by linarith) |>.mpr h384_gt1) (by norm_num))
  let evS : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  let fam : Fin (Fintype.card S) → S → S → ℝ := fun i x y ↦ tildeRhoQ (evS i • x) (evS i • y)
  obtain ⟨i_min, hi_min⟩ := exists_epsEntropy_two_mul_sqrt_le_avg ν Fintype.card_pos fam
    (fun i ↦ (htildeQ_meas.comp_smul (evS i)).isAdmissibleSemimetric_of_finite ν)
    (fun _ ↦ Eventually.of_forall fun _ ↦ htildeQ_le1 _ _) ⟨hε0, hε1⟩
  have hfam_avg_eq : (fun x y ↦ (Fintype.card S : ℝ)⁻¹ * ∑ i : Fin (Fintype.card S), fam i x y) =
      univAvgSemimetric S ρ := by
    ext x y
    rw [Fintype.sum_equiv evS _ (fun σ ↦ tildeRhoQ (σ • x) (σ • y)) fun _ ↦ rfl,
      ← univAvgSemimetric_def S tildeRhoQ x y, univAvgSemimetric_comp_hom_eq τ ρ x y]
  rw [hfam_avg_eq, epsEntropy_comp_smul_eq ν tildeRhoQ (evS i_min) (2 * Real.sqrt ε)] at hi_min
  let s₄ : ℝ := Real.sqrt (Real.sqrt ε)
  have hs_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε0
  have hs₄_pos : 0 < s₄ := Real.sqrt_pos.mpr hs_pos
  have hs₄_ub : s₄ < 1 / (384 * (p : ℝ) ^ 3) := by
    have h1 : Real.sqrt ε < (1 / (384 * (p : ℝ) ^ 3)) ^ 2 :=
      (Real.sqrt_sq (show 0 ≤ (1 / (384 * (p : ℝ) ^ 3)) ^ 2 by positivity)) ▸
        Real.sqrt_lt_sqrt hε0.le (by simpa [← pow_mul] using hε_ub)
    exact (Real.sqrt_sq (show 0 ≤ 1 / (384 * (p : ℝ) ^ 3) by positivity)) ▸
      Real.sqrt_lt_sqrt hs_pos.le h1
  have hs₄_lt1 : s₄ < 1 := hs₄_ub.trans (div_lt_one (by linarith) |>.mpr h384_gt1)
  have hs₄_sq : s₄ * s₄ = Real.sqrt ε := Real.mul_self_sqrt hs_pos.le
  let δ : ℝ := 8 * p * s₄
  have hδ0 : 0 < δ := by positivity
  have hδ_half : δ < 1 / 2 := by
    have hp_r3 : (3 : ℝ) ≤ p := by exact_mod_cast hp3
    have h1 := mul_lt_mul_of_pos_left hs₄_ub (show (0 : ℝ) < 8 * p by positivity)
    have h2 : 8 * (p : ℝ) * (1 / (384 * (p : ℝ) ^ 3)) = 1 / (48 * (p : ℝ) ^ 2) := by
      field_simp; ring
    linarith [(div_lt_div_iff₀ (show (0 : ℝ) < 48 * p ^ 2 by positivity) (by norm_num)).mpr
      (show 1 * 2 < 1 * (48 * (p : ℝ) ^ 2) by nlinarith)]
  have h2sqrt_lt_δ : 2 * Real.sqrt ε < δ := by
    have hp_r3 : (3 : ℝ) ≤ p := by exact_mod_cast hp3
    rw [← hs₄_sq]; nlinarith
  have hexQ := (htildeQ_meas.isAdmissibleSemimetric_of_finite ν).exists_isEpsEntropyCover
    (by positivity : 0 < 2 * Real.sqrt ε)
  set k_cov : ℕ := minEpsEntropyCover ν tildeRhoQ (2 * Real.sqrt ε)
  have hk_cov_pos : 0 < k_cov := minEpsEntropyCover_pos hexQ
  obtain ⟨_, X₀, P, hX₀_meas, _, huniv, hνX₀, hPdiam⟩ :=
    isEpsEntropyCover_iff.mp (isEpsEntropyCover_minEpsEntropyCover hexQ)
  have hX₀_card : (X₀.ncard : ℝ) < 2 * Real.sqrt ε * (Fintype.card S : ℝ) := by
    simpa [Nat.card_eq_fintype_card] using (uniformOn_univ_lt_ofReal_iff hX₀_meas).mp hνX₀
  let X₀_fin : Finset S := X₀.toFinset
  have hsum_X₀_𝒞 : ∑ q ∈ 𝒞, ((rightCosetFinset τ q ∩ X₀_fin).card : ℝ) <
      ∑ _q ∈ 𝒞, (8 * (p : ℝ) * Real.sqrt ε * m) := by
    have h1 := Finset.card_eq_sum_card_fiberwise (f := rightCosetIdx τ) (s := X₀_fin)
      (t := Finset.univ) fun _ _ ↦ Finset.mem_univ _
    have hf : ∀ q, X₀_fin.filter (fun x ↦ rightCosetIdx τ x = q) =
        rightCosetFinset τ q ∩ X₀_fin := fun q ↦ by ext x; simp [mem_rightCosetFinset_iff, and_comm]
    simp_rw [hf] at h1
    have hpart : (X₀_fin.card : ℝ) =
        ∑ q : S ⧸ τ.range, ((rightCosetFinset τ q ∩ X₀_fin).card : ℝ) := by exact_mod_cast h1
    have hle_all : ∑ q ∈ 𝒞, ((rightCosetFinset τ q ∩ X₀_fin).card : ℝ) ≤ X₀.ncard :=
      (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.cast_nonneg _).trans_eq
        (hpart.symm.trans (by rw [Set.ncard_eq_toFinset_card']))
    have hS_le_𝒞 : (Fintype.card S : ℝ) ≤ 4 * (p : ℝ) * ((𝒞.card : ℝ) * m) := by
      linarith [(div_le_iff₀ (show (0 : ℝ) < 4 * p by positivity)).mp h𝒞_card]
    simp only [Finset.sum_const, nsmul_eq_mul]
    exact (hle_all.trans_lt (hX₀_card.trans_le
      (mul_le_mul_of_nonneg_left hS_le_𝒞 (by positivity)))).trans_eq (by ring)
  obtain ⟨q₀, hq₀𝒞, hq₀_lt⟩ := Finset.exists_lt_of_sum_lt hsum_X₀_𝒞
  let φ : SL(2, k) → S := fun g ↦ τ g * rightCosetRep τ q₀
  let ρ_G : SL(2, k) → SL(2, k) → ℝ := fun g₁ g₂ ↦ tildeRhoQ (φ g₁) (φ g₂)
  have hρ_G_inv : IsLeftInvariantSemimetric ρ_G :=
    isLeftInvariantSemimetric_coset_pullback τ (rightCosetRep τ q₀) ρ
  have hρ_G_meas : IsMeasurableSemimetric ρ_G := htildeQ_meas.comp (measurable_of_countable φ)
  have hρ_G_diam : ENNReal.ofReal (3 * δ) < semimetricDiam ρ_G Set.univ := by
    refine ofReal_lt_semimetricDiam_univ_of_lt_avg (by positivity) ?_
    have hbij : ∀ f : S → ℝ, ∑ g : SL(2, k), f (φ g) = ∑ x ∈ rightCosetFinset τ q₀, f x :=
      fun f ↦ (Fintype.sum_equiv (rightCosetEquiv hτ q₀) _ _ fun _ ↦ rfl).trans
        (Finset.sum_coe_sort (rightCosetFinset τ q₀) f)
    rw [(Finset.sum_congr rfl fun g₁ _ ↦ hbij (fun y ↦ tildeRhoQ (φ g₁) y)).trans
      (hbij (fun x ↦ ∑ y ∈ rightCosetFinset τ q₀, tildeRhoQ x y))]
    have h3δ_lt : 3 * δ < 1 / (16 * (p : ℝ) ^ 2) := by
      have h1 := mul_lt_mul_of_pos_left hs₄_ub (show (0 : ℝ) < 24 * p by positivity)
      have h2 : 24 * (p : ℝ) * (1 / (384 * (p : ℝ) ^ 3)) = 1 / (16 * (p : ℝ) ^ 2) := by
        field_simp; ring
      dsimp [δ]; linarith
    exact ((mul_lt_mul_of_pos_right h3δ_lt (sq_pos_of_pos hm_rpos)).trans_eq (by ring)).trans_le
      (coset_sum_tildeRho_ge τ hh₀ c hB_color hB_shift (h𝒞_mem q₀ hq₀𝒞))
  have hcov_G : IsEpsEntropyCover (ProbabilityTheory.uniformOn Set.univ) ρ_G δ k_cov := by
    refine isEpsEntropyCover_iff.mpr ⟨hk_cov_pos, φ ⁻¹' X₀, fun i ↦ φ ⁻¹' (P i),
      DiscreteMeasurableSpace.forall_measurableSet _,
      fun _ ↦ DiscreteMeasurableSpace.forall_measurableSet _, ?_, ?_, ?_⟩
    · rw [← Set.preimage_iUnion, ← Set.preimage_union, huniv, Set.preimage_univ]
    · rw [uniformOn_univ_lt_ofReal_iff (DiscreteMeasurableSpace.forall_measurableSet _), ← hm_nat]
      have hφ_inj : Function.Injective φ := fun g₁ g₂ h ↦ hτ (mul_right_cancel h)
      have himg_eq : φ '' (φ ⁻¹' X₀) =
          ((rightCosetFinset τ q₀ ∩ X₀_fin : Finset S) : Set S) := by
        ext x; simp only [Set.mem_image, Set.mem_preimage, Finset.coe_inter, Set.mem_inter_iff,
          Finset.mem_coe, X₀_fin, Set.mem_toFinset]
        refine ⟨fun ⟨g, hgX, hgx⟩ ↦ ⟨hgx ▸ (rightCosetEquiv hτ q₀ g).2, hgx ▸ hgX⟩,
          fun ⟨hxC, hxX⟩ ↦ ?_⟩
        let g₀ := (rightCosetEquiv hτ q₀).symm ⟨x, hxC⟩
        have hφg₀ : φ g₀ = x :=
          congrArg Subtype.val ((rightCosetEquiv hτ q₀).apply_symm_apply ⟨x, hxC⟩)
        exact ⟨g₀, hφg₀.symm ▸ hxX, hφg₀⟩
      have hpre_card : (φ ⁻¹' X₀).ncard = (rightCosetFinset τ q₀ ∩ X₀_fin).card := by
        rw [← Set.ncard_image_of_injective (φ ⁻¹' X₀) hφ_inj, himg_eq, Set.ncard_coe_finset]
      rw [hpre_card]
      have hsqrt_lt_s₄ : Real.sqrt ε < s₄ := hs₄_sq ▸ mul_lt_of_lt_one_left hs₄_pos hs₄_lt1
      exact hq₀_lt.trans (by dsimp only [δ]; gcongr)
    · intro i; dsimp only [ρ_G]; rw [semimetricDiam_comp]
      exact ((semimetricDiam_mono (Set.image_preimage_subset φ (P i))).trans_lt
        (hPdiam i)).trans_le (ENNReal.ofReal_le_ofReal h2sqrt_lt_δ.le)
  have hadm_G := hρ_G_meas.isAdmissibleSemimetric_of_finite (ProbabilityTheory.uniformOn Set.univ)
  have hent_G_le : epsEntropy (ProbabilityTheory.uniformOn Set.univ) ρ_G δ ≤
      epsEntropy ν tildeRhoQ (2 * Real.sqrt ε) := by
    rw [epsEntropy_def ν tildeRhoQ (2 * Real.sqrt ε)]
    exact (epsEntropy_le_logb_iff hadm_G hδ0 hk_cov_pos).mpr hcov_G
  exact (sl2_epsEntropy_ge_natCard ρ_G hρ_G_inv hρ_G_meas ⟨hδ0, hδ_half⟩ hρ_G_diam).trans
    (hent_G_le.trans hi_min)

/-- **Symmetric-group averaging $\varepsilon$-entropy lower bound via $\log \lvert k \rvert$.**
Let `k` be a finite field of odd prime characteristic `p`, `m = Nat.card SL(2, k)`, and
`c : Equiv.Perm (Fin m) → Fin p` any `p`-coloring such that `c (sigmaZeroPerm p m * σ) ≠ c σ` for
all `σ`. Then for every `ε ∈ (0, (1 / (384 * p ^ 3)) ^ 4)`, the uniform `ε`-entropy of the
`Equiv.Perm (Fin m)`-averaged cut semimetric of `c` is at least
`sl2EntropyConst * Real.log (Nat.card k)`. -/
theorem sl2_epsEntropy_le_perm_groupAvg_cutSemimetric {k : Type*} [Field k] [Finite k]
    {p : ℕ} [CharP k p] (hp : p.Prime) (hp2 : p ≠ 2)
    [MeasurableSpace (Equiv.Perm (Fin (Nat.card SL(2, k))))]
    [MeasurableSingletonClass (Equiv.Perm (Fin (Nat.card SL(2, k))))]
    (c : Equiv.Perm (Fin (Nat.card SL(2, k))) → Fin p)
    (hc : ∀ σ : Equiv.Perm (Fin (Nat.card SL(2, k))),
      c (sigmaZeroPerm p (Nat.card SL(2, k)) * σ) ≠ c σ)
    {ε : ℝ} (hε0 : 0 < ε) (hε_ub : ε < (1 / (384 * (p : ℝ) ^ 3)) ^ 4) :
    sl2EntropyConst * Real.log (Nat.card k) ≤
      epsEntropy (ProbabilityTheory.uniformOn Set.univ)
        (univAvgSemimetric (Equiv.Perm (Fin (Nat.card SL(2, k)))) (cutSemimetric c)) ε := by
  classical
  let m : ℕ := Nat.card SL(2, k)
  let S := Equiv.Perm (Fin m)
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  let σ₀ : S := sigmaZeroPerm p m
  let σ₁ : S := sigmaOnePerm p m
  let σ₂ : S := sigmaTwoPerm p m
  let A₁ : Finset S := Finset.univ.filter fun σ : S ↦ cutSemimetric c (σ₁⁻¹ * σ) σ = 1
  let A₂ : Finset S := Finset.univ.filter fun σ : S ↦ cutSemimetric c (σ₂ * σ) σ = 1
  have hunion : A₁ ∪ A₂ = Finset.univ := by
    refine Finset.eq_univ_iff_forall.mpr fun σ ↦ Finset.mem_union.mpr ?_
    have hσ₂_eq : σ₂ * σ = σ₀ * (σ₁⁻¹ * σ) := by
      rw [← mul_assoc, sigmaZeroPerm_mul_sigmaOnePerm_inv]
    have hne : c (σ₂ * σ) ≠ c (σ₁⁻¹ * σ) := hσ₂_eq ▸ hc (σ₁⁻¹ * σ)
    by_cases h1 : c (σ₁⁻¹ * σ) = c σ
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        cutSemimetric_eq_one_iff.mpr (h1 ▸ hne)⟩)
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        cutSemimetric_eq_one_iff.mpr h1⟩)
  have hcard_sum : Fintype.card S ≤ A₁.card + A₂.card := by
    calc Fintype.card S = (Finset.univ : Finset S).card := Finset.card_univ.symm
      _ = (A₁ ∪ A₂).card := by rw [hunion]
      _ ≤ A₁.card + A₂.card := Finset.card_union_le A₁ A₂
  have hcard_r : (Fintype.card S : ℝ) ≤ (A₁.card : ℝ) + (A₂.card : ℝ) := by
    exact_mod_cast hcard_sum
  rcases le_total ((Fintype.card S : ℝ) / 2) A₁.card with hA₁ | hA₁
  · refine sl2_epsEntropy_le_groupAvg_of_half hp3 (sl2TauOne k hp hp2)
      (sl2TauOne_injective k hp hp2) ?_ c hA₁ hε0 hε_ub
    refine ⟨(upperTransvectionOne k)⁻¹, ?_⟩
    rw [map_inv, sl2TauOne_upperTransvectionOne]
  · have hA₂ : (Fintype.card S : ℝ) / 2 ≤ A₂.card := by linarith
    refine sl2_epsEntropy_le_groupAvg_of_half hp3 (sl2TauTwo k hp)
      (sl2TauTwo_injective k hp) ?_ c hA₂ hε0 hε_ub
    refine ⟨upperTransvectionOne k, ?_⟩
    rw [sl2TauTwo_upperTransvectionOne]

/-- Explicit absolute constant `1 / 70 = sl2EntropyConst / 7` in the double-logarithmic symmetric
group $\varepsilon$-entropy lower bound. -/
noncomputable def symGroupEntropyConst : ℝ := sl2EntropyConst / 7

theorem symGroupEntropyConst_def : symGroupEntropyConst = sl2EntropyConst / 7 := by rfl

/-- Positivity of `symGroupEntropyConst`. -/
theorem symGroupEntropyConst_pos : 0 < symGroupEntropyConst := by
  rw [symGroupEntropyConst_def]; linarith [sl2EntropyConst_pos]

/-- **Double-logarithmic $\varepsilon$-entropy lower bound on $S_{m_q}$.**
Under the hypotheses of `sl2_epsEntropy_le_perm_groupAvg_cutSemimetric`, with
`S = Equiv.Perm (Fin (Nat.card SL(2, k)))`, the uniform `ε`-entropy of
`univAvgSemimetric S (cutSemimetric c)` is at least
`symGroupEntropyConst * Real.log (Real.log (Fintype.card S))`. -/
theorem log_log_card_perm_le_epsEntropy_groupAvg_cutSemimetric {k : Type*} [Field k] [Finite k]
    {p : ℕ} [CharP k p] (hp : p.Prime) (hp2 : p ≠ 2)
    [MeasurableSpace (Equiv.Perm (Fin (Nat.card SL(2, k))))]
    [MeasurableSingletonClass (Equiv.Perm (Fin (Nat.card SL(2, k))))]
    (c : Equiv.Perm (Fin (Nat.card SL(2, k))) → Fin p)
    (hc : ∀ σ : Equiv.Perm (Fin (Nat.card SL(2, k))),
      c (sigmaZeroPerm p (Nat.card SL(2, k)) * σ) ≠ c σ)
    {ε : ℝ} (hε0 : 0 < ε) (hε_ub : ε < (1 / (384 * (p : ℝ) ^ 3)) ^ 4) :
    symGroupEntropyConst *
        Real.log (Real.log (Fintype.card (Equiv.Perm (Fin (Nat.card SL(2, k)))))) ≤
      epsEntropy (ProbabilityTheory.uniformOn Set.univ)
        (univAvgSemimetric (Equiv.Perm (Fin (Nat.card SL(2, k)))) (cutSemimetric c)) ε := by
  have hlog := log_log_card_perm_sl2_le k
  have hsl2 := sl2_epsEntropy_le_perm_groupAvg_cutSemimetric hp hp2 c hc hε0 hε_ub
  have hc_pos := sl2EntropyConst_pos
  rw [symGroupEntropyConst_def]
  exact ((mul_le_mul_of_nonneg_left hlog (by positivity)).trans_eq (by ring)).trans hsl2

end GroupAverageAndCosetBound

end Papers.arxiv_2311_17580
