module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elizabeth Athaide, Emma Cardwell, Christina
   Thompson, "Class Number Formulas for Certain Biquadratic Fields", arXiv:2309.04066,
   https://arxiv.org/abs/2309.04066. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.QuadraticOrder.PellUnits.NarrowPicard
public import Papers.arxiv_2309_04066.Defs
public import TauCeti.NumberTheory.NumberField.Quadratic.Conjugation.Basic
public import TauCeti.NumberTheory.NumberField.TotallyPositive

import TauCeti.NumberTheory.NumberField.Quadratic.Conjugation.InfinitePlace
import TauCeti.NumberTheory.NumberField.Quadratic.Conjugation.Norm.Basic
import TauCeti.NumberTheory.NumberField.Quadratic.Splitting
import TauCeti.NumberTheory.NumberField.RamifiedPrimes
import TauCeti.NumberTheory.NumberField.Units.Dirichlet
import TauCeti.NumberTheory.NumberField.Units.Torsion

/-!
# Fundamental Units, Unit Equality `ep_F_is_ep_K`, and Quadratic Form $Q_F$

Formalization of the unit-group theory in Section 2.1 of Elizabeth Athaide, Emma Cardwell, and
Christina Thompson, *Class Number Formulas for Certain Biquadratic Fields* (arXiv:2309.04066v1).

## Main declarations

- `posUnitsSubgroup`, `posUnitsSubgroup_def`, `mem_posUnitsSubgroup`: the subgroup
  $\mathcal{O}_F^{\times,+}$ of totally positive units of $\mathcal{O}_F$.
- `conjRealEmb`, `conjRealEmb_def`, `conjRealEmb_gen`, `conjRealEmb_ne`,
  `realRingHom_eq_or_eq_conjRealEmb`, `norm_eq_mul_conjRealEmb`, `trace_eq_add_conjRealEmb`,
  `isTotallyPositive_iff_pos_and_pos`: the conjugate real embedding $\sigma_2 : F \to \mathbb{R}$.
- `exists_fundUnit_gt_one`, `fundPosUnit`, `fundPosUnit_isTotallyPositive`,
  `one_lt_emb_fundPosUnit`, `zpowers_fundPosUnit_eq`, `fundPosUnit_unique`,
  `norm_fundPosUnit_eq_one`, `conjRealEmb_fundPosUnit`, `fundPosUnitCoordS`, `fundPosUnitCoordT`,
  `fundPosUnit_eq_coords`, `fundPosUnit_im_pos`, `trFundPosUnit_eq`, `two_lt_trFundPosUnit`: the
  canonical totally positive fundamental unit $\varepsilon_F > 1$ and its `basisThetaF`
  coordinates.
- `unitSignIndex`, `unitSignIndex_def`, `unitSignIndex_eq_two_iff_not_exists_norm_neg_one`,
  `unitSignIndex_eq_two_iff_not_hasNegOneNormUnit`, `unitSignIndex_eq_four_of_exists_norm_neg_one`,
  `unitSignIndex_eq_four_of_hasNegOneNormUnit`: exact $[\mathcal{O}_F^\times :
  \mathcal{O}_F^{\times,+}] \in \{2, 4\}$ dichotomy.
- `isMaximal_span_p`, `absNorm_span_p`, `units_ringOfIntegers_eq_range` (`ep_F_is_ep_K`),
  `mem_range_unitsMap`, `unitIndex_K_eq_one`: inertness of $p \mathcal{O}_F$, equality
  $\mathcal{O}_K^\times = \mathcal{O}_F^\times$, and $Q(K) = 1$.
- `quadFormF`, `quadFormF_def`, `quadFormF_ge_sq_add_sq`, `quadFormF_pos_of_ne_zero`: the positive
  definite binary quadratic form $Q_F(Y_1, Y_2)$.

## Source correspondence

- Section 2.1 (`ep_F_is_ep_K`, `ε_F`, `Q_F`) of
  `ATHAIDE_CARDWELL_THOMPSON.tex`.

## Formalization Notes

- Lines 91 and 321 state $\mathcal{O}_F^\times = \{\pm \varepsilon_F^j : j \in \mathbb{Z}\}$ and
  $[\mathcal{O}_F^\times : \mathcal{O}_F^{\times,+}] = 2$, which hold iff $F$ has no unit of norm
  $-1$; `unitSignIndex_eq_two_iff_not_hasNegOneNormUnit` and
  `unitSignIndex_eq_four_of_hasNegOneNormUnit` record both cases.
- Line 207 deduces $\varepsilon_K = \pm i$ from $N_{K/\mathbb{Q}}(\varepsilon_K) = \pm 1$ and
  $\varepsilon_K \in i\mathbb{R}$, omitting exclusion of $p \cdot \alpha^2$ factors; we prove
  `units_ringOfIntegers_eq_range` via $u / \tau u \in \mu_K = \{\pm 1\}$ and $p\mathcal{O}_F$-adic
  valuation parity.
-/

public section

namespace Papers.arxiv_2309_04066

open Polynomial NumberField Module
open scoped NumberField

/-! ### 1. Totally positive fundamental unit, conjugate embedding, and unit sign index -/

section FundamentalUnit

/-- The subgroup `O_F^{×,+}` of totally positive integer units of `F`. -/
noncomputable def posUnitsSubgroup (F : Type*) [Field F] : Subgroup (𝓞 F)ˣ :=
  NumberField.totallyPositiveIntegerUnits

/-- Definitional unfolding of `posUnitsSubgroup`. -/
theorem posUnitsSubgroup_def (F : Type*) [Field F] :
    posUnitsSubgroup F = NumberField.totallyPositiveIntegerUnits :=
  (rfl)

/-- Membership in `posUnitsSubgroup F` is total positivity of the image in `F`. -/
@[simp]
theorem mem_posUnitsSubgroup {F : Type*} [Field F] {u : (𝓞 F)ˣ} :
    u ∈ posUnitsSubgroup F ↔ NumberField.IsTotallyPositive (u : F) := by
  simp [posUnitsSubgroup_def]

/-- The conjugate real embedding `σ₂ : F →+* ℝ` sending `θd ↦ -ι(θd)`. -/
noncomputable def conjRealEmb {F : Type*} [Field F] [NumberField F] {d : ℤ} (hd1 : 1 < d)
    (hdsf : Squarefree d) {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F))
    (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤) (ι : F →+* ℝ) : F →+* ℝ :=
  ι.comp (NumberField.quadraticConj (minpoly_gen_eq hd1 hdsf hθd) hFgen).toRingHom

/-- Definitional unfolding of `conjRealEmb`. -/
theorem conjRealEmb_def {F : Type*} [Field F] [NumberField F] {d : ℤ} (hd1 : 1 < d)
    (hdsf : Squarefree d) {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F))
    (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤) (ι : F →+* ℝ) :
    conjRealEmb hd1 hdsf hθd hFgen ι =
      ι.comp (NumberField.quadraticConj (minpoly_gen_eq hd1 hdsf hθd) hFgen).toRingHom :=
  (rfl)

/-- `conjRealEmb` maps `θd` to `-ι(θd)`. -/
@[simp]
theorem conjRealEmb_gen {F : Type*} [Field F] [NumberField F] {d : ℤ} (hd1 : 1 < d)
    (hdsf : Squarefree d) {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F))
    (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤) (ι : F →+* ℝ) :
    conjRealEmb hd1 hdsf hθd hFgen ι (θd : F) = -ι (θd : F) := by
  simp [conjRealEmb_def]

/-- `conjRealEmb` differs from `ι` whenever `0 < ι(θd)`. -/
theorem conjRealEmb_ne {F : Type*} [Field F] [NumberField F] {d : ℤ} (hd1 : 1 < d)
    (hdsf : Squarefree d) {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F))
    (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤) (ι : F →+* ℝ) (hι : 0 < ι (θd : F)) :
    conjRealEmb hd1 hdsf hθd hFgen ι ≠ ι := by
  intro h
  have h1 := RingHom.congr_fun h (θd : F)
  rw [conjRealEmb_gen] at h1
  linarith

/-- Every real embedding of `F` is either `ι` or `conjRealEmb`. -/
theorem realRingHom_eq_or_eq_conjRealEmb {F : Type*} [Field F] [NumberField F] {d : ℤ}
    (hd1 : 1 < d) (hdsf : Squarefree d) {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F))
    (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤) (ι φ : F →+* ℝ) :
    φ = ι ∨ φ = conjRealEmb hd1 hdsf hθd hFgen ι := by
  rcases NumberField.realRingHom_eq_or_eq_comp_quadraticConj
      (minpoly_gen_eq hd1 hdsf hθd) hFgen ι φ with h | h
  · exact Or.inl h
  · exact Or.inr (RingHom.ext h)

/-- The field norm on `F` equals the product of the two real embeddings `ι` and `conjRealEmb`. -/
theorem norm_eq_mul_conjRealEmb {F : Type*} [Field F] [NumberField F] {d : ℤ} (hd1 : 1 < d)
    (hdsf : Squarefree d) {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F))
    (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤) (ι : F →+* ℝ) (x : F) :
    ((Algebra.norm ℚ x : ℚ) : ℝ) = ι x * conjRealEmb hd1 hdsf hθd hFgen ι x := by
  have h := congrArg ι (NumberField.algebraMap_norm_eq_mul_quadraticConj
    (minpoly_gen_eq hd1 hdsf hθd) hFgen x)
  rw [eq_ratCast (algebraMap ℚ F), map_ratCast, map_mul] at h
  exact h

/-- The field trace on `F` equals the sum of the two real embeddings `ι` and `conjRealEmb`. -/
theorem trace_eq_add_conjRealEmb {F : Type*} [Field F] [NumberField F] {d : ℤ} (hd1 : 1 < d)
    (hdsf : Squarefree d) {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F))
    (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤) (ι : F →+* ℝ) (x : F) :
    ((Algebra.trace ℚ F x : ℚ) : ℝ) = ι x + conjRealEmb hd1 hdsf hθd hFgen ι x := by
  have hdegF := finrank_rat_F_eq_two hd1 hdsf hθd hFgen
  obtain ⟨a, b, rfl⟩ := NumberField.exists_eq_add_mul_gen (minpoly_gen_eq hd1 hdsf hθd) hFgen x
  have hmul_smul : ((a : ℚ) : F) * (θd : F) = a • (θd : F) := by rw [Algebra.smul_def, eq_ratCast]
  rw [eq_ratCast (algebraMap ℚ F), eq_ratCast (algebraMap ℚ F), hmul_smul, map_add,
    ← eq_ratCast (algebraMap ℚ F), Algebra.trace_algebraMap, LinearMap.map_smul,
    NumberField.trace_gen_eq_zero (minpoly_gen_eq hd1 hdsf hθd), smul_zero, add_zero,
    Algebra.smul_def, hdegF]
  rw [← hmul_smul, map_add, map_add, map_mul, map_mul, conjRealEmb_gen, map_ratCast, eq_ratCast]
  simp
  ring

private lemma embedding_of_isReal_mk_ofReal {F : Type*} [Field F] (φ : F →+* ℝ) :
    have hw : (InfinitePlace.mk (Complex.ofRealHom.comp φ)).IsReal :=
      InfinitePlace.isReal_mk_iff.mpr (ComplexEmbedding.isReal_iff.mpr (by ext; simp))
    InfinitePlace.embedding_of_isReal hw = φ := by
  intro hw
  let w := InfinitePlace.mk (Complex.ofRealHom.comp φ)
  have hmk : InfinitePlace.mk w.embedding = InfinitePlace.mk (Complex.ofRealHom.comp φ) :=
    InfinitePlace.mk_embedding w
  have hemb : w.embedding = Complex.ofRealHom.comp φ := by
    rcases InfinitePlace.mk_eq_iff.mp hmk with h | h
    · exact h
    · have hconj := congrArg ComplexEmbedding.conjugate h
      rw [ComplexEmbedding.involutive_conjugate,
        ComplexEmbedding.isReal_iff.mp (ComplexEmbedding.isReal_iff.mpr (by ext; simp))] at hconj
      exact hconj
  ext x
  have hx := congrArg (fun f : F →+* ℂ ↦ f x) hemb
  rw [← InfinitePlace.embedding_of_isReal_apply hw] at hx
  exact Complex.ofReal_inj.mp hx

/-- An element of `F` is totally positive iff it is positive under both `ι` and `conjRealEmb`. -/
theorem isTotallyPositive_iff_pos_and_pos {F : Type*} [Field F] [NumberField F] {d : ℤ}
    (hd1 : 1 < d) (hdsf : Squarefree d) {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F))
    (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤) (ι : F →+* ℝ) (x : F) :
    NumberField.IsTotallyPositive x ↔ 0 < ι x ∧ 0 < conjRealEmb hd1 hdsf hθd hFgen ι x := by
  constructor
  · intro hx
    have hw1 : (InfinitePlace.mk (Complex.ofRealHom.comp ι)).IsReal :=
      InfinitePlace.isReal_mk_iff.mpr (ComplexEmbedding.isReal_iff.mpr (by ext; simp))
    have hw2 : (InfinitePlace.mk (Complex.ofRealHom.comp
        (conjRealEmb hd1 hdsf hθd hFgen ι))).IsReal :=
      InfinitePlace.isReal_mk_iff.mpr (ComplexEmbedding.isReal_iff.mpr (by ext; simp))
    have h1 := NumberField.isTotallyPositive_iff.mp hx _ hw1
    have h2 := NumberField.isTotallyPositive_iff.mp hx _ hw2
    rw [embedding_of_isReal_mk_ofReal] at h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine NumberField.isTotallyPositive_iff.mpr fun w hw ↦ ?_
    rcases realRingHom_eq_or_eq_conjRealEmb hd1 hdsf hθd hFgen ι
        (InfinitePlace.embedding_of_isReal hw) with h | h <;> rw [h]
    · exact h1
    · exact h2

/-- Existence of a fundamental unit `η` of `F` with `1 < ι(η)` generating `(𝓞 F)ˣ` modulo `{±1}`. -/
theorem exists_fundUnit_gt_one {F : Type*} [Field F] [NumberField F]
    (hF : Module.finrank ℚ F = 2) (hreal : IsTotallyReal F) (ι : F →+* ℝ) :
    ∃ η : (𝓞 F)ˣ, 1 < ι (η : F) ∧ Subgroup.closure {η} ⊔ NumberField.Units.torsion F = ⊤ := by
  let _ := hreal
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  have hr : NumberField.Units.rank F = 1 :=
    NumberField.Units.rank_eq_one_of_finrank_eq_two_of_isReal hF (IsTotallyReal.isReal w)
  obtain ⟨η₀, hη₀⟩ := NumberField.Units.exists_closure_sup_torsion_eq_top_of_rank_eq_one hr
  let η₁ : (𝓞 F)ˣ := if 0 < ι (η₀ : F) then η₀ else -η₀
  have hη₁_pos : 0 < ι (η₁ : F) := by
    dsimp only [η₁]
    split_ifs with h
    · exact h
    · have hne : ι (η₀ : F) ≠ 0 :=
        (_root_.map_ne_zero ι).mpr (RingOfIntegers.coe_ne_zero_iff.mpr η₀.ne_zero)
      simp only [Units.val_neg, map_neg, neg_pos]
      exact lt_of_le_of_ne (not_lt.mp h) hne
  have hη₁_gen : Subgroup.closure {η₁} ⊔ NumberField.Units.torsion F = ⊤ := by
    dsimp only [η₁]
    split_ifs with h_if
    · exact hη₀
    · rw [eq_top_iff, ← hη₀]
      refine sup_le ?_ le_sup_right
      rw [Subgroup.closure_le, Set.singleton_subset_iff]
      have hneg1 : (-1 : (𝓞 F)ˣ) ∈ NumberField.Units.torsion F :=
        (NumberField.Units.mem_torsion F).mpr fun w ↦ by
          rw [← NumberField.InfinitePlace.norm_embedding_eq]
          simp
      have hpow : (-1 : (𝓞 F)ˣ) * (-η₀) = η₀ := by simp
      rw [← hpow]
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_right hneg1)
        (Subgroup.mem_sup_left (Subgroup.subset_closure (by simp)))
  have hη₁_ne_one : ι (η₁ : F) ≠ 1 := by
    intro h1
    have hη₁_1 : η₁ = 1 := Units.ext <| RingOfIntegers.coe_injective <| ι.injective <| by
      simpa using h1
    rw [hη₁_1, Subgroup.closure_singleton_one, bot_sup_eq] at hη₁_gen
    exact NumberField.Units.fundSystem_notMem_torsion (K := F) ⟨0, by omega⟩
      (hη₁_gen ▸ Subgroup.mem_top _)
  let η : (𝓞 F)ˣ := if 1 < ι (η₁ : F) then η₁ else η₁⁻¹
  refine ⟨η, ?_, ?_⟩
  · dsimp only [η]
    split_ifs with h
    · exact h
    · have hlt : ι (η₁ : F) < 1 := lt_of_le_of_ne (not_lt.mp h) hη₁_ne_one
      have hinv : ι ((η₁⁻¹ : (𝓞 F)ˣ) : F) = (ι (η₁ : F))⁻¹ := by
        have hmul : ((η₁⁻¹ : (𝓞 F)ˣ) : F) * (η₁ : F) = 1 := by
          norm_cast
          exact congrArg (fun u : (𝓞 F)ˣ ↦ (u : 𝓞 F)) (inv_mul_cancel η₁)
        exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, hmul, map_one])
      rw [hinv]
      exact one_lt_inv_iff₀.mpr ⟨hη₁_pos, hlt⟩
  · dsimp only [η]
    split_ifs
    · exact hη₁_gen
    · simpa [Subgroup.closure_singleton_inv] using hη₁_gen

private lemma exists_unique_fundPosUnit {F : Type*} [Field F] [NumberField F] {d : ℤ}
    (hd1 : 1 < d) (hdsf : Squarefree d) {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F))
    (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤) (ι : F →+* ℝ) :
    ∃! ε : (𝓞 F)ˣ, NumberField.IsTotallyPositive (ε : F) ∧ 1 < ι (ε : F) ∧
      Subgroup.zpowers ε = posUnitsSubgroup F := by
  have hF := finrank_rat_F_eq_two hd1 hdsf hθd hFgen
  have hreal := isTotallyReal_F hd1 hdsf hθd hFgen
  let _ := hreal
  obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace F))
  obtain ⟨η, hη_gt, hη_gen⟩ := exists_fundUnit_gt_one hF hreal ι
  have hall_units : ∀ u : (𝓞 F)ˣ, ∃ k : ℤ, u = η ^ k ∨ u = -(η ^ k) := by
    intro u
    have hu : u ∈ Subgroup.closure {η} ⊔ NumberField.Units.torsion F := hη_gen ▸ Subgroup.mem_top u
    rw [← Subgroup.zpowers_eq_closure] at hu
    obtain ⟨a, ha, ζ, hζ, rfl⟩ := Subgroup.mem_sup.mp hu
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
    rcases TauCeti.NumberField.Units.torsion_eq_one_or_neg_one_of_isReal
        (IsTotallyReal.isReal w₀) ⟨ζ, hζ⟩ with h1 | h1
    · exact ⟨k, Or.inl (by simp [show ζ = 1 from h1])⟩
    · exact ⟨k, Or.inr (by simp [show ζ = -1 from h1])⟩
  have hnorm_cases : Algebra.norm ℤ (η : 𝓞 F) = 1 ∨ Algebra.norm ℤ (η : 𝓞 F) = -1 :=
    Int.isUnit_iff.mp (η.isUnit.map (Algebra.norm ℤ : 𝓞 F →* ℤ))
  have hη_pos : 0 < ι (η : F) := zero_lt_one.trans hη_gt
  have hη_zpow : ∀ (u : (𝓞 F)ˣ) (n : ℤ),
      algebraMap (𝓞 F) F ((u ^ n : (𝓞 F)ˣ) : 𝓞 F) =
        (algebraMap (𝓞 F) F (u : 𝓞 F)) ^ n := fun u n ↦ by
    change ((Units.map (algebraMap (𝓞 F) F).toMonoidHom (u ^ n) : Fˣ) : F) =
      (algebraMap (𝓞 F) F (u : 𝓞 F)) ^ n
    rw [map_zpow, Units.val_zpow_eq_zpow_val]
    rfl
  have hη_conj_eq : ∀ n : ℤ,
      conjRealEmb hd1 hdsf hθd hFgen ι ((η ^ n : (𝓞 F)ˣ) : F) =
        (Algebra.norm ℤ (η : 𝓞 F) : ℝ) ^ n * (ι (η : F)) ^ (-n) := by
    intro n
    rw [hη_zpow η n, map_zpow₀, zpow_neg, ← inv_zpow]
    have hη_norm := norm_eq_mul_conjRealEmb hd1 hdsf hθd hFgen ι (η : F)
    rw [← Algebra.coe_norm_int] at hη_norm
    have hη_norm' : ι (η : F) * conjRealEmb hd1 hdsf hθd hFgen ι (η : F) =
        (Algebra.norm ℤ (η : 𝓞 F) : ℝ) := by
      simpa using hη_norm.symm
    have hconj : conjRealEmb hd1 hdsf hθd hFgen ι (η : F) =
        (Algebra.norm ℤ (η : 𝓞 F) : ℝ) * (ι (η : F))⁻¹ := by
      calc conjRealEmb hd1 hdsf hθd hFgen ι (η : F)
          = (ι (η : F) * conjRealEmb hd1 hdsf hθd hFgen ι (η : F)) * (ι (η : F))⁻¹ := by
            rw [mul_comm (ι _), mul_assoc, mul_inv_cancel₀ hη_pos.ne', mul_one]
        _ = (Algebra.norm ℤ (η : 𝓞 F) : ℝ) * (ι (η : F))⁻¹ := by rw [hη_norm']
    rw [hconj, mul_zpow]
  have hex : ∃ ε : (𝓞 F)ˣ, NumberField.IsTotallyPositive (ε : F) ∧ 1 < ι (ε : F) ∧
      Subgroup.zpowers ε = posUnitsSubgroup F := by
    rcases hnorm_cases with hn1 | hnm1
    · refine ⟨η, ?_, hη_gt, ?_⟩
      · rw [isTotallyPositive_iff_pos_and_pos hd1 hdsf hθd hFgen ι]
        refine ⟨hη_pos, ?_⟩
        have h1 := hη_conj_eq 1
        simp only [zpow_one, zpow_neg, hn1, Int.cast_one, one_mul] at h1
        rw [h1]
        exact inv_pos.mpr hη_pos
      · ext u
        rw [Subgroup.mem_zpowers_iff, mem_posUnitsSubgroup,
          isTotallyPositive_iff_pos_and_pos hd1 hdsf hθd hFgen ι]
        constructor
        · rintro ⟨k, rfl⟩
          refine ⟨?_, ?_⟩
          · rw [hη_zpow η k, map_zpow₀]
            exact zpow_pos hη_pos k
          · rw [hη_conj_eq k, hn1]
            simp only [Int.cast_one, one_zpow, one_mul]
            exact zpow_pos hη_pos (-k)
        · rintro ⟨hu1, _⟩
          obtain ⟨k, rfl | rfl⟩ := hall_units u
          · exact ⟨k, rfl⟩
          · exfalso
            have hlt : ι ((-(η ^ k) : (𝓞 F)ˣ) : F) < 0 := by
              simp only [Units.val_neg, map_neg, neg_lt_zero]
              rw [hη_zpow η k, map_zpow₀]
              exact zpow_pos hη_pos k
            linarith
    · refine ⟨η ^ 2, ?_, ?_, ?_⟩
      · rw [isTotallyPositive_iff_pos_and_pos hd1 hdsf hθd hFgen ι]
        have hsq_coe : algebraMap (𝓞 F) F ((η ^ 2 : (𝓞 F)ˣ) : 𝓞 F) =
            (algebraMap (𝓞 F) F (η : 𝓞 F)) ^ 2 := by
          simp
        refine ⟨?_, ?_⟩
        · rw [hsq_coe, map_pow]
          exact pow_pos hη_pos 2
        · rw [hsq_coe, map_pow]
          exact sq_pos_iff.mpr ((_root_.map_ne_zero _).mpr
            (RingOfIntegers.coe_ne_zero_iff.mpr η.ne_zero))
      · have hsq_coe : algebraMap (𝓞 F) F ((η ^ 2 : (𝓞 F)ˣ) : 𝓞 F) =
            (algebraMap (𝓞 F) F (η : 𝓞 F)) ^ 2 := by
          simp
        rw [hsq_coe, map_pow]
        nlinarith
      · ext u
        rw [Subgroup.mem_zpowers_iff, mem_posUnitsSubgroup,
          isTotallyPositive_iff_pos_and_pos hd1 hdsf hθd hFgen ι]
        constructor
        · rintro ⟨m, rfl⟩
          have hpow_m : (η ^ 2) ^ m = η ^ (2 * m) := by
            rw [← zpow_natCast η 2, ← zpow_mul, Nat.cast_ofNat]
          rw [hpow_m]
          refine ⟨?_, ?_⟩
          · rw [hη_zpow η (2 * m), map_zpow₀]
            exact zpow_pos hη_pos _
          · rw [hη_conj_eq (2 * m), hnm1]
            simp only [Int.cast_neg, Int.cast_one, zpow_mul,
              show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, one_mul]
            exact zpow_pos hη_pos _
        · rintro ⟨hu1, hu2⟩
          obtain ⟨k, rfl | rfl⟩ := hall_units u
          · rw [hη_conj_eq k, hnm1] at hu2
            push_cast at hu2
            have hpow_pos : 0 < (ι (η : F)) ^ (-k) := zpow_pos hη_pos (-k)
            have hneg1 : 0 < (-1 : ℝ) ^ k := pos_of_mul_pos_left hu2 hpow_pos.le
            have heven : Even k := by
              rw [Int.even_iff]
              rcases Int.even_or_odd k with hk | hk
              · exact Int.even_iff.mp hk
              · exfalso
                have : (-1 : ℝ) ^ k = -1 := hk.neg_one_zpow
                linarith
            obtain ⟨m, rfl⟩ := heven
            exact ⟨m, by rw [← zpow_natCast η 2, ← zpow_mul, Nat.cast_ofNat, two_mul]⟩
          · exfalso
            have hlt : ι ((-(η ^ k) : (𝓞 F)ˣ) : F) < 0 := by
              simp only [Units.val_neg, map_neg, neg_lt_zero]
              rw [hη_zpow η k, map_zpow₀]
              exact zpow_pos hη_pos k
            linarith
  obtain ⟨ε, hε⟩ := hex
  refine ⟨ε, hε, fun ε' hε' ↦ ?_⟩
  have hmem1 : ε ∈ Subgroup.zpowers ε' := by rw [hε'.2.2, ← hε.2.2]; exact Subgroup.mem_zpowers ε
  have hmem2 : ε' ∈ Subgroup.zpowers ε := by rw [hε.2.2, ← hε'.2.2]; exact Subgroup.mem_zpowers ε'
  obtain ⟨a, ha⟩ := Subgroup.mem_zpowers_iff.mp hmem1
  obtain ⟨b, hb⟩ := Subgroup.mem_zpowers_iff.mp hmem2
  have hpow : ε' ^ (b * a) = ε' ^ (1 : ℤ) := by
    rw [mul_comm, zpow_mul, ha, hb, zpow_one]
  have hι_eq : (ι (ε' : F)) ^ (b * a) = (ι (ε' : F)) ^ (1 : ℤ) := by
    have h1 := congrArg (fun u : (𝓞 F)ˣ ↦ ι (u : F)) hpow
    rw [hη_zpow ε' (b * a), zpow_one, map_zpow₀] at h1
    simpa [zpow_one] using h1
  have hba : b * a = 1 := by
    by_contra hne
    have hgt1 : 1 < ι (ε' : F) := hε'.2.1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (ι (ε' : F)) ^ (b * a) < (ι (ε' : F)) ^ (1 : ℤ) :=
        zpow_lt_zpow_right₀ hgt1 hlt
      linarith
    · have : (ι (ε' : F)) ^ (1 : ℤ) < (ι (ε' : F)) ^ (b * a) :=
        zpow_lt_zpow_right₀ hgt1 hgt
      linarith
  have ha1 : a = 1 ∨ a = -1 := Int.isUnit_iff.mp ⟨⟨a, b, mul_comm b a ▸ hba, hba⟩, rfl⟩
  rcases ha1 with rfl | rfl
  · simpa using ha
  · exfalso
    have heq : ι (ε : F) = (ι (ε' : F))⁻¹ := by
      have h1 := congrArg (fun u : (𝓞 F)ˣ ↦ ι (u : F)) ha
      rw [hη_zpow ε' (-1), zpow_neg_one, map_inv₀] at h1
      exact h1.symm
    have hlt : ι (ε : F) < 1 := by rw [heq]; exact inv_lt_one_of_one_lt₀ hε'.2.1
    linarith [hε.2.1]

/-- The canonical totally positive fundamental unit `ε_F > 1` generating `O_F^{×,+}`. -/
noncomputable def fundPosUnit {F : Type*} [Field F] [NumberField F] {d : ℤ} (hd1 : 1 < d)
    (hdsf : Squarefree d) {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F))
    (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤) (ι : F →+* ℝ) : (𝓞 F)ˣ :=
  Classical.choose (exists_unique_fundPosUnit hd1 hdsf hθd hFgen ι).exists

/-- `fundPosUnit` is totally positive. -/
theorem fundPosUnit_isTotallyPositive {F : Type*} [Field F] [NumberField F] {d : ℤ} (hd1 : 1 < d)
    (hdsf : Squarefree d) {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F))
    (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤) (ι : F →+* ℝ) :
    NumberField.IsTotallyPositive ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F) :=
  (Classical.choose_spec (exists_unique_fundPosUnit hd1 hdsf hθd hFgen ι).exists).1

/-- `1 < ι(ε_F)`. -/
theorem one_lt_emb_fundPosUnit {F : Type*} [Field F] [NumberField F] {d : ℤ} (hd1 : 1 < d)
    (hdsf : Squarefree d) {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F))
    (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤) (ι : F →+* ℝ) :
    1 < ι ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F) :=
  (Classical.choose_spec (exists_unique_fundPosUnit hd1 hdsf hθd hFgen ι).exists).2.1

/-- `fundPosUnit` generates `posUnitsSubgroup F`. -/
theorem zpowers_fundPosUnit_eq {F : Type*} [Field F] [NumberField F] {d : ℤ} (hd1 : 1 < d)
    (hdsf : Squarefree d) {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F))
    (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤) (ι : F →+* ℝ) :
    Subgroup.zpowers (fundPosUnit hd1 hdsf hθd hFgen ι) = posUnitsSubgroup F :=
  (Classical.choose_spec (exists_unique_fundPosUnit hd1 hdsf hθd hFgen ι).exists).2.2

/-- Uniqueness of `fundPosUnit` as the totally positive generator `> 1` of `O_F^{×,+}`. -/
theorem fundPosUnit_unique {F : Type*} [Field F] [NumberField F] {d : ℤ} (hd1 : 1 < d)
    (hdsf : Squarefree d) {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F))
    (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤) (ι : F →+* ℝ) {ε : (𝓞 F)ˣ}
    (hpos : NumberField.IsTotallyPositive (ε : F)) (hgt : 1 < ι (ε : F))
    (hgen : Subgroup.zpowers ε = posUnitsSubgroup F) :
    ε = fundPosUnit hd1 hdsf hθd hFgen ι :=
  (exists_unique_fundPosUnit hd1 hdsf hθd hFgen ι).unique ⟨hpos, hgt, hgen⟩
    ⟨fundPosUnit_isTotallyPositive hd1 hdsf hθd hFgen ι,
      one_lt_emb_fundPosUnit hd1 hdsf hθd hFgen ι,
      zpowers_fundPosUnit_eq hd1 hdsf hθd hFgen ι⟩

/-- `fundPosUnit` has integer norm `1`. -/
theorem norm_fundPosUnit_eq_one {F : Type*} [Field F] [NumberField F] {d : ℤ} (hd1 : 1 < d)
    (hdsf : Squarefree d) {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F))
    (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤) (ι : F →+* ℝ) :
    Algebra.norm ℤ (fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) = 1 := by
  have hpos := (isTotallyPositive_iff_pos_and_pos hd1 hdsf hθd hFgen ι _).mp
    (fundPosUnit_isTotallyPositive hd1 hdsf hθd hFgen ι)
  have hmul_pos : (0 : ℝ) <
      ((Algebra.norm ℤ (fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : ℤ) : ℝ) := by
    have hq : ((Algebra.norm ℤ (fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : ℤ) : ℚ) =
        Algebra.norm ℚ ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F) :=
      Algebra.coe_norm_int _
    have hr : ((Algebra.norm ℤ (fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : ℤ) : ℝ) =
        ((Algebra.norm ℚ ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F) : ℚ) : ℝ) := by
      exact_mod_cast hq
    rw [hr, norm_eq_mul_conjRealEmb hd1 hdsf hθd hFgen ι]
    exact mul_pos hpos.1 hpos.2
  rcases Int.isUnit_iff.mp ((fundPosUnit hd1 hdsf hθd hFgen ι).isUnit.map
      (Algebra.norm ℤ : 𝓞 F →* ℤ)) with h | h
  · exact h
  · exfalso; rw [h] at hmul_pos; norm_num at hmul_pos

/-- Under `conjRealEmb`, `ε_F` maps to `ι(ε_F)⁻¹`. -/
theorem conjRealEmb_fundPosUnit {F : Type*} [Field F] [NumberField F] {d : ℤ} (hd1 : 1 < d)
    (hdsf : Squarefree d) {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F))
    (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤) (ι : F →+* ℝ) :
    conjRealEmb hd1 hdsf hθd hFgen ι ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F) =
      (ι ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F))⁻¹ := by
  have hnorm : ((Algebra.norm ℚ ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F) : ℚ) : ℝ) = 1 := by
    rw [← Algebra.coe_norm_int, norm_fundPosUnit_eq_one]
    simp
  rw [norm_eq_mul_conjRealEmb hd1 hdsf hθd hFgen ι] at hnorm
  exact eq_inv_of_mul_eq_one_right hnorm

/-- First `basisThetaF`-coordinate `s` of `fundPosUnit = s + t * θ_F`. -/
noncomputable def fundPosUnitCoordS {F : Type*} [Field F] [NumberField F] {d : ℤ} (hd1 : 1 < d)
    (hdsf : Squarefree d) {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F))
    (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤) (ι : F →+* ℝ) : ℤ :=
  (basisThetaF hd1 hdsf hθd hFgen).repr (fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) 0

/-- Second `basisThetaF`-coordinate `t` of `fundPosUnit = s + t * θ_F`. -/
noncomputable def fundPosUnitCoordT {F : Type*} [Field F] [NumberField F] {d : ℤ} (hd1 : 1 < d)
    (hdsf : Squarefree d) {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F))
    (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤) (ι : F →+* ℝ) : ℤ :=
  (basisThetaF hd1 hdsf hθd hFgen).repr (fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) 1

/-- Expansion `ε_F = s + t * θ_F` in `𝓞 F`. -/
theorem fundPosUnit_eq_coords {F : Type*} [Field F] [NumberField F] {d : ℤ} (hd1 : 1 < d)
    (hdsf : Squarefree d) {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F))
    (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤) (ι : F →+* ℝ) :
    (fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) =
      (fundPosUnitCoordS hd1 hdsf hθd hFgen ι : 𝓞 F) +
        (fundPosUnitCoordT hd1 hdsf hθd hFgen ι : 𝓞 F) * thetaF hd1 hdsf hθd := by
  have hsum := (basisThetaF hd1 hdsf hθd hFgen).sum_repr (fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F)
  rw [Fin.sum_univ_two, basisThetaF_zero, basisThetaF_one] at hsum
  simpa [fundPosUnitCoordS, fundPosUnitCoordT, zsmul_eq_mul] using hsum.symm

/-- The second `basisThetaF`-coordinate `t` of `ε_F` is strictly positive. -/
theorem fundPosUnit_im_pos {F : Type*} [Field F] [NumberField F] {d : ℤ} (hd1 : 1 < d)
    (hdsf : Squarefree d) {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F))
    (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤) (ι : F →+* ℝ) (hι : 0 < ι (θd : F)) :
    0 < fundPosUnitCoordT hd1 hdsf hθd hFgen ι := by
  have hcoords : ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F) =
      (fundPosUnitCoordS hd1 hdsf hθd hFgen ι : F) +
        (fundPosUnitCoordT hd1 hdsf hθd hFgen ι : F) * (thetaF hd1 hdsf hθd : F) := by
    have := congrArg (algebraMap (𝓞 F) F) (fundPosUnit_eq_coords hd1 hdsf hθd hFgen ι)
    simpa using this
  let σ₂ := conjRealEmb hd1 hdsf hθd hFgen ι
  have hdiff_ε : 0 < ι ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F) -
      σ₂ ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F) := by
    have hgt := one_lt_emb_fundPosUnit hd1 hdsf hθd hFgen ι
    have hinv : σ₂ ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F) =
        (ι ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F))⁻¹ :=
      conjRealEmb_fundPosUnit hd1 hdsf hθd hFgen ι
    rw [hinv]
    have : (ι ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F))⁻¹ < 1 :=
      inv_lt_one_of_one_lt₀ hgt
    linarith
  have hdiff_θ : 0 < ι (thetaF hd1 hdsf hθd : F) - σ₂ (thetaF hd1 hdsf hθd : F) := by
    by_cases hd4 : d % 4 = 1
    · rw [coe_thetaF, ite_eq_left hd4]
      have h1 : ι ((1 + (θd : F)) / 2) = (1 + ι (θd : F)) / 2 := by
        simp [map_div₀, map_add, map_one, map_ofNat]
      have h2 : σ₂ ((1 + (θd : F)) / 2) = (1 - ι (θd : F)) / 2 := by
        simp [σ₂, map_div₀, map_add, map_one, map_ofNat, sub_eq_add_neg]
      rw [h1, h2]
      linarith
    · rw [coe_thetaF, ite_eq_right hd4]
      change 0 < ι (θd : F) - conjRealEmb hd1 hdsf hθd hFgen ι (θd : F)
      rw [conjRealEmb_gen]
      linarith
  have hprod : ι ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F) -
      σ₂ ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F) =
      (fundPosUnitCoordT hd1 hdsf hθd hFgen ι : ℝ) *
        (ι (thetaF hd1 hdsf hθd : F) - σ₂ (thetaF hd1 hdsf hθd : F)) := by
    rw [hcoords, map_add, map_mul, map_intCast, map_intCast,
      map_add, map_mul, map_intCast, map_intCast]
    ring
  rw [hprod] at hdiff_ε
  have ht_real : (0 : ℝ) < (fundPosUnitCoordT hd1 hdsf hθd hFgen ι : ℝ) :=
    pos_of_mul_pos_left hdiff_ε hdiff_θ.le
  exact_mod_cast ht_real

/-- Integer trace formula `Tr(ε_F) = 2 * s + t * Tr(θ_F)`. -/
theorem trFundPosUnit_eq {F : Type*} [Field F] [NumberField F] {d : ℤ} (hd1 : 1 < d)
    (hdsf : Squarefree d) {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F))
    (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤) (ι : F →+* ℝ) :
    Algebra.trace ℤ (𝓞 F) (fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) =
      2 * fundPosUnitCoordS hd1 hdsf hθd hFgen ι +
        fundPosUnitCoordT hd1 hdsf hθd hFgen ι * trThetaF hd1 hdsf hθd := by
  have hrank : Module.finrank ℤ (𝓞 F) = 2 := by
    rw [RingOfIntegers.rank, finrank_rat_F_eq_two hd1 hdsf hθd hFgen]
  conv_lhs => rw [fundPosUnit_eq_coords hd1 hdsf hθd hFgen ι]
  rw [map_add, show (fundPosUnitCoordS hd1 hdsf hθd hFgen ι : 𝓞 F) =
      algebraMap ℤ (𝓞 F) (fundPosUnitCoordS hd1 hdsf hθd hFgen ι) from rfl,
    Algebra.trace_algebraMap, hrank, nsmul_eq_mul, Nat.cast_ofNat]
  have hmul : ((fundPosUnitCoordT hd1 hdsf hθd hFgen ι : 𝓞 F) * thetaF hd1 hdsf hθd) =
      fundPosUnitCoordT hd1 hdsf hθd hFgen ι • thetaF hd1 hdsf hθd := by
    rw [zsmul_eq_mul]
  rw [hmul, map_zsmul (Algebra.trace ℤ (𝓞 F)), smul_eq_mul, trThetaF_def]

/-- The trace of `ε_F` satisfies `2 < Tr_{F/ℚ}(ε_F)`. -/
theorem two_lt_trFundPosUnit {F : Type*} [Field F] [NumberField F] {d : ℤ} (hd1 : 1 < d)
    (hdsf : Squarefree d) {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F))
    (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤) (ι : F →+* ℝ) :
    2 < Algebra.trace ℤ (𝓞 F) (fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) := by
  have hgt := one_lt_emb_fundPosUnit hd1 hdsf hθd hFgen ι
  have htr : ((Algebra.trace ℤ (𝓞 F) (fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : ℤ) : ℝ) =
      ι ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F) +
        (ι ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F))⁻¹ := by
    have hq : ((Algebra.trace ℤ (𝓞 F) (fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : ℤ) : ℚ) =
        Algebra.trace ℚ F ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F) :=
      Algebra.coe_trace_int _
    have hr : ((Algebra.trace ℤ (𝓞 F) (fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : ℤ) : ℝ) =
        ((Algebra.trace ℚ F ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F) : ℚ) : ℝ) := by
      exact_mod_cast hq
    rw [hr, trace_eq_add_conjRealEmb hd1 hdsf hθd hFgen ι, conjRealEmb_fundPosUnit]
  have hx0 : (0 : ℝ) < ι ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F) := by linarith
  have h2 : (2 : ℝ) < ((Algebra.trace ℤ (𝓞 F)
      (fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : ℤ) : ℝ) := by
    rw [htr]
    have hmul : (2 : ℝ) * ι ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F) <
        (ι ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F)) ^ 2 + 1 := by
      nlinarith [sq_pos_iff.mpr (sub_ne_zero.mpr hgt.ne')]
    calc (2 : ℝ) = (2 * ι ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F)) /
          ι ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F) := by field_simp
      _ < ((ι ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F)) ^ 2 + 1) /
          ι ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F) := by gcongr
      _ = ι ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F) +
          (ι ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F))⁻¹ := by field_simp
  exact_mod_cast h2

/-- The unit sign index `[O_F^× : O_F^{×,+}]`. -/
noncomputable def unitSignIndex (F : Type*) [Field F] : ℕ :=
  (posUnitsSubgroup F).index

/-- Definitional unfolding of `unitSignIndex`. -/
theorem unitSignIndex_def (F : Type*) [Field F] :
    unitSignIndex F = (posUnitsSubgroup F).index :=
  (rfl)

private noncomputable def signPairHom {F : Type*} [Field F] [NumberField F] {d : ℤ}
    (hd1 : 1 < d) (hdsf : Squarefree d) {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F))
    (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤) (ι : F →+* ℝ) : (𝓞 F)ˣ →* ℤˣ × ℤˣ where
  toFun u := (if 0 < ι (u : F) then 1 else -1,
    if 0 < conjRealEmb hd1 hdsf hθd hFgen ι (u : F) then 1 else -1)
  map_one' := by simp
  map_mul' u v := by
    have hsgn : ∀ a b : ℝ, a ≠ 0 → b ≠ 0 →
        ((if 0 < a * b then (1 : ℤˣ) else -1) =
          (if 0 < a then 1 else -1) * (if 0 < b then 1 else -1)) := by
      intro a b ha hb
      rcases lt_or_gt_of_ne ha with ha' | ha' <;> rcases lt_or_gt_of_ne hb with hb' | hb'
      · simp [mul_pos_of_neg_of_neg ha' hb', not_lt.mpr ha'.le, not_lt.mpr hb'.le]
      · simp [not_lt.mpr (mul_neg_of_neg_of_pos ha' hb').le, not_lt.mpr ha'.le, hb']
      · simp [not_lt.mpr (mul_neg_of_pos_of_neg ha' hb').le, ha', not_lt.mpr hb'.le]
      · simp [mul_pos ha' hb', ha', hb']
    have hu1 : ι (u : F) ≠ 0 :=
      (_root_.map_ne_zero ι).mpr (RingOfIntegers.coe_ne_zero_iff.mpr u.ne_zero)
    have hv1 : ι (v : F) ≠ 0 :=
      (_root_.map_ne_zero ι).mpr (RingOfIntegers.coe_ne_zero_iff.mpr v.ne_zero)
    have hu2 : conjRealEmb hd1 hdsf hθd hFgen ι (u : F) ≠ 0 :=
      (_root_.map_ne_zero _).mpr (RingOfIntegers.coe_ne_zero_iff.mpr u.ne_zero)
    have hv2 : conjRealEmb hd1 hdsf hθd hFgen ι (v : F) ≠ 0 :=
      (_root_.map_ne_zero _).mpr (RingOfIntegers.coe_ne_zero_iff.mpr v.ne_zero)
    ext1 <;> simp [hsgn _ _ hu1 hv1, hsgn _ _ hu2 hv2]

private lemma ker_signPairHom {F : Type*} [Field F] [NumberField F] {d : ℤ}
    (hd1 : 1 < d) (hdsf : Squarefree d) {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F))
    (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤) (ι : F →+* ℝ) :
    (signPairHom hd1 hdsf hθd hFgen ι).ker = posUnitsSubgroup F := by
  ext u
  simp only [MonoidHom.mem_ker, signPairHom, MonoidHom.coe_mk, OneHom.coe_mk, Prod.ext_iff,
    Prod.fst_one, Prod.snd_one, mem_posUnitsSubgroup,
    isTotallyPositive_iff_pos_and_pos hd1 hdsf hθd hFgen ι]
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> by_contra hc <;> simp_all
  · rintro ⟨h1, h2⟩
    simp [h1, h2]

private lemma unitSignIndex_eq_four_aux {F : Type*} [Field F] [NumberField F] {d : ℤ}
    (hd1 : 1 < d) (hdsf : Squarefree d) {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F))
    (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤) (ι : F →+* ℝ)
    (hneg : ∃ u : (𝓞 F)ˣ, Algebra.norm ℤ (u : 𝓞 F) = -1) :
    unitSignIndex F = 4 := by
  obtain ⟨u₀, hu₀⟩ := hneg
  let u : (𝓞 F)ˣ := if 0 < ι (u₀ : F) then u₀ else -u₀
  have hu_norm : Algebra.norm ℤ (u : 𝓞 F) = -1 := by
    dsimp only [u]
    split_ifs
    · exact hu₀
    · have hrank : Module.finrank ℤ (𝓞 F) = 2 := by
        rw [RingOfIntegers.rank, finrank_rat_F_eq_two hd1 hdsf hθd hFgen]
      rw [Units.val_neg, show -(u₀ : 𝓞 F) = algebraMap ℤ (𝓞 F) (-1) * (u₀ : 𝓞 F) by simp,
        map_mul, Algebra.norm_algebraMap, hrank, hu₀]
      norm_num
  have hu1 : 0 < ι (u : F) := by
    dsimp only [u]
    split_ifs with h
    · exact h
    · have hne : ι (u₀ : F) ≠ 0 :=
        (_root_.map_ne_zero ι).mpr (RingOfIntegers.coe_ne_zero_iff.mpr u₀.ne_zero)
      simp only [Units.val_neg, map_neg, neg_pos]
      exact lt_of_le_of_ne (not_lt.mp h) hne
  have hu2 : conjRealEmb hd1 hdsf hθd hFgen ι (u : F) < 0 := by
    have hmul := norm_eq_mul_conjRealEmb hd1 hdsf hθd hFgen ι (u : F)
    rw [← Algebra.coe_norm_int, hu_norm] at hmul
    push_cast at hmul
    nlinarith
  have hsurj : Function.Surjective (signPairHom hd1 hdsf hθd hFgen ι) := by
    rintro ⟨a, b⟩
    rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl
    · exact ⟨1, by simp [signPairHom]⟩
    · exact ⟨u, by simp [signPairHom, hu1, not_lt.mpr hu2.le]⟩
    · refine ⟨-u, ?_⟩
      have hnu1 : ¬ 0 < ι ((-u : (𝓞 F)ˣ) : F) := by
        simp only [Units.val_neg, map_neg, not_lt]
        linarith
      have hnu2 : 0 < conjRealEmb hd1 hdsf hθd hFgen ι ((-u : (𝓞 F)ˣ) : F) := by
        simp only [Units.val_neg, map_neg, neg_pos]
        exact hu2
      simp only [signPairHom, MonoidHom.coe_mk, OneHom.coe_mk, Prod.mk.injEq]
      exact ⟨ite_eq_right hnu1, ite_eq_left hnu2⟩
    · exact ⟨-1, by simp [signPairHom]⟩
  rw [unitSignIndex_def, ← ker_signPairHom hd1 hdsf hθd hFgen ι, Subgroup.index_ker,
    MonoidHom.range_eq_top.mpr hsurj, Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_prod,
    Nat.card_eq_fintype_card]
  decide

private lemma unitSignIndex_eq_two_aux {F : Type*} [Field F] [NumberField F] {d : ℤ}
    (hd1 : 1 < d) (hdsf : Squarefree d) {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F))
    (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤) (ι : F →+* ℝ)
    (hnoneg : ¬ ∃ u : (𝓞 F)ˣ, Algebra.norm ℤ (u : 𝓞 F) = -1) :
    unitSignIndex F = 2 := by
  let f : (𝓞 F)ˣ →* ℤˣ :=
    { toFun u := if 0 < ι (u : F) then 1 else -1
      map_one' := by simp
      map_mul' u v := by
        have hu : ι (u : F) ≠ 0 :=
          (map_ne_zero ι).mpr (RingOfIntegers.coe_ne_zero_iff.mpr u.ne_zero)
        have hv : ι (v : F) ≠ 0 :=
          (map_ne_zero ι).mpr (RingOfIntegers.coe_ne_zero_iff.mpr v.ne_zero)
        rcases lt_or_gt_of_ne hu with hu' | hu' <;> rcases lt_or_gt_of_ne hv with hv' | hv'
        · simp [mul_pos_of_neg_of_neg hu' hv', not_lt.mpr hu'.le, not_lt.mpr hv'.le]
        · simp [not_lt.mpr (mul_neg_of_neg_of_pos hu' hv').le, not_lt.mpr hu'.le, hv']
        · simp [not_lt.mpr (mul_neg_of_pos_of_neg hu' hv').le, hu', not_lt.mpr hv'.le]
        · simp [mul_pos hu' hv', hu', hv'] }
  have hker : f.ker = posUnitsSubgroup F := by
    ext u
    rw [MonoidHom.mem_ker, mem_posUnitsSubgroup,
      isTotallyPositive_iff_pos_and_pos hd1 hdsf hθd hFgen ι]
    have hnorm1 : Algebra.norm ℤ (u : 𝓞 F) = 1 :=
      (Int.isUnit_iff.mp (u.isUnit.map (Algebra.norm ℤ : 𝓞 F →* ℤ))).resolve_right
        fun h ↦ hnoneg ⟨u, h⟩
    have hmul : ι (u : F) * conjRealEmb hd1 hdsf hθd hFgen ι (u : F) = 1 := by
      have := norm_eq_mul_conjRealEmb hd1 hdsf hθd hFgen ι (u : F)
      rw [← Algebra.coe_norm_int, hnorm1] at this
      simpa using this.symm
    have hsgn : 0 < conjRealEmb hd1 hdsf hθd hFgen ι (u : F) ↔ 0 < ι (u : F) := by
      constructor <;> intro h <;> nlinarith
    simp only [f, MonoidHom.coe_mk, OneHom.coe_mk, hsgn, and_self]
    constructor
    · intro h; by_contra hc; simp [hc] at h
    · intro h; simp [h]
  have hsurj : Function.Surjective f := by
    intro s
    rcases Int.units_eq_one_or s with rfl | rfl
    · exact ⟨1, by simp [f]⟩
    · exact ⟨-1, by simp [f]⟩
  rw [unitSignIndex_def, ← hker, Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurj,
    Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card]
  decide

/-- `[O_F^× : O_F^{×,+}] = 2` if and only if `O_F^×` has no unit of norm `-1`. -/
theorem unitSignIndex_eq_two_iff_not_exists_norm_neg_one {F : Type*} [Field F] [NumberField F]
    {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d) {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F))
    (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤) (ι : F →+* ℝ) :
    unitSignIndex F = 2 ↔ ¬ ∃ u : (𝓞 F)ˣ, Algebra.norm ℤ (u : 𝓞 F) = -1 := by
  constructor
  · intro h2 hneg
    have h4 := unitSignIndex_eq_four_aux hd1 hdsf hθd hFgen ι hneg
    omega
  · exact unitSignIndex_eq_two_aux hd1 hdsf hθd hFgen ι

/-- `[O_F^× : O_F^{×,+}] = 2` if and only if the maximal order of `F` has no unit of norm `-1`. -/
theorem unitSignIndex_eq_two_iff_not_hasNegOneNormUnit {F : Type*} [Field F] [NumberField F]
    {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d) {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F))
    (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤) (ι : F →+* ℝ) :
    unitSignIndex F = 2 ↔
      ¬ (TauCeti.GlobalNumberFields.maximalNumberFieldOrder F).HasNegOneNormUnit := by
  rw [unitSignIndex_eq_two_iff_not_exists_norm_neg_one hd1 hdsf hθd hFgen ι]
  apply not_congr
  rw [TauCeti.GlobalNumberFields.NumberFieldOrder.hasNegOneNormUnit_iff_norm_int]
  let O := TauCeti.GlobalNumberFields.maximalNumberFieldOrder F
  let e : 𝓞 F ≃ₐ[ℤ] O.toSubalgebra :=
    Subalgebra.equivOfEq (integralClosure ℤ F) O.toSubalgebra
      (TauCeti.GlobalNumberFields.maximalNumberFieldOrder_toSubalgebra F).symm
  let eu : (𝓞 F)ˣ ≃* O.toSubalgebraˣ := Units.mapEquiv e.toMulEquiv
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨eu u, ?_⟩, fun ⟨ε, hε⟩ ↦ ⟨eu.symm ε, ?_⟩⟩
  · simpa [eu, Algebra.norm_eq_of_algEquiv e] using hu
  · simpa [eu, Algebra.norm_eq_of_algEquiv e.symm] using hε

/-- When `O_F^×` has a unit of norm `-1`, `[O_F^× : O_F^{×,+}] = 4`. -/
theorem unitSignIndex_eq_four_of_exists_norm_neg_one {F : Type*} [Field F] [NumberField F]
    {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d) {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F))
    (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤) (ι : F →+* ℝ)
    (hneg : ∃ u : (𝓞 F)ˣ, Algebra.norm ℤ (u : 𝓞 F) = -1) :
    unitSignIndex F = 4 :=
  unitSignIndex_eq_four_aux hd1 hdsf hθd hFgen ι hneg

/-- When the maximal order of `F` has a unit of norm `-1`, `[O_F^× : O_F^{×,+}] = 4`. -/
theorem unitSignIndex_eq_four_of_hasNegOneNormUnit {F : Type*} [Field F] [NumberField F]
    {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d) {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F))
    (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤) (ι : F →+* ℝ)
    (hneg : (TauCeti.GlobalNumberFields.maximalNumberFieldOrder F).HasNegOneNormUnit) :
    unitSignIndex F = 4 := by
  by_contra h4
  have h2 : unitSignIndex F = 2 := by
    by_cases hex : ∃ u : (𝓞 F)ˣ, Algebra.norm ℤ (u : 𝓞 F) = -1
    · exact absurd (unitSignIndex_eq_four_aux hd1 hdsf hθd hFgen ι hex) h4
    · exact unitSignIndex_eq_two_aux hd1 hdsf hθd hFgen ι hex
  exact (unitSignIndex_eq_two_iff_not_hasNegOneNormUnit hd1 hdsf hθd hFgen ι).mp h2 hneg

end FundamentalUnit

/-! ### 2. Inert prime `p 𝓞 F`, unit equality `ep_F_is_ep_K`, and `unitIndex K = 1` -/

section UnitsEquality

/-- Because `p` is odd and `(d / p) = -1`, `p 𝓞 F` is a maximal ideal of `𝓞 F`. -/
theorem isMaximal_span_p {F : Type*} [Field F] [NumberField F] {d : ℤ} (hd1 : 1 < d)
    (hdsf : Squarefree d) {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F))
    (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤) {p : ℕ} [hp : Fact p.Prime] (hp7 : 7 ≤ p)
    (hpinert : legendreSym p d = -1) :
    (Ideal.span {(p : 𝓞 F)}).IsMaximal := by
  have hp_ndvd : ¬ (p : ℤ) ∣ d := by
    intro hdvd
    rw [(legendreSym.eq_zero_iff p d).mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd d p).mpr hdvd)]
      at hpinert
    norm_num at hpinert
  have hdegF := finrank_rat_F_eq_two hd1 hdsf hθd hFgen
  have hncard_ne : (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 F)).ncard ≠ 2 := by
    intro h
    rw [← hdegF, NumberField.ncard_primesOver_quadratic_iff (minpoly_gen_eq hd1 hdsf hθd) hFgen
      (by omega) hp_ndvd, hpinert] at h
    norm_num at h
  have hncard : (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 F)).ncard = 1 :=
    (NumberField.ncard_primesOver_eq_one_or_eq_two hdegF p).resolve_right hncard_ne
  have hnot_dvd_discr : ¬ (p : ℤ) ∣ NumberField.discr F := by
    rw [discr_F_eq hd1 hdsf hθd hFgen]
    split_ifs
    · exact hp_ndvd
    · intro h4d
      rcases (Nat.prime_iff_prime_int.mp hp.out).dvd_mul.mp h4d with h4 | hd
      · have : p ∣ 4 := by exact_mod_cast h4
        have : p ≤ 4 := Nat.le_of_dvd (by norm_num) this
        omega
      · exact hp_ndvd hd
  have hnot_ram : p ∉ NumberField.ramifiedPrimes F := by
    rw [NumberField.mem_ramifiedPrimes_iff_dvd_discr hp.out]
    exact hnot_dvd_discr
  have hunr : Algebra.IsUnramifiedIn (𝓞 F) (Ideal.span {(p : ℤ)}) := by
    by_contra h
    exact hnot_ram (NumberField.mem_ramifiedPrimes_iff.mpr ⟨hp.out, h⟩)
  obtain ⟨⟨P, hP_prime, hP_over⟩⟩ :=
    (inferInstance : Nonempty ((Ideal.span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 F)))
  have hsing : (Ideal.span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 F) = {P} := by
    obtain ⟨P₀, hP₀⟩ := Set.ncard_eq_one.mp hncard
    have hP_eq : P = P₀ := by
      have hmem : P ∈ ({P₀} : Set (Ideal (𝓞 F))) := hP₀ ▸ ⟨hP_prime, hP_over⟩
      simpa using hmem
    rwa [hP_eq]
  have he : P.ramificationIdx ℤ = 1 :=
    Algebra.IsUnramifiedIn.ramificationIdx_eq_one (R := ℤ) hunr ‹_›
  have hpZ0 : (Ideal.span {(p : ℤ)} : Ideal ℤ) ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    exact_mod_cast hp.out.ne_zero
  have hmap : (Ideal.span {(p : ℤ)} : Ideal ℤ).map (algebraMap ℤ (𝓞 F)) = P := by
    rw [Ideal.map_algebraMap_eq_finsetProd_pow hpZ0,
      Finset.prod_eq_single P (fun Q hQ hQP ↦ by
        exfalso
        have hmem : Q ∈ (Ideal.span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 F) :=
          Set.mem_toFinset.mp hQ
        rw [hsing] at hmem
        exact hQP hmem) (fun hP_nmem ↦ by
        exfalso
        exact hP_nmem (Set.mem_toFinset.mpr ⟨hP_prime, hP_over⟩)),
      he, pow_one]
  have hspan_eq : Ideal.span {(p : 𝓞 F)} = P := by
    rw [← hmap, Ideal.map_span, Set.image_singleton, map_natCast]
  rw [hspan_eq]
  have : P.LiesOver (Ideal.span {(p : ℤ)}) := hP_over
  have hP_ne_bot : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hpZ0 P
  exact Ring.DimensionLEOne.maximalOfPrime hP_ne_bot hP_prime

/-- The absolute norm of `p 𝓞 F` equals `p ^ 2`. -/
theorem absNorm_span_p {F : Type*} [Field F] [NumberField F] {d : ℤ} (hd1 : 1 < d)
    (hdsf : Squarefree d) {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F))
    (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤) (p : ℕ) :
    Ideal.absNorm (Ideal.span {(p : 𝓞 F)}) = p ^ 2 := by
  have hrank : Module.finrank ℤ (𝓞 F) = 2 := by
    rw [RingOfIntegers.rank, finrank_rat_F_eq_two hd1 hdsf hθd hFgen]
  rw [Ideal.absNorm_span_singleton, show (p : 𝓞 F) = algebraMap ℤ (𝓞 F) (p : ℤ) by simp,
    Algebra.norm_algebraMap, hrank]
  simp

/-- **Lemma `ep_F_is_ep_K`**: every unit of `𝓞 K` lies in the image of `(𝓞 F)ˣ`. -/
theorem units_ringOfIntegers_eq_range {F K : Type*} [Field F] [NumberField F] [Field K]
    [NumberField K] [Algebra F K] {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d) {θd : 𝓞 F}
    (hθd : (θd : F) ^ 2 = (d : F)) (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤)
    {p : ℕ} [hp : Fact p.Prime] (hp7 : 7 ≤ p) (hpinert : legendreSym p d = -1)
    {yK : K} (hyK : yK ^ 2 = -(p : K)) (hFK : Algebra.adjoin F {yK} = ⊤) :
    (Units.map (algebraMap (𝓞 F) (𝓞 K) : 𝓞 F →* 𝓞 K)).range = ⊤ := by
  rw [eq_top_iff]
  intro u _
  let τ := conjKF hd1 hdsf hθd hFgen hp.out.pos hyK hFK
  let τO := ringOfIntegersConjKF hd1 hdsf hθd hFgen hp.out.pos hyK hFK
  let u' : (𝓞 K)ˣ := Units.map τO.toMonoidHom u
  let w : (𝓞 K)ˣ := u * u'⁻¹
  have hw_tors : w ∈ NumberField.Units.torsion K := by
    rw [NumberField.Units.mem_torsion]
    intro v
    rw [← NumberField.InfinitePlace.norm_embedding_eq]
    have hemb : v.embedding (w : K) =
        v.embedding (u : K) / star (v.embedding (u : K)) := by
      have hu' : (u' : K) = τ (u : K) := coe_ringOfIntegersConjKF hd1 hdsf hθd hFgen hp.out.pos
        hyK hFK (u : 𝓞 K)
      have hstar := star_embedding_eq_embedding_conjKF hd1 hdsf hθd hFgen hp.out.pos hyK hFK
        v.embedding (u : K)
      change v.embedding (((u : 𝓞 K) * (u'⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) = _
      rw [RingOfIntegers.coe_eq_algebraMap, map_mul, map_mul, div_eq_mul_inv]
      congr 1
      have hinv : (u'⁻¹ : (𝓞 K)ˣ) * u' = 1 := inv_mul_cancel u'
      have hinvK : v.embedding ((u'⁻¹ : (𝓞 K)ˣ) : K) * v.embedding (u' : K) = 1 := by
        rw [← map_mul, ← map_mul, ← Units.val_mul, hinv, Units.val_one, map_one, map_one]
      rw [hu', ← hstar] at hinvK
      exact eq_inv_of_mul_eq_one_left hinvK
    rw [hemb, norm_div, norm_star]
    have hne : ‖v.embedding (u : K)‖ ≠ 0 :=
      norm_ne_zero_iff.mpr
        ((_root_.map_ne_zero _).mpr (RingOfIntegers.coe_ne_zero_iff.mpr u.ne_zero))
    exact div_self hne
  have htors_ord : NumberField.Units.torsionOrder K = 2 :=
    torsionOrder_K_eq_two hd1 hdsf hθd hFgen hp7 hpinert hyK hFK
  rcases TauCeti.NumberField.Units.torsion_eq_one_or_neg_one_of_torsionOrder_eq_two htors_ord
      ⟨w, hw_tors⟩ with hw1 | hwm1
  · have hu_eq : u = u' := eq_of_mul_inv_eq_one hw1
    have hτu : τ (u : K) = (u : K) := by
      have h1 := congrArg (fun x : (𝓞 K)ˣ ↦ (x : K)) hu_eq.symm
      simpa [u', τO, τ] using h1
    obtain ⟨a, ha⟩ := (conjKF_eq_self_iff_mem_range hd1 hdsf hθd hFgen hp.out.pos hyK hFK
      (u : K)).mp hτu
    have ha_int : IsIntegral ℤ a :=
      (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ F K) (algebraMap F K).injective).mp
        (ha ▸ (u : 𝓞 K).isIntegral_coe)
    let aO : 𝓞 F := ⟨a, ha_int⟩
    have haO : algebraMap (𝓞 F) (𝓞 K) aO = (u : 𝓞 K) :=
      RingOfIntegers.coe_injective (by
        rw [← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 K) K,
          IsScalarTower.algebraMap_apply (𝓞 F) F K]
        exact ha)
    have hτu_inv : τ ((u⁻¹ : (𝓞 K)ˣ) : K) = ((u⁻¹ : (𝓞 K)ˣ) : K) := by
      have h1 : (u⁻¹ : (𝓞 K)ˣ) = Units.map τO.toMonoidHom (u⁻¹) := by
        rw [map_inv]; exact congrArg Inv.inv hu_eq
      have h2 := congrArg (fun x : (𝓞 K)ˣ ↦ (x : K)) h1.symm
      simpa [τO, τ] using h2
    obtain ⟨b, hb⟩ := (conjKF_eq_self_iff_mem_range hd1 hdsf hθd hFgen hp.out.pos hyK hFK
      ((u⁻¹ : (𝓞 K)ˣ) : K)).mp hτu_inv
    have hb_int : IsIntegral ℤ b :=
      (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ F K) (algebraMap F K).injective).mp
        (hb ▸ (u⁻¹ : (𝓞 K)ˣ).1.isIntegral_coe)
    let bO : 𝓞 F := ⟨b, hb_int⟩
    have hbO : algebraMap (𝓞 F) (𝓞 K) bO = ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) :=
      RingOfIntegers.coe_injective (by
        rw [← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 K) K,
          IsScalarTower.algebraMap_apply (𝓞 F) F K]
        exact hb)
    have hab : aO * bO = 1 := (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 K)) (by
      rw [map_mul, haO, hbO, map_one, ← Units.val_mul, mul_inv_cancel, Units.val_one])
    refine ⟨⟨aO, bO, hab, mul_comm aO bO ▸ hab⟩, Units.ext haO⟩
  · exfalso
    have hwm1' : w = -1 := by simpa using hwm1
    have hu_eq : u = -u' := by
      calc u = (u * u'⁻¹) * u' := by group
        _ = (-1) * u' := by rw [show u * u'⁻¹ = w from rfl, hwm1']
        _ = -u' := by simp
    have hτu : τ (u : K) = -(u : K) := by
      have h1 := congrArg (fun x : (𝓞 K)ˣ ↦ (x : K)) hu_eq.symm
      have h1' : -τ (u : K) = (u : K) := by
        simpa [u', τO, τ, RingOfIntegers.coe_eq_algebraMap] using h1
      linear_combination -h1'
    have hy0 : yK ≠ 0 := fun h0 ↦ yK_notMem_range hd1 hdsf hθd hFgen hp.out.pos hyK
      ⟨0, by simp [h0]⟩
    have hτ_div : τ ((u : K) / yK) = (u : K) / yK := by
      rw [map_div₀, hτu, conjKF_yK, neg_div_neg_eq]
    obtain ⟨β, hβ⟩ := (conjKF_eq_self_iff_mem_range hd1 hdsf hθd hFgen hp.out.pos hyK hFK
      ((u : K) / yK)).mp hτ_div
    have hu_eq_β : (u : K) = algebraMap F K β * yK := by
      rw [hβ, div_mul_cancel₀ _ hy0]
    have hsq_eq : algebraMap F K (-(p : F) * β ^ 2) = ((u ^ 2 : (𝓞 K)ˣ) : K) := by
      rw [Units.val_pow_eq_pow_val, map_pow, hu_eq_β, mul_pow, hyK, map_mul, map_neg,
        map_natCast, map_pow]
      ring
    have hsq_inv : algebraMap F K ((-(p : F) * β ^ 2)⁻¹) = (((u⁻¹) ^ 2 : (𝓞 K)ˣ) : K) := by
      have hmul : ((u ^ 2 : (𝓞 K)ˣ) : K) * (((u⁻¹) ^ 2 : (𝓞 K)ˣ) : K) = 1 := by
        rw [← map_mul, ← Units.val_mul]
        simp
      rw [map_inv₀, hsq_eq]
      exact (eq_inv_of_mul_eq_one_right hmul).symm
    have hint1 : IsIntegral ℤ (-(p : F) * β ^ 2) :=
      (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ F K) (algebraMap F K).injective).mp
        (hsq_eq ▸ (u ^ 2 : (𝓞 K)ˣ).1.isIntegral_coe)
    have hint2 : IsIntegral ℤ (-(p : F) * β ^ 2)⁻¹ :=
      (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ F K) (algebraMap F K).injective).mp
        (hsq_inv ▸ ((u⁻¹) ^ 2 : (𝓞 K)ˣ).1.isIntegral_coe)
    have hp_max := isMaximal_span_p hd1 hdsf hθd hFgen hp7 hpinert
    have hp_ne_bot : Ideal.span {(p : 𝓞 F)} ≠ ⊥ := by
      rw [ne_eq, Ideal.span_singleton_eq_bot]
      exact_mod_cast hp.out.ne_zero
    let vp : IsDedekindDomain.HeightOneSpectrum (𝓞 F) :=
      ⟨Ideal.span {(p : 𝓞 F)}, hp_max.isPrime, hp_ne_bot⟩
    have hval1 : vp.valuation F (-(p : F) * β ^ 2) ≤ 1 := by
      let z : 𝓞 F := ⟨-(p : F) * β ^ 2, hint1⟩
      rw [show -(p : F) * β ^ 2 = algebraMap (𝓞 F) F z from rfl, vp.valuation_of_algebraMap]
      exact vp.intValuation_le_one z
    have hval2 : vp.valuation F (-(p : F) * β ^ 2)⁻¹ ≤ 1 := by
      let z : 𝓞 F := ⟨(-(p : F) * β ^ 2)⁻¹, hint2⟩
      rw [show (-(p : F) * β ^ 2)⁻¹ = algebraMap (𝓞 F) F z from rfl, vp.valuation_of_algebraMap]
      exact vp.intValuation_le_one z
    have hval_eq : vp.valuation F (-(p : F) * β ^ 2) = 1 := by
      refine le_antisymm hval1 (le_of_not_gt fun hlt ↦ ?_)
      have hne0 : (-(p : F) * β ^ 2) ≠ 0 := fun h0 ↦ by
        have := congrArg (algebraMap F K) h0
        rw [hsq_eq, map_zero] at this
        exact RingOfIntegers.coe_ne_zero_iff.mpr (u ^ 2).ne_zero this
      have hmul : vp.valuation F (-(p : F) * β ^ 2) * vp.valuation F (-(p : F) * β ^ 2)⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hne0, map_one]
      have hlt1 : vp.valuation F (-(p : F) * β ^ 2) * vp.valuation F (-(p : F) * β ^ 2)⁻¹ < 1 :=
        calc vp.valuation F (-(p : F) * β ^ 2) * vp.valuation F (-(p : F) * β ^ 2)⁻¹
            ≤ vp.valuation F (-(p : F) * β ^ 2) * 1 :=
              mul_le_mul_of_nonneg_left hval2 zero_le
          _ = vp.valuation F (-(p : F) * β ^ 2) := mul_one _
          _ < 1 := hlt
      exact hlt1.ne hmul
    have hvp_p : vp.valuation F (p : F) = WithZero.exp (-1) := by
      rw [← map_natCast (algebraMap (𝓞 F) F) p, vp.valuation_of_algebraMap]
      exact vp.intValuation_singleton (by exact_mod_cast hp.out.ne_zero) rfl
    have hβ0 : β ≠ 0 := fun h0 ↦
      RingOfIntegers.coe_ne_zero_iff.mpr u.ne_zero (by rw [hu_eq_β, h0, map_zero, zero_mul])
    have hvβ0 : vp.valuation F β ≠ 0 := (vp.valuation F).ne_zero_iff.mpr hβ0
    have hpow_eq : WithZero.exp (-1 + 2 * WithZero.log (vp.valuation F β)) = 1 := by
      calc WithZero.exp (-1 + 2 * WithZero.log (vp.valuation F β))
          = WithZero.exp (-1) * (WithZero.exp (WithZero.log (vp.valuation F β))) ^ 2 := by
            rw [WithZero.exp_add, two_mul, WithZero.exp_add, sq]
        _ = vp.valuation F (p : F) * (vp.valuation F β) ^ 2 := by
            rw [← hvp_p, WithZero.exp_log hvβ0]
        _ = vp.valuation F (-(p : F) * β ^ 2) := by
            rw [map_mul, Valuation.map_neg, map_pow]
        _ = 1 := hval_eq
    have hexp_zero : -1 + 2 * WithZero.log (vp.valuation F β) = 0 :=
      WithZero.exp_inj.mp (by simpa using hpow_eq)
    omega

/-- **Elementwise form of `ep_F_is_ep_K`**: every `u : (𝓞 K)ˣ` is the image of some `v : (𝓞 F)ˣ`. -/
theorem mem_range_unitsMap {F K : Type*} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d) {θd : 𝓞 F}
    (hθd : (θd : F) ^ 2 = (d : F)) (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤)
    {p : ℕ} [hp : Fact p.Prime] (hp7 : 7 ≤ p) (hpinert : legendreSym p d = -1)
    {yK : K} (hyK : yK ^ 2 = -(p : K)) (hFK : Algebra.adjoin F {yK} = ⊤) (u : (𝓞 K)ˣ) :
    ∃ v : (𝓞 F)ˣ, Units.map (algebraMap (𝓞 F) (𝓞 K) : 𝓞 F →* 𝓞 K) v = u :=
  (units_ringOfIntegers_eq_range hd1 hdsf hθd hFgen hp7 hpinert hyK hFK).ge (Subgroup.mem_top u)

/-- The Herglotz–Kuroda unit index `Q(K) = 1`. -/
theorem unitIndex_K_eq_one {F K : Type*} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] {d : ℤ} (hd1 : 1 < d) (hdsf : Squarefree d) {θd : 𝓞 F}
    (hθd : (θd : F) ^ 2 = (d : F)) (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤)
    {p : ℕ} [hp : Fact p.Prime] (hp7 : 7 ≤ p) (hpinert : legendreSym p d = -1)
    {yK : K} (hyK : yK ^ 2 = -(p : K)) (hFK : Algebra.adjoin F {yK} = ⊤) :
    have : IsGalois ℚ K := isGalois_rat_K hθd hFgen hyK hFK
    TauCeti.Multiquadratic.unitIndex K = 1 := by
  intro hgal
  rw [TauCeti.Multiquadratic.unitIndex_def, Subgroup.index_eq_one]
  refine eq_top_iff.mpr fun u _ ↦ Subgroup.mem_sup_left ?_
  obtain ⟨v, rfl⟩ := mem_range_unitsMap hd1 hdsf hθd hFgen hp7 hpinert hyK hFK u
  let f : F →ₐ[ℚ] K := IsScalarTower.toAlgHom ℚ F K
  let E : IntermediateField ℚ K := f.fieldRange
  have hE_deg : Module.finrank ℚ E = 2 := by
    rw [← LinearEquiv.finrank_eq f.equivFieldRange.toLinearEquiv]
    exact finrank_rat_F_eq_two hd1 hdsf hθd hFgen
  have hE_mem : E ∈ TauCeti.Multiquadratic.quadraticSubfields ℚ K :=
    (TauCeti.Multiquadratic.mem_quadraticSubfields_iff E).mpr hE_deg
  let e : F ≃+* E := f.equivFieldRange.toRingEquiv
  let vE : (𝓞 E)ˣ := Units.map (RingOfIntegers.mapRingHom e.toRingHom).toMonoidHom v
  have hvE : TauCeti.Multiquadratic.subfieldUnitHom E vE =
      Units.map (algebraMap (𝓞 F) (𝓞 K) : 𝓞 F →* 𝓞 K) v := by
    apply NumberField.Units.coe_injective K
    change (algebraMap E K) ((RingOfIntegers.mapRingHom e.toRingHom (v : 𝓞 F) : E)) =
      algebraMap (𝓞 K) K (algebraMap (𝓞 F) (𝓞 K) (v : 𝓞 F))
    rw [RingOfIntegers.mapRingHom_apply, ← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 K) K,
      IsScalarTower.algebraMap_apply (𝓞 F) F K]
    rfl
  rw [← hvE]
  exact TauCeti.Multiquadratic.subfieldUnitHom_mem_subfieldUnitSubgroup hE_mem vE

end UnitsEquality

/-! ### 3. The quadratic form `Q_F` -/

section QuadraticForm

/-- The positive definite binary quadratic form
`Q_F(Y₁, Y₂) = Tr(ε_F) * Y₁^2 + 4 * Y₁ * Y₂ + Tr(ε_F) * Y₂^2`. -/
noncomputable def quadFormF (F : Type*) [Field F] [NumberField F] {d : ℤ} (hd1 : 1 < d)
    (hdsf : Squarefree d) {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F))
    (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤) (ι : F →+* ℝ) (Y₁ Y₂ : ℚ) : ℚ :=
  Algebra.trace ℚ F ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F) * Y₁ ^ 2 + 4 * Y₁ * Y₂ +
    Algebra.trace ℚ F ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F) * Y₂ ^ 2

/-- Definitional unfolding of `quadFormF`. -/
theorem quadFormF_def (F : Type*) [Field F] [NumberField F] {d : ℤ} (hd1 : 1 < d)
    (hdsf : Squarefree d) {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F))
    (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤) (ι : F →+* ℝ) (Y₁ Y₂ : ℚ) :
    quadFormF F hd1 hdsf hθd hFgen ι Y₁ Y₂ =
      Algebra.trace ℚ F ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F) * Y₁ ^ 2 +
        4 * Y₁ * Y₂ +
        Algebra.trace ℚ F ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F) * Y₂ ^ 2 :=
  (rfl)

/-- Lower bound `Y₁^2 + Y₂^2 ≤ Q_F(Y₁, Y₂)` from `3 ≤ Tr(ε_F)`. -/
theorem quadFormF_ge_sq_add_sq (F : Type*) [Field F] [NumberField F] {d : ℤ} (hd1 : 1 < d)
    (hdsf : Squarefree d) {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F))
    (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤) (ι : F →+* ℝ) (Y₁ Y₂ : ℚ) :
    Y₁ ^ 2 + Y₂ ^ 2 ≤ quadFormF F hd1 hdsf hθd hFgen ι Y₁ Y₂ := by
  have htr_gt := two_lt_trFundPosUnit hd1 hdsf hθd hFgen ι
  have htr3 : (3 : ℚ) ≤ Algebra.trace ℚ F ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F) := by
    rw [← Algebra.coe_trace_int]
    exact_mod_cast htr_gt
  rw [quadFormF_def]
  have hdiff : Algebra.trace ℚ F ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F) * Y₁ ^ 2 +
      4 * Y₁ * Y₂ +
      Algebra.trace ℚ F ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F) * Y₂ ^ 2 -
      (Y₁ ^ 2 + Y₂ ^ 2) =
      (Algebra.trace ℚ F ((fundPosUnit hd1 hdsf hθd hFgen ι : 𝓞 F) : F) - 3) *
        (Y₁ ^ 2 + Y₂ ^ 2) + 2 * (Y₁ + Y₂) ^ 2 := by
    ring
  nlinarith [sq_nonneg Y₁, sq_nonneg Y₂, sq_nonneg (Y₁ + Y₂)]

/-- `quadFormF` is positive definite: `0 < Q_F(Y₁, Y₂)` whenever `(Y₁, Y₂) ≠ (0, 0)`. -/
theorem quadFormF_pos_of_ne_zero (F : Type*) [Field F] [NumberField F] {d : ℤ} (hd1 : 1 < d)
    (hdsf : Squarefree d) {θd : 𝓞 F} (hθd : (θd : F) ^ 2 = (d : F))
    (hFgen : Algebra.adjoin ℚ {(θd : F)} = ⊤) (ι : F →+* ℝ) {Y₁ Y₂ : ℚ}
    (hY : Y₁ ≠ 0 ∨ Y₂ ≠ 0) :
    0 < quadFormF F hd1 hdsf hθd hFgen ι Y₁ Y₂ := by
  have hge := quadFormF_ge_sq_add_sq F hd1 hdsf hθd hFgen ι Y₁ Y₂
  have hpos : 0 < Y₁ ^ 2 + Y₂ ^ 2 := by
    rcases hY with h1 | h2
    · exact add_pos_of_pos_of_nonneg (sq_pos_iff.mpr h1) (sq_nonneg Y₂)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg Y₁) (sq_pos_iff.mpr h2)
  linarith

end QuadraticForm

end Papers.arxiv_2309_04066
