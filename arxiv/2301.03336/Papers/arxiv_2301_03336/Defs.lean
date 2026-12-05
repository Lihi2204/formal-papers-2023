module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amor Fahem, Aref Jeribi, Najib Kaddachi,
   "On existence theorems of a functional differential equations in partially ordered Banach
   algebras", arXiv:2301.03336v1, https://arxiv.org/abs/2301.03336. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.FixedPoints.KuratowskiMeasure
public import PaperLib.Topology.FixedPoint.ComparisonFunction
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Analysis.Normed.Algebra.Basic
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# Foundations for Partially Ordered Banach Algebras and Partial Noncompactness

This module establishes the foundational definitions and auxiliary lemmas from Section 2 of
Fahem, Jeribi, and Kaddachi (`arXiv:2301.03336v1`):

- The positive cone `positiveCone` and monotonicity of multiplication on positive elements.
- Order comparability (`AreComparable`), regularity (`IsOrderRegular`), and order-norm
  compatibility (`IsOrderNormCompatibleOn`, `IsOrderNormCompatible`).
- Set norm `setNorm`, properties of the partial Kuratowski measure of noncompactness on bounded
  chains (`Dynamics.kuratowskiMeasure`), Kuratowski's intersection theorem for nested closed
  bounded sets, and the submultiplicative product bound (`kuratowskiMeasure_mul_le`).
- Dominating $\mathcal{D}$-functions (`IsDFunction`), right-continuity, convergence of iterates via
  `IsComparisonFunction`, algebraic closure properties, and positive lower bounds for $r - \psi(r)$
  on compact intervals $[\varepsilon, R]$.
- Partial Lipschitz, partial contraction, partial set-contraction, partial continuity, partial
  compactness, and orbital continuity/completeness notions for operators on partially ordered Banach
  algebras.

## Main declarations

- `Papers.arxiv_2301_03336.positiveCone`,
  `Papers.arxiv_2301_03336.mul_le_mul_of_mem_positiveCone`: positive cone and multiplication
  monotonicity.
- `Papers.arxiv_2301_03336.AreComparable`, `Papers.arxiv_2301_03336.IsOrderRegular`,
  `Papers.arxiv_2301_03336.IsOrderNormCompatibleOn`,
  `Papers.arxiv_2301_03336.IsOrderNormCompatible`: order-topological compatibility predicates.
- `Papers.arxiv_2301_03336.setNorm`, `Papers.arxiv_2301_03336.kuratowskiMeasure_mul_le`,
  `Papers.arxiv_2301_03336.kuratowskiMeasure_iInter_eq_zero`: product bound and Kuratowski
  intersection theorem for the partial Kuratowski measure of noncompactness.
- `Papers.arxiv_2301_03336.IsDFunction`,
  `Papers.arxiv_2301_03336.IsDFunction.isComparisonFunction_of_lt`,
  `Papers.arxiv_2301_03336.IsDFunction.exists_pos_le_sub_of_lt`: $\mathcal{D}$-functions and
  uniform contraction margins on compact intervals.
- `Papers.arxiv_2301_03336.IsPositiveOperatorOn`,
  `Papers.arxiv_2301_03336.IsPartiallyDLipschitzOn`,
  `Papers.arxiv_2301_03336.IsPartiallyDContractionOn`,
  `Papers.arxiv_2301_03336.IsPartiallyDSetLipschitzOn`,
  `Papers.arxiv_2301_03336.IsPartiallyDSetContractionOn`,
  `Papers.arxiv_2301_03336.IsPartiallyContinuousOn`,
  `Papers.arxiv_2301_03336.IsPartiallyBoundedOn`,
  `Papers.arxiv_2301_03336.IsPartiallyCompactOn`,
  `Papers.arxiv_2301_03336.IsPartiallyCompletelyContinuousOn`: partial operator classes.

## Source correspondence

Corresponds to Section 2 of `main.tex` (`arXiv:2301.03336v1`):

- Section 2 positive cone & Lemma 2.1 (`\cite{dhage3}`): `positiveCone`, `mem_positiveCone_iff`,
  `mul_mem_positiveCone`, `mul_le_mul_of_mem_positiveCone`.
- Section 2 order regularity & Definition 2.9: `AreComparable`, `IsOrderRegular`,
  `OrderClosedTopology.isOrderRegular`, `IsOrderNormCompatibleOn`, `IsOrderNormCompatible`.
- Definition 2.1 & Lemma 2.2: `setNorm`, `kuratowskiMeasure_mul_le`,
  `kuratowskiMeasure_iInter_eq_zero`.
- Definitions 2.2–2.8 & Definition 2.10: `IsPositiveOperatorOn`, `IsDFunction`,
  `IsPartiallyDLipschitzOn`, `IsPartiallyContractionOn`, `IsPartiallyDContractionOn`,
  `IsPartiallyDSetLipschitzOn`, `IsPartiallyDSetContractionOn`, `IsPartiallyContinuousOn`,
  `IsPartiallyBoundedOn`, `IsPartiallyCompactOn`, `IsPartiallyTotallyBoundedOn`,
  `IsPartiallyCompletelyContinuousOn`, `IsOrbitallyContinuousOn`, `IsOrbitallyCompleteOn`.
-/

public section

namespace Papers.arxiv_2301_03336

open Set Filter Metric Bornology Topology Dynamics
open scoped Pointwise

section OrderAndCone

variable {E : Type*}

/-- Two elements `x, y` of a preordered space are *comparable* if `x ≤ y` or `y ≤ x`. -/
@[expose] def AreComparable [Preorder E] (x y : E) : Prop :=
  x ≤ y ∨ y ≤ x

/-- Definitional equality for `AreComparable`. -/
theorem areComparable_def [Preorder E] (x y : E) :
    AreComparable x y = (x ≤ y ∨ y ≤ x) := rfl

/-- Characterization of `AreComparable`. -/
@[simp, grind =]
theorem areComparable_iff [Preorder E] (x y : E) :
    AreComparable x y ↔ x ≤ y ∨ y ≤ x := Iff.rfl

/-- Symmetry of comparability. -/
theorem AreComparable.symm [Preorder E] {x y : E} (h : AreComparable x y) :
    AreComparable y x := Or.symm h

/-- Reflexivity of comparability. -/
theorem areComparable_refl [Preorder E] (x : E) : AreComparable x x := Or.inl le_rfl

/-- Any two elements of a chain are comparable. -/
theorem isChain_areComparable [Preorder E] {C : Set E} (hC : IsChain (· ≤ ·) C)
    {x y : E} (hx : x ∈ C) (hy : y ∈ C) : AreComparable x y := by
  rcases eq_or_ne x y with rfl | hne
  · exact areComparable_refl x
  · exact hC hx hy hne

/-- The positive cone $E^+ = \{x \in E \mid 0 \le x\}$ of a preordered additive group. -/
@[expose] def positiveCone (E : Type*) [Zero E] [Preorder E] : Set E :=
  Ici (0 : E)

/-- Membership characterization for `positiveCone`. -/
@[simp, grind =]
theorem mem_positiveCone_iff [Zero E] [Preorder E] {x : E} :
    x ∈ positiveCone E ↔ 0 ≤ x := Iff.rfl

/-- Closure of `positiveCone` under multiplication in an ordered ring. -/
theorem mul_mem_positiveCone [NonUnitalNonAssocSemiring E] [PartialOrder E]
    [PosMulMono E] {u v : E} (hu : u ∈ positiveCone E) (hv : v ∈ positiveCone E) :
    u * v ∈ positiveCone E :=
  mul_nonneg hu hv

/-- Lemma 2.1 of `arXiv:2301.03336v1`: if `u₁, u₂, v₁, v₂ ∈ E⁺` satisfy `u₁ ≤ v₁` and `u₂ ≤ v₂`,
then `u₁ * u₂ ≤ v₁ * v₂`. -/
theorem mul_le_mul_of_mem_positiveCone [NonUnitalNonAssocSemiring E] [PartialOrder E]
    [PosMulMono E] [MulPosMono E] {u₁ u₂ v₁ v₂ : E}
    (_hu₁ : u₁ ∈ positiveCone E) (hu₂ : u₂ ∈ positiveCone E)
    (hv₁ : v₁ ∈ positiveCone E) (_hv₂ : v₂ ∈ positiveCone E)
    (h₁ : u₁ ≤ v₁) (h₂ : u₂ ≤ v₂) :
    u₁ * u₂ ≤ v₁ * v₂ :=
  mul_le_mul h₁ h₂ hu₂ hv₁

/-- A preordered topological space `E` is *order regular* if every monotone (resp. antitone)
convergent sequence `x_n → x^*` satisfies `x_n ≤ x^*` (resp. `x^* ≤ x_n`) for all `n`. -/
@[expose] def IsOrderRegular (E : Type*) [TopologicalSpace E] [Preorder E] : Prop :=
  (∀ (x : ℕ → E) (xStar : E), Monotone x → Tendsto x atTop (nhds xStar) → ∀ n, x n ≤ xStar) ∧
  (∀ (x : ℕ → E) (xStar : E), Antitone x → Tendsto x atTop (nhds xStar) → ∀ n, xStar ≤ x n)

/-- Every space with `OrderClosedTopology` is order regular. -/
theorem OrderClosedTopology.isOrderRegular [TopologicalSpace E] [Preorder E]
    [OrderClosedTopology E] : IsOrderRegular E :=
  ⟨fun _ _ hmono hlim n ↦ hmono.ge_of_tendsto hlim n,
   fun _ _ hanti hlim n ↦ hanti.le_of_tendsto hlim n⟩

/-- Order-norm compatibility on a subset `S`: if a monotone or antitone sequence in `S` has a
convergent subsequence to `x^*`, then the entire sequence converges to `x^*`. -/
@[expose] def IsOrderNormCompatibleOn [TopologicalSpace E] [Preorder E] (S : Set E) : Prop :=
  ∀ (x : ℕ → E) (xStar : E), (∀ n, x n ∈ S) → (Monotone x ∨ Antitone x) →
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop (nhds xStar)) →
    Tendsto x atTop (nhds xStar)

/-- Global order-norm compatibility on `E`. -/
@[expose] def IsOrderNormCompatible (E : Type*) [TopologicalSpace E] [Preorder E] : Prop :=
  IsOrderNormCompatibleOn (univ : Set E)

/-- Restricting global order-norm compatibility to any subset `S`. -/
theorem IsOrderNormCompatible.on [TopologicalSpace E] [Preorder E]
    (h : IsOrderNormCompatible E) (S : Set E) : IsOrderNormCompatibleOn S :=
  fun x xStar _ hmon hsub ↦ h x xStar (fun _ ↦ mem_univ _) hmon hsub

end OrderAndCone

section SetNormAndKuratowski

variable {E : Type*} [SeminormedAddCommGroup E]

/-- The set norm `‖C‖ = sup {‖c‖ | c ∈ C}` of a subset `C ⊆ E` (equal to `0` when `C = ∅`). -/
@[expose] noncomputable def setNorm (C : Set E) : ℝ :=
  sSup (norm '' C)

/-- `setNorm` is nonnegative for all sets. -/
theorem setNorm_nonneg (C : Set E) : 0 ≤ setNorm C := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp [setNorm]
  · by_cases hbdd : BddAbove (norm '' C)
    · exact le_csSup_of_le hbdd ⟨x, hx, rfl⟩ (norm_nonneg x)
    · simp [setNorm, Real.sSup_of_not_bddAbove hbdd]

private lemma bddAbove_norm_of_isBounded {C : Set E} (hC : IsBounded C) :
    BddAbove (norm '' C) := by
  obtain ⟨M, hM⟩ := hC.subset_closedBall 0
  refine ⟨M, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have hdist : dist y 0 ≤ M := hM hy
  simpa only [dist_zero_right] using hdist

/-- For every `x ∈ C` in a bounded set `C`, `‖x‖ ≤ setNorm C`. -/
theorem norm_le_setNorm {C : Set E} (hC : IsBounded C) {x : E} (hx : x ∈ C) :
    ‖x‖ ≤ setNorm C :=
  le_csSup (bddAbove_norm_of_isBounded hC) ⟨x, hx, rfl⟩

/-- Upper bound criterion for `setNorm C` on nonempty sets. -/
theorem setNorm_le_of_forall {C : Set E} (hC : C.Nonempty) {M : ℝ}
    (hM : ∀ x ∈ C, ‖x‖ ≤ M) : setNorm C ≤ M :=
  csSup_le (hC.image norm) (by rintro _ ⟨x, hx, rfl⟩; exact hM x hx)

/-- Monotonicity of `setNorm` for bounded sets. -/
theorem setNorm_mono {C₁ C₂ : Set E} (h₁ : C₁.Nonempty) (h₂ : IsBounded C₂) (hsub : C₁ ⊆ C₂) :
    setNorm C₁ ≤ setNorm C₂ :=
  setNorm_le_of_forall h₁ fun _ hx ↦ norm_le_setNorm h₂ (hsub hx)

/-- If `C` is bounded and `x, y ∈ C`, then `‖x - y‖ ≤ 2 * setNorm C`. -/
theorem dist_le_two_mul_setNorm {C : Set E} (hC : IsBounded C) {x y : E}
    (hx : x ∈ C) (hy : y ∈ C) : ‖x - y‖ ≤ 2 * setNorm C := by
  calc
    ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
    _ ≤ setNorm C + setNorm C := add_le_add (norm_le_setNorm hC hx) (norm_le_setNorm hC hy)
    _ = 2 * setNorm C := (two_mul _).symm

/-- `setNorm` of a singleton `{x}` is `‖x‖`. -/
@[simp]
theorem setNorm_singleton (x : E) : setNorm ({x} : Set E) = ‖x‖ := by
  simp [setNorm]

/-- `setNorm` of `∅` is `0`. -/
@[simp]
theorem setNorm_empty : setNorm (∅ : Set E) = 0 := by
  simp [setNorm]

private lemma isBounded_mul_normedRing {R : Type*} [NormedRing R] {C₁ C₂ : Set R}
    (h₁ : IsBounded C₁) (h₂ : IsBounded C₂) : IsBounded (C₁ * C₂) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : R)]
  refine ⟨setNorm C₁ * setNorm C₂, ?_⟩
  rintro _ ⟨a, ha, b, hb, rfl⟩
  rw [mem_closedBall, dist_zero_right]
  calc
    ‖a * b‖ ≤ ‖a‖ * ‖b‖ := norm_mul_le a b
    _ ≤ setNorm C₁ * setNorm C₂ :=
      mul_le_mul (norm_le_setNorm h₁ ha) (norm_le_setNorm h₂ hb) (norm_nonneg b)
        (setNorm_nonneg C₁)

/-- Product bound for `setNorm` in a normed ring: `setNorm (C₁ * C₂) ≤ setNorm C₁ * setNorm C₂`. -/
theorem setNorm_mul_le {R : Type*} [NormedRing R] {C₁ C₂ : Set R}
    (h₁ : IsBounded C₁) (h₂ : IsBounded C₂) :
    setNorm (C₁ * C₂) ≤ setNorm C₁ * setNorm C₂ := by
  rcases C₁.eq_empty_or_nonempty with rfl | hne₁
  · simp
  · rcases C₂.eq_empty_or_nonempty with rfl | hne₂
    · simp
    · apply setNorm_le_of_forall (hne₁.mul hne₂)
      rintro _ ⟨a, ha, b, hb, rfl⟩
      calc
        ‖a * b‖ ≤ ‖a‖ * ‖b‖ := norm_mul_le a b
        _ ≤ setNorm C₁ * setNorm C₂ :=
          mul_le_mul (norm_le_setNorm h₁ ha) (norm_le_setNorm h₂ hb) (norm_nonneg b)
            (setNorm_nonneg C₁)

/-- Lemma 2.2 of `arXiv:2301.03336v1`: for any two bounded subsets (in particular
bounded chains) `C₁, C₂` of a normed ring `R`,
`α(C₁ * C₂) ≤ ‖C₂‖ * α(C₁) + ‖C₁‖ * α(C₂)`. -/
theorem kuratowskiMeasure_mul_le {R : Type*} [NormedRing R] {C₁ C₂ : Set R}
    (h₁ : IsBounded C₁) (h₂ : IsBounded C₂) :
    kuratowskiMeasure (C₁ * C₂) ≤
      setNorm C₂ * kuratowskiMeasure C₁ + setNorm C₁ * kuratowskiMeasure C₂ := by
  rcases C₁.eq_empty_or_nonempty with rfl | hne₁
  · simp [kuratowskiMeasure_empty]
  · rcases C₂.eq_empty_or_nonempty with rfl | hne₂
    · simp [kuratowskiMeasure_empty]
    · have hnonneg₁ : 0 ≤ kuratowskiMeasure C₁ := kuratowskiMeasure_nonneg h₁
      have hnonneg₂ : 0 ≤ kuratowskiMeasure C₂ := kuratowskiMeasure_nonneg h₂
      have hsn₁ : 0 ≤ setNorm C₁ := setNorm_nonneg C₁
      have hsn₂ : 0 ≤ setNorm C₂ := setNorm_nonneg C₂
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let M := setNorm C₁ + setNorm C₂ + 1
      have hM : 0 < M := by linarith
      let δ := ε / (2 * M)
      have hδ : 0 < δ := div_pos hε (by positivity)
      obtain ⟨r₁, hr₁_cov, hr₁_lt⟩ := exists_isFiniteDiamCover_lt h₁ hδ
      obtain ⟨r₂, hr₂_cov, hr₂_lt⟩ := exists_isFiniteDiamCover_lt h₂ hδ
      rcases hr₁_cov with ⟨hr₁0, t₁, ht₁_sub, ht₁_diam⟩
      rcases hr₂_cov with ⟨hr₂0, t₂, ht₂_sub, ht₂_diam⟩
      classical
      let tProd : Finset (Set R) :=
        (t₁ ×ˢ t₂).image fun p ↦ (p.1 ∩ C₁) * (p.2 ∩ C₂)
      have hcov : IsFiniteDiamCover (C₁ * C₂) (setNorm C₂ * r₁ + setNorm C₁ * r₂) := by
        refine ⟨by positivity, tProd, ?_, ?_⟩
        · rintro _ ⟨a, ha, b, hb, rfl⟩
          obtain ⟨u, hu, hau⟩ := mem_iUnion₂.1 (ht₁_sub ha)
          obtain ⟨v, hv, hbv⟩ := mem_iUnion₂.1 (ht₂_sub hb)
          refine mem_iUnion₂.2 ⟨(u ∩ C₁) * (v ∩ C₂), ?_, ?_⟩
          · exact Finset.mem_image.2 ⟨(u, v), Finset.mem_product.2 ⟨hu, hv⟩, rfl⟩
          · exact ⟨a, ⟨hau, ha⟩, b, ⟨hbv, hb⟩, rfl⟩
        · intro w hw
          obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.1 hw
          rcases Finset.mem_product.1 huv with ⟨hu, hv⟩
          have hu_bdd : IsBounded (u ∩ C₁) := (ht₁_diam u hu).1.subset inter_subset_left
          have hv_bdd : IsBounded (v ∩ C₂) := (ht₂_diam v hv).1.subset inter_subset_left
          refine ⟨isBounded_mul_normedRing hu_bdd hv_bdd, ?_⟩
          refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
          rintro _ ⟨a₁, ⟨ha₁u, ha₁C⟩, b₁, ⟨hb₁v, hb₁C⟩, rfl⟩
            _ ⟨a₂, ⟨ha₂u, ha₂C⟩, b₂, ⟨hb₂v, hb₂C⟩, rfl⟩
          rw [dist_eq_norm]
          have hsub_eq : a₁ * b₁ - a₂ * b₂ = a₁ * (b₁ - b₂) + (a₁ - a₂) * b₂ := by
            rw [mul_sub, sub_mul]; abel
          have hda : ‖a₁ - a₂‖ ≤ r₁ := by
            rw [← dist_eq_norm]
            exact (Metric.dist_le_diam_of_mem (ht₁_diam u hu).1 ha₁u ha₂u).trans
              (ht₁_diam u hu).2
          have hdb : ‖b₁ - b₂‖ ≤ r₂ := by
            rw [← dist_eq_norm]
            exact (Metric.dist_le_diam_of_mem (ht₂_diam v hv).1 hb₁v hb₂v).trans
              (ht₂_diam v hv).2
          calc
            ‖a₁ * b₁ - a₂ * b₂‖
                = ‖a₁ * (b₁ - b₂) + (a₁ - a₂) * b₂‖ := by rw [hsub_eq]
            _ ≤ ‖a₁ * (b₁ - b₂)‖ + ‖(a₁ - a₂) * b₂‖ := norm_add_le _ _
            _ ≤ ‖a₁‖ * ‖b₁ - b₂‖ + ‖a₁ - a₂‖ * ‖b₂‖ :=
              add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
            _ ≤ setNorm C₁ * r₂ + r₁ * setNorm C₂ :=
              add_le_add
                (mul_le_mul (norm_le_setNorm h₁ ha₁C) hdb (norm_nonneg _) hsn₁)
                (mul_le_mul hda (norm_le_setNorm h₂ hb₂C) (norm_nonneg _) hr₁0)
            _ = setNorm C₂ * r₁ + setNorm C₁ * r₂ := by ring
      calc
        kuratowskiMeasure (C₁ * C₂) ≤ setNorm C₂ * r₁ + setNorm C₁ * r₂ :=
          kuratowskiMeasure_le_of_isFiniteDiamCover hcov
        _ ≤ setNorm C₂ * (kuratowskiMeasure C₁ + δ) + setNorm C₁ * (kuratowskiMeasure C₂ + δ) :=
          add_le_add (mul_le_mul_of_nonneg_left hr₁_lt.le hsn₂)
            (mul_le_mul_of_nonneg_left hr₂_lt.le hsn₁)
        _ = setNorm C₂ * kuratowskiMeasure C₁ + setNorm C₁ * kuratowskiMeasure C₂ +
              (setNorm C₁ + setNorm C₂) * δ := by ring
        _ ≤ setNorm C₂ * kuratowskiMeasure C₁ + setNorm C₁ * kuratowskiMeasure C₂ + M * δ := by
          gcongr; linarith
        _ ≤ setNorm C₂ * kuratowskiMeasure C₁ + setNorm C₁ * kuratowskiMeasure C₂ + ε := by
          have hMδ : M * δ ≤ ε := by
            dsimp [δ]
            rw [mul_div_assoc', div_le_iff₀ (by positivity)]
            nlinarith
          linarith

/-- Kuratowski's intersection theorem (Condition 4 of Definition 2.1 in `arXiv:2301.03336v1`):
if `{C_n}` is a decreasing sequence (`C_{n+1} ⊆ C_n`) of nonempty closed bounded subsets of a
complete metric space with `lim_{n→∞} α(C_n) = 0`, then `⋂ n, C_n` is nonempty and compact with
`α(⋂ n, C_n) = 0`. -/
theorem kuratowskiMeasure_iInter_eq_zero {X : Type*} [MetricSpace X] [CompleteSpace X]
    {C : ℕ → Set X} (hanti : Antitone C) (hclosed : ∀ n, IsClosed (C n))
    (hbdd : ∀ n, IsBounded (C n)) (hne : ∀ n, (C n).Nonempty)
    (hlim : Tendsto (fun n ↦ kuratowskiMeasure (C n)) atTop (nhds 0)) :
    (⋂ n, C n).Nonempty ∧ IsCompact (⋂ n, C n) ∧ kuratowskiMeasure (⋂ n, C n) = 0 := by
  classical
  choose x hx using hne
  let S : Set X := range x
  have hS_bdd : IsBounded S :=
    (hbdd 0).subset (range_subset_iff.2 fun k ↦ hanti (Nat.zero_le k) (hx k))
  have hS_sub : ∀ n, S ⊆ ((Finset.range n).image x : Set X) ∪ C n := by
    intro n y hy
    rcases hy with ⟨k, rfl⟩
    by_cases hk : k < n
    · exact Or.inl (Finset.mem_coe.2 (Finset.mem_image.2 ⟨k, Finset.mem_range.2 hk, rfl⟩))
    · exact Or.inr (hanti (Nat.not_lt.1 hk) (hx k))
  have hS_alpha : kuratowskiMeasure S = 0 := by
    refine le_antisymm ?_ (kuratowskiMeasure_nonneg hS_bdd)
    refine ge_of_tendsto' hlim fun n ↦ ?_
    have hfin_bdd : IsBounded ((Finset.range n).image x : Set X) :=
      (Finset.finite_toSet _).isBounded
    have hunion_bdd : IsBounded (((Finset.range n).image x : Set X) ∪ C n) :=
      hfin_bdd.union (hbdd n)
    calc
      kuratowskiMeasure S ≤ kuratowskiMeasure (((Finset.range n).image x : Set X) ∪ C n) :=
        kuratowskiMeasure_mono (hS_sub n) hunion_bdd
      _ = max (kuratowskiMeasure ((Finset.range n).image x : Set X)) (kuratowskiMeasure (C n)) :=
        kuratowskiMeasure_union hfin_bdd (hbdd n)
      _ = kuratowskiMeasure (C n) := by
        rw [kuratowskiMeasure_eq_zero_of_finite (Finset.finite_toSet _),
          max_eq_right (kuratowskiMeasure_nonneg (hbdd n))]
  have hcomp_S : IsCompact (closure S) :=
    (kuratowskiMeasure_eq_zero_iff_isCompact_closure hS_bdd).1 hS_alpha
  obtain ⟨xStar, _, φ, hφ_mono, hφ_lim⟩ :=
    hcomp_S.tendsto_subseq fun n ↦ subset_closure ⟨n, rfl⟩
  have hxStar_mem : xStar ∈ ⋂ n, C n := by
    refine mem_iInter.2 fun n ↦ (hclosed n).mem_of_tendsto hφ_lim ?_
    filter_upwards [eventually_ge_atTop n] with k hk
    exact hanti (hk.trans (hφ_mono.id_le k)) (hx (φ k))
  have hinter_bdd : IsBounded (⋂ n, C n) := (hbdd 0).subset (iInter_subset C 0)
  have hinter_alpha : kuratowskiMeasure (⋂ n, C n) = 0 := by
    refine le_antisymm ?_ (kuratowskiMeasure_nonneg hinter_bdd)
    refine ge_of_tendsto' hlim fun n ↦ kuratowskiMeasure_mono (iInter_subset C n) (hbdd n)
  have hcomp_inter : IsCompact (⋂ n, C n) := by
    rw [← (isClosed_iInter hclosed).closure_eq]
    exact (kuratowskiMeasure_eq_zero_iff_isCompact_closure hinter_bdd).1 hinter_alpha
  exact ⟨⟨xStar, hxStar_mem⟩, hcomp_inter, hinter_alpha⟩

end SetNormAndKuratowski

section DFunctions

/-- Definition 2.3 of `arXiv:2301.03336v1`: a function `ψ : ℝ → ℝ` is a *dominating function*
($\mathcal{D}$-function) if it maps `[0, ∞)` into `[0, ∞)`, is monotone nondecreasing on `[0, ∞)`,
is upper semicontinuous on `[0, ∞)`, and satisfies `ψ 0 = 0`. -/
@[expose] def IsDFunction (ψ : ℝ → ℝ) : Prop :=
  MapsTo ψ (Ici 0) (Ici 0) ∧ MonotoneOn ψ (Ici 0) ∧ UpperSemicontinuousOn ψ (Ici 0) ∧ ψ 0 = 0

/-- Definitional equality for `IsDFunction`. -/
theorem isDFunction_def (ψ : ℝ → ℝ) :
    IsDFunction ψ =
      (MapsTo ψ (Ici 0) (Ici 0) ∧ MonotoneOn ψ (Ici 0) ∧
        UpperSemicontinuousOn ψ (Ici 0) ∧ ψ 0 = 0) := rfl

/-- Characterization of `IsDFunction`. -/
@[grind =]
theorem isDFunction_iff {ψ : ℝ → ℝ} :
    IsDFunction ψ ↔
      MapsTo ψ (Ici 0) (Ici 0) ∧ MonotoneOn ψ (Ici 0) ∧
        UpperSemicontinuousOn ψ (Ici 0) ∧ ψ 0 = 0 := Iff.rfl

namespace IsDFunction

variable {ψ ψ₁ ψ₂ : ℝ → ℝ}

/-- A $\mathcal{D}$-function maps `[0, ∞)` to `[0, ∞)`. -/
theorem mapsTo (h : IsDFunction ψ) : MapsTo ψ (Ici 0) (Ici 0) := h.1

/-- A $\mathcal{D}$-function is nondecreasing on `[0, ∞)`. -/
theorem monotoneOn (h : IsDFunction ψ) : MonotoneOn ψ (Ici 0) := h.2.1

/-- A $\mathcal{D}$-function is upper semicontinuous on `[0, ∞)`. -/
theorem upperSemicontinuousOn (h : IsDFunction ψ) : UpperSemicontinuousOn ψ (Ici 0) := h.2.2.1

/-- A $\mathcal{D}$-function vanishes at `0`. -/
theorem map_zero (h : IsDFunction ψ) : ψ 0 = 0 := h.2.2.2

/-- Nonnegativity of `ψ r` for `0 ≤ r`. -/
theorem nonneg (h : IsDFunction ψ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ ψ r := h.mapsTo hr

/-- Every $\mathcal{D}$-function is continuous from the right on `[0, ∞)`. -/
theorem tendsto_nhdsWithin_Ici (h : IsDFunction ψ) {r : ℝ} (hr : 0 ≤ r) :
    Tendsto ψ (nhdsWithin r (Ici r)) (nhds (ψ r)) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact ha.trans_le (h.monotoneOn hr (hr.trans ht) ht)
  · intro b hb
    have hsub : nhdsWithin r (Ici r) ≤ nhdsWithin r (Ici 0) :=
      nhdsWithin_mono r (Ici_subset_Ici.2 hr)
    exact hsub (h.upperSemicontinuousOn r hr b hb)

/-- Every $\mathcal{D}$-function satisfying `ψ r < r` for all `r > 0` is a Matkowski–Rus
comparison function (`IsComparisonFunction`). -/
theorem isComparisonFunction_of_lt (h : IsDFunction ψ) (hlt : ∀ r > 0, ψ r < r) :
    IsComparisonFunction ψ := by
  refine ⟨h.mapsTo, h.monotoneOn, fun t ht ↦ ?_⟩
  have hmaps_iter : ∀ n, 0 ≤ (ψ^[n]) t := by
    intro n
    induction n with
    | zero => exact ht.le
    | succ n ih => rw [Function.iterate_succ_apply']; exact h.nonneg ih
  have hanti : Antitone (fun n ↦ (ψ^[n]) t) := by
    refine antitone_nat_of_succ_le fun n ↦ ?_
    rw [Function.iterate_succ_apply']
    rcases (hmaps_iter n).eq_or_lt with h0 | hpos
    · rw [← h0, h.map_zero]
    · exact (hlt _ hpos).le
  let L := ⨅ n, (ψ^[n]) t
  have hL : Tendsto (fun n ↦ (ψ^[n]) t) atTop (nhds L) :=
    tendsto_atTop_ciInf hanti ⟨0, by rintro _ ⟨n, rfl⟩; exact hmaps_iter n⟩
  have hL_nonneg : 0 ≤ L := ge_of_tendsto' hL hmaps_iter
  rcases hL_nonneg.eq_or_lt with h0 | hL_pos
  · rwa [h0]
  · exfalso
    have hge_L : ∀ n, L ≤ (ψ^[n]) t := fun n ↦ hanti.le_of_tendsto hL n
    have hlim_within : Tendsto (fun n ↦ (ψ^[n]) t) atTop (nhdsWithin L (Ici L)) :=
      tendsto_nhdsWithin_iff.2 ⟨hL, Eventually.of_forall hge_L⟩
    have hψL : Tendsto (fun n ↦ ψ ((ψ^[n]) t)) atTop (nhds (ψ L)) :=
      (h.tendsto_nhdsWithin_Ici hL_pos.le).comp hlim_within
    have hψL' : Tendsto (fun n ↦ ψ ((ψ^[n]) t)) atTop (nhds L) := by
      simpa only [Function.comp_def, ← Function.iterate_succ_apply'] using
        hL.comp (tendsto_add_atTop_nat 1)
    have heq : ψ L = L := tendsto_nhds_unique hψL hψL'
    linarith [hlt L hL_pos]

/-- Iterates of a $\mathcal{D}$-function with `ψ r < r` (`r > 0`) converge to `0` for `t ≥ 0`. -/
theorem tendsto_iterate_zero (h : IsDFunction ψ) (hlt : ∀ r > 0, ψ r < r) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n ↦ (ψ^[n]) t) atTop (nhds 0) := by
  rcases ht.eq_or_lt with rfl | hpos
  · have hzero : ∀ n, (ψ^[n]) 0 = 0 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', ih, h.map_zero]
    simp [hzero]
  · exact (h.isComparisonFunction_of_lt hlt).tendsto_iterate_of_pos hpos

/-- Nonnegative scalar multiple of a $\mathcal{D}$-function is a $\mathcal{D}$-function. -/
theorem const_mul (h : IsDFunction ψ) {c : ℝ} (hc : 0 ≤ c) :
    IsDFunction (fun r ↦ c * ψ r) := by
  refine ⟨fun r hr ↦ mul_nonneg hc (h.nonneg hr),
    fun a ha b hb hab ↦ mul_le_mul_of_nonneg_left (h.monotoneOn ha hb hab) hc, ?_, ?_⟩
  · intro r hr y hy
    rcases hc.eq_or_lt with rfl | hc_pos
    · have hy' : 0 < y := by simpa only [zero_mul] using hy
      exact Eventually.of_forall fun t ↦ by simpa only [zero_mul] using hy'
    · have hy' : ψ r < y / c := (lt_div_iff₀' hc_pos).2 hy
      filter_upwards [h.upperSemicontinuousOn r hr (y / c) hy'] with t ht
      exact (lt_div_iff₀' hc_pos).1 ht
  · simp [h.map_zero]

/-- Sum of two $\mathcal{D}$-functions is a $\mathcal{D}$-function. -/
theorem add (h₁ : IsDFunction ψ₁) (h₂ : IsDFunction ψ₂) :
    IsDFunction (fun r ↦ ψ₁ r + ψ₂ r) := by
  refine ⟨fun r hr ↦ add_nonneg (h₁.nonneg hr) (h₂.nonneg hr),
    fun a ha b hb hab ↦ add_le_add (h₁.monotoneOn ha hb hab) (h₂.monotoneOn ha hb hab),
    h₁.upperSemicontinuousOn.add h₂.upperSemicontinuousOn, ?_⟩
  simp [h₁.map_zero, h₂.map_zero]

/-- Composition of two $\mathcal{D}$-functions is a $\mathcal{D}$-function. -/
theorem comp (h₁ : IsDFunction ψ₁) (h₂ : IsDFunction ψ₂) :
    IsDFunction (ψ₁ ∘ ψ₂) := by
  refine ⟨fun r hr ↦ h₁.nonneg (h₂.nonneg hr),
    fun a ha b hb hab ↦ h₁.monotoneOn (h₂.nonneg ha) (h₂.nonneg hb) (h₂.monotoneOn ha hb hab),
    ?_, ?_⟩
  · intro r hr y hy
    have hev₁ : ∀ᶠ s in nhdsWithin (ψ₂ r) (Ici 0), ψ₁ s < y :=
      h₁.upperSemicontinuousOn (ψ₂ r) (h₂.nonneg hr) y hy
    rw [eventually_nhdsWithin_iff] at hev₁
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev₁
    have hlt_eps : ψ₂ r < ψ₂ r + ε := by linarith
    filter_upwards [h₂.upperSemicontinuousOn r hr (ψ₂ r + ε) hlt_eps, self_mem_nhdsWithin] with
      t ht htr
    have ht0 : 0 ≤ ψ₂ t := h₂.nonneg htr
    have hr0 : 0 ≤ ψ₂ r := h₂.nonneg hr
    rcases le_or_gt (ψ₂ t) (ψ₂ r) with hle | hgt
    · exact (h₁.monotoneOn ht0 hr0 hle).trans_lt hy
    · have hdist : dist (ψ₂ t) (ψ₂ r) < ε := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.2 hgt)]
        linarith
      exact hball hdist ht0
  · simp [h₁.map_zero, h₂.map_zero]

/-- On any compact interval `[ε, R]` with `0 < ε ≤ R`, if `ψ` is a $\mathcal{D}$-function with
`ψ r < r` for `r > 0`, then `r - ψ r` attains a strictly positive uniform lower bound `δ > 0`. -/
theorem exists_pos_le_sub_of_lt (h : IsDFunction ψ) (hlt : ∀ r > 0, ψ r < r)
    {ε R : ℝ} (hε : 0 < ε) (hεR : ε ≤ R) :
    ∃ δ > 0, ∀ r ∈ Icc ε R, δ ≤ r - ψ r := by
  have hlsc : LowerSemicontinuousOn (fun r ↦ r - ψ r) (Icc ε R) := by
    have hsub : LowerSemicontinuousOn (fun r ↦ r + (-ψ r)) (Icc ε R) :=
      continuousOn_id.lowerSemicontinuousOn.add
        (h.upperSemicontinuousOn.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.2 hε.le))).neg
    simpa [sub_eq_add_neg] using hsub
  obtain ⟨r₀, hr₀_mem, hr₀_min⟩ :=
    hlsc.exists_isMinOn ⟨ε, left_mem_Icc.2 hεR⟩ isCompact_Icc
  have hr₀_pos : 0 < r₀ := hε.trans_le hr₀_mem.1
  refine ⟨r₀ - ψ r₀, sub_pos.2 (hlt r₀ hr₀_pos), fun r hr ↦ hr₀_min hr⟩

end IsDFunction

/-- Linear function `r ↦ k * r` (`k ≥ 0`) is a $\mathcal{D}$-function. -/
theorem isDFunction_const_mul_id {k : ℝ} (hk : 0 ≤ k) : IsDFunction (fun r ↦ k * r) := by
  refine ⟨fun r hr ↦ mul_nonneg hk hr,
    fun _ _ _ _ hab ↦ mul_le_mul_of_nonneg_left hab hk,
    (continuous_const.mul continuous_id).continuousOn.upperSemicontinuousOn,
    mul_zero k⟩

/-- Rational dominating function `r ↦ L * r / (K + r)` (`L ≥ 0, K > 0`) is a $\mathcal{D}$-function.
-/
theorem isDFunction_rat {L K : ℝ} (hL : 0 ≤ L) (hK : 0 < K) :
    IsDFunction (fun r ↦ L * r / (K + r)) := by
  refine ⟨fun r hr ↦ div_nonneg (mul_nonneg hL hr) (by have hr0 : 0 ≤ r := hr; linarith),
    ?_, ?_, by simp⟩
  · intro a ha b hb hab
    have ha0 : 0 ≤ a := ha
    have hb0 : 0 ≤ b := hb
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have hLK : 0 ≤ L * K := mul_nonneg hL hK.le
    have hmul : L * K * a ≤ L * K * b := mul_le_mul_of_nonneg_left hab hLK
    linarith [show L * a * (K + b) = L * K * a + L * a * b by ring,
      show L * b * (K + a) = L * K * b + L * a * b by ring]
  · refine ContinuousOn.upperSemicontinuousOn ?_
    refine (continuous_const.mul continuous_id).continuousOn.div
      (continuous_const.add continuous_id).continuousOn fun r hr ↦ ?_
    have hr0 : 0 ≤ r := hr
    linarith

end DFunctions

section OperatorDefinitions

variable {E : Type*} [SeminormedAddCommGroup E] [PartialOrder E]

/-- Definition 2.2 (positive operator on `S`): `T` maps `S` into `positiveCone E`. -/
@[expose] def IsPositiveOperatorOn (T : E → E) (S : Set E) : Prop :=
  MapsTo T S (positiveCone E)

/-- Definition 2.4 of `arXiv:2301.03336v1`: `T` is *partially nonlinear
$\mathcal{D}$-Lipschitzian* on `S` with $\mathcal{D}$-function `ψ` if `‖T x - T y‖ ≤ ψ ‖x - y‖`
for all comparable `x, y ∈ S`. -/
@[expose] def IsPartiallyDLipschitzOn (ψ : ℝ → ℝ) (T : E → E) (S : Set E) : Prop :=
  IsDFunction ψ ∧ ∀ x ∈ S, ∀ y ∈ S, AreComparable x y → ‖T x - T y‖ ≤ ψ ‖x - y‖

/-- `T` is *partially Lipschitzian* on `S` with constant `k > 0`. -/
@[expose] def IsPartiallyLipschitzOn (k : ℝ) (T : E → E) (S : Set E) : Prop :=
  0 < k ∧ IsPartiallyDLipschitzOn (fun r ↦ k * r) T S

/-- `T` is a *partially contraction* on `S` with constant `k ∈ [0, 1)`. -/
@[expose] def IsPartiallyContractionOn (k : ℝ) (T : E → E) (S : Set E) : Prop :=
  0 ≤ k ∧ k < 1 ∧ IsPartiallyDLipschitzOn (fun r ↦ k * r) T S

/-- Definition 2.4: `T` is a *partially nonlinear $\mathcal{D}$-contraction* on `S` with
$\mathcal{D}$-function `ψ` if it is partially $\mathcal{D}$-Lipschitzian and `ψ r < r` for `r > 0`.
-/
@[expose] def IsPartiallyDContractionOn (ψ : ℝ → ℝ) (T : E → E) (S : Set E) : Prop :=
  IsPartiallyDLipschitzOn ψ T S ∧ ∀ r > 0, ψ r < r

/-- Definition 2.5 of `arXiv:2301.03336v1`: `T` is *partially nonlinear
$\mathcal{D}$-set-Lipschitzian* on `S` with $\mathcal{D}$-function `ψ` if `T` is nondecreasing
on `S`, maps every bounded chain `C ⊆ S` to a bounded set, and `α(T '' C) ≤ ψ (α(C))` for
every bounded chain `C ⊆ S`. -/
@[expose] def IsPartiallyDSetLipschitzOn (ψ : ℝ → ℝ) (T : E → E) (S : Set E) : Prop :=
  IsDFunction ψ ∧ MonotoneOn T S ∧
    ∀ C ⊆ S, IsChain (· ≤ ·) C → IsBounded C →
      IsBounded (T '' C) ∧ kuratowskiMeasure (T '' C) ≤ ψ (kuratowskiMeasure C)

/-- Definition 2.5: `T` is a *partially nonlinear $\mathcal{D}$-set-contraction* on `S`. -/
@[expose] def IsPartiallyDSetContractionOn (ψ : ℝ → ℝ) (T : E → E) (S : Set E) : Prop :=
  IsPartiallyDSetLipschitzOn ψ T S ∧ ∀ r > 0, ψ r < r

/-- Definition 2.6 of `arXiv:2301.03336v1`: `T` is *partially continuous* on `S` if for every
`a ∈ S` and `ε > 0` there exists `δ > 0` such that `‖T x - T a‖ < ε` whenever `x ∈ S` is
comparable to `a` and `‖x - a‖ < δ`. -/
@[expose] def IsPartiallyContinuousOn (T : E → E) (S : Set E) : Prop :=
  ∀ a ∈ S, ∀ ε > 0, ∃ δ > 0, ∀ x ∈ S, AreComparable x a → ‖x - a‖ < δ → ‖T x - T a‖ < ε

/-- A partially continuous operator is continuous on every chain `C ⊆ S`. -/
theorem IsPartiallyContinuousOn.continuousOn_of_isChain {T : E → E} {S : Set E}
    (hT : IsPartiallyContinuousOn T S) {C : Set E} (hCS : C ⊆ S) (hC : IsChain (· ≤ ·) C) :
    ContinuousOn T C := by
  intro a ha
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := hT a (hCS ha) ε hε
  refine ⟨δ, hδ, fun x hx hxa ↦ ?_⟩
  rw [dist_eq_norm] at hxa ⊢
  exact hball x (hCS hx) (isChain_areComparable hC hx ha) hxa

/-- Definition 2.7 of `arXiv:2301.03336v1`: `T` is *partially bounded* on `S` if `T '' C` is
bounded for every chain `C ⊆ S`. -/
@[expose] def IsPartiallyBoundedOn (T : E → E) (S : Set E) : Prop :=
  ∀ C ⊆ S, IsChain (· ≤ ·) C → IsBounded (T '' C)

/-- A subset `S` is *partially bounded* if every chain `C ⊆ S` is bounded. -/
@[expose] def IsPartiallyBoundedSet (S : Set E) : Prop :=
  ∀ C ⊆ S, IsChain (· ≤ ·) C → IsBounded C

/-- Definition 2.8 of `arXiv:2301.03336v1`: `T` is *partially compact* on `S` if `closure (T '' C)`
is compact for every chain `C ⊆ S`. -/
@[expose] def IsPartiallyCompactOn (T : E → E) (S : Set E) : Prop :=
  ∀ C ⊆ S, IsChain (· ≤ ·) C → IsCompact (closure (T '' C))

/-- Definition 2.8: `T` is *partially totally bounded* on `S` if `closure (T '' C)` is compact for
every bounded chain `C ⊆ S`. -/
@[expose] def IsPartiallyTotallyBoundedOn (T : E → E) (S : Set E) : Prop :=
  ∀ C ⊆ S, IsChain (· ≤ ·) C → IsBounded C → IsCompact (closure (T '' C))

/-- Definition 2.8: `T` is *partially completely continuous* on `S` if it is partially continuous
and partially totally bounded on `S`. -/
@[expose] def IsPartiallyCompletelyContinuousOn (T : E → E) (S : Set E) : Prop :=
  IsPartiallyContinuousOn T S ∧ IsPartiallyTotallyBoundedOn T S

/-- Every compact map on `S` (mapping bounded subsets of `S` into relatively compact sets) is
partially totally bounded on `S`. -/
theorem isPartiallyTotallyBoundedOn_of_compact {T : E → E} {S : Set E}
    (hT : ∀ B ⊆ S, IsBounded B → IsCompact (closure (T '' B))) :
    IsPartiallyTotallyBoundedOn T S :=
  fun C hCS _ hCbdd ↦ hT C hCS hCbdd

/-- Every partially compact map on `S` is partially totally bounded on `S`. -/
theorem IsPartiallyCompactOn.isPartiallyTotallyBoundedOn {T : E → E} {S : Set E}
    (hT : IsPartiallyCompactOn T S) : IsPartiallyTotallyBoundedOn T S :=
  fun C hCS hC _ ↦ hT C hCS hC

/-- Every continuous map on `S` is partially continuous on `S`. -/
theorem isPartiallyContinuousOn_of_continuousOn {T : E → E} {S : Set E}
    (hT : ContinuousOn T S) : IsPartiallyContinuousOn T S := by
  intro a ha ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.1 (hT a ha) ε hε
  simp_rw [dist_eq_norm] at hball
  refine ⟨δ, hδ, fun x hx _ hxa ↦ hball hx hxa⟩

/-- Definition 2.10 of `arXiv:2301.03336v1`: `T` is *`T`-orbitally continuous* on `S` if for
every `x₀ ∈ S`, any convergent sequence `x_n → x^*` lying in the orbit `{T^[k] x₀ | k ∈ ℕ}`
satisfies `T (x_n) → T x^*`. -/
@[expose] def IsOrbitallyContinuousOn (T : E → E) (S : Set E) : Prop :=
  ∀ x₀ ∈ S, ∀ (u : ℕ → E) (xStar : E),
    (∀ n, u n ∈ range fun k ↦ (T^[k]) x₀) → Tendsto u atTop (nhds xStar) →
      Tendsto (T ∘ u) atTop (nhds (T xStar))

/-- Definition 2.10: `S` is *`T`-orbitally complete* if for every `x₀ ∈ S`, every Cauchy sequence
lying in the orbit `{T^[k] x₀ | k ∈ ℕ}` converges to a point of `S`. -/
@[expose] def IsOrbitallyCompleteOn (T : E → E) (S : Set E) : Prop :=
  ∀ x₀ ∈ S, ∀ u : ℕ → E,
    (∀ n, u n ∈ range fun k ↦ (T^[k]) x₀) → CauchySeq u → ∃ xStar ∈ S, Tendsto u atTop (nhds xStar)

end OperatorDefinitions

end Papers.arxiv_2301_03336
