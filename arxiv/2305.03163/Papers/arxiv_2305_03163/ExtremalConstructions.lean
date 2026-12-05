module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Bargetz, Adam Bartoš, Wiesław
   Kubiś, Franz Luggin, "Homogeneous isosceles-free spaces", arXiv:2305.03163,
   https://arxiv.org/abs/2305.03163, DOI: https://doi.org/10.1007/s13398-024-01587-y. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Metric.GCBAStrainer
public import Papers.arxiv_2305_03163.DistanceBounds
public import Papers.arxiv_2305_03163.RainbowExamples

import Mathlib.Tactic.FinCases

/-!
# Extremal Homogeneous Metric Constructions ($B_{m,k}$, $D_n$, and $E_{m,k}$)

Formalizes the extremal distance constructions and lower-bound comparisons from Section 6 of
Christian Bargetz, Adam Bartoš, Wiesław Kubiś, and Franz Luggin, *Homogeneous isosceles-free spaces*
(`arXiv:2305.03163`, `main.tex`, lines 1615–1713) under standard
Lean axioms.

## Main declarations

- `rescaledMetric_distSet_eq`, `rescaledMetric_distCard_eq`, `rescaledMetricAutMulEquiv`,
  `rescaledMetric_isHomogeneousOfDegree_iff`, `rescaledMetric_isUltrahomogeneous_iff`: positive
  rescaling of metric spaces via `Metric.RescaledMetric`.
- `SpaceB`, `SpaceB.card`, `SpaceB.distCard_eq`, `SpaceB.isUltrahomogeneous`, `spaceB_example`,
  `betaBound_le_deltaUltra`, `deltaUltra_eq_betaBound`, `deltaHom_two_eq_betaBound`,
  `deltaHom_one_eq_betaBound_of_odd`: the extremal $2$-homogeneous / ultrahomogeneous spaces
  $B_{m,k}$ (`WithLp 1 (Metric.RescaledMetric ... × BinExpFinite m)`) and identities
  $\Delta_\omega(n) = \Delta_2(n) = \beta_n$.
- `DihedralDoubleSpace.distSet_eq`, `DihedralDoubleSpace.disjoint_distSet_range`,
  `DihedralDoubleSpace.distCard_eq`, `DihedralDoubleSpace.betaBound_lt_distCard`,
  `deltaHom_two_lt_deltaHom_one_lt_self`: strict separation $\Delta_2(n) < \Delta_1(n) < n$ for
  even non-powers of two via $D_n$.
- `SpaceE`, `spaceB_H`, `spaceB_H_comm`, `spaceB_H_unique`, `spaceB_g`, `spaceB_g_mul_self`,
  `spaceB_g_conj`, `spaceB_autMulEquiv`, `alphaBound`, `alphaBound_odd`, `alphaBound_two_mul`,
  `alphaBound_two_pow`, `betaBound_le_alphaBound`, `exists_spaceE_metric`,
  `alphaBound_le_deltaHom_one`, `dihedralDouble_distCard_le_alphaBound`,
  `dihedralDouble_distCard_lt_alphaBound`: rainbow duplicates $E_{m,k} = B_{m,k} \times_r 2$ and
  the lower bound $\alpha_n \le \Delta_1(n)$.

## Source correspondence

- `\label{bound_attained}` and following corollary (`main.tex` lines 1617–1628):
  `rescaledMetricAutMulEquiv`, `SpaceB`, `spaceB_example`, `deltaUltra_eq_betaBound`,
  `deltaHom_two_eq_betaBound`.
- Odd-cardinality $1$-homogeneous corollary (`main.tex` lines 1632–1636):
  `deltaHom_one_eq_betaBound_of_odd`.
- `\label{ex:circle-rainbow}` and corollary (`main.tex` lines 1645–1678):
  `DihedralDoubleSpace.distSet_eq`, `DihedralDoubleSpace.distCard_eq`,
  `DihedralDoubleSpace.betaBound_lt_distCard`, `deltaHom_two_lt_deltaHom_one_lt_self`.
- `\label{ex:rainbow-on-2-homogeneous-space}` (`main.tex` lines 1682–1713): `SpaceE`, `spaceB_H`,
  `spaceB_g`, `alphaBound`, `exists_spaceE_metric`, `alphaBound_le_deltaHom_one`,
  `dihedralDouble_distCard_le_alphaBound`, `dihedralDouble_distCard_lt_alphaBound`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_03163

/-! ### Rescaled metric spaces -/

section RescaledMetricSection

/-- The distance set of `Metric.RescaledMetric c hc X` is `c * Dist(X)`. -/
theorem rescaledMetric_distSet_eq {X : Type*} [MetricSpace X] (c : ℝ) (hc : 0 < c) :
    distSet (Metric.RescaledMetric c hc X) = (fun r : ℝ ↦ c * r) '' distSet X := by
  ext r
  simp only [mem_distSet, Set.mem_image, Metric.RescaledMetric.dist_eq]
  constructor
  · rintro ⟨x, y, rfl⟩
    exact ⟨dist x.val y.val, ⟨x.val, y.val, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, y, rfl⟩, rfl⟩
    exact ⟨⟨x⟩, ⟨y⟩, rfl⟩

/-- `distCard` is invariant under positive rescaling. -/
theorem rescaledMetric_distCard_eq {X : Type*} [MetricSpace X] (c : ℝ) (hc : 0 < c) :
    distCard (Metric.RescaledMetric c hc X) = distCard X := by
  rw [distCard_def, rescaledMetric_distSet_eq c hc,
    Set.ncard_image_of_injective _ (mul_right_injective₀ hc.ne'), ← distCard_def]

/-- Canonical group isomorphism `Aut(X) ≃* Aut(Metric.RescaledMetric c hc X)`. -/
noncomputable def rescaledMetricAutMulEquiv {X : Type*} [MetricSpace X] (c : ℝ) (hc : 0 < c) :
    (X ≃ᵢ X) ≃* (Metric.RescaledMetric c hc X ≃ᵢ Metric.RescaledMetric c hc X) where
  toFun f :=
    { toFun := fun x ↦ ⟨f x.val⟩
      invFun := fun x ↦ ⟨f.symm x.val⟩
      left_inv := fun x ↦ Metric.RescaledMetric.ext (f.symm_apply_apply x.val)
      right_inv := fun x ↦ Metric.RescaledMetric.ext (f.apply_symm_apply x.val)
      isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
        rw [Metric.RescaledMetric.dist_eq, Metric.RescaledMetric.dist_eq, f.dist_eq] }
  invFun F :=
    { toFun := fun x ↦ (F ⟨x⟩).val
      invFun := fun x ↦ (F.symm ⟨x⟩).val
      left_inv := fun x ↦ congrArg Metric.RescaledMetric.val (F.symm_apply_apply ⟨x⟩)
      right_inv := fun x ↦ congrArg Metric.RescaledMetric.val (F.apply_symm_apply ⟨x⟩)
      isometry_toFun := Isometry.of_dist_eq fun x y ↦
        mul_left_cancel₀ hc.ne' (F.dist_eq ⟨x⟩ ⟨y⟩) }
  left_inv _ := IsometryEquiv.ext fun _ ↦ rfl
  right_inv _ := IsometryEquiv.ext fun _ ↦ Metric.RescaledMetric.ext rfl
  map_mul' _ _ := IsometryEquiv.ext fun _ ↦ rfl

/-- Evaluation formula for `rescaledMetricAutMulEquiv`. -/
@[simp, grind =]
theorem rescaledMetricAutMulEquiv_apply {X : Type*} [MetricSpace X] (c : ℝ) (hc : 0 < c)
    (f : X ≃ᵢ X) (x : Metric.RescaledMetric c hc X) :
    rescaledMetricAutMulEquiv c hc f x = ⟨f x.val⟩ := rfl

/-- Inverse evaluation formula for `rescaledMetricAutMulEquiv`. -/
@[simp, grind =]
theorem rescaledMetricAutMulEquiv_symm_apply {X : Type*} [MetricSpace X] (c : ℝ) (hc : 0 < c)
    (F : Metric.RescaledMetric c hc X ≃ᵢ Metric.RescaledMetric c hc X) (x : X) :
    (rescaledMetricAutMulEquiv c hc).symm F x = (F ⟨x⟩).val := rfl

/-- Positive rescaling preserves $n$-homogeneity. -/
theorem rescaledMetric_isHomogeneousOfDegree_iff {X : Type*} [MetricSpace X] (c : ℝ) (hc : 0 < c)
    (n : ℕ) :
    IsHomogeneousOfDegree (Metric.RescaledMetric c hc X) n ↔ IsHomogeneousOfDegree X n := by
  constructor
  · intro hS A B f hfin hcard
    let A' : Set (Metric.RescaledMetric c hc X) := Metric.RescaledMetric.mk '' A
    let B' : Set (Metric.RescaledMetric c hc X) := Metric.RescaledMetric.mk '' B
    let eA : A' ≃ A :=
      ⟨fun a ↦ ⟨a.1.val, by obtain ⟨x, hx, hxa⟩ := a.2; simpa [← hxa] using hx⟩,
       fun a ↦ ⟨⟨a.1⟩, a.1, a.2, rfl⟩, fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩
    let eB : B ≃ B' :=
      ⟨fun b ↦ ⟨⟨b.1⟩, b.1, b.2, rfl⟩,
       fun b ↦ ⟨b.1.val, by obtain ⟨y, hy, hyb⟩ := b.2; simpa [← hyb] using hy⟩,
       fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩
    let f' : A' ≃ᵢ B' :=
      { toEquiv := eA.trans (f.toEquiv.trans eB)
        isometry_toFun := Isometry.of_dist_eq fun a₁ a₂ ↦ by
          change c * dist (f (eA a₁) : X) (f (eA a₂) : X) = c * dist a₁.1.val a₂.1.val
          exact congrArg (c * ·) (f.dist_eq (eA a₁) (eA a₂)) }
    have hfin' : A'.Finite := hfin.image Metric.RescaledMetric.mk
    have hcard' : A'.ncard ≤ n := by
      rwa [Set.ncard_image_of_injective _ fun _ _ h ↦ congrArg Metric.RescaledMetric.val h]
    obtain ⟨F', hF'⟩ := hS A' B' f' hfin' hcard'
    refine ⟨(rescaledMetricAutMulEquiv c hc).symm F', fun a ↦ ?_⟩
    exact congrArg Metric.RescaledMetric.val (hF' ⟨⟨a.1⟩, a.1, a.2, rfl⟩)
  · intro hX A' B' f' hfin' hcard'
    let A : Set X := Metric.RescaledMetric.val '' A'
    let B : Set X := Metric.RescaledMetric.val '' B'
    let eA : A ≃ A' :=
      ⟨fun a ↦ ⟨⟨a.1⟩, by obtain ⟨x, hx, hxa⟩ := a.2; simpa [← hxa] using hx⟩,
       fun a ↦ ⟨a.1.val, a.1, a.2, rfl⟩, fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩
    let eB : B' ≃ B :=
      ⟨fun b ↦ ⟨b.1.val, b.1, b.2, rfl⟩,
       fun b ↦ ⟨⟨b.1⟩, by obtain ⟨y, hy, hyb⟩ := b.2; simpa [← hyb] using hy⟩,
       fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩
    let f : A ≃ᵢ B :=
      { toEquiv := eA.trans (f'.toEquiv.trans eB)
        isometry_toFun := Isometry.of_dist_eq fun a₁ a₂ ↦
          mul_left_cancel₀ hc.ne' (f'.dist_eq (eA a₁) (eA a₂)) }
    have hfin : A.Finite := hfin'.image Metric.RescaledMetric.val
    have hcard : A.ncard ≤ n := by
      rwa [Set.ncard_image_of_injective _ fun _ _ h ↦ Metric.RescaledMetric.ext h]
    obtain ⟨F, hF⟩ := hX A B f hfin hcard
    refine ⟨rescaledMetricAutMulEquiv c hc F, fun a ↦ ?_⟩
    exact Metric.RescaledMetric.ext (hF ⟨a.1.val, a.1, a.2, rfl⟩)

/-- Positive rescaling preserves ultrahomogeneity. -/
theorem rescaledMetric_isUltrahomogeneous_iff {X : Type*} [MetricSpace X] (c : ℝ) (hc : 0 < c) :
    IsUltrahomogeneous (Metric.RescaledMetric c hc X) ↔ IsUltrahomogeneous X :=
  forall₂_congr fun n _ ↦ rescaledMetric_isHomogeneousOfDegree_iff c hc n

end RescaledMetricSection

/-! ### Extremal $2$-homogeneous space $B_{m,k}$ and $\Delta_\omega = \Delta_2 = \beta_n$ -/

section SpaceBSection

/-- The extremal space $B_{m,k} := 2^m C_{2k+1} \times_1 X_m$ of cardinality $2^m(2k+1)$ and
$\beta_{2^m(2k+1)} = 2^m(k+1)$ distances, realized on canonical `WithLp 1` and
`Metric.RescaledMetric` carriers. -/
abbrev SpaceB (m k : ℕ) : Type :=
  WithLp 1 (Metric.RescaledMetric ((2 : ℝ) ^ m) (by positivity) (CycleSpace (2 * k + 1)) ×
    BinExpFinite m)

/-- Canonical bijection `SpaceB m k ≃ CycleSpace (2 * k + 1) × BinExpFinite m`. -/
def SpaceB.equivProd (m k : ℕ) : SpaceB m k ≃ CycleSpace (2 * k + 1) × BinExpFinite m :=
  (WithLp.equiv 1 _).trans
    (Equiv.prodCongr
      ⟨Metric.RescaledMetric.val, Metric.RescaledMetric.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
      (Equiv.refl _))

/-- Finite-type instance on `SpaceB m k`. -/
instance SpaceB.instFintype (m k : ℕ) : Fintype (SpaceB m k) :=
  Fintype.ofEquiv _ (SpaceB.equivProd m k).symm

/-- Nonemptiness of `SpaceB m k`. -/
instance SpaceB.instNonempty (m k : ℕ) : Nonempty (SpaceB m k) :=
  ⟨.toLp 1 (⟨⟨0⟩⟩, 0)⟩

/-- Cardinality of `SpaceB m k` is $2^m(2k+1)$. -/
theorem SpaceB.card (m k : ℕ) : Nat.card (SpaceB m k) = 2 ^ m * (2 * k + 1) := by
  rw [Nat.card_congr (SpaceB.equivProd m k), Nat.card_prod,
    Nat.card_eq_fintype_card, card_cycleSpace,
    Nat.card_eq_fintype_card, BinExpFinite.card, mul_comm]

private lemma scaledCycleDistSet_eq (m k : ℕ) :
    distSet (Metric.RescaledMetric ((2 : ℝ) ^ m) (by positivity) (CycleSpace (2 * k + 1))) =
      (fun a : ℕ ↦ (2 : ℝ) ^ m * (a : ℝ)) '' (Finset.range (k + 1) : Set ℕ) := by
  rw [rescaledMetric_distSet_eq, CycleSpace.distSet_eq (2 * k + 1),
    show (2 * k + 1) / 2 + 1 = k + 1 by omega]
  ext r
  simp only [Set.mem_image, Finset.mem_coe, Finset.mem_range]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, ⟨a, ha, rfl⟩, rfl⟩

/-- Distance addition on `Dist(2^m C_{2k+1}) × Dist(X_m)` is injective. -/
theorem SpaceB.dist_add_injective (m k : ℕ) :
    Function.Injective (fun p :
      distSet (Metric.RescaledMetric ((2 : ℝ) ^ m) (by positivity) (CycleSpace (2 * k + 1))) ×
        distSet (BinExpFinite m) ↦ (p.1 : ℝ) + (p.2 : ℝ)) := by
  rintro ⟨⟨_, ha₁⟩, ⟨_, hb₁⟩⟩ ⟨⟨_, ha₂⟩, ⟨_, hb₂⟩⟩ heq
  rw [scaledCycleDistSet_eq m k] at ha₁ ha₂
  rw [BinExpFinite.distSet_eq m] at hb₁ hb₂
  obtain ⟨a₁, _, rfl⟩ := ha₁
  obtain ⟨a₂, _, rfl⟩ := ha₂
  obtain ⟨b₁, hb₁_lt, rfl⟩ := hb₁
  obtain ⟨b₂, hb₂_lt, rfl⟩ := hb₂
  rw [Finset.mem_coe, Finset.mem_range] at hb₁_lt hb₂_lt
  change (2 : ℝ) ^ m * (a₁ : ℝ) + (b₁ : ℝ) = (2 : ℝ) ^ m * (a₂ : ℝ) + (b₂ : ℝ) at heq
  have hnat : 2 ^ m * a₁ + b₁ = 2 ^ m * a₂ + b₂ := by exact_mod_cast heq
  have ha_eq : a₁ = a₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : 2 ^ m * a₁ + 2 ^ m ≤ 2 ^ m * a₂ + b₂ := by
        calc 2 ^ m * a₁ + 2 ^ m = 2 ^ m * (a₁ + 1) := by ring
          _ ≤ 2 ^ m * a₂ := Nat.mul_le_mul_left (2 ^ m) hlt
          _ ≤ 2 ^ m * a₂ + b₂ := Nat.le_add_right _ _
      omega
    · have h1 : 2 ^ m * a₂ + 2 ^ m ≤ 2 ^ m * a₁ + b₁ := by
        calc 2 ^ m * a₂ + 2 ^ m = 2 ^ m * (a₂ + 1) := by ring
          _ ≤ 2 ^ m * a₁ := Nat.mul_le_mul_left (2 ^ m) hgt
          _ ≤ 2 ^ m * a₁ + b₁ := Nat.le_add_right _ _
      omega
  have hb_eq : b₁ = b₂ := by rw [ha_eq] at hnat; omega
  exact Prod.ext
    (Subtype.ext (congrArg (fun t : ℕ ↦ (2 : ℝ) ^ m * (t : ℝ)) ha_eq))
    (Subtype.ext (congrArg (Nat.cast : ℕ → ℝ) hb_eq))

/-- `SpaceB m k` is ultrahomogeneous. -/
theorem SpaceB.isUltrahomogeneous (m k : ℕ) : IsUltrahomogeneous (SpaceB m k) := by
  rw [withLpProd_isUltrahomogeneous_iff (SpaceB.dist_add_injective m k)]
  exact ⟨(rescaledMetric_isUltrahomogeneous_iff ((2 : ℝ) ^ m) (by positivity)).mpr
      (CycleSpace.isUltrahomogeneous (2 * k + 1)),
    BinExpFinite.isUltrahomogeneous m⟩

/-- `SpaceB m k` realizes $2^m(k+1)$ distinct distances. -/
theorem SpaceB.distCard_eq (m k : ℕ) : distCard (SpaceB m k) = 2 ^ m * (k + 1) := by
  let A := Metric.RescaledMetric ((2 : ℝ) ^ m) (by positivity) (CycleSpace (2 * k + 1))
  let B := BinExpFinite m
  let e : distSet A × distSet B ≃ distSet (WithLp 1 (A × B)) := Equiv.ofBijective
    (fun p ↦ ⟨(p.1 : ℝ) + (p.2 : ℝ), by
      rw [withLpProd_distSet_eq]; exact Set.mem_image2_of_mem p.1.2 p.2.2⟩)
    ⟨fun _ _ h ↦ SpaceB.dist_add_injective m k (congrArg Subtype.val h), fun ⟨r, hr⟩ ↦ by
      rw [withLpProd_distSet_eq] at hr
      obtain ⟨r₁, hr₁, r₂, hr₂, rfl⟩ := hr
      exact ⟨(⟨r₁, hr₁⟩, ⟨r₂, hr₂⟩), rfl⟩⟩
  rw [distCard_def, ← Nat.card_coe_set_eq, ← Nat.card_congr e, Nat.card_prod,
    Nat.card_coe_set_eq, Nat.card_coe_set_eq, ← distCard_def, ← distCard_def]
  dsimp only [A, B]
  rw [rescaledMetric_distCard_eq, cycleSpace_distCard (2 * k + 1), binExpFinite_distCard m,
    mul_comm, show (2 * k + 1) / 2 + 1 = k + 1 by omega]

/-- `SpaceB m k` witnesses the optimality of the $2$-homogeneous bound $\beta_n$. -/
theorem spaceB_example (m k : ℕ) :
    IsUltrahomogeneous (SpaceB m k) ∧
      Nat.card (SpaceB m k) = 2 ^ m * (2 * k + 1) ∧
      distCard (SpaceB m k) = betaBound (2 ^ m * (2 * k + 1)) := by
  refine ⟨SpaceB.isUltrahomogeneous m k, SpaceB.card m k, ?_⟩
  rw [SpaceB.distCard_eq m k, betaBound_eq (n := 2 ^ m * (2 * k + 1)) (m := m) (k := k) rfl]

/-- For every $n > 0$, $\beta_n \le \Delta_\omega(n)$. -/
theorem betaBound_le_deltaUltra {n : ℕ} (hn : 0 < n) : betaBound n ≤ deltaUltra n := by
  obtain ⟨m, k, hnk⟩ := exists_two_pow_mul_odd hn
  obtain ⟨hu, hcard, hdist⟩ := spaceB_example m k
  rw [← hnk] at hcard hdist
  have hle := distCard_le_deltaUltra hn hcard hu
  rwa [hdist] at hle

/-- For every $n > 0$, $\Delta_\omega(n) = \beta_n$. -/
theorem deltaUltra_eq_betaBound {n : ℕ} (hn : 0 < n) : deltaUltra n = betaBound n :=
  le_antisymm ((deltaUltra_le_deltaHom (k := 2) hn).trans (deltaHom_two_le_betaBound hn))
    (betaBound_le_deltaUltra hn)

/-- For every $n > 0$, $\Delta_2(n) = \beta_n$. -/
theorem deltaHom_two_eq_betaBound {n : ℕ} (hn : 0 < n) : deltaHom 2 n = betaBound n :=
  le_antisymm (deltaHom_two_le_betaBound hn)
    ((betaBound_le_deltaUltra hn).trans (deltaUltra_le_deltaHom (k := 2) hn))

/-- For every $n > 0$, $\Delta_\omega(n) = \Delta_2(n) = \beta_n \le \Delta_1(n) \le n$. -/
theorem deltaUltra_eq_deltaHom_two_le_deltaHom_one {n : ℕ} (hn : 0 < n) :
    deltaUltra n = deltaHom 2 n ∧ deltaHom 2 n = betaBound n ∧
      betaBound n ≤ deltaHom 1 n ∧ deltaHom 1 n ≤ n :=
  ⟨(deltaUltra_eq_betaBound hn).trans (deltaHom_two_eq_betaBound hn).symm,
    deltaHom_two_eq_betaBound hn,
    (betaBound_le_deltaUltra hn).trans (deltaUltra_le_deltaHom (k := 1) hn),
    deltaHom_le_self Nat.one_pos hn⟩

/-- For every odd positive integer $n = 2k + 1$, $\Delta_1(n) = \Delta_2(n) = \beta_n = k + 1$. -/
theorem deltaHom_one_eq_betaBound_of_odd (k : ℕ) :
    deltaHom 1 (2 * k + 1) = betaBound (2 * k + 1) ∧
      deltaHom 2 (2 * k + 1) = betaBound (2 * k + 1) ∧
      betaBound (2 * k + 1) = k + 1 := by
  have hn : 0 < 2 * k + 1 := Nat.succ_pos (2 * k)
  have hodd : betaBound (2 * k + 1) = k + 1 := betaBound_odd k
  have hle : deltaHom 1 (2 * k + 1) ≤ betaBound (2 * k + 1) :=
    (deltaHom_one_le_of_odd k).trans_eq hodd.symm
  have hge : betaBound (2 * k + 1) ≤ deltaHom 1 (2 * k + 1) :=
    (deltaUltra_eq_deltaHom_two_le_deltaHom_one hn).2.2.1
  exact ⟨le_antisymm hle hge, deltaHom_two_eq_betaBound hn, hodd⟩

end SpaceBSection

/-! ### Breaking the $2$-homogeneous bound with $D_n$ -/

section CircleRainbowSection

/-- The distance set of `DihedralDoubleSpace n` ($n \ge 1$) is `Dist(C_n) ∪ range(q)`. -/
theorem DihedralDoubleSpace.distSet_eq {n : ℕ} [NeZero n] (q : Fin n → ℝ)
    (hq_gt : ∀ k : Fin n, ((n / 2 : ℕ) : ℝ) < q k)
    (hq_sub : ∀ i j : Fin n, |q i - q j| ≤ 1) :
    let _ := dihedralDoubleMetricSpace q hq_gt hq_sub
    distSet (DihedralDoubleSpace n) = distSet (CycleSpace n) ∪ Set.range q := by
  dsimp only
  let _ := dihedralDoubleMetricSpace q hq_gt hq_sub
  ext r
  simp only [mem_distSet, Set.mem_union, Set.mem_range]
  constructor
  · rintro ⟨a, b, rfl⟩
    rw [DihedralDoubleSpace.dist_eq, DihedralDoubleSpace.distFun_def]
    split_ifs
    · exact Or.inl ⟨⟨a.i⟩, ⟨b.i⟩, rfl⟩
    · exact Or.inr ⟨b.i - a.i, rfl⟩
    · exact Or.inr ⟨a.i - b.i, rfl⟩
  · rintro (⟨u, v, rfl⟩ | ⟨k, rfl⟩)
    · refine ⟨⟨u.val, 0⟩, ⟨v.val, 0⟩, ?_⟩
      rw [DihedralDoubleSpace.dist_eq,
        DihedralDoubleSpace.distFun_same q (p := ⟨u.val, 0⟩) (r := ⟨v.val, 0⟩) rfl]
    · refine ⟨⟨0, 0⟩, ⟨k, 1⟩, ?_⟩
      rw [DihedralDoubleSpace.dist_eq, DihedralDoubleSpace.distFun_zero_one]
      simp

/-- Inter-copy weights `q` exceeding $\lfloor n / 2 \rfloor$ are disjoint from `Dist(C_n)`. -/
theorem DihedralDoubleSpace.disjoint_distSet_range {n : ℕ} [NeZero n] (q : Fin n → ℝ)
    (hq_gt : ∀ k : Fin n, ((n / 2 : ℕ) : ℝ) < q k) :
    Disjoint (distSet (CycleSpace n)) (Set.range q) :=
  Set.disjoint_right.mpr fun _ ⟨k, hk⟩ hd ↦ by
    obtain ⟨x, y, hxy⟩ := mem_distSet.mp hd
    have hle := cycleSpace_dist_le_half x.val y.val
    exact not_lt_of_ge (hxy ▸ hle) (hk ▸ hq_gt k)

/-- For injective `q`, `DihedralDoubleSpace n` attains $\lfloor n / 2 \rfloor + 1 + n$
distances. -/
theorem DihedralDoubleSpace.distCard_eq {n : ℕ} [NeZero n] (q : Fin n → ℝ)
    (hq_gt : ∀ k : Fin n, ((n / 2 : ℕ) : ℝ) < q k)
    (hq_sub : ∀ i j : Fin n, |q i - q j| ≤ 1) (hq_inj : Function.Injective q) :
    let _ := dihedralDoubleMetricSpace q hq_gt hq_sub
    distCard (DihedralDoubleSpace n) = n / 2 + 1 + n := by
  dsimp only
  let _ := dihedralDoubleMetricSpace q hq_gt hq_sub
  rw [distCard_def, DihedralDoubleSpace.distSet_eq q hq_gt hq_sub,
    Set.ncard_union_eq (DihedralDoubleSpace.disjoint_distSet_range q hq_gt)
      (distSet_finite (CycleSpace n)) (Set.finite_range q),
    CycleSpace.distSet_ncard n, Set.ncard_range_of_injective hq_inj, Nat.card_fin]

/-- Parity-split cardinality and distance count for `DihedralDoubleSpace n`. -/
theorem DihedralDoubleSpace.card_and_distCard_cases {n : ℕ} [NeZero n] (q : Fin n → ℝ)
    (hq_gt : ∀ k : Fin n, ((n / 2 : ℕ) : ℝ) < q k)
    (hq_sub : ∀ i j : Fin n, |q i - q j| ≤ 1) (hq_inj : Function.Injective q) :
    let _ := dihedralDoubleMetricSpace q hq_gt hq_sub
    Nat.card (DihedralDoubleSpace n) = 2 * n ∧
      (∀ l : ℕ, n = 2 * l → distCard (DihedralDoubleSpace n) = 3 * l + 1) ∧
      (∀ l : ℕ, n = 2 * l + 1 → distCard (DihedralDoubleSpace n) = 3 * l + 2) := by
  dsimp only
  let _ := dihedralDoubleMetricSpace q hq_gt hq_sub
  refine ⟨by rw [Nat.card_eq_fintype_card, card_dihedralDoubleSpace, mul_comm], fun l hl ↦ ?_,
    fun l hl ↦ ?_⟩
  · rw [DihedralDoubleSpace.distCard_eq q hq_gt hq_sub hq_inj, hl]; omega
  · rw [DihedralDoubleSpace.distCard_eq q hq_gt hq_sub hq_inj, hl]; omega

/-- For any positive integer $n$ that is not a power of two, `DihedralDoubleSpace n` strictly
exceeds $\beta_{2n}$. -/
theorem DihedralDoubleSpace.betaBound_lt_distCard {n : ℕ} (hn : 0 < n)
    (hnot : ∀ m : ℕ, n ≠ 2 ^ m) :
    let _ : NeZero n := ⟨hn.ne'⟩
    let _ := dihedralDoubleMetricSpace (standardDihedralQ n) (standardDihedralQ_gt n)
      (standardDihedralQ_abs_sub_le n)
    betaBound (2 * n) < distCard (DihedralDoubleSpace n) := by
  dsimp only
  let _ : NeZero n := ⟨hn.ne'⟩
  let _ := dihedralDoubleMetricSpace (standardDihedralQ n) (standardDihedralQ_gt n)
    (standardDihedralQ_abs_sub_le n)
  rw [DihedralDoubleSpace.distCard_eq _ _ _ (standardDihedralQ_injective n)]
  obtain ⟨m, k, hnk⟩ := exists_two_pow_mul_odd hn
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    rw [hk_eq, mul_zero, zero_add, mul_one] at hnk
    exact hnot m hnk
  have h2n : 2 * n = 2 ^ (m + 1) * (2 * k + 1) := by rw [hnk, pow_succ']; ring
  rw [betaBound_eq h2n]
  rcases m with _ | m'
  · rw [pow_zero, one_mul] at hnk
    rw [hnk, pow_one]
    omega
  · rw [hnk]
    have hdiv : 2 ^ (m' + 1) * (2 * k + 1) / 2 = 2 ^ m' * (2 * k + 1) := by
      rw [pow_succ', mul_assoc, Nat.mul_div_cancel_left _ zero_lt_two]
    have hpow2 : 2 ^ (m' + 1 + 1) = 4 * 2 ^ m' := by
      rw [pow_succ', pow_succ']; ring
    have hpow1 : 2 ^ (m' + 1) = 2 * 2 ^ m' := by rw [pow_succ']
    rw [hdiv, hpow2, hpow1]
    nlinarith [pow_pos (by omega : (0 : ℕ) < 2) m']

/-- For every even $n > 0$ that is not a power of two, $\Delta_2(n) < \Delta_1(n) < n$. -/
theorem deltaHom_two_lt_deltaHom_one_lt_self {n : ℕ} (hn : 0 < n) (heven : Even n)
    (hnot : ∀ m : ℕ, n ≠ 2 ^ m) :
    deltaHom 2 n < deltaHom 1 n ∧ deltaHom 1 n < n := by
  obtain ⟨l, rfl⟩ := heven
  have hl_pos : 0 < l := by omega
  have hl_not : ∀ m : ℕ, l ≠ 2 ^ m := fun m hm ↦ hnot (m + 1) (by rw [hm, pow_succ']; ring)
  have _ : NeZero l := ⟨hl_pos.ne'⟩
  let _ := dihedralDoubleMetricSpace (standardDihedralQ l) (standardDihedralQ_gt l)
    (standardDihedralQ_abs_sub_le l)
  have hlt := DihedralDoubleSpace.betaBound_lt_distCard hl_pos hl_not
  have hcard : Nat.card (DihedralDoubleSpace l) = l + l := by
    rw [Nat.card_eq_fintype_card, card_dihedralDoubleSpace]; omega
  have hd1 := distCard_le_deltaHom hn hcard (DihedralDoubleSpace.isHomogeneousOfDegree_one
    (standardDihedralQ l) (standardDihedralQ_gt l) (standardDihedralQ_abs_sub_le l))
  rw [show 2 * l = l + l by ring] at hlt
  rw [deltaHom_two_eq_betaBound hn]
  exact ⟨hlt.trans_le hd1, deltaHom_one_lt_of_not_two_pow hn hnot⟩

end CircleRainbowSection

/-! ### Rainbow duplicates $E_{m,k} = B_{m,k} \times_r 2$ and $\alpha_n$ -/

section SpaceESection

/-- Automorphism group isomorphism
$\mathrm{Aut}(C_{2k+1}) \times \mathrm{Aut}(X_m) \simeq^* \mathrm{Aut}(B_{m,k})$. -/
noncomputable def spaceB_autMulEquiv (m k : ℕ) :
    ((CycleSpace (2 * k + 1) ≃ᵢ CycleSpace (2 * k + 1)) ×
      (BinExpFinite m ≃ᵢ BinExpFinite m)) ≃* (SpaceB m k ≃ᵢ SpaceB m k) :=
  (MulEquiv.prodCongr (rescaledMetricAutMulEquiv ((2 : ℝ) ^ m) (by positivity))
    (MulEquiv.refl _)).trans (withLpProdMulEquiv (SpaceB.dist_add_injective m k))

/-- Simply transitive Abelian subgroup `H ≤ Aut(B_{m,k})` built from rotations on $C_{2k+1}$ and
all automorphisms of $X_m$. -/
noncomputable def spaceB_H (m k : ℕ) : Subgroup (SpaceB m k ≃ᵢ SpaceB m k) :=
  ((Subgroup.map (rescaledMetricAutMulEquiv ((2 : ℝ) ^ m) (by positivity)).toMonoidHom
      (CycleSpace.rotSubgroup (2 * k + 1))).prod
    (⊤ : Subgroup (BinExpFinite m ≃ᵢ BinExpFinite m))).map withLpProdEquivHom

/-- `spaceB_H m k` is Abelian. -/
theorem spaceB_H_comm (m k : ℕ) : ∀ a b : spaceB_H m k, a * b = b * a := by
  intro a b
  obtain ⟨⟨fa, fb⟩, ⟨hfa, _⟩, ha_eq⟩ := a.2
  obtain ⟨f₀, hf₀, rfl⟩ := hfa
  obtain ⟨⟨ga, gb⟩, ⟨hga, _⟩, hb_eq⟩ := b.2
  obtain ⟨g₀, hg₀, rfl⟩ := hga
  apply Subtype.ext
  change a.1 * b.1 = b.1 * a.1
  rw [← ha_eq, ← hb_eq, ← map_mul, ← map_mul]
  congr 1
  refine Prod.ext ?_ ?_
  · obtain ⟨i, rfl⟩ := (CycleSpace.mem_rotSubgroup f₀).mp hf₀
    obtain ⟨j, rfl⟩ := (CycleSpace.mem_rotSubgroup g₀).mp hg₀
    change rescaledMetricAutMulEquiv (X := CycleSpace (2 * k + 1)) ((2 : ℝ) ^ m) (by positivity)
        (CycleSpace.rot i * CycleSpace.rot j) =
      rescaledMetricAutMulEquiv (X := CycleSpace (2 * k + 1)) ((2 : ℝ) ^ m) (by positivity)
        (CycleSpace.rot j * CycleSpace.rot i)
    congr 1
    exact IsometryEquiv.ext fun x ↦ CycleSpace.ext (by
      simp only [IsometryEquiv.mul_apply, CycleSpace.rot_apply]; abel)
  · exact (IsIsoscelesFree.isBooleanGroup_isometryEquiv (X := BinExpFinite m)).mul_comm fb gb

/-- `spaceB_H m k` acts simply transitively on `SpaceB m k`. -/
theorem spaceB_H_unique (m k : ℕ) : ∀ x y : SpaceB m k, ∃! h : spaceB_H m k, h.1 x = y := by
  have huB := IsIsoscelesFree.isUniquelyHomogeneousOfDegree_one
    (Z2NormedSpace.isHomogeneousOfDegree_one (binExpNormFinite m))
  intro x y
  obtain ⟨ha, hha, hun_a⟩ := CycleSpace.rotSubgroup_unique (2 * k + 1) x.fst.val y.fst.val
  obtain ⟨hb, hhb, hun_b⟩ := isUniquelyHomogeneousOfDegree_one_iff.mp huB x.snd y.snd
  let sA := rescaledMetricAutMulEquiv (X := CycleSpace (2 * k + 1)) ((2 : ℝ) ^ m) (by positivity)
  refine ⟨⟨withLpProdEquivHom (sA ha.1, hb),
      ⟨(sA ha.1, hb), ⟨⟨ha.1, ha.2, rfl⟩, Subgroup.mem_top hb⟩, rfl⟩⟩,
    WithLp.ofLp_injective 1 (Prod.ext (Metric.RescaledMetric.ext hha) hhb),
    fun ⟨F, hF⟩ hFxy ↦ ?_⟩
  obtain ⟨⟨fa, fb⟩, ⟨⟨f₀, hf₀, hfa⟩, _⟩, rfl⟩ := hF
  have hfa' : sA f₀ = fa := hfa
  have hf₀_eq : f₀ = ha.1 := congrArg Subtype.val <| hun_a ⟨f₀, hf₀⟩ <| by
    have hfst : fa x.fst = y.fst := congrArg WithLp.fst hFxy
    rw [← hfa'] at hfst
    exact congrArg Metric.RescaledMetric.val hfst
  have hfb_eq : fb = hb := hun_b fb (congrArg WithLp.snd hFxy)
  refine Subtype.ext ?_
  change withLpProdEquivHom (fa, fb) = withLpProdEquivHom (sA ha.1, hb)
  rw [← hfa', hf₀_eq, hfb_eq]

/-- Inversion involution $g := \Psi_0 \times \mathrm{id}_{X_m}$ on `SpaceB m k`. -/
noncomputable def spaceB_g (m k : ℕ) : SpaceB m k ≃ᵢ SpaceB m k :=
  withLpProdEquivHom
    (rescaledMetricAutMulEquiv ((2 : ℝ) ^ m) (by positivity) (CycleSpace.refl 0), 1)

/-- `spaceB_g m k` has square `1`. -/
theorem spaceB_g_mul_self (m k : ℕ) : spaceB_g m k * spaceB_g m k = 1 := by
  dsimp only [spaceB_g]
  rw [← map_mul]
  have hrefl_sq : CycleSpace.refl (0 : Fin (2 * k + 1)) * CycleSpace.refl 0 = 1 :=
    IsometryEquiv.ext fun x ↦ CycleSpace.ext (sub_sub_cancel 0 x.val)
  rw [Prod.mk_mul_mk, ← map_mul, hrefl_sq, map_one, one_mul]
  exact MonoidHom.map_one withLpProdEquivHom

/-- `spaceB_g m k` inverts every element of `spaceB_H m k` by conjugation. -/
theorem spaceB_g_conj (m k : ℕ) :
    ∀ h : spaceB_H m k, spaceB_g m k * h.1 * (spaceB_g m k)⁻¹ = (h⁻¹).1 := by
  intro h
  obtain ⟨⟨fa, fb⟩, ⟨⟨f₀, hf₀, hfa⟩, _⟩, hh⟩ := h.2
  have hinv_g : (spaceB_g m k)⁻¹ = spaceB_g m k :=
    inv_eq_of_mul_eq_one_right (spaceB_g_mul_self m k)
  obtain ⟨j, rfl⟩ := (CycleSpace.mem_rotSubgroup f₀).mp hf₀
  have hconj1 : CycleSpace.refl (0 : Fin (2 * k + 1)) * CycleSpace.rot j *
      CycleSpace.refl 0 = (CycleSpace.rot j)⁻¹ := by
    refine IsometryEquiv.ext fun x ↦ CycleSpace.ext ?_
    change (0 : Fin (2 * k + 1)) - ((0 - x.val) + j) = x.val - j
    abel
  have hconj2 : (1 : BinExpFinite m ≃ᵢ BinExpFinite m) * fb * 1 = fb⁻¹ := by
    rw [one_mul, mul_one]
    exact ((IsIsoscelesFree.isBooleanGroup_isometryEquiv (X := BinExpFinite m)).inv_eq_self fb).symm
  have hfa' : rescaledMetricAutMulEquiv (X := CycleSpace (2 * k + 1)) ((2 : ℝ) ^ m) (by positivity)
      (CycleSpace.rot j) = fa := hfa
  have hh_eq : h.1 = withLpProdEquivHom
      (rescaledMetricAutMulEquiv ((2 : ℝ) ^ m) (by positivity) (CycleSpace.rot j), fb) := by
    rw [← hh, ← hfa']
  change spaceB_g m k * h.1 * (spaceB_g m k)⁻¹ = (h.1)⁻¹
  rw [hinv_g, hh_eq]
  dsimp only [spaceB_g]
  rw [← map_mul, ← map_mul, ← map_inv, Prod.mk_mul_mk, Prod.mk_mul_mk, Prod.inv_mk,
    ← map_mul, ← map_mul, ← map_inv, hconj1, hconj2]

/-- Underlying carrier of the rainbow duplicate $E_{m,k} := B_{m,k} \times_r 2$. -/
abbrev SpaceE (m k : ℕ) : Type := RainbowDuplicate (SpaceB m k)

/-- The lower bound $\alpha_n$ for $1$-homogeneous spaces: $\alpha_{2^m(2k+1)} = \beta_{2^m(2k+1)}$
for $m = 0$ (odd $n$) and $\alpha_{2^{m+1}(2k+1)} = 2^m(3k+2)$ for even $n = 2^{m+1}(2k+1)$. -/
def alphaBound (n : ℕ) : ℕ :=
  if n = 0 then 0
  else if n.factorization 2 = 0 then betaBound n
  else (ordProj[2] n / 2) * (3 * (ordCompl[2] n / 2) + 2)

/-- At odd integers $2k + 1$, $\alpha_{2k+1} = \beta_{2k+1} = k + 1$. -/
theorem alphaBound_odd (k : ℕ) : alphaBound (2 * k + 1) = k + 1 := by
  have hndvd : ¬ 2 ∣ 2 * k + 1 := by omega
  have hfac : (2 * k + 1).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd hndvd
  simp only [alphaBound, Nat.succ_ne_zero, ↓reduceIte, hfac, betaBound_odd]

/-- Closed form $\alpha_{2 \cdot 2^m(2k+1)} = 2^m(3k+2)$. -/
theorem alphaBound_two_mul {m k : ℕ} :
    alphaBound (2 * (2 ^ m * (2 * k + 1))) = 2 ^ m * (3 * k + 2) := by
  let n := 2 * (2 ^ m * (2 * k + 1))
  have hn_pos : 0 < n := by positivity
  have hn_eq : n = 2 ^ (m + 1) * (2 * k + 1) := by dsimp only [n]; rw [pow_succ']; ring
  have hndvd : ¬ 2 ∣ 2 * k + 1 := by omega
  have hfac : n.factorization 2 = m + 1 := by
    rw [hn_eq, Nat.factorization_mul (pow_ne_zero _ two_ne_zero) (by omega), Finsupp.coe_add,
      Pi.add_apply, Nat.Prime.factorization_pow Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd hndvd, add_zero, Finsupp.single_eq_same]
  have hproj : ordProj[2] n = 2 ^ (m + 1) := by simp only [hfac]
  have hcompl : ordCompl[2] n = 2 * k + 1 := by
    rw [hn_eq, Nat.ordCompl_pow_mul_of_not_dvd (m + 1) Nat.prime_two hndvd]
  change alphaBound n = 2 ^ m * (3 * k + 2)
  simp only [alphaBound, hn_pos.ne', ↓reduceIte]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (hfac ▸ Nat.succ_ne_zero m), hcompl, hproj,
    pow_succ', Nat.mul_div_cancel_left _ zero_lt_two, show (2 * k + 1) / 2 = k by omega]

/-- At powers of two, $\alpha_{2^m} = 2^m$. -/
theorem alphaBound_two_pow (m : ℕ) : alphaBound (2 ^ m) = 2 ^ m := by
  cases m with
  | zero => simpa using alphaBound_odd 0
  | succ m =>
    have h := alphaBound_two_mul (m := m) (k := 0)
    rw [mul_zero, zero_add, mul_one] at h
    rw [pow_succ', h]; ring

/-- For every $n$, $\beta_n \le \alpha_n$. -/
theorem betaBound_le_alphaBound (n : ℕ) : betaBound n ≤ alphaBound n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hb0 : betaBound 0 = 0 := by change (if (0 : ℕ) = 0 then 0 else _) = 0; simp
    rw [hb0]
    exact Nat.zero_le _
  · obtain ⟨m, k, hnk⟩ := exists_two_pow_mul_odd hn
    cases m with
    | zero => rw [hnk, pow_zero, one_mul, betaBound_odd, alphaBound_odd]
    | succ m =>
      have h2 : n = 2 * (2 ^ m * (2 * k + 1)) := by rw [hnk, pow_succ']; ring
      rw [betaBound_eq hnk, h2, alphaBound_two_mul]
      calc 2 ^ (m + 1) * (k + 1) = 2 ^ m * (2 * k + 2) := by rw [pow_succ']; ring
        _ ≤ 2 ^ m * (3 * k + 2) := Nat.mul_le_mul_left _ (by omega)

/-- Existence of an admissible metric on `SpaceE m k` witnessing $\delta(E_{m,k}) = \alpha_{2n}$
with $n = 2^m(2k+1)$. -/
theorem exists_spaceE_metric (m k : ℕ) :
    ∃ (r : spaceB_H m k → ℝ) (hr_pos : ∀ h, 0 < r h)
      (hr_tri : ∀ a b c : SpaceE m k,
        RainbowDuplicate.distFun (spaceB_H_unique m k) r a c ≤
          RainbowDuplicate.distFun (spaceB_H_unique m k) r a b +
            RainbowDuplicate.distFun (spaceB_H_unique m k) r b c),
      let _ := rainbowDuplicateMetricSpace (spaceB_H_unique m k) r hr_pos hr_tri
      IsHomogeneousOfDegree (SpaceE m k) 1 ∧
        Nat.card (SpaceE m k) = 2 * (2 ^ m * (2 * k + 1)) ∧
        distCard (SpaceE m k) = alphaBound (2 * (2 ^ m * (2 * k + 1))) := by
  obtain ⟨r, hr_pos, hr_tri, hr_disj, hr_inj⟩ :=
    exists_rainbowDuplicate_dist_of_finite (spaceB_H_unique m k)
  let _ := rainbowDuplicateMetricSpace (spaceB_H_unique m k) r hr_pos hr_tri
  have h1 := RainbowDuplicate.isHomogeneousOfDegree_one (spaceB_H_unique m k) r hr_pos hr_tri
    (spaceB_H_comm m k) (spaceB_g m k) (spaceB_g_conj m k)
  have hcard : Nat.card (SpaceE m k) = 2 * (2 ^ m * (2 * k + 1)) := by
    rw [Nat.card_eq_fintype_card, card_rainbowDuplicate, ← Nat.card_eq_fintype_card,
      SpaceB.card m k, mul_comm]
  have hH_card : Nat.card (spaceB_H m k) = 2 ^ m * (2 * k + 1) := by
    obtain ⟨x₀⟩ := (inferInstance : Nonempty (SpaceB m k))
    let eH : spaceB_H m k ≃ SpaceB m k := Equiv.ofBijective (fun h ↦ h.1 x₀)
      ⟨fun _ _ heq ↦ (spaceB_H_unique m k x₀ _).unique rfl heq.symm,
       fun y ↦ (spaceB_H_unique m k x₀ y).exists⟩
    rw [Nat.card_congr eH, SpaceB.card m k]
  have _ : Finite (spaceB_H m k) := Nat.finite_of_card_ne_zero (by
    rw [hH_card]; positivity)
  have hdist : distCard (SpaceE m k) = alphaBound (2 * (2 ^ m * (2 * k + 1))) := by
    rw [distCard_def, RainbowDuplicate.distSet_eq,
      Set.ncard_union_eq (RainbowDuplicate.disjoint_distSet_range r hr_disj)
        (distSet_finite (SpaceB m k)) (Set.finite_range r),
      ← distCard_def, SpaceB.distCard_eq m k, Set.ncard_range_of_injective hr_inj, hH_card,
      alphaBound_two_mul]
    ring
  exact ⟨r, hr_pos, hr_tri, h1, hcard, hdist⟩

/-- For every $n > 0$, $\alpha_n \le \Delta_1(n)$. -/
theorem alphaBound_le_deltaHom_one {n : ℕ} (hn : 0 < n) : alphaBound n ≤ deltaHom 1 n := by
  obtain ⟨m, k, hnk⟩ := exists_two_pow_mul_odd hn
  cases m with
  | zero =>
    rw [hnk, pow_zero, one_mul, alphaBound_odd]
    have hodd := deltaHom_one_eq_betaBound_of_odd k
    rw [hodd.1, hodd.2.2]
  | succ m =>
    have h2 : n = 2 * (2 ^ m * (2 * k + 1)) := by rw [hnk, pow_succ']; ring
    obtain ⟨r, hr_pos, hr_tri, h1, hcard, hdist⟩ := exists_spaceE_metric m k
    let _ := rainbowDuplicateMetricSpace (spaceB_H_unique m k) r hr_pos hr_tri
    rw [← h2] at hcard hdist
    have hle := distCard_le_deltaHom hn hcard h1
    rwa [hdist] at hle

/-- Comparison between $\alpha_{2n}$ and $\delta(D_n)$ for $n = 2^m(2k+1)$: $\delta(D_n) \le
\alpha_{2n}$ always holds. -/
theorem dihedralDouble_distCard_le_alphaBound {n m k : ℕ} (hn : 0 < n)
    (hnk : n = 2 ^ m * (2 * k + 1)) (q : Fin n → ℝ)
    (hq_gt : ∀ i : Fin n, ((n / 2 : ℕ) : ℝ) < q i)
    (hq_sub : ∀ i j : Fin n, |q i - q j| ≤ 1) (hq_inj : Function.Injective q) :
    let _ : NeZero n := ⟨hn.ne'⟩
    let _ := dihedralDoubleMetricSpace q hq_gt hq_sub
    distCard (DihedralDoubleSpace n) ≤ alphaBound (2 * n) := by
  dsimp only
  let _ : NeZero n := ⟨hn.ne'⟩
  let _ := dihedralDoubleMetricSpace q hq_gt hq_sub
  rw [DihedralDoubleSpace.distCard_eq q hq_gt hq_sub hq_inj, hnk, alphaBound_two_mul]
  cases m with
  | zero => simp; omega
  | succ m =>
    rw [pow_succ']
    have hdiv : 2 * 2 ^ m * (2 * k + 1) / 2 = 2 ^ m * (2 * k + 1) := by
      rw [mul_assoc, Nat.mul_div_cancel_left _ zero_lt_two]
    rw [hdiv]
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 zero_lt_two
    nlinarith

/-- For $n = 2^m(2k+1)$ with $m \ge 2$, $\delta(D_n) < \alpha_{2n}$ strictly. -/
theorem dihedralDouble_distCard_lt_alphaBound {n m k : ℕ} (hm : 2 ≤ m)
    (hnk : n = 2 ^ m * (2 * k + 1)) (q : Fin n → ℝ)
    (hq_gt : ∀ i : Fin n, ((n / 2 : ℕ) : ℝ) < q i)
    (hq_sub : ∀ i j : Fin n, |q i - q j| ≤ 1) (hq_inj : Function.Injective q) :
    let _ : NeZero n := ⟨by rw [hnk]; positivity⟩
    let _ := dihedralDoubleMetricSpace q hq_gt hq_sub
    distCard (DihedralDoubleSpace n) < alphaBound (2 * n) := by
  dsimp only
  let _ : NeZero n := ⟨by rw [hnk]; positivity⟩
  let _ := dihedralDoubleMetricSpace q hq_gt hq_sub
  rw [DihedralDoubleSpace.distCard_eq q hq_gt hq_sub hq_inj, hnk, alphaBound_two_mul]
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
  have hdiv : 2 ^ (m' + 2) * (2 * k + 1) / 2 = 2 ^ (m' + 1) * (2 * k + 1) := by
    rw [pow_succ', mul_assoc, Nat.mul_div_cancel_left _ zero_lt_two]
  rw [hdiv]
  have h2ge : 2 ≤ 2 ^ (m' + 1) := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (m' + 1) := Nat.pow_le_pow_right zero_lt_two (by omega)
  have hpow : 2 ^ (m' + 2) = 2 * 2 ^ (m' + 1) := by rw [pow_succ']
  rw [hpow]
  nlinarith

end SpaceESection

end Papers.arxiv_2305_03163
