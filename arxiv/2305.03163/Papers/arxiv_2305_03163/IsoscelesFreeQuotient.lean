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

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Papers.arxiv_2305_03163.ComponentDecompositions

/-!
# Isosceles-Free Quotient Spaces and Automorphism Quotients

Formalizes the quotient distance equivalence, isosceles-free quotient metric, and quotient
automorphism homomorphism from Section 5 of Christian Bargetz, Adam Bartoš, Wiesław Kubiś, and
Franz Luggin, *Homogeneous isosceles-free spaces* (`arXiv:2305.03163`,
`main.tex`, lines 1263–1331) under standard Lean axioms.

## Main declarations

- Equivalence relation on `distSet X`: `isoGenDistRel`,
  `isoGenDistRel_def`, `isoGenDistRel_iff`, `isoGenDistSetoid`, `isoGenDistSetoid_iff`,
  `isoGenSetoid_iff_dist_rel`.
- Quotient distances and isosceles-free quotient metric:
  `exists_isoGenQuotientDist`, `canonicalIsoGenDist`, `canonicalIsoGenDist_zero`,
  `canonicalIsoGenDist_mem_Icc`, `canonicalIsoGenDist_injective`, `isoGenQuotientMetricSpace`,
  `isoGenQuotient_dist_eq`, `isHomogeneousOfDegree_one_isoGenQuotient`,
  `isIsoscelesFree_isoGenQuotient`.
- Quotient homomorphism $Q$: `isoGenQuotientAutHom`,
  `isoGenQuotientAutHom_apply`, `surjective_isoGenQuotientAutHom`, `ker_isoGenQuotientAutHom`,
  `quotientAutFixSubgroupMulEquiv`, `quotientAutFixSubgroupMulEquiv_mk`.

## Source correspondence

- `\label{thm:isosceles-free-quotient}` (`\label{itm:dist_eq}`, `main.tex` lines 1266–1273):
  `isoGenDistRel`, `isoGenDistSetoid`, `isoGenSetoid_iff_dist_rel`.
- `\label{thm:isosceles-free-quotient}` (`\label{itm:homog_iso-free}`, `main.tex` lines
  1269–1276): `exists_isoGenQuotientDist`, `canonicalIsoGenDist`,
  `isoGenQuotientMetricSpace`, `isoGenQuotient_dist_eq`,
  `isHomogeneousOfDegree_one_isoGenQuotient`, `isIsoscelesFree_isoGenQuotient`.
- `\label{thm:isosceles-free-quotient}` (`\label{itm:comp_auto}`, `main.tex` lines 1278–1282):
  `isoGenQuotientAutHom`, `surjective_isoGenQuotientAutHom`, `ker_isoGenQuotientAutHom`,
  `quotientAutFixSubgroupMulEquiv`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_03163

/-! ### Equivalence relation on `distSet X` -/

section IsoGenDistRelSection

private lemma isoGenSetoid_of_dist_eq {X : Type*} [MetricSpace X] {x y z : X}
    (h : dist x y = dist x z) : isoGenSetoid X y z := by
  by_cases hyz : y = z
  · exact hyz ▸ (isoGenSetoid X).refl y
  · exact (isoGenSetoid X).trans
      ((isoGenSetoid X).symm (Relation.EqvGen.rel x y ⟨z, Ne.symm hyz, h⟩))
      (Relation.EqvGen.rel x z ⟨y, hyz, h.symm⟩)

/-- Two distances `r, q ∈ distSet X` are related by `isoGenDistRel X` when there exist points
`x, x_r, x_q : X` with `dist x x_r = r`, `dist x x_q = q`, and `isoGenSetoid X x_r x_q`. -/
def isoGenDistRel (X : Type*) [MetricSpace X] (r q : distSet X) : Prop :=
  ∃ x x_r x_q : X, dist x x_r = r.1 ∧ dist x x_q = q.1 ∧ isoGenSetoid X x_r x_q

/-- Definitional expansion of `isoGenDistRel`. -/
theorem isoGenDistRel_def (X : Type*) [MetricSpace X] (r q : distSet X) :
    isoGenDistRel X r q =
      (∃ x x_r x_q : X, dist x x_r = r.1 ∧ dist x x_q = q.1 ∧ isoGenSetoid X x_r x_q) :=
  rfl

/-- Equivalence-relation characterization of `isoGenDistRel`. -/
theorem isoGenDistRel_iff {X : Type*} [MetricSpace X] {r q : distSet X} :
    isoGenDistRel X r q ↔
      ∃ x x_r x_q : X, dist x x_r = r.1 ∧ dist x x_q = q.1 ∧ isoGenSetoid X x_r x_q :=
  Iff.rfl

/-- On a $1$-homogeneous metric space `X`, `isoGenDistRel` is an equivalence relation on
`distSet X`. -/
def isoGenDistSetoid {X : Type*} [MetricSpace X] (h1 : IsHomogeneousOfDegree X 1) :
    Setoid (distSet X) where
  r := isoGenDistRel X
  iseqv :=
    { refl := fun r ↦ by
        obtain ⟨x, y, hxy⟩ := mem_distSet.mp r.2
        exact ⟨x, y, y, hxy, hxy, (isoGenSetoid X).refl y⟩
      symm := fun ⟨x, x_r, x_q, hr, hq, hrel⟩ ↦
        ⟨x, x_q, x_r, hq, hr, (isoGenSetoid X).symm hrel⟩
      trans := fun {r q p} ⟨x, x_r, x_q, hxr, hxq, hrel1⟩ ⟨y, y_q, y_p, hyq, hyp, hrel2⟩ ↦ by
        obtain ⟨f, hf⟩ := isHomogeneousOfDegree_one_iff.mp h1 x y
        have hfx_r : dist y (f x_r) = r.1 :=
          calc dist y (f x_r) = dist (f x) (f x_r) := by rw [hf]
            _ = dist x x_r := f.dist_eq x x_r
            _ = r.1 := hxr
        have hfx_q : dist y (f x_q) = dist y y_q :=
          calc dist y (f x_q) = dist (f x) (f x_q) := by rw [hf]
            _ = dist x x_q := f.dist_eq x x_q
            _ = q.1 := hxq
            _ = dist y y_q := hyq.symm
        have hrel1' : isoGenSetoid X (f x_r) (f x_q) :=
          isInvariantSetoid_isoGenSetoid X f x_r x_q hrel1
        exact ⟨y, f x_r, y_p, hfx_r, hyp,
          (isoGenSetoid X).trans hrel1'
            ((isoGenSetoid X).trans (isoGenSetoid_of_dist_eq hfx_q) hrel2)⟩ }

@[simp, grind =]
theorem isoGenDistSetoid_iff {X : Type*} [MetricSpace X] (h1 : IsHomogeneousOfDegree X 1)
    {r q : distSet X} :
    isoGenDistSetoid h1 r q ↔
      ∃ x x_r x_q : X, dist x x_r = r.1 ∧ dist x x_q = q.1 ∧ isoGenSetoid X x_r x_q :=
  Iff.rfl

/-- In a $1$-homogeneous metric space `X`, `x` and `y` belong to the same isosceles-generated
component iff `dist x y` is `isoGenDistSetoid`-equivalent to `0`. -/
theorem isoGenSetoid_iff_dist_rel {X : Type*} [MetricSpace X] (h1 : IsHomogeneousOfDegree X 1)
    (x y : X) :
    isoGenSetoid X x y ↔
      isoGenDistSetoid h1 ⟨dist x y, dist_mem_distSet x y⟩
        ⟨0, dist_self x ▸ dist_mem_distSet x x⟩ := by
  constructor
  · intro h
    exact ⟨x, y, x, rfl, dist_self x, (isoGenSetoid X).symm h⟩
  · rintro ⟨x', x_r, x_q, hxr, hxq, hrel⟩
    have hx'q : x' = x_q := dist_eq_zero.mp hxq
    subst hx'q
    obtain ⟨f, hf⟩ := isHomogeneousOfDegree_one_iff.mp h1 x x'
    have hdist : dist x' (f y) = dist x' x_r :=
      calc dist x' (f y) = dist (f x) (f y) := by rw [hf]
        _ = dist x y := f.dist_eq x y
        _ = dist x' x_r := hxr.symm
    have hfy_rel : isoGenSetoid X (f y) (f x) := by
      rw [hf]
      exact (isoGenSetoid X).trans (isoGenSetoid_of_dist_eq hdist) hrel
    exact (isoGenSetoid X).symm (((isInvariantSetoid_isoGenSetoid X).rel_iff f y x).mp hfy_rel)

end IsoGenDistRelSection

/-! ### Quotient metric on `Quotient (isoGenSetoid X)` -/

section IsoGenQuotientMetricSection

/-- For every $1$-homogeneous metric space `X` and every `a > 0`, there exists an injective
assignment `q : Quotient (isoGenDistSetoid h1) → ℝ` sending the zero class to `0` and all
other classes into `[a, 2 * a]`. -/
theorem exists_isoGenQuotientDist {X : Type*} [MetricSpace X]
    (h1 : IsHomogeneousOfDegree X 1) {a : ℝ} (ha : 0 < a) :
    ∃ q : Quotient (isoGenDistSetoid h1) → ℝ,
      (∀ h0 : (0 : ℝ) ∈ distSet X, q ⟦⟨0, h0⟩⟧ = 0) ∧
      (∀ R, (∀ h0 : (0 : ℝ) ∈ distSet X, R ≠ ⟦⟨0, h0⟩⟧) → q R ∈ Set.Icc a (2 * a)) ∧
      Function.Injective q := by
  classical
  let q : Quotient (isoGenDistSetoid h1) → ℝ := fun R ↦
    if ∃ h0 : (0 : ℝ) ∈ distSet X, R = ⟦⟨0, h0⟩⟧ then 0
    else a + (a / 2) * (1 + R.out.1 / (1 + |R.out.1|))
  have hmem : ∀ R : Quotient (isoGenDistSetoid h1),
      a < a + (a / 2) * (1 + R.out.1 / (1 + |R.out.1|)) ∧
      a + (a / 2) * (1 + R.out.1 / (1 + |R.out.1|)) < 2 * a := fun R ↦ by
    have hx : 0 ≤ R.out.1 := nonneg_of_mem_distSet R.out.2
    have hden : 0 < 1 + |R.out.1| := by positivity
    have hdiv_nonneg : 0 ≤ R.out.1 / (1 + |R.out.1|) := div_nonneg hx hden.le
    have hdiv_lt : R.out.1 / (1 + |R.out.1|) < 1 := by
      rw [div_lt_one hden, abs_of_nonneg hx]
      linarith
    constructor <;> nlinarith
  refine ⟨q, fun h0 ↦ ?_, fun R hR ↦ ?_, fun R₁ R₂ hq ↦ ?_⟩
  · dsimp only [q]
    split_ifs with h
    · rfl
    · exact absurd ⟨h0, rfl⟩ h
  · have hnot : ¬ ∃ h0 : (0 : ℝ) ∈ distSet X, R = ⟦⟨0, h0⟩⟧ := fun ⟨h0, hEq⟩ ↦ hR h0 hEq
    change q R ∈ Set.Icc a (2 * a)
    dsimp only [q]
    split_ifs
    exact ⟨(hmem R).1.le, (hmem R).2.le⟩
  · dsimp only [q] at hq
    split_ifs at hq with hR₁ hR₂
    · obtain ⟨h0₁, rfl⟩ := hR₁
      obtain ⟨h0₂, rfl⟩ := hR₂
      rfl
    · linarith [(hmem R₂).1]
    · linarith [(hmem R₁).1]
    · have hx₁ : 0 ≤ R₁.out.1 := nonneg_of_mem_distSet R₁.out.2
      have hx₂ : 0 ≤ R₂.out.1 := nonneg_of_mem_distSet R₂.out.2
      rw [abs_of_nonneg hx₁, abs_of_nonneg hx₂] at hq
      have ha_ne : a / 2 ≠ 0 := (half_pos ha).ne'
      have h12 : 1 + R₁.out.1 / (1 + R₁.out.1) = 1 + R₂.out.1 / (1 + R₂.out.1) :=
        mul_left_cancel₀ ha_ne (by linarith)
      have hdiv : R₁.out.1 / (1 + R₁.out.1) = R₂.out.1 / (1 + R₂.out.1) := by linarith
      have heq_mul : R₁.out.1 * (1 + R₂.out.1) = R₂.out.1 * (1 + R₁.out.1) :=
        (div_eq_div_iff (by linarith) (by linarith)).mp hdiv
      have hout : R₁.out = R₂.out := Subtype.ext (by nlinarith)
      rw [← Quotient.out_eq R₁, ← Quotient.out_eq R₂, hout]

/-- Canonical choice of quotient distances `q_R` for `a = 1` on `Quotient (isoGenDistSetoid h1)`.
-/
noncomputable def canonicalIsoGenDist {X : Type*} [MetricSpace X]
    (h1 : IsHomogeneousOfDegree X 1) : Quotient (isoGenDistSetoid h1) → ℝ :=
  (exists_isoGenQuotientDist h1 one_pos).choose

/-- `canonicalIsoGenDist h1` maps the equivalence class of `0` to `0`. -/
theorem canonicalIsoGenDist_zero {X : Type*} [MetricSpace X] (h1 : IsHomogeneousOfDegree X 1)
    (h0 : (0 : ℝ) ∈ distSet X) : canonicalIsoGenDist h1 ⟦⟨0, h0⟩⟧ = 0 :=
  (exists_isoGenQuotientDist h1 one_pos).choose_spec.1 h0

/-- `canonicalIsoGenDist h1` maps every nonzero distance class into `[1, 2]`. -/
theorem canonicalIsoGenDist_mem_Icc {X : Type*} [MetricSpace X] (h1 : IsHomogeneousOfDegree X 1)
    (R : Quotient (isoGenDistSetoid h1))
    (hR : ∀ h0 : (0 : ℝ) ∈ distSet X, R ≠ ⟦⟨0, h0⟩⟧) :
    canonicalIsoGenDist h1 R ∈ Set.Icc (1 : ℝ) 2 := by
  have h : canonicalIsoGenDist h1 R ∈ Set.Icc (1 : ℝ) (2 * 1) :=
    (exists_isoGenQuotientDist h1 one_pos).choose_spec.2.1 R hR
  exact ⟨h.1, h.2.trans_eq (mul_one 2)⟩

/-- `canonicalIsoGenDist h1` is injective. -/
theorem canonicalIsoGenDist_injective {X : Type*} [MetricSpace X]
    (h1 : IsHomogeneousOfDegree X 1) : Function.Injective (canonicalIsoGenDist h1) :=
  (exists_isoGenQuotientDist h1 one_pos).choose_spec.2.2

private lemma isoGenDistSetoid_mk_ne_zero {X : Type*} [MetricSpace X]
    (h1 : IsHomogeneousOfDegree X 1) {x y : X}
    (hxy : (⟦x⟧ : Quotient (isoGenSetoid X)) ≠ ⟦y⟧) (h0 : (0 : ℝ) ∈ distSet X) :
    (⟦⟨dist x y, dist_mem_distSet x y⟩⟧ : Quotient (isoGenDistSetoid h1)) ≠ ⟦⟨0, h0⟩⟧ :=
  fun h ↦ hxy (Quotient.sound ((isoGenSetoid_iff_dist_rel h1 x y).mpr (Quotient.eq.mp h)))

private lemma isoGenQuotient_val_nonneg {X : Type*} [MetricSpace X]
    (h1 : IsHomogeneousOfDegree X 1) (q : Quotient (isoGenDistSetoid h1) → ℝ)
    (hq0 : ∀ h0 : (0 : ℝ) ∈ distSet X, q ⟦⟨0, h0⟩⟧ = 0)
    {a : ℝ} (ha : 0 < a)
    (hq_Icc : ∀ R, (∀ h0 : (0 : ℝ) ∈ distSet X, R ≠ ⟦⟨0, h0⟩⟧) → q R ∈ Set.Icc a (2 * a))
    (x y : X) : 0 ≤ q ⟦⟨dist x y, dist_mem_distSet x y⟩⟧ := by
  by_cases hxy : (⟦x⟧ : Quotient (isoGenSetoid X)) = ⟦y⟧
  · have hmk : (⟦⟨dist x y, dist_mem_distSet x y⟩⟧ : Quotient (isoGenDistSetoid h1)) =
        ⟦⟨0, dist_self x ▸ dist_mem_distSet x x⟩⟧ :=
      Quotient.sound ((isoGenSetoid_iff_dist_rel h1 x y).mp (Quotient.eq.mp hxy))
    rw [hmk, hq0]
  · exact le_trans ha.le (hq_Icc _ (isoGenDistSetoid_mk_ne_zero h1 hxy)).1

/-- Quotient metric on `Quotient (isoGenSetoid X)` induced by a valid assignment `q` of nonzero
distances in `[a, 2 * a]`. -/
@[instance_reducible]
noncomputable def isoGenQuotientMetricSpace {X : Type*} [MetricSpace X]
    (h1 : IsHomogeneousOfDegree X 1) (q : Quotient (isoGenDistSetoid h1) → ℝ)
    (hq0 : ∀ h0 : (0 : ℝ) ∈ distSet X, q ⟦⟨0, h0⟩⟧ = 0)
    {a : ℝ} (ha : 0 < a)
    (hq_Icc : ∀ R, (∀ h0 : (0 : ℝ) ∈ distSet X, R ≠ ⟦⟨0, h0⟩⟧) → q R ∈ Set.Icc a (2 * a)) :
    MetricSpace (Quotient (isoGenSetoid X)) where
  dist := Quotient.lift₂ (fun x y : X ↦ q ⟦⟨dist x y, dist_mem_distSet x y⟩⟧)
    fun x₁ y₁ x₂ y₂ hx hy ↦ by
      congr 1
      apply Quotient.sound
      have h₁ : isoGenDistSetoid h1 ⟨dist x₁ y₁, dist_mem_distSet x₁ y₁⟩
          ⟨dist x₁ y₂, dist_mem_distSet x₁ y₂⟩ := ⟨x₁, y₁, y₂, rfl, rfl, hy⟩
      have h₂ : isoGenDistSetoid h1 ⟨dist x₁ y₂, dist_mem_distSet x₁ y₂⟩
          ⟨dist x₂ y₂, dist_mem_distSet x₂ y₂⟩ :=
        ⟨y₂, x₁, x₂, dist_comm y₂ x₁, dist_comm y₂ x₂, hx⟩
      exact (isoGenDistSetoid h1).trans h₁ h₂
  dist_self C := Quotient.inductionOn C fun x ↦ by
    change q ⟦⟨dist x x, dist_mem_distSet x x⟩⟧ = 0
    have hmk : (⟦⟨dist x x, dist_mem_distSet x x⟩⟧ : Quotient (isoGenDistSetoid h1)) =
        ⟦⟨0, dist_self x ▸ dist_mem_distSet x x⟩⟧ :=
      congrArg (Quotient.mk (isoGenDistSetoid h1)) (Subtype.ext (dist_self x))
    rw [hmk, hq0]
  dist_comm C₁ C₂ := Quotient.inductionOn₂ C₁ C₂ fun x y ↦ by
    change q ⟦⟨dist x y, dist_mem_distSet x y⟩⟧ = q ⟦⟨dist y x, dist_mem_distSet y x⟩⟧
    congr 2
    exact Subtype.ext (dist_comm x y)
  dist_triangle C₁ C₂ C₃ := by
    have hself : ∀ u : X, q ⟦⟨dist u u, dist_mem_distSet u u⟩⟧ = 0 := fun u ↦ by
      have hmk : (⟦⟨dist u u, dist_mem_distSet u u⟩⟧ : Quotient (isoGenDistSetoid h1)) =
          ⟦⟨0, dist_self u ▸ dist_mem_distSet u u⟩⟧ :=
        congrArg (Quotient.mk (isoGenDistSetoid h1)) (Subtype.ext (dist_self u))
      rw [hmk, hq0]
    by_cases h13 : C₁ = C₃
    · subst h13
      refine Quotient.inductionOn₂ C₁ C₂ fun x y ↦ ?_
      change q ⟦⟨dist x x, dist_mem_distSet x x⟩⟧ ≤
        q ⟦⟨dist x y, dist_mem_distSet x y⟩⟧ + q ⟦⟨dist y x, dist_mem_distSet y x⟩⟧
      rw [hself x]
      exact add_nonneg (isoGenQuotient_val_nonneg h1 q hq0 ha hq_Icc x y)
        (isoGenQuotient_val_nonneg h1 q hq0 ha hq_Icc y x)
    · by_cases h12 : C₁ = C₂
      · subst h12
        refine Quotient.inductionOn₂ C₁ C₃ fun x z ↦ ?_
        change q ⟦⟨dist x z, dist_mem_distSet x z⟩⟧ ≤
          q ⟦⟨dist x x, dist_mem_distSet x x⟩⟧ + q ⟦⟨dist x z, dist_mem_distSet x z⟩⟧
        rw [hself x, zero_add]
      · by_cases h23 : C₂ = C₃
        · subst h23
          refine Quotient.inductionOn₂ C₁ C₂ fun x y ↦ ?_
          change q ⟦⟨dist x y, dist_mem_distSet x y⟩⟧ ≤
            q ⟦⟨dist x y, dist_mem_distSet x y⟩⟧ + q ⟦⟨dist y y, dist_mem_distSet y y⟩⟧
          rw [hself y, add_zero]
        · refine Quotient.inductionOn₃ C₁ C₂ C₃ (fun x y z h13' h12' h23' ↦ ?_) h13 h12 h23
          have hmem13 := hq_Icc _ (isoGenDistSetoid_mk_ne_zero h1 h13')
          have hmem12 := hq_Icc _ (isoGenDistSetoid_mk_ne_zero h1 h12')
          have hmem23 := hq_Icc _ (isoGenDistSetoid_mk_ne_zero h1 h23')
          change q ⟦⟨dist x z, dist_mem_distSet x z⟩⟧ ≤
            q ⟦⟨dist x y, dist_mem_distSet x y⟩⟧ + q ⟦⟨dist y z, dist_mem_distSet y z⟩⟧
          linarith [hmem13.2, hmem12.1, hmem23.1]
  eq_of_dist_eq_zero {C₁ C₂} h := Quotient.inductionOn₂ C₁ C₂ (fun x y h' ↦ by
    by_contra hne
    have hmem := hq_Icc _ (isoGenDistSetoid_mk_ne_zero h1 hne)
    change q ⟦⟨dist x y, dist_mem_distSet x y⟩⟧ = 0 at h'
    linarith [hmem.1]) h

/-- Distance formula on `Quotient (isoGenSetoid X)` for arbitrary representatives
`x ∈ EquivClass (isoGenSetoid X) C₁` and `y ∈ EquivClass (isoGenSetoid X) C₂`. -/
theorem isoGenQuotient_dist_eq {X : Type*} [MetricSpace X] (h1 : IsHomogeneousOfDegree X 1)
    (q : Quotient (isoGenDistSetoid h1) → ℝ)
    (hq0 : ∀ h0 : (0 : ℝ) ∈ distSet X, q ⟦⟨0, h0⟩⟧ = 0)
    {a : ℝ} (ha : 0 < a)
    (hq_Icc : ∀ R, (∀ h0 : (0 : ℝ) ∈ distSet X, R ≠ ⟦⟨0, h0⟩⟧) → q R ∈ Set.Icc a (2 * a))
    {C₁ C₂ : Quotient (isoGenSetoid X)} {x y : X}
    (hx : x ∈ EquivClass (isoGenSetoid X) C₁) (hy : y ∈ EquivClass (isoGenSetoid X) C₂) :
    let _ := isoGenQuotientMetricSpace h1 q hq0 ha hq_Icc
    dist C₁ C₂ = q ⟦⟨dist x y, dist_mem_distSet x y⟩⟧ := by
  dsimp only
  rw [← mem_equivClass.mp hx, ← mem_equivClass.mp hy]
  rfl

/-- The quotient metric space `Quotient (isoGenSetoid X)` is $1$-homogeneous. -/
theorem isHomogeneousOfDegree_one_isoGenQuotient {X : Type*} [MetricSpace X]
    (h1 : IsHomogeneousOfDegree X 1) (q : Quotient (isoGenDistSetoid h1) → ℝ)
    (hq0 : ∀ h0 : (0 : ℝ) ∈ distSet X, q ⟦⟨0, h0⟩⟧ = 0)
    {a : ℝ} (ha : 0 < a)
    (hq_Icc : ∀ R, (∀ h0 : (0 : ℝ) ∈ distSet X, R ≠ ⟦⟨0, h0⟩⟧) → q R ∈ Set.Icc a (2 * a)) :
    let _ := isoGenQuotientMetricSpace h1 q hq0 ha hq_Icc
    IsHomogeneousOfDegree (Quotient (isoGenSetoid X)) 1 := by
  dsimp only
  let _ := isoGenQuotientMetricSpace h1 q hq0 ha hq_Icc
  rw [isHomogeneousOfDegree_one_iff]
  refine Quotient.ind₂ fun x y ↦ ?_
  obtain ⟨f, hf⟩ := isHomogeneousOfDegree_one_iff.mp h1 x y
  let ft : Quotient (isoGenSetoid X) ≃ᵢ Quotient (isoGenSetoid X) :=
    { toFun := Quotient.map' f fun _ _ h ↦ isInvariantSetoid_isoGenSetoid X f _ _ h
      invFun := Quotient.map' f.symm fun _ _ h ↦ isInvariantSetoid_isoGenSetoid X f.symm _ _ h
      left_inv := Quotient.ind fun z ↦
        congrArg (Quotient.mk (isoGenSetoid X)) (f.symm_apply_apply z)
      right_inv := Quotient.ind fun z ↦
        congrArg (Quotient.mk (isoGenSetoid X)) (f.apply_symm_apply z)
      isometry_toFun := Isometry.of_dist_eq (Quotient.ind₂ fun u v ↦ by
        change dist (⟦f u⟧ : Quotient (isoGenSetoid X)) ⟦f v⟧ =
          dist (⟦u⟧ : Quotient (isoGenSetoid X)) ⟦v⟧
        rw [isoGenQuotient_dist_eq h1 q hq0 ha hq_Icc (mem_equivClass.mpr rfl)
            (mem_equivClass.mpr rfl),
          isoGenQuotient_dist_eq h1 q hq0 ha hq_Icc (mem_equivClass.mpr rfl)
            (mem_equivClass.mpr rfl)]
        congr 2
        exact Subtype.ext (f.dist_eq u v)) }
  exact ⟨ft, congrArg (Quotient.mk (isoGenSetoid X)) hf⟩

/-- When `q` is injective, the quotient metric space `Quotient (isoGenSetoid X)` is
isosceles-free. -/
theorem isIsoscelesFree_isoGenQuotient {X : Type*} [MetricSpace X]
    (h1 : IsHomogeneousOfDegree X 1) (q : Quotient (isoGenDistSetoid h1) → ℝ)
    (hq0 : ∀ h0 : (0 : ℝ) ∈ distSet X, q ⟦⟨0, h0⟩⟧ = 0)
    {a : ℝ} (ha : 0 < a)
    (hq_Icc : ∀ R, (∀ h0 : (0 : ℝ) ∈ distSet X, R ≠ ⟦⟨0, h0⟩⟧) → q R ∈ Set.Icc a (2 * a))
    (hq_inj : Function.Injective q) :
    let _ := isoGenQuotientMetricSpace h1 q hq0 ha hq_Icc
    IsIsoscelesFree (Quotient (isoGenSetoid X)) := by
  dsimp only
  let _ := isoGenQuotientMetricSpace h1 q hq0 ha hq_Icc
  refine ⟨fun {C₁ C₂ C₃} hd ↦ ?_⟩
  refine Quotient.inductionOn₃ C₁ C₂ C₃ (fun x x' x'' hd ↦ ?_) hd
  by_cases h12 : (⟦x⟧ : Quotient (isoGenSetoid X)) = ⟦x'⟧
  · have hd0 : dist (⟦x⟧ : Quotient (isoGenSetoid X)) ⟦x''⟧ = 0 := by
      rw [← hd, h12, dist_self]
    exact h12.symm.trans (dist_eq_zero.mp hd0)
  · have h13 : (⟦x⟧ : Quotient (isoGenSetoid X)) ≠ ⟦x''⟧ := fun heq ↦ by
      have hd0 : dist (⟦x⟧ : Quotient (isoGenSetoid X)) ⟦x'⟧ = 0 := by
        rw [hd, heq, dist_self]
      exact h12 (dist_eq_zero.mp hd0)
    rw [isoGenQuotient_dist_eq h1 q hq0 ha hq_Icc (mem_equivClass.mpr rfl)
        (mem_equivClass.mpr rfl),
      isoGenQuotient_dist_eq h1 q hq0 ha hq_Icc (mem_equivClass.mpr rfl)
        (mem_equivClass.mpr rfl)] at hd
    have hrel := Quotient.eq.mp (hq_inj hd)
    obtain ⟨y, y', y'', hy', hy'', hyrel⟩ := (isoGenDistSetoid_iff h1).mp hrel
    obtain ⟨f, hf⟩ := isHomogeneousOfDegree_one_iff.mp h1 x y
    have hs1 : dist x x' ∈ singletonDistSet X := mem_singletonDistSet_of_ne_isoGenSetoid h1 h12
    have hs2 : dist x x'' ∈ singletonDistSet X := mem_singletonDistSet_of_ne_isoGenSetoid h1 h13
    have hfx' : f x' = y' := IsSingletonDist.eq_of_dist_eq hs1
      (calc dist y (f x') = dist (f x) (f x') := by rw [hf]
        _ = dist x x' := f.dist_eq x x') hy'
    have hfx'' : f x'' = y'' := IsSingletonDist.eq_of_dist_eq hs2
      (calc dist y (f x'') = dist (f x) (f x'') := by rw [hf]
        _ = dist x x'' := f.dist_eq x x'') hy''
    have hfx_rel : isoGenSetoid X (f x') (f x'') := by rwa [hfx', hfx'']
    exact Quotient.sound (((isInvariantSetoid_isoGenSetoid X).rel_iff f x' x'').mp hfx_rel)

end IsoGenQuotientMetricSection

/-! ### Quotient automorphism homomorphism -/

section IsoGenQuotientAutSection

/-- Canonical group homomorphism `Q : (X ≃ᵢ X) →* (Quotient (isoGenSetoid X) ≃ᵢ Quotient
(isoGenSetoid X))` sending each automorphism of `X` to the induced automorphism on components. -/
noncomputable def isoGenQuotientAutHom {X : Type*} [MetricSpace X]
    (h1 : IsHomogeneousOfDegree X 1) (q : Quotient (isoGenDistSetoid h1) → ℝ)
    (hq0 : ∀ h0 : (0 : ℝ) ∈ distSet X, q ⟦⟨0, h0⟩⟧ = 0)
    {a : ℝ} (ha : 0 < a)
    (hq_Icc : ∀ R, (∀ h0 : (0 : ℝ) ∈ distSet X, R ≠ ⟦⟨0, h0⟩⟧) → q R ∈ Set.Icc a (2 * a)) :
    let _ := isoGenQuotientMetricSpace h1 q hq0 ha hq_Icc
    (X ≃ᵢ X) →* (Quotient (isoGenSetoid X) ≃ᵢ Quotient (isoGenSetoid X)) :=
  let _ := isoGenQuotientMetricSpace h1 q hq0 ha hq_Icc
  { toFun := fun f ↦
      { toFun := Quotient.map' f fun _ _ h ↦ isInvariantSetoid_isoGenSetoid X f _ _ h
        invFun := Quotient.map' f.symm fun _ _ h ↦ isInvariantSetoid_isoGenSetoid X f.symm _ _ h
        left_inv := Quotient.ind fun x ↦
          congrArg (Quotient.mk (isoGenSetoid X)) (f.symm_apply_apply x)
        right_inv := Quotient.ind fun x ↦
          congrArg (Quotient.mk (isoGenSetoid X)) (f.apply_symm_apply x)
        isometry_toFun := Isometry.of_dist_eq (Quotient.ind₂ fun x y ↦ by
          change dist (⟦f x⟧ : Quotient (isoGenSetoid X)) ⟦f y⟧ =
            dist (⟦x⟧ : Quotient (isoGenSetoid X)) ⟦y⟧
          rw [isoGenQuotient_dist_eq h1 q hq0 ha hq_Icc (mem_equivClass.mpr rfl)
              (mem_equivClass.mpr rfl),
            isoGenQuotient_dist_eq h1 q hq0 ha hq_Icc (mem_equivClass.mpr rfl)
              (mem_equivClass.mpr rfl)]
          congr 2
          exact Subtype.ext (f.dist_eq x y)) }
    map_one' := IsometryEquiv.ext (Quotient.ind fun _ ↦ rfl)
    map_mul' := fun _ _ ↦ IsometryEquiv.ext (Quotient.ind fun _ ↦ rfl) }

@[simp, grind =]
theorem isoGenQuotientAutHom_apply {X : Type*} [MetricSpace X]
    (h1 : IsHomogeneousOfDegree X 1) (q : Quotient (isoGenDistSetoid h1) → ℝ)
    (hq0 : ∀ h0 : (0 : ℝ) ∈ distSet X, q ⟦⟨0, h0⟩⟧ = 0)
    {a : ℝ} (ha : 0 < a)
    (hq_Icc : ∀ R, (∀ h0 : (0 : ℝ) ∈ distSet X, R ≠ ⟦⟨0, h0⟩⟧) → q R ∈ Set.Icc a (2 * a))
    (f : X ≃ᵢ X) (x : X) :
    isoGenQuotientAutHom h1 q hq0 ha hq_Icc f ⟦x⟧ = ⟦f x⟧ := rfl

/-- When `q` is injective, `isoGenQuotientAutHom` is surjective. -/
theorem surjective_isoGenQuotientAutHom {X : Type*} [MetricSpace X]
    (h1 : IsHomogeneousOfDegree X 1) (q : Quotient (isoGenDistSetoid h1) → ℝ)
    (hq0 : ∀ h0 : (0 : ℝ) ∈ distSet X, q ⟦⟨0, h0⟩⟧ = 0)
    {a : ℝ} (ha : 0 < a)
    (hq_Icc : ∀ R, (∀ h0 : (0 : ℝ) ∈ distSet X, R ≠ ⟦⟨0, h0⟩⟧) → q R ∈ Set.Icc a (2 * a))
    (hq_inj : Function.Injective q) :
    let _ := isoGenQuotientMetricSpace h1 q hq0 ha hq_Icc
    Function.Surjective (isoGenQuotientAutHom h1 q hq0 ha hq_Icc) := by
  dsimp only
  let _ := isoGenQuotientMetricSpace h1 q hq0 ha hq_Icc
  have _ := isIsoscelesFree_isoGenQuotient h1 q hq0 ha hq_Icc hq_inj
  intro g
  by_cases hne : Nonempty (Quotient (isoGenSetoid X))
  · obtain ⟨C⟩ := hne
    obtain ⟨f, hf⟩ := isHomogeneousOfDegree_one_iff.mp h1 C.out (g C).out
    have hsat : isoGenQuotientAutHom h1 q hq0 ha hq_Icc f C = g C := by
      nth_rw 1 [← Quotient.out_eq C]
      rw [isoGenQuotientAutHom_apply, hf, Quotient.out_eq]
    exact ⟨f, IsometryEquiv.ext (congrFun (IsIsoscelesFree.isometry_eq_of_eq_at
      (isoGenQuotientAutHom h1 q hq0 ha hq_Icc f).isometry g.isometry hsat))⟩
  · rw [not_nonempty_iff] at hne
    exact ⟨1, IsometryEquiv.ext fun c ↦ isEmptyElim c⟩

/-- The kernel of `isoGenQuotientAutHom` equals `autFixSubgroup (isoGenSetoid X)`. -/
theorem ker_isoGenQuotientAutHom {X : Type*} [MetricSpace X]
    (h1 : IsHomogeneousOfDegree X 1) (q : Quotient (isoGenDistSetoid h1) → ℝ)
    (hq0 : ∀ h0 : (0 : ℝ) ∈ distSet X, q ⟦⟨0, h0⟩⟧ = 0)
    {a : ℝ} (ha : 0 < a)
    (hq_Icc : ∀ R, (∀ h0 : (0 : ℝ) ∈ distSet X, R ≠ ⟦⟨0, h0⟩⟧) → q R ∈ Set.Icc a (2 * a)) :
    (isoGenQuotientAutHom h1 q hq0 ha hq_Icc).ker = autFixSubgroup (isoGenSetoid X) := by
  let _ := isoGenQuotientMetricSpace h1 q hq0 ha hq_Icc
  ext f
  rw [MonoidHom.mem_ker, mem_autFixSubgroup, IsometryEquiv.ext_iff, Quotient.forall]
  refine forall_congr' fun x ↦ ?_
  rw [isoGenQuotientAutHom_apply, IsometryEquiv.coe_one, id_eq, Quotient.eq]

/-- When `q` is injective, `isoGenQuotientAutHom` induces a group isomorphism between
`(X ≃ᵢ X) ⧸ autFixSubgroup (isoGenSetoid X)` and the quotient automorphism group. -/
noncomputable def quotientAutFixSubgroupMulEquiv {X : Type*} [MetricSpace X]
    (h1 : IsHomogeneousOfDegree X 1) (q : Quotient (isoGenDistSetoid h1) → ℝ)
    (hq0 : ∀ h0 : (0 : ℝ) ∈ distSet X, q ⟦⟨0, h0⟩⟧ = 0)
    {a : ℝ} (ha : 0 < a)
    (hq_Icc : ∀ R, (∀ h0 : (0 : ℝ) ∈ distSet X, R ≠ ⟦⟨0, h0⟩⟧) → q R ∈ Set.Icc a (2 * a))
    (hq_inj : Function.Injective q) :
    let _ := isoGenQuotientMetricSpace h1 q hq0 ha hq_Icc
    let _ := (isInvariantSetoid_isoGenSetoid X).autFixSubgroup_normal
    ((X ≃ᵢ X) ⧸ autFixSubgroup (isoGenSetoid X)) ≃*
      (Quotient (isoGenSetoid X) ≃ᵢ Quotient (isoGenSetoid X)) :=
  let _ := isoGenQuotientMetricSpace h1 q hq0 ha hq_Icc
  let _ := (isInvariantSetoid_isoGenSetoid X).autFixSubgroup_normal
  (QuotientGroup.quotientMulEquivOfEq (ker_isoGenQuotientAutHom h1 q hq0 ha hq_Icc).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (isoGenQuotientAutHom h1 q hq0 ha hq_Icc)
      (surjective_isoGenQuotientAutHom h1 q hq0 ha hq_Icc hq_inj))

@[simp, grind =]
theorem quotientAutFixSubgroupMulEquiv_mk {X : Type*} [MetricSpace X]
    (h1 : IsHomogeneousOfDegree X 1) (q : Quotient (isoGenDistSetoid h1) → ℝ)
    (hq0 : ∀ h0 : (0 : ℝ) ∈ distSet X, q ⟦⟨0, h0⟩⟧ = 0)
    {a : ℝ} (ha : 0 < a)
    (hq_Icc : ∀ R, (∀ h0 : (0 : ℝ) ∈ distSet X, R ≠ ⟦⟨0, h0⟩⟧) → q R ∈ Set.Icc a (2 * a))
    (hq_inj : Function.Injective q) (f : X ≃ᵢ X) :
    quotientAutFixSubgroupMulEquiv h1 q hq0 ha hq_Icc hq_inj (QuotientGroup.mk f) =
      isoGenQuotientAutHom h1 q hq0 ha hq_Icc f := rfl

end IsoGenQuotientAutSection

end Papers.arxiv_2305_03163
