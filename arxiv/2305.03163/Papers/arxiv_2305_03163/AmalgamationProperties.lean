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

public import Papers.arxiv_2305_03163.IsoscelesFreePolish

import Papers.arxiv_2305_03163.FiniteIsoscelesFreeExamples

/-!
# Weak Amalgamation and Joint Embedding Properties for Isosceles-Free Spaces

Formalization of the amalgamation and joint embedding results at the end of Section 3 of Christian
Bargetz, Adam Bartoš, Wiesław Kubiś, and Franz Luggin, *Homogeneous isosceles-free spaces*
(`arXiv:2305.03163`, `main.tex`, lines 614–705) in Lean under
standard Lean axioms.

## Main declarations

- `HasWAP`, `HasJEP`, `not_hasWAP_finite_isoscelesFree`,
  `not_hasWAP_finite_isoscelesFree_sub_dense`,
  `existsUnique_third_dist_of_homogeneous_isoscelesFree`,
  `third_dist_pos_ne_of_homogeneous_isoscelesFree`,
  `IsIsoscelesFree.one_point_extension_unique`, `hasJEP_finite_isoscelesFree`,
  `not_hasJEP_finite_homogeneous_isoscelesFree`: weak amalgamation and joint embedding properties
  for finite (homogeneous) isosceles-free spaces.

## Source correspondence

- Weak amalgamation (`main.tex` lines 614–696): `HasWAP`,
  `not_hasWAP_finite_isoscelesFree`, `not_hasWAP_finite_isoscelesFree_sub_dense`.
- Amalgamation remark (`main.tex` lines 698–705):
  `existsUnique_third_dist_of_homogeneous_isoscelesFree`,
  `third_dist_pos_ne_of_homogeneous_isoscelesFree`,
  `IsIsoscelesFree.one_point_extension_unique`, `hasJEP_finite_isoscelesFree`,
  `not_hasJEP_finite_homogeneous_isoscelesFree`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_03163

/-! ### Weak amalgamation and joint embedding properties -/

section WAPAndJEP

universe u

/-- A class `K` of metric spaces has the weak amalgamation property (WAP) if for every `A ∈ K`
there is `φ : A → B` in `K` such that any `ψX : B → X`, `ψY : B → Y` in `K` admit
`πX : X → Z`, `πY : Y → Z` into some `Z ∈ K` with `πX ∘ ψX ∘ φ = πY ∘ ψY ∘ φ`. -/
def HasWAP (K : ∀ (X : Type u) [MetricSpace X], Prop) : Prop :=
  ∀ (A : Type u) [MetricSpace A], K A →
    ∃ (B : Type u) (_ : MetricSpace B) (_ : K B) (φ : IsometryEmbedding A B),
      ∀ (X : Type u) [MetricSpace X], K X → ∀ (Y : Type u) [MetricSpace Y], K Y →
      ∀ (ψX : IsometryEmbedding B X) (ψY : IsometryEmbedding B Y),
        ∃ (Z : Type u) (_ : MetricSpace Z) (_ : K Z)
          (πX : IsometryEmbedding X Z) (πY : IsometryEmbedding Y Z),
          πX.comp (ψX.comp φ) = πY.comp (ψY.comp φ)

/-- Definitional expansion of `HasWAP`. -/
theorem hasWAP_def (K : ∀ (X : Type u) [MetricSpace X], Prop) :
    HasWAP K = (∀ (A : Type u) [MetricSpace A], K A →
      ∃ (B : Type u) (_ : MetricSpace B) (_ : K B) (φ : IsometryEmbedding A B),
        ∀ (X : Type u) [MetricSpace X], K X → ∀ (Y : Type u) [MetricSpace Y], K Y →
        ∀ (ψX : IsometryEmbedding B X) (ψY : IsometryEmbedding B Y),
          ∃ (Z : Type u) (_ : MetricSpace Z) (_ : K Z)
            (πX : IsometryEmbedding X Z) (πY : IsometryEmbedding Y Z),
            πX.comp (ψX.comp φ) = πY.comp (ψY.comp φ)) := rfl

/-- A class `K` of metric spaces has the joint embedding property (JEP) if any two spaces
`X, Y ∈ K` both isometrically embed into a common space `Z ∈ K`. -/
def HasJEP (K : ∀ (X : Type u) [MetricSpace X], Prop) : Prop :=
  ∀ (X : Type u) [MetricSpace X], K X → ∀ (Y : Type u) [MetricSpace Y], K Y →
    ∃ (Z : Type u) (_ : MetricSpace Z) (_ : K Z),
      Nonempty (IsometryEmbedding X Z) ∧ Nonempty (IsometryEmbedding Y Z)

/-- Definitional expansion of `HasJEP`. -/
theorem hasJEP_def (K : ∀ (X : Type u) [MetricSpace X], Prop) :
    HasJEP K = (∀ (X : Type u) [MetricSpace X], K X → ∀ (Y : Type u) [MetricSpace Y], K Y →
      ∃ (Z : Type u) (_ : MetricSpace Z) (_ : K Z),
        Nonempty (IsometryEmbedding X Z) ∧ Nonempty (IsometryEmbedding Y Z)) := rfl

section WAPCounterexample

@[ext] private structure WapBase : Type u where val : ULift.{u} (Fin 2) deriving DecidableEq

private instance : Finite WapBase.{u} :=
  Finite.of_equiv (Fin 2) ⟨fun i ↦ ⟨⟨i⟩⟩, fun p ↦ p.val.down, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[instance_reducible]
private noncomputable def wapBaseMetricSpace {q : ℝ} (hq : 0 < q) : MetricSpace WapBase.{u} where
  dist x y := if x = y then 0 else q
  dist_self x := by simp
  dist_comm x y := by simp [eq_comm]
  dist_triangle x y z := by
    by_cases hxz : x = z
    · subst hxz; simp; split_ifs <;> linarith
    · by_cases hxy : x = y <;> by_cases hyz : y = z <;> simp_all; linarith
  eq_of_dist_eq_zero {x y} h := by by_contra hxy; split_ifs at h; exact hq.ne' h

private lemma wapBase_isIsoscelesFree {q : ℝ} (hq : 0 < q) :
    let _ := wapBaseMetricSpace.{u} hq; IsIsoscelesFree WapBase.{u} := by
  let _ := wapBaseMetricSpace.{u} hq; refine ⟨fun {x y z} hd ↦ ?_⟩
  change (if x = y then (0 : ℝ) else q) = if x = z then 0 else q at hd
  split_ifs at hd with hxy hxz
  · exact hxy.symm.trans hxz
  · exact absurd hd.symm hq.ne'
  · exact absurd hd hq.ne'
  · rcases x with ⟨⟨ix⟩⟩; rcases y with ⟨⟨iy⟩⟩; rcases z with ⟨⟨iz⟩⟩
    fin_cases ix <;> fin_cases iy <;> fin_cases iz <;> simp_all

@[ext] private structure OptExt (B : Type u) (tag : Bool) : Type u where toOption : Option B

private instance (B : Type u) (tag : Bool) [Finite B] : Finite (OptExt B tag) :=
  Finite.of_equiv (Option B) ⟨OptExt.mk, OptExt.toOption, fun _ ↦ rfl, fun _ ↦ rfl⟩

private noncomputable def optDist {B : Type u} [MetricSpace B] {tag : Bool} (f : B → ℝ) :
    OptExt B tag → OptExt B tag → ℝ
  | ⟨some a⟩, ⟨some b⟩ => dist a b
  | ⟨some a⟩, ⟨none⟩ => f a
  | ⟨none⟩, ⟨some b⟩ => f b
  | ⟨none⟩, ⟨none⟩ => 0

@[instance_reducible]
private noncomputable def optMetricSpace {B : Type u} [MetricSpace B] {tag : Bool} (f : B → ℝ)
    (hf_pos : ∀ a, 0 < f a) (hf_lip : ∀ a b, f a ≤ dist a b + f b)
    (hf_sum : ∀ a b, dist a b ≤ f a + f b) : MetricSpace (OptExt B tag) where
  dist := optDist f
  dist_self u := by rcases u with ⟨_ | a⟩ <;> simp [optDist]
  dist_comm u v := by rcases u with ⟨_ | a⟩ <;> rcases v with ⟨_ | b⟩ <;> simp [optDist, dist_comm]
  dist_triangle u v w := by
    rcases u with ⟨_ | a⟩ <;> rcases v with ⟨_ | b⟩ <;> rcases w with ⟨_ | c⟩ <;>
      simp only [optDist]
    · linarith
    · linarith
    · linarith [hf_pos b]
    · rw [dist_comm b c, add_comm (f b)]; exact hf_lip c b
    · linarith
    · exact hf_sum a c
    · exact hf_lip a b
    · exact dist_triangle a b c
  eq_of_dist_eq_zero {u v} h := by
    rcases u with ⟨_ | a⟩ <;> rcases v with ⟨_ | b⟩ <;> simp only [optDist] at h
    · rfl
    · exact absurd h (hf_pos b).ne'
    · exact absurd h (hf_pos a).ne'
    · exact congrArg OptExt.mk (congrArg some (dist_eq_zero.mp h))

private lemma opt_isIsoscelesFree {B : Type u} [MetricSpace B] [IsIsoscelesFree B] {tag : Bool}
    (f : B → ℝ) (hf_pos : ∀ a, 0 < f a) (hf_lip : ∀ a b, f a ≤ dist a b + f b)
    (hf_sum : ∀ a b, dist a b ≤ f a + f b) (hf_lt : ∀ a b, dist a b < f a)
    (hf_inj : Function.Injective f) :
    let _ := optMetricSpace (tag := tag) f hf_pos hf_lip hf_sum
    IsIsoscelesFree (OptExt B tag) := by
  let _ := optMetricSpace (tag := tag) f hf_pos hf_lip hf_sum; refine ⟨fun {u v w} hd ↦ ?_⟩
  change optDist f u v = optDist f u w at hd
  rcases u with ⟨_ | a⟩ <;> rcases v with ⟨_ | b⟩ <;> rcases w with ⟨_ | c⟩ <;>
    simp only [optDist] at hd
  · rfl
  · exact absurd hd (hf_pos c).ne
  · exact absurd hd (hf_pos b).ne'
  · exact congrArg OptExt.mk (congrArg some (hf_inj hd))
  · rfl
  · exact absurd hd (hf_lt a c).ne'
  · exact absurd hd (hf_lt a b).ne
  · exact congrArg OptExt.mk (congrArg some (IsIsoscelesFree.eq_of_dist_eq hd))

private lemma wap_contradiction_aux {B : Type u} [MetricSpace B] [Finite B] [IsIsoscelesFree B]
    (A : AddSubgroup ℝ) (hB_dist : distSet B ⊆ (A : Set ℝ)) {q r₀ r₁ : ℝ}
    (hq_pos : 0 < q) (hr₀A : r₀ ∈ (A : Set ℝ)) (hr₁A : r₁ ∈ (A : Set ℝ))
    (hr₁_hi : r₁ < r₀) (hmax : ∀ a b : B, dist a b < r₁)
    (p₀ p₁ : B) (hp_dist : dist p₀ p₁ = q)
    (hgap : ∀ a b : B, dist a p₀ ≠ dist b p₁ → r₀ - r₁ < |dist a p₀ - dist b p₁|)
    (h_amalg : ∀ (X : Type u) [MetricSpace X],
      (Finite X ∧ IsIsoscelesFree X ∧ distSet X ⊆ (A : Set ℝ)) →
      ∀ (Y : Type u) [MetricSpace Y],
      (Finite Y ∧ IsIsoscelesFree Y ∧ distSet Y ⊆ (A : Set ℝ)) →
      ∀ (ψX : IsometryEmbedding B X) (ψY : IsometryEmbedding B Y),
        ∃ (Z : Type u) (_ : MetricSpace Z) (_ : Finite Z ∧ IsIsoscelesFree Z ∧
          distSet Z ⊆ (A : Set ℝ)) (πX : IsometryEmbedding X Z) (πY : IsometryEmbedding Y Z),
          πX (ψX p₀) = πY (ψY p₀) ∧ πX (ψX p₁) = πY (ψY p₁)) : False := by
  let fX : B → ℝ := fun a ↦ dist a p₀ + r₀
  let fY : B → ℝ := fun a ↦ min (dist a p₀ + r₀) (dist a p₁ + r₁)
  have hp₀_nonneg : 0 ≤ dist p₀ p₀ := dist_nonneg
  have hfX_pos : ∀ a, 0 < fX a := fun a ↦ by
    dsimp only [fX]; linarith [dist_nonneg (x := a) (y := p₀), hmax p₀ p₀, hr₁_hi]
  have hfY_pos : ∀ a, 0 < fY a := fun a ↦
    lt_min (hfX_pos a) (by linarith [dist_nonneg (x := a) (y := p₁), hmax p₀ p₀])
  have hfX_inj : Function.Injective fX := fun a b h ↦ IsIsoscelesFree.eq_of_dist_eq (x := p₀)
    (by dsimp only [fX] at h; rw [dist_comm p₀ a, dist_comm p₀ b]; linarith)
  have hfY_inj : Function.Injective fY := fun a b h ↦ by
    have h_eq : ∀ x y : B, dist x p₀ + r₀ = dist y p₁ + r₁ → False := fun x y hxy ↦ by
      have hg := hgap x y (fun heq ↦ by linarith)
      have habs : |dist x p₀ - dist y p₁| = r₀ - r₁ := by rw [abs_of_neg (by linarith)]; linarith
      linarith
    dsimp only [fY] at h
    rcases min_cases (dist a p₀ + r₀) (dist a p₁ + r₁) with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
      rcases min_cases (dist b p₀ + r₀) (dist b p₁ + r₁) with ⟨hb, _⟩ | ⟨hb, _⟩ <;> rw [ha, hb] at h
    · exact IsIsoscelesFree.eq_of_dist_eq (x := p₀)
        (by rw [dist_comm p₀ a, dist_comm p₀ b]; linarith)
    · exact absurd h (h_eq a b)
    · exact absurd h.symm (h_eq b a)
    · exact IsIsoscelesFree.eq_of_dist_eq (x := p₁)
        (by rw [dist_comm p₁ a, dist_comm p₁ b]; linarith)
  let _ := optMetricSpace (tag := false) fX hfX_pos
    (fun a b ↦ by dsimp only [fX]; linarith [dist_triangle a b p₀])
    (fun a b ↦ by
      dsimp only [fX]; linarith [dist_triangle a p₀ b, dist_comm p₀ b, hmax p₀ p₀, hr₁_hi])
  let _ := optMetricSpace (tag := true) fY hfY_pos
    (fun a b ↦ by
      dsimp only [fY]; rw [add_min]
      exact min_le_min (by linarith [dist_triangle a b p₀]) (by linarith [dist_triangle a b p₁]))
    (fun a b ↦ by
      have ha : r₁ ≤ fY a := le_min (by linarith [dist_nonneg (x := a) (y := p₀)])
        (by linarith [dist_nonneg (x := a) (y := p₁)])
      linarith [hmax a b, hfY_pos b])
  have hX_dist : distSet (OptExt B false) ⊆ (A : Set ℝ) := by
    rintro r hr; obtain ⟨u, v, rfl⟩ := mem_distSet.mp hr
    rcases u with ⟨_ | a⟩ <;> rcases v with ⟨_ | b⟩ <;> change optDist fX _ _ ∈ (A : Set ℝ) <;>
      simp only [optDist, fX]
    · exact A.zero_mem
    · exact A.add_mem (hB_dist (dist_mem_distSet b p₀)) hr₀A
    · exact A.add_mem (hB_dist (dist_mem_distSet a p₀)) hr₀A
    · exact hB_dist (dist_mem_distSet a b)
  have hY_dist : distSet (OptExt B true) ⊆ (A : Set ℝ) := by
    rintro r hr; obtain ⟨u, v, rfl⟩ := mem_distSet.mp hr
    rcases u with ⟨_ | a⟩ <;> rcases v with ⟨_ | b⟩ <;> change optDist fY _ _ ∈ (A : Set ℝ) <;>
      simp only [optDist, fY]
    · exact A.zero_mem
    · rcases min_cases (dist b p₀ + r₀) (dist b p₁ + r₁) with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm]
      · exact A.add_mem (hB_dist (dist_mem_distSet b p₀)) hr₀A
      · exact A.add_mem (hB_dist (dist_mem_distSet b p₁)) hr₁A
    · rcases min_cases (dist a p₀ + r₀) (dist a p₁ + r₁) with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm]
      · exact A.add_mem (hB_dist (dist_mem_distSet a p₀)) hr₀A
      · exact A.add_mem (hB_dist (dist_mem_distSet a p₁)) hr₁A
    · exact hB_dist (dist_mem_distSet a b)
  let ψX : IsometryEmbedding B (OptExt B false) :=
    ⟨fun b ↦ ⟨some b⟩, Isometry.of_dist_eq fun _ _ ↦ rfl⟩
  let ψY : IsometryEmbedding B (OptExt B true) :=
    ⟨fun b ↦ ⟨some b⟩, Isometry.of_dist_eq fun _ _ ↦ rfl⟩
  obtain ⟨Z, _, ⟨_, hZ_iso, _⟩, πX, πY, hz0, hz1⟩ := h_amalg (OptExt B false)
    ⟨inferInstance, opt_isIsoscelesFree fX hfX_pos _ _
      (fun a b ↦ by dsimp only [fX]; linarith [hmax a b, dist_nonneg (x := a) (y := p₀)])
      hfX_inj, hX_dist⟩ (OptExt B true)
    ⟨inferInstance, opt_isIsoscelesFree fY hfY_pos _ _
      (fun a b ↦ lt_min (by linarith [hmax a b, dist_nonneg (x := a) (y := p₀)])
        (by linarith [hmax a b, dist_nonneg (x := a) (y := p₁)])) hfY_inj, hY_dist⟩ ψX ψY
  have hz0' : πX ⟨some p₀⟩ = πY ⟨some p₀⟩ := hz0; have hz1' : πX ⟨some p₁⟩ = πY ⟨some p₁⟩ := hz1
  have hgap0 := hgap p₀ p₀ (by rw [dist_self, hp_dist]; exact hq_pos.ne)
  rw [dist_self, zero_sub, abs_neg, abs_of_pos (hp_dist ▸ hq_pos), hp_dist] at hgap0
  have hd_x0 : dist (πX ⟨some p₀⟩) (πX ⟨none⟩) = r₀ := by
    rw [πX.dist_eq]; change optDist fX ⟨some p₀⟩ ⟨none⟩ = r₀; simp [optDist, fX]
  have hd_y0 : dist (πX ⟨some p₀⟩) (πY ⟨none⟩) = r₀ := by
    rw [hz0', πY.dist_eq]; change optDist fY ⟨some p₀⟩ ⟨none⟩ = r₀
    simp only [optDist, fY, dist_self, zero_add, hp_dist]; exact min_eq_left (by linarith)
  have hxy_eq : πX ⟨none⟩ = πY ⟨none⟩ := IsIsoscelesFree.eq_of_dist_eq (hd_x0.trans hd_y0.symm)
  have hd_x1 : dist (πX ⟨some p₁⟩) (πX ⟨none⟩) = q + r₀ := by
    rw [πX.dist_eq]; change optDist fX ⟨some p₁⟩ ⟨none⟩ = q + r₀
    simp [optDist, fX, dist_comm p₁ p₀, hp_dist]
  have hd_y1 : dist (πX ⟨some p₁⟩) (πY ⟨none⟩) = r₁ := by
    rw [hz1', πY.dist_eq]; change optDist fY ⟨some p₁⟩ ⟨none⟩ = r₁
    simp only [optDist, fY, dist_comm p₁ p₀, hp_dist, dist_self, zero_add]
    exact min_eq_right (by linarith)
  linarith [show q + r₀ = r₁ by rw [← hd_x1, hxy_eq, hd_y1]]

end WAPCounterexample

/-- For any dense additive subgroup $A \subseteq \mathbb{R}$, the class of finite isosceles-free
metric spaces with distances in $A$ fails the weak amalgamation property. -/
theorem not_hasWAP_finite_isoscelesFree_sub_dense (A : AddSubgroup ℝ)
    (hA : Dense (A : Set ℝ)) :
    ¬ HasWAP.{u} (fun (X : Type u) _ ↦ Finite X ∧ IsIsoscelesFree X ∧ distSet X ⊆ (A : Set ℝ)) := by
  classical
  intro hWAP
  obtain ⟨q, hqA, hq_pos⟩ :=
    hA.exists_mem_open (isOpen_Ioi (a := (0 : ℝ))) ⟨1, Set.mem_Ioi.mpr zero_lt_one⟩
  change q ∈ (A : Set ℝ) at hqA; change (0 : ℝ) < q at hq_pos
  let _ := wapBaseMetricSpace.{u} hq_pos
  have hBase_dist : distSet WapBase.{u} ⊆ (A : Set ℝ) := fun r hr ↦ by
    obtain ⟨x, y, rfl⟩ := mem_distSet.mp hr
    change (if x = y then (0 : ℝ) else q) ∈ (A : Set ℝ); split_ifs <;> [exact A.zero_mem; exact hqA]
  obtain ⟨B, _, ⟨hB_fin, hB_iso, hB_dist⟩, φ, h_amalg⟩ :=
    hWAP WapBase.{u} ⟨inferInstance, wapBase_isIsoscelesFree.{u} hq_pos, hBase_dist⟩
  let p₀ : B := φ ⟨⟨0⟩⟩; let p₁ : B := φ ⟨⟨1⟩⟩
  have hp_dist : dist p₀ p₁ = q := by
    rw [φ.dist_eq]; change (if (⟨⟨0⟩⟩ : WapBase.{u}) = ⟨⟨1⟩⟩ then (0 : ℝ) else q) = q
    have h01 : (⟨⟨0⟩⟩ : WapBase.{u}) ≠ ⟨⟨1⟩⟩ := fun h ↦
      absurd (congrArg (fun u : WapBase.{u} ↦ u.val.down) h) (by decide)
    simp [h01]
  let _ : Fintype B := Fintype.ofFinite B; let M : ℝ := ∑ p : B × B, dist p.1 p.2
  have hM : ∀ a b : B, dist a b ≤ M := fun a b ↦
    Finset.single_le_sum (fun (p : B × B) _ ↦ (dist_nonneg : 0 ≤ dist p.1 p.2))
      (Finset.mem_univ (a, b))
  let S : Finset ℝ :=
    ((Finset.univ : Finset (B × B)).image (fun p ↦ |dist p.1 p₀ - dist p.2 p₁|)).filter (0 < ·)
  have hqS : q ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(p₀, p₀), Finset.mem_univ _, by
    rw [dist_self, zero_sub, abs_neg, abs_of_pos (hp_dist ▸ hq_pos), hp_dist]⟩, hq_pos⟩
  let δ : ℝ := S.min' ⟨q, hqS⟩
  have hδ_pos : 0 < δ := (Finset.mem_filter.mp (S.min'_mem ⟨q, hqS⟩)).2
  have hδ_le : ∀ a b : B, dist a p₀ ≠ dist b p₁ → δ ≤ |dist a p₀ - dist b p₁| := fun a b hab ↦
    Finset.min'_le S _ (Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨(a, b), Finset.mem_univ _, rfl⟩, abs_pos.mpr (sub_ne_zero.mpr hab)⟩)
  let ε : ℝ := min (1 / 2) (δ / 2); have hε_pos : 0 < ε := lt_min (by norm_num) (half_pos hδ_pos)
  obtain ⟨r₀, hr₀A, hr₀_gt⟩ :=
    hA.exists_mem_open (isOpen_Ioi (a := M + 1)) ⟨M + 2, Set.mem_Ioi.mpr (by linarith)⟩
  obtain ⟨r₁, hr₁A, hr₁_int⟩ := hA.exists_mem_open (isOpen_Ioo (a := r₀ - ε) (b := r₀))
    ⟨r₀ - ε / 2, Set.mem_Ioo.mpr ⟨by linarith, by linarith⟩⟩
  change r₀ ∈ (A : Set ℝ) at hr₀A; change M + 1 < r₀ at hr₀_gt
  change r₁ ∈ (A : Set ℝ) at hr₁A; rcases Set.mem_Ioo.mp hr₁_int with ⟨hr₁_lo, hr₁_hi⟩
  have hε_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε_lt_δ : ε < δ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ_pos)
  refine wap_contradiction_aux A hB_dist hq_pos hr₀A hr₁A hr₁_hi
    (fun a b ↦ by linarith [hM a b]) p₀ p₁ hp_dist
    (fun a b hab ↦ lt_of_lt_of_le (lt_trans (by linarith) hε_lt_δ) (hδ_le a b hab)) ?_
  intro X _ hX Y _ hY ψX ψY; obtain ⟨Z, _, hZ, πX, πY, hcomm⟩ := h_amalg X hX Y hY ψX ψY
  exact ⟨Z, inferInstance, hZ, πX, πY,
    DFunLike.congr_fun hcomm ⟨⟨0⟩⟩, DFunLike.congr_fun hcomm ⟨⟨1⟩⟩⟩

/-- The class of all finite isosceles-free metric spaces fails the weak amalgamation property. -/
theorem not_hasWAP_finite_isoscelesFree :
    ¬ HasWAP.{u} (fun (X : Type u) _ ↦ Finite X ∧ IsIsoscelesFree X) := fun hWAP ↦ by
  apply not_hasWAP_finite_isoscelesFree_sub_dense.{u} ⊤ dense_univ
  intro A _ ⟨hA_fin, hA_iso, _⟩
  obtain ⟨B, _, ⟨hB_fin, hB_iso⟩, φ, h_amalg⟩ := hWAP A ⟨hA_fin, hA_iso⟩
  refine ⟨B, inferInstance, ⟨hB_fin, hB_iso, Set.subset_univ _⟩, φ,
    fun X _ ⟨hX_fin, hX_iso, _⟩ Y _ ⟨hY_fin, hY_iso, _⟩ ψX ψY ↦ ?_⟩
  obtain ⟨Z, _, ⟨hZ_fin, hZ_iso⟩, πX, πY, hcomm⟩ :=
    h_amalg X ⟨hX_fin, hX_iso⟩ Y ⟨hY_fin, hY_iso⟩ ψX ψY
  exact ⟨Z, inferInstance, ⟨hZ_fin, hZ_iso, Set.subset_univ _⟩, πX, πY, hcomm⟩

section AmalgamationRemark

/-- In a $1$-homogeneous isosceles-free metric space $X$, any two distances
$p, q \in \mathrm{Dist}(X)$ uniquely determine a third distance $r \in \mathrm{Dist}(X)$
completing every triangle with two sides of lengths $p$ and $q$. -/
theorem existsUnique_third_dist_of_homogeneous_isoscelesFree {X : Type*} [MetricSpace X]
    [IsIsoscelesFree X] (h1 : IsHomogeneousOfDegree X 1) {p q : ℝ}
    (hp : p ∈ distSet X) (hq : q ∈ distSet X) :
    ∃! r : ℝ, r ∈ distSet X ∧ ∀ a b c : X, dist a b = p → dist a c = q → dist b c = r := by
  obtain ⟨x₀, _, _⟩ := mem_distSet.mp hp
  obtain ⟨b₀, hb₀⟩ := h1.surjective_distMap x₀ ⟨p, hp⟩
  obtain ⟨c₀, hc₀⟩ := h1.surjective_distMap x₀ ⟨q, hq⟩
  have hb₀' : dist x₀ b₀ = p := by rw [dist_comm x₀ b₀]; exact congrArg Subtype.val hb₀
  have hc₀' : dist x₀ c₀ = q := by rw [dist_comm x₀ c₀]; exact congrArg Subtype.val hc₀
  refine ⟨dist b₀ c₀, ⟨dist_mem_distSet b₀ c₀, fun a b c hab hac ↦ ?_⟩,
    fun r' ⟨_, hr'⟩ ↦ (hr' x₀ b₀ c₀ hb₀' hc₀').symm⟩
  obtain ⟨F, hF⟩ := isHomogeneousOfDegree_one_iff.mp h1 x₀ a
  have hFb : F b₀ = b :=
    IsIsoscelesFree.eq_of_dist_eq (x := a) (by rw [hab, ← hF, F.dist_eq, hb₀'])
  have hFc : F c₀ = c :=
    IsIsoscelesFree.eq_of_dist_eq (x := a) (by rw [hac, ← hF, F.dist_eq, hc₀'])
  rw [← hFb, ← hFc, F.dist_eq]

/-- When $p, q \in \mathrm{Dist}(X)$ are positive and distinct in a $1$-homogeneous isosceles-free
metric space $X$, the unique completing distance $r$ is positive and distinct from $p$ and $q$. -/
theorem third_dist_pos_ne_of_homogeneous_isoscelesFree {X : Type*} [MetricSpace X]
    [IsIsoscelesFree X] (h1 : IsHomogeneousOfDegree X 1) {p q : ℝ}
    (hp : p ∈ distSet X) (hq : q ∈ distSet X) (hp_pos : 0 < p) (hq_pos : 0 < q) (hpq : p ≠ q) :
    ∃! r : ℝ, r ∈ distSet X ∧ 0 < r ∧ r ≠ p ∧ r ≠ q ∧
      ∀ a b c : X, dist a b = p → dist a c = q → dist b c = r := by
  obtain ⟨r, ⟨hr_mem, hr_all⟩, hr_uniq⟩ :=
    existsUnique_third_dist_of_homogeneous_isoscelesFree h1 hp hq
  obtain ⟨x₀, _, _⟩ := mem_distSet.mp hp
  obtain ⟨b₀, hb₀⟩ := h1.surjective_distMap x₀ ⟨p, hp⟩
  obtain ⟨c₀, hc₀⟩ := h1.surjective_distMap x₀ ⟨q, hq⟩
  have hb₀' : dist x₀ b₀ = p := by rw [dist_comm x₀ b₀]; exact congrArg Subtype.val hb₀
  have hc₀' : dist x₀ c₀ = q := by rw [dist_comm x₀ c₀]; exact congrArg Subtype.val hc₀
  have hr_eq : dist b₀ c₀ = r := hr_all x₀ b₀ c₀ hb₀' hc₀'
  have hbc : b₀ ≠ c₀ := fun h ↦ hpq (by rw [← hb₀', ← hc₀', h])
  have hxb : x₀ ≠ b₀ := fun h ↦ hp_pos.ne' (by rw [← hb₀', h, dist_self])
  have hxc : x₀ ≠ c₀ := fun h ↦ hq_pos.ne' (by rw [← hc₀', h, dist_self])
  exact ⟨r, ⟨hr_mem, hr_eq ▸ dist_pos.mpr hbc,
    fun h ↦ hxc (IsIsoscelesFree.eq_of_dist_eq (x := b₀) (by rw [dist_comm b₀ x₀, hb₀', hr_eq, h])),
    fun h ↦ hxb (IsIsoscelesFree.eq_of_dist_eq (x := c₀)
      (by rw [dist_comm c₀ x₀, hc₀', dist_comm c₀ b₀, hr_eq, h])), hr_all⟩,
    fun r' ⟨hr'_mem, _, _, _, hr'_all⟩ ↦ hr_uniq r' ⟨hr'_mem, hr'_all⟩⟩

/-- In a $1$-homogeneous isosceles-free metric space $X$, any one-point extension of a copy of
$F$ is uniquely determined by the metric on $F$ and a single distance `dist (f a) x` for any
fixed $a \in F$. -/
theorem IsIsoscelesFree.one_point_extension_unique {X F : Type*} [MetricSpace X]
    [IsIsoscelesFree X] (h1 : IsHomogeneousOfDegree X 1) [PseudoMetricSpace F]
    (f g : IsometryEmbedding F X) (a : F) {x y : X} (hax : dist (f a) x = dist (g a) y) :
    ∀ b : F, dist (f b) x = dist (g b) y := fun b ↦ by
  obtain ⟨r, ⟨_, hr⟩, _⟩ := existsUnique_third_dist_of_homogeneous_isoscelesFree h1
    (dist_mem_distSet (f a) x) (dist_mem_distSet (f a) (f b))
  have h1x : dist x (f b) = r := hr (f a) x (f b) rfl rfl
  have h1y : dist y (g b) = r := hr (g a) y (g b) hax.symm (by rw [g.dist_eq, f.dist_eq])
  rw [dist_comm (f b) x, dist_comm (g b) y, h1x, h1y]

private structure SumAmalg (X Y : Type u) : Type u where toSum : X ⊕ Y

private instance (X Y : Type u) [Finite X] [Finite Y] : Finite (SumAmalg X Y) :=
  Finite.of_equiv (X ⊕ Y) ⟨SumAmalg.mk, SumAmalg.toSum, fun _ ↦ rfl, fun _ ↦ rfl⟩

private noncomputable def sumAmalgDist {X Y : Type u} [MetricSpace X] [MetricSpace Y]
    (c : X → Y → ℝ) : SumAmalg X Y → SumAmalg X Y → ℝ
  | ⟨Sum.inl x₁⟩, ⟨Sum.inl x₂⟩ => dist x₁ x₂
  | ⟨Sum.inr y₁⟩, ⟨Sum.inr y₂⟩ => dist y₁ y₂
  | ⟨Sum.inl x⟩, ⟨Sum.inr y⟩ => c x y
  | ⟨Sum.inr y⟩, ⟨Sum.inl x⟩ => c x y

@[instance_reducible]
private noncomputable def sumAmalgMetricSpace {X Y : Type u} [MetricSpace X] [MetricSpace Y]
    {c : X → Y → ℝ} {M : ℝ} (hM : 0 ≤ M) (hx_lt : ∀ x₁ x₂ : X, dist x₁ x₂ < M)
    (hy_lt : ∀ y₁ y₂ : Y, dist y₁ y₂ < M) (hc_gt : ∀ x y, M < c x y)
    (hc_x : ∀ x₁ x₂ y, c x₁ y ≤ dist x₁ x₂ + c x₂ y)
    (hc_y : ∀ x y₁ y₂, c x y₁ ≤ dist y₁ y₂ + c x y₂) : MetricSpace (SumAmalg X Y) where
  dist := sumAmalgDist c
  dist_self u := by rcases u with ⟨x | y⟩ <;> simp [sumAmalgDist]
  dist_comm u v := by
    rcases u with ⟨x | y⟩ <;> rcases v with ⟨x' | y'⟩ <;> simp [sumAmalgDist, dist_comm]
  dist_triangle u v w := by
    rcases u with ⟨x₁ | y₁⟩ <;> rcases v with ⟨x₂ | y₂⟩ <;> rcases w with ⟨x₃ | y₃⟩ <;>
      simp only [sumAmalgDist]
    · exact dist_triangle x₁ x₂ x₃
    · exact hc_x x₁ x₂ y₃
    · linarith [hx_lt x₁ x₃, hc_gt x₁ y₂, hc_gt x₃ y₂]
    · rw [add_comm (c x₁ y₂), dist_comm y₂ y₃]; exact hc_y x₁ y₃ y₂
    · rw [add_comm (c x₂ y₁), dist_comm x₂ x₃]; exact hc_x x₃ x₂ y₁
    · linarith [hy_lt y₁ y₃, hc_gt x₂ y₁, hc_gt x₂ y₃]
    · exact hc_y x₃ y₁ y₂
    · exact dist_triangle y₁ y₂ y₃
  eq_of_dist_eq_zero {u v} h := by
    rcases u with ⟨x₁ | y₁⟩ <;> rcases v with ⟨x₂ | y₂⟩ <;> simp only [sumAmalgDist] at h
    · exact congrArg SumAmalg.mk (congrArg Sum.inl (dist_eq_zero.mp h))
    · linarith [hc_gt x₁ y₂]
    · linarith [hc_gt x₂ y₁]
    · exact congrArg SumAmalg.mk (congrArg Sum.inr (dist_eq_zero.mp h))

private lemma hasJEP_sumAmalg {X Y : Type u} [MetricSpace X] [MetricSpace Y]
    [IsIsoscelesFree X] [IsIsoscelesFree Y] [Fintype X] [Fintype Y]
    {M s dmin : ℝ} (hM : 0 ≤ M) (hs : 0 < s) (hx_lt : ∀ x₁ x₂ : X, dist x₁ x₂ < M)
    (hy_lt : ∀ y₁ y₂ : Y, dist y₁ y₂ < M) (hx_min : ∀ x₁ x₂ : X, x₁ ≠ x₂ → dmin ≤ dist x₁ x₂)
    (hy_min : ∀ y₁ y₂ : Y, y₁ ≠ y₂ → dmin ≤ dist y₁ y₂)
    (hNs : ((Fintype.card (X × Y) : ℕ) : ℝ) * s < dmin) :
    ∃ (Z : Type u) (_ : MetricSpace Z) (_ : Finite Z ∧ IsIsoscelesFree Z),
      Nonempty (IsometryEmbedding X Z) ∧ Nonempty (IsometryEmbedding Y Z) := by
  let c : X → Y → ℝ := fun x y ↦ M + (((Fintype.equivFin (X × Y) (x, y)).val + 1 : ℕ) : ℝ) * s
  have hc_gt : ∀ x y, M < c x y := fun x y ↦ by
    dsimp only [c]
    have : (0 : ℝ) < (((Fintype.equivFin (X × Y) (x, y)).val + 1 : ℕ) : ℝ) * s := by positivity
    linarith
  have hc_sub : ∀ x₁ x₂ y₁ y₂, c x₁ y₁ - c x₂ y₂ < dmin := fun x₁ x₂ y₁ y₂ ↦ by
    dsimp only [c]
    have h1 : (((Fintype.equivFin (X × Y) (x₁, y₁)).val + 1 : ℕ) : ℝ) ≤ Fintype.card (X × Y) := by
      exact_mod_cast (Fintype.equivFin (X × Y) (x₁, y₁)).isLt
    have h2 : (1 : ℝ) ≤ (((Fintype.equivFin (X × Y) (x₂, y₂)).val + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_pos _
    nlinarith
  have hc_inj : Function.Injective (fun p : X × Y ↦ c p.1 p.2) := fun p q hpq ↦ by
    dsimp only [c] at hpq
    have hnat : (Fintype.equivFin (X × Y) p).val + 1 = (Fintype.equivFin (X × Y) q).val + 1 :=
      Nat.cast_injective (mul_right_cancel₀ hs.ne' (by linarith))
    exact (Fintype.equivFin (X × Y)).injective (Fin.ext (Nat.succ.inj hnat))
  let _ := sumAmalgMetricSpace hM hx_lt hy_lt hc_gt
    (fun x₁ x₂ y ↦ by
      by_cases h : x₁ = x₂
      · subst h; simp [dist_self]
      · linarith [hc_sub x₁ x₂ y y, hx_min x₁ x₂ h])
    (fun x y₁ y₂ ↦ by
      by_cases h : y₁ = y₂
      · subst h; simp [dist_self]
      · linarith [hc_sub x x y₁ y₂, hy_min y₁ y₂ h])
  have hZ_iso : IsIsoscelesFree (SumAmalg X Y) := ⟨fun {u v w} hd ↦ by
    change sumAmalgDist c u v = sumAmalgDist c u w at hd
    rcases u with ⟨x₁ | y₁⟩ <;> rcases v with ⟨x₂ | y₂⟩ <;> rcases w with ⟨x₃ | y₃⟩ <;>
      simp only [sumAmalgDist] at hd
    · exact congrArg SumAmalg.mk (congrArg Sum.inl (IsIsoscelesFree.eq_of_dist_eq hd))
    · linarith [hx_lt x₁ x₂, hc_gt x₁ y₃]
    · linarith [hx_lt x₁ x₃, hc_gt x₁ y₂]
    · exact congrArg SumAmalg.mk (congrArg Sum.inr
        (congrArg Prod.snd (hc_inj (a₁ := (x₁, y₂)) (a₂ := (x₁, y₃)) hd)))
    · exact congrArg SumAmalg.mk (congrArg Sum.inl
        (congrArg Prod.fst (hc_inj (a₁ := (x₂, y₁)) (a₂ := (x₃, y₁)) hd)))
    · linarith [hy_lt y₁ y₃, hc_gt x₂ y₁]
    · linarith [hy_lt y₁ y₂, hc_gt x₃ y₁]
    · exact congrArg SumAmalg.mk (congrArg Sum.inr (IsIsoscelesFree.eq_of_dist_eq hd))⟩
  exact ⟨SumAmalg X Y, inferInstance, ⟨inferInstance, hZ_iso⟩,
    ⟨⟨fun x ↦ ⟨Sum.inl x⟩, Isometry.of_dist_eq fun _ _ ↦ rfl⟩⟩,
    ⟨⟨fun y ↦ ⟨Sum.inr y⟩, Isometry.of_dist_eq fun _ _ ↦ rfl⟩⟩⟩

/-- The class of all finite isosceles-free metric spaces has the joint embedding property. -/
theorem hasJEP_finite_isoscelesFree :
    HasJEP.{u} (fun (X : Type u) _ ↦ Finite X ∧ IsIsoscelesFree X) := by
  classical
  intro X _ ⟨hX_fin, hX_iso⟩ Y _ ⟨hY_fin, hY_iso⟩
  let _ : Fintype X := Fintype.ofFinite X; let _ : Fintype Y := Fintype.ofFinite Y
  let M : ℝ := (∑ p : X × X, dist p.1 p.2) + (∑ q : Y × Y, dist q.1 q.2) + 1
  have hSX : 0 ≤ ∑ p : X × X, dist p.1 p.2 := Finset.sum_nonneg fun (p : X × X) _ ↦ dist_nonneg
  have hSY : 0 ≤ ∑ q : Y × Y, dist q.1 q.2 := Finset.sum_nonneg fun (q : Y × Y) _ ↦ dist_nonneg
  have hx_lt : ∀ x₁ x₂ : X, dist x₁ x₂ < M := fun x₁ x₂ ↦ by
    have h1 := Finset.single_le_sum (fun (p : X × X) _ ↦ (dist_nonneg : 0 ≤ dist p.1 p.2))
      (Finset.mem_univ (x₁, x₂))
    linarith
  have hy_lt : ∀ y₁ y₂ : Y, dist y₁ y₂ < M := fun y₁ y₂ ↦ by
    have h2 := Finset.single_le_sum (fun (q : Y × Y) _ ↦ (dist_nonneg : 0 ≤ dist q.1 q.2))
      (Finset.mem_univ (y₁, y₂))
    linarith
  let SX := ((Finset.univ : Finset (X × X)).image (fun p ↦ dist p.1 p.2)).filter (0 < ·)
  let SY := ((Finset.univ : Finset (Y × Y)).image (fun q ↦ dist q.1 q.2)).filter (0 < ·)
  let S : Finset ℝ := insert 1 (SX ∪ SY)
  let dmin : ℝ := S.min' (Finset.insert_nonempty 1 (SX ∪ SY))
  have hdmin_pos : 0 < dmin := by
    have hmem := S.min'_mem (Finset.insert_nonempty 1 (SX ∪ SY))
    simp only [S, Finset.mem_insert, Finset.mem_union, SX, SY, Finset.mem_filter,
      Finset.mem_image] at hmem
    rcases hmem with h1 | ⟨_, h⟩ | ⟨_, h⟩
    · change dmin = 1 at h1; linarith
    · exact h
    · exact h
  have hx_min : ∀ x₁ x₂ : X, x₁ ≠ x₂ → dmin ≤ dist x₁ x₂ := fun x₁ x₂ hne ↦ Finset.min'_le S _
    (by simp only [S, Finset.mem_insert, Finset.mem_union, SX, Finset.mem_filter, Finset.mem_image]
        exact Or.inr (Or.inl ⟨⟨(x₁, x₂), Finset.mem_univ _, rfl⟩, dist_pos.mpr hne⟩))
  have hy_min : ∀ y₁ y₂ : Y, y₁ ≠ y₂ → dmin ≤ dist y₁ y₂ := fun y₁ y₂ hne ↦ Finset.min'_le S _
    (by simp only [S, Finset.mem_insert, Finset.mem_union, SY, Finset.mem_filter, Finset.mem_image]
        exact Or.inr (Or.inr ⟨⟨(y₁, y₂), Finset.mem_univ _, rfl⟩, dist_pos.mpr hne⟩))
  let s : ℝ := dmin / ((Fintype.card (X × Y) : ℕ) + 1 : ℝ); have hs : 0 < s := by positivity
  have hNs : ((Fintype.card (X × Y) : ℕ) : ℝ) * s < dmin := by
    dsimp only [s]; have hdenom : (0 : ℝ) < (Fintype.card (X × Y) : ℝ) + 1 := by positivity
    rw [mul_div_assoc', div_lt_iff₀ hdenom]
    nlinarith [show (0 : ℝ) ≤ Fintype.card (X × Y) from Nat.cast_nonneg _]
  exact hasJEP_sumAmalg (by linarith) hs hx_lt hy_lt hx_min hy_min hNs

/-- The class of finite homogeneous isosceles-free metric spaces fails the joint embedding
property, witnessed by the four-point triangle spaces with side lengths `(1, 2, 3)` and
`(1, 2, 5/2)`. -/
theorem not_hasJEP_finite_homogeneous_isoscelesFree :
    ¬ HasJEP.{u}
      (fun (X : Type u) _ ↦ Finite X ∧ IsIsoscelesFree X ∧ IsHomogeneousOfDegree X 1) := by
  intro hJEP
  let _ := fourPointTriangleMetricSpace (a := (1 : ℝ)) (b := 2) (c := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let _ := fourPointTriangleMetricSpace (a := (1 : ℝ)) (b := 2) (c := (5 / 2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let e₁ : ULift.{u} (FourPointTriangleSpace 1 2 3) ≃ᵢ FourPointTriangleSpace 1 2 3 :=
    ⟨Equiv.ulift, Isometry.of_dist_eq fun _ _ ↦ rfl⟩
  let e₂ : ULift.{u} (FourPointTriangleSpace 1 2 (5 / 2)) ≃ᵢ FourPointTriangleSpace 1 2 (5 / 2) :=
    ⟨Equiv.ulift, Isometry.of_dist_eq fun _ _ ↦ rfl⟩
  obtain ⟨Z, _, ⟨_, hZ_iso, hZ_hom⟩, ⟨ι₁⟩, ⟨ι₂⟩⟩ :=
    hJEP (ULift.{u} (FourPointTriangleSpace 1 2 3))
      ⟨inferInstance,
        (isIsoscelesFree_congr e₁).mpr (FourPointTriangleSpace.isIsoscelesFree (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num)),
        (isHomogeneousOfDegree_congr e₁).mpr (FourPointTriangleSpace.isHomogeneousOfDegree_one
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))⟩
      (ULift.{u} (FourPointTriangleSpace 1 2 (5 / 2)))
      ⟨inferInstance,
        (isIsoscelesFree_congr e₂).mpr (FourPointTriangleSpace.isIsoscelesFree (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num)),
        (isHomogeneousOfDegree_congr e₂).mpr (FourPointTriangleSpace.isHomogeneousOfDegree_one
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))⟩
  have hd1_01 : dist (ι₁ ⟨⟨0⟩⟩) (ι₁ ⟨⟨1⟩⟩) = 1 := by rw [ι₁.dist_eq]; rfl
  have hd1_02 : dist (ι₁ ⟨⟨0⟩⟩) (ι₁ ⟨⟨2⟩⟩) = 2 := by rw [ι₁.dist_eq]; rfl
  have hd1_12 : dist (ι₁ ⟨⟨1⟩⟩) (ι₁ ⟨⟨2⟩⟩) = 3 := by rw [ι₁.dist_eq]; rfl
  have hd2_01 : dist (ι₂ ⟨⟨0⟩⟩) (ι₂ ⟨⟨1⟩⟩) = 1 := by rw [ι₂.dist_eq]; rfl
  have hd2_02 : dist (ι₂ ⟨⟨0⟩⟩) (ι₂ ⟨⟨2⟩⟩) = 2 := by rw [ι₂.dist_eq]; rfl
  have hd2_12 : dist (ι₂ ⟨⟨1⟩⟩) (ι₂ ⟨⟨2⟩⟩) = 5 / 2 := by rw [ι₂.dist_eq]; rfl
  obtain ⟨r, ⟨_, hr⟩, _⟩ := existsUnique_third_dist_of_homogeneous_isoscelesFree hZ_hom
    (hd1_01 ▸ dist_mem_distSet (ι₁ ⟨⟨0⟩⟩) (ι₁ ⟨⟨1⟩⟩))
    (hd1_02 ▸ dist_mem_distSet (ι₁ ⟨⟨0⟩⟩) (ι₁ ⟨⟨2⟩⟩))
  have hr₁ : (3 : ℝ) = r := hd1_12 ▸ hr (ι₁ ⟨⟨0⟩⟩) (ι₁ ⟨⟨1⟩⟩) (ι₁ ⟨⟨2⟩⟩) hd1_01 hd1_02
  have hr₂ : (5 / 2 : ℝ) = r := hd2_12 ▸ hr (ι₂ ⟨⟨0⟩⟩) (ι₂ ⟨⟨1⟩⟩) (ι₂ ⟨⟨2⟩⟩) hd2_01 hd2_02
  linarith

end AmalgamationRemark

end WAPAndJEP

end Papers.arxiv_2305_03163
