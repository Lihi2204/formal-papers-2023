/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soroosh Shafiee, Fatma Kılınç-Karzan,
   "Constrained Optimization of Rank-One Functions with Indicator Variables", arXiv:2303.18158
   (v2), https://arxiv.org/abs/2303.18158. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_18158.BinaryPolyhedra

import PaperLib.Combinatorics.Optimization.IncidenceMatrix
import Mathlib.Analysis.Convex.Join

/-!
# Sign-Constrained Lifted Binary Polyhedra (`arxiv-2303.18158`)

This module formalizes the sign-constrained lifted binary set $\Omega(\mathcal{Z})$ from
Soroosh Shafiee and Fatma Kılınç-Karzan (`sections/application.tex`
and `sections/appendix.tex`), together with the compiling
counterexample and sharp repaired theorem for `\label{lem:conv:Omega:0}` (the strong-hierarchy
$\Omega$ polyhedra and $d = 1$ counterexample are formalized in
`Papers.arxiv_2303_18158.StrongHierarchyOmegaPolyhedra`).

## Main declarations

- `Papers.arxiv_2303_18158.omegaSet`, `Papers.arxiv_2303_18158.omegaSet_def`,
  `Papers.arxiv_2303_18158.mem_omegaSet_iff`,
  `Papers.arxiv_2303_18158.convexHull_omegaSet_cardinalityBinarySet`: sign-constrained lifted
  binary set $\Omega$ and its ideal relaxation under cardinality constraints.
- `Papers.arxiv_2303_18158.erratum_lemmaA2_zero_notMem`,
  `Papers.arxiv_2303_18158.convexHull_omegaSet_of_sdiff_zero_repr`: counterexample showing
  $0 \in \mathcal{Z}$ is essential and Fourier–Motzkin projected convex hull of
  $\Omega(\mathcal{Z})$.
- `Papers.arxiv_2303_18158.convexHull_omegaSet_weakHierarchyBinarySet`: ideal convex-hull
  description of $\Omega$ under weak hierarchy.
- `Papers.arxiv_2303_18158.convexHull_omegaSet_lifted_general`,
  `Papers.arxiv_2303_18158.convexHull_omegaSet_lifted`: extended convex-hull representation of
  $\Omega(\mathcal{Z})$ via scaled coordinate slices.

## Source correspondence

- `sections/application.tex` `\label{thm:nonnegative}` (l. 441),
  `\label{conv:Omega:cardinality}` (ll. 667–673), and `sections/appendix.tex` (ll. 193–205):
  `Papers.arxiv_2303_18158.omegaSet`,
  `Papers.arxiv_2303_18158.convexHull_omegaSet_cardinalityBinarySet`.
- `sections/appendix.tex` `\label{lem:conv:Omega}` (`\label{lem:conv:Omega:0}` and
  `\label{lem:conv:Omega:O_i}`, ll. 210–269):
  `Papers.arxiv_2303_18158.erratum_lemmaA2_zero_notMem`,
  `Papers.arxiv_2303_18158.convexHull_omegaSet_of_sdiff_zero_repr`,
  `Papers.arxiv_2303_18158.convexHull_omegaSet_lifted_general`,
  `Papers.arxiv_2303_18158.convexHull_omegaSet_lifted`.
- `sections/application.tex` `\label{conv:Omega:weak:hierarchy}` (ll. 678–690) and
  `sections/appendix.tex` (ll. 273–289):
  `Papers.arxiv_2303_18158.convexHull_omegaSet_weakHierarchyBinarySet`.

## Formalization Notes

1. `sections/appendix.tex` Lemma A.2(i) (`\label{lem:conv:Omega:0}`, ll. 220, 239): writing
   $\Omega = \{0\} \cup (\Omega \setminus \{0\})$ requires $0 \in \mathcal{Z}$ (which is not
   implied by Assumption 5, e.g. $\mathcal{Z} = \{\mathbf{1}\}$) and
   $\Omega \setminus \{0\} \neq \emptyset$ (`erratum_lemmaA2_zero_notMem`; repaired in
   `convexHull_omegaSet_of_sdiff_zero_repr`).
-/

public section

namespace Papers.arxiv_2303_18158

open scoped Matrix Pointwise

section PrivateHelpers

private lemma convexHull_prodSum_binary_le_eq {m α β : Type*} [Finite m] [Fintype α] [Fintype β]
    {A : Matrix m (α ⊕ β) ℤ} (hA : A.IsTotallyUnimodular) (b : m → ℤ)
    (S : Set ((α → ℝ) × (β → ℝ))) (Q : (α → ℝ) → (β → ℝ) → Prop)
    (hS : ∀ w z, (w, z) ∈ S ↔ (∀ i, w i = 0 ∨ w i = 1) ∧ (∀ j, z j = 0 ∨ z j = 1) ∧ Q w z)
    (hmul : ∀ w z,
      A.map (Int.cast : ℤ → ℝ) *ᵥ Sum.elim w z ≤ (fun r ↦ (b r : ℝ)) ↔ Q w z) :
    convexHull ℝ S =
      {q : (α → ℝ) × (β → ℝ) | (∀ i, 0 ≤ q.1 i ∧ q.1 i ≤ 1) ∧
        (∀ j, 0 ≤ q.2 j ∧ q.2 j ≤ 1) ∧ Q q.1 q.2} := by
  let f : (α → ℝ) × (β → ℝ) →ₗ[ℝ] (α ⊕ β → ℝ) :=
    { toFun := fun q ↦ Sum.elim q.1 q.2
      map_add' := fun _ _ ↦ by ext (_ | _) <;> rfl
      map_smul' := fun _ _ ↦ by ext (_ | _) <;> rfl }
  have hinj : Function.Injective f := fun p q hpq ↦
    Prod.ext (funext fun i ↦ congrFun hpq (Sum.inl i))
      (funext fun j ↦ congrFun hpq (Sum.inr j))
  apply Set.image_injective.mpr hinj
  rw [f.image_convexHull]
  have himg : f '' S = {x : α ⊕ β → ℝ | (∀ k, x k = 0 ∨ x k = 1) ∧
      A.map (Int.cast : ℤ → ℝ) *ᵥ x ≤ fun r ↦ (b r : ℝ)} := by
    ext x
    have hx : Sum.elim (fun i ↦ x (Sum.inl i)) (fun j ↦ x (Sum.inr j)) = x := by
      ext (_ | _) <;> rfl
    simp only [Set.mem_image, Set.mem_ofPred_eq, Sum.forall]
    refine ⟨?_, fun ⟨⟨ha, hb'⟩, hAx⟩ ↦
      ⟨(fun i ↦ x (Sum.inl i), fun j ↦ x (Sum.inr j)),
        (hS _ _).mpr ⟨ha, hb', (hmul _ _).mp (hx.symm ▸ hAx)⟩, hx⟩⟩
    rintro ⟨⟨w, z⟩, hwz, rfl⟩
    obtain ⟨hw, hz, hQ⟩ := (hS w z).mp hwz
    exact ⟨⟨hw, hz⟩, (hmul w z).mpr hQ⟩
  rw [himg, convexHull_binary_le_eq_of_isTotallyUnimodular hA b]
  ext x
  have hx : Sum.elim (fun i ↦ x (Sum.inl i)) (fun j ↦ x (Sum.inr j)) = x := by
    ext (_ | _) <;> rfl
  simp only [Set.mem_ofPred_eq, Set.mem_image, Sum.forall]
  refine ⟨fun ⟨⟨ha, hb'⟩, hAx⟩ ↦
    ⟨(fun i ↦ x (Sum.inl i), fun j ↦ x (Sum.inr j)),
      ⟨ha, hb', (hmul _ _).mp (hx.symm ▸ hAx)⟩, hx⟩, ?_⟩
  rintro ⟨⟨w, z⟩, ⟨hw, hz, hQ⟩, rfl⟩
  exact ⟨⟨hw, hz⟩, (hmul w z).mpr hQ⟩

private lemma smul_convex_mem_cone {E : Type*} [AddCommGroup E] [Module ℝ E]
    {C : Set E} (hC : Convex ℝ C) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) {x₁ x₂ : E}
    (hx₁ : (t₁ = 0 → x₁ = 0) ∧ (0 < t₁ → x₁ ∈ t₁ • C))
    (hx₂ : (t₂ = 0 → x₂ = 0) ∧ (0 < t₂ → x₂ ∈ t₂ • C)) :
    (t₁ + t₂ = 0 → x₁ + x₂ = 0) ∧ (0 < t₁ + t₂ → x₁ + x₂ ∈ (t₁ + t₂) • C) := by
  refine ⟨fun h0 ↦ by rw [hx₁.1 (by linarith), hx₂.1 (by linarith), add_zero], fun hpos ↦ ?_⟩
  rcases eq_or_lt_of_le ht₁ with rfl | ht₁_pos
  · rw [zero_add] at hpos; rw [hx₁.1 rfl, zero_add, zero_add]; exact hx₂.2 hpos
  · rcases eq_or_lt_of_le ht₂ with rfl | ht₂_pos
    · rw [hx₂.1 rfl, add_zero, add_zero]; exact hx₁.2 ht₁_pos
    · obtain ⟨y₁, hy₁, rfl⟩ := hx₁.2 ht₁_pos
      obtain ⟨y₂, hy₂, rfl⟩ := hx₂.2 ht₂_pos
      refine ⟨(t₁ / (t₁ + t₂)) • y₁ + (t₂ / (t₁ + t₂)) • y₂,
        hC hy₁ hy₂ (by positivity) (by positivity) (by field_simp), ?_⟩
      dsimp only
      rw [smul_add, smul_smul, smul_smul, show (t₁ + t₂) * (t₁ / (t₁ + t₂)) = t₁ by field_simp,
        show (t₁ + t₂) * (t₂ / (t₁ + t₂)) = t₂ by field_simp]

private lemma smul_cone_scale {E : Type*} [AddCommGroup E] [Module ℝ E]
    {C : Set E} {c s : ℝ} {x : E} (hc : 0 ≤ c)
    (h0x : s = 0 → x = 0) (hposx : 0 < s → x ∈ s • C) :
    (c * s = 0 → c • x = 0) ∧ (0 < c * s → c • x ∈ (c * s) • C) := by
  refine ⟨fun hcs ↦ ?_, fun hcs ↦ ?_⟩
  · rcases mul_eq_zero.mp hcs with rfl | hs0 <;> [simp; simp [h0x hs0]]
  · have hs_pos : 0 < s := pos_of_mul_pos_right hcs hc
    obtain ⟨y, hy, hy_eq⟩ := hposx hs_pos
    refine ⟨y, hy, ?_⟩
    change (c * s) • y = c • x
    rw [← hy_eq, mul_smul]

end PrivateHelpers

/-! ### Sign-Constrained Lifted Binary Set $\Omega$ -/

/-- The sign-constrained lifted binary set
$\Omega(\mathcal{Z}) = \{(w, z) \in \{0, 1\}^\iota \times \mathcal{Z} :
\sum_i w_i \le 1 \wedge w \le z\}$. -/
def omegaSet {ι : Type*} [Fintype ι] (Z : Set (ι → ℝ)) : Set ((ι → ℝ) × (ι → ℝ)) :=
  {q | (∀ i, q.1 i = 0 ∨ q.1 i = 1) ∧ q.2 ∈ Z ∧ ∑ i, q.1 i ≤ 1 ∧ q.1 ≤ q.2}

/-- Definitional equality for `omegaSet`. -/
lemma omegaSet_def {ι : Type*} [Fintype ι] (Z : Set (ι → ℝ)) :
    omegaSet Z =
      {q | (∀ i, q.1 i = 0 ∨ q.1 i = 1) ∧ q.2 ∈ Z ∧ ∑ i, q.1 i ≤ 1 ∧ q.1 ≤ q.2} := by
  rfl

/-- Membership characterization for `omegaSet`. -/
@[simp, grind =]
lemma mem_omegaSet_iff {ι : Type*} [Fintype ι] {Z : Set (ι → ℝ)}
    {q : (ι → ℝ) × (ι → ℝ)} :
    q ∈ omegaSet Z ↔
      (∀ i, q.1 i = 0 ∨ q.1 i = 1) ∧ q.2 ∈ Z ∧ ∑ i, q.1 i ≤ 1 ∧ q.1 ≤ q.2 := by
  exact Iff.rfl

private lemma isTotallyUnimodular_omegaCard {ι : Type*} [DecidableEq ι] :
    let As : Matrix (Unit ⊕ ι ⊕ Unit) (ι ⊕ ι) SignType := Matrix.of fun r c ↦
      match r, c with
      | Sum.inl (), Sum.inl _ => 1
      | Sum.inl (), Sum.inr _ => 0
      | Sum.inr (Sum.inl k), Sum.inl i => if i = k then 1 else 0
      | Sum.inr (Sum.inl k), Sum.inr i => if i = k then -1 else 0
      | Sum.inr (Sum.inr ()), Sum.inl _ => 0
      | Sum.inr (Sum.inr ()), Sum.inr _ => 1
    (As.map SignType.cast : Matrix (Unit ⊕ ι ⊕ Unit) (ι ⊕ ι) ℤ).IsTotallyUnimodular := by
  intro As
  let A : Matrix (Unit ⊕ ι ⊕ Unit) (ι ⊕ ι) ℤ := As.map SignType.cast
  change A.IsTotallyUnimodular
  have hcol (c : ι ⊕ ι) (r : Unit ⊕ ι ⊕ Unit) (hr : A r c ≠ 0) :
      match c with
      | Sum.inl i => r = Sum.inl () ∨ r = Sum.inr (Sum.inl i)
      | Sum.inr i => r = Sum.inr (Sum.inl i) ∨ r = Sum.inr (Sum.inr ()) := by
    cases c with
    | inl i =>
      rcases r with ⟨⟨⟩⟩ | (k | ⟨⟨⟩⟩)
      · exact .inl rfl
      · by_cases hik : i = k
        · exact .inr (by subst hik; rfl)
        · simp [A, As, hik] at hr
      · simp [A, As] at hr
    | inr i =>
      rcases r with ⟨⟨⟩⟩ | (k | ⟨⟨⟩⟩)
      · simp [A, As] at hr
      · by_cases hik : i = k
        · exact .inl (by subst hik; rfl)
        · simp [A, As, hik] at hr
      · exact .inr rfl
  refine Matrix.isTotallyUnimodular_of_row_bipartition (fun r c ↦ ⟨As r c, rfl⟩)
    (fun c r₁ r₂ r₃ h1 h2 h3 ↦ ?_) ({Sum.inl ()} : Set (Unit ⊕ ι ⊕ Unit))
    (fun c r₁ r₂ hne hnz heq ↦ ?_) (fun c r₁ r₂ hne hnz hopp ↦ ?_)
  · cases c with
    | inl i =>
      rcases hcol (Sum.inl i) r₁ h1 with h1' | h1' <;>
        rcases hcol (Sum.inl i) r₂ h2 with h2' | h2' <;>
        rcases hcol (Sum.inl i) r₃ h3 with h3' | h3' <;>
        simp [h1', h2', h3']
    | inr i =>
      rcases hcol (Sum.inr i) r₁ h1 with h1' | h1' <;>
        rcases hcol (Sum.inr i) r₂ h2 with h2' | h2' <;>
        rcases hcol (Sum.inr i) r₃ h3 with h3' | h3' <;>
        simp [h1', h2', h3']
  · have hnz2 : A r₂ c ≠ 0 := fun h ↦ hnz (heq.trans h)
    cases c with
    | inl i =>
      rcases hcol (Sum.inl i) r₁ hnz with rfl | rfl <;>
        rcases hcol (Sum.inl i) r₂ hnz2 with rfl | rfl <;>
        simp at hne ⊢
    | inr i =>
      rcases hcol (Sum.inr i) r₁ hnz with rfl | rfl <;>
        rcases hcol (Sum.inr i) r₂ hnz2 with rfl | rfl
      · exact absurd rfl hne
      · simp [A, As] at heq
      · simp [A, As] at heq
      · exact absurd rfl hne
  · have hnz2 : A r₂ c ≠ 0 := fun h ↦ hnz (by rw [hopp, h, neg_zero])
    cases c with
    | inl i =>
      rcases hcol (Sum.inl i) r₁ hnz with rfl | rfl <;>
        rcases hcol (Sum.inl i) r₂ hnz2 with rfl | rfl
      · exact absurd rfl hne
      · simp [A, As] at hopp
      · simp [A, As] at hopp
      · exact absurd rfl hne
    | inr i =>
      rcases hcol (Sum.inr i) r₁ hnz with rfl | rfl <;>
        rcases hcol (Sum.inr i) r₂ hnz2 with rfl | rfl <;>
        simp at hne ⊢

/-- For any finite index type $\iota$ and integer cardinality bound $\kappa \in \mathbb{Z}$,
the convex hull of $\Omega(\{z \in \{0, 1\}^\iota : \sum_i z_i \le \kappa\})$ coincides with
its continuous relaxation on $[0, 1]^\iota \times [0, 1]^\iota$. -/
theorem convexHull_omegaSet_cardinalityBinarySet (ι : Type*) [Fintype ι] (κ : ℤ) :
    convexHull ℝ (omegaSet (cardinalityBinarySet ι (κ : ℝ))) =
      {q : (ι → ℝ) × (ι → ℝ) | (∀ i, 0 ≤ q.1 i ∧ q.1 i ≤ 1) ∧
        (∀ i, 0 ≤ q.2 i ∧ q.2 i ≤ 1) ∧
        ∑ i, q.1 i ≤ 1 ∧ q.1 ≤ q.2 ∧ ∑ i, q.2 i ≤ (κ : ℝ)} := by
  classical
  let As : Matrix (Unit ⊕ ι ⊕ Unit) (ι ⊕ ι) SignType := Matrix.of fun r c ↦
    match r, c with
    | Sum.inl (), Sum.inl _ => 1
    | Sum.inl (), Sum.inr _ => 0
    | Sum.inr (Sum.inl k), Sum.inl i => if i = k then 1 else 0
    | Sum.inr (Sum.inl k), Sum.inr i => if i = k then -1 else 0
    | Sum.inr (Sum.inr ()), Sum.inl _ => 0
    | Sum.inr (Sum.inr ()), Sum.inr _ => 1
  let A : Matrix (Unit ⊕ ι ⊕ Unit) (ι ⊕ ι) ℤ := As.map SignType.cast
  let b : Unit ⊕ ι ⊕ Unit → ℤ := fun r ↦
    match r with
    | Sum.inl () => 1
    | Sum.inr (Sum.inl _) => 0
    | Sum.inr (Sum.inr ()) => κ
  have hA : A.IsTotallyUnimodular := isTotallyUnimodular_omegaCard
  refine convexHull_prodSum_binary_le_eq hA b _
    (fun w z ↦ ∑ i, w i ≤ 1 ∧ w ≤ z ∧ ∑ i, z i ≤ (κ : ℝ)) (fun w z ↦ ?_) (fun w z ↦ ?_)
  · simp only [mem_omegaSet_iff, mem_cardinalityBinarySet_iff]; tauto
  · simp only [Pi.le_def, Sum.forall, Unique.forall_iff, A, As, b, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Matrix.map_apply, Matrix.of_apply, SignType.coe_one, SignType.coe_zero,
      Int.cast_one, Int.cast_zero, Sum.elim_inl, Sum.elim_inr, one_mul, zero_mul,
      Finset.sum_const_zero, add_zero, zero_add]
    refine ⟨fun ⟨hw1, hwz, hzκ⟩ ↦ ⟨hw1, fun k ↦ ?_, hzκ⟩,
      fun ⟨hw1, hwz, hzκ⟩ ↦ ⟨hw1, fun k ↦ ?_, hzκ⟩⟩
    · have hk := hwz k
      simp only [apply_ite SignType.cast, apply_ite (Int.cast : ℤ → ℝ), SignType.coe_one,
        SignType.coe_zero, SignType.coe_neg, Int.cast_one, Int.cast_zero, Int.cast_neg, ite_mul,
        one_mul, zero_mul, neg_mul, Finset.sum_ite_eq' Finset.univ k, Finset.mem_univ,
        ↓reduceIte] at hk
      linarith
    · simp only [apply_ite SignType.cast, apply_ite (Int.cast : ℤ → ℝ), SignType.coe_one,
        SignType.coe_zero, SignType.coe_neg, Int.cast_one, Int.cast_zero, Int.cast_neg, ite_mul,
        one_mul, zero_mul, neg_mul, Finset.sum_ite_eq' Finset.univ k, Finset.mem_univ,
        ↓reduceIte]
      linarith [hwz k]

/-- Counterexample on $\mathcal{Z} = \{(1, 1)\} \subseteq \{0, 1\}^2$ (satisfying pairwise
co-occurrence $\forall i, j,\, \exists z \in \mathcal{Z},\, z_i = z_j = 1$, yet $0 \notin
\mathcal{Z}$) showing that $(0, 0)$ satisfies the projected inequalities for
$\mathrm{conv}(\Omega(\mathcal{Z}) \setminus \{0\})$ while $(0, 0) \notin
\mathrm{conv}(\Omega(\mathcal{Z}))$. -/
theorem erratum_lemmaA2_zero_notMem :
    let Z : Set (Fin 2 → ℝ) := {1}
    let F0 : Matrix (Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
      Matrix.of fun r c ↦ if c = Sum.inl r then 1 else 0
    let fPos : Fin 2 → Fin 2 ⊕ Fin 2 → ℝ :=
      fun k c ↦ if c = Sum.inr k then 1 else 0
    let fNeg : Unit ⊕ Fin 2 → Fin 2 ⊕ Fin 2 → ℝ := fun l c ↦
      match l, c with
      | Sum.inl (), Sum.inl _ => 1
      | Sum.inl (), Sum.inr _ => 0
      | Sum.inr _, Sum.inl _ => 0
      | Sum.inr i, Sum.inr j => if j = i then 1 else 0
    (∀ i j : Fin 2, ∃ z ∈ Z, z i = 1 ∧ z j = 1) ∧
      (omegaSet Z \ {0}).Nonempty ∧
      convexHull ℝ (omegaSet Z \ {0}) =
        {q : (Fin 2 → ℝ) × (Fin 2 → ℝ) | 0 ≤ F0 *ᵥ Sum.elim q.1 q.2 ∧
          (∀ k : Fin 2, 1 ≤ Sum.elim q.1 q.2 ⬝ᵥ fPos k) ∧
          ∀ l : Unit ⊕ Fin 2, Sum.elim q.1 q.2 ⬝ᵥ fNeg l ≤ 1} ∧
      (let q : (Fin 2 → ℝ) × (Fin 2 → ℝ) := (0, 0)
       0 ≤ F0 *ᵥ Sum.elim q.1 q.2 ∧
         (∀ k : Fin 2, 0 ≤ Sum.elim q.1 q.2 ⬝ᵥ fPos k) ∧
         (∀ l : Unit ⊕ Fin 2, Sum.elim q.1 q.2 ⬝ᵥ fNeg l ≤ 1) ∧
         (∀ k : Fin 2, ∀ l : Unit ⊕ Fin 2,
           Sum.elim q.1 q.2 ⬝ᵥ fNeg l ≤ Sum.elim q.1 q.2 ⬝ᵥ fPos k) ∧
         q ∉ convexHull ℝ (omegaSet Z)) := by
  intro Z F0 fPos fNeg
  have hdiff_eq : omegaSet Z \ {0} =
      ({w : Fin 2 → ℝ | (∀ i, w i = 0 ∨ w i = 1) ∧ ∑ i, w i ≤ 1}) ×ˢ {(1 : Fin 2 → ℝ)} := by
    ext ⟨w, z⟩
    simp only [Set.mem_sdiff, mem_omegaSet_iff, Z, Set.mem_singleton_iff, Set.mem_prod,
      Set.mem_ofPred_eq, Pi.le_def]
    refine ⟨fun ⟨⟨hw, hz, hsum, _⟩, _⟩ ↦ ⟨⟨hw, hsum⟩, hz⟩,
      fun ⟨⟨hw, hsum⟩, hz⟩ ↦ ⟨⟨hw, hz, hsum, fun i ↦ ?_⟩, fun h0 ↦ ?_⟩⟩
    · rw [hz]; rcases hw i with h | h <;> simp [h]
    · have h := congrFun (congrArg Prod.snd h0) 0; rw [hz] at h; norm_num at h
  have hS_conv : convexHull ℝ {w : Fin 2 → ℝ | (∀ i, w i = 0 ∨ w i = 1) ∧ ∑ i, w i ≤ 1} =
      {w : Fin 2 → ℝ | (∀ i, 0 ≤ w i ∧ w i ≤ 1) ∧ ∑ i, w i ≤ 1} := by
    let A : Matrix Unit (Fin 2) ℤ := Matrix.of fun _ _ ↦ 1
    have hA : A.IsTotallyUnimodular :=
      Matrix.isTotallyUnimodular_of_col_signed (fun _ _ ↦ ⟨1, rfl⟩)
        (fun _ r₁ r₂ _ _ ↦ Subsingleton.elim r₁ r₂)
        (fun _ r₁ r₂ _ _ ↦ Subsingleton.elim r₁ r₂)
    have hset : {w : Fin 2 → ℝ | (∀ i, w i = 0 ∨ w i = 1) ∧ ∑ i, w i ≤ 1} =
        {w : Fin 2 → ℝ | (∀ i, w i = 0 ∨ w i = 1) ∧
          A.map (Int.cast : ℤ → ℝ) *ᵥ w ≤ fun _ ↦ ((1 : ℤ) : ℝ)} := by
      ext w
      simp only [Set.mem_ofPred_eq, Pi.le_def, Unique.forall_iff, A, Matrix.mulVec, dotProduct,
        Matrix.map_apply, Matrix.of_apply, Int.cast_one, one_mul, Fin.sum_univ_two]
    rw [hset, convexHull_binary_le_eq_of_isTotallyUnimodular hA (fun _ ↦ 1)]
    ext w
    simp only [Set.mem_ofPred_eq, Pi.le_def, Unique.forall_iff, A, Matrix.mulVec, dotProduct,
      Matrix.map_apply, Matrix.of_apply, Int.cast_one, one_mul, Fin.sum_univ_two]
  refine ⟨fun _ _ ↦ ⟨1, rfl, rfl, rfl⟩,
    ⟨(0, 1), by rw [hdiff_eq]; exact ⟨⟨fun _ ↦ .inl rfl, by simp⟩, rfl⟩⟩, ?_,
    fun _ ↦ by simp [F0], fun _ ↦ by simp [fPos], fun l ↦ ?_, fun _ _ ↦ by simp [fPos, fNeg], ?_⟩
  · rw [hdiff_eq, convexHull_prod, hS_conv, convexHull_singleton]
    ext ⟨w, z⟩
    simp only [Set.mem_prod, Set.mem_ofPred_eq, Set.mem_singleton_iff, Pi.le_def,
      Fin.forall_fin_two, Sum.forall, Unique.forall_iff, F0, fPos, fNeg, Matrix.mulVec,
      dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.of_apply, Sum.inl.injEq,
      Sum.inr.injEq, reduceCtorEq, Fin.isValue, ↓reduceIte, Fin.reduceEq, Pi.zero_apply,
      Sum.elim_inl, Sum.elim_inr, one_mul, zero_mul, mul_one, mul_zero, add_zero, zero_add]
    refine ⟨fun ⟨⟨hw01, hsum⟩, hz⟩ ↦ ?_,
      fun ⟨⟨hw00, hw10⟩, ⟨hz01, hz11⟩, hsum, hz0_le, hz1_le⟩ ↦ ?_⟩
    · subst hz
      exact ⟨⟨hw01.1.1, hw01.2.1⟩, ⟨le_rfl, le_rfl⟩, hsum, le_rfl, le_rfl⟩
    · refine ⟨⟨⟨⟨hw00, by linarith⟩, ⟨hw10, by linarith⟩⟩, hsum⟩, ?_⟩
      ext i; fin_cases i <;> [exact le_antisymm hz0_le hz01; exact le_antisymm hz1_le hz11]
  · rcases l with ⟨⟨⟩⟩ | i <;> simp [fNeg]
  · intro hmem
    have hsub : convexHull ℝ (omegaSet Z) ⊆
        {q : (Fin 2 → ℝ) × (Fin 2 → ℝ) | q.2 0 = 1} := by
      refine convexHull_min (fun q hq ↦ ?_) ?_
      · have hq2 : q.2 = 1 := hq.2.1; simp [hq2]
      · rintro q₁ hq₁ q₂ hq₂ a b _ _ hab
        change a * q₁.2 0 + b * q₂.2 0 = 1
        dsimp at hq₁ hq₂
        rw [hq₁, hq₂]; linarith
    have h01 : (0 : ℝ) = 1 := hsub hmem
    norm_num at h01

/-- Exact Fourier–Motzkin projected characterization of $\mathrm{conv}(\Omega(\mathcal{Z}))$ from
a linear inequality description of $\mathrm{conv}(\Omega(\mathcal{Z}) \setminus \{0\})$ when
$\mathcal{Z} \subseteq \{0, 1\}^\iota$, $0 \in \mathcal{Z}$, and
$\Omega(\mathcal{Z}) \setminus \{0\}$ is nonempty. -/
theorem convexHull_omegaSet_of_sdiff_zero_repr {ι M_idx K_idx L_idx : Type*}
    [Fintype ι] [Finite L_idx]
    {Z : Set (ι → ℝ)} (hZ : Z ⊆ {z | ∀ i, z i = 0 ∨ z i = 1})
    (h0 : (0 : ι → ℝ) ∈ Z) (hne : (omegaSet Z \ {0}).Nonempty)
    {F0 : Matrix M_idx (ι ⊕ ι) ℝ}
    {fPos : K_idx → ι ⊕ ι → ℝ} {fNeg : L_idx → ι ⊕ ι → ℝ}
    (hrepr : convexHull ℝ (omegaSet Z \ {0}) =
      {q : (ι → ℝ) × (ι → ℝ) | 0 ≤ F0 *ᵥ Sum.elim q.1 q.2 ∧
        (∀ k, 1 ≤ Sum.elim q.1 q.2 ⬝ᵥ fPos k) ∧
        ∀ l, Sum.elim q.1 q.2 ⬝ᵥ fNeg l ≤ 1}) :
    convexHull ℝ (omegaSet Z) =
      {q : (ι → ℝ) × (ι → ℝ) | 0 ≤ F0 *ᵥ Sum.elim q.1 q.2 ∧
        (∀ k, 0 ≤ Sum.elim q.1 q.2 ⬝ᵥ fPos k) ∧
        (∀ l, Sum.elim q.1 q.2 ⬝ᵥ fNeg l ≤ 1) ∧
        ∀ k l, Sum.elim q.1 q.2 ⬝ᵥ fNeg l ≤ Sum.elim q.1 q.2 ⬝ᵥ fPos k} := by
  have h0_mem : (0 : (ι → ℝ) × (ι → ℝ)) ∈ omegaSet Z :=
    ⟨fun _ ↦ .inl rfl, h0, by simp, le_rfl⟩
  have hins : omegaSet Z = insert 0 (omegaSet Z \ {0}) :=
    (Set.insert_sdiff_self_of_mem h0_mem).symm
  let f : (ι → ℝ) × (ι → ℝ) →ₗ[ℝ] (ι ⊕ ι → ℝ) :=
    { toFun := fun q ↦ Sum.elim q.1 q.2
      map_add' := fun _ _ ↦ by ext (_ | _) <;> rfl
      map_smul' := fun _ _ ↦ by ext (_ | _) <;> rfl }
  let S : Set (ι ⊕ ι → ℝ) := f '' omegaSet Z
  have hS_bin : S ⊆ {x | ∀ c, x c = 0 ∨ x c = 1} := by
    rintro _ ⟨q, hq, rfl⟩ (i | i)
    · exact hq.1 i
    · exact hZ hq.2.1 i
  have hS_diff : S \ {0} = f '' (omegaSet Z \ {0}) := by
    ext x
    simp only [S, Set.mem_sdiff, Set.mem_image, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨q, hq, rfl⟩, hne0⟩
      refine ⟨q, ⟨hq, fun hq0 ↦ hne0 ?_⟩, rfl⟩
      subst hq0; ext (_ | _) <;> rfl
    · rintro ⟨q, ⟨hq, hqne⟩, rfl⟩
      refine ⟨⟨q, hq, rfl⟩, fun hx0 ↦ hqne ?_⟩
      exact Prod.ext (funext fun i ↦ congrFun hx0 (Sum.inl i))
        (funext fun i ↦ congrFun hx0 (Sum.inr i))
  have hS_ne : (S \ {0}).Nonempty := by
    rw [hS_diff]; exact hne.image f
  have hS_repr : convexHull ℝ (S \ {0}) =
      {x | 0 ≤ F0 *ᵥ x ∧ (∀ k, 1 ≤ x ⬝ᵥ fPos k) ∧ ∀ l, x ⬝ᵥ fNeg l ≤ 1} := by
    rw [hS_diff, ← f.image_convexHull, hrepr]
    ext x
    have hx : Sum.elim (fun i ↦ x (Sum.inl i)) (fun i ↦ x (Sum.inr i)) = x := by
      ext (_ | _) <;> rfl
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    refine ⟨fun ⟨q, hq, heq⟩ ↦ heq ▸ hq, fun hx_mem ↦
      ⟨(fun i ↦ x (Sum.inl i), fun i ↦ x (Sum.inr i)), ?_, hx⟩⟩
    change 0 ≤ F0 *ᵥ Sum.elim (fun i ↦ x (Sum.inl i)) (fun i ↦ x (Sum.inr i)) ∧ _
    rwa [hx]
  rw [hins, ← Set.singleton_union, convexHull_union (Set.singleton_nonempty _) hne,
    convexHull_singleton]
  ext q
  rw [mem_convexJoin, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨q₀, hq₀, q', hq', hseg⟩
    rw [Set.mem_singleton_iff] at hq₀; subst hq₀
    simp only [segment, Set.mem_ofPred_eq] at hseg
    obtain ⟨a, lam, _, hlam0, hsum1, heq⟩ := hseg
    have hq_eq : f q = lam • f q' := by
      rw [← heq]; simp [f]
    rw [hrepr] at hq'
    obtain ⟨hF0', hfPos', hfNeg'⟩ := hq'
    have hfm := (exists_mem_Icc_le_iff 0 le_rfl
      (fun k ↦ Sum.elim q.1 q.2 ⬝ᵥ fPos k) (fun l ↦ Sum.elim q.1 q.2 ⬝ᵥ fNeg l)).mp
      ⟨lam, hlam0, by linarith, hlam0,
        fun k ↦ by
          change lam ≤ f q ⬝ᵥ fPos k
          rw [hq_eq, smul_dotProduct, smul_eq_mul]
          have hk : 1 ≤ f q' ⬝ᵥ fPos k := hfPos' k
          nlinarith,
        fun l ↦ by
          change f q ⬝ᵥ fNeg l ≤ lam
          rw [hq_eq, smul_dotProduct, smul_eq_mul]
          have hl : f q' ⬝ᵥ fNeg l ≤ 1 := hfNeg' l
          nlinarith⟩
    refine ⟨?_, hfm.2.1, hfm.2.2.1, hfm.2.2.2⟩
    change 0 ≤ F0 *ᵥ f q
    rw [hq_eq, Matrix.mulVec_smul]
    exact fun m ↦ mul_nonneg hlam0 (hF0' m)
  · rintro ⟨hF0, hfPos, hfNeg, hcross⟩
    obtain ⟨lam, hlam0, hlam1, -, hfPos', hfNeg'⟩ :=
      (exists_mem_Icc_le_iff 0 le_rfl (fun k ↦ Sum.elim q.1 q.2 ⬝ᵥ fPos k)
        (fun l ↦ Sum.elim q.1 q.2 ⬝ᵥ fNeg l)).mpr ⟨zero_le_one, hfPos, hfNeg, hcross⟩
    refine ⟨0, rfl, ?_⟩
    rcases eq_or_lt_of_le hlam0 with rfl | hlam_pos
    · have hfq0 : f q = 0 :=
        eq_zero_of_homog_sdiff_zero_repr hS_bin hS_ne hS_repr hF0 hfPos' hfNeg'
      have hq0 : q = 0 := Prod.ext (funext fun i ↦ congrFun hfq0 (Sum.inl i))
        (funext fun i ↦ congrFun hfq0 (Sum.inr i))
      obtain ⟨q₁, hq₁⟩ := hne
      refine ⟨q₁, subset_convexHull ℝ _ hq₁, ?_⟩
      simp only [segment, Set.mem_ofPred_eq]
      exact ⟨1, 0, zero_le_one, le_rfl, add_zero 1, by simp [hq0]⟩
    · refine ⟨lam⁻¹ • q, ?_, ?_⟩
      · rw [hrepr]
        have hsmul : Sum.elim (lam⁻¹ • q).1 (lam⁻¹ • q).2 = lam⁻¹ • Sum.elim q.1 q.2 :=
          f.map_smul lam⁻¹ q
        change 0 ≤ F0 *ᵥ Sum.elim (lam⁻¹ • q).1 (lam⁻¹ • q).2 ∧
          (∀ k, 1 ≤ Sum.elim (lam⁻¹ • q).1 (lam⁻¹ • q).2 ⬝ᵥ fPos k) ∧
          ∀ l, Sum.elim (lam⁻¹ • q).1 (lam⁻¹ • q).2 ⬝ᵥ fNeg l ≤ 1
        rw [hsmul]
        refine ⟨?_, fun k ↦ ?_, fun l ↦ ?_⟩
        · rw [Matrix.mulVec_smul]
          exact fun m ↦ mul_nonneg (inv_nonneg.mpr hlam0) (hF0 m)
        · rw [smul_dotProduct, smul_eq_mul]
          exact (le_inv_mul_iff₀ hlam_pos).mpr (by simpa [mul_comm] using hfPos' k)
        · rw [smul_dotProduct, smul_eq_mul]
          exact (inv_mul_le_iff₀ hlam_pos).mpr (by simpa [mul_comm] using hfNeg' l)
      · simp only [segment, Set.mem_ofPred_eq]
        exact ⟨1 - lam, lam, sub_nonneg.mpr hlam1, hlam0, sub_add_cancel 1 lam,
          by simp [smul_smul, ne_of_gt hlam_pos]⟩

private lemma isTotallyUnimodular_weakHierarchy (m : ℕ) :
    let As : Matrix (Fin (m + 1) ⊕ Unit ⊕ Unit) (Fin (m + 1) ⊕ Fin (m + 1)) SignType :=
      Matrix.of fun r c ↦
        match r, c with
        | Sum.inl k, Sum.inl i => if i = k then 1 else 0
        | Sum.inl k, Sum.inr i => if i = k then -1 else 0
        | Sum.inr (Sum.inl ()), Sum.inl _ => 1
        | Sum.inr (Sum.inl ()), Sum.inr _ => 0
        | Sum.inr (Sum.inr ()), Sum.inl _ => 0
        | Sum.inr (Sum.inr ()), Sum.inr i => if i = Fin.last m then 0 else -1
    (As.map SignType.cast :
      Matrix (Fin (m + 1) ⊕ Unit ⊕ Unit) (Fin (m + 1) ⊕ Fin (m + 1)) ℤ).IsTotallyUnimodular := by
  intro As
  let A : Matrix (Fin (m + 1) ⊕ Unit ⊕ Unit) (Fin (m + 1) ⊕ Fin (m + 1)) ℤ :=
    As.map SignType.cast
  change A.IsTotallyUnimodular
  have hcol (c : Fin (m + 1) ⊕ Fin (m + 1)) (r : Fin (m + 1) ⊕ Unit ⊕ Unit)
      (hr : A r c ≠ 0) :
      match c with
      | Sum.inl i => r = Sum.inl i ∨ r = Sum.inr (Sum.inl ())
      | Sum.inr i => r = Sum.inl i ∨ r = Sum.inr (Sum.inr ()) := by
    cases c with
    | inl i =>
      rcases r with k | ⟨⟨⟩⟩ | ⟨⟨⟩⟩
      · by_cases hik : i = k
        · exact .inl (by subst hik; rfl)
        · simp [A, As, hik] at hr
      · exact .inr rfl
      · simp [A, As] at hr
    | inr i =>
      rcases r with k | ⟨⟨⟩⟩ | ⟨⟨⟩⟩
      · by_cases hik : i = k
        · exact .inl (by subst hik; rfl)
        · simp [A, As, hik] at hr
      · simp [A, As] at hr
      · exact .inr rfl
  refine Matrix.isTotallyUnimodular_of_row_bipartition (fun r c ↦ ⟨As r c, rfl⟩)
    (fun c r₁ r₂ r₃ h1 h2 h3 ↦ ?_) (Set.range Sum.inl)
    (fun c r₁ r₂ hne hnz heq ↦ ?_) (fun c r₁ r₂ hne hnz hopp ↦ ?_)
  · cases c with
    | inl i =>
      rcases hcol (Sum.inl i) r₁ h1 with h1' | h1' <;>
        rcases hcol (Sum.inl i) r₂ h2 with h2' | h2' <;>
        rcases hcol (Sum.inl i) r₃ h3 with h3' | h3' <;>
        simp [h1', h2', h3']
    | inr i =>
      rcases hcol (Sum.inr i) r₁ h1 with h1' | h1' <;>
        rcases hcol (Sum.inr i) r₂ h2 with h2' | h2' <;>
        rcases hcol (Sum.inr i) r₃ h3 with h3' | h3' <;>
        simp [h1', h2', h3']
  · have hnz2 : A r₂ c ≠ 0 := fun h ↦ hnz (heq.trans h)
    cases c with
    | inl i =>
      rcases hcol (Sum.inl i) r₁ hnz with rfl | rfl <;>
        rcases hcol (Sum.inl i) r₂ hnz2 with rfl | rfl <;>
        simp at hne ⊢
    | inr i =>
      rcases hcol (Sum.inr i) r₁ hnz with rfl | rfl <;>
        rcases hcol (Sum.inr i) r₂ hnz2 with rfl | rfl <;>
        simp at hne ⊢
  · have hnz2 : A r₂ c ≠ 0 := fun h ↦ hnz (by rw [hopp, h, neg_zero])
    cases c with
    | inl i =>
      rcases hcol (Sum.inl i) r₁ hnz with rfl | rfl <;>
        rcases hcol (Sum.inl i) r₂ hnz2 with rfl | rfl
      · exact absurd rfl hne
      · simp [A, As] at hopp
      · simp [A, As] at hopp
      · exact absurd rfl hne
    | inr i =>
      rcases hcol (Sum.inr i) r₁ hnz with rfl | rfl <;>
        rcases hcol (Sum.inr i) r₂ hnz2 with rfl | rfl
      · exact absurd rfl hne
      · by_cases hi : i = Fin.last m <;> simp [A, As, hi] at hopp
      · by_cases hi : i = Fin.last m <;> simp [A, As, hi] at hopp
      · exact absurd rfl hne

private lemma convexHull_omegaSet_weakHierarchyBinarySet_zero :
    convexHull ℝ (omegaSet (weakHierarchyBinarySet 0)) =
      {q : (Fin 1 → ℝ) × (Fin 1 → ℝ) |
        (∀ i, 0 ≤ q.1 i ∧ q.1 i ≤ 1) ∧ (∀ i, 0 ≤ q.2 i ∧ q.2 i ≤ 1) ∧
        ∑ i, q.1 i ≤ 1 ∧ q.1 ≤ q.2 ∧
        q.2 (Fin.last 0) ≤ ∑ j : Fin 0, q.2 j.castSucc ∧
        ∑ i, q.1 i ≤ ∑ j : Fin 0, q.2 j.castSucc} := by
  have homega0 : omegaSet (weakHierarchyBinarySet 0) = {0} := by
    ext ⟨w, z⟩
    simp only [mem_omegaSet_iff, mem_weakHierarchyBinarySet_iff, Set.mem_singleton_iff,
      Prod.ext_iff, Finset.univ_eq_empty, Finset.sum_empty, Pi.le_def]
    refine ⟨fun ⟨hw, ⟨hz, hz0⟩, _, hwz⟩ ↦ ?_, fun ⟨hw0, hz0⟩ ↦ ?_⟩
    · have hz_eq : z 0 = 0 := by
        rcases hz 0 with h | h
        · exact h
        · exfalso; have hle : z (Fin.last 0) ≤ 0 := hz0; change z 0 ≤ 0 at hle; linarith
      have hw_eq : w 0 = 0 := by rcases hw 0 with h | h <;> [exact h; linarith [hwz 0]]
      exact ⟨funext fun i ↦ by fin_cases i; exact hw_eq,
        funext fun i ↦ by fin_cases i; exact hz_eq⟩
    · rw [hw0, hz0]
      exact ⟨fun _ ↦ .inl rfl, ⟨fun _ ↦ .inl rfl, le_rfl⟩, by simp, fun _ ↦ le_rfl⟩
  rw [homega0, convexHull_singleton]
  ext ⟨w, z⟩
  simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq, Prod.ext_iff,
    Finset.univ_eq_empty, Finset.sum_empty, Pi.le_def]
  refine ⟨fun ⟨hw0, hz0⟩ ↦ ?_, fun ⟨hw0, hz0, _, hwz, hzle, _⟩ ↦ ?_⟩
  · rw [hw0, hz0]
    exact ⟨fun _ ↦ ⟨le_rfl, zero_le_one⟩, fun _ ↦ ⟨le_rfl, zero_le_one⟩, by simp,
      fun _ ↦ le_rfl, le_rfl, by simp⟩
  · have hz_eq : z 0 = 0 := le_antisymm hzle (hz0 0).1
    have hw_eq : w 0 = 0 := le_antisymm ((hwz 0).trans_eq hz_eq) (hw0 0).1
    exact ⟨funext fun i ↦ by fin_cases i; exact hw_eq,
      funext fun i ↦ by fin_cases i; exact hz_eq⟩

private lemma convexHull_omegaSet_weakHierarchyBinarySet_sdiff_zero (m : ℕ) :
    convexHull ℝ (omegaSet (weakHierarchyBinarySet m) \ {0}) =
      {q : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) |
        (∀ i, 0 ≤ q.1 i ∧ q.1 i ≤ 1) ∧ (∀ i, 0 ≤ q.2 i ∧ q.2 i ≤ 1) ∧
        q.1 ≤ q.2 ∧ ∑ i, q.1 i ≤ 1 ∧ 1 ≤ ∑ j : Fin m, q.2 j.castSucc} := by
  let As : Matrix (Fin (m + 1) ⊕ Unit ⊕ Unit) (Fin (m + 1) ⊕ Fin (m + 1)) SignType :=
    Matrix.of fun r c ↦
      match r, c with
      | Sum.inl k, Sum.inl i => if i = k then 1 else 0
      | Sum.inl k, Sum.inr i => if i = k then -1 else 0
      | Sum.inr (Sum.inl ()), Sum.inl _ => 1
      | Sum.inr (Sum.inl ()), Sum.inr _ => 0
      | Sum.inr (Sum.inr ()), Sum.inl _ => 0
      | Sum.inr (Sum.inr ()), Sum.inr i => if i = Fin.last m then 0 else -1
  let A : Matrix (Fin (m + 1) ⊕ Unit ⊕ Unit) (Fin (m + 1) ⊕ Fin (m + 1)) ℤ :=
    As.map SignType.cast
  let b : Fin (m + 1) ⊕ Unit ⊕ Unit → ℤ := fun r ↦
    match r with
    | Sum.inl _ => 0
    | Sum.inr (Sum.inl ()) => 1
    | Sum.inr (Sum.inr ()) => -1
  have hA : A.IsTotallyUnimodular := isTotallyUnimodular_weakHierarchy m
  refine convexHull_prodSum_binary_le_eq hA b _
    (fun w z ↦ w ≤ z ∧ ∑ i, w i ≤ 1 ∧ 1 ≤ ∑ j : Fin m, z j.castSucc)
    (fun w z ↦ ?_) (fun w z ↦ ?_)
  · simp only [Set.mem_sdiff, mem_omegaSet_iff, mem_weakHierarchyBinarySet_iff,
      Set.mem_singleton_iff, Prod.ext_iff]
    refine ⟨fun ⟨⟨hw, ⟨hz, hzlast⟩, hw1, hwz⟩, hne0⟩ ↦ ⟨hw, hz, hwz, hw1, ?_⟩,
      fun ⟨hw, hz, hwz, hw1, hsum1⟩ ↦ ⟨⟨hw, ⟨hz, ?_⟩, hw1, hwz⟩, ?_⟩⟩
    · have hz0 (i : Fin (m + 1)) : 0 ≤ z i := by rcases hz i with h | h <;> linarith
      by_cases hex : ∃ j : Fin m, z j.castSucc = 1
      · obtain ⟨j₀, hj₀⟩ := hex
        rw [← hj₀]
        exact Finset.single_le_sum (f := fun j : Fin m ↦ z j.castSucc)
          (fun j _ ↦ hz0 j.castSucc) (Finset.mem_univ j₀)
      · push Not at hex
        have hsum0 : ∑ j : Fin m, z j.castSucc = 0 :=
          Finset.sum_eq_zero fun j _ ↦ (hz j.castSucc).resolve_right (hex j)
        have hlast0 : z (Fin.last m) = 0 :=
          le_antisymm (hzlast.trans_eq hsum0) (hz0 (Fin.last m))
        have hz_zero : z = 0 := funext fun i ↦ by
          cases i using Fin.lastCases with
          | last => exact hlast0
          | cast j => exact (hz j.castSucc).resolve_right (hex j)
        have hw_zero : w = 0 := funext fun i ↦ by
          have hle : w i ≤ 0 := by simpa [hz_zero] using hwz i
          rcases hw i with h | h <;> [exact h; linarith]
        exact False.elim (hne0 ⟨hw_zero, hz_zero⟩)
    · rcases hz (Fin.last m) with h | h <;> linarith
    · rintro ⟨_, rfl⟩; simp at hsum1; linarith
  · simp only [Pi.le_def, Sum.forall, Unique.forall_iff, A, As, b, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Matrix.map_apply, Matrix.of_apply, apply_ite SignType.cast,
      apply_ite (Int.cast : ℤ → ℝ), SignType.coe_one, SignType.coe_zero, SignType.coe_neg,
      Int.cast_one, Int.cast_zero, Int.cast_neg, Sum.elim_inl, Sum.elim_inr, one_mul, zero_mul,
      neg_mul, ite_mul, Finset.sum_ite_eq' Finset.univ, Finset.mem_univ, ↓reduceIte,
      Finset.sum_const_zero, add_zero, zero_add]
    have hsum_cast (f : Fin (m + 1) → ℝ) :
        ∑ i : Fin (m + 1), (if i = Fin.last m then 0 else -f i) =
          -∑ j : Fin m, f j.castSucc := by
      rw [Fin.sum_univ_castSucc]
      simp [Fin.castSucc_ne_last, Finset.sum_neg_distrib]
    simp only [hsum_cast]
    refine ⟨fun ⟨hwz, hw1, hzsum⟩ ↦ ⟨fun k ↦ by linarith [hwz k], hw1, by linarith⟩,
      fun ⟨hwz, hw1, hzsum⟩ ↦ ⟨fun k ↦ by linarith [hwz k], hw1, by linarith⟩⟩

/-- For every $m \in \mathbb{N}$, the convex hull of $\Omega(\mathrm{weakHierarchyBinarySet}\;m)$
is cut out on $[0, 1]^{m + 1} \times [0, 1]^{m + 1}$ by $\sum_i w_i \le 1$, $w \le z$,
$z_m \le \sum_{j < m} z_j$, and $\sum_i w_i \le \sum_{j < m} z_j$. -/
theorem convexHull_omegaSet_weakHierarchyBinarySet (m : ℕ) :
    convexHull ℝ (omegaSet (weakHierarchyBinarySet m)) =
      {q : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) |
        (∀ i, 0 ≤ q.1 i ∧ q.1 i ≤ 1) ∧ (∀ i, 0 ≤ q.2 i ∧ q.2 i ≤ 1) ∧
        ∑ i, q.1 i ≤ 1 ∧ q.1 ≤ q.2 ∧
        q.2 (Fin.last m) ≤ ∑ j : Fin m, q.2 j.castSucc ∧
        ∑ i, q.1 i ≤ ∑ j : Fin m, q.2 j.castSucc} := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · exact convexHull_omegaSet_weakHierarchyBinarySet_zero
  · have hdiff_conv := convexHull_omegaSet_weakHierarchyBinarySet_sdiff_zero m
    let F0 : Matrix ((Fin (m + 1) ⊕ Fin (m + 1)) ⊕ Fin (m + 1))
        (Fin (m + 1) ⊕ Fin (m + 1)) ℝ := Matrix.of fun r c ↦
      match r with
      | Sum.inl idx => if c = idx then 1 else 0
      | Sum.inr i => if c = Sum.inr i then 1 else if c = Sum.inl i then -1 else 0
    let fPos : Unit → Fin (m + 1) ⊕ Fin (m + 1) → ℝ := fun _ c ↦
      match c with
      | Sum.inl _ => 0
      | Sum.inr i => if i = Fin.last m then 0 else 1
    let fNeg : Unit ⊕ Fin (m + 1) → Fin (m + 1) ⊕ Fin (m + 1) → ℝ := fun l c ↦
      match l, c with
      | Sum.inl (), Sum.inl _ => 1
      | Sum.inl (), Sum.inr _ => 0
      | Sum.inr _, Sum.inl _ => 0
      | Sum.inr k, Sum.inr i => if i = k then 1 else 0
    have hF0_iff (q : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
        0 ≤ F0 *ᵥ Sum.elim q.1 q.2 ↔
          (∀ i, 0 ≤ q.1 i) ∧ (∀ i, 0 ≤ q.2 i) ∧ q.1 ≤ q.2 := by
      simp only [Pi.le_def, Sum.forall, Pi.zero_apply, F0, Matrix.mulVec, dotProduct,
        Matrix.of_apply]
      refine ⟨fun ⟨⟨hw0, hz0⟩, hwz⟩ ↦ ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩,
        fun ⟨hw0, hz0, hwz⟩ ↦ ⟨⟨fun i ↦ ?_, fun i ↦ ?_⟩, fun i ↦ ?_⟩⟩
      · have h := hw0 i; simpa [Fintype.sum_sum_type, apply_ite] using h
      · have h := hz0 i; simpa [Fintype.sum_sum_type, apply_ite] using h
      · have h := hwz i
        simp only [Fintype.sum_sum_type, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte,
          Sum.elim_inl, Sum.elim_inr, ite_mul, zero_mul, neg_mul, one_mul,
          Finset.sum_ite_eq' Finset.univ i, Finset.mem_univ] at h
        linarith
      · simpa [Fintype.sum_sum_type, apply_ite] using hw0 i
      · simpa [Fintype.sum_sum_type, apply_ite] using hz0 i
      · simp only [Fintype.sum_sum_type, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte,
          Sum.elim_inl, Sum.elim_inr, ite_mul, zero_mul, neg_mul, one_mul,
          Finset.sum_ite_eq' Finset.univ i, Finset.mem_univ]
        linarith [hwz i]
    have hfPos_eq (q : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
        Sum.elim q.1 q.2 ⬝ᵥ fPos () = ∑ j : Fin m, q.2 j.castSucc := by
      simp [fPos, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_castSucc, Fin.castSucc_ne_last]
    have hfNeg_inl (q : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
        Sum.elim q.1 q.2 ⬝ᵥ fNeg (Sum.inl ()) = ∑ i, q.1 i := by
      simp [fNeg, dotProduct, Fintype.sum_sum_type]
    have hfNeg_inr (q : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) (i : Fin (m + 1)) :
        Sum.elim q.1 q.2 ⬝ᵥ fNeg (Sum.inr i) = q.2 i := by
      simp [fNeg, dotProduct, Fintype.sum_sum_type, apply_ite]
    have hrepr : convexHull ℝ (omegaSet (weakHierarchyBinarySet m) \ {0}) =
        {q | 0 ≤ F0 *ᵥ Sum.elim q.1 q.2 ∧
          (∀ k : Unit, 1 ≤ Sum.elim q.1 q.2 ⬝ᵥ fPos k) ∧
          ∀ l : Unit ⊕ Fin (m + 1), Sum.elim q.1 q.2 ⬝ᵥ fNeg l ≤ 1} := by
      rw [hdiff_conv]
      ext q
      simp only [Set.mem_ofPred_eq, hF0_iff q, Unique.forall_iff, Sum.forall, hfPos_eq q,
        hfNeg_inl q, hfNeg_inr q]
      refine ⟨fun ⟨hq1, hq2, hwz, hw1, hzsum⟩ ↦
        ⟨⟨fun i ↦ (hq1 i).1, fun i ↦ (hq2 i).1, hwz⟩, hzsum, hw1, fun i ↦ (hq2 i).2⟩,
        fun ⟨⟨hq10, hq20, hwz⟩, hzsum, hw1, hq21⟩ ↦
          ⟨fun i ↦ ⟨hq10 i, (hwz i).trans (hq21 i)⟩, fun i ↦ ⟨hq20 i, hq21 i⟩, hwz, hw1, hzsum⟩⟩
    have h0 : (0 : Fin (m + 1) → ℝ) ∈ weakHierarchyBinarySet m :=
      mem_weakHierarchyBinarySet_iff.mpr ⟨fun _ ↦ .inl rfl, by simp⟩
    have hne : (omegaSet (weakHierarchyBinarySet m) \ {0}).Nonempty := by
      let j₀ : Fin m := ⟨0, hm_pos⟩
      refine ⟨(0, Pi.single j₀.castSucc 1),
        ⟨⟨fun _ ↦ .inl rfl, mem_weakHierarchyBinarySet_iff.mpr ⟨fun i ↦ ?_, ?_⟩, by simp,
          fun i ↦ ?_⟩, ?_⟩⟩
      · by_cases hi : i = j₀.castSucc <;> simp [hi]
      · dsimp
        rw [Pi.single_eq_of_ne (Fin.castSucc_ne_last j₀).symm]
        exact Finset.sum_nonneg fun j _ ↦ by
          by_cases hj : j = j₀ <;> simp [hj]
      · by_cases hi : i = j₀.castSucc <;> simp [hi]
      · intro h0_eq
        have hj := congrFun (congrArg Prod.snd h0_eq) j₀.castSucc
        simp at hj
    rw [convexHull_omegaSet_of_sdiff_zero_repr
      (fun _ hz ↦ (mem_weakHierarchyBinarySet_iff.mp hz).1) h0 hne hrepr]
    ext q
    simp only [Set.mem_ofPred_eq, hF0_iff q, Unique.forall_iff, Sum.forall, hfPos_eq q,
      hfNeg_inl q, hfNeg_inr q]
    refine ⟨fun ⟨⟨hq10, hq20, hwz⟩, _, ⟨hw1, hq21⟩, hwsum, hzle⟩ ↦
      ⟨fun i ↦ ⟨hq10 i, (hwz i).trans (hq21 i)⟩, fun i ↦ ⟨hq20 i, hq21 i⟩, hw1, hwz,
        hzle (Fin.last m), hwsum⟩,
      fun ⟨hq1, hq2, hw1, hwz, hzlast, hwsum⟩ ↦
        ⟨⟨fun i ↦ (hq1 i).1, fun i ↦ (hq2 i).1, hwz⟩,
          Finset.sum_nonneg fun j _ ↦ (hq2 j.castSucc).1,
          ⟨hw1, fun i ↦ (hq2 i).2⟩, hwsum, fun i ↦ ?_⟩⟩
    cases i using Fin.lastCases with
    | last => exact hzlast
    | cast j₀ =>
      exact Finset.single_le_sum (f := fun j : Fin m ↦ q.2 j.castSucc)
        (fun j _ ↦ (hq2 j.castSucc).1) (Finset.mem_univ j₀)

private lemma omegaSet_subset_lifted_general {ι : Type*} [Fintype ι] {Z : Set (ι → ℝ)} :
    omegaSet Z ⊆
      {q : (ι → ℝ) × (ι → ℝ) | (∀ i, 0 ≤ q.1 i) ∧ ∑ i, q.1 i ≤ 1 ∧
        ∃ (z0 : ι → ℝ) (zTil : ι → ι → ℝ),
          q.2 = z0 + ∑ i, zTil i ∧
          (∑ i, q.1 i = 1 → z0 = 0) ∧
          (∑ i, q.1 i < 1 → z0 ∈ (1 - ∑ i, q.1 i) • convexHull ℝ Z) ∧
          ∀ i, (q.1 i = 0 → zTil i = 0) ∧
            (0 < q.1 i → zTil i ∈ (q.1 i) • convexHull ℝ (Z \ {z | z i = 0}))} := by
  classical
  rintro q ⟨hq1, hq2, hsum, hle⟩
  refine ⟨fun i ↦ by rcases hq1 i with h | h <;> linarith, hsum, ?_⟩
  by_cases hq1_zero : q.1 = 0
  · refine ⟨q.2, 0, by simp, fun h1 ↦ by simp [hq1_zero] at h1, fun _ ↦ ?_,
      fun i ↦ ⟨fun _ ↦ rfl, fun hpos ↦ by simp [hq1_zero] at hpos⟩⟩
    simpa [hq1_zero] using subset_convexHull ℝ Z hq2
  · have hex : ∃ i₀, q.1 i₀ = 1 := by
      by_contra hall; push Not at hall
      exact hq1_zero (funext fun i ↦ (hq1 i).resolve_right (hall i))
    obtain ⟨i₀, hi₀⟩ := hex
    have hother (i : ι) (hi : i ≠ i₀) : q.1 i = 0 := by
      by_contra hi_ne
      have hi1 : q.1 i = 1 := (hq1 i).resolve_left hi_ne
      have hpair : 2 ≤ ∑ j : ι, q.1 j := by
        have hsub : ({i₀, i} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
        have hsum_pair : ∑ j ∈ ({i₀, i} : Finset ι), q.1 j = 2 := by
          rw [Finset.sum_pair hi.symm, hi₀, hi1]; norm_num
        have hle_sum : ∑ j ∈ ({i₀, i} : Finset ι), q.1 j ≤ ∑ j : ι, q.1 j :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun j _ _ ↦ by rcases hq1 j with h | h <;> linarith)
        linarith
      linarith
    have hsum_eq1 : ∑ i, q.1 i = 1 := by
      rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ hother i hi) (by simp), hi₀]
    refine ⟨0, Pi.single i₀ q.2, by simp, fun _ ↦ rfl, fun hlt ↦ by linarith, fun i ↦ ?_⟩
    by_cases hi : i = i₀
    · subst hi
      refine ⟨fun h0' ↦ by linarith, fun _ ↦ ?_⟩
      rw [Pi.single_eq_same, hi₀, one_smul]
      refine subset_convexHull ℝ _ ⟨hq2, ?_⟩
      simp only [Set.mem_ofPred_eq]
      have h1z : 1 ≤ q.2 i := hi₀ ▸ hle i
      linarith
    · simp [hi, hother i hi]

private lemma convex_omegaSet_lifted_general {ι : Type*} [Fintype ι] (Z : Set (ι → ℝ)) :
    Convex ℝ
      {q : (ι → ℝ) × (ι → ℝ) | (∀ i, 0 ≤ q.1 i) ∧ ∑ i, q.1 i ≤ 1 ∧
        ∃ (z0 : ι → ℝ) (zTil : ι → ι → ℝ),
          q.2 = z0 + ∑ i, zTil i ∧
          (∑ i, q.1 i = 1 → z0 = 0) ∧
          (∑ i, q.1 i < 1 → z0 ∈ (1 - ∑ i, q.1 i) • convexHull ℝ Z) ∧
          ∀ i, (q.1 i = 0 → zTil i = 0) ∧
            (0 < q.1 i → zTil i ∈ (q.1 i) • convexHull ℝ (Z \ {z | z i = 0}))} := by
  rintro q₁ ⟨hq₁0, hsum₁, z0₁, zTil₁, hq₁_eq, hz0₁_eq, hz0₁_mem, hzTil₁⟩
    q₂ ⟨hq₂0, hsum₂, z0₂, zTil₂, hq₂_eq, hz0₂_eq, hz0₂_mem, hzTil₂⟩ a b ha hb hab
  have hsum_ab : ∑ i, (a • q₁ + b • q₂).1 i = a * ∑ i, q₁.1 i + b * ∑ i, q₂.1 i := by
    simp [Finset.sum_add_distrib, ← Finset.mul_sum]
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hq₁0 i)) (mul_nonneg hb (hq₂0 i)),
    by rw [hsum_ab]; nlinarith, a • z0₁ + b • z0₂, a • zTil₁ + b • zTil₂, ?_, ?_, ?_,
    fun i ↦ ?_⟩
  · simp [hq₁_eq, hq₂_eq, smul_add, Finset.smul_sum, Finset.sum_add_distrib, add_add_add_comm]
  · intro h1
    rw [hsum_ab] at h1
    have hs1 : a * (1 - ∑ i, q₁.1 i) + b * (1 - ∑ i, q₂.1 i) = 0 := by linarith
    have ha1 : a = 0 ∨ ∑ i, q₁.1 i = 1 := by
      have hmul0 : a * (1 - ∑ i, q₁.1 i) = 0 :=
        le_antisymm (by nlinarith [sub_nonneg.mpr hsum₂]) (mul_nonneg ha (sub_nonneg.mpr hsum₁))
      rcases mul_eq_zero.mp hmul0 with h | h <;> [exact .inl h; exact .inr (by linarith)]
    have hb1 : b = 0 ∨ ∑ i, q₂.1 i = 1 := by
      have hmul0 : b * (1 - ∑ i, q₂.1 i) = 0 :=
        le_antisymm (by nlinarith [sub_nonneg.mpr hsum₁]) (mul_nonneg hb (sub_nonneg.mpr hsum₂))
      rcases mul_eq_zero.mp hmul0 with h | h <;> [exact .inl h; exact .inr (by linarith)]
    rcases ha1 with rfl | h1' <;> rcases hb1 with rfl | h2'
    · simp at hab
    · simp [hz0₂_eq h2']
    · simp [hz0₁_eq h1']
    · simp [hz0₁_eq h1', hz0₂_eq h2']
  · intro hlt
    have hc0 := smul_convex_mem_cone (convex_convexHull ℝ Z)
      (mul_nonneg ha (sub_nonneg.mpr hsum₁)) (mul_nonneg hb (sub_nonneg.mpr hsum₂))
      (smul_cone_scale ha (fun h ↦ hz0₁_eq (by linarith)) (fun h ↦ hz0₁_mem (by linarith)))
      (smul_cone_scale hb (fun h ↦ hz0₂_eq (by linarith)) (fun h ↦ hz0₂_mem (by linarith)))
    have heq_s : 1 - ∑ i, (a • q₁ + b • q₂).1 i =
        a * (1 - ∑ i, q₁.1 i) + b * (1 - ∑ i, q₂.1 i) := by
      rw [hsum_ab]; linear_combination -hab
    rw [heq_s]
    exact hc0.2 (by linarith)
  · exact smul_convex_mem_cone (convex_convexHull ℝ _)
      (mul_nonneg ha (hq₁0 i)) (mul_nonneg hb (hq₂0 i))
      (smul_cone_scale ha (hzTil₁ i).1 (hzTil₁ i).2)
      (smul_cone_scale hb (hzTil₂ i).1 (hzTil₂ i).2)

private lemma mem_convexHull_omegaSet_zero_lift {ι : Type*} [Fintype ι] {Z : Set (ι → ℝ)}
    (hZ : Z ⊆ {z | ∀ i, z i = 0 ∨ z i = 1}) {u : ι → ℝ} (hu : u ∈ convexHull ℝ Z) :
    ((0 : ι → ℝ), u) ∈ convexHull ℝ (omegaSet Z) := by
  let L : (ι → ℝ) →ₗ[ℝ] ((ι → ℝ) × (ι → ℝ)) := LinearMap.prod 0 LinearMap.id
  have hsub : L '' Z ⊆ omegaSet Z := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨fun _ ↦ .inl rfl, hz, by simp [L], fun i ↦ ?_⟩
    change (0 : ℝ) ≤ z i
    rcases hZ hz i with h0_z | h1_z
    · simp [h0_z]
    · simp [h1_z]
  refine convexHull_mono hsub ?_
  rw [← L.image_convexHull]
  exact ⟨u, hu, rfl⟩

private lemma mem_convexHull_omegaSet_single_lift {ι : Type*} [DecidableEq ι] [Fintype ι]
    {Z : Set (ι → ℝ)} (hZ : Z ⊆ {z | ∀ i, z i = 0 ∨ z i = 1}) (i : ι) {u : ι → ℝ}
    (hu : u ∈ convexHull ℝ (Z \ {z | z i = 0})) :
    (Pi.single i 1, u) ∈ convexHull ℝ (omegaSet Z) := by
  let L : (ι → ℝ) →ᵃ[ℝ] ((ι → ℝ) × (ι → ℝ)) :=
    { toFun := fun v ↦ (Pi.single i 1, v)
      linear := LinearMap.prod 0 LinearMap.id
      map_vadd' := fun v₁ v₂ ↦ by simp [vadd_eq_add] }
  have hsub : L '' (Z \ {z | z i = 0}) ⊆ omegaSet Z := by
    rintro _ ⟨z, ⟨hz, hzi⟩, rfl⟩
    refine ⟨fun j ↦ ?_, hz, by simp [L], fun j ↦ ?_⟩
    · change (Pi.single i (1 : ℝ) : ι → ℝ) j = 0 ∨ (Pi.single i (1 : ℝ) : ι → ℝ) j = 1
      by_cases hj : j = i
      · subst hj; right; simp
      · left; simp [hj]
    · by_cases hj : j = i
      · subst hj
        have hz1 : z j = 1 := (hZ hz j).resolve_left hzi
        change (Pi.single j (1 : ℝ) : ι → ℝ) j ≤ z j
        simp [hz1]
      · change (Pi.single i (1 : ℝ) : ι → ℝ) j ≤ z j
        rw [Pi.single_eq_of_ne hj]
        rcases hZ hz j with h0_z | h1_z
        · simp [h0_z]
        · simp [h1_z]
  refine convexHull_mono hsub ?_
  rw [← L.image_convexHull]
  exact ⟨u, hu, rfl⟩

private lemma lifted_general_subset_convexHull_omegaSet {ι : Type*} [Fintype ι]
    {Z : Set (ι → ℝ)} (hZ : Z ⊆ {z | ∀ i, z i = 0 ∨ z i = 1}) :
    {q : (ι → ℝ) × (ι → ℝ) | (∀ i, 0 ≤ q.1 i) ∧ ∑ i, q.1 i ≤ 1 ∧
      ∃ (z0 : ι → ℝ) (zTil : ι → ι → ℝ),
        q.2 = z0 + ∑ i, zTil i ∧
        (∑ i, q.1 i = 1 → z0 = 0) ∧
        (∑ i, q.1 i < 1 → z0 ∈ (1 - ∑ i, q.1 i) • convexHull ℝ Z) ∧
        ∀ i, (q.1 i = 0 → zTil i = 0) ∧
          (0 < q.1 i → zTil i ∈ (q.1 i) • convexHull ℝ (Z \ {z | z i = 0}))} ⊆
      convexHull ℝ (omegaSet Z) := by
  classical
  rintro q ⟨hq0, hsum, z0, zTil, hq2_eq, hz0_1, hz0_lt, hzTil⟩
  let μ : Option ι → ℝ := fun o ↦
    match o with
    | none => 1 - ∑ i, q.1 i
    | some i => q.1 i
  let T : Finset (Option ι) := Finset.univ.filter fun o ↦ 0 < μ o
  have hμ_nonneg (o : Option ι) : 0 ≤ μ o := by
    cases o with
    | none => exact sub_nonneg.mpr hsum
    | some i => exact hq0 i
  have hsum_T : ∑ o ∈ T, μ o = 1 := by
    have hfilter : ∑ o ∈ T, μ o = ∑ o : Option ι, μ o := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun o _ ho ↦ ?_
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at ho
      exact le_antisymm ho (hμ_nonneg o)
    rw [hfilter, Fintype.sum_option]
    simp [μ]
  let pt : Option ι → (ι → ℝ) × (ι → ℝ) := fun o ↦
    match o with
    | none => ((1 - ∑ i, q.1 i)⁻¹ • (0 : ι → ℝ), (1 - ∑ i, q.1 i)⁻¹ • z0)
    | some i => (Pi.single i 1, (q.1 i)⁻¹ • zTil i)
  have hpt_mem (o : Option ι) (ho : o ∈ T) : pt o ∈ convexHull ℝ (omegaSet Z) := by
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at ho
    cases o with
    | none =>
      have hlt : ∑ i, q.1 i < 1 := sub_pos.mp ho
      obtain ⟨u, hu, hu_eq⟩ := hz0_lt hlt
      dsimp only [pt] at hu_eq ⊢
      have hu_inv : (1 - ∑ i, q.1 i)⁻¹ • z0 = u := by
        rw [← hu_eq, inv_smul_smul₀ ho.ne']
      simpa [hu_inv] using mem_convexHull_omegaSet_zero_lift hZ hu
    | some i =>
      obtain ⟨u, hu, hu_eq⟩ := (hzTil i).2 ho
      dsimp only [pt] at hu_eq ⊢
      have hu_inv : (q.1 i)⁻¹ • zTil i = u := by
        rw [← hu_eq, inv_smul_smul₀ ho.ne']
      simpa [hu_inv] using mem_convexHull_omegaSet_single_lift hZ i hu
  have hsum_pt : ∑ o ∈ T, μ o • pt o = q := by
    have hfilter : ∑ o ∈ T, μ o • pt o = ∑ o : Option ι, μ o • pt o := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun o _ ho ↦ ?_
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at ho
      have h0 : μ o = 0 := le_antisymm ho (hμ_nonneg o)
      simp [h0]
    rw [hfilter, Fintype.sum_option]
    have hnone : μ none • pt none = (0, z0) := by
      rcases eq_or_lt_of_le hsum with h1 | hlt
      · ext i
        · simp [μ, h1]
        · simp [μ, h1, hz0_1 h1]
      · have hne0 : 1 - ∑ i, q.1 i ≠ 0 := (sub_pos.mpr hlt).ne'
        ext <;> simp [μ, pt, smul_smul, hne0]
    have hsome (i : ι) : μ (some i) • pt (some i) = (Pi.single i (q.1 i), zTil i) := by
      rcases eq_or_lt_of_le (hq0 i) with h0 | hpos
      · ext j
        · simp [μ, ← h0]
        · simp [μ, ← h0, (hzTil i).1 h0.symm]
      · ext j
        · by_cases hj : j = i <;> simp [μ, pt, hj]
        · simp [μ, pt, smul_smul, hpos.ne']
    simp_rw [hnone, hsome]
    ext i
    · simp [Prod.fst_sum]
    · simp [Prod.snd_sum, hq2_eq]
  rw [← hsum_pt]
  exact (convex_convexHull ℝ _).sum_mem (fun o _ ↦ hμ_nonneg o) hsum_T hpt_mem

/-- Unrestricted extended convex-hull characterization of $\mathrm{conv}(\Omega(\mathcal{Z}))$
for any binary subset $\mathcal{Z} \subseteq \{0, 1\}^\iota$, guarding zero-multiplier fibers so
no nonemptiness hypothesis on $\mathcal{Z}$ or its coordinate slices is needed. -/
theorem convexHull_omegaSet_lifted_general {ι : Type*} [Fintype ι] {Z : Set (ι → ℝ)}
    (hZ : Z ⊆ {z | ∀ i, z i = 0 ∨ z i = 1}) :
    convexHull ℝ (omegaSet Z) =
      {q : (ι → ℝ) × (ι → ℝ) | (∀ i, 0 ≤ q.1 i) ∧ ∑ i, q.1 i ≤ 1 ∧
        ∃ (z0 : ι → ℝ) (zTil : ι → ι → ℝ),
          q.2 = z0 + ∑ i, zTil i ∧
          (∑ i, q.1 i = 1 → z0 = 0) ∧
          (∑ i, q.1 i < 1 → z0 ∈ (1 - ∑ i, q.1 i) • convexHull ℝ Z) ∧
          ∀ i, (q.1 i = 0 → zTil i = 0) ∧
            (0 < q.1 i → zTil i ∈ (q.1 i) • convexHull ℝ (Z \ {z | z i = 0}))} :=
  Set.Subset.antisymm
    (convexHull_min omegaSet_subset_lifted_general (convex_omegaSet_lifted_general Z))
    (lifted_general_subset_convexHull_omegaSet hZ)

/-- Extended convex-hull characterization of $\mathrm{conv}(\Omega(\mathcal{Z}))$ via scaled
convex hulls $(1 - \sum_i w_i) \cdot \mathrm{conv}(\mathcal{Z})$ and
$w_i \cdot \mathrm{conv}(\mathcal{Z} \setminus \{z : z_i = 0\})$ when $\mathcal{Z} \subseteq
\{0, 1\}^\iota$ and all coordinate slices $\mathcal{Z} \setminus \{z : z_i = 0\}$ are nonempty. -/
theorem convexHull_omegaSet_lifted {ι : Type*} [Fintype ι] {Z : Set (ι → ℝ)}
    (hZ : Z ⊆ {z | ∀ i, z i = 0 ∨ z i = 1})
    (hZslice : ∀ i, (Z \ {z | z i = 0}).Nonempty) :
    convexHull ℝ (omegaSet Z) =
      {q : (ι → ℝ) × (ι → ℝ) | (∀ i, 0 ≤ q.1 i) ∧ ∑ i, q.1 i ≤ 1 ∧
        ∃ (z0 : ι → ℝ) (zTil : ι → ι → ℝ),
          q.2 = z0 + ∑ i, zTil i ∧
          z0 ∈ (1 - ∑ i, q.1 i) • convexHull ℝ Z ∧
          ∀ i, zTil i ∈ (q.1 i) • convexHull ℝ (Z \ {z | z i = 0})} := by
  rcases Z.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
  · have homega : omegaSet (∅ : Set (ι → ℝ)) = ∅ := by
      ext q; simp
    rw [homega, convexHull_empty]
    ext q
    simp [Set.smul_set_empty]
  · rw [convexHull_omegaSet_lifted_general hZ]
    ext q
    simp only [Set.mem_ofPred_eq]
    refine and_congr_right fun hq0 ↦ and_congr_right fun hsum ↦ exists_congr fun z0 ↦
      exists_congr fun zTil ↦ and_congr_right fun _ ↦ ?_
    refine ⟨fun ⟨hz0_1, hz0_lt, hzTil⟩ ↦ ⟨?_, fun i ↦ ?_⟩, fun ⟨hz0, hzTil⟩ ↦ ⟨?_, ?_, fun i ↦ ?_⟩⟩
    · rcases eq_or_lt_of_le hsum with h1 | hlt
      · rw [hz0_1 h1, h1, sub_self]
        exact ⟨u₀, subset_convexHull ℝ Z hu₀, zero_smul ℝ u₀⟩
      · exact hz0_lt hlt
    · rcases eq_or_lt_of_le (hq0 i) with h0 | hpos
      · obtain ⟨v_i, hv_i⟩ := hZslice i
        rw [(hzTil i).1 h0.symm, ← h0]
        exact ⟨v_i, subset_convexHull ℝ _ hv_i, zero_smul ℝ v_i⟩
      · exact (hzTil i).2 hpos
    · intro h1
      rw [h1, sub_self] at hz0
      obtain ⟨u, -, hu_eq⟩ := hz0
      simpa using hu_eq.symm
    · exact fun _ ↦ hz0
    · refine ⟨fun h0 ↦ ?_, fun _ ↦ hzTil i⟩
      have hmem := hzTil i
      rw [h0] at hmem
      obtain ⟨u, -, hu_eq⟩ := hmem
      simpa using hu_eq.symm

end Papers.arxiv_2303_18158
