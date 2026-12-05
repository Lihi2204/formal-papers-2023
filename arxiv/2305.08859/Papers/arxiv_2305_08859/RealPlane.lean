module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ákos G. Horváth, "The bridge between
   Desargues' and Pappus' theorems", arXiv:2305.08859 (v1), https://arxiv.org/abs/2305.08859v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_08859.Defs
public import PaperLib.Combinatorics.Configuration.AffinePlane
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The Weak Little-Desargues Implies Little-Desargues in the Real Projective Plane

This module formalizes Proposition `thm:wLDimpliesLDinR` (`projectiveplane_DM.tex:255-267`,
Figure `fig:wLDimpliesLD`) of Ákos G. Horváth, *"The bridge between Desargues' and Pappus'
theorems"* (`arXiv:2305.08859v1`), proving under standard Lean axioms that in the real projective
plane `PG₂(ℝ)`, the weak Little-Desargues theorem implies the Little-Desargues theorem via an
explicit Archimedean finite chain of translated triangles.

## Main declarations

- `IsAffineWLDStep`: geometric predicate for a strictly non-degenerate affine `wLD` translation
  step from a triangle `(a, b, c)` to `(a + w, b + w, c + w)` in `(ℝ × ℝ, AffinePlaneLine ℝ)`.
- `exists_archimedean_wld_chain`: explicit Archimedean finite `wLD` chain connecting any
  non-degenerate triangle `(a, b, c)` to any translate `(a + v, b + v, c + v)` in `ℝ × ℝ`.
- `wld_implies_ld_of_equiv_rel_real`: propagation of any reflexive, transitive relation `R` on
  `AffinePlaneLine ℝ` closed under strictly non-degenerate affine `wLD` steps to all translated
  triangle pairs.
- `wld_implies_ld_real`: `WeakLittleDesargues → LittleDesargues` on `PG₂(ℝ)`, proved by mapping
  the axis to `stdLineAtInfinity ℝ` via a `GL (Fin 3) ℝ` collineation and applying
  `wld_implies_ld_of_equiv_rel_real` to `Configuration.Parallel (ℝ × ℝ)`, discharging each `wLD`
  step directly from the `WeakLittleDesargues` hypothesis.
-/

public section

namespace Papers.arxiv_2305_08859

open Configuration
open scoped LinearAlgebra.Projectivization Matrix

section AffineCoordHelpers

private def cross2 (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1

private lemma det_rows_fin3_real (u v w : Fin 3 → ℝ) :
    Matrix.det (Matrix.of ![u, v, w]) =
      u 0 * v 1 * w 2 - u 0 * v 2 * w 1 - u 1 * v 0 * w 2 + u 1 * v 2 * w 0
        + u 2 * v 0 * w 1 - u 2 * v 1 * w 0 := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]

private lemma coord_collinear_iff_proj (p q r : ℝ × ℝ) :
    CollinearTriple (AffinePlaneLine ℝ) p q r ↔
      CollinearTriple (ℙ ℝ (Fin 3 → ℝ))
        (coordToResidualPoint p).1 (coordToResidualPoint q).1 (coordToResidualPoint r).1 := by
  constructor
  · rintro ⟨l, hp, hq, hr⟩
    let l' := (residualCoordPlaneIso ℝ).lineEquiv.symm l
    have hmem : ∀ x : ℝ × ℝ, x ∈ l → (coordToResidualPoint x).1 ∈ l'.1 := fun x hx ↦ by
      have h1 : (residualCoordPlaneIso ℝ).pointEquiv.symm x ∈ l' :=
        (residualCoordPlaneIso ℝ).symm.mem_iff.mpr hx
      exact h1
    exact ⟨l'.1, hmem p hp, hmem q hq, hmem r hr⟩
  · rintro ⟨L, hp, hq, hr⟩
    have hne : L ≠ stdLineAtInfinity ℝ := fun heq ↦ (coordToResidualPoint p).2 (heq ▸ hp)
    let l : AffinePlaneLine ℝ := (residualCoordPlaneIso ℝ).lineEquiv ⟨L, hne⟩
    have hmem : ∀ x : ℝ × ℝ, (coordToResidualPoint x).1 ∈ L → x ∈ l := fun x hx ↦ by
      have h1 : (coordToResidualPoint x) ∈ (⟨L, hne⟩ : ResidualLine _ _) := hx
      have h2 : (residualCoordPlaneIso ℝ).pointEquiv (coordToResidualPoint x) ∈ l :=
        (residualCoordPlaneIso ℝ).mem_iff.mpr h1
      simpa only [residualCoordPlaneIso_pointEquiv, ← residualCoordPointEquiv_symm_apply,
        Equiv.apply_symm_apply] using h2
    exact ⟨l, hmem p hp, hmem q hq, hmem r hr⟩

private lemma coordToResidualPoint_val_eq (p : ℝ × ℝ) :
    (coordToResidualPoint p).1 =
      Projectivization.mk ℝ ![p.1, p.2, 1] (by intro h; have := congr_fun h 2; simp at this) :=
  rfl

private lemma coord_collinear_iff_cross2 (p q r : ℝ × ℝ) :
    CollinearTriple (AffinePlaneLine ℝ) p q r ↔ cross2 (q - p) (r - p) = 0 := by
  rw [coord_collinear_iff_proj, coordToResidualPoint_val_eq, coordToResidualPoint_val_eq,
    coordToResidualPoint_val_eq, ofField.collinearTriple_mk_iff_det_eq_zero, det_rows_fin3_real]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, cross2, Prod.fst_sub, Prod.snd_sub]
  constructor <;> intro h <;> linarith

private lemma coord_isTriangle_iff_cross2 (p q r : ℝ × ℝ) :
    IsTriangle (AffinePlaneLine ℝ) p q r ↔ cross2 (q - p) (r - p) ≠ 0 := by
  rw [isTriangle_iff, coord_collinear_iff_cross2]

private lemma cross2_add_shift (a b c w : ℝ × ℝ) :
    cross2 ((b + w) - (a + w)) ((c + w) - (a + w)) = cross2 (b - a) (c - a) := by
  simp only [cross2, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]
  ring

private lemma isTriangle_translate {a b c : ℝ × ℝ}
    (htri : IsTriangle (AffinePlaneLine ℝ) a b c) (w : ℝ × ℝ) :
    IsTriangle (AffinePlaneLine ℝ) (a + w) (b + w) (c + w) := by
  rw [coord_isTriangle_iff_cross2, cross2_add_shift]
  exact (coord_isTriangle_iff_cross2 a b c).mp htri

private lemma mem_coord_line_iff_cross2 {p q r : ℝ × ℝ} {l : AffinePlaneLine ℝ}
    (hpq : p ≠ q) (hp : p ∈ l) (hq : q ∈ l) :
    r ∈ l ↔ cross2 (q - p) (r - p) = 0 := by
  rw [← coord_collinear_iff_cross2]
  constructor
  · intro hr
    exact ⟨l, hp, hq, hr⟩
  · rintro ⟨m, hmp, hmq, hmr⟩
    have hml : m = l := PartialLinear.eq_of_ne_point hpq hmp hmq hp hq
    exact hml ▸ hmr

private lemma parallel_coord_iff_cross2 {p q r s : ℝ × ℝ} {l₁ l₂ : AffinePlaneLine ℝ}
    (hpq : p ≠ q) (hrs : r ≠ s) (hp : p ∈ l₁) (hq : q ∈ l₁) (hr : r ∈ l₂) (hs : s ∈ l₂) :
    Parallel (ℝ × ℝ) l₁ l₂ ↔ cross2 (q - p) (s - r) = 0 := by
  constructor
  · intro hpar
    by_contra hne
    let u := q - p
    let v := s - r
    let t : ℝ := cross2 (r - p) v / cross2 u v
    let x : ℝ × ℝ := p + t • u
    have hxl₁ : x ∈ l₁ := by
      rw [mem_coord_line_iff_cross2 hpq hp hq]
      simp only [x, u, cross2, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    have hxl₂ : x ∈ l₂ := by
      rw [mem_coord_line_iff_cross2 hrs hr hs]
      have hcal : cross2 v (x - r) = 0 := by
        have ht : t * cross2 u v = cross2 (r - p) v := div_mul_cancel₀ _ hne
        have hmul : cross2 u v * cross2 v (x - r) = 0 := by
          have hexp : cross2 u v * cross2 v (x - r) =
              cross2 u v * cross2 v (p - r) + (t * cross2 u v) * cross2 v u := by
            simp only [x, u, v, cross2, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
              Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
            ring
          rw [hexp, ht]
          simp only [u, v, cross2, Prod.fst_sub, Prod.snd_sub]
          ring
        exact (mul_eq_zero.mp hmul).resolve_left hne
      exact hcal
    have heq : l₁ = l₂ := hpar.eq_of_mem hxl₁ hxl₂
    have hr₁ : r ∈ l₁ := heq ▸ hr
    have hs₁ : s ∈ l₁ := heq ▸ hs
    have hcr := (mem_coord_line_iff_cross2 hpq hp hq).mp hr₁
    have hcs := (mem_coord_line_iff_cross2 hpq hp hq).mp hs₁
    apply hne
    simp only [cross2, Prod.fst_sub, Prod.snd_sub] at hcr hcs ⊢
    linarith
  · intro hzero
    by_cases heq : l₁ = l₂
    · exact Or.inl heq
    · refine Or.inr fun x ⟨hx₁, hx₂⟩ ↦ heq ?_
      have hcr₁ := (mem_coord_line_iff_cross2 hpq hp hq).mp hx₁
      have hcr₂ := (mem_coord_line_iff_cross2 hrs hr hs).mp hx₂
      have hsr_mem : ∀ y : ℝ × ℝ, cross2 (s - r) (y - r) = 0 → cross2 (q - p) (y - p) = 0 := by
        intro y hy
        have hsr_ne : s.1 - r.1 ≠ 0 ∨ s.2 - r.2 ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hrs
          ext <;> linarith
        simp only [cross2, Prod.fst_sub, Prod.snd_sub] at hzero hcr₁ hcr₂ hy ⊢
        rcases hsr_ne with h1 | h2
        · have hmul : (s.1 - r.1) * ((q.1 - p.1) * (y.2 - p.2) - (q.2 - p.2) * (y.1 - p.1)) = 0 :=
            by linear_combination (q.1 - p.1) * hy + (y.1 - x.1) * hzero +
              (s.1 - r.1) * hcr₁ - (q.1 - p.1) * hcr₂
          exact (mul_eq_zero.mp hmul).resolve_left h1
        · have hmul : (s.2 - r.2) * ((q.1 - p.1) * (y.2 - p.2) - (q.2 - p.2) * (y.1 - p.1)) = 0 :=
            by linear_combination (q.2 - p.2) * hy + (y.2 - x.2) * hzero +
              (s.2 - r.2) * hcr₁ - (q.2 - p.2) * hcr₂
          exact (mul_eq_zero.mp hmul).resolve_left h2
      have hr₁ : r ∈ l₁ := (mem_coord_line_iff_cross2 hpq hp hq).mpr
        (hsr_mem r (by simp [cross2]))
      have hs₁ : s ∈ l₁ := (mem_coord_line_iff_cross2 hpq hp hq).mpr
        (hsr_mem s (by simp [cross2]; ring))
      exact PartialLinear.eq_of_ne_point hrs hr₁ hs₁ hr hs

private lemma cramer_decomp {e₁ e₂ : ℝ × ℝ} (hdet : cross2 e₁ e₂ ≠ 0) (v : ℝ × ℝ) :
    ∃ α β : ℝ, v = α • e₁ + β • e₂ := by
  refine ⟨cross2 v e₂ / cross2 e₁ e₂, cross2 e₁ v / cross2 e₁ e₂, ?_⟩
  have h1 : cross2 e₁ e₂ * v.1 =
      cross2 e₁ e₂ * (cross2 v e₂ / cross2 e₁ e₂ * e₁.1 + cross2 e₁ v / cross2 e₁ e₂ * e₂.1) := by
    have ha : cross2 e₁ e₂ * (cross2 v e₂ / cross2 e₁ e₂) = cross2 v e₂ :=
      mul_div_cancel₀ _ hdet
    have hb : cross2 e₁ e₂ * (cross2 e₁ v / cross2 e₁ e₂) = cross2 e₁ v :=
      mul_div_cancel₀ _ hdet
    calc cross2 e₁ e₂ * v.1
        = cross2 v e₂ * e₁.1 + cross2 e₁ v * e₂.1 := by simp only [cross2]; ring
      _ = (cross2 e₁ e₂ * (cross2 v e₂ / cross2 e₁ e₂)) * e₁.1 +
          (cross2 e₁ e₂ * (cross2 e₁ v / cross2 e₁ e₂)) * e₂.1 := by rw [ha, hb]
      _ = _ := by ring
  have h2 : cross2 e₁ e₂ * v.2 =
      cross2 e₁ e₂ * (cross2 v e₂ / cross2 e₁ e₂ * e₁.2 + cross2 e₁ v / cross2 e₁ e₂ * e₂.2) := by
    have ha : cross2 e₁ e₂ * (cross2 v e₂ / cross2 e₁ e₂) = cross2 v e₂ :=
      mul_div_cancel₀ _ hdet
    have hb : cross2 e₁ e₂ * (cross2 e₁ v / cross2 e₁ e₂) = cross2 e₁ v :=
      mul_div_cancel₀ _ hdet
    calc cross2 e₁ e₂ * v.2
        = cross2 v e₂ * e₁.2 + cross2 e₁ v * e₂.2 := by simp only [cross2]; ring
      _ = (cross2 e₁ e₂ * (cross2 v e₂ / cross2 e₁ e₂)) * e₁.2 +
          (cross2 e₁ e₂ * (cross2 e₁ v / cross2 e₁ e₂)) * e₂.2 := by rw [ha, hb]
      _ = _ := by ring
  ext
  · exact mul_left_cancel₀ hdet h1
  · exact mul_left_cancel₀ hdet h2

end AffineCoordHelpers

section ArchimedeanChain

/-- A displacement `w : ℝ × ℝ` defines a strictly non-degenerate affine `wLD` step from a
non-degenerate triangle `(a, b, c)` to its translate `(a + w, b + w, c + w)` when:
1. `(a, b, c)` is a triangle in `(ℝ × ℝ, AffinePlaneLine ℝ)`,
2. `w` is not parallel to any of the three sides `ab`, `ac`, `bc`, and
3. one of the three vertex-on-opposite-side `wLD` incidences holds: `a + w ∈ bc`,
   `a ∈ (b + w)(c + w)`, or `c + w ∈ ab`. -/
def IsAffineWLDStep (a b c w : ℝ × ℝ) : Prop :=
  IsTriangle (AffinePlaneLine ℝ) a b c ∧
  ¬ CollinearTriple (AffinePlaneLine ℝ) a b (a + w) ∧
  ¬ CollinearTriple (AffinePlaneLine ℝ) a c (a + w) ∧
  ¬ CollinearTriple (AffinePlaneLine ℝ) b c (b + w) ∧
  (CollinearTriple (AffinePlaneLine ℝ) (a + w) b c ∨
   CollinearTriple (AffinePlaneLine ℝ) a (b + w) (c + w) ∨
   CollinearTriple (AffinePlaneLine ℝ) (c + w) a b)

/-- Definitional unfolding of `IsAffineWLDStep`. -/
lemma isAffineWLDStep_def (a b c w : ℝ × ℝ) :
    IsAffineWLDStep a b c w =
      (IsTriangle (AffinePlaneLine ℝ) a b c ∧
       ¬ CollinearTriple (AffinePlaneLine ℝ) a b (a + w) ∧
       ¬ CollinearTriple (AffinePlaneLine ℝ) a c (a + w) ∧
       ¬ CollinearTriple (AffinePlaneLine ℝ) b c (b + w) ∧
       (CollinearTriple (AffinePlaneLine ℝ) (a + w) b c ∨
        CollinearTriple (AffinePlaneLine ℝ) a (b + w) (c + w) ∨
        CollinearTriple (AffinePlaneLine ℝ) (c + w) a b)) := by
  rw [IsAffineWLDStep]

/-- Explicit characterization of `IsAffineWLDStep`. -/
@[simp] lemma isAffineWLDStep_iff {a b c w : ℝ × ℝ} :
    IsAffineWLDStep a b c w ↔
      IsTriangle (AffinePlaneLine ℝ) a b c ∧
      ¬ CollinearTriple (AffinePlaneLine ℝ) a b (a + w) ∧
      ¬ CollinearTriple (AffinePlaneLine ℝ) a c (a + w) ∧
      ¬ CollinearTriple (AffinePlaneLine ℝ) b c (b + w) ∧
      (CollinearTriple (AffinePlaneLine ℝ) (a + w) b c ∨
       CollinearTriple (AffinePlaneLine ℝ) a (b + w) (c + w) ∨
       CollinearTriple (AffinePlaneLine ℝ) (c + w) a b) := by
  rw [IsAffineWLDStep]

private lemma isAffineWLDStep_of_coords {a b c : ℝ × ℝ}
    (htri : IsTriangle (AffinePlaneLine ℝ) a b c) {x y : ℝ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0)
    (hinc : x + y = 1 ∨ x + y = -1 ∨ y = -1) :
    IsAffineWLDStep a b c (x • (b - a) + y • (c - a)) := by
  have hdet : cross2 (b - a) (c - a) ≠ 0 := (coord_isTriangle_iff_cross2 a b c).mp htri
  refine ⟨htri, ?_, ?_, ?_, ?_⟩
  · rw [coord_collinear_iff_cross2]
    have hval : cross2 (b - a) (a + (x • (b - a) + y • (c - a)) - a) =
        y * cross2 (b - a) (c - a) := by
      simp only [cross2, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [hval]
    exact mul_ne_zero hy hdet
  · rw [coord_collinear_iff_cross2]
    have hval : cross2 (c - a) (a + (x • (b - a) + y • (c - a)) - a) =
        (-x) * cross2 (b - a) (c - a) := by
      simp only [cross2, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [hval]
    exact mul_ne_zero (neg_ne_zero.mpr hx) hdet
  · rw [coord_collinear_iff_cross2]
    have hval : cross2 (c - b) (b + (x • (b - a) + y • (c - a)) - b) =
        (-(x + y)) * cross2 (b - a) (c - a) := by
      simp only [cross2, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [hval]
    exact mul_ne_zero (neg_ne_zero.mpr hxy) hdet
  · rcases hinc with h1 | h2 | h3
    · left
      rw [coord_collinear_iff_cross2]
      have hval : cross2 (b - (a + (x • (b - a) + y • (c - a))))
          (c - (a + (x • (b - a) + y • (c - a)))) =
          (1 - (x + y)) * cross2 (b - a) (c - a) := by
        simp only [cross2, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      rw [hval, h1, sub_self, zero_mul]
    · right; left
      rw [coord_collinear_iff_cross2]
      have hval : cross2 (b + (x • (b - a) + y • (c - a)) - a)
          (c + (x • (b - a) + y • (c - a)) - a) =
          (1 + (x + y)) * cross2 (b - a) (c - a) := by
        simp only [cross2, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      rw [hval, h2]; ring
    · right; right
      rw [coord_collinear_iff_cross2]
      have hval : cross2 (a - (c + (x • (b - a) + y • (c - a))))
          (b - (c + (x • (b - a) + y • (c - a)))) =
          (1 + y) * cross2 (b - a) (c - a) := by
        simp only [cross2, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      rw [hval, h3]; ring

/-- **Archimedean finite `wLD`-chain theorem** in the Euclidean affine plane
`(ℝ × ℝ, AffinePlaneLine ℝ)`: for every non-degenerate triangle `(a, b, c)` and every
translation vector `v : ℝ × ℝ`, there exist `N : ℕ` and a finite sequence of cumulative
displacements `u : Fin (N + 1) → ℝ × ℝ` with `u 0 = 0`, `u (Fin.last N) = v`, such that every
consecutive transition is a strictly non-degenerate affine `wLD` step (`IsAffineWLDStep`). -/
theorem exists_archimedean_wld_chain {a b c : ℝ × ℝ}
    (htri : IsTriangle (AffinePlaneLine ℝ) a b c) (v : ℝ × ℝ) :
    ∃ (N : ℕ) (u : Fin (N + 1) → ℝ × ℝ),
      u 0 = 0 ∧
      u (Fin.last N) = v ∧
      ∀ k : Fin N,
        IsAffineWLDStep (a + u k.castSucc) (b + u k.castSucc) (c + u k.castSucc)
          (u k.succ - u k.castSucc) := by
  let e₁ : ℝ × ℝ := b - a
  let e₂ : ℝ × ℝ := c - a
  have hdet : cross2 e₁ e₂ ≠ 0 := (coord_isTriangle_iff_cross2 a b c).mp htri
  obtain ⟨α, β, hv⟩ := cramer_decomp hdet v
  let n : ℕ := max 1 (Nat.ceil (max (α + β + 3) (3 / 2 * (β + 3))) + 1)
  have hn_gt_max : max (α + β + 3) (3 / 2 * (β + 3)) < (n : ℝ) := by
    have h1 : (Nat.ceil (max (α + β + 3) (3 / 2 * (β + 3))) + 1 : ℕ) ≤ n := le_max_right _ _
    have h2 : max (α + β + 3) (3 / 2 * (β + 3)) ≤
        (Nat.ceil (max (α + β + 3) (3 / 2 * (β + 3))) : ℝ) := Nat.le_ceil _
    have h1' : (Nat.ceil (max (α + β + 3) (3 / 2 * (β + 3))) : ℝ) + 1 ≤ (n : ℝ) := by
      exact_mod_cast h1
    linarith
  have hn_gt₁ : α + β + 3 < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hn_gt_max
  have hn_gt₂ : 3 / 2 * (β + 3) < (n : ℝ) := lt_of_le_of_lt (le_max_right _ _) hn_gt_max
  let u : Fin (n + 2 + 1) → ℝ × ℝ := fun i ↦
    if i.1 ≤ n then
      ((i.1 : ℝ) / 3) • e₁ + (2 * (i.1 : ℝ) / 3) • e₂
    else if i.1 = n + 1 then
      ((n : ℝ) - β - 2) • e₁ + (β + 1) • e₂
    else
      v
  have hu_le : ∀ i : Fin (n + 2 + 1), i.1 ≤ n →
      u i = ((i.1 : ℝ) / 3) • e₁ + (2 * (i.1 : ℝ) / 3) • e₂ := fun i hi ↦ by
    simp only [u, hi, ↓reduceIte]
  have hu_n1 : ∀ i : Fin (n + 2 + 1), i.1 = n + 1 →
      u i = ((n : ℝ) - β - 2) • e₁ + (β + 1) • e₂ := fun i hi ↦ by
    have h1 : ¬ (i.1 ≤ n) := by omega
    simp only [u, h1, ↓reduceIte]
    simp only [hi, ↓reduceIte]
  have hu_n2 : ∀ i : Fin (n + 2 + 1), i.1 = n + 2 → u i = v := fun i hi ↦ by
    have h1 : ¬ (i.1 ≤ n) := by omega
    have h2 : ¬ (i.1 = n + 1) := by omega
    simp only [u, h1, h2, ↓reduceIte]
  refine ⟨n + 2, u, ?_, ?_, ?_⟩
  · rw [hu_le 0 (by simp)]
    simp
  · exact hu_n2 (Fin.last (n + 2)) rfl
  · intro k
    have htri_k : IsTriangle (AffinePlaneLine ℝ)
        (a + u k.castSucc) (b + u k.castSucc) (c + u k.castSucc) :=
      isTriangle_translate htri (u k.castSucc)
    have hsub₁ : (b + u k.castSucc) - (a + u k.castSucc) = e₁ := by
      simp [e₁, add_sub_add_right_eq_sub]
    have hsub₂ : (c + u k.castSucc) - (a + u k.castSucc) = e₂ := by
      simp [e₂, add_sub_add_right_eq_sub]
    by_cases hk : k.1 < n
    · have hdiff : u k.succ - u k.castSucc =
          (1 / 3 : ℝ) • ((b + u k.castSucc) - (a + u k.castSucc)) +
            (2 / 3 : ℝ) • ((c + u k.castSucc) - (a + u k.castSucc)) := by
        rw [hsub₁, hsub₂, hu_le k.succ (by simp; omega), hu_le k.castSucc (by simp; omega)]
        simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
        ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
      rw [hdiff]
      exact isAffineWLDStep_of_coords htri_k (by norm_num) (by norm_num) (by norm_num)
        (Or.inl (by norm_num))
    · by_cases hkn : k.1 = n
      · have hdiff : u k.succ - u k.castSucc =
            (2 * (n : ℝ) / 3 - β - 2) • ((b + u k.castSucc) - (a + u k.castSucc)) +
              (β + 1 - 2 * (n : ℝ) / 3) • ((c + u k.castSucc) - (a + u k.castSucc)) := by
          rw [hsub₁, hsub₂, hu_n1 k.succ (by simp [hkn]), hu_le k.castSucc (by simp [hkn])]
          simp only [Fin.val_castSucc, hkn]
          ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
        rw [hdiff]
        exact isAffineWLDStep_of_coords htri_k (by linarith) (by linarith) (by ring_nf; norm_num)
          (Or.inr (Or.inl (by ring)))
      · have hkn1 : k.1 = n + 1 := by omega
        have hdiff : u k.succ - u k.castSucc =
            (α + β + 2 - (n : ℝ)) • ((b + u k.castSucc) - (a + u k.castSucc)) +
              (-1 : ℝ) • ((c + u k.castSucc) - (a + u k.castSucc)) := by
          rw [hsub₁, hsub₂, hu_n2 k.succ (by simp [hkn1]), hu_n1 k.castSucc (by simp [hkn1]), hv]
          ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
        rw [hdiff]
        exact isAffineWLDStep_of_coords htri_k (by linarith) (by norm_num) (by linarith)
          (Or.inr (Or.inr rfl))

/-- **Equivalence-relation propagation along the Archimedean `wLD` chain**: any reflexive,
transitive relation `R` on `AffinePlaneLine ℝ` that relates opposite sides `bc` and
`(b + w)(c + w)` across every strictly non-degenerate affine `wLD` step relates `bc` and
`(b + v)(c + v)` across every translation `v : ℝ × ℝ`. -/
theorem wld_implies_ld_of_equiv_rel_real
    (R : AffinePlaneLine ℝ → AffinePlaneLine ℝ → Prop)
    (hR_refl : ∀ l, R l l)
    (hR_trans : ∀ {l₁ l₂ l₃}, R l₁ l₂ → R l₂ l₃ → R l₁ l₃)
    (hR_wLD : ∀ (a b c w : ℝ × ℝ) (l l' : AffinePlaneLine ℝ),
      IsAffineWLDStep a b c w →
      b ∈ l → c ∈ l → (b + w) ∈ l' → (c + w) ∈ l' → R l l')
    {a b c v : ℝ × ℝ} {l l' : AffinePlaneLine ℝ}
    (htri : IsTriangle (AffinePlaneLine ℝ) a b c)
    (hb : b ∈ l) (hc : c ∈ l) (hb' : b + v ∈ l') (hc' : c + v ∈ l') :
    R l l' := by
  obtain ⟨N, u, hu0, huv, hstep⟩ := exists_archimedean_wld_chain htri v
  have hbc : b ≠ c := by
    intro heq
    exact htri ⟨l, by
      obtain ⟨m, hm, _⟩ := AffinePlane.existsUnique_line (L := AffinePlaneLine ℝ)
        (show a ≠ b from fun h ↦ by
          have := (coord_isTriangle_iff_cross2 a b c).mp htri
          simp [h, cross2] at this)
      exact False.elim ((coord_isTriangle_iff_cross2 a b c).mp htri
        (by simp [heq, cross2]; ring)), hb, hc⟩
  have hchain : ∀ m : ℕ, (hm : m ≤ N) →
      ∀ l_m : AffinePlaneLine ℝ,
        b + u ⟨m, Nat.lt_succ_of_le hm⟩ ∈ l_m →
        c + u ⟨m, Nat.lt_succ_of_le hm⟩ ∈ l_m →
        R l l_m := by
    intro m
    induction m with
    | zero =>
      intro _ l₀ hb₀ hc₀
      have h0 : (⟨0, Nat.zero_lt_succ N⟩ : Fin (N + 1)) = 0 := rfl
      rw [h0, hu0, add_zero] at hb₀ hc₀
      have heq : l = l₀ := PartialLinear.eq_of_ne_point hbc hb hc hb₀ hc₀
      exact heq ▸ hR_refl l
    | succ m ih =>
      intro hm l_succ hb_succ hc_succ
      have hm_lt : m < N := Nat.lt_of_succ_le hm
      have hbm_ne : b + u ⟨m, by omega⟩ ≠ c + u ⟨m, by omega⟩ := fun h ↦ hbc (add_right_cancel h)
      obtain ⟨l_m, ⟨hb_m, hc_m⟩, _⟩ := AffinePlane.existsUnique_line (L := AffinePlaneLine ℝ) hbm_ne
      have hprev : R l l_m := ih (Nat.le_of_lt hm_lt) l_m hb_m hc_m
      let k : Fin N := ⟨m, hm_lt⟩
      have hwk := hstep k
      have hb_eq : (b + u k.castSucc) + (u k.succ - u k.castSucc) = b + u k.succ := by abel
      have hc_eq : (c + u k.castSucc) + (u k.succ - u k.castSucc) = c + u k.succ := by abel
      have hnext : R l_m l_succ := hR_wLD
        (a + u k.castSucc) (b + u k.castSucc) (c + u k.castSucc) (u k.succ - u k.castSucc)
        l_m l_succ hwk hb_m hc_m (hb_eq.symm ▸ hb_succ) (hc_eq.symm ▸ hc_succ)
      exact hR_trans hprev hnext
  have hlast : (⟨N, Nat.lt_succ_self N⟩ : Fin (N + 1)) = Fin.last N := rfl
  exact hchain N le_rfl l' (by rwa [hlast, huv]) (by rwa [hlast, huv])

end ArchimedeanChain

section SyntheticWLDThirdCase

private lemma wld_of_collinear_c'_ab {P L : Type*} [Membership P L] [ProjectivePlane P L]
    (h_wLD : WeakLittleDesargues P L)
    {A B C A' B' C' S X Y Z : P}
    (hP : IsPerspectiveTrianglePair L A B C A' B' C' S)
    (hI : IsSideIntersections L A B C A' B' C' X Y Z)
    (hSXY : CollinearTriple L S X Y)
    (hC' : CollinearTriple L C' A B) :
    CollinearTriple L X Y Z := by
  have _ : Nontrivial P := ProjectivePlane.nontrivial_points (L := L)
  have hXY : X ≠ Y := hP.inter_ne_inter₁₂ hI
  let l_ax : L := join hXY
  have hX_ax : X ∈ l_ax := mem_join_left hXY
  have hY_ax : Y ∈ l_ax := mem_join_right hXY
  have hS_ax : S ∈ l_ax := (collinearTriple_iff_mem_join hXY).mp hSXY.rotateLeft
  have hA_not : A ∉ l_ax := fun hA ↦ hP.isTriangle_vertex_inters hI ⟨l_ax, hA, hX_ax, hY_ax⟩
  have hA'_not : A' ∉ l_ax := fun hA' ↦
    hP.symm.isTriangle_vertex_inters hI.symm ⟨l_ax, hA', hX_ax, hY_ax⟩
  have hB_not : B ∉ l_ax := fun hB ↦ by
    have hXB : X ≠ B := hP.inter_ne_right hI.x_a'b'
    exact hA_not (mem_of_collinearTriple hXB hI.x_ab.rotateRight.swap₂₃ hX_ax hB)
  have hC_not : C ∉ l_ax := fun hC ↦ by
    have hYC : Y ≠ C := hP.swap₂₃.inter_ne_right hI.y_a'c'
    exact hA_not (mem_of_collinearTriple hYC hI.y_ac.rotateRight.swap₂₃ hY_ax hC)
  have hC'_not : C' ∉ l_ax := fun hC'_ax ↦ by
    have hYC' : Y ≠ C' := hP.swap₂₃.inter_ne_right' hI.y_ac
    exact hA'_not (mem_of_collinearTriple hYC' hI.y_a'c'.rotateRight.swap₂₃ hY_ax hC'_ax)
  let l_bc : L := join hP.tri₁.ne₂₃
  have hB_bc : B ∈ l_bc := mem_join_left hP.tri₁.ne₂₃
  have hC_bc : C ∈ l_bc := mem_join_right hP.tri₁.ne₂₃
  have hl_bc_ne_ax : l_bc ≠ l_ax := fun h ↦ hB_not (h ▸ hB_bc)
  let Z₀ : P := meet hl_bc_ne_ax
  have hZ₀_bc : Z₀ ∈ l_bc := mem_meet_left hl_bc_ne_ax
  have hZ₀_ax : Z₀ ∈ l_ax := mem_meet_right hl_bc_ne_ax
  have hC'_ne_Z₀ : C' ≠ Z₀ := fun h ↦ hC'_not (h ▸ hZ₀_ax)
  let l_new : L := join hC'_ne_Z₀
  have hC'_new : C' ∈ l_new := mem_join_left hC'_ne_Z₀
  have hZ₀_new : Z₀ ∈ l_new := mem_join_right hC'_ne_Z₀
  let l_sb : L := join hP.center_ne_b
  have hS_sb : S ∈ l_sb := mem_join_left hP.center_ne_b
  have hB_sb : B ∈ l_sb := mem_join_right hP.center_ne_b
  have hl_sb_ne_ax : l_sb ≠ l_ax := fun h ↦ hB_not (h ▸ hB_sb)
  have hZ₀_ne_S : Z₀ ≠ S := fun h ↦ hP.ray_bc ⟨l_bc, h ▸ hZ₀_bc, hB_bc, hC_bc⟩
  have hl_new_ne_ax : l_new ≠ l_ax := fun h ↦ hC'_not (h ▸ hC'_new)
  have hl_new_ne_sb : l_new ≠ l_sb := fun h ↦ by
    have hZ₀_sb : Z₀ ∈ l_sb := h ▸ hZ₀_new
    exact hZ₀_ne_S (point_eq_of_mem_mem hl_sb_ne_ax hZ₀_sb hS_sb hZ₀_ax hS_ax)
  let B₃ : P := meet hl_new_ne_sb
  have hB₃_new : B₃ ∈ l_new := mem_meet_left hl_new_ne_sb
  have hB₃_sb : B₃ ∈ l_sb := mem_meet_right hl_new_ne_sb
  have hB₃_not_ax : B₃ ∉ l_ax := fun hB₃_ax ↦ by
    have hB₃_eq_S : B₃ = S := point_eq_of_mem_mem hl_sb_ne_ax hB₃_sb hS_sb hB₃_ax hS_ax
    exact hl_new_ne_ax (line_eq_of_mem_mem hZ₀_ne_S hZ₀_new (hB₃_eq_S ▸ hB₃_new) hZ₀_ax hS_ax)
  have hS_ne_B₃ : S ≠ B₃ := fun h ↦ hB₃_not_ax (h ▸ hS_ax)
  have hC'_ne_B₃ : C' ≠ B₃ := fun h ↦ by
    have hC'_sb : C' ∈ l_sb := h ▸ hB₃_sb
    have hC_sb : C ∈ l_sb :=
      mem_of_collinearTriple hP.center_ne_c' hP.persp.2.2.rotateRight.swap₂₃ hS_sb hC'_sb
    exact hP.ray_bc ⟨l_sb, hS_sb, hB_sb, hC_sb⟩
  have hB_ne_B₃ : B ≠ B₃ := fun h ↦ by
    have hB_new : B ∈ l_new := h ▸ hB₃_new
    have hB_ne_Z₀ : B ≠ Z₀ := fun hb ↦ hB_not (hb ▸ hZ₀_ax)
    have hnew_bc : l_new = l_bc := line_eq_of_mem_mem hB_ne_Z₀ hB_new hZ₀_new hB_bc hZ₀_bc
    have hC'_bc : C' ∈ l_bc := hnew_bc ▸ hC'_new
    have hC'_ab : C' ∈ join (L := L) hP.tri₁.ne₁₂ :=
      (collinearTriple_iff_mem_join hP.tri₁.ne₁₂).mp hC'.rotateLeft
    have hab_ne_bc : join (L := L) hP.tri₁.ne₁₂ ≠ l_bc := fun heq ↦
      hP.tri₁ ⟨l_bc, heq ▸ mem_join_left hP.tri₁.ne₁₂, hB_bc, hC_bc⟩
    have hC'_eq_B : C' = B :=
      point_eq_of_mem_mem hab_ne_bc hC'_ab (mem_join_right hP.tri₁.ne₁₂) hC'_bc hB_bc
    have hC_sb : C ∈ l_sb :=
      mem_of_collinearTriple hP.center_ne_c' hP.persp.2.2.rotateRight.swap₂₃
        hS_sb (hC'_eq_B ▸ hB_sb)
    exact hP.ray_bc ⟨l_sb, hS_sb, hB_sb, hC_sb⟩
  have hY_ne_Z₀ : Y ≠ Z₀ := fun h ↦ by
    have hY_bc : Y ∈ l_bc := h ▸ hZ₀_bc
    have hY_ac : Y ∈ join (L := L) hP.tri₁.ne₁₃ :=
      (collinearTriple_iff_mem_join hP.tri₁.ne₁₃).mp hI.y_ac
    have hac_ne_bc : join (L := L) hP.tri₁.ne₁₃ ≠ l_bc := fun heq ↦
      hP.tri₁ ⟨l_bc, heq ▸ mem_join_left hP.tri₁.ne₁₃, hB_bc, hC_bc⟩
    have hY_eq_C : Y = C :=
      point_eq_of_mem_mem hac_ne_bc hY_ac (mem_join_right hP.tri₁.ne₁₃) hY_bc hC_bc
    exact hC_not (hY_eq_C ▸ hY_ax)
  have htri₃ : IsTriangle L C' A' B₃ := fun hcol ↦ by
    have hA'_new : A' ∈ l_new := mem_of_collinearTriple hC'_ne_B₃ hcol.swap₂₃ hC'_new hB₃_new
    have hnew_a'c' : l_new = join hP.tri₂.ne₁₃ :=
      eq_join_of_mem hP.tri₂.ne₁₃ hA'_new hC'_new
    have hY_new : Y ∈ l_new :=
      hnew_a'c' ▸ (collinearTriple_iff_mem_join hP.tri₂.ne₁₃).mp hI.y_a'c'
    exact hY_ne_Z₀ (point_eq_of_mem_mem hl_new_ne_ax hY_new hZ₀_new hY_ax hZ₀_ax)
  have hP₃ : IsPerspectiveTrianglePair L C A B C' A' B₃ S :=
    { tri₁ := hP.tri₁.rotateRight
      tri₂ := htri₃
      persp := ⟨hP.persp.2.2, hP.persp.1, ⟨l_sb, hB_sb, hB₃_sb, hS_sb⟩⟩
      center_ne_a := hP.center_ne_c
      center_ne_b := hP.center_ne_a
      center_ne_c := hP.center_ne_b
      center_ne_a' := hP.center_ne_c'
      center_ne_b' := hP.center_ne_a'
      center_ne_c' := hS_ne_B₃
      ne_a := hP.ne_c
      ne_b := hP.ne_a
      ne_c := hB_ne_B₃
      ray_ab := fun hc ↦ hP.ray_ac hc.swap₂₃
      ray_ac := fun hc ↦ hP.ray_bc hc.swap₂₃
      ray_bc := hP.ray_ab }
  have h_ab_ne_a'b₃ : join (L := L) hP₃.tri₁.ne₂₃ ≠ join (L := L) hP₃.tri₂.ne₂₃ :=
    hP₃.swap₁₂.swap₂₃.side_ne_side hP₃.tri₁.ne₂₃ hP₃.tri₂.ne₂₃
  let X₃ : P := meet h_ab_ne_a'b₃
  have hI₃ : IsSideIntersections L C A B C' A' B₃ Y Z₀ X₃ :=
    { x_ab := hI.y_ac.swap₁₂
      x_a'b' := hI.y_a'c'.swap₁₂
      y_ac := ⟨l_bc, hC_bc, hB_bc, hZ₀_bc⟩
      y_a'c' := ⟨l_new, hC'_new, hB₃_new, hZ₀_new⟩
      z_bc := (collinearTriple_iff_mem_join hP₃.tri₁.ne₂₃).mpr (mem_meet_left h_ab_ne_a'b₃)
      z_b'c' := (collinearTriple_iff_mem_join hP₃.tri₂.ne₂₃).mpr (mem_meet_right h_ab_ne_a'b₃) }
  have hYZ₀X₃ : CollinearTriple L Y Z₀ X₃ :=
    h_wLD C A B C' A' B₃ S Y Z₀ X₃ hP₃ hI₃ ⟨l_ax, hS_ax, hY_ax, hZ₀_ax⟩ hC'
  have hX₃_ax : X₃ ∈ l_ax := mem_of_collinearTriple hY_ne_Z₀ hYZ₀X₃ hY_ax hZ₀_ax
  have hab_ne_ax : join (L := L) hP.tri₁.ne₁₂ ≠ l_ax := fun h ↦
    hA_not (h ▸ mem_join_left hP.tri₁.ne₁₂)
  have hX₃_eq_X : X₃ = X := point_eq_of_mem_mem hab_ne_ax
    ((collinearTriple_iff_mem_join hP.tri₁.ne₁₂).mp hI₃.z_bc)
    ((collinearTriple_iff_mem_join hP.tri₁.ne₁₂).mp hI.x_ab)
    hX₃_ax hX_ax
  have hX_a'b₃ : X ∈ join (L := L) hP₃.tri₂.ne₂₃ := hX₃_eq_X ▸ mem_meet_right h_ab_ne_a'b₃
  have hXA' : X ≠ A' := hP.inter_ne_left' hI.x_ab
  have ha'b₃_eq : join (L := L) hP₃.tri₂.ne₂₃ = join (L := L) hP.tri₂.ne₁₂ :=
    line_eq_of_mem_mem hXA' hX_a'b₃ (mem_join_left hP₃.tri₂.ne₂₃)
      ((collinearTriple_iff_mem_join hP.tri₂.ne₁₂).mp hI.x_a'b') (mem_join_left hP.tri₂.ne₁₂)
  have hB₃_a'b' : B₃ ∈ join (L := L) hP.tri₂.ne₁₂ := ha'b₃_eq ▸ mem_join_right hP₃.tri₂.ne₂₃
  have hB'_sb : B' ∈ l_sb :=
    mem_of_collinearTriple hP.center_ne_b hP.persp.2.1.rotateRight hS_sb hB_sb
  have ha'b'_ne_sb : join (L := L) hP.tri₂.ne₁₂ ≠ l_sb := fun heq ↦
    hP.symm.ray_ab ⟨join hP.tri₂.ne₁₂, heq ▸ hS_sb,
      mem_join_left hP.tri₂.ne₁₂, mem_join_right hP.tri₂.ne₁₂⟩
  have hB₃_eq_B' : B₃ = B' := point_eq_of_mem_mem ha'b'_ne_sb
    hB₃_a'b' (mem_join_right hP.tri₂.ne₁₂) hB₃_sb hB'_sb
  have hZ₀_b'c' : Z₀ ∈ join (L := L) hP.tri₂.ne₂₃ :=
    (eq_join_of_mem hP.tri₂.ne₂₃ (hB₃_eq_B' ▸ hB₃_new) hC'_new) ▸ hZ₀_new
  have hbc_ne_b'c' : l_bc ≠ join (L := L) hP.tri₂.ne₂₃ :=
    hP.swap₁₂.swap₂₃.side_ne_side hP.tri₁.ne₂₃ hP.tri₂.ne₂₃
  have hZ_eq_Z₀ : Z = Z₀ := point_eq_of_mem_mem hbc_ne_b'c'
    ((collinearTriple_iff_mem_join hP.tri₁.ne₂₃).mp hI.z_bc) hZ₀_bc
    ((collinearTriple_iff_mem_join hP.tri₂.ne₂₃).mp hI.z_b'c') hZ₀_b'c'
  exact ⟨l_ax, hX_ax, hY_ax, hZ_eq_Z₀ ▸ hZ₀_ax⟩

end SyntheticWLDThirdCase

section ProjectiveRealPlane

private lemma exists_collineation_to_stdLineAtInfinity (s : ℙ ℝ (Fin 3 → ℝ)) :
    ∃ B : Matrix.GeneralLinearGroup (Fin 3) ℝ,
      (ofField.collineationOfMatrix B).lineEquiv s = stdLineAtInfinity ℝ := by
  induction s using Projectivization.ind with | h w hw =>
  have hnz : w 0 ≠ 0 ∨ w 1 ≠ 0 ∨ w 2 ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hw
    ext i
    fin_cases i <;> simp [hall]
  have hmk : ∀ M : Matrix (Fin 3) (Fin 3) ℝ, M.det ≠ 0 → (∀ i, M 2 i = w i) →
      ∃ B : Matrix.GeneralLinearGroup (Fin 3) ℝ,
        (ofField.collineationOfMatrix B).lineEquiv (Projectivization.mk ℝ w hw) =
          stdLineAtInfinity ℝ := fun M hdet hrow ↦ by
    let B : Matrix.GeneralLinearGroup (Fin 3) ℝ :=
      Matrix.GeneralLinearGroup.mkOfDetNeZero M hdet
    refine ⟨B, ?_⟩
    apply (ofField.collineationOfMatrix B).lineEquiv.symm.injective
    rw [Equiv.symm_apply_apply, stdLineAtInfinity_def,
      ofField.collineationOfMatrix_lineEquiv_symm_mk]
    refine (Projectivization.mk_eq_mk_iff' ..).mpr ⟨1, ?_⟩
    ext i
    simp only [one_smul, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.transpose_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, mul_zero, mul_one, zero_add]
    exact hrow i
  rcases hnz with h0 | h1 | h2
  · refine hmk (Matrix.of ![![0, 1, 0], ![0, 0, 1], w]) ?_ (fun _ ↦ rfl)
    rw [det_rows_fin3_real]; simp [h0]
  · refine hmk (Matrix.of ![![1, 0, 0], ![0, 0, 1], w]) ?_ (fun _ ↦ rfl)
    rw [det_rows_fin3_real]; simp [h1]
  · refine hmk (Matrix.of ![![1, 0, 0], ![0, 1, 0], w]) ?_ (fun _ ↦ rfl)
    rw [det_rows_fin3_real]; simp [h2]

private lemma iso_perspectiveTrianglePair {P₁ L₁ P₂ L₂ : Type*}
    [Membership P₁ L₁] [Membership P₂ L₂]
    (e : Iso P₁ L₁ P₂ L₂) {A B C A' B' C' S : P₁}
    (hP : IsPerspectiveTrianglePair L₁ A B C A' B' C' S) :
    IsPerspectiveTrianglePair L₂
      (e.pointEquiv A) (e.pointEquiv B) (e.pointEquiv C)
      (e.pointEquiv A') (e.pointEquiv B') (e.pointEquiv C')
      (e.pointEquiv S) where
  tri₁ := e.isTriangle_iff.mpr hP.tri₁
  tri₂ := e.isTriangle_iff.mpr hP.tri₂
  persp := e.inPerspectiveFromPoint_iff.mpr hP.persp
  center_ne_a := e.pointEquiv.injective.ne hP.center_ne_a
  center_ne_b := e.pointEquiv.injective.ne hP.center_ne_b
  center_ne_c := e.pointEquiv.injective.ne hP.center_ne_c
  center_ne_a' := e.pointEquiv.injective.ne hP.center_ne_a'
  center_ne_b' := e.pointEquiv.injective.ne hP.center_ne_b'
  center_ne_c' := e.pointEquiv.injective.ne hP.center_ne_c'
  ne_a := e.pointEquiv.injective.ne hP.ne_a
  ne_b := e.pointEquiv.injective.ne hP.ne_b
  ne_c := e.pointEquiv.injective.ne hP.ne_c
  ray_ab := mt e.collinearTriple_iff.mp hP.ray_ab
  ray_ac := mt e.collinearTriple_iff.mp hP.ray_ac
  ray_bc := mt e.collinearTriple_iff.mp hP.ray_bc

private lemma iso_sideIntersections {P₁ L₁ P₂ L₂ : Type*} [Membership P₁ L₁] [Membership P₂ L₂]
    (e : Iso P₁ L₁ P₂ L₂) {A B C A' B' C' X Y Z : P₁}
    (hI : IsSideIntersections L₁ A B C A' B' C' X Y Z) :
    IsSideIntersections L₂
      (e.pointEquiv A) (e.pointEquiv B) (e.pointEquiv C)
      (e.pointEquiv A') (e.pointEquiv B') (e.pointEquiv C')
      (e.pointEquiv X) (e.pointEquiv Y) (e.pointEquiv Z) where
  x_ab := e.collinearTriple_iff.mpr hI.x_ab
  x_a'b' := e.collinearTriple_iff.mpr hI.x_a'b'
  y_ac := e.collinearTriple_iff.mpr hI.y_ac
  y_a'c' := e.collinearTriple_iff.mpr hI.y_a'c'
  z_bc := e.collinearTriple_iff.mpr hI.z_bc
  z_b'c' := e.collinearTriple_iff.mpr hI.z_b'c'

private lemma vec_inf_ne_zero {v : ℝ × ℝ} (hv : v ≠ 0) :
    (![v.1, v.2, 0] : Fin 3 → ℝ) ≠ 0 := by
  intro h
  apply hv
  ext
  · simpa using congr_fun h 0
  · simpa using congr_fun h 1

private lemma mem_stdLineAtInfinity_dir {v : ℝ × ℝ} (hv : v ≠ 0) :
    Projectivization.mk ℝ ![v.1, v.2, 0] (vec_inf_ne_zero hv) ∈ stdLineAtInfinity ℝ := by
  rw [ofField.mem_iff, stdLineAtInfinity_def, Projectivization.orthogonal_mk]
  simp [dotProduct, Fin.sum_univ_three]

private lemma collinear_coord_dir (p q : ℝ × ℝ) {v : ℝ × ℝ} (hv : v ≠ 0)
    (hcol : cross2 (q - p) v = 0) :
    CollinearTriple (ℙ ℝ (Fin 3 → ℝ))
      (coordToResidualPoint p).1 (coordToResidualPoint q).1
      (Projectivization.mk ℝ ![v.1, v.2, 0] (vec_inf_ne_zero hv)) := by
  rw [coordToResidualPoint_val_eq, coordToResidualPoint_val_eq,
    ofField.collinearTriple_mk_iff_det_eq_zero, det_rows_fin3_real]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  simp only [cross2, Prod.fst_sub, Prod.snd_sub] at hcol
  linarith

private lemma not_collinear_dir_coord (p q : ℝ × ℝ) {v : ℝ × ℝ} (hv : v ≠ 0)
    (hne : cross2 (q - p) v ≠ 0) :
    ¬ CollinearTriple (ℙ ℝ (Fin 3 → ℝ))
      (Projectivization.mk ℝ ![v.1, v.2, 0] (vec_inf_ne_zero hv))
      (coordToResidualPoint p).1 (coordToResidualPoint q).1 := by
  rw [coordToResidualPoint_val_eq, coordToResidualPoint_val_eq,
    ofField.collinearTriple_mk_iff_det_eq_zero, det_rows_fin3_real]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  simp only [cross2, Prod.fst_sub, Prod.snd_sub] at hne
  intro h
  exact hne (by linarith)

private lemma coordToResidualPoint_val_injective :
    Function.Injective (fun p : ℝ × ℝ ↦ (coordToResidualPoint p).1) := fun _ _ h ↦
  residualCoordPointEquiv.symm.injective (Subtype.ext h)

private lemma wld_step_parallel
    (h_wLD : WeakLittleDesargues (ℙ ℝ (Fin 3 → ℝ)) (ℙ ℝ (Fin 3 → ℝ)))
    (a b c w : ℝ × ℝ) (l l' : AffinePlaneLine ℝ)
    (hstep : IsAffineWLDStep a b c w)
    (hb : b ∈ l) (hc : c ∈ l) (hb' : b + w ∈ l') (hc' : c + w ∈ l') :
    Parallel (ℝ × ℝ) l l' := by
  let _ := ofField.projectivePlane ℝ
  rcases hstep with ⟨htri, hnab, hnac, hnbc, hinc⟩
  have hdet : cross2 (b - a) (c - a) ≠ 0 := (coord_isTriangle_iff_cross2 a b c).mp htri
  have hw_ne : w ≠ 0 := fun hw0 ↦ by
    apply hnab
    rw [hw0, add_zero, coord_collinear_iff_cross2]
    simp [cross2]
  have hab_ne : b - a ≠ 0 := fun h ↦ hdet (by simp [h, cross2])
  have hac_ne : c - a ≠ 0 := fun h ↦ hdet (by simp [h, cross2])
  let A := (coordToResidualPoint a).1
  let B := (coordToResidualPoint b).1
  let C := (coordToResidualPoint c).1
  let A' := (coordToResidualPoint (a + w)).1
  let B' := (coordToResidualPoint (b + w)).1
  let C' := (coordToResidualPoint (c + w)).1
  let S := Projectivization.mk ℝ ![w.1, w.2, 0] (vec_inf_ne_zero hw_ne)
  let X := Projectivization.mk ℝ ![(b - a).1, (b - a).2, 0] (vec_inf_ne_zero hab_ne)
  let Y := Projectivization.mk ℝ ![(c - a).1, (c - a).2, 0] (vec_inf_ne_zero hac_ne)
  have hS_inf : S ∈ stdLineAtInfinity ℝ := mem_stdLineAtInfinity_dir hw_ne
  have hX_inf : X ∈ stdLineAtInfinity ℝ := mem_stdLineAtInfinity_dir hab_ne
  have hY_inf : Y ∈ stdLineAtInfinity ℝ := mem_stdLineAtInfinity_dir hac_ne
  have hP : IsPerspectiveTrianglePair (ℙ ℝ (Fin 3 → ℝ)) A B C A' B' C' S :=
    { tri₁ := fun hcol ↦ htri ((coord_collinear_iff_proj a b c).mpr hcol)
      tri₂ := fun hcol ↦ (isTriangle_translate htri w)
        ((coord_collinear_iff_proj (a + w) (b + w) (c + w)).mpr hcol)
      persp := ⟨collinear_coord_dir a (a + w) hw_ne (by simp [cross2]; ring),
        collinear_coord_dir b (b + w) hw_ne (by simp [cross2]; ring),
        collinear_coord_dir c (c + w) hw_ne (by simp [cross2]; ring)⟩
      center_ne_a := fun h ↦ (coordToResidualPoint a).2 (by simpa [A, h] using hS_inf)
      center_ne_b := fun h ↦ (coordToResidualPoint b).2 (by simpa [B, h] using hS_inf)
      center_ne_c := fun h ↦ (coordToResidualPoint c).2 (by simpa [C, h] using hS_inf)
      center_ne_a' := fun h ↦ (coordToResidualPoint (a + w)).2 (by simpa [A', h] using hS_inf)
      center_ne_b' := fun h ↦ (coordToResidualPoint (b + w)).2 (by simpa [B', h] using hS_inf)
      center_ne_c' := fun h ↦ (coordToResidualPoint (c + w)).2 (by simpa [C', h] using hS_inf)
      ne_a := fun h ↦ hw_ne (by simpa using (coordToResidualPoint_val_injective h).symm)
      ne_b := fun h ↦ hw_ne (by simpa using (coordToResidualPoint_val_injective h).symm)
      ne_c := fun h ↦ hw_ne (by simpa using (coordToResidualPoint_val_injective h).symm)
      ray_ab := not_collinear_dir_coord a b hw_ne (by
        have := mt (coord_collinear_iff_cross2 a b (a + w)).mpr hnab
        simpa [add_sub_cancel_left] using this)
      ray_ac := not_collinear_dir_coord a c hw_ne (by
        have := mt (coord_collinear_iff_cross2 a c (a + w)).mpr hnac
        simpa [add_sub_cancel_left] using this)
      ray_bc := not_collinear_dir_coord b c hw_ne (by
        have := mt (coord_collinear_iff_cross2 b c (b + w)).mpr hnbc
        simpa [add_sub_cancel_left] using this) }
  have _ : Nontrivial (ℙ ℝ (Fin 3 → ℝ)) :=
    ProjectivePlane.nontrivial_points (L := ℙ ℝ (Fin 3 → ℝ))
  have hbc_ne : join (L := ℙ ℝ (Fin 3 → ℝ)) hP.tri₁.ne₂₃ ≠
      join (L := ℙ ℝ (Fin 3 → ℝ)) hP.tri₂.ne₂₃ :=
    hP.swap₁₂.swap₂₃.side_ne_side hP.tri₁.ne₂₃ hP.tri₂.ne₂₃
  let Z : ℙ ℝ (Fin 3 → ℝ) := meet hbc_ne
  have hI : IsSideIntersections (ℙ ℝ (Fin 3 → ℝ)) A B C A' B' C' X Y Z :=
    { x_ab := collinear_coord_dir a b hab_ne (by simp [cross2]; ring)
      x_a'b' := collinear_coord_dir (a + w) (b + w) hab_ne (by
        simp [add_sub_add_right_eq_sub, cross2]; ring)
      y_ac := collinear_coord_dir a c hac_ne (by simp [cross2]; ring)
      y_a'c' := collinear_coord_dir (a + w) (c + w) hac_ne (by
        simp [add_sub_add_right_eq_sub, cross2]; ring)
      z_bc := (collinearTriple_iff_mem_join hP.tri₁.ne₂₃).mpr (mem_meet_left hbc_ne)
      z_b'c' := (collinearTriple_iff_mem_join hP.tri₂.ne₂₃).mpr (mem_meet_right hbc_ne) }
  have hSXY : CollinearTriple (ℙ ℝ (Fin 3 → ℝ)) S X Y :=
    ⟨stdLineAtInfinity ℝ, hS_inf, hX_inf, hY_inf⟩
  have hXYZ : CollinearTriple (ℙ ℝ (Fin 3 → ℝ)) X Y Z := by
    rcases hinc with h1 | h2 | h3
    · exact h_wLD A B C A' B' C' S X Y Z hP hI hSXY
        ((coord_collinear_iff_proj (a + w) b c).mp h1)
    · exact h_wLD A' B' C' A B C S X Y Z hP.symm hI.symm hSXY
        ((coord_collinear_iff_proj a (b + w) (c + w)).mp h2)
    · exact wld_of_collinear_c'_ab h_wLD hP hI hSXY
        ((coord_collinear_iff_proj (c + w) a b).mp h3)
  have hXY : X ≠ Y := hP.inter_ne_inter₁₂ hI
  have hZ_inf : Z ∈ stdLineAtInfinity ℝ := mem_of_collinearTriple hXY hXYZ hX_inf hY_inf
  let l_res := (residualCoordPlaneIso ℝ).lineEquiv.symm l
  let l'_res := (residualCoordPlaneIso ℝ).lineEquiv.symm l'
  have hl_eq : l_res.1 = join (L := ℙ ℝ (Fin 3 → ℝ)) hP.tri₁.ne₂₃ :=
    eq_join_of_mem hP.tri₁.ne₂₃
      ((residualCoordPlaneIso ℝ).symm.mem_iff.mpr hb)
      ((residualCoordPlaneIso ℝ).symm.mem_iff.mpr hc)
  have hl'_eq : l'_res.1 = join (L := ℙ ℝ (Fin 3 → ℝ)) hP.tri₂.ne₂₃ :=
    eq_join_of_mem hP.tri₂.ne₂₃
      ((residualCoordPlaneIso ℝ).symm.mem_iff.mpr hb')
      ((residualCoordPlaneIso ℝ).symm.mem_iff.mpr hc')
  have hres_ne : l_res ≠ l'_res := fun h ↦
    hbc_ne (hl_eq.symm.trans ((congrArg Subtype.val h).trans hl'_eq))
  have hpar_res : Parallel (ResidualPoint (ℙ ℝ (Fin 3 → ℝ)) (stdLineAtInfinity ℝ))
      l_res l'_res := by
    rw [parallel_residual_iff_mkPoint_mem hres_ne]
    have hpt_eq : HasPoints.mkPoint (P := ℙ ℝ (Fin 3 → ℝ))
        (Subtype.coe_ne_coe.mpr hres_ne) = Z := by
      have hax := HasPoints.mkPoint_ax (P := ℙ ℝ (Fin 3 → ℝ)) (Subtype.coe_ne_coe.mpr hres_ne)
      exact eq_meet_of_mem hbc_ne (hl_eq ▸ hax.1) (hl'_eq ▸ hax.2)
    exact hpt_eq.symm ▸ hZ_inf
  have hpar := ((residualCoordPlaneIso ℝ).parallel_iff (l₁ := l_res) (l₂ := l'_res)).mpr hpar_res
  simpa [l_res, l'_res] using hpar

private lemma parallelogram_vertex_eq {a b a' b' : ℝ × ℝ}
    (h_ab : cross2 (b - a) (b' - a') = 0)
    (h_aa' : cross2 (a' - a) (b' - b) = 0)
    (h_ind : cross2 (b - a) (a' - a) ≠ 0) :
    b' = b + (a' - a) := by
  let d := (b' - a') - (b - a)
  have hd_eq : d = (b' - b) - (a' - a) := by ext <;> simp [d] <;> ring
  have hc₁ : cross2 (b - a) d = 0 := by
    simp only [d, cross2, Prod.fst_sub, Prod.snd_sub] at h_ab ⊢
    linarith
  have hc₂ : cross2 (a' - a) d = 0 := by
    rw [hd_eq]
    simp only [cross2, Prod.fst_sub, Prod.snd_sub] at h_aa' ⊢
    linarith
  have hd0 : d = 0 := by
    obtain ⟨α, β, hdecomp⟩ := cramer_decomp h_ind d
    have hβ : β = 0 := by
      have hmul : β * cross2 (b - a) (a' - a) = 0 := by
        have : cross2 (b - a) d = β * cross2 (b - a) (a' - a) := by
          rw [hdecomp]
          simp only [cross2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          ring
        linarith
      exact (mul_eq_zero.mp hmul).resolve_right h_ind
    have hα : α = 0 := by
      have hmul : α * cross2 (b - a) (a' - a) = 0 := by
        have : cross2 (a' - a) d = -α * cross2 (b - a) (a' - a) := by
          rw [hdecomp]
          simp only [cross2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          ring
        linarith
      exact (mul_eq_zero.mp hmul).resolve_right h_ind
    rw [hdecomp, hα, hβ, zero_smul, zero_smul, add_zero]
  ext
  · have := congrArg Prod.fst hd0; simp only [d, Prod.fst_sub, Prod.fst_zero] at this
    simp only [Prod.fst_add, Prod.fst_sub]; linarith
  · have := congrArg Prod.snd hd0; simp only [d, Prod.snd_sub, Prod.snd_zero] at this
    simp only [Prod.snd_add, Prod.snd_sub]; linarith

private lemma ld_of_wld_at_stdLineAtInfinity
    (h_wLD : WeakLittleDesargues (ℙ ℝ (Fin 3 → ℝ)) (ℙ ℝ (Fin 3 → ℝ)))
    {A B C A' B' C' S X Y Z : ℙ ℝ (Fin 3 → ℝ)}
    (hP : IsPerspectiveTrianglePair (ℙ ℝ (Fin 3 → ℝ)) A B C A' B' C' S)
    (hI : IsSideIntersections (ℙ ℝ (Fin 3 → ℝ)) A B C A' B' C' X Y Z)
    (hS_inf : S ∈ stdLineAtInfinity ℝ)
    (hX_inf : X ∈ stdLineAtInfinity ℝ)
    (hY_inf : Y ∈ stdLineAtInfinity ℝ) :
    CollinearTriple (ℙ ℝ (Fin 3 → ℝ)) X Y Z := by
  let _ := ofField.projectivePlane ℝ
  have _ : Nontrivial (ℙ ℝ (Fin 3 → ℝ)) :=
    ProjectivePlane.nontrivial_points (L := ℙ ℝ (Fin 3 → ℝ))
  have hA_not : A ∉ stdLineAtInfinity ℝ := fun hA ↦
    hP.isTriangle_vertex_inters hI ⟨stdLineAtInfinity ℝ, hA, hX_inf, hY_inf⟩
  have hA'_not : A' ∉ stdLineAtInfinity ℝ := fun hA' ↦
    hP.symm.isTriangle_vertex_inters hI.symm ⟨stdLineAtInfinity ℝ, hA', hX_inf, hY_inf⟩
  have hB_not : B ∉ stdLineAtInfinity ℝ := fun hB ↦
    hA_not (mem_of_collinearTriple (hP.inter_ne_right hI.x_a'b')
      hI.x_ab.rotateRight.swap₂₃ hX_inf hB)
  have hB'_not : B' ∉ stdLineAtInfinity ℝ := fun hB' ↦
    hA'_not (mem_of_collinearTriple (hP.inter_ne_right' hI.x_ab)
      hI.x_a'b'.rotateRight.swap₂₃ hX_inf hB')
  have hC_not : C ∉ stdLineAtInfinity ℝ := fun hC ↦
    hA_not (mem_of_collinearTriple (hP.swap₂₃.inter_ne_right hI.y_a'c')
      hI.y_ac.rotateRight.swap₂₃ hY_inf hC)
  have hC'_not : C' ∉ stdLineAtInfinity ℝ := fun hC' ↦
    hA'_not (mem_of_collinearTriple (hP.swap₂₃.inter_ne_right' hI.y_ac)
      hI.y_a'c'.rotateRight.swap₂₃ hY_inf hC')
  let rA : ResidualPoint (ℙ ℝ (Fin 3 → ℝ)) (stdLineAtInfinity ℝ) := ⟨A, hA_not⟩
  let rB : ResidualPoint (ℙ ℝ (Fin 3 → ℝ)) (stdLineAtInfinity ℝ) := ⟨B, hB_not⟩
  let rC : ResidualPoint (ℙ ℝ (Fin 3 → ℝ)) (stdLineAtInfinity ℝ) := ⟨C, hC_not⟩
  let rA' : ResidualPoint (ℙ ℝ (Fin 3 → ℝ)) (stdLineAtInfinity ℝ) := ⟨A', hA'_not⟩
  let rB' : ResidualPoint (ℙ ℝ (Fin 3 → ℝ)) (stdLineAtInfinity ℝ) := ⟨B', hB'_not⟩
  let rC' : ResidualPoint (ℙ ℝ (Fin 3 → ℝ)) (stdLineAtInfinity ℝ) := ⟨C', hC'_not⟩
  let a : ℝ × ℝ := residualCoordPointEquiv rA
  let b : ℝ × ℝ := residualCoordPointEquiv rB
  let c : ℝ × ℝ := residualCoordPointEquiv rC
  let a' : ℝ × ℝ := residualCoordPointEquiv rA'
  let b' : ℝ × ℝ := residualCoordPointEquiv rB'
  let c' : ℝ × ℝ := residualCoordPointEquiv rC'
  have hlift : ∀ (r : ResidualPoint (ℙ ℝ (Fin 3 → ℝ)) (stdLineAtInfinity ℝ)),
      (coordToResidualPoint (residualCoordPointEquiv r)).1 = r.1 := fun r ↦
    congrArg Subtype.val (residualCoordPointEquiv.symm_apply_apply r)
  have htri_abc : IsTriangle (AffinePlaneLine ℝ) a b c := fun hcol ↦
    hP.tri₁ (by simpa only [a, b, c, hlift] using (coord_collinear_iff_proj a b c).mp hcol)
  have hpar_of_inf : ∀ {p q p' q' : ResidualPoint (ℙ ℝ (Fin 3 → ℝ)) (stdLineAtInfinity ℝ)}
      {I : ℙ ℝ (Fin 3 → ℝ)} (hpq : p.1 ≠ q.1) (hp'q' : p'.1 ≠ q'.1),
      CollinearTriple (ℙ ℝ (Fin 3 → ℝ)) p.1 q.1 I →
      CollinearTriple (ℙ ℝ (Fin 3 → ℝ)) p'.1 q'.1 I →
      I ∈ stdLineAtInfinity ℝ →
      cross2 (residualCoordPointEquiv q - residualCoordPointEquiv p)
        (residualCoordPointEquiv q' - residualCoordPointEquiv p') = 0 := by
    intro p q p' q' I hpq hp'q' h1 h2 hI_inf
    let l₁ : ResidualLine (ℙ ℝ (Fin 3 → ℝ)) (stdLineAtInfinity ℝ) :=
      ⟨join hpq, fun h ↦ by
        have hp_mem : p.1 ∈ join (L := ℙ ℝ (Fin 3 → ℝ)) hpq := mem_join_left hpq
        rw [h] at hp_mem
        exact p.2 hp_mem⟩
    let l₂ : ResidualLine (ℙ ℝ (Fin 3 → ℝ)) (stdLineAtInfinity ℝ) :=
      ⟨join hp'q', fun h ↦ by
        have hp'_mem : p'.1 ∈ join (L := ℙ ℝ (Fin 3 → ℝ)) hp'q' := mem_join_left hp'q'
        rw [h] at hp'_mem
        exact p'.2 hp'_mem⟩
    have hpar_res : Parallel (ResidualPoint (ℙ ℝ (Fin 3 → ℝ)) (stdLineAtInfinity ℝ)) l₁ l₂ := by
      by_cases hEq : l₁ = l₂
      · exact hEq ▸ Parallel.refl l₁
      · rw [parallel_residual_iff_mkPoint_mem hEq]
        have hI₁ : I ∈ l₁.1 := (collinearTriple_iff_mem_join hpq).mp h1
        have hI₂ : I ∈ l₂.1 := (collinearTriple_iff_mem_join hp'q').mp h2
        have hpt : HasPoints.mkPoint (P := ℙ ℝ (Fin 3 → ℝ))
            (Subtype.coe_ne_coe.mpr hEq) = I := by
          have hax := HasPoints.mkPoint_ax (P := ℙ ℝ (Fin 3 → ℝ)) (Subtype.coe_ne_coe.mpr hEq)
          exact point_eq_of_mem_mem (Subtype.coe_ne_coe.mpr hEq) hax.1 hI₁ hax.2 hI₂
        exact hpt.symm ▸ hI_inf
    have hpar_aff : Parallel (ℝ × ℝ) ((residualCoordPlaneIso ℝ).lineEquiv l₁)
        ((residualCoordPlaneIso ℝ).lineEquiv l₂) :=
      (residualCoordPlaneIso ℝ).parallel_iff.mpr hpar_res
    exact (parallel_coord_iff_cross2
      (residualCoordPointEquiv.injective.ne (Subtype.coe_ne_coe.mp hpq))
      (residualCoordPointEquiv.injective.ne (Subtype.coe_ne_coe.mp hp'q'))
      ((residualCoordPlaneIso ℝ).mem_iff.mpr (mem_residual_iff.mpr (mem_join_left hpq)))
      ((residualCoordPlaneIso ℝ).mem_iff.mpr (mem_residual_iff.mpr (mem_join_right hpq)))
      ((residualCoordPlaneIso ℝ).mem_iff.mpr (mem_residual_iff.mpr (mem_join_left hp'q')))
      ((residualCoordPlaneIso ℝ).mem_iff.mpr (mem_residual_iff.mpr (mem_join_right hp'q')))).mp
      hpar_aff
  have h_ab_par : cross2 (b - a) (b' - a') = 0 :=
    hpar_of_inf (p := rA) (q := rB) (p' := rA') (q' := rB')
      hP.tri₁.ne₁₂ hP.tri₂.ne₁₂ hI.x_ab hI.x_a'b' hX_inf
  have h_ac_par : cross2 (c - a) (c' - a') = 0 :=
    hpar_of_inf (p := rA) (q := rC) (p' := rA') (q' := rC')
      hP.tri₁.ne₁₃ hP.tri₂.ne₁₃ hI.y_ac hI.y_a'c' hY_inf
  have h_aa'_bb' : cross2 (a' - a) (b' - b) = 0 :=
    hpar_of_inf (p := rA) (q := rA') (p' := rB) (q' := rB')
      hP.ne_a hP.ne_b hP.persp.1 hP.persp.2.1 hS_inf
  have h_aa'_cc' : cross2 (a' - a) (c' - c) = 0 :=
    hpar_of_inf (p := rA) (q := rA') (p' := rC) (q' := rC')
      hP.ne_a hP.ne_c hP.persp.1 hP.persp.2.2 hS_inf
  have h_ind_ab : cross2 (b - a) (a' - a) ≠ 0 := fun h0 ↦ by
    have hcol := (coord_collinear_iff_cross2 a b a').mpr h0
    have hcol_p : CollinearTriple (ℙ ℝ (Fin 3 → ℝ)) A B A' := by
      simpa only [a, b, a', hlift] using (coord_collinear_iff_proj a b a').mp hcol
    have hS_ab : S ∈ join (L := ℙ ℝ (Fin 3 → ℝ)) hP.tri₁.ne₁₂ :=
      mem_of_collinearTriple hP.ne_a hP.persp.1 (mem_join_left hP.tri₁.ne₁₂)
        ((collinearTriple_iff_mem_join hP.tri₁.ne₁₂).mp hcol_p)
    exact hP.ray_ab ⟨join hP.tri₁.ne₁₂, hS_ab,
      mem_join_left hP.tri₁.ne₁₂, mem_join_right hP.tri₁.ne₁₂⟩
  have h_ind_ac : cross2 (c - a) (a' - a) ≠ 0 := fun h0 ↦ by
    have hcol := (coord_collinear_iff_cross2 a c a').mpr h0
    have hcol_p : CollinearTriple (ℙ ℝ (Fin 3 → ℝ)) A C A' := by
      simpa only [a, c, a', hlift] using (coord_collinear_iff_proj a c a').mp hcol
    have hS_ac : S ∈ join (L := ℙ ℝ (Fin 3 → ℝ)) hP.tri₁.ne₁₃ :=
      mem_of_collinearTriple hP.ne_a hP.persp.1 (mem_join_left hP.tri₁.ne₁₃)
        ((collinearTriple_iff_mem_join hP.tri₁.ne₁₃).mp hcol_p)
    exact hP.ray_ac ⟨join hP.tri₁.ne₁₃, hS_ac,
      mem_join_left hP.tri₁.ne₁₃, mem_join_right hP.tri₁.ne₁₃⟩
  have hb'_eq : b' = b + (a' - a) := parallelogram_vertex_eq h_ab_par h_aa'_bb' h_ind_ab
  have hc'_eq : c' = c + (a' - a) := parallelogram_vertex_eq h_ac_par h_aa'_cc' h_ind_ac
  let l_bc_res : ResidualLine (ℙ ℝ (Fin 3 → ℝ)) (stdLineAtInfinity ℝ) :=
    ⟨join hP.tri₁.ne₂₃, fun h ↦ hB_not (h ▸ mem_join_left hP.tri₁.ne₂₃)⟩
  let l_b'c'_res : ResidualLine (ℙ ℝ (Fin 3 → ℝ)) (stdLineAtInfinity ℝ) :=
    ⟨join hP.tri₂.ne₂₃, fun h ↦ hB'_not (h ▸ mem_join_left hP.tri₂.ne₂₃)⟩
  let l_bc_aff : AffinePlaneLine ℝ := (residualCoordPlaneIso ℝ).lineEquiv l_bc_res
  let l_b'c'_aff : AffinePlaneLine ℝ := (residualCoordPlaneIso ℝ).lineEquiv l_b'c'_res
  have hb_mem : b ∈ l_bc_aff :=
    (residualCoordPlaneIso ℝ).mem_iff.mpr (mem_residual_iff.mpr (mem_join_left hP.tri₁.ne₂₃))
  have hc_mem : c ∈ l_bc_aff :=
    (residualCoordPlaneIso ℝ).mem_iff.mpr (mem_residual_iff.mpr (mem_join_right hP.tri₁.ne₂₃))
  have hb'_mem : b + (a' - a) ∈ l_b'c'_aff := hb'_eq ▸
    (residualCoordPlaneIso ℝ).mem_iff.mpr (mem_residual_iff.mpr (mem_join_left hP.tri₂.ne₂₃))
  have hc'_mem : c + (a' - a) ∈ l_b'c'_aff := hc'_eq ▸
    (residualCoordPlaneIso ℝ).mem_iff.mpr (mem_residual_iff.mpr (mem_join_right hP.tri₂.ne₂₃))
  have hpar_aff : Parallel (ℝ × ℝ) l_bc_aff l_b'c'_aff :=
    wld_implies_ld_of_equiv_rel_real (Parallel (ℝ × ℝ)) Parallel.refl
      (fun h₁₂ h₂₃ ↦ h₁₂.trans h₂₃) (wld_step_parallel h_wLD)
      htri_abc hb_mem hc_mem hb'_mem hc'_mem
  have hpar_res : Parallel (ResidualPoint (ℙ ℝ (Fin 3 → ℝ)) (stdLineAtInfinity ℝ))
      l_bc_res l_b'c'_res :=
    (residualCoordPlaneIso ℝ).parallel_iff.mp hpar_aff
  have hres_ne : l_bc_res ≠ l_b'c'_res := fun h ↦
    hP.swap₁₂.swap₂₃.side_ne_side hP.tri₁.ne₂₃ hP.tri₂.ne₂₃ (congrArg Subtype.val h)
  have hmk_inf : HasPoints.mkPoint (P := ℙ ℝ (Fin 3 → ℝ)) (Subtype.coe_ne_coe.mpr hres_ne) ∈
      stdLineAtInfinity ℝ :=
    (parallel_residual_iff_mkPoint_mem hres_ne).mp hpar_res
  have hZ_eq : Z = HasPoints.mkPoint (P := ℙ ℝ (Fin 3 → ℝ)) (Subtype.coe_ne_coe.mpr hres_ne) := by
    have hax := HasPoints.mkPoint_ax (P := ℙ ℝ (Fin 3 → ℝ)) (Subtype.coe_ne_coe.mpr hres_ne)
    exact point_eq_of_mem_mem (Subtype.coe_ne_coe.mpr hres_ne)
      ((collinearTriple_iff_mem_join hP.tri₁.ne₂₃).mp hI.z_bc) hax.1
      ((collinearTriple_iff_mem_join hP.tri₂.ne₂₃).mp hI.z_b'c') hax.2
  exact ⟨stdLineAtInfinity ℝ, hX_inf, hY_inf, hZ_eq ▸ hmk_inf⟩

/-- **Proposition** (`thm:wLDimpliesLDinR`, `projectiveplane_DM.tex:255-267`): in the real
projective plane `PG₂(ℝ)`, the weak Little-Desargues theorem implies the Little-Desargues
theorem, proved via the Archimedean finite `wLD` chain (`wld_implies_ld_of_equiv_rel_real`)
without bypassing the `WeakLittleDesargues` hypothesis. -/
theorem wld_implies_ld_real :
    WeakLittleDesargues (ℙ ℝ (Fin 3 → ℝ)) (ℙ ℝ (Fin 3 → ℝ)) →
      LittleDesargues (ℙ ℝ (Fin 3 → ℝ)) (ℙ ℝ (Fin 3 → ℝ)) := by
  let _ := ofField.projectivePlane ℝ
  intro h_wLD A B C A' B' C' S X Y Z hP hI hSXY
  have hXY : X ≠ Y := hP.inter_ne_inter₁₂ hI
  let s : ℙ ℝ (Fin 3 → ℝ) := join hXY
  have hX_s : X ∈ s := mem_join_left hXY
  have hY_s : Y ∈ s := mem_join_right hXY
  have hS_s : S ∈ s := (collinearTriple_iff_mem_join hXY).mp hSXY.rotateLeft
  obtain ⟨B_mat, hB_s⟩ := exists_collineation_to_stdLineAtInfinity s
  let e := ofField.collineationOfMatrix B_mat
  have hS_inf : e.pointEquiv S ∈ stdLineAtInfinity ℝ := hB_s ▸ e.mem_iff.mpr hS_s
  have hX_inf : e.pointEquiv X ∈ stdLineAtInfinity ℝ := hB_s ▸ e.mem_iff.mpr hX_s
  have hY_inf : e.pointEquiv Y ∈ stdLineAtInfinity ℝ := hB_s ▸ e.mem_iff.mpr hY_s
  have hXYZ' : CollinearTriple (ℙ ℝ (Fin 3 → ℝ))
      (e.pointEquiv X) (e.pointEquiv Y) (e.pointEquiv Z) :=
    ld_of_wld_at_stdLineAtInfinity h_wLD
      (iso_perspectiveTrianglePair e.toIso hP) (iso_sideIntersections e.toIso hI)
      hS_inf hX_inf hY_inf
  exact e.toIso.collinearTriple_iff.mp hXYZ'

end ProjectiveRealPlane

end Papers.arxiv_2305_08859

end
