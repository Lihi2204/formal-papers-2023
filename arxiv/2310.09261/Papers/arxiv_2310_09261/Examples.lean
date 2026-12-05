module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mireille Boutin, Gregor Kemper, "Global
   Positioning: the Uniqueness Question and a New Solution Method", arXiv:2310.09261 (v1),
   https://arxiv.org/abs/2310.09261v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_09261.Defs
public import Papers.arxiv_2310_09261.SolutionMethod
public import Papers.arxiv_2310_09261.FocusQuadrics
public import Papers.arxiv_2310_09261.GeometryNonuniqueness

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Section 2 Figures and Section 4 Same-Sheet Example

This module formalizes the geometric figures from Section 2, shared
geometric/general-position verification lemmas for Section 4, and the same-sheet example and
counterexample to Schmidt (1972) of Mireille Boutin and
Gregor Kemper, *Global Positioning: the Uniqueness Question and a New Solution Method*
(`arXiv:2310.09261v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `fQuadricHyperbola`, `fQuadricEllipse`, `figure_fQuadric_hyperbola`, `figure_fQuadric_ellipse`:
  focus-directrix realizations and equations for .
* `example_exSheet_left`, `example_exSheet_schmidt_counterexample`, `example_exSheet_right`:
  both pictures of  and the counterexample to Schmidt (1972).

## Source correspondence

* `unknown_emission.tex`, Section 2 (`sQuadric`, lines 897–944): .
* `unknown_emission.tex`, Section 4 (`sExamples`, lines 1448–1518): ,
  .

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_09261

open scoped RealInnerProductSpace
open Finset

noncomputable section

/-! ### Shared geometric, determinant, and sheet utilities for Section 4 examples -/

/-- Compute `‖p‖ = r` for `p ∈ ℝ^2` from coordinate sum of squares. -/
theorem norm_fin2_eq {p : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 ≤ r)
    (h : p 0 ^ 2 + p 1 ^ 2 = r ^ 2) : ‖p‖ = r := by
  have hsq : ‖p‖ ^ 2 = r ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; exact h
  nlinarith [norm_nonneg p]

/-- Compute `‖p - q‖ = r` for `p, q ∈ ℝ^2` from coordinate sum of squares. -/
theorem norm_sub_fin2_eq {p q : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 ≤ r)
    (h : (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 = r ^ 2) : ‖p - q‖ = r :=
  norm_fin2_eq hr (by simpa [PiLp.sub_apply] using h)

/-- Compute `‖p‖ = r` for `p ∈ ℝ^3` from coordinate sum of squares. -/
theorem norm_fin3_eq {p : EuclideanSpace ℝ (Fin 3)} {r : ℝ} (hr : 0 ≤ r)
    (h : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = r ^ 2) : ‖p‖ = r := by
  have hsq : ‖p‖ ^ 2 = r ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; simpa [add_assoc] using h
  nlinarith [norm_nonneg p]

/-- Compute `‖p - q‖ = r` for `p, q ∈ ℝ^3` from coordinate sum of squares. -/
theorem norm_sub_fin3_eq {p q : EuclideanSpace ℝ (Fin 3)} {r : ℝ} (hr : 0 ≤ r)
    (h : (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 + (p 2 - q 2) ^ 2 = r ^ 2) : ‖p - q‖ = r :=
  norm_fin3_eq hr (by simpa [PiLp.sub_apply, add_assoc] using h)

private lemma inner_fin2 (p q : EuclideanSpace ℝ (Fin 2)) :
    ⟪p, q⟫ = p 0 * q 0 + p 1 * q 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma inner_fin3 (p q : EuclideanSpace ℝ (Fin 3)) :
    ⟪p, q⟫ = p 0 * q 0 + p 1 * q 1 + p 2 * q 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma real_norm_sq_fin2 (P F : EuclideanSpace ℝ (Fin 2)) :
    ‖P - F‖ ^ 2 = (P 0 - F 0) ^ 2 + (P 1 - F 1) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; rfl

/-- Embed an integer tuple `z : Fin m → Fin n → ℤ` scaled by `1 / s` into `(ℝ^n)^m`. -/
def toEuclidZ {m n : ℕ} (s : ℤ) (z : Fin m → Fin n → ℤ) (i : Fin m) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun j : Fin n ↦ (z i j : ℝ) / (s : ℝ))

theorem toEuclidZ_def {m n : ℕ} (s : ℤ) (z : Fin m → Fin n → ℤ) :
    toEuclidZ s z = fun i ↦ WithLp.toLp 2 (fun j : Fin n ↦ (z i j : ℝ) / (s : ℝ)) := by
  unfold toEuclidZ; rfl

@[simp]
theorem toEuclidZ_apply {m n : ℕ} (s : ℤ) (z : Fin m → Fin n → ℤ) (i : Fin m) (j : Fin n) :
    toEuclidZ s z i j = (z i j : ℝ) / (s : ℝ) := by
  unfold toEuclidZ; rfl

/-- Exact `2 × 2` signed area determinant on integer coordinates in `ℝ^2`. -/
@[expose] def det3Z {m : ℕ} (z : Fin m → Fin 2 → ℤ) (i₀ i₁ i₂ : Fin m) : ℤ :=
  (z i₁ 0 - z i₀ 0) * (z i₂ 1 - z i₀ 1) - (z i₁ 1 - z i₀ 1) * (z i₂ 0 - z i₀ 0)

/-- Exact `3 × 3` volume determinant on integer coordinates in `ℝ^3`. -/
@[expose] def det4Z {m : ℕ} (z : Fin m → Fin 3 → ℤ) (i₀ i₁ i₂ i₃ : Fin m) : ℤ :=
  let dx₁ := z i₁ 0 - z i₀ 0; let dy₁ := z i₁ 1 - z i₀ 1; let dz₁ := z i₁ 2 - z i₀ 2
  let dx₂ := z i₂ 0 - z i₀ 0; let dy₂ := z i₂ 1 - z i₀ 1; let dz₂ := z i₂ 2 - z i₀ 2
  let dx₃ := z i₃ 0 - z i₀ 0; let dy₃ := z i₃ 1 - z i₀ 1; let dz₃ := z i₃ 2 - z i₀ 2
  dx₁ * dy₂ * dz₃ - dx₁ * dz₂ * dy₃ - dy₁ * dx₂ * dz₃ +
    dy₁ * dz₂ * dx₃ + dz₁ * dx₂ * dy₃ - dz₁ * dy₂ * dx₃

private lemma affineIndependent_of_diffMat_det_ne_zero {n : ℕ}
    {p : Fin (n + 1) → EuclideanSpace ℝ (Fin n)}
    (hdet : (Matrix.of fun k j : Fin n ↦ p k.succ j - p 0 j).det ≠ 0) :
    AffineIndependent ℝ p := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ p 0]
  have hli : LinearIndependent ℝ (fun k : Fin n ↦ p k.succ -ᵥ p 0) := by
    rw [Fintype.linearIndependent_iff]; intro c hc k
    have hmul : Matrix.vecMul c (Matrix.of fun r j : Fin n ↦ p r.succ j - p 0 j) = 0 := by
      ext j
      simpa [Matrix.vecMul, dotProduct, vsub_eq_sub, PiLp.sub_apply,
        WithLp.ofLp_sum, Finset.sum_apply] using congr_fun (congr_arg WithLp.ofLp hc) j
    exact congr_fun (Matrix.eq_zero_of_vecMul_eq_zero hdet hmul) k
  convert hli.comp (fun i : {i : Fin (n + 1) // i ≠ 0} ↦ i.1.pred i.2)
    (fun ⟨_, _⟩ ⟨_, _⟩ hab ↦ Subtype.ext (Fin.pred_inj.mp hab)) using 1
  ext ⟨i, hi⟩ j; simp [Fin.succ_pred]

/-- Points in general position with `m ≥ n + 1` cannot all lie in a common affine hyperplane. -/
theorem not_mem_affineHyperplane_of_inGeneralPosition {m n : ℕ} (hn : 1 ≤ n)
    (hm : n + 1 ≤ m) {a : Fin m → EuclideanSpace ℝ (Fin n)}
    (hgp : EuclideanSpace.InGeneralPosition a) :
    ¬ ∃ H, IsAffineHyperplane H ∧ ∀ i, a i ∈ H := by
  have haff : AffineIndependent ℝ (a ∘ Fin.castLE hm) :=
    (hgp.comp_injective (Fin.castLE_injective hm)).affineIndependent_of_card_le (by simp)
  have hspan_sub : affineSpan ℝ (Set.range (a ∘ Fin.castLE hm)) = ⊤ :=
    (AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ _ _
      ⟨_, Set.mem_range_self 0⟩).mpr (Submodule.eq_top_of_finrank_eq
        ((haff.finrank_vectorSpan (Fintype.card_fin (n + 1))).trans
          finrank_euclideanSpace_fin.symm))
  exact (not_mem_affineHyperplane_iff_affineSpan_eq_top hn a).mpr (top_unique
    (hspan_sub ▸ affineSpan_mono ℝ (by rintro _ ⟨k, rfl⟩; exact ⟨Fin.castLE hm k, rfl⟩)))

/-- Three points in `ℝ^2` with nonzero `2 × 2` difference determinant are not collinear. -/
theorem not_coplanar_fin2 {a : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hdet : (a 1 0 - a 0 0) * (a 2 1 - a 0 1) - (a 1 1 - a 0 1) * (a 2 0 - a 0 0) ≠ 0) :
    ¬ ∃ H, IsAffineHyperplane H ∧ ∀ i, a i ∈ H := by
  have haff : AffineIndependent ℝ a :=
    affineIndependent_of_diffMat_det_ne_zero (by rw [Matrix.det_fin_two]; exact hdet)
  exact not_mem_affineHyperplane_of_inGeneralPosition (by norm_num) le_rfl
    (fun _ _ ↦ haff.comp_embedding ⟨Subtype.val, Subtype.val_injective⟩)

private lemma inGeneralPosition_of_affineIndependent_strictMono {m n : ℕ} (hm : n + 1 ≤ m)
    {p : Fin m → EuclideanSpace ℝ (Fin n)}
    (haff : ∀ f : Fin (n + 1) → Fin m, StrictMono f → AffineIndependent ℝ (p ∘ f)) :
    EuclideanSpace.InGeneralPosition p := by
  intro s hs
  obtain ⟨t, hst, ht⟩ := Finset.exists_superset_card_eq hs (by simpa [Fintype.card_fin] using hm)
  let e := t.orderEmbOfFin ht
  have hex : ∀ i : s, ∃ k : Fin (n + 1), e k = i.1 := fun i ↦ by
    have hmem : i.1 ∈ (t : Set (Fin m)) := hst i.2
    rwa [← Finset.range_orderEmbOfFin t ht] at hmem
  let emb : s ↪ Fin (n + 1) :=
    ⟨fun i ↦ Classical.choose (hex i), fun i j hij ↦ by
      have hi := Classical.choose_spec (hex i); have hj := Classical.choose_spec (hex j)
      dsimp only at hij; rw [hij] at hi; exact Subtype.ext (hi.symm.trans hj)⟩
  have hcomp : ((p ∘ e) ∘ emb) = fun i : s ↦ p i.1 :=
    funext fun i ↦ congrArg p (Classical.choose_spec (hex i))
  exact hcomp ▸ (haff e e.strictMono).comp_embedding emb

/-- Scaled integer configuration in `ℝ^2` is in general position when all ordered 3-point
determinants are nonzero. -/
theorem inGeneralPosition_fin2_of_det3Z {m : ℕ} (hm : 3 ≤ m) {s : ℤ} (hs : (s : ℝ) ≠ 0)
    (z : Fin m → Fin 2 → ℤ)
    (h : ∀ i₀ i₁ i₂ : Fin m, i₀ < i₁ → i₁ < i₂ → det3Z z i₀ i₁ i₂ ≠ 0) :
    EuclideanSpace.InGeneralPosition (toEuclidZ s z) := by
  refine inGeneralPosition_of_affineIndependent_strictMono hm fun f hf ↦
    affineIndependent_of_diffMat_det_ne_zero ?_
  dsimp only [Function.comp_def]
  have hs0 : (0 : Fin 2).succ = 1 := rfl; have hs1 : (1 : Fin 2).succ = 2 := rfl
  have hdet :
      (Matrix.of fun k j : Fin 2 ↦ toEuclidZ s z (f k.succ) j - toEuclidZ s z (f 0) j).det =
        (det3Z z (f 0) (f 1) (f 2) : ℝ) / (s : ℝ) ^ 2 := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, toEuclidZ, PiLp.toLp_apply, det3Z, Int.cast_sub, Int.cast_mul,
      hs0, hs1, ← sub_div]; ring
  rw [hdet]
  exact div_ne_zero (Int.cast_ne_zero.mpr (h (f 0) (f 1) (f 2) (hf (by decide)) (hf (by decide))))
    (pow_ne_zero 2 hs)

/-- Scaled integer configuration in `ℝ^3` is in general position when all ordered 4-point
determinants are nonzero. -/
theorem inGeneralPosition_fin3_of_det4Z {m : ℕ} (hm : 4 ≤ m) {s : ℤ} (hs : (s : ℝ) ≠ 0)
    (z : Fin m → Fin 3 → ℤ)
    (h : ∀ i₀ i₁ i₂ i₃ : Fin m, i₀ < i₁ → i₁ < i₂ → i₂ < i₃ → det4Z z i₀ i₁ i₂ i₃ ≠ 0) :
    EuclideanSpace.InGeneralPosition (toEuclidZ s z) := by
  refine inGeneralPosition_of_affineIndependent_strictMono hm fun f hf ↦
    affineIndependent_of_diffMat_det_ne_zero ?_
  dsimp only [Function.comp_def]
  have hs0 : (0 : Fin 3).succ = 1 := rfl; have hs1 : (1 : Fin 3).succ = 2 := rfl
  have hs2 : (2 : Fin 3).succ = 3 := rfl
  have hdet :
      (Matrix.of fun k j : Fin 3 ↦ toEuclidZ s z (f k.succ) j - toEuclidZ s z (f 0) j).det =
        (det4Z z (f 0) (f 1) (f 2) (f 3) : ℝ) / (s : ℝ) ^ 3 := by
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, toEuclidZ, PiLp.toLp_apply, det4Z, Int.cast_sub, Int.cast_mul,
      Int.cast_add, hs0, hs1, hs2, ← sub_div]; ring
  rw [hdet]
  exact div_ne_zero (Int.cast_ne_zero.mpr
    (h (f 0) (f 1) (f 2) (f 3) (hf (by decide)) (hf (by decide)) (hf (by decide))))
    (pow_ne_zero 3 hs)

/-- Nonempty positive-sheet witness for `FocusQuadric.mk F u α hnc`. -/
theorem exists_isSheet_pos {m n : ℕ} (hm : 0 < m) {F u : EuclideanSpace ℝ (Fin n)} {α : ℝ}
    {hnc : ¬ Collinear ℝ (focusQuadricSet F u α)} {a : Fin m → EuclideanSpace ℝ (Fin n)}
    (hpos : ∀ i, a i ∈ posSheet F u α) :
    ∃ S, (FocusQuadric.mk F u α hnc).IsSheet S ∧ ∀ i, a i ∈ S :=
  ⟨posSheet F u α,
    (FocusQuadric.isSheet_mk F u α hnc _).mpr ⟨⟨a ⟨0, hm⟩, hpos _⟩, Or.inl rfl⟩, hpos⟩

/-- Nonempty negative-sheet witness for `FocusQuadric.mk F u α hnc`. -/
theorem exists_isSheet_neg {m n : ℕ} (hm : 0 < m) {F u : EuclideanSpace ℝ (Fin n)} {α : ℝ}
    {hnc : ¬ Collinear ℝ (focusQuadricSet F u α)} {a : Fin m → EuclideanSpace ℝ (Fin n)}
    (hneg : ∀ i, a i ∈ negSheet F u α) :
    ∃ S, (FocusQuadric.mk F u α hnc).IsSheet S ∧ ∀ i, a i ∈ S :=
  ⟨negSheet F u α,
    (FocusQuadric.isSheet_mk F u α hnc _).mpr ⟨⟨a ⟨0, hm⟩, hneg _⟩, Or.inr rfl⟩, hneg⟩

/-- Exact two-element basic solution set from a hyperboloid focus and constant distance shift. -/
theorem basicSolutions_eq_pair_of_hyperboloid {m n : ℕ} (hn : 2 ≤ n)
    {a : Fin m → EuclideanSpace ℝ (Fin n)} (hnh : ¬ ∃ H, IsAffineHyperplane H ∧ ∀ i, a i ∈ H)
    {x x' : EuclideanSpace ℝ (Fin n)} {d : ℝ} (hd : d ≠ 0)
    (hdist : ∀ i : Fin m, ‖a i - x'‖ = ‖a i - x‖ + d)
    {Q : FocusQuadric n} (hhyp : Q.IsHyperboloidOfRevolution)
    (hF : Q.focus = x) (hS : ∃ S, Q.IsSheet S ∧ ∀ i, a i ∈ S) (t : ℝ) :
    {sol | IsBasicSolution a (setupTimes a x t) sol} = {(t, x), (t - d, x')} ∧
      {sol | IsBasicSolution a (setupTimes a x t) sol}.ncard = 2 := by
  have hsol₂ : IsBasicSolution a (setupTimes a x t) (t - d, x') := fun i ↦ by
    rw [hdist i, setupTimes_apply]; ring
  have hne : (t - d, x') ≠ (t, x) := fun h ↦ hd (by linarith [congrArg Prod.fst h])
  have hpartD := theorem_tUnique_partD hn hnh x t hF hS
  obtain ⟨_, _, huniq, _⟩ := hpartD.2 hhyp
  refine ⟨?_, hpartD.1.mp hhyp⟩
  ext sol; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hsol ↦ if htx : sol = (t, x) then Or.inl htx
      else Or.inr (huniq.unique ⟨htx, hsol⟩ ⟨hne, hsol₂⟩),
    fun h ↦ h.elim (fun h ↦ h ▸ setupTimes_isBasicSolution a x t) (fun h ↦ h ▸ hsol₂)⟩

/-! ### Section 2 Figures -/

private lemma fQuadricHyperbola_not_collinear :
    ¬ Collinear ℝ (focusQuadricSet (WithLp.toLp 2 ![(-3 : ℝ), 0])
      (WithLp.toLp 2 ![(4 / 3 : ℝ), 0]) (-9 / 4)) := by
  refine (not_collinear_focusQuadricSet_iff (by norm_num)).mpr (Or.inl ?_)
  rw [inner_fin2]; dsimp; norm_num

/-- Hyperbola `Q` from  (left), with focus `(-3, 0)`, `e = 4/3`, and
`|l| = 7/4`. -/
def fQuadricHyperbola : FocusQuadric 2 :=
  FocusQuadric.mk (WithLp.toLp 2 ![(-3 : ℝ), 0]) (WithLp.toLp 2 ![(4 / 3 : ℝ), 0]) (-9 / 4)
    fQuadricHyperbola_not_collinear

/-- Parameter and coordinate equation verification for the hyperbola in . -/
theorem figure_fQuadric_hyperbola :
    fQuadricHyperbola.focus = WithLp.toLp 2 ![-3, 0] ∧
      fQuadricHyperbola.otherFocus = WithLp.toLp 2 ![3, 0] ∧
      fQuadricHyperbola.eccentricity = 4 / 3 ∧
      fQuadricHyperbola.semilatusRectum = 7 / 4 ∧
      fQuadricHyperbola.IsHyperboloidOfRevolution ∧
      ∀ P : EuclideanSpace ℝ (Fin 2),
        P ∈ fQuadricHyperbola.pointSet ↔
          P 0 ^ 2 / (9 / 4 : ℝ) ^ 2 - P 1 ^ 2 / (3 * Real.sqrt 7 / 4) ^ 2 = 1 := by
  unfold fQuadricHyperbola
  have hecc : ‖WithLp.toLp 2 ![(4 / 3 : ℝ), 0]‖ = 4 / 3 :=
    norm_fin2_eq (by norm_num) (by dsimp; norm_num)
  have hl : ⟪WithLp.toLp 2 ![(4 / 3 : ℝ), 0], WithLp.toLp 2 ![-3, 0]⟫ - (-9 / 4 : ℝ) = -7 / 4 := by
    rw [inner_fin2]; dsimp; norm_num
  refine ⟨rfl,
    by rw [FocusQuadric.otherFocus_mk, otherFocus_def, hecc, hl]
       ext k; fin_cases k <;> dsimp <;> norm_num,
    hecc, by rw [FocusQuadric.semilatusRectum_mk, hl]; norm_num,
    ⟨by rw [FocusQuadric.eccentricity_mk, hecc]; norm_num,
      by rw [FocusQuadric.semilatusRectum_mk, hl]; norm_num⟩, fun P ↦ ?_⟩
  rw [FocusQuadric.pointSet_mk, mem_focusQuadricSet,
    ← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), sq_abs, real_norm_sq_fin2, inner_fin2,
    show (3 * Real.sqrt 7 / 4 : ℝ) ^ 2 = 63 / 16 by
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num]
  dsimp; norm_num; constructor <;> intro h <;> linarith

private lemma fQuadricEllipse_not_collinear :
    ¬ Collinear ℝ (focusQuadricSet (WithLp.toLp 2 ![(-4 / 3 : ℝ), 0])
      (WithLp.toLp 2 ![(4 / 5 : ℝ), 0]) (-5 / 3)) := by
  refine (not_collinear_focusQuadricSet_iff (by norm_num)).mpr (Or.inl ?_)
  rw [inner_fin2]; dsimp; norm_num

/-- Ellipse `Q` from  (right), with focus `(-4/3, 0)`, `e = 4/5`, and
`|l| = 3/5`. -/
def fQuadricEllipse : FocusQuadric 2 :=
  FocusQuadric.mk (WithLp.toLp 2 ![(-4 / 3 : ℝ), 0]) (WithLp.toLp 2 ![(4 / 5 : ℝ), 0]) (-5 / 3)
    fQuadricEllipse_not_collinear

/-- Parameter and coordinate equation verification for the ellipse in . -/
theorem figure_fQuadric_ellipse :
    fQuadricEllipse.focus = WithLp.toLp 2 ![-4 / 3, 0] ∧
      fQuadricEllipse.otherFocus = WithLp.toLp 2 ![4 / 3, 0] ∧
      fQuadricEllipse.eccentricity = 4 / 5 ∧
      fQuadricEllipse.semilatusRectum = 3 / 5 ∧
      fQuadricEllipse.IsProlateSpheroid ∧
      posSheet (WithLp.toLp 2 ![-4 / 3, 0]) (WithLp.toLp 2 ![4 / 5, 0]) (-5 / 3) =
        fQuadricEllipse.pointSet ∧
      ∀ P : EuclideanSpace ℝ (Fin 2),
        P ∈ fQuadricEllipse.pointSet ↔ P 0 ^ 2 / (5 / 3 : ℝ) ^ 2 + P 1 ^ 2 / 1 ^ 2 = 1 := by
  unfold fQuadricEllipse
  have hecc : ‖WithLp.toLp 2 ![(4 / 5 : ℝ), 0]‖ = 4 / 5 :=
    norm_fin2_eq (by norm_num) (by dsimp; norm_num)
  have hl : ⟪WithLp.toLp 2 ![(4 / 5 : ℝ), 0], WithLp.toLp 2 ![-4 / 3, 0]⟫ - (-5 / 3 : ℝ) =
      3 / 5 := by rw [inner_fin2]; dsimp; norm_num
  refine ⟨rfl,
    by rw [FocusQuadric.otherFocus_mk, otherFocus_def, hecc, hl]
       ext k; fin_cases k <;> dsimp <;> norm_num,
    hecc, by rw [FocusQuadric.semilatusRectum_mk, hl]; norm_num,
    ⟨by rw [FocusQuadric.eccentricity_mk, hecc]; norm_num,
      by rw [FocusQuadric.eccentricity_mk, hecc]; norm_num,
      by rw [FocusQuadric.semilatusRectum_mk, hl]; norm_num⟩,
    by rw [FocusQuadric.pointSet_mk]
       exact posSheet_eq_self_of_le_one_of_pos (by linarith [hecc]) (by linarith [hl]),
    fun P ↦ ?_⟩
  rw [FocusQuadric.pointSet_mk, mem_focusQuadricSet,
    ← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), sq_abs, real_norm_sq_fin2, inner_fin2]
  dsimp; norm_num; constructor <;> intro h <;> linarith

/-! ### Section 4, Example  -/

/-- User position `x = (-3, 0)` in  (left). -/
def exSheetLeftX : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-3, 0]

theorem exSheetLeftX_def : exSheetLeftX = WithLp.toLp 2 ![-3, 0] := by unfold exSheetLeftX; rfl

/-- Second focus `x' = (3, 0)` in  (left). -/
def exSheetLeftX' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 0]

theorem exSheetLeftX'_def : exSheetLeftX' = WithLp.toLp 2 ![3, 0] := by
  unfold exSheetLeftX'; rfl

/-- Three satellite positions `a₁ = (-3, -7/4)`, `a₂ = (-3, 7/4)`, `a₃ = (3, 7/4)` in
 (left). -/
def exSheetLeftA : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![-3, -7 / 4], WithLp.toLp 2 ![-3, 7 / 4], WithLp.toLp 2 ![3, 7 / 4]]

theorem exSheetLeftA_def : exSheetLeftA = ![WithLp.toLp 2 ![-3, -7 / 4],
    WithLp.toLp 2 ![-3, 7 / 4], WithLp.toLp 2 ![3, 7 / 4]] := by unfold exSheetLeftA; rfl

private lemma exSheetLeft_not_collinear_ellipse :
    ¬ Collinear ℝ (focusQuadricSet exSheetLeftX (WithLp.toLp 2 ![3 / 4, 0]) (-4)) := by
  refine (not_collinear_focusQuadricSet_iff (by norm_num)).mpr (Or.inl ?_)
  rw [exSheetLeftX_def, inner_fin2]; dsimp; norm_num

/-- Ellipse `Q` in  (left) with focus `(-3, 0)`, `e = 3/4`, and `|l| = 7/4`. -/
def exSheetLeftEllipse : FocusQuadric 2 :=
  FocusQuadric.mk exSheetLeftX (WithLp.toLp 2 ![3 / 4, 0]) (-4) exSheetLeft_not_collinear_ellipse

/-- Hyperbola `Q'` in  (left) sharing foci and points with `exSheetLeftEllipse`. -/
def exSheetLeftHyperbola : FocusQuadric 2 := fQuadricHyperbola

theorem exSheetLeftHyperbola_def : exSheetLeftHyperbola = fQuadricHyperbola := by
  unfold exSheetLeftHyperbola; rfl

/-- Non-coplanarity and linear general position of `exSheetLeftA`. -/
theorem exSheetLeft_generalPosition :
    (¬ ∃ H, IsAffineHyperplane H ∧ ∀ i, exSheetLeftA i ∈ H) ∧
      InLinearGeneralPosition exSheetLeftA ∧ EuclideanSpace.InGeneralPosition exSheetLeftA := by
  let z : Fin 3 → Fin 2 → ℤ := ![![-12, -7], ![-12, 7], ![12, 7]]
  have hq : toEuclidZ 4 z = exSheetLeftA := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [toEuclidZ, exSheetLeftA_def, z] <;> norm_num
  have hgp : EuclideanSpace.InGeneralPosition exSheetLeftA := by
    rw [← hq]; exact inGeneralPosition_fin2_of_det3Z (by norm_num) (by norm_num) z (by decide)
  exact ⟨not_mem_affineHyperplane_of_inGeneralPosition (by norm_num) (by norm_num) hgp,
    (inLinearGeneralPosition_iff_inGeneralPosition _).mpr hgp, hgp⟩

/-- Left picture of : `exSheetLeftA` lies on one sheet of the
ellipse `exSheetLeftEllipse`, on both sheets of `exSheetLeftHyperbola`, and has unique solution. -/
theorem example_exSheet_left :
    exSheetLeftEllipse.IsProlateSpheroid ∧
      exSheetLeftEllipse.focus = exSheetLeftX ∧
      exSheetLeftEllipse.otherFocus = exSheetLeftX' ∧
      (∀ P : EuclideanSpace ℝ (Fin 2),
        P ∈ exSheetLeftEllipse.pointSet ↔ P 0 ^ 2 / 4 ^ 2 + P 1 ^ 2 / 7 = 1) ∧
      (∀ i : Fin 3,
        exSheetLeftA i ∈ posSheet exSheetLeftX (WithLp.toLp 2 ![3 / 4, 0]) (-4)) ∧
      (∃ S, exSheetLeftEllipse.IsSheet S ∧ ∀ i, exSheetLeftA i ∈ S) ∧
      exSheetLeftHyperbola.IsHyperboloidOfRevolution ∧
      (∀ i : Fin 3, exSheetLeftA i ∈ exSheetLeftHyperbola.pointSet) ∧
      (¬ ∃ S, exSheetLeftHyperbola.IsSheet S ∧ ∀ i, exSheetLeftA i ∈ S) ∧
      ∀ t : ℝ,
        (matrixA exSheetLeftA (setupTimes exSheetLeftA exSheetLeftX t)).rank < 4 ∧
          {sol | IsBasicSolution exSheetLeftA (setupTimes exSheetLeftA exSheetLeftX t) sol} =
            {(t, exSheetLeftX)} := by
  have hecc : ‖WithLp.toLp 2 ![(3 / 4 : ℝ), 0]‖ = 3 / 4 :=
    norm_fin2_eq (by norm_num) (by dsimp; norm_num)
  have hl : ⟪WithLp.toLp 2 ![(3 / 4 : ℝ), 0], exSheetLeftX⟫ - (-4 : ℝ) = 7 / 4 := by
    rw [exSheetLeftX_def, inner_fin2]; dsimp; norm_num
  have hdistX : ∀ i : Fin 3, ‖exSheetLeftA i - exSheetLeftX‖ = ![7 / 4, 7 / 4, 25 / 4] i :=
    fun i ↦ norm_sub_fin2_eq (by fin_cases i <;> dsimp <;> norm_num)
      (by rw [exSheetLeftA_def, exSheetLeftX_def]; fin_cases i <;> dsimp <;> norm_num)
  have hpos_ell :
      ∀ i : Fin 3, exSheetLeftA i ∈ posSheet exSheetLeftX (WithLp.toLp 2 ![3 / 4, 0]) (-4) :=
    fun i ↦ by rw [mem_posSheet, hdistX i, inner_fin2, exSheetLeftA_def]
               fin_cases i <;> dsimp <;> norm_num
  have hS_ell :=
    exists_isSheet_pos (hnc := exSheetLeft_not_collinear_ellipse) (by norm_num) hpos_ell
  have hneg0 : exSheetLeftA 0 ∈
      negSheet (WithLp.toLp 2 ![-3, 0]) (WithLp.toLp 2 ![4 / 3, 0]) (-9 / 4) := by
    rw [mem_negSheet, ← exSheetLeftX_def, hdistX 0, inner_fin2, exSheetLeftA_def]; dsimp; norm_num
  have hneg1 : exSheetLeftA 1 ∈
      negSheet (WithLp.toLp 2 ![-3, 0]) (WithLp.toLp 2 ![4 / 3, 0]) (-9 / 4) := by
    rw [mem_negSheet, ← exSheetLeftX_def, hdistX 1, inner_fin2, exSheetLeftA_def]; dsimp; norm_num
  have hpos2 : exSheetLeftA 2 ∈
      posSheet (WithLp.toLp 2 ![-3, 0]) (WithLp.toLp 2 ![4 / 3, 0]) (-9 / 4) := by
    rw [mem_posSheet, ← exSheetLeftX_def, hdistX 2, inner_fin2, exSheetLeftA_def]; dsimp; norm_num
  have hnh := exSheetLeft_generalPosition.1
  have hell_sph : exSheetLeftEllipse.IsProlateSpheroid := by
    unfold exSheetLeftEllipse
    rw [FocusQuadric.isProlateSpheroid_iff, FocusQuadric.eccentricity_mk,
      FocusQuadric.semilatusRectum_mk, hecc, hl]; norm_num
  have hF_ell : exSheetLeftEllipse.focus = exSheetLeftX := by unfold exSheetLeftEllipse; rfl
  refine ⟨hell_sph, hF_ell,
    by unfold exSheetLeftEllipse; rw [FocusQuadric.otherFocus_mk, otherFocus_def, hecc, hl,
         exSheetLeftX_def, exSheetLeftX'_def]; ext k; fin_cases k <;> dsimp <;> norm_num,
    fun P ↦ by
      unfold exSheetLeftEllipse
      rw [FocusQuadric.pointSet_mk, mem_focusQuadricSet,
        ← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), sq_abs, real_norm_sq_fin2, exSheetLeftX_def,
        inner_fin2]; dsimp; norm_num; constructor <;> intro h <;> linarith,
    hpos_ell, hS_ell,
    by rw [exSheetLeftHyperbola_def]; exact figure_fQuadric_hyperbola.2.2.2.2.1,
    fun i ↦ by
      rw [exSheetLeftHyperbola_def]; unfold fQuadricHyperbola
      rw [FocusQuadric.pointSet_mk, focusQuadricSet_eq_union_sheets]
      fin_cases i <;> [exact Or.inr hneg0; exact Or.inr hneg1; exact Or.inl hpos2],
    fun ⟨S, hS, haS⟩ ↦ by
      rw [exSheetLeftHyperbola_def] at hS; unfold fQuadricHyperbola at hS
      rw [FocusQuadric.isSheet_mk] at hS
      have hdisj := disjoint_posSheet_negSheet (by rw [inner_fin2]; dsimp; norm_num :
        ⟪WithLp.toLp 2 ![(4 / 3 : ℝ), 0], WithLp.toLp 2 ![-3, 0]⟫ - (-9 / 4 : ℝ) ≠ 0)
      rcases hS.2 with rfl | rfl
      · exact Set.disjoint_left.mp hdisj (haS 0) hneg0
      · exact Set.disjoint_left.mp hdisj hpos2 (haS 2),
    fun t ↦ ⟨(theorem_tUnique_partA (by norm_num) hnh exSheetLeftX t).mpr
      ⟨exSheetLeftEllipse, hF_ell, hS_ell⟩, ?_⟩⟩
  refine (theorem_tUnique (by norm_num) hnh exSheetLeftX t).2.mp ?_
  rintro ⟨Q, hQhyp, hQF, hQS⟩
  have hQ_eq := theorem_tUnique_partA_unique (by norm_num) hnh exSheetLeftX t
    ((theorem_tUnique_partA (by norm_num) hnh exSheetLeftX t).mpr
      ⟨exSheetLeftEllipse, hF_ell, hS_ell⟩)
  rw [hQ_eq.unique ⟨hQF, hQS⟩ ⟨hF_ell, hS_ell⟩] at hQhyp
  exact FocusQuadric.isProlateSpheroid_not_isHyperboloidOfRevolution hell_sph hQhyp

/-- Counterexample to Schmidt (1972, p. 833) in : two distinct focus quadrics
`exSheetLeftEllipse` and `exSheetLeftHyperbola` share `exSheetLeftA` and major axis `y = 0`. -/
theorem example_exSheet_schmidt_counterexample :
    exSheetLeftEllipse ≠ exSheetLeftHyperbola ∧
      exSheetLeftEllipse.pointSet ≠ exSheetLeftHyperbola.pointSet ∧
      (∀ i : Fin 3,
        exSheetLeftA i ∈ exSheetLeftEllipse.pointSet ∧
          exSheetLeftA i ∈ exSheetLeftHyperbola.pointSet) ∧
      exSheetLeftEllipse.focus = exSheetLeftHyperbola.focus ∧
      exSheetLeftEllipse.otherFocus = exSheetLeftHyperbola.otherFocus ∧
      (affineSpan ℝ ({exSheetLeftEllipse.focus, exSheetLeftEllipse.otherFocus} :
          Set (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) = {P | P 1 = 0} ∧
      (affineSpan ℝ ({exSheetLeftHyperbola.focus, exSheetLeftHyperbola.otherFocus} :
          Set (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) = {P | P 1 = 0} := by
  obtain ⟨_, hf_ell, ho_ell, heq_ell, hpos_ell, _, _, hmem_hyp, _⟩ := example_exSheet_left
  have hf_hyp := figure_fQuadric_hyperbola
  have hne_pt : exSheetLeftEllipse.pointSet ≠ exSheetLeftHyperbola.pointSet := by
    intro h
    have h4 : WithLp.toLp 2 ![(4 : ℝ), 0] ∈ exSheetLeftHyperbola.pointSet :=
      h ▸ ((heq_ell _).mpr (by dsimp; norm_num))
    rw [exSheetLeftHyperbola_def, hf_hyp.2.2.2.2.2,
      show (3 * Real.sqrt 7 / 4 : ℝ) ^ 2 = 63 / 16 by
        rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num] at h4
    dsimp at h4; norm_num at h4
  have haxis :
      (affineSpan ℝ ({WithLp.toLp 2 ![(-3 : ℝ), 0], WithLp.toLp 2 ![3, 0]} :
          Set (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) = {P | P 1 = 0} := by
    let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-3, 0]
    let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 0]
    let φ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
      { toFun := fun P ↦ P 1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) := AffineSubspace.mk' 0 (LinearMap.ker φ)
    ext P; rw [SetLike.mem_coe, Set.mem_ofPred_eq]
    refine ⟨fun hP ↦ ?_, fun hP1 ↦ ?_⟩
    · have hle : affineSpan ℝ ({p₀, p₁} : Set (EuclideanSpace ℝ (Fin 2))) ≤ H :=
        affineSpan_le.mpr fun q hq ↦ by
          change q ∈ AffineSubspace.mk' 0 φ.ker
          rw [AffineSubspace.mem_mk', vsub_eq_sub, sub_zero, LinearMap.mem_ker]
          rcases hq with rfl | hq
          · change p₀ 1 = 0; simp [p₀]
          · rw [Set.mem_singleton_iff.mp hq]; change p₁ 1 = 0; simp [p₁]
      have hmem := hle hP
      change P ∈ AffineSubspace.mk' 0 φ.ker at hmem
      rw [AffineSubspace.mem_mk', vsub_eq_sub, sub_zero, LinearMap.mem_ker] at hmem
      exact hmem
    · convert AffineMap.lineMap_mem_affineSpan_pair ((3 + P 0) / 6) p₀ p₁ using 1
      rw [AffineMap.lineMap_apply_module]
      ext k; fin_cases k <;> dsimp [p₀, p₁] <;> [ring; (rw [hP1]; ring)]
  refine ⟨fun h ↦ hne_pt (congrArg FocusQuadric.pointSet h), hne_pt,
    fun i ↦ ⟨by unfold exSheetLeftEllipse; rw [FocusQuadric.pointSet_mk,
      focusQuadricSet_eq_union_sheets]; exact Or.inl (hpos_ell i), hmem_hyp i⟩,
    by rw [hf_ell, exSheetLeftX_def, exSheetLeftHyperbola_def, hf_hyp.1],
    by rw [ho_ell, exSheetLeftX'_def, exSheetLeftHyperbola_def, hf_hyp.2.1],
    by rw [hf_ell, ho_ell, exSheetLeftX_def, exSheetLeftX'_def]; exact haxis,
    by rw [exSheetLeftHyperbola_def, hf_hyp.1, hf_hyp.2.1]; exact haxis⟩

/-- User position `x = (0, 3)` in  (right). -/
def exSheetRightX : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 3]

theorem exSheetRightX_def : exSheetRightX = WithLp.toLp 2 ![0, 3] := by
  unfold exSheetRightX; rfl

/-- Second focus `x' = (0, -3)` in  (right). -/
def exSheetRightX' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -3]

theorem exSheetRightX'_def : exSheetRightX' = WithLp.toLp 2 ![0, -3] := by
  unfold exSheetRightX'; rfl

/-- Three satellite positions `a₁ = (-7/4, 3)`, `a₂ = (7/4, 3)`, `a₃ = (0, 9/4)` in
 (right). -/
def exSheetRightA : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![-7 / 4, 3], WithLp.toLp 2 ![7 / 4, 3], WithLp.toLp 2 ![0, 9 / 4]]

theorem exSheetRightA_def : exSheetRightA = ![WithLp.toLp 2 ![-7 / 4, 3],
    WithLp.toLp 2 ![7 / 4, 3], WithLp.toLp 2 ![0, 9 / 4]] := by unfold exSheetRightA; rfl

private lemma exSheetRightHyperbola_not_collinear :
    ¬ Collinear ℝ (focusQuadricSet exSheetRightX (WithLp.toLp 2 ![0, -4 / 3]) (-9 / 4)) := by
  refine (not_collinear_focusQuadricSet_iff (by norm_num)).mpr (Or.inl ?_)
  rw [exSheetRightX_def, inner_fin2]; dsimp; norm_num

/-- Hyperbola `Q` in  (right) with focus `(0, 3)`, `u = (0, -4/3)`, `α = -9/4`. -/
def exSheetRightHyperbola : FocusQuadric 2 :=
  FocusQuadric.mk exSheetRightX (WithLp.toLp 2 ![0, -4 / 3]) (-9 / 4)
    exSheetRightHyperbola_not_collinear

private lemma exSheetRightCone_not_collinear :
    ¬ Collinear ℝ (focusQuadricSet exSheetRightX (WithLp.toLp 2 ![1, 1]) 3) := by
  refine (not_collinear_focusQuadricSet_iff (by norm_num)).mpr (Or.inr ?_)
  rw [norm_fin2_eq (by positivity) (show (1 : ℝ) ^ 2 + 1 ^ 2 = Real.sqrt 2 ^ 2 by
    rw [Real.sq_sqrt (by norm_num)]; norm_num), ← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- Cone `Q'` (`{x = 0} ∪ {y = 3}`) in  (right) with focus `(0, 3)`, `u = (1, 1)`,
`α = 3`. -/
def exSheetRightCone : FocusQuadric 2 :=
  FocusQuadric.mk exSheetRightX (WithLp.toLp 2 ![1, 1]) 3 exSheetRightCone_not_collinear

/-- Right picture of : `exSheetRightA` lies on the same sheet
of `exSheetRightHyperbola` (two solutions) and on opposite sheets of `exSheetRightCone`. -/
theorem example_exSheet_right :
    (¬ ∃ H, IsAffineHyperplane H ∧ ∀ i, exSheetRightA i ∈ H) ∧
      exSheetRightHyperbola.IsHyperboloidOfRevolution ∧
      exSheetRightHyperbola.focus = exSheetRightX ∧
      exSheetRightHyperbola.otherFocus = exSheetRightX' ∧
      (∀ i : Fin 3,
        exSheetRightA i ∈ negSheet exSheetRightX (WithLp.toLp 2 ![0, -4 / 3]) (-9 / 4)) ∧
      (∃ S, exSheetRightHyperbola.IsSheet S ∧ ∀ i, exSheetRightA i ∈ S) ∧
      exSheetRightCone.IsConeOfRevolution ∧
      (∀ P : EuclideanSpace ℝ (Fin 2),
        P ∈ exSheetRightCone.pointSet ↔ P 0 = 0 ∨ P 1 = 3) ∧
      (∀ i : Fin 3, exSheetRightA i ∈ exSheetRightCone.pointSet) ∧
      exSheetRightA 0 ∈ negSheet exSheetRightX (WithLp.toLp 2 ![1, 1]) 3 ∧
      exSheetRightA 0 ∉ posSheet exSheetRightX (WithLp.toLp 2 ![1, 1]) 3 ∧
      exSheetRightA 1 ∈ posSheet exSheetRightX (WithLp.toLp 2 ![1, 1]) 3 ∧
      exSheetRightA 1 ∉ negSheet exSheetRightX (WithLp.toLp 2 ![1, 1]) 3 ∧
      (¬ ∃ S, exSheetRightCone.IsSheet S ∧ ∀ i, exSheetRightA i ∈ S) ∧
      ∀ t : ℝ,
        {sol | IsBasicSolution exSheetRightA (setupTimes exSheetRightA exSheetRightX t) sol} =
            {(t, exSheetRightX), (t - 9 / 2, exSheetRightX')} ∧
          {sol | IsBasicSolution exSheetRightA (setupTimes exSheetRightA exSheetRightX t) sol}.ncard
            = 2 := by
  have hnh := not_coplanar_fin2 (a := exSheetRightA) (by rw [exSheetRightA_def]; dsimp; norm_num)
  have hecc_hyp : ‖WithLp.toLp 2 ![(0 : ℝ), -4 / 3]‖ = 4 / 3 :=
    norm_fin2_eq (by norm_num) (by dsimp; norm_num)
  have hl_hyp : ⟪WithLp.toLp 2 ![(0 : ℝ), -4 / 3], exSheetRightX⟫ - (-9 / 4 : ℝ) = -7 / 4 := by
    rw [exSheetRightX_def, inner_fin2]; dsimp; norm_num
  have hhyp : exSheetRightHyperbola.IsHyperboloidOfRevolution := by
    unfold exSheetRightHyperbola
    rw [FocusQuadric.isHyperboloidOfRevolution_iff, FocusQuadric.eccentricity_mk,
      FocusQuadric.semilatusRectum_mk, hecc_hyp, hl_hyp]; norm_num
  have hF_hyp : exSheetRightHyperbola.focus = exSheetRightX := by
    unfold exSheetRightHyperbola; rfl
  have hdistX : ∀ i : Fin 3, ‖exSheetRightA i - exSheetRightX‖ = ![7 / 4, 7 / 4, 3 / 4] i :=
    fun i ↦ norm_sub_fin2_eq (by fin_cases i <;> dsimp <;> norm_num)
      (by rw [exSheetRightA_def, exSheetRightX_def]; fin_cases i <;> dsimp <;> norm_num)
  have hdistX' : ∀ i : Fin 3,
      ‖exSheetRightA i - exSheetRightX'‖ = ![25 / 4, 25 / 4, 21 / 4] i :=
    fun i ↦ norm_sub_fin2_eq (by fin_cases i <;> dsimp <;> norm_num)
      (by rw [exSheetRightA_def, exSheetRightX'_def]; fin_cases i <;> dsimp <;> norm_num)
  have hneg_hyp : ∀ i : Fin 3,
      exSheetRightA i ∈ negSheet exSheetRightX (WithLp.toLp 2 ![0, -4 / 3]) (-9 / 4) := fun i ↦ by
    rw [mem_negSheet, hdistX i, inner_fin2, exSheetRightA_def]; fin_cases i <;> dsimp <;> norm_num
  have hS_hyp : ∃ S, exSheetRightHyperbola.IsSheet S ∧ ∀ i, exSheetRightA i ∈ S :=
    exists_isSheet_neg (hnc := exSheetRightHyperbola_not_collinear) (by norm_num) hneg_hyp
  have hecc_cone : ‖WithLp.toLp 2 ![(1 : ℝ), 1]‖ = Real.sqrt 2 :=
    norm_fin2_eq (by positivity) (by dsimp; rw [Real.sq_sqrt (by norm_num)]; norm_num)
  have hcone_eq : ∀ P : EuclideanSpace ℝ (Fin 2),
      P ∈ exSheetRightCone.pointSet ↔ P 0 = 0 ∨ P 1 = 3 := fun P ↦ by
    unfold exSheetRightCone
    rw [FocusQuadric.pointSet_mk, mem_focusQuadricSet,
      ← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), sq_abs, real_norm_sq_fin2, exSheetRightX_def,
      inner_fin2]; dsimp
    rw [show ((P 0 - 0) ^ 2 + (P 1 - 3) ^ 2 = (1 * P 0 + 1 * P 1 - 3) ^ 2) ↔
        2 * P 0 * (P 1 - 3) = 0 by constructor <;> intro h <;> linarith,
      mul_eq_zero, mul_eq_zero, or_iff_right (by norm_num : (2 : ℝ) ≠ 0), sub_eq_zero]
  have ha0_neg : exSheetRightA 0 ∈ negSheet exSheetRightX (WithLp.toLp 2 ![1, 1]) 3 := by
    rw [mem_negSheet, hdistX 0, inner_fin2, exSheetRightA_def]; dsimp; norm_num
  have ha0_npos : exSheetRightA 0 ∉ posSheet exSheetRightX (WithLp.toLp 2 ![1, 1]) 3 := by
    rw [mem_posSheet, hdistX 0, inner_fin2, exSheetRightA_def]; dsimp; norm_num
  have ha1_pos : exSheetRightA 1 ∈ posSheet exSheetRightX (WithLp.toLp 2 ![1, 1]) 3 := by
    rw [mem_posSheet, hdistX 1, inner_fin2, exSheetRightA_def]; dsimp; norm_num
  have ha1_nneg : exSheetRightA 1 ∉ negSheet exSheetRightX (WithLp.toLp 2 ![1, 1]) 3 := by
    rw [mem_negSheet, hdistX 1, inner_fin2, exSheetRightA_def]; dsimp; norm_num
  refine ⟨hnh, hhyp, hF_hyp,
    by unfold exSheetRightHyperbola; rw [FocusQuadric.otherFocus_mk, otherFocus_def, hecc_hyp,
         hl_hyp, exSheetRightX_def, exSheetRightX'_def]; ext k; fin_cases k <;> dsimp <;> norm_num,
    hneg_hyp, hS_hyp,
    by unfold exSheetRightCone
       rw [FocusQuadric.isConeOfRevolution_iff, FocusQuadric.eccentricity_mk,
         FocusQuadric.semilatusRectum_mk, hecc_cone,
         show ⟪WithLp.toLp 2 ![(1 : ℝ), 1], exSheetRightX⟫ - (3 : ℝ) = 0 by
           rw [exSheetRightX_def, inner_fin2]; dsimp; norm_num, abs_zero]
       exact ⟨by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num), rfl⟩,
    hcone_eq,
    fun i ↦ by rw [hcone_eq, exSheetRightA_def]; fin_cases i <;> dsimp <;> norm_num,
    ha0_neg, ha0_npos, ha1_pos, ha1_nneg, ?_,
    fun t ↦ basicSolutions_eq_pair_of_hyperboloid (by norm_num) hnh (by norm_num)
      (fun i ↦ by rw [hdistX' i, hdistX i]; fin_cases i <;> dsimp <;> norm_num)
      hhyp hF_hyp hS_hyp t⟩
  rintro ⟨S, hS, haS⟩; unfold exSheetRightCone at hS; rw [FocusQuadric.isSheet_mk] at hS
  rcases hS.2 with rfl | rfl
  · exact ha0_npos (haS 0)
  · exact ha1_nneg (haS 1)

end

end Papers.arxiv_2310_09261
