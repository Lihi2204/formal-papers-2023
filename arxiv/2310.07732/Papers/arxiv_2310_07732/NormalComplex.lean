module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shelby Cox, Mark Curiel, "The tropical
   polytope is the set of all weighted tropical Fermat-Weber points", arXiv:2310.07732v2,
   https://arxiv.org/abs/2310.07732. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Tropical.Hypersurface.CayleySubdivision
public import PaperLib.Algebra.Tropical.Hypersurface.RegularSubdivision
public import PaperLib.Analysis.Convex.CenteredLogRatio
public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import Mathlib.Analysis.Convex.Segment
public import Papers.arxiv_2310_07732.Defs
public import TauCeti.Analysis.Convex.StdSimplex

import TauCeti.Analysis.Convex.Exposed

/-!
# Normal Complexes, the Barycenter Lemma, the Cayley Trick, and Covector Decompositions

This module formalizes the polyhedral and tropical-convexity background (`sec:background`) of
Shelby Cox and Mark Curiel, *The tropical polytope is the set of all weighted tropical
Fermat–Weber points* (`arXiv:2310.07732v2`, under standard Lean axioms):
`weightedFWSignomial`, `normalComplex`, `projNormalComplex`, `zeroSumNormalComplex`,
`dualSubdivision`, `lem_barycenter` (`lem:barycenter`), `cayleySubdivision`, `cayleyFiberSection`,
`thm_cayley_trick` (`thm:cayley-trick`), `ex_cayley_trick` (`fig:cayley-trick`),
`tropVanishingSet`, `prop_tropical_vanishing_product` (`prop:tropical-vanishing-product`),
`activeCovector`, `covectorDecomposition`, `cor_normal_complex_fVw` (`cor:normal-complex-fVw`),
and `ex_tconv` (`ex:tconv`).
-/

public section

namespace Papers.arxiv_2310_07732

lemma support_tropLinearForm_nonempty {n : ℕ} (hn : 0 < n) (v : Fin n → ℝ) :
    (tropLinearForm v).support.Nonempty :=
  ⟨Pi.single ⟨0, hn⟩ (1 : ℝ), (mem_support_tropLinearForm_iff v _).mpr ⟨⟨0, hn⟩, rfl⟩⟩
lemma isHomogeneous_tropLinearForm {n : ℕ} (v : Fin n → ℝ) :
    (tropLinearForm v).IsHomogeneous 1 := by
  rw [TropicalPolynomial.isHomogeneous_iff]
  rintro w hw; obtain ⟨j, rfl⟩ := (mem_support_tropLinearForm_iff v w).mp hw; simp

/-- Weighted Fermat–Weber signomial $f_{V, \mathbf{w}}$ (`defn:f-V-w`). -/
noncomputable def weightedFWSignomial {m n : ℕ} (V : Fin m → Fin n → ℝ) (w : Fin m → ℝ) :
    TropicalPolynomial n := TropicalPolynomial.weightedProd (fun i ↦ tropLinearForm (V i)) w
lemma weightedFWSignomial_def {m n : ℕ} (V : Fin m → Fin n → ℝ) (w : Fin m → ℝ) :
    weightedFWSignomial V w =
      TropicalPolynomial.weightedProd (fun i ↦ tropLinearForm (V i)) w := by rfl
lemma support_weightedFWSignomial_nonempty {m n : ℕ} (hn : 0 < n) (V : Fin m → Fin n → ℝ)
    (w : Fin m → ℝ) : (weightedFWSignomial V w).support.Nonempty :=
  weightedFWSignomial_def V w ▸ TropicalPolynomial.support_weightedProd_nonempty fun i ↦
    support_tropLinearForm_nonempty hn (V i)
/-- Evaluation of `weightedFWSignomial V w` agrees with `weightedFWSignomialFun V w`. -/
theorem eval_weightedFWSignomial {m n : ℕ} (hn : 0 < n) (V : Fin m → Fin n → ℝ) {w : Fin m → ℝ}
    (hw : ∀ i, 0 ≤ w i) (x : Fin n → ℝ) :
    (weightedFWSignomial V w).eval x = weightedFWSignomialFun V w x := by
  rw [weightedFWSignomial_def,
    TropicalPolynomial.eval_weightedProd (fun i ↦ support_tropLinearForm_nonempty hn (V i)) hw,
    weightedFWSignomialFun_def]
/-- `weightedFWSignomial V w` is homogeneous of degree `∑ i, w i`. -/
theorem isHomogeneous_weightedFWSignomial {m n : ℕ} (V : Fin m → Fin n → ℝ) (w : Fin m → ℝ) :
    (weightedFWSignomial V w).IsHomogeneous (∑ i, w i) := by
  rw [weightedFWSignomial_def]; simpa only [mul_one] using
    TropicalPolynomial.IsHomogeneous.weightedProd (fun i ↦ isHomogeneous_tropLinearForm (V i)) w
theorem isHomogeneous_one_weightedFWSignomial {m n : ℕ} {w : Fin m → ℝ} (hw : IsWeightVector w)
    (V : Fin m → Fin n → ℝ) : (weightedFWSignomial V w).IsHomogeneous 1 :=
  hw.sum_eq_one ▸ isHomogeneous_weightedFWSignomial V w
/-- For `IsWeightVector w`, `(weightedFWSignomial V w).newtonPolytope` is the canonical standard
simplex `Set.range (fun t : Convexity.StdSimplex ℝ (Fin n) ↦ ⇑t.weights)`. -/
theorem newtonPolytope_weightedFWSignomial {m n : ℕ} (V : Fin m → Fin n → ℝ) {w : Fin m → ℝ}
    (hw : IsWeightVector w) : (weightedFWSignomial V w).newtonPolytope =
      Set.range (fun t : Convexity.StdSimplex ℝ (Fin n) ↦ ⇑t.weights) := by
  obtain ⟨hw_pos, hw_sum⟩ := isWeightVector_iff.mp hw
  rw [← newtonPolytope_tropLinearForm_eq_simplex (0 : Fin n → ℝ), weightedFWSignomial_def]
  exact TropicalPolynomial.newtonPolytope_weightedProd_eq_of_eq (fun i ↦ (hw_pos i).le) hw_sum
    (tropLinearForm (0 : Fin n → ℝ)).convex_newtonPolytope fun _ ↦ by
      rw [newtonPolytope_tropLinearForm_eq_simplex, newtonPolytope_tropLinearForm_eq_simplex]
theorem newtonPolytope_weightedFWSignomial_eq_tropLinearForm {m n : ℕ} (V : Fin m → Fin n → ℝ)
    {w : Fin m → ℝ} (hw : IsWeightVector w) : (weightedFWSignomial V w).newtonPolytope =
      (tropLinearForm (0 : Fin n → ℝ)).newtonPolytope := by
  rw [newtonPolytope_weightedFWSignomial V hw, newtonPolytope_tropLinearForm_eq_simplex]

/-- Normal complex $\mathrm{NC}(f)$ (`defn:normal-complex`). -/
def normalComplex {n : ℕ} (f : TropicalPolynomial n) : Set (Set (Fin n → ℝ)) :=
  {C | ∃ F, Convex.IsFace f.epigraph F ∧ F.Nonempty ∧ F ≠ f.epigraph ∧ C = Prod.fst '' F}
lemma normalComplex_def {n : ℕ} (f : TropicalPolynomial n) : normalComplex f =
    {C | ∃ F, Convex.IsFace f.epigraph F ∧ F.Nonempty ∧ F ≠ f.epigraph ∧ C = Prod.fst '' F} := by
  rfl
@[simp, grind =] lemma mem_normalComplex_iff {n : ℕ} {f : TropicalPolynomial n}
    {C : Set (Fin n → ℝ)} : C ∈ normalComplex f ↔
      ∃ F, Convex.IsFace f.epigraph F ∧ F.Nonempty ∧ F ≠ f.epigraph ∧ C = Prod.fst '' F := Iff.rfl

/-- Projected normal complex $\overline{\mathrm{NC}}(f)$ in `TropProjTorus n`. -/
def projNormalComplex {n : ℕ} (f : TropicalPolynomial n) : Set (Set (TropProjTorus n)) :=
  (Set.image (toTropProjTorus n)) '' normalComplex f
lemma projNormalComplex_def {n : ℕ} (f : TropicalPolynomial n) :
    projNormalComplex f = (Set.image (toTropProjTorus n)) '' normalComplex f := by rfl
@[simp, grind =] lemma mem_projNormalComplex_iff {n : ℕ} {f : TropicalPolynomial n}
    {D : Set (TropProjTorus n)} :
    D ∈ projNormalComplex f ↔ ∃ C ∈ normalComplex f, toTropProjTorus n '' C = D := Iff.rfl

/-- Normal complex restricted to `Convexity.zeroSumHyperplane (Fin n)`,
$\mathrm{NC}(f) \cap H_0$. -/
def zeroSumNormalComplex {n : ℕ} (f : TropicalPolynomial n) : Set (Set (Fin n → ℝ)) :=
  (fun C ↦ C ∩ (Convexity.zeroSumHyperplane (Fin n) : Set (Fin n → ℝ))) '' normalComplex f
lemma zeroSumNormalComplex_def {n : ℕ} (f : TropicalPolynomial n) : zeroSumNormalComplex f =
    (fun C ↦ C ∩ (Convexity.zeroSumHyperplane (Fin n) : Set (Fin n → ℝ))) ''
      normalComplex f := by rfl
@[simp, grind =] lemma mem_zeroSumNormalComplex_iff {n : ℕ} {f : TropicalPolynomial n}
    {D : Set (Fin n → ℝ)} : D ∈ zeroSumNormalComplex f ↔
      ∃ C ∈ normalComplex f,
        C ∩ (Convexity.zeroSumHyperplane (Fin n) : Set (Fin n → ℝ)) = D := Iff.rfl

/-- Regular subdivision $\mathrm{Subdiv}(f)$ dual to `f`: the range of `f.dualCellPolytope`. -/
noncomputable def dualSubdivision {n : ℕ} (f : TropicalPolynomial n) : Set (Set (Fin n → ℝ)) :=
  Set.range f.dualCellPolytope
lemma dualSubdivision_def {n : ℕ} (f : TropicalPolynomial n) :
    dualSubdivision f = Set.range f.dualCellPolytope := by rfl
@[simp, grind =] lemma mem_dualSubdivision_iff {n : ℕ} {f : TropicalPolynomial n}
    {P : Set (Fin n → ℝ)} : P ∈ dualSubdivision f ↔ ∃ x : Fin n → ℝ, f.dualCellPolytope x = P :=
  Iff.rfl

private lemma exists_mem_intrinsicInterior_dualCellPolytope {n : ℕ} {f : TropicalPolynomial n}
    (hf : f.support.Nonempty) (x₀ : Fin n → ℝ) :
    ∃ m : Fin n → ℝ, m ∈ intrinsicInterior ℝ (f.dualCellPolytope x₀) := by
  have hcard : (0 : ℝ) < ((f.activeMonomials x₀).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (f.activeMonomials_nonempty hf x₀))
  let μ : (Fin n → ℝ) → ℝ := fun _ ↦ ((f.activeMonomials x₀).card : ℝ)⁻¹
  refine ⟨∑ a ∈ f.activeMonomials x₀, μ a • a,
    TropicalPolynomial.mem_intrinsicInterior_dualCellPolytope_iff.mpr
      ⟨μ, fun _ _ ↦ inv_pos.mpr hcard, ?_, rfl⟩⟩
  simp only [μ, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard.ne']

/-- Active-cell characterization of `normalComplex f` when `f.support.Nonempty`. -/
theorem normalComplex_eq_range_closedCell_activeMonomials {n : ℕ} {f : TropicalPolynomial n}
    (hf : f.support.Nonempty) :
    normalComplex f = Set.range (fun x₀ : Fin n → ℝ ↦ f.closedCell (f.activeMonomials x₀)) := by
  ext C; simp only [mem_normalComplex_iff, Convex.isFace_iff, Set.mem_range]
  refine ⟨fun ⟨F, hFexp, hFne, hFprop, hC⟩ ↦ ?_, fun ⟨x₀, hC⟩ ↦ ?_⟩
  · obtain ⟨x₀, hx₀⟩ :=
      TropicalPolynomial.exists_closedCell_fst_image_of_isExposed_epigraph hf hFexp hFne hFprop
    exact ⟨x₀, (hC.trans hx₀).symm⟩
  · subst hC; obtain ⟨m, hm⟩ := exists_mem_intrinsicInterior_dualCellPolytope hf x₀
    let F := f.epigraphSlopeFace m
    have hproj : Prod.fst '' F = f.closedCell (f.activeMonomials x₀) := by
      rw [f.fst_image_epigraphSlopeFace m,
        f.normalCellOfSlope_eq_closedCell_of_mem_intrinsicInterior_dualCellPolytope hf hm]
    have hx₀_mem : x₀ ∈ f.closedCell (f.activeMonomials x₀) :=
      (f.mem_closedCell_iff_subset_activeMonomials (f.activeMonomials_subset_support x₀)).mpr
        Finset.Subset.rfl
    have hFne : F.Nonempty := (hproj.symm ▸ ⟨x₀, hx₀_mem⟩ : (Prod.fst '' F).Nonempty).of_image
    have hFprop : F ≠ f.epigraph := fun hEq ↦ by
      have hp : (x₀, f.eval x₀ + 1) ∈ f.epigraph :=
        TropicalPolynomial.mem_epigraph_iff.mpr (by linarith)
      linarith [TropicalPolynomial.snd_eq_eval_of_mem_epigraphSlopeFace (hEq ▸ hp)]
    exact ⟨F, f.isExposed_epigraphSlopeFace m, hFne, hFprop, hproj.symm⟩

theorem sum_eq_of_mem_newtonPolytope_of_isHomogeneous {n : ℕ} {f : TropicalPolynomial n} {d : ℝ}
    (hf_hom : f.IsHomogeneous d) {u : Fin n → ℝ} (hu : u ∈ f.newtonPolytope) : ∑ j, u j = d := by
  rw [TropicalPolynomial.newtonPolytope_eq] at hu
  have hconv : Convex ℝ {v : Fin n → ℝ | ∑ j, v j = d} := by
    rintro x hx y hy a b _ _ hab
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum] at hx hy ⊢; rw [hx, hy, ← add_mul, hab, one_mul]
  exact convexHull_min (fun w hw ↦ TropicalPolynomial.isHomogeneous_iff.mp hf_hom w hw) hconv hu

theorem eq_div_of_smul_one_mem_newtonPolytope {n : ℕ} (hn : 0 < n) {f : TropicalPolynomial n}
    {d lam : ℝ} (hf_hom : f.IsHomogeneous d) (hmem : lam • (1 : Fin n → ℝ) ∈ f.newtonPolytope) :
    lam = d / (n : ℝ) := by
  have hsum := sum_eq_of_mem_newtonPolytope_of_isHomogeneous hf_hom hmem
  simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul] at hsum
  exact eq_div_of_mul_eq (Nat.cast_ne_zero.mpr hn.ne') (by linarith)

private lemma linearMap_eq_dotProduct_fin {n : ℕ} (L : (Fin n → ℝ) →ₗ[ℝ] ℝ) :
    ∃ v : Fin n → ℝ, ∀ x : Fin n → ℝ, L x = dotProduct v x := by
  refine ⟨fun i ↦ L (Pi.single i 1), fun x ↦ ?_⟩; conv_lhs => rw [pi_eq_sum_univ x, map_sum]
  simp only [map_smul, smul_eq_mul, dotProduct, mul_comm]
  exact Finset.sum_congr rfl fun i _ ↦ by congr 2; ext j; simp [Pi.single_apply, eq_comm]
private lemma convex_dotProduct_le {n : ℕ} (v : Fin n → ℝ) (C : ℝ) :
    Convex ℝ {w : Fin n → ℝ | dotProduct v w ≤ C} := by
  rintro x hx y hy a b ha hb hab; simp only [Set.mem_ofPred_eq] at hx hy ⊢
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)).trans_eq
    (by rw [← add_mul, hab, one_mul])

private lemma mem_intrinsicInterior_dualCell_of_mem_intrinsicInterior_normalCell {n : ℕ}
    {f : TropicalPolynomial n} (hf : f.support.Nonempty) {m x₀ : Fin n → ℝ}
    (hx₀ : x₀ ∈ intrinsicInterior ℝ (f.normalCellOfSlope m)) :
    m ∈ intrinsicInterior ℝ (f.dualCellPolytope x₀) := by
  classical
  obtain ⟨hcell, hm_dual⟩ := f.normalCellOfSlope_eq_closedCell_of_mem_intrinsicInterior hf hx₀
  let A := f.activeMonomials x₀; let P := f.dualCellPolytope x₀
  have hP : Convex.IsPolytope P := Convex.isPolytope_iff.mpr ⟨A, (f.dualCellPolytope_eq x₀).symm⟩
  by_contra hm_not; let F := Convex.minimalFace P m
  have hF_face : Convex.IsFace P F := Convex.isFace_minimalFace hP hm_dual
  have hm_F : m ∈ F := Convex.mem_minimalFace P m
  have hFP : F ≠ P := fun h ↦ hm_not (by
    have hmF := Convex.mem_intrinsicInterior_minimalFace hP hm_dual
    dsimp only [F, P] at h hmF; rwa [h] at hmF)
  obtain ⟨L, hL⟩ := (Convex.isFace_iff.mp hF_face) ⟨m, hm_F⟩
  obtain ⟨v, hv⟩ := linearMap_eq_dotProduct_fin L.toLinearMap
  have hvL : ∀ x : Fin n → ℝ, L x = dotProduct v x := hv
  have hm_max : ∀ u ∈ P, dotProduct v u ≤ dotProduct v m := fun u hu ↦ by
    have hm_in : m ∈ {u ∈ P | ∀ w ∈ P, L w ≤ L u} := hL ▸ hm_F
    have hle := hm_in.2 u hu; rwa [hvL, hvL] at hle
  have hex_lt : ∃ a₀ ∈ A, dotProduct v a₀ < dotProduct v m := by
    by_contra hall; push Not at hall
    have hsub : (A : Set (Fin n → ℝ)) ⊆ {u | dotProduct (-v) u ≤ dotProduct (-v) m} :=
      fun a ha ↦ by simp only [Set.mem_ofPred_eq, neg_dotProduct]; linarith [hall a ha]
    have hP_ge : ∀ u ∈ P, dotProduct v m ≤ dotProduct v u := fun u hu ↦ by
      have hu' : u ∈ convexHull ℝ (A : Set (Fin n → ℝ)) := by
        simpa only [P, f.dualCellPolytope_eq x₀] using hu
      have hle := convexHull_min hsub (convex_dotProduct_le (-v) _) hu'
      simp only [Set.mem_ofPred_eq, neg_dotProduct] at hle; linarith
    apply hFP; rw [hL]; ext u; simp only [Set.mem_ofPred_eq, hvL, and_iff_left_iff_imp]
    exact fun hu w hw ↦ (hm_max w hw).trans (hP_ge u hu)
  obtain ⟨a₀, ha₀, ha₀_lt⟩ := hex_lt
  obtain ⟨a₁, ha₁, ha₁_max⟩ :=
    Finset.exists_max_image A (dotProduct v) (f.activeMonomials_nonempty hf x₀)
  have hm_ch : m ∈ convexHull ℝ (A : Set (Fin n → ℝ)) := by
    simpa only [P, f.dualCellPolytope_eq x₀] using hm_dual
  have ha₁_eq : dotProduct v a₁ = dotProduct v m :=
    le_antisymm (hm_max a₁ (subset_convexHull ℝ _ (Finset.mem_coe.mpr ha₁)))
      (convexHull_min (fun a ha ↦ ha₁_max a ha) (convex_dotProduct_le v _) hm_ch)
  let B := f.support \ A
  have hB_gap : ∀ b ∈ B, 0 < f.eval x₀ - (f.coeff b + dotProduct x₀ b) := fun b hb ↦ by
    obtain ⟨hbs, hba⟩ := Finset.mem_sdiff.mp hb
    exact sub_pos.mpr (lt_of_le_of_ne (f.coeff_add_dotProduct_le_eval hbs x₀) fun heq ↦
      hba ((f.mem_activeMonomials_iff_eq_eval x₀ hbs).mpr heq))
  have hex_eps : ∃ ε : ℝ, 0 < ε ∧ ∀ b ∈ B,
      f.coeff b + dotProduct (x₀ + ε • v) b ≤ f.eval x₀ + ε * dotProduct v m := by
    by_cases hB : B.Nonempty
    · let gmin := B.inf' hB (fun b ↦ f.eval x₀ - (f.coeff b + dotProduct x₀ b))
      let M := B.sup' hB (fun b ↦ |dotProduct v b - dotProduct v m|)
      have hg_pos : 0 < gmin := (Finset.lt_inf'_iff hB).mpr hB_gap
      obtain ⟨b₀, hb₀⟩ := hB
      have hM1_pos : 0 < M + 1 := by
        linarith [(abs_nonneg _).trans
          (Finset.le_sup' (fun b ↦ |dotProduct v b - dotProduct v m|) hb₀)]
      refine ⟨gmin / (M + 1), div_pos hg_pos hM1_pos, fun b hb ↦ ?_⟩
      have hgb := Finset.inf'_le (fun u ↦ f.eval x₀ - (f.coeff u + dotProduct x₀ u)) hb
      have hMb := (le_abs_self _).trans
        (Finset.le_sup' (fun u ↦ |dotProduct v u - dotProduct v m|) hb)
      have hbd : dotProduct v b - dotProduct v m ≤ M + 1 := by linarith
      have hmul := (mul_le_mul_of_nonneg_left hbd (div_pos hg_pos hM1_pos).le).trans_eq
        (div_mul_cancel₀ gmin hM1_pos.ne')
      rw [add_dotProduct, smul_dotProduct, smul_eq_mul]; linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hB
      exact ⟨1, zero_lt_one, fun b hb ↦ by simp [hB] at hb⟩
  obtain ⟨ε, hε_pos, hε_B⟩ := hex_eps; let x₁ := x₀ + ε • v
  have heval_x₁ : f.eval x₁ = f.eval x₀ + ε * dotProduct v m := by
    rw [TropicalPolynomial.eval_eq_sup' hf]
    refine le_antisymm (Finset.sup'_le hf _ fun w hw ↦ ?_) ?_
    · by_cases hwA : w ∈ A
      · have hw0 := (f.mem_activeMonomials_iff_eq_eval x₀
          (f.activeMonomials_subset_support x₀ hwA)).mp hwA
        rw [TropicalPolynomial.monomialEval_apply] at hw0
        have hvw := hm_max w (subset_convexHull ℝ _ (Finset.mem_coe.mpr hwA))
        dsimp only [x₁]; rw [add_dotProduct, smul_dotProduct, smul_eq_mul]; nlinarith
      · exact hε_B w (Finset.mem_sdiff.mpr ⟨hw, hwA⟩)
    · have ha₁_s := f.activeMonomials_subset_support x₀ ha₁
      have ha₁_0 := (f.mem_activeMonomials_iff_eq_eval x₀ ha₁_s).mp ha₁
      rw [TropicalPolynomial.monomialEval_apply] at ha₁_0
      have hval : f.coeff a₁ + dotProduct x₁ a₁ = f.eval x₀ + ε * dotProduct v m := by
        dsimp only [x₁]; rw [add_dotProduct, smul_dotProduct, smul_eq_mul, ha₁_eq]; linarith
      rw [← hval]; exact Finset.le_sup' (fun w ↦ f.coeff w + dotProduct x₁ w) ha₁_s
  have hx₁_slope : x₁ ∈ f.normalCellOfSlope m := by
    have hx₀_slope := intrinsicInterior_subset hx₀
    rw [TropicalPolynomial.mem_normalCellOfSlope_iff] at hx₀_slope ⊢
    intro y; suffices dotProduct m x₁ - f.eval x₁ = dotProduct m x₀ - f.eval x₀ by
      rw [this]; exact hx₀_slope y
    dsimp only [x₁]
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_comm m v, heval_x₁]; ring
  have ha₀_act : a₀ ∈ f.activeMonomials x₁ :=
    (f.mem_closedCell_iff_subset_activeMonomials (f.activeMonomials_subset_support x₀)).mp
      (hcell ▸ hx₁_slope) ha₀
  have ha₀_s := f.activeMonomials_subset_support x₀ ha₀
  have ha₀_0 := (f.mem_activeMonomials_iff_eq_eval x₀ ha₀_s).mp ha₀
  have ha₀_1 := (f.mem_activeMonomials_iff_eq_eval x₁ ha₀_s).mp ha₀_act
  rw [TropicalPolynomial.monomialEval_apply] at ha₀_0 ha₀_1; dsimp only [x₁] at ha₀_1
  rw [add_dotProduct, smul_dotProduct, smul_eq_mul, heval_x₁] at ha₀_1; nlinarith
theorem exists_mem_intrinsicInterior_dualCellPolytope_of_mem_newtonPolytope {n : ℕ}
    {f : TropicalPolynomial n} (hf : f.support.Nonempty) {m : Fin n → ℝ}
    (hm : m ∈ f.newtonPolytope) :
    ∃ x₀ : Fin n → ℝ, m ∈ intrinsicInterior ℝ (f.dualCellPolytope x₀) :=
  let ⟨x₀, hx₀, _⟩ := f.exists_mem_intrinsicInterior_normalCellOfSlope hf hm
  ⟨x₀, mem_intrinsicInterior_dualCell_of_mem_intrinsicInterior_normalCell hf hx₀⟩

/-- Barycenter lemma (`lem:barycenter`, Newton-polytope existence form). -/
theorem lem_barycenter_exists_iff_newtonPolytope {n : ℕ} {f : TropicalPolynomial n} {d : ℝ}
    (hf : f.support.Nonempty) (hf_hom : f.IsHomogeneous d) :
    (∃ x ∈ Convexity.zeroSumHyperplane (Fin n),
        IsMinOn f.eval (Convexity.zeroSumHyperplane (Fin n) : Set (Fin n → ℝ)) x) ↔
      (d / (n : ℝ)) • (1 : Fin n → ℝ) ∈ f.newtonPolytope :=
  TropicalPolynomial.exists_isMinOn_zeroSumHyperplane_iff_barycenter_mem_newtonPolytope hf hf_hom

/-- Barycenter lemma (`lem:barycenter`, central-cell existence equivalence). -/
theorem lem_barycenter_exists_iff {n : ℕ} (hn : 0 < n) {f : TropicalPolynomial n} {d : ℝ}
    (hf : f.support.Nonempty) (hf_hom : f.IsHomogeneous d) :
    (∃ x ∈ Convexity.zeroSumHyperplane (Fin n),
        IsMinOn f.eval (Convexity.zeroSumHyperplane (Fin n) : Set (Fin n → ℝ)) x) ↔
      ∃ (x₀ : Fin n → ℝ) (lam : ℝ),
        lam • (1 : Fin n → ℝ) ∈ intrinsicInterior ℝ (f.dualCellPolytope x₀) := by
  rw [lem_barycenter_exists_iff_newtonPolytope hf hf_hom]
  refine ⟨fun hbary ↦ ?_, fun ⟨x₀, lam, hlam⟩ ↦ ?_⟩
  · obtain ⟨x₀, hx₀⟩ :=
      exists_mem_intrinsicInterior_dualCellPolytope_of_mem_newtonPolytope hf hbary
    exact ⟨x₀, d / (n : ℝ), hx₀⟩
  · have hmem := f.dualCellPolytope_subset_newtonPolytope x₀ (intrinsicInterior_subset hlam)
    rwa [eq_div_of_smul_one_mem_newtonPolytope hn hf_hom hmem] at hmem

/-- Barycenter lemma (`lem:barycenter`, minimizer-cell identity on
`Convexity.zeroSumHyperplane (Fin n)`). -/
theorem lem_barycenter_setOf_isMinOn {n : ℕ} (hn : 0 < n) {f : TropicalPolynomial n} {d lam : ℝ}
    {x₀ : Fin n → ℝ} (hf : f.support.Nonempty) (hf_hom : f.IsHomogeneous d)
    (hcentral : lam • (1 : Fin n → ℝ) ∈ intrinsicInterior ℝ (f.dualCellPolytope x₀)) :
    {x : Fin n → ℝ | x ∈ Convexity.zeroSumHyperplane (Fin n) ∧
        IsMinOn f.eval (Convexity.zeroSumHyperplane (Fin n) : Set (Fin n → ℝ)) x} =
      f.closedCell (f.activeMonomials x₀) ∩
          (Convexity.zeroSumHyperplane (Fin n) : Set (Fin n → ℝ)) ∧
    f.closedCell (f.activeMonomials x₀) ∩
        (Convexity.zeroSumHyperplane (Fin n) : Set (Fin n → ℝ)) ∈
      zeroSumNormalComplex f := by
  have hmem := f.dualCellPolytope_subset_newtonPolytope x₀ (intrinsicInterior_subset hcentral)
  have hlam : lam = d / (n : ℝ) := eq_div_of_smul_one_mem_newtonPolytope hn hf_hom hmem
  have hbary : (d / (n : ℝ)) • (1 : Fin n → ℝ) ∈ intrinsicInterior ℝ (f.dualCellPolytope x₀) :=
    hlam ▸ hcentral
  refine ⟨TropicalPolynomial.setOf_isMinOn_zeroSumHyperplane_eq_closedCell_inter hf hf_hom hbary,
    ?_⟩
  rw [mem_zeroSumNormalComplex_iff, normalComplex_eq_range_closedCell_activeMonomials hf]
  exact ⟨f.closedCell (f.activeMonomials x₀), ⟨x₀, rfl⟩, rfl⟩

/-- Barycenter lemma (`lem:barycenter`, projected minimizer cell on `TropProjTorus n`). -/
theorem lem_barycenter {n : ℕ} (hn : 0 < n) {f : TropicalPolynomial n} {d lam : ℝ}
    {x₀ : Fin n → ℝ} (hf : f.support.Nonempty) (hf_hom : f.IsHomogeneous d)
    (hcentral : lam • (1 : Fin n → ℝ) ∈ intrinsicInterior ℝ (f.dualCellPolytope x₀)) :
    toTropProjTorus n '' {x : Fin n → ℝ | x ∈ Convexity.zeroSumHyperplane (Fin n) ∧
        IsMinOn f.eval (Convexity.zeroSumHyperplane (Fin n) : Set (Fin n → ℝ)) x} =
      toTropProjTorus n '' f.closedCell (f.activeMonomials x₀) ∧
    toTropProjTorus n '' f.closedCell (f.activeMonomials x₀) ∈ projNormalComplex f := by
  obtain ⟨hset, -⟩ := lem_barycenter_setOf_isMinOn hn hf hf_hom hcentral; refine ⟨?_, ?_⟩
  · rw [hset]; refine Set.Subset.antisymm (Set.image_mono Set.inter_subset_left) ?_
    rintro _ ⟨y, hy, rfl⟩; let y₀ := zeroSumRep hn (toTropProjTorus n y)
    refine ⟨y₀, ⟨?_, zeroSumRep_mem_zeroSumHyperplane hn (toTropProjTorus n y)⟩,
      toTropProjTorus_zeroSumRep hn (toTropProjTorus n y)⟩
    have hy₀_eq : y₀ = y + (-((∑ i, y i) / (n : ℝ))) • (1 : Fin n → ℝ) := by
      dsimp only [y₀]; rw [neg_smul, ← sub_eq_add_neg]; exact zeroSumRep_toTropProjTorus hn y
    rw [hy₀_eq]
    exact (hf_hom.mem_closedCell_add_smul_one_iff (f.activeMonomials_subset_support x₀) y _).mpr hy
  · rw [mem_projNormalComplex_iff, normalComplex_eq_range_closedCell_activeMonomials hf]
    exact ⟨f.closedCell (f.activeMonomials x₀), ⟨x₀, rfl⟩, rfl⟩

/-- Cayley subdivision $\Sigma(f_1, \dots, f_m)$ (`defn:cayley-subdivsion`). -/
noncomputable def cayleySubdivision {m n : ℕ} (f : Fin m → TropicalPolynomial n) :
    Set (Set (Fin (m + n) → ℝ)) := Set.range fun x : Fin n → ℝ ↦
  (TropicalPolynomial.cayleyPoly f).dualCellPolytope (TropicalPolynomial.cayleyLiftVec f x)
lemma cayleySubdivision_def {m n : ℕ} (f : Fin m → TropicalPolynomial n) :
    cayleySubdivision f = Set.range fun x : Fin n → ℝ ↦
      (TropicalPolynomial.cayleyPoly f).dualCellPolytope
        (TropicalPolynomial.cayleyLiftVec f x) := by rfl
@[simp, grind =] lemma mem_cayleySubdivision_iff {m n : ℕ} {f : Fin m → TropicalPolynomial n}
    {C : Set (Fin (m + n) → ℝ)} : C ∈ cayleySubdivision f ↔ ∃ x : Fin n → ℝ,
      (TropicalPolynomial.cayleyPoly f).dualCellPolytope
        (TropicalPolynomial.cayleyLiftVec f x) = C := Iff.rfl

/-- Linear section $W(\mathbf{w}) \cap C = \{u \in \mathbb{R}^n \mid (\mathbf{w}, u) \in C\}$. -/
def cayleyFiberSection {m n : ℕ} (w : Fin m → ℝ) (C : Set (Fin (m + n) → ℝ)) : Set (Fin n → ℝ) :=
  {u : Fin n → ℝ | TropicalPolynomial.cayleyVec (w, u) ∈ C}
lemma cayleyFiberSection_def {m n : ℕ} (w : Fin m → ℝ) (C : Set (Fin (m + n) → ℝ)) :
    cayleyFiberSection w C = {u : Fin n → ℝ | TropicalPolynomial.cayleyVec (w, u) ∈ C} := by rfl
@[simp, grind =] lemma mem_cayleyFiberSection_iff {m n : ℕ} {w : Fin m → ℝ}
    {C : Set (Fin (m + n) → ℝ)} {u : Fin n → ℝ} :
    u ∈ cayleyFiberSection w C ↔ TropicalPolynomial.cayleyVec (w, u) ∈ C := Iff.rfl

theorem cayleyFiberSection_dualCellPolytope {m n : ℕ} (f : Fin m → TropicalPolynomial n)
    {w : Fin m → ℝ} (hw : IsWeightVector w) (x : Fin n → ℝ) :
    cayleyFiberSection w ((TropicalPolynomial.cayleyPoly f).dualCellPolytope
      (TropicalPolynomial.cayleyLiftVec f x)) =
      (TropicalPolynomial.weightedProd f w).dualCellPolytope x :=
  let ⟨hw_pos, hw_sum⟩ := isWeightVector_iff.mp hw
  TropicalPolynomial.cayleySection_dualCellPolytope f hw_pos hw_sum x

/-- Weighted Cayley trick (`thm:cayley-trick`, stated with weighted factors $f_i^{\odot w_i}$). -/
theorem thm_cayley_trick {m n : ℕ} (f : Fin m → TropicalPolynomial n) {w : Fin m → ℝ}
    (hw : IsWeightVector w) : dualSubdivision (TropicalPolynomial.weightedProd f w) =
      cayleyFiberSection w '' cayleySubdivision f := by
  rw [dualSubdivision_def, cayleySubdivision_def, ← Set.range_comp]
  exact congrArg Set.range (funext fun x ↦ (cayleyFiberSection_dualCellPolytope f hw x).symm)

theorem thm_cayley_trick_intrinsicInterior_iff {m n : ℕ} (f : Fin m → TropicalPolynomial n)
    {w : Fin m → ℝ} (hw : IsWeightVector w) (x u : Fin n → ℝ) :
    TropicalPolynomial.cayleyVec (w, u) ∈ intrinsicInterior ℝ
      ((TropicalPolynomial.cayleyPoly f).dualCellPolytope (TropicalPolynomial.cayleyLiftVec f x)) ↔
      u ∈ intrinsicInterior ℝ ((TropicalPolynomial.weightedProd f w).dualCellPolytope x) :=
  let ⟨hw_pos, hw_sum⟩ := isWeightVector_iff.mp hw
  TropicalPolynomial.cayleyVec_mem_intrinsicInterior_dualCellPolytope_iff hw_pos hw_sum

/-- Uniform weight vector $\frac{1}{2} \mathbf{1}_2 = (1/2, 1/2)$ (`fig:cayley-trick`). -/
noncomputable def runningExUniformWeights : Fin 2 → ℝ := ![1 / 2, 1 / 2]
lemma runningExUniformWeights_def : runningExUniformWeights = ![1 / 2, 1 / 2] := by rfl
lemma isWeightVector_runningExUniformWeights : IsWeightVector runningExUniformWeights := by
  rw [isWeightVector_iff]
  refine ⟨fun i ↦ by fin_cases i <;> norm_num [runningExUniformWeights], ?_⟩
  simp [runningExUniformWeights, Fin.sum_univ_two]; norm_num

private lemma mem_activeMonomials_tropLinearForm_single_iff {n : ℕ} (v x : Fin n → ℝ) (j : Fin n) :
    Pi.single j (1 : ℝ) ∈ (tropLinearForm v).activeMonomials x ↔
      ∀ k : Fin n, x k - v k ≤ x j - v j := by
  rw [TropicalPolynomial.mem_activeMonomials]
  refine ⟨fun ⟨_, h⟩ k ↦ ?_, fun h ↦ ⟨(mem_support_tropLinearForm_iff v _).mpr ⟨j, rfl⟩, ?_⟩⟩
  · have hk := h (Pi.single k 1) ((mem_support_tropLinearForm_iff v _).mpr ⟨k, rfl⟩)
    simp only [coeff_tropLinearForm_single, dotProduct, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hk; linarith
  · rintro w hw; obtain ⟨k, rfl⟩ := (mem_support_tropLinearForm_iff v w).mp hw; have hk := h k
    simp only [coeff_tropLinearForm_single, dotProduct, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; linarith
private lemma mem_activeMonomials_cayley_linear_iff {m n : ℕ} (V : Fin m → Fin n → ℝ)
    (x : Fin n → ℝ) (z : Fin (m + n) → ℝ) :
    z ∈ (TropicalPolynomial.cayleyPoly (fun i ↦ tropLinearForm (V i))).activeMonomials
      (TropicalPolynomial.cayleyLiftVec (fun i ↦ tropLinearForm (V i)) x) ↔
      ∃ (i : Fin m) (j : Fin n), (∀ k : Fin n, x k - V i k ≤ x j - V i j) ∧
        TropicalPolynomial.cayleyPoint i (Pi.single j (1 : ℝ)) = z := by
  rw [TropicalPolynomial.mem_activeMonomials_cayleyPoly_cayleyLiftVec_iff]
  refine ⟨fun ⟨i, a, ha, hz⟩ ↦ ?_, fun ⟨i, j, hj, hz⟩ ↦
    ⟨i, Pi.single j 1, (mem_activeMonomials_tropLinearForm_single_iff _ _ _).mpr hj, hz⟩⟩
  obtain ⟨j, rfl⟩ := (mem_support_tropLinearForm_iff _ a).mp
    ((tropLinearForm (V i)).activeMonomials_subset_support _ ha)
  exact ⟨i, j, (mem_activeMonomials_tropLinearForm_single_iff _ _ _).mp ha, hz⟩
private lemma cayleyPoint_fin23_ne {i₁ i₂ : Fin 2} {j₁ j₂ : Fin 3} (h : i₁ ≠ i₂ ∨ j₁ ≠ j₂) :
    TropicalPolynomial.cayleyPoint i₁ (Pi.single j₁ (1 : ℝ)) ≠
      TropicalPolynomial.cayleyPoint i₂ (Pi.single j₂ (1 : ℝ)) := fun heq ↦ by
  obtain ⟨hi, hj⟩ := TropicalPolynomial.cayleyPoint_inj.mp heq
  rcases h with h | h; · exact h hi
  have := congrFun hj j₁; simp [h] at this
private lemma forall_fin3 {P : Fin 3 → Prop} : (∀ k, P k) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ k ↦ by fin_cases k <;> assumption⟩
private lemma exists_fin3 {P : Fin 3 → Prop} : (∃ k, P k) ↔ P 0 ∨ P 1 ∨ P 2 :=
  ⟨fun ⟨k, hk⟩ ↦ by fin_cases k; exacts [Or.inl hk, Or.inr (Or.inl hk), Or.inr (Or.inr hk)],
   by rintro (h | h | h); exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]⟩

/-- Cayley subdivision illustration (`fig:cayley-trick`) on `runningExData`. -/
theorem ex_cayley_trick :
    (∀ w : Fin 2 → ℝ, IsWeightVector w →
      dualSubdivision (weightedFWSignomial runningExData w) =
        cayleyFiberSection w '' cayleySubdivision (fun i ↦ tropLinearForm (runningExData i))) ∧
    (1 / 3 : ℝ) • (1 : Fin 3 → ℝ) ∈ intrinsicInterior ℝ
      ((weightedFWSignomial runningExData runningExUniformWeights).dualCellPolytope ![0, -1, 0]) ∧
    (1 / 3 : ℝ) • (1 : Fin 3 → ℝ) ∈ intrinsicInterior ℝ
      ((weightedFWSignomial runningExData runningExWeights).dualCellPolytope ![1 / 2, -1, 0]) := by
  let f : Fin 2 → TropicalPolynomial 3 := fun i ↦ tropLinearForm (runningExData i)
  let cp (i : Fin 2) (j : Fin 3) := TropicalPolynomial.cayleyPoint i (Pi.single j (1 : ℝ))
  have hcp (i : Fin 2) (j : Fin 3) :
      TropicalPolynomial.cayleyPoint i (Pi.single j (1 : ℝ)) = cp i j := rfl
  have hact_unif : (TropicalPolynomial.cayleyPoly f).activeMonomials
      (TropicalPolynomial.cayleyLiftVec f ![0, -1, 0]) = {cp 0 0, cp 0 2, cp 1 1, cp 1 2} := by
    ext z; rw [mem_activeMonomials_cayley_linear_iff]; simp only [hcp, Fin.exists_fin_two,
      exists_fin3, forall_fin3, Finset.mem_insert, Finset.mem_singleton, runningExData_def]
    norm_num [eq_comm]; tauto
  have hact_wt : (TropicalPolynomial.cayleyPoly f).activeMonomials
      (TropicalPolynomial.cayleyLiftVec f ![1 / 2, -1, 0]) = {cp 0 0, cp 1 1, cp 1 2} := by
    ext z; rw [mem_activeMonomials_cayley_linear_iff]; simp only [hcp, Fin.exists_fin_two,
      exists_fin3, forall_fin3, Finset.mem_insert, Finset.mem_singleton, runningExData_def]
    norm_num [eq_comm]
  have hd02 : cp 0 2 ∉ ({cp 1 1, cp 1 2} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨cayleyPoint_fin23_ne (Or.inl (by decide)), cayleyPoint_fin23_ne (Or.inl (by decide))⟩
  have hd11 : cp 1 1 ∉ ({cp 1 2} : Finset _) :=
    Finset.notMem_singleton.mpr (cayleyPoint_fin23_ne (Or.inr (by decide)))
  refine ⟨fun w hw ↦ weightedFWSignomial_def runningExData w ▸ thm_cayley_trick f hw, ?_, ?_⟩
  · rw [weightedFWSignomial_def, ← thm_cayley_trick_intrinsicInterior_iff f
      isWeightVector_runningExUniformWeights ![0, -1, 0] ((1 / 3 : ℝ) • (1 : Fin 3 → ℝ)),
      TropicalPolynomial.mem_intrinsicInterior_dualCellPolytope_iff, hact_unif]
    have hd00 : cp 0 0 ∉ ({cp 0 2, cp 1 1, cp 1 2} : Finset _) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨cayleyPoint_fin23_ne (Or.inr (by decide)),
        cayleyPoint_fin23_ne (Or.inl (by decide)), cayleyPoint_fin23_ne (Or.inl (by decide))⟩
    let μ : (Fin (2 + 3) → ℝ) → ℝ := fun z ↦ 1 / 3 - (1 / 6) * z (Fin.natAdd 2 (2 : Fin 3))
    refine ⟨μ, fun z hz ↦ ?_, ?_, ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;>
        simp only [μ, cp, TropicalPolynomial.cayleyPoint_def, TropicalPolynomial.cayleyVec_natAdd]
        <;> norm_num
    · rw [Finset.sum_insert hd00, Finset.sum_insert hd02, Finset.sum_insert hd11,
        Finset.sum_singleton]; simp only [μ, cp, TropicalPolynomial.cayleyPoint_def,
        TropicalPolynomial.cayleyVec_natAdd]; norm_num
    · rw [Finset.sum_insert hd00, Finset.sum_insert hd02, Finset.sum_insert hd11,
        Finset.sum_singleton]; ext k; simp only [μ, cp, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        TropicalPolynomial.cayleyPoint_def, TropicalPolynomial.cayleyVec_def,
        runningExUniformWeights_def]
      fin_cases k <;> simp [Fin.append, Fin.addCases] <;> norm_num
  · rw [weightedFWSignomial_def, ← thm_cayley_trick_intrinsicInterior_iff f
      isWeightVector_runningExWeights ![1 / 2, -1, 0] ((1 / 3 : ℝ) • (1 : Fin 3 → ℝ)),
      TropicalPolynomial.mem_intrinsicInterior_dualCellPolytope_iff, hact_wt]
    have hd00 : cp 0 0 ∉ ({cp 1 1, cp 1 2} : Finset _) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨cayleyPoint_fin23_ne (Or.inl (by decide)), cayleyPoint_fin23_ne (Or.inl (by decide))⟩
    refine ⟨fun _ ↦ 1 / 3, fun _ _ ↦ by norm_num, ?_, ?_⟩
    · rw [Finset.sum_insert hd00, Finset.sum_insert hd11, Finset.sum_singleton]; norm_num
    · rw [Finset.sum_insert hd00, Finset.sum_insert hd11, Finset.sum_singleton]; ext k
      simp only [cp, Pi.add_apply, Pi.smul_apply, smul_eq_mul, TropicalPolynomial.cayleyPoint_def,
        TropicalPolynomial.cayleyVec_def, runningExWeights_def]
      fin_cases k <;> simp [Fin.append, Fin.addCases]; norm_num

/-- Tropical vanishing set $\mathrm{V}(f) \subseteq \mathbb{R}^n$ (`defn:tropical-vanishing`). -/
abbrev tropVanishingSet {n : ℕ} (f : TropicalPolynomial n) : Set (Fin n → ℝ) := f.hypersurface
lemma tropVanishingSet_def {n : ℕ} (f : TropicalPolynomial n) :
    tropVanishingSet f = f.hypersurface := by rfl

/-- Projected tropical vanishing set $\overline{\mathrm{V}}(f)$ in `TropProjTorus n`. -/
def projTropVanishingSet {n : ℕ} (f : TropicalPolynomial n) : Set (TropProjTorus n) :=
  toTropProjTorus n '' f.hypersurface
lemma projTropVanishingSet_def {n : ℕ} (f : TropicalPolynomial n) :
    projTropVanishingSet f = toTropProjTorus n '' f.hypersurface := by rfl
@[simp, grind =] lemma mem_projTropVanishingSet_iff {n : ℕ} {f : TropicalPolynomial n}
    {p : TropProjTorus n} :
    p ∈ projTropVanishingSet f ↔ ∃ x ∈ f.hypersurface, toTropProjTorus n x = p := Iff.rfl
theorem tropVanishingSet_rpow {n : ℕ} (f : TropicalPolynomial n) {w : ℝ} (hw : 0 < w) :
    tropVanishingSet (f.rpow w) = tropVanishingSet f := TropicalPolynomial.hypersurface_rpow f hw

/-- Tropical vanishing set of a positively weighted product (`prop:tropical-vanishing-product`). -/
theorem prop_tropical_vanishing_product {m n : ℕ} {f : Fin m → TropicalPolynomial n}
    (hf : ∀ i, (f i).support.Nonempty) {w : Fin m → ℝ} (hw : IsPosWeights w) :
    tropVanishingSet (TropicalPolynomial.weightedProd f w) = ⋃ i, tropVanishingSet (f i) :=
  TropicalPolynomial.hypersurface_weightedProd hf (isPosWeights_iff.mp hw)
theorem tropVanishingSet_weightedFWSignomial_eq {m n : ℕ} (hn : 0 < n) (V : Fin m → Fin n → ℝ)
    {w : Fin m → ℝ} (hw : IsPosWeights w) : tropVanishingSet (weightedFWSignomial V w) =
      tropVanishingSet (weightedFWSignomial V (fun _ ↦ 1)) := by
  have hf : ∀ i, (tropLinearForm (V i)).support.Nonempty :=
    fun i ↦ support_tropLinearForm_nonempty hn (V i)
  have hw1 : IsPosWeights (fun _ : Fin m ↦ (1 : ℝ)) := isPosWeights_iff.mpr fun _ ↦ zero_lt_one
  rw [weightedFWSignomial_def, weightedFWSignomial_def,
    prop_tropical_vanishing_product hf hw, prop_tropical_vanishing_product hf hw1]

/-- Active bipartite covector of `x` with respect to `V`. -/
noncomputable def activeCovector {m n : ℕ} (V : Fin m → Fin n → ℝ) (x : Fin n → ℝ) :
    Fin m → Finset (Fin n) :=
  fun i ↦ by classical exact Finset.univ.filter fun j ↦ ∀ k, x k - V i k ≤ x j - V i j
lemma activeCovector_def {m n : ℕ} (V : Fin m → Fin n → ℝ) (x : Fin n → ℝ) (i : Fin m) :
    activeCovector V x i =
      by classical exact Finset.univ.filter fun j ↦ ∀ k, x k - V i k ≤ x j - V i j := by rfl
@[simp, grind =] lemma mem_activeCovector_iff {m n : ℕ} {V : Fin m → Fin n → ℝ} {x : Fin n → ℝ}
    {i : Fin m} {j : Fin n} :
    j ∈ activeCovector V x i ↔ ∀ k, x k - V i k ≤ x j - V i j := by classical simp [activeCovector]
lemma activeCovector_nonempty {m n : ℕ} (hn : 0 < n) (V : Fin m → Fin n → ℝ) (x : Fin n → ℝ)
    (i : Fin m) : (activeCovector V x i).Nonempty :=
  let ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (fun j ↦ x j - V i j)
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  ⟨j, mem_activeCovector_iff.mpr fun k ↦ hj k (Finset.mem_univ k)⟩
theorem activeMonomials_tropLinearForm_eq_image_activeCovector {m n : ℕ} (V : Fin m → Fin n → ℝ)
    (x : Fin n → ℝ) (i : Fin m) : (tropLinearForm (V i)).activeMonomials x =
      (activeCovector V x i).image (fun j ↦ Pi.single j (1 : ℝ)) := by
  ext w; simp only [Finset.mem_image, mem_activeCovector_iff]
  refine ⟨fun hw ↦ ?_, fun ⟨j, hj, hw⟩ ↦
    hw ▸ (mem_activeMonomials_tropLinearForm_single_iff (V i) x j).mpr hj⟩
  obtain ⟨j, rfl⟩ := (mem_support_tropLinearForm_iff (V i) w).mp
    ((tropLinearForm (V i)).activeMonomials_subset_support x hw)
  exact ⟨j, (mem_activeMonomials_tropLinearForm_single_iff (V i) x j).mp hw, rfl⟩
theorem closedCell_weightedFWSignomial_eq_covectorCellVec {m n : ℕ} (hn : 0 < n)
    (V : Fin m → Fin n → ℝ) {w : Fin m → ℝ} (hw : IsPosWeights w) (x : Fin n → ℝ) :
    (weightedFWSignomial V w).closedCell ((weightedFWSignomial V w).activeMonomials x) =
      covectorCellVec V (activeCovector V x) := by
  rw [weightedFWSignomial_def, TropicalPolynomial.closedCell_activeMonomials_weightedProd
    (fun i ↦ support_tropLinearForm_nonempty hn (V i)) (isPosWeights_iff.mp hw) x,
    covectorCellVec_eq_intersectionCell]
  exact congrArg (TropicalPolynomial.intersectionCell _)
    (funext fun i ↦ activeMonomials_tropLinearForm_eq_image_activeCovector V x i)
private lemma activeCovector_eq_of_toTropProjTorus_eq {m n : ℕ} {V₁ V₂ : Fin m → Fin n → ℝ}
    (hV : ∀ i, toTropProjTorus n (V₁ i) = toTropProjTorus n (V₂ i)) (x : Fin n → ℝ) :
    activeCovector V₁ x = activeCovector V₂ x := by
  choose μ hμ using fun i ↦ toTropProjTorus_eq_iff.mp (hV i)
  have hrep : ∀ i j, V₁ i j = V₂ i j + μ i := fun i j ↦ by
    have hj := congrFun (hμ i) j
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] at hj; linarith
  ext i j; simp only [mem_activeCovector_iff, hrep]
  exact forall_congr' fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Covector decomposition $\mathrm{CD}(V)$ of `TropProjTorus n` induced by `V`. -/
def covectorDecomposition {m n : ℕ} (V : Fin m → TropProjTorus n) : Set (Set (TropProjTorus n)) :=
  {C | ∃ Vrep : Fin m → Fin n → ℝ, (∀ i, toTropProjTorus n (Vrep i) = V i) ∧
    ∃ x₀ : Fin n → ℝ, C = covectorCell V (activeCovector Vrep x₀)}
lemma covectorDecomposition_def {m n : ℕ} (V : Fin m → TropProjTorus n) : covectorDecomposition V =
    {C | ∃ Vrep : Fin m → Fin n → ℝ, (∀ i, toTropProjTorus n (Vrep i) = V i) ∧
      ∃ x₀ : Fin n → ℝ, C = covectorCell V (activeCovector Vrep x₀)} := by rfl
@[simp, grind =] lemma mem_covectorDecomposition_iff {m n : ℕ} {V : Fin m → TropProjTorus n}
    {C : Set (TropProjTorus n)} : C ∈ covectorDecomposition V ↔
      ∃ Vrep : Fin m → Fin n → ℝ, (∀ i, toTropProjTorus n (Vrep i) = V i) ∧
        ∃ x₀ : Fin n → ℝ, C = covectorCell V (activeCovector Vrep x₀) := Iff.rfl
theorem covectorDecomposition_eq_range {m n : ℕ} {V : Fin m → TropProjTorus n}
    {Vrep : Fin m → Fin n → ℝ} (hV : ∀ i, toTropProjTorus n (Vrep i) = V i) :
    covectorDecomposition V =
      Set.range (fun x₀ : Fin n → ℝ ↦ covectorCell V (activeCovector Vrep x₀)) := by
  ext C; simp only [mem_covectorDecomposition_iff, Set.mem_range]
  exact ⟨fun ⟨Vrep', hV', x₀, hC⟩ ↦ ⟨x₀, by
      rw [hC, activeCovector_eq_of_toTropProjTorus_eq (fun i ↦ (hV' i).trans (hV i).symm) x₀]⟩,
    fun ⟨x₀, hC⟩ ↦ ⟨Vrep, hV, x₀, hC.symm⟩⟩
theorem normalComplex_weightedFWSignomial_eq {m n : ℕ} (hn : 0 < n) (Vrep : Fin m → Fin n → ℝ)
    {w : Fin m → ℝ} (hw : IsPosWeights w) :
    normalComplex (weightedFWSignomial Vrep (fun _ ↦ 1)) =
      normalComplex (weightedFWSignomial Vrep w) := by
  have hw1 : IsPosWeights (fun _ : Fin m ↦ (1 : ℝ)) := isPosWeights_iff.mpr fun _ ↦ zero_lt_one
  rw [normalComplex_eq_range_closedCell_activeMonomials
      (support_weightedFWSignomial_nonempty hn Vrep (fun _ ↦ 1)),
    normalComplex_eq_range_closedCell_activeMonomials
      (support_weightedFWSignomial_nonempty hn Vrep w)]
  exact congrArg Set.range (funext fun x₀ ↦ by
    rw [closedCell_weightedFWSignomial_eq_covectorCellVec hn Vrep hw1 x₀,
      closedCell_weightedFWSignomial_eq_covectorCellVec hn Vrep hw x₀])

/-- Agreement of `covectorDecomposition V` with `projNormalComplex (weightedFWSignomial Vrep w)`
(`cor:normal-complex-fVw`). -/
theorem cor_normal_complex_fVw {m n : ℕ} (hn : 0 < n) {V : Fin m → TropProjTorus n}
    {Vrep : Fin m → Fin n → ℝ} (hV : ∀ i, toTropProjTorus n (Vrep i) = V i)
    {w : Fin m → ℝ} (hw : IsPosWeights w) :
    covectorDecomposition V = projNormalComplex (weightedFWSignomial Vrep w) := by
  rw [covectorDecomposition_eq_range hV, projNormalComplex_def,
    normalComplex_eq_range_closedCell_activeMonomials
      (support_weightedFWSignomial_nonempty hn Vrep w), ← Set.range_comp]
  exact congrArg Set.range (funext fun x₀ ↦ by
    rw [Function.comp_apply, closedCell_weightedFWSignomial_eq_covectorCellVec hn Vrep hw x₀,
      covectorCell_eq_image hV])

/-- Projected running-example data configuration in `TropProjTorus 3` (`ex:tconv`). -/
noncomputable def runningExTorus : Fin 2 → TropProjTorus 3 :=
  fun i ↦ toTropProjTorus 3 (runningExData i)
lemma runningExTorus_def : runningExTorus = fun i ↦ toTropProjTorus 3 (runningExData i) := by rfl
@[simp, grind =] lemma runningExTorus_apply (i : Fin 2) :
    runningExTorus i = toTropProjTorus 3 (runningExData i) := by rfl

/-- Sample points realizing the five covector cells of `minTropConv runningExTorus`. -/
noncomputable def runningExSamplePts : Fin 5 → Fin 3 → ℝ :=
  ![![0, 0, 0], ![0, -1, 0], ![1, -1, 0], ![0, -(1 / 2), 0], ![1 / 2, -1, 0]]
/-- The five covector cells of `minTropConv runningExTorus` (`ex:tconv`). -/
noncomputable def runningExCovectorCells (k : Fin 5) : Set (TropProjTorus 3) :=
  covectorCell runningExTorus (activeCovector runningExData (runningExSamplePts k))
lemma runningExCovectorCells_def (k : Fin 5) : runningExCovectorCells k =
    covectorCell runningExTorus (activeCovector runningExData (runningExSamplePts k)) := by rfl
private def runningExCovectors : Fin 5 → Fin 2 → Finset (Fin 3)
  | 0, 0 => {0, 1, 2} | 0, 1 => {1}       | 1, 0 => {0, 2} | 1, 1 => {1, 2}
  | 2, 0 => {0}       | 2, 1 => {0, 1, 2} | 3, 0 => {0, 2} | 3, 1 => {1}
  | 4, 0 => {0}       | 4, 1 => {1, 2}
private lemma activeCovector_runningExSamplePts_eq (k : Fin 5) :
    activeCovector runningExData (runningExSamplePts k) = runningExCovectors k := by
  ext i j; rw [mem_activeCovector_iff, forall_fin3]
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [runningExSamplePts, runningExCovectors, runningExData_def] <;> norm_num
private noncomputable abbrev sampleCellVec (k : Fin 5) : Set (Fin 3 → ℝ) :=
  covectorCellVec runningExData (activeCovector runningExData (runningExSamplePts k))
private lemma mem_covectorCellVec_sample_iff :
    (∀ x, x ∈ sampleCellVec 0 ↔ x 0 = x 2 ∧ x 1 = x 2) ∧
    (∀ x, x ∈ sampleCellVec 1 ↔ x 0 = x 2 ∧ x 1 = x 2 - 1) ∧
    (∀ x, x ∈ sampleCellVec 2 ↔ x 0 = x 2 + 1 ∧ x 1 = x 2 - 1) ∧
    (∀ x, x ∈ sampleCellVec 3 ↔ x 0 = x 2 ∧ x 2 - 1 ≤ x 1 ∧ x 1 ≤ x 2) ∧
    (∀ x, x ∈ sampleCellVec 4 ↔ x 1 = x 2 - 1 ∧ x 2 ≤ x 0 ∧ x 0 ≤ x 2 + 1) := by
  simp only [sampleCellVec, activeCovector_runningExSamplePts_eq, mem_covectorCellVec_iff,
    Fin.forall_fin_two, runningExCovectors, Finset.mem_insert, Finset.mem_singleton, forall_fin3]
  rw [runningExData_def]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; norm_num
  refine ⟨fun x ↦ ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun ⟨h0, h1⟩ ↦ ?_⟩,
    fun x ↦ ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun ⟨h0, h1⟩ ↦ ?_⟩,
    fun x ↦ ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun ⟨h0, h1⟩ ↦ ?_⟩,
    fun x ↦ ⟨fun h ↦ ⟨by linarith, by linarith, by linarith⟩, fun ⟨h0, hlo, hhi⟩ ↦ ?_⟩,
    fun x ↦ ⟨fun h ↦ ⟨by linarith, by linarith, by linarith⟩, fun ⟨h1, hlo, hhi⟩ ↦ ?_⟩⟩
  all_goals (repeat' constructor) <;> linarith
private lemma singleton_cell_helper {B : Fin 2 → Finset (Fin 3)} (a b : ℝ)
    (hB : ∀ x, x ∈ covectorCellVec runningExData B ↔ x 0 = x 2 + a ∧ x 1 = x 2 + b) :
    covectorCell runningExTorus B = {toTropProjTorus 3 ![a, b, 0]} := by
  have hlift : ∀ i, toTropProjTorus 3 (runningExData i) = runningExTorus i := fun _ ↦ rfl
  ext p; obtain ⟨x, rfl⟩ := toTropProjTorus_surjective 3 p; rw [Set.mem_singleton_iff]
  rw [toTropProjTorus_mem_covectorCell_iff hlift, hB, toTropProjTorus_eq_iff]
  refine ⟨fun ⟨h0, h1⟩ ↦ ⟨x 2, funext fun j ↦ by fin_cases j <;> simp [h0, h1]⟩, fun ⟨c, hc⟩ ↦ ?_⟩
  have h0 := congrFun hc 0; have h1 := congrFun hc 1; have h2 := congrFun hc 2
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1 h2
  change x 2 - 0 = c at h2; exact ⟨by linarith, by linarith⟩
private lemma mem_segment_toTropProjTorus3_iff {u v x : Fin 3 → ℝ} (hu : u 2 = 0) (hv : v 2 = 0) :
    toTropProjTorus 3 x ∈ segment ℝ (toTropProjTorus 3 u) (toTropProjTorus 3 v) ↔
      ∃ t ∈ Set.Icc (0 : ℝ) 1,
        x 0 - x 2 = (1 - t) * u 0 + t * v 0 ∧ x 1 - x 2 = (1 - t) * u 1 + t * v 1 := by
  rw [segment_eq_image]; simp only [Set.mem_image, Set.mem_Icc]
  refine ⟨fun ⟨t, ht, hpt⟩ ↦ ⟨t, ht, ?_⟩, fun ⟨t, ht, e0, e1⟩ ↦ ⟨t, ht, ?_⟩⟩
  · rw [← map_smul, ← map_smul, ← map_add, toTropProjTorus_eq_iff] at hpt; obtain ⟨c, hc⟩ := hpt
    have h0 := congrFun hc 0; have h1 := congrFun hc 1; have h2 := congrFun hc 2
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
      hu, hv, mul_zero, add_zero] at h0 h1 h2; exact ⟨by linarith, by linarith⟩
  · rw [← map_smul, ← map_smul, ← map_add, toTropProjTorus_eq_iff]
    exact ⟨-(x 2), funext fun j ↦ by fin_cases j <;> simp [hu, hv] <;> linarith⟩

/-- Explicit singleton and segment formulas for the five covector cells (`ex:tconv`). -/
theorem runningExCovectorCells_eq :
    runningExCovectorCells 0 = {toTropProjTorus 3 ![0, 0, 0]} ∧
    runningExCovectorCells 1 = {toTropProjTorus 3 ![0, -1, 0]} ∧
    runningExCovectorCells 2 = {toTropProjTorus 3 ![1, -1, 0]} ∧
    runningExCovectorCells 3 =
      segment ℝ (toTropProjTorus 3 ![0, 0, 0]) (toTropProjTorus 3 ![0, -1, 0]) ∧
    runningExCovectorCells 4 =
      segment ℝ (toTropProjTorus 3 ![0, -1, 0]) (toTropProjTorus 3 ![1, -1, 0]) := by
  obtain ⟨hs0, hs1, hs2, hs3, hs4⟩ := mem_covectorCellVec_sample_iff
  have hlift : ∀ i, toTropProjTorus 3 (runningExData i) = runningExTorus i := fun _ ↦ rfl
  refine ⟨singleton_cell_helper 0 0 fun x ↦ by simp [hs0 x],
    singleton_cell_helper 0 (-1) fun x ↦ by rw [hs1 x]; ring_nf,
    singleton_cell_helper 1 (-1) fun x ↦ by rw [hs2 x]; ring_nf, ?_, ?_⟩
  · ext p; obtain ⟨x, rfl⟩ := toTropProjTorus_surjective 3 p
    rw [runningExCovectorCells_def, toTropProjTorus_mem_covectorCell_iff hlift, hs3,
      mem_segment_toTropProjTorus3_iff rfl rfl]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨fun ⟨h0, hlo, hhi⟩ ↦ ⟨x 2 - x 1, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩,
      fun ⟨t, ht, e0, e1⟩ ↦ ⟨by linarith, by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩⟩
  · ext p; obtain ⟨x, rfl⟩ := toTropProjTorus_surjective 3 p
    rw [runningExCovectorCells_def, toTropProjTorus_mem_covectorCell_iff hlift, hs4,
      mem_segment_toTropProjTorus3_iff rfl rfl]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨fun ⟨h1, hlo, hhi⟩ ↦ ⟨x 0 - x 2, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩,
      fun ⟨t, ht, e0, e1⟩ ↦ ⟨by linarith, by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩⟩
private lemma toTropProjTorus3_ne {u v : Fin 3 → ℝ} (hne : u 0 - v 0 ≠ u 1 - v 1) :
    toTropProjTorus 3 u ≠ toTropProjTorus 3 v := fun h ↦ by
  obtain ⟨c, hc⟩ := toTropProjTorus_eq_iff.mp h; have h0 := congrFun hc 0; have h1 := congrFun hc 1
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] at h0 h1
  exact hne (by linarith)

/-- Tropical line-segment covector decomposition (`ex:tconv`, `fig:tconv-ex`). -/
theorem ex_tconv :
    (∀ k : Fin 5, runningExCovectorCells k ∈ covectorDecomposition runningExTorus) ∧
    Function.Injective runningExCovectorCells ∧
    (runningExCovectorCells 0).Subsingleton ∧ (runningExCovectorCells 1).Subsingleton ∧
    (runningExCovectorCells 2).Subsingleton ∧ ¬ (runningExCovectorCells 3).Subsingleton ∧
    ¬ (runningExCovectorCells 4).Subsingleton ∧
    (⋃ k : Fin 5, runningExCovectorCells k) = minTropConv runningExTorus := by
  obtain ⟨_, _, _, hs3, hs4⟩ := mem_covectorCellVec_sample_iff
  obtain ⟨hC0, hC1, hC2, hC3, hC4⟩ := runningExCovectorCells_eq
  have hlift : ∀ i, toTropProjTorus 3 (runningExData i) = runningExTorus i := fun _ ↦ rfl
  let p0 := toTropProjTorus 3 ![0, 0, 0]; let p1 := toTropProjTorus 3 ![0, -1, 0]
  let p2 := toTropProjTorus 3 ![1, -1, 0]
  have hp01 : p0 ≠ p1 := toTropProjTorus3_ne (by norm_num)
  have hp02 : p0 ≠ p2 := toTropProjTorus3_ne (by norm_num)
  have hp12 : p1 ≠ p2 := toTropProjTorus3_ne (by norm_num)
  have hp2_3 : p2 ∉ runningExCovectorCells 3 := by
    rw [runningExCovectorCells_def, toTropProjTorus_mem_covectorCell_iff hlift, hs3]; norm_num
  have hp0_4 : p0 ∉ runningExCovectorCells 4 := by
    rw [runningExCovectorCells_def, toTropProjTorus_mem_covectorCell_iff hlift, hs4]; norm_num
  have h03 : p0 ∈ runningExCovectorCells 3 := hC3 ▸ left_mem_segment ℝ _ _
  have h13 : p1 ∈ runningExCovectorCells 3 := hC3 ▸ right_mem_segment ℝ _ _
  have h14 : p1 ∈ runningExCovectorCells 4 := hC4 ▸ left_mem_segment ℝ _ _
  have h24 : p2 ∈ runningExCovectorCells 4 := hC4 ▸ right_mem_segment ℝ _ _
  refine ⟨fun k ↦ ⟨runningExData, hlift, runningExSamplePts k, rfl⟩, ?_,
    hC0 ▸ Set.subsingleton_singleton, hC1 ▸ Set.subsingleton_singleton,
    hC2 ▸ Set.subsingleton_singleton, fun hs ↦ hp01 (hs h03 h13), fun hs ↦ hp12 (hs h14 h24), ?_⟩
  · intro a b hab; have hs := congrArg (fun S ↦ (p0 ∈ S, p1 ∈ S, p2 ∈ S)) hab
    fin_cases a <;> fin_cases b <;> dsimp only at hs ⊢ <;>
      simp [hC0, hC1, hC2, p0, p1, p2, hp01, hp01.symm, hp02, hp02.symm, hp12, hp12.symm,
        hp2_3, hp0_4, h03, h13, h14, h24] at hs ⊢
  · ext p; obtain ⟨x, rfl⟩ := toTropProjTorus_surjective 3 p
    rw [Set.mem_iUnion, toTropProjTorus_mem_minTropConv_iff hlift,
      mem_minTropConvVec_iff (by decide : 0 < 2) (by decide : 0 < 3)]
    refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun hcov ↦ ?_⟩
    · have hk34 : toTropProjTorus 3 x ∈ runningExCovectorCells 3 ∨
          toTropProjTorus 3 x ∈ runningExCovectorCells 4 := by
        have s0 : runningExCovectorCells 0 ⊆ runningExCovectorCells 3 :=
          hC0.symm ▸ Set.singleton_subset_iff.mpr h03
        have s1 : runningExCovectorCells 1 ⊆ runningExCovectorCells 3 :=
          hC1.symm ▸ Set.singleton_subset_iff.mpr h13
        have s2 : runningExCovectorCells 2 ⊆ runningExCovectorCells 4 :=
          hC2.symm ▸ Set.singleton_subset_iff.mpr h24
        fin_cases k
        exacts [Or.inl (s0 hk), Or.inl (s1 hk), Or.inr (s2 hk), Or.inl hk, Or.inr hk]
      rcases hk34 with hk3 | hk4
      · rw [runningExCovectorCells_def, toTropProjTorus_mem_covectorCell_iff hlift, hs3] at hk3
        intro j; refine ⟨![0, 1, 0] j, fun l ↦ ?_⟩; fin_cases j <;> fin_cases l <;>
          norm_num [runningExData_def] <;> linarith [hk3.1, hk3.2.1, hk3.2.2]
      · rw [runningExCovectorCells_def, toTropProjTorus_mem_covectorCell_iff hlift, hs4] at hk4
        intro j; refine ⟨![0, 1, 1] j, fun l ↦ ?_⟩; fin_cases j <;> fin_cases l <;>
          norm_num [runningExData_def] <;> linarith [hk4.1, hk4.2.1, hk4.2.2]
    · have hx0 : x 2 ≤ x 0 := by
        obtain ⟨i, hi⟩ := hcov 0; have h2 := hi 2
        fin_cases i <;> norm_num [runningExData_def] at h2 <;> linarith
      have hx1 : x 2 ≤ x 1 + 1 := by
        obtain ⟨i, hi⟩ := hcov 1; have h2 := hi 2
        fin_cases i <;> norm_num [runningExData_def] at h2 <;> linarith
      obtain ⟨i2, hi2⟩ := hcov 2; have h0 := hi2 0; have h1 := hi2 1
      fin_cases i2 <;> norm_num [runningExData_def] at h0 h1
      · refine ⟨3, ?_⟩; rw [runningExCovectorCells_def, toTropProjTorus_mem_covectorCell_iff hlift]
        exact (hs3 x).mpr ⟨by linarith, by linarith, by linarith⟩
      · refine ⟨4, ?_⟩; rw [runningExCovectorCells_def, toTropProjTorus_mem_covectorCell_iff hlift]
        exact (hs4 x).mpr ⟨by linarith, by linarith, by linarith⟩

end Papers.arxiv_2310_07732
