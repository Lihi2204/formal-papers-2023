module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioannis Kordonis, Petros Maragos,
   "Revisiting Tropical Polynomial Division: Theory, Algorithms and Application to Neural
   Networks", arXiv:2306.15157 (v1), https://arxiv.org/abs/2306.15157v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.PolyhedronResolution
public import Papers.arxiv_2306_15157.Defs

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Existence, Uniqueness, and Exact Polyhedral Algorithm for Tropical Polynomial Division

Polyhedral cell partition and epigraph decomposition for tropical polynomial differences,
closed-convex-hull characterization of the Legendre–Fenchel biconjugate epigraph, the exact
polyhedral division algorithm, existence and uniqueness of tropical quotient–remainder pairs,
and worked one- and two-dimensional examples (`arXiv:2306.15157v1`), verified under standard Lean
axioms.

## Main declarations

* **Cells and epigraph decomposition**: `linearityCell`, `isConvexPolyhedron_linearityCell`,
  `iUnion_linearityCell_eq_univ`, `polyDiffReal_eq_on_linearityCell`, `epigraphCell`,
  `isConvexPolyhedron_epigraphCell`, `epigraph_polyDiff_eq_biUnion_epigraphCell`.
* **Biconjugate epigraph**: `epigraph_convexBiconj_polyDiff_eq_closure_convexHull`,
  `isConvexPolyhedron_epigraph_convexBiconj_polyDiff`,
  `vPolyhedron_biUnion_eq_epigraph_convexBiconj`.
* **Exact polyhedral algorithm**: `epigraphHRepSet`, `exactQuotientOfHRep`,
  `pos_vertical_of_epigraphHRep`, `activeRemainderIndices`, `remainderFromIndices`,
  `exactAlgOutput`, `alg_prop_of_representations`, `exactAlgOutput_spec`.
* **Canonical division operators**: `quotientPoly`, `remainderPoly`, `quotientPoly_isQuotient`,
  `remainderPoly_isRemainder`, `isDivisionPair_quotientPoly_remainderPoly`, `exists_divisionPair`,
  `quotientPoly_evalEReal_eq_convexBiconj`, `divisionPair_unique`.
* **Worked examples**: `ex1_p`, `ex1_d`, `ex1_q`, `ex1_r`, `ex1_isQuotient`, `ex1_isRemainder`,
  `ex1_printed_first_term_not_le`, `ex2_p`, `ex2_d`, `ex2_q`, `ex2_sum`, `ex2_isQuotient`,
  `ex2_isRemainder`, `ex2_add_eval_eq`.

## Source correspondence and errata

* Section III: Proposition 2 (`\label{ExistProp}`, Appendix
  `\label{Proof1}`) and Example 1.
* Section IV: $P_{i,j}$, $E_{i,j}$, Algorithm 1, Proposition 5 (`\label{Alg_prop}`, Appendix
  `\label{Proof4}`),
  and Example 2.
* Erratum in Example 1 (`TropicalDivisionArxiv.tex:241`): inline display prints $-3x + 1$ for the
  first piece of $q(x)$, whereas `L235` and Figure 2 (`trop_1d_example1.pdf`) use $-3x - 1$;
  `ex1_printed_first_term_not_le` verifies $-3x + 1$ violates $q(-1) + d(-1) \le p(-1)$.
-/

public section

namespace Papers.arxiv_2306_15157

/-! ### 1. Linearity Cells $P_{i,j}$ and Epigraph Cells $E_{i,j}$ -/

private noncomputable def dotContinuousAffineMap {n : ℕ} (a : Fin n → ℝ) (c : ℝ) :
    (Fin n → ℝ) →ᴬ[ℝ] ℝ :=
  (((dotPairing n).flip a).toContinuousLinearMap).toContinuousAffineMap +
    ContinuousAffineMap.const ℝ (Fin n → ℝ) c

private lemma dotContinuousAffineMap_apply {n : ℕ} (a : Fin n → ℝ) (c : ℝ) (x : Fin n → ℝ) :
    dotContinuousAffineMap a c x = dotProduct a x + c := by simp [dotContinuousAffineMap]

private noncomputable def prodDotContinuousAffineMap {n : ℕ} (a : Fin n → ℝ) (az c : ℝ) :
    ((Fin n → ℝ) × ℝ) →ᴬ[ℝ] ℝ :=
  (((((dotPairing n).flip a).comp (LinearMap.fst ℝ (Fin n → ℝ) ℝ) +
    az • LinearMap.snd ℝ (Fin n → ℝ) ℝ).toContinuousLinearMap)).toContinuousAffineMap +
    ContinuousAffineMap.const ℝ ((Fin n → ℝ) × ℝ) c

private lemma decompose_prod_linear {n : ℕ} (ℓ : ((Fin n → ℝ) × ℝ) →ₗ[ℝ] ℝ) :
    ∃ (cx : Fin n → ℝ) (cz : ℝ), ∀ qz, ℓ qz = dotProduct cx qz.1 + cz * qz.2 := by
  refine ⟨fun k ↦ ℓ (Pi.single k 1, 0), ℓ (0, 1), fun ⟨x, z⟩ ↦ ?_⟩; dsimp only
  have hx : x = ∑ k : Fin n, x k • Pi.single k (1 : ℝ) := by ext j; simp [Pi.single_apply]
  have hd : ((x, z) : (Fin n → ℝ) × ℝ) =
      LinearMap.inl ℝ (Fin n → ℝ) ℝ x + z • ((0 : Fin n → ℝ), (1 : ℝ)) := by ext j <;> simp
  rw [hd, map_add, map_smul, smul_eq_mul, mul_comm z]; congr 1; conv_lhs => rw [hx]
  rw [map_sum, map_sum]; simp only [dotProduct]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [LinearMap.map_smul, LinearMap.inl_apply, map_smul, smul_eq_mul, mul_comm]

/-- Polyhedral cell `P_{i,j} ⊆ ℝ^n` where term `i` attains `p` and term `j` attains `d`. -/
def linearityCell {n : ℕ} (p d : TropPoly n) (i : Fin p.numTerms) (j : Fin d.numTerms) :
    Set (Fin n → ℝ) :=
  {x | (∀ i', dotProduct (p.slope i') x + p.intercept i' ≤
        dotProduct (p.slope i) x + p.intercept i) ∧
      (∀ j', dotProduct (d.slope j') x + d.intercept j' ≤
        dotProduct (d.slope j) x + d.intercept j)}

theorem linearityCell_def {n : ℕ} (p d : TropPoly n) (i : Fin p.numTerms) (j : Fin d.numTerms) :
    linearityCell p d i j = {x |
      (∀ i', dotProduct (p.slope i') x + p.intercept i' ≤
        dotProduct (p.slope i) x + p.intercept i) ∧
      (∀ j', dotProduct (d.slope j') x + d.intercept j' ≤
        dotProduct (d.slope j) x + d.intercept j)} := (rfl)

@[simp] theorem mem_linearityCell_iff {n : ℕ} {p d : TropPoly n} {i : Fin p.numTerms}
    {j : Fin d.numTerms} {x : Fin n → ℝ} :
    x ∈ linearityCell p d i j ↔
      (∀ i', dotProduct (p.slope i') x + p.intercept i' ≤
        dotProduct (p.slope i) x + p.intercept i) ∧
      (∀ j', dotProduct (d.slope j') x + d.intercept j' ≤
        dotProduct (d.slope j) x + d.intercept j) := (Iff.rfl)

theorem isConvexPolyhedron_linearityCell {n : ℕ} (p d : TropPoly n) (i : Fin p.numTerms)
    (j : Fin d.numTerms) : TauCeti.IsConvexPolyhedron (linearityCell p d i j) := by
  let g : Fin p.numTerms ⊕ Fin d.numTerms → ((Fin n → ℝ) →ᴬ[ℝ] ℝ) := Sum.elim
    (fun i' ↦ dotContinuousAffineMap (p.slope i' - p.slope i) (p.intercept i' - p.intercept i))
    (fun j' ↦ dotContinuousAffineMap (d.slope j' - d.slope j) (d.intercept j' - d.intercept j))
  have heq : linearityCell p d i j = {x | ∀ k, g k x ≤ 0} := by
    ext x; simp only [mem_linearityCell_iff, Set.mem_ofPred_eq, Sum.forall, g, Sum.elim_inl,
      Sum.elim_inr, dotContinuousAffineMap_apply, sub_dotProduct]
    exact and_congr (forall_congr' fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩)
      (forall_congr' fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩)
  exact heq ▸ TauCeti.isConvexPolyhedron_setOf_forall g

theorem convex_linearityCell {n : ℕ} (p d : TropPoly n) (i : Fin p.numTerms)
    (j : Fin d.numTerms) : Convex ℝ (linearityCell p d i j) :=
  (isConvexPolyhedron_linearityCell p d i j).convex

theorem isClosed_linearityCell {n : ℕ} (p d : TropPoly n) (i : Fin p.numTerms)
    (j : Fin d.numTerms) : IsClosed (linearityCell p d i j) :=
  (isConvexPolyhedron_linearityCell p d i j).isClosed

theorem evalReal_eq_on_linearityCell_left {n : ℕ} {p d : TropPoly n} (hp : 0 < p.numTerms)
    {i : Fin p.numTerms} {j : Fin d.numTerms} {x : Fin n → ℝ} (hx : x ∈ linearityCell p d i j) :
    p.evalReal hp x = dotProduct (p.slope i) x + p.intercept i :=
  le_antisymm (by rw [TropPoly.evalReal_def]; exact Finset.sup'_le _ _ fun i' _ ↦ hx.1 i')
    (p.term_le_evalReal hp i x)

theorem evalReal_eq_on_linearityCell_right {n : ℕ} {p d : TropPoly n} (hd : 0 < d.numTerms)
    {i : Fin p.numTerms} {j : Fin d.numTerms} {x : Fin n → ℝ} (hx : x ∈ linearityCell p d i j) :
    d.evalReal hd x = dotProduct (d.slope j) x + d.intercept j :=
  le_antisymm (by rw [TropPoly.evalReal_def]; exact Finset.sup'_le _ _ fun j' _ ↦ hx.2 j')
    (d.term_le_evalReal hd j x)

theorem polyDiffReal_eq_on_linearityCell {n : ℕ} {p d : TropPoly n} (hp : 0 < p.numTerms)
    (hd : 0 < d.numTerms) {i : Fin p.numTerms} {j : Fin d.numTerms} {x : Fin n → ℝ}
    (hx : x ∈ linearityCell p d i j) : polyDiffReal p d hp hd x =
      dotProduct (p.slope i - d.slope j) x + (p.intercept i - d.intercept j) := by
  rw [polyDiffReal_def, evalReal_eq_on_linearityCell_left hp hx,
    evalReal_eq_on_linearityCell_right hd hx, sub_dotProduct]; ring

theorem exists_mem_linearityCell {n : ℕ} {p d : TropPoly n} (hp : 0 < p.numTerms)
    (hd : 0 < d.numTerms) (x : Fin n → ℝ) :
    ∃ (i : Fin p.numTerms) (j : Fin d.numTerms), x ∈ linearityCell p d i j :=
  let ⟨i, hi⟩ := p.exists_term_eq_evalReal hp x; let ⟨j, hj⟩ := d.exists_term_eq_evalReal hd x
  ⟨i, j, fun i' ↦ hi.symm ▸ p.term_le_evalReal hp i' x,
    fun j' ↦ hj.symm ▸ d.term_le_evalReal hd j' x⟩

theorem iUnion_linearityCell_eq_univ {n : ℕ} {p d : TropPoly n} (hp : 0 < p.numTerms)
    (hd : 0 < d.numTerms) :
    (⋃ (i : Fin p.numTerms) (j : Fin d.numTerms), linearityCell p d i j) = Set.univ := by
  ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  exact exists_mem_linearityCell hp hd x

/-- Epigraph polyhedron `E_{i,j} ⊆ ℝ^n × ℝ` of `p - d` over `linearityCell p d i j`. -/
def epigraphCell {n : ℕ} (p d : TropPoly n) (i : Fin p.numTerms) (j : Fin d.numTerms) :
    Set ((Fin n → ℝ) × ℝ) :=
  {qz | qz.1 ∈ linearityCell p d i j ∧
    dotProduct (p.slope i - d.slope j) qz.1 + (p.intercept i - d.intercept j) ≤ qz.2}

theorem epigraphCell_def {n : ℕ} (p d : TropPoly n) (i : Fin p.numTerms) (j : Fin d.numTerms) :
    epigraphCell p d i j = {qz | qz.1 ∈ linearityCell p d i j ∧
      dotProduct (p.slope i - d.slope j) qz.1 + (p.intercept i - d.intercept j) ≤ qz.2} := (rfl)

@[simp] theorem mem_epigraphCell_iff {n : ℕ} {p d : TropPoly n} {i : Fin p.numTerms}
    {j : Fin d.numTerms} {qz : (Fin n → ℝ) × ℝ} : qz ∈ epigraphCell p d i j ↔
      qz.1 ∈ linearityCell p d i j ∧
      dotProduct (p.slope i - d.slope j) qz.1 + (p.intercept i - d.intercept j) ≤ qz.2 :=
  (Iff.rfl)

theorem isConvexPolyhedron_epigraphCell {n : ℕ} (p d : TropPoly n) (i : Fin p.numTerms)
    (j : Fin d.numTerms) : TauCeti.IsConvexPolyhedron (epigraphCell p d i j) := by
  let π₁ : ((Fin n → ℝ) × ℝ) →ᴬ[ℝ] (Fin n → ℝ) :=
    (ContinuousLinearMap.fst ℝ (Fin n → ℝ) ℝ).toContinuousAffineMap
  let g := prodDotContinuousAffineMap (p.slope i - d.slope j) (-1) (p.intercept i - d.intercept j)
  have heq : epigraphCell p d i j = (π₁ ⁻¹' linearityCell p d i j) ∩ {qz | g qz ≤ 0} := by
    ext qz; have hπ : π₁ qz = qz.1 := rfl
    have hg : g qz = dotProduct (p.slope i - d.slope j) qz.1 + (-1) * qz.2 +
        (p.intercept i - d.intercept j) := by simp [g, prodDotContinuousAffineMap]
    simp only [mem_epigraphCell_iff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq,
      hπ, hg]
    exact and_congr_right fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  exact heq ▸ ((isConvexPolyhedron_linearityCell p d i j).preimage π₁).inter
    (TauCeti.isConvexPolyhedron_setOf_le g)

@[simp] theorem epigraphCell_nonempty_iff_linearityCell_nonempty {n : ℕ} {p d : TropPoly n}
    {i : Fin p.numTerms} {j : Fin d.numTerms} :
    (epigraphCell p d i j).Nonempty ↔ (linearityCell p d i j).Nonempty :=
  ⟨fun ⟨qz, hqz⟩ ↦ ⟨qz.1, hqz.1⟩, fun ⟨x, hx⟩ ↦
    ⟨(x, dotProduct (p.slope i - d.slope j) x + (p.intercept i - d.intercept j)), hx, le_rfl⟩⟩

theorem epigraph_polyDiff_of_numTerms_zero {n : ℕ} {p d : TropPoly n} (hp : p.numTerms = 0)
    (hd : 0 < d.numTerms) : Convex.epigraph (polyDiff p d hd) = Set.univ := by
  ext ⟨x, z⟩; simp [Convex.mem_epigraph_iff, polyDiff_def, TropPoly.evalEReal_eq_bot_iff.mpr hp]

theorem epigraph_polyDiff_eq_biUnion_epigraphCell {n : ℕ} {p d : TropPoly n}
    (hp : 0 < p.numTerms) (hd : 0 < d.numTerms) :
    Convex.epigraph (polyDiff p d hd) =
      ⋃ (i : Fin p.numTerms) (j : Fin d.numTerms), epigraphCell p d i j := by
  ext ⟨x, z⟩
  simp only [Convex.mem_epigraph_iff, ← coe_polyDiffReal p d hp hd x, EReal.coe_le_coe_iff,
    Set.mem_iUnion, mem_epigraphCell_iff]
  exact ⟨fun hz ↦ let ⟨i, j, hx⟩ := exists_mem_linearityCell hp hd x
      ⟨i, j, hx, (polyDiffReal_eq_on_linearityCell hp hd hx).symm.trans_le hz⟩,
    fun ⟨i, j, hx, hz⟩ ↦ (polyDiffReal_eq_on_linearityCell hp hd hx).trans_le hz⟩

/-! ### 2. Biconjugate Epigraph as Closed Convex Hull and Polyhedrality -/

private lemma isClosed_epigraph_convexBiconj {n : ℕ} (f : (Fin n → ℝ) → EReal) :
    IsClosed (Convex.epigraph (convexBiconj f)) := by
  rw [Convex.epigraph_def]
  refine (LowerSemicontinuous.isClosed_epigraph ?_).preimage
    (continuous_fst.prodMk (continuous_coe_real_ereal.comp continuous_snd))
  rw [convexBiconj_def]
  exact TauCeti.lowerSemicontinuous_fenchelConjugate (dotPairing n).flip
    (fun a ↦ ((dotPairing n).flip a).continuous_of_finiteDimensional) _

private lemma pos_of_upward_ray {n : ℕ} {g : (Fin n → ℝ) → ℝ} {cx : Fin n → ℝ} {cz b : ℝ}
    (hray : ∀ x t, 0 ≤ t → b ≤ dotProduct cx x + cz * (g x + t))
    (hviol : ∃ qz : (Fin n → ℝ) × ℝ, ¬ (b ≤ dotProduct cx qz.1 + cz * qz.2)) : 0 < cz := by
  refine lt_of_le_of_ne ?_ fun h0 ↦
    let ⟨⟨x₀, _⟩, hn⟩ := hviol; hn (by simpa [← h0] using hray x₀ 0 le_rfl)
  by_contra hneg; push Not at hneg
  let t := (|cz * g 0 - b| + 1) / (-cz)
  have h := hray 0 t (div_nonneg (by positivity) (by linarith))
  rw [dotProduct_zero, zero_add, mul_add] at h
  have h1 : (-cz) * t = |cz * g 0 - b| + 1 := mul_div_cancel₀ _ (by linarith)
  linarith [le_abs_self (cz * g 0 - b)]

theorem convexBiconj_polyDiff_of_numTerms_zero {n : ℕ} {p d : TropPoly n} (hp : p.numTerms = 0)
    (hd : 0 < d.numTerms) (x : Fin n → ℝ) : convexBiconj (polyDiff p d hd) x = ⊥ := by
  have hf : polyDiff p d hd = (⊥ : (Fin n → ℝ) → EReal) := by
    ext y; rw [polyDiff_def, TropPoly.evalEReal_eq_bot_iff.mpr hp]; rfl
  have hconj : TauCeti.fenchelConjugate (dotPairing n) (⊥ : (Fin n → ℝ) → EReal) = ⊤ := by
    ext a; exact TauCeti.fenchelConjugate_bot (dotPairing n) a
  rw [hf, convexBiconj_def, convexConj_def, hconj]
  exact TauCeti.fenchelConjugate_top (dotPairing n).flip x

theorem epigraph_convexBiconj_polyDiff_eq_closure_convexHull {n : ℕ} (p d : TropPoly n)
    (hd : 0 < d.numTerms) : Convex.epigraph (convexBiconj (polyDiff p d hd)) =
      closure (convexHull ℝ (Convex.epigraph (polyDiff p d hd))) := by
  rcases eq_or_ne p.numTerms 0 with hp0 | hp_ne
  · rw [epigraph_polyDiff_of_numTerms_zero hp0 hd, convexHull_univ, closure_univ]
    ext ⟨x, z⟩; simp [convexBiconj_polyDiff_of_numTerms_zero hp0 hd x]
  · have hp : 0 < p.numTerms := Nat.pos_of_ne_zero hp_ne
    let f := polyDiff p d hd; let K := closure (convexHull ℝ (Convex.epigraph f))
    change Convex.epigraph (convexBiconj f) = K
    refine Set.Subset.antisymm (fun ⟨x₀, z₀⟩ hmem ↦ ?_)
      (closure_minimal (convexHull_min (fun qz hqz ↦ (convexBiconj_le f qz.1).trans hqz)
        (convex_epigraph_convexBiconj f)) (isClosed_epigraph_convexBiconj f))
    by_contra hnotK
    obtain ⟨L, u, hx₀L, hLK⟩ :=
      geometric_hahn_banach_point_closed (convex_convexHull ℝ _).closure isClosed_closure hnotK
    obtain ⟨cx, cz, hL⟩ := decompose_prod_linear L.toLinearMap
    have hepi : ∀ x t, 0 ≤ t → (x, polyDiffReal p d hp hd x + t) ∈ K := fun x t ht ↦
      subset_closure (subset_convexHull ℝ _ (by
        rw [Convex.mem_epigraph_iff]; dsimp only [f]
        rw [← coe_polyDiffReal p d hp hd x, EReal.coe_le_coe_iff]; linarith))
    have hcz : 0 < cz := pos_of_upward_ray
      (fun x t ht ↦ (hL (_, _) ▸ (hLK _ (hepi x t ht)).le))
      ⟨(x₀, z₀), not_le_of_gt (hL (x₀, z₀) ▸ hx₀L)⟩
    let a : Fin n → ℝ := -cz⁻¹ • cx; let b : ℝ := u / cz
    have hab : ∀ x, dotProduct a x + b = (u - dotProduct cx x) / cz := fun x ↦ by
      simp only [a, b, neg_smul, neg_dotProduct, smul_dotProduct, smul_eq_mul, inv_mul_eq_div]
      ring
    have hmin : ∀ x, ((dotProduct a x + b : ℝ) : EReal) ≤ f x := fun x ↦ by
      dsimp only [f]
      rw [← coe_polyDiffReal p d hp hd x, EReal.coe_le_coe_iff, hab x, div_le_iff₀ hcz]
      have hlt := hL (x, _) ▸ hLK _ (hepi x 0 le_rfl); simp only [add_zero] at hlt; linarith
    have hz₀_lt : z₀ < dotProduct a x₀ + b := by
      rw [hab x₀, lt_div_iff₀ hcz]; have h0 := hL (x₀, z₀) ▸ hx₀L; linarith
    exact not_lt_of_ge ((coe_affine_le_convexBiconj hmin x₀).trans hmem)
      (EReal.coe_lt_coe_iff.mpr hz₀_lt)

theorem isConvexPolyhedron_epigraph_convexBiconj_polyDiff {n : ℕ} (p d : TropPoly n)
    (hd : 0 < d.numTerms) :
    TauCeti.IsConvexPolyhedron (Convex.epigraph (convexBiconj (polyDiff p d hd))) := by
  rw [epigraph_convexBiconj_polyDiff_eq_closure_convexHull p d hd]
  rcases eq_or_ne p.numTerms 0 with hp0 | hp_ne
  · rw [epigraph_polyDiff_of_numTerms_zero hp0 hd, convexHull_univ, closure_univ]
    exact TauCeti.isConvexPolyhedron_univ
  · rw [epigraph_polyDiff_eq_biUnion_epigraphCell (Nat.pos_of_ne_zero hp_ne) hd]
    have hunion : (⋃ (i : Fin p.numTerms) (j : Fin d.numTerms), epigraphCell p d i j) =
        ⋃ idx ∈ (Finset.univ : Finset (Fin p.numTerms × Fin d.numTerms)),
          epigraphCell p d idx.1 idx.2 := by ext qz; simp [Prod.exists]
    exact hunion ▸ Convex.isConvexPolyhedron_closure_convexHull_biUnion Finset.univ
      fun idx _ ↦ isConvexPolyhedron_epigraphCell p d idx.1 idx.2

theorem vPolyhedron_biUnion_eq_epigraph_convexBiconj {n : ℕ} {p d : TropPoly n}
    (hp : 0 < p.numTerms) (hd : 0 < d.numTerms)
    (V R : Fin p.numTerms → Fin d.numTerms → Finset ((Fin n → ℝ) × ℝ))
    (hVR : ∀ i j, epigraphCell p d i j = Convex.vPolyhedron (V i j) (R i j))
    (hempty : ∀ i j, ¬ (epigraphCell p d i j).Nonempty → V i j = ∅ ∧ R i j = ∅) :
    Convex.vPolyhedron
        ((Finset.univ : Finset (Fin p.numTerms × Fin d.numTerms)).biUnion fun q ↦ V q.1 q.2)
        ((Finset.univ : Finset (Fin p.numTerms × Fin d.numTerms)).biUnion fun q ↦ R q.1 q.2) =
      Convex.epigraph (convexBiconj (polyDiff p d hd)) := by
  classical
  let S := (Finset.univ : Finset (Fin p.numTerms × Fin d.numTerms)).filter
    fun q ↦ (epigraphCell p d q.1 q.2).Nonempty
  have hneS : ∀ q ∈ S, (V q.1 q.2).Nonempty := fun q hq ↦ by
    have hc := (Finset.mem_filter.mp hq).2
    rwa [hVR q.1 q.2, Convex.vPolyhedron_nonempty_iff] at hc
  have hfilt : ∀ W : Fin p.numTerms → Fin d.numTerms → Finset ((Fin n → ℝ) × ℝ),
      (∀ i j, ¬ (epigraphCell p d i j).Nonempty → W i j = ∅) →
      Finset.univ.biUnion (fun q : Fin p.numTerms × Fin d.numTerms ↦ W q.1 q.2) =
        S.biUnion (fun q ↦ W q.1 q.2) := fun W hW ↦ by
    ext x; simp only [Finset.mem_biUnion, S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨q, hx⟩ ↦ ⟨q, Classical.byContradiction fun hne ↦
      Finset.notMem_empty x (hW q.1 q.2 hne ▸ hx), hx⟩, fun ⟨q, _, hx⟩ ↦ ⟨q, hx⟩⟩
  have hunion : Convex.epigraph (polyDiff p d hd) =
      ⋃ q ∈ S, Convex.vPolyhedron (V q.1 q.2) (R q.1 q.2) := by
    rw [epigraph_polyDiff_eq_biUnion_epigraphCell hp hd]; ext qz
    simp only [Set.mem_iUnion, exists_prop, S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, j, h⟩ ↦ ⟨(i, j), ⟨qz, h⟩, hVR i j ▸ h⟩,
      fun ⟨⟨i, j⟩, _, h⟩ ↦ ⟨i, j, (hVR i j).symm ▸ h⟩⟩
  rw [epigraph_convexBiconj_polyDiff_eq_closure_convexHull p d hd, hunion,
    hfilt V fun i j h ↦ (hempty i j h).1, hfilt R fun i j h ↦ (hempty i j h).2,
    Convex.closure_convexHull_biUnion_vPolyhedron S (fun q ↦ V q.1 q.2) (fun q ↦ R q.1 q.2) hneS]

/-! ### 3. Exact Polyhedral Division Algorithm and Correctness -/

/-- Polyhedron in `ℝ^n × ℝ` cut out by `b_E l ≤ (A_x l)ᵀ x + a_z l * z` (`l : Fin L`). -/
def epigraphHRepSet {n L : ℕ} (A_x : Fin L → Fin n → ℝ) (a_z b_E : Fin L → ℝ) :
    Set ((Fin n → ℝ) × ℝ) :=
  {qz | ∀ l : Fin L, b_E l ≤ dotProduct (A_x l) qz.1 + a_z l * qz.2}

theorem epigraphHRepSet_def {n L : ℕ} (A_x : Fin L → Fin n → ℝ) (a_z b_E : Fin L → ℝ) :
    epigraphHRepSet A_x a_z b_E =
      {qz | ∀ l : Fin L, b_E l ≤ dotProduct (A_x l) qz.1 + a_z l * qz.2} := (rfl)

@[simp] theorem mem_epigraphHRepSet_iff {n L : ℕ} {A_x : Fin L → Fin n → ℝ} {a_z b_E : Fin L → ℝ}
    {qz : (Fin n → ℝ) × ℝ} : qz ∈ epigraphHRepSet A_x a_z b_E ↔
      ∀ l : Fin L, b_E l ≤ dotProduct (A_x l) qz.1 + a_z l * qz.2 := (Iff.rfl)

theorem exists_epigraphHRep_of_isConvexPolyhedron {n : ℕ} {E : Set ((Fin n → ℝ) × ℝ)}
    (hE : TauCeti.IsConvexPolyhedron E) :
    ∃ (L : ℕ) (A_x : Fin L → Fin n → ℝ) (a_z b_E : Fin L → ℝ), E = epigraphHRepSet A_x a_z b_E ∧
      ∀ l : Fin L, ∃ qz : (Fin n → ℝ) × ℝ,
        ¬ (b_E l ≤ dotProduct (A_x l) qz.1 + a_z l * qz.2) := by
  classical
  obtain ⟨m, g, rfl⟩ := TauCeti.isConvexPolyhedron_iff.mp hE
  choose ax az haxz using fun k : Fin m ↦ decompose_prod_linear (-(g k).contLinear.toLinearMap)
  let be : Fin m → ℝ := fun k ↦ g k 0
  have hg_iff : ∀ k qz, g k qz ≤ 0 ↔ be k ≤ dotProduct (ax k) qz.1 + az k * qz.2 := fun k qz ↦ by
    have h1 := (g k).contLinear_apply_vsub qz 0; simp only [vsub_eq_sub, sub_zero] at h1
    have h2 := haxz k qz; simp only [LinearMap.neg_apply, ContinuousLinearMap.coe_coe] at h2
    dsimp only [be]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  let S : Finset (Fin m) := Finset.univ.filter
    fun k ↦ ∃ qz : (Fin n → ℝ) × ℝ, ¬ (be k ≤ dotProduct (ax k) qz.1 + az k * qz.2)
  refine ⟨S.card, fun l ↦ ax (S.equivFin.symm l), fun l ↦ az (S.equivFin.symm l),
    fun l ↦ be (S.equivFin.symm l), ?_, fun l ↦ (Finset.mem_filter.mp (S.equivFin.symm l).2).2⟩
  ext qz; simp only [Set.mem_ofPred_eq, hg_iff, mem_epigraphHRepSet_iff]
  refine ⟨fun h l ↦ h (S.equivFin.symm l), fun h k ↦ ?_⟩
  by_cases hk : ∃ p : (Fin n → ℝ) × ℝ, ¬ (be k ≤ dotProduct (ax k) p.1 + az k * p.2)
  · simpa using h (S.equivFin ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩)
  · push Not at hk; exact hk qz

/-- Tropical quotient polynomial reconstructed from `(A_x, a_z, b_E)`. -/
@[expose] noncomputable def exactQuotientOfHRep {n L : ℕ} (A_x : Fin L → Fin n → ℝ)
    (a_z b_E : Fin L → ℝ) : TropPoly n :=
  ⟨L, fun l ↦ -(a_z l)⁻¹ • A_x l, fun l ↦ b_E l / a_z l⟩

theorem exactQuotientOfHRep_def {n L : ℕ} (A_x : Fin L → Fin n → ℝ) (a_z b_E : Fin L → ℝ) :
    exactQuotientOfHRep A_x a_z b_E =
      ⟨L, fun l ↦ -(a_z l)⁻¹ • A_x l, fun l ↦ b_E l / a_z l⟩ := (rfl)
@[simp] theorem exactQuotientOfHRep_numTerms {n L : ℕ} (A_x : Fin L → Fin n → ℝ)
    (a_z b_E : Fin L → ℝ) : (exactQuotientOfHRep A_x a_z b_E).numTerms = L := (rfl)
@[simp] theorem exactQuotientOfHRep_slope {n L : ℕ} (A_x : Fin L → Fin n → ℝ)
    (a_z b_E : Fin L → ℝ) (l : Fin L) :
    (exactQuotientOfHRep A_x a_z b_E).slope l = -(a_z l)⁻¹ • A_x l := (rfl)
@[simp] theorem exactQuotientOfHRep_intercept {n L : ℕ} (A_x : Fin L → Fin n → ℝ)
    (a_z b_E : Fin L → ℝ) (l : Fin L) :
    (exactQuotientOfHRep A_x a_z b_E).intercept l = b_E l / a_z l := (rfl)
@[simp] theorem exactQuotientOfHRep_zero {n : ℕ} (A_x : Fin 0 → Fin n → ℝ) (a_z b_E : Fin 0 → ℝ) :
    exactQuotientOfHRep A_x a_z b_E = TropPoly.bot n := by
  rw [exactQuotientOfHRep_def, TropPoly.bot_def]; congr <;> ext l <;> exact l.elim0

theorem epigraphHRepSet_eq_univ_iff_zero {n L : ℕ} {A_x : Fin L → Fin n → ℝ} {a_z b_E : Fin L → ℝ}
    (hnt : ∀ l : Fin L, ∃ qz : (Fin n → ℝ) × ℝ,
      ¬ (b_E l ≤ dotProduct (A_x l) qz.1 + a_z l * qz.2)) :
    epigraphHRepSet A_x a_z b_E = Set.univ ↔ L = 0 := by
  refine ⟨fun huniv ↦ ?_, fun h0 ↦ by subst h0; ext qz; simp [epigraphHRepSet_def]⟩
  by_contra hL; obtain ⟨qz, hqz⟩ := hnt ⟨0, Nat.pos_of_ne_zero hL⟩
  exact hqz ((huniv ▸ Set.mem_univ qz) ⟨0, Nat.pos_of_ne_zero hL⟩)

theorem pos_vertical_of_epigraphHRep {n L : ℕ} {p d : TropPoly n} (hp : 0 < p.numTerms)
    (hd : 0 < d.numTerms) {A_x : Fin L → Fin n → ℝ} {a_z b_E : Fin L → ℝ}
    (hE : Convex.epigraph (convexBiconj (polyDiff p d hd)) = epigraphHRepSet A_x a_z b_E)
    (hnt : ∀ l : Fin L, ∃ qz : (Fin n → ℝ) × ℝ,
      ¬ (b_E l ≤ dotProduct (A_x l) qz.1 + a_z l * qz.2)) (l : Fin L) : 0 < a_z l :=
  pos_of_upward_ray (fun x t ht ↦ by
    have hmem : (x, polyDiffReal p d hp hd x + t) ∈
        Convex.epigraph (convexBiconj (polyDiff p d hd)) :=
      (convexBiconj_le (polyDiff p d hd) x).trans (by
        rw [← coe_polyDiffReal p d hp hd x, EReal.coe_le_coe_iff]; linarith)
    exact (hE ▸ hmem) l) (hnt l)

theorem exactQuotientOfHRep_evalEReal_eq_convexBiconj {n L : ℕ} {p d : TropPoly n}
    (hp : 0 < p.numTerms) (hd : 0 < d.numTerms) {A_x : Fin L → Fin n → ℝ} {a_z b_E : Fin L → ℝ}
    (hE : Convex.epigraph (convexBiconj (polyDiff p d hd)) = epigraphHRepSet A_x a_z b_E)
    (hnt : ∀ l : Fin L, ∃ qz : (Fin n → ℝ) × ℝ,
      ¬ (b_E l ≤ dotProduct (A_x l) qz.1 + a_z l * qz.2)) :
    Convex.epigraph (exactQuotientOfHRep A_x a_z b_E).evalEReal =
        Convex.epigraph (convexBiconj (polyDiff p d hd)) ∧
      ∀ x : Fin n → ℝ,
        (exactQuotientOfHRep A_x a_z b_E).evalEReal x = convexBiconj (polyDiff p d hd) x := by
  have hepi : Convex.epigraph (exactQuotientOfHRep A_x a_z b_E).evalEReal =
      Convex.epigraph (convexBiconj (polyDiff p d hd)) := by
    rw [hE]; rcases eq_or_ne L 0 with rfl | hL_ne
    · ext ⟨x, z⟩; simp
    · let q := exactQuotientOfHRep A_x a_z b_E
      have hL : 0 < q.numTerms := Nat.pos_of_ne_zero hL_ne
      ext ⟨x, z⟩
      rw [Convex.mem_epigraph_iff, q.evalEReal_eq_coe_evalReal hL x, EReal.coe_le_coe_iff,
        TropPoly.evalReal_def, Finset.sup'_le_iff, mem_epigraphHRepSet_iff]
      simp only [Finset.mem_univ, forall_true_left]
      change (∀ l : Fin L, (-(a_z l)⁻¹ • A_x l) ⬝ᵥ x + b_E l / a_z l ≤ z) ↔ _
      refine forall_congr' fun l ↦ ?_
      have hpos : 0 < a_z l := pos_vertical_of_epigraphHRep hp hd hE hnt l
      have hterm : (-(a_z l)⁻¹ • A_x l) ⬝ᵥ x + b_E l / a_z l =
          (b_E l - dotProduct (A_x l) x) / a_z l := by
        rw [neg_smul, neg_dotProduct, smul_dotProduct, smul_eq_mul]; ring
      rw [hterm, div_le_iff₀ hpos]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  exact ⟨hepi, fun x ↦ le_antisymm
    (((Convex.le_iff_epigraph_subset _ _).mpr hepi.symm.subset) x)
    (((Convex.le_iff_epigraph_subset _ _).mpr hepi.subset) x)⟩

theorem isQuotient_of_evalEReal_eq_convexBiconj {n : ℕ} {p d q : TropPoly n}
    (hd : 0 < d.numTerms)
    (hq_eq : ∀ x : Fin n → ℝ, q.evalEReal x = convexBiconj (polyDiff p d hd) x) :
    IsQuotient p d q := by
  rw [isQuotient_iff]; refine ⟨fun x ↦ ?_, fun q' hq' x ↦ ?_⟩
  · rcases eq_or_ne q.numTerms 0 with hq0 | hq_ne
    · simp [TropPoly.eval_eq_bot_iff.mpr hq0]
    · have hq_pos : 0 < q.numTerms := Nat.pos_of_ne_zero hq_ne
      have hle : ((q.evalReal hq_pos x : ℝ) : EReal) ≤ polyDiff p d hd x := by
        rw [← q.evalEReal_eq_coe_evalReal hq_pos x, hq_eq x]
        exact convexBiconj_le (polyDiff p d hd) x
      have hp_pos : 0 < p.numTerms := by
        by_contra hp_not; have hp0 := Nat.eq_zero_of_not_pos hp_not
        rw [polyDiff_def, TropPoly.evalEReal_eq_bot_iff.mpr hp0] at hle
        exact absurd hle (not_le_of_gt (EReal.bot_lt_coe _))
      rw [← coe_polyDiffReal p d hp_pos hd x, EReal.coe_le_coe_iff, polyDiffReal_def] at hle
      rw [← q.coe_evalReal hq_pos x, ← d.coe_evalReal hd x, ← p.coe_evalReal hp_pos x,
        ← WithBot.coe_add, WithBot.coe_le_coe]; linarith
  · rcases eq_or_ne q'.numTerms 0 with hq'0 | hq'_ne
    · simp [TropPoly.eval_eq_bot_iff.mpr hq'0]
    · have hq'_pos : 0 < q'.numTerms := Nat.pos_of_ne_zero hq'_ne
      have hp_pos : 0 < p.numTerms := by
        by_contra hp_not; have h0 := hq' 0; have hp0 := Nat.eq_zero_of_not_pos hp_not
        rw [← q'.coe_evalReal hq'_pos 0, ← d.coe_evalReal hd 0, ← WithBot.coe_add,
          TropPoly.eval_eq_bot_iff.mpr hp0] at h0
        exact absurd h0 (not_le_of_gt (WithBot.bot_lt_coe _))
      rw [← TropPoly.evalEReal_le_evalEReal_iff, hq_eq x, q'.evalEReal_eq_coe_evalReal hq'_pos x]
      obtain ⟨k, hk⟩ := q'.exists_term_eq_evalReal hq'_pos x
      rw [← hk]; refine coe_affine_le_convexBiconj (fun y ↦ ?_) x
      rw [← coe_polyDiffReal p d hp_pos hd y, EReal.coe_le_coe_iff, polyDiffReal_def]
      have hy := hq' y
      rw [← q'.coe_evalReal hq'_pos y, ← d.coe_evalReal hd y, ← p.coe_evalReal hp_pos y,
        ← WithBot.coe_add, WithBot.coe_le_coe] at hy
      linarith [q'.term_le_evalReal hq'_pos k y]

private lemma eq_zero_of_concaveOn_nonneg_mem_intrinsicInterior {n : ℕ}
    {C : Set (Fin n → ℝ)} {φ : (Fin n → ℝ) → ℝ} (hφ : ConcaveOn ℝ C φ)
    (hnonneg : ∀ y ∈ C, 0 ≤ φ y) {c : Fin n → ℝ} (hc : c ∈ intrinsicInterior ℝ C)
    (hφc : φ c = 0) {y : Fin n → ℝ} (hy : y ∈ C) : φ y = 0 := by
  have hv : c - y ∈ (affineSpan ℝ C).direction := by
    rw [direction_affineSpan]; exact vsub_mem_vectorSpan ℝ (intrinsicInterior_subset hc) hy
  obtain ⟨ε, hεC, hεpos⟩ :=
    (((TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hc hv).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  replace hεpos : 0 < ε := hεpos
  have hcomb : (1 / (1 + ε)) • (c + ε • (c - y)) + (ε / (1 + ε)) • y = c := by
    ext k; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; field_simp; ring
  have hineq := hφ.2 hεC hy (by positivity : 0 ≤ 1 / (1 + ε)) (by positivity : 0 ≤ ε / (1 + ε))
    (by field_simp)
  rw [hcomb, hφc] at hineq; simp only [smul_eq_mul] at hineq
  have h1 := mul_nonneg (by positivity : 0 ≤ 1 / (1 + ε)) (hnonneg _ hεC)
  have h2 := mul_nonneg (by positivity : 0 ≤ ε / (1 + ε)) (hnonneg y hy)
  exact (mul_eq_zero.mp (by linarith : (ε / (1 + ε)) * φ y = 0)).resolve_left
    (ne_of_gt (by positivity))

theorem term_le_of_sup_eq_of_lt {n : ℕ} {p d q r' : TropPoly n} (hp : 0 < p.numTerms)
    (hd : 0 < d.numTerms) (i : Fin p.numTerms) {x₀ : Fin n → ℝ}
    (hx₀_eq : p.evalReal hp x₀ = dotProduct (p.slope i) x₀ + p.intercept i)
    (hx₀_lt : d.eval x₀ + q.eval x₀ < p.eval x₀)
    (hr' : ∀ y : Fin n → ℝ, (q.eval y + d.eval y) ⊔ r'.eval y = p.eval y) (x : Fin n → ℝ) :
    ((dotProduct (p.slope i) x + p.intercept i : ℝ) : WithBot ℝ) ≤ r'.eval x := by
  have hU_nhds : {y | q.eval y + d.eval y < p.eval y} ∈ nhds x₀ := by
    rcases eq_or_ne q.numTerms 0 with hq0 | hq_ne
    · refine Filter.Eventually.of_forall fun y ↦ ?_
      rw [TropPoly.eval_eq_bot_iff.mpr hq0, WithBot.bot_add, ← p.coe_evalReal hp y]
      exact WithBot.bot_lt_coe _
    · have hq_pos : 0 < q.numTerms := Nat.pos_of_ne_zero hq_ne
      have hopen : IsOpen {y | q.evalReal hq_pos y + d.evalReal hd y < p.evalReal hp y} :=
        isOpen_lt ((q.continuous_evalReal hq_pos).add (d.continuous_evalReal hd))
          (p.continuous_evalReal hp)
      have hx₀U : q.evalReal hq_pos x₀ + d.evalReal hd x₀ < p.evalReal hp x₀ := by
        have hlt' : q.eval x₀ + d.eval x₀ < p.eval x₀ := by rwa [add_comm]
        rwa [← q.coe_evalReal hq_pos x₀, ← d.coe_evalReal hd x₀, ← p.coe_evalReal hp x₀,
          ← WithBot.coe_add, WithBot.coe_lt_coe] at hlt'
      filter_upwards [hopen.mem_nhds hx₀U] with y hy
      rw [← q.coe_evalReal hq_pos y, ← d.coe_evalReal hd y, ← p.coe_evalReal hp y,
        ← WithBot.coe_add, WithBot.coe_lt_coe]; exact hy
  have hr'_eq : ∀ y, q.eval y + d.eval y < p.eval y → r'.eval y = p.eval y := fun y hy ↦
    le_antisymm (le_sup_right.trans_eq (hr' y))
      (not_lt.mp fun hlt ↦ (sup_lt_iff.mpr ⟨hy, hlt⟩).ne (hr' y))
  have hr'_x₀ : r'.eval x₀ = p.eval x₀ := hr'_eq x₀ (by rwa [add_comm] at hx₀_lt)
  have hr'_pos : 0 < r'.numTerms := by
    by_contra h0; have hr0 := Nat.eq_zero_of_not_pos h0
    rw [TropPoly.eval_eq_bot_iff.mpr hr0, ← p.coe_evalReal hp x₀] at hr'_x₀
    exact WithBot.bot_ne_coe hr'_x₀
  rw [← r'.coe_evalReal hr'_pos x, WithBot.coe_le_coe]
  have hr'_x₀_real : r'.evalReal hr'_pos x₀ = dotProduct (p.slope i) x₀ + p.intercept i := by
    rw [← WithBot.coe_inj, r'.coe_evalReal hr'_pos x₀, hr'_x₀, ← p.coe_evalReal hp x₀, hx₀_eq]
  let γ : ℝ → (Fin n → ℝ) := fun t ↦ (1 - t) • x₀ + t • x
  have hγ0 : γ 0 = x₀ := by simp [γ]
  have hγ_cont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hev := (((hγ_cont.continuousAt.eventually (hγ0.symm ▸ hU_nhds)).and
    ((isOpen_gt' (1 : ℝ)).mem_nhds zero_lt_one)).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))
  obtain ⟨t, ⟨hy_t_lt, ht_lt1⟩, ht_pos⟩ := hev.exists
  replace ht_lt1 : t < 1 := ht_lt1; replace ht_pos : 0 < t := ht_pos
  have hy_t_eq : r'.evalReal hr'_pos (γ t) = p.evalReal hp (γ t) := by
    rw [← WithBot.coe_inj, r'.coe_evalReal hr'_pos (γ t), hr'_eq (γ t) hy_t_lt,
      p.coe_evalReal hp (γ t)]
  have hterm_yt : dotProduct (p.slope i) (γ t) + p.intercept i ≤ r'.evalReal hr'_pos (γ t) :=
    (p.term_le_evalReal hp i (γ t)).trans_eq hy_t_eq.symm
  have hconv := (r'.convexOn_evalReal hr'_pos).2 (Set.mem_univ x₀) (Set.mem_univ x)
    (by linarith : 0 ≤ 1 - t) ht_pos.le (sub_add_cancel 1 t)
  simp only [smul_eq_mul] at hconv; change r'.evalReal hr'_pos (γ t) ≤ _ at hconv
  rw [hr'_x₀_real] at hconv
  have haff : dotProduct (p.slope i) (γ t) + p.intercept i =
      (1 - t) * (dotProduct (p.slope i) x₀ + p.intercept i) +
        t * (dotProduct (p.slope i) x + p.intercept i) := by
    simp only [γ, dotProduct_add, dotProduct_smul, smul_eq_mul]; ring
  exact le_of_mul_le_mul_left
    (by linarith [hterm_yt, hconv, haff] :
      t * (dotProduct (p.slope i) x + p.intercept i) ≤ t * r'.evalReal hr'_pos x) ht_pos

/-- Active remainder index set `I` of the exact division algorithm. -/
noncomputable def activeRemainderIndices {n : ℕ} (p d q : TropPoly n)
    (pts : Fin p.numTerms → Fin d.numTerms → Fin n → ℝ) : Finset (Fin p.numTerms) :=
  @Finset.filter (Fin p.numTerms)
    (fun i ↦ ∃ j : Fin d.numTerms, (linearityCell p d i j).Nonempty ∧
      d.eval (pts i j) + q.eval (pts i j) < p.eval (pts i j)) (Classical.decPred _) Finset.univ

theorem activeRemainderIndices_def {n : ℕ} (p d q : TropPoly n)
    (pts : Fin p.numTerms → Fin d.numTerms → Fin n → ℝ) :
    activeRemainderIndices p d q pts = @Finset.filter (Fin p.numTerms)
      (fun i ↦ ∃ j : Fin d.numTerms, (linearityCell p d i j).Nonempty ∧
        d.eval (pts i j) + q.eval (pts i j) < p.eval (pts i j))
      (Classical.decPred _) Finset.univ := (rfl)

@[simp] theorem mem_activeRemainderIndices_iff {n : ℕ} {p d q : TropPoly n}
    {pts : Fin p.numTerms → Fin d.numTerms → Fin n → ℝ} {i : Fin p.numTerms} :
    i ∈ activeRemainderIndices p d q pts ↔
      ∃ j : Fin d.numTerms, (linearityCell p d i j).Nonempty ∧
        d.eval (pts i j) + q.eval (pts i j) < p.eval (pts i j) := by
  simp [activeRemainderIndices_def]

/-- Remainder tropical polynomial retaining the terms of `p` indexed by `I`. -/
noncomputable def remainderFromIndices {n : ℕ} (p : TropPoly n)
    (I : Finset (Fin p.numTerms)) : TropPoly n :=
  p.subTerms fun k : Fin I.card ↦ (I.equivFin.symm k : Fin p.numTerms)

theorem remainderFromIndices_def {n : ℕ} (p : TropPoly n) (I : Finset (Fin p.numTerms)) :
    remainderFromIndices p I =
      p.subTerms fun k : Fin I.card ↦ (I.equivFin.symm k : Fin p.numTerms) := (rfl)
@[simp] theorem remainderFromIndices_numTerms {n : ℕ} (p : TropPoly n)
    (I : Finset (Fin p.numTerms)) : (remainderFromIndices p I).numTerms = I.card := (rfl)

@[simp] theorem eval_remainderFromIndices {n : ℕ} (p : TropPoly n)
    (I : Finset (Fin p.numTerms)) (x : Fin n → ℝ) :
    (remainderFromIndices p I).eval x =
      I.sup fun i ↦ ((dotProduct (p.slope i) x + p.intercept i : ℝ) : WithBot ℝ) := by
  refine le_antisymm ?_ (Finset.sup_le fun i hi ↦ ?_)
  · rw [remainderFromIndices_def, TropPoly.eval_def]
    exact Finset.sup_le fun k _ ↦ Finset.le_sup
      (f := fun j ↦ ((dotProduct (p.slope j) x + p.intercept j : ℝ) : WithBot ℝ))
      (I.equivFin.symm k).2
  · let k : Fin I.card := I.equivFin ⟨i, hi⟩
    have h := (p.subTerms fun m : Fin I.card ↦ (I.equivFin.symm m : Fin p.numTerms)).term_le_eval
      k x
    rw [TropPoly.subTerms_slope, TropPoly.subTerms_intercept, ← remainderFromIndices_def] at h
    simpa [k] using h

theorem isRemainder_remainderFromIndices_of_intrinsicInterior {n : ℕ} {p d q : TropPoly n}
    (hd : 0 < d.numTerms) (hq : IsQuotient p d q)
    {pts : Fin p.numTerms → Fin d.numTerms → Fin n → ℝ}
    (hpts : ∀ i j, (linearityCell p d i j).Nonempty →
      pts i j ∈ intrinsicInterior ℝ (linearityCell p d i j)) :
    IsRemainder p d q (remainderFromIndices p (activeRemainderIndices p d q pts)) := by
  let I := activeRemainderIndices p d q pts; have hq_le := (isQuotient_iff.mp hq).1
  rw [isRemainder_iff]; rcases eq_or_ne p.numTerms 0 with hp0 | hp_ne
  · have hp_bot : ∀ x, p.eval x = ⊥ := fun x ↦ TropPoly.eval_eq_bot_iff.mpr hp0
    have hqd_bot : ∀ x, q.eval x + d.eval x = ⊥ := fun x ↦ le_bot_iff.mp (hp_bot x ▸ hq_le x)
    have hr_bot : ∀ x, (remainderFromIndices p I).eval x = ⊥ := fun x ↦
      le_bot_iff.mp (hp_bot x ▸ p.eval_subTerms_le _ x)
    exact ⟨fun x ↦ by rw [hqd_bot x, hr_bot x, hp_bot x, bot_sup_eq],
      fun _ _ x ↦ (hr_bot x).trans_le bot_le⟩
  · have hp : 0 < p.numTerms := Nat.pos_of_ne_zero hp_ne
    refine ⟨fun x ↦ ?_, fun r' hr' x ↦ ?_⟩
    · refine le_antisymm (sup_le (hq_le x) (p.eval_subTerms_le _ x)) ?_
      obtain ⟨i, j, hx⟩ := exists_mem_linearityCell hp hd x
      have hne : (linearityCell p d i j).Nonempty := ⟨x, hx⟩
      let x₀ := pts i j; have hx₀_int := hpts i j hne
      by_cases hlt : d.eval x₀ + q.eval x₀ < p.eval x₀
      · refine le_sup_of_le_right ?_
        rw [← p.coe_evalReal hp x, evalReal_eq_on_linearityCell_left hp hx,
          eval_remainderFromIndices]
        exact Finset.le_sup
          (f := fun k ↦ ((dotProduct (p.slope k) x + p.intercept k : ℝ) : WithBot ℝ))
          (mem_activeRemainderIndices_iff.mpr ⟨j, hne, hlt⟩)
      · have heq_x₀ : d.eval x₀ + q.eval x₀ = p.eval x₀ :=
          le_antisymm (by rw [add_comm]; exact hq_le x₀) (not_lt.mp hlt)
        have hq_pos : 0 < q.numTerms := by
          by_contra hq0
          rw [TropPoly.eval_eq_bot_iff.mpr (Nat.eq_zero_of_not_pos hq0), WithBot.add_bot,
            ← p.coe_evalReal hp x₀] at heq_x₀
          exact WithBot.bot_ne_coe heq_x₀
        let ψ : (Fin n → ℝ) → ℝ := fun y ↦
          (dotProduct (p.slope i - d.slope j) y + (p.intercept i - d.intercept j)) -
            q.evalReal hq_pos y
        have hψ_val : ∀ y ∈ linearityCell p d i j,
            ψ y = p.evalReal hp y - (q.evalReal hq_pos y + d.evalReal hd y) := fun y hy ↦ by
          have hdiff := polyDiffReal_eq_on_linearityCell hp hd hy
          rw [polyDiffReal_def] at hdiff; dsimp only [ψ]; linarith
        have hψ_conc : ConcaveOn ℝ (linearityCell p d i j) ψ := by
          refine ⟨convex_linearityCell p d i j, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
          have hq_c := (q.convexOn_evalReal hq_pos).2 (Set.mem_univ y₁) (Set.mem_univ y₂)
            ha hb hab
          simp only [smul_eq_mul] at hq_c ⊢
          have haff : dotProduct (p.slope i - d.slope j) (a • y₁ + b • y₂) +
              (p.intercept i - d.intercept j) =
              a * (dotProduct (p.slope i - d.slope j) y₁ + (p.intercept i - d.intercept j)) +
                b * (dotProduct (p.slope i - d.slope j) y₂ +
                  (p.intercept i - d.intercept j)) := by
            rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
            calc a * dotProduct (p.slope i - d.slope j) y₁ +
                  b * dotProduct (p.slope i - d.slope j) y₂ + (p.intercept i - d.intercept j)
                = a * dotProduct (p.slope i - d.slope j) y₁ +
                    b * dotProduct (p.slope i - d.slope j) y₂ +
                    (a + b) * (p.intercept i - d.intercept j) := by rw [hab, one_mul]
              _ = _ := by ring
          dsimp only [ψ]; linarith
        have hψ_nonneg : ∀ y ∈ linearityCell p d i j, 0 ≤ ψ y := fun y hy ↦ by
          have hqy := hq_le y
          rw [← q.coe_evalReal hq_pos y, ← d.coe_evalReal hd y, ← p.coe_evalReal hp y,
            ← WithBot.coe_add, WithBot.coe_le_coe] at hqy
          linarith [hψ_val y hy]
        have hψ_x₀ : ψ x₀ = 0 := by
          rw [← d.coe_evalReal hd x₀, ← q.coe_evalReal hq_pos x₀, ← p.coe_evalReal hp x₀,
            ← WithBot.coe_add, WithBot.coe_inj] at heq_x₀
          linarith [hψ_val x₀ (intrinsicInterior_subset hx₀_int)]
        have hψ_x := eq_zero_of_concaveOn_nonneg_mem_intrinsicInterior hψ_conc hψ_nonneg hx₀_int
          hψ_x₀ hx
        have hqx_eq : q.eval x + d.eval x = p.eval x := by
          rw [← q.coe_evalReal hq_pos x, ← d.coe_evalReal hd x, ← p.coe_evalReal hp x,
            ← WithBot.coe_add, WithBot.coe_inj]; linarith [hψ_val x hx]
        exact hqx_eq ▸ le_sup_left
    · change (remainderFromIndices p I).eval x ≤ r'.eval x; rw [eval_remainderFromIndices]
      refine Finset.sup_le fun i hi ↦ ?_
      obtain ⟨j, hne, hlt⟩ := mem_activeRemainderIndices_iff.mp hi
      exact term_le_of_sup_eq_of_lt hp hd i
        (evalReal_eq_on_linearityCell_left hp (intrinsicInterior_subset (hpts i j hne))) hlt hr' x

theorem isDivisionPair_bot_self_of_epigraph_eq_univ {n : ℕ} {p d : TropPoly n}
    (hd : 0 < d.numTerms) (huniv : Convex.epigraph (convexBiconj (polyDiff p d hd)) = Set.univ) :
    IsDivisionPair p d (TropPoly.bot n) p := by
  have hbot_eq : ∀ x, (TropPoly.bot n).evalEReal x = convexBiconj (polyDiff p d hd) x := by
    intro x; rw [TropPoly.evalEReal_bot]; symm; rw [EReal.eq_bot_iff_forall_lt]; intro r
    have hmem : (x, r - 1) ∈ Convex.epigraph (convexBiconj (polyDiff p d hd)) :=
      huniv ▸ Set.mem_univ (x, r - 1)
    exact (Convex.mem_epigraph_iff.mp hmem).trans_lt (EReal.coe_lt_coe_iff.mpr (sub_one_lt r))
  rw [isDivisionPair_iff, isRemainder_iff]
  refine ⟨isQuotient_of_evalEReal_eq_convexBiconj hd hbot_eq, fun x ↦ by simp, fun r' hr' x ↦ ?_⟩
  have h := hr' x; simp only [TropPoly.eval_bot, WithBot.bot_add, bot_sup_eq] at h
  exact h.symm.le

theorem alg_prop_of_representations {n L : ℕ} {p d : TropPoly n} (hp : 0 < p.numTerms)
    (hd : 0 < d.numTerms) {A_x : Fin L → Fin n → ℝ} {a_z b_E : Fin L → ℝ}
    (hE : Convex.epigraph (convexBiconj (polyDiff p d hd)) = epigraphHRepSet A_x a_z b_E)
    (hnt : ∀ l : Fin L, ∃ qz : (Fin n → ℝ) × ℝ,
      ¬ (b_E l ≤ dotProduct (A_x l) qz.1 + a_z l * qz.2))
    (V_P R_P : Fin p.numTerms → Fin d.numTerms → Finset (Fin n → ℝ))
    (hVP : ∀ i j, (linearityCell p d i j).Nonempty →
      linearityCell p d i j = Convex.vPolyhedron (V_P i j) (R_P i j)) :
    let q := exactQuotientOfHRep A_x a_z b_E
    let pts := fun i j ↦ Convex.vPolyhedronCenter (V_P i j) (R_P i j)
    let r := remainderFromIndices p (activeRemainderIndices p d q pts)
    IsDivisionPair p d q r ∧
      (Convex.epigraph (convexBiconj (polyDiff p d hd)) ≠ Set.univ →
        0 < L ∧ ∀ l : Fin L, 0 < a_z l) ∧
      (Convex.epigraph (convexBiconj (polyDiff p d hd)) = Set.univ →
        L = 0 ∧ q = TropPoly.bot n ∧ ∀ x : Fin n → ℝ, r.eval x = p.eval x) := by
  intro q pts r
  have hq : IsQuotient p d q := isQuotient_of_evalEReal_eq_convexBiconj hd
    (exactQuotientOfHRep_evalEReal_eq_convexBiconj hp hd hE hnt).2
  have hpts : ∀ i j, (linearityCell p d i j).Nonempty →
      pts i j ∈ intrinsicInterior ℝ (linearityCell p d i j) := fun i j hne ↦ by
    have hcell_eq := hVP i j hne
    have hVne : (V_P i j).Nonempty := Convex.vPolyhedron_nonempty_iff.mp (hcell_eq ▸ hne)
    exact hcell_eq ▸ Convex.vPolyhedronCenter_mem_intrinsicInterior hVne (R_P i j)
  have hpair : IsDivisionPair p d q r :=
    isDivisionPair_iff.mpr ⟨hq, isRemainder_remainderFromIndices_of_intrinsicInterior hd hq hpts⟩
  refine ⟨hpair, fun hne_univ ↦ ⟨Nat.pos_of_ne_zero fun h0 ↦
      hne_univ (hE.trans ((epigraphHRepSet_eq_univ_iff_zero hnt).mpr h0)),
      pos_vertical_of_epigraphHRep hp hd hE hnt⟩, fun huniv ↦ ?_⟩
  have hL0 : L = 0 := (epigraphHRepSet_eq_univ_iff_zero hnt).mp (hE ▸ huniv); subst hL0
  exact ⟨rfl, exactQuotientOfHRep_zero A_x a_z b_E, fun x ↦
    IsDivisionPair.eval_remainder_eq hpair
      (isDivisionPair_bot_self_of_epigraph_eq_univ hd huniv) x⟩

/-! ### 4. Canonical Division Operators and Existence/Uniqueness -/

private noncomputable def chosenEpigraphHRep {n : ℕ} (p d : TropPoly n) (hd : 0 < d.numTerms) :
    Σ L : ℕ, (Fin L → Fin n → ℝ) × (Fin L → ℝ) × (Fin L → ℝ) :=
  let h := exists_epigraphHRep_of_isConvexPolyhedron
    (isConvexPolyhedron_epigraph_convexBiconj_polyDiff p d hd)
  ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose,
    h.choose_spec.choose_spec.choose_spec.choose⟩

private lemma chosenEpigraphHRep_spec {n : ℕ} (p d : TropPoly n) (hd : 0 < d.numTerms) :
    let t := chosenEpigraphHRep p d hd
    Convex.epigraph (convexBiconj (polyDiff p d hd)) = epigraphHRepSet t.2.1 t.2.2.1 t.2.2.2 ∧
      ∀ l : Fin t.1, ∃ qz : (Fin n → ℝ) × ℝ,
        ¬ (t.2.2.2 l ≤ dotProduct (t.2.1 l) qz.1 + t.2.2.1 l * qz.2) :=
  (exists_epigraphHRep_of_isConvexPolyhedron
    (isConvexPolyhedron_epigraph_convexBiconj_polyDiff p d hd)
    ).choose_spec.choose_spec.choose_spec.choose_spec

private noncomputable def chosenCellInteriorPoints {n : ℕ} (p d : TropPoly n)
    (i : Fin p.numTerms) (j : Fin d.numTerms) : Fin n → ℝ :=
  @dite _ ((linearityCell p d i j).Nonempty) (Classical.propDecidable _)
    (fun hne ↦
      let h := Convex.exists_vPolyhedron_of_isConvexPolyhedron
        (isConvexPolyhedron_linearityCell p d i j) hne
      Convex.vPolyhedronCenter h.choose h.choose_spec.choose) (fun _ ↦ 0)

private lemma chosenCellInteriorPoints_mem {n : ℕ} (p d : TropPoly n) (i : Fin p.numTerms)
    (j : Fin d.numTerms) (hne : (linearityCell p d i j).Nonempty) :
    chosenCellInteriorPoints p d i j ∈ intrinsicInterior ℝ (linearityCell p d i j) := by
  let hv := Convex.exists_vPolyhedron_of_isConvexPolyhedron
    (isConvexPolyhedron_linearityCell p d i j) hne
  have heq : chosenCellInteriorPoints p d i j =
      Convex.vPolyhedronCenter hv.choose hv.choose_spec.choose := by
    classical simp only [chosenCellInteriorPoints]; exact dite_eq_left_of_eq_true (eq_true hne)
  rw [heq]
  exact Eq.mp (congrArg (Convex.vPolyhedronCenter hv.choose hv.choose_spec.choose ∈
    intrinsicInterior ℝ ·) hv.choose_spec.choose_spec.2.symm)
    (Convex.vPolyhedronCenter_mem_intrinsicInterior hv.choose_spec.choose_spec.1
      hv.choose_spec.choose)

/-- Canonical tropical quotient `quotientPoly p d` from the exact polyhedral algorithm. -/
noncomputable def quotientPoly {n : ℕ} (p d : TropPoly n) : TropPoly n :=
  if _ : 0 < p.numTerms then
    if hd : 0 < d.numTerms then
      let t := chosenEpigraphHRep p d hd; exactQuotientOfHRep t.2.1 t.2.2.1 t.2.2.2
    else TropPoly.bot n
  else TropPoly.bot n

/-- Canonical tropical remainder `remainderPoly p d` from the exact polyhedral algorithm. -/
noncomputable def remainderPoly {n : ℕ} (p d : TropPoly n) : TropPoly n :=
  if _ : 0 < p.numTerms then
    if _ : 0 < d.numTerms then
      remainderFromIndices p
        (activeRemainderIndices p d (quotientPoly p d) (chosenCellInteriorPoints p d))
    else TropPoly.bot n
  else TropPoly.bot n

/-- Output pair `(quotientPoly p d, remainderPoly p d)` of the exact polyhedral algorithm. -/
noncomputable def exactAlgOutput {n : ℕ} (p d : TropPoly n) : TropPoly n × TropPoly n :=
  (quotientPoly p d, remainderPoly p d)

theorem exactAlgOutput_def {n : ℕ} (p d : TropPoly n) :
    exactAlgOutput p d = (quotientPoly p d, remainderPoly p d) := (rfl)
@[simp] theorem quotientPoly_of_numTerms_zero_left {n : ℕ} {p : TropPoly n} (d : TropPoly n)
    (hp : p.numTerms = 0) : quotientPoly p d = TropPoly.bot n := by simp [quotientPoly, hp]
@[simp] theorem remainderPoly_of_numTerms_zero_left {n : ℕ} {p : TropPoly n} (d : TropPoly n)
    (hp : p.numTerms = 0) : remainderPoly p d = TropPoly.bot n := by simp [remainderPoly, hp]
@[simp] theorem quotientPoly_of_numTerms_zero_right {n : ℕ} (p : TropPoly n) {d : TropPoly n}
    (hd : d.numTerms = 0) : quotientPoly p d = TropPoly.bot n := by simp [quotientPoly, hd]
@[simp] theorem remainderPoly_of_numTerms_zero_right {n : ℕ} (p : TropPoly n) {d : TropPoly n}
    (hd : d.numTerms = 0) : remainderPoly p d = TropPoly.bot n := by simp [remainderPoly, hd]

theorem quotientPoly_evalEReal_eq_convexBiconj {n : ℕ} (p d : TropPoly n) (hd : 0 < d.numTerms)
    (x : Fin n → ℝ) :
    (quotientPoly p d).evalEReal x = convexBiconj (polyDiff p d hd) x := by
  rcases eq_or_ne p.numTerms 0 with hp0 | hp_ne
  · rw [quotientPoly_of_numTerms_zero_left d hp0, TropPoly.evalEReal_bot,
      convexBiconj_polyDiff_of_numTerms_zero hp0 hd x]
  · have hp : 0 < p.numTerms := Nat.pos_of_ne_zero hp_ne
    have hq_def : quotientPoly p d = exactQuotientOfHRep (chosenEpigraphHRep p d hd).2.1
        (chosenEpigraphHRep p d hd).2.2.1 (chosenEpigraphHRep p d hd).2.2.2 := by
      simp [quotientPoly, hp, hd]
    have hspec := chosenEpigraphHRep_spec p d hd
    exact hq_def ▸ (exactQuotientOfHRep_evalEReal_eq_convexBiconj hp hd hspec.1 hspec.2).2 x

theorem quotientPoly_evalEReal_eq_iSup_monomialBound {n : ℕ} (p d : TropPoly n)
    (hd : 0 < d.numTerms) (x : Fin n → ℝ) : (quotientPoly p d).evalEReal x =
      ⨆ a : Fin n → ℝ, (((dotProduct a x : ℝ) : EReal) + monomialBound p d a) := by
  rw [quotientPoly_evalEReal_eq_convexBiconj p d hd x,
    iSup_add_monomialBound_eq_convexBiconj p d hd x]

theorem quotientPoly_isQuotient {n : ℕ} (p d : TropPoly n) (hd : 0 < d.numTerms) :
    IsQuotient p d (quotientPoly p d) :=
  isQuotient_of_evalEReal_eq_convexBiconj hd (quotientPoly_evalEReal_eq_convexBiconj p d hd)

theorem remainderPoly_isRemainder {n : ℕ} (p d : TropPoly n) (hd : 0 < d.numTerms) :
    IsRemainder p d (quotientPoly p d) (remainderPoly p d) := by
  rcases eq_or_ne p.numTerms 0 with hp0 | hp_ne
  · rw [quotientPoly_of_numTerms_zero_left d hp0, remainderPoly_of_numTerms_zero_left d hp0,
      isRemainder_iff]
    exact ⟨fun x ↦ by simp [TropPoly.eval_eq_bot_iff.mpr hp0], fun _ _ _ ↦ by simp⟩
  · have hp : 0 < p.numTerms := Nat.pos_of_ne_zero hp_ne
    have hr_def : remainderPoly p d = remainderFromIndices p
        (activeRemainderIndices p d (quotientPoly p d) (chosenCellInteriorPoints p d)) := by
      simp [remainderPoly, hp, hd]
    exact hr_def ▸ isRemainder_remainderFromIndices_of_intrinsicInterior hd
      (quotientPoly_isQuotient p d hd) (chosenCellInteriorPoints_mem p d)

theorem isDivisionPair_quotientPoly_remainderPoly {n : ℕ} (p d : TropPoly n)
    (hd : 0 < d.numTerms) : IsDivisionPair p d (quotientPoly p d) (remainderPoly p d) :=
  isDivisionPair_iff.mpr ⟨quotientPoly_isQuotient p d hd, remainderPoly_isRemainder p d hd⟩

theorem exactAlgOutput_spec {n : ℕ} (p d : TropPoly n) (hd : 0 < d.numTerms) :
    IsDivisionPair p d (exactAlgOutput p d).1 (exactAlgOutput p d).2 ∧
      (Convex.epigraph (convexBiconj (polyDiff p d hd)) = Set.univ →
        (exactAlgOutput p d).1 = TropPoly.bot n ∧
          ∀ x : Fin n → ℝ, (exactAlgOutput p d).2.eval x = p.eval x) := by
  refine ⟨isDivisionPair_quotientPoly_remainderPoly p d hd, fun huniv ↦ ?_⟩
  rcases eq_or_ne p.numTerms 0 with hp0 | hp_ne
  · refine ⟨quotientPoly_of_numTerms_zero_left d hp0, fun x ↦ ?_⟩
    change (remainderPoly p d).eval x = p.eval x
    rw [remainderPoly_of_numTerms_zero_left d hp0, TropPoly.eval_bot,
      TropPoly.eval_eq_bot_iff.mpr hp0]
  · have hp : 0 < p.numTerms := Nat.pos_of_ne_zero hp_ne
    have hspec := chosenEpigraphHRep_spec p d hd
    have hL0 := (epigraphHRepSet_eq_univ_iff_zero hspec.2).mp (hspec.1 ▸ huniv)
    have hq_bot : quotientPoly p d = TropPoly.bot n := by
      have hq_def : quotientPoly p d = exactQuotientOfHRep (chosenEpigraphHRep p d hd).2.1
          (chosenEpigraphHRep p d hd).2.2.1 (chosenEpigraphHRep p d hd).2.2.2 := by
        simp [quotientPoly, hp, hd]
      rcases hrep : chosenEpigraphHRep p d hd with ⟨L, ax, az, be⟩
      rw [hrep] at hL0 hq_def; cases hL0; exact hq_def.trans (exactQuotientOfHRep_zero ax az be)
    exact ⟨hq_bot, fun x ↦ IsDivisionPair.eval_remainder_eq
      (isDivisionPair_quotientPoly_remainderPoly p d hd)
      (isDivisionPair_bot_self_of_epigraph_eq_univ hd huniv) x⟩

theorem exists_divisionPair {n : ℕ} (p d : TropPoly n) (hd : 0 < d.numTerms) :
    ∃ q r : TropPoly n, IsDivisionPair p d q r :=
  ⟨quotientPoly p d, remainderPoly p d, isDivisionPair_quotientPoly_remainderPoly p d hd⟩

theorem divisionPair_unique {n : ℕ} {p d q₁ r₁ q₂ r₂ : TropPoly n}
    (h₁ : IsDivisionPair p d q₁ r₁) (h₂ : IsDivisionPair p d q₂ r₂) :
    (∀ x : Fin n → ℝ, q₁.eval x = q₂.eval x) ∧ (∀ x : Fin n → ℝ, r₁.eval x = r₂.eval x) :=
  ⟨(isDivisionPair_iff.mp h₁).1.eval_eq (isDivisionPair_iff.mp h₂).1, h₁.eval_remainder_eq h₂⟩

theorem eval_quotientPoly_add_le {n : ℕ} (p d : TropPoly n) (hd : 0 < d.numTerms)
    (x : Fin n → ℝ) : (quotientPoly p d).eval x + d.eval x ≤ p.eval x :=
  (isQuotient_iff.mp (quotientPoly_isQuotient p d hd)).1 x

theorem le_eval_quotientPoly_of_add_le {n : ℕ} {p d q' : TropPoly n} (hd : 0 < d.numTerms)
    (hq' : ∀ y : Fin n → ℝ, q'.eval y + d.eval y ≤ p.eval y) (x : Fin n → ℝ) :
    q'.eval x ≤ (quotientPoly p d).eval x :=
  (isQuotient_iff.mp (quotientPoly_isQuotient p d hd)).2 q' hq' x

@[simp] theorem eval_quotientPoly_add_sup_eval_remainderPoly {n : ℕ} (p d : TropPoly n)
    (hd : 0 < d.numTerms) (x : Fin n → ℝ) :
    ((quotientPoly p d).eval x + d.eval x) ⊔ (remainderPoly p d).eval x = p.eval x :=
  (isRemainder_iff.mp (remainderPoly_isRemainder p d hd)).1 x

theorem eval_remainderPoly_le_of_sup_eq {n : ℕ} {p d r' : TropPoly n} (hd : 0 < d.numTerms)
    (hr' : ∀ y : Fin n → ℝ, ((quotientPoly p d).eval y + d.eval y) ⊔ r'.eval y = p.eval y)
    (x : Fin n → ℝ) : (remainderPoly p d).eval x ≤ r'.eval x :=
  (isRemainder_iff.mp (remainderPoly_isRemainder p d hd)).2 r' hr' x

theorem eval_remainderPoly_le {n : ℕ} (p d : TropPoly n) (hd : 0 < d.numTerms) (x : Fin n → ℝ) :
    (remainderPoly p d).eval x ≤ p.eval x :=
  le_sup_right.trans_eq (eval_quotientPoly_add_sup_eval_remainderPoly p d hd x)

theorem remainderPoly_term_mem_range {n : ℕ} (p d : TropPoly n)
    (k : Fin (remainderPoly p d).numTerms) :
    ∃ i : Fin p.numTerms, (remainderPoly p d).slope k = p.slope i ∧
      (remainderPoly p d).intercept k = p.intercept i := by
  by_cases hp : 0 < p.numTerms
  · by_cases hd : 0 < d.numTerms
    · let I := activeRemainderIndices p d (quotientPoly p d) (chosenCellInteriorPoints p d)
      have hr : remainderPoly p d = remainderFromIndices p I := by simp [remainderPoly, hp, hd, I]
      rcases p with ⟨mp, sp, ip⟩
      revert k; rw [hr]; intro k; exact ⟨(I.equivFin.symm k : Fin mp), rfl, rfl⟩
    · have h0 : (remainderPoly p d).numTerms = 0 := by simp [remainderPoly, hp, hd]
      exact (Nat.not_lt_zero k.1 (h0 ▸ k.2)).elim
  · have h0 : (remainderPoly p d).numTerms = 0 := by simp [remainderPoly, hp]
    exact (Nat.not_lt_zero k.1 (h0 ▸ k.2)).elim

theorem IsQuotient.eval_eq_quotientPoly {n : ℕ} {p d q : TropPoly n} (hd : 0 < d.numTerms)
    (hq : IsQuotient p d q) (x : Fin n → ℝ) : q.eval x = (quotientPoly p d).eval x :=
  hq.eval_eq (quotientPoly_isQuotient p d hd) x

theorem IsDivisionPair.eval_eq_remainderPoly {n : ℕ} {p d q r : TropPoly n} (hd : 0 < d.numTerms)
    (h : IsDivisionPair p d q r) (x : Fin n → ℝ) : r.eval x = (remainderPoly p d).eval x :=
  h.eval_remainder_eq (isDivisionPair_quotientPoly_remainderPoly p d hd) x

/-! ### 5. Worked Examples in 1D and 2D -/

private lemma evalReal_le_iff {n : ℕ} (p : TropPoly n) (hp : 0 < p.numTerms) (x : Fin n → ℝ)
    (c : ℝ) :
    p.evalReal hp x ≤ c ↔ ∀ i : Fin p.numTerms, dotProduct (p.slope i) x + p.intercept i ≤ c := by
  rw [TropPoly.evalReal_def, Finset.sup'_le_iff]; simp

private lemma eq_vec1 (v : Fin 1 → ℝ) : v = ![v 0] := by ext k; rw [Subsingleton.elim k 0]; rfl
private lemma eq_vec2 (v : Fin 2 → ℝ) : v = ![v 0, v 1] := by ext k; fin_cases k <;> rfl
private lemma dot_fin2 (a v : Fin 2 → ℝ) : dotProduct a v = a 0 * v 0 + a 1 * v 1 := by
  simp [dotProduct, Fin.sum_univ_two]
private lemma term_val_le_evalReal {n : ℕ} (p : TropPoly n) (hp : 0 < p.numTerms)
    (k : Fin p.numTerms) (x : Fin n → ℝ) (val : ℝ)
    (hval : dotProduct (p.slope k) x + p.intercept k = val) : val ≤ p.evalReal hp x :=
  hval ▸ p.term_le_evalReal hp k x
private lemma slope_nonpos_of_bdd {m c : ℝ} (hc : c ≤ 0) (h : ∀ t : ℝ, 0 < t → m * t + c ≤ 0) :
    m ≤ 0 := by
  by_contra hm; push Not at hm
  have h1 := h ((1 - c) / m) (div_pos (by linarith) hm)
  have h2 : m * ((1 - c) / m) = 1 - c := mul_div_cancel₀ _ hm.ne'
  linarith

/-- One-dimensional dividend `p(x) = max(-2x - 1, 1, x + 1, 3x - 3)`. -/
@[expose] def ex1_p : TropPoly 1 := ⟨4, ![![-2], ![0], ![1], ![3]], ![-1, 1, 1, -3]⟩
/-- One-dimensional divisor `d(x) = max(x, 2x - 1)`. -/
@[expose] def ex1_d : TropPoly 1 := ⟨2, ![![1], ![2]], ![0, -1]⟩
/-- One-dimensional quotient `q(x) = max(-3x - 1, 1 - x, -0.5x + 1, x - 2)`. -/
@[expose] noncomputable def ex1_q : TropPoly 1 :=
  ⟨4, ![![-3], ![-1], ![-1 / 2], ![1]], ![-1, 1, 1, -2]⟩
/-- One-dimensional remainder `r(x) = x + 1`. -/
@[expose] def ex1_r : TropPoly 1 := TropPoly.monomial ![1] 1

theorem ex1_printed_first_term_not_le :
    ¬ ((TropPoly.monomial ![-3] 1).eval ![-1] + ex1_d.eval ![-1] ≤ ex1_p.eval ![-1]) := by
  have hd : 0 < ex1_d.numTerms := Nat.zero_lt_succ _
  have hp : 0 < ex1_p.numTerms := Nat.zero_lt_succ _
  rw [TropPoly.eval_monomial, ← ex1_d.coe_evalReal hd ![-1], ← ex1_p.coe_evalReal hp ![-1],
    ← WithBot.coe_add, WithBot.coe_le_coe]
  have hd_lb := term_val_le_evalReal ex1_d hd ⟨0, by decide⟩ ![-1] (-1) (by simp [ex1_d])
  have hp_ub := (evalReal_le_iff ex1_p hp ![-1] 1).mpr fun i ↦ by
    fin_cases i <;> simp [ex1_p] <;> norm_num
  have hmon : dotProduct ![-3] ![-1] + (1 : ℝ) = 4 := by simp; norm_num
  rw [hmon]; linarith

private lemma ex1_add_le_and_coincide (v : Fin 1 → ℝ) :
    ex1_q.eval v + ex1_d.eval v ≤ ex1_p.eval v ∧
      ((v 0 ≤ 0 ∨ 2 ≤ v 0) → ex1_q.eval v + ex1_d.eval v = ex1_p.eval v) := by
  have hp : 0 < ex1_p.numTerms := Nat.zero_lt_succ _
  have hd : 0 < ex1_d.numTerms := Nat.zero_lt_succ _
  have hq : 0 < ex1_q.numTerms := Nat.zero_lt_succ _
  let x := v 0; rw [eq_vec1 v]
  change ex1_q.eval ![x] + ex1_d.eval ![x] ≤ ex1_p.eval ![x] ∧
    ((x ≤ 0 ∨ 2 ≤ x) → ex1_q.eval ![x] + ex1_d.eval ![x] = ex1_p.eval ![x])
  have hp0 := term_val_le_evalReal ex1_p hp ⟨0, by decide⟩ ![x] (-2 * x - 1)
    (by simp [ex1_p]; ring)
  have hp1 := term_val_le_evalReal ex1_p hp ⟨1, by decide⟩ ![x] 1 (by simp [ex1_p])
  have hp2 := term_val_le_evalReal ex1_p hp ⟨2, by decide⟩ ![x] (x + 1) (by simp [ex1_p])
  have hp3 := term_val_le_evalReal ex1_p hp ⟨3, by decide⟩ ![x] (3 * x - 3)
    (by simp [ex1_p]; ring)
  have hq0 := term_val_le_evalReal ex1_q hq ⟨0, by decide⟩ ![x] (-3 * x - 1)
    (by simp [ex1_q]; ring)
  have hq1 := term_val_le_evalReal ex1_q hq ⟨1, by decide⟩ ![x] (1 - x) (by simp [ex1_q]; ring)
  have hq3 := term_val_le_evalReal ex1_q hq ⟨3, by decide⟩ ![x] (x - 2) (by simp [ex1_q]; ring)
  have hd0 := term_val_le_evalReal ex1_d hd ⟨0, by decide⟩ ![x] x (by simp [ex1_d])
  have hd1 := term_val_le_evalReal ex1_d hd ⟨1, by decide⟩ ![x] (2 * x - 1)
    (by simp [ex1_d]; ring)
  have hqd_le : ex1_q.evalReal hq ![x] + ex1_d.evalReal hd ![x] ≤ ex1_p.evalReal hp ![x] := by
    obtain ⟨j, hj⟩ := ex1_d.exists_term_eq_evalReal hd ![x]
    obtain ⟨k, hk⟩ := ex1_q.exists_term_eq_evalReal hq ![x]; rw [← hj, ← hk]
    rcases le_total x (-1) with h1 | h1
    · fin_cases j <;> fin_cases k <;> simp [ex1_d, ex1_q] <;> linarith
    rcases le_total x 0 with h0 | h0
    · fin_cases j <;> fin_cases k <;> simp [ex1_d, ex1_q] <;> linarith
    rcases le_total x 2 with h2 | h2 <;>
      fin_cases j <;> fin_cases k <;> simp [ex1_d, ex1_q] <;> linarith
  have hcoe_le : ex1_q.eval ![x] + ex1_d.eval ![x] ≤ ex1_p.eval ![x] := by
    rw [← ex1_q.coe_evalReal hq ![x], ← ex1_d.coe_evalReal hd ![x], ← ex1_p.coe_evalReal hp ![x],
      ← WithBot.coe_add, WithBot.coe_le_coe]; exact hqd_le
  refine ⟨hcoe_le, fun hside ↦ le_antisymm hcoe_le ?_⟩
  rw [← ex1_q.coe_evalReal hq ![x], ← ex1_d.coe_evalReal hd ![x], ← ex1_p.coe_evalReal hp ![x],
    ← WithBot.coe_add, WithBot.coe_le_coe]
  obtain ⟨i, hi⟩ := ex1_p.exists_term_eq_evalReal hp ![x]; rw [← hi]
  rcases hside with hx0 | hx2
  · rcases le_total x (-1) with hx1 | hx1 <;> fin_cases i <;> simp [ex1_p] <;> linarith
  · fin_cases i <;> simp [ex1_p] <;> linarith

theorem ex1_isQuotient : IsQuotient ex1_p ex1_d ex1_q := by
  have hd : 0 < ex1_d.numTerms := Nat.zero_lt_succ _
  have hq : 0 < ex1_q.numTerms := Nat.zero_lt_succ _
  rw [isQuotient_iff]; refine ⟨fun v ↦ (ex1_add_le_and_coincide v).1, fun q' hq' v ↦ ?_⟩
  rcases eq_or_ne q'.numTerms 0 with hq'0 | hq'_ne
  · simp [TropPoly.eval_eq_bot_iff.mpr hq'0]
  · have hq'_pos : 0 < q'.numTerms := Nat.pos_of_ne_zero hq'_ne
    have hle_sides : ∀ u : Fin 1 → ℝ, (u 0 ≤ 0 ∨ 2 ≤ u 0) →
        q'.evalReal hq'_pos u ≤ ex1_q.evalReal hq u := fun u hu ↦ by
      have h1 := (hq' u).trans_eq ((ex1_add_le_and_coincide u).2 hu).symm
      rw [← q'.coe_evalReal hq'_pos u, ← ex1_q.coe_evalReal hq u, ← ex1_d.coe_evalReal hd u,
        ← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_le_coe] at h1; linarith
    rw [← q'.coe_evalReal hq'_pos v, ← ex1_q.coe_evalReal hq v, WithBot.coe_le_coe]
    by_cases hv_mid : 0 ≤ v 0 ∧ v 0 ≤ 2
    · let t : ℝ := v 0 / 2
      have ht0 : 0 ≤ t := by dsimp [t]; linarith
      have ht1 : 0 ≤ 1 - t := by dsimp [t]; linarith
      have hv_eq : v = (1 - t) • ![0] + t • ![2] := by
        ext k; rw [Subsingleton.elim k 0]
        simp only [Pi.add_apply, Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul, t]; ring
      have hconv := (q'.convexOn_evalReal hq'_pos).2 (Set.mem_univ ![0]) (Set.mem_univ ![2])
        ht1 ht0 (sub_add_cancel 1 t)
      rw [← hv_eq] at hconv; simp only [smul_eq_mul] at hconv
      have h0 := (hle_sides ![0] (Or.inl le_rfl)).trans
        ((evalReal_le_iff ex1_q hq ![0] 1).mpr fun k ↦ by fin_cases k <;> simp [ex1_q]; norm_num)
      have h2 := (hle_sides ![2] (Or.inr le_rfl)).trans
        ((evalReal_le_iff ex1_q hq ![2] 0).mpr fun k ↦ by fin_cases k <;> simp [ex1_q]; norm_num)
      have hq_mid : -(1 / 2) * v 0 + 1 ≤ ex1_q.evalReal hq v := by
        let x := v 0; rw [eq_vec1 v]
        exact term_val_le_evalReal ex1_q hq ⟨2, by decide⟩ ![x] (-(1 / 2) * x + 1)
          (by simp [ex1_q]; ring)
      have hmul0 := mul_le_mul_of_nonneg_left h0 ht1
      have hmul2 := mul_le_mul_of_nonneg_left h2 ht0
      dsimp [t] at hconv hmul0 hmul2; linarith
    · refine hle_sides v ?_; push Not at hv_mid
      exact (lt_or_ge (v 0) 0).elim (fun h ↦ Or.inl h.le) (fun h ↦ Or.inr (hv_mid h).le)

theorem ex1_isRemainder : IsRemainder ex1_p ex1_d ex1_q ex1_r := by
  have hp : 0 < ex1_p.numTerms := Nat.zero_lt_succ _
  have hd : 0 < ex1_d.numTerms := Nat.zero_lt_succ _
  have hq : 0 < ex1_q.numTerms := Nat.zero_lt_succ _
  rw [isRemainder_iff]; refine ⟨fun v ↦ ?_, fun r' hr' v ↦ ?_⟩
  · have hr_le : ex1_r.eval v ≤ ex1_p.eval v := by
      rw [eq_vec1 v, ex1_r, TropPoly.eval_monomial, ← ex1_p.coe_evalReal hp ![v 0],
        WithBot.coe_le_coe]
      exact term_val_le_evalReal ex1_p hp ⟨2, by decide⟩ ![v 0] (dotProduct ![1] ![v 0] + 1)
        (by simp [ex1_p])
    refine le_antisymm (sup_le (ex1_add_le_and_coincide v).1 hr_le) ?_
    by_cases hv : 0 ≤ v 0 ∧ v 0 ≤ 2
    · refine le_sup_of_le_right ?_
      rw [eq_vec1 v, ex1_r, TropPoly.eval_monomial, ← ex1_p.coe_evalReal hp ![v 0],
        WithBot.coe_le_coe]
      have hmon : dotProduct ![1] ![v 0] + 1 = v 0 + 1 := by simp
      rw [hmon]; exact (evalReal_le_iff ex1_p hp ![v 0] (v 0 + 1)).mpr fun i ↦ by
        fin_cases i <;> simp [ex1_p] <;> linarith [hv.1, hv.2]
    · have hside : v 0 ≤ 0 ∨ 2 ≤ v 0 := by
        push Not at hv
        exact (lt_or_ge (v 0) 0).elim (fun h ↦ Or.inl h.le) (fun h ↦ Or.inr (hv h).le)
      exact ((ex1_add_le_and_coincide v).2 hside).symm ▸ le_sup_left
  · rw [eq_vec1 v, ex1_r, TropPoly.eval_monomial]
    let i2 : Fin ex1_p.numTerms := ⟨2, by decide⟩
    have hx₀_eq : ex1_p.evalReal hp ![1] =
        dotProduct (ex1_p.slope i2) ![1] + ex1_p.intercept i2 := by
      have h_ub := (evalReal_le_iff ex1_p hp ![1] 2).mpr fun i ↦ by
        fin_cases i <;> simp [ex1_p] <;> norm_num
      have h_lb := term_val_le_evalReal ex1_p hp ⟨2, by decide⟩ ![1] 2 (by simp [ex1_p]; norm_num)
      have h_term : dotProduct (ex1_p.slope i2) ![1] + ex1_p.intercept i2 = 2 := by
        simp [ex1_p, i2]; norm_num
      linarith
    have hx₀_lt : ex1_d.eval ![1] + ex1_q.eval ![1] < ex1_p.eval ![1] := by
      rw [← ex1_d.coe_evalReal hd ![1], ← ex1_q.coe_evalReal hq ![1],
        ← ex1_p.coe_evalReal hp ![1], ← WithBot.coe_add, WithBot.coe_lt_coe]
      have hd1 := (evalReal_le_iff ex1_d hd ![1] 1).mpr fun j ↦ by
        fin_cases j <;> simp [ex1_d]; norm_num
      have hq1 := (evalReal_le_iff ex1_q hq ![1] (1 / 2)).mpr fun k ↦ by
        fin_cases k <;> simp [ex1_q] <;> norm_num
      have hp1 := term_val_le_evalReal ex1_p hp ⟨2, by decide⟩ ![1] 2 (by simp [ex1_p]; norm_num)
      linarith
    simpa [ex1_p, i2] using term_le_of_sup_eq_of_lt hp hd i2 hx₀_eq hx₀_lt hr' ![v 0]

/-- Two-dimensional dividend `p(x, y) = max(0, 3x + 3y, 6x)`. -/
@[expose] def ex2_p : TropPoly 2 := ⟨3, ![![0, 0], ![3, 3], ![6, 0]], ![0, 0, 0]⟩
/-- Two-dimensional divisor `d(x, y) = max(x, x + y, 2x + y)`. -/
@[expose] def ex2_d : TropPoly 2 := ⟨3, ![![1, 0], ![1, 1], ![2, 1]], ![0, 0, 0]⟩
/-- Two-dimensional quotient `q(x, y) = max(1.5x + 1.5y, 3x, 0)`. -/
@[expose] noncomputable def ex2_q : TropPoly 2 :=
  ⟨3, ![![3 / 2, 3 / 2], ![3, 0], ![0, 0]], ![0, 0, 0]⟩
/-- Reduced 6-term representation `max(x, x + y, 2.5x + 2.5y, 3.5x + 2.5y, 5x + y, 4x)` of
`d(x, y) + q(x, y)`. -/
@[expose] noncomputable def ex2_sum : TropPoly 2 :=
  ⟨6, ![![1, 0], ![1, 1], ![5 / 2, 5 / 2], ![7 / 2, 5 / 2], ![5, 1], ![4, 0]],
    ![0, 0, 0, 0, 0, 0]⟩

theorem ex2_add_eval_eq (v : Fin 2 → ℝ) : (ex2_d.add ex2_q).eval v = ex2_sum.eval v := by
  have hd : 0 < ex2_d.numTerms := Nat.zero_lt_succ _
  have hq : 0 < ex2_q.numTerms := Nat.zero_lt_succ _
  have hs : 0 < ex2_sum.numTerms := Nat.zero_lt_succ _
  let x := v 0; let y := v 1
  rw [eq_vec2 v]; change (ex2_d.add ex2_q).eval ![x, y] = ex2_sum.eval ![x, y]
  rw [TropPoly.eval_add, ← ex2_d.coe_evalReal hd ![x, y], ← ex2_q.coe_evalReal hq ![x, y],
    ← ex2_sum.coe_evalReal hs ![x, y], ← WithBot.coe_add, WithBot.coe_inj]
  obtain ⟨j, hj⟩ := ex2_d.exists_term_eq_evalReal hd ![x, y]
  obtain ⟨k, hk⟩ := ex2_q.exists_term_eq_evalReal hq ![x, y]
  refine le_antisymm ?_ ((evalReal_le_iff ex2_sum hs ![x, y] _).mpr fun m ↦ ?_)
  · rw [← hj, ← hk]
    have h0 := term_val_le_evalReal ex2_sum hs ⟨0, by decide⟩ ![x, y] x (by simp [ex2_sum])
    have h1 := term_val_le_evalReal ex2_sum hs ⟨1, by decide⟩ ![x, y] (x + y) (by simp [ex2_sum])
    have h2 := term_val_le_evalReal ex2_sum hs ⟨2, by decide⟩ ![x, y] (5 / 2 * x + 5 / 2 * y)
      (by simp [ex2_sum])
    have h3 := term_val_le_evalReal ex2_sum hs ⟨3, by decide⟩ ![x, y] (7 / 2 * x + 5 / 2 * y)
      (by simp [ex2_sum])
    have h4 := term_val_le_evalReal ex2_sum hs ⟨4, by decide⟩ ![x, y] (5 * x + y)
      (by simp [ex2_sum])
    have h5 := term_val_le_evalReal ex2_sum hs ⟨5, by decide⟩ ![x, y] (4 * x) (by simp [ex2_sum])
    fin_cases j <;> fin_cases k <;> simp [ex2_d, ex2_q] <;> linarith
  · have hd0 := term_val_le_evalReal ex2_d hd ⟨0, by decide⟩ ![x, y] x (by simp [ex2_d])
    have hd1 := term_val_le_evalReal ex2_d hd ⟨1, by decide⟩ ![x, y] (x + y) (by simp [ex2_d])
    have hd2 := term_val_le_evalReal ex2_d hd ⟨2, by decide⟩ ![x, y] (2 * x + y) (by simp [ex2_d])
    have hq0 := term_val_le_evalReal ex2_q hq ⟨0, by decide⟩ ![x, y] (3 / 2 * x + 3 / 2 * y)
      (by simp [ex2_q])
    have hq1 := term_val_le_evalReal ex2_q hq ⟨1, by decide⟩ ![x, y] (3 * x) (by simp [ex2_q])
    have hq2 := term_val_le_evalReal ex2_q hq ⟨2, by decide⟩ ![x, y] 0 (by simp [ex2_q])
    fin_cases m <;> simp [ex2_sum] <;> linarith

theorem ex2_isQuotient : IsQuotient ex2_p ex2_d ex2_q := by
  have hp : 0 < ex2_p.numTerms := Nat.zero_lt_succ _
  have hd : 0 < ex2_d.numTerms := Nat.zero_lt_succ _
  have hq : 0 < ex2_q.numTerms := Nat.zero_lt_succ _
  have hs : 0 < ex2_sum.numTerms := Nat.zero_lt_succ _
  rw [isQuotient_iff]; refine ⟨fun v ↦ ?_, fun q' hq' v ↦ ?_⟩
  · let x := v 0; let y := v 1
    rw [eq_vec2 v]; change ex2_q.eval ![x, y] + ex2_d.eval ![x, y] ≤ ex2_p.eval ![x, y]
    rw [add_comm, ← TropPoly.eval_add, ex2_add_eval_eq, ← ex2_sum.coe_evalReal hs ![x, y],
      ← ex2_p.coe_evalReal hp ![x, y], WithBot.coe_le_coe]
    have hp0 := term_val_le_evalReal ex2_p hp ⟨0, by decide⟩ ![x, y] 0 (by simp [ex2_p])
    have hp1 := term_val_le_evalReal ex2_p hp ⟨1, by decide⟩ ![x, y] (3 * x + 3 * y)
      (by simp [ex2_p])
    have hp2 := term_val_le_evalReal ex2_p hp ⟨2, by decide⟩ ![x, y] (6 * x) (by simp [ex2_p])
    exact (evalReal_le_iff ex2_sum hs ![x, y] _).mpr fun m ↦ by
      fin_cases m <;> simp [ex2_sum] <;> linarith
  · rcases eq_or_ne q'.numTerms 0 with hq'0 | hq'_ne
    · simp [TropPoly.eval_eq_bot_iff.mpr hq'0]
    · have hq'_pos : 0 < q'.numTerms := Nat.pos_of_ne_zero hq'_ne
      let vx := v 0; let vy := v 1
      rw [eq_vec2 v]; change q'.eval ![vx, vy] ≤ ex2_q.eval ![vx, vy]
      rw [← q'.coe_evalReal hq'_pos ![vx, vy], ← ex2_q.coe_evalReal hq ![vx, vy],
        WithBot.coe_le_coe]
      refine (evalReal_le_iff q' hq'_pos ![vx, vy] _).mpr fun k ↦ ?_
      let a := q'.slope k 0; let b := q'.slope k 1; let c := q'.intercept k
      have hbound : ∀ x y : ℝ,
          (a * x + b * y + c) + ex2_d.evalReal hd ![x, y] ≤ ex2_p.evalReal hp ![x, y] := by
        intro x y; have h := hq' ![x, y]
        rw [← q'.coe_evalReal hq'_pos ![x, y], ← ex2_d.coe_evalReal hd ![x, y],
          ← ex2_p.coe_evalReal hp ![x, y], ← WithBot.coe_add, WithBot.coe_le_coe] at h
        have hk := q'.term_le_evalReal hq'_pos k ![x, y]
        rw [dot_fin2] at hk; simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hk
        dsimp [a, b, c]; linarith
      have hc : c ≤ 0 := by
        have hd0 := term_val_le_evalReal ex2_d hd ⟨0, by decide⟩ ![0, 0] 0 (by simp [ex2_d])
        have hp0 := (evalReal_le_iff ex2_p hp ![0, 0] 0).mpr fun i ↦ by
          fin_cases i <;> simp [ex2_p]
        linarith [hbound 0 0]
      have hb : -b ≤ 0 := slope_nonpos_of_bdd hc fun t ht ↦ by
        have hd_t := term_val_le_evalReal ex2_d hd ⟨0, by decide⟩ ![0, -t] 0 (by simp [ex2_d])
        have hp_t := (evalReal_le_iff ex2_p hp ![0, -t] 0).mpr fun i ↦ by
          fin_cases i <;> simp [ex2_p]; linarith
        linarith [hbound 0 (-t)]
      have hba : b - a ≤ 0 := slope_nonpos_of_bdd hc fun t ht ↦ by
        have hd_t := term_val_le_evalReal ex2_d hd ⟨1, by decide⟩ ![-t, t] 0 (by simp [ex2_d])
        have hp_t := (evalReal_le_iff ex2_p hp ![-t, t] 0).mpr fun i ↦ by
          fin_cases i <;> simp [ex2_p]; linarith
        linarith [hbound (-t) t]
      have hab3 : a + b - 3 ≤ 0 := slope_nonpos_of_bdd hc fun t ht ↦ by
        have hd_t := term_val_le_evalReal ex2_d hd ⟨2, by decide⟩ ![t, t] (3 * t)
          (by simp [ex2_d]; ring)
        have hp_t := (evalReal_le_iff ex2_p hp ![t, t] (6 * t)).mpr fun i ↦ by
          fin_cases i <;> simp [ex2_p] <;> linarith
        linarith [hbound t t]
      have hq0 := term_val_le_evalReal ex2_q hq ⟨0, by decide⟩ ![vx, vy] (3 / 2 * vx + 3 / 2 * vy)
        (by simp [ex2_q])
      have hq1 := term_val_le_evalReal ex2_q hq ⟨1, by decide⟩ ![vx, vy] (3 * vx)
        (by simp [ex2_q])
      have hq2 := term_val_le_evalReal ex2_q hq ⟨2, by decide⟩ ![vx, vy] 0 (by simp [ex2_q])
      rw [dot_fin2]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      change a * vx + b * vy + c ≤ ex2_q.evalReal hq ![vx, vy]
      have hw1 := mul_le_mul_of_nonneg_left hq0 (by linarith : 0 ≤ 2 / 3 * b)
      have hw2 := mul_le_mul_of_nonneg_left hq1 (by linarith : 0 ≤ (a - b) / 3)
      have hw3 := mul_nonneg (by linarith : 0 ≤ 1 - (a + b) / 3) hq2
      linarith

theorem ex2_isRemainder : IsRemainder ex2_p ex2_d ex2_q ex2_p := by
  have hp : 0 < ex2_p.numTerms := Nat.zero_lt_succ _
  have hd : 0 < ex2_d.numTerms := Nat.zero_lt_succ _
  have hs : 0 < ex2_sum.numTerms := Nat.zero_lt_succ _
  rw [isRemainder_iff]
  refine ⟨fun v ↦ sup_eq_right.mpr ((isQuotient_iff.mp ex2_isQuotient).1 v), fun r' hr' v ↦ ?_⟩
  rw [TropPoly.eval_def]; refine Finset.sup_le fun i _ ↦ ?_
  have hcheck : ∀ (idx : Fin ex2_p.numTerms) (x₀ : Fin 2 → ℝ),
      ex2_p.evalReal hp x₀ ≤ dotProduct (ex2_p.slope idx) x₀ + ex2_p.intercept idx →
      ex2_sum.evalReal hs x₀ < dotProduct (ex2_p.slope idx) x₀ + ex2_p.intercept idx →
      ((dotProduct (ex2_p.slope idx) v + ex2_p.intercept idx : ℝ) : WithBot ℝ) ≤ r'.eval v := by
    intro idx x₀ hpub hslt
    have hpeq := le_antisymm hpub (ex2_p.term_le_evalReal hp idx x₀)
    refine term_le_of_sup_eq_of_lt hp hd idx hpeq ?_ hr' v
    rw [← TropPoly.eval_add, ex2_add_eval_eq, ← ex2_sum.coe_evalReal hs x₀,
      ← ex2_p.coe_evalReal hp x₀, WithBot.coe_lt_coe, hpeq]
    exact hslt
  fin_cases i
  · exact hcheck ⟨0, by decide⟩ ![-1, -1]
      ((evalReal_le_iff ex2_p hp ![-1, -1] _).mpr fun k ↦ by fin_cases k <;> simp [ex2_p])
      ((evalReal_le_iff ex2_sum hs ![-1, -1] (-1)).mpr
        (fun m ↦ by fin_cases m <;> simp [ex2_sum]; norm_num) |>.trans_lt (by simp [ex2_p]))
  · exact hcheck ⟨1, by decide⟩ ![1, 2]
      ((evalReal_le_iff ex2_p hp ![1, 2] _).mpr fun k ↦ by
        fin_cases k <;> simp [ex2_p] <;> norm_num)
      ((evalReal_le_iff ex2_sum hs ![1, 2] (17 / 2)).mpr
        (fun m ↦ by fin_cases m <;> simp [ex2_sum] <;> norm_num) |>.trans_lt
        (by simp [ex2_p]; norm_num))
  · exact hcheck ⟨2, by decide⟩ ![2, -1]
      ((evalReal_le_iff ex2_p hp ![2, -1] _).mpr fun k ↦ by
        fin_cases k <;> simp [ex2_p]; norm_num)
      ((evalReal_le_iff ex2_sum hs ![2, -1] 9).mpr
        (fun m ↦ by fin_cases m <;> simp [ex2_sum] <;> norm_num) |>.trans_lt
        (by simp [ex2_p]; norm_num))

end Papers.arxiv_2306_15157
