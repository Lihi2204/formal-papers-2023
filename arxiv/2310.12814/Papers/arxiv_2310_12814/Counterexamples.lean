module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bishal Sonar, Satyam Guragain, Ravi
   Srivastava, "On Spectrum of Neighbourhood Corona Product of Signed Graphs", arXiv:2310.12814v1,
   https://arxiv.org/abs/2310.12814v1, DOI: https://doi.org/10.1007/978-981-97-6798-4_7. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_12814.Examples
public import Mathlib.Combinatorics.SimpleGraph.Sum

/-!
# Concrete Counterexamples Documenting Source Discrepancies and Sharpness

This module provides explicit finite signed-graph counterexamples certifying every mathematical
discrepancy in `arXiv:2310.12814v1` recorded in `README.md#formalization-notes`:

1. **Necessity of `IsMarkConsistent G₁ σ₁ μ₁`** in the general Schur factorizations, co-regular
   specializations, and left cospectrality constructions: `(C₄, cycleFourAltSig, -1)` and
   `(C₄, +, +1)` are connected, `2`-regular, balanced, and mutually `A`/`Q`/`L`-cospectral, yet
   their neighbourhood corona products with `(P₂, +, +1)` fail to be `A`/`Q`/`L`-cospectral
   (`tr(M⁴)` diverges: `360 ≠ 616`, `13152 ≠ 13408`, `11616 ≠ 11872`), and the true characteristic
   polynomials of `(C₄, cycleFourAltSig, -1) * (P₂, +, +1)` differ from the eigenvalue-only Schur
   products.
2. **Necessity of `IsRegularOfDegree`** in left `Q`- and `L`-cospectrality:
   - `K₁,₃` vs `K₁ ⊔ K₃` (both all-positive, balanced, mark-consistent) are `Q`-cospectral via a
     rational orthogonal involution, yet `(K₁,₃ * K₁)` and `((K₁ ⊔ K₃) * K₁)` have distinct `Q`-cube
     traces (`450 ≠ 420`).
   - Two non-regular `6`-vertex graphs (all-positive, balanced, mark-consistent) are `L`-cospectral
     via a rational Householder reflection, yet their products with `K₁` have distinct `L`-cube
     traces (`1452 ≠ 1422`).
3. **Co-regular `Q`/`L` pole and multiplicity witnesses**:
   - In `(C₃, +, +1) * (K₂ ⊔ K₂, +, +1)`, `2r₂ + k₂ = 3` is absent from both `S(Q)` and `S(L)`
     (replaced by `r₁ + r₂ + k₂ = 4` and `r₁ + r₂ - k₂ = 2`, each of multiplicity `3`).
   - On the `(2, -2)`-co-regular signed graph `(K₃ ⊔ K₃, -, +1)`, `r₂ + k₂ = 0` has `L`-multiplicity
     `0` while `r₂ - k₂ = 4` has `L`-multiplicity `2`.
4. **Star `L`-coronal, star `Q`/`L` cubic, canonical-marking net-regular, and non-canonical
   second-factor marking witnesses**: refutes `+2nμ(v₁)` on signed `K₁,₂`, refutes `nr₁` and
   `+2nμ₂(v₁)` in the star `Q`/`L` cubics, certifies that `1`-net-regularity fails to yield
   `n / (X - k)` even under canonical marking on a `6`-vertex tree, and exhibits non-canonical
   second-factor marking failure on `(P₂, +, ![1, -1])`.

## Main declarations

* `Papers.arxiv_2310_12814.not_areACospectral_cycleFour_nbhdCorona_pathTwo`
* `Papers.arxiv_2310_12814.not_areQCospectral_cycleFour_nbhdCorona_pathTwo`
* `Papers.arxiv_2310_12814.not_areLCospectral_cycleFour_nbhdCorona_pathTwo`
* `Papers.arxiv_2310_12814.thm1_to_3_unconditional_counterexample`
* `Papers.arxiv_2310_12814.cor2i_irregular_Q_counterexample`
* `Papers.arxiv_2310_12814.cor3i_irregular_L_counterexample`
* `Papers.arxiv_2310_12814.prop3_prop5_pole_counterexample`
* `Papers.arxiv_2310_12814.prop5_multiplicity_zero_witness`
* `Papers.arxiv_2310_12814.lemma6_star_L_coronal_counterexample`
* `Papers.arxiv_2310_12814.prop4_prop6_star_QL_cubic_counterexample`
* `Papers.arxiv_2310_12814.lemma1_netRegular_canonicalMark_counterexample`
* `Papers.arxiv_2310_12814.nonCanonicalMark_pathTwo_coronal_witness`

## Source correspondence

Certifies the repaired statements and hypothesis sharpness boundaries across Sections 2.2.1–2.2.3
of `arXiv:2310.12814v1` (Lemma 1, Lemma 3, Lemma 5, Lemma 6, Theorems 1–3, Propositions 1, 3, 4, 5,
6, and Corollaries 1(i), 2(i), 3(i)).

## Formalization Notes

Documents concrete finite counterexamples for each repaired identity in `arXiv:2310.12814v1`; see
`README.md#formalization-notes`.
-/

@[expose] public section

open Finset Function
open scoped Matrix Polynomial

namespace Papers.arxiv_2310_12814

/-- Decidable adjacency for disjoint unions `G ⊕g H` of decidable simple graphs. -/
local instance instDecidableRelSimpleGraphSum {V W : Type*} (G : SimpleGraph V)
    (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj] :
    DecidableRel (G ⊕g H).Adj
  | .inl u, .inl v => inferInstanceAs (Decidable (G.Adj u v))
  | .inr u, .inr v => inferInstanceAs (Decidable (H.Adj u v))
  | .inl _, .inr _ => isFalse nofun
  | .inr _, .inl _ => isFalse nofun

private lemma degree_sum_inl {V W : Type*} [Fintype V]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] (u : V)
    {inst : Fintype ((G ⊕g H).neighborSet (.inl u))} :
    @SimpleGraph.degree _ (G ⊕g H) (.inl u) inst = G.degree u := by
  have heq : @Set.toFinset _ ((G ⊕g H).neighborSet (.inl u)) inst =
      (G.neighborFinset u).map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext (v | w) <;> simp
  exact (congrArg Finset.card heq).trans (Finset.card_map _)

private lemma degree_sum_inr {V W : Type*} [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel H.Adj] (w : W)
    {inst : Fintype ((G ⊕g H).neighborSet (.inr w))} :
    @SimpleGraph.degree _ (G ⊕g H) (.inr w) inst = H.degree w := by
  have heq : @Set.toFinset _ ((G ⊕g H).neighborSet (.inr w)) inst =
      (H.neighborFinset w).map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext (v | w') <;> simp
  exact (congrArg Finset.card heq).trans (Finset.card_map _)

/-! ### 1. Missing `IsMarkConsistent` Counterexample on `C₄ * P₂` -/

section MarkConsistentCounterexample

/-- Balanced signature on `SimpleGraph.cycleGraph 4` assigning `-1` to `{0, 1}` and `{2, 3}` and
`+1` to `{1, 2}` and `{3, 0}`. -/
def cycleFourAltSig : (SimpleGraph.cycleGraph 4).EdgeLabeling ℤˣ :=
  SimpleGraph.EdgeLabeling.mk
    (fun u v _h ↦ if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
        (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) then -1 else 1)
    (fun _ _ _ ↦ by simp [or_comm, and_comm, or_left_comm])

/-- Evaluation of `cycleFourAltSig` on adjacent pairs. -/
@[simp, grind =]
theorem cycleFourAltSig_get {u v : Fin 4} (h : (SimpleGraph.cycleGraph 4).Adj u v) :
    cycleFourAltSig.get u v h =
      if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) then -1 else 1 :=
  rfl

/-- `(SimpleGraph.cycleGraph 4, cycleFourAltSig)` is balanced (potential `![1, -1, -1, 1]`). -/
theorem cycleFourAltSig_isBalanced : SimpleGraph.IsBalanced cycleFourAltSig :=
  (SimpleGraph.isBalanced_iff_exists_potential _).mpr
    ⟨![1, -1, -1, 1], fun {u v} h ↦ by fin_cases u <;> fin_cases v <;> revert h <;> decide⟩

/-- Every vertex of `(SimpleGraph.cycleGraph 4, cycleFourAltSig)` has canonical mark `-1`. -/
theorem canonicalMark_cycleFourAltSig (u : Fin 4) :
    SimpleGraph.canonicalMark cycleFourAltSig u = -1 := by
  rw [SimpleGraph.canonicalMark_eq_neg_one_pow_negDegree,
    show SimpleGraph.negDegree cycleFourAltSig u = 1 from by fin_cases u <;> decide]
  decide

/-- The canonical mark of `cycleFourAltSig` fails `IsMarkConsistent`. -/
theorem not_isMarkConsistent_cycleFourAltSig :
    ¬ IsMarkConsistent (SimpleGraph.cycleGraph 4) cycleFourAltSig
      (SimpleGraph.canonicalMark cycleFourAltSig) := by
  intro h
  have h01 := h.get_eq (by decide : (SimpleGraph.cycleGraph 4).Adj 0 1)
  rw [cycleFourAltSig_get, canonicalMark_cycleFourAltSig 0, canonicalMark_cycleFourAltSig 1] at h01
  revert h01
  decide

/-- `(SimpleGraph.cycleGraph 4, cycleFourAltSig)` is `A`-, `Q`-, and `L`-cospectral to
`(SimpleGraph.cycleGraph 4, allPositive)`. -/
theorem cycleFourAltSig_cospectral_allPositive :
    AreACospectral cycleFourAltSig (SimpleGraph.allPositiveSignature (SimpleGraph.cycleGraph 4)) ∧
      AreQCospectral cycleFourAltSig
        (SimpleGraph.allPositiveSignature (SimpleGraph.cycleGraph 4)) ∧
      AreLCospectral cycleFourAltSig
        (SimpleGraph.allPositiveSignature (SimpleGraph.cycleGraph 4)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [areACospectral_def, cycleFourAltSig_isBalanced.charpoly_signedAdjMatrix_eq,
      SimpleGraph.signedAdjMatrix_allPositive]
  · rw [areQCospectral_def, cycleFourAltSig_isBalanced.charpoly_signedSignlessLapMatrix_eq,
      SimpleGraph.signedSignlessLapMatrix_allPositive]
  · rw [areLCospectral_def, cycleFourAltSig_isBalanced.charpoly_signedLapMatrix_eq,
      SimpleGraph.signedLapMatrix_allPositive]

private lemma signedAdjMatrix_map_intCast {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] (σ : G.EdgeLabeling ℤˣ) :
    G.signedAdjMatrix σ ℝ = (G.signedAdjMatrix σ ℤ).map (Int.castRingHom ℝ) := by
  ext u v
  by_cases h : G.Adj u v <;> simp [SimpleGraph.signedAdjMatrix_apply, h]

private lemma signedSignlessLapMatrix_map_intCast {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (σ : G.EdgeLabeling ℤˣ) :
    G.signedSignlessLapMatrix σ ℝ =
      (G.signedSignlessLapMatrix σ ℤ).map (Int.castRingHom ℝ) := by
  ext u v
  by_cases huv : u = v
  · subst huv; simp [SimpleGraph.signedSignlessLapMatrix_apply_eq]
  · by_cases h : G.Adj u v <;> simp [SimpleGraph.signedSignlessLapMatrix_apply_ne, huv, h]

private lemma signedLapMatrix_map_intCast {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (σ : G.EdgeLabeling ℤˣ) :
    G.signedLapMatrix σ ℝ = (G.signedLapMatrix σ ℤ).map (Int.castRingHom ℝ) := by
  ext u v
  by_cases huv : u = v
  · subst huv; simp [SimpleGraph.signedLapMatrix_apply_eq]
  · by_cases h : G.Adj u v <;> simp [SimpleGraph.signedLapMatrix_apply_ne, huv, h]

private lemma trace_pow_map_intCast {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℤ) (k : ℕ) :
    ((M.map (Int.castRingHom ℝ)) ^ k).trace = (((M ^ k).trace : ℤ) : ℝ) := by
  have hmap : (M.map (Int.castRingHom ℝ)) ^ k = (M ^ k).map (Int.castRingHom ℝ) := by
    induction k with
    | zero =>
      ext i j; by_cases hij : i = j <;> simp [hij]
    | succ k ih =>
      rw [pow_succ, pow_succ, ih, ← Matrix.map_mul]
  rw [hmap]
  change ∑ i, ((M ^ k) i i : ℝ) = ((∑ i, (M ^ k) i i : ℤ) : ℝ)
  simp

private lemma trace_pow_four_int {V : Type*} [Fintype V] [DecidableEq V] (M : Matrix V V ℤ) :
    (M ^ 4).trace = ∑ i : V, ∑ j : V, (M * M) i j * (M * M) j i := by
  have h4 : M ^ 4 = (M * M) * (M * M) := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, sq]
  rw [h4]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]

private lemma trace_pow_three_int {V : Type*} [Fintype V] [DecidableEq V] (M : Matrix V V ℤ) :
    (M ^ 3).trace = ∑ i : V, ∑ j : V, (M * M) i j * M j i := by
  have h3 : M ^ 3 = (M * M) * M := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one, sq]
  rw [h3]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]

/-- Underlying product graph `C₄ * P₂` used in the mark-consistency counterexamples. -/
abbrev c4ProdGraph : SimpleGraph (Fin 4 ⊕ (Fin 2 × Fin 4)) :=
  nbhdCoronaGraph (SimpleGraph.cycleGraph 4) (SimpleGraph.pathGraph 2)

/-- Neighbourhood corona signature on `(C₄, cycleFourAltSig, canonicalMark) * (P₂, +, +1)`. -/
abbrev c4AltProdSig : c4ProdGraph.EdgeLabeling ℤˣ :=
  nbhdCoronaSig (SimpleGraph.cycleGraph 4) (SimpleGraph.pathGraph 2) cycleFourAltSig
    (SimpleGraph.allPositiveSignature (SimpleGraph.pathGraph 2))
    (SimpleGraph.canonicalMark cycleFourAltSig)
    (SimpleGraph.canonicalMark (SimpleGraph.allPositiveSignature (SimpleGraph.pathGraph 2)))

/-- Neighbourhood corona signature on `(C₄, +, +1) * (P₂, +, +1)`. -/
abbrev c4PosProdSig : c4ProdGraph.EdgeLabeling ℤˣ :=
  nbhdCoronaSig (SimpleGraph.cycleGraph 4) (SimpleGraph.pathGraph 2)
    (SimpleGraph.allPositiveSignature (SimpleGraph.cycleGraph 4))
    (SimpleGraph.allPositiveSignature (SimpleGraph.pathGraph 2))
    (SimpleGraph.canonicalMark (SimpleGraph.allPositiveSignature (SimpleGraph.cycleGraph 4)))
    (SimpleGraph.canonicalMark (SimpleGraph.allPositiveSignature (SimpleGraph.pathGraph 2)))

/-- `A`-cospectral `(C₄, cycleFourAltSig, canonicalMark)` and `(C₄, +, +1)` cease to be
`A`-cospectral after taking neighbourhood corona with `(P₂, +, +1)` (`tr(A⁴) = 360 ≠ 616`),
certifying the necessity of `IsMarkConsistent G₁ σ₁ μ₁` in `areACospectral_nbhdCorona_left`. -/
theorem not_areACospectral_cycleFour_nbhdCorona_pathTwo :
    ¬ AreACospectral c4AltProdSig c4PosProdSig := by
  intro hcos
  have hne : (c4ProdGraph.signedAdjMatrix c4AltProdSig ℝ ^ 4).trace ≠
      (c4ProdGraph.signedAdjMatrix c4PosProdSig ℝ ^ 4).trace := by
    rw [signedAdjMatrix_map_intCast, signedAdjMatrix_map_intCast, trace_pow_map_intCast,
      trace_pow_map_intCast, ne_eq, Int.cast_inj, trace_pow_four_int, trace_pow_four_int]
    decide
  exact hne (trace_pow_eq_of_charpoly_eq (c4ProdGraph.isHermitian_signedAdjMatrix _ ℝ)
    (c4ProdGraph.isHermitian_signedAdjMatrix _ ℝ) ((areACospectral_def _ _).mp hcos) 4)

/-- `Q`-cospectral `(C₄, cycleFourAltSig, canonicalMark)` and `(C₄, +, +1)` cease to be
`Q`-cospectral after taking neighbourhood corona with `(P₂, +, +1)` (`tr(Q⁴) = 13152 ≠ 13408`),
certifying the necessity of `IsMarkConsistent G₁ σ₁ μ₁` in `areQCospectral_nbhdCorona_left`. -/
theorem not_areQCospectral_cycleFour_nbhdCorona_pathTwo :
    ¬ AreQCospectral c4AltProdSig c4PosProdSig := by
  intro hcos
  have hne : (c4ProdGraph.signedSignlessLapMatrix c4AltProdSig ℝ ^ 4).trace ≠
      (c4ProdGraph.signedSignlessLapMatrix c4PosProdSig ℝ ^ 4).trace := by
    rw [signedSignlessLapMatrix_map_intCast, signedSignlessLapMatrix_map_intCast,
      trace_pow_map_intCast, trace_pow_map_intCast, ne_eq, Int.cast_inj,
      trace_pow_four_int, trace_pow_four_int]
    decide
  exact hne (trace_pow_eq_of_charpoly_eq (c4ProdGraph.isHermitian_signedSignlessLapMatrix _ ℝ)
    (c4ProdGraph.isHermitian_signedSignlessLapMatrix _ ℝ) ((areQCospectral_def _ _).mp hcos) 4)

/-- `L`-cospectral `(C₄, cycleFourAltSig, canonicalMark)` and `(C₄, +, +1)` cease to be
`L`-cospectral after taking neighbourhood corona with `(P₂, +, +1)` (`tr(L⁴) = 11616 ≠ 11872`),
certifying the necessity of `IsMarkConsistent G₁ σ₁ μ₁` in `areLCospectral_nbhdCorona_left`. -/
theorem not_areLCospectral_cycleFour_nbhdCorona_pathTwo :
    ¬ AreLCospectral c4AltProdSig c4PosProdSig := by
  intro hcos
  have hne : (c4ProdGraph.signedLapMatrix c4AltProdSig ℝ ^ 4).trace ≠
      (c4ProdGraph.signedLapMatrix c4PosProdSig ℝ ^ 4).trace := by
    rw [signedLapMatrix_map_intCast, signedLapMatrix_map_intCast,
      trace_pow_map_intCast, trace_pow_map_intCast, ne_eq, Int.cast_inj,
      trace_pow_four_int, trace_pow_four_int]
    decide
  exact hne (trace_pow_eq_of_charpoly_eq (c4ProdGraph.isHermitian_signedLapMatrix _ ℝ)
    (c4ProdGraph.isHermitian_signedLapMatrix _ ℝ) ((areLCospectral_def _ _).mp hcos) 4)

private lemma prod_eigenvalues₀_eq_multiset_prod {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.IsHermitian) (f : ℝ → RatFunc ℝ) :
    (∏ i : Fin (Fintype.card V), f (hM.eigenvalues₀ i)) = ((matrixSpectrum M).map f).prod := by
  rw [Finset.prod_eq_multiset_prod, matrixSpectrum_eq_map_eigenvalues₀ hM, Multiset.map_map]
  rfl

private lemma prod_eigenvalues₀_eq_prod_of_charpoly_eq {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] {M₁ : Matrix V₁ V₁ ℝ} {M₂ : Matrix V₂ V₂ ℝ}
    (hM₁ : M₁.IsHermitian) (hM₂ : M₂.IsHermitian) (hchar : M₁.charpoly = M₂.charpoly)
    (f : ℝ → RatFunc ℝ) :
    (∏ i : Fin (Fintype.card V₁), f (hM₁.eigenvalues₀ i)) =
      ∏ i : Fin (Fintype.card V₂), f (hM₂.eigenvalues₀ i) := by
  rw [prod_eigenvalues₀_eq_multiset_prod hM₁, prod_eigenvalues₀_eq_multiset_prod hM₂,
    matrixSpectrum_def, matrixSpectrum_def, hchar]

/-- Direct characteristic-polynomial counterexample when `IsMarkConsistent G₁ σ₁ μ₁` is omitted:
on `(C₄, cycleFourAltSig, -1) * (P₂, +, +1)`, all three true characteristic polynomials (`A`, `Q`,
and `L`) differ from the eigenvalue-only Schur product formulas evaluated at `cycleFourAltSig`'s
eigenvalues. -/
theorem thm1_to_3_unconditional_counterexample :
    let P₂ := SimpleGraph.pathGraph 2
    let σP := SimpleGraph.allPositiveSignature P₂
    let μP := fun v ↦ ((SimpleGraph.canonicalMark σP v : ℤ) : ℝ)
    let hA := (SimpleGraph.cycleGraph 4).isHermitian_signedAdjMatrix cycleFourAltSig ℝ
    let hQ := (SimpleGraph.cycleGraph 4).isHermitian_signedSignlessLapMatrix cycleFourAltSig ℝ
    let hL := (SimpleGraph.cycleGraph 4).isHermitian_signedLapMatrix cycleFourAltSig ℝ
    (algebraMap ℝ[X] (RatFunc ℝ)
        ((c4ProdGraph.signedAdjMatrix c4AltProdSig ℝ).charpoly) ≠
      (algebraMap ℝ[X] (RatFunc ℝ) (P₂.signedAdjMatrix σP ℝ).charpoly) ^ 4 *
        ∏ i : Fin 4,
          (RatFunc.X - RatFunc.C (hA.eigenvalues₀ i) -
            (P₂.signedAdjMatrix σP ℝ).coronal μP * RatFunc.C (hA.eigenvalues₀ i) ^ 2)) ∧
    (algebraMap ℝ[X] (RatFunc ℝ)
        ((c4ProdGraph.signedSignlessLapMatrix c4AltProdSig ℝ).charpoly) ≠
      (shiftRatFunc (2 : ℝ)
          (algebraMap ℝ[X] (RatFunc ℝ) (P₂.signedSignlessLapMatrix σP ℝ).charpoly)) ^ 4 *
        ∏ i : Fin 4,
          ((RatFunc.X : RatFunc ℝ) - RatFunc.C ((2 : ℕ) * (2 : ℕ) : ℝ) -
            RatFunc.C (hQ.eigenvalues₀ i) -
            shiftRatFunc (2 : ℝ) ((P₂.signedSignlessLapMatrix σP ℝ).coronal μP) *
              RatFunc.C (hQ.eigenvalues₀ i - 2) ^ 2)) ∧
    (algebraMap ℝ[X] (RatFunc ℝ)
        ((c4ProdGraph.signedLapMatrix c4AltProdSig ℝ).charpoly) ≠
      (shiftRatFunc (2 : ℝ)
          (algebraMap ℝ[X] (RatFunc ℝ) (P₂.signedLapMatrix σP ℝ).charpoly)) ^ 4 *
        ∏ i : Fin 4,
          ((RatFunc.X : RatFunc ℝ) - RatFunc.C ((2 : ℕ) * (2 : ℕ) : ℝ) -
            RatFunc.C (hL.eigenvalues₀ i) -
            shiftRatFunc (2 : ℝ) ((P₂.signedLapMatrix σP ℝ).coronal μP) *
              RatFunc.C (2 - hL.eigenvalues₀ i) ^ 2)) := by
  have hreg : (SimpleGraph.cycleGraph 4).IsRegularOfDegree 2 := fun v ↦ by
    fin_cases v <;> decide
  have hμpos : IsMarkConsistent (SimpleGraph.cycleGraph 4)
      (SimpleGraph.allPositiveSignature (SimpleGraph.cycleGraph 4))
      (SimpleGraph.canonicalMark (SimpleGraph.allPositiveSignature (SimpleGraph.cycleGraph 4))) :=
    fun _ _ _ ↦ by simp [SimpleGraph.canonicalMark_allPositive]
  rcases cycleFourAltSig_cospectral_allPositive with ⟨hcosA, hcosQ, hcosL⟩
  let P₂ := SimpleGraph.pathGraph 2
  let σP := SimpleGraph.allPositiveSignature P₂
  let μP : Fin 2 → ℝ := fun v ↦ ((SimpleGraph.canonicalMark σP v : ℤ) : ℝ)
  refine ⟨?_, ?_, ?_⟩
  · intro heq
    apply not_areACospectral_cycleFour_nbhdCorona_pathTwo
    rw [areACospectral_def]
    apply RatFunc.algebraMap_injective ℝ
    rw [heq, algebraMap_charpoly_signedAdjMatrix_nbhdCorona hμpos]
    congr 1
    exact prod_eigenvalues₀_eq_prod_of_charpoly_eq
      ((SimpleGraph.cycleGraph 4).isHermitian_signedAdjMatrix cycleFourAltSig ℝ)
      ((SimpleGraph.cycleGraph 4).isHermitian_signedAdjMatrix _ ℝ)
      ((areACospectral_def _ _).mp hcosA)
      (fun α ↦ RatFunc.X - RatFunc.C α - (P₂.signedAdjMatrix σP ℝ).coronal μP * RatFunc.C α ^ 2)
  · intro heq
    apply not_areQCospectral_cycleFour_nbhdCorona_pathTwo
    rw [areQCospectral_def]
    apply RatFunc.algebraMap_injective ℝ
    rw [heq, algebraMap_charpoly_signedSignlessLapMatrix_nbhdCorona _ _ _ hreg hμpos]
    congr 1
    exact prod_eigenvalues₀_eq_prod_of_charpoly_eq
      ((SimpleGraph.cycleGraph 4).isHermitian_signedSignlessLapMatrix cycleFourAltSig ℝ)
      ((SimpleGraph.cycleGraph 4).isHermitian_signedSignlessLapMatrix _ ℝ)
      ((areQCospectral_def _ _).mp hcosQ)
      (fun α ↦ (RatFunc.X : RatFunc ℝ) - RatFunc.C ((2 : ℕ) * (2 : ℕ) : ℝ) - RatFunc.C α -
        shiftRatFunc (2 : ℝ) ((P₂.signedSignlessLapMatrix σP ℝ).coronal μP) *
          RatFunc.C (α - 2) ^ 2)
  · intro heq
    apply not_areLCospectral_cycleFour_nbhdCorona_pathTwo
    rw [areLCospectral_def]
    apply RatFunc.algebraMap_injective ℝ
    rw [heq, algebraMap_charpoly_signedLapMatrix_nbhdCorona _ _ _ hreg hμpos]
    congr 1
    exact prod_eigenvalues₀_eq_prod_of_charpoly_eq
      ((SimpleGraph.cycleGraph 4).isHermitian_signedLapMatrix cycleFourAltSig ℝ)
      ((SimpleGraph.cycleGraph 4).isHermitian_signedLapMatrix _ ℝ)
      ((areLCospectral_def _ _).mp hcosL)
      (fun α ↦ (RatFunc.X : RatFunc ℝ) - RatFunc.C ((2 : ℕ) * (2 : ℕ) : ℝ) - RatFunc.C α -
        shiftRatFunc (2 : ℝ) ((P₂.signedLapMatrix σP ℝ).coronal μP) *
          RatFunc.C (2 - α) ^ 2)

end MarkConsistentCounterexample

/-! ### 2. Missing `IsRegularOfDegree` in Left `Q`/`L` Cospectrality -/

section IrregularCospectralCounterexamples

private def finFourEquivOneSumThree : Fin 4 ≃ Fin 1 ⊕ Fin 3 where
  toFun i := if h : i = 0 then .inl 0 else .inr ⟨i.val - 1, by omega⟩
  invFun | .inl _ => 0 | .inr j => ⟨j.val + 1, by omega⟩
  left_inv i := by fin_cases i <;> rfl
  right_inv | .inl x => by fin_cases x; rfl | .inr j => by fin_cases j <;> rfl

private noncomputable def starThreeOrthoU : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ if i = j then (-1 / 2 : ℝ) else (1 / 2 : ℝ)

private lemma starThreeOrthoU_mul_self : starThreeOrthoU * starThreeOrthoU = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.one_apply, starThreeOrthoU, Matrix.of_apply,
    Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> norm_num

private lemma starThree_conj_Q :
    starThreeOrthoU *
        ((SimpleGraph.starGraph (0 : Fin 4)).signedSignlessLapMatrix
          (SimpleGraph.allPositiveSignature (SimpleGraph.starGraph (0 : Fin 4))) ℝ) *
        starThreeOrthoU =
      (((⊥ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin 3))).signedSignlessLapMatrix
        (SimpleGraph.allPositiveSignature
          ((⊥ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin 3)))) ℝ).reindex
        finFourEquivOneSumThree.symm finFourEquivOneSumThree.symm := by
  have hdegS (v : Fin 4) : (SimpleGraph.starGraph (0 : Fin 4)).degree v =
      if v = 0 then 3 else 1 := by fin_cases v <;> decide
  have hdegK (w : Fin 1 ⊕ Fin 3)
      {inst : Fintype (((⊥ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin 3))).neighborSet w)} :
      @SimpleGraph.degree _ ((⊥ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin 3))) w inst =
        Sum.elim (fun _ ↦ 0) (fun _ ↦ 2) w := by
    rcases w with w | w
    · dsimp only [Sum.elim_inl]; rw [degree_sum_inl]; fin_cases w; decide
    · dsimp only [Sum.elim_inr]; rw [degree_sum_inr]; fin_cases w <;> decide
  ext i j
  simp only [Matrix.mul_apply, starThreeOrthoU, Matrix.of_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.symm_symm,
    SimpleGraph.signedSignlessLapMatrix_allPositive, SimpleGraph.signlessLapMatrix_def,
    Matrix.add_apply, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply, Matrix.diagonal_apply,
    hdegS, hdegK, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;>
    simp [SimpleGraph.starGraph_adj, finFourEquivOneSumThree] <;> norm_num

/-- Counterexample showing `IsRegularOfDegree` is required for left `Q`-cospectrality preservation:
`K₁,₃` and `K₁ ⊔ K₃` (`(⊥ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin 3))`, both all-positive,
balanced, and mark-consistent) are `Q`-cospectral, yet their products with `(K₁, +, +1)` are not
`Q`-cospectral (`tr(Q³) = 450 ≠ 420`). -/
theorem cor2i_irregular_Q_counterexample :
    let G₁ := SimpleGraph.starGraph (0 : Fin 4)
    let G₂ : SimpleGraph (Fin 1 ⊕ Fin 3) := (⊥ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin 3))
    let K₁ : SimpleGraph (Fin 1) := ⊥
    let σ₁ := SimpleGraph.allPositiveSignature G₁
    let σ₂ := SimpleGraph.allPositiveSignature G₂
    let σK := SimpleGraph.allPositiveSignature K₁
    (¬ ∃ r, G₁.IsRegularOfDegree r) ∧
      AreQCospectral σ₁ σ₂ ∧
      ¬ AreQCospectral (nbhdCoronaSig G₁ K₁ σ₁ σK (fun _ ↦ 1) (fun _ ↦ 1))
        (nbhdCoronaSig G₂ K₁ σ₂ σK (fun _ ↦ 1) (fun _ ↦ 1)) := by
  refine ⟨fun ⟨r, hr⟩ ↦ by
      have h0 : (SimpleGraph.starGraph (0 : Fin 4)).degree 0 = 3 := by decide
      have h1 : (SimpleGraph.starGraph (0 : Fin 4)).degree 1 = 1 := by decide
      have := hr.degree_eq 0
      have := hr.degree_eq 1
      omega,
    ?_, ?_⟩
  · rw [areQCospectral_def, ← Matrix.charpoly_reindex finFourEquivOneSumThree.symm
      (((⊥ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin 3))).signedSignlessLapMatrix _ ℝ),
      ← starThree_conj_Q, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
      starThreeOrthoU_mul_self, Matrix.one_mul]
  · intro hcos
    let G₂ : SimpleGraph (Fin 1 ⊕ Fin 3) := (⊥ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin 3))
    let K₁ : SimpleGraph (Fin 1) := ⊥
    let d₂ : Fin 1 ⊕ Fin 3 → ℤ := fun | .inl _ => 0 | .inr _ => 2
    let Q₂Z : Matrix ((Fin 1 ⊕ Fin 3) ⊕ (Fin 1 × (Fin 1 ⊕ Fin 3)))
        ((Fin 1 ⊕ Fin 3) ⊕ (Fin 1 × (Fin 1 ⊕ Fin 3))) ℤ :=
      Matrix.diagonal (fun | .inl u => 2 * d₂ u | .inr (_, i) => d₂ i) +
        (nbhdCoronaGraph G₂ K₁).signedAdjMatrix
          (nbhdCoronaSig G₂ K₁ (SimpleGraph.allPositiveSignature _)
            (SimpleGraph.allPositiveSignature _) (fun _ ↦ 1) (fun _ ↦ 1)) ℤ
    have hQ₂Z : (nbhdCoronaGraph G₂ K₁).signedSignlessLapMatrix
        (nbhdCoronaSig G₂ K₁ (SimpleGraph.allPositiveSignature _)
          (SimpleGraph.allPositiveSignature _) (fun _ ↦ 1) (fun _ ↦ 1)) ℤ = Q₂Z := by
      rw [SimpleGraph.signedSignlessLapMatrix_def]
      congr 1
      ext (u | ⟨v, i⟩) (u' | ⟨v', i'⟩)
      · by_cases hu : u = u'
        · subst hu
          simp only [SimpleGraph.degMatrix, Matrix.diagonal_apply_eq, degree_nbhdCoronaGraph_inl,
            Fintype.card_fin, Nat.reduceAdd, Nat.cast_mul, Nat.cast_ofNat]
          rcases u with u | u
          · dsimp only [G₂, d₂]; rw [degree_sum_inl]; fin_cases u; decide
          · dsimp only [G₂, d₂]; rw [degree_sum_inr]; fin_cases u <;> decide
        · simp [SimpleGraph.degMatrix, hu]
      · simp [SimpleGraph.degMatrix]
      · simp [SimpleGraph.degMatrix]
      · by_cases hv : (v, i) = (v', i')
        · cases hv
          have hdK : K₁.degree v = 0 := by fin_cases v; decide
          simp only [SimpleGraph.degMatrix, Matrix.diagonal_apply_eq, degree_nbhdCoronaGraph_inr,
            hdK, zero_add]
          rcases i with i | i
          · dsimp only [G₂, d₂]; rw [degree_sum_inl]; fin_cases i; decide
          · dsimp only [G₂, d₂]; rw [degree_sum_inr]; fin_cases i <;> decide
        · simp [SimpleGraph.degMatrix, hv]
    have hne :
        ((nbhdCoronaGraph (SimpleGraph.starGraph (0 : Fin 4))
              K₁).signedSignlessLapMatrix
            (nbhdCoronaSig (SimpleGraph.starGraph (0 : Fin 4)) K₁
               (SimpleGraph.allPositiveSignature _) (SimpleGraph.allPositiveSignature _)
               (fun _ ↦ 1) (fun _ ↦ 1)) ℝ ^ 3).trace ≠
          ((nbhdCoronaGraph G₂ K₁).signedSignlessLapMatrix
            (nbhdCoronaSig G₂ K₁
              (SimpleGraph.allPositiveSignature _) (SimpleGraph.allPositiveSignature _)
              (fun _ ↦ 1) (fun _ ↦ 1)) ℝ ^ 3).trace := by
      rw [signedSignlessLapMatrix_map_intCast, signedSignlessLapMatrix_map_intCast, hQ₂Z,
        trace_pow_map_intCast (V := Fin 4 ⊕ (Fin 1 × Fin 4)),
        trace_pow_map_intCast (V := (Fin 1 ⊕ Fin 3) ⊕ (Fin 1 × (Fin 1 ⊕ Fin 3))),
        ne_eq, Int.cast_inj, trace_pow_three_int, trace_pow_three_int]
      decide
    exact hne (trace_pow_eq_of_charpoly_eq
      ((nbhdCoronaGraph _ _).isHermitian_signedSignlessLapMatrix _ ℝ)
      ((nbhdCoronaGraph _ _).isHermitian_signedSignlessLapMatrix _ ℝ)
      ((areQCospectral_def _ _).mp hcos) 3)

/-- Boolean adjacency test for `sixGraphA`. -/
def adjPairSixA (u v : Fin 6) : Bool :=
  (u == 0 && (v == 2 || v == 3 || v == 4 || v == 5)) ||
  (v == 0 && (u == 2 || u == 3 || u == 4 || u == 5)) ||
  (u == 1 && (v == 4 || v == 5)) || (v == 1 && (u == 4 || u == 5)) ||
  (u == 2 && v == 3) || (v == 2 && u == 3)

/-- Boolean adjacency test for `sixGraphB`. -/
def adjPairSixB (u v : Fin 6) : Bool :=
  (u == 0 && (v == 2 || v == 4 || v == 5)) || (v == 0 && (u == 2 || u == 4 || u == 5)) ||
  (u == 1 && (v == 2 || v == 4 || v == 5)) || (v == 1 && (u == 2 || u == 4 || u == 5)) ||
  (u == 2 && v == 3) || (v == 2 && u == 3)

/-- First `6`-vertex non-regular graph in the `L`-cospectral counterexample. -/
abbrev sixGraphA : SimpleGraph (Fin 6) where
  Adj u v := adjPairSixA u v = true
  symm.symm _ _ := by decide +revert
  loopless.irrefl _ := by decide +revert

/-- Decidable adjacency for `sixGraphA`. -/
instance instDecidableRelSixGraphAAdj : DecidableRel sixGraphA.Adj := fun u v ↦
  decEq (adjPairSixA u v) true

/-- Second `6`-vertex non-regular graph in the `L`-cospectral counterexample. -/
abbrev sixGraphB : SimpleGraph (Fin 6) where
  Adj u v := adjPairSixB u v = true
  symm.symm _ _ := by decide +revert
  loopless.irrefl _ := by decide +revert

/-- Decidable adjacency for `sixGraphB`. -/
instance instDecidableRelSixGraphBAdj : DecidableRel sixGraphB.Adj := fun u v ↦
  decEq (adjPairSixB u v) true

private noncomputable def householderSix : Matrix (Fin 6) (Fin 6) ℝ :=
  1 - (1 / 2 : ℝ) • Matrix.vecMulVec ![1, -1, 1, -1, 0, 0] ![1, -1, 1, -1, 0, 0]

private lemma householderSix_mul_self : householderSix * householderSix = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.vecMulVec_apply, householderSix, Fin.sum_univ_six]
  fin_cases i <;> fin_cases j <;> norm_num

private lemma sixGraph_conj_L :
    householderSix * (sixGraphA.signedLapMatrix (SimpleGraph.allPositiveSignature sixGraphA) ℝ) *
        householderSix =
      sixGraphB.signedLapMatrix (SimpleGraph.allPositiveSignature sixGraphB) ℝ := by
  have hdegA (v : Fin 6) : sixGraphA.degree v = ![4, 2, 2, 2, 2, 2] v := by fin_cases v <;> decide
  have hdegB (v : Fin 6) : sixGraphB.degree v = ![3, 3, 3, 1, 2, 2] v := by fin_cases v <;> decide
  ext i j
  simp only [Matrix.mul_apply, householderSix, Matrix.sub_apply, Matrix.one_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
    SimpleGraph.signedLapMatrix_allPositive, SimpleGraph.lapMatrix, Matrix.sub_apply,
    SimpleGraph.degMatrix, Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply,
    hdegA, hdegB, Fin.sum_univ_six]
  fin_cases i <;> fin_cases j <;>
    simp [adjPairSixA, adjPairSixB] <;> norm_num

/-- Counterexample showing `IsRegularOfDegree` is required for left `L`-cospectrality preservation:
`sixGraphA` and `sixGraphB` (both all-positive, balanced, and mark-consistent) are `L`-cospectral,
yet their products with `(K₁, +, +1)` are not `L`-cospectral (`tr(L³) = 1452 ≠ 1422`). -/
theorem cor3i_irregular_L_counterexample :
    let K₁ : SimpleGraph (Fin 1) := ⊥
    let σ₁ := SimpleGraph.allPositiveSignature sixGraphA
    let σ₂ := SimpleGraph.allPositiveSignature sixGraphB
    let σK := SimpleGraph.allPositiveSignature K₁
    (¬ ∃ r, sixGraphA.IsRegularOfDegree r) ∧
      AreLCospectral σ₁ σ₂ ∧
      ¬ AreLCospectral (nbhdCoronaSig sixGraphA K₁ σ₁ σK (fun _ ↦ 1) (fun _ ↦ 1))
        (nbhdCoronaSig sixGraphB K₁ σ₂ σK (fun _ ↦ 1) (fun _ ↦ 1)) := by
  refine ⟨fun ⟨r, hr⟩ ↦ by
      have h0 : sixGraphA.degree 0 = 4 := by decide
      have h1 : sixGraphA.degree 1 = 2 := by decide
      have := hr.degree_eq 0
      have := hr.degree_eq 1
      omega,
    ?_, ?_⟩
  · rw [areLCospectral_def, ← sixGraph_conj_L, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
      householderSix_mul_self, Matrix.one_mul]
  · intro hcos
    have hne :
        ((nbhdCoronaGraph sixGraphA (⊥ : SimpleGraph (Fin 1))).signedLapMatrix
            (nbhdCoronaSig sixGraphA (⊥ : SimpleGraph (Fin 1))
              (SimpleGraph.allPositiveSignature _) (SimpleGraph.allPositiveSignature _)
              (fun _ ↦ 1) (fun _ ↦ 1)) ℝ ^ 3).trace ≠
          ((nbhdCoronaGraph sixGraphB (⊥ : SimpleGraph (Fin 1))).signedLapMatrix
            (nbhdCoronaSig sixGraphB (⊥ : SimpleGraph (Fin 1))
              (SimpleGraph.allPositiveSignature _) (SimpleGraph.allPositiveSignature _)
              (fun _ ↦ 1) (fun _ ↦ 1)) ℝ ^ 3).trace := by
      rw [signedLapMatrix_map_intCast, signedLapMatrix_map_intCast,
        trace_pow_map_intCast (V := Fin 6 ⊕ (Fin 1 × Fin 6)),
        trace_pow_map_intCast (V := Fin 6 ⊕ (Fin 1 × Fin 6)), ne_eq, Int.cast_inj,
        trace_pow_three_int, trace_pow_three_int]
      decide
    exact hne (trace_pow_eq_of_charpoly_eq
      ((nbhdCoronaGraph _ _).isHermitian_signedLapMatrix _ ℝ)
      ((nbhdCoronaGraph _ _).isHermitian_signedLapMatrix _ ℝ)
      ((areLCospectral_def _ _).mp hcos) 3)

end IrregularCospectralCounterexamples

/-! ### 3. Co-Regular `Q`/`L` Pole & Multiplicity Counterexamples -/

section CoRegularPoleCounterexamples

private lemma kTwoSumKTwo_isCoRegular :
    SimpleGraph.IsCoRegular
      (SimpleGraph.allPositiveSignature ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))))
      1 1 := by
  refine ⟨fun v ↦ ?_, fun v ↦ ?_⟩
  · rcases v with v | v
    · rw [degree_sum_inl]; fin_cases v <;> decide
    · rw [degree_sum_inr]; fin_cases v <;> decide
  · rw [SimpleGraph.signedDegree_allPositive]
    rcases v with v | v
    · rw [degree_sum_inl]; fin_cases v <;> decide
    · rw [degree_sum_inr]; fin_cases v <;> decide

private lemma kTwoSumKTwo_Q_charpoly :
    (((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))).signedSignlessLapMatrix
      (SimpleGraph.allPositiveSignature ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))))
      ℝ).charpoly =
      (Polynomial.X * (Polynomial.X - 2)) ^ 2 := by
  let K₂₂ : SimpleGraph (Fin 2 ⊕ Fin 2) := (⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))
  have hblk : K₂₂.signedSignlessLapMatrix (SimpleGraph.allPositiveSignature K₂₂) ℝ =
      Matrix.fromBlocks
        ((⊤ : SimpleGraph (Fin 2)).signedSignlessLapMatrix
          (SimpleGraph.allPositiveSignature (⊤ : SimpleGraph (Fin 2))) ℝ)
        0 0
        ((⊤ : SimpleGraph (Fin 2)).signedSignlessLapMatrix
          (SimpleGraph.allPositiveSignature (⊤ : SimpleGraph (Fin 2))) ℝ) := by
    have hd2 (w : Fin 2) : (⊤ : SimpleGraph (Fin 2)).degree w = 1 := by fin_cases w <;> decide
    ext (u | u) (v | v)
    · by_cases huv : u = v
      · subst huv
        simp only [Matrix.fromBlocks_apply₁₁, SimpleGraph.signedSignlessLapMatrix_apply_eq, hd2]
        dsimp only [K₂₂]; rw [degree_sum_inl, hd2]
      · have hadj1 : K₂₂.Adj (.inl u) (.inl v) := huv
        have hadj2 : (⊤ : SimpleGraph (Fin 2)).Adj u v := huv
        simp [SimpleGraph.signedSignlessLapMatrix_apply_ne, huv, hadj1, hadj2]
    · have hna : ¬ K₂₂.Adj (.inl u) (.inr v) := by simp [K₂₂]
      simp [SimpleGraph.signedSignlessLapMatrix_apply_ne, hna]
    · have hna : ¬ K₂₂.Adj (.inr u) (.inl v) := by simp [K₂₂]
      simp [SimpleGraph.signedSignlessLapMatrix_apply_ne, hna]
    · by_cases huv : u = v
      · subst huv
        simp only [Matrix.fromBlocks_apply₂₂, SimpleGraph.signedSignlessLapMatrix_apply_eq, hd2]
        dsimp only [K₂₂]; rw [degree_sum_inr, hd2]
      · have hadj1 : K₂₂.Adj (.inr u) (.inr v) := huv
        have hadj2 : (⊤ : SimpleGraph (Fin 2)).Adj u v := huv
        simp [SimpleGraph.signedSignlessLapMatrix_apply_ne, huv, hadj1, hadj2]
  rw [hblk, Matrix.charpoly_fromBlocks_zero₁₂, sq]
  congr 1 <;>
  · rw [charpoly_fin_two]
    have hdeg (v : Fin 2) : (⊤ : SimpleGraph (Fin 2)).degree v = 1 := by fin_cases v <;> decide
    simp [SimpleGraph.signedSignlessLapMatrix_apply_eq,
      SimpleGraph.signedSignlessLapMatrix_apply_ne, hdeg]
    ring

private lemma kTwoSumKTwo_L_charpoly :
    (((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))).signedLapMatrix
      (SimpleGraph.allPositiveSignature ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))))
      ℝ).charpoly =
      (Polynomial.X * (Polynomial.X - 2)) ^ 2 := by
  let K₂₂ : SimpleGraph (Fin 2 ⊕ Fin 2) := (⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))
  have hblk : K₂₂.signedLapMatrix (SimpleGraph.allPositiveSignature K₂₂) ℝ =
      Matrix.fromBlocks
        ((⊤ : SimpleGraph (Fin 2)).signedLapMatrix
          (SimpleGraph.allPositiveSignature (⊤ : SimpleGraph (Fin 2))) ℝ)
        0 0
        ((⊤ : SimpleGraph (Fin 2)).signedLapMatrix
          (SimpleGraph.allPositiveSignature (⊤ : SimpleGraph (Fin 2))) ℝ) := by
    have hd2 (w : Fin 2) : (⊤ : SimpleGraph (Fin 2)).degree w = 1 := by fin_cases w <;> decide
    ext (u | u) (v | v)
    · by_cases huv : u = v
      · subst huv
        simp only [Matrix.fromBlocks_apply₁₁, SimpleGraph.signedLapMatrix_apply_eq, hd2]
        dsimp only [K₂₂]; rw [degree_sum_inl, hd2]
      · have hadj1 : K₂₂.Adj (.inl u) (.inl v) := huv
        have hadj2 : (⊤ : SimpleGraph (Fin 2)).Adj u v := huv
        have hinl : (Sum.inl u : Fin 2 ⊕ Fin 2) ≠ Sum.inl v := by simp [huv]
        rw [Matrix.fromBlocks_apply₁₁, SimpleGraph.signedLapMatrix_apply_ne _ _ _ hinl,
          SimpleGraph.signedLapMatrix_apply_ne _ _ _ huv]
        simp [hadj1, hadj2]
    · have hna : ¬ K₂₂.Adj (.inl u) (.inr v) := by simp [K₂₂]
      simp [SimpleGraph.signedLapMatrix_apply_ne, hna]
    · have hna : ¬ K₂₂.Adj (.inr u) (.inl v) := by simp [K₂₂]
      simp [SimpleGraph.signedLapMatrix_apply_ne, hna]
    · by_cases huv : u = v
      · subst huv
        simp only [Matrix.fromBlocks_apply₂₂, SimpleGraph.signedLapMatrix_apply_eq, hd2]
        dsimp only [K₂₂]; rw [degree_sum_inr, hd2]
      · have hadj1 : K₂₂.Adj (.inr u) (.inr v) := huv
        have hadj2 : (⊤ : SimpleGraph (Fin 2)).Adj u v := huv
        have hinr : (Sum.inr u : Fin 2 ⊕ Fin 2) ≠ Sum.inr v := by simp [huv]
        rw [Matrix.fromBlocks_apply₂₂, SimpleGraph.signedLapMatrix_apply_ne _ _ _ hinr,
          SimpleGraph.signedLapMatrix_apply_ne _ _ _ huv]
        simp [hadj1, hadj2]
  rw [hblk, Matrix.charpoly_fromBlocks_zero₁₂, sq]
  congr 1 <;>
  · rw [charpoly_fin_two]
    have hdeg (v : Fin 2) : (⊤ : SimpleGraph (Fin 2)).degree v = 1 := by fin_cases v <;> decide
    simp [SimpleGraph.signedLapMatrix_apply_eq,
      SimpleGraph.signedLapMatrix_apply_ne, hdeg]
    ring

private lemma sqrt_eq_abs_ne {a b : ℝ} (hs : a ≠ b ^ 2) (ha : 0 ≤ a) :
    Real.sqrt a ≠ b ∧ Real.sqrt a ≠ -b := by
  constructor <;> intro h <;> apply hs
  · have h2 : (Real.sqrt a) ^ 2 = b ^ 2 := by rw [h]
    rwa [Real.sq_sqrt ha] at h2
  · have h2 : (Real.sqrt a) ^ 2 = (-b) ^ 2 := by rw [h]
    rw [Real.sq_sqrt ha, neg_sq] at h2
    exact h2

/-- Counterexample for the co-regular `Q`/`L` pole value on `(C₃, +, +1) * (K₂ ⊔ K₂, +, +1)`
(`r₁ = 2`, `r₂ = 1`, `k₂ = 1`, `n₁ = 3`, `p = 2`): `2r₂ + k₂ = 3` is not an eigenvalue of `Q` or
`L`, while `r₁ + r₂ + k₂ = 4` has `Q`-multiplicity `3` and `r₁ + r₂ - k₂ = 2` has `L`-multiplicity
`3`. -/
theorem prop3_prop5_pole_counterexample :
    let G₁ := SimpleGraph.cycleGraph 3
    let G₂ : SimpleGraph (Fin 2 ⊕ Fin 2) := (⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))
    let σ := nbhdCoronaSig G₁ G₂ (SimpleGraph.allPositiveSignature G₁)
      (SimpleGraph.allPositiveSignature G₂)
      (SimpleGraph.canonicalMark (SimpleGraph.allPositiveSignature G₁))
      (SimpleGraph.canonicalMark (SimpleGraph.allPositiveSignature G₂))
    let specQ := matrixSpectrum ((nbhdCoronaGraph G₁ G₂).signedSignlessLapMatrix σ ℝ)
    let specL := matrixSpectrum ((nbhdCoronaGraph G₁ G₂).signedLapMatrix σ ℝ)
    (3 : ℝ) ∉ specQ ∧ specQ.count 4 = 3 ∧
      (3 : ℝ) ∉ specL ∧ specL.count 2 = 3 := by
  let K₂₂ : SimpleGraph (Fin 2 ⊕ Fin 2) := (⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))
  have hreg : (SimpleGraph.cycleGraph 3).IsRegularOfDegree 2 := fun v ↦ by fin_cases v <;> decide
  have hμ₁ : IsMarkConsistent (SimpleGraph.cycleGraph 3)
      (SimpleGraph.allPositiveSignature (SimpleGraph.cycleGraph 3))
      (SimpleGraph.canonicalMark (SimpleGraph.allPositiveSignature (SimpleGraph.cycleGraph 3))) :=
    fun _ _ _ ↦ by simp [SimpleGraph.canonicalMark_allPositive]
  have hspecQ := matrixSpectrum_signedSignlessLapMatrix_nbhdCorona_of_isCoRegular_canonical hreg hμ₁
    kTwoSumKTwo_isCoRegular
  have hspecL := matrixSpectrum_signedLapMatrix_nbhdCorona_of_isCoRegular_canonical hreg hμ₁
    kTwoSumKTwo_isCoRegular
  have hmsQ₂ : matrixSpectrum (K₂₂.signedSignlessLapMatrix
      (SimpleGraph.allPositiveSignature K₂₂) ℝ) = {0, 0, 2, 2} := by
    rw [matrixSpectrum_def, kTwoSumKTwo_Q_charpoly, mul_pow, Polynomial.roots_mul
      (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
        (pow_ne_zero _ (by simpa [Polynomial.C_ofNat] using Polynomial.X_sub_C_ne_zero (2 : ℝ)))),
      Polynomial.roots_pow, Polynomial.roots_pow, Polynomial.roots_X,
      show (Polynomial.X - 2 : ℝ[X]).roots = {2} by
        simpa [Polynomial.C_ofNat] using Polynomial.roots_X_sub_C (2 : ℝ)]
    simp only [Multiset.nsmul_singleton, Multiset.replicate_succ, Multiset.replicate_zero,
      Multiset.insert_eq_cons, ← Multiset.singleton_add]
    ac_rfl
  have hmsL₂ : matrixSpectrum (K₂₂.signedLapMatrix
      (SimpleGraph.allPositiveSignature K₂₂) ℝ) = {0, 0, 2, 2} := by
    rw [matrixSpectrum_def, kTwoSumKTwo_L_charpoly, mul_pow, Polynomial.roots_mul
      (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
        (pow_ne_zero _ (by simpa [Polynomial.C_ofNat] using Polynomial.X_sub_C_ne_zero (2 : ℝ)))),
      Polynomial.roots_pow, Polynomial.roots_pow, Polynomial.roots_X,
      show (Polynomial.X - 2 : ℝ[X]).roots = {2} by
        simpa [Polynomial.C_ofNat] using Polynomial.roots_X_sub_C (2 : ℝ)]
    simp only [Multiset.nsmul_singleton, Multiset.replicate_succ, Multiset.replicate_zero,
      Multiset.insert_eq_cons, ← Multiset.singleton_add]
    ac_rfl
  have hQ₁ := (SimpleGraph.cycleGraph 3).isHermitian_signedSignlessLapMatrix
    (SimpleGraph.allPositiveSignature (SimpleGraph.cycleGraph 3)) ℝ
  have hQ₂ := K₂₂.isHermitian_signedSignlessLapMatrix (SimpleGraph.allPositiveSignature K₂₂) ℝ
  have hL₁ := (SimpleGraph.cycleGraph 3).isHermitian_signedLapMatrix
    (SimpleGraph.allPositiveSignature (SimpleGraph.cycleGraph 3)) ℝ
  have hL₂ := K₂₂.isHermitian_signedLapMatrix (SimpleGraph.allPositiveSignature K₂₂) ℝ
  dsimp only at hspecQ hspecL
  have hcQ : (({0, 0, 2, 2} : Multiset ℝ).count 2) = 2 := by simp
  have hfilQ : (({0, 0, 2, 2} : Multiset ℝ).filter (· ≠ 2)) = {0, 0} := by
    simp [Multiset.filter_singleton, show (0 : ℝ) ≠ 2 by norm_num]
  have hcard22 : Fintype.card (Fin 2 ⊕ Fin 2) = 4 := by decide
  have hcard3 : Fintype.card (Fin 3) = 3 := by decide
  have hspecQ_eq :
      matrixSpectrum ((nbhdCoronaGraph (SimpleGraph.cycleGraph 3) K₂₂).signedSignlessLapMatrix
        (nbhdCoronaSig (SimpleGraph.cycleGraph 3) K₂₂
          (SimpleGraph.allPositiveSignature (SimpleGraph.cycleGraph 3))
          (SimpleGraph.allPositiveSignature K₂₂)
          (SimpleGraph.canonicalMark
            (SimpleGraph.allPositiveSignature (SimpleGraph.cycleGraph 3)))
          (SimpleGraph.canonicalMark (SimpleGraph.allPositiveSignature K₂₂))) ℝ) =
        {4, 4, 4, 2, 2, 2, 2, 2, 2,
          (13 + Real.sqrt 41) / 2, (13 + Real.sqrt 41) / 2,
          8 + Real.sqrt 32,
          (13 - Real.sqrt 41) / 2, (13 - Real.sqrt 41) / 2,
          8 - Real.sqrt 32} := by
    rw [hspecQ]
    simp only [Int.cast_one, Nat.cast_one, Nat.cast_ofNat, hcard22, hcard3]
    rw [show (2 : ℝ) + 1 + 1 = 4 by norm_num, show (1 : ℝ) + 1 = 2 by norm_num,
      hmsQ₂, hcQ, filter_eigenvalues₀_map_eq_filter_matrixSpectrum hQ₂ (· ≠ 2) (· + (2 : ℝ)),
      hmsQ₂, hfilQ,
      map_eigenvalues₀_eq_map_matrixSpectrum hQ₁, map_eigenvalues₀_eq_map_matrixSpectrum hQ₁,
      matrixSpectrum_signedSignlessLapMatrix_cycleThree]
    have hp1 : qlCoRegularEigenRootPlus 2 (1 + 1) 4 1 = (13 + Real.sqrt 41) / 2 := by
      rw [qlCoRegularEigenRootPlus_def]; norm_num
    have hm1 : qlCoRegularEigenRootMinus 2 (1 + 1) 4 1 = (13 - Real.sqrt 41) / 2 := by
      rw [qlCoRegularEigenRootMinus_def]; norm_num
    have hp4 : qlCoRegularEigenRootPlus 2 (1 + 1) 4 4 = 8 + Real.sqrt 32 := by
      rw [qlCoRegularEigenRootPlus_def]; norm_num
      have h128 : Real.sqrt 128 = 2 * Real.sqrt 32 := by
        rw [show (128 : ℝ) = 2 ^ 2 * 32 by norm_num, Real.sqrt_mul (by norm_num),
          Real.sqrt_sq (by norm_num)]
      rw [h128]; ring
    have hm4 : qlCoRegularEigenRootMinus 2 (1 + 1) 4 4 = 8 - Real.sqrt 32 := by
      rw [qlCoRegularEigenRootMinus_def]; norm_num
      have h128 : Real.sqrt 128 = 2 * Real.sqrt 32 := by
        rw [show (128 : ℝ) = 2 ^ 2 * 32 by norm_num, Real.sqrt_mul (by norm_num),
          Real.sqrt_sq (by norm_num)]
      rw [h128]; ring
    simp only [Multiset.replicate_succ, Multiset.replicate_zero,
      Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, zero_add,
      hp1, hm1, hp4, hm4]
    rw [show (3 : ℕ) • ((2 : ℝ) ::ₘ {2}) = 2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ 2 ::ₘ {2} by
      simp only [show (3 : ℕ) = 1 + 2 by rfl, add_nsmul, one_nsmul, two_nsmul,
        ← Multiset.singleton_add]
      ac_rfl]
    simp only [← Multiset.singleton_add]
    ac_rfl
  have hcL : (({0, 0, 2, 2} : Multiset ℝ).count 0) = 2 := by simp
  have hfilL : (({0, 0, 2, 2} : Multiset ℝ).filter (· ≠ 0)) = {2, 2} := by
    simp [Multiset.filter_singleton]
  have hspecL_eq :
      matrixSpectrum ((nbhdCoronaGraph (SimpleGraph.cycleGraph 3) K₂₂).signedLapMatrix
        (nbhdCoronaSig (SimpleGraph.cycleGraph 3) K₂₂
          (SimpleGraph.allPositiveSignature (SimpleGraph.cycleGraph 3))
          (SimpleGraph.allPositiveSignature K₂₂)
          (SimpleGraph.canonicalMark
            (SimpleGraph.allPositiveSignature (SimpleGraph.cycleGraph 3)))
          (SimpleGraph.canonicalMark (SimpleGraph.allPositiveSignature K₂₂))) ℝ) =
        {2, 2, 2, 4, 4, 4, 4, 4, 4,
          10, (13 + Real.sqrt 97) / 2, (13 + Real.sqrt 97) / 2,
          0, (13 - Real.sqrt 97) / 2, (13 - Real.sqrt 97) / 2} := by
    rw [hspecL]
    simp only [Int.cast_one, Nat.cast_one, Nat.cast_ofNat, hcard22, hcard3]
    rw [show (2 : ℝ) + 1 - 1 = 2 by norm_num, show (1 : ℝ) - 1 = 0 by norm_num,
      hmsL₂, hcL, filter_eigenvalues₀_map_eq_filter_matrixSpectrum hL₂ (· ≠ 0) (· + (2 : ℝ)),
      hmsL₂, hfilL,
      map_eigenvalues₀_eq_map_matrixSpectrum hL₁, map_eigenvalues₀_eq_map_matrixSpectrum hL₁,
      matrixSpectrum_signedLapMatrix_cycleThree]
    have hp0 : qlCoRegularEigenRootPlus 2 (1 - 1) 4 0 = 10 := by
      rw [qlCoRegularEigenRootPlus_def]; norm_num
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
    have hm0 : qlCoRegularEigenRootMinus 2 (1 - 1) 4 0 = 0 := by
      rw [qlCoRegularEigenRootMinus_def]; norm_num
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
    have hp3 : qlCoRegularEigenRootPlus 2 (1 - 1) 4 3 = (13 + Real.sqrt 97) / 2 := by
      rw [qlCoRegularEigenRootPlus_def]; norm_num
    have hm3 : qlCoRegularEigenRootMinus 2 (1 - 1) 4 3 = (13 - Real.sqrt 97) / 2 := by
      rw [qlCoRegularEigenRootMinus_def]; norm_num
    simp only [Multiset.replicate_succ, Multiset.replicate_zero,
      Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      show (2 : ℝ) + 2 = 4 by norm_num, hp0, hm0, hp3, hm3]
    rw [show (3 : ℕ) • ((4 : ℝ) ::ₘ {4}) = 4 ::ₘ 4 ::ₘ 4 ::ₘ 4 ::ₘ 4 ::ₘ {4} by
      simp only [show (3 : ℕ) = 1 + 2 by rfl, add_nsmul, one_nsmul, two_nsmul,
        ← Multiset.singleton_add]
      ac_rfl]
    simp only [← Multiset.singleton_add]
    ac_rfl
  have hs41_7 := sqrt_eq_abs_ne (a := 41) (b := 7) (by norm_num) (by norm_num)
  have hs41_5 := sqrt_eq_abs_ne (a := 41) (b := 5) (by norm_num) (by norm_num)
  have hs32_5 := sqrt_eq_abs_ne (a := 32) (b := 5) (by norm_num) (by norm_num)
  have hs32_4 := sqrt_eq_abs_ne (a := 32) (b := 4) (by norm_num) (by norm_num)
  have hs97_7 := sqrt_eq_abs_ne (a := 97) (b := 7) (by norm_num) (by norm_num)
  have hs97_9 := sqrt_eq_abs_ne (a := 97) (b := 9) (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hspecQ_eq]
    rcases hs41_7 with ⟨h1, h2⟩
    rcases hs32_5 with ⟨h3, h4⟩
    have hn1 : (3 : ℝ) ≠ (13 + Real.sqrt 41) / 2 := fun h ↦ h2 (by linarith)
    have hn2 : (3 : ℝ) ≠ 8 + Real.sqrt 32 := fun h ↦ h4 (by linarith)
    have hn3 : (3 : ℝ) ≠ (13 - Real.sqrt 41) / 2 := fun h ↦ h1 (by linarith)
    have hn4 : (3 : ℝ) ≠ 8 - Real.sqrt 32 := fun h ↦ h3 (by linarith)
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, not_or]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, hn1, hn1, hn2, hn3, hn3, hn4⟩
  · rw [hspecQ_eq]
    rcases hs41_5 with ⟨h1, h2⟩
    rcases hs32_4 with ⟨h3, h4⟩
    have hn1 : (4 : ℝ) ≠ (13 + Real.sqrt 41) / 2 := fun h ↦ h2 (by linarith)
    have hn2 : (4 : ℝ) ≠ 8 + Real.sqrt 32 := fun h ↦ h4 (by linarith)
    have hn3 : (4 : ℝ) ≠ (13 - Real.sqrt 41) / 2 := fun h ↦ h1 (by linarith)
    have hn4 : (4 : ℝ) ≠ 8 - Real.sqrt 32 := fun h ↦ h3 (by linarith)
    have hc0 : Multiset.count (4 : ℝ) {8 - Real.sqrt 32} = 0 :=
      Multiset.count_eq_zero.mpr (by simp [hn4])
    simp only [Multiset.insert_eq_cons, Multiset.count_cons_self,
      Multiset.count_cons_of_ne (show (4 : ℝ) ≠ 2 by norm_num),
      Multiset.count_cons_of_ne hn1, Multiset.count_cons_of_ne hn2,
      Multiset.count_cons_of_ne hn3, hc0]
  · rw [hspecL_eq]
    rcases hs97_7 with ⟨h1, h2⟩
    have hn1 : (3 : ℝ) ≠ (13 + Real.sqrt 97) / 2 := fun h ↦ h2 (by linarith)
    have hn2 : (3 : ℝ) ≠ (13 - Real.sqrt 97) / 2 := fun h ↦ h1 (by linarith)
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, not_or]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, hn1, hn1, by norm_num, hn2, hn2⟩
  · rw [hspecL_eq]
    rcases hs97_9 with ⟨h1, h2⟩
    have hn1 : (2 : ℝ) ≠ (13 + Real.sqrt 97) / 2 := fun h ↦ h2 (by linarith)
    have hn2 : (2 : ℝ) ≠ (13 - Real.sqrt 97) / 2 := fun h ↦ h1 (by linarith)
    have hc0 : Multiset.count (2 : ℝ) {(13 - Real.sqrt 97) / 2} = 0 :=
      Multiset.count_eq_zero.mpr (by simp [hn2])
    simp only [Multiset.insert_eq_cons, Multiset.count_cons_self,
      Multiset.count_cons_of_ne (show (2 : ℝ) ≠ 4 by norm_num),
      Multiset.count_cons_of_ne (show (2 : ℝ) ≠ 10 by norm_num),
      Multiset.count_cons_of_ne (show (2 : ℝ) ≠ 0 by norm_num),
      Multiset.count_cons_of_ne hn1, Multiset.count_cons_of_ne hn2, hc0]

/-- Witness showing `r₂ + k₂` vs `r₂ - k₂` have unequal `L`-multiplicities: on the
`(2, -2)`-co-regular signed graph `(K₃ ⊔ K₃, -)` (`((⊤ : SimpleGraph (Fin 3)) ⊕g ⊤, allNegSig _)`),
`r₂ + k₂ = 0` has `L`-multiplicity `0`, whereas `r₂ - k₂ = 4` has `L`-multiplicity `2`. -/
theorem prop5_multiplicity_zero_witness :
    let G : SimpleGraph (Fin 3 ⊕ Fin 3) := (⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 3))
    let σ := allNegSig G
    SimpleGraph.IsCoRegular σ 2 (-2) ∧
      (matrixSpectrum (G.signedLapMatrix σ ℝ)).count ((2 : ℝ) + (-2 : ℤ)) = 0 ∧
      (matrixSpectrum (G.signedLapMatrix σ ℝ)).count ((2 : ℝ) - (-2 : ℤ)) = 2 := by
  let K₃₃ : SimpleGraph (Fin 3 ⊕ Fin 3) := (⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 3))
  have hco : SimpleGraph.IsCoRegular (allNegSig K₃₃) 2 (-2) := by
    refine ⟨fun w ↦ by
        rcases w with w | w
        · dsimp only [K₃₃]; rw [degree_sum_inl]; fin_cases w <;> decide
        · dsimp only [K₃₃]; rw [degree_sum_inr]; fin_cases w <;> decide,
      fun v ↦ ?_⟩
    rw [← Int.cast_inj (α := ℚ), ← SimpleGraph.signedAdjMatrix_mulVec_one_apply]
    have hblkA : K₃₃.signedAdjMatrix (allNegSig K₃₃) ℚ =
        Matrix.fromBlocks
          ((⊤ : SimpleGraph (Fin 3)).signedAdjMatrix (allNegSig (⊤ : SimpleGraph (Fin 3))) ℚ)
          0 0
          ((⊤ : SimpleGraph (Fin 3)).signedAdjMatrix
            (allNegSig (⊤ : SimpleGraph (Fin 3))) ℚ) := by
      ext (u | u) (w | w)
      · by_cases huw : u = w
        · subst huw; simp [SimpleGraph.signedAdjMatrix_apply]
        · have h1 : K₃₃.Adj (.inl u) (.inl w) := huw
          have h2 : (⊤ : SimpleGraph (Fin 3)).Adj u w := huw
          simp [SimpleGraph.signedAdjMatrix_apply, h1, h2]
      · have hna : ¬ K₃₃.Adj (.inl u) (.inr w) := by simp [K₃₃]
        simp [SimpleGraph.signedAdjMatrix_apply, hna]
      · have hna : ¬ K₃₃.Adj (.inr u) (.inl w) := by simp [K₃₃]
        simp [SimpleGraph.signedAdjMatrix_apply, hna]
      · by_cases huw : u = w
        · subst huw; simp [SimpleGraph.signedAdjMatrix_apply]
        · have h1 : K₃₃.Adj (.inr u) (.inr w) := huw
          have h2 : (⊤ : SimpleGraph (Fin 3)).Adj u w := huw
          simp [SimpleGraph.signedAdjMatrix_apply, h1, h2]
    rw [hblkA]
    rcases v with v | v <;> fin_cases v <;>
      · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three,
          SimpleGraph.signedAdjMatrix_apply]
        norm_num
  have hK3_char : ((⊤ : SimpleGraph (Fin 3)).signedLapMatrix
      (allNegSig (⊤ : SimpleGraph (Fin 3))) ℝ).charpoly =
      (Polynomial.X - 4) * (Polynomial.X - 1) ^ 2 := by
    rw [charpoly_fin_three]
    have hdeg (v : Fin 3) : (⊤ : SimpleGraph (Fin 3)).degree v = 2 := by fin_cases v <;> decide
    simp [SimpleGraph.signedLapMatrix_apply_eq, SimpleGraph.signedLapMatrix_apply_ne, hdeg,
      Polynomial.C_ofNat]
    ring
  have hblk : K₃₃.signedLapMatrix (allNegSig K₃₃) ℝ =
      Matrix.fromBlocks
        ((⊤ : SimpleGraph (Fin 3)).signedLapMatrix (allNegSig (⊤ : SimpleGraph (Fin 3))) ℝ)
        0 0
        ((⊤ : SimpleGraph (Fin 3)).signedLapMatrix (allNegSig (⊤ : SimpleGraph (Fin 3))) ℝ) := by
    have hd2 (w : Fin 3) : (⊤ : SimpleGraph (Fin 3)).degree w = 2 := by fin_cases w <;> decide
    ext (u | u) (v | v)
    · by_cases huv : u = v
      · subst huv
        simp only [Matrix.fromBlocks_apply₁₁, SimpleGraph.signedLapMatrix_apply_eq, hd2]
        dsimp only [K₃₃]; rw [degree_sum_inl, hd2]
      · have hadj1 : K₃₃.Adj (.inl u) (.inl v) := huv
        have hadj2 : (⊤ : SimpleGraph (Fin 3)).Adj u v := huv
        simp [SimpleGraph.signedLapMatrix_apply_ne, huv, hadj1, hadj2]
    · have hna : ¬ K₃₃.Adj (.inl u) (.inr v) := by simp [K₃₃]
      simp [SimpleGraph.signedLapMatrix_apply_ne, hna]
    · have hna : ¬ K₃₃.Adj (.inr u) (.inl v) := by simp [K₃₃]
      simp [SimpleGraph.signedLapMatrix_apply_ne, hna]
    · by_cases huv : u = v
      · subst huv
        simp only [Matrix.fromBlocks_apply₂₂, SimpleGraph.signedLapMatrix_apply_eq, hd2]
        dsimp only [K₃₃]; rw [degree_sum_inr, hd2]
      · have hadj1 : K₃₃.Adj (.inr u) (.inr v) := huv
        have hadj2 : (⊤ : SimpleGraph (Fin 3)).Adj u v := huv
        simp [SimpleGraph.signedLapMatrix_apply_ne, huv, hadj1, hadj2]
  have hchar : (K₃₃.signedLapMatrix (allNegSig K₃₃) ℝ).charpoly =
      (Polynomial.X - 4) ^ 2 * (Polynomial.X - 1) ^ 4 := by
    rw [hblk, Matrix.charpoly_fromBlocks_zero₁₂, hK3_char]
    ring
  have hspec : matrixSpectrum (K₃₃.signedLapMatrix (allNegSig K₃₃) ℝ) =
      {4, 4, 1, 1, 1, 1} := by
    rw [matrixSpectrum_def, hchar, Polynomial.roots_mul
      (mul_ne_zero
        (pow_ne_zero _ (by simpa [Polynomial.C_ofNat] using Polynomial.X_sub_C_ne_zero (4 : ℝ)))
        (pow_ne_zero _ (by simpa [Polynomial.C_1] using Polynomial.X_sub_C_ne_zero (1 : ℝ)))),
      Polynomial.roots_pow, Polynomial.roots_pow,
      show (Polynomial.X - 4 : ℝ[X]).roots = {4} by
        simpa [Polynomial.C_ofNat] using Polynomial.roots_X_sub_C (4 : ℝ),
      show (Polynomial.X - 1 : ℝ[X]).roots = {1} by
        simpa [Polynomial.C_1] using Polynomial.roots_X_sub_C (1 : ℝ)]
    simp only [Multiset.nsmul_singleton, Multiset.replicate_succ, Multiset.replicate_zero,
      Multiset.insert_eq_cons, ← Multiset.singleton_add]
    ac_rfl
  refine ⟨hco, ?_, ?_⟩
  · rw [show ((2 : ℝ) + (-2 : ℤ)) = 0 by norm_num, hspec]
    simp
  · rw [show ((2 : ℝ) - (-2 : ℤ)) = 4 by norm_num, hspec]
    simp

end CoRegularPoleCounterexamples

/-! ### 4. Star `L`-Coronal, Star `Q`/`L` Cubics, and Marking Sharpness -/

section StarAndMarkingCounterexamples

/-- Opposite-sign signature on `SimpleGraph.starGraph (0 : Fin 3)` assigning `-1` to `{0, 1}` and
`+1` to `{0, 2}`. -/
def starThreeOppSig : (SimpleGraph.starGraph (0 : Fin 3)).EdgeLabeling ℤˣ :=
  SimpleGraph.EdgeLabeling.mk
    (fun u v _ ↦ if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) then -1 else 1)
    (fun _ _ _ ↦ by simp [or_comm, and_comm])

/-- Evaluation of `starThreeOppSig` on adjacent vertices. -/
@[simp, grind =] theorem starThreeOppSig_get {u v : Fin 3}
    (h : (SimpleGraph.starGraph (0 : Fin 3)).Adj u v) :
    starThreeOppSig.get u v h = if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) then -1 else 1 := rfl

/-- In `starThreeOppSig`, the center `0` has canonical mark `-1`. -/
theorem canonicalMark_starThreeOppSig_zero :
    SimpleGraph.canonicalMark starThreeOppSig 0 = -1 := by
  rw [SimpleGraph.canonicalMark_eq_neg_one_pow_negDegree,
    show SimpleGraph.negDegree starThreeOppSig 0 = 1 from by decide]
  decide

/-- Counterexample to the `+2nμ(v₁)` sign in the star `L`-coronal formula: on
`starGraph (0 : Fin 3)` with `starThreeOppSig` (`n = 2`, `μ(0) = -1`), the true `L`-coronal
`(3X - 1) / (X(X - 3))` differs from `((n + 1)X - (n² + 1) + 2nμ(0)) / (X(X - (n + 1))) = 3 / X`. -/
theorem lemma6_star_L_coronal_counterexample :
    ((SimpleGraph.starGraph (0 : Fin 3)).signedLapMatrix starThreeOppSig ℚ).coronal
        (fun u ↦ ((SimpleGraph.canonicalMark starThreeOppSig u : ℤ) : ℚ)) ≠
      (((2 + 1 : RatFunc ℚ) * RatFunc.X - ((2 : RatFunc ℚ) ^ 2 + 1) +
        2 * (2 : RatFunc ℚ) * RatFunc.C ((SimpleGraph.canonicalMark
          starThreeOppSig (0 : Fin 3) : ℤ) : ℚ)) /
        (RatFunc.X * (RatFunc.X - ((2 : RatFunc ℚ) + 1)))) := by
  rw [coronal_signedLapMatrix_starGraph_canonical (n := 2) (by simp) (0 : Fin 3) starThreeOppSig,
    canonicalMark_starThreeOppSig_zero]
  have hX3 : (RatFunc.X : RatFunc ℚ) - 3 ≠ 0 := fun h0 ↦ Polynomial.X_sub_C_ne_zero 3
    (RatFunc.algebraMap_injective ℚ (by simpa [RatFunc.algebraMap_eq_C] using h0))
  intro heq
  norm_num at heq
  have hmul := congrArg (· * (RatFunc.X * (RatFunc.X - 3))) heq
  field_simp [RatFunc.X_ne_zero, hX3] at hmul
  have hpoly : (3 : ℚ[X]) * Polynomial.X - 5 + 4 = 3 * Polynomial.X - 5 + -4 :=
    RatFunc.algebraMap_injective ℚ (by
      simpa only [map_sub, map_add, map_neg, map_mul, map_ofNat, RatFunc.algebraMap_X] using hmul)
  have h0 := congrArg (Polynomial.eval 0) hpoly
  norm_num at h0

/-- Unrepaired cubic polynomial using `n r₁` instead of `(n + 1) r₁` and `+ 2 n μ(v₁)` for both `Q`
and `L` star attachments. -/
noncomputable def paperStarQLCubic (r₁ n : ℕ) (α : ℝ) (μ : ℤˣ) : ℝ[X] :=
  Polynomial.X ^ 3 -
    Polynomial.C ((r₁ : ℝ) * ((n : ℝ) + 2) + ((n : ℝ) + 1) + α) * Polynomial.X ^ 2 +
    Polynomial.C ((r₁ : ℝ) * (2 * (n : ℝ) + 1) * ((r₁ : ℝ) + 1) + (n : ℝ) ^ 2 * (r₁ : ℝ) +
      (2 * (r₁ : ℝ) + (n : ℝ) + 1) * α - ((n : ℝ) + 1) * (α - (r₁ : ℝ)) ^ 2) * Polynomial.X -
    Polynomial.C ((n : ℝ) * (r₁ : ℝ) ^ 3 + ((n : ℝ) + 1) * (n : ℝ) * (r₁ : ℝ) ^ 2 +
      (r₁ : ℝ) ^ 2 * α + ((n : ℝ) + 1) * (r₁ : ℝ) * α -
      ((r₁ : ℝ) * ((n : ℝ) + 1) + ((n : ℝ) ^ 2 + 1) - 2 * (n : ℝ) * ((μ : ℤ) : ℝ)) *
        (α - (r₁ : ℝ)) ^ 2)

private lemma prod_eigenvalues₀_two {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.IsHermitian) (hms : matrixSpectrum M = {0, 2}) (f : ℝ → ℝ[X]) :
    (∏ i : Fin (Fintype.card (Fin 2)), f (hM.eigenvalues₀ i)) = f 0 * f 2 := by
  have hmap : Multiset.map (fun i ↦ f (hM.eigenvalues₀ i)) Finset.univ.val = {f 0, f 2} := by
    calc Multiset.map (fun i ↦ f (hM.eigenvalues₀ i)) Finset.univ.val
        = (Multiset.map hM.eigenvalues₀ Finset.univ.val).map f := (Multiset.map_map f _ _).symm
      _ = (matrixSpectrum M).map f := by rw [← matrixSpectrum_eq_map_eigenvalues₀ hM]
      _ = {f 0, f 2} := by rw [hms]; simp [Multiset.insert_eq_cons]
  rw [Finset.prod_eq_multiset_prod, hmap]
  simp [Multiset.insert_eq_cons]

/-- Counterexamples for the star `Q` and `L` cubic factorizations:
(1) on `K₂ * K₁,₁` (`r₁ = 1, n = 1, μ₂(0) = 1`), `5 ∈ S(Q)` and `0 ∈ S(L)`, whereas
`paperStarQLCubic 1 1 α 1` fails to vanish at `5` for both `Q(K₂)` eigenvalues (`α ∈ {0, 2}`) and
fails to vanish at `0` for both `L(K₂)` eigenvalues (`α ∈ {0, 2}`);
(2) on `K₂ * (K₁,₂, starThreeOppSig)` (`r₁ = 1, n = 2, μ₂(0) = -1`), flipping the `L`-coronal
sign `+2nμ(v₁)` makes `starQLCubic 1 2 0 (-4)` vanish at `0`, whereas `0 ∉ S(L)`. -/
theorem prop4_prop6_star_QL_cubic_counterexample :
    let K₂ : SimpleGraph (Fin 2) := ⊤
    let K₁₁ := SimpleGraph.starGraph (0 : Fin 2)
    let K₁₂ := SimpleGraph.starGraph (0 : Fin 3)
    let σpos₁ := SimpleGraph.allPositiveSignature K₂
    let σpos₂ := SimpleGraph.allPositiveSignature K₁₁
    let σ₁₁ := nbhdCoronaSig K₂ K₁₁ σpos₁ σpos₂
      (SimpleGraph.canonicalMark σpos₁) (SimpleGraph.canonicalMark σpos₂)
    let σ₁₂ := nbhdCoronaSig K₂ K₁₂ σpos₁ starThreeOppSig
      (SimpleGraph.canonicalMark σpos₁) (SimpleGraph.canonicalMark starThreeOppSig)
    ((5 : ℝ) ∈ matrixSpectrum ((nbhdCoronaGraph K₂ K₁₁).signedSignlessLapMatrix σ₁₁ ℝ) ∧
      (paperStarQLCubic 1 1 0 1).eval 5 ≠ 0 ∧ (paperStarQLCubic 1 1 2 1).eval 5 ≠ 0) ∧
      ((0 : ℝ) ∈ matrixSpectrum ((nbhdCoronaGraph K₂ K₁₁).signedLapMatrix σ₁₁ ℝ) ∧
         (paperStarQLCubic 1 1 0 1).eval 0 ≠ 0 ∧ (paperStarQLCubic 1 1 2 1).eval 0 ≠ 0) ∧
      ((starQLCubic 1 2 0 (-4)).eval 0 = 0 ∧
        (0 : ℝ) ∉ matrixSpectrum ((nbhdCoronaGraph K₂ K₁₂).signedLapMatrix σ₁₂ ℝ)) := by
  have hreg : (⊤ : SimpleGraph (Fin 2)).IsRegularOfDegree 1 := fun v ↦ by fin_cases v <;> decide
  have hμ₁ : IsMarkConsistent (⊤ : SimpleGraph (Fin 2))
      (SimpleGraph.allPositiveSignature (⊤ : SimpleGraph (Fin 2)))
      (SimpleGraph.canonicalMark (SimpleGraph.allPositiveSignature (⊤ : SimpleGraph (Fin 2)))) :=
    fun _ _ _ ↦ by simp [SimpleGraph.canonicalMark_allPositive]
  have hQ₂_char : ((⊤ : SimpleGraph (Fin 2)).signedSignlessLapMatrix
      (SimpleGraph.allPositiveSignature (⊤ : SimpleGraph (Fin 2))) ℝ).charpoly =
      Polynomial.X * (Polynomial.X - 2) := by
    rw [charpoly_fin_two]
    have hd (v : Fin 2) : (⊤ : SimpleGraph (Fin 2)).degree v = 1 := by fin_cases v <;> decide
    simp [SimpleGraph.signedSignlessLapMatrix_apply_eq,
      SimpleGraph.signedSignlessLapMatrix_apply_ne, hd]
    ring
  have hL₂_char : ((⊤ : SimpleGraph (Fin 2)).signedLapMatrix
      (SimpleGraph.allPositiveSignature (⊤ : SimpleGraph (Fin 2))) ℝ).charpoly =
      Polynomial.X * (Polynomial.X - 2) := by
    rw [charpoly_fin_two]
    have hd (v : Fin 2) : (⊤ : SimpleGraph (Fin 2)).degree v = 1 := by fin_cases v <;> decide
    simp [SimpleGraph.signedLapMatrix_apply_eq,
      SimpleGraph.signedLapMatrix_apply_ne, hd]
    ring
  have hmsQ₂ : matrixSpectrum ((⊤ : SimpleGraph (Fin 2)).signedSignlessLapMatrix
      (SimpleGraph.allPositiveSignature (⊤ : SimpleGraph (Fin 2))) ℝ) = {0, 2} := by
    rw [matrixSpectrum_def, hQ₂_char, Polynomial.roots_mul
      (mul_ne_zero Polynomial.X_ne_zero
        (by simpa [Polynomial.C_ofNat] using Polynomial.X_sub_C_ne_zero (2 : ℝ))),
      Polynomial.roots_X,
      show (Polynomial.X - 2 : ℝ[X]).roots = {2} by
        simpa [Polynomial.C_ofNat] using Polynomial.roots_X_sub_C (2 : ℝ)]
    rfl
  have hmsL₂ : matrixSpectrum ((⊤ : SimpleGraph (Fin 2)).signedLapMatrix
      (SimpleGraph.allPositiveSignature (⊤ : SimpleGraph (Fin 2))) ℝ) = {0, 2} := by
    rw [matrixSpectrum_def, hL₂_char, Polynomial.roots_mul
      (mul_ne_zero Polynomial.X_ne_zero
        (by simpa [Polynomial.C_ofNat] using Polynomial.X_sub_C_ne_zero (2 : ℝ))),
      Polynomial.roots_X,
      show (Polynomial.X - 2 : ℝ[X]).roots = {2} by
        simpa [Polynomial.C_ofNat] using Polynomial.roots_X_sub_C (2 : ℝ)]
    rfl
  have hQ_eig := (⊤ : SimpleGraph (Fin 2)).isHermitian_signedSignlessLapMatrix
    (SimpleGraph.allPositiveSignature (⊤ : SimpleGraph (Fin 2))) ℝ
  have hL_eig := (⊤ : SimpleGraph (Fin 2)).isHermitian_signedLapMatrix
    (SimpleGraph.allPositiveSignature (⊤ : SimpleGraph (Fin 2))) ℝ
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [mem_matrixSpectrum_iff_isRoot, Polynomial.IsRoot,
      charpoly_signedSignlessLapMatrix_nbhdCorona_starGraph (n := 1) (by omega)
        (by simp) (0 : Fin 2) (SimpleGraph.allPositiveSignature (SimpleGraph.starGraph (0 : Fin 2)))
        hreg hμ₁,
      SimpleGraph.canonicalMark_allPositive,
      show (2 * ((1 : ℕ) : ℝ) * (((1 : ℤˣ) : ℤ) : ℝ) : ℝ) = 2 by norm_num,
      prod_eigenvalues₀_two hQ_eig hmsQ₂ (fun α ↦ starQLCubic 1 1 α 2)]
    have h5 : (starQLCubic 1 1 2 2).eval 5 = 0 := by
      rw [starQLCubic_def]; norm_num
    simp [Polynomial.eval_mul, h5]
  · rw [paperStarQLCubic]; norm_num
  · rw [paperStarQLCubic]; norm_num
  · rw [mem_matrixSpectrum_iff_isRoot, Polynomial.IsRoot,
      charpoly_signedLapMatrix_nbhdCorona_starGraph (n := 1) (by omega)
        (by simp) (0 : Fin 2) (SimpleGraph.allPositiveSignature (SimpleGraph.starGraph (0 : Fin 2)))
        hreg hμ₁,
      SimpleGraph.canonicalMark_allPositive,
      show (-(2 * ((1 : ℕ) : ℝ) * (((1 : ℤˣ) : ℤ) : ℝ)) : ℝ) = -2 by norm_num,
      prod_eigenvalues₀_two hL_eig hmsL₂ (fun α ↦ starQLCubic 1 1 α (-2))]
    have h0 : (starQLCubic 1 1 0 (-2)).eval 0 = 0 := by
      rw [starQLCubic_def]; norm_num
    simp [Polynomial.eval_mul, h0]
  · rw [paperStarQLCubic]; norm_num
  · rw [paperStarQLCubic]; norm_num
  · rw [starQLCubic_def]; norm_num
  · rw [mem_matrixSpectrum_iff_isRoot, Polynomial.IsRoot,
      charpoly_signedLapMatrix_nbhdCorona_starGraph (n := 2) (by omega)
        (by simp) (0 : Fin 3) starThreeOppSig hreg hμ₁,
      canonicalMark_starThreeOppSig_zero,
      show (-(2 * ((2 : ℕ) : ℝ) * (((-1 : ℤˣ) : ℤ) : ℝ)) : ℝ) = 4 by norm_num,
      prod_eigenvalues₀_two hL_eig hmsL₂ (fun α ↦ starQLCubic 1 2 α 4)]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, starQLCubic_def]
    norm_num

/-- Canonical-marking counterexample to Lemma 1 (`main.tex:217–240`): there exists a `1`-net-regular
`6`-vertex signed graph whose canonical marking is non-constant and whose canonical `A`-coronal
equals `(6 X - 4) / ((X - 1) (X + 2)) ≠ 6 / (X - 1)`. -/
theorem lemma1_netRegular_canonicalMark_counterexample :
    ∃ (G : SimpleGraph (Fin 6)) (_ : DecidableRel G.Adj) (σ : G.EdgeLabeling ℤˣ),
      SimpleGraph.IsNetRegular σ 1 ∧ (¬ ∃ r, G.IsRegularOfDegree r) ∧
      SimpleGraph.canonicalMark σ 0 ≠ SimpleGraph.canonicalMark σ 2 ∧
      (G.signedAdjMatrix σ ℚ).coronal (fun u ↦ ((SimpleGraph.canonicalMark σ u : ℤ) : ℚ)) =
        (6 * RatFunc.X - 4) / ((RatFunc.X - 1) * (RatFunc.X + 2)) ∧
      (G.signedAdjMatrix σ ℚ).coronal (fun u ↦ ((SimpleGraph.canonicalMark σ u : ℤ) : ℚ)) ≠
        6 / (RatFunc.X - 1) :=
  SimpleGraph.exists_isNetRegular_coronal_canonicalMark_ne

/-- Sharpness witness for canonical marking on the second factor: for `(P₂, allPositive)`
(`(1, 1)`-co-regular) equipped with the non-canonical marking `![1, -1]`, the `A`-, `Q`-, and
`L`-coronals equal `2 / (X + 1)`, `2 / X`, and `2 / (X - 2)` rather than the canonical-marking
formulas `2 / (X - 1)`, `2 / (X - 2)`, and `2 / X`. -/
theorem nonCanonicalMark_pathTwo_coronal_witness :
    let K₂ := SimpleGraph.pathGraph 2
    let σ := SimpleGraph.allPositiveSignature K₂
    let μ : Fin 2 → ℚ := fun v ↦ (((![1, -1] : Fin 2 → ℤˣ) v : ℤ) : ℚ)
    ((K₂.signedAdjMatrix σ ℚ).coronal μ = 2 / (RatFunc.X + 1) ∧
        (K₂.signedAdjMatrix σ ℚ).coronal μ ≠ 2 / (RatFunc.X - 1)) ∧
      ((K₂.signedSignlessLapMatrix σ ℚ).coronal μ = 2 / RatFunc.X ∧
        (K₂.signedSignlessLapMatrix σ ℚ).coronal μ ≠ 2 / (RatFunc.X - 2)) ∧
      ((K₂.signedLapMatrix σ ℚ).coronal μ = 2 / (RatFunc.X - 2) ∧
        (K₂.signedLapMatrix σ ℚ).coronal μ ≠ 2 / RatFunc.X) := by
  have hXsub (a : ℚ) : (RatFunc.X : RatFunc ℚ) - RatFunc.C a ≠ 0 := fun h0 ↦
    Polynomial.X_sub_C_ne_zero a
      (RatFunc.algebraMap_injective ℚ (by simpa [RatFunc.algebraMap_eq_C] using h0))
  have hXp1 : (RatFunc.X : RatFunc ℚ) + 1 ≠ 0 := by simpa [sub_neg_eq_add] using hXsub (-1)
  have hXm1 : (RatFunc.X : RatFunc ℚ) - 1 ≠ 0 := by simpa using hXsub 1
  have hXm2 : (RatFunc.X : RatFunc ℚ) - 2 ≠ 0 := by simpa using hXsub 2
  have hdeg (v : Fin 2) : (SimpleGraph.pathGraph 2).degree v = 1 := by fin_cases v <;> decide
  have h01 : (SimpleGraph.pathGraph 2).Adj 0 1 := by decide
  have h10 : (SimpleGraph.pathGraph 2).Adj 1 0 := by decide
  let μ : Fin 2 → ℚ := fun v ↦ (((![1, -1] : Fin 2 → ℤˣ) v : ℤ) : ℚ)
  have hμdot : μ ⬝ᵥ μ = 2 := by simp [dotProduct, μ]; norm_num
  have hA : ((SimpleGraph.pathGraph 2).signedAdjMatrix
      (SimpleGraph.allPositiveSignature (SimpleGraph.pathGraph 2)) ℚ) *ᵥ μ = (-1 : ℚ) • μ := by
    ext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, SimpleGraph.signedAdjMatrix_apply, h01, h10, μ]
  have hQ : ((SimpleGraph.pathGraph 2).signedSignlessLapMatrix
      (SimpleGraph.allPositiveSignature (SimpleGraph.pathGraph 2)) ℚ) *ᵥ μ = (0 : ℚ) • μ := by
    ext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, SimpleGraph.signlessLapMatrix_def,
        SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply, hdeg, h01, h10, μ]
  have hL : ((SimpleGraph.pathGraph 2).signedLapMatrix
      (SimpleGraph.allPositiveSignature (SimpleGraph.pathGraph 2)) ℚ) *ᵥ μ = (2 : ℚ) • μ := by
    ext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, SimpleGraph.lapMatrix,
        SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply, hdeg, h01, h10, μ]
      <;> norm_num
  have hAcor : ((SimpleGraph.pathGraph 2).signedAdjMatrix
      (SimpleGraph.allPositiveSignature (SimpleGraph.pathGraph 2)) ℚ).coronal μ =
      2 / (RatFunc.X + 1) := by
    rw [Matrix.coronal_eq_div_of_mulVec hA, hμdot]; norm_num
  have hQcor : ((SimpleGraph.pathGraph 2).signedSignlessLapMatrix
      (SimpleGraph.allPositiveSignature (SimpleGraph.pathGraph 2)) ℚ).coronal μ =
      2 / RatFunc.X := by
    rw [Matrix.coronal_eq_div_of_mulVec hQ, hμdot]; norm_num
  have hLcor : ((SimpleGraph.pathGraph 2).signedLapMatrix
      (SimpleGraph.allPositiveSignature (SimpleGraph.pathGraph 2)) ℚ).coronal μ =
      2 / (RatFunc.X - 2) := by
    rw [Matrix.coronal_eq_div_of_mulVec hL, hμdot]; norm_num
  refine ⟨⟨hAcor, ?_⟩, ⟨hQcor, ?_⟩, ⟨hLcor, ?_⟩⟩
  · intro heq
    rw [hAcor] at heq
    have hmul := congrArg (· * ((RatFunc.X + 1) * (RatFunc.X - 1))) heq
    field_simp [hXp1, hXm1] at hmul
    have hp : (Polynomial.X : ℚ[X]) - 1 = Polynomial.X + 1 :=
      RatFunc.algebraMap_injective ℚ
        (by simpa only [map_add, map_sub, map_one, RatFunc.algebraMap_X] using hmul)
    have hv := congrArg (Polynomial.eval 0) hp; norm_num at hv
  · intro heq
    rw [hQcor] at heq
    have hmul := congrArg (· * (RatFunc.X * (RatFunc.X - 2))) heq
    field_simp [RatFunc.X_ne_zero, hXm2] at hmul
    have hp : (Polynomial.X : ℚ[X]) - 2 = Polynomial.X :=
      RatFunc.algebraMap_injective ℚ
        (by simpa only [map_sub, map_ofNat, RatFunc.algebraMap_X] using hmul)
    have hv := congrArg (Polynomial.eval 0) hp; norm_num at hv
  · intro heq
    rw [hLcor] at heq
    have hmul := congrArg (· * ((RatFunc.X - 2) * RatFunc.X)) heq
    field_simp [RatFunc.X_ne_zero, hXm2] at hmul
    have hp : (Polynomial.X : ℚ[X]) = Polynomial.X - 2 :=
      RatFunc.algebraMap_injective ℚ
        (by simpa only [map_sub, map_ofNat, RatFunc.algebraMap_X] using hmul)
    have hv := congrArg (Polynomial.eval 0) hp; norm_num at hv

end StarAndMarkingCounterexamples

end Papers.arxiv_2310_12814
