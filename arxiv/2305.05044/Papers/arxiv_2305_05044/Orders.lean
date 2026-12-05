module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Ignacio García-García, Daniel
   Marín-Aragón, Adrián Sánchez-Loureiro, Alberto Vigneron-Tenorio, "Some properties of affine
   $\mathcal C$-semigroups", arXiv:2305.05044, https://arxiv.org/abs/2305.05044. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finsupp.MonomialOrder
public import Mathlib.Data.Finsupp.MonomialOrder.DegLex
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2305_05044.Defs

import Mathlib.Data.Finsupp.Weight
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Order.WellFoundedSet

/-!
# Relative Partial Orders, Monomial Orders, Frobenius Vectors, and Lemma 1

This module continues the formalization of Section 1 of García-García, Marín-Aragón,
Sánchez-Loureiro, and Vigneron-Tenorio (*Some properties of affine $\mathcal{C}$-semigroups*,
`arXiv:2305.05044`): the relative partial order $\le_L$, monomial orders on $\mathbb{N}^p$
(including nonsingular integer matrix orderings), finite initial segments, the Frobenius vector
$F(S)$, initial segments $\mathcal{N}(S)$, and Lemma 1 ($g(S) \le t(S) n(S)$).

## Main declarations

- `relLe`, `maximalsRelLe`: the cone/semigroup partial order $\mathbf{x} \le_L \mathbf{y}$ and
  its maximal elements.
- `ordSyn`, `matrixMonomialOrder`, `HasFiniteInitialSegments`, `IsFrobeniusVector`,
  `frobeniusVector`, `belowFrobeniusSet`: monomial orders on `Fin p → ℕ`, Frobenius vectors,
  and initial segments $\mathcal{N}(S)$.
- `exists_pseudoFrobenius_add_eq_of_mem_gapSet`, `genus_le_type_mul_encard`,
  `genus_le_type_mul`: lifting gaps to pseudo-Frobenius elements and Lemma 1
  ($g(S) \le t(S) n(S)$).
-/

namespace Papers.arxiv_2305_05044

@[expose] public section

/-! ### Relative partial order $\le_L$ and monomial orders on $\mathbb{N}^p$ -/

/-- The partial order $\mathbf{x} \le_L \mathbf{y}$ defined by $\mathbf{y} - \mathbf{x} \in L$,
expressed without truncated subtraction as `∃ z ∈ L, x + z = y`. -/
def relLe {p : ℕ} (L : Set (Fin p → ℕ)) (x y : Fin p → ℕ) : Prop :=
  ∃ z ∈ L, x + z = y

/-- Definitional unfolding of `relLe`. -/
lemma relLe_iff {p : ℕ} {L : Set (Fin p → ℕ)} {x y : Fin p → ℕ} :
    relLe L x y ↔ ∃ z ∈ L, x + z = y :=
  Iff.rfl

/-- `relLe L` is reflexive whenever `0 ∈ L`. -/
lemma relLe_refl {p : ℕ} {L : Set (Fin p → ℕ)} (h0 : (0 : Fin p → ℕ) ∈ L) (x : Fin p → ℕ) :
    relLe L x x :=
  ⟨0, h0, add_zero x⟩

/-- `relLe L` is transitive whenever `L` is closed under addition. -/
lemma relLe_trans {p : ℕ} {L : Set (Fin p → ℕ)}
    (hadd : ∀ a ∈ L, ∀ b ∈ L, a + b ∈ L) {x y z : Fin p → ℕ}
    (hxy : relLe L x y) (hyz : relLe L y z) : relLe L x z := by
  obtain ⟨u, hu, rfl⟩ := hxy
  obtain ⟨v, hv, rfl⟩ := hyz
  exact ⟨u + v, hadd u hu v hv, (add_assoc x u v).symm⟩

/-- `relLe L` is antisymmetric on `Fin p → ℕ` for any subset `L`. -/
lemma relLe_antisymm {p : ℕ} {L : Set (Fin p → ℕ)} {x y : Fin p → ℕ}
    (hxy : relLe L x y) (hyx : relLe L y x) : x = y := by
  obtain ⟨u, -, rfl⟩ := hxy
  obtain ⟨v, -, h⟩ := hyx
  have huv : u + v = 0 := add_left_cancel (a := x) (by simpa [add_assoc] using h)
  have hu0 : u = 0 := (add_eq_zero.mp huv).1
  simp [hu0]

/-- `relLe L x y` implies coordinatewise `x ≤ y`. -/
lemma le_of_relLe {p : ℕ} {L : Set (Fin p → ℕ)} {x y : Fin p → ℕ} (h : relLe L x y) :
    x ≤ y := by
  obtain ⟨z, -, rfl⟩ := h
  exact le_self_add

/-- The maximal elements of `A` with respect to `relLe L`. -/
def maximalsRelLe {p : ℕ} (L A : Set (Fin p → ℕ)) : Set (Fin p → ℕ) :=
  {a ∈ A | ∀ b ∈ A, relLe L a b → b = a}

/-- Membership in `maximalsRelLe L A`. -/
lemma mem_maximalsRelLe_iff {p : ℕ} {L A : Set (Fin p → ℕ)} {a : Fin p → ℕ} :
    a ∈ maximalsRelLe L A ↔ a ∈ A ∧ ∀ b ∈ A, relLe L a b → b = a :=
  Iff.rfl

/-- Every nonempty finite subset `A : Finset (Fin p → ℕ)` has a maximal element under `relLe L`. -/
lemma exists_mem_maximalsRelLe_of_nonempty {p : ℕ} (L : Set (Fin p → ℕ))
    {A : Finset (Fin p → ℕ)} (hne : A.Nonempty) :
    ∃ a ∈ A, a ∈ maximalsRelLe L (A : Set (Fin p → ℕ)) := by
  obtain ⟨a, haA, hmax⟩ := A.exists_maximal hne
  refine ⟨a, haA, Finset.mem_coe.mpr haA, fun b hb hrel ↦ ?_⟩
  rcases eq_or_ne b a with rfl | hne_ba
  · rfl
  · exfalso
    have hlt : a < b := lt_of_le_of_ne (le_of_relLe hrel) hne_ba.symm
    exact not_le_of_gt hlt (hmax (Finset.mem_coe.mp hb) hlt.le)

/-- Additive order-preserving equivalence from `Fin p → ℕ` into the ordered value monoid `m.syn`
of a `MonomialOrder (Fin p)`. -/
noncomputable def ordSyn {p : ℕ} (m : MonomialOrder (Fin p)) : (Fin p → ℕ) ≃+ m.syn :=
  Finsupp.addEquivFunOnFinite.symm.trans m.toSyn

/-- Definitional unfolding of `ordSyn`. -/
lemma ordSyn_def {p : ℕ} (m : MonomialOrder (Fin p)) (x : Fin p → ℕ) :
    ordSyn m x = m.toSyn (Finsupp.addEquivFunOnFinite.symm x) :=
  rfl

/-- `ordSyn m` is injective. -/
lemma ordSyn_injective {p : ℕ} (m : MonomialOrder (Fin p)) :
    Function.Injective (ordSyn m) :=
  (ordSyn m).injective

/-- `ordSyn m` is monotone with respect to coordinatewise order on `Fin p → ℕ`. -/
lemma ordSyn_monotone {p : ℕ} (m : MonomialOrder (Fin p)) {x y : Fin p → ℕ} (h : x ≤ y) :
    ordSyn m x ≤ ordSyn m y := by
  rw [ordSyn_def, ordSyn_def]
  exact m.toSyn_monotone fun i ↦ h i

/-- Every element of `Fin p → ℕ` is `≥ 0` under `ordSyn m`. -/
lemma zero_le_ordSyn {p : ℕ} (m : MonomialOrder (Fin p)) (x : Fin p → ℕ) :
    0 ≤ ordSyn m x := by
  rw [← map_zero (ordSyn m)]
  exact ordSyn_monotone m fun i ↦ Nat.zero_le (x i)

/-- `0 < ordSyn m x` iff `x ≠ 0`. -/
lemma zero_lt_ordSyn_iff {p : ℕ} (m : MonomialOrder (Fin p)) (x : Fin p → ℕ) :
    0 < ordSyn m x ↔ x ≠ 0 := by
  rw [lt_iff_le_and_ne]
  refine ⟨fun ⟨_, hne⟩ hx0 ↦ hne (by simp [hx0]), fun hx0 ↦ ⟨zero_le_ordSyn m x, ?_⟩⟩
  intro h0
  rw [← map_zero (ordSyn m)] at h0
  exact hx0 ((ordSyn_injective m) h0.symm)

/-- `ordSyn m` is strictly monotone with respect to coordinatewise strict inequality. -/
lemma ordSyn_strictMono {p : ℕ} (m : MonomialOrder (Fin p)) {x y : Fin p → ℕ} (h : x < y) :
    ordSyn m x < ordSyn m y :=
  (ordSyn_monotone m h.le).lt_of_ne fun heq ↦ h.ne ((ordSyn_injective m) heq)

/-- Every nonempty set `S : Set (Fin p → ℕ)` has a minimum element under `ordSyn m`. -/
lemma exists_min_ordSyn {p : ℕ} (m : MonomialOrder (Fin p)) {S : Set (Fin p → ℕ)}
    (hne : S.Nonempty) :
    ∃ a ∈ S, ∀ b ∈ S, ordSyn m a ≤ ordSyn m b := by
  have himg : (ordSyn m '' S).Nonempty := hne.image _
  let minVal : m.syn := WellFounded.min wellFounded_lt (ordSyn m '' S) himg
  have hmem : minVal ∈ ordSyn m '' S := WellFounded.min_mem wellFounded_lt (ordSyn m '' S) himg
  obtain ⟨a, haS, haEq⟩ := hmem
  refine ⟨a, haS, fun b hbS ↦ ?_⟩
  rw [haEq]
  exact not_lt.mp (WellFounded.not_lt_min wellFounded_lt (ordSyn m '' S) ⟨b, hbS, rfl⟩)

/-- Every nonempty finite set `A : Finset (Fin p → ℕ)` has a maximum element under `ordSyn m`. -/
lemma exists_max_ordSyn {p : ℕ} (m : MonomialOrder (Fin p)) {A : Finset (Fin p → ℕ)}
    (hne : A.Nonempty) :
    ∃ a ∈ A, ∀ b ∈ A, ordSyn m b ≤ ordSyn m a := by
  let maxVal : m.syn := (A.image (ordSyn m)).max' (hne.image _)
  obtain ⟨a, haA, haEq⟩ := Finset.mem_image.mp (Finset.max'_mem (A.image (ordSyn m)) (hne.image _))
  refine ⟨a, haA, fun b hbA ↦ ?_⟩
  rw [haEq]
  exact Finset.le_max' (A.image (ordSyn m)) (ordSyn m b) (Finset.mem_image_of_mem _ hbA)

/-! ### Nonsingular integer matrix monomial orders -/

/-- A `p × p` integer matrix `M` has lexicographically positive columns if each column
`j ↦ (i ↦ M i j)` is strictly positive in `Lex (Fin p → ℤ)`. -/
def Matrix.IsLexPositiveCols {p : ℕ} (M : Matrix (Fin p) (Fin p) ℤ) : Prop :=
  ∀ j : Fin p, (0 : Lex (Fin p → ℤ)) < toLex (fun i ↦ M i j)

end

private noncomputable def matrixMulVecHom {p : ℕ} (M : Matrix (Fin p) (Fin p) ℤ) :
    (Fin p →₀ ℕ) →+ Lex (Fin p → ℤ) where
  toFun x := toLex (M.mulVec fun j ↦ (x j : ℤ))
  map_zero' := by
    apply ofLex.injective
    rw [ofLex_zero]
    ext i
    simp [Matrix.mulVec, dotProduct]
  map_add' x y := by
    apply ofLex.injective
    rw [ofLex_add]
    ext i
    simp [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]

private lemma matrixMulVecHom_injective {p : ℕ} {M : Matrix (Fin p) (Fin p) ℤ}
    (hdet : M.det ≠ 0) : Function.Injective (matrixMulVecHom M) := by
  let MQ : Matrix (Fin p) (Fin p) ℚ := M.map Int.cast
  have hdetQ : MQ.det ≠ 0 := by
    have hmap : MQ.det = (M.det : ℚ) := (RingHom.map_det (Int.castRingHom ℚ) M).symm
    rw [hmap]
    exact Int.cast_ne_zero.mpr hdet
  have hunit : IsUnit MQ := (Matrix.isUnit_iff_isUnit_det MQ).mpr (Ne.isUnit hdetQ)
  intro x y hxy
  have hvec : MQ.mulVec (fun j ↦ ((x j : ℤ) : ℚ)) = MQ.mulVec (fun j ↦ ((y j : ℤ) : ℚ)) := by
    ext i
    have hi : (ofLex (matrixMulVecHom M x)) i = (ofLex (matrixMulVecHom M y)) i :=
      congr_fun (congrArg ofLex hxy) i
    simpa [MQ, matrixMulVecHom, Matrix.mulVec, dotProduct] using
      congrArg (Int.cast : ℤ → ℚ) hi
  have hinj := Matrix.mulVec_injective_of_isUnit hunit hvec
  ext j
  exact Nat.cast_injective (Int.cast_injective (congr_fun hinj j))

private lemma ofLex_sum_finset {p : ℕ} {α : Type*} (s : Finset α)
    (f : α → Lex (Fin p → ℤ)) :
    ofLex (∑ a ∈ s, f a) = ∑ a ∈ s, ofLex (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ofLex_add, ih]

private lemma matrixMulVecHom_monotone {p : ℕ} {M : Matrix (Fin p) (Fin p) ℤ}
    (hpos : Matrix.IsLexPositiveCols M) : Monotone (matrixMulVecHom M) := by
  intro x y hxy
  suffices hdiff : (0 : Lex (Fin p → ℤ)) ≤ matrixMulVecHom M (y - x) by
    have heq : x + (y - x) = y := add_tsub_cancel_of_le hxy
    have hadd : matrixMulVecHom M x + matrixMulVecHom M (y - x) = matrixMulVecHom M y := by
      rw [← map_add, heq]
    calc
      matrixMulVecHom M x = matrixMulVecHom M x + 0 := (add_zero _).symm
      _ ≤ matrixMulVecHom M x + matrixMulVecHom M (y - x) := add_le_add_right hdiff _
      _ = matrixMulVecHom M y := hadd
  let z : Fin p →₀ ℕ := y - x
  have hz_eq : matrixMulVecHom M z =
      ∑ j ∈ z.support, z j • toLex (fun i ↦ M i j) := by
    apply ofLex.injective
    rw [ofLex_sum_finset]
    ext i
    simp only [matrixMulVecHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ofLex_toLex,
      Matrix.mulVec, dotProduct, Finset.sum_apply]
    rw [← Finset.sum_subset (Finset.subset_univ z.support)]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      change M i j * (z j : ℤ) = (z j • (fun k ↦ M k j)) i
      simp [mul_comm]
    · intro j _ hj
      simp [Finsupp.notMem_support_iff.mp hj]
  rw [hz_eq]
  exact Finset.sum_nonneg fun j _ ↦ nsmul_nonneg (hpos j).le (z j)

public section

/-- A nonsingular `p × p` integer matrix `M` with lexicographically positive columns induces a
`MonomialOrder (Fin p)` matching the paper's $M$-ordering. -/
noncomputable def matrixMonomialOrder {p : ℕ} (M : Matrix (Fin p) (Fin p) ℤ)
    (hdet : M.det ≠ 0) (hpos : Matrix.IsLexPositiveCols M) : MonomialOrder (Fin p) where
  syn := AddMonoidHom.mrange (matrixMulVecHom M)
  addCommMonoidSyn := inferInstance
  linearOrderSyn := inferInstance
  isOrderedAddMonoid_syn := inferInstance
  toSyn :=
    { toFun := fun x ↦ ⟨matrixMulVecHom M x, x, rfl⟩
      invFun := fun y ↦ Classical.choose y.2
      left_inv := fun x ↦ matrixMulVecHom_injective hdet
        (Classical.choose_spec (⟨x, rfl⟩ : ∃ a, matrixMulVecHom M a = matrixMulVecHom M x))
      right_inv := fun y ↦ Subtype.ext (Classical.choose_spec y.2)
      map_add' := fun x y ↦ Subtype.ext (map_add (matrixMulVecHom M) x y) }
  toSyn_monotone x y hxy :=
    Subtype.mk_le_mk.mpr (matrixMulVecHom_monotone hpos hxy)
  wellFoundedLT_syn :=
    WellFounded.wellFounded_iff_has_min.mpr fun U hUne ↦ by
      let emb : (Fin p → ℕ) ↪ (Fin p →₀ ℕ) := Finsupp.addEquivFunOnFinite.symm.toEmbedding
      let S : Set (Fin p → ℕ) :=
        {x | (⟨matrixMulVecHom M (emb x), emb x, rfl⟩ :
          AddMonoidHom.mrange (matrixMulVecHom M)) ∈ U}
      have hSne : S.Nonempty := by
        obtain ⟨⟨v, x, rfl⟩, hvU⟩ := hUne
        refine ⟨Finsupp.addEquivFunOnFinite x, ?_⟩
        simpa [S, emb] using hvU
      let MSet : Set (Fin p → ℕ) := {b ∈ S | Minimal (· ∈ S) b}
      have hM_anti : IsAntichain (· ≤ ·) MSet := by
        intro x hx y hy hne hxy
        exact hne (le_antisymm hxy (hy.2.2 hx.1 hxy))
      have hM_pwo : MSet.IsPWO := Set.isPWO_of_wellQuasiOrderedLE MSet
      have hM_fin : MSet.Finite := hM_anti.finite_of_partiallyWellOrderedOn hM_pwo
      have hM_ne : MSet.Nonempty := by
        obtain ⟨a, haS⟩ := hSne
        obtain ⟨b, hba, hbmin⟩ := (Set.isPWO_of_wellQuasiOrderedLE S).exists_le_minimal haS
        exact ⟨b, hbmin.1, hbmin⟩
      let B : Finset (Fin p → ℕ) := hM_fin.toFinset
      have hB_ne : B.Nonempty := hM_fin.toFinset_nonempty.mpr hM_ne
      let minVal : Lex (Fin p → ℤ) :=
        (B.image fun b ↦ matrixMulVecHom M (emb b)).min' (hB_ne.image _)
      obtain ⟨b₀, hb₀B, hb₀Eq⟩ := Finset.mem_image.mp
        (Finset.min'_mem (B.image fun b ↦ matrixMulVecHom M (emb b)) (hB_ne.image _))
      have hb₀M : b₀ ∈ MSet := hM_fin.mem_toFinset.mp hb₀B
      refine ⟨⟨matrixMulVecHom M (emb b₀), emb b₀, rfl⟩, hb₀M.1, fun ⟨w, y, hy⟩ hyU hlt ↦ ?_⟩
      subst hy
      have hyS : Finsupp.addEquivFunOnFinite y ∈ S := by
        simpa [S, emb] using hyU
      obtain ⟨b, hby, hbmin⟩ := (Set.isPWO_of_wellQuasiOrderedLE S).exists_le_minimal hyS
      have hbB : b ∈ B := hM_fin.mem_toFinset.mpr ⟨hbmin.1, hbmin⟩
      have hle1 : minVal ≤ matrixMulVecHom M (emb b) :=
        Finset.min'_le (B.image fun b ↦ matrixMulVecHom M (emb b)) _
          (Finset.mem_image_of_mem _ hbB)
      have hle2 : matrixMulVecHom M (emb b) ≤ matrixMulVecHom M y := by
        have hby' : emb b ≤ y := fun i ↦ hby i
        exact matrixMulVecHom_monotone hpos hby'
      have hlt' : matrixMulVecHom M y < matrixMulVecHom M (emb b₀) := Subtype.mk_lt_mk.mp hlt
      rw [hb₀Eq] at hlt'
      exact not_le_of_gt hlt' (le_trans hle1 hle2)

/-- Strict comparison under `matrixMonomialOrder`. -/
lemma matrixMonomialOrder_lt_iff {p : ℕ} (M : Matrix (Fin p) (Fin p) ℤ)
    (hdet : M.det ≠ 0) (hpos : Matrix.IsLexPositiveCols M) (a b : Fin p → ℕ) :
    ordSyn (matrixMonomialOrder M hdet hpos) a < ordSyn (matrixMonomialOrder M hdet hpos) b ↔
      toLex (M.mulVec fun j ↦ (a j : ℤ)) < toLex (M.mulVec fun j ↦ (b j : ℤ)) :=
  Subtype.mk_lt_mk

/-- Weak comparison under `matrixMonomialOrder`. -/
lemma matrixMonomialOrder_le_iff {p : ℕ} (M : Matrix (Fin p) (Fin p) ℤ)
    (hdet : M.det ≠ 0) (hpos : Matrix.IsLexPositiveCols M) (a b : Fin p → ℕ) :
    ordSyn (matrixMonomialOrder M hdet hpos) a ≤ ordSyn (matrixMonomialOrder M hdet hpos) b ↔
      toLex (M.mulVec fun j ↦ (a j : ℤ)) ≤ toLex (M.mulVec fun j ↦ (b j : ℤ)) :=
  Subtype.mk_le_mk

end

@[expose] public section

/-! ### Initial segments, Frobenius vector, and Lemma 1 -/

/-- A monomial order `m` on `Fin p → ℕ` has finite initial segments if
`{x | ordSyn m x ≤ ordSyn m f}` is finite for every `f : Fin p → ℕ`. -/
def HasFiniteInitialSegments {p : ℕ} (m : MonomialOrder (Fin p)) : Prop :=
  ∀ f : Fin p → ℕ, {x : Fin p → ℕ | ordSyn m x ≤ ordSyn m f}.Finite

/-- Definitional unfolding of `HasFiniteInitialSegments`. -/
lemma hasFiniteInitialSegments_iff {p : ℕ} (m : MonomialOrder (Fin p)) :
    HasFiniteInitialSegments m ↔
      ∀ f : Fin p → ℕ, {x : Fin p → ℕ | ordSyn m x ≤ ordSyn m f}.Finite :=
  Iff.rfl

/-- Any monomial order refining a strictly positive `ℕ`-weight has finite initial segments. -/
theorem hasFiniteInitialSegments_of_nat_weight {p : ℕ} (m : MonomialOrder (Fin p))
    (w : Fin p → ℕ) (hw : ∀ i, w i ≠ 0)
    (href : ∀ a b : Fin p → ℕ, (∑ i, a i * w i) < (∑ i, b i * w i) → ordSyn m a < ordSyn m b) :
    HasFiniteInitialSegments m := by
  intro f
  let bound : ℕ := ∑ i, f i * w i
  let box : Finset (Fin p → ℕ) := Fintype.piFinset fun _ : Fin p ↦ Finset.range (bound + 1)
  refine box.finite_toSet.subset fun x hx ↦ ?_
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_range, Nat.lt_succ_iff]
  have hwt : ∑ j, x j * w j ≤ bound := by
    by_contra! hgt
    exact not_lt_of_ge hx (href f x hgt)
  have hterm : x i * w i ≤ ∑ j, x j * w j :=
    Finset.single_le_sum (f := fun j ↦ x j * w j) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  have hwpos : 1 ≤ w i := Nat.pos_of_ne_zero (hw i)
  calc
    x i = x i * 1 := (mul_one _).symm
    _ ≤ x i * w i := Nat.mul_le_mul_left _ hwpos
    _ ≤ bound := le_trans hterm hwt

/-- `MonomialOrder.degLex` on `Fin p → ℕ` has finite initial segments. -/
theorem hasFiniteInitialSegments_degLex (p : ℕ) :
    HasFiniteInitialSegments (MonomialOrder.degLex (σ := Fin p)) := by
  refine hasFiniteInitialSegments_of_nat_weight MonomialOrder.degLex (fun _ ↦ 1)
    (fun _ ↦ one_ne_zero) fun a b hab ↦ ?_
  rw [ordSyn_def, ordSyn_def, MonomialOrder.degLex_lt_iff, Finsupp.DegLex.lt_iff,
    ofDegLex_toDegLex, ofDegLex_toDegLex]
  left
  have hdeg : ∀ v : Fin p → ℕ, (Finsupp.addEquivFunOnFinite.symm v).degree = ∑ i, v i * 1 := by
    intro v
    rw [Finsupp.degree_eq_weight_one, Finsupp.weight_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (Finsupp.equivFunOnFinite.symm v) i • (1 : ℕ) = v i * 1
    rw [Finsupp.equivFunOnFinite_symm_apply_apply, smul_eq_mul]
  rw [hdeg a, hdeg b]
  exact hab

/-- A matrix monomial order whose first row has strictly positive entries has finite initial
segments. -/
theorem hasFiniteInitialSegments_matrixMonomialOrder {p : ℕ} (hp : 0 < p)
    (M : Matrix (Fin p) (Fin p) ℤ) (hdet : M.det ≠ 0) (hpos : Matrix.IsLexPositiveCols M)
    (hrow0 : ∀ j : Fin p, 0 < M ⟨0, hp⟩ j) :
    HasFiniteInitialSegments (matrixMonomialOrder M hdet hpos) := by
  let w : Fin p → ℕ := fun j ↦ (M ⟨0, hp⟩ j).toNat
  have hw : ∀ j, w j ≠ 0 := fun j ↦ (Int.lt_toNat.mpr (hrow0 j)).ne'
  refine hasFiniteInitialSegments_of_nat_weight (matrixMonomialOrder M hdet hpos) w hw
    fun a b hab ↦ ?_
  rw [matrixMonomialOrder_lt_iff]
  refine ⟨⟨0, hp⟩, fun j hj ↦ (Nat.not_lt_zero _ hj).elim, ?_⟩
  have hcast : ∀ v : Fin p → ℕ,
      (M.mulVec fun j ↦ (v j : ℤ)) ⟨0, hp⟩ = ((∑ j : Fin p, v j * w j : ℕ) : ℤ) := by
    intro v
    change ∑ j : Fin p, M ⟨0, hp⟩ j * (v j : ℤ) = _
    push_cast
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : ((w j : ℕ) : ℤ) = M ⟨0, hp⟩ j := Int.toNat_of_nonneg (hrow0 j).le
    rw [hj, mul_comm]
  change (M.mulVec fun j ↦ (a j : ℤ)) ⟨0, hp⟩ < (M.mulVec fun j ↦ (b j : ℤ)) ⟨0, hp⟩
  rw [hcast a, hcast b]
  exact Nat.cast_lt.mpr hab

/-- Predicate stating that `f` is the Frobenius vector $F(S)$ of `S` in `C` with respect to `m`. -/
def IsFrobeniusVector {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ)) (m : MonomialOrder (Fin p))
    (f : Fin p → ℕ) : Prop :=
  f ∈ gapSet C S ∧ ∀ x ∈ gapSet C S, ordSyn m x ≤ ordSyn m f

/-- Definitional unfolding of `IsFrobeniusVector`. -/
lemma isFrobeniusVector_iff {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ)) (m : MonomialOrder (Fin p))
    (f : Fin p → ℕ) :
    IsFrobeniusVector C S m f ↔ f ∈ gapSet C S ∧ ∀ x ∈ gapSet C S, ordSyn m x ≤ ordSyn m f :=
  Iff.rfl

/-- Uniqueness of the Frobenius vector. -/
lemma IsFrobeniusVector.unique {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    {m : MonomialOrder (Fin p)} {f₁ f₂ : Fin p → ℕ}
    (h1 : IsFrobeniusVector C S m f₁) (h2 : IsFrobeniusVector C S m f₂) : f₁ = f₂ :=
  ordSyn_injective m (le_antisymm (h2.2 f₁ h1.1) (h1.2 f₂ h2.1))

/-- Every Frobenius vector is nonzero. -/
lemma IsFrobeniusVector.ne_zero {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    {m : MonomialOrder (Fin p)} {f : Fin p → ℕ} (hf : IsFrobeniusVector C S m f) : f ≠ 0 :=
  ne_zero_of_mem_gapSet hf.1

/-- The Frobenius vector $F(S) = \max_{\preceq} \mathcal{H}(S)$ of a `C`-semigroup with nonempty
gap set. -/
noncomputable def frobeniusVector {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ))
    (h : IsCSemigroup C S) (m : MonomialOrder (Fin p)) (hne : (gaps C S h).Nonempty) :
    Fin p → ℕ :=
  (ordSyn m).symm ((gaps C S h).image (ordSyn m) |>.max' (hne.image _))

/-- `frobeniusVector C S h m hne` belongs to `gaps C S h`. -/
lemma frobeniusVector_mem_gaps {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ))
    (h : IsCSemigroup C S) (m : MonomialOrder (Fin p)) (hne : (gaps C S h).Nonempty) :
    frobeniusVector C S h m hne ∈ gaps C S h := by
  have hmem := Finset.max'_mem ((gaps C S h).image (ordSyn m)) (hne.image _)
  obtain ⟨a, ha, haEq⟩ := Finset.mem_image.mp hmem
  have heq : frobeniusVector C S h m hne = a := by
    simp [frobeniusVector, ← haEq]
  rwa [heq]

/-- `frobeniusVector C S h m hne` belongs to `gapSet C S`. -/
lemma frobeniusVector_mem_gapSet {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ))
    (h : IsCSemigroup C S) (m : MonomialOrder (Fin p)) (hne : (gaps C S h).Nonempty) :
    frobeniusVector C S h m hne ∈ gapSet C S :=
  mem_gaps_iff.mp (frobeniusVector_mem_gaps C S h m hne)

/-- Every gap of `S` is `≤ frobeniusVector C S h m hne` under `ordSyn m`. -/
lemma le_frobeniusVector {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ))
    (h : IsCSemigroup C S) (m : MonomialOrder (Fin p)) (hne : (gaps C S h).Nonempty)
    {x : Fin p → ℕ} (hx : x ∈ gapSet C S) :
    ordSyn m x ≤ ordSyn m (frobeniusVector C S h m hne) := by
  have hx' : x ∈ gaps C S h := mem_gaps_iff.mpr hx
  have hle := Finset.le_max' ((gaps C S h).image (ordSyn m)) (ordSyn m x)
    (Finset.mem_image_of_mem _ hx')
  simpa [frobeniusVector] using hle

/-- `frobeniusVector C S h m hne` satisfies `IsFrobeniusVector C S m`. -/
lemma isFrobeniusVector_frobeniusVector {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ))
    (h : IsCSemigroup C S) (m : MonomialOrder (Fin p)) (hne : (gaps C S h).Nonempty) :
    IsFrobeniusVector C S m (frobeniusVector C S h m hne) :=
  ⟨frobeniusVector_mem_gapSet C S h m hne, fun _ hx ↦ le_frobeniusVector C S h m hne hx⟩

/-- Any element satisfying `IsFrobeniusVector C S m f` equals `frobeniusVector C S h m hne`. -/
lemma IsFrobeniusVector.eq_frobeniusVector {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    {h : IsCSemigroup C S} {m : MonomialOrder (Fin p)} {f : Fin p → ℕ}
    (hf : IsFrobeniusVector C S m f) (hne : (gaps C S h).Nonempty) :
    f = frobeniusVector C S h m hne :=
  hf.unique (isFrobeniusVector_frobeniusVector C S h m hne)

/-- If `IsFrobeniusVector C S m f` holds, then `gaps C S h` is nonempty. -/
lemma IsFrobeniusVector.nonempty_gaps {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    {h : IsCSemigroup C S} {m : MonomialOrder (Fin p)} {f : Fin p → ℕ}
    (hf : IsFrobeniusVector C S m f) : (gaps C S h).Nonempty :=
  ⟨f, mem_gaps_iff.mpr hf.1⟩

/-- The set $\mathcal{N}(S) = \{\mathbf{x} \in S \mid \mathbf{x} \preceq f\}$ of semigroup
elements below a vector `f` (typically `f = F(S)`). -/
def belowFrobeniusSet {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) (m : MonomialOrder (Fin p))
    (f : Fin p → ℕ) : Set (Fin p → ℕ) :=
  {x ∈ S | ordSyn m x ≤ ordSyn m f}

/-- Membership in `belowFrobeniusSet S m f`. -/
lemma mem_belowFrobeniusSet_iff {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)}
    {m : MonomialOrder (Fin p)} {f x : Fin p → ℕ} :
    x ∈ belowFrobeniusSet S m f ↔ x ∈ S ∧ ordSyn m x ≤ ordSyn m f :=
  Iff.rfl

/-- Under `HasFiniteInitialSegments m`, `belowFrobeniusSet S m f` is finite. -/
lemma belowFrobeniusSet_finite {p : ℕ} (S : AddSubmonoid (Fin p → ℕ))
    {m : MonomialOrder (Fin p)} (hfin : HasFiniteInitialSegments m) (f : Fin p → ℕ) :
    (belowFrobeniusSet S m f).Finite :=
  (hfin f).subset fun _ hx ↦ hx.2

/-- Every gap `x ∈ gapSet C S` can be lifted to a pseudo-Frobenius element `g = x + s` with
`s ∈ S`. -/
theorem exists_pseudoFrobenius_add_eq_of_mem_gapSet {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    (h : IsCSemigroup C S) (m : MonomialOrder (Fin p)) {x : Fin p → ℕ} (hx : x ∈ gapSet C S) :
    ∃ g ∈ pseudoFrobeniusSet C S, ∃ s ∈ S, x + s = g := by
  let A : Set (Fin p → ℕ) := {s ∈ S | x + s ∈ gapSet C S}
  have hA_fin : A.Finite := by
    refine (h.finite_gaps.preimage (f := fun s ↦ x + s) ?_).subset fun s hs ↦ hs.2
    intro s₁ _ s₂ _ hEq
    exact add_left_cancel hEq
  have hA_ne : (hA_fin.toFinset.image fun s ↦ x + s).Nonempty := by
    refine ⟨x + 0, Finset.mem_image.mpr ⟨0, hA_fin.mem_toFinset.mpr ⟨zero_mem S, ?_⟩, rfl⟩⟩
    simpa using hx
  obtain ⟨g, hg_img, hg_max⟩ := exists_max_ordSyn m hA_ne
  obtain ⟨s₀, hs₀A, rfl⟩ := Finset.mem_image.mp hg_img
  have hs₀ : s₀ ∈ S ∧ x + s₀ ∈ gapSet C S := hA_fin.mem_toFinset.mp hs₀A
  refine ⟨x + s₀, mem_pseudoFrobeniusSet_iff.mpr ⟨hs₀.2, fun t htS ht0 ↦ ?_⟩, s₀, hs₀.1, rfl⟩
  by_contra hnotS
  have htC : x + (s₀ + t) ∈ C := by
    rw [← add_assoc]
    exact add_mem (mem_gapSet_iff.mp hs₀.2).1 (h.le htS)
  have hnotS' : x + (s₀ + t) ∉ S := by
    rw [← add_assoc]
    exact hnotS
  have hst_mem : s₀ + t ∈ hA_fin.toFinset :=
    hA_fin.mem_toFinset.mpr ⟨add_mem hs₀.1 htS, mem_gapSet_iff.mpr ⟨htC, hnotS'⟩⟩
  have hle := hg_max (x + (s₀ + t)) (Finset.mem_image_of_mem _ hst_mem)
  have hlt : ordSyn m (x + s₀) < ordSyn m (x + (s₀ + t)) := by
    have hadd : ordSyn m (x + (s₀ + t)) = ordSyn m (x + s₀) + ordSyn m t := by
      rw [← add_assoc, map_add]
    rw [hadd]
    exact lt_add_of_pos_right (ordSyn m (x + s₀)) ((zero_lt_ordSyn_iff m t).mpr ht0)
  exact not_lt_of_ge hle hlt

/-- **Lemma 1** (`arXiv:2305.05044`, Section 1, cardinal form in `ℕ∞`): for any `C`-semigroup `S`
with nonempty gap set and Frobenius vector `f = F(S)`,
`g(S) ≤ t(S) * #N(S)` holds unconditionally in `ℕ∞`. -/
theorem genus_le_type_mul_encard {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    (h : IsCSemigroup C S) (m : MonomialOrder (Fin p)) (hne : (gaps C S h).Nonempty) :
    (genus C S h : ℕ∞) ≤
      (type C S h : ℕ∞) * (belowFrobeniusSet S m (frobeniusVector C S h m hne)).encard := by
  classical
  let f := frobeniusVector C S h m hne
  have hex : ∀ x ∈ gapSet C S, ∃ g ∈ pseudoFrobenius C S h, ∃ s ∈ S, x + s = g := by
    intro x hx
    obtain ⟨g, hg, s, hs, heq⟩ := exists_pseudoFrobenius_add_eq_of_mem_gapSet h m hx
    exact ⟨g, mem_pseudoFrobenius_iff.mpr hg, s, hs, heq⟩
  let cand : (Fin p → ℕ) → Finset (Fin p → ℕ) :=
    fun x ↦ (pseudoFrobenius C S h).filter fun g ↦ ∃ s ∈ S, x + s = g
  have hcand_ne : ∀ x ∈ gapSet C S, (cand x).Nonempty := by
    intro x hx
    obtain ⟨g, hg, s, hs, heq⟩ := hex x hx
    exact ⟨g, Finset.mem_filter.mpr ⟨hg, s, hs, heq⟩⟩
  let fx : (Fin p → ℕ) → (Fin p → ℕ) :=
    fun x ↦ if hx : x ∈ gapSet C S then
      (ordSyn m).symm (((cand x).image (ordSyn m)).min' ((hcand_ne x hx).image _))
    else 0
  have hfx_mem : ∀ x ∈ gapSet C S, fx x ∈ cand x := by
    intro x hx
    have hne_c : (cand x).Nonempty := hcand_ne x hx
    have hmin := Finset.min'_mem ((cand x).image (ordSyn m)) (hne_c.image _)
    obtain ⟨g, hg, hgEq⟩ := Finset.mem_image.mp hmin
    have hEq : fx x = g := by
      dsimp only [fx]
      simp only [hx, ↓reduceDIte]
      simp [← hgEq]
    rwa [hEq]
  let sx : (Fin p → ℕ) → (Fin p → ℕ) := fun x ↦ natVecSub (fx x) x
  have hsum : ∀ x ∈ gapSet C S, x + sx x = fx x := by
    intro x hx
    obtain ⟨_, s, _, heq⟩ := Finset.mem_filter.mp (hfx_mem x hx)
    exact add_natVecSub_of_add_eq heq
  have hsx_mem : ∀ x ∈ gapSet C S, sx x ∈ belowFrobeniusSet S m f := by
    intro x hx
    obtain ⟨hgPF, s, hsS, heq⟩ := Finset.mem_filter.mp (hfx_mem x hx)
    have hsx_eq : sx x = s := natVecSub_eq_of_add_eq heq
    refine ⟨hsx_eq ▸ hsS, ?_⟩
    have hfx_gap : fx x ∈ gapSet C S :=
      (mem_pseudoFrobeniusSet_iff.mp (mem_pseudoFrobenius_iff.mp hgPF)).1
    have hle_f : ordSyn m (fx x) ≤ ordSyn m f := le_frobeniusVector C S h m hne hfx_gap
    have hle_fx : ordSyn m (sx x) ≤ ordSyn m (fx x) := by
      rw [← hsum x hx, map_add]
      exact le_add_of_nonneg_left (zero_le_ordSyn m x)
    exact le_trans hle_fx hle_f
  have hinj : Set.InjOn (fun x ↦ (fx x, sx x)) (gapSet C S) := by
    intro x₁ hx₁ x₂ hx₂ hpair
    have h1 : fx x₁ = fx x₂ := (Prod.mk.inj hpair).1
    have h2 : sx x₁ = sx x₂ := (Prod.mk.inj hpair).2
    have hsum1 := hsum x₁ hx₁
    have hsum2 := hsum x₂ hx₂
    rw [h1, h2] at hsum1
    exact add_right_cancel (hsum1.trans hsum2.symm)
  have hmaps : Set.MapsTo (fun x ↦ (fx x, sx x)) (gapSet C S)
      (pseudoFrobeniusSet C S ×ˢ belowFrobeniusSet S m f) := by
    intro x hx
    refine ⟨mem_pseudoFrobenius_iff.mp (Finset.mem_filter.mp (hfx_mem x hx)).1, hsx_mem x hx⟩
  rw [genus_coe_enat_eq_encard, type_coe_enat_eq_encard, ← Set.encard_prod]
  exact Set.encard_le_encard_of_injOn hmaps hinj

/-- **Lemma 1** (`arXiv:2305.05044`, Section 1, natural-number form): when `N(S)` is finite
(in particular for any monomial order with finite initial segments), `g(S) ≤ t(S) * n(S)` in `ℕ`. -/
theorem genus_le_type_mul {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    (h : IsCSemigroup C S) (m : MonomialOrder (Fin p)) (hne : (gaps C S h).Nonempty)
    (hNfin : (belowFrobeniusSet S m (frobeniusVector C S h m hne)).Finite) :
    genus C S h ≤
      type C S h * (belowFrobeniusSet S m (frobeniusVector C S h m hne)).ncard := by
  have henc := genus_le_type_mul_encard h m hne
  rw [← hNfin.cast_ncard_eq, ← Nat.cast_mul, Nat.cast_le] at henc
  exact henc

end

end Papers.arxiv_2305_05044
