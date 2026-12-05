module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kaygorodov, Dolores Martín Barquero,
   Cándido Martín González, "Conservative algebras of $2$-dimensional algebras, V",
   arXiv:2301.00388, https://arxiv.org/abs/2301.00388v1, DOI:
   https://doi.org/10.33048/semi.2025.22.039. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2301_00388/README.md.
-/

public import PaperLib.Algebra.NonAssociative.MultiplicationAlgebra
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2301_00388.KantorAlgebras
public import TauCeti.RingTheory.Jacobson.NonUnital

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Jacobson.Semiprimary
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.Jacobson.Basic

/-!
# Section 1: Multiplication Algebras, Basis Graphs, and the 4-Dimensional Algebra $S_2$

Formalization of Section 1 of *Conservative algebras of $2$-dimensional algebras, V*
(`arXiv:2301.00388v1`, lines 189–477) by Ivan Kaygorodov, Dolores Martín Barquero, and
Cándido Martín González.

## Main declarations

- `Papers.arxiv_2301_00388.s2_stronglyConnected_of_three_ne_zero`: strong connectedness of the
  basis graph of $S_2(\mathbb{F})$ when $\mathrm{char}(\mathbb{F}) \neq 3$.
- `Papers.arxiv_2301_00388.s2_char3_tree_fixedPoints`,
  `Papers.arxiv_2301_00388.s2Char3Ideal13`, `Papers.arxiv_2301_00388.s2Char3Ideal123`,
  `Papers.arxiv_2301_00388.s2Char3Ideal134`: fixed points of `tree` and proper ideals in
  $\mathrm{char}(\mathbb{F}) = 3$ with zero-product quotients.
- `Papers.arxiv_2301_00388.ideal_span_of_tree_eq_of_monomial`: repaired Section 1 Lemma 1
  (line 270) for monomial bases.
- `Papers.arxiv_2301_00388.simplicity_iff_graph_and_orbit`: Section 1 Lemma `\label{ohcum}`.
- `Papers.arxiv_2301_00388.mulAlg_eq_top_of_centralSimple`,
  `Papers.arxiv_2301_00388.mulAlg_eq_top_of_algClosedSimple`: repaired Lemma `\label{caip}`.
- `Papers.arxiv_2301_00388.mulAlg_jacobson_density`: Section 1 Proposition (line 323).
- `Papers.arxiv_2301_00388.mulAlg_eq_top_iff_graph_and_matrixUnits`,
  `Papers.arxiv_2301_00388.matrixUnit_col_closure`: Proposition `\label{atunrojo}` and
  Remark `\label{locomia}`.
- `Papers.arxiv_2301_00388.s2_mulAlg_eq_top_and_isSimple`,
  `Papers.arxiv_2301_00388.s2_char3_structure`: Section 1 Theorem (line 353), including the
  repaired nilpotency identity $(\mathrm{rad}(\mathcal{M}))^2 = 0$ and quotient
  $\mathcal{M}/\mathrm{rad}(\mathcal{M}) \simeq M_2(\mathbb{F})$ in characteristic $3$.
-/

public section

namespace Papers.arxiv_2301_00388

open NonAssocAlgebra

/-! ### 1. Basis graph of $S_2(\mathbb{F})$ in characteristic $\neq 3$ and $= 3$ -/

private theorem basisLe_of_mulRight {F A ι : Type*} [Field F] [NonUnitalNonAssocRing A]
    [Module F A] [SMulCommClass F A A] [IsScalarTower F A A] (b : Module.Basis ι F A)
    {i j k : ι} {c : F} (hc : c ≠ 0) (hmul : b i * b j = c • b k) :
    basisLe b i k :=
  (basisLe_def b i k).mpr
    ⟨c⁻¹ • LinearMap.mulRight F (b j), SMulMemClass.smul_mem c⁻¹ (mulRight_mem_unitalMulAlg _), by
      rw [LinearMap.smul_apply, LinearMap.mulRight_apply, hmul, smul_smul, inv_mul_cancel₀ hc,
        one_smul]⟩

private theorem basisLe_of_mulLeft {F A ι : Type*} [Field F] [NonUnitalNonAssocRing A]
    [Module F A] [SMulCommClass F A A] [IsScalarTower F A A] (b : Module.Basis ι F A)
    {i j k : ι} {c : F} (hc : c ≠ 0) (hmul : b j * b i = c • b k) :
    basisLe b i k :=
  (basisLe_def b i k).mpr
    ⟨c⁻¹ • LinearMap.mulLeft F (b j), SMulMemClass.smul_mem c⁻¹ (mulLeft_mem_unitalMulAlg _), by
      rw [LinearMap.smul_apply, LinearMap.mulLeft_apply, hmul, smul_smul, inv_mul_cancel₀ hc,
        one_smul]⟩

/-- When $\mathrm{char}(\mathbb{F}) \neq 3$, the basis graph of $S_2(\mathbb{F})$ relative to
`s2Basis F` is strongly connected. -/
theorem s2_stronglyConnected_of_three_ne_zero {F : Type*} [Field F] (h3 : (3 : F) ≠ 0) :
    ∀ i j : Fin 4, basisLe (s2Basis F) i j := by
  have h01 : basisLe (s2Basis F) 0 1 :=
    basisLe_of_mulRight (s2Basis F) (neg_ne_zero.mpr h3) s2_e0_mul_e1
  have h12 : basisLe (s2Basis F) 1 2 :=
    basisLe_of_mulRight (s2Basis F) one_ne_zero (by simpa using s2_e1_mul_e3)
  have h23 : basisLe (s2Basis F) 2 3 :=
    basisLe_of_mulRight (s2Basis F) (neg_ne_zero.mpr h3) s2_e2_mul_e2
  have h20 : basisLe (s2Basis F) 2 0 :=
    basisLe_of_mulRight (s2Basis F) (neg_ne_zero.mpr one_ne_zero)
      (by simpa using s2_e2_mul_e1)
  have h32 : basisLe (s2Basis F) 3 2 :=
    basisLe_of_mulLeft (s2Basis F) one_ne_zero (by simpa using s2_e1_mul_e3)
  have h02 : basisLe (s2Basis F) 0 2 := basisLe_trans _ h01 h12
  have h03 : basisLe (s2Basis F) 0 3 := basisLe_trans _ h02 h23
  have h13 : basisLe (s2Basis F) 1 3 := basisLe_trans _ h12 h23
  have h10 : basisLe (s2Basis F) 1 0 := basisLe_trans _ h12 h20
  have h21 : basisLe (s2Basis F) 2 1 := basisLe_trans _ h20 h01
  have h30 : basisLe (s2Basis F) 3 0 := basisLe_trans _ h32 h20
  have h31 : basisLe (s2Basis F) 3 1 := basisLe_trans _ h30 h01
  intro i j
  fin_cases i <;> fin_cases j
  · exact basisLe_refl _ 0
  · exact h01
  · exact h02
  · exact h03
  · exact h10
  · exact basisLe_refl _ 1
  · exact h12
  · exact h13
  · exact h20
  · exact h21
  · exact basisLe_refl _ 2
  · exact h23
  · exact h30
  · exact h31
  · exact h32
  · exact basisLe_refl _ 3

/-- In characteristic $3$, the two-sided ideal $I_{13} = \mathbb{F} e_1 \oplus \mathbb{F} e_3$ of
$S_2(\mathbb{F})$. -/
noncomputable def s2Char3Ideal13 (F : Type*) [Field F] : Submodule F (S2 F) :=
  Submodule.span F {s2Basis F 0, s2Basis F 2}

/-- In characteristic $3$, the $3$-dimensional two-sided ideal
$I_{123} = \mathbb{F} e_1 \oplus \mathbb{F} e_2 \oplus \mathbb{F} e_3$ of $S_2(\mathbb{F})$. -/
noncomputable def s2Char3Ideal123 (F : Type*) [Field F] : Submodule F (S2 F) :=
  Submodule.span F {s2Basis F 0, s2Basis F 1, s2Basis F 2}

/-- In characteristic $3$, the $3$-dimensional two-sided ideal
$I_{134} = \mathbb{F} e_1 \oplus \mathbb{F} e_3 \oplus \mathbb{F} e_4$ of $S_2(\mathbb{F})$. -/
noncomputable def s2Char3Ideal134 (F : Type*) [Field F] : Submodule F (S2 F) :=
  Submodule.span F {s2Basis F 0, s2Basis F 2, s2Basis F 3}

private theorem mem_s2Char3Ideal13_iff {F : Type*} [Field F] (x : S2 F) :
    x ∈ s2Char3Ideal13 F ↔ x.toFun 1 = 0 ∧ x.toFun 3 = 0 := by
  rw [s2Char3Ideal13, Submodule.mem_span_pair]
  constructor
  · rintro ⟨a, b, rfl⟩
    simp
  · rintro ⟨h1, h3⟩
    refine ⟨x.toFun 0, x.toFun 2, ?_⟩
    ext i; fin_cases i <;> simp [h1, h3]

private theorem mem_s2Char3Ideal123_iff {F : Type*} [Field F] (x : S2 F) :
    x ∈ s2Char3Ideal123 F ↔ x.toFun 3 = 0 := by
  rw [s2Char3Ideal123, Submodule.mem_span_insert]
  simp only [Submodule.mem_span_pair]
  constructor
  · rintro ⟨a, _, ⟨b, c, rfl⟩, rfl⟩
    simp
  · intro h3
    refine ⟨x.toFun 0, _, ⟨x.toFun 1, x.toFun 2, rfl⟩, ?_⟩
    ext i; fin_cases i <;> simp [h3]

private theorem mem_s2Char3Ideal134_iff {F : Type*} [Field F] (x : S2 F) :
    x ∈ s2Char3Ideal134 F ↔ x.toFun 1 = 0 := by
  rw [s2Char3Ideal134, Submodule.mem_span_insert]
  simp only [Submodule.mem_span_pair]
  constructor
  · rintro ⟨a, _, ⟨b, c, rfl⟩, rfl⟩
    simp
  · intro h1
    refine ⟨x.toFun 0, _, ⟨x.toFun 2, x.toFun 3, rfl⟩, ?_⟩
    ext i; fin_cases i <;> simp [h1]

/-- In characteristic $3$, $I_{13}$, $I_{123}$, and $I_{134}$ are two-sided ideals of
$S_2(\mathbb{F})$, with $S_2(\mathbb{F}) \cdot S_2(\mathbb{F}) \subseteq I_{134}$ and
$S_2(\mathbb{F}) \cdot S_2(\mathbb{F}) \subseteq I_{123}$ (so both $S_2/I_{134}$ and
$S_2/I_{123}$ have zero multiplication). -/
theorem s2_char3_ideals {F : Type*} [Field F] (h3 : (3 : F) = 0) :
    IsTwoSidedIdealSubmodule F (s2Char3Ideal13 F) ∧
    IsTwoSidedIdealSubmodule F (s2Char3Ideal123 F) ∧
    IsTwoSidedIdealSubmodule F (s2Char3Ideal134 F) ∧
    (∀ a b : S2 F, a * b ∈ s2Char3Ideal134 F) ∧
    (∀ a b : S2 F, a * b ∈ s2Char3Ideal123 F) := by
  have hmul123 : ∀ a b : S2 F, a * b ∈ s2Char3Ideal123 F := fun a b ↦ by
    rw [mem_s2Char3Ideal123_iff, S2.mul_toFun_three]
    linear_combination (a.toFun 0 * b.toFun 3 - a.toFun 2 * b.toFun 2) * h3
  have hmul134 : ∀ a b : S2 F, a * b ∈ s2Char3Ideal134 F := fun a b ↦ by
    rw [mem_s2Char3Ideal134_iff, S2.mul_toFun_one]
    linear_combination (-(a.toFun 0 * b.toFun 1) + a.toFun 1 * b.toFun 0) * h3
  refine ⟨⟨fun a x _ ↦ ?_, fun x _ a ↦ ?_⟩,
    ⟨fun a x _ ↦ hmul123 a x, fun x _ a ↦ hmul123 x a⟩,
    ⟨fun a x _ ↦ hmul134 a x, fun x _ a ↦ hmul134 x a⟩, hmul134, hmul123⟩
  · exact (mem_s2Char3Ideal13_iff (a * x)).mpr
      ⟨(mem_s2Char3Ideal134_iff (a * x)).mp (hmul134 a x),
       (mem_s2Char3Ideal123_iff (a * x)).mp (hmul123 a x)⟩
  · exact (mem_s2Char3Ideal13_iff (x * a)).mpr
      ⟨(mem_s2Char3Ideal134_iff (x * a)).mp (hmul134 x a),
       (mem_s2Char3Ideal123_iff (x * a)).mp (hmul123 x a)⟩

/-- In characteristic $3$, the basis graph of $S_2(\mathbb{F})$ has exact reachability closures,
so the five fixed points of `basisTree (s2Basis F)` are `∅`, `{0, 2}`, `{0, 1, 2}`,
`{0, 2, 3}`, and `Set.univ`. -/
theorem s2_char3_tree_fixedPoints {F : Type*} [Field F] (h3 : (3 : F) = 0) :
    ∀ S : Set (Fin 4), basisTree (s2Basis F) S = S ↔
      S = ∅ ∨ S = {0, 2} ∨ S = {0, 1, 2} ∨ S = {0, 2, 3} ∨ S = Set.univ := by
  have h1F : (1 : F) ≠ 0 := one_ne_zero
  have h02 : basisLe (s2Basis F) 0 2 :=
    basisLe_of_mulRight (s2Basis F) h1F (by simpa using s2_e0_mul_e2)
  have h20 : basisLe (s2Basis F) 2 0 :=
    basisLe_of_mulRight (s2Basis F) (neg_ne_zero.mpr h1F)
      (by simpa using s2_e2_mul_e1)
  have h32 : basisLe (s2Basis F) 3 2 :=
    basisLe_of_mulLeft (s2Basis F) h1F (by simpa using s2_e1_mul_e3)
  have h30 : basisLe (s2Basis F) 3 0 := basisLe_trans _ h32 h20
  have h12 : basisLe (s2Basis F) 1 2 :=
    basisLe_of_mulRight (s2Basis F) h1F (by simpa using s2_e1_mul_e3)
  have h10 : basisLe (s2Basis F) 1 0 := basisLe_trans _ h12 h20
  have hNo : ∀ i j : Fin 4, basisLe (s2Basis F) i j →
      (i = 0 → j = 0 ∨ j = 2) ∧
      (i = 1 → j = 0 ∨ j = 1 ∨ j = 2) ∧
      (i = 2 → j = 0 ∨ j = 2) ∧
      (i = 3 → j = 0 ∨ j = 2 ∨ j = 3) := by
    intro i j hij
    rw [basisLe_def] at hij
    rcases hij with ⟨T, hT, hTij⟩
    have h13_inv : ∀ x, x ∈ s2Char3Ideal13 F → T x ∈ s2Char3Ideal13 F :=
      fun x hx ↦ apply_mem_of_mem_unitalMulAlg (s2_char3_ideals h3).1 hT hx
    have h123_inv : ∀ x, x ∈ s2Char3Ideal123 F → T x ∈ s2Char3Ideal123 F :=
      fun x hx ↦ apply_mem_of_mem_unitalMulAlg (s2_char3_ideals h3).2.1 hT hx
    have h134_inv : ∀ x, x ∈ s2Char3Ideal134 F → T x ∈ s2Char3Ideal134 F :=
      fun x hx ↦ apply_mem_of_mem_unitalMulAlg (s2_char3_ideals h3).2.2.1 hT hx
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro rfl
      have hmem : s2Basis F j ∈ s2Char3Ideal13 F := by
        rw [← hTij]
        exact h13_inv (s2Basis F 0) ((mem_s2Char3Ideal13_iff _).mpr ⟨by simp, by simp⟩)
      rw [mem_s2Char3Ideal13_iff] at hmem
      fin_cases j <;> simp at hmem ⊢
    · rintro rfl
      have hmem : s2Basis F j ∈ s2Char3Ideal123 F := by
        rw [← hTij]
        exact h123_inv (s2Basis F 1) ((mem_s2Char3Ideal123_iff _).mpr (by simp))
      rw [mem_s2Char3Ideal123_iff] at hmem
      fin_cases j <;> simp at hmem ⊢
    · rintro rfl
      have hmem : s2Basis F j ∈ s2Char3Ideal13 F := by
        rw [← hTij]
        exact h13_inv (s2Basis F 2) ((mem_s2Char3Ideal13_iff _).mpr ⟨by simp, by simp⟩)
      rw [mem_s2Char3Ideal13_iff] at hmem
      fin_cases j <;> simp at hmem ⊢
    · rintro rfl
      have hmem : s2Basis F j ∈ s2Char3Ideal134 F := by
        rw [← hTij]
        exact h134_inv (s2Basis F 3) ((mem_s2Char3Ideal134_iff _).mpr (by simp))
      rw [mem_s2Char3Ideal134_iff] at hmem
      fin_cases j <;> simp at hmem ⊢
  intro S
  constructor
  · intro hS
    have hmem : ∀ i ∈ S, ∀ j : Fin 4, basisLe (s2Basis F) i j → j ∈ S := by
      intro i hi j hij
      have hj : j ∈ basisTree (s2Basis F) S := (mem_basisTree_iff (s2Basis F)).mpr ⟨i, hi, hij⟩
      exact hS ▸ hj
    by_cases h1 : (1 : Fin 4) ∈ S
    · by_cases h3s : (3 : Fin 4) ∈ S
      · right; right; right; right
        ext j
        simp only [Set.mem_univ, iff_true]
        fin_cases j
        · exact hmem 1 h1 0 h10
        · exact h1
        · exact hmem 1 h1 2 h12
        · exact h3s
      · right; right; left
        ext j
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        fin_cases j <;> simp [h1, h3s, hmem 1 h1 0 h10, hmem 1 h1 2 h12]
    · by_cases h3s : (3 : Fin 4) ∈ S
      · right; right; right; left
        ext j
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        fin_cases j <;> simp [h1, h3s, hmem 3 h3s 0 h30, hmem 3 h3s 2 h32]
      · by_cases h0 : (0 : Fin 4) ∈ S
        · right; left
          ext j
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          fin_cases j <;> simp [h1, h3s, h0, hmem 0 h0 2 h02]
        · by_cases h2 : (2 : Fin 4) ∈ S
          · exfalso; exact h0 (hmem 2 h2 0 h20)
          · left
            ext j
            fin_cases j <;> simp [h0, h1, h2, h3s]
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · ext j; simp
    · ext j
      simp only [mem_basisTree_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, rfl | rfl, hij⟩
        · exact (hNo 0 j hij).1 rfl
        · exact (hNo 2 j hij).2.2.1 rfl
      · rintro (rfl | rfl)
        · exact ⟨0, Or.inl rfl, basisLe_refl _ 0⟩
        · exact ⟨2, Or.inr rfl, basisLe_refl _ 2⟩
    · ext j
      simp only [mem_basisTree_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, rfl | rfl | rfl, hij⟩
        · exact Or.imp_right Or.inr ((hNo 0 j hij).1 rfl)
        · exact (hNo 1 j hij).2.1 rfl
        · exact Or.imp_right Or.inr ((hNo 2 j hij).2.2.1 rfl)
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, Or.inl rfl, basisLe_refl _ 0⟩
        · exact ⟨1, Or.inr (Or.inl rfl), basisLe_refl _ 1⟩
        · exact ⟨2, Or.inr (Or.inr rfl), basisLe_refl _ 2⟩
    · ext j
      simp only [mem_basisTree_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, rfl | rfl | rfl, hij⟩
        · exact Or.imp_right Or.inl ((hNo 0 j hij).1 rfl)
        · exact Or.imp_right Or.inl ((hNo 2 j hij).2.2.1 rfl)
        · exact (hNo 3 j hij).2.2.2 rfl
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, Or.inl rfl, basisLe_refl _ 0⟩
        · exact ⟨2, Or.inr (Or.inl rfl), basisLe_refl _ 2⟩
        · exact ⟨3, Or.inr (Or.inr rfl), basisLe_refl _ 3⟩
    · ext j
      simp only [mem_basisTree_iff, Set.mem_univ, true_and, iff_true]
      exact ⟨j, basisLe_refl _ j⟩

/-! ### 3. Basis graph, Jacobson density, and matrix-unit simplicity criteria -/

/-- If `b` is a monomial basis of `B` and `S` is a fixed point of `basisTree b`, then
`Submodule.span F (b '' S)` is a two-sided ideal of `B`. -/
theorem ideal_span_of_tree_eq_of_monomial {F B ι : Type*} [Field F] [NonUnitalNonAssocRing B]
    [Module F B] [SMulCommClass F B B] [IsScalarTower F B B] (b : Module.Basis ι F B)
    (hb : IsMonomialBasis b) {S : Set ι} (hS : basisTree b S = S) :
    IsTwoSidedIdealSubmodule F (Submodule.span F (b '' S)) :=
  isTwoSidedIdealSubmodule_span_of_basisTree b hb hS

/-- An algebra `A` with `IsNonZeroMul A` is simple if and only if its basis graph relative to `u`
is strongly connected and for every nonzero `x : A`, some `u i` lies in `mulAlg F A • x`. -/
theorem simplicity_iff_graph_and_orbit {F A ι : Type*} [Field F] [NonUnitalNonAssocRing A]
    [Module F A] [SMulCommClass F A A] [IsScalarTower F A A] (u : Module.Basis ι F A)
    (hnz : IsNonZeroMul A) :
    NonAssocAlgebra.IsSimple F A ↔
      (∀ i j : ι, basisLe u i j) ∧
        (∀ x : A, x ≠ 0 → ∃ i : ι, ∃ T ∈ mulAlg F A, T x = u i) :=
  isSimple_iff_stronglyConnected_and_exists_mulAlg_mem_basis u hnz

/-- If `U` is a finite-dimensional simple `F`-algebra whose centroid equals `F` (i.e.,
`Module.toCentroidHom` is surjective), then `mulAlg F U = ⊤`. -/
theorem mulAlg_eq_top_of_centralSimple {F U : Type*} [Field F] [NonUnitalNonAssocRing U]
    [Module F U] [SMulCommClass F U U] [IsScalarTower F U U]
    (hU : NonAssocAlgebra.IsSimple F U) [FiniteDimensional F U]
    (hsurj : Function.Surjective (Module.toCentroidHom : F →+* CentroidHom U)) :
    mulAlg F U = ⊤ :=
  mulAlg_eq_top_of_surjective_centroid hU hsurj

/-- If `U` is a finite-dimensional simple algebra over an algebraically closed field `F`, then
`mulAlg F U = ⊤`. -/
theorem mulAlg_eq_top_of_algClosedSimple {F U : Type*} [Field F] [IsAlgClosed F]
    [NonUnitalNonAssocRing U] [Module F U] [SMulCommClass F U U] [IsScalarTower F U U]
    (hU : NonAssocAlgebra.IsSimple F U) [FiniteDimensional F U] :
    mulAlg F U = ⊤ :=
  mulAlg_eq_top_of_isAlgClosed hU

private lemma mulAlg_comm_centroid {F U : Type*} [Field F] [NonUnitalNonAssocRing U]
    [Module F U] [SMulCommClass F U U] [IsScalarTower F U U]
    (hU : NonAssocAlgebra.IsSimple F U) {T : Module.End F U} (hT : T ∈ mulAlg F U) :
    ∀ (c : CentroidHom U) (x : U), T (c x) = c (T x) := by
  rw [mulAlg_def] at hT
  induction hT using NonUnitalAlgebra.adjoin_induction with
  | mem y h =>
    intro c x
    change y ∈ mulGeneratorSet F U at h
    rw [mem_mulGeneratorSet_iff] at h
    rcases h with ⟨a, rfl | rfl⟩
    · exact (map_mul_left c a x).symm
    · exact (map_mul_right c x a).symm
  | zero => intro c x; simp
  | add _ _ _ _ h₁ h₂ => intro c x; simp only [LinearMap.add_apply, h₁ c x, h₂ c x, map_add]
  | smul r _ _ h =>
    intro c x
    simp only [LinearMap.smul_apply]
    rw [h c x, centroid_smul_eq hU c r]
  | mul _ _ _ _ h₁ h₂ =>
    intro c x
    rw [mul_apply_eq_comp _ _ (c x), mul_apply_eq_comp _ _ x, h₂ c x, h₁ c _]

/-- For any simple `F`-algebra `U`, `mulAlg F U` embeds densely into
`Module.End (CentroidHom U) U`. -/
theorem mulAlg_jacobson_density {F U : Type*} [Field F] [NonUnitalNonAssocRing U]
    [Module F U] [SMulCommClass F U U] [IsScalarTower F U U]
    (hU : NonAssocAlgebra.IsSimple F U) :
    (∃ f : mulAlg F U →ₙ+* Module.End (CentroidHom U) U,
      (∀ T x, f T x = T.1 x) ∧ Function.Injective f) ∧
    ∀ {n : ℕ} (x y : Fin n → U), LinearIndependent (CentroidHom U) x →
      ∃ T ∈ mulAlg F U, ∀ i : Fin n, T (x i) = y i := by
  refine ⟨⟨{
    toFun := fun T ↦
      { toFun := T.1
        map_add' := T.1.map_add
        map_smul' := fun c x ↦ mulAlg_comm_centroid hU T.2 c x }
    map_zero' := LinearMap.ext fun _ ↦ rfl
    map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ rfl
    map_mul' := fun _ _ ↦ LinearMap.ext fun _ ↦ rfl },
    fun _ _ ↦ rfl,
    fun T₁ T₂ h ↦ Subtype.ext (LinearMap.ext fun x ↦ LinearMap.congr_fun h x)⟩, ?_⟩
  intro n x y hx
  exact exists_mulAlg_eq_of_linearIndependent hU x y hx

/-- For a finite-dimensional algebra `A` with `IsNonZeroMul A` and basis `u`,
`mulAlg F A = ⊤` if and only if the basis graph is strongly connected and for every `i` there
exists `j` with `basisMatrixUnit u i j ∈ mulAlg F A`. -/
theorem mulAlg_eq_top_iff_graph_and_matrixUnits {F A ι : Type*} [Field F] [Finite ι]
    [DecidableEq ι] [NonUnitalNonAssocRing A] [Module F A] [SMulCommClass F A A]
    [IsScalarTower F A A] (u : Module.Basis ι F A) (hnz : IsNonZeroMul A) :
    mulAlg F A = ⊤ ↔
      (∀ i j : ι, basisLe u i j) ∧
        (∀ i : ι, ∃ j : ι, basisMatrixUnit u i j ∈ mulAlg F A) := by
  cases nonempty_fintype ι
  constructor
  · intro htop
    have : Nontrivial A := match hnz with | ⟨x, y, hxy⟩ => ⟨0, x * y, hxy.symm⟩
    have hsimp : NonAssocAlgebra.IsSimple F A := isSimple_of_mulAlg_eq_top htop
    refine ⟨(isSimple_iff_stronglyConnected_and_exists_mulAlg_mem_basis u hnz).mp hsimp |>.1,
      fun i ↦ ⟨i, htop ▸ NonUnitalAlgebra.mem_top⟩⟩
  · rintro ⟨hsc, hunit⟩
    exact mulAlg_eq_top_of_forall_exists_basisMatrixUnit u hsc hunit

/-- If the basis graph of `A` relative to `u` is strongly connected and
`basisMatrixUnit u i j ∈ mulAlg F A`, then `basisMatrixUnit u i k ∈ mulAlg F A` for every `k`. -/
theorem matrixUnit_col_closure {F A ι : Type*} [Field F] [DecidableEq ι]
    [NonUnitalNonAssocRing A] [Module F A] [SMulCommClass F A A] [IsScalarTower F A A]
    (u : Module.Basis ι F A) (hsc : ∀ a b : ι, basisLe u a b) {i j : ι}
    (hij : basisMatrixUnit u i j ∈ mulAlg F A) (k : ι) :
    basisMatrixUnit u i k ∈ mulAlg F A := by
  obtain ⟨T, hT, hTjk⟩ := (basisLe_def u j k).mp (hsc j k)
  have hcomp : T * basisMatrixUnit u i j = basisMatrixUnit u i k := by
    apply u.ext
    intro m
    rw [mul_apply_eq_comp, basisMatrixUnit_apply, basisMatrixUnit_apply]
    split_ifs
    · exact hTjk
    · exact map_zero T
  exact hcomp ▸ mul_mem_mulAlg_of_unital_left hT hij

/-! ### 4. Multiplication algebra of $S_2(\mathbb{F})$ -/

private theorem s2_mulRight_sq_char_ne {F : Type*} [Field F] (h3 : (3 : F) ≠ 0) :
    ((3 : F)⁻¹ • (LinearMap.mulRight F (s2Basis F 1) * LinearMap.mulRight F (s2Basis F 1))) =
      basisMatrixUnit (s2Basis F) 2 1 := by
  apply (s2Basis F).ext; intro k; ext j
  fin_cases k <;> fin_cases j <;> simp [basisMatrixUnit_apply, h3]

private theorem s2_char2_matrixUnits {F : Type*} [Field F] (h2 : (2 : F) = 0) :
    ∀ i : Fin 4, ∃ j : Fin 4, basisMatrixUnit (s2Basis F) i j ∈ mulAlg F (S2 F) := by
  have h3 : (3 : F) = 1 := by linear_combination h2
  have hneg : ∀ x : F, -x = x := fun x ↦ by linear_combination -x * h2
  have h10 : basisMatrixUnit (s2Basis F) 1 0 =
      LinearMap.mulRight F (s2Basis F 1) * LinearMap.mulRight F (s2Basis F 3) := by
    apply (s2Basis F).ext; intro k; ext j
    fin_cases k <;> fin_cases j <;> simp [basisMatrixUnit_apply, hneg]
  have h01 : basisMatrixUnit (s2Basis F) 0 1 =
      LinearMap.mulRight F (s2Basis F 1) * LinearMap.mulRight F (s2Basis F 0) := by
    apply (s2Basis F).ext; intro k; ext j
    fin_cases k <;> fin_cases j <;> simp [basisMatrixUnit_apply, h2, h3, hneg]
  have h21 : basisMatrixUnit (s2Basis F) 2 1 =
      LinearMap.mulRight F (s2Basis F 1) * LinearMap.mulRight F (s2Basis F 1) := by
    apply (s2Basis F).ext; intro k; ext j
    fin_cases k <;> fin_cases j <;> simp [basisMatrixUnit_apply, h2, h3, hneg]
  have h32 : basisMatrixUnit (s2Basis F) 3 2 =
      LinearMap.mulLeft F (s2Basis F 1) +
        LinearMap.mulRight F (s2Basis F 1) * LinearMap.mulRight F (s2Basis F 0) := by
    apply (s2Basis F).ext; intro k; ext j
    fin_cases k <;> fin_cases j <;> simp [basisMatrixUnit_apply, one_add_one_eq_two, h2, h3, hneg]
  intro i
  fin_cases i
  · exact ⟨1, h01 ▸ mul_mem (mulRight_mem_mulAlg _) (mulRight_mem_mulAlg _)⟩
  · exact ⟨0, h10 ▸ mul_mem (mulRight_mem_mulAlg _) (mulRight_mem_mulAlg _)⟩
  · exact ⟨1, h21 ▸ mul_mem (mulRight_mem_mulAlg _) (mulRight_mem_mulAlg _)⟩
  · exact ⟨2, h32 ▸ add_mem (mulLeft_mem_mulAlg _)
      (mul_mem (mulRight_mem_mulAlg _) (mulRight_mem_mulAlg _))⟩

/-- If $\mathrm{char}(\mathbb{F}) \neq 3$, then
$\mathcal{M}(S_2(\mathbb{F})) = \mathrm{End}_{\mathbb{F}}(S_2(\mathbb{F}))$, and hence
$S_2(\mathbb{F})$ is simple. -/
theorem s2_mulAlg_eq_top_and_isSimple {F : Type*} [Field F] (h3 : (3 : F) ≠ 0) :
    mulAlg F (S2 F) = ⊤ ∧ NonAssocAlgebra.IsSimple F (S2 F) := by
  have htop : mulAlg F (S2 F) = ⊤ := by
    refine mulAlg_eq_top_of_forall_exists_basisMatrixUnit (s2Basis F)
      (s2_stronglyConnected_of_three_ne_zero h3) ?_
    by_cases h2 : (2 : F) = 0
    · exact s2_char2_matrixUnits h2
    · have h21 : basisMatrixUnit (s2Basis F) 2 1 ∈ mulAlg F (S2 F) :=
        s2_mulRight_sq_char_ne h3 ▸
          SMulMemClass.smul_mem _ (mul_mem (mulRight_mem_mulAlg _) (mulRight_mem_mulAlg _))
      have h10 : basisMatrixUnit (s2Basis F) 1 0 ∈ mulAlg F (S2 F) := by
        have h : -(LinearMap.mulRight F (s2Basis F 1) * LinearMap.mulRight F (s2Basis F 3)) =
            basisMatrixUnit (s2Basis F) 1 0 := by
          apply (s2Basis F).ext; intro k; ext j
          fin_cases k <;> fin_cases j <;> simp [basisMatrixUnit_apply]
        exact h ▸ neg_mem (mul_mem (mulRight_mem_mulAlg _) (mulRight_mem_mulAlg _))
      have h01 : basisMatrixUnit (s2Basis F) 0 1 ∈ mulAlg F (S2 F) := by
        have h : (-3 : F)⁻¹ •
            (LinearMap.mulRight F (s2Basis F 1) + basisMatrixUnit (s2Basis F) 2 0) =
            basisMatrixUnit (s2Basis F) 0 1 := by
          apply (s2Basis F).ext; intro k; ext j
          fin_cases k <;> fin_cases j <;> simp [basisMatrixUnit_apply, h3]
        have h20 : basisMatrixUnit (s2Basis F) 2 0 ∈ mulAlg F (S2 F) :=
          matrixUnit_col_closure (s2Basis F) (s2_stronglyConnected_of_three_ne_zero h3) h21 0
        exact h ▸ SMulMemClass.smul_mem _ (add_mem (mulRight_mem_mulAlg _) h20)
      have h33 : basisMatrixUnit (s2Basis F) 3 3 ∈ mulAlg F (S2 F) := by
        have h00 : basisMatrixUnit (s2Basis F) 0 0 ∈ mulAlg F (S2 F) :=
          matrixUnit_col_closure (s2Basis F) (s2_stronglyConnected_of_three_ne_zero h3) h01 0
        have h11 : basisMatrixUnit (s2Basis F) 1 1 ∈ mulAlg F (S2 F) :=
          matrixUnit_col_closure (s2Basis F) (s2_stronglyConnected_of_three_ne_zero h3) h10 1
        have h22 : basisMatrixUnit (s2Basis F) 2 2 ∈ mulAlg F (S2 F) :=
          matrixUnit_col_closure (s2Basis F) (s2_stronglyConnected_of_three_ne_zero h3) h21 2
        have h : (3 : F)⁻¹ • (LinearMap.mulLeft F (s2Basis F 0) +
            basisMatrixUnit (s2Basis F) 0 0 + (3 : F) • basisMatrixUnit (s2Basis F) 1 1 -
            basisMatrixUnit (s2Basis F) 2 2) = basisMatrixUnit (s2Basis F) 3 3 := by
          apply (s2Basis F).ext; intro k; ext j
          fin_cases k <;> fin_cases j <;> simp [basisMatrixUnit_apply, h3]
        exact h ▸ SMulMemClass.smul_mem _ (sub_mem (add_mem (add_mem (mulLeft_mem_mulAlg _) h00)
          (SMulMemClass.smul_mem _ h11)) h22)
      intro i
      fin_cases i
      · exact ⟨1, h01⟩
      · exact ⟨0, h10⟩
      · exact ⟨1, h21⟩
      · exact ⟨3, h33⟩
  exact ⟨htop, isSimple_of_mulAlg_eq_top htop⟩

/-! ### 5. Characteristic $3$ structure of $S_2(\mathbb{F})$ and $\mathcal{M}(S_2(\mathbb{F}))$ -/

private def s2Char3BasisIdx : Fin 8 → Fin 4 × Fin 4
  | ⟨0, _⟩ => (0, 0)
  | ⟨1, _⟩ => (2, 2)
  | ⟨2, _⟩ => (2, 0)
  | ⟨3, _⟩ => (0, 2)
  | ⟨4, _⟩ => (1, 0)
  | ⟨5, _⟩ => (1, 2)
  | ⟨6, _⟩ => (3, 0)
  | ⟨7, _⟩ => (3, 2)

private lemma s2Char3BasisIdx_inj : Function.Injective s2Char3BasisIdx := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp [s2Char3BasisIdx] at h ⊢

private noncomputable def s2Char3EndUnit (F : Type*) [Field F] (k : Fin 8) :
    Module.End F (S2 F) :=
  basisMatrixUnit (s2Basis F) (s2Char3BasisIdx k).1 (s2Char3BasisIdx k).2

private lemma s2Char3EndUnit_mem_mulAlg {F : Type*} [Field F] (h3 : (3 : F) = 0) (k : Fin 8) :
    s2Char3EndUnit F k ∈ mulAlg F (S2 F) := by
  have h2 : (2 : F) = -1 := by linear_combination h3
  have hneg2 : (-2 : F) = 1 := by linear_combination -h3
  have hneg3 : (-3 : F) = 0 := by linear_combination -h3
  have hE20 : basisMatrixUnit (s2Basis F) 2 0 ∈ mulAlg F (S2 F) := by
    have h : -LinearMap.mulRight F (s2Basis F 1) = basisMatrixUnit (s2Basis F) 2 0 := by
      apply (s2Basis F).ext; intro m; ext j
      fin_cases m <;> fin_cases j <;> simp [basisMatrixUnit_apply, h3]
    exact h ▸ neg_mem (mulRight_mem_mulAlg _)
  have hE12 : basisMatrixUnit (s2Basis F) 1 2 ∈ mulAlg F (S2 F) := by
    have h : LinearMap.mulRight F (s2Basis F 3) = basisMatrixUnit (s2Basis F) 1 2 := by
      apply (s2Basis F).ext; intro m; ext j
      fin_cases m <;> fin_cases j <;> simp [basisMatrixUnit_apply, h3]
    exact h ▸ mulRight_mem_mulAlg _
  have hE32 : basisMatrixUnit (s2Basis F) 3 2 ∈ mulAlg F (S2 F) := by
    have h : LinearMap.mulLeft F (s2Basis F 1) + basisMatrixUnit (s2Basis F) 2 0 =
        basisMatrixUnit (s2Basis F) 3 2 := by
      apply (s2Basis F).ext; intro m; ext j
      fin_cases m <;> fin_cases j <;> simp [basisMatrixUnit_apply, h3, h2]
    exact h ▸ add_mem (mulLeft_mem_mulAlg _) hE20
  have hE22 : basisMatrixUnit (s2Basis F) 2 2 ∈ mulAlg F (S2 F) := by
    have h : LinearMap.mulLeft F (s2Basis F 2) * basisMatrixUnit (s2Basis F) 2 0 =
        basisMatrixUnit (s2Basis F) 2 2 := by
      apply (s2Basis F).ext; intro m; ext j
      fin_cases m <;> fin_cases j <;> simp [basisMatrixUnit_apply, hneg2]
    exact h ▸ mul_mem (mulLeft_mem_mulAlg _) hE20
  have hE00 : basisMatrixUnit (s2Basis F) 0 0 ∈ mulAlg F (S2 F) := by
    have h : basisMatrixUnit (s2Basis F) 2 2 - LinearMap.mulLeft F (s2Basis F 0) =
        basisMatrixUnit (s2Basis F) 0 0 := by
      apply (s2Basis F).ext; intro m; ext j
      fin_cases m <;> fin_cases j <;> simp [basisMatrixUnit_apply, h3]
    exact h ▸ sub_mem hE22 (mulLeft_mem_mulAlg _)
  have hE02 : basisMatrixUnit (s2Basis F) 0 2 ∈ mulAlg F (S2 F) := by
    have h : basisMatrixUnit (s2Basis F) 2 2 * LinearMap.mulLeft F (s2Basis F 2) =
        basisMatrixUnit (s2Basis F) 0 2 := by
      apply (s2Basis F).ext; intro m
      rw [mul_apply_eq_comp, LinearMap.mulLeft_apply]
      rcases m with ⟨_ | _ | _ | _ | _, _⟩
      · change basisMatrixUnit (s2Basis F) 2 2 (s2Basis F 2 * s2Basis F 0) =
          basisMatrixUnit (s2Basis F) 0 2 (s2Basis F 0)
        rw [s2_e2_mul_e0, map_smul, basisMatrixUnit_apply, basisMatrixUnit_apply]
        simp [hneg2]
      · change basisMatrixUnit (s2Basis F) 2 2 (s2Basis F 2 * s2Basis F 1) =
          basisMatrixUnit (s2Basis F) 0 2 (s2Basis F 1)
        rw [s2_e2_mul_e1, map_neg, basisMatrixUnit_apply, basisMatrixUnit_apply]
        simp
      · change basisMatrixUnit (s2Basis F) 2 2 (s2Basis F 2 * s2Basis F 2) =
          basisMatrixUnit (s2Basis F) 0 2 (s2Basis F 2)
        rw [s2_e2_mul_e2, map_smul, basisMatrixUnit_apply, basisMatrixUnit_apply]
        simp [hneg3]
      · change basisMatrixUnit (s2Basis F) 2 2 (s2Basis F 2 * s2Basis F 3) =
          basisMatrixUnit (s2Basis F) 0 2 (s2Basis F 3)
        rw [s2_e2_mul_e3, map_zero, basisMatrixUnit_apply]
        simp
      · omega
    exact h ▸ mul_mem hE22 (mulLeft_mem_mulAlg _)
  have hE10 : basisMatrixUnit (s2Basis F) 1 0 ∈ mulAlg F (S2 F) := by
    have h : basisMatrixUnit (s2Basis F) 0 2 - LinearMap.mulLeft F (s2Basis F 2) =
        basisMatrixUnit (s2Basis F) 1 0 := by
      apply (s2Basis F).ext; intro m; ext j
      fin_cases m <;> fin_cases j <;> simp [basisMatrixUnit_apply, hneg3, hneg2]
    exact h ▸ sub_mem hE02 (mulLeft_mem_mulAlg _)
  have hE30 : basisMatrixUnit (s2Basis F) 3 0 ∈ mulAlg F (S2 F) := by
    have h : basisMatrixUnit (s2Basis F) 2 0 * basisMatrixUnit (s2Basis F) 3 2 =
        basisMatrixUnit (s2Basis F) 3 0 := by
      apply (s2Basis F).ext; intro m; ext j
      fin_cases m <;> fin_cases j <;> simp [basisMatrixUnit_apply]
    exact h ▸ mul_mem hE20 hE32
  fin_cases k
  · exact hE00
  · exact hE22
  · exact hE20
  · exact hE02
  · exact hE10
  · exact hE12
  · exact hE30
  · exact hE32

private lemma mulLeft_add_self {F : Type*} [Field F] (a b : S2 F) :
    LinearMap.mulLeft F (a + b) = LinearMap.mulLeft F a + LinearMap.mulLeft F b :=
  LinearMap.ext fun y ↦ add_mul a b y

private lemma mulLeft_smul_self {F : Type*} [Field F] (r : F) (a : S2 F) :
    LinearMap.mulLeft F (r • a) = r • LinearMap.mulLeft F a :=
  LinearMap.ext fun y ↦ smul_mul_assoc r a y

private lemma mulRight_add_self {F : Type*} [Field F] (a b : S2 F) :
    LinearMap.mulRight F (a + b) = LinearMap.mulRight F a + LinearMap.mulRight F b :=
  LinearMap.ext fun y ↦ mul_add y a b

private lemma mulRight_smul_self {F : Type*} [Field F] (r : F) (a : S2 F) :
    LinearMap.mulRight F (r • a) = r • LinearMap.mulRight F a :=
  LinearMap.ext fun y ↦ mul_smul_comm r y a

private lemma s2_mulAlg_le_span_char3 {F : Type*} [Field F] (h3 : (3 : F) = 0) :
    (mulAlg F (S2 F)).toSubmodule ≤ Submodule.span F (Set.range (s2Char3EndUnit F)) := by
  let S : Submodule F (Module.End F (S2 F)) :=
    Submodule.span F (Set.range (s2Char3EndUnit F))
  have hmem : ∀ a b : Fin 4, (a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3) → (b = 0 ∨ b = 2) →
      basisMatrixUnit (s2Basis F) a b ∈ S := by
    intro a b ha hb
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl
    · exact Submodule.subset_span ⟨0, rfl⟩
    · exact Submodule.subset_span ⟨3, rfl⟩
    · exact Submodule.subset_span ⟨4, rfl⟩
    · exact Submodule.subset_span ⟨5, rfl⟩
    · exact Submodule.subset_span ⟨2, rfl⟩
    · exact Submodule.subset_span ⟨1, rfl⟩
    · exact Submodule.subset_span ⟨6, rfl⟩
    · exact Submodule.subset_span ⟨7, rfl⟩
  have h2 : (2 : F) = -1 := by linear_combination h3
  have hneg2 : (-2 : F) = 1 := by linear_combination -h3
  have hneg3 : (-3 : F) = 0 := by linear_combination -h3
  have hgen : ∀ x : S2 F, LinearMap.mulLeft F x ∈ S ∧ LinearMap.mulRight F x ∈ S := by
    intro x
    have hx : x = x.toFun 0 • s2Basis F 0 + x.toFun 1 • s2Basis F 1 +
        x.toFun 2 • s2Basis F 2 + x.toFun 3 • s2Basis F 3 := by
      ext i; fin_cases i <;> simp [add_assoc]
    have hL0 : LinearMap.mulLeft F (s2Basis F 0) =
        -basisMatrixUnit (s2Basis F) 0 0 + basisMatrixUnit (s2Basis F) 2 2 := by
      apply (s2Basis F).ext; intro m; ext j
      fin_cases m <;> fin_cases j <;> simp [basisMatrixUnit_apply, h3]
    have hL1 : LinearMap.mulLeft F (s2Basis F 1) =
        -basisMatrixUnit (s2Basis F) 2 0 + basisMatrixUnit (s2Basis F) 3 2 := by
      apply (s2Basis F).ext; intro m; ext j
      fin_cases m <;> fin_cases j <;> simp [basisMatrixUnit_apply, h3, h2]
    have hL2 : LinearMap.mulLeft F (s2Basis F 2) =
        basisMatrixUnit (s2Basis F) 0 2 - basisMatrixUnit (s2Basis F) 1 0 := by
      apply (s2Basis F).ext; intro m; ext j
      fin_cases m <;> fin_cases j <;> simp [basisMatrixUnit_apply, hneg3, hneg2]
    have hL3 : LinearMap.mulLeft F (s2Basis F 3) = 0 := by
      apply (s2Basis F).ext; intro m; ext j; fin_cases m <;> fin_cases j <;> simp
    have hR0 : LinearMap.mulRight F (s2Basis F 0) =
        -basisMatrixUnit (s2Basis F) 0 0 + basisMatrixUnit (s2Basis F) 2 2 := by
      apply (s2Basis F).ext; intro m; ext j
      fin_cases m <;> fin_cases j <;> simp [basisMatrixUnit_apply, h3, hneg2]
    have hR1 : LinearMap.mulRight F (s2Basis F 1) = -basisMatrixUnit (s2Basis F) 2 0 := by
      apply (s2Basis F).ext; intro m; ext j
      fin_cases m <;> fin_cases j <;> simp [basisMatrixUnit_apply, hneg3]
    have hR2 : LinearMap.mulRight F (s2Basis F 2) =
        basisMatrixUnit (s2Basis F) 0 2 - basisMatrixUnit (s2Basis F) 1 0 := by
      apply (s2Basis F).ext; intro m; ext j
      fin_cases m <;> fin_cases j <;> simp [basisMatrixUnit_apply, hneg3, h2]
    have hR3 : LinearMap.mulRight F (s2Basis F 3) = basisMatrixUnit (s2Basis F) 1 2 := by
      apply (s2Basis F).ext; intro m; ext j
      fin_cases m <;> fin_cases j <;> simp [basisMatrixUnit_apply, h3]
    constructor
    · rw [hx, mulLeft_add_self, mulLeft_add_self, mulLeft_add_self,
        mulLeft_smul_self, mulLeft_smul_self, mulLeft_smul_self, mulLeft_smul_self]
      refine add_mem (add_mem (add_mem (S.smul_mem _ ?_) (S.smul_mem _ ?_))
        (S.smul_mem _ ?_)) (S.smul_mem _ ?_)
      · rw [hL0]; exact add_mem (neg_mem (hmem 0 0 (Or.inl rfl) (Or.inl rfl)))
          (hmem 2 2 (Or.inr (Or.inr (Or.inl rfl))) (Or.inr rfl))
      · rw [hL1]; exact add_mem (neg_mem (hmem 2 0 (Or.inr (Or.inr (Or.inl rfl))) (Or.inl rfl)))
          (hmem 3 2 (Or.inr (Or.inr (Or.inr rfl))) (Or.inr rfl))
      · rw [hL2]; exact sub_mem (hmem 0 2 (Or.inl rfl) (Or.inr rfl))
          (hmem 1 0 (Or.inr (Or.inl rfl)) (Or.inl rfl))
      · rw [hL3]; exact S.zero_mem
    · rw [hx, mulRight_add_self, mulRight_add_self, mulRight_add_self,
        mulRight_smul_self, mulRight_smul_self, mulRight_smul_self, mulRight_smul_self]
      refine add_mem (add_mem (add_mem (S.smul_mem _ ?_) (S.smul_mem _ ?_))
        (S.smul_mem _ ?_)) (S.smul_mem _ ?_)
      · rw [hR0]; exact add_mem (neg_mem (hmem 0 0 (Or.inl rfl) (Or.inl rfl)))
          (hmem 2 2 (Or.inr (Or.inr (Or.inl rfl))) (Or.inr rfl))
      · rw [hR1]; exact neg_mem (hmem 2 0 (Or.inr (Or.inr (Or.inl rfl))) (Or.inl rfl))
      · rw [hR2]; exact sub_mem (hmem 0 2 (Or.inl rfl) (Or.inr rfl))
          (hmem 1 0 (Or.inr (Or.inl rfl)) (Or.inl rfl))
      · rw [hR3]; exact hmem 1 2 (Or.inr (Or.inl rfl)) (Or.inr rfl)
  have hmul_S : ∀ U V : Module.End F (S2 F), U ∈ S → V ∈ S → U * V ∈ S := by
    intro U V hU hV
    induction hU using Submodule.span_induction generalizing V with
    | mem _ h =>
      rcases h with ⟨k₁, rfl⟩
      induction hV using Submodule.span_induction with
      | mem _ h =>
        rcases h with ⟨k₂, rfl⟩
        rw [s2Char3EndUnit, s2Char3EndUnit, basisMatrixUnit_mul]
        split_ifs
        · refine hmem (s2Char3BasisIdx k₂).1 (s2Char3BasisIdx k₁).2 ?_ ?_
          · fin_cases k₂ <;> simp [s2Char3BasisIdx]
          · fin_cases k₁ <;> simp [s2Char3BasisIdx]
        · exact S.zero_mem
      | zero => rw [mul_zero]; exact S.zero_mem
      | add a b _ _ ha hb => rw [mul_add]; exact S.add_mem ha hb
      | smul r a _ ha => rw [mul_smul_comm]; exact S.smul_mem r ha
    | zero => rw [zero_mul]; exact S.zero_mem
    | add a b _ _ ha hb => rw [add_mul]; exact S.add_mem (ha V hV) (hb V hV)
    | smul r a _ ha => rw [smul_mul_assoc]; exact S.smul_mem r (ha V hV)
  intro T hT
  rw [mulAlg_def] at hT
  induction hT using NonUnitalAlgebra.adjoin_induction with
  | mem y h =>
    change y ∈ mulGeneratorSet F (S2 F) at h
    rw [mem_mulGeneratorSet_iff] at h
    rcases h with ⟨x, rfl | rfl⟩
    · exact (hgen x).1
    · exact (hgen x).2
  | zero => exact S.zero_mem
  | add _ _ _ _ h₁ h₂ => exact S.add_mem h₁ h₂
  | smul r _ _ h => exact S.smul_mem r h
  | mul _ _ _ _ h₁ h₂ => exact hmul_S _ _ h₁ h₂

private lemma linearIndependent_s2Char3EndUnit (F : Type*) [Field F] :
    LinearIndependent F (s2Char3EndUnit F) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  have happly := LinearMap.congr_fun hc (s2Basis F (s2Char3BasisIdx k).1)
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply,
    s2Char3EndUnit, basisMatrixUnit_apply] at happly
  have hcoord := congrArg (fun x : S2 F ↦ x.toFun (s2Char3BasisIdx k).2) happly
  simp only [S2.zero_toFun, smul_ite, smul_zero] at hcoord
  have hsingle : ∀ m : Fin 8,
      (if (s2Char3BasisIdx k).1 = (s2Char3BasisIdx m).1 then
        c m • s2Basis F (s2Char3BasisIdx m).2 else 0).toFun (s2Char3BasisIdx k).2 =
        if m = k then c k else 0 := by
    intro m
    by_cases hmk : m = k
    · subst hmk; simp
    · have hne : s2Char3BasisIdx m ≠ s2Char3BasisIdx k := fun h ↦ hmk (s2Char3BasisIdx_inj h)
      by_cases h1 : (s2Char3BasisIdx k).1 = (s2Char3BasisIdx m).1
      · have h2 : (s2Char3BasisIdx m).2 ≠ (s2Char3BasisIdx k).2 := by
          intro h2; exact hne (Prod.ext h1.symm h2)
        simp [h1, h2, hmk]
      · simp [h1, hmk]
  have hsum : (∑ m : Fin 8,
      if (s2Char3BasisIdx k).1 = (s2Char3BasisIdx m).1 then
        c m • s2Basis F (s2Char3BasisIdx m).2 else 0).toFun (s2Char3BasisIdx k).2 =
      ∑ m : Fin 8, (if (s2Char3BasisIdx k).1 = (s2Char3BasisIdx m).1 then
        c m • s2Basis F (s2Char3BasisIdx m).2 else 0).toFun (s2Char3BasisIdx k).2 := by
    induction (Finset.univ : Finset (Fin 8)) using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => rw [Finset.sum_cons, S2.add_toFun, Finset.sum_cons, ih]
  rw [hsum] at hcoord
  simp_rw [hsingle] at hcoord
  simpa using hcoord

private lemma s2_char3_span_range {F : Type*} [Field F]
    {X : Module.End F (S2 F)} (hX : X ∈ Submodule.span F (Set.range (s2Char3EndUnit F)))
    (x : S2 F) : (X x).toFun 1 = 0 ∧ (X x).toFun 3 = 0 := by
  induction hX using Submodule.span_induction with
  | mem _ h =>
    rcases h with ⟨k, rfl⟩
    rw [← (s2Basis F).sum_repr x, map_sum, Fin.sum_univ_four]
    fin_cases k <;> simp [s2Char3EndUnit, s2Char3BasisIdx, basisMatrixUnit_apply]
  | zero => simp
  | add a b _ _ ha hb =>
    exact ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
  | smul r a _ ha =>
    exact ⟨by simp [ha.1], by simp [ha.2]⟩

private lemma s2_char3_mulAlg_range {F : Type*} [Field F] (h3 : (3 : F) = 0)
    {T : Module.End F (S2 F)} (hT : T ∈ mulAlg F (S2 F)) (x : S2 F) :
    (T x).toFun 1 = 0 ∧ (T x).toFun 3 = 0 :=
  s2_char3_span_range (s2_mulAlg_le_span_char3 h3 hT) x

private def s2Char3MatIdx : Fin 2 → Fin 4
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 2

private noncomputable def s2Char3QuotMap {F : Type*} [Field F] (h3 : (3 : F) = 0) :
    mulAlg F (S2 F) →ₙₐ[F] Matrix (Fin 2) (Fin 2) F where
  toFun T := Matrix.of fun i j : Fin 2 ↦ (T.1 (s2Basis F (s2Char3MatIdx j))).toFun (s2Char3MatIdx i)
  map_zero' := by ext i j; simp
  map_add' S T := by ext i j; simp
  map_smul' r T := by ext i j; simp
  map_mul' S T := by
    ext i j
    change (S.1 (T.1 (s2Basis F (s2Char3MatIdx j)))).toFun (s2Char3MatIdx i) =
      ∑ k : Fin 2, (S.1 (s2Basis F (s2Char3MatIdx k))).toFun (s2Char3MatIdx i) *
        (T.1 (s2Basis F (s2Char3MatIdx j))).toFun (s2Char3MatIdx k)
    have hT := s2_char3_mulAlg_range h3 T.2 (s2Basis F (s2Char3MatIdx j))
    have hdecomp : T.1 (s2Basis F (s2Char3MatIdx j)) =
        (T.1 (s2Basis F (s2Char3MatIdx j))).toFun 0 • s2Basis F 0 +
        (T.1 (s2Basis F (s2Char3MatIdx j))).toFun 2 • s2Basis F 2 := by
      ext m; fin_cases m <;> simp [hT.1, hT.2]
    conv_lhs => rw [hdecomp, map_add, map_smul, map_smul]
    simp only [S2.add_toFun, S2.smul_toFun, s2Char3MatIdx]
    rw [Fin.sum_univ_two]
    ring

private lemma s2Char3QuotMap_apply {F : Type*} [Field F] (h3 : (3 : F) = 0)
    (T : mulAlg F (S2 F)) (i j : Fin 2) :
    s2Char3QuotMap h3 T i j = (T.1 (s2Basis F (s2Char3MatIdx j))).toFun (s2Char3MatIdx i) :=
  rfl

private noncomputable def s2Char3MatLift {F : Type*} [Field F] (h3 : (3 : F) = 0)
    (M : Matrix (Fin 2) (Fin 2) F) : mulAlg F (S2 F) :=
  ⟨M 0 0 • s2Char3EndUnit F 0 + M 1 1 • s2Char3EndUnit F 1 +
    M 0 1 • s2Char3EndUnit F 2 + M 1 0 • s2Char3EndUnit F 3,
   add_mem (add_mem (add_mem
     (SMulMemClass.smul_mem _ (s2Char3EndUnit_mem_mulAlg h3 0))
     (SMulMemClass.smul_mem _ (s2Char3EndUnit_mem_mulAlg h3 1)))
     (SMulMemClass.smul_mem _ (s2Char3EndUnit_mem_mulAlg h3 2)))
     (SMulMemClass.smul_mem _ (s2Char3EndUnit_mem_mulAlg h3 3))⟩

private lemma s2Char3QuotMap_lift {F : Type*} [Field F] (h3 : (3 : F) = 0)
    (M : Matrix (Fin 2) (Fin 2) F) :
    s2Char3QuotMap h3 (s2Char3MatLift h3 M) = M := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [s2Char3QuotMap, s2Char3MatLift, s2Char3EndUnit, s2Char3BasisIdx, s2Char3MatIdx,
      basisMatrixUnit_apply]

private lemma s2Char3Rad_apply_zero_two {F : Type*} [Field F]
    {X : Module.End F (S2 F)}
    (hX : X ∈ Submodule.span F {s2Char3EndUnit F 4, s2Char3EndUnit F 5,
      s2Char3EndUnit F 6, s2Char3EndUnit F 7}) :
    X (s2Basis F 0) = 0 ∧ X (s2Basis F 2) = 0 := by
  induction hX using Submodule.span_induction with
  | mem _ h =>
    rcases h with rfl | rfl | rfl | rfl <;>
      simp [s2Char3EndUnit, s2Char3BasisIdx, basisMatrixUnit_apply]
  | zero => simp
  | add a b _ _ ha hb => simp [ha, hb]
  | smul r a _ ha => simp [ha]

private lemma mem_ker_s2Char3QuotMap_iff {F : Type*} [Field F] (h3 : (3 : F) = 0)
    (T : mulAlg F (S2 F)) :
    s2Char3QuotMap h3 T = 0 ↔
      T.1 ∈ Submodule.span F {s2Char3EndUnit F 4, s2Char3EndUnit F 5,
        s2Char3EndUnit F 6, s2Char3EndUnit F 7} := by
  have hspan : T.1 ∈ Submodule.span F (Set.range (s2Char3EndUnit F)) :=
    s2_mulAlg_le_span_char3 h3 T.2
  rw [Submodule.mem_span_range_iff_exists_fun] at hspan
  rcases hspan with ⟨c, hc⟩
  have hT1 : T.1 = ∑ i, c i • s2Char3EndUnit F i := hc.symm
  have hc0 : (s2Char3QuotMap h3 T) 0 0 = c 0 := by
    rw [s2Char3QuotMap_apply, hT1, Fin.sum_univ_eight]
    simp [s2Char3EndUnit, s2Char3BasisIdx, s2Char3MatIdx, basisMatrixUnit_apply]
  have hc1 : (s2Char3QuotMap h3 T) 0 1 = c 2 := by
    rw [s2Char3QuotMap_apply, hT1, Fin.sum_univ_eight]
    simp [s2Char3EndUnit, s2Char3BasisIdx, s2Char3MatIdx, basisMatrixUnit_apply]
  have hc2 : (s2Char3QuotMap h3 T) 1 0 = c 3 := by
    rw [s2Char3QuotMap_apply, hT1, Fin.sum_univ_eight]
    simp [s2Char3EndUnit, s2Char3BasisIdx, s2Char3MatIdx, basisMatrixUnit_apply]
  have hc3 : (s2Char3QuotMap h3 T) 1 1 = c 1 := by
    rw [s2Char3QuotMap_apply, hT1, Fin.sum_univ_eight]
    simp [s2Char3EndUnit, s2Char3BasisIdx, s2Char3MatIdx, basisMatrixUnit_apply]
  constructor
  · intro h0
    have h00 : c 0 = 0 := by rw [← hc0, h0]; rfl
    have h01 : c 2 = 0 := by rw [← hc1, h0]; rfl
    have h10 : c 3 = 0 := by rw [← hc2, h0]; rfl
    have h11 : c 1 = 0 := by rw [← hc3, h0]; rfl
    rw [hT1, Fin.sum_univ_eight, h00, h11, h01, h10]
    simp only [zero_smul, zero_add]
    exact add_mem (add_mem (add_mem
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · intro hrad
    ext i j
    have hT02 := s2Char3Rad_apply_zero_two hrad
    fin_cases i <;> fin_cases j <;> simp [s2Char3QuotMap, s2Char3MatIdx, hT02.1, hT02.2]

private lemma ker_s2Char3QuotMap_sq_zero {F : Type*} [Field F] (h3 : (3 : F) = 0)
    {A B : mulAlg F (S2 F)}
    (hA : s2Char3QuotMap h3 A = 0) (_hB : s2Char3QuotMap h3 B = 0) :
    A * B = 0 := by
  rw [mem_ker_s2Char3QuotMap_iff] at hA
  have hA02 := s2Char3Rad_apply_zero_two hA
  apply Subtype.ext
  apply (s2Basis F).ext
  intro m
  change A.1 (B.1 (s2Basis F m)) = 0
  have hB02 := s2_char3_mulAlg_range h3 B.2 (s2Basis F m)
  have hdecomp : B.1 (s2Basis F m) =
      (B.1 (s2Basis F m)).toFun 0 • s2Basis F 0 +
      (B.1 (s2Basis F m)).toFun 2 • s2Basis F 2 := by
    ext j; fin_cases j <;> simp [hB02.1, hB02.2]
  rw [hdecomp, map_add, map_smul, map_smul, hA02.1, hA02.2, smul_zero, smul_zero, add_zero]

private lemma finrank_s2Char3Radical {F : Type*} [Field F] :
    Module.finrank F (Submodule.span F {s2Char3EndUnit F 4, s2Char3EndUnit F 5,
      s2Char3EndUnit F 6, s2Char3EndUnit F 7}) = 4 := by
  let f : Fin 4 → Module.End F (S2 F)
    | ⟨0, _⟩ => s2Char3EndUnit F 4
    | ⟨1, _⟩ => s2Char3EndUnit F 5
    | ⟨2, _⟩ => s2Char3EndUnit F 6
    | ⟨3, _⟩ => s2Char3EndUnit F 7
  have hrange : Set.range f =
      {s2Char3EndUnit F 4, s2Char3EndUnit F 5, s2Char3EndUnit F 6, s2Char3EndUnit F 7} := by
    ext x
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp [f]
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
  have hli : LinearIndependent F f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    rw [Fin.sum_univ_four] at hc
    let c8 : Fin 8 → F := fun k ↦
      if k = 4 then c 0 else if k = 5 then c 1 else if k = 6 then c 2 else if k = 7 then c 3 else 0
    have hc8 : ∑ k : Fin 8, c8 k • s2Char3EndUnit F k = 0 := by
      rw [Fin.sum_univ_eight]
      simpa [c8, f, add_assoc] using hc
    have h0 := (Fintype.linearIndependent_iff.mp (linearIndependent_s2Char3EndUnit F)) c8 hc8
    fin_cases i
    · simpa [c8] using h0 4
    · simpa [c8] using h0 5
    · simpa [c8] using h0 6
    · simpa [c8] using h0 7
  rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin]

private lemma mem_nonUnitalJacobson_s2Char3 {F : Type*} [Field F] (h3 : (3 : F) = 0)
    (T : mulAlg F (S2 F)) :
    T ∈ TauCeti.nonUnitalJacobson F (mulAlg F (S2 F)) ↔ s2Char3QuotMap h3 T = 0 := by
  rw [TauCeti.mem_nonUnitalJacobson_iff_isQuasiregular_smul_add_mul]
  constructor
  · intro h
    have hjac : s2Char3QuotMap h3 T ∈ Ring.jacobson (Matrix (Fin 2) (Fin 2) F) := by
      rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
      intro Y
      have hqr : IsQuasiregular (s2Char3QuotMap h3 ((0 : F) • T + s2Char3MatLift h3 Y * T)) :=
        (h 0 (s2Char3MatLift h3 Y)).map
          (s2Char3QuotMap h3 : mulAlg F (S2 F) →ₙ+* Matrix (Fin 2) (Fin 2) F)
      rw [map_add, map_smul, zero_smul, zero_add, map_mul, s2Char3QuotMap_lift,
        isQuasiregular_iff_isUnit] at hqr
      exact hqr
    rw [IsSemisimpleRing.jacobson_eq_bot (Matrix (Fin 2) (Fin 2) F)] at hjac
    exact (Submodule.mem_bot (Matrix (Fin 2) (Fin 2) F)).mp hjac
  · intro hT r B
    have hz : s2Char3QuotMap h3 (r • T + B * T) = 0 := by
      rw [map_add, map_smul, map_mul, hT, smul_zero, mul_zero, add_zero]
    have hsq : (r • T + B * T) * (r • T + B * T) = 0 := ker_s2Char3QuotMap_sq_zero h3 hz hz
    refine isQuasiregular_iff.mpr ⟨-(r • T + B * T), ?_, ?_⟩
    · rw [mul_neg, hsq, neg_zero, add_zero, neg_add_cancel]
    · rw [neg_mul, hsq, neg_zero, add_zero, add_neg_cancel]

/-- If $\mathrm{char}(\mathbb{F}) = 3$, then
$I_{134} = \mathbb{F} e_1 \oplus \mathbb{F} e_3 \oplus \mathbb{F} e_4$ is a $3$-dimensional
two-sided ideal of $S_2(\mathbb{F})$ with $S_2(\mathbb{F}) = I_{134} \oplus \mathbb{F} e_2$ and
$(S_2(\mathbb{F}) \⧸ I_{134})^2 = 0$; moreover,
$\dim_{\mathbb{F}} \mathcal{M}(S_2(\mathbb{F})) = 8$, the Jacobson radical $R$ of
$\mathcal{M}(S_2(\mathbb{F}))$ has dimension $4$ with $R^2 = 0$ (repairing the statement
$\mathrm{rad}(\mathcal{M}) = 0$), and
$\mathcal{M}(S_2(\mathbb{F})) \⧸ R \simeq_{\mathrm{nalg}} M_2(\mathbb{F})$. -/
theorem s2_char3_structure {F : Type*} [Field F] (h3 : (3 : F) = 0) :
    IsTwoSidedIdealSubmodule F (s2Char3Ideal134 F) ∧
    Module.finrank F (s2Char3Ideal134 F) = 3 ∧
    IsCompl (s2Char3Ideal134 F) (Submodule.span F {s2Basis F 1}) ∧
    (∀ a b : S2 F, a * b ∈ s2Char3Ideal134 F) ∧
    Module.finrank F (mulAlg F (S2 F)) = 8 ∧
    ∃ R : NonUnitalSubalgebra F (mulAlg F (S2 F)),
      Module.finrank F R = 4 ∧
      (∀ x y : R, x * y = 0) ∧
      (∀ x : mulAlg F (S2 F), x ∈ TauCeti.nonUnitalJacobson F (mulAlg F (S2 F)) ↔ x ∈ R) ∧
      ∃ q : mulAlg F (S2 F) →ₙₐ[F] Matrix (Fin 2) (Fin 2) F,
        Function.Surjective q ∧ ∀ x : mulAlg F (S2 F), q x = 0 ↔ x ∈ R := by
  refine ⟨(s2_char3_ideals h3).2.2.1, ?_, ?_, (s2_char3_ideals h3).2.2.2.1, ?_, ?_⟩
  · let g : Fin 3 → S2 F
      | ⟨0, _⟩ => s2Basis F 0
      | ⟨1, _⟩ => s2Basis F 2
      | ⟨2, _⟩ => s2Basis F 3
    have hrange : Set.range g = {s2Basis F 0, s2Basis F 2, s2Basis F 3} := by
      ext x
      simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, rfl⟩; fin_cases i <;> simp [g]
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
    have hli : LinearIndependent F g := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have h0 := congrArg (fun x : S2 F ↦ x.toFun 0) hc
      have h2 := congrArg (fun x : S2 F ↦ x.toFun 2) hc
      have h3c := congrArg (fun x : S2 F ↦ x.toFun 3) hc
      simp only [Fin.sum_univ_three, g, S2.add_toFun, S2.smul_toFun, S2.zero_toFun,
        s2Basis_toFun] at h0 h2 h3c
      fin_cases i <;> simp_all
    rw [s2Char3Ideal134, ← hrange, finrank_span_eq_card hli, Fintype.card_fin]
  · rw [isCompl_iff]
    constructor
    · rw [disjoint_iff, eq_bot_iff]
      intro x hx
      simp only [Submodule.mem_inf, mem_s2Char3Ideal134_iff,
        Submodule.mem_span_singleton] at hx
      rcases hx with ⟨hx1, c, rfl⟩
      have hc : c = 0 := by simpa using hx1
      simp [hc]
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      have hx : x = (x - x.toFun 1 • s2Basis F 1) + x.toFun 1 • s2Basis F 1 := by
        rw [sub_add_cancel]
      rw [hx]
      refine Submodule.add_mem_sup ?_ (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
      rw [mem_s2Char3Ideal134_iff]
      simp
  · have htop : (mulAlg F (S2 F)).toSubmodule =
        Submodule.span F (Set.range (s2Char3EndUnit F)) := by
      refine le_antisymm (s2_mulAlg_le_span_char3 h3) (Submodule.span_le.mpr ?_)
      rintro _ ⟨k, rfl⟩
      exact s2Char3EndUnit_mem_mulAlg h3 k
    have hli : LinearIndependent F (s2Char3EndUnit F) := linearIndependent_s2Char3EndUnit F
    change Module.finrank F (mulAlg F (S2 F)).toSubmodule = 8
    rw [htop, finrank_span_eq_card hli, Fintype.card_fin]
  · let R : NonUnitalSubalgebra F (mulAlg F (S2 F)) :=
      { carrier := {T : mulAlg F (S2 F) | s2Char3QuotMap h3 T = 0}
        zero_mem' := map_zero _
        add_mem' := fun {a b} ha hb ↦ by
          change s2Char3QuotMap h3 (a + b) = 0
          rw [map_add, ha, hb, add_zero]
        smul_mem' := fun r {a} ha ↦ by
          change s2Char3QuotMap h3 (r • a) = 0
          rw [map_smul, ha, smul_zero]
        mul_mem' := fun {a b} ha hb ↦ by
          change s2Char3QuotMap h3 (a * b) = 0
          rw [map_mul, ha, hb, mul_zero] }
    refine ⟨R, ?_, fun x y ↦ Subtype.ext (ker_s2Char3QuotMap_sq_zero h3 x.2 y.2),
      fun T ↦ mem_nonUnitalJacobson_s2Char3 h3 T,
      s2Char3QuotMap h3, fun M ↦ ⟨s2Char3MatLift h3 M, s2Char3QuotMap_lift h3 M⟩,
      fun _ ↦ Iff.rfl⟩
    let radSub : Submodule F (Module.End F (S2 F)) :=
      Submodule.span F {s2Char3EndUnit F 4, s2Char3EndUnit F 5,
        s2Char3EndUnit F 6, s2Char3EndUnit F 7}
    let e : R ≃ₗ[F] radSub :=
      { toFun := fun T ↦ ⟨T.1.1, (mem_ker_s2Char3QuotMap_iff h3 T.1).mp T.2⟩
        invFun := fun T ↦
          ⟨⟨T.1, by
            have hle : radSub ≤ Submodule.span F (Set.range (s2Char3EndUnit F)) := by
              rw [Submodule.span_le]
              rintro _ (rfl | rfl | rfl | rfl) <;> exact Submodule.subset_span ⟨_, rfl⟩
            obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp (hle T.2)
            rw [← hc]
            exact sum_mem fun k _ ↦
              SMulMemClass.smul_mem _ (s2Char3EndUnit_mem_mulAlg h3 k)⟩,
          (mem_ker_s2Char3QuotMap_iff h3 _).mpr T.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    rw [e.finrank_eq]
    exact finrank_s2Char3Radical

end Papers.arxiv_2301_00388
