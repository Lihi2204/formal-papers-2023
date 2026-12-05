module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Dodongeh, A. Moussavi, R. Nikandish,
   "Strong resolving graph of the intersection graph in commutative rings", arXiv:2309.13284 (v1),
   https://arxiv.org/abs/2309.13284. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13284.Examples
public import Papers.arxiv_2309_13284.MixedProduct
public import Papers.arxiv_2309_13284.Reduced

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# Counterexamples and Sharp Repaired Statements for Source Discrepancies

This module formalizes compiling Lean counterexamples on genuine commutative rings satisfying every
standing and local hypothesis of E. Dodongeh, A. Moussavi, and R. Nikandish, "Strong resolving
graph of the intersection graph in commutative rings" (`arXiv:2309.13284v1`,
`main.tex`), documenting two mathematical discrepancies in the
preprint:

1. **Erratum 1 (`m = 1, n = 1, n₁ = 1` mixed product)**:
   `R = (Fin 1 → ZMod 4) × (Fin 1 → ZMod 2)`:
   - In Section 3, the zero-free ideal clique $A_0$ has cardinality
     $\prod_{i=1}^m (n_i + 1) - 1$ rather than $\prod_{i=1}^m (n_i + 1) 2^n$, because each field
     factor $\mathbb{F}_j$ has only $1$ nonzero ideal ($\mathbb{F}_j$ itself) and $R$ itself is
     excluded from $\mathrm{Id}^*(R)$.
   - Consequently, when $m = 1$ and $n_1 = |\mathrm{Id}^*(R_1)| = 1$
     (e.g., $R_1 = \mathbb{Z}/4\mathbb{Z}$ and $\mathbb{F}_1 = \mathbb{Z}/2\mathbb{Z}$),
     $|A_0| = 1$; its unique element
     $(2\mathbb{Z}/4\mathbb{Z}) \times (\mathbb{Z}/2\mathbb{Z})$ has no mutually maximally distant
     partner in $G(R)$. This refutes:
     * **Lemma 3.4(1)**: `erratum1_refutes_dimprod7_part1` proves
       `V(G(R)_{SR}) ≠ V(G(R))`;
     * **Lemma 3.5**: `erratum1_refutes_dimprod8` proves
       `IsEmpty (G(R)_{SR} ≃g K_{(n₁ + 1) 2^n} ⊕ H)` for every graph $H$;
     * **Lemma 3.6**: `erratum1_refutes_dimprod9` proves
       `β(G(R)_{SR}) = 1 ≠ 2^{1+1-1}`; and
     * **Proof of Theorem 3.2 (`\label{isomorphism4}`, line 460)**:
       `erratum1_refutes_isomorphism4_proof_formula` proves that the proof's intermediate expression
       `∏ (nᵢ + 1) 2^n - 2^{m+n-1} - 2` evaluates to `0` whereas `sdim(G(R)) = 2` (matching the
       theorem statement's `∏ (nᵢ + 2) 2^n - 2^{m+n-1} - 2 = 2`).
   - Repaired statements: `erratum1_repaired_statements` pairs the counterexamples with the sharp
     repaired versions `dimprod7_vertex_of_eq_one`, `dimprod8_iso_of_eq_one`,
     `dimprod9_of_eq_one`, and `isomorphism4`.
2. **Erratum 2 (Theorem 2.1 / `\label{dimprod22}` statement subscript on `R = Fin 3 → ZMod 2`)**:
   - The display in Theorem 2.1 (`main.tex` line 268) prints
     $\mathrm{sdim}(G(R)_{SR}) = 2^n - 2^{n-1} - 1$ instead of $\mathrm{sdim}(G(R))$.
   - `erratum2_refutes_literal_dimprod22_subscript` proves that for $n = 3$ and
     $R = \mathrm{Fin}\, 3 \to \mathbb{Z}/2\mathbb{Z}$, $G(R)_{SR}$ is the 6-vertex net graph
     satisfying `(Ideal.intersectionGraph R).strongResolvingVertexGraph.strongMetricDim = 2 ≠ 3`,
     while the repaired statement `(Ideal.intersectionGraph R).strongMetricDim = 3` (`dimprod22`)
     holds.

## Main declarations

* `Papers.arxiv_2309_13284.erratum1_refutes_dimprod7_part1`,
  `Papers.arxiv_2309_13284.erratum1_refutes_dimprod8`,
  `Papers.arxiv_2309_13284.erratum1_refutes_dimprod9`,
  `Papers.arxiv_2309_13284.erratum1_refutes_isomorphism4_proof_formula`,
  `Papers.arxiv_2309_13284.erratum1_repaired_statements`: Erratum 1 counterexamples & repair.
* `Papers.arxiv_2309_13284.erratum2_refutes_literal_dimprod22_subscript`: Erratum 2 counterexample
  and repaired `G(R)` statement.

## Source correspondence

* `main.tex`:
  * Theorem 2.1 (`\label{dimprod22}`, line 268): `erratum2_refutes_literal_dimprod22_subscript`.
  * Lemmas 3.4–3.6 (`\label{dimprod7}`, lines 424–448) and
    proof of Theorem 3.2 (`\label{isomorphism4}`, lines 457–462): `erratum1_refutes_*` and
    `erratum1_repaired_statements`.
-/

public section

namespace Papers.arxiv_2309_13284

/-! ### 1. Erratum 1: Mixed Product with `m = 1` and `n₁ = 1` -/

section Erratum1

private local instance instZMod4IsLocalRing : IsLocalRing (ZMod 4) := by
  have : Nontrivial (ZMod 4) := ⟨⟨0, 1, by decide⟩⟩
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a ↦ ?_
  fin_cases a
  · exact Or.inr ⟨1, rfl⟩
  · exact Or.inl ⟨1, rfl⟩
  · exact Or.inr ⟨⟨3, 3, rfl, rfl⟩, rfl⟩
  · exact Or.inl ⟨⟨3, 3, rfl, rfl⟩, rfl⟩

private local instance instZMod4IsPrincipalIdealRing : IsPrincipalIdealRing (ZMod 4) :=
  IsPrincipalIdealRing.of_surjective (Int.castRingHom (ZMod 4)) ZMod.intCast_surjective

private lemma zmod4_not_isField : ¬ IsField (ZMod 4) := fun hF ↦ by
  obtain ⟨x, hx⟩ := hF.mul_inv_cancel (show (2 : ZMod 4) ≠ 0 by decide)
  revert hx; fin_cases x <;> decide

private lemma zmod4_card_nonTrivialIdeals : Nat.card (Ideal.nonTrivialIdeals (ZMod 4)) = 1 := by
  have h1 := IsLocalRing.one_le_card_nonTrivialIdeals_of_not_isField zmod4_not_isField
  let m0 := IsLocalRing.maximalIdeal (ZMod 4)
  have hsub : Subsingleton (Ideal.nonTrivialIdeals (ZMod 4)) := by
    refine ⟨fun ⟨I, hI1, hI2⟩ ⟨J, hJ1, hJ2⟩ ↦ Subtype.ext ?_⟩
    have heq : ∀ K : Ideal (ZMod 4), K ≠ ⊥ → K ≠ ⊤ → K = m0 := fun K hK1 hK2 ↦ by
      refine le_antisymm (IsLocalRing.le_maximalIdeal hK2) fun y hy ↦ ?_
      obtain ⟨x, hxK, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK1
      have hxu : ¬ IsUnit x := fun hu ↦ hK2 (Ideal.eq_top_of_isUnit_mem K hxK hu)
      have hyu : ¬ IsUnit y := fun hu ↦
        (IsLocalRing.maximalIdeal.isMaximal (ZMod 4)).ne_top
          (Ideal.eq_top_of_isUnit_mem m0 hy hu)
      have hx2 : x = 2 := by
        fin_cases x <;> first | exact (hx0 rfl).elim | exact (hxu ⟨1, rfl⟩).elim | rfl |
          exact (hxu ⟨⟨3, 3, rfl, rfl⟩, rfl⟩).elim
      have hy02 : y = 0 ∨ y = 2 := by
        fin_cases y <;> first | exact Or.inl rfl | exact (hyu ⟨1, rfl⟩).elim | exact Or.inr rfl |
          exact (hyu ⟨⟨3, 3, rfl, rfl⟩, rfl⟩).elim
      rcases hy02 with rfl | rfl
      · exact K.zero_mem
      · rw [← hx2]; exact hxK
    exact (heq I hI1 hI2).trans (heq J hJ1 hJ2).symm
  exact Nat.le_antisymm (Finite.card_le_one_iff_subsingleton.mpr hsub) h1

/-- Counterexample on $R = (\mathrm{Fin}\, 1 \to \mathbb{Z}/4\mathbb{Z}) \times
(\mathrm{Fin}\, 1 \to \mathbb{Z}/2\mathbb{Z})$ ($m = 1$, $n = 1$, $|\mathrm{Id}^*(S_0)| = 1$):
the zero-free ideal $(2\mathbb{Z}/4\mathbb{Z}) \times (\mathbb{Z}/2\mathbb{Z})$ lies in
$V(G(R)) \setminus V(G(R)_{SR})$, so $V(G(R)_{SR}) \neq V(G(R))$. -/
theorem erratum1_refutes_dimprod7_part1 :
    let R := ((i : Fin 1) → ZMod 4) × ((j : Fin 1) → ZMod 2)
    (Ideal.intersectionGraph R).strongResolvingVertex ≠ Set.univ := by
  intro R huniv
  let S : Fin 1 → Type := fun _ ↦ ZMod 4
  let F : Fin 1 → Type := fun _ ↦ ZMod 2
  have hnotf : ∀ i, ¬ IsField (S i) := fun _ ↦ zmod4_not_isField
  let e : R ≃+* ((i : Fin 1) → S i) × ((j : Fin 1) → F j) := RingEquiv.refl R
  have h2 : ∏ i : Fin 1, (Nat.card (Ideal.nonTrivialIdeals (S i)) + 1) = 2 := by
    simp only [S, Finset.prod_const, Finset.card_fin, zmod4_card_nonTrivialIdeals]
    decide
  have hvert := dimprod7_vertex_of_eq_one (by omega) (by omega) hnotf e h2
  let m0 : Ideal ((i : Fin 1) → ZMod 4) := Ideal.pi fun _ ↦ IsLocalRing.maximalIdeal (ZMod 4)
  have hm0_nt : IsLocalRing.maximalIdeal (ZMod 4) ∈ Ideal.nonTrivialIdeals (ZMod 4) :=
    IsLocalRing.maximalIdeal_mem_nonTrivialIdeals zmod4_not_isField
  have hm0_ne_bot : m0 ≠ ⊥ := by
    rw [ne_eq, Ideal.pi_eq_bot_iff]
    intro h
    exact hm0_nt.1 (congrFun h 0)
  have hm0_ne_top : m0 ≠ ⊤ := by
    rw [ne_eq, Ideal.pi_eq_top_iff]
    intro h
    exact hm0_nt.2 (congrFun h 0)
  let I0 : Ideal.nonTrivialIdeals R :=
    ⟨Ideal.prod m0 ⊤,
      fun h ↦ hm0_ne_bot (by
        simpa [Ideal.map_fst_prod] using
          congrArg (Ideal.map (RingHom.fst ((i : Fin 1) → ZMod 4) ((j : Fin 1) → ZMod 2))) h),
      fun h ↦ hm0_ne_top (by
        simpa [Ideal.map_fst_prod, Ideal.map_top] using
          congrArg (Ideal.map (RingHom.fst ((i : Fin 1) → ZMod 4) ((j : Fin 1) → ZMod 2))) h)⟩
  have hmem : I0 ∈ {I | 0 < mixedZeroCompCount e I} := by
    rw [← hvert, huniv]
    exact Set.mem_univ _
  rw [Set.mem_ofPred_eq, mixedZeroCompCount_pos_iff] at hmem
  rcases hmem with ⟨i, hi⟩ | ⟨j, hj⟩
  · fin_cases i
    have hL : mixedLeftComp e I0 0 = IsLocalRing.maximalIdeal (ZMod 4) := by
      rw [mixedLeftComp_def]
      change Ideal.piOrderIso (Ideal.map (RingHom.fst ((i : Fin 1) → S i) ((j : Fin 1) → F j))
        (I0.1.map (RingHom.id R))) 0 = _
      rw [Ideal.map_id, Ideal.map_fst_prod]
      change Ideal.piOrderIso m0 0 = _
      dsimp only [m0]
      rw [← Ideal.piOrderIso_symm_apply, Ideal.piOrderIso.apply_symm_apply]
    exact hm0_nt.1 (hL ▸ hi)
  · fin_cases j
    have hR : mixedRightComp e I0 0 = ⊤ := by
      rw [mixedRightComp_def]
      change Ideal.piOrderIso (Ideal.map (RingHom.snd ((i : Fin 1) → S i) ((j : Fin 1) → F j))
        (I0.1.map (RingHom.id R))) 0 = _
      rw [Ideal.map_id, Ideal.map_snd_prod]
      change Ideal.piOrderIso (⊤ : Ideal ((j : Fin 1) → ZMod 2)) 0 = ⊤
      rw [← Ideal.pi_top, ← Ideal.piOrderIso_symm_apply, Ideal.piOrderIso.apply_symm_apply]
      rfl
    exact top_ne_bot (hR ▸ hj)

/-- Counterexample on $R = (\mathrm{Fin}\, 1 \to \mathbb{Z}/4\mathbb{Z}) \times
(\mathrm{Fin}\, 1 \to \mathbb{Z}/2\mathbb{Z})$: $G(R)_{SR}$ has at most $3$ vertices, so for
every simple graph $H$ there is no graph isomorphism
$G(R)_{SR} \simeq_g K_{(n_1 + 1)2^1} \oplus H$ (which has at least $4$ vertices). -/
theorem erratum1_refutes_dimprod8 :
    let S : Fin 1 → Type := fun _ ↦ ZMod 4
    let R := ((i : Fin 1) → S i) × ((j : Fin 1) → ZMod 2)
    ∀ {W : Type*} (H : SimpleGraph W),
      IsEmpty ((Ideal.intersectionGraph R).strongResolvingVertexGraph ≃g
        (⊤ : SimpleGraph
          (Fin ((∏ i, (Nat.card (Ideal.nonTrivialIdeals (S i)) + 1)) * 2 ^ 1))) ⊕g H) := by
  intro S R W H
  refine ⟨fun iso ↦ ?_⟩
  let F : Fin 1 → Type := fun _ ↦ ZMod 2
  let e : R ≃+* ((i : Fin 1) → S i) × ((j : Fin 1) → F j) := RingEquiv.refl R
  have hnotf : ∀ i, ¬ IsField (S i) := fun _ ↦ zmod4_not_isField
  have h2 : ∏ i : Fin 1, (Nat.card (Ideal.nonTrivialIdeals (S i)) + 1) = 2 := by
    simp only [S, Finset.prod_const, Finset.card_fin, zmod4_card_nonTrivialIdeals]
    decide
  have h4 : (∏ i : Fin 1, (Nat.card (Ideal.nonTrivialIdeals (S i)) + 1)) * 2 ^ 1 = 4 := by
    rw [h2]; decide
  have : Finite R := inferInstance
  have : Finite (Ideal R) := Finite.of_injective (fun I : Ideal R ↦ (I : Set R))
    fun _ _ h ↦ SetLike.coe_injective h
  have : Finite (Ideal.nonTrivialIdeals R) := Subtype.finite
  have : Finite (Ideal.intersectionGraph R).strongResolvingVertex := Subtype.finite
  have hsubR : Nat.card (Ideal.intersectionGraph R).strongResolvingVertex ≤ 3 := by
    have hR_eq : Nat.card (Ideal.nonTrivialIdeals R) = 4 := by
      have : ∀ i, Finite (Ideal (S i)) := fun i ↦
        IsLocalRing.finite_ideal_of_isArtinianRing_of_isPrincipalIdealRing
      have : Finite (Ideal ((i : Fin 1) → S i)) :=
        Finite.of_equiv _ Ideal.piOrderIso.symm.toEquiv
      have : Finite (Ideal ((j : Fin 1) → F j)) :=
        Finite.of_equiv _ Ideal.piOrderIso.symm.toEquiv
      have hcard_all : Nat.card (Ideal R) = 6 := by
        rw [Nat.card_congr Ideal.idealProdEquiv.toEquiv, Nat.card_prod]
        have hS1 : Nat.card (Ideal ((i : Fin 1) → S i)) = 3 := by
          rw [Ideal.card_ideal_pi_eq_prod, Fintype.prod_unique]
          have hZ : Nat.card (Ideal (ZMod 4)) = 3 := by
            rw [IsLocalRing.card_ideal_eq_nonTrivial_add_two, zmod4_card_nonTrivialIdeals]
          exact hZ
        have hF1 : Nat.card (Ideal ((j : Fin 1) → F j)) = 2 := by
          have : ∀ j, Finite (Ideal (F j)) := fun j ↦
            Finite.of_injective (fun I : Ideal (ZMod 2) ↦ (I : Set (ZMod 2)))
              fun _ _ h ↦ SetLike.coe_injective h
          rw [Ideal.card_ideal_pi_eq_prod, Fintype.prod_unique]
          have hZ2 : Nat.card (Ideal (ZMod 2)) = 2 := by
            rw [Ideal.card_ideal_eq_nonTrivial_add_two_of_nontrivial]
            simp
          exact hZ2
        rw [hS1, hF1]
      have hnt_eq := Ideal.card_ideal_eq_nonTrivial_add_two_of_nontrivial R
      omega
    have hnot_univ : ∃ I : Ideal.nonTrivialIdeals R,
        I ∉ (Ideal.intersectionGraph R).strongResolvingVertex := by
      by_contra hall
      push Not at hall
      exact erratum1_refutes_dimprod7_part1 (Set.eq_univ_iff_forall.mpr hall)
    obtain ⟨I₀, hI₀⟩ := hnot_univ
    let _ : Fintype (Ideal.intersectionGraph R).strongResolvingVertex := Fintype.ofFinite _
    let _ : Fintype (Ideal.nonTrivialIdeals R) := Fintype.ofFinite _
    have hlt : Nat.card (Ideal.intersectionGraph R).strongResolvingVertex <
        Nat.card (Ideal.nonTrivialIdeals R) := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Fintype.card_lt_of_injective_of_notMem
        (Subtype.val : (Ideal.intersectionGraph R).strongResolvingVertex → Ideal.nonTrivialIdeals R)
        Subtype.val_injective (b := I₀) fun ⟨u, hu⟩ ↦ hI₀ (by rw [← hu]; exact u.2)
    omega
  have hinj : Function.Injective (fun i : Fin 4 ↦ iso.symm (Sum.inl (finCongr h4.symm i))) :=
    fun a b hab ↦ (finCongr h4.symm).injective (Sum.inl.inj (iso.symm.injective hab))
  have h4le : 4 ≤ Nat.card (Ideal.intersectionGraph R).strongResolvingVertex := by
    simpa only [Nat.card_fin] using Nat.card_le_card_of_injective _ hinj
  omega

/-- Counterexample on $R = (\mathrm{Fin}\, 1 \to \mathbb{Z}/4\mathbb{Z}) \times
(\mathrm{Fin}\, 1 \to \mathbb{Z}/2\mathbb{Z})$: the independence number of $G(R)_{SR}$ is
$1 \neq 2^{1+1-1} = 2$. -/
theorem erratum1_refutes_dimprod9 :
    let R := ((i : Fin 1) → ZMod 4) × ((j : Fin 1) → ZMod 2)
    (Ideal.intersectionGraph R).strongResolvingVertexGraph.indepNum = 1 ∧
      (Ideal.intersectionGraph R).strongResolvingVertexGraph.indepNum ≠ 2 ^ (1 + 1 - 1) := by
  intro R
  let S : Fin 1 → Type := fun _ ↦ ZMod 4
  let F : Fin 1 → Type := fun _ ↦ ZMod 2
  have hnotf : ∀ i, ¬ IsField (S i) := fun _ ↦ zmod4_not_isField
  have h2 : ∏ i : Fin 1, (Nat.card (Ideal.nonTrivialIdeals (S i)) + 1) = 2 := by
    simp only [S, Finset.prod_const, Finset.card_fin, zmod4_card_nonTrivialIdeals]
    decide
  have hind := dimprod9_of_eq_one (by omega) (by omega) S hnotf F R ⟨RingEquiv.refl R⟩ h2
  norm_num at hind
  exact ⟨hind, by omega⟩

/-- On $R = (\mathrm{Fin}\, 1 \to \mathbb{Z}/4\mathbb{Z}) \times
(\mathrm{Fin}\, 1 \to \mathbb{Z}/2\mathbb{Z})$ ($m = 1, n = 1, n_1 = 1$), the expression
$\prod_{i=1}^m (n_i + 1) 2^n - 2^{m+n-1} - 2$ evaluates to $0$, whereas $\mathrm{sdim}(G(R)) = 2$,
matching $\prod_{i=1}^m (n_i + 2) 2^n - 2^{m+n-1} - 2 = 2$. -/
theorem erratum1_refutes_isomorphism4_proof_formula :
    let S : Fin 1 → Type := fun _ ↦ ZMod 4
    let F : Fin 1 → Type := fun _ ↦ ZMod 2
    let R := ((i : Fin 1) → S i) × ((j : Fin 1) → F j)
    let proofFormula :=
      (∏ i : Fin 1, (Nat.card (Ideal.nonTrivialIdeals (S i)) + 1)) * 2 ^ 1 - 2 ^ (1 + 1 - 1) - 2
    let theoremFormula :=
      (∏ i : Fin 1, (Nat.card (Ideal.nonTrivialIdeals (S i)) + 2)) * 2 ^ 1 - 2 ^ (1 + 1 - 1) - 2
    proofFormula = 0 ∧
      (Ideal.intersectionGraph R).strongMetricDim = 2 ∧
      (Ideal.intersectionGraph R).strongMetricDim ≠ proofFormula ∧
      (Ideal.intersectionGraph R).strongMetricDim = theoremFormula := by
  intro S F R proofFormula theoremFormula
  have hproof : proofFormula = 0 := by
    simp only [proofFormula, S, Finset.prod_const, Finset.card_fin, zmod4_card_nonTrivialIdeals]
    decide
  have hthm : theoremFormula = 2 := by
    simp only [theoremFormula, S, Finset.prod_const, Finset.card_fin, zmod4_card_nonTrivialIdeals]
    decide
  have hsmd : (Ideal.intersectionGraph R).strongMetricDim = 2 := by
    rw [isomorphism4 (by omega) (by omega) S (fun _ ↦ zmod4_not_isField) F R
      ⟨RingEquiv.refl R⟩]
    exact hthm
  omega

/-- Bundle combining all `m = 1, n = 1, n₁ = 1` counterexamples on
$R = (\mathrm{Fin}\, 1 \to \mathbb{Z}/4\mathbb{Z}) \times
(\mathrm{Fin}\, 1 \to \mathbb{Z}/2\mathbb{Z})$ with the sharp repaired conclusions from
`MixedProduct.lean`. -/
theorem erratum1_repaired_statements :
    let S : Fin 1 → Type := fun _ ↦ ZMod 4
    let F : Fin 1 → Type := fun _ ↦ ZMod 2
    let R := ((i : Fin 1) → S i) × ((j : Fin 1) → F j)
    let e : R ≃+* ((i : Fin 1) → S i) × ((j : Fin 1) → F j) := RingEquiv.refl R
    ((Ideal.intersectionGraph R).strongResolvingVertex ≠ Set.univ ∧
      (Ideal.intersectionGraph R).strongResolvingVertex = {I | 0 < mixedZeroCompCount e I}) ∧
    ((∀ {W : Type*} (H : SimpleGraph W),
        IsEmpty ((Ideal.intersectionGraph R).strongResolvingVertexGraph ≃g
          (⊤ : SimpleGraph
            (Fin ((∏ i, (Nat.card (Ideal.nonTrivialIdeals (S i)) + 1)) * 2 ^ 1))) ⊕g H)) ∧
      Nonempty ((Ideal.intersectionGraph R).strongResolvingVertexGraph ≃g
        (mixedNonZeroCompSubgraph e).coe)) ∧
    ((Ideal.intersectionGraph R).strongResolvingVertexGraph.indepNum ≠ 2 ^ (1 + 1 - 1) ∧
      (Ideal.intersectionGraph R).strongResolvingVertexGraph.indepNum = 2 ^ (1 + 1 - 1) - 1) ∧
    (Ideal.intersectionGraph R).strongMetricDim =
      (∏ i : Fin 1, (Nat.card (Ideal.nonTrivialIdeals (S i)) + 2)) * 2 ^ 1 -
        2 ^ (1 + 1 - 1) - 2 := by
  intro S F R e
  have hnotf : ∀ i, ¬ IsField (S i) := fun _ ↦ zmod4_not_isField
  have h2 : ∏ i : Fin 1, (Nat.card (Ideal.nonTrivialIdeals (S i)) + 1) = 2 := by
    simp only [S, Finset.prod_const, Finset.card_fin, zmod4_card_nonTrivialIdeals]
    decide
  refine ⟨⟨erratum1_refutes_dimprod7_part1,
      dimprod7_vertex_of_eq_one (by omega) (by omega) hnotf e h2⟩,
    ⟨fun {W} H ↦ erratum1_refutes_dimprod8 H,
      ⟨dimprod8_iso_of_eq_one (by omega) (by omega) hnotf e h2⟩⟩,
    ⟨erratum1_refutes_dimprod9.2,
      dimprod9_of_eq_one (by omega) (by omega) S hnotf F R ⟨e⟩ h2⟩,
    isomorphism4 (by omega) (by omega) S hnotf F R ⟨e⟩⟩

end Erratum1

/-! ### 2. Erratum 2: Subscript `G(R)_{SR}` vs `G(R)` in Theorem 2.1 -/

section Erratum2

private def netDistNat : Fin 6 → Fin 6 → ℕ
  | 0, 0 => 0
  | 1, 1 => 0
  | 2, 2 => 0
  | 3, 3 => 0
  | 4, 4 => 0
  | 5, 5 => 0
  | 0, 3 => 1
  | 3, 0 => 1
  | 1, 4 => 1
  | 4, 1 => 1
  | 2, 5 => 1
  | 5, 2 => 1
  | 3, 4 => 1
  | 4, 3 => 1
  | 3, 5 => 1
  | 5, 3 => 1
  | 4, 5 => 1
  | 5, 4 => 1
  | 0, 4 => 2
  | 4, 0 => 2
  | 0, 5 => 2
  | 5, 0 => 2
  | 1, 3 => 2
  | 3, 1 => 2
  | 1, 5 => 2
  | 5, 1 => 2
  | 2, 3 => 2
  | 3, 2 => 2
  | 2, 4 => 2
  | 4, 2 => 2
  | 0, 1 => 3
  | 1, 0 => 3
  | 0, 2 => 3
  | 2, 0 => 3
  | 1, 2 => 3
  | 2, 1 => 3

private local instance instFig1SRDecidableAdj :
    DecidableRel fig1FieldStrongResolvingModel.Adj := fun u v ↦
  decidable_of_iff (fig1FieldSRAdjBool u v = true)
    (fig1FieldStrongResolvingModel_adj u v).symm

private lemma fig1SR_edist_eq_netDistNat (u v : Fin 6) :
    fig1FieldStrongResolvingModel.edist u v = (netDistNat u v : ℕ∞) := by
  have hcases : netDistNat u v = 0 ∨ netDistNat u v = 1 ∨
      netDistNat u v = 2 ∨ netDistNat u v = 3 := by
    fin_cases u <;> fin_cases v <;> decide
  rcases hcases with h0 | h1 | h2 | h3
  · have huv : u = v := by revert h0; fin_cases u <;> fin_cases v <;> decide
    subst huv
    have hn : netDistNat u u = 0 := by fin_cases u <;> decide
    simp [hn]
  · have hadj : fig1FieldStrongResolvingModel.Adj u v := by
      rw [fig1FieldStrongResolvingModel_adj]
      revert h1; fin_cases u <;> fin_cases v <;> decide
    rw [h1, Nat.cast_one, SimpleGraph.edist_eq_one_iff_adj]
    exact hadj
  · have hne : u ≠ v := by revert h2; fin_cases u <;> fin_cases v <;> decide
    have hnadj : ¬ fig1FieldStrongResolvingModel.Adj u v := by
      rw [fig1FieldStrongResolvingModel_adj]
      revert h2; fin_cases u <;> fin_cases v <;> decide
    have hcommon : ∃ w : Fin 6, w ∈ fig1FieldStrongResolvingModel.commonNeighbors u v := by
      simp only [SimpleGraph.mem_commonNeighbors, fig1FieldStrongResolvingModel_adj]
      fin_cases u <;> fin_cases v
      all_goals first
        | exact absurd h2 (by decide)
        | exact ⟨3, by decide, by decide⟩
        | exact ⟨4, by decide, by decide⟩
        | exact ⟨5, by decide, by decide⟩
    rw [h2, Nat.cast_two, SimpleGraph.edist_eq_two_iff]
    exact ⟨hne, hnadj, hcommon⟩
  · rw [h3, Nat.cast_ofNat]
    refine le_antisymm ?_ ?_
    · fin_cases u <;> fin_cases v
      all_goals first
        | exact absurd h3 (by decide)
        | exact (SimpleGraph.Walk.cons (by decide : fig1FieldStrongResolvingModel.Adj 0 3)
            (.cons (by decide : fig1FieldStrongResolvingModel.Adj 3 4)
              (.cons (by decide : fig1FieldStrongResolvingModel.Adj 4 1) .nil))).edist_le
        | exact (SimpleGraph.Walk.cons (by decide : fig1FieldStrongResolvingModel.Adj 0 3)
            (.cons (by decide : fig1FieldStrongResolvingModel.Adj 3 5)
              (.cons (by decide : fig1FieldStrongResolvingModel.Adj 5 2) .nil))).edist_le
        | exact (SimpleGraph.Walk.cons (by decide : fig1FieldStrongResolvingModel.Adj 1 4)
            (.cons (by decide : fig1FieldStrongResolvingModel.Adj 4 3)
              (.cons (by decide : fig1FieldStrongResolvingModel.Adj 3 0) .nil))).edist_le
        | exact (SimpleGraph.Walk.cons (by decide : fig1FieldStrongResolvingModel.Adj 1 4)
            (.cons (by decide : fig1FieldStrongResolvingModel.Adj 4 5)
              (.cons (by decide : fig1FieldStrongResolvingModel.Adj 5 2) .nil))).edist_le
        | exact (SimpleGraph.Walk.cons (by decide : fig1FieldStrongResolvingModel.Adj 2 5)
            (.cons (by decide : fig1FieldStrongResolvingModel.Adj 5 3)
              (.cons (by decide : fig1FieldStrongResolvingModel.Adj 3 0) .nil))).edist_le
        | exact (SimpleGraph.Walk.cons (by decide : fig1FieldStrongResolvingModel.Adj 2 5)
            (.cons (by decide : fig1FieldStrongResolvingModel.Adj 5 4)
              (.cons (by decide : fig1FieldStrongResolvingModel.Adj 4 1) .nil))).edist_le
    · have hne : u ≠ v := by revert h3; fin_cases u <;> fin_cases v <;> decide
      have hnadj : ¬ fig1FieldStrongResolvingModel.Adj u v := by
        rw [fig1FieldStrongResolvingModel_adj]
        revert h3; fin_cases u <;> fin_cases v <;> decide
      have hcommon : fig1FieldStrongResolvingModel.commonNeighbors u v = ∅ := by
        ext w
        simp only [SimpleGraph.mem_commonNeighbors, Set.mem_empty_iff_false, iff_false, not_and,
          fig1FieldStrongResolvingModel_adj]
        revert h3; fin_cases u <;> fin_cases v <;> fin_cases w <;> decide
      have h2lt : (2 : ℕ∞) < fig1FieldStrongResolvingModel.edist u v :=
        SimpleGraph.two_lt_edist_iff.mpr ⟨hne, hnadj, hcommon⟩
      exact Order.add_one_le_of_lt h2lt

private lemma fig1SR_strongMetricDim_eq_two :
    fig1FieldStrongResolvingModel.strongMetricDim = 2 := by
  have hle : fig1FieldStrongResolvingModel.strongMetricDim ≤ 2 := by
    have hset : fig1FieldStrongResolvingModel.IsStrongResolvingSet
        (({0, 1} : Finset (Fin 6)) : Set (Fin 6)) := by
      intro u v huv
      by_cases hu : u = 0 ∨ u = 1
      · rcases hu with rfl | rfl
        · exact ⟨0, by simp, fig1FieldStrongResolvingModel.stronglyResolves_self_left 0 v⟩
        · exact ⟨1, by simp, fig1FieldStrongResolvingModel.stronglyResolves_self_left 1 v⟩
      · by_cases hv : v = 0 ∨ v = 1
        · rcases hv with rfl | rfl
          · exact ⟨0, by simp, fig1FieldStrongResolvingModel.stronglyResolves_self_right u 0⟩
          · exact ⟨1, by simp, fig1FieldStrongResolvingModel.stronglyResolves_self_right u 1⟩
        · have hres01 :
              fig1FieldStrongResolvingModel.StronglyResolves 0 u v ∨
                fig1FieldStrongResolvingModel.StronglyResolves 1 u v := by
            simp only [SimpleGraph.stronglyResolves_iff, fig1SR_edist_eq_netDistNat]
            push Not at hu hv
            revert huv hu hv
            fin_cases u <;> fin_cases v <;> decide
          rcases hres01 with h0 | h1
          · exact ⟨0, by simp, h0⟩
          · exact ⟨1, by simp, h1⟩
    exact (SimpleGraph.strongMetricDim_le_of_isStrongResolvingSet hset).trans (by decide)
  have hge : 2 ≤ fig1FieldStrongResolvingModel.strongMetricDim := by
    by_contra! hlt
    obtain ⟨W, hcard, hW⟩ := fig1FieldStrongResolvingModel.exists_finset_card_eq_strongMetricDim
    have hcard1 : W.card ≤ 1 := by omega
    obtain ⟨w, hw_sub⟩ := Finset.card_le_one_iff_subset_singleton.mp hcard1
    have hres_w : ∀ {u v : Fin 6}, u ≠ v → fig1FieldStrongResolvingModel.StronglyResolves w u v :=
      fun {u v} huv ↦ by
        obtain ⟨x, hxW, hres⟩ := hW huv
        rw [Finset.mem_singleton.mp (hw_sub hxW)] at hres
        exact hres
    fin_cases w
    · have h := hres_w (by decide : (1 : Fin 6) ≠ 2)
      simp only [SimpleGraph.stronglyResolves_iff, fig1SR_edist_eq_netDistNat] at h
      exact absurd h (by decide)
    · have h := hres_w (by decide : (0 : Fin 6) ≠ 2)
      simp only [SimpleGraph.stronglyResolves_iff, fig1SR_edist_eq_netDistNat] at h
      exact absurd h (by decide)
    · have h := hres_w (by decide : (0 : Fin 6) ≠ 1)
      simp only [SimpleGraph.stronglyResolves_iff, fig1SR_edist_eq_netDistNat] at h
      exact absurd h (by decide)
    · have h := hres_w (by decide : (1 : Fin 6) ≠ 2)
      simp only [SimpleGraph.stronglyResolves_iff, fig1SR_edist_eq_netDistNat] at h
      exact absurd h (by decide)
    · have h := hres_w (by decide : (0 : Fin 6) ≠ 2)
      simp only [SimpleGraph.stronglyResolves_iff, fig1SR_edist_eq_netDistNat] at h
      exact absurd h (by decide)
    · have h := hres_w (by decide : (0 : Fin 6) ≠ 1)
      simp only [SimpleGraph.stronglyResolves_iff, fig1SR_edist_eq_netDistNat] at h
      exact absurd h (by decide)
  omega

/-- For $n = 3$ and $R = \mathrm{Fin}\, 3 \to \mathbb{Z}/2\mathbb{Z}$, $G(R)_{SR}$ is a
6-vertex net graph with $\mathrm{sdim}(G(R)_{SR}) = 2 \neq 2^3 - 2^{3-1} - 1 = 3$, whereas
$\mathrm{sdim}(G(R)) = 2^3 - 2^{3-1} - 1 = 3$ (`dimprod22`). -/
theorem erratum2_refutes_literal_dimprod22_subscript :
    (Ideal.intersectionGraph (Fin 3 → ZMod 2)).strongResolvingVertexGraph.strongMetricDim = 2 ∧
      (Ideal.intersectionGraph (Fin 3 → ZMod 2)).strongResolvingVertexGraph.strongMetricDim ≠
        2 ^ 3 - 2 ^ (3 - 1) - 1 ∧
      (Ideal.intersectionGraph (Fin 3 → ZMod 2)).strongMetricDim =
        2 ^ 3 - 2 ^ (3 - 1) - 1 := by
  have hsmd_sr :
      (Ideal.intersectionGraph (Fin 3 → ZMod 2)).strongResolvingVertexGraph.strongMetricDim =
        2 := by
    rw [SimpleGraph.Iso.strongMetricDim_eq (fig1FieldStrongResolvingIso (RingEquiv.refl _))]
    exact fig1SR_strongMetricDim_eq_two
  have hsmd : (Ideal.intersectionGraph (Fin 3 → ZMod 2)).strongMetricDim = 3 :=
    example_fin_three_zmod2.2.2.2
  omega

end Erratum2

end Papers.arxiv_2309_13284
