module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tommaso Flaminio, Sara Ugolini, "Encoding
   de Finetti's coherence within Lukasiewicz logic and MV-algebras", arXiv:2303.06963,
   https://arxiv.org/abs/2303.06963. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06963.HyperstateCompleteness
public import Mathlib.Order.BooleanSubalgebra

import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Section 3: Coherence, Coherent Sets, and Their Geometry

Formalizes Section 3 of Flaminio and Ugolini (*Encoding de Finetti's coherence within Łukasiewicz
logic and MV-algebras*, `arXiv:2303.06963`):
- Classical de Finetti coherence theorem (`thmDeFinetti`) on generated `BooleanSubalgebra`s.
- Mundici's coherence theorem (`thmMund1`) equating coherent books on Łukasiewicz events with
  restrictions of standard `[0, 1]`-states of `Free(n)`.
- Geometric characterization `coherentSet` / `coherentSetCube` (`thmCoheGeo`) and completeness of
  `FP(Ł, Ł)` with respect to coherent books (`corComplCoherBooks`).
- Definition of coherent sets (`IsCoherentSet`, `IsCoherentSetCube`), projection invariance
  (`propRestrictC`), non-uniqueness (`exNonUniqueCoherentSet`), Figures 1–2 examples
  (`exCConstruction`, `exThreeEventsRepaired`, `exThreeEventsProjections`, plus the Example 3.8
  counterexamples `not_mem_exThreeEvents_paperVertex` and `not_coherentSet_eq_phi12_phi23`), and
  defining formula existence (`remAlgo`).

## Main declarations

- `Papers.arxiv_2303_06963.BoolProb`, `Papers.arxiv_2303_06963.IsCoherentBoolBook`,
  `Papers.arxiv_2303_06963.thmDeFinetti`
- `Papers.arxiv_2303_06963.IsCoherentBook`, `Papers.arxiv_2303_06963.coherentSet`,
  `Papers.arxiv_2303_06963.coherentSetCube`, `Papers.arxiv_2303_06963.thmMund1`,
  `Papers.arxiv_2303_06963.thmCoheGeo`
- `Papers.arxiv_2303_06963.bookEval`, `Papers.arxiv_2303_06963.corComplCoherBooks`,
  `Papers.arxiv_2303_06963.corComplCoherBooks_fun`
- `Papers.arxiv_2303_06963.IsCoherentSet`, `Papers.arxiv_2303_06963.IsCoherentSetCube`,
  `Papers.arxiv_2303_06963.propRestrictC`, `Papers.arxiv_2303_06963.propRestrictC_cube`
- `Papers.arxiv_2303_06963.exCConstruction`, `Papers.arxiv_2303_06963.exNonUniqueCoherentSet`,
  `Papers.arxiv_2303_06963.not_mem_exThreeEvents_paperVertex`,
  `Papers.arxiv_2303_06963.exThreeEventsRepaired`,
  `Papers.arxiv_2303_06963.exThreeEventsProjections`,
  `Papers.arxiv_2303_06963.not_coherentSet_eq_phi12_phi23`, `Papers.arxiv_2303_06963.remAlgo`

## Source correspondence

- Theorem 3.1 (`main.tex:385-387`): `BoolProb`, `IsCoherentBoolBook`, `thmDeFinetti`.
- Theorem 3.2 (, `main.tex:389-391`): `IsCoherentBook`, `thmMund1`.
- Equation (3) (, `main.tex:399-401`): `coherentSet`, `coherentSetCube`.
- Example 3.3 & Figure 1 (, , `main.tex:411-473`):
  `exCConstruction`.
- Theorem 3.4 (, `main.tex:476-482`): `thmCoheGeo`,
  `isRationalPolytopeCube_coherentSetCube`.
- Corollary 3.5 (, `main.tex:492-495`): `bookEval`, `corComplCoherBooks`,
  `corComplCoherBooks_fun`.
- Definition 3.6 & prose (, `main.tex:498-505`): `IsCoherentSet`,
  `IsCoherentSetCube`, `exNonUniqueCoherentSet`.
- Proposition 3.7 (, `main.tex:506-508`): `propRestrictC`,
  `propRestrictC_cube`.
- Example 3.8 & Figure 2 (, `main.tex:514-696`):
  `not_mem_exThreeEvents_paperVertex`, `exThreeEventsRepaired`, `exThreeEventsProjections`,
  `not_coherentSet_eq_phi12_phi23`.
- Remark 3.9 (, `main.tex:700-705`): `remAlgo` (see also computable `computeChi`
  in `CoherentFormula.lean`).

## Formalization Notes

- Item 1 of `README.md#formalization-notes` (Example 3.8, `main.tex:520-526`): the listed
  vertex `⟨1, 1/2, 0⟩` does not belong to `𝒞_{x ⊕ y, x ⊙ y, x ∧ y}` since `x ⊙ y ≤ x ∧ y` on
  `[0, 1]^2` (`not_mem_exThreeEvents_paperVertex`), and the literal subset-index pairing
  `ℰ' = {φ₁, φ₂}` vs `ℰ''' = {φ₂, φ₃}` has distinct coherent sets
  (`not_coherentSet_eq_phi12_phi23`). Replacing `⟨1, 1/2, 0⟩` by `⟨1, 0, 1/2⟩` and matching the
  Figure 2 coordinate axes yields the exact 3D polytope and 2D projections
  (`exThreeEventsRepaired`, `exThreeEventsProjections`).
-/

@[expose] public section

namespace Papers.arxiv_2303_06963

section ClassicalDeFinetti

/-- A finitely additive Kolmogorov probability on a `BooleanAlgebra B`. -/
structure BoolProb (B : Type*) [BooleanAlgebra B] where
  /-- Probability assignment `B → [0, 1]`. -/
  toFun : B → unitInterval
  /-- Normalization: `μ(⊤) = 1`. -/
  map_top' : toFun ⊤ = MVAlgebra.mvOne
  /-- Finite additivity on disjoint elements: `a ⊓ b = ⊥ → μ(a ⊔ b) = μ(a) + μ(b)`. -/
  map_sup_of_disjoint' {a b : B} : a ⊓ b = ⊥ →
    ((toFun (a ⊔ b) : unitInterval) : ℝ) = (toFun a : ℝ) + (toFun b : ℝ)

instance {B : Type*} [BooleanAlgebra B] : FunLike (BoolProb B) B unitInterval where
  coe μ := μ.toFun
  coe_injective μ ν h := by cases μ; cases ν; congr

@[ext] theorem BoolProb.ext {B : Type*} [BooleanAlgebra B] {μ ν : BoolProb B}
    (h : ∀ b : B, μ b = ν b) : μ = ν := DFunLike.ext μ ν h

@[simp] theorem BoolProb.map_top {B : Type*} [BooleanAlgebra B] (μ : BoolProb B) :
    μ ⊤ = MVAlgebra.mvOne := μ.map_top'

theorem BoolProb.coe_map_top {B : Type*} [BooleanAlgebra B] (μ : BoolProb B) :
    ((μ ⊤ : unitInterval) : ℝ) = 1 := by rw [μ.map_top, coe_mvOne_icc]

theorem BoolProb.map_sup_of_disjoint {B : Type*} [BooleanAlgebra B] (μ : BoolProb B) {a b : B}
    (h : a ⊓ b = ⊥) : ((μ (a ⊔ b) : unitInterval) : ℝ) = (μ a : ℝ) + (μ b : ℝ) :=
  μ.map_sup_of_disjoint' h

/-- De Finetti's no-Dutch-book coherence criterion for a book `β : Fin k → [0, 1]` on classical
events `φ : Fin k → ((Fin n → Bool) → Bool)`. -/
def IsCoherentBoolBook {n k : ℕ} (φ : Fin k → (Fin n → Bool) → Bool)
    (β : Fin k → unitInterval) : Prop :=
  ∀ σ : Fin k → ℝ, ∃ v : Fin n → Bool,
    0 ≤ ∑ i : Fin k, σ i * ((β i : ℝ) - if φ i v then 1 else 0)

private lemma inf_finset_sup_eq_bot {B : Type*} [BooleanAlgebra B] (x : B) (s : Finset B)
    (hx : ∀ y ∈ s, x ⊓ y = ⊥) : x ⊓ s.sup id = ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert y s hy ih =>
    rw [Finset.sup_insert, id_eq, inf_sup_left, hx y (Finset.mem_insert_self y s),
      ih fun z hz ↦ hx z (Finset.mem_insert_of_mem hz), bot_sup_eq]

private lemma coe_boolProb_finset_sup {B : Type*} [BooleanAlgebra B] (μ : BoolProb B)
    (s : Finset B) (hs : Set.Pairwise (s : Set B) fun x y ↦ x ⊓ y = ⊥) :
    ((μ (s.sup id) : unitInterval) : ℝ) = ∑ a ∈ s, (μ a : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sup_empty, Finset.sum_empty]
    have hbot : μ ⊥ = MVAlgebra.mvZero := by
      have hdisj : (⊥ : B) ⊓ ⊤ = ⊥ := bot_inf_eq ⊤
      have hsup := μ.map_sup_of_disjoint hdisj
      rw [bot_sup_eq, μ.coe_map_top] at hsup
      apply Subtype.ext; rw [coe_mvZero_icc]; linarith
    rw [hbot, coe_mvZero_icc]
  | @insert x s hx ih =>
    have hdisj_x : x ⊓ s.sup id = ⊥ := inf_finset_sup_eq_bot x s fun y hy ↦
      hs (Finset.mem_coe.mpr (Finset.mem_insert_self x s))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hy)) (fun hxy ↦ hx (hxy ▸ hy))
    rw [Finset.sup_insert, id_eq, μ.map_sup_of_disjoint hdisj_x,
      ih (hs.mono (Finset.coe_subset.mpr (Finset.subset_insert x s))),
      Finset.sum_insert hx]

private lemma sum_neg_of_nonpos_of_neg {α : Type*} (s : Finset α) (f : α → ℝ) (a₀ : α)
    (ha₀ : a₀ ∈ s) (hnonpos : ∀ a ∈ s, f a ≤ 0) (hlt : f a₀ < 0) : ∑ a ∈ s, f a < 0 := by
  classical
  rw [← Finset.add_sum_erase s f ha₀]
  have hs : ∑ a ∈ s.erase a₀, f a ≤ 0 :=
    Finset.sum_nonpos fun a ha ↦ hnonpos a (Finset.mem_of_mem_erase ha)
  linarith

private lemma hahn_banach_mem_convexHull {k : ℕ} {S : Set (Fin k → ℝ)}
    (hS_fin : S.Finite) (p : Fin k → ℝ)
    (hcoh : ∀ σ : Fin k → ℝ, ∃ y ∈ S, 0 ≤ ∑ i : Fin k, σ i * (p i - y i)) :
    p ∈ convexHull ℝ S := by
  by_contra hp
  have hcl : IsClosed (convexHull ℝ S) := hS_fin.isClosed_convexHull ℝ
  obtain ⟨L, c, hLc, hcLp⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ S) hcl hp
  let σ : Fin k → ℝ := fun i ↦ -L (Pi.single i 1)
  obtain ⟨y, hyS, hy⟩ := hcoh σ
  have hL_eq (z : Fin k → ℝ) : L z = ∑ i : Fin k, L (Pi.single i 1) * z i := by
    conv_lhs => rw [pi_eq_sum_univ z]
    simp only [map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hs : (fun j : Fin k ↦ if i = j then (1 : ℝ) else 0) = Pi.single i 1 := by
      ext j; simp [Pi.single_apply, eq_comm]
    rw [hs, mul_comm]
  have hLy := hLc y (subset_convexHull ℝ S hyS)
  rw [hL_eq y] at hLy
  rw [hL_eq p] at hcLp
  have hneg : ∑ i : Fin k, σ i * (p i - y i) < 0 := by
    have hsum : ∑ i : Fin k, σ i * (p i - y i) =
        (∑ i : Fin k, L (Pi.single i 1) * y i) - (∑ i : Fin k, L (Pi.single i 1) * p i) := by
      simp only [σ, neg_mul, Finset.sum_neg_distrib, mul_sub, Finset.sum_sub_distrib]; ring
    linarith
  linarith

/-- Classical de Finetti Dutch-book theorem: a book `β` on classical events `φ` is coherent if and
only if there exists a finitely additive probability measure `μ` on the Boolean subalgebra
generated by `φ` extending `β`. -/
theorem thmDeFinetti {n k : ℕ} (φ : Fin k → (Fin n → Bool) → Bool) (β : Fin k → unitInterval) :
    IsCoherentBoolBook φ β ↔
      ∃ μ : BoolProb (BooleanSubalgebra.closure (Set.range φ)),
        ∀ i : Fin k, μ ⟨φ i, BooleanSubalgebra.subset_closure ⟨i, rfl⟩⟩ = β i := by
  classical
  let B := BooleanSubalgebra.closure (Set.range φ)
  constructor
  · intro hcoh
    let pt : (Fin n → Bool) → (Fin k → ℝ) := fun v i ↦ if φ i v then 1 else 0
    have hmem : (fun i ↦ (β i : ℝ)) ∈ convexHull ℝ (Set.range pt) :=
      hahn_banach_mem_convexHull (Set.finite_range pt) _
        fun σ ↦ let ⟨v, hv⟩ := hcoh σ; ⟨pt v, ⟨v, rfl⟩, hv⟩
    obtain ⟨ι, _, w, z, hw0, hw1, hz, hcomb⟩ := mem_convexHull_iff_exists_fintype.mp hmem
    choose v_of hv_of using fun j : ι ↦ Set.mem_range.mp (hz j)
    refine ⟨{ toFun := fun b ↦
                ⟨∑ j : ι, w j * (if b.1 (v_of j) then 1 else 0),
                  Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw0 j) (by split_ifs <;> norm_num),
                  (Finset.sum_le_sum fun j _ ↦
                    mul_le_of_le_one_right (hw0 j) (by split_ifs <;> norm_num)).trans_eq hw1⟩
              map_top' := Subtype.ext (by simp [hw1])
              map_sup_of_disjoint' := fun {a b} hab ↦ by
                have hpt (j : ι) : (if (a ⊔ b).1 (v_of j) then (1 : ℝ) else 0) =
                    (if a.1 (v_of j) then 1 else 0) + (if b.1 (v_of j) then 1 else 0) := by
                  have hnot : ¬ (a.1 (v_of j) = true ∧ b.1 (v_of j) = true) := by
                    intro ⟨ha, hb⟩
                    have hbot : (a ⊓ b).1 (v_of j) = true := by
                      change (a.1 (v_of j) && b.1 (v_of j)) = true; simp [ha, hb]
                    rw [hab] at hbot; exact Bool.false_ne_true hbot
                  change (if (a.1 (v_of j) || b.1 (v_of j)) then (1 : ℝ) else 0) = _
                  by_cases ha : a.1 (v_of j) = true <;> by_cases hb : b.1 (v_of j) = true
                  · exact False.elim (hnot ⟨ha, hb⟩)
                  · simp [ha, hb]
                  · simp [ha, hb]
                  · simp [ha, hb]
                change ∑ j : ι, w j * (if (a ⊔ b).1 (v_of j) then (1 : ℝ) else 0) = _
                simp_rw [hpt, mul_add, Finset.sum_add_distrib] }, fun i ↦ Subtype.ext ?_⟩
    have hci := congrFun hcomb i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hci
    change ∑ j : ι, w j * (if φ i (v_of j) then (1 : ℝ) else 0) = (β i : ℝ)
    rw [← hci]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← hv_of j]
  · rintro ⟨μ, hμ⟩ σ
    let _ : Fintype B := Subtype.fintype (fun f : (Fin n → Bool) → Bool ↦ f ∈ B)
    let atomEl (v : Fin n → Bool) : B :=
      Finset.univ.inf (fun b : B ↦ if b.1 v then b else bᶜ)
    have hatom_apply (v w : Fin n → Bool) :
        (atomEl v).1 w = decide (∀ b : B, b.1 w = b.1 v) := by
      have hfin : (atomEl v).1 w = true ↔ ∀ b : B, b.1 w = b.1 v := by
        have hval (f : B → B) (s : Finset B) :
            (s.inf f).1 w = true ↔ ∀ b ∈ s, (f b).1 w = true := by
          induction s using Finset.induction_on with
          | empty => simp
          | @insert x s hx ih =>
            simp only [Finset.inf_insert, Finset.mem_insert, forall_eq_or_imp]
            change ((f x).1 w && (s.inf f).1 w) = true ↔ _
            rw [Bool.and_eq_true, ih]
        change (Finset.univ.inf (fun b : B ↦ if b.1 v then b else bᶜ)).1 w = true ↔ _
        rw [hval]
        refine ⟨fun h b ↦ ?_, fun h b _ ↦ ?_⟩
        · have hb := h b (Finset.mem_univ b)
          cases hbv : b.1 v
          · simp only [hbv, Bool.false_eq_true, ↓reduceIte] at hb
            change (!b.1 w) = true at hb
            simp only [Bool.not_eq_true'] at hb
            exact hb
          · simp only [hbv, ↓reduceIte] at hb; exact hb
        · cases hbv : b.1 v
          · simp only [Bool.false_eq_true, ↓reduceIte]
            change (!b.1 w) = true; simp [h b, hbv]
          · simp only [↓reduceIte]; rw [h b, hbv]
      cases ha : (atomEl v).1 w
      · symm; rw [decide_eq_false_iff_not]; intro h; exact Bool.false_ne_true (ha ▸ hfin.mpr h)
      · symm; rw [decide_eq_true_iff]; exact hfin.mp ha
    have hatom_self (v : Fin n → Bool) : (atomEl v).1 v = true := by
      rw [hatom_apply, decide_eq_true_iff]; intro; rfl
    let atoms : Finset B := Finset.univ.image atomEl
    have hatoms_pw : Set.Pairwise (atoms : Set B) fun x y ↦ x ⊓ y = ⊥ := by
      intro x hx y hy hxy
      obtain ⟨v₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      obtain ⟨v₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      by_contra hne
      have hex : ∃ w : Fin n → Bool, (atomEl v₁ ⊓ atomEl v₂).1 w = true := by
        by_contra hnone; push Not at hnone
        apply hne; apply Subtype.ext; funext w
        cases hw : (atomEl v₁ ⊓ atomEl v₂).1 w
        · rfl
        · exact False.elim (hnone w hw)
      obtain ⟨w, hw⟩ := hex
      change ((atomEl v₁).1 w && (atomEl v₂).1 w) = true at hw
      simp only [Bool.and_eq_true, hatom_apply, decide_eq_true_iff] at hw
      apply hxy; apply Subtype.ext; funext u
      rw [hatom_apply, hatom_apply]
      congr 1; apply propext; refine ⟨fun h b ↦ ?_, fun h b ↦ ?_⟩
      · rw [h b, ← hw.1 b, hw.2 b]
      · rw [h b, ← hw.2 b, hw.1 b]
    have hsup_top : atoms.sup id = ⊤ := by
      apply Subtype.ext; funext w
      change (Finset.sup atoms id).1 w = true
      have hsup_true : ∀ (s : Finset B),
          (s.sup id).1 w = true ↔ ∃ a ∈ s, a.1 w = true := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert x s hx ih =>
          rw [Finset.sup_insert, id_eq]
          change (x.1 w || (s.sup id).1 w) = true ↔ _
          rw [Bool.or_eq_true, ih]
          refine ⟨fun h ↦ ?_, fun ⟨a, ha, haw⟩ ↦ ?_⟩
          · rcases h with h | ⟨a, ha, haw⟩
            · exact ⟨x, Finset.mem_insert_self _ _, h⟩
            · exact ⟨a, Finset.mem_insert_of_mem ha, haw⟩
          · rcases Finset.mem_insert.mp ha with rfl | has
            · exact Or.inl haw
            · exact Or.inr ⟨a, has, haw⟩
      rw [hsup_true]
      exact ⟨atomEl w, Finset.mem_image_of_mem _ (Finset.mem_univ w), hatom_self w⟩
    have hsum_top : ∑ a : atoms, (μ a.1 : ℝ) = 1 := by
      rw [Finset.sum_coe_sort atoms (fun a ↦ (μ a : ℝ)),
        ← coe_boolProb_finset_sup μ atoms hatoms_pw, hsup_top, μ.coe_map_top]
    have hrep_exists : ∀ a ∈ atoms, ∃ v : Fin n → Bool, a.1 v = true := fun a ha ↦ by
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp ha
      exact ⟨v, hatom_self v⟩
    choose rep hrep using fun a : atoms ↦ hrep_exists a.1 a.2
    have hb_eq (b : B) : b = (atoms.filter (· ≤ b)).sup id := by
      apply Subtype.ext; funext w
      have hsup_true (s : Finset B) :
          (s.sup id).1 w = true ↔ ∃ a ∈ s, a.1 w = true := by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert x s hx ih =>
          rw [Finset.sup_insert, id_eq]
          change (x.1 w || (s.sup id).1 w) = true ↔ _
          rw [Bool.or_eq_true, ih]
          refine ⟨fun h ↦ ?_, fun ⟨a, ha, haw⟩ ↦ ?_⟩
          · rcases h with h | ⟨a, ha, haw⟩
            · exact ⟨x, Finset.mem_insert_self _ _, h⟩
            · exact ⟨a, Finset.mem_insert_of_mem ha, haw⟩
          · rcases Finset.mem_insert.mp ha with rfl | has
            · exact Or.inl haw
            · exact Or.inr ⟨a, has, haw⟩
      have hiff : b.1 w = true ↔ ∃ a ∈ atoms.filter (· ≤ b), a.1 w = true := by
        refine ⟨fun hbw ↦ ⟨atomEl w, Finset.mem_filter.mpr
            ⟨Finset.mem_image_of_mem _ (Finset.mem_univ w), fun u ↦ ?_⟩,
            hatom_self w⟩, fun ⟨a, ha, haw⟩ ↦ ?_⟩
        · change (atomEl w).1 u ≤ b.1 u
          rw [Bool.le_iff_imp]; intro hau
          rw [hatom_apply, decide_eq_true_iff] at hau
          rw [hau b]; exact hbw
        · have hle : a.1 w ≤ b.1 w := (Finset.mem_filter.mp ha).2 w
          exact Bool.le_iff_imp.mp hle haw
      by_cases hb1 : b.1 w = true <;> by_cases hb2 : ((atoms.filter (· ≤ b)).sup id).1 w = true
      · simp [hb1, hb2]
      · exact False.elim (hb2 ((hsup_true _).mpr (hiff.mp hb1)))
      · exact False.elim (hb1 (hiff.mpr ((hsup_true _).mp hb2)))
      · simp [Bool.eq_false_iff.mpr hb1, Bool.eq_false_iff.mpr hb2]
    have hμ_decomp (b : B) :
        (μ b : ℝ) = ∑ a : atoms, (μ a.1 : ℝ) * (if b.1 (rep a) then 1 else 0) := by
      conv_lhs => rw [hb_eq b]
      rw [coe_boolProb_finset_sup μ (atoms.filter (· ≤ b))
        (hatoms_pw.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))]
      have hinj : ∀ a : atoms, a.1 ≤ b ↔ b.1 (rep a) = true := fun a ↦ by
        obtain ⟨v, _, hv⟩ := Finset.mem_image.mp a.2
        refine ⟨fun hle ↦ Bool.le_iff_imp.mp (hle (rep a)) (hrep a), fun hbv u ↦ ?_⟩
        change a.1.1 u ≤ b.1 u
        rw [Bool.le_iff_imp]; intro hau
        rw [← hv, hatom_apply, decide_eq_true_iff] at hau
        have ha_eq : a.1.1 (rep a) = true := hrep a
        rw [← hv, hatom_apply, decide_eq_true_iff] at ha_eq
        rw [hau b, ← ha_eq b]; exact hbv
      have h1 : ∑ a ∈ atoms.filter (· ≤ b), (μ a : ℝ) =
          ∑ a ∈ (Finset.univ : Finset atoms).filter (fun a ↦ a.1 ≤ b), (μ a.1 : ℝ) := by
        rw [← Finset.sum_attach (s := atoms.filter (· ≤ b)) (f := fun a ↦ (μ a : ℝ))]
        refine Finset.sum_bij (fun x _ ↦ ⟨x.1, (Finset.mem_filter.mp x.2).1⟩) ?_ ?_ ?_ ?_
        · intro x hx; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp x.2).2⟩
        · intro x₁ _ x₂ _ h
          exact Subtype.ext (Subtype.ext
            (congrArg (fun p : atoms ↦ (p.1 : (Fin n → Bool) → Bool)) h))
        · intro y hy
          exact ⟨⟨y.1, Finset.mem_filter.mpr ⟨y.2, (Finset.mem_filter.mp hy).2⟩⟩,
            Finset.mem_attach _ _, rfl⟩
        · intro _ _; rfl
      rw [h1, Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases ha : a.1 ≤ b
      · have hbv := (hinj a).mp ha; simp [ha, hbv]
      · have hbv : b.1 (rep a) ≠ true := fun h ↦ ha ((hinj a).mpr h)
        simp [ha, hbv]
    have htotal : ∑ a : atoms, (μ a.1 : ℝ) *
        (∑ i : Fin k, σ i * ((β i : ℝ) - if φ i (rep a) then 1 else 0)) = 0 := by
      have hstep : ∑ a : atoms, (μ a.1 : ℝ) *
          (∑ i : Fin k, σ i * ((β i : ℝ) - if φ i (rep a) then 1 else 0)) =
          ∑ i : Fin k, σ i * ((β i : ℝ) * (∑ a : atoms, (μ a.1 : ℝ)) -
            (∑ a : atoms, (μ a.1 : ℝ) * (if φ i (rep a) then 1 else 0))) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hterm (a : atoms) : (μ a.1 : ℝ) * (σ i * ((β i : ℝ) -
            if φ i (rep a) then 1 else 0)) =
            σ i * ((β i : ℝ) * (μ a.1 : ℝ) -
              (μ a.1 : ℝ) * (if φ i (rep a) then 1 else 0)) := by ring
        simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hstep]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hbi : ∑ a : atoms, (μ a.1 : ℝ) * (if φ i (rep a) then 1 else 0) = (β i : ℝ) := by
        have hm := hμ_decomp ⟨φ i, BooleanSubalgebra.subset_closure ⟨i, rfl⟩⟩
        rw [hμ i] at hm; exact hm.symm
      rw [hsum_top, mul_one, hbi, sub_self, mul_zero]
    by_contra hneg; push Not at hneg
    have hlt : ∑ a : atoms, (μ a.1 : ℝ) *
        (∑ i : Fin k, σ i * ((β i : ℝ) - if φ i (rep a) then 1 else 0)) < 0 := by
      have hpos : ∃ a : atoms, 0 < (μ a.1 : ℝ) := by
        by_contra h0; push Not at h0
        have hzero : ∀ a : atoms, (μ a.1 : ℝ) = 0 := fun a ↦ le_antisymm (h0 a) (μ a.1).2.1
        have hs0 : ∑ a : atoms, (μ a.1 : ℝ) = 0 := Finset.sum_eq_zero fun a _ ↦ hzero a
        rw [hsum_top] at hs0
        linarith
      obtain ⟨a₀, ha₀⟩ := hpos
      exact sum_neg_of_nonpos_of_neg Finset.univ _ a₀ (Finset.mem_univ a₀)
        (fun a _ ↦ mul_nonpos_of_nonneg_of_nonpos (μ a.1).2.1 (hneg (rep a)).le)
        (mul_neg_of_pos_of_neg ha₀ (hneg (rep a₀)))
    linarith

end ClassicalDeFinetti

section CoherenceAndMundici

/-- De Finetti's no-Dutch-book coherence criterion for a book `β : Fin k → [0, 1]` on
Łukasiewicz events `f : Fin k → FreeMVAlgebra (Fin n)`. -/
def IsCoherentBook {n k : ℕ} (f : Fin k → MVAlgebra.FreeMVAlgebra (Fin n))
    (β : Fin k → unitInterval) : Prop :=
  ∀ σ : Fin k → ℝ, ∃ v : Fin n → unitInterval,
    0 ≤ ∑ i : Fin k, σ i * ((β i : ℝ) - ((MVAlgebra.FreeMVAlgebra.evalCube (f i) v :
      unitInterval) : ℝ))

/-- Definitional unfolding of `IsCoherentBook`. -/
theorem isCoherentBook_def {n k : ℕ} (f : Fin k → MVAlgebra.FreeMVAlgebra (Fin n))
    (β : Fin k → unitInterval) :
    IsCoherentBook f β = (∀ σ : Fin k → ℝ, ∃ v : Fin n → unitInterval,
      0 ≤ ∑ i : Fin k, σ i * ((β i : ℝ) - ((MVAlgebra.FreeMVAlgebra.evalCube (f i) v :
        unitInterval) : ℝ))) := rfl

/-- The coherent set `𝒞_f ⊆ [0, 1]^k` (in `Fin k → ℝ`) of a finite tuple `f` of events in
`Free(n)`. -/
def coherentSet {n k : ℕ} (f : Fin k → MVAlgebra.FreeMVAlgebra (Fin n)) : Set (Fin k → ℝ) :=
  imagePolytope f

/-- Definitional unfolding of `coherentSet`. -/
theorem coherentSet_def {n k : ℕ} (f : Fin k → MVAlgebra.FreeMVAlgebra (Fin n)) :
    coherentSet f = imagePolytope f := rfl

/-- The coherent set `𝒞_f ⊆ [0, 1]^k` as a subset of `Fin k → unitInterval`. -/
def coherentSetCube {n k : ℕ} (f : Fin k → MVAlgebra.FreeMVAlgebra (Fin n)) :
    Set (Fin k → unitInterval) :=
  {β : Fin k → unitInterval | (fun i ↦ (β i : ℝ)) ∈ coherentSet f}

/-- Definitional unfolding of `coherentSetCube`. -/
theorem coherentSetCube_def {n k : ℕ} (f : Fin k → MVAlgebra.FreeMVAlgebra (Fin n)) :
    coherentSetCube f = {β : Fin k → unitInterval | (fun i ↦ (β i : ℝ)) ∈ coherentSet f} := rfl

@[simp] theorem mem_coherentSetCube_iff {n k : ℕ} {f : Fin k → MVAlgebra.FreeMVAlgebra (Fin n)}
    {β : Fin k → unitInterval} :
    β ∈ coherentSetCube f ↔ (fun i ↦ (β i : ℝ)) ∈ coherentSet f := Iff.rfl

private lemma mvState_mem_coherentSet {n k : ℕ}
    (f : Fin k → MVAlgebra.FreeMVAlgebra (Fin n))
    (s : MVState (MVAlgebra.FreeMVAlgebra (Fin n))) :
    (fun i : Fin k ↦ ((s (f i) : unitInterval) : ℝ)) ∈ coherentSet f := by
  obtain ⟨S, hS⟩ := McNaughton.isRationalPolytope_iff_exists_polyhedronOfForms.mp
    (isRationalPolytope_imagePolytope f)
  rw [coherentSet_def, hS, McNaughton.mem_polyhedronOfForms_iff]
  refine ⟨fun i ↦ (s (f i)).2, fun h hh ↦ ?_⟩
  have hle := groupState_evalGroup_polytope_le s f h fun y hy ↦ by
    have hyS : y ∈ McNaughton.PolyhedronOfForms S := hS ▸ hy
    exact hyS.2 h hh
  simpa [McNaughton.IntAffineForm.evalGroup_def, McNaughton.IntAffineForm.evalReal_def] using hle

private lemma coherentSet_of_convexHull_witness {n k : ℕ}
    (f : Fin k → MVAlgebra.FreeMVAlgebra (Fin n)) (β : Fin k → unitInterval)
    (hmem : (fun i ↦ (β i : ℝ)) ∈ coherentSet f) :
    ∃ s : MVState (MVAlgebra.FreeMVAlgebra (Fin n)), ∀ i : Fin k, s (f i) = β i := by
  rw [coherentSet_def] at hmem
  change (fun i ↦ (β i : ℝ)) ∈ convexHull ℝ (Set.range (tupleEvalCube f)) at hmem
  obtain ⟨ι, _, w, z, hw0, hw1, hz, hcomb⟩ := mem_convexHull_iff_exists_fintype.mp hmem
  choose v_of hv_of using fun m : ι ↦ Set.mem_range.mp (hz m)
  refine ⟨{ toFun := fun a ↦
              ⟨∑ m : ι, w m * ((MVAlgebra.FreeMVAlgebra.evalCube a (v_of m) :
                  unitInterval) : ℝ),
                Finset.sum_nonneg fun m _ ↦
                  mul_nonneg (hw0 m) (MVAlgebra.FreeMVAlgebra.evalCube a _).2.1,
                (Finset.sum_le_sum fun m _ ↦
                  mul_le_of_le_one_right (hw0 m)
                    (MVAlgebra.FreeMVAlgebra.evalCube a _).2.2).trans_eq hw1⟩
            map_mvOne' := Subtype.ext (by simp [hw1])
            map_add_of_mul_eq_zero' := fun {a b} hab ↦ by
              have hadd_m (m : ι) :
                  ((MVAlgebra.FreeMVAlgebra.evalCube (MVAlgebra.mvAdd a b) (v_of m) :
                    unitInterval) : ℝ) =
                    ((MVAlgebra.FreeMVAlgebra.evalCube a (v_of m) : unitInterval) : ℝ) +
                      ((MVAlgebra.FreeMVAlgebra.evalCube b (v_of m) : unitInterval) : ℝ) := by
                have hm : MVAlgebra.mvMul (MVAlgebra.FreeMVAlgebra.evalCube a (v_of m))
                    (MVAlgebra.FreeMVAlgebra.evalCube b (v_of m)) = MVAlgebra.mvZero := by
                  rw [← MVAlgebra.FreeMVAlgebra.evalCube_mvMul, hab,
                    MVAlgebra.FreeMVAlgebra.evalCube_mvZero]
                have hle : ((MVAlgebra.FreeMVAlgebra.evalCube a (v_of m) :
                    unitInterval) : ℝ) +
                    (MVAlgebra.FreeMVAlgebra.evalCube b (v_of m) : ℝ) ≤ 1 := by
                  have hc := congrArg Subtype.val hm
                  rw [coe_mvMul_icc, coe_mvZero_icc] at hc
                  exact sub_nonpos.mp (sup_eq_right.mp hc)
                rw [MVAlgebra.FreeMVAlgebra.evalCube_mvAdd, coe_mvAdd_icc, inf_eq_left.mpr hle]
              simp_rw [hadd_m, mul_add, Finset.sum_add_distrib] }, fun i ↦ Subtype.ext ?_⟩
  change ∑ m : ι, w m * ((MVAlgebra.FreeMVAlgebra.evalCube (f i) (v_of m) : unitInterval) : ℝ) =
    (β i : ℝ)
  have hci := congrFun hcomb i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hci
  rw [← hci]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← hv_of m]; rfl

/-- Coherence of `β` holds if and only if `β ∈ coherentSet f`. -/
theorem isCoherentBook_iff_mem_coherentSet {n k : ℕ}
    (f : Fin k → MVAlgebra.FreeMVAlgebra (Fin n)) (β : Fin k → unitInterval) :
    IsCoherentBook f β ↔ (fun i ↦ (β i : ℝ)) ∈ coherentSet f := by
  classical
  constructor
  · intro hcoh
    have hcl : IsClosed (coherentSet f) := (isRationalPolytope_imagePolytope f).isClosed
    have hcv : Convex ℝ (coherentSet f) := (isRationalPolytope_imagePolytope f).convex
    by_contra hnot
    obtain ⟨L, c, hLc, hcLβ⟩ := geometric_hahn_banach_closed_point hcv hcl hnot
    let σ : Fin k → ℝ := fun i ↦ -L (Pi.single i 1)
    obtain ⟨v, hv⟩ := hcoh σ
    have hL_eq (z : Fin k → ℝ) : L z = ∑ i : Fin k, L (Pi.single i 1) * z i := by
      conv_lhs => rw [pi_eq_sum_univ z]
      simp only [map_sum, map_smul, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hs : (fun j : Fin k ↦ if i = j then (1 : ℝ) else 0) = Pi.single i 1 := by
        ext j; simp [Pi.single_apply, eq_comm]
      rw [hs, mul_comm]
    have hv_mem : (fun i ↦ ((MVAlgebra.FreeMVAlgebra.evalCube (f i) v : unitInterval) : ℝ)) ∈
        coherentSet f := subset_convexHull ℝ _ ⟨v, rfl⟩
    have hLv := hLc _ hv_mem
    rw [hL_eq] at hLv hcLβ
    have hsum : ∑ i : Fin k, σ i * ((β i : ℝ) -
        ((MVAlgebra.FreeMVAlgebra.evalCube (f i) v : unitInterval) : ℝ)) =
        (∑ i : Fin k, L (Pi.single i 1) *
          ((MVAlgebra.FreeMVAlgebra.evalCube (f i) v : unitInterval) : ℝ)) -
        (∑ i : Fin k, L (Pi.single i 1) * (β i : ℝ)) := by
      simp only [σ, neg_mul, Finset.sum_neg_distrib, mul_sub, Finset.sum_sub_distrib]; ring
    linarith
  · intro hmem σ
    rw [coherentSet_def] at hmem
    change (fun i ↦ (β i : ℝ)) ∈ convexHull ℝ (Set.range (tupleEvalCube f)) at hmem
    obtain ⟨ι, _, w, z, hw0, hw1, hz, hcomb⟩ := mem_convexHull_iff_exists_fintype.mp hmem
    choose v_of hv_of using fun m : ι ↦ Set.mem_range.mp (hz m)
    by_contra hneg; push Not at hneg
    have hpos : ∃ m : ι, 0 < w m := by
      by_contra h0; push Not at h0
      have hw_zero : ∀ m : ι, w m = 0 := fun m ↦ le_antisymm (h0 m) (hw0 m)
      have hs : ∑ m : ι, w m = 0 := Finset.sum_eq_zero fun m _ ↦ hw_zero m
      linarith
    obtain ⟨m₀, hm₀⟩ := hpos
    have hlt : ∑ m : ι, w m * ∑ i : Fin k, σ i * ((β i : ℝ) -
        ((MVAlgebra.FreeMVAlgebra.evalCube (f i) (v_of m) : unitInterval) : ℝ)) < 0 :=
      sum_neg_of_nonpos_of_neg Finset.univ _ m₀ (Finset.mem_univ m₀)
        (fun m _ ↦ mul_nonpos_of_nonneg_of_nonpos (hw0 m) (hneg (v_of m)).le)
        (mul_neg_of_pos_of_neg hm₀ (hneg (v_of m₀)))
    have hzero : ∑ m : ι, w m * ∑ i : Fin k, σ i * ((β i : ℝ) -
        ((MVAlgebra.FreeMVAlgebra.evalCube (f i) (v_of m) : unitInterval) : ℝ)) = 0 := by
      have hstep : ∑ m : ι, w m * ∑ i : Fin k, σ i * ((β i : ℝ) -
          ((MVAlgebra.FreeMVAlgebra.evalCube (f i) (v_of m) : unitInterval) : ℝ)) =
          ∑ i : Fin k, σ i * ((β i : ℝ) * ∑ m : ι, w m -
            ∑ m : ι, w m * z m i) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hzm (m : ι) :
            ((MVAlgebra.FreeMVAlgebra.evalCube (f i) (v_of m) : unitInterval) : ℝ) = z m i := by
          rw [← hv_of m]; rfl
        simp_rw [hzm, mul_sub, Finset.sum_sub_distrib, mul_left_comm (w _) (σ i),
          ← Finset.mul_sum, ← Finset.sum_mul]; ring
      rw [hstep, hw1]
      simp_rw [mul_one]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hci := congrFun hcomb i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hci
      rw [hci, sub_self, mul_zero]
    linarith

/-- Coherence of `β` holds if and only if `β ∈ coherentSetCube f`. -/
theorem isCoherentBook_iff_mem_coherentSetCube {n k : ℕ}
    (f : Fin k → MVAlgebra.FreeMVAlgebra (Fin n)) (β : Fin k → unitInterval) :
    IsCoherentBook f β ↔ β ∈ coherentSetCube f :=
  isCoherentBook_iff_mem_coherentSet f β

/-- Mundici's coherence theorem: a book `β : Fin k → [0, 1]` on Łukasiewicz events
`f : Fin k → Free(n)` is coherent if and only if there exists a standard MV-algebra state `s` of
`Free(n)` extending `β`. -/
theorem thmMund1 {n k : ℕ} (f : Fin k → MVAlgebra.FreeMVAlgebra (Fin n))
    (β : Fin k → unitInterval) :
    IsCoherentBook f β ↔ ∃ s : MVState (MVAlgebra.FreeMVAlgebra (Fin n)),
      ∀ i : Fin k, s (f i) = β i := by
  refine ⟨fun hcoh ↦ ?_, fun ⟨s, hs⟩ ↦ ?_⟩
  · exact coherentSet_of_convexHull_witness f β ((isCoherentBook_iff_mem_coherentSet f β).mp hcoh)
  · have hm := mvState_mem_coherentSet f s
    have hbe : (fun i : Fin k ↦ ((s (f i) : unitInterval) : ℝ)) = fun i ↦ (β i : ℝ) := by
      ext i; rw [hs i]
    rw [hbe] at hm
    exact (isCoherentBook_iff_mem_coherentSet f β).mpr hm

private lemma evalCube_eq_zero_or_one_of_bool {n : ℕ} (a : MVAlgebra.FreeMVAlgebra (Fin n))
    (x : Fin n → unitInterval) (hx : ∀ j : Fin n, x j = MVAlgebra.mvZero ∨ x j = MVAlgebra.mvOne) :
    MVAlgebra.FreeMVAlgebra.evalCube a x = MVAlgebra.mvZero ∨
      MVAlgebra.FreeMVAlgebra.evalCube a x = MVAlgebra.mvOne := by
  obtain ⟨t, rfl⟩ := MVAlgebra.FreeMVAlgebra.mk_surjective (Fin n) a
  rw [MVAlgebra.FreeMVAlgebra.evalCube_mk]
  induction t with
  | var j => exact hx j
  | zero => exact Or.inl rfl
  | neg _ ih =>
    rcases ih with h0 | h1
    · exact Or.inr (by rw [MVTerm.eval_neg, h0, ← MVAlgebra.mvOne_def])
    · exact Or.inl (by rw [MVTerm.eval_neg, h1, MVAlgebra.mvNeg_one])
  | add _ _ iha ihb =>
    rcases iha with ha0 | ha1 <;> rcases ihb with hb0 | hb1
    · exact Or.inl (by rw [MVTerm.eval_add, ha0, hb0, MVAlgebra.mvAdd_zero])
    · exact Or.inr (by rw [MVTerm.eval_add, ha0, hb1, MVAlgebra.zero_mvAdd])
    · exact Or.inr (by rw [MVTerm.eval_add, ha1, hb0, MVAlgebra.mvAdd_zero])
    · exact Or.inr (by rw [MVTerm.eval_add, ha1, hb1, MVAlgebra.mvAdd_one])

/-- Geometric characterization of coherent books for a finite tuple `f` of events in `Free(n)`:
1. `coherentSet f` is a rational polytope in `[0, 1]^k` and contains a Boolean vertex in `{0, 1}^k`;
2. a book `β : Fin k → [0, 1]` is coherent if and only if `β ∈ coherentSet f`. -/
theorem thmCoheGeo {n k : ℕ} (f : Fin k → MVAlgebra.FreeMVAlgebra (Fin n)) :
    McNaughton.IsRationalPolytope k (coherentSet f) ∧
      (∃ p ∈ coherentSet f, ∀ i : Fin k, p i = 0 ∨ p i = 1) ∧
      (∀ β : Fin k → unitInterval, IsCoherentBook f β ↔ (fun i ↦ (β i : ℝ)) ∈ coherentSet f) := by
  refine ⟨isRationalPolytope_imagePolytope f, ?_, isCoherentBook_iff_mem_coherentSet f⟩
  let x₀ : Fin n → unitInterval := fun _ ↦ MVAlgebra.mvZero
  refine ⟨tupleEvalCube f x₀, subset_convexHull ℝ _ ⟨x₀, rfl⟩, fun i ↦ ?_⟩
  rcases evalCube_eq_zero_or_one_of_bool (f i) x₀ fun _ ↦ Or.inl rfl with h0 | h1
  · exact Or.inl (by change ((MVAlgebra.FreeMVAlgebra.evalCube (f i) x₀ :
        unitInterval) : ℝ) = 0; rw [h0, coe_mvZero_icc])
  · exact Or.inr (by change ((MVAlgebra.FreeMVAlgebra.evalCube (f i) x₀ :
        unitInterval) : ℝ) = 1; rw [h1, coe_mvOne_icc])

/-- `coherentSetCube f` is a rational polytope in `Fin k → unitInterval` containing a Boolean point.
-/
theorem isRationalPolytopeCube_coherentSetCube {n k : ℕ}
    (f : Fin k → MVAlgebra.FreeMVAlgebra (Fin n)) :
    McNaughton.IsRationalPolytopeCube k (coherentSetCube f) ∧
      (∃ p ∈ coherentSetCube f, ∀ i : Fin k, p i = MVAlgebra.mvZero ∨ p i = MVAlgebra.mvOne) := by
  have himg : (fun x : Fin k → unitInterval ↦ (McNaughton.unitCubeEquiv x : Fin k → ℝ)) ''
      coherentSetCube f = coherentSet f := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hy
      have hy_cube : y ∈ McNaughton.unitCube k :=
        (isRationalPolytope_imagePolytope f).subset_unitCube hy
      exact ⟨McNaughton.unitCubeEquiv.symm ⟨y, hy_cube⟩, hy, rfl⟩
  refine ⟨(McNaughton.isRationalPolytopeCube_iff.mpr (himg ▸ isRationalPolytope_imagePolytope f)),
    ?_⟩
  let x₀ : Fin n → unitInterval := fun _ ↦ MVAlgebra.mvZero
  let p : Fin k → unitInterval := fun i ↦ MVAlgebra.FreeMVAlgebra.evalCube (f i) x₀
  refine ⟨p, subset_convexHull ℝ _ ⟨x₀, rfl⟩, fun i ↦ ?_⟩
  exact evalCube_eq_zero_or_one_of_bool (f i) x₀ fun _ ↦ Or.inl rfl

/-- Evaluate a modal formula `Φ = t[P(φ₁), ..., P(φ_k)]` under a book `β : Fin es.length → [0, 1]`
indexed by an event list `es : List EventForm`. -/
def bookEval {k : ℕ} (es : List EventForm) (hlen : es.length = k)
    (β : Fin k → unitInterval) (Φ : ModalForm) : unitInterval :=
  Φ.eval fun φ ↦ if h : φ ∈ es then β ⟨es.idxOf φ, (List.idxOf_lt_length_iff.mpr h).trans_eq hlen⟩
    else MVAlgebra.mvZero

private lemma bookEval_eq_evalMVState {vs : List ℕ} {es : List EventForm}
    (s : MVState (MVAlgebra.FreeMVAlgebra (Fin vs.length)))
    (Φ : ModalForm) (hΦ : ∀ φ ∈ modalEvents Φ, φ ∈ es) :
    bookEval es rfl (fun i : Fin es.length ↦ s (freeOfEvent vs (es.get i))) Φ =
      evalMVState vs s Φ := by
  change Φ.eval _ = Φ.eval fun φ ↦ s (freeOfEvent vs φ)
  induction Φ with
  | var φ =>
    have hmem : φ ∈ es := hΦ φ (by
      change φ ∈ modalEvents (P φ); rw [modalEvents_p]; exact Finset.mem_singleton_self _)
    simp only [MVTerm.eval_var, hmem, ↓reduceDIte, List.get_eq_getElem, List.getElem_idxOf]
  | zero => rfl
  | neg Φ ih =>
    simp only [MVTerm.eval_neg]
    congr 1; exact ih fun φ hφ ↦ hΦ φ (by simpa [modalEvents_neg] using hφ)
  | add Φ₁ Φ₂ ih₁ ih₂ =>
    simp only [MVTerm.eval_add]
    congr 1
    · exact ih₁ fun φ hφ ↦ hΦ φ (by simp [modalEvents_add, hφ])
    · exact ih₂ fun φ hφ ↦ hΦ φ (by simp [modalEvents_add, hφ])

/-- Local coherent-book completeness of `FP(Ł, Ł)`: for any modal formulas `Φ, Ψ`, variable list
`vs` covering `Var(Φ, Ψ)`, and event list `es` covering `modalEvents Φ ∪ modalEvents Ψ`, `Φ ⊢_FP Ψ`
if and only if every coherent book `β ∈ coherentSetCube (fun i ↦ freeOfEvent vs (es.get i))`
satisfying `β ⊨ Φ` also satisfies `β ⊨ Ψ`. -/
theorem corComplCoherBooks (Φ Ψ : ModalForm) {vs : List ℕ} {es : List EventForm}
    (hvs : ∀ x ∈ modalVars Φ ∪ modalVars Ψ, x ∈ vs)
    (hes : ∀ φ ∈ modalEvents Φ ∪ modalEvents Ψ, φ ∈ es) :
    let f : Fin es.length → MVAlgebra.FreeMVAlgebra (Fin vs.length) :=
      fun i ↦ freeOfEvent vs (es.get i)
    FP.Derivable {Φ} Ψ ↔
      ∀ β ∈ coherentSetCube f, bookEval es rfl β Φ = MVAlgebra.mvOne →
        bookEval es rfl β Ψ = MVAlgebra.mvOne := by
  intro f
  rw [thmCompl2_of_subset Φ Ψ hvs]
  constructor
  · intro hsem β hβ hΦ
    obtain ⟨s, hs⟩ := coherentSet_of_convexHull_witness f β hβ
    have hβ_eq : β = fun i ↦ s (f i) := funext fun i ↦ (hs i).symm
    rw [hβ_eq, bookEval_eq_evalMVState s Φ fun φ hφ ↦ hes φ (Finset.mem_union_left _ hφ)] at hΦ
    rw [hβ_eq, bookEval_eq_evalMVState s Ψ fun φ hφ ↦ hes φ (Finset.mem_union_right _ hφ)]
    exact hsem s hΦ
  · intro hbook s hsΦ
    let β : Fin es.length → unitInterval := fun i ↦ s (f i)
    have hβ_mem : β ∈ coherentSetCube f := mvState_mem_coherentSet f s
    have hΦ' : bookEval es rfl β Φ = MVAlgebra.mvOne := by
      rw [bookEval_eq_evalMVState s Φ fun φ hφ ↦ hes φ (Finset.mem_union_left _ hφ)]
      exact hsΦ
    have hΨ' := hbook β hβ_mem hΦ'
    rwa [bookEval_eq_evalMVState s Ψ fun φ hφ ↦ hes φ (Finset.mem_union_right _ hφ)] at hΨ'

/-- Equivalent formulation of `corComplCoherBooks` in terms of `β : EventForm → unitInterval`
coherent on `modalEvents Φ ∪ modalEvents Ψ`. -/
theorem corComplCoherBooks_fun (Φ Ψ : ModalForm) :
    let vs := sortedVars (modalVars Φ ∪ modalVars Ψ)
    let es := (modalEvents Φ ∪ modalEvents Ψ).toList
    let f : Fin es.length → MVAlgebra.FreeMVAlgebra (Fin vs.length) :=
      fun i ↦ freeOfEvent vs (es.get i)
    FP.Derivable {Φ} Ψ ↔
      ∀ β : EventForm → unitInterval,
        (fun i : Fin es.length ↦ β (es.get i)) ∈ coherentSetCube f →
        Φ.eval β = MVAlgebra.mvOne → Ψ.eval β = MVAlgebra.mvOne := by
  intro vs es f
  have h1 := corComplCoherBooks Φ Ψ (fun _ h ↦ mem_sortedVars.mpr h)
    (fun _ h ↦ Finset.mem_toList.mpr h)
  dsimp only at h1
  rw [h1]
  constructor
  · intro h β hβ hΦ
    let β' : Fin es.length → unitInterval := fun i ↦ β (es.get i)
    have heval (X : ModalForm) (hX : ∀ φ ∈ modalEvents X, φ ∈ es) :
        bookEval es rfl β' X = X.eval β := by
      change X.eval _ = X.eval β
      induction X with
      | var φ =>
        have hmem := hX φ (by
          change φ ∈ modalEvents (P φ); rw [modalEvents_p]; exact Finset.mem_singleton_self _)
        simp only [MVTerm.eval_var, hmem, ↓reduceDIte, β', List.get_eq_getElem,
          List.getElem_idxOf]
      | zero => rfl
      | neg _ ih =>
        simp only [MVTerm.eval_neg]; congr 1; exact ih fun φ hφ ↦ hX φ (by simpa using hφ)
      | add _ _ ih1 ih2 =>
        simp only [MVTerm.eval_add]; congr 1
        · exact ih1 fun φ hφ ↦ hX φ (by simp [modalEvents_add, hφ])
        · exact ih2 fun φ hφ ↦ hX φ (by simp [modalEvents_add, hφ])
    rw [← heval Φ fun φ hφ ↦ Finset.mem_toList.mpr (Finset.mem_union_left _ hφ)] at hΦ
    rw [← heval Ψ fun φ hφ ↦ Finset.mem_toList.mpr (Finset.mem_union_right _ hφ)]
    exact h β' hβ hΦ
  · intro h β' hβ hΦ
    let β : EventForm → unitInterval := fun φ ↦
      if h : φ ∈ es then β' ⟨es.idxOf φ, List.idxOf_lt_length_iff.mpr h⟩ else MVAlgebra.mvZero
    have hβ_eq : (fun i : Fin es.length ↦ β (es.get i)) = β' := by
      have hnd : es.Nodup := Finset.nodup_toList _
      funext i
      have hi : es.get i ∈ es := List.get_mem _ _
      simp only [β, hi, ↓reduceDIte]
      have hidx : List.idxOf (es.get i) es = i.1 := by
        rw [List.get_eq_getElem]; exact hnd.idxOf_getElem i.1 i.2
      exact congrArg β'
        (Fin.ext (a := ⟨List.idxOf (es.get i) es, List.idxOf_lt_length_iff.mpr hi⟩)
          (b := i) hidx)
    have hΦ' : Φ.eval β = MVAlgebra.mvOne := hΦ
    exact h β (hβ_eq ▸ hβ) hΦ'

end CoherenceAndMundici

section CoherentSetPropertiesAndExamples

/-- A subset `C ⊆ [0, 1]^k` is a coherent set if `C = coherentSet f` for some finite tuple of
Łukasiewicz events `f : Fin k → Free(n)`. -/
def IsCoherentSet {k : ℕ} (C : Set (Fin k → ℝ)) : Prop :=
  ∃ (n : ℕ) (f : Fin k → MVAlgebra.FreeMVAlgebra (Fin n)), C = coherentSet f

/-- Unit-cube variant of `IsCoherentSet` (`C ⊆ Fin k → unitInterval`). -/
def IsCoherentSetCube {k : ℕ} (C : Set (Fin k → unitInterval)) : Prop :=
  ∃ (n : ℕ) (f : Fin k → MVAlgebra.FreeMVAlgebra (Fin n)), C = coherentSetCube f

private lemma tupleEvalCube_apply {n t : ℕ} (f : Fin t → MVAlgebra.FreeMVAlgebra (Fin n))
    (x : Fin n → unitInterval) (j : Fin t) :
    tupleEvalCube f x j = ((MVAlgebra.FreeMVAlgebra.evalCube (f j) x : unitInterval) : ℝ) := rfl

/-- Coordinate projection of a coherent set `coherentSet f` along `ι : Fin m → Fin k` coincides
with the coherent set `coherentSet (f ∘ ι)`. -/
theorem propRestrictC {n k m : ℕ} (f : Fin k → MVAlgebra.FreeMVAlgebra (Fin n))
    (ι : Fin m → Fin k) :
    (fun p : Fin k → ℝ ↦ p ∘ ι) '' coherentSet f = coherentSet (f ∘ ι) := by
  let π : (Fin k → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun p ↦ p ∘ ι
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  change π '' imagePolytope f = imagePolytope (f ∘ ι)
  change π '' convexHull ℝ (Set.range (tupleEvalCube f)) =
    convexHull ℝ (Set.range (tupleEvalCube (f ∘ ι)))
  rw [π.image_convexHull]
  congr 1; ext y; simp only [Set.mem_image, Set.mem_range, π]
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩; exact ⟨tupleEvalCube f x, ⟨x, rfl⟩, rfl⟩

/-- Unit-cube version of `propRestrictC`: restriction of coherent books coincides with the coherent
set on the restricted tuple. -/
theorem propRestrictC_cube {n k m : ℕ} (f : Fin k → MVAlgebra.FreeMVAlgebra (Fin n))
    (ι : Fin m → Fin k) :
    (fun β : Fin k → unitInterval ↦ β ∘ ι) '' coherentSetCube f = coherentSetCube (f ∘ ι) := by
  ext γ; constructor
  · rintro ⟨β, hβ, rfl⟩
    have h := propRestrictC f ι
    have hm : (fun i ↦ ((β ∘ ι) i : ℝ)) ∈ (fun p : Fin k → ℝ ↦ p ∘ ι) '' coherentSet f :=
      ⟨fun i ↦ (β i : ℝ), hβ, rfl⟩
    rwa [h] at hm
  · intro hγ
    have hm : (fun i ↦ (γ i : ℝ)) ∈ (fun p : Fin k → ℝ ↦ p ∘ ι) '' coherentSet f := by
      rw [propRestrictC]; exact hγ
    obtain ⟨p, hp, hpi⟩ := hm
    have hp_cube : p ∈ McNaughton.unitCube k :=
      (isRationalPolytope_imagePolytope f).subset_unitCube hp
    refine ⟨fun i ↦ ⟨p i, (hp_cube i).1, (hp_cube i).2⟩, hp, funext fun j ↦ Subtype.ext ?_⟩
    exact congrFun hpi j

/-- For `x ∨ y` and `x ⊕ y` in `Free(2)`, `coherentSet ![x ∨ y, x ⊕ y]` equals
`convexHull ℝ {![0, 0], ![1, 1], ![1 / 2, 1]}`. -/
theorem exCConstruction :
    let x : MVAlgebra.FreeMVAlgebra (Fin 2) := MVAlgebra.FreeMVAlgebra.var 0
    let y : MVAlgebra.FreeMVAlgebra (Fin 2) := MVAlgebra.FreeMVAlgebra.var 1
    coherentSet ![MVAlgebra.mvSup x y, MVAlgebra.mvAdd x y] =
      convexHull ℝ ({![0, 0], ![1, 1], ![1 / 2, 1]} : Set (Fin 2 → ℝ)) := by
  intro x y
  let f : Fin 2 → MVAlgebra.FreeMVAlgebra (Fin 2) := ![MVAlgebra.mvSup x y, MVAlgebra.mvAdd x y]
  change imagePolytope f = _
  change convexHull ℝ (Set.range (tupleEvalCube f)) = _
  refine Set.Subset.antisymm (convexHull_min ?_ (convex_convexHull ℝ _))
    (convexHull_min ?_ (convex_convexHull ℝ _))
  · rintro _ ⟨v, rfl⟩
    let a : ℝ := (v 0 : ℝ)
    let b : ℝ := (v 1 : ℝ)
    have ha0 : 0 ≤ a := (v 0).2.1; have ha1 : a ≤ 1 := (v 0).2.2
    have hb0 : 0 ≤ b := (v 1).2.1; have hb1 : b ≤ 1 := (v 1).2.2
    let u : ℝ := max a b
    let w : ℝ := min (a + b) 1
    have hpt : tupleEvalCube f v = ![u, w] := by
      ext i; fin_cases i
      · simp [tupleEvalCube_apply, f, x, y, coe_mvSup_icc, u, a, b]
      · simp [tupleEvalCube_apply, f, x, y, coe_mvAdd_icc, w, a, b]
    rw [hpt]
    have hu1 : u ≤ 1 := max_le ha1 hb1
    have hw1 : w ≤ 1 := min_le_right _ _
    have huw : u ≤ w := le_min (max_le (by linarith) (by linarith)) hu1
    have hw2u : w ≤ 2 * u := (min_le_left _ _).trans (by
      have h1 : a ≤ u := le_max_left a b
      have h2 : b ≤ u := le_max_right a b
      linarith)
    let w₁ : ℝ := 1 - w
    let w₂ : ℝ := 2 * u - w
    let w₃ : ℝ := 2 * (w - u)
    have hw₁0 : 0 ≤ w₁ := sub_nonneg.mpr hw1
    have hw₂0 : 0 ≤ w₂ := sub_nonneg.mpr hw2u
    have hw₃0 : 0 ≤ w₃ := mul_nonneg (by norm_num) (sub_nonneg.mpr huw)
    have hsum : w₁ + w₂ + w₃ = 1 := by dsimp only [w₁, w₂, w₃]; ring
    have heq : ![u, w] =
        w₁ • (![0, 0] : Fin 2 → ℝ) + w₂ • (![1, 1] : Fin 2 → ℝ) +
          w₃ • (![1 / 2, 1] : Fin 2 → ℝ) := by
      ext i; fin_cases i <;> dsimp only [w₁, w₂, w₃] <;> norm_num <;> ring
    rw [heq]
    have hcv := convex_convexHull ℝ ({![0, 0], ![1, 1], ![1 / 2, 1]} : Set (Fin 2 → ℝ))
    let z : Fin 3 → Fin 2 → ℝ := ![(![0, 0] : Fin 2 → ℝ), ![1, 1], ![1 / 2, 1]]
    have hcomb := hcv.sum_mem (t := Finset.univ) (w := ![w₁, w₂, w₃]) (z := z)
      (fun j _ ↦ by fin_cases j <;> simp [hw₁0, hw₂0, hw₃0])
      (by simp [Fin.sum_univ_three, hsum])
      (fun j _ ↦ by fin_cases j <;> exact subset_convexHull ℝ _ (by simp [z]))
    simpa [Fin.sum_univ_three, z, add_assoc] using hcomb
  · rintro _ (rfl | rfl | rfl)
    · refine subset_convexHull ℝ _ ⟨fun _ ↦ MVAlgebra.mvZero, ?_⟩
      ext i; fin_cases i <;> simp [tupleEvalCube_apply, f, x, y, coe_mvZero_icc]
    · refine subset_convexHull ℝ _ ⟨fun _ ↦ MVAlgebra.mvOne, ?_⟩
      ext i; fin_cases i <;> simp [tupleEvalCube_apply, f, x, y, coe_mvOne_icc]
    · refine subset_convexHull ℝ _ ⟨fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩, ?_⟩
      ext i; fin_cases i
      · simp [tupleEvalCube_apply, f, x, y]
      · simp [tupleEvalCube_apply, f, x, y, coe_mvAdd_icc]; norm_num

/-- Distinct event tuples `{x ∧ y, x ⊕ y}` and `{x ⊙ y, x ⊕ y}` in `Free(2)` determine the same
coherent set `co {(0,0), (0,1), (1,1)}`. -/
theorem exNonUniqueCoherentSet :
    let x : MVAlgebra.FreeMVAlgebra (Fin 2) := MVAlgebra.FreeMVAlgebra.var 0
    let y : MVAlgebra.FreeMVAlgebra (Fin 2) := MVAlgebra.FreeMVAlgebra.var 1
    coherentSet ![MVAlgebra.mvInf x y, MVAlgebra.mvAdd x y] =
      coherentSet ![MVAlgebra.mvMul x y, MVAlgebra.mvAdd x y] := by
  intro x y
  let f₁ : Fin 2 → MVAlgebra.FreeMVAlgebra (Fin 2) := ![MVAlgebra.mvInf x y, MVAlgebra.mvAdd x y]
  let f₂ : Fin 2 → MVAlgebra.FreeMVAlgebra (Fin 2) := ![MVAlgebra.mvMul x y, MVAlgebra.mvAdd x y]
  let T : Set (Fin 2 → ℝ) := convexHull ℝ {![0, 0], ![0, 1], ![1, 1]}
  have hchar (f : Fin 2 → MVAlgebra.FreeMVAlgebra (Fin 2))
      (hle : ∀ v : Fin 2 → unitInterval, tupleEvalCube f v 0 ≤ tupleEvalCube f v 1)
      (h00 : ∃ v, tupleEvalCube f v = ![0, 0]) (h01 : ∃ v, tupleEvalCube f v = ![0, 1])
      (h11 : ∃ v, tupleEvalCube f v = ![1, 1]) :
      coherentSet f = T := by
    change convexHull ℝ (Set.range (tupleEvalCube f)) = T
    refine Set.Subset.antisymm (convexHull_min ?_ (convex_convexHull ℝ _))
      (convexHull_min ?_ (convex_convexHull ℝ _))
    · rintro _ ⟨v, rfl⟩
      let u := tupleEvalCube f v 0
      let w := tupleEvalCube f v 1
      have hu0 : 0 ≤ u := (MVAlgebra.FreeMVAlgebra.evalCube (f 0) v).2.1
      have hw1 : w ≤ 1 := (MVAlgebra.FreeMVAlgebra.evalCube (f 1) v).2.2
      have huw : u ≤ w := hle v
      have hvec : tupleEvalCube f v = (1 - w) • ![0, 0] + (w - u) • ![0, 1] + u • ![1, 1] := by
        ext i; fin_cases i <;> simp [u, w]
      rw [hvec]
      have hcv := convex_convexHull ℝ ({![0, 0], ![0, 1], ![1, 1]} : Set (Fin 2 → ℝ))
      let z : Fin 3 → Fin 2 → ℝ := ![(![0, 0] : Fin 2 → ℝ), ![0, 1], ![1, 1]]
      have hcomb := hcv.sum_mem (t := Finset.univ) (w := ![1 - w, w - u, u]) (z := z)
        (fun j _ ↦ by fin_cases j <;> simp [sub_nonneg.mpr, hw1, huw, hu0])
        (by simp [Fin.sum_univ_three])
        (fun j _ ↦ by fin_cases j <;> exact subset_convexHull ℝ _ (by simp [z]))
      simpa [Fin.sum_univ_three, z, add_assoc] using hcomb
    · rintro _ (rfl | rfl | rfl)
      · obtain ⟨v, hv⟩ := h00; exact subset_convexHull ℝ _ ⟨v, hv⟩
      · obtain ⟨v, hv⟩ := h01; exact subset_convexHull ℝ _ ⟨v, hv⟩
      · obtain ⟨v, hv⟩ := h11; exact subset_convexHull ℝ _ ⟨v, hv⟩
  have hf1 := hchar f₁ (fun v ↦ by
    simp only [tupleEvalCube_apply, f₁, Matrix.cons_val_zero, Matrix.cons_val_one,
      MVAlgebra.FreeMVAlgebra.evalCube_mvInf, MVAlgebra.FreeMVAlgebra.evalCube_mvAdd,
      coe_mvInf_icc, coe_mvAdd_icc]
    exact le_min ((min_le_left _ _).trans (le_add_of_nonneg_right (v 1).2.1))
      ((min_le_left _ _).trans (v 0).2.2))
    ⟨![MVAlgebra.mvZero, MVAlgebra.mvZero], by
      ext i; fin_cases i <;> simp [tupleEvalCube_apply, f₁, x, y, coe_mvZero_icc]⟩
    ⟨![MVAlgebra.mvOne, MVAlgebra.mvZero], by
      ext i; fin_cases i
      · simp [tupleEvalCube_apply, f₁, x, y, coe_mvInf_icc, coe_mvOne_icc, coe_mvZero_icc]
      · simp [tupleEvalCube_apply, f₁, x, y, coe_mvOne_icc]⟩
    ⟨![MVAlgebra.mvOne, MVAlgebra.mvOne], by
      ext i; fin_cases i <;> simp [tupleEvalCube_apply, f₁, x, y, coe_mvOne_icc]⟩
  have hf2 := hchar f₂ (fun v ↦ by
    simp only [tupleEvalCube_apply, f₂, x, y, Matrix.cons_val_zero, Matrix.cons_val_one,
      MVAlgebra.FreeMVAlgebra.evalCube_mvMul, MVAlgebra.FreeMVAlgebra.evalCube_mvAdd,
      MVAlgebra.FreeMVAlgebra.evalCube_var, coe_mvMul_icc, coe_mvAdd_icc]
    exact le_min (max_le (by linarith [(v 0).2.2]) (add_nonneg (v 0).2.1 (v 1).2.1))
      (max_le (by linarith [(v 0).2.2, (v 1).2.2]) zero_le_one))
    ⟨![MVAlgebra.mvZero, MVAlgebra.mvZero], by
      ext i; fin_cases i <;> simp [tupleEvalCube_apply, f₂, x, y, coe_mvZero_icc]⟩
    ⟨![MVAlgebra.mvOne, MVAlgebra.mvZero], by
      ext i; fin_cases i <;>
        simp [tupleEvalCube_apply, f₂, x, y, coe_mvOne_icc, coe_mvZero_icc]⟩
    ⟨![MVAlgebra.mvOne, MVAlgebra.mvOne], by
      ext i; fin_cases i <;> simp [tupleEvalCube_apply, f₂, x, y, coe_mvOne_icc]⟩
  exact hf1.trans hf2.symm

/-- The point `⟨1, 1/2, 0⟩` does not belong to `coherentSet ![x ⊕ y, x ⊙ y, x ∧ y]` in `Free(2)`,
because `x ⊙ y ≤ x ∧ y` holds pointwise on `[0, 1]^2`. -/
theorem not_mem_exThreeEvents_paperVertex :
    let x : MVAlgebra.FreeMVAlgebra (Fin 2) := MVAlgebra.FreeMVAlgebra.var 0
    let y : MVAlgebra.FreeMVAlgebra (Fin 2) := MVAlgebra.FreeMVAlgebra.var 1
    (![1, 1 / 2, 0] : Fin 3 → ℝ) ∉
      coherentSet ![MVAlgebra.mvAdd x y, MVAlgebra.mvMul x y, MVAlgebra.mvInf x y] := by
  intro x y hmem
  let f : Fin 3 → MVAlgebra.FreeMVAlgebra (Fin 2) :=
    ![MVAlgebra.mvAdd x y, MVAlgebra.mvMul x y, MVAlgebra.mvInf x y]
  change (![1, 1 / 2, 0] : Fin 3 → ℝ) ∈ convexHull ℝ (Set.range (tupleEvalCube f)) at hmem
  have hsub : Set.range (tupleEvalCube f) ⊆ {p : Fin 3 → ℝ | p 1 ≤ p 2} := by
    rintro _ ⟨v, rfl⟩
    have h1 : tupleEvalCube f v 1 = max ((v 0 : ℝ) + (v 1 : ℝ) - 1) 0 := by
      simp [tupleEvalCube_apply, f, x, y, coe_mvMul_icc]
    have h2 : tupleEvalCube f v 2 = min (v 0 : ℝ) (v 1 : ℝ) := by
      simp [tupleEvalCube_apply, f, x, y, coe_mvInf_icc]
    change tupleEvalCube f v 1 ≤ tupleEvalCube f v 2
    rw [h1, h2]
    exact max_le (le_min (by linarith [(v 1).2.2]) (by linarith [(v 0).2.2]))
      (le_min (v 0).2.1 (v 1).2.1)
  have hconv : Convex ℝ {p : Fin 3 → ℝ | p 1 ≤ p 2} := fun p hp q hq a b ha hb _ ↦ by
    change a * p 1 + b * q 1 ≤ a * p 2 + b * q 2
    exact add_le_add (mul_le_mul_of_nonneg_left hp ha) (mul_le_mul_of_nonneg_left hq hb)
  have hle := convexHull_min hsub hconv hmem
  change (1 / 2 : ℝ) ≤ 0 at hle
  norm_num at hle

/-- The coherent set of `{x ⊕ y, x ⊙ y, x ∧ y}` in `Free(2)` equals
`co {⟨0,0,0⟩, ⟨1,0,0⟩, ⟨1,1,1⟩, ⟨1, 0, 1/2⟩}` (attained at `(0,0)`, `(1,0)`, `(1,1)`,
`(1/2, 1/2)`). -/
theorem exThreeEventsRepaired :
    let x : MVAlgebra.FreeMVAlgebra (Fin 2) := MVAlgebra.FreeMVAlgebra.var 0
    let y : MVAlgebra.FreeMVAlgebra (Fin 2) := MVAlgebra.FreeMVAlgebra.var 1
    coherentSet ![MVAlgebra.mvAdd x y, MVAlgebra.mvMul x y, MVAlgebra.mvInf x y] =
      convexHull ℝ ({![0, 0, 0], ![1, 0, 0], ![1, 1, 1], ![1, 0, 1 / 2]} : Set (Fin 3 → ℝ)) := by
  intro x y
  let f : Fin 3 → MVAlgebra.FreeMVAlgebra (Fin 2) :=
    ![MVAlgebra.mvAdd x y, MVAlgebra.mvMul x y, MVAlgebra.mvInf x y]
  change convexHull ℝ (Set.range (tupleEvalCube f)) = _
  refine Set.Subset.antisymm (convexHull_min ?_ (convex_convexHull ℝ _))
    (convexHull_min ?_ (convex_convexHull ℝ _))
  · rintro _ ⟨v, rfl⟩
    let a := (v 0 : ℝ); let b := (v 1 : ℝ)
    have ha0 : 0 ≤ a := (v 0).2.1; have ha1 : a ≤ 1 := (v 0).2.2
    have hb0 : 0 ≤ b := (v 1).2.1; have hb1 : b ≤ 1 := (v 1).2.2
    let p₀ := min (a + b) 1
    let p₁ := max (a + b - 1) 0
    let p₂ := min a b
    have hpt : tupleEvalCube f v = ![p₀, p₁, p₂] := by
      ext i; fin_cases i
      · simp [tupleEvalCube_apply, f, x, y, coe_mvAdd_icc, p₀, a, b]
      · simp [tupleEvalCube_apply, f, x, y, coe_mvMul_icc, p₁, a, b]
      · simp [tupleEvalCube_apply, f, x, y, coe_mvInf_icc, p₂, a, b]
    rw [hpt]
    have hp₀1 : p₀ ≤ 1 := min_le_right _ _
    have hp₁0 : 0 ≤ p₁ := le_max_right _ _
    have hp₁₂ : p₁ ≤ p₂ :=
      max_le (le_min (by linarith) (by linarith)) (le_min ha0 hb0)
    have h2p₂ : 2 * p₂ ≤ p₀ + p₁ := by
      have hsum : p₀ + p₁ = a + b := by
        dsimp only [p₀, p₁]
        rcases le_total (a + b) 1 with h | h
        · rw [min_eq_left h, max_eq_right (by linarith), add_zero]
        · rw [min_eq_right h, max_eq_left (by linarith)]; ring
      rw [hsum]
      linarith [min_le_left a b, min_le_right a b]
    let w₀ : ℝ := 1 - p₀
    let w₁ : ℝ := p₀ + p₁ - 2 * p₂
    let w₂ : ℝ := p₁
    let w₃ : ℝ := 2 * (p₂ - p₁)
    have hsum : w₀ + w₁ + w₂ + w₃ = 1 := by dsimp only [w₀, w₁, w₂, w₃]; ring
    have heq : ![p₀, p₁, p₂] =
        w₀ • (![0, 0, 0] : Fin 3 → ℝ) + w₁ • (![1, 0, 0] : Fin 3 → ℝ) +
          w₂ • (![1, 1, 1] : Fin 3 → ℝ) + w₃ • (![1, 0, 1 / 2] : Fin 3 → ℝ) := by
      ext i; fin_cases i <;> dsimp only [w₀, w₁, w₂, w₃] <;> norm_num <;> ring
    rw [heq]
    have hcv := convex_convexHull ℝ
      ({![0, 0, 0], ![1, 0, 0], ![1, 1, 1], ![1, 0, 1 / 2]} : Set (Fin 3 → ℝ))
    let z : Fin 4 → Fin 3 → ℝ :=
      ![(![0, 0, 0] : Fin 3 → ℝ), ![1, 0, 0], ![1, 1, 1], ![1, 0, 1 / 2]]
    have hw_nn : ∀ j : Fin 4, 0 ≤ (![w₀, w₁, w₂, w₃] : Fin 4 → ℝ) j := fun j ↦ by
      fin_cases j <;> simp [w₀, w₁, w₂, w₃] <;> linarith
    have hcomb := hcv.sum_mem (t := Finset.univ) (w := ![w₀, w₁, w₂, w₃]) (z := z)
      (fun j _ ↦ hw_nn j)
      (by simp [Fin.sum_univ_four, hsum])
      (fun j _ ↦ by fin_cases j <;> exact subset_convexHull ℝ _ (by simp [z]))
    simpa [Fin.sum_univ_four, z, add_assoc] using hcomb
  · rintro _ (rfl | rfl | rfl | rfl)
    · refine subset_convexHull ℝ _ ⟨![MVAlgebra.mvZero, MVAlgebra.mvZero], ?_⟩
      ext i; fin_cases i <;> simp [tupleEvalCube_apply, f, x, y, coe_mvZero_icc]
    · refine subset_convexHull ℝ _ ⟨![MVAlgebra.mvOne, MVAlgebra.mvZero], ?_⟩
      ext i; fin_cases i <;>
        simp [tupleEvalCube_apply, f, x, y, coe_mvOne_icc, coe_mvZero_icc]
    · refine subset_convexHull ℝ _ ⟨![MVAlgebra.mvOne, MVAlgebra.mvOne], ?_⟩
      ext i; fin_cases i <;> simp [tupleEvalCube_apply, f, x, y, coe_mvOne_icc]
    · refine subset_convexHull ℝ _ ⟨fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩, ?_⟩
      ext i; fin_cases i
      · simp [tupleEvalCube_apply, f, x, y, coe_mvAdd_icc]; norm_num
      · simp [tupleEvalCube_apply, f, x, y, coe_mvMul_icc]; norm_num
      · simp [tupleEvalCube_apply, f, x, y]

/-- The three coordinate projections of `𝒞_{x⊕y, x⊙y, x∧y}` onto `(x⊕y, x∧y)`, `(x⊙y, x∧y)`, and
`(x⊕y, x⊙y)` satisfy `𝒞_{x⊕y,x∧y} = 𝒞_{x⊕y,x⊙y} = co {⟨0,0⟩, ⟨1,0⟩, ⟨1,1⟩}` and
`𝒞_{x⊙y,x∧y} = co {⟨0,0⟩, ⟨0, 1/2⟩, ⟨1,1⟩}`. -/
theorem exThreeEventsProjections :
    let x : MVAlgebra.FreeMVAlgebra (Fin 2) := MVAlgebra.FreeMVAlgebra.var 0
    let y : MVAlgebra.FreeMVAlgebra (Fin 2) := MVAlgebra.FreeMVAlgebra.var 1
    coherentSet ![MVAlgebra.mvAdd x y, MVAlgebra.mvInf x y] =
        convexHull ℝ ({![0, 0], ![1, 0], ![1, 1]} : Set (Fin 2 → ℝ)) ∧
      coherentSet ![MVAlgebra.mvMul x y, MVAlgebra.mvInf x y] =
        convexHull ℝ ({![0, 0], ![0, 1 / 2], ![1, 1]} : Set (Fin 2 → ℝ)) ∧
      coherentSet ![MVAlgebra.mvAdd x y, MVAlgebra.mvMul x y] =
        convexHull ℝ ({![0, 0], ![1, 0], ![1, 1]} : Set (Fin 2 → ℝ)) ∧
      coherentSet ![MVAlgebra.mvAdd x y, MVAlgebra.mvInf x y] =
        coherentSet ![MVAlgebra.mvAdd x y, MVAlgebra.mvMul x y] := by
  intro x y
  let f : Fin 3 → MVAlgebra.FreeMVAlgebra (Fin 2) :=
    ![MVAlgebra.mvAdd x y, MVAlgebra.mvMul x y, MVAlgebra.mvInf x y]
  have h3 := exThreeEventsRepaired
  change coherentSet f = _ at h3
  have proj_hull {m : ℕ} (ι : Fin m → Fin 3) (S : Set (Fin 3 → ℝ)) :
      (fun p : Fin 3 → ℝ ↦ p ∘ ι) '' convexHull ℝ S =
        convexHull ℝ ((fun p : Fin 3 → ℝ ↦ p ∘ ι) '' S) := by
    let π : (Fin 3 → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
      { toFun := fun p ↦ p ∘ ι
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact π.image_convexHull S
  have h13 : coherentSet ![MVAlgebra.mvAdd x y, MVAlgebra.mvInf x y] =
      convexHull ℝ ({![0, 0], ![1, 0], ![1, 1]} : Set (Fin 2 → ℝ)) := by
    have hcomp : f ∘ ![0, 2] = ![MVAlgebra.mvAdd x y, MVAlgebra.mvInf x y] := by
      ext i; fin_cases i <;> rfl
    rw [← hcomp, ← propRestrictC f ![0, 2], h3, proj_hull]
    refine Set.Subset.antisymm (convexHull_min ?_ (convex_convexHull ℝ _))
      (convexHull_min ?_ (convex_convexHull ℝ _))
    · rintro _ ⟨p, hp, rfl⟩
      rcases hp with rfl | rfl | rfl | rfl
      · exact subset_convexHull ℝ _ (by simp [show ![0, 0, 0] ∘ ![0, 2] = (![0, 0] : Fin 2 → ℝ)
          from by ext i; fin_cases i <;> rfl])
      · exact subset_convexHull ℝ _ (by simp [show ![1, 0, 0] ∘ ![0, 2] = (![1, 0] : Fin 2 → ℝ)
          from by ext i; fin_cases i <;> rfl])
      · exact subset_convexHull ℝ _ (by simp [show ![1, 1, 1] ∘ ![0, 2] = (![1, 1] : Fin 2 → ℝ)
          from by ext i; fin_cases i <;> rfl])
      · have hpt : (fun p : Fin 3 → ℝ ↦ p ∘ ![0, 2]) ![1, 0, 1 / 2] =
            (1 / 2 : ℝ) • (![1, 0] : Fin 2 → ℝ) + (1 / 2 : ℝ) • (![1, 1] : Fin 2 → ℝ) := by
          ext i; fin_cases i <;> norm_num
        rw [hpt]
        exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp))
          (subset_convexHull ℝ _ (by simp)) (by norm_num) (by norm_num) (by norm_num)
    · rintro _ (rfl | rfl | rfl)
      · exact subset_convexHull ℝ _ ⟨![0, 0, 0], Or.inl rfl, by ext i; fin_cases i <;> rfl⟩
      · exact subset_convexHull ℝ _ ⟨![1, 0, 0], Or.inr (Or.inl rfl), by
          ext i; fin_cases i <;> rfl⟩
      · exact subset_convexHull ℝ _ ⟨![1, 1, 1], Or.inr (Or.inr (Or.inl rfl)), by
          ext i; fin_cases i <;> rfl⟩
  have h23 : coherentSet ![MVAlgebra.mvMul x y, MVAlgebra.mvInf x y] =
      convexHull ℝ ({![0, 0], ![0, 1 / 2], ![1, 1]} : Set (Fin 2 → ℝ)) := by
    have hcomp : f ∘ ![1, 2] = ![MVAlgebra.mvMul x y, MVAlgebra.mvInf x y] := by
      ext i; fin_cases i <;> rfl
    rw [← hcomp, ← propRestrictC f ![1, 2], h3, proj_hull]
    refine Set.Subset.antisymm (convexHull_min ?_ (convex_convexHull ℝ _))
      (convexHull_min ?_ (convex_convexHull ℝ _))
    · rintro _ ⟨p, hp, rfl⟩
      rcases hp with rfl | rfl | rfl | rfl
      · exact subset_convexHull ℝ _ (by simp [show ![0, 0, 0] ∘ ![1, 2] = (![0, 0] : Fin 2 → ℝ)
          from by ext i; fin_cases i <;> rfl])
      · exact subset_convexHull ℝ _ (by simp [show ![1, 0, 0] ∘ ![1, 2] = (![0, 0] : Fin 2 → ℝ)
          from by ext i; fin_cases i <;> rfl])
      · exact subset_convexHull ℝ _ (by simp [show ![1, 1, 1] ∘ ![1, 2] = (![1, 1] : Fin 2 → ℝ)
          from by ext i; fin_cases i <;> rfl])
      · exact subset_convexHull ℝ _ (by
          rw [show (fun p : Fin 3 → ℝ ↦ p ∘ ![1, 2]) ![1, 0, 1 / 2] =
              (![0, 1 / 2] : Fin 2 → ℝ) from by ext i; fin_cases i <;> rfl]
          simp)
    · rintro _ (rfl | rfl | rfl)
      · exact subset_convexHull ℝ _ ⟨![0, 0, 0], Or.inl rfl, by ext i; fin_cases i <;> rfl⟩
      · exact subset_convexHull ℝ _ ⟨![1, 0, 1 / 2], Or.inr (Or.inr (Or.inr rfl)), by
          ext i; fin_cases i <;> rfl⟩
      · exact subset_convexHull ℝ _ ⟨![1, 1, 1], Or.inr (Or.inr (Or.inl rfl)), by
          ext i; fin_cases i <;> rfl⟩
  have h12 : coherentSet ![MVAlgebra.mvAdd x y, MVAlgebra.mvMul x y] =
      convexHull ℝ ({![0, 0], ![1, 0], ![1, 1]} : Set (Fin 2 → ℝ)) := by
    have hcomp : f ∘ ![0, 1] = ![MVAlgebra.mvAdd x y, MVAlgebra.mvMul x y] := by
      ext i; fin_cases i <;> rfl
    rw [← hcomp, ← propRestrictC f ![0, 1], h3, proj_hull]
    refine Set.Subset.antisymm (convexHull_min ?_ (convex_convexHull ℝ _))
      (convexHull_min ?_ (convex_convexHull ℝ _))
    · rintro _ ⟨p, hp, rfl⟩
      rcases hp with rfl | rfl | rfl | rfl
      · exact subset_convexHull ℝ _ (by simp [show ![0, 0, 0] ∘ ![0, 1] = (![0, 0] : Fin 2 → ℝ)
          from by ext i; fin_cases i <;> rfl])
      · exact subset_convexHull ℝ _ (by simp [show ![1, 0, 0] ∘ ![0, 1] = (![1, 0] : Fin 2 → ℝ)
          from by ext i; fin_cases i <;> rfl])
      · exact subset_convexHull ℝ _ (by simp [show ![1, 1, 1] ∘ ![0, 1] = (![1, 1] : Fin 2 → ℝ)
          from by ext i; fin_cases i <;> rfl])
      · exact subset_convexHull ℝ _ (by
          rw [show (fun p : Fin 3 → ℝ ↦ p ∘ ![0, 1]) ![1, 0, 1 / 2] =
              (![1, 0] : Fin 2 → ℝ) from by ext i; fin_cases i <;> rfl]
          simp)
    · rintro _ (rfl | rfl | rfl)
      · exact subset_convexHull ℝ _ ⟨![0, 0, 0], Or.inl rfl, by ext i; fin_cases i <;> rfl⟩
      · exact subset_convexHull ℝ _ ⟨![1, 0, 0], Or.inr (Or.inl rfl), by
          ext i; fin_cases i <;> rfl⟩
      · exact subset_convexHull ℝ _ ⟨![1, 1, 1], Or.inr (Or.inr (Or.inl rfl)), by
          ext i; fin_cases i <;> rfl⟩
  exact ⟨h13, h23, h12, h13.trans h12.symm⟩

/-- The coherent sets of `{x ⊕ y, x ⊙ y}` and `{x ⊙ y, x ∧ y}` in `Free(2)` are distinct
(`![1, 0]` separates them). -/
theorem not_coherentSet_eq_phi12_phi23 :
    let x : MVAlgebra.FreeMVAlgebra (Fin 2) := MVAlgebra.FreeMVAlgebra.var 0
    let y : MVAlgebra.FreeMVAlgebra (Fin 2) := MVAlgebra.FreeMVAlgebra.var 1
    coherentSet ![MVAlgebra.mvAdd x y, MVAlgebra.mvMul x y] ≠
      coherentSet ![MVAlgebra.mvMul x y, MVAlgebra.mvInf x y] := by
  intro x y heq
  obtain ⟨_, h23, h12, _⟩ := exThreeEventsProjections
  have h10 : (![1, 0] : Fin 2 → ℝ) ∈ coherentSet ![MVAlgebra.mvAdd x y, MVAlgebra.mvMul x y] := by
    rw [h12]; exact subset_convexHull ℝ _ (by simp)
  rw [heq, h23] at h10
  have hsub : ({![0, 0], ![0, 1 / 2], ![1, 1]} : Set (Fin 2 → ℝ)) ⊆ {p | p 0 ≤ p 1} := by
    rintro p (rfl | rfl | rfl) <;> norm_num
  have hconv : Convex ℝ {p : Fin 2 → ℝ | p 0 ≤ p 1} := fun p hp q hq a b ha hb _ ↦
    add_le_add (mul_le_mul_of_nonneg_left hp ha) (mul_le_mul_of_nonneg_left hq hb)
  have hle := convexHull_min hsub hconv h10
  norm_num at hle

/-- For any finite tuple `f : Fin k → Free(n)`, there exists a Łukasiewicz formula
`χ_f : MVTerm (Fin k)` whose oneset equals `coherentSetCube f`. -/
theorem remAlgo {n k : ℕ} (f : Fin k → MVAlgebra.FreeMVAlgebra (Fin n)) :
    ∃ χ : MVTerm (Fin k), χ.oneset = coherentSetCube f :=
  McNaughton.exists_term_oneset_eq_of_isRationalPolyhedronCube
    (isRationalPolytopeCube_coherentSetCube f).1.isRationalPolyhedronCube

end CoherentSetPropertiesAndExamples

end Papers.arxiv_2303_06963
